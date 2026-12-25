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
s 26
+ 27 4
v n7
+ 29 14
= 28 30
imp 31 9
all 32
imp 33 9
v n6
* 6 25
* 0 29
+ 36 37
+ 35 38
s 39
+ 40 4
* 0 25
* 6 29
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
v n6
v n8
* 106 286
v n7
* 121 288
+ 287 289
+ 285 290
s 291
+ 292 1
v n5
* 121 286
* 106 288
+ 295 296
+ 294 297
= 293 298
imp 299 83
all 300
imp 301 83
+ 286 5
s 303
+ 304 1
+ 288 17
= 305 306
imp 307 83
all 308
imp 309 83
imp 302 310
imp 310 302
hyp
* 303 106
* 306 121
+ 314 315
s 316
+ 317 1
* 306 106
* 303 121
+ 319 320
= 318 321
imp 322 83
all 323
imp 324 83
v n9
* 121 326
* 294 286
+ 327 328
+ 288 329
s 330
+ 331 1
* 294 326
+ 333 295
+ 285 334
= 332 335
imp 336 83
all 337
imp 338 83
spec 337 1 313
* 106 17
* 121 5
+ 341 342
+ 285 343
* 344 51
+ 127 129
+ 294 346
* 347 0
+ 345 348
* 318 51
* 321 0
+ 350 351
+ 349 352
* 347 51
* 344 0
+ 354 355
* 321 51
* 318 0
+ 357 358
+ 356 359
= 353 360
+ 293 360
+ 298 360
= 362 363
+ 331 5
+ 365 1
+ 335 1
= 366 367
= 365 335
imp 368 369
v n10
* 294 371
* 285 326
+ 372 373
+ 286 374
s 375
+ 376 17
+ 377 1
= 378 8
= 377 5
imp 379 380
all 381
spec 40 293 313
spec 382 298 383
spec 370 360 384
mp 364 385 313
intro 386
* 294 106
+ 388 127
+ 285 389
* 390 51
* 121 106
* 294 17
+ 392 393
+ 288 394
* 395 0
+ 391 396
+ 286 106
* 398 121
+ 326 17
* 400 294
+ 399 401
* 402 51
* 400 121
* 398 294
+ 404 405
s 406
+ 407 5
* 408 0
+ 403 409
+ 397 410
+ 365 411
= 412 1
+ 298 353
+ 335 411
= 367 415
* 395 51
* 390 0
+ 417 418
* 408 51
* 402 0
+ 420 421
+ 419 422
= 1 423
refl 353
law 425
subst 424 353 360 313 426
refl 363
law 428
subst 416 360 353 427 429
+ 294 285
+ 295 431
+ 289 432
+ 287 433
+ 296 434
+ 245 435
+ 249 436
+ 248 437
+ 226 438
+ 1 439
+ 51 440
+ 335 423
= 1 442
= 442 1
+ 295 294
+ 296 445
+ 289 285
+ 287 447
+ 245 448
+ 249 449
+ 248 450
+ 226 451
+ 1 452
+ 51 453
+ 446 454
+ 333 285
+ 295 456
* 17 294
* 106 121
* 106 294
+ 328 288
+ 327 461
+ 460 462
+ 459 463
+ 458 464
+ 245 465
+ 5 466
+ 51 467
+ 457 468
= 469 1
+ 245 434
+ 249 471
+ 248 472
+ 226 473
+ 1 474
+ 51 475
+ 296 476
+ 285 288
+ 333 478
+ 328 479
+ 327 480
+ 460 481
+ 459 482
+ 458 483
+ 245 484
+ 5 485
+ 51 486
+ 295 487
= 488 1
+ 296 475
+ 51 490
+ 295 486
+ 51 492
+ 51 1
= 493 494
= 492 1
+ 296 474
+ 1 497
+ 295 485
+ 5 499
= 500 8
= 499 1
+ 296 473
+ 226 503
+ 295 484
+ 245 505
+ 245 1
= 506 507
= 505 1
+ 296 472
+ 248 510
+ 295 483
+ 458 512
+ 458 1
= 513 514
= 512 1
+ 296 471
+ 249 517
+ 295 482
+ 459 519
+ 459 1
= 520 521
+ 460 1
+ 295 523
+ 295 1
+ 460 525
= 524 526
+ 333 8
+ 333 1
+ 5 529
= 528 530
all 531
spec 34 296 313
spec 532 245 533
spec 527 434 534
refl 518
law 536
subst 522 517 436 535 537
+ 295 521
+ 459 525
= 539 540
spec 532 249 533
spec 541 471 542
subst 516 518 437 538 543
refl 511
law 545
subst 515 510 437 544 546
+ 295 514
+ 458 525
= 548 549
spec 532 248 533
spec 550 472 551
subst 509 511 438 547 552
refl 504
law 554
subst 508 503 438 553 555
+ 295 507
+ 245 525
= 557 558
spec 532 226 533
spec 559 473 560
subst 502 504 439 556 561
refl 498
law 563
subst 501 497 439 562 564
+ 295 8
+ 5 525
= 566 567
spec 532 1 533
spec 568 474 569
subst 496 498 440 565 570
refl 491
law 572
subst 495 490 440 571 573
+ 295 494
+ 51 525
= 575 576
spec 532 51 533
spec 577 475 578
subst 489 491 441 574 579
+ 445 454
+ 296 581
+ 456 468
+ 295 583
= 584 525
= 583 1
+ 289 431
+ 287 587
+ 245 588
+ 249 589
+ 248 590
+ 226 591
+ 1 592
+ 51 593
+ 295 594
+ 328 478
+ 327 596
+ 460 597
+ 459 598
+ 458 599
+ 245 600
+ 5 601
+ 51 602
+ 333 603
= 604 1
+ 295 593
+ 51 606
+ 333 602
+ 51 608
= 609 494
= 608 1
+ 295 592
+ 1 612
+ 333 601
+ 5 614
= 615 8
= 614 1
+ 295 591
+ 226 618
+ 333 600
+ 245 620
= 621 507
= 620 1
+ 295 590
+ 248 624
+ 333 599
+ 458 626
= 627 514
= 626 1
+ 295 589
+ 249 630
+ 333 598
+ 459 632
= 633 521
= 632 1
+ 295 588
+ 245 636
+ 333 597
+ 460 638
= 639 523
= 638 1
+ 295 587
+ 287 642
+ 333 596
+ 327 644
+ 327 1
= 645 646
+ 328 1
+ 333 648
+ 328 529
= 649 650
* 285 371
+ 652 8
+ 652 1
+ 5 654
= 653 655
all 656
spec 34 295 313
spec 657 289 658
spec 651 431 659
refl 643
law 661
subst 647 642 433 660 662
+ 333 646
+ 327 529
= 664 665
spec 657 287 658
spec 666 587 667
subst 641 643 434 663 668
refl 637
law 670
subst 640 636 434 669 671
+ 333 523
+ 460 529
= 673 674
spec 657 245 658
spec 675 588 676
subst 635 637 471 672 677
refl 631
law 679
subst 634 630 471 678 680
+ 333 521
+ 459 529
= 682 683
spec 657 249 658
spec 684 589 685
subst 629 631 472 681 686
refl 625
law 688
subst 628 624 472 687 689
+ 333 514
+ 458 529
= 691 692
spec 657 248 658
spec 693 590 694
subst 623 625 473 690 695
refl 619
law 697
subst 622 618 473 696 698
+ 333 507
+ 245 529
= 700 701
spec 657 226 658
spec 702 591 703
subst 617 619 474 699 704
refl 613
law 706
subst 616 612 474 705 707
spec 657 1 658
spec 531 592 709
subst 611 613 475 708 710
refl 607
law 712
subst 610 606 475 711 713
+ 333 494
+ 51 529
= 715 716
spec 657 51 658
spec 717 593 718
subst 605 607 476 714 719
+ 294 454
+ 295 721
+ 285 468
+ 333 723
= 724 529
= 723 1
+ 294 453
+ 51 727
+ 285 467
+ 51 729
= 730 494
= 729 1
+ 294 452
+ 1 733
+ 285 466
+ 5 735
= 736 8
= 735 1
+ 294 451
+ 226 739
+ 285 465
+ 245 741
= 742 507
= 741 1
+ 294 450
+ 248 745
+ 285 464
+ 458 747
= 748 514
= 747 1
+ 294 449
+ 249 751
+ 285 463
+ 459 753
= 754 521
= 753 1
+ 294 448
+ 245 757
+ 285 462
+ 460 759
= 760 523
= 759 1
+ 294 447
+ 287 763
+ 285 461
+ 327 765
= 766 646
+ 285 648
+ 285 1
+ 328 769
= 768 770
+ 288 8
+ 288 1
+ 5 773
= 772 774
all 775
spec 34 294 313
spec 776 289 777
spec 771 285 778
refl 764
law 780
subst 767 763 587 779 781
+ 285 646
+ 327 769
= 783 784
spec 776 287 777
spec 785 447 786
subst 762 764 588 782 787
refl 758
law 789
subst 761 757 588 788 790
+ 285 523
+ 460 769
= 792 793
spec 776 245 777
spec 794 448 795
subst 756 758 589 791 796
refl 752
law 798
subst 755 751 589 797 799
+ 285 521
+ 459 769
= 801 802
spec 776 249 777
spec 803 449 804
subst 750 752 590 800 805
refl 746
law 807
subst 749 745 590 806 808
+ 285 514
+ 458 769
= 810 811
spec 776 248 777
spec 812 450 813
subst 744 746 591 809 814
refl 740
law 816
subst 743 739 591 815 817
+ 285 507
+ 245 769
= 819 820
spec 776 226 777
spec 821 451 822
subst 738 740 592 818 823
refl 734
law 825
subst 737 733 592 824 826
+ 285 8
+ 5 769
= 828 829
spec 776 1 777
spec 830 452 831
subst 732 734 593 827 832
refl 728
law 834
subst 731 727 593 833 835
+ 285 494
+ 51 769
= 837 838
spec 776 51 777
spec 839 453 840
subst 726 728 594 836 841
refl 722
law 843
subst 725 721 594 842 844
+ 456 1
+ 333 769
= 846 847
+ 652 5
+ 849 1
= 850 653
all 851
spec 23 295 313
spec 852 294 853
spec 848 454 854
subst 586 722 595 845 855
subst 586 595 476 720 856
refl 582
law 858
subst 585 581 476 857 859
+ 457 1
+ 295 846
= 861 862
+ 333 5
+ 864 1
= 865 528
all 866
spec 23 296 313
spec 867 445 868
spec 863 454 869
subst 470 582 477 860 870
subst 470 477 441 580 871
+ 446 353
+ 457 423
= 874 861
= 423 1
+ 249 285
+ 248 877
+ 245 290
+ 226 879
+ 1 880
+ 51 881
+ 878 882
+ 459 288
+ 458 884
+ 460 329
+ 245 886
+ 5 887
+ 51 888
+ 885 889
= 890 1
+ 226 450
+ 1 892
+ 51 893
+ 248 894
+ 245 464
+ 5 896
+ 51 897
+ 458 898
= 899 1
+ 248 893
+ 51 901
+ 458 897
+ 51 903
= 904 494
= 903 1
+ 248 892
+ 1 907
+ 458 896
+ 5 909
= 910 8
+ 458 507
+ 245 514
= 912 913
* 106 285
+ 915 8
+ 915 1
+ 5 917
= 916 918
all 919
spec 34 248 313
spec 920 226 921
spec 914 450 922
refl 908
law 924
subst 911 907 452 923 925
+ 458 8
+ 5 514
= 927 928
spec 920 1 921
spec 929 892 930
subst 906 908 453 926 931
refl 902
law 933
subst 905 901 453 932 934
+ 458 494
+ 51 514
= 936 937
spec 920 51 921
spec 938 893 939
subst 900 902 454 935 940
+ 877 882
+ 248 942
+ 884 889
+ 458 944
= 945 514
= 944 1
+ 226 449
+ 1 948
+ 51 949
+ 249 950
+ 245 463
+ 5 952
+ 51 953
+ 459 954
= 955 1
+ 249 949
+ 51 957
+ 459 953
+ 51 959
= 960 494
= 959 1
+ 249 948
+ 1 963
+ 459 952
+ 5 965
= 966 8
+ 459 507
+ 245 521
= 968 969
* 121 294
+ 971 8
+ 971 1
+ 5 973
= 972 974
all 975
spec 34 249 313
spec 976 226 977
spec 970 449 978
refl 964
law 980
subst 967 963 892 979 981
+ 459 8
+ 5 521
= 983 984
spec 976 1 977
spec 985 948 986
subst 962 964 893 982 987
refl 958
law 989
subst 961 957 893 988 990
+ 459 494
+ 51 521
= 992 993
spec 976 51 977
spec 994 949 995
subst 956 958 894 991 996
+ 285 882
+ 249 998
+ 288 889
+ 459 1000
= 1001 521
= 1000 1
+ 285 881
+ 51 1004
+ 288 888
+ 51 1006
= 1007 494
= 1006 1
+ 285 880
+ 1 1010
+ 288 887
+ 5 1012
= 1013 8
= 1012 1
+ 285 879
+ 226 1016
+ 288 886
+ 245 1018
= 1019 507
= 1018 1
+ 245 291
+ 460 330
= 1023 523
= 330 1
+ 285 289
+ 287 1026
+ 288 328
+ 327 1028
= 1029 646
+ 1 288
= 773 1031
spec 15 285 313
spec 1032 289 1033
refl 1027
law 1035
subst 1030 1026 447 1034 1036
+ 288 646
+ 327 773
= 1038 1039
+ 286 8
+ 286 1
+ 5 1042
= 1041 1043
all 1044
spec 34 285 313
spec 1045 287 1046
spec 1040 289 1047
subst 1025 1027 448 1037 1048
refl 1022
law 1050
subst 1024 291 448 1049 1051
+ 288 523
+ 460 773
= 1053 1054
spec 1045 245 1046
spec 1055 290 1056
subst 1021 1022 449 1052 1057
refl 1017
law 1059
subst 1020 1016 449 1058 1060
+ 288 507
+ 245 773
= 1062 1063
spec 1045 226 1046
spec 1064 879 1065
subst 1015 1017 948 1061 1066
refl 1011
law 1068
subst 1014 1010 948 1067 1069
spec 1045 1 1046
spec 775 880 1071
subst 1009 1011 949 1070 1072
refl 1005
law 1074
subst 1008 1004 949 1073 1075
+ 288 494
+ 51 773
= 1077 1078
spec 1045 51 1046
spec 1079 881 1080
subst 1003 1005 950 1076 1081
refl 999
law 1083
subst 1002 998 950 1082 1084
+ 884 1
+ 459 773
= 1086 1087
+ 971 5
+ 1089 1
= 1090 972
all 1091
spec 23 249 313
spec 1092 285 1093
spec 1088 882 1094
subst 947 999 951 1085 1095
subst 947 951 894 997 1096
refl 943
law 1098
subst 946 942 894 1097 1099
+ 885 1
+ 458 1086
= 1101 1102
+ 915 5
+ 1104 1
= 1105 916
all 1106
spec 23 248 313
spec 1107 877 1108
spec 1103 882 1109
subst 891 943 895 1100 1110
subst 891 895 454 941 1111
+ 878 352
+ 885 422
= 1114 1101
= 422 1
+ 882 0
add0 882
law 1118
+ 882 351
+ 889 421
+ 889 1
= 1121 1122
= 421 1
+ 296 295
+ 249 1125
+ 248 1126
* 1127 0
mul0 1127
law 1129
* 1 0
= 421 1131
= 402 1
+ 249 296
+ 248 295
+ 1134 1135
+ 459 295
+ 458 333
+ 1137 1138
= 1139 1
+ 248 1125
+ 249 1141
+ 459 514
+ 458 521
= 1143 1144
spec 976 248 977
spec 1145 1125 1146
+ 296 1135
+ 249 1148
+ 295 1138
+ 459 1150
= 1151 521
spec 550 295 551
refl 1149
law 1154
subst 1152 1148 1141 1153 1155
+ 1137 1
= 1157 540
spec 1092 296 1093
spec 1158 1135 1159
subst 1140 1149 1142 1156 1160
subst 1140 1142 1127 1147 1161
+ 1134 320
+ 1137 401
= 1164 1157
= 401 1
+ 5 286
* 1167 121
+ 17 326
* 1169 294
= 1170 1
* 286 121
+ 248 1172
* 326 294
+ 458 1174
= 1175 514
* 326 1
* 1 326
= 1177 1178
spec 66 286 313
spec 1179 121 1180
refl 1173
law 1182
subst 1176 1172 295 1181 1183
* 1169 1
+ 70 1177
= 1185 1186
* 140 1
* 106 1
+ 1189 59
= 1188 1190
all 1191
spec 80 5 313
spec 1192 286 1193
spec 1187 121 1194
subst 1171 1173 1135 1184 1195
* 1 294
= 401 1197
+ 326 1
+ 1 326
= 1199 1200
spec 15 286 313
spec 1201 5 1202
refl 320
law 1204
subst 1198 303 1167 1203 1205
subst 1166 1168 1135 1196 1206
refl 1163
law 1208
subst 1165 320 1135 1207 1209
+ 1 401
= 402 1211
= 399 1
+ 17 288
* 1214 106
+ 106 286
* 1216 121
= 1217 1
* 288 106
+ 249 1219
+ 459 1172
= 1221 521
* 286 1
* 1 286
= 1223 1224
spec 66 288 313
spec 1225 106 1226
refl 1220
law 1228
subst 1222 1219 296 1227 1229
* 1216 1
+ 1189 1223
= 1231 1232
+ 121 5
* 1234 1
* 121 1
+ 1236 59
= 1235 1237
all 1238
spec 80 17 313
spec 1239 288 1240
spec 1233 106 1241
subst 1218 1220 1134 1230 1242
* 1 121
= 399 1244
+ 1 286
= 1042 1246
spec 15 288 313
spec 1247 17 1248
refl 319
law 1250
subst 1245 306 1214 1249 1251
subst 1213 1215 1134 1243 1252
refl 321
law 1254
subst 1212 319 1134 1253 1255
subst 1133 1163 1136 1210 1256
subst 1133 1136 1127 1162 1257
refl 351
law 1259
subst 1132 321 1127 1258 1260
subst 1124 1128 0 1130 1261
refl 1120
law 1263
subst 1123 351 0 1262 1264
+ 1 421
= 422 1266
= 420 1
* 882 51
* 889 51
= 1270 1
* 51 51
* 881 51
+ 1272 1273
* 888 51
+ 1272 1275
= 1276 1
+ 51 1273
+ 51 1275
= 1279 494
= 1275 1
* 880 51
+ 52 1282
* 5 51
* 887 51
+ 1284 1285
= 1286 1
+ 1 1282
+ 5 1285
= 1289 8
= 1285 1
* 226 51
* 879 51
+ 1292 1293
* 245 51
* 886 51
+ 1295 1296
= 1297 1
+ 226 1293
+ 245 1296
= 1300 507
= 1296 1
* 290 51
+ 1295 1303
* 460 51
* 329 51
+ 1305 1306
= 1307 1
+ 245 1303
+ 460 1306
= 1310 523
= 1306 1
* 287 51
* 289 51
+ 1313 1314
* 327 51
* 328 51
+ 1316 1317
= 1318 1
+ 287 1314
+ 327 1317
= 1321 646
spec 53 289 313
refl 1320
law 1324
subst 1322 1314 289 1323 1325
+ 1 1317
= 1318 1327
spec 53 287 313
refl 1315
law 1330
subst 1328 1313 287 1329 1331
subst 1319 1320 290 1326 1332
* 329 1
* 327 1
* 328 1
+ 1335 1336
= 1334 1337
+ 372 5
* 1339 1
* 372 1
+ 1341 59
= 1340 1342
all 1343
spec 80 287 313
spec 1344 289 1345
spec 1338 51 1346
subst 1312 1315 290 1333 1347
refl 1309
law 1349
subst 1311 1303 290 1348 1350
+ 1 1306
= 1307 1352
spec 53 245 313
refl 1304
law 1355
subst 1353 1295 245 1354 1356
subst 1308 1309 879 1351 1357
* 886 1
* 460 1
+ 1360 1334
= 1359 1361
* 121 285
+ 1363 5
* 1364 1
* 1363 1
+ 1366 59
= 1365 1367
all 1368
spec 80 245 313
spec 1369 290 1370
spec 1362 51 1371
subst 1302 1304 879 1358 1372
refl 1299
law 1374
subst 1301 1293 879 1373 1375
+ 1 1296
= 1297 1377
spec 53 226 313
refl 1294
law 1380
subst 1378 1292 226 1379 1381
subst 1298 1299 880 1376 1382
* 887 1
* 245 1
+ 1385 1359
= 1384 1386
+ 460 5
* 1388 1
+ 1360 59
= 1389 1390
all 1391
spec 80 226 313
spec 1392 879 1393
spec 1387 51 1394
subst 1291 1294 880 1383 1395
refl 1288
law 1397
subst 1290 1282 880 1396 1398
+ 1 1285
= 1286 1400
spec 53 1 313
refl 1283
law 1403
subst 1401 52 1 1402 1404
subst 1287 1288 881 1399 1405
* 888 1
+ 59 1384
= 1407 1408
spec 80 1 313
spec 79 880 1410
spec 1409 51 1411
subst 1281 1283 881 1406 1412
refl 1278
law 1414
subst 1280 1273 881 1413 1415
+ 1 1275
= 1276 1417
spec 56 51 313
refl 1274
law 1420
subst 1418 1272 51 1419 1421
subst 1277 1278 882 1416 1422
* 889 1
+ 55 1407
= 1424 1425
+ 51 5
* 1427 1
+ 55 59
= 1428 1429
all 1430
spec 80 51 313
spec 1431 881 1432
spec 1426 51 1433
subst 1271 1274 882 1423 1434
= 420 52
= 408 1
+ 51 880
+ 1438 1
+ 51 887
+ 1440 5
= 1441 1
+ 880 1
+ 51 1443
+ 887 5
+ 51 1445
= 1446 494
= 1445 1
+ 1 879
+ 226 1449
+ 245 8
+ 5 507
= 1451 1452
+ 460 8
+ 5 523
= 1454 1455
all 1456
spec 34 226 313
spec 1457 1 1458
spec 1453 879 1459
+ 879 1
+ 226 1461
+ 886 5
+ 245 1463
= 1464 507
= 1463 1
+ 1 290
+ 245 1467
+ 1363 8
+ 1363 1
+ 5 1470
= 1469 1471
all 1472
spec 34 245 313
spec 1473 1 1474
spec 1456 290 1475
+ 290 1
+ 245 1477
+ 329 5
+ 460 1479
= 1480 523
= 1479 1
+ 1 289
+ 287 1483
+ 327 8
+ 5 646
= 1485 1486
+ 372 8
+ 372 1
+ 5 1489
= 1488 1490
all 1491
spec 34 287 313
spec 1492 1 1493
spec 1487 289 1494
+ 289 1
+ 287 1496
+ 328 5
+ 327 1498
= 1499 646
+ 1 328
= 648 1501
spec 15 289 313
spec 1502 1 1503
refl 1497
law 1505
subst 1500 1496 1483 1504 1506
+ 329 1
+ 327 648
= 1508 1509
+ 1339 1
= 1511 1488
all 1512
spec 23 287 313
spec 1513 289 1514
spec 1510 1 1515
subst 1482 1497 1484 1507 1516
subst 1482 1484 1467 1495 1517
refl 1478
law 1519
subst 1481 1477 1467 1518 1520
+ 886 1
+ 460 1508
= 1522 1523
+ 1364 1
= 1525 1469
all 1526
spec 23 245 313
spec 1527 290 1528
spec 1524 1 1529
subst 1466 1478 1468 1521 1530
subst 1466 1468 1449 1476 1531
refl 1462
law 1533
subst 1465 1461 1449 1532 1534
+ 887 1
+ 245 1522
= 1536 1537
+ 1388 1
= 1539 1454
all 1540
spec 23 226 313
spec 1541 879 1542
spec 1538 1 1543
subst 1448 1462 1450 1535 1544
subst 1448 1450 881 1460 1545
refl 1444
law 1547
subst 1447 1443 881 1546 1548
+ 1440 1
+ 51 1536
= 1550 1551
+ 1427 1
+ 51 8
= 1553 1554
all 1555
spec 23 51 313
spec 1556 880 1557
spec 1552 1 1558
subst 1442 1444 882 1549 1559
= 408 13
= 407 1
+ 880 51
+ 887 51
= 1564 1
+ 51 879
+ 226 1566
+ 245 494
+ 51 507
= 1568 1569
spec 1457 51 1458
spec 1570 879 1571
+ 879 51
+ 226 1573
+ 886 51
+ 245 1575
= 1576 507
= 1575 1
+ 51 290
+ 245 1579
+ 460 494
+ 51 523
= 1581 1582
spec 1473 51 1474
spec 1583 290 1584
+ 290 51
+ 245 1586
+ 329 51
+ 460 1588
= 1589 523
= 1588 1
+ 51 289
+ 287 1592
+ 327 494
+ 51 646
= 1594 1595
spec 1492 51 1493
spec 1596 289 1597
+ 289 51
+ 287 1599
+ 328 51
+ 327 1601
= 1602 646
spec 1502 51 1503
refl 1600
law 1605
subst 1603 1599 1592 1604 1606
spec 1510 51 1515
subst 1591 1600 1593 1607 1608
subst 1591 1593 1579 1598 1609
refl 1587
law 1611
subst 1590 1586 1579 1610 1612
spec 1524 51 1529
subst 1578 1587 1580 1613 1614
subst 1578 1580 1566 1585 1615
refl 1574
law 1617
subst 1577 1573 1566 1616 1618
spec 1538 51 1543
subst 1565 1574 1567 1619 1620
subst 1565 1567 1438 1572 1621
s 880
= 1 1564
+ 880 0
s 1625
+ 887 0
s 1627
= 1628 175
add0 880
law 1630
refl 1626
law 1632
subst 1629 1625 880 1631 1633
addS 880 0
law 1635
subst 1565 1626 1623 1634 1636
refl 1563
law 1638
subst 1624 1563 1623 1637 1639
= 407 175
= 406 1
+ 226 287
+ 245 289
+ 1643 1644
+ 245 327
+ 460 328
+ 1646 1647
= 1648 1
+ 287 1644
+ 226 1650
+ 327 1647
+ 245 1652
= 1653 507
+ 327 523
+ 460 646
= 1655 1656
spec 1492 245 1493
spec 1657 289 1658
refl 1651
law 1660
subst 1654 1650 879 1659 1661
+ 1646 1
+ 245 646
= 1663 1664
spec 1541 287 1542
spec 1665 1644 1666
subst 1649 1651 880 1662 1667
+ 1643 315
+ 1646 405
= 1670 1663
= 405 1
* 1214 121
* 1216 294
= 1674 1
* 288 121
+ 245 1676
* 286 294
+ 460 1678
= 1679 523
spec 1225 121 1226
refl 1677
law 1682
subst 1680 1676 289 1681 1683
spec 1233 121 1241
subst 1675 1677 1644 1684 1685
= 405 1197
refl 315
law 1688
subst 1687 306 1214 1249 1689
subst 1672 1673 1644 1686 1690
refl 1669
law 1692
subst 1671 315 1644 1691 1693
+ 1 405
= 406 1695
= 404 1
* 1167 106
* 1169 121
= 1699 1
* 286 106
+ 226 1701
* 326 121
+ 245 1703
= 1704 507
spec 1179 106 1180
refl 1702
law 1707
subst 1705 1701 287 1706 1708
spec 1187 106 1194
subst 1700 1702 1643 1709 1710
= 404 1244
refl 314
law 1713
subst 1712 303 1167 1203 1714
subst 1697 1698 1643 1711 1715
refl 316
law 1717
subst 1696 314 1643 1716 1718
subst 1642 1669 1645 1694 1719
subst 1642 1645 880 1668 1720
refl 317
law 1722
subst 1641 316 880 1721 1723
subst 1562 1623 1563 1640 1724
subst 1562 1563 1438 1622 1725
refl 318
law 1727
subst 1561 317 1438 1726 1728
subst 1437 1439 882 1560 1729
refl 350
law 1731
subst 1436 318 882 1730 1732
subst 1268 1269 882 1435 1733
refl 352
law 1735
subst 1267 350 882 1734 1736
subst 1116 1120 1117 1265 1737
subst 1116 1117 882 1119 1738
refl 1113
law 1740
subst 1115 352 882 1739 1741
+ 1 422
= 423 1743
= 419 1
+ 878 0
add0 878
law 1747
+ 878 348
+ 885 418
= 1750 1101
= 418 1
+ 245 294
+ 226 1753
* 1754 0
mul0 1754
law 1756
= 418 1131
= 390 1
+ 226 245
+ 294 1760
+ 245 460
+ 285 1762
= 1763 1
+ 294 245
+ 226 1765
+ 285 460
+ 245 1767
= 1768 507
+ 1 285
= 769 1770
spec 15 294 313
spec 1771 245 1772
refl 1766
law 1774
subst 1769 1765 1753 1773 1775
spec 821 245 822
subst 1764 1766 1754 1776 1777
= 390 769
= 389 1
+ 1 460
= 523 1781
spec 15 245 313
spec 1782 226 1783
+ 245 129
+ 460 127
= 1786 523
= 1236 1244
spec 66 106 313
spec 1788 5 1789
refl 1785
law 1791
subst 1787 129 226 1790 1792
+ 1 127
= 389 1794
* 294 1
= 1796 1197
spec 66 121 313
spec 1797 17 1798
refl 346
law 1800
subst 1795 127 245 1799 1801
subst 1780 1785 246 1793 1802
subst 1780 246 1760 1784 1803
refl 347
law 1805
subst 1779 346 1760 1804 1806
subst 1759 1761 1754 1778 1807
refl 348
law 1809
subst 1758 347 1754 1808 1810
subst 1752 1755 0 1757 1811
refl 1749
law 1813
subst 1751 348 0 1812 1814
+ 1 418
= 419 1816
= 417 1
* 878 51
* 885 51
= 1820 1
* 248 51
* 877 51
+ 1822 1823
* 458 51
* 884 51
+ 1825 1826
= 1827 1
+ 248 1823
+ 458 1826
= 1830 514
= 1826 1
* 249 51
* 285 51
+ 1833 1834
* 459 51
* 288 51
+ 1836 1837
= 1838 1
+ 249 1834
+ 459 1837
= 1841 521
spec 53 285 313
refl 1840
law 1844
subst 1842 1834 285 1843 1845
+ 1 1837
= 1838 1847
spec 53 249 313
refl 1835
law 1850
subst 1848 1833 249 1849 1851
subst 1839 1840 877 1846 1852
* 884 1
* 459 1
* 288 1
+ 1855 1856
= 1854 1857
* 1089 1
* 971 1
+ 1860 59
= 1859 1861
all 1862
spec 80 249 313
spec 1863 285 1864
spec 1858 51 1865
subst 1832 1835 877 1853 1866
refl 1829
law 1868
subst 1831 1823 877 1867 1869
+ 1 1826
= 1827 1871
spec 53 248 313
refl 1824
law 1874
subst 1872 1822 248 1873 1875
subst 1828 1829 878 1870 1876
* 885 1
* 458 1
+ 1879 1854
= 1878 1880
* 1104 1
* 915 1
+ 1883 59
= 1882 1884
all 1885
spec 80 248 313
spec 1886 877 1887
spec 1881 51 1888
subst 1821 1824 878 1877 1889
= 417 52
= 395 1
+ 285 250
+ 458 459
+ 288 1894
= 1895 1
+ 285 249
+ 248 1897
+ 288 459
+ 458 1899
= 1900 514
spec 1032 249 1033
refl 1898
law 1903
subst 1901 1897 877 1902 1904
+ 288 514
+ 458 773
= 1906 1907
spec 1045 248 1046
spec 1908 249 1909
subst 1896 1898 878 1905 1910
= 395 773
= 394 1
+ 249 248
+ 1 459
= 521 1915
spec 15 249 313
spec 1916 248 1917
+ 249 342
+ 459 393
= 1920 521
spec 1797 5 1798
refl 1919
law 1923
subst 1921 342 248 1922 1924
+ 1 393
= 394 1926
spec 1788 17 1789
refl 343
law 1929
subst 1927 341 249 1928 1930
subst 1913 1919 1914 1925 1931
subst 1913 1914 250 1918 1932
refl 344
law 1934
subst 1912 343 250 1933 1935
subst 1892 1893 878 1911 1936
refl 345
law 1938
subst 1891 344 878 1937 1939
subst 1818 1819 878 1890 1940
refl 349
law 1942
subst 1817 345 878 1941 1943
subst 1745 1749 1746 1815 1944
subst 1745 1746 878 1748 1945
subst 1744 349 878 1946 426
subst 876 1113 883 1742 1947
subst 876 883 454 1112 1948
refl 873
law 1950
subst 875 353 454 1949 1951
+ 1 423
= 442 1953
= 335 1
+ 294 1125
+ 295 333
+ 285 1957
= 1958 1
+ 294 295
+ 296 1960
+ 285 333
+ 295 1962
= 1963 525
spec 1771 295 1772
refl 1961
law 1966
subst 1964 1960 445 1965 1967
+ 285 525
+ 295 769
= 1969 1970
spec 776 296 777
spec 1971 295 1972
subst 1959 1961 446 1968 1973
= 335 769
+ 1 333
= 529 1976
spec 15 295 313
spec 1977 296 1978
refl 298
law 1980
subst 1975 297 1125 1979 1981
subst 1955 1956 446 1974 1982
refl 414
law 1984
subst 1954 298 446 1983 1985
subst 444 873 455 1952 1986
subst 444 455 441 872 1987
subst 443 414 441 1988 1985
+ 1 448
+ 51 1990
+ 245 446
+ 249 1992
+ 248 1993
+ 226 1994
+ 1991 1995
+ 5 462
+ 51 1997
+ 460 457
+ 459 1999
+ 458 2000
+ 245 2001
+ 1998 2002
= 2003 1
+ 1990 1995
+ 51 2005
+ 1997 2002
+ 51 2007
= 2008 494
= 2007 1
+ 448 1995
+ 1 2011
+ 462 2002
+ 5 2013
= 2014 8
= 2013 1
+ 296 433
+ 245 2017
+ 249 2018
+ 248 2019
+ 226 2020
+ 287 2021
+ 295 480
+ 460 2023
+ 459 2024
+ 458 2025
+ 245 2026
+ 327 2027
= 2028 1
+ 287 2020
+ 226 2030
+ 327 2026
+ 245 2032
= 2033 507
= 2032 1
+ 287 2019
+ 248 2036
+ 327 2025
+ 458 2038
= 2039 514
= 2038 1
+ 287 2018
+ 249 2042
+ 327 2024
+ 459 2044
= 2045 521
= 2044 1
+ 287 2017
+ 245 2048
+ 327 2023
+ 460 2050
= 2051 523
+ 327 525
+ 295 646
= 2053 2054
spec 1492 296 1493
spec 2055 433 2056
refl 2049
law 2058
subst 2052 2048 435 2057 2059
spec 1657 2017 1658
subst 2047 2049 436 2060 2061
refl 2043
law 2063
subst 2046 2042 436 2062 2064
+ 327 521
+ 459 646
= 2066 2067
spec 1492 249 1493
spec 2068 2018 2069
subst 2041 2043 437 2065 2070
refl 2037
law 2072
subst 2040 2036 437 2071 2073
+ 327 514
+ 458 646
= 2075 2076
spec 1492 248 1493
spec 2077 2019 2078
subst 2035 2037 438 2074 2079
refl 2031
law 2081
subst 2034 2030 438 2080 2082
+ 327 507
= 2084 1664
spec 1492 226 1493
spec 2085 2020 2086
subst 2029 2031 439 2083 2087
+ 447 1995
+ 287 2089
+ 461 2002
+ 327 2091
= 2092 646
= 2091 1
+ 296 432
+ 245 2095
+ 249 2096
+ 248 2097
+ 226 2098
+ 289 2099
+ 295 479
+ 460 2101
+ 459 2102
+ 458 2103
+ 245 2104
+ 328 2105
= 2106 1
+ 289 2098
+ 226 2108
+ 328 2104
+ 245 2110
= 2111 507
= 2110 1
+ 289 2097
+ 248 2114
+ 328 2103
+ 458 2116
= 2117 514
= 2116 1
+ 289 2096
+ 249 2120
+ 328 2102
+ 459 2122
= 2123 521
= 2122 1
+ 289 2095
+ 245 2126
+ 328 2101
+ 460 2128
= 2129 523
+ 328 525
+ 295 648
= 2131 2132
+ 373 8
+ 373 1
+ 5 2135
= 2134 2136
all 2137
spec 34 289 313
spec 2138 296 2139
spec 2133 432 2140
refl 2127
law 2142
subst 2130 2126 2017 2141 2143
+ 328 523
+ 460 648
= 2145 2146
spec 2138 245 2139
spec 2147 2095 2148
subst 2125 2127 2018 2144 2149
refl 2121
law 2151
subst 2124 2120 2018 2150 2152
+ 328 521
+ 459 648
= 2154 2155
spec 2138 249 2139
spec 2156 2096 2157
subst 2119 2121 2019 2153 2158
refl 2115
law 2160
subst 2118 2114 2019 2159 2161
+ 328 514
+ 458 648
= 2163 2164
spec 2138 248 2139
spec 2165 2097 2166
subst 2113 2115 2020 2162 2167
refl 2109
law 2169
subst 2112 2108 2020 2168 2170
+ 328 507
+ 245 648
= 2172 2173
spec 2138 226 2139
spec 2174 2098 2175
subst 2107 2109 2021 2171 2176
+ 285 1995
+ 289 2178
+ 288 2002
+ 328 2180
= 2181 648
= 2180 1
+ 285 1994
+ 226 2184
+ 288 2001
+ 245 2186
= 2187 507
= 2186 1
+ 285 1993
+ 248 2190
+ 288 2000
+ 458 2192
= 2193 514
= 2192 1
+ 285 1992
+ 249 2196
+ 288 1999
+ 459 2198
= 2199 521
= 2198 1
+ 285 446
+ 245 2202
+ 288 457
+ 460 2204
= 2205 523
= 2204 1
+ 285 445
+ 296 2208
+ 288 456
+ 295 2210
= 2211 525
= 2210 1
+ 285 294
+ 295 2214
+ 288 285
+ 333 2216
= 2217 529
spec 1032 294 1033
refl 2215
law 2220
subst 2218 2214 431 2219 2221
+ 288 529
+ 333 773
= 2223 2224
spec 1045 295 1046
spec 2225 294 2226
subst 2213 2215 432 2222 2227
refl 2209
law 2229
subst 2212 2208 432 2228 2230
+ 288 525
+ 295 773
= 2232 2233
spec 1045 296 1046
spec 2234 445 2235
subst 2207 2209 2095 2231 2236
refl 2203
law 2238
subst 2206 2202 2095 2237 2239
spec 1055 446 1056
subst 2201 2203 2096 2240 2241
refl 2197
law 2243
subst 2200 2196 2096 2242 2244
+ 288 521
= 2246 1087
spec 1045 249 1046
spec 2247 1992 2248
subst 2195 2197 2097 2245 2249
refl 2191
law 2251
subst 2194 2190 2097 2250 2252
spec 1908 1993 1909
subst 2189 2191 2098 2253 2254
refl 2185
law 2256
subst 2188 2184 2098 2255 2257
spec 1064 1994 1065
subst 2183 2185 2099 2258 2259
refl 2179
law 2261
subst 2182 2178 2099 2260 2262
+ 461 1
+ 328 773
= 2264 2265
+ 373 5
+ 2267 1
= 2268 2134
all 2269
spec 23 289 313
spec 2270 285 2271
spec 2266 1995 2272
subst 2094 2179 2100 2263 2273
subst 2094 2100 2021 2177 2274
refl 2090
law 2276
subst 2093 2089 2021 2275 2277
+ 462 1
+ 327 2264
= 2279 2280
spec 1513 447 1514
spec 2281 1995 2282
subst 2016 2090 2022 2278 2283
subst 2016 2022 439 2088 2284
refl 2012
law 2286
subst 2015 2011 439 2285 2287
+ 1997 1
+ 5 2279
= 2289 2290
spec 23 1 313
spec 22 448 2292
spec 2291 1995 2293
subst 2010 2012 440 2288 2294
refl 2006
law 2296
subst 2009 2005 440 2295 2297
+ 1998 1
+ 51 2289
= 2299 2300
spec 1556 1990 1557
spec 2301 1995 2302
subst 2004 2006 441 2298 2303
+ 1991 360
+ 1998 411
= 2306 2299
= 411 1
+ 1754 1127
+ 460 285
+ 245 2310
+ 459 1957
+ 458 2312
+ 2311 2313
= 2314 1
+ 1753 1127
+ 226 2316
+ 2310 2313
+ 245 2318
= 2319 507
= 2318 1
+ 249 446
+ 248 2322
+ 245 2323
+ 459 457
+ 458 2325
+ 460 2326
= 2327 1
+ 245 2322
+ 248 2329
+ 460 2325
+ 458 2331
= 2332 514
+ 460 521
+ 459 523
= 2334 2335
spec 1473 249 1474
spec 2336 446 2337
refl 2330
law 2339
subst 2333 2329 1993 2338 2340
+ 460 514
+ 458 523
= 2342 2343
spec 1473 248 1474
spec 2344 2322 2345
subst 2328 2330 1994 2341 2346
+ 294 1127
+ 245 2348
+ 285 2313
+ 460 2350
= 2351 523
= 2350 1
+ 294 1126
+ 248 2354
+ 285 2312
+ 458 2356
= 2357 514
= 2356 1
+ 249 1956
+ 459 1958
= 2361 521
refl 2360
law 2363
subst 2362 1956 446 1974 2364
spec 803 1125 804
subst 2359 2360 2322 2365 2366
refl 2355
law 2368
subst 2358 2354 2322 2367 2369
spec 812 1126 813
subst 2353 2355 2323 2370 2371
refl 2349
law 2373
subst 2352 2348 2323 2372 2374
+ 2310 1
= 2376 793
spec 1527 294 1528
spec 2377 1127 2378
subst 2321 2349 2324 2375 2379
subst 2321 2324 1994 2347 2380
refl 2317
law 2382
subst 2320 2316 1994 2381 2383
+ 2311 1
+ 245 2376
= 2385 2386
spec 1541 1753 1542
spec 2387 1127 2388
subst 2315 2317 1995 2384 2389
+ 1754 359
+ 2311 410
= 2392 2385
= 410 1
+ 1127 0
add0 1127
law 2396
+ 1127 358
+ 2313 409
+ 2313 1
= 2399 2400
= 409 1
* 882 0
mul0 882
law 2404
= 409 1131
refl 358
law 2407
subst 2406 318 882 1730 2408
subst 2402 2403 0 2405 2409
refl 2398
law 2411
subst 2401 358 0 2410 2412
+ 1 409
= 410 2414
= 403 1
* 1127 51
* 2313 51
= 2418 1
* 1126 51
+ 1822 2420
* 2312 51
+ 1825 2422
= 2423 1
+ 248 2420
+ 458 2422
= 2426 514
= 2422 1
* 1125 51
+ 1833 2429
* 1957 51
+ 1836 2431
= 2432 1
+ 249 2429
+ 459 2431
= 2435 521
= 2431 1
* 296 51
* 295 51
+ 2438 2439
* 333 51
+ 2439 2441
= 2442 1
+ 296 2439
+ 295 2441
= 2445 525
spec 53 295 313
refl 2444
law 2448
subst 2446 2439 295 2447 2449
+ 1 2441
= 2442 2451
spec 53 296 313
refl 2440
law 2454
subst 2452 2438 296 2453 2455
subst 2443 2444 1125 2450 2456
* 1957 1
* 295 1
* 333 1
+ 2459 2460
= 2458 2461
* 864 1
+ 2460 59
= 2463 2464
all 2465
spec 80 296 313
spec 2466 295 2467
spec 2462 51 2468
subst 2437 2440 1125 2457 2469
refl 2434
law 2471
subst 2436 2429 1125 2470 2472
+ 1 2431
= 2432 2474
refl 2430
law 2476
subst 2475 1833 249 1849 2477
subst 2433 2434 1126 2473 2478
* 2312 1
+ 1855 2458
= 2480 2481
spec 1863 1125 1864
spec 2482 51 2483
subst 2428 2430 1126 2479 2484
refl 2425
law 2486
subst 2427 2420 1126 2485 2487
+ 1 2422
= 2423 2489
refl 2421
law 2491
subst 2490 1822 248 1873 2492
subst 2424 2425 1127 2488 2493
* 2313 1
+ 1879 2480
= 2495 2496
spec 1886 1126 1887
spec 2497 51 2498
subst 2419 2421 1127 2494 2499
= 403 52
refl 357
law 2502
subst 2501 321 1127 1258 2503
subst 2416 2417 1127 2500 2504
refl 359
law 2506
subst 2415 357 1127 2505 2507
subst 2394 2398 2395 2413 2508
subst 2394 2395 1127 2397 2509
refl 2391
law 2511
subst 2393 359 1127 2510 2512
+ 1 410
= 411 2514
= 397 1
+ 1754 0
add0 1754
law 2518
+ 1754 355
+ 2311 396
= 2521 2385
= 396 1
* 878 0
mul0 878
law 2525
= 396 1131
refl 355
law 2528
subst 2527 344 878 1937 2529
subst 2523 2524 0 2526 2530
refl 2520
law 2532
subst 2522 355 0 2531 2533
+ 1 396
= 397 2535
= 391 1
* 1754 51
* 2311 51
= 2539 1
* 1753 51
+ 1292 2541
* 2310 51
+ 1295 2543
= 2544 1
+ 226 2541
+ 245 2543
= 2547 507
= 2543 1
* 294 51
+ 1295 2550
+ 1305 1834
= 2552 1
+ 245 2550
+ 460 1834
= 2555 523
spec 53 294 313
refl 2554
law 2558
subst 2556 2550 294 2557 2559
+ 1 1834
= 2552 2561
refl 2551
law 2563
subst 2562 1295 245 1354 2564
subst 2553 2554 1753 2560 2565
* 2310 1
* 285 1
+ 1360 2568
= 2567 2569
spec 1369 294 1370
spec 2570 51 2571
subst 2549 2551 1753 2566 2572
refl 2546
law 2574
subst 2548 2541 1753 2573 2575
+ 1 2543
= 2544 2577
refl 2542
law 2579
subst 2578 1292 226 1379 2580
subst 2545 2546 1754 2576 2581
* 2311 1
+ 1385 2567
= 2583 2584
spec 1392 1753 1393
spec 2585 51 2586
subst 2540 2542 1754 2582 2587
= 391 52
refl 354
law 2590
subst 2589 347 1754 1808 2591
subst 2537 2538 1754 2588 2592
refl 356
law 2594
subst 2536 354 1754 2593 2595
subst 2516 2520 2517 2534 2596
subst 2516 2517 1754 2519 2597
refl 360
law 2599
subst 2515 356 1754 2598 2600
subst 2308 2391 2309 2513 2601
subst 2308 2309 1995 2390 2602
refl 2305
law 2604
subst 2307 360 1995 2603 2605
+ 1 411
= 412 2607
= 365 1
+ 51 448
+ 2610 1
+ 51 462
+ 2612 5
= 2613 1
+ 448 1
+ 51 2615
+ 462 5
+ 51 2617
= 2618 494
= 2617 1
+ 1 447
+ 287 2621
spec 1487 447 1494
+ 447 1
+ 287 2624
+ 461 5
+ 327 2626
= 2627 646
= 2626 1
+ 289 1770
+ 328 8
+ 5 648
= 2631 2632
spec 2138 1 2139
spec 2633 285 2634
+ 289 769
+ 288 5
+ 328 2637
= 2638 648
spec 1032 1 1033
refl 2636
law 2641
subst 2639 769 1770 2640 2642
spec 2266 1 2272
subst 2629 2636 2630 2643 2644
subst 2629 2630 2621 2635 2645
refl 2625
law 2647
subst 2628 2624 2621 2646 2648
spec 2281 1 2282
subst 2620 2625 2622 2649 2650
subst 2620 2622 1990 2623 2651
refl 2616
law 2653
subst 2619 2615 1990 2652 2654
+ 2612 1
+ 51 2279
= 2656 2657
spec 1556 448 1557
spec 2658 1 2659
subst 2614 2616 1991 2655 2660
= 365 13
= 331 1
+ 448 51
+ 462 51
= 2665 1
+ 51 447
+ 287 2667
spec 1596 447 1597
+ 447 51
+ 287 2670
+ 461 51
+ 327 2672
= 2673 646
= 2672 1
+ 51 285
+ 289 2676
+ 328 494
+ 51 648
= 2678 2679
spec 2138 51 2139
spec 2680 285 2681
+ 285 51
+ 289 2683
+ 288 51
+ 328 2685
= 2686 648
spec 1032 51 1033
refl 2684
law 2689
subst 2687 2683 2676 2688 2690
spec 2266 51 2272
subst 2675 2684 2677 2691 2692
subst 2675 2677 2667 2682 2693
refl 2671
law 2695
subst 2674 2670 2667 2694 2696
spec 2281 51 2282
subst 2666 2671 2668 2697 2698
subst 2666 2668 2610 2669 2699
s 448
= 1 2665
+ 448 0
s 2703
+ 462 0
s 2705
= 2706 175
add0 448
law 2708
refl 2704
law 2710
subst 2707 2703 448 2709 2711
addS 448 0
law 2713
subst 2666 2704 2701 2712 2714
refl 2664
law 2716
subst 2702 2664 2701 2715 2717
= 331 175
refl 292
law 2720
subst 2719 291 448 1049 2721
subst 2663 2701 2664 2718 2722
subst 2663 2664 2610 2700 2723
refl 293
law 2725
subst 2662 292 2610 2724 2726
subst 2609 2611 1991 2661 2727
refl 362
law 2729
subst 2608 293 1991 2728 2730
subst 413 2305 1996 2606 2731
subst 413 1996 441 2304 2732
subst 413 441 414 1989 2733
subst 413 414 363 430 2734
mp 364 387 2735
intro 2736
+ 52 421
+ 419 2738
+ 403 1131
+ 397 2740
= 2739 2741
= 1 408
subst 2743 318 321 313 1728
+ 52 418
+ 403 421
+ 2745 2746
+ 391 1131
+ 2748 2746
= 2747 2749
= 1 395
subst 2751 344 347 313 1935
+ 354 348
+ 357 351
+ 2753 2754
refl 2755
law 2756
subst 2750 347 344 2752 2757
subst 2742 321 318 2744 2758
mp 361 2737 2759
mp 299 340 2760
intro 2761
mp 339 313 2762
intro 2763
gen 2764
mp 324 313 2765
intro 2766
dne 2767
intro 2768
s 121
+ 2770 1
= 2771 106
imp 2772 83
all 2773
imp 2774 83
s 294
+ 2776 1
= 2777 121
imp 2778 83
all 2779
imp 2780 83
s 400
+ 2782 1
= 2783 5
imp 2784 83
all 2785
imp 2786 83
* 5 294
+ 404 2788
s 2789
+ 2790 1
+ 248 401
= 2791 2792
imp 2793 83
all 2794
imp 2795 83
imp 2787 2796
imp 2781 2797
+ 285 5
s 285
+ 2800 1
= 2801 294
imp 2802 83
all 2803
imp 2804 83
* 5 285
+ 458 2806
s 2807
+ 2808 1
* 17 285
+ 2788 2810
= 2809 2811
imp 2812 83
all 2813
imp 2814 83
imp 168 2815
imp 2805 2816
all 2817
= 240 285
imp 2819 83
all 2820
imp 2821 83
+ 2810 226
s 2823
+ 2824 1
+ 2806 249
= 2825 2826
imp 2827 83
all 2828
imp 2829 83
imp 168 2830
imp 2822 2831
all 2832
all 2833
spec 277 17 313
spec 2834 106 2835
spec 2818 773 2836
spec 2798 2799 2837
= 7 121
imp 2839 83
all 2840
imp 2841 83
+ 106 0
= 1 121
+ 121 0
= 1 2845
add0 106
law 2847
refl 2843
law 2849
subst 2846 2843 106 2848 2850
refl 106
law 2852
subst 2844 106 2843 2851 2853
+ 294 0
s 2855
+ 2856 1
= 2857 5
imp 2858 83
all 2859
imp 2860 83
+ 17 0
= 1 106
= 1 2843
add0 17
law 2865
refl 2862
law 2867
subst 2864 2862 17 2866 2868
refl 17
law 2870
subst 2863 17 2862 2869 2871
subst 2861 2862 17 2872 313
subst 2842 2843 106 2854 2873
mp 2775 2838 2874
mp 310 2875 313
mp 325 2769 2876
intro 2877
mp 312 313 2878
intro 313
imp 2796 2787
imp 2781 2881
imp 2815 168
imp 2805 2883
all 2884
imp 2830 168
imp 2822 2886
all 2887
all 2888
spec 283 17 313
spec 2889 106 2890
spec 2885 773 2891
spec 2882 2799 2892
mp 2775 2893 2874
mp 325 2894 313
mp 310 2880 2895
intro 2896
+ 407 1
= 2898 402
imp 2899 83
all 2900
imp 2901 83
spec 2900 1 313
+ 355 354
* 293 51
* 298 0
+ 2905 2906
+ 2904 2907
+ 348 345
* 298 51
* 293 0
+ 2910 2911
+ 2909 2912
= 2908 2913
+ 318 2913
+ 321 2913
= 2915 2916
+ 408 1
+ 402 1
= 2918 2919
= 408 402
imp 2920 2921
+ 371 106
* 2923 294
+ 326 121
* 2925 285
+ 2924 2926
s 2927
+ 2928 17
+ 2929 1
= 2930 8
= 2929 5
imp 2931 2932
all 2933
spec 40 318 313
spec 2934 321 2935
spec 2922 2913 2936
mp 2917 2937 313
intro 2938
+ 418 417
* 335 51
* 365 0
+ 2941 2942
+ 2940 2943
+ 408 2944
= 2945 1
+ 321 2908
+ 402 2944
= 2919 2948
+ 396 391
* 365 51
* 335 0
+ 2951 2952
+ 2950 2953
= 1 2954
refl 2908
law 2956
subst 2955 2908 2913 313 2957
refl 2916
law 2959
subst 2949 2913 2908 2958 2960
+ 402 2954
= 1 2962
= 2962 1
+ 226 589
+ 1 2965
+ 51 2966
+ 1127 2967
+ 245 598
+ 5 2969
+ 51 2970
+ 2313 2971
= 2972 1
+ 226 437
+ 1 2974
+ 51 2975
+ 248 2976
+ 295 481
+ 460 2978
+ 459 2979
+ 245 2980
+ 5 2981
+ 51 2982
+ 458 2983
= 2984 1
+ 248 2975
+ 51 2986
+ 458 2982
+ 51 2988
= 2989 494
= 2988 1
+ 248 2974
+ 1 2992
+ 458 2981
+ 5 2994
= 2995 8
spec 914 437 922
refl 2993
law 2998
subst 2996 2992 439 2997 2999
spec 929 2974 930
subst 2991 2993 440 3000 3001
refl 2987
law 3003
subst 2990 2986 440 3002 3004
spec 938 2975 939
subst 2985 2987 441 3005 3006
+ 1126 2967
+ 248 3008
+ 2312 2971
+ 458 3010
= 3011 514
= 3010 1
+ 226 436
+ 1 3014
+ 51 3015
+ 249 3016
+ 245 2979
+ 5 3018
+ 51 3019
+ 459 3020
= 3021 1
+ 249 3015
+ 51 3023
+ 459 3019
+ 51 3025
= 3026 494
= 3025 1
+ 249 3014
+ 1 3029
+ 459 3018
+ 5 3031
= 3032 8
spec 970 436 978
refl 3030
law 3035
subst 3033 3029 2974 3034 3036
spec 985 3014 986
subst 3028 3030 2975 3037 3038
refl 3024
law 3040
subst 3027 3023 2975 3039 3041
spec 994 3015 995
subst 3022 3024 2976 3042 3043
+ 1125 2967
+ 249 3045
+ 1957 2971
+ 459 3047
= 3048 521
= 3047 1
+ 226 471
+ 1 3051
+ 51 3052
+ 296 3053
+ 245 482
+ 5 3055
+ 51 3056
+ 295 3057
= 3058 1
+ 296 3052
+ 51 3060
+ 295 3056
+ 51 3062
= 3063 494
= 3062 1
+ 296 3051
+ 1 3066
+ 295 3055
+ 5 3068
= 3069 8
= 3068 1
+ 226 517
+ 245 519
= 3073 507
refl 3072
law 3075
subst 3074 517 436 535 3076
spec 559 471 560
subst 3071 3072 3014 3077 3078
refl 3067
law 3080
subst 3070 3066 3014 3079 3081
spec 568 3051 569
subst 3065 3067 3015 3082 3083
refl 3061
law 3085
subst 3064 3060 3015 3084 3086
spec 577 3052 578
subst 3059 3061 3016 3087 3088
+ 295 2967
+ 296 3090
+ 333 2971
+ 295 3092
= 3093 525
= 3092 1
+ 295 2966
+ 51 3096
+ 333 2970
+ 51 3098
= 3099 494
= 3098 1
+ 295 2965
+ 1 3102
+ 333 2969
+ 5 3104
= 3105 8
= 3104 1
+ 226 630
+ 245 632
= 3109 507
refl 3108
law 3111
subst 3110 630 471 678 3112
spec 702 589 703
subst 3107 3108 3051 3113 3114
refl 3103
law 3116
subst 3106 3102 3051 3115 3117
spec 531 2965 709
subst 3101 3103 3052 3118 3119
refl 3097
law 3121
subst 3100 3096 3052 3120 3122
spec 717 2966 718
subst 3095 3097 3053 3123 3124
refl 3091
law 3126
subst 3094 3090 3053 3125 3127
+ 1957 1
+ 295 529
= 3129 3130
spec 867 295 868
spec 3131 2967 3132
subst 3050 3091 3054 3128 3133
subst 3050 3054 3016 3089 3134
refl 3046
law 3136
subst 3049 3045 3016 3135 3137
+ 2312 1
+ 459 3129
= 3139 3140
spec 1092 1125 1093
spec 3141 2967 3142
subst 3013 3046 3017 3138 3143
subst 3013 3017 2976 3044 3144
refl 3009
law 3146
subst 3012 3008 2976 3145 3147
+ 458 3139
= 2400 3149
spec 1107 1126 1108
spec 3150 2967 3151
subst 2973 3009 2977 3148 3152
subst 2973 2977 441 3007 3153
+ 1127 2908
+ 2313 2954
= 3156 2400
= 2954 1
+ 1754 1991
+ 2311 1998
= 3160 1
+ 1 589
+ 51 3162
+ 226 3163
+ 5 598
+ 51 3165
+ 245 3166
= 3167 1
+ 226 3162
+ 51 3169
+ 245 3165
+ 51 3171
= 3172 494
spec 1453 589 1459
refl 3170
law 3175
subst 3173 3169 2966 3174 3176
spec 1570 3162 1571
subst 3168 3170 2967 3177 3178
+ 1753 1991
+ 226 3180
+ 2310 1998
+ 245 3182
= 3183 507
= 3182 1
+ 1 588
+ 51 3186
+ 245 3187
+ 5 597
+ 51 3189
+ 460 3190
= 3191 1
+ 245 3186
+ 51 3193
+ 460 3189
+ 51 3195
= 3196 494
spec 1456 588 1475
refl 3194
law 3199
subst 3197 3193 3162 3198 3200
spec 1583 3186 1584
subst 3192 3194 3163 3201 3202
+ 294 1991
+ 245 3204
+ 285 1998
+ 460 3206
= 3207 523
= 3206 1
+ 294 1990
+ 51 3210
+ 285 1997
+ 51 3212
= 3213 494
= 3212 1
+ 1 757
+ 5 759
= 3217 8
refl 3216
law 3219
subst 3218 757 588 788 3220
spec 830 448 831
subst 3215 3216 3186 3221 3222
refl 3211
law 3224
subst 3214 3210 3186 3223 3225
spec 839 1990 840
subst 3209 3211 3187 3226 3227
refl 3205
law 3229
subst 3208 3204 3187 3228 3230
spec 2377 1991 2378
subst 3185 3205 3188 3231 3232
subst 3185 3188 3163 3203 3233
refl 3181
law 3235
subst 3184 3180 3163 3234 3236
spec 2387 1991 2388
subst 3161 3181 3164 3237 3238
subst 3161 3164 2967 3179 3239
+ 1754 2907
+ 2311 2953
= 3242 2385
= 2953 1
+ 1991 0
add0 1991
law 3246
+ 1991 2906
+ 1998 2952
= 3249 2299
= 2952 1
* 446 0
mul0 446
law 3253
= 2952 1131
refl 2906
law 3256
subst 3255 298 446 1983 3257
subst 3251 3252 0 3254 3258
refl 3248
law 3260
subst 3250 2906 0 3259 3261
+ 1 2952
= 2953 3263
= 2951 1
* 1991 51
* 1998 51
= 3267 1
* 1990 51
+ 1272 3269
* 1997 51
+ 1272 3271
= 3272 1
+ 51 3269
+ 51 3271
= 3275 494
= 3271 1
* 448 51
+ 52 3278
* 462 51
+ 1284 3280
= 3281 1
+ 1 3278
+ 5 3280
= 3284 8
= 3280 1
* 447 51
+ 1313 3287
* 461 51
+ 1316 3289
= 3290 1
+ 287 3287
+ 327 3289
= 3293 646
= 3289 1
+ 1314 1834
+ 1317 1837
= 3297 1
+ 289 1834
+ 328 1837
= 3300 648
refl 3299
law 3302
subst 3301 1834 285 1843 3303
= 3297 1847
refl 3296
law 3306
subst 3305 1314 289 1323 3307
subst 3298 3299 447 3304 3308
* 461 1
+ 1336 1856
= 3310 3311
* 2267 1
* 373 1
+ 3314 59
= 3313 3315
all 3316
spec 80 289 313
spec 3317 285 3318
spec 3312 51 3319
subst 3295 3296 447 3309 3320
refl 3292
law 3322
subst 3294 3287 447 3321 3323
+ 1 3289
= 3290 3325
refl 3288
law 3327
subst 3326 1313 287 1329 3328
subst 3291 3292 448 3324 3329
* 462 1
+ 1335 3310
= 3331 3332
spec 1344 447 1345
spec 3333 51 3334
subst 3286 3288 448 3330 3335
refl 3283
law 3337
subst 3285 3278 448 3336 3338
+ 1 3280
= 3281 3340
refl 3279
law 3342
subst 3341 52 1 1402 3343
subst 3282 3283 1990 3339 3344
* 1997 1
+ 59 3331
= 3346 3347
spec 79 448 1410
spec 3348 51 3349
subst 3277 3279 1990 3345 3350
refl 3274
law 3352
subst 3276 3269 1990 3351 3353
+ 1 3271
= 3272 3355
refl 3270
law 3357
subst 3356 1272 51 1419 3358
subst 3273 3274 1991 3354 3359
* 1998 1
+ 55 3346
= 3361 3362
spec 1431 1990 1432
spec 3363 51 3364
subst 3268 3270 1991 3360 3365
= 2951 52
refl 2905
law 3368
subst 3367 293 1991 2728 3369
subst 3265 3266 1991 3366 3370
refl 2907
law 3372
subst 3264 2905 1991 3371 3373
subst 3244 3248 3245 3262 3374
subst 3244 3245 1991 3247 3375
refl 3241
law 3377
subst 3243 2907 1991 3376 3378
+ 1 2953
= 2954 3380
= 2950 1
+ 0 1754
spec 3 1754 313
+ 0 354
+ 0 391
= 3386 2
refl 3385
law 3388
subst 3387 354 1754 2593 3389
+ 1 391
= 2950 3391
refl 2904
law 3393
subst 3392 355 0 2531 3394
subst 3382 3385 3383 3390 3395
subst 3382 3383 1754 3384 3396
subst 3381 2904 1754 3397 2957
subst 3158 3241 3159 3379 3398
subst 3158 3159 2967 3240 3399
refl 3155
law 3401
subst 3157 2908 2967 3400 3402
+ 1 2954
= 2962 3404
refl 2947
law 3406
subst 3405 321 1127 1258 3407
subst 2964 3155 2968 3403 3408
subst 2964 2968 441 3154 3409
subst 2963 2947 441 3410 3407
+ 249 2095
+ 248 3412
+ 882 3413
+ 459 2101
+ 458 3415
+ 889 3416
= 3417 1
+ 881 3413
+ 51 3419
+ 888 3416
+ 51 3421
= 3422 494
= 3421 1
+ 880 3413
+ 1 3425
+ 887 3416
+ 5 3427
= 3428 8
= 3427 1
+ 879 3413
+ 226 3431
+ 886 3416
+ 245 3433
= 3434 507
= 3433 1
+ 249 435
+ 248 3437
+ 245 3438
+ 459 2978
+ 458 3440
+ 460 3441
= 3442 1
+ 245 3437
+ 248 3444
+ 460 3440
+ 458 3446
= 3447 514
spec 2336 435 2337
refl 3445
law 3450
subst 3448 3444 437 3449 3451
spec 2344 3437 2345
subst 3443 3445 438 3452 3453
+ 290 3413
+ 245 3455
+ 329 3416
+ 460 3457
= 3458 523
= 3457 1
+ 249 2017
+ 248 3461
+ 287 3462
+ 459 2023
+ 458 3464
+ 327 3465
= 3466 1
+ 287 3461
+ 248 3468
+ 327 3464
+ 458 3470
= 3471 514
= 3470 1
+ 249 2048
+ 459 2050
= 3475 521
refl 3474
law 3477
subst 3476 2048 435 2057 3478
spec 2068 2017 2069
subst 3473 3474 3437 3479 3480
refl 3469
law 3482
subst 3472 3468 3437 3481 3483
spec 2077 3461 2078
subst 3467 3469 3438 3484 3485
+ 289 3413
+ 287 3487
+ 328 3416
+ 327 3489
= 3490 646
= 3489 1
+ 289 3412
+ 248 3493
+ 328 3415
+ 458 3495
= 3496 514
= 3495 1
+ 249 2126
+ 459 2128
= 3500 521
refl 3499
law 3502
subst 3501 2126 2017 2141 3503
spec 2156 2095 2157
subst 3498 3499 3461 3504 3505
refl 3494
law 3507
subst 3497 3493 3461 3506 3508
spec 2165 3412 2166
subst 3492 3494 3462 3509 3510
refl 3488
law 3512
subst 3491 3487 3462 3511 3513
spec 1510 3413 1515
subst 3460 3488 3463 3514 3515
subst 3460 3463 3438 3486 3516
refl 3456
law 3518
subst 3459 3455 3438 3517 3519
spec 1524 3413 1529
subst 3436 3456 3439 3520 3521
subst 3436 3439 438 3454 3522
refl 3432
law 3524
subst 3435 3431 438 3523 3525
spec 1538 3413 1543
subst 3430 3432 439 3526 3527
refl 3426
law 3529
subst 3429 3425 439 3528 3530
+ 888 1
+ 5 1536
= 3532 3533
spec 22 880 2292
spec 3534 3413 3535
subst 3424 3426 440 3531 3536
refl 3420
law 3538
subst 3423 3419 440 3537 3539
+ 51 3532
= 1122 3541
spec 1556 881 1557
spec 3542 3413 3543
subst 3418 3420 441 3540 3544
+ 882 2913
+ 889 2944
= 3547 1122
= 2944 1
+ 878 446
+ 885 457
= 3551 1
+ 877 446
+ 248 3553
+ 884 457
+ 458 3555
= 3556 514
= 3555 1
+ 249 2202
+ 459 2204
= 3560 521
refl 3559
law 3562
subst 3561 2202 2095 2237 3563
spec 1088 446 1094
subst 3558 3559 3412 3564 3565
refl 3554
law 3567
subst 3557 3553 3412 3566 3568
spec 1103 446 1109
subst 3552 3554 3413 3569 3570
+ 878 2912
+ 885 2943
= 3573 1101
= 2943 1
+ 446 0
add0 446
law 3577
+ 446 2911
+ 457 2942
= 3580 861
= 2942 1
* 1991 0
mul0 1991
law 3584
= 2942 1131
refl 2911
law 3587
subst 3586 293 1991 2728 3588
subst 3582 3583 0 3585 3589
refl 3579
law 3591
subst 3581 2911 0 3590 3592
+ 1 2942
= 2943 3594
= 2941 1
* 446 51
* 457 51
= 3598 1
* 445 51
+ 2438 3600
* 456 51
+ 2439 3602
= 3603 1
+ 296 3600
+ 295 3602
= 3606 525
= 3602 1
+ 2439 2550
+ 2441 1834
= 3610 1
+ 295 2550
+ 333 1834
= 3613 529
refl 3612
law 3615
subst 3614 2550 294 2557 3616
= 3610 2561
refl 3609
law 3619
subst 3618 2439 295 2447 3620
subst 3611 3612 445 3617 3621
* 456 1
+ 2460 2568
= 3623 3624
* 849 1
* 652 1
+ 3627 59
= 3626 3628
all 3629
spec 80 295 313
spec 3630 294 3631
spec 3625 51 3632
subst 3608 3609 445 3622 3633
refl 3605
law 3635
subst 3607 3600 445 3634 3636
+ 1 3602
= 3603 3638
refl 3601
law 3640
subst 3639 2438 296 2453 3641
subst 3604 3605 446 3637 3642
* 457 1
+ 2459 3623
= 3644 3645
spec 2466 445 2467
spec 3646 51 3647
subst 3599 3601 446 3643 3648
= 2941 52
refl 2910
law 3651
subst 3650 298 446 1983 3652
subst 3596 3597 446 3649 3653
refl 2912
law 3655
subst 3595 2910 446 3654 3656
subst 3575 3579 3576 3593 3657
subst 3575 3576 446 3578 3658
refl 3572
law 3660
subst 3574 2912 446 3659 3661
+ 1 2943
= 2944 3663
= 2940 1
+ 0 878
spec 3 878 313
+ 0 345
+ 0 417
= 3669 2
refl 3668
law 3671
subst 3670 345 878 1941 3672
+ 1 417
= 2940 3674
refl 2909
law 3676
subst 3675 348 0 1812 3677
subst 3665 3668 3666 3673 3678
subst 3665 3666 878 3667 3679
refl 2913
law 3681
subst 3664 2909 878 3680 3682
subst 3549 3572 3550 3662 3683
subst 3549 3550 3413 3571 3684
refl 3546
law 3686
subst 3548 2913 3413 3685 3687
+ 1 2944
= 2945 3689
refl 2915
law 3691
subst 3690 318 882 1730 3692
subst 2946 3546 3414 3688 3693
subst 2946 3414 441 3545 3694
subst 2946 441 2947 3411 3695
subst 2946 2947 2916 2961 3696
mp 2917 2939 3697
intro 3698
+ 52 2952
+ 2950 3700
+ 2941 1131
+ 2940 3702
= 3701 3703
= 1 365
subst 3705 293 298 313 2726
+ 1131 391
+ 2941 2952
+ 3707 3708
+ 418 52
+ 3710 3708
= 3709 3711
+ 348 354
+ 2910 2906
+ 3713 3714
refl 3715
law 3716
subst 3712 347 344 2752 3717
subst 3704 298 293 3706 3718
mp 2914 3699 3719
mp 322 2903 3720
intro 3721
mp 2902 313 3722
intro 3723
gen 3724
mp 301 313 3725
intro 3726
dne 3727
mp 325 2897 3728
intro 3729
mp 311 2879 3730
intro 3731
intro 3732
intro 3733
gen 3734
gen 3735
gen 3736
gen 3737
gen 3738
gen 3739
gen 3740
gen 3741
intro 3742
= 17 1
imp 3744 83
= 240 5
imp 3746 83
all 3747
imp 3748 83
imp 3745 3749
imp 115 3750
spec 192 5 313
spec 3751 1 3752
mp 102 3753 313
+ 460 245
s 3755
+ 3756 1
= 3757 5
imp 3758 83
all 3759
imp 3760 83
= 246 1
imp 3762 83
imp 3761 3763
spec 171 228 313
spec 3764 231 3765
mp 272 3766 313
+ 1244 226
+ 248 229
= 3768 3769
= 1 17
refl 5
law 3772
subst 3771 5 1 313 3773
+ 229 227
refl 3775
law 3776
subst 3770 1 5 3774 3777
mp 232 3767 3778
intro 3779
mp 169 3754 3780
intro 3781
= 2771 294
imp 3783 83
all 3784
imp 3785 83
+ 460 248
+ 3787 1
+ 2788 459
= 3788 3789
imp 3790 83
all 3791
imp 3792 83
imp 3793 115
imp 3786 3794
= 2777 285
imp 3796 83
all 3797
imp 3798 83
+ 2810 2788
+ 3800 1
+ 2806 458
= 3801 3802
imp 3803 83
all 3804
imp 3805 83
imp 3806 102
imp 3799 3807
all 3808
= 240 288
imp 3810 83
all 3811
imp 3812 83
* 17 288
+ 3814 226
+ 3815 1
* 5 288
+ 3817 249
= 3816 3818
imp 3819 83
all 3820
imp 3821 83
imp 3822 102
imp 3813 3823
all 3824
all 3825
spec 265 106 313
spec 3826 17 3827
spec 3809 5 3828
spec 3795 1 3829
mp 244 3830 313
= 247 267
imp 3832 83
all 3833
imp 3834 83
+ 3755 1
= 3836 3756
imp 3837 83
all 3838
imp 3839 83
= 3836 5
imp 3841 83
all 3842
imp 3843 83
imp 3761 3844
imp 3840 3845
+ 1363 460
+ 3847 1
= 3848 17
imp 3849 83
all 3850
imp 3851 83
= 3848 5
imp 3853 83
all 3854
imp 3855 83
imp 102 3856
imp 3852 3857
all 3858
s 228
spec 119 228 313
spec 3859 3860 3861
spec 3846 231 3862
spec 96 228 313
mp 3835 3863 3864
mp 272 3865 313
mp 254 3831 3866
mp 102 3782 3867
intro 3868
intro 3869
gen 3870
gen 3871
gen 3872
gen 3873
mp 284 3743 3874
intro 3875
imp 232 83
imp 3763 3761
imp 3844 3878
spec 192 228 313
spec 3879 231 3880
mp 254 3881 313
imp 3749 3745
spec 171 5 313
spec 3883 1 3884
mp 168 3885 313
= 121 106
imp 3887 83
+ 245 229
+ 1244 249
= 3889 3890
imp 3891 3744
imp 3888 3892
= 294 121
imp 3894 83
+ 2788 1244
+ 1197 248
= 3896 3897
imp 3898 98
imp 3895 3899
all 3900
= 285 17
imp 3902 83
+ 2806 227
* 1 285
+ 3905 230
= 3904 3906
imp 3907 98
imp 3903 3908
all 3909
all 3910
spec 237 106 313
spec 3911 17 3912
spec 3901 5 3913
spec 3893 1 3914
mp 225 3915 313
mp 232 3916 313
mp 98 3886 3917
intro 3918
mp 3877 3882 3919
intro 3920
imp 115 3793
imp 3786 3922
imp 102 3806
imp 3799 3924
all 3925
imp 102 3822
imp 3813 3927
all 3928
all 3929
spec 259 106 313
spec 3930 17 3931
spec 3926 5 3932
spec 3923 1 3933
mp 244 3934 313
= 25 150
imp 3936 83
all 3937
imp 3938 83
= 107 239
imp 3940 83
all 3941
imp 3942 83
imp 3749 115
imp 3943 3944
= 122 17
imp 3946 83
all 3947
imp 3948 83
= 122 5
imp 3950 83
all 3951
imp 3952 83
imp 102 3953
imp 3949 3954
all 3955
spec 119 5 313
spec 3956 6 3957
spec 3945 1 3958
spec 96 5 313
mp 3939 3959 3960
mp 168 3961 313
mp 102 3935 3962
mp 254 3921 3963
intro 3964
= 17 106
= 2771 5
imp 3967 83
all 3968
imp 3969 83
= 106 1
imp 3971 83
imp 3970 3972
spec 171 17 313
spec 3973 106 3974
mp 244 3975 313
subst 2844 106 17 313 2853
mp 3966 3976 3977
intro 3978
mp 225 3965 3979
intro 3980
intro 3981
gen 3982
gen 3983
gen 3984
gen 3985
mp 278 3876 3986
intro 3987
+ 106 175
= 3989 121
+ 249 226
+ 202 3991
= 3992 246
+ 203 3991
= 3994 250
+ 459 245
+ 213 3996
+ 3997 1
+ 215 3996
= 3998 3999
imp 4000 83
all 4001
imp 4002 83
* 121 6
+ 4004 1
= 4005 213
imp 4006 83
all 4007
imp 4008 83
imp 4009 126
* 294 6
+ 4011 1
= 4012 215
imp 4013 83
all 4014
imp 4015 83
+ 294 1
= 4017 17
imp 4018 83
all 4019
imp 4020 83
imp 4016 4021
all 4022
spec 222 17 313
spec 4023 5 4024
spec 4010 1 4025
mp 219 4026 313
intro 4027
* 121 150
+ 4029 5
+ 4030 1
* 106 150
+ 4032 5
= 4031 4033
imp 4034 83
all 4035
imp 4036 83
+ 4029 1
= 4038 4032
imp 4039 83
all 4040
imp 4041 83
imp 4037 4042
* 294 239
+ 4044 5
+ 4045 1
= 4046 18
imp 4047 83
all 4048
imp 4049 83
+ 4044 1
= 4051 17
imp 4052 83
all 4053
imp 4054 83
imp 4050 4055
all 4056
spec 148 202 313
spec 4057 203 4058
spec 4043 3991 4059
mp 4003 4060 313
mp 219 4028 4061
intro 4062
+ 971 460
+ 4032 4064
= 8 4065
imp 4066 83
all 4067
imp 4068 83
= 1 3997
refl 3992
law 4071
subst 4070 3992 246 313 4072
= 1 3999
refl 3994
law 4075
subst 4074 3994 250 313 4076
subst 3856 250 3994 4077 313
subst 4069 246 3992 4073 4078
mp 4003 4063 4079
intro 4080
+ 70 459
= 3999 4082
= 1 294
+ 121 6
= 1 4085
refl 3989
law 4087
subst 4086 3989 121 313 4088
refl 121
law 4090
subst 4084 121 3989 4089 4091
= 3999 1
+ 226 249
+ 5 4094
+ 64 4095
* 5 3989
+ 4097 249
* 17 4085
+ 4099 459
= 1 4100
= 4100 1
+ 5 226
+ 64 4103
+ 4104 249
+ 17 245
+ 230 4106
+ 4107 459
= 4108 1
+ 4103 249
+ 64 4110
+ 4106 459
+ 230 4112
+ 230 1
= 4113 4114
+ 4106 1
+ 17 507
= 4116 4117
+ 106 8
= 141 4119
all 4120
spec 23 5 313
spec 4121 226 4122
spec 4118 249 4123
refl 4111
law 4125
subst 4115 4110 4095 4124 4126
+ 4107 1
+ 230 4116
= 4128 4129
+ 249 5
+ 4131 1
+ 249 8
= 4132 4133
all 4134
spec 23 64 313
spec 4135 4103 4136
spec 4130 249 4137
subst 4109 4111 4096 4127 4138
= 4100 1915
= 4099 1
+ 1 106
+ 51 4142
* 5 4143
+ 5 121
+ 51 4145
* 17 4146
= 4147 1
+ 64 226
+ 5 4149
+ 17 4114
+ 230 25
= 4151 4152
+ 5 107
= 4119 4154
all 4155
spec 34 5 313
spec 4156 64 4157
spec 4153 226 4158
* 5 4142
+ 1284 4160
* 17 51
* 17 4145
+ 4162 4163
= 4164 1
+ 5 4160
+ 17 4163
= 4167 25
= 4163 1
+ 59 226
+ 69 245
+ 1 245
= 4171 4172
= 70 227
spec 66 5 313
spec 4174 1 4175
refl 4170
law 4177
subst 4173 59 64 4176 4178
* 106 8
+ 129 1189
= 4180 4181
all 4182
spec 74 5 313
spec 4183 1 4184
spec 72 106 4185
subst 4169 4170 4149 4179 4186
refl 4166
law 4188
subst 4168 4160 4149 4187 4189
+ 1 4163
= 4164 4191
spec 53 5 313
refl 4161
law 4194
subst 4192 1284 5 4193 4195
subst 4165 4166 4150 4190 4196
* 17 494
+ 4162 70
= 4198 4199
spec 4183 51 4184
spec 4200 4142 4201
subst 4148 4161 4150 4197 4202
subst 4148 4150 4104 4159 4203
= 4099 70
= 4085 1
+ 106 494
+ 121 1427
= 4208 1
+ 51 107
+ 51 1234
= 4211 494
+ 1 121
= 122 4213
spec 15 106 313
spec 4214 1 4215
refl 4210
law 4217
subst 4212 107 4142 4216 4218
+ 121 494
+ 51 122
= 4220 4221
+ 294 8
+ 5 4017
= 4223 4224
all 4225
spec 34 106 313
spec 4226 51 4227
spec 4222 1 4228
subst 4209 4210 4143 4219 4229
= 4085 122
= 6 1
+ 1 51
spec 15 1 313
spec 14 51 4234
+ 5 51
= 1 4236
= 4236 1
+ 1 0
s 4239
+ 5 0
s 4241
= 4242 175
add0 1
law 4244
refl 4240
law 4246
subst 4243 4239 1 4245 4247
addS 1 0
law 4249
subst 4238 4240 175 4248 4250
refl 4233
law 4252
subst 4237 4233 175 4251 4253
subst 4232 4233 494 4235 4254
subst 4231 175 494 4255 4088
subst 4206 4207 4143 4230 4256
refl 4097
law 4258
subst 4205 3989 4143 4257 4259
subst 4141 4144 4104 4204 4260
refl 4098
law 4262
subst 4140 4097 4104 4261 4263
subst 4102 4105 4096 4139 4264
subst 4101 4098 4096 4265 4263
+ 64 5
+ 4267 4094
+ 230 17
+ 4269 1
= 4270 4152
spec 4135 5 4136
spec 4271 4094 4272
+ 4267 3991
+ 4269 3996
= 4275 4270
spec 1916 226 1917
refl 4274
law 4278
subst 4276 3991 4094 4277 4279
+ 1 3996
= 3999 4281
= 215 1
* 5 494
* 17 1427
= 4285 1
+ 5 64
= 25 42
spec 15 5 313
spec 4288 64 4289
+ 1284 59
+ 4162 69
= 4292 1
+ 5 59
+ 17 69
= 4295 25
refl 4294
law 4297
subst 4296 59 64 4176 4298
+ 1 69
= 4292 4300
refl 4291
law 4302
subst 4301 1284 5 4193 4303
subst 4293 4294 4287 4299 4304
spec 4200 1 4201
subst 4286 4291 4287 4305 4306
subst 4286 4287 4267 4290 4307
= 215 70
refl 203
law 4310
subst 4309 175 494 4255 4311
subst 4283 4284 4267 4308 4312
subst 4282 203 4267 4313 4076
subst 4093 4274 4268 4280 4314
subst 4093 4268 4096 4273 4315
subst 4093 4096 4098 4266 4316
subst 4083 3989 121 4092 4317
mp 3995 4081 4318
intro 4319
+ 1189 245
= 3997 4321
= 3997 1
+ 17 249
+ 226 4324
+ 227 4325
* 17 3989
+ 4327 226
* 106 4085
+ 4329 245
= 1 4330
= 4330 1
+ 227 4324
+ 4333 226
+ 106 459
+ 226 4335
+ 4336 245
= 4337 1
+ 4324 226
+ 227 4339
+ 4335 245
+ 226 4341
+ 226 1
= 4342 4343
= 4341 1
+ 17 4094
+ 106 507
+ 245 107
= 4347 4348
+ 121 8
+ 5 122
= 4350 4351
all 4352
spec 34 17 313
spec 4353 226 4354
spec 4349 249 4355
+ 17 3991
+ 106 3996
= 4358 107
refl 4357
law 4360
subst 4359 3991 4094 4277 4361
+ 4335 1
+ 106 521
= 4363 4364
+ 1234 1
= 4366 4350
all 4367
spec 23 17 313
spec 4368 249 4369
spec 4365 226 4370
subst 4345 4357 4346 4362 4371
subst 4345 4346 4325 4356 4372
refl 4340
law 4374
subst 4344 4339 4325 4373 4375
+ 4336 1
+ 226 4363
= 4377 4378
+ 245 5
+ 4380 1
= 4381 1451
all 4382
spec 23 227 313
spec 4383 4324 4384
spec 4379 226 4385
subst 4338 4340 4326 4376 4386
= 4330 4172
= 4329 1
* 17 4143
* 106 4146
= 4391 1
+ 227 249
+ 17 4393
+ 106 4343
+ 226 107
= 4395 4396
spec 4353 227 4354
spec 4397 249 4398
* 17 4142
+ 4162 4400
* 106 51
* 106 4145
+ 4402 4403
= 4404 1
+ 17 4400
+ 106 4403
= 4407 107
= 4403 1
+ 70 249
+ 129 459
= 4411 1915
= 1189 229
spec 66 17 313
spec 4413 1 4414
refl 4410
law 4416
subst 4412 70 227 4415 4417
* 121 8
+ 342 1236
= 4419 4420
all 4421
spec 74 17 313
spec 4422 1 4423
spec 4182 106 4424
subst 4409 4410 4393 4418 4425
refl 4406
law 4427
subst 4408 4400 4393 4426 4428
+ 1 4403
= 4404 4430
spec 53 17 313
refl 4401
law 4433
subst 4431 4162 17 4432 4434
subst 4405 4406 4394 4429 4435
* 106 494
+ 4402 1189
= 4437 4438
spec 4422 51 4423
spec 4439 4142 4440
subst 4392 4401 4394 4436 4441
subst 4392 4394 4333 4399 4442
= 4329 1189
refl 4327
law 4445
subst 4444 3989 4143 4257 4446
subst 4389 4390 4333 4443 4447
refl 4328
law 4449
subst 4388 4327 4333 4448 4450
subst 4332 4334 4326 4387 4451
subst 4331 4328 4326 4452 4450
+ 227 17
+ 4454 4094
+ 226 106
+ 245 459
+ 4456 4457
= 4458 1
+ 227 4346
+ 106 4457
+ 226 4461
= 4462 4343
refl 4460
law 4464
subst 4463 4346 4325 4356 4465
+ 4456 1
= 4467 4396
spec 4383 17 4384
spec 4468 4094 4469
subst 4459 4460 4326 4466 4470
+ 4454 3991
+ 4456 3996
= 4473 4467
refl 4472
law 4475
subst 4474 3991 4094 4277 4476
= 3997 4281
= 213 1
* 106 1427
= 4480 1
+ 17 227
= 107 4142
spec 15 17 313
spec 4483 227 4484
+ 4402 129
= 4486 1
+ 17 70
+ 106 129
= 4489 107
refl 4488
law 4491
subst 4490 70 227 4415 4492
+ 1 129
= 4486 4494
refl 4199
law 4496
subst 4495 4162 17 4432 4497
subst 4487 4488 4482 4493 4498
spec 4439 1 4440
subst 4481 4199 4482 4499 4500
subst 4481 4482 4454 4485 4501
= 213 1189
refl 202
law 4504
subst 4503 175 494 4255 4505
subst 4479 4198 4454 4502 4506
subst 4478 202 4454 4507 4072
subst 4323 4472 4455 4477 4508
subst 4323 4455 4326 4471 4509
subst 4323 4326 4328 4453 4510
subst 4322 3989 121 4092 4511
mp 3993 4320 4512
intro 4513
+ 2770 5
= 1 4515
= 4515 1
+ 51 106
+ 4518 1
+ 51 121
+ 4520 5
= 4521 1
+ 4520 1
= 4523 4221
spec 1556 106 1557
spec 4524 1 4525
subst 4522 4210 4143 4219 4526
= 4515 13
= 2770 1
+ 106 51
spec 4214 51 4215
+ 121 51
= 1 4532
= 4532 1
s 2843
s 2845
= 4536 175
refl 4535
law 4538
subst 4537 2843 106 2848 4539
addS 106 0
law 4541
subst 4534 4535 239 4540 4542
refl 4530
law 4544
subst 4533 4530 239 4543 4545
subst 4529 4530 4518 4531 4546
refl 240
law 4548
subst 4528 239 4518 4547 4549
subst 4517 4519 4143 4527 4550
subst 4516 240 4143 4551 4549
subst 4206 4143 240 4552 4257
subst 4206 240 121 313 4553
mp 3990 4514 4554
mp 111 313 4555
intro 4556
gen 4557
mp 243 313 4558
intro 4559
dne 4560
intro 4561
intro 4562
gen 4563
gen 4564
gen 4565
gen 4566
mp 266 3988 4567
intro 4568
= 3836 1894
imp 4570 83
all 4571
imp 4572 83
+ 915 971
= 3848 4574
imp 4575 83
all 4576
imp 4577 83
* 1 6
+ 3755 4579
= 4580 1894
spec 4576 4579 313
+ 1236 460
* 5 150
+ 4583 4584
+ 1189 971
= 4585 4586
= 1 285
+ 294 150
= 1 4589
refl 4085
law 4591
subst 4590 4085 294 313 4592
refl 294
law 4594
subst 4588 294 4085 4593 4595
* 121 4589
+ 4597 1197
+ 4598 4584
* 1 4589
+ 4600 971
= 4599 4601
= 1 1234
refl 107
law 4604
subst 4603 107 17 313 4605
subst 2863 17 107 4606 2871
* 1234 294
+ 4597 4608
+ 4609 4584
= 4610 1
+ 459 459
+ 106 4612
+ 226 4613
+ 1244 4614
+ 64 4615
+ 1 4616
* 107 4085
+ 4618 459
* 1234 4589
+ 4620 971
= 1 4621
= 4621 1
+ 1244 4336
+ 64 4624
+ 1 4625
+ 4626 459
+ 121 971
+ 245 4628
+ 2788 4629
+ 230 4630
+ 5 4631
+ 4632 971
= 4633 1
+ 4625 459
+ 1 4635
+ 4631 971
+ 5 4637
= 4638 8
= 4637 1
+ 4624 459
+ 64 4641
+ 4630 971
+ 230 4643
= 4644 4114
= 4643 1
+ 4336 459
+ 1244 4647
+ 4629 971
+ 2788 4649
+ 2788 1
= 4650 4651
= 4649 1
+ 4335 459
+ 226 4654
+ 4628 971
+ 245 4656
= 4657 507
+ 4628 1
+ 121 973
= 4659 4660
+ 294 5
+ 4662 1
= 4663 4223
all 4664
spec 23 106 313
spec 4665 459 4666
spec 4661 459 4667
refl 4655
law 4669
subst 4658 4654 4613 4668 4670
+ 4629 1
+ 245 4659
= 4672 4673
spec 1541 4335 1542
spec 4674 459 4675
subst 4653 4655 4614 4671 4676
refl 4648
law 4678
subst 4652 4647 4614 4677 4679
+ 4630 1
+ 2788 4672
= 4681 4682
+ 2810 5
+ 4684 1
+ 2810 8
= 4685 4686
all 4687
spec 23 1244 313
spec 4688 4336 4689
spec 4683 459 4690
subst 4646 4648 4615 4680 4691
refl 4642
law 4693
subst 4645 4641 4615 4692 4694
+ 4631 1
+ 230 4681
= 4696 4697
spec 4135 4624 4136
spec 4698 459 4699
subst 4640 4642 4616 4695 4700
refl 4636
law 4702
subst 4639 4635 4616 4701 4703
+ 4632 1
+ 5 4696
= 4705 4706
spec 22 4625 2292
spec 4707 459 4708
subst 4634 4636 4617 4704 4709
+ 1 971
= 4621 4711
= 4620 1
* 4142 4146
+ 17 294
+ 51 4715
* 4145 4716
= 4717 1
+ 64 1244
+ 1 4719
+ 4720 4336
+ 230 2788
+ 5 4722
+ 4723 4629
= 4724 1
+ 4719 4336
+ 1 4726
+ 4722 4629
+ 5 4728
= 4729 8
+ 4722 1
+ 230 4651
= 4731 4732
spec 4135 1244 4136
spec 4733 4336 4734
refl 4727
law 4736
subst 4730 4726 4625 4735 4737
+ 4723 1
+ 5 4731
= 4739 4740
spec 22 4719 2292
spec 4741 4336 4742
subst 4725 4727 4626 4738 4743
* 1 4146
+ 4745 4391
* 5 4716
* 121 4716
+ 4747 4748
= 4749 1
+ 4720 4391
+ 4723 4748
= 4752 4739
= 4748 1
+ 226 459
+ 106 4755
+ 121 507
+ 245 122
= 4757 4758
spec 4226 226 4227
spec 4759 459 4760
* 121 51
* 121 4715
+ 4762 4763
= 4764 1
+ 121 4763
= 4766 122
= 4763 1
+ 127 971
= 4769 4711
refl 4411
law 4771
subst 4770 129 226 1790 4772
* 121 25
+ 127 1236
= 4774 4775
* 294 8
* 294 5
+ 4778 1796
= 4777 4779
all 4780
spec 74 106 313
spec 4781 5 4782
spec 4776 121 4783
subst 4768 4411 4755 4773 4784
refl 4407
law 4786
subst 4767 4403 4755 4785 4787
+ 1 4763
= 4764 4789
spec 53 106 313
refl 4404
law 4792
subst 4790 4402 106 4791 4793
subst 4765 4407 4756 4788 4794
* 121 494
+ 4762 1236
= 4796 4797
spec 4781 51 4782
spec 4798 4145 4799
subst 4754 4404 4756 4795 4800
subst 4754 4756 4336 4761 4801
refl 4751
law 4803
subst 4753 4391 4336 4802 4804
+ 1 4748
= 4749 4806
= 4747 1
* 1 4145
+ 52 4809
* 5 4715
+ 1284 4811
= 4812 1
+ 1 4809
+ 5 4811
= 4815 8
* 5 25
+ 230 59
= 4817 4818
spec 74 1 313
spec 73 5 4820
spec 4819 121 4821
refl 4814
law 4823
subst 4816 4809 4719 4822 4824
+ 1 4811
= 4812 4826
refl 4810
law 4828
subst 4827 52 1 1402 4829
subst 4813 4814 4720 4825 4830
= 4284 4291
spec 73 51 4820
spec 4832 4145 4833
subst 4808 4810 4720 4831 4834
refl 4746
law 4836
subst 4807 4745 4720 4835 4837
subst 4750 4751 4721 4805 4838
* 4145 1
+ 59 1236
= 4840 4841
spec 79 106 1410
spec 4842 4146 4843
subst 4718 4746 4721 4839 4844
subst 4718 4721 4626 4744 4845
* 4142 4085
* 4145 4589
= 4848 4840
= 4589 1
+ 51 17
+ 294 4851
= 4852 1
+ 294 17
+ 51 4854
= 4855 494
+ 1 294
= 4017 4857
spec 15 121 313
spec 4858 5 4859
refl 4211
law 4861
subst 4856 1234 4145 4860 4862
+ 294 494
+ 51 4017
= 4864 4865
all 830
spec 34 121 313
spec 4867 51 4868
spec 4866 5 4869
subst 4853 4211 4146 4863 4870
= 4589 4017
= 150 1
spec 4288 51 4289
+ 17 51
= 1 4875
= 4875 1
s 2862
= 4878 175
add0 5
law 4880
refl 4242
law 4882
subst 4879 4241 5 4881 4883
addS 5 0
law 4885
subst 4877 4242 6 4884 4886
refl 4236
law 4888
subst 4876 4236 6 4887 4889
subst 4873 4236 1427 4874 4890
subst 4872 6 1427 4891 4592
subst 4850 4208 4146 4871 4892
refl 4847
law 4894
subst 4849 4085 4146 4893 4895
= 4620 4600
refl 4618
law 4898
subst 4897 107 4142 4216 4899
subst 4713 4847 4714 4896 4900
subst 4713 4714 4626 4846 4901
refl 4619
law 4903
subst 4712 4618 4626 4902 4904
subst 4623 4627 4617 4710 4905
subst 4622 4619 4617 4906 4904
+ 1 64
+ 4615 4908
+ 971 971
+ 121 4910
+ 245 4911
+ 2788 4912
+ 5 230
+ 4913 4914
= 4915 1
+ 64 4614
+ 1 4917
+ 1244 4918
+ 230 4912
+ 5 4920
+ 2788 4921
= 4922 1
+ 1244 4917
+ 1 4924
+ 2788 4920
+ 5 4926
= 4927 8
+ 2788 4114
= 4929 4732
+ 2810 1
+ 5 4931
= 4686 4932
all 4933
spec 34 1244 313
spec 4934 64 4935
spec 4930 4614 4936
refl 4925
law 4938
subst 4928 4924 4616 4937 4939
+ 2788 8
+ 5 4651
= 4941 4942
spec 4934 1 4935
spec 4943 4917 4944
subst 4923 4925 4617 4940 4945
+ 4614 4908
+ 1244 4947
+ 4912 4914
+ 2788 4949
= 4950 4651
= 4949 1
+ 64 4613
+ 1 4953
+ 226 4954
+ 230 4911
+ 5 4956
+ 245 4957
= 4958 1
+ 226 4953
+ 1 4960
+ 245 4956
+ 5 4962
= 4963 8
+ 245 4114
+ 230 507
= 4965 4966
spec 1457 64 1458
spec 4967 4613 4968
refl 4961
law 4970
subst 4964 4960 4917 4969 4971
spec 1453 4953 1459
subst 4959 4961 4918 4972 4973
+ 4613 4908
+ 226 4975
+ 4911 4914
+ 245 4977
= 4978 507
= 4977 1
+ 64 4612
+ 1 4981
+ 106 4982
+ 230 4910
+ 5 4984
+ 121 4985
= 4986 1
+ 106 4981
+ 1 4988
+ 121 4984
+ 5 4990
= 4991 8
+ 121 4114
+ 230 122
= 4993 4994
spec 4226 64 4227
spec 4995 4612 4996
refl 4989
law 4998
subst 4992 4988 4953 4997 4999
spec 4226 1 4227
spec 4352 4981 5001
subst 4987 4989 4954 5000 5002
+ 4612 4908
+ 106 5004
+ 4910 4914
+ 121 5006
= 5007 122
= 5006 1
+ 64 459
+ 1 5010
+ 459 5011
+ 230 971
+ 5 5013
+ 971 5014
= 5015 1
+ 459 5010
+ 1 5017
+ 971 5013
+ 5 5019
= 5020 8
+ 971 4114
+ 230 973
= 5022 5023
* 294 285
+ 5025 8
+ 5025 1
+ 5 5027
= 5026 5028
all 5029
spec 34 459 313
spec 5030 64 5031
spec 5024 459 5032
refl 5018
law 5034
subst 5021 5017 4981 5033 5035
spec 5030 1 5031
spec 975 5010 5037
subst 5016 5018 4982 5036 5038
+ 459 4908
+ 459 5040
+ 971 4914
+ 971 5042
= 5043 973
= 5042 1
+ 459 64
+ 1 5046
+ 971 230
+ 5 5048
= 5049 8
= 973 4711
spec 15 459 313
spec 5051 64 5052
refl 5047
law 5054
subst 5050 5046 5010 5053 5055
spec 975 64 5037
subst 5045 5047 5011 5056 5057
refl 5041
law 5059
subst 5044 5040 5011 5058 5060
+ 4910 1
+ 971 973
= 5062 5063
+ 5025 5
+ 5065 1
= 5066 5026
all 5067
spec 23 459 313
spec 5068 459 5069
spec 5064 4908 5070
subst 5009 5041 5012 5061 5071
subst 5009 5012 4982 5039 5072
refl 5005
law 5074
subst 5008 5004 4982 5073 5075
+ 4911 1
+ 121 5062
= 5077 5078
spec 4665 4612 4666
spec 5079 4908 5080
subst 4980 5005 4983 5076 5081
subst 4980 4983 4954 5003 5082
refl 4976
law 5084
subst 4979 4975 4954 5083 5085
+ 4912 1
+ 245 5077
= 5087 5088
spec 1541 4613 1542
spec 5089 4908 5090
subst 4952 4976 4955 5086 5091
subst 4952 4955 4918 4974 5092
refl 4948
law 5094
subst 4951 4947 4918 5093 5095
+ 4913 1
+ 2788 5087
= 5097 5098
spec 4688 4614 4689
spec 5099 4908 5100
subst 4916 4948 4919 5096 5101
subst 4916 4919 4617 4946 5102
+ 4615 4579
+ 4913 4584
= 5105 5097
= 4584 1
* 1 1427
* 5 4851
= 5109 1
+ 52 64
+ 1284 230
+ 1 230
= 5112 5113
refl 5111
law 5115
subst 5114 52 1 1402 5116
spec 4832 5 4833
subst 5110 5111 4908 5117 5118
= 4584 59
refl 4579
law 5121
subst 5120 6 1427 4891 5122
subst 5107 5108 4908 5119 5123
refl 5104
law 5125
subst 5106 4579 4908 5124 5126
+ 1 4584
= 4610 5128
* 107 121
+ 4329 5130
= 4609 1
+ 1244 459
+ 4336 5133
+ 2788 971
+ 4629 5135
= 5136 1
+ 1244 4613
+ 226 5138
+ 245 4651
+ 2788 507
= 5140 5141
spec 1457 1244 1458
spec 5142 4613 5143
+ 4335 5133
+ 226 5145
+ 4628 5135
+ 245 5147
= 5148 507
= 5147 1
+ 1244 4612
+ 106 5151
+ 121 4651
+ 2788 122
= 5153 5154
spec 4226 1244 4227
spec 5155 4612 5156
+ 459 5133
+ 106 5158
+ 971 5135
+ 121 5160
= 5161 122
+ 971 4651
+ 2788 973
= 5163 5164
spec 5030 1244 5031
spec 5165 459 5166
refl 5159
law 5168
subst 5162 5158 5151 5167 5169
spec 4661 5133 4667
subst 5150 5159 5152 5170 5171
subst 5150 5152 5138 5157 5172
refl 5146
law 5174
subst 5149 5145 5138 5173 5175
spec 4674 5133 4675
subst 5137 5146 5139 5176 5177
subst 5137 5139 4615 5144 5178
+ 4336 5130
+ 4629 4608
= 5181 4672
= 4608 1
* 4142 121
spec 4842 121 4843
= 4608 1197
refl 5130
law 5187
subst 5186 107 4142 4216 5188
subst 5183 5184 5133 5185 5189
refl 5180
law 5191
subst 5182 5130 5133 5190 5192
+ 1 4608
= 4609 5194
= 4597 1
= 4597 1236
refl 4329
law 5198
subst 5197 4085 4146 4893 5199
subst 5196 4391 4336 4802 5200
refl 5131
law 5202
subst 5195 4329 4336 5201 5203
subst 5132 5180 5134 5193 5204
subst 5132 5134 4615 5179 5205
+ 5131 4579
refl 5207
law 5208
subst 5129 5131 4615 5206 5209
subst 4611 5104 4909 5127 5210
subst 4611 4909 4617 5103 5211
subst 4611 4617 4619 4907 5212
subst 4602 107 17 4607 5213
subst 4587 4085 294 4596 5214
mp 4581 4582 5215
intro 5216
mp 4578 313 5217
intro 5218
gen 5219
mp 110 313 5220
intro 5221
dne 5222
intro 5223
mp 3990 5224 4554
mp 4573 313 5225
intro 5226
gen 5227
mp 243 313 5228
intro 5229
dne 5230
intro 5231
intro 5232
gen 5233
gen 5234
gen 5235
gen 5236
mp 260 4569 5237
intro 5238
imp 126 83
= 107 121
imp 5241 83
all 5242
imp 5243 83
imp 3966 83
+ 227 226
+ 230 229
= 5246 5247
spec 180 1 313
mp 174 5249 313
+ 121 175
= 5251 294
* 106 175
+ 5253 4457
+ 202 4457
= 5254 5255
= 5253 202
* 121 175
= 5258 5253
imp 5259 3887
* 294 175
= 5261 203
= 294 5
imp 5262 5263
all 5264
spec 211 106 313
spec 5265 17 5266
spec 5260 1 5267
= 4005 214
= 4004 213
imp 5269 5270
* 294 150
+ 5272 1
= 5273 8
= 5272 5
imp 5274 5275
all 5276
spec 40 5253 313
spec 5277 202 5278
spec 5271 4457 5279
mp 5256 5280 313
mp 5257 5268 5281
intro 5282
+ 460 971
+ 4004 5284
= 5285 1
* 106 5251
+ 245 5287
+ 294 6
* 121 5289
+ 460 5290
= 5291 1
* 17 5251
+ 459 5293
* 106 5289
+ 971 5295
= 5296 1
+ 17 4457
+ 227 5298
+ 213 5284
= 1 5300
= 5300 1
+ 4454 4457
spec 4468 4457 4469
+ 1 5284
= 5300 5305
refl 5255
law 5307
subst 5306 202 4454 4507 5308
subst 5302 5303 5299 5304 5309
subst 5301 5255 5299 5310 5308
+ 227 4106
+ 459 5312
+ 106 460
+ 226 5314
+ 971 5315
= 5316 1
+ 459 4106
+ 227 5318
+ 971 5314
+ 226 5320
= 5321 4343
= 5320 1
+ 17 3996
+ 106 4064
= 5325 107
spec 5051 245 5052
refl 5324
law 5328
subst 5326 3996 4457 5327 5329
+ 971 107
+ 106 973
= 5331 5332
spec 5030 17 5031
spec 5333 245 5334
subst 5323 5324 5298 5330 5335
refl 5319
law 5337
subst 5322 5318 5298 5336 5338
+ 971 4343
+ 226 973
= 5340 5341
spec 5030 227 5031
spec 5342 4106 5343
subst 5317 5319 5299 5339 5344
= 5296 973
= 5295 1
+ 51 4213
* 17 5348
+ 5 294
+ 51 5350
* 106 5351
= 5352 1
+ 227 245
+ 17 5354
spec 4397 245 4398
* 17 4213
+ 4162 5357
* 106 5350
+ 4402 5359
= 5360 1
+ 17 5357
+ 106 5359
= 5363 107
= 5359 1
+ 70 245
+ 129 460
= 5367 1781
refl 5366
law 5369
subst 5368 70 227 4415 5370
spec 4182 121 4424
subst 5365 5366 5354 5371 5372
refl 5362
law 5374
subst 5364 5357 5354 5373 5375
+ 1 5359
= 5360 5377
refl 5358
law 5379
subst 5378 4162 17 4432 5380
subst 5361 5362 5355 5376 5381
spec 4439 4213 4440
subst 5353 5358 5355 5382 5383
subst 5353 5355 5312 5356 5384
= 5295 1189
= 5289 1
+ 294 1427
= 5388 1
+ 51 4662
= 5390 494
spec 4858 1 4859
refl 4221
law 5393
subst 5391 122 4213 5392 5394
spec 4866 1 4869
subst 5389 4221 5348 5395 5396
= 5289 4017
refl 5251
law 5399
subst 5398 175 494 4255 5400
subst 5387 4220 5348 5397 5401
refl 5293
law 5403
subst 5386 5251 5348 5402 5404
subst 5347 5349 5312 5385 5405
refl 5294
law 5407
subst 5346 5293 5312 5406 5408
subst 5297 5313 5299 5345 5409
subst 5297 5299 5255 5311 5410
+ 460 1236
+ 971 1189
= 5412 5413
= 1 5289
subst 5415 5251 294 313 5400
subst 5414 294 5251 5416 313
subst 5292 5294 5255 5411 5417
+ 245 4335
+ 229 5419
= 1 5291
+ 229 4335
+ 245 5422
+ 248 1
+ 460 5424
+ 248 523
= 5425 5426
spec 1473 229 1474
spec 5427 4335 5428
= 5291 523
= 5290 1
* 106 5348
* 121 5351
= 5433 1
+ 229 459
+ 106 5435
+ 121 5424
+ 248 122
= 5437 5438
spec 4226 229 4227
spec 5439 459 5440
* 106 4213
+ 4402 5442
* 121 5350
+ 4762 5444
= 5445 1
+ 106 5442
+ 121 5444
= 5448 122
= 5444 1
+ 1189 459
+ 342 971
= 5452 4711
spec 1788 1 1789
refl 5451
law 5455
subst 5453 1189 229 5454 5456
spec 4781 1 4782
spec 4421 121 5458
subst 5450 5451 5435 5457 5459
refl 5447
law 5461
subst 5449 5442 5435 5460 5462
+ 1 5444
= 5445 5464
refl 5443
law 5466
subst 5465 4402 106 4791 5467
subst 5446 5447 5436 5463 5468
spec 4798 4213 4799
subst 5434 5443 5436 5469 5470
subst 5434 5436 5422 5441 5471
= 5290 1236
refl 5287
law 5474
subst 5473 5251 5348 5402 5475
subst 5431 5432 5422 5472 5476
refl 5288
law 5478
subst 5430 5287 5422 5477 5479
subst 5292 5423 5420 5429 5480
subst 5421 5288 5420 5481 5479
+ 229 106
+ 5483 4457
+ 248 121
+ 5485 5284
= 5486 1
+ 229 4461
+ 121 5284
+ 248 5489
= 5490 5424
+ 121 523
+ 460 122
= 5492 5493
spec 4226 245 4227
spec 5494 459 5495
refl 5488
law 5497
subst 5491 4461 5419 5496 5498
+ 5485 1
= 5500 5438
+ 458 5
+ 5502 1
= 5503 927
all 5504
spec 23 229 313
spec 5505 106 5506
spec 5501 4457 5507
subst 5487 5488 5420 5499 5508
= 5285 5305
= 4004 1
* 121 1427
= 5512 1
+ 106 229
spec 4214 229 4215
+ 4762 342
= 5516 1
+ 106 1189
+ 121 342
= 5519 122
refl 5518
law 5521
subst 5520 1189 229 5454 5522
+ 1 342
= 5516 5524
refl 4438
law 5526
subst 5525 4402 106 4791 5527
subst 5517 5518 5514 5523 5528
spec 4798 1 4799
subst 5513 4438 5514 5529 5530
subst 5513 5514 5483 5515 5531
= 4004 1236
refl 5253
law 5534
subst 5533 175 494 4255 5535
subst 5511 4437 5483 5532 5536
refl 5254
law 5538
subst 5510 5253 5483 5537 5539
subst 5286 5484 5420 5509 5540
subst 5286 5420 5288 5482 5541
subst 5286 5288 5255 5418 5542
mp 5256 5283 5543
intro 5544
= 4017 285
= 1 6
subst 3771 5 175 313 3773
refl 175
law 5549
subst 5547 175 5 5548 5550
subst 5546 5 175 5551 313
mp 5252 5545 5552
mp 224 313 5553
intro 5554
gen 5555
mp 178 5250 5556
intro 5557
dne 5558
intro 5559
= 106 121
= 121 1
= 121 122
= 1 5
refl 1
law 5565
subst 5564 1 0 313 5566
subst 5563 0 1 5567 2851
subst 5562 107 121 313 5568
mp 5561 313 5569
intro 5570
mp 174 5560 5571
mp 37 313 5572
intro 5573
gen 5574
mp 5243 313 5575
intro 5576
dne 5577
intro 5578
= 1760 1
= 1 1914
+ 249 1
+ 1 249
= 5582 5583
spec 15 230 313
spec 5584 229 5585
refl 5247
law 5587
subst 5581 5247 231 5586 5588
subst 3762 231 5247 5589 313
= 1 246
= 507 4172
spec 15 226 313
spec 5592 227 5593
refl 228
law 5595
subst 5591 228 5246 5594 5596
subst 5580 228 5247 5590 5597
mp 5248 5579 5598
intro 5599
subst 2863 17 106 313 2871
mp 224 313 5601
intro 5602
mp 5245 5600 5603
intro 5604
= 4017 5
imp 5606 83
all 5607
imp 5608 83
imp 5609 83
= 8 294
imp 5611 83
all 5612
imp 5613 83
imp 5610 5614
spec 188 106 313
spec 5615 17 5616
mp 5240 5617 313
mp 5244 5605 5618
mp 98 313 5619
intro 5620
+ 294 175
= 5622 121
+ 460 458
+ 202 5624
+ 5253 5624
= 5625 5626
= 202 5253
= 5253 5258
imp 5629 5561
= 5258 203
= 121 5
imp 5631 5632
all 5633
spec 211 17 313
spec 5634 106 5635
spec 5630 1 5636
= 214 4005
= 213 4004
imp 5638 5639
= 4038 8
= 4029 5
imp 5641 5642
all 5643
spec 40 202 313
spec 5644 5253 5645
spec 5640 5624 5646
mp 5627 5647 313
mp 5628 5637 5648
subst 2863 17 106 5649 2871
intro 5650
+ 1363 915
+ 213 5652
= 5653 1
* 17 5622
+ 460 5655
+ 285 6
* 106 5657
+ 1363 5658
= 5659 1
* 106 5622
+ 458 5661
* 121 5657
+ 915 5663
= 5664 1
+ 458 5314
+ 229 5666
+ 4004 5652
= 1 5668
= 5668 1
+ 458 460
+ 5483 5671
+ 915 1363
+ 5485 5673
= 5674 1
+ 106 5671
+ 229 5676
+ 121 5673
+ 248 5678
= 5679 5424
+ 121 917
+ 915 122
= 5681 5682
spec 4226 458 4227
spec 5683 460 5684
refl 5677
law 5686
subst 5680 5676 5666 5685 5687
spec 5501 5671 5507
subst 5675 5677 5667 5688 5689
+ 5483 5624
+ 5485 5652
= 5692 5500
+ 1 1363
= 1470 5694
spec 15 460 313
spec 5695 458 5696
refl 5691
law 5698
subst 5693 5624 5671 5697 5699
+ 1 5652
= 5668 5701
refl 5626
law 5703
subst 5702 5253 5483 5537 5704
subst 5670 5691 5672 5700 5705
subst 5670 5672 5667 5690 5706
subst 5669 5626 5667 5707 5704
+ 229 5314
+ 458 5709
+ 915 5424
+ 248 917
= 5711 5712
+ 289 8
+ 5 1496
= 5714 5715
all 5716
spec 34 458 313
spec 5717 229 5718
spec 5713 5314 5719
= 5664 917
= 5663 1
+ 51 4857
* 106 5723
+ 5 285
+ 51 5725
* 121 5726
= 5727 1
+ 229 460
+ 106 5729
spec 5439 460 5440
* 106 4857
+ 4402 5732
* 121 5725
+ 4762 5734
= 5735 1
+ 106 5732
+ 121 5734
= 5738 122
= 5734 1
+ 1189 460
+ 342 1363
= 5742 5694
refl 5741
law 5744
subst 5743 1189 229 5454 5745
spec 4421 294 5458
subst 5740 5741 5729 5746 5747
refl 5737
law 5749
subst 5739 5732 5729 5748 5750
+ 1 5734
= 5735 5752
refl 5733
law 5754
subst 5753 4402 106 4791 5755
subst 5736 5737 5730 5751 5756
spec 4798 4857 4799
subst 5728 5733 5730 5757 5758
subst 5728 5730 5709 5731 5759
= 5663 1236
= 5657 1
+ 285 1427
= 5763 1
+ 51 2799
= 5765 494
spec 1771 1 1772
refl 4865
law 5768
subst 5766 4017 4857 5767 5769
spec 839 1 840
subst 5764 4865 5723 5770 5771
= 5657 769
refl 5622
law 5774
subst 5773 175 494 4255 5775
subst 5762 4864 5723 5772 5776
refl 5661
law 5778
subst 5761 5622 5723 5777 5779
subst 5722 5724 5709 5760 5780
refl 5662
law 5782
subst 5721 5661 5709 5781 5783
subst 5665 5710 5667 5720 5784
subst 5665 5667 5626 5708 5785
+ 1363 1189
+ 915 1236
= 5787 5788
= 1 5657
subst 5790 5622 121 313 5775
subst 5789 121 5622 5791 313
subst 5660 5662 5626 5786 5792
+ 17 5671
+ 227 5794
= 1 5659
+ 17 458
+ 227 5797
+ 460 5798
+ 106 915
+ 226 5800
+ 1363 5801
= 5802 1
+ 460 5797
+ 227 5804
+ 1363 5800
+ 226 5806
= 5807 4343
= 5806 1
+ 17 5624
+ 106 5652
= 5811 107
refl 5810
law 5813
subst 5812 5624 5671 5697 5814
+ 1363 107
+ 106 1470
= 5816 5817
* 294 288
+ 5819 8
+ 5819 1
+ 5 5821
= 5820 5822
all 5823
spec 34 460 313
spec 5824 17 5825
spec 5818 458 5826
subst 5809 5810 5794 5815 5827
refl 5805
law 5829
subst 5808 5804 5794 5828 5830
+ 1363 4343
+ 226 1470
= 5832 5833
spec 5824 227 5825
spec 5834 5797 5835
subst 5803 5805 5795 5831 5836
= 5659 1470
= 5658 1
* 17 5723
* 106 5726
= 5841 1
+ 227 458
+ 17 5843
spec 4397 458 4398
* 17 4857
+ 4162 5846
* 106 5725
+ 4402 5848
= 5849 1
+ 17 5846
+ 106 5848
= 5852 107
= 5848 1
+ 70 458
+ 129 915
+ 1 915
= 5856 5857
refl 5855
law 5859
subst 5858 70 227 4415 5860
spec 4182 294 4424
subst 5854 5855 5843 5861 5862
refl 5851
law 5864
subst 5853 5846 5843 5863 5865
+ 1 5848
= 5849 5867
refl 5847
law 5869
subst 5868 4162 17 4432 5870
subst 5850 5851 5844 5866 5871
spec 4439 4857 4440
subst 5842 5847 5844 5872 5873
subst 5842 5844 5798 5845 5874
= 5658 1189
refl 5655
law 5877
subst 5876 5622 5723 5777 5878
subst 5839 5840 5798 5875 5879
refl 5656
law 5881
subst 5838 5655 5798 5880 5882
subst 5660 5799 5795 5837 5883
subst 5796 5656 5795 5884 5882
+ 4454 5671
spec 4468 5671 4469
+ 4454 5624
+ 4456 5652
= 5889 4467
refl 5888
law 5891
subst 5890 5624 5671 5697 5892
= 5653 5701
refl 5625
law 5895
subst 5894 202 4454 4507 5896
subst 5654 5888 5886 5893 5897
subst 5654 5886 5795 5887 5898
subst 5654 5795 5656 5885 5899
subst 5654 5656 5626 5793 5900
mp 5627 5651 5901
intro 5902
= 769 294
subst 5904 5 175 5551 313
mp 5623 5903 5905
mp 224 313 5906
intro 5907
gen 5908
mp 178 5250 5909
intro 5910
dne 5911
intro 5912
= 294 1
= 294 4017
= 1 2855
add0 121
law 5917
refl 2845
law 5919
subst 5916 2845 121 5918 5920
subst 5915 0 1 5567 5921
subst 5914 122 106 313 5922
mp 3887 313 5923
intro 5924
mp 174 5913 5925
mp 37 313 5926
intro 5927
gen 5928
mp 125 313 5929
intro 5930
dne 5931
mp 98 313 5932
intro 5933
mp 5240 5621 5934
intro 5935
dne 5936
intro 5937
intro 5938
gen 5939
gen 5940
gen 5941
gen 5942
mp 238 5239 5943
intro 5944
imp 111 83
imp 3971 3953
spec 104 17 313
spec 5947 5 5948
imp 5257 224
spec 5634 5 5635
spec 5950 1 5951
+ 215 1
= 5953 213
imp 5954 83
all 5955
imp 5956 83
= 4038 5
imp 5958 83
all 5959
imp 5960 83
= 8 4029
imp 5962 83
all 5963
imp 5964 83
imp 5965 4479
imp 5961 5966
spec 196 202 313
spec 5967 203 5968
mp 219 5969 313
= 7 6
imp 5971 83
all 5972
imp 5973 83
= 25 106
imp 5975 83
all 5976
imp 5977 83
+ 4032 1
= 5979 342
imp 5980 83
all 5981
imp 5982 83
imp 168 5983
imp 5244 5984
= 122 294
imp 5986 83
all 5987
imp 5988 83
= 128 4778
imp 5990 83
all 5991
imp 5992 83
imp 102 5993
imp 5989 5994
all 5995
= 4017 106
imp 5997 83
all 5998
imp 5999 83
+ 393 1
= 6001 129
imp 6002 83
all 6003
imp 6004 83
imp 102 6005
imp 6000 6006
all 6007
all 6008
spec 138 5 313
spec 6009 17 6010
spec 5996 175 6011
spec 5985 175 6012
imp 3953 83
= 8 121
imp 6015 83
all 6016
imp 6017 83
imp 6014 6018
spec 188 17 313
spec 6019 5 6020
mp 5946 6021 313
mp 5978 6013 6022
spec 86 175 313
mp 5974 6023 6024
mp 5957 5970 6025
mp 204 5952 6026
mp 37 5949 6027
mp 111 313 6028
intro 6029
mp 111 313 313
intro 6031
mp 5946 6030 6032
intro 6033
dne 6034
intro 6035
gen 6036
gen 6037
gen 6038
mp 223 5945 6039
intro 6040
= 203 202
imp 5628 3966
imp 5244 6043
= 5253 203
= 106 5
imp 6045 6046
imp 3949 6047
all 6048
spec 208 5 313
spec 6049 17 6050
spec 6044 1 6051
mp 5978 6052 6022
= 1 213
subst 6054 202 203 313 4505
mp 6042 6053 6055
subst 3771 5 17 6056 3773
mp 37 313 6057
intro 6058
imp 126 5950
imp 4021 5633
all 6061
spec 208 17 313
spec 6062 5 6063
spec 6060 1 6064
mp 111 6065 313
mp 204 6066 313
mp 37 313 6067
intro 6068
mp 5946 6059 6069
intro 6070
dne 6071
intro 6072
gen 6073
gen 6074
gen 6075
mp 212 6041 6076
intro 6077
= 4579 0
subst 5562 107 17 313 5568
intro 6080
+ 64 1
= 6082 0
= 4114 0
imp 6084 173
spec 200 64 313
spec 6085 1 6086
+ 230 5
= 6088 1
= 1 4584
mulS 1 5
law 6091
subst 6090 4579 6082 6092 5122
subst 6089 4579 0 313 6093
mp 6083 6087 6094
mp 173 6081 6095
intro 6096
+ 213 4579
+ 213 0
= 6098 6099
= 5128 4239
= 4584 0
imp 6101 6102
* 17 239
+ 1 6104
= 6105 13
= 6104 5
imp 6106 6107
all 6108
spec 46 4579 313
spec 6109 0 6110
spec 6103 213 6111
+ 4029 4584
= 6113 1
* 107 6
* 1234 150
= 6116 1
= 4032 1
+ 4029 0
= 1 6119
add0 213
law 6121
refl 6099
law 6123
subst 6120 6099 213 6122 6124
= 1 4029
refl 213
law 6127
subst 6126 213 215 313 6128
subst 6118 213 6099 6125 6129
* 1 150
= 6116 6131
refl 6115
law 6133
subst 6132 107 17 313 6134
subst 6117 215 6099 6130 6135
+ 64 4456
+ 1 6137
= 1 6116
* 4142 1427
* 4145 4851
= 6141 1
+ 4908 4456
+ 4914 1
+ 5 4114
= 6144 6145
spec 22 64 2292
spec 6146 4456 6147
+ 5108 4480
* 121 4851
+ 5109 6150
= 6151 1
+ 4908 4480
+ 4914 6150
= 6154 6144
= 6150 1
+ 106 226
spec 4214 226 4215
+ 4762 127
= 6159 1
+ 121 127
= 6161 122
refl 4489
law 6163
subst 6162 129 226 1790 6164
= 6159 1794
refl 4486
law 6167
subst 6166 4402 106 4791 6168
subst 6160 4489 6157 6165 6169
spec 4798 5 4799
subst 6156 4486 6157 6170 6171
subst 6156 6157 4456 6158 6172
refl 6153
law 6174
subst 6155 4480 4456 6173 6175
+ 1 6150
= 6151 6177
refl 6149
law 6179
subst 6178 5108 4908 5119 6180
subst 6152 6153 6143 6176 6181
spec 4842 1427 4843
subst 6142 6149 6143 6182 6183
subst 6142 6143 6138 6148 6184
* 4142 6
* 4145 150
= 6187 4840
refl 6186
law 6189
subst 6188 6 1427 4891 6190
subst 6132 107 4142 4216 6134
subst 6117 6186 6140 6191 6192
subst 6117 6140 6138 6185 6193
subst 6139 6115 6138 6194 6134
+ 4456 4908
+ 245 121
+ 6197 4914
= 6198 1
+ 64 106
+ 1 6200
+ 226 6201
+ 230 121
+ 5 6203
+ 245 6204
= 6205 1
+ 226 6200
+ 1 6207
+ 245 6203
+ 5 6209
= 6210 8
spec 4967 106 4968
refl 6208
law 6213
subst 6211 6207 6137 6212 6214
spec 1453 6200 1459
subst 6206 6208 6138 6215 6216
+ 106 4908
+ 226 6218
+ 121 4914
+ 245 6220
= 6221 507
= 6220 1
+ 106 64
+ 1 6224
+ 121 230
+ 5 6226
= 6227 8
spec 4214 64 4215
refl 6225
law 6230
subst 6228 6224 6200 6229 6231
spec 4352 64 5001
subst 6223 6225 6201 6232 6233
refl 6219
law 6235
subst 6222 6218 6201 6234 6236
+ 6197 1
= 6238 4758
spec 1541 106 1542
spec 6239 4908 6240
subst 6199 6219 6202 6237 6241
subst 6199 6202 6138 6217 6242
+ 4456 4579
+ 6197 4584
= 6245 6238
refl 6244
law 6247
subst 6246 4579 4908 5124 6248
= 6113 5128
= 4029 1
= 4029 1236
subst 6252 6 1427 4891 6128
subst 6251 4480 4456 6173 6253
refl 6098
law 6255
subst 6250 213 4456 6254 6256
subst 6114 6244 6196 6249 6257
subst 6114 6196 6138 6243 6258
subst 6114 6138 6115 6195 6259
subst 6114 6115 6099 6136 6260
mp 6100 6112 6261
mp 6079 6097 6262
mp 224 313 6263
intro 6264
gen 6265
mp 110 313 6266
intro 6267
dne 6268
intro 6269
intro 6270
gen 6271
gen 6272
gen 6273
mp 209 6078 6274
intro 6275
+ 5 175
= 6277 0
= 175 0
imp 6278 6279
imp 199 6280
all 6281
= 4239 0
= 0 0
imp 6283 6284
ind 199
refl 0
law 6287
intro 6288
mp 6285 6286 6289
= 9 0
nz 8
law 6292
s 18
= 6294 1
+ 17 6
= 1 6296
addS 5 1
law 6298
refl 6277
law 6300
subst 6297 6277 9 6299 6301
subst 6295 6277 0 313 6302
mp 6291 6293 6303
intro 6304
dne 6305
intro 6306
intro 6307
gen 6308
mp 6282 6290 6309
gen 6310
mp 201 6276 6311
intro 6312
= 151 17
imp 6314 83
all 6315
imp 6316 83
spec 163 5 313
= 240 17
imp 6319 83
all 6320
imp 6321 83
imp 102 3749
imp 6322 6323
= 2771 17
imp 6325 83
all 6326
imp 6327 83
imp 102 3970
imp 6328 6329
all 6330
spec 119 6 313
spec 6331 1 6332
spec 6324 5 6333
mp 169 3754 313
mp 168 6334 6335
mp 186 6336 313
mp 6317 6318 6337
intro 6338
dne 6339
intro 6340
intro 6341
gen 6342
gen 6343
mp 197 6313 6344
intro 6345
spec 2773 1 313
+ 121 17
= 1 6348
refl 140
law 6350
subst 6349 140 17 313 6351
subst 2863 17 140 6352 2871
= 4515 122
subst 4086 3989 4143 4257 4088
subst 4517 4143 3989 6355 4551
subst 6354 175 5 5548 6356
subst 4517 140 17 6353 6357
mp 6319 6347 6358
intro 6359
mp 2775 313 6360
intro 6361
gen 6362
mp 178 5250 6363
intro 6364
dne 6365
mp 6322 313 6366
intro 6367
= 106 107
subst 6369 0 1 5567 2869
subst 3971 25 5 313 6370
mp 37 313 6371
intro 6372
dne 6373
mp 6322 313 6374
intro 6375
mp 174 6368 6376
intro 6377
dne 6378
mp 6322 313 6379
intro 6380
gen 6381
mp 101 313 6382
intro 6383
dne 6384
intro 6385
intro 6386
gen 6387
gen 6388
mp 193 6346 6389
intro 6390
imp 168 83
= 8 150
imp 6393 83
all 6394
imp 6395 83
imp 6392 6396
all 6397
imp 188 6398
all 6399
imp 91 83
imp 198 83
all 6402
imp 6403 83
imp 6401 6404
all 6405
ind 188
spec 91 1 313
mp 91 313 6408
intro 6409
dne 6410
intro 6411
gen 6412
mp 6406 6407 6413
= 25 239
imp 6415 83
all 6416
imp 6417 83
= 8 2770
imp 6419 83
all 6420
imp 6421 83
= 8 106
imp 6423 83
all 6424
imp 6425 83
spec 157 1 313
spec 156 17 6427
imp 115 83
spec 6019 1 313
= 2771 6
imp 6431 83
all 6432
imp 6433 83
imp 3953 6434
spec 157 17 313
spec 6435 1 6436
mp 115 6437 313
subst 3970 175 5 5548 6438
mp 6322 313 6439
intro 6440
mp 6429 6430 6441
mp 6426 6428 6442
subst 6422 175 5 5548 6443
mp 6418 313 6444
intro 6445
gen 6446
mp 178 5250 6447
intro 6448
dne 6449
mp 6396 313 6450
intro 6451
= 8 239
imp 6453 83
all 6454
imp 6455 83
spec 91 6 313
subst 6456 0 1 5567 6457
mp 6396 313 6458
intro 6459
mp 174 6452 6460
intro 6461
dne 6462
intro 6463
gen 6464
intro 6465
gen 6466
mp 6400 6414 6467
mp 189 6391 6468
intro 6469
imp 6279 83
= 6 175
imp 6472 83
all 6473
imp 6474 83
imp 6471 6475
imp 180 6476
all 6477
imp 6284 83
= 0 175
imp 6480 83
all 6481
imp 6482 83
imp 6479 6483
ind 180
mp 6284 313 6288
intro 6486
dne 6487
intro 6488
mp 6484 6485 6489
= 175 175
spec 6473 1 313
mp 6491 6492 5550
intro 6493
intro 6494
intro 6495
gen 6496
mp 6478 6490 6497
mp 181 6470 6498
intro 6499
mp 168 6334 313
spec 104 1 313
spec 103 5 6502
mp 5564 6503 3774
mp 186 6501 6504
mp 6317 6318 6505
intro 6506
intro 6507
gen 6508
gen 6509
mp 172 6500 6510
intro 6511
nz 1
law 6513
= 6277 4241
+ 1 6
= 6516 4239
= 6 0
imp 6517 6518
+ 1 150
= 6520 13
= 150 5
imp 6521 6522
all 6523
spec 46 175 313
spec 6524 0 6525
spec 6519 5 6526
= 6296 1
+ 150 5
= 6529 1
= 1 2862
refl 4241
law 6532
subst 6531 4241 5 4881 6533
subst 6530 5 4241 6534 313
+ 51 13
= 1 6529
+ 4851 5
= 6538 1
+ 51 18
= 6540 494
spec 4288 1 4289
refl 1554
law 6543
subst 6541 8 13 6542 6544
+ 4851 1
+ 51 25
= 6546 6547
spec 1556 5 1557
spec 6548 1 6549
subst 6539 1554 6536 6545 6550
= 6529 13
refl 7
law 6553
subst 6552 6 1427 4891 6554
subst 6530 1553 6536 6551 6555
subst 6537 7 6536 6556 6554
+ 5 494
+ 17 1427
= 6559 1
+ 17 494
= 6561 6547
spec 4156 51 4157
spec 6562 1 6563
subst 6560 1554 6536 6545 6564
= 6296 25
subst 6566 175 494 4255 6301
subst 6528 6558 6536 6565 6567
subst 6528 6536 7 6557 6568
subst 6528 7 4241 6535 6569
mp 6515 6527 6570
mp 6279 6514 6571
mp 83 313 6572
intro 6573
gen 6574
mp 161 313 6575
intro 6576
dne 6577
intro 6578
gen 6579
mp 164 6512 6580
intro 6581
= 240 150
imp 6583 83
all 6584
imp 6585 83
spec 6584 1 313
+ 239 5
= 6588 175
= 1 140
refl 25
law 6591
subst 6590 25 5 313 6592
subst 3771 5 25 6593 3773
= 6588 1
+ 51 42
s 25
s 140
= 1 6598
= 6598 1
+ 42 51
+ 5 106
+ 6602 51
= 6603 1
+ 1 4851
= 6558 1554
spec 34 1 313
spec 33 51 6607
spec 6606 17 6608
+ 1 4875
+ 5 4530
= 6611 8
spec 4483 51 4484
refl 6610
law 6614
subst 6612 4875 4851 6613 6615
+ 6602 1
= 6617 4154
spec 22 17 2292
spec 6618 51 6619
subst 6604 6610 6605 6616 6620
subst 6604 6605 6596 6609 6621
s 42
= 1 6603
+ 42 0
s 6625
+ 6602 0
s 6627
= 6628 175
add0 42
law 6630
refl 6626
law 6632
subst 6629 6625 42 6631 6633
addS 42 0
law 6635
subst 6604 6626 6623 6634 6636
refl 6601
law 6638
subst 6624 6601 6623 6637 6639
= 6598 175
spec 4483 1 4484
refl 6597
law 6643
subst 6641 25 42 6642 6644
subst 6600 6623 6601 6640 6645
subst 6600 6601 6596 6622 6646
subst 6599 6597 6596 6647 6644
+ 4518 5
= 6649 1
+ 51 140
= 6651 494
refl 6547
law 6653
subst 6652 25 42 6642 6654
= 4519 4210
spec 1556 17 1557
spec 6656 1 6657
subst 6650 6547 6596 6655 6658
= 6588 13
= 239 1
= 1 4530
= 4530 1
= 4535 175
refl 4878
law 6665
subst 6664 2862 17 2866 6666
addS 17 0
law 6668
subst 6663 4878 150 6667 6669
refl 4875
law 6671
subst 6662 4875 150 6670 6672
subst 6661 4875 4851 6613 6673
refl 151
law 6675
subst 6660 150 4851 6674 6676
subst 6595 6546 6596 6659 6677
subst 6595 6596 6597 6648 6678
subst 6589 25 5 6594 6679
mp 152 6587 6680
intro 6681
mp 6586 313 6682
intro 6683
gen 6684
mp 101 313 6685
intro 6686
dne 6687
intro 6688
gen 6689
gen 6690
mp 158 6582 6691
intro 6692
spec 124 1 313
+ 107 5
= 6695 18
= 4366 107
= 1234 106
imp 6697 6698
+ 4854 1
= 6700 8
= 4854 5
imp 6701 6702
all 6703
spec 40 107 313
spec 6704 17 6705
spec 6699 5 6706
+ 1234 17
= 6708 1
+ 1 6602
+ 6348 5
= 1 6711
= 6711 1
+ 17 121
+ 6714 5
= 6715 1
+ 5 4142
spec 4156 1 4157
spec 32 106 6718
+ 17 1234
= 6720 25
refl 4154
law 6722
subst 6721 107 4142 4216 6723
+ 6714 1
+ 17 122
= 6725 6726
spec 4121 106 4122
spec 6727 1 6728
subst 6716 4154 6717 6724 6729
subst 6716 6717 6710 6719 6730
= 6711 13
spec 4214 5 4215
refl 141
law 6734
subst 6732 140 6602 6733 6735
subst 6713 6617 6710 6731 6736
subst 6712 141 6710 6737 6735
+ 4142 5
+ 4145 17
= 6740 1
+ 1 140
+ 5 6348
= 6743 8
refl 6742
law 6745
subst 6744 140 6602 6733 6746
+ 4145 1
= 6748 4351
spec 22 106 2292
spec 6749 5 6750
subst 6741 6742 6710 6747 6751
= 6708 42
refl 6695
law 6754
subst 6753 107 4142 4216 6755
subst 6709 6739 6710 6752 6756
subst 6709 6710 141 6738 6757
subst 6709 141 18 313 6758
mp 6696 6707 6759
mp 108 6694 6760
intro 6761
mp 126 313 6762
intro 6763
gen 6764
mp 144 313 6765
intro 6766
dne 6767
intro 6768
gen 6769
gen 6770
gen 6771
mp 149 6693 6772
intro 6773
+ 388 1
= 6775 127
imp 6776 83
all 6777
imp 6778 83
* 285 121
+ 6780 1
= 6781 388
imp 6782 83
all 6783
imp 6784 83
+ 226 1236
+ 388 6786
= 6787 127
spec 6783 6786 313
+ 245 64
+ 6780 6790
= 6791 229
+ 285 17
= 1 6793
refl 4662
law 6795
subst 6794 4662 121 313 6796
subst 4084 121 4662 6797 4091
* 6793 5
+ 245 6799
+ 6780 6800
* 6793 1
= 6801 6802
= 6801 1
+ 226 460
+ 1197 6805
+ 64 6806
* 4662 107
* 6793 1234
= 1 6809
= 6809 1
* 5350 4142
+ 17 285
* 6813 4145
= 6814 1
+ 1197 460
+ 4149 6816
+ 230 245
+ 2806 1363
+ 6818 6819
= 6820 1
+ 226 6816
+ 64 6822
+ 245 6819
+ 230 6824
= 6825 4114
+ 2806 1
+ 245 6827
+ 2806 507
= 6828 6829
spec 1457 1197 1458
spec 6830 460 6831
refl 6823
law 6833
subst 6826 6822 6806 6832 6834
+ 6818 1
= 6836 4966
spec 4135 226 4136
spec 6837 6816 6838
subst 6821 6823 6807 6835 6839
* 294 4142
+ 4160 6841
* 285 4145
+ 4163 6843
= 6844 1
+ 4149 6841
+ 6818 6843
= 6847 6836
= 6843 1
+ 1796 388
* 285 5
+ 6851 6780
= 6852 1
+ 1197 388
+ 2806 6780
= 6855 6827
= 2568 3905
spec 66 294 313
spec 6857 106 6858
refl 6854
law 6860
subst 6856 388 460 6859 6861
+ 1 6780
= 6852 6863
spec 6857 1 6858
refl 6850
law 6866
subst 6864 1796 1197 6865 6867
subst 6853 6854 6816 6862 6868
* 285 8
+ 6851 2568
= 6870 6871
* 288 8
* 288 5
+ 6874 1856
= 6873 6875
all 6876
spec 74 294 313
spec 6877 1 6878
spec 6872 106 6879
subst 6849 6850 6816 6869 6880
refl 6846
law 6882
subst 6848 6841 6816 6881 6883
+ 1 6843
= 6844 6885
refl 6842
law 6887
subst 6886 4160 4149 4187 6888
subst 6845 6846 6817 6884 6889
* 6813 1
+ 70 2568
= 6891 6892
spec 1192 294 1193
spec 6893 4142 6894
subst 6815 6842 6817 6890 6895
subst 6815 6817 6807 6840 6896
* 5350 107
* 6813 1234
= 6899 6891
refl 6898
law 6901
subst 6900 107 4142 4216 6902
* 1 1234
= 6809 6904
spec 1771 5 1772
refl 6808
law 6907
subst 6905 4662 5350 6906 6908
subst 6811 6898 6812 6903 6909
subst 6811 6812 6807 6897 6910
subst 6810 6808 6807 6911 6908
+ 1197 226
+ 64 6913
+ 460 6914
+ 2806 245
+ 230 6916
+ 1363 6917
= 6918 1
+ 460 6913
+ 64 6920
+ 1363 6916
+ 230 6922
= 6923 4114
= 6922 1
+ 460 226
+ 1197 6926
+ 1363 245
+ 2806 6928
= 6929 6827
spec 5695 226 5696
refl 6927
law 6932
subst 6930 6926 6805 6931 6933
+ 1363 6827
+ 2806 1470
= 6935 6936
spec 5824 1197 5825
spec 6937 226 6938
subst 6925 6927 6806 6934 6939
refl 6921
law 6941
subst 6924 6920 6806 6940 6942
+ 1363 4114
+ 230 1470
= 6944 6945
spec 5824 64 5825
spec 6946 6913 6947
subst 6919 6921 6807 6943 6948
* 4662 1
+ 226 6950
+ 460 6951
+ 1363 6800
= 6953 1470
= 6800 1
+ 64 1197
+ 226 6956
+ 230 2806
+ 245 6958
= 6959 1
+ 226 1197
+ 64 6961
+ 245 2806
+ 230 6963
= 6964 4114
spec 5592 1197 5593
refl 6962
law 6967
subst 6965 6961 6913 6966 6968
spec 4967 1197 4968
subst 6960 6962 6914 6969 6970
= 6800 507
= 6799 1
* 5350 1
* 6813 5
= 6975 1
+ 59 1796
+ 69 6851
= 6978 1
+ 64 1796
+ 230 6851
= 6981 4114
refl 6980
law 6983
subst 6982 1796 1197 6865 6984
+ 1 6851
= 6978 6986
refl 6977
law 6988
subst 6987 59 64 4176 6989
subst 6979 6980 6956 6985 6990
spec 6893 1 6894
subst 6976 6977 6956 6991 6992
= 6799 64
refl 6950
law 6995
subst 6994 4662 5350 6906 6996
subst 6973 6974 6956 6993 6997
refl 6951
law 6999
subst 6972 6950 6956 6998 7000
subst 6955 6957 6914 6971 7001
refl 6952
law 7003
subst 6954 6951 6914 7002 7004
+ 1 6800
= 6801 7006
+ 388 6951
refl 7008
law 7009
subst 7007 388 460 6859 7010
subst 6804 6952 6915 7005 7011
subst 6804 6915 6807 6949 7012
subst 6804 6807 6808 6912 7013
subst 6803 107 17 4607 7014
subst 6792 4662 121 6798 7015
mp 6788 6789 7016
intro 7017
mp 6785 313 7018
intro 7019
gen 7020
mp 110 313 7021
intro 7022
dne 7023
mp 6779 313 7024
intro 7025
gen 7026
mp 125 313 7027
intro 7028
dne 7029
intro 7030
intro 7031
gen 7032
gen 7033
gen 7034
gen 7035
mp 139 6774 7036
intro 7037
= 4350 17
spec 5998 8 313
+ 294 18
= 7041 1
= 7041 13
= 1 4854
refl 1234
law 7045
subst 7044 1234 106 313 7046
subst 2844 106 1234 7047 2853
+ 1 4145
+ 4854 5
= 1 7050
= 7050 1
+ 4715 5
= 7053 1
+ 5 4213
spec 32 121 6718
+ 17 4662
= 7057 25
refl 4351
law 7059
subst 7058 122 4213 5392 7060
+ 4715 1
+ 17 4017
= 7062 7063
spec 4121 121 4122
spec 7064 1 7065
subst 7054 4351 7055 7061 7066
subst 7054 7055 7049 7056 7067
= 7050 13
refl 4366
law 7070
subst 7069 1234 4145 4860 7071
subst 7052 6748 7049 7068 7072
subst 7051 4366 7049 7073 7071
+ 121 13
+ 5 17
+ 294 7076
= 7077 1
+ 1 1234
+ 5 4854
= 7080 8
refl 7079
law 7082
subst 7081 1234 4145 4860 7083
spec 4867 1 4868
spec 4225 5 7085
subst 7078 7079 7049 7084 7086
= 7041 4017
refl 4350
law 7089
subst 7088 8 13 6542 7090
subst 7042 7075 7049 7087 7091
subst 7042 7049 4366 7074 7092
subst 7043 1234 106 7048 7093
subst 7042 107 17 4607 7094
mp 7039 7040 7095
intro 7096
mp 6000 313 7097
intro 7098
gen 7099
mp 110 313 7100
intro 7101
dne 7102
mp 3949 313 7103
intro 7104
gen 7105
mp 110 313 7106
intro 7107
dne 7108
intro 7109
intro 7110
gen 7111
gen 7112
gen 7113
mp 120 7038 7114
intro 7115
= 4241 1
spec 100 0 313
= 2862 1
subst 7119 5 1 313 4881
mp 7117 7118 7120
intro 7121
intro 7122
gen 7123
gen 7124
mp 105 7116 7125
intro 7126
= 4233 175
spec 94 51 313
subst 5547 175 494 4255 5550
subst 4238 494 175 7130 4235
mp 7128 7129 7131
intro 7132
gen 7133
mp 97 7127 7134
intro 7135
spec 89 1 313
spec 3 1 313
mp 3 7137 7138
intro 7139
gen 7140
mp 92 7136 7141
intro 7142
= 4239 1
spec 84 0 313
mp 7144 7145 4245
intro 7146
gen 7147
mp 87 7143 7148
intro 7149
+ 106 17
* 7151 5
= 7152 1
* 1 18
* 5 7151
= 7155 1
+ 227 64
+ 226 230
= 7158 1
+ 70 64
+ 129 230
+ 129 1
= 7161 7162
spec 66 1 313
spec 65 5 7164
refl 7160
law 7166
subst 7163 64 59 7165 7167
= 7158 5113
spec 65 17 7164
refl 7157
law 7171
subst 7169 227 70 7170 7172
subst 7159 7160 77 7168 7173
* 5 107
+ 226 59
= 7175 7176
spec 73 17 4820
spec 7177 5 7178
subst 7156 7157 77 7174 7179
* 7151 1
* 1 7151
= 7181 7182
spec 66 18 313
spec 7183 1 7184
subst 7153 7154 77 7180 7185
gen 7186
gen 7187
gen 7188
mp 81 7150 7189
intro 7190
* 17 6277
+ 69 202
= 7192 7193
imp 72 7194
all 7195
* 5 4239
* 5 0
+ 59 7198
= 7197 7199
ind 72
* 17 4241
= 7202 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 7206 7207
* 17 0
= 1 7209
mul0 5
law 7211
refl 7198
law 7213
subst 7210 7198 0 7212 7214
refl 7205
law 7216
subst 7208 0 7198 7215 7217
= 1 7206
add0 59
law 7220
subst 7219 7205 59 7221 7217
subst 7204 7205 7199 7218 7222
= 7202 70
refl 7197
law 7225
subst 7224 4239 1 4245 7226
subst 7203 59 7199 7223 7227
mp 7200 7201 7228
* 106 6296
= 7230 1
* 17 9
* 106 6294
= 7233 1
+ 68 17
* 106 18
+ 7236 106
= 7237 1
+ 71 17
+ 341 129
+ 7240 106
= 7241 1
+ 70 17
+ 69 7243
+ 129 106
+ 341 7245
+ 341 1
= 7246 7247
mulS 17 1
law 7249
subst 6054 202 7243 7250 4505
refl 7244
law 7252
subst 7248 7243 202 7251 7253
+ 7240 1
+ 341 7162
= 7255 7256
+ 392 5
+ 7258 1
+ 392 8
= 7259 7260
all 7261
spec 23 69 313
spec 7262 70 7263
spec 7257 17 7264
subst 7242 7244 7193 7254 7265
= 7237 4142
refl 7235
law 7268
subst 7267 68 71 313 7269
subst 7238 7239 7193 7266 7270
mulS 17 8
law 7272
subst 7234 7235 7193 7271 7273
= 7230 1189
refl 7192
law 7276
subst 7275 6277 9 6299 7277
subst 7231 7232 7193 7274 7278
intro 7279
gen 7280
mp 7196 7229 7281
gen 7282
gen 7283
mp 75 7191 7284
intro 7285
* 175 5
= 203 7287
imp 65 7288
all 7289
= 1131 48
ind 65
= 7198 1
* 0 5
= 1 7294
spec 49 1 313
refl 48
law 7297
subst 7295 48 0 7296 7298
mul0 1
law 7300
subst 7293 0 48 7299 7301
mp 7291 7292 7302
+ 59 5
+ 69 17
= 7305 1
* 6 17
= 1 7307
spec 62 1 313
spec 61 5 7309
refl 7287
law 7311
subst 7308 7287 4267 7310 7312
= 7305 42
refl 7304
law 7315
subst 7314 59 64 313 7316
subst 7306 4267 7287 7313 7317
mulS 5 1
law 7319
subst 4283 7304 7287 7318 7320
intro 7321
gen 7322
mp 7290 7303 7323
gen 7324
mp 67 7286 7325
intro 7326
* 6 175
+ 203 175
= 7328 7329
imp 61 7330
all 7331
* 175 0
+ 1131 0
= 7333 7334
ind 61
* 6 0
= 7337 1
= 0 1
+ 7198 0
= 1 7340
add0 1131
law 7342
refl 7334
law 7344
subst 7341 7334 1131 7343 7345
= 1 7198
refl 1131
law 7348
subst 7347 1131 0 7301 7349
subst 7339 1131 7334 7346 7350
mul0 175
law 7352
subst 7338 0 7334 7351 7353
mp 7335 7336 7354
* 150 6
= 7356 1
+ 58 6
* 150 5
+ 7359 150
= 7360 1
+ 60 6
+ 69 5
+ 7363 150
= 7364 1
+ 60 5
s 7366
+ 7363 17
s 7368
= 7369 1
+ 7304 1
s 7371
+ 7305 5
s 7373
= 7374 1
+ 7304 175
+ 7305 6
= 7377 6516
= 1 215
subst 7379 203 7304 7320 4311
refl 7376
law 7381
subst 7378 7304 203 7380 7382
= 1 7377
addS 7304 1
law 7385
subst 7384 7376 7372 7386 7382
subst 7375 7376 7329 7383 7387
= 7369 175
+ 7363 1
+ 7207 5
= 7390 7391
+ 341 5
+ 7393 1
+ 7247 5
= 7394 7395
all 7396
spec 29 59 313
spec 7397 1 7398
spec 7392 5 7399
refl 7367
law 7401
subst 7389 7366 7371 7400 7402
subst 7370 7372 7329 7388 7403
addS 60 5
law 7405
subst 7365 7367 7329 7404 7406
= 7360 6520
refl 7358
law 7409
subst 7408 58 60 313 7410
subst 7361 7362 7329 7407 7411
mulS 6 1
law 7413
subst 7357 7358 7329 7412 7414
intro 7415
gen 7416
mp 7332 7355 7417
gen 7418
mp 63 7327 7419
intro 7420
* 51 175
= 7422 175
imp 56 7423
all 7424
* 51 0
= 7426 0
ind 56
mul0 51
law 7429
mp 7427 7428 7430
* 51 6
= 7432 1
+ 55 51
* 51 5
+ 7435 51
= 7436 1
+ 55 0
s 7438
+ 7435 0
s 7440
= 7441 1
s 55
s 7435
= 7444 175
refl 7443
law 7446
subst 7445 55 1 313 7447
= 7441 175
add0 55
law 7450
refl 7439
law 7452
subst 7449 7438 55 7451 7453
subst 7442 7443 175 7448 7454
addS 55 0
law 7456
subst 7437 7439 175 7455 7457
mulS 51 1
law 7459
subst 7433 7434 175 7458 7460
intro 7461
gen 7462
mp 7425 7431 7463
mp 57 7421 7464
intro 7465
= 1284 1
+ 1131 1
+ 7198 5
= 7469 1
= 7469 13
refl 7468
law 7472
subst 7471 1131 0 7301 7473
subst 7470 2 1 7138 7474
mulS 1 0
law 7476
subst 7467 7468 1 7475 7477
gen 7478
mp 54 7466 7479
intro 7480
* 0 175
= 7482 0
imp 49 7483
all 7484
* 0 0
= 7486 0
ind 49
mul0 0
law 7489
mp 7487 7488 7490
* 0 6
= 7492 1
+ 48 0
+ 7294 0
= 7495 1
add0 48
law 7497
subst 7496 48 0 313 7498
mulS 0 1
law 7500
subst 7493 7494 0 7499 7501
intro 7502
gen 7503
mp 7485 7491 7504
mp 50 7481 7505
intro 7506
= 107 25
imp 7508 224
= 122 8
imp 7510 5632
all 7511
spec 40 17 313
spec 7512 5 7513
spec 7509 1 7514
= 140 1
= 6602 1
spec 14 5 4234
subst 7517 13 8 7518 313
subst 7516 42 8 7519 6642
mp 36 7515 7520
intro 7521
gen 7522
gen 7523
gen 7524
mp 47 7507 7525
intro 7526
+ 17 175
= 7528 6277
imp 7529 37
imp 38 7530
all 7531
= 4241 4239
imp 7533 98
ind 38
subst 7119 4239 1 4245 313
subst 3744 4241 1 7536 6534
intro 7537
mp 7534 7535 7538
= 6597 9
inj 25 8
law 7541
+ 106 6
= 7543 1
subst 7544 6277 9 6299 313
= 1 7543
addS 17 1
law 7547
refl 7528
law 7549
subst 7546 7528 6597 7548 7550
subst 6600 7528 9 7545 7551
mp 7540 7542 7552
mp 36 313 7553
intro 7554
intro 7555
gen 7556
mp 7532 7539 7557
gen 7558
gen 7559
mp 41 7527 7560
intro 7561
+ 106 18
= 7563 1
+ 7151 5
= 7565 1
+ 7076 1
+ 17 106
+ 7568 1
+ 17 107
= 7569 7570
spec 4121 17 4122
spec 7571 1 7572
= 7565 13
spec 4483 5 4484
refl 19
law 7576
subst 7574 18 7076 7575 7577
subst 7566 7567 31 7573 7578
= 1 7565
+ 7151 1
+ 106 25
= 7581 7582
spec 4368 5 4369
spec 7583 1 7584
subst 7580 19 20 7585 7577
subst 7564 19 31 7579 7586
gen 7587
gen 7588
gen 7589
mp 35 7562 7590
intro 7591
+ 17 13
+ 140 17
= 1 7594
spec 4368 1 4369
spec 4120 5 7596
refl 26
law 7598
subst 7595 26 7593 7597 7599
= 7563 107
refl 20
law 7602
subst 7601 8 13 6542 7603
subst 7564 7593 26 7600 7604
subst 7566 20 26 7605 7585
gen 7606
gen 7607
gen 7608
mp 30 7592 7609
intro 7610
+ 18 175
+ 17 6277
= 7612 7613
imp 21 7614
all 7615
+ 8 0
+ 5 4239
= 7617 7618
ind 21
+ 18 0
= 7621 1
= 18 25
= 1 4241
refl 4239
law 7625
subst 7624 4239 1 4245 7626
refl 8
law 7628
subst 7623 1 4239 7627 7629
add0 8
law 7631
subst 7622 8 7618 7630 7632
mp 7619 7620 7633
+ 7151 6
= 7635 1
s 19
s 7565
= 7638 1
s 20
s 7563
= 7641 1
+ 17 9
+ 106 6294
= 7644 107
refl 7643
law 7646
subst 7645 9 6277 6302 7647
= 1 7644
addS 17 8
law 7650
subst 7649 7643 7640 7651 7647
subst 7642 7643 7613 7648 7652
= 7638 175
refl 7637
law 7655
subst 7654 19 20 313 7656
subst 7639 7640 7613 7653 7657
addS 18 1
law 7659
subst 7636 7637 7613 7658 7660
intro 7661
gen 7662
mp 7616 7634 7663
gen 7664
gen 7665
mp 24 7611 7666
intro 7667
+ 175 5
= 6277 7669
imp 14 7670
all 7671
= 4239 2
ind 14
+ 0 5
= 1 7675
refl 2
law 7677
subst 7676 2 1 7138 7678
subst 7117 1 2 7679 4245
mp 7673 7674 7680
s 13
+ 6 17
= 1 7683
spec 11 1 313
spec 10 5 7685
refl 7669
law 7687
subst 7684 7669 7682 7686 7688
= 6294 175
refl 9
law 7691
subst 7690 8 13 313 7692
subst 6295 7682 7669 7689 7693
subst 6528 9 7669 7694 6299
intro 7695
gen 7696
mp 7672 7681 7697
gen 7698
mp 16 7668 7699
intro 7700
+ 6 175
s 6277
= 7702 7703
imp 10 7704
all 7705
+ 175 0
= 7707 4240
ind 10
+ 6 0
= 7710 1
subst 6472 1 4239 7627 5550
add0 175
law 7713
subst 7711 175 4240 7712 7714
mp 7708 7709 7715
+ 150 6
= 7717 1
s 7
s 6529
= 7720 1
s 9
s 6294
= 7723 175
refl 7722
law 7725
subst 7724 9 6277 6302 7726
= 7720 175
refl 7719
law 7729
subst 7728 7 9 313 7730
subst 7721 7722 7703 7727 7731
addS 6 1
law 7733
subst 7718 7719 7703 7732 7734
intro 7735
gen 7736
mp 7706 7716 7737
gen 7738
mp 12 7701 7739
intro 7740
+ 0 175
= 7742 175
imp 3 7743
all 7744
+ 0 0
= 7746 0
ind 3
add0 0
law 7749
mp 7747 7748 7750
+ 0 6
= 7752 1
s 2
s 7675
= 7755 175
refl 7754
law 7757
subst 7756 2 1 313 7758
addS 0 1
law 7760
subst 7753 7754 175 7759 7761
intro 7762
gen 7763
mp 7745 7751 7764
mp 4 7741 7765"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (n4 + 0)) + n8) = (n5 + 0)) → False)) → False) → (((n2 + ((n5 * n6) + (n4 * n7))) = (n3 + ((n4 * n6) + (n5 * n7)))) → (((((∀ n8 : Nat, ((((Nat.succ (n0 + n7)) + n8) = (n1 + n6)) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ (n2 + ((n5 * n0) + (n4 * n1)))) + n8) = (n3 + ((n4 * n0) + (n5 * n1)))) → False)) → False)) → ((((∀ n8 : Nat, ((((Nat.succ (n2 + ((n5 * n0) + (n4 * n1)))) + n8) = (n3 + ((n4 * n0) + (n5 * n1)))) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ (n0 + n7)) + n8) = (n1 + n6)) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (n4 + 0)) + n8) = (n5 + 0))) → (((n2 + ((n5 * n6) + (n4 * n7))) = (n3 + ((n4 * n6) + (n5 * n7)))) → (((∃ n8 : Nat, (((Nat.succ (n0 + n7)) + n8) = (n1 + n6))) → (∃ n8 : Nat, (((Nat.succ (n2 + ((n5 * n0) + (n4 * n1)))) + n8) = (n3 + ((n4 * n0) + (n5 * n1)))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n2 + ((n5 * n0) + (n4 * n1)))) + n8) = (n3 + ((n4 * n0) + (n5 * n1))))) → (∃ n8 : Nat, (((Nat.succ (n0 + n7)) + n8) = (n1 + n6))))))))))))))) :=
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
