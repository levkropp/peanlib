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
s 48
+ 49 4
+ 25 27
= 50 51
imp 52 9
all 53
imp 54 9
v n12
* 17 56
* 13 23
+ 57 58
* 36 6
* 24 1
+ 60 61
+ 59 62
s 63
+ 64 4
* 13 56
* 17 23
+ 66 67
* 24 6
* 36 1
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
v n6
v n12
* 291 292
v n5
v n11
* 294 295
+ 293 296
v n7
v n10
* 298 299
v n8
v n9
* 301 302
+ 300 303
+ 297 304
s 305
+ 306 1
* 294 292
* 291 295
+ 308 309
* 301 299
* 298 302
+ 311 312
+ 310 313
= 307 314
imp 315 89
all 316
imp 317 89
+ 127 5
s 319
+ 320 1
+ 112 17
= 321 322
imp 323 89
all 324
imp 325 89
imp 318 326
imp 326 318
hyp
* 319 299
* 322 302
+ 330 331
s 332
+ 333 1
* 322 299
* 319 302
+ 335 336
= 334 337
imp 338 89
all 339
imp 340 89
* 332 291
* 337 294
+ 342 343
s 344
+ 345 1
* 337 291
* 332 294
+ 347 348
= 346 349
imp 350 89
all 351
imp 352 89
v n13
* 298 354
+ 355 293
* 301 295
* 302 299
+ 357 358
+ 356 359
s 360
+ 361 1
* 291 354
* 298 292
+ 363 364
* 302 295
+ 366 311
+ 365 367
= 362 368
imp 369 89
all 370
imp 371 89
spec 370 1 329
* 302 127
* 299 112
+ 374 375
+ 292 376
* 377 291
* 299 127
* 302 112
+ 379 380
+ 295 381
* 382 294
+ 378 383
* 294 17
* 291 5
+ 385 386
+ 301 387
* 388 302
* 291 17
* 294 5
+ 390 391
+ 298 392
* 393 299
+ 389 394
+ 384 395
* 346 51
* 349 0
+ 397 398
+ 396 399
* 382 291
* 377 294
+ 401 402
* 393 302
* 388 299
+ 404 405
+ 403 406
* 349 51
* 346 0
+ 408 409
+ 407 410
= 400 411
+ 307 411
+ 314 411
= 413 414
+ 361 5
+ 416 1
+ 368 1
= 417 418
= 416 368
imp 419 420
v n14
* 301 422
+ 423 355
* 302 292
* 299 295
+ 425 426
+ 424 427
s 428
+ 429 17
+ 430 1
= 431 8
= 430 5
imp 432 433
all 434
spec 40 307 329
spec 435 314 436
spec 421 411 437
mp 415 438 329
intro 439
* 295 294
+ 441 379
+ 292 442
* 443 298
* 299 294
* 295 127
+ 445 446
+ 354 447
* 448 291
+ 444 449
* 298 112
+ 451 390
+ 301 452
* 453 299
* 291 112
* 298 17
+ 455 456
+ 302 457
* 458 295
+ 454 459
+ 450 460
+ 127 112
* 462 295
+ 294 17
* 464 299
+ 463 465
* 466 298
* 464 295
* 462 299
+ 468 469
* 470 291
+ 467 471
* 472 51
* 470 298
* 466 291
+ 474 475
s 476
+ 477 5
* 478 0
+ 473 479
+ 461 480
+ 416 481
= 482 1
+ 314 400
+ 368 481
= 418 485
* 448 298
* 443 291
+ 487 488
* 458 299
* 453 295
+ 490 491
+ 489 492
* 478 51
* 472 0
+ 494 495
+ 493 496
= 1 497
refl 400
law 499
subst 498 400 411 329 500
refl 414
law 502
subst 486 411 400 501 503
* 294 302
* 5 505
* 294 299
* 5 507
* 291 302
* 5 509
* 291 299
* 5 511
* 17 505
* 17 507
* 17 509
* 17 511
* 112 505
* 112 507
* 112 509
* 112 511
* 127 505
* 127 507
* 127 509
* 127 511
+ 303 311
+ 300 525
+ 312 526
+ 293 527
+ 309 528
+ 308 529
+ 296 530
+ 524 531
+ 523 532
+ 522 533
+ 521 534
+ 520 535
+ 519 536
+ 518 537
+ 517 538
+ 516 539
+ 515 540
+ 514 541
+ 513 542
+ 512 543
+ 510 544
+ 508 545
+ 506 546
+ 1 547
+ 51 548
+ 368 497
= 1 550
= 550 1
+ 312 311
+ 309 553
+ 308 554
+ 293 304
+ 296 556
+ 524 557
+ 523 558
+ 522 559
+ 521 560
+ 520 561
+ 519 562
+ 518 563
+ 517 564
+ 516 565
+ 515 566
+ 514 567
+ 513 568
+ 512 569
+ 510 570
+ 508 571
+ 506 572
+ 1 573
+ 51 574
+ 555 575
+ 311 366
+ 364 577
+ 363 578
* 17 309
* 17 300
* 298 295
* 17 582
* 112 309
* 112 300
* 112 582
* 127 309
* 127 300
* 127 582
* 294 511
* 294 309
* 294 300
* 294 582
+ 355 359
+ 293 594
+ 593 595
+ 592 596
+ 591 597
+ 590 598
+ 589 599
+ 588 600
+ 587 601
+ 524 602
+ 586 603
+ 585 604
+ 584 605
+ 520 606
+ 583 607
+ 581 608
+ 580 609
+ 516 610
+ 5 611
+ 51 612
+ 579 613
= 614 1
+ 296 529
+ 524 616
+ 523 617
+ 522 618
+ 521 619
+ 520 620
+ 519 621
+ 518 622
+ 517 623
+ 516 624
+ 515 625
+ 514 626
+ 513 627
+ 512 628
+ 510 629
+ 508 630
+ 506 631
+ 1 632
+ 51 633
+ 308 634
+ 358 366
+ 357 636
+ 311 637
+ 355 638
+ 364 639
+ 293 640
+ 593 641
+ 592 642
+ 591 643
+ 590 644
+ 589 645
+ 588 646
+ 587 647
+ 524 648
+ 586 649
+ 585 650
+ 584 651
+ 520 652
+ 583 653
+ 581 654
+ 580 655
+ 516 656
+ 5 657
+ 51 658
+ 363 659
= 660 1
+ 308 633
+ 51 662
+ 363 658
+ 51 664
+ 51 1
= 665 666
= 664 1
+ 308 632
+ 1 669
+ 363 657
+ 5 671
= 672 8
= 671 1
+ 308 631
+ 506 675
+ 363 656
+ 516 677
+ 516 1
= 678 679
= 677 1
+ 308 630
+ 508 682
+ 363 655
+ 580 684
+ 580 1
= 685 686
= 684 1
+ 308 629
+ 510 689
+ 363 654
+ 581 691
+ 581 1
= 692 693
= 691 1
+ 308 628
+ 512 696
+ 363 653
+ 583 698
+ 583 1
= 699 700
= 698 1
+ 308 627
+ 513 703
+ 363 652
+ 520 705
+ 520 1
= 706 707
= 705 1
+ 308 626
+ 514 710
+ 363 651
+ 584 712
+ 584 1
= 713 714
= 712 1
+ 308 625
+ 515 717
+ 363 650
+ 585 719
+ 585 1
= 720 721
= 719 1
+ 308 624
+ 516 724
+ 363 649
+ 586 726
+ 586 1
= 727 728
= 726 1
+ 308 623
+ 517 731
+ 363 648
+ 524 733
+ 524 1
= 734 735
= 733 1
+ 308 622
+ 518 738
+ 363 647
+ 587 740
+ 587 1
= 741 742
= 740 1
+ 308 621
+ 519 745
+ 363 646
+ 588 747
+ 588 1
= 748 749
= 747 1
+ 308 620
+ 520 752
+ 363 645
+ 589 754
+ 589 1
= 755 756
= 754 1
+ 308 619
+ 521 759
+ 363 644
+ 590 761
+ 590 1
= 762 763
= 761 1
+ 308 618
+ 522 766
+ 363 643
+ 591 768
+ 591 1
= 769 770
= 768 1
+ 308 617
+ 523 773
+ 363 642
+ 592 775
+ 592 1
= 776 777
= 775 1
+ 308 616
+ 524 780
+ 363 641
+ 593 782
+ 593 1
= 783 784
+ 293 1
+ 363 786
+ 363 1
+ 293 788
= 787 789
* 298 422
+ 791 8
+ 791 1
+ 5 793
= 792 794
all 795
spec 34 308 329
spec 796 296 797
spec 790 529 798
refl 781
law 800
subst 785 780 531 799 801
+ 363 784
+ 593 788
= 803 804
spec 796 524 797
spec 805 616 806
subst 779 781 532 802 807
refl 774
law 809
subst 778 773 532 808 810
+ 363 777
+ 592 788
= 812 813
spec 796 523 797
spec 814 617 815
subst 772 774 533 811 816
refl 767
law 818
subst 771 766 533 817 819
+ 363 770
+ 591 788
= 821 822
spec 796 522 797
spec 823 618 824
subst 765 767 534 820 825
refl 760
law 827
subst 764 759 534 826 828
+ 363 763
+ 590 788
= 830 831
spec 796 521 797
spec 832 619 833
subst 758 760 535 829 834
refl 753
law 836
subst 757 752 535 835 837
+ 363 756
+ 589 788
= 839 840
spec 796 520 797
spec 841 620 842
subst 751 753 536 838 843
refl 746
law 845
subst 750 745 536 844 846
+ 363 749
+ 588 788
= 848 849
spec 796 519 797
spec 850 621 851
subst 744 746 537 847 852
refl 739
law 854
subst 743 738 537 853 855
+ 363 742
+ 587 788
= 857 858
spec 796 518 797
spec 859 622 860
subst 737 739 538 856 861
refl 732
law 863
subst 736 731 538 862 864
+ 363 735
+ 524 788
= 866 867
spec 796 517 797
spec 868 623 869
subst 730 732 539 865 870
refl 725
law 872
subst 729 724 539 871 873
+ 363 728
+ 586 788
= 875 876
spec 796 516 797
spec 877 624 878
subst 723 725 540 874 879
refl 718
law 881
subst 722 717 540 880 882
+ 363 721
+ 585 788
= 884 885
spec 796 515 797
spec 886 625 887
subst 716 718 541 883 888
refl 711
law 890
subst 715 710 541 889 891
+ 363 714
+ 584 788
= 893 894
spec 796 514 797
spec 895 626 896
subst 709 711 542 892 897
refl 704
law 899
subst 708 703 542 898 900
+ 363 707
+ 520 788
= 902 903
spec 796 513 797
spec 904 627 905
subst 702 704 543 901 906
refl 697
law 908
subst 701 696 543 907 909
+ 363 700
+ 583 788
= 911 912
spec 796 512 797
spec 913 628 914
subst 695 697 544 910 915
refl 690
law 917
subst 694 689 544 916 918
+ 363 693
+ 581 788
= 920 921
spec 796 510 797
spec 922 629 923
subst 688 690 545 919 924
refl 683
law 926
subst 687 682 545 925 927
+ 363 686
+ 580 788
= 929 930
spec 796 508 797
spec 931 630 932
subst 681 683 546 928 933
refl 676
law 935
subst 680 675 546 934 936
+ 363 679
+ 516 788
= 938 939
spec 796 506 797
spec 940 631 941
subst 674 676 547 937 942
refl 670
law 944
subst 673 669 547 943 945
+ 363 8
+ 5 788
= 947 948
spec 796 1 797
spec 949 632 950
subst 668 670 548 946 951
refl 663
law 953
subst 667 662 548 952 954
+ 363 666
+ 51 788
= 956 957
spec 796 51 797
spec 958 633 959
subst 661 663 549 955 960
+ 554 575
+ 308 962
+ 578 613
+ 363 964
= 965 788
= 964 1
+ 296 528
+ 524 968
+ 523 969
+ 522 970
+ 521 971
+ 520 972
+ 519 973
+ 518 974
+ 517 975
+ 516 976
+ 515 977
+ 514 978
+ 513 979
+ 512 980
+ 510 981
+ 508 982
+ 506 983
+ 1 984
+ 51 985
+ 309 986
+ 293 639
+ 593 988
+ 592 989
+ 591 990
+ 590 991
+ 589 992
+ 588 993
+ 587 994
+ 524 995
+ 586 996
+ 585 997
+ 584 998
+ 520 999
+ 583 1000
+ 581 1001
+ 580 1002
+ 516 1003
+ 5 1004
+ 51 1005
+ 364 1006
= 1007 1
+ 309 985
+ 51 1009
+ 364 1005
+ 51 1011
= 1012 666
= 1011 1
+ 309 984
+ 1 1015
+ 364 1004
+ 5 1017
= 1018 8
= 1017 1
+ 309 983
+ 506 1021
+ 364 1003
+ 516 1023
= 1024 679
= 1023 1
+ 309 982
+ 508 1027
+ 364 1002
+ 580 1029
= 1030 686
= 1029 1
+ 309 981
+ 510 1033
+ 364 1001
+ 581 1035
= 1036 693
= 1035 1
+ 309 980
+ 512 1039
+ 364 1000
+ 583 1041
= 1042 700
= 1041 1
+ 309 979
+ 513 1045
+ 364 999
+ 520 1047
= 1048 707
= 1047 1
+ 309 978
+ 514 1051
+ 364 998
+ 584 1053
= 1054 714
= 1053 1
+ 309 977
+ 515 1057
+ 364 997
+ 585 1059
= 1060 721
= 1059 1
+ 309 976
+ 516 1063
+ 364 996
+ 586 1065
= 1066 728
= 1065 1
+ 309 975
+ 517 1069
+ 364 995
+ 524 1071
= 1072 735
= 1071 1
+ 309 974
+ 518 1075
+ 364 994
+ 587 1077
= 1078 742
= 1077 1
+ 309 973
+ 519 1081
+ 364 993
+ 588 1083
= 1084 749
= 1083 1
+ 309 972
+ 520 1087
+ 364 992
+ 589 1089
= 1090 756
= 1089 1
+ 309 971
+ 521 1093
+ 364 991
+ 590 1095
= 1096 763
= 1095 1
+ 309 970
+ 522 1099
+ 364 990
+ 591 1101
= 1102 770
= 1101 1
+ 309 969
+ 523 1105
+ 364 989
+ 592 1107
= 1108 777
= 1107 1
+ 309 968
+ 524 1111
+ 364 988
+ 593 1113
= 1114 784
+ 364 786
+ 364 1
+ 293 1117
= 1116 1118
* 301 354
+ 1120 8
+ 1120 1
+ 5 1122
= 1121 1123
all 1124
spec 34 309 329
spec 1125 296 1126
spec 1119 528 1127
refl 1112
law 1129
subst 1115 1111 616 1128 1130
+ 364 784
+ 593 1117
= 1132 1133
spec 1125 524 1126
spec 1134 968 1135
subst 1110 1112 617 1131 1136
refl 1106
law 1138
subst 1109 1105 617 1137 1139
+ 364 777
+ 592 1117
= 1141 1142
spec 1125 523 1126
spec 1143 969 1144
subst 1104 1106 618 1140 1145
refl 1100
law 1147
subst 1103 1099 618 1146 1148
+ 364 770
+ 591 1117
= 1150 1151
spec 1125 522 1126
spec 1152 970 1153
subst 1098 1100 619 1149 1154
refl 1094
law 1156
subst 1097 1093 619 1155 1157
+ 364 763
+ 590 1117
= 1159 1160
spec 1125 521 1126
spec 1161 971 1162
subst 1092 1094 620 1158 1163
refl 1088
law 1165
subst 1091 1087 620 1164 1166
+ 364 756
+ 589 1117
= 1168 1169
spec 1125 520 1126
spec 1170 972 1171
subst 1086 1088 621 1167 1172
refl 1082
law 1174
subst 1085 1081 621 1173 1175
+ 364 749
+ 588 1117
= 1177 1178
spec 1125 519 1126
spec 1179 973 1180
subst 1080 1082 622 1176 1181
refl 1076
law 1183
subst 1079 1075 622 1182 1184
+ 364 742
+ 587 1117
= 1186 1187
spec 1125 518 1126
spec 1188 974 1189
subst 1074 1076 623 1185 1190
refl 1070
law 1192
subst 1073 1069 623 1191 1193
+ 364 735
+ 524 1117
= 1195 1196
spec 1125 517 1126
spec 1197 975 1198
subst 1068 1070 624 1194 1199
refl 1064
law 1201
subst 1067 1063 624 1200 1202
+ 364 728
+ 586 1117
= 1204 1205
spec 1125 516 1126
spec 1206 976 1207
subst 1062 1064 625 1203 1208
refl 1058
law 1210
subst 1061 1057 625 1209 1211
+ 364 721
+ 585 1117
= 1213 1214
spec 1125 515 1126
spec 1215 977 1216
subst 1056 1058 626 1212 1217
refl 1052
law 1219
subst 1055 1051 626 1218 1220
+ 364 714
+ 584 1117
= 1222 1223
spec 1125 514 1126
spec 1224 978 1225
subst 1050 1052 627 1221 1226
refl 1046
law 1228
subst 1049 1045 627 1227 1229
+ 364 707
+ 520 1117
= 1231 1232
spec 1125 513 1126
spec 1233 979 1234
subst 1044 1046 628 1230 1235
refl 1040
law 1237
subst 1043 1039 628 1236 1238
+ 364 700
+ 583 1117
= 1240 1241
spec 1125 512 1126
spec 1242 980 1243
subst 1038 1040 629 1239 1244
refl 1034
law 1246
subst 1037 1033 629 1245 1247
+ 364 693
+ 581 1117
= 1249 1250
spec 1125 510 1126
spec 1251 981 1252
subst 1032 1034 630 1248 1253
refl 1028
law 1255
subst 1031 1027 630 1254 1256
+ 364 686
+ 580 1117
= 1258 1259
spec 1125 508 1126
spec 1260 982 1261
subst 1026 1028 631 1257 1262
refl 1022
law 1264
subst 1025 1021 631 1263 1265
+ 364 679
+ 516 1117
= 1267 1268
spec 1125 506 1126
spec 1269 983 1270
subst 1020 1022 632 1266 1271
refl 1016
law 1273
subst 1019 1015 632 1272 1274
+ 364 8
+ 5 1117
= 1276 1277
spec 1125 1 1126
spec 1278 984 1279
subst 1014 1016 633 1275 1280
refl 1010
law 1282
subst 1013 1009 633 1281 1283
+ 364 666
+ 51 1117
= 1285 1286
spec 1125 51 1126
spec 1287 985 1288
subst 1008 1010 634 1284 1289
+ 553 575
+ 309 1291
+ 577 613
+ 364 1293
= 1294 1117
= 1293 1
+ 293 526
+ 296 1297
+ 524 1298
+ 523 1299
+ 522 1300
+ 521 1301
+ 520 1302
+ 519 1303
+ 518 1304
+ 517 1305
+ 516 1306
+ 515 1307
+ 514 1308
+ 513 1309
+ 512 1310
+ 510 1311
+ 508 1312
+ 506 1313
+ 1 1314
+ 51 1315
+ 312 1316
+ 355 637
+ 293 1318
+ 593 1319
+ 592 1320
+ 591 1321
+ 590 1322
+ 589 1323
+ 588 1324
+ 587 1325
+ 524 1326
+ 586 1327
+ 585 1328
+ 584 1329
+ 520 1330
+ 583 1331
+ 581 1332
+ 580 1333
+ 516 1334
+ 5 1335
+ 51 1336
+ 311 1337
= 1338 1
+ 312 1315
+ 51 1340
+ 311 1336
+ 51 1342
= 1343 666
= 1342 1
+ 312 1314
+ 1 1346
+ 311 1335
+ 5 1348
= 1349 8
= 1348 1
+ 312 1313
+ 506 1352
+ 311 1334
+ 516 1354
= 1355 679
= 1354 1
+ 312 1312
+ 508 1358
+ 311 1333
+ 580 1360
= 1361 686
= 1360 1
+ 312 1311
+ 510 1364
+ 311 1332
+ 581 1366
= 1367 693
= 1366 1
+ 312 1310
+ 512 1370
+ 311 1331
+ 583 1372
= 1373 700
= 1372 1
+ 312 1309
+ 513 1376
+ 311 1330
+ 520 1378
= 1379 707
= 1378 1
+ 312 1308
+ 514 1382
+ 311 1329
+ 584 1384
= 1385 714
= 1384 1
+ 312 1307
+ 515 1388
+ 311 1328
+ 585 1390
= 1391 721
= 1390 1
+ 312 1306
+ 516 1394
+ 311 1327
+ 586 1396
= 1397 728
= 1396 1
+ 312 1305
+ 517 1400
+ 311 1326
+ 524 1402
= 1403 735
= 1402 1
+ 312 1304
+ 518 1406
+ 311 1325
+ 587 1408
= 1409 742
= 1408 1
+ 312 1303
+ 519 1412
+ 311 1324
+ 588 1414
= 1415 749
= 1414 1
+ 312 1302
+ 520 1418
+ 311 1323
+ 589 1420
= 1421 756
= 1420 1
+ 312 1301
+ 521 1424
+ 311 1322
+ 590 1426
= 1427 763
= 1426 1
+ 312 1300
+ 522 1430
+ 311 1321
+ 591 1432
= 1433 770
= 1432 1
+ 312 1299
+ 523 1436
+ 311 1320
+ 592 1438
= 1439 777
= 1438 1
+ 312 1298
+ 524 1442
+ 311 1319
+ 593 1444
= 1445 784
= 1444 1
+ 312 1297
+ 296 1448
+ 311 1318
+ 293 1450
= 1451 786
+ 355 1
+ 311 1453
+ 311 1
+ 355 1455
= 1454 1456
+ 366 8
+ 366 1
+ 5 1459
= 1458 1460
all 1461
spec 34 312 329
spec 1462 293 1463
spec 1457 526 1464
refl 1449
law 1466
subst 1452 1448 528 1465 1467
+ 311 786
+ 293 1455
= 1469 1470
spec 1462 296 1463
spec 1471 1297 1472
subst 1447 1449 968 1468 1473
refl 1443
law 1475
subst 1446 1442 968 1474 1476
+ 311 784
+ 593 1455
= 1478 1479
spec 1462 524 1463
spec 1480 1298 1481
subst 1441 1443 969 1477 1482
refl 1437
law 1484
subst 1440 1436 969 1483 1485
+ 311 777
+ 592 1455
= 1487 1488
spec 1462 523 1463
spec 1489 1299 1490
subst 1435 1437 970 1486 1491
refl 1431
law 1493
subst 1434 1430 970 1492 1494
+ 311 770
+ 591 1455
= 1496 1497
spec 1462 522 1463
spec 1498 1300 1499
subst 1429 1431 971 1495 1500
refl 1425
law 1502
subst 1428 1424 971 1501 1503
+ 311 763
+ 590 1455
= 1505 1506
spec 1462 521 1463
spec 1507 1301 1508
subst 1423 1425 972 1504 1509
refl 1419
law 1511
subst 1422 1418 972 1510 1512
+ 311 756
+ 589 1455
= 1514 1515
spec 1462 520 1463
spec 1516 1302 1517
subst 1417 1419 973 1513 1518
refl 1413
law 1520
subst 1416 1412 973 1519 1521
+ 311 749
+ 588 1455
= 1523 1524
spec 1462 519 1463
spec 1525 1303 1526
subst 1411 1413 974 1522 1527
refl 1407
law 1529
subst 1410 1406 974 1528 1530
+ 311 742
+ 587 1455
= 1532 1533
spec 1462 518 1463
spec 1534 1304 1535
subst 1405 1407 975 1531 1536
refl 1401
law 1538
subst 1404 1400 975 1537 1539
+ 311 735
+ 524 1455
= 1541 1542
spec 1462 517 1463
spec 1543 1305 1544
subst 1399 1401 976 1540 1545
refl 1395
law 1547
subst 1398 1394 976 1546 1548
+ 311 728
+ 586 1455
= 1550 1551
spec 1462 516 1463
spec 1552 1306 1553
subst 1393 1395 977 1549 1554
refl 1389
law 1556
subst 1392 1388 977 1555 1557
+ 311 721
+ 585 1455
= 1559 1560
spec 1462 515 1463
spec 1561 1307 1562
subst 1387 1389 978 1558 1563
refl 1383
law 1565
subst 1386 1382 978 1564 1566
+ 311 714
+ 584 1455
= 1568 1569
spec 1462 514 1463
spec 1570 1308 1571
subst 1381 1383 979 1567 1572
refl 1377
law 1574
subst 1380 1376 979 1573 1575
+ 311 707
+ 520 1455
= 1577 1578
spec 1462 513 1463
spec 1579 1309 1580
subst 1375 1377 980 1576 1581
refl 1371
law 1583
subst 1374 1370 980 1582 1584
+ 311 700
+ 583 1455
= 1586 1587
spec 1462 512 1463
spec 1588 1310 1589
subst 1369 1371 981 1585 1590
refl 1365
law 1592
subst 1368 1364 981 1591 1593
+ 311 693
+ 581 1455
= 1595 1596
spec 1462 510 1463
spec 1597 1311 1598
subst 1363 1365 982 1594 1599
refl 1359
law 1601
subst 1362 1358 982 1600 1602
+ 311 686
+ 580 1455
= 1604 1605
spec 1462 508 1463
spec 1606 1312 1607
subst 1357 1359 983 1603 1608
refl 1353
law 1610
subst 1356 1352 983 1609 1611
+ 311 679
+ 516 1455
= 1613 1614
spec 1462 506 1463
spec 1615 1313 1616
subst 1351 1353 984 1612 1617
refl 1347
law 1619
subst 1350 1346 984 1618 1620
+ 311 8
+ 5 1455
= 1622 1623
spec 1462 1 1463
spec 1624 1314 1625
subst 1345 1347 985 1621 1626
refl 1341
law 1628
subst 1344 1340 985 1627 1629
+ 311 666
+ 51 1455
= 1631 1632
spec 1462 51 1463
spec 1633 1315 1634
subst 1339 1341 986 1630 1635
+ 311 575
+ 312 1637
+ 366 613
+ 311 1639
= 1640 1455
= 1639 1
+ 311 574
+ 51 1643
+ 366 612
+ 51 1645
= 1646 666
= 1645 1
+ 311 573
+ 1 1649
+ 366 611
+ 5 1651
= 1652 8
= 1651 1
+ 311 572
+ 506 1655
+ 366 610
+ 516 1657
= 1658 679
= 1657 1
+ 311 571
+ 508 1661
+ 366 609
+ 580 1663
= 1664 686
= 1663 1
+ 311 570
+ 510 1667
+ 366 608
+ 581 1669
= 1670 693
= 1669 1
+ 311 569
+ 512 1673
+ 366 607
+ 583 1675
= 1676 700
= 1675 1
+ 311 568
+ 513 1679
+ 366 606
+ 520 1681
= 1682 707
= 1681 1
+ 311 567
+ 514 1685
+ 366 605
+ 584 1687
= 1688 714
= 1687 1
+ 311 566
+ 515 1691
+ 366 604
+ 585 1693
= 1694 721
= 1693 1
+ 311 565
+ 516 1697
+ 366 603
+ 586 1699
= 1700 728
= 1699 1
+ 311 564
+ 517 1703
+ 366 602
+ 524 1705
= 1706 735
= 1705 1
+ 311 563
+ 518 1709
+ 366 601
+ 587 1711
= 1712 742
= 1711 1
+ 311 562
+ 519 1715
+ 366 600
+ 588 1717
= 1718 749
= 1717 1
+ 311 561
+ 520 1721
+ 366 599
+ 589 1723
= 1724 756
= 1723 1
+ 311 560
+ 521 1727
+ 366 598
+ 590 1729
= 1730 763
= 1729 1
+ 311 559
+ 522 1733
+ 366 597
+ 591 1735
= 1736 770
= 1735 1
+ 311 558
+ 523 1739
+ 366 596
+ 592 1741
= 1742 777
= 1741 1
+ 311 557
+ 524 1745
+ 366 595
+ 593 1747
= 1748 784
= 1747 1
+ 311 556
+ 296 1751
+ 366 594
+ 293 1753
= 1754 786
= 1753 1
+ 311 304
+ 293 1757
+ 366 359
+ 355 1759
= 1760 1453
= 1759 1
+ 311 303
+ 300 1763
+ 366 358
+ 357 1765
+ 357 1
= 1766 1767
+ 1 366
= 1459 1769
spec 15 311 329
spec 1770 303 1771
refl 1764
law 1773
subst 1768 1763 525 1772 1774
+ 366 1767
+ 357 1459
= 1776 1777
* 299 292
+ 1779 8
+ 1779 1
+ 5 1781
= 1780 1782
all 1783
spec 34 311 329
spec 1784 300 1785
spec 1778 303 1786
subst 1762 1764 526 1775 1787
refl 1758
law 1789
subst 1761 1757 526 1788 1790
+ 366 1453
+ 355 1459
= 1792 1793
spec 1784 293 1785
spec 1794 304 1795
subst 1756 1758 1297 1791 1796
refl 1752
law 1798
subst 1755 1751 1297 1797 1799
+ 366 786
+ 293 1459
= 1801 1802
spec 1784 296 1785
spec 1803 556 1804
subst 1750 1752 1298 1800 1805
refl 1746
law 1807
subst 1749 1745 1298 1806 1808
+ 366 784
+ 593 1459
= 1810 1811
spec 1784 524 1785
spec 1812 557 1813
subst 1744 1746 1299 1809 1814
refl 1740
law 1816
subst 1743 1739 1299 1815 1817
+ 366 777
+ 592 1459
= 1819 1820
spec 1784 523 1785
spec 1821 558 1822
subst 1738 1740 1300 1818 1823
refl 1734
law 1825
subst 1737 1733 1300 1824 1826
+ 366 770
+ 591 1459
= 1828 1829
spec 1784 522 1785
spec 1830 559 1831
subst 1732 1734 1301 1827 1832
refl 1728
law 1834
subst 1731 1727 1301 1833 1835
+ 366 763
+ 590 1459
= 1837 1838
spec 1784 521 1785
spec 1839 560 1840
subst 1726 1728 1302 1836 1841
refl 1722
law 1843
subst 1725 1721 1302 1842 1844
+ 366 756
+ 589 1459
= 1846 1847
spec 1784 520 1785
spec 1848 561 1849
subst 1720 1722 1303 1845 1850
refl 1716
law 1852
subst 1719 1715 1303 1851 1853
+ 366 749
+ 588 1459
= 1855 1856
spec 1784 519 1785
spec 1857 562 1858
subst 1714 1716 1304 1854 1859
refl 1710
law 1861
subst 1713 1709 1304 1860 1862
+ 366 742
+ 587 1459
= 1864 1865
spec 1784 518 1785
spec 1866 563 1867
subst 1708 1710 1305 1863 1868
refl 1704
law 1870
subst 1707 1703 1305 1869 1871
+ 366 735
+ 524 1459
= 1873 1874
spec 1784 517 1785
spec 1875 564 1876
subst 1702 1704 1306 1872 1877
refl 1698
law 1879
subst 1701 1697 1306 1878 1880
+ 366 728
+ 586 1459
= 1882 1883
spec 1784 516 1785
spec 1884 565 1885
subst 1696 1698 1307 1881 1886
refl 1692
law 1888
subst 1695 1691 1307 1887 1889
+ 366 721
+ 585 1459
= 1891 1892
spec 1784 515 1785
spec 1893 566 1894
subst 1690 1692 1308 1890 1895
refl 1686
law 1897
subst 1689 1685 1308 1896 1898
+ 366 714
+ 584 1459
= 1900 1901
spec 1784 514 1785
spec 1902 567 1903
subst 1684 1686 1309 1899 1904
refl 1680
law 1906
subst 1683 1679 1309 1905 1907
+ 366 707
+ 520 1459
= 1909 1910
spec 1784 513 1785
spec 1911 568 1912
subst 1678 1680 1310 1908 1913
refl 1674
law 1915
subst 1677 1673 1310 1914 1916
+ 366 700
+ 583 1459
= 1918 1919
spec 1784 512 1785
spec 1920 569 1921
subst 1672 1674 1311 1917 1922
refl 1668
law 1924
subst 1671 1667 1311 1923 1925
+ 366 693
+ 581 1459
= 1927 1928
spec 1784 510 1785
spec 1929 570 1930
subst 1666 1668 1312 1926 1931
refl 1662
law 1933
subst 1665 1661 1312 1932 1934
+ 366 686
+ 580 1459
= 1936 1937
spec 1784 508 1785
spec 1938 571 1939
subst 1660 1662 1313 1935 1940
refl 1656
law 1942
subst 1659 1655 1313 1941 1943
+ 366 679
+ 516 1459
= 1945 1946
spec 1784 506 1785
spec 1947 572 1948
subst 1654 1656 1314 1944 1949
refl 1650
law 1951
subst 1653 1649 1314 1950 1952
spec 1784 1 1785
spec 1461 573 1954
subst 1648 1650 1315 1953 1955
refl 1644
law 1957
subst 1647 1643 1315 1956 1958
+ 366 666
+ 51 1459
= 1960 1961
spec 1784 51 1785
spec 1962 574 1963
subst 1642 1644 1316 1959 1964
refl 1638
law 1966
subst 1641 1637 1316 1965 1967
+ 577 1
+ 311 1459
= 1969 1970
+ 366 5
+ 1972 1
= 1973 1458
all 1974
spec 23 312 329
spec 1975 311 1976
spec 1971 575 1977
subst 1296 1638 1317 1968 1978
subst 1296 1317 986 1636 1979
refl 1292
law 1981
subst 1295 1291 986 1980 1982
+ 578 1
+ 364 1969
= 1984 1985
+ 1120 5
+ 1987 1
= 1988 1121
all 1989
spec 23 309 329
spec 1990 553 1991
spec 1986 575 1992
subst 967 1292 987 1983 1993
subst 967 987 634 1290 1994
refl 963
law 1996
subst 966 962 634 1995 1997
+ 579 1
+ 363 1984
= 1999 2000
+ 791 5
+ 2002 1
= 2003 792
all 2004
spec 23 308 329
spec 2005 554 2006
spec 2001 575 2007
subst 615 963 635 1998 2008
subst 615 635 549 961 2009
+ 555 400
+ 579 497
= 2012 1999
= 497 1
+ 523 557
+ 522 2015
+ 520 2016
+ 517 2017
+ 516 2018
+ 513 2019
+ 510 2020
+ 508 2021
+ 521 524
+ 519 2023
+ 518 2024
+ 515 2025
+ 514 2026
+ 512 2027
+ 506 2028
+ 1 2029
+ 51 2030
+ 2022 2031
+ 592 595
+ 591 2033
+ 589 2034
+ 524 2035
+ 586 2036
+ 520 2037
+ 581 2038
+ 580 2039
+ 590 593
+ 588 2041
+ 587 2042
+ 585 2043
+ 584 2044
+ 583 2045
+ 516 2046
+ 5 2047
+ 51 2048
+ 2040 2049
= 2050 1
+ 506 571
+ 1 2052
+ 51 2053
+ 508 2054
+ 516 609
+ 5 2056
+ 51 2057
+ 580 2058
= 2059 1
+ 508 2053
+ 51 2061
+ 580 2057
+ 51 2063
= 2064 666
= 2063 1
+ 508 2052
+ 1 2067
+ 580 2056
+ 5 2069
= 2070 8
+ 580 679
+ 516 686
= 2072 2073
* 112 364
+ 2075 8
+ 2075 1
+ 5 2077
= 2076 2078
all 2079
spec 34 508 329
spec 2080 506 2081
spec 2074 571 2082
refl 2068
law 2084
subst 2071 2067 573 2083 2085
+ 580 8
+ 5 686
= 2087 2088
spec 2080 1 2081
spec 2089 2052 2090
subst 2066 2068 574 2086 2091
refl 2062
law 2093
subst 2065 2061 574 2092 2094
+ 580 666
+ 51 686
= 2096 2097
spec 2080 51 2081
spec 2098 2053 2099
subst 2060 2062 575 2095 2100
+ 2021 2031
+ 508 2102
+ 2039 2049
+ 580 2104
= 2105 686
= 2104 1
+ 506 570
+ 1 2108
+ 51 2109
+ 510 2110
+ 516 608
+ 5 2112
+ 51 2113
+ 581 2114
= 2115 1
+ 510 2109
+ 51 2117
+ 581 2113
+ 51 2119
= 2120 666
= 2119 1
+ 510 2108
+ 1 2123
+ 581 2112
+ 5 2125
= 2126 8
+ 581 679
+ 516 693
= 2128 2129
* 112 357
+ 2131 8
+ 2131 1
+ 5 2133
= 2132 2134
all 2135
spec 34 510 329
spec 2136 506 2137
spec 2130 570 2138
refl 2124
law 2140
subst 2127 2123 2052 2139 2141
+ 581 8
+ 5 693
= 2143 2144
spec 2136 1 2137
spec 2145 2108 2146
subst 2122 2124 2053 2142 2147
refl 2118
law 2149
subst 2121 2117 2053 2148 2150
+ 581 666
+ 51 693
= 2152 2153
spec 2136 51 2137
spec 2154 2109 2155
subst 2116 2118 2054 2151 2156
+ 2020 2031
+ 510 2158
+ 2038 2049
+ 581 2160
= 2161 693
= 2160 1
+ 512 568
+ 506 2164
+ 1 2165
+ 51 2166
+ 513 2167
+ 583 606
+ 516 2169
+ 5 2170
+ 51 2171
+ 520 2172
= 2173 1
+ 513 2166
+ 51 2175
+ 520 2171
+ 51 2177
= 2178 666
= 2177 1
+ 513 2165
+ 1 2181
+ 520 2170
+ 5 2183
= 2184 8
= 2183 1
+ 513 2164
+ 506 2187
+ 520 2169
+ 516 2189
= 2190 679
+ 520 700
+ 583 707
= 2192 2193
+ 589 8
+ 5 756
= 2195 2196
all 2197
spec 34 513 329
spec 2198 512 2199
spec 2194 568 2200
refl 2188
law 2202
subst 2191 2187 570 2201 2203
+ 520 679
+ 516 707
= 2205 2206
spec 2198 506 2199
spec 2207 2164 2208
subst 2186 2188 2108 2204 2209
refl 2182
law 2211
subst 2185 2181 2108 2210 2212
+ 520 8
+ 5 707
= 2214 2215
spec 2198 1 2199
spec 2216 2165 2217
subst 2180 2182 2109 2213 2218
refl 2176
law 2220
subst 2179 2175 2109 2219 2221
+ 520 666
+ 51 707
= 2223 2224
spec 2198 51 2199
spec 2225 2166 2226
subst 2174 2176 2110 2222 2227
+ 2019 2031
+ 513 2229
+ 2037 2049
+ 520 2231
= 2232 707
= 2231 1
+ 515 565
+ 514 2235
+ 512 2236
+ 506 2237
+ 1 2238
+ 51 2239
+ 516 2240
+ 585 603
+ 584 2242
+ 583 2243
+ 516 2244
+ 5 2245
+ 51 2246
+ 586 2247
= 2248 1
+ 516 2239
+ 51 2250
+ 586 2246
+ 51 2252
= 2253 666
= 2252 1
+ 516 2238
+ 1 2256
+ 586 2245
+ 5 2258
= 2259 8
= 2258 1
+ 516 2237
+ 506 2262
+ 586 2244
+ 516 2264
= 2265 679
= 2264 1
+ 516 2236
+ 512 2268
+ 586 2243
+ 583 2270
= 2271 700
= 2270 1
+ 516 2235
+ 514 2274
+ 586 2242
+ 584 2276
= 2277 714
+ 586 721
+ 585 728
= 2279 2280
* 301 292
* 127 2282
+ 2283 8
+ 2283 1
+ 5 2285
= 2284 2286
all 2287
spec 34 516 329
spec 2288 515 2289
spec 2281 565 2290
refl 2275
law 2292
subst 2278 2274 567 2291 2293
+ 586 714
+ 584 728
= 2295 2296
spec 2288 514 2289
spec 2297 2235 2298
subst 2273 2275 568 2294 2299
refl 2269
law 2301
subst 2272 2268 568 2300 2302
+ 586 700
+ 583 728
= 2304 2305
spec 2288 512 2289
spec 2306 2236 2307
subst 2267 2269 2164 2303 2308
refl 2263
law 2310
subst 2266 2262 2164 2309 2311
+ 586 679
+ 516 728
= 2313 2314
spec 2288 506 2289
spec 2315 2237 2316
subst 2261 2263 2165 2312 2317
refl 2257
law 2319
subst 2260 2256 2165 2318 2320
+ 586 8
+ 5 728
= 2322 2323
spec 2288 1 2289
spec 2324 2238 2325
subst 2255 2257 2166 2321 2326
refl 2251
law 2328
subst 2254 2250 2166 2327 2329
+ 586 666
+ 51 728
= 2331 2332
spec 2288 51 2289
spec 2333 2239 2334
subst 2249 2251 2167 2330 2335
+ 2018 2031
+ 516 2337
+ 2036 2049
+ 586 2339
= 2340 728
= 2339 1
+ 515 564
+ 514 2343
+ 512 2344
+ 506 2345
+ 1 2346
+ 51 2347
+ 517 2348
+ 585 602
+ 584 2350
+ 583 2351
+ 516 2352
+ 5 2353
+ 51 2354
+ 524 2355
= 2356 1
+ 517 2347
+ 51 2358
+ 524 2354
+ 51 2360
= 2361 666
= 2360 1
+ 517 2346
+ 1 2364
+ 524 2353
+ 5 2366
= 2367 8
= 2366 1
+ 517 2345
+ 506 2370
+ 524 2352
+ 516 2372
= 2373 679
= 2372 1
+ 517 2344
+ 512 2376
+ 524 2351
+ 583 2378
= 2379 700
= 2378 1
+ 517 2343
+ 514 2382
+ 524 2350
+ 584 2384
= 2385 714
+ 524 721
+ 585 735
= 2387 2388
+ 593 8
+ 5 784
= 2390 2391
all 2392
spec 34 517 329
spec 2393 515 2394
spec 2389 564 2395
refl 2383
law 2397
subst 2386 2382 2235 2396 2398
+ 524 714
+ 584 735
= 2400 2401
spec 2393 514 2394
spec 2402 2343 2403
subst 2381 2383 2236 2399 2404
refl 2377
law 2406
subst 2380 2376 2236 2405 2407
+ 524 700
+ 583 735
= 2409 2410
spec 2393 512 2394
spec 2411 2344 2412
subst 2375 2377 2237 2408 2413
refl 2371
law 2415
subst 2374 2370 2237 2414 2416
+ 524 679
+ 516 735
= 2418 2419
spec 2393 506 2394
spec 2420 2345 2421
subst 2369 2371 2238 2417 2422
refl 2365
law 2424
subst 2368 2364 2238 2423 2425
+ 524 8
+ 5 735
= 2427 2428
spec 2393 1 2394
spec 2429 2346 2430
subst 2363 2365 2239 2426 2431
refl 2359
law 2433
subst 2362 2358 2239 2432 2434
+ 524 666
+ 51 735
= 2436 2437
spec 2393 51 2394
spec 2438 2347 2439
subst 2357 2359 2240 2435 2440
+ 2017 2031
+ 517 2442
+ 2035 2049
+ 524 2444
= 2445 735
= 2444 1
+ 519 561
+ 518 2448
+ 515 2449
+ 514 2450
+ 512 2451
+ 506 2452
+ 1 2453
+ 51 2454
+ 520 2455
+ 588 599
+ 587 2457
+ 585 2458
+ 584 2459
+ 583 2460
+ 516 2461
+ 5 2462
+ 51 2463
+ 589 2464
= 2465 1
+ 520 2454
+ 51 2467
+ 589 2463
+ 51 2469
= 2470 666
= 2469 1
+ 520 2453
+ 1 2473
+ 589 2462
+ 5 2475
= 2476 8
= 2475 1
+ 520 2452
+ 506 2479
+ 589 2461
+ 516 2481
= 2482 679
= 2481 1
+ 520 2451
+ 512 2485
+ 589 2460
+ 583 2487
= 2488 700
= 2487 1
+ 520 2450
+ 514 2491
+ 589 2459
+ 584 2493
= 2494 714
= 2493 1
+ 520 2449
+ 515 2497
+ 589 2458
+ 585 2499
= 2500 721
= 2499 1
+ 520 2448
+ 518 2503
+ 589 2457
+ 587 2505
= 2506 742
+ 589 749
+ 588 756
= 2508 2509
* 294 2282
+ 2511 8
+ 2511 1
+ 5 2513
= 2512 2514
all 2515
spec 34 520 329
spec 2516 519 2517
spec 2510 561 2518
refl 2504
law 2520
subst 2507 2503 563 2519 2521
+ 589 742
+ 587 756
= 2523 2524
spec 2516 518 2517
spec 2525 2448 2526
subst 2502 2504 564 2522 2527
refl 2498
law 2529
subst 2501 2497 564 2528 2530
+ 589 721
+ 585 756
= 2532 2533
spec 2516 515 2517
spec 2534 2449 2535
subst 2496 2498 2343 2531 2536
refl 2492
law 2538
subst 2495 2491 2343 2537 2539
+ 589 714
+ 584 756
= 2541 2542
spec 2516 514 2517
spec 2543 2450 2544
subst 2490 2492 2344 2540 2545
refl 2486
law 2547
subst 2489 2485 2344 2546 2548
+ 589 700
+ 583 756
= 2550 2551
spec 2516 512 2517
spec 2552 2451 2553
subst 2484 2486 2345 2549 2554
refl 2480
law 2556
subst 2483 2479 2345 2555 2557
+ 589 679
+ 516 756
= 2559 2560
spec 2516 506 2517
spec 2561 2452 2562
subst 2478 2480 2346 2558 2563
refl 2474
law 2565
subst 2477 2473 2346 2564 2566
spec 2516 1 2517
spec 2197 2453 2568
subst 2472 2474 2347 2567 2569
refl 2468
law 2571
subst 2471 2467 2347 2570 2572
+ 589 666
+ 51 756
= 2574 2575
spec 2516 51 2517
spec 2576 2454 2577
subst 2466 2468 2348 2573 2578
+ 2016 2031
+ 520 2580
+ 2034 2049
+ 589 2582
= 2583 756
= 2582 1
+ 521 559
+ 519 2586
+ 518 2587
+ 515 2588
+ 514 2589
+ 512 2590
+ 506 2591
+ 1 2592
+ 51 2593
+ 522 2594
+ 590 597
+ 588 2596
+ 587 2597
+ 585 2598
+ 584 2599
+ 583 2600
+ 516 2601
+ 5 2602
+ 51 2603
+ 591 2604
= 2605 1
+ 522 2593
+ 51 2607
+ 591 2603
+ 51 2609
= 2610 666
= 2609 1
+ 522 2592
+ 1 2613
+ 591 2602
+ 5 2615
= 2616 8
= 2615 1
+ 522 2591
+ 506 2619
+ 591 2601
+ 516 2621
= 2622 679
= 2621 1
+ 522 2590
+ 512 2625
+ 591 2600
+ 583 2627
= 2628 700
= 2627 1
+ 522 2589
+ 514 2631
+ 591 2599
+ 584 2633
= 2634 714
= 2633 1
+ 522 2588
+ 515 2637
+ 591 2598
+ 585 2639
= 2640 721
= 2639 1
+ 522 2587
+ 518 2643
+ 591 2597
+ 587 2645
= 2646 742
= 2645 1
+ 522 2586
+ 519 2649
+ 591 2596
+ 588 2651
= 2652 749
+ 591 763
+ 590 770
= 2654 2655
* 291 364
+ 2657 8
+ 2657 1
+ 5 2659
= 2658 2660
all 2661
spec 34 522 329
spec 2662 521 2663
spec 2656 559 2664
refl 2650
law 2666
subst 2653 2649 561 2665 2667
+ 591 749
+ 588 770
= 2669 2670
spec 2662 519 2663
spec 2671 2586 2672
subst 2648 2650 2448 2668 2673
refl 2644
law 2675
subst 2647 2643 2448 2674 2676
+ 591 742
+ 587 770
= 2678 2679
spec 2662 518 2663
spec 2680 2587 2681
subst 2642 2644 2449 2677 2682
refl 2638
law 2684
subst 2641 2637 2449 2683 2685
+ 591 721
+ 585 770
= 2687 2688
spec 2662 515 2663
spec 2689 2588 2690
subst 2636 2638 2450 2686 2691
refl 2632
law 2693
subst 2635 2631 2450 2692 2694
+ 591 714
+ 584 770
= 2696 2697
spec 2662 514 2663
spec 2698 2589 2699
subst 2630 2632 2451 2695 2700
refl 2626
law 2702
subst 2629 2625 2451 2701 2703
+ 591 700
+ 583 770
= 2705 2706
spec 2662 512 2663
spec 2707 2590 2708
subst 2624 2626 2452 2704 2709
refl 2620
law 2711
subst 2623 2619 2452 2710 2712
+ 591 679
+ 516 770
= 2714 2715
spec 2662 506 2663
spec 2716 2591 2717
subst 2618 2620 2453 2713 2718
refl 2614
law 2720
subst 2617 2613 2453 2719 2721
+ 591 8
+ 5 770
= 2723 2724
spec 2662 1 2663
spec 2725 2592 2726
subst 2612 2614 2454 2722 2727
refl 2608
law 2729
subst 2611 2607 2454 2728 2730
+ 591 666
+ 51 770
= 2732 2733
spec 2662 51 2663
spec 2734 2593 2735
subst 2606 2608 2455 2731 2736
+ 2015 2031
+ 522 2738
+ 2033 2049
+ 591 2740
= 2741 770
= 2740 1
+ 521 558
+ 519 2744
+ 518 2745
+ 515 2746
+ 514 2747
+ 512 2748
+ 506 2749
+ 1 2750
+ 51 2751
+ 523 2752
+ 590 596
+ 588 2754
+ 587 2755
+ 585 2756
+ 584 2757
+ 583 2758
+ 516 2759
+ 5 2760
+ 51 2761
+ 592 2762
= 2763 1
+ 523 2751
+ 51 2765
+ 592 2761
+ 51 2767
= 2768 666
= 2767 1
+ 523 2750
+ 1 2771
+ 592 2760
+ 5 2773
= 2774 8
= 2773 1
+ 523 2749
+ 506 2777
+ 592 2759
+ 516 2779
= 2780 679
= 2779 1
+ 523 2748
+ 512 2783
+ 592 2758
+ 583 2785
= 2786 700
= 2785 1
+ 523 2747
+ 514 2789
+ 592 2757
+ 584 2791
= 2792 714
= 2791 1
+ 523 2746
+ 515 2795
+ 592 2756
+ 585 2797
= 2798 721
= 2797 1
+ 523 2745
+ 518 2801
+ 592 2755
+ 587 2803
= 2804 742
= 2803 1
+ 523 2744
+ 519 2807
+ 592 2754
+ 588 2809
= 2810 749
+ 592 763
+ 590 777
= 2812 2813
* 291 357
+ 2815 8
+ 2815 1
+ 5 2817
= 2816 2818
all 2819
spec 34 523 329
spec 2820 521 2821
spec 2814 558 2822
refl 2808
law 2824
subst 2811 2807 2586 2823 2825
+ 592 749
+ 588 777
= 2827 2828
spec 2820 519 2821
spec 2829 2744 2830
subst 2806 2808 2587 2826 2831
refl 2802
law 2833
subst 2805 2801 2587 2832 2834
+ 592 742
+ 587 777
= 2836 2837
spec 2820 518 2821
spec 2838 2745 2839
subst 2800 2802 2588 2835 2840
refl 2796
law 2842
subst 2799 2795 2588 2841 2843
+ 592 721
+ 585 777
= 2845 2846
spec 2820 515 2821
spec 2847 2746 2848
subst 2794 2796 2589 2844 2849
refl 2790
law 2851
subst 2793 2789 2589 2850 2852
+ 592 714
+ 584 777
= 2854 2855
spec 2820 514 2821
spec 2856 2747 2857
subst 2788 2790 2590 2853 2858
refl 2784
law 2860
subst 2787 2783 2590 2859 2861
+ 592 700
+ 583 777
= 2863 2864
spec 2820 512 2821
spec 2865 2748 2866
subst 2782 2784 2591 2862 2867
refl 2778
law 2869
subst 2781 2777 2591 2868 2870
+ 592 679
+ 516 777
= 2872 2873
spec 2820 506 2821
spec 2874 2749 2875
subst 2776 2778 2592 2871 2876
refl 2772
law 2878
subst 2775 2771 2592 2877 2879
+ 592 8
+ 5 777
= 2881 2882
spec 2820 1 2821
spec 2883 2750 2884
subst 2770 2772 2593 2880 2885
refl 2766
law 2887
subst 2769 2765 2593 2886 2888
+ 592 666
+ 51 777
= 2890 2891
spec 2820 51 2821
spec 2892 2751 2893
subst 2764 2766 2594 2889 2894
+ 557 2031
+ 523 2896
+ 595 2049
+ 592 2898
= 2899 777
= 2898 1
+ 524 556
+ 521 2902
+ 519 2903
+ 518 2904
+ 515 2905
+ 514 2906
+ 512 2907
+ 506 2908
+ 1 2909
+ 51 2910
+ 296 2911
+ 593 594
+ 590 2913
+ 588 2914
+ 587 2915
+ 585 2916
+ 584 2917
+ 583 2918
+ 516 2919
+ 5 2920
+ 51 2921
+ 293 2922
= 2923 1
+ 296 2910
+ 51 2925
+ 293 2921
+ 51 2927
= 2928 666
= 2927 1
+ 296 2909
+ 1 2931
+ 293 2920
+ 5 2933
= 2934 8
= 2933 1
+ 296 2908
+ 506 2937
+ 293 2919
+ 516 2939
= 2940 679
= 2939 1
+ 296 2907
+ 512 2943
+ 293 2918
+ 583 2945
= 2946 700
= 2945 1
+ 296 2906
+ 514 2949
+ 293 2917
+ 584 2951
= 2952 714
= 2951 1
+ 296 2905
+ 515 2955
+ 293 2916
+ 585 2957
= 2958 721
= 2957 1
+ 296 2904
+ 518 2961
+ 293 2915
+ 587 2963
= 2964 742
= 2963 1
+ 296 2903
+ 519 2967
+ 293 2914
+ 588 2969
= 2970 749
= 2969 1
+ 296 2902
+ 521 2973
+ 293 2913
+ 590 2975
= 2976 763
+ 293 784
+ 593 786
= 2978 2979
+ 355 8
+ 5 1453
= 2981 2982
all 2983
spec 34 296 329
spec 2984 524 2985
spec 2980 556 2986
refl 2974
law 2988
subst 2977 2973 558 2987 2989
+ 293 763
+ 590 786
= 2991 2992
spec 2984 521 2985
spec 2993 2902 2994
subst 2972 2974 2744 2990 2995
refl 2968
law 2997
subst 2971 2967 2744 2996 2998
+ 293 749
+ 588 786
= 3000 3001
spec 2984 519 2985
spec 3002 2903 3003
subst 2966 2968 2745 2999 3004
refl 2962
law 3006
subst 2965 2961 2745 3005 3007
+ 293 742
+ 587 786
= 3009 3010
spec 2984 518 2985
spec 3011 2904 3012
subst 2960 2962 2746 3008 3013
refl 2956
law 3015
subst 2959 2955 2746 3014 3016
+ 293 721
+ 585 786
= 3018 3019
spec 2984 515 2985
spec 3020 2905 3021
subst 2954 2956 2747 3017 3022
refl 2950
law 3024
subst 2953 2949 2747 3023 3025
+ 293 714
+ 584 786
= 3027 3028
spec 2984 514 2985
spec 3029 2906 3030
subst 2948 2950 2748 3026 3031
refl 2944
law 3033
subst 2947 2943 2748 3032 3034
+ 293 700
+ 583 786
= 3036 3037
spec 2984 512 2985
spec 3038 2907 3039
subst 2942 2944 2749 3035 3040
refl 2938
law 3042
subst 2941 2937 2749 3041 3043
+ 293 679
+ 516 786
= 3045 3046
spec 2984 506 2985
spec 3047 2908 3048
subst 2936 2938 2750 3044 3049
refl 2932
law 3051
subst 2935 2931 2750 3050 3052
+ 293 8
+ 5 786
= 3054 3055
spec 2984 1 2985
spec 3056 2909 3057
subst 2930 2932 2751 3053 3058
refl 2926
law 3060
subst 2929 2925 2751 3059 3061
+ 293 666
+ 51 786
= 3063 3064
spec 2984 51 2985
spec 3065 2910 3066
subst 2924 2926 2752 3062 3067
+ 556 2031
+ 296 3069
+ 594 2049
+ 293 3071
= 3072 786
= 3071 1
+ 524 304
+ 521 3075
+ 519 3076
+ 518 3077
+ 515 3078
+ 514 3079
+ 512 3080
+ 506 3081
+ 1 3082
+ 51 3083
+ 293 3084
+ 593 359
+ 590 3086
+ 588 3087
+ 587 3088
+ 585 3089
+ 584 3090
+ 583 3091
+ 516 3092
+ 5 3093
+ 51 3094
+ 355 3095
= 3096 1
+ 293 3083
+ 51 3098
+ 355 3094
+ 51 3100
= 3101 666
= 3100 1
+ 293 3082
+ 1 3104
+ 355 3093
+ 5 3106
= 3107 8
= 3106 1
+ 293 3081
+ 506 3110
+ 355 3092
+ 516 3112
= 3113 679
= 3112 1
+ 293 3080
+ 512 3116
+ 355 3091
+ 583 3118
= 3119 700
= 3118 1
+ 293 3079
+ 514 3122
+ 355 3090
+ 584 3124
= 3125 714
= 3124 1
+ 293 3078
+ 515 3128
+ 355 3089
+ 585 3130
= 3131 721
= 3130 1
+ 293 3077
+ 518 3134
+ 355 3088
+ 587 3136
= 3137 742
= 3136 1
+ 293 3076
+ 519 3140
+ 355 3087
+ 588 3142
= 3143 749
= 3142 1
+ 293 3075
+ 521 3146
+ 355 3086
+ 590 3148
= 3149 763
+ 355 784
+ 593 1453
= 3151 3152
+ 423 8
+ 423 1
+ 5 3155
= 3154 3156
all 3157
spec 34 293 329
spec 3158 524 3159
spec 3153 304 3160
refl 3147
law 3162
subst 3150 3146 2902 3161 3163
+ 355 763
+ 590 1453
= 3165 3166
spec 3158 521 3159
spec 3167 3075 3168
subst 3145 3147 2903 3164 3169
refl 3141
law 3171
subst 3144 3140 2903 3170 3172
+ 355 749
+ 588 1453
= 3174 3175
spec 3158 519 3159
spec 3176 3076 3177
subst 3139 3141 2904 3173 3178
refl 3135
law 3180
subst 3138 3134 2904 3179 3181
+ 355 742
+ 587 1453
= 3183 3184
spec 3158 518 3159
spec 3185 3077 3186
subst 3133 3135 2905 3182 3187
refl 3129
law 3189
subst 3132 3128 2905 3188 3190
+ 355 721
+ 585 1453
= 3192 3193
spec 3158 515 3159
spec 3194 3078 3195
subst 3127 3129 2906 3191 3196
refl 3123
law 3198
subst 3126 3122 2906 3197 3199
+ 355 714
+ 584 1453
= 3201 3202
spec 3158 514 3159
spec 3203 3079 3204
subst 3121 3123 2907 3200 3205
refl 3117
law 3207
subst 3120 3116 2907 3206 3208
+ 355 700
+ 583 1453
= 3210 3211
spec 3158 512 3159
spec 3212 3080 3213
subst 3115 3117 2908 3209 3214
refl 3111
law 3216
subst 3114 3110 2908 3215 3217
+ 355 679
+ 516 1453
= 3219 3220
spec 3158 506 3159
spec 3221 3081 3222
subst 3109 3111 2909 3218 3223
refl 3105
law 3225
subst 3108 3104 2909 3224 3226
spec 3158 1 3159
spec 2983 3082 3228
subst 3103 3105 2910 3227 3229
refl 3099
law 3231
subst 3102 3098 2910 3230 3232
+ 355 666
+ 51 1453
= 3234 3235
spec 3158 51 3159
spec 3236 3083 3237
subst 3097 3099 2911 3233 3238
+ 304 2031
+ 293 3240
+ 359 2049
+ 355 3242
= 3243 1453
= 3242 1
+ 524 303
+ 521 3246
+ 519 3247
+ 518 3248
+ 515 3249
+ 514 3250
+ 512 3251
+ 506 3252
+ 1 3253
+ 51 3254
+ 300 3255
+ 593 358
+ 590 3257
+ 588 3258
+ 587 3259
+ 585 3260
+ 584 3261
+ 583 3262
+ 516 3263
+ 5 3264
+ 51 3265
+ 357 3266
= 3267 1
+ 300 3254
+ 51 3269
+ 357 3265
+ 51 3271
= 3272 666
= 3271 1
+ 300 3253
+ 1 3275
+ 357 3264
+ 5 3277
= 3278 8
= 3277 1
+ 300 3252
+ 506 3281
+ 357 3263
+ 516 3283
= 3284 679
= 3283 1
+ 300 3251
+ 512 3287
+ 357 3262
+ 583 3289
= 3290 700
= 3289 1
+ 300 3250
+ 514 3293
+ 357 3261
+ 584 3295
= 3296 714
= 3295 1
+ 300 3249
+ 515 3299
+ 357 3260
+ 585 3301
= 3302 721
= 3301 1
+ 300 3248
+ 518 3305
+ 357 3259
+ 587 3307
= 3308 742
= 3307 1
+ 300 3247
+ 519 3311
+ 357 3258
+ 588 3313
= 3314 749
= 3313 1
+ 300 3246
+ 521 3317
+ 357 3257
+ 590 3319
= 3320 763
+ 357 784
+ 593 1767
= 3322 3323
+ 425 8
+ 425 1
+ 5 3326
= 3325 3327
all 3328
spec 34 300 329
spec 3329 524 3330
spec 3324 303 3331
refl 3318
law 3333
subst 3321 3317 3075 3332 3334
+ 357 763
+ 590 1767
= 3336 3337
spec 3329 521 3330
spec 3338 3246 3339
subst 3316 3318 3076 3335 3340
refl 3312
law 3342
subst 3315 3311 3076 3341 3343
+ 357 749
+ 588 1767
= 3345 3346
spec 3329 519 3330
spec 3347 3247 3348
subst 3310 3312 3077 3344 3349
refl 3306
law 3351
subst 3309 3305 3077 3350 3352
+ 357 742
+ 587 1767
= 3354 3355
spec 3329 518 3330
spec 3356 3248 3357
subst 3304 3306 3078 3353 3358
refl 3300
law 3360
subst 3303 3299 3078 3359 3361
+ 357 721
+ 585 1767
= 3363 3364
spec 3329 515 3330
spec 3365 3249 3366
subst 3298 3300 3079 3362 3367
refl 3294
law 3369
subst 3297 3293 3079 3368 3370
+ 357 714
+ 584 1767
= 3372 3373
spec 3329 514 3330
spec 3374 3250 3375
subst 3292 3294 3080 3371 3376
refl 3288
law 3378
subst 3291 3287 3080 3377 3379
+ 357 700
+ 583 1767
= 3381 3382
spec 3329 512 3330
spec 3383 3251 3384
subst 3286 3288 3081 3380 3385
refl 3282
law 3387
subst 3285 3281 3081 3386 3388
+ 357 679
+ 516 1767
= 3390 3391
spec 3329 506 3330
spec 3392 3252 3393
subst 3280 3282 3082 3389 3394
refl 3276
law 3396
subst 3279 3275 3082 3395 3397
+ 357 8
+ 5 1767
= 3399 3400
spec 3329 1 3330
spec 3401 3253 3402
subst 3274 3276 3083 3398 3403
refl 3270
law 3405
subst 3273 3269 3083 3404 3406
+ 357 666
+ 51 1767
= 3408 3409
spec 3329 51 3330
spec 3410 3254 3411
subst 3268 3270 3084 3407 3412
+ 303 2031
+ 300 3414
+ 358 2049
+ 357 3416
= 3417 1767
= 3416 1
+ 303 2030
+ 51 3420
+ 358 2048
+ 51 3422
= 3423 666
= 3422 1
+ 303 2029
+ 1 3426
+ 358 2047
+ 5 3428
= 3429 8
= 3428 1
+ 303 2028
+ 506 3432
+ 358 2046
+ 516 3434
= 3435 679
= 3434 1
+ 303 2027
+ 512 3438
+ 358 2045
+ 583 3440
= 3441 700
= 3440 1
+ 303 2026
+ 514 3444
+ 358 2044
+ 584 3446
= 3447 714
= 3446 1
+ 303 2025
+ 515 3450
+ 358 2043
+ 585 3452
= 3453 721
= 3452 1
+ 303 2024
+ 518 3456
+ 358 2042
+ 587 3458
= 3459 742
= 3458 1
+ 303 2023
+ 519 3462
+ 358 2041
+ 588 3464
= 3465 749
= 3464 1
+ 303 524
+ 521 3468
+ 358 593
+ 590 3470
= 3471 763
+ 358 1
+ 1 358
= 3473 3474
spec 15 303 329
spec 3475 524 3476
refl 3469
law 3478
subst 3472 3468 3246 3477 3479
+ 358 763
+ 590 3473
= 3481 3482
+ 426 8
+ 426 1
+ 5 3485
= 3484 3486
all 3487
spec 34 303 329
spec 3488 521 3489
spec 3483 524 3490
subst 3467 3469 3247 3480 3491
refl 3463
law 3493
subst 3466 3462 3247 3492 3494
+ 358 749
+ 588 3473
= 3496 3497
spec 3488 519 3489
spec 3498 2023 3499
subst 3461 3463 3248 3495 3500
refl 3457
law 3502
subst 3460 3456 3248 3501 3503
+ 358 742
+ 587 3473
= 3505 3506
spec 3488 518 3489
spec 3507 2024 3508
subst 3455 3457 3249 3504 3509
refl 3451
law 3511
subst 3454 3450 3249 3510 3512
+ 358 721
+ 585 3473
= 3514 3515
spec 3488 515 3489
spec 3516 2025 3517
subst 3449 3451 3250 3513 3518
refl 3445
law 3520
subst 3448 3444 3250 3519 3521
+ 358 714
+ 584 3473
= 3523 3524
spec 3488 514 3489
spec 3525 2026 3526
subst 3443 3445 3251 3522 3527
refl 3439
law 3529
subst 3442 3438 3251 3528 3530
+ 358 700
+ 583 3473
= 3532 3533
spec 3488 512 3489
spec 3534 2027 3535
subst 3437 3439 3252 3531 3536
refl 3433
law 3538
subst 3436 3432 3252 3537 3539
+ 358 679
+ 516 3473
= 3541 3542
spec 3488 506 3489
spec 3543 2028 3544
subst 3431 3433 3253 3540 3545
refl 3427
law 3547
subst 3430 3426 3253 3546 3548
+ 358 8
+ 5 3473
= 3550 3551
spec 3488 1 3489
spec 3552 2029 3553
subst 3425 3427 3254 3549 3554
refl 3421
law 3556
subst 3424 3420 3254 3555 3557
+ 358 666
+ 51 3473
= 3559 3560
spec 3488 51 3489
spec 3561 2030 3562
subst 3419 3421 3255 3558 3563
refl 3415
law 3565
subst 3418 3414 3255 3564 3566
+ 359 1
+ 357 3473
= 3568 3569
+ 425 5
+ 3571 1
= 3572 3325
all 3573
spec 23 300 329
spec 3574 303 3575
spec 3570 2031 3576
subst 3245 3415 3256 3567 3577
subst 3245 3256 3084 3413 3578
refl 3241
law 3580
subst 3244 3240 3084 3579 3581
+ 594 1
+ 355 3568
= 3583 3584
+ 423 5
+ 3586 1
= 3587 3154
all 3588
spec 23 293 329
spec 3589 304 3590
spec 3585 2031 3591
subst 3074 3241 3085 3582 3592
subst 3074 3085 2911 3239 3593
refl 3070
law 3595
subst 3073 3069 2911 3594 3596
+ 595 1
+ 293 3583
= 3598 3599
+ 355 5
+ 3601 1
= 3602 2981
all 3603
spec 23 296 329
spec 3604 556 3605
spec 3600 2031 3606
subst 2901 3070 2912 3597 3607
subst 2901 2912 2752 3068 3608
refl 2897
law 3610
subst 2900 2896 2752 3609 3611
+ 2033 1
+ 592 3598
= 3613 3614
+ 2815 5
+ 3616 1
= 3617 2816
all 3618
spec 23 523 329
spec 3619 557 3620
spec 3615 2031 3621
subst 2743 2897 2753 3612 3622
subst 2743 2753 2594 2895 3623
refl 2739
law 3625
subst 2742 2738 2594 3624 3626
+ 2034 1
+ 591 3613
= 3628 3629
+ 2657 5
+ 3631 1
= 3632 2658
all 3633
spec 23 522 329
spec 3634 2015 3635
spec 3630 2031 3636
subst 2585 2739 2595 3627 3637
subst 2585 2595 2455 2737 3638
refl 2581
law 3640
subst 2584 2580 2455 3639 3641
+ 2035 1
+ 589 3628
= 3643 3644
+ 2511 5
+ 3646 1
= 3647 2512
all 3648
spec 23 520 329
spec 3649 2016 3650
spec 3645 2031 3651
subst 2447 2581 2456 3642 3652
subst 2447 2456 2348 2579 3653
refl 2443
law 3655
subst 2446 2442 2348 3654 3656
+ 2036 1
+ 524 3643
= 3658 3659
+ 593 5
+ 3661 1
= 3662 2390
all 3663
spec 23 517 329
spec 3664 2017 3665
spec 3660 2031 3666
subst 2342 2443 2349 3657 3667
subst 2342 2349 2240 2441 3668
refl 2338
law 3670
subst 2341 2337 2240 3669 3671
+ 2037 1
+ 586 3658
= 3673 3674
+ 2283 5
+ 3676 1
= 3677 2284
all 3678
spec 23 516 329
spec 3679 2018 3680
spec 3675 2031 3681
subst 2234 2338 2241 3672 3682
subst 2234 2241 2167 2336 3683
refl 2230
law 3685
subst 2233 2229 2167 3684 3686
+ 2038 1
+ 520 3673
= 3688 3689
+ 589 5
+ 3691 1
= 3692 2195
all 3693
spec 23 513 329
spec 3694 2019 3695
spec 3690 2031 3696
subst 2163 2230 2168 3687 3697
subst 2163 2168 2110 2228 3698
refl 2159
law 3700
subst 2162 2158 2110 3699 3701
+ 2039 1
+ 581 3688
= 3703 3704
+ 2131 5
+ 3706 1
= 3707 2132
all 3708
spec 23 510 329
spec 3709 2020 3710
spec 3705 2031 3711
subst 2107 2159 2111 3702 3712
subst 2107 2111 2054 2157 3713
refl 2103
law 3715
subst 2106 2102 2054 3714 3716
+ 2040 1
+ 580 3703
= 3718 3719
+ 2075 5
+ 3721 1
= 3722 2076
all 3723
spec 23 508 329
spec 3724 2021 3725
spec 3720 2031 3726
subst 2051 2103 2055 3717 3727
subst 2051 2055 575 2101 3728
+ 2022 399
+ 2040 496
= 3731 3718
= 496 1
+ 2031 0
add0 2031
law 3735
+ 2031 398
+ 2049 495
+ 2049 1
= 3738 3739
= 495 1
+ 522 523
+ 520 3742
+ 517 3743
+ 516 3744
+ 513 3745
+ 510 3746
+ 508 3747
* 3748 0
mul0 3748
law 3750
* 1 0
= 495 3752
= 472 1
+ 520 523
+ 516 3755
+ 510 3756
+ 517 522
+ 513 3758
+ 508 3759
+ 3757 3760
+ 589 592
+ 586 3762
+ 581 3763
+ 524 591
+ 520 3765
+ 580 3766
+ 3764 3767
= 3768 1
+ 508 3746
+ 510 3770
+ 581 686
+ 580 693
= 3772 3773
spec 2136 508 2137
spec 3774 3746 3775
+ 3756 3760
+ 510 3777
+ 3763 3767
+ 581 3779
= 3780 693
= 3779 1
+ 513 3744
+ 508 3783
+ 516 3784
+ 591 592
+ 589 3786
+ 524 3787
+ 520 3788
+ 580 3789
+ 586 3790
= 3791 1
+ 516 3783
+ 508 3793
+ 586 3789
+ 580 3795
= 3796 686
+ 586 707
+ 520 728
= 3798 3799
spec 2288 513 2289
spec 3800 3744 3801
refl 3794
law 3803
subst 3797 3793 3746 3802 3804
+ 586 686
+ 580 728
= 3806 3807
spec 2288 508 2289
spec 3808 3783 3809
subst 3792 3794 3770 3805 3810
+ 3755 3760
+ 516 3812
+ 3762 3767
+ 586 3814
= 3815 728
= 3814 1
+ 517 3742
+ 513 3818
+ 508 3819
+ 520 3820
+ 524 3786
+ 520 3822
+ 580 3823
+ 589 3824
= 3825 1
+ 520 3819
+ 508 3827
+ 589 3823
+ 580 3829
= 3830 686
= 3829 1
+ 520 3818
+ 513 3833
+ 589 3822
+ 520 3835
= 3836 707
+ 589 735
+ 524 756
= 3838 3839
spec 2516 517 2517
spec 3840 3742 3841
refl 3834
law 3843
subst 3837 3833 3744 3842 3844
+ 589 707
+ 520 756
= 3846 3847
spec 2516 513 2517
spec 3848 3818 3849
subst 3832 3834 3783 3845 3850
refl 3828
law 3852
subst 3831 3827 3783 3851 3853
+ 589 686
+ 580 756
= 3855 3856
spec 2516 508 2517
spec 3857 3819 3858
subst 3826 3828 3784 3854 3859
+ 523 3760
+ 520 3861
+ 592 3767
+ 589 3863
= 3864 756
= 3863 1
+ 523 3759
+ 508 3867
+ 592 3766
+ 580 3869
= 3870 686
= 3869 1
+ 523 3758
+ 513 3873
+ 592 3765
+ 520 3875
= 3876 707
= 3875 1
+ 523 522
+ 517 3879
+ 592 591
+ 524 3881
= 3882 735
+ 1 592
= 777 3884
spec 15 523 329
spec 3885 522 3886
refl 3880
law 3888
subst 3883 3879 3742 3887 3889
+ 592 735
+ 524 777
= 3891 3892
spec 2820 517 2821
spec 3893 522 3894
subst 3878 3880 3818 3890 3895
refl 3874
law 3897
subst 3877 3873 3818 3896 3898
+ 592 707
+ 520 777
= 3900 3901
spec 2820 513 2821
spec 3902 3758 3903
subst 3872 3874 3819 3899 3904
refl 3868
law 3906
subst 3871 3867 3819 3905 3907
+ 592 686
+ 580 777
= 3909 3910
spec 2820 508 2821
spec 3911 3759 3912
subst 3866 3868 3820 3908 3913
refl 3862
law 3915
subst 3865 3861 3820 3914 3916
+ 3762 1
+ 589 777
= 3918 3919
spec 3649 523 3650
spec 3920 3760 3921
subst 3817 3862 3821 3917 3922
subst 3817 3821 3784 3860 3923
refl 3813
law 3925
subst 3816 3812 3784 3924 3926
+ 3763 1
+ 586 3918
= 3928 3929
spec 3679 3755 3680
spec 3930 3760 3931
subst 3782 3813 3785 3927 3932
subst 3782 3785 3770 3811 3933
refl 3778
law 3935
subst 3781 3777 3770 3934 3936
+ 3764 1
+ 581 3928
= 3938 3939
spec 3709 3756 3710
spec 3940 3760 3941
subst 3769 3778 3771 3937 3942
subst 3769 3771 3748 3776 3943
+ 3757 348
+ 3764 471
= 3946 3938
= 471 1
* 5 299
* 17 302
* 112 302
* 127 299
+ 3951 3952
+ 3950 3953
+ 3949 3954
* 3955 294
* 17 295
* 112 299
+ 3952 296
+ 3958 3959
+ 3957 3960
* 3961 291
= 3962 1
* 3949 294
* 3954 294
+ 3964 3965
* 3957 291
* 3960 291
+ 3967 3968
= 3969 1
+ 508 3965
+ 580 3968
= 3972 686
= 3968 1
* 3950 294
* 3953 294
+ 3975 3976
* 3958 291
* 3959 291
+ 3978 3979
= 3980 1
+ 513 3976
+ 520 3979
= 3983 707
= 3979 1
* 3951 294
* 3952 294
+ 3986 3987
* 3952 291
* 296 291
+ 3989 3990
= 3991 1
+ 517 3987
+ 524 3990
= 3994 735
= 3990 1
* 127 445
* 295 291
* 294 3998
* 294 1
= 3999 4000
* 295 1
* 1 295
= 4002 4003
spec 66 299 329
spec 4004 294 4005
refl 3997
law 4007
subst 4001 445 507 4006 4008
* 296 1
* 294 4002
= 4010 4011
* 386 1
* 291 59
= 4013 4014
all 4015
spec 86 127 329
spec 4016 299 4017
spec 4012 294 4018
subst 3996 3997 522 4009 4019
refl 3993
law 4021
subst 3995 3987 522 4020 4022
+ 1 3990
= 3991 4024
= 3989 1
* 302 294
* 112 4027
* 299 291
* 127 4029
* 127 1
= 4030 4031
* 299 1
* 1 299
= 4033 4034
spec 66 302 329
spec 4035 294 4036
refl 4028
law 4038
subst 4032 4027 505 4037 4039
* 3952 1
* 127 4033
= 4041 4042
* 391 1
* 294 59
= 4044 4045
all 4046
spec 86 112 329
spec 4047 302 4048
spec 4043 294 4049
subst 4026 4028 517 4040 4050
refl 3988
law 4052
subst 4025 3986 517 4051 4053
subst 3992 3993 3758 4023 4054
* 3959 1
+ 4041 4010
= 4056 4057
+ 296 5
* 4059 1
+ 4010 59
= 4060 4061
all 4062
spec 80 3951 329
spec 4063 3952 4064
spec 4058 294 4065
subst 3985 3988 3758 4055 4066
refl 3982
law 4068
subst 3984 3976 3758 4067 4069
+ 1 3979
= 3980 4071
= 3978 1
* 17 4027
* 112 4029
* 112 1
= 4075 4076
refl 4074
law 4078
subst 4077 4027 505 4037 4079
* 3958 1
* 112 4033
= 4081 4082
* 127 5
* 4084 1
* 127 59
= 4085 4086
all 4087
spec 86 17 329
spec 4088 302 4089
spec 4083 294 4090
subst 4073 4074 513 4080 4091
refl 3977
law 4093
subst 4072 3975 513 4092 4094
subst 3981 3982 3759 4070 4095
* 3960 1
+ 4081 4056
= 4097 4098
* 127 295
+ 4100 5
* 4101 1
* 4100 1
+ 4103 59
= 4102 4104
all 4105
spec 80 3950 329
spec 4106 3953 4107
spec 4099 294 4108
subst 3974 3977 3759 4096 4109
refl 3971
law 4111
subst 3973 3965 3759 4110 4112
+ 1 3968
= 3969 4114
= 3967 1
* 5 445
* 17 3998
= 4118 70
refl 4117
law 4120
subst 4119 445 507 4006 4121
* 3957 1
* 17 4002
= 4123 4124
* 135 1
* 112 59
= 4126 4127
all 4128
spec 86 5 329
spec 4129 299 4130
spec 4125 294 4131
subst 4116 4117 508 4122 4132
refl 3966
law 4134
subst 4115 3964 508 4133 4135
subst 3970 3971 3760 4113 4136
* 3961 1
+ 4123 4097
= 4138 4139
* 112 292
+ 4141 5
* 4142 1
* 4141 1
+ 4144 59
= 4143 4145
all 4146
spec 80 3949 329
spec 4147 3954 4148
spec 4140 294 4149
subst 3963 3966 3760 4137 4150
* 1 291
= 471 4152
= 470 1
+ 3949 3952
+ 3950 3951
+ 4155 4156
+ 3957 296
+ 3958 3952
+ 4158 4159
= 4160 1
+ 3952 4156
+ 3949 4162
+ 296 4159
+ 3957 4164
+ 3957 1
= 4165 4166
= 4164 1
+ 3952 3951
+ 3950 4169
+ 296 3952
+ 3958 4171
+ 3958 1
= 4172 4173
+ 296 1
+ 1 296
= 4175 4176
spec 15 3952 329
spec 4177 3951 4178
refl 4170
law 4180
subst 4174 4169 3953 4179 4181
+ 296 4173
+ 3958 4175
= 4183 4184
all 3056
spec 34 3952 329
spec 4186 3950 4187
spec 4185 3951 4188
subst 4168 4170 3954 4182 4189
refl 4163
law 4191
subst 4167 4162 3954 4190 4192
+ 4158 1
+ 3957 4175
= 4194 4195
+ 4142 1
+ 4141 8
= 4197 4198
all 4199
spec 23 3949 329
spec 4200 3952 4201
spec 4196 4156 4202
subst 4161 4163 3955 4193 4203
+ 4155 331
+ 4158 469
= 4206 4194
= 469 1
+ 17 112
* 4209 302
+ 112 127
* 4211 1
+ 4076 4031
= 4212 4213
* 319 1
+ 4031 59
= 4215 4216
all 4217
spec 80 17 329
spec 4218 112 4219
spec 4214 302 4220
= 469 4034
+ 1 127
= 128 4223
spec 15 112 329
spec 4224 17 4225
refl 331
law 4227
subst 4222 322 4209 4226 4228
subst 4208 4210 4156 4221 4229
refl 4205
law 4231
subst 4207 331 4156 4230 4232
+ 1 469
= 470 4234
= 468 1
+ 5 127
* 4237 299
+ 17 294
* 4239 1
+ 70 4000
= 4240 4241
* 146 1
+ 4076 59
= 4243 4244
all 4245
spec 80 5 329
spec 4246 127 4247
spec 4242 299 4248
= 468 4003
+ 294 1
+ 1 294
= 4251 4252
spec 15 127 329
spec 4253 5 4254
refl 330
law 4256
subst 4250 319 4237 4255 4257
subst 4236 4238 4155 4249 4258
refl 332
law 4260
subst 4235 330 4155 4259 4261
subst 4154 4205 4157 4233 4262
subst 4154 4157 3955 4204 4263
refl 348
law 4265
subst 4153 332 3955 4264 4266
subst 3948 3956 3760 4151 4267
refl 3945
law 4269
subst 3947 348 3760 4268 4270
+ 1 471
= 472 4272
= 467 1
* 5 302
* 17 299
* 127 302
+ 3958 4277
+ 4276 4278
+ 4275 4279
* 4280 291
* 112 295
+ 4100 507
+ 4282 4283
+ 4276 4284
* 4285 298
= 4286 1
* 4275 291
* 4279 291
+ 4288 4289
* 4276 298
* 4284 298
+ 4291 4292
= 4293 1
+ 510 4289
+ 581 4292
= 4296 693
= 4292 1
* 4276 291
* 4278 291
+ 4299 4300
* 4282 298
* 4283 298
+ 4302 4303
= 4304 1
+ 516 4300
+ 586 4303
= 4307 728
= 4303 1
* 4277 291
+ 3978 4310
* 4100 298
* 507 298
+ 4312 4313
= 4314 1
+ 520 4310
+ 589 4313
= 4317 756
= 4313 1
* 302 291
* 127 4320
* 299 298
* 294 4322
= 4323 4000
spec 4035 291 4036
refl 4321
law 4326
subst 4324 4320 509 4325 4327
* 507 1
* 294 4033
= 4329 4330
spec 4016 302 4017
spec 4331 291 4332
subst 4319 4321 523 4328 4333
refl 4316
law 4335
subst 4318 4310 523 4334 4336
+ 1 4313
= 4314 4338
= 4312 1
* 295 298
* 127 4341
= 4342 4031
spec 4004 291 4005
refl 4075
law 4345
subst 4343 4029 511 4344 4346
* 127 4002
= 4103 4348
spec 4047 299 4048
spec 4349 291 4350
subst 4340 4075 520 4347 4351
refl 4311
law 4353
subst 4339 3978 520 4352 4354
subst 4315 4316 3755 4337 4355
* 4283 1
+ 4103 4329
= 4357 4358
+ 308 5
* 4360 1
* 308 1
+ 4362 59
= 4361 4363
all 4364
spec 80 3958 329
spec 4365 4277 4366
spec 4359 291 4367
subst 4309 4311 3755 4356 4368
refl 4306
law 4370
subst 4308 4300 3755 4369 4371
+ 1 4303
= 4304 4373
= 4302 1
* 17 4029
* 112 4341
= 4377 4076
refl 4376
law 4379
subst 4378 4029 511 4344 4380
* 4282 1
* 112 4002
= 4382 4383
spec 4088 299 4089
spec 4384 291 4385
subst 4375 4376 516 4381 4386
refl 4301
law 4388
subst 4374 4299 516 4387 4389
subst 4305 4306 3756 4372 4390
* 4284 1
+ 4382 4357
= 4392 4393
* 127 292
+ 4395 5
* 4396 1
* 4395 1
+ 4398 59
= 4397 4399
all 4400
spec 80 4276 329
spec 4401 4278 4402
spec 4394 291 4403
subst 4298 4301 3756 4391 4404
refl 4295
law 4406
subst 4297 4289 3756 4405 4407
+ 1 4292
= 4293 4409
= 4291 1
* 5 4320
* 17 4322
= 4413 70
refl 4412
law 4415
subst 4414 4320 509 4325 4416
* 4276 1
* 17 4033
= 4418 4419
spec 4129 302 4130
spec 4420 291 4421
subst 4411 4412 510 4417 4422
refl 4290
law 4424
subst 4410 4288 510 4423 4425
subst 4294 4295 3757 4408 4426
* 4285 1
+ 4418 4392
= 4428 4429
+ 4282 5
* 4431 1
+ 4382 59
= 4432 4433
all 4434
spec 80 4275 329
spec 4435 4279 4436
spec 4430 291 4437
subst 4287 4290 3757 4427 4438
* 1 298
= 467 4440
= 466 1
+ 4276 3958
+ 4275 4277
+ 4443 4444
+ 4282 4100
+ 4276 507
+ 4446 4447
= 4448 1
+ 4275 4278
+ 4276 4450
+ 4276 1
+ 4282 4452
+ 4282 1
+ 4276 4454
= 4453 4455
+ 4395 8
+ 4395 1
+ 5 4458
= 4457 4459
all 4460
spec 34 4276 329
spec 4461 4275 4462
spec 4456 4278 4463
+ 3958 4444
+ 4276 4465
+ 4100 4447
+ 4282 4467
= 4468 4454
+ 4100 4452
+ 4100 1
+ 4276 4471
= 4470 4472
+ 308 8
+ 308 1
+ 5 4475
= 4474 4476
all 4477
spec 34 3958 329
spec 4478 4275 4479
spec 4473 4277 4480
refl 4466
law 4482
subst 4469 4465 4450 4481 4483
+ 4446 1
+ 4282 4471
= 4485 4486
+ 4396 1
= 4488 4457
all 4489
spec 23 4276 329
spec 4490 3958 4491
spec 4487 4444 4492
subst 4449 4466 4451 4484 4493
subst 4449 4451 4280 4464 4494
+ 4443 336
+ 4446 465
= 4497 4485
= 465 1
* 4237 302
spec 4242 302 4248
= 465 4034
refl 336
law 4503
subst 4502 319 4237 4255 4504
subst 4499 4500 4444 4501 4505
refl 4496
law 4507
subst 4498 336 4444 4506 4508
+ 1 465
= 466 4510
= 463 1
* 4209 299
spec 4214 299 4220
= 463 4003
refl 335
law 4516
subst 4515 322 4209 4226 4517
subst 4512 4513 4443 4514 4518
refl 337
law 4520
subst 4511 335 4443 4519 4521
subst 4442 4496 4445 4509 4522
subst 4442 4445 4280 4495 4523
refl 347
law 4525
subst 4441 337 4280 4524 4526
subst 4274 4281 3757 4439 4527
refl 349
law 4529
subst 4273 347 3757 4528 4530
subst 3754 3945 3761 4271 4531
subst 3754 3761 3748 3944 4532
refl 398
law 4534
subst 3753 349 3748 4533 4535
subst 3741 3749 0 3751 4536
refl 3737
law 4538
subst 3740 398 0 4537 4539
+ 1 495
= 496 4541
= 494 1
* 2031 51
* 2049 51
= 4545 1
* 51 51
* 2030 51
+ 4547 4548
* 2048 51
+ 4547 4550
= 4551 1
+ 51 4548
+ 51 4550
= 4554 666
= 4550 1
* 2029 51
+ 52 4557
* 5 51
* 2047 51
+ 4559 4560
= 4561 1
+ 1 4557
+ 5 4560
= 4564 8
= 4560 1
* 506 51
* 2028 51
+ 4567 4568
* 516 51
* 2046 51
+ 4570 4571
= 4572 1
+ 506 4568
+ 516 4571
= 4575 679
= 4571 1
* 512 51
* 2027 51
+ 4578 4579
* 583 51
* 2045 51
+ 4581 4582
= 4583 1
+ 512 4579
+ 583 4582
= 4586 700
= 4582 1
* 514 51
* 2026 51
+ 4589 4590
* 584 51
* 2044 51
+ 4592 4593
= 4594 1
+ 514 4590
+ 584 4593
= 4597 714
= 4593 1
* 515 51
* 2025 51
+ 4600 4601
* 585 51
* 2043 51
+ 4603 4604
= 4605 1
+ 515 4601
+ 585 4604
= 4608 721
= 4604 1
* 518 51
* 2024 51
+ 4611 4612
* 587 51
* 2042 51
+ 4614 4615
= 4616 1
+ 518 4612
+ 587 4615
= 4619 742
= 4615 1
* 519 51
* 2023 51
+ 4622 4623
* 588 51
* 2041 51
+ 4625 4626
= 4627 1
+ 519 4623
+ 588 4626
= 4630 749
= 4626 1
* 521 51
* 524 51
+ 4633 4634
* 590 51
* 593 51
+ 4636 4637
= 4638 1
+ 521 4634
+ 590 4637
= 4641 763
spec 53 524 329
refl 4640
law 4644
subst 4642 4634 524 4643 4645
+ 1 4637
= 4638 4647
spec 53 521 329
refl 4635
law 4650
subst 4648 4633 521 4649 4651
subst 4639 4640 2023 4646 4652
* 2041 1
* 590 1
* 593 1
+ 4655 4656
= 4654 4657
* 291 582
+ 4659 5
* 4660 1
* 4659 1
+ 4662 59
= 4661 4663
all 4664
spec 80 521 329
spec 4665 524 4666
spec 4658 51 4667
subst 4632 4635 2023 4653 4668
refl 4629
law 4670
subst 4631 4623 2023 4669 4671
+ 1 4626
= 4627 4673
spec 53 519 329
refl 4624
law 4676
subst 4674 4622 519 4675 4677
subst 4628 4629 2024 4672 4678
* 2042 1
* 588 1
+ 4681 4654
= 4680 4682
* 294 357
+ 4684 5
* 4685 1
* 4684 1
+ 4687 59
= 4686 4688
all 4689
spec 80 519 329
spec 4690 2023 4691
spec 4683 51 4692
subst 4621 4624 2024 4679 4693
refl 4618
law 4695
subst 4620 4612 2024 4694 4696
+ 1 4615
= 4616 4698
spec 53 518 329
refl 4613
law 4701
subst 4699 4611 518 4700 4702
subst 4617 4618 2025 4697 4703
* 2043 1
* 587 1
+ 4706 4680
= 4705 4707
* 294 364
+ 4709 5
* 4710 1
* 4709 1
+ 4712 59
= 4711 4713
all 4714
spec 80 518 329
spec 4715 2024 4716
spec 4708 51 4717
subst 4610 4613 2025 4704 4718
refl 4607
law 4720
subst 4609 4601 2025 4719 4721
+ 1 4604
= 4605 4723
spec 53 515 329
refl 4602
law 4726
subst 4724 4600 515 4725 4727
subst 4606 4607 2026 4722 4728
* 2044 1
* 585 1
+ 4731 4705
= 4730 4732
* 127 357
+ 4734 5
* 4735 1
* 4734 1
+ 4737 59
= 4736 4738
all 4739
spec 80 515 329
spec 4740 2025 4741
spec 4733 51 4742
subst 4599 4602 2026 4729 4743
refl 4596
law 4745
subst 4598 4590 2026 4744 4746
+ 1 4593
= 4594 4748
spec 53 514 329
refl 4591
law 4751
subst 4749 4589 514 4750 4752
subst 4595 4596 2027 4747 4753
* 2045 1
* 584 1
+ 4756 4730
= 4755 4757
* 127 364
+ 4759 5
* 4760 1
* 4759 1
+ 4762 59
= 4761 4763
all 4764
spec 80 514 329
spec 4765 2026 4766
spec 4758 51 4767
subst 4588 4591 2027 4754 4768
refl 4585
law 4770
subst 4587 4579 2027 4769 4771
+ 1 4582
= 4583 4773
spec 53 512 329
refl 4580
law 4776
subst 4774 4578 512 4775 4777
subst 4584 4585 2028 4772 4778
* 2046 1
* 583 1
+ 4781 4755
= 4780 4782
* 112 2282
+ 4784 5
* 4785 1
* 4784 1
+ 4787 59
= 4786 4788
all 4789
spec 80 512 329
spec 4790 2027 4791
spec 4783 51 4792
subst 4577 4580 2028 4779 4793
refl 4574
law 4795
subst 4576 4568 2028 4794 4796
+ 1 4571
= 4572 4798
spec 53 506 329
refl 4569
law 4801
subst 4799 4567 506 4800 4802
subst 4573 4574 2029 4797 4803
* 2047 1
* 516 1
+ 4806 4780
= 4805 4807
+ 586 5
* 4809 1
* 586 1
+ 4811 59
= 4810 4812
all 4813
spec 80 506 329
spec 4814 2028 4815
spec 4808 51 4816
subst 4566 4569 2029 4804 4817
refl 4563
law 4819
subst 4565 4557 2029 4818 4820
+ 1 4560
= 4561 4822
spec 53 1 329
refl 4558
law 4825
subst 4823 52 1 4824 4826
subst 4562 4563 2030 4821 4827
* 2048 1
+ 59 4805
= 4829 4830
spec 80 1 329
spec 79 2029 4832
spec 4831 51 4833
subst 4556 4558 2030 4828 4834
refl 4553
law 4836
subst 4555 4548 2030 4835 4837
+ 1 4550
= 4551 4839
spec 56 51 329
refl 4549
law 4842
subst 4840 4547 51 4841 4843
subst 4552 4553 2031 4838 4844
* 2049 1
+ 55 4829
= 4846 4847
+ 51 5
* 4849 1
+ 55 59
= 4850 4851
all 4852
spec 80 51 329
spec 4853 2030 4854
spec 4848 51 4855
subst 4546 4549 2031 4845 4856
= 494 52
= 478 1
+ 51 2029
+ 4860 1
+ 51 2047
+ 4862 5
= 4863 1
+ 2029 1
+ 51 4865
+ 2047 5
+ 51 4867
= 4868 666
= 4867 1
+ 1 2028
+ 506 4871
+ 516 8
+ 5 679
= 4873 4874
all 2324
spec 34 506 329
spec 4876 1 4877
spec 4875 2028 4878
+ 2028 1
+ 506 4880
+ 2046 5
+ 516 4882
= 4883 679
= 4882 1
+ 1 2027
+ 512 4886
+ 583 8
+ 5 700
= 4888 4889
+ 4784 8
+ 4784 1
+ 5 4892
= 4891 4893
all 4894
spec 34 512 329
spec 4895 1 4896
spec 4890 2027 4897
+ 2027 1
+ 512 4899
+ 2045 5
+ 583 4901
= 4902 700
= 4901 1
+ 1 2026
+ 514 4905
+ 584 8
+ 5 714
= 4907 4908
+ 4759 8
+ 4759 1
+ 5 4911
= 4910 4912
all 4913
spec 34 514 329
spec 4914 1 4915
spec 4909 2026 4916
+ 2026 1
+ 514 4918
+ 2044 5
+ 584 4920
= 4921 714
= 4920 1
+ 1 2025
+ 515 4924
+ 585 8
+ 5 721
= 4926 4927
+ 4734 8
+ 4734 1
+ 5 4930
= 4929 4931
all 4932
spec 34 515 329
spec 4933 1 4934
spec 4928 2025 4935
+ 2025 1
+ 515 4937
+ 2043 5
+ 585 4939
= 4940 721
= 4939 1
+ 1 2024
+ 518 4943
+ 587 8
+ 5 742
= 4945 4946
+ 4709 8
+ 4709 1
+ 5 4949
= 4948 4950
all 4951
spec 34 518 329
spec 4952 1 4953
spec 4947 2024 4954
+ 2024 1
+ 518 4956
+ 2042 5
+ 587 4958
= 4959 742
= 4958 1
+ 1 2023
+ 519 4962
+ 588 8
+ 5 749
= 4964 4965
+ 4684 8
+ 4684 1
+ 5 4968
= 4967 4969
all 4970
spec 34 519 329
spec 4971 1 4972
spec 4966 2023 4973
+ 2023 1
+ 519 4975
+ 2041 5
+ 588 4977
= 4978 749
= 4977 1
+ 1 524
+ 521 4981
+ 590 8
+ 5 763
= 4983 4984
+ 4659 8
+ 4659 1
+ 5 4987
= 4986 4988
all 4989
spec 34 521 329
spec 4990 1 4991
spec 4985 524 4992
+ 521 735
+ 590 3661
= 4995 763
+ 1 593
= 784 4997
spec 15 524 329
spec 4998 1 4999
refl 4994
law 5001
subst 4996 735 4981 5000 5002
+ 2041 1
+ 590 784
= 5004 5005
+ 4660 1
= 5007 4986
all 5008
spec 23 521 329
spec 5009 524 5010
spec 5006 1 5011
subst 4980 4994 4982 5003 5012
subst 4980 4982 4962 4993 5013
refl 4976
law 5015
subst 4979 4975 4962 5014 5016
+ 2042 1
+ 588 5004
= 5018 5019
+ 4685 1
= 5021 4967
all 5022
spec 23 519 329
spec 5023 2023 5024
spec 5020 1 5025
subst 4961 4976 4963 5017 5026
subst 4961 4963 4943 4974 5027
refl 4957
law 5029
subst 4960 4956 4943 5028 5030
+ 2043 1
+ 587 5018
= 5032 5033
+ 4710 1
= 5035 4948
all 5036
spec 23 518 329
spec 5037 2024 5038
spec 5034 1 5039
subst 4942 4957 4944 5031 5040
subst 4942 4944 4924 4955 5041
refl 4938
law 5043
subst 4941 4937 4924 5042 5044
+ 2044 1
+ 585 5032
= 5046 5047
+ 4735 1
= 5049 4929
all 5050
spec 23 515 329
spec 5051 2025 5052
spec 5048 1 5053
subst 4923 4938 4925 5045 5054
subst 4923 4925 4905 4936 5055
refl 4919
law 5057
subst 4922 4918 4905 5056 5058
+ 2045 1
+ 584 5046
= 5060 5061
+ 4760 1
= 5063 4910
all 5064
spec 23 514 329
spec 5065 2026 5066
spec 5062 1 5067
subst 4904 4919 4906 5059 5068
subst 4904 4906 4886 4917 5069
refl 4900
law 5071
subst 4903 4899 4886 5070 5072
+ 2046 1
+ 583 5060
= 5074 5075
+ 4785 1
= 5077 4891
all 5078
spec 23 512 329
spec 5079 2027 5080
spec 5076 1 5081
subst 4885 4900 4887 5073 5082
subst 4885 4887 4871 4898 5083
refl 4881
law 5085
subst 4884 4880 4871 5084 5086
+ 2047 1
+ 516 5074
= 5088 5089
+ 4809 1
= 5091 2322
all 5092
spec 23 506 329
spec 5093 2028 5094
spec 5090 1 5095
subst 4870 4881 4872 5087 5096
subst 4870 4872 2030 4879 5097
refl 4866
law 5099
subst 4869 4865 2030 5098 5100
+ 4862 1
+ 51 5088
= 5102 5103
+ 4849 1
+ 51 8
= 5105 5106
all 5107
spec 23 51 329
spec 5108 2029 5109
spec 5104 1 5110
subst 4864 4866 2031 5101 5111
= 478 13
= 477 1
+ 2029 51
+ 2047 51
= 5116 1
+ 51 2028
+ 506 5118
+ 516 666
+ 51 679
= 5120 5121
spec 4876 51 4877
spec 5122 2028 5123
+ 2028 51
+ 506 5125
+ 2046 51
+ 516 5127
= 5128 679
= 5127 1
+ 51 2027
+ 512 5131
+ 583 666
+ 51 700
= 5133 5134
spec 4895 51 4896
spec 5135 2027 5136
+ 2027 51
+ 512 5138
+ 2045 51
+ 583 5140
= 5141 700
= 5140 1
+ 51 2026
+ 514 5144
+ 584 666
+ 51 714
= 5146 5147
spec 4914 51 4915
spec 5148 2026 5149
+ 2026 51
+ 514 5151
+ 2044 51
+ 584 5153
= 5154 714
= 5153 1
+ 51 2025
+ 515 5157
+ 585 666
+ 51 721
= 5159 5160
spec 4933 51 4934
spec 5161 2025 5162
+ 2025 51
+ 515 5164
+ 2043 51
+ 585 5166
= 5167 721
= 5166 1
+ 51 2024
+ 518 5170
+ 587 666
+ 51 742
= 5172 5173
spec 4952 51 4953
spec 5174 2024 5175
+ 2024 51
+ 518 5177
+ 2042 51
+ 587 5179
= 5180 742
= 5179 1
+ 51 2023
+ 519 5183
+ 588 666
+ 51 749
= 5185 5186
spec 4971 51 4972
spec 5187 2023 5188
+ 2023 51
+ 519 5190
+ 2041 51
+ 588 5192
= 5193 749
= 5192 1
+ 51 524
+ 521 5196
+ 590 666
+ 51 763
= 5198 5199
spec 4990 51 4991
spec 5200 524 5201
+ 524 51
+ 521 5203
+ 593 51
+ 590 5205
= 5206 763
spec 4998 51 4999
refl 5204
law 5209
subst 5207 5203 5196 5208 5210
spec 5006 51 5011
subst 5195 5204 5197 5211 5212
subst 5195 5197 5183 5202 5213
refl 5191
law 5215
subst 5194 5190 5183 5214 5216
spec 5020 51 5025
subst 5182 5191 5184 5217 5218
subst 5182 5184 5170 5189 5219
refl 5178
law 5221
subst 5181 5177 5170 5220 5222
spec 5034 51 5039
subst 5169 5178 5171 5223 5224
subst 5169 5171 5157 5176 5225
refl 5165
law 5227
subst 5168 5164 5157 5226 5228
spec 5048 51 5053
subst 5156 5165 5158 5229 5230
subst 5156 5158 5144 5163 5231
refl 5152
law 5233
subst 5155 5151 5144 5232 5234
spec 5062 51 5067
subst 5143 5152 5145 5235 5236
subst 5143 5145 5131 5150 5237
refl 5139
law 5239
subst 5142 5138 5131 5238 5240
spec 5076 51 5081
subst 5130 5139 5132 5241 5242
subst 5130 5132 5118 5137 5243
refl 5126
law 5245
subst 5129 5125 5118 5244 5246
spec 5090 51 5095
subst 5117 5126 5119 5247 5248
subst 5117 5119 4860 5124 5249
s 2029
= 1 5116
+ 2029 0
s 5253
+ 2047 0
s 5255
= 5256 181
add0 2029
law 5258
refl 5254
law 5260
subst 5257 5253 2029 5259 5261
addS 2029 0
law 5263
subst 5117 5254 5251 5262 5264
refl 5115
law 5266
subst 5252 5115 5251 5265 5267
= 477 181
= 476 1
+ 519 524
+ 515 5271
+ 512 5272
+ 518 521
+ 514 5274
+ 506 5275
+ 5273 5276
+ 588 593
+ 585 5278
+ 583 5279
+ 587 590
+ 584 5281
+ 516 5282
+ 5280 5283
= 5284 1
+ 506 2027
+ 512 5286
+ 583 679
+ 516 700
= 5288 5289
spec 4895 506 4896
spec 5290 2027 5291
+ 5272 5276
+ 512 5293
+ 5279 5283
+ 583 5295
= 5296 700
= 5295 1
+ 514 2025
+ 506 5299
+ 515 5300
+ 584 2043
+ 516 5302
+ 585 5303
= 5304 1
+ 515 5299
+ 506 5306
+ 585 5302
+ 516 5308
= 5309 679
+ 585 714
+ 584 721
= 5311 5312
spec 4933 514 4934
spec 5313 2025 5314
refl 5307
law 5316
subst 5310 5306 2027 5315 5317
+ 585 679
+ 516 721
= 5319 5320
spec 4933 506 4934
spec 5321 5299 5322
subst 5305 5307 5286 5318 5323
+ 5271 5276
+ 515 5325
+ 5278 5283
+ 585 5327
= 5328 721
= 5327 1
+ 518 2023
+ 514 5331
+ 506 5332
+ 519 5333
+ 587 2041
+ 584 5335
+ 516 5336
+ 588 5337
= 5338 1
+ 519 5332
+ 506 5340
+ 588 5336
+ 516 5342
= 5343 679
= 5342 1
+ 519 5331
+ 514 5346
+ 588 5335
+ 584 5348
= 5349 714
+ 588 742
+ 587 749
= 5351 5352
spec 4971 518 4972
spec 5353 2023 5354
refl 5347
law 5356
subst 5350 5346 2025 5355 5357
+ 588 714
+ 584 749
= 5359 5360
spec 4971 514 4972
spec 5361 5331 5362
subst 5345 5347 5299 5358 5363
refl 5341
law 5365
subst 5344 5340 5299 5364 5366
+ 588 679
+ 516 749
= 5368 5369
spec 4971 506 4972
spec 5370 5332 5371
subst 5339 5341 5300 5367 5372
+ 524 5276
+ 519 5374
+ 593 5283
+ 588 5376
= 5377 749
= 5376 1
+ 524 5275
+ 506 5380
+ 593 5282
+ 516 5382
= 5383 679
= 5382 1
+ 524 5274
+ 514 5386
+ 593 5281
+ 584 5388
= 5389 714
= 5388 1
+ 524 521
+ 518 5392
+ 593 590
+ 587 5394
= 5395 742
spec 4998 521 4999
refl 5393
law 5398
subst 5396 5392 2023 5397 5399
+ 593 742
+ 587 784
= 5401 5402
* 291 2282
+ 5404 8
+ 5404 1
+ 5 5406
= 5405 5407
all 5408
spec 34 524 329
spec 5409 518 5410
spec 5403 521 5411
subst 5391 5393 5331 5400 5412
refl 5387
law 5414
subst 5390 5386 5331 5413 5415
+ 593 714
+ 584 784
= 5417 5418
spec 5409 514 5410
spec 5419 5274 5420
subst 5385 5387 5332 5416 5421
refl 5381
law 5423
subst 5384 5380 5332 5422 5424
+ 593 679
+ 516 784
= 5426 5427
spec 5409 506 5410
spec 5428 5275 5429
subst 5379 5381 5333 5425 5430
refl 5375
law 5432
subst 5378 5374 5333 5431 5433
+ 5278 1
+ 588 784
= 5435 5436
spec 5023 524 5024
spec 5437 5276 5438
subst 5330 5375 5334 5434 5439
subst 5330 5334 5300 5373 5440
refl 5326
law 5442
subst 5329 5325 5300 5441 5443
+ 5279 1
+ 585 5435
= 5445 5446
spec 5051 5271 5052
spec 5447 5276 5448
subst 5298 5326 5301 5444 5449
subst 5298 5301 5286 5324 5450
refl 5294
law 5452
subst 5297 5293 5286 5451 5453
+ 5280 1
+ 583 5445
= 5455 5456
spec 5079 5272 5080
spec 5457 5276 5458
subst 5285 5294 5287 5454 5459
subst 5285 5287 2029 5292 5460
+ 5273 343
+ 5280 475
= 5463 5455
= 475 1
* 4280 294
* 4285 291
= 5467 1
* 4275 294
* 4279 294
+ 5469 5470
* 4284 291
+ 4299 5472
= 5473 1
+ 506 5470
+ 516 5472
= 5476 679
= 5472 1
* 4276 294
* 4278 294
+ 5479 5480
* 4282 291
* 4283 291
+ 5482 5483
= 5484 1
+ 514 5480
+ 584 5483
= 5487 714
= 5483 1
* 3958 294
* 4277 294
+ 5490 5491
* 4100 291
* 507 291
+ 5493 5494
= 5495 1
+ 518 5491
+ 587 5494
= 5498 742
= 5494 1
* 127 4027
* 294 4029
= 5502 4000
refl 5501
law 5504
subst 5503 4027 505 4037 5505
spec 4331 294 4332
subst 5500 5501 521 5506 5507
refl 5497
law 5509
subst 5499 5491 521 5508 5510
+ 1 5494
= 5495 5512
= 5493 1
* 112 445
* 127 3998
= 5516 4031
refl 5515
law 5518
subst 5517 445 507 4006 5519
spec 4349 294 4350
subst 5514 5515 518 5520 5521
refl 5492
law 5523
subst 5513 5490 518 5522 5524
subst 5496 5497 5274 5511 5525
spec 4359 294 4367
subst 5489 5492 5274 5526 5527
refl 5486
law 5529
subst 5488 5480 5274 5528 5530
+ 1 5483
= 5484 5532
= 5482 1
* 17 445
* 112 3998
= 5536 4076
refl 5535
law 5538
subst 5537 445 507 4006 5539
spec 4384 294 4385
subst 5534 5535 514 5540 5541
refl 5481
law 5543
subst 5533 5479 514 5542 5544
subst 5485 5486 5275 5531 5545
spec 4394 294 4403
subst 5478 5481 5275 5546 5547
refl 5475
law 5549
subst 5477 5470 5275 5548 5550
+ 1 5472
= 5473 5552
= 4299 1
* 5 4027
= 4376 70
refl 5555
law 5557
subst 5556 4027 505 4037 5558
spec 4420 294 4421
subst 5554 5555 506 5559 5560
refl 5471
law 5562
subst 5553 5469 506 5561 5563
subst 5474 5475 5276 5551 5564
spec 4430 294 4437
subst 5468 5471 5276 5565 5566
= 475 4152
refl 343
law 5569
subst 5568 337 4280 4524 5570
subst 5465 5466 5276 5567 5571
refl 5462
law 5573
subst 5464 343 5276 5572 5574
+ 1 475
= 476 5576
= 474 1
* 3955 291
* 3961 298
= 5580 1
* 3949 291
* 3954 291
+ 5582 5583
* 3957 298
* 3960 298
+ 5585 5586
= 5587 1
+ 512 5583
+ 583 5586
= 5590 700
= 5586 1
* 3950 291
* 3953 291
+ 5593 5594
* 3958 298
* 3959 298
+ 5596 5597
= 5598 1
+ 515 5594
+ 585 5597
= 5601 721
= 5597 1
* 3951 291
+ 5604 3989
* 3952 298
* 296 298
+ 5606 5607
= 5608 1
+ 519 3989
+ 588 5607
= 5611 749
= 5607 1
* 294 4341
= 5614 4000
refl 4030
law 5616
subst 5615 4029 511 4344 5617
spec 4012 291 4018
subst 5613 4030 524 5618 5619
refl 5610
law 5621
subst 5612 3989 524 5620 5622
+ 1 5607
= 5608 5624
= 5606 1
* 112 4320
* 127 4322
= 5628 4031
refl 5627
law 5630
subst 5629 4320 509 4325 5631
spec 4043 291 4049
subst 5626 5627 519 5632 5633
refl 5605
law 5635
subst 5625 5604 519 5634 5636
subst 5609 5610 5271 5623 5637
spec 4058 291 4065
subst 5603 5605 5271 5638 5639
refl 5600
law 5641
subst 5602 5594 5271 5640 5642
+ 1 5597
= 5598 5644
= 5596 1
* 17 4320
* 112 4322
= 5648 4076
refl 5647
law 5650
subst 5649 4320 509 4325 5651
spec 4083 291 4090
subst 5646 5647 515 5652 5653
refl 5595
law 5655
subst 5645 5593 515 5654 5656
subst 5599 5600 5272 5643 5657
spec 4099 291 4108
subst 5592 5595 5272 5658 5659
refl 5589
law 5661
subst 5591 5583 5272 5660 5662
+ 1 5586
= 5587 5664
= 5585 1
* 5 4029
* 17 4341
= 5668 70
refl 5667
law 5670
subst 5669 4029 511 4344 5671
spec 4125 291 4131
subst 5666 5667 512 5672 5673
refl 5584
law 5675
subst 5665 5582 512 5674 5676
subst 5588 5589 5273 5663 5677
spec 4140 291 4149
subst 5581 5584 5273 5678 5679
= 474 4440
refl 342
law 5682
subst 5681 332 3955 4264 5683
subst 5578 5579 5273 5680 5684
refl 344
law 5686
subst 5577 342 5273 5685 5687
subst 5270 5462 5277 5575 5688
subst 5270 5277 2029 5461 5689
refl 345
law 5691
subst 5269 344 2029 5690 5692
subst 5114 5251 5115 5268 5693
subst 5114 5115 4860 5250 5694
refl 346
law 5696
subst 5113 345 4860 5695 5697
subst 4859 4861 2031 5112 5698
refl 397
law 5700
subst 4858 346 2031 5699 5701
subst 4543 4544 2031 4857 5702
refl 399
law 5704
subst 4542 397 2031 5703 5705
subst 3733 3737 3734 4540 5706
subst 3733 3734 2031 3736 5707
refl 3730
law 5709
subst 3732 399 2031 5708 5710
+ 1 496
= 497 5712
= 493 1
+ 296 293
+ 523 5715
+ 522 5716
+ 520 5717
+ 517 5718
+ 516 304
+ 513 5720
+ 510 5721
+ 508 5722
+ 5719 5723
+ 293 355
+ 592 5725
+ 591 5726
+ 589 5727
+ 524 5728
+ 586 359
+ 520 5730
+ 581 5731
+ 580 5732
+ 5729 5733
= 5734 1
+ 516 2017
+ 513 5736
+ 510 5737
+ 508 5738
+ 517 5739
+ 586 2035
+ 520 5741
+ 581 5742
+ 580 5743
+ 524 5744
= 5745 1
+ 517 5738
+ 508 5747
+ 524 5743
+ 580 5749
= 5750 686
= 5749 1
+ 517 5737
+ 510 5753
+ 524 5742
+ 581 5755
= 5756 693
= 5755 1
+ 517 5736
+ 513 5759
+ 524 5741
+ 520 5761
= 5762 707
+ 524 728
+ 586 735
= 5764 5765
spec 2393 516 2394
spec 5766 2017 5767
refl 5760
law 5769
subst 5763 5759 2019 5768 5770
+ 524 707
+ 520 735
= 5772 5773
spec 2393 513 2394
spec 5774 5736 5775
subst 5758 5760 2020 5771 5776
refl 5754
law 5778
subst 5757 5753 2020 5777 5779
+ 524 693
+ 581 735
= 5781 5782
spec 2393 510 2394
spec 5783 5737 5784
subst 5752 5754 2021 5780 5785
refl 5748
law 5787
subst 5751 5747 2021 5786 5788
+ 524 686
+ 580 735
= 5790 5791
spec 2393 508 2394
spec 5792 5738 5793
subst 5746 5748 2022 5789 5794
+ 5718 5723
+ 517 5796
+ 5728 5733
+ 524 5798
= 5799 735
= 5798 1
+ 516 2016
+ 513 5802
+ 510 5803
+ 508 5804
+ 520 5805
+ 586 2034
+ 520 5807
+ 581 5808
+ 580 5809
+ 589 5810
= 5811 1
+ 520 5804
+ 508 5813
+ 589 5809
+ 580 5815
= 5816 686
= 5815 1
+ 520 5803
+ 510 5819
+ 589 5808
+ 581 5821
= 5822 693
= 5821 1
+ 520 5802
+ 513 5825
+ 589 5807
+ 520 5827
= 5828 707
+ 589 728
+ 586 756
= 5830 5831
spec 2516 516 2517
spec 5832 2016 5833
refl 5826
law 5835
subst 5829 5825 5736 5834 5836
spec 3848 5802 3849
subst 5824 5826 5737 5837 5838
refl 5820
law 5840
subst 5823 5819 5737 5839 5841
+ 589 693
+ 581 756
= 5843 5844
spec 2516 510 2517
spec 5845 5803 5846
subst 5818 5820 5738 5842 5847
refl 5814
law 5849
subst 5817 5813 5738 5848 5850
spec 3857 5804 3858
subst 5812 5814 5739 5851 5852
+ 5717 5723
+ 520 5854
+ 5727 5733
+ 589 5856
= 5857 756
= 5856 1
+ 516 2015
+ 513 5860
+ 510 5861
+ 508 5862
+ 522 5863
+ 586 2033
+ 520 5865
+ 581 5866
+ 580 5867
+ 591 5868
= 5869 1
+ 522 5862
+ 508 5871
+ 591 5867
+ 580 5873
= 5874 686
= 5873 1
+ 522 5861
+ 510 5877
+ 591 5866
+ 581 5879
= 5880 693
= 5879 1
+ 522 5860
+ 513 5883
+ 591 5865
+ 520 5885
= 5886 707
+ 591 728
+ 586 770
= 5888 5889
spec 2662 516 2663
spec 5890 2015 5891
refl 5884
law 5893
subst 5887 5883 5802 5892 5894
+ 591 707
+ 520 770
= 5896 5897
spec 2662 513 2663
spec 5898 5860 5899
subst 5882 5884 5803 5895 5900
refl 5878
law 5902
subst 5881 5877 5803 5901 5903
+ 591 693
+ 581 770
= 5905 5906
spec 2662 510 2663
spec 5907 5861 5908
subst 5876 5878 5804 5904 5909
refl 5872
law 5911
subst 5875 5871 5804 5910 5912
+ 591 686
+ 580 770
= 5914 5915
spec 2662 508 2663
spec 5916 5862 5917
subst 5870 5872 5805 5913 5918
+ 5716 5723
+ 522 5920
+ 5726 5733
+ 591 5922
= 5923 770
= 5922 1
+ 516 557
+ 513 5926
+ 510 5927
+ 508 5928
+ 523 5929
+ 586 595
+ 520 5931
+ 581 5932
+ 580 5933
+ 592 5934
= 5935 1
+ 523 5928
+ 508 5937
+ 592 5933
+ 580 5939
= 5940 686
= 5939 1
+ 523 5927
+ 510 5943
+ 592 5932
+ 581 5945
= 5946 693
= 5945 1
+ 523 5926
+ 513 5949
+ 592 5931
+ 520 5951
= 5952 707
+ 592 728
+ 586 777
= 5954 5955
spec 2820 516 2821
spec 5956 557 5957
refl 5950
law 5959
subst 5953 5949 5860 5958 5960
spec 3902 5926 3903
subst 5948 5950 5861 5961 5962
refl 5944
law 5964
subst 5947 5943 5861 5963 5965
+ 592 693
+ 581 777
= 5967 5968
spec 2820 510 2821
spec 5969 5927 5970
subst 5942 5944 5862 5966 5971
refl 5938
law 5973
subst 5941 5937 5862 5972 5974
spec 3911 5928 3912
subst 5936 5938 5863 5975 5976
+ 5715 5723
+ 523 5978
+ 5725 5733
+ 592 5980
= 5981 777
= 5980 1
+ 516 556
+ 513 5984
+ 510 5985
+ 508 5986
+ 296 5987
+ 586 594
+ 520 5989
+ 581 5990
+ 580 5991
+ 293 5992
= 5993 1
+ 296 5986
+ 508 5995
+ 293 5991
+ 580 5997
= 5998 686
= 5997 1
+ 296 5985
+ 510 6001
+ 293 5990
+ 581 6003
= 6004 693
= 6003 1
+ 296 5984
+ 513 6007
+ 293 5989
+ 520 6009
= 6010 707
+ 293 728
+ 586 786
= 6012 6013
spec 2984 516 2985
spec 6014 556 6015
refl 6008
law 6017
subst 6011 6007 5926 6016 6018
+ 293 707
+ 520 786
= 6020 6021
spec 2984 513 2985
spec 6022 5984 6023
subst 6006 6008 5927 6019 6024
refl 6002
law 6026
subst 6005 6001 5927 6025 6027
+ 293 693
+ 581 786
= 6029 6030
spec 2984 510 2985
spec 6031 5985 6032
subst 6000 6002 5928 6028 6033
refl 5996
law 6035
subst 5999 5995 5928 6034 6036
+ 293 686
+ 580 786
= 6038 6039
spec 2984 508 2985
spec 6040 5986 6041
subst 5994 5996 5929 6037 6042
+ 293 5723
+ 296 6044
+ 355 5733
+ 293 6046
= 6047 786
= 6046 1
+ 293 5722
+ 508 6050
+ 355 5732
+ 580 6052
= 6053 686
= 6052 1
+ 293 5721
+ 510 6056
+ 355 5731
+ 581 6058
= 6059 693
= 6058 1
+ 293 5720
+ 513 6062
+ 355 5730
+ 520 6064
= 6065 707
+ 355 728
+ 586 1453
= 6067 6068
spec 3158 516 3159
spec 6069 304 6070
refl 6063
law 6072
subst 6066 6062 5984 6071 6073
+ 355 707
+ 520 1453
= 6075 6076
spec 3158 513 3159
spec 6077 5720 6078
subst 6061 6063 5985 6074 6079
refl 6057
law 6081
subst 6060 6056 5985 6080 6082
+ 355 693
+ 581 1453
= 6084 6085
spec 3158 510 3159
spec 6086 5721 6087
subst 6055 6057 5986 6083 6088
refl 6051
law 6090
subst 6054 6050 5986 6089 6091
+ 355 686
+ 580 1453
= 6093 6094
spec 3158 508 3159
spec 6095 5722 6096
subst 6049 6051 5987 6092 6097
refl 6045
law 6099
subst 6048 6044 5987 6098 6100
+ 5725 1
+ 293 1453
= 6102 6103
spec 3604 293 3605
spec 6104 5723 6105
subst 5983 6045 5988 6101 6106
subst 5983 5988 5929 6043 6107
refl 5979
law 6109
subst 5982 5978 5929 6108 6110
+ 5726 1
+ 592 6102
= 6112 6113
spec 3619 5715 3620
spec 6114 5723 6115
subst 5925 5979 5930 6111 6116
subst 5925 5930 5863 5977 6117
refl 5921
law 6119
subst 5924 5920 5863 6118 6120
+ 5727 1
+ 591 6112
= 6122 6123
spec 3634 5716 3635
spec 6124 5723 6125
subst 5859 5921 5864 6121 6126
subst 5859 5864 5805 5919 6127
refl 5855
law 6129
subst 5858 5854 5805 6128 6130
+ 5728 1
+ 589 6122
= 6132 6133
spec 3649 5717 3650
spec 6134 5723 6135
subst 5801 5855 5806 6131 6136
subst 5801 5806 5739 5853 6137
refl 5797
law 6139
subst 5800 5796 5739 6138 6140
+ 5729 1
+ 524 6132
= 6142 6143
spec 3664 5718 3665
spec 6144 5723 6145
subst 5735 5797 5740 6141 6146
subst 5735 5740 2022 5795 6147
+ 5719 395
+ 5729 492
= 6150 6142
= 492 1
+ 513 303
+ 510 6153
+ 516 300
+ 508 6155
+ 6154 6156
+ 520 358
+ 581 6158
+ 586 357
+ 580 6160
+ 6159 6161
= 6162 1
+ 508 5721
+ 510 6164
spec 3774 5721 3775
+ 6153 6156
+ 510 6167
+ 6158 6161
+ 581 6169
= 6170 693
= 6169 1
+ 508 5720
+ 513 6173
+ 520 686
+ 580 707
= 6175 6176
spec 2198 508 2199
spec 6177 5720 6178
+ 303 6156
+ 513 6180
+ 358 6161
+ 520 6182
= 6183 707
= 6182 1
+ 303 6155
+ 508 6186
+ 358 6160
+ 580 6188
= 6189 686
= 6188 1
+ 303 300
+ 516 6192
+ 358 357
+ 586 6194
= 6195 728
spec 3475 300 3476
refl 6193
law 6198
subst 6196 6192 304 6197 6199
+ 358 728
+ 586 3473
= 6201 6202
spec 3488 516 3489
spec 6203 300 6204
subst 6191 6193 5720 6200 6205
refl 6187
law 6207
subst 6190 6186 5720 6206 6208
+ 358 686
+ 580 3473
= 6210 6211
spec 3488 508 3489
spec 6212 6155 6213
subst 6185 6187 6173 6209 6214
refl 6181
law 6216
subst 6184 6180 6173 6215 6217
+ 6158 1
+ 520 3473
= 6219 6220
spec 3694 303 3695
spec 6221 6156 6222
subst 6172 6181 6174 6218 6223
subst 6172 6174 6164 6179 6224
refl 6168
law 6226
subst 6171 6167 6164 6225 6227
+ 6159 1
+ 581 6219
= 6229 6230
spec 3709 6153 3710
spec 6231 6156 6232
subst 6163 6168 6165 6228 6233
subst 6163 6165 5723 6166 6234
+ 6154 394
+ 6159 491
= 6237 6229
= 491 1
* 5 294
* 17 291
+ 6241 298
+ 6240 6242
* 6243 299
* 112 298
+ 6245 301
+ 6241 6246
* 6247 295
= 6248 1
* 6240 299
* 6242 299
+ 6250 6251
* 6241 295
* 6246 295
+ 6253 6254
= 6255 1
+ 508 6251
+ 580 6254
= 6258 686
= 6254 1
* 6241 299
+ 6261 300
* 6245 295
+ 6263 357
+ 1 357
= 6264 6265
* 6245 1
* 298 1
* 112 6268
= 6267 6269
spec 4088 291 4089
spec 6270 299 6271
refl 6262
law 6273
subst 6266 6261 516 6272 6274
* 6246 1
* 301 1
+ 6267 6277
= 6276 6278
* 127 301
+ 6280 5
* 6281 1
* 6280 1
+ 6283 59
= 6282 6284
all 6285
spec 80 6241 329
spec 6286 298 6287
spec 6279 299 6288
subst 6260 6262 6155 6275 6289
refl 6257
law 6291
subst 6259 6251 6155 6290 6292
+ 1 6254
= 6255 6294
* 6241 1
* 291 1
* 17 6297
= 6296 6298
spec 4129 294 4130
spec 6299 299 6300
refl 6252
law 6302
subst 6295 6250 508 6301 6303
subst 6256 6257 6156 6293 6304
* 6247 1
+ 6296 6276
= 6306 6307
+ 6245 5
* 6309 1
+ 6267 59
= 6310 6311
all 6312
spec 80 6240 329
spec 6313 6242 6314
spec 6308 299 6315
subst 6249 6252 6156 6305 6316
= 491 4003
= 453 1
+ 6240 6241
+ 298 6320
+ 6241 6245
+ 301 6322
= 6323 1
+ 298 6241
+ 6240 6325
+ 301 6245
+ 6241 6327
+ 6241 1
= 6328 6329
+ 301 1
+ 1 301
= 6331 6332
spec 15 298 329
spec 6333 6241 6334
refl 6326
law 6336
subst 6330 6325 6242 6335 6337
+ 301 6329
+ 6241 6331
= 6339 6340
+ 302 8
+ 302 1
+ 5 6343
= 6342 6344
all 6345
spec 34 298 329
spec 6346 6240 6347
spec 6341 6241 6348
subst 6324 6326 6243 6338 6349
= 453 6331
= 452 1
+ 6241 6240
+ 6245 1
+ 1 6245
= 6354 6355
spec 15 6241 329
spec 6356 6240 6357
+ 6241 391
+ 6245 390
= 6360 6354
= 6297 4152
spec 66 294 329
spec 6362 5 6363
refl 6359
law 6365
subst 6361 391 6240 6364 6366
+ 1 390
= 452 6368
= 6268 4440
spec 66 291 329
spec 6370 17 6371
refl 392
law 6373
subst 6369 390 6241 6372 6374
subst 6352 6359 6353 6367 6375
subst 6352 6353 6320 6358 6376
refl 393
law 6378
subst 6351 392 6320 6377 6379
subst 6319 6321 6243 6350 6380
refl 394
law 6382
subst 6318 393 6243 6381 6383
subst 6239 6244 6156 6317 6384
refl 6236
law 6386
subst 6238 394 6156 6385 6387
+ 1 491
= 492 6389
= 490 1
* 5 291
* 17 294
+ 6393 301
+ 6392 6394
* 6395 302
* 17 298
* 112 291
+ 6398 302
+ 6397 6399
* 6400 299
= 6401 1
* 6392 302
* 6394 302
+ 6403 6404
* 6397 299
* 6399 299
+ 6406 6407
= 6408 1
+ 510 6404
+ 581 6407
= 6411 693
= 6407 1
* 6393 302
+ 6414 303
* 6398 299
+ 6416 358
= 6417 3474
* 6398 1
* 112 6297
= 6419 6420
spec 4088 294 4089
spec 6421 302 6422
refl 6415
law 6424
subst 6418 6414 513 6423 6425
* 6399 1
* 302 1
+ 6419 6428
= 6427 6429
* 127 298
+ 6431 5
* 6432 1
* 6431 1
+ 6434 59
= 6433 6435
all 6436
spec 80 6393 329
spec 6437 301 6438
spec 6430 302 6439
subst 6413 6415 6153 6426 6440
refl 6410
law 6442
subst 6412 6404 6153 6441 6443
+ 1 6407
= 6408 6445
* 6397 1
* 17 6268
= 6447 6448
spec 4129 291 4130
spec 6449 302 6450
refl 6405
law 6452
subst 6446 6403 510 6451 6453
subst 6409 6410 6154 6444 6454
* 6400 1
+ 6447 6427
= 6456 6457
* 112 301
+ 6459 5
* 6460 1
* 6459 1
+ 6462 59
= 6461 6463
all 6464
spec 80 6392 329
spec 6465 6394 6466
spec 6458 302 6467
subst 6402 6405 6154 6455 6468
= 490 4034
= 458 1
+ 6392 6393
+ 301 6472
+ 6397 6398
+ 302 6474
= 6475 1
+ 301 6393
+ 6392 6477
+ 302 6398
+ 6397 6479
+ 6397 1
= 6480 6481
+ 1 302
= 6343 6483
spec 15 301 329
spec 6484 6393 6485
refl 6478
law 6487
subst 6482 6477 6394 6486 6488
+ 302 6481
+ 6397 6343
= 6490 6491
+ 299 8
+ 299 1
+ 5 6494
= 6493 6495
all 6496
spec 34 301 329
spec 6497 6392 6498
spec 6492 6393 6499
subst 6476 6478 6395 6489 6500
= 458 6343
= 457 1
+ 6393 6392
+ 6398 1
+ 1 6398
= 6505 6506
spec 15 6393 329
spec 6507 6392 6508
+ 6393 386
+ 6398 456
= 6511 6505
spec 6370 5 6371
refl 6510
law 6514
subst 6512 386 6392 6513 6515
+ 1 456
= 457 6517
spec 6362 17 6363
refl 387
law 6520
subst 6518 385 6393 6519 6521
subst 6503 6510 6504 6516 6522
subst 6503 6504 6472 6509 6523
refl 388
law 6525
subst 6502 387 6472 6524 6526
subst 6471 6473 6395 6501 6527
refl 389
law 6529
subst 6470 388 6395 6528 6530
subst 6391 6396 6154 6469 6531
refl 395
law 6533
subst 6390 389 6154 6532 6534
subst 6152 6236 6157 6388 6535
subst 6152 6157 5723 6235 6536
refl 6149
law 6538
subst 6151 395 5723 6537 6539
+ 1 492
= 493 6541
= 489 1
+ 523 293
+ 520 6544
+ 522 296
+ 517 6546
+ 6545 6547
+ 592 355
+ 589 6549
+ 591 293
+ 524 6551
+ 6550 6552
= 6553 1
+ 517 5717
+ 520 6555
spec 3840 5717 3841
+ 6544 6547
+ 520 6558
+ 6549 6552
+ 589 6560
= 6561 756
= 6560 1
+ 522 5715
+ 517 6564
+ 523 6565
+ 591 5725
+ 524 6567
+ 592 6568
= 6569 1
+ 523 6564
+ 517 6571
+ 592 6567
+ 524 6573
= 6574 735
+ 592 770
+ 591 777
= 6576 6577
spec 2820 522 2821
spec 6578 5715 6579
refl 6572
law 6581
subst 6575 6571 5717 6580 6582
spec 3893 6564 3894
subst 6570 6572 6555 6583 6584
+ 293 6547
+ 523 6586
+ 355 6552
+ 592 6588
= 6589 777
= 6588 1
+ 293 6546
+ 517 6592
+ 355 6551
+ 524 6594
= 6595 735
= 6594 1
+ 522 297
+ 591 356
= 6599 770
+ 1 355
= 1453 6601
spec 15 293 329
spec 6602 296 6603
refl 6598
law 6605
subst 6600 297 5715 6604 6606
+ 355 770
+ 591 1453
= 6608 6609
spec 3158 522 3159
spec 6610 296 6611
subst 6597 6598 6564 6607 6612
refl 6593
law 6614
subst 6596 6592 6564 6613 6615
+ 355 735
+ 524 1453
= 6617 6618
spec 3158 517 3159
spec 6619 6546 6620
subst 6591 6593 6565 6616 6621
refl 6587
law 6623
subst 6590 6586 6565 6622 6624
+ 6549 1
+ 592 1453
= 6626 6627
spec 3619 293 3620
spec 6628 6547 6629
subst 6563 6587 6566 6625 6630
subst 6563 6566 6555 6585 6631
refl 6559
law 6633
subst 6562 6558 6555 6632 6634
+ 6550 1
+ 589 6626
= 6636 6637
spec 3649 6544 3650
spec 6638 6547 6639
subst 6554 6559 6556 6635 6640
subst 6554 6556 5719 6557 6641
+ 6545 383
+ 6550 488
= 6644 6636
= 488 1
+ 3952 295
+ 3951 6647
* 6648 294
+ 296 292
+ 3952 6650
* 6651 291
= 6652 1
* 6647 294
+ 3986 6654
* 6650 291
+ 3989 6656
= 6657 1
+ 517 6654
+ 524 6656
= 6660 735
= 6656 1
+ 3987 441
* 292 291
+ 3990 6664
= 6665 1
+ 522 441
+ 591 6664
= 6668 770
* 292 1
* 1 292
= 6670 6671
spec 66 295 329
spec 6672 294 6673
refl 6667
law 6675
subst 6669 441 296 6674 6676
+ 1 6664
= 6665 6678
refl 6663
law 6680
subst 6679 3987 522 4020 6681
subst 6666 6667 6546 6677 6682
* 6650 1
+ 4010 6670
= 6684 6685
+ 293 5
* 6687 1
* 293 1
+ 6689 59
= 6688 6690
all 6691
spec 80 3952 329
spec 6692 295 6693
spec 6686 294 6694
subst 6662 6663 6546 6683 6695
refl 6659
law 6697
subst 6661 6654 6546 6696 6698
+ 1 6656
= 6657 6700
refl 6655
law 6702
subst 6701 3986 517 4051 6703
subst 6658 6659 6547 6699 6704
* 6651 1
+ 4041 6684
= 6706 6707
spec 4063 6647 4064
spec 6708 294 6709
subst 6653 6655 6547 6705 6710
= 488 4152
= 443 1
+ 295 3953
+ 292 3959
= 6715 1
+ 295 3952
+ 3951 6717
+ 292 296
+ 3952 6719
+ 3952 1
= 6720 6721
+ 292 1
+ 1 292
= 6723 6724
spec 15 295 329
spec 6725 3952 6726
refl 6718
law 6728
subst 6722 6717 6647 6727 6729
+ 292 6721
+ 3952 6723
= 6731 6732
+ 354 8
+ 354 1
+ 5 6735
= 6734 6736
all 6737
spec 34 295 329
spec 6738 3951 6739
spec 6733 3952 6740
subst 6716 6718 6648 6730 6741
= 443 6723
= 442 1
+ 3952 380
+ 296 379
= 6746 4175
spec 4035 112 4036
refl 6745
law 6749
subst 6747 380 3951 6748 6750
+ 1 379
= 442 6752
spec 4004 127 4005
refl 381
law 6755
subst 6753 379 3952 6754 6756
subst 6744 6745 4169 6751 6757
subst 6744 4169 3953 4179 6758
refl 382
law 6760
subst 6743 381 3953 6759 6761
subst 6713 6714 6648 6742 6762
refl 383
law 6764
subst 6712 382 6648 6763 6765
subst 6646 6649 6547 6711 6766
refl 6643
law 6768
subst 6645 383 6547 6767 6769
+ 1 488
= 489 6771
= 487 1
+ 4277 292
+ 3958 6774
* 6775 291
+ 507 354
+ 4100 6777
* 6778 298
= 6779 1
* 6774 291
+ 3978 6781
* 6777 298
+ 4312 6783
= 6784 1
+ 520 6781
+ 589 6783
= 6787 756
= 6783 1
+ 4310 6664
* 354 298
+ 4313 6791
= 6792 1
+ 523 6664
+ 592 6791
= 6795 777
* 354 1
* 1 354
= 6797 6798
spec 66 292 329
spec 6799 291 6800
refl 6794
law 6802
subst 6796 6664 293 6801 6803
+ 1 6791
= 6792 6805
refl 6790
law 6807
subst 6806 4310 523 4334 6808
subst 6793 6794 6544 6804 6809
* 6777 1
+ 4329 6797
= 6811 6812
+ 309 5
* 6814 1
* 309 1
+ 6816 59
= 6815 6817
all 6818
spec 80 4277 329
spec 6819 292 6820
spec 6813 291 6821
subst 6789 6790 6544 6810 6822
refl 6786
law 6824
subst 6788 6781 6544 6823 6825
+ 1 6783
= 6784 6827
refl 6782
law 6829
subst 6828 3978 520 4352 6830
subst 6785 6786 6545 6826 6831
* 6778 1
+ 4103 6811
= 6833 6834
spec 4365 6774 4366
spec 6835 291 6836
subst 6780 6782 6545 6832 6837
= 487 4440
= 448 1
+ 292 4278
+ 354 4283
= 6842 1
+ 292 4277
+ 3958 6844
+ 354 507
+ 4100 6846
= 6847 4471
+ 1 354
= 6735 6849
spec 15 292 329
spec 6850 4277 6851
refl 6845
law 6853
subst 6848 6844 6774 6852 6854
+ 354 4471
+ 4100 6735
= 6856 6857
+ 422 8
+ 422 1
+ 5 6860
= 6859 6861
all 6862
spec 34 292 329
spec 6863 3958 6864
spec 6858 4277 6865
subst 6843 6845 6775 6855 6866
= 448 6735
= 447 1
+ 4277 3958
+ 507 1
+ 1 507
= 6871 6872
spec 15 4277 329
spec 6873 3958 6874
+ 4277 375
+ 507 446
= 6877 6871
spec 4004 112 4005
refl 6876
law 6880
subst 6878 375 3958 6879 6881
+ 1 446
= 447 6883
spec 4035 127 4036
refl 376
law 6886
subst 6884 374 4277 6885 6887
subst 6869 6876 6870 6882 6888
subst 6869 6870 4278 6875 6889
refl 377
law 6891
subst 6868 376 4278 6890 6892
subst 6840 6841 6775 6867 6893
refl 378
law 6895
subst 6839 377 6775 6894 6896
subst 6773 6776 6545 6838 6897
refl 384
law 6899
subst 6772 378 6545 6898 6900
subst 6543 6643 6548 6770 6901
subst 6543 6548 5719 6642 6902
refl 396
law 6904
subst 6542 384 5719 6903 6905
subst 5714 6149 5724 6540 6906
subst 5714 5724 2022 6148 6907
subst 5713 396 2022 6908 500
subst 2014 3730 2032 5711 6909
subst 2014 2032 575 3729 6910
refl 2011
law 6912
subst 2013 400 575 6911 6913
+ 1 497
= 550 6915
= 368 1
+ 310 553
+ 365 1
+ 363 1117
= 6919 6920
spec 2005 309 2006
spec 6921 553 6922
= 368 6919
spec 1770 312 1771
refl 314
law 6926
subst 6924 313 553 6925 6927
subst 6917 6918 555 6923 6928
refl 484
law 6930
subst 6916 314 555 6929 6931
subst 552 2011 576 6914 6932
subst 552 576 549 2010 6933
subst 551 484 549 6934 6931
+ 1 557
+ 51 6936
+ 524 555
+ 523 6938
+ 522 6939
+ 521 6940
+ 520 6941
+ 519 6942
+ 518 6943
+ 517 6944
+ 516 6945
+ 515 6946
+ 514 6947
+ 513 6948
+ 512 6949
+ 510 6950
+ 508 6951
+ 506 6952
+ 6937 6953
+ 5 595
+ 51 6955
+ 593 579
+ 592 6957
+ 591 6958
+ 590 6959
+ 589 6960
+ 588 6961
+ 587 6962
+ 524 6963
+ 586 6964
+ 585 6965
+ 584 6966
+ 520 6967
+ 583 6968
+ 581 6969
+ 580 6970
+ 516 6971
+ 6956 6972
= 6973 1
+ 6936 6953
+ 51 6975
+ 6955 6972
+ 51 6977
= 6978 666
= 6977 1
+ 557 6953
+ 1 6981
+ 595 6972
+ 5 6983
= 6984 8
= 6983 1
+ 524 530
+ 523 6987
+ 522 6988
+ 521 6989
+ 520 6990
+ 519 6991
+ 518 6992
+ 517 6993
+ 516 6994
+ 515 6995
+ 514 6996
+ 513 6997
+ 512 6998
+ 510 6999
+ 508 7000
+ 506 7001
+ 296 7002
+ 363 640
+ 593 7004
+ 592 7005
+ 591 7006
+ 590 7007
+ 589 7008
+ 588 7009
+ 587 7010
+ 524 7011
+ 586 7012
+ 585 7013
+ 584 7014
+ 520 7015
+ 583 7016
+ 581 7017
+ 580 7018
+ 516 7019
+ 293 7020
= 7021 1
+ 296 7001
+ 506 7023
+ 293 7019
+ 516 7025
= 7026 679
= 7025 1
+ 296 7000
+ 508 7029
+ 293 7018
+ 580 7031
= 7032 686
= 7031 1
+ 296 6999
+ 510 7035
+ 293 7017
+ 581 7037
= 7038 693
= 7037 1
+ 296 6998
+ 512 7041
+ 293 7016
+ 583 7043
= 7044 700
= 7043 1
+ 296 6997
+ 513 7047
+ 293 7015
+ 520 7049
= 7050 707
= 7049 1
+ 296 6996
+ 514 7053
+ 293 7014
+ 584 7055
= 7056 714
= 7055 1
+ 296 6995
+ 515 7059
+ 293 7013
+ 585 7061
= 7062 721
= 7061 1
+ 296 6994
+ 516 7065
+ 293 7012
+ 586 7067
= 7068 728
= 7067 1
+ 296 6993
+ 517 7071
+ 293 7011
+ 524 7073
= 7074 735
= 7073 1
+ 296 6992
+ 518 7077
+ 293 7010
+ 587 7079
= 7080 742
= 7079 1
+ 296 6991
+ 519 7083
+ 293 7009
+ 588 7085
= 7086 749
= 7085 1
+ 296 6990
+ 520 7089
+ 293 7008
+ 589 7091
= 7092 756
= 7091 1
+ 296 6989
+ 521 7095
+ 293 7007
+ 590 7097
= 7098 763
= 7097 1
+ 296 6988
+ 522 7101
+ 293 7006
+ 591 7103
= 7104 770
= 7103 1
+ 296 6987
+ 523 7107
+ 293 7005
+ 592 7109
= 7110 777
spec 2980 530 2986
refl 7108
law 7113
subst 7111 7107 532 7112 7114
+ 293 777
+ 592 786
= 7116 7117
spec 2984 523 2985
spec 7118 6987 7119
subst 7106 7108 533 7115 7120
refl 7102
law 7122
subst 7105 7101 533 7121 7123
+ 293 770
+ 591 786
= 7125 7126
spec 2984 522 2985
spec 7127 6988 7128
subst 7100 7102 534 7124 7129
refl 7096
law 7131
subst 7099 7095 534 7130 7132
spec 2993 6989 2994
subst 7094 7096 535 7133 7134
refl 7090
law 7136
subst 7093 7089 535 7135 7137
+ 293 756
+ 589 786
= 7139 7140
spec 2984 520 2985
spec 7141 6990 7142
subst 7088 7090 536 7138 7143
refl 7084
law 7145
subst 7087 7083 536 7144 7146
spec 3002 6991 3003
subst 7082 7084 537 7147 7148
refl 7078
law 7150
subst 7081 7077 537 7149 7151
spec 3011 6992 3012
subst 7076 7078 538 7152 7153
refl 7072
law 7155
subst 7075 7071 538 7154 7156
+ 293 735
+ 524 786
= 7158 7159
spec 2984 517 2985
spec 7160 6993 7161
subst 7070 7072 539 7157 7162
refl 7066
law 7164
subst 7069 7065 539 7163 7165
spec 6014 6994 6015
subst 7064 7066 540 7166 7167
refl 7060
law 7169
subst 7063 7059 540 7168 7170
spec 3020 6995 3021
subst 7058 7060 541 7171 7172
refl 7054
law 7174
subst 7057 7053 541 7173 7175
spec 3029 6996 3030
subst 7052 7054 542 7176 7177
refl 7048
law 7179
subst 7051 7047 542 7178 7180
spec 6022 6997 6023
subst 7046 7048 543 7181 7182
refl 7042
law 7184
subst 7045 7041 543 7183 7185
spec 3038 6998 3039
subst 7040 7042 544 7186 7187
refl 7036
law 7189
subst 7039 7035 544 7188 7190
spec 6031 6999 6032
subst 7034 7036 545 7191 7192
refl 7030
law 7194
subst 7033 7029 545 7193 7195
spec 6040 7000 6041
subst 7028 7030 546 7196 7197
refl 7024
law 7199
subst 7027 7023 546 7198 7200
spec 3047 7001 3048
subst 7022 7024 547 7201 7202
+ 556 6953
+ 296 7204
+ 594 6972
+ 293 7206
= 7207 786
= 7206 1
+ 309 527
+ 308 7210
+ 524 7211
+ 523 7212
+ 522 7213
+ 521 7214
+ 520 7215
+ 519 7216
+ 518 7217
+ 517 7218
+ 516 7219
+ 515 7220
+ 514 7221
+ 513 7222
+ 512 7223
+ 510 7224
+ 508 7225
+ 506 7226
+ 293 7227
+ 364 638
+ 363 7229
+ 593 7230
+ 592 7231
+ 591 7232
+ 590 7233
+ 589 7234
+ 588 7235
+ 587 7236
+ 524 7237
+ 586 7238
+ 585 7239
+ 584 7240
+ 520 7241
+ 583 7242
+ 581 7243
+ 580 7244
+ 516 7245
+ 355 7246
= 7247 1
+ 293 7226
+ 506 7249
+ 355 7245
+ 516 7251
= 7252 679
= 7251 1
+ 293 7225
+ 508 7255
+ 355 7244
+ 580 7257
= 7258 686
= 7257 1
+ 293 7224
+ 510 7261
+ 355 7243
+ 581 7263
= 7264 693
= 7263 1
+ 293 7223
+ 512 7267
+ 355 7242
+ 583 7269
= 7270 700
= 7269 1
+ 293 7222
+ 513 7273
+ 355 7241
+ 520 7275
= 7276 707
= 7275 1
+ 293 7221
+ 514 7279
+ 355 7240
+ 584 7281
= 7282 714
= 7281 1
+ 293 7220
+ 515 7285
+ 355 7239
+ 585 7287
= 7288 721
= 7287 1
+ 293 7219
+ 516 7291
+ 355 7238
+ 586 7293
= 7294 728
= 7293 1
+ 293 7218
+ 517 7297
+ 355 7237
+ 524 7299
= 7300 735
= 7299 1
+ 293 7217
+ 518 7303
+ 355 7236
+ 587 7305
= 7306 742
= 7305 1
+ 293 7216
+ 519 7309
+ 355 7235
+ 588 7311
= 7312 749
= 7311 1
+ 293 7215
+ 520 7315
+ 355 7234
+ 589 7317
= 7318 756
= 7317 1
+ 293 7214
+ 521 7321
+ 355 7233
+ 590 7323
= 7324 763
= 7323 1
+ 293 7213
+ 522 7327
+ 355 7232
+ 591 7329
= 7330 770
= 7329 1
+ 293 7212
+ 523 7333
+ 355 7231
+ 592 7335
= 7336 777
= 7335 1
+ 293 7211
+ 524 7339
+ 355 7230
+ 593 7341
= 7342 784
= 7341 1
+ 293 7210
+ 308 7345
+ 355 7229
+ 363 7347
= 7348 788
+ 355 1117
+ 364 1453
= 7350 7351
spec 3158 309 3159
spec 7352 527 7353
refl 7346
law 7355
subst 7349 7345 529 7354 7356
+ 355 788
+ 363 1453
= 7358 7359
spec 3158 308 3159
spec 7360 7210 7361
subst 7344 7346 530 7357 7362
refl 7340
law 7364
subst 7343 7339 530 7363 7365
spec 3153 7211 3160
subst 7338 7340 6987 7366 7367
refl 7334
law 7369
subst 7337 7333 6987 7368 7370
+ 355 777
= 7372 6627
spec 3158 523 3159
spec 7373 7212 7374
subst 7332 7334 6988 7371 7375
refl 7328
law 7377
subst 7331 7327 6988 7376 7378
spec 6610 7213 6611
subst 7326 7328 6989 7379 7380
refl 7322
law 7382
subst 7325 7321 6989 7381 7383
spec 3167 7214 3168
subst 7320 7322 6990 7384 7385
refl 7316
law 7387
subst 7319 7315 6990 7386 7388
+ 355 756
+ 589 1453
= 7390 7391
spec 3158 520 3159
spec 7392 7215 7393
subst 7314 7316 6991 7389 7394
refl 7310
law 7396
subst 7313 7309 6991 7395 7397
spec 3176 7216 3177
subst 7308 7310 6992 7398 7399
refl 7304
law 7401
subst 7307 7303 6992 7400 7402
spec 3185 7217 3186
subst 7302 7304 6993 7403 7404
refl 7298
law 7406
subst 7301 7297 6993 7405 7407
spec 6619 7218 6620
subst 7296 7298 6994 7408 7409
refl 7292
law 7411
subst 7295 7291 6994 7410 7412
spec 6069 7219 6070
subst 7290 7292 6995 7413 7414
refl 7286
law 7416
subst 7289 7285 6995 7415 7417
spec 3194 7220 3195
subst 7284 7286 6996 7418 7419
refl 7280
law 7421
subst 7283 7279 6996 7420 7422
spec 3203 7221 3204
subst 7278 7280 6997 7423 7424
refl 7274
law 7426
subst 7277 7273 6997 7425 7427
spec 6077 7222 6078
subst 7272 7274 6998 7428 7429
refl 7268
law 7431
subst 7271 7267 6998 7430 7432
spec 3212 7223 3213
subst 7266 7268 6999 7433 7434
refl 7262
law 7436
subst 7265 7261 6999 7435 7437
spec 6086 7224 6087
subst 7260 7262 7000 7438 7439
refl 7256
law 7441
subst 7259 7255 7000 7440 7442
spec 6095 7225 6096
subst 7254 7256 7001 7443 7444
refl 7250
law 7446
subst 7253 7249 7001 7445 7447
spec 3221 7226 3222
subst 7248 7250 7002 7448 7449
+ 304 6953
+ 293 7451
+ 359 6972
+ 355 7453
= 7454 1453
= 7453 1
+ 312 525
+ 309 7457
+ 308 7458
+ 524 7459
+ 523 7460
+ 522 7461
+ 521 7462
+ 520 7463
+ 519 7464
+ 518 7465
+ 517 7466
+ 516 7467
+ 515 7468
+ 514 7469
+ 513 7470
+ 512 7471
+ 510 7472
+ 508 7473
+ 506 7474
+ 300 7475
+ 311 636
+ 364 7477
+ 363 7478
+ 593 7479
+ 592 7480
+ 591 7481
+ 590 7482
+ 589 7483
+ 588 7484
+ 587 7485
+ 524 7486
+ 586 7487
+ 585 7488
+ 584 7489
+ 520 7490
+ 583 7491
+ 581 7492
+ 580 7493
+ 516 7494
+ 357 7495
= 7496 1
+ 300 7474
+ 506 7498
+ 357 7494
+ 516 7500
= 7501 679
= 7500 1
+ 300 7473
+ 508 7504
+ 357 7493
+ 580 7506
= 7507 686
= 7506 1
+ 300 7472
+ 510 7510
+ 357 7492
+ 581 7512
= 7513 693
= 7512 1
+ 300 7471
+ 512 7516
+ 357 7491
+ 583 7518
= 7519 700
= 7518 1
+ 300 7470
+ 513 7522
+ 357 7490
+ 520 7524
= 7525 707
= 7524 1
+ 300 7469
+ 514 7528
+ 357 7489
+ 584 7530
= 7531 714
= 7530 1
+ 300 7468
+ 515 7534
+ 357 7488
+ 585 7536
= 7537 721
= 7536 1
+ 300 7467
+ 516 7540
+ 357 7487
+ 586 7542
= 7543 728
= 7542 1
+ 300 7466
+ 517 7546
+ 357 7486
+ 524 7548
= 7549 735
= 7548 1
+ 300 7465
+ 518 7552
+ 357 7485
+ 587 7554
= 7555 742
= 7554 1
+ 300 7464
+ 519 7558
+ 357 7484
+ 588 7560
= 7561 749
= 7560 1
+ 300 7463
+ 520 7564
+ 357 7483
+ 589 7566
= 7567 756
= 7566 1
+ 300 7462
+ 521 7570
+ 357 7482
+ 590 7572
= 7573 763
= 7572 1
+ 300 7461
+ 522 7576
+ 357 7481
+ 591 7578
= 7579 770
= 7578 1
+ 300 7460
+ 523 7582
+ 357 7480
+ 592 7584
= 7585 777
= 7584 1
+ 300 7459
+ 524 7588
+ 357 7479
+ 593 7590
= 7591 784
= 7590 1
+ 300 7458
+ 308 7594
+ 357 7478
+ 363 7596
= 7597 788
= 7596 1
+ 300 7457
+ 309 7600
+ 357 7477
+ 364 7602
= 7603 1117
+ 357 1455
+ 311 1767
= 7605 7606
spec 3329 312 3330
spec 7607 525 7608
refl 7601
law 7610
subst 7604 7600 527 7609 7611
+ 357 1117
+ 364 1767
= 7613 7614
spec 3329 309 3330
spec 7615 7457 7616
subst 7599 7601 7210 7612 7617
refl 7595
law 7619
subst 7598 7594 7210 7618 7620
+ 357 788
+ 363 1767
= 7622 7623
spec 3329 308 3330
spec 7624 7458 7625
subst 7593 7595 7211 7621 7626
refl 7589
law 7628
subst 7592 7588 7211 7627 7629
spec 3324 7459 3331
subst 7587 7589 7212 7630 7631
refl 7583
law 7633
subst 7586 7582 7212 7632 7634
+ 357 777
+ 592 1767
= 7636 7637
spec 3329 523 3330
spec 7638 7460 7639
subst 7581 7583 7213 7635 7640
refl 7577
law 7642
subst 7580 7576 7213 7641 7643
+ 357 770
+ 591 1767
= 7645 7646
spec 3329 522 3330
spec 7647 7461 7648
subst 7575 7577 7214 7644 7649
refl 7571
law 7651
subst 7574 7570 7214 7650 7652
spec 3338 7462 3339
subst 7569 7571 7215 7653 7654
refl 7565
law 7656
subst 7568 7564 7215 7655 7657
+ 357 756
+ 589 1767
= 7659 7660
spec 3329 520 3330
spec 7661 7463 7662
subst 7563 7565 7216 7658 7663
refl 7559
law 7665
subst 7562 7558 7216 7664 7666
spec 3347 7464 3348
subst 7557 7559 7217 7667 7668
refl 7553
law 7670
subst 7556 7552 7217 7669 7671
spec 3356 7465 3357
subst 7551 7553 7218 7672 7673
refl 7547
law 7675
subst 7550 7546 7218 7674 7676
+ 357 735
+ 524 1767
= 7678 7679
spec 3329 517 3330
spec 7680 7466 7681
subst 7545 7547 7219 7677 7682
refl 7541
law 7684
subst 7544 7540 7219 7683 7685
+ 357 728
+ 586 1767
= 7687 7688
spec 3329 516 3330
spec 7689 7467 7690
subst 7539 7541 7220 7686 7691
refl 7535
law 7693
subst 7538 7534 7220 7692 7694
spec 3365 7468 3366
subst 7533 7535 7221 7695 7696
refl 7529
law 7698
subst 7532 7528 7221 7697 7699
spec 3374 7469 3375
subst 7527 7529 7222 7700 7701
refl 7523
law 7703
subst 7526 7522 7222 7702 7704
+ 357 707
+ 520 1767
= 7706 7707
spec 3329 513 3330
spec 7708 7470 7709
subst 7521 7523 7223 7705 7710
refl 7517
law 7712
subst 7520 7516 7223 7711 7713
spec 3383 7471 3384
subst 7515 7517 7224 7714 7715
refl 7511
law 7717
subst 7514 7510 7224 7716 7718
+ 357 693
+ 581 1767
= 7720 7721
spec 3329 510 3330
spec 7722 7472 7723
subst 7509 7511 7225 7719 7724
refl 7505
law 7726
subst 7508 7504 7225 7725 7727
+ 357 686
+ 580 1767
= 7729 7730
spec 3329 508 3330
spec 7731 7473 7732
subst 7503 7505 7226 7728 7733
refl 7499
law 7735
subst 7502 7498 7226 7734 7736
spec 3392 7474 3393
subst 7497 7499 7227 7737 7738
+ 303 6953
+ 300 7740
+ 358 6972
+ 357 7742
= 7743 1767
= 7742 1
+ 303 6952
+ 506 7746
+ 358 6971
+ 516 7748
= 7749 679
= 7748 1
+ 303 6951
+ 508 7752
+ 358 6970
+ 580 7754
= 7755 686
= 7754 1
+ 303 6950
+ 510 7758
+ 358 6969
+ 581 7760
= 7761 693
= 7760 1
+ 303 6949
+ 512 7764
+ 358 6968
+ 583 7766
= 7767 700
= 7766 1
+ 303 6948
+ 513 7770
+ 358 6967
+ 520 7772
= 7773 707
= 7772 1
+ 303 6947
+ 514 7776
+ 358 6966
+ 584 7778
= 7779 714
= 7778 1
+ 303 6946
+ 515 7782
+ 358 6965
+ 585 7784
= 7785 721
= 7784 1
+ 303 6945
+ 516 7788
+ 358 6964
+ 586 7790
= 7791 728
= 7790 1
+ 303 6944
+ 517 7794
+ 358 6963
+ 524 7796
= 7797 735
= 7796 1
+ 303 6943
+ 518 7800
+ 358 6962
+ 587 7802
= 7803 742
= 7802 1
+ 303 6942
+ 519 7806
+ 358 6961
+ 588 7808
= 7809 749
= 7808 1
+ 303 6941
+ 520 7812
+ 358 6960
+ 589 7814
= 7815 756
= 7814 1
+ 303 6940
+ 521 7818
+ 358 6959
+ 590 7820
= 7821 763
= 7820 1
+ 303 6939
+ 522 7824
+ 358 6958
+ 591 7826
= 7827 770
= 7826 1
+ 303 6938
+ 523 7830
+ 358 6957
+ 592 7832
= 7833 777
= 7832 1
+ 303 555
+ 524 7836
+ 358 579
+ 593 7838
= 7839 784
= 7838 1
+ 303 554
+ 308 7842
+ 358 578
+ 363 7844
= 7845 788
= 7844 1
+ 303 553
+ 309 7848
+ 358 577
+ 364 7850
= 7851 1117
+ 358 1455
+ 311 3473
= 7853 7854
spec 3488 312 3489
spec 7855 311 7856
refl 7849
law 7858
subst 7852 7848 7457 7857 7859
+ 358 1117
+ 364 3473
= 7861 7862
spec 3488 309 3489
spec 7863 553 7864
subst 7847 7849 7458 7860 7865
refl 7843
law 7867
subst 7846 7842 7458 7866 7868
+ 358 788
+ 363 3473
= 7870 7871
spec 3488 308 3489
spec 7872 554 7873
subst 7841 7843 7459 7869 7874
refl 7837
law 7876
subst 7840 7836 7459 7875 7877
+ 358 784
+ 593 3473
= 7879 7880
spec 3488 524 3489
spec 7881 555 7882
subst 7835 7837 7460 7878 7883
refl 7831
law 7885
subst 7834 7830 7460 7884 7886
+ 358 777
+ 592 3473
= 7888 7889
spec 3488 523 3489
spec 7890 6938 7891
subst 7829 7831 7461 7887 7892
refl 7825
law 7894
subst 7828 7824 7461 7893 7895
+ 358 770
+ 591 3473
= 7897 7898
spec 3488 522 3489
spec 7899 6939 7900
subst 7823 7825 7462 7896 7901
refl 7819
law 7903
subst 7822 7818 7462 7902 7904
spec 3483 6940 3490
subst 7817 7819 7463 7905 7906
refl 7813
law 7908
subst 7816 7812 7463 7907 7909
+ 358 756
+ 589 3473
= 7911 7912
spec 3488 520 3489
spec 7913 6941 7914
subst 7811 7813 7464 7910 7915
refl 7807
law 7917
subst 7810 7806 7464 7916 7918
spec 3498 6942 3499
subst 7805 7807 7465 7919 7920
refl 7801
law 7922
subst 7804 7800 7465 7921 7923
spec 3507 6943 3508
subst 7799 7801 7466 7924 7925
refl 7795
law 7927
subst 7798 7794 7466 7926 7928
+ 358 735
+ 524 3473
= 7930 7931
spec 3488 517 3489
spec 7932 6944 7933
subst 7793 7795 7467 7929 7934
refl 7789
law 7936
subst 7792 7788 7467 7935 7937
spec 6203 6945 6204
subst 7787 7789 7468 7938 7939
refl 7783
law 7941
subst 7786 7782 7468 7940 7942
spec 3516 6946 3517
subst 7781 7783 7469 7943 7944
refl 7777
law 7946
subst 7780 7776 7469 7945 7947
spec 3525 6947 3526
subst 7775 7777 7470 7948 7949
refl 7771
law 7951
subst 7774 7770 7470 7950 7952
+ 358 707
= 7954 6220
spec 3488 513 3489
spec 7955 6948 7956
subst 7769 7771 7471 7953 7957
refl 7765
law 7959
subst 7768 7764 7471 7958 7960
spec 3534 6949 3535
subst 7763 7765 7472 7961 7962
refl 7759
law 7964
subst 7762 7758 7472 7963 7965
+ 358 693
+ 581 3473
= 7967 7968
spec 3488 510 3489
spec 7969 6950 7970
subst 7757 7759 7473 7966 7971
refl 7753
law 7973
subst 7756 7752 7473 7972 7974
spec 6212 6951 6213
subst 7751 7753 7474 7975 7976
refl 7747
law 7978
subst 7750 7746 7474 7977 7979
spec 3543 6952 3544
subst 7745 7747 7475 7980 7981
refl 7741
law 7983
subst 7744 7740 7475 7982 7984
spec 3570 6953 3576
subst 7456 7741 7476 7985 7986
subst 7456 7476 7227 7739 7987
refl 7452
law 7989
subst 7455 7451 7227 7988 7990
spec 3585 6953 3591
subst 7209 7452 7228 7991 7992
subst 7209 7228 7002 7450 7993
refl 7205
law 7995
subst 7208 7204 7002 7994 7996
spec 3600 6953 3606
subst 6986 7205 7003 7997 7998
subst 6986 7003 547 7203 7999
refl 6982
law 8001
subst 6985 6981 547 8000 8002
+ 6955 1
+ 5 3598
= 8004 8005
spec 23 1 329
spec 22 557 8007
spec 8006 6953 8008
subst 6980 6982 548 8003 8009
refl 6976
law 8011
subst 6979 6975 548 8010 8012
+ 6956 1
+ 51 8004
= 8014 8015
spec 5108 6936 5109
spec 8016 6953 8017
subst 6974 6976 549 8013 8018
+ 6937 411
+ 6956 481
= 8021 8014
= 481 1
+ 521 6938
+ 519 8024
+ 518 8025
+ 515 8026
+ 514 8027
+ 512 8028
+ 506 8029
+ 8030 3748
+ 590 6957
+ 588 8032
+ 587 8033
+ 585 8034
+ 584 8035
+ 583 8036
+ 516 8037
+ 586 3788
+ 520 8039
+ 581 8040
+ 580 8041
+ 8038 8042
= 8043 1
+ 8029 3748
+ 506 8045
+ 8037 8042
+ 516 8047
= 8048 679
= 8047 1
+ 510 6949
+ 508 8051
+ 512 8052
+ 581 6968
+ 580 8054
+ 583 8055
= 8056 1
+ 512 8051
+ 508 8058
+ 583 8054
+ 580 8060
= 8061 686
+ 583 693
+ 581 700
= 8063 8064
spec 4895 510 4896
spec 8065 6949 8066
refl 8059
law 8068
subst 8062 8058 6951 8067 8069
+ 583 686
+ 580 700
= 8071 8072
spec 4895 508 4896
spec 8073 8051 8074
subst 8057 8059 6952 8070 8075
+ 8028 3748
+ 512 8077
+ 8036 8042
+ 583 8079
= 8080 700
= 8079 1
+ 513 6947
+ 510 8083
+ 508 8084
+ 514 8085
+ 520 6966
+ 581 8087
+ 580 8088
+ 584 8089
= 8090 1
+ 514 8084
+ 508 8092
+ 584 8088
+ 580 8094
= 8095 686
= 8094 1
+ 514 8083
+ 510 8098
+ 584 8087
+ 581 8100
= 8101 693
+ 584 707
+ 520 714
= 8103 8104
spec 4914 513 4915
spec 8105 6947 8106
refl 8099
law 8108
subst 8102 8098 6949 8107 8109
+ 584 693
+ 581 714
= 8111 8112
spec 4914 510 4915
spec 8113 8083 8114
subst 8097 8099 8051 8110 8115
refl 8093
law 8117
subst 8096 8092 8051 8116 8118
+ 584 686
+ 580 714
= 8120 8121
spec 4914 508 4915
spec 8122 8084 8123
subst 8091 8093 8052 8119 8124
+ 8027 3748
+ 514 8126
+ 8035 8042
+ 584 8128
= 8129 714
= 8128 1
+ 513 6946
+ 510 8132
+ 508 8133
+ 515 8134
+ 520 6965
+ 581 8136
+ 580 8137
+ 585 8138
= 8139 1
+ 515 8133
+ 508 8141
+ 585 8137
+ 580 8143
= 8144 686
= 8143 1
+ 515 8132
+ 510 8147
+ 585 8136
+ 581 8149
= 8150 693
+ 585 707
+ 520 721
= 8152 8153
spec 4933 513 4934
spec 8154 6946 8155
refl 8148
law 8157
subst 8151 8147 8083 8156 8158
+ 585 693
+ 581 721
= 8160 8161
spec 4933 510 4934
spec 8162 8132 8163
subst 8146 8148 8084 8159 8164
refl 8142
law 8166
subst 8145 8141 8084 8165 8167
+ 585 686
+ 580 721
= 8169 8170
spec 4933 508 4934
spec 8171 8133 8172
subst 8140 8142 8085 8168 8173
+ 8026 3748
+ 515 8175
+ 8034 8042
+ 585 8177
= 8178 721
= 8177 1
+ 517 6943
+ 516 8181
+ 513 8182
+ 510 8183
+ 508 8184
+ 518 8185
+ 524 6962
+ 586 8187
+ 520 8188
+ 581 8189
+ 580 8190
+ 587 8191
= 8192 1
+ 518 8184
+ 508 8194
+ 587 8190
+ 580 8196
= 8197 686
= 8196 1
+ 518 8183
+ 510 8200
+ 587 8189
+ 581 8202
= 8203 693
= 8202 1
+ 518 8182
+ 513 8206
+ 587 8188
+ 520 8208
= 8209 707
= 8208 1
+ 518 8181
+ 516 8212
+ 587 8187
+ 586 8214
= 8215 728
+ 587 735
+ 524 742
= 8217 8218
spec 4952 517 4953
spec 8219 6943 8220
refl 8213
law 8222
subst 8216 8212 6945 8221 8223
+ 587 728
+ 586 742
= 8225 8226
spec 4952 516 4953
spec 8227 8181 8228
subst 8211 8213 6946 8224 8229
refl 8207
law 8231
subst 8210 8206 6946 8230 8232
+ 587 707
+ 520 742
= 8234 8235
spec 4952 513 4953
spec 8236 8182 8237
subst 8205 8207 8132 8233 8238
refl 8201
law 8240
subst 8204 8200 8132 8239 8241
+ 587 693
+ 581 742
= 8243 8244
spec 4952 510 4953
spec 8245 8183 8246
subst 8199 8201 8133 8242 8247
refl 8195
law 8249
subst 8198 8194 8133 8248 8250
+ 587 686
+ 580 742
= 8252 8253
spec 4952 508 4953
spec 8254 8184 8255
subst 8193 8195 8134 8251 8256
+ 8025 3748
+ 518 8258
+ 8033 8042
+ 587 8260
= 8261 742
= 8260 1
+ 517 6942
+ 516 8264
+ 513 8265
+ 510 8266
+ 508 8267
+ 519 8268
+ 524 6961
+ 586 8270
+ 520 8271
+ 581 8272
+ 580 8273
+ 588 8274
= 8275 1
+ 519 8267
+ 508 8277
+ 588 8273
+ 580 8279
= 8280 686
= 8279 1
+ 519 8266
+ 510 8283
+ 588 8272
+ 581 8285
= 8286 693
= 8285 1
+ 519 8265
+ 513 8289
+ 588 8271
+ 520 8291
= 8292 707
= 8291 1
+ 519 8264
+ 516 8295
+ 588 8270
+ 586 8297
= 8298 728
+ 588 735
+ 524 749
= 8300 8301
spec 4971 517 4972
spec 8302 6942 8303
refl 8296
law 8305
subst 8299 8295 8181 8304 8306
+ 588 728
+ 586 749
= 8308 8309
spec 4971 516 4972
spec 8310 8264 8311
subst 8294 8296 8182 8307 8312
refl 8290
law 8314
subst 8293 8289 8182 8313 8315
+ 588 707
+ 520 749
= 8317 8318
spec 4971 513 4972
spec 8319 8265 8320
subst 8288 8290 8183 8316 8321
refl 8284
law 8323
subst 8287 8283 8183 8322 8324
+ 588 693
+ 581 749
= 8326 8327
spec 4971 510 4972
spec 8328 8266 8329
subst 8282 8284 8184 8325 8330
refl 8278
law 8332
subst 8281 8277 8184 8331 8333
+ 588 686
+ 580 749
= 8335 8336
spec 4971 508 4972
spec 8337 8267 8338
subst 8276 8278 8185 8334 8339
+ 8024 3748
+ 519 8341
+ 8032 8042
+ 588 8343
= 8344 749
= 8343 1
+ 520 6940
+ 517 8347
+ 516 8348
+ 513 8349
+ 510 8350
+ 508 8351
+ 521 8352
+ 589 6959
+ 524 8354
+ 586 8355
+ 520 8356
+ 581 8357
+ 580 8358
+ 590 8359
= 8360 1
+ 521 8351
+ 508 8362
+ 590 8358
+ 580 8364
= 8365 686
= 8364 1
+ 521 8350
+ 510 8368
+ 590 8357
+ 581 8370
= 8371 693
= 8370 1
+ 521 8349
+ 513 8374
+ 590 8356
+ 520 8376
= 8377 707
= 8376 1
+ 521 8348
+ 516 8380
+ 590 8355
+ 586 8382
= 8383 728
= 8382 1
+ 521 8347
+ 517 8386
+ 590 8354
+ 524 8388
= 8389 735
+ 590 756
+ 589 763
= 8391 8392
spec 4990 520 4991
spec 8393 6940 8394
refl 8387
law 8396
subst 8390 8386 6942 8395 8397
+ 590 735
+ 524 763
= 8399 8400
spec 4990 517 4991
spec 8401 8347 8402
subst 8385 8387 8264 8398 8403
refl 8381
law 8405
subst 8384 8380 8264 8404 8406
+ 590 728
+ 586 763
= 8408 8409
spec 4990 516 4991
spec 8410 8348 8411
subst 8379 8381 8265 8407 8412
refl 8375
law 8414
subst 8378 8374 8265 8413 8415
+ 590 707
+ 520 763
= 8417 8418
spec 4990 513 4991
spec 8419 8349 8420
subst 8373 8375 8266 8416 8421
refl 8369
law 8423
subst 8372 8368 8266 8422 8424
+ 590 693
+ 581 763
= 8426 8427
spec 4990 510 4991
spec 8428 8350 8429
subst 8367 8369 8267 8425 8430
refl 8363
law 8432
subst 8366 8362 8267 8431 8433
+ 590 686
+ 580 763
= 8435 8436
spec 4990 508 4991
spec 8437 8351 8438
subst 8361 8363 8268 8434 8439
+ 6938 3748
+ 521 8441
+ 6957 8042
+ 590 8443
= 8444 763
= 8443 1
+ 523 555
+ 522 8447
+ 520 8448
+ 517 8449
+ 516 8450
+ 513 8451
+ 510 8452
+ 508 8453
+ 524 8454
+ 592 579
+ 591 8456
+ 589 8457
+ 524 8458
+ 586 8459
+ 520 8460
+ 581 8461
+ 580 8462
+ 593 8463
= 8464 1
+ 524 8453
+ 508 8466
+ 593 8462
+ 580 8468
= 8469 686
= 8468 1
+ 524 8452
+ 510 8472
+ 593 8461
+ 581 8474
= 8475 693
= 8474 1
+ 524 8451
+ 513 8478
+ 593 8460
+ 520 8480
= 8481 707
= 8480 1
+ 524 8450
+ 516 8484
+ 593 8459
+ 586 8486
= 8487 728
= 8486 1
+ 524 8449
+ 517 8490
+ 593 8458
+ 524 8492
= 8493 735
= 8492 1
+ 524 8448
+ 520 8496
+ 593 8457
+ 589 8498
= 8499 756
= 8498 1
+ 524 8447
+ 522 8502
+ 593 8456
+ 591 8504
= 8505 770
+ 593 777
+ 592 784
= 8507 8508
spec 5409 523 5410
spec 8509 555 8510
refl 8503
law 8512
subst 8506 8502 6939 8511 8513
+ 593 770
+ 591 784
= 8515 8516
spec 5409 522 5410
spec 8517 8447 8518
subst 8501 8503 6940 8514 8519
refl 8497
law 8521
subst 8500 8496 6940 8520 8522
+ 593 756
+ 589 784
= 8524 8525
spec 5409 520 5410
spec 8526 8448 8527
subst 8495 8497 8347 8523 8528
refl 8491
law 8530
subst 8494 8490 8347 8529 8531
+ 593 735
+ 524 784
= 8533 8534
spec 5409 517 5410
spec 8535 8449 8536
subst 8489 8491 8348 8532 8537
refl 8485
law 8539
subst 8488 8484 8348 8538 8540
+ 593 728
+ 586 784
= 8542 8543
spec 5409 516 5410
spec 8544 8450 8545
subst 8483 8485 8349 8541 8546
refl 8479
law 8548
subst 8482 8478 8349 8547 8549
+ 593 707
+ 520 784
= 8551 8552
spec 5409 513 5410
spec 8553 8451 8554
subst 8477 8479 8350 8550 8555
refl 8473
law 8557
subst 8476 8472 8350 8556 8558
+ 593 693
+ 581 784
= 8560 8561
spec 5409 510 5410
spec 8562 8452 8563
subst 8471 8473 8351 8559 8564
refl 8467
law 8566
subst 8470 8466 8351 8565 8567
+ 593 686
+ 580 784
= 8569 8570
spec 5409 508 5410
spec 8571 8453 8572
subst 8465 8467 8352 8568 8573
+ 555 3748
+ 524 8575
+ 579 8042
+ 593 8577
= 8578 784
= 8577 1
+ 523 554
+ 522 8581
+ 520 8582
+ 517 8583
+ 516 8584
+ 513 8585
+ 510 8586
+ 508 8587
+ 308 8588
+ 592 578
+ 591 8590
+ 589 8591
+ 524 8592
+ 586 8593
+ 520 8594
+ 581 8595
+ 580 8596
+ 363 8597
= 8598 1
+ 308 8587
+ 508 8600
+ 363 8596
+ 580 8602
= 8603 686
= 8602 1
+ 308 8586
+ 510 8606
+ 363 8595
+ 581 8608
= 8609 693
= 8608 1
+ 308 8585
+ 513 8612
+ 363 8594
+ 520 8614
= 8615 707
= 8614 1
+ 308 8584
+ 516 8618
+ 363 8593
+ 586 8620
= 8621 728
= 8620 1
+ 308 8583
+ 517 8624
+ 363 8592
+ 524 8626
= 8627 735
= 8626 1
+ 308 8582
+ 520 8630
+ 363 8591
+ 589 8632
= 8633 756
= 8632 1
+ 308 8581
+ 522 8636
+ 363 8590
+ 591 8638
= 8639 770
spec 814 554 815
refl 8637
law 8642
subst 8640 8636 8447 8641 8643
spec 823 8581 824
subst 8635 8637 8448 8644 8645
refl 8631
law 8647
subst 8634 8630 8448 8646 8648
spec 841 8582 842
subst 8629 8631 8449 8649 8650
refl 8625
law 8652
subst 8628 8624 8449 8651 8653
spec 868 8583 869
subst 8623 8625 8450 8654 8655
refl 8619
law 8657
subst 8622 8618 8450 8656 8658
spec 877 8584 878
subst 8617 8619 8451 8659 8660
refl 8613
law 8662
subst 8616 8612 8451 8661 8663
spec 904 8585 905
subst 8611 8613 8452 8664 8665
refl 8607
law 8667
subst 8610 8606 8452 8666 8668
spec 922 8586 923
subst 8605 8607 8453 8669 8670
refl 8601
law 8672
subst 8604 8600 8453 8671 8673
spec 931 8587 932
subst 8599 8601 8454 8674 8675
+ 554 3748
+ 308 8677
+ 578 8042
+ 363 8679
= 8680 788
= 8679 1
+ 523 553
+ 522 8683
+ 520 8684
+ 517 8685
+ 516 8686
+ 513 8687
+ 510 8688
+ 508 8689
+ 309 8690
+ 592 577
+ 591 8692
+ 589 8693
+ 524 8694
+ 586 8695
+ 520 8696
+ 581 8697
+ 580 8698
+ 364 8699
= 8700 1
+ 309 8689
+ 508 8702
+ 364 8698
+ 580 8704
= 8705 686
= 8704 1
+ 309 8688
+ 510 8708
+ 364 8697
+ 581 8710
= 8711 693
= 8710 1
+ 309 8687
+ 513 8714
+ 364 8696
+ 520 8716
= 8717 707
= 8716 1
+ 309 8686
+ 516 8720
+ 364 8695
+ 586 8722
= 8723 728
= 8722 1
+ 309 8685
+ 517 8726
+ 364 8694
+ 524 8728
= 8729 735
= 8728 1
+ 309 8684
+ 520 8732
+ 364 8693
+ 589 8734
= 8735 756
= 8734 1
+ 309 8683
+ 522 8738
+ 364 8692
+ 591 8740
= 8741 770
spec 1143 553 1144
refl 8739
law 8744
subst 8742 8738 8581 8743 8745
spec 1152 8683 1153
subst 8737 8739 8582 8746 8747
refl 8733
law 8749
subst 8736 8732 8582 8748 8750
spec 1170 8684 1171
subst 8731 8733 8583 8751 8752
refl 8727
law 8754
subst 8730 8726 8583 8753 8755
spec 1197 8685 1198
subst 8725 8727 8584 8756 8757
refl 8721
law 8759
subst 8724 8720 8584 8758 8760
spec 1206 8686 1207
subst 8719 8721 8585 8761 8762
refl 8715
law 8764
subst 8718 8714 8585 8763 8765
spec 1233 8687 1234
subst 8713 8715 8586 8766 8767
refl 8709
law 8769
subst 8712 8708 8586 8768 8770
spec 1251 8688 1252
subst 8707 8709 8587 8771 8772
refl 8703
law 8774
subst 8706 8702 8587 8773 8775
spec 1260 8689 1261
subst 8701 8703 8588 8776 8777
+ 553 3748
+ 309 8779
+ 577 8042
+ 364 8781
= 8782 1117
= 8781 1
+ 523 311
+ 522 8785
+ 520 8786
+ 517 8787
+ 516 8788
+ 513 8789
+ 510 8790
+ 508 8791
+ 312 8792
+ 592 366
+ 591 8794
+ 589 8795
+ 524 8796
+ 586 8797
+ 520 8798
+ 581 8799
+ 580 8800
+ 311 8801
= 8802 1
+ 312 8791
+ 508 8804
+ 311 8800
+ 580 8806
= 8807 686
= 8806 1
+ 312 8790
+ 510 8810
+ 311 8799
+ 581 8812
= 8813 693
= 8812 1
+ 312 8789
+ 513 8816
+ 311 8798
+ 520 8818
= 8819 707
= 8818 1
+ 312 8788
+ 516 8822
+ 311 8797
+ 586 8824
= 8825 728
= 8824 1
+ 312 8787
+ 517 8828
+ 311 8796
+ 524 8830
= 8831 735
= 8830 1
+ 312 8786
+ 520 8834
+ 311 8795
+ 589 8836
= 8837 756
= 8836 1
+ 312 8785
+ 522 8840
+ 311 8794
+ 591 8842
= 8843 770
spec 1489 311 1490
refl 8841
law 8846
subst 8844 8840 8683 8845 8847
spec 1498 8785 1499
subst 8839 8841 8684 8848 8849
refl 8835
law 8851
subst 8838 8834 8684 8850 8852
spec 1516 8786 1517
subst 8833 8835 8685 8853 8854
refl 8829
law 8856
subst 8832 8828 8685 8855 8857
spec 1543 8787 1544
subst 8827 8829 8686 8858 8859
refl 8823
law 8861
subst 8826 8822 8686 8860 8862
spec 1552 8788 1553
subst 8821 8823 8687 8863 8864
refl 8817
law 8866
subst 8820 8816 8687 8865 8867
spec 1579 8789 1580
subst 8815 8817 8688 8868 8869
refl 8811
law 8871
subst 8814 8810 8688 8870 8872
spec 1597 8790 1598
subst 8809 8811 8689 8873 8874
refl 8805
law 8876
subst 8808 8804 8689 8875 8877
spec 1606 8791 1607
subst 8803 8805 8690 8878 8879
+ 311 3748
+ 312 8881
+ 366 8042
+ 311 8883
= 8884 1455
= 8883 1
+ 311 3747
+ 508 8887
+ 366 8041
+ 580 8889
= 8890 686
= 8889 1
+ 311 3746
+ 510 8893
+ 366 8040
+ 581 8895
= 8896 693
= 8895 1
+ 311 3745
+ 513 8899
+ 366 8039
+ 520 8901
= 8902 707
= 8901 1
+ 311 3744
+ 516 8905
+ 366 3788
+ 586 8907
= 8908 728
= 8907 1
+ 311 3743
+ 517 8911
+ 366 3787
+ 524 8913
= 8914 735
= 8913 1
+ 311 3742
+ 520 8917
+ 366 3786
+ 589 8919
= 8920 756
= 8919 1
+ 311 523
+ 522 8923
+ 366 592
+ 591 8925
= 8926 770
spec 1770 523 1771
refl 8924
law 8929
subst 8927 8923 8785 8928 8930
spec 1830 523 1831
subst 8922 8924 8786 8931 8932
refl 8918
law 8934
subst 8921 8917 8786 8933 8935
spec 1848 3742 1849
subst 8916 8918 8787 8936 8937
refl 8912
law 8939
subst 8915 8911 8787 8938 8940
spec 1875 3743 1876
subst 8910 8912 8788 8941 8942
refl 8906
law 8944
subst 8909 8905 8788 8943 8945
spec 1884 3744 1885
subst 8904 8906 8789 8946 8947
refl 8900
law 8949
subst 8903 8899 8789 8948 8950
spec 1911 3745 1912
subst 8898 8900 8790 8951 8952
refl 8894
law 8954
subst 8897 8893 8790 8953 8955
spec 1929 3746 1930
subst 8892 8894 8791 8956 8957
refl 8888
law 8959
subst 8891 8887 8791 8958 8960
spec 1938 3747 1939
subst 8886 8888 8792 8961 8962
refl 8882
law 8964
subst 8885 8881 8792 8963 8965
spec 1971 3748 1977
subst 8784 8882 8793 8966 8967
subst 8784 8793 8690 8880 8968
refl 8780
law 8970
subst 8783 8779 8690 8969 8971
spec 1986 3748 1992
subst 8682 8780 8691 8972 8973
subst 8682 8691 8588 8778 8974
refl 8678
law 8976
subst 8681 8677 8588 8975 8977
spec 2001 3748 2007
subst 8580 8678 8589 8978 8979
subst 8580 8589 8454 8676 8980
refl 8576
law 8982
subst 8579 8575 8454 8981 8983
+ 6957 1
+ 593 1999
= 8985 8986
+ 5404 5
+ 8988 1
= 8989 5405
all 8990
spec 23 524 329
spec 8991 555 8992
spec 8987 3748 8993
subst 8446 8576 8455 8984 8994
subst 8446 8455 8352 8574 8995
refl 8442
law 8997
subst 8445 8441 8352 8996 8998
+ 8032 1
+ 590 8985
= 9000 9001
spec 5009 6938 5010
spec 9002 3748 9003
subst 8346 8442 8353 8999 9004
subst 8346 8353 8268 8440 9005
refl 8342
law 9007
subst 8345 8341 8268 9006 9008
+ 8033 1
+ 588 9000
= 9010 9011
spec 5023 8024 5024
spec 9012 3748 9013
subst 8263 8342 8269 9009 9014
subst 8263 8269 8185 8340 9015
refl 8259
law 9017
subst 8262 8258 8185 9016 9018
+ 8034 1
+ 587 9010
= 9020 9021
spec 5037 8025 5038
spec 9022 3748 9023
subst 8180 8259 8186 9019 9024
subst 8180 8186 8134 8257 9025
refl 8176
law 9027
subst 8179 8175 8134 9026 9028
+ 8035 1
+ 585 9020
= 9030 9031
spec 5051 8026 5052
spec 9032 3748 9033
subst 8131 8176 8135 9029 9034
subst 8131 8135 8085 8174 9035
refl 8127
law 9037
subst 8130 8126 8085 9036 9038
+ 8036 1
+ 584 9030
= 9040 9041
spec 5065 8027 5066
spec 9042 3748 9043
subst 8082 8127 8086 9039 9044
subst 8082 8086 8052 8125 9045
refl 8078
law 9047
subst 8081 8077 8052 9046 9048
+ 8037 1
+ 583 9040
= 9050 9051
spec 5079 8028 5080
spec 9052 3748 9053
subst 8050 8078 8053 9049 9054
subst 8050 8053 6952 8076 9055
refl 8046
law 9057
subst 8049 8045 6952 9056 9058
+ 8038 1
+ 516 9050
= 9060 9061
spec 5093 8029 5094
spec 9062 3748 9063
subst 8044 8046 6953 9059 9064
+ 8030 410
+ 8038 480
= 9067 9060
= 480 1
+ 3748 0
add0 3748
law 9071
+ 3748 409
+ 8042 479
+ 8042 1
= 9074 9075
= 479 1
* 2031 0
mul0 2031
law 9079
= 479 3752
refl 409
law 9082
subst 9081 346 2031 5699 9083
subst 9077 9078 0 9080 9084
refl 9073
law 9086
subst 9076 409 0 9085 9087
+ 1 479
= 480 9089
= 473 1
* 3748 51
* 8042 51
= 9093 1
* 508 51
* 3747 51
+ 9095 9096
* 580 51
* 8041 51
+ 9098 9099
= 9100 1
+ 508 9096
+ 580 9099
= 9103 686
= 9099 1
* 510 51
* 3746 51
+ 9106 9107
* 581 51
* 8040 51
+ 9109 9110
= 9111 1
+ 510 9107
+ 581 9110
= 9114 693
= 9110 1
* 513 51
* 3745 51
+ 9117 9118
* 520 51
* 8039 51
+ 9120 9121
= 9122 1
+ 513 9118
+ 520 9121
= 9125 707
= 9121 1
* 3744 51
+ 4570 9128
* 586 51
* 3788 51
+ 9130 9131
= 9132 1
+ 516 9128
+ 586 9131
= 9135 728
= 9131 1
* 517 51
* 3743 51
+ 9138 9139
* 3787 51
+ 4634 9141
= 9142 1
+ 517 9139
+ 524 9141
= 9145 735
= 9141 1
* 3742 51
+ 9120 9148
* 589 51
* 3786 51
+ 9150 9151
= 9152 1
+ 520 9148
+ 589 9151
= 9155 756
= 9151 1
* 522 51
* 523 51
+ 9158 9159
* 591 51
* 592 51
+ 9161 9162
= 9163 1
+ 522 9159
+ 591 9162
= 9166 770
spec 53 523 329
refl 9165
law 9169
subst 9167 9159 523 9168 9170
+ 1 9162
= 9163 9172
spec 53 522 329
refl 9160
law 9175
subst 9173 9158 522 9174 9176
subst 9164 9165 3742 9171 9177
* 3786 1
* 591 1
* 592 1
+ 9180 9181
= 9179 9182
* 3631 1
* 2657 1
+ 9185 59
= 9184 9186
all 9187
spec 80 522 329
spec 9188 523 9189
spec 9183 51 9190
subst 9157 9160 3742 9178 9191
refl 9154
law 9193
subst 9156 9148 3742 9192 9194
+ 1 9151
= 9152 9196
spec 53 520 329
refl 9149
law 9199
subst 9197 9120 520 9198 9200
subst 9153 9154 3743 9195 9201
* 3787 1
* 589 1
+ 9204 9179
= 9203 9205
* 3646 1
* 2511 1
+ 9208 59
= 9207 9209
all 9210
spec 80 520 329
spec 9211 3742 9212
spec 9206 51 9213
subst 9147 9149 3743 9202 9214
refl 9144
law 9216
subst 9146 9139 3743 9215 9217
+ 1 9141
= 9142 9219
spec 53 517 329
refl 9140
law 9222
subst 9220 9138 517 9221 9223
subst 9143 9144 3744 9218 9224
* 3788 1
* 524 1
+ 9227 9203
= 9226 9228
* 3661 1
+ 4656 59
= 9230 9231
all 9232
spec 80 517 329
spec 9233 3743 9234
spec 9229 51 9235
subst 9137 9140 3744 9225 9236
refl 9134
law 9238
subst 9136 9128 3744 9237 9239
+ 1 9131
= 9132 9241
spec 53 516 329
refl 9129
law 9244
subst 9242 4570 516 9243 9245
subst 9133 9134 3745 9240 9246
* 8039 1
+ 4811 9226
= 9248 9249
* 3676 1
* 2283 1
+ 9252 59
= 9251 9253
all 9254
spec 80 516 329
spec 9255 3744 9256
spec 9250 51 9257
subst 9127 9129 3745 9247 9258
refl 9124
law 9260
subst 9126 9118 3745 9259 9261
+ 1 9121
= 9122 9263
spec 53 513 329
refl 9119
law 9266
subst 9264 9117 513 9265 9267
subst 9123 9124 3746 9262 9268
* 8040 1
* 520 1
+ 9271 9248
= 9270 9272
* 3691 1
+ 9204 59
= 9274 9275
all 9276
spec 80 513 329
spec 9277 3745 9278
spec 9273 51 9279
subst 9116 9119 3746 9269 9280
refl 9113
law 9282
subst 9115 9107 3746 9281 9283
+ 1 9110
= 9111 9285
spec 53 510 329
refl 9108
law 9288
subst 9286 9106 510 9287 9289
subst 9112 9113 3747 9284 9290
* 8041 1
* 581 1
+ 9293 9270
= 9292 9294
* 3706 1
* 2131 1
+ 9297 59
= 9296 9298
all 9299
spec 80 510 329
spec 9300 3746 9301
spec 9295 51 9302
subst 9105 9108 3747 9291 9303
refl 9102
law 9305
subst 9104 9096 3747 9304 9306
+ 1 9099
= 9100 9308
spec 53 508 329
refl 9097
law 9311
subst 9309 9095 508 9310 9312
subst 9101 9102 3748 9307 9313
* 8042 1
* 580 1
+ 9316 9292
= 9315 9317
* 3721 1
* 2075 1
+ 9320 59
= 9319 9321
all 9322
spec 80 508 329
spec 9323 3747 9324
spec 9318 51 9325
subst 9094 9097 3748 9314 9326
= 473 52
refl 408
law 9329
subst 9328 349 3748 4533 9330
subst 9091 9092 3748 9327 9331
refl 410
law 9333
subst 9090 408 3748 9332 9334
subst 9069 9073 9070 9088 9335
subst 9069 9070 3748 9072 9336
refl 9066
law 9338
subst 9068 410 3748 9337 9339
+ 1 480
= 481 9341
= 461 1
+ 524 310
+ 521 9344
+ 519 9345
+ 518 9346
+ 515 553
+ 514 9348
+ 512 9349
+ 506 9350
+ 9347 9351
+ 593 365
+ 590 9353
+ 588 9354
+ 587 9355
+ 585 577
+ 584 9357
+ 583 9358
+ 516 9359
+ 9356 9360
= 9361 1
+ 515 8025
+ 514 9363
+ 512 9364
+ 506 9365
+ 518 9366
+ 585 8033
+ 584 9368
+ 583 9369
+ 516 9370
+ 587 9371
= 9372 1
+ 518 9365
+ 506 9374
+ 587 9370
+ 516 9376
= 9377 679
= 9376 1
+ 518 9364
+ 512 9380
+ 587 9369
+ 583 9382
= 9383 700
= 9382 1
+ 518 9363
+ 514 9386
+ 587 9368
+ 584 9388
= 9389 714
+ 587 721
+ 585 742
= 9391 9392
spec 4952 515 4953
spec 9393 8025 9394
refl 9387
law 9396
subst 9390 9386 8027 9395 9397
+ 587 714
+ 584 742
= 9399 9400
spec 4952 514 4953
spec 9401 9363 9402
subst 9385 9387 8028 9398 9403
refl 9381
law 9405
subst 9384 9380 8028 9404 9406
+ 587 700
+ 583 742
= 9408 9409
spec 4952 512 4953
spec 9410 9364 9411
subst 9379 9381 8029 9407 9412
refl 9375
law 9414
subst 9378 9374 8029 9413 9415
+ 587 679
+ 516 742
= 9417 9418
spec 4952 506 4953
spec 9419 9365 9420
subst 9373 9375 8030 9416 9421
+ 9346 9351
+ 518 9423
+ 9355 9360
+ 587 9425
= 9426 742
= 9425 1
+ 515 8024
+ 514 9429
+ 512 9430
+ 506 9431
+ 519 9432
+ 585 8032
+ 584 9434
+ 583 9435
+ 516 9436
+ 588 9437
= 9438 1
+ 519 9431
+ 506 9440
+ 588 9436
+ 516 9442
= 9443 679
= 9442 1
+ 519 9430
+ 512 9446
+ 588 9435
+ 583 9448
= 9449 700
= 9448 1
+ 519 9429
+ 514 9452
+ 588 9434
+ 584 9454
= 9455 714
+ 588 721
+ 585 749
= 9457 9458
spec 4971 515 4972
spec 9459 8024 9460
refl 9453
law 9462
subst 9456 9452 9363 9461 9463
spec 5361 9429 5362
subst 9451 9453 9364 9464 9465
refl 9447
law 9467
subst 9450 9446 9364 9466 9468
+ 588 700
+ 583 749
= 9470 9471
spec 4971 512 4972
spec 9472 9430 9473
subst 9445 9447 9365 9469 9474
refl 9441
law 9476
subst 9444 9440 9365 9475 9477
spec 5370 9431 5371
subst 9439 9441 9366 9478 9479
+ 9345 9351
+ 519 9481
+ 9354 9360
+ 588 9483
= 9484 749
= 9483 1
+ 515 6938
+ 514 9487
+ 512 9488
+ 506 9489
+ 521 9490
+ 585 6957
+ 584 9492
+ 583 9493
+ 516 9494
+ 590 9495
= 9496 1
+ 521 9489
+ 506 9498
+ 590 9494
+ 516 9500
= 9501 679
= 9500 1
+ 521 9488
+ 512 9504
+ 590 9493
+ 583 9506
= 9507 700
= 9506 1
+ 521 9487
+ 514 9510
+ 590 9492
+ 584 9512
= 9513 714
+ 590 721
+ 585 763
= 9515 9516
spec 4990 515 4991
spec 9517 6938 9518
refl 9511
law 9520
subst 9514 9510 9429 9519 9521
+ 590 714
+ 584 763
= 9523 9524
spec 4990 514 4991
spec 9525 9487 9526
subst 9509 9511 9430 9522 9527
refl 9505
law 9529
subst 9508 9504 9430 9528 9530
+ 590 700
+ 583 763
= 9532 9533
spec 4990 512 4991
spec 9534 9488 9535
subst 9503 9505 9431 9531 9536
refl 9499
law 9538
subst 9502 9498 9431 9537 9539
+ 590 679
+ 516 763
= 9541 9542
spec 4990 506 4991
spec 9543 9489 9544
subst 9497 9499 9432 9540 9545
+ 9344 9351
+ 521 9547
+ 9353 9360
+ 590 9549
= 9550 763
= 9549 1
+ 515 555
+ 514 9553
+ 512 9554
+ 506 9555
+ 524 9556
+ 585 579
+ 584 9558
+ 583 9559
+ 516 9560
+ 593 9561
= 9562 1
+ 524 9555
+ 506 9564
+ 593 9560
+ 516 9566
= 9567 679
= 9566 1
+ 524 9554
+ 512 9570
+ 593 9559
+ 583 9572
= 9573 700
= 9572 1
+ 524 9553
+ 514 9576
+ 593 9558
+ 584 9578
= 9579 714
+ 593 721
+ 585 784
= 9581 9582
spec 5409 515 5410
spec 9583 555 9584
refl 9577
law 9586
subst 9580 9576 9487 9585 9587
spec 5419 9553 5420
subst 9575 9577 9488 9588 9589
refl 9571
law 9591
subst 9574 9570 9488 9590 9592
+ 593 700
+ 583 784
= 9594 9595
spec 5409 512 5410
spec 9596 9554 9597
subst 9569 9571 9489 9593 9598
refl 9565
law 9600
subst 9568 9564 9489 9599 9601
spec 5428 9555 5429
subst 9563 9565 9490 9602 9603
+ 310 9351
+ 524 9605
+ 365 9360
+ 593 9607
= 9608 784
= 9607 1
+ 515 554
+ 514 9611
+ 512 9612
+ 506 9613
+ 308 9614
+ 585 578
+ 584 9616
+ 583 9617
+ 516 9618
+ 363 9619
= 9620 1
+ 308 9613
+ 506 9622
+ 363 9618
+ 516 9624
= 9625 679
= 9624 1
+ 308 9612
+ 512 9628
+ 363 9617
+ 583 9630
= 9631 700
= 9630 1
+ 308 9611
+ 514 9634
+ 363 9616
+ 584 9636
= 9637 714
spec 886 554 887
refl 9635
law 9640
subst 9638 9634 9553 9639 9641
spec 895 9611 896
subst 9633 9635 9554 9642 9643
refl 9629
law 9645
subst 9632 9628 9554 9644 9646
spec 913 9612 914
subst 9627 9629 9555 9647 9648
refl 9623
law 9650
subst 9626 9622 9555 9649 9651
spec 940 9613 941
subst 9621 9623 9556 9652 9653
+ 309 9351
+ 308 9655
+ 364 9360
+ 363 9657
= 9658 788
= 9657 1
+ 309 9350
+ 506 9661
+ 364 9359
+ 516 9663
= 9664 679
= 9663 1
+ 309 9349
+ 512 9667
+ 364 9358
+ 583 9669
= 9670 700
= 9669 1
+ 309 9348
+ 514 9673
+ 364 9357
+ 584 9675
= 9676 714
spec 1215 553 1216
refl 9674
law 9679
subst 9677 9673 9611 9678 9680
spec 1224 9348 1225
subst 9672 9674 9612 9681 9682
refl 9668
law 9684
subst 9671 9667 9612 9683 9685
spec 1242 9349 1243
subst 9666 9668 9613 9686 9687
refl 9662
law 9689
subst 9665 9661 9613 9688 9690
spec 1269 9350 1270
subst 9660 9662 9614 9691 9692
refl 9656
law 9694
subst 9659 9655 9614 9693 9695
spec 6921 9351 6922
subst 9610 9656 9615 9696 9697
subst 9610 9615 9556 9654 9698
refl 9606
law 9700
subst 9609 9605 9556 9699 9701
+ 9353 1
+ 593 6919
= 9703 9704
spec 8991 310 8992
spec 9705 9351 9706
subst 9552 9606 9557 9702 9707
subst 9552 9557 9490 9604 9708
refl 9548
law 9710
subst 9551 9547 9490 9709 9711
+ 9354 1
+ 590 9703
= 9713 9714
spec 5009 9344 5010
spec 9715 9351 9716
subst 9486 9548 9491 9712 9717
subst 9486 9491 9432 9546 9718
refl 9482
law 9720
subst 9485 9481 9432 9719 9721
+ 9355 1
+ 588 9713
= 9723 9724
spec 5023 9345 5024
spec 9725 9351 9726
subst 9428 9482 9433 9722 9727
subst 9428 9433 9366 9480 9728
refl 9424
law 9730
subst 9427 9423 9366 9729 9731
+ 9356 1
+ 587 9723
= 9733 9734
spec 5037 9346 5038
spec 9735 9351 9736
subst 9362 9424 9367 9732 9737
subst 9362 9367 8030 9422 9738
+ 9347 406
+ 9356 460
= 9741 9733
= 460 1
+ 515 312
+ 506 9744
+ 514 311
+ 512 9746
+ 9745 9747
+ 585 311
+ 516 9749
+ 584 366
+ 583 9751
+ 9750 9752
= 9753 1
+ 9744 9747
+ 506 9755
+ 9749 9752
+ 516 9757
= 9758 679
= 9757 1
+ 514 553
+ 512 9761
+ 515 9762
+ 584 577
+ 583 9764
+ 585 9765
= 9766 1
+ 515 9761
+ 512 9768
+ 585 9764
+ 583 9770
= 9771 700
spec 5313 553 5314
refl 9769
law 9774
subst 9772 9768 9349 9773 9775
+ 585 700
+ 583 721
= 9777 9778
spec 4933 512 4934
spec 9779 9761 9780
subst 9767 9769 9350 9776 9781
+ 312 9747
+ 515 9783
+ 311 9752
+ 585 9785
= 9786 721
= 9785 1
+ 312 9746
+ 512 9789
+ 311 9751
+ 583 9791
= 9792 700
spec 1570 311 1571
refl 9790
law 9795
subst 9793 9789 9761 9794 9796
spec 1588 9746 1589
subst 9788 9790 9762 9797 9798
refl 9784
law 9800
subst 9787 9783 9762 9799 9801
+ 9749 1
= 9803 1560
spec 5051 312 5052
spec 9804 9747 9805
subst 9760 9784 9763 9802 9806
subst 9760 9763 9350 9782 9807
refl 9756
law 9809
subst 9759 9755 9350 9808 9810
+ 9750 1
+ 516 9803
= 9812 9813
spec 5093 9744 5094
spec 9814 9747 9815
subst 9754 9756 9351 9811 9816
+ 9745 405
+ 9750 459
= 9819 9812
= 459 1
* 6395 299
* 6400 295
= 9823 1
* 6392 299
* 6394 299
+ 9825 9826
* 6397 295
* 6399 295
+ 9828 9829
= 9830 1
+ 512 9826
+ 583 9829
= 9833 700
= 9829 1
* 6393 299
+ 9836 311
* 6398 295
+ 9838 366
= 9839 1769
spec 6421 299 6422
refl 9837
law 9842
subst 9840 9836 514 9841 9843
spec 6430 299 6439
subst 9835 9837 9746 9844 9845
refl 9832
law 9847
subst 9834 9826 9746 9846 9848
+ 1 9829
= 9830 9850
spec 6449 299 6450
refl 9827
law 9853
subst 9851 9825 512 9852 9854
subst 9831 9832 9747 9849 9855
spec 6458 299 6467
subst 9824 9827 9747 9856 9857
= 459 4003
refl 405
law 9860
subst 9859 388 6395 6528 9861
subst 9821 9822 9747 9858 9862
refl 9818
law 9864
subst 9820 405 9747 9863 9865
+ 1 459
= 460 9867
= 454 1
* 6243 302
* 6247 299
= 9871 1
* 6240 302
* 6242 302
+ 9873 9874
* 6246 299
+ 6261 9876
= 9877 1
+ 506 9874
+ 516 9876
= 9880 679
= 9876 1
* 6241 302
+ 9883 312
* 6245 299
+ 9885 311
+ 1 311
= 9886 9887
spec 6270 302 6271
refl 9884
law 9890
subst 9888 9883 515 9889 9891
spec 6279 302 6288
subst 9882 9884 9744 9892 9893
refl 9879
law 9895
subst 9881 9874 9744 9894 9896
+ 1 9876
= 9877 9898
spec 6299 302 6300
refl 9875
law 9901
subst 9899 9873 506 9900 9902
subst 9878 9879 9745 9897 9903
spec 6308 302 6315
subst 9872 9875 9745 9904 9905
= 454 4034
refl 404
law 9908
subst 9907 393 6243 6381 9909
subst 9869 9870 9745 9906 9910
refl 406
law 9912
subst 9868 404 9745 9911 9913
subst 9743 9818 9748 9866 9914
subst 9743 9748 9351 9817 9915
refl 9740
law 9917
subst 9742 406 9351 9916 9918
+ 1 460
= 461 9920
= 450 1
+ 524 309
+ 519 9923
+ 521 308
+ 518 9925
+ 9924 9926
+ 593 364
+ 588 9928
+ 590 363
+ 587 9930
+ 9929 9931
= 9932 1
+ 518 9345
+ 519 9934
spec 5353 9345 5354
+ 9923 9926
+ 519 9937
+ 9928 9931
+ 588 9939
= 9940 749
= 9939 1
+ 521 310
+ 518 9943
+ 524 9944
+ 590 365
+ 587 9946
+ 593 9947
= 9948 1
+ 524 9943
+ 518 9950
+ 593 9946
+ 587 9952
= 9953 742
+ 593 763
= 9955 5005
spec 5409 521 5410
spec 9956 310 9957
refl 9951
law 9959
subst 9954 9950 9345 9958 9960
spec 5403 9943 5411
subst 9949 9951 9934 9961 9962
+ 309 9926
+ 524 9964
+ 364 9931
+ 593 9966
= 9967 784
= 9966 1
+ 309 9925
+ 518 9970
+ 364 9930
+ 587 9972
= 9973 742
= 9972 1
+ 309 308
+ 521 9976
+ 364 363
+ 590 9978
= 9979 763
+ 1 364
= 1117 9981
spec 15 309 329
spec 9982 308 9983
refl 9977
law 9985
subst 9980 9976 310 9984 9986
spec 1161 308 1162
subst 9975 9977 9943 9987 9988
refl 9971
law 9990
subst 9974 9970 9943 9989 9991
spec 1188 9925 1189
subst 9969 9971 9944 9992 9993
refl 9965
law 9995
subst 9968 9964 9944 9994 9996
+ 9928 1
= 9998 1133
spec 8991 309 8992
spec 9999 9926 10000
subst 9942 9965 9945 9997 10001
subst 9942 9945 9934 9963 10002
refl 9938
law 10004
subst 9941 9937 9934 10003 10005
+ 9929 1
+ 588 9998
= 10007 10008
spec 5023 9923 5024
spec 10009 9926 10010
subst 9933 9938 9935 10006 10011
subst 9933 9935 9347 9936 10012
+ 9924 402
+ 9929 449
= 10015 10007
= 449 1
* 6775 294
* 6778 291
= 10019 1
* 6774 294
+ 5490 10021
* 6777 291
+ 5493 10023
= 10024 1
+ 518 10021
+ 587 10023
= 10027 742
= 10023 1
* 292 294
+ 5491 10030
* 354 291
+ 5494 10032
= 10033 1
+ 521 10030
+ 590 10032
= 10036 763
spec 6799 294 6800
refl 10035
law 10039
subst 10037 10030 308 10038 10040
+ 1 10032
= 10033 10042
refl 10031
law 10044
subst 10043 5491 521 5508 10045
subst 10034 10035 9925 10041 10046
spec 6813 294 6821
subst 10029 10031 9925 10047 10048
refl 10026
law 10050
subst 10028 10021 9925 10049 10051
+ 1 10023
= 10024 10053
refl 10022
law 10055
subst 10054 5490 518 5522 10056
subst 10025 10026 9926 10052 10057
spec 6835 294 6836
subst 10020 10022 9926 10058 10059
= 449 4152
refl 402
law 10062
subst 10061 377 6775 6894 10063
subst 10017 10018 9926 10060 10064
refl 10014
law 10066
subst 10016 402 9926 10065 10067
+ 1 449
= 450 10069
= 444 1
* 6648 291
* 6651 298
= 10073 1
* 6647 291
+ 5604 10075
* 6650 298
+ 5606 10077
= 10078 1
+ 519 10075
+ 588 10077
= 10081 749
= 10077 1
+ 3989 3998
* 292 298
+ 5607 10085
= 10086 1
+ 524 3998
+ 593 10085
= 10089 784
spec 6672 291 6673
refl 10088
law 10092
subst 10090 3998 309 10091 10093
+ 1 10085
= 10086 10095
refl 10084
law 10097
subst 10096 3989 524 5620 10098
subst 10087 10088 9923 10094 10099
spec 6686 291 6694
subst 10083 10084 9923 10100 10101
refl 10080
law 10103
subst 10082 10075 9923 10102 10104
+ 1 10077
= 10078 10106
refl 10076
law 10108
subst 10107 5604 519 5634 10109
subst 10079 10080 9924 10105 10110
spec 6708 291 6709
subst 10074 10076 9924 10111 10112
= 444 4440
refl 401
law 10115
subst 10114 382 6648 6763 10116
subst 10071 10072 9924 10113 10117
refl 403
law 10119
subst 10070 401 9924 10118 10120
subst 9922 10014 9927 10068 10121
subst 9922 9927 9347 10013 10122
refl 407
law 10124
subst 9921 403 9347 10123 10125
subst 9343 9740 9352 9919 10126
subst 9343 9352 8030 9739 10127
refl 411
law 10129
subst 9342 407 8030 10128 10130
subst 8023 9066 8031 9340 10131
subst 8023 8031 6953 9065 10132
refl 8020
law 10134
subst 8022 411 6953 10133 10135
+ 1 481
= 482 10137
= 416 1
+ 51 557
+ 10140 1
+ 51 595
+ 10142 5
= 10143 1
+ 557 1
+ 51 10145
+ 595 5
+ 51 10147
= 10148 666
= 10147 1
+ 1 556
+ 296 10151
spec 3056 556 3057
+ 556 1
+ 296 10154
+ 594 5
+ 293 10156
= 10157 786
= 10156 1
+ 1 304
+ 293 10160
spec 2983 304 3228
+ 304 1
+ 293 10163
+ 359 5
+ 355 10165
= 10166 1453
= 10165 1
+ 1 303
+ 300 10169
spec 3401 303 3402
+ 303 1
+ 300 10172
+ 358 5
+ 357 10174
= 10175 1767
spec 3475 1 3476
refl 10173
law 10178
subst 10176 10172 10169 10177 10179
spec 3570 1 3576
subst 10168 10173 10170 10180 10181
subst 10168 10170 10160 10171 10182
refl 10164
law 10184
subst 10167 10163 10160 10183 10185
spec 3585 1 3591
subst 10159 10164 10161 10186 10187
subst 10159 10161 10151 10162 10188
refl 10155
law 10190
subst 10158 10154 10151 10189 10191
spec 3600 1 3606
subst 10150 10155 10152 10192 10193
subst 10150 10152 6936 10153 10194
refl 10146
law 10196
subst 10149 10145 6936 10195 10197
+ 10142 1
+ 51 3598
= 10199 10200
spec 5108 557 5109
spec 10201 1 10202
subst 10144 10146 6937 10198 10203
= 416 13
= 361 1
+ 557 51
+ 595 51
= 10208 1
+ 51 556
+ 296 10210
spec 3065 556 3066
+ 556 51
+ 296 10213
+ 594 51
+ 293 10215
= 10216 786
= 10215 1
+ 51 304
+ 293 10219
spec 3236 304 3237
+ 304 51
+ 293 10222
+ 359 51
+ 355 10224
= 10225 1453
= 10224 1
+ 51 303
+ 300 10228
spec 3410 303 3411
+ 303 51
+ 300 10231
+ 358 51
+ 357 10233
= 10234 1767
spec 3475 51 3476
refl 10232
law 10237
subst 10235 10231 10228 10236 10238
spec 3570 51 3576
subst 10227 10232 10229 10239 10240
subst 10227 10229 10219 10230 10241
refl 10223
law 10243
subst 10226 10222 10219 10242 10244
spec 3585 51 3591
subst 10218 10223 10220 10245 10246
subst 10218 10220 10210 10221 10247
refl 10214
law 10249
subst 10217 10213 10210 10248 10250
spec 3600 51 3606
subst 10209 10214 10211 10251 10252
subst 10209 10211 10140 10212 10253
s 557
= 1 10208
+ 557 0
s 10257
+ 595 0
s 10259
= 10260 181
add0 557
law 10262
refl 10258
law 10264
subst 10261 10257 557 10263 10265
addS 557 0
law 10267
subst 10209 10258 10255 10266 10268
refl 10207
law 10270
subst 10256 10207 10255 10269 10271
= 361 181
= 360 1
+ 5715 304
spec 6104 304 6105
+ 1 359
= 360 10277
refl 305
law 10279
subst 10278 297 5715 6604 10280
subst 10274 10275 557 10276 10281
refl 306
law 10283
subst 10273 305 557 10282 10284
subst 10206 10255 10207 10272 10285
subst 10206 10207 10140 10254 10286
refl 307
law 10288
subst 10205 306 10140 10287 10289
subst 10139 10141 6937 10204 10290
refl 413
law 10292
subst 10138 307 6937 10291 10293
subst 483 8020 6954 10136 10294
subst 483 6954 549 8019 10295
subst 483 549 484 6935 10296
subst 483 484 414 504 10297
mp 415 440 10298
intro 10299
+ 52 495
+ 493 10301
+ 473 3752
+ 461 10303
= 10302 10304
= 1 478
subst 10306 346 349 329 5697
+ 4034 491
+ 489 10308
+ 473 495
+ 10309 10310
+ 454 4003
+ 450 10312
+ 10313 10310
= 10311 10314
= 1 458
subst 10316 388 393 329 6526
+ 4440 488
+ 454 491
+ 10318 10319
+ 10320 10310
+ 444 4152
+ 10322 10319
+ 10323 10310
= 10321 10324
= 1 448
subst 10326 377 382 329 6892
+ 401 383
+ 404 394
+ 10328 10329
+ 408 398
+ 10330 10331
refl 10332
law 10333
subst 10325 382 377 10327 10334
subst 10315 393 388 10317 10335
subst 10305 349 346 10307 10336
mp 412 10300 10337
mp 315 373 10338
intro 10339
mp 372 329 10340
intro 10341
gen 10342
mp 352 329 10343
intro 10344
dne 10345
intro 10346
s 294
+ 10348 1
= 10349 291
imp 10350 89
all 10351
imp 10352 89
s 291
+ 10354 1
= 10355 298
imp 10356 89
all 10357
imp 10358 89
s 470
+ 10360 1
= 10361 5
imp 10362 89
all 10363
imp 10364 89
+ 474 6392
s 10366
+ 10367 1
* 5 298
+ 10369 471
= 10368 10370
imp 10371 89
all 10372
imp 10373 89
imp 10365 10374
imp 10359 10375
* 18 302
* 113 301
+ 10377 10378
s 298
+ 10380 1
= 10381 301
imp 10382 89
all 10383
imp 10384 89
* 17 301
+ 10386 10369
s 10387
+ 10388 1
* 5 301
+ 10390 6397
= 10389 10391
imp 10392 89
all 10393
imp 10394 89
imp 174 10395
imp 10385 10396
all 10397
* 113 302
* 18 301
+ 10399 10400
= 246 302
imp 10402 89
all 10403
imp 10404 89
+ 3950 232
s 10406
+ 10407 1
+ 4275 255
= 10408 10409
imp 10410 89
all 10411
imp 10412 89
imp 174 10413
imp 10405 10414
all 10415
all 10416
spec 283 294 329
spec 10417 127 10418
spec 10398 10401 10419
spec 10376 10379 10420
= 7 298
imp 10422 89
all 10423
imp 10424 89
+ 0 127
= 1 294
+ 0 294
= 1 10428
spec 3 127 329
refl 10426
law 10431
subst 10429 10426 127 10430 10432
refl 127
law 10434
subst 10427 127 10426 10433 10435
+ 0 291
s 10437
+ 10438 1
= 10439 5
imp 10440 89
all 10441
imp 10442 89
= 1 291
= 1 10437
spec 3 294 329
refl 10428
law 10447
subst 10445 10428 294 10446 10448
refl 294
law 10450
subst 10444 294 10428 10449 10451
subst 10443 10428 294 10452 329
subst 10425 10426 127 10436 10453
mp 10353 10421 10454
mp 341 10455 329
mp 353 10347 10456
intro 10457
s 302
+ 10459 1
= 10460 299
imp 10461 89
all 10462
imp 10463 89
s 299
+ 10465 1
= 10466 295
imp 10467 89
all 10468
imp 10469 89
s 464
+ 10471 1
= 10472 5
imp 10473 89
all 10474
imp 10475 89
+ 468 3949
s 10477
+ 10478 1
* 5 295
+ 10480 465
= 10479 10481
imp 10482 89
all 10483
imp 10484 89
imp 10476 10485
imp 10470 10486
s 295
+ 10488 1
= 10489 292
imp 10490 89
all 10491
imp 10492 89
* 17 292
+ 10494 10480
s 10495
+ 10496 1
* 5 292
+ 10498 3957
= 10497 10499
imp 10500 89
all 10501
imp 10502 89
imp 174 10503
imp 10493 10504
all 10505
= 246 354
imp 10507 89
all 10508
imp 10509 89
* 17 354
+ 10511 232
s 10512
+ 10513 1
* 5 354
+ 10515 255
= 10514 10516
imp 10517 89
all 10518
imp 10519 89
imp 174 10520
imp 10510 10521
all 10522
all 10523
spec 283 302 329
spec 10524 301 10525
spec 10506 113 10526
spec 10487 18 10527
= 7 295
imp 10529 89
all 10530
imp 10531 89
+ 0 301
= 1 302
+ 0 302
= 1 10535
spec 3 301 329
refl 10533
law 10538
subst 10536 10533 301 10537 10539
refl 301
law 10541
subst 10534 301 10533 10540 10542
+ 0 299
s 10544
+ 10545 1
= 10546 5
imp 10547 89
all 10548
imp 10549 89
= 1 299
= 1 10544
spec 3 302 329
refl 10535
law 10554
subst 10552 10535 302 10553 10555
refl 302
law 10557
subst 10551 302 10535 10556 10558
subst 10550 10535 302 10559 329
subst 10532 10533 301 10543 10560
mp 10464 10528 10561
mp 326 10562 329
mp 341 10458 10563
intro 10564
mp 328 329 10565
intro 329
imp 10485 10476
imp 10470 10568
imp 10503 174
imp 10493 10570
all 10571
imp 10520 174
imp 10510 10573
all 10574
all 10575
spec 289 302 329
spec 10576 301 10577
spec 10572 113 10578
spec 10569 18 10579
mp 10464 10580 10561
mp 341 10581 329
mp 326 10567 10582
intro 10583
imp 10374 10365
imp 10359 10585
imp 10395 174
imp 10385 10587
all 10588
imp 10413 174
imp 10405 10590
all 10591
all 10592
spec 289 294 329
spec 10593 127 10594
spec 10589 10401 10595
spec 10586 10379 10596
mp 10353 10597 10454
mp 353 10598 329
mp 341 10584 10599
intro 10600
+ 477 1
= 10602 472
imp 10603 89
all 10604
imp 10605 89
spec 10604 1 329
+ 402 401
+ 405 404
+ 10608 10609
* 307 51
* 314 0
+ 10611 10612
+ 10610 10613
+ 383 378
+ 394 389
+ 10615 10616
* 314 51
* 307 0
+ 10618 10619
+ 10617 10620
= 10614 10621
+ 346 10621
+ 349 10621
= 10623 10624
+ 478 1
+ 472 1
= 10626 10627
= 478 472
imp 10628 10629
+ 291 112
* 10631 292
+ 294 127
* 10633 295
+ 10632 10634
* 10635 301
* 10633 292
* 10631 295
+ 10637 10638
* 10639 298
+ 10636 10640
s 10641
+ 10642 17
+ 10643 1
= 10644 8
= 10643 5
imp 10645 10646
all 10647
spec 40 346 329
spec 10648 349 10649
spec 10630 10621 10650
mp 10625 10651 329
intro 10652
+ 488 487
+ 491 490
+ 10654 10655
* 368 51
* 416 0
+ 10657 10658
+ 10656 10659
+ 478 10660
= 10661 1
+ 349 10614
+ 472 10660
= 10627 10664
+ 449 444
+ 459 454
+ 10666 10667
* 416 51
* 368 0
+ 10669 10670
+ 10668 10671
= 1 10672
refl 10614
law 10674
subst 10673 10614 10621 329 10675
refl 10624
law 10677
subst 10665 10621 10614 10676 10678
+ 472 10672
= 1 10680
= 10680 1
+ 521 532
+ 519 10683
+ 518 10684
+ 515 10685
+ 514 10686
+ 512 10687
+ 506 10688
+ 1 10689
+ 51 10690
+ 3748 10691
+ 293 7004
+ 593 10693
+ 590 10694
+ 588 10695
+ 587 10696
+ 585 10697
+ 584 10698
+ 583 10699
+ 516 10700
+ 5 10701
+ 51 10702
+ 8042 10703
= 10704 1
+ 506 545
+ 1 10706
+ 51 10707
+ 508 10708
+ 592 10694
+ 591 10710
+ 590 10711
+ 589 10712
+ 588 10713
+ 587 10714
+ 524 10715
+ 586 10716
+ 585 10717
+ 584 10718
+ 520 10719
+ 583 10720
+ 581 10721
+ 516 10722
+ 5 10723
+ 51 10724
+ 580 10725
= 10726 1
+ 508 10707
+ 51 10728
+ 580 10724
+ 51 10730
= 10731 666
= 10730 1
+ 508 10706
+ 1 10734
+ 580 10723
+ 5 10736
= 10737 8
spec 2074 545 2082
refl 10735
law 10740
subst 10738 10734 547 10739 10741
spec 2089 10706 2090
subst 10733 10735 548 10742 10743
refl 10729
law 10745
subst 10732 10728 548 10744 10746
spec 2098 10707 2099
subst 10727 10729 549 10747 10748
+ 3747 10691
+ 508 10750
+ 8041 10703
+ 580 10752
= 10753 686
= 10752 1
+ 506 544
+ 1 10756
+ 51 10757
+ 510 10758
+ 516 10721
+ 5 10760
+ 51 10761
+ 581 10762
= 10763 1
+ 510 10757
+ 51 10765
+ 581 10761
+ 51 10767
= 10768 666
= 10767 1
+ 510 10756
+ 1 10771
+ 581 10760
+ 5 10773
= 10774 8
spec 2130 544 2138
refl 10772
law 10777
subst 10775 10771 10706 10776 10778
spec 2145 10756 2146
subst 10770 10772 10707 10779 10780
refl 10766
law 10782
subst 10769 10765 10707 10781 10783
spec 2154 10757 2155
subst 10764 10766 10708 10784 10785
+ 3746 10691
+ 510 10787
+ 8040 10703
+ 581 10789
= 10790 693
= 10789 1
+ 512 542
+ 506 10793
+ 1 10794
+ 51 10795
+ 513 10796
+ 583 10719
+ 516 10798
+ 5 10799
+ 51 10800
+ 520 10801
= 10802 1
+ 513 10795
+ 51 10804
+ 520 10800
+ 51 10806
= 10807 666
= 10806 1
+ 513 10794
+ 1 10810
+ 520 10799
+ 5 10812
= 10813 8
= 10812 1
+ 513 10793
+ 506 10816
+ 520 10798
+ 516 10818
= 10819 679
spec 2194 542 2200
refl 10817
law 10822
subst 10820 10816 544 10821 10823
spec 2207 10793 2208
subst 10815 10817 10756 10824 10825
refl 10811
law 10827
subst 10814 10810 10756 10826 10828
spec 2216 10794 2217
subst 10809 10811 10757 10829 10830
refl 10805
law 10832
subst 10808 10804 10757 10831 10833
spec 2225 10795 2226
subst 10803 10805 10758 10834 10835
+ 3745 10691
+ 513 10837
+ 8039 10703
+ 520 10839
= 10840 707
= 10839 1
+ 515 539
+ 514 10843
+ 512 10844
+ 506 10845
+ 1 10846
+ 51 10847
+ 516 10848
+ 585 10716
+ 584 10850
+ 583 10851
+ 516 10852
+ 5 10853
+ 51 10854
+ 586 10855
= 10856 1
+ 516 10847
+ 51 10858
+ 586 10854
+ 51 10860
= 10861 666
= 10860 1
+ 516 10846
+ 1 10864
+ 586 10853
+ 5 10866
= 10867 8
= 10866 1
+ 516 10845
+ 506 10870
+ 586 10852
+ 516 10872
= 10873 679
= 10872 1
+ 516 10844
+ 512 10876
+ 586 10851
+ 583 10878
= 10879 700
= 10878 1
+ 516 10843
+ 514 10882
+ 586 10850
+ 584 10884
= 10885 714
spec 2281 539 2290
refl 10883
law 10888
subst 10886 10882 541 10887 10889
spec 2297 10843 2298
subst 10881 10883 542 10890 10891
refl 10877
law 10893
subst 10880 10876 542 10892 10894
spec 2306 10844 2307
subst 10875 10877 10793 10895 10896
refl 10871
law 10898
subst 10874 10870 10793 10897 10899
spec 2315 10845 2316
subst 10869 10871 10794 10900 10901
refl 10865
law 10903
subst 10868 10864 10794 10902 10904
spec 2324 10846 2325
subst 10863 10865 10795 10905 10906
refl 10859
law 10908
subst 10862 10858 10795 10907 10909
spec 2333 10847 2334
subst 10857 10859 10796 10910 10911
+ 3744 10691
+ 516 10913
+ 3788 10703
+ 586 10915
= 10916 728
= 10915 1
+ 515 538
+ 514 10919
+ 512 10920
+ 506 10921
+ 1 10922
+ 51 10923
+ 517 10924
+ 585 10715
+ 584 10926
+ 583 10927
+ 516 10928
+ 5 10929
+ 51 10930
+ 524 10931
= 10932 1
+ 517 10923
+ 51 10934
+ 524 10930
+ 51 10936
= 10937 666
= 10936 1
+ 517 10922
+ 1 10940
+ 524 10929
+ 5 10942
= 10943 8
= 10942 1
+ 517 10921
+ 506 10946
+ 524 10928
+ 516 10948
= 10949 679
= 10948 1
+ 517 10920
+ 512 10952
+ 524 10927
+ 583 10954
= 10955 700
= 10954 1
+ 517 10919
+ 514 10958
+ 524 10926
+ 584 10960
= 10961 714
spec 2389 538 2395
refl 10959
law 10964
subst 10962 10958 10843 10963 10965
spec 2402 10919 2403
subst 10957 10959 10844 10966 10967
refl 10953
law 10969
subst 10956 10952 10844 10968 10970
spec 2411 10920 2412
subst 10951 10953 10845 10971 10972
refl 10947
law 10974
subst 10950 10946 10845 10973 10975
spec 2420 10921 2421
subst 10945 10947 10846 10976 10977
refl 10941
law 10979
subst 10944 10940 10846 10978 10980
spec 2429 10922 2430
subst 10939 10941 10847 10981 10982
refl 10935
law 10984
subst 10938 10934 10847 10983 10985
spec 2438 10923 2439
subst 10933 10935 10848 10986 10987
+ 3743 10691
+ 517 10989
+ 3787 10703
+ 524 10991
= 10992 735
= 10991 1
+ 519 535
+ 518 10995
+ 515 10996
+ 514 10997
+ 512 10998
+ 506 10999
+ 1 11000
+ 51 11001
+ 520 11002
+ 588 10712
+ 587 11004
+ 585 11005
+ 584 11006
+ 583 11007
+ 516 11008
+ 5 11009
+ 51 11010
+ 589 11011
= 11012 1
+ 520 11001
+ 51 11014
+ 589 11010
+ 51 11016
= 11017 666
= 11016 1
+ 520 11000
+ 1 11020
+ 589 11009
+ 5 11022
= 11023 8
= 11022 1
+ 520 10999
+ 506 11026
+ 589 11008
+ 516 11028
= 11029 679
= 11028 1
+ 520 10998
+ 512 11032
+ 589 11007
+ 583 11034
= 11035 700
= 11034 1
+ 520 10997
+ 514 11038
+ 589 11006
+ 584 11040
= 11041 714
= 11040 1
+ 520 10996
+ 515 11044
+ 589 11005
+ 585 11046
= 11047 721
= 11046 1
+ 520 10995
+ 518 11050
+ 589 11004
+ 587 11052
= 11053 742
spec 2510 535 2518
refl 11051
law 11056
subst 11054 11050 537 11055 11057
spec 2525 10995 2526
subst 11049 11051 538 11058 11059
refl 11045
law 11061
subst 11048 11044 538 11060 11062
spec 2534 10996 2535
subst 11043 11045 10919 11063 11064
refl 11039
law 11066
subst 11042 11038 10919 11065 11067
spec 2543 10997 2544
subst 11037 11039 10920 11068 11069
refl 11033
law 11071
subst 11036 11032 10920 11070 11072
spec 2552 10998 2553
subst 11031 11033 10921 11073 11074
refl 11027
law 11076
subst 11030 11026 10921 11075 11077
spec 2561 10999 2562
subst 11025 11027 10922 11078 11079
refl 11021
law 11081
subst 11024 11020 10922 11080 11082
spec 2197 11000 2568
subst 11019 11021 10923 11083 11084
refl 11015
law 11086
subst 11018 11014 10923 11085 11087
spec 2576 11001 2577
subst 11013 11015 10924 11088 11089
+ 3742 10691
+ 520 11091
+ 3786 10703
+ 589 11093
= 11094 756
= 11093 1
+ 521 533
+ 519 11097
+ 518 11098
+ 515 11099
+ 514 11100
+ 512 11101
+ 506 11102
+ 1 11103
+ 51 11104
+ 522 11105
+ 590 10710
+ 588 11107
+ 587 11108
+ 585 11109
+ 584 11110
+ 583 11111
+ 516 11112
+ 5 11113
+ 51 11114
+ 591 11115
= 11116 1
+ 522 11104
+ 51 11118
+ 591 11114
+ 51 11120
= 11121 666
= 11120 1
+ 522 11103
+ 1 11124
+ 591 11113
+ 5 11126
= 11127 8
= 11126 1
+ 522 11102
+ 506 11130
+ 591 11112
+ 516 11132
= 11133 679
= 11132 1
+ 522 11101
+ 512 11136
+ 591 11111
+ 583 11138
= 11139 700
= 11138 1
+ 522 11100
+ 514 11142
+ 591 11110
+ 584 11144
= 11145 714
= 11144 1
+ 522 11099
+ 515 11148
+ 591 11109
+ 585 11150
= 11151 721
= 11150 1
+ 522 11098
+ 518 11154
+ 591 11108
+ 587 11156
= 11157 742
= 11156 1
+ 522 11097
+ 519 11160
+ 591 11107
+ 588 11162
= 11163 749
spec 2656 533 2664
refl 11161
law 11166
subst 11164 11160 535 11165 11167
spec 2671 11097 2672
subst 11159 11161 10995 11168 11169
refl 11155
law 11171
subst 11158 11154 10995 11170 11172
spec 2680 11098 2681
subst 11153 11155 10996 11173 11174
refl 11149
law 11176
subst 11152 11148 10996 11175 11177
spec 2689 11099 2690
subst 11147 11149 10997 11178 11179
refl 11143
law 11181
subst 11146 11142 10997 11180 11182
spec 2698 11100 2699
subst 11141 11143 10998 11183 11184
refl 11137
law 11186
subst 11140 11136 10998 11185 11187
spec 2707 11101 2708
subst 11135 11137 10999 11188 11189
refl 11131
law 11191
subst 11134 11130 10999 11190 11192
spec 2716 11102 2717
subst 11129 11131 11000 11193 11194
refl 11125
law 11196
subst 11128 11124 11000 11195 11197
spec 2725 11103 2726
subst 11123 11125 11001 11198 11199
refl 11119
law 11201
subst 11122 11118 11001 11200 11202
spec 2734 11104 2735
subst 11117 11119 11002 11203 11204
+ 523 10691
+ 522 11206
+ 592 10703
+ 591 11208
= 11209 770
= 11208 1
+ 523 10690
+ 51 11212
+ 592 10702
+ 51 11214
= 11215 666
= 11214 1
+ 523 10689
+ 1 11218
+ 592 10701
+ 5 11220
= 11221 8
= 11220 1
+ 523 10688
+ 506 11224
+ 592 10700
+ 516 11226
= 11227 679
= 11226 1
+ 523 10687
+ 512 11230
+ 592 10699
+ 583 11232
= 11233 700
= 11232 1
+ 523 10686
+ 514 11236
+ 592 10698
+ 584 11238
= 11239 714
= 11238 1
+ 523 10685
+ 515 11242
+ 592 10697
+ 585 11244
= 11245 721
= 11244 1
+ 523 10684
+ 518 11248
+ 592 10696
+ 587 11250
= 11251 742
= 11250 1
+ 523 10683
+ 519 11254
+ 592 10695
+ 588 11256
= 11257 749
spec 2814 532 2822
refl 11255
law 11260
subst 11258 11254 11097 11259 11261
spec 2829 10683 2830
subst 11253 11255 11098 11262 11263
refl 11249
law 11265
subst 11252 11248 11098 11264 11266
spec 2838 10684 2839
subst 11247 11249 11099 11267 11268
refl 11243
law 11270
subst 11246 11242 11099 11269 11271
spec 2847 10685 2848
subst 11241 11243 11100 11272 11273
refl 11237
law 11275
subst 11240 11236 11100 11274 11276
spec 2856 10686 2857
subst 11235 11237 11101 11277 11278
refl 11231
law 11280
subst 11234 11230 11101 11279 11281
spec 2865 10687 2866
subst 11229 11231 11102 11282 11283
refl 11225
law 11285
subst 11228 11224 11102 11284 11286
spec 2874 10688 2875
subst 11223 11225 11103 11287 11288
refl 11219
law 11290
subst 11222 11218 11103 11289 11291
spec 2883 10689 2884
subst 11217 11219 11104 11292 11293
refl 11213
law 11295
subst 11216 11212 11104 11294 11296
spec 2892 10690 2893
subst 11211 11213 11105 11297 11298
refl 11207
law 11300
subst 11210 11206 11105 11299 11301
+ 3786 1
= 11303 6577
spec 3634 523 3635
spec 11304 10691 11305
subst 11096 11207 11106 11302 11306
subst 11096 11106 11002 11205 11307
refl 11092
law 11309
subst 11095 11091 11002 11308 11310
+ 3787 1
+ 589 11303
= 11312 11313
spec 3649 3742 3650
spec 11314 10691 11315
subst 10994 11092 11003 11311 11316
subst 10994 11003 10924 11090 11317
refl 10990
law 11319
subst 10993 10989 10924 11318 11320
+ 3788 1
+ 524 11312
= 11322 11323
spec 3664 3743 3665
spec 11324 10691 11325
subst 10918 10990 10925 11321 11326
subst 10918 10925 10848 10988 11327
refl 10914
law 11329
subst 10917 10913 10848 11328 11330
+ 8039 1
+ 586 11322
= 11332 11333
spec 3679 3744 3680
spec 11334 10691 11335
subst 10842 10914 10849 11331 11336
subst 10842 10849 10796 10912 11337
refl 10838
law 11339
subst 10841 10837 10796 11338 11340
+ 8040 1
+ 520 11332
= 11342 11343
spec 3694 3745 3695
spec 11344 10691 11345
subst 10792 10838 10797 11341 11346
subst 10792 10797 10758 10836 11347
refl 10788
law 11349
subst 10791 10787 10758 11348 11350
+ 8041 1
+ 581 11342
= 11352 11353
spec 3709 3746 3710
spec 11354 10691 11355
subst 10755 10788 10759 11351 11356
subst 10755 10759 10708 10786 11357
refl 10751
law 11359
subst 10754 10750 10708 11358 11360
+ 580 11352
= 9075 11362
spec 3724 3747 3725
spec 11363 10691 11364
subst 10705 10751 10709 11361 11365
subst 10705 10709 549 10749 11366
+ 3748 10614
+ 8042 10672
= 11369 9075
= 10672 1
+ 8030 6937
+ 8038 6956
= 11373 1
+ 1 10688
+ 51 11375
+ 506 11376
+ 5 10700
+ 51 11378
+ 516 11379
= 11380 1
+ 506 11375
+ 51 11382
+ 516 11378
+ 51 11384
= 11385 666
spec 4875 10688 4878
refl 11383
law 11388
subst 11386 11382 10690 11387 11389
spec 5122 11375 5123
subst 11381 11383 10691 11390 11391
+ 8029 6937
+ 506 11393
+ 8037 6956
+ 516 11395
= 11396 679
= 11395 1
+ 1 10687
+ 51 11399
+ 512 11400
+ 5 10699
+ 51 11402
+ 583 11403
= 11404 1
+ 512 11399
+ 51 11406
+ 583 11402
+ 51 11408
= 11409 666
spec 4890 10687 4897
refl 11407
law 11412
subst 11410 11406 11375 11411 11413
spec 5135 11399 5136
subst 11405 11407 11376 11414 11415
+ 8028 6937
+ 512 11417
+ 8036 6956
+ 583 11419
= 11420 700
= 11419 1
+ 1 10686
+ 51 11423
+ 514 11424
+ 5 10698
+ 51 11426
+ 584 11427
= 11428 1
+ 514 11423
+ 51 11430
+ 584 11426
+ 51 11432
= 11433 666
spec 4909 10686 4916
refl 11431
law 11436
subst 11434 11430 11399 11435 11437
spec 5148 11423 5149
subst 11429 11431 11400 11438 11439
+ 8027 6937
+ 514 11441
+ 8035 6956
+ 584 11443
= 11444 714
= 11443 1
+ 1 10685
+ 51 11447
+ 515 11448
+ 5 10697
+ 51 11450
+ 585 11451
= 11452 1
+ 515 11447
+ 51 11454
+ 585 11450
+ 51 11456
= 11457 666
spec 4928 10685 4935
refl 11455
law 11460
subst 11458 11454 11423 11459 11461
spec 5161 11447 5162
subst 11453 11455 11424 11462 11463
+ 8026 6937
+ 515 11465
+ 8034 6956
+ 585 11467
= 11468 721
= 11467 1
+ 1 10684
+ 51 11471
+ 518 11472
+ 5 10696
+ 51 11474
+ 587 11475
= 11476 1
+ 518 11471
+ 51 11478
+ 587 11474
+ 51 11480
= 11481 666
spec 4947 10684 4954
refl 11479
law 11484
subst 11482 11478 11447 11483 11485
spec 5174 11471 5175
subst 11477 11479 11448 11486 11487
+ 8025 6937
+ 518 11489
+ 8033 6956
+ 587 11491
= 11492 742
= 11491 1
+ 1 10683
+ 51 11495
+ 519 11496
+ 5 10695
+ 51 11498
+ 588 11499
= 11500 1
+ 519 11495
+ 51 11502
+ 588 11498
+ 51 11504
= 11505 666
spec 4966 10683 4973
refl 11503
law 11508
subst 11506 11502 11471 11507 11509
spec 5187 11495 5188
subst 11501 11503 11472 11510 11511
+ 8024 6937
+ 519 11513
+ 8032 6956
+ 588 11515
= 11516 749
= 11515 1
+ 1 532
+ 51 11519
+ 521 11520
+ 5 10694
+ 51 11522
+ 590 11523
= 11524 1
+ 521 11519
+ 51 11526
+ 590 11522
+ 51 11528
= 11529 666
spec 4985 532 4992
refl 11527
law 11532
subst 11530 11526 11495 11531 11533
spec 5200 11519 5201
subst 11525 11527 11496 11534 11535
+ 6938 6937
+ 521 11537
+ 6957 6956
+ 590 11539
= 11540 763
= 11539 1
+ 1 531
+ 51 11543
+ 524 11544
+ 5 10693
+ 51 11546
+ 593 11547
= 11548 1
+ 524 11543
+ 51 11550
+ 593 11546
+ 51 11552
= 11553 666
spec 5409 1 5410
spec 2392 531 11555
refl 11551
law 11557
subst 11554 11550 11519 11556 11558
+ 593 666
+ 51 784
= 11560 11561
spec 5409 51 5410
spec 11562 11543 11563
subst 11549 11551 11520 11559 11564
+ 555 6937
+ 524 11566
+ 579 6956
+ 593 11568
= 11569 784
= 11568 1
+ 1 616
+ 51 11572
+ 308 11573
+ 5 641
+ 51 11575
+ 363 11576
= 11577 1
+ 308 11572
+ 51 11579
+ 363 11575
+ 51 11581
= 11582 666
= 11581 1
+ 1 780
+ 5 782
= 11586 8
refl 11585
law 11588
subst 11587 780 531 799 11589
spec 949 616 950
subst 11584 11585 11543 11590 11591
refl 11580
law 11593
subst 11583 11579 11543 11592 11594
spec 958 11572 959
subst 11578 11580 11544 11595 11596
+ 554 6937
+ 308 11598
+ 578 6956
+ 363 11600
= 11601 788
= 11600 1
+ 1 968
+ 51 11604
+ 309 11605
+ 5 988
+ 51 11607
+ 364 11608
= 11609 1
+ 309 11604
+ 51 11611
+ 364 11607
+ 51 11613
= 11614 666
= 11613 1
+ 1 1111
+ 5 1113
= 11618 8
refl 11617
law 11620
subst 11619 1111 616 1128 11621
spec 1278 968 1279
subst 11616 11617 11572 11622 11623
refl 11612
law 11625
subst 11615 11611 11572 11624 11626
spec 1287 11604 1288
subst 11610 11612 11573 11627 11628
+ 553 6937
+ 309 11630
+ 577 6956
+ 364 11632
= 11633 1117
= 11632 1
+ 1 1298
+ 51 11636
+ 312 11637
+ 5 1319
+ 51 11639
+ 311 11640
= 11641 1
+ 312 11636
+ 51 11643
+ 311 11639
+ 51 11645
= 11646 666
= 11645 1
+ 1 1442
+ 5 1444
= 11650 8
refl 11649
law 11652
subst 11651 1442 968 1474 11653
spec 1624 1298 1625
subst 11648 11649 11604 11654 11655
refl 11644
law 11657
subst 11647 11643 11604 11656 11658
spec 1633 11636 1634
subst 11642 11644 11605 11659 11660
+ 311 6937
+ 312 11662
+ 366 6956
+ 311 11664
= 11665 1455
= 11664 1
+ 311 6936
+ 51 11668
+ 366 6955
+ 51 11670
= 11671 666
= 11670 1
+ 1 1745
+ 5 1747
= 11675 8
refl 11674
law 11677
subst 11676 1745 1298 1806 11678
spec 1461 557 1954
subst 11673 11674 11636 11679 11680
refl 11669
law 11682
subst 11672 11668 11636 11681 11683
spec 1962 6936 1963
subst 11667 11669 11637 11684 11685
refl 11663
law 11687
subst 11666 11662 11637 11686 11688
spec 1971 6937 1977
subst 11635 11663 11638 11689 11690
subst 11635 11638 11605 11661 11691
refl 11631
law 11693
subst 11634 11630 11605 11692 11694
spec 1986 6937 1992
subst 11603 11631 11606 11695 11696
subst 11603 11606 11573 11629 11697
refl 11599
law 11699
subst 11602 11598 11573 11698 11700
spec 2001 6937 2007
subst 11571 11599 11574 11701 11702
subst 11571 11574 11544 11597 11703
refl 11567
law 11705
subst 11570 11566 11544 11704 11706
spec 8987 6937 8993
subst 11542 11567 11545 11707 11708
subst 11542 11545 11520 11565 11709
refl 11538
law 11711
subst 11541 11537 11520 11710 11712
spec 9002 6937 9003
subst 11518 11538 11521 11713 11714
subst 11518 11521 11496 11536 11715
refl 11514
law 11717
subst 11517 11513 11496 11716 11718
spec 9012 6937 9013
subst 11494 11514 11497 11719 11720
subst 11494 11497 11472 11512 11721
refl 11490
law 11723
subst 11493 11489 11472 11722 11724
spec 9022 6937 9023
subst 11470 11490 11473 11725 11726
subst 11470 11473 11448 11488 11727
refl 11466
law 11729
subst 11469 11465 11448 11728 11730
spec 9032 6937 9033
subst 11446 11466 11449 11731 11732
subst 11446 11449 11424 11464 11733
refl 11442
law 11735
subst 11445 11441 11424 11734 11736
spec 9042 6937 9043
subst 11422 11442 11425 11737 11738
subst 11422 11425 11400 11440 11739
refl 11418
law 11741
subst 11421 11417 11400 11740 11742
spec 9052 6937 9053
subst 11398 11418 11401 11743 11744
subst 11398 11401 11376 11416 11745
refl 11394
law 11747
subst 11397 11393 11376 11746 11748
spec 9062 6937 9063
subst 11374 11394 11377 11749 11750
subst 11374 11377 10691 11392 11751
+ 8030 10613
+ 8038 10671
= 11754 9060
= 10671 1
+ 6937 0
add0 6937
law 11758
+ 6937 10612
+ 6956 10670
= 11761 8014
= 10670 1
* 555 0
mul0 555
law 11765
= 10670 3752
refl 10612
law 11768
subst 11767 314 555 6929 11769
subst 11763 11764 0 11766 11770
refl 11760
law 11772
subst 11762 10612 0 11771 11773
+ 1 10670
= 10671 11775
= 10669 1
* 6937 51
* 6956 51
= 11779 1
* 6936 51
+ 4547 11781
* 6955 51
+ 4547 11783
= 11784 1
+ 51 11781
+ 51 11783
= 11787 666
= 11783 1
* 557 51
+ 52 11790
* 595 51
+ 4559 11792
= 11793 1
+ 1 11790
+ 5 11792
= 11796 8
= 11792 1
* 296 51
* 556 51
+ 11799 11800
* 293 51
* 594 51
+ 11802 11803
= 11804 1
+ 296 11800
+ 293 11803
= 11807 786
= 11803 1
* 304 51
+ 11802 11810
* 355 51
* 359 51
+ 11812 11813
= 11814 1
+ 293 11810
+ 355 11813
= 11817 1453
= 11813 1
* 300 51
* 303 51
+ 11820 11821
* 357 51
* 358 51
+ 11823 11824
= 11825 1
+ 300 11821
+ 357 11824
= 11828 1767
spec 53 303 329
refl 11827
law 11831
subst 11829 11821 303 11830 11832
+ 1 11824
= 11825 11834
spec 53 300 329
refl 11822
law 11837
subst 11835 11820 300 11836 11838
subst 11826 11827 304 11833 11839
* 359 1
* 357 1
* 358 1
+ 11842 11843
= 11841 11844
* 3571 1
* 425 1
+ 11847 59
= 11846 11848
all 11849
spec 80 300 329
spec 11850 303 11851
spec 11845 51 11852
subst 11819 11822 304 11840 11853
refl 11816
law 11855
subst 11818 11810 304 11854 11856
+ 1 11813
= 11814 11858
spec 53 293 329
refl 11811
law 11861
subst 11859 11802 293 11860 11862
subst 11815 11816 556 11857 11863
* 594 1
* 355 1
+ 11866 11841
= 11865 11867
* 3586 1
* 423 1
+ 11870 59
= 11869 11871
all 11872
spec 80 293 329
spec 11873 304 11874
spec 11868 51 11875
subst 11809 11811 556 11864 11876
refl 11806
law 11878
subst 11808 11800 556 11877 11879
+ 1 11803
= 11804 11881
spec 53 296 329
refl 11801
law 11884
subst 11882 11799 296 11883 11885
subst 11805 11806 557 11880 11886
* 595 1
+ 6689 11865
= 11888 11889
* 3601 1
+ 11866 59
= 11891 11892
all 11893
spec 80 296 329
spec 11894 556 11895
spec 11890 51 11896
subst 11798 11801 557 11887 11897
refl 11795
law 11899
subst 11797 11790 557 11898 11900
+ 1 11792
= 11793 11902
refl 11791
law 11904
subst 11903 52 1 4824 11905
subst 11794 11795 6936 11901 11906
* 6955 1
+ 59 11888
= 11908 11909
spec 79 557 4832
spec 11910 51 11911
subst 11789 11791 6936 11907 11912
refl 11786
law 11914
subst 11788 11781 6936 11913 11915
+ 1 11783
= 11784 11917
refl 11782
law 11919
subst 11918 4547 51 4841 11920
subst 11785 11786 6937 11916 11921
* 6956 1
+ 55 11908
= 11923 11924
spec 4853 6936 4854
spec 11925 51 11926
subst 11780 11782 6937 11922 11927
= 10669 52
refl 10611
law 11930
subst 11929 307 6937 10291 11931
subst 11777 11778 6937 11928 11932
refl 10613
law 11934
subst 11776 10611 6937 11933 11935
subst 11756 11760 11757 11774 11936
subst 11756 11757 6937 11759 11937
refl 11753
law 11939
subst 11755 10613 6937 11938 11940
+ 1 10671
= 10672 11942
= 10668 1
+ 9347 10609
+ 9356 10667
= 11946 9733
= 10667 1
+ 9747 9745
+ 9752 9750
= 11950 1
+ 506 9349
+ 512 11952
spec 5290 9349 5291
+ 9746 9745
+ 512 11955
+ 9751 9750
+ 583 11957
= 11958 700
= 11957 1
+ 506 9348
+ 514 11961
+ 584 679
+ 516 714
= 11963 11964
spec 4914 506 4915
spec 11965 9348 11966
+ 311 9745
+ 514 11968
+ 366 9750
+ 584 11970
= 11971 714
= 11970 1
+ 311 9744
+ 506 11974
+ 366 9749
+ 516 11976
= 11977 679
= 11976 1
+ 515 313
+ 585 367
= 11981 721
refl 11980
law 11983
subst 11982 313 553 6925 11984
spec 1893 312 1894
subst 11979 11980 9348 11985 11986
refl 11975
law 11988
subst 11978 11974 9348 11987 11989
spec 1947 9744 1948
subst 11973 11975 11961 11990 11991
refl 11969
law 11993
subst 11972 11968 11961 11992 11994
+ 9751 1
= 11996 1901
spec 5065 311 5066
spec 11997 9745 11998
subst 11960 11969 11962 11995 11999
subst 11960 11962 11952 11967 12000
refl 11956
law 12002
subst 11959 11955 11952 12001 12003
+ 9752 1
+ 583 11996
= 12005 12006
spec 5079 9746 5080
spec 12007 9745 12008
subst 11951 11956 11953 12004 12009
subst 11951 11953 9351 11954 12010
+ 9747 404
+ 9752 454
= 12013 12005
refl 12012
law 12015
subst 12014 404 9745 9911 12016
+ 1 454
= 10667 12018
refl 10609
law 12020
subst 12019 405 9747 9863 12021
subst 11948 12012 11949 12017 12022
subst 11948 11949 9351 12011 12023
refl 11945
law 12025
subst 11947 10609 9351 12024 12026
+ 1 10667
= 10668 12028
= 10666 1
+ 9926 9924
+ 9931 9929
= 12032 1
+ 9925 9924
+ 518 12034
+ 9930 9929
+ 587 12036
= 12037 742
= 12036 1
+ 519 9344
+ 521 12040
+ 590 749
+ 588 763
= 12042 12043
spec 4990 519 4991
spec 12044 9344 12045
+ 308 9924
+ 521 12047
+ 363 9929
+ 590 12049
= 12050 763
= 12049 1
+ 308 9923
+ 519 12053
+ 363 9928
+ 588 12055
= 12056 749
spec 805 309 806
refl 12054
law 12059
subst 12057 12053 9344 12058 12060
spec 850 9923 851
subst 12052 12054 12040 12061 12062
refl 12048
law 12064
subst 12051 12047 12040 12063 12065
+ 9930 1
= 12067 831
spec 5009 308 5010
spec 12068 9924 12069
subst 12039 12048 12041 12066 12070
subst 12039 12041 9346 12046 12071
refl 12035
law 12073
subst 12038 12034 9346 12072 12074
+ 9931 1
+ 587 12067
= 12076 12077
spec 5037 9925 5038
spec 12078 9924 12079
subst 12033 12035 9347 12075 12080
+ 9926 401
+ 9931 444
= 12083 12076
refl 12082
law 12085
subst 12084 401 9924 10118 12086
+ 1 444
= 10666 12088
refl 10608
law 12090
subst 12089 402 9926 10065 12091
subst 12030 12082 12031 12087 12092
subst 12030 12031 9347 12081 12093
refl 10610
law 12095
subst 12029 10608 9347 12094 12096
subst 11944 11945 9352 12027 12097
subst 11944 9352 8030 9739 12098
subst 11943 10610 8030 12099 10675
subst 11371 11753 11372 11941 12100
subst 11371 11372 10691 11752 12101
refl 11368
law 12103
subst 11370 10614 10691 12102 12104
+ 1 10672
= 10680 12106
refl 10663
law 12108
subst 12107 349 3748 4533 12109
subst 10682 11368 10692 12105 12110
subst 10682 10692 549 11367 12111
subst 10681 10663 549 12112 12109
+ 523 531
+ 522 12114
+ 520 12115
+ 517 12116
+ 516 12117
+ 513 12118
+ 510 12119
+ 508 12120
+ 2031 12121
+ 592 10693
+ 591 12123
+ 589 12124
+ 524 12125
+ 586 12126
+ 520 12127
+ 581 12128
+ 580 12129
+ 2049 12130
= 12131 1
+ 2030 12121
+ 51 12133
+ 2048 12130
+ 51 12135
= 12136 666
= 12135 1
+ 2029 12121
+ 1 12139
+ 2047 12130
+ 5 12141
= 12142 8
= 12141 1
+ 2028 12121
+ 506 12145
+ 2046 12130
+ 516 12147
= 12148 679
= 12147 1
+ 510 543
+ 508 12151
+ 512 12152
+ 581 10720
+ 580 12154
+ 583 12155
= 12156 1
+ 512 12151
+ 508 12158
+ 583 12154
+ 580 12160
= 12161 686
spec 8065 543 8066
refl 12159
law 12164
subst 12162 12158 545 12163 12165
spec 8073 12151 8074
subst 12157 12159 546 12166 12167
+ 2027 12121
+ 512 12169
+ 2045 12130
+ 583 12171
= 12172 700
= 12171 1
+ 513 541
+ 510 12175
+ 508 12176
+ 514 12177
+ 520 10718
+ 581 12179
+ 580 12180
+ 584 12181
= 12182 1
+ 514 12176
+ 508 12184
+ 584 12180
+ 580 12186
= 12187 686
= 12186 1
+ 514 12175
+ 510 12190
+ 584 12179
+ 581 12192
= 12193 693
spec 8105 541 8106
refl 12191
law 12196
subst 12194 12190 543 12195 12197
spec 8113 12175 8114
subst 12189 12191 12151 12198 12199
refl 12185
law 12201
subst 12188 12184 12151 12200 12202
spec 8122 12176 8123
subst 12183 12185 12152 12203 12204
+ 2026 12121
+ 514 12206
+ 2044 12130
+ 584 12208
= 12209 714
= 12208 1
+ 513 540
+ 510 12212
+ 508 12213
+ 515 12214
+ 520 10717
+ 581 12216
+ 580 12217
+ 585 12218
= 12219 1
+ 515 12213
+ 508 12221
+ 585 12217
+ 580 12223
= 12224 686
= 12223 1
+ 515 12212
+ 510 12227
+ 585 12216
+ 581 12229
= 12230 693
spec 8154 540 8155
refl 12228
law 12233
subst 12231 12227 12175 12232 12234
spec 8162 12212 8163
subst 12226 12228 12176 12235 12236
refl 12222
law 12238
subst 12225 12221 12176 12237 12239
spec 8171 12213 8172
subst 12220 12222 12177 12240 12241
+ 2025 12121
+ 515 12243
+ 2043 12130
+ 585 12245
= 12246 721
= 12245 1
+ 517 537
+ 516 12249
+ 513 12250
+ 510 12251
+ 508 12252
+ 518 12253
+ 524 10714
+ 586 12255
+ 520 12256
+ 581 12257
+ 580 12258
+ 587 12259
= 12260 1
+ 518 12252
+ 508 12262
+ 587 12258
+ 580 12264
= 12265 686
= 12264 1
+ 518 12251
+ 510 12268
+ 587 12257
+ 581 12270
= 12271 693
= 12270 1
+ 518 12250
+ 513 12274
+ 587 12256
+ 520 12276
= 12277 707
= 12276 1
+ 518 12249
+ 516 12280
+ 587 12255
+ 586 12282
= 12283 728
spec 8219 537 8220
refl 12281
law 12286
subst 12284 12280 539 12285 12287
spec 8227 12249 8228
subst 12279 12281 540 12288 12289
refl 12275
law 12291
subst 12278 12274 540 12290 12292
spec 8236 12250 8237
subst 12273 12275 12212 12293 12294
refl 12269
law 12296
subst 12272 12268 12212 12295 12297
spec 8245 12251 8246
subst 12267 12269 12213 12298 12299
refl 12263
law 12301
subst 12266 12262 12213 12300 12302
spec 8254 12252 8255
subst 12261 12263 12214 12303 12304
+ 2024 12121
+ 518 12306
+ 2042 12130
+ 587 12308
= 12309 742
= 12308 1
+ 517 536
+ 516 12312
+ 513 12313
+ 510 12314
+ 508 12315
+ 519 12316
+ 524 10713
+ 586 12318
+ 520 12319
+ 581 12320
+ 580 12321
+ 588 12322
= 12323 1
+ 519 12315
+ 508 12325
+ 588 12321
+ 580 12327
= 12328 686
= 12327 1
+ 519 12314
+ 510 12331
+ 588 12320
+ 581 12333
= 12334 693
= 12333 1
+ 519 12313
+ 513 12337
+ 588 12319
+ 520 12339
= 12340 707
= 12339 1
+ 519 12312
+ 516 12343
+ 588 12318
+ 586 12345
= 12346 728
spec 8302 536 8303
refl 12344
law 12349
subst 12347 12343 12249 12348 12350
spec 8310 12312 8311
subst 12342 12344 12250 12351 12352
refl 12338
law 12354
subst 12341 12337 12250 12353 12355
spec 8319 12313 8320
subst 12336 12338 12251 12356 12357
refl 12332
law 12359
subst 12335 12331 12251 12358 12360
spec 8328 12314 8329
subst 12330 12332 12252 12361 12362
refl 12326
law 12364
subst 12329 12325 12252 12363 12365
spec 8337 12315 8338
subst 12324 12326 12253 12366 12367
+ 2023 12121
+ 519 12369
+ 2041 12130
+ 588 12371
= 12372 749
= 12371 1
+ 520 534
+ 517 12375
+ 516 12376
+ 513 12377
+ 510 12378
+ 508 12379
+ 521 12380
+ 589 10711
+ 524 12382
+ 586 12383
+ 520 12384
+ 581 12385
+ 580 12386
+ 590 12387
= 12388 1
+ 521 12379
+ 508 12390
+ 590 12386
+ 580 12392
= 12393 686
= 12392 1
+ 521 12378
+ 510 12396
+ 590 12385
+ 581 12398
= 12399 693
= 12398 1
+ 521 12377
+ 513 12402
+ 590 12384
+ 520 12404
= 12405 707
= 12404 1
+ 521 12376
+ 516 12408
+ 590 12383
+ 586 12410
= 12411 728
= 12410 1
+ 521 12375
+ 517 12414
+ 590 12382
+ 524 12416
= 12417 735
spec 8393 534 8394
refl 12415
law 12420
subst 12418 12414 536 12419 12421
spec 8401 12375 8402
subst 12413 12415 12312 12422 12423
refl 12409
law 12425
subst 12412 12408 12312 12424 12426
spec 8410 12376 8411
subst 12407 12409 12313 12427 12428
refl 12403
law 12430
subst 12406 12402 12313 12429 12431
spec 8419 12377 8420
subst 12401 12403 12314 12432 12433
refl 12397
law 12435
subst 12400 12396 12314 12434 12436
spec 8428 12378 8429
subst 12395 12397 12315 12437 12438
refl 12391
law 12440
subst 12394 12390 12315 12439 12441
spec 8437 12379 8438
subst 12389 12391 12316 12442 12443
+ 524 12121
+ 521 12445
+ 593 12130
+ 590 12447
= 12448 763
= 12447 1
+ 524 12120
+ 508 12451
+ 593 12129
+ 580 12453
= 12454 686
= 12453 1
+ 524 12119
+ 510 12457
+ 593 12128
+ 581 12459
= 12460 693
= 12459 1
+ 524 12118
+ 513 12463
+ 593 12127
+ 520 12465
= 12466 707
= 12465 1
+ 524 12117
+ 516 12469
+ 593 12126
+ 586 12471
= 12472 728
= 12471 1
+ 524 12116
+ 517 12475
+ 593 12125
+ 524 12477
= 12478 735
= 12477 1
+ 524 12115
+ 520 12481
+ 593 12124
+ 589 12483
= 12484 756
= 12483 1
+ 524 12114
+ 522 12487
+ 593 12123
+ 591 12489
= 12490 770
spec 8509 531 8510
refl 12488
law 12493
subst 12491 12487 533 12492 12494
spec 8517 12114 8518
subst 12486 12488 534 12495 12496
refl 12482
law 12498
subst 12485 12481 534 12497 12499
spec 8526 12115 8527
subst 12480 12482 12375 12500 12501
refl 12476
law 12503
subst 12479 12475 12375 12502 12504
spec 8535 12116 8536
subst 12474 12476 12376 12505 12506
refl 12470
law 12508
subst 12473 12469 12376 12507 12509
spec 8544 12117 8545
subst 12468 12470 12377 12510 12511
refl 12464
law 12513
subst 12467 12463 12377 12512 12514
spec 8553 12118 8554
subst 12462 12464 12378 12515 12516
refl 12458
law 12518
subst 12461 12457 12378 12517 12519
spec 8562 12119 8563
subst 12456 12458 12379 12520 12521
refl 12452
law 12523
subst 12455 12451 12379 12522 12524
spec 8571 12120 8572
subst 12450 12452 12380 12525 12526
refl 12446
law 12528
subst 12449 12445 12380 12527 12529
spec 5006 12121 5011
subst 12374 12446 12381 12530 12531
subst 12374 12381 12316 12444 12532
refl 12370
law 12534
subst 12373 12369 12316 12533 12535
spec 5020 12121 5025
subst 12311 12370 12317 12536 12537
subst 12311 12317 12253 12368 12538
refl 12307
law 12540
subst 12310 12306 12253 12539 12541
spec 5034 12121 5039
subst 12248 12307 12254 12542 12543
subst 12248 12254 12214 12305 12544
refl 12244
law 12546
subst 12247 12243 12214 12545 12547
spec 5048 12121 5053
subst 12211 12244 12215 12548 12549
subst 12211 12215 12177 12242 12550
refl 12207
law 12552
subst 12210 12206 12177 12551 12553
spec 5062 12121 5067
subst 12174 12207 12178 12554 12555
subst 12174 12178 12152 12205 12556
refl 12170
law 12558
subst 12173 12169 12152 12557 12559
spec 5076 12121 5081
subst 12150 12170 12153 12560 12561
subst 12150 12153 546 12168 12562
refl 12146
law 12564
subst 12149 12145 546 12563 12565
spec 5090 12121 5095
subst 12144 12146 547 12566 12567
refl 12140
law 12569
subst 12143 12139 547 12568 12570
+ 2048 1
+ 5 5088
= 12572 12573
spec 22 2029 8007
spec 12574 12121 12575
subst 12138 12140 548 12571 12576
refl 12134
law 12578
subst 12137 12133 548 12577 12579
+ 51 12572
= 3739 12581
spec 5108 2030 5109
spec 12582 12121 12583
subst 12132 12134 549 12580 12584
+ 2031 10621
+ 2049 10660
= 12587 3739
= 10660 1
+ 2022 555
+ 2040 579
= 12591 1
+ 2021 555
+ 508 12593
+ 2039 579
+ 580 12595
= 12596 686
= 12595 1
+ 2020 555
+ 510 12599
+ 2038 579
+ 581 12601
= 12602 693
= 12601 1
+ 2019 555
+ 513 12605
+ 2037 579
+ 520 12607
= 12608 707
= 12607 1
+ 2018 555
+ 516 12611
+ 2036 579
+ 586 12613
= 12614 728
= 12613 1
+ 2017 555
+ 517 12617
+ 2035 579
+ 524 12619
= 12620 735
= 12619 1
+ 2016 555
+ 520 12623
+ 2034 579
+ 589 12625
= 12626 756
= 12625 1
+ 2015 555
+ 522 12629
+ 2033 579
+ 591 12631
= 12632 770
= 12631 1
+ 557 555
+ 523 12635
+ 595 579
+ 592 12637
= 12638 777
= 12637 1
+ 556 555
+ 296 12641
+ 594 579
+ 293 12643
= 12644 786
= 12643 1
+ 304 555
+ 293 12647
+ 359 579
+ 355 12649
= 12650 1453
= 12649 1
+ 300 7836
+ 357 7838
= 12654 1767
refl 12653
law 12656
subst 12655 7836 7459 7875 12657
spec 3570 555 3576
subst 12652 12653 7588 12658 12659
subst 12652 7588 7211 7627 12660
refl 12648
law 12662
subst 12651 12647 7211 12661 12663
spec 3585 555 3591
subst 12646 12648 7339 12664 12665
subst 12646 7339 530 7363 12666
refl 12642
law 12668
subst 12645 12641 530 12667 12669
spec 3600 555 3606
subst 12640 12642 531 12670 12671
refl 12636
law 12673
subst 12639 12635 531 12672 12674
spec 3615 555 3621
subst 12634 12636 12114 12675 12676
refl 12630
law 12678
subst 12633 12629 12114 12677 12679
spec 3630 555 3636
subst 12628 12630 12115 12680 12681
refl 12624
law 12683
subst 12627 12623 12115 12682 12684
spec 3645 555 3651
subst 12622 12624 12116 12685 12686
refl 12618
law 12688
subst 12621 12617 12116 12687 12689
spec 3660 555 3666
subst 12616 12618 12117 12690 12691
refl 12612
law 12693
subst 12615 12611 12117 12692 12694
spec 3675 555 3681
subst 12610 12612 12118 12695 12696
refl 12606
law 12698
subst 12609 12605 12118 12697 12699
spec 3690 555 3696
subst 12604 12606 12119 12700 12701
refl 12600
law 12703
subst 12603 12599 12119 12702 12704
spec 3705 555 3711
subst 12598 12600 12120 12705 12706
refl 12594
law 12708
subst 12597 12593 12120 12707 12709
spec 3720 555 3726
subst 12592 12594 12121 12710 12711
+ 2022 10620
+ 2040 10659
= 12714 3718
= 10659 1
+ 555 0
add0 555
law 12718
+ 555 10619
+ 579 10658
= 12721 1999
= 10658 1
* 6937 0
mul0 6937
law 12725
= 10658 3752
refl 10619
law 12728
subst 12727 307 6937 10291 12729
subst 12723 12724 0 12726 12730
refl 12720
law 12732
subst 12722 10619 0 12731 12733
+ 1 10658
= 10659 12735
= 10657 1
* 555 51
* 579 51
= 12739 1
* 308 51
* 554 51
+ 12741 12742
* 363 51
* 578 51
+ 12744 12745
= 12746 1
+ 308 12742
+ 363 12745
= 12749 788
= 12745 1
* 309 51
* 553 51
+ 12752 12753
* 364 51
* 577 51
+ 12755 12756
= 12757 1
+ 309 12753
+ 364 12756
= 12760 1117
= 12756 1
* 312 51
* 311 51
+ 12763 12764
* 366 51
+ 12764 12766
= 12767 1
+ 312 12764
+ 311 12766
= 12770 1455
spec 53 311 329
refl 12769
law 12773
subst 12771 12764 311 12772 12774
+ 1 12766
= 12767 12776
spec 53 312 329
refl 12765
law 12779
subst 12777 12763 312 12778 12780
subst 12768 12769 553 12775 12781
* 577 1
* 311 1
* 366 1
+ 12784 12785
= 12783 12786
* 1972 1
+ 12785 59
= 12788 12789
all 12790
spec 80 312 329
spec 12791 311 12792
spec 12787 51 12793
subst 12762 12765 553 12782 12794
refl 12759
law 12796
subst 12761 12753 553 12795 12797
+ 1 12756
= 12757 12799
spec 53 309 329
refl 12754
law 12802
subst 12800 12752 309 12801 12803
subst 12758 12759 554 12798 12804
* 578 1
* 364 1
+ 12807 12783
= 12806 12808
* 1987 1
* 1120 1
+ 12811 59
= 12810 12812
all 12813
spec 80 309 329
spec 12814 553 12815
spec 12809 51 12816
subst 12751 12754 554 12805 12817
refl 12748
law 12819
subst 12750 12742 554 12818 12820
+ 1 12745
= 12746 12822
spec 53 308 329
refl 12743
law 12825
subst 12823 12741 308 12824 12826
subst 12747 12748 555 12821 12827
* 579 1
* 363 1
+ 12830 12806
= 12829 12831
* 2002 1
* 791 1
+ 12834 59
= 12833 12835
all 12836
spec 80 308 329
spec 12837 554 12838
spec 12832 51 12839
subst 12740 12743 555 12828 12840
= 10657 52
refl 10618
law 12843
subst 12842 314 555 6929 12844
subst 12737 12738 555 12841 12845
refl 10620
law 12847
subst 12736 10618 555 12846 12848
subst 12716 12720 12717 12734 12849
subst 12716 12717 555 12719 12850
refl 12713
law 12852
subst 12715 10620 555 12851 12853
+ 1 10659
= 10660 12855
= 10656 1
+ 5719 10616
+ 5729 10655
= 12859 6142
= 10655 1
+ 6156 6154
+ 6161 6159
= 12863 1
+ 6155 6154
+ 508 12865
+ 6160 6159
+ 580 12867
= 12868 686
= 12867 1
+ 513 304
+ 510 12871
+ 516 12872
+ 520 359
+ 581 12874
+ 586 12875
= 12876 1
+ 516 12871
+ 510 12878
+ 586 12874
+ 581 12880
= 12881 693
spec 3800 304 3801
refl 12879
law 12884
subst 12882 12878 5721 12883 12885
+ 586 693
+ 581 728
= 12887 12888
spec 2288 510 2289
spec 12889 12871 12890
subst 12877 12879 5722 12886 12891
+ 300 6154
+ 516 12893
+ 357 6159
+ 586 12895
= 12896 728
= 12895 1
+ 300 6153
+ 510 12899
+ 357 6158
+ 581 12901
= 12902 693
spec 7708 303 7709
refl 12900
law 12905
subst 12903 12899 12871 12904 12906
spec 7722 6153 7723
subst 12898 12900 12872 12907 12908
refl 12894
law 12910
subst 12897 12893 12872 12909 12911
+ 6160 1
= 12913 7688
spec 3679 300 3680
spec 12914 6154 12915
subst 12870 12894 12873 12912 12916
subst 12870 12873 5722 12892 12917
refl 12866
law 12919
subst 12869 12865 5722 12918 12920
+ 6161 1
+ 580 12913
= 12922 12923
spec 3724 6155 3725
spec 12924 6154 12925
subst 12864 12866 5723 12921 12926
+ 6156 389
+ 6161 490
= 12929 12922
refl 12928
law 12931
subst 12930 389 6154 6532 12932
+ 1 490
= 10655 12934
refl 10616
law 12936
subst 12935 394 6156 6385 12937
subst 12861 12928 12862 12933 12938
subst 12861 12862 5723 12927 12939
refl 12858
law 12941
subst 12860 10616 5723 12940 12942
+ 1 10655
= 10656 12944
= 10654 1
+ 6547 6545
+ 6552 6550
= 12948 1
+ 6546 6545
+ 517 12950
+ 6551 6550
+ 524 12952
= 12953 735
= 12952 1
+ 520 5716
+ 522 12956
+ 591 756
+ 589 770
= 12958 12959
spec 2662 520 2663
spec 12960 5716 12961
+ 296 6545
+ 522 12963
+ 293 6550
+ 591 12965
= 12966 770
= 12965 1
+ 296 6544
+ 520 12969
+ 293 6549
+ 589 12971
= 12972 756
spec 7118 293 7119
refl 12970
law 12975
subst 12973 12969 5716 12974 12976
spec 7141 6544 7142
subst 12968 12970 12956 12977 12978
refl 12964
law 12980
subst 12967 12963 12956 12979 12981
+ 6551 1
= 12983 7126
spec 3634 296 3635
spec 12984 6545 12985
subst 12955 12964 12957 12982 12986
subst 12955 12957 5718 12962 12987
refl 12951
law 12989
subst 12954 12950 5718 12988 12990
+ 6552 1
+ 524 12983
= 12992 12993
spec 3664 6546 3665
spec 12994 6545 12995
subst 12949 12951 5719 12991 12996
+ 6547 378
+ 6552 487
= 12999 12992
refl 12998
law 13001
subst 13000 378 6545 6898 13002
+ 1 487
= 10654 13004
refl 10615
law 13006
subst 13005 383 6547 6767 13007
subst 12946 12998 12947 13003 13008
subst 12946 12947 5719 12997 13009
refl 10617
law 13011
subst 12945 10615 5719 13010 13012
subst 12857 12858 5724 12943 13013
subst 12857 5724 2022 6148 13014
refl 10621
law 13016
subst 12856 10617 2022 13015 13017
subst 12589 12713 12590 12854 13018
subst 12589 12590 12121 12712 13019
refl 12586
law 13021
subst 12588 10621 12121 13020 13022
+ 1 10660
= 10661 13024
refl 10623
law 13026
subst 13025 346 2031 5699 13027
subst 10662 12586 12122 13023 13028
subst 10662 12122 549 12585 13029
subst 10662 549 10663 12113 13030
subst 10662 10663 10624 10679 13031
mp 10625 10653 13032
intro 13033
+ 52 10670
+ 10668 13035
+ 10657 3752
+ 10656 13037
= 13036 13038
= 1 416
subst 13040 307 314 329 10289
+ 4003 454
+ 10666 13042
+ 10657 10670
+ 13043 13044
+ 491 4034
+ 10654 13046
+ 13047 13044
= 13045 13048
+ 4152 444
+ 491 454
+ 13050 13051
+ 13052 13044
+ 488 4440
+ 13054 13051
+ 13055 13044
= 13053 13056
+ 383 401
+ 394 404
+ 13058 13059
+ 10618 10612
+ 13060 13061
refl 13062
law 13063
subst 13057 382 377 10327 13064
subst 13049 393 388 10317 13065
subst 13039 314 307 13041 13066
mp 10622 13034 13067
mp 350 10607 13068
intro 13069
mp 10606 329 13070
intro 13071
gen 13072
mp 317 329 13073
intro 13074
dne 13075
mp 353 10601 13076
intro 13077
mp 327 10566 13078
intro 13079
intro 13080
intro 13081
intro 13082
intro 13083
gen 13084
gen 13085
gen 13086
gen 13087
gen 13088
gen 13089
gen 13090
gen 13091
gen 13092
gen 13093
gen 13094
gen 13095
intro 13096
= 17 1
imp 13098 89
= 246 5
imp 13100 89
all 13101
imp 13102 89
imp 13099 13103
imp 121 13104
spec 198 5 329
spec 13105 1 13106
mp 108 13107 329
* 112 294
+ 13109 251
s 13110
+ 13111 1
= 13112 5
imp 13113 89
all 13114
imp 13115 89
= 252 1
imp 13117 89
imp 13116 13118
spec 177 234 329
spec 13119 237 13120
mp 278 13121 329
* 1 127
+ 13123 232
+ 254 235
= 13124 13125
= 1 17
refl 5
law 13128
subst 13127 5 1 329 13129
+ 235 233
refl 13131
law 13132
subst 13126 1 5 13130 13133
mp 238 13122 13134
intro 13135
mp 175 13108 13136
intro 13137
s 127
+ 13139 1
= 13140 294
imp 13141 89
all 13142
imp 13143 89
+ 13109 254
+ 13145 1
* 112 127
+ 6240 13147
= 13146 13148
imp 13149 89
all 13150
imp 13151 89
imp 13152 121
imp 13144 13153
+ 6353 1
= 13155 6472
imp 13156 89
all 13157
imp 13158 89
imp 13159 108
imp 10353 13160
all 13161
= 246 298
imp 13163 89
all 13164
imp 13165 89
+ 6397 232
+ 13167 1
+ 10369 255
= 13168 13169
imp 13170 89
all 13171
imp 13172 89
imp 13173 108
imp 13166 13174
all 13175
all 13176
spec 271 112 329
spec 13177 17 13178
spec 13162 5 13179
spec 13154 1 13180
mp 250 13181 329
= 253 273
imp 13183 89
all 13184
imp 13185 89
+ 13110 1
= 13187 13111
imp 13188 89
all 13189
imp 13190 89
= 13187 5
imp 13192 89
all 13193
imp 13194 89
imp 13116 13195
imp 13191 13196
* 127 291
+ 13198 13109
+ 13199 1
= 13200 17
imp 13201 89
all 13202
imp 13203 89
= 13200 5
imp 13205 89
all 13206
imp 13207 89
imp 108 13208
imp 13204 13209
all 13210
s 234
spec 125 234 329
spec 13211 13212 13213
spec 13197 237 13214
spec 102 234 329
mp 13186 13215 13216
mp 278 13217 329
mp 260 13182 13218
mp 108 13138 13219
intro 13220
intro 13221
gen 13222
gen 13223
gen 13224
gen 13225
mp 290 13097 13226
intro 13227
imp 238 89
imp 13118 13116
imp 13195 13230
spec 198 234 329
spec 13231 237 13232
mp 260 13233 329
imp 13103 13099
spec 177 5 329
spec 13235 1 13236
mp 174 13237 329
= 127 112
imp 13239 89
+ 251 235
+ 13123 255
= 13241 13242
imp 13243 13098
imp 13240 13244
= 294 127
imp 13246 89
+ 6240 13123
* 1 294
+ 13249 254
= 13248 13250
imp 13251 104
imp 13247 13252
all 13253
= 291 17
imp 13255 89
+ 6392 233
+ 4152 236
= 13257 13258
imp 13259 104
imp 13256 13260
all 13261
all 13262
spec 243 112 329
spec 13263 17 13264
spec 13254 5 13265
spec 13245 1 13266
mp 231 13267 329
mp 238 13268 329
mp 104 13238 13269
intro 13270
mp 13229 13234 13271
intro 13272
imp 121 13152
imp 13144 13274
imp 108 13159
imp 10353 13276
all 13277
imp 108 13173
imp 13166 13279
all 13280
all 13281
spec 265 112 329
spec 13282 17 13283
spec 13278 5 13284
spec 13275 1 13285
mp 250 13286 329
= 25 156
imp 13288 89
all 13289
imp 13290 89
= 113 245
imp 13292 89
all 13293
imp 13294 89
imp 13103 121
imp 13295 13296
= 128 17
imp 13298 89
all 13299
imp 13300 89
= 128 5
imp 13302 89
all 13303
imp 13304 89
imp 108 13305
imp 13301 13306
all 13307
spec 125 5 329
spec 13308 6 13309
spec 13297 1 13310
spec 102 5 329
mp 13291 13311 13312
mp 174 13313 329
mp 108 13287 13314
mp 260 13273 13315
intro 13316
= 17 112
= 13140 5
imp 13319 89
all 13320
imp 13321 89
= 112 1
imp 13323 89
imp 13322 13324
spec 177 17 329
spec 13325 112 13326
mp 250 13327 329
= 1 127
refl 112
law 13330
subst 13329 112 17 329 13331
mp 13318 13328 13332
intro 13333
mp 231 13317 13334
intro 13335
intro 13336
gen 13337
gen 13338
gen 13339
gen 13340
mp 284 13228 13341
intro 13342
+ 112 181
= 13344 127
+ 255 232
+ 208 13346
= 13347 252
+ 209 13346
= 13349 256
+ 13147 251
+ 219 13351
+ 13352 1
+ 221 13351
= 13353 13354
imp 13355 89
all 13356
imp 13357 89
* 127 6
+ 13359 1
= 13360 219
imp 13361 89
all 13362
imp 13363 89
imp 13364 132
* 294 6
+ 13366 1
= 13367 221
imp 13368 89
all 13369
imp 13370 89
= 4251 17
imp 13372 89
all 13373
imp 13374 89
imp 13371 13375
all 13376
spec 228 17 329
spec 13377 5 13378
spec 13365 1 13379
mp 225 13380 329
intro 13381
* 127 156
+ 13383 5
+ 13384 1
* 112 156
+ 13386 5
= 13385 13387
imp 13388 89
all 13389
imp 13390 89
+ 13383 1
= 13392 13386
imp 13393 89
all 13394
imp 13395 89
imp 13391 13396
* 294 245
+ 13398 5
+ 13399 1
= 13400 18
imp 13401 89
all 13402
imp 13403 89
+ 13398 1
= 13405 17
imp 13406 89
all 13407
imp 13408 89
imp 13404 13409
all 13410
spec 154 208 329
spec 13411 209 13412
spec 13397 13346 13413
mp 13358 13414 329
mp 225 13382 13415
intro 13416
* 127 294
+ 13418 13109
+ 13386 13419
= 8 13420
imp 13421 89
all 13422
imp 13423 89
= 1 13352
refl 13347
law 13426
subst 13425 13347 252 329 13427
= 1 13354
refl 13349
law 13430
subst 13429 13349 256 329 13431
subst 13208 256 13349 13432 329
subst 13424 252 13347 13428 13433
mp 13358 13417 13434
intro 13435
+ 70 13147
= 13354 13437
+ 127 6
= 1 13439
refl 13344
law 13441
subst 13440 13344 127 329 13442
subst 10427 127 13344 13443 10435
= 13354 1
+ 232 255
+ 5 13446
+ 64 13447
* 5 13344
+ 13449 255
* 17 13439
+ 13451 13147
= 1 13452
= 13452 1
+ 5 232
+ 64 13455
+ 13456 255
+ 17 251
+ 236 13458
+ 13459 13147
= 13460 1
+ 13455 255
+ 64 13462
+ 13458 13147
+ 236 13464
+ 236 1
= 13465 13466
+ 13458 1
+ 251 1
+ 17 13469
= 13468 13470
+ 112 8
= 147 13472
all 13473
spec 23 5 329
spec 13474 232 13475
spec 13471 255 13476
refl 13463
law 13478
subst 13467 13462 13447 13477 13479
+ 13459 1
+ 236 13468
= 13481 13482
+ 255 5
+ 13484 1
+ 255 8
= 13485 13486
all 13487
spec 23 64 329
spec 13488 13455 13489
spec 13483 255 13490
subst 13461 13463 13448 13480 13491
+ 1 13147
= 13452 13493
= 13451 1
+ 1 112
+ 51 13496
* 5 13497
+ 51 4237
* 17 13499
= 13500 1
+ 64 232
+ 5 13502
+ 17 13466
+ 236 25
= 13504 13505
+ 5 113
= 13472 13507
all 13508
spec 34 5 329
spec 13509 64 13510
spec 13506 232 13511
* 5 13496
+ 4559 13513
* 17 51
* 17 4237
+ 13515 13516
= 13517 1
+ 5 13513
+ 17 13516
= 13520 25
= 13516 1
+ 59 232
+ 69 251
+ 1 251
= 13524 13525
= 70 233
spec 66 5 329
spec 13527 1 13528
refl 13523
law 13530
subst 13526 59 64 13529 13531
* 112 8
+ 135 4076
= 13533 13534
all 13535
spec 74 5 329
spec 13536 1 13537
spec 72 112 13538
subst 13522 13523 13502 13532 13539
refl 13519
law 13541
subst 13521 13513 13502 13540 13542
+ 1 13516
= 13517 13544
spec 53 5 329
refl 13514
law 13547
subst 13545 4559 5 13546 13548
subst 13518 13519 13503 13543 13549
* 17 666
+ 13515 70
= 13551 13552
spec 13536 51 13537
spec 13553 13496 13554
subst 13501 13514 13503 13550 13555
subst 13501 13503 13456 13512 13556
= 13451 70
= 13439 1
+ 112 666
+ 127 4849
= 13561 1
+ 51 113
+ 51 319
= 13564 666
spec 4224 1 4225
refl 13563
law 13567
subst 13565 113 13496 13566 13568
+ 127 666
+ 51 128
= 13570 13571
+ 294 8
+ 5 4251
= 13573 13574
all 13575
spec 34 112 329
spec 13576 51 13577
spec 13572 1 13578
subst 13562 13563 13497 13569 13579
= 13439 128
= 6 1
+ 1 51
spec 15 1 329
spec 14 51 13584
+ 5 51
= 1 13586
= 13586 1
+ 1 0
s 13589
+ 5 0
s 13591
= 13592 181
add0 1
law 13594
refl 13590
law 13596
subst 13593 13589 1 13595 13597
addS 1 0
law 13599
subst 13588 13590 181 13598 13600
refl 13583
law 13602
subst 13587 13583 181 13601 13603
subst 13582 13583 666 13585 13604
subst 13581 181 666 13605 13442
subst 13559 13560 13497 13580 13606
refl 13449
law 13608
subst 13558 13344 13497 13607 13609
subst 13495 13498 13456 13557 13610
refl 13450
law 13612
subst 13494 13449 13456 13611 13613
subst 13454 13457 13448 13492 13614
subst 13453 13450 13448 13615 13613
+ 64 5
+ 13617 13446
+ 236 17
+ 13619 1
= 13620 13505
spec 13488 5 13489
spec 13621 13446 13622
+ 13617 13346
+ 13619 13351
= 13625 13620
+ 13147 1
= 13627 13493
spec 15 255 329
spec 13628 232 13629
refl 13624
law 13631
subst 13626 13346 13446 13630 13632
+ 1 13351
= 13354 13634
= 221 1
* 5 666
* 17 4849
= 13638 1
+ 5 64
= 25 42
spec 15 5 329
spec 13641 64 13642
+ 4559 59
+ 13515 69
= 13645 1
+ 5 59
+ 17 69
= 13648 25
refl 13647
law 13650
subst 13649 59 64 13529 13651
+ 1 69
= 13645 13653
refl 13644
law 13655
subst 13654 4559 5 13546 13656
subst 13646 13647 13640 13652 13657
spec 13553 1 13554
subst 13639 13644 13640 13658 13659
subst 13639 13640 13617 13643 13660
= 221 70
refl 209
law 13663
subst 13662 181 666 13605 13664
subst 13636 13637 13617 13661 13665
subst 13635 209 13617 13666 13431
subst 13445 13624 13618 13633 13667
subst 13445 13618 13448 13623 13668
subst 13445 13448 13450 13616 13669
subst 13438 13344 127 13444 13670
mp 13350 13436 13671
intro 13672
+ 4076 251
= 13352 13674
= 13352 1
+ 17 255
+ 232 13677
+ 233 13678
* 17 13344
+ 13680 232
* 112 13439
+ 13682 251
= 1 13683
= 13683 1
+ 233 13677
+ 13686 232
+ 112 13147
+ 232 13688
+ 13689 251
= 13690 1
+ 13677 232
+ 233 13692
+ 13688 251
+ 232 13694
+ 232 1
= 13695 13696
= 13694 1
+ 17 13446
+ 112 13469
+ 251 113
= 13700 13701
+ 127 8
+ 5 128
= 13703 13704
all 13705
spec 34 17 329
spec 13706 232 13707
spec 13702 255 13708
+ 17 13346
+ 112 13351
= 13711 113
refl 13710
law 13713
subst 13712 13346 13446 13630 13714
+ 13688 1
+ 112 13627
= 13716 13717
+ 319 1
= 13719 13703
all 13720
spec 23 17 329
spec 13721 255 13722
spec 13718 232 13723
subst 13698 13710 13699 13715 13724
subst 13698 13699 13678 13709 13725
refl 13693
law 13727
subst 13697 13692 13678 13726 13728
+ 13689 1
+ 232 13716
= 13730 13731
+ 251 5
+ 13733 1
+ 251 8
= 13734 13735
all 13736
spec 23 233 329
spec 13737 13677 13738
spec 13732 232 13739
subst 13691 13693 13679 13729 13740
= 13683 13525
= 13682 1
* 17 13497
* 112 13499
= 13745 1
+ 233 255
+ 17 13747
+ 112 13696
+ 232 113
= 13749 13750
spec 13706 233 13707
spec 13751 255 13752
* 17 13496
+ 13515 13754
* 112 51
* 112 4237
+ 13756 13757
= 13758 1
+ 17 13754
+ 112 13757
= 13761 113
= 13757 1
+ 70 255
+ 135 13147
= 13765 13493
= 4076 235
spec 66 17 329
spec 13767 1 13768
refl 13764
law 13770
subst 13766 70 233 13769 13771
* 127 8
+ 4084 4031
= 13773 13774
all 13775
spec 74 17 329
spec 13776 1 13777
spec 13535 112 13778
subst 13763 13764 13747 13772 13779
refl 13760
law 13781
subst 13762 13754 13747 13780 13782
+ 1 13757
= 13758 13784
spec 53 17 329
refl 13755
law 13787
subst 13785 13515 17 13786 13788
subst 13759 13760 13748 13783 13789
* 112 666
+ 13756 4076
= 13791 13792
spec 13776 51 13777
spec 13793 13496 13794
subst 13746 13755 13748 13790 13795
subst 13746 13748 13686 13753 13796
= 13682 4076
refl 13680
law 13799
subst 13798 13344 13497 13607 13800
subst 13743 13744 13686 13797 13801
refl 13681
law 13803
subst 13742 13680 13686 13802 13804
subst 13685 13687 13679 13741 13805
subst 13684 13681 13679 13806 13804
+ 233 17
+ 13808 13446
+ 232 112
+ 251 13147
+ 13810 13811
= 13812 1
+ 233 13699
+ 112 13811
+ 232 13815
= 13816 13696
refl 13814
law 13818
subst 13817 13699 13678 13709 13819
+ 13810 1
= 13821 13750
spec 13737 17 13738
spec 13822 13446 13823
subst 13813 13814 13679 13820 13824
+ 13808 13346
+ 13810 13351
= 13827 13821
refl 13826
law 13829
subst 13828 13346 13446 13630 13830
= 13352 13634
= 219 1
* 112 4849
= 13834 1
+ 17 233
= 113 13496
spec 15 17 329
spec 13837 233 13838
+ 13756 135
= 13840 1
+ 17 70
+ 112 135
= 13843 113
refl 13842
law 13845
subst 13844 70 233 13769 13846
+ 1 135
= 13840 13848
refl 13552
law 13850
subst 13849 13515 17 13786 13851
subst 13841 13842 13836 13847 13852
spec 13793 1 13794
subst 13835 13552 13836 13853 13854
subst 13835 13836 13808 13839 13855
= 219 4076
refl 208
law 13858
subst 13857 181 666 13605 13859
subst 13833 13551 13808 13856 13860
subst 13832 208 13808 13861 13427
subst 13676 13826 13809 13831 13862
subst 13676 13809 13679 13825 13863
subst 13676 13679 13681 13807 13864
subst 13675 13344 127 13444 13865
mp 13348 13673 13866
intro 13867
+ 13139 5
= 1 13869
= 13869 1
+ 51 112
+ 13872 1
+ 51 127
+ 13874 5
= 13875 1
+ 13874 1
= 13877 13571
spec 5108 112 5109
spec 13878 1 13879
subst 13876 13563 13497 13569 13880
= 13869 13
= 13139 1
+ 112 51
spec 4224 51 4225
+ 127 51
= 1 13886
= 13886 1
+ 112 0
s 13889
+ 127 0
s 13891
= 13892 181
add0 112
law 13894
refl 13890
law 13896
subst 13893 13889 112 13895 13897
addS 112 0
law 13899
subst 13888 13890 245 13898 13900
refl 13884
law 13902
subst 13887 13884 245 13901 13903
subst 13883 13884 13872 13885 13904
refl 246
law 13906
subst 13882 245 13872 13905 13907
subst 13871 13873 13497 13881 13908
subst 13870 246 13497 13909 13907
subst 13559 13497 246 13910 13607
subst 13559 246 127 329 13911
mp 13345 13868 13912
mp 117 329 13913
intro 13914
gen 13915
mp 249 329 13916
intro 13917
dne 13918
intro 13919
intro 13920
gen 13921
gen 13922
gen 13923
gen 13924
mp 272 13343 13925
intro 13926
+ 6393 13147
= 13187 13928
imp 13929 89
all 13930
imp 13931 89
+ 6398 13418
= 13200 13933
imp 13934 89
all 13935
imp 13936 89
* 1 6
+ 13110 13938
= 13939 13928
spec 13935 13938 329
+ 4031 13109
* 5 156
+ 13942 13943
+ 4076 13418
= 13944 13945
+ 294 156
= 1 13947
refl 13439
law 13949
subst 13948 13439 294 329 13950
subst 10444 294 13439 13951 10451
* 127 13947
+ 13953 13249
+ 13954 13943
* 1 13947
+ 13956 13418
= 13955 13957
= 1 112
= 1 319
refl 113
law 13961
subst 13960 113 17 329 13962
refl 17
law 13964
subst 13959 17 113 13963 13965
* 319 294
+ 13953 13967
+ 13968 13943
= 13969 1
+ 13147 13147
+ 112 13971
+ 232 13972
+ 13123 13973
+ 64 13974
+ 1 13975
* 113 13439
+ 13977 13147
* 319 13947
+ 13979 13418
= 1 13980
= 13980 1
+ 13123 13689
+ 64 13983
+ 1 13984
+ 13985 13147
+ 127 13418
+ 251 13987
+ 6240 13988
+ 236 13989
+ 5 13990
+ 13991 13418
= 13992 1
+ 13984 13147
+ 1 13994
+ 13990 13418
+ 5 13996
= 13997 8
= 13996 1
+ 13983 13147
+ 64 14000
+ 13989 13418
+ 236 14002
= 14003 13466
= 14002 1
+ 13689 13147
+ 13123 14006
+ 13988 13418
+ 6240 14008
+ 6240 1
= 14009 14010
= 14008 1
+ 13688 13147
+ 232 14013
+ 13987 13418
+ 251 14015
= 14016 13469
+ 13987 1
+ 13418 1
+ 127 14019
= 14018 14020
+ 294 5
+ 14022 1
= 14023 13573
all 14024
spec 23 112 329
spec 14025 13147 14026
spec 14021 13147 14027
refl 14014
law 14029
subst 14017 14013 13972 14028 14030
+ 13988 1
+ 251 14018
= 14032 14033
+ 13109 5
+ 14035 1
+ 13109 8
= 14036 14037
all 14038
spec 23 232 329
spec 14039 13688 14040
spec 14034 13147 14041
subst 14012 14014 13973 14031 14042
refl 14007
law 14044
subst 14011 14006 13973 14043 14045
+ 13989 1
+ 6240 14032
= 14047 14048
+ 6241 5
+ 14050 1
+ 6241 8
= 14051 14052
all 14053
spec 23 13123 329
spec 14054 13689 14055
spec 14049 13147 14056
subst 14005 14007 13974 14046 14057
refl 14001
law 14059
subst 14004 14000 13974 14058 14060
+ 13990 1
+ 236 14047
= 14062 14063
spec 13488 13983 13489
spec 14064 13147 14065
subst 13999 14001 13975 14061 14066
refl 13995
law 14068
subst 13998 13994 13975 14067 14069
+ 13991 1
+ 5 14062
= 14071 14072
spec 22 13984 8007
spec 14073 13147 14074
subst 13993 13995 13976 14070 14075
+ 1 13418
= 13980 14077
= 13979 1
* 13496 13499
+ 51 4239
* 4237 14081
= 14082 1
+ 64 13123
+ 1 14084
+ 14085 13689
+ 236 6240
+ 5 14087
+ 14088 13988
= 14089 1
+ 14084 13689
+ 1 14091
+ 14087 13988
+ 5 14093
= 14094 8
+ 14087 1
+ 236 14010
= 14096 14097
spec 13488 13123 13489
spec 14098 13689 14099
refl 14092
law 14101
subst 14095 14091 13984 14100 14102
+ 14088 1
+ 5 14096
= 14104 14105
spec 22 14084 8007
spec 14106 13689 14107
subst 14090 14092 13985 14103 14108
* 1 13499
+ 14110 13745
* 5 14081
* 127 14081
+ 14112 14113
= 14114 1
+ 14085 13745
+ 14088 14113
= 14117 14104
= 14113 1
+ 232 13147
+ 112 14120
+ 127 13469
+ 251 128
= 14122 14123
spec 13576 232 13577
spec 14124 13147 14125
* 127 51
* 127 4239
+ 14127 14128
= 14129 1
+ 127 14128
= 14131 128
= 14128 1
+ 133 13418
= 14134 14077
= 4031 13123
spec 66 112 329
spec 14136 5 14137
refl 13765
law 14139
subst 14135 135 232 14138 14140
* 127 25
+ 133 4031
= 14142 14143
* 294 8
+ 391 4000
= 14145 14146
all 14147
spec 74 112 329
spec 14148 5 14149
spec 14144 127 14150
subst 14133 13765 14120 14141 14151
refl 13761
law 14153
subst 14132 13757 14120 14152 14154
+ 1 14128
= 14129 14156
spec 53 112 329
refl 13758
law 14159
subst 14157 13756 112 14158 14160
subst 14130 13761 14121 14155 14161
* 127 666
+ 14127 4031
= 14163 14164
spec 14148 51 14149
spec 14165 4237 14166
subst 14119 13758 14121 14162 14167
subst 14119 14121 13689 14126 14168
refl 14116
law 14170
subst 14118 13745 13689 14169 14171
+ 1 14113
= 14114 14173
= 14112 1
* 1 4237
+ 52 14176
* 5 4239
+ 4559 14178
= 14179 1
+ 1 14176
+ 5 14178
= 14182 8
* 5 25
+ 236 59
= 14184 14185
spec 74 1 329
spec 73 5 14187
spec 14186 127 14188
refl 14181
law 14190
subst 14183 14176 14084 14189 14191
+ 1 14178
= 14179 14193
refl 14177
law 14195
subst 14194 52 1 4824 14196
subst 14180 14181 14085 14192 14197
= 13637 13644
spec 73 51 14187
spec 14199 4237 14200
subst 14175 14177 14085 14198 14201
refl 14111
law 14203
subst 14174 14110 14085 14202 14204
subst 14115 14116 14086 14172 14205
* 4237 1
+ 59 4031
= 14207 14208
spec 79 112 4832
spec 14209 13499 14210
subst 14083 14111 14086 14206 14211
subst 14083 14086 13985 14109 14212
* 13496 13439
* 4237 13947
= 14215 14207
= 13947 1
+ 51 17
+ 294 14218
= 14219 1
+ 51 464
= 14221 666
refl 13564
law 14223
subst 14222 319 4237 4255 14224
+ 294 666
+ 51 4251
= 14226 14227
+ 291 8
+ 291 1
+ 5 14230
= 14229 14231
all 14232
spec 34 127 329
spec 14233 51 14234
spec 14228 5 14235
subst 14220 13564 13499 14225 14236
= 13947 4251
= 156 1
spec 13641 51 13642
+ 17 51
= 1 14241
= 14241 1
+ 17 0
s 14244
= 14245 181
add0 5
law 14247
refl 13592
law 14249
subst 14246 13591 5 14248 14250
addS 5 0
law 14252
subst 14243 13592 6 14251 14253
refl 13586
law 14255
subst 14242 13586 6 14254 14256
subst 14239 13586 4849 14240 14257
subst 14238 6 4849 14258 13950
subst 14217 13561 13499 14237 14259
refl 14214
law 14261
subst 14216 13439 13499 14260 14262
= 13979 13956
refl 13977
law 14265
subst 14264 113 13496 13566 14266
subst 14079 14214 14080 14263 14267
subst 14079 14080 13985 14213 14268
refl 13978
law 14270
subst 14078 13977 13985 14269 14271
subst 13982 13986 13976 14076 14272
subst 13981 13978 13976 14273 14271
+ 1 64
+ 13974 14275
+ 13418 13418
+ 127 14277
+ 251 14278
+ 6240 14279
+ 5 236
+ 14280 14281
= 14282 1
+ 64 13973
+ 1 14284
+ 13123 14285
+ 236 14279
+ 5 14287
+ 6240 14288
= 14289 1
+ 13123 14284
+ 1 14291
+ 6240 14287
+ 5 14293
= 14294 8
+ 6240 13466
= 14296 14097
+ 5 6329
= 14052 14298
all 14299
spec 34 13123 329
spec 14300 64 14301
spec 14297 13973 14302
refl 14292
law 14304
subst 14295 14291 13975 14303 14305
+ 6240 8
+ 5 14010
= 14307 14308
spec 14300 1 14301
spec 14309 14284 14310
subst 14290 14292 13976 14306 14311
+ 13973 14275
+ 13123 14313
+ 14279 14281
+ 6240 14315
= 14316 14010
= 14315 1
+ 64 13972
+ 1 14319
+ 232 14320
+ 236 14278
+ 5 14322
+ 251 14323
= 14324 1
+ 232 14319
+ 1 14326
+ 251 14322
+ 5 14328
= 14329 8
+ 251 13466
+ 236 13469
= 14331 14332
+ 13109 1
+ 5 14334
= 14037 14335
all 14336
spec 34 232 329
spec 14337 64 14338
spec 14333 13972 14339
refl 14327
law 14341
subst 14330 14326 14284 14340 14342
+ 5 13469
= 13735 14344
spec 14337 1 14338
spec 14345 14319 14346
subst 14325 14327 14285 14343 14347
+ 13972 14275
+ 232 14349
+ 14278 14281
+ 251 14351
= 14352 13469
= 14351 1
+ 64 13971
+ 1 14355
+ 112 14356
+ 236 14277
+ 5 14358
+ 127 14359
= 14360 1
+ 112 14355
+ 1 14362
+ 127 14358
+ 5 14364
= 14365 8
+ 127 13466
+ 236 128
= 14367 14368
spec 13576 64 13577
spec 14369 13971 14370
refl 14363
law 14372
subst 14366 14362 14319 14371 14373
spec 13576 1 13577
spec 13705 14355 14375
subst 14361 14363 14320 14374 14376
+ 13971 14275
+ 112 14378
+ 14277 14281
+ 127 14380
= 14381 128
= 14380 1
+ 64 13147
+ 1 14384
+ 13147 14385
+ 236 13418
+ 5 14387
+ 13418 14388
= 14389 1
+ 13147 14384
+ 1 14391
+ 13418 14387
+ 5 14393
= 14394 8
+ 13418 13466
+ 236 14019
= 14396 14397
* 294 291
+ 14399 8
+ 14399 1
+ 5 14401
= 14400 14402
all 14403
spec 34 13147 329
spec 14404 64 14405
spec 14398 13147 14406
refl 14392
law 14408
subst 14395 14391 14355 14407 14409
+ 13418 8
+ 5 14019
= 14411 14412
spec 14404 1 14405
spec 14413 14384 14414
subst 14390 14392 14356 14410 14415
+ 13147 14275
+ 13147 14417
+ 13418 14281
+ 13418 14419
= 14420 14019
= 14419 1
+ 13147 64
+ 1 14423
+ 13418 236
+ 5 14425
= 14426 8
= 14019 14077
spec 15 13147 329
spec 14428 64 14429
refl 14424
law 14431
subst 14427 14423 14384 14430 14432
spec 14413 64 14414
subst 14422 14424 14385 14433 14434
refl 14418
law 14436
subst 14421 14417 14385 14435 14437
+ 14277 1
+ 13418 14019
= 14439 14440
+ 14399 5
+ 14442 1
= 14443 14400
all 14444
spec 23 13147 329
spec 14445 13147 14446
spec 14441 14275 14447
subst 14383 14418 14386 14438 14448
subst 14383 14386 14356 14416 14449
refl 14379
law 14451
subst 14382 14378 14356 14450 14452
+ 14278 1
+ 127 14439
= 14454 14455
spec 14025 13971 14026
spec 14456 14275 14457
subst 14354 14379 14357 14453 14458
subst 14354 14357 14320 14377 14459
refl 14350
law 14461
subst 14353 14349 14320 14460 14462
+ 14279 1
+ 251 14454
= 14464 14465
spec 14039 13972 14040
spec 14466 14275 14467
subst 14318 14350 14321 14463 14468
subst 14318 14321 14285 14348 14469
refl 14314
law 14471
subst 14317 14313 14285 14470 14472
+ 14280 1
+ 6240 14464
= 14474 14475
spec 14054 13973 14055
spec 14476 14275 14477
subst 14283 14314 14286 14473 14478
subst 14283 14286 13976 14312 14479
+ 13974 13938
+ 14280 13943
= 14482 14474
= 13943 1
* 1 4849
* 5 14218
= 14486 1
+ 52 64
+ 4559 236
+ 1 236
= 14489 14490
refl 14488
law 14492
subst 14491 52 1 4824 14493
spec 14199 5 14200
subst 14487 14488 14275 14494 14495
= 13943 59
refl 13938
law 14498
subst 14497 6 4849 14258 14499
subst 14484 14485 14275 14496 14500
refl 14481
law 14502
subst 14483 13938 14275 14501 14503
+ 1 13943
= 13969 14505
* 113 127
+ 13682 14507
= 13968 1
+ 13123 13147
+ 13689 14510
+ 6240 13418
+ 13988 14512
= 14513 1
+ 13123 13972
+ 232 14515
+ 251 14010
+ 6240 13469
= 14517 14518
spec 14337 13123 14338
spec 14519 13972 14520
+ 13688 14510
+ 232 14522
+ 13987 14512
+ 251 14524
= 14525 13469
= 14524 1
+ 13123 13971
+ 112 14528
+ 127 14010
+ 6240 128
= 14530 14531
spec 13576 13123 13577
spec 14532 13971 14533
+ 13147 14510
+ 112 14535
+ 13418 14512
+ 127 14537
= 14538 128
+ 13418 14010
+ 6240 14019
= 14540 14541
spec 14404 13123 14405
spec 14542 13147 14543
refl 14536
law 14545
subst 14539 14535 14528 14544 14546
spec 14021 14510 14027
subst 14527 14536 14529 14547 14548
subst 14527 14529 14515 14534 14549
refl 14523
law 14551
subst 14526 14522 14515 14550 14552
spec 14034 14510 14041
subst 14514 14523 14516 14553 14554
subst 14514 14516 13974 14521 14555
+ 13689 14507
+ 13988 13967
= 14558 14032
= 13967 1
* 13496 127
spec 14209 127 14210
= 13967 13249
refl 14507
law 14564
subst 14563 113 13496 13566 14565
subst 14560 14561 14510 14562 14566
refl 14557
law 14568
subst 14559 14507 14510 14567 14569
+ 1 13967
= 13968 14571
= 13953 1
= 13953 4031
refl 13682
law 14575
subst 14574 13439 13499 14260 14576
subst 14573 13745 13689 14169 14577
refl 14508
law 14579
subst 14572 13682 13689 14578 14580
subst 14509 14557 14511 14570 14581
subst 14509 14511 13974 14556 14582
+ 14508 13938
refl 14584
law 14585
subst 14506 14508 13974 14583 14586
subst 13970 14481 14276 14504 14587
subst 13970 14276 13976 14480 14588
subst 13970 13976 13978 14274 14589
subst 13958 113 17 13966 14590
subst 13946 13439 294 13952 14591
mp 13940 13941 14592
intro 14593
mp 13937 329 14594
intro 14595
gen 14596
mp 116 329 14597
intro 14598
dne 14599
intro 14600
mp 13345 14601 13912
mp 13932 329 14602
intro 14603
gen 14604
mp 249 329 14605
intro 14606
dne 14607
intro 14608
intro 14609
gen 14610
gen 14611
gen 14612
gen 14613
mp 266 13927 14614
intro 14615
imp 132 89
= 113 127
imp 14618 89
all 14619
imp 14620 89
imp 13318 89
+ 233 232
+ 236 235
= 14623 14624
spec 186 1 329
mp 180 14626 329
+ 127 181
= 14628 294
* 112 181
+ 14630 13811
+ 208 13811
= 14631 14632
= 14630 208
* 127 181
= 14635 14630
imp 14636 13239
* 294 181
= 14638 209
= 294 5
imp 14639 14640
all 14641
spec 217 112 329
spec 14642 17 14643
spec 14637 1 14644
= 13360 220
= 13359 219
imp 14646 14647
* 294 156
+ 14649 1
= 14650 8
= 14649 5
imp 14651 14652
all 14653
spec 40 14630 329
spec 14654 208 14655
spec 14648 13811 14656
mp 14633 14657 329
mp 14634 14645 14658
intro 14659
+ 13109 13418
+ 13359 14661
= 14662 1
* 112 14628
+ 251 14664
+ 294 6
* 127 14666
+ 13109 14667
= 14668 1
* 17 14628
+ 13147 14670
* 112 14666
+ 13418 14672
= 14673 1
+ 17 13811
+ 233 14675
+ 219 14661
= 1 14677
= 14677 1
+ 13808 13811
spec 13822 13811 13823
+ 1 14661
= 14677 14682
refl 14632
law 14684
subst 14683 208 13808 13861 14685
subst 14679 14680 14676 14681 14686
subst 14678 14632 14676 14687 14685
+ 233 13458
+ 13147 14689
+ 112 13109
+ 232 14691
+ 13418 14692
= 14693 1
+ 13147 13458
+ 233 14695
+ 13418 14691
+ 232 14697
= 14698 13696
= 14697 1
+ 17 13351
+ 112 13419
= 14702 113
spec 14428 251 14429
refl 14701
law 14705
subst 14703 13351 13811 14704 14706
+ 13418 113
+ 112 14019
= 14708 14709
spec 14404 17 14405
spec 14710 251 14711
subst 14700 14701 14675 14707 14712
refl 14696
law 14714
subst 14699 14695 14675 14713 14715
+ 13418 13696
+ 232 14019
= 14717 14718
spec 14404 233 14405
spec 14719 13458 14720
subst 14694 14696 14676 14716 14721
= 14673 14019
= 14672 1
+ 51 4223
* 17 14725
+ 5 294
+ 51 14727
* 112 14728
= 14729 1
+ 233 251
+ 17 14731
spec 13751 251 13752
* 17 4223
+ 13515 14734
* 112 14727
+ 13756 14736
= 14737 1
+ 17 14734
+ 112 14736
= 14740 113
= 14736 1
+ 70 251
+ 135 13109
+ 1 13109
= 14744 14745
refl 14743
law 14747
subst 14746 70 233 13769 14748
spec 13535 127 13778
subst 14742 14743 14731 14749 14750
refl 14739
law 14752
subst 14741 14734 14731 14751 14753
+ 1 14736
= 14737 14755
refl 14735
law 14757
subst 14756 13515 17 13786 14758
subst 14738 14739 14732 14754 14759
spec 13793 4223 13794
subst 14730 14735 14732 14760 14761
subst 14730 14732 14689 14733 14762
= 14672 4076
= 14666 1
+ 294 4849
= 14766 1
+ 51 14022
= 14768 666
spec 4253 1 4254
refl 13571
law 14771
subst 14769 128 4223 14770 14772
spec 14228 1 14235
subst 14767 13571 14725 14773 14774
= 14666 4251
refl 14628
law 14777
subst 14776 181 666 13605 14778
subst 14765 13570 14725 14775 14779
refl 14670
law 14781
subst 14764 14628 14725 14780 14782
subst 14724 14726 14689 14763 14783
refl 14671
law 14785
subst 14723 14670 14689 14784 14786
subst 14674 14690 14676 14722 14787
subst 14674 14676 14632 14688 14788
+ 13109 4031
+ 13418 4076
= 14790 14791
= 1 14666
subst 14793 14628 294 329 14778
subst 14792 294 14628 14794 329
subst 14669 14671 14632 14789 14795
+ 251 13688
+ 235 14797
= 1 14668
+ 235 13688
+ 251 14800
+ 254 1
+ 13109 14802
+ 254 14334
= 14803 14804
+ 13198 8
+ 13198 1
+ 5 14807
= 14806 14808
all 14809
spec 34 251 329
spec 14810 235 14811
spec 14805 13688 14812
= 14668 14334
= 14667 1
* 112 14725
* 127 14728
= 14817 1
+ 235 13147
+ 112 14819
+ 127 14802
+ 254 128
= 14821 14822
spec 13576 235 13577
spec 14823 13147 14824
* 112 4223
+ 13756 14826
* 127 14727
+ 14127 14828
= 14829 1
+ 112 14826
+ 127 14828
= 14832 128
= 14828 1
+ 4076 13147
+ 4084 13418
= 14836 14077
spec 14136 1 14137
refl 14835
law 14839
subst 14837 4076 235 14838 14840
spec 14148 1 14149
spec 13775 127 14842
subst 14834 14835 14819 14841 14843
refl 14831
law 14845
subst 14833 14826 14819 14844 14846
+ 1 14828
= 14829 14848
refl 14827
law 14850
subst 14849 13756 112 14158 14851
subst 14830 14831 14820 14847 14852
spec 14165 4223 14166
subst 14818 14827 14820 14853 14854
subst 14818 14820 14800 14825 14855
= 14667 4031
refl 14664
law 14858
subst 14857 14628 14725 14780 14859
subst 14815 14816 14800 14856 14860
refl 14665
law 14862
subst 14814 14664 14800 14861 14863
subst 14669 14801 14798 14813 14864
subst 14799 14665 14798 14865 14863
+ 235 112
+ 14867 13811
+ 254 127
+ 14869 14661
= 14870 1
+ 235 13815
+ 127 14661
+ 254 14873
= 14874 14802
+ 127 14334
+ 13109 128
= 14876 14877
spec 13576 251 13577
spec 14878 13147 14879
refl 14872
law 14881
subst 14875 13815 14797 14880 14882
+ 14869 1
= 14884 14822
+ 6393 5
+ 14886 1
+ 6393 8
= 14887 14888
all 14889
spec 23 235 329
spec 14890 112 14891
spec 14885 13811 14892
subst 14871 14872 14798 14883 14893
= 14662 14682
= 13359 1
* 127 4849
= 14897 1
+ 112 235
spec 4224 235 4225
+ 14127 4084
= 14901 1
+ 112 4076
+ 127 4084
= 14904 128
refl 14903
law 14906
subst 14905 4076 235 14838 14907
+ 1 4084
= 14901 14909
refl 13792
law 14911
subst 14910 13756 112 14158 14912
subst 14902 14903 14899 14908 14913
spec 14165 1 14166
subst 14898 13792 14899 14914 14915
subst 14898 14899 14867 14900 14916
= 13359 4031
refl 14630
law 14919
subst 14918 181 666 13605 14920
subst 14896 13791 14867 14917 14921
refl 14631
law 14923
subst 14895 14630 14867 14922 14924
subst 14663 14868 14798 14894 14925
subst 14663 14798 14665 14866 14926
subst 14663 14665 14632 14796 14927
mp 14633 14660 14928
intro 14929
= 4251 291
= 1 6
subst 13127 5 181 329 13129
refl 181
law 14934
subst 14932 181 5 14933 14935
subst 14931 5 181 14936 329
mp 14629 14930 14937
mp 230 329 14938
intro 14939
gen 14940
mp 184 14627 14941
intro 14942
dne 14943
intro 14944
= 112 127
= 127 1
= 127 128
= 1 5
refl 1
law 14950
subst 14949 1 0 329 14951
= 1 13891
refl 13889
law 14954
subst 14953 13889 112 13895 14955
subst 14948 0 1 14952 14956
subst 14947 113 127 329 14957
mp 14946 329 14958
intro 14959
mp 180 14945 14960
mp 37 329 14961
intro 14962
gen 14963
mp 14620 329 14964
intro 14965
dne 14966
intro 14967
+ 232 251
= 14969 1
+ 255 254
= 1 14971
+ 255 1
+ 1 255
= 14973 14974
spec 15 236 329
spec 14975 235 14976
refl 14624
law 14978
subst 14972 14624 237 14977 14979
subst 13117 237 14624 14980 329
= 1 252
= 13469 13525
spec 15 232 329
spec 14983 233 14984
refl 234
law 14986
subst 14982 234 14623 14985 14987
subst 14970 234 14624 14981 14988
mp 14625 14968 14989
intro 14990
subst 13959 17 112 329 13965
mp 230 329 14992
intro 14993
mp 14622 14991 14994
intro 14995
= 4251 5
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
= 8 294
imp 15002 89
all 15003
imp 15004 89
imp 15001 15005
spec 194 112 329
spec 15006 17 15007
mp 14617 15008 329
mp 14621 14996 15009
mp 104 329 15010
intro 15011
+ 294 181
= 15013 127
+ 13109 6393
+ 208 15015
+ 14630 15015
= 15016 15017
= 208 14630
= 14630 14635
imp 15020 14946
= 14635 209
= 127 5
imp 15022 15023
all 15024
spec 217 17 329
spec 15025 112 15026
spec 15021 1 15027
= 220 13360
= 219 13359
imp 15029 15030
= 13392 8
= 13383 5
imp 15032 15033
all 15034
spec 40 208 329
spec 15035 14630 15036
spec 15031 15015 15037
mp 15018 15038 329
mp 15019 15028 15039
subst 13959 17 112 15040 13965
intro 15041
+ 13198 6398
+ 219 15043
= 15044 1
* 17 15013
+ 13109 15046
+ 291 6
* 112 15048
+ 13198 15049
= 15050 1
* 112 15013
+ 6393 15052
* 127 15048
+ 6398 15054
= 15055 1
+ 6393 14691
+ 235 15057
+ 13359 15043
= 1 15059
= 15059 1
+ 6393 13109
+ 14867 15062
+ 6398 13198
+ 14869 15064
= 15065 1
+ 112 15062
+ 235 15067
+ 127 15064
+ 254 15069
= 15070 14802
+ 127 6505
+ 6398 128
= 15072 15073
spec 13576 6393 13577
spec 15074 13109 15075
refl 15068
law 15077
subst 15071 15067 15057 15076 15078
spec 14885 15062 14892
subst 15066 15068 15058 15079 15080
+ 14867 15015
+ 14869 15043
= 15083 14884
+ 1 13198
= 14807 15085
spec 15 13109 329
spec 15086 6393 15087
refl 15082
law 15089
subst 15084 15015 15062 15088 15090
+ 1 15043
= 15059 15092
refl 15017
law 15094
subst 15093 14630 14867 14922 15095
subst 15061 15082 15063 15091 15096
subst 15061 15063 15058 15081 15097
subst 15060 15017 15058 15098 15095
+ 235 14691
+ 6393 15100
+ 6398 14802
+ 254 6505
= 15102 15103
+ 6431 8
+ 6431 1
+ 5 15106
= 15105 15107
all 15108
spec 34 6393 329
spec 15109 235 15110
spec 15104 14691 15111
= 15055 6505
= 15054 1
+ 51 4252
* 112 15115
+ 5 291
+ 51 15117
* 127 15118
= 15119 1
+ 235 13109
+ 112 15121
spec 14823 13109 14824
* 112 4252
+ 13756 15124
* 127 15117
+ 14127 15126
= 15127 1
+ 112 15124
+ 127 15126
= 15130 128
= 15126 1
+ 4076 13109
+ 4084 13198
= 15134 15085
refl 15133
law 15136
subst 15135 4076 235 14838 15137
spec 13775 294 14842
subst 15132 15133 15121 15138 15139
refl 15129
law 15141
subst 15131 15124 15121 15140 15142
+ 1 15126
= 15127 15144
refl 15125
law 15146
subst 15145 13756 112 14158 15147
subst 15128 15129 15122 15143 15148
spec 14165 4252 14166
subst 15120 15125 15122 15149 15150
subst 15120 15122 15100 15123 15151
= 15054 4031
= 15048 1
+ 291 4849
= 15155 1
+ 291 5
+ 51 15157
= 15158 666
+ 1 291
= 14230 15160
spec 15 294 329
spec 15161 1 15162
refl 14227
law 15164
subst 15159 4251 4252 15163 15165
+ 291 666
+ 51 14230
= 15167 15168
+ 298 8
+ 298 1
+ 5 15171
= 15170 15172
all 15173
spec 34 294 329
spec 15174 51 15175
spec 15169 1 15176
subst 15156 14227 15115 15166 15177
= 15048 14230
refl 15013
law 15180
subst 15179 181 666 13605 15181
subst 15154 14226 15115 15178 15182
refl 15052
law 15184
subst 15153 15013 15115 15183 15185
subst 15114 15116 15100 15152 15186
refl 15053
law 15188
subst 15113 15052 15100 15187 15189
subst 15056 15101 15058 15112 15190
subst 15056 15058 15017 15099 15191
+ 13198 4076
+ 6398 4031
= 15193 15194
= 1 15048
subst 15196 15013 127 329 15181
subst 15195 127 15013 15197 329
subst 15051 15053 15017 15192 15198
+ 17 15062
+ 233 15200
= 1 15050
+ 17 6393
+ 233 15203
+ 13109 15204
+ 112 6398
+ 232 15206
+ 13198 15207
= 15208 1
+ 13109 15203
+ 233 15210
+ 13198 15206
+ 232 15212
= 15213 13696
= 15212 1
+ 17 15015
+ 112 15043
= 15217 113
refl 15216
law 15219
subst 15218 15015 15062 15088 15220
+ 13198 113
+ 112 14807
= 15222 15223
* 294 298
+ 15225 8
+ 15225 1
+ 5 15227
= 15226 15228
all 15229
spec 34 13109 329
spec 15230 17 15231
spec 15224 6393 15232
subst 15215 15216 15200 15221 15233
refl 15211
law 15235
subst 15214 15210 15200 15234 15236
+ 13198 13696
+ 232 14807
= 15238 15239
spec 15230 233 15231
spec 15240 15203 15241
subst 15209 15211 15201 15237 15242
= 15050 14807
= 15049 1
* 17 15115
* 112 15118
= 15247 1
+ 233 6393
+ 17 15249
spec 13751 6393 13752
* 17 4252
+ 13515 15252
* 112 15117
+ 13756 15254
= 15255 1
+ 17 15252
+ 112 15254
= 15258 113
= 15254 1
+ 70 6393
+ 135 6398
= 15262 6506
refl 15261
law 15264
subst 15263 70 233 13769 15265
spec 13535 294 13778
subst 15260 15261 15249 15266 15267
refl 15257
law 15269
subst 15259 15252 15249 15268 15270
+ 1 15254
= 15255 15272
refl 15253
law 15274
subst 15273 13515 17 13786 15275
subst 15256 15257 15250 15271 15276
spec 13793 4252 13794
subst 15248 15253 15250 15277 15278
subst 15248 15250 15204 15251 15279
= 15049 4076
refl 15046
law 15282
subst 15281 15013 15115 15183 15283
subst 15245 15246 15204 15280 15284
refl 15047
law 15286
subst 15244 15046 15204 15285 15287
subst 15051 15205 15201 15243 15288
subst 15202 15047 15201 15289 15287
+ 13808 15062
spec 13822 15062 13823
+ 13808 15015
+ 13810 15043
= 15294 13821
refl 15293
law 15296
subst 15295 15015 15062 15088 15297
= 15044 15092
refl 15016
law 15300
subst 15299 208 13808 13861 15301
subst 15045 15293 15291 15298 15302
subst 15045 15291 15201 15292 15303
subst 15045 15201 15047 15290 15304
subst 15045 15047 15017 15199 15305
mp 15018 15042 15306
intro 15307
= 14230 294
subst 15309 5 181 14936 329
mp 15014 15308 15310
mp 230 329 15311
intro 15312
gen 15313
mp 184 14627 15314
intro 15315
dne 15316
intro 15317
= 294 1
= 294 4251
+ 294 0
= 1 15321
add0 127
law 15323
refl 13891
law 15325
subst 15322 13891 127 15324 15326
subst 15320 0 1 14952 15327
subst 15319 128 112 329 15328
mp 13239 329 15329
intro 15330
mp 180 15318 15331
mp 37 329 15332
intro 15333
gen 15334
mp 131 329 15335
intro 15336
dne 15337
mp 104 329 15338
intro 15339
mp 14617 15012 15340
intro 15341
dne 15342
intro 15343
intro 15344
gen 15345
gen 15346
gen 15347
gen 15348
mp 244 14616 15349
intro 15350
imp 117 89
imp 13323 13305
spec 110 17 329
spec 15353 5 15354
imp 14634 230
spec 15025 5 15026
spec 15356 1 15357
+ 221 1
= 15359 219
imp 15360 89
all 15361
imp 15362 89
= 13392 5
imp 15364 89
all 15365
imp 15366 89
= 8 13383
imp 15368 89
all 15369
imp 15370 89
imp 15371 13833
imp 15367 15372
spec 202 208 329
spec 15373 209 15374
mp 225 15375 329
= 7 6
imp 15377 89
all 15378
imp 15379 89
= 25 112
imp 15381 89
all 15382
imp 15383 89
+ 13386 1
= 15385 4084
imp 15386 89
all 15387
imp 15388 89
imp 174 15389
imp 14621 15390
= 128 294
imp 15392 89
all 15393
imp 15394 89
= 134 391
imp 15396 89
all 15397
imp 15398 89
imp 108 15399
imp 15395 15400
all 15401
= 4251 112
imp 15403 89
all 15404
imp 15405 89
+ 385 1
= 15407 135
imp 15408 89
all 15409
imp 15410 89
imp 108 15411
imp 15406 15412
all 15413
all 15414
spec 144 5 329
spec 15415 17 15416
spec 15402 181 15417
spec 15391 181 15418
imp 13305 89
= 8 127
imp 15421 89
all 15422
imp 15423 89
imp 15420 15424
spec 194 17 329
spec 15425 5 15426
mp 15352 15427 329
mp 15384 15419 15428
spec 92 181 329
mp 15380 15429 15430
mp 15363 15376 15431
mp 210 15358 15432
mp 37 15355 15433
mp 117 329 15434
intro 15435
mp 117 329 329
intro 15437
mp 15352 15436 15438
intro 15439
dne 15440
intro 15441
gen 15442
gen 15443
gen 15444
mp 229 15351 15445
intro 15446
= 209 208
imp 15019 13318
imp 14621 15449
= 14630 209
= 112 5
imp 15451 15452
imp 13301 15453
all 15454
spec 214 5 329
spec 15455 17 15456
spec 15450 1 15457
mp 15384 15458 15428
= 1 219
subst 15460 208 209 329 13859
mp 15448 15459 15461
subst 13127 5 17 15462 13129
mp 37 329 15463
intro 15464
imp 132 15356
imp 13375 15024
all 15467
spec 214 17 329
spec 15468 5 15469
spec 15466 1 15470
mp 117 15471 329
mp 210 15472 329
mp 37 329 15473
intro 15474
mp 15352 15465 15475
intro 15476
dne 15477
intro 15478
gen 15479
gen 15480
gen 15481
mp 218 15447 15482
intro 15483
= 13938 0
subst 14947 113 17 329 14957
intro 15486
+ 64 1
= 15488 0
= 13466 0
imp 15490 179
spec 206 64 329
spec 15491 1 15492
+ 236 5
= 15494 1
= 1 13943
mulS 1 5
law 15497
subst 15496 13938 15488 15498 14499
subst 15495 13938 0 329 15499
mp 15489 15493 15500
mp 179 15487 15501
intro 15502
+ 219 13938
+ 219 0
= 15504 15505
= 14505 13589
= 13943 0
imp 15507 15508
* 17 245
+ 1 15510
= 15511 13
= 15510 5
imp 15512 15513
all 15514
spec 46 13938 329
spec 15515 0 15516
spec 15509 219 15517
+ 13383 13943
= 15519 1
* 113 6
* 319 156
= 15522 1
= 13386 1
+ 13383 0
= 1 15525
add0 219
law 15527
refl 15505
law 15529
subst 15526 15505 219 15528 15530
= 1 13383
refl 219
law 15533
subst 15532 219 221 329 15534
subst 15524 219 15505 15531 15535
* 1 156
= 15522 15537
refl 15521
law 15539
subst 15538 113 17 329 15540
subst 15523 221 15505 15536 15541
+ 64 13810
+ 1 15543
= 1 15522
* 13496 4849
* 4237 14218
= 15547 1
+ 14275 13810
+ 14281 1
+ 5 13466
= 15550 15551
spec 22 64 8007
spec 15552 13810 15553
+ 14485 13834
* 127 14218
+ 14486 15556
= 15557 1
+ 14275 13834
+ 14281 15556
= 15560 15550
= 15556 1
+ 112 232
spec 4224 232 4225
+ 14127 133
= 15565 1
+ 127 133
= 15567 128
refl 13843
law 15569
subst 15568 135 232 14138 15570
+ 1 133
= 15565 15572
refl 13840
law 15574
subst 15573 13756 112 14158 15575
subst 15566 13843 15563 15571 15576
spec 14165 5 14166
subst 15562 13840 15563 15577 15578
subst 15562 15563 13810 15564 15579
refl 15559
law 15581
subst 15561 13834 13810 15580 15582
+ 1 15556
= 15557 15584
refl 15555
law 15586
subst 15585 14485 14275 14496 15587
subst 15558 15559 15549 15583 15588
spec 14209 4849 14210
subst 15548 15555 15549 15589 15590
subst 15548 15549 15544 15554 15591
* 13496 6
* 4237 156
= 15594 14207
refl 15593
law 15596
subst 15595 6 4849 14258 15597
subst 15538 113 13496 13566 15540
subst 15523 15593 15546 15598 15599
subst 15523 15546 15544 15592 15600
subst 15545 15521 15544 15601 15540
+ 13810 14275
+ 251 127
+ 15604 14281
= 15605 1
+ 64 112
+ 1 15607
+ 232 15608
+ 236 127
+ 5 15610
+ 251 15611
= 15612 1
+ 232 15607
+ 1 15614
+ 251 15610
+ 5 15616
= 15617 8
spec 14333 112 14339
refl 15615
law 15620
subst 15618 15614 15543 15619 15621
spec 14345 15607 14346
subst 15613 15615 15544 15622 15623
+ 112 14275
+ 232 15625
+ 127 14281
+ 251 15627
= 15628 13469
= 15627 1
+ 112 64
+ 1 15631
+ 127 236
+ 5 15633
= 15634 8
spec 4224 64 4225
refl 15632
law 15637
subst 15635 15631 15607 15636 15638
spec 13705 64 14375
subst 15630 15632 15608 15639 15640
refl 15626
law 15642
subst 15629 15625 15608 15641 15643
+ 15604 1
= 15645 14123
spec 14039 112 14040
spec 15646 14275 15647
subst 15606 15626 15609 15644 15648
subst 15606 15609 15544 15624 15649
+ 13810 13938
+ 15604 13943
= 15652 15645
refl 15651
law 15654
subst 15653 13938 14275 14501 15655
= 15519 14505
= 13383 1
= 13383 4031
subst 15659 6 4849 14258 15534
subst 15658 13834 13810 15580 15660
refl 15504
law 15662
subst 15657 219 13810 15661 15663
subst 15520 15651 15603 15656 15664
subst 15520 15603 15544 15650 15665
subst 15520 15544 15521 15602 15666
subst 15520 15521 15505 15542 15667
mp 15506 15518 15668
mp 15485 15503 15669
mp 230 329 15670
intro 15671
gen 15672
mp 116 329 15673
intro 15674
dne 15675
intro 15676
intro 15677
gen 15678
gen 15679
gen 15680
mp 215 15484 15681
intro 15682
+ 5 181
= 15684 0
= 181 0
imp 15685 15686
imp 205 15687
all 15688
= 13589 0
= 0 0
imp 15690 15691
ind 205
refl 0
law 15694
intro 15695
mp 15692 15693 15696
= 9 0
nz 8
law 15699
s 18
= 15701 1
+ 17 6
= 1 15703
addS 5 1
law 15705
refl 15684
law 15707
subst 15704 15684 9 15706 15708
subst 15702 15684 0 329 15709
mp 15698 15700 15710
intro 15711
dne 15712
intro 15713
intro 15714
gen 15715
mp 15689 15697 15716
gen 15717
mp 207 15683 15718
intro 15719
= 157 17
imp 15721 89
all 15722
imp 15723 89
spec 169 5 329
= 246 17
imp 15726 89
all 15727
imp 15728 89
imp 108 13103
imp 15729 15730
= 13140 17
imp 15732 89
all 15733
imp 15734 89
imp 108 13322
imp 15735 15736
all 15737
spec 125 6 329
spec 15738 1 15739
spec 15731 5 15740
mp 175 13108 329
mp 174 15741 15742
mp 192 15743 329
mp 15724 15725 15744
intro 15745
dne 15746
intro 15747
intro 15748
gen 15749
gen 15750
mp 203 15720 15751
intro 15752
= 13140 112
imp 15754 89
all 15755
imp 15756 89
spec 15755 1 329
+ 127 17
= 1 15759
refl 146
law 15761
subst 15760 146 17 329 15762
subst 13959 17 146 15763 13965
= 13869 128
subst 13440 13344 13497 13607 13442
subst 13871 13497 13344 15766 13909
subst 15765 181 5 14933 15767
subst 13871 146 17 15764 15768
mp 15726 15758 15769
intro 15770
mp 15757 329 15771
intro 15772
gen 15773
mp 184 14627 15774
intro 15775
dne 15776
mp 15729 329 15777
intro 15778
= 112 113
= 1 13889
add0 17
law 15782
refl 14244
law 15784
subst 15781 14244 17 15783 15785
subst 15780 0 1 14952 15786
subst 13323 25 5 329 15787
mp 37 329 15788
intro 15789
dne 15790
mp 15729 329 15791
intro 15792
mp 180 15779 15793
intro 15794
dne 15795
mp 15729 329 15796
intro 15797
gen 15798
mp 107 329 15799
intro 15800
dne 15801
intro 15802
intro 15803
gen 15804
gen 15805
mp 199 15753 15806
intro 15807
imp 174 89
= 8 156
imp 15810 89
all 15811
imp 15812 89
imp 15809 15813
all 15814
imp 194 15815
all 15816
imp 97 89
imp 204 89
all 15819
imp 15820 89
imp 15818 15821
all 15822
ind 194
spec 97 1 329
mp 97 329 15825
intro 15826
dne 15827
intro 15828
gen 15829
mp 15823 15824 15830
= 25 245
imp 15832 89
all 15833
imp 15834 89
= 8 13139
imp 15836 89
all 15837
imp 15838 89
= 8 112
imp 15840 89
all 15841
imp 15842 89
spec 163 1 329
spec 162 17 15844
imp 121 89
spec 15425 1 329
= 13140 6
imp 15848 89
all 15849
imp 15850 89
imp 13305 15851
spec 163 17 329
spec 15852 1 15853
mp 121 15854 329
subst 13322 181 5 14933 15855
mp 15729 329 15856
intro 15857
mp 15846 15847 15858
mp 15843 15845 15859
subst 15839 181 5 14933 15860
mp 15835 329 15861
intro 15862
gen 15863
mp 184 14627 15864
intro 15865
dne 15866
mp 15813 329 15867
intro 15868
= 8 245
imp 15870 89
all 15871
imp 15872 89
spec 97 6 329
subst 15873 0 1 14952 15874
mp 15813 329 15875
intro 15876
mp 180 15869 15877
intro 15878
dne 15879
intro 15880
gen 15881
intro 15882
gen 15883
mp 15817 15831 15884
mp 195 15808 15885
intro 15886
imp 15686 89
= 6 181
imp 15889 89
all 15890
imp 15891 89
imp 15888 15892
imp 186 15893
all 15894
imp 15691 89
= 0 181
imp 15897 89
all 15898
imp 15899 89
imp 15896 15900
ind 186
mp 15691 329 15695
intro 15903
dne 15904
intro 15905
mp 15901 15902 15906
= 181 181
spec 15890 1 329
mp 15908 15909 14935
intro 15910
intro 15911
intro 15912
gen 15913
mp 15895 15907 15914
mp 187 15887 15915
intro 15916
mp 174 15741 329
spec 110 1 329
spec 109 5 15919
mp 14949 15920 13130
mp 192 15918 15921
mp 15724 15725 15922
intro 15923
intro 15924
gen 15925
gen 15926
mp 178 15917 15927
intro 15928
nz 1
law 15930
= 15684 13591
+ 1 6
= 15933 13589
= 6 0
imp 15934 15935
+ 1 156
= 15937 13
= 156 5
imp 15938 15939
all 15940
spec 46 181 329
spec 15941 0 15942
spec 15936 5 15943
= 15703 1
+ 156 5
= 15946 1
= 1 14244
refl 13591
law 15949
subst 15948 13591 5 14248 15950
subst 15947 5 13591 15951 329
+ 51 13
= 1 15946
+ 14218 5
= 15955 1
+ 51 18
= 15957 666
spec 13641 1 13642
refl 5106
law 15960
subst 15958 8 13 15959 15961
+ 14218 1
+ 51 25
= 15963 15964
spec 5108 5 5109
spec 15965 1 15966
subst 15956 5106 15953 15962 15967
= 15946 13
refl 7
law 15970
subst 15969 6 4849 14258 15971
subst 15947 5105 15953 15968 15972
subst 15954 7 15953 15973 15971
+ 5 666
+ 17 4849
= 15976 1
+ 17 666
= 15978 15964
spec 13509 51 13510
spec 15979 1 15980
subst 15977 5106 15953 15962 15981
= 15703 25
subst 15983 181 666 13605 15708
subst 15945 15975 15953 15982 15984
subst 15945 15953 7 15974 15985
subst 15945 7 13591 15952 15986
mp 15932 15944 15987
mp 15686 15931 15988
mp 89 329 15989
intro 15990
gen 15991
mp 167 329 15992
intro 15993
dne 15994
intro 15995
gen 15996
mp 170 15929 15997
intro 15998
= 246 156
imp 16000 89
all 16001
imp 16002 89
spec 16001 1 329
+ 245 5
= 16005 181
= 1 146
refl 25
law 16008
subst 16007 25 5 329 16009
subst 13127 5 25 16010 13129
= 16005 1
+ 51 42
s 25
s 146
= 1 16015
= 16015 1
+ 42 51
+ 5 112
+ 16019 51
= 16020 1
+ 1 14218
= 15975 5106
spec 34 1 329
spec 33 51 16024
spec 16023 17 16025
+ 1 14241
+ 5 13884
= 16028 8
spec 13837 51 13838
refl 16027
law 16031
subst 16029 14241 14218 16030 16032
+ 16019 1
= 16034 13507
spec 22 17 8007
spec 16035 51 16036
subst 16021 16027 16022 16033 16037
subst 16021 16022 16013 16026 16038
s 42
= 1 16020
+ 42 0
s 16042
+ 16019 0
s 16044
= 16045 181
add0 42
law 16047
refl 16043
law 16049
subst 16046 16042 42 16048 16050
addS 42 0
law 16052
subst 16021 16043 16040 16051 16053
refl 16018
law 16055
subst 16041 16018 16040 16054 16056
= 16015 181
spec 13837 1 13838
refl 16014
law 16060
subst 16058 25 42 16059 16061
subst 16017 16040 16018 16057 16062
subst 16017 16018 16013 16039 16063
subst 16016 16014 16013 16064 16061
+ 13872 5
= 16066 1
+ 51 146
= 16068 666
refl 15964
law 16070
subst 16069 25 42 16059 16071
= 13873 13563
spec 5108 17 5109
spec 16073 1 16074
subst 16067 15964 16013 16072 16075
= 16005 13
= 245 1
= 1 13884
= 13884 1
= 13890 181
refl 14245
law 16082
subst 16081 14244 17 15783 16083
addS 17 0
law 16085
subst 16080 14245 156 16084 16086
refl 14241
law 16088
subst 16079 14241 156 16087 16089
subst 16078 14241 14218 16030 16090
refl 157
law 16092
subst 16077 156 14218 16091 16093
subst 16012 15963 16013 16076 16094
subst 16012 16013 16014 16065 16095
subst 16006 25 5 16011 16096
mp 158 16004 16097
intro 16098
mp 16003 329 16099
intro 16100
gen 16101
mp 107 329 16102
intro 16103
dne 16104
intro 16105
gen 16106
gen 16107
mp 164 15999 16108
intro 16109
spec 130 1 329
+ 113 5
= 16112 18
= 13719 113
= 319 112
imp 16114 16115
+ 464 1
= 16117 8
= 464 5
imp 16118 16119
all 16120
spec 40 113 329
spec 16121 17 16122
spec 16116 5 16123
+ 319 17
= 16125 1
+ 1 16019
+ 15759 5
= 1 16128
= 16128 1
+ 17 127
+ 16131 5
= 16132 1
+ 5 13496
spec 13509 1 13510
spec 32 112 16135
+ 17 319
= 16137 25
refl 13507
law 16139
subst 16138 113 13496 13566 16140
+ 16131 1
+ 17 128
= 16142 16143
spec 13474 112 13475
spec 16144 1 16145
subst 16133 13507 16134 16141 16146
subst 16133 16134 16127 16136 16147
= 16128 13
spec 4224 5 4225
refl 147
law 16151
subst 16149 146 16019 16150 16152
subst 16130 16034 16127 16148 16153
subst 16129 147 16127 16154 16152
+ 13496 5
+ 4237 17
= 16157 1
+ 1 146
+ 5 15759
= 16160 8
refl 16159
law 16162
subst 16161 146 16019 16150 16163
+ 4237 1
= 16165 13704
spec 22 112 8007
spec 16166 5 16167
subst 16158 16159 16127 16164 16168
= 16125 42
refl 16112
law 16171
subst 16170 113 13496 13566 16172
subst 16126 16156 16127 16169 16173
subst 16126 16127 147 16155 16174
subst 16126 147 18 329 16175
mp 16113 16124 16176
mp 114 16111 16177
intro 16178
mp 132 329 16179
intro 16180
gen 16181
mp 150 329 16182
intro 16183
dne 16184
intro 16185
gen 16186
gen 16187
gen 16188
mp 155 16110 16189
intro 16190
* 294 112
+ 16192 1
= 16193 133
imp 16194 89
all 16195
imp 16196 89
* 291 127
+ 16198 1
= 16199 16192
imp 16200 89
all 16201
imp 16202 89
+ 232 4031
+ 16192 16204
= 16205 133
spec 16201 16204 329
+ 251 64
+ 16198 16208
= 16209 235
+ 291 17
= 1 16211
refl 14022
law 16213
subst 16212 14022 127 329 16214
subst 10427 127 14022 16215 10435
* 16211 5
+ 251 16217
+ 16198 16218
* 16211 1
= 16219 16220
= 16219 1
+ 232 13109
+ 13249 16223
+ 64 16224
* 14022 113
* 16211 319
= 1 16227
= 16227 1
* 14727 13496
+ 17 291
* 16231 4237
= 16232 1
+ 13249 13109
+ 13502 16234
+ 236 251
+ 6392 13198
+ 16236 16237
= 16238 1
+ 232 16234
+ 64 16240
+ 251 16237
+ 236 16242
= 16243 13466
+ 6392 1
+ 251 16245
+ 6392 13469
= 16246 16247
spec 14337 13249 14338
spec 16248 13109 16249
refl 16241
law 16251
subst 16244 16240 16224 16250 16252
+ 16236 1
= 16254 14332
spec 13488 232 13489
spec 16255 16234 16256
subst 16239 16241 16225 16253 16257
* 294 13496
+ 13513 16259
* 291 4237
+ 13516 16261
= 16262 1
+ 13502 16259
+ 16236 16261
= 16265 16254
= 16261 1
+ 4000 16192
+ 386 16198
= 16269 1
+ 13249 16192
+ 6392 16198
= 16272 16245
spec 6362 112 6363
refl 16271
law 16275
subst 16273 16192 13109 16274 16276
+ 1 16198
= 16269 16278
spec 6362 1 6363
refl 16268
law 16281
subst 16279 4000 13249 16280 16282
subst 16270 16271 16234 16277 16283
* 291 8
+ 386 6297
= 16285 16286
* 298 8
* 298 5
+ 16289 6268
= 16288 16290
all 16291
spec 74 294 329
spec 16292 1 16293
spec 16287 112 16294
subst 16267 16268 16234 16284 16295
refl 16264
law 16297
subst 16266 16259 16234 16296 16298
+ 1 16261
= 16262 16300
refl 16260
law 16302
subst 16301 13513 13502 13540 16303
subst 16263 16264 16235 16299 16304
* 16231 1
+ 70 6297
= 16306 16307
spec 4246 294 4247
spec 16308 13496 16309
subst 16233 16260 16235 16305 16310
subst 16233 16235 16225 16258 16311
* 14727 113
* 16231 319
= 16314 16306
refl 16313
law 16316
subst 16315 113 13496 13566 16317
* 1 319
= 16227 16319
spec 15161 5 15162
refl 16226
law 16322
subst 16320 14022 14727 16321 16323
subst 16229 16313 16230 16318 16324
subst 16229 16230 16225 16312 16325
subst 16228 16226 16225 16326 16323
+ 13249 232
+ 64 16328
+ 13109 16329
+ 6392 251
+ 236 16331
+ 13198 16332
= 16333 1
+ 13109 16328
+ 64 16335
+ 13198 16331
+ 236 16337
= 16338 13466
= 16337 1
+ 13109 232
+ 13249 16341
+ 13198 251
+ 6392 16343
= 16344 16245
spec 15086 232 15087
refl 16342
law 16347
subst 16345 16341 16223 16346 16348
+ 13198 16245
+ 6392 14807
= 16350 16351
spec 15230 13249 15231
spec 16352 232 16353
subst 16340 16342 16224 16349 16354
refl 16336
law 16356
subst 16339 16335 16224 16355 16357
+ 13198 13466
+ 236 14807
= 16359 16360
spec 15230 64 15231
spec 16361 16328 16362
subst 16334 16336 16225 16358 16363
* 14022 1
+ 232 16365
+ 13109 16366
+ 13198 16218
= 16368 14807
= 16218 1
+ 64 13249
+ 232 16371
+ 236 6392
+ 251 16373
= 16374 1
+ 232 13249
+ 64 16376
+ 251 6392
+ 236 16378
= 16379 13466
spec 14983 13249 14984
refl 16377
law 16382
subst 16380 16376 16328 16381 16383
spec 14333 13249 14339
subst 16375 16377 16329 16384 16385
= 16218 13469
= 16217 1
* 14727 1
* 16231 5
= 16390 1
+ 59 4000
+ 69 386
= 16393 1
+ 64 4000
+ 236 386
= 16396 13466
refl 16395
law 16398
subst 16397 4000 13249 16280 16399
+ 1 386
= 16393 16401
refl 16392
law 16403
subst 16402 59 64 13529 16404
subst 16394 16395 16371 16400 16405
spec 16308 1 16309
subst 16391 16392 16371 16406 16407
= 16217 64
refl 16365
law 16410
subst 16409 14022 14727 16321 16411
subst 16388 16389 16371 16408 16412
refl 16366
law 16414
subst 16387 16365 16371 16413 16415
subst 16370 16372 16329 16386 16416
refl 16367
law 16418
subst 16369 16366 16329 16417 16419
+ 1 16218
= 16219 16421
+ 16192 16366
refl 16423
law 16424
subst 16422 16192 13109 16274 16425
subst 16222 16367 16330 16420 16426
subst 16222 16330 16225 16364 16427
subst 16222 16225 16226 16327 16428
subst 16221 113 17 13966 16429
subst 16210 14022 127 16216 16430
mp 16206 16207 16431
intro 16432
mp 16203 329 16433
intro 16434
gen 16435
mp 116 329 16436
intro 16437
dne 16438
mp 16197 329 16439
intro 16440
gen 16441
mp 131 329 16442
intro 16443
dne 16444
intro 16445
intro 16446
gen 16447
gen 16448
gen 16449
gen 16450
mp 145 16191 16451
intro 16452
= 13703 17
spec 15404 8 329
+ 294 18
= 16456 1
= 16456 13
= 1 464
refl 319
law 16460
subst 16459 319 112 329 16461
subst 13329 112 319 16462 13331
+ 1 4237
+ 464 5
= 1 16465
= 16465 1
+ 4239 5
= 16468 1
+ 5 4223
spec 32 127 16135
+ 17 14022
= 16472 25
refl 13704
law 16474
subst 16473 128 4223 14770 16475
+ 4239 1
+ 17 4251
= 16477 16478
spec 13474 127 13475
spec 16479 1 16480
subst 16469 13704 16470 16476 16481
subst 16469 16470 16464 16471 16482
= 16465 13
refl 13719
law 16485
subst 16484 319 4237 4255 16486
subst 16467 16165 16464 16483 16487
subst 16466 13719 16464 16488 16486
+ 127 13
+ 5 17
+ 294 16491
= 16492 1
+ 1 319
+ 5 464
= 16495 8
refl 16494
law 16497
subst 16496 319 4237 4255 16498
spec 14233 1 14234
spec 13575 5 16500
subst 16493 16494 16464 16499 16501
= 16456 4251
refl 13703
law 16504
subst 16503 8 13 15959 16505
subst 16457 16490 16464 16502 16506
subst 16457 16464 13719 16489 16507
subst 16458 319 112 16463 16508
subst 16457 113 17 13966 16509
mp 16454 16455 16510
intro 16511
mp 15406 329 16512
intro 16513
gen 16514
mp 116 329 16515
intro 16516
dne 16517
mp 13301 329 16518
intro 16519
gen 16520
mp 116 329 16521
intro 16522
dne 16523
intro 16524
intro 16525
gen 16526
gen 16527
gen 16528
mp 126 16453 16529
intro 16530
= 13591 1
spec 106 0 329
= 14244 1
subst 16534 5 1 329 14248
mp 16532 16533 16535
intro 16536
intro 16537
gen 16538
gen 16539
mp 111 16531 16540
intro 16541
= 13583 181
spec 100 51 329
subst 14932 181 666 13605 14935
subst 13588 666 181 16545 13585
mp 16543 16544 16546
intro 16547
gen 16548
mp 103 16542 16549
intro 16550
spec 95 1 329
spec 3 1 329
mp 3 16552 16553
intro 16554
gen 16555
mp 98 16551 16556
intro 16557
= 13589 1
spec 90 0 329
mp 16559 16560 13595
intro 16561
gen 16562
mp 93 16558 16563
intro 16564
* 69 181
* 17 209
= 16566 16567
imp 84 16568
all 16569
* 59 0
* 5 3752
= 16571 16572
ind 84
* 69 0
= 16575 1
= 0 1
* 5 0
* 17 0
= 16579 70
= 1 16578
mul0 1
law 16582
refl 3752
law 16584
subst 16581 3752 0 16583 16585
refl 16578
law 16587
subst 16580 0 3752 16586 16588
= 1 16579
mul0 5
law 16591
subst 16590 16578 0 16592 16588
subst 16577 16578 16572 16589 16593
mul0 59
law 16595
subst 16576 0 16572 16594 16596
mp 16573 16574 16597
* 112 17
* 16599 6
= 16600 1
+ 82 69
* 16599 5
+ 16603 16599
= 16604 1
+ 83 69
* 112 69
+ 16607 16599
= 16608 1
+ 59 5
* 17 16610
+ 69 17
* 112 16612
= 16613 4076
= 1 221
mulS 5 1
law 16616
subst 16615 209 16610 16617 13664
refl 16611
law 16619
subst 16614 16610 209 16618 16620
= 1 16613
+ 69 1
* 112 16623
+ 16607 4076
= 16624 16625
spec 13776 59 13777
spec 16626 5 16627
subst 16622 16611 16606 16628 16620
subst 16609 16611 16567 16621 16629
+ 1 16599
= 16604 16631
refl 16602
law 16633
subst 16632 82 83 329 16634
subst 16605 16606 16567 16630 16635
mulS 69 1
law 16637
subst 16601 16602 16567 16636 16638
intro 16639
gen 16640
mp 16570 16598 16641
gen 16642
gen 16643
mp 87 16565 16644
intro 16645
* 322 5
= 16647 1
* 1 18
* 5 322
= 16650 1
+ 233 64
+ 232 236
= 16653 1
+ 70 64
+ 135 236
+ 135 1
= 16656 16657
spec 66 1 329
spec 65 5 16659
refl 16655
law 16661
subst 16658 64 59 16660 16662
= 16653 14490
spec 65 17 16659
refl 16652
law 16666
subst 16664 233 70 16665 16667
subst 16654 16655 77 16663 16668
* 5 113
+ 232 59
= 16670 16671
spec 73 17 14187
spec 16672 5 16673
subst 16651 16652 77 16669 16674
* 322 1
* 1 322
= 16676 16677
spec 66 18 329
spec 16678 1 16679
subst 16648 16649 77 16675 16680
gen 16681
gen 16682
gen 16683
mp 81 16646 16684
intro 16685
* 17 15684
+ 69 208
= 16687 16688
imp 72 16689
all 16690
* 5 13589
+ 59 16578
= 16692 16693
ind 72
* 17 13591
= 16696 1
= 69 1
+ 59 0
+ 69 0
= 16700 16623
refl 16699
law 16702
subst 16701 0 16578 16593 16703
= 1 16700
add0 59
law 16706
subst 16705 16699 59 16707 16703
subst 16698 16699 16693 16704 16708
= 16696 70
refl 16692
law 16711
subst 16710 13589 1 13595 16712
subst 16697 59 16693 16709 16713
mp 16694 16695 16714
* 112 15703
= 16716 1
* 17 9
* 112 15701
= 16719 1
+ 68 17
* 112 18
+ 16722 112
= 16723 1
+ 71 17
+ 16599 135
+ 16726 112
= 16727 1
+ 70 17
+ 69 16729
+ 135 112
+ 16599 16731
+ 16599 1
= 16732 16733
mulS 17 1
law 16735
subst 15460 208 16729 16736 13859
refl 16730
law 16738
subst 16734 16729 208 16737 16739
+ 16726 1
+ 16599 16657
= 16741 16742
* 127 112
+ 16744 5
+ 16745 1
+ 16744 8
= 16746 16747
all 16748
spec 23 69 329
spec 16749 70 16750
spec 16743 17 16751
subst 16728 16730 16688 16740 16752
= 16723 13496
refl 16721
law 16755
subst 16754 68 71 329 16756
subst 16724 16725 16688 16753 16757
mulS 17 8
law 16759
subst 16720 16721 16688 16758 16760
= 16716 4076
refl 16687
law 16763
subst 16762 15684 9 15706 16764
subst 16717 16718 16688 16761 16765
intro 16766
gen 16767
mp 16691 16715 16768
gen 16769
gen 16770
mp 75 16686 16771
intro 16772
* 181 5
= 209 16774
imp 65 16775
all 16776
= 3752 48
ind 65
= 16578 1
* 0 5
= 1 16781
spec 49 1 329
refl 48
law 16784
subst 16782 48 0 16783 16785
subst 16780 0 48 16786 16583
mp 16778 16779 16787
= 16612 1
* 6 17
= 1 16790
spec 62 1 329
spec 61 5 16792
refl 16774
law 16794
subst 16791 16774 13617 16793 16795
= 16612 42
refl 16610
law 16798
subst 16797 59 64 329 16799
subst 16789 13617 16774 16796 16800
subst 13636 16610 16774 16801 16617
intro 16802
gen 16803
mp 16777 16788 16804
gen 16805
mp 67 16773 16806
intro 16807
* 6 181
+ 209 181
= 16809 16810
imp 61 16811
all 16812
* 181 0
+ 3752 0
= 16814 16815
ind 61
* 6 0
= 16818 1
+ 16578 0
= 1 16820
add0 3752
law 16822
refl 16815
law 16824
subst 16821 16815 3752 16823 16825
subst 16577 3752 16815 16826 16586
mul0 181
law 16828
subst 16819 0 16815 16827 16829
mp 16816 16817 16830
* 156 6
= 16832 1
+ 58 6
* 156 5
+ 16835 156
= 16836 1
+ 60 6
+ 69 5
+ 16839 156
= 16840 1
+ 60 5
s 16842
+ 16839 17
s 16844
= 16845 1
+ 16610 1
s 16847
+ 16612 5
s 16849
= 16850 1
+ 16610 181
+ 16612 6
= 16853 15933
refl 16852
law 16855
subst 16854 16610 209 16618 16856
= 1 16853
addS 16610 1
law 16859
subst 16858 16852 16848 16860 16856
subst 16851 16852 16810 16857 16861
= 16845 181
+ 16839 1
+ 16623 5
= 16864 16865
+ 16599 5
+ 16867 1
+ 16733 5
= 16868 16869
all 16870
spec 29 59 329
spec 16871 1 16872
spec 16866 5 16873
refl 16843
law 16875
subst 16863 16842 16847 16874 16876
subst 16846 16848 16810 16862 16877
addS 60 5
law 16879
subst 16841 16843 16810 16878 16880
= 16836 15937
refl 16834
law 16883
subst 16882 58 60 329 16884
subst 16837 16838 16810 16881 16885
mulS 6 1
law 16887
subst 16833 16834 16810 16886 16888
intro 16889
gen 16890
mp 16813 16831 16891
gen 16892
mp 63 16808 16893
intro 16894
* 51 181
= 16896 181
imp 56 16897
all 16898
* 51 0
= 16900 0
ind 56
mul0 51
law 16903
mp 16901 16902 16904
* 51 6
= 16906 1
+ 55 51
* 51 5
+ 16909 51
= 16910 1
+ 55 0
s 16912
+ 16909 0
s 16914
= 16915 1
s 55
s 16909
= 16918 181
refl 16917
law 16920
subst 16919 55 1 329 16921
= 16915 181
add0 55
law 16924
refl 16913
law 16926
subst 16923 16912 55 16925 16927
subst 16916 16917 181 16922 16928
addS 55 0
law 16930
subst 16911 16913 181 16929 16931
mulS 51 1
law 16933
subst 16907 16908 181 16932 16934
intro 16935
gen 16936
mp 16899 16905 16937
mp 57 16895 16938
intro 16939
= 4559 1
+ 3752 1
+ 16578 5
= 16943 1
= 16943 13
refl 16942
law 16946
subst 16945 3752 0 16583 16947
subst 16944 2 1 16553 16948
mulS 1 0
law 16950
subst 16941 16942 1 16949 16951
gen 16952
mp 54 16940 16953
intro 16954
* 0 181
= 16956 0
imp 49 16957
all 16958
* 0 0
= 16960 0
ind 49
mul0 0
law 16963
mp 16961 16962 16964
* 0 6
= 16966 1
+ 48 0
+ 16781 0
= 16969 1
add0 48
law 16971
subst 16970 48 0 329 16972
mulS 0 1
law 16974
subst 16967 16968 0 16973 16975
intro 16976
gen 16977
mp 16959 16965 16978
mp 50 16955 16979
intro 16980
= 113 25
imp 16982 230
= 128 8
imp 16984 15023
all 16985
spec 40 17 329
spec 16986 5 16987
spec 16983 1 16988
= 146 1
= 16019 1
spec 14 5 13584
subst 16991 13 8 16992 329
subst 16990 42 8 16993 16059
mp 36 16989 16994
intro 16995
gen 16996
gen 16997
gen 16998
mp 47 16981 16999
intro 17000
+ 17 181
= 17002 15684
imp 17003 37
imp 38 17004
all 17005
= 13591 13589
imp 17007 104
ind 38
subst 16534 13589 1 13595 329
subst 13098 13591 1 17010 15951
intro 17011
mp 17008 17009 17012
= 16014 9
inj 25 8
law 17015
+ 112 6
= 17017 1
subst 17018 15684 9 15706 329
= 1 17017
addS 17 1
law 17021
refl 17002
law 17023
subst 17020 17002 16014 17022 17024
subst 16017 17002 9 17019 17025
mp 17014 17016 17026
mp 36 329 17027
intro 17028
intro 17029
gen 17030
mp 17006 17013 17031
gen 17032
gen 17033
mp 41 17001 17034
intro 17035
+ 112 18
= 17037 1
+ 322 5
= 17039 1
+ 16491 1
+ 4209 1
+ 17 113
= 17042 17043
spec 13474 17 13475
spec 17044 1 17045
= 17039 13
spec 13837 5 13838
refl 19
law 17049
subst 17047 18 16491 17048 17050
subst 17040 17041 31 17046 17051
= 1 17039
+ 322 1
+ 112 25
= 17054 17055
spec 13721 5 13722
spec 17056 1 17057
subst 17053 19 20 17058 17050
subst 17038 19 31 17052 17059
gen 17060
gen 17061
gen 17062
mp 35 17036 17063
intro 17064
+ 17 13
+ 146 17
= 1 17067
spec 13721 1 13722
spec 13473 5 17069
refl 26
law 17071
subst 17068 26 17066 17070 17072
= 17037 113
refl 20
law 17075
subst 17074 8 13 15959 17076
subst 17038 17066 26 17073 17077
subst 17040 20 26 17078 17058
gen 17079
gen 17080
gen 17081
mp 30 17065 17082
intro 17083
+ 18 181
+ 17 15684
= 17085 17086
imp 21 17087
all 17088
+ 8 0
+ 5 13589
= 17090 17091
ind 21
+ 18 0
= 17094 1
= 18 25
= 1 13591
refl 13589
law 17098
subst 17097 13589 1 13595 17099
refl 8
law 17101
subst 17096 1 13589 17100 17102
add0 8
law 17104
subst 17095 8 17091 17103 17105
mp 17092 17093 17106
+ 322 6
= 17108 1
s 19
s 17039
= 17111 1
s 20
s 17037
= 17114 1
+ 17 9
+ 112 15701
= 17117 113
refl 17116
law 17119
subst 17118 9 15684 15709 17120
= 1 17117
addS 17 8
law 17123
subst 17122 17116 17113 17124 17120
subst 17115 17116 17086 17121 17125
= 17111 181
refl 17110
law 17128
subst 17127 19 20 329 17129
subst 17112 17113 17086 17126 17130
addS 18 1
law 17132
subst 17109 17110 17086 17131 17133
intro 17134
gen 17135
mp 17089 17107 17136
gen 17137
gen 17138
mp 24 17084 17139
intro 17140
+ 181 5
= 15684 17142
imp 14 17143
all 17144
= 13589 2
ind 14
+ 0 5
= 1 17148
refl 2
law 17150
subst 17149 2 1 16553 17151
subst 16532 1 2 17152 13595
mp 17146 17147 17153
s 13
+ 6 17
= 1 17156
spec 11 1 329
spec 10 5 17158
refl 17142
law 17160
subst 17157 17142 17155 17159 17161
= 15701 181
refl 9
law 17164
subst 17163 8 13 329 17165
subst 15702 17155 17142 17162 17166
subst 15945 9 17142 17167 15706
intro 17168
gen 17169
mp 17145 17154 17170
gen 17171
mp 16 17141 17172
intro 17173
+ 6 181
s 15684
= 17175 17176
imp 10 17177
all 17178
+ 181 0
= 17180 13590
ind 10
+ 6 0
= 17183 1
subst 15889 1 13589 17100 14935
add0 181
law 17186
subst 17184 181 13590 17185 17187
mp 17181 17182 17188
+ 156 6
= 17190 1
s 7
s 15946
= 17193 1
s 9
s 15701
= 17196 181
refl 17195
law 17198
subst 17197 9 15684 15709 17199
= 17193 181
refl 17192
law 17202
subst 17201 7 9 329 17203
subst 17194 17195 17176 17200 17204
addS 6 1
law 17206
subst 17191 17192 17176 17205 17207
intro 17208
gen 17209
mp 17179 17189 17210
gen 17211
mp 12 17174 17212
intro 17213
+ 0 181
= 17215 181
imp 3 17216
all 17217
+ 0 0
= 17219 0
ind 3
add0 0
law 17222
mp 17220 17221 17223
+ 0 6
= 17225 1
s 2
s 17148
= 17228 181
refl 17227
law 17230
subst 17229 2 1 329 17231
addS 0 1
law 17233
subst 17226 17227 181 17232 17234
intro 17235
gen 17236
mp 17218 17224 17237
mp 4 17214 17238"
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
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 3 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (0 + n3)) + n12) = (0 + n2)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ (0 + n7)) + n12) = (0 + n6)) → False)) → False) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((((∀ n12 : Nat, ((((Nat.succ (n8 + n11)) + n12) = (n9 + n10)) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ (((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3)))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3)))) → False)) → False)) → ((((∀ n12 : Nat, ((((Nat.succ (((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3)))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3)))) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ (n8 + n11)) + n12) = (n9 + n10)) → False)) → False)) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (0 + n3)) + n12) = (0 + n2))) → ((∃ n12 : Nat, (((Nat.succ (0 + n7)) + n12) = (0 + n6))) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((∃ n12 : Nat, (((Nat.succ (n8 + n11)) + n12) = (n9 + n10))) → (∃ n12 : Nat, (((Nat.succ (((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3)))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3)))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3))))) → (∃ n12 : Nat, (((Nat.succ (n8 + n11)) + n12) = (n9 + n10))))))))))))))))))))) :=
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
