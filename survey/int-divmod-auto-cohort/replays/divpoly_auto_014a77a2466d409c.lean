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
  peanis_table% "v n5
v n2
v n1
* 1 2
v n3
v n0
* 4 5
+ 3 6
+ 0 7
v n4
* 4 2
* 1 5
+ 10 11
+ 9 12
= 8 13
z
v n8
* 16 2
v n9
* 18 5
+ 17 19
+ 15 20
+ 4 21
* 18 2
* 16 5
+ 23 24
+ 15 25
+ 1 26
= 22 27
bot
imp 28 29
all 30
imp 31 29
imp 32 29
all 33
imp 34 29
v n7
* 9 18
* 0 16
+ 37 38
* 39 2
* 0 18
* 9 16
+ 41 42
* 43 5
+ 40 44
+ 15 45
+ 36 46
v n6
* 43 2
* 39 5
+ 49 50
+ 15 51
+ 48 52
= 47 53
imp 54 29
all 55
imp 56 29
imp 57 29
all 58
imp 59 29
imp 35 60
imp 14 61
all 62
all 63
all 64
all 65
all 66
all 67
all 68
all 69"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 2 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 25 5
imp 91 86
all 92
imp 93 86
s 17
+ 95 1
= 96 6
imp 97 86
all 98
imp 99 86
imp 94 100
all 101
all 102
= 1 0
imp 104 86
s 1
= 5 106
imp 107 86
all 108
imp 109 86
imp 105 110
all 111
imp 94 86
= 8 17
imp 114 86
all 115
imp 116 86
imp 113 117
all 118
all 119
= 8 0
imp 121 104
all 122
all 123
v n3
+ 125 1
= 126 17
imp 127 86
all 128
imp 129 86
* 17 106
* 5 106
= 131 132
imp 133 37
imp 130 134
all 135
all 136
all 137
all 134
all 139
all 140
= 125 17
imp 142 86
* 5 125
* 1 17
+ 144 145
* 1 125
* 5 17
+ 147 148
= 146 149
= 5 1
imp 150 151
imp 143 152
all 153
all 154
all 155
all 156
v n8
* 158 5
v n9
* 160 1
+ 159 161
+ 0 162
+ 125 163
* 160 5
* 158 1
+ 165 166
+ 0 167
+ 17 168
= 164 169
imp 170 86
all 171
imp 172 86
imp 173 86
all 174
hyp
v n5
v n10
* 177 178
v n6
* 180 160
+ 179 181
* 182 5
* 180 178
* 177 160
+ 184 185
* 186 1
+ 183 187
+ 0 188
+ 158 189
v n7
* 186 5
* 182 1
+ 192 193
+ 0 194
+ 191 195
= 190 196
imp 197 86
all 198
imp 199 86
imp 200 86
all 201
imp 202 86
v n11
* 180 204
* 191 178
+ 205 206
* 207 5
* 191 204
+ 209 184
* 210 1
+ 208 211
+ 0 212
+ 160 213
* 210 5
* 207 1
+ 215 216
+ 0 217
+ 158 218
= 214 219
imp 220 86
all 221
imp 222 86
imp 223 86
all 224
imp 225 86
* 182 17
+ 227 187
+ 0 228
+ 158 229
* 186 17
+ 231 193
+ 0 232
+ 191 233
= 230 234
imp 235 86
all 236
imp 237 86
spec 224 5 176
v n4
* 240 160
* 177 158
+ 241 242
* 243 5
* 240 158
+ 185 245
* 246 1
+ 244 247
+ 0 248
+ 191 249
* 246 5
* 243 1
+ 251 252
+ 0 253
+ 180 254
= 250 255
spec 236 1 176
* 240 125
* 177 17
+ 258 259
+ 191 260
* 261 51
* 177 125
* 240 17
+ 263 264
+ 180 265
* 266 0
+ 262 267
* 164 177
* 169 240
+ 269 270
+ 268 271
* 266 51
* 261 0
+ 273 274
* 169 177
* 164 240
+ 276 277
+ 275 278
= 272 279
+ 250 279
+ 255 279
= 281 282
+ 227 192
+ 0 284
+ 158 285
+ 286 1
+ 231 183
+ 0 288
+ 191 289
+ 290 1
= 287 291
= 286 290
imp 292 293
* 207 125
* 210 17
+ 295 296
+ 0 297
+ 160 298
+ 299 1
= 300 8
= 299 5
imp 301 302
all 303
spec 40 250 176
spec 304 255 305
spec 294 279 306
mp 283 307 176
intro 308
* 180 240
+ 310 263
+ 191 311
* 312 51
* 177 240
* 180 125
+ 314 315
+ 158 316
* 317 0
+ 313 318
* 178 17
+ 320 165
+ 0 321
+ 125 322
* 323 180
* 160 17
* 178 5
+ 325 326
+ 0 327
+ 240 328
* 329 177
+ 324 330
+ 319 331
+ 286 332
= 333 1
+ 255 272
+ 290 332
= 291 336
* 317 51
* 312 0
+ 338 339
* 329 180
* 323 177
+ 341 342
+ 340 343
= 1 344
refl 272
law 346
subst 345 272 279 176 347
refl 282
law 349
subst 337 279 272 348 350
* 1 245
* 1 241
* 1 242
* 1 185
* 5 245
* 5 241
* 5 242
* 5 185
* 17 240
* 17 177
* 125 240
* 125 177
+ 180 191
+ 363 364
+ 362 365
+ 361 366
+ 360 367
+ 359 368
+ 358 369
+ 357 370
+ 356 371
+ 355 372
+ 354 373
+ 353 374
+ 352 375
+ 290 344
= 1 377
= 377 1
+ 359 180
+ 356 380
+ 354 381
+ 353 382
+ 363 191
+ 362 384
+ 361 385
+ 360 386
+ 358 387
+ 357 388
+ 355 389
+ 352 390
+ 383 391
* 5 179
* 5 181
* 17 185
* 17 184
+ 396 191
+ 395 397
+ 394 398
+ 393 399
* 5 184
* 17 179
* 17 181
* 125 180
* 240 177
* 240 180
+ 406 158
+ 405 407
+ 404 408
+ 363 409
+ 403 410
+ 402 411
+ 401 412
+ 359 413
+ 400 414
= 415 1
+ 352 374
+ 353 417
+ 359 1
+ 393 419
+ 393 1
+ 359 421
= 420 422
* 17 205
+ 424 8
+ 424 1
+ 5 426
= 425 427
all 428
spec 34 353 176
spec 429 352 430
spec 423 374 431
+ 382 391
+ 353 433
+ 399 414
+ 393 435
= 436 421
= 435 1
+ 352 373
+ 354 439
+ 394 419
+ 394 1
+ 359 442
= 441 443
* 17 206
+ 445 8
+ 445 1
+ 5 447
= 446 448
all 449
spec 34 354 176
spec 450 352 451
spec 444 373 452
+ 381 391
+ 354 454
+ 398 414
+ 394 456
= 457 442
= 456 1
+ 355 371
+ 352 460
+ 356 461
+ 191 158
+ 406 463
+ 405 464
+ 404 465
+ 363 466
+ 396 467
+ 403 468
+ 402 469
+ 401 470
+ 359 471
+ 395 472
= 473 1
+ 356 460
+ 352 475
+ 395 471
+ 359 477
= 478 419
+ 401 1
+ 395 480
+ 395 1
+ 401 482
= 481 483
* 125 184
+ 485 8
+ 485 1
+ 5 487
= 486 488
all 489
spec 34 356 176
spec 490 355 491
spec 484 371 492
refl 476
law 494
subst 479 475 373 493 495
+ 395 419
+ 359 482
= 497 498
spec 490 352 491
spec 499 460 500
subst 474 476 439 496 501
+ 380 391
+ 356 503
+ 397 414
+ 395 505
= 506 482
= 505 1
+ 358 368
+ 357 509
+ 355 510
+ 352 511
+ 359 512
+ 403 467
+ 402 514
+ 401 515
+ 359 516
+ 396 517
= 518 1
+ 359 511
+ 352 520
+ 396 516
+ 359 522
= 523 419
= 522 1
+ 359 510
+ 355 526
+ 396 515
+ 401 528
= 529 480
= 528 1
+ 359 509
+ 357 532
+ 396 514
+ 402 534
+ 402 1
= 535 536
+ 403 1
+ 396 538
+ 396 1
+ 403 540
= 539 541
* 125 209
+ 543 8
+ 543 1
+ 5 545
= 544 546
all 547
spec 34 359 176
spec 548 358 549
spec 542 368 550
refl 533
law 552
subst 537 532 370 551 553
+ 396 536
+ 402 540
= 555 556
spec 548 357 549
spec 557 509 558
subst 531 533 371 554 559
refl 527
law 561
subst 530 526 371 560 562
+ 396 480
+ 401 540
= 564 565
spec 548 355 549
spec 566 510 567
subst 525 527 460 563 568
refl 521
law 570
subst 524 520 460 569 571
+ 396 419
+ 359 540
= 573 574
spec 548 352 549
spec 575 511 576
subst 519 521 461 572 577
+ 180 391
+ 359 579
+ 191 414
+ 396 581
= 582 540
= 581 1
+ 180 390
+ 352 585
+ 191 413
+ 359 587
= 588 419
= 587 1
+ 180 389
+ 355 591
+ 191 412
+ 401 593
= 594 480
= 593 1
+ 180 388
+ 357 597
+ 191 411
+ 402 599
= 600 536
= 599 1
+ 180 387
+ 358 603
+ 191 410
+ 403 605
= 606 538
= 605 1
+ 180 386
+ 360 609
+ 191 409
+ 363 611
+ 363 1
= 612 613
= 611 1
+ 180 385
+ 361 616
+ 191 408
+ 404 618
+ 404 1
= 619 620
= 618 1
+ 180 384
+ 362 623
+ 191 407
+ 405 625
+ 405 1
= 626 627
+ 406 1
+ 191 629
+ 191 1
+ 406 631
= 630 632
+ 158 8
+ 158 1
+ 5 635
= 634 636
all 637
spec 34 180 176
spec 638 363 639
spec 633 191 640
refl 624
law 642
subst 628 623 365 641 643
+ 191 627
+ 405 631
= 645 646
spec 638 362 639
spec 647 384 648
subst 622 624 366 644 649
refl 617
law 651
subst 621 616 366 650 652
+ 191 620
+ 404 631
= 654 655
spec 638 361 639
spec 656 385 657
subst 615 617 367 653 658
refl 610
law 660
subst 614 609 367 659 661
+ 191 613
+ 363 631
= 663 664
spec 638 360 639
spec 665 386 666
subst 608 610 368 662 667
refl 604
law 669
subst 607 603 368 668 670
+ 191 538
+ 403 631
= 672 673
spec 638 358 639
spec 674 387 675
subst 602 604 509 671 676
refl 598
law 678
subst 601 597 509 677 679
+ 191 536
+ 402 631
= 681 682
spec 638 357 639
spec 683 388 684
subst 596 598 510 680 685
refl 592
law 687
subst 595 591 510 686 688
+ 191 480
+ 401 631
= 690 691
spec 638 355 639
spec 692 389 693
subst 590 592 511 689 694
refl 586
law 696
subst 589 585 511 695 697
+ 191 419
+ 359 631
= 699 700
spec 638 352 639
spec 701 390 702
subst 584 586 512 698 703
refl 580
law 705
subst 583 579 512 704 706
+ 397 1
+ 396 631
= 708 709
+ 543 5
+ 711 1
= 712 544
all 713
spec 23 359 176
spec 714 180 715
spec 710 391 716
subst 508 580 513 707 717
subst 508 513 461 578 718
refl 504
law 720
subst 507 503 461 719 721
+ 398 1
+ 395 708
= 723 724
+ 485 5
+ 726 1
= 727 486
all 728
spec 23 356 176
spec 729 380 730
spec 725 391 731
subst 459 504 462 722 732
subst 459 462 439 502 733
refl 455
law 735
subst 458 454 439 734 736
+ 399 1
+ 394 723
= 738 739
+ 445 5
+ 741 1
= 742 446
all 743
spec 23 354 176
spec 744 381 745
spec 740 391 746
subst 438 455 440 737 747
subst 438 440 417 453 748
refl 434
law 750
subst 437 433 417 749 751
+ 400 1
+ 393 738
= 753 754
+ 424 5
+ 756 1
= 757 425
all 758
spec 23 353 176
spec 759 382 760
spec 755 391 761
subst 416 434 418 752 762
subst 416 418 376 432 763
+ 383 272
+ 400 344
= 766 753
= 344 1
+ 362 191
+ 361 769
+ 360 363
+ 358 771
+ 357 772
+ 355 773
+ 352 774
+ 770 775
+ 405 158
+ 404 777
+ 363 406
+ 403 779
+ 402 780
+ 401 781
+ 359 782
+ 778 783
= 784 1
+ 360 385
+ 358 786
+ 357 787
+ 355 788
+ 352 789
+ 361 790
+ 363 408
+ 403 792
+ 402 793
+ 401 794
+ 359 795
+ 404 796
= 797 1
+ 361 789
+ 352 799
+ 404 795
+ 359 801
= 802 419
= 801 1
+ 361 788
+ 355 805
+ 404 794
+ 401 807
= 808 480
= 807 1
+ 361 787
+ 357 811
+ 404 793
+ 402 813
= 814 536
= 813 1
+ 361 786
+ 358 817
+ 404 792
+ 403 819
= 820 538
+ 404 613
+ 363 620
= 822 823
* 240 191
+ 825 8
+ 825 1
+ 5 827
= 826 828
all 829
spec 34 361 176
spec 830 360 831
spec 824 385 832
refl 818
law 834
subst 821 817 387 833 835
+ 404 538
+ 403 620
= 837 838
spec 830 358 831
spec 839 786 840
subst 816 818 388 836 841
refl 812
law 843
subst 815 811 388 842 844
+ 404 536
+ 402 620
= 846 847
spec 830 357 831
spec 848 787 849
subst 810 812 389 845 850
refl 806
law 852
subst 809 805 389 851 853
+ 404 480
+ 401 620
= 855 856
spec 830 355 831
spec 857 788 858
subst 804 806 390 854 859
refl 800
law 861
subst 803 799 390 860 862
+ 404 419
+ 359 620
= 864 865
spec 830 352 831
spec 866 789 867
subst 798 800 391 863 868
+ 769 775
+ 361 870
+ 777 783
+ 404 872
= 873 620
= 872 1
+ 360 384
+ 358 876
+ 357 877
+ 355 878
+ 352 879
+ 362 880
+ 363 407
+ 403 882
+ 402 883
+ 401 884
+ 359 885
+ 405 886
= 887 1
+ 362 879
+ 352 889
+ 405 885
+ 359 891
= 892 419
= 891 1
+ 362 878
+ 355 895
+ 405 884
+ 401 897
= 898 480
= 897 1
+ 362 877
+ 357 901
+ 405 883
+ 402 903
= 904 536
= 903 1
+ 362 876
+ 358 907
+ 405 882
+ 403 909
= 910 538
+ 405 613
+ 363 627
= 912 913
* 177 180
+ 915 8
+ 915 1
+ 5 917
= 916 918
all 919
spec 34 362 176
spec 920 360 921
spec 914 384 922
refl 908
law 924
subst 911 907 786 923 925
+ 405 538
+ 403 627
= 927 928
spec 920 358 921
spec 929 876 930
subst 906 908 787 926 931
refl 902
law 933
subst 905 901 787 932 934
+ 405 536
+ 402 627
= 936 937
spec 920 357 921
spec 938 877 939
subst 900 902 788 935 940
refl 896
law 942
subst 899 895 788 941 943
+ 405 480
+ 401 627
= 945 946
spec 920 355 921
spec 947 878 948
subst 894 896 789 944 949
refl 890
law 951
subst 893 889 789 950 952
+ 405 419
+ 359 627
= 954 955
spec 920 352 921
spec 956 879 957
subst 888 890 790 953 958
+ 191 775
+ 362 960
+ 158 783
+ 405 962
= 963 627
= 962 1
+ 191 774
+ 352 966
+ 158 782
+ 359 968
= 969 419
= 968 1
+ 191 773
+ 355 972
+ 158 781
+ 401 974
= 975 480
= 974 1
+ 191 772
+ 357 978
+ 158 780
+ 402 980
= 981 536
= 980 1
+ 191 771
+ 358 984
+ 158 779
+ 403 986
= 987 538
= 986 1
+ 191 363
+ 360 990
+ 158 406
+ 363 992
= 993 613
+ 1 158
= 635 995
spec 15 191 176
spec 996 363 997
refl 991
law 999
subst 994 990 384 998 1000
+ 158 613
+ 363 635
= 1002 1003
+ 160 8
+ 160 1
+ 5 1006
= 1005 1007
all 1008
spec 34 191 176
spec 1009 360 1010
spec 1004 363 1011
subst 989 991 876 1001 1012
refl 985
law 1014
subst 988 984 876 1013 1015
+ 158 538
+ 403 635
= 1017 1018
spec 1009 358 1010
spec 1019 771 1020
subst 983 985 877 1016 1021
refl 979
law 1023
subst 982 978 877 1022 1024
+ 158 536
+ 402 635
= 1026 1027
spec 1009 357 1010
spec 1028 772 1029
subst 977 979 878 1025 1030
refl 973
law 1032
subst 976 972 878 1031 1033
+ 158 480
+ 401 635
= 1035 1036
spec 1009 355 1010
spec 1037 773 1038
subst 971 973 879 1034 1039
refl 967
law 1041
subst 970 966 879 1040 1042
+ 158 419
+ 359 635
= 1044 1045
spec 1009 352 1010
spec 1046 774 1047
subst 965 967 880 1043 1048
refl 961
law 1050
subst 964 960 880 1049 1051
+ 777 1
+ 405 635
= 1053 1054
+ 915 5
+ 1056 1
= 1057 916
all 1058
spec 23 362 176
spec 1059 191 1060
spec 1055 775 1061
subst 875 961 881 1052 1062
subst 875 881 790 959 1063
refl 871
law 1065
subst 874 870 790 1064 1066
+ 778 1
+ 404 1053
= 1068 1069
+ 825 5
+ 1071 1
= 1072 826
all 1073
spec 23 361 176
spec 1074 769 1075
spec 1070 775 1076
subst 785 871 791 1067 1077
subst 785 791 391 869 1078
+ 770 271
+ 778 343
= 1081 1068
= 343 1
+ 358 363
+ 355 1084
+ 357 360
+ 352 1086
+ 1085 1087
+ 403 406
+ 401 1089
+ 402 363
+ 359 1091
+ 1090 1092
= 1093 1
+ 352 773
+ 355 1095
+ 401 419
+ 359 480
= 1097 1098
* 17 209
+ 1100 8
+ 1100 1
+ 5 1102
= 1101 1103
all 1104
spec 34 355 176
spec 1105 352 1106
spec 1099 773 1107
+ 1084 1087
+ 355 1109
+ 1089 1092
+ 401 1111
= 1112 480
= 1111 1
+ 357 771
+ 352 1115
+ 358 1116
+ 402 779
+ 359 1118
+ 403 1119
= 1120 1
+ 358 1115
+ 352 1122
+ 403 1118
+ 359 1124
= 1125 419
+ 403 536
+ 402 538
= 1127 1128
* 125 206
+ 1130 8
+ 1130 1
+ 5 1132
= 1131 1133
all 1134
spec 34 358 176
spec 1135 357 1136
spec 1129 771 1137
refl 1123
law 1139
subst 1126 1122 773 1138 1140
+ 403 419
+ 359 538
= 1142 1143
spec 1135 352 1136
spec 1144 1115 1145
subst 1121 1123 1095 1141 1146
+ 363 1087
+ 358 1148
+ 406 1092
+ 403 1150
= 1151 538
= 1150 1
+ 363 1086
+ 352 1154
+ 406 1091
+ 359 1156
= 1157 419
= 1156 1
+ 363 360
+ 357 1160
+ 406 363
+ 402 1162
= 1163 536
+ 1 406
= 629 1165
spec 15 363 176
spec 1166 360 1167
refl 1161
law 1169
subst 1164 1160 771 1168 1170
+ 406 536
+ 402 629
= 1172 1173
* 177 191
+ 1175 8
+ 1175 1
+ 5 1177
= 1176 1178
all 1179
spec 34 363 176
spec 1180 357 1181
spec 1174 360 1182
subst 1159 1161 1115 1171 1183
refl 1155
law 1185
subst 1158 1154 1115 1184 1186
+ 406 419
+ 359 629
= 1188 1189
spec 1180 352 1181
spec 1190 1086 1191
subst 1153 1155 1116 1187 1192
refl 1149
law 1194
subst 1152 1148 1116 1193 1195
+ 1089 1
+ 403 629
= 1197 1198
+ 1130 5
+ 1200 1
= 1201 1131
all 1202
spec 23 358 176
spec 1203 363 1204
spec 1199 1087 1205
subst 1114 1149 1117 1196 1206
subst 1114 1117 1095 1147 1207
refl 1110
law 1209
subst 1113 1109 1095 1208 1210
+ 1090 1
+ 401 1197
= 1212 1213
+ 1100 5
+ 1215 1
= 1216 1101
all 1217
spec 23 355 176
spec 1218 1084 1219
spec 1214 1087 1220
subst 1094 1110 1096 1211 1221
subst 1094 1096 775 1108 1222
+ 1085 270
+ 1090 342
= 1225 1212
= 342 1
* 1 158
* 5 160
+ 1229 17
+ 1228 1230
* 1231 240
* 17 178
+ 1233 125
+ 1229 1234
* 1235 177
= 1236 1
* 1228 240
* 1230 240
+ 1238 1239
* 1229 177
* 1234 177
+ 1241 1242
= 1243 1
+ 352 1239
+ 359 1242
= 1246 419
= 1242 1
* 1229 240
+ 1249 360
* 1233 177
+ 1251 363
+ 1 363
= 1252 1253
= 1251 1
* 160 240
* 5 1256
* 178 177
* 17 1258
= 1259 67
* 178 1
* 1 178
= 1261 1262
spec 63 160 176
spec 1263 240 1264
refl 1257
law 1266
subst 1260 1256 241 1265 1267
* 1233 1
* 17 1261
= 1269 1270
* 125 5
* 1272 1
* 125 56
= 1273 1274
all 1275
spec 83 5 176
spec 1276 160 1277
spec 1271 240 1278
subst 1255 1257 357 1268 1279
refl 1250
law 1281
subst 1254 1249 357 1280 1282
* 1234 1
* 125 1
+ 1269 1285
= 1284 1286
* 125 204
+ 1288 5
* 1289 1
* 1288 1
+ 1291 56
= 1290 1292
all 1293
spec 77 1229 176
spec 1294 17 1295
spec 1287 240 1296
subst 1248 1250 1086 1283 1297
refl 1245
law 1299
subst 1247 1239 1086 1298 1300
+ 1 1242
= 1243 1302
= 1241 1
* 158 240
* 1 1305
* 160 177
* 5 1307
= 1308 56
* 1 160
= 161 1310
spec 63 158 176
spec 1311 240 1312
refl 1306
law 1314
subst 1309 1305 245 1313 1315
* 1229 1
* 5 161
= 1317 1318
spec 83 1 176
spec 82 158 1320
spec 1319 240 1321
subst 1304 1306 352 1316 1322
refl 1240
law 1324
subst 1303 1238 352 1323 1325
subst 1244 1245 1087 1301 1326
* 1235 1
+ 1317 1284
= 1328 1329
+ 1233 5
* 1331 1
+ 1269 56
= 1332 1333
all 1334
spec 77 1228 176
spec 1335 1230 1336
spec 1330 240 1337
subst 1237 1240 1087 1327 1338
* 1 177
= 342 1340
= 323 1
+ 1228 1229
+ 17 1343
+ 1229 1233
+ 125 1345
= 1346 1
+ 17 1229
+ 1228 1348
+ 125 1233
+ 1229 1350
+ 1229 1
= 1351 1352
+ 1 125
= 126 1354
spec 15 17 176
spec 1355 1229 1356
refl 1349
law 1358
subst 1353 1348 1230 1357 1359
+ 125 1352
+ 1229 126
= 1361 1362
+ 240 8
+ 240 1
+ 5 1365
= 1364 1366
all 1367
spec 34 17 176
spec 1368 1228 1369
spec 1363 1229 1370
subst 1347 1349 1231 1360 1371
= 323 126
= 322 1
+ 0 1343
spec 3 1343 176
= 322 2
= 321 1
+ 1229 1228
+ 1233 1
+ 1 1233
= 1380 1381
spec 15 1229 176
spec 1382 1228 1383
+ 1229 166
+ 1233 165
= 1386 1380
spec 1311 1 1312
refl 1385
law 1389
subst 1387 166 1228 1388 1390
+ 1 165
= 321 1392
spec 1263 5 1264
refl 167
law 1395
subst 1393 165 1229 1394 1396
subst 1378 1385 1379 1391 1397
subst 1378 1379 1343 1384 1398
refl 168
law 1400
subst 1377 167 1343 1399 1401
subst 1374 1375 1343 1376 1402
refl 169
law 1404
subst 1373 168 1343 1403 1405
subst 1342 1344 1231 1372 1406
refl 270
law 1408
subst 1341 169 1231 1407 1409
subst 1227 1232 1087 1339 1410
refl 1224
law 1412
subst 1226 270 1087 1411 1413
+ 1 342
= 343 1415
= 341 1
* 5 158
+ 1418 125
+ 1310 1419
* 1420 177
* 5 178
* 17 160
+ 1423 240
+ 1422 1424
* 1425 180
= 1426 1
* 1310 177
* 1419 177
+ 1428 1429
* 1422 180
* 1424 180
+ 1431 1432
= 1433 1
+ 355 1429
+ 401 1432
= 1436 480
= 1432 1
* 1418 177
+ 1439 363
* 1423 180
+ 1441 406
= 1442 1165
= 1441 1
* 158 177
* 5 1445
* 160 180
* 17 1447
= 1448 67
spec 1311 177 1312
refl 1446
law 1451
subst 1449 1445 242 1450 1452
* 1423 1
* 17 161
= 1454 1455
spec 1276 158 1277
spec 1456 177 1457
subst 1444 1446 358 1453 1458
refl 1440
law 1460
subst 1443 1439 358 1459 1461
* 1424 1
* 240 1
+ 1454 1464
= 1463 1465
* 125 178
+ 1467 5
* 1468 1
* 1467 1
+ 1470 56
= 1469 1471
all 1472
spec 77 1418 176
spec 1473 125 1474
spec 1466 177 1475
subst 1438 1440 1084 1462 1476
refl 1435
law 1478
subst 1437 1429 1084 1477 1479
+ 1 1432
= 1433 1481
= 1431 1
* 1 1307
* 178 180
* 5 1485
= 1486 56
spec 1263 177 1264
refl 1484
law 1489
subst 1487 1307 185 1488 1490
* 1422 1
* 5 1261
= 1492 1493
spec 82 160 1320
spec 1494 177 1495
subst 1483 1484 355 1491 1496
refl 1430
law 1498
subst 1482 1428 355 1497 1499
subst 1434 1435 1085 1480 1500
* 1425 1
+ 1492 1463
= 1502 1503
* 17 204
+ 1505 5
* 1506 1
* 1505 1
+ 1508 56
= 1507 1509
all 1510
spec 77 1310 176
spec 1511 1419 1512
spec 1504 177 1513
subst 1427 1430 1085 1501 1514
* 1 180
= 341 1516
= 329 1
+ 1310 1418
+ 125 1519
+ 1422 1423
+ 240 1521
= 1522 1
+ 125 1418
+ 1310 1524
+ 240 1423
+ 1422 1526
+ 1422 1
= 1527 1528
+ 1 240
= 1365 1530
spec 15 125 176
spec 1531 1418 1532
refl 1525
law 1534
subst 1529 1524 1419 1533 1535
+ 240 1528
+ 1422 1365
= 1537 1538
+ 177 8
+ 177 1
+ 5 1541
= 1540 1542
all 1543
spec 34 125 176
spec 1544 1310 1545
spec 1539 1418 1546
subst 1523 1525 1420 1536 1547
= 329 1365
= 328 1
+ 0 1519
spec 3 1519 176
= 328 2
= 327 1
+ 1418 1310
+ 1423 1
+ 1 1423
= 1556 1557
spec 15 1418 176
spec 1558 1310 1559
+ 1418 161
+ 1423 326
= 1562 1556
spec 1263 1 1264
refl 1561
law 1565
subst 1563 161 1310 1564 1566
+ 1 326
= 327 1568
spec 1311 5 1312
refl 162
law 1571
subst 1569 159 1418 1570 1572
subst 1554 1561 1555 1567 1573
subst 1554 1555 1519 1560 1574
refl 163
law 1576
subst 1553 162 1519 1575 1577
subst 1550 1551 1519 1552 1578
refl 164
law 1580
subst 1549 163 1519 1579 1581
subst 1518 1520 1420 1548 1582
refl 269
law 1584
subst 1517 164 1420 1583 1585
subst 1417 1421 1085 1515 1586
refl 271
law 1588
subst 1416 269 1085 1587 1589
subst 1083 1224 1088 1414 1590
subst 1083 1088 775 1223 1591
refl 1080
law 1593
subst 1082 271 775 1592 1594
+ 1 343
= 344 1596
= 340 1
+ 770 0
add0 770
law 1600
+ 770 267
+ 778 339
= 1603 1068
= 339 1
+ 363 180
+ 360 1606
* 1607 0
mul0 1607
law 1609
* 1 0
= 339 1611
= 312 1
+ 180 771
+ 191 779
= 1615 1
+ 180 363
+ 360 1617
+ 191 406
+ 363 1619
= 1620 613
+ 1 191
= 631 1622
spec 15 180 176
spec 1623 363 1624
refl 1618
law 1626
subst 1621 1617 1606 1625 1627
spec 665 363 666
subst 1616 1618 1607 1628 1629
= 312 631
= 311 1
+ 363 264
+ 406 263
= 1634 629
* 177 1
= 1636 1340
spec 63 240 176
spec 1637 17 1638
refl 1633
law 1640
subst 1635 264 360 1639 1641
+ 1 263
= 311 1643
* 180 1
= 1645 1516
spec 63 177 176
spec 1646 125 1647
refl 265
law 1649
subst 1644 263 363 1648 1650
subst 1632 1633 1160 1642 1651
subst 1632 1160 771 1168 1652
refl 266
law 1654
subst 1631 265 771 1653 1655
subst 1613 1614 1607 1630 1656
refl 267
law 1658
subst 1612 266 1607 1657 1659
subst 1605 1608 0 1610 1660
refl 1602
law 1662
subst 1604 267 0 1661 1663
+ 1 339
= 340 1665
= 338 1
* 770 51
* 778 51
= 1669 1
* 361 51
* 769 51
+ 1671 1672
* 404 51
* 777 51
+ 1674 1675
= 1676 1
+ 361 1672
+ 404 1675
= 1679 620
= 1675 1
* 362 51
* 191 51
+ 1682 1683
* 405 51
* 158 51
+ 1685 1686
= 1687 1
+ 362 1683
+ 405 1686
= 1690 627
spec 53 191 176
refl 1689
law 1693
subst 1691 1683 191 1692 1694
+ 1 1686
= 1687 1696
spec 53 362 176
refl 1684
law 1699
subst 1697 1682 362 1698 1700
subst 1688 1689 769 1695 1701
* 777 1
* 405 1
+ 1704 166
= 1703 1705
* 1056 1
* 915 1
+ 1708 56
= 1707 1709
all 1710
spec 77 362 176
spec 1711 191 1712
spec 1706 51 1713
subst 1681 1684 769 1702 1714
refl 1678
law 1716
subst 1680 1672 769 1715 1717
+ 1 1675
= 1676 1719
spec 53 361 176
refl 1673
law 1722
subst 1720 1671 361 1721 1723
subst 1677 1678 770 1718 1724
* 778 1
* 404 1
+ 1727 1703
= 1726 1728
* 1071 1
* 825 1
+ 1731 56
= 1730 1732
all 1733
spec 77 361 176
spec 1734 769 1735
spec 1729 51 1736
subst 1670 1673 770 1725 1737
= 338 52
= 317 1
+ 361 362
+ 191 1741
+ 404 405
+ 158 1743
= 1744 1
+ 191 362
+ 361 1746
+ 158 405
+ 404 1748
= 1749 620
spec 996 362 997
refl 1747
law 1752
subst 1750 1746 769 1751 1753
+ 158 620
+ 404 635
= 1755 1756
spec 1009 361 1010
spec 1757 362 1758
subst 1745 1747 770 1754 1759
= 317 635
= 316 1
+ 362 361
+ 1 405
= 627 1764
spec 15 362 176
spec 1765 361 1766
+ 362 259
+ 405 315
= 1769 627
spec 1646 17 1647
refl 1768
law 1772
subst 1770 259 361 1771 1773
+ 1 315
= 316 1775
spec 1637 125 1638
refl 260
law 1778
subst 1776 258 362 1777 1779
subst 1762 1768 1763 1774 1780
subst 1762 1763 1741 1767 1781
refl 261
law 1783
subst 1761 260 1741 1782 1784
subst 1740 1742 770 1760 1785
refl 262
law 1787
subst 1739 261 770 1786 1788
subst 1667 1668 770 1738 1789
refl 268
law 1791
subst 1666 262 770 1790 1792
subst 1598 1602 1599 1664 1793
subst 1598 1599 770 1601 1794
subst 1597 268 770 1795 347
subst 768 1080 776 1595 1796
subst 768 776 391 1079 1797
refl 765
law 1799
subst 767 272 391 1798 1800
+ 1 344
= 377 1802
= 290 1
+ 356 359
+ 354 1805
+ 353 1806
+ 180 1807
+ 395 396
+ 394 1809
+ 393 1810
+ 191 1811
= 1812 1
+ 180 1806
+ 353 1814
+ 191 1810
+ 393 1816
= 1817 421
= 1816 1
+ 180 1805
+ 354 1820
+ 191 1809
+ 394 1822
= 1823 442
= 1822 1
+ 180 359
+ 356 1826
+ 191 396
+ 395 1828
= 1829 482
spec 1623 359 1624
refl 1827
law 1832
subst 1830 1826 380 1831 1833
+ 191 482
+ 395 631
= 1835 1836
spec 638 356 639
spec 1837 359 1838
subst 1825 1827 381 1834 1839
refl 1821
law 1841
subst 1824 1820 381 1840 1842
+ 191 442
+ 394 631
= 1844 1845
spec 638 354 639
spec 1846 1805 1847
subst 1819 1821 382 1843 1848
refl 1815
law 1850
subst 1818 1814 382 1849 1851
+ 191 421
+ 393 631
= 1853 1854
spec 638 353 639
spec 1855 1806 1856
subst 1813 1815 383 1852 1857
= 290 631
= 289 1
+ 0 1807
spec 3 1807 176
= 289 2
= 288 1
+ 353 354
+ 1805 1865
+ 393 394
+ 1809 1867
= 1868 1
+ 354 359
+ 353 1870
+ 356 1871
+ 394 396
+ 393 1873
+ 395 1874
= 1875 1
+ 356 1870
+ 353 1877
+ 395 1873
+ 393 1879
= 1880 421
+ 395 442
+ 394 482
= 1882 1883
spec 490 354 491
spec 1884 359 1885
refl 1878
law 1887
subst 1881 1877 1806 1886 1888
+ 395 421
+ 393 482
= 1890 1891
spec 490 353 491
spec 1892 1870 1893
subst 1876 1878 1807 1889 1894
+ 359 1865
+ 356 1896
+ 396 1867
+ 395 1898
= 1899 482
= 1898 1
+ 359 354
+ 353 1902
+ 396 394
+ 393 1904
= 1905 421
+ 1 396
= 540 1907
spec 15 359 176
spec 1908 354 1909
refl 1903
law 1911
subst 1906 1902 1870 1910 1912
+ 396 421
+ 393 540
= 1914 1915
spec 548 353 549
spec 1916 354 1917
subst 1901 1903 1871 1913 1918
refl 1897
law 1920
subst 1900 1896 1871 1919 1921
+ 1809 1
+ 395 540
= 1923 1924
spec 729 359 730
spec 1925 1865 1926
subst 1869 1897 1872 1922 1927
subst 1869 1872 1807 1895 1928
+ 1805 252
+ 1809 183
= 1931 1923
= 183 1
* 241 1
* 242 1
+ 1934 1935
* 179 5
* 181 5
+ 1937 1938
= 1939 1
+ 353 1935
+ 393 1938
= 1942 421
= 1938 1
* 177 1228
* 180 1229
= 1946 1
* 1340 158
* 5 180
* 1949 1
* 5 1645
= 1950 1951
spec 82 177 1320
spec 1952 158 1953
* 1636 158
* 180 5
* 1956 160
= 1957 1310
spec 1646 1 1647
refl 1955
law 1960
subst 1958 1636 1340 1959 1961
= 1 1957
* 1956 1
* 180 56
= 1964 1965
* 191 5
* 1967 1
* 191 56
= 1968 1969
all 1970
spec 83 177 176
spec 1971 1 1972
spec 1966 158 1973
subst 1963 1955 1945 1974 1961
subst 1947 1955 1948 1962 1975
subst 1947 1948 354 1954 1976
* 177 166
* 180 165
= 1979 1645
refl 1978
law 1981
subst 1980 166 1228 1388 1982
* 181 1
* 180 161
= 1984 1985
spec 1971 158 1972
spec 1986 1 1987
subst 1944 1978 1945 1983 1988
subst 1944 1945 354 1977 1989
refl 1941
law 1991
subst 1943 1935 354 1990 1992
+ 1 1938
= 1939 1994
= 1937 1
* 240 1310
* 177 1422
= 1998 1
* 1 240
* 2000 160
* 5 177
* 2002 1
* 5 1636
= 2003 2004
spec 82 240 1320
spec 2005 160 2006
* 1464 160
* 177 5
* 2009 178
= 2010 1262
spec 1637 1 1638
refl 2008
law 2013
subst 2011 1464 2000 2012 2014
= 1 2010
* 2009 1
* 177 56
= 2017 2018
all 1966
spec 83 240 176
spec 2020 1 2021
spec 2019 160 2022
subst 2016 2008 1997 2023 2014
subst 1999 2008 2001 2015 2024
subst 1999 2001 353 2007 2025
* 240 161
* 177 326
= 2028 1636
refl 2027
law 2030
subst 2029 161 1310 1564 2031
* 179 1
* 177 1261
= 2033 2034
spec 2020 160 2021
spec 2035 1 2036
subst 1996 2027 1997 2032 2037
subst 1996 1997 353 2026 2038
refl 1936
law 2040
subst 1995 1934 353 2039 2041
subst 1940 1941 1865 1993 2042
+ 2033 1984
= 193 2044
+ 205 5
* 2046 1
* 205 1
+ 2048 56
= 2047 2049
all 2050
spec 77 241 176
spec 2051 242 2052
spec 2045 1 2053
subst 1933 1936 1865 2043 2054
refl 1930
law 2056
subst 1932 252 1865 2055 2057
+ 1 183
= 288 2059
= 231 1
+ 245 185
* 2062 5
+ 185 184
* 2064 17
= 2065 1
* 245 5
* 185 5
+ 2067 2068
* 185 17
* 184 17
+ 2070 2071
= 2072 1
+ 356 2068
+ 395 2071
= 2075 482
= 2071 1
* 177 1229
* 180 1233
= 2079 1
* 2002 160
* 17 180
* 2082 1
* 17 1645
= 2083 2084
spec 1276 177 1277
spec 2085 160 2086
* 2009 160
* 180 17
* 2089 178
= 2090 1262
spec 1646 5 1647
refl 2088
law 2093
subst 2091 2009 2002 2092 2094
= 1 2090
* 2089 1
* 180 67
= 2097 2098
spec 1971 5 1972
spec 2099 160 2100
subst 2096 2088 2078 2101 2094
subst 2080 2088 2081 2095 2102
subst 2080 2081 359 2087 2103
* 177 165
* 180 320
= 2106 1645
refl 2105
law 2108
subst 2107 165 1229 1394 2109
* 184 1
* 180 1261
= 2111 2112
spec 1971 160 1972
spec 2113 5 2114
subst 2077 2105 2078 2110 2115
subst 2077 2078 359 2104 2116
refl 2074
law 2118
subst 2076 2068 359 2117 2119
+ 1 2071
= 2072 2121
= 2070 1
* 240 1418
* 177 1423
= 2125 1
* 5 240
* 2127 158
* 361 1
* 17 1636
= 2129 2130
spec 1276 240 1277
spec 2131 158 2132
* 240 5
* 2134 158
* 259 160
= 2136 1310
spec 1637 5 1638
refl 2135
law 2139
subst 2137 2134 2127 2138 2140
= 1 2136
* 259 1
* 177 67
= 2143 2144
spec 2020 5 2021
spec 2145 158 2146
subst 2142 2135 2124 2147 2140
subst 2126 2135 2128 2141 2148
subst 2126 2128 356 2133 2149
* 240 159
* 177 325
= 2152 1636
refl 2151
law 2154
subst 2153 159 1418 1570 2155
* 185 1
* 177 161
= 2157 2158
spec 2020 158 2021
spec 2159 5 2160
subst 2123 2151 2124 2156 2161
subst 2123 2124 356 2150 2162
refl 2069
law 2164
subst 2122 2067 356 2163 2165
subst 2073 2074 1805 2120 2166
* 2064 1
+ 2157 2111
= 2168 2169
+ 184 5
* 2171 1
+ 2111 56
= 2172 2173
all 2174
spec 77 245 176
spec 2175 185 2176
spec 2170 5 2177
subst 2066 2069 1805 2167 2178
= 231 145
+ 184 1
+ 1 184
= 2181 2182
spec 15 185 176
spec 2183 245 2184
refl 251
law 2186
subst 2180 246 2062 2185 2187
subst 2061 2063 1805 2179 2188
refl 253
law 2190
subst 2060 251 1805 2189 2191
subst 1864 1930 1866 2058 2192
subst 1864 1866 1807 1929 2193
refl 254
law 2195
subst 1863 253 1807 2194 2196
subst 1860 1861 1807 1862 2197
refl 255
law 2199
subst 1859 254 1807 2198 2200
subst 1804 1808 383 1858 2201
refl 335
law 2203
subst 1803 255 383 2202 2204
subst 379 765 392 1801 2205
subst 379 392 376 764 2206
subst 378 335 376 2207 2204
+ 358 191
+ 357 2209
+ 355 2210
+ 352 2211
+ 362 1606
+ 361 2213
+ 360 2214
+ 359 2215
+ 356 2216
+ 354 2217
+ 353 2218
+ 2212 2219
+ 403 158
+ 402 2221
+ 401 2222
+ 359 2223
+ 406 191
+ 405 2225
+ 404 2226
+ 363 2227
+ 396 2228
+ 395 2229
+ 394 2230
+ 393 2231
+ 2224 2232
= 2233 1
+ 2211 2219
+ 352 2235
+ 2223 2232
+ 359 2237
= 2238 419
= 2237 1
+ 354 372
+ 353 2241
+ 355 2242
+ 395 470
+ 394 2244
+ 393 2245
+ 401 2246
= 2247 1
+ 355 2241
+ 353 2249
+ 401 2245
+ 393 2251
= 2252 421
+ 401 442
+ 394 480
= 2254 2255
spec 1105 354 1106
spec 2256 372 2257
refl 2250
law 2259
subst 2253 2249 374 2258 2260
+ 401 421
+ 393 480
= 2262 2263
spec 1105 353 1106
spec 2264 2241 2265
subst 2248 2250 375 2261 2266
+ 2210 2219
+ 355 2268
+ 2222 2232
+ 401 2270
= 2271 480
= 2270 1
+ 356 370
+ 354 2274
+ 353 2275
+ 357 2276
+ 395 469
+ 394 2278
+ 393 2279
+ 402 2280
= 2281 1
+ 357 2275
+ 353 2283
+ 402 2279
+ 393 2285
= 2286 421
= 2285 1
+ 357 2274
+ 354 2289
+ 402 2278
+ 394 2291
= 2292 442
+ 402 482
+ 395 536
= 2294 2295
* 125 205
+ 2297 8
+ 2297 1
+ 5 2299
= 2298 2300
all 2301
spec 34 357 176
spec 2302 356 2303
spec 2296 370 2304
refl 2290
law 2306
subst 2293 2289 372 2305 2307
+ 402 442
+ 394 536
= 2309 2310
spec 2302 354 2303
spec 2311 2274 2312
subst 2288 2290 2241 2308 2313
refl 2284
law 2315
subst 2287 2283 2241 2314 2316
+ 402 421
+ 393 536
= 2318 2319
spec 2302 353 2303
spec 2320 2275 2321
subst 2282 2284 2242 2317 2322
+ 2209 2219
+ 357 2324
+ 2221 2232
+ 402 2326
= 2327 536
= 2326 1
+ 356 369
+ 354 2330
+ 353 2331
+ 358 2332
+ 395 468
+ 394 2334
+ 393 2335
+ 403 2336
= 2337 1
+ 358 2331
+ 353 2339
+ 403 2335
+ 393 2341
= 2342 421
= 2341 1
+ 358 2330
+ 354 2345
+ 403 2334
+ 394 2347
= 2348 442
+ 403 482
+ 395 538
= 2350 2351
spec 1135 356 1136
spec 2352 369 2353
refl 2346
law 2355
subst 2349 2345 2274 2354 2356
+ 403 442
+ 394 538
= 2358 2359
spec 1135 354 1136
spec 2360 2330 2361
subst 2344 2346 2275 2357 2362
refl 2340
law 2364
subst 2343 2339 2275 2363 2365
+ 403 421
+ 393 538
= 2367 2368
spec 1135 353 1136
spec 2369 2331 2370
subst 2338 2340 2276 2366 2371
+ 191 2219
+ 358 2373
+ 158 2232
+ 403 2375
= 2376 538
= 2375 1
+ 191 2218
+ 353 2379
+ 158 2231
+ 393 2381
= 2382 421
= 2381 1
+ 191 2217
+ 354 2385
+ 158 2230
+ 394 2387
= 2388 442
= 2387 1
+ 191 2216
+ 356 2391
+ 158 2229
+ 395 2393
= 2394 482
= 2393 1
+ 191 2215
+ 359 2397
+ 158 2228
+ 396 2399
= 2400 540
= 2399 1
+ 191 2214
+ 360 2403
+ 158 2227
+ 363 2405
= 2406 613
= 2405 1
+ 191 2213
+ 361 2409
+ 158 2226
+ 404 2411
= 2412 620
= 2411 1
+ 191 1606
+ 362 2415
+ 158 2225
+ 405 2417
= 2418 627
= 2417 1
+ 191 180
+ 363 2421
+ 158 191
+ 406 2423
= 2424 629
spec 996 180 997
refl 2422
law 2427
subst 2425 2421 364 2426 2428
+ 158 629
+ 406 635
= 2430 2431
spec 1009 363 1010
spec 2432 180 2433
subst 2420 2422 365 2429 2434
refl 2416
law 2436
subst 2419 2415 365 2435 2437
+ 158 627
= 2439 1054
spec 1009 362 1010
spec 2440 1606 2441
subst 2414 2416 366 2438 2442
refl 2410
law 2444
subst 2413 2409 366 2443 2445
spec 1757 2213 1758
subst 2408 2410 367 2446 2447
refl 2404
law 2449
subst 2407 2403 367 2448 2450
spec 1004 2214 1011
subst 2402 2404 368 2451 2452
refl 2398
law 2454
subst 2401 2397 368 2453 2455
+ 158 540
+ 396 635
= 2457 2458
spec 1009 359 1010
spec 2459 2215 2460
subst 2396 2398 369 2456 2461
refl 2392
law 2463
subst 2395 2391 369 2462 2464
+ 158 482
+ 395 635
= 2466 2467
spec 1009 356 1010
spec 2468 2216 2469
subst 2390 2392 2330 2465 2470
refl 2386
law 2472
subst 2389 2385 2330 2471 2473
+ 158 442
+ 394 635
= 2475 2476
spec 1009 354 1010
spec 2477 2217 2478
subst 2384 2386 2331 2474 2479
refl 2380
law 2481
subst 2383 2379 2331 2480 2482
+ 158 421
+ 393 635
= 2484 2485
spec 1009 353 1010
spec 2486 2218 2487
subst 2378 2380 2332 2483 2488
refl 2374
law 2490
subst 2377 2373 2332 2489 2491
+ 2221 1
= 2493 1018
spec 1203 191 1204
spec 2494 2219 2495
subst 2329 2374 2333 2492 2496
subst 2329 2333 2276 2372 2497
refl 2325
law 2499
subst 2328 2324 2276 2498 2500
+ 2222 1
+ 402 2493
= 2502 2503
+ 2297 5
+ 2505 1
= 2506 2298
all 2507
spec 23 357 176
spec 2508 2209 2509
spec 2504 2219 2510
subst 2273 2325 2277 2501 2511
subst 2273 2277 2242 2323 2512
refl 2269
law 2514
subst 2272 2268 2242 2513 2515
+ 2223 1
+ 401 2502
= 2517 2518
spec 1218 2210 1219
spec 2519 2219 2520
subst 2240 2269 2243 2516 2521
subst 2240 2243 375 2267 2522
refl 2236
law 2524
subst 2239 2235 375 2523 2525
+ 2224 1
+ 359 2517
= 2527 2528
+ 396 5
+ 2530 1
+ 396 8
= 2531 2532
all 2533
spec 23 352 176
spec 2534 2211 2535
spec 2529 2219 2536
subst 2234 2236 376 2526 2537
+ 2212 279
+ 2224 332
= 2540 2527
= 332 1
+ 359 1741
+ 356 2543
+ 354 2544
+ 353 2545
+ 1607 2546
+ 363 2225
+ 396 1743
+ 395 2549
+ 394 2550
+ 393 2551
+ 2548 2552
= 2553 1
+ 359 2214
+ 356 2555
+ 354 2556
+ 353 2557
+ 360 2558
+ 396 2227
+ 395 2560
+ 394 2561
+ 393 2562
+ 363 2563
= 2564 1
+ 360 2557
+ 353 2566
+ 363 2562
+ 393 2568
= 2569 421
= 2568 1
+ 360 2556
+ 354 2572
+ 363 2561
+ 394 2574
= 2575 442
= 2574 1
+ 360 2555
+ 356 2578
+ 363 2560
+ 395 2580
= 2581 482
+ 363 540
+ 396 613
= 2583 2584
+ 406 8
+ 5 629
= 2586 2587
all 2588
spec 34 360 176
spec 2589 359 2590
spec 2585 2214 2591
refl 2579
law 2593
subst 2582 2578 2216 2592 2594
+ 363 482
+ 395 613
= 2596 2597
spec 2589 356 2590
spec 2598 2555 2599
subst 2577 2579 2217 2595 2600
refl 2573
law 2602
subst 2576 2572 2217 2601 2603
+ 363 442
+ 394 613
= 2605 2606
spec 2589 354 2590
spec 2607 2556 2608
subst 2571 2573 2218 2604 2609
refl 2567
law 2611
subst 2570 2566 2218 2610 2612
+ 363 421
+ 393 613
= 2614 2615
spec 2589 353 2590
spec 2616 2557 2617
subst 2565 2567 2219 2613 2618
+ 1606 2546
+ 360 2620
+ 2225 2552
+ 363 2622
= 2623 613
= 2622 1
+ 362 180
+ 361 2626
+ 359 2627
+ 356 2628
+ 354 2629
+ 353 2630
+ 363 2631
+ 405 191
+ 404 2633
+ 396 2634
+ 395 2635
+ 394 2636
+ 393 2637
+ 406 2638
= 2639 1
+ 363 2630
+ 353 2641
+ 406 2637
+ 393 2643
= 2644 421
= 2643 1
+ 363 2629
+ 354 2647
+ 406 2636
+ 394 2649
= 2650 442
= 2649 1
+ 363 2628
+ 356 2653
+ 406 2635
+ 395 2655
= 2656 482
= 2655 1
+ 363 2627
+ 359 2659
+ 406 2634
+ 396 2661
= 2662 540
= 2661 1
+ 363 2626
+ 361 2665
+ 406 2633
+ 404 2667
= 2668 620
+ 406 627
+ 405 629
= 2670 2671
spec 1180 362 1181
spec 2672 180 2673
refl 2666
law 2675
subst 2669 2665 2213 2674 2676
+ 406 620
+ 404 629
= 2678 2679
spec 1180 361 1181
spec 2680 2626 2681
subst 2664 2666 2214 2677 2682
refl 2660
law 2684
subst 2663 2659 2214 2683 2685
+ 406 540
+ 396 629
= 2687 2688
spec 1180 359 1181
spec 2689 2627 2690
subst 2658 2660 2555 2686 2691
refl 2654
law 2693
subst 2657 2653 2555 2692 2694
+ 406 482
+ 395 629
= 2696 2697
spec 1180 356 1181
spec 2698 2628 2699
subst 2652 2654 2556 2695 2700
refl 2648
law 2702
subst 2651 2647 2556 2701 2703
+ 406 442
+ 394 629
= 2705 2706
spec 1180 354 1181
spec 2707 2629 2708
subst 2646 2648 2557 2704 2709
refl 2642
law 2711
subst 2645 2641 2557 2710 2712
+ 406 421
+ 393 629
= 2714 2715
spec 1180 353 1181
spec 2716 2630 2717
subst 2640 2642 2558 2713 2718
+ 180 2546
+ 363 2720
+ 191 2552
+ 406 2722
= 2723 629
= 2722 1
+ 180 2545
+ 353 2726
+ 191 2551
+ 393 2728
= 2729 421
= 2728 1
+ 180 2544
+ 354 2732
+ 191 2550
+ 394 2734
= 2735 442
= 2734 1
+ 180 2543
+ 356 2738
+ 191 2549
+ 395 2740
= 2741 482
= 2740 1
+ 180 1741
+ 359 2744
+ 191 1743
+ 396 2746
= 2747 540
= 2746 1
+ 180 362
+ 361 2750
+ 191 405
+ 404 2752
= 2753 620
spec 1623 362 1624
refl 2751
law 2756
subst 2754 2750 2626 2755 2757
spec 656 362 657
subst 2749 2751 2627 2758 2759
refl 2745
law 2761
subst 2748 2744 2627 2760 2762
+ 191 540
= 2764 709
spec 638 359 639
spec 2765 1741 2766
subst 2743 2745 2628 2763 2767
refl 2739
law 2769
subst 2742 2738 2628 2768 2770
spec 1837 2543 1838
subst 2737 2739 2629 2771 2772
refl 2733
law 2774
subst 2736 2732 2629 2773 2775
spec 1846 2544 1847
subst 2731 2733 2630 2776 2777
refl 2727
law 2779
subst 2730 2726 2630 2778 2780
spec 1855 2545 1856
subst 2725 2727 2631 2781 2782
refl 2721
law 2784
subst 2724 2720 2631 2783 2785
+ 2225 1
= 2787 632
+ 1175 5
+ 2789 1
= 2790 1176
all 2791
spec 23 363 176
spec 2792 180 2793
spec 2788 2546 2794
subst 2625 2721 2632 2786 2795
subst 2625 2632 2558 2719 2796
refl 2621
law 2798
subst 2624 2620 2558 2797 2799
+ 2548 1
+ 363 2787
= 2801 2802
+ 406 5
+ 2804 1
= 2805 2586
all 2806
spec 23 360 176
spec 2807 1606 2808
spec 2803 2546 2809
subst 2554 2621 2559 2800 2810
subst 2554 2559 2219 2619 2811
+ 1607 278
+ 2548 331
= 2814 2801
= 331 1
+ 359 361
+ 354 2817
+ 356 362
+ 353 2819
+ 2818 2820
+ 396 404
+ 394 2822
+ 395 405
+ 393 2824
+ 2823 2825
= 2826 1
+ 353 2544
+ 354 2828
+ 394 421
+ 393 442
= 2830 2831
spec 450 353 451
spec 2832 2544 2833
+ 2817 2820
+ 354 2835
+ 2822 2825
+ 394 2837
= 2838 442
= 2837 1
+ 356 1741
+ 353 2841
+ 359 2842
+ 395 1743
+ 393 2844
+ 396 2845
= 2846 1
+ 359 2841
+ 353 2848
+ 396 2844
+ 393 2850
= 2851 421
+ 396 482
= 2853 1924
spec 548 356 549
spec 2854 1741 2855
refl 2849
law 2857
subst 2852 2848 2544 2856 2858
spec 1916 2841 1917
subst 2847 2849 2828 2859 2860
+ 361 2820
+ 359 2862
+ 404 2825
+ 396 2864
= 2865 540
= 2864 1
+ 361 2819
+ 353 2868
+ 404 2824
+ 393 2870
= 2871 421
+ 404 482
+ 395 620
= 2873 2874
spec 830 356 831
spec 2875 362 2876
refl 2869
law 2878
subst 2872 2868 2841 2877 2879
+ 404 421
+ 393 620
= 2881 2882
spec 830 353 831
spec 2883 2819 2884
subst 2867 2869 2842 2880 2885
refl 2863
law 2887
subst 2866 2862 2842 2886 2888
+ 2822 1
+ 396 620
= 2890 2891
spec 714 361 715
spec 2892 2820 2893
subst 2840 2863 2843 2889 2894
subst 2840 2843 2828 2861 2895
refl 2836
law 2897
subst 2839 2835 2828 2896 2898
+ 2823 1
+ 394 2890
= 2900 2901
spec 744 2817 745
spec 2902 2820 2903
subst 2827 2836 2829 2899 2904
subst 2827 2829 2546 2834 2905
+ 2818 277
+ 2823 330
= 2908 2900
= 330 1
* 1420 240
* 1425 177
= 2912 1
* 1310 240
* 1419 240
+ 2914 2915
* 1422 177
* 1424 177
+ 2917 2918
= 2919 1
+ 353 2915
+ 393 2918
= 2922 421
= 2918 1
* 1418 240
+ 2925 362
* 1423 177
+ 2927 405
= 2928 1764
= 2927 1
* 5 1305
* 17 1307
= 2932 67
refl 2931
law 2934
subst 2933 1305 245 1313 2935
spec 1456 240 1457
subst 2930 2931 356 2936 2937
refl 2926
law 2939
subst 2929 2925 356 2938 2940
spec 1466 240 1475
subst 2924 2926 2819 2941 2942
refl 2921
law 2944
subst 2923 2915 2819 2943 2945
+ 1 2918
= 2919 2947
= 2917 1
* 1 1256
* 5 1258
= 2951 56
refl 2950
law 2953
subst 2952 1256 241 1265 2954
spec 1494 240 1495
subst 2949 2950 353 2955 2956
refl 2916
law 2958
subst 2948 2914 353 2957 2959
subst 2920 2921 2820 2946 2960
spec 1504 240 1513
subst 2913 2916 2820 2961 2962
= 330 1340
refl 277
law 2965
subst 2964 164 1420 1583 2966
subst 2910 2911 2820 2963 2967
refl 2907
law 2969
subst 2909 277 2820 2968 2970
+ 1 330
= 331 2972
= 324 1
* 1231 177
* 1235 180
= 2976 1
* 1228 177
* 1230 177
+ 2978 2979
* 1229 180
* 1234 180
+ 2981 2982
= 2983 1
+ 354 2979
+ 394 2982
= 2986 442
= 2982 1
+ 1241 361
* 1233 180
+ 2990 404
+ 1 404
= 2991 2992
= 2990 1
* 17 1485
= 2995 67
refl 1308
law 2997
subst 2996 1307 185 1488 2998
spec 1271 177 1278
subst 2994 1308 359 2999 3000
refl 2989
law 3002
subst 2993 1241 359 3001 3003
spec 1287 177 1296
subst 2988 2989 2817 3004 3005
refl 2985
law 3007
subst 2987 2979 2817 3006 3008
+ 1 2982
= 2983 3010
= 2981 1
* 1 1445
* 5 1447
= 3014 56
refl 3013
law 3016
subst 3015 1445 242 1450 3017
spec 1319 177 1321
subst 3012 3013 354 3018 3019
refl 2980
law 3021
subst 3011 2978 354 3020 3022
subst 2984 2985 2818 3009 3023
spec 1330 177 1337
subst 2977 2980 2818 3024 3025
= 324 1516
refl 276
law 3028
subst 3027 169 1231 1407 3029
subst 2974 2975 2818 3026 3030
refl 278
law 3032
subst 2973 276 2818 3031 3033
subst 2816 2907 2821 2971 3034
subst 2816 2821 2546 2906 3035
refl 2813
law 3037
subst 2815 278 2546 3036 3038
+ 1 331
= 332 3040
= 319 1
+ 1607 0
add0 1607
law 3044
+ 1607 274
+ 2548 318
= 3047 2801
= 318 1
* 770 0
mul0 770
law 3051
= 318 1611
refl 274
law 3054
subst 3053 261 770 1786 3055
subst 3049 3050 0 3052 3056
refl 3046
law 3058
subst 3048 274 0 3057 3059
+ 1 318
= 319 3061
= 313 1
* 1607 51
* 2548 51
= 3065 1
* 360 51
* 1606 51
+ 3067 3068
* 363 51
* 2225 51
+ 3070 3071
= 3072 1
+ 360 3068
+ 363 3071
= 3075 613
= 3071 1
* 180 51
+ 3070 3078
* 406 51
+ 3080 1683
= 3081 1
+ 363 3078
+ 406 1683
= 3084 629
spec 53 180 176
refl 3083
law 3087
subst 3085 3078 180 3086 3088
+ 1 1683
= 3081 3090
spec 53 363 176
refl 3079
law 3093
subst 3091 3070 363 3092 3094
subst 3082 3083 1606 3089 3095
* 2225 1
* 406 1
* 191 1
+ 3098 3099
= 3097 3100
* 2789 1
* 1175 1
+ 3103 56
= 3102 3104
all 3105
spec 77 363 176
spec 3106 180 3107
spec 3101 51 3108
subst 3077 3079 1606 3096 3109
refl 3074
law 3111
subst 3076 3068 1606 3110 3112
+ 1 3071
= 3072 3114
spec 53 360 176
refl 3069
law 3117
subst 3115 3067 360 3116 3118
subst 3073 3074 1607 3113 3119
* 2548 1
* 363 1
+ 3122 3097
= 3121 3123
* 2804 1
+ 3098 56
= 3125 3126
all 3127
spec 77 360 176
spec 3128 1606 3129
spec 3124 51 3130
subst 3066 3069 1607 3120 3131
= 313 52
refl 273
law 3134
subst 3133 266 1607 1657 3135
subst 3063 3064 1607 3132 3136
refl 275
law 3138
subst 3062 273 1607 3137 3139
subst 3042 3046 3043 3060 3140
subst 3042 3043 1607 3045 3141
refl 279
law 3143
subst 3041 275 1607 3142 3144
subst 2542 2813 2547 3039 3145
subst 2542 2547 2219 2812 3146
refl 2539
law 3148
subst 2541 279 2219 3147 3149
+ 1 332
= 333 3151
= 286 1
+ 357 358
+ 355 3154
+ 352 3155
+ 191 3156
+ 402 403
+ 401 3158
+ 359 3159
+ 158 3160
= 3161 1
+ 191 3155
+ 352 3163
+ 158 3159
+ 359 3165
= 3166 419
= 3165 1
+ 191 3154
+ 355 3169
+ 158 3158
+ 401 3171
= 3172 480
= 3171 1
+ 191 358
+ 357 3175
+ 158 403
+ 402 3177
= 3178 536
spec 996 358 997
refl 3176
law 3181
subst 3179 3175 2209 3180 3182
spec 1028 358 1029
subst 3174 3176 2210 3183 3184
refl 3170
law 3186
subst 3173 3169 2210 3185 3187
spec 1037 3154 1038
subst 3168 3170 2211 3188 3189
refl 3164
law 3191
subst 3167 3163 2211 3190 3192
spec 1046 3155 1047
subst 3162 3164 2212 3193 3194
= 286 635
= 285 1
+ 0 3156
spec 3 3156 176
= 285 2
= 284 1
+ 352 355
+ 3154 3202
+ 359 401
+ 3158 3204
= 3205 1
+ 355 358
+ 352 3207
+ 357 3208
+ 401 403
+ 359 3210
+ 402 3211
= 3212 1
+ 357 3207
+ 352 3214
+ 402 3210
+ 359 3216
= 3217 419
+ 402 480
+ 401 536
= 3219 3220
spec 2302 355 2303
spec 3221 358 3222
refl 3215
law 3224
subst 3218 3214 3155 3223 3225
+ 402 419
+ 359 536
= 3227 3228
spec 2302 352 2303
spec 3229 3207 3230
subst 3213 3215 3156 3226 3231
+ 358 3202
+ 357 3233
+ 403 3204
+ 402 3235
= 3236 536
= 3235 1
+ 358 355
+ 352 3239
+ 403 401
+ 359 3241
= 3242 419
+ 1 403
= 538 3244
spec 15 358 176
spec 3245 355 3246
refl 3240
law 3248
subst 3243 3239 3207 3247 3249
spec 1144 355 1145
subst 3238 3240 3208 3250 3251
refl 3234
law 3253
subst 3237 3233 3208 3252 3254
+ 3158 1
= 3256 1128
spec 2508 358 2509
spec 3257 3202 3258
subst 3206 3234 3209 3255 3259
subst 3206 3209 3156 3232 3260
+ 3154 247
+ 3158 192
= 3263 3256
= 192 1
* 2062 1
* 2064 5
= 3267 1
* 245 1
+ 3269 2157
* 184 5
+ 2068 3271
= 3272 1
+ 352 2157
+ 359 3271
= 3275 419
= 3271 1
* 177 1310
* 180 1422
= 3279 1
* 1340 160
spec 1952 160 1953
* 1636 160
* 1956 178
= 3284 1262
refl 3283
law 3286
subst 3285 1636 1340 1959 3287
= 1 3284
spec 1966 160 1973
subst 3289 3283 3278 3290 3287
subst 3280 3283 3281 3288 3291
subst 3280 3281 355 3282 3292
* 180 326
= 3294 1645
refl 2158
law 3296
subst 3295 161 1310 1564 3297
spec 2113 1 2114
subst 3277 2158 3278 3298 3299
subst 3277 3278 355 3293 3300
refl 3274
law 3302
subst 3276 2157 355 3301 3303
+ 1 3271
= 3272 3305
= 2068 1
* 240 1228
= 2078 1
* 2000 158
spec 2005 158 2006
* 1464 158
= 2088 1310
refl 3312
law 3314
subst 3313 1464 2000 2012 3315
= 1 2088
spec 2019 158 2022
subst 3317 3312 3308 3318 3315
subst 3309 3312 3310 3316 3319
subst 3309 3310 352 3311 3320
* 240 166
= 2105 1636
refl 3322
law 3324
subst 3323 166 1228 1388 3325
spec 2159 1 2160
subst 3307 3322 3308 3326 3327
subst 3307 3308 352 3321 3328
refl 3270
law 3330
subst 3306 3269 352 3329 3331
subst 3273 3274 3202 3304 3332
spec 2170 1 2177
subst 3268 3270 3202 3333 3334
= 192 61
refl 247
law 3337
subst 3336 246 2062 2185 3338
subst 3265 3266 3202 3335 3339
refl 3262
law 3341
subst 3264 247 3202 3340 3342
+ 1 192
= 284 3344
= 227 1
* 241 5
* 242 5
+ 3347 3348
* 179 17
* 181 17
+ 3350 3351
= 3352 1
+ 357 3348
+ 402 3351
= 3355 536
= 3351 1
* 177 1418
* 180 1423
= 3359 1
* 2002 158
spec 2085 158 2086
* 2009 158
* 2089 160
= 3364 1310
refl 3363
law 3366
subst 3365 2009 2002 2092 3367
= 1 3364
spec 2099 158 2100
subst 3369 3363 3358 3370 3367
subst 3360 3363 3361 3368 3371
subst 3360 3361 358 3362 3372
* 177 159
* 180 325
= 3375 1645
refl 3374
law 3377
subst 3376 159 1418 1570 3378
spec 1986 5 1987
subst 3357 3374 3358 3379 3380
subst 3357 3358 358 3373 3381
refl 3354
law 3383
subst 3356 3348 358 3382 3384
+ 1 3351
= 3352 3386
= 3350 1
* 240 1229
* 177 1233
= 3390 1
* 2127 160
spec 2131 160 2132
* 2134 160
* 259 178
= 3395 1262
refl 3394
law 3397
subst 3396 2134 2127 2138 3398
= 1 3395
spec 2145 160 2146
subst 3400 3394 3389 3401 3398
subst 3391 3394 3392 3399 3402
subst 3391 3392 357 3393 3403
* 240 165
* 177 320
= 3406 1636
refl 3405
law 3408
subst 3407 165 1229 1394 3409
spec 2035 5 2036
subst 3388 3405 3389 3410 3411
subst 3388 3389 357 3404 3412
refl 3349
law 3414
subst 3387 3347 357 3413 3415
subst 3353 3354 3154 3385 3416
spec 2045 5 2053
subst 3346 3349 3154 3417 3418
refl 248
law 3420
subst 3345 244 3154 3419 3421
subst 3201 3262 3203 3343 3422
subst 3201 3203 3156 3261 3423
refl 249
law 3425
subst 3200 248 3156 3424 3426
subst 3197 3198 3156 3199 3427
refl 250
law 3429
subst 3196 249 3156 3428 3430
subst 3153 3157 2212 3195 3431
refl 281
law 3433
subst 3152 250 2212 3432 3434
subst 334 2539 2220 3150 3435
subst 334 2220 376 2538 3436
subst 334 376 335 2208 3437
subst 334 335 282 351 3438
mp 283 309 3439
intro 3440
+ 1516 342
+ 340 3442
+ 324 1340
+ 319 3444
= 3443 3445
= 1 329
subst 3447 164 169 176 1581
+ 52 339
+ 324 342
+ 3449 3450
+ 313 1611
+ 3452 3450
= 3451 3453
= 1 317
subst 3455 261 266 176 1784
+ 273 267
+ 276 270
+ 3457 3458
refl 3459
law 3460
subst 3454 266 261 3456 3461
subst 3446 169 164 3448 3462
mp 280 3441 3463
mp 256 257 3464
intro 3465
mp 238 239 3466
intro 3467
mp 226 176 3468
intro 3469
gen 3470
mp 172 176 3471
intro 3472
dne 3473
mp 203 176 3474
intro 3475
gen 3476
mp 175 176 3477
intro 3478
dne 3479
intro 3480
intro 3481
gen 3482
gen 3483
gen 3484
gen 3485
gen 3486
gen 3487
gen 3488
gen 3489
intro 3490
= 1365 125
imp 3492 86
all 3493
imp 3494 86
imp 3495 86
= 126 240
imp 3497 86
all 3498
imp 3499 86
= 17 125
imp 3501 86
+ 145 144
+ 148 147
= 3503 3504
spec 111 1 176
mp 105 3506 176
+ 240 106
= 3508 177
* 125 106
+ 360 362
+ 3510 3511
+ 131 3511
= 3512 3513
= 3510 131
* 240 106
= 3516 3510
= 240 125
imp 3517 3518
* 177 106
= 3520 132
= 177 5
imp 3521 3522
all 3523
spec 140 125 176
spec 3524 17 3525
spec 3519 1 3526
* 240 6
+ 3528 1
* 125 6
+ 3530 1
= 3529 3531
= 3528 3530
imp 3532 3533
* 177 95
+ 3535 1
= 3536 8
= 3535 5
imp 3537 3538
all 3539
spec 40 3510 176
spec 3540 131 3541
spec 3534 3511 3542
mp 3514 3543 176
mp 3515 3527 3544
intro 3545
+ 363 405
+ 3528 3547
= 3548 1
* 125 3508
+ 360 3550
+ 177 6
* 240 3552
+ 363 3553
= 3554 1
* 17 3508
+ 362 3556
* 125 3552
+ 405 3558
= 3559 1
+ 17 3511
+ 145 3561
+ 3530 3547
= 1 3563
= 3563 1
+ 145 17
+ 3566 3511
+ 144 125
+ 3568 1
+ 144 126
= 3569 3570
+ 360 5
+ 3572 1
+ 360 8
= 3573 3574
all 3575
spec 23 145 176
spec 3576 17 3577
spec 3571 3511 3578
+ 1 3547
= 3563 3580
= 3530 1
+ 51 1
* 17 3583
+ 51 5
* 125 3585
= 3586 1
+ 17 145
spec 1355 145 1356
* 17 51
+ 3590 67
* 125 51
+ 3592 1272
= 3593 1
+ 17 67
+ 125 1272
= 3596 126
= 1285 147
spec 63 17 176
spec 3598 1 3599
refl 3595
law 3601
subst 3597 67 145 3600 3602
+ 1 1272
= 3593 3604
spec 53 17 176
refl 3591
law 3607
subst 3605 3590 17 3606 3608
subst 3594 3595 3588 3603 3609
* 125 3583
+ 3592 1285
= 3611 3612
* 240 8
+ 2134 1464
= 3614 3615
all 3616
spec 71 17 176
spec 3617 51 3618
spec 3613 1 3619
subst 3587 3591 3588 3610 3620
subst 3587 3588 3566 3589 3621
= 3530 1285
= 6 1
+ 1 51
spec 15 1 176
spec 14 51 3626
+ 5 51
= 1 3628
= 3628 1
+ 1 0
s 3631
+ 5 0
s 3633
= 3634 106
add0 1
law 3636
refl 3632
law 3638
subst 3635 3631 1 3637 3639
addS 1 0
law 3641
subst 3630 3632 106 3640 3642
refl 3625
law 3644
subst 3629 3625 106 3643 3645
subst 3624 3625 3583 3627 3646
refl 131
law 3648
subst 3623 106 3583 3647 3649
subst 3582 3584 3566 3622 3650
refl 3513
law 3652
subst 3581 131 3566 3651 3653
subst 3565 3567 3562 3579 3654
subst 3564 3513 3562 3655 3653
+ 17 360
+ 145 3657
+ 362 3658
+ 125 363
+ 144 3660
+ 405 3661
= 3662 1
+ 362 3657
+ 145 3664
+ 405 3660
+ 144 3666
+ 144 1
= 3667 3668
= 3666 1
+ 362 360
+ 17 3671
+ 405 363
+ 125 3673
= 3674 126
spec 1765 360 1766
refl 3672
law 3677
subst 3675 3671 3511 3676 3678
+ 405 126
+ 125 627
= 3680 3681
spec 920 17 921
spec 3682 360 3683
subst 3670 3672 3561 3679 3684
refl 3665
law 3686
subst 3669 3664 3561 3685 3687
+ 405 3668
+ 144 627
= 3689 3690
spec 920 145 921
spec 3691 3657 3692
subst 3663 3665 3562 3688 3693
= 3559 627
= 3558 1
+ 51 1530
* 17 3697
+ 5 177
+ 51 3699
* 125 3700
= 3701 1
+ 145 360
+ 17 3703
+ 125 3668
= 3705 3570
spec 1368 145 1369
spec 3706 360 3707
* 17 1530
+ 3590 3709
* 125 3699
+ 3592 3711
= 3712 1
+ 17 3709
+ 125 3711
= 3715 126
= 3711 1
+ 67 360
+ 1272 363
= 3719 1253
refl 3718
law 3721
subst 3720 67 145 3600 3722
* 125 8
+ 1272 1285
= 3724 3725
spec 3617 1 3618
spec 3726 240 3727
subst 3717 3718 3703 3723 3728
refl 3714
law 3730
subst 3716 3709 3703 3729 3731
+ 1 3711
= 3712 3733
refl 3710
law 3735
subst 3734 3590 17 3606 3736
subst 3713 3714 3704 3732 3737
spec 3613 1530 3619
subst 3702 3710 3704 3738 3739
subst 3702 3704 3658 3708 3740
= 3558 1285
= 3552 1
+ 240 3583
+ 177 3585
= 3745 1
+ 51 1365
+ 177 5
+ 51 3748
= 3749 3583
+ 1 177
= 1541 3751
spec 15 240 176
spec 3752 1 3753
refl 3747
law 3755
subst 3750 1365 1530 3754 3756
+ 177 3583
+ 51 1541
= 3758 3759
+ 180 8
+ 180 1
+ 5 3762
= 3761 3763
all 3764
spec 34 240 176
spec 3765 51 3766
spec 3760 1 3767
subst 3746 3747 3697 3757 3768
= 3552 1541
refl 3508
law 3771
subst 3770 106 3583 3647 3772
subst 3743 3744 3697 3769 3773
refl 3556
law 3775
subst 3742 3508 3697 3774 3776
subst 3696 3698 3658 3741 3777
refl 3557
law 3779
subst 3695 3556 3658 3778 3780
subst 3560 3659 3562 3694 3781
subst 3560 3562 3513 3656 3782
+ 363 1464
+ 405 1285
= 3784 3785
= 1 3552
subst 3787 3508 177 176 3772
subst 3786 177 3508 3788 176
subst 3555 3557 3513 3783 3789
+ 125 362
+ 360 3791
+ 147 3792
= 1 3554
+ 147 3791
+ 360 3795
+ 2127 1
+ 363 3797
+ 2127 613
= 3798 3799
spec 2589 147 2590
spec 3800 3791 3801
= 3554 613
= 3553 1
* 125 3697
* 240 3700
= 3806 1
+ 147 362
+ 125 3808
+ 240 3797
+ 2127 1365
= 3810 3811
spec 1544 147 1545
spec 3812 362 3813
* 125 1530
+ 3592 3815
* 240 51
* 240 3699
+ 3817 3818
= 3819 1
+ 125 3815
+ 240 3818
= 3822 1365
= 3818 1
+ 1285 362
+ 2134 405
= 3826 1764
= 1464 2000
spec 63 125 176
spec 3828 1 3829
refl 3825
law 3831
subst 3827 1285 147 3830 3832
* 177 8
+ 2009 1636
= 3834 3835
all 3836
spec 71 125 176
spec 3837 1 3838
spec 3616 240 3839
subst 3824 3825 3808 3833 3840
refl 3821
law 3842
subst 3823 3815 3808 3841 3843
+ 1 3818
= 3819 3845
spec 53 125 176
refl 3816
law 3848
subst 3846 3592 125 3847 3849
subst 3820 3821 3809 3844 3850
* 240 3583
+ 3817 1464
= 3852 3853
spec 3837 51 3838
spec 3854 1530 3855
subst 3807 3816 3809 3851 3856
subst 3807 3809 3795 3814 3857
= 3553 1464
refl 3550
law 3860
subst 3859 3508 3697 3774 3861
subst 3804 3805 3795 3858 3862
refl 3551
law 3864
subst 3803 3550 3795 3863 3865
subst 3555 3796 3793 3802 3866
subst 3794 3551 3793 3867 3865
+ 147 125
+ 3869 3511
+ 2127 240
+ 3871 3547
= 3872 1
+ 125 3511
+ 147 3874
+ 240 3547
+ 2127 3876
= 3877 3797
+ 240 613
+ 363 1365
= 3879 3880
spec 1544 360 1545
spec 3881 362 3882
refl 3875
law 3884
subst 3878 3874 3792 3883 3885
+ 3871 1
= 3887 3811
+ 361 5
+ 3889 1
+ 361 8
= 3890 3891
all 3892
spec 23 147 176
spec 3893 125 3894
spec 3888 3511 3895
subst 3873 3875 3793 3886 3896
= 3548 3580
= 3528 1
* 240 3585
= 3900 1
+ 125 147
spec 1531 147 1532
+ 3817 2134
= 3904 1
+ 125 1285
+ 240 2134
= 3907 1365
refl 3906
law 3909
subst 3908 1285 147 3830 3910
+ 1 2134
= 3904 3912
refl 3612
law 3914
subst 3913 3592 125 3847 3915
subst 3905 3906 3902 3911 3916
spec 3854 1 3855
subst 3901 3612 3902 3917 3918
subst 3901 3902 3869 3903 3919
= 3528 1464
refl 3510
law 3922
subst 3921 106 3583 3647 3923
subst 3899 3611 3869 3920 3924
refl 3512
law 3926
subst 3898 3510 3869 3925 3927
subst 3549 3870 3793 3897 3928
subst 3549 3793 3551 3868 3929
subst 3549 3551 3513 3790 3930
mp 3514 3546 3931
intro 3932
= 1541 180
= 1 6
= 1 17
refl 5
law 3937
subst 3936 5 106 176 3938
refl 106
law 3940
subst 3935 106 5 3939 3941
subst 3934 5 106 3942 176
mp 3509 3933 3943
mp 142 176 3944
intro 3945
gen 3946
mp 109 3507 3947
intro 3948
dne 3949
intro 3950
= 125 240
= 240 1
= 240 1365
= 1 5
refl 1
law 3956
subst 3955 1 0 176 3957
+ 240 0
= 1 3959
+ 125 0
add0 125
law 3962
refl 3961
law 3964
subst 3960 3961 125 3963 3965
subst 3954 0 1 3958 3966
subst 3953 126 240 176 3967
mp 3952 176 3968
intro 3969
mp 105 3951 3970
mp 37 176 3971
intro 3972
gen 3973
mp 3499 176 3974
intro 3975
dne 3976
intro 3977
+ 144 360
= 3979 1
+ 360 144
= 3981 1
* 17 125
+ 3983 2127
= 1 3984
+ 3983 1
+ 1 3983
= 3986 3987
spec 15 148 176
spec 3988 147 3989
refl 3504
law 3991
subst 3985 3504 149 3990 3992
subst 3982 149 3504 3993 176
= 1 3981
+ 360 1
+ 1 360
= 3996 3997
spec 15 144 176
spec 3998 145 3999
refl 146
law 4001
subst 3995 146 3503 4000 4002
subst 3980 146 3504 3994 4003
mp 3505 3978 4004
intro 4005
= 1 125
refl 17
law 4008
subst 4007 17 125 176 4009
mp 142 176 4010
intro 4011
mp 3502 4006 4012
intro 4013
= 1541 5
imp 4015 86
all 4016
imp 4017 86
imp 4018 86
= 8 177
imp 4020 86
all 4021
imp 4022 86
imp 4019 4023
spec 119 125 176
spec 4024 17 4025
mp 3496 4026 176
mp 3500 4014 4027
mp 151 176 4028
intro 4029
+ 177 106
= 4031 240
+ 363 361
+ 131 4033
+ 3510 4033
= 4034 4035
= 131 3510
= 3510 3516
imp 4038 3952
= 3516 132
= 240 5
imp 4040 4041
all 4042
spec 140 17 176
spec 4043 125 4044
spec 4039 1 4045
= 3531 3529
= 3530 3528
imp 4047 4048
* 240 95
+ 4050 1
= 4051 8
= 4050 5
imp 4052 4053
all 4054
spec 40 131 176
spec 4055 3510 4056
spec 4049 4033 4057
mp 4036 4058 176
mp 4037 4046 4059
subst 4007 17 125 4060 4009
intro 4061
+ 406 404
+ 3530 4063
= 4064 1
* 17 4031
+ 363 4066
+ 180 6
* 125 4068
+ 406 4069
= 4070 1
* 125 4031
+ 361 4072
* 240 4068
+ 404 4074
= 4075 1
+ 361 3660
+ 147 4077
+ 3528 4063
= 1 4079
= 4079 1
+ 361 363
+ 3869 4082
+ 404 406
+ 3871 4084
= 4085 1
+ 125 4082
+ 147 4087
+ 240 4084
+ 2127 4089
= 4090 3797
+ 240 620
+ 404 1365
= 4092 4093
spec 1544 361 1545
spec 4094 363 4095
refl 4088
law 4097
subst 4091 4087 4077 4096 4098
spec 3888 4082 3895
subst 4086 4088 4078 4099 4100
+ 3869 4033
+ 3871 4063
= 4103 3887
spec 1166 361 1167
refl 4102
law 4106
subst 4104 4033 4082 4105 4107
+ 1 4063
= 4079 4109
refl 4035
law 4111
subst 4110 3510 3869 3925 4112
subst 4081 4102 4083 4108 4113
subst 4081 4083 4078 4101 4114
subst 4080 4035 4078 4115 4112
+ 147 3660
+ 361 4117
+ 404 3797
+ 2127 620
= 4119 4120
spec 830 147 831
spec 4121 3660 4122
= 4075 620
= 4074 1
+ 51 3751
* 125 4126
+ 5 180
+ 51 4128
* 240 4129
= 4130 1
+ 147 363
+ 125 4132
spec 3812 363 3813
* 125 3751
+ 3592 4135
* 240 4128
+ 3817 4137
= 4138 1
+ 125 4135
+ 240 4137
= 4141 1365
= 4137 1
+ 1285 363
+ 2134 406
= 4145 1165
refl 4144
law 4147
subst 4146 1285 147 3830 4148
spec 3616 177 3839
subst 4143 4144 4132 4149 4150
refl 4140
law 4152
subst 4142 4135 4132 4151 4153
+ 1 4137
= 4138 4155
refl 4136
law 4157
subst 4156 3592 125 3847 4158
subst 4139 4140 4133 4154 4159
spec 3854 3751 3855
subst 4131 4136 4133 4160 4161
subst 4131 4133 4117 4134 4162
= 4074 1464
= 4068 1
+ 180 3585
= 4166 1
+ 180 5
+ 51 4168
= 4169 3583
+ 1 180
= 3762 4171
spec 15 177 176
spec 4172 1 4173
refl 3759
law 4175
subst 4170 1541 3751 4174 4176
+ 180 3583
+ 51 3762
= 4178 4179
+ 191 8
+ 5 631
= 4181 4182
all 4183
spec 34 177 176
spec 4184 51 4185
spec 4180 1 4186
subst 4167 3759 4126 4177 4187
= 4068 3762
refl 4031
law 4190
subst 4189 106 3583 3647 4191
subst 4165 3758 4126 4188 4192
refl 4072
law 4194
subst 4164 4031 4126 4193 4195
subst 4125 4127 4117 4163 4196
refl 4073
law 4198
subst 4124 4072 4117 4197 4199
subst 4076 4118 4078 4123 4200
subst 4076 4078 4035 4116 4201
+ 406 1285
+ 404 1464
= 4203 4204
= 1 4068
subst 4206 4031 240 176 4191
subst 4205 240 4031 4207 176
subst 4071 4073 4035 4202 4208
+ 17 4082
+ 145 4210
= 1 4070
+ 17 361
+ 145 4213
+ 363 4214
+ 125 404
+ 144 4216
+ 406 4217
= 4218 1
+ 363 4213
+ 145 4220
+ 406 4216
+ 144 4222
= 4223 3668
= 4222 1
+ 17 4033
+ 125 4063
= 4227 126
refl 4226
law 4229
subst 4228 4033 4082 4105 4230
+ 406 126
+ 125 629
= 4232 4233
spec 1180 17 1181
spec 4234 361 4235
subst 4225 4226 4210 4231 4236
refl 4221
law 4238
subst 4224 4220 4210 4237 4239
+ 406 3668
+ 144 629
= 4241 4242
spec 1180 145 1181
spec 4243 4213 4244
subst 4219 4221 4211 4240 4245
= 4070 629
= 4069 1
* 17 4126
* 125 4129
= 4250 1
+ 145 361
+ 17 4252
spec 3706 361 3707
* 17 3751
+ 3590 4255
* 125 4128
+ 3592 4257
= 4258 1
+ 17 4255
+ 125 4257
= 4261 126
= 4257 1
+ 67 361
+ 1272 404
= 4265 2992
refl 4264
law 4267
subst 4266 67 145 3600 4268
spec 3726 177 3727
subst 4263 4264 4252 4269 4270
refl 4260
law 4272
subst 4262 4255 4252 4271 4273
+ 1 4257
= 4258 4275
refl 4256
law 4277
subst 4276 3590 17 3606 4278
subst 4259 4260 4253 4274 4279
spec 3613 3751 3619
subst 4251 4256 4253 4280 4281
subst 4251 4253 4214 4254 4282
= 4069 1285
refl 4066
law 4285
subst 4284 4031 4126 4193 4286
subst 4248 4249 4214 4283 4287
refl 4067
law 4289
subst 4247 4066 4214 4288 4290
subst 4071 4215 4211 4246 4291
subst 4212 4067 4211 4292 4290
+ 3566 4082
spec 3571 4082 3578
+ 3566 4033
+ 3568 4063
= 4297 3569
refl 4296
law 4299
subst 4298 4033 4082 4105 4300
= 4064 4109
refl 4034
law 4303
subst 4302 131 3566 3651 4304
subst 4065 4296 4294 4301 4305
subst 4065 4294 4211 4295 4306
subst 4065 4211 4067 4293 4307
subst 4065 4067 4035 4209 4308
mp 4036 4062 4309
intro 4310
= 3762 177
subst 4312 5 106 3942 176
mp 4032 4311 4313
mp 142 176 4314
intro 4315
gen 4316
mp 109 3507 4317
intro 4318
dne 4319
intro 4320
= 177 1
= 177 1541
+ 177 0
= 1 4324
add0 240
law 4326
refl 3959
law 4328
subst 4325 3959 240 4327 4329
subst 4323 0 1 3958 4330
subst 4322 1365 125 176 4331
mp 3518 176 4332
intro 4333
mp 105 4321 4334
mp 37 176 4335
intro 4336
gen 4337
mp 3494 176 4338
intro 4339
dne 4340
mp 151 176 4341
intro 4342
mp 3496 4030 4343
intro 4344
dne 4345
intro 4346
intro 4347
gen 4348
gen 4349
gen 4350
gen 4351
mp 157 3491 4352
intro 4353
imp 130 86
= 132 131
= 25 125
imp 4357 86
all 4358
imp 4359 86
imp 4037 3501
imp 3500 4361
= 1365 17
imp 4363 86
all 4364
imp 4365 86
= 3510 132
= 125 5
imp 4367 4368
imp 4366 4369
all 4370
spec 137 5 176
spec 4371 17 4372
spec 4362 1 4373
= 1365 5
imp 4375 86
all 4376
imp 4377 86
imp 4378 86
= 8 240
imp 4380 86
all 4381
imp 4382 86
imp 4379 4383
spec 119 17 176
spec 4384 5 4385
mp 4355 4386 176
mp 4360 4374 4387
= 1 3530
subst 4389 131 132 176 3649
mp 4356 4388 4390
subst 3936 5 17 4391 3938
mp 37 176 4392
intro 4393
imp 3515 142
imp 3495 4395
= 1541 17
imp 4397 86
all 4398
imp 4399 86
imp 4400 4042
all 4401
spec 137 17 176
spec 4402 5 4403
spec 4396 1 4404
mp 130 4405 176
mp 133 4406 176
mp 37 176 4407
intro 4408
mp 4355 4394 4409
intro 4410
dne 4411
intro 4412
gen 4413
gen 4414
gen 4415
mp 141 4354 4416
intro 4417
* 1 6
= 4419 0
subst 3953 126 17 176 3967
intro 4421
+ 61 1
= 4423 0
+ 148 1
= 4425 0
imp 4426 104
spec 123 61 176
spec 4427 1 4428
+ 148 5
= 4430 1
* 5 95
= 1 4432
mulS 1 5
law 4434
refl 4419
law 4436
subst 4433 4419 4423 4435 4437
subst 4431 4419 0 176 4438
mp 4424 4429 4439
mp 104 4422 4440
intro 4441
+ 3530 4419
+ 3530 0
= 4443 4444
+ 1 4432
= 4446 3631
= 4432 0
imp 4447 4448
s 125
* 17 4450
+ 1 4451
= 4452 13
= 4451 5
imp 4453 4454
all 4455
spec 46 4419 176
spec 4456 0 4457
spec 4449 3530 4458
+ 4050 4432
= 4460 1
* 126 6
+ 240 5
* 4463 95
= 4464 1
* 17 6
* 125 95
= 4467 1
+ 4050 0
= 1 4469
add0 3530
law 4471
refl 4444
law 4473
subst 4470 4444 3530 4472 4474
= 1 4050
refl 3530
law 4477
subst 4476 3530 4466 176 4478
subst 4468 3530 4444 4475 4479
* 1 95
= 4464 4481
refl 4462
law 4483
subst 4482 126 17 176 4484
subst 4465 4466 4444 4480 4485
+ 61 3568
+ 1 4487
= 1 4464
* 1354 3585
+ 5 240
+ 51 17
* 4491 4492
= 4493 1
+ 1 61
+ 4495 3568
+ 5 148
+ 4497 1
+ 5 4425
= 4498 4499
spec 23 1 176
spec 22 61 4501
spec 4500 3568 4502
* 1 3585
+ 4504 3586
* 5 4492
* 240 4492
+ 4506 4507
= 4508 1
+ 4495 3586
+ 4497 4507
= 4511 4498
= 4507 1
+ 125 144
spec 1531 144 1532
+ 3817 264
= 4516 1
+ 240 264
= 4518 1365
spec 3828 5 3829
refl 3596
law 4521
subst 4519 1272 144 4520 4522
+ 1 264
= 4516 4524
refl 3593
law 4526
subst 4525 3592 125 3847 4527
subst 4517 3596 4514 4523 4528
spec 3854 5 3855
subst 4513 3593 4514 4529 4530
subst 4513 4514 3568 4515 4531
refl 4510
law 4533
subst 4512 3586 3568 4532 4534
+ 1 4507
= 4508 4536
= 4506 1
+ 52 61
* 5 51
+ 4540 148
+ 1 148
= 4541 4542
spec 53 1 176
refl 4539
law 4545
subst 4543 52 1 4544 4546
* 5 3583
+ 4540 56
= 4548 4549
spec 71 1 176
spec 70 51 4551
spec 4550 5 4552
subst 4538 4539 4495 4547 4553
refl 4505
law 4555
subst 4537 4504 4495 4554 4556
subst 4509 4510 4496 4535 4557
* 4491 1
+ 56 1464
= 4559 4560
spec 77 1 176
spec 76 125 4562
spec 4561 3585 4563
subst 4494 4505 4496 4558 4564
subst 4494 4496 4488 4503 4565
* 1354 6
* 4491 95
= 4568 4559
= 95 1
= 25 42
spec 15 5 176
spec 4571 51 4572
+ 17 51
= 1 4574
= 4574 1
+ 17 0
s 4577
= 4578 106
add0 5
law 4580
refl 3634
law 4582
subst 4579 3633 5 4581 4583
addS 5 0
law 4585
subst 4576 3634 6 4584 4586
refl 3628
law 4588
subst 4575 3628 6 4587 4589
subst 4570 3628 3585 4573 4590
refl 4567
law 4592
subst 4569 6 3585 4591 4593
spec 1531 1 1532
subst 4482 126 1354 4595 4484
subst 4465 4567 4490 4594 4596
subst 4465 4490 4488 4566 4597
subst 4489 4462 4488 4598 4484
+ 3568 4495
+ 360 240
+ 4601 4497
= 4602 1
+ 61 125
+ 1 4604
+ 144 4605
+ 148 240
+ 5 4607
+ 360 4608
= 4609 1
+ 144 4604
+ 1 4611
+ 360 4607
+ 5 4613
= 4614 8
+ 360 4425
+ 148 3996
= 4616 4617
+ 363 8
+ 5 613
= 4619 4620
all 4621
spec 34 144 176
spec 4622 61 4623
spec 4618 125 4624
refl 4612
law 4626
subst 4615 4611 4487 4625 4627
+ 5 3996
= 3574 4629
spec 4622 1 4623
spec 4630 4604 4631
subst 4610 4612 4488 4628 4632
+ 125 4495
+ 144 4634
+ 240 4497
+ 360 4636
= 4637 3996
= 4636 1
+ 125 61
+ 1 4640
+ 240 148
+ 5 4642
= 4643 8
spec 1531 61 1532
refl 4641
law 4646
subst 4644 4640 4604 4645 4647
spec 1544 1 1545
spec 1367 61 4649
subst 4639 4641 4605 4648 4650
refl 4635
law 4652
subst 4638 4634 4605 4651 4653
+ 4601 1
+ 360 1365
= 4655 4656
+ 363 5
+ 4658 1
= 4659 4619
all 4660
spec 23 144 176
spec 4661 125 4662
spec 4657 4495 4663
subst 4603 4635 4606 4654 4664
subst 4603 4606 4488 4633 4665
+ 3568 4419
+ 4601 4432
= 4668 4655
= 4432 1
= 4432 56
subst 4671 6 3585 4591 4437
subst 4670 4504 4495 4554 4672
refl 4667
law 4674
subst 4669 4419 4495 4673 4675
= 4460 4446
= 4050 1
= 4050 1464
subst 4679 6 3585 4591 4478
subst 4678 3586 3568 4532 4680
refl 4443
law 4682
subst 4677 3530 3568 4681 4683
subst 4461 4667 4600 4676 4684
subst 4461 4600 4488 4666 4685
subst 4461 4488 4462 4599 4686
subst 4461 4462 4444 4486 4687
mp 4445 4459 4688
mp 4420 4442 4689
mp 142 176 4690
intro 4691
gen 4692
mp 129 176 4693
intro 4694
dne 4695
intro 4696
intro 4697
gen 4698
gen 4699
gen 4700
mp 138 4418 4701
intro 4702
+ 5 106
= 4704 0
= 106 0
imp 4705 4706
imp 122 4707
all 4708
= 3631 0
= 0 0
imp 4710 4711
ind 122
refl 0
law 4714
intro 4715
mp 4712 4713 4716
= 9 0
nz 8
law 4719
s 18
= 4721 1
+ 17 6
= 1 4723
addS 5 1
law 4725
refl 4704
law 4727
subst 4724 4704 9 4726 4728
subst 4722 4704 0 176 4729
mp 4718 4720 4730
intro 4731
dne 4732
intro 4733
intro 4734
gen 4735
mp 4709 4717 4736
gen 4737
mp 124 4703 4738
intro 4739
= 96 5
imp 4741 86
all 4742
imp 4743 86
imp 4744 86
= 8 95
imp 4746 86
all 4747
imp 4748 86
imp 4745 4749
all 4750
imp 119 4751
all 4752
imp 89 86
imp 121 86
all 4755
imp 4756 86
imp 4754 4757
all 4758
ind 119
spec 89 1 176
mp 89 176 4761
intro 4762
dne 4763
intro 4764
gen 4765
mp 4759 4760 4766
= 25 4450
imp 4768 86
all 4769
imp 4770 86
s 240
= 8 4772
imp 4773 86
all 4774
imp 4775 86
= 8 125
imp 4777 86
all 4778
imp 4779 86
spec 102 1 176
spec 101 17 4781
= 126 5
imp 4783 86
all 4784
imp 4785 86
imp 4786 86
spec 4384 1 176
+ 4450 1
= 4789 17
imp 4790 86
all 4791
imp 4792 86
+ 4772 1
= 4794 5
imp 4795 86
all 4796
imp 4797 86
= 4794 6
imp 4799 86
all 4800
imp 4801 86
imp 4378 4802
spec 102 17 176
spec 4803 1 4804
mp 4786 4805 176
subst 4798 106 5 3939 4806
mp 4793 176 4807
intro 4808
mp 4787 4788 4809
mp 4780 4782 4810
subst 4776 106 5 3939 4811
mp 4771 176 4812
intro 4813
gen 4814
mp 109 3507 4815
intro 4816
dne 4817
mp 4749 176 4818
intro 4819
= 8 4450
imp 4821 86
all 4822
imp 4823 86
spec 89 6 176
subst 4824 0 1 3958 4825
mp 4749 176 4826
intro 4827
mp 105 4820 4828
intro 4829
dne 4830
intro 4831
gen 4832
intro 4833
gen 4834
mp 4753 4767 4835
mp 120 4740 4836
intro 4837
imp 4706 86
= 6 106
imp 4840 86
all 4841
imp 4842 86
imp 4839 4843
imp 111 4844
all 4845
imp 4711 86
= 0 106
imp 4848 86
all 4849
imp 4850 86
imp 4847 4851
ind 111
mp 4711 176 4715
intro 4854
dne 4855
intro 4856
mp 4852 4853 4857
= 106 106
spec 4841 1 176
mp 4859 4860 3941
intro 4861
intro 4862
intro 4863
gen 4864
mp 4846 4858 4865
mp 112 4838 4866
intro 4867
= 4789 95
imp 4869 86
all 4870
imp 4871 86
spec 4870 1 176
+ 4450 5
= 4874 106
+ 125 5
= 1 4876
refl 25
law 4878
subst 4877 25 5 176 4879
subst 3936 5 25 4880 3938
= 4874 1
+ 51 42
s 25
s 4876
= 1 4885
= 4885 1
+ 42 51
+ 5 125
+ 4889 51
= 4890 1
+ 1 4492
+ 5 3583
+ 51 8
= 4893 4894
spec 34 1 176
spec 33 51 4896
spec 4895 17 4897
+ 1 4574
+ 125 51
+ 5 4900
= 4901 8
spec 1355 51 1356
refl 4899
law 4904
subst 4902 4574 4492 4903 4905
+ 4889 1
+ 5 126
= 4907 4908
spec 22 17 4501
spec 4909 51 4910
subst 4891 4899 4892 4906 4911
subst 4891 4892 4883 4898 4912
s 42
= 1 4890
+ 42 0
s 4916
+ 4889 0
s 4918
= 4919 106
add0 42
law 4921
refl 4917
law 4923
subst 4920 4916 42 4922 4924
addS 42 0
law 4926
subst 4891 4917 4914 4925 4927
refl 4888
law 4929
subst 4915 4888 4914 4928 4930
= 4885 106
spec 1355 1 1356
refl 4884
law 4934
subst 4932 25 42 4933 4935
subst 4887 4914 4888 4931 4936
subst 4887 4888 4883 4913 4937
subst 4886 4884 4883 4938 4935
+ 4492 1
+ 51 125
+ 4941 5
= 4942 1
+ 51 25
+ 51 4876
= 4945 3583
refl 4944
law 4947
subst 4946 25 42 4933 4948
+ 4941 1
+ 51 126
= 4950 4951
+ 3585 1
= 4953 4894
all 4954
spec 23 51 176
spec 4955 17 4956
spec 4952 1 4957
subst 4943 4944 4883 4949 4958
= 4874 13
= 4450 1
= 1 4900
= 4900 1
s 3961
= 4964 106
add0 17
law 4966
refl 4578
law 4968
subst 4965 4577 17 4967 4969
addS 17 0
law 4971
subst 4963 4578 95 4970 4972
refl 4574
law 4974
subst 4962 4574 95 4973 4975
subst 4961 4574 4492 4903 4976
refl 96
law 4978
subst 4960 95 4492 4977 4979
subst 4882 4940 4883 4959 4980
subst 4882 4883 4884 4939 4981
subst 4875 25 5 4881 4982
mp 97 4873 4983
intro 4984
mp 4872 176 4985
intro 4986
gen 4987
mp 93 176 4988
intro 4989
dne 4990
intro 4991
gen 4992
gen 4993
mp 103 4868 4994
intro 4995
spec 87 1 176
spec 3 1 176
mp 3 4997 4998
intro 4999
gen 5000
mp 90 4996 5001
intro 5002
* 66 106
* 17 132
= 5004 5005
imp 81 5006
all 5007
* 56 0
* 5 1611
= 5009 5010
ind 81
* 66 0
= 5013 1
= 0 1
* 5 0
* 17 0
= 5017 67
= 1 5016
mul0 1
law 5020
refl 1611
law 5022
subst 5019 1611 0 5021 5023
refl 5016
law 5025
subst 5018 0 1611 5024 5026
= 1 5017
mul0 5
law 5029
subst 5028 5016 0 5030 5026
subst 5015 5016 5010 5027 5031
mul0 56
law 5033
subst 5014 0 5010 5032 5034
mp 5011 5012 5035
* 125 17
* 5037 6
= 5038 1
+ 79 66
* 5037 5
+ 5041 5037
= 5042 1
+ 80 66
* 125 66
+ 5045 5037
= 5046 1
+ 56 5
* 17 5048
+ 66 17
* 125 5050
= 5051 1285
= 1 4466
mulS 5 1
law 5054
refl 132
law 5056
subst 5053 132 5048 5055 5057
refl 5049
law 5059
subst 5052 5048 132 5058 5060
= 1 5051
+ 66 1
* 125 5063
+ 5045 1285
= 5064 5065
spec 3617 56 3618
spec 5066 5 5067
subst 5062 5049 5044 5068 5060
subst 5047 5049 5005 5061 5069
+ 1 5037
= 5042 5071
refl 5040
law 5073
subst 5072 79 80 176 5074
subst 5043 5044 5005 5070 5075
mulS 66 1
law 5077
subst 5039 5040 5005 5076 5078
intro 5079
gen 5080
mp 5008 5036 5081
gen 5082
gen 5083
mp 84 5003 5084
intro 5085
+ 125 17
* 5087 5
= 5088 1
* 1 18
* 5 5087
= 5091 1
+ 145 61
+ 144 148
= 5094 1
+ 67 61
+ 1272 148
+ 1272 1
= 5097 5098
spec 63 1 176
spec 62 5 5100
refl 5096
law 5102
subst 5099 61 56 5101 5103
= 5094 4542
spec 62 17 5100
refl 5093
law 5107
subst 5105 145 67 5106 5108
subst 5095 5096 74 5104 5109
* 5 126
+ 144 56
= 5111 5112
spec 70 17 4551
spec 5113 5 5114
subst 5092 5093 74 5110 5115
* 5087 1
* 1 5087
= 5117 5118
spec 63 18 176
spec 5119 1 5120
subst 5089 5090 74 5116 5121
gen 5122
gen 5123
gen 5124
mp 78 5086 5125
intro 5126
* 17 4704
+ 66 131
= 5128 5129
imp 69 5130
all 5131
* 5 3631
+ 56 5016
= 5133 5134
ind 69
* 17 3633
= 5137 1
= 66 1
+ 56 0
+ 66 0
= 5141 5063
refl 5140
law 5143
subst 5142 0 5016 5031 5144
= 1 5141
add0 56
law 5147
subst 5146 5140 56 5148 5144
subst 5139 5140 5134 5145 5149
= 5137 67
refl 5133
law 5152
subst 5151 3631 1 3637 5153
subst 5138 56 5134 5150 5154
mp 5135 5136 5155
* 125 4723
= 5157 1
* 17 9
* 125 4721
= 5160 1
+ 65 17
* 125 18
+ 5163 125
= 5164 1
+ 68 17
+ 5037 1272
+ 5167 125
= 5168 1
+ 67 17
+ 66 5170
+ 1272 125
+ 5037 5172
+ 5037 1
= 5173 5174
mulS 17 1
law 5176
subst 4389 131 5170 5177 3649
refl 5171
law 5179
subst 5175 5170 131 5178 5180
+ 5167 1
+ 5037 5098
= 5182 5183
+ 258 5
+ 5185 1
+ 258 8
= 5186 5187
all 5188
spec 23 66 176
spec 5189 67 5190
spec 5184 17 5191
subst 5169 5171 5129 5181 5192
= 5164 1354
refl 5162
law 5195
subst 5194 65 68 176 5196
subst 5165 5166 5129 5193 5197
mulS 17 8
law 5199
subst 5161 5162 5129 5198 5200
= 5157 1285
refl 5128
law 5203
subst 5202 4704 9 4726 5204
subst 5158 5159 5129 5201 5205
intro 5206
gen 5207
mp 5132 5156 5208
gen 5209
gen 5210
mp 72 5127 5211
intro 5212
* 106 5
= 132 5214
imp 62 5215
all 5216
= 1611 48
ind 62
= 5016 1
* 0 5
= 1 5221
spec 49 1 176
refl 48
law 5224
subst 5222 48 0 5223 5225
subst 5220 0 48 5226 5021
mp 5218 5219 5227
= 4466 1
= 5050 1
+ 61 5
* 6 17
= 1 5232
spec 59 1 176
spec 58 5 5234
refl 5214
law 5236
subst 5233 5214 5231 5235 5237
= 5050 42
refl 5048
law 5240
subst 5239 56 61 176 5241
subst 5230 5231 5214 5238 5242
subst 5229 5048 5214 5243 5055
intro 5244
gen 5245
mp 5217 5228 5246
gen 5247
mp 64 5213 5248
intro 5249
* 6 106
+ 132 106
= 5251 5252
imp 58 5253
all 5254
* 106 0
+ 1611 0
= 5256 5257
ind 58
* 6 0
= 5260 1
+ 5016 0
= 1 5262
add0 1611
law 5264
refl 5257
law 5266
subst 5263 5257 1611 5265 5267
subst 5015 1611 5257 5268 5024
mul0 106
law 5270
subst 5261 0 5257 5269 5271
mp 5258 5259 5272
* 95 6
= 5274 1
+ 55 6
* 95 5
+ 5277 95
= 5278 1
+ 57 6
+ 66 5
+ 5281 95
= 5282 1
+ 57 5
s 5284
+ 5281 17
s 5286
= 5287 1
+ 5048 1
s 5289
+ 5050 5
s 5291
= 5292 1
+ 5048 106
+ 5050 6
+ 1 6
= 5295 5296
refl 5294
law 5298
subst 5297 5048 132 5058 5299
= 1 5295
addS 5048 1
law 5302
subst 5301 5294 5290 5303 5299
subst 5293 5294 5252 5300 5304
= 5287 106
+ 5281 1
+ 5063 5
= 5307 5308
+ 5037 5
+ 5310 1
+ 5174 5
= 5311 5312
all 5313
spec 29 56 176
spec 5314 1 5315
spec 5309 5 5316
refl 5285
law 5318
subst 5306 5284 5289 5317 5319
subst 5288 5290 5252 5305 5320
addS 57 5
law 5322
subst 5283 5285 5252 5321 5323
+ 1 95
= 5278 5325
refl 5276
law 5327
subst 5326 55 57 176 5328
subst 5279 5280 5252 5324 5329
mulS 6 1
law 5331
subst 5275 5276 5252 5330 5332
intro 5333
gen 5334
mp 5255 5273 5335
gen 5336
mp 60 5250 5337
intro 5338
= 4540 1
+ 1611 1
+ 5016 5
= 5342 1
= 5342 13
refl 5341
law 5345
subst 5344 1611 0 5021 5346
subst 5343 2 1 4998 5347
mulS 1 0
law 5349
subst 5340 5341 1 5348 5350
gen 5351
mp 54 5339 5352
intro 5353
* 0 106
= 5355 0
imp 49 5356
all 5357
* 0 0
= 5359 0
ind 49
mul0 0
law 5362
mp 5360 5361 5363
* 0 6
= 5365 1
+ 48 0
+ 5221 0
= 5368 1
add0 48
law 5370
subst 5369 48 0 176 5371
mulS 0 1
law 5373
subst 5366 5367 0 5372 5374
intro 5375
gen 5376
mp 5358 5364 5377
mp 50 5354 5378
intro 5379
= 126 25
imp 5381 142
= 1365 8
imp 5383 4041
all 5384
spec 40 17 176
spec 5385 5 5386
spec 5382 1 5387
= 4876 1
= 4889 1
spec 14 5 3626
subst 5390 13 8 5391 176
subst 5389 42 8 5392 4933
mp 36 5388 5393
intro 5394
gen 5395
gen 5396
gen 5397
mp 47 5380 5398
intro 5399
+ 17 106
= 5401 4704
imp 5402 37
imp 38 5403
all 5404
= 3633 3631
imp 5406 151
ind 38
= 17 1
= 4577 1
subst 5410 3631 1 3637 176
= 1 4577
refl 3633
law 5413
subst 5412 3633 5 4581 5414
subst 5409 3633 1 5411 5415
intro 5416
mp 5407 5408 5417
= 4884 9
inj 25 8
law 5420
+ 125 6
= 5422 1
subst 5423 4704 9 4726 176
= 1 5422
addS 17 1
law 5426
refl 5401
law 5428
subst 5425 5401 4884 5427 5429
subst 4887 5401 9 5424 5430
mp 5419 5421 5431
mp 36 176 5432
intro 5433
intro 5434
gen 5435
mp 5405 5418 5436
gen 5437
gen 5438
mp 41 5400 5439
intro 5440
+ 125 18
= 5442 1
+ 5087 5
= 5444 1
+ 5 17
+ 5446 1
+ 17 125
+ 5448 1
+ 17 126
= 5449 5450
+ 4876 1
+ 125 8
= 5452 5453
all 5454
spec 23 5 176
spec 5455 17 5456
spec 5451 1 5457
= 5444 13
spec 1355 5 1356
refl 19
law 5461
subst 5459 18 5446 5460 5462
subst 5445 5447 31 5458 5463
= 1 5444
+ 5087 1
+ 125 25
= 5466 5467
+ 4463 1
= 5469 1364
all 5470
spec 23 17 176
spec 5471 5 5472
spec 5468 1 5473
subst 5465 19 20 5474 5462
subst 5443 19 31 5464 5475
gen 5476
gen 5477
gen 5478
mp 35 5441 5479
intro 5480
+ 17 13
+ 4876 17
= 1 5483
spec 5471 1 5472
spec 5454 5 5485
refl 26
law 5487
subst 5484 26 5482 5486 5488
= 5442 126
spec 4571 1 4572
refl 20
law 5492
subst 5490 8 13 5491 5493
subst 5443 5482 26 5489 5494
subst 5445 20 26 5495 5474
gen 5496
gen 5497
gen 5498
mp 30 5481 5499
intro 5500
+ 18 106
+ 17 4704
= 5502 5503
imp 21 5504
all 5505
+ 8 0
+ 5 3631
= 5507 5508
ind 21
+ 18 0
= 5511 1
= 18 25
= 1 3633
refl 3631
law 5515
subst 5514 3631 1 3637 5516
refl 8
law 5518
subst 5513 1 3631 5517 5519
add0 8
law 5521
subst 5512 8 5508 5520 5522
mp 5509 5510 5523
+ 5087 6
= 5525 1
s 19
s 5444
= 5528 1
s 20
s 5442
= 5531 1
+ 17 9
+ 125 4721
= 5534 126
refl 5533
law 5536
subst 5535 9 4704 4729 5537
= 1 5534
addS 17 8
law 5540
subst 5539 5533 5530 5541 5537
subst 5532 5533 5503 5538 5542
= 5528 106
refl 5527
law 5545
subst 5544 19 20 176 5546
subst 5529 5530 5503 5543 5547
addS 18 1
law 5549
subst 5526 5527 5503 5548 5550
intro 5551
gen 5552
mp 5506 5524 5553
gen 5554
gen 5555
mp 24 5501 5556
intro 5557
+ 106 5
= 4704 5559
imp 14 5560
all 5561
= 3631 2
ind 14
= 3633 1
+ 0 5
= 1 5566
refl 2
law 5568
subst 5567 2 1 4998 5569
subst 5565 1 2 5570 3637
mp 5563 5564 5571
= 4723 1
s 13
+ 6 17
= 1 5575
spec 11 1 176
spec 10 5 5577
refl 5559
law 5579
subst 5576 5559 5574 5578 5580
= 4721 106
refl 9
law 5583
subst 5582 8 13 176 5584
subst 4722 5574 5559 5581 5585
subst 5573 9 5559 5586 4726
intro 5587
gen 5588
mp 5562 5572 5589
gen 5590
mp 16 5558 5591
intro 5592
+ 6 106
s 4704
= 5594 5595
imp 10 5596
all 5597
+ 106 0
= 5599 3632
ind 10
+ 6 0
= 5602 1
subst 4840 1 3631 5517 3941
add0 106
law 5605
subst 5603 106 3632 5604 5606
mp 5600 5601 5607
+ 95 6
= 5609 1
s 7
+ 95 5
s 5612
= 5613 1
s 9
s 4721
= 5616 106
refl 5615
law 5618
subst 5617 9 4704 4729 5619
= 5613 106
refl 5611
law 5622
subst 5621 7 9 176 5623
subst 5614 5615 5595 5620 5624
addS 6 1
law 5626
subst 5610 5611 5595 5625 5627
intro 5628
gen 5629
mp 5598 5608 5630
gen 5631
mp 12 5593 5632
intro 5633
+ 0 106
= 5635 106
imp 3 5636
all 5637
+ 0 0
= 5639 0
ind 3
add0 0
law 5642
mp 5640 5641 5643
+ 0 6
= 5645 1
s 2
s 5566
= 5648 106
refl 5647
law 5650
subst 5649 2 1 176 5651
addS 0 1
law 5653
subst 5646 5647 106 5652 5654
intro 5655
gen 5656
mp 5638 5644 5657
mp 4 5634 5658"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n2 + ((n5 * n6) + (n4 * n7))) = (n3 + ((n4 * n6) + (n5 * n7)))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n6 + (0 + ((n1 * n8) + (n0 * n9)))) = (n7 + (0 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (0 + ((((n5 * n0) + (n4 * n1)) * n8) + (((n4 * n0) + (n5 * n1)) * n9)))) = (n3 + (0 + ((((n4 * n0) + (n5 * n1)) * n8) + (((n5 * n0) + (n4 * n1)) * n9))))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n2 + ((n5 * n6) + (n4 * n7))) = (n3 + ((n4 * n6) + (n5 * n7)))) → ((∃ n8 : Nat, (∃ n9 : Nat, ((n6 + (0 + ((n1 * n8) + (n0 * n9)))) = (n7 + (0 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (0 + ((((n5 * n0) + (n4 * n1)) * n8) + (((n4 * n0) + (n5 * n1)) * n9)))) = (n3 + (0 + ((((n4 * n0) + (n5 * n1)) * n8) + (((n5 * n0) + (n4 * n1)) * n9))))))))))))))))) :=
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
