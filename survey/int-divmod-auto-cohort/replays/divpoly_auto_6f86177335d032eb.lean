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
  peanis_table% "v n9
v n0
v n6
v n5
* 2 3
v n7
v n4
* 5 6
+ 4 7
v n3
* 8 9
* 5 3
* 2 6
+ 11 12
v n2
* 13 14
+ 10 15
+ 1 16
+ 0 17
v n8
v n1
* 13 9
* 8 14
+ 21 22
+ 20 23
+ 19 24
= 18 25
v n10
* 2 20
* 5 1
+ 28 29
+ 27 30
+ 9 31
v n11
* 5 20
* 2 1
+ 34 35
+ 33 36
+ 14 37
= 32 38
bot
imp 39 40
all 41
imp 42 40
imp 43 40
all 44
imp 45 40
imp 26 46
all 47
all 48
all 49
all 50
all 51
all 52
all 53
all 54
all 55
all 56"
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
v n9
v n5
v n7
v n4
* 160 161
v n8
* 125 163
+ 162 164
* 159 165
v n6
* 167 1
+ 166 168
+ 158 169
+ 17 170
v n10
* 167 165
* 159 1
+ 173 174
+ 172 175
+ 5 176
= 171 177
imp 178 86
all 179
imp 180 86
* 167 5
* 160 1
+ 182 183
+ 172 184
+ 125 185
v n11
* 160 5
+ 188 168
+ 187 189
+ 17 190
= 186 191
imp 192 86
all 193
imp 194 86
imp 195 86
* 167 125
* 17 160
+ 197 198
hyp
spec 196 199 200
* 161 199
* 167 17
* 160 125
+ 203 204
* 159 205
+ 202 206
+ 163 207
+ 5 208
* 159 199
* 161 205
+ 210 211
+ 158 212
+ 1 213
= 209 214
spec 179 205 200
* 167 159
+ 217 162
* 218 125
* 160 159
* 167 161
+ 220 221
* 222 17
+ 219 223
+ 1 224
+ 158 225
* 226 0
* 222 125
* 218 17
+ 228 229
+ 5 230
+ 163 231
* 232 51
+ 227 233
* 232 0
* 226 51
+ 235 236
= 234 237
+ 209 237
+ 214 237
= 239 240
* 163 161
+ 204 242
* 167 243
+ 166 244
+ 158 245
+ 17 246
+ 247 1
* 159 243
+ 173 249
+ 172 250
+ 5 251
+ 252 1
= 248 253
= 247 252
imp 254 255
* 163 159
* 161 158
+ 257 258
* 167 259
* 158 159
+ 242 261
* 160 262
+ 260 263
+ 172 264
+ 125 265
+ 266 1
= 267 8
= 266 5
imp 268 269
all 270
spec 40 209 200
spec 271 214 272
spec 256 237 273
mp 241 274 200
intro 275
* 163 167
+ 277 220
* 278 161
* 160 167
+ 280 257
* 281 125
+ 279 282
+ 17 283
+ 158 284
* 285 0
* 281 161
* 278 125
+ 287 288
+ 5 289
+ 172 290
* 291 51
+ 286 292
+ 247 293
= 294 1
+ 214 234
+ 252 293
= 253 297
* 291 0
* 285 51
+ 299 300
= 1 301
refl 234
law 303
subst 302 234 237 200 304
refl 240
law 306
subst 298 237 234 305 307
* 161 167
* 17 309
* 161 160
* 17 311
* 159 167
* 17 313
* 159 160
* 17 315
* 125 309
* 125 311
* 125 313
* 125 315
+ 163 158
+ 320 321
+ 319 322
+ 318 323
+ 317 324
+ 316 325
+ 314 326
+ 312 327
+ 310 328
+ 5 329
+ 1 330
+ 252 301
= 1 332
= 332 1
+ 319 158
+ 318 335
+ 316 336
+ 310 337
+ 1 338
+ 320 163
+ 317 340
+ 314 341
+ 312 342
+ 5 343
+ 339 344
* 167 163
* 125 346
* 159 163
* 161 348
* 167 160
* 161 350
+ 351 172
+ 349 352
+ 347 353
+ 320 354
+ 5 355
* 125 348
* 125 350
* 161 315
* 161 346
+ 360 158
+ 359 361
+ 358 362
+ 357 363
+ 17 364
+ 356 365
= 366 1
+ 338 344
+ 1 368
+ 355 365
+ 5 370
= 371 8
= 370 1
+ 5 328
+ 310 374
+ 320 25
+ 320 1
+ 17 377
= 376 378
+ 360 8
+ 360 1
+ 5 381
= 380 382
all 383
spec 34 310 200
spec 384 5 385
spec 379 328 386
+ 337 344
+ 310 388
+ 354 365
+ 320 390
= 391 377
= 390 1
+ 314 325
+ 312 394
+ 5 395
+ 316 396
+ 158 172
+ 360 398
+ 351 399
+ 349 400
+ 359 401
+ 358 402
+ 357 403
+ 17 404
+ 347 405
= 406 1
+ 316 395
+ 5 408
+ 347 404
+ 17 410
= 411 25
= 410 1
+ 316 394
+ 312 414
+ 347 403
+ 357 416
+ 357 1
= 417 418
+ 358 1
+ 347 420
+ 347 1
+ 358 422
= 421 423
* 160 158
* 161 425
+ 426 8
+ 426 1
+ 5 428
= 427 429
all 430
spec 34 316 200
spec 431 314 432
spec 424 325 433
refl 415
law 435
subst 419 414 327 434 436
+ 347 418
+ 357 422
= 438 439
spec 431 312 432
spec 440 394 441
subst 413 415 328 437 442
refl 409
law 444
subst 412 408 328 443 445
+ 347 25
+ 17 422
= 447 448
spec 431 5 432
spec 449 395 450
subst 407 409 374 446 451
+ 336 344
+ 316 453
+ 353 365
+ 347 455
= 456 422
= 455 1
+ 317 323
+ 314 459
+ 312 460
+ 5 461
+ 318 462
+ 359 400
+ 358 464
+ 357 465
+ 17 466
+ 349 467
= 468 1
+ 318 461
+ 5 470
+ 349 466
+ 17 472
= 473 25
= 472 1
+ 318 460
+ 312 476
+ 349 465
+ 357 478
= 479 418
= 478 1
+ 318 459
+ 314 482
+ 349 464
+ 358 484
= 485 420
+ 359 1
+ 349 487
+ 349 1
+ 359 489
= 488 490
* 167 158
* 159 492
+ 493 8
+ 493 1
+ 5 495
= 494 496
all 497
spec 34 318 200
spec 498 317 499
spec 491 323 500
refl 483
law 502
subst 486 482 325 501 503
+ 349 420
+ 358 489
= 505 506
spec 498 314 499
spec 507 459 508
subst 481 483 394 504 509
refl 477
law 511
subst 480 476 394 510 512
+ 349 418
+ 357 489
= 514 515
spec 498 312 499
spec 516 460 517
subst 475 477 395 513 518
refl 471
law 520
subst 474 470 395 519 521
+ 349 25
+ 17 489
= 523 524
spec 498 5 499
spec 525 461 526
subst 469 471 396 522 527
+ 335 344
+ 318 529
+ 352 365
+ 349 531
= 532 489
= 531 1
+ 317 322
+ 314 535
+ 312 536
+ 5 537
+ 319 538
+ 359 399
+ 358 540
+ 357 541
+ 17 542
+ 351 543
= 544 1
+ 319 537
+ 5 546
+ 351 542
+ 17 548
= 549 25
= 548 1
+ 319 536
+ 312 552
+ 351 541
+ 357 554
= 555 418
= 554 1
+ 319 535
+ 314 558
+ 351 540
+ 358 560
= 561 420
+ 351 487
+ 351 1
+ 359 564
= 563 565
* 160 163
* 159 567
+ 568 8
+ 568 1
+ 5 570
= 569 571
all 572
spec 34 319 200
spec 573 317 574
spec 566 322 575
refl 559
law 577
subst 562 558 459 576 578
+ 351 420
+ 358 564
= 580 581
spec 573 314 574
spec 582 535 583
subst 557 559 460 579 584
refl 553
law 586
subst 556 552 460 585 587
+ 351 418
+ 357 564
= 589 590
spec 573 312 574
spec 591 536 592
subst 551 553 461 588 593
refl 547
law 595
subst 550 546 461 594 596
+ 351 25
+ 17 564
= 598 599
spec 573 5 574
spec 600 537 601
subst 545 547 462 597 602
+ 158 344
+ 319 604
+ 172 365
+ 351 606
= 607 564
= 606 1
+ 158 343
+ 5 610
+ 172 364
+ 17 612
= 613 25
= 612 1
+ 158 342
+ 312 616
+ 172 363
+ 357 618
= 619 418
= 618 1
+ 158 341
+ 314 622
+ 172 362
+ 358 624
= 625 420
= 624 1
+ 158 340
+ 317 628
+ 172 361
+ 359 630
= 631 487
= 630 1
+ 158 163
+ 320 634
+ 172 158
+ 360 636
= 637 381
+ 172 1
+ 1 172
= 639 640
spec 15 158 200
spec 641 163 642
refl 635
law 644
subst 638 634 321 643 645
+ 172 381
+ 360 639
= 647 648
+ 187 8
+ 187 1
+ 5 651
= 650 652
all 653
spec 34 158 200
spec 654 320 655
spec 649 163 656
subst 633 635 322 646 657
refl 629
law 659
subst 632 628 322 658 660
+ 172 487
+ 359 639
= 662 663
spec 654 317 655
spec 664 340 665
subst 627 629 535 661 666
refl 623
law 668
subst 626 622 535 667 669
+ 172 420
+ 358 639
= 671 672
spec 654 314 655
spec 673 341 674
subst 621 623 536 670 675
refl 617
law 677
subst 620 616 536 676 678
+ 172 418
+ 357 639
= 680 681
spec 654 312 655
spec 682 342 683
subst 615 617 537 679 684
refl 611
law 686
subst 614 610 537 685 687
+ 172 25
+ 17 639
= 689 690
spec 654 5 655
spec 691 343 692
subst 609 611 538 688 693
refl 605
law 695
subst 608 604 538 694 696
+ 352 1
+ 351 639
= 698 699
+ 568 5
+ 701 1
= 702 569
all 703
spec 23 319 200
spec 704 158 705
spec 700 344 706
subst 534 605 539 697 707
subst 534 539 462 603 708
refl 530
law 710
subst 533 529 462 709 711
+ 353 1
+ 349 698
= 713 714
+ 493 5
+ 716 1
= 717 494
all 718
spec 23 318 200
spec 719 335 720
spec 715 344 721
subst 458 530 463 712 722
subst 458 463 396 528 723
refl 454
law 725
subst 457 453 396 724 726
+ 354 1
+ 347 713
= 728 729
+ 426 5
+ 731 1
= 732 427
all 733
spec 23 316 200
spec 734 336 735
spec 730 344 736
subst 393 454 397 727 737
subst 393 397 374 452 738
refl 389
law 740
subst 392 388 374 739 741
+ 355 1
+ 320 728
= 743 744
+ 360 5
+ 746 1
= 747 380
all 748
spec 23 310 200
spec 749 337 750
spec 745 344 751
subst 373 389 375 742 752
subst 373 375 330 387 753
refl 369
law 755
subst 372 368 330 754 756
+ 356 1
+ 5 743
= 758 759
spec 23 1 200
spec 22 338 761
spec 760 344 762
subst 367 369 331 757 763
+ 339 234
+ 356 301
= 766 758
= 301 1
+ 0 344
spec 3 344 200
+ 0 233
+ 0 300
= 772 2
= 300 1
* 344 51
* 365 51
= 776 1
* 5 51
* 343 51
+ 778 779
* 17 51
* 364 51
+ 781 782
= 783 1
+ 5 779
+ 17 782
= 786 25
= 782 1
* 312 51
* 342 51
+ 789 790
* 357 51
* 363 51
+ 792 793
= 794 1
+ 312 790
+ 357 793
= 797 418
= 793 1
* 314 51
* 341 51
+ 800 801
* 358 51
* 362 51
+ 803 804
= 805 1
+ 314 801
+ 358 804
= 808 420
= 804 1
* 317 51
* 340 51
+ 811 812
* 359 51
* 361 51
+ 814 815
= 816 1
+ 317 812
+ 359 815
= 819 487
= 815 1
* 320 51
* 163 51
+ 822 823
* 360 51
* 158 51
+ 825 826
= 827 1
+ 320 823
+ 360 826
= 830 381
spec 53 163 200
refl 829
law 833
subst 831 823 163 832 834
+ 1 826
= 827 836
spec 53 320 200
refl 824
law 839
subst 837 822 320 838 840
subst 828 829 340 835 841
* 361 1
* 360 1
* 158 1
+ 844 845
= 843 846
* 159 425
+ 848 5
* 849 1
* 848 1
+ 851 56
= 850 852
all 853
spec 77 320 200
spec 854 163 855
spec 847 51 856
subst 821 824 340 842 857
refl 818
law 859
subst 820 812 340 858 860
+ 1 815
= 816 862
spec 53 317 200
refl 813
law 865
subst 863 811 317 864 866
subst 817 818 341 861 867
* 362 1
* 359 1
+ 870 843
= 869 871
* 159 346
+ 873 5
* 874 1
* 873 1
+ 876 56
= 875 877
all 878
spec 77 317 200
spec 879 340 880
spec 872 51 881
subst 810 813 341 868 882
refl 807
law 884
subst 809 801 341 883 885
+ 1 804
= 805 887
spec 53 314 200
refl 802
law 890
subst 888 800 314 889 891
subst 806 807 342 886 892
* 363 1
* 358 1
+ 895 869
= 894 896
* 161 567
+ 898 5
* 899 1
* 898 1
+ 901 56
= 900 902
all 903
spec 77 314 200
spec 904 341 905
spec 897 51 906
subst 799 802 342 893 907
refl 796
law 909
subst 798 790 342 908 910
+ 1 793
= 794 912
spec 53 312 200
refl 791
law 915
subst 913 789 312 914 916
subst 795 796 343 911 917
* 364 1
* 357 1
+ 920 894
= 919 921
* 161 492
+ 923 5
* 924 1
* 923 1
+ 926 56
= 925 927
all 928
spec 77 312 200
spec 929 342 930
spec 922 51 931
subst 788 791 343 918 932
refl 785
law 934
subst 787 779 343 933 935
+ 1 782
= 783 937
spec 53 5 200
refl 780
law 940
subst 938 778 5 939 941
subst 784 785 344 936 942
* 365 1
+ 67 919
= 944 945
+ 125 5
* 947 1
* 125 1
+ 949 56
= 948 950
all 951
spec 77 5 200
spec 952 343 953
spec 946 51 954
subst 777 780 344 943 955
= 300 52
= 285 1
+ 317 320
+ 314 959
+ 312 960
+ 5 961
+ 163 962
+ 359 360
+ 358 964
+ 357 965
+ 17 966
+ 158 967
= 968 1
+ 163 961
+ 5 970
+ 158 966
+ 17 972
= 973 25
= 972 1
+ 163 960
+ 312 976
+ 158 965
+ 357 978
= 979 418
= 978 1
+ 163 959
+ 314 982
+ 158 964
+ 358 984
= 985 420
= 984 1
+ 163 320
+ 317 988
+ 158 360
+ 359 990
= 991 487
+ 158 1
+ 1 158
= 993 994
spec 15 163 200
spec 995 320 996
refl 989
law 998
subst 992 988 340 997 999
+ 158 487
+ 359 993
= 1001 1002
+ 172 8
+ 5 639
= 1004 1005
all 1006
spec 34 163 200
spec 1007 317 1008
spec 1003 320 1009
subst 987 989 341 1000 1010
refl 983
law 1012
subst 986 982 341 1011 1013
+ 158 420
+ 358 993
= 1015 1016
spec 1007 314 1008
spec 1017 959 1018
subst 981 983 342 1014 1019
refl 977
law 1021
subst 980 976 342 1020 1022
+ 158 418
+ 357 993
= 1024 1025
spec 1007 312 1008
spec 1026 960 1027
subst 975 977 343 1023 1028
refl 971
law 1030
subst 974 970 343 1029 1031
+ 158 25
+ 17 993
= 1033 1034
spec 1007 5 1008
spec 1035 961 1036
subst 969 971 344 1032 1037
= 285 993
= 284 25
= 283 1
+ 312 314
+ 959 1042
+ 357 358
+ 964 1044
= 1045 1
+ 314 320
+ 312 1047
+ 317 1048
+ 358 360
+ 357 1050
+ 359 1051
= 1052 1
+ 317 1047
+ 312 1054
+ 359 1050
+ 357 1056
= 1057 418
+ 359 420
+ 358 487
= 1059 1060
+ 873 8
+ 873 1
+ 5 1063
= 1062 1064
all 1065
spec 34 317 200
spec 1066 314 1067
spec 1061 320 1068
refl 1055
law 1070
subst 1058 1054 960 1069 1071
+ 359 418
+ 357 487
= 1073 1074
spec 1066 312 1067
spec 1075 1047 1076
subst 1053 1055 961 1072 1077
+ 320 1042
+ 317 1079
+ 360 1044
+ 359 1081
= 1082 487
= 1081 1
+ 320 314
+ 312 1085
+ 360 358
+ 357 1087
= 1088 418
+ 1 360
= 381 1090
spec 15 320 200
spec 1091 314 1092
refl 1086
law 1094
subst 1089 1085 1047 1093 1095
+ 360 418
+ 357 381
= 1097 1098
+ 848 8
+ 848 1
+ 5 1101
= 1100 1102
all 1103
spec 34 320 200
spec 1104 312 1105
spec 1099 314 1106
subst 1084 1086 1048 1096 1107
refl 1080
law 1109
subst 1083 1079 1048 1108 1110
+ 964 1
+ 359 381
= 1112 1113
+ 874 1
= 1115 1062
all 1116
spec 23 317 200
spec 1117 320 1118
spec 1114 1042 1119
subst 1046 1080 1049 1111 1120
subst 1046 1049 961 1078 1121
+ 959 229
+ 964 282
= 1124 1112
= 282 1
+ 311 313
* 1127 17
+ 348 350
* 1129 125
= 1130 1
* 311 17
* 313 17
+ 1132 1133
* 348 125
* 350 125
+ 1135 1136
= 1137 1
+ 312 1133
+ 357 1136
= 1140 418
= 1136 1
* 17 167
* 159 1143
* 125 160
* 167 1145
= 1146 1
* 17 159
* 1148 167
* 125 167
* 1150 1
* 125 168
= 1151 1152
* 161 5
* 1154 1
* 161 56
= 1155 1156
all 1157
spec 83 17 200
spec 1158 159 1159
spec 1153 167 1160
* 159 17
* 1162 167
* 197 160
* 1 160
= 1164 1165
* 1 167
= 168 1167
spec 63 159 200
spec 1168 17 1169
refl 1163
law 1171
subst 1166 1162 1148 1170 1172
= 1 1164
* 197 1
* 167 949
= 1175 1176
* 188 1
* 160 56
= 1178 1179
all 1180
spec 83 159 200
spec 1181 17 1182
spec 1177 167 1183
subst 1174 1163 1144 1184 1172
subst 1147 1163 1149 1173 1185
subst 1147 1149 314 1161 1186
* 159 203
* 167 204
= 1189 168
= 183 1165
spec 63 167 200
spec 1191 17 1192
refl 1188
law 1194
subst 1190 203 1143 1193 1195
* 350 1
* 167 183
= 1197 1198
spec 1181 167 1182
spec 1199 17 1200
subst 1142 1188 1144 1196 1201
subst 1142 1144 314 1187 1202
refl 1139
law 1204
subst 1141 1133 314 1203 1205
+ 1 1136
= 1137 1207
= 1135 1
* 161 198
* 159 164
= 1211 1
* 17 161
* 1213 160
* 125 159
* 1215 1
* 125 174
= 1216 1217
spec 1158 161 1159
spec 1218 160 1219
* 161 17
* 1221 160
* 159 125
* 1223 163
* 1 163
= 1224 1225
* 1 159
= 174 1227
spec 63 161 200
spec 1228 17 1229
refl 1222
law 1231
subst 1226 1221 1213 1230 1232
= 1 1224
* 1223 1
* 159 949
= 1235 1236
* 182 1
* 167 56
= 1238 1239
all 1240
spec 83 161 200
spec 1241 17 1242
spec 1237 160 1243
subst 1234 1222 1210 1244 1232
subst 1212 1222 1214 1233 1245
subst 1212 1214 312 1220 1246
* 160 17
* 161 1248
* 163 125
* 159 1250
= 1251 174
* 163 1
= 1253 1225
spec 63 160 200
spec 1254 17 1255
refl 1249
law 1257
subst 1252 1248 198 1256 1258
* 348 1
* 159 1253
= 1260 1261
spec 1241 160 1242
spec 1262 17 1263
subst 1209 1249 1210 1259 1264
subst 1209 1210 312 1247 1265
refl 1134
law 1267
subst 1208 1132 312 1266 1268
subst 1138 1139 1042 1206 1269
* 1129 1
+ 1260 1197
= 1271 1272
+ 492 5
* 1274 1
* 492 1
+ 1276 56
= 1275 1277
all 1278
spec 77 311 200
spec 1279 313 1280
spec 1273 17 1281
subst 1131 1134 1042 1270 1282
= 282 147
= 281 1
+ 313 311
+ 350 1
+ 1 350
= 1287 1288
spec 15 313 200
spec 1289 311 1290
+ 313 162
+ 350 257
= 1293 1287
spec 1254 161 1255
refl 1292
law 1296
subst 1294 162 311 1295 1297
+ 1 257
= 281 1299
spec 1191 159 1192
refl 218
law 1302
subst 1300 217 313 1301 1303
subst 1285 1292 1286 1298 1304
subst 1285 1286 1127 1291 1305
refl 229
law 1307
subst 1284 218 1127 1306 1308
subst 1126 1128 1042 1283 1309
refl 1123
law 1311
subst 1125 229 1042 1310 1312
+ 1 282
= 283 1314
= 279 1
+ 309 315
* 1317 125
+ 315 346
* 1319 161
= 1320 1
* 309 125
* 315 125
+ 1322 1323
* 315 161
* 346 161
+ 1325 1326
= 1327 1
+ 317 1323
+ 359 1326
= 1330 487
= 1326 1
* 159 1145
* 161 163
* 167 1334
= 1335 1
* 1215 160
* 309 1
* 161 168
= 1338 1339
* 159 5
* 1341 1
* 159 56
= 1342 1343
all 1344
spec 83 125 200
spec 1345 159 1346
spec 1340 160 1347
* 1223 160
* 221 163
= 1350 1225
spec 1168 125 1169
refl 1349
law 1353
subst 1351 1223 1215 1352 1354
= 1 1350
* 221 1
* 161 1
* 167 1358
= 1357 1359
spec 1181 125 1182
spec 1360 160 1361
subst 1356 1349 1333 1362 1354
subst 1336 1349 1337 1355 1363
subst 1336 1337 320 1348 1364
* 159 204
* 167 242
= 1367 168
spec 1254 125 1255
refl 1366
law 1370
subst 1368 204 1145 1369 1371
* 346 1
* 167 1253
= 1373 1374
spec 1181 160 1182
spec 1375 125 1376
subst 1332 1366 1333 1372 1377
subst 1332 1333 320 1365 1378
refl 1329
law 1380
subst 1331 1323 320 1379 1381
+ 1 1326
= 1327 1383
= 1325 1
* 161 1150
* 159 311
= 1387 1
* 125 161
* 1389 167
* 161 159
* 1391 1
* 161 174
= 1392 1393
spec 1345 161 1346
spec 1394 167 1395
* 161 125
* 1397 167
* 159 161
* 1399 160
= 1400 1165
spec 1228 125 1229
refl 1398
law 1403
subst 1401 1397 1389 1402 1404
= 1 1400
* 1399 1
* 159 1358
= 1407 1408
spec 1241 125 1242
spec 1409 167 1410
subst 1406 1398 1386 1411 1404
subst 1388 1398 1390 1405 1412
subst 1388 1390 317 1396 1413
* 161 197
* 159 162
= 1416 174
spec 1191 125 1192
refl 1415
law 1419
subst 1417 197 1150 1418 1420
* 315 1
* 159 183
= 1422 1423
spec 1241 167 1242
spec 1424 125 1425
subst 1385 1415 1386 1421 1426
subst 1385 1386 317 1414 1427
refl 1324
law 1429
subst 1384 1322 317 1428 1430
subst 1328 1329 959 1382 1431
* 1319 1
+ 1422 1373
= 1433 1434
+ 346 5
* 1436 1
+ 1373 56
= 1437 1438
all 1439
spec 77 309 200
spec 1440 315 1441
spec 1435 125 1442
subst 1321 1324 959 1432 1443
* 1 161
= 279 1445
= 278 1
+ 315 309
+ 346 1
+ 1 346
= 1449 1450
spec 15 315 200
spec 1451 309 1452
+ 315 221
+ 346 220
= 1455 1449
spec 1191 161 1192
refl 1454
law 1458
subst 1456 221 309 1457 1459
+ 1 220
= 278 1461
spec 1254 159 1255
refl 222
law 1464
subst 1462 220 315 1463 1465
subst 1447 1454 1448 1460 1466
subst 1447 1448 1317 1453 1467
refl 228
law 1469
subst 1446 222 1317 1468 1470
subst 1316 1318 959 1444 1471
refl 230
law 1473
subst 1315 228 959 1472 1474
subst 1041 1123 1043 1313 1475
subst 1041 1043 961 1122 1476
refl 231
law 1478
subst 1040 230 961 1477 1479
refl 232
law 1481
subst 1039 231 962 1480 1482
subst 958 963 344 1038 1483
refl 233
law 1485
subst 957 232 344 1484 1486
subst 774 775 344 956 1487
refl 771
law 1489
subst 773 233 344 1488 1490
+ 1 300
= 301 1492
= 299 1
* 339 0
mul0 339
law 1496
* 1 0
= 299 1498
= 291 1
+ 318 319
+ 316 1501
+ 310 1502
+ 1 1503
+ 158 1504
+ 349 351
+ 347 1506
+ 320 1507
+ 5 1508
+ 172 1509
= 1510 1
+ 158 1503
+ 1 1512
+ 172 1508
+ 5 1514
= 1515 8
= 1514 1
+ 158 1502
+ 310 1518
+ 172 1507
+ 320 1520
= 1521 377
= 1520 1
+ 158 1501
+ 316 1524
+ 172 1506
+ 347 1526
= 1527 422
= 1526 1
+ 158 319
+ 318 1530
+ 172 351
+ 349 1532
= 1533 489
spec 641 319 642
refl 1531
law 1536
subst 1534 1530 335 1535 1537
+ 172 489
+ 349 639
= 1539 1540
spec 654 318 655
spec 1541 319 1542
subst 1529 1531 336 1538 1543
refl 1525
law 1545
subst 1528 1524 336 1544 1546
+ 172 422
+ 347 639
= 1548 1549
spec 654 316 655
spec 1550 1501 1551
subst 1523 1525 337 1547 1552
refl 1519
law 1554
subst 1522 1518 337 1553 1555
+ 172 377
+ 320 639
= 1557 1558
spec 654 310 655
spec 1559 1502 1560
subst 1517 1519 338 1556 1561
refl 1513
law 1563
subst 1516 1512 338 1562 1564
spec 654 1 655
spec 1006 1503 1566
subst 1511 1513 339 1565 1567
= 291 639
= 290 8
= 289 1
+ 310 316
+ 1501 1572
+ 320 347
+ 1506 1574
= 1575 1
+ 316 319
+ 310 1577
+ 318 1578
+ 347 351
+ 320 1580
+ 349 1581
= 1582 1
+ 318 1577
+ 310 1584
+ 349 1580
+ 320 1586
= 1587 377
+ 349 422
+ 347 489
= 1589 1590
spec 498 316 499
spec 1591 319 1592
refl 1585
law 1594
subst 1588 1584 1502 1593 1595
+ 349 377
+ 320 489
= 1597 1598
spec 498 310 499
spec 1599 1577 1600
subst 1583 1585 1503 1596 1601
+ 319 1572
+ 318 1603
+ 351 1574
+ 349 1605
= 1606 489
= 1605 1
+ 319 316
+ 310 1609
+ 351 347
+ 320 1611
= 1612 377
+ 1 351
= 564 1614
spec 15 319 200
spec 1615 316 1616
refl 1610
law 1618
subst 1613 1609 1577 1617 1619
+ 351 377
+ 320 564
= 1621 1622
spec 573 310 574
spec 1623 316 1624
subst 1608 1610 1578 1620 1625
refl 1604
law 1627
subst 1607 1603 1578 1626 1628
+ 1506 1
+ 349 564
= 1630 1631
spec 719 319 720
spec 1632 1572 1633
subst 1576 1604 1579 1629 1634
subst 1576 1579 1503 1602 1635
+ 1501 223
+ 1506 288
= 1638 1630
= 288 1
* 1317 17
* 1319 125
= 1642 1
* 309 17
* 315 17
+ 1644 1645
* 346 125
+ 1323 1647
= 1648 1
+ 310 1645
+ 320 1647
= 1651 377
= 1647 1
* 159 198
* 167 164
= 1655 1
* 1148 160
spec 1153 160 1160
* 1162 160
* 197 163
= 1660 1225
refl 1659
law 1662
subst 1661 1162 1148 1170 1663
= 1 1660
spec 1177 160 1183
subst 1665 1659 1654 1666 1663
subst 1656 1659 1657 1664 1667
subst 1656 1657 316 1658 1668
* 159 1248
* 167 1250
= 1671 168
refl 1670
law 1673
subst 1672 1248 198 1256 1674
spec 1375 17 1376
subst 1653 1670 1654 1675 1676
subst 1653 1654 316 1669 1677
refl 1650
law 1679
subst 1652 1645 316 1678 1680
+ 1 1647
= 1648 1682
= 1323 1
* 161 1143
= 1333 1
* 1213 167
spec 1218 167 1219
* 1221 167
= 1349 1165
refl 1689
law 1691
subst 1690 1221 1213 1230 1692
= 1 1349
spec 1237 167 1243
subst 1694 1689 1685 1695 1692
subst 1686 1689 1687 1693 1696
subst 1686 1687 310 1688 1697
* 161 203
= 1366 174
refl 1699
law 1701
subst 1700 203 1143 1193 1702
spec 1424 17 1425
subst 1684 1699 1685 1703 1704
subst 1684 1685 310 1698 1705
refl 1646
law 1707
subst 1683 1644 310 1706 1708
subst 1649 1650 1572 1681 1709
spec 1435 17 1442
subst 1643 1646 1572 1710 1711
= 288 147
refl 223
law 1714
subst 1713 222 1317 1468 1715
subst 1640 1641 1572 1712 1716
refl 1637
law 1718
subst 1639 223 1572 1717 1719
+ 1 288
= 289 1721
= 287 1
* 1127 125
* 1129 161
= 1725 1
* 311 125
* 313 125
+ 1727 1728
* 348 161
* 350 161
+ 1730 1731
= 1732 1
+ 318 1728
+ 349 1731
= 1735 489
= 1731 1
* 159 1150
* 167 311
= 1739 1
* 1215 167
spec 1340 167 1347
* 1223 167
* 221 160
= 1744 1165
refl 1743
law 1746
subst 1745 1223 1215 1352 1747
= 1 1744
spec 1360 167 1361
subst 1749 1743 1738 1750 1747
subst 1740 1743 1741 1748 1751
subst 1740 1741 319 1742 1752
* 159 197
* 167 162
= 1755 168
refl 1754
law 1757
subst 1756 197 1150 1418 1758
spec 1199 125 1200
subst 1737 1754 1738 1759 1760
subst 1737 1738 319 1753 1761
refl 1734
law 1763
subst 1736 1728 319 1762 1764
+ 1 1731
= 1732 1766
= 1730 1
* 161 1145
* 159 1334
= 1770 1
* 1389 160
spec 1394 160 1395
* 1397 160
* 1399 163
= 1775 1225
refl 1774
law 1777
subst 1776 1397 1389 1402 1778
= 1 1775
spec 1409 160 1410
subst 1780 1774 1769 1781 1778
subst 1771 1774 1772 1779 1782
subst 1771 1772 318 1773 1783
* 161 204
* 159 242
= 1786 174
refl 1785
law 1788
subst 1787 204 1145 1369 1789
spec 1262 125 1263
subst 1768 1785 1769 1790 1791
subst 1768 1769 318 1784 1792
refl 1729
law 1794
subst 1767 1727 318 1793 1795
subst 1733 1734 1501 1765 1796
spec 1273 125 1281
subst 1726 1729 1501 1797 1798
= 287 1445
refl 219
law 1801
subst 1800 218 1127 1306 1802
subst 1723 1724 1501 1799 1803
refl 224
law 1805
subst 1722 219 1501 1804 1806
subst 1571 1637 1573 1720 1807
subst 1571 1573 1503 1636 1808
refl 225
law 1810
subst 1570 224 1503 1809 1811
refl 226
law 1813
subst 1569 225 1504 1812 1814
subst 1500 1505 339 1568 1815
refl 227
law 1817
subst 1499 226 339 1816 1818
subst 1494 1495 0 1497 1819
subst 1493 227 0 1820 304
subst 768 771 769 1491 1821
subst 768 769 344 770 1822
refl 765
law 1824
subst 767 234 344 1823 1825
+ 1 301
= 332 1827
= 252 8
= 251 1
= 251 639
= 250 1
+ 310 318
+ 1577 1833
+ 320 349
+ 1580 1835
= 1836 1
+ 310 1501
+ 316 1838
+ 347 377
+ 320 422
= 1840 1841
spec 431 310 432
spec 1842 1501 1843
+ 319 1833
+ 316 1845
+ 351 1835
+ 347 1847
= 1848 422
= 1847 1
+ 319 318
+ 310 1851
+ 351 349
+ 320 1853
= 1854 377
spec 1615 318 1616
refl 1852
law 1857
subst 1855 1851 1501 1856 1858
spec 1623 318 1624
subst 1850 1852 1838 1859 1860
refl 1846
law 1862
subst 1849 1845 1838 1861 1863
+ 1580 1
+ 347 564
= 1865 1866
spec 734 319 735
spec 1867 1833 1868
subst 1837 1846 1839 1864 1869
subst 1837 1839 1503 1844 1870
+ 1577 211
+ 1580 249
= 1873 1865
= 249 1
+ 1143 1145
* 161 1876
+ 1145 1334
* 159 1878
= 1879 1
+ 1685 1769
+ 1333 1770
= 1882 1
+ 310 1769
+ 320 1770
= 1885 377
refl 1884
law 1887
subst 1886 1769 318 1784 1888
+ 1 1770
= 1882 1890
refl 1881
law 1892
subst 1891 1685 310 1698 1893
subst 1883 1884 1833 1889 1894
+ 1145 1
* 159 1896
+ 1333 174
= 1897 1898
* 167 8
+ 182 168
= 1900 1901
all 1902
spec 71 161 200
spec 1903 1143 1904
spec 1899 1145 1905
subst 1880 1881 1833 1895 1906
= 249 174
= 243 1
+ 1143 204
+ 1145 242
= 1911 1896
refl 1910
law 1913
subst 1912 204 1145 1369 1914
+ 1 242
= 243 1916
refl 205
law 1918
subst 1917 203 1143 1193 1919
subst 1909 1910 1876 1915 1920
refl 211
law 1922
subst 1908 205 1876 1921 1923
subst 1875 1877 1833 1907 1924
refl 1872
law 1926
subst 1874 211 1833 1925 1927
+ 1 249
= 250 1929
= 173 1
+ 198 1150
* 159 1932
+ 164 311
* 167 1934
= 1935 1
+ 1654 1738
+ 1655 1739
= 1938 1
+ 316 1738
+ 347 1739
= 1941 422
refl 1940
law 1943
subst 1942 1738 319 1753 1944
+ 1 1739
= 1938 1946
refl 1937
law 1948
subst 1947 1654 316 1669 1949
subst 1939 1940 1577 1945 1950
+ 164 1
* 167 1952
+ 1655 168
= 1953 1954
* 160 8
+ 188 183
= 1956 1957
all 1958
spec 71 159 200
spec 1959 198 1960
spec 1955 1150 1961
subst 1936 1937 1577 1951 1962
= 173 168
= 165 1
+ 1150 198
+ 311 1
+ 1 311
= 1967 1968
spec 15 1150 200
spec 1969 198 1970
+ 1 164
= 165 1972
refl 199
law 1974
subst 1973 197 1150 1418 1975
subst 1965 1966 1932 1971 1976
refl 210
law 1978
subst 1964 199 1932 1977 1979
subst 1931 1933 1577 1963 1980
refl 212
law 1982
subst 1930 210 1577 1981 1983
subst 1832 1872 1834 1928 1984
subst 1832 1834 1503 1871 1985
refl 213
law 1987
subst 1831 212 1503 1986 1988
subst 1830 1512 338 1562 1989
refl 214
law 1991
subst 1829 213 338 1990 1992
refl 296
law 1994
subst 1828 214 339 1993 1995
subst 334 765 345 1826 1996
subst 334 345 331 764 1997
subst 333 296 331 1998 1995
+ 344 339
+ 365 356
= 2001 1
+ 1 329
+ 5 2003
+ 125 8
+ 5 126
= 2005 2006
all 2007
spec 34 5 200
spec 2008 1 2009
spec 32 329 2010
+ 343 339
+ 5 2012
+ 364 356
+ 17 2014
= 2015 25
= 2014 1
+ 310 327
+ 1 2018
+ 312 2019
+ 347 402
+ 358 2021
+ 320 2022
+ 5 2023
+ 357 2024
= 2025 1
+ 312 2018
+ 1 2027
+ 357 2023
+ 5 2029
= 2030 8
+ 357 377
+ 320 418
= 2032 2033
+ 923 8
+ 923 1
+ 5 2036
= 2035 2037
all 2038
spec 34 312 200
spec 2039 310 2040
spec 2034 327 2041
refl 2028
law 2043
subst 2031 2027 329 2042 2044
+ 357 8
+ 5 418
= 2046 2047
spec 2039 1 2040
spec 2048 2018 2049
subst 2026 2028 2003 2045 2050
+ 342 339
+ 312 2052
+ 363 356
+ 357 2054
= 2055 418
= 2054 1
+ 310 326
+ 1 2058
+ 314 2059
+ 320 2021
+ 5 2061
+ 358 2062
= 2063 1
+ 314 2058
+ 1 2065
+ 358 2061
+ 5 2067
= 2068 8
+ 358 377
+ 320 420
= 2070 2071
+ 898 8
+ 898 1
+ 5 2074
= 2073 2075
all 2076
spec 34 314 200
spec 2077 310 2078
spec 2072 326 2079
refl 2066
law 2081
subst 2069 2065 2018 2080 2082
+ 358 8
+ 5 420
= 2084 2085
spec 2077 1 2078
spec 2086 2058 2087
subst 2064 2066 2019 2083 2088
+ 341 339
+ 314 2090
+ 362 356
+ 358 2092
= 2093 420
= 2092 1
+ 316 324
+ 310 2096
+ 1 2097
+ 317 2098
+ 347 401
+ 320 2100
+ 5 2101
+ 359 2102
= 2103 1
+ 317 2097
+ 1 2105
+ 359 2101
+ 5 2107
= 2108 8
= 2107 1
+ 317 2096
+ 310 2111
+ 359 2100
+ 320 2113
= 2114 377
+ 359 422
+ 347 487
= 2116 2117
spec 1066 316 1067
spec 2118 324 2119
refl 2112
law 2121
subst 2115 2111 326 2120 2122
+ 359 377
+ 320 487
= 2124 2125
spec 1066 310 1067
spec 2126 2096 2127
subst 2110 2112 2058 2123 2128
refl 2106
law 2130
subst 2109 2105 2058 2129 2131
+ 359 8
+ 5 487
= 2133 2134
spec 1066 1 1067
spec 2135 2097 2136
subst 2104 2106 2059 2132 2137
+ 340 339
+ 317 2139
+ 361 356
+ 359 2141
= 2142 487
= 2141 1
+ 319 321
+ 318 2145
+ 316 2146
+ 310 2147
+ 1 2148
+ 320 2149
+ 351 398
+ 349 2151
+ 347 2152
+ 320 2153
+ 5 2154
+ 360 2155
= 2156 1
+ 320 2148
+ 1 2158
+ 360 2154
+ 5 2160
= 2161 8
= 2160 1
+ 320 2147
+ 310 2164
+ 360 2153
+ 320 2166
= 2167 377
= 2166 1
+ 320 2146
+ 316 2170
+ 360 2152
+ 347 2172
= 2173 422
= 2172 1
+ 320 2145
+ 318 2176
+ 360 2151
+ 349 2178
= 2179 489
+ 360 564
+ 351 381
= 2181 2182
spec 1104 319 1105
spec 2183 321 2184
refl 2177
law 2186
subst 2180 2176 323 2185 2187
+ 360 489
+ 349 381
= 2189 2190
spec 1104 318 1105
spec 2191 2145 2192
subst 2175 2177 324 2188 2193
refl 2171
law 2195
subst 2174 2170 324 2194 2196
+ 360 422
+ 347 381
= 2198 2199
spec 1104 316 1105
spec 2200 2146 2201
subst 2169 2171 2096 2197 2202
refl 2165
law 2204
subst 2168 2164 2096 2203 2205
+ 360 377
+ 320 381
= 2207 2208
spec 1104 310 1105
spec 2209 2147 2210
subst 2163 2165 2097 2206 2211
refl 2159
law 2213
subst 2162 2158 2097 2212 2214
spec 1104 1 1105
spec 383 2148 2216
subst 2157 2159 2098 2215 2217
+ 163 339
+ 320 2219
+ 158 356
+ 360 2221
= 2222 381
= 2221 1
+ 163 338
+ 1 2225
+ 158 355
+ 5 2227
= 2228 8
= 2227 1
+ 163 337
+ 310 2231
+ 158 354
+ 320 2233
= 2234 377
= 2233 1
+ 163 336
+ 316 2237
+ 158 353
+ 347 2239
= 2240 422
= 2239 1
+ 163 335
+ 318 2243
+ 158 352
+ 349 2245
= 2246 489
+ 158 564
+ 351 993
= 2248 2249
spec 1007 319 1008
spec 2250 158 2251
refl 2244
law 2253
subst 2247 2243 2145 2252 2254
+ 158 489
+ 349 993
= 2256 2257
spec 1007 318 1008
spec 2258 335 2259
subst 2242 2244 2146 2255 2260
refl 2238
law 2262
subst 2241 2237 2146 2261 2263
+ 158 422
+ 347 993
= 2265 2266
spec 1007 316 1008
spec 2267 336 2268
subst 2236 2238 2147 2264 2269
refl 2232
law 2271
subst 2235 2231 2147 2270 2272
+ 158 377
+ 320 993
= 2274 2275
spec 1007 310 1008
spec 2276 337 2277
subst 2230 2232 2148 2273 2278
refl 2226
law 2280
subst 2229 2225 2148 2279 2281
+ 158 8
+ 5 993
= 2283 2284
spec 1007 1 1008
spec 2285 338 2286
subst 2224 2226 2149 2282 2287
refl 2220
law 2289
subst 2223 2219 2149 2288 2290
+ 361 1
+ 360 993
= 2292 2293
+ 849 1
= 2295 1100
all 2296
spec 23 320 200
spec 2297 163 2298
spec 2294 339 2299
subst 2144 2220 2150 2291 2300
subst 2144 2150 2098 2218 2301
refl 2140
law 2303
subst 2143 2139 2098 2302 2304
+ 362 1
+ 359 2292
= 2306 2307
spec 1117 340 1118
spec 2308 339 2309
subst 2095 2140 2099 2305 2310
subst 2095 2099 2059 2138 2311
refl 2091
law 2313
subst 2094 2090 2059 2312 2314
+ 363 1
+ 358 2306
= 2316 2317
+ 899 1
= 2319 2073
all 2320
spec 23 314 200
spec 2321 341 2322
spec 2318 339 2323
subst 2057 2091 2060 2315 2324
subst 2057 2060 2019 2089 2325
refl 2053
law 2327
subst 2056 2052 2019 2326 2328
+ 364 1
+ 357 2316
= 2330 2331
+ 924 1
= 2333 2035
all 2334
spec 23 312 200
spec 2335 342 2336
spec 2332 339 2337
subst 2017 2053 2020 2329 2338
subst 2017 2020 2003 2051 2339
refl 2013
law 2341
subst 2016 2012 2003 2340 2342
+ 365 1
+ 17 2330
= 2344 2345
+ 947 1
= 2347 2005
all 2348
spec 23 5 200
spec 2349 343 2350
spec 2346 339 2351
subst 2002 2013 2004 2343 2352
subst 2002 2004 331 2011 2353
+ 344 237
+ 365 293
= 2356 2344
= 293 1
+ 0 339
spec 3 339 200
+ 0 236
+ 0 292
= 2362 2
= 292 1
* 339 51
* 356 51
= 2366 1
* 338 51
+ 52 2368
* 355 51
+ 778 2370
= 2371 1
+ 1 2368
+ 5 2370
= 2374 8
= 2370 1
* 310 51
* 337 51
+ 2377 2378
* 354 51
+ 822 2380
= 2381 1
+ 310 2378
+ 320 2380
= 2384 377
= 2380 1
* 316 51
* 336 51
+ 2387 2388
* 347 51
* 353 51
+ 2390 2391
= 2392 1
+ 316 2388
+ 347 2391
= 2395 422
= 2391 1
* 318 51
* 335 51
+ 2398 2399
* 349 51
* 352 51
+ 2401 2402
= 2403 1
+ 318 2399
+ 349 2402
= 2406 489
= 2402 1
* 319 51
+ 2409 826
* 351 51
* 172 51
+ 2411 2412
= 2413 1
+ 319 826
+ 351 2412
= 2416 564
spec 53 158 200
refl 2415
law 2419
subst 2417 826 158 2418 2420
+ 1 2412
= 2413 2422
spec 53 319 200
refl 2410
law 2425
subst 2423 2409 319 2424 2426
subst 2414 2415 335 2421 2427
* 352 1
* 351 1
* 172 1
+ 2430 2431
= 2429 2432
* 701 1
* 568 1
+ 2435 56
= 2434 2436
all 2437
spec 77 319 200
spec 2438 158 2439
spec 2433 51 2440
subst 2408 2410 335 2428 2441
refl 2405
law 2443
subst 2407 2399 335 2442 2444
+ 1 2402
= 2403 2446
spec 53 318 200
refl 2400
law 2449
subst 2447 2398 318 2448 2450
subst 2404 2405 336 2445 2451
* 353 1
* 349 1
+ 2454 2429
= 2453 2455
* 716 1
* 493 1
+ 2458 56
= 2457 2459
all 2460
spec 77 318 200
spec 2461 335 2462
spec 2456 51 2463
subst 2397 2400 336 2452 2464
refl 2394
law 2466
subst 2396 2388 336 2465 2467
+ 1 2391
= 2392 2469
spec 53 316 200
refl 2389
law 2472
subst 2470 2387 316 2471 2473
subst 2393 2394 337 2468 2474
* 354 1
* 347 1
+ 2477 2453
= 2476 2478
* 731 1
* 426 1
+ 2481 56
= 2480 2482
all 2483
spec 77 316 200
spec 2484 336 2485
spec 2479 51 2486
subst 2386 2389 337 2475 2487
refl 2383
law 2489
subst 2385 2378 337 2488 2490
+ 1 2380
= 2381 2492
spec 53 310 200
refl 2379
law 2495
subst 2493 2377 310 2494 2496
subst 2382 2383 338 2491 2497
* 355 1
* 320 1
+ 2500 2476
= 2499 2501
* 746 1
+ 844 56
= 2503 2504
all 2505
spec 77 310 200
spec 2506 337 2507
spec 2502 51 2508
subst 2376 2379 338 2498 2509
refl 2373
law 2511
subst 2375 2368 338 2510 2512
+ 1 2370
= 2371 2514
spec 53 1 200
refl 2369
law 2517
subst 2515 52 1 2516 2518
subst 2372 2373 339 2513 2519
* 356 1
+ 56 2499
= 2521 2522
spec 77 1 200
spec 76 338 2524
spec 2523 51 2525
subst 2367 2369 339 2520 2526
= 292 52
refl 236
law 2529
subst 2528 226 339 1816 2530
subst 2364 2365 339 2527 2531
refl 2361
law 2533
subst 2363 236 339 2532 2534
+ 1 292
= 293 2536
= 286 1
* 344 0
mul0 344
law 2540
= 286 1498
refl 235
law 2543
subst 2542 232 344 1484 2544
subst 2538 2539 0 2541 2545
refl 237
law 2547
subst 2537 235 0 2546 2548
subst 2358 2361 2359 2535 2549
subst 2358 2359 339 2360 2550
refl 2355
law 2552
subst 2357 237 339 2551 2553
+ 1 293
= 294 2555
= 247 25
= 246 1
= 246 993
= 245 1
+ 312 317
+ 2561 1047
+ 357 359
+ 2563 1050
= 2564 1
+ 2563 1
= 2566 1074
spec 2335 317 2336
spec 2567 1047 2568
subst 2565 1055 961 1072 2569
+ 2561 206
+ 2563 244
= 2572 2566
= 244 1
* 159 1876
* 167 1878
= 2576 1
+ 1144 1333
+ 1146 1335
= 2579 1
+ 314 1333
+ 358 1335
= 2582 420
refl 2581
law 2584
subst 2583 1333 320 1365 2585
+ 1 1335
= 2579 2587
refl 2578
law 2589
subst 2588 1144 314 1187 2590
subst 2580 2581 1047 2586 2591
* 167 1896
+ 1146 168
= 2593 2594
spec 1959 1143 1960
spec 2595 1145 2596
subst 2577 2578 1047 2592 2597
= 244 168
refl 206
law 2600
subst 2599 205 1876 1921 2601
subst 2574 2575 1047 2598 2602
refl 2571
law 2604
subst 2573 206 1047 2603 2605
+ 1 244
= 245 2607
= 166 1
* 161 1932
* 159 1934
= 2611 1
+ 1210 1386
+ 1211 1387
= 2614 1
+ 312 1386
+ 357 1387
= 2617 418
refl 2616
law 2619
subst 2618 1386 317 1414 2620
+ 1 1387
= 2614 2622
refl 2613
law 2624
subst 2623 1210 312 1247 2625
subst 2615 2616 2561 2621 2626
* 159 1952
+ 1211 174
= 2628 2629
spec 1903 198 1904
spec 2630 1150 2631
subst 2612 2613 2561 2627 2632
= 166 174
refl 202
law 2635
subst 2634 199 1932 1977 2636
subst 2609 2610 2561 2633 2637
refl 207
law 2639
subst 2608 202 2561 2638 2640
subst 2560 2571 2562 2606 2641
subst 2560 2562 961 2570 2642
refl 208
law 2644
subst 2559 207 961 2643 2645
subst 2558 970 343 1029 2646
refl 209
law 2648
subst 2557 208 343 2647 2649
refl 239
law 2651
subst 2556 209 344 2650 2652
subst 295 2355 2000 2554 2653
subst 295 2000 331 2354 2654
subst 295 331 296 1999 2655
subst 295 296 240 308 2656
mp 241 276 2657
intro 2658
+ 1498 300
+ 286 52
= 2660 2661
= 1 291
subst 2663 226 232 200 1814
+ 235 233
refl 2665
law 2666
subst 2662 232 226 2664 2667
mp 238 2659 2668
mp 215 216 2669
intro 2670
mp 181 201 2671
intro 2672
intro 2673
gen 2674
gen 2675
gen 2676
gen 2677
gen 2678
gen 2679
gen 2680
gen 2681
gen 2682
gen 2683
intro 2684
+ 161 1
= 2686 125
imp 2687 86
all 2688
imp 2689 86
imp 2690 86
= 126 161
imp 2692 86
all 2693
imp 2694 86
= 17 125
imp 2696 86
+ 145 144
+ 148 147
= 2698 2699
spec 111 1 200
mp 105 2701 200
+ 161 106
= 2703 159
* 125 106
+ 1213 1389
+ 2705 2706
+ 131 2706
= 2707 2708
= 2705 131
* 161 106
= 2711 2705
= 161 125
imp 2712 2713
* 159 106
= 2715 132
= 159 5
imp 2716 2717
all 2718
spec 140 125 200
spec 2719 17 2720
spec 2714 1 2721
* 161 6
+ 2723 1
* 125 6
+ 2725 1
= 2724 2726
= 2723 2725
imp 2727 2728
* 159 95
+ 2730 1
= 2731 8
= 2730 5
imp 2732 2733
all 2734
spec 40 2705 200
spec 2735 131 2736
spec 2729 2706 2737
mp 2709 2738 200
mp 2710 2722 2739
intro 2740
+ 1215 1391
+ 2723 2742
= 2743 1
* 125 2703
+ 1213 2745
+ 159 6
* 161 2747
+ 1215 2748
= 2749 1
* 17 2703
+ 1389 2751
* 125 2747
+ 1391 2753
= 2754 1
+ 17 2706
+ 145 2756
+ 2725 2742
= 1 2758
= 2758 1
+ 145 17
+ 2761 2706
+ 144 125
+ 2763 1
+ 144 126
= 2764 2765
+ 1213 5
+ 2767 1
+ 1213 8
= 2768 2769
all 2770
spec 23 145 200
spec 2771 17 2772
spec 2766 2706 2773
+ 1 2742
= 2758 2775
= 2725 1
+ 51 1
* 17 2778
+ 51 5
* 125 2780
= 2781 1
+ 17 145
+ 1 125
= 126 2784
spec 15 17 200
spec 2785 145 2786
+ 781 67
* 125 51
* 125 5
+ 2789 2790
= 2791 1
+ 17 67
+ 125 2790
= 2794 126
= 949 147
spec 63 17 200
spec 2796 1 2797
refl 2793
law 2799
subst 2795 67 145 2798 2800
+ 1 2790
= 2791 2802
spec 53 17 200
refl 2788
law 2805
subst 2803 781 17 2804 2806
subst 2792 2793 2783 2801 2807
* 125 2778
+ 2789 949
= 2809 2810
* 161 8
+ 1154 1358
= 2812 2813
all 2814
spec 71 17 200
spec 2815 51 2816
spec 2811 1 2817
subst 2782 2788 2783 2808 2818
subst 2782 2783 2761 2787 2819
= 2725 949
= 6 1
+ 1 51
spec 15 1 200
spec 14 51 2824
+ 5 51
= 1 2826
= 2826 1
+ 1 0
s 2829
+ 5 0
s 2831
= 2832 106
add0 1
law 2834
refl 2830
law 2836
subst 2833 2829 1 2835 2837
addS 1 0
law 2839
subst 2828 2830 106 2838 2840
refl 2823
law 2842
subst 2827 2823 106 2841 2843
subst 2822 2823 2778 2825 2844
refl 131
law 2846
subst 2821 106 2778 2845 2847
subst 2777 2779 2761 2820 2848
refl 2708
law 2850
subst 2776 131 2761 2849 2851
subst 2760 2762 2757 2774 2852
subst 2759 2708 2757 2853 2851
+ 17 1213
+ 145 2855
+ 1389 2856
+ 125 1215
+ 144 2858
+ 1391 2859
= 2860 1
+ 1389 2855
+ 145 2862
+ 1391 2858
+ 144 2864
+ 144 1
= 2865 2866
= 2864 1
+ 1389 1213
+ 17 2869
+ 1391 1215
+ 125 2871
= 2872 126
+ 1391 1
+ 1 1391
= 2874 2875
spec 15 1389 200
spec 2876 1213 2877
refl 2870
law 2879
subst 2873 2869 2706 2878 2880
+ 1391 126
+ 125 2874
= 2882 2883
+ 313 8
+ 313 1
+ 5 2886
= 2885 2887
all 2888
spec 34 1389 200
spec 2889 17 2890
spec 2884 1213 2891
subst 2868 2870 2756 2881 2892
refl 2863
law 2894
subst 2867 2862 2756 2893 2895
+ 1391 2866
+ 144 2874
= 2897 2898
spec 2889 145 2890
spec 2899 2855 2900
subst 2861 2863 2757 2896 2901
= 2754 2874
= 2753 1
+ 1 161
+ 51 2905
* 17 2906
+ 5 159
+ 51 2908
* 125 2909
= 2910 1
+ 145 1213
+ 17 2912
+ 125 2866
= 2914 2765
+ 161 8
+ 5 2686
= 2916 2917
all 2918
spec 34 17 200
spec 2919 145 2920
spec 2915 1213 2921
* 17 2905
+ 781 2923
* 125 2908
+ 2789 2925
= 2926 1
+ 17 2923
+ 125 2925
= 2929 126
= 2925 1
+ 67 1213
+ 2790 1215
+ 1 1215
= 2933 2934
refl 2932
law 2936
subst 2935 67 145 2798 2937
* 125 8
+ 2790 949
= 2939 2940
spec 2815 1 2816
spec 2941 161 2942
subst 2931 2932 2912 2938 2943
refl 2928
law 2945
subst 2930 2923 2912 2944 2946
+ 1 2925
= 2926 2948
refl 2924
law 2950
subst 2949 781 17 2804 2951
subst 2927 2928 2913 2947 2952
spec 2811 2905 2817
subst 2911 2924 2913 2953 2954
subst 2911 2913 2856 2922 2955
= 2753 949
= 2747 1
+ 161 2778
+ 159 2780
= 2960 1
+ 51 2686
+ 159 5
+ 51 2963
= 2964 2778
+ 159 1
+ 1 159
= 2966 2967
spec 15 161 200
spec 2968 1 2969
refl 2962
law 2971
subst 2965 2686 2905 2970 2972
+ 159 2778
+ 51 2966
= 2974 2975
+ 167 8
+ 167 1
+ 5 2978
= 2977 2979
all 2980
spec 34 161 200
spec 2981 51 2982
spec 2976 1 2983
subst 2961 2962 2906 2973 2984
= 2747 2966
refl 2703
law 2987
subst 2986 106 2778 2845 2988
subst 2958 2959 2906 2985 2989
refl 2751
law 2991
subst 2957 2703 2906 2990 2992
subst 2904 2907 2856 2956 2993
refl 2752
law 2995
subst 2903 2751 2856 2994 2996
subst 2755 2857 2757 2902 2997
subst 2755 2757 2708 2854 2998
+ 1215 1358
+ 1391 949
= 3000 3001
= 1 2747
subst 3003 2703 159 200 2988
subst 3002 159 2703 3004 200
subst 2750 2752 2708 2999 3005
+ 125 1389
+ 1213 3007
+ 147 3008
= 1 2749
+ 147 3007
+ 1213 3011
* 5 161
+ 3013 1
+ 1215 3014
+ 1215 1
+ 3013 3016
= 3015 3017
+ 309 8
+ 309 1
+ 5 3020
= 3019 3021
all 3022
spec 34 1213 200
spec 3023 147 3024
spec 3018 3007 3025
= 2749 3016
= 2748 1
* 125 2906
* 161 2909
= 3030 1
+ 147 1389
+ 125 3032
+ 161 3014
+ 3013 2686
= 3034 3035
+ 159 8
+ 5 2966
= 3037 3038
all 3039
spec 34 125 200
spec 3040 147 3041
spec 3036 1389 3042
* 125 2905
+ 2789 3044
* 161 51
* 161 2908
+ 3046 3047
= 3048 1
+ 125 3044
+ 161 3047
= 3051 2686
= 3047 1
+ 949 1389
+ 1154 1391
= 3055 2875
= 1358 1445
spec 63 125 200
spec 3057 1 3058
refl 3054
law 3060
subst 3056 949 147 3059 3061
* 159 8
+ 1341 174
= 3063 3064
all 3065
spec 71 125 200
spec 3066 1 3067
spec 2814 161 3068
subst 3053 3054 3032 3062 3069
refl 3050
law 3071
subst 3052 3044 3032 3070 3072
+ 1 3047
= 3048 3074
spec 53 125 200
refl 3045
law 3077
subst 3075 2789 125 3076 3078
subst 3049 3050 3033 3073 3079
* 161 2778
+ 3046 1358
= 3081 3082
spec 3066 51 3067
spec 3083 2905 3084
subst 3031 3045 3033 3080 3085
subst 3031 3033 3011 3043 3086
= 2748 1358
refl 2745
law 3089
subst 3088 2703 2906 2990 3090
subst 3028 3029 3011 3087 3091
refl 2746
law 3093
subst 3027 2745 3011 3092 3094
subst 2750 3012 3009 3026 3095
subst 3010 2746 3009 3096 3094
+ 147 125
+ 3098 2706
+ 3013 161
+ 3100 2742
= 3101 1
+ 125 2706
+ 147 3103
+ 161 2742
+ 3013 3105
= 3106 3014
+ 161 3016
+ 1215 2686
= 3108 3109
spec 3040 1213 3041
spec 3110 1389 3111
refl 3104
law 3113
subst 3107 3103 3008 3112 3114
+ 3100 1
= 3116 3035
+ 1148 5
+ 3118 1
+ 1148 8
= 3119 3120
all 3121
spec 23 147 200
spec 3122 125 3123
spec 3117 2706 3124
subst 3102 3104 3009 3115 3125
= 2743 2775
= 2723 1
* 161 2780
= 3129 1
+ 125 147
= 2686 2905
spec 15 125 200
spec 3132 147 3133
+ 3046 1154
= 3135 1
+ 125 949
+ 161 1154
= 3138 2686
refl 3137
law 3140
subst 3139 949 147 3059 3141
+ 1 1154
= 3135 3143
refl 2810
law 3145
subst 3144 2789 125 3076 3146
subst 3136 3137 3131 3142 3147
spec 3083 1 3084
subst 3130 2810 3131 3148 3149
subst 3130 3131 3098 3134 3150
= 2723 1358
refl 2705
law 3153
subst 3152 106 2778 2845 3154
subst 3128 2809 3098 3151 3155
refl 2707
law 3157
subst 3127 2705 3098 3156 3158
subst 2744 3099 3009 3126 3159
subst 2744 3009 2746 3097 3160
subst 2744 2746 2708 3006 3161
mp 2709 2741 3162
intro 3163
= 2966 167
= 1 6
= 1 17
refl 5
law 3168
subst 3167 5 106 200 3169
refl 106
law 3171
subst 3166 106 5 3170 3172
subst 3165 5 106 3173 200
mp 2704 3164 3174
mp 142 200 3175
intro 3176
gen 3177
mp 109 2702 3178
intro 3179
dne 3180
intro 3181
= 125 161
= 161 1
= 161 2686
= 1 5
refl 1
law 3187
subst 3186 1 0 200 3188
+ 161 0
= 1 3190
+ 125 0
add0 125
law 3193
refl 3192
law 3195
subst 3191 3192 125 3194 3196
subst 3185 0 1 3189 3197
subst 3184 126 161 200 3198
mp 3183 200 3199
intro 3200
mp 105 3182 3201
mp 37 200 3202
intro 3203
gen 3204
mp 2694 200 3205
intro 3206
dne 3207
intro 3208
+ 144 1213
= 3210 1
+ 1213 144
= 3212 1
* 17 125
+ 3214 3013
= 1 3215
+ 3214 1
+ 1 3214
= 3217 3218
spec 15 148 200
spec 3219 147 3220
refl 2699
law 3222
subst 3216 2699 149 3221 3223
subst 3213 149 2699 3224 200
= 1 3212
+ 1213 1
+ 1 1213
= 3227 3228
spec 15 144 200
spec 3229 145 3230
refl 146
law 3232
subst 3226 146 2698 3231 3233
subst 3211 146 2699 3225 3234
mp 2700 3209 3235
intro 3236
= 1 125
refl 17
law 3239
subst 3238 17 125 200 3240
mp 142 200 3241
intro 3242
mp 2697 3237 3243
intro 3244
= 2966 5
imp 3246 86
all 3247
imp 3248 86
imp 3249 86
= 8 159
imp 3251 86
all 3252
imp 3253 86
imp 3250 3254
spec 119 125 200
spec 3255 17 3256
mp 2691 3257 200
mp 2695 3245 3258
mp 151 200 3259
intro 3260
+ 159 106
= 3262 161
+ 1215 1148
+ 131 3264
+ 2705 3264
= 3265 3266
= 131 2705
= 2705 2711
imp 3269 3183
= 2711 132
= 161 5
imp 3271 3272
all 3273
spec 140 17 200
spec 3274 125 3275
spec 3270 1 3276
= 2726 2724
= 2725 2723
imp 3278 3279
* 161 95
+ 3281 1
= 3282 8
= 3281 5
imp 3283 3284
all 3285
spec 40 131 200
spec 3286 2705 3287
spec 3280 3264 3288
mp 3267 3289 200
mp 3268 3277 3290
subst 3238 17 125 3291 3240
intro 3292
+ 309 1150
+ 2725 3294
= 3295 1
* 17 3262
+ 1215 3297
+ 167 6
* 125 3299
+ 309 3300
= 3301 1
* 125 3262
+ 1148 3303
* 161 3299
+ 1150 3305
= 3306 1
+ 1148 2858
+ 147 3308
+ 2723 3294
= 1 3310
= 3310 1
+ 1148 1215
+ 3098 3313
+ 1150 309
+ 3100 3315
= 3316 1
+ 125 3313
+ 147 3318
+ 161 3315
+ 3013 3320
= 3321 3014
+ 1150 1
+ 161 3323
+ 1150 2686
= 3324 3325
spec 3040 1148 3041
spec 3326 1215 3327
refl 3319
law 3329
subst 3322 3318 3308 3328 3330
spec 3117 3313 3124
subst 3317 3319 3309 3331 3332
+ 3098 3264
+ 3100 3294
= 3335 3116
+ 1 309
= 3020 3337
spec 15 1215 200
spec 3338 1148 3339
refl 3334
law 3341
subst 3336 3264 3313 3340 3342
+ 1 3294
= 3310 3344
refl 3266
law 3346
subst 3345 2705 3098 3156 3347
subst 3312 3334 3314 3343 3348
subst 3312 3314 3309 3333 3349
subst 3311 3266 3309 3350 3347
+ 147 2858
+ 1148 3352
+ 1150 3014
+ 3013 3323
= 3354 3355
+ 311 8
+ 5 1967
= 3357 3358
all 3359
spec 34 1148 200
spec 3360 147 3361
spec 3356 2858 3362
= 3306 3323
= 3305 1
+ 51 2967
* 125 3366
+ 5 167
+ 51 3368
* 161 3369
= 3370 1
+ 147 1215
+ 125 3372
spec 3036 1215 3042
* 125 2967
+ 2789 3375
* 161 3368
+ 3046 3377
= 3378 1
+ 125 3375
+ 161 3377
= 3381 2686
= 3377 1
+ 949 1215
+ 1154 309
= 3385 3337
refl 3384
law 3387
subst 3386 949 147 3059 3388
spec 2814 159 3068
subst 3383 3384 3372 3389 3390
refl 3380
law 3392
subst 3382 3375 3372 3391 3393
+ 1 3377
= 3378 3395
refl 3376
law 3397
subst 3396 2789 125 3076 3398
subst 3379 3380 3373 3394 3399
spec 3083 2967 3084
subst 3371 3376 3373 3400 3401
subst 3371 3373 3352 3374 3402
= 3305 1358
= 3299 1
+ 167 2780
= 3406 1
+ 167 5
+ 51 3408
= 3409 2778
+ 1 167
= 2978 3411
spec 15 159 200
spec 3412 1 3413
refl 2975
law 3415
subst 3410 2966 2967 3414 3416
+ 167 2778
+ 51 2978
= 3418 3419
+ 160 8
+ 160 1
+ 5 3422
= 3421 3423
all 3424
spec 34 159 200
spec 3425 51 3426
spec 3420 1 3427
subst 3407 2975 3366 3417 3428
= 3299 2978
refl 3262
law 3431
subst 3430 106 2778 2845 3432
subst 3405 2974 3366 3429 3433
refl 3303
law 3435
subst 3404 3262 3366 3434 3436
subst 3365 3367 3352 3403 3437
refl 3304
law 3439
subst 3364 3303 3352 3438 3440
subst 3307 3353 3309 3363 3441
subst 3307 3309 3266 3351 3442
+ 309 949
+ 1150 1358
= 3444 3445
= 1 3299
subst 3447 3262 161 200 3432
subst 3446 161 3262 3448 200
subst 3302 3304 3266 3443 3449
+ 17 3313
+ 145 3451
= 1 3301
+ 17 1148
+ 145 3454
+ 1215 3455
+ 125 1150
+ 144 3457
+ 309 3458
= 3459 1
+ 1215 3454
+ 145 3461
+ 309 3457
+ 144 3463
= 3464 2866
= 3463 1
+ 17 3264
+ 125 3294
= 3468 126
refl 3467
law 3470
subst 3469 3264 3313 3340 3471
+ 309 126
+ 125 3020
= 3473 3474
+ 315 8
+ 315 1
+ 5 3477
= 3476 3478
all 3479
spec 34 1215 200
spec 3480 17 3481
spec 3475 1148 3482
subst 3466 3467 3451 3472 3483
refl 3462
law 3485
subst 3465 3461 3451 3484 3486
+ 309 2866
+ 144 3020
= 3488 3489
spec 3480 145 3481
spec 3490 3454 3491
subst 3460 3462 3452 3487 3492
= 3301 3020
= 3300 1
* 17 3366
* 125 3369
= 3497 1
+ 145 1148
+ 17 3499
spec 2915 1148 2921
* 17 2967
+ 781 3502
* 125 3368
+ 2789 3504
= 3505 1
+ 17 3502
+ 125 3504
= 3508 126
= 3504 1
+ 67 1148
+ 2790 1150
+ 1 1150
= 3512 3513
refl 3511
law 3515
subst 3514 67 145 2798 3516
spec 2941 159 2942
subst 3510 3511 3499 3517 3518
refl 3507
law 3520
subst 3509 3502 3499 3519 3521
+ 1 3504
= 3505 3523
refl 3503
law 3525
subst 3524 781 17 2804 3526
subst 3506 3507 3500 3522 3527
spec 2811 2967 2817
subst 3498 3503 3500 3528 3529
subst 3498 3500 3455 3501 3530
= 3300 949
refl 3297
law 3533
subst 3532 3262 3366 3434 3534
subst 3495 3496 3455 3531 3535
refl 3298
law 3537
subst 3494 3297 3455 3536 3538
subst 3302 3456 3452 3493 3539
subst 3453 3298 3452 3540 3538
+ 2761 3313
spec 2766 3313 2773
+ 2761 3264
+ 2763 3294
= 3545 2764
refl 3544
law 3547
subst 3546 3264 3313 3340 3548
= 3295 3344
refl 3265
law 3551
subst 3550 131 2761 2849 3552
subst 3296 3544 3542 3549 3553
subst 3296 3542 3452 3543 3554
subst 3296 3452 3298 3541 3555
subst 3296 3298 3266 3450 3556
mp 3267 3293 3557
intro 3558
= 2978 159
subst 3560 5 106 3173 200
mp 3263 3559 3561
mp 142 200 3562
intro 3563
gen 3564
mp 109 2702 3565
intro 3566
dne 3567
intro 3568
= 159 1
= 159 2966
+ 159 0
= 1 3572
add0 161
law 3574
refl 3190
law 3576
subst 3573 3190 161 3575 3577
subst 3571 0 1 3189 3578
subst 3570 2686 125 200 3579
mp 2713 200 3580
intro 3581
mp 105 3569 3582
mp 37 200 3583
intro 3584
gen 3585
mp 2689 200 3586
intro 3587
dne 3588
mp 151 200 3589
intro 3590
mp 2691 3261 3591
intro 3592
dne 3593
intro 3594
intro 3595
gen 3596
gen 3597
gen 3598
gen 3599
mp 157 2685 3600
intro 3601
imp 130 86
= 132 131
= 25 125
imp 3605 86
all 3606
imp 3607 86
imp 3268 2696
imp 2695 3609
= 2686 17
imp 3611 86
all 3612
imp 3613 86
= 2705 132
= 125 5
imp 3615 3616
imp 3614 3617
all 3618
spec 137 5 200
spec 3619 17 3620
spec 3610 1 3621
= 2686 5
imp 3623 86
all 3624
imp 3625 86
imp 3626 86
= 8 161
imp 3628 86
all 3629
imp 3630 86
imp 3627 3631
spec 119 17 200
spec 3632 5 3633
mp 3603 3634 200
mp 3608 3622 3635
= 1 2725
subst 3637 131 132 200 2847
mp 3604 3636 3638
subst 3167 5 17 3639 3169
mp 37 200 3640
intro 3641
imp 2710 142
imp 2690 3643
= 2966 17
imp 3645 86
all 3646
imp 3647 86
imp 3648 3273
all 3649
spec 137 17 200
spec 3650 5 3651
spec 3644 1 3652
mp 130 3653 200
mp 133 3654 200
mp 37 200 3655
intro 3656
mp 3603 3642 3657
intro 3658
dne 3659
intro 3660
gen 3661
gen 3662
gen 3663
mp 141 3602 3664
intro 3665
* 1 6
= 3667 0
subst 3184 126 17 200 3198
intro 3669
+ 61 1
= 3671 0
+ 148 1
= 3673 0
imp 3674 104
spec 123 61 200
spec 3675 1 3676
+ 148 5
= 3678 1
* 5 95
= 1 3680
mulS 1 5
law 3682
refl 3667
law 3684
subst 3681 3667 3671 3683 3685
subst 3679 3667 0 200 3686
mp 3672 3677 3687
mp 104 3670 3688
intro 3689
+ 2725 3667
+ 2725 0
= 3691 3692
+ 1 3680
= 3694 2829
= 3680 0
imp 3695 3696
s 125
* 17 3698
+ 1 3699
= 3700 13
= 3699 5
imp 3701 3702
all 3703
spec 46 3667 200
spec 3704 0 3705
spec 3697 2725 3706
+ 3281 3680
= 3708 1
* 126 6
+ 161 5
* 3711 95
= 3712 1
* 17 6
* 125 95
= 3715 1
+ 3281 0
= 1 3717
add0 2725
law 3719
refl 3692
law 3721
subst 3718 3692 2725 3720 3722
= 1 3281
refl 2725
law 3725
subst 3724 2725 3714 200 3726
subst 3716 2725 3692 3723 3727
* 1 95
= 3712 3729
refl 3710
law 3731
subst 3730 126 17 200 3732
subst 3713 3714 3692 3728 3733
+ 61 2763
+ 1 3735
= 1 3712
* 2784 2780
+ 5 161
+ 51 17
* 3739 3740
= 3741 1
+ 1 61
+ 3743 2763
+ 5 148
+ 3745 1
+ 5 3673
= 3746 3747
spec 22 61 761
spec 3748 2763 3749
* 1 2780
+ 3751 2781
* 5 3740
* 161 3740
+ 3753 3754
= 3755 1
+ 3743 2781
+ 3745 3754
= 3758 3746
= 3754 1
+ 125 144
spec 3132 144 3133
+ 3046 1221
= 3763 1
+ 161 1221
= 3765 2686
spec 3057 5 3058
refl 2794
law 3768
subst 3766 2790 144 3767 3769
+ 1 1221
= 3763 3771
refl 2791
law 3773
subst 3772 2789 125 3076 3774
subst 3764 2794 3761 3770 3775
spec 3083 5 3084
subst 3760 2791 3761 3776 3777
subst 3760 3761 2763 3762 3778
refl 3757
law 3780
subst 3759 2781 2763 3779 3781
+ 1 3754
= 3755 3783
= 3753 1
+ 52 61
+ 778 148
+ 1 148
= 3787 3788
refl 3786
law 3790
subst 3789 52 1 2516 3791
* 5 2778
+ 778 56
= 3793 3794
spec 71 1 200
spec 70 51 3796
spec 3795 5 3797
subst 3785 3786 3743 3792 3798
refl 3752
law 3800
subst 3784 3751 3743 3799 3801
subst 3756 3757 3744 3782 3802
* 3739 1
+ 56 1358
= 3804 3805
spec 76 125 2524
spec 3806 2780 3807
subst 3742 3752 3744 3803 3808
subst 3742 3744 3736 3750 3809
* 2784 6
* 3739 95
= 3812 3804
= 95 1
= 25 42
spec 15 5 200
spec 3815 51 3816
+ 17 51
= 1 3818
= 3818 1
+ 17 0
s 3821
= 3822 106
add0 5
law 3824
refl 2832
law 3826
subst 3823 2831 5 3825 3827
addS 5 0
law 3829
subst 3820 2832 6 3828 3830
refl 2826
law 3832
subst 3819 2826 6 3831 3833
subst 3814 2826 2780 3817 3834
refl 3811
law 3836
subst 3813 6 2780 3835 3837
spec 3132 1 3133
subst 3730 126 2784 3839 3732
subst 3713 3811 3738 3838 3840
subst 3713 3738 3736 3810 3841
subst 3737 3710 3736 3842 3732
+ 2763 3743
+ 1213 161
+ 3845 3745
= 3846 1
+ 61 125
+ 1 3848
+ 144 3849
+ 148 161
+ 5 3851
+ 1213 3852
= 3853 1
+ 144 3848
+ 1 3855
+ 1213 3851
+ 5 3857
= 3858 8
+ 1213 3673
+ 148 3227
= 3860 3861
+ 1215 8
+ 5 3016
= 3863 3864
all 3865
spec 34 144 200
spec 3866 61 3867
spec 3862 125 3868
refl 3856
law 3870
subst 3859 3855 3735 3869 3871
+ 5 3227
= 2769 3873
spec 3866 1 3867
spec 3874 3848 3875
subst 3854 3856 3736 3872 3876
+ 125 3743
+ 144 3878
+ 161 3745
+ 1213 3880
= 3881 3227
= 3880 1
+ 125 61
+ 1 3884
+ 161 148
+ 5 3886
= 3887 8
spec 3132 61 3133
refl 3885
law 3890
subst 3888 3884 3848 3889 3891
spec 3040 1 3041
spec 2918 61 3893
subst 3883 3885 3849 3892 3894
refl 3879
law 3896
subst 3882 3878 3849 3895 3897
+ 3845 1
+ 1213 2686
= 3899 3900
+ 1215 5
+ 3902 1
= 3903 3863
all 3904
spec 23 144 200
spec 3905 125 3906
spec 3901 3743 3907
subst 3847 3879 3850 3898 3908
subst 3847 3850 3736 3877 3909
+ 2763 3667
+ 3845 3680
= 3912 3899
= 3680 1
= 3680 56
subst 3915 6 2780 3835 3685
subst 3914 3751 3743 3799 3916
refl 3911
law 3918
subst 3913 3667 3743 3917 3919
= 3708 3694
= 3281 1
= 3281 1358
subst 3923 6 2780 3835 3726
subst 3922 2781 2763 3779 3924
refl 3691
law 3926
subst 3921 2725 2763 3925 3927
subst 3709 3911 3844 3920 3928
subst 3709 3844 3736 3910 3929
subst 3709 3736 3710 3843 3930
subst 3709 3710 3692 3734 3931
mp 3693 3707 3932
mp 3668 3690 3933
mp 142 200 3934
intro 3935
gen 3936
mp 129 200 3937
intro 3938
dne 3939
intro 3940
intro 3941
gen 3942
gen 3943
gen 3944
mp 138 3666 3945
intro 3946
+ 5 106
= 3948 0
= 106 0
imp 3949 3950
imp 122 3951
all 3952
= 2829 0
= 0 0
imp 3954 3955
ind 122
refl 0
law 3958
intro 3959
mp 3956 3957 3960
= 9 0
nz 8
law 3963
s 18
= 3965 1
+ 17 6
= 1 3967
addS 5 1
law 3969
refl 3948
law 3971
subst 3968 3948 9 3970 3972
subst 3966 3948 0 200 3973
mp 3962 3964 3974
intro 3975
dne 3976
intro 3977
intro 3978
gen 3979
mp 3953 3961 3980
gen 3981
mp 124 3947 3982
intro 3983
= 96 5
imp 3985 86
all 3986
imp 3987 86
imp 3988 86
= 8 95
imp 3990 86
all 3991
imp 3992 86
imp 3989 3993
all 3994
imp 119 3995
all 3996
imp 89 86
imp 121 86
all 3999
imp 4000 86
imp 3998 4001
all 4002
ind 119
spec 89 1 200
mp 89 200 4005
intro 4006
dne 4007
intro 4008
gen 4009
mp 4003 4004 4010
= 25 3698
imp 4012 86
all 4013
imp 4014 86
s 161
= 8 4016
imp 4017 86
all 4018
imp 4019 86
= 8 125
imp 4021 86
all 4022
imp 4023 86
spec 102 1 200
spec 101 17 4025
= 126 5
imp 4027 86
all 4028
imp 4029 86
imp 4030 86
spec 3632 1 200
+ 3698 1
= 4033 17
imp 4034 86
all 4035
imp 4036 86
+ 4016 1
= 4038 5
imp 4039 86
all 4040
imp 4041 86
= 4038 6
imp 4043 86
all 4044
imp 4045 86
imp 3626 4046
spec 102 17 200
spec 4047 1 4048
mp 4030 4049 200
subst 4042 106 5 3170 4050
mp 4037 200 4051
intro 4052
mp 4031 4032 4053
mp 4024 4026 4054
subst 4020 106 5 3170 4055
mp 4015 200 4056
intro 4057
gen 4058
mp 109 2702 4059
intro 4060
dne 4061
mp 3993 200 4062
intro 4063
= 8 3698
imp 4065 86
all 4066
imp 4067 86
spec 89 6 200
subst 4068 0 1 3189 4069
mp 3993 200 4070
intro 4071
mp 105 4064 4072
intro 4073
dne 4074
intro 4075
gen 4076
intro 4077
gen 4078
mp 3997 4011 4079
mp 120 3984 4080
intro 4081
imp 3950 86
= 6 106
imp 4084 86
all 4085
imp 4086 86
imp 4083 4087
imp 111 4088
all 4089
imp 3955 86
= 0 106
imp 4092 86
all 4093
imp 4094 86
imp 4091 4095
ind 111
mp 3955 200 3959
intro 4098
dne 4099
intro 4100
mp 4096 4097 4101
= 106 106
spec 4085 1 200
mp 4103 4104 3172
intro 4105
intro 4106
intro 4107
gen 4108
mp 4090 4102 4109
mp 112 4082 4110
intro 4111
= 4033 95
imp 4113 86
all 4114
imp 4115 86
spec 4114 1 200
+ 3698 5
= 4118 106
= 1 947
refl 25
law 4121
subst 4120 25 5 200 4122
subst 3167 5 25 4123 3169
= 4118 1
+ 51 42
s 25
s 947
= 1 4128
= 4128 1
+ 42 51
+ 5 125
+ 4132 51
= 4133 1
+ 1 3740
+ 5 2778
+ 51 8
= 4136 4137
spec 34 1 200
spec 33 51 4139
spec 4138 17 4140
+ 1 3818
+ 125 51
+ 5 4143
= 4144 8
spec 2785 51 2786
refl 4142
law 4147
subst 4145 3818 3740 4146 4148
+ 4132 1
= 4150 2006
spec 22 17 761
spec 4151 51 4152
subst 4134 4142 4135 4149 4153
subst 4134 4135 4126 4141 4154
s 42
= 1 4133
+ 42 0
s 4158
+ 4132 0
s 4160
= 4161 106
add0 42
law 4163
refl 4159
law 4165
subst 4162 4158 42 4164 4166
addS 42 0
law 4168
subst 4134 4159 4156 4167 4169
refl 4131
law 4171
subst 4157 4131 4156 4170 4172
= 4128 106
spec 2785 1 2786
refl 4127
law 4176
subst 4174 25 42 4175 4177
subst 4130 4156 4131 4173 4178
subst 4130 4131 4126 4155 4179
subst 4129 4127 4126 4180 4177
+ 3740 1
+ 51 125
+ 4183 5
= 4184 1
+ 51 25
+ 51 947
= 4187 2778
refl 4186
law 4189
subst 4188 25 42 4175 4190
+ 4183 1
+ 51 126
= 4192 4193
+ 2780 1
= 4195 4137
all 4196
spec 23 51 200
spec 4197 17 4198
spec 4194 1 4199
subst 4185 4186 4126 4191 4200
= 4118 13
= 3698 1
= 1 4143
= 4143 1
s 3192
= 4206 106
add0 17
law 4208
refl 3822
law 4210
subst 4207 3821 17 4209 4211
addS 17 0
law 4213
subst 4205 3822 95 4212 4214
refl 3818
law 4216
subst 4204 3818 95 4215 4217
subst 4203 3818 3740 4146 4218
refl 96
law 4220
subst 4202 95 3740 4219 4221
subst 4125 4182 4126 4201 4222
subst 4125 4126 4127 4181 4223
subst 4119 25 5 4124 4224
mp 97 4117 4225
intro 4226
mp 4116 200 4227
intro 4228
gen 4229
mp 93 200 4230
intro 4231
dne 4232
intro 4233
gen 4234
gen 4235
mp 103 4112 4236
intro 4237
spec 87 1 200
spec 3 1 200
mp 3 4239 4240
intro 4241
gen 4242
mp 90 4238 4243
intro 4244
* 66 106
* 17 132
= 4246 4247
imp 81 4248
all 4249
* 56 0
* 5 1498
= 4251 4252
ind 81
* 66 0
= 4255 1
= 0 1
* 5 0
* 17 0
= 4259 67
= 1 4258
mul0 1
law 4262
refl 1498
law 4264
subst 4261 1498 0 4263 4265
refl 4258
law 4267
subst 4260 0 1498 4266 4268
= 1 4259
mul0 5
law 4271
subst 4270 4258 0 4272 4268
subst 4257 4258 4252 4269 4273
mul0 56
law 4275
subst 4256 0 4252 4274 4276
mp 4253 4254 4277
* 125 17
* 4279 6
= 4280 1
+ 79 66
* 4279 5
+ 4283 4279
= 4284 1
+ 80 66
* 125 66
+ 4287 4279
= 4288 1
+ 56 5
* 17 4290
+ 66 17
* 125 4292
= 4293 949
= 1 3714
mulS 5 1
law 4296
refl 132
law 4298
subst 4295 132 4290 4297 4299
refl 4291
law 4301
subst 4294 4290 132 4300 4302
= 1 4293
+ 66 1
* 125 4305
+ 4287 949
= 4306 4307
spec 2815 56 2816
spec 4308 5 4309
subst 4304 4291 4286 4310 4302
subst 4289 4291 4247 4303 4311
+ 1 4279
= 4284 4313
refl 4282
law 4315
subst 4314 79 80 200 4316
subst 4285 4286 4247 4312 4317
mulS 66 1
law 4319
subst 4281 4282 4247 4318 4320
intro 4321
gen 4322
mp 4250 4278 4323
gen 4324
gen 4325
mp 84 4245 4326
intro 4327
+ 125 17
* 4329 5
= 4330 1
* 1 18
* 5 4329
= 4333 1
+ 145 61
+ 144 148
= 4336 1
+ 67 61
+ 2790 148
+ 2790 1
= 4339 4340
spec 63 1 200
spec 62 5 4342
refl 4338
law 4344
subst 4341 61 56 4343 4345
= 4336 3788
spec 62 17 4342
refl 4335
law 4349
subst 4347 145 67 4348 4350
subst 4337 4338 74 4346 4351
* 5 126
+ 144 56
= 4353 4354
spec 70 17 3796
spec 4355 5 4356
subst 4334 4335 74 4352 4357
* 4329 1
* 1 4329
= 4359 4360
spec 63 18 200
spec 4361 1 4362
subst 4331 4332 74 4358 4363
gen 4364
gen 4365
gen 4366
mp 78 4328 4367
intro 4368
* 17 3948
+ 66 131
= 4370 4371
imp 69 4372
all 4373
* 5 2829
+ 56 4258
= 4375 4376
ind 69
* 17 2831
= 4379 1
= 66 1
+ 56 0
+ 66 0
= 4383 4305
refl 4382
law 4385
subst 4384 0 4258 4273 4386
= 1 4383
add0 56
law 4389
subst 4388 4382 56 4390 4386
subst 4381 4382 4376 4387 4391
= 4379 67
refl 4375
law 4394
subst 4393 2829 1 2835 4395
subst 4380 56 4376 4392 4396
mp 4377 4378 4397
* 125 3967
= 4399 1
* 17 9
* 125 3965
= 4402 1
+ 65 17
* 125 18
+ 4405 125
= 4406 1
+ 68 17
+ 4279 2790
+ 4409 125
= 4410 1
+ 67 17
+ 66 4412
+ 2790 125
+ 4279 4414
+ 4279 1
= 4415 4416
mulS 17 1
law 4418
subst 3637 131 4412 4419 2847
refl 4413
law 4421
subst 4417 4412 131 4420 4422
+ 4409 1
+ 4279 4340
= 4424 4425
+ 1397 5
+ 4427 1
+ 1397 8
= 4428 4429
all 4430
spec 23 66 200
spec 4431 67 4432
spec 4426 17 4433
subst 4411 4413 4371 4423 4434
= 4406 2784
refl 4404
law 4437
subst 4436 65 68 200 4438
subst 4407 4408 4371 4435 4439
mulS 17 8
law 4441
subst 4403 4404 4371 4440 4442
= 4399 949
refl 4370
law 4445
subst 4444 3948 9 3970 4446
subst 4400 4401 4371 4443 4447
intro 4448
gen 4449
mp 4374 4398 4450
gen 4451
gen 4452
mp 72 4369 4453
intro 4454
* 106 5
= 132 4456
imp 62 4457
all 4458
= 1498 48
ind 62
= 4258 1
* 0 5
= 1 4463
spec 49 1 200
refl 48
law 4466
subst 4464 48 0 4465 4467
subst 4462 0 48 4468 4263
mp 4460 4461 4469
= 3714 1
= 4292 1
+ 61 5
* 6 17
= 1 4474
spec 59 1 200
spec 58 5 4476
refl 4456
law 4478
subst 4475 4456 4473 4477 4479
= 4292 42
refl 4290
law 4482
subst 4481 56 61 200 4483
subst 4472 4473 4456 4480 4484
subst 4471 4290 4456 4485 4297
intro 4486
gen 4487
mp 4459 4470 4488
gen 4489
mp 64 4455 4490
intro 4491
* 6 106
+ 132 106
= 4493 4494
imp 58 4495
all 4496
* 106 0
+ 1498 0
= 4498 4499
ind 58
* 6 0
= 4502 1
+ 4258 0
= 1 4504
add0 1498
law 4506
refl 4499
law 4508
subst 4505 4499 1498 4507 4509
subst 4257 1498 4499 4510 4266
mul0 106
law 4512
subst 4503 0 4499 4511 4513
mp 4500 4501 4514
* 95 6
= 4516 1
+ 55 6
* 95 5
+ 4519 95
= 4520 1
+ 57 6
+ 66 5
+ 4523 95
= 4524 1
+ 57 5
s 4526
+ 4523 17
s 4528
= 4529 1
+ 4290 1
s 4531
+ 4292 5
s 4533
= 4534 1
+ 4290 106
+ 4292 6
+ 1 6
= 4537 4538
refl 4536
law 4540
subst 4539 4290 132 4300 4541
= 1 4537
addS 4290 1
law 4544
subst 4543 4536 4532 4545 4541
subst 4535 4536 4494 4542 4546
= 4529 106
+ 4523 1
+ 4305 5
= 4549 4550
+ 4279 5
+ 4552 1
+ 4416 5
= 4553 4554
all 4555
spec 29 56 200
spec 4556 1 4557
spec 4551 5 4558
refl 4527
law 4560
subst 4548 4526 4531 4559 4561
subst 4530 4532 4494 4547 4562
addS 57 5
law 4564
subst 4525 4527 4494 4563 4565
+ 1 95
= 4520 4567
refl 4518
law 4569
subst 4568 55 57 200 4570
subst 4521 4522 4494 4566 4571
mulS 6 1
law 4573
subst 4517 4518 4494 4572 4574
intro 4575
gen 4576
mp 4497 4515 4577
gen 4578
mp 60 4492 4579
intro 4580
= 778 1
+ 1498 1
+ 4258 5
= 4584 1
= 4584 13
refl 4583
law 4587
subst 4586 1498 0 4263 4588
subst 4585 2 1 4240 4589
mulS 1 0
law 4591
subst 4582 4583 1 4590 4592
gen 4593
mp 54 4581 4594
intro 4595
* 0 106
= 4597 0
imp 49 4598
all 4599
* 0 0
= 4601 0
ind 49
mul0 0
law 4604
mp 4602 4603 4605
* 0 6
= 4607 1
+ 48 0
+ 4463 0
= 4610 1
add0 48
law 4612
subst 4611 48 0 200 4613
mulS 0 1
law 4615
subst 4608 4609 0 4614 4616
intro 4617
gen 4618
mp 4600 4606 4619
mp 50 4596 4620
intro 4621
= 126 25
imp 4623 142
= 2686 8
imp 4625 3272
all 4626
spec 40 17 200
spec 4627 5 4628
spec 4624 1 4629
= 947 1
= 4132 1
spec 14 5 2824
subst 4632 13 8 4633 200
subst 4631 42 8 4634 4175
mp 36 4630 4635
intro 4636
gen 4637
gen 4638
gen 4639
mp 47 4622 4640
intro 4641
+ 17 106
= 4643 3948
imp 4644 37
imp 38 4645
all 4646
= 2831 2829
imp 4648 151
ind 38
= 17 1
= 3821 1
subst 4652 2829 1 2835 200
= 1 3821
refl 2831
law 4655
subst 4654 2831 5 3825 4656
subst 4651 2831 1 4653 4657
intro 4658
mp 4649 4650 4659
= 4127 9
inj 25 8
law 4662
+ 125 6
= 4664 1
subst 4665 3948 9 3970 200
= 1 4664
addS 17 1
law 4668
refl 4643
law 4670
subst 4667 4643 4127 4669 4671
subst 4130 4643 9 4666 4672
mp 4661 4663 4673
mp 36 200 4674
intro 4675
intro 4676
gen 4677
mp 4647 4660 4678
gen 4679
gen 4680
mp 41 4642 4681
intro 4682
+ 125 18
= 4684 1
+ 4329 5
= 4686 1
+ 5 17
+ 4688 1
+ 17 125
+ 4690 1
+ 17 126
= 4691 4692
spec 2349 17 2350
spec 4693 1 4694
= 4686 13
spec 2785 5 2786
refl 19
law 4698
subst 4696 18 4688 4697 4699
subst 4687 4689 31 4695 4700
= 1 4686
+ 4329 1
+ 125 25
= 4703 4704
+ 3711 1
= 4706 2916
all 4707
spec 23 17 200
spec 4708 5 4709
spec 4705 1 4710
subst 4702 19 20 4711 4699
subst 4685 19 31 4701 4712
gen 4713
gen 4714
gen 4715
mp 35 4683 4716
intro 4717
+ 17 13
+ 947 17
= 1 4720
spec 4708 1 4709
spec 2348 5 4722
refl 26
law 4724
subst 4721 26 4719 4723 4725
= 4684 126
spec 3815 1 3816
refl 20
law 4729
subst 4727 8 13 4728 4730
subst 4685 4719 26 4726 4731
subst 4687 20 26 4732 4711
gen 4733
gen 4734
gen 4735
mp 30 4718 4736
intro 4737
+ 18 106
+ 17 3948
= 4739 4740
imp 21 4741
all 4742
+ 8 0
+ 5 2829
= 4744 4745
ind 21
+ 18 0
= 4748 1
= 18 25
= 1 2831
refl 2829
law 4752
subst 4751 2829 1 2835 4753
refl 8
law 4755
subst 4750 1 2829 4754 4756
add0 8
law 4758
subst 4749 8 4745 4757 4759
mp 4746 4747 4760
+ 4329 6
= 4762 1
s 19
s 4686
= 4765 1
s 20
s 4684
= 4768 1
+ 17 9
+ 125 3965
= 4771 126
refl 4770
law 4773
subst 4772 9 3948 3973 4774
= 1 4771
addS 17 8
law 4777
subst 4776 4770 4767 4778 4774
subst 4769 4770 4740 4775 4779
= 4765 106
refl 4764
law 4782
subst 4781 19 20 200 4783
subst 4766 4767 4740 4780 4784
addS 18 1
law 4786
subst 4763 4764 4740 4785 4787
intro 4788
gen 4789
mp 4743 4761 4790
gen 4791
gen 4792
mp 24 4738 4793
intro 4794
+ 106 5
= 3948 4796
imp 14 4797
all 4798
= 2829 2
ind 14
= 2831 1
+ 0 5
= 1 4803
refl 2
law 4805
subst 4804 2 1 4240 4806
subst 4802 1 2 4807 2835
mp 4800 4801 4808
= 3967 1
s 13
+ 6 17
= 1 4812
spec 11 1 200
spec 10 5 4814
refl 4796
law 4816
subst 4813 4796 4811 4815 4817
= 3965 106
refl 9
law 4820
subst 4819 8 13 200 4821
subst 3966 4811 4796 4818 4822
subst 4810 9 4796 4823 3970
intro 4824
gen 4825
mp 4799 4809 4826
gen 4827
mp 16 4795 4828
intro 4829
+ 6 106
s 3948
= 4831 4832
imp 10 4833
all 4834
+ 106 0
= 4836 2830
ind 10
+ 6 0
= 4839 1
subst 4084 1 2829 4754 3172
add0 106
law 4842
subst 4840 106 2830 4841 4843
mp 4837 4838 4844
+ 95 6
= 4846 1
s 7
+ 95 5
s 4849
= 4850 1
s 9
s 3965
= 4853 106
refl 4852
law 4855
subst 4854 9 3948 3973 4856
= 4850 106
refl 4848
law 4859
subst 4858 7 9 200 4860
subst 4851 4852 4832 4857 4861
addS 6 1
law 4863
subst 4847 4848 4832 4862 4864
intro 4865
gen 4866
mp 4835 4845 4867
gen 4868
mp 12 4830 4869
intro 4870
+ 0 106
= 4872 106
imp 3 4873
all 4874
+ 0 0
= 4876 0
ind 3
add0 0
law 4879
mp 4877 4878 4880
+ 0 6
= 4882 1
s 2
s 4803
= 4885 106
refl 4884
law 4887
subst 4886 2 1 200 4888
addS 0 1
law 4890
subst 4883 4884 106 4889 4891
intro 4892
gen 4893
mp 4875 4881 4894
mp 4 4871 4895"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 + (n9 + ((((n3 * n4) + (n2 * n5)) * n6) + (((n2 * n4) + (n3 * n5)) * n7)))) = (n1 + (n8 + ((((n2 * n4) + (n3 * n5)) * n6) + (((n3 * n4) + (n2 * n5)) * n7))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + (n1 + ((n5 * n10) + (n4 * n11)))) = (n9 + (n0 + ((n4 * n10) + (n5 * n11))))) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 + (n9 + ((((n3 * n4) + (n2 * n5)) * n6) + (((n2 * n4) + (n3 * n5)) * n7)))) = (n1 + (n8 + ((((n2 * n4) + (n3 * n5)) * n6) + (((n3 * n4) + (n2 * n5)) * n7))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((n8 + (n1 + ((n5 * n10) + (n4 * n11)))) = (n9 + (n0 + ((n4 * n10) + (n5 * n11)))))))))))))))))) :=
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
