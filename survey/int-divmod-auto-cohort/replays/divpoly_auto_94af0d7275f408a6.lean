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
  peanis_table% "v n11
v n4
v n12
v n7
* 2 3
v n13
v n6
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n10
v n5
* 5 3
* 2 6
+ 13 14
+ 12 15
+ 11 16
= 10 17
v n9
v n0
v n3
* 2 21
v n2
* 5 23
+ 22 24
+ 20 25
+ 19 26
v n8
v n1
* 5 21
* 2 23
+ 30 31
+ 29 32
+ 28 33
= 27 34
+ 12 20
+ 1 29
= 36 37
v n14
* 39 29
v n15
* 41 20
+ 40 42
+ 11 43
+ 5 44
* 41 29
* 39 20
+ 46 47
+ 0 48
+ 2 49
= 45 50
bot
imp 51 52
all 53
imp 54 52
imp 55 52
all 56
imp 57 52
imp 38 58
imp 35 59
imp 18 60
all 61
all 62
all 63
all 64
all 65
all 66
all 67
all 68
all 69
all 70
all 71
all 72
all 73
all 74"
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
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 25 5
imp 85 80
all 86
imp 87 80
s 17
+ 89 1
= 90 6
imp 91 80
all 92
imp 93 80
imp 88 94
all 95
all 96
= 1 0
imp 98 80
s 1
= 5 100
imp 101 80
all 102
imp 103 80
imp 99 104
all 105
imp 88 80
= 8 17
imp 108 80
all 109
imp 110 80
imp 107 111
all 112
all 113
= 8 0
imp 115 98
all 116
all 117
v n3
+ 119 1
= 120 17
imp 121 80
all 122
imp 123 80
* 17 100
* 5 100
= 125 126
imp 127 37
imp 124 128
all 129
all 130
all 131
all 128
all 133
all 134
= 119 17
imp 136 80
* 5 119
* 1 17
+ 138 139
* 1 119
* 5 17
+ 141 142
= 140 143
= 5 1
imp 144 145
imp 137 146
all 147
all 148
all 149
all 150
v n12
v n9
v n13
v n8
+ 119 155
* 154 156
v n14
* 158 1
+ 157 159
+ 153 160
+ 152 161
v n11
v n10
* 158 156
* 154 1
+ 165 166
+ 164 167
+ 163 168
= 162 169
imp 170 80
all 171
imp 172 80
* 158 5
v n15
* 175 1
+ 174 176
+ 164 177
+ 154 178
* 175 5
+ 180 159
+ 163 181
+ 152 182
= 179 183
imp 184 80
all 185
imp 186 80
imp 187 80
v n7
+ 17 189
hyp
spec 188 190 191
* 152 190
v n6
+ 194 119
* 154 195
+ 193 196
+ 155 197
+ 163 198
* 154 190
* 152 195
+ 200 201
+ 153 202
+ 164 203
= 199 204
spec 171 195 191
v n4
* 152 189
* 154 194
+ 208 209
+ 207 210
+ 163 211
* 212 51
v n5
* 154 189
* 152 194
+ 215 216
+ 214 217
+ 164 218
* 219 0
+ 213 220
* 152 119
* 154 17
+ 222 223
+ 1 224
+ 153 225
* 226 0
* 154 119
* 152 17
+ 228 229
+ 5 230
+ 155 231
* 232 51
+ 227 233
+ 221 234
+ 214 1
* 236 51
+ 207 5
* 238 0
+ 237 239
+ 235 240
* 219 51
* 212 0
+ 242 243
* 232 0
* 226 51
+ 245 246
+ 244 247
* 238 51
* 236 0
+ 249 250
+ 248 251
= 241 252
+ 199 252
+ 204 252
= 254 255
+ 189 207
* 158 257
+ 157 258
+ 153 259
+ 152 260
+ 261 1
* 154 257
+ 165 263
+ 164 264
+ 163 265
+ 266 1
= 262 267
= 261 266
imp 268 269
+ 207 153
* 158 271
+ 155 214
* 175 273
+ 272 274
+ 164 275
+ 154 276
+ 277 1
= 278 8
= 277 5
imp 279 280
all 281
spec 40 199 191
spec 282 204 283
spec 270 252 284
mp 256 285 191
intro 286
* 158 155
+ 288 215
+ 194 289
+ 163 290
* 291 51
* 154 155
* 158 189
+ 293 294
+ 214 295
+ 152 296
* 297 0
+ 292 298
* 158 207
+ 300 228
+ 17 301
+ 153 302
* 303 0
* 154 207
* 158 119
+ 305 306
+ 5 307
+ 164 308
* 309 51
+ 304 310
+ 299 311
+ 214 17
* 313 51
+ 194 5
* 315 0
+ 314 316
+ 312 317
+ 261 318
= 319 1
+ 204 241
+ 266 318
= 267 322
* 297 51
* 291 0
+ 324 325
* 309 0
* 303 51
+ 327 328
+ 326 329
* 315 51
* 313 0
+ 331 332
+ 330 333
= 1 334
refl 241
law 336
subst 335 241 252 191 337
refl 255
law 339
subst 323 252 241 338 340
* 17 152
* 17 154
* 119 152
* 119 154
* 194 152
* 194 154
* 189 152
* 189 154
+ 164 163
+ 153 350
+ 155 351
+ 349 352
+ 348 353
+ 347 354
+ 346 355
+ 214 356
+ 207 357
+ 345 358
+ 344 359
+ 343 360
+ 342 361
+ 5 362
+ 1 363
+ 266 334
= 1 365
= 365 1
+ 153 164
+ 349 368
+ 346 369
+ 344 370
+ 343 371
+ 155 163
+ 348 373
+ 347 374
+ 214 375
+ 207 376
+ 345 377
+ 342 378
+ 5 379
+ 1 380
+ 372 381
* 119 158
* 207 154
* 155 158
+ 385 350
+ 349 386
+ 384 387
+ 383 388
* 207 158
* 189 158
* 155 154
+ 153 152
+ 392 393
+ 391 394
+ 194 395
+ 214 396
+ 390 397
+ 345 398
+ 17 399
+ 5 400
+ 389 401
= 402 1
+ 342 360
+ 5 404
+ 1 405
+ 343 406
+ 163 152
+ 164 408
+ 153 409
+ 385 410
+ 392 411
+ 391 412
+ 349 413
+ 194 414
+ 214 415
+ 390 416
+ 384 417
+ 345 418
+ 17 419
+ 5 420
+ 383 421
= 422 1
+ 343 405
+ 1 424
+ 383 420
+ 5 426
= 427 8
= 426 1
+ 343 404
+ 5 430
+ 383 419
+ 17 432
= 433 25
+ 345 1
+ 383 435
+ 383 1
+ 345 437
= 436 438
* 207 175
+ 440 8
+ 440 1
+ 5 442
= 441 443
all 444
spec 34 343 191
spec 445 342 446
spec 439 360 447
refl 431
law 449
subst 434 430 362 448 450
+ 383 25
+ 17 437
= 452 453
spec 445 5 446
spec 454 404 455
subst 429 431 363 451 456
refl 425
law 458
subst 428 424 363 457 459
+ 383 8
+ 5 437
= 461 462
spec 445 1 446
spec 463 405 464
subst 423 425 364 460 465
+ 371 381
+ 343 467
+ 388 401
+ 383 469
= 470 437
= 469 1
+ 342 359
+ 5 473
+ 1 474
+ 344 475
+ 345 417
+ 17 477
+ 5 478
+ 384 479
= 480 1
+ 344 474
+ 1 482
+ 384 478
+ 5 484
= 485 8
= 484 1
+ 344 473
+ 5 488
+ 384 477
+ 17 490
= 491 25
+ 384 435
+ 384 1
+ 345 494
= 493 495
* 214 158
+ 497 8
+ 497 1
+ 5 499
= 498 500
all 501
spec 34 344 191
spec 502 342 503
spec 496 359 504
refl 489
law 506
subst 492 488 404 505 507
+ 384 25
+ 17 494
= 509 510
spec 502 5 503
spec 511 473 512
subst 487 489 405 508 513
refl 483
law 515
subst 486 482 405 514 516
+ 384 8
+ 5 494
= 518 519
spec 502 1 503
spec 520 474 521
subst 481 483 406 517 522
+ 370 381
+ 344 524
+ 387 401
+ 384 526
= 527 494
= 526 1
+ 214 355
+ 207 530
+ 345 531
+ 342 532
+ 5 533
+ 1 534
+ 346 535
+ 194 413
+ 214 537
+ 390 538
+ 345 539
+ 17 540
+ 5 541
+ 349 542
= 543 1
+ 346 534
+ 1 545
+ 349 541
+ 5 547
= 548 8
= 547 1
+ 346 533
+ 5 551
+ 349 540
+ 17 553
= 554 25
= 553 1
+ 346 532
+ 342 557
+ 349 539
+ 345 559
= 560 435
= 559 1
+ 346 531
+ 345 563
+ 349 538
+ 390 565
+ 390 1
= 566 567
= 565 1
+ 346 530
+ 207 570
+ 349 537
+ 214 572
= 573 236
+ 194 1
+ 349 575
+ 349 1
+ 194 577
= 576 578
+ 385 8
+ 385 1
+ 5 581
= 580 582
all 583
spec 34 346 191
spec 584 214 585
spec 579 355 586
refl 571
law 588
subst 574 570 357 587 589
+ 349 236
+ 214 577
= 591 592
spec 584 207 585
spec 593 530 594
subst 569 571 358 590 595
refl 564
law 597
subst 568 563 358 596 598
+ 349 567
+ 390 577
= 600 601
spec 584 345 585
spec 602 531 603
subst 562 564 359 599 604
refl 558
law 606
subst 561 557 359 605 607
+ 349 435
+ 345 577
= 609 610
spec 584 342 585
spec 611 532 612
subst 556 558 473 608 613
refl 552
law 615
subst 555 551 473 614 616
+ 349 25
+ 17 577
= 618 619
spec 584 5 585
spec 620 533 621
subst 550 552 474 617 622
refl 546
law 624
subst 549 545 474 623 625
+ 349 8
+ 5 577
= 627 628
spec 584 1 585
spec 629 534 630
subst 544 546 475 626 631
+ 369 381
+ 346 633
+ 386 401
+ 349 635
= 636 577
= 635 1
+ 348 352
+ 347 639
+ 214 640
+ 207 641
+ 345 642
+ 342 643
+ 5 644
+ 1 645
+ 349 646
+ 392 410
+ 391 648
+ 194 649
+ 214 650
+ 390 651
+ 345 652
+ 17 653
+ 5 654
+ 385 655
= 656 1
+ 349 645
+ 1 658
+ 385 654
+ 5 660
= 661 8
= 660 1
+ 349 644
+ 5 664
+ 385 653
+ 17 666
= 667 25
= 666 1
+ 349 643
+ 342 670
+ 385 652
+ 345 672
= 673 435
= 672 1
+ 349 642
+ 345 676
+ 385 651
+ 390 678
= 679 567
= 678 1
+ 349 641
+ 207 682
+ 385 650
+ 214 684
= 685 236
= 684 1
+ 349 640
+ 214 688
+ 385 649
+ 194 690
= 691 575
= 690 1
+ 349 639
+ 347 694
+ 385 648
+ 391 696
+ 391 1
= 697 698
+ 392 1
+ 385 700
+ 392 581
= 701 702
* 153 175
+ 704 8
+ 704 1
+ 5 706
= 705 707
all 708
spec 34 349 191
spec 709 348 710
spec 703 352 711
refl 695
law 713
subst 699 694 354 712 714
+ 385 698
+ 391 581
= 716 717
spec 709 347 710
spec 718 639 719
subst 693 695 355 715 720
refl 689
law 722
subst 692 688 355 721 723
+ 385 575
+ 194 581
= 725 726
spec 709 214 710
spec 727 640 728
subst 687 689 530 724 729
refl 683
law 731
subst 686 682 530 730 732
+ 385 236
+ 214 581
= 734 735
spec 709 207 710
spec 736 641 737
subst 681 683 531 733 738
refl 677
law 740
subst 680 676 531 739 741
+ 385 567
+ 390 581
= 743 744
spec 709 345 710
spec 745 642 746
subst 675 677 532 742 747
refl 671
law 749
subst 674 670 532 748 750
+ 385 435
+ 345 581
= 752 753
spec 709 342 710
spec 754 643 755
subst 669 671 533 751 756
refl 665
law 758
subst 668 664 533 757 759
+ 385 25
+ 17 581
= 761 762
spec 709 5 710
spec 763 644 764
subst 663 665 534 760 765
refl 659
law 767
subst 662 658 534 766 768
spec 709 1 710
spec 583 645 770
subst 657 659 535 769 771
+ 368 381
+ 349 773
+ 350 401
+ 385 775
= 776 581
= 775 1
+ 155 350
+ 348 779
+ 347 780
+ 214 781
+ 207 782
+ 345 783
+ 342 784
+ 5 785
+ 1 786
+ 153 787
+ 153 408
+ 392 789
+ 391 790
+ 194 791
+ 214 792
+ 390 793
+ 345 794
+ 17 795
+ 5 796
+ 164 797
= 798 1
+ 153 786
+ 1 800
+ 164 796
+ 5 802
= 803 8
= 802 1
+ 153 785
+ 5 806
+ 164 795
+ 17 808
= 809 25
= 808 1
+ 153 784
+ 342 812
+ 164 794
+ 345 814
= 815 435
= 814 1
+ 153 783
+ 345 818
+ 164 793
+ 390 820
= 821 567
= 820 1
+ 153 782
+ 207 824
+ 164 792
+ 214 826
= 827 236
= 826 1
+ 153 781
+ 214 830
+ 164 791
+ 194 832
= 833 575
= 832 1
+ 153 780
+ 347 836
+ 164 790
+ 391 838
= 839 698
= 838 1
+ 153 779
+ 348 842
+ 164 789
+ 392 844
= 845 700
+ 153 1
+ 164 847
+ 164 1
+ 153 849
= 848 850
+ 163 8
+ 163 1
+ 5 853
= 852 854
all 855
spec 34 153 191
spec 856 155 857
spec 851 350 858
refl 843
law 860
subst 846 842 352 859 861
+ 164 700
+ 392 849
= 863 864
spec 856 348 857
spec 865 779 866
subst 841 843 639 862 867
refl 837
law 869
subst 840 836 639 868 870
+ 164 698
+ 391 849
= 872 873
spec 856 347 857
spec 874 780 875
subst 835 837 640 871 876
refl 831
law 878
subst 834 830 640 877 879
+ 164 575
+ 194 849
= 881 882
spec 856 214 857
spec 883 781 884
subst 829 831 641 880 885
refl 825
law 887
subst 828 824 641 886 888
+ 164 236
+ 214 849
= 890 891
spec 856 207 857
spec 892 782 893
subst 823 825 642 889 894
refl 819
law 896
subst 822 818 642 895 897
+ 164 567
+ 390 849
= 899 900
spec 856 345 857
spec 901 783 902
subst 817 819 643 898 903
refl 813
law 905
subst 816 812 643 904 906
+ 164 435
+ 345 849
= 908 909
spec 856 342 857
spec 910 784 911
subst 811 813 644 907 912
refl 807
law 914
subst 810 806 644 913 915
+ 164 25
+ 17 849
= 917 918
spec 856 5 857
spec 919 785 920
subst 805 807 645 916 921
refl 801
law 923
subst 804 800 645 922 924
+ 164 8
+ 5 849
= 926 927
spec 856 1 857
spec 928 786 929
subst 799 801 646 925 930
+ 164 381
+ 153 932
+ 163 401
+ 164 934
= 935 849
= 934 1
+ 164 380
+ 1 938
+ 163 400
+ 5 940
= 941 8
= 940 1
+ 164 379
+ 5 944
+ 163 399
+ 17 946
= 947 25
= 946 1
+ 164 378
+ 342 950
+ 163 398
+ 345 952
= 953 435
= 952 1
+ 164 377
+ 345 956
+ 163 397
+ 390 958
= 959 567
= 958 1
+ 164 376
+ 207 962
+ 163 396
+ 214 964
= 965 236
= 964 1
+ 164 375
+ 214 968
+ 163 395
+ 194 970
= 971 575
= 970 1
+ 164 374
+ 347 974
+ 163 394
+ 391 976
= 977 698
= 976 1
+ 164 373
+ 348 980
+ 163 393
+ 392 982
= 983 700
+ 163 847
+ 153 853
= 985 986
+ 152 8
+ 152 1
+ 5 989
= 988 990
all 991
spec 34 164 191
spec 992 155 993
spec 987 163 994
refl 981
law 996
subst 984 980 779 995 997
+ 163 700
+ 392 853
= 999 1000
spec 992 348 993
spec 1001 373 1002
subst 979 981 780 998 1003
refl 975
law 1005
subst 978 974 780 1004 1006
+ 163 698
+ 391 853
= 1008 1009
spec 992 347 993
spec 1010 374 1011
subst 973 975 781 1007 1012
refl 969
law 1014
subst 972 968 781 1013 1015
+ 163 575
+ 194 853
= 1017 1018
spec 992 214 993
spec 1019 375 1020
subst 967 969 782 1016 1021
refl 963
law 1023
subst 966 962 782 1022 1024
+ 163 236
+ 214 853
= 1026 1027
spec 992 207 993
spec 1028 376 1029
subst 961 963 783 1025 1030
refl 957
law 1032
subst 960 956 783 1031 1033
+ 163 567
+ 390 853
= 1035 1036
spec 992 345 993
spec 1037 377 1038
subst 955 957 784 1034 1039
refl 951
law 1041
subst 954 950 784 1040 1042
+ 163 435
+ 345 853
= 1044 1045
spec 992 342 993
spec 1046 378 1047
subst 949 951 785 1043 1048
refl 945
law 1050
subst 948 944 785 1049 1051
+ 163 25
+ 17 853
= 1053 1054
spec 992 5 993
spec 1055 379 1056
subst 943 945 786 1052 1057
refl 939
law 1059
subst 942 938 786 1058 1060
spec 992 1 993
spec 855 380 1062
subst 937 939 787 1061 1063
refl 933
law 1065
subst 936 932 787 1064 1066
+ 350 1
+ 164 853
= 1068 1069
+ 163 5
+ 1071 1
= 1072 852
all 1073
spec 23 153 191
spec 1074 164 1075
spec 1070 381 1076
subst 778 933 788 1067 1077
subst 778 788 646 931 1078
refl 774
law 1080
subst 777 773 646 1079 1081
+ 386 1
+ 385 1068
= 1083 1084
+ 704 5
+ 1086 1
= 1087 705
all 1088
spec 23 349 191
spec 1089 368 1090
spec 1085 381 1091
subst 638 774 647 1082 1092
subst 638 647 535 772 1093
refl 634
law 1095
subst 637 633 535 1094 1096
+ 387 1
+ 349 1083
= 1098 1099
+ 385 5
+ 1101 1
= 1102 580
all 1103
spec 23 346 191
spec 1104 369 1105
spec 1100 381 1106
subst 529 634 536 1097 1107
subst 529 536 475 632 1108
refl 525
law 1110
subst 528 524 475 1109 1111
+ 388 1
+ 384 1098
= 1113 1114
+ 497 5
+ 1116 1
= 1117 498
all 1118
spec 23 344 191
spec 1119 370 1120
spec 1115 381 1121
subst 472 525 476 1112 1122
subst 472 476 406 523 1123
refl 468
law 1125
subst 471 467 406 1124 1126
+ 389 1
+ 383 1113
= 1128 1129
+ 440 5
+ 1131 1
= 1132 441
all 1133
spec 23 343 191
spec 1134 371 1135
spec 1130 381 1136
subst 403 468 407 1127 1137
subst 403 407 364 466 1138
+ 372 241
+ 389 334
= 1141 1128
= 334 1
+ 207 375
+ 345 1144
+ 342 1145
+ 5 1146
+ 1 214
+ 1147 1148
+ 214 395
+ 390 1150
+ 345 1151
+ 17 1152
+ 5 194
+ 1153 1154
= 1155 1
+ 1 379
+ 5 1157
+ 119 8
+ 5 120
= 1159 1160
all 1161
spec 34 5 191
spec 1162 1 1163
spec 32 379 1164
+ 1146 1148
+ 5 1166
+ 1152 1154
+ 17 1168
= 1169 25
= 1168 1
+ 1 378
+ 342 1172
+ 345 8
+ 5 435
= 1174 1175
+ 390 8
+ 5 567
= 1177 1178
all 1179
spec 34 342 191
spec 1180 1 1181
spec 1176 378 1182
+ 1145 1148
+ 342 1184
+ 1151 1154
+ 345 1186
= 1187 435
= 1186 1
+ 1 377
+ 345 1190
* 214 175
+ 1192 8
+ 1192 1
+ 5 1194
= 1193 1195
all 1196
spec 34 345 191
spec 1197 1 1198
spec 1179 377 1199
+ 1144 1148
+ 345 1201
+ 1150 1154
+ 390 1203
= 1204 567
= 1203 1
+ 1 376
+ 207 1207
+ 214 8
+ 5 236
= 1209 1210
+ 194 8
+ 5 575
= 1212 1213
all 1214
spec 34 207 191
spec 1215 1 1216
spec 1211 376 1217
+ 375 1148
+ 207 1219
+ 395 1154
+ 214 1221
= 1222 236
= 1221 1
+ 214 374
+ 1 1225
+ 347 1226
+ 194 394
+ 5 1228
+ 391 1229
= 1230 1
+ 347 1225
+ 1 1232
+ 391 1228
+ 5 1234
= 1235 8
+ 391 575
+ 194 698
= 1237 1238
* 155 175
+ 1240 8
+ 1240 1
+ 5 1242
= 1241 1243
all 1244
spec 34 347 191
spec 1245 214 1246
spec 1239 374 1247
refl 1233
law 1249
subst 1236 1232 376 1248 1250
+ 391 8
+ 5 698
= 1252 1253
spec 1245 1 1246
spec 1254 1225 1255
subst 1231 1233 1207 1251 1256
+ 374 1148
+ 347 1258
+ 394 1154
+ 391 1260
= 1261 698
= 1260 1
+ 214 373
+ 1 1264
+ 348 1265
+ 194 393
+ 5 1267
+ 392 1268
= 1269 1
+ 348 1264
+ 1 1271
+ 392 1267
+ 5 1273
= 1274 8
+ 392 575
+ 194 700
= 1276 1277
* 153 158
+ 1279 8
+ 1279 1
+ 5 1281
= 1280 1282
all 1283
spec 34 348 191
spec 1284 214 1285
spec 1278 373 1286
refl 1272
law 1288
subst 1275 1271 1225 1287 1289
+ 392 8
+ 5 700
= 1291 1292
spec 1284 1 1285
spec 1293 1264 1294
subst 1270 1272 1226 1290 1295
+ 373 1148
+ 348 1297
+ 393 1154
+ 392 1299
= 1300 700
= 1299 1
+ 214 163
+ 1 1303
+ 155 1304
+ 194 152
+ 5 1306
+ 153 1307
= 1308 1
+ 155 1303
+ 1 1310
+ 153 1306
+ 5 1312
= 1313 8
+ 153 575
+ 194 847
= 1315 1316
all 928
spec 34 155 191
spec 1318 214 1319
spec 1317 163 1320
refl 1311
law 1322
subst 1314 1310 1264 1321 1323
+ 153 8
+ 5 847
= 1325 1326
spec 1318 1 1319
spec 1327 1303 1328
subst 1309 1311 1265 1324 1329
+ 163 1148
+ 155 1331
+ 152 1154
+ 153 1333
= 1334 847
= 1333 1
+ 163 214
+ 1 1337
+ 152 194
+ 5 1339
= 1340 8
+ 1 152
= 989 1342
spec 15 163 191
spec 1343 214 1344
refl 1338
law 1346
subst 1341 1337 1303 1345 1347
+ 154 8
+ 154 1
+ 5 1350
= 1349 1351
all 1352
spec 34 163 191
spec 1353 1 1354
spec 991 214 1355
subst 1336 1338 1304 1348 1356
refl 1332
law 1358
subst 1335 1331 1304 1357 1359
+ 393 1
+ 153 989
= 1361 1362
+ 164 5
+ 1364 1
= 1365 926
all 1366
spec 23 155 191
spec 1367 163 1368
spec 1363 1148 1369
subst 1302 1332 1305 1360 1370
subst 1302 1305 1265 1330 1371
refl 1298
law 1373
subst 1301 1297 1265 1372 1374
+ 394 1
+ 392 1361
= 1376 1377
+ 1279 5
+ 1379 1
= 1380 1280
all 1381
spec 23 348 191
spec 1382 373 1383
spec 1378 1148 1384
subst 1263 1298 1266 1375 1385
subst 1263 1266 1226 1296 1386
refl 1259
law 1388
subst 1262 1258 1226 1387 1389
+ 395 1
+ 391 1376
= 1391 1392
+ 1240 5
+ 1394 1
= 1395 1241
all 1396
spec 23 347 191
spec 1397 374 1398
spec 1393 1148 1399
subst 1224 1259 1227 1390 1400
subst 1224 1227 1207 1257 1401
refl 1220
law 1403
subst 1223 1219 1207 1402 1404
+ 1150 1
+ 214 1391
= 1406 1407
+ 315 1
= 1409 1212
all 1410
spec 23 207 191
spec 1411 375 1412
spec 1408 1148 1413
subst 1206 1220 1208 1405 1414
subst 1206 1208 1190 1218 1415
refl 1202
law 1417
subst 1205 1201 1190 1416 1418
+ 1151 1
+ 390 1406
= 1420 1421
+ 1192 5
+ 1423 1
= 1424 1193
all 1425
spec 23 345 191
spec 1426 1144 1427
spec 1422 1148 1428
subst 1189 1202 1191 1419 1429
subst 1189 1191 1172 1200 1430
refl 1185
law 1432
subst 1188 1184 1172 1431 1433
+ 1152 1
+ 345 1420
= 1435 1436
+ 390 5
+ 1438 1
= 1439 1177
all 1440
spec 23 342 191
spec 1441 1145 1442
spec 1437 1148 1443
subst 1171 1185 1173 1434 1444
subst 1171 1173 1157 1183 1445
refl 1167
law 1447
subst 1170 1166 1157 1446 1448
+ 1153 1
+ 17 1435
= 1450 1451
+ 119 5
+ 1453 1
= 1454 1159
all 1455
spec 23 5 191
spec 1456 1146 1457
spec 1452 1148 1458
subst 1156 1167 1158 1449 1459
subst 1156 1158 381 1165 1460
+ 1147 240
+ 1153 333
= 1463 1450
= 333 1
+ 1148 0
add0 1148
law 1467
+ 1148 239
+ 1154 332
+ 1154 1
= 1470 1471
= 332 1
+ 5 207
* 1474 0
mul0 1474
law 1476
* 1 0
= 332 1478
= 236 1148
spec 15 207 191
spec 1480 5 1481
refl 239
law 1483
subst 1479 238 1474 1482 1484
subst 1473 1475 0 1477 1485
refl 1469
law 1487
subst 1472 239 0 1486 1488
+ 1 332
= 333 1490
= 331 1
* 1148 51
* 1154 51
= 1494 1
* 214 51
+ 52 1496
* 5 51
* 194 51
+ 1498 1499
= 1500 1
+ 1 1496
+ 5 1499
= 1503 8
spec 53 214 191
refl 1502
law 1506
subst 1504 1496 214 1505 1507
+ 1 1499
= 1500 1509
spec 53 1 191
refl 1497
law 1512
subst 1510 52 1 1511 1513
subst 1501 1502 1148 1508 1514
* 1154 1
* 194 1
+ 56 1517
= 1516 1518
spec 77 1 191
spec 76 214 1520
spec 1519 51 1521
subst 1495 1497 1148 1515 1522
= 331 52
+ 1 194
= 575 1525
spec 15 214 191
spec 1526 1 1527
refl 237
law 1529
subst 1524 236 1148 1528 1530
subst 1492 1493 1148 1523 1531
refl 240
law 1533
subst 1491 237 1148 1532 1534
subst 1465 1469 1466 1489 1535
subst 1465 1466 1148 1468 1536
refl 1462
law 1538
subst 1464 240 1148 1537 1539
+ 1 333
= 334 1541
= 330 1
+ 348 163
+ 347 1544
+ 207 1545
+ 345 155
+ 342 1547
+ 5 1548
+ 1546 1549
+ 392 152
+ 391 1551
+ 214 1552
+ 390 153
+ 345 1554
+ 17 1555
+ 1553 1556
= 1557 1
+ 345 375
+ 342 1559
+ 5 1560
+ 207 1561
+ 390 395
+ 345 1563
+ 17 1564
+ 214 1565
= 1566 1
+ 207 1560
+ 5 1568
+ 214 1564
+ 17 1570
= 1571 25
= 1570 1
+ 207 1559
+ 342 1574
+ 214 1563
+ 345 1576
= 1577 435
+ 214 567
+ 390 236
= 1579 1580
spec 1215 345 1216
spec 1581 375 1582
refl 1575
law 1584
subst 1578 1574 1145 1583 1585
+ 214 435
+ 345 236
= 1587 1588
spec 1215 342 1216
spec 1589 1559 1590
subst 1573 1575 1146 1586 1591
refl 1569
law 1593
subst 1572 1568 1146 1592 1594
+ 214 25
+ 17 236
= 1596 1597
spec 1215 5 1216
spec 1598 1560 1599
subst 1567 1569 1147 1595 1600
+ 1545 1549
+ 207 1602
+ 1552 1556
+ 214 1604
= 1605 236
= 1604 1
+ 345 374
+ 342 1608
+ 5 1609
+ 347 1610
+ 390 394
+ 345 1612
+ 17 1613
+ 391 1614
= 1615 1
+ 347 1609
+ 5 1617
+ 391 1613
+ 17 1619
= 1620 25
= 1619 1
+ 347 1608
+ 342 1623
+ 391 1612
+ 345 1625
= 1626 435
+ 391 567
+ 390 698
= 1628 1629
spec 1245 345 1246
spec 1630 374 1631
refl 1624
law 1633
subst 1627 1623 1559 1632 1634
+ 391 435
+ 345 698
= 1636 1637
spec 1245 342 1246
spec 1638 1608 1639
subst 1622 1624 1560 1635 1640
refl 1618
law 1642
subst 1621 1617 1560 1641 1643
+ 391 25
+ 17 698
= 1645 1646
spec 1245 5 1246
spec 1647 1609 1648
subst 1616 1618 1561 1644 1649
+ 1544 1549
+ 347 1651
+ 1551 1556
+ 391 1653
= 1654 698
= 1653 1
+ 345 373
+ 342 1657
+ 5 1658
+ 348 1659
+ 390 393
+ 345 1661
+ 17 1662
+ 392 1663
= 1664 1
+ 348 1658
+ 5 1666
+ 392 1662
+ 17 1668
= 1669 25
= 1668 1
+ 348 1657
+ 342 1672
+ 392 1661
+ 345 1674
= 1675 435
+ 392 567
+ 390 700
= 1677 1678
spec 1284 345 1285
spec 1679 373 1680
refl 1673
law 1682
subst 1676 1672 1608 1681 1683
+ 392 435
+ 345 700
= 1685 1686
spec 1284 342 1285
spec 1687 1657 1688
subst 1671 1673 1609 1684 1689
refl 1667
law 1691
subst 1670 1666 1609 1690 1692
+ 392 25
+ 17 700
= 1694 1695
spec 1284 5 1285
spec 1696 1658 1697
subst 1665 1667 1610 1693 1698
+ 163 1549
+ 348 1700
+ 152 1556
+ 392 1702
= 1703 700
= 1702 1
+ 163 1548
+ 5 1706
+ 152 1555
+ 17 1708
= 1709 25
= 1708 1
+ 163 1547
+ 342 1712
+ 152 1554
+ 345 1714
= 1715 435
= 1714 1
+ 163 155
+ 345 1718
+ 152 153
+ 390 1720
= 1721 567
spec 1343 155 1344
refl 1719
law 1724
subst 1722 1718 373 1723 1725
+ 152 567
+ 390 989
= 1727 1728
spec 1353 345 1354
spec 1729 155 1730
subst 1717 1719 1657 1726 1731
refl 1713
law 1733
subst 1716 1712 1657 1732 1734
+ 152 435
+ 345 989
= 1736 1737
spec 1353 342 1354
spec 1738 1547 1739
subst 1711 1713 1658 1735 1740
refl 1707
law 1742
subst 1710 1706 1658 1741 1743
+ 152 25
+ 17 989
= 1745 1746
spec 1353 5 1354
spec 1747 1548 1748
subst 1705 1707 1659 1744 1749
refl 1701
law 1751
subst 1704 1700 1659 1750 1752
+ 1551 1
+ 392 989
= 1754 1755
spec 1382 163 1383
spec 1756 1549 1757
subst 1656 1701 1660 1753 1758
subst 1656 1660 1610 1699 1759
refl 1652
law 1761
subst 1655 1651 1610 1760 1762
+ 1552 1
+ 391 1754
= 1764 1765
spec 1397 1544 1398
spec 1766 1549 1767
subst 1607 1652 1611 1763 1768
subst 1607 1611 1561 1650 1769
refl 1603
law 1771
subst 1606 1602 1561 1770 1772
+ 1553 1
+ 214 1764
= 1774 1775
spec 1411 1545 1412
spec 1776 1549 1777
subst 1558 1603 1562 1773 1778
subst 1558 1562 1147 1601 1779
+ 1546 234
+ 1553 329
= 1782 1774
= 329 1
+ 0 1549
spec 3 1549 191
+ 0 233
+ 0 328
= 1788 2
= 328 1
* 1549 51
* 1556 51
= 1792 1
* 1548 51
+ 1498 1794
* 17 51
* 1555 51
+ 1796 1797
= 1798 1
+ 5 1794
+ 17 1797
= 1801 25
= 1797 1
* 342 51
* 1547 51
+ 1804 1805
* 345 51
* 1554 51
+ 1807 1808
= 1809 1
+ 342 1805
+ 345 1808
= 1812 435
= 1808 1
* 155 51
+ 1807 1815
* 390 51
* 153 51
+ 1817 1818
= 1819 1
+ 345 1815
+ 390 1818
= 1822 567
spec 53 155 191
refl 1821
law 1825
subst 1823 1815 155 1824 1826
+ 1 1818
= 1819 1828
spec 53 345 191
refl 1816
law 1831
subst 1829 1807 345 1830 1832
subst 1820 1821 1547 1827 1833
* 1554 1
* 390 1
* 153 1
+ 1836 1837
= 1835 1838
* 1423 1
* 1192 1
+ 1841 56
= 1840 1842
all 1843
spec 77 345 191
spec 1844 155 1845
spec 1839 51 1846
subst 1814 1816 1547 1834 1847
refl 1811
law 1849
subst 1813 1805 1547 1848 1850
+ 1 1808
= 1809 1852
spec 53 342 191
refl 1806
law 1855
subst 1853 1804 342 1854 1856
subst 1810 1811 1548 1851 1857
* 1555 1
* 345 1
+ 1860 1835
= 1859 1861
* 1438 1
+ 1836 56
= 1863 1864
all 1865
spec 77 342 191
spec 1866 1547 1867
spec 1862 51 1868
subst 1803 1806 1548 1858 1869
refl 1800
law 1871
subst 1802 1794 1548 1870 1872
+ 1 1797
= 1798 1874
spec 53 5 191
refl 1795
law 1877
subst 1875 1498 5 1876 1878
subst 1799 1800 1549 1873 1879
* 1556 1
+ 67 1859
= 1881 1882
* 1453 1
* 119 1
+ 1885 56
= 1884 1886
all 1887
spec 77 5 191
spec 1888 1548 1889
spec 1883 51 1890
subst 1793 1795 1549 1880 1891
= 328 52
= 303 1
+ 342 345
+ 5 1895
+ 155 1896
+ 345 390
+ 17 1898
+ 153 1899
= 1900 1
+ 155 1895
+ 5 1902
+ 153 1898
+ 17 1904
= 1905 25
= 1904 1
+ 155 345
+ 342 1908
+ 153 390
+ 345 1910
= 1911 435
+ 1 153
= 847 1913
spec 15 155 191
spec 1914 345 1915
refl 1909
law 1917
subst 1912 1908 1547 1916 1918
+ 153 435
+ 345 847
= 1920 1921
spec 1318 342 1319
spec 1922 345 1923
subst 1907 1909 1548 1919 1924
refl 1903
law 1926
subst 1906 1902 1548 1925 1927
+ 153 25
+ 17 847
= 1929 1930
spec 1318 5 1319
spec 1931 1895 1932
subst 1901 1903 1549 1928 1933
= 303 847
= 302 25
= 301 1
+ 345 342
+ 1 390
= 567 1939
spec 15 345 191
spec 1940 342 1941
+ 345 229
+ 390 228
= 1944 567
* 1 154
= 166 1946
spec 63 152 191
spec 1947 17 1948
refl 1943
law 1950
subst 1945 229 342 1949 1951
+ 1 228
= 301 1953
* 1 158
= 159 1955
spec 63 154 191
spec 1956 119 1957
refl 230
law 1959
subst 1954 228 345 1958 1960
subst 1937 1943 1938 1952 1961
subst 1937 1938 1895 1942 1962
refl 231
law 1964
subst 1936 230 1895 1963 1965
refl 232
law 1967
subst 1935 231 1896 1966 1968
subst 1894 1897 1549 1934 1969
refl 233
law 1971
subst 1893 232 1549 1970 1972
subst 1790 1791 1549 1892 1973
refl 1787
law 1975
subst 1789 233 1549 1974 1976
+ 1 328
= 329 1978
= 327 1
+ 344 153
+ 343 1981
+ 1 1982
* 1983 0
mul0 1983
law 1985
= 327 1478
= 309 1
+ 343 344
+ 1 1989
+ 153 1990
+ 383 384
+ 5 1992
+ 164 1993
= 1994 1
+ 153 1989
+ 1 1996
+ 164 1992
+ 5 1998
= 1999 8
= 1998 1
+ 153 344
+ 343 2002
+ 164 384
+ 383 2004
= 2005 437
+ 1 164
= 849 2007
spec 15 153 191
spec 2008 344 2009
refl 2003
law 2011
subst 2006 2002 1981 2010 2012
+ 164 437
+ 383 849
= 2014 2015
spec 856 343 857
spec 2016 344 2017
subst 2001 2003 1982 2013 2018
refl 1997
law 2020
subst 2000 1996 1982 2019 2021
spec 928 1989 929
subst 1995 1997 1983 2022 2023
= 309 849
= 308 8
= 307 1
+ 344 343
+ 1 384
= 494 2029
spec 15 344 191
spec 2030 343 2031
+ 344 223
+ 384 306
= 2034 494
spec 1956 17 1957
refl 2033
law 2037
subst 2035 223 343 2036 2038
+ 1 306
= 307 2040
spec 1947 119 1948
refl 224
law 2043
subst 2041 222 344 2042 2044
subst 2027 2033 2028 2039 2045
subst 2027 2028 1989 2032 2046
refl 225
law 2048
subst 2026 224 1989 2047 2049
refl 226
law 2051
subst 2025 225 1990 2050 2052
subst 1988 1991 1983 2024 2053
refl 227
law 2055
subst 1987 226 1983 2054 2056
subst 1980 1984 0 1986 2057
refl 234
law 2059
subst 1979 227 0 2058 2060
subst 1784 1787 1785 1977 2061
subst 1784 1785 1549 1786 2062
refl 1781
law 2064
subst 1783 234 1549 2063 2065
+ 1 329
= 330 2067
= 326 1
+ 1546 0
add0 1546
law 2071
+ 1546 220
+ 1553 325
= 2074 1774
= 325 1
+ 349 164
+ 346 2077
+ 214 2078
* 2079 0
mul0 2079
law 2081
= 325 1478
= 291 1
+ 346 349
+ 214 2085
+ 164 2086
+ 349 385
+ 194 2088
+ 163 2089
= 2090 1
+ 164 2085
+ 214 2092
+ 163 2088
+ 194 2094
= 2095 575
= 2094 1
+ 164 349
+ 346 2098
+ 163 385
+ 349 2100
= 2101 577
+ 1 163
= 853 2103
spec 15 164 191
spec 2104 349 2105
refl 2099
law 2107
subst 2102 2098 2077 2106 2108
+ 163 577
+ 349 853
= 2110 2111
spec 992 346 993
spec 2112 349 2113
subst 2097 2099 2078 2109 2114
refl 2093
law 2116
subst 2096 2092 2078 2115 2117
spec 1019 2085 1020
subst 2091 2093 2079 2118 2119
= 291 853
= 290 575
= 289 1
+ 349 346
+ 1 385
= 581 2125
spec 15 349 191
spec 2126 346 2127
+ 349 216
+ 385 215
= 2130 581
spec 1947 194 1948
refl 2129
law 2133
subst 2131 216 346 2132 2134
+ 1 215
= 289 2136
spec 1956 189 1957
refl 217
law 2139
subst 2137 215 349 2138 2140
subst 2123 2129 2124 2135 2141
subst 2123 2124 2085 2128 2142
refl 218
law 2144
subst 2122 217 2085 2143 2145
refl 219
law 2147
subst 2121 218 2086 2146 2148
subst 2084 2087 2079 2120 2149
refl 220
law 2151
subst 2083 219 2079 2150 2152
subst 2076 2080 0 2082 2153
refl 2073
law 2155
subst 2075 220 0 2154 2156
+ 1 325
= 326 2158
= 324 1
* 1546 51
* 1553 51
= 2162 1
* 207 51
* 1545 51
+ 2164 2165
* 1552 51
+ 1496 2167
= 2168 1
+ 207 2165
+ 214 2167
= 2171 236
= 2167 1
* 347 51
* 1544 51
+ 2174 2175
* 391 51
* 1551 51
+ 2177 2178
= 2179 1
+ 347 2175
+ 391 2178
= 2182 698
= 2178 1
* 348 51
* 163 51
+ 2185 2186
* 392 51
* 152 51
+ 2188 2189
= 2190 1
+ 348 2186
+ 392 2189
= 2193 700
spec 53 163 191
refl 2192
law 2196
subst 2194 2186 163 2195 2197
+ 1 2189
= 2190 2199
spec 53 348 191
refl 2187
law 2202
subst 2200 2185 348 2201 2203
subst 2191 2192 1544 2198 2204
* 1551 1
* 392 1
* 152 1
+ 2207 2208
= 2206 2209
* 1379 1
* 1279 1
+ 2212 56
= 2211 2213
all 2214
spec 77 348 191
spec 2215 163 2216
spec 2210 51 2217
subst 2184 2187 1544 2205 2218
refl 2181
law 2220
subst 2183 2175 1544 2219 2221
+ 1 2178
= 2179 2223
spec 53 347 191
refl 2176
law 2226
subst 2224 2174 347 2225 2227
subst 2180 2181 1545 2222 2228
* 1552 1
* 391 1
+ 2231 2206
= 2230 2232
* 1394 1
* 1240 1
+ 2235 56
= 2234 2236
all 2237
spec 77 347 191
spec 2238 1544 2239
spec 2233 51 2240
subst 2173 2176 1545 2229 2241
refl 2170
law 2243
subst 2172 2165 1545 2242 2244
+ 1 2167
= 2168 2246
spec 53 207 191
refl 2166
law 2249
subst 2247 2164 207 2248 2250
subst 2169 2170 1546 2245 2251
* 1553 1
* 214 1
+ 2254 2230
= 2253 2255
* 315 1
+ 1517 56
= 2257 2258
all 2259
spec 77 207 191
spec 2260 1545 2261
spec 2256 51 2262
subst 2163 2166 1546 2252 2263
= 324 52
= 297 1
+ 347 348
+ 207 2267
+ 163 2268
+ 391 392
+ 214 2270
+ 152 2271
= 2272 1
+ 163 2267
+ 207 2274
+ 152 2270
+ 214 2276
= 2277 236
= 2276 1
+ 163 348
+ 347 2280
+ 152 392
+ 391 2282
= 2283 698
spec 1343 348 1344
refl 2281
law 2286
subst 2284 2280 1544 2285 2287
+ 152 698
+ 391 989
= 2289 2290
spec 1353 347 1354
spec 2291 348 2292
subst 2279 2281 1545 2288 2293
refl 2275
law 2295
subst 2278 2274 1545 2294 2296
+ 152 236
+ 214 989
= 2298 2299
spec 1353 207 1354
spec 2300 2267 2301
subst 2273 2275 1546 2297 2302
= 297 989
= 296 236
= 295 1
+ 348 347
+ 1 392
= 700 2308
spec 15 348 191
spec 2309 347 2310
+ 348 209
+ 392 294
= 2313 700
spec 1956 194 1957
refl 2312
law 2316
subst 2314 209 347 2315 2317
+ 1 294
= 295 2319
spec 1947 189 1948
refl 210
law 2322
subst 2320 208 348 2321 2323
subst 2306 2312 2307 2318 2324
subst 2306 2307 2267 2311 2325
refl 211
law 2327
subst 2305 210 2267 2326 2328
refl 212
law 2330
subst 2304 211 2268 2329 2331
subst 2266 2269 1546 2303 2332
refl 213
law 2334
subst 2265 212 1546 2333 2335
subst 2160 2161 1546 2264 2336
refl 221
law 2338
subst 2159 213 1546 2337 2339
subst 2069 2073 2070 2157 2340
subst 2069 2070 1546 2072 2341
refl 235
law 2343
subst 2068 221 1546 2342 2344
subst 1543 1781 1550 2066 2345
subst 1543 1550 1147 1780 2346
subst 1542 235 1147 2347 337
subst 1143 1462 1149 1540 2348
subst 1143 1149 381 1461 2349
refl 1140
law 2351
subst 1142 241 381 2350 2352
+ 1 334
= 365 2354
= 266 1
+ 349 153
+ 346 2357
+ 344 2358
+ 343 2359
+ 164 2360
+ 385 164
+ 349 2362
+ 384 2363
+ 383 2364
+ 163 2365
= 2366 1
+ 164 2359
+ 343 2368
+ 163 2364
+ 383 2370
= 2371 437
= 2370 1
+ 164 2358
+ 344 2374
+ 163 2363
+ 384 2376
= 2377 494
= 2376 1
+ 164 2357
+ 346 2380
+ 163 2362
+ 349 2382
= 2383 577
= 2382 1
+ 164 153
+ 349 2386
+ 163 164
+ 385 2388
= 2389 581
spec 2104 153 2105
refl 2387
law 2392
subst 2390 2386 368 2391 2393
+ 163 581
+ 385 853
= 2395 2396
spec 992 349 993
spec 2397 153 2398
subst 2385 2387 369 2394 2399
refl 2381
law 2401
subst 2384 2380 369 2400 2402
spec 2112 2357 2113
subst 2379 2381 370 2403 2404
refl 2375
law 2406
subst 2378 2374 370 2405 2407
+ 163 494
+ 384 853
= 2409 2410
spec 992 344 993
spec 2411 2358 2412
subst 2373 2375 371 2408 2413
refl 2369
law 2415
subst 2372 2368 371 2414 2416
+ 163 437
+ 383 853
= 2418 2419
spec 992 343 993
spec 2420 2359 2421
subst 2367 2369 372 2417 2422
= 266 853
= 265 1
+ 344 2085
+ 343 2426
+ 153 2427
+ 384 2088
+ 383 2429
+ 164 2430
= 2431 1
+ 153 2426
+ 343 2433
+ 164 2429
+ 383 2435
= 2436 437
= 2435 1
+ 153 2085
+ 344 2439
+ 164 2088
+ 384 2441
= 2442 494
= 2441 1
+ 153 349
+ 346 2445
+ 164 385
+ 349 2447
= 2448 577
spec 2008 349 2009
refl 2446
law 2451
subst 2449 2445 2357 2450 2452
+ 164 577
+ 349 849
= 2454 2455
spec 856 346 857
spec 2456 349 2457
subst 2444 2446 2358 2453 2458
refl 2440
law 2460
subst 2443 2439 2358 2459 2461
+ 164 494
+ 384 849
= 2463 2464
spec 856 344 857
spec 2465 2085 2466
subst 2438 2440 2359 2462 2467
refl 2434
law 2469
subst 2437 2433 2359 2468 2470
spec 2016 2426 2017
subst 2432 2434 2360 2471 2472
= 265 849
= 264 1
+ 343 349
+ 344 346
+ 2476 2477
+ 383 385
+ 384 349
+ 2479 2480
= 2481 1
+ 349 2477
+ 343 2483
+ 385 2480
+ 383 2485
= 2486 437
= 2485 1
+ 344 2124
+ 385 349
+ 384 2490
= 2491 494
refl 2489
law 2493
subst 2492 2124 2085 2128 2494
+ 385 494
+ 384 581
= 2496 2497
spec 709 344 710
spec 2498 346 2499
subst 2488 2489 2426 2495 2500
refl 2484
law 2502
subst 2487 2483 2426 2501 2503
+ 2479 1
+ 383 581
= 2505 2506
spec 1134 349 1135
spec 2507 2477 2508
subst 2482 2484 2427 2504 2509
+ 2476 201
+ 2479 263
= 2512 2505
= 263 1
+ 119 194
* 152 2515
+ 207 189
* 154 2517
= 2518 1
+ 222 216
+ 305 215
= 2521 1
+ 344 216
+ 384 215
= 2524 494
refl 2523
law 2526
subst 2525 216 346 2132 2527
= 2521 2136
refl 2520
law 2530
subst 2529 222 344 2042 2531
subst 2522 2523 2477 2528 2532
+ 207 1
* 154 2534
+ 305 166
= 2535 2536
* 158 8
+ 174 159
= 2538 2539
all 2540
spec 71 152 191
spec 2541 119 2542
spec 2537 194 2543
subst 2519 2520 2477 2533 2544
= 263 166
+ 189 1
+ 1 189
= 2547 2548
spec 15 194 191
spec 2549 119 2550
refl 201
law 2552
subst 2546 195 2515 2551 2553
subst 2514 2516 2477 2545 2554
refl 2511
law 2556
subst 2513 201 2477 2555 2557
+ 1 263
= 264 2559
= 165 1
+ 223 215
+ 306 288
= 2563 1
+ 343 215
+ 383 288
= 2566 437
refl 2565
law 2568
subst 2567 215 349 2138 2569
+ 1 288
= 2563 2571
refl 2562
law 2573
subst 2572 223 343 2036 2574
subst 2564 2565 2476 2570 2575
* 158 120
+ 306 159
= 2577 2578
* 175 8
+ 180 176
= 2580 2581
all 2582
spec 71 154 191
spec 2583 17 2584
spec 2579 189 2585
subst 2561 2562 2476 2576 2586
refl 202
law 2588
subst 2560 200 2476 2587 2589
subst 2475 2511 2478 2558 2590
subst 2475 2478 2427 2510 2591
refl 203
law 2593
subst 2474 202 2427 2592 2594
subst 2425 2428 2360 2473 2595
refl 204
law 2597
subst 2424 203 2360 2596 2598
subst 2356 2361 372 2423 2599
refl 321
law 2601
subst 2355 204 372 2600 2602
subst 367 1140 382 2353 2603
subst 367 382 364 1139 2604
subst 366 321 364 2605 2602
+ 214 370
+ 207 2607
+ 344 2608
+ 343 2609
+ 5 2610
+ 1 2611
+ 1560 2612
+ 194 387
+ 214 2614
+ 384 2615
+ 383 2616
+ 17 2617
+ 5 2618
+ 1564 2619
= 2620 1
+ 5 361
+ 1 2622
+ 342 2623
+ 383 418
+ 17 2625
+ 5 2626
+ 345 2627
= 2628 1
+ 342 2622
+ 1 2630
+ 345 2626
+ 5 2632
= 2633 8
+ 345 25
+ 17 435
= 2635 2636
spec 1180 5 1181
spec 2637 361 2638
refl 2631
law 2640
subst 2634 2630 363 2639 2641
spec 1176 2622 1182
subst 2629 2631 364 2642 2643
+ 1559 2612
+ 342 2645
+ 1563 2619
+ 345 2647
= 2648 435
= 2647 1
+ 344 358
+ 343 2651
+ 5 2652
+ 1 2653
+ 345 2654
+ 384 416
+ 383 2656
+ 17 2657
+ 5 2658
+ 390 2659
= 2660 1
+ 345 2653
+ 1 2662
+ 390 2658
+ 5 2664
= 2665 8
= 2664 1
+ 345 2652
+ 5 2668
+ 390 2657
+ 17 2670
= 2671 25
= 2670 1
+ 345 2651
+ 343 2674
+ 390 2656
+ 383 2676
= 2677 437
+ 390 494
+ 384 567
= 2679 2680
spec 1197 344 1198
spec 2681 358 2682
refl 2675
law 2684
subst 2678 2674 360 2683 2685
+ 390 437
+ 383 567
= 2687 2688
spec 1197 343 1198
spec 2689 2651 2690
subst 2673 2675 361 2686 2691
refl 2669
law 2693
subst 2672 2668 361 2692 2694
+ 390 25
+ 17 567
= 2696 2697
spec 1197 5 1198
spec 2698 2652 2699
subst 2667 2669 2622 2695 2700
refl 2663
law 2702
subst 2666 2662 2622 2701 2703
spec 1179 2653 1199
subst 2661 2663 2623 2704 2705
+ 375 2612
+ 345 2707
+ 395 2619
+ 390 2709
= 2710 567
= 2709 1
+ 346 354
+ 214 2713
+ 207 2714
+ 344 2715
+ 343 2716
+ 5 2717
+ 1 2718
+ 347 2719
+ 349 412
+ 194 2721
+ 214 2722
+ 384 2723
+ 383 2724
+ 17 2725
+ 5 2726
+ 391 2727
= 2728 1
+ 347 2718
+ 1 2730
+ 391 2726
+ 5 2732
= 2733 8
= 2732 1
+ 347 2717
+ 5 2736
+ 391 2725
+ 17 2738
= 2739 25
= 2738 1
+ 347 2716
+ 343 2742
+ 391 2724
+ 383 2744
= 2745 437
= 2744 1
+ 347 2715
+ 344 2748
+ 391 2723
+ 384 2750
= 2751 494
= 2750 1
+ 347 2714
+ 207 2754
+ 391 2722
+ 214 2756
= 2757 236
= 2756 1
+ 347 2713
+ 214 2760
+ 391 2721
+ 194 2762
= 2763 575
+ 391 577
+ 349 698
= 2765 2766
spec 1245 346 1246
spec 2767 354 2768
refl 2761
law 2770
subst 2764 2760 356 2769 2771
spec 1239 2713 1247
subst 2759 2761 357 2772 2773
refl 2755
law 2775
subst 2758 2754 357 2774 2776
+ 391 236
+ 214 698
= 2778 2779
spec 1245 207 1246
spec 2780 2714 2781
subst 2753 2755 358 2777 2782
refl 2749
law 2784
subst 2752 2748 358 2783 2785
+ 391 494
+ 384 698
= 2787 2788
spec 1245 344 1246
spec 2789 2715 2790
subst 2747 2749 2651 2786 2791
refl 2743
law 2793
subst 2746 2742 2651 2792 2794
+ 391 437
+ 383 698
= 2796 2797
spec 1245 343 1246
spec 2798 2716 2799
subst 2741 2743 2652 2795 2800
refl 2737
law 2802
subst 2740 2736 2652 2801 2803
spec 1647 2717 1648
subst 2735 2737 2653 2804 2805
refl 2731
law 2807
subst 2734 2730 2653 2806 2808
spec 1254 2718 1255
subst 2729 2731 2654 2809 2810
+ 374 2612
+ 347 2812
+ 394 2619
+ 391 2814
= 2815 698
= 2814 1
+ 346 353
+ 214 2818
+ 207 2819
+ 344 2820
+ 343 2821
+ 5 2822
+ 1 2823
+ 348 2824
+ 349 411
+ 194 2826
+ 214 2827
+ 384 2828
+ 383 2829
+ 17 2830
+ 5 2831
+ 392 2832
= 2833 1
+ 348 2823
+ 1 2835
+ 392 2831
+ 5 2837
= 2838 8
= 2837 1
+ 348 2822
+ 5 2841
+ 392 2830
+ 17 2843
= 2844 25
= 2843 1
+ 348 2821
+ 343 2847
+ 392 2829
+ 383 2849
= 2850 437
= 2849 1
+ 348 2820
+ 344 2853
+ 392 2828
+ 384 2855
= 2856 494
= 2855 1
+ 348 2819
+ 207 2859
+ 392 2827
+ 214 2861
= 2862 236
= 2861 1
+ 348 2818
+ 214 2865
+ 392 2826
+ 194 2867
= 2868 575
+ 392 577
+ 349 700
= 2870 2871
spec 1284 346 1285
spec 2872 353 2873
refl 2866
law 2875
subst 2869 2865 2713 2874 2876
spec 1278 2818 1286
subst 2864 2866 2714 2877 2878
refl 2860
law 2880
subst 2863 2859 2714 2879 2881
+ 392 236
+ 214 700
= 2883 2884
spec 1284 207 1285
spec 2885 2819 2886
subst 2858 2860 2715 2882 2887
refl 2854
law 2889
subst 2857 2853 2715 2888 2890
+ 392 494
+ 384 700
= 2892 2893
spec 1284 344 1285
spec 2894 2820 2895
subst 2852 2854 2716 2891 2896
refl 2848
law 2898
subst 2851 2847 2716 2897 2899
+ 392 437
+ 383 700
= 2901 2902
spec 1284 343 1285
spec 2903 2821 2904
subst 2846 2848 2717 2900 2905
refl 2842
law 2907
subst 2845 2841 2717 2906 2908
spec 1696 2822 1697
subst 2840 2842 2718 2909 2910
refl 2836
law 2912
subst 2839 2835 2718 2911 2913
spec 1293 2823 1294
subst 2834 2836 2719 2914 2915
+ 373 2612
+ 348 2917
+ 393 2619
+ 392 2919
= 2920 700
= 2919 1
+ 349 351
+ 346 2923
+ 214 2924
+ 207 2925
+ 344 2926
+ 343 2927
+ 5 2928
+ 1 2929
+ 155 2930
+ 385 409
+ 349 2932
+ 194 2933
+ 214 2934
+ 384 2935
+ 383 2936
+ 17 2937
+ 5 2938
+ 153 2939
= 2940 1
+ 155 2929
+ 1 2942
+ 153 2938
+ 5 2944
= 2945 8
= 2944 1
+ 155 2928
+ 5 2948
+ 153 2937
+ 17 2950
= 2951 25
= 2950 1
+ 155 2927
+ 343 2954
+ 153 2936
+ 383 2956
= 2957 437
= 2956 1
+ 155 2926
+ 344 2960
+ 153 2935
+ 384 2962
= 2963 494
= 2962 1
+ 155 2925
+ 207 2966
+ 153 2934
+ 214 2968
= 2969 236
= 2968 1
+ 155 2924
+ 214 2972
+ 153 2933
+ 194 2974
= 2975 575
= 2974 1
+ 155 2923
+ 346 2978
+ 153 2932
+ 349 2980
= 2981 577
+ 153 581
+ 385 847
= 2983 2984
spec 1318 349 1319
spec 2985 351 2986
refl 2979
law 2988
subst 2982 2978 353 2987 2989
+ 153 577
+ 349 847
= 2991 2992
spec 1318 346 1319
spec 2993 2923 2994
subst 2977 2979 2818 2990 2995
refl 2973
law 2997
subst 2976 2972 2818 2996 2998
spec 1317 2924 1320
subst 2971 2973 2819 2999 3000
refl 2967
law 3002
subst 2970 2966 2819 3001 3003
+ 153 236
+ 214 847
= 3005 3006
spec 1318 207 1319
spec 3007 2925 3008
subst 2965 2967 2820 3004 3009
refl 2961
law 3011
subst 2964 2960 2820 3010 3012
+ 153 494
+ 384 847
= 3014 3015
spec 1318 344 1319
spec 3016 2926 3017
subst 2959 2961 2821 3013 3018
refl 2955
law 3020
subst 2958 2954 2821 3019 3021
+ 153 437
+ 383 847
= 3023 3024
spec 1318 343 1319
spec 3025 2927 3026
subst 2953 2955 2822 3022 3027
refl 2949
law 3029
subst 2952 2948 2822 3028 3030
spec 1931 2928 1932
subst 2947 2949 2823 3031 3032
refl 2943
law 3034
subst 2946 2942 2823 3033 3035
spec 1327 2929 1328
subst 2941 2943 2824 3036 3037
+ 163 2612
+ 155 3039
+ 152 2619
+ 153 3041
= 3042 847
= 3041 1
+ 163 2611
+ 1 3045
+ 152 2618
+ 5 3047
= 3048 8
= 3047 1
+ 163 2610
+ 5 3051
+ 152 2617
+ 17 3053
= 3054 25
= 3053 1
+ 163 2609
+ 343 3057
+ 152 2616
+ 383 3059
= 3060 437
= 3059 1
+ 163 2608
+ 344 3063
+ 152 2615
+ 384 3065
= 3066 494
= 3065 1
+ 163 2607
+ 207 3069
+ 152 2614
+ 214 3071
= 3072 236
= 3071 1
+ 163 370
+ 214 3075
+ 152 387
+ 194 3077
= 3078 575
= 3077 1
+ 163 369
+ 346 3081
+ 152 386
+ 349 3083
= 3084 577
= 3083 1
+ 163 368
+ 349 3087
+ 152 350
+ 385 3089
= 3090 581
= 3089 1
+ 153 2388
+ 152 163
+ 164 3094
= 3095 849
spec 1343 164 1344
refl 3093
law 3098
subst 3096 2388 350 3097 3099
+ 152 849
+ 164 989
= 3101 3102
spec 1353 153 1354
spec 3103 164 3104
subst 3092 3093 351 3100 3105
refl 3088
law 3107
subst 3091 3087 351 3106 3108
+ 152 581
+ 385 989
= 3110 3111
spec 1353 349 1354
spec 3112 368 3113
subst 3086 3088 2923 3109 3114
refl 3082
law 3116
subst 3085 3081 2923 3115 3117
+ 152 577
+ 349 989
= 3119 3120
spec 1353 346 1354
spec 3121 369 3122
subst 3080 3082 2924 3118 3123
refl 3076
law 3125
subst 3079 3075 2924 3124 3126
+ 152 575
+ 194 989
= 3128 3129
spec 1353 214 1354
spec 3130 370 3131
subst 3074 3076 2925 3127 3132
refl 3070
law 3134
subst 3073 3069 2925 3133 3135
spec 2300 2607 2301
subst 3068 3070 2926 3136 3137
refl 3064
law 3139
subst 3067 3063 2926 3138 3140
+ 152 494
+ 384 989
= 3142 3143
spec 1353 344 1354
spec 3144 2608 3145
subst 3062 3064 2927 3141 3146
refl 3058
law 3148
subst 3061 3057 2927 3147 3149
+ 152 437
+ 383 989
= 3151 3152
spec 1353 343 1354
spec 3153 2609 3154
subst 3056 3058 2928 3150 3155
refl 3052
law 3157
subst 3055 3051 2928 3156 3158
spec 1747 2610 1748
subst 3050 3052 2929 3159 3160
refl 3046
law 3162
subst 3049 3045 2929 3161 3163
spec 991 2611 1355
subst 3044 3046 2930 3164 3165
refl 3040
law 3167
subst 3043 3039 2930 3166 3168
spec 1363 2612 1369
subst 2922 3040 2931 3169 3170
subst 2922 2931 2824 3038 3171
refl 2918
law 3173
subst 2921 2917 2824 3172 3174
spec 1378 2612 1384
subst 2817 2918 2825 3175 3176
subst 2817 2825 2719 2916 3177
refl 2813
law 3179
subst 2816 2812 2719 3178 3180
spec 1393 2612 1399
subst 2712 2813 2720 3181 3182
subst 2712 2720 2654 2811 3183
refl 2708
law 3185
subst 2711 2707 2654 3184 3186
+ 1563 1
+ 390 1391
= 3188 3189
spec 1426 375 1427
spec 3190 2612 3191
subst 2650 2708 2655 3187 3192
subst 2650 2655 2623 2706 3193
refl 2646
law 3195
subst 2649 2645 2623 3194 3196
+ 1564 1
+ 345 3188
= 3198 3199
spec 1441 1559 1442
spec 3200 2612 3201
subst 2621 2646 2624 3197 3202
subst 2621 2624 364 2644 3203
+ 1560 252
+ 1564 318
= 3206 3198
= 318 1
+ 344 2607
+ 343 3209
+ 1 3210
+ 3211 1474
+ 384 2614
+ 383 3213
+ 5 3214
+ 17 214
+ 3215 3216
= 3217 1
+ 3210 1474
+ 1 3219
+ 3214 3216
+ 5 3221
= 3222 8
= 3221 1
+ 5 2609
+ 343 3225
spec 454 2609 455
+ 3209 1474
+ 343 3228
+ 3213 3216
+ 383 3230
= 3231 437
= 3230 1
+ 5 2608
+ 344 3234
spec 511 2608 512
+ 2607 1474
+ 344 3237
+ 2614 3216
+ 384 3239
= 3240 494
= 3239 1
+ 207 370
+ 5 3243
+ 214 3244
+ 214 387
+ 17 3246
+ 194 3247
= 3248 1
+ 214 3243
+ 5 3250
+ 194 3246
+ 17 3252
= 3253 25
+ 194 236
+ 214 575
= 3255 3256
+ 189 8
+ 5 2547
= 3258 3259
all 3260
spec 34 214 191
spec 3261 207 3262
spec 3257 370 3263
refl 3251
law 3265
subst 3254 3250 2608 3264 3266
+ 194 25
+ 17 575
= 3268 3269
spec 3261 5 3262
spec 3270 3243 3271
subst 3249 3251 3234 3267 3272
+ 370 1474
+ 214 3274
+ 387 3216
+ 194 3276
= 3277 575
= 3276 1
+ 207 369
+ 5 3280
+ 346 3281
+ 214 386
+ 17 3283
+ 349 3284
= 3285 1
+ 346 3280
+ 5 3287
+ 349 3283
+ 17 3289
= 3290 25
spec 593 369 594
refl 3288
law 3293
subst 3291 3287 3243 3292 3294
spec 620 3280 621
subst 3286 3288 3244 3295 3296
+ 369 1474
+ 346 3298
+ 386 3216
+ 349 3300
= 3301 577
= 3300 1
+ 207 368
+ 5 3304
+ 349 3305
+ 214 350
+ 17 3307
+ 385 3308
= 3309 1
+ 349 3304
+ 5 3311
+ 385 3307
+ 17 3313
= 3314 25
spec 736 368 737
refl 3312
law 3317
subst 3315 3311 3280 3316 3318
spec 763 3304 764
subst 3310 3312 3281 3319 3320
+ 368 1474
+ 349 3322
+ 350 3216
+ 385 3324
= 3325 581
= 3324 1
+ 207 164
+ 5 3328
+ 153 3329
+ 17 1303
+ 164 3331
= 3332 1
+ 153 3328
+ 5 3334
+ 164 1303
+ 17 3336
= 3337 25
spec 892 164 893
refl 3335
law 3340
subst 3338 3334 3304 3339 3341
spec 919 3328 920
subst 3333 3335 3305 3342 3343
+ 164 1474
+ 153 3345
+ 163 3216
+ 164 3347
= 3348 849
= 3347 1
+ 164 207
+ 5 3351
+ 17 1337
= 3353 25
spec 2104 207 2105
refl 3352
law 3356
subst 3354 3351 3328 3355 3357
spec 1055 207 1056
subst 3350 3352 3329 3358 3359
refl 3346
law 3361
subst 3349 3345 3329 3360 3362
spec 1070 1474 1076
subst 3327 3346 3330 3363 3364
subst 3327 3330 3305 3344 3365
refl 3323
law 3367
subst 3326 3322 3305 3366 3368
spec 1085 1474 1091
subst 3303 3323 3306 3369 3370
subst 3303 3306 3281 3321 3371
refl 3299
law 3373
subst 3302 3298 3281 3372 3374
spec 1100 1474 1106
subst 3279 3299 3282 3375 3376
subst 3279 3282 3244 3297 3377
refl 3275
law 3379
subst 3278 3274 3244 3378 3380
+ 2614 1
+ 194 1098
= 3382 3383
+ 189 5
+ 3385 1
= 3386 3258
all 3387
spec 23 214 191
spec 3388 370 3389
spec 3384 1474 3390
subst 3242 3275 3245 3381 3391
subst 3242 3245 3234 3273 3392
refl 3238
law 3394
subst 3241 3237 3234 3393 3395
+ 3213 1
+ 384 3382
= 3397 3398
spec 1119 2607 1120
spec 3399 1474 3400
subst 3233 3238 3235 3396 3401
subst 3233 3235 3225 3236 3402
refl 3229
law 3404
subst 3232 3228 3225 3403 3405
+ 3214 1
+ 383 3397
= 3407 3408
spec 1134 3209 1135
spec 3409 1474 3410
subst 3224 3229 3226 3406 3411
subst 3224 3226 2611 3227 3412
refl 3220
law 3414
subst 3223 3219 2611 3413 3415
+ 3215 1
+ 5 3407
= 3417 3418
spec 23 1 191
spec 22 3210 3420
spec 3419 1474 3421
subst 3218 3220 2612 3416 3422
+ 3211 251
+ 3215 317
= 3425 3417
= 317 1
+ 1474 0
add0 1474
law 3429
+ 1474 250
+ 3216 316
+ 3216 1
= 3432 3433
= 316 1
* 1148 0
mul0 1148
law 3437
= 316 1478
refl 250
law 3440
subst 3439 236 1148 1528 3441
subst 3435 3436 0 3438 3442
refl 3431
law 3444
subst 3434 250 0 3443 3445
+ 1 316
= 317 3447
= 314 1
* 1474 51
* 3216 51
= 3451 1
+ 1498 2164
+ 1796 1496
= 3454 1
+ 5 2164
+ 17 1496
= 3457 25
refl 3456
law 3459
subst 3458 2164 207 2248 3460
= 3454 1502
refl 3453
law 3463
subst 3462 1498 5 1876 3464
subst 3455 3456 1474 3461 3465
* 3216 1
+ 67 2254
= 3467 3468
spec 1888 207 1889
spec 3469 51 3470
subst 3452 3453 1474 3466 3471
= 314 52
refl 249
law 3474
subst 3473 238 1474 1482 3475
subst 3449 3450 1474 3472 3476
refl 251
law 3478
subst 3448 249 1474 3477 3479
subst 3427 3431 3428 3446 3480
subst 3427 3428 1474 3430 3481
refl 3424
law 3483
subst 3426 251 1474 3482 3484
+ 1 317
= 318 3486
= 312 1
+ 2079 1983
+ 385 163
+ 349 3490
+ 194 3491
+ 384 164
+ 383 3493
+ 5 3494
+ 3492 3495
= 3496 1
+ 1 372
+ 214 3498
+ 5 389
+ 194 3500
= 3501 1
+ 214 372
+ 1 3503
+ 194 389
+ 5 3505
= 3506 8
= 3505 1
+ 214 371
+ 343 3509
+ 194 388
+ 383 3511
= 3512 437
+ 194 494
+ 384 575
= 3514 3515
spec 3261 344 3262
spec 3516 370 3517
refl 3510
law 3519
subst 3513 3509 3209 3518 3520
+ 194 437
+ 383 575
= 3522 3523
spec 3261 343 3262
spec 3524 371 3525
subst 3508 3510 3210 3521 3526
refl 3504
law 3528
subst 3507 3503 3210 3527 3529
spec 3261 1 3262
spec 1214 372 3531
subst 3502 3504 3211 3530 3532
+ 2078 1983
+ 214 3534
+ 3491 3495
+ 194 3536
= 3537 575
= 3536 1
+ 344 369
+ 343 3540
+ 1 3541
+ 346 3542
+ 384 386
+ 383 3544
+ 5 3545
+ 349 3546
= 3547 1
+ 346 3541
+ 1 3549
+ 349 3545
+ 5 3551
= 3552 8
= 3551 1
+ 346 3540
+ 343 3555
+ 349 3544
+ 383 3557
= 3558 437
+ 349 494
+ 384 577
= 3560 3561
spec 584 344 585
spec 3562 369 3563
refl 3556
law 3565
subst 3559 3555 371 3564 3566
+ 349 437
+ 383 577
= 3568 3569
spec 584 343 585
spec 3570 3540 3571
subst 3554 3556 372 3567 3572
refl 3550
law 3574
subst 3553 3549 372 3573 3575
spec 629 3541 630
subst 3548 3550 3498 3576 3577
+ 2077 1983
+ 346 3579
+ 3490 3495
+ 349 3581
= 3582 577
= 3581 1
+ 344 368
+ 343 3585
+ 1 3586
+ 349 3587
+ 384 350
+ 383 3589
+ 5 3590
+ 385 3591
= 3592 1
+ 349 3586
+ 1 3594
+ 385 3590
+ 5 3596
= 3597 8
= 3596 1
+ 349 3585
+ 343 3600
+ 385 3589
+ 383 3602
= 3603 437
spec 2498 368 2499
refl 3601
law 3606
subst 3604 3600 3540 3605 3607
+ 385 437
= 3609 2506
spec 709 343 710
spec 3610 3585 3611
subst 3599 3601 3541 3608 3612
refl 3595
law 3614
subst 3598 3594 3541 3613 3615
spec 583 3586 770
subst 3593 3595 3542 3616 3617
+ 164 1983
+ 349 3619
+ 163 3495
+ 385 3621
= 3622 581
= 3621 1
+ 164 1982
+ 1 3625
+ 163 3494
+ 5 3627
= 3628 8
= 3627 1
+ 164 1981
+ 343 3631
+ 163 3493
+ 383 3633
= 3634 437
= 3633 1
+ 344 2386
+ 384 2388
= 3638 494
refl 3637
law 3640
subst 3639 2386 368 2391 3641
spec 2411 153 2412
subst 3636 3637 3585 3642 3643
refl 3632
law 3645
subst 3635 3631 3585 3644 3646
spec 2420 1981 2421
subst 3630 3632 3586 3647 3648
refl 3626
law 3650
subst 3629 3625 3586 3649 3651
spec 855 1982 1062
subst 3624 3626 3587 3652 3653
refl 3620
law 3655
subst 3623 3619 3587 3654 3656
+ 3490 1
= 3658 2396
spec 1089 164 1090
spec 3659 1983 3660
subst 3584 3620 3588 3657 3661
subst 3584 3588 3542 3618 3662
refl 3580
law 3664
subst 3583 3579 3542 3663 3665
+ 3491 1
+ 349 3658
= 3667 3668
spec 1104 2077 1105
spec 3669 1983 3670
subst 3539 3580 3543 3666 3671
subst 3539 3543 3498 3578 3672
refl 3535
law 3674
subst 3538 3534 3498 3673 3675
+ 3492 1
+ 194 3667
= 3677 3678
spec 3388 2078 3389
spec 3679 1983 3680
subst 3497 3535 3499 3676 3681
subst 3497 3499 3211 3533 3682
+ 2079 247
+ 3492 311
= 3685 3677
= 311 1
+ 0 1983
spec 3 1983 191
+ 0 246
+ 0 310
= 3691 2
= 310 1
* 1983 51
* 3495 51
= 3695 1
* 1982 51
+ 52 3697
* 3494 51
+ 1498 3699
= 3700 1
+ 1 3697
+ 5 3699
= 3703 8
= 3699 1
* 343 51
* 1981 51
+ 3706 3707
* 383 51
* 3493 51
+ 3709 3710
= 3711 1
+ 343 3707
+ 383 3710
= 3714 437
= 3710 1
* 344 51
+ 3717 1818
* 384 51
* 164 51
+ 3719 3720
= 3721 1
+ 344 1818
+ 384 3720
= 3724 494
spec 53 153 191
refl 3723
law 3727
subst 3725 1818 153 3726 3728
+ 1 3720
= 3721 3730
spec 53 344 191
refl 3718
law 3733
subst 3731 3717 344 3732 3734
subst 3722 3723 1981 3729 3735
* 3493 1
* 384 1
* 164 1
+ 3738 3739
= 3737 3740
* 1116 1
* 497 1
+ 3743 56
= 3742 3744
all 3745
spec 77 344 191
spec 3746 153 3747
spec 3741 51 3748
subst 3716 3718 1981 3736 3749
refl 3713
law 3751
subst 3715 3707 1981 3750 3752
+ 1 3710
= 3711 3754
spec 53 343 191
refl 3708
law 3757
subst 3755 3706 343 3756 3758
subst 3712 3713 1982 3753 3759
* 3494 1
* 383 1
+ 3762 3737
= 3761 3763
* 1131 1
* 440 1
+ 3766 56
= 3765 3767
all 3768
spec 77 343 191
spec 3769 1981 3770
spec 3764 51 3771
subst 3705 3708 1982 3760 3772
refl 3702
law 3774
subst 3704 3697 1982 3773 3775
+ 1 3699
= 3700 3777
refl 3698
law 3779
subst 3778 52 1 1511 3780
subst 3701 3702 1983 3776 3781
* 3495 1
+ 56 3761
= 3783 3784
spec 76 1982 1520
spec 3785 51 3786
subst 3696 3698 1983 3782 3787
= 310 52
refl 246
law 3790
subst 3789 226 1983 2054 3791
subst 3693 3694 1983 3788 3792
refl 3690
law 3794
subst 3692 246 1983 3793 3795
+ 1 310
= 311 3797
= 304 1
* 1549 0
mul0 1549
law 3801
= 304 1478
refl 245
law 3804
subst 3803 232 1549 1970 3805
subst 3799 3800 0 3802 3806
refl 247
law 3808
subst 3798 245 0 3807 3809
subst 3687 3690 3688 3796 3810
subst 3687 3688 1983 3689 3811
refl 3684
law 3813
subst 3686 247 1983 3812 3814
+ 1 311
= 312 3816
= 299 1
+ 2079 0
add0 2079
law 3820
+ 2079 243
+ 3492 298
= 3823 3677
= 298 1
* 1546 0
mul0 1546
law 3827
= 298 1478
refl 243
law 3830
subst 3829 212 1546 2333 3831
subst 3825 3826 0 3828 3832
refl 3822
law 3834
subst 3824 243 0 3833 3835
+ 1 298
= 299 3837
= 292 1
* 2079 51
* 3492 51
= 3841 1
* 2078 51
+ 1496 3843
* 3491 51
+ 1499 3845
= 3846 1
+ 214 3843
+ 194 3845
= 3849 575
= 3845 1
* 346 51
* 2077 51
+ 3852 3853
* 349 51
* 3490 51
+ 3855 3856
= 3857 1
+ 346 3853
+ 349 3856
= 3860 577
= 3856 1
+ 3855 3720
* 385 51
+ 3864 2186
= 3865 1
+ 349 3720
+ 385 2186
= 3868 581
spec 53 164 191
refl 3867
law 3871
subst 3869 3720 164 3870 3872
+ 1 2186
= 3865 3874
spec 53 349 191
refl 3863
law 3877
subst 3875 3855 349 3876 3878
subst 3866 3867 2077 3873 3879
* 3490 1
* 385 1
* 163 1
+ 3882 3883
= 3881 3884
* 1086 1
* 704 1
+ 3887 56
= 3886 3888
all 3889
spec 77 349 191
spec 3890 164 3891
spec 3885 51 3892
subst 3862 3863 2077 3880 3893
refl 3859
law 3895
subst 3861 3853 2077 3894 3896
+ 1 3856
= 3857 3898
spec 53 346 191
refl 3854
law 3901
subst 3899 3852 346 3900 3902
subst 3858 3859 2078 3897 3903
* 3491 1
* 349 1
+ 3906 3881
= 3905 3907
* 1101 1
+ 3882 56
= 3909 3910
all 3911
spec 77 346 191
spec 3912 2077 3913
spec 3908 51 3914
subst 3851 3854 2078 3904 3915
refl 3848
law 3917
subst 3850 3843 2078 3916 3918
+ 1 3845
= 3846 3920
refl 3844
law 3922
subst 3921 1496 214 1505 3923
subst 3847 3848 2079 3919 3924
* 3492 1
+ 1517 3905
= 3926 3927
* 3385 1
* 189 1
+ 3930 56
= 3929 3931
all 3932
spec 77 214 191
spec 3933 2078 3934
spec 3928 51 3935
subst 3842 3844 2079 3925 3936
= 292 52
refl 242
law 3939
subst 3938 219 2079 2150 3940
subst 3839 3840 2079 3937 3941
refl 244
law 3943
subst 3838 242 2079 3942 3944
subst 3818 3822 3819 3836 3945
subst 3818 3819 2079 3821 3946
refl 248
law 3948
subst 3817 244 2079 3947 3949
subst 3488 3684 3489 3815 3950
subst 3488 3489 3211 3683 3951
refl 252
law 3953
subst 3487 248 3211 3952 3954
subst 3208 3424 3212 3485 3955
subst 3208 3212 2612 3423 3956
refl 3205
law 3958
subst 3207 252 2612 3957 3959
+ 1 318
= 319 3961
= 261 1
+ 348 155
+ 347 3964
+ 345 3965
+ 342 3966
+ 163 3967
+ 392 153
+ 391 3969
+ 390 3970
+ 345 3971
+ 152 3972
= 3973 1
+ 163 3966
+ 342 3975
+ 152 3971
+ 345 3977
= 3978 435
= 3977 1
+ 163 3965
+ 345 3981
+ 152 3970
+ 390 3983
= 3984 567
= 3983 1
+ 163 3964
+ 347 3987
+ 152 3969
+ 391 3989
= 3990 698
= 3989 1
+ 348 1718
+ 392 1720
= 3994 700
refl 3993
law 3996
subst 3995 1718 373 1723 3997
+ 152 700
= 3999 1755
spec 1353 348 1354
spec 4000 155 4001
subst 3992 3993 374 3998 4002
refl 3988
law 4004
subst 3991 3987 374 4003 4005
spec 2291 3964 2292
subst 3986 3988 375 4006 4007
refl 3982
law 4009
subst 3985 3981 375 4008 4010
spec 1729 3965 1730
subst 3980 3982 1559 4011 4012
refl 3976
law 4014
subst 3979 3975 1559 4013 4015
spec 1738 3966 1739
subst 3974 3976 1560 4016 4017
= 261 989
= 260 1
+ 345 2267
+ 342 4021
+ 155 4022
+ 390 2270
+ 345 4024
+ 153 4025
= 4026 1
+ 155 4021
+ 342 4028
+ 153 4024
+ 345 4030
= 4031 435
= 4030 1
+ 155 2267
+ 345 4034
+ 153 2270
+ 390 4036
= 4037 567
= 4036 1
+ 155 348
+ 347 4040
+ 153 392
+ 391 4042
= 4043 698
spec 1914 348 1915
refl 4041
law 4046
subst 4044 4040 3964 4045 4047
+ 153 698
+ 391 847
= 4049 4050
spec 1318 347 1319
spec 4051 348 4052
subst 4039 4041 3965 4048 4053
refl 4035
law 4055
subst 4038 4034 3965 4054 4056
+ 153 567
+ 390 847
= 4058 4059
spec 1318 345 1319
spec 4060 2267 4061
subst 4033 4035 3966 4057 4062
refl 4029
law 4064
subst 4032 4028 3966 4063 4065
spec 1922 4021 1923
subst 4027 4029 3967 4066 4067
= 260 847
= 259 1
+ 342 348
+ 345 347
+ 4071 4072
+ 345 392
+ 390 391
+ 4074 4075
= 4076 1
+ 348 4072
+ 342 4078
+ 392 4075
+ 345 4080
= 4081 435
= 4080 1
+ 345 2307
+ 392 391
+ 390 4085
= 4086 567
refl 4084
law 4088
subst 4087 2307 2267 2311 4089
spec 1679 347 1680
subst 4083 4084 4021 4090 4091
refl 4079
law 4093
subst 4082 4078 4021 4092 4094
+ 4074 1
= 4096 1686
spec 1441 348 1442
spec 4097 4072 4098
subst 4077 4079 4022 4095 4099
+ 4071 196
+ 4074 258
= 4102 4096
= 258 1
* 154 2515
* 158 2517
= 4106 1
+ 228 209
+ 300 294
= 4109 1
+ 345 209
+ 390 294
= 4112 567
refl 4111
law 4114
subst 4113 209 347 2315 4115
= 4109 2319
refl 4108
law 4118
subst 4117 228 345 1958 4119
subst 4110 4111 4072 4116 4120
* 158 2534
+ 300 159
= 4122 4123
spec 2583 119 2584
spec 4124 194 4125
subst 4107 4108 4072 4121 4126
= 258 159
refl 196
law 4129
subst 4128 195 2515 2551 4130
subst 4104 4105 4072 4127 4131
refl 4101
law 4133
subst 4103 196 4072 4132 4134
+ 1 258
= 259 4136
= 157 1
+ 229 208
+ 228 293
= 4140 1
+ 342 208
+ 345 293
= 4143 435
refl 4142
law 4145
subst 4144 208 348 2321 4146
+ 1 293
= 4140 4148
refl 4139
law 4150
subst 4149 229 342 1949 4151
subst 4141 4142 4071 4147 4152
* 154 120
+ 228 166
= 4154 4155
spec 2541 17 2542
spec 4156 189 4157
subst 4138 4139 4071 4153 4158
refl 197
law 4160
subst 4137 193 4071 4159 4161
subst 4070 4101 4073 4135 4162
subst 4070 4073 4022 4100 4163
refl 198
law 4165
subst 4069 197 4022 4164 4166
subst 4020 4023 3967 4068 4167
refl 199
law 4169
subst 4019 198 3967 4168 4170
subst 3963 3968 1560 4018 4171
refl 254
law 4173
subst 3962 199 1560 4172 4174
subst 320 3205 2613 3960 4175
subst 320 2613 364 3204 4176
subst 320 364 321 2606 4177
subst 320 321 255 341 4178
mp 256 287 4179
intro 4180
+ 52 332
+ 330 4182
+ 314 1478
+ 312 4184
= 4183 4185
= 1 315
refl 236
law 4188
subst 4187 236 238 191 4189
+ 1478 328
+ 326 4191
+ 314 332
+ 4192 4193
+ 304 52
+ 299 4195
+ 4196 4193
= 4194 4197
= 1 309
subst 4199 226 232 191 2052
+ 52 325
+ 304 328
+ 4201 4202
+ 4203 4193
+ 292 1478
+ 4205 4202
+ 4206 4193
= 4204 4207
= 1 297
subst 4209 212 219 191 2331
+ 242 220
+ 245 233
+ 4211 4212
+ 249 239
+ 4213 4214
refl 4215
law 4216
subst 4208 219 212 4210 4217
subst 4198 232 226 4200 4218
subst 4186 238 236 4190 4219
mp 253 4181 4220
mp 205 206 4221
intro 4222
mp 173 192 4223
intro 4224
intro 4225
intro 4226
intro 4227
gen 4228
gen 4229
gen 4230
gen 4231
gen 4232
gen 4233
gen 4234
gen 4235
gen 4236
gen 4237
gen 4238
gen 4239
gen 4240
gen 4241
intro 4242
= 2534 119
imp 4244 80
all 4245
imp 4246 80
imp 4247 80
= 120 207
imp 4249 80
all 4250
imp 4251 80
= 17 119
imp 4253 80
+ 139 138
+ 142 141
= 4255 4256
spec 105 1 191
mp 99 4258 191
+ 207 100
= 4260 214
* 119 100
* 17 207
* 119 207
+ 4263 4264
+ 4262 4265
+ 125 4265
= 4266 4267
= 4262 125
* 207 100
= 4270 4262
= 207 119
imp 4271 4272
* 214 100
= 4274 126
= 214 5
imp 4275 4276
all 4277
spec 134 119 191
spec 4278 17 4279
spec 4273 1 4280
* 207 6
+ 4282 1
* 119 6
+ 4284 1
= 4283 4285
= 4282 4284
imp 4286 4287
* 214 89
+ 4289 1
= 4290 8
= 4289 5
imp 4291 4292
all 4293
spec 40 4262 191
spec 4294 125 4295
spec 4288 4265 4296
mp 4268 4297 191
mp 4269 4281 4298
intro 4299
* 119 214
* 207 214
+ 4301 4302
+ 4282 4303
= 4304 1
* 119 4260
+ 4263 4306
+ 214 6
* 207 4308
+ 4301 4309
= 4310 1
* 17 4260
+ 4264 4312
* 119 4308
+ 4302 4314
= 4315 1
+ 17 4265
+ 139 4317
+ 4284 4303
= 1 4319
= 4319 1
+ 139 17
+ 4322 4265
+ 138 119
+ 4324 1
+ 138 120
= 4325 4326
+ 4263 5
+ 4328 1
+ 4263 8
= 4329 4330
all 4331
spec 23 139 191
spec 4332 17 4333
spec 4327 4265 4334
+ 1 4303
= 4319 4336
= 4284 1
+ 51 1
* 17 4339
+ 51 5
* 119 4341
= 4342 1
+ 17 139
+ 1 119
= 120 4345
spec 15 17 191
spec 4346 139 4347
+ 1796 67
* 119 51
* 119 5
+ 4350 4351
= 4352 1
+ 17 67
+ 119 4351
= 4355 120
= 1885 141
spec 63 17 191
spec 4357 1 4358
refl 4354
law 4360
subst 4356 67 139 4359 4361
+ 1 4351
= 4352 4363
spec 53 17 191
refl 4349
law 4366
subst 4364 1796 17 4365 4367
subst 4353 4354 4344 4362 4368
* 119 4339
+ 4350 1885
= 4370 4371
* 207 8
* 207 5
* 207 1
+ 4374 4375
= 4373 4376
all 4377
spec 71 17 191
spec 4378 51 4379
spec 4372 1 4380
subst 4343 4349 4344 4369 4381
subst 4343 4344 4322 4348 4382
= 4284 1885
= 6 1
+ 1 51
spec 15 1 191
spec 14 51 4387
+ 5 51
= 1 4389
= 4389 1
+ 1 0
s 4392
+ 5 0
s 4394
= 4395 100
add0 1
law 4397
refl 4393
law 4399
subst 4396 4392 1 4398 4400
addS 1 0
law 4402
subst 4391 4393 100 4401 4403
refl 4386
law 4405
subst 4390 4386 100 4404 4406
subst 4385 4386 4339 4388 4407
refl 125
law 4409
subst 4384 100 4339 4408 4410
subst 4338 4340 4322 4383 4411
refl 4267
law 4413
subst 4337 125 4322 4412 4414
subst 4321 4323 4318 4335 4415
subst 4320 4267 4318 4416 4414
+ 17 4263
+ 139 4418
+ 4264 4419
+ 119 4301
+ 138 4421
+ 4302 4422
= 4423 1
+ 4264 4418
+ 139 4425
+ 4302 4421
+ 138 4427
+ 138 1
= 4428 4429
= 4427 1
+ 4264 4263
+ 17 4432
+ 4302 4301
+ 119 4434
= 4435 120
+ 4302 1
+ 1 4302
= 4437 4438
spec 15 4264 191
spec 4439 4263 4440
refl 4433
law 4442
subst 4436 4432 4265 4441 4443
+ 4302 120
+ 119 4437
= 4445 4446
* 214 194
+ 4448 8
+ 4448 1
+ 5 4450
= 4449 4451
all 4452
spec 34 4264 191
spec 4453 17 4454
spec 4447 4263 4455
subst 4431 4433 4317 4444 4456
refl 4426
law 4458
subst 4430 4425 4317 4457 4459
+ 4302 4429
+ 138 4437
= 4461 4462
spec 4453 139 4454
spec 4463 4418 4464
subst 4424 4426 4318 4460 4465
= 4315 4437
= 4314 1
+ 1 207
+ 51 4469
* 17 4470
+ 5 214
+ 51 4472
* 119 4473
= 4474 1
+ 139 4263
+ 17 4476
+ 119 4429
= 4478 4326
+ 207 8
+ 5 2534
= 4480 4481
all 4482
spec 34 17 191
spec 4483 139 4484
spec 4479 4263 4485
* 17 4469
+ 1796 4487
* 119 4472
+ 4350 4489
= 4490 1
+ 17 4487
+ 119 4489
= 4493 120
= 4489 1
+ 67 4263
+ 4351 4301
+ 1 4301
= 4497 4498
refl 4496
law 4500
subst 4499 67 139 4359 4501
* 119 8
+ 4351 1885
= 4503 4504
spec 4378 1 4379
spec 4505 207 4506
subst 4495 4496 4476 4502 4507
refl 4492
law 4509
subst 4494 4487 4476 4508 4510
+ 1 4489
= 4490 4512
refl 4488
law 4514
subst 4513 1796 17 4365 4515
subst 4491 4492 4477 4511 4516
spec 4372 4469 4380
subst 4475 4488 4477 4517 4518
subst 4475 4477 4419 4486 4519
= 4314 1885
= 4308 1
+ 207 4339
+ 214 4341
= 4524 1
+ 51 2534
+ 214 5
+ 51 4527
= 4528 4339
spec 1480 1 1481
refl 4526
law 4531
subst 4529 2534 4469 4530 4532
+ 214 4339
+ 51 236
= 4534 4535
spec 1215 51 1216
spec 4536 1 4537
subst 4525 4526 4470 4533 4538
= 4308 236
refl 4260
law 4541
subst 4540 100 4339 4408 4542
subst 4522 4523 4470 4539 4543
refl 4312
law 4545
subst 4521 4260 4470 4544 4546
subst 4468 4471 4419 4520 4547
refl 4313
law 4549
subst 4467 4312 4419 4548 4550
subst 4316 4420 4318 4466 4551
subst 4316 4318 4267 4417 4552
+ 4301 4375
+ 4302 1885
= 4554 4555
= 1 4308
subst 4557 4260 214 191 4542
subst 4556 214 4260 4558 191
subst 4311 4313 4267 4553 4559
+ 119 4264
+ 4263 4561
+ 141 4562
= 1 4310
+ 141 4561
+ 4263 4565
* 5 207
+ 4567 1
+ 4301 4568
+ 4301 1
+ 4567 4570
= 4569 4571
* 207 194
+ 4573 8
+ 4573 1
+ 5 4575
= 4574 4576
all 4577
spec 34 4263 191
spec 4578 141 4579
spec 4572 4561 4580
= 4310 4570
= 4309 1
* 119 4470
* 207 4473
= 4585 1
+ 141 4264
+ 119 4587
+ 207 4568
+ 4567 2534
= 4589 4590
all 1211
spec 34 119 191
spec 4592 141 4593
spec 4591 4264 4594
* 119 4469
+ 4350 4596
* 207 4472
+ 2164 4598
= 4599 1
+ 119 4596
+ 207 4598
= 4602 2534
= 4598 1
+ 1885 4264
+ 4374 4302
= 4606 4438
* 1 207
= 4375 4608
spec 63 119 191
spec 4609 1 4610
refl 4605
law 4612
subst 4607 1885 141 4611 4613
* 214 8
* 214 5
+ 4616 2254
= 4615 4617
all 4618
spec 71 119 191
spec 4619 1 4620
spec 4377 207 4621
subst 4604 4605 4587 4614 4622
refl 4601
law 4624
subst 4603 4596 4587 4623 4625
+ 1 4598
= 4599 4627
spec 53 119 191
refl 4597
law 4630
subst 4628 4350 119 4629 4631
subst 4600 4601 4588 4626 4632
* 207 4339
+ 2164 4375
= 4634 4635
spec 4619 51 4620
spec 4636 4469 4637
subst 4586 4597 4588 4633 4638
subst 4586 4588 4565 4595 4639
= 4309 4375
refl 4306
law 4642
subst 4641 4260 4470 4544 4643
subst 4583 4584 4565 4640 4644
refl 4307
law 4646
subst 4582 4306 4565 4645 4647
subst 4311 4566 4563 4581 4648
subst 4564 4307 4563 4649 4647
+ 141 119
+ 4651 4265
+ 4567 207
+ 4653 4303
= 4654 1
+ 119 4265
+ 141 4656
+ 207 4303
+ 4567 4658
= 4659 4568
+ 207 4570
+ 4301 2534
= 4661 4662
spec 4592 4263 4593
spec 4663 4264 4664
refl 4657
law 4666
subst 4660 4656 4562 4665 4667
+ 4653 1
= 4669 4590
* 17 214
+ 4671 5
+ 4672 1
+ 4671 8
= 4673 4674
all 4675
spec 23 141 191
spec 4676 119 4677
spec 4670 4265 4678
subst 4655 4657 4563 4668 4679
= 4304 4336
= 4282 1
* 207 4341
= 4683 1
+ 119 141
= 2534 4469
spec 15 119 191
spec 4686 141 4687
+ 2164 4374
= 4689 1
+ 119 1885
+ 207 4374
= 4692 2534
refl 4691
law 4694
subst 4693 1885 141 4611 4695
+ 1 4374
= 4689 4697
refl 4371
law 4699
subst 4698 4350 119 4629 4700
subst 4690 4691 4685 4696 4701
spec 4636 1 4637
subst 4684 4371 4685 4702 4703
subst 4684 4685 4651 4688 4704
= 4282 4375
refl 4262
law 4707
subst 4706 100 4339 4408 4708
subst 4682 4370 4651 4705 4709
refl 4266
law 4711
subst 4681 4262 4651 4710 4712
subst 4305 4652 4563 4680 4713
subst 4305 4563 4307 4650 4714
subst 4305 4307 4267 4560 4715
mp 4268 4300 4716
intro 4717
= 236 194
= 1 6
= 1 17
refl 5
law 4722
subst 4721 5 100 191 4723
refl 100
law 4725
subst 4720 100 5 4724 4726
subst 4719 5 100 4727 191
mp 4261 4718 4728
mp 136 191 4729
intro 4730
gen 4731
mp 103 4259 4732
intro 4733
dne 4734
intro 4735
= 119 207
= 207 1
= 207 2534
= 1 5
refl 1
law 4741
subst 4740 1 0 191 4742
+ 207 0
= 1 4744
+ 119 0
add0 119
law 4747
refl 4746
law 4749
subst 4745 4746 119 4748 4750
subst 4739 0 1 4743 4751
subst 4738 120 207 191 4752
mp 4737 191 4753
intro 4754
mp 99 4736 4755
mp 37 191 4756
intro 4757
gen 4758
mp 4251 191 4759
intro 4760
dne 4761
intro 4762
+ 138 4263
= 4764 1
+ 4263 138
= 4766 1
* 17 119
+ 4768 4567
= 1 4769
+ 4768 1
+ 1 4768
= 4771 4772
spec 15 142 191
spec 4773 141 4774
refl 4256
law 4776
subst 4770 4256 143 4775 4777
subst 4767 143 4256 4778 191
= 1 4766
+ 4263 1
+ 1 4263
= 4781 4782
spec 15 138 191
spec 4783 139 4784
refl 140
law 4786
subst 4780 140 4255 4785 4787
subst 4765 140 4256 4779 4788
mp 4257 4763 4789
intro 4790
= 1 119
refl 17
law 4793
subst 4792 17 119 191 4794
mp 136 191 4795
intro 4796
mp 4254 4791 4797
intro 4798
= 236 5
imp 4800 80
all 4801
imp 4802 80
imp 4803 80
= 8 214
imp 4805 80
all 4806
imp 4807 80
imp 4804 4808
spec 113 119 191
spec 4809 17 4810
mp 4248 4811 191
mp 4252 4799 4812
mp 145 191 4813
intro 4814
+ 214 100
= 4816 207
+ 4301 4671
+ 125 4818
+ 4262 4818
= 4819 4820
= 125 4262
= 4262 4270
imp 4823 4737
= 4270 126
= 207 5
imp 4825 4826
all 4827
spec 134 17 191
spec 4828 119 4829
spec 4824 1 4830
= 4285 4283
= 4284 4282
imp 4832 4833
* 207 89
+ 4835 1
= 4836 8
= 4835 5
imp 4837 4838
all 4839
spec 40 125 191
spec 4840 4262 4841
spec 4834 4818 4842
mp 4821 4843 191
mp 4822 4831 4844
subst 4792 17 119 4845 4794
intro 4846
* 119 194
+ 4573 4848
+ 4284 4849
= 4850 1
* 17 4816
+ 4301 4852
+ 194 6
* 119 4854
+ 4573 4855
= 4856 1
* 119 4816
+ 4671 4858
* 207 4854
+ 4848 4860
= 4861 1
+ 4671 4421
+ 141 4863
+ 4282 4849
= 1 4865
= 4865 1
+ 4671 4301
+ 4651 4868
+ 4848 4573
+ 4653 4870
= 4871 1
+ 119 4868
+ 141 4873
+ 207 4870
+ 4567 4875
= 4876 4568
+ 4848 1
+ 207 4878
+ 4848 2534
= 4879 4880
spec 4592 4671 4593
spec 4881 4301 4882
refl 4874
law 4884
subst 4877 4873 4863 4883 4885
spec 4670 4868 4678
subst 4872 4874 4864 4886 4887
+ 4651 4818
+ 4653 4849
= 4890 4669
+ 1 4573
= 4575 4892
spec 15 4301 191
spec 4893 4671 4894
refl 4889
law 4896
subst 4891 4818 4868 4895 4897
+ 1 4849
= 4865 4899
refl 4820
law 4901
subst 4900 4262 4651 4710 4902
subst 4867 4889 4869 4898 4903
subst 4867 4869 4864 4888 4904
subst 4866 4820 4864 4905 4902
+ 141 4421
+ 4671 4907
+ 4848 4568
+ 4567 4878
= 4909 4910
* 207 189
+ 4912 8
+ 4912 1
+ 5 4914
= 4913 4915
all 4916
spec 34 4671 191
spec 4917 141 4918
spec 4911 4421 4919
= 4861 4878
= 4860 1
+ 51 1148
* 119 4923
+ 51 1154
* 207 4925
= 4926 1
+ 141 4301
+ 119 4928
spec 4591 4301 4594
* 119 1148
+ 4350 4931
* 207 1154
+ 2164 4933
= 4934 1
+ 119 4931
+ 207 4933
= 4937 2534
= 4933 1
+ 1885 4301
+ 4374 4573
= 4941 4892
refl 4940
law 4943
subst 4942 1885 141 4611 4944
spec 4377 214 4621
subst 4939 4940 4928 4945 4946
refl 4936
law 4948
subst 4938 4931 4928 4947 4949
+ 1 4933
= 4934 4951
refl 4932
law 4953
subst 4952 4350 119 4629 4954
subst 4935 4936 4929 4950 4955
spec 4636 1148 4637
subst 4927 4932 4929 4956 4957
subst 4927 4929 4907 4930 4958
= 4860 4375
= 4854 1
+ 194 4341
= 4962 1
+ 51 315
= 4964 4339
refl 4535
law 4966
subst 4965 236 1148 1528 4967
+ 194 4339
+ 51 575
= 4969 4970
spec 3261 51 3262
spec 4971 1 4972
subst 4963 4535 4923 4968 4973
= 4854 575
refl 4816
law 4976
subst 4975 100 4339 4408 4977
subst 4961 4534 4923 4974 4978
refl 4858
law 4980
subst 4960 4816 4923 4979 4981
subst 4922 4924 4907 4959 4982
refl 4859
law 4984
subst 4921 4858 4907 4983 4985
subst 4862 4908 4864 4920 4986
subst 4862 4864 4820 4906 4987
+ 4573 1885
+ 4848 4375
= 4989 4990
= 1 4854
subst 4992 4816 207 191 4977
subst 4991 207 4816 4993 191
subst 4857 4859 4820 4988 4994
+ 17 4868
+ 139 4996
= 1 4856
+ 17 4671
+ 139 4999
+ 4301 5000
+ 119 4848
+ 138 5002
+ 4573 5003
= 5004 1
+ 4301 4999
+ 139 5006
+ 4573 5002
+ 138 5008
= 5009 4429
= 5008 1
+ 17 4818
+ 119 4849
= 5013 120
refl 5012
law 5015
subst 5014 4818 4868 4895 5016
+ 4573 120
+ 119 4575
= 5018 5019
* 214 189
+ 5021 8
+ 5021 1
+ 5 5023
= 5022 5024
all 5025
spec 34 4301 191
spec 5026 17 5027
spec 5020 4671 5028
subst 5011 5012 4996 5017 5029
refl 5007
law 5031
subst 5010 5006 4996 5030 5032
+ 4573 4429
+ 138 4575
= 5034 5035
spec 5026 139 5027
spec 5036 4999 5037
subst 5005 5007 4997 5033 5038
= 4856 4575
= 4855 1
* 17 4923
* 119 4925
= 5043 1
+ 139 4671
+ 17 5045
spec 4479 4671 4485
* 17 1148
+ 1796 5048
* 119 1154
+ 4350 5050
= 5051 1
+ 17 5048
+ 119 5050
= 5054 120
= 5050 1
+ 67 4671
+ 4351 4848
+ 1 4848
= 5058 5059
refl 5057
law 5061
subst 5060 67 139 4359 5062
spec 4505 214 4506
subst 5056 5057 5045 5063 5064
refl 5053
law 5066
subst 5055 5048 5045 5065 5067
+ 1 5050
= 5051 5069
refl 5049
law 5071
subst 5070 1796 17 4365 5072
subst 5052 5053 5046 5068 5073
spec 4372 1148 4380
subst 5044 5049 5046 5074 5075
subst 5044 5046 5000 5047 5076
= 4855 1885
refl 4852
law 5079
subst 5078 4816 4923 4979 5080
subst 5041 5042 5000 5077 5081
refl 4853
law 5083
subst 5040 4852 5000 5082 5084
subst 4857 5001 4997 5039 5085
subst 4998 4853 4997 5086 5084
+ 4322 4868
spec 4327 4868 4334
+ 4322 4818
+ 4324 4849
= 5091 4325
refl 5090
law 5093
subst 5092 4818 4868 4895 5094
= 4850 4899
refl 4819
law 5097
subst 5096 125 4322 4412 5098
subst 4851 5090 5088 5095 5099
subst 4851 5088 4997 5089 5100
subst 4851 4997 4853 5087 5101
subst 4851 4853 4820 4995 5102
mp 4821 4847 5103
intro 5104
= 575 214
subst 5106 5 100 4727 191
mp 4817 5105 5107
mp 136 191 5108
intro 5109
gen 5110
mp 103 4259 5111
intro 5112
dne 5113
intro 5114
= 214 1
= 214 236
+ 214 0
= 1 5118
add0 207
law 5120
refl 4744
law 5122
subst 5119 4744 207 5121 5123
subst 5117 0 1 4743 5124
subst 5116 2534 119 191 5125
mp 4272 191 5126
intro 5127
mp 99 5115 5128
mp 37 191 5129
intro 5130
gen 5131
mp 4246 191 5132
intro 5133
dne 5134
mp 145 191 5135
intro 5136
mp 4248 4815 5137
intro 5138
dne 5139
intro 5140
intro 5141
gen 5142
gen 5143
gen 5144
gen 5145
mp 151 4243 5146
intro 5147
imp 124 80
= 126 125
= 25 119
imp 5151 80
all 5152
imp 5153 80
imp 4822 4253
imp 4252 5155
= 2534 17
imp 5157 80
all 5158
imp 5159 80
= 4262 126
= 119 5
imp 5161 5162
imp 5160 5163
all 5164
spec 131 5 191
spec 5165 17 5166
spec 5156 1 5167
= 2534 5
imp 5169 80
all 5170
imp 5171 80
imp 5172 80
= 8 207
imp 5174 80
all 5175
imp 5176 80
imp 5173 5177
spec 113 17 191
spec 5178 5 5179
mp 5149 5180 191
mp 5154 5168 5181
= 1 4284
subst 5183 125 126 191 4410
mp 5150 5182 5184
subst 4721 5 17 5185 4723
mp 37 191 5186
intro 5187
imp 4269 136
imp 4247 5189
= 236 17
imp 5191 80
all 5192
imp 5193 80
imp 5194 4827
all 5195
spec 131 17 191
spec 5196 5 5197
spec 5190 1 5198
mp 124 5199 191
mp 127 5200 191
mp 37 191 5201
intro 5202
mp 5149 5188 5203
intro 5204
dne 5205
intro 5206
gen 5207
gen 5208
gen 5209
mp 135 5148 5210
intro 5211
* 1 6
= 5213 0
subst 4738 120 17 191 4752
intro 5215
+ 61 1
= 5217 0
+ 142 1
= 5219 0
imp 5220 98
spec 117 61 191
spec 5221 1 5222
+ 142 5
= 5224 1
* 5 89
= 1 5226
mulS 1 5
law 5228
refl 5213
law 5230
subst 5227 5213 5217 5229 5231
subst 5225 5213 0 191 5232
mp 5218 5223 5233
mp 98 5216 5234
intro 5235
+ 4284 5213
+ 4284 0
= 5237 5238
+ 1 5226
= 5240 4392
= 5226 0
imp 5241 5242
s 119
* 17 5244
+ 1 5245
= 5246 13
= 5245 5
imp 5247 5248
all 5249
spec 46 5213 191
spec 5250 0 5251
spec 5243 4284 5252
+ 4835 5226
= 5254 1
* 120 6
* 238 89
= 5257 1
* 17 6
* 119 89
= 5260 1
+ 4835 0
= 1 5262
add0 4284
law 5264
refl 5238
law 5266
subst 5263 5238 4284 5265 5267
= 1 4835
refl 4284
law 5270
subst 5269 4284 5259 191 5271
subst 5261 4284 5238 5268 5272
* 1 89
= 5257 5274
refl 5256
law 5276
subst 5275 120 17 191 5277
subst 5258 5259 5238 5273 5278
+ 61 4324
+ 1 5280
= 1 5257
* 4345 4341
+ 51 17
* 1474 5284
= 5285 1
+ 1 61
+ 5287 4324
+ 5 142
+ 5289 1
+ 5 5219
= 5290 5291
spec 22 61 3420
spec 5292 4324 5293
* 1 4341
+ 5295 4342
* 5 5284
* 207 5284
+ 5297 5298
= 5299 1
+ 5287 4342
+ 5289 5298
= 5302 5290
= 5298 1
+ 119 138
spec 4686 138 4687
* 207 17
+ 2164 5307
= 5308 1
+ 207 5307
= 5310 2534
spec 4609 5 4610
refl 4355
law 5313
subst 5311 4351 138 5312 5314
+ 1 5307
= 5308 5316
refl 4352
law 5318
subst 5317 4350 119 4629 5319
subst 5309 4355 5305 5315 5320
spec 4636 5 4637
subst 5304 4352 5305 5321 5322
subst 5304 5305 4324 5306 5323
refl 5301
law 5325
subst 5303 4342 4324 5324 5326
+ 1 5298
= 5299 5328
= 5297 1
+ 52 61
+ 1498 142
+ 1 142
= 5332 5333
refl 5331
law 5335
subst 5334 52 1 1511 5336
* 5 4339
+ 1498 56
= 5338 5339
spec 71 1 191
spec 70 51 5341
spec 5340 5 5342
subst 5330 5331 5287 5337 5343
refl 5296
law 5345
subst 5329 5295 5287 5344 5346
subst 5300 5301 5288 5327 5347
* 1474 1
+ 56 4375
= 5349 5350
spec 76 119 1520
spec 5351 4341 5352
subst 5286 5296 5288 5348 5353
subst 5286 5288 5281 5294 5354
* 4345 6
* 1474 89
= 5357 5349
= 89 1
= 25 42
spec 15 5 191
spec 5360 51 5361
+ 17 51
= 1 5363
= 5363 1
+ 17 0
s 5366
= 5367 100
add0 5
law 5369
refl 4395
law 5371
subst 5368 4394 5 5370 5372
addS 5 0
law 5374
subst 5365 4395 6 5373 5375
refl 4389
law 5377
subst 5364 4389 6 5376 5378
subst 5359 4389 4341 5362 5379
refl 5356
law 5381
subst 5358 6 4341 5380 5382
spec 4686 1 4687
subst 5275 120 4345 5384 5277
subst 5258 5356 5283 5383 5385
subst 5258 5283 5281 5355 5386
subst 5282 5256 5281 5387 5277
+ 4324 5287
+ 4263 207
+ 5390 5289
= 5391 1
+ 61 119
+ 1 5393
+ 138 5394
+ 142 207
+ 5 5396
+ 4263 5397
= 5398 1
+ 138 5393
+ 1 5400
+ 4263 5396
+ 5 5402
= 5403 8
+ 4263 5219
+ 142 4781
= 5405 5406
+ 4301 8
+ 5 4570
= 5408 5409
all 5410
spec 34 138 191
spec 5411 61 5412
spec 5407 119 5413
refl 5401
law 5415
subst 5404 5400 5280 5414 5416
+ 5 4781
= 4330 5418
spec 5411 1 5412
spec 5419 5393 5420
subst 5399 5401 5281 5417 5421
+ 119 5287
+ 138 5423
+ 207 5289
+ 4263 5425
= 5426 4781
= 5425 1
+ 119 61
+ 1 5429
+ 207 142
+ 5 5431
= 5432 8
spec 4686 61 4687
refl 5430
law 5435
subst 5433 5429 5393 5434 5436
spec 4592 1 4593
spec 4482 61 5438
subst 5428 5430 5394 5437 5439
refl 5424
law 5441
subst 5427 5423 5394 5440 5442
+ 5390 1
+ 4263 2534
= 5444 5445
+ 4301 5
+ 5447 1
= 5448 5408
all 5449
spec 23 138 191
spec 5450 119 5451
spec 5446 5287 5452
subst 5392 5424 5395 5443 5453
subst 5392 5395 5281 5422 5454
+ 4324 5213
+ 5390 5226
= 5457 5444
= 5226 1
= 5226 56
subst 5460 6 4341 5380 5231
subst 5459 5295 5287 5344 5461
refl 5456
law 5463
subst 5458 5213 5287 5462 5464
= 5254 5240
= 4835 1
= 4835 4375
subst 5468 6 4341 5380 5271
subst 5467 4342 4324 5324 5469
refl 5237
law 5471
subst 5466 4284 4324 5470 5472
subst 5255 5456 5389 5465 5473
subst 5255 5389 5281 5455 5474
subst 5255 5281 5256 5388 5475
subst 5255 5256 5238 5279 5476
mp 5239 5253 5477
mp 5214 5236 5478
mp 136 191 5479
intro 5480
gen 5481
mp 123 191 5482
intro 5483
dne 5484
intro 5485
intro 5486
gen 5487
gen 5488
gen 5489
mp 132 5212 5490
intro 5491
+ 5 100
= 5493 0
= 100 0
imp 5494 5495
imp 116 5496
all 5497
= 4392 0
= 0 0
imp 5499 5500
ind 116
refl 0
law 5503
intro 5504
mp 5501 5502 5505
= 9 0
nz 8
law 5508
s 18
= 5510 1
+ 17 6
= 1 5512
addS 5 1
law 5514
refl 5493
law 5516
subst 5513 5493 9 5515 5517
subst 5511 5493 0 191 5518
mp 5507 5509 5519
intro 5520
dne 5521
intro 5522
intro 5523
gen 5524
mp 5498 5506 5525
gen 5526
mp 118 5492 5527
intro 5528
= 90 5
imp 5530 80
all 5531
imp 5532 80
imp 5533 80
= 8 89
imp 5535 80
all 5536
imp 5537 80
imp 5534 5538
all 5539
imp 113 5540
all 5541
imp 83 80
imp 115 80
all 5544
imp 5545 80
imp 5543 5546
all 5547
ind 113
spec 83 1 191
mp 83 191 5550
intro 5551
dne 5552
intro 5553
gen 5554
mp 5548 5549 5555
= 25 5244
imp 5557 80
all 5558
imp 5559 80
s 207
= 8 5561
imp 5562 80
all 5563
imp 5564 80
= 8 119
imp 5566 80
all 5567
imp 5568 80
spec 96 1 191
spec 95 17 5570
= 120 5
imp 5572 80
all 5573
imp 5574 80
imp 5575 80
spec 5178 1 191
+ 5244 1
= 5578 17
imp 5579 80
all 5580
imp 5581 80
+ 5561 1
= 5583 5
imp 5584 80
all 5585
imp 5586 80
= 5583 6
imp 5588 80
all 5589
imp 5590 80
imp 5172 5591
spec 96 17 191
spec 5592 1 5593
mp 5575 5594 191
subst 5587 100 5 4724 5595
mp 5582 191 5596
intro 5597
mp 5576 5577 5598
mp 5569 5571 5599
subst 5565 100 5 4724 5600
mp 5560 191 5601
intro 5602
gen 5603
mp 103 4259 5604
intro 5605
dne 5606
mp 5538 191 5607
intro 5608
= 8 5244
imp 5610 80
all 5611
imp 5612 80
spec 83 6 191
subst 5613 0 1 4743 5614
mp 5538 191 5615
intro 5616
mp 99 5609 5617
intro 5618
dne 5619
intro 5620
gen 5621
intro 5622
gen 5623
mp 5542 5556 5624
mp 114 5529 5625
intro 5626
imp 5495 80
= 6 100
imp 5629 80
all 5630
imp 5631 80
imp 5628 5632
imp 105 5633
all 5634
imp 5500 80
= 0 100
imp 5637 80
all 5638
imp 5639 80
imp 5636 5640
ind 105
mp 5500 191 5504
intro 5643
dne 5644
intro 5645
mp 5641 5642 5646
= 100 100
spec 5630 1 191
mp 5648 5649 4726
intro 5650
intro 5651
intro 5652
gen 5653
mp 5635 5647 5654
mp 106 5627 5655
intro 5656
= 5578 89
imp 5658 80
all 5659
imp 5660 80
spec 5659 1 191
+ 5244 5
= 5663 100
= 1 1453
refl 25
law 5666
subst 5665 25 5 191 5667
subst 4721 5 25 5668 4723
= 5663 1
+ 51 42
s 25
s 1453
= 1 5673
= 5673 1
+ 42 51
+ 5 119
+ 5677 51
= 5678 1
+ 1 5284
+ 5 4339
+ 51 8
= 5681 5682
spec 34 1 191
spec 33 51 5684
spec 5683 17 5685
+ 1 5363
+ 119 51
+ 5 5688
= 5689 8
spec 4346 51 4347
refl 5687
law 5692
subst 5690 5363 5284 5691 5693
+ 5677 1
= 5695 1160
spec 22 17 3420
spec 5696 51 5697
subst 5679 5687 5680 5694 5698
subst 5679 5680 5671 5686 5699
s 42
= 1 5678
+ 42 0
s 5703
+ 5677 0
s 5705
= 5706 100
add0 42
law 5708
refl 5704
law 5710
subst 5707 5703 42 5709 5711
addS 42 0
law 5713
subst 5679 5704 5701 5712 5714
refl 5676
law 5716
subst 5702 5676 5701 5715 5717
= 5673 100
spec 4346 1 4347
refl 5672
law 5721
subst 5719 25 42 5720 5722
subst 5675 5701 5676 5718 5723
subst 5675 5676 5671 5700 5724
subst 5674 5672 5671 5725 5722
+ 5284 1
+ 51 119
+ 5728 5
= 5729 1
+ 51 25
+ 51 1453
= 5732 4339
refl 5731
law 5734
subst 5733 25 42 5720 5735
+ 5728 1
+ 51 120
= 5737 5738
+ 4341 1
= 5740 5682
all 5741
spec 23 51 191
spec 5742 17 5743
spec 5739 1 5744
subst 5730 5731 5671 5736 5745
= 5663 13
= 5244 1
= 1 5688
= 5688 1
s 4746
= 5751 100
add0 17
law 5753
refl 5367
law 5755
subst 5752 5366 17 5754 5756
addS 17 0
law 5758
subst 5750 5367 89 5757 5759
refl 5363
law 5761
subst 5749 5363 89 5760 5762
subst 5748 5363 5284 5691 5763
refl 90
law 5765
subst 5747 89 5284 5764 5766
subst 5670 5727 5671 5746 5767
subst 5670 5671 5672 5726 5768
subst 5664 25 5 5669 5769
mp 91 5662 5770
intro 5771
mp 5661 191 5772
intro 5773
gen 5774
mp 87 191 5775
intro 5776
dne 5777
intro 5778
gen 5779
gen 5780
mp 97 5657 5781
intro 5782
spec 81 1 191
spec 3 1 191
mp 3 5784 5785
intro 5786
gen 5787
mp 84 5783 5788
intro 5789
+ 119 17
* 5791 5
= 5792 1
* 1 18
* 5 5791
= 5795 1
+ 139 61
+ 138 142
= 5798 1
+ 67 61
+ 4351 142
+ 4351 1
= 5801 5802
spec 63 1 191
spec 62 5 5804
refl 5800
law 5806
subst 5803 61 56 5805 5807
= 5798 5333
spec 62 17 5804
refl 5797
law 5811
subst 5809 139 67 5810 5812
subst 5799 5800 74 5808 5813
* 5 120
+ 138 56
= 5815 5816
spec 70 17 5341
spec 5817 5 5818
subst 5796 5797 74 5814 5819
* 5791 1
* 1 5791
= 5821 5822
spec 63 18 191
spec 5823 1 5824
subst 5793 5794 74 5820 5825
gen 5826
gen 5827
gen 5828
mp 78 5790 5829
intro 5830
* 17 5493
+ 66 125
= 5832 5833
imp 69 5834
all 5835
* 5 4392
* 5 0
+ 56 5838
= 5837 5839
ind 69
* 17 4394
= 5842 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5846 5847
* 17 0
= 1 5849
mul0 5
law 5851
refl 5838
law 5853
subst 5850 5838 0 5852 5854
refl 5845
law 5856
subst 5848 0 5838 5855 5857
= 1 5846
add0 56
law 5860
subst 5859 5845 56 5861 5857
subst 5844 5845 5839 5858 5862
= 5842 67
refl 5837
law 5865
subst 5864 4392 1 4398 5866
subst 5843 56 5839 5863 5867
mp 5840 5841 5868
* 119 5512
= 5870 1
* 17 9
* 119 5510
= 5873 1
+ 65 17
* 119 18
+ 5876 119
= 5877 1
+ 68 17
* 119 17
+ 5880 4351
+ 5881 119
= 5882 1
+ 67 17
+ 66 5884
+ 4351 119
+ 5880 5886
+ 5880 1
= 5887 5888
mulS 17 1
law 5890
subst 5183 125 5884 5891 4410
refl 5885
law 5893
subst 5889 5884 125 5892 5894
+ 5881 1
+ 5880 5802
= 5896 5897
* 207 119
+ 5899 5
+ 5900 1
+ 5899 8
= 5901 5902
all 5903
spec 23 66 191
spec 5904 67 5905
spec 5898 17 5906
subst 5883 5885 5833 5895 5907
= 5877 4345
refl 5875
law 5910
subst 5909 65 68 191 5911
subst 5878 5879 5833 5908 5912
mulS 17 8
law 5914
subst 5874 5875 5833 5913 5915
= 5870 1885
refl 5832
law 5918
subst 5917 5493 9 5515 5919
subst 5871 5872 5833 5916 5920
intro 5921
gen 5922
mp 5836 5869 5923
gen 5924
gen 5925
mp 72 5831 5926
intro 5927
* 100 5
= 126 5929
imp 62 5930
all 5931
= 1478 48
ind 62
= 5838 1
* 0 5
= 1 5936
spec 49 1 191
refl 48
law 5939
subst 5937 48 0 5938 5940
mul0 1
law 5942
subst 5935 0 48 5941 5943
mp 5933 5934 5944
= 5259 1
+ 56 5
+ 66 17
= 5948 1
+ 61 5
* 6 17
= 1 5951
spec 59 1 191
spec 58 5 5953
refl 5929
law 5955
subst 5952 5929 5950 5954 5956
= 5948 42
refl 5947
law 5959
subst 5958 56 61 191 5960
subst 5949 5950 5929 5957 5961
mulS 5 1
law 5963
subst 5946 5947 5929 5962 5964
intro 5965
gen 5966
mp 5932 5945 5967
gen 5968
mp 64 5928 5969
intro 5970
* 6 100
+ 126 100
= 5972 5973
imp 58 5974
all 5975
* 100 0
+ 1478 0
= 5977 5978
ind 58
* 6 0
= 5981 1
= 0 1
+ 5838 0
= 1 5984
add0 1478
law 5986
refl 5978
law 5988
subst 5985 5978 1478 5987 5989
= 1 5838
refl 1478
law 5992
subst 5991 1478 0 5943 5993
subst 5983 1478 5978 5990 5994
mul0 100
law 5996
subst 5982 0 5978 5995 5997
mp 5979 5980 5998
* 89 6
= 6000 1
+ 55 6
* 89 5
+ 6003 89
= 6004 1
+ 57 6
+ 66 5
+ 6007 89
= 6008 1
+ 57 5
s 6010
+ 6007 17
s 6012
= 6013 1
+ 5947 1
s 6015
+ 5948 5
s 6017
= 6018 1
+ 5947 100
+ 5948 6
+ 1 6
= 6021 6022
= 1 5259
refl 126
law 6025
subst 6024 126 5947 5964 6026
refl 6020
law 6028
subst 6023 5947 126 6027 6029
= 1 6021
addS 5947 1
law 6032
subst 6031 6020 6016 6033 6029
subst 6019 6020 5973 6030 6034
= 6013 100
+ 6007 1
+ 5847 5
= 6037 6038
+ 5880 5
+ 6040 1
+ 5888 5
= 6041 6042
all 6043
spec 29 56 191
spec 6044 1 6045
spec 6039 5 6046
refl 6011
law 6048
subst 6036 6010 6015 6047 6049
subst 6014 6016 5973 6035 6050
addS 57 5
law 6052
subst 6009 6011 5973 6051 6053
+ 1 89
= 6004 6055
refl 6002
law 6057
subst 6056 55 57 191 6058
subst 6005 6006 5973 6054 6059
mulS 6 1
law 6061
subst 6001 6002 5973 6060 6062
intro 6063
gen 6064
mp 5976 5999 6065
gen 6066
mp 60 5971 6067
intro 6068
= 1498 1
+ 1478 1
+ 5838 5
= 6072 1
= 6072 13
refl 6071
law 6075
subst 6074 1478 0 5943 6076
subst 6073 2 1 5785 6077
mulS 1 0
law 6079
subst 6070 6071 1 6078 6080
gen 6081
mp 54 6069 6082
intro 6083
* 0 100
= 6085 0
imp 49 6086
all 6087
* 0 0
= 6089 0
ind 49
mul0 0
law 6092
mp 6090 6091 6093
* 0 6
= 6095 1
+ 48 0
+ 5936 0
= 6098 1
add0 48
law 6100
subst 6099 48 0 191 6101
mulS 0 1
law 6103
subst 6096 6097 0 6102 6104
intro 6105
gen 6106
mp 6088 6094 6107
mp 50 6084 6108
intro 6109
= 120 25
imp 6111 136
= 2534 8
imp 6113 4826
all 6114
spec 40 17 191
spec 6115 5 6116
spec 6112 1 6117
= 1453 1
= 5677 1
spec 14 5 4387
subst 6120 13 8 6121 191
subst 6119 42 8 6122 5720
mp 36 6118 6123
intro 6124
gen 6125
gen 6126
gen 6127
mp 47 6110 6128
intro 6129
+ 17 100
= 6131 5493
imp 6132 37
imp 38 6133
all 6134
= 4394 4392
imp 6136 145
ind 38
= 17 1
= 5366 1
subst 6140 4392 1 4398 191
= 1 5366
refl 4394
law 6143
subst 6142 4394 5 5370 6144
subst 6139 4394 1 6141 6145
intro 6146
mp 6137 6138 6147
= 5672 9
inj 25 8
law 6150
+ 119 6
= 6152 1
subst 6153 5493 9 5515 191
= 1 6152
addS 17 1
law 6156
refl 6131
law 6158
subst 6155 6131 5672 6157 6159
subst 5675 6131 9 6154 6160
mp 6149 6151 6161
mp 36 191 6162
intro 6163
intro 6164
gen 6165
mp 6135 6148 6166
gen 6167
gen 6168
mp 41 6130 6169
intro 6170
+ 119 18
= 6172 1
+ 5791 5
= 6174 1
+ 5 17
+ 6176 1
+ 17 119
+ 6178 1
+ 17 120
= 6179 6180
spec 1456 17 1457
spec 6181 1 6182
= 6174 13
spec 4346 5 4347
refl 19
law 6186
subst 6184 18 6176 6185 6187
subst 6175 6177 31 6183 6188
= 1 6174
+ 5791 1
+ 119 25
= 6191 6192
+ 238 1
= 6194 4480
all 6195
spec 23 17 191
spec 6196 5 6197
spec 6193 1 6198
subst 6190 19 20 6199 6187
subst 6173 19 31 6189 6200
gen 6201
gen 6202
gen 6203
mp 35 6171 6204
intro 6205
+ 17 13
+ 1453 17
= 1 6208
spec 6196 1 6197
spec 1455 5 6210
refl 26
law 6212
subst 6209 26 6207 6211 6213
= 6172 120
spec 5360 1 5361
refl 20
law 6217
subst 6215 8 13 6216 6218
subst 6173 6207 26 6214 6219
subst 6175 20 26 6220 6199
gen 6221
gen 6222
gen 6223
mp 30 6206 6224
intro 6225
+ 18 100
+ 17 5493
= 6227 6228
imp 21 6229
all 6230
+ 8 0
+ 5 4392
= 6232 6233
ind 21
+ 18 0
= 6236 1
= 18 25
= 1 4394
refl 4392
law 6240
subst 6239 4392 1 4398 6241
refl 8
law 6243
subst 6238 1 4392 6242 6244
add0 8
law 6246
subst 6237 8 6233 6245 6247
mp 6234 6235 6248
+ 5791 6
= 6250 1
s 19
s 6174
= 6253 1
s 20
s 6172
= 6256 1
+ 17 9
+ 119 5510
= 6259 120
refl 6258
law 6261
subst 6260 9 5493 5518 6262
= 1 6259
addS 17 8
law 6265
subst 6264 6258 6255 6266 6262
subst 6257 6258 6228 6263 6267
= 6253 100
refl 6252
law 6270
subst 6269 19 20 191 6271
subst 6254 6255 6228 6268 6272
addS 18 1
law 6274
subst 6251 6252 6228 6273 6275
intro 6276
gen 6277
mp 6231 6249 6278
gen 6279
gen 6280
mp 24 6226 6281
intro 6282
+ 100 5
= 5493 6284
imp 14 6285
all 6286
= 4392 2
ind 14
= 4394 1
+ 0 5
= 1 6291
refl 2
law 6293
subst 6292 2 1 5785 6294
subst 6290 1 2 6295 4398
mp 6288 6289 6296
= 5512 1
s 13
+ 6 17
= 1 6300
spec 11 1 191
spec 10 5 6302
refl 6284
law 6304
subst 6301 6284 6299 6303 6305
= 5510 100
refl 9
law 6308
subst 6307 8 13 191 6309
subst 5511 6299 6284 6306 6310
subst 6298 9 6284 6311 5515
intro 6312
gen 6313
mp 6287 6297 6314
gen 6315
mp 16 6283 6316
intro 6317
+ 6 100
s 5493
= 6319 6320
imp 10 6321
all 6322
+ 100 0
= 6324 4393
ind 10
+ 6 0
= 6327 1
subst 5629 1 4392 6242 4726
add0 100
law 6330
subst 6328 100 4393 6329 6331
mp 6325 6326 6332
+ 89 6
= 6334 1
s 7
+ 89 5
s 6337
= 6338 1
s 9
s 5510
= 6341 100
refl 6340
law 6343
subst 6342 9 5493 5518 6344
= 6338 100
refl 6336
law 6347
subst 6346 7 9 191 6348
subst 6339 6340 6320 6345 6349
addS 6 1
law 6351
subst 6335 6336 6320 6350 6352
intro 6353
gen 6354
mp 6323 6333 6355
gen 6356
mp 12 6318 6357
intro 6358
+ 0 100
= 6360 100
imp 3 6361
all 6362
+ 0 0
= 6364 0
ind 3
add0 0
law 6367
mp 6365 6366 6368
+ 0 6
= 6370 1
s 2
s 6291
= 6373 100
refl 6372
law 6375
subst 6374 2 1 191 6376
addS 0 1
law 6378
subst 6371 6372 100 6377 6379
intro 6380
gen 6381
mp 6363 6369 6382
mp 4 6359 6383"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n2 + (n9 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n8 + ((n0 * n6) + (n1 * n7))))) → (((n4 + (n13 + ((n1 * n10) + (n0 * n11)))) = (n5 + (n12 + ((n0 * n10) + (n1 * n11))))) → (((n8 + n13) = (n9 + n12)) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n2 + (n5 + ((n1 * n14) + (n0 * n15)))) = (n3 + (n4 + ((n0 * n14) + (n1 * n15))))) → False)) → False) → False)) → False)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n2 + (n9 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n8 + ((n0 * n6) + (n1 * n7))))) → (((n4 + (n13 + ((n1 * n10) + (n0 * n11)))) = (n5 + (n12 + ((n0 * n10) + (n1 * n11))))) → (((n8 + n13) = (n9 + n12)) → (∃ n14 : Nat, (∃ n15 : Nat, ((n2 + (n5 + ((n1 * n14) + (n0 * n15)))) = (n3 + (n4 + ((n0 * n14) + (n1 * n15)))))))))))))))))))))))) :=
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
