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
  peanis_table% "v n7
v n0
v n4
v n3
* 2 3
v n5
v n2
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n6
v n1
* 5 3
* 2 6
+ 13 14
+ 12 15
+ 11 16
= 10 17
v n8
* 11 12
* 0 1
+ 20 21
+ 19 22
+ 3 23
v n9
* 0 12
* 11 1
+ 26 27
+ 25 28
+ 6 29
= 24 30
bot
imp 31 32
all 33
imp 34 32
imp 35 32
all 36
imp 37 32
imp 18 38
all 39
all 40
all 41
all 42
all 43
all 44
all 45
all 46"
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
v n7
v n5
* 153 119
v n6
* 155 1
+ 154 156
+ 152 157
+ 17 158
v n8
* 155 119
* 153 1
+ 161 162
+ 160 163
+ 5 164
= 159 165
imp 166 80
all 167
imp 168 80
* 155 5
* 152 1
+ 170 171
+ 160 172
+ 119 173
v n9
* 152 5
+ 176 156
+ 175 177
+ 17 178
= 174 179
imp 180 80
all 181
imp 182 80
imp 183 80
hyp
spec 184 17 185
v n4
* 187 17
+ 188 154
+ 155 189
+ 5 190
* 153 17
* 187 119
+ 192 193
+ 152 194
+ 1 195
= 191 196
spec 167 119 185
+ 193 192
+ 1 199
+ 152 200
* 201 0
+ 154 188
+ 5 203
+ 155 204
* 205 51
+ 202 206
* 205 0
* 201 51
+ 208 209
= 207 210
+ 191 210
+ 196 210
= 212 213
* 155 187
+ 154 215
+ 152 216
+ 17 217
+ 218 1
* 153 187
+ 161 220
+ 160 221
+ 5 222
+ 223 1
= 219 224
= 218 223
imp 225 226
* 152 153
+ 215 228
+ 160 229
+ 119 230
+ 231 1
= 232 8
= 231 5
imp 233 234
all 235
spec 40 191 185
spec 236 196 237
spec 227 210 238
mp 214 239 185
intro 240
+ 215 154
+ 17 242
+ 152 243
* 244 0
+ 220 161
+ 5 246
+ 160 247
* 248 51
+ 245 249
+ 218 250
= 251 1
+ 196 207
+ 223 250
= 224 254
* 248 0
* 244 51
+ 256 257
= 1 258
refl 207
law 260
subst 259 207 210 185 261
refl 213
law 263
subst 255 210 207 262 264
* 17 187
* 17 153
* 119 187
* 119 153
+ 155 152
+ 269 270
+ 268 271
+ 267 272
+ 266 273
+ 5 274
+ 1 275
+ 223 258
= 1 277
= 277 1
+ 268 152
+ 267 280
+ 1 281
+ 269 155
+ 266 283
+ 5 284
+ 282 285
* 119 155
* 187 153
+ 288 160
+ 287 289
+ 5 290
* 187 155
+ 292 152
+ 269 293
+ 17 294
+ 291 295
= 296 1
+ 281 285
+ 1 298
+ 290 295
+ 5 300
= 301 8
= 300 1
+ 266 272
+ 5 304
+ 267 305
+ 152 160
+ 292 307
+ 288 308
+ 269 309
+ 17 310
+ 287 311
= 312 1
+ 267 304
+ 5 314
+ 287 310
+ 17 316
= 317 25
+ 269 1
+ 287 319
+ 287 1
+ 269 321
= 320 322
* 187 152
+ 324 8
+ 324 1
+ 5 326
= 325 327
all 328
spec 34 267 185
spec 329 266 330
spec 323 272 331
refl 315
law 333
subst 318 314 274 332 334
+ 287 25
+ 17 321
= 336 337
spec 329 5 330
spec 338 304 339
subst 313 315 275 335 340
+ 280 285
+ 267 342
+ 289 295
+ 287 344
= 345 321
= 344 1
+ 266 271
+ 5 348
+ 268 349
+ 269 308
+ 17 351
+ 288 352
= 353 1
+ 268 348
+ 5 355
+ 288 351
+ 17 357
= 358 25
+ 288 319
+ 288 1
+ 269 361
= 360 362
* 153 155
+ 364 8
+ 364 1
+ 5 366
= 365 367
all 368
spec 34 268 185
spec 369 266 370
spec 363 271 371
refl 356
law 373
subst 359 355 304 372 374
+ 288 25
+ 17 361
= 376 377
spec 369 5 370
spec 378 348 379
subst 354 356 305 375 380
+ 152 285
+ 268 382
+ 160 295
+ 288 384
= 385 361
= 384 1
+ 152 284
+ 5 388
+ 160 294
+ 17 390
= 391 25
= 390 1
+ 152 283
+ 266 394
+ 160 293
+ 269 396
= 397 319
= 396 1
+ 152 155
+ 269 400
+ 160 152
+ 292 402
+ 292 1
= 403 404
+ 160 1
+ 1 160
= 406 407
spec 15 152 185
spec 408 155 409
refl 401
law 411
subst 405 400 270 410 412
+ 160 404
+ 292 406
= 414 415
+ 175 8
+ 175 1
+ 5 418
= 417 419
all 420
spec 34 152 185
spec 421 269 422
spec 416 155 423
subst 399 401 271 413 424
refl 395
law 426
subst 398 394 271 425 427
+ 160 319
+ 269 406
= 429 430
spec 421 266 422
spec 431 283 432
subst 393 395 348 428 433
refl 389
law 435
subst 392 388 348 434 436
+ 160 25
+ 17 406
= 438 439
spec 421 5 422
spec 440 284 441
subst 387 389 349 437 442
refl 383
law 444
subst 386 382 349 443 445
+ 289 1
+ 288 406
= 447 448
+ 364 5
+ 450 1
= 451 365
all 452
spec 23 268 185
spec 453 152 454
spec 449 285 455
subst 347 383 350 446 456
subst 347 350 305 381 457
refl 343
law 459
subst 346 342 305 458 460
+ 290 1
+ 287 447
= 462 463
+ 324 5
+ 465 1
= 466 325
all 467
spec 23 267 185
spec 468 280 469
spec 464 285 470
subst 303 343 306 461 471
subst 303 306 275 341 472
refl 299
law 474
subst 302 298 275 473 475
+ 291 1
+ 5 462
= 477 478
spec 23 1 185
spec 22 281 480
spec 479 285 481
subst 297 299 276 476 482
+ 282 207
+ 291 258
= 485 477
= 258 1
+ 0 285
spec 3 285 185
+ 0 206
+ 0 257
= 491 2
= 257 1
* 285 51
* 295 51
= 495 1
* 5 51
* 284 51
+ 497 498
* 17 51
* 294 51
+ 500 501
= 502 1
+ 5 498
+ 17 501
= 505 25
= 501 1
* 266 51
* 283 51
+ 508 509
* 269 51
* 293 51
+ 511 512
= 513 1
+ 266 509
+ 269 512
= 516 319
= 512 1
* 155 51
+ 511 519
* 292 51
* 152 51
+ 521 522
= 523 1
+ 269 519
+ 292 522
= 526 404
spec 53 155 185
refl 525
law 529
subst 527 519 155 528 530
+ 1 522
= 523 532
spec 53 269 185
refl 520
law 535
subst 533 511 269 534 536
subst 524 525 283 531 537
* 293 1
* 292 1
+ 540 171
= 539 541
* 153 152
+ 543 5
* 544 1
* 543 1
+ 546 56
= 545 547
all 548
spec 77 269 185
spec 549 155 550
spec 542 51 551
subst 518 520 283 538 552
refl 515
law 554
subst 517 509 283 553 555
+ 1 512
= 513 557
spec 53 266 185
refl 510
law 560
subst 558 508 266 559 561
subst 514 515 284 556 562
* 294 1
* 269 1
+ 565 539
= 564 566
+ 292 5
* 568 1
+ 540 56
= 569 570
all 571
spec 77 266 185
spec 572 283 573
spec 567 51 574
subst 507 510 284 563 575
refl 504
law 577
subst 506 498 284 576 578
+ 1 501
= 502 580
spec 53 5 185
refl 499
law 583
subst 581 497 5 582 584
subst 503 504 285 579 585
* 295 1
+ 67 564
= 587 588
+ 119 5
* 590 1
* 119 1
+ 592 56
= 591 593
all 594
spec 77 5 185
spec 595 284 596
spec 589 51 597
subst 496 499 285 586 598
= 257 52
= 244 1
+ 266 269
+ 5 602
+ 155 603
+ 269 292
+ 17 605
+ 152 606
= 607 1
+ 155 602
+ 5 609
+ 152 605
+ 17 611
= 612 25
= 611 1
+ 155 269
+ 266 615
+ 152 292
+ 269 617
= 618 319
+ 152 1
+ 1 152
= 620 621
spec 15 155 185
spec 622 269 623
refl 616
law 625
subst 619 615 283 624 626
+ 152 319
+ 269 620
= 628 629
+ 160 8
+ 5 406
= 631 632
all 633
spec 34 155 185
spec 634 266 635
spec 630 269 636
subst 614 616 284 627 637
refl 610
law 639
subst 613 609 284 638 640
+ 152 25
+ 17 620
= 642 643
spec 634 5 635
spec 644 602 645
subst 608 610 285 641 646
= 244 620
= 243 25
= 242 1
+ 269 266
+ 1 292
= 404 652
spec 15 269 185
spec 653 266 654
+ 269 188
+ 292 154
= 657 404
* 1 153
= 162 659
spec 63 187 185
spec 660 17 661
refl 656
law 663
subst 658 188 266 662 664
+ 1 154
= 242 666
* 1 155
= 156 668
spec 63 153 185
spec 669 119 670
refl 203
law 672
subst 667 154 269 671 673
subst 650 656 651 665 674
subst 650 651 602 655 675
refl 204
law 677
subst 649 203 602 676 678
refl 205
law 680
subst 648 204 603 679 681
subst 601 604 285 647 682
refl 206
law 684
subst 600 205 285 683 685
subst 493 494 285 599 686
refl 490
law 688
subst 492 206 285 687 689
+ 1 257
= 258 691
= 256 1
* 282 0
mul0 282
law 695
* 1 0
= 256 697
= 248 1
+ 267 268
+ 1 700
+ 152 701
+ 287 288
+ 5 703
+ 160 704
= 705 1
+ 152 700
+ 1 707
+ 160 703
+ 5 709
= 710 8
= 709 1
+ 152 268
+ 267 713
+ 160 288
+ 287 715
= 716 321
spec 408 268 409
refl 714
law 719
subst 717 713 280 718 720
+ 160 321
+ 287 406
= 722 723
spec 421 267 422
spec 724 268 725
subst 712 714 281 721 726
refl 708
law 728
subst 711 707 281 727 729
spec 421 1 422
spec 633 700 731
subst 706 708 282 730 732
= 248 406
= 247 8
= 246 1
+ 268 267
+ 1 288
= 361 738
spec 15 268 185
spec 739 267 740
+ 268 192
+ 288 161
= 743 361
spec 669 17 670
refl 742
law 746
subst 744 192 267 745 747
+ 1 161
= 246 749
spec 660 119 661
refl 199
law 752
subst 750 193 268 751 753
subst 736 742 737 748 754
subst 736 737 700 741 755
refl 200
law 757
subst 735 199 700 756 758
refl 201
law 760
subst 734 200 701 759 761
subst 699 702 282 733 762
refl 202
law 764
subst 698 201 282 763 765
subst 693 694 0 696 766
subst 692 202 0 767 261
subst 487 490 488 690 768
subst 487 488 285 489 769
refl 484
law 771
subst 486 207 285 770 772
+ 1 258
= 277 774
= 223 8
= 222 1
= 222 406
= 221 1
+ 267 193
+ 287 220
= 781 321
refl 780
law 783
subst 782 193 268 751 784
+ 1 220
= 221 786
refl 194
law 788
subst 787 192 267 745 789
subst 779 780 700 785 790
refl 195
law 792
subst 778 194 700 791 793
subst 777 707 281 727 794
refl 196
law 796
subst 776 195 281 795 797
refl 253
law 799
subst 775 196 282 798 800
subst 279 484 286 773 801
subst 279 286 276 483 802
subst 278 253 276 803 800
+ 285 282
+ 295 291
= 806 1
+ 1 274
+ 5 808
+ 119 8
+ 5 120
= 810 811
all 812
spec 34 5 185
spec 813 1 814
spec 32 274 815
+ 284 282
+ 5 817
+ 294 291
+ 17 819
= 820 25
= 819 1
+ 1 273
+ 266 823
+ 269 8
+ 5 319
= 825 826
+ 292 8
+ 5 404
= 828 829
all 830
spec 34 266 185
spec 831 1 832
spec 827 273 833
+ 283 282
+ 266 835
+ 293 291
+ 269 837
= 838 319
= 837 1
+ 268 270
+ 267 841
+ 1 842
+ 269 843
+ 288 307
+ 287 845
+ 5 846
+ 292 847
= 848 1
+ 269 842
+ 1 850
+ 292 846
+ 5 852
= 853 8
= 852 1
+ 269 841
+ 267 856
+ 292 845
+ 287 858
= 859 321
+ 292 361
+ 288 404
= 861 862
+ 543 8
+ 543 1
+ 5 865
= 864 866
all 867
spec 34 269 185
spec 868 268 869
spec 863 270 870
refl 857
law 872
subst 860 856 272 871 873
+ 292 321
+ 287 404
= 875 876
spec 868 267 869
spec 877 841 878
subst 855 857 273 874 879
refl 851
law 881
subst 854 850 273 880 882
spec 868 1 869
spec 830 842 884
subst 849 851 823 883 885
+ 155 282
+ 269 887
+ 152 291
+ 292 889
= 890 404
= 889 1
+ 155 281
+ 1 893
+ 152 290
+ 5 895
= 896 8
= 895 1
+ 155 280
+ 267 899
+ 152 289
+ 287 901
= 902 321
+ 152 361
+ 288 620
= 904 905
spec 634 268 635
spec 906 152 907
refl 900
law 909
subst 903 899 841 908 910
+ 152 321
+ 287 620
= 912 913
spec 634 267 635
spec 914 280 915
subst 898 900 842 911 916
refl 894
law 918
subst 897 893 842 917 919
+ 152 8
+ 5 620
= 921 922
spec 634 1 635
spec 923 281 924
subst 892 894 843 920 925
refl 888
law 927
subst 891 887 843 926 928
+ 293 1
+ 292 620
= 930 931
+ 544 1
= 933 864
all 934
spec 23 269 185
spec 935 155 936
spec 932 282 937
subst 840 888 844 929 938
subst 840 844 823 886 939
refl 836
law 941
subst 839 835 823 940 942
+ 294 1
+ 269 930
= 944 945
+ 568 1
= 947 828
all 948
spec 23 266 185
spec 949 283 950
spec 946 282 951
subst 822 836 824 943 952
subst 822 824 808 834 953
refl 818
law 955
subst 821 817 808 954 956
+ 295 1
+ 17 944
= 958 959
+ 590 1
= 961 810
all 962
spec 23 5 185
spec 963 284 964
spec 960 282 965
subst 807 818 809 957 966
subst 807 809 276 816 967
+ 285 210
+ 295 250
= 970 958
= 250 1
+ 0 282
spec 3 282 185
+ 0 209
+ 0 249
= 976 2
= 249 1
* 282 51
* 291 51
= 980 1
* 281 51
+ 52 982
* 290 51
+ 497 984
= 985 1
+ 1 982
+ 5 984
= 988 8
= 984 1
* 267 51
* 280 51
+ 991 992
* 287 51
* 289 51
+ 994 995
= 996 1
+ 267 992
+ 287 995
= 999 321
= 995 1
* 268 51
+ 1002 522
* 288 51
* 160 51
+ 1004 1005
= 1006 1
+ 268 522
+ 288 1005
= 1009 361
spec 53 152 185
refl 1008
law 1012
subst 1010 522 152 1011 1013
+ 1 1005
= 1006 1015
spec 53 268 185
refl 1003
law 1018
subst 1016 1002 268 1017 1019
subst 1007 1008 280 1014 1020
* 289 1
* 288 1
* 160 1
+ 1023 1024
= 1022 1025
* 450 1
* 364 1
+ 1028 56
= 1027 1029
all 1030
spec 77 268 185
spec 1031 152 1032
spec 1026 51 1033
subst 1001 1003 280 1021 1034
refl 998
law 1036
subst 1000 992 280 1035 1037
+ 1 995
= 996 1039
spec 53 267 185
refl 993
law 1042
subst 1040 991 267 1041 1043
subst 997 998 281 1038 1044
* 290 1
* 287 1
+ 1047 1022
= 1046 1048
* 465 1
* 324 1
+ 1051 56
= 1050 1052
all 1053
spec 77 267 185
spec 1054 280 1055
spec 1049 51 1056
subst 990 993 281 1045 1057
refl 987
law 1059
subst 989 982 281 1058 1060
+ 1 984
= 985 1062
spec 53 1 185
refl 983
law 1065
subst 1063 52 1 1064 1066
subst 986 987 282 1061 1067
* 291 1
+ 56 1046
= 1069 1070
spec 77 1 185
spec 76 281 1072
spec 1071 51 1073
subst 981 983 282 1068 1074
= 249 52
refl 209
law 1077
subst 1076 201 282 763 1078
subst 978 979 282 1075 1079
refl 975
law 1081
subst 977 209 282 1080 1082
+ 1 249
= 250 1084
= 245 1
* 285 0
mul0 285
law 1088
= 245 697
refl 208
law 1091
subst 1090 205 285 683 1092
subst 1086 1087 0 1089 1093
refl 210
law 1095
subst 1085 208 0 1094 1096
subst 972 975 973 1083 1097
subst 972 973 282 974 1098
refl 969
law 1100
subst 971 210 282 1099 1101
+ 1 250
= 251 1103
= 218 25
= 217 1
= 217 620
= 216 1
+ 266 154
+ 269 215
= 1110 319
refl 1109
law 1112
subst 1111 154 269 671 1113
+ 1 215
= 216 1115
refl 189
law 1117
subst 1116 188 266 662 1118
subst 1108 1109 602 1114 1119
refl 190
law 1121
subst 1107 189 602 1120 1122
subst 1106 609 284 638 1123
refl 191
law 1125
subst 1105 190 284 1124 1126
refl 212
law 1128
subst 1104 191 285 1127 1129
subst 252 969 805 1102 1130
subst 252 805 276 968 1131
subst 252 276 253 804 1132
subst 252 253 213 265 1133
mp 214 241 1134
intro 1135
+ 697 257
+ 245 52
= 1137 1138
= 1 248
subst 1140 201 205 185 761
+ 208 206
refl 1142
law 1143
subst 1139 205 201 1141 1144
mp 211 1136 1145
mp 197 198 1146
intro 1147
mp 169 186 1148
intro 1149
intro 1150
gen 1151
gen 1152
gen 1153
gen 1154
gen 1155
gen 1156
gen 1157
gen 1158
intro 1159
+ 187 1
= 1161 119
imp 1162 80
all 1163
imp 1164 80
imp 1165 80
= 120 187
imp 1167 80
all 1168
imp 1169 80
= 17 119
imp 1171 80
+ 139 138
+ 142 141
= 1173 1174
spec 105 1 185
mp 99 1176 185
+ 187 100
= 1178 153
* 119 100
+ 266 268
+ 1180 1181
+ 125 1181
= 1182 1183
= 1180 125
* 187 100
= 1186 1180
= 187 119
imp 1187 1188
* 153 100
= 1190 126
= 153 5
imp 1191 1192
all 1193
spec 134 119 185
spec 1194 17 1195
spec 1189 1 1196
* 187 6
+ 1198 1
* 119 6
+ 1200 1
= 1199 1201
= 1198 1200
imp 1202 1203
* 153 89
+ 1205 1
= 1206 8
= 1205 5
imp 1207 1208
all 1209
spec 40 1180 185
spec 1210 125 1211
spec 1204 1181 1212
mp 1184 1213 185
mp 1185 1197 1214
intro 1215
+ 269 288
+ 1198 1217
= 1218 1
* 119 1178
+ 266 1220
+ 153 6
* 187 1222
+ 269 1223
= 1224 1
* 17 1178
+ 268 1226
* 119 1222
+ 288 1228
= 1229 1
+ 17 1181
+ 139 1231
+ 1200 1217
= 1 1233
= 1233 1
+ 139 17
+ 1236 1181
+ 138 119
+ 1238 1
+ 138 120
= 1239 1240
+ 266 5
+ 1242 1
+ 266 8
= 1243 1244
all 1245
spec 23 139 185
spec 1246 17 1247
spec 1241 1181 1248
+ 1 1217
= 1233 1250
= 1200 1
+ 51 1
* 17 1253
+ 51 5
* 119 1255
= 1256 1
+ 17 139
+ 1 119
= 120 1259
spec 15 17 185
spec 1260 139 1261
+ 500 67
* 119 51
* 119 5
+ 1264 1265
= 1266 1
+ 17 67
+ 119 1265
= 1269 120
= 592 141
spec 63 17 185
spec 1271 1 1272
refl 1268
law 1274
subst 1270 67 139 1273 1275
+ 1 1265
= 1266 1277
spec 53 17 185
refl 1263
law 1280
subst 1278 500 17 1279 1281
subst 1267 1268 1258 1276 1282
* 119 1253
+ 1264 592
= 1284 1285
* 187 8
* 187 5
* 187 1
+ 1288 1289
= 1287 1290
all 1291
spec 71 17 185
spec 1292 51 1293
spec 1286 1 1294
subst 1257 1263 1258 1283 1295
subst 1257 1258 1236 1262 1296
= 1200 592
= 6 1
+ 1 51
spec 15 1 185
spec 14 51 1301
+ 5 51
= 1 1303
= 1303 1
+ 1 0
s 1306
+ 5 0
s 1308
= 1309 100
add0 1
law 1311
refl 1307
law 1313
subst 1310 1306 1 1312 1314
addS 1 0
law 1316
subst 1305 1307 100 1315 1317
refl 1300
law 1319
subst 1304 1300 100 1318 1320
subst 1299 1300 1253 1302 1321
refl 125
law 1323
subst 1298 100 1253 1322 1324
subst 1252 1254 1236 1297 1325
refl 1183
law 1327
subst 1251 125 1236 1326 1328
subst 1235 1237 1232 1249 1329
subst 1234 1183 1232 1330 1328
+ 17 266
+ 139 1332
+ 268 1333
+ 119 269
+ 138 1335
+ 288 1336
= 1337 1
+ 268 1332
+ 139 1339
+ 288 1335
+ 138 1341
+ 138 1
= 1342 1343
= 1341 1
+ 268 266
+ 17 1346
+ 288 269
+ 119 1348
= 1349 120
spec 739 266 740
refl 1347
law 1352
subst 1350 1346 1181 1351 1353
+ 288 120
+ 119 361
= 1355 1356
spec 369 17 370
spec 1357 266 1358
subst 1345 1347 1231 1354 1359
refl 1340
law 1361
subst 1344 1339 1231 1360 1362
+ 288 1343
+ 138 361
= 1364 1365
spec 369 139 370
spec 1366 1332 1367
subst 1338 1340 1232 1363 1368
= 1229 361
= 1228 1
+ 1 187
+ 51 1372
* 17 1373
+ 5 153
+ 51 1375
* 119 1376
= 1377 1
+ 139 266
+ 17 1379
+ 119 1343
= 1381 1240
+ 187 8
+ 5 1161
= 1383 1384
all 1385
spec 34 17 185
spec 1386 139 1387
spec 1382 266 1388
* 17 1372
+ 500 1390
* 119 1375
+ 1264 1392
= 1393 1
+ 17 1390
+ 119 1392
= 1396 120
= 1392 1
+ 67 266
+ 1265 269
+ 1 269
= 1400 1401
refl 1399
law 1403
subst 1402 67 139 1273 1404
* 119 8
+ 1265 592
= 1406 1407
spec 1292 1 1293
spec 1408 187 1409
subst 1398 1399 1379 1405 1410
refl 1395
law 1412
subst 1397 1390 1379 1411 1413
+ 1 1392
= 1393 1415
refl 1391
law 1417
subst 1416 500 17 1279 1418
subst 1394 1395 1380 1414 1419
spec 1286 1372 1294
subst 1378 1391 1380 1420 1421
subst 1378 1380 1333 1389 1422
= 1228 592
= 1222 1
+ 187 1253
+ 153 1255
= 1427 1
+ 51 1161
+ 153 5
+ 51 1430
= 1431 1253
+ 153 1
+ 1 153
= 1433 1434
spec 15 187 185
spec 1435 1 1436
refl 1429
law 1438
subst 1432 1161 1372 1437 1439
+ 153 1253
+ 51 1433
= 1441 1442
+ 155 8
+ 155 1
+ 5 1445
= 1444 1446
all 1447
spec 34 187 185
spec 1448 51 1449
spec 1443 1 1450
subst 1428 1429 1373 1440 1451
= 1222 1433
refl 1178
law 1454
subst 1453 100 1253 1322 1455
subst 1425 1426 1373 1452 1456
refl 1226
law 1458
subst 1424 1178 1373 1457 1459
subst 1371 1374 1333 1423 1460
refl 1227
law 1462
subst 1370 1226 1333 1461 1463
subst 1230 1334 1232 1369 1464
subst 1230 1232 1183 1331 1465
+ 269 1289
+ 288 592
= 1467 1468
= 1 1222
subst 1470 1178 153 185 1455
subst 1469 153 1178 1471 185
subst 1225 1227 1183 1466 1472
+ 119 268
+ 266 1474
+ 141 1475
= 1 1224
+ 141 1474
+ 266 1478
* 5 187
+ 1480 1
+ 269 1481
+ 1480 319
= 1482 1483
spec 831 141 832
spec 1484 1474 1485
= 1224 319
= 1223 1
* 119 1373
* 187 1376
= 1490 1
+ 141 268
+ 119 1492
+ 187 1481
+ 1480 1161
= 1494 1495
+ 153 8
+ 5 1433
= 1497 1498
all 1499
spec 34 119 185
spec 1500 141 1501
spec 1496 268 1502
* 119 1372
+ 1264 1504
* 187 51
* 187 1375
+ 1506 1507
= 1508 1
+ 119 1504
+ 187 1507
= 1511 1161
= 1507 1
+ 592 268
+ 1288 288
= 1515 738
* 1 187
= 1289 1517
spec 63 119 185
spec 1518 1 1519
refl 1514
law 1521
subst 1516 592 141 1520 1522
* 153 8
* 153 5
+ 1525 162
= 1524 1526
all 1527
spec 71 119 185
spec 1528 1 1529
spec 1291 187 1530
subst 1513 1514 1492 1523 1531
refl 1510
law 1533
subst 1512 1504 1492 1532 1534
+ 1 1507
= 1508 1536
spec 53 119 185
refl 1505
law 1539
subst 1537 1264 119 1538 1540
subst 1509 1510 1493 1535 1541
* 187 1253
+ 1506 1289
= 1543 1544
spec 1528 51 1529
spec 1545 1372 1546
subst 1491 1505 1493 1542 1547
subst 1491 1493 1478 1503 1548
= 1223 1289
refl 1220
law 1551
subst 1550 1178 1373 1457 1552
subst 1488 1489 1478 1549 1553
refl 1221
law 1555
subst 1487 1220 1478 1554 1556
subst 1225 1479 1476 1486 1557
subst 1477 1221 1476 1558 1556
+ 141 119
+ 1560 1181
+ 1480 187
+ 1562 1217
= 1563 1
+ 119 1181
+ 141 1565
+ 187 1217
+ 1480 1567
= 1568 1481
+ 187 319
+ 269 1161
= 1570 1571
spec 1500 266 1501
spec 1572 268 1573
refl 1566
law 1575
subst 1569 1565 1475 1574 1576
+ 1562 1
= 1578 1495
+ 267 5
+ 1580 1
+ 267 8
= 1581 1582
all 1583
spec 23 141 185
spec 1584 119 1585
spec 1579 1181 1586
subst 1564 1566 1476 1577 1587
= 1218 1250
= 1198 1
* 187 1255
= 1591 1
+ 119 141
= 1161 1372
spec 15 119 185
spec 1594 141 1595
+ 1506 1288
= 1597 1
+ 119 592
+ 187 1288
= 1600 1161
refl 1599
law 1602
subst 1601 592 141 1520 1603
+ 1 1288
= 1597 1605
refl 1285
law 1607
subst 1606 1264 119 1538 1608
subst 1598 1599 1593 1604 1609
spec 1545 1 1546
subst 1592 1285 1593 1610 1611
subst 1592 1593 1560 1596 1612
= 1198 1289
refl 1180
law 1615
subst 1614 100 1253 1322 1616
subst 1590 1284 1560 1613 1617
refl 1182
law 1619
subst 1589 1180 1560 1618 1620
subst 1219 1561 1476 1588 1621
subst 1219 1476 1221 1559 1622
subst 1219 1221 1183 1473 1623
mp 1184 1216 1624
intro 1625
= 1433 155
= 1 6
= 1 17
refl 5
law 1630
subst 1629 5 100 185 1631
refl 100
law 1633
subst 1628 100 5 1632 1634
subst 1627 5 100 1635 185
mp 1179 1626 1636
mp 136 185 1637
intro 1638
gen 1639
mp 103 1177 1640
intro 1641
dne 1642
intro 1643
= 119 187
= 187 1
= 187 1161
= 1 5
refl 1
law 1649
subst 1648 1 0 185 1650
+ 187 0
= 1 1652
+ 119 0
add0 119
law 1655
refl 1654
law 1657
subst 1653 1654 119 1656 1658
subst 1647 0 1 1651 1659
subst 1646 120 187 185 1660
mp 1645 185 1661
intro 1662
mp 99 1644 1663
mp 37 185 1664
intro 1665
gen 1666
mp 1169 185 1667
intro 1668
dne 1669
intro 1670
+ 138 266
= 1672 1
+ 266 138
= 1674 1
* 17 119
+ 1676 1480
= 1 1677
+ 1676 1
+ 1 1676
= 1679 1680
spec 15 142 185
spec 1681 141 1682
refl 1174
law 1684
subst 1678 1174 143 1683 1685
subst 1675 143 1174 1686 185
= 1 1674
+ 266 1
+ 1 266
= 1689 1690
spec 15 138 185
spec 1691 139 1692
refl 140
law 1694
subst 1688 140 1173 1693 1695
subst 1673 140 1174 1687 1696
mp 1175 1671 1697
intro 1698
= 1 119
refl 17
law 1701
subst 1700 17 119 185 1702
mp 136 185 1703
intro 1704
mp 1172 1699 1705
intro 1706
= 1433 5
imp 1708 80
all 1709
imp 1710 80
imp 1711 80
= 8 153
imp 1713 80
all 1714
imp 1715 80
imp 1712 1716
spec 113 119 185
spec 1717 17 1718
mp 1166 1719 185
mp 1170 1707 1720
mp 145 185 1721
intro 1722
+ 153 100
= 1724 187
+ 269 267
+ 125 1726
+ 1180 1726
= 1727 1728
= 125 1180
= 1180 1186
imp 1731 1645
= 1186 126
= 187 5
imp 1733 1734
all 1735
spec 134 17 185
spec 1736 119 1737
spec 1732 1 1738
= 1201 1199
= 1200 1198
imp 1740 1741
* 187 89
+ 1743 1
= 1744 8
= 1743 5
imp 1745 1746
all 1747
spec 40 125 185
spec 1748 1180 1749
spec 1742 1726 1750
mp 1729 1751 185
mp 1730 1739 1752
subst 1700 17 119 1753 1702
intro 1754
+ 292 287
+ 1200 1756
= 1757 1
* 17 1724
+ 269 1759
+ 155 6
* 119 1761
+ 292 1762
= 1763 1
* 119 1724
+ 267 1765
* 187 1761
+ 287 1767
= 1768 1
+ 267 1335
+ 141 1770
+ 1198 1756
= 1 1772
= 1772 1
+ 267 269
+ 1560 1775
+ 287 292
+ 1562 1777
= 1778 1
+ 119 1775
+ 141 1780
+ 187 1777
+ 1480 1782
= 1783 1481
+ 187 321
+ 287 1161
= 1785 1786
spec 1500 267 1501
spec 1787 269 1788
refl 1781
law 1790
subst 1784 1780 1770 1789 1791
spec 1579 1775 1586
subst 1779 1781 1771 1792 1793
+ 1560 1726
+ 1562 1756
= 1796 1578
spec 653 267 654
refl 1795
law 1799
subst 1797 1726 1775 1798 1800
+ 1 1756
= 1772 1802
refl 1728
law 1804
subst 1803 1180 1560 1618 1805
subst 1774 1795 1776 1801 1806
subst 1774 1776 1771 1794 1807
subst 1773 1728 1771 1808 1805
+ 141 1335
+ 267 1810
+ 287 1481
+ 1480 321
= 1812 1813
spec 329 141 330
spec 1814 1335 1815
= 1768 321
= 1767 1
+ 51 1434
* 119 1819
+ 5 155
+ 51 1821
* 187 1822
= 1823 1
+ 141 269
+ 119 1825
spec 1496 269 1502
* 119 1434
+ 1264 1828
* 187 1821
+ 1506 1830
= 1831 1
+ 119 1828
+ 187 1830
= 1834 1161
= 1830 1
+ 592 269
+ 1288 292
= 1838 652
refl 1837
law 1840
subst 1839 592 141 1520 1841
spec 1291 153 1530
subst 1836 1837 1825 1842 1843
refl 1833
law 1845
subst 1835 1828 1825 1844 1846
+ 1 1830
= 1831 1848
refl 1829
law 1850
subst 1849 1264 119 1538 1851
subst 1832 1833 1826 1847 1852
spec 1545 1434 1546
subst 1824 1829 1826 1853 1854
subst 1824 1826 1810 1827 1855
= 1767 1289
= 1761 1
+ 155 1255
= 1859 1
+ 155 5
+ 51 1861
= 1862 1253
+ 1 155
= 1445 1864
spec 15 153 185
spec 1865 1 1866
refl 1442
law 1868
subst 1863 1433 1434 1867 1869
+ 155 1253
+ 51 1445
= 1871 1872
all 923
spec 34 153 185
spec 1874 51 1875
spec 1873 1 1876
subst 1860 1442 1819 1870 1877
= 1761 1445
refl 1724
law 1880
subst 1879 100 1253 1322 1881
subst 1858 1441 1819 1878 1882
refl 1765
law 1884
subst 1857 1724 1819 1883 1885
subst 1818 1820 1810 1856 1886
refl 1766
law 1888
subst 1817 1765 1810 1887 1889
subst 1769 1811 1771 1816 1890
subst 1769 1771 1728 1809 1891
+ 292 592
+ 287 1289
= 1893 1894
= 1 1761
subst 1896 1724 187 185 1881
subst 1895 187 1724 1897 185
subst 1764 1766 1728 1892 1898
+ 17 1775
+ 139 1900
= 1 1763
+ 17 267
+ 139 1903
+ 269 1904
+ 119 287
+ 138 1906
+ 292 1907
= 1908 1
+ 269 1903
+ 139 1910
+ 292 1906
+ 138 1912
= 1913 1343
= 1912 1
+ 17 1726
+ 119 1756
= 1917 120
refl 1916
law 1919
subst 1918 1726 1775 1798 1920
+ 292 120
+ 119 404
= 1922 1923
spec 868 17 869
spec 1924 267 1925
subst 1915 1916 1900 1921 1926
refl 1911
law 1928
subst 1914 1910 1900 1927 1929
+ 292 1343
+ 138 404
= 1931 1932
spec 868 139 869
spec 1933 1903 1934
subst 1909 1911 1901 1930 1935
= 1763 404
= 1762 1
* 17 1819
* 119 1822
= 1940 1
+ 139 267
+ 17 1942
spec 1382 267 1388
* 17 1434
+ 500 1945
* 119 1821
+ 1264 1947
= 1948 1
+ 17 1945
+ 119 1947
= 1951 120
= 1947 1
+ 67 267
+ 1265 287
+ 1 287
= 1955 1956
refl 1954
law 1958
subst 1957 67 139 1273 1959
spec 1408 153 1409
subst 1953 1954 1942 1960 1961
refl 1950
law 1963
subst 1952 1945 1942 1962 1964
+ 1 1947
= 1948 1966
refl 1946
law 1968
subst 1967 500 17 1279 1969
subst 1949 1950 1943 1965 1970
spec 1286 1434 1294
subst 1941 1946 1943 1971 1972
subst 1941 1943 1904 1944 1973
= 1762 592
refl 1759
law 1976
subst 1975 1724 1819 1883 1977
subst 1938 1939 1904 1974 1978
refl 1760
law 1980
subst 1937 1759 1904 1979 1981
subst 1764 1905 1901 1936 1982
subst 1902 1760 1901 1983 1981
+ 1236 1775
spec 1241 1775 1248
+ 1236 1726
+ 1238 1756
= 1988 1239
refl 1987
law 1990
subst 1989 1726 1775 1798 1991
= 1757 1802
refl 1727
law 1994
subst 1993 125 1236 1326 1995
subst 1758 1987 1985 1992 1996
subst 1758 1985 1901 1986 1997
subst 1758 1901 1760 1984 1998
subst 1758 1760 1728 1899 1999
mp 1729 1755 2000
intro 2001
= 1445 153
subst 2003 5 100 1635 185
mp 1725 2002 2004
mp 136 185 2005
intro 2006
gen 2007
mp 103 1177 2008
intro 2009
dne 2010
intro 2011
= 153 1
= 153 1433
+ 153 0
= 1 2015
add0 187
law 2017
refl 1652
law 2019
subst 2016 1652 187 2018 2020
subst 2014 0 1 1651 2021
subst 2013 1161 119 185 2022
mp 1188 185 2023
intro 2024
mp 99 2012 2025
mp 37 185 2026
intro 2027
gen 2028
mp 1164 185 2029
intro 2030
dne 2031
mp 145 185 2032
intro 2033
mp 1166 1723 2034
intro 2035
dne 2036
intro 2037
intro 2038
gen 2039
gen 2040
gen 2041
gen 2042
mp 151 1160 2043
intro 2044
imp 124 80
= 126 125
= 25 119
imp 2048 80
all 2049
imp 2050 80
imp 1730 1171
imp 1170 2052
= 1161 17
imp 2054 80
all 2055
imp 2056 80
= 1180 126
= 119 5
imp 2058 2059
imp 2057 2060
all 2061
spec 131 5 185
spec 2062 17 2063
spec 2053 1 2064
= 1161 5
imp 2066 80
all 2067
imp 2068 80
imp 2069 80
= 8 187
imp 2071 80
all 2072
imp 2073 80
imp 2070 2074
spec 113 17 185
spec 2075 5 2076
mp 2046 2077 185
mp 2051 2065 2078
= 1 1200
subst 2080 125 126 185 1324
mp 2047 2079 2081
subst 1629 5 17 2082 1631
mp 37 185 2083
intro 2084
imp 1185 136
imp 1165 2086
= 1433 17
imp 2088 80
all 2089
imp 2090 80
imp 2091 1735
all 2092
spec 131 17 185
spec 2093 5 2094
spec 2087 1 2095
mp 124 2096 185
mp 127 2097 185
mp 37 185 2098
intro 2099
mp 2046 2085 2100
intro 2101
dne 2102
intro 2103
gen 2104
gen 2105
gen 2106
mp 135 2045 2107
intro 2108
* 1 6
= 2110 0
subst 1646 120 17 185 1660
intro 2112
+ 61 1
= 2114 0
+ 142 1
= 2116 0
imp 2117 98
spec 117 61 185
spec 2118 1 2119
+ 142 5
= 2121 1
* 5 89
= 1 2123
mulS 1 5
law 2125
refl 2110
law 2127
subst 2124 2110 2114 2126 2128
subst 2122 2110 0 185 2129
mp 2115 2120 2130
mp 98 2113 2131
intro 2132
+ 1200 2110
+ 1200 0
= 2134 2135
+ 1 2123
= 2137 1306
= 2123 0
imp 2138 2139
s 119
* 17 2141
+ 1 2142
= 2143 13
= 2142 5
imp 2144 2145
all 2146
spec 46 2110 185
spec 2147 0 2148
spec 2140 1200 2149
+ 1743 2123
= 2151 1
* 120 6
+ 187 5
* 2154 89
= 2155 1
* 17 6
* 119 89
= 2158 1
+ 1743 0
= 1 2160
add0 1200
law 2162
refl 2135
law 2164
subst 2161 2135 1200 2163 2165
= 1 1743
refl 1200
law 2168
subst 2167 1200 2157 185 2169
subst 2159 1200 2135 2166 2170
* 1 89
= 2155 2172
refl 2153
law 2174
subst 2173 120 17 185 2175
subst 2156 2157 2135 2171 2176
+ 61 1238
+ 1 2178
= 1 2155
* 1259 1255
+ 5 187
+ 51 17
* 2182 2183
= 2184 1
+ 1 61
+ 2186 1238
+ 5 142
+ 2188 1
+ 5 2116
= 2189 2190
spec 22 61 480
spec 2191 1238 2192
* 1 1255
+ 2194 1256
* 5 2183
* 187 2183
+ 2196 2197
= 2198 1
+ 2186 1256
+ 2188 2197
= 2201 2189
= 2197 1
+ 119 138
spec 1594 138 1595
+ 1506 188
= 2206 1
+ 187 188
= 2208 1161
spec 1518 5 1519
refl 1269
law 2211
subst 2209 1265 138 2210 2212
+ 1 188
= 2206 2214
refl 1266
law 2216
subst 2215 1264 119 1538 2217
subst 2207 1269 2204 2213 2218
spec 1545 5 1546
subst 2203 1266 2204 2219 2220
subst 2203 2204 1238 2205 2221
refl 2200
law 2223
subst 2202 1256 1238 2222 2224
+ 1 2197
= 2198 2226
= 2196 1
+ 52 61
+ 497 142
+ 1 142
= 2230 2231
refl 2229
law 2233
subst 2232 52 1 1064 2234
* 5 1253
+ 497 56
= 2236 2237
spec 71 1 185
spec 70 51 2239
spec 2238 5 2240
subst 2228 2229 2186 2235 2241
refl 2195
law 2243
subst 2227 2194 2186 2242 2244
subst 2199 2200 2187 2225 2245
* 2182 1
+ 56 1289
= 2247 2248
spec 76 119 1072
spec 2249 1255 2250
subst 2185 2195 2187 2246 2251
subst 2185 2187 2179 2193 2252
* 1259 6
* 2182 89
= 2255 2247
= 89 1
= 25 42
spec 15 5 185
spec 2258 51 2259
+ 17 51
= 1 2261
= 2261 1
+ 17 0
s 2264
= 2265 100
add0 5
law 2267
refl 1309
law 2269
subst 2266 1308 5 2268 2270
addS 5 0
law 2272
subst 2263 1309 6 2271 2273
refl 1303
law 2275
subst 2262 1303 6 2274 2276
subst 2257 1303 1255 2260 2277
refl 2254
law 2279
subst 2256 6 1255 2278 2280
spec 1594 1 1595
subst 2173 120 1259 2282 2175
subst 2156 2254 2181 2281 2283
subst 2156 2181 2179 2253 2284
subst 2180 2153 2179 2285 2175
+ 1238 2186
+ 266 187
+ 2288 2188
= 2289 1
+ 61 119
+ 1 2291
+ 138 2292
+ 142 187
+ 5 2294
+ 266 2295
= 2296 1
+ 138 2291
+ 1 2298
+ 266 2294
+ 5 2300
= 2301 8
+ 266 2116
+ 142 1689
= 2303 2304
all 827
spec 34 138 185
spec 2306 61 2307
spec 2305 119 2308
refl 2299
law 2310
subst 2302 2298 2178 2309 2311
+ 5 1689
= 1244 2313
spec 2306 1 2307
spec 2314 2291 2315
subst 2297 2299 2179 2312 2316
+ 119 2186
+ 138 2318
+ 187 2188
+ 266 2320
= 2321 1689
= 2320 1
+ 119 61
+ 1 2324
+ 187 142
+ 5 2326
= 2327 8
spec 1594 61 1595
refl 2325
law 2330
subst 2328 2324 2291 2329 2331
spec 1500 1 1501
spec 1385 61 2333
subst 2323 2325 2292 2332 2334
refl 2319
law 2336
subst 2322 2318 2292 2335 2337
+ 2288 1
+ 266 1161
= 2339 2340
+ 269 5
+ 2342 1
= 2343 825
all 2344
spec 23 138 185
spec 2345 119 2346
spec 2341 2186 2347
subst 2290 2319 2293 2338 2348
subst 2290 2293 2179 2317 2349
+ 1238 2110
+ 2288 2123
= 2352 2339
= 2123 1
= 2123 56
subst 2355 6 1255 2278 2128
subst 2354 2194 2186 2242 2356
refl 2351
law 2358
subst 2353 2110 2186 2357 2359
= 2151 2137
= 1743 1
= 1743 1289
subst 2363 6 1255 2278 2169
subst 2362 1256 1238 2222 2364
refl 2134
law 2366
subst 2361 1200 1238 2365 2367
subst 2152 2351 2287 2360 2368
subst 2152 2287 2179 2350 2369
subst 2152 2179 2153 2286 2370
subst 2152 2153 2135 2177 2371
mp 2136 2150 2372
mp 2111 2133 2373
mp 136 185 2374
intro 2375
gen 2376
mp 123 185 2377
intro 2378
dne 2379
intro 2380
intro 2381
gen 2382
gen 2383
gen 2384
mp 132 2109 2385
intro 2386
+ 5 100
= 2388 0
= 100 0
imp 2389 2390
imp 116 2391
all 2392
= 1306 0
= 0 0
imp 2394 2395
ind 116
refl 0
law 2398
intro 2399
mp 2396 2397 2400
= 9 0
nz 8
law 2403
s 18
= 2405 1
+ 17 6
= 1 2407
addS 5 1
law 2409
refl 2388
law 2411
subst 2408 2388 9 2410 2412
subst 2406 2388 0 185 2413
mp 2402 2404 2414
intro 2415
dne 2416
intro 2417
intro 2418
gen 2419
mp 2393 2401 2420
gen 2421
mp 118 2387 2422
intro 2423
= 90 5
imp 2425 80
all 2426
imp 2427 80
imp 2428 80
= 8 89
imp 2430 80
all 2431
imp 2432 80
imp 2429 2433
all 2434
imp 113 2435
all 2436
imp 83 80
imp 115 80
all 2439
imp 2440 80
imp 2438 2441
all 2442
ind 113
spec 83 1 185
mp 83 185 2445
intro 2446
dne 2447
intro 2448
gen 2449
mp 2443 2444 2450
= 25 2141
imp 2452 80
all 2453
imp 2454 80
s 187
= 8 2456
imp 2457 80
all 2458
imp 2459 80
= 8 119
imp 2461 80
all 2462
imp 2463 80
spec 96 1 185
spec 95 17 2465
= 120 5
imp 2467 80
all 2468
imp 2469 80
imp 2470 80
spec 2075 1 185
+ 2141 1
= 2473 17
imp 2474 80
all 2475
imp 2476 80
+ 2456 1
= 2478 5
imp 2479 80
all 2480
imp 2481 80
= 2478 6
imp 2483 80
all 2484
imp 2485 80
imp 2069 2486
spec 96 17 185
spec 2487 1 2488
mp 2470 2489 185
subst 2482 100 5 1632 2490
mp 2477 185 2491
intro 2492
mp 2471 2472 2493
mp 2464 2466 2494
subst 2460 100 5 1632 2495
mp 2455 185 2496
intro 2497
gen 2498
mp 103 1177 2499
intro 2500
dne 2501
mp 2433 185 2502
intro 2503
= 8 2141
imp 2505 80
all 2506
imp 2507 80
spec 83 6 185
subst 2508 0 1 1651 2509
mp 2433 185 2510
intro 2511
mp 99 2504 2512
intro 2513
dne 2514
intro 2515
gen 2516
intro 2517
gen 2518
mp 2437 2451 2519
mp 114 2424 2520
intro 2521
imp 2390 80
= 6 100
imp 2524 80
all 2525
imp 2526 80
imp 2523 2527
imp 105 2528
all 2529
imp 2395 80
= 0 100
imp 2532 80
all 2533
imp 2534 80
imp 2531 2535
ind 105
mp 2395 185 2399
intro 2538
dne 2539
intro 2540
mp 2536 2537 2541
= 100 100
spec 2525 1 185
mp 2543 2544 1634
intro 2545
intro 2546
intro 2547
gen 2548
mp 2530 2542 2549
mp 106 2522 2550
intro 2551
= 2473 89
imp 2553 80
all 2554
imp 2555 80
spec 2554 1 185
+ 2141 5
= 2558 100
= 1 590
refl 25
law 2561
subst 2560 25 5 185 2562
subst 1629 5 25 2563 1631
= 2558 1
+ 51 42
s 25
s 590
= 1 2568
= 2568 1
+ 42 51
+ 5 119
+ 2572 51
= 2573 1
+ 1 2183
+ 5 1253
+ 51 8
= 2576 2577
spec 34 1 185
spec 33 51 2579
spec 2578 17 2580
+ 1 2261
+ 119 51
+ 5 2583
= 2584 8
spec 1260 51 1261
refl 2582
law 2587
subst 2585 2261 2183 2586 2588
+ 2572 1
= 2590 811
spec 22 17 480
spec 2591 51 2592
subst 2574 2582 2575 2589 2593
subst 2574 2575 2566 2581 2594
s 42
= 1 2573
+ 42 0
s 2598
+ 2572 0
s 2600
= 2601 100
add0 42
law 2603
refl 2599
law 2605
subst 2602 2598 42 2604 2606
addS 42 0
law 2608
subst 2574 2599 2596 2607 2609
refl 2571
law 2611
subst 2597 2571 2596 2610 2612
= 2568 100
spec 1260 1 1261
refl 2567
law 2616
subst 2614 25 42 2615 2617
subst 2570 2596 2571 2613 2618
subst 2570 2571 2566 2595 2619
subst 2569 2567 2566 2620 2617
+ 2183 1
+ 51 119
+ 2623 5
= 2624 1
+ 51 25
+ 51 590
= 2627 1253
refl 2626
law 2629
subst 2628 25 42 2615 2630
+ 2623 1
+ 51 120
= 2632 2633
+ 1255 1
= 2635 2577
all 2636
spec 23 51 185
spec 2637 17 2638
spec 2634 1 2639
subst 2625 2626 2566 2631 2640
= 2558 13
= 2141 1
= 1 2583
= 2583 1
s 1654
= 2646 100
add0 17
law 2648
refl 2265
law 2650
subst 2647 2264 17 2649 2651
addS 17 0
law 2653
subst 2645 2265 89 2652 2654
refl 2261
law 2656
subst 2644 2261 89 2655 2657
subst 2643 2261 2183 2586 2658
refl 90
law 2660
subst 2642 89 2183 2659 2661
subst 2565 2622 2566 2641 2662
subst 2565 2566 2567 2621 2663
subst 2559 25 5 2564 2664
mp 91 2557 2665
intro 2666
mp 2556 185 2667
intro 2668
gen 2669
mp 87 185 2670
intro 2671
dne 2672
intro 2673
gen 2674
gen 2675
mp 97 2552 2676
intro 2677
spec 81 1 185
spec 3 1 185
mp 3 2679 2680
intro 2681
gen 2682
mp 84 2678 2683
intro 2684
+ 119 17
* 2686 5
= 2687 1
* 1 18
* 5 2686
= 2690 1
+ 139 61
+ 138 142
= 2693 1
+ 67 61
+ 1265 142
+ 1265 1
= 2696 2697
spec 63 1 185
spec 62 5 2699
refl 2695
law 2701
subst 2698 61 56 2700 2702
= 2693 2231
spec 62 17 2699
refl 2692
law 2706
subst 2704 139 67 2705 2707
subst 2694 2695 74 2703 2708
* 5 120
+ 138 56
= 2710 2711
spec 70 17 2239
spec 2712 5 2713
subst 2691 2692 74 2709 2714
* 2686 1
* 1 2686
= 2716 2717
spec 63 18 185
spec 2718 1 2719
subst 2688 2689 74 2715 2720
gen 2721
gen 2722
gen 2723
mp 78 2685 2724
intro 2725
* 17 2388
+ 66 125
= 2727 2728
imp 69 2729
all 2730
* 5 1306
* 5 0
+ 56 2733
= 2732 2734
ind 69
* 17 1308
= 2737 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2741 2742
* 17 0
= 1 2744
mul0 5
law 2746
refl 2733
law 2748
subst 2745 2733 0 2747 2749
refl 2740
law 2751
subst 2743 0 2733 2750 2752
= 1 2741
add0 56
law 2755
subst 2754 2740 56 2756 2752
subst 2739 2740 2734 2753 2757
= 2737 67
refl 2732
law 2760
subst 2759 1306 1 1312 2761
subst 2738 56 2734 2758 2762
mp 2735 2736 2763
* 119 2407
= 2765 1
* 17 9
* 119 2405
= 2768 1
+ 65 17
* 119 18
+ 2771 119
= 2772 1
+ 68 17
* 119 17
+ 2775 1265
+ 2776 119
= 2777 1
+ 67 17
+ 66 2779
+ 1265 119
+ 2775 2781
+ 2775 1
= 2782 2783
mulS 17 1
law 2785
subst 2080 125 2779 2786 1324
refl 2780
law 2788
subst 2784 2779 125 2787 2789
+ 2776 1
+ 2775 2697
= 2791 2792
+ 193 5
+ 2794 1
+ 193 8
= 2795 2796
all 2797
spec 23 66 185
spec 2798 67 2799
spec 2793 17 2800
subst 2778 2780 2728 2790 2801
= 2772 1259
refl 2770
law 2804
subst 2803 65 68 185 2805
subst 2773 2774 2728 2802 2806
mulS 17 8
law 2808
subst 2769 2770 2728 2807 2809
= 2765 592
refl 2727
law 2812
subst 2811 2388 9 2410 2813
subst 2766 2767 2728 2810 2814
intro 2815
gen 2816
mp 2731 2764 2817
gen 2818
gen 2819
mp 72 2726 2820
intro 2821
* 100 5
= 126 2823
imp 62 2824
all 2825
= 697 48
ind 62
= 2733 1
* 0 5
= 1 2830
spec 49 1 185
refl 48
law 2833
subst 2831 48 0 2832 2834
mul0 1
law 2836
subst 2829 0 48 2835 2837
mp 2827 2828 2838
= 2157 1
+ 56 5
+ 66 17
= 2842 1
+ 61 5
* 6 17
= 1 2845
spec 59 1 185
spec 58 5 2847
refl 2823
law 2849
subst 2846 2823 2844 2848 2850
= 2842 42
refl 2841
law 2853
subst 2852 56 61 185 2854
subst 2843 2844 2823 2851 2855
mulS 5 1
law 2857
subst 2840 2841 2823 2856 2858
intro 2859
gen 2860
mp 2826 2839 2861
gen 2862
mp 64 2822 2863
intro 2864
* 6 100
+ 126 100
= 2866 2867
imp 58 2868
all 2869
* 100 0
+ 697 0
= 2871 2872
ind 58
* 6 0
= 2875 1
= 0 1
+ 2733 0
= 1 2878
add0 697
law 2880
refl 2872
law 2882
subst 2879 2872 697 2881 2883
= 1 2733
refl 697
law 2886
subst 2885 697 0 2837 2887
subst 2877 697 2872 2884 2888
mul0 100
law 2890
subst 2876 0 2872 2889 2891
mp 2873 2874 2892
* 89 6
= 2894 1
+ 55 6
* 89 5
+ 2897 89
= 2898 1
+ 57 6
+ 66 5
+ 2901 89
= 2902 1
+ 57 5
s 2904
+ 2901 17
s 2906
= 2907 1
+ 2841 1
s 2909
+ 2842 5
s 2911
= 2912 1
+ 2841 100
+ 2842 6
+ 1 6
= 2915 2916
= 1 2157
refl 126
law 2919
subst 2918 126 2841 2858 2920
refl 2914
law 2922
subst 2917 2841 126 2921 2923
= 1 2915
addS 2841 1
law 2926
subst 2925 2914 2910 2927 2923
subst 2913 2914 2867 2924 2928
= 2907 100
+ 2901 1
+ 2742 5
= 2931 2932
+ 2775 5
+ 2934 1
+ 2783 5
= 2935 2936
all 2937
spec 29 56 185
spec 2938 1 2939
spec 2933 5 2940
refl 2905
law 2942
subst 2930 2904 2909 2941 2943
subst 2908 2910 2867 2929 2944
addS 57 5
law 2946
subst 2903 2905 2867 2945 2947
+ 1 89
= 2898 2949
refl 2896
law 2951
subst 2950 55 57 185 2952
subst 2899 2900 2867 2948 2953
mulS 6 1
law 2955
subst 2895 2896 2867 2954 2956
intro 2957
gen 2958
mp 2870 2893 2959
gen 2960
mp 60 2865 2961
intro 2962
= 497 1
+ 697 1
+ 2733 5
= 2966 1
= 2966 13
refl 2965
law 2969
subst 2968 697 0 2837 2970
subst 2967 2 1 2680 2971
mulS 1 0
law 2973
subst 2964 2965 1 2972 2974
gen 2975
mp 54 2963 2976
intro 2977
* 0 100
= 2979 0
imp 49 2980
all 2981
* 0 0
= 2983 0
ind 49
mul0 0
law 2986
mp 2984 2985 2987
* 0 6
= 2989 1
+ 48 0
+ 2830 0
= 2992 1
add0 48
law 2994
subst 2993 48 0 185 2995
mulS 0 1
law 2997
subst 2990 2991 0 2996 2998
intro 2999
gen 3000
mp 2982 2988 3001
mp 50 2978 3002
intro 3003
= 120 25
imp 3005 136
= 1161 8
imp 3007 1734
all 3008
spec 40 17 185
spec 3009 5 3010
spec 3006 1 3011
= 590 1
= 2572 1
spec 14 5 1301
subst 3014 13 8 3015 185
subst 3013 42 8 3016 2615
mp 36 3012 3017
intro 3018
gen 3019
gen 3020
gen 3021
mp 47 3004 3022
intro 3023
+ 17 100
= 3025 2388
imp 3026 37
imp 38 3027
all 3028
= 1308 1306
imp 3030 145
ind 38
= 17 1
= 2264 1
subst 3034 1306 1 1312 185
= 1 2264
refl 1308
law 3037
subst 3036 1308 5 2268 3038
subst 3033 1308 1 3035 3039
intro 3040
mp 3031 3032 3041
= 2567 9
inj 25 8
law 3044
+ 119 6
= 3046 1
subst 3047 2388 9 2410 185
= 1 3046
addS 17 1
law 3050
refl 3025
law 3052
subst 3049 3025 2567 3051 3053
subst 2570 3025 9 3048 3054
mp 3043 3045 3055
mp 36 185 3056
intro 3057
intro 3058
gen 3059
mp 3029 3042 3060
gen 3061
gen 3062
mp 41 3024 3063
intro 3064
+ 119 18
= 3066 1
+ 2686 5
= 3068 1
+ 5 17
+ 3070 1
+ 17 119
+ 3072 1
+ 17 120
= 3073 3074
spec 963 17 964
spec 3075 1 3076
= 3068 13
spec 1260 5 1261
refl 19
law 3080
subst 3078 18 3070 3079 3081
subst 3069 3071 31 3077 3082
= 1 3068
+ 2686 1
+ 119 25
= 3085 3086
+ 2154 1
= 3088 1383
all 3089
spec 23 17 185
spec 3090 5 3091
spec 3087 1 3092
subst 3084 19 20 3093 3081
subst 3067 19 31 3083 3094
gen 3095
gen 3096
gen 3097
mp 35 3065 3098
intro 3099
+ 17 13
+ 590 17
= 1 3102
spec 3090 1 3091
spec 962 5 3104
refl 26
law 3106
subst 3103 26 3101 3105 3107
= 3066 120
spec 2258 1 2259
refl 20
law 3111
subst 3109 8 13 3110 3112
subst 3067 3101 26 3108 3113
subst 3069 20 26 3114 3093
gen 3115
gen 3116
gen 3117
mp 30 3100 3118
intro 3119
+ 18 100
+ 17 2388
= 3121 3122
imp 21 3123
all 3124
+ 8 0
+ 5 1306
= 3126 3127
ind 21
+ 18 0
= 3130 1
= 18 25
= 1 1308
refl 1306
law 3134
subst 3133 1306 1 1312 3135
refl 8
law 3137
subst 3132 1 1306 3136 3138
add0 8
law 3140
subst 3131 8 3127 3139 3141
mp 3128 3129 3142
+ 2686 6
= 3144 1
s 19
s 3068
= 3147 1
s 20
s 3066
= 3150 1
+ 17 9
+ 119 2405
= 3153 120
refl 3152
law 3155
subst 3154 9 2388 2413 3156
= 1 3153
addS 17 8
law 3159
subst 3158 3152 3149 3160 3156
subst 3151 3152 3122 3157 3161
= 3147 100
refl 3146
law 3164
subst 3163 19 20 185 3165
subst 3148 3149 3122 3162 3166
addS 18 1
law 3168
subst 3145 3146 3122 3167 3169
intro 3170
gen 3171
mp 3125 3143 3172
gen 3173
gen 3174
mp 24 3120 3175
intro 3176
+ 100 5
= 2388 3178
imp 14 3179
all 3180
= 1306 2
ind 14
= 1308 1
+ 0 5
= 1 3185
refl 2
law 3187
subst 3186 2 1 2680 3188
subst 3184 1 2 3189 1312
mp 3182 3183 3190
= 2407 1
s 13
+ 6 17
= 1 3194
spec 11 1 185
spec 10 5 3196
refl 3178
law 3198
subst 3195 3178 3193 3197 3199
= 2405 100
refl 9
law 3202
subst 3201 8 13 185 3203
subst 2406 3193 3178 3200 3204
subst 3192 9 3178 3205 2410
intro 3206
gen 3207
mp 3181 3191 3208
gen 3209
mp 16 3177 3210
intro 3211
+ 6 100
s 2388
= 3213 3214
imp 10 3215
all 3216
+ 100 0
= 3218 1307
ind 10
+ 6 0
= 3221 1
subst 2524 1 1306 3136 1634
add0 100
law 3224
subst 3222 100 1307 3223 3225
mp 3219 3220 3226
+ 89 6
= 3228 1
s 7
+ 89 5
s 3231
= 3232 1
s 9
s 2405
= 3235 100
refl 3234
law 3237
subst 3236 9 2388 2413 3238
= 3232 100
refl 3230
law 3241
subst 3240 7 9 185 3242
subst 3233 3234 3214 3239 3243
addS 6 1
law 3245
subst 3229 3230 3214 3244 3246
intro 3247
gen 3248
mp 3217 3227 3249
gen 3250
mp 12 3212 3251
intro 3252
+ 0 100
= 3254 100
imp 3 3255
all 3256
+ 0 0
= 3258 0
ind 3
add0 0
law 3261
mp 3259 3260 3262
+ 0 6
= 3264 1
s 2
s 3185
= 3267 100
refl 3266
law 3269
subst 3268 2 1 185 3270
addS 0 1
law 3272
subst 3265 3266 100 3271 3273
intro 3274
gen 3275
mp 3257 3263 3276
mp 4 3253 3277"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 + (n7 + ((n3 * n4) + (n2 * n5)))) = (n1 + (n6 + ((n2 * n4) + (n3 * n5))))) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n6 + (n1 + ((n3 * n8) + (n2 * n9)))) = (n7 + (n0 + ((n2 * n8) + (n3 * n9))))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 + (n7 + ((n3 * n4) + (n2 * n5)))) = (n1 + (n6 + ((n2 * n4) + (n3 * n5))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n6 + (n1 + ((n3 * n8) + (n2 * n9)))) = (n7 + (n0 + ((n2 * n8) + (n3 * n9)))))))))))))))) :=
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
