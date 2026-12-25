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
+ 3 23
+ 6 21
= 36 37
+ 12 20
+ 1 29
= 39 40
+ 0 28
+ 11 19
= 42 43
imp 41 44
imp 44 41
bot
imp 46 47
imp 45 48
imp 49 47
imp 38 50
imp 35 51
imp 18 52
all 53
all 54
all 55
all 56
all 57
all 58
all 59
all 60
all 61
all 62
all 63
all 64
all 65
all 66"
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
v n11
v n8
+ 152 153
v n10
v n9
+ 155 156
= 154 157
v n5
+ 159 1
v n4
+ 161 5
= 160 162
imp 158 163
imp 163 158
hyp
v n12
v n7
* 167 168
v n13
v n6
* 170 171
+ 169 172
+ 161 173
+ 152 174
* 175 51
* 170 168
* 167 171
+ 177 178
+ 159 179
+ 155 180
* 181 0
+ 176 182
* 167 119
* 170 17
+ 184 185
+ 1 186
+ 156 187
* 188 0
* 170 119
* 167 17
+ 190 191
+ 5 192
+ 153 193
* 194 51
+ 189 195
+ 183 196
+ 168 17
* 198 170
+ 171 119
* 200 167
+ 199 201
+ 197 202
* 160 51
* 162 0
+ 204 205
+ 203 206
* 181 51
* 175 0
+ 208 209
* 194 0
* 188 51
+ 211 212
+ 210 213
* 200 170
* 198 167
+ 215 216
+ 214 217
* 162 51
* 160 0
+ 219 220
+ 218 221
= 207 222
+ 154 222
+ 157 222
= 224 225
+ 167 156
+ 227 1
+ 152 155
+ 229 1
= 228 230
= 227 229
imp 231 232
+ 170 155
+ 234 1
= 235 8
= 234 5
imp 236 237
all 238
spec 40 154 166
spec 239 157 240
spec 233 222 241
mp 226 242 166
intro 243
v n14
* 245 153
+ 246 177
+ 171 247
+ 152 248
* 249 51
* 170 153
* 245 168
+ 251 252
+ 159 253
+ 167 254
* 255 0
+ 250 256
* 245 161
+ 258 190
+ 17 259
+ 156 260
* 261 0
* 170 161
* 245 119
+ 263 264
+ 5 265
+ 155 266
* 267 51
+ 262 268
+ 257 269
+ 168 161
* 271 245
+ 153 119
* 273 170
+ 272 274
+ 270 275
+ 159 17
* 277 51
+ 171 5
* 279 0
+ 278 280
+ 276 281
+ 227 282
= 283 1
+ 157 207
+ 229 282
= 230 286
* 255 51
* 249 0
+ 288 289
* 267 0
* 261 51
+ 291 292
+ 290 293
* 273 245
* 271 170
+ 295 296
+ 294 297
* 279 51
* 277 0
+ 299 300
+ 298 301
= 1 302
refl 207
law 304
subst 303 207 222 166 305
refl 225
law 307
subst 287 222 207 306 308
* 17 167
* 17 170
* 119 167
* 119 170
* 171 167
* 171 170
* 168 167
* 168 170
+ 155 152
+ 156 318
+ 153 319
+ 317 320
+ 316 321
+ 315 322
+ 314 323
+ 159 324
+ 161 325
+ 313 326
+ 312 327
+ 311 328
+ 310 329
+ 5 330
+ 1 331
+ 229 302
= 1 333
= 333 1
+ 156 155
+ 153 152
+ 317 337
+ 316 338
+ 315 339
+ 314 340
+ 159 341
+ 161 342
+ 313 343
+ 312 344
+ 311 345
+ 310 346
+ 5 347
+ 1 348
+ 336 349
* 119 245
* 161 170
* 161 245
* 168 245
* 153 170
* 153 245
+ 156 167
+ 356 357
+ 355 358
+ 354 359
+ 317 360
+ 171 361
+ 159 362
+ 353 363
+ 352 364
+ 351 365
+ 313 366
+ 17 367
+ 5 368
+ 318 369
= 370 1
+ 153 318
+ 317 372
+ 316 373
+ 315 374
+ 314 375
+ 159 376
+ 161 377
+ 313 378
+ 312 379
+ 311 380
+ 310 381
+ 5 382
+ 1 383
+ 156 384
+ 152 167
+ 156 386
+ 356 387
+ 355 388
+ 354 389
+ 317 390
+ 171 391
+ 159 392
+ 353 393
+ 352 394
+ 351 395
+ 313 396
+ 17 397
+ 5 398
+ 155 399
= 400 1
+ 156 383
+ 1 402
+ 155 398
+ 5 404
= 405 8
= 404 1
+ 156 382
+ 5 408
+ 155 397
+ 17 410
= 411 25
= 410 1
+ 156 381
+ 310 414
+ 155 396
+ 313 416
+ 313 1
= 417 418
= 416 1
+ 156 380
+ 311 421
+ 155 395
+ 351 423
+ 351 1
= 424 425
= 423 1
+ 156 379
+ 312 428
+ 155 394
+ 352 430
+ 352 1
= 431 432
= 430 1
+ 156 378
+ 313 435
+ 155 393
+ 353 437
+ 353 1
= 438 439
= 437 1
+ 156 377
+ 161 442
+ 155 392
+ 159 444
= 445 160
= 444 1
+ 156 376
+ 159 448
+ 155 391
+ 171 450
+ 171 1
= 451 452
= 450 1
+ 156 375
+ 314 455
+ 155 390
+ 317 457
+ 317 1
= 458 459
= 457 1
+ 156 374
+ 315 462
+ 155 389
+ 354 464
+ 354 1
= 465 466
= 464 1
+ 156 373
+ 316 469
+ 155 388
+ 355 471
+ 355 1
= 472 473
= 471 1
+ 156 372
+ 317 476
+ 155 387
+ 356 478
+ 356 1
= 479 480
+ 156 1
+ 155 482
+ 155 1
+ 156 484
= 483 485
+ 152 8
+ 152 1
+ 5 488
= 487 489
all 490
spec 34 156 166
spec 491 153 492
spec 486 318 493
refl 477
law 495
subst 481 476 320 494 496
+ 155 480
+ 356 484
= 498 499
spec 491 317 492
spec 500 372 501
subst 475 477 321 497 502
refl 470
law 504
subst 474 469 321 503 505
+ 155 473
+ 355 484
= 507 508
spec 491 316 492
spec 509 373 510
subst 468 470 322 506 511
refl 463
law 513
subst 467 462 322 512 514
+ 155 466
+ 354 484
= 516 517
spec 491 315 492
spec 518 374 519
subst 461 463 323 515 520
refl 456
law 522
subst 460 455 323 521 523
+ 155 459
+ 317 484
= 525 526
spec 491 314 492
spec 527 375 528
subst 454 456 324 524 529
refl 449
law 531
subst 453 448 324 530 532
+ 155 452
+ 171 484
= 534 535
spec 491 159 492
spec 536 376 537
subst 447 449 325 533 538
refl 443
law 540
subst 446 442 325 539 541
+ 155 160
+ 159 484
= 543 544
spec 491 161 492
spec 545 377 546
subst 441 443 326 542 547
refl 436
law 549
subst 440 435 326 548 550
+ 155 439
+ 353 484
= 552 553
spec 491 313 492
spec 554 378 555
subst 434 436 327 551 556
refl 429
law 558
subst 433 428 327 557 559
+ 155 432
+ 352 484
= 561 562
spec 491 312 492
spec 563 379 564
subst 427 429 328 560 565
refl 422
law 567
subst 426 421 328 566 568
+ 155 425
+ 351 484
= 570 571
spec 491 311 492
spec 572 380 573
subst 420 422 329 569 574
refl 415
law 576
subst 419 414 329 575 577
+ 155 418
+ 313 484
= 579 580
spec 491 310 492
spec 581 381 582
subst 413 415 330 578 583
refl 409
law 585
subst 412 408 330 584 586
+ 155 25
+ 17 484
= 588 589
spec 491 5 492
spec 590 382 591
subst 407 409 331 587 592
refl 403
law 594
subst 406 402 331 593 595
+ 155 8
+ 5 484
= 597 598
spec 491 1 492
spec 599 383 600
subst 401 403 332 596 601
+ 155 349
+ 156 603
+ 152 369
+ 155 605
= 606 484
= 605 1
+ 155 348
+ 1 609
+ 152 368
+ 5 611
= 612 8
= 611 1
+ 155 347
+ 5 615
+ 152 367
+ 17 617
= 618 25
= 617 1
+ 155 346
+ 310 621
+ 152 366
+ 313 623
= 624 418
= 623 1
+ 155 345
+ 311 627
+ 152 365
+ 351 629
= 630 425
= 629 1
+ 155 344
+ 312 633
+ 152 364
+ 352 635
= 636 432
= 635 1
+ 155 343
+ 313 639
+ 152 363
+ 353 641
= 642 439
= 641 1
+ 155 342
+ 161 645
+ 152 362
+ 159 647
= 648 160
= 647 1
+ 155 341
+ 159 651
+ 152 361
+ 171 653
= 654 452
= 653 1
+ 155 340
+ 314 657
+ 152 360
+ 317 659
= 660 459
= 659 1
+ 155 339
+ 315 663
+ 152 359
+ 354 665
= 666 466
= 665 1
+ 155 338
+ 316 669
+ 152 358
+ 355 671
= 672 473
= 671 1
+ 155 337
+ 317 675
+ 152 357
+ 356 677
= 678 480
+ 152 482
+ 156 488
= 680 681
+ 167 8
+ 167 1
+ 5 684
= 683 685
all 686
spec 34 155 166
spec 687 153 688
spec 682 152 689
refl 676
law 691
subst 679 675 372 690 692
+ 152 480
+ 356 488
= 694 695
spec 687 317 688
spec 696 337 697
subst 674 676 373 693 698
refl 670
law 700
subst 673 669 373 699 701
+ 152 473
+ 355 488
= 703 704
spec 687 316 688
spec 705 338 706
subst 668 670 374 702 707
refl 664
law 709
subst 667 663 374 708 710
+ 152 466
+ 354 488
= 712 713
spec 687 315 688
spec 714 339 715
subst 662 664 375 711 716
refl 658
law 718
subst 661 657 375 717 719
+ 152 459
+ 317 488
= 721 722
spec 687 314 688
spec 723 340 724
subst 656 658 376 720 725
refl 652
law 727
subst 655 651 376 726 728
+ 152 452
+ 171 488
= 730 731
spec 687 159 688
spec 732 341 733
subst 650 652 377 729 734
refl 646
law 736
subst 649 645 377 735 737
+ 152 160
+ 159 488
= 739 740
spec 687 161 688
spec 741 342 742
subst 644 646 378 738 743
refl 640
law 745
subst 643 639 378 744 746
+ 152 439
+ 353 488
= 748 749
spec 687 313 688
spec 750 343 751
subst 638 640 379 747 752
refl 634
law 754
subst 637 633 379 753 755
+ 152 432
+ 352 488
= 757 758
spec 687 312 688
spec 759 344 760
subst 632 634 380 756 761
refl 628
law 763
subst 631 627 380 762 764
+ 152 425
+ 351 488
= 766 767
spec 687 311 688
spec 768 345 769
subst 626 628 381 765 770
refl 622
law 772
subst 625 621 381 771 773
+ 152 418
+ 313 488
= 775 776
spec 687 310 688
spec 777 346 778
subst 620 622 382 774 779
refl 616
law 781
subst 619 615 382 780 782
+ 152 25
+ 17 488
= 784 785
spec 687 5 688
spec 786 347 787
subst 614 616 383 783 788
refl 610
law 790
subst 613 609 383 789 791
spec 687 1 688
spec 490 348 793
subst 608 610 384 792 794
refl 604
law 796
subst 607 603 384 795 797
+ 318 1
+ 155 488
= 799 800
+ 152 5
+ 802 1
= 803 487
all 804
spec 23 156 166
spec 805 155 806
spec 801 349 807
subst 371 604 385 798 808
subst 371 385 332 602 809
+ 336 207
+ 318 302
= 812 799
= 302 1
+ 161 341
+ 313 815
+ 312 816
+ 311 817
+ 310 818
+ 5 819
+ 1 159
+ 820 821
+ 159 361
+ 353 823
+ 352 824
+ 351 825
+ 313 826
+ 17 827
+ 5 171
+ 828 829
= 830 1
+ 1 347
+ 5 832
+ 119 8
+ 5 120
= 834 835
all 836
spec 34 5 166
spec 837 1 838
spec 32 347 839
+ 819 821
+ 5 841
+ 827 829
+ 17 843
= 844 25
= 843 1
+ 1 346
+ 310 847
+ 313 8
+ 5 418
= 849 850
+ 353 8
+ 5 439
= 852 853
all 854
spec 34 310 166
spec 855 1 856
spec 851 346 857
+ 818 821
+ 310 859
+ 826 829
+ 313 861
= 862 418
= 861 1
+ 1 345
+ 311 865
+ 351 8
+ 5 425
= 867 868
v n15
* 161 870
+ 871 8
+ 871 1
+ 5 873
= 872 874
all 875
spec 34 311 166
spec 876 1 877
spec 869 345 878
+ 817 821
+ 311 880
+ 825 829
+ 351 882
= 883 425
= 882 1
+ 1 344
+ 312 886
+ 352 8
+ 5 432
= 888 889
* 159 245
+ 891 8
+ 891 1
+ 5 893
= 892 894
all 895
spec 34 312 166
spec 896 1 897
spec 890 344 898
+ 816 821
+ 312 900
+ 824 829
+ 352 902
= 903 432
= 902 1
+ 1 343
+ 313 906
* 159 870
+ 908 8
+ 908 1
+ 5 910
= 909 911
all 912
spec 34 313 166
spec 913 1 914
spec 854 343 915
+ 815 821
+ 313 917
+ 823 829
+ 353 919
= 920 439
= 919 1
+ 1 342
+ 161 923
+ 159 8
+ 5 160
= 925 926
+ 171 8
+ 5 452
= 928 929
all 930
spec 34 161 166
spec 931 1 932
spec 927 342 933
+ 341 821
+ 161 935
+ 361 829
+ 159 937
= 938 160
= 937 1
+ 159 340
+ 1 941
+ 314 942
+ 171 360
+ 5 944
+ 317 945
= 946 1
+ 314 941
+ 1 948
+ 317 944
+ 5 950
= 951 8
+ 317 452
+ 171 459
= 953 954
+ 356 8
+ 5 480
= 956 957
all 958
spec 34 314 166
spec 959 159 960
spec 955 340 961
refl 949
law 963
subst 952 948 342 962 964
+ 317 8
+ 5 459
= 966 967
spec 959 1 960
spec 968 941 969
subst 947 949 923 965 970
+ 340 821
+ 314 972
+ 360 829
+ 317 974
= 975 459
= 974 1
+ 159 339
+ 1 978
+ 315 979
+ 171 359
+ 5 981
+ 354 982
= 983 1
+ 315 978
+ 1 985
+ 354 981
+ 5 987
= 988 8
+ 354 452
+ 171 466
= 990 991
* 153 870
+ 993 8
+ 993 1
+ 5 995
= 994 996
all 997
spec 34 315 166
spec 998 159 999
spec 992 339 1000
refl 986
law 1002
subst 989 985 941 1001 1003
+ 354 8
+ 5 466
= 1005 1006
spec 998 1 999
spec 1007 978 1008
subst 984 986 942 1004 1009
+ 339 821
+ 315 1011
+ 359 829
+ 354 1013
= 1014 466
= 1013 1
+ 159 338
+ 1 1017
+ 316 1018
+ 171 358
+ 5 1020
+ 355 1021
= 1022 1
+ 316 1017
+ 1 1024
+ 355 1020
+ 5 1026
= 1027 8
+ 355 452
+ 171 473
= 1029 1030
* 156 245
+ 1032 8
+ 1032 1
+ 5 1034
= 1033 1035
all 1036
spec 34 316 166
spec 1037 159 1038
spec 1031 338 1039
refl 1025
law 1041
subst 1028 1024 978 1040 1042
+ 355 8
+ 5 473
= 1044 1045
spec 1037 1 1038
spec 1046 1017 1047
subst 1023 1025 979 1043 1048
+ 338 821
+ 316 1050
+ 358 829
+ 355 1052
= 1053 473
= 1052 1
+ 159 337
+ 1 1056
+ 317 1057
+ 171 357
+ 5 1059
+ 356 1060
= 1061 1
+ 317 1056
+ 1 1063
+ 356 1059
+ 5 1065
= 1066 8
+ 356 452
+ 171 480
= 1068 1069
* 156 870
+ 1071 8
+ 1071 1
+ 5 1073
= 1072 1074
all 1075
spec 34 317 166
spec 1076 159 1077
spec 1070 337 1078
refl 1064
law 1080
subst 1067 1063 1017 1079 1081
spec 1076 1 1077
spec 958 1056 1083
subst 1062 1064 1018 1082 1084
+ 337 821
+ 317 1086
+ 357 829
+ 356 1088
= 1089 480
= 1088 1
+ 159 152
+ 1 1092
+ 153 1093
+ 171 167
+ 5 1095
+ 156 1096
= 1097 1
+ 153 1092
+ 1 1099
+ 156 1095
+ 5 1101
= 1102 8
+ 156 452
+ 171 482
= 1104 1105
all 599
spec 34 153 166
spec 1107 159 1108
spec 1106 152 1109
refl 1100
law 1111
subst 1103 1099 1056 1110 1112
+ 156 8
+ 5 482
= 1114 1115
spec 1107 1 1108
spec 1116 1092 1117
subst 1098 1100 1057 1113 1118
+ 152 821
+ 153 1120
+ 167 829
+ 156 1122
= 1123 482
= 1122 1
+ 152 159
+ 1 1126
+ 167 171
+ 5 1128
= 1129 8
+ 1 167
= 684 1131
spec 15 152 166
spec 1132 159 1133
refl 1127
law 1135
subst 1130 1126 1092 1134 1136
+ 170 8
+ 170 1
+ 5 1139
= 1138 1140
all 1141
spec 34 152 166
spec 1142 1 1143
spec 686 159 1144
subst 1125 1127 1093 1137 1145
refl 1121
law 1147
subst 1124 1120 1093 1146 1148
+ 357 1
+ 156 684
= 1150 1151
+ 155 5
+ 1153 1
= 1154 597
all 1155
spec 23 153 166
spec 1156 152 1157
spec 1152 821 1158
subst 1091 1121 1094 1149 1159
subst 1091 1094 1057 1119 1160
refl 1087
law 1162
subst 1090 1086 1057 1161 1163
+ 358 1
+ 356 1150
= 1165 1166
+ 1071 5
+ 1168 1
= 1169 1072
all 1170
spec 23 317 166
spec 1171 337 1172
spec 1167 821 1173
subst 1055 1087 1058 1164 1174
subst 1055 1058 1018 1085 1175
refl 1051
law 1177
subst 1054 1050 1018 1176 1178
+ 359 1
+ 355 1165
= 1180 1181
+ 1032 5
+ 1183 1
= 1184 1033
all 1185
spec 23 316 166
spec 1186 338 1187
spec 1182 821 1188
subst 1016 1051 1019 1179 1189
subst 1016 1019 979 1049 1190
refl 1012
law 1192
subst 1015 1011 979 1191 1193
+ 360 1
+ 354 1180
= 1195 1196
+ 993 5
+ 1198 1
= 1199 994
all 1200
spec 23 315 166
spec 1201 339 1202
spec 1197 821 1203
subst 977 1012 980 1194 1204
subst 977 980 942 1010 1205
refl 973
law 1207
subst 976 972 942 1206 1208
+ 361 1
+ 317 1195
= 1210 1211
+ 356 5
+ 1213 1
= 1214 956
all 1215
spec 23 314 166
spec 1216 340 1217
spec 1212 821 1218
subst 940 973 943 1209 1219
subst 940 943 923 971 1220
refl 936
law 1222
subst 939 935 923 1221 1223
+ 823 1
+ 159 1210
= 1225 1226
+ 279 1
= 1228 928
all 1229
spec 23 161 166
spec 1230 341 1231
spec 1227 821 1232
subst 922 936 924 1224 1233
subst 922 924 906 934 1234
refl 918
law 1236
subst 921 917 906 1235 1237
+ 824 1
+ 353 1225
= 1239 1240
+ 908 5
+ 1242 1
= 1243 909
all 1244
spec 23 313 166
spec 1245 815 1246
spec 1241 821 1247
subst 905 918 907 1238 1248
subst 905 907 886 916 1249
refl 901
law 1251
subst 904 900 886 1250 1252
+ 825 1
+ 352 1239
= 1254 1255
+ 891 5
+ 1257 1
= 1258 892
all 1259
spec 23 312 166
spec 1260 816 1261
spec 1256 821 1262
subst 885 901 887 1253 1263
subst 885 887 865 899 1264
refl 881
law 1266
subst 884 880 865 1265 1267
+ 826 1
+ 351 1254
= 1269 1270
+ 871 5
+ 1272 1
= 1273 872
all 1274
spec 23 311 166
spec 1275 817 1276
spec 1271 821 1277
subst 864 881 866 1268 1278
subst 864 866 847 879 1279
refl 860
law 1281
subst 863 859 847 1280 1282
+ 827 1
+ 313 1269
= 1284 1285
+ 353 5
+ 1287 1
= 1288 852
all 1289
spec 23 310 166
spec 1290 818 1291
spec 1286 821 1292
subst 846 860 848 1283 1293
subst 846 848 832 858 1294
refl 842
law 1296
subst 845 841 832 1295 1297
+ 828 1
+ 17 1284
= 1299 1300
+ 119 5
+ 1302 1
= 1303 834
all 1304
spec 23 5 166
spec 1305 819 1306
spec 1301 821 1307
subst 831 842 833 1298 1308
subst 831 833 349 840 1309
+ 820 206
+ 828 301
= 1312 1299
= 301 1
+ 821 0
add0 821
law 1316
+ 821 205
+ 829 300
+ 829 1
= 1319 1320
= 300 1
+ 5 161
* 1323 0
mul0 1323
law 1325
* 1 0
= 300 1327
= 160 821
spec 15 161 166
spec 1329 5 1330
refl 205
law 1332
subst 1328 162 1323 1331 1333
subst 1322 1324 0 1326 1334
refl 1318
law 1336
subst 1321 205 0 1335 1337
+ 1 300
= 301 1339
= 299 1
* 821 51
* 829 51
= 1343 1
* 159 51
+ 52 1345
* 5 51
* 171 51
+ 1347 1348
= 1349 1
+ 1 1345
+ 5 1348
= 1352 8
spec 53 159 166
refl 1351
law 1355
subst 1353 1345 159 1354 1356
+ 1 1348
= 1349 1358
spec 53 1 166
refl 1346
law 1361
subst 1359 52 1 1360 1362
subst 1350 1351 821 1357 1363
* 829 1
* 171 1
+ 56 1366
= 1365 1367
spec 77 1 166
spec 76 159 1369
spec 1368 51 1370
subst 1344 1346 821 1364 1371
= 299 52
+ 1 171
= 452 1374
spec 15 159 166
spec 1375 1 1376
refl 204
law 1378
subst 1373 160 821 1377 1379
subst 1341 1342 821 1372 1380
refl 206
law 1382
subst 1340 204 821 1381 1383
subst 1314 1318 1315 1338 1384
subst 1314 1315 821 1317 1385
refl 1311
law 1387
subst 1313 206 821 1386 1388
+ 1 301
= 302 1390
= 298 1
+ 316 337
+ 315 1393
+ 161 1394
+ 313 1395
+ 310 1396
+ 5 1397
+ 314 317
+ 312 1399
+ 311 1400
+ 1398 1401
+ 355 357
+ 354 1403
+ 159 1404
+ 353 1405
+ 313 1406
+ 17 1407
+ 317 356
+ 352 1409
+ 351 1410
+ 1408 1411
= 1412 1
+ 1397 1401
+ 5 1414
+ 1407 1411
+ 17 1416
= 1417 25
= 1416 1
+ 1396 1401
+ 310 1420
+ 1406 1411
+ 313 1422
= 1423 418
= 1422 1
+ 312 815
+ 311 1426
+ 313 1427
+ 352 823
+ 351 1429
+ 353 1430
= 1431 1
+ 313 1426
+ 311 1433
+ 353 1429
+ 351 1435
= 1436 425
+ 353 432
+ 352 439
= 1438 1439
spec 913 312 914
spec 1440 815 1441
refl 1434
law 1443
subst 1437 1433 817 1442 1444
+ 353 425
+ 351 439
= 1446 1447
spec 913 311 914
spec 1448 1426 1449
subst 1432 1434 818 1445 1450
+ 1395 1401
+ 313 1452
+ 1405 1411
+ 353 1454
= 1455 439
= 1454 1
+ 312 341
+ 311 1458
+ 161 1459
+ 352 361
+ 351 1461
+ 159 1462
= 1463 1
+ 161 1458
+ 311 1465
+ 159 1461
+ 351 1467
= 1468 425
+ 159 432
+ 352 160
= 1470 1471
spec 931 312 932
spec 1472 341 1473
refl 1466
law 1475
subst 1469 1465 1426 1474 1476
+ 159 425
+ 351 160
= 1478 1479
spec 931 311 932
spec 1480 1458 1481
subst 1464 1466 1427 1477 1482
+ 1394 1401
+ 161 1484
+ 1404 1411
+ 159 1486
= 1487 160
= 1486 1
+ 314 339
+ 312 1490
+ 311 1491
+ 315 1492
+ 317 359
+ 352 1494
+ 351 1495
+ 354 1496
= 1497 1
+ 315 1491
+ 311 1499
+ 354 1495
+ 351 1501
= 1502 425
= 1501 1
+ 315 1490
+ 312 1505
+ 354 1494
+ 352 1507
= 1508 432
+ 354 459
+ 317 466
= 1510 1511
spec 998 314 999
spec 1512 339 1513
refl 1506
law 1515
subst 1509 1505 341 1514 1516
+ 354 432
+ 352 466
= 1518 1519
spec 998 312 999
spec 1520 1490 1521
subst 1504 1506 1458 1517 1522
refl 1500
law 1524
subst 1503 1499 1458 1523 1525
+ 354 425
+ 351 466
= 1527 1528
spec 998 311 999
spec 1529 1491 1530
subst 1498 1500 1459 1526 1531
+ 1393 1401
+ 315 1533
+ 1403 1411
+ 354 1535
= 1536 466
= 1535 1
+ 314 338
+ 312 1539
+ 311 1540
+ 316 1541
+ 317 358
+ 352 1543
+ 351 1544
+ 355 1545
= 1546 1
+ 316 1540
+ 311 1548
+ 355 1544
+ 351 1550
= 1551 425
= 1550 1
+ 316 1539
+ 312 1554
+ 355 1543
+ 352 1556
= 1557 432
+ 355 459
+ 317 473
= 1559 1560
spec 1037 314 1038
spec 1561 338 1562
refl 1555
law 1564
subst 1558 1554 1490 1563 1565
+ 355 432
+ 352 473
= 1567 1568
spec 1037 312 1038
spec 1569 1539 1570
subst 1553 1555 1491 1566 1571
refl 1549
law 1573
subst 1552 1548 1491 1572 1574
+ 355 425
+ 351 473
= 1576 1577
spec 1037 311 1038
spec 1578 1540 1579
subst 1547 1549 1492 1575 1580
+ 337 1401
+ 316 1582
+ 357 1411
+ 355 1584
= 1585 473
= 1584 1
+ 317 152
+ 314 1588
+ 312 1589
+ 311 1590
+ 153 1591
+ 356 167
+ 317 1593
+ 352 1594
+ 351 1595
+ 156 1596
= 1597 1
+ 153 1590
+ 311 1599
+ 156 1595
+ 351 1601
= 1602 425
= 1601 1
+ 153 1589
+ 312 1605
+ 156 1594
+ 352 1607
= 1608 432
= 1607 1
+ 153 1588
+ 314 1611
+ 156 1593
+ 317 1613
= 1614 459
+ 156 480
+ 356 482
= 1616 1617
spec 1107 317 1108
spec 1618 152 1619
refl 1612
law 1621
subst 1615 1611 338 1620 1622
+ 156 459
+ 317 482
= 1624 1625
spec 1107 314 1108
spec 1626 1588 1627
subst 1610 1612 1539 1623 1628
refl 1606
law 1630
subst 1609 1605 1539 1629 1631
+ 156 432
+ 352 482
= 1633 1634
spec 1107 312 1108
spec 1635 1589 1636
subst 1604 1606 1540 1632 1637
refl 1600
law 1639
subst 1603 1599 1540 1638 1640
+ 156 425
+ 351 482
= 1642 1643
spec 1107 311 1108
spec 1644 1590 1645
subst 1598 1600 1541 1641 1646
+ 152 1401
+ 153 1648
+ 167 1411
+ 156 1650
= 1651 482
= 1650 1
+ 152 1400
+ 311 1654
+ 167 1410
+ 351 1656
= 1657 425
= 1656 1
+ 152 1399
+ 312 1660
+ 167 1409
+ 352 1662
= 1663 432
= 1662 1
+ 152 317
+ 314 1666
+ 167 356
+ 317 1668
= 1669 459
spec 1132 317 1133
refl 1667
law 1672
subst 1670 1666 1588 1671 1673
+ 167 459
+ 317 684
= 1675 1676
spec 1142 314 1143
spec 1677 317 1678
subst 1665 1667 1589 1674 1679
refl 1661
law 1681
subst 1664 1660 1589 1680 1682
+ 167 432
+ 352 684
= 1684 1685
spec 1142 312 1143
spec 1686 1399 1687
subst 1659 1661 1590 1683 1688
refl 1655
law 1690
subst 1658 1654 1590 1689 1691
+ 167 425
+ 351 684
= 1693 1694
spec 1142 311 1143
spec 1695 1400 1696
subst 1653 1655 1591 1692 1697
refl 1649
law 1699
subst 1652 1648 1591 1698 1700
spec 1152 1401 1158
subst 1587 1649 1592 1701 1702
subst 1587 1592 1541 1647 1703
refl 1583
law 1705
subst 1586 1582 1541 1704 1706
+ 1403 1
+ 355 1150
= 1708 1709
spec 1186 337 1187
spec 1710 1401 1711
subst 1538 1583 1542 1707 1712
subst 1538 1542 1492 1581 1713
refl 1534
law 1715
subst 1537 1533 1492 1714 1716
+ 1404 1
+ 354 1708
= 1718 1719
spec 1201 1393 1202
spec 1720 1401 1721
subst 1489 1534 1493 1717 1722
subst 1489 1493 1459 1532 1723
refl 1485
law 1725
subst 1488 1484 1459 1724 1726
+ 1405 1
+ 159 1718
= 1728 1729
spec 1230 1394 1231
spec 1730 1401 1731
subst 1457 1485 1460 1727 1732
subst 1457 1460 1427 1483 1733
refl 1453
law 1735
subst 1456 1452 1427 1734 1736
+ 1406 1
+ 353 1728
= 1738 1739
spec 1245 1395 1246
spec 1740 1401 1741
subst 1425 1453 1428 1737 1742
subst 1425 1428 818 1451 1743
refl 1421
law 1745
subst 1424 1420 818 1744 1746
+ 1407 1
+ 313 1738
= 1748 1749
spec 1290 1396 1291
spec 1750 1401 1751
subst 1419 1421 819 1747 1752
refl 1415
law 1754
subst 1418 1414 819 1753 1755
+ 1408 1
+ 17 1748
= 1757 1758
spec 1305 1397 1306
spec 1759 1401 1760
subst 1413 1415 820 1756 1761
+ 1398 202
+ 1408 297
= 1764 1757
= 297 1
+ 311 317
+ 312 314
+ 1767 1768
+ 351 356
+ 352 317
+ 1770 1771
= 1772 1
+ 317 1768
+ 311 1774
+ 356 1771
+ 351 1776
= 1777 425
= 1776 1
+ 317 314
+ 312 1780
+ 356 317
+ 352 1782
= 1783 432
+ 1 356
= 480 1785
spec 15 317 166
spec 1786 314 1787
refl 1781
law 1789
subst 1784 1780 1399 1788 1790
+ 356 432
+ 352 480
= 1792 1793
spec 1076 312 1077
spec 1794 314 1795
subst 1779 1781 1400 1791 1796
refl 1775
law 1798
subst 1778 1774 1400 1797 1799
+ 1770 1
+ 351 480
= 1801 1802
spec 1275 317 1276
spec 1803 1768 1804
subst 1773 1775 1401 1800 1805
+ 1767 201
+ 1770 296
= 1808 1801
= 296 1
+ 119 171
* 1811 167
+ 161 168
* 1813 1
* 161 1
* 168 1
+ 1815 1816
= 1814 1817
+ 159 5
* 1819 1
* 159 1
+ 1821 56
= 1820 1822
all 1823
spec 77 119 166
spec 1824 171 1825
spec 1818 167 1826
* 1 170
= 296 1828
+ 168 1
+ 1 168
= 1830 1831
spec 15 171 166
spec 1832 119 1833
refl 201
law 1835
subst 1829 200 1811 1834 1836
subst 1810 1812 1768 1827 1837
refl 1807
law 1839
subst 1809 201 1768 1838 1840
+ 1 296
= 297 1842
= 295 1
+ 17 168
* 1845 170
+ 119 153
* 1847 1
* 119 1
* 153 1
+ 1849 1850
= 1848 1851
* 162 1
+ 1815 56
= 1853 1854
all 1855
spec 77 17 166
spec 1856 168 1857
spec 1852 170 1858
* 1 245
= 295 1860
+ 153 1
+ 1 153
= 1862 1863
spec 15 168 166
spec 1864 17 1865
refl 199
law 1867
subst 1861 198 1845 1866 1868
subst 1844 1846 1767 1859 1869
refl 202
law 1871
subst 1843 199 1767 1870 1872
subst 1766 1807 1769 1841 1873
subst 1766 1769 1401 1806 1874
refl 1763
law 1876
subst 1765 202 1401 1875 1877
+ 1 297
= 298 1879
= 294 1
+ 316 152
+ 315 1882
+ 161 1883
+ 313 153
+ 310 1885
+ 5 1886
+ 1884 1887
+ 355 167
+ 354 1889
+ 159 1890
+ 353 156
+ 313 1892
+ 17 1893
+ 1891 1894
= 1895 1
+ 313 1394
+ 310 1897
+ 5 1898
+ 161 1899
+ 353 1404
+ 313 1901
+ 17 1902
+ 159 1903
= 1904 1
+ 161 1898
+ 5 1906
+ 159 1902
+ 17 1908
= 1909 25
= 1908 1
+ 161 1897
+ 310 1912
+ 159 1901
+ 313 1914
= 1915 418
+ 159 439
+ 353 160
= 1917 1918
spec 931 313 932
spec 1919 1394 1920
refl 1913
law 1922
subst 1916 1912 1396 1921 1923
+ 159 418
+ 313 160
= 1925 1926
spec 931 310 932
spec 1927 1897 1928
subst 1911 1913 1397 1924 1929
refl 1907
law 1931
subst 1910 1906 1397 1930 1932
+ 159 25
+ 17 160
= 1934 1935
spec 931 5 932
spec 1936 1898 1937
subst 1905 1907 1398 1933 1938
+ 1883 1887
+ 161 1940
+ 1890 1894
+ 159 1942
= 1943 160
= 1942 1
+ 313 1393
+ 310 1946
+ 5 1947
+ 315 1948
+ 353 1403
+ 313 1950
+ 17 1951
+ 354 1952
= 1953 1
+ 315 1947
+ 5 1955
+ 354 1951
+ 17 1957
= 1958 25
= 1957 1
+ 315 1946
+ 310 1961
+ 354 1950
+ 313 1963
= 1964 418
+ 354 439
+ 353 466
= 1966 1967
spec 998 313 999
spec 1968 1393 1969
refl 1962
law 1971
subst 1965 1961 1897 1970 1972
+ 354 418
+ 313 466
= 1974 1975
spec 998 310 999
spec 1976 1946 1977
subst 1960 1962 1898 1973 1978
refl 1956
law 1980
subst 1959 1955 1898 1979 1981
+ 354 25
+ 17 466
= 1983 1984
spec 998 5 999
spec 1985 1947 1986
subst 1954 1956 1899 1982 1987
+ 1882 1887
+ 315 1989
+ 1889 1894
+ 354 1991
= 1992 466
= 1991 1
+ 313 337
+ 310 1995
+ 5 1996
+ 316 1997
+ 353 357
+ 313 1999
+ 17 2000
+ 355 2001
= 2002 1
+ 316 1996
+ 5 2004
+ 355 2000
+ 17 2006
= 2007 25
= 2006 1
+ 316 1995
+ 310 2010
+ 355 1999
+ 313 2012
= 2013 418
+ 355 439
+ 353 473
= 2015 2016
spec 1037 313 1038
spec 2017 337 2018
refl 2011
law 2020
subst 2014 2010 1946 2019 2021
+ 355 418
+ 313 473
= 2023 2024
spec 1037 310 1038
spec 2025 1995 2026
subst 2009 2011 1947 2022 2027
refl 2005
law 2029
subst 2008 2004 1947 2028 2030
+ 355 25
+ 17 473
= 2032 2033
spec 1037 5 1038
spec 2034 1996 2035
subst 2003 2005 1948 2031 2036
+ 152 1887
+ 316 2038
+ 167 1894
+ 355 2040
= 2041 473
= 2040 1
+ 152 1886
+ 5 2044
+ 167 1893
+ 17 2046
= 2047 25
= 2046 1
+ 152 1885
+ 310 2050
+ 167 1892
+ 313 2052
= 2053 418
= 2052 1
+ 313 154
+ 353 227
= 2057 439
spec 1132 153 1133
refl 2056
law 2060
subst 2058 154 337 2059 2061
+ 167 439
+ 353 684
= 2063 2064
spec 1142 313 1143
spec 2065 153 2066
subst 2055 2056 1995 2062 2067
refl 2051
law 2069
subst 2054 2050 1995 2068 2070
+ 167 418
+ 313 684
= 2072 2073
spec 1142 310 1143
spec 2074 1885 2075
subst 2049 2051 1996 2071 2076
refl 2045
law 2078
subst 2048 2044 1996 2077 2079
+ 167 25
+ 17 684
= 2081 2082
spec 1142 5 1143
spec 2083 1886 2084
subst 2043 2045 1997 2080 2085
refl 2039
law 2087
subst 2042 2038 1997 2086 2088
+ 1889 1
+ 355 684
= 2090 2091
spec 1186 152 1187
spec 2092 1887 2093
subst 1994 2039 1998 2089 2094
subst 1994 1998 1948 2037 2095
refl 1990
law 2097
subst 1993 1989 1948 2096 2098
+ 1890 1
+ 354 2090
= 2100 2101
spec 1201 1882 1202
spec 2102 1887 2103
subst 1945 1990 1949 2099 2104
subst 1945 1949 1899 1988 2105
refl 1941
law 2107
subst 1944 1940 1899 2106 2108
+ 1891 1
+ 159 2100
= 2110 2111
spec 1230 1883 1231
spec 2112 1887 2113
subst 1896 1941 1900 2109 2114
subst 1896 1900 1398 1939 2115
+ 1884 196
+ 1891 293
= 2118 2110
= 293 1
+ 0 1887
spec 3 1887 166
+ 0 195
+ 0 292
= 2124 2
= 292 1
* 1887 51
* 1894 51
= 2128 1
* 1886 51
+ 1347 2130
* 17 51
* 1893 51
+ 2132 2133
= 2134 1
+ 5 2130
+ 17 2133
= 2137 25
= 2133 1
* 310 51
* 1885 51
+ 2140 2141
* 313 51
* 1892 51
+ 2143 2144
= 2145 1
+ 310 2141
+ 313 2144
= 2148 418
= 2144 1
* 153 51
+ 2143 2151
* 353 51
* 156 51
+ 2153 2154
= 2155 1
+ 313 2151
+ 353 2154
= 2158 439
spec 53 153 166
refl 2157
law 2161
subst 2159 2151 153 2160 2162
+ 1 2154
= 2155 2164
spec 53 313 166
refl 2152
law 2167
subst 2165 2143 313 2166 2168
subst 2156 2157 1885 2163 2169
* 1892 1
* 353 1
* 156 1
+ 2172 2173
= 2171 2174
* 1242 1
* 908 1
+ 2177 56
= 2176 2178
all 2179
spec 77 313 166
spec 2180 153 2181
spec 2175 51 2182
subst 2150 2152 1885 2170 2183
refl 2147
law 2185
subst 2149 2141 1885 2184 2186
+ 1 2144
= 2145 2188
spec 53 310 166
refl 2142
law 2191
subst 2189 2140 310 2190 2192
subst 2146 2147 1886 2187 2193
* 1893 1
* 313 1
+ 2196 2171
= 2195 2197
* 1287 1
+ 2172 56
= 2199 2200
all 2201
spec 77 310 166
spec 2202 1885 2203
spec 2198 51 2204
subst 2139 2142 1886 2194 2205
refl 2136
law 2207
subst 2138 2130 1886 2206 2208
+ 1 2133
= 2134 2210
spec 53 5 166
refl 2131
law 2213
subst 2211 1347 5 2212 2214
subst 2135 2136 1887 2209 2215
* 1894 1
+ 67 2195
= 2217 2218
* 1302 1
+ 1849 56
= 2220 2221
all 2222
spec 77 5 166
spec 2223 1886 2224
spec 2219 51 2225
subst 2129 2131 1887 2216 2226
= 292 52
= 261 1
+ 310 313
+ 5 2230
+ 153 2231
+ 313 353
+ 17 2233
+ 156 2234
= 2235 1
+ 153 2230
+ 5 2237
+ 156 2233
+ 17 2239
= 2240 25
= 2239 1
+ 153 313
+ 310 2243
+ 156 353
+ 313 2245
= 2246 418
+ 1 156
= 482 2248
spec 15 153 166
spec 2249 313 2250
refl 2244
law 2252
subst 2247 2243 1885 2251 2253
+ 156 418
+ 313 482
= 2255 2256
spec 1107 310 1108
spec 2257 313 2258
subst 2242 2244 1886 2254 2259
refl 2238
law 2261
subst 2241 2237 1886 2260 2262
+ 156 25
+ 17 482
= 2264 2265
spec 1107 5 1108
spec 2266 2230 2267
subst 2236 2238 1887 2263 2268
= 261 482
= 260 25
= 259 1
+ 313 310
+ 1 353
= 439 2274
spec 15 313 166
spec 2275 310 2276
+ 313 191
+ 353 190
= 2279 439
* 170 1
= 2281 1828
spec 63 167 166
spec 2282 17 2283
refl 2278
law 2285
subst 2280 191 310 2284 2286
+ 1 190
= 259 2288
* 245 1
= 2290 1860
spec 63 170 166
spec 2291 119 2292
refl 192
law 2294
subst 2289 190 313 2293 2295
subst 2272 2278 2273 2287 2296
subst 2272 2273 2230 2277 2297
refl 193
law 2299
subst 2271 192 2230 2298 2300
refl 194
law 2302
subst 2270 193 2231 2301 2303
subst 2229 2232 1887 2269 2304
refl 195
law 2306
subst 2228 194 1887 2305 2307
subst 2126 2127 1887 2227 2308
refl 2123
law 2310
subst 2125 195 1887 2309 2311
+ 1 292
= 293 2313
= 291 1
+ 312 156
+ 311 2316
+ 1 2317
* 2318 0
mul0 2318
law 2320
= 291 1327
= 267 1
+ 311 312
+ 1 2324
+ 156 2325
+ 351 352
+ 5 2327
+ 155 2328
= 2329 1
+ 156 2324
+ 1 2331
+ 155 2327
+ 5 2333
= 2334 8
= 2333 1
+ 156 312
+ 311 2337
+ 155 352
+ 351 2339
= 2340 425
+ 1 155
= 484 2342
spec 15 156 166
spec 2343 312 2344
refl 2338
law 2346
subst 2341 2337 2316 2345 2347
spec 572 312 573
subst 2336 2338 2317 2348 2349
refl 2332
law 2351
subst 2335 2331 2317 2350 2352
spec 599 2324 600
subst 2330 2332 2318 2353 2354
= 267 484
= 266 8
= 265 1
+ 312 311
+ 1 352
= 432 2360
spec 15 312 166
spec 2361 311 2362
+ 312 185
+ 352 264
= 2365 432
spec 2291 17 2292
refl 2364
law 2368
subst 2366 185 311 2367 2369
+ 1 264
= 265 2371
spec 2282 119 2283
refl 186
law 2374
subst 2372 184 312 2373 2375
subst 2358 2364 2359 2370 2376
subst 2358 2359 2324 2363 2377
refl 187
law 2379
subst 2357 186 2324 2378 2380
refl 188
law 2382
subst 2356 187 2325 2381 2383
subst 2323 2326 2318 2355 2384
refl 189
law 2386
subst 2322 188 2318 2385 2387
subst 2315 2319 0 2321 2388
refl 196
law 2390
subst 2314 189 0 2389 2391
subst 2120 2123 2121 2312 2392
subst 2120 2121 1887 2122 2393
refl 2117
law 2395
subst 2119 196 1887 2394 2396
+ 1 293
= 294 2398
= 290 1
+ 1884 0
add0 1884
law 2402
+ 1884 182
+ 1891 289
= 2405 2110
= 289 1
+ 317 155
+ 314 2408
+ 159 2409
* 2410 0
mul0 2410
law 2412
= 289 1327
= 249 1
+ 159 1399
+ 155 2416
+ 171 1409
+ 152 2418
= 2419 1
+ 155 1399
+ 159 2421
+ 152 1409
+ 171 2423
= 2424 452
= 2423 1
+ 155 317
+ 314 2427
+ 152 356
+ 317 2429
= 2430 459
+ 1 152
= 488 2432
spec 15 155 166
spec 2433 317 2434
refl 2428
law 2436
subst 2431 2427 2408 2435 2437
spec 723 317 724
subst 2426 2428 2409 2438 2439
refl 2422
law 2441
subst 2425 2421 2409 2440 2442
spec 732 1399 733
subst 2420 2422 2410 2443 2444
= 249 488
= 248 452
= 247 1
+ 317 178
+ 356 177
= 2450 480
spec 2282 171 2283
refl 2449
law 2453
subst 2451 178 314 2452 2454
+ 1 177
= 247 2456
spec 2291 168 2292
refl 179
law 2459
subst 2457 177 317 2458 2460
subst 2448 2449 1780 2455 2461
subst 2448 1780 1399 1788 2462
refl 180
law 2464
subst 2447 179 1399 2463 2465
refl 181
law 2467
subst 2446 180 2416 2466 2468
subst 2415 2417 2410 2445 2469
refl 182
law 2471
subst 2414 181 2410 2470 2472
subst 2407 2411 0 2413 2473
refl 2404
law 2475
subst 2406 182 0 2474 2476
+ 1 289
= 290 2478
= 288 1
* 1884 51
* 1891 51
= 2482 1
* 161 51
* 1883 51
+ 2484 2485
* 1890 51
+ 1345 2487
= 2488 1
+ 161 2485
+ 159 2487
= 2491 160
= 2487 1
* 315 51
* 1882 51
+ 2494 2495
* 354 51
* 1889 51
+ 2497 2498
= 2499 1
+ 315 2495
+ 354 2498
= 2502 466
= 2498 1
* 316 51
* 152 51
+ 2505 2506
* 355 51
* 167 51
+ 2508 2509
= 2510 1
+ 316 2506
+ 355 2509
= 2513 473
spec 53 152 166
refl 2512
law 2516
subst 2514 2506 152 2515 2517
+ 1 2509
= 2510 2519
spec 53 316 166
refl 2507
law 2522
subst 2520 2505 316 2521 2523
subst 2511 2512 1882 2518 2524
* 1889 1
* 355 1
* 167 1
+ 2527 2528
= 2526 2529
* 1183 1
* 1032 1
+ 2532 56
= 2531 2533
all 2534
spec 77 316 166
spec 2535 152 2536
spec 2530 51 2537
subst 2504 2507 1882 2525 2538
refl 2501
law 2540
subst 2503 2495 1882 2539 2541
+ 1 2498
= 2499 2543
spec 53 315 166
refl 2496
law 2546
subst 2544 2494 315 2545 2547
subst 2500 2501 1883 2542 2548
* 1890 1
* 354 1
+ 2551 2526
= 2550 2552
* 1198 1
* 993 1
+ 2555 56
= 2554 2556
all 2557
spec 77 315 166
spec 2558 1882 2559
spec 2553 51 2560
subst 2493 2496 1883 2549 2561
refl 2490
law 2563
subst 2492 2485 1883 2562 2564
+ 1 2487
= 2488 2566
spec 53 161 166
refl 2486
law 2569
subst 2567 2484 161 2568 2570
subst 2489 2490 1884 2565 2571
* 1891 1
+ 1821 2550
= 2573 2574
* 279 1
+ 1366 56
= 2576 2577
all 2578
spec 77 161 166
spec 2579 1883 2580
spec 2575 51 2581
subst 2483 2486 1884 2572 2582
= 288 52
= 255 1
+ 315 316
+ 161 2586
+ 152 2587
+ 354 355
+ 159 2589
+ 167 2590
= 2591 1
+ 152 2586
+ 161 2593
+ 167 2589
+ 159 2595
= 2596 160
= 2595 1
+ 152 316
+ 315 2599
+ 167 355
+ 354 2601
= 2602 466
spec 1132 316 1133
refl 2600
law 2605
subst 2603 2599 1882 2604 2606
+ 167 466
+ 354 684
= 2608 2609
spec 1142 315 1143
spec 2610 316 2611
subst 2598 2600 1883 2607 2612
refl 2594
law 2614
subst 2597 2593 1883 2613 2615
+ 167 160
+ 159 684
= 2617 2618
spec 1142 161 1143
spec 2619 2586 2620
subst 2592 2594 1884 2616 2621
= 255 684
= 254 160
= 253 1
+ 316 315
+ 1 355
= 473 2627
spec 15 316 166
spec 2628 315 2629
+ 316 172
+ 355 252
= 2632 473
spec 2291 171 2292
refl 2631
law 2635
subst 2633 172 315 2634 2636
+ 1 252
= 253 2638
spec 2282 168 2283
refl 173
law 2641
subst 2639 169 316 2640 2642
subst 2625 2631 2626 2637 2643
subst 2625 2626 2586 2630 2644
refl 174
law 2646
subst 2624 173 2586 2645 2647
refl 175
law 2649
subst 2623 174 2587 2648 2650
subst 2585 2588 1884 2622 2651
refl 176
law 2653
subst 2584 175 1884 2652 2654
subst 2480 2481 1884 2583 2655
refl 183
law 2657
subst 2479 176 1884 2656 2658
subst 2400 2404 2401 2477 2659
subst 2400 2401 1884 2403 2660
refl 197
law 2662
subst 2399 183 1884 2661 2663
subst 1881 2117 1888 2397 2664
subst 1881 1888 1398 2116 2665
refl 203
law 2667
subst 1880 197 1398 2666 2668
subst 1392 1763 1402 1878 2669
subst 1392 1402 820 1762 2670
subst 1391 203 820 2671 305
subst 814 1311 822 1389 2672
subst 814 822 349 1310 2673
refl 811
law 2675
subst 813 207 349 2674 2676
+ 1 302
= 333 2678
spec 2433 156 2434
refl 285
law 2681
subst 2679 157 336 2680 2682
subst 335 811 350 2677 2683
subst 335 350 332 810 2684
subst 334 285 332 2685 2682
+ 317 336
+ 316 2687
+ 315 2688
+ 314 2689
+ 159 2690
+ 161 2691
+ 313 2692
+ 312 2693
+ 311 2694
+ 310 2695
+ 5 2696
+ 1 2697
+ 337 2698
+ 356 318
+ 355 2700
+ 354 2701
+ 317 2702
+ 171 2703
+ 159 2704
+ 353 2705
+ 352 2706
+ 351 2707
+ 313 2708
+ 17 2709
+ 5 2710
+ 357 2711
= 2712 1
+ 317 319
+ 316 2714
+ 315 2715
+ 314 2716
+ 159 2717
+ 161 2718
+ 313 2719
+ 312 2720
+ 311 2721
+ 310 2722
+ 5 2723
+ 1 2724
+ 153 2725
+ 155 386
+ 356 2727
+ 355 2728
+ 354 2729
+ 317 2730
+ 171 2731
+ 159 2732
+ 353 2733
+ 352 2734
+ 351 2735
+ 313 2736
+ 17 2737
+ 5 2738
+ 156 2739
= 2740 1
+ 153 2724
+ 1 2742
+ 156 2738
+ 5 2744
= 2745 8
= 2744 1
+ 153 2723
+ 5 2748
+ 156 2737
+ 17 2750
= 2751 25
= 2750 1
+ 153 2722
+ 310 2754
+ 156 2736
+ 313 2756
= 2757 418
= 2756 1
+ 153 2721
+ 311 2760
+ 156 2735
+ 351 2762
= 2763 425
= 2762 1
+ 153 2720
+ 312 2766
+ 156 2734
+ 352 2768
= 2769 432
= 2768 1
+ 153 2719
+ 313 2772
+ 156 2733
+ 353 2774
= 2775 439
= 2774 1
+ 153 2718
+ 161 2778
+ 156 2732
+ 159 2780
= 2781 160
= 2780 1
+ 153 2717
+ 159 2784
+ 156 2731
+ 171 2786
= 2787 452
= 2786 1
+ 153 2716
+ 314 2790
+ 156 2730
+ 317 2792
= 2793 459
= 2792 1
+ 153 2715
+ 315 2796
+ 156 2729
+ 354 2798
= 2799 466
= 2798 1
+ 153 2714
+ 316 2802
+ 156 2728
+ 355 2804
= 2805 473
spec 1618 319 1619
refl 2803
law 2808
subst 2806 2802 321 2807 2809
+ 156 473
+ 355 482
= 2811 2812
spec 1107 316 1108
spec 2813 2714 2814
subst 2801 2803 322 2810 2815
refl 2797
law 2817
subst 2800 2796 322 2816 2818
+ 156 466
+ 354 482
= 2820 2821
spec 1107 315 1108
spec 2822 2715 2823
subst 2795 2797 323 2819 2824
refl 2791
law 2826
subst 2794 2790 323 2825 2827
spec 1626 2716 1627
subst 2789 2791 324 2828 2829
refl 2785
law 2831
subst 2788 2784 324 2830 2832
spec 1106 2717 1109
subst 2783 2785 325 2833 2834
refl 2779
law 2836
subst 2782 2778 325 2835 2837
+ 156 160
+ 159 482
= 2839 2840
spec 1107 161 1108
spec 2841 2718 2842
subst 2777 2779 326 2838 2843
refl 2773
law 2845
subst 2776 2772 326 2844 2846
+ 156 439
+ 353 482
= 2848 2849
spec 1107 313 1108
spec 2850 2719 2851
subst 2771 2773 327 2847 2852
refl 2767
law 2854
subst 2770 2766 327 2853 2855
spec 1635 2720 1636
subst 2765 2767 328 2856 2857
refl 2761
law 2859
subst 2764 2760 328 2858 2860
spec 1644 2721 1645
subst 2759 2761 329 2861 2862
refl 2755
law 2864
subst 2758 2754 329 2863 2865
spec 2257 2722 2258
subst 2753 2755 330 2866 2867
refl 2749
law 2869
subst 2752 2748 330 2868 2870
spec 2266 2723 2267
subst 2747 2749 331 2871 2872
refl 2743
law 2874
subst 2746 2742 331 2873 2875
spec 1116 2724 1117
subst 2741 2743 332 2876 2877
+ 152 2698
+ 153 2879
+ 167 2711
+ 156 2881
= 2882 482
= 2881 1
+ 152 2697
+ 1 2885
+ 167 2710
+ 5 2887
= 2888 8
= 2887 1
+ 152 2696
+ 5 2891
+ 167 2709
+ 17 2893
= 2894 25
= 2893 1
+ 152 2695
+ 310 2897
+ 167 2708
+ 313 2899
= 2900 418
= 2899 1
+ 152 2694
+ 311 2903
+ 167 2707
+ 351 2905
= 2906 425
= 2905 1
+ 152 2693
+ 312 2909
+ 167 2706
+ 352 2911
= 2912 432
= 2911 1
+ 152 2692
+ 313 2915
+ 167 2705
+ 353 2917
= 2918 439
= 2917 1
+ 152 2691
+ 161 2921
+ 167 2704
+ 159 2923
= 2924 160
= 2923 1
+ 152 2690
+ 159 2927
+ 167 2703
+ 171 2929
= 2930 452
= 2929 1
+ 152 2689
+ 314 2933
+ 167 2702
+ 317 2935
= 2936 459
= 2935 1
+ 152 2688
+ 315 2939
+ 167 2701
+ 354 2941
= 2942 466
= 2941 1
+ 152 2687
+ 316 2945
+ 167 2700
+ 355 2947
= 2948 473
= 2947 1
+ 152 336
+ 317 2951
+ 167 318
+ 356 2953
= 2954 480
= 2953 1
+ 156 229
+ 167 152
+ 155 2958
= 2959 484
spec 1132 155 1133
refl 2957
law 2962
subst 2960 229 318 2961 2963
+ 167 484
+ 155 684
= 2965 2966
spec 1142 156 1143
spec 2967 155 2968
subst 2956 2957 319 2964 2969
refl 2952
law 2971
subst 2955 2951 319 2970 2972
+ 167 480
+ 356 684
= 2974 2975
spec 1142 317 1143
spec 2976 336 2977
subst 2950 2952 2714 2973 2978
refl 2946
law 2980
subst 2949 2945 2714 2979 2981
+ 167 473
= 2983 2091
spec 1142 316 1143
spec 2984 2687 2985
subst 2944 2946 2715 2982 2986
refl 2940
law 2988
subst 2943 2939 2715 2987 2989
spec 2610 2688 2611
subst 2938 2940 2716 2990 2991
refl 2934
law 2993
subst 2937 2933 2716 2992 2994
spec 1677 2689 1678
subst 2932 2934 2717 2995 2996
refl 2928
law 2998
subst 2931 2927 2717 2997 2999
+ 167 452
+ 171 684
= 3001 3002
spec 1142 159 1143
spec 3003 2690 3004
subst 2926 2928 2718 3000 3005
refl 2922
law 3007
subst 2925 2921 2718 3006 3008
spec 2619 2691 2620
subst 2920 2922 2719 3009 3010
refl 2916
law 3012
subst 2919 2915 2719 3011 3013
spec 2065 2692 2066
subst 2914 2916 2720 3014 3015
refl 2910
law 3017
subst 2913 2909 2720 3016 3018
spec 1686 2693 1687
subst 2908 2910 2721 3019 3020
refl 2904
law 3022
subst 2907 2903 2721 3021 3023
spec 1695 2694 1696
subst 2902 2904 2722 3024 3025
refl 2898
law 3027
subst 2901 2897 2722 3026 3028
spec 2074 2695 2075
subst 2896 2898 2723 3029 3030
refl 2892
law 3032
subst 2895 2891 2723 3031 3033
spec 2083 2696 2084
subst 2890 2892 2724 3034 3035
refl 2886
law 3037
subst 2889 2885 2724 3036 3038
spec 686 2697 1144
subst 2884 2886 2725 3039 3040
refl 2880
law 3042
subst 2883 2879 2725 3041 3043
spec 1152 2698 1158
subst 2713 2880 2726 3044 3045
subst 2713 2726 332 2878 3046
+ 337 222
+ 357 282
= 3049 1150
= 282 1
+ 313 2691
+ 312 3052
+ 311 3053
+ 310 3054
+ 1 3055
+ 3056 1323
+ 353 2704
+ 352 3058
+ 351 3059
+ 313 3060
+ 5 3061
+ 17 159
+ 3062 3063
= 3064 1
+ 3055 1323
+ 1 3066
+ 3061 3063
+ 5 3068
= 3069 8
= 3068 1
+ 5 2695
+ 310 3072
+ 313 25
+ 17 418
= 3074 3075
spec 855 5 856
spec 3076 2695 3077
+ 3054 1323
+ 310 3079
+ 3060 3063
+ 313 3081
= 3082 418
= 3081 1
+ 5 2694
+ 311 3085
+ 351 25
+ 17 425
= 3087 3088
spec 876 5 877
spec 3089 2694 3090
+ 3053 1323
+ 311 3092
+ 3059 3063
+ 351 3094
= 3095 425
= 3094 1
+ 5 2693
+ 312 3098
+ 352 25
+ 17 432
= 3100 3101
spec 896 5 897
spec 3102 2693 3103
+ 3052 1323
+ 312 3105
+ 3058 3063
+ 352 3107
= 3108 432
= 3107 1
+ 5 2692
+ 313 3111
+ 353 25
+ 17 439
= 3113 3114
spec 913 5 914
spec 3115 2692 3116
+ 2691 1323
+ 313 3118
+ 2704 3063
+ 353 3120
= 3121 439
= 3120 1
+ 161 2690
+ 5 3124
+ 159 3125
+ 159 2703
+ 17 3127
+ 171 3128
= 3129 1
+ 159 3124
+ 5 3131
+ 171 3127
+ 17 3133
= 3134 25
+ 171 160
+ 159 452
= 3136 3137
+ 168 8
+ 5 1830
= 3139 3140
all 3141
spec 34 159 166
spec 3142 161 3143
spec 3138 2690 3144
refl 3132
law 3146
subst 3135 3131 2692 3145 3147
+ 171 25
+ 17 452
= 3149 3150
spec 3142 5 3143
spec 3151 3124 3152
subst 3130 3132 3111 3148 3153
+ 2690 1323
+ 159 3155
+ 2703 3063
+ 171 3157
= 3158 452
= 3157 1
+ 161 2689
+ 5 3161
+ 314 3162
+ 159 2702
+ 17 3164
+ 317 3165
= 3166 1
+ 314 3161
+ 5 3168
+ 317 3164
+ 17 3170
= 3171 25
+ 317 160
+ 159 459
= 3173 3174
spec 959 161 960
spec 3175 2689 3176
refl 3169
law 3178
subst 3172 3168 3124 3177 3179
+ 317 25
+ 17 459
= 3181 3182
spec 959 5 960
spec 3183 3161 3184
subst 3167 3169 3125 3180 3185
+ 2689 1323
+ 314 3187
+ 2702 3063
+ 317 3189
= 3190 459
= 3189 1
+ 161 2688
+ 5 3193
+ 315 3194
+ 159 2701
+ 17 3196
+ 354 3197
= 3198 1
+ 315 3193
+ 5 3200
+ 354 3196
+ 17 3202
= 3203 25
+ 354 160
+ 159 466
= 3205 3206
spec 998 161 999
spec 3207 2688 3208
refl 3201
law 3210
subst 3204 3200 3161 3209 3211
spec 1985 3193 1986
subst 3199 3201 3162 3212 3213
+ 2688 1323
+ 315 3215
+ 2701 3063
+ 354 3217
= 3218 466
= 3217 1
+ 161 2687
+ 5 3221
+ 316 3222
+ 159 2700
+ 17 3224
+ 355 3225
= 3226 1
+ 316 3221
+ 5 3228
+ 355 3224
+ 17 3230
= 3231 25
+ 355 160
+ 159 473
= 3233 3234
spec 1037 161 1038
spec 3235 2687 3236
refl 3229
law 3238
subst 3232 3228 3193 3237 3239
spec 2034 3221 2035
subst 3227 3229 3194 3240 3241
+ 2687 1323
+ 316 3243
+ 2700 3063
+ 355 3245
= 3246 473
= 3245 1
+ 161 336
+ 5 3249
+ 317 3250
+ 159 318
+ 17 3252
+ 356 3253
= 3254 1
+ 317 3249
+ 5 3256
+ 356 3252
+ 17 3258
= 3259 25
+ 356 160
+ 159 480
= 3261 3262
spec 1076 161 1077
spec 3263 336 3264
refl 3257
law 3266
subst 3260 3256 3221 3265 3267
+ 356 25
+ 17 480
= 3269 3270
spec 1076 5 1077
spec 3271 3249 3272
subst 3255 3257 3222 3268 3273
+ 336 1323
+ 317 3275
+ 318 3063
+ 356 3277
= 3278 480
= 3277 1
+ 161 155
+ 5 3281
+ 156 3282
+ 17 1092
+ 155 3284
= 3285 1
+ 156 3281
+ 5 3287
+ 155 1092
+ 17 3289
= 3290 25
spec 545 155 546
refl 3288
law 3293
subst 3291 3287 3249 3292 3294
spec 590 3281 591
subst 3286 3288 3250 3295 3296
+ 155 1323
+ 156 3298
+ 152 3063
+ 155 3300
= 3301 484
= 3300 1
+ 155 161
+ 5 3304
+ 17 1126
= 3306 25
spec 2433 161 2434
refl 3305
law 3309
subst 3307 3304 3281 3308 3310
spec 786 161 787
subst 3303 3305 3282 3311 3312
refl 3299
law 3314
subst 3302 3298 3282 3313 3315
spec 801 1323 807
subst 3280 3299 3283 3316 3317
subst 3280 3283 3250 3297 3318
refl 3276
law 3320
subst 3279 3275 3250 3319 3321
+ 2700 1
+ 356 799
= 3323 3324
spec 1171 336 1172
spec 3325 1323 3326
subst 3248 3276 3251 3322 3327
subst 3248 3251 3222 3274 3328
refl 3244
law 3330
subst 3247 3243 3222 3329 3331
+ 2701 1
+ 355 3323
= 3333 3334
spec 1186 2687 1187
spec 3335 1323 3336
subst 3220 3244 3223 3332 3337
subst 3220 3223 3194 3242 3338
refl 3216
law 3340
subst 3219 3215 3194 3339 3341
+ 2702 1
+ 354 3333
= 3343 3344
spec 1201 2688 1202
spec 3345 1323 3346
subst 3192 3216 3195 3342 3347
subst 3192 3195 3162 3214 3348
refl 3188
law 3350
subst 3191 3187 3162 3349 3351
+ 2703 1
+ 317 3343
= 3353 3354
spec 1216 2689 1217
spec 3355 1323 3356
subst 3160 3188 3163 3352 3357
subst 3160 3163 3125 3186 3358
refl 3156
law 3360
subst 3159 3155 3125 3359 3361
+ 2704 1
+ 171 3353
= 3363 3364
+ 168 5
+ 3366 1
= 3367 3139
all 3368
spec 23 159 166
spec 3369 2690 3370
spec 3365 1323 3371
subst 3123 3156 3126 3362 3372
subst 3123 3126 3111 3154 3373
refl 3119
law 3375
subst 3122 3118 3111 3374 3376
+ 3058 1
+ 353 3363
= 3378 3379
spec 1245 2691 1246
spec 3380 1323 3381
subst 3110 3119 3112 3377 3382
subst 3110 3112 3098 3117 3383
refl 3106
law 3385
subst 3109 3105 3098 3384 3386
+ 3059 1
+ 352 3378
= 3388 3389
spec 1260 3052 1261
spec 3390 1323 3391
subst 3097 3106 3099 3387 3392
subst 3097 3099 3085 3104 3393
refl 3093
law 3395
subst 3096 3092 3085 3394 3396
+ 3060 1
+ 351 3388
= 3398 3399
spec 1275 3053 1276
spec 3400 1323 3401
subst 3084 3093 3086 3397 3402
subst 3084 3086 3072 3091 3403
refl 3080
law 3405
subst 3083 3079 3072 3404 3406
+ 3061 1
+ 313 3398
= 3408 3409
spec 1290 3054 1291
spec 3410 1323 3411
subst 3071 3080 3073 3407 3412
subst 3071 3073 2697 3078 3413
refl 3067
law 3415
subst 3070 3066 2697 3414 3416
+ 3062 1
+ 5 3408
= 3418 3419
spec 23 1 166
spec 22 3055 3421
spec 3420 1323 3422
subst 3065 3067 2698 3417 3423
+ 3056 221
+ 3062 281
= 3426 3418
= 281 1
+ 1323 0
add0 1323
law 3430
+ 1323 220
+ 3063 280
+ 3063 1
= 3433 3434
= 280 1
* 821 0
mul0 821
law 3438
= 280 1327
refl 220
law 3441
subst 3440 160 821 1377 3442
subst 3436 3437 0 3439 3443
refl 3432
law 3445
subst 3435 220 0 3444 3446
+ 1 280
= 281 3448
= 278 1
* 1323 51
* 3063 51
= 3452 1
+ 1347 2484
+ 2132 1345
= 3455 1
+ 5 2484
+ 17 1345
= 3458 25
refl 3457
law 3460
subst 3459 2484 161 2568 3461
= 3455 1351
refl 3454
law 3464
subst 3463 1347 5 2212 3465
subst 3456 3457 1323 3462 3466
* 3063 1
+ 67 1821
= 3468 3469
spec 2223 161 2224
spec 3470 51 3471
subst 3453 3454 1323 3467 3472
= 278 52
refl 219
law 3475
subst 3474 162 1323 1331 3476
subst 3450 3451 1323 3473 3477
refl 221
law 3479
subst 3449 219 1323 3478 3480
subst 3428 3432 3429 3447 3481
subst 3428 3429 1323 3431 3482
refl 3425
law 3484
subst 3427 221 1323 3483 3485
+ 1 281
= 282 3487
= 276 1
+ 314 2687
+ 159 3490
+ 312 3491
+ 311 3492
+ 1 3493
+ 313 2586
+ 310 3495
+ 3494 3496
+ 317 2700
+ 171 3498
+ 352 3499
+ 351 3500
+ 5 3501
+ 353 2589
+ 313 3503
+ 3502 3504
= 3505 1
+ 3493 3496
+ 1 3507
+ 3501 3504
+ 5 3509
= 3510 8
= 3509 1
+ 310 3053
+ 311 3513
+ 351 418
+ 313 425
= 3515 3516
spec 876 310 877
spec 3517 3053 3518
+ 3492 3496
+ 311 3520
+ 3500 3504
+ 351 3522
= 3523 425
= 3522 1
+ 310 3052
+ 312 3526
+ 352 418
+ 313 432
= 3528 3529
spec 896 310 897
spec 3530 3052 3531
+ 3491 3496
+ 312 3533
+ 3499 3504
+ 352 3535
= 3536 432
= 3535 1
+ 313 2690
+ 310 3539
+ 159 3540
+ 353 2703
+ 313 3542
+ 171 3543
= 3544 1
+ 159 3539
+ 310 3546
+ 171 3542
+ 313 3548
= 3549 418
+ 171 439
+ 353 452
= 3551 3552
spec 3142 313 3143
spec 3553 2690 3554
refl 3547
law 3556
subst 3550 3546 3052 3555 3557
+ 171 418
+ 313 452
= 3559 3560
spec 3142 310 3143
spec 3561 3539 3562
subst 3545 3547 3526 3558 3563
+ 3490 3496
+ 159 3565
+ 3498 3504
+ 171 3567
= 3568 452
= 3567 1
+ 313 2689
+ 310 3571
+ 314 3572
+ 353 2702
+ 313 3574
+ 317 3575
= 3576 1
+ 314 3571
+ 310 3578
+ 317 3574
+ 313 3580
= 3581 418
+ 317 439
+ 353 459
= 3583 3584
spec 959 313 960
spec 3585 2689 3586
refl 3579
law 3588
subst 3582 3578 3539 3587 3589
+ 317 418
+ 313 459
= 3591 3592
spec 959 310 960
spec 3593 3571 3594
subst 3577 3579 3540 3590 3595
+ 2687 3496
+ 314 3597
+ 2700 3504
+ 317 3599
= 3600 459
= 3599 1
+ 316 336
+ 315 3603
+ 313 3604
+ 310 3605
+ 317 3606
+ 355 318
+ 354 3608
+ 353 3609
+ 313 3610
+ 356 3611
= 3612 1
+ 317 3605
+ 310 3614
+ 356 3610
+ 313 3616
= 3617 418
= 3616 1
+ 317 3604
+ 313 3620
+ 356 3609
+ 353 3622
= 3623 439
= 3622 1
+ 317 3603
+ 315 3626
+ 356 3608
+ 354 3628
= 3629 466
+ 356 473
+ 355 480
= 3631 3632
spec 1076 316 1077
spec 3633 336 3634
refl 3627
law 3636
subst 3630 3626 2688 3635 3637
+ 356 466
+ 354 480
= 3639 3640
spec 1076 315 1077
spec 3641 3603 3642
subst 3625 3627 2689 3638 3643
refl 3621
law 3645
subst 3624 3620 2689 3644 3646
+ 356 439
+ 353 480
= 3648 3649
spec 1076 313 1077
spec 3650 3604 3651
subst 3619 3621 3571 3647 3652
refl 3615
law 3654
subst 3618 3614 3571 3653 3655
+ 356 418
+ 313 480
= 3657 3658
spec 1076 310 1077
spec 3659 3605 3660
subst 3613 3615 3572 3656 3661
+ 336 3496
+ 317 3663
+ 318 3504
+ 356 3665
= 3666 480
= 3665 1
+ 316 155
+ 315 3669
+ 313 3670
+ 310 3671
+ 156 3672
+ 355 152
+ 354 3674
+ 353 3675
+ 313 3676
+ 155 3677
= 3678 1
+ 156 3671
+ 310 3680
+ 155 3676
+ 313 3682
= 3683 418
= 3682 1
+ 156 3670
+ 313 3686
+ 155 3675
+ 353 3688
= 3689 439
= 3688 1
+ 156 3669
+ 315 3692
+ 155 3674
+ 354 3694
= 3695 466
spec 509 155 510
refl 3693
law 3698
subst 3696 3692 3603 3697 3699
spec 518 3669 519
subst 3691 3693 3604 3700 3701
refl 3687
law 3703
subst 3690 3686 3604 3702 3704
spec 554 3670 555
subst 3685 3687 3605 3705 3706
refl 3681
law 3708
subst 3684 3680 3605 3707 3709
spec 581 3671 582
subst 3679 3681 3606 3710 3711
+ 155 3496
+ 156 3713
+ 152 3504
+ 155 3715
= 3716 484
= 3715 1
+ 155 3495
+ 310 3719
+ 152 3503
+ 313 3721
= 3722 418
= 3721 1
+ 155 2586
+ 313 3725
+ 152 2589
+ 353 3727
= 3728 439
= 3727 1
+ 155 316
+ 315 3731
+ 152 355
+ 354 3733
= 3734 466
spec 2433 316 2434
refl 3732
law 3737
subst 3735 3731 3669 3736 3738
spec 714 316 715
subst 3730 3732 3670 3739 3740
refl 3726
law 3742
subst 3729 3725 3670 3741 3743
spec 750 2586 751
subst 3724 3726 3671 3744 3745
refl 3720
law 3747
subst 3723 3719 3671 3746 3748
spec 777 3495 778
subst 3718 3720 3672 3749 3750
refl 3714
law 3752
subst 3717 3713 3672 3751 3753
spec 801 3496 807
subst 3668 3714 3673 3754 3755
subst 3668 3673 3606 3712 3756
refl 3664
law 3758
subst 3667 3663 3606 3757 3759
spec 3325 3496 3326
subst 3602 3664 3607 3760 3761
subst 3602 3607 3572 3662 3762
refl 3598
law 3764
subst 3601 3597 3572 3763 3765
+ 3498 1
+ 317 3323
= 3767 3768
spec 1216 2687 1217
spec 3769 3496 3770
subst 3570 3598 3573 3766 3771
subst 3570 3573 3540 3596 3772
refl 3566
law 3774
subst 3569 3565 3540 3773 3775
+ 3499 1
+ 171 3767
= 3777 3778
spec 3369 3490 3370
spec 3779 3496 3780
subst 3538 3566 3541 3776 3781
subst 3538 3541 3526 3564 3782
refl 3534
law 3784
subst 3537 3533 3526 3783 3785
+ 3500 1
+ 352 3777
= 3787 3788
spec 1260 3491 1261
spec 3789 3496 3790
subst 3525 3534 3527 3786 3791
subst 3525 3527 3513 3532 3792
refl 3521
law 3794
subst 3524 3520 3513 3793 3795
+ 3501 1
+ 351 3787
= 3797 3798
spec 1275 3492 1276
spec 3799 3496 3800
subst 3512 3521 3514 3796 3801
subst 3512 3514 3055 3519 3802
refl 3508
law 3804
subst 3511 3507 3055 3803 3805
+ 3502 1
+ 5 3797
= 3807 3808
spec 22 3493 3421
spec 3809 3496 3810
subst 3506 3508 3056 3806 3811
+ 3494 217
+ 3502 275
= 3814 3807
= 275 1
+ 313 315
+ 310 316
+ 3817 3818
+ 353 354
+ 313 355
+ 3820 3821
= 3822 1
+ 310 2586
+ 313 3824
+ 353 418
+ 313 439
= 3826 3827
spec 913 310 914
spec 3828 2586 3829
+ 315 3818
+ 313 3831
+ 354 3821
+ 353 3833
= 3834 439
spec 1976 316 1977
refl 3832
law 3837
subst 3835 3831 3824 3836 3838
+ 3820 1
= 3840 1967
spec 1245 315 1246
spec 3841 3818 3842
subst 3823 3832 3825 3839 3843
subst 3823 3825 3496 3830 3844
+ 3817 216
+ 3820 274
= 3847 3840
= 274 1
* 1845 167
spec 1852 167 1858
= 274 1828
refl 216
law 3853
subst 3852 198 1845 1866 3854
subst 3849 3850 3818 3851 3855
refl 3846
law 3857
subst 3848 216 3818 3856 3858
+ 1 274
= 275 3860
= 272 1
* 1811 170
spec 1818 170 1826
= 272 1860
refl 215
law 3866
subst 3865 200 1811 1834 3867
subst 3862 3863 3817 3864 3868
refl 217
law 3870
subst 3861 215 3817 3869 3871
subst 3816 3846 3819 3859 3872
subst 3816 3819 3496 3845 3873
refl 3813
law 3875
subst 3815 217 3496 3874 3876
+ 1 275
= 276 3878
= 270 1
+ 2410 2318
+ 356 152
+ 317 3882
+ 171 3883
+ 352 155
+ 351 3885
+ 5 3886
+ 3884 3887
= 3888 1
+ 312 3490
+ 311 3890
+ 1 3891
+ 159 3892
+ 352 3498
+ 351 3894
+ 5 3895
+ 171 3896
= 3897 1
+ 159 3891
+ 1 3899
+ 171 3895
+ 5 3901
= 3902 8
= 3901 1
+ 159 3890
+ 311 3905
+ 171 3894
+ 351 3907
= 3908 425
+ 171 432
+ 352 452
= 3910 3911
spec 3142 312 3143
spec 3912 3490 3913
refl 3906
law 3915
subst 3909 3905 3492 3914 3916
+ 171 425
+ 351 452
= 3918 3919
spec 3142 311 3143
spec 3920 3890 3921
subst 3904 3906 3493 3917 3922
refl 3900
law 3924
subst 3903 3899 3493 3923 3925
spec 3142 1 3143
spec 930 3891 3927
subst 3898 3900 3494 3926 3928
+ 2409 2318
+ 159 3930
+ 3883 3887
+ 171 3932
= 3933 452
= 3932 1
+ 312 2687
+ 311 3936
+ 1 3937
+ 314 3938
+ 352 2700
+ 351 3940
+ 5 3941
+ 317 3942
= 3943 1
+ 314 3937
+ 1 3945
+ 317 3941
+ 5 3947
= 3948 8
= 3947 1
+ 314 3936
+ 311 3951
+ 317 3940
+ 351 3953
= 3954 425
+ 317 432
+ 352 459
= 3956 3957
spec 959 312 960
spec 3958 2687 3959
refl 3952
law 3961
subst 3955 3951 3890 3960 3962
+ 317 425
+ 351 459
= 3964 3965
spec 959 311 960
spec 3966 3936 3967
subst 3950 3952 3891 3963 3968
refl 3946
law 3970
subst 3949 3945 3891 3969 3971
spec 968 3937 969
subst 3944 3946 3892 3972 3973
+ 2408 2318
+ 314 3975
+ 3882 3887
+ 317 3977
= 3978 459
= 3977 1
+ 312 336
+ 311 3981
+ 1 3982
+ 317 3983
+ 352 318
+ 351 3985
+ 5 3986
+ 356 3987
= 3988 1
+ 317 3982
+ 1 3990
+ 356 3986
+ 5 3992
= 3993 8
= 3992 1
+ 317 3981
+ 311 3996
+ 356 3985
+ 351 3998
= 3999 425
spec 1794 336 1795
refl 3997
law 4002
subst 4000 3996 3936 4001 4003
+ 356 425
= 4005 1802
spec 1076 311 1077
spec 4006 3981 4007
subst 3995 3997 3937 4004 4008
refl 3991
law 4010
subst 3994 3990 3937 4009 4011
spec 958 3982 1083
subst 3989 3991 3938 4012 4013
+ 155 2318
+ 317 4015
+ 152 3887
+ 356 4017
= 4018 480
= 4017 1
+ 155 2317
+ 1 4021
+ 152 3886
+ 5 4023
= 4024 8
= 4023 1
+ 155 2316
+ 311 4027
+ 152 3885
+ 351 4029
= 4030 425
= 4029 1
+ 312 157
+ 352 229
= 4034 432
refl 4033
law 4036
subst 4035 157 336 2680 4037
spec 759 156 760
subst 4032 4033 3981 4038 4039
refl 4028
law 4041
subst 4031 4027 3981 4040 4042
spec 768 2316 769
subst 4026 4028 3982 4043 4044
refl 4022
law 4046
subst 4025 4021 3982 4045 4047
spec 490 2317 793
subst 4020 4022 3983 4048 4049
refl 4016
law 4051
subst 4019 4015 3983 4050 4052
+ 3882 1
= 4054 695
spec 1171 155 1172
spec 4055 2318 4056
subst 3980 4016 3984 4053 4057
subst 3980 3984 3938 4014 4058
refl 3976
law 4060
subst 3979 3975 3938 4059 4061
+ 3883 1
+ 317 4054
= 4063 4064
spec 1216 2408 1217
spec 4065 2318 4066
subst 3935 3976 3939 4062 4067
subst 3935 3939 3892 3974 4068
refl 3931
law 4070
subst 3934 3930 3892 4069 4071
+ 3884 1
+ 171 4063
= 4073 4074
spec 3369 2409 3370
spec 4075 2318 4076
subst 3889 3931 3893 4072 4077
subst 3889 3893 3494 3929 4078
+ 2410 213
+ 3884 269
= 4081 4073
= 269 1
+ 0 2318
spec 3 2318 166
+ 0 212
+ 0 268
= 4087 2
= 268 1
* 2318 51
* 3887 51
= 4091 1
* 2317 51
+ 52 4093
* 3886 51
+ 1347 4095
= 4096 1
+ 1 4093
+ 5 4095
= 4099 8
= 4095 1
* 311 51
* 2316 51
+ 4102 4103
* 351 51
* 3885 51
+ 4105 4106
= 4107 1
+ 311 4103
+ 351 4106
= 4110 425
= 4106 1
* 312 51
+ 4113 2154
* 352 51
* 155 51
+ 4115 4116
= 4117 1
+ 312 2154
+ 352 4116
= 4120 432
spec 53 156 166
refl 4119
law 4123
subst 4121 2154 156 4122 4124
+ 1 4116
= 4117 4126
spec 53 312 166
refl 4114
law 4129
subst 4127 4113 312 4128 4130
subst 4118 4119 2316 4125 4131
* 3885 1
* 352 1
* 155 1
+ 4134 4135
= 4133 4136
* 1257 1
* 891 1
+ 4139 56
= 4138 4140
all 4141
spec 77 312 166
spec 4142 156 4143
spec 4137 51 4144
subst 4112 4114 2316 4132 4145
refl 4109
law 4147
subst 4111 4103 2316 4146 4148
+ 1 4106
= 4107 4150
spec 53 311 166
refl 4104
law 4153
subst 4151 4102 311 4152 4154
subst 4108 4109 2317 4149 4155
* 3886 1
* 351 1
+ 4158 4133
= 4157 4159
* 1272 1
* 871 1
+ 4162 56
= 4161 4163
all 4164
spec 77 311 166
spec 4165 2316 4166
spec 4160 51 4167
subst 4101 4104 2317 4156 4168
refl 4098
law 4170
subst 4100 4093 2317 4169 4171
+ 1 4095
= 4096 4173
refl 4094
law 4175
subst 4174 52 1 1360 4176
subst 4097 4098 2318 4172 4177
* 3887 1
+ 56 4157
= 4179 4180
spec 76 2317 1369
spec 4181 51 4182
subst 4092 4094 2318 4178 4183
= 268 52
refl 212
law 4186
subst 4185 188 2318 2385 4187
subst 4089 4090 2318 4184 4188
refl 4086
law 4190
subst 4088 212 2318 4189 4191
+ 1 268
= 269 4193
= 262 1
* 1887 0
mul0 1887
law 4197
= 262 1327
refl 211
law 4200
subst 4199 194 1887 2305 4201
subst 4195 4196 0 4198 4202
refl 213
law 4204
subst 4194 211 0 4203 4205
subst 4083 4086 4084 4192 4206
subst 4083 4084 2318 4085 4207
refl 4080
law 4209
subst 4082 213 2318 4208 4210
+ 1 269
= 270 4212
= 257 1
+ 2410 0
add0 2410
law 4216
+ 2410 209
+ 3884 256
= 4219 4073
= 256 1
* 1884 0
mul0 1884
law 4223
= 256 1327
refl 209
law 4226
subst 4225 175 1884 2652 4227
subst 4221 4222 0 4224 4228
refl 4218
law 4230
subst 4220 209 0 4229 4231
+ 1 256
= 257 4233
= 250 1
* 2410 51
* 3884 51
= 4237 1
* 2409 51
+ 1345 4239
* 3883 51
+ 1348 4241
= 4242 1
+ 159 4239
+ 171 4241
= 4245 452
= 4241 1
* 314 51
* 2408 51
+ 4248 4249
* 317 51
* 3882 51
+ 4251 4252
= 4253 1
+ 314 4249
+ 317 4252
= 4256 459
= 4252 1
+ 4251 4116
* 356 51
+ 4260 2506
= 4261 1
+ 317 4116
+ 356 2506
= 4264 480
spec 53 155 166
refl 4263
law 4267
subst 4265 4116 155 4266 4268
+ 1 2506
= 4261 4270
spec 53 317 166
refl 4259
law 4273
subst 4271 4251 317 4272 4274
subst 4262 4263 2408 4269 4275
* 3882 1
* 356 1
* 152 1
+ 4278 4279
= 4277 4280
* 1168 1
* 1071 1
+ 4283 56
= 4282 4284
all 4285
spec 77 317 166
spec 4286 155 4287
spec 4281 51 4288
subst 4258 4259 2408 4276 4289
refl 4255
law 4291
subst 4257 4249 2408 4290 4292
+ 1 4252
= 4253 4294
spec 53 314 166
refl 4250
law 4297
subst 4295 4248 314 4296 4298
subst 4254 4255 2409 4293 4299
* 3883 1
* 317 1
+ 4302 4277
= 4301 4303
* 1213 1
+ 4278 56
= 4305 4306
all 4307
spec 77 314 166
spec 4308 2408 4309
spec 4304 51 4310
subst 4247 4250 2409 4300 4311
refl 4244
law 4313
subst 4246 4239 2409 4312 4314
+ 1 4241
= 4242 4316
refl 4240
law 4318
subst 4317 1345 159 1354 4319
subst 4243 4244 2410 4315 4320
* 3884 1
+ 1366 4301
= 4322 4323
* 3366 1
+ 1816 56
= 4325 4326
all 4327
spec 77 159 166
spec 4328 2409 4329
spec 4324 51 4330
subst 4238 4240 2410 4321 4331
= 250 52
refl 208
law 4334
subst 4333 181 2410 2470 4335
subst 4235 4236 2410 4332 4336
refl 210
law 4338
subst 4234 208 2410 4337 4339
subst 4214 4218 4215 4232 4340
subst 4214 4215 2410 4217 4341
refl 214
law 4343
subst 4213 210 2410 4342 4344
subst 3880 4080 3881 4211 4345
subst 3880 3881 3494 4079 4346
refl 218
law 4348
subst 3879 214 3494 4347 4349
subst 3489 3813 3497 3877 4350
subst 3489 3497 3056 3812 4351
refl 222
law 4353
subst 3488 218 3056 4352 4354
subst 3051 3425 3057 3486 4355
subst 3051 3057 2698 3424 4356
refl 3048
law 4358
subst 3050 222 2698 4357 4359
+ 1 282
= 283 4361
refl 224
law 4363
subst 4362 154 337 2059 4364
subst 284 3048 2699 4360 4365
subst 284 2699 332 3047 4366
subst 284 332 285 2686 4367
subst 284 285 225 309 4368
mp 226 244 4369
intro 4370
+ 52 300
+ 298 4372
+ 278 1327
+ 276 4374
= 4373 4375
= 1 279
refl 160
law 4378
subst 4377 160 162 166 4379
+ 1860 296
+ 294 4381
+ 278 300
+ 4382 4383
+ 272 1828
+ 270 4385
+ 4386 4383
= 4384 4387
= 1 273
refl 198
law 4390
subst 4389 198 200 166 4391
+ 1327 292
+ 290 4393
+ 272 296
+ 4394 4395
+ 4396 4383
+ 262 52
+ 257 4398
+ 4399 4395
+ 4400 4383
= 4397 4401
= 1 267
subst 4403 188 194 166 2383
+ 52 289
+ 262 292
+ 4405 4406
+ 4407 4395
+ 4408 4383
+ 250 1327
+ 4410 4406
+ 4411 4395
+ 4412 4383
= 4409 4413
= 1 255
subst 4415 175 181 166 2650
+ 208 182
+ 211 195
+ 4417 4418
+ 215 201
+ 4419 4420
+ 219 205
+ 4421 4422
refl 4423
law 4424
subst 4414 181 175 4416 4425
subst 4402 194 188 4404 4426
subst 4388 200 198 4392 4427
subst 4376 162 160 4380 4428
mp 223 4371 4429
intro 4430
mp 165 166 4431
+ 209 208
+ 212 211
+ 4433 4434
+ 216 215
+ 4435 4436
* 154 51
* 157 0
+ 4438 4439
+ 4437 4440
+ 182 176
+ 195 189
+ 4442 4443
+ 201 199
+ 4444 4445
* 157 51
* 154 0
+ 4447 4448
+ 4446 4449
= 4441 4450
+ 160 4450
+ 162 4450
= 4452 4453
+ 277 1
= 1228 4455
= 279 277
imp 4456 4457
+ 198 1
= 4459 8
= 198 5
imp 4460 4461
all 4462
spec 40 160 166
spec 4463 162 4464
spec 4458 4450 4465
mp 4454 4466 166
intro 4467
+ 289 288
+ 292 291
+ 4469 4470
+ 296 295
+ 4471 4472
* 229 51
* 227 0
+ 4474 4475
+ 4473 4476
+ 279 4477
= 4478 1
+ 162 4441
+ 277 4477
= 4455 4481
+ 256 250
+ 268 262
+ 4483 4484
+ 274 272
+ 4485 4486
* 227 51
* 229 0
+ 4488 4489
+ 4487 4490
= 1 4491
refl 4441
law 4493
subst 4492 4441 4450 166 4494
refl 4453
law 4496
subst 4482 4450 4441 4495 4497
+ 277 4491
= 1 4499
= 4499 1
+ 313 325
+ 312 4502
+ 311 4503
+ 310 4504
+ 1 4505
+ 1323 4506
+ 156 2727
+ 356 4508
+ 355 4509
+ 354 4510
+ 317 4511
+ 171 4512
+ 353 4513
+ 352 4514
+ 351 4515
+ 313 4516
+ 5 4517
+ 3063 4518
= 4519 1
+ 1 330
+ 5 4521
spec 32 330 839
+ 161 4506
+ 5 4524
+ 159 4518
+ 17 4526
= 4527 25
= 4526 1
+ 161 4505
+ 1 4530
+ 159 4517
+ 5 4532
= 4533 8
= 4532 1
+ 161 4504
+ 310 4536
+ 159 4516
+ 313 4538
= 4539 418
= 4538 1
+ 161 4503
+ 311 4542
+ 159 4515
+ 351 4544
= 4545 425
= 4544 1
+ 161 4502
+ 312 4548
+ 159 4514
+ 352 4550
= 4551 432
spec 1919 325 1920
refl 4549
law 4554
subst 4552 4548 327 4553 4555
spec 1472 4502 1473
subst 4547 4549 328 4556 4557
refl 4543
law 4559
subst 4546 4542 328 4558 4560
spec 1480 4503 1481
subst 4541 4543 329 4561 4562
refl 4537
law 4564
subst 4540 4536 329 4563 4565
spec 1927 4504 1928
subst 4535 4537 330 4566 4567
refl 4531
law 4569
subst 4534 4530 330 4568 4570
spec 927 4505 933
subst 4529 4531 4521 4571 4572
refl 4525
law 4574
subst 4528 4524 4521 4573 4575
= 3434 1935
spec 1305 161 1306
spec 4577 4506 4578
subst 4520 4525 4522 4576 4579
subst 4520 4522 332 4523 4580
+ 1323 4441
+ 3063 4491
= 4583 3434
= 4491 1
+ 3056 337
+ 3062 357
= 4587 1
+ 3055 337
+ 1 4589
+ 3061 357
+ 5 4591
= 4592 8
= 4591 1
+ 3054 337
+ 310 4595
+ 3060 357
+ 313 4597
= 4598 418
= 4597 1
+ 3053 337
+ 311 4601
+ 3059 357
+ 351 4603
= 4604 425
= 4603 1
+ 3052 337
+ 312 4607
+ 3058 357
+ 352 4609
= 4610 432
= 4609 1
+ 2691 337
+ 313 4613
+ 2704 357
+ 353 4615
= 4616 439
= 4615 1
+ 2690 337
+ 159 4619
+ 2703 357
+ 171 4621
= 4622 452
= 4621 1
+ 2689 337
+ 314 4625
+ 2702 357
+ 317 4627
= 4628 459
= 4627 1
+ 2688 337
+ 315 4631
+ 2701 357
+ 354 4633
= 4634 466
= 4633 1
+ 2687 337
+ 316 4637
+ 2700 357
+ 355 4639
= 4640 473
= 4639 1
+ 336 337
+ 317 4643
+ 318 357
+ 356 4645
= 4646 480
= 4645 1
+ 156 675
+ 155 677
= 4650 484
refl 4649
law 4652
subst 4651 675 372 690 4653
spec 801 337 807
subst 4648 4649 476 4654 4655
subst 4648 476 320 494 4656
refl 4644
law 4658
subst 4647 4643 320 4657 4659
spec 3325 337 3326
subst 4642 4644 321 4660 4661
refl 4638
law 4663
subst 4641 4637 321 4662 4664
spec 3335 337 3336
subst 4636 4638 322 4665 4666
refl 4632
law 4668
subst 4635 4631 322 4667 4669
spec 3345 337 3346
subst 4630 4632 323 4670 4671
refl 4626
law 4673
subst 4629 4625 323 4672 4674
spec 3355 337 3356
subst 4624 4626 324 4675 4676
refl 4620
law 4678
subst 4623 4619 324 4677 4679
spec 3365 337 3371
subst 4618 4620 325 4680 4681
refl 4614
law 4683
subst 4617 4613 325 4682 4684
spec 3380 337 3381
subst 4612 4614 4502 4685 4686
refl 4608
law 4688
subst 4611 4607 4502 4687 4689
spec 3390 337 3391
subst 4606 4608 4503 4690 4691
refl 4602
law 4693
subst 4605 4601 4503 4692 4694
spec 3400 337 3401
subst 4600 4602 4504 4695 4696
refl 4596
law 4698
subst 4599 4595 4504 4697 4699
spec 3410 337 3411
subst 4594 4596 4505 4700 4701
refl 4590
law 4703
subst 4593 4589 4505 4702 4704
spec 3420 337 3422
subst 4588 4590 4506 4705 4706
+ 3056 4440
+ 3062 4490
= 4709 3418
= 4490 1
+ 337 0
add0 337
law 4713
+ 337 4439
+ 357 4489
= 4716 1150
= 4489 1
* 336 0
mul0 336
law 4720
= 4489 1327
refl 4439
law 4723
subst 4722 157 336 2680 4724
subst 4718 4719 0 4721 4725
refl 4715
law 4727
subst 4717 4439 0 4726 4728
+ 1 4489
= 4490 4730
= 4488 1
* 337 51
* 357 51
= 4734 1
+ 2151 2506
+ 2154 2509
= 4737 1
+ 153 2506
+ 156 2509
= 4740 482
refl 4739
law 4742
subst 4741 2506 152 2515 4743
= 4737 2519
refl 4736
law 4746
subst 4745 2151 153 2160 4747
subst 4738 4739 337 4744 4748
* 357 1
+ 2173 2528
= 4750 4751
* 1153 1
+ 4135 56
= 4753 4754
all 4755
spec 77 153 166
spec 4756 152 4757
spec 4752 51 4758
subst 4735 4736 337 4749 4759
= 4488 52
refl 4438
law 4762
subst 4761 154 337 2059 4763
subst 4732 4733 337 4760 4764
refl 4440
law 4766
subst 4731 4438 337 4765 4767
subst 4711 4715 4712 4729 4768
subst 4711 4712 337 4714 4769
refl 4708
law 4771
subst 4710 4440 337 4770 4772
+ 1 4490
= 4491 4774
= 4487 1
+ 3494 4436
+ 3502 4486
= 4778 3807
= 4486 1
+ 3818 3817
+ 3821 3820
= 4782 1
+ 316 3817
+ 310 4784
+ 355 3820
+ 313 4786
= 4787 418
= 4786 1
+ 313 2626
+ 355 354
+ 353 4791
= 4792 439
refl 4790
law 4794
subst 4793 2626 2586 2630 4795
spec 2017 315 2018
subst 4789 4790 3495 4796 4797
refl 4785
law 4799
subst 4788 4784 3495 4798 4800
+ 3821 1
= 4802 2024
spec 1290 316 1291
spec 4803 3817 4804
subst 4783 4785 3496 4801 4805
+ 3818 215
+ 3821 272
= 4808 4802
refl 4807
law 4810
subst 4809 215 3817 3869 4811
+ 1 272
= 4486 4813
refl 4436
law 4815
subst 4814 216 3818 3856 4816
subst 4780 4807 4781 4812 4817
subst 4780 4781 3496 4806 4818
refl 4777
law 4820
subst 4779 4436 3496 4819 4821
+ 1 4486
= 4487 4823
= 4485 1
+ 2410 4434
+ 3884 4484
= 4827 4073
= 4484 1
+ 2318 0
add0 2318
law 4831
+ 2318 211
+ 3887 262
+ 3887 1
= 4834 4835
refl 4833
law 4837
subst 4836 211 0 4203 4838
+ 1 262
= 4484 4840
refl 4434
law 4842
subst 4841 212 2318 4189 4843
subst 4829 4833 4830 4839 4844
subst 4829 4830 2318 4832 4845
refl 4826
law 4847
subst 4828 4434 2318 4846 4848
+ 1 4484
= 4485 4850
= 4483 1
+ 0 2410
spec 3 2410 166
+ 0 208
+ 0 250
= 4856 2
refl 4855
law 4858
subst 4857 208 2410 4337 4859
+ 1 250
= 4483 4861
refl 4433
law 4863
subst 4862 209 0 4229 4864
subst 4852 4855 4853 4860 4865
subst 4852 4853 2410 4854 4866
refl 4435
law 4868
subst 4851 4433 2410 4867 4869
subst 4825 4826 3881 4849 4870
subst 4825 3881 3494 4079 4871
refl 4437
law 4873
subst 4824 4435 3494 4872 4874
subst 4776 4777 3497 4822 4875
subst 4776 3497 3056 3812 4876
subst 4775 4437 3056 4877 4494
subst 4585 4708 4586 4773 4878
subst 4585 4586 4506 4707 4879
refl 4582
law 4881
subst 4584 4441 4506 4880 4882
+ 1 4491
= 4499 4884
refl 4480
law 4886
subst 4885 162 1323 1331 4887
subst 4501 4582 4507 4883 4888
subst 4501 4507 332 4581 4889
subst 4500 4480 332 4890 4887
+ 161 324
+ 313 4892
+ 312 4893
+ 311 4894
+ 310 4895
+ 5 4896
+ 821 4897
+ 159 4512
+ 353 4899
+ 352 4900
+ 351 4901
+ 313 4902
+ 17 4903
+ 829 4904
= 4905 1
+ 159 4897
+ 1 4907
+ 171 4904
+ 5 4909
= 4910 8
= 4909 1
+ 159 4896
+ 5 4913
+ 171 4903
+ 17 4915
= 4916 25
= 4915 1
+ 159 4895
+ 310 4919
+ 171 4902
+ 313 4921
= 4922 418
= 4921 1
+ 159 4894
+ 311 4925
+ 171 4901
+ 351 4927
= 4928 425
= 4927 1
+ 159 4893
+ 312 4931
+ 171 4900
+ 352 4933
= 4934 432
= 4933 1
+ 159 4892
+ 313 4937
+ 171 4899
+ 353 4939
= 4940 439
spec 3138 324 3144
refl 4938
law 4943
subst 4941 4937 326 4942 4944
spec 3553 4892 3554
subst 4936 4938 327 4945 4946
refl 4932
law 4948
subst 4935 4931 327 4947 4949
spec 3912 4893 3913
subst 4930 4932 328 4950 4951
refl 4926
law 4953
subst 4929 4925 328 4952 4954
spec 3920 4894 3921
subst 4924 4926 329 4955 4956
refl 4920
law 4958
subst 4923 4919 329 4957 4959
spec 3561 4895 3562
subst 4918 4920 330 4960 4961
refl 4914
law 4963
subst 4917 4913 330 4962 4964
spec 3151 4896 3152
subst 4912 4914 331 4965 4966
refl 4908
law 4968
subst 4911 4907 331 4967 4969
= 1320 929
spec 22 159 3421
spec 4971 4897 4972
subst 4906 4908 332 4970 4973
+ 821 4450
+ 829 4477
= 4976 1320
= 4477 1
+ 820 336
+ 828 318
= 4980 1
+ 819 336
+ 5 4982
+ 827 318
+ 17 4984
= 4985 25
= 4984 1
+ 818 336
+ 310 4988
+ 826 318
+ 313 4990
= 4991 418
= 4990 1
+ 817 336
+ 311 4994
+ 825 318
+ 351 4996
= 4997 425
= 4996 1
+ 816 336
+ 312 5000
+ 824 318
+ 352 5002
= 5003 432
= 5002 1
+ 815 336
+ 313 5006
+ 823 318
+ 353 5008
= 5009 439
= 5008 1
+ 341 336
+ 161 5012
+ 361 318
+ 159 5014
= 5015 160
= 5014 1
+ 340 336
+ 314 5018
+ 360 318
+ 317 5020
= 5021 459
= 5020 1
+ 339 336
+ 315 5024
+ 359 318
+ 354 5026
= 5027 466
= 5026 1
+ 338 336
+ 316 5030
+ 358 318
+ 355 5032
= 5033 473
= 5032 1
+ 337 336
+ 317 5036
+ 357 318
+ 356 5038
= 5039 480
= 5038 1
+ 153 2951
+ 156 2953
= 5043 482
refl 5042
law 5045
subst 5044 2951 319 2970 5046
spec 1152 336 1158
subst 5041 5042 320 5047 5048
refl 5037
law 5050
subst 5040 5036 320 5049 5051
spec 1167 336 1173
subst 5035 5037 321 5052 5053
refl 5031
law 5055
subst 5034 5030 321 5054 5056
spec 1182 336 1188
subst 5029 5031 322 5057 5058
refl 5025
law 5060
subst 5028 5024 322 5059 5061
spec 1197 336 1203
subst 5023 5025 323 5062 5063
refl 5019
law 5065
subst 5022 5018 323 5064 5066
spec 1212 336 1218
subst 5017 5019 324 5067 5068
refl 5013
law 5070
subst 5016 5012 324 5069 5071
spec 1227 336 1232
subst 5011 5013 4892 5072 5073
refl 5007
law 5075
subst 5010 5006 4892 5074 5076
spec 1241 336 1247
subst 5005 5007 4893 5077 5078
refl 5001
law 5080
subst 5004 5000 4893 5079 5081
spec 1256 336 1262
subst 4999 5001 4894 5082 5083
refl 4995
law 5085
subst 4998 4994 4894 5084 5086
spec 1271 336 1277
subst 4993 4995 4895 5087 5088
refl 4989
law 5090
subst 4992 4988 4895 5089 5091
spec 1286 336 1292
subst 4987 4989 4896 5092 5093
refl 4983
law 5095
subst 4986 4982 4896 5094 5096
spec 1301 336 1307
subst 4981 4983 4897 5097 5098
+ 820 4449
+ 828 4476
= 5101 1299
= 4476 1
+ 336 0
add0 336
law 5105
+ 336 4448
+ 318 4475
= 5108 799
= 4475 1
* 337 0
mul0 337
law 5112
= 4475 1327
refl 4448
law 5115
subst 5114 154 337 2059 5116
subst 5110 5111 0 5113 5117
refl 5107
law 5119
subst 5109 4448 0 5118 5120
+ 1 4475
= 4476 5122
= 4474 1
* 336 51
* 318 51
= 5126 1
+ 2154 4116
+ 4116 2506
= 5129 1
+ 156 4116
+ 155 2506
= 5132 484
refl 5131
law 5134
subst 5133 4116 155 4266 5135
= 5129 4270
refl 5128
law 5138
subst 5137 2154 156 4122 5139
subst 5130 5131 336 5136 5140
* 318 1
+ 4135 4279
= 5142 5143
* 802 1
+ 4279 56
= 5145 5146
all 5147
spec 77 156 166
spec 5148 155 5149
spec 5144 51 5150
subst 5127 5128 336 5141 5151
= 4474 52
refl 4447
law 5154
subst 5153 157 336 2680 5155
subst 5124 5125 336 5152 5156
refl 4449
law 5158
subst 5123 4447 336 5157 5159
subst 5103 5107 5104 5121 5160
subst 5103 5104 336 5106 5161
refl 5100
law 5163
subst 5102 4449 336 5162 5164
+ 1 4476
= 4477 5166
= 4473 1
+ 1398 4445
+ 1408 4472
= 5170 1757
= 4472 1
+ 1768 1767
+ 1771 1770
= 5174 1
+ 311 1399
+ 312 5176
+ 352 425
+ 351 432
= 5178 5179
spec 896 311 897
spec 5180 1399 5181
+ 314 1767
+ 312 5183
+ 317 1770
+ 352 5185
= 5186 432
spec 3966 317 3967
refl 5184
law 5189
subst 5187 5183 5176 5188 5190
+ 1771 1
= 5192 3957
spec 1260 314 1261
spec 5193 1767 5194
subst 5175 5184 5177 5191 5195
subst 5175 5177 1401 5182 5196
+ 1768 199
+ 1771 295
= 5199 5192
refl 5198
law 5201
subst 5200 199 1767 1870 5202
+ 1 295
= 4472 5204
refl 4445
law 5206
subst 5205 201 1768 1838 5207
subst 5172 5198 5173 5203 5208
subst 5172 5173 1401 5197 5209
refl 5169
law 5211
subst 5171 4445 1401 5210 5212
+ 1 4472
= 4473 5214
= 4471 1
+ 1884 4443
+ 1891 4470
= 5218 2110
= 4470 1
+ 1887 0
add0 1887
law 5222
+ 1887 189
+ 1894 291
+ 1894 1
= 5225 5226
refl 5224
law 5228
subst 5227 189 0 2389 5229
+ 1 291
= 4470 5231
refl 4443
law 5233
subst 5232 195 1887 2309 5234
subst 5220 5224 5221 5230 5235
subst 5220 5221 1887 5223 5236
refl 5217
law 5238
subst 5219 4443 1887 5237 5239
+ 1 4470
= 4471 5241
= 4469 1
+ 0 1884
spec 3 1884 166
+ 0 176
+ 0 288
= 5247 2
refl 5246
law 5249
subst 5248 176 1884 2656 5250
+ 1 288
= 4469 5252
refl 4442
law 5254
subst 5253 182 0 2474 5255
subst 5243 5246 5244 5251 5256
subst 5243 5244 1884 5245 5257
refl 4444
law 5259
subst 5242 4442 1884 5258 5260
subst 5216 5217 1888 5240 5261
subst 5216 1888 1398 2116 5262
refl 4446
law 5264
subst 5215 4444 1398 5263 5265
subst 5168 5169 1402 5213 5266
subst 5168 1402 820 1762 5267
refl 4450
law 5269
subst 5167 4446 820 5268 5270
subst 4978 5100 4979 5165 5271
subst 4978 4979 4897 5099 5272
refl 4975
law 5274
subst 4977 4450 4897 5273 5275
+ 1 4477
= 4478 5277
refl 4452
law 5279
subst 5278 160 821 1377 5280
subst 4479 4975 4898 5276 5281
subst 4479 4898 332 4974 5282
subst 4479 332 4480 4891 5283
subst 4479 4480 4453 4498 5284
mp 4454 4468 5285
intro 5286
+ 52 4489
+ 4487 5288
+ 4474 1327
+ 4473 5290
= 5289 5291
= 1 227
refl 154
law 5294
subst 5293 154 157 166 5295
+ 1828 272
+ 4485 5297
+ 4474 4489
+ 5298 5299
+ 296 1860
+ 4471 5301
+ 5302 5299
= 5300 5303
+ 52 262
+ 4483 5305
+ 296 272
+ 5306 5307
+ 5308 5299
+ 292 1327
+ 4469 5310
+ 5311 5307
+ 5312 5299
= 5309 5313
+ 1327 250
+ 292 262
+ 5315 5316
+ 5317 5307
+ 5318 5299
+ 289 52
+ 5320 5316
+ 5321 5307
+ 5322 5299
= 5319 5323
+ 182 208
+ 195 211
+ 5325 5326
+ 201 215
+ 5327 5328
+ 4447 4439
+ 5329 5330
refl 5331
law 5332
subst 5324 181 175 4416 5333
subst 5314 194 188 4404 5334
subst 5304 200 198 4392 5335
subst 5292 157 154 5296 5336
mp 4451 5287 5337
intro 5338
mp 164 4432 5339
intro 5340
intro 5341
intro 5342
intro 5343
gen 5344
gen 5345
gen 5346
gen 5347
gen 5348
gen 5349
gen 5350
gen 5351
gen 5352
gen 5353
gen 5354
gen 5355
gen 5356
gen 5357
intro 5358
+ 161 1
= 5360 119
imp 5361 80
all 5362
imp 5363 80
imp 5364 80
= 120 161
imp 5366 80
all 5367
imp 5368 80
= 17 119
imp 5370 80
+ 139 138
+ 142 141
= 5372 5373
spec 105 1 166
mp 99 5375 166
+ 161 100
= 5377 159
* 119 100
* 17 161
* 119 161
+ 5380 5381
+ 5379 5382
+ 125 5382
= 5383 5384
= 5379 125
* 161 100
= 5387 5379
= 161 119
imp 5388 5389
* 159 100
= 5391 126
= 159 5
imp 5392 5393
all 5394
spec 134 119 166
spec 5395 17 5396
spec 5390 1 5397
* 161 6
+ 5399 1
* 119 6
+ 5401 1
= 5400 5402
= 5399 5401
imp 5403 5404
* 159 89
+ 5406 1
= 5407 8
= 5406 5
imp 5408 5409
all 5410
spec 40 5379 166
spec 5411 125 5412
spec 5405 5382 5413
mp 5385 5414 166
mp 5386 5398 5415
intro 5416
* 119 159
* 161 159
+ 5418 5419
+ 5399 5420
= 5421 1
* 119 5377
+ 5380 5423
+ 159 6
* 161 5425
+ 5418 5426
= 5427 1
* 17 5377
+ 5381 5429
* 119 5425
+ 5419 5431
= 5432 1
+ 17 5382
+ 139 5434
+ 5401 5420
= 1 5436
= 5436 1
+ 139 17
+ 5439 5382
+ 138 119
+ 5441 1
+ 138 120
= 5442 5443
+ 5380 5
+ 5445 1
+ 5380 8
= 5446 5447
all 5448
spec 23 139 166
spec 5449 17 5450
spec 5444 5382 5451
+ 1 5420
= 5436 5453
= 5401 1
+ 51 1
* 17 5456
+ 51 5
* 119 5458
= 5459 1
+ 17 139
+ 1 119
= 120 5462
spec 15 17 166
spec 5463 139 5464
+ 2132 67
* 119 51
* 119 5
+ 5467 5468
= 5469 1
+ 17 67
+ 119 5468
= 5472 120
= 1849 141
spec 63 17 166
spec 5474 1 5475
refl 5471
law 5477
subst 5473 67 139 5476 5478
+ 1 5468
= 5469 5480
spec 53 17 166
refl 5466
law 5483
subst 5481 2132 17 5482 5484
subst 5470 5471 5461 5479 5485
* 119 5456
+ 5467 1849
= 5487 5488
* 161 8
* 161 5
+ 5491 1815
= 5490 5492
all 5493
spec 71 17 166
spec 5494 51 5495
spec 5489 1 5496
subst 5460 5466 5461 5486 5497
subst 5460 5461 5439 5465 5498
= 5401 1849
= 6 1
+ 1 51
spec 15 1 166
spec 14 51 5503
+ 5 51
= 1 5505
= 5505 1
+ 1 0
s 5508
+ 5 0
s 5510
= 5511 100
add0 1
law 5513
refl 5509
law 5515
subst 5512 5508 1 5514 5516
addS 1 0
law 5518
subst 5507 5509 100 5517 5519
refl 5502
law 5521
subst 5506 5502 100 5520 5522
subst 5501 5502 5456 5504 5523
refl 125
law 5525
subst 5500 100 5456 5524 5526
subst 5455 5457 5439 5499 5527
refl 5384
law 5529
subst 5454 125 5439 5528 5530
subst 5438 5440 5435 5452 5531
subst 5437 5384 5435 5532 5530
+ 17 5380
+ 139 5534
+ 5381 5535
+ 119 5418
+ 138 5537
+ 5419 5538
= 5539 1
+ 5381 5534
+ 139 5541
+ 5419 5537
+ 138 5543
+ 138 1
= 5544 5545
= 5543 1
+ 5381 5380
+ 17 5548
+ 5419 5418
+ 119 5550
= 5551 120
+ 5419 1
+ 1 5419
= 5553 5554
spec 15 5381 166
spec 5555 5380 5556
refl 5549
law 5558
subst 5552 5548 5382 5557 5559
+ 5419 120
+ 119 5553
= 5561 5562
* 159 171
+ 5564 8
+ 5564 1
+ 5 5566
= 5565 5567
all 5568
spec 34 5381 166
spec 5569 17 5570
spec 5563 5380 5571
subst 5547 5549 5434 5560 5572
refl 5542
law 5574
subst 5546 5541 5434 5573 5575
+ 5419 5545
+ 138 5553
= 5577 5578
spec 5569 139 5570
spec 5579 5534 5580
subst 5540 5542 5435 5576 5581
= 5432 5553
= 5431 1
+ 1 161
+ 51 5585
* 17 5586
+ 5 159
+ 51 5588
* 119 5589
= 5590 1
+ 139 5380
+ 17 5592
+ 119 5545
= 5594 5443
+ 161 8
+ 5 5360
= 5596 5597
all 5598
spec 34 17 166
spec 5599 139 5600
spec 5595 5380 5601
* 17 5585
+ 2132 5603
* 119 5588
+ 5467 5605
= 5606 1
+ 17 5603
+ 119 5605
= 5609 120
= 5605 1
+ 67 5380
+ 5468 5418
+ 1 5418
= 5613 5614
refl 5612
law 5616
subst 5615 67 139 5476 5617
* 119 8
+ 5468 1849
= 5619 5620
spec 5494 1 5495
spec 5621 161 5622
subst 5611 5612 5592 5618 5623
refl 5608
law 5625
subst 5610 5603 5592 5624 5626
+ 1 5605
= 5606 5628
refl 5604
law 5630
subst 5629 2132 17 5482 5631
subst 5607 5608 5593 5627 5632
spec 5489 5585 5496
subst 5591 5604 5593 5633 5634
subst 5591 5593 5535 5602 5635
= 5431 1849
= 5425 1
+ 161 5456
+ 159 5458
= 5640 1
+ 51 5360
+ 51 1819
= 5643 5456
spec 1329 1 1330
refl 5642
law 5646
subst 5644 5360 5585 5645 5647
+ 159 5456
+ 51 160
= 5649 5650
spec 931 51 932
spec 5651 1 5652
subst 5641 5642 5586 5648 5653
= 5425 160
refl 5377
law 5656
subst 5655 100 5456 5524 5657
subst 5638 5639 5586 5654 5658
refl 5429
law 5660
subst 5637 5377 5586 5659 5661
subst 5584 5587 5535 5636 5662
refl 5430
law 5664
subst 5583 5429 5535 5663 5665
subst 5433 5536 5435 5582 5666
subst 5433 5435 5384 5533 5667
+ 5418 1815
+ 5419 1849
= 5669 5670
= 1 5425
subst 5672 5377 159 166 5657
subst 5671 159 5377 5673 166
subst 5428 5430 5384 5668 5674
+ 119 5381
+ 5380 5676
+ 141 5677
= 1 5427
+ 141 5676
+ 5380 5680
* 5 161
+ 5682 1
+ 5418 5683
+ 5418 1
+ 5682 5685
= 5684 5686
* 161 171
+ 5688 8
+ 5688 1
+ 5 5690
= 5689 5691
all 5692
spec 34 5380 166
spec 5693 141 5694
spec 5687 5676 5695
= 5427 5685
= 5426 1
* 119 5586
* 161 5589
= 5700 1
+ 141 5381
+ 119 5702
+ 161 5683
+ 5682 5360
= 5704 5705
all 927
spec 34 119 166
spec 5707 141 5708
spec 5706 5381 5709
* 119 5585
+ 5467 5711
* 161 5588
+ 2484 5713
= 5714 1
+ 119 5711
+ 161 5713
= 5717 5360
= 5713 1
+ 1849 5381
+ 5491 5419
= 5721 5554
* 1 161
= 1815 5723
spec 63 119 166
spec 5724 1 5725
refl 5720
law 5727
subst 5722 1849 141 5726 5728
* 159 8
* 159 5
+ 5731 1821
= 5730 5732
all 5733
spec 71 119 166
spec 5734 1 5735
spec 5493 161 5736
subst 5719 5720 5702 5729 5737
refl 5716
law 5739
subst 5718 5711 5702 5738 5740
+ 1 5713
= 5714 5742
spec 53 119 166
refl 5712
law 5745
subst 5743 5467 119 5744 5746
subst 5715 5716 5703 5741 5747
* 161 5456
+ 2484 1815
= 5749 5750
spec 5734 51 5735
spec 5751 5585 5752
subst 5701 5712 5703 5748 5753
subst 5701 5703 5680 5710 5754
= 5426 1815
refl 5423
law 5757
subst 5756 5377 5586 5659 5758
subst 5698 5699 5680 5755 5759
refl 5424
law 5761
subst 5697 5423 5680 5760 5762
subst 5428 5681 5678 5696 5763
subst 5679 5424 5678 5764 5762
+ 141 119
+ 5766 5382
+ 5682 161
+ 5768 5420
= 5769 1
+ 119 5382
+ 141 5771
+ 161 5420
+ 5682 5773
= 5774 5683
+ 161 5685
+ 5418 5360
= 5776 5777
spec 5707 5380 5708
spec 5778 5381 5779
refl 5772
law 5781
subst 5775 5771 5677 5780 5782
+ 5768 1
= 5784 5705
* 17 159
+ 5786 5
+ 5787 1
+ 5786 8
= 5788 5789
all 5790
spec 23 141 166
spec 5791 119 5792
spec 5785 5382 5793
subst 5770 5772 5678 5783 5794
= 5421 5453
= 5399 1
* 161 5458
= 5798 1
+ 119 141
= 5360 5585
spec 15 119 166
spec 5801 141 5802
+ 2484 5491
= 5804 1
+ 119 1849
+ 161 5491
= 5807 5360
refl 5806
law 5809
subst 5808 1849 141 5726 5810
+ 1 5491
= 5804 5812
refl 5488
law 5814
subst 5813 5467 119 5744 5815
subst 5805 5806 5800 5811 5816
spec 5751 1 5752
subst 5799 5488 5800 5817 5818
subst 5799 5800 5766 5803 5819
= 5399 1815
refl 5379
law 5822
subst 5821 100 5456 5524 5823
subst 5797 5487 5766 5820 5824
refl 5383
law 5826
subst 5796 5379 5766 5825 5827
subst 5422 5767 5678 5795 5828
subst 5422 5678 5424 5765 5829
subst 5422 5424 5384 5675 5830
mp 5385 5417 5831
intro 5832
= 160 171
= 1 6
= 1 17
refl 5
law 5837
subst 5836 5 100 166 5838
refl 100
law 5840
subst 5835 100 5 5839 5841
subst 5834 5 100 5842 166
mp 5378 5833 5843
mp 136 166 5844
intro 5845
gen 5846
mp 103 5376 5847
intro 5848
dne 5849
intro 5850
= 119 161
= 161 1
= 161 5360
= 1 5
refl 1
law 5856
subst 5855 1 0 166 5857
+ 161 0
= 1 5859
+ 119 0
add0 119
law 5862
refl 5861
law 5864
subst 5860 5861 119 5863 5865
subst 5854 0 1 5858 5866
subst 5853 120 161 166 5867
mp 5852 166 5868
intro 5869
mp 99 5851 5870
mp 37 166 5871
intro 5872
gen 5873
mp 5368 166 5874
intro 5875
dne 5876
intro 5877
+ 138 5380
= 5879 1
+ 5380 138
= 5881 1
* 17 119
+ 5883 5682
= 1 5884
+ 5883 1
+ 1 5883
= 5886 5887
spec 15 142 166
spec 5888 141 5889
refl 5373
law 5891
subst 5885 5373 143 5890 5892
subst 5882 143 5373 5893 166
= 1 5881
+ 5380 1
+ 1 5380
= 5896 5897
spec 15 138 166
spec 5898 139 5899
refl 140
law 5901
subst 5895 140 5372 5900 5902
subst 5880 140 5373 5894 5903
mp 5374 5878 5904
intro 5905
= 1 119
refl 17
law 5908
subst 5907 17 119 166 5909
mp 136 166 5910
intro 5911
mp 5371 5906 5912
intro 5913
= 160 5
imp 5915 80
all 5916
imp 5917 80
imp 5918 80
= 8 159
imp 5920 80
all 5921
imp 5922 80
imp 5919 5923
spec 113 119 166
spec 5924 17 5925
mp 5365 5926 166
mp 5369 5914 5927
mp 145 166 5928
intro 5929
+ 159 100
= 5931 161
+ 5418 5786
+ 125 5933
+ 5379 5933
= 5934 5935
= 125 5379
= 5379 5387
imp 5938 5852
= 5387 126
= 161 5
imp 5940 5941
all 5942
spec 134 17 166
spec 5943 119 5944
spec 5939 1 5945
= 5402 5400
= 5401 5399
imp 5947 5948
* 161 89
+ 5950 1
= 5951 8
= 5950 5
imp 5952 5953
all 5954
spec 40 125 166
spec 5955 5379 5956
spec 5949 5933 5957
mp 5936 5958 166
mp 5937 5946 5959
subst 5907 17 119 5960 5909
intro 5961
* 119 171
+ 5688 5963
+ 5401 5964
= 5965 1
* 17 5931
+ 5418 5967
+ 171 6
* 119 5969
+ 5688 5970
= 5971 1
* 119 5931
+ 5786 5973
* 161 5969
+ 5963 5975
= 5976 1
+ 5786 5537
+ 141 5978
+ 5399 5964
= 1 5980
= 5980 1
+ 5786 5418
+ 5766 5983
+ 5963 5688
+ 5768 5985
= 5986 1
+ 119 5983
+ 141 5988
+ 161 5985
+ 5682 5990
= 5991 5683
+ 5963 1
+ 161 5993
+ 5963 5360
= 5994 5995
spec 5707 5786 5708
spec 5996 5418 5997
refl 5989
law 5999
subst 5992 5988 5978 5998 6000
spec 5785 5983 5793
subst 5987 5989 5979 6001 6002
+ 5766 5933
+ 5768 5964
= 6005 5784
+ 1 5688
= 5690 6007
spec 15 5418 166
spec 6008 5786 6009
refl 6004
law 6011
subst 6006 5933 5983 6010 6012
+ 1 5964
= 5980 6014
refl 5935
law 6016
subst 6015 5379 5766 5825 6017
subst 5982 6004 5984 6013 6018
subst 5982 5984 5979 6003 6019
subst 5981 5935 5979 6020 6017
+ 141 5537
+ 5786 6022
+ 5963 5683
+ 5682 5993
= 6024 6025
* 161 168
+ 6027 8
+ 6027 1
+ 5 6029
= 6028 6030
all 6031
spec 34 5786 166
spec 6032 141 6033
spec 6026 5537 6034
= 5976 5993
= 5975 1
+ 51 821
* 119 6038
+ 51 829
* 161 6040
= 6041 1
+ 141 5418
+ 119 6043
spec 5706 5418 5709
* 119 821
+ 5467 6046
* 161 829
+ 2484 6048
= 6049 1
+ 119 6046
+ 161 6048
= 6052 5360
= 6048 1
+ 1849 5418
+ 5491 5688
= 6056 6007
refl 6055
law 6058
subst 6057 1849 141 5726 6059
spec 5493 159 5736
subst 6054 6055 6043 6060 6061
refl 6051
law 6063
subst 6053 6046 6043 6062 6064
+ 1 6048
= 6049 6066
refl 6047
law 6068
subst 6067 5467 119 5744 6069
subst 6050 6051 6044 6065 6070
spec 5751 821 5752
subst 6042 6047 6044 6071 6072
subst 6042 6044 6022 6045 6073
= 5975 1815
= 5969 1
+ 171 5458
= 6077 1
+ 51 279
= 6079 5456
refl 5650
law 6081
subst 6080 160 821 1377 6082
+ 171 5456
+ 51 452
= 6084 6085
spec 3142 51 3143
spec 6086 1 6087
subst 6078 5650 6038 6083 6088
= 5969 452
refl 5931
law 6091
subst 6090 100 5456 5524 6092
subst 6076 5649 6038 6089 6093
refl 5973
law 6095
subst 6075 5931 6038 6094 6096
subst 6037 6039 6022 6074 6097
refl 5974
law 6099
subst 6036 5973 6022 6098 6100
subst 5977 6023 5979 6035 6101
subst 5977 5979 5935 6021 6102
+ 5688 1849
+ 5963 1815
= 6104 6105
= 1 5969
subst 6107 5931 161 166 6092
subst 6106 161 5931 6108 166
subst 5972 5974 5935 6103 6109
+ 17 5983
+ 139 6111
= 1 5971
+ 17 5786
+ 139 6114
+ 5418 6115
+ 119 5963
+ 138 6117
+ 5688 6118
= 6119 1
+ 5418 6114
+ 139 6121
+ 5688 6117
+ 138 6123
= 6124 5545
= 6123 1
+ 17 5933
+ 119 5964
= 6128 120
refl 6127
law 6130
subst 6129 5933 5983 6010 6131
+ 5688 120
+ 119 5690
= 6133 6134
* 159 168
+ 6136 8
+ 6136 1
+ 5 6138
= 6137 6139
all 6140
spec 34 5418 166
spec 6141 17 6142
spec 6135 5786 6143
subst 6126 6127 6111 6132 6144
refl 6122
law 6146
subst 6125 6121 6111 6145 6147
+ 5688 5545
+ 138 5690
= 6149 6150
spec 6141 139 6142
spec 6151 6114 6152
subst 6120 6122 6112 6148 6153
= 5971 5690
= 5970 1
* 17 6038
* 119 6040
= 6158 1
+ 139 5786
+ 17 6160
spec 5595 5786 5601
* 17 821
+ 2132 6163
* 119 829
+ 5467 6165
= 6166 1
+ 17 6163
+ 119 6165
= 6169 120
= 6165 1
+ 67 5786
+ 5468 5963
+ 1 5963
= 6173 6174
refl 6172
law 6176
subst 6175 67 139 5476 6177
spec 5621 159 5622
subst 6171 6172 6160 6178 6179
refl 6168
law 6181
subst 6170 6163 6160 6180 6182
+ 1 6165
= 6166 6184
refl 6164
law 6186
subst 6185 2132 17 5482 6187
subst 6167 6168 6161 6183 6188
spec 5489 821 5496
subst 6159 6164 6161 6189 6190
subst 6159 6161 6115 6162 6191
= 5970 1849
refl 5967
law 6194
subst 6193 5931 6038 6094 6195
subst 6156 6157 6115 6192 6196
refl 5968
law 6198
subst 6155 5967 6115 6197 6199
subst 5972 6116 6112 6154 6200
subst 6113 5968 6112 6201 6199
+ 5439 5983
spec 5444 5983 5451
+ 5439 5933
+ 5441 5964
= 6206 5442
refl 6205
law 6208
subst 6207 5933 5983 6010 6209
= 5965 6014
refl 5934
law 6212
subst 6211 125 5439 5528 6213
subst 5966 6205 6203 6210 6214
subst 5966 6203 6112 6204 6215
subst 5966 6112 5968 6202 6216
subst 5966 5968 5935 6110 6217
mp 5936 5962 6218
intro 6219
= 452 159
subst 6221 5 100 5842 166
mp 5932 6220 6222
mp 136 166 6223
intro 6224
gen 6225
mp 103 5376 6226
intro 6227
dne 6228
intro 6229
= 159 1
= 159 160
+ 159 0
= 1 6233
add0 161
law 6235
refl 5859
law 6237
subst 6234 5859 161 6236 6238
subst 6232 0 1 5858 6239
subst 6231 5360 119 166 6240
mp 5389 166 6241
intro 6242
mp 99 6230 6243
mp 37 166 6244
intro 6245
gen 6246
mp 5363 166 6247
intro 6248
dne 6249
mp 145 166 6250
intro 6251
mp 5365 5930 6252
intro 6253
dne 6254
intro 6255
intro 6256
gen 6257
gen 6258
gen 6259
gen 6260
mp 151 5359 6261
intro 6262
imp 124 80
= 126 125
= 25 119
imp 6266 80
all 6267
imp 6268 80
imp 5937 5370
imp 5369 6270
= 5360 17
imp 6272 80
all 6273
imp 6274 80
= 5379 126
= 119 5
imp 6276 6277
imp 6275 6278
all 6279
spec 131 5 166
spec 6280 17 6281
spec 6271 1 6282
= 5360 5
imp 6284 80
all 6285
imp 6286 80
imp 6287 80
= 8 161
imp 6289 80
all 6290
imp 6291 80
imp 6288 6292
spec 113 17 166
spec 6293 5 6294
mp 6264 6295 166
mp 6269 6283 6296
= 1 5401
subst 6298 125 126 166 5526
mp 6265 6297 6299
subst 5836 5 17 6300 5838
mp 37 166 6301
intro 6302
imp 5386 136
imp 5364 6304
= 160 17
imp 6306 80
all 6307
imp 6308 80
imp 6309 5942
all 6310
spec 131 17 166
spec 6311 5 6312
spec 6305 1 6313
mp 124 6314 166
mp 127 6315 166
mp 37 166 6316
intro 6317
mp 6264 6303 6318
intro 6319
dne 6320
intro 6321
gen 6322
gen 6323
gen 6324
mp 135 6263 6325
intro 6326
* 1 6
= 6328 0
subst 5853 120 17 166 5867
intro 6330
+ 61 1
= 6332 0
+ 142 1
= 6334 0
imp 6335 98
spec 117 61 166
spec 6336 1 6337
+ 142 5
= 6339 1
* 5 89
= 1 6341
mulS 1 5
law 6343
refl 6328
law 6345
subst 6342 6328 6332 6344 6346
subst 6340 6328 0 166 6347
mp 6333 6338 6348
mp 98 6331 6349
intro 6350
+ 5401 6328
+ 5401 0
= 6352 6353
+ 1 6341
= 6355 5508
= 6341 0
imp 6356 6357
s 119
* 17 6359
+ 1 6360
= 6361 13
= 6360 5
imp 6362 6363
all 6364
spec 46 6328 166
spec 6365 0 6366
spec 6358 5401 6367
+ 5950 6341
= 6369 1
* 120 6
* 162 89
= 6372 1
* 17 6
* 119 89
= 6375 1
+ 5950 0
= 1 6377
add0 5401
law 6379
refl 6353
law 6381
subst 6378 6353 5401 6380 6382
= 1 5950
refl 5401
law 6385
subst 6384 5401 6374 166 6386
subst 6376 5401 6353 6383 6387
* 1 89
= 6372 6389
refl 6371
law 6391
subst 6390 120 17 166 6392
subst 6373 6374 6353 6388 6393
+ 61 5441
+ 1 6395
= 1 6372
* 5462 5458
+ 51 17
* 1323 6399
= 6400 1
+ 1 61
+ 6402 5441
+ 5 142
+ 6404 1
+ 5 6334
= 6405 6406
spec 22 61 3421
spec 6407 5441 6408
* 1 5458
+ 6410 5459
* 5 6399
* 161 6399
+ 6412 6413
= 6414 1
+ 6402 5459
+ 6404 6413
= 6417 6405
= 6413 1
+ 119 138
spec 5801 138 5802
* 161 17
+ 2484 6422
= 6423 1
+ 161 6422
= 6425 5360
spec 5724 5 5725
refl 5472
law 6428
subst 6426 5468 138 6427 6429
+ 1 6422
= 6423 6431
refl 5469
law 6433
subst 6432 5467 119 5744 6434
subst 6424 5472 6420 6430 6435
spec 5751 5 5752
subst 6419 5469 6420 6436 6437
subst 6419 6420 5441 6421 6438
refl 6416
law 6440
subst 6418 5459 5441 6439 6441
+ 1 6413
= 6414 6443
= 6412 1
+ 52 61
+ 1347 142
+ 1 142
= 6447 6448
refl 6446
law 6450
subst 6449 52 1 1360 6451
* 5 5456
+ 1347 56
= 6453 6454
spec 71 1 166
spec 70 51 6456
spec 6455 5 6457
subst 6445 6446 6402 6452 6458
refl 6411
law 6460
subst 6444 6410 6402 6459 6461
subst 6415 6416 6403 6442 6462
* 1323 1
+ 56 1815
= 6464 6465
spec 76 119 1369
spec 6466 5458 6467
subst 6401 6411 6403 6463 6468
subst 6401 6403 6396 6409 6469
* 5462 6
* 1323 89
= 6472 6464
= 89 1
= 25 42
spec 15 5 166
spec 6475 51 6476
+ 17 51
= 1 6478
= 6478 1
+ 17 0
s 6481
= 6482 100
add0 5
law 6484
refl 5511
law 6486
subst 6483 5510 5 6485 6487
addS 5 0
law 6489
subst 6480 5511 6 6488 6490
refl 5505
law 6492
subst 6479 5505 6 6491 6493
subst 6474 5505 5458 6477 6494
refl 6471
law 6496
subst 6473 6 5458 6495 6497
spec 5801 1 5802
subst 6390 120 5462 6499 6392
subst 6373 6471 6398 6498 6500
subst 6373 6398 6396 6470 6501
subst 6397 6371 6396 6502 6392
+ 5441 6402
+ 5380 161
+ 6505 6404
= 6506 1
+ 61 119
+ 1 6508
+ 138 6509
+ 142 161
+ 5 6511
+ 5380 6512
= 6513 1
+ 138 6508
+ 1 6515
+ 5380 6511
+ 5 6517
= 6518 8
+ 5380 6334
+ 142 5896
= 6520 6521
+ 5418 8
+ 5 5685
= 6523 6524
all 6525
spec 34 138 166
spec 6526 61 6527
spec 6522 119 6528
refl 6516
law 6530
subst 6519 6515 6395 6529 6531
+ 5 5896
= 5447 6533
spec 6526 1 6527
spec 6534 6508 6535
subst 6514 6516 6396 6532 6536
+ 119 6402
+ 138 6538
+ 161 6404
+ 5380 6540
= 6541 5896
= 6540 1
+ 119 61
+ 1 6544
+ 161 142
+ 5 6546
= 6547 8
spec 5801 61 5802
refl 6545
law 6550
subst 6548 6544 6508 6549 6551
spec 5707 1 5708
spec 5598 61 6553
subst 6543 6545 6509 6552 6554
refl 6539
law 6556
subst 6542 6538 6509 6555 6557
+ 6505 1
+ 5380 5360
= 6559 6560
+ 5418 5
+ 6562 1
= 6563 6523
all 6564
spec 23 138 166
spec 6565 119 6566
spec 6561 6402 6567
subst 6507 6539 6510 6558 6568
subst 6507 6510 6396 6537 6569
+ 5441 6328
+ 6505 6341
= 6572 6559
= 6341 1
= 6341 56
subst 6575 6 5458 6495 6346
subst 6574 6410 6402 6459 6576
refl 6571
law 6578
subst 6573 6328 6402 6577 6579
= 6369 6355
= 5950 1
= 5950 1815
subst 6583 6 5458 6495 6386
subst 6582 5459 5441 6439 6584
refl 6352
law 6586
subst 6581 5401 5441 6585 6587
subst 6370 6571 6504 6580 6588
subst 6370 6504 6396 6570 6589
subst 6370 6396 6371 6503 6590
subst 6370 6371 6353 6394 6591
mp 6354 6368 6592
mp 6329 6351 6593
mp 136 166 6594
intro 6595
gen 6596
mp 123 166 6597
intro 6598
dne 6599
intro 6600
intro 6601
gen 6602
gen 6603
gen 6604
mp 132 6327 6605
intro 6606
+ 5 100
= 6608 0
= 100 0
imp 6609 6610
imp 116 6611
all 6612
= 5508 0
= 0 0
imp 6614 6615
ind 116
refl 0
law 6618
intro 6619
mp 6616 6617 6620
= 9 0
nz 8
law 6623
s 18
= 6625 1
+ 17 6
= 1 6627
addS 5 1
law 6629
refl 6608
law 6631
subst 6628 6608 9 6630 6632
subst 6626 6608 0 166 6633
mp 6622 6624 6634
intro 6635
dne 6636
intro 6637
intro 6638
gen 6639
mp 6613 6621 6640
gen 6641
mp 118 6607 6642
intro 6643
= 90 5
imp 6645 80
all 6646
imp 6647 80
imp 6648 80
= 8 89
imp 6650 80
all 6651
imp 6652 80
imp 6649 6653
all 6654
imp 113 6655
all 6656
imp 83 80
imp 115 80
all 6659
imp 6660 80
imp 6658 6661
all 6662
ind 113
spec 83 1 166
mp 83 166 6665
intro 6666
dne 6667
intro 6668
gen 6669
mp 6663 6664 6670
= 25 6359
imp 6672 80
all 6673
imp 6674 80
s 161
= 8 6676
imp 6677 80
all 6678
imp 6679 80
= 8 119
imp 6681 80
all 6682
imp 6683 80
spec 96 1 166
spec 95 17 6685
= 120 5
imp 6687 80
all 6688
imp 6689 80
imp 6690 80
spec 6293 1 166
+ 6359 1
= 6693 17
imp 6694 80
all 6695
imp 6696 80
+ 6676 1
= 6698 5
imp 6699 80
all 6700
imp 6701 80
= 6698 6
imp 6703 80
all 6704
imp 6705 80
imp 6287 6706
spec 96 17 166
spec 6707 1 6708
mp 6690 6709 166
subst 6702 100 5 5839 6710
mp 6697 166 6711
intro 6712
mp 6691 6692 6713
mp 6684 6686 6714
subst 6680 100 5 5839 6715
mp 6675 166 6716
intro 6717
gen 6718
mp 103 5376 6719
intro 6720
dne 6721
mp 6653 166 6722
intro 6723
= 8 6359
imp 6725 80
all 6726
imp 6727 80
spec 83 6 166
subst 6728 0 1 5858 6729
mp 6653 166 6730
intro 6731
mp 99 6724 6732
intro 6733
dne 6734
intro 6735
gen 6736
intro 6737
gen 6738
mp 6657 6671 6739
mp 114 6644 6740
intro 6741
imp 6610 80
= 6 100
imp 6744 80
all 6745
imp 6746 80
imp 6743 6747
imp 105 6748
all 6749
imp 6615 80
= 0 100
imp 6752 80
all 6753
imp 6754 80
imp 6751 6755
ind 105
mp 6615 166 6619
intro 6758
dne 6759
intro 6760
mp 6756 6757 6761
= 100 100
spec 6745 1 166
mp 6763 6764 5841
intro 6765
intro 6766
intro 6767
gen 6768
mp 6750 6762 6769
mp 106 6742 6770
intro 6771
= 6693 89
imp 6773 80
all 6774
imp 6775 80
spec 6774 1 166
+ 6359 5
= 6778 100
= 1 1302
refl 25
law 6781
subst 6780 25 5 166 6782
subst 5836 5 25 6783 5838
= 6778 1
+ 51 42
s 25
s 1302
= 1 6788
= 6788 1
+ 42 51
+ 5 119
+ 6792 51
= 6793 1
+ 1 6399
+ 5 5456
+ 51 8
= 6796 6797
spec 34 1 166
spec 33 51 6799
spec 6798 17 6800
+ 1 6478
+ 119 51
+ 5 6803
= 6804 8
spec 5463 51 5464
refl 6802
law 6807
subst 6805 6478 6399 6806 6808
+ 6792 1
= 6810 835
spec 22 17 3421
spec 6811 51 6812
subst 6794 6802 6795 6809 6813
subst 6794 6795 6786 6801 6814
s 42
= 1 6793
+ 42 0
s 6818
+ 6792 0
s 6820
= 6821 100
add0 42
law 6823
refl 6819
law 6825
subst 6822 6818 42 6824 6826
addS 42 0
law 6828
subst 6794 6819 6816 6827 6829
refl 6791
law 6831
subst 6817 6791 6816 6830 6832
= 6788 100
spec 5463 1 5464
refl 6787
law 6836
subst 6834 25 42 6835 6837
subst 6790 6816 6791 6833 6838
subst 6790 6791 6786 6815 6839
subst 6789 6787 6786 6840 6837
+ 6399 1
+ 51 119
+ 6843 5
= 6844 1
+ 51 25
+ 51 1302
= 6847 5456
refl 6846
law 6849
subst 6848 25 42 6835 6850
+ 6843 1
+ 51 120
= 6852 6853
+ 5458 1
= 6855 6797
all 6856
spec 23 51 166
spec 6857 17 6858
spec 6854 1 6859
subst 6845 6846 6786 6851 6860
= 6778 13
= 6359 1
= 1 6803
= 6803 1
s 5861
= 6866 100
add0 17
law 6868
refl 6482
law 6870
subst 6867 6481 17 6869 6871
addS 17 0
law 6873
subst 6865 6482 89 6872 6874
refl 6478
law 6876
subst 6864 6478 89 6875 6877
subst 6863 6478 6399 6806 6878
refl 90
law 6880
subst 6862 89 6399 6879 6881
subst 6785 6842 6786 6861 6882
subst 6785 6786 6787 6841 6883
subst 6779 25 5 6784 6884
mp 91 6777 6885
intro 6886
mp 6776 166 6887
intro 6888
gen 6889
mp 87 166 6890
intro 6891
dne 6892
intro 6893
gen 6894
gen 6895
mp 97 6772 6896
intro 6897
spec 81 1 166
spec 3 1 166
mp 3 6899 6900
intro 6901
gen 6902
mp 84 6898 6903
intro 6904
+ 119 17
* 6906 5
= 6907 1
* 1 18
* 5 6906
= 6910 1
+ 139 61
+ 138 142
= 6913 1
+ 67 61
+ 5468 142
+ 5468 1
= 6916 6917
spec 63 1 166
spec 62 5 6919
refl 6915
law 6921
subst 6918 61 56 6920 6922
= 6913 6448
spec 62 17 6919
refl 6912
law 6926
subst 6924 139 67 6925 6927
subst 6914 6915 74 6923 6928
* 5 120
+ 138 56
= 6930 6931
spec 70 17 6456
spec 6932 5 6933
subst 6911 6912 74 6929 6934
* 6906 1
* 1 6906
= 6936 6937
spec 63 18 166
spec 6938 1 6939
subst 6908 6909 74 6935 6940
gen 6941
gen 6942
gen 6943
mp 78 6905 6944
intro 6945
* 17 6608
+ 66 125
= 6947 6948
imp 69 6949
all 6950
* 5 5508
* 5 0
+ 56 6953
= 6952 6954
ind 69
* 17 5510
= 6957 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 6961 6962
* 17 0
= 1 6964
mul0 5
law 6966
refl 6953
law 6968
subst 6965 6953 0 6967 6969
refl 6960
law 6971
subst 6963 0 6953 6970 6972
= 1 6961
add0 56
law 6975
subst 6974 6960 56 6976 6972
subst 6959 6960 6954 6973 6977
= 6957 67
refl 6952
law 6980
subst 6979 5508 1 5514 6981
subst 6958 56 6954 6978 6982
mp 6955 6956 6983
* 119 6627
= 6985 1
* 17 9
* 119 6625
= 6988 1
+ 65 17
* 119 18
+ 6991 119
= 6992 1
+ 68 17
* 119 17
+ 6995 5468
+ 6996 119
= 6997 1
+ 67 17
+ 66 6999
+ 5468 119
+ 6995 7001
+ 6995 1
= 7002 7003
mulS 17 1
law 7005
subst 6298 125 6999 7006 5526
refl 7000
law 7008
subst 7004 6999 125 7007 7009
+ 6996 1
+ 6995 6917
= 7011 7012
* 161 119
+ 7014 5
+ 7015 1
+ 7014 8
= 7016 7017
all 7018
spec 23 66 166
spec 7019 67 7020
spec 7013 17 7021
subst 6998 7000 6948 7010 7022
= 6992 5462
refl 6990
law 7025
subst 7024 65 68 166 7026
subst 6993 6994 6948 7023 7027
mulS 17 8
law 7029
subst 6989 6990 6948 7028 7030
= 6985 1849
refl 6947
law 7033
subst 7032 6608 9 6630 7034
subst 6986 6987 6948 7031 7035
intro 7036
gen 7037
mp 6951 6984 7038
gen 7039
gen 7040
mp 72 6946 7041
intro 7042
* 100 5
= 126 7044
imp 62 7045
all 7046
= 1327 48
ind 62
= 6953 1
* 0 5
= 1 7051
spec 49 1 166
refl 48
law 7054
subst 7052 48 0 7053 7055
mul0 1
law 7057
subst 7050 0 48 7056 7058
mp 7048 7049 7059
= 6374 1
+ 56 5
+ 66 17
= 7063 1
+ 61 5
* 6 17
= 1 7066
spec 59 1 166
spec 58 5 7068
refl 7044
law 7070
subst 7067 7044 7065 7069 7071
= 7063 42
refl 7062
law 7074
subst 7073 56 61 166 7075
subst 7064 7065 7044 7072 7076
mulS 5 1
law 7078
subst 7061 7062 7044 7077 7079
intro 7080
gen 7081
mp 7047 7060 7082
gen 7083
mp 64 7043 7084
intro 7085
* 6 100
+ 126 100
= 7087 7088
imp 58 7089
all 7090
* 100 0
+ 1327 0
= 7092 7093
ind 58
* 6 0
= 7096 1
= 0 1
+ 6953 0
= 1 7099
add0 1327
law 7101
refl 7093
law 7103
subst 7100 7093 1327 7102 7104
= 1 6953
refl 1327
law 7107
subst 7106 1327 0 7058 7108
subst 7098 1327 7093 7105 7109
mul0 100
law 7111
subst 7097 0 7093 7110 7112
mp 7094 7095 7113
* 89 6
= 7115 1
+ 55 6
* 89 5
+ 7118 89
= 7119 1
+ 57 6
+ 66 5
+ 7122 89
= 7123 1
+ 57 5
s 7125
+ 7122 17
s 7127
= 7128 1
+ 7062 1
s 7130
+ 7063 5
s 7132
= 7133 1
+ 7062 100
+ 7063 6
+ 1 6
= 7136 7137
= 1 6374
refl 126
law 7140
subst 7139 126 7062 7079 7141
refl 7135
law 7143
subst 7138 7062 126 7142 7144
= 1 7136
addS 7062 1
law 7147
subst 7146 7135 7131 7148 7144
subst 7134 7135 7088 7145 7149
= 7128 100
+ 7122 1
+ 6962 5
= 7152 7153
+ 6995 5
+ 7155 1
+ 7003 5
= 7156 7157
all 7158
spec 29 56 166
spec 7159 1 7160
spec 7154 5 7161
refl 7126
law 7163
subst 7151 7125 7130 7162 7164
subst 7129 7131 7088 7150 7165
addS 57 5
law 7167
subst 7124 7126 7088 7166 7168
+ 1 89
= 7119 7170
refl 7117
law 7172
subst 7171 55 57 166 7173
subst 7120 7121 7088 7169 7174
mulS 6 1
law 7176
subst 7116 7117 7088 7175 7177
intro 7178
gen 7179
mp 7091 7114 7180
gen 7181
mp 60 7086 7182
intro 7183
= 1347 1
+ 1327 1
+ 6953 5
= 7187 1
= 7187 13
refl 7186
law 7190
subst 7189 1327 0 7058 7191
subst 7188 2 1 6900 7192
mulS 1 0
law 7194
subst 7185 7186 1 7193 7195
gen 7196
mp 54 7184 7197
intro 7198
* 0 100
= 7200 0
imp 49 7201
all 7202
* 0 0
= 7204 0
ind 49
mul0 0
law 7207
mp 7205 7206 7208
* 0 6
= 7210 1
+ 48 0
+ 7051 0
= 7213 1
add0 48
law 7215
subst 7214 48 0 166 7216
mulS 0 1
law 7218
subst 7211 7212 0 7217 7219
intro 7220
gen 7221
mp 7203 7209 7222
mp 50 7199 7223
intro 7224
= 120 25
imp 7226 136
= 5360 8
imp 7228 5941
all 7229
spec 40 17 166
spec 7230 5 7231
spec 7227 1 7232
= 1302 1
= 6792 1
spec 14 5 5503
subst 7235 13 8 7236 166
subst 7234 42 8 7237 6835
mp 36 7233 7238
intro 7239
gen 7240
gen 7241
gen 7242
mp 47 7225 7243
intro 7244
+ 17 100
= 7246 6608
imp 7247 37
imp 38 7248
all 7249
= 5510 5508
imp 7251 145
ind 38
= 17 1
= 6481 1
subst 7255 5508 1 5514 166
= 1 6481
refl 5510
law 7258
subst 7257 5510 5 6485 7259
subst 7254 5510 1 7256 7260
intro 7261
mp 7252 7253 7262
= 6787 9
inj 25 8
law 7265
+ 119 6
= 7267 1
subst 7268 6608 9 6630 166
= 1 7267
addS 17 1
law 7271
refl 7246
law 7273
subst 7270 7246 6787 7272 7274
subst 6790 7246 9 7269 7275
mp 7264 7266 7276
mp 36 166 7277
intro 7278
intro 7279
gen 7280
mp 7250 7263 7281
gen 7282
gen 7283
mp 41 7245 7284
intro 7285
+ 119 18
= 7287 1
+ 6906 5
= 7289 1
+ 5 17
+ 7291 1
+ 17 119
+ 7293 1
+ 17 120
= 7294 7295
spec 1305 17 1306
spec 7296 1 7297
= 7289 13
spec 5463 5 5464
refl 19
law 7301
subst 7299 18 7291 7300 7302
subst 7290 7292 31 7298 7303
= 1 7289
+ 6906 1
+ 119 25
= 7306 7307
+ 162 1
= 7309 5596
all 7310
spec 23 17 166
spec 7311 5 7312
spec 7308 1 7313
subst 7305 19 20 7314 7302
subst 7288 19 31 7304 7315
gen 7316
gen 7317
gen 7318
mp 35 7286 7319
intro 7320
+ 17 13
+ 1302 17
= 1 7323
spec 7311 1 7312
spec 1304 5 7325
refl 26
law 7327
subst 7324 26 7322 7326 7328
= 7287 120
spec 6475 1 6476
refl 20
law 7332
subst 7330 8 13 7331 7333
subst 7288 7322 26 7329 7334
subst 7290 20 26 7335 7314
gen 7336
gen 7337
gen 7338
mp 30 7321 7339
intro 7340
+ 18 100
+ 17 6608
= 7342 7343
imp 21 7344
all 7345
+ 8 0
+ 5 5508
= 7347 7348
ind 21
+ 18 0
= 7351 1
= 18 25
= 1 5510
refl 5508
law 7355
subst 7354 5508 1 5514 7356
refl 8
law 7358
subst 7353 1 5508 7357 7359
add0 8
law 7361
subst 7352 8 7348 7360 7362
mp 7349 7350 7363
+ 6906 6
= 7365 1
s 19
s 7289
= 7368 1
s 20
s 7287
= 7371 1
+ 17 9
+ 119 6625
= 7374 120
refl 7373
law 7376
subst 7375 9 6608 6633 7377
= 1 7374
addS 17 8
law 7380
subst 7379 7373 7370 7381 7377
subst 7372 7373 7343 7378 7382
= 7368 100
refl 7367
law 7385
subst 7384 19 20 166 7386
subst 7369 7370 7343 7383 7387
addS 18 1
law 7389
subst 7366 7367 7343 7388 7390
intro 7391
gen 7392
mp 7346 7364 7393
gen 7394
gen 7395
mp 24 7341 7396
intro 7397
+ 100 5
= 6608 7399
imp 14 7400
all 7401
= 5508 2
ind 14
= 5510 1
+ 0 5
= 1 7406
refl 2
law 7408
subst 7407 2 1 6900 7409
subst 7405 1 2 7410 5514
mp 7403 7404 7411
= 6627 1
s 13
+ 6 17
= 1 7415
spec 11 1 166
spec 10 5 7417
refl 7399
law 7419
subst 7416 7399 7414 7418 7420
= 6625 100
refl 9
law 7423
subst 7422 8 13 166 7424
subst 6626 7414 7399 7421 7425
subst 7413 9 7399 7426 6630
intro 7427
gen 7428
mp 7402 7412 7429
gen 7430
mp 16 7398 7431
intro 7432
+ 6 100
s 6608
= 7434 7435
imp 10 7436
all 7437
+ 100 0
= 7439 5509
ind 10
+ 6 0
= 7442 1
subst 6744 1 5508 7357 5841
add0 100
law 7445
subst 7443 100 5509 7444 7446
mp 7440 7441 7447
+ 89 6
= 7449 1
s 7
+ 89 5
s 7452
= 7453 1
s 9
s 6625
= 7456 100
refl 7455
law 7458
subst 7457 9 6608 6633 7459
= 7453 100
refl 7451
law 7462
subst 7461 7 9 166 7463
subst 7454 7455 7435 7460 7464
addS 6 1
law 7466
subst 7450 7451 7435 7465 7467
intro 7468
gen 7469
mp 7438 7448 7470
gen 7471
mp 12 7433 7472
intro 7473
+ 0 100
= 7475 100
imp 3 7476
all 7477
+ 0 0
= 7479 0
ind 3
add0 0
law 7482
mp 7480 7481 7483
+ 0 6
= 7485 1
s 2
s 7406
= 7488 100
refl 7487
law 7490
subst 7489 2 1 166 7491
addS 0 1
law 7493
subst 7486 7487 100 7492 7494
intro 7495
gen 7496
mp 7478 7484 7497
mp 4 7474 7498"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n2 + (n9 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n8 + ((n0 * n6) + (n1 * n7))))) → (((n4 + (n13 + ((n1 * n10) + (n0 * n11)))) = (n5 + (n12 + ((n0 * n10) + (n1 * n11))))) → (((n6 + n11) = (n7 + n10)) → (((((n8 + n13) = (n9 + n12)) → ((n2 + n5) = (n3 + n4))) → ((((n2 + n5) = (n3 + n4)) → ((n8 + n13) = (n9 + n12))) → False)) → False)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n2 + (n9 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n8 + ((n0 * n6) + (n1 * n7))))) → (((n4 + (n13 + ((n1 * n10) + (n0 * n11)))) = (n5 + (n12 + ((n0 * n10) + (n1 * n11))))) → (((n6 + n11) = (n7 + n10)) → ((((n8 + n13) = (n9 + n12)) → ((n2 + n5) = (n3 + n4))) ∧ (((n2 + n5) = (n3 + n4)) → ((n8 + n13) = (n9 + n12))))))))))))))))))))) :=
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
