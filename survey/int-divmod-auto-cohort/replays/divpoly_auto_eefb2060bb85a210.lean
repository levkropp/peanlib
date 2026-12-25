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
imp 38 45
imp 35 46
imp 18 47
all 48
all 49
all 50
all 51
all 52
all 53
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
v n4
v n12
v n7
* 154 155
v n13
v n6
* 157 158
+ 156 159
+ 153 160
+ 152 161
* 162 51
v n10
v n5
* 157 155
* 154 158
+ 166 167
+ 165 168
+ 164 169
* 170 0
+ 163 171
v n9
* 154 119
* 157 17
+ 174 175
+ 1 176
+ 173 177
* 178 0
v n8
* 157 119
* 154 17
+ 181 182
+ 5 183
+ 180 184
* 185 51
+ 179 186
+ 172 187
+ 155 17
* 189 157
+ 158 119
* 191 154
+ 190 192
+ 188 193
+ 165 1
* 195 51
+ 153 5
* 197 0
+ 196 198
+ 194 199
* 170 51
* 162 0
+ 201 202
* 185 0
* 178 51
+ 204 205
+ 203 206
* 191 157
* 189 154
+ 208 209
+ 207 210
* 197 51
* 195 0
+ 212 213
+ 211 214
= 200 215
+ 152 180
+ 217 215
+ 164 173
+ 219 215
= 218 220
+ 154 173
+ 222 1
+ 152 164
+ 224 1
= 223 225
= 222 224
imp 226 227
+ 157 164
+ 229 1
= 230 8
= 229 5
imp 231 232
all 233
hyp
spec 40 217 235
spec 234 219 236
spec 228 215 237
mp 221 238 235
intro 239
v n14
* 241 180
+ 242 166
+ 158 243
+ 152 244
* 245 51
* 157 180
* 241 155
+ 247 248
+ 165 249
+ 154 250
* 251 0
+ 246 252
* 241 153
+ 254 181
+ 17 255
+ 173 256
* 257 0
* 157 153
* 241 119
+ 259 260
+ 5 261
+ 164 262
* 263 51
+ 258 264
+ 253 265
+ 155 153
* 267 241
+ 180 119
* 269 157
+ 268 270
+ 266 271
+ 165 17
* 273 51
+ 158 5
* 275 0
+ 274 276
+ 272 277
+ 222 278
= 279 1
+ 219 200
+ 224 278
= 225 282
* 251 51
* 245 0
+ 284 285
* 263 0
* 257 51
+ 287 288
+ 286 289
* 269 241
* 267 157
+ 291 292
+ 290 293
* 275 51
* 273 0
+ 295 296
+ 294 297
= 1 298
refl 200
law 300
subst 299 200 215 235 301
refl 220
law 303
subst 283 215 200 302 304
* 17 154
* 17 157
* 119 154
* 119 157
* 158 154
* 158 157
* 155 154
* 155 157
+ 164 152
+ 173 314
+ 180 315
+ 313 316
+ 312 317
+ 311 318
+ 310 319
+ 165 320
+ 153 321
+ 309 322
+ 308 323
+ 307 324
+ 306 325
+ 5 326
+ 1 327
+ 224 298
= 1 329
= 329 1
+ 173 164
+ 180 152
+ 313 333
+ 312 334
+ 311 335
+ 310 336
+ 165 337
+ 153 338
+ 309 339
+ 308 340
+ 307 341
+ 306 342
+ 5 343
+ 1 344
+ 332 345
* 119 241
* 153 157
* 153 241
* 155 241
* 180 157
* 180 241
+ 173 154
+ 352 353
+ 351 354
+ 350 355
+ 313 356
+ 158 357
+ 165 358
+ 349 359
+ 348 360
+ 347 361
+ 309 362
+ 17 363
+ 5 364
+ 314 365
= 366 1
+ 180 314
+ 313 368
+ 312 369
+ 311 370
+ 310 371
+ 165 372
+ 153 373
+ 309 374
+ 308 375
+ 307 376
+ 306 377
+ 5 378
+ 1 379
+ 173 380
+ 152 154
+ 173 382
+ 352 383
+ 351 384
+ 350 385
+ 313 386
+ 158 387
+ 165 388
+ 349 389
+ 348 390
+ 347 391
+ 309 392
+ 17 393
+ 5 394
+ 164 395
= 396 1
+ 173 379
+ 1 398
+ 164 394
+ 5 400
= 401 8
= 400 1
+ 173 378
+ 5 404
+ 164 393
+ 17 406
= 407 25
= 406 1
+ 173 377
+ 306 410
+ 164 392
+ 309 412
+ 309 1
= 413 414
= 412 1
+ 173 376
+ 307 417
+ 164 391
+ 347 419
+ 347 1
= 420 421
= 419 1
+ 173 375
+ 308 424
+ 164 390
+ 348 426
+ 348 1
= 427 428
= 426 1
+ 173 374
+ 309 431
+ 164 389
+ 349 433
+ 349 1
= 434 435
= 433 1
+ 173 373
+ 153 438
+ 164 388
+ 165 440
= 441 195
= 440 1
+ 173 372
+ 165 444
+ 164 387
+ 158 446
+ 158 1
= 447 448
= 446 1
+ 173 371
+ 310 451
+ 164 386
+ 313 453
+ 313 1
= 454 455
= 453 1
+ 173 370
+ 311 458
+ 164 385
+ 350 460
+ 350 1
= 461 462
= 460 1
+ 173 369
+ 312 465
+ 164 384
+ 351 467
+ 351 1
= 468 469
= 467 1
+ 173 368
+ 313 472
+ 164 383
+ 352 474
+ 352 1
= 475 476
+ 173 1
+ 164 478
+ 164 1
+ 173 480
= 479 481
+ 152 8
+ 152 1
+ 5 484
= 483 485
all 486
spec 34 173 235
spec 487 180 488
spec 482 314 489
refl 473
law 491
subst 477 472 316 490 492
+ 164 476
+ 352 480
= 494 495
spec 487 313 488
spec 496 368 497
subst 471 473 317 493 498
refl 466
law 500
subst 470 465 317 499 501
+ 164 469
+ 351 480
= 503 504
spec 487 312 488
spec 505 369 506
subst 464 466 318 502 507
refl 459
law 509
subst 463 458 318 508 510
+ 164 462
+ 350 480
= 512 513
spec 487 311 488
spec 514 370 515
subst 457 459 319 511 516
refl 452
law 518
subst 456 451 319 517 519
+ 164 455
+ 313 480
= 521 522
spec 487 310 488
spec 523 371 524
subst 450 452 320 520 525
refl 445
law 527
subst 449 444 320 526 528
+ 164 448
+ 158 480
= 530 531
spec 487 165 488
spec 532 372 533
subst 443 445 321 529 534
refl 439
law 536
subst 442 438 321 535 537
+ 164 195
+ 165 480
= 539 540
spec 487 153 488
spec 541 373 542
subst 437 439 322 538 543
refl 432
law 545
subst 436 431 322 544 546
+ 164 435
+ 349 480
= 548 549
spec 487 309 488
spec 550 374 551
subst 430 432 323 547 552
refl 425
law 554
subst 429 424 323 553 555
+ 164 428
+ 348 480
= 557 558
spec 487 308 488
spec 559 375 560
subst 423 425 324 556 561
refl 418
law 563
subst 422 417 324 562 564
+ 164 421
+ 347 480
= 566 567
spec 487 307 488
spec 568 376 569
subst 416 418 325 565 570
refl 411
law 572
subst 415 410 325 571 573
+ 164 414
+ 309 480
= 575 576
spec 487 306 488
spec 577 377 578
subst 409 411 326 574 579
refl 405
law 581
subst 408 404 326 580 582
+ 164 25
+ 17 480
= 584 585
spec 487 5 488
spec 586 378 587
subst 403 405 327 583 588
refl 399
law 590
subst 402 398 327 589 591
+ 164 8
+ 5 480
= 593 594
spec 487 1 488
spec 595 379 596
subst 397 399 328 592 597
+ 164 345
+ 173 599
+ 152 365
+ 164 601
= 602 480
= 601 1
+ 164 344
+ 1 605
+ 152 364
+ 5 607
= 608 8
= 607 1
+ 164 343
+ 5 611
+ 152 363
+ 17 613
= 614 25
= 613 1
+ 164 342
+ 306 617
+ 152 362
+ 309 619
= 620 414
= 619 1
+ 164 341
+ 307 623
+ 152 361
+ 347 625
= 626 421
= 625 1
+ 164 340
+ 308 629
+ 152 360
+ 348 631
= 632 428
= 631 1
+ 164 339
+ 309 635
+ 152 359
+ 349 637
= 638 435
= 637 1
+ 164 338
+ 153 641
+ 152 358
+ 165 643
= 644 195
= 643 1
+ 164 337
+ 165 647
+ 152 357
+ 158 649
= 650 448
= 649 1
+ 164 336
+ 310 653
+ 152 356
+ 313 655
= 656 455
= 655 1
+ 164 335
+ 311 659
+ 152 355
+ 350 661
= 662 462
= 661 1
+ 164 334
+ 312 665
+ 152 354
+ 351 667
= 668 469
= 667 1
+ 164 333
+ 313 671
+ 152 353
+ 352 673
= 674 476
+ 152 478
+ 173 484
= 676 677
+ 154 8
+ 154 1
+ 5 680
= 679 681
all 682
spec 34 164 235
spec 683 180 684
spec 678 152 685
refl 672
law 687
subst 675 671 368 686 688
+ 152 476
+ 352 484
= 690 691
spec 683 313 684
spec 692 333 693
subst 670 672 369 689 694
refl 666
law 696
subst 669 665 369 695 697
+ 152 469
+ 351 484
= 699 700
spec 683 312 684
spec 701 334 702
subst 664 666 370 698 703
refl 660
law 705
subst 663 659 370 704 706
+ 152 462
+ 350 484
= 708 709
spec 683 311 684
spec 710 335 711
subst 658 660 371 707 712
refl 654
law 714
subst 657 653 371 713 715
+ 152 455
+ 313 484
= 717 718
spec 683 310 684
spec 719 336 720
subst 652 654 372 716 721
refl 648
law 723
subst 651 647 372 722 724
+ 152 448
+ 158 484
= 726 727
spec 683 165 684
spec 728 337 729
subst 646 648 373 725 730
refl 642
law 732
subst 645 641 373 731 733
+ 152 195
+ 165 484
= 735 736
spec 683 153 684
spec 737 338 738
subst 640 642 374 734 739
refl 636
law 741
subst 639 635 374 740 742
+ 152 435
+ 349 484
= 744 745
spec 683 309 684
spec 746 339 747
subst 634 636 375 743 748
refl 630
law 750
subst 633 629 375 749 751
+ 152 428
+ 348 484
= 753 754
spec 683 308 684
spec 755 340 756
subst 628 630 376 752 757
refl 624
law 759
subst 627 623 376 758 760
+ 152 421
+ 347 484
= 762 763
spec 683 307 684
spec 764 341 765
subst 622 624 377 761 766
refl 618
law 768
subst 621 617 377 767 769
+ 152 414
+ 309 484
= 771 772
spec 683 306 684
spec 773 342 774
subst 616 618 378 770 775
refl 612
law 777
subst 615 611 378 776 778
+ 152 25
+ 17 484
= 780 781
spec 683 5 684
spec 782 343 783
subst 610 612 379 779 784
refl 606
law 786
subst 609 605 379 785 787
spec 683 1 684
spec 486 344 789
subst 604 606 380 788 790
refl 600
law 792
subst 603 599 380 791 793
+ 314 1
+ 164 484
= 795 796
+ 152 5
+ 798 1
= 799 483
all 800
spec 23 173 235
spec 801 164 802
spec 797 345 803
subst 367 600 381 794 804
subst 367 381 328 598 805
+ 332 200
+ 314 298
= 808 795
= 298 1
+ 153 337
+ 309 811
+ 308 812
+ 307 813
+ 306 814
+ 5 815
+ 1 165
+ 816 817
+ 165 357
+ 349 819
+ 348 820
+ 347 821
+ 309 822
+ 17 823
+ 5 158
+ 824 825
= 826 1
+ 1 343
+ 5 828
+ 119 8
+ 5 120
= 830 831
all 832
spec 34 5 235
spec 833 1 834
spec 32 343 835
+ 815 817
+ 5 837
+ 823 825
+ 17 839
= 840 25
= 839 1
+ 1 342
+ 306 843
+ 309 8
+ 5 414
= 845 846
+ 349 8
+ 5 435
= 848 849
all 850
spec 34 306 235
spec 851 1 852
spec 847 342 853
+ 814 817
+ 306 855
+ 822 825
+ 309 857
= 858 414
= 857 1
+ 1 341
+ 307 861
+ 347 8
+ 5 421
= 863 864
v n15
* 153 866
+ 867 8
+ 867 1
+ 5 869
= 868 870
all 871
spec 34 307 235
spec 872 1 873
spec 865 341 874
+ 813 817
+ 307 876
+ 821 825
+ 347 878
= 879 421
= 878 1
+ 1 340
+ 308 882
+ 348 8
+ 5 428
= 884 885
* 165 241
+ 887 8
+ 887 1
+ 5 889
= 888 890
all 891
spec 34 308 235
spec 892 1 893
spec 886 340 894
+ 812 817
+ 308 896
+ 820 825
+ 348 898
= 899 428
= 898 1
+ 1 339
+ 309 902
* 165 866
+ 904 8
+ 904 1
+ 5 906
= 905 907
all 908
spec 34 309 235
spec 909 1 910
spec 850 339 911
+ 811 817
+ 309 913
+ 819 825
+ 349 915
= 916 435
= 915 1
+ 1 338
+ 153 919
+ 165 8
+ 5 195
= 921 922
+ 158 8
+ 5 448
= 924 925
all 926
spec 34 153 235
spec 927 1 928
spec 923 338 929
+ 337 817
+ 153 931
+ 357 825
+ 165 933
= 934 195
= 933 1
+ 165 336
+ 1 937
+ 310 938
+ 158 356
+ 5 940
+ 313 941
= 942 1
+ 310 937
+ 1 944
+ 313 940
+ 5 946
= 947 8
+ 313 448
+ 158 455
= 949 950
+ 352 8
+ 5 476
= 952 953
all 954
spec 34 310 235
spec 955 165 956
spec 951 336 957
refl 945
law 959
subst 948 944 338 958 960
+ 313 8
+ 5 455
= 962 963
spec 955 1 956
spec 964 937 965
subst 943 945 919 961 966
+ 336 817
+ 310 968
+ 356 825
+ 313 970
= 971 455
= 970 1
+ 165 335
+ 1 974
+ 311 975
+ 158 355
+ 5 977
+ 350 978
= 979 1
+ 311 974
+ 1 981
+ 350 977
+ 5 983
= 984 8
+ 350 448
+ 158 462
= 986 987
* 180 866
+ 989 8
+ 989 1
+ 5 991
= 990 992
all 993
spec 34 311 235
spec 994 165 995
spec 988 335 996
refl 982
law 998
subst 985 981 937 997 999
+ 350 8
+ 5 462
= 1001 1002
spec 994 1 995
spec 1003 974 1004
subst 980 982 938 1000 1005
+ 335 817
+ 311 1007
+ 355 825
+ 350 1009
= 1010 462
= 1009 1
+ 165 334
+ 1 1013
+ 312 1014
+ 158 354
+ 5 1016
+ 351 1017
= 1018 1
+ 312 1013
+ 1 1020
+ 351 1016
+ 5 1022
= 1023 8
+ 351 448
+ 158 469
= 1025 1026
* 173 241
+ 1028 8
+ 1028 1
+ 5 1030
= 1029 1031
all 1032
spec 34 312 235
spec 1033 165 1034
spec 1027 334 1035
refl 1021
law 1037
subst 1024 1020 974 1036 1038
+ 351 8
+ 5 469
= 1040 1041
spec 1033 1 1034
spec 1042 1013 1043
subst 1019 1021 975 1039 1044
+ 334 817
+ 312 1046
+ 354 825
+ 351 1048
= 1049 469
= 1048 1
+ 165 333
+ 1 1052
+ 313 1053
+ 158 353
+ 5 1055
+ 352 1056
= 1057 1
+ 313 1052
+ 1 1059
+ 352 1055
+ 5 1061
= 1062 8
+ 352 448
+ 158 476
= 1064 1065
* 173 866
+ 1067 8
+ 1067 1
+ 5 1069
= 1068 1070
all 1071
spec 34 313 235
spec 1072 165 1073
spec 1066 333 1074
refl 1060
law 1076
subst 1063 1059 1013 1075 1077
spec 1072 1 1073
spec 954 1052 1079
subst 1058 1060 1014 1078 1080
+ 333 817
+ 313 1082
+ 353 825
+ 352 1084
= 1085 476
= 1084 1
+ 165 152
+ 1 1088
+ 180 1089
+ 158 154
+ 5 1091
+ 173 1092
= 1093 1
+ 180 1088
+ 1 1095
+ 173 1091
+ 5 1097
= 1098 8
+ 173 448
+ 158 478
= 1100 1101
all 595
spec 34 180 235
spec 1103 165 1104
spec 1102 152 1105
refl 1096
law 1107
subst 1099 1095 1052 1106 1108
+ 173 8
+ 5 478
= 1110 1111
spec 1103 1 1104
spec 1112 1088 1113
subst 1094 1096 1053 1109 1114
+ 152 817
+ 180 1116
+ 154 825
+ 173 1118
= 1119 478
= 1118 1
+ 152 165
+ 1 1122
+ 154 158
+ 5 1124
= 1125 8
+ 1 154
= 680 1127
spec 15 152 235
spec 1128 165 1129
refl 1123
law 1131
subst 1126 1122 1088 1130 1132
+ 157 8
+ 157 1
+ 5 1135
= 1134 1136
all 1137
spec 34 152 235
spec 1138 1 1139
spec 682 165 1140
subst 1121 1123 1089 1133 1141
refl 1117
law 1143
subst 1120 1116 1089 1142 1144
+ 353 1
+ 173 680
= 1146 1147
+ 164 5
+ 1149 1
= 1150 593
all 1151
spec 23 180 235
spec 1152 152 1153
spec 1148 817 1154
subst 1087 1117 1090 1145 1155
subst 1087 1090 1053 1115 1156
refl 1083
law 1158
subst 1086 1082 1053 1157 1159
+ 354 1
+ 352 1146
= 1161 1162
+ 1067 5
+ 1164 1
= 1165 1068
all 1166
spec 23 313 235
spec 1167 333 1168
spec 1163 817 1169
subst 1051 1083 1054 1160 1170
subst 1051 1054 1014 1081 1171
refl 1047
law 1173
subst 1050 1046 1014 1172 1174
+ 355 1
+ 351 1161
= 1176 1177
+ 1028 5
+ 1179 1
= 1180 1029
all 1181
spec 23 312 235
spec 1182 334 1183
spec 1178 817 1184
subst 1012 1047 1015 1175 1185
subst 1012 1015 975 1045 1186
refl 1008
law 1188
subst 1011 1007 975 1187 1189
+ 356 1
+ 350 1176
= 1191 1192
+ 989 5
+ 1194 1
= 1195 990
all 1196
spec 23 311 235
spec 1197 335 1198
spec 1193 817 1199
subst 973 1008 976 1190 1200
subst 973 976 938 1006 1201
refl 969
law 1203
subst 972 968 938 1202 1204
+ 357 1
+ 313 1191
= 1206 1207
+ 352 5
+ 1209 1
= 1210 952
all 1211
spec 23 310 235
spec 1212 336 1213
spec 1208 817 1214
subst 936 969 939 1205 1215
subst 936 939 919 967 1216
refl 932
law 1218
subst 935 931 919 1217 1219
+ 819 1
+ 165 1206
= 1221 1222
+ 275 1
= 1224 924
all 1225
spec 23 153 235
spec 1226 337 1227
spec 1223 817 1228
subst 918 932 920 1220 1229
subst 918 920 902 930 1230
refl 914
law 1232
subst 917 913 902 1231 1233
+ 820 1
+ 349 1221
= 1235 1236
+ 904 5
+ 1238 1
= 1239 905
all 1240
spec 23 309 235
spec 1241 811 1242
spec 1237 817 1243
subst 901 914 903 1234 1244
subst 901 903 882 912 1245
refl 897
law 1247
subst 900 896 882 1246 1248
+ 821 1
+ 348 1235
= 1250 1251
+ 887 5
+ 1253 1
= 1254 888
all 1255
spec 23 308 235
spec 1256 812 1257
spec 1252 817 1258
subst 881 897 883 1249 1259
subst 881 883 861 895 1260
refl 877
law 1262
subst 880 876 861 1261 1263
+ 822 1
+ 347 1250
= 1265 1266
+ 867 5
+ 1268 1
= 1269 868
all 1270
spec 23 307 235
spec 1271 813 1272
spec 1267 817 1273
subst 860 877 862 1264 1274
subst 860 862 843 875 1275
refl 856
law 1277
subst 859 855 843 1276 1278
+ 823 1
+ 309 1265
= 1280 1281
+ 349 5
+ 1283 1
= 1284 848
all 1285
spec 23 306 235
spec 1286 814 1287
spec 1282 817 1288
subst 842 856 844 1279 1289
subst 842 844 828 854 1290
refl 838
law 1292
subst 841 837 828 1291 1293
+ 824 1
+ 17 1280
= 1295 1296
+ 119 5
+ 1298 1
= 1299 830
all 1300
spec 23 5 235
spec 1301 815 1302
spec 1297 817 1303
subst 827 838 829 1294 1304
subst 827 829 345 836 1305
+ 816 199
+ 824 297
= 1308 1295
= 297 1
+ 817 0
add0 817
law 1312
+ 817 198
+ 825 296
+ 825 1
= 1315 1316
= 296 1
+ 5 153
* 1319 0
mul0 1319
law 1321
* 1 0
= 296 1323
= 195 817
spec 15 153 235
spec 1325 5 1326
refl 198
law 1328
subst 1324 197 1319 1327 1329
subst 1318 1320 0 1322 1330
refl 1314
law 1332
subst 1317 198 0 1331 1333
+ 1 296
= 297 1335
= 295 1
* 817 51
* 825 51
= 1339 1
* 165 51
+ 52 1341
* 5 51
* 158 51
+ 1343 1344
= 1345 1
+ 1 1341
+ 5 1344
= 1348 8
spec 53 165 235
refl 1347
law 1351
subst 1349 1341 165 1350 1352
+ 1 1344
= 1345 1354
spec 53 1 235
refl 1342
law 1357
subst 1355 52 1 1356 1358
subst 1346 1347 817 1353 1359
* 825 1
* 158 1
+ 56 1362
= 1361 1363
spec 77 1 235
spec 76 165 1365
spec 1364 51 1366
subst 1340 1342 817 1360 1367
= 295 52
+ 1 158
= 448 1370
spec 15 165 235
spec 1371 1 1372
refl 196
law 1374
subst 1369 195 817 1373 1375
subst 1337 1338 817 1368 1376
refl 199
law 1378
subst 1336 196 817 1377 1379
subst 1310 1314 1311 1334 1380
subst 1310 1311 817 1313 1381
refl 1307
law 1383
subst 1309 199 817 1382 1384
+ 1 297
= 298 1386
= 294 1
+ 312 333
+ 311 1389
+ 153 1390
+ 309 1391
+ 306 1392
+ 5 1393
+ 310 313
+ 308 1395
+ 307 1396
+ 1394 1397
+ 351 353
+ 350 1399
+ 165 1400
+ 349 1401
+ 309 1402
+ 17 1403
+ 313 352
+ 348 1405
+ 347 1406
+ 1404 1407
= 1408 1
+ 1393 1397
+ 5 1410
+ 1403 1407
+ 17 1412
= 1413 25
= 1412 1
+ 1392 1397
+ 306 1416
+ 1402 1407
+ 309 1418
= 1419 414
= 1418 1
+ 308 811
+ 307 1422
+ 309 1423
+ 348 819
+ 347 1425
+ 349 1426
= 1427 1
+ 309 1422
+ 307 1429
+ 349 1425
+ 347 1431
= 1432 421
+ 349 428
+ 348 435
= 1434 1435
spec 909 308 910
spec 1436 811 1437
refl 1430
law 1439
subst 1433 1429 813 1438 1440
+ 349 421
+ 347 435
= 1442 1443
spec 909 307 910
spec 1444 1422 1445
subst 1428 1430 814 1441 1446
+ 1391 1397
+ 309 1448
+ 1401 1407
+ 349 1450
= 1451 435
= 1450 1
+ 308 337
+ 307 1454
+ 153 1455
+ 348 357
+ 347 1457
+ 165 1458
= 1459 1
+ 153 1454
+ 307 1461
+ 165 1457
+ 347 1463
= 1464 421
+ 165 428
+ 348 195
= 1466 1467
spec 927 308 928
spec 1468 337 1469
refl 1462
law 1471
subst 1465 1461 1422 1470 1472
+ 165 421
+ 347 195
= 1474 1475
spec 927 307 928
spec 1476 1454 1477
subst 1460 1462 1423 1473 1478
+ 1390 1397
+ 153 1480
+ 1400 1407
+ 165 1482
= 1483 195
= 1482 1
+ 310 335
+ 308 1486
+ 307 1487
+ 311 1488
+ 313 355
+ 348 1490
+ 347 1491
+ 350 1492
= 1493 1
+ 311 1487
+ 307 1495
+ 350 1491
+ 347 1497
= 1498 421
= 1497 1
+ 311 1486
+ 308 1501
+ 350 1490
+ 348 1503
= 1504 428
+ 350 455
+ 313 462
= 1506 1507
spec 994 310 995
spec 1508 335 1509
refl 1502
law 1511
subst 1505 1501 337 1510 1512
+ 350 428
+ 348 462
= 1514 1515
spec 994 308 995
spec 1516 1486 1517
subst 1500 1502 1454 1513 1518
refl 1496
law 1520
subst 1499 1495 1454 1519 1521
+ 350 421
+ 347 462
= 1523 1524
spec 994 307 995
spec 1525 1487 1526
subst 1494 1496 1455 1522 1527
+ 1389 1397
+ 311 1529
+ 1399 1407
+ 350 1531
= 1532 462
= 1531 1
+ 310 334
+ 308 1535
+ 307 1536
+ 312 1537
+ 313 354
+ 348 1539
+ 347 1540
+ 351 1541
= 1542 1
+ 312 1536
+ 307 1544
+ 351 1540
+ 347 1546
= 1547 421
= 1546 1
+ 312 1535
+ 308 1550
+ 351 1539
+ 348 1552
= 1553 428
+ 351 455
+ 313 469
= 1555 1556
spec 1033 310 1034
spec 1557 334 1558
refl 1551
law 1560
subst 1554 1550 1486 1559 1561
+ 351 428
+ 348 469
= 1563 1564
spec 1033 308 1034
spec 1565 1535 1566
subst 1549 1551 1487 1562 1567
refl 1545
law 1569
subst 1548 1544 1487 1568 1570
+ 351 421
+ 347 469
= 1572 1573
spec 1033 307 1034
spec 1574 1536 1575
subst 1543 1545 1488 1571 1576
+ 333 1397
+ 312 1578
+ 353 1407
+ 351 1580
= 1581 469
= 1580 1
+ 313 152
+ 310 1584
+ 308 1585
+ 307 1586
+ 180 1587
+ 352 154
+ 313 1589
+ 348 1590
+ 347 1591
+ 173 1592
= 1593 1
+ 180 1586
+ 307 1595
+ 173 1591
+ 347 1597
= 1598 421
= 1597 1
+ 180 1585
+ 308 1601
+ 173 1590
+ 348 1603
= 1604 428
= 1603 1
+ 180 1584
+ 310 1607
+ 173 1589
+ 313 1609
= 1610 455
+ 173 476
+ 352 478
= 1612 1613
spec 1103 313 1104
spec 1614 152 1615
refl 1608
law 1617
subst 1611 1607 334 1616 1618
+ 173 455
+ 313 478
= 1620 1621
spec 1103 310 1104
spec 1622 1584 1623
subst 1606 1608 1535 1619 1624
refl 1602
law 1626
subst 1605 1601 1535 1625 1627
+ 173 428
+ 348 478
= 1629 1630
spec 1103 308 1104
spec 1631 1585 1632
subst 1600 1602 1536 1628 1633
refl 1596
law 1635
subst 1599 1595 1536 1634 1636
+ 173 421
+ 347 478
= 1638 1639
spec 1103 307 1104
spec 1640 1586 1641
subst 1594 1596 1537 1637 1642
+ 152 1397
+ 180 1644
+ 154 1407
+ 173 1646
= 1647 478
= 1646 1
+ 152 1396
+ 307 1650
+ 154 1406
+ 347 1652
= 1653 421
= 1652 1
+ 152 1395
+ 308 1656
+ 154 1405
+ 348 1658
= 1659 428
= 1658 1
+ 152 313
+ 310 1662
+ 154 352
+ 313 1664
= 1665 455
spec 1128 313 1129
refl 1663
law 1668
subst 1666 1662 1584 1667 1669
+ 154 455
+ 313 680
= 1671 1672
spec 1138 310 1139
spec 1673 313 1674
subst 1661 1663 1585 1670 1675
refl 1657
law 1677
subst 1660 1656 1585 1676 1678
+ 154 428
+ 348 680
= 1680 1681
spec 1138 308 1139
spec 1682 1395 1683
subst 1655 1657 1586 1679 1684
refl 1651
law 1686
subst 1654 1650 1586 1685 1687
+ 154 421
+ 347 680
= 1689 1690
spec 1138 307 1139
spec 1691 1396 1692
subst 1649 1651 1587 1688 1693
refl 1645
law 1695
subst 1648 1644 1587 1694 1696
spec 1148 1397 1154
subst 1583 1645 1588 1697 1698
subst 1583 1588 1537 1643 1699
refl 1579
law 1701
subst 1582 1578 1537 1700 1702
+ 1399 1
+ 351 1146
= 1704 1705
spec 1182 333 1183
spec 1706 1397 1707
subst 1534 1579 1538 1703 1708
subst 1534 1538 1488 1577 1709
refl 1530
law 1711
subst 1533 1529 1488 1710 1712
+ 1400 1
+ 350 1704
= 1714 1715
spec 1197 1389 1198
spec 1716 1397 1717
subst 1485 1530 1489 1713 1718
subst 1485 1489 1455 1528 1719
refl 1481
law 1721
subst 1484 1480 1455 1720 1722
+ 1401 1
+ 165 1714
= 1724 1725
spec 1226 1390 1227
spec 1726 1397 1727
subst 1453 1481 1456 1723 1728
subst 1453 1456 1423 1479 1729
refl 1449
law 1731
subst 1452 1448 1423 1730 1732
+ 1402 1
+ 349 1724
= 1734 1735
spec 1241 1391 1242
spec 1736 1397 1737
subst 1421 1449 1424 1733 1738
subst 1421 1424 814 1447 1739
refl 1417
law 1741
subst 1420 1416 814 1740 1742
+ 1403 1
+ 309 1734
= 1744 1745
spec 1286 1392 1287
spec 1746 1397 1747
subst 1415 1417 815 1743 1748
refl 1411
law 1750
subst 1414 1410 815 1749 1751
+ 1404 1
+ 17 1744
= 1753 1754
spec 1301 1393 1302
spec 1755 1397 1756
subst 1409 1411 816 1752 1757
+ 1394 193
+ 1404 293
= 1760 1753
= 293 1
+ 307 313
+ 308 310
+ 1763 1764
+ 347 352
+ 348 313
+ 1766 1767
= 1768 1
+ 313 1764
+ 307 1770
+ 352 1767
+ 347 1772
= 1773 421
= 1772 1
+ 313 310
+ 308 1776
+ 352 313
+ 348 1778
= 1779 428
+ 1 352
= 476 1781
spec 15 313 235
spec 1782 310 1783
refl 1777
law 1785
subst 1780 1776 1395 1784 1786
+ 352 428
+ 348 476
= 1788 1789
spec 1072 308 1073
spec 1790 310 1791
subst 1775 1777 1396 1787 1792
refl 1771
law 1794
subst 1774 1770 1396 1793 1795
+ 1766 1
+ 347 476
= 1797 1798
spec 1271 313 1272
spec 1799 1764 1800
subst 1769 1771 1397 1796 1801
+ 1763 192
+ 1766 292
= 1804 1797
= 292 1
+ 119 158
* 1807 154
+ 153 155
* 1809 1
* 153 1
* 155 1
+ 1811 1812
= 1810 1813
+ 165 5
* 1815 1
* 165 1
+ 1817 56
= 1816 1818
all 1819
spec 77 119 235
spec 1820 158 1821
spec 1814 154 1822
* 1 157
= 292 1824
+ 155 1
+ 1 155
= 1826 1827
spec 15 158 235
spec 1828 119 1829
refl 192
law 1831
subst 1825 191 1807 1830 1832
subst 1806 1808 1764 1823 1833
refl 1803
law 1835
subst 1805 192 1764 1834 1836
+ 1 292
= 293 1838
= 291 1
+ 17 155
* 1841 157
+ 119 180
* 1843 1
* 119 1
* 180 1
+ 1845 1846
= 1844 1847
* 197 1
+ 1811 56
= 1849 1850
all 1851
spec 77 17 235
spec 1852 155 1853
spec 1848 157 1854
* 1 241
= 291 1856
+ 180 1
+ 1 180
= 1858 1859
spec 15 155 235
spec 1860 17 1861
refl 190
law 1863
subst 1857 189 1841 1862 1864
subst 1840 1842 1763 1855 1865
refl 193
law 1867
subst 1839 190 1763 1866 1868
subst 1762 1803 1765 1837 1869
subst 1762 1765 1397 1802 1870
refl 1759
law 1872
subst 1761 193 1397 1871 1873
+ 1 293
= 294 1875
= 290 1
+ 312 152
+ 311 1878
+ 153 1879
+ 309 180
+ 306 1881
+ 5 1882
+ 1880 1883
+ 351 154
+ 350 1885
+ 165 1886
+ 349 173
+ 309 1888
+ 17 1889
+ 1887 1890
= 1891 1
+ 309 1390
+ 306 1893
+ 5 1894
+ 153 1895
+ 349 1400
+ 309 1897
+ 17 1898
+ 165 1899
= 1900 1
+ 153 1894
+ 5 1902
+ 165 1898
+ 17 1904
= 1905 25
= 1904 1
+ 153 1893
+ 306 1908
+ 165 1897
+ 309 1910
= 1911 414
+ 165 435
+ 349 195
= 1913 1914
spec 927 309 928
spec 1915 1390 1916
refl 1909
law 1918
subst 1912 1908 1392 1917 1919
+ 165 414
+ 309 195
= 1921 1922
spec 927 306 928
spec 1923 1893 1924
subst 1907 1909 1393 1920 1925
refl 1903
law 1927
subst 1906 1902 1393 1926 1928
+ 165 25
+ 17 195
= 1930 1931
spec 927 5 928
spec 1932 1894 1933
subst 1901 1903 1394 1929 1934
+ 1879 1883
+ 153 1936
+ 1886 1890
+ 165 1938
= 1939 195
= 1938 1
+ 309 1389
+ 306 1942
+ 5 1943
+ 311 1944
+ 349 1399
+ 309 1946
+ 17 1947
+ 350 1948
= 1949 1
+ 311 1943
+ 5 1951
+ 350 1947
+ 17 1953
= 1954 25
= 1953 1
+ 311 1942
+ 306 1957
+ 350 1946
+ 309 1959
= 1960 414
+ 350 435
+ 349 462
= 1962 1963
spec 994 309 995
spec 1964 1389 1965
refl 1958
law 1967
subst 1961 1957 1893 1966 1968
+ 350 414
+ 309 462
= 1970 1971
spec 994 306 995
spec 1972 1942 1973
subst 1956 1958 1894 1969 1974
refl 1952
law 1976
subst 1955 1951 1894 1975 1977
+ 350 25
+ 17 462
= 1979 1980
spec 994 5 995
spec 1981 1943 1982
subst 1950 1952 1895 1978 1983
+ 1878 1883
+ 311 1985
+ 1885 1890
+ 350 1987
= 1988 462
= 1987 1
+ 309 333
+ 306 1991
+ 5 1992
+ 312 1993
+ 349 353
+ 309 1995
+ 17 1996
+ 351 1997
= 1998 1
+ 312 1992
+ 5 2000
+ 351 1996
+ 17 2002
= 2003 25
= 2002 1
+ 312 1991
+ 306 2006
+ 351 1995
+ 309 2008
= 2009 414
+ 351 435
+ 349 469
= 2011 2012
spec 1033 309 1034
spec 2013 333 2014
refl 2007
law 2016
subst 2010 2006 1942 2015 2017
+ 351 414
+ 309 469
= 2019 2020
spec 1033 306 1034
spec 2021 1991 2022
subst 2005 2007 1943 2018 2023
refl 2001
law 2025
subst 2004 2000 1943 2024 2026
+ 351 25
+ 17 469
= 2028 2029
spec 1033 5 1034
spec 2030 1992 2031
subst 1999 2001 1944 2027 2032
+ 152 1883
+ 312 2034
+ 154 1890
+ 351 2036
= 2037 469
= 2036 1
+ 152 1882
+ 5 2040
+ 154 1889
+ 17 2042
= 2043 25
= 2042 1
+ 152 1881
+ 306 2046
+ 154 1888
+ 309 2048
= 2049 414
= 2048 1
+ 309 217
+ 349 222
= 2053 435
spec 1128 180 1129
refl 2052
law 2056
subst 2054 217 333 2055 2057
+ 154 435
+ 349 680
= 2059 2060
spec 1138 309 1139
spec 2061 180 2062
subst 2051 2052 1991 2058 2063
refl 2047
law 2065
subst 2050 2046 1991 2064 2066
+ 154 414
+ 309 680
= 2068 2069
spec 1138 306 1139
spec 2070 1881 2071
subst 2045 2047 1992 2067 2072
refl 2041
law 2074
subst 2044 2040 1992 2073 2075
+ 154 25
+ 17 680
= 2077 2078
spec 1138 5 1139
spec 2079 1882 2080
subst 2039 2041 1993 2076 2081
refl 2035
law 2083
subst 2038 2034 1993 2082 2084
+ 1885 1
+ 351 680
= 2086 2087
spec 1182 152 1183
spec 2088 1883 2089
subst 1990 2035 1994 2085 2090
subst 1990 1994 1944 2033 2091
refl 1986
law 2093
subst 1989 1985 1944 2092 2094
+ 1886 1
+ 350 2086
= 2096 2097
spec 1197 1878 1198
spec 2098 1883 2099
subst 1941 1986 1945 2095 2100
subst 1941 1945 1895 1984 2101
refl 1937
law 2103
subst 1940 1936 1895 2102 2104
+ 1887 1
+ 165 2096
= 2106 2107
spec 1226 1879 1227
spec 2108 1883 2109
subst 1892 1937 1896 2105 2110
subst 1892 1896 1394 1935 2111
+ 1880 187
+ 1887 289
= 2114 2106
= 289 1
+ 0 1883
spec 3 1883 235
+ 0 186
+ 0 288
= 2120 2
= 288 1
* 1883 51
* 1890 51
= 2124 1
* 1882 51
+ 1343 2126
* 17 51
* 1889 51
+ 2128 2129
= 2130 1
+ 5 2126
+ 17 2129
= 2133 25
= 2129 1
* 306 51
* 1881 51
+ 2136 2137
* 309 51
* 1888 51
+ 2139 2140
= 2141 1
+ 306 2137
+ 309 2140
= 2144 414
= 2140 1
* 180 51
+ 2139 2147
* 349 51
* 173 51
+ 2149 2150
= 2151 1
+ 309 2147
+ 349 2150
= 2154 435
spec 53 180 235
refl 2153
law 2157
subst 2155 2147 180 2156 2158
+ 1 2150
= 2151 2160
spec 53 309 235
refl 2148
law 2163
subst 2161 2139 309 2162 2164
subst 2152 2153 1881 2159 2165
* 1888 1
* 349 1
* 173 1
+ 2168 2169
= 2167 2170
* 1238 1
* 904 1
+ 2173 56
= 2172 2174
all 2175
spec 77 309 235
spec 2176 180 2177
spec 2171 51 2178
subst 2146 2148 1881 2166 2179
refl 2143
law 2181
subst 2145 2137 1881 2180 2182
+ 1 2140
= 2141 2184
spec 53 306 235
refl 2138
law 2187
subst 2185 2136 306 2186 2188
subst 2142 2143 1882 2183 2189
* 1889 1
* 309 1
+ 2192 2167
= 2191 2193
* 1283 1
+ 2168 56
= 2195 2196
all 2197
spec 77 306 235
spec 2198 1881 2199
spec 2194 51 2200
subst 2135 2138 1882 2190 2201
refl 2132
law 2203
subst 2134 2126 1882 2202 2204
+ 1 2129
= 2130 2206
spec 53 5 235
refl 2127
law 2209
subst 2207 1343 5 2208 2210
subst 2131 2132 1883 2205 2211
* 1890 1
+ 67 2191
= 2213 2214
* 1298 1
+ 1845 56
= 2216 2217
all 2218
spec 77 5 235
spec 2219 1882 2220
spec 2215 51 2221
subst 2125 2127 1883 2212 2222
= 288 52
= 257 1
+ 306 309
+ 5 2226
+ 180 2227
+ 309 349
+ 17 2229
+ 173 2230
= 2231 1
+ 180 2226
+ 5 2233
+ 173 2229
+ 17 2235
= 2236 25
= 2235 1
+ 180 309
+ 306 2239
+ 173 349
+ 309 2241
= 2242 414
+ 1 173
= 478 2244
spec 15 180 235
spec 2245 309 2246
refl 2240
law 2248
subst 2243 2239 1881 2247 2249
+ 173 414
+ 309 478
= 2251 2252
spec 1103 306 1104
spec 2253 309 2254
subst 2238 2240 1882 2250 2255
refl 2234
law 2257
subst 2237 2233 1882 2256 2258
+ 173 25
+ 17 478
= 2260 2261
spec 1103 5 1104
spec 2262 2226 2263
subst 2232 2234 1883 2259 2264
= 257 478
= 256 25
= 255 1
+ 309 306
+ 1 349
= 435 2270
spec 15 309 235
spec 2271 306 2272
+ 309 182
+ 349 181
= 2275 435
* 157 1
= 2277 1824
spec 63 154 235
spec 2278 17 2279
refl 2274
law 2281
subst 2276 182 306 2280 2282
+ 1 181
= 255 2284
* 241 1
= 2286 1856
spec 63 157 235
spec 2287 119 2288
refl 183
law 2290
subst 2285 181 309 2289 2291
subst 2268 2274 2269 2283 2292
subst 2268 2269 2226 2273 2293
refl 184
law 2295
subst 2267 183 2226 2294 2296
refl 185
law 2298
subst 2266 184 2227 2297 2299
subst 2225 2228 1883 2265 2300
refl 186
law 2302
subst 2224 185 1883 2301 2303
subst 2122 2123 1883 2223 2304
refl 2119
law 2306
subst 2121 186 1883 2305 2307
+ 1 288
= 289 2309
= 287 1
+ 308 173
+ 307 2312
+ 1 2313
* 2314 0
mul0 2314
law 2316
= 287 1323
= 263 1
+ 307 308
+ 1 2320
+ 173 2321
+ 347 348
+ 5 2323
+ 164 2324
= 2325 1
+ 173 2320
+ 1 2327
+ 164 2323
+ 5 2329
= 2330 8
= 2329 1
+ 173 308
+ 307 2333
+ 164 348
+ 347 2335
= 2336 421
+ 1 164
= 480 2338
spec 15 173 235
spec 2339 308 2340
refl 2334
law 2342
subst 2337 2333 2312 2341 2343
spec 568 308 569
subst 2332 2334 2313 2344 2345
refl 2328
law 2347
subst 2331 2327 2313 2346 2348
spec 595 2320 596
subst 2326 2328 2314 2349 2350
= 263 480
= 262 8
= 261 1
+ 308 307
+ 1 348
= 428 2356
spec 15 308 235
spec 2357 307 2358
+ 308 175
+ 348 260
= 2361 428
spec 2287 17 2288
refl 2360
law 2364
subst 2362 175 307 2363 2365
+ 1 260
= 261 2367
spec 2278 119 2279
refl 176
law 2370
subst 2368 174 308 2369 2371
subst 2354 2360 2355 2366 2372
subst 2354 2355 2320 2359 2373
refl 177
law 2375
subst 2353 176 2320 2374 2376
refl 178
law 2378
subst 2352 177 2321 2377 2379
subst 2319 2322 2314 2351 2380
refl 179
law 2382
subst 2318 178 2314 2381 2383
subst 2311 2315 0 2317 2384
refl 187
law 2386
subst 2310 179 0 2385 2387
subst 2116 2119 2117 2308 2388
subst 2116 2117 1883 2118 2389
refl 2113
law 2391
subst 2115 187 1883 2390 2392
+ 1 289
= 290 2394
= 286 1
+ 1880 0
add0 1880
law 2398
+ 1880 171
+ 1887 285
= 2401 2106
= 285 1
+ 313 164
+ 310 2404
+ 165 2405
* 2406 0
mul0 2406
law 2408
= 285 1323
= 245 1
+ 165 1395
+ 164 2412
+ 158 1405
+ 152 2414
= 2415 1
+ 164 1395
+ 165 2417
+ 152 1405
+ 158 2419
= 2420 448
= 2419 1
+ 164 313
+ 310 2423
+ 152 352
+ 313 2425
= 2426 455
+ 1 152
= 484 2428
spec 15 164 235
spec 2429 313 2430
refl 2424
law 2432
subst 2427 2423 2404 2431 2433
spec 719 313 720
subst 2422 2424 2405 2434 2435
refl 2418
law 2437
subst 2421 2417 2405 2436 2438
spec 728 1395 729
subst 2416 2418 2406 2439 2440
= 245 484
= 244 448
= 243 1
+ 313 167
+ 352 166
= 2446 476
spec 2278 158 2279
refl 2445
law 2449
subst 2447 167 310 2448 2450
+ 1 166
= 243 2452
spec 2287 155 2288
refl 168
law 2455
subst 2453 166 313 2454 2456
subst 2444 2445 1776 2451 2457
subst 2444 1776 1395 1784 2458
refl 169
law 2460
subst 2443 168 1395 2459 2461
refl 170
law 2463
subst 2442 169 2412 2462 2464
subst 2411 2413 2406 2441 2465
refl 171
law 2467
subst 2410 170 2406 2466 2468
subst 2403 2407 0 2409 2469
refl 2400
law 2471
subst 2402 171 0 2470 2472
+ 1 285
= 286 2474
= 284 1
* 1880 51
* 1887 51
= 2478 1
* 153 51
* 1879 51
+ 2480 2481
* 1886 51
+ 1341 2483
= 2484 1
+ 153 2481
+ 165 2483
= 2487 195
= 2483 1
* 311 51
* 1878 51
+ 2490 2491
* 350 51
* 1885 51
+ 2493 2494
= 2495 1
+ 311 2491
+ 350 2494
= 2498 462
= 2494 1
* 312 51
* 152 51
+ 2501 2502
* 351 51
* 154 51
+ 2504 2505
= 2506 1
+ 312 2502
+ 351 2505
= 2509 469
spec 53 152 235
refl 2508
law 2512
subst 2510 2502 152 2511 2513
+ 1 2505
= 2506 2515
spec 53 312 235
refl 2503
law 2518
subst 2516 2501 312 2517 2519
subst 2507 2508 1878 2514 2520
* 1885 1
* 351 1
* 154 1
+ 2523 2524
= 2522 2525
* 1179 1
* 1028 1
+ 2528 56
= 2527 2529
all 2530
spec 77 312 235
spec 2531 152 2532
spec 2526 51 2533
subst 2500 2503 1878 2521 2534
refl 2497
law 2536
subst 2499 2491 1878 2535 2537
+ 1 2494
= 2495 2539
spec 53 311 235
refl 2492
law 2542
subst 2540 2490 311 2541 2543
subst 2496 2497 1879 2538 2544
* 1886 1
* 350 1
+ 2547 2522
= 2546 2548
* 1194 1
* 989 1
+ 2551 56
= 2550 2552
all 2553
spec 77 311 235
spec 2554 1878 2555
spec 2549 51 2556
subst 2489 2492 1879 2545 2557
refl 2486
law 2559
subst 2488 2481 1879 2558 2560
+ 1 2483
= 2484 2562
spec 53 153 235
refl 2482
law 2565
subst 2563 2480 153 2564 2566
subst 2485 2486 1880 2561 2567
* 1887 1
+ 1817 2546
= 2569 2570
* 275 1
+ 1362 56
= 2572 2573
all 2574
spec 77 153 235
spec 2575 1879 2576
spec 2571 51 2577
subst 2479 2482 1880 2568 2578
= 284 52
= 251 1
+ 311 312
+ 153 2582
+ 152 2583
+ 350 351
+ 165 2585
+ 154 2586
= 2587 1
+ 152 2582
+ 153 2589
+ 154 2585
+ 165 2591
= 2592 195
= 2591 1
+ 152 312
+ 311 2595
+ 154 351
+ 350 2597
= 2598 462
spec 1128 312 1129
refl 2596
law 2601
subst 2599 2595 1878 2600 2602
+ 154 462
+ 350 680
= 2604 2605
spec 1138 311 1139
spec 2606 312 2607
subst 2594 2596 1879 2603 2608
refl 2590
law 2610
subst 2593 2589 1879 2609 2611
+ 154 195
+ 165 680
= 2613 2614
spec 1138 153 1139
spec 2615 2582 2616
subst 2588 2590 1880 2612 2617
= 251 680
= 250 195
= 249 1
+ 312 311
+ 1 351
= 469 2623
spec 15 312 235
spec 2624 311 2625
+ 312 159
+ 351 248
= 2628 469
spec 2287 158 2288
refl 2627
law 2631
subst 2629 159 311 2630 2632
+ 1 248
= 249 2634
spec 2278 155 2279
refl 160
law 2637
subst 2635 156 312 2636 2638
subst 2621 2627 2622 2633 2639
subst 2621 2622 2582 2626 2640
refl 161
law 2642
subst 2620 160 2582 2641 2643
refl 162
law 2645
subst 2619 161 2583 2644 2646
subst 2581 2584 1880 2618 2647
refl 163
law 2649
subst 2580 162 1880 2648 2650
subst 2476 2477 1880 2579 2651
refl 172
law 2653
subst 2475 163 1880 2652 2654
subst 2396 2400 2397 2473 2655
subst 2396 2397 1880 2399 2656
refl 188
law 2658
subst 2395 172 1880 2657 2659
subst 1877 2113 1884 2393 2660
subst 1877 1884 1394 2112 2661
refl 194
law 2663
subst 1876 188 1394 2662 2664
subst 1388 1759 1398 1874 2665
subst 1388 1398 816 1758 2666
subst 1387 194 816 2667 301
subst 810 1307 818 1385 2668
subst 810 818 345 1306 2669
refl 807
law 2671
subst 809 200 345 2670 2672
+ 1 298
= 329 2674
spec 2429 173 2430
refl 281
law 2677
subst 2675 219 332 2676 2678
subst 331 807 346 2673 2679
subst 331 346 328 806 2680
subst 330 281 328 2681 2678
+ 313 332
+ 312 2683
+ 311 2684
+ 310 2685
+ 165 2686
+ 153 2687
+ 309 2688
+ 308 2689
+ 307 2690
+ 306 2691
+ 5 2692
+ 1 2693
+ 333 2694
+ 352 314
+ 351 2696
+ 350 2697
+ 313 2698
+ 158 2699
+ 165 2700
+ 349 2701
+ 348 2702
+ 347 2703
+ 309 2704
+ 17 2705
+ 5 2706
+ 353 2707
= 2708 1
+ 313 315
+ 312 2710
+ 311 2711
+ 310 2712
+ 165 2713
+ 153 2714
+ 309 2715
+ 308 2716
+ 307 2717
+ 306 2718
+ 5 2719
+ 1 2720
+ 180 2721
+ 164 382
+ 352 2723
+ 351 2724
+ 350 2725
+ 313 2726
+ 158 2727
+ 165 2728
+ 349 2729
+ 348 2730
+ 347 2731
+ 309 2732
+ 17 2733
+ 5 2734
+ 173 2735
= 2736 1
+ 180 2720
+ 1 2738
+ 173 2734
+ 5 2740
= 2741 8
= 2740 1
+ 180 2719
+ 5 2744
+ 173 2733
+ 17 2746
= 2747 25
= 2746 1
+ 180 2718
+ 306 2750
+ 173 2732
+ 309 2752
= 2753 414
= 2752 1
+ 180 2717
+ 307 2756
+ 173 2731
+ 347 2758
= 2759 421
= 2758 1
+ 180 2716
+ 308 2762
+ 173 2730
+ 348 2764
= 2765 428
= 2764 1
+ 180 2715
+ 309 2768
+ 173 2729
+ 349 2770
= 2771 435
= 2770 1
+ 180 2714
+ 153 2774
+ 173 2728
+ 165 2776
= 2777 195
= 2776 1
+ 180 2713
+ 165 2780
+ 173 2727
+ 158 2782
= 2783 448
= 2782 1
+ 180 2712
+ 310 2786
+ 173 2726
+ 313 2788
= 2789 455
= 2788 1
+ 180 2711
+ 311 2792
+ 173 2725
+ 350 2794
= 2795 462
= 2794 1
+ 180 2710
+ 312 2798
+ 173 2724
+ 351 2800
= 2801 469
spec 1614 315 1615
refl 2799
law 2804
subst 2802 2798 317 2803 2805
+ 173 469
+ 351 478
= 2807 2808
spec 1103 312 1104
spec 2809 2710 2810
subst 2797 2799 318 2806 2811
refl 2793
law 2813
subst 2796 2792 318 2812 2814
+ 173 462
+ 350 478
= 2816 2817
spec 1103 311 1104
spec 2818 2711 2819
subst 2791 2793 319 2815 2820
refl 2787
law 2822
subst 2790 2786 319 2821 2823
spec 1622 2712 1623
subst 2785 2787 320 2824 2825
refl 2781
law 2827
subst 2784 2780 320 2826 2828
spec 1102 2713 1105
subst 2779 2781 321 2829 2830
refl 2775
law 2832
subst 2778 2774 321 2831 2833
+ 173 195
+ 165 478
= 2835 2836
spec 1103 153 1104
spec 2837 2714 2838
subst 2773 2775 322 2834 2839
refl 2769
law 2841
subst 2772 2768 322 2840 2842
+ 173 435
+ 349 478
= 2844 2845
spec 1103 309 1104
spec 2846 2715 2847
subst 2767 2769 323 2843 2848
refl 2763
law 2850
subst 2766 2762 323 2849 2851
spec 1631 2716 1632
subst 2761 2763 324 2852 2853
refl 2757
law 2855
subst 2760 2756 324 2854 2856
spec 1640 2717 1641
subst 2755 2757 325 2857 2858
refl 2751
law 2860
subst 2754 2750 325 2859 2861
spec 2253 2718 2254
subst 2749 2751 326 2862 2863
refl 2745
law 2865
subst 2748 2744 326 2864 2866
spec 2262 2719 2263
subst 2743 2745 327 2867 2868
refl 2739
law 2870
subst 2742 2738 327 2869 2871
spec 1112 2720 1113
subst 2737 2739 328 2872 2873
+ 152 2694
+ 180 2875
+ 154 2707
+ 173 2877
= 2878 478
= 2877 1
+ 152 2693
+ 1 2881
+ 154 2706
+ 5 2883
= 2884 8
= 2883 1
+ 152 2692
+ 5 2887
+ 154 2705
+ 17 2889
= 2890 25
= 2889 1
+ 152 2691
+ 306 2893
+ 154 2704
+ 309 2895
= 2896 414
= 2895 1
+ 152 2690
+ 307 2899
+ 154 2703
+ 347 2901
= 2902 421
= 2901 1
+ 152 2689
+ 308 2905
+ 154 2702
+ 348 2907
= 2908 428
= 2907 1
+ 152 2688
+ 309 2911
+ 154 2701
+ 349 2913
= 2914 435
= 2913 1
+ 152 2687
+ 153 2917
+ 154 2700
+ 165 2919
= 2920 195
= 2919 1
+ 152 2686
+ 165 2923
+ 154 2699
+ 158 2925
= 2926 448
= 2925 1
+ 152 2685
+ 310 2929
+ 154 2698
+ 313 2931
= 2932 455
= 2931 1
+ 152 2684
+ 311 2935
+ 154 2697
+ 350 2937
= 2938 462
= 2937 1
+ 152 2683
+ 312 2941
+ 154 2696
+ 351 2943
= 2944 469
= 2943 1
+ 152 332
+ 313 2947
+ 154 314
+ 352 2949
= 2950 476
= 2949 1
+ 173 224
+ 154 152
+ 164 2954
= 2955 480
spec 1128 164 1129
refl 2953
law 2958
subst 2956 224 314 2957 2959
+ 154 480
+ 164 680
= 2961 2962
spec 1138 173 1139
spec 2963 164 2964
subst 2952 2953 315 2960 2965
refl 2948
law 2967
subst 2951 2947 315 2966 2968
+ 154 476
+ 352 680
= 2970 2971
spec 1138 313 1139
spec 2972 332 2973
subst 2946 2948 2710 2969 2974
refl 2942
law 2976
subst 2945 2941 2710 2975 2977
+ 154 469
= 2979 2087
spec 1138 312 1139
spec 2980 2683 2981
subst 2940 2942 2711 2978 2982
refl 2936
law 2984
subst 2939 2935 2711 2983 2985
spec 2606 2684 2607
subst 2934 2936 2712 2986 2987
refl 2930
law 2989
subst 2933 2929 2712 2988 2990
spec 1673 2685 1674
subst 2928 2930 2713 2991 2992
refl 2924
law 2994
subst 2927 2923 2713 2993 2995
+ 154 448
+ 158 680
= 2997 2998
spec 1138 165 1139
spec 2999 2686 3000
subst 2922 2924 2714 2996 3001
refl 2918
law 3003
subst 2921 2917 2714 3002 3004
spec 2615 2687 2616
subst 2916 2918 2715 3005 3006
refl 2912
law 3008
subst 2915 2911 2715 3007 3009
spec 2061 2688 2062
subst 2910 2912 2716 3010 3011
refl 2906
law 3013
subst 2909 2905 2716 3012 3014
spec 1682 2689 1683
subst 2904 2906 2717 3015 3016
refl 2900
law 3018
subst 2903 2899 2717 3017 3019
spec 1691 2690 1692
subst 2898 2900 2718 3020 3021
refl 2894
law 3023
subst 2897 2893 2718 3022 3024
spec 2070 2691 2071
subst 2892 2894 2719 3025 3026
refl 2888
law 3028
subst 2891 2887 2719 3027 3029
spec 2079 2692 2080
subst 2886 2888 2720 3030 3031
refl 2882
law 3033
subst 2885 2881 2720 3032 3034
spec 682 2693 1140
subst 2880 2882 2721 3035 3036
refl 2876
law 3038
subst 2879 2875 2721 3037 3039
spec 1148 2694 1154
subst 2709 2876 2722 3040 3041
subst 2709 2722 328 2874 3042
+ 333 215
+ 353 278
= 3045 1146
= 278 1
+ 309 2687
+ 308 3048
+ 307 3049
+ 306 3050
+ 1 3051
+ 3052 1319
+ 349 2700
+ 348 3054
+ 347 3055
+ 309 3056
+ 5 3057
+ 17 165
+ 3058 3059
= 3060 1
+ 3051 1319
+ 1 3062
+ 3057 3059
+ 5 3064
= 3065 8
= 3064 1
+ 5 2691
+ 306 3068
+ 309 25
+ 17 414
= 3070 3071
spec 851 5 852
spec 3072 2691 3073
+ 3050 1319
+ 306 3075
+ 3056 3059
+ 309 3077
= 3078 414
= 3077 1
+ 5 2690
+ 307 3081
+ 347 25
+ 17 421
= 3083 3084
spec 872 5 873
spec 3085 2690 3086
+ 3049 1319
+ 307 3088
+ 3055 3059
+ 347 3090
= 3091 421
= 3090 1
+ 5 2689
+ 308 3094
+ 348 25
+ 17 428
= 3096 3097
spec 892 5 893
spec 3098 2689 3099
+ 3048 1319
+ 308 3101
+ 3054 3059
+ 348 3103
= 3104 428
= 3103 1
+ 5 2688
+ 309 3107
+ 349 25
+ 17 435
= 3109 3110
spec 909 5 910
spec 3111 2688 3112
+ 2687 1319
+ 309 3114
+ 2700 3059
+ 349 3116
= 3117 435
= 3116 1
+ 153 2686
+ 5 3120
+ 165 3121
+ 165 2699
+ 17 3123
+ 158 3124
= 3125 1
+ 165 3120
+ 5 3127
+ 158 3123
+ 17 3129
= 3130 25
+ 158 195
+ 165 448
= 3132 3133
+ 155 8
+ 5 1826
= 3135 3136
all 3137
spec 34 165 235
spec 3138 153 3139
spec 3134 2686 3140
refl 3128
law 3142
subst 3131 3127 2688 3141 3143
+ 158 25
+ 17 448
= 3145 3146
spec 3138 5 3139
spec 3147 3120 3148
subst 3126 3128 3107 3144 3149
+ 2686 1319
+ 165 3151
+ 2699 3059
+ 158 3153
= 3154 448
= 3153 1
+ 153 2685
+ 5 3157
+ 310 3158
+ 165 2698
+ 17 3160
+ 313 3161
= 3162 1
+ 310 3157
+ 5 3164
+ 313 3160
+ 17 3166
= 3167 25
+ 313 195
+ 165 455
= 3169 3170
spec 955 153 956
spec 3171 2685 3172
refl 3165
law 3174
subst 3168 3164 3120 3173 3175
+ 313 25
+ 17 455
= 3177 3178
spec 955 5 956
spec 3179 3157 3180
subst 3163 3165 3121 3176 3181
+ 2685 1319
+ 310 3183
+ 2698 3059
+ 313 3185
= 3186 455
= 3185 1
+ 153 2684
+ 5 3189
+ 311 3190
+ 165 2697
+ 17 3192
+ 350 3193
= 3194 1
+ 311 3189
+ 5 3196
+ 350 3192
+ 17 3198
= 3199 25
+ 350 195
+ 165 462
= 3201 3202
spec 994 153 995
spec 3203 2684 3204
refl 3197
law 3206
subst 3200 3196 3157 3205 3207
spec 1981 3189 1982
subst 3195 3197 3158 3208 3209
+ 2684 1319
+ 311 3211
+ 2697 3059
+ 350 3213
= 3214 462
= 3213 1
+ 153 2683
+ 5 3217
+ 312 3218
+ 165 2696
+ 17 3220
+ 351 3221
= 3222 1
+ 312 3217
+ 5 3224
+ 351 3220
+ 17 3226
= 3227 25
+ 351 195
+ 165 469
= 3229 3230
spec 1033 153 1034
spec 3231 2683 3232
refl 3225
law 3234
subst 3228 3224 3189 3233 3235
spec 2030 3217 2031
subst 3223 3225 3190 3236 3237
+ 2683 1319
+ 312 3239
+ 2696 3059
+ 351 3241
= 3242 469
= 3241 1
+ 153 332
+ 5 3245
+ 313 3246
+ 165 314
+ 17 3248
+ 352 3249
= 3250 1
+ 313 3245
+ 5 3252
+ 352 3248
+ 17 3254
= 3255 25
+ 352 195
+ 165 476
= 3257 3258
spec 1072 153 1073
spec 3259 332 3260
refl 3253
law 3262
subst 3256 3252 3217 3261 3263
+ 352 25
+ 17 476
= 3265 3266
spec 1072 5 1073
spec 3267 3245 3268
subst 3251 3253 3218 3264 3269
+ 332 1319
+ 313 3271
+ 314 3059
+ 352 3273
= 3274 476
= 3273 1
+ 153 164
+ 5 3277
+ 173 3278
+ 17 1088
+ 164 3280
= 3281 1
+ 173 3277
+ 5 3283
+ 164 1088
+ 17 3285
= 3286 25
spec 541 164 542
refl 3284
law 3289
subst 3287 3283 3245 3288 3290
spec 586 3277 587
subst 3282 3284 3246 3291 3292
+ 164 1319
+ 173 3294
+ 152 3059
+ 164 3296
= 3297 480
= 3296 1
+ 164 153
+ 5 3300
+ 17 1122
= 3302 25
spec 2429 153 2430
refl 3301
law 3305
subst 3303 3300 3277 3304 3306
spec 782 153 783
subst 3299 3301 3278 3307 3308
refl 3295
law 3310
subst 3298 3294 3278 3309 3311
spec 797 1319 803
subst 3276 3295 3279 3312 3313
subst 3276 3279 3246 3293 3314
refl 3272
law 3316
subst 3275 3271 3246 3315 3317
+ 2696 1
+ 352 795
= 3319 3320
spec 1167 332 1168
spec 3321 1319 3322
subst 3244 3272 3247 3318 3323
subst 3244 3247 3218 3270 3324
refl 3240
law 3326
subst 3243 3239 3218 3325 3327
+ 2697 1
+ 351 3319
= 3329 3330
spec 1182 2683 1183
spec 3331 1319 3332
subst 3216 3240 3219 3328 3333
subst 3216 3219 3190 3238 3334
refl 3212
law 3336
subst 3215 3211 3190 3335 3337
+ 2698 1
+ 350 3329
= 3339 3340
spec 1197 2684 1198
spec 3341 1319 3342
subst 3188 3212 3191 3338 3343
subst 3188 3191 3158 3210 3344
refl 3184
law 3346
subst 3187 3183 3158 3345 3347
+ 2699 1
+ 313 3339
= 3349 3350
spec 1212 2685 1213
spec 3351 1319 3352
subst 3156 3184 3159 3348 3353
subst 3156 3159 3121 3182 3354
refl 3152
law 3356
subst 3155 3151 3121 3355 3357
+ 2700 1
+ 158 3349
= 3359 3360
+ 155 5
+ 3362 1
= 3363 3135
all 3364
spec 23 165 235
spec 3365 2686 3366
spec 3361 1319 3367
subst 3119 3152 3122 3358 3368
subst 3119 3122 3107 3150 3369
refl 3115
law 3371
subst 3118 3114 3107 3370 3372
+ 3054 1
+ 349 3359
= 3374 3375
spec 1241 2687 1242
spec 3376 1319 3377
subst 3106 3115 3108 3373 3378
subst 3106 3108 3094 3113 3379
refl 3102
law 3381
subst 3105 3101 3094 3380 3382
+ 3055 1
+ 348 3374
= 3384 3385
spec 1256 3048 1257
spec 3386 1319 3387
subst 3093 3102 3095 3383 3388
subst 3093 3095 3081 3100 3389
refl 3089
law 3391
subst 3092 3088 3081 3390 3392
+ 3056 1
+ 347 3384
= 3394 3395
spec 1271 3049 1272
spec 3396 1319 3397
subst 3080 3089 3082 3393 3398
subst 3080 3082 3068 3087 3399
refl 3076
law 3401
subst 3079 3075 3068 3400 3402
+ 3057 1
+ 309 3394
= 3404 3405
spec 1286 3050 1287
spec 3406 1319 3407
subst 3067 3076 3069 3403 3408
subst 3067 3069 2693 3074 3409
refl 3063
law 3411
subst 3066 3062 2693 3410 3412
+ 3058 1
+ 5 3404
= 3414 3415
spec 23 1 235
spec 22 3051 3417
spec 3416 1319 3418
subst 3061 3063 2694 3413 3419
+ 3052 214
+ 3058 277
= 3422 3414
= 277 1
+ 1319 0
add0 1319
law 3426
+ 1319 213
+ 3059 276
+ 3059 1
= 3429 3430
= 276 1
* 817 0
mul0 817
law 3434
= 276 1323
refl 213
law 3437
subst 3436 195 817 1373 3438
subst 3432 3433 0 3435 3439
refl 3428
law 3441
subst 3431 213 0 3440 3442
+ 1 276
= 277 3444
= 274 1
* 1319 51
* 3059 51
= 3448 1
+ 1343 2480
+ 2128 1341
= 3451 1
+ 5 2480
+ 17 1341
= 3454 25
refl 3453
law 3456
subst 3455 2480 153 2564 3457
= 3451 1347
refl 3450
law 3460
subst 3459 1343 5 2208 3461
subst 3452 3453 1319 3458 3462
* 3059 1
+ 67 1817
= 3464 3465
spec 2219 153 2220
spec 3466 51 3467
subst 3449 3450 1319 3463 3468
= 274 52
refl 212
law 3471
subst 3470 197 1319 1327 3472
subst 3446 3447 1319 3469 3473
refl 214
law 3475
subst 3445 212 1319 3474 3476
subst 3424 3428 3425 3443 3477
subst 3424 3425 1319 3427 3478
refl 3421
law 3480
subst 3423 214 1319 3479 3481
+ 1 277
= 278 3483
= 272 1
+ 310 2683
+ 165 3486
+ 308 3487
+ 307 3488
+ 1 3489
+ 309 2582
+ 306 3491
+ 3490 3492
+ 313 2696
+ 158 3494
+ 348 3495
+ 347 3496
+ 5 3497
+ 349 2585
+ 309 3499
+ 3498 3500
= 3501 1
+ 3489 3492
+ 1 3503
+ 3497 3500
+ 5 3505
= 3506 8
= 3505 1
+ 306 3049
+ 307 3509
+ 347 414
+ 309 421
= 3511 3512
spec 872 306 873
spec 3513 3049 3514
+ 3488 3492
+ 307 3516
+ 3496 3500
+ 347 3518
= 3519 421
= 3518 1
+ 306 3048
+ 308 3522
+ 348 414
+ 309 428
= 3524 3525
spec 892 306 893
spec 3526 3048 3527
+ 3487 3492
+ 308 3529
+ 3495 3500
+ 348 3531
= 3532 428
= 3531 1
+ 309 2686
+ 306 3535
+ 165 3536
+ 349 2699
+ 309 3538
+ 158 3539
= 3540 1
+ 165 3535
+ 306 3542
+ 158 3538
+ 309 3544
= 3545 414
+ 158 435
+ 349 448
= 3547 3548
spec 3138 309 3139
spec 3549 2686 3550
refl 3543
law 3552
subst 3546 3542 3048 3551 3553
+ 158 414
+ 309 448
= 3555 3556
spec 3138 306 3139
spec 3557 3535 3558
subst 3541 3543 3522 3554 3559
+ 3486 3492
+ 165 3561
+ 3494 3500
+ 158 3563
= 3564 448
= 3563 1
+ 309 2685
+ 306 3567
+ 310 3568
+ 349 2698
+ 309 3570
+ 313 3571
= 3572 1
+ 310 3567
+ 306 3574
+ 313 3570
+ 309 3576
= 3577 414
+ 313 435
+ 349 455
= 3579 3580
spec 955 309 956
spec 3581 2685 3582
refl 3575
law 3584
subst 3578 3574 3535 3583 3585
+ 313 414
+ 309 455
= 3587 3588
spec 955 306 956
spec 3589 3567 3590
subst 3573 3575 3536 3586 3591
+ 2683 3492
+ 310 3593
+ 2696 3500
+ 313 3595
= 3596 455
= 3595 1
+ 312 332
+ 311 3599
+ 309 3600
+ 306 3601
+ 313 3602
+ 351 314
+ 350 3604
+ 349 3605
+ 309 3606
+ 352 3607
= 3608 1
+ 313 3601
+ 306 3610
+ 352 3606
+ 309 3612
= 3613 414
= 3612 1
+ 313 3600
+ 309 3616
+ 352 3605
+ 349 3618
= 3619 435
= 3618 1
+ 313 3599
+ 311 3622
+ 352 3604
+ 350 3624
= 3625 462
+ 352 469
+ 351 476
= 3627 3628
spec 1072 312 1073
spec 3629 332 3630
refl 3623
law 3632
subst 3626 3622 2684 3631 3633
+ 352 462
+ 350 476
= 3635 3636
spec 1072 311 1073
spec 3637 3599 3638
subst 3621 3623 2685 3634 3639
refl 3617
law 3641
subst 3620 3616 2685 3640 3642
+ 352 435
+ 349 476
= 3644 3645
spec 1072 309 1073
spec 3646 3600 3647
subst 3615 3617 3567 3643 3648
refl 3611
law 3650
subst 3614 3610 3567 3649 3651
+ 352 414
+ 309 476
= 3653 3654
spec 1072 306 1073
spec 3655 3601 3656
subst 3609 3611 3568 3652 3657
+ 332 3492
+ 313 3659
+ 314 3500
+ 352 3661
= 3662 476
= 3661 1
+ 312 164
+ 311 3665
+ 309 3666
+ 306 3667
+ 173 3668
+ 351 152
+ 350 3670
+ 349 3671
+ 309 3672
+ 164 3673
= 3674 1
+ 173 3667
+ 306 3676
+ 164 3672
+ 309 3678
= 3679 414
= 3678 1
+ 173 3666
+ 309 3682
+ 164 3671
+ 349 3684
= 3685 435
= 3684 1
+ 173 3665
+ 311 3688
+ 164 3670
+ 350 3690
= 3691 462
spec 505 164 506
refl 3689
law 3694
subst 3692 3688 3599 3693 3695
spec 514 3665 515
subst 3687 3689 3600 3696 3697
refl 3683
law 3699
subst 3686 3682 3600 3698 3700
spec 550 3666 551
subst 3681 3683 3601 3701 3702
refl 3677
law 3704
subst 3680 3676 3601 3703 3705
spec 577 3667 578
subst 3675 3677 3602 3706 3707
+ 164 3492
+ 173 3709
+ 152 3500
+ 164 3711
= 3712 480
= 3711 1
+ 164 3491
+ 306 3715
+ 152 3499
+ 309 3717
= 3718 414
= 3717 1
+ 164 2582
+ 309 3721
+ 152 2585
+ 349 3723
= 3724 435
= 3723 1
+ 164 312
+ 311 3727
+ 152 351
+ 350 3729
= 3730 462
spec 2429 312 2430
refl 3728
law 3733
subst 3731 3727 3665 3732 3734
spec 710 312 711
subst 3726 3728 3666 3735 3736
refl 3722
law 3738
subst 3725 3721 3666 3737 3739
spec 746 2582 747
subst 3720 3722 3667 3740 3741
refl 3716
law 3743
subst 3719 3715 3667 3742 3744
spec 773 3491 774
subst 3714 3716 3668 3745 3746
refl 3710
law 3748
subst 3713 3709 3668 3747 3749
spec 797 3492 803
subst 3664 3710 3669 3750 3751
subst 3664 3669 3602 3708 3752
refl 3660
law 3754
subst 3663 3659 3602 3753 3755
spec 3321 3492 3322
subst 3598 3660 3603 3756 3757
subst 3598 3603 3568 3658 3758
refl 3594
law 3760
subst 3597 3593 3568 3759 3761
+ 3494 1
+ 313 3319
= 3763 3764
spec 1212 2683 1213
spec 3765 3492 3766
subst 3566 3594 3569 3762 3767
subst 3566 3569 3536 3592 3768
refl 3562
law 3770
subst 3565 3561 3536 3769 3771
+ 3495 1
+ 158 3763
= 3773 3774
spec 3365 3486 3366
spec 3775 3492 3776
subst 3534 3562 3537 3772 3777
subst 3534 3537 3522 3560 3778
refl 3530
law 3780
subst 3533 3529 3522 3779 3781
+ 3496 1
+ 348 3773
= 3783 3784
spec 1256 3487 1257
spec 3785 3492 3786
subst 3521 3530 3523 3782 3787
subst 3521 3523 3509 3528 3788
refl 3517
law 3790
subst 3520 3516 3509 3789 3791
+ 3497 1
+ 347 3783
= 3793 3794
spec 1271 3488 1272
spec 3795 3492 3796
subst 3508 3517 3510 3792 3797
subst 3508 3510 3051 3515 3798
refl 3504
law 3800
subst 3507 3503 3051 3799 3801
+ 3498 1
+ 5 3793
= 3803 3804
spec 22 3489 3417
spec 3805 3492 3806
subst 3502 3504 3052 3802 3807
+ 3490 210
+ 3498 271
= 3810 3803
= 271 1
+ 309 311
+ 306 312
+ 3813 3814
+ 349 350
+ 309 351
+ 3816 3817
= 3818 1
+ 306 2582
+ 309 3820
+ 349 414
+ 309 435
= 3822 3823
spec 909 306 910
spec 3824 2582 3825
+ 311 3814
+ 309 3827
+ 350 3817
+ 349 3829
= 3830 435
spec 1972 312 1973
refl 3828
law 3833
subst 3831 3827 3820 3832 3834
+ 3816 1
= 3836 1963
spec 1241 311 1242
spec 3837 3814 3838
subst 3819 3828 3821 3835 3839
subst 3819 3821 3492 3826 3840
+ 3813 209
+ 3816 270
= 3843 3836
= 270 1
* 1841 154
spec 1848 154 1854
= 270 1824
refl 209
law 3849
subst 3848 189 1841 1862 3850
subst 3845 3846 3814 3847 3851
refl 3842
law 3853
subst 3844 209 3814 3852 3854
+ 1 270
= 271 3856
= 268 1
* 1807 157
spec 1814 157 1822
= 268 1856
refl 208
law 3862
subst 3861 191 1807 1830 3863
subst 3858 3859 3813 3860 3864
refl 210
law 3866
subst 3857 208 3813 3865 3867
subst 3812 3842 3815 3855 3868
subst 3812 3815 3492 3841 3869
refl 3809
law 3871
subst 3811 210 3492 3870 3872
+ 1 271
= 272 3874
= 266 1
+ 2406 2314
+ 352 152
+ 313 3878
+ 158 3879
+ 348 164
+ 347 3881
+ 5 3882
+ 3880 3883
= 3884 1
+ 308 3486
+ 307 3886
+ 1 3887
+ 165 3888
+ 348 3494
+ 347 3890
+ 5 3891
+ 158 3892
= 3893 1
+ 165 3887
+ 1 3895
+ 158 3891
+ 5 3897
= 3898 8
= 3897 1
+ 165 3886
+ 307 3901
+ 158 3890
+ 347 3903
= 3904 421
+ 158 428
+ 348 448
= 3906 3907
spec 3138 308 3139
spec 3908 3486 3909
refl 3902
law 3911
subst 3905 3901 3488 3910 3912
+ 158 421
+ 347 448
= 3914 3915
spec 3138 307 3139
spec 3916 3886 3917
subst 3900 3902 3489 3913 3918
refl 3896
law 3920
subst 3899 3895 3489 3919 3921
spec 3138 1 3139
spec 926 3887 3923
subst 3894 3896 3490 3922 3924
+ 2405 2314
+ 165 3926
+ 3879 3883
+ 158 3928
= 3929 448
= 3928 1
+ 308 2683
+ 307 3932
+ 1 3933
+ 310 3934
+ 348 2696
+ 347 3936
+ 5 3937
+ 313 3938
= 3939 1
+ 310 3933
+ 1 3941
+ 313 3937
+ 5 3943
= 3944 8
= 3943 1
+ 310 3932
+ 307 3947
+ 313 3936
+ 347 3949
= 3950 421
+ 313 428
+ 348 455
= 3952 3953
spec 955 308 956
spec 3954 2683 3955
refl 3948
law 3957
subst 3951 3947 3886 3956 3958
+ 313 421
+ 347 455
= 3960 3961
spec 955 307 956
spec 3962 3932 3963
subst 3946 3948 3887 3959 3964
refl 3942
law 3966
subst 3945 3941 3887 3965 3967
spec 964 3933 965
subst 3940 3942 3888 3968 3969
+ 2404 2314
+ 310 3971
+ 3878 3883
+ 313 3973
= 3974 455
= 3973 1
+ 308 332
+ 307 3977
+ 1 3978
+ 313 3979
+ 348 314
+ 347 3981
+ 5 3982
+ 352 3983
= 3984 1
+ 313 3978
+ 1 3986
+ 352 3982
+ 5 3988
= 3989 8
= 3988 1
+ 313 3977
+ 307 3992
+ 352 3981
+ 347 3994
= 3995 421
spec 1790 332 1791
refl 3993
law 3998
subst 3996 3992 3932 3997 3999
+ 352 421
= 4001 1798
spec 1072 307 1073
spec 4002 3977 4003
subst 3991 3993 3933 4000 4004
refl 3987
law 4006
subst 3990 3986 3933 4005 4007
spec 954 3978 1079
subst 3985 3987 3934 4008 4009
+ 164 2314
+ 313 4011
+ 152 3883
+ 352 4013
= 4014 476
= 4013 1
+ 164 2313
+ 1 4017
+ 152 3882
+ 5 4019
= 4020 8
= 4019 1
+ 164 2312
+ 307 4023
+ 152 3881
+ 347 4025
= 4026 421
= 4025 1
+ 308 219
+ 348 224
= 4030 428
refl 4029
law 4032
subst 4031 219 332 2676 4033
spec 755 173 756
subst 4028 4029 3977 4034 4035
refl 4024
law 4037
subst 4027 4023 3977 4036 4038
spec 764 2312 765
subst 4022 4024 3978 4039 4040
refl 4018
law 4042
subst 4021 4017 3978 4041 4043
spec 486 2313 789
subst 4016 4018 3979 4044 4045
refl 4012
law 4047
subst 4015 4011 3979 4046 4048
+ 3878 1
= 4050 691
spec 1167 164 1168
spec 4051 2314 4052
subst 3976 4012 3980 4049 4053
subst 3976 3980 3934 4010 4054
refl 3972
law 4056
subst 3975 3971 3934 4055 4057
+ 3879 1
+ 313 4050
= 4059 4060
spec 1212 2404 1213
spec 4061 2314 4062
subst 3931 3972 3935 4058 4063
subst 3931 3935 3888 3970 4064
refl 3927
law 4066
subst 3930 3926 3888 4065 4067
+ 3880 1
+ 158 4059
= 4069 4070
spec 3365 2405 3366
spec 4071 2314 4072
subst 3885 3927 3889 4068 4073
subst 3885 3889 3490 3925 4074
+ 2406 206
+ 3880 265
= 4077 4069
= 265 1
+ 0 2314
spec 3 2314 235
+ 0 205
+ 0 264
= 4083 2
= 264 1
* 2314 51
* 3883 51
= 4087 1
* 2313 51
+ 52 4089
* 3882 51
+ 1343 4091
= 4092 1
+ 1 4089
+ 5 4091
= 4095 8
= 4091 1
* 307 51
* 2312 51
+ 4098 4099
* 347 51
* 3881 51
+ 4101 4102
= 4103 1
+ 307 4099
+ 347 4102
= 4106 421
= 4102 1
* 308 51
+ 4109 2150
* 348 51
* 164 51
+ 4111 4112
= 4113 1
+ 308 2150
+ 348 4112
= 4116 428
spec 53 173 235
refl 4115
law 4119
subst 4117 2150 173 4118 4120
+ 1 4112
= 4113 4122
spec 53 308 235
refl 4110
law 4125
subst 4123 4109 308 4124 4126
subst 4114 4115 2312 4121 4127
* 3881 1
* 348 1
* 164 1
+ 4130 4131
= 4129 4132
* 1253 1
* 887 1
+ 4135 56
= 4134 4136
all 4137
spec 77 308 235
spec 4138 173 4139
spec 4133 51 4140
subst 4108 4110 2312 4128 4141
refl 4105
law 4143
subst 4107 4099 2312 4142 4144
+ 1 4102
= 4103 4146
spec 53 307 235
refl 4100
law 4149
subst 4147 4098 307 4148 4150
subst 4104 4105 2313 4145 4151
* 3882 1
* 347 1
+ 4154 4129
= 4153 4155
* 1268 1
* 867 1
+ 4158 56
= 4157 4159
all 4160
spec 77 307 235
spec 4161 2312 4162
spec 4156 51 4163
subst 4097 4100 2313 4152 4164
refl 4094
law 4166
subst 4096 4089 2313 4165 4167
+ 1 4091
= 4092 4169
refl 4090
law 4171
subst 4170 52 1 1356 4172
subst 4093 4094 2314 4168 4173
* 3883 1
+ 56 4153
= 4175 4176
spec 76 2313 1365
spec 4177 51 4178
subst 4088 4090 2314 4174 4179
= 264 52
refl 205
law 4182
subst 4181 178 2314 2381 4183
subst 4085 4086 2314 4180 4184
refl 4082
law 4186
subst 4084 205 2314 4185 4187
+ 1 264
= 265 4189
= 258 1
* 1883 0
mul0 1883
law 4193
= 258 1323
refl 204
law 4196
subst 4195 185 1883 2301 4197
subst 4191 4192 0 4194 4198
refl 206
law 4200
subst 4190 204 0 4199 4201
subst 4079 4082 4080 4188 4202
subst 4079 4080 2314 4081 4203
refl 4076
law 4205
subst 4078 206 2314 4204 4206
+ 1 265
= 266 4208
= 253 1
+ 2406 0
add0 2406
law 4212
+ 2406 202
+ 3880 252
= 4215 4069
= 252 1
* 1880 0
mul0 1880
law 4219
= 252 1323
refl 202
law 4222
subst 4221 162 1880 2648 4223
subst 4217 4218 0 4220 4224
refl 4214
law 4226
subst 4216 202 0 4225 4227
+ 1 252
= 253 4229
= 246 1
* 2406 51
* 3880 51
= 4233 1
* 2405 51
+ 1341 4235
* 3879 51
+ 1344 4237
= 4238 1
+ 165 4235
+ 158 4237
= 4241 448
= 4237 1
* 310 51
* 2404 51
+ 4244 4245
* 313 51
* 3878 51
+ 4247 4248
= 4249 1
+ 310 4245
+ 313 4248
= 4252 455
= 4248 1
+ 4247 4112
* 352 51
+ 4256 2502
= 4257 1
+ 313 4112
+ 352 2502
= 4260 476
spec 53 164 235
refl 4259
law 4263
subst 4261 4112 164 4262 4264
+ 1 2502
= 4257 4266
spec 53 313 235
refl 4255
law 4269
subst 4267 4247 313 4268 4270
subst 4258 4259 2404 4265 4271
* 3878 1
* 352 1
* 152 1
+ 4274 4275
= 4273 4276
* 1164 1
* 1067 1
+ 4279 56
= 4278 4280
all 4281
spec 77 313 235
spec 4282 164 4283
spec 4277 51 4284
subst 4254 4255 2404 4272 4285
refl 4251
law 4287
subst 4253 4245 2404 4286 4288
+ 1 4248
= 4249 4290
spec 53 310 235
refl 4246
law 4293
subst 4291 4244 310 4292 4294
subst 4250 4251 2405 4289 4295
* 3879 1
* 313 1
+ 4298 4273
= 4297 4299
* 1209 1
+ 4274 56
= 4301 4302
all 4303
spec 77 310 235
spec 4304 2404 4305
spec 4300 51 4306
subst 4243 4246 2405 4296 4307
refl 4240
law 4309
subst 4242 4235 2405 4308 4310
+ 1 4237
= 4238 4312
refl 4236
law 4314
subst 4313 1341 165 1350 4315
subst 4239 4240 2406 4311 4316
* 3880 1
+ 1362 4297
= 4318 4319
* 3362 1
+ 1812 56
= 4321 4322
all 4323
spec 77 165 235
spec 4324 2405 4325
spec 4320 51 4326
subst 4234 4236 2406 4317 4327
= 246 52
refl 201
law 4330
subst 4329 170 2406 2466 4331
subst 4231 4232 2406 4328 4332
refl 203
law 4334
subst 4230 201 2406 4333 4335
subst 4210 4214 4211 4228 4336
subst 4210 4211 2406 4213 4337
refl 207
law 4339
subst 4209 203 2406 4338 4340
subst 3876 4076 3877 4207 4341
subst 3876 3877 3490 4075 4342
refl 211
law 4344
subst 3875 207 3490 4343 4345
subst 3485 3809 3493 3873 4346
subst 3485 3493 3052 3808 4347
refl 215
law 4349
subst 3484 211 3052 4348 4350
subst 3047 3421 3053 3482 4351
subst 3047 3053 2694 3420 4352
refl 3044
law 4354
subst 3046 215 2694 4353 4355
+ 1 278
= 279 4357
refl 218
law 4359
subst 4358 217 333 2055 4360
subst 280 3044 2695 4356 4361
subst 280 2695 328 3043 4362
subst 280 328 281 2682 4363
subst 280 281 220 305 4364
mp 221 240 4365
intro 4366
+ 52 296
+ 294 4368
+ 274 1323
+ 272 4370
= 4369 4371
= 1 275
refl 195
law 4374
subst 4373 195 197 235 4375
+ 1856 292
+ 290 4377
+ 274 296
+ 4378 4379
+ 268 1824
+ 266 4381
+ 4382 4379
= 4380 4383
= 1 269
refl 189
law 4386
subst 4385 189 191 235 4387
+ 1323 288
+ 286 4389
+ 268 292
+ 4390 4391
+ 4392 4379
+ 258 52
+ 253 4394
+ 4395 4391
+ 4396 4379
= 4393 4397
= 1 263
subst 4399 178 185 235 2379
+ 52 285
+ 258 288
+ 4401 4402
+ 4403 4391
+ 4404 4379
+ 246 1323
+ 4406 4402
+ 4407 4391
+ 4408 4379
= 4405 4409
= 1 251
subst 4411 162 170 235 2646
+ 201 171
+ 204 186
+ 4413 4414
+ 208 192
+ 4415 4416
+ 212 198
+ 4417 4418
refl 4419
law 4420
subst 4410 170 162 4412 4421
subst 4398 185 178 4400 4422
subst 4384 191 189 4388 4423
subst 4372 197 195 4376 4424
mp 216 4367 4425
intro 4426
intro 4427
intro 4428
intro 4429
gen 4430
gen 4431
gen 4432
gen 4433
gen 4434
gen 4435
gen 4436
gen 4437
gen 4438
gen 4439
gen 4440
gen 4441
gen 4442
gen 4443
intro 4444
+ 153 1
= 4446 119
imp 4447 80
all 4448
imp 4449 80
imp 4450 80
= 120 153
imp 4452 80
all 4453
imp 4454 80
= 17 119
imp 4456 80
+ 139 138
+ 142 141
= 4458 4459
spec 105 1 235
mp 99 4461 235
+ 153 100
= 4463 165
* 119 100
* 17 153
* 119 153
+ 4466 4467
+ 4465 4468
+ 125 4468
= 4469 4470
= 4465 125
* 153 100
= 4473 4465
= 153 119
imp 4474 4475
* 165 100
= 4477 126
= 165 5
imp 4478 4479
all 4480
spec 134 119 235
spec 4481 17 4482
spec 4476 1 4483
* 153 6
+ 4485 1
* 119 6
+ 4487 1
= 4486 4488
= 4485 4487
imp 4489 4490
* 165 89
+ 4492 1
= 4493 8
= 4492 5
imp 4494 4495
all 4496
spec 40 4465 235
spec 4497 125 4498
spec 4491 4468 4499
mp 4471 4500 235
mp 4472 4484 4501
intro 4502
* 119 165
* 153 165
+ 4504 4505
+ 4485 4506
= 4507 1
* 119 4463
+ 4466 4509
+ 165 6
* 153 4511
+ 4504 4512
= 4513 1
* 17 4463
+ 4467 4515
* 119 4511
+ 4505 4517
= 4518 1
+ 17 4468
+ 139 4520
+ 4487 4506
= 1 4522
= 4522 1
+ 139 17
+ 4525 4468
+ 138 119
+ 4527 1
+ 138 120
= 4528 4529
+ 4466 5
+ 4531 1
+ 4466 8
= 4532 4533
all 4534
spec 23 139 235
spec 4535 17 4536
spec 4530 4468 4537
+ 1 4506
= 4522 4539
= 4487 1
+ 51 1
* 17 4542
+ 51 5
* 119 4544
= 4545 1
+ 17 139
+ 1 119
= 120 4548
spec 15 17 235
spec 4549 139 4550
+ 2128 67
* 119 51
* 119 5
+ 4553 4554
= 4555 1
+ 17 67
+ 119 4554
= 4558 120
= 1845 141
spec 63 17 235
spec 4560 1 4561
refl 4557
law 4563
subst 4559 67 139 4562 4564
+ 1 4554
= 4555 4566
spec 53 17 235
refl 4552
law 4569
subst 4567 2128 17 4568 4570
subst 4556 4557 4547 4565 4571
* 119 4542
+ 4553 1845
= 4573 4574
* 153 8
* 153 5
+ 4577 1811
= 4576 4578
all 4579
spec 71 17 235
spec 4580 51 4581
spec 4575 1 4582
subst 4546 4552 4547 4572 4583
subst 4546 4547 4525 4551 4584
= 4487 1845
= 6 1
+ 1 51
spec 15 1 235
spec 14 51 4589
+ 5 51
= 1 4591
= 4591 1
+ 1 0
s 4594
+ 5 0
s 4596
= 4597 100
add0 1
law 4599
refl 4595
law 4601
subst 4598 4594 1 4600 4602
addS 1 0
law 4604
subst 4593 4595 100 4603 4605
refl 4588
law 4607
subst 4592 4588 100 4606 4608
subst 4587 4588 4542 4590 4609
refl 125
law 4611
subst 4586 100 4542 4610 4612
subst 4541 4543 4525 4585 4613
refl 4470
law 4615
subst 4540 125 4525 4614 4616
subst 4524 4526 4521 4538 4617
subst 4523 4470 4521 4618 4616
+ 17 4466
+ 139 4620
+ 4467 4621
+ 119 4504
+ 138 4623
+ 4505 4624
= 4625 1
+ 4467 4620
+ 139 4627
+ 4505 4623
+ 138 4629
+ 138 1
= 4630 4631
= 4629 1
+ 4467 4466
+ 17 4634
+ 4505 4504
+ 119 4636
= 4637 120
+ 4505 1
+ 1 4505
= 4639 4640
spec 15 4467 235
spec 4641 4466 4642
refl 4635
law 4644
subst 4638 4634 4468 4643 4645
+ 4505 120
+ 119 4639
= 4647 4648
* 165 158
+ 4650 8
+ 4650 1
+ 5 4652
= 4651 4653
all 4654
spec 34 4467 235
spec 4655 17 4656
spec 4649 4466 4657
subst 4633 4635 4520 4646 4658
refl 4628
law 4660
subst 4632 4627 4520 4659 4661
+ 4505 4631
+ 138 4639
= 4663 4664
spec 4655 139 4656
spec 4665 4620 4666
subst 4626 4628 4521 4662 4667
= 4518 4639
= 4517 1
+ 1 153
+ 51 4671
* 17 4672
+ 5 165
+ 51 4674
* 119 4675
= 4676 1
+ 139 4466
+ 17 4678
+ 119 4631
= 4680 4529
+ 153 8
+ 5 4446
= 4682 4683
all 4684
spec 34 17 235
spec 4685 139 4686
spec 4681 4466 4687
* 17 4671
+ 2128 4689
* 119 4674
+ 4553 4691
= 4692 1
+ 17 4689
+ 119 4691
= 4695 120
= 4691 1
+ 67 4466
+ 4554 4504
+ 1 4504
= 4699 4700
refl 4698
law 4702
subst 4701 67 139 4562 4703
* 119 8
+ 4554 1845
= 4705 4706
spec 4580 1 4581
spec 4707 153 4708
subst 4697 4698 4678 4704 4709
refl 4694
law 4711
subst 4696 4689 4678 4710 4712
+ 1 4691
= 4692 4714
refl 4690
law 4716
subst 4715 2128 17 4568 4717
subst 4693 4694 4679 4713 4718
spec 4575 4671 4582
subst 4677 4690 4679 4719 4720
subst 4677 4679 4621 4688 4721
= 4517 1845
= 4511 1
+ 153 4542
+ 165 4544
= 4726 1
+ 51 4446
+ 51 1815
= 4729 4542
spec 1325 1 1326
refl 4728
law 4732
subst 4730 4446 4671 4731 4733
+ 165 4542
+ 51 195
= 4735 4736
spec 927 51 928
spec 4737 1 4738
subst 4727 4728 4672 4734 4739
= 4511 195
refl 4463
law 4742
subst 4741 100 4542 4610 4743
subst 4724 4725 4672 4740 4744
refl 4515
law 4746
subst 4723 4463 4672 4745 4747
subst 4670 4673 4621 4722 4748
refl 4516
law 4750
subst 4669 4515 4621 4749 4751
subst 4519 4622 4521 4668 4752
subst 4519 4521 4470 4619 4753
+ 4504 1811
+ 4505 1845
= 4755 4756
= 1 4511
subst 4758 4463 165 235 4743
subst 4757 165 4463 4759 235
subst 4514 4516 4470 4754 4760
+ 119 4467
+ 4466 4762
+ 141 4763
= 1 4513
+ 141 4762
+ 4466 4766
* 5 153
+ 4768 1
+ 4504 4769
+ 4504 1
+ 4768 4771
= 4770 4772
* 153 158
+ 4774 8
+ 4774 1
+ 5 4776
= 4775 4777
all 4778
spec 34 4466 235
spec 4779 141 4780
spec 4773 4762 4781
= 4513 4771
= 4512 1
* 119 4672
* 153 4675
= 4786 1
+ 141 4467
+ 119 4788
+ 153 4769
+ 4768 4446
= 4790 4791
all 923
spec 34 119 235
spec 4793 141 4794
spec 4792 4467 4795
* 119 4671
+ 4553 4797
* 153 4674
+ 2480 4799
= 4800 1
+ 119 4797
+ 153 4799
= 4803 4446
= 4799 1
+ 1845 4467
+ 4577 4505
= 4807 4640
* 1 153
= 1811 4809
spec 63 119 235
spec 4810 1 4811
refl 4806
law 4813
subst 4808 1845 141 4812 4814
* 165 8
* 165 5
+ 4817 1817
= 4816 4818
all 4819
spec 71 119 235
spec 4820 1 4821
spec 4579 153 4822
subst 4805 4806 4788 4815 4823
refl 4802
law 4825
subst 4804 4797 4788 4824 4826
+ 1 4799
= 4800 4828
spec 53 119 235
refl 4798
law 4831
subst 4829 4553 119 4830 4832
subst 4801 4802 4789 4827 4833
* 153 4542
+ 2480 1811
= 4835 4836
spec 4820 51 4821
spec 4837 4671 4838
subst 4787 4798 4789 4834 4839
subst 4787 4789 4766 4796 4840
= 4512 1811
refl 4509
law 4843
subst 4842 4463 4672 4745 4844
subst 4784 4785 4766 4841 4845
refl 4510
law 4847
subst 4783 4509 4766 4846 4848
subst 4514 4767 4764 4782 4849
subst 4765 4510 4764 4850 4848
+ 141 119
+ 4852 4468
+ 4768 153
+ 4854 4506
= 4855 1
+ 119 4468
+ 141 4857
+ 153 4506
+ 4768 4859
= 4860 4769
+ 153 4771
+ 4504 4446
= 4862 4863
spec 4793 4466 4794
spec 4864 4467 4865
refl 4858
law 4867
subst 4861 4857 4763 4866 4868
+ 4854 1
= 4870 4791
* 17 165
+ 4872 5
+ 4873 1
+ 4872 8
= 4874 4875
all 4876
spec 23 141 235
spec 4877 119 4878
spec 4871 4468 4879
subst 4856 4858 4764 4869 4880
= 4507 4539
= 4485 1
* 153 4544
= 4884 1
+ 119 141
= 4446 4671
spec 15 119 235
spec 4887 141 4888
+ 2480 4577
= 4890 1
+ 119 1845
+ 153 4577
= 4893 4446
refl 4892
law 4895
subst 4894 1845 141 4812 4896
+ 1 4577
= 4890 4898
refl 4574
law 4900
subst 4899 4553 119 4830 4901
subst 4891 4892 4886 4897 4902
spec 4837 1 4838
subst 4885 4574 4886 4903 4904
subst 4885 4886 4852 4889 4905
= 4485 1811
refl 4465
law 4908
subst 4907 100 4542 4610 4909
subst 4883 4573 4852 4906 4910
refl 4469
law 4912
subst 4882 4465 4852 4911 4913
subst 4508 4853 4764 4881 4914
subst 4508 4764 4510 4851 4915
subst 4508 4510 4470 4761 4916
mp 4471 4503 4917
intro 4918
= 195 158
= 1 6
= 1 17
refl 5
law 4923
subst 4922 5 100 235 4924
refl 100
law 4926
subst 4921 100 5 4925 4927
subst 4920 5 100 4928 235
mp 4464 4919 4929
mp 136 235 4930
intro 4931
gen 4932
mp 103 4462 4933
intro 4934
dne 4935
intro 4936
= 119 153
= 153 1
= 153 4446
= 1 5
refl 1
law 4942
subst 4941 1 0 235 4943
+ 153 0
= 1 4945
+ 119 0
add0 119
law 4948
refl 4947
law 4950
subst 4946 4947 119 4949 4951
subst 4940 0 1 4944 4952
subst 4939 120 153 235 4953
mp 4938 235 4954
intro 4955
mp 99 4937 4956
mp 37 235 4957
intro 4958
gen 4959
mp 4454 235 4960
intro 4961
dne 4962
intro 4963
+ 138 4466
= 4965 1
+ 4466 138
= 4967 1
* 17 119
+ 4969 4768
= 1 4970
+ 4969 1
+ 1 4969
= 4972 4973
spec 15 142 235
spec 4974 141 4975
refl 4459
law 4977
subst 4971 4459 143 4976 4978
subst 4968 143 4459 4979 235
= 1 4967
+ 4466 1
+ 1 4466
= 4982 4983
spec 15 138 235
spec 4984 139 4985
refl 140
law 4987
subst 4981 140 4458 4986 4988
subst 4966 140 4459 4980 4989
mp 4460 4964 4990
intro 4991
= 1 119
refl 17
law 4994
subst 4993 17 119 235 4995
mp 136 235 4996
intro 4997
mp 4457 4992 4998
intro 4999
= 195 5
imp 5001 80
all 5002
imp 5003 80
imp 5004 80
= 8 165
imp 5006 80
all 5007
imp 5008 80
imp 5005 5009
spec 113 119 235
spec 5010 17 5011
mp 4451 5012 235
mp 4455 5000 5013
mp 145 235 5014
intro 5015
+ 165 100
= 5017 153
+ 4504 4872
+ 125 5019
+ 4465 5019
= 5020 5021
= 125 4465
= 4465 4473
imp 5024 4938
= 4473 126
= 153 5
imp 5026 5027
all 5028
spec 134 17 235
spec 5029 119 5030
spec 5025 1 5031
= 4488 4486
= 4487 4485
imp 5033 5034
* 153 89
+ 5036 1
= 5037 8
= 5036 5
imp 5038 5039
all 5040
spec 40 125 235
spec 5041 4465 5042
spec 5035 5019 5043
mp 5022 5044 235
mp 5023 5032 5045
subst 4993 17 119 5046 4995
intro 5047
* 119 158
+ 4774 5049
+ 4487 5050
= 5051 1
* 17 5017
+ 4504 5053
+ 158 6
* 119 5055
+ 4774 5056
= 5057 1
* 119 5017
+ 4872 5059
* 153 5055
+ 5049 5061
= 5062 1
+ 4872 4623
+ 141 5064
+ 4485 5050
= 1 5066
= 5066 1
+ 4872 4504
+ 4852 5069
+ 5049 4774
+ 4854 5071
= 5072 1
+ 119 5069
+ 141 5074
+ 153 5071
+ 4768 5076
= 5077 4769
+ 5049 1
+ 153 5079
+ 5049 4446
= 5080 5081
spec 4793 4872 4794
spec 5082 4504 5083
refl 5075
law 5085
subst 5078 5074 5064 5084 5086
spec 4871 5069 4879
subst 5073 5075 5065 5087 5088
+ 4852 5019
+ 4854 5050
= 5091 4870
+ 1 4774
= 4776 5093
spec 15 4504 235
spec 5094 4872 5095
refl 5090
law 5097
subst 5092 5019 5069 5096 5098
+ 1 5050
= 5066 5100
refl 5021
law 5102
subst 5101 4465 4852 4911 5103
subst 5068 5090 5070 5099 5104
subst 5068 5070 5065 5089 5105
subst 5067 5021 5065 5106 5103
+ 141 4623
+ 4872 5108
+ 5049 4769
+ 4768 5079
= 5110 5111
* 153 155
+ 5113 8
+ 5113 1
+ 5 5115
= 5114 5116
all 5117
spec 34 4872 235
spec 5118 141 5119
spec 5112 4623 5120
= 5062 5079
= 5061 1
+ 51 817
* 119 5124
+ 51 825
* 153 5126
= 5127 1
+ 141 4504
+ 119 5129
spec 4792 4504 4795
* 119 817
+ 4553 5132
* 153 825
+ 2480 5134
= 5135 1
+ 119 5132
+ 153 5134
= 5138 4446
= 5134 1
+ 1845 4504
+ 4577 4774
= 5142 5093
refl 5141
law 5144
subst 5143 1845 141 4812 5145
spec 4579 165 4822
subst 5140 5141 5129 5146 5147
refl 5137
law 5149
subst 5139 5132 5129 5148 5150
+ 1 5134
= 5135 5152
refl 5133
law 5154
subst 5153 4553 119 4830 5155
subst 5136 5137 5130 5151 5156
spec 4837 817 4838
subst 5128 5133 5130 5157 5158
subst 5128 5130 5108 5131 5159
= 5061 1811
= 5055 1
+ 158 4544
= 5163 1
+ 51 275
= 5165 4542
refl 4736
law 5167
subst 5166 195 817 1373 5168
+ 158 4542
+ 51 448
= 5170 5171
spec 3138 51 3139
spec 5172 1 5173
subst 5164 4736 5124 5169 5174
= 5055 448
refl 5017
law 5177
subst 5176 100 4542 4610 5178
subst 5162 4735 5124 5175 5179
refl 5059
law 5181
subst 5161 5017 5124 5180 5182
subst 5123 5125 5108 5160 5183
refl 5060
law 5185
subst 5122 5059 5108 5184 5186
subst 5063 5109 5065 5121 5187
subst 5063 5065 5021 5107 5188
+ 4774 1845
+ 5049 1811
= 5190 5191
= 1 5055
subst 5193 5017 153 235 5178
subst 5192 153 5017 5194 235
subst 5058 5060 5021 5189 5195
+ 17 5069
+ 139 5197
= 1 5057
+ 17 4872
+ 139 5200
+ 4504 5201
+ 119 5049
+ 138 5203
+ 4774 5204
= 5205 1
+ 4504 5200
+ 139 5207
+ 4774 5203
+ 138 5209
= 5210 4631
= 5209 1
+ 17 5019
+ 119 5050
= 5214 120
refl 5213
law 5216
subst 5215 5019 5069 5096 5217
+ 4774 120
+ 119 4776
= 5219 5220
* 165 155
+ 5222 8
+ 5222 1
+ 5 5224
= 5223 5225
all 5226
spec 34 4504 235
spec 5227 17 5228
spec 5221 4872 5229
subst 5212 5213 5197 5218 5230
refl 5208
law 5232
subst 5211 5207 5197 5231 5233
+ 4774 4631
+ 138 4776
= 5235 5236
spec 5227 139 5228
spec 5237 5200 5238
subst 5206 5208 5198 5234 5239
= 5057 4776
= 5056 1
* 17 5124
* 119 5126
= 5244 1
+ 139 4872
+ 17 5246
spec 4681 4872 4687
* 17 817
+ 2128 5249
* 119 825
+ 4553 5251
= 5252 1
+ 17 5249
+ 119 5251
= 5255 120
= 5251 1
+ 67 4872
+ 4554 5049
+ 1 5049
= 5259 5260
refl 5258
law 5262
subst 5261 67 139 4562 5263
spec 4707 165 4708
subst 5257 5258 5246 5264 5265
refl 5254
law 5267
subst 5256 5249 5246 5266 5268
+ 1 5251
= 5252 5270
refl 5250
law 5272
subst 5271 2128 17 4568 5273
subst 5253 5254 5247 5269 5274
spec 4575 817 4582
subst 5245 5250 5247 5275 5276
subst 5245 5247 5201 5248 5277
= 5056 1845
refl 5053
law 5280
subst 5279 5017 5124 5180 5281
subst 5242 5243 5201 5278 5282
refl 5054
law 5284
subst 5241 5053 5201 5283 5285
subst 5058 5202 5198 5240 5286
subst 5199 5054 5198 5287 5285
+ 4525 5069
spec 4530 5069 4537
+ 4525 5019
+ 4527 5050
= 5292 4528
refl 5291
law 5294
subst 5293 5019 5069 5096 5295
= 5051 5100
refl 5020
law 5298
subst 5297 125 4525 4614 5299
subst 5052 5291 5289 5296 5300
subst 5052 5289 5198 5290 5301
subst 5052 5198 5054 5288 5302
subst 5052 5054 5021 5196 5303
mp 5022 5048 5304
intro 5305
= 448 165
subst 5307 5 100 4928 235
mp 5018 5306 5308
mp 136 235 5309
intro 5310
gen 5311
mp 103 4462 5312
intro 5313
dne 5314
intro 5315
= 165 1
= 165 195
+ 165 0
= 1 5319
add0 153
law 5321
refl 4945
law 5323
subst 5320 4945 153 5322 5324
subst 5318 0 1 4944 5325
subst 5317 4446 119 235 5326
mp 4475 235 5327
intro 5328
mp 99 5316 5329
mp 37 235 5330
intro 5331
gen 5332
mp 4449 235 5333
intro 5334
dne 5335
mp 145 235 5336
intro 5337
mp 4451 5016 5338
intro 5339
dne 5340
intro 5341
intro 5342
gen 5343
gen 5344
gen 5345
gen 5346
mp 151 4445 5347
intro 5348
imp 124 80
= 126 125
= 25 119
imp 5352 80
all 5353
imp 5354 80
imp 5023 4456
imp 4455 5356
= 4446 17
imp 5358 80
all 5359
imp 5360 80
= 4465 126
= 119 5
imp 5362 5363
imp 5361 5364
all 5365
spec 131 5 235
spec 5366 17 5367
spec 5357 1 5368
= 4446 5
imp 5370 80
all 5371
imp 5372 80
imp 5373 80
= 8 153
imp 5375 80
all 5376
imp 5377 80
imp 5374 5378
spec 113 17 235
spec 5379 5 5380
mp 5350 5381 235
mp 5355 5369 5382
= 1 4487
subst 5384 125 126 235 4612
mp 5351 5383 5385
subst 4922 5 17 5386 4924
mp 37 235 5387
intro 5388
imp 4472 136
imp 4450 5390
= 195 17
imp 5392 80
all 5393
imp 5394 80
imp 5395 5028
all 5396
spec 131 17 235
spec 5397 5 5398
spec 5391 1 5399
mp 124 5400 235
mp 127 5401 235
mp 37 235 5402
intro 5403
mp 5350 5389 5404
intro 5405
dne 5406
intro 5407
gen 5408
gen 5409
gen 5410
mp 135 5349 5411
intro 5412
* 1 6
= 5414 0
subst 4939 120 17 235 4953
intro 5416
+ 61 1
= 5418 0
+ 142 1
= 5420 0
imp 5421 98
spec 117 61 235
spec 5422 1 5423
+ 142 5
= 5425 1
* 5 89
= 1 5427
mulS 1 5
law 5429
refl 5414
law 5431
subst 5428 5414 5418 5430 5432
subst 5426 5414 0 235 5433
mp 5419 5424 5434
mp 98 5417 5435
intro 5436
+ 4487 5414
+ 4487 0
= 5438 5439
+ 1 5427
= 5441 4594
= 5427 0
imp 5442 5443
s 119
* 17 5445
+ 1 5446
= 5447 13
= 5446 5
imp 5448 5449
all 5450
spec 46 5414 235
spec 5451 0 5452
spec 5444 4487 5453
+ 5036 5427
= 5455 1
* 120 6
* 197 89
= 5458 1
* 17 6
* 119 89
= 5461 1
+ 5036 0
= 1 5463
add0 4487
law 5465
refl 5439
law 5467
subst 5464 5439 4487 5466 5468
= 1 5036
refl 4487
law 5471
subst 5470 4487 5460 235 5472
subst 5462 4487 5439 5469 5473
* 1 89
= 5458 5475
refl 5457
law 5477
subst 5476 120 17 235 5478
subst 5459 5460 5439 5474 5479
+ 61 4527
+ 1 5481
= 1 5458
* 4548 4544
+ 51 17
* 1319 5485
= 5486 1
+ 1 61
+ 5488 4527
+ 5 142
+ 5490 1
+ 5 5420
= 5491 5492
spec 22 61 3417
spec 5493 4527 5494
* 1 4544
+ 5496 4545
* 5 5485
* 153 5485
+ 5498 5499
= 5500 1
+ 5488 4545
+ 5490 5499
= 5503 5491
= 5499 1
+ 119 138
spec 4887 138 4888
* 153 17
+ 2480 5508
= 5509 1
+ 153 5508
= 5511 4446
spec 4810 5 4811
refl 4558
law 5514
subst 5512 4554 138 5513 5515
+ 1 5508
= 5509 5517
refl 4555
law 5519
subst 5518 4553 119 4830 5520
subst 5510 4558 5506 5516 5521
spec 4837 5 4838
subst 5505 4555 5506 5522 5523
subst 5505 5506 4527 5507 5524
refl 5502
law 5526
subst 5504 4545 4527 5525 5527
+ 1 5499
= 5500 5529
= 5498 1
+ 52 61
+ 1343 142
+ 1 142
= 5533 5534
refl 5532
law 5536
subst 5535 52 1 1356 5537
* 5 4542
+ 1343 56
= 5539 5540
spec 71 1 235
spec 70 51 5542
spec 5541 5 5543
subst 5531 5532 5488 5538 5544
refl 5497
law 5546
subst 5530 5496 5488 5545 5547
subst 5501 5502 5489 5528 5548
* 1319 1
+ 56 1811
= 5550 5551
spec 76 119 1365
spec 5552 4544 5553
subst 5487 5497 5489 5549 5554
subst 5487 5489 5482 5495 5555
* 4548 6
* 1319 89
= 5558 5550
= 89 1
= 25 42
spec 15 5 235
spec 5561 51 5562
+ 17 51
= 1 5564
= 5564 1
+ 17 0
s 5567
= 5568 100
add0 5
law 5570
refl 4597
law 5572
subst 5569 4596 5 5571 5573
addS 5 0
law 5575
subst 5566 4597 6 5574 5576
refl 4591
law 5578
subst 5565 4591 6 5577 5579
subst 5560 4591 4544 5563 5580
refl 5557
law 5582
subst 5559 6 4544 5581 5583
spec 4887 1 4888
subst 5476 120 4548 5585 5478
subst 5459 5557 5484 5584 5586
subst 5459 5484 5482 5556 5587
subst 5483 5457 5482 5588 5478
+ 4527 5488
+ 4466 153
+ 5591 5490
= 5592 1
+ 61 119
+ 1 5594
+ 138 5595
+ 142 153
+ 5 5597
+ 4466 5598
= 5599 1
+ 138 5594
+ 1 5601
+ 4466 5597
+ 5 5603
= 5604 8
+ 4466 5420
+ 142 4982
= 5606 5607
+ 4504 8
+ 5 4771
= 5609 5610
all 5611
spec 34 138 235
spec 5612 61 5613
spec 5608 119 5614
refl 5602
law 5616
subst 5605 5601 5481 5615 5617
+ 5 4982
= 4533 5619
spec 5612 1 5613
spec 5620 5594 5621
subst 5600 5602 5482 5618 5622
+ 119 5488
+ 138 5624
+ 153 5490
+ 4466 5626
= 5627 4982
= 5626 1
+ 119 61
+ 1 5630
+ 153 142
+ 5 5632
= 5633 8
spec 4887 61 4888
refl 5631
law 5636
subst 5634 5630 5594 5635 5637
spec 4793 1 4794
spec 4684 61 5639
subst 5629 5631 5595 5638 5640
refl 5625
law 5642
subst 5628 5624 5595 5641 5643
+ 5591 1
+ 4466 4446
= 5645 5646
+ 4504 5
+ 5648 1
= 5649 5609
all 5650
spec 23 138 235
spec 5651 119 5652
spec 5647 5488 5653
subst 5593 5625 5596 5644 5654
subst 5593 5596 5482 5623 5655
+ 4527 5414
+ 5591 5427
= 5658 5645
= 5427 1
= 5427 56
subst 5661 6 4544 5581 5432
subst 5660 5496 5488 5545 5662
refl 5657
law 5664
subst 5659 5414 5488 5663 5665
= 5455 5441
= 5036 1
= 5036 1811
subst 5669 6 4544 5581 5472
subst 5668 4545 4527 5525 5670
refl 5438
law 5672
subst 5667 4487 4527 5671 5673
subst 5456 5657 5590 5666 5674
subst 5456 5590 5482 5656 5675
subst 5456 5482 5457 5589 5676
subst 5456 5457 5439 5480 5677
mp 5440 5454 5678
mp 5415 5437 5679
mp 136 235 5680
intro 5681
gen 5682
mp 123 235 5683
intro 5684
dne 5685
intro 5686
intro 5687
gen 5688
gen 5689
gen 5690
mp 132 5413 5691
intro 5692
+ 5 100
= 5694 0
= 100 0
imp 5695 5696
imp 116 5697
all 5698
= 4594 0
= 0 0
imp 5700 5701
ind 116
refl 0
law 5704
intro 5705
mp 5702 5703 5706
= 9 0
nz 8
law 5709
s 18
= 5711 1
+ 17 6
= 1 5713
addS 5 1
law 5715
refl 5694
law 5717
subst 5714 5694 9 5716 5718
subst 5712 5694 0 235 5719
mp 5708 5710 5720
intro 5721
dne 5722
intro 5723
intro 5724
gen 5725
mp 5699 5707 5726
gen 5727
mp 118 5693 5728
intro 5729
= 90 5
imp 5731 80
all 5732
imp 5733 80
imp 5734 80
= 8 89
imp 5736 80
all 5737
imp 5738 80
imp 5735 5739
all 5740
imp 113 5741
all 5742
imp 83 80
imp 115 80
all 5745
imp 5746 80
imp 5744 5747
all 5748
ind 113
spec 83 1 235
mp 83 235 5751
intro 5752
dne 5753
intro 5754
gen 5755
mp 5749 5750 5756
= 25 5445
imp 5758 80
all 5759
imp 5760 80
s 153
= 8 5762
imp 5763 80
all 5764
imp 5765 80
= 8 119
imp 5767 80
all 5768
imp 5769 80
spec 96 1 235
spec 95 17 5771
= 120 5
imp 5773 80
all 5774
imp 5775 80
imp 5776 80
spec 5379 1 235
+ 5445 1
= 5779 17
imp 5780 80
all 5781
imp 5782 80
+ 5762 1
= 5784 5
imp 5785 80
all 5786
imp 5787 80
= 5784 6
imp 5789 80
all 5790
imp 5791 80
imp 5373 5792
spec 96 17 235
spec 5793 1 5794
mp 5776 5795 235
subst 5788 100 5 4925 5796
mp 5783 235 5797
intro 5798
mp 5777 5778 5799
mp 5770 5772 5800
subst 5766 100 5 4925 5801
mp 5761 235 5802
intro 5803
gen 5804
mp 103 4462 5805
intro 5806
dne 5807
mp 5739 235 5808
intro 5809
= 8 5445
imp 5811 80
all 5812
imp 5813 80
spec 83 6 235
subst 5814 0 1 4944 5815
mp 5739 235 5816
intro 5817
mp 99 5810 5818
intro 5819
dne 5820
intro 5821
gen 5822
intro 5823
gen 5824
mp 5743 5757 5825
mp 114 5730 5826
intro 5827
imp 5696 80
= 6 100
imp 5830 80
all 5831
imp 5832 80
imp 5829 5833
imp 105 5834
all 5835
imp 5701 80
= 0 100
imp 5838 80
all 5839
imp 5840 80
imp 5837 5841
ind 105
mp 5701 235 5705
intro 5844
dne 5845
intro 5846
mp 5842 5843 5847
= 100 100
spec 5831 1 235
mp 5849 5850 4927
intro 5851
intro 5852
intro 5853
gen 5854
mp 5836 5848 5855
mp 106 5828 5856
intro 5857
= 5779 89
imp 5859 80
all 5860
imp 5861 80
spec 5860 1 235
+ 5445 5
= 5864 100
= 1 1298
refl 25
law 5867
subst 5866 25 5 235 5868
subst 4922 5 25 5869 4924
= 5864 1
+ 51 42
s 25
s 1298
= 1 5874
= 5874 1
+ 42 51
+ 5 119
+ 5878 51
= 5879 1
+ 1 5485
+ 5 4542
+ 51 8
= 5882 5883
spec 34 1 235
spec 33 51 5885
spec 5884 17 5886
+ 1 5564
+ 119 51
+ 5 5889
= 5890 8
spec 4549 51 4550
refl 5888
law 5893
subst 5891 5564 5485 5892 5894
+ 5878 1
= 5896 831
spec 22 17 3417
spec 5897 51 5898
subst 5880 5888 5881 5895 5899
subst 5880 5881 5872 5887 5900
s 42
= 1 5879
+ 42 0
s 5904
+ 5878 0
s 5906
= 5907 100
add0 42
law 5909
refl 5905
law 5911
subst 5908 5904 42 5910 5912
addS 42 0
law 5914
subst 5880 5905 5902 5913 5915
refl 5877
law 5917
subst 5903 5877 5902 5916 5918
= 5874 100
spec 4549 1 4550
refl 5873
law 5922
subst 5920 25 42 5921 5923
subst 5876 5902 5877 5919 5924
subst 5876 5877 5872 5901 5925
subst 5875 5873 5872 5926 5923
+ 5485 1
+ 51 119
+ 5929 5
= 5930 1
+ 51 25
+ 51 1298
= 5933 4542
refl 5932
law 5935
subst 5934 25 42 5921 5936
+ 5929 1
+ 51 120
= 5938 5939
+ 4544 1
= 5941 5883
all 5942
spec 23 51 235
spec 5943 17 5944
spec 5940 1 5945
subst 5931 5932 5872 5937 5946
= 5864 13
= 5445 1
= 1 5889
= 5889 1
s 4947
= 5952 100
add0 17
law 5954
refl 5568
law 5956
subst 5953 5567 17 5955 5957
addS 17 0
law 5959
subst 5951 5568 89 5958 5960
refl 5564
law 5962
subst 5950 5564 89 5961 5963
subst 5949 5564 5485 5892 5964
refl 90
law 5966
subst 5948 89 5485 5965 5967
subst 5871 5928 5872 5947 5968
subst 5871 5872 5873 5927 5969
subst 5865 25 5 5870 5970
mp 91 5863 5971
intro 5972
mp 5862 235 5973
intro 5974
gen 5975
mp 87 235 5976
intro 5977
dne 5978
intro 5979
gen 5980
gen 5981
mp 97 5858 5982
intro 5983
spec 81 1 235
spec 3 1 235
mp 3 5985 5986
intro 5987
gen 5988
mp 84 5984 5989
intro 5990
+ 119 17
* 5992 5
= 5993 1
* 1 18
* 5 5992
= 5996 1
+ 139 61
+ 138 142
= 5999 1
+ 67 61
+ 4554 142
+ 4554 1
= 6002 6003
spec 63 1 235
spec 62 5 6005
refl 6001
law 6007
subst 6004 61 56 6006 6008
= 5999 5534
spec 62 17 6005
refl 5998
law 6012
subst 6010 139 67 6011 6013
subst 6000 6001 74 6009 6014
* 5 120
+ 138 56
= 6016 6017
spec 70 17 5542
spec 6018 5 6019
subst 5997 5998 74 6015 6020
* 5992 1
* 1 5992
= 6022 6023
spec 63 18 235
spec 6024 1 6025
subst 5994 5995 74 6021 6026
gen 6027
gen 6028
gen 6029
mp 78 5991 6030
intro 6031
* 17 5694
+ 66 125
= 6033 6034
imp 69 6035
all 6036
* 5 4594
* 5 0
+ 56 6039
= 6038 6040
ind 69
* 17 4596
= 6043 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 6047 6048
* 17 0
= 1 6050
mul0 5
law 6052
refl 6039
law 6054
subst 6051 6039 0 6053 6055
refl 6046
law 6057
subst 6049 0 6039 6056 6058
= 1 6047
add0 56
law 6061
subst 6060 6046 56 6062 6058
subst 6045 6046 6040 6059 6063
= 6043 67
refl 6038
law 6066
subst 6065 4594 1 4600 6067
subst 6044 56 6040 6064 6068
mp 6041 6042 6069
* 119 5713
= 6071 1
* 17 9
* 119 5711
= 6074 1
+ 65 17
* 119 18
+ 6077 119
= 6078 1
+ 68 17
* 119 17
+ 6081 4554
+ 6082 119
= 6083 1
+ 67 17
+ 66 6085
+ 4554 119
+ 6081 6087
+ 6081 1
= 6088 6089
mulS 17 1
law 6091
subst 5384 125 6085 6092 4612
refl 6086
law 6094
subst 6090 6085 125 6093 6095
+ 6082 1
+ 6081 6003
= 6097 6098
* 153 119
+ 6100 5
+ 6101 1
+ 6100 8
= 6102 6103
all 6104
spec 23 66 235
spec 6105 67 6106
spec 6099 17 6107
subst 6084 6086 6034 6096 6108
= 6078 4548
refl 6076
law 6111
subst 6110 65 68 235 6112
subst 6079 6080 6034 6109 6113
mulS 17 8
law 6115
subst 6075 6076 6034 6114 6116
= 6071 1845
refl 6033
law 6119
subst 6118 5694 9 5716 6120
subst 6072 6073 6034 6117 6121
intro 6122
gen 6123
mp 6037 6070 6124
gen 6125
gen 6126
mp 72 6032 6127
intro 6128
* 100 5
= 126 6130
imp 62 6131
all 6132
= 1323 48
ind 62
= 6039 1
* 0 5
= 1 6137
spec 49 1 235
refl 48
law 6140
subst 6138 48 0 6139 6141
mul0 1
law 6143
subst 6136 0 48 6142 6144
mp 6134 6135 6145
= 5460 1
+ 56 5
+ 66 17
= 6149 1
+ 61 5
* 6 17
= 1 6152
spec 59 1 235
spec 58 5 6154
refl 6130
law 6156
subst 6153 6130 6151 6155 6157
= 6149 42
refl 6148
law 6160
subst 6159 56 61 235 6161
subst 6150 6151 6130 6158 6162
mulS 5 1
law 6164
subst 6147 6148 6130 6163 6165
intro 6166
gen 6167
mp 6133 6146 6168
gen 6169
mp 64 6129 6170
intro 6171
* 6 100
+ 126 100
= 6173 6174
imp 58 6175
all 6176
* 100 0
+ 1323 0
= 6178 6179
ind 58
* 6 0
= 6182 1
= 0 1
+ 6039 0
= 1 6185
add0 1323
law 6187
refl 6179
law 6189
subst 6186 6179 1323 6188 6190
= 1 6039
refl 1323
law 6193
subst 6192 1323 0 6144 6194
subst 6184 1323 6179 6191 6195
mul0 100
law 6197
subst 6183 0 6179 6196 6198
mp 6180 6181 6199
* 89 6
= 6201 1
+ 55 6
* 89 5
+ 6204 89
= 6205 1
+ 57 6
+ 66 5
+ 6208 89
= 6209 1
+ 57 5
s 6211
+ 6208 17
s 6213
= 6214 1
+ 6148 1
s 6216
+ 6149 5
s 6218
= 6219 1
+ 6148 100
+ 6149 6
+ 1 6
= 6222 6223
= 1 5460
refl 126
law 6226
subst 6225 126 6148 6165 6227
refl 6221
law 6229
subst 6224 6148 126 6228 6230
= 1 6222
addS 6148 1
law 6233
subst 6232 6221 6217 6234 6230
subst 6220 6221 6174 6231 6235
= 6214 100
+ 6208 1
+ 6048 5
= 6238 6239
+ 6081 5
+ 6241 1
+ 6089 5
= 6242 6243
all 6244
spec 29 56 235
spec 6245 1 6246
spec 6240 5 6247
refl 6212
law 6249
subst 6237 6211 6216 6248 6250
subst 6215 6217 6174 6236 6251
addS 57 5
law 6253
subst 6210 6212 6174 6252 6254
+ 1 89
= 6205 6256
refl 6203
law 6258
subst 6257 55 57 235 6259
subst 6206 6207 6174 6255 6260
mulS 6 1
law 6262
subst 6202 6203 6174 6261 6263
intro 6264
gen 6265
mp 6177 6200 6266
gen 6267
mp 60 6172 6268
intro 6269
= 1343 1
+ 1323 1
+ 6039 5
= 6273 1
= 6273 13
refl 6272
law 6276
subst 6275 1323 0 6144 6277
subst 6274 2 1 5986 6278
mulS 1 0
law 6280
subst 6271 6272 1 6279 6281
gen 6282
mp 54 6270 6283
intro 6284
* 0 100
= 6286 0
imp 49 6287
all 6288
* 0 0
= 6290 0
ind 49
mul0 0
law 6293
mp 6291 6292 6294
* 0 6
= 6296 1
+ 48 0
+ 6137 0
= 6299 1
add0 48
law 6301
subst 6300 48 0 235 6302
mulS 0 1
law 6304
subst 6297 6298 0 6303 6305
intro 6306
gen 6307
mp 6289 6295 6308
mp 50 6285 6309
intro 6310
= 120 25
imp 6312 136
= 4446 8
imp 6314 5027
all 6315
spec 40 17 235
spec 6316 5 6317
spec 6313 1 6318
= 1298 1
= 5878 1
spec 14 5 4589
subst 6321 13 8 6322 235
subst 6320 42 8 6323 5921
mp 36 6319 6324
intro 6325
gen 6326
gen 6327
gen 6328
mp 47 6311 6329
intro 6330
+ 17 100
= 6332 5694
imp 6333 37
imp 38 6334
all 6335
= 4596 4594
imp 6337 145
ind 38
= 17 1
= 5567 1
subst 6341 4594 1 4600 235
= 1 5567
refl 4596
law 6344
subst 6343 4596 5 5571 6345
subst 6340 4596 1 6342 6346
intro 6347
mp 6338 6339 6348
= 5873 9
inj 25 8
law 6351
+ 119 6
= 6353 1
subst 6354 5694 9 5716 235
= 1 6353
addS 17 1
law 6357
refl 6332
law 6359
subst 6356 6332 5873 6358 6360
subst 5876 6332 9 6355 6361
mp 6350 6352 6362
mp 36 235 6363
intro 6364
intro 6365
gen 6366
mp 6336 6349 6367
gen 6368
gen 6369
mp 41 6331 6370
intro 6371
+ 119 18
= 6373 1
+ 5992 5
= 6375 1
+ 5 17
+ 6377 1
+ 17 119
+ 6379 1
+ 17 120
= 6380 6381
spec 1301 17 1302
spec 6382 1 6383
= 6375 13
spec 4549 5 4550
refl 19
law 6387
subst 6385 18 6377 6386 6388
subst 6376 6378 31 6384 6389
= 1 6375
+ 5992 1
+ 119 25
= 6392 6393
+ 197 1
= 6395 4682
all 6396
spec 23 17 235
spec 6397 5 6398
spec 6394 1 6399
subst 6391 19 20 6400 6388
subst 6374 19 31 6390 6401
gen 6402
gen 6403
gen 6404
mp 35 6372 6405
intro 6406
+ 17 13
+ 1298 17
= 1 6409
spec 6397 1 6398
spec 1300 5 6411
refl 26
law 6413
subst 6410 26 6408 6412 6414
= 6373 120
spec 5561 1 5562
refl 20
law 6418
subst 6416 8 13 6417 6419
subst 6374 6408 26 6415 6420
subst 6376 20 26 6421 6400
gen 6422
gen 6423
gen 6424
mp 30 6407 6425
intro 6426
+ 18 100
+ 17 5694
= 6428 6429
imp 21 6430
all 6431
+ 8 0
+ 5 4594
= 6433 6434
ind 21
+ 18 0
= 6437 1
= 18 25
= 1 4596
refl 4594
law 6441
subst 6440 4594 1 4600 6442
refl 8
law 6444
subst 6439 1 4594 6443 6445
add0 8
law 6447
subst 6438 8 6434 6446 6448
mp 6435 6436 6449
+ 5992 6
= 6451 1
s 19
s 6375
= 6454 1
s 20
s 6373
= 6457 1
+ 17 9
+ 119 5711
= 6460 120
refl 6459
law 6462
subst 6461 9 5694 5719 6463
= 1 6460
addS 17 8
law 6466
subst 6465 6459 6456 6467 6463
subst 6458 6459 6429 6464 6468
= 6454 100
refl 6453
law 6471
subst 6470 19 20 235 6472
subst 6455 6456 6429 6469 6473
addS 18 1
law 6475
subst 6452 6453 6429 6474 6476
intro 6477
gen 6478
mp 6432 6450 6479
gen 6480
gen 6481
mp 24 6427 6482
intro 6483
+ 100 5
= 5694 6485
imp 14 6486
all 6487
= 4594 2
ind 14
= 4596 1
+ 0 5
= 1 6492
refl 2
law 6494
subst 6493 2 1 5986 6495
subst 6491 1 2 6496 4600
mp 6489 6490 6497
= 5713 1
s 13
+ 6 17
= 1 6501
spec 11 1 235
spec 10 5 6503
refl 6485
law 6505
subst 6502 6485 6500 6504 6506
= 5711 100
refl 9
law 6509
subst 6508 8 13 235 6510
subst 5712 6500 6485 6507 6511
subst 6499 9 6485 6512 5716
intro 6513
gen 6514
mp 6488 6498 6515
gen 6516
mp 16 6484 6517
intro 6518
+ 6 100
s 5694
= 6520 6521
imp 10 6522
all 6523
+ 100 0
= 6525 4595
ind 10
+ 6 0
= 6528 1
subst 5830 1 4594 6443 4927
add0 100
law 6531
subst 6529 100 4595 6530 6532
mp 6526 6527 6533
+ 89 6
= 6535 1
s 7
+ 89 5
s 6538
= 6539 1
s 9
s 5711
= 6542 100
refl 6541
law 6544
subst 6543 9 5694 5719 6545
= 6539 100
refl 6537
law 6548
subst 6547 7 9 235 6549
subst 6540 6541 6521 6546 6550
addS 6 1
law 6552
subst 6536 6537 6521 6551 6553
intro 6554
gen 6555
mp 6524 6534 6556
gen 6557
mp 12 6519 6558
intro 6559
+ 0 100
= 6561 100
imp 3 6562
all 6563
+ 0 0
= 6565 0
ind 3
add0 0
law 6568
mp 6566 6567 6569
+ 0 6
= 6571 1
s 2
s 6492
= 6574 100
refl 6573
law 6576
subst 6575 2 1 235 6577
addS 0 1
law 6579
subst 6572 6573 100 6578 6580
intro 6581
gen 6582
mp 6564 6570 6583
mp 4 6560 6584"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n2 + (n9 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n8 + ((n0 * n6) + (n1 * n7))))) → (((n4 + (n13 + ((n1 * n10) + (n0 * n11)))) = (n5 + (n12 + ((n0 * n10) + (n1 * n11))))) → (((n6 + n11) = (n7 + n10)) → (((n8 + n13) = (n9 + n12)) → ((n2 + n5) = (n3 + n4)))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n2 + (n9 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n8 + ((n0 * n6) + (n1 * n7))))) → (((n4 + (n13 + ((n1 * n10) + (n0 * n11)))) = (n5 + (n12 + ((n0 * n10) + (n1 * n11))))) → (((n6 + n11) = (n7 + n10)) → (((n8 + n13) = (n9 + n12)) → ((n2 + n5) = (n3 + n4)))))))))))))))))))) :=
  exportedNegative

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
