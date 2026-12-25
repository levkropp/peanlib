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
v n0
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
* 9 1
= 10 3
imp 11 5
all 12
imp 13 5
v n6
* 15 1
= 16 3
imp 17 5
all 18
imp 19 5
v n2
* 21 1
= 22 3
imp 23 5
all 24
imp 25 5
imp 8 26
imp 20 27
all 28
imp 29 5
imp 14 30
imp 31 5
imp 32 5
imp 8 33
imp 34 5
* 15 3
+ 9 36
v n3
+ 38 16
= 37 39
imp 40 5
all 41
imp 42 5
imp 43 5
all 44
imp 45 5
* 0 3
+ 9 47
+ 38 2
= 48 49
imp 50 5
all 51
imp 52 5
imp 53 5
all 54
imp 55 5
imp 56 5
imp 46 57
imp 58 5
* 21 3
+ 9 60
+ 38 22
= 61 62
imp 63 5
all 64
imp 65 5
imp 66 5
all 67
imp 68 5
imp 59 69
imp 69 59
imp 71 5
imp 70 72
imp 73 5
imp 35 74
all 75
all 76
all 77
all 78
all 79"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 52 0
bot
imp 81 82
all 83
imp 84 82
all 85
= 8 5
imp 87 82
all 88
imp 89 82
all 90
= 2 5
imp 92 82
all 93
imp 94 82
all 95
= 5 1
= 25 5
imp 98 82
all 99
imp 100 82
imp 97 101
all 102
all 103
v n3
+ 105 1
= 106 17
imp 107 82
all 108
imp 109 82
= 106 5
imp 111 82
all 112
imp 113 82
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 1
= 121 105
imp 122 82
all 123
imp 124 82
* 120 17
+ 126 1
* 105 5
= 127 128
imp 129 82
all 130
imp 131 82
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
+ 105 5
+ 139 1
= 140 18
imp 141 82
all 142
imp 143 82
imp 144 110
all 145
all 146
all 147
s 17
+ 149 1
= 150 6
imp 151 82
all 152
imp 153 82
imp 101 154
all 155
all 156
= 7 5
imp 158 82
all 159
imp 160 82
imp 161 82
all 162
= 1 0
imp 164 82
s 1
= 5 166
imp 167 82
all 168
imp 169 82
imp 165 170
all 171
imp 101 82
= 8 17
imp 174 82
all 175
imp 176 82
imp 173 177
all 178
all 179
imp 97 82
= 150 5
imp 182 82
all 183
imp 184 82
imp 181 185
imp 101 186
all 187
all 188
imp 177 97
imp 101 190
all 191
all 192
* 120 5
+ 105 194
* 120 1
+ 17 196
= 195 197
imp 198 82
all 199
imp 200 82
imp 201 82
all 202
imp 203 82
+ 17 194
+ 105 196
= 205 206
imp 207 82
all 208
imp 209 82
imp 210 82
all 211
imp 212 82
imp 204 213
all 214
all 215
all 216
= 8 0
imp 218 82
all 219
imp 220 82
imp 221 164
all 222
* 105 1
= 224 17
imp 225 82
all 226
imp 227 82
= 224 18
imp 229 82
all 230
imp 231 82
= 224 5
imp 233 82
all 234
imp 235 82
imp 232 236
imp 228 237
all 238
all 239
all 240
imp 232 228
imp 236 242
all 243
all 244
all 245
+ 17 128
+ 0 224
= 247 248
imp 249 82
all 250
imp 251 82
imp 252 82
all 253
imp 254 82
= 63 5
imp 256 82
all 257
imp 258 82
imp 255 259
all 260
all 261
+ 17 120
v n5
* 264 5
+ 263 265
+ 17 105
* 264 1
+ 267 268
= 266 269
imp 270 82
all 271
imp 272 82
imp 273 82
all 274
imp 275 82
+ 120 265
+ 105 268
= 277 278
imp 279 82
all 280
imp 281 82
imp 282 82
all 283
imp 284 82
imp 276 285
all 286
all 287
all 288
all 289
imp 285 276
all 291
all 292
all 293
all 294
imp 259 255
all 296
all 297
+ 105 17
+ 299 196
= 195 300
imp 301 82
all 302
imp 303 82
imp 304 82
all 305
imp 306 82
imp 307 236
imp 236 307
imp 309 82
imp 308 310
imp 311 82
all 312
all 313
all 314
= 196 5
imp 316 82
all 317
imp 318 82
imp 285 319
imp 319 285
imp 321 82
imp 320 322
imp 323 82
imp 98 324
all 325
all 326
all 327
all 328
v n6
* 330 5
+ 120 331
* 330 1
+ 105 333
= 332 334
imp 335 82
all 336
imp 337 82
imp 338 82
all 339
imp 340 82
= 268 5
imp 342 82
all 343
imp 344 82
= 333 5
imp 346 82
all 347
imp 348 82
imp 345 259
imp 349 350
all 351
imp 352 82
imp 319 353
imp 354 82
imp 355 82
imp 345 356
imp 357 82
+ 120 62
+ 105 63
= 359 360
imp 361 82
all 362
imp 363 82
imp 364 82
all 365
imp 366 82
imp 358 367
imp 285 368
imp 341 369
all 370
all 371
all 372
all 373
all 374
= 196 105
imp 376 82
all 377
imp 378 82
+ 105 265
+ 17 268
= 380 381
imp 382 82
all 383
imp 384 82
imp 385 82
all 386
imp 387 82
imp 204 388
imp 379 389
all 390
all 391
all 392
all 393
imp 285 82
imp 341 395
imp 396 82
imp 367 397
imp 397 367
hyp
v n7
* 401 5
+ 264 402
* 401 1
+ 120 404
= 403 405
imp 406 82
all 407
imp 408 82
imp 409 82
all 410
imp 411 82
+ 264 331
+ 120 333
= 413 414
imp 415 82
all 416
imp 417 82
imp 418 82
all 419
imp 420 82
= 404 5
imp 422 82
all 423
imp 424 82
imp 349 259
imp 425 426
all 427
imp 428 82
imp 345 429
imp 430 82
imp 431 82
imp 349 432
imp 433 82
+ 264 62
+ 120 63
= 435 436
imp 437 82
all 438
imp 439 82
imp 440 82
all 441
imp 442 82
imp 434 443
imp 421 444
imp 412 445
v n8
* 447 5
+ 330 448
* 447 1
+ 105 450
= 449 451
imp 452 82
all 453
imp 454 82
imp 455 82
all 456
imp 457 82
+ 330 402
+ 105 404
= 459 460
imp 461 82
all 462
imp 463 82
imp 464 82
all 465
imp 466 82
= 450 5
imp 468 82
all 469
imp 470 82
imp 425 259
imp 471 472
all 473
imp 474 82
imp 349 475
imp 476 82
imp 477 82
imp 425 478
imp 479 82
+ 330 62
= 481 360
imp 482 82
all 483
imp 484 82
imp 485 82
all 486
imp 487 82
imp 480 488
imp 467 489
imp 458 490
all 491
v n9
* 493 5
+ 120 494
* 493 1
+ 105 496
= 495 497
imp 498 82
all 499
imp 500 82
imp 501 82
all 502
imp 503 82
+ 120 448
= 505 451
imp 506 82
all 507
imp 508 82
imp 509 82
all 510
imp 511 82
= 496 5
imp 513 82
all 514
imp 515 82
imp 471 259
imp 516 517
all 518
imp 519 82
imp 425 520
imp 521 82
imp 522 82
imp 471 523
imp 524 82
imp 525 367
imp 512 526
imp 504 527
all 528
all 529
v n10
* 531 5
+ 120 532
* 531 1
+ 105 534
= 533 535
imp 536 82
all 537
imp 538 82
imp 539 82
all 540
imp 541 82
= 534 5
imp 543 82
all 544
imp 545 82
imp 546 350
all 547
imp 548 82
imp 319 549
imp 550 82
imp 551 82
imp 516 552
imp 553 82
imp 554 367
imp 285 555
imp 542 556
all 557
all 558
all 559
spec 374 120 400
spec 560 105 561
spec 530 17 562
spec 492 5 563
spec 446 1 564
mp 341 400 400
intro 566
intro 567
mp 396 400 568
intro 569
dne 570
mp 341 565 571
mp 285 400 400
intro 573
intro 574
mp 396 400 575
intro 576
dne 577
mp 285 572 578
mp 358 579 400
intro 580
mp 399 400 581
= 333 17
imp 583 82
all 584
imp 585 82
+ 264 128
+ 17 224
= 587 588
imp 589 82
all 590
imp 591 82
imp 592 82
all 593
imp 594 82
+ 17 404
= 403 596
imp 597 82
all 598
imp 599 82
imp 600 82
all 601
imp 602 82
imp 595 603
imp 586 604
= 404 105
imp 606 82
all 607
imp 608 82
+ 105 448
+ 17 450
= 610 611
imp 612 82
all 613
imp 614 82
imp 615 82
all 616
imp 617 82
imp 204 618
imp 609 619
all 620
= 450 105
imp 622 82
all 623
imp 624 82
+ 105 494
+ 17 496
= 626 627
imp 628 82
all 629
imp 630 82
imp 631 82
all 632
imp 633 82
imp 204 634
imp 625 635
all 636
all 637
spec 393 120 400
spec 638 1 639
spec 621 17 640
spec 605 5 641
mp 345 400 400
intro 643
intro 644
mp 357 400 645
intro 646
dne 647
mp 345 642 648
mp 367 649 400
mp 341 400 650
= 268 17
imp 652 82
all 653
imp 654 82
+ 17 333
= 413 656
imp 657 82
all 658
imp 659 82
imp 660 82
all 661
imp 662 82
imp 595 663
imp 655 664
= 333 105
imp 666 82
all 667
imp 668 82
+ 105 402
= 670 596
imp 671 82
all 672
imp 673 82
imp 674 82
all 675
imp 676 82
imp 204 677
imp 669 678
all 679
all 621
spec 393 105 400
spec 681 1 682
spec 680 17 683
spec 665 5 684
mp 355 400 400
intro 686
intro 687
mp 357 400 688
intro 689
dne 690
mp 319 400 400
intro 692
intro 693
mp 354 691 694
intro 695
dne 696
mp 319 685 697
mp 367 698 400
mp 285 651 699
intro 700
intro 701
mp 398 582 702
intro 703
intro 704
gen 705
gen 706
gen 707
gen 708
gen 709
intro 710
+ 264 450
= 449 712
imp 713 82
all 714
imp 715 82
imp 716 82
all 717
imp 718 82
* 105 17
* 401 720
+ 264 721
= 722 405
imp 723 82
all 724
imp 725 82
spec 717 62 400
* 330 62
+ 120 728
* 330 63
+ 105 730
= 729 731
spec 724 63 400
= 722 1
* 330 17
* 735 5
+ 120 736
* 401 105
* 738 17
+ 264 739
= 740 1
+ 264 735
= 742 1
= 332 1
* 735 1
+ 105 745
* 738 5
+ 120 747
= 748 1
* 17 330
* 1 750
+ 751 105
* 401 128
+ 120 753
= 1 754
= 754 1
+ 105 751
+ 1 120
= 121 758
spec 15 105 400
spec 759 751 760
= 754 121
= 753 1
* 1 17
* 330 764
* 5 105
* 401 766
= 767 1
* 1 735
* 5 738
= 770 52
* 1 401
= 404 772
spec 59 330 400
spec 773 17 774
refl 769
law 776
subst 771 735 750 775 777
* 1 330
* 779 17
* 5 401
* 781 1
* 5 404
= 782 783
spec 79 1 400
spec 78 330 785
spec 784 17 786
* 333 17
* 402 105
* 1 105
= 789 790
spec 773 1 774
refl 788
law 793
subst 791 333 779 792 794
= 1 789
* 402 1
* 401 52
= 797 798
* 448 1
* 447 52
= 800 801
all 802
spec 79 330 400
spec 803 1 804
spec 799 17 805
subst 796 788 765 806 794
subst 768 788 780 795 807
subst 768 780 769 787 808
subst 768 769 751 778 809
= 753 404
= 224 790
spec 59 17 400
spec 812 1 813
refl 730
law 815
subst 811 63 764 814 816
subst 763 765 751 810 817
refl 731
law 819
subst 762 730 751 818 820
subst 756 757 752 761 821
subst 755 731 752 822 820
= 748 121
= 747 1
* 750 1
* 105 401
* 827 5
= 828 1
* 17 779
* 105 781
= 831 1
* 764 330
* 766 1
* 5 224
= 834 835
spec 78 17 785
spec 836 330 837
* 63 330
* 128 401
= 840 772
refl 839
law 842
subst 841 63 764 814 843
= 1 840
* 128 1
* 105 52
= 846 847
* 194 1
* 120 52
= 849 850
all 851
spec 79 17 400
spec 852 1 853
spec 848 330 854
subst 845 839 830 855 843
subst 832 839 833 844 856
subst 832 833 751 838 857
* 17 333
* 105 402
= 860 224
refl 859
law 862
subst 861 333 779 792 863
* 827 1
* 105 404
= 865 866
spec 852 330 853
spec 867 1 868
subst 829 859 830 864 869
subst 829 830 751 858 870
= 747 57
refl 745
law 873
subst 872 735 750 775 874
subst 825 826 751 871 875
refl 746
law 877
subst 824 745 751 876 878
subst 749 757 752 761 879
subst 749 752 731 823 880
+ 120 57
= 332 882
= 1 738
refl 735
law 885
subst 884 735 264 400 886
refl 278
law 888
subst 883 264 735 887 889
subst 744 746 731 881 890
subst 743 278 731 891 400
+ 264 764
= 740 893
refl 737
law 895
subst 894 735 264 400 896
subst 741 277 731 892 897
* 5 750
+ 899 120
= 1 740
+ 120 899
+ 264 1
+ 1 264
= 903 904
spec 15 120 400
spec 905 899 906
= 740 903
= 739 1
* 750 5
* 827 17
= 911 1
* 5 330
* 17 913
* 17 401
* 105 915
= 916 1
* 5 17
* 918 330
* 17 105
* 920 1
* 17 224
= 921 922
all 848
spec 79 5 400
spec 924 17 925
spec 923 330 926
* 62 330
* 720 401
= 929 772
spec 812 5 813
refl 928
law 932
subst 930 62 918 931 933
= 1 929
* 720 1
* 105 63
= 936 937
spec 852 5 853
spec 938 330 939
subst 935 928 914 940 933
subst 917 928 919 934 941
subst 917 919 899 927 942
* 17 331
* 401 17
* 105 945
= 946 224
spec 773 5 774
refl 944
law 949
subst 947 331 913 948 950
spec 867 5 868
subst 912 944 914 951 952
subst 912 914 899 943 953
= 739 764
refl 736
law 956
subst 955 735 750 775 957
subst 909 910 899 954 958
subst 908 736 899 959 896
subst 741 902 900 907 960
subst 901 737 900 961 896
= 722 903
= 721 1
* 330 918
* 401 920
= 966 1
* 5 735
* 17 738
= 969 63
refl 968
law 971
subst 970 735 750 775 972
* 913 17
* 915 1
* 17 404
= 975 976
spec 924 330 925
spec 977 17 978
* 331 17
* 945 105
= 981 790
refl 980
law 983
subst 982 331 913 948 984
= 1 981
* 945 1
* 401 63
= 987 988
spec 803 5 804
spec 989 17 990
subst 986 980 965 991 984
subst 967 980 974 985 992
subst 967 974 968 979 993
subst 967 968 899 973 994
= 721 404
refl 728
law 997
subst 996 62 918 931 998
subst 964 965 899 995 999
refl 729
law 1001
subst 963 728 899 1000 1002
subst 734 902 900 907 1003
subst 734 900 737 962 1004
subst 734 737 731 898 1005
mp 732 733 1006
intro 1007
mp 726 727 1008
intro 1009
mp 719 400 1010
intro 1011
gen 1012
mp 281 400 1013
intro 1014
dne 1015
mp 412 400 1016
intro 1017
gen 1018
mp 284 400 1019
intro 1020
dne 1021
mp 341 400 1022
intro 1023
gen 1024
mp 378 400 1025
intro 1026
dne 1027
intro 1028
intro 1029
gen 1030
gen 1031
gen 1032
gen 1033
mp 394 711 1034
intro 1035
imp 110 82
+ 105 62
= 1038 436
imp 1039 82
all 1040
imp 1041 82
imp 1042 82
all 1043
imp 1044 82
+ 120 128
= 1046 588
imp 1047 82
all 1048
imp 1049 82
imp 1050 82
all 1051
imp 1052 82
+ 120 224
= 247 1054
imp 1055 82
all 1056
imp 1057 82
imp 1058 82
all 1059
imp 1060 82
imp 1053 1061
spec 216 1 400
spec 215 5 1063
spec 1062 17 1064
= 25 105
imp 1066 82
all 1067
= 121 5
imp 1069 82
all 1070
imp 1071 82
imp 1072 82
= 8 120
imp 1074 82
all 1075
imp 1076 82
imp 1073 1077
spec 179 17 400
spec 1078 5 1079
mp 1037 1080 400
+ 264 224
= 1046 1082
imp 1083 82
all 1084
imp 1085 82
imp 1086 82
all 1087
imp 1088 82
imp 1089 259
imp 259 1089
imp 1091 82
imp 1090 1092
= 106 120
+ 264 194
+ 330 196
= 1095 1096
imp 1097 82
all 1098
imp 1099 82
imp 1100 82
all 1101
imp 1102 82
imp 1103 236
imp 236 1103
imp 1105 82
imp 1104 1106
imp 1107 82
imp 1094 1108
+ 330 265
= 1110 278
imp 1111 82
all 1112
imp 1113 82
imp 1114 82
all 1115
imp 1116 82
imp 1117 319
imp 319 1117
imp 1119 82
imp 1118 1120
imp 1121 82
imp 1069 1122
all 1123
imp 341 345
imp 345 341
imp 1126 82
imp 1125 1127
imp 1128 82
imp 98 1129
all 1130
all 1131
spec 328 5 400
spec 1132 17 1133
spec 1124 105 1134
spec 1109 1 1135
mp 1066 1136 400
mp 1091 400 400
intro 1138
intro 1139
mp 1093 1137 1140
intro 1141
dne 1142
imp 349 236
imp 425 1144
all 1145
imp 1146 82
imp 655 1147
imp 1148 82
imp 1149 82
imp 586 1150
mp 1149 400 400
intro 1152
intro 1153
mp 1151 400 1154
intro 1155
dne 1156
mp 1146 400 400
intro 1158
intro 1159
mp 1148 1157 1160
intro 1161
dne 1162
spec 1145 1 1163
+ 120 402
+ 264 404
= 1165 1166
imp 1167 82
all 1168
imp 1169 82
imp 1170 82
all 1171
imp 1172 82
imp 1173 349
imp 349 1173
imp 1175 82
imp 1174 1176
+ 264 448
+ 330 450
= 1178 1179
imp 1180 82
all 1181
imp 1182 82
imp 1183 82
all 1184
imp 1185 82
imp 1186 425
imp 425 1186
imp 1188 82
imp 1187 1189
imp 1190 82
imp 1094 1191
+ 330 494
= 1193 497
imp 1194 82
all 1195
imp 1196 82
imp 1197 82
all 1198
imp 1199 82
imp 1200 471
imp 471 1200
imp 1202 82
imp 1201 1203
imp 1204 82
imp 1069 1205
all 1206
imp 542 516
imp 516 542
imp 1209 82
imp 1208 1210
imp 1211 82
imp 98 1212
all 1213
all 1214
spec 328 264 400
spec 1215 17 1216
spec 1207 105 1217
spec 1192 1 1218
mp 1066 1219 400
mp 1174 400 400
intro 1221
intro 1222
mp 1177 1220 1223
intro 1224
dne 1225
= 449 611
imp 1227 82
all 1228
imp 1229 82
imp 1230 82
all 1231
imp 1232 82
+ 17 448
= 1234 1179
imp 1235 82
all 1236
imp 1237 82
imp 1238 82
all 1239
imp 1240 82
imp 1233 1241
+ 17 494
= 1243 497
imp 1244 82
all 1245
imp 1246 82
imp 1247 82
all 1248
imp 1249 82
imp 634 1250
all 1251
spec 216 264 400
spec 1252 105 1253
spec 1242 17 1254
mp 412 1255 400
mp 1173 1226 1256
mp 349 1164 1257
+ 264 333
= 332 1259
imp 1260 82
all 1261
imp 1262 82
imp 1263 82
all 1264
imp 1265 82
imp 1266 345
imp 345 1266
imp 1268 82
imp 1267 1269
+ 330 404
= 403 1271
imp 1272 82
all 1273
imp 1274 82
imp 1275 82
all 1276
imp 1277 82
imp 1278 349
imp 349 1278
imp 1280 82
imp 1279 1281
imp 1282 82
imp 1094 1283
imp 458 425
imp 425 458
imp 1286 82
imp 1285 1287
imp 1288 82
imp 1069 1289
all 1290
imp 504 471
imp 471 504
imp 1293 82
imp 1292 1294
imp 1295 82
imp 98 1296
all 1297
all 1298
spec 328 120 400
spec 1299 17 1300
spec 1291 105 1301
spec 1284 1 1302
mp 1066 1303 400
mp 1267 400 400
intro 1305
intro 1306
mp 1270 1304 1307
intro 1308
dne 1309
= 459 596
imp 1311 82
all 1312
imp 1313 82
imp 1314 82
all 1315
imp 1316 82
+ 17 402
= 1318 1271
imp 1319 82
all 1320
imp 1321 82
imp 1322 82
all 1323
imp 1324 82
imp 1317 1325
= 1234 451
imp 1327 82
all 1328
imp 1329 82
imp 1330 82
all 1331
imp 1332 82
imp 618 1333
all 1334
spec 216 120 400
spec 1335 105 1336
spec 1326 17 1337
mp 421 1338 400
mp 1266 1310 1339
mp 345 1258 1340
mp 259 1143 1341
mp 1089 400 1342
intro 1343
gen 1344
mp 1068 1081 1345
intro 1346
dne 1347
mp 1045 1065 1348
mp 367 400 1349
intro 1350
= 587 1054
imp 1352 82
all 1353
imp 1354 82
imp 1355 82
all 1356
imp 1357 82
imp 1358 259
imp 259 1358
imp 1360 82
imp 1359 1361
+ 330 194
+ 264 196
= 1363 1364
imp 1365 82
all 1366
imp 1367 82
imp 1368 82
all 1369
imp 1370 82
imp 1371 236
imp 236 1371
imp 1373 82
imp 1372 1374
imp 1375 82
imp 122 1376
= 903 5
+ 401 265
= 1379 278
imp 1380 82
all 1381
imp 1382 82
imp 1383 82
all 1384
imp 1385 82
imp 1386 319
imp 319 1386
imp 1388 82
imp 1387 1389
imp 1390 82
imp 1378 1391
all 1392
spec 1132 105 1133
spec 1393 17 1394
spec 1377 1 1395
mp 107 1396 400
mp 1360 400 400
intro 1398
intro 1399
mp 1362 1397 1400
intro 1401
dne 1402
imp 412 349
imp 349 412
imp 1405 82
imp 1404 1406
imp 719 425
imp 425 719
imp 1409 82
imp 1408 1410
imp 1411 82
imp 122 1412
+ 401 494
= 1414 497
imp 1415 82
all 1416
imp 1417 82
imp 1418 82
all 1419
imp 1420 82
imp 1421 471
imp 471 1421
imp 1423 82
imp 1422 1424
imp 1425 82
imp 1378 1426
all 1427
spec 1215 105 1216
spec 1428 17 1429
spec 1413 1 1430
mp 107 1431 400
mp 1404 400 400
intro 1433
intro 1434
mp 1407 1432 1435
intro 1436
dne 1437
mp 412 1438 400
mp 349 1164 1439
imp 421 345
imp 345 421
imp 1442 82
imp 1441 1443
= 459 1166
imp 1445 82
all 1446
imp 1447 82
imp 1448 82
all 1449
imp 1450 82
imp 1451 349
imp 349 1451
imp 1453 82
imp 1452 1454
imp 1455 82
imp 122 1456
+ 401 448
= 1458 451
imp 1459 82
all 1460
imp 1461 82
imp 1462 82
all 1463
imp 1464 82
imp 1465 425
imp 425 1465
imp 1467 82
imp 1466 1468
imp 1469 82
imp 1378 1470
all 1471
spec 1299 105 1300
spec 1472 17 1473
spec 1457 1 1474
mp 107 1475 400
mp 1441 400 400
intro 1477
intro 1478
mp 1444 1476 1479
intro 1480
dne 1481
mp 421 1482 400
mp 345 1440 1483
mp 259 1403 1484
mp 1358 400 1485
intro 1486
gen 1487
mp 109 400 1488
intro 1489
dne 1490
mp 367 400 1491
intro 1492
mp 1037 1351 1493
intro 1494
dne 1495
intro 1496
intro 1497
intro 1498
gen 1499
gen 1500
gen 1501
gen 1502
gen 1503
mp 375 1036 1504
intro 1505
+ 120 17
+ 1507 268
= 277 1508
imp 1509 82
all 1510
imp 1511 82
imp 1512 82
all 1513
imp 1514 82
imp 1515 319
imp 319 1515
imp 1517 82
imp 1516 1518
+ 264 17
+ 1520 333
= 413 1521
imp 1522 82
all 1523
imp 1524 82
imp 1525 82
all 1526
imp 1527 82
imp 1528 345
imp 345 1528
imp 1530 82
imp 1529 1531
imp 1532 82
+ 299 404
= 670 1534
imp 1535 82
all 1536
imp 1537 82
imp 1538 82
all 1539
imp 1540 82
imp 1541 349
imp 349 1541
imp 1543 82
imp 1542 1544
imp 1545 82
all 1546
spec 314 105 400
spec 1547 17 1548
spec 1533 1 1549
mp 1516 400 400
intro 1551
intro 1552
mp 1519 1550 1553
intro 1554
dne 1555
= 1 139
refl 25
law 1558
subst 1557 25 5 400 1559
subst 663 5 25 1560 400
mp 1515 1556 1561
intro 1562
mp 320 400 1563
mp 1517 400 400
intro 1565
intro 1566
mp 1519 1550 1567
intro 1568
dne 1569
mp 319 1570 400
subst 663 25 5 400 1571
intro 1572
mp 321 1564 1573
intro 1574
intro 1575
gen 1576
gen 1577
gen 1578
gen 1579
mp 329 1506 1580
intro 1581
+ 0 196
= 205 1583
imp 1584 82
all 1585
imp 1586 82
imp 1587 82
all 1588
imp 1589 82
+ 17 265
+ 0 268
= 1591 1592
imp 1593 82
all 1594
imp 1595 82
imp 1596 82
all 1597
imp 1598 82
imp 1599 319
spec 261 17 400
spec 1600 1 1601
+ 299 194
+ 105 0
+ 1604 196
= 1603 1605
imp 1606 82
all 1607
imp 1608 82
imp 1609 82
all 1610
imp 1611 82
+ 267 265
+ 17 0
+ 1614 268
= 1613 1615
imp 1616 82
all 1617
imp 1618 82
imp 1619 82
all 1620
imp 1621 82
= 380 1592
imp 1623 82
all 1624
imp 1625 82
imp 1626 82
all 1627
imp 1628 82
imp 1622 1629
+ 263 331
+ 267 333
= 1631 1632
imp 1633 82
all 1634
imp 1635 82
imp 1636 82
all 1637
imp 1638 82
imp 1639 341
all 1640
+ 263 402
+ 267 404
= 1642 1643
imp 1644 82
all 1645
imp 1646 82
imp 1647 82
all 1648
imp 1649 82
= 1165 460
imp 1651 82
all 1652
imp 1653 82
imp 1654 82
all 1655
imp 1656 82
imp 1650 1657
all 1658
all 1659
spec 289 17 400
spec 1660 1 1661
spec 1641 0 1662
spec 1630 5 1663
+ 120 105
+ 1665 265
= 1666 381
imp 1667 82
all 1668
imp 1669 82
imp 1670 82
all 1671
imp 1672 82
+ 5 0
= 1 1614
add0 5
law 1676
refl 1674
law 1678
subst 1675 1674 5 1677 1679
+ 120 268
= 1591 1681
imp 1682 82
all 1683
imp 1684 82
imp 1685 82
all 1686
imp 1687 82
refl 8
law 1689
= 277 381
imp 1691 82
all 1692
imp 1693 82
imp 1694 82
all 1695
imp 1696 82
imp 1697 1688
+ 105 331
= 1699 656
imp 1700 82
all 1701
imp 1702 82
imp 1703 82
all 1704
imp 1705 82
+ 17 331
= 1707 334
imp 1708 82
all 1709
imp 1710 82
imp 1711 82
all 1712
imp 1713 82
imp 1706 1714
all 1715
spec 216 17 400
spec 1716 5 1717
spec 1698 8 1718
mp 307 1719 400
subst 1688 8 8 1690 1720
subst 1673 5 1674 1680 1721
mp 1612 1664 1722
mp 1590 1602 1723
intro 1724
mp 308 400 1725
= 1603 206
imp 1727 82
all 1728
imp 1729 82
imp 1730 82
all 1731
imp 1732 82
+ 1665 268
= 1591 1734
imp 1735 82
all 1736
imp 1737 82
imp 1738 82
all 1739
imp 1740 82
imp 1673 1741
spec 1716 8 1717
spec 1742 5 1743
+ 120 0
+ 1745 268
= 1591 1746
imp 1747 82
all 1748
imp 1749 82
imp 1750 82
all 1751
imp 1752 82
imp 1629 1622
imp 341 1639
all 1755
imp 1657 1650
all 1757
all 1758
spec 294 17 400
spec 1759 1 1760
spec 1756 0 1761
spec 1754 5 1762
imp 319 1599
spec 297 17 400
spec 1764 1 1765
mp 236 1766 400
mp 1590 1763 1767
subst 1753 8 8 1690 1768
subst 1673 1674 5 1677 1769
mp 1733 1744 1770
intro 1771
mp 309 1726 1772
intro 1773
gen 1774
gen 1775
gen 1776
mp 315 1582 1777
intro 1778
= 195 1583
imp 1780 82
all 1781
imp 1782 82
imp 1783 82
all 1784
imp 1785 82
* 105 0
+ 17 1787
= 1788 248
imp 1789 82
all 1790
imp 1791 82
spec 1784 0 400
* 17 0
+ 5 1794
+ 0 63
= 1795 1796
spec 1790 1 400
= 1788 1
= 17 1
= 128 1
+ 0 128
= 1 1802
= 1802 1
+ 0 764
spec 3 764 400
= 1802 2
refl 1796
law 1808
subst 1807 63 764 814 1809
subst 1804 1805 764 1806 1810
subst 1803 1796 764 1811 1809
subst 1801 764 1796 1812 814
= 1 128
refl 63
law 1815
subst 1814 63 5 400 1816
subst 1800 63 1796 1813 1817
= 1788 25
mul0 17
law 1820
refl 1795
law 1822
subst 1819 1794 0 1821 1823
subst 1799 1674 5 1677 1824
subst 1799 5 1796 1818 1825
mp 1797 1798 1826
intro 1827
mp 1792 1793 1828
intro 1829
mp 1786 400 1830
intro 1831
gen 1832
mp 258 400 1833
intro 1834
dne 1835
intro 1836
gen 1837
gen 1838
mp 298 1779 1839
intro 1840
+ 105 264
+ 1842 331
+ 105 120
+ 1844 333
= 1843 1845
imp 1846 82
all 1847
imp 1848 82
imp 1849 82
all 1850
imp 1851 82
+ 120 330
+ 1853 402
+ 120 264
+ 1855 404
= 1854 1856
imp 1857 82
all 1858
imp 1859 82
imp 1860 82
all 1861
imp 1862 82
+ 1842 735
= 1864 1845
imp 1865 82
all 1866
imp 1867 82
spec 1861 5 400
spec 1866 1 400
= 1864 1
+ 17 277
+ 105 742
= 1873 1
+ 17 278
+ 105 332
= 1876 1
* 1 264
+ 1878 267
+ 1844 331
= 1 1880
= 1880 1
+ 267 1878
+ 1844 913
= 1884 1
+ 1878 105
+ 17 1886
+ 913 1
+ 105 1888
+ 913 106
= 1889 1890
+ 120 8
+ 5 121
= 1892 1893
all 1894
spec 34 17 400
spec 1895 1878 1896
spec 1891 105 1897
+ 105 1878
+ 17 1899
+ 120 913
+ 105 1901
= 1902 106
spec 759 1878 760
refl 1900
law 1905
subst 1903 1899 1886 1904 1906
+ 1844 1
+ 105 121
= 1908 1909
+ 120 5
+ 1911 1
= 1912 1892
all 1913
spec 23 17 400
spec 1914 105 1915
spec 1910 1878 1916
subst 1885 1900 1887 1907 1917
subst 1885 1887 1879 1898 1918
= 1880 1908
= 333 779
spec 59 264 400
spec 1921 1 1922
refl 269
law 1924
subst 1920 268 1878 1923 1925
subst 1882 1883 1879 1919 1926
subst 1881 269 1879 1927 1925
= 1876 106
= 332 121
subst 1930 268 1878 1923 889
subst 744 1899 1886 1904 1931
refl 1875
law 1933
subst 1929 278 1886 1932 1934
subst 1877 1887 1879 1898 1935
subst 1877 1879 269 1928 1936
= 1873 106
refl 1872
law 1939
subst 1938 277 278 400 1940
subst 1874 1875 269 1937 1941
* 5 264
+ 1943 263
= 1 1873
+ 1943 120
+ 17 1946
+ 750 1
+ 105 1948
+ 750 106
= 1949 1950
spec 1895 1943 1896
spec 1951 120 1952
+ 120 1943
spec 905 1943 906
= 742 903
spec 1921 5 1922
refl 277
law 1958
subst 1956 265 1943 1957 1959
subst 743 1954 1946 1955 1960
subst 1938 277 1946 1961 1940
subst 1874 1947 1944 1953 1962
subst 1945 1872 1944 1963 1940
+ 263 1943
+ 1842 750
= 1966 1
+ 17 1954
+ 264 750
+ 105 1969
= 1970 106
refl 1968
law 1972
subst 1971 1954 1946 1955 1973
+ 1842 1
+ 105 903
= 1975 1976
spec 1914 120 1915
spec 1977 1943 1978
subst 1967 1968 1947 1974 1979
subst 1967 1947 1944 1953 1980
= 1864 1975
refl 266
law 1983
subst 1982 265 1943 1957 1984
subst 1871 1965 1944 1981 1985
subst 1871 1944 1872 1964 1986
subst 1871 1872 269 1942 1987
mp 270 1870 1988
intro 1989
mp 1868 1869 1990
intro 1991
mp 1863 400 1992
intro 1993
gen 1994
mp 281 400 1995
intro 1996
dne 1997
mp 1852 400 1998
intro 1999
gen 2000
mp 284 400 2001
intro 2002
dne 2003
intro 2004
gen 2005
gen 2006
gen 2007
gen 2008
mp 295 1841 2009
intro 2010
= 742 414
imp 2012 82
all 2013
imp 2014 82
spec 1449 5 400
spec 2013 1 400
= 1872 1875
+ 1 742
+ 1 332
= 2019 2020
= 742 332
imp 2021 2022
+ 330 738
+ 1 2024
= 2025 13
= 2024 5
imp 2026 2027
all 2028
spec 46 277 400
spec 2029 278 2030
spec 2023 17 2031
= 1 1876
subst 2033 1875 1879 1936 1934
subst 1882 1879 1875 2034 1927
subst 1871 269 1875 2035 400
= 1 1864
subst 2037 266 1944 1986 1984
subst 1874 1944 266 2038 1963
subst 1874 266 1875 2036 2039
mp 2018 2032 2040
mp 279 2017 2041
intro 2042
mp 2015 2016 2043
intro 2044
mp 1451 400 2045
intro 2046
gen 2047
mp 272 400 2048
intro 2049
dne 2050
mp 421 400 2051
intro 2052
gen 2053
mp 275 400 2054
intro 2055
dne 2056
intro 2057
gen 2058
gen 2059
gen 2060
gen 2061
mp 290 2011 2062
intro 2063
+ 105 126
= 196 2065
imp 2066 82
all 2067
imp 2068 82
= 196 126
imp 2070 82
all 2071
imp 2072 82
= 268 1911
imp 2074 82
all 2075
imp 2076 82
= 268 120
imp 2078 82
all 2079
imp 2080 82
imp 2077 2081
imp 345 2082
= 333 18
imp 2084 82
all 2085
imp 2086 82
imp 2087 586
imp 349 2088
all 2089
spec 245 105 400
spec 2090 17 2091
spec 2083 128 2092
= 128 128
spec 2071 5 400
refl 128
law 2096
mp 2094 2095 2097
intro 2098
mp 2073 2093 2099
= 224 247
spec 2067 1 400
= 194 1
= 1 2065
refl 247
law 2105
subst 2104 247 248 400 2106
+ 0 194
= 1 2108
= 2108 1
+ 0 790
spec 3 790 400
= 2108 2
* 1 120
= 196 2114
spec 59 105 400
spec 2115 1 2116
refl 248
law 2118
subst 2113 224 790 2117 2119
subst 2110 2111 790 2112 2120
subst 2109 248 790 2121 2119
subst 2103 790 248 2122 2117
subst 2103 248 247 2107 2123
mp 2101 2102 2124
intro 2125
mp 2069 2100 2126
mp 379 400 2127
intro 2128
gen 2129
mp 251 400 2130
intro 2131
dne 2132
mp 228 400 2133
intro 2134
gen 2135
mp 254 400 2136
intro 2137
dne 2138
intro 2139
gen 2140
gen 2141
mp 262 2064 2142
intro 2143
+ 5 17
= 224 2145
imp 2146 82
all 2147
imp 2148 82
= 196 17
imp 2150 82
all 2151
imp 2152 82
= 196 18
imp 2154 82
all 2155
imp 2156 82
imp 2157 319
imp 2153 2158
= 268 18
imp 2160 82
all 2161
imp 2162 82
imp 2163 345
imp 655 2164
all 2165
spec 240 17 400
spec 2166 1 2167
spec 2159 5 2168
mp 236 2169 400
= 25 42
spec 15 5 400
spec 2171 1 2172
subst 319 8 13 2173 400
mp 2149 2170 2174
intro 2175
intro 2176
gen 2177
gen 2178
gen 2179
mp 246 2144 2180
intro 2181
= 196 299
imp 2183 82
all 2184
= 268 105
imp 2186 82
all 2187
imp 2188 82
+ 1665 1
= 2190 120
imp 2191 82
all 2192
imp 2193 82
= 17 0
= 1 105
refl 17
law 2197
subst 2196 17 0 400 2198
spec 85 120 400
subst 349 0 17 2199 2200
intro 2201
= 106 0
imp 2203 82
all 2204
imp 2205 82
spec 222 17 400
+ 0 120
= 1908 2208
imp 2209 82
all 2210
imp 2211 82
+ 0 5
= 1912 2213
imp 2214 82
all 2215
imp 2216 82
= 121 0
imp 2218 82
all 2219
imp 2220 82
imp 2217 2221
+ 264 5
+ 2223 1
= 2224 18
imp 2225 82
all 2226
imp 2227 82
= 903 17
imp 2229 82
all 2230
imp 2231 82
imp 2228 2232
all 2233
spec 147 17 400
spec 2234 0 2235
spec 2222 105 2236
= 2190 2208
imp 2238 82
all 2239
imp 2240 82
= 1908 1665
imp 2242 82
all 2243
imp 2244 82
+ 1855 1
+ 264 120
= 2246 2247
imp 2248 82
all 2249
imp 2250 82
+ 2247 1
= 2252 5
imp 2253 82
all 2254
imp 2255 82
= 2246 5
imp 2257 82
all 2258
imp 2259 82
imp 2256 2260
imp 2251 2261
+ 0 105
+ 264 330
+ 2264 1
= 2265 17
imp 2266 82
all 2267
imp 2268 82
= 2265 5
imp 2270 82
all 2271
imp 2272 82
imp 101 2273
imp 2269 2274
all 2275
spec 118 267 400
spec 2276 299 2277
spec 2262 2263 2278
= 267 299
= 1844 1
imp 2281 2260
spec 103 267 400
spec 2282 299 2283
= 1 1665
spec 759 17 760
refl 299
law 2287
subst 2285 299 267 2286 2288
mp 2280 2284 2289
mp 2245 2279 2290
= 121 2208
imp 2292 82
all 2293
imp 2294 82
= 2252 264
imp 2296 82
all 2297
imp 2298 82
imp 1378 82
all 2300
imp 2301 82
imp 2302 2256
imp 2299 2303
+ 330 264
+ 2305 1
= 2306 17
imp 2307 82
all 2308
imp 2309 82
= 2306 5
imp 2311 82
all 2312
imp 2313 82
imp 101 2314
imp 2310 2315
all 2316
spec 118 299 400
spec 2317 105 2318
spec 2304 2263 2319
mp 2194 2320 400
= 105 2263
= 120 1
imp 2323 2302
spec 103 105 400
spec 2324 2263 2325
= 1 2208
spec 3 105 400
refl 2263
law 2329
subst 2327 2263 105 2328 2330
mp 2322 2326 2331
mp 2295 2321 2332
mp 2241 2291 2333
mp 2212 2237 2334
mp 2206 2207 2335
mp 2195 2202 2336
intro 2337
+ 265 1
= 2339 120
imp 2340 82
all 2341
imp 2342 82
= 2190 265
imp 2344 82
all 2345
imp 2346 82
= 2252 735
imp 2348 82
all 2349
imp 2350 82
+ 735 1
= 2352 5
imp 2353 82
all 2354
imp 2355 82
imp 2356 2256
imp 2351 2357
spec 2317 196 2318
spec 2358 105 2359
= 299 196
= 1665 1
imp 2362 2256
spec 103 299 400
spec 2363 196 2364
= 1 265
refl 196
law 2367
subst 2366 196 299 400 2368
mp 2361 2365 2369
mp 2347 2360 2370
* 264 17
+ 2372 1
= 2373 120
imp 2374 82
all 2375
imp 2376 82
= 2339 2372
imp 2378 82
all 2379
imp 2380 82
* 330 105
= 2352 2382
imp 2383 82
all 2384
imp 2385 82
+ 2382 1
= 2387 5
imp 2388 82
all 2389
imp 2390 82
imp 2391 2356
imp 2386 2392
+ 738 1
= 2394 17
imp 2395 82
all 2396
imp 2397 82
= 2394 5
imp 2399 82
all 2400
imp 2401 82
imp 101 2402
imp 2398 2403
all 2404
spec 118 196 400
spec 2405 194 2406
spec 2393 105 2407
= 903 264
imp 2409 82
all 2410
imp 2411 82
+ 330 1
= 2413 330
imp 2414 82
all 2415
imp 2416 82
= 2352 331
imp 2418 82
all 2419
imp 2420 82
imp 101 2421
imp 2417 2422
+ 401 1
= 2424 401
imp 2425 82
all 2426
imp 2427 82
+ 945 1
= 2429 402
imp 2430 82
all 2431
imp 2432 82
imp 101 2433
imp 2428 2434
all 2435
+ 447 1
= 2437 105
imp 2438 82
all 2439
imp 2440 82
* 447 17
+ 2442 1
= 2443 128
imp 2444 82
all 2445
imp 2446 82
imp 101 2447
imp 2441 2448
all 2449
all 2450
spec 137 120 400
spec 2451 120 2452
spec 2436 1 2453
spec 2423 5 2454
spec 90 120 400
mp 2412 2455 2456
imp 114 82
= 8 105
imp 2459 82
all 2460
imp 2461 82
imp 2458 2462
spec 179 5 400
spec 2463 1 2464
mp 173 2465 400
mp 177 2457 2466
mp 2381 2408 2467
= 194 105
= 2372 1
imp 2470 2391
spec 103 194 400
spec 2471 105 2472
mp 2469 2473 400
mp 2377 2468 2474
mp 2343 2371 2475
mp 2194 2338 2476
mp 2189 400 2477
intro 2478
= 333 120
imp 2480 82
all 2481
imp 2482 82
spec 2481 1 400
= 1681 1665
+ 1 331
= 2486 758
= 331 120
imp 2487 2488
+ 1 945
= 2490 13
= 945 5
imp 2491 2492
all 2493
spec 46 268 400
spec 2494 105 2495
spec 2489 120 2496
= 413 1
+ 2372 268
+ 2382 331
= 2500 1
* 264 25
* 330 139
= 2503 1
= 2503 333
refl 2502
law 2506
subst 2505 25 5 400 2507
subst 2504 265 1665 400 2508
= 1 2503
* 330 106
+ 2382 333
= 2511 2512
* 401 8
+ 402 404
= 2514 2515
all 2516
spec 67 264 400
spec 2517 17 2518
spec 2513 1 2519
subst 2510 2502 2499 2520 2507
subst 2501 2502 1665 2509 2521
= 413 2486
= 1 2382
refl 2372
law 2525
subst 2524 2372 120 400 2526
refl 1681
law 2528
subst 2523 120 2372 2527 2529
subst 2498 2499 1665 2522 2530
mp 2485 2497 2531
mp 2186 2484 2532
intro 2533
mp 2483 400 2534
intro 2535
gen 2536
mp 100 400 2537
intro 2538
dne 2539
mp 2189 400 2540
intro 2541
mp 173 2479 2542
intro 2543
dne 2544
mp 2189 400 2545
intro 2546
gen 2547
mp 2185 400 2548
intro 2549
dne 2550
mp 2153 400 2551
intro 2552
gen 2553
mp 227 400 2554
intro 2555
dne 2556
intro 2557
intro 2558
gen 2559
gen 2560
gen 2561
mp 241 2182 2562
intro 2563
spec 192 1 400
spec 191 0 2565
mp 221 2566 400
spec 95 1 400
mp 95 2567 2568
intro 2569
gen 2570
mp 223 2564 2571
intro 2572
= 380 1681
imp 2574 82
all 2575
imp 2576 82
imp 2577 82
all 2578
imp 2579 82
spec 1264 1 400
= 197 195
spec 2575 5 400
+ 120 2372
= 1 2584
refl 195
law 2586
subst 2585 195 197 400 2587
mp 2582 2583 2588
intro 2589
mp 2577 2581 2590
intro 2591
mp 1266 400 2592
intro 2593
gen 2594
mp 200 400 2595
intro 2596
dne 2597
mp 2580 400 2598
intro 2599
gen 2600
mp 203 400 2601
intro 2602
dne 2603
intro 2604
gen 2605
gen 2606
gen 2607
mp 217 2573 2608
intro 2609
= 150 17
imp 2611 82
all 2612
imp 2613 82
spec 162 5 400
s 105
+ 2616 1
= 2617 17
imp 2618 82
all 2619
imp 2620 82
= 2617 5
imp 2622 82
all 2623
imp 2624 82
imp 101 2625
imp 2621 2626
s 120
+ 2628 1
= 2629 17
imp 2630 82
all 2631
imp 2632 82
= 2629 5
imp 2634 82
all 2635
imp 2636 82
imp 101 2637
imp 2633 2638
all 2639
spec 118 6 400
spec 2640 1 2641
spec 2627 5 2642
imp 1800 82
imp 2644 2625
imp 114 2645
spec 188 5 400
spec 2646 1 2647
mp 101 2648 400
mp 181 2649 400
mp 185 2643 2650
mp 177 2651 400
mp 2614 2615 2652
intro 2653
dne 2654
intro 2655
intro 2656
gen 2657
gen 2658
mp 193 2610 2659
intro 2660
spec 171 1 400
mp 165 2662 400
= 2629 105
imp 2664 82
all 2665
imp 2666 82
spec 2665 1 400
+ 2628 5
= 2669 1
= 1 1507
refl 139
law 2672
subst 2671 139 17 400 2673
subst 2196 17 139 2674 2198
= 2669 121
= 1 17
refl 5
law 2678
subst 2677 5 166 400 2679
s 0
+ 1 105
+ 2681 2682
+ 105 166
+ 120 6
= 1 2685
= 2685 1
+ 2681 1
+ 105 2688
+ 2681 5
+ 120 2690
= 2691 1
+ 2681 106
+ 2681 1911
= 2694 2688
spec 759 1 760
refl 2693
law 2697
subst 2695 106 2682 2696 2698
+ 120 2688
+ 2681 121
= 2700 2701
+ 264 8
+ 5 903
= 2703 2704
all 2705
spec 34 105 400
spec 2706 2681 2707
spec 2702 1 2708
subst 2692 2693 2683 2699 2709
= 2685 121
= 6 1
+ 1 2681
spec 15 1 400
spec 14 2681 2714
+ 5 2681
= 1 2716
= 2716 1
+ 1 0
s 2719
s 1674
= 2721 166
add0 1
law 2723
refl 2720
law 2725
subst 2722 2719 1 2724 2726
addS 1 0
law 2728
subst 2718 2720 166 2727 2729
refl 2713
law 2731
subst 2717 2713 166 2730 2732
subst 2712 2713 2688 2715 2733
refl 2684
law 2735
subst 2711 166 2688 2734 2736
subst 2687 2689 2683 2710 2737
subst 2686 2684 2683 2738 2736
+ 2681 105
+ 2740 1
+ 2681 120
+ 2742 5
= 2743 1
+ 2742 1
= 2745 2701
+ 2690 1
+ 2681 8
= 2747 2748
all 2749
spec 23 2681 400
spec 2750 105 2751
spec 2746 1 2752
subst 2744 2693 2683 2699 2753
= 2669 13
= 2628 1
+ 105 2681
spec 759 2681 760
+ 120 2681
= 1 2759
= 2759 1
s 1604
s 1745
= 2763 166
add0 105
law 2765
refl 2762
law 2767
subst 2764 1604 105 2766 2768
addS 105 0
law 2770
subst 2761 2762 2616 2769 2771
refl 2757
law 2773
subst 2760 2757 2616 2772 2774
subst 2756 2757 2740 2758 2775
refl 2617
law 2777
subst 2755 2616 2740 2776 2778
subst 2670 2741 2683 2754 2779
subst 2670 2683 2684 2739 2780
subst 2676 166 5 2680 2781
subst 2670 139 17 2675 2782
mp 2618 2668 2783
intro 2784
mp 2667 400 2785
intro 2786
gen 2787
mp 169 2663 2788
intro 2789
dne 2790
mp 2621 400 2791
intro 2792
= 105 1
= 105 106
= 1 5
refl 1
law 2797
subst 2796 1 0 400 2798
= 1 1604
add0 17
law 2801
refl 1614
law 2803
subst 2800 1614 17 2802 2804
subst 2795 0 1 2799 2805
subst 2794 25 5 400 2806
mp 37 400 2807
intro 2808
dne 2809
mp 2621 400 2810
intro 2811
mp 165 2793 2812
intro 2813
dne 2814
mp 2621 400 2815
intro 2816
gen 2817
mp 100 400 2818
intro 2819
dne 2820
intro 2821
intro 2822
gen 2823
gen 2824
mp 189 2661 2825
intro 2826
imp 185 82
= 8 149
imp 2829 82
all 2830
imp 2831 82
imp 2828 2832
all 2833
imp 179 2834
all 2835
imp 95 82
imp 2837 221
all 2838
ind 179
mp 95 400 2568
intro 2841
dne 2842
intro 2843
gen 2844
mp 2839 2840 2845
= 25 2616
imp 2847 82
all 2848
imp 2849 82
= 8 2628
imp 2851 82
all 2852
imp 2853 82
spec 156 1 400
spec 155 17 2855
spec 1078 1 400
= 2629 6
imp 2858 82
all 2859
imp 2860 82
imp 1072 2861
spec 156 17 400
spec 2862 1 2863
mp 114 2864 400
subst 2637 166 5 2680 2865
mp 2621 400 2866
intro 2867
mp 2458 2857 2868
mp 2462 2856 2869
subst 2854 166 5 2680 2870
mp 2850 400 2871
intro 2872
gen 2873
mp 169 2663 2874
intro 2875
dne 2876
mp 2832 400 2877
intro 2878
= 8 2616
imp 2880 82
all 2881
imp 2882 82
spec 95 6 400
subst 2883 0 1 2799 2884
mp 2832 400 2885
intro 2886
mp 165 2879 2887
intro 2888
dne 2889
intro 2890
gen 2891
intro 2892
gen 2893
mp 2836 2846 2894
mp 180 2827 2895
intro 2896
= 166 0
imp 2898 82
= 6 166
imp 2900 82
all 2901
imp 2902 82
imp 2899 2903
imp 171 2904
all 2905
= 0 0
imp 2907 82
= 0 166
imp 2909 82
all 2910
imp 2911 82
imp 2908 2912
ind 171
refl 0
law 2915
mp 2907 400 2916
intro 2917
dne 2918
intro 2919
mp 2913 2914 2920
= 166 166
spec 2901 1 400
refl 166
law 2924
mp 2922 2923 2925
intro 2926
intro 2927
intro 2928
gen 2929
mp 2906 2921 2930
mp 172 2897 2931
intro 2932
nz 1
law 2934
+ 5 166
= 2936 1674
+ 1 6
= 2938 2719
= 6 0
imp 2939 2940
+ 1 149
= 2942 13
= 149 5
imp 2943 2944
all 2945
spec 46 166 400
spec 2946 0 2947
spec 2941 5 2948
+ 17 6
= 2950 1
+ 149 5
= 2952 1
subst 2953 5 1674 1680 400
+ 2681 13
= 1 2952
+ 2681 17
+ 2957 5
= 2958 1
+ 2681 18
= 2960 2688
refl 2748
law 2962
subst 2961 8 13 2173 2963
+ 2957 1
+ 2681 25
= 2965 2966
spec 2750 5 2751
spec 2967 1 2968
subst 2959 2748 2955 2964 2969
= 2952 13
= 149 1
spec 2171 2681 2172
+ 17 2681
= 1 2974
= 2974 1
s 1614
= 2977 166
refl 2721
law 2979
subst 2978 1674 5 1677 2980
addS 5 0
law 2982
subst 2976 2721 6 2981 2983
refl 2716
law 2985
subst 2975 2716 6 2984 2986
subst 2972 2716 2690 2973 2987
refl 7
law 2989
subst 2971 6 2690 2988 2990
subst 2953 2747 2955 2970 2991
subst 2956 7 2955 2992 2990
+ 5 2688
+ 17 2690
= 2995 1
+ 17 2688
= 2997 2966
+ 105 8
+ 5 106
= 2999 3000
all 3001
spec 34 5 400
spec 3002 2681 3003
spec 2998 1 3004
subst 2996 2748 2955 2964 3005
= 2950 25
refl 2936
law 3008
subst 3007 166 2688 2734 3009
subst 2951 2994 2955 3006 3010
subst 2951 2955 7 2993 3011
subst 2951 7 1674 2954 3012
mp 2937 2949 3013
mp 2898 2935 3014
mp 82 400 3015
intro 3016
gen 3017
mp 160 400 3018
intro 3019
dne 3020
intro 3021
gen 3022
mp 163 2933 3023
intro 3024
= 2617 149
imp 3026 82
all 3027
imp 3028 82
spec 3027 1 400
+ 2616 5
= 3031 166
subst 2677 5 25 1560 2679
= 3031 1
+ 2681 42
s 25
s 139
= 1 3037
= 3037 1
+ 42 2681
+ 5 105
+ 3041 2681
= 3042 1
+ 1 2957
= 2994 2748
spec 34 1 400
spec 33 2681 3046
spec 3045 17 3047
+ 1 2974
+ 5 2757
= 3050 8
= 106 2682
spec 15 17 400
spec 3052 2681 3053
refl 3049
law 3055
subst 3051 2974 2957 3054 3056
+ 3041 1
= 3058 3000
spec 23 1 400
spec 22 17 3060
spec 3059 2681 3061
subst 3043 3049 3044 3057 3062
subst 3043 3044 3035 3048 3063
s 42
= 1 3042
+ 42 0
s 3067
+ 3041 0
s 3069
= 3070 166
add0 42
law 3072
refl 3068
law 3074
subst 3071 3067 42 3073 3075
addS 42 0
law 3077
subst 3043 3068 3065 3076 3078
refl 3040
law 3080
subst 3066 3040 3065 3079 3081
= 3037 166
spec 3052 1 3053
refl 3036
law 3085
subst 3083 25 42 3084 3086
subst 3039 3065 3040 3082 3087
subst 3039 3040 3035 3064 3088
subst 3038 3036 3035 3089 3086
+ 2740 5
= 3091 1
+ 2681 139
= 3093 2688
refl 2966
law 3095
subst 3094 25 42 3084 3096
= 2741 2693
spec 2750 17 2751
spec 3098 1 3099
subst 3092 2966 3035 3097 3100
= 3031 13
= 2616 1
= 1 2757
= 2757 1
= 2762 166
refl 2977
law 3107
subst 3106 1614 17 2802 3108
addS 17 0
law 3110
subst 3105 2977 149 3109 3111
refl 2974
law 3113
subst 3104 2974 149 3112 3114
subst 3103 2974 2957 3054 3115
refl 150
law 3117
subst 3102 149 2957 3116 3118
subst 3034 2965 3035 3101 3119
subst 3034 3035 3036 3090 3120
subst 3032 25 5 3033 3121
mp 151 3030 3122
intro 3123
mp 3029 400 3124
intro 3125
gen 3126
mp 100 400 3127
intro 3128
dne 3129
intro 3130
gen 3131
gen 3132
mp 157 3025 3133
intro 3134
spec 123 1 400
+ 106 5
= 3137 18
= 1912 106
= 1911 105
imp 3139 3140
+ 1520 1
= 3142 8
= 1520 5
imp 3143 3144
all 3145
spec 40 106 400
spec 3146 17 3147
spec 3141 5 3148
+ 1911 17
= 3150 1
+ 1 3041
+ 1507 5
= 1 3153
= 3153 1
+ 263 5
= 3156 1
+ 5 2682
spec 3002 1 3003
spec 32 105 3159
+ 17 1911
= 3161 25
refl 3000
law 3163
subst 3162 106 2682 2696 3164
+ 263 1
+ 17 121
= 3166 3167
= 140 2999
all 3169
spec 23 5 400
spec 3170 105 3171
spec 3168 1 3172
subst 3157 3000 3158 3165 3173
subst 3157 3158 3152 3160 3174
= 3153 13
spec 759 5 760
refl 140
law 3178
subst 3176 139 3041 3177 3179
subst 3155 3058 3152 3175 3180
subst 3154 140 3152 3181 3179
+ 2682 5
+ 5 120
+ 3184 17
= 3185 1
+ 1 139
+ 5 1507
= 3188 8
refl 3187
law 3190
subst 3189 139 3041 3177 3191
+ 3184 1
= 3193 1893
spec 22 105 3060
spec 3194 5 3195
subst 3186 3187 3152 3192 3196
= 3150 42
refl 3137
law 3199
subst 3198 106 2682 2696 3200
subst 3151 3183 3152 3197 3201
subst 3151 3152 140 3182 3202
subst 3151 140 18 400 3203
mp 3138 3149 3204
mp 107 3136 3205
intro 3206
mp 125 400 3207
intro 3208
gen 3209
mp 143 400 3210
intro 3211
dne 3212
intro 3213
gen 3214
gen 3215
gen 3216
mp 148 3135 3217
intro 3218
* 264 105
+ 3220 1
= 3221 126
imp 3222 82
all 3223
imp 3224 82
* 330 120
+ 3226 1
= 3227 3220
imp 3228 82
all 3229
imp 3230 82
+ 766 196
+ 3220 3232
= 3233 126
spec 3229 3232 400
* 17 120
+ 3236 57
+ 3226 3237
= 3238 790
= 1 264
+ 330 17
= 1 3241
refl 2223
law 3243
subst 3242 2223 120 400 3244
refl 120
law 3246
subst 3240 120 2223 3245 3247
* 3241 5
+ 3236 3249
+ 3226 3250
* 3241 1
= 3251 3252
= 1 1911
refl 106
law 3255
subst 3254 106 17 400 3256
subst 2196 17 106 3257 2198
= 3251 1
* 105 264
+ 766 3260
+ 1878 3261
+ 57 3262
* 2223 106
* 3241 1911
= 1 3265
= 3265 1
+ 5 264
* 3268 2682
+ 17 330
* 3270 3184
= 3271 1
+ 57 766
+ 1878 3260
+ 3273 3274
+ 918 3236
* 120 330
+ 913 3277
+ 3276 3278
= 3279 1
+ 766 3274
+ 57 3281
+ 3236 3278
+ 918 3283
+ 918 1
= 3284 3285
+ 3236 1888
+ 3236 1
+ 913 3288
= 3287 3289
+ 3260 8
+ 3260 1
+ 5 3292
= 3291 3293
all 3294
spec 34 766 400
spec 3295 1878 3296
spec 3290 3260 3297
refl 3282
law 3299
subst 3286 3281 3262 3298 3300
+ 3276 1
+ 918 3288
= 3302 3303
+ 920 5
+ 3305 1
+ 920 8
= 3306 3307
all 3308
spec 23 57 400
spec 3309 766 3310
spec 3304 3274 3311
subst 3280 3282 3263 3301 3312
* 5 2682
* 264 2682
+ 3314 3315
* 17 3184
* 330 3184
+ 3317 3318
= 3319 1
+ 3273 3315
+ 3276 3318
= 3322 3302
= 3318 1
+ 268 3220
+ 331 3226
= 3326 1
+ 1878 3220
+ 913 3226
= 3329 1888
spec 1921 105 1922
refl 3328
law 3332
subst 3330 3220 3260 3331 3333
+ 1 3226
= 3326 3335
refl 3325
law 3337
subst 3336 268 1878 1923 3338
subst 3327 3328 3274 3334 3339
* 330 8
+ 331 333
= 3341 3342
spec 2517 1 2518
spec 3343 105 3344
subst 3324 3325 3274 3340 3345
refl 3321
law 3347
subst 3323 3315 3274 3346 3348
+ 1 3318
= 3319 3350
= 3317 1
+ 52 766
+ 62 3236
+ 1 3236
= 3354 3355
= 63 764
spec 59 5 400
spec 3357 1 3358
refl 3353
law 3360
subst 3356 52 57 3359 3361
* 105 8
+ 128 224
= 3363 3364
all 3365
spec 67 5 400
spec 3366 1 3367
spec 65 105 3368
subst 3352 3353 3273 3362 3369
refl 3316
law 3371
subst 3351 3314 3273 3370 3372
subst 3320 3321 3275 3349 3373
* 3270 1
+ 63 333
= 3375 3376
* 139 1
+ 224 52
= 3378 3379
all 3380
spec 73 5 400
spec 3381 264 3382
spec 3377 2682 3383
subst 3272 3316 3275 3374 3384
subst 3272 3275 3263 3313 3385
* 3268 106
* 3270 1911
= 3388 3375
refl 3387
law 3390
subst 3389 106 2682 2696 3391
* 1 1911
= 3265 3393
+ 1 330
= 2413 3395
spec 15 264 400
spec 3396 5 3397
refl 3264
law 3399
subst 3394 2223 3268 3398 3400
subst 3267 3387 3269 3392 3401
subst 3267 3269 3263 3386 3402
subst 3266 3264 3263 3403 3400
+ 1878 766
+ 57 3405
+ 3260 3406
+ 913 3236
+ 918 3408
+ 3277 3409
= 3410 1
+ 3260 3405
+ 57 3412
+ 3277 3408
+ 918 3414
= 3415 3285
= 3414 1
+ 3260 766
+ 1878 3418
+ 3277 3236
+ 913 3420
= 3421 1888
+ 3277 1
+ 1 3277
= 3423 3424
spec 15 3260 400
spec 3425 766 3426
refl 3419
law 3428
subst 3422 3418 3261 3427 3429
+ 3277 1888
+ 913 3423
= 3431 3432
* 264 401
+ 3434 8
+ 3434 1
+ 5 3436
= 3435 3437
all 3438
spec 34 3260 400
spec 3439 1878 3440
spec 3433 766 3441
subst 3417 3419 3262 3430 3442
refl 3413
law 3444
subst 3416 3412 3262 3443 3445
+ 3277 3285
+ 918 3423
= 3447 3448
spec 3439 57 3440
spec 3449 3405 3450
subst 3411 3413 3263 3446 3451
* 2223 1
+ 766 3453
+ 3260 3454
+ 3277 3250
= 3456 3423
= 3250 1
+ 57 1878
+ 766 3459
+ 918 913
+ 3236 3461
= 3462 1
+ 766 1878
+ 57 3464
+ 3236 913
+ 918 3466
= 3467 3285
= 3288 3355
spec 15 766 400
spec 3469 1878 3470
refl 3465
law 3472
subst 3468 3464 3405 3471 3473
+ 3236 3285
= 3475 3303
spec 3295 57 3296
spec 3476 1878 3477
subst 3463 3465 3406 3474 3478
= 3250 3288
= 3249 1
* 3268 1
* 3270 5
= 3483 1
+ 52 268
+ 62 331
= 3486 1
+ 57 268
+ 918 331
= 3489 3285
refl 3488
law 3491
subst 3490 268 1878 1923 3492
= 3486 2486
refl 3485
law 3495
subst 3494 52 57 3359 3496
subst 3487 3488 3459 3493 3497
spec 3377 1 3383
subst 3484 3485 3459 3498 3499
= 3249 57
refl 3453
law 3502
subst 3501 2223 3268 3398 3503
subst 3481 3482 3459 3500 3504
refl 3454
law 3506
subst 3480 3453 3459 3505 3507
subst 3458 3460 3406 3479 3508
refl 3455
law 3510
subst 3457 3454 3406 3509 3511
+ 1 3250
= 3251 3513
+ 3220 3454
refl 3515
law 3516
subst 3514 3220 3260 3331 3517
subst 3259 3455 3407 3512 3518
subst 3259 3407 3263 3452 3519
subst 3259 3263 3264 3404 3520
subst 3253 106 17 3258 3521
subst 3239 2223 120 3248 3522
mp 3234 3235 3523
intro 3524
mp 3231 400 3525
intro 3526
gen 3527
mp 109 400 3528
intro 3529
dne 3530
mp 3225 400 3531
intro 3532
gen 3533
mp 124 400 3534
intro 3535
dne 3536
intro 3537
intro 3538
gen 3539
gen 3540
gen 3541
gen 3542
mp 138 3219 3543
intro 3544
= 121 17
imp 3546 82
all 3547
imp 3548 82
= 903 105
imp 3550 82
all 3551
imp 3552 82
= 1892 17
spec 3551 8 400
+ 264 18
= 3556 1
= 3556 13
= 1 120
= 1 1520
refl 1911
law 3561
subst 3560 1911 105 400 3562
refl 105
law 3564
subst 3559 105 1911 3563 3565
+ 1 3184
+ 1520 5
= 1 3568
= 3568 1
+ 17 264
+ 3571 5
= 3572 1
+ 5 758
spec 32 120 3159
+ 17 2223
= 3576 25
spec 905 1 906
refl 1893
law 3579
subst 3577 121 758 3578 3580
+ 3571 1
+ 17 903
= 3582 3583
spec 3170 120 3171
spec 3584 1 3585
subst 3573 1893 3574 3581 3586
subst 3573 3574 3567 3575 3587
= 3568 13
spec 905 5 906
refl 1912
law 3591
subst 3589 1911 3184 3590 3592
subst 3570 3193 3567 3588 3593
subst 3569 1912 3567 3594 3592
+ 120 13
+ 264 2145
= 3597 1
+ 1 1911
+ 5 1520
= 3600 8
refl 3599
law 3602
subst 3601 1911 3184 3590 3603
+ 330 8
+ 5 2413
= 3605 3606
all 3607
spec 34 120 400
spec 3608 1 3609
spec 2705 5 3610
subst 3598 3599 3567 3604 3611
= 3556 903
refl 1892
law 3614
subst 3613 8 13 2173 3615
subst 3557 3596 3567 3612 3616
subst 3557 3567 1912 3595 3617
subst 3558 1911 105 3566 3618
subst 3557 106 17 3258 3619
mp 3554 3555 3620
intro 3621
mp 3553 400 3622
intro 3623
gen 3624
mp 109 400 3625
intro 3626
dne 3627
mp 3549 400 3628
intro 3629
gen 3630
mp 109 400 3631
intro 3632
dne 3633
intro 3634
intro 3635
gen 3636
gen 3637
gen 3638
mp 119 3545 3639
intro 3640
= 1674 1
spec 99 0 400
= 1614 1
subst 3644 5 1 400 1677
mp 3642 3643 3645
intro 3646
intro 3647
gen 3648
gen 3649
mp 104 3641 3650
intro 3651
spec 93 1 400
spec 3 1 400
mp 3 3653 3654
intro 3655
gen 3656
mp 96 3652 3657
intro 3658
= 2719 1
spec 88 0 400
mp 3660 3661 2724
intro 3662
gen 3663
mp 91 3659 3664
intro 3665
* 1 0
= 3667 0
spec 83 0 400
mul0 1
law 3670
mp 3668 3669 3671
intro 3672
gen 3673
mp 86 3666 3674
intro 3675
* 62 166
* 5 166
* 17 3678
= 3677 3679
imp 77 3680
all 3681
* 52 0
* 5 3667
= 3683 3684
ind 77
* 62 0
= 3687 1
= 0 1
* 5 0
= 1794 63
= 1 3690
refl 3667
law 3693
subst 3692 3667 0 3671 3694
refl 3690
law 3696
subst 3691 0 3667 3695 3697
= 1 1794
mul0 5
law 3700
subst 3699 3690 0 3701 3697
subst 3689 3690 3684 3698 3702
mul0 52
law 3704
subst 3688 0 3684 3703 3705
mp 3685 3686 3706
* 720 6
= 3708 1
+ 75 62
* 720 5
+ 3711 720
= 3712 1
+ 76 62
* 105 62
+ 3715 720
= 3716 1
+ 52 5
* 17 3718
+ 62 17
* 105 3720
= 3721 224
* 17 6
= 1 3723
mulS 5 1
law 3725
refl 3678
law 3727
subst 3724 3678 3718 3726 3728
refl 3719
law 3730
subst 3722 3718 3678 3729 3731
= 1 3721
+ 62 1
* 105 3734
+ 3715 224
= 3735 3736
* 120 8
+ 194 196
= 3738 3739
all 3740
spec 67 17 400
spec 3741 52 3742
spec 3737 5 3743
subst 3733 3719 3714 3744 3731
subst 3717 3719 3679 3732 3745
+ 1 720
= 3712 3747
refl 3710
law 3749
subst 3748 75 76 400 3750
subst 3713 3714 3679 3746 3751
mulS 62 1
law 3753
subst 3709 3710 3679 3752 3754
intro 3755
gen 3756
mp 3682 3707 3757
gen 3758
gen 3759
mp 80 3676 3760
intro 3761
* 299 5
= 3763 1
* 1 18
* 5 299
= 3766 1
+ 764 57
+ 766 918
= 3769 1
+ 63 57
+ 128 918
+ 128 1
= 3772 3773
spec 59 1 400
spec 58 5 3775
refl 3771
law 3777
subst 3774 57 52 3776 3778
+ 1 918
= 3769 3780
spec 58 17 3775
refl 3768
law 3783
subst 3781 764 63 3782 3784
subst 3770 3771 70 3779 3785
* 5 106
+ 766 52
= 3787 3788
spec 67 1 400
spec 66 17 3790
spec 3789 5 3791
subst 3767 3768 70 3786 3792
* 299 1
* 1 299
= 3794 3795
spec 59 18 400
spec 3796 1 3797
subst 3764 3765 70 3793 3798
gen 3799
gen 3800
gen 3801
mp 74 3762 3802
intro 3803
* 17 2936
* 17 166
+ 62 3806
= 3805 3807
imp 65 3808
all 3809
* 5 2719
+ 52 3690
= 3811 3812
ind 65
* 17 1674
= 3815 1
= 62 1
+ 52 0
+ 62 0
= 3819 3734
refl 3818
law 3821
subst 3820 0 3690 3702 3822
= 1 3819
add0 52
law 3825
subst 3824 3818 52 3826 3822
subst 3817 3818 3812 3823 3827
= 3815 63
refl 3811
law 3830
subst 3829 2719 1 2724 3831
subst 3816 52 3812 3828 3832
mp 3813 3814 3833
* 105 2950
= 3835 1
* 17 9
s 18
* 105 3838
= 3839 1
+ 61 17
* 105 18
+ 3842 105
= 3843 1
+ 64 17
+ 720 128
+ 3846 105
= 3847 1
+ 63 17
+ 62 3849
+ 128 105
+ 720 3851
+ 720 1
= 3852 3853
* 105 6
= 1 3855
mulS 17 1
law 3857
refl 3806
law 3859
subst 3856 3806 3849 3858 3860
refl 3850
law 3862
subst 3854 3849 3806 3861 3863
+ 3846 1
+ 720 3773
= 3865 3866
* 120 105
+ 3868 5
+ 3869 1
+ 3868 8
= 3870 3871
all 3872
spec 23 62 400
spec 3873 63 3874
spec 3867 17 3875
subst 3848 3850 3807 3864 3876
= 3843 2682
refl 3841
law 3879
subst 3878 61 64 400 3880
subst 3844 3845 3807 3877 3881
mulS 17 8
law 3883
subst 3840 3841 3807 3882 3884
= 3835 224
addS 5 1
law 3887
refl 3805
law 3889
subst 3886 2936 9 3888 3890
subst 3836 3837 3807 3885 3891
intro 3892
gen 3893
mp 3810 3834 3894
gen 3895
gen 3896
mp 68 3804 3897
intro 3898
* 166 5
= 3678 3900
imp 58 3901
all 3902
= 3667 48
ind 58
= 3690 1
* 0 5
= 1 3907
spec 49 1 400
refl 48
law 3910
subst 3908 48 0 3909 3911
subst 3906 0 48 3912 3671
mp 3904 3905 3913
= 3723 1
= 3720 1
+ 57 5
* 6 17
= 1 3918
spec 55 1 400
spec 54 5 3920
refl 3900
law 3922
subst 3919 3900 3917 3921 3923
= 3720 42
refl 3718
law 3926
subst 3925 52 57 400 3927
subst 3916 3917 3900 3924 3928
subst 3915 3718 3900 3929 3726
intro 3930
gen 3931
mp 3903 3914 3932
gen 3933
mp 60 3899 3934
intro 3935
* 6 166
+ 3678 166
= 3937 3938
imp 54 3939
all 3940
* 166 0
+ 3667 0
= 3942 3943
ind 54
* 6 0
= 3946 1
+ 3690 0
= 1 3948
add0 3667
law 3950
refl 3943
law 3952
subst 3949 3943 3667 3951 3953
subst 3689 3667 3943 3954 3695
mul0 166
law 3956
subst 3947 0 3943 3955 3957
mp 3944 3945 3958
* 149 6
= 3960 1
+ 51 6
* 149 5
+ 3963 149
= 3964 1
+ 53 6
+ 62 5
+ 3967 149
= 3968 1
+ 53 5
s 3970
+ 3967 17
s 3972
= 3973 1
+ 3718 1
s 3975
+ 3720 5
s 3977
= 3978 1
+ 3718 166
+ 3720 6
= 3981 2938
refl 3980
law 3983
subst 3982 3718 3678 3729 3984
= 1 3981
addS 3718 1
law 3987
subst 3986 3980 3976 3988 3984
subst 3979 3980 3938 3985 3989
= 3973 166
+ 3967 1
+ 3734 5
= 3992 3993
+ 720 5
+ 3995 1
+ 3853 5
= 3996 3997
all 3998
spec 29 52 400
spec 3999 1 4000
spec 3994 5 4001
refl 3971
law 4003
subst 3991 3970 3975 4002 4004
subst 3974 3976 3938 3990 4005
addS 53 5
law 4007
subst 3969 3971 3938 4006 4008
= 3964 2942
refl 3962
law 4011
subst 4010 51 53 400 4012
subst 3965 3966 3938 4009 4013
mulS 6 1
law 4015
subst 3961 3962 3938 4014 4016
intro 4017
gen 4018
mp 3941 3959 4019
gen 4020
mp 56 3936 4021
intro 4022
* 0 166
= 4024 0
imp 49 4025
all 4026
* 0 0
= 4028 0
ind 49
mul0 0
law 4031
mp 4029 4030 4032
* 0 6
= 4034 1
+ 48 0
+ 3907 0
= 4037 1
add0 48
law 4039
subst 4038 48 0 400 4040
mulS 0 1
law 4042
subst 4035 4036 0 4041 4043
intro 4044
gen 4045
mp 4027 4033 4046
mp 50 4023 4047
intro 4048
= 106 25
= 105 17
imp 4050 4051
= 121 8
= 120 5
imp 4053 4054
all 4055
spec 40 17 400
spec 4056 5 4057
spec 4052 1 4058
= 139 1
= 3041 1
spec 14 5 2714
subst 4061 13 8 4062 400
subst 4060 42 8 4063 3084
mp 36 4059 4064
intro 4065
gen 4066
gen 4067
gen 4068
mp 47 4049 4069
intro 4070
+ 17 166
= 4072 2936
imp 4073 37
imp 38 4074
all 4075
= 1674 2719
imp 4077 97
ind 38
subst 3644 2719 1 2724 400
subst 1800 1674 1 4080 1680
intro 4081
mp 4078 4079 4082
= 3036 9
inj 25 8
law 4085
+ 105 6
= 4087 1
subst 4088 2936 9 3888 400
= 1 4087
addS 17 1
law 4091
refl 4072
law 4093
subst 4090 4072 3036 4092 4094
subst 3039 4072 9 4089 4095
mp 4084 4086 4096
mp 36 400 4097
intro 4098
intro 4099
gen 4100
mp 4076 4083 4101
gen 4102
gen 4103
mp 41 4071 4104
intro 4105
+ 105 18
= 4107 1
+ 299 5
= 4109 1
+ 2145 1
+ 267 1
+ 17 106
= 4112 4113
spec 3170 17 3171
spec 4114 1 4115
= 4109 13
spec 3052 5 3053
refl 19
law 4119
subst 4117 18 2145 4118 4120
subst 4110 4111 31 4116 4121
= 1 4109
+ 299 1
+ 105 25
= 4124 4125
spec 1914 5 1915
spec 4126 1 4127
subst 4123 19 20 4128 4120
subst 4108 19 31 4122 4129
gen 4130
gen 4131
gen 4132
mp 35 4106 4133
intro 4134
+ 17 13
+ 139 17
= 1 4137
spec 1914 1 1915
spec 3169 5 4139
refl 26
law 4141
subst 4138 26 4136 4140 4142
= 4107 106
refl 20
law 4145
subst 4144 8 13 2173 4146
subst 4108 4136 26 4143 4147
subst 4110 20 26 4148 4128
gen 4149
gen 4150
gen 4151
mp 30 4135 4152
intro 4153
+ 18 166
+ 17 2936
= 4155 4156
imp 21 4157
all 4158
+ 8 0
+ 5 2719
= 4160 4161
ind 21
+ 18 0
= 4164 1
= 18 25
= 1 1674
refl 2719
law 4168
subst 4167 2719 1 2724 4169
subst 4166 1 2719 4170 1690
add0 8
law 4172
subst 4165 8 4161 4171 4173
mp 4162 4163 4174
+ 299 6
= 4176 1
s 19
s 4109
= 4179 1
s 20
s 4107
= 4182 1
+ 17 9
+ 105 3838
= 4185 106
= 1 2950
subst 4187 2936 9 3888 3009
refl 4184
law 4189
subst 4186 9 2936 4188 4190
= 1 4185
addS 17 8
law 4193
subst 4192 4184 4181 4194 4190
subst 4183 4184 4156 4191 4195
= 4179 166
refl 4178
law 4198
subst 4197 19 20 400 4199
subst 4180 4181 4156 4196 4200
addS 18 1
law 4202
subst 4177 4178 4156 4201 4203
intro 4204
gen 4205
mp 4159 4175 4206
gen 4207
gen 4208
mp 24 4154 4209
intro 4210
+ 166 5
= 2936 4212
imp 14 4213
all 4214
= 2719 2
ind 14
= 1 2213
refl 2
law 4219
subst 4218 2 1 3654 4220
subst 3642 1 2 4221 2724
mp 4216 4217 4222
= 3838 1
s 13
+ 6 17
= 1 4226
spec 11 1 400
spec 10 5 4228
refl 4212
law 4230
subst 4227 4212 4225 4229 4231
= 3838 166
refl 9
law 4234
subst 4233 8 13 400 4235
subst 4224 4225 4212 4232 4236
subst 2951 9 4212 4237 3888
intro 4238
gen 4239
mp 4215 4223 4240
gen 4241
mp 16 4211 4242
intro 4243
+ 6 166
s 2936
= 4245 4246
imp 10 4247
all 4248
+ 166 0
= 4250 2720
ind 10
+ 6 0
= 4253 1
subst 2900 1 2719 4170 2925
add0 166
law 4256
subst 4254 166 2720 4255 4257
mp 4251 4252 4258
+ 149 6
= 4260 1
s 7
s 2952
= 4263 1
s 9
s 3838
= 4266 166
refl 4265
law 4268
subst 4267 9 2936 4188 4269
= 4263 166
refl 4262
law 4272
subst 4271 7 9 400 4273
subst 4264 4265 4246 4270 4274
addS 6 1
law 4276
subst 4261 4262 4246 4275 4277
intro 4278
gen 4279
mp 4249 4259 4280
gen 4281
mp 12 4244 4282
intro 4283
+ 0 166
= 4285 166
imp 3 4286
all 4287
+ 0 0
= 4289 0
ind 3
add0 0
law 4292
mp 4290 4291 4293
+ 0 6
= 4295 1
s 2
s 2213
= 4298 166
refl 4297
law 4300
subst 4299 2 1 400 4301
addS 0 1
law 4303
subst 4296 4297 166 4302 4304
intro 4305
gen 4306
mp 4288 4294 4307
mp 4 4284 4308"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → (((((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + (n0 * n5)) = (n3 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + (n1 * n5)) = (n3 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + (n4 * n5)) = (n3 + (n4 * n6))) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + (n4 * n5)) = (n3 + (n4 * n6))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + (n0 * n5)) = (n3 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + (n1 * n5)) = (n3 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n0 * n5) = n4)) ∧ ((∃ n5 : Nat, ((n1 * n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n0 * n6) = n5)) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → (∃ n6 : Nat, ((n4 * n6) = n5))))))) → ((((∃ n5 : Nat, (∃ n6 : Nat, ((n2 + (n0 * n5)) = (n3 + (n0 * n6))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n2 + (n1 * n5)) = (n3 + (n1 * n6)))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n2 + (n4 * n5)) = (n3 + (n4 * n6)))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n2 + (n4 * n5)) = (n3 + (n4 * n6))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n2 + (n0 * n5)) = (n3 + (n0 * n6))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n2 + (n1 * n5)) = (n3 + (n1 * n6)))))))))))))) :=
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
