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
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
imp 8 13
imp 8 14
all 15
imp 16 5
imp 8 17
imp 18 5
imp 19 5
imp 8 20
imp 21 5
= 1 3
imp 22 23
all 24"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
* 132 17
+ 138 1
* 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
= 7 5
imp 151 89
all 152
imp 153 89
imp 154 89
all 155
= 1 0
imp 157 89
s 1
= 5 159
imp 160 89
all 161
imp 162 89
imp 158 163
all 164
imp 109 89
s 17
+ 167 1
= 168 5
imp 169 89
all 170
imp 171 89
imp 166 172
imp 113 173
all 174
all 175
= 8 17
imp 177 89
all 178
imp 179 89
imp 180 109
imp 113 181
all 182
all 183
+ 51 1
= 185 5
imp 186 89
all 187
imp 188 89
= 25 69
imp 190 89
all 191
imp 192 89
imp 189 193
all 194
all 195
= 70 5
imp 197 89
all 198
imp 199 89
imp 158 113
imp 200 201
all 202
all 203
= 48 5
imp 205 89
all 206
imp 207 89
imp 208 157
all 209
= 59 17
imp 211 89
all 212
imp 213 89
imp 214 109
imp 200 215
all 216
all 217
= 70 132
imp 219 89
all 220
imp 221 89
= 70 117
imp 223 89
all 224
imp 225 89
v n5
= 59 227
imp 228 89
all 229
imp 230 89
= 59 132
imp 232 89
all 233
imp 234 89
= 59 117
imp 236 89
all 237
imp 238 89
imp 235 239
imp 231 240
all 241
imp 242 89
imp 226 243
imp 244 89
imp 245 89
imp 222 246
imp 247 89
imp 235 214
imp 231 249
all 250
imp 251 89
imp 239 252
imp 253 89
imp 254 89
imp 235 255
imp 256 89
imp 257 109
imp 248 258
all 259
all 260
all 261
all 262
imp 214 214
imp 97 264
all 265
imp 266 89
imp 92 267
imp 268 89
imp 269 89
imp 97 270
imp 271 89
all 272
imp 49 89
all 274
imp 275 89
imp 97 97
imp 97 277
all 278
imp 279 89
imp 276 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 97 214
imp 97 286
all 287
imp 288 89
imp 97 289
imp 290 89
imp 291 89
imp 97 292
imp 293 89
= 70 0
imp 295 89
all 296
imp 297 89
imp 97 239
imp 97 299
all 300
imp 301 89
imp 298 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
imp 294 109
imp 307 308
all 309
imp 97 240
all 311
imp 312 89
imp 226 313
imp 314 89
imp 315 89
imp 298 316
imp 317 89
imp 97 249
all 319
imp 320 89
imp 239 321
imp 322 89
imp 323 89
imp 97 324
imp 325 89
imp 326 109
imp 318 327
all 328
all 329
hyp
spec 262 0 331
spec 330 0 332
spec 310 1 333
spec 309 0 334
mp 294 335 331
spec 272 0 331
mp 285 336 337
intro 338
gen 339
intro 340
spec 97 1 331
mp 97 331 342
spec 92 1 331
mp 92 331 344
intro 331
intro 346
gen 347
mp 266 345 348
intro 349
mp 269 343 350
intro 351
gen 352
mp 273 341 353
intro 354
* 117 1
= 356 5
imp 357 89
all 358
imp 359 89
= 17 1
imp 239 361
imp 360 362
spec 217 5 331
spec 363 1 364
mp 254 331 331
intro 366
intro 367
mp 256 331 368
intro 369
dne 370
mp 251 331 331
intro 372
intro 373
mp 253 371 374
intro 375
dne 376
spec 250 5 377
mp 222 331 331
intro 379
intro 380
mp 247 331 381
intro 382
dne 383
mp 222 378 384
mp 245 331 331
intro 386
intro 387
mp 247 331 388
intro 389
dne 390
mp 226 331 331
intro 392
intro 393
mp 244 391 394
intro 395
dne 396
mp 226 385 397
mp 200 365 398
mp 242 331 331
intro 400
intro 401
mp 244 391 402
intro 403
dne 404
spec 241 1 405
mp 235 331 331
intro 407
intro 408
mp 256 331 409
intro 410
dne 411
mp 235 406 412
mp 239 331 331
intro 414
intro 415
mp 253 371 416
intro 417
dne 418
mp 239 413 419
mp 214 399 420
intro 421
intro 422
gen 423
gen 424
gen 425
gen 426
mp 263 355 427
intro 428
= 5 0
imp 430 89
= 8 117
imp 432 89
all 433
imp 434 89
imp 435 361
imp 126 436
spec 183 5 331
spec 437 1 438
imp 158 126
imp 360 440
spec 203 5 331
spec 441 1 442
mp 200 443 331
mp 158 444 331
mp 113 439 445
spec 203 1 331
spec 202 5 447
mp 214 448 331
mp 431 449 331
mp 180 446 450
mp 109 331 451
intro 452
= 1 5
= 1 17
refl 5
law 456
subst 455 5 0 331 457
subst 109 0 5 458 331
intro 459
= 48 17
imp 461 89
all 462
imp 463 89
spec 209 5 331
subst 239 1 0 331 331
mp 464 465 466
mp 430 460 467
refl 1
law 469
subst 454 1 5 468 470
mp 109 331 471
intro 472
mp 158 453 473
intro 474
dne 475
mp 109 331 476
intro 477
subst 454 1 0 331 470
subst 361 0 1 479 331
intro 480
spec 209 1 331
subst 214 5 0 331 331
mp 208 482 483
mp 157 481 484
mp 109 331 485
intro 486
mp 431 478 487
intro 488
dne 489
intro 490
intro 491
gen 492
gen 493
mp 218 429 494
intro 495
spec 49 1 331
* 0 5
= 1 498
refl 48
law 500
subst 499 48 5 331 501
subst 361 48 0 497 502
mp 430 331 503
intro 504
gen 505
mp 207 331 506
intro 507
dne 508
intro 509
gen 510
mp 210 496 511
intro 512
+ 140 1
= 514 17
imp 515 89
all 516
imp 517 89
= 118 140
imp 519 89
all 520
imp 521 89
= 133 138
imp 523 89
all 524
imp 525 89
= 139 5
imp 527 89
all 528
imp 529 89
= 133 5
imp 531 89
all 532
imp 533 89
imp 530 534
imp 526 535
+ 227 1
= 537 17
imp 538 89
all 539
imp 540 89
= 537 5
imp 542 89
all 543
imp 544 89
imp 113 545
imp 541 546
all 547
spec 130 17 331
spec 548 70 549
spec 536 5 550
* 132 5
= 133 552
imp 553 89
all 554
imp 555 89
imp 189 556
spec 195 17 331
spec 557 1 558
= 0 1
imp 560 89
imp 561 189
imp 107 562
spec 175 0 331
spec 563 1 564
spec 107 1 331
mp 107 565 566
refl 0
law 568
subst 157 0 1 331 569
mp 157 331 570
intro 571
mp 561 567 572
mp 189 559 573
mp 522 551 574
= 140 1
imp 576 530
spec 115 70 331
spec 577 5 578
mp 197 579 331
mp 518 575 580
intro 581
* 17 0
mul0 17
law 584
= 140 356
refl 70
law 587
subst 586 1 0 331 588
subst 576 583 0 585 589
= 1 140
subst 591 70 5 331 588
subst 361 70 0 590 592
mp 430 331 593
intro 594
mp 158 582 595
mp 122 331 596
intro 597
gen 598
mp 199 331 599
intro 600
dne 601
intro 602
intro 603
gen 604
gen 605
mp 204 513 606
intro 607
* 17 51
+ 609 1
= 610 69
imp 611 89
all 612
imp 613 89
= 25 609
imp 615 89
all 616
imp 617 89
* 117 51
= 118 619
imp 620 89
all 621
imp 622 89
+ 619 1
= 624 5
imp 625 89
all 626
imp 627 89
imp 628 126
imp 623 629
= 133 17
imp 631 89
all 632
imp 633 89
imp 113 534
imp 634 635
all 636
* 5 51
spec 130 5 331
spec 637 638 639
spec 630 59 640
= 5 638
imp 361 126
spec 115 5 331
spec 643 638 644
= 1 609
spec 53 5 331
refl 638
law 648
subst 646 638 5 647 649
mp 642 645 650
mp 618 641 651
= 25 17
imp 653 89
all 654
imp 655 89
= 118 117
imp 657 89
all 658
imp 659 89
= 624 140
imp 661 89
all 662
imp 663 89
imp 189 664
imp 660 665
= 133 132
imp 667 89
all 668
imp 669 89
= 139 552
imp 671 89
all 672
imp 673 89
imp 113 674
imp 670 675
all 676
= 537 117
imp 678 89
all 679
imp 680 89
* 227 17
+ 682 1
= 683 140
imp 684 89
all 685
imp 686 89
imp 113 687
imp 681 688
all 689
all 690
spec 149 5 331
spec 691 5 692
spec 677 51 693
spec 666 1 694
spec 102 5 331
mp 656 695 696
mp 189 697 331
mp 614 652 698
intro 699
gen 700
gen 701
mp 196 608 702
intro 703
= 168 17
imp 705 89
all 706
imp 707 89
spec 155 5 331
s 117
+ 710 1
= 711 17
imp 712 89
all 713
imp 714 89
= 711 5
imp 716 89
all 717
imp 718 89
imp 113 719
imp 715 720
s 132
+ 722 1
= 723 17
imp 724 89
all 725
imp 726 89
= 723 5
imp 728 89
all 729
imp 730 89
imp 113 731
imp 727 732
all 733
spec 130 6 331
spec 734 1 735
spec 721 5 736
imp 361 89
imp 738 719
imp 126 739
spec 175 5 331
spec 740 1 741
mp 113 742 331
mp 166 743 331
mp 172 737 744
mp 180 745 331
mp 708 709 746
intro 747
dne 748
intro 749
intro 750
gen 751
gen 752
mp 184 704 753
intro 754
spec 164 1 331
mp 158 756 331
= 723 117
imp 758 89
all 759
imp 760 89
spec 759 1 331
+ 722 5
= 763 1
+ 117 5
= 1 117
+ 132 17
= 1 767
refl 765
law 769
subst 768 765 17 331 770
refl 17
law 772
subst 766 17 765 771 773
= 763 133
subst 455 5 159 331 457
+ 1 117
+ 51 777
+ 117 159
+ 132 6
= 1 780
= 780 1
+ 117 185
+ 51 5
+ 132 784
= 785 1
+ 51 118
+ 132 5
+ 51 788
= 789 185
+ 1 132
= 133 791
spec 15 117 331
spec 792 1 793
refl 787
law 795
subst 790 118 777 794 796
+ 132 185
+ 51 133
= 798 799
+ 227 8
+ 5 537
= 801 802
all 803
spec 34 117 331
spec 804 51 805
spec 800 1 806
subst 786 787 778 797 807
= 780 133
= 6 1
+ 1 51
spec 15 1 331
spec 14 51 812
+ 5 51
= 1 814
= 814 1
+ 1 0
s 817
+ 5 0
s 819
= 820 159
add0 1
law 822
refl 818
law 824
subst 821 817 1 823 825
addS 1 0
law 827
subst 816 818 159 826 828
refl 811
law 830
subst 815 811 159 829 831
subst 810 811 185 813 832
refl 779
law 834
subst 809 159 185 833 835
subst 782 783 778 808 836
subst 781 779 778 837 835
+ 51 117
+ 839 1
+ 51 132
+ 841 5
= 842 1
+ 841 1
= 844 799
+ 784 1
+ 51 8
= 846 847
all 848
spec 23 51 331
spec 849 117 850
spec 845 1 851
subst 843 787 778 797 852
= 763 13
= 722 1
+ 117 51
spec 792 51 793
+ 132 51
= 1 858
= 858 1
+ 117 0
s 861
+ 132 0
s 863
= 864 159
add0 117
law 866
refl 862
law 868
subst 865 861 117 867 869
addS 117 0
law 871
subst 860 862 710 870 872
refl 856
law 874
subst 859 856 710 873 875
subst 855 856 839 857 876
refl 711
law 878
subst 854 710 839 877 879
subst 764 840 778 853 880
subst 764 778 779 838 881
subst 775 159 5 776 882
subst 764 765 17 774 883
mp 712 762 884
intro 885
mp 761 331 886
intro 887
gen 888
mp 162 757 889
intro 890
dne 891
mp 715 331 892
intro 893
= 117 1
= 117 118
= 1 861
+ 17 0
add0 17
law 899
refl 898
law 901
subst 897 898 17 900 902
subst 896 0 1 479 903
subst 895 25 5 331 904
mp 37 331 905
intro 906
dne 907
mp 715 331 908
intro 909
mp 158 894 910
intro 911
dne 912
mp 715 331 913
intro 914
gen 915
mp 112 331 916
intro 917
dne 918
intro 919
intro 920
gen 921
gen 922
mp 176 755 923
intro 924
= 159 0
imp 926 89
= 6 159
imp 928 89
all 929
imp 930 89
imp 927 931
imp 164 932
all 933
= 0 0
imp 935 89
= 0 159
imp 937 89
all 938
imp 939 89
imp 936 940
ind 164
mp 935 331 569
intro 943
dne 944
intro 945
mp 941 942 946
= 159 159
spec 929 1 331
refl 159
law 950
mp 948 949 951
intro 952
intro 953
intro 954
gen 955
mp 934 947 956
mp 165 925 957
intro 958
nz 1
law 960
+ 5 159
= 962 819
+ 1 6
= 964 817
= 6 0
imp 965 966
+ 1 167
= 968 13
= 167 5
imp 969 970
all 971
spec 46 159 331
spec 972 0 973
spec 967 5 974
+ 17 6
= 976 1
+ 167 5
= 978 1
= 1 898
add0 5
law 981
refl 819
law 983
subst 980 819 5 982 984
subst 979 5 819 985 331
+ 51 13
= 1 978
+ 51 17
+ 989 5
= 990 1
+ 51 18
= 992 185
= 25 42
spec 15 5 331
spec 994 1 995
refl 847
law 997
subst 993 8 13 996 998
+ 989 1
+ 51 25
= 1000 1001
spec 849 5 850
spec 1002 1 1003
subst 991 847 987 999 1004
= 978 13
= 167 1
spec 994 51 995
+ 17 51
= 1 1009
= 1009 1
s 898
= 1012 159
refl 820
law 1014
subst 1013 819 5 982 1015
addS 5 0
law 1017
subst 1011 820 6 1016 1018
refl 814
law 1020
subst 1010 814 6 1019 1021
subst 1007 814 784 1008 1022
refl 7
law 1024
subst 1006 6 784 1023 1025
subst 979 846 987 1005 1026
subst 988 7 987 1027 1025
+ 5 185
+ 17 784
= 1030 1
+ 17 185
= 1032 1001
+ 117 8
+ 5 118
= 1034 1035
all 1036
spec 34 5 331
spec 1037 51 1038
spec 1033 1 1039
subst 1031 847 987 999 1040
= 976 25
refl 962
law 1043
subst 1042 159 185 833 1044
subst 977 1029 987 1041 1045
subst 977 987 7 1028 1046
subst 977 7 819 986 1047
mp 963 975 1048
mp 926 961 1049
mp 89 331 1050
intro 1051
gen 1052
mp 153 331 1053
intro 1054
dne 1055
intro 1056
gen 1057
mp 156 959 1058
intro 1059
* 227 117
+ 1061 1
= 1062 138
imp 1063 89
all 1064
imp 1065 89
v n6
* 1067 132
+ 1068 1
= 1069 1061
imp 1070 89
all 1071
imp 1072 89
* 5 117
* 132 1
+ 1074 1075
+ 1061 1076
= 1077 138
spec 1071 1076 331
* 17 132
+ 1080 64
+ 1068 1081
* 1 117
= 1082 1083
+ 227 5
= 1 227
+ 1067 17
= 1 1087
refl 1085
law 1089
subst 1088 1085 132 331 1090
refl 132
law 1092
subst 1086 132 1085 1091 1093
* 1087 5
+ 1080 1095
+ 1068 1096
* 1087 1
= 1097 1098
= 1 788
refl 118
law 1101
subst 1100 118 17 331 1102
subst 766 17 118 1103 773
= 1097 1
* 1 227
* 117 227
+ 1074 1107
+ 1106 1108
+ 64 1109
* 1085 118
* 1087 788
= 1 1112
= 1112 1
+ 5 227
* 1115 777
+ 17 1067
+ 5 132
* 1117 1118
= 1119 1
+ 64 1074
+ 1106 1107
+ 1121 1122
* 5 17
+ 1124 1080
* 5 1067
* 132 1067
+ 1126 1127
+ 1125 1128
= 1129 1
+ 1074 1122
+ 64 1131
+ 1080 1128
+ 1124 1133
+ 1124 1
= 1134 1135
+ 1126 1
+ 1080 1137
+ 1080 1
+ 1126 1139
= 1138 1140
+ 1107 8
+ 1107 1
+ 5 1143
= 1142 1144
all 1145
spec 34 1074 331
spec 1146 1106 1147
spec 1141 1107 1148
refl 1132
law 1150
subst 1136 1131 1109 1149 1151
+ 1125 1
+ 1124 1139
= 1153 1154
* 17 117
+ 1156 5
+ 1157 1
+ 1156 8
= 1158 1159
all 1160
spec 23 64 331
spec 1161 1074 1162
spec 1155 1122 1163
subst 1130 1132 1110 1152 1164
* 5 777
* 227 777
+ 1166 1167
* 17 1118
* 1067 1118
+ 1169 1170
= 1171 1
+ 1121 1167
+ 1125 1170
= 1174 1153
= 1170 1
* 227 1
+ 1177 1061
* 1067 5
+ 1179 1068
= 1180 1
+ 1106 1061
+ 1126 1068
= 1183 1137
* 1067 1
* 1 1067
= 1185 1186
spec 66 227 331
spec 1187 117 1188
refl 1182
law 1190
subst 1184 1061 1107 1189 1191
+ 1 1068
= 1180 1193
spec 1187 1 1188
refl 1178
law 1196
subst 1194 1177 1106 1195 1197
subst 1181 1182 1122 1192 1198
* 1067 8
+ 1179 1185
= 1200 1201
v n7
* 1203 8
* 1203 5
* 1203 1
+ 1205 1206
= 1204 1207
all 1208
spec 74 227 331
spec 1209 1 1210
spec 1202 117 1211
subst 1176 1178 1122 1199 1212
refl 1173
law 1214
subst 1175 1167 1122 1213 1215
+ 1 1170
= 1171 1217
= 1169 1
+ 59 1074
+ 69 1080
+ 1 1080
= 1221 1222
* 1 17
= 70 1224
spec 66 5 331
spec 1225 1 1226
refl 1220
law 1228
subst 1223 59 64 1227 1229
* 117 8
+ 140 356
= 1231 1232
all 1233
spec 74 5 331
spec 1234 1 1235
spec 72 117 1236
subst 1219 1220 1121 1230 1237
refl 1168
law 1239
subst 1218 1166 1121 1238 1240
subst 1172 1173 1123 1216 1241
* 1117 1
+ 70 1185
= 1243 1244
* 765 1
+ 356 59
= 1246 1247
all 1248
spec 80 5 331
spec 1249 227 1250
spec 1245 777 1251
subst 1120 1168 1123 1242 1252
subst 1120 1123 1110 1165 1253
* 1115 118
* 1117 788
= 1256 1243
refl 1255
law 1258
subst 1257 118 777 794 1259
* 1 788
= 1112 1261
+ 1067 1
+ 1 1067
= 1263 1264
spec 15 227 331
spec 1265 5 1266
refl 1111
law 1268
subst 1262 1085 1115 1267 1269
subst 1114 1255 1116 1260 1270
subst 1114 1116 1110 1254 1271
subst 1113 1111 1110 1272 1269
+ 1106 1074
+ 64 1274
+ 1107 1275
+ 1126 1080
+ 1124 1277
+ 1127 1278
= 1279 1
+ 1107 1274
+ 64 1281
+ 1127 1277
+ 1124 1283
= 1284 1135
= 1283 1
+ 1107 1074
+ 1106 1287
+ 1127 1080
+ 1126 1289
= 1290 1137
+ 1127 1
+ 1 1127
= 1292 1293
spec 15 1107 331
spec 1294 1074 1295
refl 1288
law 1297
subst 1291 1287 1108 1296 1298
+ 1127 1137
+ 1126 1292
= 1300 1301
* 227 1203
+ 1303 8
+ 1303 1
+ 5 1305
= 1304 1306
all 1307
spec 34 1107 331
spec 1308 1106 1309
spec 1302 1074 1310
subst 1286 1288 1109 1299 1311
refl 1282
law 1313
subst 1285 1281 1109 1312 1314
+ 1127 1135
+ 1124 1292
= 1316 1317
spec 1308 64 1309
spec 1318 1274 1319
subst 1280 1282 1110 1315 1320
* 1085 1
+ 1074 1322
+ 1107 1323
+ 1127 1096
= 1325 1292
= 1096 1
+ 64 1106
+ 1074 1328
+ 1124 1126
+ 1080 1330
= 1331 1
+ 1074 1106
+ 64 1333
+ 1080 1126
+ 1124 1335
= 1336 1135
= 1139 1222
spec 15 1074 331
spec 1338 1106 1339
refl 1334
law 1341
subst 1337 1333 1274 1340 1342
+ 1080 1135
= 1344 1154
spec 1146 64 1147
spec 1345 1106 1346
subst 1332 1334 1275 1343 1347
= 1096 1139
= 1095 1
* 1115 1
* 1117 5
= 1352 1
+ 59 1177
+ 69 1179
= 1355 1
+ 64 1177
+ 1124 1179
= 1358 1135
refl 1357
law 1360
subst 1359 1177 1106 1195 1361
+ 1 1179
= 1355 1363
refl 1354
law 1365
subst 1364 59 64 1227 1366
subst 1356 1357 1328 1362 1367
spec 1245 1 1251
subst 1353 1354 1328 1368 1369
= 1095 64
refl 1322
law 1372
subst 1371 1085 1115 1267 1373
subst 1350 1351 1328 1370 1374
refl 1323
law 1376
subst 1349 1322 1328 1375 1377
subst 1327 1329 1275 1348 1378
refl 1324
law 1380
subst 1326 1323 1275 1379 1381
+ 1 1096
= 1097 1383
+ 1061 1323
refl 1385
law 1386
subst 1384 1061 1107 1189 1387
subst 1105 1324 1276 1382 1388
subst 1105 1276 1110 1321 1389
subst 1105 1110 1111 1273 1390
subst 1099 118 17 1104 1391
subst 1084 1085 132 1094 1392
mp 1078 1079 1393
intro 1394
mp 1073 331 1395
intro 1396
gen 1397
mp 121 331 1398
intro 1399
dne 1400
mp 1066 331 1401
intro 1402
gen 1403
mp 136 331 1404
intro 1405
dne 1406
intro 1407
intro 1408
gen 1409
gen 1410
gen 1411
gen 1412
mp 150 1060 1413
intro 1414
+ 132 8
= 1416 17
spec 679 8 331
+ 227 18
= 1419 1
= 1419 13
= 1 132
+ 227 17
= 1 1423
refl 788
law 1425
subst 1424 788 117 331 1426
refl 117
law 1428
subst 1422 117 788 1427 1429
+ 1 1118
+ 788 1
+ 1423 5
= 1 1433
= 1433 1
+ 1118 1
+ 17 227
+ 1437 5
= 1438 1
+ 5 791
spec 1037 1 1038
spec 32 132 1441
+ 5 133
+ 17 1085
= 1444 25
+ 1 227
= 537 1446
spec 15 132 331
spec 1447 1 1448
refl 1443
law 1450
subst 1445 133 791 1449 1451
+ 1437 1
+ 17 537
= 1453 1454
+ 765 1
= 1456 1034
all 1457
spec 23 5 331
spec 1458 132 1459
spec 1455 1 1460
subst 1439 1443 1440 1452 1461
subst 1439 1440 1431 1442 1462
= 1433 13
spec 1447 5 1448
refl 1432
law 1466
subst 1464 788 1118 1465 1467
subst 1435 1436 1431 1463 1468
subst 1434 1432 1431 1469 1467
+ 132 13
+ 5 17
+ 227 1472
= 1473 1
+ 1 788
+ 5 1423
= 1476 8
refl 1475
law 1478
subst 1477 788 1118 1465 1479
+ 1067 8
+ 5 1263
= 1481 1482
all 1483
spec 34 132 331
spec 1484 1 1485
spec 803 5 1486
subst 1474 1475 1431 1480 1487
= 1419 537
refl 1416
law 1490
subst 1489 8 13 996 1491
subst 1420 1471 1431 1488 1492
subst 1420 1431 1432 1470 1493
subst 1421 788 117 1430 1494
subst 1420 118 17 1104 1495
mp 1417 1418 1496
intro 1497
mp 681 331 1498
intro 1499
gen 1500
mp 121 331 1501
intro 1502
dne 1503
mp 634 331 1504
intro 1505
gen 1506
mp 121 331 1507
intro 1508
dne 1509
intro 1510
intro 1511
gen 1512
gen 1513
gen 1514
mp 131 1415 1515
intro 1516
= 819 1
spec 111 0 331
= 898 1
subst 1520 5 1 331 982
mp 1518 1519 1521
intro 1522
intro 1523
gen 1524
gen 1525
mp 116 1517 1526
intro 1527
spec 105 1 331
spec 3 1 331
mp 3 1529 1530
intro 1531
gen 1532
mp 108 1528 1533
intro 1534
= 817 1
spec 100 0 331
mp 1536 1537 823
intro 1538
gen 1539
mp 103 1535 1540
intro 1541
* 1 0
= 1543 0
spec 95 0 331
mul0 1
law 1546
mp 1544 1545 1547
intro 1548
gen 1549
mp 98 1542 1550
intro 1551
spec 90 51 331
spec 53 1 331
mp 53 1553 1554
intro 1555
gen 1556
mp 93 1552 1557
intro 1558
* 69 159
* 5 159
* 17 1561
= 1560 1562
imp 84 1563
all 1564
* 59 0
* 5 1543
= 1566 1567
ind 84
* 69 0
= 1570 1
* 5 0
= 583 70
= 1 1572
refl 1543
law 1575
subst 1574 1543 0 1547 1576
refl 1572
law 1578
subst 1573 0 1543 1577 1579
= 1 583
mul0 5
law 1582
subst 1581 1572 0 1583 1579
subst 560 1572 1567 1580 1584
mul0 59
law 1586
subst 1571 0 1567 1585 1587
mp 1568 1569 1588
* 117 17
* 1590 6
= 1591 1
+ 82 69
* 1590 5
+ 1594 1590
= 1595 1
+ 83 69
* 117 69
+ 1598 1590
= 1599 1
+ 59 5
* 17 1601
+ 69 17
* 117 1603
= 1604 356
* 17 6
= 1 1606
mulS 5 1
law 1608
refl 1561
law 1610
subst 1607 1561 1601 1609 1611
refl 1602
law 1613
subst 1605 1601 1561 1612 1614
= 1 1604
+ 69 1
* 117 1617
+ 1598 356
= 1618 1619
* 132 8
+ 552 1075
= 1621 1622
all 1623
spec 74 17 331
spec 1624 59 1625
spec 1620 5 1626
subst 1616 1602 1597 1627 1614
subst 1600 1602 1562 1615 1628
+ 1 1590
= 1595 1630
refl 1593
law 1632
subst 1631 82 83 331 1633
subst 1596 1597 1562 1629 1634
mulS 69 1
law 1636
subst 1592 1593 1562 1635 1637
intro 1638
gen 1639
mp 1565 1589 1640
gen 1641
gen 1642
mp 87 1559 1643
intro 1644
+ 117 17
* 1646 5
= 1647 1
* 1 18
* 5 1646
= 1650 1
+ 1224 64
+ 1074 1124
= 1653 1
+ 70 64
+ 140 1124
= 1656 514
spec 66 1 331
spec 65 5 1658
refl 1655
law 1660
subst 1657 64 59 1659 1661
+ 1 1124
= 1653 1663
spec 65 17 1658
refl 1652
law 1666
subst 1664 1224 70 1665 1667
subst 1654 1655 77 1662 1668
* 5 118
+ 1074 59
= 1670 1671
spec 74 1 331
spec 73 17 1673
spec 1672 5 1674
subst 1651 1652 77 1669 1675
* 1646 1
* 1 1646
= 1677 1678
spec 66 18 331
spec 1679 1 1680
subst 1648 1649 77 1676 1681
gen 1682
gen 1683
gen 1684
mp 81 1645 1685
intro 1686
* 17 962
* 17 159
+ 69 1689
= 1688 1690
imp 72 1691
all 1692
* 5 817
+ 59 1572
= 1694 1695
ind 72
* 17 819
= 1698 1
= 69 1
+ 59 0
+ 69 0
= 1702 1617
refl 1701
law 1704
subst 1703 0 1572 1584 1705
= 1 1702
add0 59
law 1708
subst 1707 1701 59 1709 1705
subst 1700 1701 1695 1706 1710
= 1698 70
refl 1694
law 1713
subst 1712 817 1 823 1714
subst 1699 59 1695 1711 1715
mp 1696 1697 1716
* 117 976
= 1718 1
* 17 9
s 18
* 117 1721
= 1722 1
+ 68 17
* 117 18
+ 1725 117
= 1726 1
+ 71 17
+ 1590 140
+ 1729 117
= 1730 1
+ 70 17
+ 69 1732
+ 140 117
+ 1590 1734
+ 1590 1
= 1735 1736
* 117 6
= 1 1738
mulS 17 1
law 1740
refl 1689
law 1742
subst 1739 1689 1732 1741 1743
refl 1733
law 1745
subst 1737 1732 1689 1744 1746
+ 1729 1
+ 1590 514
= 1748 1749
* 132 117
+ 1751 5
+ 1752 1
+ 1751 8
= 1753 1754
all 1755
spec 23 69 331
spec 1756 70 1757
spec 1750 17 1758
subst 1731 1733 1690 1747 1759
= 1726 777
refl 1724
law 1762
subst 1761 68 71 331 1763
subst 1727 1728 1690 1760 1764
mulS 17 8
law 1766
subst 1723 1724 1690 1765 1767
= 1718 356
addS 5 1
law 1770
refl 1688
law 1772
subst 1769 962 9 1771 1773
subst 1719 1720 1690 1768 1774
intro 1775
gen 1776
mp 1693 1717 1777
gen 1778
gen 1779
mp 75 1687 1780
intro 1781
* 159 5
= 1561 1783
imp 65 1784
all 1785
= 1543 48
ind 65
= 1572 1
subst 499 48 0 497 501
subst 1789 0 48 1790 1547
mp 1787 1788 1791
= 1606 1
= 1603 1
+ 64 5
* 6 17
= 1 1796
spec 62 1 331
spec 61 5 1798
refl 1783
law 1800
subst 1797 1783 1795 1799 1801
= 1603 42
refl 1601
law 1804
subst 1803 59 64 331 1805
subst 1794 1795 1783 1802 1806
subst 1793 1601 1783 1807 1609
intro 1808
gen 1809
mp 1786 1792 1810
gen 1811
mp 67 1782 1812
intro 1813
* 6 159
+ 1561 159
= 1815 1816
imp 61 1817
all 1818
* 159 0
+ 1543 0
= 1820 1821
ind 61
* 6 0
= 1824 1
+ 1572 0
= 1 1826
add0 1543
law 1828
refl 1821
law 1830
subst 1827 1821 1543 1829 1831
subst 560 1543 1821 1832 1577
mul0 159
law 1834
subst 1825 0 1821 1833 1835
mp 1822 1823 1836
* 167 6
= 1838 1
+ 58 6
* 167 5
+ 1841 167
= 1842 1
+ 60 6
+ 69 5
+ 1845 167
= 1846 1
+ 60 5
s 1848
+ 1845 17
s 1850
= 1851 1
+ 1601 1
s 1853
+ 1603 5
s 1855
= 1856 1
+ 1601 159
+ 1603 6
= 1859 964
refl 1858
law 1861
subst 1860 1601 1561 1612 1862
= 1 1859
addS 1601 1
law 1865
subst 1864 1858 1854 1866 1862
subst 1857 1858 1816 1863 1867
= 1851 159
+ 1845 1
+ 1617 5
= 1870 1871
+ 1590 5
+ 1873 1
+ 1736 5
= 1874 1875
all 1876
spec 29 59 331
spec 1877 1 1878
spec 1872 5 1879
refl 1849
law 1881
subst 1869 1848 1853 1880 1882
subst 1852 1854 1816 1868 1883
addS 60 5
law 1885
subst 1847 1849 1816 1884 1886
= 1842 968
refl 1840
law 1889
subst 1888 58 60 331 1890
subst 1843 1844 1816 1887 1891
mulS 6 1
law 1893
subst 1839 1840 1816 1892 1894
intro 1895
gen 1896
mp 1819 1837 1897
gen 1898
mp 63 1814 1899
intro 1900
* 51 159
= 1902 159
imp 56 1903
all 1904
* 51 0
= 1906 0
ind 56
mul0 51
law 1909
mp 1907 1908 1910
* 51 6
= 1912 1
+ 55 51
* 51 5
+ 1915 51
= 1916 1
+ 55 0
s 1918
+ 1915 0
s 1920
= 1921 1
s 55
s 1915
= 1924 159
refl 1923
law 1926
subst 1925 55 1 331 1927
= 1921 159
add0 55
law 1930
refl 1919
law 1932
subst 1929 1918 55 1931 1933
subst 1922 1923 159 1928 1934
addS 55 0
law 1936
subst 1917 1919 159 1935 1937
mulS 51 1
law 1939
subst 1913 1914 159 1938 1940
intro 1941
gen 1942
mp 1905 1911 1943
mp 57 1901 1944
intro 1945
= 638 1
+ 1543 1
+ 1572 5
= 1949 1
= 1949 13
refl 1948
law 1952
subst 1951 1543 0 1547 1953
subst 1950 2 1 1530 1954
mulS 1 0
law 1956
subst 1947 1948 1 1955 1957
gen 1958
mp 54 1946 1959
intro 1960
* 0 159
= 1962 0
imp 49 1963
all 1964
* 0 0
= 1966 0
ind 49
mul0 0
law 1969
mp 1967 1968 1970
* 0 6
= 1972 1
+ 48 0
+ 498 0
= 1975 1
add0 48
law 1977
subst 1976 48 0 331 1978
mulS 0 1
law 1980
subst 1973 1974 0 1979 1981
intro 1982
gen 1983
mp 1965 1971 1984
mp 50 1961 1985
intro 1986
= 118 25
= 117 17
imp 1988 1989
= 133 8
= 132 5
imp 1991 1992
all 1993
spec 40 17 331
spec 1994 5 1995
spec 1990 1 1996
= 765 1
+ 5 117
= 1999 1
spec 14 5 812
subst 2000 13 8 2001 331
= 118 777
spec 15 17 331
spec 2003 1 2004
subst 1998 42 8 2002 2005
mp 36 1997 2006
intro 2007
gen 2008
gen 2009
gen 2010
mp 47 1987 2011
intro 2012
+ 17 159
= 2014 962
imp 2015 37
imp 38 2016
all 2017
= 819 817
imp 2019 109
ind 38
subst 1520 817 1 823 331
subst 361 819 1 2022 985
intro 2023
mp 2020 2021 2024
s 25
= 2026 9
inj 25 8
law 2028
s 765
= 2030 1
+ 117 6
= 2032 1
subst 2033 962 9 1771 331
= 1 2032
addS 17 1
law 2036
refl 2014
law 2038
subst 2035 2014 2026 2037 2039
subst 2031 2014 9 2034 2040
mp 2027 2029 2041
mp 36 331 2042
intro 2043
intro 2044
gen 2045
mp 2018 2025 2046
gen 2047
gen 2048
mp 41 2013 2049
intro 2050
+ 117 18
= 2052 1
+ 1646 5
= 2054 1
+ 1472 1
+ 17 117
+ 2057 1
+ 17 118
= 2058 2059
spec 1458 17 1459
spec 2060 1 2061
= 2054 13
spec 2003 5 2004
refl 19
law 2065
subst 2063 18 1472 2064 2066
subst 2055 2056 31 2062 2067
= 1 2054
+ 1646 1
+ 117 25
= 2070 2071
= 1432 1416
all 2073
spec 23 17 331
spec 2074 5 2075
spec 2072 1 2076
subst 2069 19 20 2077 2066
subst 2053 19 31 2068 2078
gen 2079
gen 2080
gen 2081
mp 35 2051 2082
intro 2083
+ 17 13
+ 765 17
= 1 2086
spec 2074 1 2075
spec 1457 5 2088
refl 26
law 2090
subst 2087 26 2085 2089 2091
= 2052 118
refl 20
law 2094
subst 2093 8 13 996 2095
subst 2053 2085 26 2092 2096
subst 2055 20 26 2097 2077
gen 2098
gen 2099
gen 2100
mp 30 2084 2101
intro 2102
+ 18 159
+ 17 962
= 2104 2105
imp 21 2106
all 2107
+ 8 0
+ 5 817
= 2109 2110
ind 21
+ 18 0
= 2113 1
= 18 25
= 1 819
refl 817
law 2117
subst 2116 817 1 823 2118
refl 8
law 2120
subst 2115 1 817 2119 2121
add0 8
law 2123
subst 2114 8 2110 2122 2124
mp 2111 2112 2125
+ 1646 6
= 2127 1
s 19
s 2054
= 2130 1
s 20
s 2052
= 2133 1
+ 17 9
+ 117 1721
= 2136 118
= 1 976
subst 2138 962 9 1771 1044
refl 2135
law 2140
subst 2137 9 962 2139 2141
= 1 2136
addS 17 8
law 2144
subst 2143 2135 2132 2145 2141
subst 2134 2135 2105 2142 2146
= 2130 159
refl 2129
law 2149
subst 2148 19 20 331 2150
subst 2131 2132 2105 2147 2151
addS 18 1
law 2153
subst 2128 2129 2105 2152 2154
intro 2155
gen 2156
mp 2108 2126 2157
gen 2158
gen 2159
mp 24 2103 2160
intro 2161
+ 159 5
= 962 2163
imp 14 2164
all 2165
= 817 2
ind 14
+ 0 5
= 1 2169
refl 2
law 2171
subst 2170 2 1 1530 2172
subst 1518 1 2 2173 823
mp 2167 2168 2174
= 1721 1
s 13
+ 6 17
= 1 2178
spec 11 1 331
spec 10 5 2180
refl 2163
law 2182
subst 2179 2163 2177 2181 2183
= 1721 159
refl 9
law 2186
subst 2185 8 13 331 2187
subst 2176 2177 2163 2184 2188
subst 977 9 2163 2189 1771
intro 2190
gen 2191
mp 2166 2175 2192
gen 2193
mp 16 2162 2194
intro 2195
+ 6 159
s 962
= 2197 2198
imp 10 2199
all 2200
+ 159 0
= 2202 818
ind 10
+ 6 0
= 2205 1
subst 928 1 817 2119 951
add0 159
law 2208
subst 2206 159 818 2207 2209
mp 2203 2204 2210
+ 167 6
= 2212 1
s 7
s 978
= 2215 1
s 9
s 1721
= 2218 159
refl 2217
law 2220
subst 2219 9 962 2139 2221
= 2215 159
refl 2214
law 2224
subst 2223 7 9 331 2225
subst 2216 2217 2198 2222 2226
addS 6 1
law 2228
subst 2213 2214 2198 2227 2229
intro 2230
gen 2231
mp 2201 2211 2232
gen 2233
mp 12 2196 2234
intro 2235
+ 0 159
= 2237 159
imp 3 2238
all 2239
+ 0 0
= 2241 0
ind 3
add0 0
law 2244
mp 2242 2243 2245
+ 0 6
= 2247 1
s 2
s 2169
= 2250 159
refl 2249
law 2252
subst 2251 2 1 331 2253
addS 0 1
law 2255
subst 2248 2249 159 2254 2256
intro 2257
gen 2258
mp 2240 2246 2259
mp 4 2236 2260"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → (((((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → ((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False)))) → False)) → False) → False)) → False) → (n0 = 0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, ((n0 * n1) = 0)) ∧ ((∃ n1 : Nat, ((n0 * n1) = 0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = 0)) → ((∃ n2 : Nat, ((n1 * n2) = 0)) → (∃ n2 : Nat, ((n1 * n2) = n0))))))) → (n0 = 0))) :=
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
