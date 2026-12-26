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
  peanis_table% "v n2
v n0
* 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
v n1
* 14 1
v n5
= 15 16
imp 17 5
all 18
imp 19 5
= 15 3
imp 21 5
all 22
imp 23 5
= 15 9
imp 25 5
all 26
imp 27 5
imp 24 28
imp 20 29
all 30
imp 31 5
imp 13 32
imp 33 5
imp 34 5
imp 8 35
imp 36 5
* 14 0
* 38 1
* 14 3
= 39 40
imp 41 5
all 42
imp 43 5
* 14 9
= 39 45
imp 46 5
all 47
imp 48 5
* 0 16
= 15 50
imp 51 5
all 52
imp 53 5
* 0 3
= 15 55
imp 56 5
all 57
imp 58 5
* 0 9
= 15 60
imp 61 5
all 62
imp 63 5
imp 59 64
imp 54 65
all 66
imp 67 5
imp 49 68
imp 69 5
imp 70 5
imp 44 71
imp 72 5
imp 37 73
all 74
all 75
all 76
all 77"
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
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 56 0
imp 91 86
all 92
imp 93 86
all 94
= 8 5
imp 96 86
all 97
imp 98 86
all 99
= 2 5
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
= 8 0
imp 218 193
all 219
all 220
* 17 195
* 5 195
= 222 223
imp 224 37
imp 119 225
all 226
all 227
all 228
all 225
all 230
all 231
= 67 5
imp 233 86
all 234
imp 235 86
* 114 17
* 237 1
= 238 150
imp 239 86
all 240
imp 241 86
imp 236 242
all 243
all 244
all 245
imp 218 86
all 247
imp 248 86
imp 249 193
all 250
= 56 17
imp 252 86
all 253
imp 254 86
imp 255 255
imp 94 256
all 257
imp 258 86
imp 89 259
imp 260 86
imp 261 86
imp 94 262
imp 263 86
all 264
+ 51 1
= 266 5
imp 267 86
all 268
imp 269 86
imp 270 199
all 271
= 266 6
imp 273 86
all 274
imp 275 86
all 276
s 114
= 7 278
imp 279 86
all 280
imp 281 86
* 278 1
+ 283 5
= 284 17
imp 285 86
all 286
imp 287 86
imp 288 86
imp 282 289
imp 290 86
imp 291 86
all 292
imp 293 86
all 294
all 295
= 7 114
imp 297 86
all 298
imp 299 86
+ 66 1
= 301 114
imp 302 86
imp 300 303
imp 304 86
imp 305 86
all 306
imp 307 86
imp 308 86
all 309
imp 310 86
imp 270 311
all 312
all 313
= 17 0
= 1 114
imp 315 316
= 266 114
imp 318 86
all 319
imp 320 86
* 114 1
+ 322 5
= 323 129
imp 324 86
all 325
imp 326 86
imp 327 86
imp 300 328
imp 329 86
imp 321 330
imp 331 86
imp 317 332
imp 333 86
imp 305 334
all 335
all 336
all 337
all 338
= 5 0
= 1 17
imp 340 341
= 266 17
imp 343 86
all 344
imp 345 86
= 7 17
imp 347 86
all 348
imp 349 86
+ 67 5
= 351 114
imp 352 86
all 353
imp 354 86
imp 355 86
imp 350 356
imp 357 86
imp 346 358
imp 359 86
imp 342 360
imp 361 86
imp 362 86
all 363
imp 364 86
all 365
all 366
imp 175 110
all 368
all 369
= 56 114
imp 371 86
all 372
imp 373 86
= 56 129
imp 375 86
all 376
imp 377 86
imp 374 255
imp 378 379
all 380
imp 381 86
imp 255 382
imp 383 86
imp 384 86
imp 374 385
imp 386 86
imp 378 255
imp 374 388
all 389
imp 390 86
imp 374 391
imp 392 86
imp 393 86
imp 255 394
imp 395 86
imp 387 396
all 397
all 398
all 399
= 322 17
imp 401 86
all 402
imp 403 86
= 322 18
imp 405 86
all 406
imp 407 86
= 322 5
imp 409 86
all 410
imp 411 86
imp 408 412
imp 404 413
all 414
all 415
all 416
imp 408 404
imp 412 418
all 419
all 420
all 421
+ 17 150
+ 0 322
= 423 424
imp 425 86
all 426
imp 427 86
imp 428 86
all 429
imp 430 86
imp 431 236
all 432
all 433
v n5
* 435 5
+ 129 436
* 435 1
+ 114 438
= 437 439
imp 440 86
all 441
imp 442 86
imp 443 86
all 444
imp 445 86
+ 114 436
+ 17 438
= 447 448
imp 449 86
all 450
imp 451 86
imp 452 86
all 453
imp 454 86
= 437 448
imp 456 86
all 457
imp 458 86
imp 459 86
all 460
imp 461 86
imp 455 462
imp 446 463
all 464
all 465
all 466
all 467
* 129 5
+ 114 469
* 129 1
+ 17 471
= 470 472
imp 473 86
all 474
imp 475 86
imp 476 86
all 477
imp 478 86
+ 17 469
+ 114 471
= 480 481
imp 482 86
all 483
imp 484 86
imp 485 86
all 486
imp 487 86
imp 479 488
all 489
all 490
all 491
= 471 114
imp 493 86
all 494
imp 495 86
imp 479 455
imp 496 497
all 498
all 499
all 500
all 501
imp 236 431
all 503
all 504
= 56 435
imp 506 86
all 507
imp 508 86
imp 509 255
imp 378 510
all 511
imp 512 86
imp 378 513
imp 514 86
imp 515 86
imp 374 516
imp 517 86
imp 374 510
all 519
imp 520 86
imp 378 521
imp 522 86
imp 523 86
imp 255 524
imp 525 86
imp 518 526
imp 446 527
all 528
all 529
all 530
all 531
imp 315 340
= 7 129
imp 534 86
all 535
imp 536 86
+ 237 1
= 538 129
imp 539 86
imp 537 540
imp 541 86
imp 542 86
all 543
imp 544 86
imp 321 545
imp 546 86
imp 533 547
imp 548 86
imp 305 549
all 550
all 551
all 552
all 553
imp 340 193
imp 346 308
imp 556 86
imp 555 557
imp 558 86
imp 559 86
all 560
imp 561 86
all 562
all 563
imp 202 350
all 565
all 566
s 129
+ 568 1
s 435
= 569 570
imp 571 86
all 572
imp 573 86
* 568 5
+ 575 114
= 576 435
* 568 1
+ 578 17
= 579 435
imp 580 206
imp 577 581
imp 574 582
all 583
all 584
all 585
all 586
all 587
all 588
+ 278 1
= 590 435
imp 591 86
all 592
imp 593 86
* 129 114
+ 595 17
= 596 435
imp 597 86
imp 594 598
imp 599 86
= 7 435
imp 601 86
all 602
imp 603 86
+ 469 1
= 605 435
imp 606 86
imp 604 607
imp 608 86
= 114 5
= 17 1
imp 611 86
imp 610 612
imp 613 86
imp 609 614
imp 600 615
all 616
all 617
all 618
all 619
all 620
all 621
imp 334 305
imp 549 623
imp 321 624
all 625
all 626
all 627
all 628
imp 334 302
imp 549 630
all 631
all 632
all 633
all 634
+ 129 322
= 423 636
imp 637 86
all 638
imp 639 86
imp 640 86
all 641
imp 642 86
imp 362 643
all 644
all 645
all 646
= 114 0
= 5 17
imp 648 649
= 266 129
imp 651 86
all 652
imp 653 86
= 171 129
imp 655 86
all 656
imp 657 86
+ 471 17
= 659 114
imp 660 86
all 661
imp 662 86
imp 663 86
imp 658 664
imp 665 86
imp 654 666
imp 667 86
imp 650 668
imp 669 86
imp 509 388
all 671
imp 672 86
imp 374 673
imp 674 86
imp 675 86
imp 378 676
imp 677 86
imp 526 678
imp 670 679
all 680
all 681
all 682
all 683
= 25 114
imp 685 86
all 686
imp 687 86
imp 387 86
all 689
imp 690 86
imp 688 691
all 692
all 693
all 694
all 691
all 696
imp 236 412
imp 404 698
all 699
all 700
all 701
imp 315 86
imp 242 236
imp 703 704
all 705
all 706
all 707
= 322 435
imp 709 86
all 710
imp 711 86
= 322 129
imp 713 86
all 714
imp 715 86
v n6
= 56 717
imp 718 86
all 719
imp 720 86
imp 509 378
imp 721 722
all 723
imp 724 86
imp 716 725
imp 726 86
imp 727 86
imp 712 728
imp 729 86
* 17 435
= 56 731
imp 732 86
all 733
imp 734 86
* 17 129
= 56 736
imp 737 86
all 738
imp 739 86
* 17 114
= 56 741
imp 742 86
all 743
imp 744 86
imp 740 745
imp 735 746
imp 730 747
all 748
all 749
all 750
all 751
all 752
= 67 129
imp 754 86
all 755
imp 756 86
= 67 114
imp 758 86
all 759
imp 760 86
imp 378 374
imp 509 762
all 763
imp 764 86
imp 761 765
imp 766 86
imp 767 86
imp 757 768
imp 769 86
* 5 17
* 771 1
* 5 129
= 772 773
imp 774 86
all 775
imp 776 86
* 5 114
= 772 778
imp 779 86
all 780
imp 781 86
all 747
imp 783 86
imp 782 784
imp 785 86
imp 786 86
imp 777 787
imp 788 86
imp 770 789
all 790
all 791
all 792
all 793
hyp
intro 795
* 741 1
= 797 66
imp 798 86
all 799
imp 800 86
imp 412 801
spec 245 1 795
spec 244 5 803
spec 802 114 804
mp 757 795 795
intro 806
intro 807
mp 769 795 808
intro 809
dne 810
mp 757 805 811
mp 777 795 812
spec 802 17 804
mp 767 795 795
intro 815
intro 816
mp 769 795 817
intro 818
dne 819
mp 761 795 795
intro 821
intro 822
mp 766 820 823
intro 824
dne 825
mp 761 814 826
mp 782 795 827
= 471 717
imp 829 86
all 830
imp 831 86
= 471 435
imp 833 86
all 834
imp 835 86
v n7
= 56 837
imp 838 86
all 839
imp 840 86
imp 721 509
imp 841 842
all 843
imp 844 86
imp 836 845
imp 846 86
imp 847 86
imp 832 848
imp 849 86
* 114 717
= 56 851
imp 852 86
all 853
imp 854 86
* 114 435
= 56 856
imp 857 86
all 858
imp 859 86
* 114 129
= 56 861
imp 862 86
all 863
imp 864 86
imp 860 865
imp 855 866
imp 850 867
= 438 837
imp 869 86
all 870
imp 871 86
= 438 717
imp 873 86
all 874
imp 875 86
v n8
= 56 877
imp 878 86
all 879
imp 880 86
imp 841 721
imp 881 882
all 883
imp 884 86
imp 876 885
imp 886 86
imp 887 86
imp 872 888
imp 889 86
* 17 837
= 56 891
imp 892 86
all 893
imp 894 86
* 17 717
= 56 896
imp 897 86
all 898
imp 899 86
imp 900 735
imp 895 901
imp 890 902
all 903
= 322 877
imp 905 86
all 906
imp 907 86
= 322 837
imp 909 86
all 910
imp 911 86
v n9
= 56 913
imp 914 86
all 915
imp 916 86
imp 881 378
imp 917 918
all 919
imp 920 86
imp 912 921
imp 922 86
imp 923 86
imp 908 924
imp 925 86
* 17 877
= 56 927
imp 928 86
all 929
imp 930 86
imp 895 745
imp 931 932
imp 926 933
all 934
all 935
= 322 913
imp 937 86
all 938
imp 939 86
v n10
= 56 941
imp 942 86
all 943
imp 944 86
imp 945 722
all 946
imp 947 86
imp 716 948
imp 949 86
imp 950 86
imp 940 951
imp 952 86
* 17 913
= 56 954
imp 955 86
all 956
imp 957 86
imp 958 746
imp 953 959
all 960
all 961
all 962
spec 752 129 795
spec 963 114 964
spec 936 17 965
spec 904 5 966
spec 868 1 967
mp 730 968 795
mp 735 969 795
mp 740 970 795
intro 971
intro 972
gen 973
mp 783 828 974
intro 975
mp 786 813 976
intro 977
intro 978
gen 979
gen 980
gen 981
gen 982
mp 794 796 983
intro 984
imp 340 86
* 129 837
= 56 987
imp 988 86
all 989
imp 990 86
* 129 717
= 56 992
imp 993 86
all 994
imp 995 86
imp 996 255
imp 991 997
all 998
imp 999 86
imp 860 1000
imp 1001 86
imp 1002 86
imp 855 1003
imp 1004 86
imp 1005 86
all 1006
* 435 877
= 56 1008
imp 1009 86
all 1010
imp 1011 86
imp 1012 379
all 1013
imp 1014 86
imp 255 1015
imp 1016 86
imp 1017 86
imp 991 1018
imp 1019 86
imp 1020 86
all 1021
imp 1022 86
spec 696 773 795
spec 1023 778 1024
= 67 861
imp 1026 86
all 1027
imp 1028 86
= 322 856
imp 1030 86
all 1031
imp 1032 86
= 322 851
imp 1034 86
all 1035
imp 1036 86
mp 1002 795 795
intro 1038
intro 1039
mp 1004 795 1040
intro 1041
dne 1042
mp 999 795 795
intro 1044
intro 1045
mp 1001 1043 1046
intro 1047
dne 1048
spec 998 17 1049
= 731 731
spec 1035 435 795
refl 731
law 1053
mp 1051 1052 1054
intro 1055
mp 1037 1050 1056
= 736 736
spec 1031 129 795
refl 736
law 1060
mp 1058 1059 1061
intro 1062
mp 1033 1057 1063
* 129 435
= 322 1065
imp 1066 86
all 1067
imp 1068 86
= 67 1065
imp 1070 86
all 1071
imp 1072 86
= 471 5
imp 1074 86
all 1075
imp 1076 86
imp 412 1077
imp 496 1078
= 438 17
imp 1080 86
all 1081
imp 1082 86
= 438 5
imp 1084 86
all 1085
imp 1086 86
imp 236 1087
imp 1083 1088
all 1089
spec 701 17 795
spec 1090 5 1091
spec 1079 861 1092
= 322 992
imp 1094 86
all 1095
imp 1096 86
= 322 987
imp 1098 86
all 1099
imp 1100 86
* 435 837
= 56 1102
imp 1103 86
all 1104
imp 1105 86
imp 1106 374
imp 1012 1107
= 67 992
imp 1109 86
all 1110
imp 1111 86
all 1108
imp 1113 86
imp 1112 1114
= 67 987
imp 1116 86
all 1117
imp 1118 86
imp 1115 86
imp 1120 86
imp 1119 1121
mp 1120 795 795
intro 1123
intro 1124
mp 1122 795 1125
intro 1126
dne 1127
mp 1113 795 795
intro 1129
intro 1130
mp 1115 1128 1131
intro 1132
dne 1133
spec 1108 17 1134
mp 1101 1135 795
mp 1097 1136 795
mp 404 1093 1137
* 435 717
= 56 1139
imp 1140 86
all 1141
imp 1142 86
* 435 17
* 1144 1
= 1145 436
imp 1146 86
all 1147
imp 1148 86
imp 236 1149
* 717 17
* 1151 1
* 717 5
= 1152 1153
imp 1154 86
all 1155
imp 1156 86
imp 236 1157
all 1158
spec 245 114 795
spec 1159 1 1160
spec 1150 129 1161
mp 887 795 795
intro 1163
intro 1164
mp 889 795 1165
intro 1166
dne 1167
mp 884 795 795
intro 1169
intro 1170
mp 886 1168 1171
intro 1172
dne 1173
spec 883 1 1174
* 469 1
= 1176 987
imp 1177 86
all 1178
imp 1179 86
imp 648 86
= 129 0
imp 1182 86
imp 1149 236
imp 1183 1184
= 435 0
imp 1186 86
imp 1157 236
imp 1187 1188
all 1189
spec 707 114 795
spec 1190 1 1191
spec 1185 717 1192
mp 1181 1193 795
= 1 469
refl 322
law 1196
subst 1195 322 5 795 1197
mp 1119 795 795
intro 1199
intro 1200
mp 1122 795 1201
intro 1202
dne 1203
subst 1012 5 322 1198 1204
mp 1180 1194 1205
mp 841 1175 1206
= 1176 992
imp 1208 86
all 1209
imp 1210 86
spec 1185 435 1192
mp 1181 1212 795
mp 1112 795 795
intro 1214
intro 1215
mp 1115 1128 1216
intro 1217
dne 1218
subst 1106 5 322 1198 1219
mp 1211 1213 1220
mp 721 1207 1221
mp 509 1162 1222
subst 1143 322 5 795 1223
mp 1073 1138 1224
mp 1069 795 1225
intro 1226
gen 1227
mp 411 1064 1228
intro 1229
dne 1230
mp 1029 795 1231
intro 1232
gen 1233
mp 1007 1025 1234
intro 1235
dne 1236
mp 745 795 1237
intro 1238
= 1 741
* 1 114
= 1241 0
refl 5
law 1243
subst 341 5 0 795 1244
spec 49 17 795
subst 1242 0 5 1245 1246
refl 771
law 1248
subst 1240 771 0 1247 1249
spec 94 1 795
subst 236 0 771 1250 1251
mp 745 795 1252
intro 1253
mp 986 1239 1254
intro 1255
dne 1256
intro 1257
intro 1258
intro 1259
gen 1260
gen 1261
gen 1262
gen 1263
gen 1264
mp 753 985 1265
intro 1266
spec 402 1 795
= 129 195
imp 1269 86
all 1270
spec 200 114 795
mp 1181 1272 795
= 150 17
* 150 195
= 1275 222
* 148 195
* 114 195
= 1277 1278
= 148 114
imp 1279 1280
* 435 114
* 1282 195
= 1283 223
= 1282 5
imp 1284 1285
all 1286
spec 231 150 795
spec 1287 17 1288
spec 1281 1 1289
* 148 1
= 1291 322
* 148 435
= 1293 1
* 595 5
* 435 129
* 1296 17
= 1297 1
* 1 435
= 438 1299
spec 63 129 795
spec 1300 17 1301
subst 1298 148 736 1302 795
* 5 861
= 1 1297
* 861 5
* 1065 17
= 1307 1
* 114 773
* 129 731
= 1310 1
* 778 129
* 736 1
* 17 471
= 1313 1314
* 150 1
* 114 56
= 1316 1317
all 1318
spec 83 5 795
spec 1319 114 1320
spec 1315 129 1321
* 150 129
= 1293 1299
* 1 129
= 471 1325
spec 63 114 795
spec 1326 5 1327
refl 1323
law 1329
subst 1324 150 778 1328 1330
= 1 1293
* 129 67
= 1291 1333
* 436 1
* 435 56
= 1335 1336
all 1337
spec 83 114 795
spec 1338 5 1339
spec 1334 129 1340
subst 1332 1323 1309 1341 1330
subst 1311 1323 1312 1331 1342
subst 1311 1312 1304 1322 1343
* 114 469
* 129 1144
= 1346 471
spec 1300 5 1301
refl 1345
law 1349
subst 1347 469 773 1348 1350
* 1065 1
* 129 438
= 1352 1353
spec 1338 129 1339
spec 1354 5 1355
subst 1308 1345 1309 1351 1356
subst 1308 1309 1304 1344 1357
* 1 17
= 1297 1359
spec 1300 114 1301
refl 1295
law 1362
subst 1360 595 861 1361 1363
subst 1298 1306 1304 1358 1364
subst 1305 1295 1304 1365 1363
subst 1294 1312 1304 1322 1331
subst 1294 1304 1295 1366 1367
subst 1294 1295 736 1303 1368
subst 1292 129 195 795 1369
mp 1276 1290 1370
mp 1274 795 1371
intro 1372
gen 1373
mp 1271 1273 1374
intro 1375
dne 1376
mp 233 1268 1377
intro 1378
mp 404 795 1379
intro 1380
gen 1381
mp 241 795 1382
intro 1383
dne 1384
intro 1385
intro 1386
gen 1387
gen 1388
gen 1389
mp 708 1267 1390
intro 1391
= 471 17
imp 1393 86
all 1394
imp 1395 86
= 438 114
imp 1397 86
all 1398
imp 1399 86
* 129 56
= 1401 17
spec 1398 56 795
* 435 66
= 1404 1
* 1144 5
= 1406 1
= 1406 61
refl 1176
law 1409
subst 1408 469 114 795 1410
subst 1407 322 17 795 1411
= 1 1406
* 435 67
= 1145 1414
* 1153 1
* 717 56
= 1416 1417
all 1418
spec 83 129 795
spec 1419 5 1420
spec 1415 1 1421
subst 1413 1176 1401 1422 1410
subst 1405 1176 17 1412 1423
mp 1402 1403 1424
intro 1425
mp 1400 795 1426
intro 1427
gen 1428
mp 403 795 1429
intro 1430
dne 1431
mp 1396 795 1432
intro 1433
gen 1434
mp 403 795 1435
intro 1436
dne 1437
intro 1438
intro 1439
gen 1440
gen 1441
gen 1442
mp 702 1392 1443
intro 1444
= 25 17
imp 1446 86
all 1447
imp 1448 86
= 115 114
imp 1450 86
all 1451
imp 1452 86
imp 509 379
all 1454
imp 1455 86
imp 255 1456
imp 1457 86
imp 1458 86
imp 378 1459
imp 1460 86
imp 1461 86
all 1462
imp 1463 86
imp 1453 1464
= 25 129
imp 1466 86
all 1467
imp 1468 86
imp 1469 691
all 1470
spec 694 5 795
spec 1471 5 1472
spec 1465 1 1473
spec 99 5 795
mp 1449 1474 1475
gen 1476
gen 1477
mp 697 1445 1478
intro 1479
= 25 278
imp 1481 86
all 1482
imp 1483 86
imp 1484 691
all 1485
all 1486
imp 694 1487
all 1488
= 25 0
imp 1490 86
all 1491
imp 1492 86
imp 1493 691
all 1494
all 1495
ind 694
imp 374 256
all 1498
imp 1499 86
imp 89 1500
imp 1501 86
imp 1502 86
imp 255 1503
imp 1504 86
spec 689 1 795
= 67 17
imp 1507 86
all 1508
imp 1509 86
imp 374 374
imp 255 1511
all 1512
imp 1513 86
imp 1510 1514
imp 1515 86
imp 1516 86
imp 236 1517
imp 1518 86
spec 250 5 795
mp 1493 1520 795
subst 341 5 0 1521 1244
spec 264 1 795
subst 1519 0 5 1522 1523
mp 1505 1506 1524
intro 1525
intro 1526
gen 1527
gen 1528
mp 1496 1497 1529
= 1 5
imp 315 1531
= 323 17
imp 1533 86
all 1534
imp 1535 86
imp 1536 86
imp 300 1537
imp 1538 86
imp 321 1539
imp 1540 86
imp 1532 1541
imp 1542 86
imp 1543 86
all 1544
spec 366 1 795
spec 365 5 1546
imp 678 86
all 1548
imp 1549 86
imp 526 86
all 1551
= 8 129
imp 1553 86
all 1554
imp 1555 86
= 25 435
imp 1557 86
all 1558
imp 1559 86
imp 1560 691
= 25 717
imp 1562 86
all 1563
imp 1564 86
imp 1565 691
all 1566
spec 1567 1 795
spec 1561 17 1568
= 7 568
imp 1570 86
all 1571
imp 1572 86
spec 369 1 795
spec 368 114 1574
= 115 568
imp 1576 86
all 1577
imp 1578 86
= 130 5
imp 1580 86
all 1581
imp 1582 86
imp 1583 188
imp 658 1584
= 590 17
imp 1586 86
all 1587
imp 1588 86
= 590 5
imp 1590 86
all 1591
imp 1592 86
imp 110 1593
imp 1589 1594
all 1595
spec 127 195 795
spec 1596 17 1597
spec 1585 278 1598
mp 1540 795 795
intro 1600
intro 1601
mp 1542 795 1602
intro 1603
dne 1604
= 0 17
imp 1606 86
= 2 114
imp 1608 86
all 1609
imp 1610 86
= 0 1
imp 1612 86
imp 1613 270
imp 104 1614
spec 212 0 795
spec 1615 17 1616
spec 104 17 795
mp 1611 1617 1618
refl 0
law 1620
subst 193 0 17 795 1621
mp 315 795 1622
intro 1623
mp 1607 1619 1624
mp 321 1605 1625
mp 300 795 795
intro 1627
intro 1628
mp 1538 1626 1629
intro 1630
dne 1631
mp 300 1599 1632
mp 1579 1633 795
mp 1573 1575 1634
mp 1556 1569 1635
imp 721 510
all 1637
imp 1638 86
imp 378 1639
imp 1640 86
imp 1641 86
imp 509 1642
imp 1643 86
imp 1644 86
all 1645
imp 1646 86
spec 1645 1 795
= 17 114
imp 1182 1649
= 266 435
imp 1651 86
all 1652
imp 1653 86
+ 438 114
= 1655 129
imp 1656 86
all 1657
imp 1658 86
imp 1659 86
imp 594 1660
imp 1661 86
imp 1654 1662
imp 1663 86
imp 1650 1664
imp 1665 86
imp 721 255
imp 378 1667
all 1668
imp 1669 86
imp 509 1670
imp 1671 86
imp 1672 86
imp 374 1673
imp 1674 86
imp 1675 1644
imp 1666 1676
= 5 129
imp 1186 1678
= 266 717
imp 1680 86
all 1681
imp 1682 86
= 171 717
imp 1684 86
all 1685
imp 1686 86
* 717 1
+ 1688 17
= 1689 435
imp 1690 86
all 1691
imp 1692 86
imp 1693 86
imp 1687 1694
imp 1695 86
imp 1683 1696
imp 1697 86
imp 1679 1698
imp 1699 86
imp 841 255
imp 374 1701
all 1702
imp 1703 86
imp 721 1704
imp 1705 86
imp 1706 86
imp 255 1707
imp 1708 86
imp 841 1667
all 1710
imp 1711 86
imp 509 1712
imp 1713 86
imp 1714 86
imp 721 1715
imp 1716 86
imp 1709 1717
imp 1700 1718
all 1719
= 717 0
imp 1721 649
= 266 837
imp 1723 86
all 1724
imp 1725 86
= 171 837
imp 1727 86
all 1728
imp 1729 86
* 837 1
+ 1731 17
= 1732 114
imp 1733 86
all 1734
imp 1735 86
imp 1736 86
imp 1730 1737
imp 1738 86
imp 1726 1739
imp 1740 86
imp 1722 1741
imp 1742 86
imp 881 255
imp 374 1744
all 1745
imp 1746 86
imp 841 1747
imp 1748 86
imp 1749 86
imp 255 1750
imp 1751 86
imp 881 388
all 1753
imp 1754 86
imp 374 1755
imp 1756 86
imp 1757 86
imp 841 1758
imp 1759 86
imp 1752 1760
imp 1743 1761
all 1762
all 1763
spec 683 114 795
spec 1764 17 1765
spec 1720 5 1766
spec 1677 1 1767
mp 670 1768 795
mp 526 1769 795
mp 678 1648 1770
intro 1771
mp 1647 795 1772
intro 1773
gen 1774
mp 1552 1636 1775
intro 1776
dne 1777
mp 1550 795 1778
intro 1779
gen 1780
mp 1545 1547 1781
intro 1782
dne 1783
mp 691 795 1784
intro 1785
subst 1519 0 5 1245 1523
mp 1505 1506 1787
intro 1788
mp 691 795 1789
intro 1790
mp 986 1786 1791
intro 1792
dne 1793
intro 1794
gen 1795
gen 1796
intro 1797
gen 1798
mp 1489 1530 1799
mp 695 1480 1800
intro 1801
imp 509 1667
all 1803
imp 1804 86
imp 509 1805
imp 1806 86
imp 1807 86
imp 378 1808
imp 1809 86
imp 1810 1644
imp 721 379
all 1812
imp 1813 86
imp 255 1814
imp 1815 86
imp 1816 86
imp 509 1817
imp 1818 86
imp 374 1667
all 1820
imp 1821 86
imp 509 1822
imp 1823 86
imp 1824 86
imp 255 1825
imp 1826 86
imp 1819 1827
all 1828
spec 399 17 795
spec 1829 114 1830
spec 1811 1 1831
+ 129 438
= 447 1833
imp 1834 86
all 1835
imp 1836 86
imp 1837 86
all 1838
imp 1839 86
+ 129 1153
+ 435 1688
= 1841 1842
imp 1843 86
all 1844
imp 1845 86
imp 1846 86
all 1847
imp 1848 86
imp 1675 1810
imp 1849 1850
* 837 5
+ 435 1852
+ 114 1731
= 1853 1854
imp 1855 86
all 1856
imp 1857 86
imp 1858 86
all 1859
imp 1860 86
imp 509 1701
all 1862
imp 1863 86
imp 721 1864
imp 1865 86
imp 1866 86
imp 378 1867
imp 1868 86
imp 1869 1709
imp 1861 1870
all 1871
* 877 5
+ 129 1873
* 877 1
+ 114 1875
= 1874 1876
imp 1877 86
all 1878
imp 1879 86
imp 1880 86
all 1881
imp 1882 86
imp 378 1744
all 1884
imp 1885 86
imp 841 1886
imp 1887 86
imp 1888 86
imp 374 1889
imp 1890 86
imp 1891 1752
imp 1883 1892
all 1893
all 1894
spec 531 114 795
spec 1895 5 1896
spec 1872 17 1897
spec 1851 1 1898
imp 1182 316
+ 438 5
= 1901 129
imp 1902 86
all 1903
imp 1904 86
imp 1905 86
imp 604 1906
imp 1907 86
imp 1654 1908
imp 1909 86
imp 1900 1910
imp 1911 86
+ 17 1153
= 1913 1842
imp 1914 86
all 1915
imp 1916 86
imp 1917 86
all 1918
imp 1919 86
imp 1912 1920
= 1 129
imp 340 1922
= 351 435
imp 1924 86
all 1925
imp 1926 86
imp 1927 86
imp 350 1928
imp 1929 86
imp 346 1930
imp 1931 86
imp 1923 1932
imp 1933 86
+ 717 322
= 423 1935
imp 1936 86
all 1937
imp 1938 86
imp 1939 86
all 1940
imp 1941 86
imp 1934 1942
all 1943
spec 646 17 795
spec 1944 114 1945
spec 1921 5 1946
mp 670 1947 795
mp 1840 1899 1948
mp 526 1949 795
mp 518 1832 1950
intro 1951
intro 1952
gen 1953
gen 1954
gen 1955
gen 1956
mp 684 1802 1957
intro 1958
imp 315 193
+ 150 1
= 1961 129
imp 1962 86
imp 537 1963
imp 1964 86
imp 1965 86
all 1966
imp 1967 86
imp 321 1968
imp 1969 86
imp 1960 1970
imp 1971 86
imp 1972 86
all 1973
= 301 435
imp 1975 86
imp 300 1976
imp 1977 86
imp 1978 86
all 1979
imp 1980 86
imp 346 1981
imp 1982 86
imp 555 1983
imp 1984 86
imp 1985 86
all 1986
imp 1987 86
spec 563 17 795
spec 1988 5 1989
+ 435 471
= 470 1991
imp 1992 86
all 1993
imp 1994 86
imp 1995 86
all 1996
imp 1997 86
spec 1996 1 795
+ 5 67
* 17 0
+ 114 2001
= 2000 2002
spec 638 0 795
= 423 1
+ 150 17
= 2006 1
* 114 0
+ 129 2008
= 1 2009
= 2009 1
+ 114 0
add0 114
law 2013
= 2009 130
mul0 17
law 2016
refl 2002
law 2018
subst 2015 2001 0 2017 2019
subst 2011 2012 114 2014 2020
subst 2010 2002 114 2021 2019
= 5 114
imp 315 2023
= 171 114
imp 2025 86
all 2026
imp 2027 86
+ 322 17
= 2029 129
imp 2030 86
all 2031
imp 2032 86
imp 2033 86
imp 2028 2034
imp 2035 86
imp 321 2036
imp 2037 86
imp 2024 2038
imp 2039 86
imp 648 340
= 149 435
imp 2042 86
imp 604 2043
imp 2044 86
imp 2045 86
all 2046
imp 2047 86
imp 654 2048
imp 2049 86
imp 2041 2050
imp 2051 86
imp 648 1922
+ 471 5
= 2054 435
imp 2055 86
all 2056
imp 2057 86
imp 2058 86
imp 537 2059
imp 2060 86
imp 654 2061
imp 2062 86
imp 2053 2063
imp 2064 86
imp 2065 1962
imp 2052 2066
imp 1182 340
= 7 717
imp 2069 86
all 2070
imp 2071 86
+ 1144 1
= 2073 717
imp 2074 86
imp 2072 2075
imp 2076 86
imp 2077 86
all 2078
imp 2079 86
imp 1654 2080
imp 2081 86
imp 2068 2082
imp 2083 86
= 1 435
imp 1182 2085
= 1901 717
imp 2087 86
all 2088
imp 2089 86
imp 2090 86
imp 604 2091
imp 2092 86
imp 1654 2093
imp 2094 86
imp 2086 2095
imp 2096 86
imp 2097 606
imp 2084 2098
all 2099
= 538 837
imp 2101 86
imp 537 2102
imp 2103 86
imp 2104 86
all 2105
imp 2106 86
imp 321 2107
imp 2108 86
imp 533 2109
imp 2110 86
= 1 717
imp 315 2112
= 323 837
imp 2114 86
all 2115
imp 2116 86
imp 2117 86
imp 300 2118
imp 2119 86
imp 321 2120
imp 2121 86
imp 2113 2122
imp 2123 86
= 301 717
imp 2124 2125
imp 2111 2126
all 2127
all 2128
spec 634 114 795
spec 2129 17 2130
spec 2100 1 2131
spec 2067 5 2132
mp 1972 2133 795
mp 2040 2134 795
subst 2007 114 2002 2022 2135
+ 1359 5
= 1 2006
= 2006 42
= 322 1241
spec 63 17 795
spec 2140 1 2141
refl 351
law 2143
subst 2139 67 1359 2142 2144
subst 2138 351 2137 2145 2144
+ 5 1359
= 25 42
spec 15 5 795
spec 2148 1359 2149
= 423 25
refl 2000
law 2152
subst 2151 67 1359 2142 2153
subst 2005 2147 2137 2150 2154
subst 2005 2137 351 2146 2155
subst 2005 351 2002 2136 2156
mp 2003 2004 2157
intro 2158
mp 640 1999 2159
intro 2160
mp 1998 795 2161
intro 2162
gen 2163
mp 1974 1990 2164
intro 2165
dne 2166
intro 2167
gen 2168
gen 2169
gen 2170
mp 647 1959 2171
intro 2172
imp 648 315
+ 595 1
= 2175 435
imp 2176 86
imp 604 2177
imp 2178 86
imp 2179 86
all 2180
imp 2181 86
imp 654 2182
imp 2183 86
imp 2174 2184
imp 2185 86
imp 2065 542
imp 2186 2187
imp 654 2188
imp 2097 609
imp 2084 2190
imp 1654 2191
all 2192
imp 2125 86
imp 300 2194
imp 2195 86
imp 2124 2196
imp 2111 2197
imp 321 2198
all 2199
all 2200
spec 628 114 795
spec 2201 17 2202
spec 2193 5 2203
spec 2189 1 2204
mp 321 2205 1625
mp 549 2206 795
mp 334 2207 795
mp 302 795 795
intro 2209
intro 2210
mp 304 2208 2211
intro 2212
dne 2213
mp 302 795 2214
intro 2215
+ 237 5
= 2217 1
mp 317 795 795
intro 2219
intro 2220
mp 333 795 2221
intro 2222
dne 2223
mp 315 2224 795
spec 3 1 795
= 2217 13
= 237 1
* 0 5
spec 49 5 795
= 237 1359
refl 66
law 2232
subst 2231 17 0 795 2233
subst 2228 2229 0 2230 2234
refl 301
law 2236
subst 2227 66 0 2235 2237
subst 2218 2 1 2226 2238
subst 2218 1 114 2225 2239
mp 302 795 2240
intro 2241
mp 703 2216 2242
intro 2243
dne 2244
intro 2245
intro 2246
gen 2247
gen 2248
gen 2249
gen 2250
mp 635 2173 2251
intro 2252
mp 546 795 795
intro 2254
intro 2255
mp 548 795 2256
intro 2257
dne 2258
mp 321 2259 795
= 2217 129
imp 2261 86
imp 658 2262
imp 2263 86
= 659 435
imp 2265 86
all 2266
imp 2267 86
imp 2268 86
imp 658 2269
imp 2270 86
imp 594 2266
imp 2272 86
+ 1296 1
= 2274 717
imp 2275 86
imp 2072 2276
imp 2277 86
= 114 1
imp 649 86
imp 2279 2280
= 171 435
imp 2282 86
all 2283
imp 2284 86
+ 595 5
= 2286 435
imp 2287 86
imp 2285 2288
imp 2289 86
= 590 717
imp 2291 86
all 2292
imp 2293 86
+ 1296 17
= 2295 717
imp 2296 86
imp 2294 2297
imp 2298 86
+ 436 1
= 2300 717
imp 2301 86
imp 2072 2302
imp 2303 86
= 129 5
imp 2305 612
imp 2306 86
imp 2304 2307
imp 2299 2308
= 569 837
imp 2310 86
all 2311
imp 2312 86
* 717 435
+ 2314 114
= 2315 837
imp 2316 86
imp 2313 2317
imp 2318 86
= 7 837
imp 2320 86
all 2321
imp 2322 86
+ 1153 1
= 2324 837
imp 2325 86
imp 2323 2326
imp 2327 86
= 435 5
imp 2279 86
imp 2329 2330
imp 2331 86
imp 2328 2332
imp 2319 2333
all 2334
= 590 877
imp 2336 86
all 2337
imp 2338 86
* 837 717
+ 2340 17
= 2341 877
imp 2342 86
imp 2339 2343
imp 2344 86
= 7 877
imp 2346 86
all 2347
imp 2348 86
+ 1852 1
= 2350 877
imp 2351 86
imp 2349 2352
imp 2353 86
= 717 5
imp 2355 612
imp 2356 86
imp 2354 2357
imp 2345 2358
all 2359
all 2360
= 590 913
imp 2362 86
all 2363
imp 2364 86
* 877 114
+ 2366 17
= 2367 913
imp 2368 86
imp 2365 2369
imp 2370 86
= 7 913
imp 2372 86
all 2373
imp 2374 86
+ 1873 1
= 2376 913
imp 2377 86
imp 2375 2378
imp 2379 86
imp 2380 614
imp 2371 2381
all 2382
all 2383
all 2384
= 596 941
imp 2386 86
imp 594 2387
imp 2388 86
= 605 941
imp 2390 86
imp 604 2391
imp 2392 86
imp 2393 614
imp 2389 2394
all 2395
all 2396
all 2397
all 2398
spec 621 435 795
spec 2399 129 2400
spec 2385 114 2401
spec 2361 5 2402
spec 2335 1 2403
spec 2309 17 2404
mp 2290 2405 795
mp 2273 2406 795
mp 649 795 795
intro 2408
intro 2409
mp 2281 2407 2410
intro 2411
dne 2412
subst 2278 5 17 2413 795
intro 2414
mp 594 795 795
mp 2265 2416 795
intro 2417
mp 2273 2415 2418
mp 600 795 2419
intro 2420
gen 2421
mp 2267 795 2422
intro 2423
dne 2424
intro 2425
mp 2268 795 795
intro 2427
intro 2428
mp 2270 795 2429
intro 2430
dne 2431
mp 2268 2426 2432
intro 2433
mp 658 795 795
intro 2435
intro 2436
mp 2270 795 2437
intro 2438
dne 2439
mp 658 2434 2440
intro 2441
imp 648 1678
imp 654 2271
imp 2444 86
imp 2443 2445
mp 2444 795 795
intro 2447
intro 2448
mp 2446 795 2449
intro 2450
dne 2451
mp 654 2452 795
mp 2271 2442 2453
intro 2454
mp 539 795 795
intro 2456
intro 2457
mp 541 795 2458
intro 2459
dne 2460
mp 539 2455 2461
intro 2462
mp 537 795 795
intro 2464
intro 2465
mp 541 795 2466
intro 2467
dne 2468
mp 537 2463 2469
intro 2470
mp 542 2471 795
mp 2264 795 2472
intro 2473
gen 2474
mp 544 2260 2475
intro 2476
dne 2477
intro 2478
intro 2479
intro 2480
gen 2481
gen 2482
gen 2483
gen 2484
mp 629 2253 2485
intro 2486
= 435 195
imp 2488 86
all 2489
spec 271 129 795
= 266 278
imp 2492 86
all 2493
imp 2494 86
= 266 568
imp 2496 86
all 2497
imp 2498 86
= 569 5
imp 2500 86
all 2501
imp 2502 86
imp 2503 270
imp 2499 2504
imp 110 270
imp 346 2506
all 2507
spec 127 51 795
spec 2508 170 2509
spec 2505 129 2510
imp 104 276
spec 177 0 795
spec 2512 17 2513
mp 1611 2514 1618
mp 2495 2511 2515
intro 2416
intro 2517
mp 599 795 2518
intro 2519
dne 2520
mp 594 2516 2521
mp 1654 2491 2522
= 129 17
imp 610 86
imp 2524 2525
imp 2526 86
= 569 6
imp 2528 86
all 2529
imp 2530 86
* 195 129
+ 2532 114
= 2533 717
imp 2534 86
imp 2531 2535
imp 2536 86
* 195 17
+ 2538 5
= 2539 717
imp 2540 86
imp 175 2541
imp 2542 86
= 115 435
imp 2544 86
all 2545
imp 2546 86
+ 435 1
= 2548 114
imp 2549 86
all 2550
imp 2551 86
+ 717 1
= 2553 5
imp 2554 86
all 2555
imp 2556 86
= 8 717
imp 2558 86
all 2559
imp 2560 86
= 435 1
imp 2561 2562
imp 2557 2563
spec 216 129 795
spec 2564 17 2565
= 590 170
imp 2567 86
all 2568
imp 2569 86
* 6 114
+ 2571 17
= 2572 837
+ 55 129
= 2574 837
imp 2575 1556
imp 2573 2576
imp 2570 2577
= 569 278
imp 2579 86
all 2580
imp 2581 86
* 170 5
+ 2583 114
= 2584 877
* 170 1
+ 2586 435
= 2587 877
imp 2588 206
imp 2585 2589
imp 2582 2590
all 2591
+ 570 1
= 2593 568
imp 2594 86
all 2595
imp 2596 86
* 278 5
+ 2598 129
= 2599 913
+ 283 17
= 2601 913
imp 2602 206
imp 2600 2603
imp 2597 2604
all 2605
all 2606
= 576 941
= 579 941
imp 2609 206
imp 2608 2610
imp 574 2611
all 2612
all 2613
all 2614
v n11
= 576 2616
= 579 2616
imp 2618 206
imp 2617 2619
imp 574 2620
all 2621
all 2622
all 2623
all 2624
spec 588 717 795
spec 2625 1 2626
spec 2615 5 2627
spec 2607 114 2628
spec 2592 17 2629
spec 2578 129 2630
mp 175 2631 795
mp 2540 2632 795
mp 2534 2633 795
mp 2552 2566 2634
= 2593 170
imp 2636 86
all 2637
imp 2638 86
* 6 435
+ 2640 129
= 2641 837
+ 55 17
= 2643 837
imp 2644 2561
imp 2642 2645
imp 2639 2646
s 717
+ 2648 1
= 2649 278
imp 2650 86
all 2651
imp 2652 86
+ 2583 435
= 2654 877
+ 2586 114
= 2656 877
imp 2657 206
imp 2655 2658
imp 2653 2659
all 2660
s 837
+ 2662 1
= 2663 568
imp 2664 86
all 2665
imp 2666 86
+ 2598 717
= 2668 913
imp 2669 2603
imp 2667 2670
all 2671
all 2672
spec 2615 114 2627
spec 2673 5 2674
spec 2661 129 2675
spec 2647 17 2676
mp 2531 2677 795
mp 2534 2678 795
mp 2540 2679 795
mp 2547 2635 2680
mp 2524 795 2681
+ 2532 5
= 2533 2683
+ 1 129
= 2685 42
imp 2686 2524
+ 1 435
= 2688 13
imp 2689 2329
all 2690
spec 46 114 795
spec 2691 5 2692
spec 2687 2532 2693
= 2641 1
= 837 1
= 2572 2643
refl 129
law 2698
subst 2085 129 17 2681 2699
refl 2539
law 2701
subst 2697 17 129 2700 2702
= 1 2572
subst 2704 2539 717 795 2702
subst 2696 2539 2683 2703 2705
subst 2695 717 2683 2706 795
mp 2684 2694 2707
mp 610 2682 2708
intro 2709
intro 2710
mp 2540 795 795
intro 2712
intro 2713
mp 2542 795 2714
intro 2715
dne 2716
mp 2540 2711 2717
intro 2718
mp 175 795 795
intro 2720
intro 2721
mp 2542 795 2722
intro 2723
dne 2724
mp 175 2719 2725
intro 2726
+ 1241 17
= 2728 837
imp 2729 86
imp 1593 2730
imp 2731 86
subst 2732 435 195 795 795
mp 2543 2727 2733
intro 2734
mp 2534 795 795
intro 2736
intro 2737
mp 2536 795 2738
intro 2739
dne 2740
mp 2534 2735 2741
intro 2742
mp 2531 795 795
intro 2744
intro 2745
mp 2536 795 2746
intro 2747
dne 2748
mp 2531 2743 2749
intro 2750
= 2593 5
imp 2752 86
all 2753
imp 2754 86
+ 1299 129
= 2756 837
imp 2757 86
imp 2755 2758
imp 2759 86
subst 2760 435 195 795 795
mp 2537 2751 2761
mp 2527 795 2762
intro 2763
gen 2764
mp 2490 2523 2765
intro 2766
dne 2767
intro 2768
intro 2769
gen 2770
gen 2771
gen 2772
gen 2773
gen 2774
gen 2775
mp 622 2487 2776
intro 2777
* 570 17
+ 2779 129
s 2780
+ 2781 1
= 2782 2780
imp 2783 86
all 2784
imp 2785 86
spec 183 576 795
* 570 5
+ 2788 114
+ 2789 1
= 2790 2780
imp 2791 86
all 2792
imp 2793 86
= 2782 2789
imp 2795 86
all 2796
imp 2797 86
* 2648 114
+ 2799 435
s 2800
+ 2801 1
* 2648 17
+ 2803 129
= 2802 2804
imp 2805 86
all 2806
imp 2807 86
+ 2804 1
= 2809 5
imp 2810 86
all 2811
imp 2812 86
= 2802 5
imp 2814 86
all 2815
imp 2816 86
imp 2813 2817
imp 2808 2818
* 2662 129
+ 2820 717
s 2821
+ 2822 1
= 2823 17
imp 2824 86
all 2825
imp 2826 86
= 2823 5
imp 2828 86
all 2829
imp 2830 86
imp 110 2831
imp 2827 2832
all 2833
s 576
spec 127 2835 795
spec 2834 579 2836
spec 2819 576 2837
+ 2779 570
+ 2839 1
= 2840 2789
imp 2841 86
all 2842
imp 2843 86
= 2782 2839
imp 2845 86
all 2846
imp 2847 86
+ 2799 2648
= 2802 2849
imp 2850 86
all 2851
imp 2852 86
+ 2849 1
= 2854 5
imp 2855 86
all 2856
imp 2857 86
imp 2858 2817
imp 2853 2859
+ 575 568
spec 2834 2861 2836
spec 2860 579 2862
+ 2779 568
+ 2864 1
= 2865 2839
imp 2866 86
all 2867
imp 2868 86
= 2782 2864
imp 2870 86
all 2871
imp 2872 86
+ 2799 570
= 2802 2874
imp 2875 86
all 2876
imp 2877 86
+ 2874 1
= 2879 5
imp 2880 86
all 2881
imp 2882 86
imp 2883 2817
imp 2878 2884
+ 575 278
spec 2834 2886 2836
spec 2885 2861 2887
= 2835 2886
= 2781 1
imp 2890 2817
spec 112 2835 795
spec 2891 2886 2892
= 1 2864
addS 575 114
law 2895
refl 2886
law 2897
subst 2894 2886 2835 2896 2898
mp 2889 2893 2899
mp 2873 2888 2900
+ 2779 1
= 2902 2779
imp 2903 86
all 2904
imp 2905 86
+ 2799 1
= 2907 2799
imp 2908 86
all 2909
imp 2910 86
+ 2799 5
= 2879 2912
imp 2913 86
all 2914
imp 2915 86
imp 2755 2916
imp 2911 2917
+ 2820 1
= 2919 2820
imp 2920 86
all 2921
imp 2922 86
+ 2820 17
+ 2924 1
+ 2820 5
= 2925 2926
imp 2927 86
all 2928
imp 2929 86
imp 110 2930
imp 2923 2931
all 2932
s 877
* 2934 435
+ 2935 1
= 2936 114
imp 2937 86
all 2938
imp 2939 86
+ 2935 17
+ 2941 1
= 2942 137
imp 2943 86
all 2944
imp 2945 86
imp 110 2946
imp 2940 2947
all 2948
all 2949
spec 146 575 795
spec 2950 575 2951
spec 2933 278 2952
spec 2918 568 2953
spec 99 575 795
mp 2906 2954 2955
mp 574 2956 795
mp 2869 2901 2957
mp 2848 2863 2958
+ 2788 1
= 2960 2789
imp 2961 86
all 2962
imp 2963 86
= 2840 2788
imp 2965 86
all 2966
imp 2967 86
= 2854 2803
imp 2969 86
all 2970
imp 2971 86
+ 2803 1
= 2973 5
imp 2974 86
all 2975
imp 2976 86
imp 2977 2858
imp 2972 2978
+ 2820 2662
+ 2980 1
= 2981 17
imp 2982 86
all 2983
imp 2984 86
= 2981 5
imp 2986 86
all 2987
imp 2988 86
imp 110 2989
imp 2985 2990
all 2991
spec 127 2861 795
spec 2992 578 2993
spec 2979 579 2994
* 570 170
+ 2996 1
= 2997 2788
imp 2998 86
all 2999
imp 3000 86
= 2840 2996
imp 3002 86
all 3003
imp 3004 86
* 2648 278
= 2854 3006
imp 3007 86
all 3008
imp 3009 86
+ 3006 1
= 3011 5
imp 3012 86
all 3013
imp 3014 86
imp 3015 2858
imp 3010 3016
* 568 6
spec 2992 3018 2993
spec 3017 578 3019
= 2861 3018
= 2839 1
imp 3022 2858
spec 112 2861 795
spec 3023 3018 3024
= 1 2996
mulS 568 5
law 3027
refl 3018
law 3029
subst 3026 3018 2861 3028 3030
mp 3021 3025 3031
mp 3005 3020 3032
= 2593 570
imp 3034 86
all 3035
imp 3036 86
= 2649 2648
imp 3038 86
all 3039
imp 3040 86
* 2648 5
= 3011 3042
imp 3043 86
all 3044
imp 3045 86
imp 1593 3046
imp 3041 3047
= 2663 2662
imp 3049 86
all 3050
imp 3051 86
* 2662 17
+ 3053 1
* 2662 5
= 3054 3055
imp 3056 86
all 3057
imp 3058 86
imp 110 3059
imp 3052 3060
all 3061
+ 2934 1
= 3063 114
imp 3064 86
all 3065
imp 3066 86
* 2934 17
+ 3068 1
= 3069 150
imp 3070 86
all 3071
imp 3072 86
imp 110 3073
imp 3067 3074
all 3075
all 3076
spec 159 568 795
spec 3077 568 3078
spec 3062 6 3079
spec 3048 1 3080
spec 99 568 795
mp 3037 3081 3082
mp 188 3083 795
mp 3001 3033 3084
mp 2968 2995 3085
= 579 579
spec 2962 17 795
refl 579
law 3089
mp 3087 3088 3090
intro 3091
mp 2964 3086 3092
mp 2844 2959 3093
mp 2798 2838 3094
= 579 576
= 2789 1
imp 3097 2813
spec 112 579 795
spec 3098 576 3099
= 1 2780
refl 576
law 3102
subst 3101 576 435 795 3103
subst 3097 435 576 3104 795
mp 3096 3100 3105
mp 2794 3095 3106
mp 2786 2787 3107
intro 3108
imp 206 86
spec 566 1 795
spec 565 5 3111
mp 3110 3112 795
mp 188 3109 3113
intro 3114
dne 3115
intro 3116
intro 3117
intro 3118
gen 3119
gen 3120
gen 3121
gen 3122
gen 3123
gen 3124
mp 589 2778 3125
intro 3126
imp 1531 86
spec 212 1 795
spec 211 5 3129
imp 123 86
= 8 114
imp 3132 86
all 3133
imp 3134 86
imp 3131 3135
spec 208 5 795
spec 3136 1 3137
mp 202 3138 795
mp 206 3130 3139
imp 611 123
spec 112 5 795
spec 3141 1 3142
refl 1
law 3144
subst 1531 1 5 795 3145
mp 106 3143 3146
mp 110 795 3147
intro 3148
mp 3128 3140 3149
intro 3150
gen 3151
gen 3152
mp 567 3127 3153
intro 3154
= 301 129
imp 3156 86
imp 300 3157
imp 3158 86
imp 3159 86
all 3160
imp 3161 86
imp 3162 86
all 3163
imp 3164 86
imp 270 3165
spec 313 5 795
spec 3166 1 3167
spec 1615 1 1616
spec 104 1 795
mp 104 3169 3170
subst 193 0 1 795 1621
mp 193 795 3172
intro 3173
mp 1613 3171 3174
mp 270 3168 3175
imp 1974 86
imp 648 193
imp 609 86
all 3179
imp 3180 86
imp 654 3181
imp 3182 86
imp 3178 3183
imp 3184 86
imp 3185 86
all 3186
imp 3187 86
spec 3186 5 795
imp 542 2186
imp 609 2084
all 3191
imp 2196 2111
all 3193
all 3194
spec 553 114 795
spec 3195 17 3196
spec 3192 5 3197
spec 3190 1 3198
mp 305 3199 795
mp 549 3189 3200
intro 3201
mp 3188 795 3202
intro 3203
gen 3204
mp 307 795 3205
intro 3206
dne 3207
mp 3177 795 3208
intro 3209
gen 3210
mp 310 3176 3211
intro 3212
dne 3213
mp 562 795 3214
intro 3215
= 0 0
imp 193 3217
* 5 0
+ 3219 1
= 3220 17
imp 3221 86
imp 350 3222
imp 3223 86
imp 3224 86
all 3225
imp 3226 86
imp 270 3227
imp 3228 86
imp 3218 3229
imp 3230 86
spec 560 0 795
intro 1621
mp 3218 795 3233
imp 270 1613
spec 191 0 795
spec 3235 1 3236
mp 270 3237 795
subst 1531 1 0 795 3145
mp 1612 3238 3239
intro 3240
dne 3241
intro 3242
mp 3228 3234 3243
intro 3244
mp 3231 3232 3245
intro 3246
mp 562 795 3247
intro 3248
mp 194 3216 3249
intro 3250
dne 3251
gen 3252
gen 3253
mp 564 3155 3254
intro 3255
spec 3235 17 3236
= 266 170
imp 3258 86
all 3259
imp 3260 86
imp 188 270
imp 3261 3262
spec 2508 195 2509
spec 3263 17 3264
spec 2512 1 2513
mp 104 3266 3170
mp 276 3265 3267
mp 304 795 1629
intro 3269
dne 3270
mp 300 3268 3271
mp 321 3257 3272
refl 17
law 3274
subst 316 17 0 795 3275
mp 1606 3273 3276
intro 3277
dne 3278
intro 3279
mp 533 795 3280
spec 543 1 795
mp 305 3282 795
intro 3283
intro 3284
mp 546 3281 3285
intro 3286
intro 3287
gen 3288
gen 3289
gen 3290
gen 3291
mp 554 3256 3292
intro 3293
+ 114 66
+ 0 67
= 3295 3296
imp 3297 86
all 3298
imp 3299 86
imp 3300 86
all 3301
imp 3302 86
spec 433 1 795
spec 432 5 3304
+ 129 66
= 3306 3296
imp 3307 86
all 3308
imp 3309 86
imp 3310 86
all 3311
imp 3312 86
+ 129 67
= 3295 3314
imp 3315 86
all 3316
imp 3317 86
imp 3318 86
all 3319
imp 3320 86
+ 129 150
+ 435 322
= 3322 3323
imp 3324 86
all 3325
imp 3326 86
imp 3327 86
all 3328
imp 3329 86
+ 435 150
+ 17 322
= 3331 3332
imp 3333 86
all 3334
imp 3335 86
imp 3336 86
all 3337
imp 3338 86
= 3322 3332
imp 3340 86
all 3341
imp 3342 86
imp 3343 86
all 3344
imp 3345 86
imp 3339 3346
imp 3330 3347
+ 435 469
= 3349 481
imp 3350 86
all 3351
imp 3352 86
imp 3353 86
all 3354
imp 3355 86
= 3349 472
imp 3357 86
all 3358
imp 3359 86
imp 3360 86
all 3361
imp 3362 86
imp 479 3363
imp 3356 3364
all 3365
spec 467 1 795
spec 466 5 3367
spec 3366 17 3368
spec 3348 0 3369
+ 114 67
= 3306 3371
imp 3372 86
all 3373
imp 3374 86
imp 3375 86
all 3376
imp 3377 86
= 423 3323
imp 3379 86
all 3380
imp 3381 86
imp 3382 86
all 3383
imp 3384 86
imp 3339 3385
spec 491 1 795
spec 490 17 3387
spec 3386 5 3388
= 67 435
imp 3390 86
all 3391
imp 3392 86
+ 435 1153
+ 17 1688
= 3394 3395
imp 3396 86
all 3397
imp 3398 86
imp 3399 86
all 3400
imp 3401 86
imp 3402 3339
imp 3393 3403
= 322 717
imp 3405 86
all 3406
imp 3407 86
+ 114 1852
+ 17 1731
= 3409 3410
imp 3411 86
all 3412
imp 3413 86
imp 3414 86
all 3415
imp 3416 86
imp 3417 479
imp 3408 3418
all 3419
spec 501 1 795
spec 500 114 3421
spec 3420 17 3422
spec 3404 5 3423
mp 515 795 795
intro 3425
intro 3426
mp 517 795 3427
intro 3428
dne 3429
mp 378 795 795
intro 3431
intro 3432
mp 514 3430 3433
intro 3434
dne 3435
mp 378 3424 3436
mp 446 3437 795
mp 3378 3389 3438
mp 3321 3370 3439
spec 504 1 795
spec 503 17 3441
mp 374 795 795
intro 3443
intro 3444
mp 517 795 3445
intro 3446
dne 3447
mp 374 3442 3448
mp 3313 3440 3449
mp 3303 3305 3450
mp 255 795 3451
mp 378 795 3436
imp 721 374
imp 509 3454
all 3455
imp 3456 86
imp 3393 3457
imp 3458 86
imp 3459 86
imp 757 3460
mp 3459 795 795
intro 3462
intro 3463
mp 3461 795 3464
intro 3465
dne 3466
mp 3456 795 795
intro 3468
intro 3469
mp 3458 3467 3470
intro 3471
dne 3472
spec 3455 1 3473
+ 435 66
= 3475 3296
imp 3476 86
all 3477
imp 3478 86
imp 3479 86
all 3480
imp 3481 86
spec 432 114 3304
= 3475 3314
imp 3484 86
all 3485
imp 3486 86
imp 3487 86
all 3488
imp 3489 86
+ 717 150
= 3491 3323
imp 3492 86
all 3493
imp 3494 86
imp 3495 86
all 3496
imp 3497 86
= 3491 3332
imp 3499 86
all 3500
imp 3501 86
imp 3502 86
all 3503
imp 3504 86
imp 3339 3505
imp 3498 3506
+ 837 469
= 3508 481
imp 3509 86
all 3510
imp 3511 86
imp 3512 86
all 3513
imp 3514 86
= 3508 472
imp 3516 86
all 3517
imp 3518 86
imp 3519 86
all 3520
imp 3521 86
imp 479 3522
imp 3515 3523
all 3524
spec 466 114 3367
spec 3525 17 3526
spec 3507 0 3527
+ 435 67
= 3306 3529
imp 3530 86
all 3531
imp 3532 86
imp 3533 86
all 3534
imp 3535 86
spec 3386 114 3388
= 67 717
imp 3538 86
all 3539
imp 3540 86
= 1853 3410
imp 3542 86
all 3543
imp 3544 86
imp 3545 86
all 3546
imp 3547 86
imp 3548 3339
imp 3541 3549
+ 114 1873
+ 17 1875
= 3551 3552
imp 3553 86
all 3554
imp 3555 86
imp 3556 86
all 3557
imp 3558 86
imp 3559 479
imp 912 3560
all 3561
spec 500 129 3421
spec 3562 17 3563
spec 3550 114 3564
mp 509 3565 795
+ 129 1688
= 3394 3567
imp 3568 86
all 3569
imp 3570 86
imp 3571 86
all 3572
imp 3573 86
+ 717 1852
= 3575 3410
imp 3576 86
all 3577
imp 3578 86
imp 3579 86
all 3580
imp 3581 86
+ 17 1852
+ 717 1731
= 3583 3584
imp 3585 86
all 3586
imp 3587 86
imp 3588 86
all 3589
imp 3590 86
imp 3582 3591
+ 17 1873
= 3593 1876
imp 3594 86
all 3595
imp 3596 86
imp 3597 86
all 3598
imp 3599 86
imp 3559 3600
all 3601
spec 491 129 795
spec 3602 114 3603
spec 3592 17 3604
mp 3574 3605 795
mp 1849 3566 3606
mp 3536 3537 3607
mp 3490 3528 3608
mp 374 3442 795
mp 3313 3609 3610
mp 3482 3483 3611
mp 378 3474 3612
mp 509 3613 795
intro 3614
intro 3615
gen 3616
mp 520 3453 3617
intro 3618
mp 523 3452 3619
intro 3620
intro 3621
intro 3622
gen 3623
gen 3624
gen 3625
gen 3626
mp 532 3294 3627
intro 3628
+ 0 471
= 470 3630
imp 3631 86
all 3632
imp 3633 86
imp 3634 86
all 3635
imp 3636 86
+ 17 2008
= 3638 424
imp 3639 86
all 3640
imp 3641 86
spec 3635 0 795
+ 5 2001
= 3644 3296
spec 3640 1 795
= 3638 1
= 150 1
+ 0 150
= 1 3649
= 3649 1
+ 0 1359
spec 3 1359 795
= 3649 2
refl 3296
law 3655
subst 3654 67 1359 2142 3656
subst 3651 3652 1359 3653 3657
subst 3650 3296 1359 3658 3656
subst 3648 1359 3296 3659 2142
= 1 150
refl 67
law 3662
subst 3661 67 5 795 3663
subst 611 67 3296 3660 3664
+ 5 0
add0 5
law 3667
= 3638 25
refl 3644
law 3670
subst 3669 2001 0 2017 3671
subst 3647 3666 5 3668 3672
subst 3647 5 3296 3665 3673
mp 3645 3646 3674
intro 3675
mp 3642 3643 3676
intro 3677
mp 3637 795 3678
intro 3679
gen 3680
mp 235 795 3681
intro 3682
dne 3683
intro 3684
gen 3685
gen 3686
mp 505 3629 3687
intro 3688
+ 114 1688
= 1841 3690
imp 3691 86
all 3692
imp 3693 86
imp 3694 86
all 3695
imp 3696 86
+ 129 1731
= 1853 3698
imp 3699 86
all 3700
imp 3701 86
imp 3702 86
all 3703
imp 3704 86
+ 717 1873
+ 435 1875
= 3706 3707
imp 3708 86
all 3709
imp 3710 86
imp 3711 86
all 3712
imp 3713 86
* 837 237
+ 435 3715
= 3716 3698
imp 3717 86
all 3718
imp 3719 86
spec 3712 66 795
* 717 66
+ 129 3722
* 717 67
+ 114 3724
= 3723 3725
spec 3718 67 795
= 3716 1
* 1151 5
+ 129 3729
* 837 114
* 3731 17
+ 435 3732
= 3733 1
+ 435 1151
= 3735 1
= 1841 1
+ 114 1152
* 3731 5
+ 129 3739
= 3740 1
* 1 896
+ 3742 114
* 837 150
+ 129 3744
= 1 3745
= 3745 1
+ 114 3742
= 130 2685
spec 15 114 795
spec 3749 3742 3750
= 3745 130
= 3744 1
* 717 1359
* 837 778
= 3755 1
* 1 1151
* 5 3731
= 3758 56
* 1 837
= 1731 3760
spec 63 717 795
spec 3761 17 3762
refl 3757
law 3764
subst 3759 1151 896 3763 3765
* 1 717
* 3767 17
* 5 837
* 3769 1
* 5 1731
= 3770 3771
spec 83 1 795
spec 82 717 3773
spec 3772 17 3774
* 1688 17
* 1852 114
= 3777 1241
spec 3761 1 3762
refl 3776
law 3780
subst 3778 1688 3767 3779 3781
= 1 3777
* 1852 1
* 837 56
= 3784 3785
* 1873 1
* 877 56
= 3787 3788
all 3789
spec 83 717 795
spec 3790 1 3791
spec 3786 17 3792
subst 3783 3776 3754 3793 3781
subst 3756 3776 3768 3782 3794
subst 3756 3768 3757 3775 3795
subst 3756 3757 3742 3766 3796
= 3744 1731
refl 3724
law 3799
subst 3798 67 1359 2142 3800
subst 3753 3754 3742 3797 3801
refl 3725
law 3803
subst 3752 3724 3742 3802 3804
subst 3747 3748 3743 3751 3805
subst 3746 3725 3743 3806 3804
= 3740 130
= 3739 1
* 896 1
* 114 837
* 3811 5
= 3812 1
* 17 3767
* 114 3769
= 3815 1
* 1359 717
* 778 1
* 5 322
= 3818 3819
spec 82 17 3773
spec 3820 717 3821
* 67 717
* 150 837
= 3824 3760
refl 3823
law 3826
subst 3825 67 1359 2142 3827
= 1 3824
= 1176 1401
all 3830
spec 83 17 795
spec 3831 1 3832
spec 1318 717 3833
subst 3829 3823 3814 3834 3827
subst 3816 3823 3817 3828 3835
subst 3816 3817 3742 3822 3836
* 17 1688
* 114 1852
= 3839 322
refl 3838
law 3841
subst 3840 1688 3767 3779 3842
* 3811 1
* 114 1731
= 3844 3845
spec 3831 717 3832
spec 3846 1 3847
subst 3813 3838 3814 3843 3848
subst 3813 3814 3742 3837 3849
= 3739 61
refl 1152
law 3852
subst 3851 1151 896 3763 3853
subst 3809 3810 3742 3850 3854
refl 3738
law 3856
subst 3808 1152 3742 3855 3857
subst 3741 3748 3743 3751 3858
subst 3741 3743 3725 3807 3859
+ 129 61
= 1841 3861
= 1 3731
refl 1151
law 3864
subst 3863 1151 435 795 3865
refl 439
law 3867
subst 3862 435 1151 3866 3868
subst 3737 3738 3725 3860 3869
subst 3736 439 3725 3870 795
+ 435 1359
= 3733 3872
refl 3730
law 3874
subst 3873 1151 435 795 3875
subst 3734 437 3725 3871 3876
* 5 896
+ 3878 129
= 1 3733
+ 129 3878
= 2548 2688
spec 15 129 795
spec 3882 3878 3883
= 3733 2548
= 3732 1
* 896 5
* 3811 17
= 3888 1
* 5 717
* 17 3890
* 114 891
= 3892 1
* 771 717
* 17 322
= 797 3895
spec 1319 17 1320
spec 3896 717 3897
* 66 717
* 237 837
= 3900 3760
spec 2140 5 2141
refl 3899
law 3903
subst 3901 66 771 3902 3904
= 1 3900
* 114 67
= 238 3907
spec 3831 5 3832
spec 3908 717 3909
subst 3906 3899 3891 3910 3904
subst 3893 3899 3894 3905 3911
subst 3893 3894 3878 3898 3912
* 17 1153
* 837 17
* 114 3915
= 3916 322
spec 3761 5 3762
refl 3914
law 3919
subst 3917 1153 3890 3918 3920
spec 3846 5 3847
subst 3889 3914 3891 3921 3922
subst 3889 3891 3878 3913 3923
= 3732 1359
refl 3729
law 3926
subst 3925 1151 896 3763 3927
subst 3886 3887 3878 3924 3928
subst 3885 3729 3878 3929 3875
subst 3734 3881 3879 3884 3930
subst 3880 3730 3879 3931 3875
= 3716 2548
= 3715 1
* 717 771
* 837 741
= 3936 1
* 5 1151
* 17 3731
= 3939 67
refl 3938
law 3941
subst 3940 1151 896 3763 3942
* 3890 17
* 891 1
* 17 1731
= 3945 3946
spec 1319 717 1320
spec 3947 17 3948
* 1153 17
* 3915 114
= 3951 1241
refl 3950
law 3953
subst 3952 1153 3890 3918 3954
= 1 3951
* 3915 1
* 837 67
= 3957 3958
spec 3790 5 3791
spec 3959 17 3960
subst 3956 3950 3935 3961 3954
subst 3937 3950 3944 3955 3962
subst 3937 3944 3938 3949 3963
subst 3937 3938 3878 3943 3964
= 3715 1731
refl 3722
law 3967
subst 3966 66 771 3902 3968
subst 3934 3935 3878 3965 3969
refl 3723
law 3971
subst 3933 3722 3878 3970 3972
subst 3728 3881 3879 3884 3973
subst 3728 3879 3730 3932 3974
subst 3728 3730 3725 3877 3975
mp 3726 3727 3976
intro 3977
mp 3720 3721 3978
intro 3979
mp 3714 795 3980
intro 3981
gen 3982
mp 442 795 3983
intro 3984
dne 3985
mp 3705 795 3986
intro 3987
gen 3988
mp 445 795 3989
intro 3990
dne 3991
mp 3697 795 3992
intro 3993
gen 3994
mp 495 795 3995
intro 3996
dne 3997
intro 3998
intro 3999
gen 4000
gen 4001
gen 4002
gen 4003
mp 502 3689 4004
intro 4005
spec 1847 1 795
= 472 470
spec 1835 5 795
+ 129 1144
= 1 4010
refl 470
law 4012
subst 4011 470 472 795 4013
mp 4008 4009 4014
intro 4015
mp 1837 4007 4016
intro 4017
mp 1849 795 4018
intro 4019
gen 4020
mp 475 795 4021
intro 4022
dne 4023
mp 1840 795 4024
intro 4025
gen 4026
mp 478 795 4027
intro 4028
dne 4029
intro 4030
gen 4031
gen 4032
gen 4033
mp 492 4006 4034
intro 4035
= 3394 3690
imp 4037 86
all 4038
imp 4039 86
imp 4040 86
all 4041
imp 4042 86
= 3575 3698
imp 4044 86
all 4045
imp 4046 86
imp 4047 86
all 4048
imp 4049 86
+ 837 1873
= 4051 3707
imp 4052 86
all 4053
imp 4054 86
imp 4055 86
all 4056
imp 4057 86
* 913 5
+ 877 4059
* 913 1
+ 717 4061
= 4060 4062
imp 4063 86
all 4064
imp 4065 86
imp 4066 86
all 4067
imp 4068 86
* 877 135
+ 837 4070
= 4071 3707
imp 4072 86
all 4073
imp 4074 86
spec 4067 137 795
* 837 137
+ 717 4077
* 837 25
+ 129 4079
= 4078 4080
spec 4073 25 795
= 4071 1
+ 717 3731
+ 4084 1852
* 877 129
+ 837 4086
* 877 17
+ 4087 4088
= 4089 1
+ 435 3915
+ 4091 1852
+ 717 2366
+ 4093 4088
= 4094 1
+ 1853 3915
+ 717 4088
+ 4097 2366
= 4098 1
+ 3698 3915
+ 435 1873
+ 4101 2366
= 4102 1
+ 891 129
+ 3760 4104
* 877 137
+ 435 4106
= 1 4107
= 4107 1
+ 3760 891
+ 129 4110
* 5 877
* 114 877
+ 4112 4113
+ 435 4114
= 4115 1
+ 129 891
+ 3760 4117
+ 435 4113
+ 4112 4119
+ 4112 1
= 4120 4121
spec 3882 891 3883
refl 4118
law 4124
subst 4122 4117 4104 4123 4125
+ 435 4121
+ 4112 2548
= 4127 4128
+ 717 8
+ 5 2553
= 4130 4131
all 4132
spec 34 129 795
spec 4133 3760 4134
spec 4129 891 4135
subst 4116 4118 4105 4126 4136
= 4107 2548
= 4106 1
* 837 42
+ 5 114
* 877 4141
= 4142 1
+ 1731 3915
+ 1873 2366
= 4145 1
+ 3760 3915
+ 4112 2366
= 4148 4121
* 1 877
= 1875 4150
spec 63 837 795
spec 4151 17 4152
refl 4147
law 4154
subst 4149 3915 891 4153 4155
+ 1 2366
= 4145 4157
spec 4151 1 4152
refl 4144
law 4160
subst 4158 1731 3760 4159 4161
subst 4146 4147 4110 4156 4162
* 877 8
+ 1873 1875
= 4164 4165
* 913 8
+ 4059 4061
= 4167 4168
all 4169
spec 71 837 795
spec 4170 1 4171
spec 4166 17 4172
subst 4143 4144 4110 4163 4173
= 4106 1875
+ 1 114
= 115 4176
spec 15 17 795
spec 4177 1 4178
refl 4079
law 4180
subst 4175 25 42 4179 4181
subst 4139 4140 4110 4174 4182
refl 4080
law 4184
subst 4138 4079 4110 4183 4185
subst 4109 4111 4105 4137 4186
subst 4108 4080 4105 4187 4185
+ 3760 129
+ 4189 891
+ 4112 435
+ 4191 4113
= 4192 1
+ 4191 1
= 4194 4128
+ 954 5
+ 4196 1
+ 954 8
= 4197 4198
all 4199
spec 23 3760 795
spec 4200 129 4201
spec 4195 891 4202
subst 4193 4118 4105 4126 4203
+ 4189 3915
+ 4191 2366
= 4206 4194
refl 4205
law 4208
subst 4207 3915 891 4153 4209
= 4102 4157
= 4101 1
+ 129 3760
spec 3882 3760 3883
= 4101 2548
refl 3698
law 4216
subst 4215 1731 3760 4159 4217
subst 4212 4213 4189 4214 4218
refl 4100
law 4220
subst 4211 3698 4189 4219 4221
subst 4103 4205 4190 4210 4222
subst 4103 4190 4105 4204 4223
subst 4103 4105 4080 4188 4224
= 4098 4157
refl 4096
law 4227
subst 4226 1853 3698 795 4228
subst 4099 4100 4080 4225 4229
+ 891 435
+ 3769 4231
= 1 4098
+ 3769 435
+ 4234 891
+ 927 717
+ 4236 4113
= 4237 1
+ 435 891
+ 3769 4239
+ 717 4113
+ 927 4241
+ 927 1
= 4242 4243
+ 1 717
= 2553 4245
spec 15 435 795
spec 4246 891 4247
refl 4240
law 4249
subst 4244 4239 4231 4248 4250
+ 4236 1
+ 927 2553
= 4252 4253
* 114 913
+ 4255 5
+ 4256 1
+ 4255 8
= 4257 4258
all 4259
spec 23 3769 795
spec 4260 435 4261
spec 4254 891 4262
subst 4238 4240 4232 4251 4263
+ 4234 3915
+ 4236 2366
= 4266 4252
refl 4265
law 4268
subst 4267 3915 891 4153 4269
= 4097 1
+ 435 3769
spec 4246 3769 4247
= 4097 2553
spec 4151 5 4152
refl 1853
law 4276
subst 4274 1852 3769 4275 4277
subst 4271 4272 4234 4273 4278
subst 4226 1853 4234 4279 4228
subst 4099 4265 4235 4270 4280
subst 4099 4235 4232 4264 4281
subst 4233 4096 4232 4282 4228
+ 4231 3769
+ 4113 717
+ 4285 927
= 4286 1
+ 891 4234
+ 4113 4243
+ 4113 1
+ 927 4290
= 4289 4291
* 129 913
+ 4293 8
+ 4293 1
+ 5 4295
= 4294 4296
all 4297
spec 34 891 795
spec 4298 3769 4299
spec 4292 435 4300
+ 891 4272
+ 717 927
+ 4113 4303
= 4304 4290
refl 4302
law 4306
subst 4305 4272 4234 4273 4307
+ 4285 1
+ 4113 2553
= 4309 4310
+ 4293 5
+ 4312 1
= 4313 4294
all 4314
spec 23 891 795
spec 4315 435 4316
spec 4311 3769 4317
subst 4287 4302 4288 4308 4318
subst 4287 4288 4232 4301 4319
+ 4231 1852
+ 4285 4088
= 4322 4309
refl 4321
law 4324
subst 4323 1852 3769 4275 4325
+ 1 4088
= 4094 4327
= 4093 1
= 4093 2553
refl 4091
law 4331
subst 4330 3915 891 4153 4332
subst 4329 4239 4231 4248 4333
refl 4092
law 4335
subst 4328 4091 4231 4334 4336
subst 4095 4321 4284 4326 4337
subst 4095 4284 4232 4320 4338
subst 4095 4232 4096 4283 4339
subst 4095 4096 4080 4230 4340
= 4089 4327
refl 4085
law 4343
subst 4342 4084 4091 795 4344
subst 4090 4092 4080 4341 4345
+ 3811 717
+ 3769 4347
= 1 4089
+ 4347 3769
* 129 877
+ 4351 837
+ 4352 927
= 4353 1
+ 3769 717
+ 3811 4355
+ 4351 4243
+ 4351 1
+ 927 4358
= 4357 4359
* 435 913
+ 4361 8
+ 4361 1
+ 5 4363
= 4362 4364
all 4365
spec 34 3811 795
spec 4366 3769 4367
spec 4360 717 4368
+ 717 3769
+ 3811 4370
+ 837 927
+ 4351 4372
= 4373 4358
+ 837 1
+ 1 837
= 4375 4376
spec 15 717 795
spec 4377 3769 4378
refl 4371
law 4380
subst 4374 4370 4355 4379 4381
+ 4352 1
+ 4351 4375
= 4383 4384
+ 4361 5
+ 4386 1
= 4387 4362
all 4388
spec 23 3811 795
spec 4389 717 4390
spec 4385 3769 4391
subst 4354 4371 4356 4382 4392
subst 4354 4356 4348 4369 4393
+ 4347 1852
+ 4352 4088
= 4396 4383
refl 4395
law 4398
subst 4397 1852 3769 4275 4399
= 4087 1
+ 717 3811
spec 4377 3811 4378
= 4087 4375
spec 4151 114 4152
refl 4084
law 4406
subst 4404 3731 3811 4405 4407
subst 4401 4402 4347 4403 4408
subst 4342 4084 4347 4409 4344
subst 4090 4395 4350 4400 4410
subst 4090 4350 4348 4394 4411
subst 4349 4085 4348 4412 4344
+ 3769 3811
+ 717 4414
+ 927 4351
+ 837 4416
= 4417 1
+ 3769 4402
+ 837 4351
+ 927 4420
= 4421 4243
refl 4419
law 4423
subst 4422 4402 4347 4403 4424
+ 837 4243
+ 927 4375
= 4426 4427
+ 877 8
+ 877 1
+ 5 4430
= 4429 4431
all 4432
spec 34 717 795
spec 4433 3769 4434
spec 4428 3811 4435
subst 4418 4419 4348 4425 4436
= 4071 4375
= 4070 1
* 837 4141
+ 17 129
* 877 4441
= 4442 1
+ 1852 3731
+ 4088 4086
= 4445 1
+ 3769 3731
+ 927 4086
= 4448 4243
refl 4447
law 4450
subst 4449 3731 3811 4405 4451
+ 1 4086
= 4445 4453
refl 4444
law 4455
subst 4454 1852 3769 4275 4456
subst 4446 4447 4414 4452 4457
* 877 25
+ 4088 1875
= 4459 4460
spec 4170 5 4171
spec 4461 114 4462
subst 4443 4444 4414 4458 4463
= 4070 1875
spec 3749 5 3750
refl 4077
law 4467
subst 4465 137 4141 4466 4468
subst 4439 4440 4414 4464 4469
refl 4078
law 4471
subst 4438 4077 4414 4470 4472
subst 4083 4415 4348 4437 4473
subst 4083 4348 4085 4413 4474
subst 4083 4085 4080 4346 4475
mp 4081 4082 4476
intro 4477
mp 4075 4076 4478
intro 4479
mp 4069 795 4480
intro 4481
gen 4482
mp 3701 795 4483
intro 4484
dne 4485
mp 4058 795 4486
intro 4487
gen 4488
mp 3704 795 4489
intro 4490
dne 4491
mp 4050 795 4492
intro 4493
gen 4494
mp 442 795 4495
intro 4496
dne 4497
mp 4043 795 4498
intro 4499
gen 4500
mp 445 795 4501
intro 4502
dne 4503
intro 4504
intro 4505
gen 4506
gen 4507
gen 4508
gen 4509
mp 468 4036 4510
intro 4511
+ 114 148
= 471 4513
imp 4514 86
all 4515
imp 4516 86
= 471 148
imp 4518 86
all 4519
imp 4520 86
+ 129 5
= 438 4522
imp 4523 86
all 4524
imp 4525 86
= 438 129
imp 4527 86
all 4528
imp 4529 86
imp 4526 4530
imp 1087 4531
= 1688 5
imp 4533 86
all 4534
imp 4535 86
= 1688 18
imp 4537 86
all 4538
imp 4539 86
= 1688 17
imp 4541 86
all 4542
imp 4543 86
imp 4540 4544
imp 4536 4545
all 4546
spec 421 114 795
spec 4547 17 4548
spec 4532 150 4549
= 150 150
spec 4519 5 795
refl 150
law 4553
mp 4551 4552 4554
intro 4555
mp 4521 4550 4556
= 322 423
spec 4515 1 795
= 469 1
= 1 4513
refl 423
law 4562
subst 4561 423 424 795 4563
+ 0 469
= 1 4565
= 4565 1
+ 0 1241
spec 3 1241 795
= 4565 2
spec 1326 1 1327
refl 424
law 4572
subst 4570 322 1241 4571 4573
subst 4567 4568 1241 4569 4574
subst 4566 424 1241 4575 4573
subst 4560 1241 424 4576 4571
subst 4560 424 423 4564 4577
mp 4558 4559 4578
intro 4579
mp 4517 4557 4580
mp 496 795 4581
intro 4582
gen 4583
mp 427 795 4584
intro 4585
dne 4586
mp 404 795 4587
intro 4588
gen 4589
mp 430 795 4590
intro 4591
dne 4592
intro 4593
gen 4594
gen 4595
mp 434 4512 4596
intro 4597
+ 5 17
= 322 4599
imp 4600 86
all 4601
imp 4602 86
= 471 18
imp 4604 86
all 4605
imp 4606 86
imp 4607 1077
imp 1396 4608
= 438 18
imp 4610 86
all 4611
imp 4612 86
imp 4613 1087
imp 1083 4614
all 4615
spec 416 17 795
spec 4616 1 4617
spec 4609 5 4618
mp 412 4619 795
spec 2148 1 2149
subst 1077 8 13 4621 795
mp 4603 4620 4622
intro 4623
intro 4624
gen 4625
gen 4626
gen 4627
mp 422 4598 4628
intro 4629
+ 114 17
= 471 4631
imp 4632 86
all 4633
+ 129 114
+ 4635 1
= 4636 129
imp 4637 86
all 4638
imp 4639 86
spec 94 129 795
subst 4536 0 17 3276 4641
intro 4642
= 115 0
imp 4644 86
all 4645
imp 4646 86
spec 250 17 795
+ 114 129
+ 4649 1
+ 0 129
= 4650 4651
imp 4652 86
all 4653
imp 4654 86
+ 4522 1
+ 0 5
= 4656 4657
imp 4658 86
all 4659
imp 4660 86
= 130 0
imp 4662 86
all 4663
imp 4664 86
imp 4661 4665
+ 435 5
+ 4667 1
= 4668 18
imp 4669 86
all 4670
imp 4671 86
= 2548 17
imp 4673 86
all 4674
imp 4675 86
imp 4672 4676
all 4677
spec 168 17 795
spec 4678 0 4679
spec 4666 114 4680
= 4636 4651
imp 4682 86
all 4683
imp 4684 86
= 4650 4635
imp 4686 86
all 4687
imp 4688 86
+ 129 435
+ 4690 1
+ 435 129
= 4691 4692
imp 4693 86
all 4694
imp 4695 86
+ 4692 1
= 4697 5
imp 4698 86
all 4699
imp 4700 86
= 4691 5
imp 4702 86
all 4703
imp 4704 86
imp 4701 4705
imp 4696 4706
+ 0 114
+ 435 717
+ 4709 1
= 4710 17
imp 4711 86
all 4712
imp 4713 86
= 4710 5
imp 4715 86
all 4716
imp 4717 86
imp 110 4718
imp 4714 4719
all 4720
+ 17 114
spec 127 4722 795
spec 4721 4631 4723
spec 4707 4708 4724
= 4722 4631
= 4649 1
imp 4727 4705
spec 112 4722 795
spec 4728 4631 4729
= 1 4635
spec 3749 17 3750
refl 4631
law 4733
subst 4731 4631 4722 4732 4734
mp 4726 4730 4735
mp 4689 4725 4736
= 130 4651
imp 4738 86
all 4739
imp 4740 86
= 4697 435
imp 4742 86
all 4743
imp 4744 86
= 2548 5
imp 4746 86
all 4747
imp 4748 86
imp 4749 4701
imp 4745 4750
+ 717 435
+ 4752 1
= 4753 17
imp 4754 86
all 4755
imp 4756 86
= 4753 5
imp 4758 86
all 4759
imp 4760 86
imp 110 4761
imp 4757 4762
all 4763
spec 127 4631 795
spec 4764 114 4765
spec 4751 4708 4766
mp 4640 4767 795
= 114 4708
= 129 1
imp 4770 4749
spec 112 114 795
spec 4771 4708 4772
= 1 4651
spec 3 114 795
refl 4708
law 4776
subst 4774 4708 114 4775 4777
mp 4769 4773 4778
mp 4741 4768 4779
mp 4685 4737 4780
mp 4655 4681 4781
mp 4647 4648 4782
mp 315 4643 4783
intro 4784
= 2300 129
imp 4786 86
all 4787
imp 4788 86
= 4636 436
imp 4790 86
all 4791
imp 4792 86
= 4697 1151
imp 4794 86
all 4795
imp 4796 86
+ 1151 1
= 4798 5
imp 4799 86
all 4800
imp 4801 86
imp 4802 4701
imp 4797 4803
spec 4764 471 4765
spec 4804 114 4805
= 4631 471
= 4635 1
imp 4808 4701
spec 112 4631 795
spec 4809 471 4810
= 1 436
refl 471
law 4813
subst 4812 471 4631 795 4814
mp 4807 4811 4815
mp 4793 4806 4816
= 2073 129
imp 4818 86
all 4819
imp 4820 86
= 2300 1144
imp 4822 86
all 4823
imp 4824 86
* 717 114
= 4798 4826
imp 4827 86
all 4828
imp 4829 86
+ 4826 1
= 4831 5
imp 4832 86
all 4833
imp 4834 86
imp 4835 4802
imp 4830 4836
+ 3731 1
= 4838 17
imp 4839 86
all 4840
imp 4841 86
= 4838 5
imp 4843 86
all 4844
imp 4845 86
imp 110 4846
imp 4842 4847
all 4848
spec 127 471 795
spec 4849 469 4850
spec 4837 114 4851
= 2548 435
imp 4853 86
all 4854
imp 4855 86
= 2553 717
imp 4857 86
all 4858
imp 4859 86
= 4798 1153
imp 4861 86
all 4862
imp 4863 86
imp 110 4864
imp 4860 4865
= 4375 837
imp 4867 86
all 4868
imp 4869 86
+ 3915 1
= 4871 1852
imp 4872 86
all 4873
imp 4874 86
imp 110 4875
imp 4870 4876
all 4877
= 4430 114
imp 4879 86
all 4880
imp 4881 86
+ 4088 1
= 4883 150
imp 4884 86
all 4885
imp 4886 86
imp 110 4887
imp 4882 4888
all 4889
all 4890
spec 159 129 795
spec 4891 129 4892
spec 4878 1 4893
spec 4866 5 4894
spec 99 129 795
mp 4856 4895 4896
mp 206 4897 3139
mp 4825 4852 4898
= 469 114
= 1144 1
imp 4901 4835
spec 112 469 795
spec 4902 114 4903
mp 4900 4904 795
mp 4821 4899 4905
mp 4789 4817 4906
mp 4640 4785 4907
mp 1400 795 4908
intro 4909
= 1688 129
imp 4911 86
all 4912
imp 4913 86
spec 4912 1 795
= 1833 4635
+ 1 1153
= 4917 2685
= 1153 129
imp 4918 4919
+ 1 3915
= 4921 13
= 3915 5
imp 4922 4923
all 4924
spec 46 438 795
spec 4925 114 4926
spec 4920 129 4927
= 3394 1
+ 1144 438
+ 4826 1153
= 4931 1
* 435 25
* 717 137
= 4934 1
= 4934 1688
refl 4933
law 4937
subst 4936 25 5 795 4938
subst 4935 436 4635 795 4939
= 1 4934
* 717 115
+ 4826 1688
= 4942 4943
* 837 8
+ 1852 1731
= 4945 4946
all 4947
spec 71 435 795
spec 4948 17 4949
spec 4944 1 4950
subst 4941 4933 4930 4951 4938
subst 4932 4933 4635 4940 4952
= 3394 4917
= 1 4826
refl 1144
law 4956
subst 4955 1144 129 795 4957
refl 1833
law 4959
subst 4954 129 1144 4958 4960
subst 4929 4930 4635 4953 4961
mp 4916 4928 4962
mp 1397 4915 4963
intro 4964
mp 4914 795 4965
intro 4966
gen 4967
mp 109 795 4968
intro 4969
dne 4970
mp 1400 795 4971
intro 4972
mp 202 4910 4973
intro 4974
dne 4975
mp 1400 795 4976
intro 4977
gen 4978
mp 4634 795 4979
intro 4980
dne 4981
mp 1396 795 4982
intro 4983
gen 4984
mp 403 795 4985
intro 4986
dne 4987
intro 4988
intro 4989
gen 4990
gen 4991
gen 4992
mp 417 4630 4993
intro 4994
mp 384 795 795
intro 4996
intro 4997
mp 386 795 4998
intro 4999
dne 5000
mp 255 795 795
intro 5002
intro 5003
mp 383 5001 5004
intro 5005
dne 5006
mp 255 795 5007
mp 386 795 3445
intro 5009
dne 5010
mp 374 795 5011
mp 764 795 795
intro 5013
intro 5014
mp 766 820 5015
intro 5016
dne 5017
spec 763 1 5018
mp 378 5019 795
mp 374 5020 795
intro 5021
intro 5022
gen 5023
mp 390 5012 5024
intro 5025
mp 393 5008 5026
intro 5027
intro 5028
gen 5029
gen 5030
gen 5031
mp 400 4995 5032
intro 5033
+ 17 51
+ 5035 1
+ 5 51
= 5036 5037
imp 5038 86
all 5039
imp 5040 86
= 4656 18
imp 5042 86
all 5043
imp 5044 86
= 130 17
imp 5046 86
all 5047
imp 5048 86
imp 5045 5049
all 5050
spec 168 5 795
spec 5051 1 5052
spec 166 51 5053
= 171 5037
imp 5055 86
all 5056
imp 5057 86
= 5036 170
imp 5059 86
all 5060
imp 5061 86
+ 114 51
+ 5063 1
= 5064 278
imp 5065 86
all 5066
imp 5067 86
= 5064 5
imp 5069 86
all 5070
imp 5071 86
imp 1593 5072
imp 5068 5073
+ 1 51
+ 129 51
+ 5076 1
= 5077 17
imp 5078 86
all 5079
imp 5080 86
= 5077 5
imp 5082 86
all 5083
imp 5084 86
imp 110 5085
imp 5081 5086
all 5087
spec 127 5037 795
spec 5088 6 5089
spec 5074 5075 5090
= 5037 6
= 5035 1
imp 5093 5072
spec 112 5037 795
spec 5094 6 5095
+ 51 5
= 1 170
= 170 1
spec 2148 51 2149
= 1 5035
s 3666
+ 17 0
s 5103
= 5104 195
refl 5102
law 5106
subst 5105 3666 5 3668 5107
addS 5 0
law 5109
subst 5093 5102 6 5108 5110
refl 5037
law 5112
subst 5101 5037 6 5111 5113
subst 5099 5037 5097 5100 5114
refl 6
law 5116
subst 5098 6 5097 5115 5117
subst 5093 5097 6 5118 5100
mp 5092 5096 5119
mp 5062 5091 5120
= 7 5037
imp 5122 86
all 5123
imp 5124 86
imp 188 1593
imp 2570 5126
= 569 17
imp 5128 86
all 5129
imp 5130 86
imp 110 2503
imp 5131 5132
all 5133
spec 127 6 795
spec 5134 195 5135
spec 5127 5075 5136
mp 175 5137 795
= 195 5075
= 6 1
imp 5140 188
spec 112 195 795
spec 5141 5075 5142
= 1 5037
spec 15 1 795
spec 14 51 5145
refl 5075
law 5147
subst 5144 5075 266 5146 5148
= 5037 1
+ 1 0
s 5151
= 5102 195
add0 1
law 5154
refl 5152
law 5156
subst 5153 5151 1 5155 5157
addS 1 0
law 5159
subst 5150 5152 195 5158 5160
subst 5144 5075 195 5161 5148
subst 5140 5075 266 5146 5162
subst 5140 266 5075 5149 5163
mp 5139 5143 5164
mp 5125 5138 5165
mp 5058 5121 5166
mp 5041 5054 5167
intro 5168
gen 5169
gen 5170
mp 370 5034 5171
intro 5172
imp 334 86
all 5174
imp 5175 86
imp 2065 86
all 5177
imp 5178 86
spec 5177 1 795
imp 542 2065
imp 609 2097
all 5182
imp 2196 2124
all 5184
all 5185
spec 338 114 795
spec 5186 17 5187
spec 5183 5 5188
spec 5181 1 5189
mp 305 5190 795
mp 334 5180 5191
intro 5192
mp 5179 795 5193
intro 5194
gen 5195
mp 307 795 5196
intro 5197
dne 5198
mp 5176 795 5199
intro 5200
gen 5201
mp 310 3176 5202
intro 5203
dne 5204
mp 365 795 5205
intro 5206
= 5 5
imp 193 5208
+ 56 17
= 5210 17
imp 5211 86
all 5212
imp 5213 86
imp 5214 86
imp 188 5215
imp 5216 86
imp 270 5217
imp 5218 86
imp 5209 5219
imp 5220 86
spec 363 5 795
intro 1244
mp 5209 795 5223
mp 5218 5224 3243
intro 5225
mp 5221 5222 5226
intro 5227
mp 365 795 5228
intro 5229
mp 194 5207 5230
intro 5231
dne 5232
gen 5233
gen 5234
mp 367 5173 5235
intro 5236
mp 317 795 3280
mp 300 795 3271
spec 325 5 795
mp 304 795 2211
intro 5241
dne 5242
mp 302 5240 5243
intro 5244
mp 327 5239 5245
intro 5246
intro 5247
mp 331 5238 5248
intro 5249
intro 5250
gen 5251
gen 5252
gen 5253
gen 5254
mp 339 5237 5255
intro 5256
spec 271 1 795
mp 270 5258 795
imp 1968 86
all 5260
imp 5261 86
imp 1981 86
all 5263
imp 5264 86
subst 341 5 195 795 1244
= 7 170
imp 5267 86
all 5268
imp 5269 86
+ 2586 5
= 5271 129
imp 5272 86
all 5273
imp 5274 86
imp 5275 86
imp 5270 5276
imp 5277 86
imp 5278 86
all 5279
spec 295 1 795
spec 294 17 5281
+ 2598 1
= 5283 435
imp 5284 86
imp 1573 5285
imp 5286 86
imp 5287 86
all 5288
imp 5289 86
imp 5290 86
all 5291
imp 5292 86
= 7 570
imp 5294 86
all 5295
imp 5296 86
+ 575 1
= 5298 717
imp 5299 86
imp 5297 5300
imp 5301 86
imp 5302 86
all 5303
imp 5304 86
imp 5305 86
all 5306
imp 5307 86
spec 5306 1 795
= 171 278
imp 5310 86
all 5311
imp 5312 86
imp 5313 5273
imp 5314 86
spec 5288 5 795
mp 5313 795 795
mp 5272 5317 795
intro 5318
mp 5315 5316 5319
intro 5320
mp 5290 5309 5321
intro 5322
mp 5308 795 5323
intro 5324
gen 5325
mp 5274 795 5326
intro 5327
dne 5328
intro 5329
mp 5275 795 795
intro 5331
intro 5332
mp 5277 795 5333
intro 5334
dne 5335
mp 5275 5330 5336
intro 5337
mp 5270 795 795
intro 5339
intro 5340
mp 5277 795 5341
intro 5342
dne 5343
mp 5270 5338 5344
intro 5345
mp 5278 5346 795
mp 5293 795 5347
intro 5348
gen 5349
mp 5280 5282 5350
intro 5351
dne 5352
subst 5265 195 5 5266 5353
mp 5262 795 5354
intro 5355
gen 5356
mp 198 5259 5357
intro 5358
dne 5359
intro 5360
gen 5361
gen 5362
mp 314 5257 5363
intro 5364
= 284 170
imp 5366 86
all 5367
imp 5368 86
imp 5369 86
imp 282 5370
imp 5371 86
imp 5372 86
all 5373
imp 5374 86
imp 294 5375
all 5376
= 5271 0
imp 5378 86
all 5379
imp 5380 86
imp 5381 86
imp 5270 5382
imp 5383 86
imp 5384 86
all 5385
imp 5386 86
ind 294
+ 55 0
= 5389 0
imp 5390 86
all 5391
imp 5392 86
imp 5393 86
imp 276 5394
imp 5395 86
spec 5385 0 795
spec 276 1 795
mp 276 795 5398
* 195 0
+ 5400 0
= 5401 0
spec 5391 0 795
* 6 0
+ 5404 0
= 5405 1
mul0 195
law 5407
add0 5400
law 5409
subst 5406 5400 0 5408 5410
mp 5402 5403 5411
intro 5412
mp 5393 5399 5413
intro 5414
mp 5396 5397 5415
intro 5416
mp 5387 5388 5417
+ 578 5
= 5419 278
imp 5420 86
all 5421
imp 5422 86
imp 5423 86
imp 1573 5424
imp 5425 86
imp 5426 86
all 5427
imp 5428 86
mp 288 795 795
intro 5430
intro 5431
mp 290 795 5432
intro 5433
dne 5434
* 570 1
+ 5436 5
= 5437 568
imp 5438 86
all 5439
imp 5440 86
imp 5441 86
imp 5297 5442
imp 5443 86
imp 5444 86
all 5445
imp 5446 86
= 6 278
imp 5448 86
s 170
+ 5450 1
= 5451 568
imp 5452 86
all 5453
imp 5454 86
+ 578 170
= 5456 278
imp 5457 86
all 5458
imp 5459 86
imp 5460 86
imp 5455 5461
imp 5462 86
spec 5445 6 795
= 171 568
imp 5465 86
all 5466
imp 5467 86
imp 5099 86
s 278
+ 5470 1
= 5471 5
imp 5472 86
all 5473
imp 5474 86
imp 5469 5475
imp 1593 5476
spec 212 6 795
spec 5477 278 5478
mp 5468 5479 795
mp 5449 5480 795
mp 5455 795 5481
+ 283 6
= 5483 170
spec 5458 1 795
+ 575 170
= 5486 1
s 284
+ 575 17
s 5489
= 5490 195
refl 5488
law 5492
subst 5491 284 17 795 5493
addS 283 5
law 5495
subst 5487 5488 170 5494 5496
mp 5484 5485 5497
intro 5498
mp 5460 5482 5499
intro 5500
mp 5463 5464 5501
intro 5502
mp 5447 795 5503
intro 5504
+ 578 0
= 5506 278
imp 5507 86
all 5508
imp 5509 86
imp 5510 86
imp 2499 5511
imp 5512 86
spec 5445 0 795
spec 276 114 795
mp 2499 795 5515
* 278 195
+ 5517 0
= 5518 170
spec 5508 195 795
+ 3018 0
= 5521 1
+ 283 278
= 2861 1
+ 61 1
+ 61 170
= 5525 5526
= 1 568
subst 5098 6 278 795 5117
refl 278
law 5530
subst 5528 278 6 5529 5531
+ 55 6
refl 5533
law 5534
subst 5527 6 278 5532 5535
subst 5524 5483 170 5497 5536
mulS 278 1
law 5538
add0 5517
law 5540
subst 5522 5517 5523 5539 5541
subst 5522 5523 170 5537 5542
mp 5519 5520 5543
intro 5544
mp 5510 5516 5545
intro 5546
mp 5513 5514 5547
intro 5548
mp 5447 795 5549
intro 5550
mp 5449 5505 5551
intro 5552
dne 5553
mp 5447 795 5554
intro 5555
gen 5556
mp 287 5435 5557
intro 5558
dne 5559
intro 5560
mp 282 795 795
intro 5562
intro 5563
mp 290 795 5564
intro 5565
dne 5566
mp 282 5561 5567
mp 5429 795 5568
intro 5569
gen 5570
mp 293 795 5571
intro 5572
dne 5573
intro 5574
gen 5575
mp 5377 5418 5576
gen 5577
mp 296 5365 5578
intro 5579
gen 3267
mp 277 5580 5581
intro 5582
spec 200 1 795
mp 194 5584 3241
intro 5585
gen 5586
mp 272 5583 5587
intro 5588
mp 94 795 1251
spec 89 1 795
mp 89 795 5591
intro 796
gen 5593
mp 258 5592 5594
intro 5595
mp 261 5590 5596
intro 5597
gen 5598
mp 265 5589 5599
intro 5600
spec 216 1 795
spec 215 0 5602
mp 249 5603 795
mp 104 5604 3170
intro 5605
gen 5606
mp 251 5601 5607
intro 5608
* 595 1
= 5610 148
imp 5611 86
all 5612
imp 5613 86
spec 5612 1 795
= 1295 1
* 129 150
= 5617 471
refl 3907
law 5619
subst 5618 67 5 795 5620
* 1 741
= 1 5617
= 5617 1
* 114 1359
* 129 778
= 5626 1
* 1 237
* 5 595
= 5629 56
spec 1326 17 1327
refl 5628
law 5632
subst 5630 237 741 5631 5633
* 1241 17
* 773 1
* 5 471
= 5636 5637
spec 82 114 3773
spec 5638 17 5639
* 322 17
* 469 114
= 5642 1241
refl 5641
law 5644
subst 5643 322 1241 4571 5645
= 1 5642
spec 1338 1 1339
spec 3830 17 5648
subst 5647 5641 5625 5649 5645
subst 5627 5641 5635 5646 5650
subst 5627 5635 5628 5640 5651
subst 5627 5628 5622 5634 5652
subst 5618 67 1359 2142 5620
subst 5624 5625 5622 5653 5654
subst 5623 3907 5622 5655 5620
= 1306 1
* 17 1241
= 1309 1
* 1359 114
spec 3820 114 3821
* 67 114
= 1323 1325
refl 5662
law 5664
subst 5663 67 1359 2142 5665
= 1 1323
spec 1318 114 3833
subst 5667 5662 5658 5668 5665
subst 5659 5662 5660 5666 5669
subst 5659 5660 5622 5661 5670
= 1345 322
refl 3895
law 5673
subst 5672 322 1241 4571 5674
* 861 1
* 114 471
= 5676 5677
spec 3831 114 3832
spec 5678 1 5679
subst 5657 3895 5658 5675 5680
subst 5657 5658 5622 5671 5681
= 1295 61
refl 238
law 5684
subst 5683 237 741 5631 5685
subst 5616 797 5622 5682 5686
subst 5616 5622 3907 5656 5687
subst 5616 3907 150 5621 5688
mp 239 5615 5689
intro 5690
mp 5614 795 5691
intro 5692
gen 5693
mp 235 795 5694
intro 5695
dne 5696
intro 5697
gen 5698
gen 5699
gen 5700
mp 246 5609 5701
intro 5702
imp 119 86
= 223 222
= 115 129
imp 5706 86
all 5707
imp 5708 86
= 222 1278
imp 5710 1649
imp 5709 5711
= 1278 223
imp 5713 610
imp 5049 5714
all 5715
spec 228 5 795
spec 5716 17 5717
spec 5712 1 5718
imp 1583 86
imp 5720 1556
spec 208 17 795
spec 5721 5 5722
mp 5704 5723 795
mp 688 5719 5724
* 114 6
= 1 5726
refl 222
law 5728
subst 5727 222 223 795 5729
mp 5705 5725 5730
subst 341 5 17 5731 1244
mp 37 795 5732
intro 5733
= 1278 222
= 114 17
imp 5735 5736
imp 134 5737
* 129 195
= 5739 223
imp 5740 2305
imp 4676 5741
all 5742
spec 228 17 795
spec 5743 5 5744
spec 5738 1 5745
mp 119 5746 795
mp 224 5747 795
mp 37 795 5748
intro 5749
mp 5704 5734 5750
intro 5751
dne 5752
intro 5753
gen 5754
gen 5755
gen 5756
mp 232 5703 5757
intro 5758
* 1 6
= 5760 0
= 129 130
+ 129 0
= 1 5763
refl 2012
law 5765
subst 5764 2012 114 2014 5766
subst 5762 0 1 3239 5767
subst 4770 115 17 795 5768
intro 5769
= 5525 0
+ 771 1
= 5772 0
imp 5773 193
spec 220 61 795
spec 5774 1 5775
+ 771 5
= 5777 1
* 5 170
= 1 5779
mulS 1 5
law 5781
refl 5760
law 5783
subst 5780 5760 5525 5782 5784
subst 5778 5760 0 795 5785
mp 5771 5776 5786
mp 193 5770 5787
intro 5788
+ 5726 5760
+ 5726 0
= 5790 5791
+ 1 5779
= 5793 5151
= 5779 0
imp 5794 5795
* 17 278
+ 1 5797
= 5798 13
= 5797 5
imp 5799 5800
all 5801
spec 46 5760 795
spec 5802 0 5803
spec 5796 5726 5804
* 129 170
+ 5806 5779
= 5807 1
* 115 6
* 4522 170
= 5810 1
* 17 6
* 114 170
= 5813 1
+ 5806 0
= 1 5815
add0 5726
law 5817
refl 5791
law 5819
subst 5816 5791 5726 5818 5820
= 1 5806
refl 5726
law 5823
subst 5822 5726 5812 795 5824
subst 5814 5726 5791 5821 5825
* 1 170
= 5810 5827
refl 5809
law 5829
subst 5828 115 17 795 5830
subst 5811 5812 5791 5826 5831
+ 778 114
+ 61 5833
+ 1 5834
= 1 5810
* 4176 5097
+ 5 129
+ 51 17
* 5838 5839
= 5840 1
+ 1 61
+ 5842 5833
+ 5 771
+ 5844 1
+ 5 5772
= 5845 5846
spec 23 1 795
spec 22 61 5848
spec 5847 5833 5849
* 1 5097
* 114 5097
+ 5851 5852
* 5 5839
* 129 5839
+ 5854 5855
= 5856 1
+ 5842 5852
+ 5844 5855
= 5859 5845
= 5855 1
+ 114 778
spec 3749 778 3750
* 114 51
+ 5864 150
* 129 51
+ 5866 148
= 5867 1
+ 114 150
+ 129 148
= 5870 130
refl 5869
law 5872
subst 5871 150 778 1328 5873
+ 1 148
= 5867 5875
spec 53 114 795
refl 5865
law 5878
subst 5876 5864 114 5877 5879
subst 5868 5869 5862 5874 5880
* 129 266
+ 5866 471
= 5882 5883
* 435 8
+ 436 438
= 5885 5886
all 5887
spec 71 114 795
spec 5888 51 5889
spec 5884 5 5890
subst 5861 5865 5862 5881 5891
subst 5861 5862 5833 5863 5892
refl 5858
law 5894
subst 5860 5852 5833 5893 5895
+ 1 5855
= 5856 5897
= 5854 1
+ 52 61
* 5 51
+ 5901 771
+ 1 771
= 5902 5903
spec 53 1 795
refl 5900
law 5906
subst 5904 52 1 5905 5907
* 5 266
+ 5901 56
= 5909 5910
spec 71 1 795
spec 70 51 5912
spec 5911 5 5913
subst 5899 5900 5842 5908 5914
refl 5853
law 5916
subst 5898 5851 5842 5915 5917
subst 5857 5858 5843 5896 5918
* 5838 1
+ 56 471
= 5920 5921
spec 77 1 795
spec 76 114 5923
spec 5922 5097 5924
subst 5841 5853 5843 5919 5925
subst 5841 5843 5835 5850 5926
* 4176 6
* 5838 170
= 5929 5920
refl 5928
law 5931
subst 5930 6 5097 5115 5932
spec 3749 1 3750
subst 5828 115 4176 5934 5830
subst 5811 5928 5837 5933 5935
subst 5811 5837 5835 5927 5936
subst 5836 5809 5835 5937 5830
+ 5833 5842
+ 736 129
+ 5940 5844
= 5941 1
+ 61 114
+ 1 5943
+ 778 5944
+ 771 129
+ 5 5946
+ 736 5947
= 5948 1
+ 778 5943
+ 1 5950
+ 736 5946
+ 5 5952
= 5953 8
+ 736 5772
+ 736 1
+ 771 5956
= 5955 5957
+ 856 8
+ 856 1
+ 5 5960
= 5959 5961
all 5962
spec 34 778 795
spec 5963 61 5964
spec 5958 114 5965
refl 5951
law 5967
subst 5954 5950 5834 5966 5968
+ 736 8
+ 5 5956
= 5970 5971
spec 5963 1 5964
spec 5972 5943 5973
subst 5949 5951 5835 5969 5974
+ 114 5842
+ 778 5976
+ 129 5844
+ 736 5978
= 5979 5956
= 5978 1
+ 114 61
+ 1 5982
+ 129 771
+ 5 5984
= 5985 8
spec 3749 61 3750
refl 5983
law 5988
subst 5986 5982 5943 5987 5989
+ 129 8
+ 5 130
= 5991 5992
+ 435 8
+ 5 2548
= 5994 5995
all 5996
spec 34 114 795
spec 5997 1 5998
spec 5993 61 5999
subst 5981 5983 5944 5990 6000
refl 5977
law 6002
subst 5980 5976 5944 6001 6003
+ 5940 1
+ 736 130
= 6005 6006
+ 856 5
+ 6008 1
= 6009 5959
all 6010
spec 23 778 795
spec 6011 114 6012
spec 6007 5842 6013
subst 5942 5977 5945 6004 6014
subst 5942 5945 5835 5975 6015
+ 5833 5760
+ 5940 5779
= 6018 6005
= 5779 1
= 5779 56
subst 6021 6 5097 5115 5784
subst 6020 5851 5842 5915 6022
refl 6017
law 6024
subst 6019 5760 5842 6023 6025
= 5807 5793
= 5806 1
= 5806 471
subst 6029 6 5097 5115 5824
subst 6028 5852 5833 5893 6030
refl 5790
law 6032
subst 6027 5726 5833 6031 6033
subst 5808 6017 5939 6026 6034
subst 5808 5939 5835 6016 6035
subst 5808 5835 5809 5938 6036
subst 5808 5809 5791 5832 6037
mp 5792 5805 6038
mp 5761 5789 6039
mp 5736 795 6040
intro 6041
gen 6042
mp 118 795 6043
intro 6044
dne 6045
intro 6046
intro 6047
gen 6048
gen 6049
gen 6050
mp 229 5759 6051
intro 6052
+ 5 195
= 6054 0
= 195 0
imp 6055 6056
imp 219 6057
all 6058
= 5151 0
imp 6060 3217
ind 219
mp 6061 6062 3233
= 9 0
nz 8
law 6065
s 18
= 6067 1
+ 17 6
= 1 6069
addS 5 1
law 6071
refl 6054
law 6073
subst 6070 6054 9 6072 6074
subst 6068 6054 0 795 6075
mp 6064 6066 6076
intro 6077
dne 6078
intro 6079
intro 6080
gen 6081
mp 6059 6063 6082
gen 6083
mp 221 6053 6084
intro 6085
= 171 17
imp 6087 86
all 6088
imp 6089 86
spec 183 5 795
spec 5134 1 5135
spec 1595 5 6092
imp 612 1593
imp 123 6094
spec 212 5 795
spec 6095 1 6096
mp 110 6097 795
mp 189 6098 795
mp 188 6093 6099
mp 206 6100 795
mp 6090 6091 6101
intro 6102
dne 6103
intro 6104
intro 6105
gen 6106
gen 6107
mp 217 6086 6108
intro 6109
mp 194 5584 795
= 569 114
imp 6112 86
all 6113
imp 6114 86
spec 6113 1 795
+ 568 5
= 6117 1
= 1 135
refl 137
law 6120
subst 6119 137 17 795 6121
subst 316 17 137 6122 3275
= 6117 130
+ 51 4176
+ 114 195
+ 129 6
= 1 6127
= 6127 1
+ 114 266
+ 129 5097
= 6131 1
+ 51 115
+ 51 4522
= 6134 266
refl 6133
law 6136
subst 6135 115 4176 5934 6137
+ 129 266
+ 51 130
= 6139 6140
spec 5997 51 5998
spec 6141 1 6142
subst 6132 6133 6125 6138 6143
= 6127 130
refl 6126
law 6146
subst 6145 195 266 5163 6147
subst 6129 6130 6125 6144 6148
subst 6128 6126 6125 6149 6147
+ 51 114
+ 6151 1
+ 51 129
+ 6153 5
= 6154 1
+ 6153 1
= 6156 6140
+ 5097 1
+ 51 8
= 6158 6159
all 6160
spec 23 51 795
spec 6161 114 6162
spec 6157 1 6163
subst 6155 6133 6125 6138 6164
= 6117 13
= 568 1
spec 3749 51 3750
= 1 5076
= 5076 1
s 2012
s 5763
= 6172 195
refl 6171
law 6174
subst 6173 2012 114 2014 6175
addS 114 0
law 6177
subst 6170 6171 278 6176 6178
refl 5063
law 6180
subst 6169 5063 278 6179 6181
subst 6167 5063 6151 6168 6182
refl 590
law 6184
subst 6166 278 6151 6183 6185
subst 6118 6152 6125 6165 6186
subst 6118 6125 6126 6150 6187
subst 6124 195 5 5266 6188
subst 6118 137 17 6123 6189
mp 1586 6116 6190
intro 6191
mp 6115 795 6192
intro 6193
gen 6194
mp 198 6111 6195
intro 6196
dne 6197
mp 1589 795 6198
intro 6199
= 114 115
= 1 2012
add0 17
law 6203
refl 5103
law 6205
subst 6202 5103 17 6204 6206
subst 6201 0 1 3239 6207
subst 2279 25 5 795 6208
mp 37 795 6209
intro 6210
dne 6211
mp 1589 795 6212
intro 6213
mp 194 6200 6214
intro 6215
dne 6216
mp 1589 795 6217
intro 6218
gen 6219
mp 109 795 6220
intro 6221
dne 6222
intro 6223
intro 6224
gen 6225
gen 6226
mp 213 6110 6227
intro 6228
imp 188 86
= 8 170
imp 6231 86
all 6232
imp 6233 86
imp 6230 6234
all 6235
imp 208 6236
all 6237
imp 104 86
imp 6239 249
all 6240
ind 208
mp 104 795 3170
intro 6243
dne 6244
intro 6245
gen 6246
mp 6241 6242 6247
= 8 568
imp 6249 86
all 6250
imp 6251 86
spec 177 1 795
spec 176 17 6253
spec 5721 1 795
imp 1583 2531
spec 177 17 795
spec 6256 1 6257
mp 123 6258 795
subst 2503 195 5 5266 6259
mp 1589 795 6260
intro 6261
mp 3131 6255 6262
mp 3135 6254 6263
subst 6252 195 5 5266 6264
mp 1484 795 6265
intro 6266
gen 6267
mp 198 6111 6268
intro 6269
dne 6270
mp 6234 795 6271
intro 6272
= 8 278
imp 6274 86
all 6275
imp 6276 86
spec 104 6 795
subst 6277 0 1 3239 6278
mp 6234 795 6279
intro 6280
mp 194 6273 6281
intro 6282
dne 6283
intro 6284
gen 6285
intro 6286
gen 6287
mp 6238 6248 6288
mp 209 6229 6289
intro 6290
imp 6056 86
= 6 195
imp 6293 86
all 6294
imp 6295 86
imp 6292 6296
imp 200 6297
all 6298
imp 3217 86
= 0 195
imp 6301 86
all 6302
imp 6303 86
imp 6300 6304
ind 200
mp 3217 795 1621
intro 6307
dne 6308
intro 6309
mp 6305 6306 6310
= 195 195
spec 6294 1 795
refl 195
law 6314
mp 6312 6313 6315
intro 6316
intro 6317
intro 6318
gen 6319
mp 6299 6311 6320
mp 201 6291 6321
intro 6322
mp 188 6093 795
spec 112 1 795
spec 111 5 6325
subst 341 5 1 795 1244
mp 1531 6326 6327
mp 206 6324 6328
mp 6090 6091 6329
intro 6330
intro 6331
gen 6332
gen 6333
mp 192 6323 6334
intro 6335
nz 1
law 6337
= 6054 3666
+ 1 6
= 6340 5151
= 6 0
imp 6341 6342
+ 1 170
= 6344 13
= 170 5
imp 6345 6346
all 6347
spec 46 195 795
spec 6348 0 6349
spec 6343 5 6350
= 6069 1
+ 170 5
= 6353 1
= 1 5103
refl 3666
law 6356
subst 6355 3666 5 3668 6357
subst 6354 5 3666 6358 795
+ 51 13
= 1 6353
+ 5839 5
= 6362 1
+ 51 18
= 6364 266
refl 6159
law 6366
subst 6365 8 13 4621 6367
+ 5839 1
+ 51 25
= 6369 6370
spec 6161 5 6162
spec 6371 1 6372
subst 6363 6159 6360 6368 6373
= 6353 13
refl 7
law 6376
subst 6375 6 5097 5115 6377
subst 6354 6158 6360 6374 6378
subst 6361 7 6360 6379 6377
+ 5 266
+ 17 5097
= 6382 1
+ 17 266
= 6384 6370
+ 114 8
+ 5 115
= 6386 6387
all 6388
spec 34 5 795
spec 6389 51 6390
spec 6385 1 6391
subst 6383 6159 6360 6368 6392
= 6069 25
subst 6394 195 266 5163 6074
subst 6352 6381 6360 6393 6395
subst 6352 6360 7 6380 6396
subst 6352 7 3666 6359 6397
mp 6339 6351 6398
mp 6056 6338 6399
mp 86 795 6400
intro 6401
gen 6402
mp 181 795 6403
intro 6404
dne 6405
intro 6406
gen 6407
mp 184 6336 6408
intro 6409
spec 2568 1 795
+ 278 5
= 6412 195
= 1 137
refl 25
law 6415
subst 6414 25 5 795 6416
subst 341 5 25 6417 1244
= 6412 1
+ 51 42
s 25
s 137
= 1 6422
= 6422 1
+ 42 51
+ 4141 51
= 6426 1
+ 1 5839
= 6381 6159
spec 34 1 795
spec 33 51 6430
spec 6429 17 6431
+ 1 5035
+ 5 5063
= 6434 8
spec 4177 51 4178
refl 6433
law 6437
subst 6435 5035 5839 6436 6438
+ 4141 1
= 6440 6387
spec 22 17 5848
spec 6441 51 6442
subst 6427 6433 6428 6439 6443
subst 6427 6428 6420 6432 6444
s 42
= 1 6426
+ 42 0
s 6448
+ 4141 0
s 6450
= 6451 195
add0 42
law 6453
refl 6449
law 6455
subst 6452 6448 42 6454 6456
addS 42 0
law 6458
subst 6427 6449 6446 6457 6459
refl 6425
law 6461
subst 6447 6425 6446 6460 6462
= 6422 195
refl 6421
law 6465
subst 6464 25 42 4179 6466
subst 6424 6446 6425 6463 6467
subst 6424 6425 6420 6445 6468
subst 6423 6421 6420 6469 6466
+ 6151 5
= 6471 1
+ 51 137
= 6473 266
refl 6370
law 6475
subst 6474 25 42 4179 6476
= 6152 6133
spec 6161 17 6162
spec 6478 1 6479
subst 6472 6370 6420 6477 6480
= 6412 13
= 278 1
= 1 5063
= 5063 1
= 6171 195
refl 5104
law 6487
subst 6486 5103 17 6204 6488
addS 17 0
law 6490
subst 6485 5104 170 6489 6491
refl 5035
law 6493
subst 6484 5035 170 6492 6494
subst 6483 5035 5839 6436 6495
refl 171
law 6497
subst 6482 170 5839 6496 6498
subst 6419 6369 6420 6481 6499
subst 6419 6420 6421 6470 6500
subst 6413 25 5 6418 6501
mp 172 6411 6502
intro 6503
mp 2570 795 6504
intro 6505
gen 6506
mp 109 795 6507
intro 6508
dne 6509
intro 6510
gen 6511
gen 6512
mp 178 6410 6513
intro 6514
spec 132 1 795
+ 115 5
= 6517 18
= 4656 115
= 4522 114
imp 6519 6520
+ 435 17
+ 6522 1
= 6523 8
= 6522 5
imp 6524 6525
all 6526
spec 40 115 795
spec 6527 17 6528
spec 6521 5 6529
+ 4522 17
= 6531 1
+ 1 4141
+ 135 5
= 1 6534
= 6534 1
+ 4441 5
= 6537 1
+ 5 4176
spec 6389 1 6390
spec 32 114 6540
+ 17 4522
= 6542 25
refl 6387
law 6544
subst 6543 115 4176 5934 6545
+ 4441 1
+ 17 130
= 6547 6548
= 161 6386
all 6550
spec 23 5 795
spec 6551 114 6552
spec 6549 1 6553
subst 6538 6387 6539 6546 6554
subst 6538 6539 6533 6541 6555
= 6534 13
refl 161
law 6558
subst 6557 137 4141 4466 6559
subst 6536 6440 6533 6556 6560
subst 6535 161 6533 6561 6559
+ 4176 5
+ 5838 17
= 6564 1
+ 1 137
+ 5 135
= 6567 8
refl 6566
law 6569
subst 6568 137 4141 4466 6570
+ 5838 1
= 6572 5992
spec 22 114 5848
spec 6573 5 6574
subst 6565 6566 6533 6571 6575
= 6531 42
refl 6517
law 6578
subst 6577 115 4176 5934 6579
subst 6532 6563 6533 6576 6580
subst 6532 6533 161 6562 6581
subst 6532 161 18 795 6582
mp 6518 6530 6583
mp 116 6516 6584
intro 6585
mp 134 795 6586
intro 6587
gen 6588
mp 164 795 6589
intro 6590
dne 6591
intro 6592
gen 6593
gen 6594
gen 6595
mp 169 6515 6596
intro 6597
+ 1282 1
= 6599 148
imp 6600 86
all 6601
imp 6602 86
* 717 129
+ 6604 1
= 6605 1282
imp 6606 86
all 6607
imp 6608 86
+ 778 471
+ 1282 6610
= 6611 148
spec 6607 6610 795
+ 736 61
+ 6604 6614
= 6615 1241
+ 717 17
= 1 6617
refl 4667
law 6619
subst 6618 4667 129 795 6620
subst 2085 129 4667 6621 2699
* 6617 5
+ 736 6623
+ 6604 6624
* 6617 1
= 6625 6626
= 1 4522
refl 115
law 6629
subst 6628 115 17 795 6630
subst 316 17 115 6631 3275
= 6625 1
+ 778 856
+ 1299 6634
+ 61 6635
* 4667 115
* 6617 4522
= 1 6638
= 6638 1
+ 5 435
* 6641 4176
+ 17 717
* 6643 5838
= 6644 1
+ 61 778
+ 1299 856
+ 6646 6647
+ 771 736
+ 3890 992
+ 6649 6650
= 6651 1
+ 778 6647
+ 61 6653
+ 736 6650
+ 771 6655
= 6656 5772
+ 3890 1
+ 736 6658
+ 3890 5956
= 6659 6660
spec 5963 1299 5964
spec 6661 856 6662
refl 6654
law 6664
subst 6657 6653 6635 6663 6665
+ 6649 1
= 6667 5957
+ 741 5
+ 6669 1
+ 741 8
= 6670 6671
all 6672
spec 23 61 795
spec 6673 778 6674
spec 6668 6647 6675
subst 6652 6654 6636 6666 6676
* 5 4176
* 435 4176
+ 6678 6679
* 17 5838
* 717 5838
+ 6681 6682
= 6683 1
+ 6646 6679
+ 6649 6682
= 6686 6667
= 6682 1
+ 438 1282
+ 1153 6604
= 6690 1
+ 1299 1282
+ 3890 6604
= 6693 6658
= 1688 3767
spec 63 435 795
spec 6695 114 6696
refl 6692
law 6698
subst 6694 1282 856 6697 6699
+ 1 6604
= 6690 6701
spec 6695 1 6696
refl 6689
law 6704
subst 6702 438 1299 6703 6705
subst 6691 6692 6647 6700 6706
* 717 8
+ 1153 1688
= 6708 6709
spec 4948 1 4949
spec 6710 114 6711
subst 6688 6689 6647 6707 6712
refl 6685
law 6714
subst 6687 6679 6647 6713 6715
+ 1 6682
= 6683 6717
= 6681 1
+ 56 778
+ 66 736
+ 1 736
= 6721 6722
= 67 1359
spec 63 5 795
spec 6724 1 6725
refl 6720
law 6727
subst 6723 56 61 6726 6728
* 114 8
+ 150 322
= 6730 6731
all 6732
spec 71 5 795
spec 6733 1 6734
spec 69 114 6735
subst 6719 6720 6646 6729 6736
refl 6680
law 6738
subst 6718 6678 6646 6737 6739
subst 6684 6685 6648 6716 6740
* 6643 1
+ 67 1688
= 6742 6743
* 137 1
+ 322 56
= 6745 6746
all 6747
spec 77 5 795
spec 6748 435 6749
spec 6744 4176 6750
subst 6645 6680 6648 6741 6751
subst 6645 6648 6636 6677 6752
* 6641 115
* 6643 4522
= 6755 6742
refl 6754
law 6757
subst 6756 115 4176 5934 6758
* 1 4522
= 6638 6760
spec 4246 5 4247
refl 6637
law 6763
subst 6761 4667 6641 6762 6764
subst 6640 6754 6642 6759 6765
subst 6640 6642 6636 6753 6766
subst 6639 6637 6636 6767 6764
+ 1299 778
+ 61 6769
+ 856 6770
+ 3890 736
+ 771 6772
+ 992 6773
= 6774 1
+ 856 6769
+ 61 6776
+ 992 6772
+ 771 6778
= 6779 5772
= 6778 1
+ 856 778
+ 1299 6782
+ 992 736
+ 3890 6784
= 6785 6658
+ 992 1
+ 1 992
= 6787 6788
spec 15 856 795
spec 6789 778 6790
refl 6783
law 6792
subst 6786 6782 6634 6791 6793
+ 992 6658
+ 3890 6787
= 6795 6796
+ 1102 8
+ 1102 1
+ 5 6799
= 6798 6800
all 6801
spec 34 856 795
spec 6802 1299 6803
spec 6797 778 6804
subst 6781 6783 6635 6794 6805
refl 6777
law 6807
subst 6780 6776 6635 6806 6808
+ 992 5772
+ 771 6787
= 6810 6811
spec 6802 61 6803
spec 6812 6769 6813
subst 6775 6777 6636 6809 6814
* 4667 1
+ 778 6816
+ 856 6817
+ 992 6624
= 6819 6787
= 6624 1
+ 61 1299
+ 778 6822
+ 771 3890
+ 736 6824
= 6825 1
+ 778 1299
+ 61 6827
+ 736 3890
+ 771 6829
= 6830 5772
= 5956 6722
spec 15 778 795
spec 6832 1299 6833
refl 6828
law 6835
subst 6831 6827 6769 6834 6836
spec 5958 1299 5965
subst 6826 6828 6770 6837 6838
= 6624 5956
= 6623 1
* 6641 1
* 6643 5
= 6843 1
+ 56 438
+ 66 1153
= 6846 1
+ 61 438
+ 771 1153
= 6849 5772
refl 6848
law 6851
subst 6850 438 1299 6703 6852
= 6846 4917
refl 6845
law 6855
subst 6854 56 61 6726 6856
subst 6847 6848 6822 6853 6857
spec 6744 1 6750
subst 6844 6845 6822 6858 6859
= 6623 61
refl 6816
law 6862
subst 6861 4667 6641 6762 6863
subst 6841 6842 6822 6860 6864
refl 6817
law 6866
subst 6840 6816 6822 6865 6867
subst 6821 6823 6770 6839 6868
refl 6818
law 6870
subst 6820 6817 6770 6869 6871
+ 1 6624
= 6625 6873
+ 1282 6817
refl 6875
law 6876
subst 6874 1282 856 6697 6877
subst 6633 6818 6771 6872 6878
subst 6633 6771 6636 6815 6879
subst 6633 6636 6637 6768 6880
subst 6627 115 17 6632 6881
subst 6616 4667 129 6622 6882
mp 6612 6613 6883
intro 6884
mp 6609 795 6885
intro 6886
gen 6887
mp 118 795 6888
intro 6889
dne 6890
mp 6603 795 6891
intro 6892
gen 6893
mp 133 795 6894
intro 6895
dne 6896
intro 6897
intro 6898
gen 6899
gen 6900
gen 6901
gen 6902
mp 160 6598 6903
intro 6904
+ 435 114
+ 6906 1
= 6907 135
imp 6908 86
all 6909
imp 6910 86
+ 717 129
+ 6912 1
= 6913 6906
imp 6914 86
all 6915
imp 6916 86
+ 6906 8
= 6918 135
spec 6915 8 795
+ 6912 18
= 6921 4176
+ 6617 1
= 6921 6923
= 6921 1
+ 114 435
+ 5 6926
+ 1 6927
+ 4667 115
+ 6617 4522
= 1 6930
= 6930 1
+ 6641 4176
+ 6643 5838
= 6934 1
+ 1 6926
+ 5 6936
spec 32 6926 6540
+ 435 4176
+ 5 6939
+ 717 5838
+ 17 6941
= 6942 25
= 6941 1
+ 1 6906
+ 5 6912
= 6946 8
spec 4246 114 4247
refl 6945
law 6949
subst 6947 6906 6926 6948 6950
+ 837 8
+ 5 4375
= 6952 6953
all 6954
spec 34 435 795
spec 6955 1 6956
spec 4132 114 6957
subst 6944 6945 6936 6951 6958
refl 6940
law 6960
subst 6943 6939 6936 6959 6961
+ 6643 1
+ 17 2553
= 6963 6964
spec 6551 435 6552
spec 6965 4176 6966
subst 6935 6940 6937 6962 6967
subst 6935 6937 6928 6938 6968
+ 6641 115
+ 6643 4522
= 6971 6963
refl 6970
law 6973
subst 6972 115 4176 5934 6974
+ 1 4522
= 6930 6976
refl 6929
law 6978
subst 6977 4667 6641 6762 6979
subst 6932 6970 6933 6975 6980
subst 6932 6933 6928 6969 6981
subst 6931 6929 6928 6982 6979
+ 6926 13
+ 129 717
+ 6985 4599
= 6986 1
+ 1 6641
+ 114 6988
+ 5 6643
+ 129 6990
= 6991 1
+ 114 6641
+ 1 6993
+ 129 6643
+ 5 6995
= 6996 8
+ 129 25
= 6998 6548
spec 5997 5 5998
spec 6999 435 7000
refl 6994
law 7002
subst 6997 6993 6927 7001 7003
spec 5993 6641 5999
subst 6992 6994 6928 7004 7005
+ 435 13
+ 114 7007
+ 717 4599
+ 129 7009
= 7010 130
= 7009 1
+ 1 4667
+ 5 6617
= 7014 8
refl 7013
law 7016
subst 7015 4667 6641 6762 7017
spec 4132 5 6957
subst 7012 7013 6988 7018 7019
refl 7008
law 7021
subst 7011 7007 6988 7020 7022
+ 6985 1
+ 129 2553
= 7024 7025
= 4668 5994
all 7027
spec 23 114 795
spec 7028 435 7029
spec 7026 13 7030
subst 6987 7008 6989 7023 7031
subst 6987 6989 6928 7006 7032
+ 6926 8
+ 6985 18
= 7035 7024
refl 7034
law 7037
subst 7036 8 13 4621 7038
+ 1 18
= 6921 7040
refl 6918
law 7042
subst 7041 6906 6926 6948 7043
subst 6925 7034 6984 7039 7044
subst 6925 6984 6928 7033 7045
subst 6925 6928 6929 6983 7046
subst 6924 115 17 6632 7047
subst 6922 4667 129 6622 7048
mp 6919 6920 7049
intro 7050
mp 6917 795 7051
intro 7052
gen 7053
mp 118 795 7054
intro 7055
dne 7056
mp 6911 795 7057
intro 7058
gen 7059
mp 133 795 7060
intro 7061
dne 7062
intro 7063
intro 7064
gen 7065
gen 7066
gen 7067
gen 7068
mp 147 6905 7069
intro 7070
= 5991 17
spec 2550 8 795
+ 435 18
= 7074 1
= 7074 13
= 1 6522
refl 4522
law 7078
subst 7077 4522 114 795 7079
refl 114
law 7081
subst 1922 114 4522 7080 7082
+ 1 5838
+ 6522 5
= 1 7085
= 7085 1
+ 17 435
+ 7088 5
= 7089 1
+ 5 2685
spec 32 129 6540
+ 17 4667
= 7093 25
spec 3882 1 3883
refl 5992
law 7096
subst 7094 130 2685 7095 7097
+ 7088 1
+ 17 2548
= 7099 7100
spec 6551 129 6552
spec 7101 1 7102
subst 7090 5992 7091 7098 7103
subst 7090 7091 7084 7092 7104
= 7085 13
spec 3882 5 3883
refl 4656
law 7108
subst 7106 4522 5838 7107 7109
subst 7087 6572 7084 7105 7110
subst 7086 4656 7084 7111 7109
+ 129 13
+ 435 4599
= 7114 1
+ 5 6522
= 7116 8
refl 6976
law 7118
subst 7117 4522 5838 7107 7119
spec 4133 1 4134
spec 5996 5 7121
subst 7115 6976 7084 7120 7122
= 7074 2548
refl 5991
law 7125
subst 7124 8 13 4621 7126
subst 7075 7113 7084 7123 7127
subst 7075 7084 4656 7112 7128
subst 7076 4522 114 7083 7129
subst 7075 115 17 6632 7130
mp 7072 7073 7131
intro 7132
mp 2552 795 7133
intro 7134
gen 7135
mp 118 795 7136
intro 7137
dne 7138
mp 5049 795 7139
intro 7140
gen 7141
mp 118 795 7142
intro 7143
dne 7144
intro 7145
intro 7146
gen 7147
gen 7148
gen 7149
mp 128 7071 7150
intro 7151
= 3666 1
spec 108 0 795
= 5103 1
subst 7155 5 1 795 3668
mp 7153 7154 7156
intro 7157
intro 7158
gen 7159
gen 7160
mp 113 7152 7161
intro 7162
spec 102 1 795
mp 3 7164 2226
intro 7165
gen 7166
mp 105 7163 7167
intro 7168
= 5151 1
spec 97 0 795
mp 7170 7171 5155
intro 7172
gen 7173
mp 100 7169 7174
intro 7175
* 1 0
= 7177 0
spec 92 0 795
mul0 1
law 7180
mp 7178 7179 7181
intro 7182
gen 7183
mp 95 7176 7184
intro 7185
spec 87 51 795
mp 53 7187 5905
intro 7188
gen 7189
mp 90 7186 7190
intro 7191
* 66 195
* 17 223
= 7193 7194
imp 81 7195
all 7196
* 56 0
* 5 7177
= 7198 7199
ind 81
* 66 0
= 7202 1
= 2001 67
= 1 3219
refl 7177
law 7206
subst 7205 7177 0 7181 7207
refl 3219
law 7209
subst 7204 0 7177 7208 7210
= 1 2001
mul0 5
law 7213
subst 7212 3219 0 7214 7210
subst 1612 3219 7199 7211 7215
mul0 56
law 7217
subst 7203 0 7199 7216 7218
mp 7200 7201 7219
* 237 6
= 7221 1
+ 79 66
* 237 5
+ 7224 237
= 7225 1
+ 80 66
* 114 66
+ 7228 237
= 7229 1
+ 56 5
* 17 7231
+ 66 17
* 114 7233
= 7234 322
= 1 5812
mulS 5 1
law 7237
refl 223
law 7239
subst 7236 223 7231 7238 7240
refl 7232
law 7242
subst 7235 7231 223 7241 7243
= 1 7234
* 114 301
+ 7228 322
= 7246 7247
* 129 8
+ 469 471
= 7249 7250
all 7251
spec 71 17 795
spec 7252 56 7253
spec 7248 5 7254
subst 7245 7232 7227 7255 7243
subst 7230 7232 7194 7244 7256
+ 1 237
= 7225 7258
refl 7223
law 7260
subst 7259 79 80 795 7261
subst 7226 7227 7194 7257 7262
mulS 66 1
law 7264
subst 7222 7223 7194 7263 7265
intro 7266
gen 7267
mp 7197 7220 7268
gen 7269
gen 7270
mp 84 7192 7271
intro 7272
* 4631 5
= 7274 1
* 1 18
* 5 4631
= 7277 1
+ 1359 61
+ 778 771
= 7280 1
+ 67 61
+ 150 771
= 7283 1961
spec 63 1 795
spec 62 5 7285
refl 7282
law 7287
subst 7284 61 56 7286 7288
= 7280 5903
spec 62 17 7285
refl 7279
law 7292
subst 7290 1359 67 7291 7293
subst 7281 7282 74 7289 7294
* 5 115
+ 778 56
= 7296 7297
spec 70 17 5912
spec 7298 5 7299
subst 7278 7279 74 7295 7300
* 4631 1
* 1 4631
= 7302 7303
spec 63 18 795
spec 7304 1 7305
subst 7275 7276 74 7301 7306
gen 7307
gen 7308
gen 7309
mp 78 7273 7310
intro 7311
* 17 6054
+ 66 222
= 7313 7314
imp 69 7315
all 7316
* 5 5151
+ 56 3219
= 7318 7319
ind 69
* 17 3666
= 7322 1
= 66 1
+ 56 0
+ 66 0
= 7326 301
refl 7325
law 7328
subst 7327 0 3219 7215 7329
= 1 7326
add0 56
law 7332
subst 7331 7325 56 7333 7329
subst 7324 7325 7319 7330 7334
= 7322 67
refl 7318
law 7337
subst 7336 5151 1 5155 7338
subst 7323 56 7319 7335 7339
mp 7320 7321 7340
* 114 6069
= 7342 1
* 17 9
* 114 6067
= 7345 1
+ 65 17
* 114 18
+ 7348 114
= 7349 1
+ 68 17
+ 237 150
+ 7352 114
= 7353 1
+ 67 17
+ 66 7355
+ 150 114
+ 237 7357
= 7358 538
mulS 17 1
law 7360
subst 5727 222 7355 7361 5729
refl 7356
law 7363
subst 7359 7355 222 7362 7364
+ 7352 1
+ 237 1961
= 7366 7367
+ 2286 1
+ 595 8
= 7369 7370
all 7371
spec 23 66 795
spec 7372 67 7373
spec 7368 17 7374
subst 7354 7356 7314 7365 7375
= 7349 4176
refl 7347
law 7378
subst 7377 65 68 795 7379
subst 7350 7351 7314 7376 7380
mulS 17 8
law 7382
subst 7346 7347 7314 7381 7383
= 7342 322
refl 7313
law 7386
subst 7385 6054 9 6072 7387
subst 7343 7344 7314 7384 7388
intro 7389
gen 7390
mp 7317 7341 7391
gen 7392
gen 7393
mp 72 7312 7394
intro 7395
* 195 5
= 223 7397
imp 62 7398
all 7399
= 7177 48
ind 62
= 3219 1
= 1 2229
spec 49 1 795
refl 48
law 7406
subst 7404 48 0 7405 7407
subst 7403 0 48 7408 7181
mp 7401 7402 7409
= 5812 1
= 7233 1
+ 61 5
* 6 17
= 1 7414
spec 59 1 795
spec 58 5 7416
refl 7397
law 7418
subst 7415 7397 7413 7417 7419
= 7233 42
refl 7231
law 7422
subst 7421 56 61 795 7423
subst 7412 7413 7397 7420 7424
subst 7411 7231 7397 7425 7238
intro 7426
gen 7427
mp 7400 7410 7428
gen 7429
mp 64 7396 7430
intro 7431
* 6 195
+ 223 195
= 7433 7434
imp 58 7435
all 7436
+ 7177 0
= 5400 7438
ind 58
= 5404 1
+ 3219 0
= 1 7442
add0 7177
law 7444
refl 7438
law 7446
subst 7443 7438 7177 7445 7447
subst 1612 7177 7438 7448 7208
subst 7441 0 7438 7449 5408
mp 7439 7440 7450
* 170 6
= 7452 1
+ 2583 170
= 7454 1
+ 57 6
+ 66 5
+ 7457 170
= 7458 1
+ 57 5
s 7460
+ 7457 17
s 7462
= 7463 1
+ 7231 1
s 7465
+ 7233 5
s 7467
= 7468 1
+ 7231 195
+ 7233 6
= 7471 6340
refl 7470
law 7473
subst 7472 7231 223 7241 7474
= 1 7471
addS 7231 1
law 7477
subst 7476 7470 7466 7478 7474
subst 7469 7470 7434 7475 7479
= 7463 195
+ 7457 1
+ 301 5
= 7482 7483
+ 2217 1
+ 538 5
= 7485 7486
all 7487
spec 29 56 795
spec 7488 1 7489
spec 7484 5 7490
refl 7461
law 7492
subst 7481 7460 7465 7491 7493
subst 7464 7466 7434 7480 7494
addS 57 5
law 7496
subst 7459 7461 7434 7495 7497
= 7454 6344
subst 7499 55 57 795 5535
subst 7455 7456 7434 7498 7500
mulS 6 1
law 7502
subst 7453 5533 7434 7501 7503
intro 7504
gen 7505
mp 7437 7451 7506
gen 7507
mp 60 7432 7508
intro 7509
= 5901 1
+ 7177 1
+ 3219 5
= 7513 1
= 7513 13
refl 7512
law 7516
subst 7515 7177 0 7181 7517
subst 7514 2 1 2226 7518
mulS 1 0
law 7520
subst 7511 7512 1 7519 7521
gen 7522
mp 54 7510 7523
intro 7524
* 0 195
= 7526 0
imp 49 7527
all 7528
* 0 0
= 7530 0
ind 49
mul0 0
law 7533
mp 7531 7532 7534
* 0 6
= 7536 1
+ 48 0
+ 2229 0
= 7539 1
add0 48
law 7541
subst 7540 48 0 795 7542
mulS 0 1
law 7544
subst 7537 7538 0 7543 7545
intro 7546
gen 7547
mp 7529 7535 7548
mp 50 7525 7549
intro 7550
= 115 25
imp 7552 5736
= 130 8
imp 7554 2305
all 7555
spec 40 17 795
spec 7556 5 7557
spec 7553 1 7558
= 137 1
= 4141 1
spec 14 5 5145
subst 7561 13 8 7562 795
subst 7560 42 8 7563 4179
mp 36 7559 7564
intro 7565
gen 7566
gen 7567
gen 7568
mp 47 7551 7569
intro 7570
+ 17 195
= 7572 6054
imp 7573 37
imp 38 7574
all 7575
= 3666 5151
imp 7577 106
ind 38
subst 7155 5151 1 5155 795
subst 611 3666 1 7580 6358
intro 7581
mp 7578 7579 7582
= 6421 9
inj 25 8
law 7585
+ 114 6
= 7587 1
subst 7588 6054 9 6072 795
= 1 7587
addS 17 1
law 7591
refl 7572
law 7593
subst 7590 7572 6421 7592 7594
subst 6424 7572 9 7589 7595
mp 7584 7586 7596
mp 36 795 7597
intro 7598
intro 7599
gen 7600
mp 7576 7583 7601
gen 7602
gen 7603
mp 41 7571 7604
intro 7605
+ 114 18
= 7607 1
+ 4631 5
= 7609 1
+ 4599 1
+ 4722 1
+ 17 115
= 7612 7613
spec 6551 17 6552
spec 7614 1 7615
= 7609 13
spec 4177 5 4178
refl 19
law 7619
subst 7617 18 4599 7618 7620
subst 7610 7611 31 7616 7621
= 1 7609
+ 4631 1
+ 114 25
= 7624 7625
= 4656 5991
all 7627
spec 23 17 795
spec 7628 5 7629
spec 7626 1 7630
subst 7623 19 20 7631 7620
subst 7608 19 31 7622 7632
gen 7633
gen 7634
gen 7635
mp 35 7606 7636
intro 7637
+ 17 13
+ 137 17
= 1 7640
spec 7628 1 7629
spec 6550 5 7642
refl 26
law 7644
subst 7641 26 7639 7643 7645
= 7607 115
refl 20
law 7648
subst 7647 8 13 4621 7649
subst 7608 7639 26 7646 7650
subst 7610 20 26 7651 7631
gen 7652
gen 7653
gen 7654
mp 30 7638 7655
intro 7656
+ 18 195
+ 17 6054
= 7658 7659
imp 21 7660
all 7661
+ 8 0
+ 5 5151
= 7663 7664
ind 21
+ 18 0
= 7667 1
= 18 25
= 1 3666
refl 5151
law 7671
subst 7670 5151 1 5155 7672
refl 8
law 7674
subst 7669 1 5151 7673 7675
add0 8
law 7677
subst 7668 8 7664 7676 7678
mp 7665 7666 7679
+ 4631 6
= 7681 1
s 19
s 7609
= 7684 1
s 20
s 7607
= 7687 1
+ 17 9
+ 114 6067
= 7690 115
refl 7689
law 7692
subst 7691 9 6054 6075 7693
= 1 7690
addS 17 8
law 7696
subst 7695 7689 7686 7697 7693
subst 7688 7689 7659 7694 7698
= 7684 195
refl 7683
law 7701
subst 7700 19 20 795 7702
subst 7685 7686 7659 7699 7703
addS 18 1
law 7705
subst 7682 7683 7659 7704 7706
intro 7707
gen 7708
mp 7662 7680 7709
gen 7710
gen 7711
mp 24 7657 7712
intro 7713
+ 195 5
= 6054 7715
imp 14 7716
all 7717
= 5151 2
ind 14
= 1 4657
refl 2
law 7722
subst 7721 2 1 2226 7723
subst 7153 1 2 7724 5155
mp 7719 7720 7725
s 13
+ 6 17
= 1 7728
spec 11 1 795
spec 10 5 7730
refl 7715
law 7732
subst 7729 7715 7727 7731 7733
= 6067 195
refl 9
law 7736
subst 7735 8 13 795 7737
subst 6068 7727 7715 7734 7738
subst 6352 9 7715 7739 6072
intro 7740
gen 7741
mp 7718 7726 7742
gen 7743
mp 16 7714 7744
intro 7745
+ 6 195
s 6054
= 7747 7748
imp 10 7749
all 7750
+ 195 0
= 7752 5152
ind 10
+ 6 0
= 7755 1
subst 6293 1 5151 7673 6315
add0 195
law 7758
subst 7756 195 5152 7757 7759
mp 7753 7754 7760
+ 170 6
= 7762 1
s 7
s 6353
= 7765 1
s 9
s 6067
= 7768 195
refl 7767
law 7770
subst 7769 9 6054 6075 7771
= 7765 195
refl 7764
law 7774
subst 7773 7 9 795 7775
subst 7766 7767 7748 7772 7776
addS 6 1
law 7778
subst 7763 7764 7748 7777 7779
intro 7780
gen 7781
mp 7751 7761 7782
gen 7783
mp 12 7746 7784
intro 7785
+ 0 195
= 7787 195
imp 3 7788
all 7789
+ 0 0
= 7791 0
ind 3
add0 0
law 7794
mp 7792 7793 7795
+ 0 6
= 7797 1
s 2
s 4657
= 7800 195
refl 7799
law 7802
subst 7801 2 1 795 7803
addS 0 1
law 7805
subst 7798 7799 195 7804 7806
intro 7807
gen 7808
mp 7790 7796 7809
mp 4 7786 7810"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 10
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 4
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 10 result4
    (link Peanis.Theory.pa target part4.rest 4 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((n3 * n2) * n4) = (n3 * n0)) → False)) → False) → (((((∀ n4 : Nat, ((((n3 * n2) * n4) = (n3 * n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (n3 * n0)) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = (n3 * n1)) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = (n3 * n2)) → False)) → False)))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n2))))))) → ((∃ n4 : Nat, (((n3 * n2) * n4) = (n3 * n0))) ∧ ((∃ n4 : Nat, (((n3 * n2) * n4) = (n3 * n1))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (n3 * n0))) → ((∃ n5 : Nat, ((n4 * n5) = (n3 * n1))) → (∃ n5 : Nat, ((n4 * n5) = (n3 * n2))))))))))))) :=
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
