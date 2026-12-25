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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
+ 0 0
= 1 1
* 0 0
+ 3 3
+ 4 0
= 5 5
s 0
+ 7 0
+ 0 7
= 8 9
* 7 7
+ 11 3
+ 12 0
* 0 7
* 7 0
+ 14 15
+ 16 7
= 13 17
= 9 8
+ 3 11
+ 20 0
+ 15 14
+ 22 7
= 21 23
v n0
s 25
s 26
+ 27 0
+ 7 25
s 29
+ 0 30
= 28 31
s 7
+ 33 25
+ 0 34
= 28 35
* 7 27
+ 37 3
+ 38 0
* 0 27
+ 40 15
+ 41 34
= 39 42
= 31 28
= 35 28
+ 3 37
+ 46 0
+ 15 40
+ 48 34
= 47 49
bot
imp 50 51
imp 45 52
imp 53 51
imp 54 51
imp 44 55
imp 56 51
imp 57 51
imp 43 58
imp 59 51
imp 60 51
imp 36 61
imp 62 51
imp 63 51
imp 32 64
imp 65 51
imp 66 51
imp 24 67
imp 68 51
imp 69 51
imp 19 70
imp 71 51
imp 72 51
imp 19 73
imp 74 51
imp 75 51
imp 18 76
imp 77 51
imp 78 51
imp 10 79
imp 80 51
imp 81 51
imp 10 82
imp 83 51
imp 84 51
imp 6 85
imp 86 51
imp 87 51
imp 2 88
imp 89 51
imp 90 51
imp 2 91
imp 92 51
all 93"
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
* 0 1
= 25 0
all 26
s 0
* 28 1
= 29 1
all 30
* 17 8
* 17 5
* 17 1
+ 33 34
= 32 35
all 36
all 37
all 38
+ 0 0
= 40 40
* 0 0
+ 42 42
+ 43 0
= 44 44
+ 28 0
+ 0 28
= 46 47
* 28 28
+ 49 42
+ 50 0
* 0 28
* 28 0
+ 52 53
+ 54 28
= 51 55
= 47 46
+ 42 49
+ 58 0
+ 53 52
+ 60 28
= 59 61
s 1
s 63
+ 64 0
+ 28 1
s 66
+ 0 67
= 65 68
s 28
+ 70 1
+ 0 71
= 65 72
* 28 64
+ 74 42
+ 75 0
* 0 64
+ 77 53
+ 78 71
= 76 79
= 68 65
= 72 65
+ 42 74
+ 83 0
+ 53 77
+ 85 71
= 84 86
bot
imp 87 88
imp 82 89
imp 90 88
imp 91 88
imp 81 92
imp 93 88
imp 94 88
imp 80 95
imp 96 88
imp 97 88
imp 73 98
imp 99 88
imp 100 88
imp 69 101
imp 102 88
imp 103 88
imp 62 104
imp 105 88
imp 106 88
imp 57 107
imp 108 88
imp 109 88
imp 57 110
imp 111 88
imp 112 88
imp 56 113
imp 114 88
imp 115 88
imp 48 116
imp 117 88
imp 118 88
imp 48 119
imp 120 88
imp 121 88
imp 45 122
imp 123 88
imp 124 88
imp 41 125
imp 126 88
hyp
refl 40
law 129
mp 41 128 130
refl 44
law 132
mp 45 128 133
= 46 1
= 1 47
spec 3 28 128
refl 47
law 138
subst 136 47 28 137 139
add0 28
law 141
subst 135 28 47 140 142
mp 48 128 143
= 51 1
= 1 55
= 55 1
+ 1 28
= 55 148
= 54 1
add0 0
law 151
+ 0 53
= 153 2
mul0 28
law 155
refl 153
law 157
subst 154 53 0 156 158
+ 1 53
= 54 160
spec 26 28 128
refl 54
law 163
subst 161 52 0 162 164
subst 150 153 40 159 165
subst 150 40 0 152 166
refl 55
law 168
subst 149 54 0 167 169
subst 147 47 28 137 170
subst 146 55 28 171 169
+ 1 0
= 51 173
= 50 1
+ 28 42
= 176 66
mul0 0
law 178
refl 176
law 180
subst 177 42 0 179 181
+ 1 42
= 50 183
spec 30 28 128
refl 50
law 186
subst 184 49 28 185 187
subst 175 176 46 182 188
subst 175 46 28 142 189
refl 51
law 191
subst 174 50 28 190 192
subst 145 46 28 142 193
subst 145 28 55 172 194
mp 56 128 195
= 47 1
= 1 46
refl 46
law 199
subst 198 46 28 142 200
subst 197 28 46 201 137
mp 57 128 202
= 59 1
= 1 61
= 61 1
= 61 148
= 60 1
+ 0 52
= 209 2
refl 209
law 211
subst 210 52 0 162 212
+ 1 52
= 60 214
refl 60
law 216
subst 215 53 0 156 217
subst 208 209 40 213 218
subst 208 40 0 152 219
refl 61
law 221
subst 207 60 0 220 222
subst 206 47 28 137 223
subst 205 61 28 224 222
= 59 173
= 58 1
+ 0 49
= 228 2
refl 228
law 230
subst 229 49 28 185 231
+ 1 49
= 58 233
refl 58
law 235
subst 234 42 0 179 236
subst 227 228 47 232 237
subst 227 47 28 137 238
refl 59
law 240
subst 226 58 28 239 241
subst 204 46 28 142 242
subst 204 28 61 225 243
mp 62 128 244
s 6
+ 246 0
= 247 1
+ 28 66
+ 28 5
s 250
+ 0 251
= 1 252
= 252 1
+ 0 249
spec 3 249 128
= 252 2
= 251 1
+ 66 28
+ 250 28
= 260 1
+ 28 148
+ 5 28
+ 28 263
= 264 66
spec 15 1 128
spec 14 28 266
refl 262
law 268
subst 265 148 66 267 269
+ 250 1
+ 28 8
= 271 272
all 273
spec 23 28 128
spec 274 1 275
spec 273 28 276
subst 261 262 249 270 277
= 1 260
+ 66 0
s 280
+ 250 0
s 282
= 283 63
add0 66
law 285
refl 281
law 287
subst 284 280 66 286 288
addS 66 0
law 290
subst 261 281 67 289 291
refl 259
law 293
subst 279 259 67 292 294
subst 258 259 249 278 295
refl 68
law 297
subst 257 67 249 296 298
subst 254 255 249 256 299
subst 253 68 249 300 298
+ 249 0
add0 249
law 303
= 247 173
= 246 1
= 246 63
= 6 1
= 1 263
= 263 1
s 173
+ 5 0
s 312
= 313 63
add0 1
law 315
refl 311
law 317
subst 314 173 1 316 318
addS 1 0
law 320
subst 310 311 63 319 321
refl 148
law 323
subst 309 148 63 322 324
subst 308 148 66 267 325
refl 64
law 327
subst 307 63 66 326 328
subst 306 67 259 295 329
subst 306 259 249 278 330
refl 65
law 332
subst 305 64 249 331 333
subst 248 302 249 304 334
subst 248 249 68 301 335
mp 69 128 336
+ 70 5
+ 0 338
= 1 339
= 339 1
= 339 2
= 338 1
+ 28 28
+ 344 1
= 345 249
spec 274 28 275
spec 346 1 347
= 338 13
= 1 344
= 344 1
s 46
= 352 63
refl 352
law 354
subst 353 46 28 142 355
addS 28 0
law 357
subst 351 352 70 356 358
refl 344
law 360
subst 350 344 70 359 361
refl 71
law 363
subst 349 70 344 362 364
subst 343 345 249 348 365
refl 72
law 367
subst 342 71 249 366 368
subst 341 255 249 256 369
subst 340 72 249 370 368
subst 248 249 72 371 335
mp 73 128 372
* 28 246
+ 374 42
+ 375 0
= 376 1
* 0 246
+ 378 53
+ 379 338
= 1 380
= 380 1
+ 1 338
= 380 383
= 379 1
= 379 160
= 378 1
* 0 249
spec 26 249 128
= 378 25
refl 77
law 391
subst 390 64 249 331 392
subst 387 388 0 389 393
refl 78
law 395
subst 386 77 0 394 396
subst 385 153 40 159 397
subst 385 40 0 152 398
refl 79
law 400
subst 384 78 0 399 401
subst 382 72 255 369 402
subst 382 255 249 256 403
subst 381 79 249 404 401
= 376 173
= 375 1
+ 249 42
+ 28 250
+ 409 42
+ 409 1
= 410 411
refl 408
law 413
subst 412 42 0 179 414
= 375 183
= 374 1
* 28 249
* 28 409
= 419 1
* 28 66
+ 49 421
* 28 250
+ 49 423
= 424 1
+ 28 421
+ 28 423
= 427 66
= 423 1
+ 49 29
* 28 5
+ 49 431
= 432 1
+ 28 29
+ 28 431
= 435 66
spec 30 1 128
refl 434
law 438
subst 436 29 1 437 439
+ 1 431
= 432 441
refl 430
law 443
subst 442 49 28 185 444
subst 433 434 66 440 445
= 421 430
* 28 8
+ 431 29
= 448 449
all 450
spec 38 28 128
spec 451 28 452
spec 447 1 453
subst 429 430 66 446 454
refl 426
law 456
subst 428 421 66 455 457
+ 1 423
= 424 459
refl 422
law 461
subst 460 49 28 185 462
subst 425 426 249 458 463
spec 447 66 453
subst 420 422 249 464 465
= 374 29
refl 74
law 468
subst 467 64 249 331 469
subst 417 418 249 466 470
refl 75
law 472
subst 416 74 249 471 473
subst 407 408 302 415 474
subst 407 302 249 304 475
refl 76
law 477
subst 406 75 249 476 478
subst 377 302 249 304 479
subst 377 249 79 405 480
mp 80 128 481
= 1 247
subst 483 65 249 335 333
subst 254 249 65 484 300
mp 81 128 485
subst 341 249 65 484 370
mp 82 128 487
+ 42 374
+ 489 0
= 490 1
+ 53 378
+ 492 338
= 1 493
= 493 1
= 493 383
= 492 1
+ 0 77
+ 0 378
= 499 2
refl 498
law 501
subst 500 77 0 394 502
+ 1 378
= 492 504
refl 85
law 506
subst 505 53 0 156 507
subst 497 498 40 503 508
subst 497 40 0 152 509
refl 86
law 511
subst 496 85 0 510 512
subst 495 72 255 369 513
subst 495 255 249 256 514
subst 494 86 249 515 512
= 490 173
= 489 1
+ 0 74
+ 0 374
= 520 2
refl 519
law 522
subst 521 74 249 471 523
+ 1 374
= 489 525
refl 83
law 527
subst 526 42 0 179 528
subst 518 519 255 524 529
subst 518 255 249 256 530
refl 84
law 532
subst 517 83 249 531 533
subst 491 302 249 304 534
subst 491 249 86 516 535
mp 87 488 536
intro 537
mp 91 486 538
intro 539
mp 94 482 540
intro 541
mp 97 373 542
intro 543
mp 100 337 544
intro 545
mp 103 245 546
intro 547
mp 106 203 548
intro 549
mp 109 203 550
intro 551
mp 112 196 552
intro 553
mp 115 144 554
intro 555
mp 118 144 556
intro 557
mp 121 134 558
intro 559
mp 124 131 560
intro 561
mp 127 131 562
intro 563
gen 564
intro 565
+ 5 63
* 17 567
* 17 63
+ 33 569
= 568 570
imp 36 571
all 572
* 5 173
* 5 1
* 5 0
+ 575 576
= 574 577
ind 36
* 17 312
= 580 1
= 33 1
+ 575 0
+ 33 0
+ 33 1
= 584 585
* 17 0
= 1 587
mul0 5
law 589
refl 576
law 591
subst 588 576 0 590 592
refl 583
law 594
subst 586 0 576 593 595
= 1 584
add0 575
law 598
subst 597 583 575 599 595
subst 582 583 577 596 600
= 580 34
refl 574
law 603
subst 602 173 1 316 604
subst 581 575 577 601 605
mp 578 579 606
v n3
+ 17 6
* 608 609
= 610 1
* 17 9
s 18
* 608 613
= 614 1
+ 32 17
* 608 18
+ 617 608
= 618 1
+ 35 17
* 608 17
* 608 5
+ 621 622
+ 623 608
= 624 1
+ 34 17
+ 33 626
+ 622 608
+ 621 628
+ 621 1
= 629 630
* 608 6
= 1 632
mulS 17 1
law 634
refl 569
law 636
subst 633 569 626 635 637
refl 627
law 639
subst 631 626 569 638 640
+ 623 1
+ 622 1
+ 621 643
= 642 644
v n4
* 646 608
+ 647 5
+ 648 1
+ 647 8
= 649 650
all 651
spec 23 33 128
spec 652 34 653
spec 645 17 654
subst 625 627 570 641 655
+ 1 608
= 618 657
refl 616
law 659
subst 658 32 35 128 660
subst 619 620 570 656 661
mulS 17 8
law 663
subst 615 616 570 662 664
* 608 1
= 610 666
addS 5 1
law 668
refl 568
law 670
subst 667 567 9 669 671
subst 611 612 570 665 672
intro 673
gen 674
mp 573 607 675
gen 676
gen 677
mp 39 566 678
intro 679
* 28 63
= 681 63
imp 30 682
all 683
= 53 0
ind 30
mp 685 686 156
* 28 6
= 688 1
+ 29 28
+ 431 28
= 691 1
+ 29 0
s 693
+ 431 0
s 695
= 696 1
s 29
s 431
= 699 63
refl 698
law 701
subst 700 29 1 128 702
= 696 63
add0 29
law 705
refl 694
law 707
subst 704 693 29 706 708
subst 697 698 63 703 709
addS 29 0
law 711
subst 692 694 63 710 712
mulS 28 1
law 714
subst 689 690 63 713 715
intro 716
gen 717
mp 684 687 718
mp 31 680 719
intro 720
* 0 63
= 722 0
imp 26 723
all 724
= 42 0
ind 26
mp 726 727 179
* 0 6
= 729 1
+ 25 0
* 0 5
+ 732 0
= 733 1
add0 25
law 735
subst 734 25 0 128 736
mulS 0 1
law 738
subst 730 731 0 737 739
intro 740
gen 741
mp 725 728 742
mp 27 721 743
intro 744
+ 18 63
+ 17 567
= 746 747
imp 21 748
all 749
+ 8 0
+ 5 173
= 751 752
ind 21
+ 18 0
= 755 1
+ 17 1
= 18 757
= 1 312
refl 173
law 760
subst 759 173 1 316 761
refl 8
law 763
subst 758 1 173 762 764
add0 8
law 766
subst 756 8 752 765 767
mp 753 754 768
+ 608 17
+ 770 6
= 771 1
s 19
+ 770 5
s 774
= 775 1
s 20
+ 608 18
s 778
= 779 1
+ 17 9
+ 608 613
+ 608 1
= 782 783
= 1 609
refl 567
law 786
subst 785 567 9 669 787
refl 781
law 789
subst 784 9 567 788 790
= 1 782
addS 17 8
law 793
subst 792 781 777 794 790
subst 780 781 747 791 795
= 775 63
refl 773
law 798
subst 797 19 20 128 799
subst 776 777 747 796 800
addS 18 1
law 802
subst 772 773 747 801 803
intro 804
gen 805
mp 750 769 806
gen 807
gen 808
mp 24 745 809
intro 810
+ 63 5
= 567 812
imp 14 813
all 814
= 173 2
ind 14
= 312 1
+ 0 5
= 1 819
spec 3 1 128
refl 2
law 822
subst 820 2 1 821 823
subst 818 1 2 824 316
mp 816 817 825
= 609 1
= 613 1
s 13
+ 6 17
= 1 830
spec 11 1 128
spec 10 5 832
refl 812
law 834
subst 831 812 829 833 835
= 613 63
refl 9
law 838
subst 837 8 13 128 839
subst 828 829 812 836 840
subst 827 9 812 841 669
intro 842
gen 843
mp 815 826 844
gen 845
mp 16 811 846
intro 847
+ 6 63
s 567
= 849 850
imp 10 851
all 852
+ 63 0
= 854 311
ind 10
+ 6 0
= 857 1
= 6 63
refl 63
law 860
subst 859 1 173 762 861
add0 63
law 863
subst 858 63 311 862 864
mp 855 856 865
s 17
+ 867 6
= 868 1
s 7
+ 867 5
s 871
= 872 1
s 9
s 613
= 875 63
refl 874
law 877
subst 876 9 567 788 878
= 872 63
refl 870
law 881
subst 880 7 9 128 882
subst 873 874 850 879 883
addS 6 1
law 885
subst 869 870 850 884 886
intro 887
gen 888
mp 853 866 889
gen 890
mp 12 848 891
intro 892
+ 0 63
= 894 63
imp 3 895
all 896
= 40 0
ind 3
mp 898 899 152
+ 0 6
= 901 1
s 2
s 819
= 904 63
refl 903
law 906
subst 905 2 1 128 907
addS 0 1
law 909
subst 902 903 63 908 910
intro 911
gen 912
mp 897 900 913
mp 4 893 914"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((0 + 0) = (0 + 0)) → (((((0 + 0) = (0 + 0)) → (((((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → ((((((((Nat.succ 0) * (Nat.succ (Nat.succ n0))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n0))) + ((Nat.succ 0) * 0)) + ((Nat.succ (Nat.succ 0)) + n0))) → (((((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n0)))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n0)))) + ((Nat.succ (Nat.succ 0)) + n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((0 + 0) = (0 + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ (((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + 0)) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) ∧ ((((((Nat.succ 0) * (Nat.succ (Nat.succ n0))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n0))) + ((Nat.succ 0) * 0)) + ((Nat.succ (Nat.succ 0)) + n0))) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n0)))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n0)))) + ((Nat.succ (Nat.succ 0)) + n0)))))))))))))))))) :=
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
