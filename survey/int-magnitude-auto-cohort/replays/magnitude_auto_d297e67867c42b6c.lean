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
= 17 13
v n0
s 21
s 22
+ 23 0
+ 7 21
s 25
+ 0 26
= 24 27
s 7
+ 29 21
+ 0 30
= 24 31
* 7 30
+ 33 3
+ 34 0
* 0 30
+ 36 15
+ 37 23
= 35 38
= 27 24
= 31 24
= 38 35
bot
imp 42 43
imp 41 44
imp 45 43
imp 46 43
imp 40 47
imp 48 43
imp 49 43
imp 39 50
imp 51 43
imp 52 43
imp 32 53
imp 54 43
imp 55 43
imp 28 56
imp 57 43
imp 58 43
imp 20 59
imp 60 43
imp 61 43
imp 19 62
imp 63 43
imp 64 43
imp 19 65
imp 66 43
imp 67 43
imp 18 68
imp 69 43
imp 70 43
imp 10 71
imp 72 43
imp 73 43
imp 10 74
imp 75 43
imp 76 43
imp 6 77
imp 78 43
imp 79 43
imp 2 80
imp 81 43
imp 82 43
imp 2 83
imp 84 43
all 85"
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
= 55 51
s 1
s 59
+ 60 0
+ 28 1
s 62
+ 0 63
= 61 64
s 28
+ 66 1
+ 0 67
= 61 68
* 28 67
+ 70 42
+ 71 0
* 0 67
+ 73 53
+ 74 60
= 72 75
= 64 61
= 68 61
= 75 72
bot
imp 79 80
imp 78 81
imp 82 80
imp 83 80
imp 77 84
imp 85 80
imp 86 80
imp 76 87
imp 88 80
imp 89 80
imp 69 90
imp 91 80
imp 92 80
imp 65 93
imp 94 80
imp 95 80
imp 58 96
imp 97 80
imp 98 80
imp 57 99
imp 100 80
imp 101 80
imp 57 102
imp 103 80
imp 104 80
imp 56 105
imp 106 80
imp 107 80
imp 48 108
imp 109 80
imp 110 80
imp 48 111
imp 112 80
imp 113 80
imp 45 114
imp 115 80
imp 116 80
imp 41 117
imp 118 80
hyp
refl 40
law 121
mp 41 120 122
refl 44
law 124
mp 45 120 125
= 46 1
= 1 47
spec 3 28 120
refl 47
law 130
subst 128 47 28 129 131
add0 28
law 133
subst 127 28 47 132 134
mp 48 120 135
= 51 1
= 1 55
= 55 1
+ 1 28
= 55 140
= 54 1
add0 0
law 143
+ 0 53
= 145 2
mul0 28
law 147
refl 145
law 149
subst 146 53 0 148 150
+ 1 53
= 54 152
spec 26 28 120
refl 54
law 155
subst 153 52 0 154 156
subst 142 145 40 151 157
subst 142 40 0 144 158
refl 55
law 160
subst 141 54 0 159 161
subst 139 47 28 129 162
subst 138 55 28 163 161
+ 1 0
= 51 165
= 50 1
+ 28 42
= 168 62
mul0 0
law 170
refl 168
law 172
subst 169 42 0 171 173
+ 1 42
= 50 175
spec 30 28 120
refl 50
law 178
subst 176 49 28 177 179
subst 167 168 46 174 180
subst 167 46 28 134 181
refl 51
law 183
subst 166 50 28 182 184
subst 137 46 28 134 185
subst 137 28 55 164 186
mp 56 120 187
= 47 1
= 1 46
refl 46
law 191
subst 190 46 28 134 192
subst 189 28 46 193 129
mp 57 120 194
= 1 51
subst 196 51 28 186 184
subst 139 28 51 197 163
mp 58 120 198
s 6
+ 200 0
= 201 1
+ 28 62
+ 28 5
s 204
+ 0 205
= 1 206
= 206 1
+ 0 203
spec 3 203 120
= 206 2
= 205 1
+ 62 28
+ 204 28
= 214 1
+ 28 140
+ 5 28
+ 28 217
= 218 62
spec 15 1 120
spec 14 28 220
refl 216
law 222
subst 219 140 62 221 223
+ 204 1
+ 28 8
= 225 226
all 227
spec 23 28 120
spec 228 1 229
spec 227 28 230
subst 215 216 203 224 231
= 1 214
+ 62 0
s 234
+ 204 0
s 236
= 237 59
add0 62
law 239
refl 235
law 241
subst 238 234 62 240 242
addS 62 0
law 244
subst 215 235 63 243 245
refl 213
law 247
subst 233 213 63 246 248
subst 212 213 203 232 249
refl 64
law 251
subst 211 63 203 250 252
subst 208 209 203 210 253
subst 207 64 203 254 252
+ 203 0
add0 203
law 257
= 201 165
= 200 1
= 200 59
= 6 1
= 1 217
= 217 1
s 165
+ 5 0
s 266
= 267 59
add0 1
law 269
refl 265
law 271
subst 268 165 1 270 272
addS 1 0
law 274
subst 264 265 59 273 275
refl 140
law 277
subst 263 140 59 276 278
subst 262 140 62 221 279
refl 60
law 281
subst 261 59 62 280 282
subst 260 63 213 249 283
subst 260 213 203 232 284
refl 61
law 286
subst 259 60 203 285 287
subst 202 256 203 258 288
subst 202 203 64 255 289
mp 65 120 290
+ 66 5
+ 0 292
= 1 293
= 293 1
= 293 2
= 292 1
+ 28 28
+ 298 1
= 299 203
spec 228 28 229
spec 300 1 301
= 292 13
= 1 298
= 298 1
s 46
= 306 59
refl 306
law 308
subst 307 46 28 134 309
addS 28 0
law 311
subst 305 306 66 310 312
refl 298
law 314
subst 304 298 66 313 315
refl 67
law 317
subst 303 66 298 316 318
subst 297 299 203 302 319
refl 68
law 321
subst 296 67 203 320 322
subst 295 209 203 210 323
subst 294 68 203 324 322
subst 202 203 68 325 289
mp 69 120 326
* 28 292
+ 328 42
+ 329 0
= 330 1
* 0 292
+ 332 53
+ 333 200
= 1 334
= 334 1
+ 0 60
+ 0 200
= 338 2
refl 337
law 340
subst 339 60 203 285 341
+ 1 200
= 334 343
= 333 1
= 333 152
= 332 1
* 0 203
spec 26 203 120
= 332 25
refl 73
law 351
subst 350 67 203 320 352
subst 347 348 0 349 353
refl 74
law 355
subst 346 73 0 354 356
subst 345 145 40 151 357
subst 345 40 0 144 358
refl 75
law 360
subst 344 74 0 359 361
subst 336 337 209 342 362
subst 336 209 203 210 363
subst 335 75 203 364 361
= 330 165
= 329 1
+ 203 42
+ 28 204
+ 369 42
+ 369 1
= 370 371
refl 368
law 373
subst 372 42 0 171 374
= 329 175
= 328 1
* 28 203
* 28 369
= 379 1
* 28 62
+ 49 381
* 28 204
+ 49 383
= 384 1
+ 28 381
+ 28 383
= 387 62
= 383 1
+ 49 29
* 28 5
+ 49 391
= 392 1
+ 28 29
+ 28 391
= 395 62
spec 30 1 120
refl 394
law 398
subst 396 29 1 397 399
+ 1 391
= 392 401
refl 390
law 403
subst 402 49 28 177 404
subst 393 394 62 400 405
= 381 390
* 28 8
+ 391 29
= 408 409
all 410
spec 38 28 120
spec 411 28 412
spec 407 1 413
subst 389 390 62 406 414
refl 386
law 416
subst 388 381 62 415 417
+ 1 383
= 384 419
refl 382
law 421
subst 420 49 28 177 422
subst 385 386 203 418 423
spec 407 62 413
subst 380 382 203 424 425
= 328 29
refl 70
law 428
subst 427 67 203 320 429
subst 377 378 203 426 430
refl 71
law 432
subst 376 70 203 431 433
subst 367 368 256 375 434
subst 367 256 203 258 435
refl 72
law 437
subst 366 71 203 436 438
subst 331 256 203 258 439
subst 331 203 75 365 440
mp 76 120 441
= 1 201
subst 443 61 203 289 287
subst 208 203 61 444 254
mp 77 120 445
subst 295 203 61 444 324
mp 78 120 447
= 1 330
subst 449 72 203 440 438
subst 336 203 72 450 364
mp 79 448 451
intro 452
mp 83 446 453
intro 454
mp 86 442 455
intro 456
mp 89 327 457
intro 458
mp 92 291 459
intro 460
mp 95 199 461
intro 462
mp 98 195 463
intro 464
mp 101 195 465
intro 466
mp 104 188 467
intro 468
mp 107 136 469
intro 470
mp 110 136 471
intro 472
mp 113 126 473
intro 474
mp 116 123 475
intro 476
mp 119 123 477
intro 478
gen 479
intro 480
+ 5 59
* 17 482
* 17 59
+ 33 484
= 483 485
imp 36 486
all 487
* 5 165
* 5 1
* 5 0
+ 490 491
= 489 492
ind 36
* 17 266
= 495 1
= 33 1
+ 490 0
+ 33 0
+ 33 1
= 499 500
* 17 0
= 1 502
mul0 5
law 504
refl 491
law 506
subst 503 491 0 505 507
refl 498
law 509
subst 501 0 491 508 510
= 1 499
add0 490
law 513
subst 512 498 490 514 510
subst 497 498 492 511 515
= 495 34
refl 489
law 518
subst 517 165 1 270 519
subst 496 490 492 516 520
mp 493 494 521
v n3
+ 17 6
* 523 524
= 525 1
* 17 9
s 18
* 523 528
= 529 1
+ 32 17
* 523 18
+ 532 523
= 533 1
+ 35 17
* 523 17
* 523 5
+ 536 537
+ 538 523
= 539 1
+ 34 17
+ 33 541
+ 537 523
+ 536 543
+ 536 1
= 544 545
* 523 6
= 1 547
mulS 17 1
law 549
refl 484
law 551
subst 548 484 541 550 552
refl 542
law 554
subst 546 541 484 553 555
+ 538 1
+ 537 1
+ 536 558
= 557 559
v n4
* 561 523
+ 562 5
+ 563 1
+ 562 8
= 564 565
all 566
spec 23 33 120
spec 567 34 568
spec 560 17 569
subst 540 542 485 556 570
+ 1 523
= 533 572
refl 531
law 574
subst 573 32 35 120 575
subst 534 535 485 571 576
mulS 17 8
law 578
subst 530 531 485 577 579
* 523 1
= 525 581
addS 5 1
law 583
refl 483
law 585
subst 582 482 9 584 586
subst 526 527 485 580 587
intro 588
gen 589
mp 488 522 590
gen 591
gen 592
mp 39 481 593
intro 594
* 28 59
= 596 59
imp 30 597
all 598
= 53 0
ind 30
mp 600 601 148
* 28 6
= 603 1
+ 29 28
+ 391 28
= 606 1
+ 29 0
s 608
+ 391 0
s 610
= 611 1
s 29
s 391
= 614 59
refl 613
law 616
subst 615 29 1 120 617
= 611 59
add0 29
law 620
refl 609
law 622
subst 619 608 29 621 623
subst 612 613 59 618 624
addS 29 0
law 626
subst 607 609 59 625 627
mulS 28 1
law 629
subst 604 605 59 628 630
intro 631
gen 632
mp 599 602 633
mp 31 595 634
intro 635
* 0 59
= 637 0
imp 26 638
all 639
= 42 0
ind 26
mp 641 642 171
* 0 6
= 644 1
+ 25 0
* 0 5
+ 647 0
= 648 1
add0 25
law 650
subst 649 25 0 120 651
mulS 0 1
law 653
subst 645 646 0 652 654
intro 655
gen 656
mp 640 643 657
mp 27 636 658
intro 659
+ 18 59
+ 17 482
= 661 662
imp 21 663
all 664
+ 8 0
+ 5 165
= 666 667
ind 21
+ 18 0
= 670 1
+ 17 1
= 18 672
= 1 266
refl 165
law 675
subst 674 165 1 270 676
refl 8
law 678
subst 673 1 165 677 679
add0 8
law 681
subst 671 8 667 680 682
mp 668 669 683
+ 523 17
+ 685 6
= 686 1
s 19
+ 685 5
s 689
= 690 1
s 20
+ 523 18
s 693
= 694 1
+ 17 9
+ 523 528
+ 523 1
= 697 698
= 1 524
refl 482
law 701
subst 700 482 9 584 702
refl 696
law 704
subst 699 9 482 703 705
= 1 697
addS 17 8
law 708
subst 707 696 692 709 705
subst 695 696 662 706 710
= 690 59
refl 688
law 713
subst 712 19 20 120 714
subst 691 692 662 711 715
addS 18 1
law 717
subst 687 688 662 716 718
intro 719
gen 720
mp 665 684 721
gen 722
gen 723
mp 24 660 724
intro 725
+ 59 5
= 482 727
imp 14 728
all 729
= 165 2
ind 14
= 266 1
+ 0 5
= 1 734
spec 3 1 120
refl 2
law 737
subst 735 2 1 736 738
subst 733 1 2 739 270
mp 731 732 740
= 524 1
= 528 1
s 13
+ 6 17
= 1 745
spec 11 1 120
spec 10 5 747
refl 727
law 749
subst 746 727 744 748 750
= 528 59
refl 9
law 753
subst 752 8 13 120 754
subst 743 744 727 751 755
subst 742 9 727 756 584
intro 757
gen 758
mp 730 741 759
gen 760
mp 16 726 761
intro 762
+ 6 59
s 482
= 764 765
imp 10 766
all 767
+ 59 0
= 769 265
ind 10
+ 6 0
= 772 1
= 6 59
refl 59
law 775
subst 774 1 165 677 776
add0 59
law 778
subst 773 59 265 777 779
mp 770 771 780
s 17
+ 782 6
= 783 1
s 7
+ 782 5
s 786
= 787 1
s 9
s 528
= 790 59
refl 789
law 792
subst 791 9 482 703 793
= 787 59
refl 785
law 796
subst 795 7 9 120 797
subst 788 789 765 794 798
addS 6 1
law 800
subst 784 785 765 799 801
intro 802
gen 803
mp 768 781 804
gen 805
mp 12 763 806
intro 807
+ 0 59
= 809 59
imp 3 810
all 811
= 40 0
ind 3
mp 813 814 144
+ 0 6
= 816 1
s 2
s 734
= 819 59
refl 818
law 821
subst 820 2 1 120 822
addS 0 1
law 824
subst 817 818 59 823 825
intro 826
gen 827
mp 812 815 828
mp 4 808 829"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((0 + 0) = (0 + 0)) → (((((0 + 0) = (0 + 0)) → (((((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → ((((((((Nat.succ 0) * ((Nat.succ (Nat.succ 0)) + n0)) + (0 * 0)) + 0) = (((0 * ((Nat.succ (Nat.succ 0)) + n0)) + ((Nat.succ 0) * 0)) + (Nat.succ (Nat.succ n0)))) → (((((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 * ((Nat.succ (Nat.succ 0)) + n0)) + ((Nat.succ 0) * 0)) + (Nat.succ (Nat.succ n0))) = ((((Nat.succ 0) * ((Nat.succ (Nat.succ 0)) + n0)) + (0 * 0)) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((0 + 0) = (0 + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ (((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + 0)) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) ∧ ((((((Nat.succ 0) * ((Nat.succ (Nat.succ 0)) + n0)) + (0 * 0)) + 0) = (((0 * ((Nat.succ (Nat.succ 0)) + n0)) + ((Nat.succ 0) * 0)) + (Nat.succ (Nat.succ n0)))) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((((0 * ((Nat.succ (Nat.succ 0)) + n0)) + ((Nat.succ 0) * 0)) + (Nat.succ (Nat.succ n0))) = ((((Nat.succ 0) * ((Nat.succ (Nat.succ 0)) + n0)) + (0 * 0)) + 0))))))))))))))))) :=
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
