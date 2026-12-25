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
  peanis_table% "v n5
v n2
v n7
v n1
* 2 3
v n6
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n4
v n3
* 5 3
* 2 6
+ 13 14
+ 12 15
+ 11 16
= 10 17
bot
imp 18 19
all 20
imp 21 19
imp 22 19
all 23
imp 24 19
+ 1 15
+ 0 26
+ 12 8
+ 11 28
= 27 29
imp 30 19
all 31
imp 32 19
imp 33 19
all 34
imp 35 19
imp 25 36
imp 36 25
imp 38 19
imp 37 39
imp 40 19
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
* 0 1
= 42 0
all 43
s 0
* 1 45
= 46 1
all 47
* 6 1
* 5 1
+ 50 1
= 49 51
all 52
all 53
* 1 5
= 50 55
all 56
all 57
* 17 8
* 17 5
* 17 1
+ 60 61
= 59 62
all 63
all 64
all 65
* 18 1
+ 61 50
= 67 68
all 69
all 70
all 71
v n5
v n6
* 74 5
v n7
* 76 1
+ 75 77
+ 17 78
+ 73 79
v n4
v n3
* 76 5
* 74 1
+ 83 84
+ 82 85
+ 81 86
= 80 87
bot
imp 88 89
all 90
imp 91 89
imp 92 89
all 93
imp 94 89
+ 17 85
+ 73 96
+ 82 78
+ 81 98
= 97 99
imp 100 89
all 101
imp 102 89
imp 103 89
all 104
imp 105 89
imp 95 106
imp 106 95
hyp
v n8
* 110 1
+ 83 111
+ 82 112
+ 74 113
* 110 5
+ 115 77
+ 81 116
+ 73 117
= 114 118
imp 119 89
all 120
imp 121 89
imp 122 89
all 123
imp 124 89
v n9
* 126 1
+ 115 127
+ 81 128
+ 76 129
* 126 5
+ 131 111
+ 73 132
+ 74 133
= 130 134
imp 135 89
all 136
imp 137 89
imp 138 89
all 139
imp 140 89
spec 139 1 109
+ 84 83
+ 17 143
+ 73 144
+ 77 75
+ 82 146
+ 81 147
= 145 148
spec 120 5 109
* 97 45
* 99 0
+ 151 152
* 99 45
* 97 0
+ 154 155
= 153 156
+ 145 156
+ 148 156
= 158 159
* 110 17
+ 83 161
+ 82 162
+ 74 163
+ 164 1
* 76 17
+ 115 166
+ 81 167
+ 73 168
+ 169 1
= 165 170
= 164 169
imp 171 172
* 126 82
+ 161 174
+ 81 175
+ 76 176
+ 177 1
= 178 8
= 177 5
imp 179 180
all 181
spec 40 145 109
spec 182 148 183
spec 173 156 184
mp 160 185 109
intro 186
+ 166 115
+ 81 188
+ 73 189
* 190 45
+ 161 83
+ 82 192
+ 74 193
* 194 0
+ 191 195
+ 164 196
= 197 1
+ 148 153
+ 169 196
= 170 200
* 194 45
* 190 0
+ 202 203
= 1 204
refl 153
law 206
subst 205 153 156 109 207
refl 159
law 209
subst 201 156 153 208 210
* 1 74
* 1 76
* 5 74
* 5 76
+ 81 73
+ 82 216
+ 17 217
+ 215 218
+ 214 219
+ 213 220
+ 212 221
+ 169 204
= 1 223
= 223 1
+ 82 81
+ 214 226
+ 213 227
+ 17 73
+ 215 229
+ 212 230
+ 228 231
* 5 110
* 17 76
+ 234 216
+ 233 235
* 17 110
+ 82 74
+ 237 238
+ 215 239
+ 236 240
= 241 1
+ 212 220
+ 213 243
+ 215 1
+ 233 245
+ 233 1
+ 215 247
= 246 248
* 17 126
+ 250 8
+ 250 1
+ 5 252
= 251 253
all 254
spec 34 213 109
spec 255 212 256
spec 249 220 257
+ 227 231
+ 213 259
+ 235 240
+ 233 261
= 262 247
= 261 1
+ 212 219
+ 214 265
+ 234 245
+ 234 1
+ 215 268
= 267 269
* 82 110
+ 271 8
+ 271 1
+ 5 273
= 272 274
all 275
spec 34 214 109
spec 276 212 277
spec 270 219 278
+ 226 231
+ 214 280
+ 216 240
+ 234 282
= 283 268
= 282 1
+ 17 216
+ 215 286
+ 212 287
+ 82 288
+ 73 74
+ 82 290
+ 237 291
+ 215 292
+ 81 293
= 294 1
+ 82 287
+ 212 296
+ 81 292
+ 215 298
= 299 245
= 298 1
+ 82 286
+ 215 302
+ 81 291
+ 237 304
+ 237 1
= 305 306
+ 82 1
+ 81 308
+ 81 1
+ 82 310
= 309 311
+ 73 8
+ 73 1
+ 5 314
= 313 315
all 316
spec 34 82 109
spec 317 17 318
spec 312 216 319
refl 303
law 321
subst 307 302 218 320 322
+ 81 306
+ 237 310
= 324 325
spec 317 215 318
spec 326 286 327
subst 301 303 219 323 328
refl 297
law 330
subst 300 296 219 329 331
+ 81 245
+ 215 310
= 333 334
spec 317 212 318
spec 335 287 336
subst 295 297 265 332 337
+ 81 231
+ 82 339
+ 73 240
+ 81 341
= 342 310
= 341 1
+ 81 230
+ 212 345
+ 73 239
+ 215 347
= 348 245
= 347 1
+ 81 229
+ 215 351
+ 73 238
+ 237 353
= 354 306
+ 73 308
+ 82 314
= 356 357
+ 74 8
+ 74 1
+ 5 360
= 359 361
all 362
spec 34 81 109
spec 363 17 364
spec 358 73 365
refl 352
law 367
subst 355 351 286 366 368
+ 73 306
+ 237 314
= 370 371
spec 363 215 364
spec 372 229 373
subst 350 352 287 369 374
refl 346
law 376
subst 349 345 287 375 377
+ 73 245
+ 215 314
= 379 380
spec 363 212 364
spec 381 230 382
subst 344 346 288 378 383
refl 340
law 385
subst 343 339 288 384 386
+ 216 1
+ 81 314
= 388 389
+ 73 5
+ 391 1
= 392 313
all 393
spec 23 82 109
spec 394 81 395
spec 390 231 396
subst 285 340 289 387 397
subst 285 289 265 338 398
refl 281
law 400
subst 284 280 265 399 401
+ 235 1
+ 234 388
= 403 404
+ 271 5
+ 406 1
= 407 272
all 408
spec 23 214 109
spec 409 226 410
spec 405 231 411
subst 264 281 266 402 412
subst 264 266 243 279 413
refl 260
law 415
subst 263 259 243 414 416
+ 236 1
+ 233 403
= 418 419
+ 250 5
+ 421 1
= 422 251
all 423
spec 23 213 109
spec 424 227 425
spec 420 231 426
subst 242 260 244 417 427
subst 242 244 222 258 428
+ 228 153
+ 236 204
= 431 418
= 204 1
+ 231 0
add0 231
law 435
+ 231 152
+ 240 203
+ 240 1
= 438 439
= 203 1
* 228 0
mul0 228
law 443
* 1 0
= 203 445
= 190 1
+ 214 82
+ 213 448
+ 81 449
+ 234 81
+ 233 451
+ 73 452
= 453 1
+ 81 448
+ 213 455
+ 73 451
+ 233 457
= 458 247
= 457 1
+ 81 82
+ 214 461
+ 73 81
+ 234 463
= 464 268
+ 1 73
= 314 466
spec 15 81 109
spec 467 82 468
refl 462
law 470
subst 465 461 226 469 471
+ 73 268
+ 234 314
= 473 474
spec 363 214 364
spec 475 82 476
subst 460 462 227 472 477
refl 456
law 479
subst 459 455 227 478 480
+ 73 247
+ 233 314
= 482 483
spec 363 213 364
spec 484 448 485
subst 454 456 228 481 486
= 190 314
= 189 1
+ 213 214
+ 82 490
+ 233 234
+ 81 492
= 493 1
+ 82 214
+ 213 495
+ 81 234
+ 233 497
= 498 247
+ 1 81
= 310 500
spec 15 82 109
spec 501 214 502
refl 496
law 504
subst 499 495 448 503 505
+ 81 247
+ 233 310
= 507 508
spec 317 213 318
spec 509 214 510
subst 494 496 449 506 511
= 189 310
= 188 1
+ 214 213
+ 1 234
= 268 516
spec 15 214 109
spec 517 213 518
+ 214 77
+ 234 115
= 521 268
* 1 110
= 111 523
spec 57 76 109
spec 524 1 525
refl 520
law 527
subst 522 77 213 526 528
+ 1 115
= 188 530
= 77 213
spec 57 74 109
spec 532 5 533
refl 78
law 535
subst 531 75 214 534 536
subst 514 520 515 529 537
subst 514 515 490 519 538
refl 98
law 540
subst 513 78 490 539 541
subst 489 491 449 512 542
refl 99
law 544
subst 488 98 449 543 545
subst 447 450 228 487 546
refl 152
law 548
subst 446 99 228 547 549
subst 441 442 0 444 550
refl 437
law 552
subst 440 152 0 551 553
+ 1 203
= 204 555
= 202 1
* 231 45
* 240 45
= 559 1
* 212 45
* 230 45
+ 561 562
* 215 45
* 239 45
+ 564 565
= 566 1
+ 212 562
+ 215 565
= 569 245
= 565 1
* 229 45
+ 564 572
* 237 45
* 238 45
+ 574 575
= 576 1
+ 215 572
+ 237 575
= 579 306
= 575 1
* 17 45
* 73 45
+ 582 583
* 82 45
* 74 45
+ 585 586
= 587 1
+ 17 583
+ 82 586
= 590 308
spec 47 73 109
refl 589
law 593
subst 591 583 73 592 594
+ 1 586
= 587 596
spec 47 17 109
refl 584
law 599
subst 597 582 17 598 600
subst 588 589 229 595 601
* 238 1
* 82 1
+ 604 84
= 603 605
+ 81 5
* 607 1
* 81 1
+ 609 50
= 608 610
all 611
spec 71 17 109
spec 612 73 613
spec 606 45 614
subst 581 584 229 602 615
refl 578
law 617
subst 580 572 229 616 618
+ 1 575
= 576 620
spec 47 215 109
refl 573
law 623
subst 621 564 215 622 624
subst 577 578 230 619 625
* 239 1
* 237 1
+ 628 603
= 627 629
* 82 126
+ 631 5
* 632 1
* 631 1
+ 634 50
= 633 635
all 636
spec 71 215 109
spec 637 229 638
spec 630 45 639
subst 571 573 230 626 640
refl 568
law 642
subst 570 562 230 641 643
+ 1 565
= 566 645
spec 47 212 109
refl 563
law 648
subst 646 561 212 647 649
subst 567 568 231 644 650
* 240 1
* 215 1
+ 653 627
= 652 654
+ 237 5
* 656 1
+ 628 50
= 657 658
all 659
spec 71 212 109
spec 660 230 661
spec 655 45 662
subst 560 563 231 651 663
= 202 46
= 194 1
+ 215 17
+ 212 667
+ 73 668
+ 237 82
+ 215 670
+ 74 671
= 672 1
+ 73 667
+ 212 674
+ 74 670
+ 215 676
= 677 245
= 676 1
+ 73 17
+ 215 680
+ 74 82
+ 237 682
= 683 306
+ 1 74
= 360 685
spec 15 73 109
spec 686 17 687
refl 681
law 689
subst 684 680 229 688 690
+ 74 306
+ 237 360
= 692 693
+ 76 8
+ 76 1
+ 5 696
= 695 697
all 698
spec 34 73 109
spec 699 215 700
spec 694 17 701
subst 679 681 230 691 702
refl 675
law 704
subst 678 674 230 703 705
+ 74 245
+ 215 360
= 707 708
spec 699 212 700
spec 709 667 710
subst 673 675 231 706 711
= 194 360
= 193 1
+ 212 215
+ 17 715
+ 215 237
+ 82 717
= 718 1
+ 17 215
+ 212 720
+ 82 237
+ 215 722
= 723 245
+ 1 82
= 308 725
spec 15 17 109
spec 726 215 727
refl 721
law 729
subst 724 720 667 728 730
+ 82 245
+ 215 308
= 732 733
+ 81 8
+ 5 310
= 735 736
all 737
spec 34 17 109
spec 738 212 739
spec 734 215 740
subst 719 721 668 731 741
= 193 308
= 192 1
+ 215 212
+ 1 237
= 306 746
spec 15 215 109
spec 747 212 748
+ 215 84
+ 237 83
= 751 306
spec 532 1 533
refl 750
law 754
subst 752 84 212 753 755
+ 1 83
= 192 757
spec 524 5 525
refl 85
law 760
subst 758 83 215 759 761
subst 744 750 745 756 762
subst 744 745 715 749 763
refl 96
law 765
subst 743 85 715 764 766
subst 714 716 668 742 767
refl 97
law 769
subst 713 96 668 768 770
subst 666 669 231 712 771
refl 151
law 773
subst 665 97 231 772 774
subst 557 558 231 664 775
subst 556 151 231 776 207
subst 433 437 434 554 777
subst 433 434 231 436 778
refl 430
law 780
subst 432 153 231 779 781
+ 1 204
= 223 783
= 169 1
= 169 314
= 168 1
= 168 310
= 167 1
+ 213 75
+ 233 166
= 791 247
refl 790
law 793
subst 792 75 214 534 794
+ 1 166
= 167 796
refl 146
law 798
subst 797 77 213 526 799
subst 789 790 490 795 800
refl 147
law 802
subst 788 146 490 801 803
subst 787 491 449 512 804
refl 148
law 806
subst 786 147 449 805 807
subst 785 450 228 487 808
refl 199
law 810
subst 784 148 228 809 811
subst 225 430 232 782 812
subst 225 232 222 429 813
subst 224 199 222 814 811
+ 231 228
+ 240 236
= 817 1
+ 230 228
+ 212 819
+ 239 236
+ 215 821
= 822 245
= 821 1
+ 214 218
+ 213 825
+ 215 826
+ 81 290
+ 82 828
+ 234 829
+ 233 830
+ 237 831
= 832 1
+ 215 825
+ 213 834
+ 237 830
+ 233 836
= 837 247
+ 237 268
+ 234 306
= 839 840
+ 631 8
+ 631 1
+ 5 843
= 842 844
all 845
spec 34 215 109
spec 846 214 847
spec 841 218 848
refl 835
law 850
subst 838 834 220 849 851
+ 237 247
+ 233 306
= 853 854
spec 846 213 847
spec 855 825 856
subst 833 835 221 852 857
+ 229 228
+ 215 859
+ 238 236
+ 237 861
= 862 306
= 861 1
+ 214 217
+ 213 865
+ 17 866
+ 234 828
+ 233 868
+ 82 869
= 870 1
+ 17 865
+ 213 872
+ 82 868
+ 233 874
= 875 247
+ 82 268
+ 234 308
= 877 878
spec 738 214 739
spec 879 217 880
refl 873
law 882
subst 876 872 825 881 883
+ 82 247
+ 233 308
= 885 886
spec 738 213 739
spec 887 865 888
subst 871 873 826 884 889
+ 73 228
+ 17 891
+ 74 236
+ 82 893
= 894 308
= 893 1
+ 73 227
+ 213 897
+ 74 235
+ 233 899
= 900 247
= 899 1
+ 73 226
+ 214 903
+ 74 216
+ 234 905
= 906 268
= 905 1
+ 82 463
+ 74 73
+ 81 910
= 911 310
spec 686 81 687
refl 909
law 914
subst 912 463 216 913 915
+ 74 310
+ 81 360
= 917 918
spec 699 82 700
spec 919 81 920
subst 908 909 217 916 921
refl 904
law 923
subst 907 903 217 922 924
+ 74 268
+ 234 360
= 926 927
spec 699 214 700
spec 928 226 929
subst 902 904 865 925 930
refl 898
law 932
subst 901 897 865 931 933
+ 74 247
+ 233 360
= 935 936
spec 699 213 700
spec 937 227 938
subst 896 898 866 934 939
refl 892
law 941
subst 895 891 866 940 942
+ 238 1
+ 82 360
= 944 945
+ 607 1
= 947 735
all 948
spec 23 17 109
spec 949 73 950
spec 946 228 951
subst 864 892 867 943 952
subst 864 867 826 890 953
refl 860
law 955
subst 863 859 826 954 956
+ 239 1
+ 237 944
= 958 959
+ 632 1
= 961 842
all 962
spec 23 215 109
spec 963 229 964
spec 960 228 965
subst 824 860 827 957 966
subst 824 827 221 858 967
refl 820
law 969
subst 823 819 221 968 970
+ 215 958
= 439 972
+ 656 1
+ 237 8
= 974 975
all 976
spec 23 212 109
spec 977 230 978
spec 973 228 979
subst 818 820 222 971 980
+ 231 156
+ 240 196
= 983 439
= 196 1
+ 228 0
add0 228
law 987
+ 228 155
+ 236 195
= 990 418
= 195 1
* 231 0
mul0 231
law 994
= 195 445
refl 155
law 997
subst 996 97 231 772 998
subst 992 993 0 995 999
refl 989
law 1001
subst 991 155 0 1000 1002
+ 1 195
= 196 1004
= 191 1
* 228 45
* 236 45
= 1008 1
* 213 45
* 227 45
+ 1010 1011
* 233 45
* 235 45
+ 1013 1014
= 1015 1
+ 213 1011
+ 233 1014
= 1018 247
= 1014 1
* 214 45
* 226 45
+ 1021 1022
* 234 45
* 216 45
+ 1024 1025
= 1026 1
+ 214 1022
+ 234 1025
= 1029 268
= 1025 1
* 81 45
+ 585 1032
+ 1032 583
= 1034 1
+ 82 1032
+ 81 583
= 1037 310
spec 47 81 109
refl 1036
law 1040
subst 1038 1032 81 1039 1041
+ 1 583
= 1034 1043
spec 47 82 109
refl 1033
law 1046
subst 1044 585 82 1045 1047
subst 1035 1036 226 1042 1048
* 216 1
* 73 1
+ 609 1051
= 1050 1052
* 391 1
+ 1051 50
= 1054 1055
all 1056
spec 71 82 109
spec 1057 81 1058
spec 1053 45 1059
subst 1031 1033 226 1049 1060
refl 1028
law 1062
subst 1030 1022 226 1061 1063
+ 1 1025
= 1026 1065
spec 47 214 109
refl 1023
law 1068
subst 1066 1021 214 1067 1069
subst 1027 1028 227 1064 1070
* 235 1
* 234 1
+ 1073 1050
= 1072 1074
* 406 1
* 271 1
+ 1077 50
= 1076 1078
all 1079
spec 71 214 109
spec 1080 226 1081
spec 1075 45 1082
subst 1020 1023 227 1071 1083
refl 1017
law 1085
subst 1019 1011 227 1084 1086
+ 1 1014
= 1015 1088
spec 47 213 109
refl 1012
law 1091
subst 1089 1010 213 1090 1092
subst 1016 1017 228 1087 1093
* 236 1
* 233 1
+ 1096 1072
= 1095 1097
* 421 1
* 250 1
+ 1100 50
= 1099 1101
all 1102
spec 71 213 109
spec 1103 227 1104
spec 1098 45 1105
subst 1009 1012 228 1094 1106
= 191 46
refl 154
law 1109
subst 1108 99 228 547 1110
subst 1006 1007 228 1107 1111
refl 156
law 1113
subst 1005 154 228 1112 1114
subst 985 989 986 1003 1115
subst 985 986 228 988 1116
refl 982
law 1118
subst 984 156 228 1117 1119
+ 1 196
= 197 1121
= 164 1
= 164 360
= 163 1
= 163 308
= 162 1
+ 212 83
+ 215 161
= 1129 245
refl 1128
law 1131
subst 1130 83 215 759 1132
+ 1 161
= 162 1134
refl 143
law 1136
subst 1135 84 212 753 1137
subst 1127 1128 715 1133 1138
refl 144
law 1140
subst 1126 143 715 1139 1141
subst 1125 716 668 742 1142
refl 145
law 1144
subst 1124 144 668 1143 1145
subst 1123 669 231 712 1146
refl 158
law 1148
subst 1122 145 231 1147 1149
subst 198 982 816 1120 1150
subst 198 816 222 981 1151
subst 198 222 199 815 1152
subst 198 199 159 211 1153
mp 160 187 1154
intro 1155
+ 46 203
+ 191 445
= 1157 1158
= 1 194
subst 1160 97 99 109 770
+ 154 152
refl 1162
law 1163
subst 1159 99 97 1161 1164
mp 157 1156 1165
mp 149 150 1166
intro 1167
mp 122 142 1168
intro 1169
mp 141 109 1170
intro 1171
gen 1172
mp 102 109 1173
intro 1174
dne 1175
mp 125 109 1176
intro 1177
gen 1178
mp 105 109 1179
intro 1180
dne 1181
intro 1182
mp 108 109 1183
+ 82 116
+ 74 1185
+ 81 112
+ 73 1187
= 1186 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
+ 81 132
+ 76 1196
+ 73 128
+ 74 1198
= 1197 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
spec 1204 1 109
+ 17 146
+ 73 1208
+ 82 143
+ 81 1210
= 1209 1211
spec 1190 5 109
* 80 45
* 87 0
+ 1214 1215
* 87 45
* 80 0
+ 1217 1218
= 1216 1219
+ 1209 1219
+ 1211 1219
= 1221 1222
+ 82 167
+ 74 1224
+ 1225 1
+ 81 162
+ 73 1227
+ 1228 1
= 1226 1229
= 1225 1228
imp 1230 1231
* 126 17
* 110 82
+ 1233 1234
+ 81 1235
+ 76 1236
+ 1237 1
= 1238 8
= 1237 5
imp 1239 1240
all 1241
spec 40 1209 109
spec 1242 1211 1243
spec 1232 1219 1244
mp 1223 1245 109
intro 1246
+ 81 192
+ 73 1248
* 1249 45
+ 82 188
+ 74 1251
* 1252 0
+ 1250 1253
+ 1225 1254
= 1255 1
+ 1211 1216
+ 1228 1254
= 1229 1258
* 1252 45
* 1249 0
+ 1260 1261
= 1 1262
refl 1216
law 1264
subst 1263 1216 1219 109 1265
refl 1222
law 1267
subst 1259 1219 1216 1266 1268
+ 1228 1262
= 1 1270
= 1270 1
+ 215 226
+ 212 1273
+ 214 229
+ 213 1275
+ 1274 1276
+ 237 216
+ 215 1278
+ 234 238
+ 233 1280
+ 1279 1281
= 1282 1
+ 1273 1276
+ 212 1284
+ 1278 1281
+ 215 1286
= 1287 245
= 1286 1
+ 226 1276
+ 215 1290
+ 216 1281
+ 237 1292
= 1293 306
= 1292 1
+ 214 286
+ 213 1296
+ 82 1297
+ 234 291
+ 233 1299
+ 81 1300
= 1301 1
+ 82 1296
+ 213 1303
+ 81 1299
+ 233 1305
= 1306 247
= 1305 1
+ 214 302
+ 234 304
= 1310 268
refl 1309
law 1312
subst 1311 302 218 320 1313
+ 81 268
+ 234 310
= 1315 1316
spec 317 214 318
spec 1317 286 1318
subst 1308 1309 825 1314 1319
refl 1304
law 1321
subst 1307 1303 825 1320 1322
spec 509 1296 510
subst 1302 1304 826 1323 1324
+ 81 1276
+ 82 1326
+ 73 1281
+ 81 1328
= 1329 310
= 1328 1
+ 81 1275
+ 213 1332
+ 73 1280
+ 233 1334
= 1335 247
= 1334 1
+ 214 351
+ 234 353
= 1339 268
refl 1338
law 1341
subst 1340 351 286 366 1342
spec 475 229 476
subst 1337 1338 1296 1343 1344
refl 1333
law 1346
subst 1336 1332 1296 1345 1347
spec 484 1275 485
subst 1331 1333 1297 1348 1349
refl 1327
law 1351
subst 1330 1326 1297 1350 1352
spec 390 1276 396
subst 1295 1327 1298 1353 1354
subst 1295 1298 826 1325 1355
refl 1291
law 1357
subst 1294 1290 826 1356 1358
+ 1278 1
+ 237 388
= 1360 1361
spec 963 226 964
spec 1362 1276 1363
subst 1289 1291 827 1359 1364
subst 1289 827 221 858 1365
refl 1285
law 1367
subst 1288 1284 221 1366 1368
+ 1279 1
+ 215 1360
= 1370 1371
spec 977 1273 978
spec 1372 1276 1373
subst 1283 1285 222 1369 1374
+ 1274 1216
+ 1279 1262
= 1377 1370
= 1262 1
+ 1276 0
add0 1276
law 1381
+ 1276 1215
+ 1281 1261
+ 1281 1
= 1384 1385
= 1261 1
* 1274 0
mul0 1274
law 1389
= 1261 445
= 1249 1
+ 215 82
+ 212 1393
+ 81 1394
+ 237 81
+ 215 1396
+ 73 1397
= 1398 1
+ 81 1393
+ 212 1400
+ 73 1396
+ 215 1402
= 1403 245
= 1402 1
+ 215 461
+ 237 463
= 1407 306
refl 1406
law 1409
subst 1408 461 226 469 1410
spec 372 82 373
subst 1405 1406 1273 1411 1412
refl 1401
law 1414
subst 1404 1400 1273 1413 1415
spec 381 1393 382
subst 1399 1401 1274 1416 1417
= 1249 314
= 1248 1
+ 82 715
+ 81 717
= 1422 1
+ 82 215
+ 212 1424
+ 81 237
+ 215 1426
= 1427 245
spec 501 215 502
refl 1425
law 1430
subst 1428 1424 1393 1429 1431
spec 335 215 336
subst 1423 1425 1394 1432 1433
= 1248 310
refl 86
law 1436
subst 1435 85 715 764 1437
subst 1420 1421 1394 1434 1438
refl 87
law 1440
subst 1419 86 1394 1439 1441
subst 1392 1395 1274 1418 1442
refl 1215
law 1444
subst 1391 87 1274 1443 1445
subst 1387 1388 0 1390 1446
refl 1383
law 1448
subst 1386 1215 0 1447 1449
+ 1 1261
= 1262 1451
= 1260 1
* 1276 45
* 1281 45
= 1455 1
* 1275 45
+ 1010 1457
* 1280 45
+ 1013 1459
= 1460 1
+ 213 1457
+ 233 1459
= 1463 247
= 1459 1
+ 1021 572
+ 1024 575
= 1467 1
+ 214 572
+ 234 575
= 1470 268
refl 1469
law 1472
subst 1471 572 229 616 1473
= 1467 620
refl 1466
law 1476
subst 1475 1021 214 1067 1477
subst 1468 1469 1275 1474 1478
* 1280 1
+ 1073 603
= 1480 1481
spec 1080 229 1081
spec 1482 45 1483
subst 1465 1466 1275 1479 1484
refl 1462
law 1486
subst 1464 1457 1275 1485 1487
+ 1 1459
= 1460 1489
refl 1458
law 1491
subst 1490 1010 213 1090 1492
subst 1461 1462 1276 1488 1493
* 1281 1
+ 1096 1480
= 1495 1496
spec 1103 1275 1104
spec 1497 45 1498
subst 1456 1458 1276 1494 1499
= 1260 46
= 1252 1
+ 214 17
+ 213 1503
+ 73 1504
+ 234 82
+ 233 1506
+ 74 1507
= 1508 1
+ 73 1503
+ 213 1510
+ 74 1506
+ 233 1512
= 1513 247
= 1512 1
+ 214 680
+ 234 682
= 1517 268
refl 1516
law 1519
subst 1518 680 229 688 1520
spec 928 17 929
subst 1515 1516 1275 1521 1522
refl 1511
law 1524
subst 1514 1510 1275 1523 1525
spec 937 1503 938
subst 1509 1511 1276 1526 1527
= 1252 360
= 1251 1
+ 17 490
+ 82 492
= 1532 1
+ 17 214
+ 213 1534
+ 82 234
+ 233 1536
= 1537 247
spec 726 214 727
refl 1535
law 1540
subst 1538 1534 1503 1539 1541
spec 887 214 888
subst 1533 1535 1504 1542 1543
= 1251 308
refl 79
law 1546
subst 1545 78 490 539 1547
subst 1530 1531 1504 1544 1548
refl 80
law 1550
subst 1529 79 1504 1549 1551
subst 1502 1505 1276 1528 1552
refl 1214
law 1554
subst 1501 80 1276 1553 1555
subst 1453 1454 1276 1500 1556
subst 1452 1214 1276 1557 1265
subst 1379 1383 1380 1450 1558
subst 1379 1380 1276 1382 1559
refl 1376
law 1561
subst 1378 1216 1276 1560 1562
+ 1 1262
= 1270 1564
= 1228 1
= 1228 314
= 1227 1
= 1227 310
refl 1210
law 1570
subst 1569 143 715 1139 1571
subst 1568 1421 1394 1434 1572
refl 1211
law 1574
subst 1567 1210 1394 1573 1575
subst 1566 1395 1274 1418 1576
refl 1257
law 1578
subst 1565 1211 1274 1577 1579
subst 1272 1376 1277 1563 1580
subst 1272 1277 222 1375 1581
subst 1271 1257 222 1582 1579
+ 1276 1274
+ 1281 1279
= 1585 1
+ 1275 1274
+ 213 1587
+ 1280 1279
+ 233 1589
= 1590 247
= 1589 1
+ 229 1274
+ 214 1593
+ 238 1279
+ 234 1595
= 1596 268
= 1595 1
+ 215 217
+ 212 1599
+ 17 1600
+ 237 828
+ 215 1602
+ 82 1603
= 1604 1
+ 17 1599
+ 212 1606
+ 82 1602
+ 215 1608
= 1609 245
+ 82 306
+ 237 308
= 1611 1612
spec 738 215 739
spec 1613 217 1614
refl 1607
law 1616
subst 1610 1606 219 1615 1617
spec 734 1599 740
subst 1605 1607 265 1618 1619
+ 73 1274
+ 17 1621
+ 74 1279
+ 82 1623
= 1624 308
= 1623 1
+ 73 1273
+ 212 1627
+ 74 1278
+ 215 1629
= 1630 245
= 1629 1
+ 215 903
+ 237 905
= 1634 306
refl 1633
law 1636
subst 1635 903 217 922 1637
spec 694 226 701
subst 1632 1633 1599 1638 1639
refl 1628
law 1641
subst 1631 1627 1599 1640 1642
spec 709 1273 710
subst 1626 1628 1600 1643 1644
refl 1622
law 1646
subst 1625 1621 1600 1645 1647
spec 946 1274 951
subst 1598 1622 1601 1648 1649
subst 1598 1601 265 1620 1650
refl 1594
law 1652
subst 1597 1593 265 1651 1653
+ 1280 1
+ 234 944
= 1655 1656
spec 409 229 410
spec 1657 1274 1658
subst 1592 1594 266 1654 1659
subst 1592 266 243 279 1660
refl 1588
law 1662
subst 1591 1587 243 1661 1663
+ 233 1655
= 1385 1665
spec 424 1275 425
spec 1666 1274 1667
subst 1586 1588 244 1664 1668
subst 1586 244 222 258 1669
+ 1276 1219
+ 1281 1254
= 1672 1385
= 1254 1
+ 1274 0
add0 1274
law 1676
+ 1274 1218
+ 1279 1253
= 1679 1370
= 1253 1
* 1276 0
mul0 1276
law 1683
= 1253 445
refl 1218
law 1686
subst 1685 80 1276 1553 1687
subst 1681 1682 0 1684 1688
refl 1678
law 1690
subst 1680 1218 0 1689 1691
+ 1 1253
= 1254 1693
= 1250 1
* 1274 45
* 1279 45
= 1697 1
* 1273 45
+ 561 1699
* 1278 45
+ 564 1701
= 1702 1
+ 212 1699
+ 215 1701
= 1705 245
= 1701 1
+ 564 1022
+ 574 1025
= 1709 1
+ 215 1022
+ 237 1025
= 1712 306
refl 1711
law 1714
subst 1713 1022 226 1061 1715
= 1709 1065
refl 1708
law 1718
subst 1717 564 215 622 1719
subst 1710 1711 1273 1716 1720
* 1278 1
+ 628 1050
= 1722 1723
spec 637 226 638
spec 1724 45 1725
subst 1707 1708 1273 1721 1726
refl 1704
law 1728
subst 1706 1699 1273 1727 1729
+ 1 1701
= 1702 1731
refl 1700
law 1733
subst 1732 561 212 647 1734
subst 1703 1704 1274 1730 1735
* 1279 1
+ 653 1722
= 1737 1738
spec 660 1273 661
spec 1739 45 1740
subst 1698 1700 1274 1736 1741
= 1250 46
refl 1217
law 1744
subst 1743 87 1274 1443 1745
subst 1695 1696 1274 1742 1746
refl 1219
law 1748
subst 1694 1217 1274 1747 1749
subst 1674 1678 1675 1692 1750
subst 1674 1675 1274 1677 1751
refl 1671
law 1753
subst 1673 1219 1274 1752 1754
+ 1 1254
= 1255 1756
= 1225 1
= 1225 360
= 1224 1
= 1224 308
refl 1208
law 1762
subst 1761 146 490 801 1763
subst 1760 1531 1504 1544 1764
refl 1209
law 1766
subst 1759 1208 1504 1765 1767
subst 1758 1505 1276 1528 1768
refl 1221
law 1770
subst 1757 1209 1276 1769 1771
subst 1256 1671 1584 1755 1772
subst 1256 1584 222 1670 1773
subst 1256 222 1257 1583 1774
subst 1256 1257 1222 1269 1775
mp 1223 1247 1776
intro 1777
+ 46 1261
+ 1250 445
= 1779 1780
= 1 1252
subst 1782 80 87 109 1551
+ 1217 1215
refl 1784
law 1785
subst 1781 87 80 1783 1786
mp 1220 1778 1787
mp 1212 1213 1788
intro 1789
mp 1192 1207 1790
intro 1791
mp 1206 109 1792
intro 1793
gen 1794
mp 91 109 1795
intro 1796
dne 1797
mp 1195 109 1798
intro 1799
gen 1800
mp 94 109 1801
intro 1802
dne 1803
intro 1804
mp 107 1184 1805
intro 1806
gen 1807
gen 1808
gen 1809
gen 1810
gen 1811
gen 1812
intro 1813
+ 82 17
* 1815 5
= 1816 1
* 1 18
* 5 1815
= 1819 1
* 1 17
+ 1821 55
* 5 82
* 5 17
+ 1823 1824
= 1825 1
+ 61 55
* 82 5
+ 1828 1824
+ 1828 1
= 1829 1830
spec 57 1 109
spec 56 5 1832
refl 1827
law 1834
subst 1831 55 50 1833 1835
+ 1 1824
= 1825 1837
spec 56 17 1832
refl 1822
law 1840
subst 1838 1821 61 1839 1841
subst 1826 1827 68 1836 1842
* 5 308
+ 1823 50
= 1844 1845
spec 65 1 109
spec 64 17 1847
spec 1846 5 1848
subst 1820 1822 68 1843 1849
* 1815 1
* 1 1815
= 1851 1852
spec 57 18 109
spec 1853 1 1854
subst 1817 1818 68 1850 1855
gen 1856
gen 1857
gen 1858
mp 72 1814 1859
intro 1860
s 1
+ 5 1862
* 17 1863
* 17 1862
+ 60 1865
= 1864 1866
imp 63 1867
all 1868
+ 1 0
* 5 1870
* 5 0
+ 50 1872
= 1871 1873
ind 63
+ 5 0
* 17 1876
= 1877 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 1881 1882
* 17 0
= 1 1884
mul0 5
law 1886
refl 1872
law 1888
subst 1885 1872 0 1887 1889
refl 1880
law 1891
subst 1883 0 1872 1890 1892
= 1 1881
add0 50
law 1895
subst 1894 1880 50 1896 1892
subst 1879 1880 1873 1893 1897
= 1877 61
add0 1
law 1900
refl 1871
law 1902
subst 1899 1870 1 1901 1903
subst 1878 50 1873 1898 1904
mp 1874 1875 1905
+ 17 6
* 82 1907
= 1908 1
* 17 9
s 18
* 82 1911
= 1912 1
+ 59 17
* 82 18
+ 1915 82
= 1916 1
+ 62 17
* 82 17
+ 1919 1828
+ 1920 82
= 1921 1
+ 61 17
+ 60 1923
+ 1828 82
+ 1919 1925
+ 1919 1
= 1926 1927
* 82 6
= 1 1929
mulS 17 1
law 1931
refl 1865
law 1933
subst 1930 1865 1923 1932 1934
refl 1924
law 1936
subst 1928 1923 1865 1935 1937
+ 1920 1
+ 1919 1830
= 1939 1940
* 81 82
+ 1942 5
+ 1943 1
+ 1942 8
= 1944 1945
all 1946
spec 23 60 109
spec 1947 61 1948
spec 1941 17 1949
subst 1922 1924 1866 1938 1950
= 1916 725
refl 1914
law 1953
subst 1952 59 62 109 1954
subst 1917 1918 1866 1951 1955
mulS 17 8
law 1957
subst 1913 1914 1866 1956 1958
= 1908 604
addS 5 1
law 1961
refl 1864
law 1963
subst 1960 1863 9 1962 1964
subst 1909 1910 1866 1959 1965
intro 1966
gen 1967
mp 1869 1906 1968
gen 1969
gen 1970
mp 66 1861 1971
intro 1972
* 5 1862
* 1862 5
= 1974 1975
imp 56 1976
all 1977
= 445 42
ind 56
= 1872 1
* 0 5
= 1 1982
spec 43 1 109
refl 42
law 1985
subst 1983 42 0 1984 1986
mul0 1
law 1988
subst 1981 0 42 1987 1989
mp 1979 1980 1990
* 17 6
= 1992 1
+ 50 5
+ 60 17
= 1995 1
+ 55 5
* 6 17
= 1 1998
spec 53 1 109
spec 52 5 2000
refl 1975
law 2002
subst 1999 1975 1997 2001 2003
+ 1 17
= 1995 2005
refl 1994
law 2007
subst 2006 50 55 109 2008
subst 1996 1997 1975 2004 2009
mulS 5 1
law 2011
subst 1993 1994 1975 2010 2012
intro 2013
gen 2014
mp 1978 1991 2015
gen 2016
mp 58 1973 2017
intro 2018
* 6 1862
+ 1974 1862
= 2020 2021
imp 52 2022
all 2023
* 1862 0
+ 445 0
= 2025 2026
ind 52
* 6 0
= 2029 1
= 0 1
+ 1872 0
= 1 2032
add0 445
law 2034
refl 2026
law 2036
subst 2033 2026 445 2035 2037
= 1 1872
refl 445
law 2040
subst 2039 445 0 1989 2041
subst 2031 445 2026 2038 2042
mul0 1862
law 2044
subst 2030 0 2026 2043 2045
mp 2027 2028 2046
s 17
* 2048 6
= 2049 1
+ 49 6
* 2048 5
+ 2052 2048
= 2053 1
+ 51 6
+ 60 5
+ 2056 2048
= 2057 1
+ 51 5
s 2059
+ 2056 17
s 2061
= 2062 1
+ 1994 1
s 2064
+ 1995 5
s 2066
= 2067 1
+ 1994 1862
+ 1995 6
+ 1 6
= 2070 2071
= 1 1992
refl 1974
law 2074
subst 2073 1974 1994 2012 2075
refl 2069
law 2077
subst 2072 1994 1974 2076 2078
= 1 2070
addS 1994 1
law 2081
subst 2080 2069 2065 2082 2078
subst 2068 2069 2021 2079 2083
= 2062 1862
+ 2056 1
+ 1882 5
= 2086 2087
+ 1919 5
+ 2089 1
+ 1927 5
= 2090 2091
all 2092
spec 29 50 109
spec 2093 1 2094
spec 2088 5 2095
refl 2060
law 2097
subst 2085 2059 2064 2096 2098
subst 2063 2065 2021 2084 2099
addS 51 5
law 2101
subst 2058 2060 2021 2100 2102
+ 1 2048
= 2053 2104
refl 2051
law 2106
subst 2105 49 51 109 2107
subst 2054 2055 2021 2103 2108
mulS 6 1
law 2110
subst 2050 2051 2021 2109 2111
intro 2112
gen 2113
mp 2024 2047 2114
gen 2115
mp 54 2019 2116
intro 2117
* 5 45
= 2119 1
+ 445 1
+ 1872 5
= 2122 1
spec 3 1 109
= 2122 13
refl 2121
law 2126
subst 2125 445 0 1989 2127
subst 2123 2 1 2124 2128
mulS 1 0
law 2130
subst 2120 2121 1 2129 2131
gen 2132
mp 48 2118 2133
intro 2134
* 0 1862
= 2136 0
imp 43 2137
all 2138
* 0 0
= 2140 0
ind 43
mul0 0
law 2143
mp 2141 2142 2144
* 0 6
= 2146 1
+ 42 0
+ 1982 0
= 2149 1
add0 42
law 2151
subst 2150 42 0 109 2152
mulS 0 1
law 2154
subst 2147 2148 0 2153 2155
intro 2156
gen 2157
mp 2139 2145 2158
mp 44 2135 2159
intro 2160
+ 17 1862
= 2162 1863
imp 2163 37
imp 38 2164
all 2165
= 1876 1870
= 5 1
imp 2167 2168
ind 38
= 17 1
+ 17 0
= 2172 1
subst 2173 1870 1 1901 109
= 1 2172
add0 5
law 2176
refl 1876
law 2178
subst 2175 1876 5 2177 2179
subst 2171 1876 1 2174 2180
intro 2181
mp 2169 2170 2182
s 25
= 2184 9
inj 25 8
law 2186
+ 82 5
s 2188
= 2189 1
+ 82 6
= 2191 1
subst 2192 1863 9 1962 109
= 1 2191
addS 17 1
law 2195
refl 2162
law 2197
subst 2194 2162 2184 2196 2198
subst 2190 2162 9 2193 2199
mp 2185 2187 2200
mp 36 109 2201
intro 2202
intro 2203
gen 2204
mp 2166 2183 2205
gen 2206
gen 2207
mp 41 2161 2208
intro 2209
+ 82 18
= 2211 1
+ 1815 5
= 2213 1
+ 5 17
+ 2215 1
+ 17 82
+ 2217 1
+ 17 308
= 2218 2219
+ 2188 1
+ 82 8
= 2221 2222
all 2223
spec 23 5 109
spec 2224 17 2225
spec 2220 1 2226
= 2213 13
spec 726 5 727
refl 19
law 2230
subst 2228 18 2215 2229 2231
subst 2214 2216 31 2227 2232
= 1 2213
+ 1815 1
+ 82 25
= 2235 2236
spec 949 5 950
spec 2237 1 2238
subst 2234 19 20 2239 2231
subst 2212 19 31 2233 2240
gen 2241
gen 2242
gen 2243
mp 35 2210 2244
intro 2245
+ 17 13
+ 2188 17
= 1 2248
spec 949 1 950
spec 2223 5 2250
refl 26
law 2252
subst 2249 26 2247 2251 2253
= 2211 308
= 25 2005
spec 15 5 109
spec 2256 1 2257
refl 20
law 2259
subst 2255 8 13 2258 2260
subst 2212 2247 26 2254 2261
subst 2214 20 26 2262 2239
gen 2263
gen 2264
gen 2265
mp 30 2246 2266
intro 2267
+ 18 1862
+ 17 1863
= 2269 2270
imp 21 2271
all 2272
+ 8 0
+ 5 1870
= 2274 2275
ind 21
+ 18 0
= 2278 1
= 18 25
= 1 1876
refl 1870
law 2282
subst 2281 1870 1 1901 2283
refl 8
law 2285
subst 2280 1 1870 2284 2286
add0 8
law 2288
subst 2279 8 2275 2287 2289
mp 2276 2277 2290
+ 1815 6
= 2292 1
s 19
s 2213
= 2295 1
s 20
s 2211
= 2298 1
+ 17 9
+ 82 1911
= 2301 308
= 1 1907
refl 1863
law 2304
subst 2303 1863 9 1962 2305
refl 2300
law 2307
subst 2302 9 1863 2306 2308
= 1 2301
addS 17 8
law 2311
subst 2310 2300 2297 2312 2308
subst 2299 2300 2270 2309 2313
= 2295 1862
refl 2294
law 2316
subst 2315 19 20 109 2317
subst 2296 2297 2270 2314 2318
addS 18 1
law 2320
subst 2293 2294 2270 2319 2321
intro 2322
gen 2323
mp 2273 2291 2324
gen 2325
gen 2326
mp 24 2268 2327
intro 2328
+ 1862 5
= 1863 2330
imp 14 2331
all 2332
= 1870 2
ind 14
= 1876 1
+ 0 5
= 1 2337
refl 2
law 2339
subst 2338 2 1 2124 2340
subst 2336 1 2 2341 1901
mp 2334 2335 2342
= 1907 1
= 1911 1
s 13
+ 6 17
= 1 2347
spec 11 1 109
spec 10 5 2349
refl 2330
law 2351
subst 2348 2330 2346 2350 2352
= 1911 1862
refl 9
law 2355
subst 2354 8 13 109 2356
subst 2345 2346 2330 2353 2357
subst 2344 9 2330 2358 1962
intro 2359
gen 2360
mp 2333 2343 2361
gen 2362
mp 16 2329 2363
intro 2364
+ 6 1862
s 1863
= 2366 2367
imp 10 2368
all 2369
+ 1862 0
s 1870
= 2371 2372
ind 10
+ 6 0
= 2375 1
= 6 1862
refl 1862
law 2378
subst 2377 1 1870 2284 2379
add0 1862
law 2381
subst 2376 1862 2372 2380 2382
mp 2373 2374 2383
+ 2048 6
= 2385 1
s 7
+ 2048 5
s 2388
= 2389 1
s 9
s 1911
= 2392 1862
refl 2391
law 2394
subst 2393 9 1863 2306 2395
= 2389 1862
refl 2387
law 2398
subst 2397 7 9 109 2399
subst 2390 2391 2367 2396 2400
addS 6 1
law 2402
subst 2386 2387 2367 2401 2403
intro 2404
gen 2405
mp 2370 2384 2406
gen 2407
mp 12 2365 2408
intro 2409
+ 0 1862
= 2411 1862
imp 3 2412
all 2413
+ 0 0
= 2415 0
ind 3
add0 0
law 2418
mp 2416 2417 2419
+ 0 6
= 2421 1
s 2
s 2337
= 2424 1862
refl 2423
law 2426
subst 2425 2 1 109 2427
addS 0 1
law 2429
subst 2422 2423 1862 2428 2430
intro 2431
gen 2432
mp 2414 2420 2433
mp 4 2410 2434"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n0 * n6) + (n1 * n7)))) = (n3 + (n4 + ((n1 * n6) + (n0 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n0 * n6) + (n1 * n7)))) = (n3 + (n4 + ((n1 * n6) + (n0 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n0 * n6) + (n1 * n7)))) = (n3 + (n4 + ((n1 * n6) + (n0 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n0 * n6) + (n1 * n7)))) = (n3 + (n4 + ((n1 * n6) + (n0 * n7))))))))))))))) :=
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
