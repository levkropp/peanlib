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
z
v n1
* 2 3
v n0
* 2 5
+ 4 6
+ 1 7
+ 0 8
v n4
v n3
+ 11 7
+ 10 12
= 9 13
bot
imp 14 15
all 16
imp 17 15
imp 18 15
all 19
imp 20 15
+ 11 5
+ 1 3
= 22 23
imp 21 24
imp 24 21
imp 26 15
imp 25 27
imp 28 15
all 29
all 30
all 31
all 32"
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
v n3
+ 73 1
= 74 18
v n5
* 0 5
+ 77 42
+ 17 78
+ 76 79
v n4
+ 73 78
+ 81 82
= 80 83
bot
imp 84 85
all 86
imp 87 85
imp 88 85
all 89
imp 90 85
imp 75 91
imp 91 75
hyp
+ 81 5
+ 73 17
= 95 96
+ 76 17
+ 81 73
= 98 99
* 80 45
* 83 0
+ 101 102
* 83 45
* 80 0
+ 104 105
= 103 106
+ 98 106
+ 99 106
= 108 109
v n6
+ 111 73
+ 112 1
+ 76 81
+ 114 1
= 113 115
= 112 114
imp 116 117
v n7
+ 119 81
+ 120 1
= 121 8
= 120 5
imp 122 123
all 124
spec 40 98 94
spec 125 99 126
spec 118 106 127
mp 110 128 94
intro 129
* 0 17
+ 131 77
+ 81 132
+ 76 133
* 134 45
+ 73 132
+ 111 136
* 137 0
+ 135 138
+ 112 139
= 140 1
+ 99 103
+ 114 139
= 115 143
* 137 45
* 134 0
+ 145 146
= 1 147
refl 103
law 149
subst 148 103 106 94 150
refl 109
law 152
subst 144 106 103 151 153
+ 81 76
+ 73 155
+ 17 156
+ 114 147
= 1 158
= 158 1
+ 73 81
+ 17 76
+ 161 162
+ 73 111
+ 155 164
= 165 1
+ 17 155
+ 73 167
+ 81 74
+ 81 1
+ 73 170
= 169 171
+ 76 8
+ 76 1
+ 5 174
= 173 175
all 176
spec 34 73 94
spec 177 17 178
spec 172 155 179
+ 81 162
+ 73 181
+ 76 164
+ 81 183
= 184 170
+ 76 74
+ 73 174
= 186 187
+ 111 8
+ 111 1
+ 5 190
= 189 191
all 192
spec 34 81 94
spec 193 17 194
spec 188 76 195
refl 182
law 197
subst 185 181 167 196 198
+ 155 1
+ 81 174
= 200 201
+ 76 5
+ 203 1
= 204 173
all 205
spec 23 73 94
spec 206 81 207
spec 202 162 208
subst 166 182 168 199 209
subst 166 168 157 180 210
+ 161 103
+ 155 147
= 213 200
= 147 1
+ 162 0
add0 162
law 217
+ 162 102
+ 164 146
+ 164 1
= 220 221
= 146 1
* 161 0
mul0 161
law 225
* 1 0
= 146 227
= 134 1
+ 1 76
= 174 230
spec 15 81 94
spec 231 73 232
= 134 174
= 133 1
+ 73 0
add0 73
law 237
= 133 170
= 132 1
+ 0 0
add0 0
law 242
+ 0 42
+ 0 77
= 245 2
spec 43 1 94
refl 244
law 248
subst 246 42 0 247 249
+ 1 77
= 132 251
spec 43 5 94
refl 78
law 254
subst 252 77 0 253 255
subst 240 244 241 250 256
subst 240 241 0 243 257
refl 82
law 259
subst 239 78 0 258 260
subst 235 236 73 238 261
refl 83
law 263
subst 234 82 73 262 264
subst 229 99 161 233 265
refl 102
law 267
subst 228 83 161 266 268
subst 223 224 0 226 269
refl 219
law 271
subst 222 102 0 270 272
+ 1 146
= 147 274
= 145 1
* 162 45
* 164 45
= 278 1
* 17 45
* 76 45
+ 280 281
* 73 45
* 111 45
+ 283 284
= 285 1
+ 17 281
+ 73 284
= 288 74
spec 47 76 94
refl 287
law 291
subst 289 281 76 290 292
+ 1 284
= 285 294
spec 47 17 94
refl 282
law 297
subst 295 280 17 296 298
subst 286 287 162 293 299
* 164 1
* 73 1
* 111 1
+ 302 303
= 301 304
* 95 1
* 81 1
+ 307 50
= 306 308
all 309
spec 71 17 94
spec 310 76 311
spec 305 45 312
subst 279 282 162 300 313
= 145 46
= 137 1
+ 1 111
= 190 317
spec 15 76 94
spec 318 17 319
= 137 190
= 136 1
+ 17 0
add0 17
law 324
= 136 74
refl 79
law 327
subst 326 78 0 258 328
subst 322 323 17 325 329
refl 80
law 331
subst 321 79 17 330 332
subst 316 98 162 320 333
refl 101
law 335
subst 315 80 162 334 336
subst 276 277 162 314 337
subst 275 101 162 338 150
subst 215 219 216 273 339
subst 215 216 162 218 340
refl 212
law 342
subst 214 103 162 341 343
+ 1 147
= 158 345
refl 142
law 347
subst 346 99 161 233 348
subst 160 212 163 344 349
subst 160 163 157 211 350
subst 159 142 157 351 348
+ 162 161
+ 164 155
= 354 1
+ 76 161
+ 17 356
+ 111 155
+ 73 358
= 359 74
= 358 1
+ 73 114
+ 111 76
+ 81 363
= 364 170
spec 318 81 319
refl 362
law 367
subst 365 114 155 366 368
+ 111 170
+ 81 190
= 370 371
+ 119 8
+ 119 1
+ 5 374
= 373 375
all 376
spec 34 76 94
spec 377 73 378
spec 372 81 379
subst 361 362 156 369 380
refl 357
law 382
subst 360 356 156 381 383
+ 73 190
= 221 385
+ 95 1
+ 81 8
= 387 388
all 389
spec 23 17 94
spec 390 76 391
spec 386 161 392
subst 355 357 157 384 393
+ 162 106
+ 164 139
= 396 221
= 139 1
+ 161 0
add0 161
law 400
+ 161 105
+ 155 138
= 403 200
= 138 1
* 162 0
mul0 162
law 407
= 138 227
refl 105
law 410
subst 409 80 162 334 411
subst 405 406 0 408 412
refl 402
law 414
subst 404 105 0 413 415
+ 1 138
= 139 417
= 135 1
* 161 45
* 155 45
= 421 1
* 81 45
+ 283 423
+ 423 281
= 425 1
+ 73 423
+ 81 281
= 428 170
spec 47 81 94
refl 427
law 431
subst 429 423 81 430 432
+ 1 281
= 425 434
spec 47 73 94
refl 424
law 437
subst 435 283 73 436 438
subst 426 427 161 433 439
* 155 1
* 76 1
+ 307 442
= 441 443
* 203 1
+ 442 50
= 445 446
all 447
spec 71 73 94
spec 448 81 449
spec 444 45 450
subst 422 424 161 440 451
= 135 46
refl 104
law 454
subst 453 83 161 266 455
subst 419 420 161 452 456
refl 106
law 458
subst 418 104 161 457 459
subst 398 402 399 416 460
subst 398 399 161 401 461
refl 395
law 463
subst 397 106 161 462 464
+ 1 139
= 140 466
refl 108
law 468
subst 467 98 162 320 469
subst 141 395 353 465 470
subst 141 353 157 394 471
subst 141 157 142 352 472
subst 141 142 109 154 473
mp 110 130 474
intro 475
+ 46 146
+ 135 227
= 477 478
= 1 137
subst 480 80 83 94 332
+ 104 102
refl 482
law 483
subst 479 83 80 481 484
mp 107 476 485
mp 100 94 486
intro 487
gen 488
mp 87 94 489
intro 490
dne 491
mp 97 94 492
intro 493
gen 494
mp 90 94 495
intro 496
dne 497
intro 498
mp 93 94 499
* 0 0
+ 501 42
+ 5 502
+ 81 503
+ 17 502
+ 73 505
= 504 506
imp 507 85
all 508
imp 509 85
spec 89 0 94
+ 501 501
+ 1 512
+ 73 513
+ 5 512
+ 17 515
= 514 516
spec 508 0 94
* 74 45
* 18 0
+ 519 520
* 18 45
* 74 0
+ 522 523
= 521 524
+ 514 524
+ 516 524
= 526 527
+ 81 515
+ 529 1
+ 17 512
+ 73 531
+ 532 1
= 530 533
= 529 532
imp 534 535
+ 76 531
+ 537 1
= 538 8
= 537 5
imp 539 540
all 541
spec 40 514 94
spec 542 516 543
spec 536 524 544
mp 528 545 94
intro 546
* 96 45
* 95 0
+ 548 549
+ 529 550
= 551 1
+ 516 521
+ 532 550
= 533 554
* 95 45
* 96 0
+ 556 557
= 1 558
refl 521
law 560
subst 559 521 524 94 561
refl 527
law 563
subst 555 524 521 562 564
+ 17 73
+ 5 566
+ 1 567
+ 532 558
= 1 569
= 569 1
+ 5 17
+ 1 73
+ 572 573
+ 5 81
+ 566 575
= 576 1
+ 1 566
+ 5 578
+ 73 8
+ 5 74
= 580 581
all 582
spec 34 5 94
spec 583 1 584
spec 32 566 585
+ 17 573
+ 5 587
+ 73 575
+ 17 589
= 590 25
+ 5 170
= 388 592
all 593
spec 34 17 94
spec 594 1 595
spec 582 73 596
refl 588
law 598
subst 591 587 578 597 599
+ 566 1
+ 17 74
= 601 602
+ 73 5
+ 604 1
= 605 580
all 606
spec 23 5 94
spec 607 17 608
spec 603 573 609
subst 577 588 579 600 610
subst 577 579 568 586 611
+ 572 521
+ 566 558
= 614 601
= 558 1
+ 573 0
add0 573
law 618
+ 573 520
+ 575 557
+ 575 1
= 621 622
= 557 1
* 572 0
mul0 572
law 626
= 557 227
= 74 573
spec 15 17 94
spec 629 5 630
refl 520
law 632
subst 628 18 572 631 633
subst 624 625 0 627 634
refl 620
law 636
subst 623 520 0 635 637
+ 1 557
= 558 639
= 556 1
* 573 45
* 575 45
= 643 1
+ 46 283
* 5 45
+ 646 423
= 647 1
+ 1 283
+ 5 423
= 650 8
refl 649
law 652
subst 651 283 73 436 653
+ 1 423
= 647 655
spec 47 1 94
refl 645
law 658
subst 656 46 1 657 659
subst 648 649 573 654 660
* 575 1
+ 50 307
= 662 663
spec 71 1 94
spec 70 73 665
spec 664 45 666
subst 644 645 573 661 667
= 556 46
+ 1 81
= 170 670
spec 15 73 94
spec 671 1 672
refl 519
law 674
subst 669 74 573 673 675
subst 641 642 573 668 676
subst 640 519 573 677 561
subst 616 620 617 638 678
subst 616 617 573 619 679
refl 613
law 681
subst 615 521 573 680 682
+ 1 558
= 569 684
= 532 1
= 532 74
= 531 1
+ 5 0
add0 5
law 690
= 531 25
= 512 1
+ 0 501
= 694 2
mul0 0
law 696
refl 694
law 698
subst 695 501 0 697 699
+ 1 501
= 512 701
refl 512
law 703
subst 702 501 0 697 704
subst 693 694 241 700 705
subst 693 241 0 243 706
refl 515
law 708
subst 692 512 0 707 709
subst 688 689 5 691 710
refl 516
law 712
subst 687 515 5 711 713
subst 686 18 572 631 714
refl 553
law 716
subst 685 516 572 715 717
subst 571 613 574 683 718
subst 571 574 568 612 719
subst 570 553 568 720 717
+ 573 572
+ 575 566
= 723 1
+ 73 572
+ 1 725
+ 81 566
+ 5 727
= 728 8
= 727 1
+ 5 96
+ 17 99
= 732 25
spec 671 17 672
refl 731
law 735
subst 733 96 566 734 736
+ 81 25
+ 17 170
= 738 739
spec 177 5 178
spec 740 17 741
subst 730 731 567 737 742
refl 726
law 744
subst 729 725 567 743 745
= 622 592
spec 23 1 94
spec 22 73 748
spec 747 572 749
subst 724 726 568 746 750
+ 573 524
+ 575 550
= 753 622
= 550 1
+ 572 0
add0 572
law 757
+ 572 523
+ 566 549
= 760 601
= 549 1
* 573 0
mul0 573
law 764
= 549 227
refl 523
law 767
subst 766 74 573 673 768
subst 762 763 0 765 769
refl 759
law 771
subst 761 523 0 770 772
+ 1 549
= 550 774
= 548 1
* 572 45
* 566 45
= 778 1
+ 646 280
+ 280 283
= 781 1
+ 5 280
+ 17 283
= 784 25
refl 783
law 786
subst 785 280 17 296 787
= 781 649
spec 47 5 94
refl 780
law 791
subst 789 646 5 790 792
subst 782 783 572 788 793
* 566 1
+ 61 302
= 795 796
* 604 1
+ 302 50
= 798 799
all 800
spec 71 5 94
spec 801 17 802
spec 797 45 803
subst 779 780 572 794 804
= 548 46
refl 522
law 807
subst 806 18 572 631 808
subst 776 777 572 805 809
refl 524
law 811
subst 775 522 572 810 812
subst 755 759 756 773 813
subst 755 756 572 758 814
refl 752
law 816
subst 754 524 572 815 817
+ 1 550
= 551 819
= 529 1
= 529 170
= 515 1
+ 1 0
add0 1
law 825
= 515 8
refl 513
law 828
subst 827 512 0 707 829
subst 823 824 1 826 830
refl 514
law 832
subst 822 513 1 831 833
subst 821 74 573 673 834
refl 526
law 836
subst 820 514 573 835 837
subst 552 752 722 818 838
subst 552 722 568 751 839
subst 552 568 553 721 840
subst 552 553 527 565 841
mp 528 547 842
intro 843
+ 46 557
+ 548 227
= 845 846
= 1 95
refl 74
law 849
subst 848 74 18 94 850
+ 522 520
refl 852
law 853
subst 847 18 74 851 854
mp 525 844 855
mp 517 518 856
intro 857
mp 510 511 858
intro 859
intro 860
mp 92 500 861
intro 862
gen 863
gen 864
gen 865
gen 866
intro 867
* 96 5
= 869 1
* 1 18
* 5 96
= 872 1
* 1 17
+ 874 55
* 5 73
* 5 17
+ 876 877
= 878 1
+ 61 55
* 73 5
+ 881 877
+ 881 1
= 882 883
spec 57 1 94
spec 56 5 885
refl 880
law 887
subst 884 55 50 886 888
+ 1 877
= 878 890
spec 56 17 885
refl 875
law 893
subst 891 874 61 892 894
subst 879 880 68 889 895
* 5 74
+ 876 50
= 897 898
spec 65 1 94
spec 64 17 900
spec 899 5 901
subst 873 875 68 896 902
* 96 1
* 1 96
= 904 905
spec 57 18 94
spec 906 1 907
subst 870 871 68 903 908
gen 909
gen 910
gen 911
mp 72 868 912
intro 913
s 1
+ 5 915
* 17 916
* 17 915
+ 60 918
= 917 919
imp 63 920
all 921
* 5 824
* 5 0
+ 50 924
= 923 925
ind 63
* 17 689
= 928 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 932 933
* 17 0
= 1 935
mul0 5
law 937
refl 924
law 939
subst 936 924 0 938 940
refl 931
law 942
subst 934 0 924 941 943
= 1 932
add0 50
law 946
subst 945 931 50 947 943
subst 930 931 925 944 948
= 928 61
refl 923
law 951
subst 950 824 1 826 952
subst 929 50 925 949 953
mp 926 927 954
+ 17 6
* 73 956
= 957 1
* 17 9
s 18
* 73 960
= 961 1
+ 59 17
* 73 18
+ 964 73
= 965 1
+ 62 17
* 73 17
+ 968 881
+ 969 73
= 970 1
+ 61 17
+ 60 972
+ 881 73
+ 968 974
+ 968 1
= 975 976
* 73 6
= 1 978
mulS 17 1
law 980
refl 918
law 982
subst 979 918 972 981 983
refl 973
law 985
subst 977 972 918 984 986
+ 969 1
+ 968 883
= 988 989
* 81 73
+ 991 5
+ 992 1
+ 991 8
= 993 994
all 995
spec 23 60 94
spec 996 61 997
spec 990 17 998
subst 971 973 919 987 999
= 965 573
refl 963
law 1002
subst 1001 59 62 94 1003
subst 966 967 919 1000 1004
mulS 17 8
law 1006
subst 962 963 919 1005 1007
= 957 302
addS 5 1
law 1010
refl 917
law 1012
subst 1009 916 9 1011 1013
subst 958 959 919 1008 1014
intro 1015
gen 1016
mp 922 955 1017
gen 1018
gen 1019
mp 66 914 1020
intro 1021
* 5 915
* 915 5
= 1023 1024
imp 56 1025
all 1026
= 227 42
ind 56
= 924 1
= 1 77
refl 42
law 1032
subst 1031 42 0 247 1033
mul0 1
law 1035
subst 1030 0 42 1034 1036
mp 1028 1029 1037
* 17 6
= 1039 1
+ 50 5
+ 60 17
= 1042 1
+ 55 5
* 6 17
= 1 1045
spec 53 1 94
spec 52 5 1047
refl 1024
law 1049
subst 1046 1024 1044 1048 1050
+ 1 17
= 1042 1052
refl 1041
law 1054
subst 1053 50 55 94 1055
subst 1043 1044 1024 1051 1056
mulS 5 1
law 1058
subst 1040 1041 1024 1057 1059
intro 1060
gen 1061
mp 1027 1038 1062
gen 1063
mp 58 1022 1064
intro 1065
* 6 915
+ 1023 915
= 1067 1068
imp 52 1069
all 1070
* 915 0
+ 227 0
= 1072 1073
ind 52
* 6 0
= 1076 1
= 0 1
+ 924 0
= 1 1079
add0 227
law 1081
refl 1073
law 1083
subst 1080 1073 227 1082 1084
= 1 924
refl 227
law 1087
subst 1086 227 0 1036 1088
subst 1078 227 1073 1085 1089
mul0 915
law 1091
subst 1077 0 1073 1090 1092
mp 1074 1075 1093
s 17
* 1095 6
= 1096 1
+ 49 6
* 1095 5
+ 1099 1095
= 1100 1
+ 51 6
+ 60 5
+ 1103 1095
= 1104 1
+ 51 5
s 1106
+ 1103 17
s 1108
= 1109 1
+ 1041 1
s 1111
+ 1042 5
s 1113
= 1114 1
+ 1041 915
+ 1042 6
+ 1 6
= 1117 1118
= 1 1039
refl 1023
law 1121
subst 1120 1023 1041 1059 1122
refl 1116
law 1124
subst 1119 1041 1023 1123 1125
= 1 1117
addS 1041 1
law 1128
subst 1127 1116 1112 1129 1125
subst 1115 1116 1068 1126 1130
= 1109 915
+ 1103 1
+ 933 5
= 1133 1134
+ 968 5
+ 1136 1
+ 976 5
= 1137 1138
all 1139
spec 29 50 94
spec 1140 1 1141
spec 1135 5 1142
refl 1107
law 1144
subst 1132 1106 1111 1143 1145
subst 1110 1112 1068 1131 1146
addS 51 5
law 1148
subst 1105 1107 1068 1147 1149
+ 1 1095
= 1100 1151
refl 1098
law 1153
subst 1152 49 51 94 1154
subst 1101 1102 1068 1150 1155
mulS 6 1
law 1157
subst 1097 1098 1068 1156 1158
intro 1159
gen 1160
mp 1071 1094 1161
gen 1162
mp 54 1066 1163
intro 1164
= 646 1
+ 227 1
+ 924 5
= 1168 1
spec 3 1 94
= 1168 13
refl 1167
law 1172
subst 1171 227 0 1036 1173
subst 1169 2 1 1170 1174
mulS 1 0
law 1176
subst 1166 1167 1 1175 1177
gen 1178
mp 48 1165 1179
intro 1180
* 0 915
= 1182 0
imp 43 1183
all 1184
= 501 0
ind 43
mp 1186 1187 697
* 0 6
= 1189 1
+ 42 0
+ 77 0
= 1192 1
add0 42
law 1194
subst 1193 42 0 94 1195
mulS 0 1
law 1197
subst 1190 1191 0 1196 1198
intro 1199
gen 1200
mp 1185 1188 1201
mp 44 1181 1202
intro 1203
+ 17 915
= 1205 916
imp 1206 37
imp 38 1207
all 1208
= 689 824
= 5 1
imp 1210 1211
ind 38
= 17 1
= 323 1
subst 1215 824 1 826 94
= 1 323
refl 689
law 1218
subst 1217 689 5 691 1219
subst 1214 689 1 1216 1220
intro 1221
mp 1212 1213 1222
s 25
= 1224 9
inj 25 8
law 1226
s 604
= 1228 1
+ 73 6
= 1230 1
subst 1231 916 9 1011 94
= 1 1230
addS 17 1
law 1234
refl 1205
law 1236
subst 1233 1205 1224 1235 1237
subst 1229 1205 9 1232 1238
mp 1225 1227 1239
mp 36 94 1240
intro 1241
intro 1242
gen 1243
mp 1209 1223 1244
gen 1245
gen 1246
mp 41 1204 1247
intro 1248
+ 73 18
= 1250 1
+ 96 5
= 1252 1
+ 572 1
spec 603 1 609
= 1252 13
refl 19
law 1257
subst 1256 18 572 631 1258
subst 1253 1254 31 1255 1259
= 1 1252
+ 96 1
+ 73 25
= 1262 1263
spec 390 5 391
spec 1264 1 1265
subst 1261 19 20 1266 1258
subst 1251 19 31 1260 1267
gen 1268
gen 1269
gen 1270
mp 35 1249 1271
intro 1272
+ 17 13
+ 604 17
= 1 1275
spec 390 1 391
spec 606 5 1277
refl 26
law 1279
subst 1276 26 1274 1278 1280
= 1250 74
= 25 1052
spec 15 5 94
spec 1283 1 1284
refl 20
law 1286
subst 1282 8 13 1285 1287
subst 1251 1274 26 1281 1288
subst 1253 20 26 1289 1266
gen 1290
gen 1291
gen 1292
mp 30 1273 1293
intro 1294
+ 18 915
+ 17 916
= 1296 1297
imp 21 1298
all 1299
+ 8 0
+ 5 824
= 1301 1302
ind 21
+ 18 0
= 1305 1
= 18 25
= 1 689
refl 824
law 1309
subst 1308 824 1 826 1310
refl 8
law 1312
subst 1307 1 824 1311 1313
add0 8
law 1315
subst 1306 8 1302 1314 1316
mp 1303 1304 1317
+ 96 6
= 1319 1
s 19
s 1252
= 1322 1
s 20
s 1250
= 1325 1
+ 17 9
+ 73 960
= 1328 74
= 1 956
refl 916
law 1331
subst 1330 916 9 1011 1332
refl 1327
law 1334
subst 1329 9 916 1333 1335
= 1 1328
addS 17 8
law 1338
subst 1337 1327 1324 1339 1335
subst 1326 1327 1297 1336 1340
= 1322 915
refl 1321
law 1343
subst 1342 19 20 94 1344
subst 1323 1324 1297 1341 1345
addS 18 1
law 1347
subst 1320 1321 1297 1346 1348
intro 1349
gen 1350
mp 1300 1318 1351
gen 1352
gen 1353
mp 24 1295 1354
intro 1355
+ 915 5
= 916 1357
imp 14 1358
all 1359
= 824 2
ind 14
= 689 1
+ 0 5
= 1 1364
refl 2
law 1366
subst 1365 2 1 1170 1367
subst 1363 1 2 1368 826
mp 1361 1362 1369
= 956 1
= 960 1
s 13
+ 6 17
= 1 1374
spec 11 1 94
spec 10 5 1376
refl 1357
law 1378
subst 1375 1357 1373 1377 1379
= 960 915
refl 9
law 1382
subst 1381 8 13 94 1383
subst 1372 1373 1357 1380 1384
subst 1371 9 1357 1385 1011
intro 1386
gen 1387
mp 1360 1370 1388
gen 1389
mp 16 1356 1390
intro 1391
+ 6 915
s 916
= 1393 1394
imp 10 1395
all 1396
+ 915 0
s 824
= 1398 1399
ind 10
+ 6 0
= 1402 1
= 6 915
refl 915
law 1405
subst 1404 1 824 1311 1406
add0 915
law 1408
subst 1403 915 1399 1407 1409
mp 1400 1401 1410
+ 1095 6
= 1412 1
s 7
+ 1095 5
s 1415
= 1416 1
s 9
s 960
= 1419 915
refl 1418
law 1421
subst 1420 9 916 1333 1422
= 1416 915
refl 1414
law 1425
subst 1424 7 9 94 1426
subst 1417 1418 1394 1423 1427
addS 6 1
law 1429
subst 1413 1414 1394 1428 1430
intro 1431
gen 1432
mp 1397 1411 1433
gen 1434
mp 12 1392 1435
intro 1436
+ 0 915
= 1438 915
imp 3 1439
all 1440
= 241 0
ind 3
mp 1442 1443 243
+ 0 6
= 1445 1
s 2
s 1364
= 1448 915
refl 1447
law 1450
subst 1449 2 1 94 1451
addS 0 1
law 1453
subst 1446 1447 915 1452 1454
intro 1455
gen 1456
mp 1441 1444 1457
mp 4 1437 1458"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n3 + ((0 * n4) + (0 * n5)))) = (n1 + (n2 + ((0 * n4) + (0 * n5))))) → False)) → False) → False)) → False) → ((n0 + n3) = (n1 + n2))) → ((((n0 + n3) = (n1 + n2)) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n3 + ((0 * n4) + (0 * n5)))) = (n1 + (n2 + ((0 * n4) + (0 * n5))))) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n3 + ((0 * n4) + (0 * n5)))) = (n1 + (n2 + ((0 * n4) + (0 * n5))))))) → ((n0 + n3) = (n1 + n2))) ∧ (((n0 + n3) = (n1 + n2)) → (∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n3 + ((0 * n4) + (0 * n5)))) = (n1 + (n2 + ((0 * n4) + (0 * n5))))))))))))) :=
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
