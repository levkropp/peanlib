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
  peanis_table% "v n7
v n4
v n8
v n1
* 2 3
v n9
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n6
v n5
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
v n3
+ 0 26
v n2
+ 1 28
+ 29 8
+ 27 30
+ 11 28
+ 12 26
+ 33 15
+ 32 34
= 31 35
imp 36 19
all 37
imp 38 19
imp 39 19
all 40
imp 41 19
imp 25 42
all 43
all 44
all 45
all 46
all 47
all 48
all 49
all 50"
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
v n7
v n4
v n8
* 75 5
v n9
* 77 1
+ 76 78
+ 74 79
+ 73 80
v n6
v n5
* 77 5
* 75 1
+ 84 85
+ 83 86
+ 82 87
= 81 88
bot
imp 89 90
all 91
imp 92 90
imp 93 90
all 94
hyp
+ 75 74
v n3
+ 83 98
v n10
* 100 1
+ 84 101
+ 99 102
+ 97 103
+ 73 98
+ 82 74
* 100 5
+ 107 78
+ 106 108
+ 105 109
= 104 110
imp 111 90
all 112
imp 113 90
imp 114 90
all 115
imp 116 90
+ 77 83
v n11
* 119 1
+ 107 120
+ 106 121
+ 118 122
+ 73 83
* 119 5
+ 125 101
+ 124 126
+ 97 127
= 123 128
imp 129 90
all 130
imp 131 90
imp 132 90
all 133
imp 134 90
* 77 17
+ 136 101
+ 99 137
+ 97 138
* 100 17
+ 140 78
+ 106 141
+ 105 142
= 139 143
imp 144 90
all 145
imp 146 90
spec 133 5 96
+ 74 17
+ 149 79
+ 105 150
+ 82 17
+ 99 86
+ 152 153
= 151 154
spec 145 1 96
* 81 45
* 88 0
+ 157 158
* 88 45
* 81 0
+ 160 161
= 159 162
+ 151 162
+ 154 162
= 164 165
+ 136 107
+ 99 167
+ 97 168
+ 169 1
+ 140 84
+ 106 171
+ 105 172
+ 173 1
= 170 174
= 169 173
imp 175 176
* 100 98
* 119 17
+ 178 179
+ 106 180
+ 118 181
+ 182 1
= 183 8
= 182 5
imp 184 185
all 186
spec 40 151 96
spec 187 154 188
spec 177 162 189
mp 166 190 96
intro 191
+ 82 171
+ 73 193
* 194 45
+ 83 167
+ 75 196
* 197 0
+ 195 198
+ 169 199
= 200 1
+ 154 159
+ 173 199
= 174 203
* 197 45
* 194 0
+ 205 206
= 1 207
refl 159
law 209
subst 208 159 162 96 210
refl 165
law 212
subst 204 162 159 211 213
* 1 75
* 1 77
* 5 75
* 5 77
+ 82 73
+ 83 219
+ 74 220
+ 98 221
+ 17 222
+ 218 223
+ 217 224
+ 216 225
+ 215 226
+ 173 207
= 1 228
= 228 1
+ 83 82
+ 98 231
+ 17 232
+ 218 233
+ 215 234
+ 74 73
+ 217 236
+ 216 237
+ 235 238
* 17 100
+ 74 219
+ 98 241
+ 240 242
+ 218 243
* 5 100
* 17 77
+ 83 75
+ 246 247
+ 245 248
+ 244 249
= 250 1
+ 234 238
+ 215 252
+ 243 249
+ 218 254
+ 218 1
= 255 256
= 254 1
+ 217 223
+ 216 259
+ 218 260
+ 73 75
+ 82 262
+ 83 263
+ 74 264
+ 98 265
+ 246 266
+ 245 267
+ 240 268
= 269 1
+ 218 259
+ 216 271
+ 240 267
+ 245 273
+ 245 1
= 274 275
+ 246 1
+ 240 277
+ 240 1
+ 246 279
= 278 280
* 98 119
+ 282 8
+ 282 1
+ 5 284
= 283 285
all 286
spec 34 218 96
spec 287 217 288
spec 281 223 289
refl 272
law 291
subst 276 271 225 290 292
+ 240 275
+ 245 279
= 294 295
spec 287 216 288
spec 296 259 297
subst 270 272 226 293 298
+ 233 238
+ 218 300
+ 242 249
+ 240 302
= 303 279
= 302 1
+ 217 222
+ 216 306
+ 17 307
+ 246 265
+ 245 309
+ 98 310
= 311 1
+ 17 306
+ 216 313
+ 98 309
+ 245 315
= 316 275
+ 98 277
+ 98 1
+ 246 319
= 318 320
+ 74 8
+ 74 1
+ 5 323
= 322 324
all 325
spec 34 17 96
spec 326 217 327
spec 321 222 328
refl 314
law 330
subst 317 313 259 329 331
+ 98 275
+ 245 319
= 333 334
spec 326 216 327
spec 335 306 336
subst 312 314 260 332 337
+ 232 238
+ 17 339
+ 241 249
+ 98 341
= 342 319
= 341 1
+ 217 221
+ 216 345
+ 98 346
+ 246 264
+ 245 348
+ 74 349
= 350 1
+ 98 345
+ 216 352
+ 74 348
+ 245 354
= 355 275
+ 74 277
+ 246 323
= 357 358
+ 83 8
+ 83 1
+ 5 361
= 360 362
all 363
spec 34 98 96
spec 364 217 365
spec 359 221 366
refl 353
law 368
subst 356 352 306 367 369
+ 74 275
+ 245 323
= 371 372
spec 364 216 365
spec 373 345 374
subst 351 353 307 370 375
+ 231 238
+ 98 377
+ 219 249
+ 74 379
= 380 323
= 379 1
+ 217 241
+ 216 383
+ 83 384
+ 83 262
+ 246 386
+ 245 387
+ 82 388
= 389 1
+ 83 383
+ 216 391
+ 82 387
+ 245 393
= 394 275
= 393 1
+ 83 241
+ 217 397
+ 82 386
+ 246 399
= 400 277
+ 82 361
+ 82 1
+ 83 403
= 402 404
+ 73 8
+ 73 1
+ 5 407
= 406 408
all 409
spec 34 83 96
spec 410 74 411
spec 405 219 412
refl 398
law 414
subst 401 397 221 413 415
+ 82 277
+ 246 403
= 417 418
spec 410 217 411
spec 419 241 420
subst 396 398 345 416 421
refl 392
law 423
subst 395 391 345 422 424
+ 82 275
+ 245 403
= 426 427
spec 410 216 411
spec 428 383 429
subst 390 392 346 425 430
+ 82 238
+ 83 432
+ 73 249
+ 82 434
= 435 403
= 434 1
+ 82 237
+ 216 438
+ 73 248
+ 245 440
= 441 275
= 440 1
+ 82 236
+ 217 444
+ 73 247
+ 246 446
= 447 277
+ 73 361
+ 83 407
= 449 450
+ 75 8
+ 75 1
+ 5 453
= 452 454
all 455
spec 34 82 96
spec 456 74 457
spec 451 73 458
refl 445
law 460
subst 448 444 241 459 461
+ 73 277
+ 246 407
= 463 464
spec 456 217 457
spec 465 236 466
subst 443 445 383 462 467
refl 439
law 469
subst 442 438 383 468 470
+ 73 275
+ 245 407
= 472 473
spec 456 216 457
spec 474 237 475
subst 437 439 384 471 476
refl 433
law 478
subst 436 432 384 477 479
+ 219 1
+ 82 407
= 481 482
+ 73 5
+ 484 1
= 485 406
all 486
spec 23 83 96
spec 487 82 488
spec 483 238 489
subst 382 433 385 480 490
subst 382 385 346 431 491
refl 378
law 493
subst 381 377 346 492 494
+ 241 1
+ 74 481
= 496 497
+ 83 5
+ 499 1
= 500 360
all 501
spec 23 98 96
spec 502 231 503
spec 498 238 504
subst 344 378 347 495 505
subst 344 347 307 376 506
refl 340
law 508
subst 343 339 307 507 509
+ 242 1
+ 98 496
= 511 512
+ 74 5
+ 514 1
= 515 322
all 516
spec 23 17 96
spec 517 232 518
spec 513 238 519
subst 305 340 308 510 520
subst 305 308 260 338 521
refl 301
law 523
subst 304 300 260 522 524
+ 243 1
+ 240 511
= 526 527
+ 282 5
+ 529 1
= 530 283
all 531
spec 23 218 96
spec 532 233 533
spec 528 238 534
subst 258 301 261 525 535
subst 258 261 226 299 536
refl 253
law 538
subst 257 252 226 537 539
+ 244 1
+ 218 526
= 541 542
+ 240 5
+ 544 1
+ 240 8
= 545 546
all 547
spec 23 215 96
spec 548 234 549
spec 543 238 550
subst 251 253 227 540 551
+ 235 159
+ 244 207
= 554 541
= 207 1
+ 238 0
add0 238
law 558
+ 238 158
+ 249 206
+ 249 1
= 561 562
= 206 1
+ 218 231
+ 215 565
* 566 0
mul0 566
law 568
* 1 0
= 206 570
= 194 1
+ 218 83
+ 215 573
+ 82 574
+ 240 82
+ 218 576
+ 73 577
= 578 1
+ 82 573
+ 215 580
+ 73 576
+ 218 582
= 583 256
= 582 1
+ 82 83
+ 218 586
+ 73 82
+ 240 588
= 589 279
+ 1 73
= 407 591
spec 15 82 96
spec 592 83 593
refl 587
law 595
subst 590 586 231 594 596
+ 73 279
+ 240 407
= 598 599
spec 456 218 457
spec 600 83 601
subst 585 587 565 597 602
refl 581
law 604
subst 584 580 565 603 605
+ 73 256
+ 218 407
= 607 608
spec 456 215 457
spec 609 573 610
subst 579 581 566 606 611
= 194 407
= 193 1
+ 215 218
+ 83 615
+ 218 240
+ 82 617
= 618 1
+ 83 218
+ 215 620
+ 82 240
+ 218 622
= 623 256
+ 1 82
= 403 625
spec 15 83 96
spec 626 218 627
refl 621
law 629
subst 624 620 573 628 630
+ 82 256
+ 218 403
= 632 633
spec 410 215 411
spec 634 218 635
subst 619 621 574 631 636
= 193 403
= 171 1
+ 218 215
+ 1 240
= 279 641
spec 15 218 96
spec 642 215 643
+ 218 85
+ 240 84
= 646 279
= 78 216
spec 57 75 96
spec 648 1 649
refl 645
law 651
subst 647 85 215 650 652
+ 1 84
= 171 654
* 1 100
= 101 656
spec 57 77 96
spec 657 5 658
refl 86
law 660
subst 655 84 218 659 661
subst 639 645 640 653 662
subst 639 640 615 644 663
refl 87
law 665
subst 638 86 615 664 666
subst 614 616 574 637 667
refl 88
law 669
subst 613 87 574 668 670
subst 572 575 566 612 671
refl 158
law 673
subst 571 88 566 672 674
subst 564 567 0 569 675
refl 560
law 677
subst 563 158 0 676 678
+ 1 206
= 207 680
= 205 1
* 238 45
* 249 45
= 684 1
* 216 45
* 237 45
+ 686 687
* 245 45
* 248 45
+ 689 690
= 691 1
+ 216 687
+ 245 690
= 694 275
= 690 1
* 217 45
* 236 45
+ 697 698
* 246 45
* 247 45
+ 700 701
= 702 1
+ 217 698
+ 246 701
= 705 277
= 701 1
* 74 45
* 73 45
+ 708 709
* 83 45
* 75 45
+ 711 712
= 713 1
+ 74 709
+ 83 712
= 716 361
spec 47 73 96
refl 715
law 719
subst 717 709 73 718 720
+ 1 712
= 713 722
spec 47 74 96
refl 710
law 725
subst 723 708 74 724 726
subst 714 715 236 721 727
* 247 1
* 83 1
+ 730 85
= 729 731
+ 82 5
* 733 1
* 82 1
+ 735 50
= 734 736
all 737
spec 71 74 96
spec 738 73 739
spec 732 45 740
subst 707 710 236 728 741
refl 704
law 743
subst 706 698 236 742 744
+ 1 701
= 702 746
spec 47 217 96
refl 699
law 749
subst 747 697 217 748 750
subst 703 704 237 745 751
* 248 1
* 246 1
+ 754 729
= 753 755
* 98 100
+ 757 5
* 758 1
* 757 1
+ 760 50
= 759 761
all 762
spec 71 217 96
spec 763 236 764
spec 756 45 765
subst 696 699 237 752 766
refl 693
law 768
subst 695 687 237 767 769
+ 1 690
= 691 771
spec 47 216 96
refl 688
law 774
subst 772 686 216 773 775
subst 692 693 238 770 776
* 249 1
* 245 1
+ 779 753
= 778 780
* 17 119
+ 782 5
* 783 1
* 782 1
+ 785 50
= 784 786
all 787
spec 71 216 96
spec 788 237 789
spec 781 45 790
subst 685 688 238 777 791
= 205 46
= 197 1
+ 217 74
+ 216 795
+ 73 796
+ 246 83
+ 245 798
+ 75 799
= 800 1
+ 73 795
+ 216 802
+ 75 798
+ 245 804
= 805 275
= 804 1
+ 73 74
+ 217 808
+ 75 83
+ 246 810
= 811 277
+ 1 75
= 453 813
spec 15 73 96
spec 814 74 815
refl 809
law 817
subst 812 808 236 816 818
+ 75 277
+ 246 453
= 820 821
+ 77 8
+ 77 1
+ 5 824
= 823 825
all 826
spec 34 73 96
spec 827 217 828
spec 822 74 829
subst 807 809 237 819 830
refl 803
law 832
subst 806 802 237 831 833
+ 75 275
+ 245 453
= 835 836
spec 827 216 828
spec 837 795 838
subst 801 803 238 834 839
= 197 453
= 196 1
+ 216 217
+ 74 843
+ 245 246
+ 83 845
= 846 1
+ 74 217
+ 216 848
+ 83 246
+ 245 850
= 851 275
+ 1 83
= 361 853
spec 15 74 96
spec 854 217 855
refl 849
law 857
subst 852 848 795 856 858
+ 83 275
+ 245 361
= 860 861
+ 82 8
+ 5 403
= 863 864
all 865
spec 34 74 96
spec 866 216 867
spec 862 217 868
subst 847 849 796 859 869
= 196 361
= 167 1
+ 217 216
+ 1 246
= 277 874
spec 15 217 96
spec 875 216 876
+ 217 78
+ 246 107
= 879 277
spec 657 1 658
refl 878
law 882
subst 880 78 216 881 883
+ 1 107
= 167 885
spec 648 5 649
refl 79
law 888
subst 886 76 217 887 889
subst 872 878 873 884 890
subst 872 873 843 877 891
refl 80
law 893
subst 871 79 843 892 894
subst 842 844 796 870 895
refl 81
law 897
subst 841 80 796 896 898
subst 794 797 238 840 899
refl 157
law 901
subst 793 81 238 900 902
subst 682 683 238 792 903
subst 681 157 238 904 210
subst 556 560 557 679 905
subst 556 557 238 559 906
refl 553
law 908
subst 555 159 238 907 909
+ 1 207
= 228 911
= 173 1
+ 17 82
+ 98 83
+ 218 915
+ 215 916
+ 914 917
+ 98 73
+ 74 82
+ 240 920
+ 218 921
+ 919 922
= 923 1
+ 218 232
+ 215 925
+ 17 926
+ 240 241
+ 218 928
+ 98 929
= 930 1
+ 17 925
+ 215 932
+ 98 928
+ 218 934
= 935 256
+ 98 279
+ 240 319
= 937 938
spec 326 218 327
spec 939 232 940
refl 933
law 942
subst 936 932 234 941 943
+ 98 256
+ 218 319
= 945 946
spec 326 215 327
spec 947 925 948
subst 931 933 235 944 949
+ 82 917
+ 17 951
+ 73 922
+ 98 953
= 954 319
= 953 1
+ 82 916
+ 215 957
+ 73 921
+ 218 959
= 960 256
= 959 1
+ 82 915
+ 218 963
+ 73 920
+ 240 965
= 966 279
= 965 1
+ 98 586
+ 74 588
= 970 323
refl 969
law 972
subst 971 586 231 594 973
+ 73 323
+ 74 407
= 975 976
spec 456 98 457
spec 977 83 978
subst 968 969 232 974 979
refl 964
law 981
subst 967 963 232 980 982
spec 600 915 601
subst 962 964 925 983 984
refl 958
law 986
subst 961 957 925 985 987
spec 609 916 610
subst 956 958 926 988 989
refl 952
law 991
subst 955 951 926 990 992
+ 919 1
+ 98 407
= 994 995
spec 517 82 518
spec 996 917 997
subst 924 952 927 993 998
subst 924 927 235 950 999
+ 914 153
+ 919 172
= 1002 994
= 172 1
+ 915 615
+ 920 617
= 1006 1
+ 98 574
+ 74 577
= 1009 1
+ 98 573
+ 215 1011
+ 74 576
+ 218 1013
= 1014 256
+ 74 279
+ 240 323
= 1016 1017
spec 364 218 365
spec 1018 83 1019
refl 1012
law 1021
subst 1015 1011 916 1020 1022
+ 74 256
+ 218 323
= 1024 1025
spec 364 215 365
spec 1026 573 1027
subst 1010 1012 917 1023 1028
+ 98 616
+ 74 618
= 1031 323
refl 1030
law 1033
subst 1032 616 574 637 1034
+ 920 1
+ 74 403
= 1036 1037
spec 502 83 503
spec 1038 615 1039
subst 1007 1030 1008 1035 1040
subst 1007 1008 917 1029 1041
+ 915 86
+ 920 171
= 1044 1036
refl 1043
law 1046
subst 1045 86 615 664 1047
+ 1 171
= 172 1049
spec 626 98 627
refl 153
law 1052
subst 1050 99 915 1051 1053
subst 1004 1043 1005 1048 1054
subst 1004 1005 917 1042 1055
refl 1001
law 1057
subst 1003 153 917 1056 1058
+ 1 172
= 173 1060
spec 592 17 593
refl 154
law 1063
subst 1061 152 914 1062 1064
subst 913 1001 918 1059 1065
subst 913 918 235 1000 1066
refl 202
law 1068
subst 912 154 235 1067 1069
subst 230 553 239 910 1070
subst 230 239 227 552 1071
subst 229 202 227 1072 1069
+ 98 236
+ 17 1074
+ 217 1075
+ 216 1076
+ 1077 566
+ 74 247
+ 98 1079
+ 246 1080
+ 245 1081
+ 240 219
+ 218 1083
+ 1082 1084
= 1085 1
+ 215 225
+ 216 1087
+ 245 256
+ 218 275
= 1089 1090
+ 782 8
+ 782 1
+ 5 1093
= 1092 1094
all 1095
spec 34 216 96
spec 1096 215 1097
spec 1091 225 1098
+ 1076 566
+ 216 1100
+ 1081 1084
+ 245 1102
= 1103 275
= 1102 1
+ 215 224
+ 217 1106
+ 246 256
+ 218 277
= 1108 1109
+ 757 8
+ 757 1
+ 5 1112
= 1111 1113
all 1114
spec 34 217 96
spec 1115 215 1116
spec 1110 224 1117
+ 1075 566
+ 217 1119
+ 1080 1084
+ 246 1121
= 1122 277
= 1121 1
+ 218 222
+ 215 1125
+ 17 1126
+ 240 265
+ 218 1128
+ 98 1129
= 1130 1
+ 17 1125
+ 215 1132
+ 98 1128
+ 218 1134
= 1135 256
spec 939 222 940
refl 1133
law 1138
subst 1136 1132 224 1137 1139
spec 947 1125 948
subst 1131 1133 1106 1140 1141
+ 1074 566
+ 17 1143
+ 1079 1084
+ 98 1145
= 1146 319
= 1145 1
+ 218 221
+ 215 1149
+ 98 1150
+ 240 264
+ 218 1152
+ 74 1153
= 1154 1
+ 98 1149
+ 215 1156
+ 74 1152
+ 218 1158
= 1159 256
spec 1018 221 1019
refl 1157
law 1162
subst 1160 1156 1125 1161 1163
spec 1026 1149 1027
subst 1155 1157 1126 1164 1165
+ 236 566
+ 98 1167
+ 247 1084
+ 74 1169
= 1170 323
= 1169 1
+ 218 220
+ 215 1173
+ 74 1174
+ 240 263
+ 218 1176
+ 83 1177
= 1178 1
+ 74 1173
+ 215 1180
+ 83 1176
+ 218 1182
= 1183 256
+ 83 279
+ 240 361
= 1185 1186
spec 866 218 867
spec 1187 220 1188
refl 1181
law 1190
subst 1184 1180 1149 1189 1191
+ 83 256
+ 218 361
= 1193 1194
spec 866 215 867
spec 1195 1173 1196
subst 1179 1181 1150 1192 1197
+ 73 566
+ 74 1199
+ 75 1084
+ 83 1201
= 1202 361
= 1201 1
+ 73 565
+ 215 1205
+ 75 1083
+ 218 1207
= 1208 256
= 1207 1
+ 73 231
+ 218 1211
+ 75 219
+ 240 1213
= 1214 279
= 1213 1
+ 83 588
+ 75 73
+ 82 1218
= 1219 403
spec 814 82 815
refl 1217
law 1222
subst 1220 588 219 1221 1223
+ 75 403
+ 82 453
= 1225 1226
spec 827 83 828
spec 1227 82 1228
subst 1216 1217 220 1224 1229
refl 1212
law 1231
subst 1215 1211 220 1230 1232
+ 75 279
+ 240 453
= 1234 1235
spec 827 218 828
spec 1236 231 1237
subst 1210 1212 1173 1233 1238
refl 1206
law 1240
subst 1209 1205 1173 1239 1241
+ 75 256
+ 218 453
= 1243 1244
spec 827 215 828
spec 1245 565 1246
subst 1204 1206 1174 1242 1247
refl 1200
law 1249
subst 1203 1199 1174 1248 1250
+ 247 1
+ 83 453
= 1252 1253
+ 733 1
= 1255 863
all 1256
spec 23 74 96
spec 1257 73 1258
spec 1254 566 1259
subst 1172 1200 1175 1251 1260
subst 1172 1175 1150 1198 1261
refl 1168
law 1263
subst 1171 1167 1150 1262 1264
+ 1079 1
+ 74 1252
= 1266 1267
spec 502 236 503
spec 1268 566 1269
subst 1148 1168 1151 1265 1270
subst 1148 1151 1126 1166 1271
refl 1144
law 1273
subst 1147 1143 1126 1272 1274
+ 1080 1
+ 98 1266
= 1276 1277
spec 517 1074 518
spec 1278 566 1279
subst 1124 1144 1127 1275 1280
subst 1124 1127 1106 1142 1281
refl 1120
law 1283
subst 1123 1119 1106 1282 1284
+ 1081 1
+ 246 1276
= 1286 1287
+ 758 1
= 1289 1111
all 1290
spec 23 217 96
spec 1291 1075 1292
spec 1288 566 1293
subst 1105 1120 1107 1285 1294
subst 1105 1107 1087 1118 1295
refl 1101
law 1297
subst 1104 1100 1087 1296 1298
+ 1082 1
+ 245 1286
= 1300 1301
+ 783 1
= 1303 1092
all 1304
spec 23 216 96
spec 1305 1076 1306
spec 1302 566 1307
subst 1086 1101 1088 1299 1308
subst 1086 1088 227 1099 1309
+ 1077 162
+ 1082 199
= 1312 1300
= 199 1
+ 566 0
add0 566
law 1316
+ 566 161
+ 1084 198
+ 1084 1
= 1319 1320
= 198 1
* 238 0
mul0 238
law 1324
= 198 570
refl 161
law 1327
subst 1326 81 238 900 1328
subst 1322 1323 0 1325 1329
refl 1318
law 1331
subst 1321 161 0 1330 1332
+ 1 198
= 199 1334
= 195 1
* 566 45
* 1084 45
= 1338 1
* 215 45
* 565 45
+ 1340 1341
* 218 45
* 1083 45
+ 1343 1344
= 1345 1
+ 215 1341
+ 218 1344
= 1348 256
= 1344 1
* 231 45
+ 1343 1351
* 240 45
* 219 45
+ 1353 1354
= 1355 1
+ 218 1351
+ 240 1354
= 1358 279
= 1354 1
* 82 45
+ 711 1361
+ 1361 709
= 1363 1
+ 83 1361
+ 82 709
= 1366 403
spec 47 82 96
refl 1365
law 1369
subst 1367 1361 82 1368 1370
+ 1 709
= 1363 1372
spec 47 83 96
refl 1362
law 1375
subst 1373 711 83 1374 1376
subst 1364 1365 231 1371 1377
* 219 1
* 73 1
+ 735 1380
= 1379 1381
* 484 1
+ 1380 50
= 1383 1384
all 1385
spec 71 83 96
spec 1386 82 1387
spec 1382 45 1388
subst 1360 1362 231 1378 1389
refl 1357
law 1391
subst 1359 1351 231 1390 1392
+ 1 1354
= 1355 1394
spec 47 218 96
refl 1352
law 1397
subst 1395 1343 218 1396 1398
subst 1356 1357 565 1393 1399
* 1083 1
* 240 1
+ 1402 1379
= 1401 1403
* 529 1
* 282 1
+ 1406 50
= 1405 1407
all 1408
spec 71 218 96
spec 1409 231 1410
spec 1404 45 1411
subst 1350 1352 565 1400 1412
refl 1347
law 1414
subst 1349 1341 565 1413 1415
+ 1 1344
= 1345 1417
spec 47 215 96
refl 1342
law 1420
subst 1418 1340 215 1419 1421
subst 1346 1347 566 1416 1422
* 1084 1
* 218 1
+ 1425 1401
= 1424 1426
* 544 1
+ 1402 50
= 1428 1429
all 1430
spec 71 215 96
spec 1431 565 1432
spec 1427 45 1433
subst 1339 1342 566 1423 1434
= 195 46
refl 160
law 1437
subst 1436 88 566 672 1438
subst 1336 1337 566 1435 1439
refl 162
law 1441
subst 1335 160 566 1440 1442
subst 1314 1318 1315 1333 1443
subst 1314 1315 566 1317 1444
refl 1311
law 1446
subst 1313 162 566 1445 1447
+ 1 199
= 200 1449
= 169 1
+ 17 74
+ 217 1452
+ 216 1453
+ 919 1454
+ 74 75
+ 246 915
+ 245 1457
+ 1456 1458
= 1459 1
+ 17 236
+ 217 1461
+ 216 1462
+ 98 1463
+ 98 247
+ 246 1465
+ 245 1466
+ 74 1467
= 1468 1
+ 98 1462
+ 216 1470
+ 74 1466
+ 245 1472
= 1473 275
= 1472 1
+ 98 1461
+ 217 1476
+ 74 1465
+ 246 1478
= 1479 277
+ 74 319
+ 98 323
= 1481 1482
spec 364 17 365
spec 1483 236 1484
refl 1477
law 1486
subst 1480 1476 1075 1485 1487
spec 359 1461 366
subst 1475 1477 1076 1488 1489
refl 1471
law 1491
subst 1474 1470 1076 1490 1492
spec 373 1462 374
subst 1469 1471 1077 1493 1494
+ 73 1454
+ 98 1496
+ 75 1458
+ 74 1498
= 1499 323
= 1498 1
+ 73 1453
+ 216 1502
+ 75 1457
+ 245 1504
= 1505 275
= 1504 1
+ 73 1452
+ 217 1508
+ 75 915
+ 246 1510
= 1511 277
= 1510 1
+ 17 808
+ 98 810
= 1515 319
refl 1514
law 1517
subst 1516 808 236 816 1518
+ 75 319
+ 98 453
= 1520 1521
spec 827 17 828
spec 1522 74 1523
subst 1513 1514 1461 1519 1524
refl 1509
law 1526
subst 1512 1508 1461 1525 1527
spec 822 1452 829
subst 1507 1509 1462 1528 1529
refl 1503
law 1531
subst 1506 1502 1462 1530 1532
spec 837 1453 838
subst 1501 1503 1463 1533 1534
refl 1497
law 1536
subst 1500 1496 1463 1535 1537
+ 1456 1
+ 74 453
= 1539 1540
spec 502 73 503
spec 1541 1454 1542
subst 1460 1497 1464 1538 1543
subst 1460 1464 1077 1495 1544
+ 919 150
+ 1456 168
= 1547 1539
= 168 1
+ 1452 843
+ 915 845
= 1551 1
+ 17 796
+ 98 799
= 1554 1
+ 17 795
+ 216 1556
+ 98 798
+ 245 1558
= 1559 275
spec 321 74 328
refl 1557
law 1562
subst 1560 1556 1453 1561 1563
spec 335 795 336
subst 1555 1557 1454 1564 1565
+ 17 844
+ 98 846
= 1568 319
refl 1567
law 1570
subst 1569 844 796 870 1571
+ 915 1
+ 98 361
= 1573 1574
spec 517 74 518
spec 1575 843 1576
subst 1552 1567 1553 1572 1577
subst 1552 1553 1454 1566 1578
+ 1452 79
+ 915 167
= 1581 1573
refl 1580
law 1583
subst 1582 79 843 892 1584
+ 1 167
= 168 1586
spec 854 17 855
refl 150
law 1589
subst 1587 149 1452 1588 1590
subst 1549 1580 1550 1585 1591
subst 1549 1550 1454 1579 1592
refl 1546
law 1594
subst 1548 150 1454 1593 1595
+ 1 168
= 169 1597
spec 814 98 815
refl 151
law 1600
subst 1598 105 919 1599 1601
subst 1451 1546 1455 1596 1602
subst 1451 1455 1077 1545 1603
refl 164
law 1605
subst 1450 151 1077 1604 1606
subst 201 1311 1078 1448 1607
subst 201 1078 227 1310 1608
subst 201 227 202 1073 1609
subst 201 202 165 214 1610
mp 166 192 1611
intro 1612
+ 46 206
+ 195 570
= 1614 1615
= 1 197
subst 1617 81 88 96 898
+ 160 158
refl 1619
law 1620
subst 1616 88 81 1618 1621
mp 163 1613 1622
mp 155 156 1623
intro 1624
mp 147 148 1625
intro 1626
mp 135 96 1627
intro 1628
gen 1629
mp 92 96 1630
intro 1631
dne 1632
mp 117 96 1633
intro 1634
gen 1635
mp 95 96 1636
intro 1637
dne 1638
intro 1639
gen 1640
gen 1641
gen 1642
gen 1643
gen 1644
gen 1645
gen 1646
gen 1647
intro 1648
+ 98 17
* 1650 5
= 1651 1
* 1 18
* 5 1650
= 1654 1
* 1 17
+ 1656 55
* 5 98
* 5 17
+ 1658 1659
= 1660 1
+ 61 55
* 98 5
+ 1663 1659
+ 1663 1
= 1664 1665
spec 57 1 96
spec 56 5 1667
refl 1662
law 1669
subst 1666 55 50 1668 1670
+ 1 1659
= 1660 1672
spec 56 17 1667
refl 1657
law 1675
subst 1673 1656 61 1674 1676
subst 1661 1662 68 1671 1677
* 5 319
+ 1658 50
= 1679 1680
spec 65 1 96
spec 64 17 1682
spec 1681 5 1683
subst 1655 1657 68 1678 1684
* 1650 1
* 1 1650
= 1686 1687
spec 57 18 96
spec 1688 1 1689
subst 1652 1653 68 1685 1690
gen 1691
gen 1692
gen 1693
mp 72 1649 1694
intro 1695
s 1
+ 5 1697
* 17 1698
* 17 1697
+ 60 1700
= 1699 1701
imp 63 1702
all 1703
+ 1 0
* 5 1705
* 5 0
+ 50 1707
= 1706 1708
ind 63
+ 5 0
* 17 1711
= 1712 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 1716 1717
* 17 0
= 1 1719
mul0 5
law 1721
refl 1707
law 1723
subst 1720 1707 0 1722 1724
refl 1715
law 1726
subst 1718 0 1707 1725 1727
= 1 1716
add0 50
law 1730
subst 1729 1715 50 1731 1727
subst 1714 1715 1708 1728 1732
= 1712 61
add0 1
law 1735
refl 1706
law 1737
subst 1734 1705 1 1736 1738
subst 1713 50 1708 1733 1739
mp 1709 1710 1740
+ 17 6
* 98 1742
= 1743 1
* 17 9
s 18
* 98 1746
= 1747 1
+ 59 17
* 98 18
+ 1750 98
= 1751 1
+ 62 17
* 98 17
+ 1754 1663
+ 1755 98
= 1756 1
+ 61 17
+ 60 1758
+ 1663 98
+ 1754 1760
+ 1754 1
= 1761 1762
* 98 6
= 1 1764
mulS 17 1
law 1766
refl 1700
law 1768
subst 1765 1700 1758 1767 1769
refl 1759
law 1771
subst 1763 1758 1700 1770 1772
+ 1755 1
+ 1754 1665
= 1774 1775
* 74 98
+ 1777 5
+ 1778 1
+ 1777 8
= 1779 1780
all 1781
spec 23 60 96
spec 1782 61 1783
spec 1776 17 1784
subst 1757 1759 1701 1773 1785
+ 1 98
= 1751 1787
refl 1749
law 1789
subst 1788 59 62 96 1790
subst 1752 1753 1701 1786 1791
mulS 17 8
law 1793
subst 1748 1749 1701 1792 1794
* 98 1
= 1743 1796
addS 5 1
law 1798
refl 1699
law 1800
subst 1797 1698 9 1799 1801
subst 1744 1745 1701 1795 1802
intro 1803
gen 1804
mp 1704 1741 1805
gen 1806
gen 1807
mp 66 1696 1808
intro 1809
* 5 1697
* 1697 5
= 1811 1812
imp 56 1813
all 1814
= 570 42
ind 56
= 1707 1
* 0 5
= 1 1819
spec 43 1 96
refl 42
law 1822
subst 1820 42 0 1821 1823
mul0 1
law 1825
subst 1818 0 42 1824 1826
mp 1816 1817 1827
* 17 6
= 1829 1
+ 50 5
+ 60 17
= 1832 1
+ 55 5
* 6 17
= 1 1835
spec 53 1 96
spec 52 5 1837
refl 1812
law 1839
subst 1836 1812 1834 1838 1840
+ 1 17
= 1832 1842
refl 1831
law 1844
subst 1843 50 55 96 1845
subst 1833 1834 1812 1841 1846
mulS 5 1
law 1848
subst 1830 1831 1812 1847 1849
intro 1850
gen 1851
mp 1815 1828 1852
gen 1853
mp 58 1810 1854
intro 1855
* 6 1697
+ 1811 1697
= 1857 1858
imp 52 1859
all 1860
* 1697 0
+ 570 0
= 1862 1863
ind 52
* 6 0
= 1866 1
= 0 1
+ 1707 0
= 1 1869
add0 570
law 1871
refl 1863
law 1873
subst 1870 1863 570 1872 1874
= 1 1707
refl 570
law 1877
subst 1876 570 0 1826 1878
subst 1868 570 1863 1875 1879
mul0 1697
law 1881
subst 1867 0 1863 1880 1882
mp 1864 1865 1883
s 17
* 1885 6
= 1886 1
+ 49 6
* 1885 5
+ 1889 1885
= 1890 1
+ 51 6
+ 60 5
+ 1893 1885
= 1894 1
+ 51 5
s 1896
+ 1893 17
s 1898
= 1899 1
+ 1831 1
s 1901
+ 1832 5
s 1903
= 1904 1
+ 1831 1697
+ 1832 6
+ 1 6
= 1907 1908
= 1 1829
refl 1811
law 1911
subst 1910 1811 1831 1849 1912
refl 1906
law 1914
subst 1909 1831 1811 1913 1915
= 1 1907
addS 1831 1
law 1918
subst 1917 1906 1902 1919 1915
subst 1905 1906 1858 1916 1920
= 1899 1697
+ 1893 1
+ 1717 5
= 1923 1924
+ 1754 5
+ 1926 1
+ 1762 5
= 1927 1928
all 1929
spec 29 50 96
spec 1930 1 1931
spec 1925 5 1932
refl 1897
law 1934
subst 1922 1896 1901 1933 1935
subst 1900 1902 1858 1921 1936
addS 51 5
law 1938
subst 1895 1897 1858 1937 1939
+ 1 1885
= 1890 1941
refl 1888
law 1943
subst 1942 49 51 96 1944
subst 1891 1892 1858 1940 1945
mulS 6 1
law 1947
subst 1887 1888 1858 1946 1948
intro 1949
gen 1950
mp 1861 1884 1951
gen 1952
mp 54 1856 1953
intro 1954
* 5 45
= 1956 1
+ 570 1
+ 1707 5
= 1959 1
spec 3 1 96
= 1959 13
refl 1958
law 1963
subst 1962 570 0 1826 1964
subst 1960 2 1 1961 1965
mulS 1 0
law 1967
subst 1957 1958 1 1966 1968
gen 1969
mp 48 1955 1970
intro 1971
* 0 1697
= 1973 0
imp 43 1974
all 1975
* 0 0
= 1977 0
ind 43
mul0 0
law 1980
mp 1978 1979 1981
* 0 6
= 1983 1
+ 42 0
+ 1819 0
= 1986 1
add0 42
law 1988
subst 1987 42 0 96 1989
mulS 0 1
law 1991
subst 1984 1985 0 1990 1992
intro 1993
gen 1994
mp 1976 1982 1995
mp 44 1972 1996
intro 1997
+ 17 1697
= 1999 1698
imp 2000 37
imp 38 2001
all 2002
= 1711 1705
= 5 1
imp 2004 2005
ind 38
= 17 1
+ 17 0
= 2009 1
subst 2010 1705 1 1736 96
= 1 2009
add0 5
law 2013
refl 1711
law 2015
subst 2012 1711 5 2014 2016
subst 2008 1711 1 2011 2017
intro 2018
mp 2006 2007 2019
s 25
= 2021 9
inj 25 8
law 2023
+ 98 5
s 2025
= 2026 1
+ 98 6
= 2028 1
subst 2029 1698 9 1799 96
= 1 2028
addS 17 1
law 2032
refl 1999
law 2034
subst 2031 1999 2021 2033 2035
subst 2027 1999 9 2030 2036
mp 2022 2024 2037
mp 36 96 2038
intro 2039
intro 2040
gen 2041
mp 2003 2020 2042
gen 2043
gen 2044
mp 41 1998 2045
intro 2046
+ 98 18
= 2048 1
+ 1650 5
= 2050 1
+ 5 17
+ 2052 1
+ 17 98
+ 2054 1
+ 17 319
= 2055 2056
+ 2025 1
+ 98 8
= 2058 2059
all 2060
spec 23 5 96
spec 2061 17 2062
spec 2057 1 2063
= 2050 13
= 319 1787
spec 15 17 96
spec 2066 5 2067
refl 19
law 2069
subst 2065 18 2052 2068 2070
subst 2051 2053 31 2064 2071
= 1 2050
+ 1650 1
+ 98 25
= 2074 2075
spec 517 5 518
spec 2076 1 2077
subst 2073 19 20 2078 2070
subst 2049 19 31 2072 2079
gen 2080
gen 2081
gen 2082
mp 35 2047 2083
intro 2084
+ 17 13
+ 2025 17
= 1 2087
spec 517 1 518
spec 2060 5 2089
refl 26
law 2091
subst 2088 26 2086 2090 2092
= 2048 319
= 25 1842
spec 15 5 96
spec 2095 1 2096
refl 20
law 2098
subst 2094 8 13 2097 2099
subst 2049 2086 26 2093 2100
subst 2051 20 26 2101 2078
gen 2102
gen 2103
gen 2104
mp 30 2085 2105
intro 2106
+ 18 1697
+ 17 1698
= 2108 2109
imp 21 2110
all 2111
+ 8 0
+ 5 1705
= 2113 2114
ind 21
+ 18 0
= 2117 1
= 18 25
= 1 1711
refl 1705
law 2121
subst 2120 1705 1 1736 2122
refl 8
law 2124
subst 2119 1 1705 2123 2125
add0 8
law 2127
subst 2118 8 2114 2126 2128
mp 2115 2116 2129
+ 1650 6
= 2131 1
s 19
s 2050
= 2134 1
s 20
s 2048
= 2137 1
+ 17 9
+ 98 1746
= 2140 319
= 1 1742
refl 1698
law 2143
subst 2142 1698 9 1799 2144
refl 2139
law 2146
subst 2141 9 1698 2145 2147
= 1 2140
addS 17 8
law 2150
subst 2149 2139 2136 2151 2147
subst 2138 2139 2109 2148 2152
= 2134 1697
refl 2133
law 2155
subst 2154 19 20 96 2156
subst 2135 2136 2109 2153 2157
addS 18 1
law 2159
subst 2132 2133 2109 2158 2160
intro 2161
gen 2162
mp 2112 2130 2163
gen 2164
gen 2165
mp 24 2107 2166
intro 2167
+ 1697 5
= 1698 2169
imp 14 2170
all 2171
= 1705 2
ind 14
= 1711 1
+ 0 5
= 1 2176
refl 2
law 2178
subst 2177 2 1 1961 2179
subst 2175 1 2 2180 1736
mp 2173 2174 2181
= 1742 1
= 1746 1
s 13
+ 6 17
= 1 2186
spec 11 1 96
spec 10 5 2188
refl 2169
law 2190
subst 2187 2169 2185 2189 2191
= 1746 1697
refl 9
law 2194
subst 2193 8 13 96 2195
subst 2184 2185 2169 2192 2196
subst 2183 9 2169 2197 1799
intro 2198
gen 2199
mp 2172 2182 2200
gen 2201
mp 16 2168 2202
intro 2203
+ 6 1697
s 1698
= 2205 2206
imp 10 2207
all 2208
+ 1697 0
s 1705
= 2210 2211
ind 10
+ 6 0
= 2214 1
= 6 1697
refl 1697
law 2217
subst 2216 1 1705 2123 2218
add0 1697
law 2220
subst 2215 1697 2211 2219 2221
mp 2212 2213 2222
+ 1885 6
= 2224 1
s 7
+ 1885 5
s 2227
= 2228 1
s 9
s 1746
= 2231 1697
refl 2230
law 2233
subst 2232 9 1698 2145 2234
= 2228 1697
refl 2226
law 2237
subst 2236 7 9 96 2238
subst 2229 2230 2206 2235 2239
addS 6 1
law 2241
subst 2225 2226 2206 2240 2242
intro 2243
gen 2244
mp 2209 2223 2245
gen 2246
mp 12 2204 2247
intro 2248
+ 0 1697
= 2250 1697
imp 3 2251
all 2252
+ 0 0
= 2254 0
ind 3
add0 0
law 2257
mp 2255 2256 2258
+ 0 6
= 2260 1
s 2
s 2176
= 2263 1697
refl 2262
law 2265
subst 2264 2 1 96 2266
addS 0 1
law 2268
subst 2261 2262 1697 2267 2269
intro 2270
gen 2271
mp 2253 2259 2272
mp 4 2249 2273"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((n2 + n6) + ((n5 + n7) + ((n1 * n8) + (n0 * n9)))) = ((n3 + n7) + ((n4 + n6) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((n2 + n6) + ((n5 + n7) + ((n1 * n8) + (n0 * n9)))) = ((n3 + n7) + ((n4 + n6) + ((n0 * n8) + (n1 * n9)))))))))))))))) :=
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
