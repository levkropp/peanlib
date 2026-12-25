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
v n10
v n1
* 2 3
v n11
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
v n9
+ 26 0
v n6
+ 28 1
+ 29 8
+ 27 30
v n8
+ 32 11
v n7
+ 34 12
+ 35 15
+ 33 36
= 31 37
imp 38 19
all 39
imp 40 19
imp 41 19
all 42
imp 43 19
+ 28 8
+ 26 45
+ 34 15
+ 32 47
= 46 48
imp 49 19
all 50
imp 51 19
imp 52 19
all 53
imp 54 19
imp 44 55
imp 25 56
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
v n10
* 74 5
v n11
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
hyp
v n6
+ 74 96
v n7
+ 98 82
v n12
* 100 1
+ 83 101
+ 99 102
+ 97 103
v n9
+ 105 73
v n8
+ 107 81
* 100 5
+ 109 77
+ 108 110
+ 106 111
= 104 112
imp 113 89
all 114
imp 115 89
imp 116 89
all 117
imp 118 89
+ 98 102
+ 74 120
+ 107 110
+ 105 122
= 121 123
imp 124 89
all 125
imp 126 89
imp 127 89
all 128
imp 129 89
imp 119 130
+ 76 98
v n13
* 133 1
+ 109 134
+ 108 135
+ 132 136
* 133 5
+ 138 101
+ 106 139
+ 97 140
= 137 141
imp 142 89
all 143
imp 144 89
imp 145 89
all 146
imp 147 89
+ 107 135
+ 76 149
+ 105 139
+ 74 151
= 150 152
imp 153 89
all 154
imp 155 89
imp 156 89
all 157
imp 158 89
imp 148 159
v n14
* 161 1
+ 138 162
+ 105 163
+ 100 164
* 161 5
+ 166 134
+ 74 167
+ 76 168
= 165 169
imp 170 89
all 171
imp 172 89
imp 173 89
all 174
imp 175 89
v n15
* 177 1
+ 166 178
+ 74 179
+ 133 180
* 177 5
+ 182 162
+ 76 183
+ 100 184
= 181 185
imp 186 89
all 187
imp 188 89
imp 189 89
all 190
imp 191 89
+ 17 82
* 133 193
+ 194 162
+ 105 195
+ 100 196
* 161 193
+ 198 134
+ 74 199
+ 76 200
= 197 201
imp 202 89
all 203
imp 204 89
+ 5 17
spec 190 206 95
* 100 206
+ 82 1
* 133 209
+ 208 210
+ 107 211
+ 76 212
* 133 206
* 100 209
+ 214 215
+ 105 216
+ 74 217
= 213 218
spec 203 209 95
* 100 82
* 133 17
+ 221 222
+ 81 223
+ 98 224
* 225 0
* 133 82
* 100 17
+ 227 228
+ 73 229
+ 96 230
* 231 45
+ 226 232
* 137 45
* 141 0
+ 234 235
+ 233 236
* 231 0
* 225 45
+ 238 239
* 141 45
* 137 0
+ 241 242
+ 240 243
= 237 244
+ 213 244
+ 218 244
= 246 247
+ 81 5
* 161 249
+ 194 250
+ 105 251
+ 100 252
+ 253 1
* 133 249
+ 198 255
+ 74 256
+ 76 257
+ 258 1
= 254 259
= 253 258
imp 260 261
+ 82 81
* 161 263
+ 73 17
* 177 265
+ 264 266
+ 74 267
+ 133 268
+ 269 1
= 270 8
= 269 5
imp 271 272
all 273
spec 40 213 95
spec 274 218 275
spec 262 244 276
mp 248 277 95
intro 278
* 161 81
+ 280 227
+ 96 281
+ 98 282
* 283 0
* 133 81
* 161 82
+ 285 286
+ 73 287
+ 107 288
* 289 45
+ 284 290
* 161 17
+ 292 138
+ 97 293
+ 132 294
* 295 45
+ 100 107
+ 222 166
+ 106 298
+ 297 299
* 300 0
+ 296 301
+ 291 302
+ 253 303
= 304 1
+ 218 237
+ 258 303
= 259 307
* 289 0
* 283 45
+ 309 310
* 300 45
* 295 0
+ 312 313
+ 311 314
= 1 315
refl 237
law 317
subst 316 237 244 95 318
refl 247
law 320
subst 308 244 237 319 321
* 1 100
* 1 133
* 5 100
* 5 133
* 17 100
* 17 133
* 82 100
* 82 133
+ 74 76
+ 105 331
+ 107 332
+ 98 333
+ 96 334
+ 73 335
+ 81 336
+ 330 337
+ 329 338
+ 328 339
+ 327 340
+ 326 341
+ 325 342
+ 324 343
+ 323 344
+ 258 315
= 1 346
= 346 1
+ 105 74
+ 329 349
+ 328 350
+ 326 351
+ 323 352
+ 107 76
+ 98 354
+ 96 355
+ 73 356
+ 81 357
+ 330 358
+ 327 359
+ 325 360
+ 324 361
+ 353 362
* 17 161
* 82 161
* 81 133
+ 366 331
+ 365 367
+ 364 368
+ 326 369
* 5 161
* 81 161
+ 105 100
+ 107 373
+ 98 374
+ 96 375
+ 73 376
+ 372 377
+ 330 378
+ 328 379
+ 371 380
+ 370 381
= 382 1
+ 352 362
+ 323 384
+ 369 381
+ 326 386
+ 326 1
= 387 388
= 386 1
+ 325 341
+ 324 391
+ 326 392
+ 76 100
+ 74 394
+ 105 395
+ 107 396
+ 98 397
+ 96 398
+ 73 399
+ 372 400
+ 366 401
+ 365 402
+ 330 403
+ 328 404
+ 371 405
+ 364 406
= 407 1
+ 326 391
+ 324 409
+ 364 405
+ 371 411
+ 371 1
= 412 413
+ 328 1
+ 364 415
+ 364 1
+ 328 417
= 416 418
* 82 177
+ 420 8
+ 420 1
+ 5 422
= 421 423
all 424
spec 34 326 95
spec 425 325 426
spec 419 341 427
refl 410
law 429
subst 414 409 343 428 430
+ 364 413
+ 371 417
= 432 433
spec 425 324 426
spec 434 391 435
subst 408 410 344 431 436
+ 351 362
+ 326 438
+ 368 381
+ 364 440
= 441 417
= 440 1
+ 327 339
+ 325 444
+ 324 445
+ 328 446
+ 330 402
+ 328 448
+ 371 449
+ 365 450
= 451 1
+ 328 445
+ 324 453
+ 365 449
+ 371 455
= 456 413
= 455 1
+ 328 444
+ 325 459
+ 365 448
+ 328 461
= 462 415
+ 330 1
+ 365 464
+ 365 1
+ 330 466
= 465 467
* 81 177
+ 469 8
+ 469 1
+ 5 471
= 470 472
all 473
spec 34 328 95
spec 474 327 475
spec 468 339 476
refl 460
law 478
subst 463 459 341 477 479
+ 365 415
+ 328 466
= 481 482
spec 474 325 475
spec 483 444 484
subst 458 460 391 480 485
refl 454
law 487
subst 457 453 391 486 488
+ 365 413
+ 371 466
= 490 491
spec 474 324 475
spec 492 445 493
subst 452 454 392 489 494
+ 350 362
+ 328 496
+ 367 381
+ 365 498
= 499 466
= 498 1
+ 327 338
+ 325 502
+ 324 503
+ 329 504
+ 330 401
+ 328 506
+ 371 507
+ 366 508
= 509 1
+ 329 503
+ 324 511
+ 366 507
+ 371 513
= 514 413
= 513 1
+ 329 502
+ 325 517
+ 366 506
+ 328 519
= 520 415
+ 366 464
+ 366 1
+ 330 523
= 522 524
* 73 161
+ 526 8
+ 526 1
+ 5 528
= 527 529
all 530
spec 34 329 95
spec 531 327 532
spec 525 338 533
refl 518
law 535
subst 521 517 444 534 536
+ 366 415
+ 328 523
= 538 539
spec 531 325 532
spec 540 502 541
subst 516 518 445 537 542
refl 512
law 544
subst 515 511 445 543 545
+ 366 413
+ 371 523
= 547 548
spec 531 324 532
spec 549 503 550
subst 510 512 446 546 551
+ 349 362
+ 329 553
+ 331 381
+ 366 555
= 556 523
= 555 1
+ 107 331
+ 98 559
+ 96 560
+ 73 561
+ 81 562
+ 330 563
+ 327 564
+ 325 565
+ 324 566
+ 105 567
+ 105 394
+ 107 569
+ 98 570
+ 96 571
+ 73 572
+ 372 573
+ 330 574
+ 328 575
+ 371 576
+ 74 577
= 578 1
+ 105 566
+ 324 580
+ 74 576
+ 371 582
= 583 413
= 582 1
+ 105 565
+ 325 586
+ 74 575
+ 328 588
= 589 415
= 588 1
+ 105 564
+ 327 592
+ 74 574
+ 330 594
= 595 464
= 594 1
+ 105 563
+ 330 598
+ 74 573
+ 372 600
+ 372 1
= 601 602
= 600 1
+ 105 562
+ 81 605
+ 74 572
+ 73 607
+ 73 1
= 608 609
= 607 1
+ 105 561
+ 73 612
+ 74 571
+ 96 614
+ 96 1
= 615 616
= 614 1
+ 105 560
+ 96 619
+ 74 570
+ 98 621
+ 98 1
= 622 623
= 621 1
+ 105 559
+ 98 626
+ 74 569
+ 107 628
+ 107 1
= 629 630
+ 105 1
+ 74 632
+ 74 1
+ 105 634
= 633 635
+ 76 8
+ 76 1
+ 5 638
= 637 639
all 640
spec 34 105 95
spec 641 107 642
spec 636 331 643
refl 627
law 645
subst 631 626 333 644 646
+ 74 630
+ 107 634
= 648 649
spec 641 98 642
spec 650 559 651
subst 625 627 334 647 652
refl 620
law 654
subst 624 619 334 653 655
+ 74 623
+ 98 634
= 657 658
spec 641 96 642
spec 659 560 660
subst 618 620 335 656 661
refl 613
law 663
subst 617 612 335 662 664
+ 74 616
+ 96 634
= 666 667
spec 641 73 642
spec 668 561 669
subst 611 613 336 665 670
refl 606
law 672
subst 610 605 336 671 673
+ 74 609
+ 73 634
= 675 676
spec 641 81 642
spec 677 562 678
subst 604 606 337 674 679
refl 599
law 681
subst 603 598 337 680 682
+ 74 602
+ 372 634
= 684 685
spec 641 330 642
spec 686 563 687
subst 597 599 338 683 688
refl 593
law 690
subst 596 592 338 689 691
+ 74 464
+ 330 634
= 693 694
spec 641 327 642
spec 695 564 696
subst 591 593 502 692 697
refl 587
law 699
subst 590 586 502 698 700
+ 74 415
+ 328 634
= 702 703
spec 641 325 642
spec 704 565 705
subst 585 587 503 701 706
refl 581
law 708
subst 584 580 503 707 709
+ 74 413
+ 371 634
= 711 712
spec 641 324 642
spec 713 566 714
subst 579 581 504 710 715
+ 74 362
+ 105 717
+ 76 381
+ 74 719
= 720 634
= 719 1
+ 74 361
+ 324 723
+ 76 380
+ 371 725
= 726 413
= 725 1
+ 74 360
+ 325 729
+ 76 379
+ 328 731
= 732 415
= 731 1
+ 74 359
+ 327 735
+ 76 378
+ 330 737
= 738 464
= 737 1
+ 74 358
+ 330 741
+ 76 377
+ 372 743
= 744 602
= 743 1
+ 74 357
+ 81 747
+ 76 376
+ 73 749
= 750 609
= 749 1
+ 74 356
+ 73 753
+ 76 375
+ 96 755
= 756 616
= 755 1
+ 74 355
+ 96 759
+ 76 374
+ 98 761
= 762 623
= 761 1
+ 74 354
+ 98 765
+ 76 373
+ 107 767
= 768 630
+ 76 632
+ 105 638
= 770 771
+ 100 8
+ 100 1
+ 5 774
= 773 775
all 776
spec 34 74 95
spec 777 107 778
spec 772 76 779
refl 766
law 781
subst 769 765 559 780 782
+ 76 630
+ 107 638
= 784 785
spec 777 98 778
spec 786 354 787
subst 764 766 560 783 788
refl 760
law 790
subst 763 759 560 789 791
+ 76 623
+ 98 638
= 793 794
spec 777 96 778
spec 795 355 796
subst 758 760 561 792 797
refl 754
law 799
subst 757 753 561 798 800
+ 76 616
+ 96 638
= 802 803
spec 777 73 778
spec 804 356 805
subst 752 754 562 801 806
refl 748
law 808
subst 751 747 562 807 809
+ 76 609
+ 73 638
= 811 812
spec 777 81 778
spec 813 357 814
subst 746 748 563 810 815
refl 742
law 817
subst 745 741 563 816 818
+ 76 602
+ 372 638
= 820 821
spec 777 330 778
spec 822 358 823
subst 740 742 564 819 824
refl 736
law 826
subst 739 735 564 825 827
+ 76 464
+ 330 638
= 829 830
spec 777 327 778
spec 831 359 832
subst 734 736 565 828 833
refl 730
law 835
subst 733 729 565 834 836
+ 76 415
+ 328 638
= 838 839
spec 777 325 778
spec 840 360 841
subst 728 730 566 837 842
refl 724
law 844
subst 727 723 566 843 845
+ 76 413
+ 371 638
= 847 848
spec 777 324 778
spec 849 361 850
subst 722 724 567 846 851
refl 718
law 853
subst 721 717 567 852 854
+ 331 1
+ 74 638
= 856 857
+ 76 5
+ 859 1
= 860 637
all 861
spec 23 105 95
spec 862 74 863
spec 858 362 864
subst 558 718 568 855 865
subst 558 568 504 716 866
refl 554
law 868
subst 557 553 504 867 869
+ 367 1
+ 366 856
= 871 872
+ 526 5
+ 874 1
= 875 527
all 876
spec 23 329 95
spec 877 349 878
spec 873 362 879
subst 501 554 505 870 880
subst 501 505 446 552 881
refl 497
law 883
subst 500 496 446 882 884
+ 368 1
+ 365 871
= 886 887
+ 469 5
+ 889 1
= 890 470
all 891
spec 23 328 95
spec 892 350 893
spec 888 362 894
subst 443 497 447 885 895
subst 443 447 392 495 896
refl 439
law 898
subst 442 438 392 897 899
+ 369 1
+ 364 886
= 901 902
+ 420 5
+ 904 1
= 905 421
all 906
spec 23 326 95
spec 907 351 908
spec 903 362 909
subst 390 439 393 900 910
subst 390 393 344 437 911
refl 385
law 913
subst 389 384 344 912 914
+ 370 1
+ 326 901
= 916 917
+ 364 5
+ 919 1
+ 364 8
= 920 921
all 922
spec 23 323 95
spec 923 352 924
spec 918 362 925
subst 383 385 345 915 926
+ 353 237
+ 370 315
= 929 916
= 315 1
+ 73 96
+ 330 932
+ 327 933
+ 81 355
+ 325 935
+ 324 936
+ 934 937
+ 96 98
+ 372 939
+ 330 940
+ 73 374
+ 328 942
+ 371 943
+ 941 944
= 945 1
+ 325 359
+ 324 947
+ 327 948
+ 328 378
+ 371 950
+ 330 951
= 952 1
+ 327 947
+ 324 954
+ 330 950
+ 371 956
= 957 413
+ 330 415
+ 328 464
= 959 960
+ 372 8
+ 5 602
= 962 963
all 964
spec 34 327 95
spec 965 325 966
spec 961 359 967
refl 955
law 969
subst 958 954 361 968 970
+ 330 413
+ 371 464
= 972 973
spec 965 324 966
spec 974 947 975
subst 953 955 362 971 976
+ 933 937
+ 327 978
+ 940 944
+ 330 980
= 981 464
= 980 1
+ 325 358
+ 324 984
+ 330 985
+ 328 377
+ 371 987
+ 372 988
= 989 1
+ 330 984
+ 324 991
+ 372 987
+ 371 993
= 994 413
+ 372 415
+ 328 602
= 996 997
* 73 177
+ 999 8
+ 999 1
+ 5 1001
= 1000 1002
all 1003
spec 34 330 95
spec 1004 325 1005
spec 998 358 1006
refl 992
law 1008
subst 995 991 947 1007 1009
+ 372 413
+ 371 602
= 1011 1012
spec 1004 324 1005
spec 1013 984 1014
subst 990 992 948 1010 1015
+ 932 937
+ 330 1017
+ 939 944
+ 372 1019
= 1020 602
= 1019 1
+ 81 356
+ 325 1023
+ 324 1024
+ 73 1025
+ 73 375
+ 328 1027
+ 371 1028
+ 96 1029
= 1030 1
+ 73 1024
+ 324 1032
+ 96 1028
+ 371 1034
= 1035 413
= 1034 1
+ 73 1023
+ 325 1038
+ 96 1027
+ 328 1040
= 1041 415
+ 96 609
+ 73 616
= 1043 1044
+ 98 8
+ 5 623
= 1046 1047
all 1048
spec 34 73 95
spec 1049 81 1050
spec 1045 356 1051
refl 1039
law 1053
subst 1042 1038 358 1052 1054
+ 96 415
+ 328 616
= 1056 1057
spec 1049 325 1050
spec 1058 1023 1059
subst 1037 1039 984 1055 1060
refl 1033
law 1062
subst 1036 1032 984 1061 1063
+ 96 413
+ 371 616
= 1065 1066
spec 1049 324 1050
spec 1067 1024 1068
subst 1031 1033 985 1064 1069
+ 96 937
+ 73 1071
+ 98 944
+ 96 1073
= 1074 616
= 1073 1
+ 96 936
+ 324 1077
+ 98 943
+ 371 1079
= 1080 413
= 1079 1
+ 96 935
+ 325 1083
+ 98 942
+ 328 1085
= 1086 415
+ 98 609
+ 73 623
= 1088 1089
+ 107 8
+ 5 630
= 1091 1092
all 1093
spec 34 96 95
spec 1094 81 1095
spec 1090 355 1096
refl 1084
law 1098
subst 1087 1083 1023 1097 1099
+ 98 415
+ 328 623
= 1101 1102
spec 1094 325 1095
spec 1103 935 1104
subst 1082 1084 1024 1100 1105
refl 1078
law 1107
subst 1081 1077 1024 1106 1108
+ 98 413
+ 371 623
= 1110 1111
spec 1094 324 1095
spec 1112 936 1113
subst 1076 1078 1025 1109 1114
refl 1072
law 1116
subst 1075 1071 1025 1115 1117
+ 939 1
+ 96 623
= 1119 1120
+ 98 5
+ 1122 1
= 1123 1046
all 1124
spec 23 73 95
spec 1125 96 1126
spec 1121 937 1127
subst 1022 1072 1026 1118 1128
subst 1022 1026 985 1070 1129
refl 1018
law 1131
subst 1021 1017 985 1130 1132
+ 940 1
+ 372 1119
= 1134 1135
+ 999 5
+ 1137 1
= 1138 1000
all 1139
spec 23 330 95
spec 1140 932 1141
spec 1136 937 1142
subst 983 1018 986 1133 1143
subst 983 986 948 1016 1144
refl 979
law 1146
subst 982 978 948 1145 1147
+ 941 1
+ 330 1134
= 1149 1150
+ 372 5
+ 1152 1
= 1153 962
all 1154
spec 23 327 95
spec 1155 933 1156
spec 1151 937 1157
subst 946 979 949 1148 1158
subst 946 949 362 977 1159
+ 934 236
+ 941 314
= 1162 1149
= 314 1
+ 937 0
add0 937
law 1166
+ 937 235
+ 944 313
+ 944 1
= 1169 1170
= 313 1
+ 96 349
+ 73 1173
+ 326 1174
+ 323 1175
* 1176 0
mul0 1176
law 1178
* 1 0
= 313 1180
= 295 1
+ 96 74
+ 73 105
+ 326 1184
+ 323 1185
+ 1183 1186
+ 98 76
+ 364 1183
+ 326 1189
+ 1188 1190
= 1191 1
+ 73 349
+ 326 1193
+ 323 1194
+ 96 1195
+ 96 331
+ 364 1197
+ 326 1198
+ 98 1199
= 1200 1
+ 96 1194
+ 323 1202
+ 98 1198
+ 326 1204
= 1205 388
= 1204 1
+ 96 1193
+ 326 1208
+ 98 1197
+ 364 1210
= 1211 417
+ 98 616
= 1213 1120
spec 1094 73 1095
spec 1214 349 1215
refl 1209
law 1217
subst 1212 1208 1174 1216 1218
+ 98 417
+ 364 623
= 1220 1221
spec 1094 326 1095
spec 1222 1193 1223
subst 1207 1209 1175 1219 1224
refl 1203
law 1226
subst 1206 1202 1175 1225 1227
+ 98 388
+ 326 623
= 1229 1230
spec 1094 323 1095
spec 1231 1194 1232
subst 1201 1203 1176 1228 1233
+ 74 1186
+ 96 1235
+ 76 1190
+ 98 1237
= 1238 623
= 1237 1
+ 74 1185
+ 323 1241
+ 76 1189
+ 326 1243
= 1244 388
= 1243 1
+ 74 1184
+ 326 1247
+ 76 1183
+ 364 1249
= 1250 417
= 1249 1
+ 74 105
+ 73 1253
+ 76 74
+ 96 1255
= 1256 616
+ 1 76
= 638 1258
spec 15 74 95
spec 1259 105 1260
refl 1254
law 1262
subst 1257 1253 349 1261 1263
spec 804 105 805
subst 1252 1254 1193 1264 1265
refl 1248
law 1267
subst 1251 1247 1193 1266 1268
+ 76 417
+ 364 638
= 1270 1271
spec 777 326 778
spec 1272 1184 1273
subst 1246 1248 1194 1269 1274
refl 1242
law 1276
subst 1245 1241 1194 1275 1277
+ 76 388
+ 326 638
= 1279 1280
spec 777 323 778
spec 1281 1185 1282
subst 1240 1242 1195 1278 1283
refl 1236
law 1285
subst 1239 1235 1195 1284 1286
+ 1188 1
= 1288 794
+ 107 5
+ 1290 1
= 1291 1091
all 1292
spec 23 96 95
spec 1293 74 1294
spec 1289 1186 1295
subst 1192 1236 1196 1287 1296
subst 1192 1196 1176 1234 1297
+ 1183 140
+ 1188 294
= 1300 1288
= 294 1
+ 323 326
+ 1184 1303
+ 326 364
+ 1183 1305
= 1306 1
+ 326 105
+ 323 1308
+ 73 1309
+ 364 74
+ 326 1311
+ 96 1312
= 1313 1
+ 73 1308
+ 323 1315
+ 96 1311
+ 326 1317
= 1318 388
+ 96 417
+ 364 616
= 1320 1321
spec 1049 326 1050
spec 1322 105 1323
refl 1316
law 1325
subst 1319 1315 1185 1324 1326
+ 96 388
+ 326 616
= 1328 1329
spec 1049 323 1050
spec 1330 1308 1331
subst 1314 1316 1186 1327 1332
+ 105 1303
+ 73 1334
+ 74 1305
+ 96 1336
= 1337 616
= 1336 1
+ 105 326
+ 323 1340
+ 74 364
+ 326 1342
= 1343 388
+ 1 74
= 634 1345
spec 15 105 95
spec 1346 326 1347
refl 1341
law 1349
subst 1344 1340 1308 1348 1350
+ 74 388
+ 326 634
= 1352 1353
spec 641 323 642
spec 1354 326 1355
subst 1339 1341 1309 1351 1356
refl 1335
law 1358
subst 1338 1334 1309 1357 1359
+ 1183 1
= 1361 667
spec 1125 105 1126
spec 1362 1303 1363
subst 1307 1335 1310 1360 1364
subst 1307 1310 1186 1333 1365
+ 1184 139
+ 1183 293
= 1368 1361
= 293 1
+ 326 323
+ 1 364
= 417 1372
spec 15 326 95
spec 1373 323 1374
+ 326 101
+ 364 138
= 1377 417
= 134 324
spec 57 100 95
spec 1379 1 1380
refl 1376
law 1382
subst 1378 101 323 1381 1383
+ 1 138
= 293 1385
* 1 161
= 162 1387
spec 57 133 95
spec 1388 5 1389
refl 139
law 1391
subst 1386 138 326 1390 1392
subst 1370 1376 1371 1384 1393
subst 1370 1371 1303 1375 1394
refl 1367
law 1396
subst 1369 139 1303 1395 1397
+ 1 293
= 294 1399
spec 1346 73 1347
refl 140
law 1402
subst 1400 106 1184 1401 1403
subst 1302 1367 1304 1398 1404
subst 1302 1304 1186 1366 1405
refl 1299
law 1407
subst 1301 140 1186 1406 1408
+ 1 294
= 295 1410
spec 1259 96 1260
refl 141
law 1413
subst 1411 97 1183 1412 1414
subst 1182 1299 1187 1409 1415
subst 1182 1187 1176 1298 1416
refl 235
law 1418
subst 1181 141 1176 1417 1419
subst 1172 1177 0 1179 1420
refl 1168
law 1422
subst 1171 235 0 1421 1423
+ 1 313
= 314 1425
= 312 1
* 937 45
* 944 45
= 1429 1
* 324 45
* 936 45
+ 1431 1432
* 371 45
* 943 45
+ 1434 1435
= 1436 1
+ 324 1432
+ 371 1435
= 1439 413
= 1435 1
* 325 45
* 935 45
+ 1442 1443
* 328 45
* 942 45
+ 1445 1446
= 1447 1
+ 325 1443
+ 328 1446
= 1450 415
= 1446 1
* 81 45
* 355 45
+ 1453 1454
* 73 45
* 374 45
+ 1456 1457
= 1458 1
+ 81 1454
+ 73 1457
= 1461 609
= 1457 1
* 98 45
* 354 45
+ 1464 1465
* 107 45
* 373 45
+ 1467 1468
= 1469 1
+ 98 1465
+ 107 1468
= 1472 630
= 1468 1
* 76 45
+ 1467 1475
* 105 45
* 100 45
+ 1477 1478
= 1479 1
+ 107 1475
+ 105 1478
= 1482 632
spec 47 76 95
refl 1481
law 1485
subst 1483 1475 76 1484 1486
+ 1 1478
= 1479 1488
spec 47 107 95
refl 1476
law 1491
subst 1489 1467 107 1490 1492
subst 1480 1481 354 1487 1493
* 373 1
* 105 1
+ 1496 101
= 1495 1497
+ 74 5
* 1499 1
+ 84 50
= 1500 1501
all 1502
spec 71 107 95
spec 1503 76 1504
spec 1498 45 1505
subst 1474 1476 354 1494 1506
refl 1471
law 1508
subst 1473 1465 354 1507 1509
+ 1 1468
= 1469 1511
spec 47 98 95
refl 1466
law 1514
subst 1512 1464 98 1513 1515
subst 1470 1471 355 1510 1516
* 374 1
* 107 1
+ 1519 1495
= 1518 1520
+ 105 5
* 1522 1
+ 1496 50
= 1523 1524
all 1525
spec 71 98 95
spec 1526 354 1527
spec 1521 45 1528
subst 1463 1466 355 1517 1529
refl 1460
law 1531
subst 1462 1454 355 1530 1532
+ 1 1457
= 1458 1534
spec 47 81 95
refl 1455
law 1537
subst 1535 1453 81 1536 1538
subst 1459 1460 935 1533 1539
* 942 1
* 73 1
+ 1542 1518
= 1541 1543
+ 96 5
* 1545 1
* 96 1
+ 1547 50
= 1546 1548
all 1549
spec 71 81 95
spec 1550 355 1551
spec 1544 45 1552
subst 1452 1455 935 1540 1553
refl 1449
law 1555
subst 1451 1443 935 1554 1556
+ 1 1446
= 1447 1558
spec 47 325 95
refl 1444
law 1561
subst 1559 1442 325 1560 1562
subst 1448 1449 936 1557 1563
* 943 1
* 328 1
+ 1566 1541
= 1565 1567
+ 365 5
* 1569 1
* 365 1
+ 1571 50
= 1570 1572
all 1573
spec 71 325 95
spec 1574 935 1575
spec 1568 45 1576
subst 1441 1444 936 1564 1577
refl 1438
law 1579
subst 1440 1432 936 1578 1580
+ 1 1435
= 1436 1582
spec 47 324 95
refl 1433
law 1585
subst 1583 1431 324 1584 1586
subst 1437 1438 937 1581 1587
* 944 1
* 371 1
+ 1590 1565
= 1589 1591
* 17 177
+ 1593 5
* 1594 1
* 1593 1
+ 1596 50
= 1595 1597
all 1598
spec 71 324 95
spec 1599 936 1600
spec 1592 45 1601
subst 1430 1433 937 1588 1602
= 312 46
= 300 1
+ 81 107
+ 325 1606
+ 324 1607
+ 1188 1608
+ 107 100
+ 328 1184
+ 371 1611
+ 1610 1612
= 1613 1
+ 81 354
+ 325 1615
+ 324 1616
+ 98 1617
+ 73 373
+ 328 1619
+ 371 1620
+ 107 1621
= 1622 1
+ 98 1616
+ 324 1624
+ 107 1620
+ 371 1626
= 1627 413
= 1626 1
+ 98 1615
+ 325 1630
+ 107 1619
+ 328 1632
= 1633 415
+ 107 609
+ 73 630
= 1635 1636
+ 105 8
+ 5 632
= 1638 1639
all 1640
spec 34 98 95
spec 1641 81 1642
spec 1637 354 1643
refl 1631
law 1645
subst 1634 1630 935 1644 1646
+ 107 415
+ 328 630
= 1648 1649
spec 1641 325 1642
spec 1650 1615 1651
subst 1629 1631 936 1647 1652
refl 1625
law 1654
subst 1628 1624 936 1653 1655
+ 107 413
+ 371 630
= 1657 1658
spec 1641 324 1642
spec 1659 1616 1660
subst 1623 1625 937 1656 1661
+ 76 1608
+ 98 1663
+ 100 1612
+ 107 1665
= 1666 630
= 1665 1
+ 76 1607
+ 324 1669
+ 100 1611
+ 371 1671
= 1672 413
= 1671 1
+ 76 1606
+ 325 1675
+ 100 1184
+ 328 1677
= 1678 415
= 1677 1
+ 76 107
+ 81 1681
+ 100 105
+ 73 1683
= 1684 609
+ 1 100
= 774 1686
spec 15 76 95
spec 1687 107 1688
refl 1682
law 1690
subst 1685 1681 354 1689 1691
+ 100 609
+ 73 774
= 1693 1694
+ 133 8
+ 133 1
+ 5 1697
= 1696 1698
all 1699
spec 34 76 95
spec 1700 81 1701
spec 1695 107 1702
subst 1680 1682 1615 1692 1703
refl 1676
law 1705
subst 1679 1675 1615 1704 1706
+ 100 415
+ 328 774
= 1708 1709
spec 1700 325 1701
spec 1710 1606 1711
subst 1674 1676 1616 1707 1712
refl 1670
law 1714
subst 1673 1669 1616 1713 1715
+ 100 413
+ 371 774
= 1717 1718
spec 1700 324 1701
spec 1719 1607 1720
subst 1668 1670 1617 1716 1721
refl 1664
law 1723
subst 1667 1663 1617 1722 1724
+ 1610 1
+ 107 774
= 1726 1727
+ 1522 1
= 1729 1638
all 1730
spec 23 98 95
spec 1731 76 1732
spec 1728 1608 1733
subst 1614 1664 1618 1725 1734
subst 1614 1618 937 1662 1735
+ 1188 136
+ 1610 299
= 1738 1726
= 299 1
+ 324 325
+ 1606 1741
+ 371 328
+ 1184 1743
= 1744 1
+ 325 107
+ 324 1746
+ 81 1747
+ 328 105
+ 371 1749
+ 73 1750
= 1751 1
+ 81 1746
+ 324 1753
+ 73 1749
+ 371 1755
= 1756 413
+ 73 415
+ 328 609
= 1758 1759
+ 96 8
+ 5 616
= 1761 1762
all 1763
spec 34 81 95
spec 1764 325 1765
spec 1760 107 1766
refl 1754
law 1768
subst 1757 1753 1607 1767 1769
+ 73 413
+ 371 609
= 1771 1772
spec 1764 324 1765
spec 1773 1746 1774
subst 1752 1754 1608 1770 1775
+ 107 1741
+ 81 1777
+ 105 1743
+ 73 1779
= 1780 609
= 1779 1
+ 107 325
+ 324 1783
+ 105 328
+ 371 1785
= 1786 413
+ 1 105
= 632 1788
spec 15 107 95
spec 1789 325 1790
refl 1784
law 1792
subst 1787 1783 1746 1791 1793
+ 105 413
+ 371 632
= 1795 1796
+ 74 8
+ 5 634
= 1798 1799
all 1800
spec 34 107 95
spec 1801 324 1802
spec 1797 325 1803
subst 1782 1784 1747 1794 1804
refl 1778
law 1806
subst 1781 1777 1747 1805 1807
+ 1184 1
+ 73 632
= 1809 1810
+ 1545 1
= 1812 1761
all 1813
spec 23 81 95
spec 1814 107 1815
spec 1811 1741 1816
subst 1745 1778 1748 1808 1817
subst 1745 1748 1608 1776 1818
+ 1606 135
+ 1184 298
= 1821 1809
= 298 1
+ 325 324
+ 1 328
= 415 1825
spec 15 325 95
spec 1826 324 1827
+ 325 134
+ 328 166
= 1830 415
spec 1388 1 1389
refl 1829
law 1833
subst 1831 134 324 1832 1834
+ 1 166
= 298 1836
spec 1379 5 1380
refl 135
law 1839
subst 1837 109 325 1838 1840
subst 1823 1829 1824 1835 1841
subst 1823 1824 1741 1828 1842
refl 1820
law 1844
subst 1822 135 1741 1843 1845
+ 1 298
= 299 1847
spec 1789 81 1790
refl 136
law 1850
subst 1848 108 1606 1849 1851
subst 1740 1820 1742 1846 1852
subst 1740 1742 1608 1819 1853
refl 1737
law 1855
subst 1739 136 1608 1854 1856
+ 1 299
= 300 1858
spec 1687 98 1688
refl 137
law 1861
subst 1859 132 1188 1860 1862
subst 1605 1737 1609 1857 1863
subst 1605 1609 937 1736 1864
refl 234
law 1866
subst 1604 137 937 1865 1867
subst 1427 1428 937 1603 1868
refl 236
law 1870
subst 1426 234 937 1869 1871
subst 1164 1168 1165 1424 1872
subst 1164 1165 937 1167 1873
refl 1161
law 1875
subst 1163 236 937 1874 1876
+ 1 314
= 315 1878
= 311 1
+ 0 934
spec 3 934 95
+ 0 232
+ 0 310
= 1884 2
= 310 1
* 934 45
* 941 45
= 1888 1
* 327 45
* 933 45
+ 1890 1891
* 330 45
* 940 45
+ 1893 1894
= 1895 1
+ 327 1891
+ 330 1894
= 1898 464
= 1894 1
* 932 45
+ 1893 1901
* 372 45
* 939 45
+ 1903 1904
= 1905 1
+ 330 1901
+ 372 1904
= 1908 602
= 1904 1
* 96 45
+ 1456 1911
+ 1911 1464
= 1913 1
+ 73 1911
+ 96 1464
= 1916 616
spec 47 96 95
refl 1915
law 1919
subst 1917 1911 96 1918 1920
+ 1 1464
= 1913 1922
spec 47 73 95
refl 1912
law 1925
subst 1923 1456 73 1924 1926
subst 1914 1915 932 1921 1927
* 939 1
* 98 1
+ 1547 1930
= 1929 1931
* 1122 1
+ 1930 50
= 1933 1934
all 1935
spec 71 73 95
spec 1936 96 1937
spec 1932 45 1938
subst 1910 1912 932 1928 1939
refl 1907
law 1941
subst 1909 1901 932 1940 1942
+ 1 1904
= 1905 1944
spec 47 330 95
refl 1902
law 1947
subst 1945 1893 330 1946 1948
subst 1906 1907 933 1943 1949
* 940 1
* 372 1
+ 1952 1929
= 1951 1953
* 1137 1
* 999 1
+ 1956 50
= 1955 1957
all 1958
spec 71 330 95
spec 1959 932 1960
spec 1954 45 1961
subst 1900 1902 933 1950 1962
refl 1897
law 1964
subst 1899 1891 933 1963 1965
+ 1 1894
= 1895 1967
spec 47 327 95
refl 1892
law 1970
subst 1968 1890 327 1969 1971
subst 1896 1897 934 1966 1972
* 941 1
* 330 1
+ 1975 1951
= 1974 1976
* 1152 1
+ 1952 50
= 1978 1979
all 1980
spec 71 327 95
spec 1981 933 1982
spec 1977 45 1983
subst 1889 1892 934 1973 1984
= 310 46
= 283 1
+ 330 73
+ 327 1988
+ 96 1989
+ 372 96
+ 330 1991
+ 98 1992
= 1993 1
+ 96 1988
+ 327 1995
+ 98 1991
+ 330 1997
= 1998 464
= 1997 1
+ 96 73
+ 330 2001
+ 98 96
+ 372 2003
= 2004 602
+ 1 98
= 623 2006
spec 15 96 95
spec 2007 73 2008
refl 2002
law 2010
subst 2005 2001 932 2009 2011
+ 98 602
+ 372 623
= 2013 2014
spec 1094 330 1095
spec 2015 73 2016
subst 2000 2002 933 2012 2017
refl 1996
law 2019
subst 1999 1995 933 2018 2020
+ 98 464
+ 330 623
= 2022 2023
spec 1094 327 1095
spec 2024 1988 2025
subst 1994 1996 934 2021 2026
= 283 623
= 282 1
+ 327 330
+ 73 2030
+ 330 372
+ 96 2032
= 2033 1
+ 73 330
+ 327 2035
+ 96 372
+ 330 2037
= 2038 464
+ 1 96
= 616 2040
spec 15 73 95
spec 2041 330 2042
refl 2036
law 2044
subst 2039 2035 1988 2043 2045
+ 96 464
+ 330 616
= 2047 2048
spec 1049 327 1050
spec 2049 330 2050
subst 2034 2036 1989 2046 2051
= 282 616
= 281 1
+ 330 327
+ 1 372
= 602 2056
spec 15 330 95
spec 2057 327 2058
+ 330 228
+ 372 227
= 2061 602
spec 1379 17 1380
refl 2060
law 2064
subst 2062 228 327 2063 2065
+ 1 227
= 281 2067
spec 1388 82 1389
refl 229
law 2070
subst 2068 227 330 2069 2071
subst 2054 2060 2055 2066 2072
subst 2054 2055 2030 2059 2073
refl 230
law 2075
subst 2053 229 2030 2074 2076
subst 2029 2031 1989 2052 2077
refl 231
law 2079
subst 2028 230 1989 2078 2080
subst 1987 1990 934 2027 2081
refl 232
law 2083
subst 1986 231 934 2082 2084
subst 1886 1887 934 1985 2085
refl 1883
law 2087
subst 1885 232 934 2086 2088
+ 1 310
= 311 2090
= 309 1
+ 81 98
+ 329 2093
+ 328 2094
* 2095 0
mul0 2095
law 2097
= 309 1180
= 289 1
+ 329 81
+ 328 2101
+ 98 2102
+ 366 73
+ 365 2104
+ 107 2105
= 2106 1
+ 98 2101
+ 328 2108
+ 107 2104
+ 365 2110
= 2111 466
= 2110 1
+ 98 81
+ 329 2114
+ 107 73
+ 366 2116
= 2117 523
+ 1 107
= 630 2119
spec 15 98 95
spec 2120 81 2121
refl 2115
law 2123
subst 2118 2114 2093 2122 2124
+ 107 523
+ 366 630
= 2126 2127
spec 1641 329 1642
spec 2128 81 2129
subst 2113 2115 2094 2125 2130
refl 2109
law 2132
subst 2112 2108 2094 2131 2133
+ 107 466
+ 365 630
= 2135 2136
spec 1641 328 1642
spec 2137 2101 2138
subst 2107 2109 2095 2134 2139
= 289 630
= 288 1
+ 328 329
+ 81 2143
+ 365 366
+ 73 2145
= 2146 1
+ 81 329
+ 328 2148
+ 73 366
+ 365 2150
= 2151 466
+ 1 73
= 609 2153
spec 15 81 95
spec 2154 329 2155
refl 2149
law 2157
subst 2152 2148 2101 2156 2158
+ 73 466
+ 365 609
= 2160 2161
spec 1764 328 1765
spec 2162 329 2163
subst 2147 2149 2102 2159 2164
= 288 609
= 287 1
+ 329 328
+ 1 366
= 523 2169
spec 15 329 95
spec 2170 328 2171
+ 329 222
+ 366 286
= 2174 523
spec 1388 17 1389
refl 2173
law 2177
subst 2175 222 328 2176 2178
+ 1 286
= 287 2180
spec 1379 82 1380
refl 223
law 2183
subst 2181 221 329 2182 2184
subst 2167 2173 2168 2179 2185
subst 2167 2168 2143 2172 2186
refl 224
law 2188
subst 2166 223 2143 2187 2189
subst 2142 2144 2102 2165 2190
refl 225
law 2192
subst 2141 224 2102 2191 2193
subst 2100 2103 2095 2140 2194
refl 226
law 2196
subst 2099 225 2095 2195 2197
subst 2092 2096 0 2098 2198
refl 233
law 2200
subst 2091 226 0 2199 2201
subst 1880 1883 1881 2089 2202
subst 1880 1881 934 1882 2203
subst 1879 233 934 2204 318
subst 931 1161 938 1877 2205
subst 931 938 362 1160 2206
refl 928
law 2208
subst 930 237 362 2207 2209
+ 1 315
= 346 2211
= 258 1
+ 329 105
+ 328 2214
+ 326 2215
+ 323 2216
+ 74 2217
+ 366 74
+ 365 2219
+ 364 2220
+ 326 2221
+ 76 2222
= 2223 1
+ 74 2216
+ 323 2225
+ 76 2221
+ 326 2227
= 2228 388
= 2227 1
+ 74 2215
+ 326 2231
+ 76 2220
+ 364 2233
= 2234 417
= 2233 1
+ 74 2214
+ 328 2237
+ 76 2219
+ 365 2239
= 2240 466
= 2239 1
+ 329 1253
+ 366 1255
= 2244 523
refl 2243
law 2246
subst 2245 1253 349 1261 2247
+ 76 523
+ 366 638
= 2249 2250
spec 777 329 778
spec 2251 105 2252
subst 2242 2243 350 2248 2253
refl 2238
law 2255
subst 2241 2237 350 2254 2256
+ 76 466
+ 365 638
= 2258 2259
spec 777 328 778
spec 2260 2214 2261
subst 2236 2238 351 2257 2262
refl 2232
law 2264
subst 2235 2231 351 2263 2265
spec 1272 2215 1273
subst 2230 2232 352 2266 2267
refl 2226
law 2269
subst 2229 2225 352 2268 2270
spec 1281 2216 1282
subst 2224 2226 353 2271 2272
= 258 638
= 257 1
+ 326 2143
+ 323 2276
+ 105 2277
+ 364 2145
+ 326 2279
+ 74 2280
= 2281 1
+ 105 2276
+ 323 2283
+ 74 2279
+ 326 2285
= 2286 388
= 2285 1
+ 105 2143
+ 326 2289
+ 74 2145
+ 364 2291
= 2292 417
= 2291 1
+ 105 329
+ 328 2295
+ 74 366
+ 365 2297
= 2298 466
spec 1346 329 1347
refl 2296
law 2301
subst 2299 2295 2214 2300 2302
+ 74 466
+ 365 634
= 2304 2305
spec 641 328 642
spec 2306 329 2307
subst 2294 2296 2215 2303 2308
refl 2290
law 2310
subst 2293 2289 2215 2309 2311
+ 74 417
+ 364 634
= 2313 2314
spec 641 326 642
spec 2315 2143 2316
subst 2288 2290 2216 2312 2317
refl 2284
law 2319
subst 2287 2283 2216 2318 2320
spec 1354 2276 1355
subst 2282 2284 2217 2321 2322
= 257 634
= 256 1
+ 326 328
+ 323 329
+ 2326 2327
+ 364 365
+ 326 366
+ 2329 2330
= 2331 1
+ 323 2143
+ 326 2333
+ 364 388
+ 326 417
= 2335 2336
spec 425 323 426
spec 2337 2143 2338
+ 328 2327
+ 326 2340
+ 365 2330
+ 364 2342
= 2343 417
+ 365 388
+ 326 466
= 2345 2346
spec 474 323 475
spec 2347 329 2348
refl 2341
law 2350
subst 2344 2340 2333 2349 2351
+ 2329 1
+ 364 466
= 2353 2354
spec 907 328 908
spec 2355 2327 2356
subst 2332 2341 2334 2352 2357
subst 2332 2334 2277 2339 2358
+ 2326 215
+ 2329 255
= 2361 2353
= 255 1
+ 1 82
* 100 2364
+ 5 81
* 133 2366
= 2367 1
+ 101 221
+ 138 285
= 2370 1
+ 323 221
+ 326 285
= 2373 388
refl 2372
law 2375
subst 2374 221 329 2182 2376
+ 1 285
= 2370 2378
refl 2369
law 2380
subst 2379 101 323 1381 2381
subst 2371 2372 2327 2377 2382
* 133 8
+ 138 134
= 2384 2385
* 161 8
+ 166 162
= 2387 2388
all 2389
spec 65 100 95
spec 2390 1 2391
spec 2386 82 2392
subst 2368 2369 2327 2383 2393
= 255 134
+ 81 1
+ 1 81
= 2396 2397
spec 15 82 95
spec 2398 1 2399
refl 215
law 2401
subst 2395 209 2364 2400 2402
subst 2363 2365 2327 2394 2403
refl 2360
law 2405
subst 2362 215 2327 2404 2406
+ 1 255
= 256 2408
= 198 1
+ 138 222
+ 292 286
= 2412 1
+ 326 222
+ 364 286
= 2415 417
refl 2414
law 2417
subst 2416 222 328 2176 2418
= 2412 2180
refl 2411
law 2421
subst 2420 138 326 1390 2422
subst 2413 2414 2326 2419 2423
* 161 25
+ 292 162
= 2425 2426
* 177 8
+ 182 178
= 2428 2429
all 2430
spec 65 133 95
spec 2431 5 2432
spec 2427 17 2433
subst 2410 2411 2326 2424 2434
refl 216
law 2436
subst 2409 214 2326 2435 2437
subst 2325 2360 2328 2407 2438
subst 2325 2328 2277 2359 2439
refl 217
law 2441
subst 2324 216 2277 2440 2442
subst 2275 2278 2217 2323 2443
refl 218
law 2445
subst 2274 217 2217 2444 2446
subst 2213 2218 353 2273 2447
refl 306
law 2449
subst 2212 218 353 2448 2450
subst 348 928 363 2210 2451
subst 348 363 345 927 2452
subst 347 306 345 2453 2450
+ 330 354
+ 327 2455
+ 325 2456
+ 324 2457
+ 98 349
+ 96 2459
+ 73 2460
+ 81 2461
+ 329 2462
+ 328 2463
+ 326 2464
+ 323 2465
+ 2458 2466
+ 372 373
+ 330 2468
+ 328 2469
+ 371 2470
+ 366 562
+ 365 2472
+ 364 2473
+ 326 2474
+ 2471 2475
= 2476 1
+ 323 343
+ 324 2478
+ 371 388
+ 326 413
= 2480 2481
+ 1593 8
+ 1593 1
+ 5 2484
= 2483 2485
all 2486
spec 34 324 95
spec 2487 323 2488
spec 2482 343 2489
+ 2457 2466
+ 324 2491
+ 2470 2475
+ 371 2493
= 2494 413
= 2493 1
+ 323 342
+ 325 2497
+ 328 388
+ 326 415
= 2499 2500
+ 365 8
+ 5 466
= 2502 2503
all 2504
spec 34 325 95
spec 2505 323 2506
spec 2501 342 2507
+ 2456 2466
+ 325 2509
+ 2469 2475
+ 328 2511
= 2512 415
= 2511 1
+ 326 340
+ 323 2515
+ 327 2516
+ 364 403
+ 326 2518
+ 330 2519
= 2520 1
+ 327 2515
+ 323 2522
+ 330 2518
+ 326 2524
= 2525 388
+ 330 417
+ 364 464
= 2527 2528
spec 965 326 966
spec 2529 340 2530
refl 2523
law 2532
subst 2526 2522 342 2531 2533
+ 330 388
+ 326 464
= 2535 2536
spec 965 323 966
spec 2537 2515 2538
subst 2521 2523 2497 2534 2539
+ 2455 2466
+ 327 2541
+ 2468 2475
+ 330 2543
= 2544 464
= 2543 1
+ 329 337
+ 328 2547
+ 326 2548
+ 323 2549
+ 330 2550
+ 366 400
+ 365 2552
+ 364 2553
+ 326 2554
+ 372 2555
= 2556 1
+ 330 2549
+ 323 2558
+ 372 2554
+ 326 2560
= 2561 388
= 2560 1
+ 330 2548
+ 326 2564
+ 372 2553
+ 364 2566
= 2567 417
= 2566 1
+ 330 2547
+ 328 2570
+ 372 2552
+ 365 2572
= 2573 466
+ 372 523
+ 366 602
= 2575 2576
spec 1004 329 1005
spec 2577 337 2578
refl 2571
law 2580
subst 2574 2570 339 2579 2581
+ 372 466
+ 365 602
= 2583 2584
spec 1004 328 1005
spec 2585 2547 2586
subst 2569 2571 340 2582 2587
refl 2565
law 2589
subst 2568 2564 340 2588 2590
+ 372 417
+ 364 602
= 2592 2593
spec 1004 326 1005
spec 2594 2548 2595
subst 2563 2565 2515 2591 2596
refl 2559
law 2598
subst 2562 2558 2515 2597 2599
+ 372 388
+ 326 602
= 2601 2602
spec 1004 323 1005
spec 2603 2549 2604
subst 2557 2559 2516 2600 2605
+ 354 2466
+ 330 2607
+ 373 2475
+ 372 2609
= 2610 602
= 2609 1
+ 98 332
+ 96 2613
+ 73 2614
+ 81 2615
+ 329 2616
+ 328 2617
+ 326 2618
+ 323 2619
+ 107 2620
+ 107 395
+ 98 2622
+ 96 2623
+ 73 2624
+ 366 2625
+ 365 2626
+ 364 2627
+ 326 2628
+ 105 2629
= 2630 1
+ 107 2619
+ 323 2632
+ 105 2628
+ 326 2634
= 2635 388
= 2634 1
+ 107 2618
+ 326 2638
+ 105 2627
+ 364 2640
= 2641 417
= 2640 1
+ 107 2617
+ 328 2644
+ 105 2626
+ 365 2646
= 2647 466
= 2646 1
+ 107 2616
+ 329 2650
+ 105 2625
+ 366 2652
= 2653 523
= 2652 1
+ 107 2615
+ 81 2656
+ 105 2624
+ 73 2658
= 2659 609
= 2658 1
+ 107 2614
+ 73 2662
+ 105 2623
+ 96 2664
= 2665 616
= 2664 1
+ 107 2613
+ 96 2668
+ 105 2622
+ 98 2670
= 2671 623
+ 105 630
+ 107 632
= 2673 2674
spec 1801 98 1802
spec 2675 332 2676
refl 2669
law 2678
subst 2672 2668 334 2677 2679
+ 105 623
+ 98 632
= 2681 2682
spec 1801 96 1802
spec 2683 2613 2684
subst 2667 2669 335 2680 2685
refl 2663
law 2687
subst 2666 2662 335 2686 2688
+ 105 616
+ 96 632
= 2690 2691
spec 1801 73 1802
spec 2692 2614 2693
subst 2661 2663 336 2689 2694
refl 2657
law 2696
subst 2660 2656 336 2695 2697
+ 105 609
= 2699 1810
spec 1801 81 1802
spec 2700 2615 2701
subst 2655 2657 337 2698 2702
refl 2651
law 2704
subst 2654 2650 337 2703 2705
+ 105 523
+ 366 632
= 2707 2708
spec 1801 329 1802
spec 2709 2616 2710
subst 2649 2651 2547 2706 2711
refl 2645
law 2713
subst 2648 2644 2547 2712 2714
+ 105 466
+ 365 632
= 2716 2717
spec 1801 328 1802
spec 2718 2617 2719
subst 2643 2645 2548 2715 2720
refl 2639
law 2722
subst 2642 2638 2548 2721 2723
+ 105 417
+ 364 632
= 2725 2726
spec 1801 326 1802
spec 2727 2618 2728
subst 2637 2639 2549 2724 2729
refl 2633
law 2731
subst 2636 2632 2549 2730 2732
+ 105 388
+ 326 632
= 2734 2735
spec 1801 323 1802
spec 2736 2619 2737
subst 2631 2633 2550 2733 2738
+ 76 2466
+ 107 2740
+ 100 2475
+ 105 2742
= 2743 632
= 2742 1
+ 76 2465
+ 323 2746
+ 100 2474
+ 326 2748
= 2749 388
= 2748 1
+ 76 2464
+ 326 2752
+ 100 2473
+ 364 2754
= 2755 417
= 2754 1
+ 76 2463
+ 328 2758
+ 100 2472
+ 365 2760
= 2761 466
= 2760 1
+ 76 2462
+ 329 2764
+ 100 562
+ 366 2766
= 2767 523
= 2766 1
+ 76 2461
+ 81 2770
+ 100 561
+ 73 2772
= 2773 609
= 2772 1
+ 76 2460
+ 73 2776
+ 100 560
+ 96 2778
= 2779 616
= 2778 1
+ 76 2459
+ 96 2782
+ 100 559
+ 98 2784
= 2785 623
= 2784 1
+ 76 349
+ 98 2788
+ 100 331
+ 107 2790
= 2791 630
= 2790 1
+ 105 1255
+ 100 76
+ 74 2795
= 2796 634
spec 1687 74 1688
refl 2794
law 2799
subst 2797 1255 331 2798 2800
+ 100 634
+ 74 774
= 2802 2803
spec 1700 105 1701
spec 2804 74 2805
subst 2793 2794 332 2801 2806
refl 2789
law 2808
subst 2792 2788 332 2807 2809
+ 100 630
= 2811 1727
spec 1700 98 1701
spec 2812 349 2813
subst 2787 2789 2613 2810 2814
refl 2783
law 2816
subst 2786 2782 2613 2815 2817
+ 100 623
+ 98 774
= 2819 2820
spec 1700 96 1701
spec 2821 2459 2822
subst 2781 2783 2614 2818 2823
refl 2777
law 2825
subst 2780 2776 2614 2824 2826
+ 100 616
+ 96 774
= 2828 2829
spec 1700 73 1701
spec 2830 2460 2831
subst 2775 2777 2615 2827 2832
refl 2771
law 2834
subst 2774 2770 2615 2833 2835
spec 1695 2461 1702
subst 2769 2771 2616 2836 2837
refl 2765
law 2839
subst 2768 2764 2616 2838 2840
+ 100 523
+ 366 774
= 2842 2843
spec 1700 329 1701
spec 2844 2462 2845
subst 2763 2765 2617 2841 2846
refl 2759
law 2848
subst 2762 2758 2617 2847 2849
+ 100 466
+ 365 774
= 2851 2852
spec 1700 328 1701
spec 2853 2463 2854
subst 2757 2759 2618 2850 2855
refl 2753
law 2857
subst 2756 2752 2618 2856 2858
+ 100 417
+ 364 774
= 2860 2861
spec 1700 326 1701
spec 2862 2464 2863
subst 2751 2753 2619 2859 2864
refl 2747
law 2866
subst 2750 2746 2619 2865 2867
+ 100 388
+ 326 774
= 2869 2870
spec 1700 323 1701
spec 2871 2465 2872
subst 2745 2747 2620 2868 2873
refl 2741
law 2875
subst 2744 2740 2620 2874 2876
+ 373 1
+ 105 774
= 2878 2879
+ 1499 1
= 2881 1798
all 2882
spec 23 107 95
spec 2883 76 2884
spec 2880 2466 2885
subst 2612 2741 2621 2877 2886
subst 2612 2621 2550 2739 2887
refl 2608
law 2889
subst 2611 2607 2550 2888 2890
+ 2468 1
+ 372 2878
= 2892 2893
spec 1140 354 1141
spec 2894 2466 2895
subst 2546 2608 2551 2891 2896
subst 2546 2551 2516 2606 2897
refl 2542
law 2899
subst 2545 2541 2516 2898 2900
+ 2469 1
+ 330 2892
= 2902 2903
spec 1155 2455 1156
spec 2904 2466 2905
subst 2514 2542 2517 2901 2906
subst 2514 2517 2497 2540 2907
refl 2510
law 2909
subst 2513 2509 2497 2908 2910
+ 2470 1
+ 328 2902
= 2912 2913
+ 1569 1
= 2915 2502
all 2916
spec 23 325 95
spec 2917 2456 2918
spec 2914 2466 2919
subst 2496 2510 2498 2911 2920
subst 2496 2498 2478 2508 2921
refl 2492
law 2923
subst 2495 2491 2478 2922 2924
+ 2471 1
+ 371 2912
= 2926 2927
+ 1594 1
= 2929 2483
all 2930
spec 23 324 95
spec 2931 2457 2932
spec 2928 2466 2933
subst 2477 2492 2479 2925 2934
subst 2477 2479 345 2490 2935
+ 2458 244
+ 2471 303
= 2938 2926
= 303 1
+ 2095 1176
+ 73 107
+ 366 2942
+ 365 2943
+ 98 331
+ 96 2945
+ 364 2946
+ 326 2947
+ 2944 2948
= 2949 1
+ 326 2463
+ 323 2951
+ 328 2952
+ 364 2472
+ 326 2954
+ 365 2955
= 2956 1
+ 328 2951
+ 323 2958
+ 365 2954
+ 326 2960
= 2961 388
+ 365 417
= 2963 2354
spec 474 326 475
spec 2964 2463 2965
refl 2959
law 2967
subst 2962 2958 2465 2966 2968
spec 2347 2951 2348
subst 2957 2959 2466 2969 2970
+ 2094 1176
+ 328 2972
+ 2943 2948
+ 365 2974
= 2975 466
= 2974 1
+ 326 2462
+ 323 2978
+ 329 2979
+ 364 562
+ 326 2981
+ 366 2982
= 2983 1
+ 329 2978
+ 323 2985
+ 366 2981
+ 326 2987
= 2988 388
+ 366 417
+ 364 523
= 2990 2991
spec 531 326 532
spec 2992 2462 2993
refl 2986
law 2995
subst 2989 2985 2951 2994 2996
+ 366 388
+ 326 523
= 2998 2999
spec 531 323 532
spec 3000 2978 3001
subst 2984 2986 2952 2997 3002
+ 2093 1176
+ 329 3004
+ 2942 2948
+ 366 3006
= 3007 523
= 3006 1
+ 326 2461
+ 323 3010
+ 81 3011
+ 364 561
+ 326 3013
+ 73 3014
= 3015 1
+ 81 3010
+ 323 3017
+ 73 3013
+ 326 3019
= 3020 388
+ 73 417
+ 364 609
= 3022 3023
spec 1764 326 1765
spec 3024 2461 3025
refl 3018
law 3027
subst 3021 3017 2978 3026 3028
+ 73 388
+ 326 609
= 3030 3031
spec 1764 323 1765
spec 3032 3010 3033
subst 3016 3018 2979 3029 3034
+ 98 1176
+ 81 3036
+ 107 2948
+ 73 3038
= 3039 609
= 3038 1
+ 98 1175
+ 323 3042
+ 107 2947
+ 326 3044
= 3045 388
= 3044 1
+ 98 1174
+ 326 3048
+ 107 2946
+ 364 3050
= 3051 417
= 3050 1
+ 98 1173
+ 73 3054
+ 107 2945
+ 96 3056
= 3057 616
+ 107 623
+ 98 630
= 3059 3060
spec 1641 96 1642
spec 3061 349 3062
refl 3055
law 3064
subst 3058 3054 2460 3063 3065
+ 107 616
+ 96 630
= 3067 3068
spec 1641 73 1642
spec 3069 1173 3070
subst 3053 3055 2461 3066 3071
refl 3049
law 3073
subst 3052 3048 2461 3072 3074
+ 107 417
+ 364 630
= 3076 3077
spec 1641 326 1642
spec 3078 1174 3079
subst 3047 3049 3010 3075 3080
refl 3043
law 3082
subst 3046 3042 3010 3081 3083
+ 107 388
+ 326 630
= 3085 3086
spec 1641 323 1642
spec 3087 1175 3088
subst 3041 3043 3011 3084 3089
refl 3037
law 3091
subst 3040 3036 3011 3090 3092
+ 2942 1
= 3094 1636
spec 1814 98 1815
spec 3095 1176 3096
subst 3009 3037 3012 3093 3097
subst 3009 3012 2979 3035 3098
refl 3005
law 3100
subst 3008 3004 2979 3099 3101
+ 2943 1
+ 366 3094
= 3103 3104
spec 877 2093 878
spec 3105 1176 3106
subst 2977 3005 2980 3102 3107
subst 2977 2980 2952 3003 3108
refl 2973
law 3110
subst 2976 2972 2952 3109 3111
+ 2944 1
+ 365 3103
= 3113 3114
spec 892 2094 893
spec 3115 1176 3116
subst 2950 2973 2953 3112 3117
subst 2950 2953 2466 2971 3118
+ 2095 243
+ 2944 302
= 3121 3113
= 302 1
+ 1176 0
add0 1176
law 3125
+ 1176 242
+ 2948 301
+ 2948 1
= 3128 3129
= 301 1
* 937 0
mul0 937
law 3133
= 301 1180
refl 242
law 3136
subst 3135 137 937 1865 3137
subst 3131 3132 0 3134 3138
refl 3127
law 3140
subst 3130 242 0 3139 3141
+ 1 301
= 302 3143
= 296 1
* 1176 45
* 2948 45
= 3147 1
* 323 45
* 1175 45
+ 3149 3150
* 326 45
* 2947 45
+ 3152 3153
= 3154 1
+ 323 3150
+ 326 3153
= 3157 388
= 3153 1
* 1174 45
+ 3152 3160
* 364 45
* 2946 45
+ 3162 3163
= 3164 1
+ 326 3160
+ 364 3163
= 3167 417
= 3163 1
* 1173 45
+ 1456 3170
* 2945 45
+ 1911 3172
= 3173 1
+ 73 3170
+ 96 3172
= 3176 616
= 3172 1
* 349 45
+ 1911 3179
* 331 45
+ 1464 3181
= 3182 1
+ 96 3179
+ 98 3181
= 3185 623
= 3181 1
* 74 45
+ 1477 3188
+ 3188 1475
= 3190 1
+ 105 3188
+ 74 1475
= 3193 634
spec 47 74 95
refl 3192
law 3196
subst 3194 3188 74 3195 3197
+ 1 1475
= 3190 3199
spec 47 105 95
refl 3189
law 3202
subst 3200 1477 105 3201 3203
subst 3191 3192 349 3198 3204
* 331 1
+ 84 77
= 3206 3207
* 859 1
+ 77 50
= 3209 3210
all 3211
spec 71 105 95
spec 3212 74 3213
spec 3208 45 3214
subst 3187 3189 349 3205 3215
refl 3184
law 3217
subst 3186 3179 349 3216 3218
+ 1 3181
= 3182 3220
refl 3180
law 3222
subst 3221 1911 96 1918 3223
subst 3183 3184 1173 3219 3224
* 2945 1
+ 1930 3206
= 3226 3227
* 1290 1
+ 1519 50
= 3229 3230
all 3231
spec 71 96 95
spec 3232 349 3233
spec 3228 45 3234
subst 3178 3180 1173 3225 3235
refl 3175
law 3237
subst 3177 3170 1173 3236 3238
+ 1 3172
= 3173 3240
refl 3171
law 3242
subst 3241 1456 73 1924 3243
subst 3174 3175 1174 3239 3244
* 2946 1
+ 1547 3226
= 3246 3247
spec 1936 1173 1937
spec 3248 45 3249
subst 3169 3171 1174 3245 3250
refl 3166
law 3252
subst 3168 3160 1174 3251 3253
+ 1 3163
= 3164 3255
spec 47 326 95
refl 3161
law 3258
subst 3256 3152 326 3257 3259
subst 3165 3166 1175 3254 3260
* 2947 1
* 364 1
+ 3263 3246
= 3262 3264
* 904 1
* 420 1
+ 3267 50
= 3266 3268
all 3269
spec 71 326 95
spec 3270 1174 3271
spec 3265 45 3272
subst 3159 3161 1175 3261 3273
refl 3156
law 3275
subst 3158 3150 1175 3274 3276
+ 1 3153
= 3154 3278
spec 47 323 95
refl 3151
law 3281
subst 3279 3149 323 3280 3282
subst 3155 3156 1176 3277 3283
* 2948 1
* 326 1
+ 3286 3262
= 3285 3287
* 919 1
+ 3263 50
= 3289 3290
all 3291
spec 71 323 95
spec 3292 1175 3293
spec 3288 45 3294
subst 3148 3151 1176 3284 3295
= 296 46
refl 241
law 3298
subst 3297 141 1176 1417 3299
subst 3145 3146 1176 3296 3300
refl 243
law 3302
subst 3144 241 1176 3301 3303
subst 3123 3127 3124 3142 3304
subst 3123 3124 1176 3126 3305
refl 3120
law 3307
subst 3122 243 1176 3306 3308
+ 1 302
= 303 3310
= 291 1
+ 0 2095
spec 3 2095 95
+ 0 239
+ 0 290
= 3316 2
= 290 1
* 2095 45
* 2944 45
= 3320 1
* 2094 45
+ 1445 3322
* 365 45
* 2943 45
+ 3324 3325
= 3326 1
+ 328 3322
+ 365 3325
= 3329 466
= 3325 1
* 329 45
* 2093 45
+ 3332 3333
* 366 45
* 2942 45
+ 3335 3336
= 3337 1
+ 329 3333
+ 366 3336
= 3340 523
= 3336 1
+ 1453 1464
+ 1456 1467
= 3344 1
+ 81 1464
+ 73 1467
= 3347 609
refl 3346
law 3349
subst 3348 1464 98 1513 3350
+ 1 1467
= 3344 3352
refl 3343
law 3354
subst 3353 1453 81 1536 3355
subst 3345 3346 2093 3351 3356
* 2942 1
+ 1542 1519
= 3358 3359
spec 1550 98 1551
spec 3360 45 3361
subst 3342 3343 2093 3357 3362
refl 3339
law 3364
subst 3341 3333 2093 3363 3365
+ 1 3336
= 3337 3367
spec 47 329 95
refl 3334
law 3370
subst 3368 3332 329 3369 3371
subst 3338 3339 2094 3366 3372
* 2943 1
* 366 1
+ 3375 3358
= 3374 3376
* 874 1
* 526 1
+ 3379 50
= 3378 3380
all 3381
spec 71 329 95
spec 3382 2093 3383
spec 3377 45 3384
subst 3331 3334 2094 3373 3385
refl 3328
law 3387
subst 3330 3322 2094 3386 3388
+ 1 3325
= 3326 3390
spec 47 328 95
refl 3323
law 3393
subst 3391 1445 328 3392 3394
subst 3327 3328 2095 3389 3395
* 2944 1
+ 1571 3374
= 3397 3398
* 889 1
* 469 1
+ 3401 50
= 3400 3402
all 3403
spec 71 328 95
spec 3404 2094 3405
spec 3399 45 3406
subst 3321 3323 2095 3396 3407
= 290 46
refl 239
law 3410
subst 3409 225 2095 2195 3411
subst 3318 3319 2095 3408 3412
refl 3315
law 3414
subst 3317 239 2095 3413 3415
+ 1 290
= 291 3417
= 284 1
* 934 0
mul0 934
law 3421
= 284 1180
refl 238
law 3424
subst 3423 231 934 2082 3425
subst 3419 3420 0 3422 3426
refl 240
law 3428
subst 3418 238 0 3427 3429
subst 3312 3315 3313 3416 3430
subst 3312 3313 2095 3314 3431
refl 244
law 3433
subst 3311 240 2095 3432 3434
subst 2940 3120 2941 3309 3435
subst 2940 2941 2466 3119 3436
refl 2937
law 3438
subst 2939 244 2466 3437 3439
+ 1 303
= 304 3441
= 253 1
+ 330 107
+ 327 3444
+ 325 3445
+ 324 3446
+ 76 3447
+ 372 105
+ 330 3449
+ 328 3450
+ 371 3451
+ 100 3452
= 3453 1
+ 76 3446
+ 324 3455
+ 100 3451
+ 371 3457
= 3458 413
= 3457 1
+ 76 3445
+ 325 3461
+ 100 3450
+ 328 3463
= 3464 415
= 3463 1
+ 76 3444
+ 327 3467
+ 100 3449
+ 330 3469
= 3470 464
= 3469 1
+ 330 1681
+ 372 1683
= 3474 602
refl 3473
law 3476
subst 3475 1681 354 1689 3477
+ 100 602
+ 372 774
= 3479 3480
spec 1700 330 1701
spec 3481 107 3482
subst 3472 3473 2455 3478 3483
refl 3468
law 3485
subst 3471 3467 2455 3484 3486
+ 100 464
+ 330 774
= 3488 3489
spec 1700 327 1701
spec 3490 3444 3491
subst 3466 3468 2456 3487 3492
refl 3462
law 3494
subst 3465 3461 2456 3493 3495
spec 1710 3445 1711
subst 3460 3462 2457 3496 3497
refl 3456
law 3499
subst 3459 3455 2457 3498 3500
spec 1719 3446 1720
subst 3454 3456 2458 3501 3502
= 253 774
= 252 1
+ 325 2030
+ 324 3506
+ 107 3507
+ 328 2032
+ 371 3509
+ 105 3510
= 3511 1
+ 107 3506
+ 324 3513
+ 105 3509
+ 371 3515
= 3516 413
= 3515 1
+ 107 2030
+ 325 3519
+ 105 2032
+ 328 3521
= 3522 415
= 3521 1
+ 107 330
+ 327 3525
+ 105 372
+ 330 3527
= 3528 464
spec 1789 330 1790
refl 3526
law 3531
subst 3529 3525 3444 3530 3532
+ 105 464
+ 330 632
= 3534 3535
spec 1801 327 1802
spec 3536 330 3537
subst 3524 3526 3445 3533 3538
refl 3520
law 3540
subst 3523 3519 3445 3539 3541
+ 105 415
+ 328 632
= 3543 3544
spec 1801 325 1802
spec 3545 2030 3546
subst 3518 3520 3446 3542 3547
refl 3514
law 3549
subst 3517 3513 3446 3548 3550
spec 1797 3506 1803
subst 3512 3514 3447 3551 3552
= 252 632
= 251 1
+ 325 327
+ 324 330
+ 3556 3557
+ 328 330
+ 371 372
+ 3559 3560
= 3561 1
+ 324 2030
+ 325 3563
+ 328 413
+ 371 415
= 3565 3566
spec 2505 324 2506
spec 3567 2030 3568
+ 327 3557
+ 325 3570
+ 330 3560
+ 328 3572
= 3573 415
spec 974 330 975
refl 3571
law 3576
subst 3574 3570 3563 3575 3577
+ 3559 1
= 3579 960
spec 2917 327 2918
spec 3580 3557 3581
subst 3562 3571 3564 3578 3582
subst 3562 3564 3507 3569 3583
+ 3556 210
+ 3559 250
= 3586 3579
= 250 1
* 133 2364
* 161 2366
= 3590 1
+ 134 227
+ 166 280
= 3593 1
+ 324 227
+ 371 280
= 3596 413
refl 3595
law 3598
subst 3597 227 330 2069 3599
+ 1 280
= 3593 3601
refl 3592
law 3603
subst 3602 134 324 1832 3604
subst 3594 3595 3557 3600 3605
spec 2431 1 2432
spec 2389 82 3607
subst 3591 3592 3557 3606 3608
= 250 162
refl 210
law 3611
subst 3610 209 2364 2400 3612
subst 3588 3589 3557 3609 3613
refl 3585
law 3615
subst 3587 210 3557 3614 3616
+ 1 250
= 251 3618
= 194 1
+ 109 228
+ 222 227
= 3622 1
+ 325 228
+ 328 227
= 3625 415
refl 3624
law 3627
subst 3626 228 327 2063 3628
= 3622 2067
refl 3621
law 3631
subst 3630 109 325 1838 3632
subst 3623 3624 3556 3629 3633
* 133 25
+ 222 134
= 3635 3636
spec 2390 5 2391
spec 3637 17 3638
subst 3620 3621 3556 3634 3639
refl 211
law 3641
subst 3619 208 3556 3640 3642
subst 3555 3585 3558 3617 3643
subst 3555 3558 3507 3584 3644
refl 212
law 3646
subst 3554 211 3507 3645 3647
subst 3505 3508 3447 3553 3648
refl 213
law 3650
subst 3504 212 3447 3649 3651
subst 3443 3448 2458 3503 3652
refl 246
law 3654
subst 3442 213 2458 3653 3655
subst 305 2937 2467 3440 3656
subst 305 2467 345 2936 3657
subst 305 345 306 2454 3658
subst 305 306 247 322 3659
mp 248 279 3660
intro 3661
+ 46 313
+ 311 3663
+ 296 1180
+ 291 3665
= 3664 3666
= 1 300
subst 3668 137 141 95 1862
+ 1180 310
+ 296 313
+ 3670 3671
+ 284 46
+ 3673 3671
= 3672 3674
= 1 289
subst 3676 225 231 95 2193
+ 238 232
+ 241 235
+ 3678 3679
refl 3680
law 3681
subst 3675 231 225 3677 3682
subst 3667 141 137 3669 3683
mp 245 3662 3684
mp 219 220 3685
intro 3686
mp 205 207 3687
intro 3688
mp 192 95 3689
intro 3690
gen 3691
mp 144 95 3692
intro 3693
dne 3694
mp 176 95 3695
intro 3696
gen 3697
mp 147 95 3698
intro 3699
dne 3700
intro 3701
mp 160 95 3702
intro 3703
gen 3704
mp 91 95 3705
intro 3706
dne 3707
mp 131 95 3708
intro 3709
gen 3710
mp 94 95 3711
intro 3712
dne 3713
intro 3714
gen 3715
gen 3716
gen 3717
gen 3718
gen 3719
gen 3720
gen 3721
gen 3722
gen 3723
gen 3724
intro 3725
+ 82 17
* 3727 5
= 3728 1
* 1 18
* 5 3727
= 3731 1
* 1 17
+ 3733 55
* 5 82
* 5 17
+ 3735 3736
= 3737 1
+ 61 55
* 82 5
+ 3740 3736
+ 3740 1
= 3741 3742
spec 57 1 95
spec 56 5 3744
refl 3739
law 3746
subst 3743 55 50 3745 3747
+ 1 3736
= 3737 3749
spec 56 17 3744
refl 3734
law 3752
subst 3750 3733 61 3751 3753
subst 3738 3739 68 3748 3754
* 5 209
+ 3735 50
= 3756 3757
spec 65 1 95
spec 64 17 3759
spec 3758 5 3760
subst 3732 3734 68 3755 3761
* 3727 1
* 1 3727
= 3763 3764
spec 57 18 95
spec 3765 1 3766
subst 3729 3730 68 3762 3767
gen 3768
gen 3769
gen 3770
mp 72 3726 3771
intro 3772
s 1
+ 5 3774
* 17 3775
* 17 3774
+ 60 3777
= 3776 3778
imp 63 3779
all 3780
+ 1 0
* 5 3782
* 5 0
+ 50 3784
= 3783 3785
ind 63
+ 5 0
* 17 3788
= 3789 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 3793 3794
* 17 0
= 1 3796
mul0 5
law 3798
refl 3784
law 3800
subst 3797 3784 0 3799 3801
refl 3792
law 3803
subst 3795 0 3784 3802 3804
= 1 3793
add0 50
law 3807
subst 3806 3792 50 3808 3804
subst 3791 3792 3785 3805 3809
= 3789 61
add0 1
law 3812
refl 3783
law 3814
subst 3811 3782 1 3813 3815
subst 3790 50 3785 3810 3816
mp 3786 3787 3817
+ 17 6
* 82 3819
= 3820 1
* 17 9
s 18
* 82 3823
= 3824 1
+ 59 17
* 82 18
+ 3827 82
= 3828 1
+ 62 17
* 82 17
+ 3831 3740
+ 3832 82
= 3833 1
+ 61 17
+ 60 3835
+ 3740 82
+ 3831 3837
+ 3831 1
= 3838 3839
* 82 6
= 1 3841
mulS 17 1
law 3843
refl 3777
law 3845
subst 3842 3777 3835 3844 3846
refl 3836
law 3848
subst 3840 3835 3777 3847 3849
+ 3832 1
+ 3831 3742
= 3851 3852
* 81 82
+ 3854 5
+ 3855 1
+ 3854 8
= 3856 3857
all 3858
spec 23 60 95
spec 3859 61 3860
spec 3853 17 3861
subst 3834 3836 3778 3850 3862
= 3828 2364
refl 3826
law 3865
subst 3864 59 62 95 3866
subst 3829 3830 3778 3863 3867
mulS 17 8
law 3869
subst 3825 3826 3778 3868 3870
* 82 1
= 3820 3872
addS 5 1
law 3874
refl 3776
law 3876
subst 3873 3775 9 3875 3877
subst 3821 3822 3778 3871 3878
intro 3879
gen 3880
mp 3781 3818 3881
gen 3882
gen 3883
mp 66 3773 3884
intro 3885
* 5 3774
* 3774 5
= 3887 3888
imp 56 3889
all 3890
= 1180 42
ind 56
= 3784 1
* 0 5
= 1 3895
spec 43 1 95
refl 42
law 3898
subst 3896 42 0 3897 3899
mul0 1
law 3901
subst 3894 0 42 3900 3902
mp 3892 3893 3903
* 17 6
= 3905 1
+ 50 5
+ 60 17
= 3908 1
+ 55 5
* 6 17
= 1 3911
spec 53 1 95
spec 52 5 3913
refl 3888
law 3915
subst 3912 3888 3910 3914 3916
+ 1 17
= 3908 3918
refl 3907
law 3920
subst 3919 50 55 95 3921
subst 3909 3910 3888 3917 3922
mulS 5 1
law 3924
subst 3906 3907 3888 3923 3925
intro 3926
gen 3927
mp 3891 3904 3928
gen 3929
mp 58 3886 3930
intro 3931
* 6 3774
+ 3887 3774
= 3933 3934
imp 52 3935
all 3936
* 3774 0
+ 1180 0
= 3938 3939
ind 52
* 6 0
= 3942 1
= 0 1
+ 3784 0
= 1 3945
add0 1180
law 3947
refl 3939
law 3949
subst 3946 3939 1180 3948 3950
= 1 3784
refl 1180
law 3953
subst 3952 1180 0 3902 3954
subst 3944 1180 3939 3951 3955
mul0 3774
law 3957
subst 3943 0 3939 3956 3958
mp 3940 3941 3959
s 17
* 3961 6
= 3962 1
+ 49 6
* 3961 5
+ 3965 3961
= 3966 1
+ 51 6
+ 60 5
+ 3969 3961
= 3970 1
+ 51 5
s 3972
+ 3969 17
s 3974
= 3975 1
+ 3907 1
s 3977
+ 3908 5
s 3979
= 3980 1
+ 3907 3774
+ 3908 6
+ 1 6
= 3983 3984
= 1 3905
refl 3887
law 3987
subst 3986 3887 3907 3925 3988
refl 3982
law 3990
subst 3985 3907 3887 3989 3991
= 1 3983
addS 3907 1
law 3994
subst 3993 3982 3978 3995 3991
subst 3981 3982 3934 3992 3996
= 3975 3774
+ 3969 1
+ 3794 5
= 3999 4000
+ 3831 5
+ 4002 1
+ 3839 5
= 4003 4004
all 4005
spec 29 50 95
spec 4006 1 4007
spec 4001 5 4008
refl 3973
law 4010
subst 3998 3972 3977 4009 4011
subst 3976 3978 3934 3997 4012
addS 51 5
law 4014
subst 3971 3973 3934 4013 4015
+ 1 3961
= 3966 4017
refl 3964
law 4019
subst 4018 49 51 95 4020
subst 3967 3968 3934 4016 4021
mulS 6 1
law 4023
subst 3963 3964 3934 4022 4024
intro 4025
gen 4026
mp 3937 3960 4027
gen 4028
mp 54 3932 4029
intro 4030
* 5 45
= 4032 1
+ 1180 1
+ 3784 5
= 4035 1
spec 3 1 95
= 4035 13
refl 4034
law 4039
subst 4038 1180 0 3902 4040
subst 4036 2 1 4037 4041
mulS 1 0
law 4043
subst 4033 4034 1 4042 4044
gen 4045
mp 48 4031 4046
intro 4047
* 0 3774
= 4049 0
imp 43 4050
all 4051
* 0 0
= 4053 0
ind 43
mul0 0
law 4056
mp 4054 4055 4057
* 0 6
= 4059 1
+ 42 0
+ 3895 0
= 4062 1
add0 42
law 4064
subst 4063 42 0 95 4065
mulS 0 1
law 4067
subst 4060 4061 0 4066 4068
intro 4069
gen 4070
mp 4052 4058 4071
mp 44 4048 4072
intro 4073
+ 17 3774
= 4075 3775
imp 4076 37
imp 38 4077
all 4078
= 3788 3782
= 5 1
imp 4080 4081
ind 38
= 17 1
+ 17 0
= 4085 1
subst 4086 3782 1 3813 95
= 1 4085
add0 5
law 4089
refl 3788
law 4091
subst 4088 3788 5 4090 4092
subst 4084 3788 1 4087 4093
intro 4094
mp 4082 4083 4095
s 25
= 4097 9
inj 25 8
law 4099
+ 82 5
s 4101
= 4102 1
+ 82 6
= 4104 1
subst 4105 3775 9 3875 95
= 1 4104
addS 17 1
law 4108
refl 4075
law 4110
subst 4107 4075 4097 4109 4111
subst 4103 4075 9 4106 4112
mp 4098 4100 4113
mp 36 95 4114
intro 4115
intro 4116
gen 4117
mp 4079 4096 4118
gen 4119
gen 4120
mp 41 4074 4121
intro 4122
+ 82 18
= 4124 1
+ 3727 5
= 4126 1
+ 206 1
+ 193 1
+ 17 209
= 4129 4130
+ 4101 1
+ 82 8
= 4132 4133
all 4134
spec 23 5 95
spec 4135 17 4136
spec 4131 1 4137
= 4126 13
= 209 2364
spec 15 17 95
spec 4140 5 4141
refl 19
law 4143
subst 4139 18 206 4142 4144
subst 4127 4128 31 4138 4145
= 1 4126
+ 3727 1
+ 82 25
= 4148 4149
+ 249 1
+ 81 8
= 4151 4152
all 4153
spec 23 17 95
spec 4154 5 4155
spec 4150 1 4156
subst 4147 19 20 4157 4144
subst 4125 19 31 4146 4158
gen 4159
gen 4160
gen 4161
mp 35 4123 4162
intro 4163
+ 17 13
+ 4101 17
= 1 4166
spec 4154 1 4155
spec 4134 5 4168
refl 26
law 4170
subst 4167 26 4165 4169 4171
= 4124 209
= 25 3918
spec 15 5 95
spec 4174 1 4175
refl 20
law 4177
subst 4173 8 13 4176 4178
subst 4125 4165 26 4172 4179
subst 4127 20 26 4180 4157
gen 4181
gen 4182
gen 4183
mp 30 4164 4184
intro 4185
+ 18 3774
+ 17 3775
= 4187 4188
imp 21 4189
all 4190
+ 8 0
+ 5 3782
= 4192 4193
ind 21
+ 18 0
= 4196 1
= 18 25
= 1 3788
refl 3782
law 4200
subst 4199 3782 1 3813 4201
refl 8
law 4203
subst 4198 1 3782 4202 4204
add0 8
law 4206
subst 4197 8 4193 4205 4207
mp 4194 4195 4208
+ 3727 6
= 4210 1
s 19
s 4126
= 4213 1
s 20
s 4124
= 4216 1
+ 17 9
+ 82 3823
= 4219 209
= 1 3819
refl 3775
law 4222
subst 4221 3775 9 3875 4223
refl 4218
law 4225
subst 4220 9 3775 4224 4226
= 1 4219
addS 17 8
law 4229
subst 4228 4218 4215 4230 4226
subst 4217 4218 4188 4227 4231
= 4213 3774
refl 4212
law 4234
subst 4233 19 20 95 4235
subst 4214 4215 4188 4232 4236
addS 18 1
law 4238
subst 4211 4212 4188 4237 4239
intro 4240
gen 4241
mp 4191 4209 4242
gen 4243
gen 4244
mp 24 4186 4245
intro 4246
+ 3774 5
= 3775 4248
imp 14 4249
all 4250
= 3782 2
ind 14
= 3788 1
+ 0 5
= 1 4255
refl 2
law 4257
subst 4256 2 1 4037 4258
subst 4254 1 2 4259 3813
mp 4252 4253 4260
= 3819 1
= 3823 1
s 13
+ 6 17
= 1 4265
spec 11 1 95
spec 10 5 4267
refl 4248
law 4269
subst 4266 4248 4264 4268 4270
= 3823 3774
refl 9
law 4273
subst 4272 8 13 95 4274
subst 4263 4264 4248 4271 4275
subst 4262 9 4248 4276 3875
intro 4277
gen 4278
mp 4251 4261 4279
gen 4280
mp 16 4247 4281
intro 4282
+ 6 3774
s 3775
= 4284 4285
imp 10 4286
all 4287
+ 3774 0
s 3782
= 4289 4290
ind 10
+ 6 0
= 4293 1
= 6 3774
refl 3774
law 4296
subst 4295 1 3782 4202 4297
add0 3774
law 4299
subst 4294 3774 4290 4298 4300
mp 4291 4292 4301
+ 3961 6
= 4303 1
s 7
+ 3961 5
s 4306
= 4307 1
s 9
s 3823
= 4310 3774
refl 4309
law 4312
subst 4311 9 3775 4224 4313
= 4307 3774
refl 4305
law 4316
subst 4315 7 9 95 4317
subst 4308 4309 4285 4314 4318
addS 6 1
law 4320
subst 4304 4305 4285 4319 4321
intro 4322
gen 4323
mp 4288 4302 4324
gen 4325
mp 12 4283 4326
intro 4327
+ 0 3774
= 4329 3774
imp 3 4330
all 4331
+ 0 0
= 4333 0
ind 3
add0 0
law 4336
mp 4334 4335 4337
+ 0 6
= 4339 1
s 2
s 4255
= 4342 3774
refl 4341
law 4344
subst 4343 2 1 95 4345
addS 0 1
law 4347
subst 4340 4341 3774 4346 4348
intro 4349
gen 4350
mp 4332 4338 4351
mp 4 4328 4352"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((n6 + (n9 + ((n1 * n10) + (n0 * n11)))) = (n7 + (n8 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n2 + n6) + ((n5 + n9) + ((n1 * n10) + (n0 * n11)))) = ((n3 + n7) + ((n4 + n8) + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n2 + (n5 + ((n1 * n10) + (n0 * n11)))) = (n3 + (n4 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, ((n6 + (n9 + ((n1 * n10) + (n0 * n11)))) = (n7 + (n8 + ((n0 * n10) + (n1 * n11))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n6) + ((n5 + n9) + ((n1 * n10) + (n0 * n11)))) = ((n3 + n7) + ((n4 + n8) + ((n0 * n10) + (n1 * n11))))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((n2 + (n5 + ((n1 * n10) + (n0 * n11)))) = (n3 + (n4 + ((n0 * n10) + (n1 * n11))))))))))))))))))) :=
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
