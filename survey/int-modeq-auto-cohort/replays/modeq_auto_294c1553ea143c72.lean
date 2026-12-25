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
v n8
v n5
* 1 2
v n9
v n4
* 4 5
+ 3 6
v n2
+ 7 8
v n1
* 1 10
v n0
* 4 12
+ 11 13
+ 9 14
+ 0 15
v n6
* 4 2
* 1 5
+ 18 19
v n3
+ 20 21
* 4 10
* 1 12
+ 23 24
+ 22 25
+ 17 26
= 16 27
bot
imp 28 29
all 30
imp 31 29
imp 32 29
all 33
imp 34 29
+ 8 14
+ 0 36
+ 21 25
+ 17 38
= 37 39
imp 40 29
all 41
imp 42 29
imp 43 29
all 44
imp 45 29
imp 35 46
imp 46 35
imp 48 29
imp 47 49
imp 50 29
all 51
all 52
all 53
all 54
all 55
all 56
all 57
all 58"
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
v n8
* 74 5
v n9
* 76 1
+ 75 77
+ 17 78
+ 73 79
v n6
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
v n5
* 74 96
v n4
* 76 98
+ 97 99
+ 100 17
+ 101 78
+ 73 102
* 76 96
* 74 98
+ 104 105
+ 106 82
+ 107 85
+ 81 108
= 103 109
imp 110 89
all 111
imp 112 89
imp 113 89
all 114
imp 115 89
imp 95 116
imp 116 95
hyp
v n10
* 120 1
+ 83 121
+ 82 122
+ 74 123
* 120 5
+ 125 77
+ 98 126
+ 73 127
= 124 128
imp 129 89
all 130
imp 131 89
imp 132 89
all 133
imp 134 89
v n11
* 136 1
+ 125 137
+ 98 138
+ 76 139
* 136 5
+ 141 121
+ 96 142
+ 74 143
= 140 144
imp 145 89
all 146
imp 147 89
imp 148 89
all 149
imp 150 89
+ 81 17
* 76 152
+ 153 121
+ 82 154
+ 74 155
* 120 152
+ 157 77
+ 98 158
+ 73 159
= 156 160
imp 161 89
all 162
imp 163 89
+ 96 5
spec 149 165 119
* 74 165
+ 98 1
* 76 168
+ 167 169
+ 17 170
+ 73 171
* 76 165
* 74 168
+ 173 174
+ 82 175
+ 81 176
= 172 177
spec 162 168 119
* 103 45
* 109 0
+ 180 181
* 109 45
* 103 0
+ 183 184
= 182 185
+ 172 185
+ 177 185
= 187 188
* 120 165
+ 153 190
+ 82 191
+ 74 192
+ 193 1
+ 157 173
+ 98 195
+ 73 196
+ 197 1
= 194 198
= 193 197
imp 199 200
+ 73 82
* 120 202
* 136 152
+ 203 204
+ 98 205
+ 76 206
+ 207 1
= 208 8
= 207 5
imp 209 210
all 211
spec 40 172 119
spec 212 177 213
spec 201 185 214
mp 189 215 119
intro 216
* 120 81
+ 218 104
+ 219 98
* 120 17
+ 221 83
+ 220 222
+ 73 223
* 224 45
* 76 81
* 120 96
+ 226 227
+ 228 82
* 76 17
+ 230 125
+ 229 231
+ 74 232
* 233 0
+ 225 234
+ 193 235
= 236 1
+ 177 182
+ 197 235
= 198 239
* 233 45
* 224 0
+ 241 242
= 1 243
refl 182
law 245
subst 244 182 185 119 246
refl 188
law 248
subst 240 185 182 247 249
* 1 74
* 1 76
* 5 74
* 5 76
* 98 74
* 98 76
* 96 74
* 96 76
+ 81 73
+ 258 259
+ 257 260
+ 256 261
+ 255 262
+ 82 263
+ 17 264
+ 254 265
+ 253 266
+ 252 267
+ 251 268
+ 197 243
= 1 270
= 270 1
+ 258 81
+ 255 273
+ 82 274
+ 254 275
+ 251 276
+ 257 73
+ 256 278
+ 17 279
+ 253 280
+ 252 281
+ 277 282
* 17 120
* 81 120
+ 285 73
+ 258 286
+ 98 287
+ 284 288
+ 254 289
* 5 120
* 17 76
* 96 120
* 81 76
+ 294 74
+ 293 295
+ 82 296
+ 292 297
+ 291 298
+ 290 299
= 300 1
+ 276 282
+ 251 302
+ 289 299
+ 254 304
+ 254 1
= 305 306
= 304 1
+ 253 265
+ 252 309
+ 254 310
+ 73 74
+ 285 312
+ 294 313
+ 293 314
+ 258 315
+ 98 316
+ 82 317
+ 292 318
+ 291 319
+ 284 320
= 321 1
+ 254 309
+ 252 323
+ 284 319
+ 291 325
+ 291 1
= 326 327
+ 292 1
+ 284 329
+ 284 1
+ 292 331
= 330 332
* 82 136
+ 334 8
+ 334 1
+ 5 336
= 335 337
all 338
spec 34 254 119
spec 339 253 340
spec 333 265 341
refl 324
law 343
subst 328 323 267 342 344
+ 284 327
+ 291 331
= 346 347
spec 339 252 340
spec 348 309 349
subst 322 324 268 345 350
+ 275 282
+ 254 352
+ 288 299
+ 284 354
= 355 331
= 354 1
+ 17 263
+ 253 358
+ 252 359
+ 82 360
+ 82 316
+ 292 362
+ 291 363
+ 98 364
= 365 1
+ 82 359
+ 252 367
+ 98 363
+ 291 369
= 370 327
= 369 1
+ 82 358
+ 253 373
+ 98 362
+ 292 375
= 376 329
+ 82 1
+ 98 378
+ 82 168
= 379 380
+ 96 8
+ 96 1
+ 5 383
= 382 384
all 385
spec 34 82 119
spec 386 17 387
spec 381 263 388
refl 374
law 390
subst 377 373 265 389 391
+ 98 329
+ 292 168
= 393 394
spec 386 253 387
spec 395 358 396
subst 372 374 309 392 397
refl 368
law 399
subst 371 367 309 398 400
+ 98 327
+ 291 168
= 402 403
spec 386 252 387
spec 404 359 405
subst 366 368 310 401 406
+ 274 282
+ 82 408
+ 287 299
+ 98 410
= 411 168
= 410 1
+ 17 262
+ 253 414
+ 252 415
+ 255 416
+ 82 315
+ 292 418
+ 291 419
+ 258 420
= 421 1
+ 255 415
+ 252 423
+ 258 419
+ 291 425
= 426 327
= 425 1
+ 255 414
+ 253 429
+ 258 418
+ 292 431
= 432 329
+ 258 378
+ 258 1
+ 82 435
= 434 436
+ 285 8
+ 285 1
+ 5 439
= 438 440
all 441
spec 34 255 119
spec 442 17 443
spec 437 262 444
refl 430
law 446
subst 433 429 358 445 447
+ 258 329
+ 292 435
= 449 450
spec 442 253 443
spec 451 414 452
subst 428 430 359 448 453
refl 424
law 455
subst 427 423 359 454 456
+ 258 327
+ 291 435
= 458 459
spec 442 252 443
spec 460 415 461
subst 422 424 360 457 462
+ 273 282
+ 255 464
+ 286 299
+ 258 466
= 467 435
= 466 1
+ 257 259
+ 256 470
+ 17 471
+ 253 472
+ 252 473
+ 258 474
+ 294 312
+ 293 476
+ 82 477
+ 292 478
+ 291 479
+ 285 480
= 481 1
+ 258 473
+ 252 483
+ 285 479
+ 291 485
= 486 327
= 485 1
+ 258 472
+ 253 489
+ 285 478
+ 292 491
= 492 329
= 491 1
+ 258 471
+ 17 495
+ 285 477
+ 82 497
= 498 378
= 497 1
+ 258 470
+ 256 501
+ 285 476
+ 293 503
+ 293 1
= 504 505
+ 294 1
+ 285 507
+ 294 439
= 508 509
* 73 136
+ 511 8
+ 511 1
+ 5 513
= 512 514
all 515
spec 34 258 119
spec 516 257 517
spec 510 259 518
refl 502
law 520
subst 506 501 261 519 521
+ 285 505
+ 293 439
= 523 524
spec 516 256 517
spec 525 470 526
subst 500 502 262 522 527
refl 496
law 529
subst 499 495 262 528 530
+ 285 378
+ 82 439
= 532 533
spec 516 17 517
spec 534 471 535
subst 494 496 414 531 536
refl 490
law 538
subst 493 489 414 537 539
+ 285 329
+ 292 439
= 541 542
spec 516 253 517
spec 543 472 544
subst 488 490 415 540 545
refl 484
law 547
subst 487 483 415 546 548
+ 285 327
+ 291 439
= 550 551
spec 516 252 517
spec 552 473 553
subst 482 484 416 549 554
+ 81 282
+ 258 556
+ 73 299
+ 285 558
= 559 439
= 558 1
+ 81 281
+ 252 562
+ 73 298
+ 291 564
= 565 327
= 564 1
+ 81 280
+ 253 568
+ 73 297
+ 292 570
= 571 329
= 570 1
+ 81 279
+ 17 574
+ 73 296
+ 82 576
= 577 378
= 576 1
+ 81 278
+ 256 580
+ 73 295
+ 293 582
= 583 505
+ 73 507
+ 73 1
+ 294 586
= 585 587
+ 74 8
+ 74 1
+ 5 590
= 589 591
all 592
spec 34 81 119
spec 593 257 594
spec 588 73 595
refl 581
law 597
subst 584 580 470 596 598
+ 73 505
+ 293 586
= 600 601
spec 593 256 594
spec 602 278 603
subst 579 581 471 599 604
refl 575
law 606
subst 578 574 471 605 607
+ 73 378
+ 82 586
= 609 610
spec 593 17 594
spec 611 279 612
subst 573 575 472 608 613
refl 569
law 615
subst 572 568 472 614 616
+ 73 329
+ 292 586
= 618 619
spec 593 253 594
spec 620 280 621
subst 567 569 473 617 622
refl 563
law 624
subst 566 562 473 623 625
+ 73 327
+ 291 586
= 627 628
spec 593 252 594
spec 629 281 630
subst 561 563 474 626 631
refl 557
law 633
subst 560 556 474 632 634
+ 286 1
+ 285 586
= 636 637
+ 511 5
+ 639 1
= 640 512
all 641
spec 23 258 119
spec 642 81 643
spec 638 282 644
subst 469 557 475 635 645
subst 469 475 416 555 646
refl 465
law 648
subst 468 464 416 647 649
+ 287 1
+ 258 636
= 651 652
+ 285 5
+ 654 1
= 655 438
all 656
spec 23 255 119
spec 657 273 658
spec 653 282 659
subst 413 465 417 650 660
subst 413 417 360 463 661
refl 409
law 663
subst 412 408 360 662 664
+ 288 1
+ 98 651
= 666 667
+ 165 1
= 669 382
all 670
spec 23 82 119
spec 671 274 672
spec 668 282 673
subst 357 409 361 665 674
subst 357 361 310 407 675
refl 353
law 677
subst 356 352 310 676 678
+ 289 1
+ 284 666
= 680 681
+ 334 5
+ 683 1
= 684 335
all 685
spec 23 254 119
spec 686 275 687
spec 682 282 688
subst 308 353 311 679 689
subst 308 311 268 351 690
refl 303
law 692
subst 307 302 268 691 693
+ 290 1
+ 254 680
= 695 696
+ 284 5
+ 698 1
+ 284 8
= 699 700
all 701
spec 23 251 119
spec 702 276 703
spec 697 282 704
subst 301 303 269 694 705
+ 277 182
+ 290 243
= 708 695
= 243 1
+ 282 0
add0 282
law 712
+ 282 181
+ 299 242
+ 299 1
= 715 716
= 242 1
* 277 0
mul0 277
law 720
* 1 0
= 242 722
= 224 1
+ 255 258
+ 82 725
+ 254 726
+ 251 727
+ 81 728
+ 258 285
+ 98 730
+ 284 731
+ 254 732
+ 73 733
= 734 1
+ 81 727
+ 251 736
+ 73 732
+ 254 738
= 739 306
= 738 1
+ 81 726
+ 254 742
+ 73 731
+ 284 744
= 745 331
= 744 1
+ 81 725
+ 82 748
+ 73 730
+ 98 750
= 751 168
= 750 1
+ 81 258
+ 255 754
+ 73 285
+ 258 756
= 757 435
+ 1 73
= 586 759
spec 15 81 119
spec 760 258 761
refl 755
law 763
subst 758 754 273 762 764
+ 73 435
+ 258 586
= 766 767
spec 593 255 594
spec 768 258 769
subst 753 755 274 765 770
refl 749
law 772
subst 752 748 274 771 773
+ 73 168
+ 98 586
= 775 776
spec 593 82 594
spec 777 725 778
subst 747 749 275 774 779
refl 743
law 781
subst 746 742 275 780 782
+ 73 331
+ 284 586
= 784 785
spec 593 254 594
spec 786 726 787
subst 741 743 276 783 788
refl 737
law 790
subst 740 736 276 789 791
+ 73 306
+ 254 586
= 793 794
spec 593 251 594
spec 795 727 796
subst 735 737 277 792 797
= 224 586
= 223 1
+ 251 254
+ 726 801
+ 254 284
+ 731 803
= 804 1
+ 254 725
+ 251 806
+ 82 807
+ 284 730
+ 254 809
+ 98 810
= 811 1
+ 82 806
+ 251 813
+ 98 809
+ 254 815
= 816 306
+ 98 331
+ 284 168
= 818 819
spec 386 254 387
spec 820 725 821
refl 814
law 823
subst 817 813 727 822 824
+ 98 306
+ 254 168
= 826 827
spec 386 251 387
spec 828 806 829
subst 812 814 728 825 830
+ 725 801
+ 82 832
+ 730 803
+ 98 834
= 835 168
= 834 1
+ 254 258
+ 251 838
+ 255 839
+ 284 285
+ 254 841
+ 258 842
= 843 1
+ 255 838
+ 251 845
+ 258 841
+ 254 847
= 848 306
+ 258 331
+ 284 435
= 850 851
spec 442 254 443
spec 852 258 853
refl 846
law 855
subst 849 845 806 854 856
+ 258 306
+ 254 435
= 858 859
spec 442 251 443
spec 860 838 861
subst 844 846 807 857 862
+ 258 801
+ 255 864
+ 285 803
+ 258 866
= 867 435
= 866 1
+ 258 254
+ 251 870
+ 285 284
+ 254 872
= 873 306
+ 1 285
= 439 875
spec 15 258 119
spec 876 254 877
refl 871
law 879
subst 874 870 838 878 880
+ 285 306
+ 254 439
= 882 883
spec 516 251 517
spec 884 254 885
subst 869 871 839 881 886
refl 865
law 888
subst 868 864 839 887 889
+ 730 1
+ 258 439
= 891 892
spec 657 258 658
spec 893 801 894
subst 837 865 840 890 895
subst 837 840 807 863 896
refl 833
law 898
subst 836 832 807 897 899
+ 731 1
+ 98 891
= 901 902
spec 671 725 672
spec 903 801 904
subst 805 833 808 900 905
subst 805 808 728 831 906
+ 726 85
+ 731 222
= 909 901
= 222 1
+ 254 251
+ 1 284
= 331 913
spec 15 254 119
spec 914 251 915
+ 254 84
+ 284 83
= 918 331
= 77 252
spec 57 74 119
spec 920 1 921
refl 917
law 923
subst 919 84 251 922 924
+ 1 83
= 222 926
* 1 120
= 121 928
spec 57 76 119
spec 929 5 930
refl 85
law 932
subst 927 83 254 931 933
subst 911 917 912 925 934
subst 911 912 801 916 935
refl 908
law 937
subst 910 85 801 936 938
+ 1 222
= 223 940
= 220 1
+ 725 82
+ 730 98
= 944 1
+ 82 258
+ 255 946
+ 258 168
+ 98 435
= 948 949
spec 442 82 443
spec 950 258 951
+ 258 82
+ 255 953
+ 285 98
+ 258 955
= 956 435
spec 876 82 877
refl 954
law 959
subst 957 953 946 958 960
spec 893 82 894
subst 945 954 947 961 962
subst 945 947 726 952 963
+ 1 98
= 220 965
= 219 1
+ 258 255
spec 876 255 877
+ 258 105
+ 285 104
= 971 439
spec 920 98 921
refl 970
law 974
subst 972 105 255 973 975
+ 1 104
= 219 977
spec 929 96 930
refl 106
law 980
subst 978 104 258 979 981
subst 967 970 968 976 982
subst 967 968 725 969 983
refl 107
law 985
subst 966 106 725 984 986
subst 942 943 726 964 987
refl 108
law 989
subst 941 107 726 988 990
subst 800 908 802 939 991
subst 800 802 728 907 992
refl 109
law 994
subst 799 108 728 993 995
subst 724 729 277 798 996
refl 181
law 998
subst 723 109 277 997 999
subst 718 719 0 721 1000
refl 714
law 1002
subst 717 181 0 1001 1003
+ 1 242
= 243 1005
= 241 1
* 282 45
* 299 45
= 1009 1
* 252 45
* 281 45
+ 1011 1012
* 291 45
* 298 45
+ 1014 1015
= 1016 1
+ 252 1012
+ 291 1015
= 1019 327
= 1015 1
* 253 45
* 280 45
+ 1022 1023
* 292 45
* 297 45
+ 1025 1026
= 1027 1
+ 253 1023
+ 292 1026
= 1030 329
= 1026 1
* 17 45
* 279 45
+ 1033 1034
* 82 45
* 296 45
+ 1036 1037
= 1038 1
+ 17 1034
+ 82 1037
= 1041 378
= 1037 1
* 256 45
* 278 45
+ 1044 1045
* 293 45
* 295 45
+ 1047 1048
= 1049 1
+ 256 1045
+ 293 1048
= 1052 505
= 1048 1
* 257 45
* 73 45
+ 1055 1056
* 294 45
* 74 45
+ 1058 1059
= 1060 1
+ 257 1056
+ 294 1059
= 1063 507
spec 47 73 119
refl 1062
law 1066
subst 1064 1056 73 1065 1067
+ 1 1059
= 1060 1069
spec 47 257 119
refl 1057
law 1072
subst 1070 1055 257 1071 1073
subst 1061 1062 278 1068 1074
* 295 1
* 294 1
+ 1077 84
= 1076 1078
* 73 120
+ 1080 5
* 1081 1
* 1080 1
+ 1083 50
= 1082 1084
all 1085
spec 71 257 119
spec 1086 73 1087
spec 1079 45 1088
subst 1054 1057 278 1075 1089
refl 1051
law 1091
subst 1053 1045 278 1090 1092
+ 1 1048
= 1049 1094
spec 47 256 119
refl 1046
law 1097
subst 1095 1044 256 1096 1098
subst 1050 1051 279 1093 1099
* 296 1
* 293 1
+ 1102 1076
= 1101 1103
* 81 136
+ 1105 5
* 1106 1
* 1105 1
+ 1108 50
= 1107 1109
all 1110
spec 71 256 119
spec 1111 278 1112
spec 1104 45 1113
subst 1043 1046 279 1100 1114
refl 1040
law 1116
subst 1042 1034 279 1115 1117
+ 1 1037
= 1038 1119
spec 47 17 119
refl 1035
law 1122
subst 1120 1033 17 1121 1123
subst 1039 1040 280 1118 1124
* 297 1
* 82 1
+ 1127 1101
= 1126 1128
+ 98 5
* 1130 1
* 98 1
+ 1132 50
= 1131 1133
all 1134
spec 71 17 119
spec 1135 279 1136
spec 1129 45 1137
subst 1032 1035 280 1125 1138
refl 1029
law 1140
subst 1031 1023 280 1139 1141
+ 1 1026
= 1027 1143
spec 47 253 119
refl 1024
law 1146
subst 1144 1022 253 1145 1147
subst 1028 1029 281 1142 1148
* 298 1
* 292 1
+ 1151 1126
= 1150 1152
* 82 120
+ 1154 5
* 1155 1
* 1154 1
+ 1157 50
= 1156 1158
all 1159
spec 71 253 119
spec 1160 280 1161
spec 1153 45 1162
subst 1021 1024 281 1149 1163
refl 1018
law 1165
subst 1020 1012 281 1164 1166
+ 1 1015
= 1016 1168
spec 47 252 119
refl 1013
law 1171
subst 1169 1011 252 1170 1172
subst 1017 1018 282 1167 1173
* 299 1
* 291 1
+ 1176 1150
= 1175 1177
* 17 136
+ 1179 5
* 1180 1
* 1179 1
+ 1182 50
= 1181 1183
all 1184
spec 71 252 119
spec 1185 281 1186
spec 1178 45 1187
subst 1010 1013 282 1174 1188
= 241 46
= 233 1
+ 256 257
+ 17 1192
+ 253 1193
+ 252 1194
+ 73 1195
+ 293 294
+ 82 1197
+ 292 1198
+ 291 1199
+ 74 1200
= 1201 1
+ 73 1194
+ 252 1203
+ 74 1199
+ 291 1205
= 1206 327
= 1205 1
+ 73 1193
+ 253 1209
+ 74 1198
+ 292 1211
= 1212 329
= 1211 1
+ 73 1192
+ 17 1215
+ 74 1197
+ 82 1217
= 1218 378
= 1217 1
+ 73 257
+ 256 1221
+ 74 294
+ 293 1223
= 1224 505
+ 1 74
= 590 1226
spec 15 73 119
spec 1227 257 1228
refl 1222
law 1230
subst 1225 1221 278 1229 1231
+ 74 505
+ 293 590
= 1233 1234
+ 76 8
+ 76 1
+ 5 1237
= 1236 1238
all 1239
spec 34 73 119
spec 1240 256 1241
spec 1235 257 1242
subst 1220 1222 279 1232 1243
refl 1216
law 1245
subst 1219 1215 279 1244 1246
+ 74 378
+ 82 590
= 1248 1249
spec 1240 17 1241
spec 1250 1192 1251
subst 1214 1216 280 1247 1252
refl 1210
law 1254
subst 1213 1209 280 1253 1255
+ 74 329
+ 292 590
= 1257 1258
spec 1240 253 1241
spec 1259 1193 1260
subst 1208 1210 281 1256 1261
refl 1204
law 1263
subst 1207 1203 281 1262 1264
+ 74 327
+ 291 590
= 1266 1267
spec 1240 252 1241
spec 1268 1194 1269
subst 1202 1204 282 1265 1270
= 233 590
= 232 1
+ 252 253
+ 1193 1274
+ 291 292
+ 1198 1276
= 1277 1
+ 253 1192
+ 252 1279
+ 17 1280
+ 292 1197
+ 291 1282
+ 82 1283
= 1284 1
+ 17 1279
+ 252 1286
+ 82 1282
+ 291 1288
= 1289 327
+ 82 329
+ 292 378
= 1291 1292
+ 98 8
+ 5 168
= 1294 1295
all 1296
spec 34 17 119
spec 1297 253 1298
spec 1293 1192 1299
refl 1287
law 1301
subst 1290 1286 1194 1300 1302
+ 82 327
+ 291 378
= 1304 1305
spec 1297 252 1298
spec 1306 1279 1307
subst 1285 1287 1195 1303 1308
+ 1192 1274
+ 17 1310
+ 1197 1276
+ 82 1312
= 1313 378
= 1312 1
+ 253 257
+ 252 1316
+ 256 1317
+ 292 294
+ 291 1319
+ 293 1320
= 1321 1
+ 256 1316
+ 252 1323
+ 293 1319
+ 291 1325
= 1326 327
+ 293 329
+ 292 505
= 1328 1329
+ 1105 8
+ 1105 1
+ 5 1332
= 1331 1333
all 1334
spec 34 256 119
spec 1335 253 1336
spec 1330 257 1337
refl 1324
law 1339
subst 1327 1323 1279 1338 1340
+ 293 327
+ 291 505
= 1342 1343
spec 1335 252 1336
spec 1344 1316 1345
subst 1322 1324 1280 1341 1346
+ 257 1274
+ 256 1348
+ 294 1276
+ 293 1350
= 1351 505
= 1350 1
+ 257 253
+ 252 1354
+ 294 292
+ 291 1356
= 1357 327
+ 1 294
= 507 1359
spec 15 257 119
spec 1360 253 1361
refl 1355
law 1363
subst 1358 1354 1316 1362 1364
+ 294 327
+ 291 507
= 1366 1367
+ 1080 8
+ 1080 1
+ 5 1370
= 1369 1371
all 1372
spec 34 257 119
spec 1373 252 1374
spec 1368 253 1375
subst 1353 1355 1317 1365 1376
refl 1349
law 1378
subst 1352 1348 1317 1377 1379
+ 1197 1
+ 293 507
= 1381 1382
+ 1106 1
= 1384 1331
all 1385
spec 23 256 119
spec 1386 257 1387
spec 1383 1274 1388
subst 1315 1349 1318 1380 1389
subst 1315 1318 1280 1347 1390
refl 1311
law 1392
subst 1314 1310 1280 1391 1393
+ 1198 1
+ 82 1381
= 1395 1396
+ 1130 1
= 1398 1294
all 1399
spec 23 17 119
spec 1400 1192 1401
spec 1397 1274 1402
subst 1278 1311 1281 1394 1403
subst 1278 1281 1195 1309 1404
+ 1193 78
+ 1198 231
= 1407 1395
= 231 1
+ 253 252
+ 1 292
= 329 1411
spec 15 253 119
spec 1412 252 1413
+ 253 77
+ 292 125
= 1416 329
spec 929 1 930
refl 1415
law 1419
subst 1417 77 252 1418 1420
+ 1 125
= 231 1422
spec 920 5 921
refl 78
law 1425
subst 1423 75 253 1424 1426
subst 1409 1415 1410 1421 1427
subst 1409 1410 1274 1414 1428
refl 1406
law 1430
subst 1408 78 1274 1429 1431
+ 1 231
= 232 1433
= 229 1
+ 1192 17
+ 1197 82
= 1437 1
+ 17 257
+ 256 1439
+ 293 378
+ 82 505
= 1441 1442
spec 1335 17 1336
spec 1443 257 1444
+ 257 17
+ 256 1446
+ 294 82
+ 293 1448
= 1449 505
spec 1360 17 1361
refl 1447
law 1452
subst 1450 1446 1439 1451 1453
spec 1383 17 1388
subst 1438 1447 1440 1454 1455
subst 1438 1440 1193 1445 1456
+ 1 82
= 229 1458
= 228 1
+ 257 256
spec 1360 256 1361
+ 257 99
+ 294 227
= 1464 507
spec 929 98 930
refl 1463
law 1467
subst 1465 99 256 1466 1468
+ 1 227
= 228 1470
spec 920 96 921
refl 100
law 1473
subst 1471 97 257 1472 1474
subst 1460 1463 1461 1469 1475
subst 1460 1461 1192 1462 1476
refl 101
law 1478
subst 1459 100 1192 1477 1479
subst 1435 1436 1193 1457 1480
refl 102
law 1482
subst 1434 101 1193 1481 1483
subst 1273 1406 1275 1432 1484
subst 1273 1275 1195 1405 1485
refl 103
law 1487
subst 1272 102 1195 1486 1488
subst 1191 1196 282 1271 1489
refl 180
law 1491
subst 1190 103 282 1490 1492
subst 1007 1008 282 1189 1493
subst 1006 180 282 1494 246
subst 710 714 711 1004 1495
subst 710 711 282 713 1496
refl 707
law 1498
subst 709 182 282 1497 1499
+ 1 243
= 270 1501
= 197 1
= 197 586
= 196 1
= 196 168
= 195 1
+ 251 255
+ 838 1508
+ 841 838
= 1510 1
+ 251 725
+ 254 1512
+ 284 306
+ 254 331
= 1514 1515
spec 339 251 340
spec 1516 725 1517
+ 258 1508
+ 254 1519
+ 285 838
+ 284 1521
= 1522 331
= 1521 1
+ 251 968
+ 285 258
+ 254 1526
= 1527 306
refl 1525
law 1529
subst 1528 968 725 969 1530
spec 884 255 885
subst 1524 1525 1512 1531 1532
refl 1520
law 1534
subst 1523 1519 1512 1533 1535
+ 841 1
+ 284 439
= 1537 1538
spec 686 258 687
spec 1539 1508 1540
subst 1511 1520 1513 1536 1541
subst 1511 1513 807 1518 1542
+ 838 174
+ 841 173
= 1545 1537
= 173 1
* 74 965
+ 5 96
* 76 1549
= 1550 1
+ 84 105
+ 83 104
= 1553 1
+ 251 105
+ 254 104
= 1556 306
refl 1555
law 1558
subst 1557 105 255 973 1559
= 1553 977
refl 1552
law 1562
subst 1561 84 251 922 1563
subst 1554 1555 1508 1560 1564
* 76 8
+ 83 77
= 1566 1567
* 120 8
+ 125 121
= 1569 1570
all 1571
spec 65 74 119
spec 1572 1 1573
spec 1568 98 1574
subst 1551 1552 1508 1565 1575
= 173 77
+ 1 96
= 383 1578
spec 15 98 119
spec 1579 1 1580
refl 174
law 1582
subst 1577 168 965 1581 1583
subst 1547 1548 1508 1576 1584
refl 1544
law 1586
subst 1546 174 1508 1585 1587
+ 1 173
= 195 1589
= 157 1
+ 17 81
* 120 1592
= 1593 1
+ 221 218
= 1595 1
+ 284 218
= 1597 331
refl 1556
law 1599
subst 1598 104 258 979 1600
+ 1 218
= 1595 1602
refl 1553
law 1604
subst 1603 83 254 931 1605
subst 1596 1556 838 1601 1606
* 120 25
+ 221 121
= 1608 1609
* 136 8
+ 141 137
= 1611 1612
all 1613
spec 65 76 119
spec 1614 5 1615
spec 1610 96 1616
subst 1594 1553 838 1607 1617
= 157 121
+ 81 1
+ 1 81
= 1620 1621
spec 15 96 119
spec 1622 5 1623
refl 173
law 1625
subst 1619 165 1549 1624 1626
subst 1591 1550 838 1618 1627
refl 175
law 1629
subst 1590 173 838 1628 1630
subst 1507 1544 1509 1588 1631
subst 1507 1509 807 1543 1632
refl 176
law 1634
subst 1506 175 807 1633 1635
subst 1505 808 728 831 1636
refl 177
law 1638
subst 1504 176 728 1637 1639
subst 1503 729 277 798 1640
refl 238
law 1642
subst 1502 177 277 1641 1643
subst 272 707 283 1500 1644
subst 272 283 269 706 1645
subst 271 238 269 1646 1643
+ 282 277
+ 299 290
= 1649 1
+ 251 267
+ 252 1651
+ 291 306
+ 254 327
= 1653 1654
+ 1179 8
+ 1179 1
+ 5 1657
= 1656 1658
all 1659
spec 34 252 119
spec 1660 251 1661
spec 1655 267 1662
+ 281 277
+ 252 1664
+ 298 290
+ 291 1666
= 1667 327
= 1666 1
+ 251 266
+ 253 1670
+ 292 306
+ 254 329
= 1672 1673
+ 1154 8
+ 1154 1
+ 5 1676
= 1675 1677
all 1678
spec 34 253 119
spec 1679 251 1680
spec 1674 266 1681
+ 280 277
+ 253 1683
+ 297 290
+ 292 1685
= 1686 329
= 1685 1
+ 254 264
+ 251 1689
+ 17 1690
+ 284 317
+ 254 1692
+ 82 1693
= 1694 1
+ 17 1689
+ 251 1696
+ 82 1692
+ 254 1698
= 1699 306
+ 82 331
+ 284 378
= 1701 1702
spec 1297 254 1298
spec 1703 264 1704
refl 1697
law 1706
subst 1700 1696 266 1705 1707
+ 82 306
+ 254 378
= 1709 1710
spec 1297 251 1298
spec 1711 1689 1712
subst 1695 1697 1670 1708 1713
+ 279 277
+ 17 1715
+ 296 290
+ 82 1717
= 1718 378
= 1717 1
+ 255 261
+ 82 1721
+ 254 1722
+ 251 1723
+ 256 1724
+ 258 314
+ 98 1726
+ 284 1727
+ 254 1728
+ 293 1729
= 1730 1
+ 256 1723
+ 251 1732
+ 293 1728
+ 254 1734
= 1735 306
= 1734 1
+ 256 1722
+ 254 1738
+ 293 1727
+ 284 1740
= 1741 331
= 1740 1
+ 256 1721
+ 82 1744
+ 293 1726
+ 98 1746
= 1747 168
+ 293 435
+ 258 505
= 1749 1750
spec 1335 255 1336
spec 1751 261 1752
refl 1745
law 1754
subst 1748 1744 263 1753 1755
+ 293 168
+ 98 505
= 1757 1758
spec 1335 82 1336
spec 1759 1721 1760
subst 1743 1745 264 1756 1761
refl 1739
law 1763
subst 1742 1738 264 1762 1764
+ 293 331
+ 284 505
= 1766 1767
spec 1335 254 1336
spec 1768 1722 1769
subst 1737 1739 1689 1765 1770
refl 1733
law 1772
subst 1736 1732 1689 1771 1773
+ 293 306
+ 254 505
= 1775 1776
spec 1335 251 1336
spec 1777 1723 1778
subst 1731 1733 1690 1774 1779
+ 278 277
+ 256 1781
+ 295 290
+ 293 1783
= 1784 505
= 1783 1
+ 255 260
+ 82 1787
+ 254 1788
+ 251 1789
+ 257 1790
+ 258 313
+ 98 1792
+ 284 1793
+ 254 1794
+ 294 1795
= 1796 1
+ 257 1789
+ 251 1798
+ 294 1794
+ 254 1800
= 1801 306
= 1800 1
+ 257 1788
+ 254 1804
+ 294 1793
+ 284 1806
= 1807 331
= 1806 1
+ 257 1787
+ 82 1810
+ 294 1792
+ 98 1812
= 1813 168
+ 294 435
+ 258 507
= 1815 1816
spec 1373 255 1374
spec 1817 260 1818
refl 1811
law 1820
subst 1814 1810 1721 1819 1821
+ 294 168
+ 98 507
= 1823 1824
spec 1373 82 1374
spec 1825 1787 1826
subst 1809 1811 1722 1822 1827
refl 1805
law 1829
subst 1808 1804 1722 1828 1830
+ 294 331
+ 284 507
= 1832 1833
spec 1373 254 1374
spec 1834 1788 1835
subst 1803 1805 1723 1831 1836
refl 1799
law 1838
subst 1802 1798 1723 1837 1839
+ 294 306
+ 254 507
= 1841 1842
spec 1373 251 1374
spec 1843 1789 1844
subst 1797 1799 1724 1840 1845
+ 73 277
+ 257 1847
+ 74 290
+ 294 1849
= 1850 507
= 1849 1
+ 73 276
+ 251 1853
+ 74 289
+ 254 1855
= 1856 306
= 1855 1
+ 73 275
+ 254 1859
+ 74 288
+ 284 1861
= 1862 331
= 1861 1
+ 73 274
+ 82 1865
+ 74 287
+ 98 1867
= 1868 168
= 1867 1
+ 73 273
+ 255 1871
+ 74 286
+ 258 1873
= 1874 435
= 1873 1
+ 73 81
+ 258 1877
+ 74 73
+ 285 1879
= 1880 439
spec 1227 81 1228
refl 1878
law 1883
subst 1881 1877 259 1882 1884
+ 74 439
+ 285 590
= 1886 1887
spec 1240 258 1241
spec 1888 81 1889
subst 1876 1878 260 1885 1890
refl 1872
law 1892
subst 1875 1871 260 1891 1893
+ 74 435
+ 258 590
= 1895 1896
spec 1240 255 1241
spec 1897 273 1898
subst 1870 1872 1787 1894 1899
refl 1866
law 1901
subst 1869 1865 1787 1900 1902
+ 74 168
+ 98 590
= 1904 1905
spec 1240 82 1241
spec 1906 274 1907
subst 1864 1866 1788 1903 1908
refl 1860
law 1910
subst 1863 1859 1788 1909 1911
+ 74 331
+ 284 590
= 1913 1914
spec 1240 254 1241
spec 1915 275 1916
subst 1858 1860 1789 1912 1917
refl 1854
law 1919
subst 1857 1853 1789 1918 1920
+ 74 306
+ 254 590
= 1922 1923
spec 1240 251 1241
spec 1924 276 1925
subst 1852 1854 1790 1921 1926
refl 1848
law 1928
subst 1851 1847 1790 1927 1929
+ 295 1
+ 294 590
= 1931 1932
+ 1081 1
= 1934 1369
all 1935
spec 23 257 119
spec 1936 73 1937
spec 1933 277 1938
subst 1786 1848 1791 1930 1939
subst 1786 1791 1724 1846 1940
refl 1782
law 1942
subst 1785 1781 1724 1941 1943
+ 296 1
+ 293 1931
= 1945 1946
spec 1386 278 1387
spec 1947 277 1948
subst 1720 1782 1725 1944 1949
subst 1720 1725 1690 1780 1950
refl 1716
law 1952
subst 1719 1715 1690 1951 1953
+ 297 1
+ 82 1945
= 1955 1956
spec 1400 279 1401
spec 1957 277 1958
subst 1688 1716 1691 1954 1959
subst 1688 1691 1670 1714 1960
refl 1684
law 1962
subst 1687 1683 1670 1961 1963
+ 298 1
+ 292 1955
= 1965 1966
+ 1155 1
= 1968 1675
all 1969
spec 23 253 119
spec 1970 280 1971
spec 1967 277 1972
subst 1669 1684 1671 1964 1973
subst 1669 1671 1651 1682 1974
refl 1665
law 1976
subst 1668 1664 1651 1975 1977
+ 291 1965
= 716 1979
+ 1180 1
= 1981 1656
all 1982
spec 23 252 119
spec 1983 281 1984
spec 1980 277 1985
subst 1650 1665 1652 1978 1986
subst 1650 1652 269 1663 1987
+ 282 185
+ 299 235
= 1990 716
= 235 1
+ 277 0
add0 277
law 1994
+ 277 184
+ 290 234
= 1997 695
= 234 1
* 282 0
mul0 282
law 2001
= 234 722
refl 184
law 2004
subst 2003 103 282 1490 2005
subst 1999 2000 0 2002 2006
refl 1996
law 2008
subst 1998 184 0 2007 2009
+ 1 234
= 235 2011
= 225 1
* 277 45
* 290 45
= 2015 1
* 251 45
* 276 45
+ 2017 2018
* 254 45
* 289 45
+ 2020 2021
= 2022 1
+ 251 2018
+ 254 2021
= 2025 306
= 2021 1
* 275 45
+ 2020 2028
* 284 45
* 288 45
+ 2030 2031
= 2032 1
+ 254 2028
+ 284 2031
= 2035 331
= 2031 1
* 274 45
+ 1036 2038
* 98 45
* 287 45
+ 2040 2041
= 2042 1
+ 82 2038
+ 98 2041
= 2045 168
= 2041 1
* 255 45
* 273 45
+ 2048 2049
* 258 45
* 286 45
+ 2051 2052
= 2053 1
+ 255 2049
+ 258 2052
= 2056 435
= 2052 1
* 81 45
+ 2051 2059
* 285 45
+ 2061 1056
= 2062 1
+ 258 2059
+ 285 1056
= 2065 439
spec 47 81 119
refl 2064
law 2068
subst 2066 2059 81 2067 2069
+ 1 1056
= 2062 2071
spec 47 258 119
refl 2060
law 2074
subst 2072 2051 258 2073 2075
subst 2063 2064 273 2070 2076
* 286 1
* 285 1
* 73 1
+ 2079 2080
= 2078 2081
* 639 1
* 511 1
+ 2084 50
= 2083 2085
all 2086
spec 71 258 119
spec 2087 81 2088
spec 2082 45 2089
subst 2058 2060 273 2077 2090
refl 2055
law 2092
subst 2057 2049 273 2091 2093
+ 1 2052
= 2053 2095
spec 47 255 119
refl 2050
law 2098
subst 2096 2048 255 2097 2099
subst 2054 2055 274 2094 2100
* 287 1
* 258 1
+ 2103 2078
= 2102 2104
* 654 1
+ 2079 50
= 2106 2107
all 2108
spec 71 255 119
spec 2109 273 2110
spec 2105 45 2111
subst 2047 2050 274 2101 2112
refl 2044
law 2114
subst 2046 2038 274 2113 2115
+ 1 2041
= 2042 2117
spec 47 82 119
refl 2039
law 2120
subst 2118 1036 82 2119 2121
subst 2043 2044 275 2116 2122
* 288 1
+ 1132 2102
= 2124 2125
* 165 1
* 96 1
+ 2128 50
= 2127 2129
all 2130
spec 71 82 119
spec 2131 274 2132
spec 2126 45 2133
subst 2037 2039 275 2123 2134
refl 2034
law 2136
subst 2036 2028 275 2135 2137
+ 1 2031
= 2032 2139
spec 47 254 119
refl 2029
law 2142
subst 2140 2020 254 2141 2143
subst 2033 2034 276 2138 2144
* 289 1
* 284 1
+ 2147 2124
= 2146 2148
* 683 1
* 334 1
+ 2151 50
= 2150 2152
all 2153
spec 71 254 119
spec 2154 275 2155
spec 2149 45 2156
subst 2027 2029 276 2145 2157
refl 2024
law 2159
subst 2026 2018 276 2158 2160
+ 1 2021
= 2022 2162
spec 47 251 119
refl 2019
law 2165
subst 2163 2017 251 2164 2166
subst 2023 2024 277 2161 2167
* 290 1
* 254 1
+ 2170 2146
= 2169 2171
* 698 1
+ 2147 50
= 2173 2174
all 2175
spec 71 251 119
spec 2176 276 2177
spec 2172 45 2178
subst 2016 2019 277 2168 2179
= 225 46
refl 183
law 2182
subst 2181 109 277 997 2183
subst 2013 2014 277 2180 2184
refl 185
law 2186
subst 2012 183 277 2185 2187
subst 1992 1996 1993 2010 2188
subst 1992 1993 277 1995 2189
refl 1989
law 2191
subst 1991 185 277 2190 2192
+ 1 235
= 236 2194
= 193 1
= 193 590
= 192 1
= 192 378
= 191 1
+ 252 256
+ 1316 2201
+ 291 293
+ 1319 2203
= 2204 1
+ 252 1192
+ 253 2206
+ 292 327
+ 291 329
= 2208 2209
spec 1679 252 1680
spec 2210 1192 2211
+ 257 2201
+ 253 2213
+ 294 2203
+ 292 2215
= 2216 329
= 2215 1
+ 252 1461
+ 294 293
+ 291 2220
= 2221 327
refl 2219
law 2223
subst 2222 1461 1192 1462 2224
spec 1368 256 1375
subst 2218 2219 2206 2225 2226
refl 2214
law 2228
subst 2217 2213 2206 2227 2229
+ 1319 1
+ 292 507
= 2231 2232
spec 1970 257 1971
spec 2233 2201 2234
subst 2205 2214 2207 2230 2235
subst 2205 2207 1280 2212 2236
+ 1316 169
+ 1319 190
= 2239 2231
= 190 1
* 76 965
* 120 1549
= 2243 1
+ 77 99
+ 125 227
= 2246 1
+ 252 99
+ 291 227
= 2249 327
refl 2248
law 2251
subst 2250 99 256 1466 2252
= 2246 1470
refl 2245
law 2255
subst 2254 77 252 1418 2256
subst 2247 2248 2201 2253 2257
spec 1614 1 1615
spec 1571 98 2259
subst 2244 2245 2201 2258 2260
= 190 121
refl 169
law 2263
subst 2262 168 965 1581 2264
subst 2241 2242 2201 2261 2265
refl 2238
law 2267
subst 2240 169 2201 2266 2268
+ 1 190
= 191 2270
= 153 1
* 74 1549
* 76 1592
= 2274 1
+ 75 97
+ 230 226
= 2277 1
+ 253 97
+ 292 226
= 2280 329
refl 2279
law 2282
subst 2281 97 257 1472 2283
+ 1 226
= 2277 2285
refl 2276
law 2287
subst 2286 75 253 1424 2288
subst 2278 2279 1316 2284 2289
* 76 25
+ 230 77
= 2291 2292
spec 1572 5 1573
spec 2293 96 2294
subst 2275 2276 1316 2290 2295
= 153 77
refl 167
law 2298
subst 2297 165 1549 1624 2299
subst 2272 2273 1316 2296 2300
refl 170
law 2302
subst 2271 167 1316 2301 2303
subst 2200 2238 2202 2269 2304
subst 2200 2202 1280 2237 2305
refl 171
law 2307
subst 2199 170 1280 2306 2308
subst 2198 1281 1195 1309 2309
refl 172
law 2311
subst 2197 171 1195 2310 2312
subst 2196 1196 282 1271 2313
refl 187
law 2315
subst 2195 172 282 2314 2316
subst 237 1989 1648 2193 2317
subst 237 1648 269 1988 2318
subst 237 269 238 1647 2319
subst 237 238 188 250 2320
mp 189 217 2321
intro 2322
+ 46 242
+ 225 722
= 2324 2325
= 1 233
subst 2327 103 109 119 1488
+ 183 181
refl 2329
law 2330
subst 2326 109 103 2328 2331
mp 186 2323 2332
mp 178 179 2333
intro 2334
mp 164 166 2335
intro 2336
mp 151 119 2337
intro 2338
gen 2339
mp 112 119 2340
intro 2341
dne 2342
mp 135 119 2343
intro 2344
gen 2345
mp 115 119 2346
intro 2347
dne 2348
intro 2349
mp 118 119 2350
+ 229 122
+ 74 2352
+ 220 126
+ 73 2354
= 2353 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
* 120 73
* 136 81
+ 2363 2364
+ 2365 98
+ 2366 138
+ 76 2367
* 136 73
+ 2369 218
+ 2370 96
+ 2371 142
+ 74 2372
= 2368 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
+ 96 17
* 76 2381
+ 2382 121
+ 229 2383
+ 74 2384
* 120 2381
+ 2386 77
+ 220 2387
+ 73 2388
= 2385 2389
imp 2390 89
all 2391
imp 2392 89
spec 2378 1130 119
* 74 1130
* 76 383
+ 2395 2396
+ 101 2397
+ 73 2398
* 76 1130
* 74 383
+ 2400 2401
+ 107 2402
+ 81 2403
= 2399 2404
spec 2391 383 119
* 80 45
* 87 0
+ 2407 2408
* 87 45
* 80 0
+ 2410 2411
= 2409 2412
+ 2399 2412
+ 2404 2412
= 2414 2415
+ 81 5
* 120 2417
+ 2382 2418
+ 229 2419
+ 74 2420
+ 2421 1
* 76 2417
+ 2386 2423
+ 220 2424
+ 73 2425
+ 2426 1
= 2422 2427
= 2421 2426
imp 2428 2429
+ 81 82
* 120 2431
+ 73 17
* 136 2433
+ 2432 2434
+ 2366 2435
+ 76 2436
+ 2437 1
= 2438 8
= 2437 5
imp 2439 2440
all 2441
spec 40 2399 119
spec 2442 2404 2443
spec 2430 2412 2444
mp 2416 2445 119
intro 2446
+ 98 222
+ 73 2448
* 2449 45
+ 82 231
+ 74 2451
* 2452 0
+ 2450 2453
+ 2421 2454
= 2455 1
+ 2404 2409
+ 2426 2454
= 2427 2458
* 2452 45
* 2449 0
+ 2460 2461
= 1 2462
refl 2409
law 2464
subst 2463 2409 2412 119 2465
refl 2415
law 2467
subst 2459 2412 2409 2466 2468
+ 2426 2462
= 1 2470
= 2470 1
+ 257 273
+ 256 2473
+ 255 2474
+ 82 2475
+ 254 2476
+ 251 2477
+ 17 73
+ 253 2479
+ 252 2480
+ 2478 2481
+ 294 286
+ 293 2483
+ 258 2484
+ 98 2485
+ 284 2486
+ 254 2487
+ 82 74
+ 292 2489
+ 291 2490
+ 2488 2491
= 2492 1
+ 2477 2481
+ 251 2494
+ 2487 2491
+ 254 2496
= 2497 306
= 2496 1
+ 2476 2481
+ 254 2500
+ 2486 2491
+ 284 2502
= 2503 331
= 2502 1
+ 2475 2481
+ 82 2506
+ 2485 2491
+ 98 2508
= 2509 168
= 2508 1
+ 2474 2481
+ 255 2512
+ 2484 2491
+ 258 2514
= 2515 435
= 2514 1
+ 17 261
+ 253 2518
+ 252 2519
+ 256 2520
+ 82 314
+ 292 2522
+ 291 2523
+ 293 2524
= 2525 1
+ 256 2519
+ 252 2527
+ 293 2523
+ 291 2529
= 2530 327
= 2529 1
+ 256 2518
+ 253 2533
+ 293 2522
+ 292 2535
= 2536 329
spec 1443 261 1444
refl 2534
law 2539
subst 2537 2533 414 2538 2540
spec 1330 2518 1337
subst 2532 2534 415 2541 2542
refl 2528
law 2544
subst 2531 2527 415 2543 2545
spec 1344 2519 1345
subst 2526 2528 416 2546 2547
+ 2473 2481
+ 256 2549
+ 2483 2491
+ 293 2551
= 2552 505
= 2551 1
+ 17 260
+ 253 2555
+ 252 2556
+ 257 2557
+ 82 313
+ 292 2559
+ 291 2560
+ 294 2561
= 2562 1
+ 257 2556
+ 252 2564
+ 294 2560
+ 291 2566
= 2567 327
= 2566 1
+ 257 2555
+ 253 2570
+ 294 2559
+ 292 2572
= 2573 329
+ 294 378
+ 82 507
= 2575 2576
spec 1373 17 1374
spec 2577 260 2578
refl 2571
law 2580
subst 2574 2570 2518 2579 2581
+ 294 329
= 2583 2232
spec 1373 253 1374
spec 2584 2555 2585
subst 2569 2571 2519 2582 2586
refl 2565
law 2588
subst 2568 2564 2519 2587 2589
spec 1368 2556 1375
subst 2563 2565 2520 2590 2591
+ 273 2481
+ 257 2593
+ 286 2491
+ 294 2595
= 2596 507
= 2595 1
+ 17 259
+ 253 2599
+ 252 2600
+ 258 2601
+ 82 312
+ 292 2603
+ 291 2604
+ 285 2605
= 2606 1
+ 258 2600
+ 252 2608
+ 285 2604
+ 291 2610
= 2611 327
= 2610 1
+ 258 2599
+ 253 2614
+ 285 2603
+ 292 2616
= 2617 329
spec 534 259 535
refl 2615
law 2620
subst 2618 2614 2555 2619 2621
spec 543 2599 544
subst 2613 2615 2556 2622 2623
refl 2609
law 2625
subst 2612 2608 2556 2624 2626
spec 552 2600 553
subst 2607 2609 2557 2627 2628
+ 81 2481
+ 258 2630
+ 73 2491
+ 285 2632
= 2633 439
= 2632 1
+ 81 2480
+ 252 2636
+ 73 2490
+ 291 2638
= 2639 327
= 2638 1
+ 81 2479
+ 253 2642
+ 73 2489
+ 292 2644
= 2645 329
spec 611 73 612
refl 2643
law 2648
subst 2646 2642 2599 2647 2649
spec 620 2479 621
subst 2641 2643 2600 2650 2651
refl 2637
law 2653
subst 2640 2636 2600 2652 2654
spec 629 2480 630
subst 2635 2637 2601 2655 2656
refl 2631
law 2658
subst 2634 2630 2601 2657 2659
spec 638 2481 644
subst 2598 2631 2602 2660 2661
subst 2598 2602 2557 2629 2662
refl 2594
law 2664
subst 2597 2593 2557 2663 2665
+ 2483 1
+ 294 636
= 2667 2668
spec 1936 273 1937
spec 2669 2481 2670
subst 2554 2594 2558 2666 2671
subst 2554 2558 2520 2592 2672
refl 2550
law 2674
subst 2553 2549 2520 2673 2675
+ 2484 1
+ 293 2667
= 2677 2678
spec 1386 2473 1387
spec 2679 2481 2680
subst 2517 2550 2521 2676 2681
subst 2517 2521 416 2548 2682
refl 2513
law 2684
subst 2516 2512 416 2683 2685
+ 2485 1
+ 258 2677
= 2687 2688
spec 657 2474 658
spec 2689 2481 2690
subst 2511 2513 417 2686 2691
subst 2511 417 360 463 2692
refl 2507
law 2694
subst 2510 2506 360 2693 2695
+ 2486 1
+ 98 2687
= 2697 2698
spec 671 2475 672
spec 2699 2481 2700
subst 2505 2507 361 2696 2701
subst 2505 361 310 407 2702
refl 2501
law 2704
subst 2504 2500 310 2703 2705
+ 2487 1
+ 284 2697
= 2707 2708
spec 686 2476 687
spec 2709 2481 2710
subst 2499 2501 311 2706 2711
subst 2499 311 268 351 2712
refl 2495
law 2714
subst 2498 2494 268 2713 2715
+ 2488 1
+ 254 2707
= 2717 2718
spec 702 2477 703
spec 2719 2481 2720
subst 2493 2495 269 2716 2721
+ 2478 2409
+ 2488 2462
= 2724 2717
= 2462 1
+ 2481 0
add0 2481
law 2728
+ 2481 2408
+ 2491 2461
+ 2491 1
= 2731 2732
= 2461 1
+ 82 81
+ 254 2735
+ 251 2736
* 2737 0
mul0 2737
law 2739
= 2461 722
= 2449 1
+ 254 82
+ 251 2743
+ 81 2744
+ 284 98
+ 254 2746
+ 73 2747
= 2748 1
+ 81 2743
+ 251 2750
+ 73 2746
+ 254 2752
= 2753 306
= 2752 1
+ 254 2431
+ 73 98
+ 284 2757
= 2758 331
spec 760 82 761
refl 2756
law 2761
subst 2759 2431 2735 2760 2762
spec 786 82 787
subst 2755 2756 2736 2763 2764
refl 2751
law 2766
subst 2754 2750 2736 2765 2767
spec 795 2743 796
subst 2749 2751 2737 2768 2769
= 2449 586
= 2448 1
+ 82 801
+ 98 803
= 2774 1
+ 82 254
+ 251 2776
+ 98 284
+ 254 2778
= 2779 306
= 168 965
spec 15 82 119
spec 2781 254 2782
refl 2777
law 2784
subst 2780 2776 2743 2783 2785
spec 828 254 829
subst 2775 2777 2744 2786 2787
= 2448 168
refl 86
law 2790
subst 2789 85 801 936 2791
subst 2772 2773 2744 2788 2792
refl 87
law 2794
subst 2771 86 2744 2793 2795
subst 2742 2745 2737 2770 2796
refl 2408
law 2798
subst 2741 87 2737 2797 2799
subst 2734 2738 0 2740 2800
refl 2730
law 2802
subst 2733 2408 0 2801 2803
+ 1 2461
= 2462 2805
= 2460 1
* 2481 45
* 2491 45
= 2809 1
* 2480 45
+ 1011 2811
* 2490 45
+ 1014 2813
= 2814 1
+ 252 2811
+ 291 2813
= 2817 327
= 2813 1
* 2479 45
+ 1022 2820
* 2489 45
+ 1025 2822
= 2823 1
+ 253 2820
+ 292 2822
= 2826 329
= 2822 1
+ 1033 1056
+ 1036 1059
= 2830 1
+ 17 1056
+ 82 1059
= 2833 378
refl 2832
law 2835
subst 2834 1056 73 1065 2836
= 2830 1069
refl 2829
law 2839
subst 2838 1033 17 1121 2840
subst 2831 2832 2479 2837 2841
* 2489 1
+ 1127 84
= 2843 2844
spec 1135 73 1136
spec 2845 45 2846
subst 2828 2829 2479 2842 2847
refl 2825
law 2849
subst 2827 2820 2479 2848 2850
+ 1 2822
= 2823 2852
refl 2821
law 2854
subst 2853 1022 253 1145 2855
subst 2824 2825 2480 2851 2856
* 2490 1
+ 1151 2843
= 2858 2859
spec 1160 2479 1161
spec 2860 45 2861
subst 2819 2821 2480 2857 2862
refl 2816
law 2864
subst 2818 2811 2480 2863 2865
+ 1 2813
= 2814 2867
refl 2812
law 2869
subst 2868 1011 252 1170 2870
subst 2815 2816 2481 2866 2871
* 2491 1
+ 1176 2858
= 2873 2874
spec 1185 2480 1186
spec 2875 45 2876
subst 2810 2812 2481 2872 2877
= 2460 46
= 2452 1
+ 253 17
+ 252 2881
+ 73 2882
+ 292 82
+ 291 2884
+ 74 2885
= 2886 1
+ 73 2881
+ 252 2888
+ 74 2884
+ 291 2890
= 2891 327
= 2890 1
+ 253 2433
+ 74 82
+ 292 2895
= 2896 329
spec 1227 17 1228
refl 2894
law 2899
subst 2897 2433 2479 2898 2900
spec 1259 17 1260
subst 2893 2894 2480 2901 2902
refl 2889
law 2904
subst 2892 2888 2480 2903 2905
spec 1268 2881 1269
subst 2887 2889 2481 2906 2907
= 2452 590
= 2451 1
+ 17 1274
+ 82 1276
= 2912 1
+ 17 253
+ 252 2914
+ 82 292
+ 291 2916
= 2917 327
= 378 1458
spec 15 17 119
spec 2919 253 2920
refl 2915
law 2922
subst 2918 2914 2881 2921 2923
spec 1306 253 1307
subst 2913 2915 2882 2924 2925
= 2451 378
refl 79
law 2928
subst 2927 78 1274 1429 2929
subst 2910 2911 2882 2926 2930
refl 80
law 2932
subst 2909 79 2882 2931 2933
subst 2880 2883 2481 2908 2934
refl 2407
law 2936
subst 2879 80 2481 2935 2937
subst 2807 2808 2481 2878 2938
subst 2806 2407 2481 2939 2465
subst 2726 2730 2727 2804 2940
subst 2726 2727 2481 2729 2941
refl 2723
law 2943
subst 2725 2409 2481 2942 2944
+ 1 2462
= 2470 2946
= 2426 1
+ 257 258
+ 256 2949
+ 255 2950
+ 82 2951
+ 254 2952
+ 251 2953
+ 81 2954
+ 294 285
+ 293 2956
+ 258 2957
+ 98 2958
+ 284 2959
+ 254 2960
+ 73 2961
= 2962 1
+ 81 2953
+ 251 2964
+ 73 2960
+ 254 2966
= 2967 306
= 2966 1
+ 81 2952
+ 254 2970
+ 73 2959
+ 284 2972
= 2973 331
= 2972 1
+ 81 2951
+ 82 2976
+ 73 2958
+ 98 2978
= 2979 168
= 2978 1
+ 81 2950
+ 255 2982
+ 73 2957
+ 258 2984
= 2985 435
= 2984 1
+ 81 2949
+ 256 2988
+ 73 2956
+ 293 2990
= 2991 505
= 2990 1
+ 257 754
+ 294 756
= 2995 507
refl 2994
law 2997
subst 2996 754 273 762 2998
spec 588 258 595
subst 2993 2994 2473 2999 3000
refl 2989
law 3002
subst 2992 2988 2473 3001 3003
spec 602 2949 603
subst 2987 2989 2474 3004 3005
refl 2983
law 3007
subst 2986 2982 2474 3006 3008
spec 768 2950 769
subst 2981 2983 2475 3009 3010
refl 2977
law 3012
subst 2980 2976 2475 3011 3013
spec 777 2951 778
subst 2975 2977 2476 3014 3015
refl 2971
law 3017
subst 2974 2970 2476 3016 3018
spec 786 2952 787
subst 2969 2971 2477 3019 3020
refl 2965
law 3022
subst 2968 2964 2477 3021 3023
spec 795 2953 796
subst 2963 2965 2478 3024 3025
= 2426 586
= 2425 1
+ 254 1192
+ 251 3029
+ 726 3030
+ 284 1197
+ 254 3032
+ 731 3033
= 3034 1
+ 254 2951
+ 251 3036
+ 82 3037
+ 284 2958
+ 254 3039
+ 98 3040
= 3041 1
+ 82 3036
+ 251 3043
+ 98 3039
+ 254 3045
= 3046 306
spec 820 2951 821
refl 3044
law 3049
subst 3047 3043 2953 3048 3050
spec 828 3036 829
subst 3042 3044 2954 3051 3052
+ 725 3030
+ 82 3054
+ 730 3033
+ 98 3056
= 3057 168
= 3056 1
+ 254 2950
+ 251 3060
+ 255 3061
+ 284 2957
+ 254 3063
+ 258 3064
= 3065 1
+ 255 3060
+ 251 3067
+ 258 3063
+ 254 3069
= 3070 306
spec 852 2950 853
refl 3068
law 3073
subst 3071 3067 3036 3072 3074
spec 860 3060 861
subst 3066 3068 3037 3075 3076
+ 258 3030
+ 255 3078
+ 285 3033
+ 258 3080
= 3081 435
= 3080 1
+ 258 3029
+ 251 3084
+ 285 3032
+ 254 3086
= 3087 306
= 3086 1
+ 258 1192
+ 254 3090
+ 285 1197
+ 284 3092
= 3093 331
= 3092 1
+ 258 257
+ 256 3096
+ 285 294
+ 293 3098
= 3099 505
spec 876 257 877
refl 3097
law 3102
subst 3100 3096 2949 3101 3103
spec 525 257 526
subst 3095 3097 2950 3104 3105
refl 3091
law 3107
subst 3094 3090 2950 3106 3108
+ 285 331
= 3110 1538
spec 516 254 517
spec 3111 1192 3112
subst 3089 3091 3060 3109 3113
refl 3085
law 3115
subst 3088 3084 3060 3114 3116
spec 884 3029 885
subst 3083 3085 3061 3117 3118
refl 3079
law 3120
subst 3082 3078 3061 3119 3121
spec 893 3030 894
subst 3059 3079 3062 3122 3123
subst 3059 3062 3037 3077 3124
refl 3055
law 3126
subst 3058 3054 3037 3125 3127
spec 903 3030 904
subst 3035 3055 3038 3128 3129
subst 3035 3038 2954 3053 3130
+ 726 2402
+ 731 2424
= 3133 901
= 2424 1
+ 254 256
+ 251 257
+ 3136 3137
+ 284 293
+ 254 294
+ 3139 3140
= 3141 1
+ 251 1192
+ 254 3143
spec 1516 1192 1517
+ 256 3137
+ 254 3146
+ 293 3140
+ 284 3148
= 3149 331
spec 1777 257 1778
refl 3147
law 3152
subst 3150 3146 3143 3151 3153
+ 3139 1
= 3155 1767
spec 686 256 687
spec 3156 3137 3157
subst 3142 3147 3144 3154 3158
subst 3142 3144 3030 3145 3159
+ 3136 2401
+ 3139 2423
= 3162 3155
= 2423 1
* 74 1578
+ 5 81
* 76 3166
= 3167 1
+ 84 97
+ 83 226
= 3170 1
+ 251 97
+ 254 226
= 3173 306
refl 3172
law 3175
subst 3174 97 257 1472 3176
= 3170 2285
refl 3169
law 3179
subst 3178 84 251 922 3180
subst 3171 3172 3137 3177 3181
spec 1568 96 1574
subst 3168 3169 3137 3182 3183
= 2423 77
spec 1622 1 1623
refl 2401
law 3187
subst 3185 383 1578 3186 3188
subst 3164 3165 3137 3184 3189
refl 3161
law 3191
subst 3163 2401 3137 3190 3192
+ 1 2423
= 2424 3194
= 2386 1
+ 5 98
* 76 3197
+ 17 96
* 120 3199
= 3200 1
+ 83 99
+ 221 227
= 3203 1
+ 254 99
+ 284 227
= 3206 331
refl 3205
law 3208
subst 3207 99 256 1466 3209
= 3203 1470
refl 3202
law 3212
subst 3211 83 254 931 3213
subst 3204 3205 3136 3210 3214
spec 1610 98 1616
subst 3201 3202 3136 3215 3216
= 2386 121
spec 1579 5 1580
refl 2400
law 3220
subst 3218 1130 3197 3219 3221
subst 3196 3198 3136 3217 3222
refl 2402
law 3224
subst 3195 2400 3136 3223 3225
subst 3135 3161 3138 3193 3226
subst 3135 3138 3030 3160 3227
refl 3132
law 3229
subst 3134 2402 3030 3228 3230
+ 1 2424
= 2425 3232
refl 2403
law 3234
subst 3233 107 726 988 3235
subst 3028 3132 3031 3231 3236
subst 3028 3031 2954 3131 3237
refl 2404
law 3239
subst 3027 2403 2954 3238 3240
subst 2948 2955 2478 3026 3241
refl 2457
law 3243
subst 2947 2404 2478 3242 3244
subst 2472 2723 2482 2945 3245
subst 2472 2482 269 2722 3246
subst 2471 2457 269 3247 3244
+ 258 73
+ 257 3249
+ 256 3250
+ 255 3251
+ 17 3252
+ 253 3253
+ 252 3254
+ 3255 2737
+ 285 74
+ 294 3257
+ 293 3258
+ 258 3259
+ 82 3260
+ 292 3261
+ 291 3262
+ 98 73
+ 284 3264
+ 254 3265
+ 3263 3266
= 3267 1
+ 3254 2737
+ 252 3269
+ 3262 3266
+ 291 3271
= 3272 327
= 3271 1
+ 3253 2737
+ 253 3275
+ 3261 3266
+ 292 3277
= 3278 329
= 3277 1
+ 3252 2737
+ 17 3281
+ 3260 3266
+ 82 3283
= 3284 378
= 3283 1
+ 82 262
+ 254 3287
+ 251 3288
+ 255 3289
+ 98 315
+ 284 3291
+ 254 3292
+ 258 3293
= 3294 1
+ 255 3288
+ 251 3296
+ 258 3292
+ 254 3298
= 3299 306
= 3298 1
+ 255 3287
+ 254 3302
+ 258 3291
+ 284 3304
= 3305 331
spec 950 262 951
refl 3303
law 3308
subst 3306 3302 264 3307 3309
spec 852 3287 853
subst 3301 3303 1689 3310 3311
refl 3297
law 3313
subst 3300 3296 1689 3312 3314
spec 860 3288 861
subst 3295 3297 1690 3315 3316
+ 3251 2737
+ 255 3318
+ 3259 3266
+ 258 3320
= 3321 435
= 3320 1
+ 82 261
+ 254 3324
+ 251 3325
+ 256 3326
+ 98 314
+ 284 3328
+ 254 3329
+ 293 3330
= 3331 1
+ 256 3325
+ 251 3333
+ 293 3329
+ 254 3335
= 3336 306
= 3335 1
+ 256 3324
+ 254 3339
+ 293 3328
+ 284 3341
= 3342 331
spec 1759 261 1760
refl 3340
law 3345
subst 3343 3339 3287 3344 3346
spec 1768 3324 1769
subst 3338 3340 3288 3347 3348
refl 3334
law 3350
subst 3337 3333 3288 3349 3351
spec 1777 3325 1778
subst 3332 3334 3289 3352 3353
+ 3250 2737
+ 256 3355
+ 3258 3266
+ 293 3357
= 3358 505
= 3357 1
+ 82 260
+ 254 3361
+ 251 3362
+ 257 3363
+ 98 313
+ 284 3365
+ 254 3366
+ 294 3367
= 3368 1
+ 257 3362
+ 251 3370
+ 294 3366
+ 254 3372
= 3373 306
= 3372 1
+ 257 3361
+ 254 3376
+ 294 3365
+ 284 3378
= 3379 331
spec 1825 260 1826
refl 3377
law 3382
subst 3380 3376 3324 3381 3383
spec 1834 3361 1835
subst 3375 3377 3325 3384 3385
refl 3371
law 3387
subst 3374 3370 3325 3386 3388
spec 1843 3362 1844
subst 3369 3371 3326 3389 3390
+ 3249 2737
+ 257 3392
+ 3257 3266
+ 294 3394
= 3395 507
= 3394 1
+ 82 259
+ 254 3398
+ 251 3399
+ 258 3400
+ 98 312
+ 284 3402
+ 254 3403
+ 285 3404
= 3405 1
+ 258 3399
+ 251 3407
+ 285 3403
+ 254 3409
= 3410 306
= 3409 1
+ 258 3398
+ 254 3413
+ 285 3402
+ 284 3415
= 3416 331
+ 285 168
+ 98 439
= 3418 3419
spec 516 82 517
spec 3420 259 3421
refl 3414
law 3423
subst 3417 3413 3361 3422 3424
spec 3111 3398 3112
subst 3412 3414 3362 3425 3426
refl 3408
law 3428
subst 3411 3407 3362 3427 3429
spec 884 3399 885
subst 3406 3408 3363 3430 3431
+ 73 2737
+ 258 3433
+ 74 3266
+ 285 3435
= 3436 439
= 3435 1
+ 73 2736
+ 251 3439
+ 74 3265
+ 254 3441
= 3442 306
= 3441 1
+ 73 2735
+ 254 3445
+ 74 3264
+ 284 3447
= 3448 331
= 3447 1
+ 82 1877
+ 98 1879
= 3452 168
refl 3451
law 3454
subst 3453 1877 259 1882 3455
spec 1906 81 1907
subst 3450 3451 3398 3456 3457
refl 3446
law 3459
subst 3449 3445 3398 3458 3460
spec 1915 2735 1916
subst 3444 3446 3399 3461 3462
refl 3440
law 3464
subst 3443 3439 3399 3463 3465
spec 1924 2736 1925
subst 3438 3440 3400 3466 3467
refl 3434
law 3469
subst 3437 3433 3400 3468 3470
+ 3257 1
= 3472 1887
spec 642 73 643
spec 3473 2737 3474
subst 3397 3434 3401 3471 3475
subst 3397 3401 3363 3432 3476
refl 3393
law 3478
subst 3396 3392 3363 3477 3479
+ 3258 1
+ 294 3472
= 3481 3482
spec 1936 3249 1937
spec 3483 2737 3484
subst 3360 3393 3364 3480 3485
subst 3360 3364 3326 3391 3486
refl 3356
law 3488
subst 3359 3355 3326 3487 3489
+ 3259 1
+ 293 3481
= 3491 3492
spec 1386 3250 1387
spec 3493 2737 3494
subst 3323 3356 3327 3490 3495
subst 3323 3327 3289 3354 3496
refl 3319
law 3498
subst 3322 3318 3289 3497 3499
+ 3260 1
+ 258 3491
= 3501 3502
spec 657 3251 658
spec 3503 2737 3504
subst 3286 3319 3290 3500 3505
subst 3286 3290 1690 3317 3506
refl 3282
law 3508
subst 3285 3281 1690 3507 3509
+ 3261 1
+ 82 3501
= 3511 3512
spec 1400 3252 1401
spec 3513 2737 3514
subst 3280 3282 1691 3510 3515
subst 3280 1691 1670 1714 3516
refl 3276
law 3518
subst 3279 3275 1670 3517 3519
+ 3262 1
+ 292 3511
= 3521 3522
spec 1970 3253 1971
spec 3523 2737 3524
subst 3274 3276 1671 3520 3525
subst 3274 1671 1651 1682 3526
refl 3270
law 3528
subst 3273 3269 1651 3527 3529
+ 3263 1
+ 291 3521
= 3531 3532
spec 1983 3254 1984
spec 3533 2737 3534
subst 3268 3270 1652 3530 3535
subst 3268 1652 269 1663 3536
+ 3255 2412
+ 3263 2454
= 3539 3531
= 2454 1
+ 2737 0
add0 2737
law 3543
+ 2737 2411
+ 3266 2453
+ 3266 1
= 3546 3547
= 2453 1
* 2481 0
mul0 2481
law 3551
= 2453 722
refl 2411
law 3554
subst 3553 80 2481 2935 3555
subst 3549 3550 0 3552 3556
refl 3545
law 3558
subst 3548 2411 0 3557 3559
+ 1 2453
= 2454 3561
= 2450 1
* 2737 45
* 3266 45
= 3565 1
* 2736 45
+ 2017 3567
* 3265 45
+ 2020 3569
= 3570 1
+ 251 3567
+ 254 3569
= 3573 306
= 3569 1
* 2735 45
+ 2020 3576
* 3264 45
+ 2030 3578
= 3579 1
+ 254 3576
+ 284 3578
= 3582 331
= 3578 1
+ 1036 2059
+ 2040 1056
= 3586 1
+ 82 2059
+ 98 1056
= 3589 168
refl 3588
law 3591
subst 3590 2059 81 2067 3592
= 3586 2071
refl 3585
law 3595
subst 3594 1036 82 2119 3596
subst 3587 3588 2735 3593 3597
* 3264 1
+ 1132 2080
= 3599 3600
spec 2131 81 2132
spec 3601 45 3602
subst 3584 3585 2735 3598 3603
refl 3581
law 3605
subst 3583 3576 2735 3604 3606
+ 1 3578
= 3579 3608
refl 3577
law 3610
subst 3609 2020 254 2141 3611
subst 3580 3581 2736 3607 3612
* 3265 1
+ 2147 3599
= 3614 3615
spec 2154 2735 2155
spec 3616 45 3617
subst 3575 3577 2736 3613 3618
refl 3572
law 3620
subst 3574 3567 2736 3619 3621
+ 1 3569
= 3570 3623
refl 3568
law 3625
subst 3624 2017 251 2164 3626
subst 3571 3572 2737 3622 3627
* 3266 1
+ 2170 3614
= 3629 3630
spec 2176 2736 2177
spec 3631 45 3632
subst 3566 3568 2737 3628 3633
= 2450 46
refl 2410
law 3636
subst 3635 87 2737 2797 3637
subst 3563 3564 2737 3634 3638
refl 2412
law 3640
subst 3562 2410 2737 3639 3641
subst 3541 3545 3542 3560 3642
subst 3541 3542 2737 3544 3643
refl 3538
law 3645
subst 3540 2412 2737 3644 3646
+ 1 2454
= 2455 3648
= 2421 1
+ 17 2951
+ 253 3651
+ 252 3652
+ 73 3653
+ 82 2958
+ 292 3655
+ 291 3656
+ 74 3657
= 3658 1
+ 73 3652
+ 252 3660
+ 74 3656
+ 291 3662
= 3663 327
= 3662 1
+ 73 3651
+ 253 3666
+ 74 3655
+ 292 3668
= 3669 329
= 3668 1
+ 73 2951
+ 17 3672
+ 74 2958
+ 82 3674
= 3675 378
= 3674 1
+ 73 2950
+ 255 3678
+ 74 2957
+ 258 3680
= 3681 435
= 3680 1
+ 73 2949
+ 256 3684
+ 74 2956
+ 293 3686
= 3687 505
= 3686 1
+ 73 258
+ 257 3690
+ 74 285
+ 294 3692
= 3693 507
spec 1227 258 1228
refl 3691
law 3696
subst 3694 3690 3249 3695 3697
+ 74 507
= 3699 1932
spec 1240 257 1241
spec 3700 258 3701
subst 3689 3691 3250 3698 3702
refl 3685
law 3704
subst 3688 3684 3250 3703 3705
spec 1235 2949 1242
subst 3683 3685 3251 3706 3707
refl 3679
law 3709
subst 3682 3678 3251 3708 3710
spec 1897 2950 1898
subst 3677 3679 3252 3711 3712
refl 3673
law 3714
subst 3676 3672 3252 3713 3715
spec 1250 2951 1251
subst 3671 3673 3253 3716 3717
refl 3667
law 3719
subst 3670 3666 3253 3718 3720
spec 1259 3651 1260
subst 3665 3667 3254 3721 3722
refl 3661
law 3724
subst 3664 3660 3254 3723 3725
spec 1268 3652 1269
subst 3659 3661 3255 3726 3727
= 2421 590
= 2420 1
+ 253 725
+ 252 3731
+ 1193 3732
+ 292 730
+ 291 3734
+ 1198 3735
= 3736 1
+ 253 2951
+ 252 3738
+ 17 3739
+ 292 2958
+ 291 3741
+ 82 3742
= 3743 1
+ 17 3738
+ 252 3745
+ 82 3741
+ 291 3747
= 3748 327
spec 1293 2951 1299
refl 3746
law 3751
subst 3749 3745 3652 3750 3752
spec 1306 3738 1307
subst 3744 3746 3653 3753 3754
+ 1192 3732
+ 17 3756
+ 1197 3735
+ 82 3758
= 3759 378
= 3758 1
+ 255 2949
+ 253 3762
+ 252 3763
+ 256 3764
+ 258 2956
+ 292 3766
+ 291 3767
+ 293 3768
= 3769 1
+ 256 3763
+ 252 3771
+ 293 3767
+ 291 3773
= 3774 327
= 3773 1
+ 256 3762
+ 253 3777
+ 293 3766
+ 292 3779
= 3780 329
spec 1751 2949 1752
refl 3778
law 3783
subst 3781 3777 2951 3782 3784
spec 1330 3762 1337
subst 3776 3778 3738 3785 3786
refl 3772
law 3788
subst 3775 3771 3738 3787 3789
spec 1344 3763 1345
subst 3770 3772 3739 3790 3791
+ 257 3732
+ 256 3793
+ 294 3735
+ 293 3795
= 3796 505
= 3795 1
+ 257 3731
+ 252 3799
+ 294 3734
+ 291 3801
= 3802 327
= 3801 1
+ 257 725
+ 253 3805
+ 294 730
+ 292 3807
= 3808 329
spec 1817 258 1818
refl 3806
law 3811
subst 3809 3805 3762 3810 3812
spec 2584 725 2585
subst 3804 3806 3763 3813 3814
refl 3800
law 3816
subst 3803 3799 3763 3815 3817
spec 1368 3731 1375
subst 3798 3800 3764 3818 3819
refl 3794
law 3821
subst 3797 3793 3764 3820 3822
spec 1383 3732 1388
subst 3761 3794 3765 3823 3824
subst 3761 3765 3739 3792 3825
refl 3757
law 3827
subst 3760 3756 3739 3826 3828
spec 1397 3732 1402
subst 3737 3757 3740 3829 3830
subst 3737 3740 3653 3755 3831
+ 1193 2397
+ 1198 2419
= 3834 1395
= 2419 1
+ 253 255
+ 252 258
+ 3837 3838
+ 292 258
+ 291 285
+ 3840 3841
= 3842 1
+ 252 725
+ 253 3844
spec 2210 725 2211
+ 255 3838
+ 253 3847
+ 258 3841
+ 292 3849
= 3850 329
spec 460 258 461
refl 3848
law 3853
subst 3851 3847 3844 3852 3854
+ 3840 1
= 3856 450
spec 1970 255 1971
spec 3857 3838 3858
subst 3843 3848 3845 3855 3859
subst 3843 3845 3732 3846 3860
+ 3837 2396
+ 3840 2418
= 3863 3856
= 2418 1
* 76 1578
* 120 3166
= 3867 1
+ 77 104
+ 125 218
= 3870 1
+ 252 104
+ 291 218
= 3873 327
refl 3872
law 3875
subst 3874 104 258 979 3876
= 3870 1602
refl 3869
law 3879
subst 3878 77 252 1418 3880
subst 3871 3872 3838 3877 3881
spec 1571 96 2259
subst 3868 3869 3838 3882 3883
= 2418 121
refl 2396
law 3886
subst 3885 383 1578 3186 3887
subst 3865 3866 3838 3884 3888
refl 3862
law 3890
subst 3864 2396 3838 3889 3891
+ 1 2418
= 2419 3893
= 2382 1
* 74 3197
* 76 3199
= 3897 1
+ 75 105
+ 230 104
= 3900 1
+ 253 105
+ 292 104
= 3903 329
refl 3902
law 3905
subst 3904 105 255 973 3906
= 3900 977
refl 3899
law 3909
subst 3908 75 253 1424 3910
subst 3901 3902 3837 3907 3911
spec 2293 98 2294
subst 3898 3899 3837 3912 3913
= 2382 77
refl 2395
law 3916
subst 3915 1130 3197 3219 3917
subst 3895 3896 3837 3914 3918
refl 2397
law 3920
subst 3894 2395 3837 3919 3921
subst 3836 3862 3839 3892 3922
subst 3836 3839 3732 3861 3923
refl 3833
law 3925
subst 3835 2397 3732 3924 3926
+ 1 2419
= 2420 3928
refl 2398
law 3930
subst 3929 101 1193 1481 3931
subst 3730 3833 3733 3927 3932
subst 3730 3733 3653 3832 3933
refl 2399
law 3935
subst 3729 2398 3653 3934 3936
subst 3650 3654 3255 3728 3937
refl 2414
law 3939
subst 3649 2399 3255 3938 3940
subst 2456 3538 3256 3647 3941
subst 2456 3256 269 3537 3942
subst 2456 269 2457 3248 3943
subst 2456 2457 2415 2469 3944
mp 2416 2447 3945
intro 3946
+ 46 2461
+ 2450 722
= 3948 3949
= 1 2452
subst 3951 80 87 119 2933
+ 2410 2408
refl 3953
law 3954
subst 3950 87 80 3952 3955
mp 2413 3947 3956
mp 2405 2406 3957
intro 3958
mp 2393 2394 3959
intro 3960
mp 2380 119 3961
intro 3962
gen 3963
mp 91 119 3964
intro 3965
dne 3966
mp 2362 119 3967
intro 3968
gen 3969
mp 94 119 3970
intro 3971
dne 3972
intro 3973
mp 117 2351 3974
intro 3975
gen 3976
gen 3977
gen 3978
gen 3979
gen 3980
gen 3981
gen 3982
gen 3983
intro 3984
+ 82 17
* 3986 5
= 3987 1
* 1 18
* 5 3986
= 3990 1
* 1 17
+ 3992 55
* 5 82
* 5 17
+ 3994 3995
= 3996 1
+ 61 55
* 82 5
+ 3999 3995
+ 3999 1
= 4000 4001
spec 57 1 119
spec 56 5 4003
refl 3998
law 4005
subst 4002 55 50 4004 4006
+ 1 3995
= 3996 4008
spec 56 17 4003
refl 3993
law 4011
subst 4009 3992 61 4010 4012
subst 3997 3998 68 4007 4013
* 5 378
+ 3994 50
= 4015 4016
spec 65 1 119
spec 64 17 4018
spec 4017 5 4019
subst 3991 3993 68 4014 4020
* 3986 1
* 1 3986
= 4022 4023
spec 57 18 119
spec 4024 1 4025
subst 3988 3989 68 4021 4026
gen 4027
gen 4028
gen 4029
mp 72 3985 4030
intro 4031
s 1
+ 5 4033
* 17 4034
* 17 4033
+ 60 4036
= 4035 4037
imp 63 4038
all 4039
+ 1 0
* 5 4041
* 5 0
+ 50 4043
= 4042 4044
ind 63
+ 5 0
* 17 4047
= 4048 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 4052 4053
* 17 0
= 1 4055
mul0 5
law 4057
refl 4043
law 4059
subst 4056 4043 0 4058 4060
refl 4051
law 4062
subst 4054 0 4043 4061 4063
= 1 4052
add0 50
law 4066
subst 4065 4051 50 4067 4063
subst 4050 4051 4044 4064 4068
= 4048 61
add0 1
law 4071
refl 4042
law 4073
subst 4070 4041 1 4072 4074
subst 4049 50 4044 4069 4075
mp 4045 4046 4076
+ 17 6
* 82 4078
= 4079 1
* 17 9
s 18
* 82 4082
= 4083 1
+ 59 17
* 82 18
+ 4086 82
= 4087 1
+ 62 17
* 82 17
+ 4090 3999
+ 4091 82
= 4092 1
+ 61 17
+ 60 4094
+ 3999 82
+ 4090 4096
+ 4090 1
= 4097 4098
* 82 6
= 1 4100
mulS 17 1
law 4102
refl 4036
law 4104
subst 4101 4036 4094 4103 4105
refl 4095
law 4107
subst 4099 4094 4036 4106 4108
+ 4091 1
+ 4090 4001
= 4110 4111
* 98 82
+ 4113 5
+ 4114 1
+ 4113 8
= 4115 4116
all 4117
spec 23 60 119
spec 4118 61 4119
spec 4112 17 4120
subst 4093 4095 4037 4109 4121
= 4087 1458
refl 4085
law 4124
subst 4123 59 62 119 4125
subst 4088 4089 4037 4122 4126
mulS 17 8
law 4128
subst 4084 4085 4037 4127 4129
= 4079 1127
addS 5 1
law 4132
refl 4035
law 4134
subst 4131 4034 9 4133 4135
subst 4080 4081 4037 4130 4136
intro 4137
gen 4138
mp 4040 4077 4139
gen 4140
gen 4141
mp 66 4032 4142
intro 4143
* 5 4033
* 4033 5
= 4145 4146
imp 56 4147
all 4148
= 722 42
ind 56
= 4043 1
* 0 5
= 1 4153
spec 43 1 119
refl 42
law 4156
subst 4154 42 0 4155 4157
mul0 1
law 4159
subst 4152 0 42 4158 4160
mp 4150 4151 4161
* 17 6
= 4163 1
+ 50 5
+ 60 17
= 4166 1
+ 55 5
* 6 17
= 1 4169
spec 53 1 119
spec 52 5 4171
refl 4146
law 4173
subst 4170 4146 4168 4172 4174
+ 1 17
= 4166 4176
refl 4165
law 4178
subst 4177 50 55 119 4179
subst 4167 4168 4146 4175 4180
mulS 5 1
law 4182
subst 4164 4165 4146 4181 4183
intro 4184
gen 4185
mp 4149 4162 4186
gen 4187
mp 58 4144 4188
intro 4189
* 6 4033
+ 4145 4033
= 4191 4192
imp 52 4193
all 4194
* 4033 0
+ 722 0
= 4196 4197
ind 52
* 6 0
= 4200 1
= 0 1
+ 4043 0
= 1 4203
add0 722
law 4205
refl 4197
law 4207
subst 4204 4197 722 4206 4208
= 1 4043
refl 722
law 4211
subst 4210 722 0 4160 4212
subst 4202 722 4197 4209 4213
mul0 4033
law 4215
subst 4201 0 4197 4214 4216
mp 4198 4199 4217
s 17
* 4219 6
= 4220 1
+ 49 6
* 4219 5
+ 4223 4219
= 4224 1
+ 51 6
+ 60 5
+ 4227 4219
= 4228 1
+ 51 5
s 4230
+ 4227 17
s 4232
= 4233 1
+ 4165 1
s 4235
+ 4166 5
s 4237
= 4238 1
+ 4165 4033
+ 4166 6
+ 1 6
= 4241 4242
= 1 4163
refl 4145
law 4245
subst 4244 4145 4165 4183 4246
refl 4240
law 4248
subst 4243 4165 4145 4247 4249
= 1 4241
addS 4165 1
law 4252
subst 4251 4240 4236 4253 4249
subst 4239 4240 4192 4250 4254
= 4233 4033
+ 4227 1
+ 4053 5
= 4257 4258
+ 4090 5
+ 4260 1
+ 4098 5
= 4261 4262
all 4263
spec 29 50 119
spec 4264 1 4265
spec 4259 5 4266
refl 4231
law 4268
subst 4256 4230 4235 4267 4269
subst 4234 4236 4192 4255 4270
addS 51 5
law 4272
subst 4229 4231 4192 4271 4273
+ 1 4219
= 4224 4275
refl 4222
law 4277
subst 4276 49 51 119 4278
subst 4225 4226 4192 4274 4279
mulS 6 1
law 4281
subst 4221 4222 4192 4280 4282
intro 4283
gen 4284
mp 4195 4218 4285
gen 4286
mp 54 4190 4287
intro 4288
* 5 45
= 4290 1
+ 722 1
+ 4043 5
= 4293 1
spec 3 1 119
= 4293 13
refl 4292
law 4297
subst 4296 722 0 4160 4298
subst 4294 2 1 4295 4299
mulS 1 0
law 4301
subst 4291 4292 1 4300 4302
gen 4303
mp 48 4289 4304
intro 4305
* 0 4033
= 4307 0
imp 43 4308
all 4309
* 0 0
= 4311 0
ind 43
mul0 0
law 4314
mp 4312 4313 4315
* 0 6
= 4317 1
+ 42 0
+ 4153 0
= 4320 1
add0 42
law 4322
subst 4321 42 0 119 4323
mulS 0 1
law 4325
subst 4318 4319 0 4324 4326
intro 4327
gen 4328
mp 4310 4316 4329
mp 44 4306 4330
intro 4331
+ 17 4033
= 4333 4034
imp 4334 37
imp 38 4335
all 4336
= 4047 4041
= 5 1
imp 4338 4339
ind 38
= 17 1
+ 17 0
= 4343 1
subst 4344 4041 1 4072 119
= 1 4343
add0 5
law 4347
refl 4047
law 4349
subst 4346 4047 5 4348 4350
subst 4342 4047 1 4345 4351
intro 4352
mp 4340 4341 4353
s 25
= 4355 9
inj 25 8
law 4357
+ 82 5
s 4359
= 4360 1
+ 82 6
= 4362 1
subst 4363 4034 9 4133 119
= 1 4362
addS 17 1
law 4366
refl 4333
law 4368
subst 4365 4333 4355 4367 4369
subst 4361 4333 9 4364 4370
mp 4356 4358 4371
mp 36 119 4372
intro 4373
intro 4374
gen 4375
mp 4337 4354 4376
gen 4377
gen 4378
mp 41 4332 4379
intro 4380
+ 82 18
= 4382 1
+ 3986 5
= 4384 1
+ 5 17
+ 4386 1
+ 17 82
+ 4388 1
+ 17 378
= 4389 4390
+ 4359 1
+ 82 8
= 4392 4393
all 4394
spec 23 5 119
spec 4395 17 4396
spec 4391 1 4397
= 4384 13
spec 2919 5 2920
refl 19
law 4401
subst 4399 18 4386 4400 4402
subst 4385 4387 31 4398 4403
= 1 4384
+ 3986 1
+ 82 25
= 4406 4407
spec 1400 5 1401
spec 4408 1 4409
subst 4405 19 20 4410 4402
subst 4383 19 31 4404 4411
gen 4412
gen 4413
gen 4414
mp 35 4381 4415
intro 4416
+ 17 13
+ 4359 17
= 1 4419
spec 1400 1 1401
spec 4394 5 4421
refl 26
law 4423
subst 4420 26 4418 4422 4424
= 4382 378
= 25 4176
spec 15 5 119
spec 4427 1 4428
refl 20
law 4430
subst 4426 8 13 4429 4431
subst 4383 4418 26 4425 4432
subst 4385 20 26 4433 4410
gen 4434
gen 4435
gen 4436
mp 30 4417 4437
intro 4438
+ 18 4033
+ 17 4034
= 4440 4441
imp 21 4442
all 4443
+ 8 0
+ 5 4041
= 4445 4446
ind 21
+ 18 0
= 4449 1
= 18 25
= 1 4047
refl 4041
law 4453
subst 4452 4041 1 4072 4454
refl 8
law 4456
subst 4451 1 4041 4455 4457
add0 8
law 4459
subst 4450 8 4446 4458 4460
mp 4447 4448 4461
+ 3986 6
= 4463 1
s 19
s 4384
= 4466 1
s 20
s 4382
= 4469 1
+ 17 9
+ 82 4082
= 4472 378
= 1 4078
refl 4034
law 4475
subst 4474 4034 9 4133 4476
refl 4471
law 4478
subst 4473 9 4034 4477 4479
= 1 4472
addS 17 8
law 4482
subst 4481 4471 4468 4483 4479
subst 4470 4471 4441 4480 4484
= 4466 4033
refl 4465
law 4487
subst 4486 19 20 119 4488
subst 4467 4468 4441 4485 4489
addS 18 1
law 4491
subst 4464 4465 4441 4490 4492
intro 4493
gen 4494
mp 4444 4462 4495
gen 4496
gen 4497
mp 24 4439 4498
intro 4499
+ 4033 5
= 4034 4501
imp 14 4502
all 4503
= 4041 2
ind 14
= 4047 1
+ 0 5
= 1 4508
refl 2
law 4510
subst 4509 2 1 4295 4511
subst 4507 1 2 4512 4072
mp 4505 4506 4513
= 4078 1
= 4082 1
s 13
+ 6 17
= 1 4518
spec 11 1 119
spec 10 5 4520
refl 4501
law 4522
subst 4519 4501 4517 4521 4523
= 4082 4033
refl 9
law 4526
subst 4525 8 13 119 4527
subst 4516 4517 4501 4524 4528
subst 4515 9 4501 4529 4133
intro 4530
gen 4531
mp 4504 4514 4532
gen 4533
mp 16 4500 4534
intro 4535
+ 6 4033
s 4034
= 4537 4538
imp 10 4539
all 4540
+ 4033 0
s 4041
= 4542 4543
ind 10
+ 6 0
= 4546 1
= 6 4033
refl 4033
law 4549
subst 4548 1 4041 4455 4550
add0 4033
law 4552
subst 4547 4033 4543 4551 4553
mp 4544 4545 4554
+ 4219 6
= 4556 1
s 7
+ 4219 5
s 4559
= 4560 1
s 9
s 4082
= 4563 4033
refl 4562
law 4565
subst 4564 9 4034 4477 4566
= 4560 4033
refl 4558
law 4569
subst 4568 7 9 119 4570
subst 4561 4562 4538 4567 4571
addS 6 1
law 4573
subst 4557 4558 4538 4572 4574
intro 4575
gen 4576
mp 4541 4555 4577
gen 4578
mp 12 4536 4579
intro 4580
+ 0 4033
= 4582 4033
imp 3 4583
all 4584
+ 0 0
= 4586 0
ind 3
add0 0
law 4589
mp 4587 4588 4590
+ 0 6
= 4592 1
s 2
s 4508
= 4595 4033
refl 4594
law 4597
subst 4596 2 1 119 4598
addS 0 1
law 4600
subst 4593 4594 4033 4599 4601
intro 4602
gen 4603
mp 4585 4591 4604
mp 4 4581 4605"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + ((((n1 * n4) + (n0 * n5)) + n7) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((((n0 * n4) + (n1 * n5)) + n6) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + ((((n1 * n4) + (n0 * n5)) + n7) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((((n0 * n4) + (n1 * n5)) + n6) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + ((((n1 * n4) + (n0 * n5)) + n7) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((((n0 * n4) + (n1 * n5)) + n6) + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + ((((n1 * n4) + (n0 * n5)) + n7) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((((n0 * n4) + (n1 * n5)) + n6) + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
