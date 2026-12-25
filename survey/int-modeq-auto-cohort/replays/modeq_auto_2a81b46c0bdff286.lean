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
v n3
+ 0 1
v n4
v n6
v n1
* 4 5
v n7
v n0
* 7 8
+ 6 9
+ 3 10
+ 2 11
v n2
+ 3 13
* 7 5
* 4 8
+ 15 16
+ 0 17
+ 14 18
= 12 19
bot
imp 20 21
all 22
imp 23 21
imp 24 21
all 25
imp 26 21
z
+ 28 10
+ 1 29
+ 28 17
+ 13 31
= 30 32
imp 33 21
all 34
imp 35 21
imp 36 21
all 37
imp 38 21
imp 27 39
imp 39 27
imp 41 21
imp 40 42
imp 43 21
all 44
all 45
all 46
all 47
all 48
all 49"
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
v n6
* 74 5
v n7
* 76 1
+ 75 77
+ 0 78
+ 73 79
* 76 5
* 74 1
+ 81 82
+ 0 83
+ 17 84
= 80 85
bot
imp 86 87
all 88
imp 89 87
imp 90 87
all 91
imp 92 87
v n5
+ 94 73
v n4
+ 96 78
+ 95 97
+ 96 17
+ 94 83
+ 99 100
= 98 101
imp 102 87
all 103
imp 104 87
imp 105 87
all 106
imp 107 87
imp 93 108
imp 108 93
hyp
v n8
* 112 1
+ 81 113
+ 0 114
+ 96 115
* 112 5
+ 117 77
+ 0 118
+ 73 119
= 116 120
imp 121 87
all 122
imp 123 87
imp 124 87
all 125
imp 126 87
v n9
* 128 1
+ 117 129
+ 0 130
+ 94 131
* 128 5
+ 133 113
+ 0 134
+ 96 135
= 132 136
imp 137 87
all 138
imp 139 87
imp 140 87
all 141
imp 142 87
* 76 17
+ 144 113
+ 0 145
+ 96 146
* 112 17
+ 148 77
+ 0 149
+ 73 150
= 147 151
imp 152 87
all 153
imp 154 87
spec 141 5 111
spec 153 1 111
* 98 45
* 101 0
+ 158 159
* 101 45
* 98 0
+ 161 162
= 160 163
+ 80 163
+ 85 163
= 165 166
+ 144 117
+ 0 168
+ 96 169
+ 170 1
+ 148 81
+ 0 172
+ 73 173
+ 174 1
= 171 175
= 170 174
imp 176 177
* 112 73
* 128 17
+ 179 180
+ 0 181
+ 94 182
+ 183 1
= 184 8
= 183 5
imp 185 186
all 187
spec 40 80 111
spec 188 85 189
spec 178 163 190
mp 167 191 111
intro 192
+ 74 172
+ 95 194
* 195 45
+ 74 96
+ 94 168
+ 197 198
* 199 0
+ 196 200
+ 170 201
= 202 1
+ 85 160
+ 174 201
= 175 205
* 199 45
* 195 0
+ 207 208
= 1 209
refl 160
law 211
subst 210 160 163 111 212
refl 166
law 214
subst 206 163 160 213 215
* 1 74
* 1 76
* 5 74
* 5 76
+ 96 94
+ 73 221
+ 17 222
+ 220 223
+ 219 224
+ 218 225
+ 217 226
+ 174 209
= 1 228
= 228 1
+ 220 17
+ 217 231
+ 219 222
+ 218 233
+ 232 234
* 17 112
+ 236 73
+ 220 237
* 5 112
* 17 76
+ 94 74
+ 96 241
+ 240 242
+ 239 243
+ 238 244
= 245 1
+ 231 234
+ 217 247
+ 237 244
+ 220 249
+ 220 1
= 250 251
= 249 1
+ 219 223
+ 218 254
+ 220 255
+ 73 242
+ 240 257
+ 239 258
+ 236 259
= 260 1
+ 220 254
+ 218 262
+ 236 258
+ 239 264
+ 239 1
= 265 266
+ 240 1
+ 236 268
+ 236 1
+ 240 270
= 269 271
* 73 128
+ 273 8
+ 273 1
+ 5 275
= 274 276
all 277
spec 34 220 111
spec 278 219 279
spec 272 223 280
refl 263
law 282
subst 267 262 225 281 283
+ 236 266
+ 239 270
= 285 286
spec 278 218 279
spec 287 254 288
subst 261 263 226 284 289
+ 17 234
+ 220 291
+ 73 244
+ 236 293
= 294 270
= 293 1
+ 17 233
+ 218 297
+ 73 243
+ 239 299
= 300 266
+ 73 268
+ 73 1
+ 240 303
= 302 304
+ 96 8
+ 96 1
+ 5 307
= 306 308
all 309
spec 34 17 111
spec 310 219 311
spec 305 222 312
refl 298
law 314
subst 301 297 254 313 315
+ 73 266
+ 239 303
= 317 318
spec 310 218 311
spec 319 233 320
subst 296 298 255 316 321
refl 292
law 323
subst 295 291 255 322 324
+ 237 1
+ 236 303
= 326 327
+ 273 5
+ 329 1
= 330 274
all 331
spec 23 220 111
spec 332 17 333
spec 328 234 334
subst 253 292 256 325 335
subst 253 256 226 290 336
refl 248
law 338
subst 252 247 226 337 339
+ 238 1
+ 220 326
= 341 342
+ 236 5
+ 344 1
+ 236 8
= 345 346
all 347
spec 23 217 111
spec 348 231 349
spec 343 234 350
subst 246 248 227 340 351
+ 232 160
+ 238 209
= 354 341
= 209 1
+ 234 0
add0 234
law 358
+ 234 159
+ 244 208
+ 244 1
= 361 362
= 208 1
+ 17 221
+ 220 365
+ 217 366
* 367 0
mul0 367
law 369
* 1 0
= 208 371
= 195 1
+ 17 96
+ 220 94
+ 217 375
+ 374 376
+ 73 94
+ 236 74
+ 220 379
+ 378 380
= 381 1
+ 220 221
+ 217 383
+ 17 384
+ 236 241
+ 220 386
+ 73 387
= 388 1
+ 17 383
+ 217 390
+ 73 386
+ 220 392
= 393 251
+ 73 270
= 395 327
spec 310 220 311
spec 396 221 397
refl 391
law 399
subst 394 390 366 398 400
+ 73 251
+ 220 303
= 402 403
spec 310 217 311
spec 404 383 405
subst 389 391 367 401 406
+ 96 376
+ 17 408
+ 94 380
+ 73 410
= 411 303
= 410 1
+ 96 375
+ 217 414
+ 94 379
+ 220 416
= 417 251
+ 94 270
+ 94 1
+ 236 420
= 419 421
+ 74 8
+ 74 1
+ 5 424
= 423 425
all 426
spec 34 96 111
spec 427 220 428
spec 422 94 429
refl 415
law 431
subst 418 414 383 430 432
+ 94 251
+ 220 420
= 434 435
spec 427 217 428
spec 436 375 437
subst 413 415 384 433 438
refl 409
law 440
subst 412 408 384 439 441
+ 378 1
+ 73 420
= 443 444
+ 96 5
+ 446 1
= 447 306
all 448
spec 23 17 111
spec 449 96 450
spec 445 376 451
subst 382 409 385 442 452
subst 382 385 367 407 453
+ 374 100
+ 378 194
= 456 443
= 194 1
+ 217 220
+ 94 459
+ 220 236
+ 74 461
= 462 1
+ 94 220
+ 217 464
+ 74 236
+ 220 466
= 467 251
+ 1 74
= 424 469
spec 15 94 111
spec 470 220 471
refl 465
law 473
subst 468 464 375 472 474
+ 74 251
+ 220 424
= 476 477
+ 76 8
+ 76 1
+ 5 480
= 479 481
all 482
spec 34 94 111
spec 483 217 484
spec 478 220 485
subst 463 465 376 475 486
= 194 424
= 172 1
+ 220 217
+ 1 236
= 270 491
spec 15 220 111
spec 492 217 493
+ 220 82
+ 236 81
= 496 270
= 77 218
spec 57 74 111
spec 498 1 499
refl 495
law 501
subst 497 82 217 500 502
+ 1 81
= 172 504
* 1 112
= 113 506
spec 57 76 111
spec 507 5 508
refl 83
law 510
subst 505 81 220 509 511
subst 489 495 490 503 512
subst 489 490 459 494 513
refl 100
law 515
subst 488 83 459 514 516
subst 458 460 376 487 517
refl 455
law 519
subst 457 100 376 518 520
+ 1 194
= 195 522
+ 1 94
= 420 524
spec 15 96 111
spec 525 17 526
refl 101
law 528
subst 523 99 374 527 529
subst 373 455 377 521 530
subst 373 377 367 454 531
refl 159
law 533
subst 372 101 367 532 534
subst 364 368 0 370 535
refl 360
law 537
subst 363 159 0 536 538
+ 1 208
= 209 540
= 207 1
* 234 45
* 244 45
= 544 1
* 218 45
* 233 45
+ 546 547
* 239 45
* 243 45
+ 549 550
= 551 1
+ 218 547
+ 239 550
= 554 266
= 550 1
* 219 45
* 222 45
+ 557 558
* 240 45
* 242 45
+ 560 561
= 562 1
+ 219 558
+ 240 561
= 565 268
= 561 1
* 73 45
* 221 45
+ 568 569
* 96 45
* 241 45
+ 571 572
= 573 1
+ 73 569
+ 96 572
= 576 307
= 572 1
* 94 45
+ 571 579
* 74 45
+ 579 581
= 582 1
+ 96 579
+ 94 581
= 585 420
spec 47 94 111
refl 584
law 588
subst 586 579 94 587 589
+ 1 581
= 582 591
spec 47 96 111
refl 580
law 594
subst 592 571 96 593 595
subst 583 584 221 590 596
* 241 1
* 94 1
+ 599 82
= 598 600
+ 74 5
* 602 1
+ 82 50
= 603 604
all 605
spec 71 96 111
spec 606 94 607
spec 601 45 608
subst 578 580 221 597 609
refl 575
law 611
subst 577 569 221 610 612
+ 1 572
= 573 614
spec 47 73 111
refl 570
law 617
subst 615 568 73 616 618
subst 574 575 222 613 619
* 242 1
* 96 1
+ 622 598
= 621 623
+ 94 5
* 625 1
+ 599 50
= 626 627
all 628
spec 71 73 111
spec 629 221 630
spec 624 45 631
subst 567 570 222 620 632
refl 564
law 634
subst 566 558 222 633 635
+ 1 561
= 562 637
spec 47 219 111
refl 559
law 640
subst 638 557 219 639 641
subst 563 564 233 636 642
* 243 1
* 240 1
+ 645 621
= 644 646
* 73 112
+ 648 5
* 649 1
* 648 1
+ 651 50
= 650 652
all 653
spec 71 219 111
spec 654 222 655
spec 647 45 656
subst 556 559 233 643 657
refl 553
law 659
subst 555 547 233 658 660
+ 1 550
= 551 662
spec 47 218 111
refl 548
law 665
subst 663 546 218 664 666
subst 552 553 234 661 667
* 244 1
* 239 1
+ 670 644
= 669 671
* 17 128
+ 673 5
* 674 1
* 673 1
+ 676 50
= 675 677
all 678
spec 71 218 111
spec 679 233 680
spec 672 45 681
subst 545 548 234 668 682
= 207 46
= 199 1
+ 219 96
+ 218 686
+ 378 687
+ 96 74
+ 240 94
+ 239 690
+ 689 691
= 692 1
+ 219 221
+ 218 694
+ 73 695
+ 240 241
+ 239 697
+ 96 698
= 699 1
+ 73 694
+ 218 701
+ 96 697
+ 239 703
= 704 266
+ 96 268
+ 240 307
= 706 707
+ 94 8
+ 5 420
= 709 710
all 711
spec 34 73 111
spec 712 219 713
spec 708 221 714
refl 702
law 716
subst 705 701 233 715 717
+ 96 266
+ 239 307
= 719 720
spec 712 218 713
spec 721 694 722
subst 700 702 234 718 723
+ 94 687
+ 73 725
+ 74 691
+ 96 727
= 728 307
= 727 1
+ 94 686
+ 218 731
+ 74 690
+ 239 733
= 734 266
= 733 1
+ 94 96
+ 219 737
+ 74 94
+ 240 739
= 740 268
spec 470 96 471
refl 738
law 743
subst 741 737 221 742 744
+ 74 268
+ 240 424
= 746 747
spec 483 219 484
spec 748 96 749
subst 736 738 694 745 750
refl 732
law 752
subst 735 731 694 751 753
+ 74 266
+ 239 424
= 755 756
spec 483 218 484
spec 757 686 758
subst 730 732 695 754 759
refl 726
law 761
subst 729 725 695 760 762
+ 689 1
+ 96 424
= 764 765
+ 625 1
= 767 709
all 768
spec 23 73 111
spec 769 94 770
spec 766 687 771
subst 693 726 696 763 772
subst 693 696 234 724 773
+ 378 97
+ 689 198
= 776 764
= 198 1
+ 218 219
+ 96 779
+ 239 240
+ 94 781
= 782 1
+ 96 219
+ 218 784
+ 94 240
+ 239 786
= 787 266
spec 525 219 526
refl 785
law 790
subst 788 784 686 789 791
+ 94 266
+ 239 420
= 793 794
spec 427 218 428
spec 795 219 796
subst 783 785 687 792 797
= 198 420
= 168 1
+ 219 218
+ 1 240
= 268 802
spec 15 219 111
spec 803 218 804
+ 219 77
+ 240 117
= 807 268
spec 507 1 508
refl 806
law 810
subst 808 77 218 809 811
+ 1 117
= 168 813
spec 498 5 499
refl 78
law 816
subst 814 75 219 815 817
subst 800 806 801 812 818
subst 800 801 779 805 819
refl 97
law 821
subst 799 78 779 820 822
subst 778 780 687 798 823
refl 775
law 825
subst 777 97 687 824 826
+ 1 198
= 199 828
spec 470 73 471
refl 98
law 831
subst 829 95 378 830 832
subst 685 775 688 827 833
subst 685 688 234 774 834
refl 158
law 836
subst 684 98 234 835 837
subst 542 543 234 683 838
subst 541 158 234 839 212
subst 356 360 357 539 840
subst 356 357 234 359 841
refl 353
law 843
subst 355 160 234 842 844
+ 1 209
= 228 846
= 174 1
+ 17 459
+ 73 461
= 850 1
+ 17 220
+ 217 852
+ 73 236
+ 220 854
= 855 251
+ 1 73
= 303 857
spec 15 17 111
spec 858 220 859
refl 853
law 861
subst 856 852 231 860 862
spec 404 220 405
subst 851 853 232 863 864
= 174 303
= 173 1
+ 0 459
spec 3 459 111
= 173 2
refl 84
law 871
subst 870 83 459 514 872
subst 867 868 459 869 873
refl 85
law 875
subst 866 84 459 874 876
subst 848 849 232 865 877
refl 204
law 879
subst 847 85 232 878 880
subst 230 353 235 845 881
subst 230 235 227 352 882
subst 229 204 227 883 880
+ 219 73
+ 218 885
+ 886 367
+ 240 96
+ 239 888
+ 73 241
+ 236 890
+ 220 891
+ 889 892
= 893 1
+ 217 225
+ 218 895
+ 239 251
+ 220 266
= 897 898
+ 673 8
+ 673 1
+ 5 901
= 900 902
all 903
spec 34 218 111
spec 904 217 905
spec 899 225 906
+ 885 367
+ 218 908
+ 888 892
+ 239 910
= 911 266
= 910 1
+ 217 224
+ 219 914
+ 240 251
+ 220 268
= 916 917
+ 648 8
+ 648 1
+ 5 920
= 919 921
all 922
spec 34 219 111
spec 923 217 924
spec 918 224 925
+ 73 367
+ 219 927
+ 96 892
+ 240 929
= 930 268
= 929 1
+ 73 366
+ 217 933
+ 96 891
+ 220 935
= 936 251
= 935 1
+ 73 365
+ 220 939
+ 96 890
+ 236 941
= 942 270
+ 96 303
+ 73 307
= 944 945
spec 712 17 713
spec 946 221 947
refl 940
law 949
subst 943 939 223 948 950
+ 96 270
+ 236 307
= 952 953
spec 712 220 713
spec 954 365 955
subst 938 940 224 951 956
refl 934
law 958
subst 937 933 224 957 959
+ 96 251
+ 220 307
= 961 962
spec 712 217 713
spec 963 366 964
subst 932 934 914 960 965
refl 928
law 967
subst 931 927 914 966 968
+ 888 1
= 970 707
+ 649 1
= 972 919
all 973
spec 23 219 111
spec 974 73 975
spec 971 367 976
subst 913 928 915 969 977
subst 913 915 895 926 978
refl 909
law 980
subst 912 908 895 979 981
+ 889 1
+ 239 970
= 983 984
+ 674 1
= 986 900
all 987
spec 23 218 111
spec 988 885 989
spec 985 367 990
subst 894 909 896 982 991
subst 894 896 227 907 992
+ 886 163
+ 889 201
= 995 983
= 201 1
+ 367 0
add0 367
law 999
+ 367 162
+ 892 200
+ 892 1
= 1002 1003
= 200 1
* 234 0
mul0 234
law 1007
= 200 371
refl 162
law 1010
subst 1009 98 234 835 1011
subst 1005 1006 0 1008 1012
refl 1001
law 1014
subst 1004 162 0 1013 1015
+ 1 200
= 201 1017
= 196 1
* 367 45
* 892 45
= 1021 1
* 217 45
* 366 45
+ 1023 1024
* 220 45
* 891 45
+ 1026 1027
= 1028 1
+ 217 1024
+ 220 1027
= 1031 251
= 1027 1
* 365 45
+ 1026 1034
* 236 45
* 890 45
+ 1036 1037
= 1038 1
+ 220 1034
+ 236 1037
= 1041 270
= 1037 1
* 17 45
+ 1044 569
+ 568 572
= 1046 1
+ 17 569
+ 73 572
= 1049 303
refl 1048
law 1051
subst 1050 569 221 610 1052
= 1046 614
spec 47 17 111
refl 1045
law 1056
subst 1054 1044 17 1055 1057
subst 1047 1048 365 1053 1058
* 890 1
* 73 1
+ 1061 598
= 1060 1062
* 446 1
+ 622 50
= 1064 1065
all 1066
spec 71 17 111
spec 1067 221 1068
spec 1063 45 1069
subst 1043 1045 365 1059 1070
refl 1040
law 1072
subst 1042 1034 365 1071 1073
+ 1 1037
= 1038 1075
spec 47 220 111
refl 1035
law 1078
subst 1076 1026 220 1077 1079
subst 1039 1040 366 1074 1080
* 891 1
* 236 1
+ 1083 1060
= 1082 1084
* 329 1
* 273 1
+ 1087 50
= 1086 1088
all 1089
spec 71 220 111
spec 1090 365 1091
spec 1085 45 1092
subst 1033 1035 366 1081 1093
refl 1030
law 1095
subst 1032 1024 366 1094 1096
+ 1 1027
= 1028 1098
spec 47 217 111
refl 1025
law 1101
subst 1099 1023 217 1100 1102
subst 1029 1030 367 1097 1103
* 892 1
* 220 1
+ 1106 1082
= 1105 1107
* 344 1
+ 1083 50
= 1109 1110
all 1111
spec 71 217 111
spec 1112 366 1113
spec 1108 45 1114
subst 1022 1025 367 1104 1115
= 196 46
refl 161
law 1118
subst 1117 101 367 532 1119
subst 1019 1020 367 1116 1120
refl 163
law 1122
subst 1018 161 367 1121 1123
subst 997 1001 998 1016 1124
subst 997 998 367 1000 1125
refl 994
law 1127
subst 996 163 367 1126 1128
+ 1 201
= 202 1130
= 170 1
+ 73 779
+ 96 781
= 1134 1
+ 73 219
+ 218 1136
+ 96 240
+ 239 1138
= 1139 266
+ 1 96
= 307 1141
spec 15 73 111
spec 1142 219 1143
refl 1137
law 1145
subst 1140 1136 885 1144 1146
spec 721 219 722
subst 1135 1137 886 1147 1148
= 170 307
= 169 1
+ 0 779
spec 3 779 111
= 169 2
refl 79
law 1155
subst 1154 78 779 820 1156
subst 1151 1152 779 1153 1157
refl 80
law 1159
subst 1150 79 779 1158 1160
subst 1132 1133 886 1149 1161
refl 165
law 1163
subst 1131 80 886 1162 1164
subst 203 994 887 1129 1165
subst 203 887 227 993 1166
subst 203 227 204 884 1167
subst 203 204 166 216 1168
mp 167 193 1169
intro 1170
+ 46 208
+ 196 371
= 1172 1173
= 1 199
subst 1175 98 101 111 832
+ 161 159
refl 1177
law 1178
subst 1174 101 98 1176 1179
mp 164 1171 1180
mp 86 157 1181
intro 1182
mp 155 156 1183
intro 1184
mp 143 111 1185
intro 1186
gen 1187
mp 104 111 1188
intro 1189
dne 1190
mp 127 111 1191
intro 1192
gen 1193
mp 107 111 1194
intro 1195
dne 1196
intro 1197
mp 110 111 1198
+ 94 114
+ 197 1200
+ 74 118
+ 95 1202
= 1201 1203
imp 1204 87
all 1205
imp 1206 87
imp 1207 87
all 1208
imp 1209 87
+ 76 94
+ 74 130
+ 1211 1212
+ 76 134
+ 197 1214
= 1213 1215
imp 1216 87
all 1217
imp 1218 87
imp 1219 87
all 1220
imp 1221 87
+ 94 145
+ 197 1223
+ 74 149
+ 95 1225
= 1224 1226
imp 1227 87
all 1228
imp 1229 87
spec 1220 5 111
spec 1228 1 111
* 80 45
* 85 0
+ 1233 1234
* 85 45
* 80 0
+ 1236 1237
= 1235 1238
+ 98 1238
+ 101 1238
= 1240 1241
+ 199 1
+ 195 1
= 1243 1244
= 199 195
imp 1245 1246
+ 74 181
+ 1211 1248
+ 1249 1
= 1250 8
= 1249 5
imp 1251 1252
all 1253
spec 40 98 111
spec 1254 101 1255
spec 1247 1238 1256
mp 1242 1257 111
intro 1258
* 174 45
* 170 0
+ 1260 1261
+ 199 1262
= 1263 1
+ 101 1235
+ 195 1262
= 1244 1266
* 170 45
* 174 0
+ 1268 1269
= 1 1270
refl 1235
law 1272
subst 1271 1235 1238 111 1273
refl 1241
law 1275
subst 1267 1238 1235 1274 1276
+ 195 1270
= 1 1278
= 1278 1
+ 367 886
+ 892 889
= 1282 1
+ 366 886
+ 217 1284
+ 891 889
+ 220 1286
= 1287 251
= 1286 1
+ 365 886
+ 220 1290
+ 890 889
+ 236 1292
= 1293 270
= 1292 1
+ 221 886
+ 17 1296
+ 241 889
+ 73 1298
= 1299 303
= 1298 1
+ 219 378
+ 218 1302
+ 96 1303
+ 240 689
+ 239 1305
+ 94 1306
= 1307 1
+ 96 1302
+ 218 1309
+ 94 1305
+ 239 1311
= 1312 266
= 1311 1
+ 96 378
+ 219 1315
+ 94 689
+ 240 1317
= 1318 268
+ 94 307
+ 96 420
= 1320 1321
spec 427 73 428
spec 1322 94 1323
refl 1316
law 1325
subst 1319 1315 222 1324 1326
+ 94 268
+ 240 420
= 1328 1329
spec 427 219 428
spec 1330 378 1331
subst 1314 1316 233 1327 1332
refl 1310
law 1334
subst 1313 1309 233 1333 1335
spec 795 1302 796
subst 1308 1310 234 1336 1337
+ 94 886
+ 96 1339
+ 74 889
+ 94 1341
= 1342 420
= 1341 1
+ 94 885
+ 218 1345
+ 74 888
+ 239 1347
= 1348 266
= 1347 1
+ 219 95
+ 240 197
= 1352 268
refl 1351
law 1354
subst 1353 95 378 830 1355
spec 748 73 749
subst 1350 1351 1302 1356 1357
refl 1346
law 1359
subst 1349 1345 1302 1358 1360
spec 757 885 758
subst 1344 1346 1303 1361 1362
refl 1340
law 1364
subst 1343 1339 1303 1363 1365
+ 241 1
+ 94 424
= 1367 1368
+ 602 1
= 1370 423
all 1371
spec 23 96 111
spec 1372 94 1373
spec 1369 886 1374
subst 1301 1340 1304 1366 1375
subst 1301 1304 234 1338 1376
refl 1297
law 1378
subst 1300 1296 234 1377 1379
+ 890 1
+ 73 1367
= 1381 1382
spec 449 221 450
spec 1383 886 1384
subst 1295 1297 291 1380 1385
subst 1295 291 255 322 1386
refl 1291
law 1388
subst 1294 1290 255 1387 1389
+ 891 1
+ 236 1381
= 1391 1392
spec 332 365 333
spec 1393 886 1394
subst 1289 1291 256 1390 1395
subst 1289 256 226 290 1396
refl 1285
law 1398
subst 1288 1284 226 1397 1399
+ 220 1391
= 1003 1401
spec 348 366 349
spec 1402 886 1403
subst 1283 1285 227 1400 1404
+ 367 1235
+ 892 1270
= 1407 1003
= 1270 1
+ 886 0
add0 886
law 1411
+ 886 1234
+ 889 1269
= 1414 983
= 1269 1
* 232 0
mul0 232
law 1418
= 1269 371
refl 1234
law 1421
subst 1420 85 232 878 1422
subst 1416 1417 0 1419 1423
refl 1413
law 1425
subst 1415 1234 0 1424 1426
+ 1 1269
= 1270 1428
= 1268 1
* 886 45
* 889 45
= 1432 1
* 885 45
+ 546 1434
* 888 45
+ 549 1436
= 1437 1
+ 218 1434
+ 239 1436
= 1440 266
= 1436 1
+ 557 568
+ 560 571
= 1444 1
+ 219 568
+ 240 571
= 1447 268
refl 1446
law 1449
subst 1448 568 73 616 1450
+ 1 571
= 1444 1452
refl 1443
law 1454
subst 1453 557 219 639 1455
subst 1445 1446 885 1451 1456
* 888 1
+ 645 622
= 1458 1459
spec 654 73 655
spec 1460 45 1461
subst 1442 1443 885 1457 1462
refl 1439
law 1464
subst 1441 1434 885 1463 1465
+ 1 1436
= 1437 1467
refl 1435
law 1469
subst 1468 546 218 664 1470
subst 1438 1439 886 1466 1471
* 889 1
+ 670 1458
= 1473 1474
spec 679 885 680
spec 1475 45 1476
subst 1433 1435 886 1472 1477
= 1268 46
refl 1233
law 1480
subst 1479 80 886 1162 1481
subst 1430 1431 886 1478 1482
subst 1429 1233 886 1483 1273
subst 1409 1413 1410 1427 1484
subst 1409 1410 886 1412 1485
refl 1406
law 1487
subst 1408 1235 886 1486 1488
+ 1 1270
= 1278 1490
refl 1265
law 1492
subst 1491 101 367 532 1493
subst 1280 1406 1281 1489 1494
subst 1280 1281 227 1405 1495
subst 1279 1265 227 1496 1493
+ 234 232
+ 244 238
= 1499 1
+ 233 232
+ 218 1501
+ 243 238
+ 239 1503
= 1504 266
= 1503 1
+ 222 232
+ 219 1507
+ 242 238
+ 240 1509
= 1510 268
= 1509 1
+ 221 232
+ 73 1513
+ 241 238
+ 96 1515
= 1516 307
= 1515 1
+ 17 94
+ 220 1519
+ 217 1520
+ 96 1521
+ 73 74
+ 236 1523
+ 220 1524
+ 94 1525
= 1526 1
+ 96 1520
+ 217 1528
+ 94 1524
+ 220 1530
= 1531 251
= 1530 1
+ 96 1519
+ 220 1534
+ 94 1523
+ 236 1536
= 1537 270
+ 94 303
= 1539 444
spec 427 17 428
spec 1540 94 1541
refl 1535
law 1543
subst 1538 1534 365 1542 1544
spec 422 1519 429
subst 1533 1535 366 1545 1546
refl 1529
law 1548
subst 1532 1528 366 1547 1549
spec 436 1520 437
subst 1527 1529 367 1550 1551
+ 94 232
+ 96 1553
+ 74 238
+ 94 1555
= 1556 420
= 1555 1
+ 94 231
+ 217 1559
+ 74 237
+ 220 1561
= 1562 251
= 1561 1
+ 94 17
+ 220 1565
+ 74 73
+ 236 1567
= 1568 270
spec 470 17 471
refl 1566
law 1571
subst 1569 1565 1519 1570 1572
+ 74 270
+ 236 424
= 1574 1575
spec 483 220 484
spec 1576 17 1577
subst 1564 1566 1520 1573 1578
refl 1560
law 1580
subst 1563 1559 1520 1579 1581
spec 478 231 485
subst 1558 1560 1521 1582 1583
refl 1554
law 1585
subst 1557 1553 1521 1584 1586
spec 1369 232 1374
subst 1518 1554 1522 1587 1588
subst 1518 1522 367 1552 1589
refl 1514
law 1591
subst 1517 1513 367 1590 1592
+ 242 1
+ 96 1367
= 1594 1595
spec 769 221 770
spec 1596 232 1597
subst 1512 1514 927 1593 1598
subst 1512 927 914 966 1599
refl 1508
law 1601
subst 1511 1507 914 1600 1602
+ 243 1
+ 240 1594
= 1604 1605
spec 974 222 975
spec 1606 232 1607
subst 1506 1508 915 1603 1608
subst 1506 915 895 926 1609
refl 1502
law 1611
subst 1505 1501 895 1610 1612
+ 239 1604
= 362 1614
spec 988 233 989
spec 1615 232 1616
subst 1500 1502 896 1613 1617
subst 1500 896 227 907 1618
+ 234 1238
+ 244 1262
= 1621 362
= 1262 1
+ 232 0
add0 232
law 1625
+ 232 1237
+ 238 1261
= 1628 341
= 1261 1
* 886 0
mul0 886
law 1632
= 1261 371
refl 1237
law 1635
subst 1634 80 886 1162 1636
subst 1630 1631 0 1633 1637
refl 1627
law 1639
subst 1629 1237 0 1638 1640
+ 1 1261
= 1262 1642
= 1260 1
* 232 45
* 238 45
= 1646 1
* 231 45
+ 1023 1648
* 237 45
+ 1026 1650
= 1651 1
+ 217 1648
+ 220 1650
= 1654 251
= 1650 1
+ 1026 1044
+ 1036 568
= 1658 1
+ 220 1044
+ 236 568
= 1661 270
refl 1660
law 1663
subst 1662 1044 17 1055 1664
+ 1 568
= 1658 1666
refl 1657
law 1668
subst 1667 1026 220 1077 1669
subst 1659 1660 231 1665 1670
* 237 1
+ 1083 1061
= 1672 1673
spec 1090 17 1091
spec 1674 45 1675
subst 1656 1657 231 1671 1676
refl 1653
law 1678
subst 1655 1648 231 1677 1679
+ 1 1650
= 1651 1681
refl 1649
law 1683
subst 1682 1023 217 1100 1684
subst 1652 1653 232 1680 1685
* 238 1
+ 1106 1672
= 1687 1688
spec 1112 231 1113
spec 1689 45 1690
subst 1647 1649 232 1686 1691
= 1260 46
refl 1236
law 1694
subst 1693 85 232 878 1695
subst 1644 1645 232 1692 1696
refl 1238
law 1698
subst 1643 1236 232 1697 1699
subst 1623 1627 1624 1641 1700
subst 1623 1624 232 1626 1701
refl 1620
law 1703
subst 1622 1238 232 1702 1704
+ 1 1262
= 1263 1706
refl 1240
law 1708
subst 1707 98 234 835 1709
subst 1264 1620 1498 1705 1710
subst 1264 1498 227 1619 1711
subst 1264 227 1265 1497 1712
subst 1264 1265 1241 1277 1713
mp 1242 1259 1714
intro 1715
+ 46 1269
+ 1260 371
= 1717 1718
= 1 170
subst 1720 80 85 111 1160
+ 1236 1234
refl 1722
law 1723
subst 1719 85 80 1721 1724
mp 1239 1716 1725
mp 102 1232 1726
intro 1727
mp 1230 1231 1728
intro 1729
mp 1222 111 1730
intro 1731
gen 1732
mp 89 111 1733
intro 1734
dne 1735
mp 1210 111 1736
intro 1737
gen 1738
mp 92 111 1739
intro 1740
dne 1741
intro 1742
mp 109 1199 1743
intro 1744
gen 1745
gen 1746
gen 1747
gen 1748
gen 1749
gen 1750
intro 1751
+ 73 17
* 1753 5
= 1754 1
* 1 18
* 5 1753
= 1757 1
* 1 17
+ 1759 55
* 5 73
* 5 17
+ 1761 1762
= 1763 1
+ 61 55
* 73 5
+ 1766 1762
+ 1766 1
= 1767 1768
spec 57 1 111
spec 56 5 1770
refl 1765
law 1772
subst 1769 55 50 1771 1773
+ 1 1762
= 1763 1775
spec 56 17 1770
refl 1760
law 1778
subst 1776 1759 61 1777 1779
subst 1764 1765 68 1774 1780
* 5 303
+ 1761 50
= 1782 1783
spec 65 1 111
spec 64 17 1785
spec 1784 5 1786
subst 1758 1760 68 1781 1787
* 1753 1
* 1 1753
= 1789 1790
spec 57 18 111
spec 1791 1 1792
subst 1755 1756 68 1788 1793
gen 1794
gen 1795
gen 1796
mp 72 1752 1797
intro 1798
s 1
+ 5 1800
* 17 1801
* 17 1800
+ 60 1803
= 1802 1804
imp 63 1805
all 1806
+ 1 0
* 5 1808
* 5 0
+ 50 1810
= 1809 1811
ind 63
+ 5 0
* 17 1814
= 1815 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 1819 1820
* 17 0
= 1 1822
mul0 5
law 1824
refl 1810
law 1826
subst 1823 1810 0 1825 1827
refl 1818
law 1829
subst 1821 0 1810 1828 1830
= 1 1819
add0 50
law 1833
subst 1832 1818 50 1834 1830
subst 1817 1818 1811 1831 1835
= 1815 61
add0 1
law 1838
refl 1809
law 1840
subst 1837 1808 1 1839 1841
subst 1816 50 1811 1836 1842
mp 1812 1813 1843
+ 17 6
* 73 1845
= 1846 1
* 17 9
s 18
* 73 1849
= 1850 1
+ 59 17
* 73 18
+ 1853 73
= 1854 1
+ 62 17
* 73 17
+ 1857 1766
+ 1858 73
= 1859 1
+ 61 17
+ 60 1861
+ 1766 73
+ 1857 1863
+ 1857 1
= 1864 1865
* 73 6
= 1 1867
mulS 17 1
law 1869
refl 1803
law 1871
subst 1868 1803 1861 1870 1872
refl 1862
law 1874
subst 1866 1861 1803 1873 1875
+ 1858 1
+ 1857 1768
= 1877 1878
* 96 73
+ 1880 5
+ 1881 1
+ 1880 8
= 1882 1883
all 1884
spec 23 60 111
spec 1885 61 1886
spec 1879 17 1887
subst 1860 1862 1804 1876 1888
= 1854 857
refl 1852
law 1891
subst 1890 59 62 111 1892
subst 1855 1856 1804 1889 1893
mulS 17 8
law 1895
subst 1851 1852 1804 1894 1896
= 1846 1061
addS 5 1
law 1899
refl 1802
law 1901
subst 1898 1801 9 1900 1902
subst 1847 1848 1804 1897 1903
intro 1904
gen 1905
mp 1807 1844 1906
gen 1907
gen 1908
mp 66 1799 1909
intro 1910
* 5 1800
* 1800 5
= 1912 1913
imp 56 1914
all 1915
= 371 42
ind 56
= 1810 1
* 0 5
= 1 1920
spec 43 1 111
refl 42
law 1923
subst 1921 42 0 1922 1924
mul0 1
law 1926
subst 1919 0 42 1925 1927
mp 1917 1918 1928
* 17 6
= 1930 1
+ 50 5
+ 60 17
= 1933 1
+ 55 5
* 6 17
= 1 1936
spec 53 1 111
spec 52 5 1938
refl 1913
law 1940
subst 1937 1913 1935 1939 1941
+ 1 17
= 1933 1943
refl 1932
law 1945
subst 1944 50 55 111 1946
subst 1934 1935 1913 1942 1947
mulS 5 1
law 1949
subst 1931 1932 1913 1948 1950
intro 1951
gen 1952
mp 1916 1929 1953
gen 1954
mp 58 1911 1955
intro 1956
* 6 1800
+ 1912 1800
= 1958 1959
imp 52 1960
all 1961
* 1800 0
+ 371 0
= 1963 1964
ind 52
* 6 0
= 1967 1
= 0 1
+ 1810 0
= 1 1970
add0 371
law 1972
refl 1964
law 1974
subst 1971 1964 371 1973 1975
= 1 1810
refl 371
law 1978
subst 1977 371 0 1927 1979
subst 1969 371 1964 1976 1980
mul0 1800
law 1982
subst 1968 0 1964 1981 1983
mp 1965 1966 1984
s 17
* 1986 6
= 1987 1
+ 49 6
* 1986 5
+ 1990 1986
= 1991 1
+ 51 6
+ 60 5
+ 1994 1986
= 1995 1
+ 51 5
s 1997
+ 1994 17
s 1999
= 2000 1
+ 1932 1
s 2002
+ 1933 5
s 2004
= 2005 1
+ 1932 1800
+ 1933 6
+ 1 6
= 2008 2009
= 1 1930
refl 1912
law 2012
subst 2011 1912 1932 1950 2013
refl 2007
law 2015
subst 2010 1932 1912 2014 2016
= 1 2008
addS 1932 1
law 2019
subst 2018 2007 2003 2020 2016
subst 2006 2007 1959 2017 2021
= 2000 1800
+ 1994 1
+ 1820 5
= 2024 2025
+ 1857 5
+ 2027 1
+ 1865 5
= 2028 2029
all 2030
spec 29 50 111
spec 2031 1 2032
spec 2026 5 2033
refl 1998
law 2035
subst 2023 1997 2002 2034 2036
subst 2001 2003 1959 2022 2037
addS 51 5
law 2039
subst 1996 1998 1959 2038 2040
+ 1 1986
= 1991 2042
refl 1989
law 2044
subst 2043 49 51 111 2045
subst 1992 1993 1959 2041 2046
mulS 6 1
law 2048
subst 1988 1989 1959 2047 2049
intro 2050
gen 2051
mp 1962 1985 2052
gen 2053
mp 54 1957 2054
intro 2055
* 5 45
= 2057 1
+ 371 1
+ 1810 5
= 2060 1
spec 3 1 111
= 2060 13
refl 2059
law 2064
subst 2063 371 0 1927 2065
subst 2061 2 1 2062 2066
mulS 1 0
law 2068
subst 2058 2059 1 2067 2069
gen 2070
mp 48 2056 2071
intro 2072
* 0 1800
= 2074 0
imp 43 2075
all 2076
* 0 0
= 2078 0
ind 43
mul0 0
law 2081
mp 2079 2080 2082
* 0 6
= 2084 1
+ 42 0
+ 1920 0
= 2087 1
add0 42
law 2089
subst 2088 42 0 111 2090
mulS 0 1
law 2092
subst 2085 2086 0 2091 2093
intro 2094
gen 2095
mp 2077 2083 2096
mp 44 2073 2097
intro 2098
+ 17 1800
= 2100 1801
imp 2101 37
imp 38 2102
all 2103
= 1814 1808
= 5 1
imp 2105 2106
ind 38
= 17 1
+ 17 0
= 2110 1
subst 2111 1808 1 1839 111
= 1 2110
add0 5
law 2114
refl 1814
law 2116
subst 2113 1814 5 2115 2117
subst 2109 1814 1 2112 2118
intro 2119
mp 2107 2108 2120
s 25
= 2122 9
inj 25 8
law 2124
+ 73 5
s 2126
= 2127 1
+ 73 6
= 2129 1
subst 2130 1801 9 1900 111
= 1 2129
addS 17 1
law 2133
refl 2100
law 2135
subst 2132 2100 2122 2134 2136
subst 2128 2100 9 2131 2137
mp 2123 2125 2138
mp 36 111 2139
intro 2140
intro 2141
gen 2142
mp 2104 2121 2143
gen 2144
gen 2145
mp 41 2099 2146
intro 2147
+ 73 18
= 2149 1
+ 1753 5
= 2151 1
+ 5 17
+ 2153 1
+ 17 73
+ 2155 1
+ 17 303
= 2156 2157
+ 2126 1
+ 73 8
= 2159 2160
all 2161
spec 23 5 111
spec 2162 17 2163
spec 2158 1 2164
= 2151 13
spec 858 5 859
refl 19
law 2168
subst 2166 18 2153 2167 2169
subst 2152 2154 31 2165 2170
= 1 2151
+ 1753 1
+ 73 25
= 2173 2174
spec 449 5 450
spec 2175 1 2176
subst 2172 19 20 2177 2169
subst 2150 19 31 2171 2178
gen 2179
gen 2180
gen 2181
mp 35 2148 2182
intro 2183
+ 17 13
+ 2126 17
= 1 2186
spec 449 1 450
spec 2161 5 2188
refl 26
law 2190
subst 2187 26 2185 2189 2191
= 2149 303
= 25 1943
spec 15 5 111
spec 2194 1 2195
refl 20
law 2197
subst 2193 8 13 2196 2198
subst 2150 2185 26 2192 2199
subst 2152 20 26 2200 2177
gen 2201
gen 2202
gen 2203
mp 30 2184 2204
intro 2205
+ 18 1800
+ 17 1801
= 2207 2208
imp 21 2209
all 2210
+ 8 0
+ 5 1808
= 2212 2213
ind 21
+ 18 0
= 2216 1
= 18 25
= 1 1814
refl 1808
law 2220
subst 2219 1808 1 1839 2221
refl 8
law 2223
subst 2218 1 1808 2222 2224
add0 8
law 2226
subst 2217 8 2213 2225 2227
mp 2214 2215 2228
+ 1753 6
= 2230 1
s 19
s 2151
= 2233 1
s 20
s 2149
= 2236 1
+ 17 9
+ 73 1849
= 2239 303
= 1 1845
refl 1801
law 2242
subst 2241 1801 9 1900 2243
refl 2238
law 2245
subst 2240 9 1801 2244 2246
= 1 2239
addS 17 8
law 2249
subst 2248 2238 2235 2250 2246
subst 2237 2238 2208 2247 2251
= 2233 1800
refl 2232
law 2254
subst 2253 19 20 111 2255
subst 2234 2235 2208 2252 2256
addS 18 1
law 2258
subst 2231 2232 2208 2257 2259
intro 2260
gen 2261
mp 2211 2229 2262
gen 2263
gen 2264
mp 24 2206 2265
intro 2266
+ 1800 5
= 1801 2268
imp 14 2269
all 2270
= 1808 2
ind 14
= 1814 1
+ 0 5
= 1 2275
refl 2
law 2277
subst 2276 2 1 2062 2278
subst 2274 1 2 2279 1839
mp 2272 2273 2280
= 1845 1
= 1849 1
s 13
+ 6 17
= 1 2285
spec 11 1 111
spec 10 5 2287
refl 2268
law 2289
subst 2286 2268 2284 2288 2290
= 1849 1800
refl 9
law 2293
subst 2292 8 13 111 2294
subst 2283 2284 2268 2291 2295
subst 2282 9 2268 2296 1900
intro 2297
gen 2298
mp 2271 2281 2299
gen 2300
mp 16 2267 2301
intro 2302
+ 6 1800
s 1801
= 2304 2305
imp 10 2306
all 2307
+ 1800 0
s 1808
= 2309 2310
ind 10
+ 6 0
= 2313 1
= 6 1800
refl 1800
law 2316
subst 2315 1 1808 2222 2317
add0 1800
law 2319
subst 2314 1800 2310 2318 2320
mp 2311 2312 2321
+ 1986 6
= 2323 1
s 7
+ 1986 5
s 2326
= 2327 1
s 9
s 1849
= 2330 1800
refl 2329
law 2332
subst 2331 9 1801 2244 2333
= 2327 1800
refl 2325
law 2336
subst 2335 7 9 111 2337
subst 2328 2329 2305 2334 2338
addS 6 1
law 2340
subst 2324 2325 2305 2339 2341
intro 2342
gen 2343
mp 2308 2322 2344
gen 2345
mp 12 2303 2346
intro 2347
+ 0 1800
= 2349 1800
imp 3 2350
all 2351
+ 0 0
= 2353 0
ind 3
add0 0
law 2356
mp 2354 2355 2357
+ 0 6
= 2359 1
s 2
s 2275
= 2362 1800
refl 2361
law 2364
subst 2363 2 1 111 2365
addS 0 1
law 2367
subst 2360 2361 1800 2366 2368
intro 2369
gen 2370
mp 2352 2358 2371
mp 4 2348 2372"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, ((((n2 + n4) + (n3 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n5) + (n2 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (0 + ((n1 * n6) + (n0 * n7)))) = (n5 + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (0 + ((n1 * n6) + (n0 * n7)))) = (n5 + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((n2 + n4) + (n3 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n5) + (n2 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, (((n2 + n4) + (n3 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n5) + (n2 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (0 + ((n1 * n6) + (n0 * n7)))) = (n5 + (0 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (0 + ((n1 * n6) + (n0 * n7)))) = (n5 + (0 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, (((n2 + n4) + (n3 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n5) + (n2 + ((n0 * n6) + (n1 * n7))))))))))))))) :=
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
