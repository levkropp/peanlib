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
  peanis_table% "v n3
z
v n4
v n1
* 2 3
v n5
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n2
* 5 3
* 2 6
+ 12 13
+ 1 14
+ 11 15
= 10 16
bot
imp 17 18
all 19
imp 20 18
imp 21 18
all 22
imp 23 18
+ 11 8
+ 1 25
+ 0 14
+ 1 27
= 26 28
imp 29 18
all 30
imp 31 18
imp 32 18
all 33
imp 34 18
imp 24 35
all 36
all 37
all 38
all 39"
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
v n4
* 74 5
v n5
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
hyp
v n6
* 94 1
+ 81 95
+ 73 96
+ 0 97
* 94 5
+ 99 77
+ 74 100
+ 0 101
= 98 102
imp 103 87
all 104
imp 105 87
imp 106 87
all 107
imp 108 87
v n7
* 110 1
+ 99 111
+ 74 112
+ 0 113
* 110 5
+ 115 95
+ 76 116
+ 0 117
= 114 118
imp 119 87
all 120
imp 121 87
imp 122 87
all 123
imp 124 87
spec 123 1 93
+ 82 81
+ 17 127
+ 0 128
+ 77 75
+ 73 130
+ 0 131
= 129 132
spec 104 5 93
* 80 0
* 85 45
+ 135 136
* 85 0
* 80 45
+ 138 139
= 137 140
+ 129 140
+ 132 140
= 142 143
* 94 17
+ 81 145
+ 73 146
+ 0 147
+ 148 1
* 76 17
+ 99 150
+ 74 151
+ 0 152
+ 153 1
= 149 154
= 148 153
imp 155 156
* 110 73
+ 145 158
+ 74 159
+ 0 160
+ 161 1
= 162 8
= 161 5
imp 163 164
all 165
spec 40 129 93
spec 166 132 167
spec 157 140 168
mp 144 169 93
intro 170
+ 145 81
+ 0 172
+ 73 173
* 174 0
+ 150 99
+ 0 176
+ 74 177
* 178 45
+ 175 179
+ 148 180
= 181 1
+ 132 137
+ 153 180
= 154 184
* 178 0
* 174 45
+ 186 187
= 1 188
refl 137
law 190
subst 189 137 140 93 191
refl 143
law 193
subst 185 140 137 192 194
* 1 74
* 1 76
* 5 74
* 5 76
+ 17 73
+ 199 200
+ 198 201
+ 197 202
+ 196 203
+ 153 188
= 1 205
= 205 1
+ 198 73
+ 197 208
+ 199 17
+ 196 210
+ 209 211
* 5 94
* 17 76
+ 214 74
+ 213 215
* 17 94
+ 217 73
+ 199 218
+ 216 219
= 220 1
+ 196 202
+ 197 222
+ 199 1
+ 213 224
+ 213 1
+ 199 226
= 225 227
* 17 110
+ 229 8
+ 229 1
+ 5 231
= 230 232
all 233
spec 34 197 93
spec 234 196 235
spec 228 202 236
+ 208 211
+ 197 238
+ 215 219
+ 213 240
= 241 226
= 240 1
+ 196 201
+ 198 244
+ 214 224
+ 214 1
+ 199 247
= 246 248
* 73 94
+ 250 8
+ 250 1
+ 5 252
= 251 253
all 254
spec 34 198 93
spec 255 196 256
spec 249 201 257
+ 73 211
+ 198 259
+ 74 219
+ 214 261
= 262 247
= 261 1
+ 73 210
+ 196 265
+ 74 218
+ 199 267
= 268 224
= 267 1
+ 73 17
+ 199 271
+ 74 73
+ 217 273
+ 217 1
= 274 275
+ 74 1
+ 1 74
= 277 278
spec 15 73 93
spec 279 17 280
refl 272
law 282
subst 276 271 200 281 283
+ 74 275
+ 217 277
= 285 286
+ 76 8
+ 76 1
+ 5 289
= 288 290
all 291
spec 34 73 93
spec 292 199 293
spec 287 17 294
subst 270 272 201 284 295
refl 266
law 297
subst 269 265 201 296 298
+ 74 224
+ 199 277
= 300 301
spec 292 196 293
spec 302 210 303
subst 264 266 244 299 304
refl 260
law 306
subst 263 259 244 305 307
+ 215 1
+ 214 277
= 309 310
+ 250 5
+ 312 1
= 313 251
all 314
spec 23 198 93
spec 315 73 316
spec 311 211 317
subst 243 260 245 308 318
subst 243 245 222 258 319
refl 239
law 321
subst 242 238 222 320 322
+ 216 1
+ 213 309
= 324 325
+ 229 5
+ 327 1
= 328 230
all 329
spec 23 197 93
spec 330 208 331
spec 326 211 332
subst 221 239 223 323 333
subst 221 223 204 237 334
+ 209 137
+ 216 188
= 337 324
= 188 1
+ 0 211
spec 3 211 93
+ 0 136
+ 0 187
= 343 2
= 187 1
* 211 45
* 219 45
= 347 1
* 196 45
* 210 45
+ 349 350
* 199 45
* 218 45
+ 352 353
= 354 1
+ 196 350
+ 199 353
= 357 224
= 353 1
* 17 45
+ 352 360
* 217 45
* 73 45
+ 362 363
= 364 1
+ 199 360
+ 217 363
= 367 275
spec 47 17 93
refl 366
law 370
subst 368 360 17 369 371
+ 1 363
= 364 373
spec 47 199 93
refl 361
law 376
subst 374 352 199 375 377
subst 365 366 210 372 378
* 218 1
* 217 1
* 73 1
+ 381 382
= 380 383
* 73 110
+ 385 5
* 386 1
* 385 1
+ 388 50
= 387 389
all 390
spec 71 199 93
spec 391 17 392
spec 384 45 393
subst 359 361 210 379 394
refl 356
law 396
subst 358 350 210 395 397
+ 1 353
= 354 399
spec 47 196 93
refl 351
law 402
subst 400 349 196 401 403
subst 355 356 211 398 404
* 219 1
* 199 1
+ 407 380
= 406 408
+ 217 5
* 410 1
+ 381 50
= 411 412
all 413
spec 71 196 93
spec 414 210 415
spec 409 45 416
subst 348 351 211 405 417
= 187 46
= 174 1
+ 196 199
+ 17 421
+ 199 217
+ 73 423
= 424 1
+ 17 199
+ 196 426
+ 73 217
+ 199 428
= 429 224
+ 73 1
+ 1 73
= 431 432
spec 15 17 93
spec 433 199 434
refl 427
law 436
subst 430 426 210 435 437
+ 73 224
+ 199 431
= 439 440
+ 74 8
+ 5 277
= 442 443
all 444
spec 34 17 93
spec 445 196 446
spec 441 199 447
subst 425 427 211 438 448
= 174 431
= 173 1
+ 0 421
spec 3 421 93
= 173 2
= 172 1
+ 199 196
+ 1 217
= 275 457
spec 15 199 93
spec 458 196 459
+ 199 82
+ 217 81
= 462 275
= 77 197
spec 57 74 93
spec 464 1 465
refl 461
law 467
subst 463 82 196 466 468
+ 1 81
= 172 470
* 1 94
= 95 472
spec 57 76 93
spec 473 5 474
refl 83
law 476
subst 471 81 199 475 477
subst 455 461 456 469 478
subst 455 456 421 460 479
refl 84
law 481
subst 454 83 421 480 482
subst 451 452 421 453 483
refl 85
law 485
subst 450 84 421 484 486
subst 420 422 211 449 487
refl 136
law 489
subst 419 85 211 488 490
subst 345 346 211 418 491
refl 342
law 493
subst 344 136 211 492 494
+ 1 187
= 188 496
= 186 1
* 209 0
mul0 209
law 500
* 1 0
= 186 502
= 178 1
+ 197 198
+ 73 505
+ 213 214
+ 74 507
= 508 1
+ 73 198
+ 197 510
+ 74 214
+ 213 512
= 513 226
spec 279 198 280
refl 511
law 516
subst 514 510 208 515 517
+ 74 226
+ 213 277
= 519 520
spec 292 197 293
spec 521 198 522
subst 509 511 209 518 523
= 178 277
= 177 1
+ 0 505
spec 3 505 93
= 177 2
= 176 1
+ 198 197
+ 1 214
= 247 532
spec 15 198 93
spec 533 197 534
+ 198 77
+ 214 99
= 537 247
spec 473 1 474
refl 536
law 540
subst 538 77 197 539 541
+ 1 99
= 176 543
spec 464 5 465
refl 78
law 546
subst 544 75 198 545 547
subst 530 536 531 542 548
subst 530 531 505 535 549
refl 79
law 551
subst 529 78 505 550 552
subst 526 527 505 528 553
refl 80
law 555
subst 525 79 505 554 556
subst 504 506 209 524 557
refl 135
law 559
subst 503 80 209 558 560
subst 498 499 0 501 561
subst 497 135 0 562 191
subst 339 342 340 495 563
subst 339 340 211 341 564
refl 336
law 566
subst 338 137 211 565 567
+ 1 188
= 205 569
= 153 1
+ 0 209
spec 3 209 93
= 153 2
= 152 1
= 152 277
= 151 1
+ 197 75
+ 213 150
= 579 226
refl 578
law 581
subst 580 75 198 545 582
+ 1 150
= 151 584
refl 130
law 586
subst 585 77 197 539 587
subst 577 578 505 583 588
refl 131
law 590
subst 576 130 505 589 591
subst 575 506 209 524 592
refl 132
law 594
subst 574 131 209 593 595
subst 571 572 209 573 596
refl 183
law 598
subst 570 132 209 597 599
subst 207 336 212 568 600
subst 207 212 204 335 601
subst 206 183 204 602 599
+ 211 209
+ 219 216
= 605 1
+ 210 209
+ 196 607
+ 218 216
+ 199 609
= 610 224
= 609 1
+ 198 200
+ 197 613
+ 199 614
+ 73 74
+ 214 616
+ 213 617
+ 217 618
= 619 1
+ 199 613
+ 197 621
+ 217 617
+ 213 623
= 624 226
+ 217 247
+ 214 275
= 626 627
+ 385 8
+ 385 1
+ 5 630
= 629 631
all 632
spec 34 199 93
spec 633 198 634
spec 628 200 635
refl 622
law 637
subst 625 621 202 636 638
+ 217 226
+ 213 275
= 640 641
spec 633 197 634
spec 642 613 643
subst 620 622 203 639 644
+ 17 209
+ 199 646
+ 73 216
+ 217 648
= 649 275
= 648 1
+ 17 208
+ 197 652
+ 73 215
+ 213 654
= 655 226
+ 73 247
+ 214 431
= 657 658
spec 445 198 446
spec 659 73 660
refl 653
law 662
subst 656 652 613 661 663
+ 73 226
+ 213 431
= 665 666
spec 445 197 446
spec 667 208 668
subst 651 653 614 664 669
refl 647
law 671
subst 650 646 614 670 672
+ 218 1
+ 217 431
= 674 675
+ 386 1
= 677 629
all 678
spec 23 199 93
spec 679 17 680
spec 676 209 681
subst 612 647 615 673 682
subst 612 615 203 645 683
refl 608
law 685
subst 611 607 203 684 686
+ 219 1
+ 199 674
= 688 689
+ 410 1
+ 217 8
= 691 692
all 693
spec 23 196 93
spec 694 210 695
spec 690 209 696
subst 606 608 204 687 697
+ 211 140
+ 219 180
= 700 688
= 180 1
+ 0 139
+ 0 179
= 704 2
= 179 1
* 209 45
* 216 45
= 708 1
* 197 45
* 208 45
+ 710 711
* 213 45
* 215 45
+ 713 714
= 715 1
+ 197 711
+ 213 714
= 718 226
= 714 1
* 198 45
+ 721 363
* 214 45
* 74 45
+ 723 724
= 725 1
+ 198 363
+ 214 724
= 728 247
spec 47 73 93
refl 727
law 731
subst 729 363 73 730 732
+ 1 724
= 725 734
spec 47 198 93
refl 722
law 737
subst 735 721 198 736 738
subst 726 727 208 733 739
* 215 1
* 214 1
+ 742 82
= 741 743
* 312 1
* 250 1
+ 746 50
= 745 747
all 748
spec 71 198 93
spec 749 73 750
spec 744 45 751
subst 720 722 208 740 752
refl 717
law 754
subst 719 711 208 753 755
+ 1 714
= 715 757
spec 47 197 93
refl 712
law 760
subst 758 710 197 759 761
subst 716 717 209 756 762
* 216 1
* 213 1
+ 765 741
= 764 766
* 327 1
* 229 1
+ 769 50
= 768 770
all 771
spec 71 197 93
spec 772 208 773
spec 767 45 774
subst 709 712 209 763 775
= 179 46
refl 139
law 778
subst 777 80 209 558 779
subst 706 707 209 776 780
refl 703
law 782
subst 705 139 209 781 783
+ 1 179
= 180 785
= 175 1
* 211 0
mul0 211
law 789
= 175 502
refl 138
law 792
subst 791 85 211 488 793
subst 787 788 0 790 794
refl 140
law 796
subst 786 138 0 795 797
subst 702 703 572 784 798
subst 702 572 209 573 799
refl 699
law 801
subst 701 140 209 800 802
+ 1 180
= 181 804
= 148 1
= 148 2
= 147 1
= 147 431
= 146 1
+ 196 81
+ 199 145
= 812 224
refl 811
law 814
subst 813 81 199 475 815
+ 1 145
= 146 817
refl 127
law 819
subst 818 82 196 466 820
subst 810 811 421 816 821
refl 128
law 823
subst 809 127 421 822 824
subst 808 422 211 449 825
refl 129
law 827
subst 807 128 211 826 828
subst 806 340 211 341 829
refl 142
law 831
subst 805 129 211 830 832
subst 182 699 604 803 833
subst 182 604 204 698 834
subst 182 204 183 603 835
subst 182 183 143 195 836
mp 144 171 837
intro 838
+ 502 187
+ 175 46
= 840 841
= 1 178
subst 843 80 85 93 556
+ 138 136
refl 845
law 846
subst 842 85 80 844 847
mp 141 839 848
mp 133 134 849
intro 850
mp 106 126 851
intro 852
mp 125 93 853
intro 854
gen 855
mp 89 93 856
intro 857
dne 858
mp 109 93 859
intro 860
gen 861
mp 92 93 862
intro 863
dne 864
intro 865
gen 866
gen 867
gen 868
gen 869
intro 870
* 271 5
= 872 1
* 1 18
* 5 271
= 875 1
* 1 17
+ 877 55
* 5 73
* 5 17
+ 879 880
= 881 1
+ 61 55
* 73 5
+ 884 880
+ 884 1
= 885 886
spec 57 1 93
spec 56 5 888
refl 883
law 890
subst 887 55 50 889 891
+ 1 880
= 881 893
spec 56 17 888
refl 878
law 896
subst 894 877 61 895 897
subst 882 883 68 892 898
* 5 431
+ 879 50
= 900 901
spec 65 1 93
spec 64 17 903
spec 902 5 904
subst 876 878 68 899 905
* 271 1
* 1 271
= 907 908
spec 57 18 93
spec 909 1 910
subst 873 874 68 906 911
gen 912
gen 913
gen 914
mp 72 871 915
intro 916
s 1
+ 5 918
* 17 919
* 17 918
+ 60 921
= 920 922
imp 63 923
all 924
+ 1 0
* 5 926
* 5 0
+ 50 928
= 927 929
ind 63
+ 5 0
* 17 932
= 933 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 937 938
* 17 0
= 1 940
mul0 5
law 942
refl 928
law 944
subst 941 928 0 943 945
refl 936
law 947
subst 939 0 928 946 948
= 1 937
add0 50
law 951
subst 950 936 50 952 948
subst 935 936 929 949 953
= 933 61
add0 1
law 956
refl 927
law 958
subst 955 926 1 957 959
subst 934 50 929 954 960
mp 930 931 961
+ 17 6
* 73 963
= 964 1
* 17 9
s 18
* 73 967
= 968 1
+ 59 17
* 73 18
+ 971 73
= 972 1
+ 62 17
* 73 17
+ 975 884
+ 976 73
= 977 1
+ 61 17
+ 60 979
+ 884 73
+ 975 981
+ 975 1
= 982 983
* 73 6
= 1 985
mulS 17 1
law 987
refl 921
law 989
subst 986 921 979 988 990
refl 980
law 992
subst 984 979 921 991 993
+ 976 1
+ 975 886
= 995 996
* 74 73
+ 998 5
+ 999 1
+ 998 8
= 1000 1001
all 1002
spec 23 60 93
spec 1003 61 1004
spec 997 17 1005
subst 978 980 922 994 1006
= 972 432
refl 970
law 1009
subst 1008 59 62 93 1010
subst 973 974 922 1007 1011
mulS 17 8
law 1013
subst 969 970 922 1012 1014
= 964 382
addS 5 1
law 1017
refl 920
law 1019
subst 1016 919 9 1018 1020
subst 965 966 922 1015 1021
intro 1022
gen 1023
mp 925 962 1024
gen 1025
gen 1026
mp 66 917 1027
intro 1028
* 5 918
* 918 5
= 1030 1031
imp 56 1032
all 1033
= 502 42
ind 56
= 928 1
* 0 5
= 1 1038
spec 43 1 93
refl 42
law 1041
subst 1039 42 0 1040 1042
mul0 1
law 1044
subst 1037 0 42 1043 1045
mp 1035 1036 1046
* 17 6
= 1048 1
+ 50 5
+ 60 17
= 1051 1
+ 55 5
* 6 17
= 1 1054
spec 53 1 93
spec 52 5 1056
refl 1031
law 1058
subst 1055 1031 1053 1057 1059
+ 1 17
= 1051 1061
refl 1050
law 1063
subst 1062 50 55 93 1064
subst 1052 1053 1031 1060 1065
mulS 5 1
law 1067
subst 1049 1050 1031 1066 1068
intro 1069
gen 1070
mp 1034 1047 1071
gen 1072
mp 58 1029 1073
intro 1074
* 6 918
+ 1030 918
= 1076 1077
imp 52 1078
all 1079
* 918 0
+ 502 0
= 1081 1082
ind 52
* 6 0
= 1085 1
= 0 1
+ 928 0
= 1 1088
add0 502
law 1090
refl 1082
law 1092
subst 1089 1082 502 1091 1093
= 1 928
refl 502
law 1096
subst 1095 502 0 1045 1097
subst 1087 502 1082 1094 1098
mul0 918
law 1100
subst 1086 0 1082 1099 1101
mp 1083 1084 1102
s 17
* 1104 6
= 1105 1
+ 49 6
* 1104 5
+ 1108 1104
= 1109 1
+ 51 6
+ 60 5
+ 1112 1104
= 1113 1
+ 51 5
s 1115
+ 1112 17
s 1117
= 1118 1
+ 1050 1
s 1120
+ 1051 5
s 1122
= 1123 1
+ 1050 918
+ 1051 6
+ 1 6
= 1126 1127
= 1 1048
refl 1030
law 1130
subst 1129 1030 1050 1068 1131
refl 1125
law 1133
subst 1128 1050 1030 1132 1134
= 1 1126
addS 1050 1
law 1137
subst 1136 1125 1121 1138 1134
subst 1124 1125 1077 1135 1139
= 1118 918
+ 1112 1
+ 938 5
= 1142 1143
+ 975 5
+ 1145 1
+ 983 5
= 1146 1147
all 1148
spec 29 50 93
spec 1149 1 1150
spec 1144 5 1151
refl 1116
law 1153
subst 1141 1115 1120 1152 1154
subst 1119 1121 1077 1140 1155
addS 51 5
law 1157
subst 1114 1116 1077 1156 1158
+ 1 1104
= 1109 1160
refl 1107
law 1162
subst 1161 49 51 93 1163
subst 1110 1111 1077 1159 1164
mulS 6 1
law 1166
subst 1106 1107 1077 1165 1167
intro 1168
gen 1169
mp 1080 1103 1170
gen 1171
mp 54 1075 1172
intro 1173
* 5 45
= 1175 1
+ 502 1
+ 928 5
= 1178 1
spec 3 1 93
= 1178 13
refl 1177
law 1182
subst 1181 502 0 1045 1183
subst 1179 2 1 1180 1184
mulS 1 0
law 1186
subst 1176 1177 1 1185 1187
gen 1188
mp 48 1174 1189
intro 1190
* 0 918
= 1192 0
imp 43 1193
all 1194
* 0 0
= 1196 0
ind 43
mul0 0
law 1199
mp 1197 1198 1200
* 0 6
= 1202 1
+ 42 0
+ 1038 0
= 1205 1
add0 42
law 1207
subst 1206 42 0 93 1208
mulS 0 1
law 1210
subst 1203 1204 0 1209 1211
intro 1212
gen 1213
mp 1195 1201 1214
mp 44 1191 1215
intro 1216
+ 17 918
= 1218 919
imp 1219 37
imp 38 1220
all 1221
= 932 926
= 5 1
imp 1223 1224
ind 38
= 17 1
+ 17 0
= 1228 1
subst 1229 926 1 957 93
= 1 1228
add0 5
law 1232
refl 932
law 1234
subst 1231 932 5 1233 1235
subst 1227 932 1 1230 1236
intro 1237
mp 1225 1226 1238
s 25
= 1240 9
inj 25 8
law 1242
+ 73 5
s 1244
= 1245 1
+ 73 6
= 1247 1
subst 1248 919 9 1018 93
= 1 1247
addS 17 1
law 1251
refl 1218
law 1253
subst 1250 1218 1240 1252 1254
subst 1246 1218 9 1249 1255
mp 1241 1243 1256
mp 36 93 1257
intro 1258
intro 1259
gen 1260
mp 1222 1239 1261
gen 1262
gen 1263
mp 41 1217 1264
intro 1265
+ 73 18
= 1267 1
+ 271 5
= 1269 1
+ 5 17
+ 1271 1
+ 200 1
+ 17 431
= 1273 1274
+ 1244 1
+ 73 8
= 1276 1277
all 1278
spec 23 5 93
spec 1279 17 1280
spec 1275 1 1281
= 1269 13
spec 433 5 434
refl 19
law 1285
subst 1283 18 1271 1284 1286
subst 1270 1272 31 1282 1287
= 1 1269
+ 271 1
+ 73 25
= 1290 1291
+ 74 5
+ 1293 1
= 1294 442
all 1295
spec 23 17 93
spec 1296 5 1297
spec 1292 1 1298
subst 1289 19 20 1299 1286
subst 1268 19 31 1288 1300
gen 1301
gen 1302
gen 1303
mp 35 1266 1304
intro 1305
+ 17 13
+ 1244 17
= 1 1308
spec 1296 1 1297
spec 1278 5 1310
refl 26
law 1312
subst 1309 26 1307 1311 1313
= 1267 431
= 25 1061
spec 15 5 93
spec 1316 1 1317
refl 20
law 1319
subst 1315 8 13 1318 1320
subst 1268 1307 26 1314 1321
subst 1270 20 26 1322 1299
gen 1323
gen 1324
gen 1325
mp 30 1306 1326
intro 1327
+ 18 918
+ 17 919
= 1329 1330
imp 21 1331
all 1332
+ 8 0
+ 5 926
= 1334 1335
ind 21
+ 18 0
= 1338 1
= 18 25
= 1 932
refl 926
law 1342
subst 1341 926 1 957 1343
refl 8
law 1345
subst 1340 1 926 1344 1346
add0 8
law 1348
subst 1339 8 1335 1347 1349
mp 1336 1337 1350
+ 271 6
= 1352 1
s 19
s 1269
= 1355 1
s 20
s 1267
= 1358 1
+ 17 9
+ 73 967
= 1361 431
= 1 963
refl 919
law 1364
subst 1363 919 9 1018 1365
refl 1360
law 1367
subst 1362 9 919 1366 1368
= 1 1361
addS 17 8
law 1371
subst 1370 1360 1357 1372 1368
subst 1359 1360 1330 1369 1373
= 1355 918
refl 1354
law 1376
subst 1375 19 20 93 1377
subst 1356 1357 1330 1374 1378
addS 18 1
law 1380
subst 1353 1354 1330 1379 1381
intro 1382
gen 1383
mp 1333 1351 1384
gen 1385
gen 1386
mp 24 1328 1387
intro 1388
+ 918 5
= 919 1390
imp 14 1391
all 1392
= 926 2
ind 14
= 932 1
+ 0 5
= 1 1397
refl 2
law 1399
subst 1398 2 1 1180 1400
subst 1396 1 2 1401 957
mp 1394 1395 1402
= 963 1
= 967 1
s 13
+ 6 17
= 1 1407
spec 11 1 93
spec 10 5 1409
refl 1390
law 1411
subst 1408 1390 1406 1410 1412
= 967 918
refl 9
law 1415
subst 1414 8 13 93 1416
subst 1405 1406 1390 1413 1417
subst 1404 9 1390 1418 1018
intro 1419
gen 1420
mp 1393 1403 1421
gen 1422
mp 16 1389 1423
intro 1424
+ 6 918
s 919
= 1426 1427
imp 10 1428
all 1429
+ 918 0
s 926
= 1431 1432
ind 10
+ 6 0
= 1435 1
= 6 918
refl 918
law 1438
subst 1437 1 926 1344 1439
add0 918
law 1441
subst 1436 918 1432 1440 1442
mp 1433 1434 1443
+ 1104 6
= 1445 1
s 7
+ 1104 5
s 1448
= 1449 1
s 9
s 967
= 1452 918
refl 1451
law 1454
subst 1453 9 919 1366 1455
= 1449 918
refl 1447
law 1458
subst 1457 7 9 93 1459
subst 1450 1451 1427 1456 1460
addS 6 1
law 1462
subst 1446 1447 1427 1461 1463
intro 1464
gen 1465
mp 1430 1444 1466
gen 1467
mp 12 1425 1468
intro 1469
+ 0 918
= 1471 918
imp 3 1472
all 1473
+ 0 0
= 1475 0
ind 3
add0 0
law 1478
mp 1476 1477 1479
+ 0 6
= 1481 1
s 2
s 1397
= 1484 918
refl 1483
law 1486
subst 1485 2 1 93 1487
addS 0 1
law 1489
subst 1482 1483 918 1488 1490
intro 1491
gen 1492
mp 1474 1480 1493
mp 4 1470 1494"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5))))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((0 + (n3 + ((n1 * n4) + (n0 * n5)))) = (0 + (n2 + ((n0 * n4) + (n1 * n5))))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((0 + (n3 + ((n1 * n4) + (n0 * n5)))) = (0 + (n2 + ((n0 * n4) + (n1 * n5)))))))))))) :=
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
