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
v n3
* 2 3
v n9
v n2
* 5 6
+ 4 7
+ 1 8
v n1
* 2 10
v n0
* 5 12
+ 11 13
+ 9 14
+ 0 15
v n6
v n5
* 5 3
* 2 6
+ 19 20
+ 18 21
* 5 10
* 2 12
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
+ 1 14
+ 0 36
+ 18 25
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
imp 95 90
v n3
* 75 97
* 77 17
+ 98 99
+ 74 100
+ 101 79
+ 73 102
* 77 97
* 75 17
+ 104 105
+ 83 106
+ 107 86
+ 82 108
= 103 109
imp 110 90
all 111
imp 112 90
imp 113 90
all 114
imp 115 90
imp 96 116
imp 116 96
hyp
v n10
* 120 1
+ 84 121
+ 83 122
+ 75 123
* 120 5
+ 125 78
+ 82 126
+ 73 127
= 124 128
imp 129 90
all 130
imp 131 90
imp 132 90
all 133
imp 134 90
v n11
* 136 1
+ 125 137
+ 82 138
+ 77 139
* 136 5
+ 141 121
+ 73 142
+ 75 143
= 140 144
imp 145 90
all 146
imp 147 90
imp 148 90
all 149
imp 150 90
+ 74 17
* 77 152
+ 153 121
+ 83 154
+ 75 155
* 120 152
+ 157 78
+ 82 158
+ 73 159
= 156 160
imp 161 90
all 162
imp 163 90
+ 97 5
spec 149 165 119
* 75 165
* 77 25
+ 167 168
+ 74 169
+ 73 170
* 77 165
* 75 25
+ 172 173
+ 83 174
+ 82 175
= 171 176
spec 162 25 119
* 103 45
* 109 0
+ 179 180
* 109 45
* 103 0
+ 182 183
= 181 184
+ 171 184
+ 176 184
= 186 187
* 120 165
+ 153 189
+ 83 190
+ 75 191
+ 192 1
+ 157 172
+ 82 194
+ 73 195
+ 196 1
= 193 197
= 192 196
imp 198 199
+ 83 97
* 120 201
* 136 152
+ 202 203
+ 82 204
+ 77 205
+ 206 1
= 207 8
= 206 5
imp 208 209
all 210
spec 40 171 119
spec 211 176 212
spec 200 184 213
mp 188 214 119
intro 215
* 120 74
+ 217 104
+ 82 218
* 120 17
+ 220 84
+ 219 221
+ 73 222
* 223 45
* 77 74
* 120 97
+ 225 226
+ 83 227
+ 99 125
+ 228 229
+ 75 230
* 231 0
+ 224 232
+ 192 233
= 234 1
+ 176 181
+ 196 233
= 197 237
* 231 45
* 223 0
+ 239 240
= 1 241
refl 181
law 243
subst 242 181 184 119 244
refl 187
law 246
subst 238 184 181 245 247
* 1 75
* 1 77
* 5 75
* 5 77
* 17 75
* 17 77
* 97 75
* 97 77
+ 82 73
+ 83 257
+ 74 258
+ 256 259
+ 255 260
+ 254 261
+ 253 262
+ 252 263
+ 251 264
+ 250 265
+ 249 266
+ 196 241
= 1 268
= 268 1
+ 83 82
+ 256 271
+ 253 272
+ 252 273
+ 249 274
+ 74 73
+ 255 276
+ 254 277
+ 251 278
+ 250 279
+ 275 280
* 17 120
* 74 120
+ 283 257
+ 256 284
+ 282 285
+ 252 286
* 5 120
* 97 120
* 74 77
+ 83 75
+ 290 291
+ 289 292
+ 254 293
+ 288 294
+ 287 295
= 296 1
+ 274 280
+ 249 298
+ 286 295
+ 252 300
+ 252 1
= 301 302
= 300 1
+ 251 263
+ 250 305
+ 252 306
+ 73 75
+ 82 308
+ 83 309
+ 283 310
+ 290 311
+ 289 312
+ 256 313
+ 254 314
+ 288 315
+ 282 316
= 317 1
+ 252 305
+ 250 319
+ 282 315
+ 288 321
+ 288 1
= 322 323
+ 254 1
+ 282 325
+ 282 1
+ 254 327
= 326 328
* 97 136
+ 330 8
+ 330 1
+ 5 332
= 331 333
all 334
spec 34 252 119
spec 335 251 336
spec 329 263 337
refl 320
law 339
subst 324 319 265 338 340
+ 282 323
+ 288 327
= 342 343
spec 335 250 336
spec 344 305 345
subst 318 320 266 341 346
+ 273 280
+ 252 348
+ 285 295
+ 282 350
= 351 327
= 350 1
+ 251 262
+ 250 354
+ 253 355
+ 254 313
+ 288 357
+ 256 358
= 359 1
+ 253 354
+ 250 361
+ 256 357
+ 288 363
= 364 323
+ 256 325
+ 256 1
+ 254 367
= 366 368
+ 283 8
+ 283 1
+ 5 371
= 370 372
all 373
spec 34 253 119
spec 374 251 375
spec 369 262 376
refl 362
law 378
subst 365 361 305 377 379
+ 256 323
+ 288 367
= 381 382
spec 374 250 375
spec 383 354 384
subst 360 362 306 380 385
+ 272 280
+ 253 387
+ 284 295
+ 256 389
= 390 367
= 389 1
+ 255 259
+ 254 393
+ 251 394
+ 250 395
+ 256 396
+ 290 310
+ 289 398
+ 254 399
+ 288 400
+ 283 401
= 402 1
+ 256 395
+ 250 404
+ 283 400
+ 288 406
= 407 323
= 406 1
+ 256 394
+ 251 410
+ 283 399
+ 254 412
= 413 325
= 412 1
+ 256 393
+ 254 416
+ 283 398
+ 289 418
+ 289 1
= 419 420
+ 290 1
+ 283 422
+ 290 371
= 423 424
* 83 136
+ 426 8
+ 426 1
+ 5 428
= 427 429
all 430
spec 34 256 119
spec 431 255 432
spec 425 259 433
refl 417
law 435
subst 421 416 261 434 436
+ 283 420
+ 289 371
= 438 439
spec 431 254 432
spec 440 393 441
subst 415 417 262 437 442
refl 411
law 444
subst 414 410 262 443 445
+ 283 325
+ 254 371
= 447 448
spec 431 251 432
spec 449 394 450
subst 409 411 354 446 451
refl 405
law 453
subst 408 404 354 452 454
+ 283 323
+ 288 371
= 456 457
spec 431 250 432
spec 458 395 459
subst 403 405 355 455 460
+ 271 280
+ 256 462
+ 257 295
+ 283 464
= 465 371
= 464 1
+ 74 257
+ 255 468
+ 254 469
+ 251 470
+ 250 471
+ 83 472
+ 83 308
+ 290 474
+ 289 475
+ 254 476
+ 288 477
+ 82 478
= 479 1
+ 83 471
+ 250 481
+ 82 477
+ 288 483
= 484 323
= 483 1
+ 83 470
+ 251 487
+ 82 476
+ 254 489
= 490 325
= 489 1
+ 83 469
+ 254 493
+ 82 475
+ 289 495
= 496 420
= 495 1
+ 83 468
+ 255 499
+ 82 474
+ 290 501
= 502 422
+ 83 1
+ 82 504
+ 82 1
+ 83 506
= 505 507
+ 73 8
+ 73 1
+ 5 510
= 509 511
all 512
spec 34 83 119
spec 513 74 514
spec 508 257 515
refl 500
law 517
subst 503 499 259 516 518
+ 82 422
+ 290 506
= 520 521
spec 513 255 514
spec 522 468 523
subst 498 500 393 519 524
refl 494
law 526
subst 497 493 393 525 527
+ 82 420
+ 289 506
= 529 530
spec 513 254 514
spec 531 469 532
subst 492 494 394 528 533
refl 488
law 535
subst 491 487 394 534 536
+ 82 325
+ 254 506
= 538 539
spec 513 251 514
spec 540 470 541
subst 486 488 395 537 542
refl 482
law 544
subst 485 481 395 543 545
+ 82 323
+ 288 506
= 547 548
spec 513 250 514
spec 549 471 550
subst 480 482 396 546 551
+ 82 280
+ 83 553
+ 73 295
+ 82 555
= 556 506
= 555 1
+ 82 279
+ 250 559
+ 73 294
+ 288 561
= 562 323
= 561 1
+ 82 278
+ 251 565
+ 73 293
+ 254 567
= 568 325
= 567 1
+ 82 277
+ 254 571
+ 73 292
+ 289 573
= 574 420
= 573 1
+ 82 276
+ 255 577
+ 73 291
+ 290 579
= 580 422
+ 73 504
+ 83 510
= 582 583
+ 75 8
+ 75 1
+ 5 586
= 585 587
all 588
spec 34 82 119
spec 589 74 590
spec 584 73 591
refl 578
law 593
subst 581 577 468 592 594
+ 73 422
+ 290 510
= 596 597
spec 589 255 590
spec 598 276 599
subst 576 578 469 595 600
refl 572
law 602
subst 575 571 469 601 603
+ 73 420
+ 289 510
= 605 606
spec 589 254 590
spec 607 277 608
subst 570 572 470 604 609
refl 566
law 611
subst 569 565 470 610 612
+ 73 325
+ 254 510
= 614 615
spec 589 251 590
spec 616 278 617
subst 564 566 471 613 618
refl 560
law 620
subst 563 559 471 619 621
+ 73 323
+ 288 510
= 623 624
spec 589 250 590
spec 625 279 626
subst 558 560 472 622 627
refl 554
law 629
subst 557 553 472 628 630
+ 257 1
+ 82 510
= 632 633
+ 73 5
+ 635 1
= 636 509
all 637
spec 23 83 119
spec 638 82 639
spec 634 280 640
subst 467 554 473 631 641
subst 467 473 396 552 642
refl 463
law 644
subst 466 462 396 643 645
+ 284 1
+ 283 632
= 647 648
+ 426 5
+ 650 1
= 651 427
all 652
spec 23 256 119
spec 653 271 654
spec 649 280 655
subst 392 463 397 646 656
subst 392 397 355 461 657
refl 388
law 659
subst 391 387 355 658 660
+ 285 1
+ 256 647
= 662 663
+ 283 5
+ 665 1
= 666 370
all 667
spec 23 253 119
spec 668 272 669
spec 664 280 670
subst 353 388 356 661 671
subst 353 356 306 386 672
refl 349
law 674
subst 352 348 306 673 675
+ 286 1
+ 282 662
= 677 678
+ 330 5
+ 680 1
= 681 331
all 682
spec 23 252 119
spec 683 273 684
spec 679 280 685
subst 304 349 307 676 686
subst 304 307 266 347 687
refl 299
law 689
subst 303 298 266 688 690
+ 287 1
+ 252 677
= 692 693
+ 282 5
+ 695 1
+ 282 8
= 696 697
all 698
spec 23 249 119
spec 699 274 700
spec 694 280 701
subst 297 299 267 691 702
+ 275 181
+ 287 241
= 705 692
= 241 1
+ 280 0
add0 280
law 709
+ 280 180
+ 295 240
+ 295 1
= 712 713
= 240 1
* 275 0
mul0 275
law 717
* 1 0
= 240 719
= 223 1
+ 256 83
+ 253 722
+ 252 723
+ 249 724
+ 82 725
+ 283 82
+ 256 727
+ 282 728
+ 252 729
+ 73 730
= 731 1
+ 82 724
+ 249 733
+ 73 729
+ 252 735
= 736 302
= 735 1
+ 82 723
+ 252 739
+ 73 728
+ 282 741
= 742 327
= 741 1
+ 82 722
+ 253 745
+ 73 727
+ 256 747
= 748 367
= 747 1
+ 82 83
+ 256 751
+ 73 82
+ 283 753
= 754 371
+ 1 73
= 510 756
spec 15 82 119
spec 757 83 758
refl 752
law 760
subst 755 751 271 759 761
+ 73 371
+ 283 510
= 763 764
spec 589 256 590
spec 765 83 766
subst 750 752 272 762 767
refl 746
law 769
subst 749 745 272 768 770
+ 73 367
+ 256 510
= 772 773
spec 589 253 590
spec 774 722 775
subst 744 746 273 771 776
refl 740
law 778
subst 743 739 273 777 779
+ 73 327
+ 282 510
= 781 782
spec 589 252 590
spec 783 723 784
subst 738 740 274 780 785
refl 734
law 787
subst 737 733 274 786 788
+ 73 302
+ 252 510
= 790 791
spec 589 249 590
spec 792 724 793
subst 732 734 275 789 794
= 223 510
= 222 1
+ 249 252
+ 723 798
+ 252 282
+ 728 800
= 801 1
+ 252 722
+ 249 803
+ 253 804
+ 282 727
+ 252 806
+ 256 807
= 808 1
+ 253 803
+ 249 810
+ 256 806
+ 252 812
= 813 302
+ 256 327
+ 282 367
= 815 816
spec 374 252 375
spec 817 722 818
refl 811
law 820
subst 814 810 724 819 821
+ 256 302
+ 252 367
= 823 824
spec 374 249 375
spec 825 803 826
subst 809 811 725 822 827
+ 722 798
+ 253 829
+ 727 800
+ 256 831
= 832 367
= 831 1
+ 252 83
+ 249 835
+ 256 836
+ 282 82
+ 252 838
+ 283 839
= 840 1
+ 256 835
+ 249 842
+ 283 838
+ 252 844
= 845 302
+ 283 327
+ 282 371
= 847 848
spec 431 252 432
spec 849 83 850
refl 843
law 852
subst 846 842 803 851 853
+ 283 302
+ 252 371
= 855 856
spec 431 249 432
spec 857 835 858
subst 841 843 804 854 859
+ 83 798
+ 256 861
+ 82 800
+ 283 863
= 864 371
= 863 1
+ 83 252
+ 249 867
+ 82 282
+ 252 869
= 870 302
+ 1 82
= 506 872
spec 15 83 119
spec 873 252 874
refl 868
law 876
subst 871 867 835 875 877
+ 82 302
+ 252 506
= 879 880
spec 513 249 514
spec 881 252 882
subst 866 868 836 878 883
refl 862
law 885
subst 865 861 836 884 886
+ 727 1
+ 283 506
= 888 889
spec 653 83 654
spec 890 798 891
subst 834 862 837 887 892
subst 834 837 804 860 893
refl 830
law 895
subst 833 829 804 894 896
+ 728 1
+ 256 888
= 898 899
spec 668 722 669
spec 900 798 901
subst 802 830 805 897 902
subst 802 805 725 828 903
+ 723 86
+ 728 221
= 906 898
= 221 1
+ 252 249
+ 1 282
= 327 910
spec 15 252 119
spec 911 249 912
+ 252 85
+ 282 84
= 915 327
= 78 250
spec 57 75 119
spec 917 1 918
refl 914
law 920
subst 916 85 249 919 921
+ 1 84
= 221 923
* 1 120
= 121 925
spec 57 77 119
spec 926 5 927
refl 86
law 929
subst 924 84 252 928 930
subst 908 914 909 922 931
subst 908 909 798 913 932
refl 905
law 934
subst 907 86 798 933 935
+ 1 221
= 222 937
= 219 1
+ 253 256
+ 83 940
+ 256 283
+ 82 942
= 943 1
+ 83 256
+ 253 945
+ 82 283
+ 256 947
= 948 367
spec 873 256 874
refl 946
law 951
subst 949 945 722 950 952
+ 82 367
+ 256 506
= 954 955
spec 513 253 514
spec 956 256 957
subst 944 946 723 953 958
= 219 506
= 218 1
+ 256 253
+ 1 283
= 371 963
spec 15 256 119
spec 964 253 965
+ 256 105
+ 283 104
= 968 371
spec 917 17 918
refl 967
law 971
subst 969 105 253 970 972
+ 1 104
= 218 974
spec 926 97 927
refl 106
law 977
subst 975 104 256 976 978
subst 961 967 962 973 979
subst 961 962 940 966 980
refl 107
law 982
subst 960 106 940 981 983
subst 939 941 723 959 984
refl 108
law 986
subst 938 107 723 985 987
subst 797 905 799 936 988
subst 797 799 725 904 989
refl 109
law 991
subst 796 108 725 990 992
subst 721 726 275 795 993
refl 180
law 995
subst 720 109 275 994 996
subst 715 716 0 718 997
refl 711
law 999
subst 714 180 0 998 1000
+ 1 240
= 241 1002
= 239 1
* 280 45
* 295 45
= 1006 1
* 250 45
* 279 45
+ 1008 1009
* 288 45
* 294 45
+ 1011 1012
= 1013 1
+ 250 1009
+ 288 1012
= 1016 323
= 1012 1
* 251 45
* 278 45
+ 1019 1020
* 254 45
* 293 45
+ 1022 1023
= 1024 1
+ 251 1020
+ 254 1023
= 1027 325
= 1023 1
* 277 45
+ 1022 1030
* 289 45
* 292 45
+ 1032 1033
= 1034 1
+ 254 1030
+ 289 1033
= 1037 420
= 1033 1
* 255 45
* 276 45
+ 1040 1041
* 290 45
* 291 45
+ 1043 1044
= 1045 1
+ 255 1041
+ 290 1044
= 1048 422
= 1044 1
* 74 45
* 73 45
+ 1051 1052
* 83 45
* 75 45
+ 1054 1055
= 1056 1
+ 74 1052
+ 83 1055
= 1059 504
spec 47 73 119
refl 1058
law 1062
subst 1060 1052 73 1061 1063
+ 1 1055
= 1056 1065
spec 47 74 119
refl 1053
law 1068
subst 1066 1051 74 1067 1069
subst 1057 1058 276 1064 1070
* 291 1
* 83 1
+ 1073 85
= 1072 1074
+ 82 5
* 1076 1
* 82 1
+ 1078 50
= 1077 1079
all 1080
spec 71 74 119
spec 1081 73 1082
spec 1075 45 1083
subst 1050 1053 276 1071 1084
refl 1047
law 1086
subst 1049 1041 276 1085 1087
+ 1 1044
= 1045 1089
spec 47 255 119
refl 1042
law 1092
subst 1090 1040 255 1091 1093
subst 1046 1047 277 1088 1094
* 292 1
* 290 1
+ 1097 1072
= 1096 1098
* 83 120
+ 1100 5
* 1101 1
* 1100 1
+ 1103 50
= 1102 1104
all 1105
spec 71 255 119
spec 1106 276 1107
spec 1099 45 1108
subst 1039 1042 277 1095 1109
refl 1036
law 1111
subst 1038 1030 277 1110 1112
+ 1 1033
= 1034 1114
spec 47 254 119
refl 1031
law 1117
subst 1115 1022 254 1116 1118
subst 1035 1036 278 1113 1119
* 293 1
* 289 1
+ 1122 1096
= 1121 1123
* 74 136
+ 1125 5
* 1126 1
* 1125 1
+ 1128 50
= 1127 1129
all 1130
spec 71 254 119
spec 1131 277 1132
spec 1124 45 1133
subst 1029 1031 278 1120 1134
refl 1026
law 1136
subst 1028 1020 278 1135 1137
+ 1 1023
= 1024 1139
spec 47 251 119
refl 1021
law 1142
subst 1140 1019 251 1141 1143
subst 1025 1026 279 1138 1144
* 294 1
* 254 1
+ 1147 1121
= 1146 1148
+ 289 5
* 1150 1
+ 1122 50
= 1151 1152
all 1153
spec 71 251 119
spec 1154 278 1155
spec 1149 45 1156
subst 1018 1021 279 1145 1157
refl 1015
law 1159
subst 1017 1009 279 1158 1160
+ 1 1012
= 1013 1162
spec 47 250 119
refl 1010
law 1165
subst 1163 1008 250 1164 1166
subst 1014 1015 280 1161 1167
* 295 1
* 288 1
+ 1170 1146
= 1169 1171
* 17 136
+ 1173 5
* 1174 1
* 1173 1
+ 1176 50
= 1175 1177
all 1178
spec 71 250 119
spec 1179 279 1180
spec 1172 45 1181
subst 1007 1010 280 1168 1182
= 239 46
= 231 1
+ 255 74
+ 254 1186
+ 251 1187
+ 250 1188
+ 73 1189
+ 290 83
+ 289 1191
+ 254 1192
+ 288 1193
+ 75 1194
= 1195 1
+ 73 1188
+ 250 1197
+ 75 1193
+ 288 1199
= 1200 323
= 1199 1
+ 73 1187
+ 251 1203
+ 75 1192
+ 254 1205
= 1206 325
= 1205 1
+ 73 1186
+ 254 1209
+ 75 1191
+ 289 1211
= 1212 420
= 1211 1
+ 73 74
+ 255 1215
+ 75 83
+ 290 1217
= 1218 422
+ 1 75
= 586 1220
spec 15 73 119
spec 1221 74 1222
refl 1216
law 1224
subst 1219 1215 276 1223 1225
+ 75 422
+ 290 586
= 1227 1228
+ 77 8
+ 77 1
+ 5 1231
= 1230 1232
all 1233
spec 34 73 119
spec 1234 255 1235
spec 1229 74 1236
subst 1214 1216 277 1226 1237
refl 1210
law 1239
subst 1213 1209 277 1238 1240
+ 75 420
+ 289 586
= 1242 1243
spec 1234 254 1235
spec 1244 1186 1245
subst 1208 1210 278 1241 1246
refl 1204
law 1248
subst 1207 1203 278 1247 1249
+ 75 325
+ 254 586
= 1251 1252
spec 1234 251 1235
spec 1253 1187 1254
subst 1202 1204 279 1250 1255
refl 1198
law 1257
subst 1201 1197 279 1256 1258
+ 75 323
+ 288 586
= 1260 1261
spec 1234 250 1235
spec 1262 1188 1263
subst 1196 1198 280 1259 1264
= 231 586
= 230 1
+ 250 251
+ 1187 1268
+ 288 254
+ 1192 1270
= 1271 1
+ 251 1186
+ 250 1273
+ 254 1274
+ 254 1191
+ 288 1276
+ 289 1277
= 1278 1
+ 254 1273
+ 250 1280
+ 289 1276
+ 288 1282
= 1283 323
+ 289 325
+ 254 420
= 1285 1286
+ 1125 8
+ 1125 1
+ 5 1289
= 1288 1290
all 1291
spec 34 254 119
spec 1292 251 1293
spec 1287 1186 1294
refl 1281
law 1296
subst 1284 1280 1188 1295 1297
+ 289 323
+ 288 420
= 1299 1300
spec 1292 250 1293
spec 1301 1273 1302
subst 1279 1281 1189 1298 1303
+ 1186 1268
+ 254 1305
+ 1191 1270
+ 289 1307
= 1308 420
= 1307 1
+ 251 74
+ 250 1311
+ 255 1312
+ 254 83
+ 288 1314
+ 290 1315
= 1316 1
+ 255 1311
+ 250 1318
+ 290 1314
+ 288 1320
= 1321 323
+ 290 325
+ 254 422
= 1323 1324
+ 1100 8
+ 1100 1
+ 5 1327
= 1326 1328
all 1329
spec 34 255 119
spec 1330 251 1331
spec 1325 74 1332
refl 1319
law 1334
subst 1322 1318 1273 1333 1335
+ 290 323
+ 288 422
= 1337 1338
spec 1330 250 1331
spec 1339 1311 1340
subst 1317 1319 1274 1336 1341
+ 74 1268
+ 255 1343
+ 83 1270
+ 290 1345
= 1346 422
= 1345 1
+ 74 251
+ 250 1349
+ 83 254
+ 288 1351
= 1352 323
+ 1 83
= 504 1354
spec 15 74 119
spec 1355 251 1356
refl 1350
law 1358
subst 1353 1349 1311 1357 1359
+ 83 323
+ 288 504
= 1361 1362
+ 82 8
+ 5 506
= 1364 1365
all 1366
spec 34 74 119
spec 1367 250 1368
spec 1363 251 1369
subst 1348 1350 1312 1360 1370
refl 1344
law 1372
subst 1347 1343 1312 1371 1373
+ 1191 1
+ 290 504
= 1375 1376
+ 1101 1
= 1378 1326
all 1379
spec 23 255 119
spec 1380 74 1381
spec 1377 1268 1382
subst 1310 1344 1313 1374 1383
subst 1310 1313 1274 1342 1384
refl 1306
law 1386
subst 1309 1305 1274 1385 1387
+ 1192 1
+ 289 1375
= 1389 1390
+ 1126 1
= 1392 1288
all 1393
spec 23 254 119
spec 1394 1186 1395
spec 1391 1268 1396
subst 1272 1306 1275 1388 1397
subst 1272 1275 1189 1304 1398
+ 1187 79
+ 1192 229
= 1401 1389
= 229 1
+ 251 250
+ 1 254
= 325 1405
spec 15 251 119
spec 1406 250 1407
+ 251 78
+ 254 125
= 1410 325
spec 926 1 927
refl 1409
law 1413
subst 1411 78 250 1412 1414
+ 1 125
= 229 1416
spec 917 5 918
refl 79
law 1419
subst 1417 76 251 1418 1420
subst 1403 1409 1404 1415 1421
subst 1403 1404 1268 1408 1422
refl 1400
law 1424
subst 1402 79 1268 1423 1425
+ 1 229
= 230 1427
= 228 1
+ 254 255
+ 74 1430
+ 289 290
+ 83 1432
= 1433 1
+ 74 255
+ 254 1435
+ 83 290
+ 289 1437
= 1438 420
spec 1355 255 1356
refl 1436
law 1441
subst 1439 1435 1186 1440 1442
+ 83 420
+ 289 504
= 1444 1445
spec 1367 254 1368
spec 1446 255 1447
subst 1434 1436 1187 1443 1448
= 228 504
= 227 1
+ 255 254
+ 1 290
= 422 1453
spec 15 255 119
spec 1454 254 1455
+ 255 99
+ 290 226
= 1458 422
spec 926 17 927
refl 1457
law 1461
subst 1459 99 254 1460 1462
+ 1 226
= 227 1464
spec 917 97 918
refl 100
law 1467
subst 1465 98 255 1466 1468
subst 1451 1457 1452 1463 1469
subst 1451 1452 1430 1456 1470
refl 101
law 1472
subst 1450 100 1430 1471 1473
subst 1429 1431 1187 1449 1474
refl 102
law 1476
subst 1428 101 1187 1475 1477
subst 1267 1400 1269 1426 1478
subst 1267 1269 1189 1399 1479
refl 103
law 1481
subst 1266 102 1189 1480 1482
subst 1185 1190 280 1265 1483
refl 179
law 1485
subst 1184 103 280 1484 1486
subst 1004 1005 280 1183 1487
subst 1003 179 280 1488 244
subst 707 711 708 1001 1489
subst 707 708 280 710 1490
refl 704
law 1492
subst 706 181 280 1491 1493
+ 1 241
= 268 1495
= 196 1
= 196 510
= 195 1
+ 252 940
+ 249 1500
+ 83 1501
+ 282 942
+ 252 1503
+ 82 1504
= 1505 1
+ 83 1500
+ 249 1507
+ 82 1503
+ 252 1509
= 1510 302
= 1509 1
+ 252 941
+ 282 943
= 1514 327
refl 1513
law 1516
subst 1515 941 723 959 1517
+ 82 327
+ 282 506
= 1519 1520
spec 513 252 514
spec 1521 940 1522
subst 1512 1513 724 1518 1523
refl 1508
law 1525
subst 1511 1507 724 1524 1526
spec 881 1500 882
subst 1506 1508 725 1527 1528
= 195 506
= 194 1
+ 252 256
+ 249 253
+ 1532 1533
+ 282 283
+ 1535 1532
= 1536 1
+ 249 940
+ 252 1538
+ 282 302
+ 252 327
= 1540 1541
spec 335 249 336
spec 1542 940 1543
+ 256 1533
+ 252 1545
+ 283 1532
+ 282 1547
= 1548 327
= 1547 1
+ 249 962
+ 283 256
+ 252 1552
= 1553 302
refl 1551
law 1555
subst 1554 962 940 966 1556
spec 857 253 858
subst 1550 1551 1538 1557 1558
refl 1546
law 1560
subst 1549 1545 1538 1559 1561
+ 1535 1
= 1563 848
spec 683 256 684
spec 1564 1533 1565
subst 1537 1546 1539 1562 1566
subst 1537 1539 1501 1544 1567
+ 1532 173
+ 1535 172
= 1570 1563
= 172 1
+ 1 17
* 75 1573
+ 5 97
* 77 1575
= 1576 1
+ 85 105
+ 84 104
= 1579 1
+ 249 105
+ 252 104
= 1582 302
refl 1581
law 1584
subst 1583 105 253 970 1585
= 1579 974
refl 1578
law 1588
subst 1587 85 249 919 1589
subst 1580 1581 1533 1586 1590
* 77 8
+ 84 78
= 1592 1593
* 120 8
+ 125 121
= 1595 1596
all 1597
spec 65 75 119
spec 1598 1 1599
spec 1594 17 1600
subst 1577 1578 1533 1591 1601
= 172 78
+ 97 1
+ 1 97
= 1604 1605
spec 15 17 119
spec 1606 1 1607
refl 173
law 1609
subst 1603 25 1573 1608 1610
subst 1572 1574 1533 1602 1611
refl 1569
law 1613
subst 1571 173 1533 1612 1614
+ 1 172
= 194 1616
= 157 1
+ 17 74
* 120 1619
= 1620 1
+ 220 217
= 1622 1
+ 282 217
= 1624 327
refl 1582
law 1626
subst 1625 104 256 976 1627
+ 1 217
= 1622 1629
refl 1579
law 1631
subst 1630 84 252 928 1632
subst 1623 1582 1532 1628 1633
* 120 25
+ 220 121
= 1635 1636
* 136 8
+ 141 137
= 1638 1639
all 1640
spec 65 77 119
spec 1641 5 1642
spec 1637 97 1643
subst 1621 1579 1532 1634 1644
= 157 121
+ 74 1
+ 1 74
= 1647 1648
spec 15 97 119
spec 1649 5 1650
refl 172
law 1652
subst 1646 165 1575 1651 1653
subst 1618 1576 1532 1645 1654
refl 174
law 1656
subst 1617 172 1532 1655 1657
subst 1531 1569 1534 1615 1658
subst 1531 1534 1501 1568 1659
refl 175
law 1661
subst 1530 174 1501 1660 1662
subst 1499 1502 725 1529 1663
refl 176
law 1665
subst 1498 175 725 1664 1666
subst 1497 726 275 795 1667
refl 236
law 1669
subst 1496 176 275 1668 1670
subst 270 704 281 1494 1671
subst 270 281 267 703 1672
subst 269 236 267 1673 1670
+ 280 275
+ 295 287
= 1676 1
+ 249 265
+ 250 1678
+ 288 302
+ 252 323
= 1680 1681
+ 1173 8
+ 1173 1
+ 5 1684
= 1683 1685
all 1686
spec 34 250 119
spec 1687 249 1688
spec 1682 265 1689
+ 279 275
+ 250 1691
+ 294 287
+ 288 1693
= 1694 323
= 1693 1
+ 249 264
+ 251 1697
+ 254 302
+ 252 325
= 1699 1700
+ 289 8
+ 5 420
= 1702 1703
all 1704
spec 34 251 119
spec 1705 249 1706
spec 1701 264 1707
+ 278 275
+ 251 1709
+ 293 287
+ 254 1711
= 1712 325
= 1711 1
+ 253 261
+ 252 1715
+ 249 1716
+ 254 1717
+ 256 312
+ 282 1719
+ 252 1720
+ 289 1721
= 1722 1
+ 254 1716
+ 249 1724
+ 289 1720
+ 252 1726
= 1727 302
= 1726 1
+ 254 1715
+ 252 1730
+ 289 1719
+ 282 1732
= 1733 327
+ 289 367
+ 256 420
= 1735 1736
spec 1292 253 1293
spec 1737 261 1738
refl 1731
law 1740
subst 1734 1730 263 1739 1741
+ 289 327
+ 282 420
= 1743 1744
spec 1292 252 1293
spec 1745 1715 1746
subst 1729 1731 264 1742 1747
refl 1725
law 1749
subst 1728 1724 264 1748 1750
+ 289 302
+ 252 420
= 1752 1753
spec 1292 249 1293
spec 1754 1716 1755
subst 1723 1725 1697 1751 1756
+ 277 275
+ 254 1758
+ 292 287
+ 289 1760
= 1761 420
= 1760 1
+ 253 260
+ 252 1764
+ 249 1765
+ 255 1766
+ 256 311
+ 282 1768
+ 252 1769
+ 290 1770
= 1771 1
+ 255 1765
+ 249 1773
+ 290 1769
+ 252 1775
= 1776 302
= 1775 1
+ 255 1764
+ 252 1779
+ 290 1768
+ 282 1781
= 1782 327
+ 290 367
+ 256 422
= 1784 1785
spec 1330 253 1331
spec 1786 260 1787
refl 1780
law 1789
subst 1783 1779 1715 1788 1790
+ 290 327
+ 282 422
= 1792 1793
spec 1330 252 1331
spec 1794 1764 1795
subst 1778 1780 1716 1791 1796
refl 1774
law 1798
subst 1777 1773 1716 1797 1799
+ 290 302
+ 252 422
= 1801 1802
spec 1330 249 1331
spec 1803 1765 1804
subst 1772 1774 1717 1800 1805
+ 276 275
+ 255 1807
+ 291 287
+ 290 1809
= 1810 422
= 1809 1
+ 256 258
+ 253 1813
+ 252 1814
+ 249 1815
+ 74 1816
+ 283 309
+ 256 1818
+ 282 1819
+ 252 1820
+ 83 1821
= 1822 1
+ 74 1815
+ 249 1824
+ 83 1820
+ 252 1826
= 1827 302
= 1826 1
+ 74 1814
+ 252 1830
+ 83 1819
+ 282 1832
= 1833 327
= 1832 1
+ 74 1813
+ 253 1836
+ 83 1818
+ 256 1838
= 1839 367
+ 83 371
+ 283 504
= 1841 1842
spec 1367 256 1368
spec 1843 258 1844
refl 1837
law 1846
subst 1840 1836 260 1845 1847
+ 83 367
+ 256 504
= 1849 1850
spec 1367 253 1368
spec 1851 1813 1852
subst 1835 1837 1764 1848 1853
refl 1831
law 1855
subst 1834 1830 1764 1854 1856
+ 83 327
+ 282 504
= 1858 1859
spec 1367 252 1368
spec 1860 1814 1861
subst 1829 1831 1765 1857 1862
refl 1825
law 1864
subst 1828 1824 1765 1863 1865
+ 83 302
+ 252 504
= 1867 1868
spec 1367 249 1368
spec 1869 1815 1870
subst 1823 1825 1766 1866 1871
+ 73 275
+ 74 1873
+ 75 287
+ 83 1875
= 1876 504
= 1875 1
+ 73 274
+ 249 1879
+ 75 286
+ 252 1881
= 1882 302
= 1881 1
+ 73 273
+ 252 1885
+ 75 285
+ 282 1887
= 1888 327
= 1887 1
+ 73 272
+ 253 1891
+ 75 284
+ 256 1893
= 1894 367
= 1893 1
+ 73 271
+ 256 1897
+ 75 257
+ 283 1899
= 1900 371
= 1899 1
+ 83 753
+ 75 73
+ 82 1904
= 1905 506
spec 1221 82 1222
refl 1903
law 1908
subst 1906 753 257 1907 1909
+ 75 506
+ 82 586
= 1911 1912
spec 1234 83 1235
spec 1913 82 1914
subst 1902 1903 258 1910 1915
refl 1898
law 1917
subst 1901 1897 258 1916 1918
+ 75 371
+ 283 586
= 1920 1921
spec 1234 256 1235
spec 1922 271 1923
subst 1896 1898 1813 1919 1924
refl 1892
law 1926
subst 1895 1891 1813 1925 1927
+ 75 367
+ 256 586
= 1929 1930
spec 1234 253 1235
spec 1931 272 1932
subst 1890 1892 1814 1928 1933
refl 1886
law 1935
subst 1889 1885 1814 1934 1936
+ 75 327
+ 282 586
= 1938 1939
spec 1234 252 1235
spec 1940 273 1941
subst 1884 1886 1815 1937 1942
refl 1880
law 1944
subst 1883 1879 1815 1943 1945
+ 75 302
+ 252 586
= 1947 1948
spec 1234 249 1235
spec 1949 274 1950
subst 1878 1880 1816 1946 1951
refl 1874
law 1953
subst 1877 1873 1816 1952 1954
+ 291 1
+ 83 586
= 1956 1957
+ 1076 1
= 1959 1364
all 1960
spec 23 74 119
spec 1961 73 1962
spec 1958 275 1963
subst 1812 1874 1817 1955 1964
subst 1812 1817 1766 1872 1965
refl 1808
law 1967
subst 1811 1807 1766 1966 1968
+ 292 1
+ 290 1956
= 1970 1971
spec 1380 276 1381
spec 1972 275 1973
subst 1763 1808 1767 1969 1974
subst 1763 1767 1717 1806 1975
refl 1759
law 1977
subst 1762 1758 1717 1976 1978
+ 293 1
+ 289 1970
= 1980 1981
spec 1394 277 1395
spec 1982 275 1983
subst 1714 1759 1718 1979 1984
subst 1714 1718 1697 1757 1985
refl 1710
law 1987
subst 1713 1709 1697 1986 1988
+ 294 1
+ 254 1980
= 1990 1991
+ 1150 1
= 1993 1702
all 1994
spec 23 251 119
spec 1995 278 1996
spec 1992 275 1997
subst 1696 1710 1698 1989 1998
subst 1696 1698 1678 1708 1999
refl 1692
law 2001
subst 1695 1691 1678 2000 2002
+ 288 1990
= 713 2004
+ 1174 1
= 2006 1683
all 2007
spec 23 250 119
spec 2008 279 2009
spec 2005 275 2010
subst 1677 1692 1679 2003 2011
subst 1677 1679 267 1690 2012
+ 280 184
+ 295 233
= 2015 713
= 233 1
+ 275 0
add0 275
law 2019
+ 275 183
+ 287 232
= 2022 692
= 232 1
* 280 0
mul0 280
law 2026
= 232 719
refl 183
law 2029
subst 2028 103 280 1484 2030
subst 2024 2025 0 2027 2031
refl 2021
law 2033
subst 2023 183 0 2032 2034
+ 1 232
= 233 2036
= 224 1
* 275 45
* 287 45
= 2040 1
* 249 45
* 274 45
+ 2042 2043
* 252 45
* 286 45
+ 2045 2046
= 2047 1
+ 249 2043
+ 252 2046
= 2050 302
= 2046 1
* 273 45
+ 2045 2053
* 282 45
* 285 45
+ 2055 2056
= 2057 1
+ 252 2053
+ 282 2056
= 2060 327
= 2056 1
* 253 45
* 272 45
+ 2063 2064
* 256 45
* 284 45
+ 2066 2067
= 2068 1
+ 253 2064
+ 256 2067
= 2071 367
= 2067 1
* 271 45
+ 2066 2074
* 283 45
* 257 45
+ 2076 2077
= 2078 1
+ 256 2074
+ 283 2077
= 2081 371
= 2077 1
* 82 45
+ 1054 2084
+ 2084 1052
= 2086 1
+ 83 2084
+ 82 1052
= 2089 506
spec 47 82 119
refl 2088
law 2092
subst 2090 2084 82 2091 2093
+ 1 1052
= 2086 2095
spec 47 83 119
refl 2085
law 2098
subst 2096 1054 83 2097 2099
subst 2087 2088 271 2094 2100
* 257 1
* 73 1
+ 1078 2103
= 2102 2104
* 635 1
+ 2103 50
= 2106 2107
all 2108
spec 71 83 119
spec 2109 82 2110
spec 2105 45 2111
subst 2083 2085 271 2101 2112
refl 2080
law 2114
subst 2082 2074 271 2113 2115
+ 1 2077
= 2078 2117
spec 47 256 119
refl 2075
law 2120
subst 2118 2066 256 2119 2121
subst 2079 2080 272 2116 2122
* 284 1
* 283 1
+ 2125 2102
= 2124 2126
* 650 1
* 426 1
+ 2129 50
= 2128 2130
all 2131
spec 71 256 119
spec 2132 271 2133
spec 2127 45 2134
subst 2073 2075 272 2123 2135
refl 2070
law 2137
subst 2072 2064 272 2136 2138
+ 1 2067
= 2068 2140
spec 47 253 119
refl 2065
law 2143
subst 2141 2063 253 2142 2144
subst 2069 2070 273 2139 2145
* 285 1
* 256 1
+ 2148 2124
= 2147 2149
* 665 1
+ 2125 50
= 2151 2152
all 2153
spec 71 253 119
spec 2154 272 2155
spec 2150 45 2156
subst 2062 2065 273 2146 2157
refl 2059
law 2159
subst 2061 2053 273 2158 2160
+ 1 2056
= 2057 2162
spec 47 252 119
refl 2054
law 2165
subst 2163 2045 252 2164 2166
subst 2058 2059 274 2161 2167
* 286 1
* 282 1
+ 2170 2147
= 2169 2171
* 680 1
* 330 1
+ 2174 50
= 2173 2175
all 2176
spec 71 252 119
spec 2177 273 2178
spec 2172 45 2179
subst 2052 2054 274 2168 2180
refl 2049
law 2182
subst 2051 2043 274 2181 2183
+ 1 2046
= 2047 2185
spec 47 249 119
refl 2044
law 2188
subst 2186 2042 249 2187 2189
subst 2048 2049 275 2184 2190
* 287 1
* 252 1
+ 2193 2169
= 2192 2194
* 695 1
+ 2170 50
= 2196 2197
all 2198
spec 71 249 119
spec 2199 274 2200
spec 2195 45 2201
subst 2041 2044 275 2191 2202
= 224 46
refl 182
law 2205
subst 2204 109 275 994 2206
subst 2038 2039 275 2203 2207
refl 184
law 2209
subst 2037 182 275 2208 2210
subst 2017 2021 2018 2035 2211
subst 2017 2018 275 2020 2212
refl 2014
law 2214
subst 2016 184 275 2213 2215
+ 1 233
= 234 2217
= 192 1
= 192 586
= 191 1
+ 251 1430
+ 250 2222
+ 74 2223
+ 254 1432
+ 288 2225
+ 83 2226
= 2227 1
+ 74 2222
+ 250 2229
+ 83 2225
+ 288 2231
= 2232 323
= 2231 1
+ 251 1431
+ 254 1433
= 2236 325
refl 2235
law 2238
subst 2237 1431 1187 1449 2239
+ 83 325
+ 254 504
= 2241 2242
spec 1367 251 1368
spec 2243 1430 2244
subst 2234 2235 1188 2240 2245
refl 2230
law 2247
subst 2233 2229 1188 2246 2248
spec 1363 2222 1369
subst 2228 2230 1189 2249 2250
= 191 504
= 190 1
+ 251 255
+ 250 254
+ 2254 2255
+ 254 290
+ 288 289
+ 2257 2258
= 2259 1
+ 250 1430
+ 251 2261
+ 254 323
+ 288 325
= 2263 2264
spec 1705 250 1706
spec 2265 1430 2266
+ 255 2255
+ 251 2268
+ 290 2258
+ 254 2270
= 2271 325
= 2270 1
+ 250 1452
+ 290 289
+ 288 2275
= 2276 323
refl 2274
law 2278
subst 2277 1452 1430 1456 2279
spec 1339 254 1340
subst 2273 2274 2261 2280 2281
refl 2269
law 2283
subst 2272 2268 2261 2282 2284
+ 2257 1
= 2286 1324
spec 1995 255 1996
spec 2287 2255 2288
subst 2260 2269 2262 2285 2289
subst 2260 2262 2223 2267 2290
+ 2254 168
+ 2257 189
= 2293 2286
= 189 1
* 77 1573
* 120 1575
= 2297 1
+ 78 99
+ 125 226
= 2300 1
+ 250 99
+ 288 226
= 2303 323
refl 2302
law 2305
subst 2304 99 254 1460 2306
= 2300 1464
refl 2299
law 2309
subst 2308 78 250 1412 2310
subst 2301 2302 2255 2307 2311
spec 1641 1 1642
spec 1597 17 2313
subst 2298 2299 2255 2312 2314
= 189 121
refl 168
law 2317
subst 2316 25 1573 1608 2318
subst 2295 2296 2255 2315 2319
refl 2292
law 2321
subst 2294 168 2255 2320 2322
+ 1 189
= 190 2324
= 153 1
* 75 1575
* 77 1619
= 2328 1
+ 76 98
+ 99 225
= 2331 1
+ 251 98
+ 254 225
= 2334 325
refl 2333
law 2336
subst 2335 98 255 1466 2337
+ 1 225
= 2331 2339
refl 2330
law 2341
subst 2340 76 251 1418 2342
subst 2332 2333 2254 2338 2343
+ 99 78
= 168 2345
spec 1598 5 1599
spec 2346 97 2347
subst 2329 2330 2254 2344 2348
= 153 78
refl 167
law 2351
subst 2350 165 1575 1651 2352
subst 2326 2327 2254 2349 2353
refl 169
law 2355
subst 2325 167 2254 2354 2356
subst 2253 2292 2256 2323 2357
subst 2253 2256 2223 2291 2358
refl 170
law 2360
subst 2252 169 2223 2359 2361
subst 2221 2224 1189 2251 2362
refl 171
law 2364
subst 2220 170 1189 2363 2365
subst 2219 1190 280 1265 2366
refl 186
law 2368
subst 2218 171 280 2367 2369
subst 235 2014 1675 2216 2370
subst 235 1675 267 2013 2371
subst 235 267 236 1674 2372
subst 235 236 187 248 2373
mp 188 216 2374
intro 2375
+ 46 240
+ 224 719
= 2377 2378
= 1 231
subst 2380 103 109 119 1482
+ 182 180
refl 2382
law 2383
subst 2379 109 103 2381 2384
mp 185 2376 2385
mp 177 178 2386
intro 2387
mp 164 166 2388
intro 2389
mp 151 119 2390
intro 2391
gen 2392
mp 112 119 2393
intro 2394
dne 2395
mp 135 119 2396
intro 2397
gen 2398
mp 115 119 2399
intro 2400
dne 2401
intro 2402
mp 118 119 2403
+ 228 122
+ 75 2405
+ 219 126
+ 73 2407
= 2406 2408
imp 2409 90
all 2410
imp 2411 90
imp 2412 90
all 2413
imp 2414 90
* 120 83
* 136 74
+ 2416 2417
+ 82 2418
+ 2419 138
+ 77 2420
* 136 83
+ 2422 217
+ 73 2423
+ 2424 142
+ 75 2425
= 2421 2426
imp 2427 90
all 2428
imp 2429 90
imp 2430 90
all 2431
imp 2432 90
+ 97 17
* 77 2434
+ 2435 121
+ 228 2436
+ 75 2437
* 120 2434
+ 2439 78
+ 219 2440
+ 73 2441
= 2438 2442
imp 2443 90
all 2444
imp 2445 90
spec 2431 18 119
* 75 18
* 77 1604
+ 2448 2449
+ 101 2450
+ 73 2451
* 77 18
* 75 1604
+ 2453 2454
+ 107 2455
+ 82 2456
= 2452 2457
spec 2444 1604 119
* 81 45
* 88 0
+ 2460 2461
* 88 45
* 81 0
+ 2463 2464
= 2462 2465
+ 2452 2465
+ 2457 2465
= 2467 2468
+ 74 5
* 120 2470
+ 2435 2471
+ 228 2472
+ 75 2473
+ 2474 1
* 77 2470
+ 2439 2476
+ 219 2477
+ 73 2478
+ 2479 1
= 2475 2480
= 2474 2479
imp 2481 2482
+ 74 97
* 120 2484
+ 83 17
* 136 2486
+ 2485 2487
+ 2419 2488
+ 77 2489
+ 2490 1
= 2491 8
= 2490 5
imp 2492 2493
all 2494
spec 40 2452 119
spec 2495 2457 2496
spec 2483 2465 2497
mp 2469 2498 119
intro 2499
+ 82 221
+ 73 2501
* 2502 45
+ 83 229
+ 75 2504
* 2505 0
+ 2503 2506
+ 2474 2507
= 2508 1
+ 2457 2462
+ 2479 2507
= 2480 2511
* 2505 45
* 2502 0
+ 2513 2514
= 1 2515
refl 2462
law 2517
subst 2516 2462 2465 119 2518
refl 2468
law 2520
subst 2512 2465 2462 2519 2521
+ 2479 2515
= 1 2523
= 2523 1
+ 255 272
+ 254 2526
+ 253 2527
+ 252 2528
+ 249 2529
+ 251 276
+ 250 2531
+ 2530 2532
+ 290 284
+ 289 2534
+ 256 2535
+ 282 2536
+ 252 2537
+ 254 291
+ 288 2539
+ 2538 2540
= 2541 1
+ 2529 2532
+ 249 2543
+ 2537 2540
+ 252 2545
= 2546 302
= 2545 1
+ 2528 2532
+ 252 2549
+ 2536 2540
+ 282 2551
= 2552 327
= 2551 1
+ 2527 2532
+ 253 2555
+ 2535 2540
+ 256 2557
= 2558 367
= 2557 1
+ 251 261
+ 250 2561
+ 254 2562
+ 254 312
+ 288 2564
+ 289 2565
= 2566 1
+ 254 2561
+ 250 2568
+ 289 2564
+ 288 2570
= 2571 323
spec 1287 261 1294
refl 2569
law 2574
subst 2572 2568 354 2573 2575
spec 1301 2561 1302
subst 2567 2569 355 2576 2577
+ 2526 2532
+ 254 2579
+ 2534 2540
+ 289 2581
= 2582 420
= 2581 1
+ 251 260
+ 250 2585
+ 255 2586
+ 254 311
+ 288 2588
+ 290 2589
= 2590 1
+ 255 2585
+ 250 2592
+ 290 2588
+ 288 2594
= 2595 323
spec 1325 260 1332
refl 2593
law 2598
subst 2596 2592 2561 2597 2599
spec 1339 2585 1340
subst 2591 2593 2562 2600 2601
+ 272 2532
+ 255 2603
+ 284 2540
+ 290 2605
= 2606 422
= 2605 1
+ 251 259
+ 250 2609
+ 256 2610
+ 254 310
+ 288 2612
+ 283 2613
= 2614 1
+ 256 2609
+ 250 2616
+ 283 2612
+ 288 2618
= 2619 323
spec 449 259 450
refl 2617
law 2622
subst 2620 2616 2585 2621 2623
spec 458 2609 459
subst 2615 2617 2586 2624 2625
+ 271 2532
+ 256 2627
+ 257 2540
+ 283 2629
= 2630 371
= 2629 1
+ 251 468
+ 250 2633
+ 83 2634
+ 254 474
+ 288 2636
+ 82 2637
= 2638 1
+ 83 2633
+ 250 2640
+ 82 2636
+ 288 2642
= 2643 323
= 2642 1
+ 251 499
+ 254 501
= 2647 325
refl 2646
law 2649
subst 2648 499 259 516 2650
spec 540 468 541
subst 2645 2646 2609 2651 2652
refl 2641
law 2654
subst 2644 2640 2609 2653 2655
spec 549 2633 550
subst 2639 2641 2610 2656 2657
+ 82 2532
+ 83 2659
+ 73 2540
+ 82 2661
= 2662 506
= 2661 1
+ 82 2531
+ 250 2665
+ 73 2539
+ 288 2667
= 2668 323
= 2667 1
+ 251 577
+ 254 579
= 2672 325
refl 2671
law 2674
subst 2673 577 468 592 2675
spec 616 276 617
subst 2670 2671 2633 2676 2677
refl 2666
law 2679
subst 2669 2665 2633 2678 2680
spec 625 2531 626
subst 2664 2666 2634 2681 2682
refl 2660
law 2684
subst 2663 2659 2634 2683 2685
spec 634 2532 640
subst 2632 2660 2635 2686 2687
subst 2632 2635 2610 2658 2688
refl 2628
law 2690
subst 2631 2627 2610 2689 2691
spec 649 2532 655
subst 2608 2628 2611 2692 2693
subst 2608 2611 2586 2626 2694
refl 2604
law 2696
subst 2607 2603 2586 2695 2697
+ 2534 1
+ 290 647
= 2699 2700
spec 1380 272 1381
spec 2701 2532 2702
subst 2584 2604 2587 2698 2703
subst 2584 2587 2562 2602 2704
refl 2580
law 2706
subst 2583 2579 2562 2705 2707
+ 2535 1
+ 289 2699
= 2709 2710
spec 1394 2526 1395
spec 2711 2532 2712
subst 2560 2580 2563 2708 2713
subst 2560 2563 355 2578 2714
refl 2556
law 2716
subst 2559 2555 355 2715 2717
+ 2536 1
+ 256 2709
= 2719 2720
spec 668 2527 669
spec 2721 2532 2722
subst 2554 2556 356 2718 2723
subst 2554 356 306 386 2724
refl 2550
law 2726
subst 2553 2549 306 2725 2727
+ 2537 1
+ 282 2719
= 2729 2730
spec 683 2528 684
spec 2731 2532 2732
subst 2548 2550 307 2728 2733
subst 2548 307 266 347 2734
refl 2544
law 2736
subst 2547 2543 266 2735 2737
+ 2538 1
+ 252 2729
= 2739 2740
spec 699 2529 700
spec 2741 2532 2742
subst 2542 2544 267 2738 2743
+ 2530 2462
+ 2538 2515
= 2746 2739
= 2515 1
+ 2532 0
add0 2532
law 2750
+ 2532 2461
+ 2540 2514
+ 2540 1
= 2753 2754
= 2514 1
+ 252 271
+ 249 2757
* 2758 0
mul0 2758
law 2760
= 2514 719
= 2502 1
+ 82 836
+ 73 839
= 2765 1
+ 82 835
+ 249 2767
+ 73 838
+ 252 2769
= 2770 302
= 2769 1
+ 252 751
+ 282 753
= 2774 327
refl 2773
law 2776
subst 2775 751 271 759 2777
spec 783 83 784
subst 2772 2773 2757 2778 2779
refl 2768
law 2781
subst 2771 2767 2757 2780 2782
spec 792 835 793
subst 2766 2768 2758 2783 2784
= 2502 510
= 2501 1
= 2501 506
refl 87
law 2789
subst 2788 86 798 933 2790
subst 2787 861 836 884 2791
refl 88
law 2793
subst 2786 87 836 2792 2794
subst 2763 2764 2758 2785 2795
refl 2461
law 2797
subst 2762 88 2758 2796 2798
subst 2756 2759 0 2761 2799
refl 2752
law 2801
subst 2755 2461 0 2800 2802
+ 1 2514
= 2515 2804
= 2513 1
* 2532 45
* 2540 45
= 2808 1
* 2531 45
+ 1008 2810
* 2539 45
+ 1011 2812
= 2813 1
+ 250 2810
+ 288 2812
= 2816 323
= 2812 1
+ 1019 1041
+ 1022 1044
= 2820 1
+ 251 1041
+ 254 1044
= 2823 325
refl 2822
law 2825
subst 2824 1041 276 1085 2826
= 2820 1089
refl 2819
law 2829
subst 2828 1019 251 1141 2830
subst 2821 2822 2531 2827 2831
* 2539 1
+ 1147 1072
= 2833 2834
spec 1154 276 1155
spec 2835 45 2836
subst 2818 2819 2531 2832 2837
refl 2815
law 2839
subst 2817 2810 2531 2838 2840
+ 1 2812
= 2813 2842
refl 2811
law 2844
subst 2843 1008 250 1164 2845
subst 2814 2815 2532 2841 2846
* 2540 1
+ 1170 2833
= 2848 2849
spec 1179 2531 1180
spec 2850 45 2851
subst 2809 2811 2532 2847 2852
= 2513 46
= 2505 1
+ 73 1312
+ 75 1315
= 2857 1
+ 73 1311
+ 250 2859
+ 75 1314
+ 288 2861
= 2862 323
= 2861 1
+ 251 1215
+ 254 1217
= 2866 325
refl 2865
law 2868
subst 2867 1215 276 1223 2869
spec 1253 74 1254
subst 2864 2865 2531 2870 2871
refl 2860
law 2873
subst 2863 2859 2531 2872 2874
spec 1262 1311 1263
subst 2858 2860 2532 2875 2876
= 2505 586
= 2504 1
= 2504 504
refl 80
law 2881
subst 2880 79 1268 1423 2882
subst 2879 1343 1312 1371 2883
refl 81
law 2885
subst 2878 80 1312 2884 2886
subst 2855 2856 2532 2877 2887
refl 2460
law 2889
subst 2854 81 2532 2888 2890
subst 2806 2807 2532 2853 2891
subst 2805 2460 2532 2892 2518
subst 2748 2752 2749 2803 2893
subst 2748 2749 2532 2751 2894
refl 2745
law 2896
subst 2747 2462 2532 2895 2897
+ 1 2515
= 2523 2899
= 2479 1
+ 255 722
+ 254 2902
+ 253 2903
+ 252 2904
+ 249 2905
+ 82 2906
+ 290 727
+ 289 2908
+ 256 2909
+ 282 2910
+ 252 2911
+ 73 2912
= 2913 1
+ 82 2905
+ 249 2915
+ 73 2911
+ 252 2917
= 2918 302
= 2917 1
+ 82 2904
+ 252 2921
+ 73 2910
+ 282 2923
= 2924 327
= 2923 1
+ 82 2903
+ 253 2927
+ 73 2909
+ 256 2929
= 2930 367
= 2929 1
+ 82 2902
+ 254 2933
+ 73 2908
+ 289 2935
= 2936 420
= 2935 1
+ 255 745
+ 290 747
= 2940 422
refl 2939
law 2942
subst 2941 745 272 768 2943
spec 598 722 599
subst 2938 2939 2526 2944 2945
refl 2934
law 2947
subst 2937 2933 2526 2946 2948
spec 607 2902 608
subst 2932 2934 2527 2949 2950
refl 2928
law 2952
subst 2931 2927 2527 2951 2953
spec 774 2903 775
subst 2926 2928 2528 2954 2955
refl 2922
law 2957
subst 2925 2921 2528 2956 2958
spec 783 2904 784
subst 2920 2922 2529 2959 2960
refl 2916
law 2962
subst 2919 2915 2529 2961 2963
spec 792 2905 793
subst 2914 2916 2530 2964 2965
= 2479 510
= 2478 1
+ 252 1430
+ 249 2969
+ 723 2970
+ 282 1432
+ 252 2972
+ 728 2973
= 2974 1
+ 252 2903
+ 249 2976
+ 253 2977
+ 282 2909
+ 252 2979
+ 256 2980
= 2981 1
+ 253 2976
+ 249 2983
+ 256 2979
+ 252 2985
= 2986 302
spec 817 2903 818
refl 2984
law 2989
subst 2987 2983 2905 2988 2990
spec 825 2976 826
subst 2982 2984 2906 2991 2992
+ 722 2970
+ 253 2994
+ 727 2973
+ 256 2996
= 2997 367
= 2996 1
+ 255 83
+ 254 3000
+ 252 3001
+ 249 3002
+ 256 3003
+ 290 82
+ 289 3005
+ 282 3006
+ 252 3007
+ 283 3008
= 3009 1
+ 256 3002
+ 249 3011
+ 283 3007
+ 252 3013
= 3014 302
= 3013 1
+ 256 3001
+ 252 3017
+ 283 3006
+ 282 3019
= 3020 327
= 3019 1
+ 256 3000
+ 254 3023
+ 283 3005
+ 289 3025
= 3026 420
spec 425 83 433
refl 3024
law 3029
subst 3027 3023 2902 3028 3030
spec 440 3000 441
subst 3022 3024 2903 3031 3032
refl 3018
law 3034
subst 3021 3017 2903 3033 3035
spec 849 3001 850
subst 3016 3018 2976 3036 3037
refl 3012
law 3039
subst 3015 3011 2976 3038 3040
spec 857 3002 858
subst 3010 3012 2977 3041 3042
+ 83 2970
+ 256 3044
+ 82 2973
+ 283 3046
= 3047 371
= 3046 1
+ 83 2969
+ 249 3050
+ 82 2972
+ 252 3052
= 3053 302
= 3052 1
+ 83 1430
+ 252 3056
+ 82 1432
+ 282 3058
= 3059 327
= 3058 1
+ 83 255
+ 254 3062
+ 82 290
+ 289 3064
= 3065 420
spec 873 255 874
refl 3063
law 3068
subst 3066 3062 3000 3067 3069
spec 531 255 532
subst 3061 3063 3001 3070 3071
refl 3057
law 3073
subst 3060 3056 3001 3072 3074
spec 1521 1430 1522
subst 3055 3057 3002 3075 3076
refl 3051
law 3078
subst 3054 3050 3002 3077 3079
spec 881 2969 882
subst 3049 3051 3003 3080 3081
refl 3045
law 3083
subst 3048 3044 3003 3082 3084
spec 890 2970 891
subst 2999 3045 3004 3085 3086
subst 2999 3004 2977 3043 3087
refl 2995
law 3089
subst 2998 2994 2977 3088 3090
spec 900 2970 901
subst 2975 2995 2978 3091 3092
subst 2975 2978 2906 2993 3093
+ 723 2455
+ 728 2477
= 3096 898
= 2477 1
+ 252 254
+ 249 255
+ 3099 3100
+ 282 289
+ 252 290
+ 3102 3103
= 3104 1
+ 249 1430
+ 252 3106
spec 1542 1430 1543
+ 254 3100
+ 252 3109
+ 289 3103
+ 282 3111
= 3112 327
spec 1754 255 1755
refl 3110
law 3115
subst 3113 3109 3106 3114 3116
+ 3102 1
= 3118 1744
spec 683 254 684
spec 3119 3100 3120
subst 3105 3110 3107 3117 3121
subst 3105 3107 2970 3108 3122
+ 3099 2454
+ 3102 2476
= 3125 3118
= 2476 1
* 75 1605
+ 5 74
* 77 3129
= 3130 1
+ 85 98
+ 84 225
= 3133 1
+ 249 98
+ 252 225
= 3136 302
refl 3135
law 3138
subst 3137 98 255 1466 3139
= 3133 2339
refl 3132
law 3142
subst 3141 85 249 919 3143
subst 3134 3135 3100 3140 3144
spec 1594 97 1600
subst 3131 3132 3100 3145 3146
= 2476 78
spec 1649 1 1650
refl 2454
law 3150
subst 3148 1604 1605 3149 3151
subst 3127 3128 3100 3147 3152
refl 3124
law 3154
subst 3126 2454 3100 3153 3155
+ 1 2476
= 2477 3157
= 2439 1
+ 5 17
* 77 3160
+ 17 97
* 120 3162
= 3163 1
+ 84 99
+ 220 226
= 3166 1
+ 252 99
+ 282 226
= 3169 327
refl 3168
law 3171
subst 3170 99 254 1460 3172
= 3166 1464
refl 3165
law 3175
subst 3174 84 252 928 3176
subst 3167 3168 3099 3173 3177
spec 1637 17 1643
subst 3164 3165 3099 3178 3179
= 2439 121
spec 1606 5 1607
refl 2453
law 3183
subst 3181 18 3160 3182 3184
subst 3159 3161 3099 3180 3185
refl 2455
law 3187
subst 3158 2453 3099 3186 3188
subst 3098 3124 3101 3156 3189
subst 3098 3101 2970 3123 3190
refl 3095
law 3192
subst 3097 2455 2970 3191 3193
+ 1 2477
= 2478 3195
refl 2456
law 3197
subst 3196 107 723 985 3198
subst 2968 3095 2971 3194 3199
subst 2968 2971 2906 3094 3200
refl 2457
law 3202
subst 2967 2456 2906 3201 3203
subst 2901 2907 2530 2966 3204
refl 2510
law 3206
subst 2900 2457 2530 3205 3207
subst 2525 2745 2533 2898 3208
subst 2525 2533 267 2744 3209
subst 2524 2510 267 3210 3207
+ 256 276
+ 255 3212
+ 254 3213
+ 253 3214
+ 251 3215
+ 250 3216
+ 3217 2758
+ 283 291
+ 290 3219
+ 289 3220
+ 256 3221
+ 254 3222
+ 288 3223
+ 282 257
+ 252 3225
+ 3224 3226
= 3227 1
+ 3216 2758
+ 250 3229
+ 3223 3226
+ 288 3231
= 3232 323
= 3231 1
+ 3215 2758
+ 251 3235
+ 3222 3226
+ 254 3237
= 3238 325
= 3237 1
+ 252 262
+ 249 3241
+ 253 3242
+ 282 313
+ 252 3244
+ 256 3245
= 3246 1
+ 253 3241
+ 249 3248
+ 256 3244
+ 252 3250
= 3251 302
spec 817 262 818
refl 3249
law 3254
subst 3252 3248 264 3253 3255
spec 825 3241 826
subst 3247 3249 1697 3256 3257
+ 3214 2758
+ 253 3259
+ 3221 3226
+ 256 3261
= 3262 367
= 3261 1
+ 252 261
+ 249 3265
+ 254 3266
+ 282 312
+ 252 3268
+ 289 3269
= 3270 1
+ 254 3265
+ 249 3272
+ 289 3268
+ 252 3274
= 3275 302
spec 1745 261 1746
refl 3273
law 3278
subst 3276 3272 3241 3277 3279
spec 1754 3265 1755
subst 3271 3273 3242 3280 3281
+ 3213 2758
+ 254 3283
+ 3220 3226
+ 289 3285
= 3286 420
= 3285 1
+ 252 260
+ 249 3289
+ 255 3290
+ 282 311
+ 252 3292
+ 290 3293
= 3294 1
+ 255 3289
+ 249 3296
+ 290 3292
+ 252 3298
= 3299 302
spec 1794 260 1795
refl 3297
law 3302
subst 3300 3296 3265 3301 3303
spec 1803 3289 1804
subst 3295 3297 3266 3304 3305
+ 3212 2758
+ 255 3307
+ 3219 3226
+ 290 3309
= 3310 422
= 3309 1
+ 252 259
+ 249 3313
+ 256 3314
+ 282 310
+ 252 3316
+ 283 3317
= 3318 1
+ 256 3313
+ 249 3320
+ 283 3316
+ 252 3322
= 3323 302
spec 849 259 850
refl 3321
law 3326
subst 3324 3320 3289 3325 3327
spec 857 3313 858
subst 3319 3321 3290 3328 3329
+ 276 2758
+ 256 3331
+ 291 3226
+ 283 3333
= 3334 371
= 3333 1
+ 252 258
+ 249 3337
+ 74 3338
+ 282 309
+ 252 3340
+ 83 3341
= 3342 1
+ 74 3337
+ 249 3344
+ 83 3340
+ 252 3346
= 3347 302
spec 1860 258 1861
refl 3345
law 3350
subst 3348 3344 3313 3349 3351
spec 1869 3337 1870
subst 3343 3345 3314 3352 3353
+ 73 2758
+ 74 3355
+ 75 3226
+ 83 3357
= 3358 504
= 3357 1
+ 73 2757
+ 249 3361
+ 75 3225
+ 252 3363
= 3364 302
= 3363 1
+ 252 1897
+ 282 1899
= 3368 327
refl 3367
law 3370
subst 3369 1897 258 1916 3371
spec 1940 271 1941
subst 3366 3367 3337 3372 3373
refl 3362
law 3375
subst 3365 3361 3337 3374 3376
spec 1949 2757 1950
subst 3360 3362 3338 3377 3378
refl 3356
law 3380
subst 3359 3355 3338 3379 3381
spec 1958 2758 1963
subst 3336 3356 3339 3382 3383
subst 3336 3339 3314 3354 3384
refl 3332
law 3386
subst 3335 3331 3314 3385 3387
+ 3219 1
+ 283 1956
= 3389 3390
spec 653 276 654
spec 3391 2758 3392
subst 3312 3332 3315 3388 3393
subst 3312 3315 3290 3330 3394
refl 3308
law 3396
subst 3311 3307 3290 3395 3397
+ 3220 1
+ 290 3389
= 3399 3400
spec 1380 3212 1381
spec 3401 2758 3402
subst 3288 3308 3291 3398 3403
subst 3288 3291 3266 3306 3404
refl 3284
law 3406
subst 3287 3283 3266 3405 3407
+ 3221 1
+ 289 3399
= 3409 3410
spec 1394 3213 1395
spec 3411 2758 3412
subst 3264 3284 3267 3408 3413
subst 3264 3267 3242 3282 3414
refl 3260
law 3416
subst 3263 3259 3242 3415 3417
+ 3222 1
+ 256 3409
= 3419 3420
spec 668 3214 669
spec 3421 2758 3422
subst 3240 3260 3243 3418 3423
subst 3240 3243 1697 3258 3424
refl 3236
law 3426
subst 3239 3235 1697 3425 3427
+ 3223 1
+ 254 3419
= 3429 3430
spec 1995 3215 1996
spec 3431 2758 3432
subst 3234 3236 1698 3428 3433
subst 3234 1698 1678 1708 3434
refl 3230
law 3436
subst 3233 3229 1678 3435 3437
+ 3224 1
+ 288 3429
= 3439 3440
spec 2008 3216 2009
spec 3441 2758 3442
subst 3228 3230 1679 3438 3443
subst 3228 1679 267 1690 3444
+ 3217 2465
+ 3224 2507
= 3447 3439
= 2507 1
+ 2758 0
add0 2758
law 3451
+ 2758 2464
+ 3226 2506
+ 3226 1
= 3454 3455
= 2506 1
* 2532 0
mul0 2532
law 3459
= 2506 719
refl 2464
law 3462
subst 3461 81 2532 2888 3463
subst 3457 3458 0 3460 3464
refl 3453
law 3466
subst 3456 2464 0 3465 3467
+ 1 2506
= 2507 3469
= 2503 1
* 2758 45
* 3226 45
= 3473 1
* 2757 45
+ 2042 3475
* 3225 45
+ 2045 3477
= 3478 1
+ 249 3475
+ 252 3477
= 3481 302
= 3477 1
+ 2045 2074
+ 2055 2077
= 3485 1
+ 252 2074
+ 282 2077
= 3488 327
refl 3487
law 3490
subst 3489 2074 271 2113 3491
= 3485 2117
refl 3484
law 3494
subst 3493 2045 252 2164 3495
subst 3486 3487 2757 3492 3496
* 3225 1
+ 2170 2102
= 3498 3499
spec 2177 271 2178
spec 3500 45 3501
subst 3483 3484 2757 3497 3502
refl 3480
law 3504
subst 3482 3475 2757 3503 3505
+ 1 3477
= 3478 3507
refl 3476
law 3509
subst 3508 2042 249 2187 3510
subst 3479 3480 2758 3506 3511
* 3226 1
+ 2193 3498
= 3513 3514
spec 2199 2757 2200
spec 3515 45 3516
subst 3474 3476 2758 3512 3517
= 2503 46
refl 2463
law 3520
subst 3519 88 2758 2796 3521
subst 3471 3472 2758 3518 3522
refl 2465
law 3524
subst 3470 2463 2758 3523 3525
subst 3449 3453 3450 3468 3526
subst 3449 3450 2758 3452 3527
refl 3446
law 3529
subst 3448 2465 2758 3528 3530
+ 1 2507
= 2508 3532
= 2474 1
+ 256 74
+ 255 3535
+ 254 3536
+ 253 3537
+ 251 3538
+ 250 3539
+ 73 3540
+ 283 83
+ 290 3542
+ 289 3543
+ 256 3544
+ 254 3545
+ 288 3546
+ 75 3547
= 3548 1
+ 73 3539
+ 250 3550
+ 75 3546
+ 288 3552
= 3553 323
= 3552 1
+ 73 3538
+ 251 3556
+ 75 3545
+ 254 3558
= 3559 325
= 3558 1
+ 73 3537
+ 253 3562
+ 75 3544
+ 256 3564
= 3565 367
= 3564 1
+ 73 3536
+ 254 3568
+ 75 3543
+ 289 3570
= 3571 420
= 3570 1
+ 73 3535
+ 255 3574
+ 75 3542
+ 290 3576
= 3577 422
= 3576 1
+ 256 1215
+ 283 1217
= 3581 371
refl 3580
law 3583
subst 3582 1215 276 1223 3584
spec 1922 74 1923
subst 3579 3580 3212 3585 3586
refl 3575
law 3588
subst 3578 3574 3212 3587 3589
spec 1229 3535 1236
subst 3573 3575 3213 3590 3591
refl 3569
law 3593
subst 3572 3568 3213 3592 3594
spec 1244 3536 1245
subst 3567 3569 3214 3595 3596
refl 3563
law 3598
subst 3566 3562 3214 3597 3599
spec 1931 3537 1932
subst 3561 3563 3215 3600 3601
refl 3557
law 3603
subst 3560 3556 3215 3602 3604
spec 1253 3538 1254
subst 3555 3557 3216 3605 3606
refl 3551
law 3608
subst 3554 3550 3216 3607 3609
spec 1262 3539 1263
subst 3549 3551 3217 3610 3611
= 2474 586
= 2473 1
+ 251 940
+ 250 3615
+ 1187 3616
+ 254 942
+ 288 3618
+ 1192 3619
= 3620 1
+ 253 3536
+ 251 3622
+ 250 3623
+ 254 3624
+ 256 3543
+ 254 3626
+ 288 3627
+ 289 3628
= 3629 1
+ 254 3623
+ 250 3631
+ 289 3627
+ 288 3633
= 3634 323
= 3633 1
+ 254 3622
+ 251 3637
+ 289 3626
+ 254 3639
= 3640 325
spec 1737 3536 1738
refl 3638
law 3643
subst 3641 3637 3538 3642 3644
spec 1287 3622 1294
subst 3636 3638 3539 3645 3646
refl 3632
law 3648
subst 3635 3631 3539 3647 3649
spec 1301 3623 1302
subst 3630 3632 3540 3650 3651
+ 1186 3616
+ 254 3653
+ 1191 3619
+ 289 3655
= 3656 420
= 3655 1
+ 253 3535
+ 251 3659
+ 250 3660
+ 255 3661
+ 256 3542
+ 254 3663
+ 288 3664
+ 290 3665
= 3666 1
+ 255 3660
+ 250 3668
+ 290 3664
+ 288 3670
= 3671 323
= 3670 1
+ 255 3659
+ 251 3674
+ 290 3663
+ 254 3676
= 3677 325
spec 1786 3535 1787
refl 3675
law 3680
subst 3678 3674 3622 3679 3681
spec 1325 3659 1332
subst 3673 3675 3623 3682 3683
refl 3669
law 3685
subst 3672 3668 3623 3684 3686
spec 1339 3660 1340
subst 3667 3669 3624 3687 3688
+ 74 3616
+ 255 3690
+ 83 3619
+ 290 3692
= 3693 422
= 3692 1
+ 74 3615
+ 250 3696
+ 83 3618
+ 288 3698
= 3699 323
= 3698 1
+ 74 940
+ 251 3702
+ 83 942
+ 254 3704
= 3705 325
= 3704 1
+ 74 256
+ 253 3708
+ 83 283
+ 256 3710
= 3711 367
spec 1355 256 1356
refl 3709
law 3714
subst 3712 3708 3535 3713 3715
spec 1851 256 1852
subst 3707 3709 3659 3716 3717
refl 3703
law 3719
subst 3706 3702 3659 3718 3720
spec 2243 940 2244
subst 3701 3703 3660 3721 3722
refl 3697
law 3724
subst 3700 3696 3660 3723 3725
spec 1363 3615 1369
subst 3695 3697 3661 3726 3727
refl 3691
law 3729
subst 3694 3690 3661 3728 3730
spec 1377 3616 1382
subst 3658 3691 3662 3731 3732
subst 3658 3662 3624 3689 3733
refl 3654
law 3735
subst 3657 3653 3624 3734 3736
spec 1391 3616 1396
subst 3621 3654 3625 3737 3738
subst 3621 3625 3540 3652 3739
+ 1187 2450
+ 1192 2472
= 3742 1389
= 2472 1
+ 251 253
+ 250 256
+ 3745 3746
+ 254 256
+ 288 283
+ 3748 3749
= 3750 1
+ 250 940
+ 251 3752
spec 2265 940 2266
+ 253 3746
+ 251 3755
+ 256 3749
+ 254 3757
= 3758 325
spec 383 256 384
refl 3756
law 3761
subst 3759 3755 3752 3760 3762
+ 3748 1
= 3764 368
spec 1995 253 1996
spec 3765 3746 3766
subst 3751 3756 3753 3763 3767
subst 3751 3753 3616 3754 3768
+ 3745 2449
+ 3748 2471
= 3771 3764
= 2471 1
* 77 1605
* 120 3129
= 3775 1
+ 78 104
+ 125 217
= 3778 1
+ 250 104
+ 288 217
= 3781 323
refl 3780
law 3783
subst 3782 104 256 976 3784
= 3778 1629
refl 3777
law 3787
subst 3786 78 250 1412 3788
subst 3779 3780 3746 3785 3789
spec 1597 97 2313
subst 3776 3777 3746 3790 3791
= 2471 121
refl 2449
law 3794
subst 3793 1604 1605 3149 3795
subst 3773 3774 3746 3792 3796
refl 3770
law 3798
subst 3772 2449 3746 3797 3799
+ 1 2471
= 2472 3801
= 2435 1
* 75 3160
* 77 3162
= 3805 1
+ 76 105
+ 99 104
= 3808 1
+ 251 105
+ 254 104
= 3811 325
refl 3810
law 3813
subst 3812 105 253 970 3814
= 3808 974
refl 3807
law 3817
subst 3816 76 251 1418 3818
subst 3809 3810 3745 3815 3819
spec 2346 17 2347
subst 3806 3807 3745 3820 3821
= 2435 78
refl 2448
law 3824
subst 3823 18 3160 3182 3825
subst 3803 3804 3745 3822 3826
refl 2450
law 3828
subst 3802 2448 3745 3827 3829
subst 3744 3770 3747 3800 3830
subst 3744 3747 3616 3769 3831
refl 3741
law 3833
subst 3743 2450 3616 3832 3834
+ 1 2472
= 2473 3836
refl 2451
law 3838
subst 3837 101 1187 1475 3839
subst 3614 3741 3617 3835 3840
subst 3614 3617 3540 3740 3841
refl 2452
law 3843
subst 3613 2451 3540 3842 3844
subst 3534 3541 3217 3612 3845
refl 2467
law 3847
subst 3533 2452 3217 3846 3848
subst 2509 3446 3218 3531 3849
subst 2509 3218 267 3445 3850
subst 2509 267 2510 3211 3851
subst 2509 2510 2468 2522 3852
mp 2469 2500 3853
intro 3854
+ 46 2514
+ 2503 719
= 3856 3857
= 1 2505
subst 3859 81 88 119 2886
+ 2463 2461
refl 3861
law 3862
subst 3858 88 81 3860 3863
mp 2466 3855 3864
mp 2458 2459 3865
intro 3866
mp 2446 2447 3867
intro 3868
mp 2433 119 3869
intro 3870
gen 3871
mp 92 119 3872
intro 3873
dne 3874
mp 2415 119 3875
intro 3876
gen 3877
mp 95 119 3878
intro 3879
dne 3880
intro 3881
mp 117 2404 3882
intro 3883
gen 3884
gen 3885
gen 3886
gen 3887
gen 3888
gen 3889
gen 3890
gen 3891
intro 3892
* 2434 5
= 3894 1
* 1 18
* 5 2434
= 3897 1
* 1 17
+ 3899 55
* 5 97
* 5 17
+ 3901 3902
= 3903 1
+ 61 55
* 97 5
+ 3906 3902
+ 3906 1
= 3907 3908
spec 57 1 119
spec 56 5 3910
refl 3905
law 3912
subst 3909 55 50 3911 3913
+ 1 3902
= 3903 3915
spec 56 17 3910
refl 3900
law 3918
subst 3916 3899 61 3917 3919
subst 3904 3905 68 3914 3920
* 5 1604
+ 3901 50
= 3922 3923
spec 65 1 119
spec 64 17 3925
spec 3924 5 3926
subst 3898 3900 68 3921 3927
* 2434 1
* 1 2434
= 3929 3930
spec 57 18 119
spec 3931 1 3932
subst 3895 3896 68 3928 3933
gen 3934
gen 3935
gen 3936
mp 72 3893 3937
intro 3938
s 1
+ 5 3940
* 17 3941
* 17 3940
+ 60 3943
= 3942 3944
imp 63 3945
all 3946
+ 1 0
* 5 3948
* 5 0
+ 50 3950
= 3949 3951
ind 63
+ 5 0
* 17 3954
= 3955 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 3959 3960
* 17 0
= 1 3962
mul0 5
law 3964
refl 3950
law 3966
subst 3963 3950 0 3965 3967
refl 3958
law 3969
subst 3961 0 3950 3968 3970
= 1 3959
add0 50
law 3973
subst 3972 3958 50 3974 3970
subst 3957 3958 3951 3971 3975
= 3955 61
add0 1
law 3978
refl 3949
law 3980
subst 3977 3948 1 3979 3981
subst 3956 50 3951 3976 3982
mp 3952 3953 3983
+ 17 6
* 97 3985
= 3986 1
* 17 9
s 18
* 97 3989
= 3990 1
+ 59 17
* 97 18
+ 3993 97
= 3994 1
+ 62 17
* 97 17
+ 3997 3906
+ 3998 97
= 3999 1
+ 61 17
+ 60 4001
+ 3906 97
+ 3997 4003
+ 3997 1
= 4004 4005
* 97 6
= 1 4007
mulS 17 1
law 4009
refl 3943
law 4011
subst 4008 3943 4001 4010 4012
refl 4002
law 4014
subst 4006 4001 3943 4013 4015
+ 3998 1
+ 3997 3908
= 4017 4018
* 74 97
+ 4020 5
+ 4021 1
+ 4020 8
= 4022 4023
all 4024
spec 23 60 119
spec 4025 61 4026
spec 4019 17 4027
subst 4000 4002 3944 4016 4028
= 3994 1605
refl 3992
law 4031
subst 4030 59 62 119 4032
subst 3995 3996 3944 4029 4033
mulS 17 8
law 4035
subst 3991 3992 3944 4034 4036
* 97 1
= 3986 4038
addS 5 1
law 4040
refl 3942
law 4042
subst 4039 3941 9 4041 4043
subst 3987 3988 3944 4037 4044
intro 4045
gen 4046
mp 3947 3984 4047
gen 4048
gen 4049
mp 66 3939 4050
intro 4051
* 5 3940
* 3940 5
= 4053 4054
imp 56 4055
all 4056
= 719 42
ind 56
= 3950 1
* 0 5
= 1 4061
spec 43 1 119
refl 42
law 4064
subst 4062 42 0 4063 4065
mul0 1
law 4067
subst 4060 0 42 4066 4068
mp 4058 4059 4069
* 17 6
= 4071 1
+ 50 5
+ 60 17
= 4074 1
+ 55 5
* 6 17
= 1 4077
spec 53 1 119
spec 52 5 4079
refl 4054
law 4081
subst 4078 4054 4076 4080 4082
= 4074 1573
refl 4073
law 4085
subst 4084 50 55 119 4086
subst 4075 4076 4054 4083 4087
mulS 5 1
law 4089
subst 4072 4073 4054 4088 4090
intro 4091
gen 4092
mp 4057 4070 4093
gen 4094
mp 58 4052 4095
intro 4096
* 6 3940
+ 4053 3940
= 4098 4099
imp 52 4100
all 4101
* 3940 0
+ 719 0
= 4103 4104
ind 52
* 6 0
= 4107 1
= 0 1
+ 3950 0
= 1 4110
add0 719
law 4112
refl 4104
law 4114
subst 4111 4104 719 4113 4115
= 1 3950
refl 719
law 4118
subst 4117 719 0 4068 4119
subst 4109 719 4104 4116 4120
mul0 3940
law 4122
subst 4108 0 4104 4121 4123
mp 4105 4106 4124
s 17
* 4126 6
= 4127 1
+ 49 6
* 4126 5
+ 4130 4126
= 4131 1
+ 51 6
+ 60 5
+ 4134 4126
= 4135 1
+ 51 5
s 4137
+ 4134 17
s 4139
= 4140 1
+ 4073 1
s 4142
+ 4074 5
s 4144
= 4145 1
+ 4073 3940
+ 4074 6
+ 1 6
= 4148 4149
= 1 4071
refl 4053
law 4152
subst 4151 4053 4073 4090 4153
refl 4147
law 4155
subst 4150 4073 4053 4154 4156
= 1 4148
addS 4073 1
law 4159
subst 4158 4147 4143 4160 4156
subst 4146 4147 4099 4157 4161
= 4140 3940
+ 4134 1
+ 3960 5
= 4164 4165
+ 3997 5
+ 4167 1
+ 4005 5
= 4168 4169
all 4170
spec 29 50 119
spec 4171 1 4172
spec 4166 5 4173
refl 4138
law 4175
subst 4163 4137 4142 4174 4176
subst 4141 4143 4099 4162 4177
addS 51 5
law 4179
subst 4136 4138 4099 4178 4180
+ 1 4126
= 4131 4182
refl 4129
law 4184
subst 4183 49 51 119 4185
subst 4132 4133 4099 4181 4186
mulS 6 1
law 4188
subst 4128 4129 4099 4187 4189
intro 4190
gen 4191
mp 4102 4125 4192
gen 4193
mp 54 4097 4194
intro 4195
* 5 45
= 4197 1
+ 719 1
+ 3950 5
= 4200 1
spec 3 1 119
= 4200 13
refl 4199
law 4204
subst 4203 719 0 4068 4205
subst 4201 2 1 4202 4206
mulS 1 0
law 4208
subst 4198 4199 1 4207 4209
gen 4210
mp 48 4196 4211
intro 4212
* 0 3940
= 4214 0
imp 43 4215
all 4216
* 0 0
= 4218 0
ind 43
mul0 0
law 4221
mp 4219 4220 4222
* 0 6
= 4224 1
+ 42 0
+ 4061 0
= 4227 1
add0 42
law 4229
subst 4228 42 0 119 4230
mulS 0 1
law 4232
subst 4225 4226 0 4231 4233
intro 4234
gen 4235
mp 4217 4223 4236
mp 44 4213 4237
intro 4238
+ 17 3940
= 4240 3941
imp 4241 37
imp 38 4242
all 4243
= 3954 3948
= 5 1
imp 4245 4246
ind 38
= 17 1
+ 17 0
= 4250 1
subst 4251 3948 1 3979 119
= 1 4250
add0 5
law 4254
refl 3954
law 4256
subst 4253 3954 5 4255 4257
subst 4249 3954 1 4252 4258
intro 4259
mp 4247 4248 4260
s 25
= 4262 9
inj 25 8
law 4264
s 165
= 4266 1
+ 97 6
= 4268 1
subst 4269 3941 9 4041 119
= 1 4268
addS 17 1
law 4272
refl 4240
law 4274
subst 4271 4240 4262 4273 4275
subst 4267 4240 9 4270 4276
mp 4263 4265 4277
mp 36 119 4278
intro 4279
intro 4280
gen 4281
mp 4244 4261 4282
gen 4283
gen 4284
mp 41 4239 4285
intro 4286
+ 97 18
= 4288 1
+ 2434 5
= 4290 1
+ 3160 1
+ 3162 1
+ 17 1604
= 4293 4294
+ 165 1
+ 97 8
= 4296 4297
all 4298
spec 23 5 119
spec 4299 17 4300
spec 4295 1 4301
= 4290 13
refl 19
law 4304
subst 4303 18 3160 3182 4305
subst 4291 4292 31 4302 4306
= 1 4290
+ 2434 1
+ 97 25
= 4309 4310
+ 2470 1
+ 74 8
= 4312 4313
all 4314
spec 23 17 119
spec 4315 5 4316
spec 4311 1 4317
subst 4308 19 20 4318 4305
subst 4289 19 31 4307 4319
gen 4320
gen 4321
gen 4322
mp 35 4287 4323
intro 4324
+ 17 13
+ 165 17
= 1 4327
spec 4315 1 4316
spec 4298 5 4329
refl 26
law 4331
subst 4328 26 4326 4330 4332
= 4288 1604
= 25 1573
spec 15 5 119
spec 4335 1 4336
refl 20
law 4338
subst 4334 8 13 4337 4339
subst 4289 4326 26 4333 4340
subst 4291 20 26 4341 4318
gen 4342
gen 4343
gen 4344
mp 30 4325 4345
intro 4346
+ 18 3940
+ 17 3941
= 4348 4349
imp 21 4350
all 4351
+ 8 0
+ 5 3948
= 4353 4354
ind 21
+ 18 0
= 4357 1
= 18 25
= 1 3954
refl 3948
law 4361
subst 4360 3948 1 3979 4362
refl 8
law 4364
subst 4359 1 3948 4363 4365
add0 8
law 4367
subst 4358 8 4354 4366 4368
mp 4355 4356 4369
+ 2434 6
= 4371 1
s 19
s 4290
= 4374 1
s 20
s 4288
= 4377 1
+ 17 9
+ 97 3989
= 4380 1604
= 1 3985
refl 3941
law 4383
subst 4382 3941 9 4041 4384
refl 4379
law 4386
subst 4381 9 3941 4385 4387
= 1 4380
addS 17 8
law 4390
subst 4389 4379 4376 4391 4387
subst 4378 4379 4349 4388 4392
= 4374 3940
refl 4373
law 4395
subst 4394 19 20 119 4396
subst 4375 4376 4349 4393 4397
addS 18 1
law 4399
subst 4372 4373 4349 4398 4400
intro 4401
gen 4402
mp 4352 4370 4403
gen 4404
gen 4405
mp 24 4347 4406
intro 4407
+ 3940 5
= 3941 4409
imp 14 4410
all 4411
= 3948 2
ind 14
= 3954 1
+ 0 5
= 1 4416
refl 2
law 4418
subst 4417 2 1 4202 4419
subst 4415 1 2 4420 3979
mp 4413 4414 4421
= 3985 1
= 3989 1
s 13
+ 6 17
= 1 4426
spec 11 1 119
spec 10 5 4428
refl 4409
law 4430
subst 4427 4409 4425 4429 4431
= 3989 3940
refl 9
law 4434
subst 4433 8 13 119 4435
subst 4424 4425 4409 4432 4436
subst 4423 9 4409 4437 4041
intro 4438
gen 4439
mp 4412 4422 4440
gen 4441
mp 16 4408 4442
intro 4443
+ 6 3940
s 3941
= 4445 4446
imp 10 4447
all 4448
+ 3940 0
s 3948
= 4450 4451
ind 10
+ 6 0
= 4454 1
= 6 3940
refl 3940
law 4457
subst 4456 1 3948 4363 4458
add0 3940
law 4460
subst 4455 3940 4451 4459 4461
mp 4452 4453 4462
+ 4126 6
= 4464 1
s 7
+ 4126 5
s 4467
= 4468 1
s 9
s 3989
= 4471 3940
refl 4470
law 4473
subst 4472 9 3941 4385 4474
= 4468 3940
refl 4466
law 4477
subst 4476 7 9 119 4478
subst 4469 4470 4446 4475 4479
addS 6 1
law 4481
subst 4465 4466 4446 4480 4482
intro 4483
gen 4484
mp 4449 4463 4485
gen 4486
mp 12 4444 4487
intro 4488
+ 0 3940
= 4490 3940
imp 3 4491
all 4492
+ 0 0
= 4494 0
ind 3
add0 0
law 4497
mp 4495 4496 4498
+ 0 6
= 4500 1
s 2
s 4416
= 4503 3940
refl 4502
law 4505
subst 4504 2 1 119 4506
addS 0 1
law 4508
subst 4501 4502 3940 4507 4509
intro 4510
gen 4511
mp 4493 4499 4512
mp 4 4489 4513"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + ((n5 + ((n1 * n6) + (n0 * n7))) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((n4 + ((n0 * n6) + (n1 * n7))) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + ((n5 + ((n1 * n6) + (n0 * n7))) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((n4 + ((n0 * n6) + (n1 * n7))) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + ((n5 + ((n1 * n6) + (n0 * n7))) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((n4 + ((n0 * n6) + (n1 * n7))) + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + ((n5 + ((n1 * n6) + (n0 * n7))) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((n4 + ((n0 * n6) + (n1 * n7))) + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
