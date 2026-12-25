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
v n4
v n2
+ 1 2
v n6
v n1
* 4 5
v n7
v n0
* 7 8
+ 6 9
+ 3 10
+ 0 11
v n5
+ 13 0
* 7 5
* 4 8
+ 15 16
+ 14 17
+ 2 18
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
+ 13 29
+ 28 17
+ 1 31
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
v n5
v n6
* 74 5
v n7
* 76 1
+ 75 77
+ 0 78
+ 73 79
v n4
* 76 5
* 74 1
+ 82 83
+ 0 84
+ 81 85
= 80 86
bot
imp 87 88
all 89
imp 90 88
imp 91 88
all 92
imp 93 88
v n3
+ 81 17
+ 96 78
+ 95 97
+ 73 95
+ 99 84
+ 17 100
= 98 101
imp 102 88
all 103
imp 104 88
imp 105 88
all 106
imp 107 88
imp 94 108
imp 108 94
hyp
v n8
* 112 1
+ 82 113
+ 0 114
+ 74 115
* 112 5
+ 117 77
+ 0 118
+ 73 119
= 116 120
imp 121 88
all 122
imp 123 88
imp 124 88
all 125
imp 126 88
v n9
* 128 1
+ 117 129
+ 0 130
+ 76 131
* 128 5
+ 133 113
+ 0 134
+ 74 135
= 132 136
imp 137 88
all 138
imp 139 88
imp 140 88
all 141
imp 142 88
spec 141 1 111
+ 83 82
+ 0 145
+ 73 146
+ 77 75
+ 0 148
+ 81 149
= 147 150
spec 122 5 111
* 98 0
* 101 45
+ 153 154
* 101 0
* 98 45
+ 156 157
= 155 158
+ 147 158
+ 150 158
= 160 161
* 112 17
+ 82 163
+ 0 164
+ 74 165
+ 166 1
* 76 17
+ 117 168
+ 0 169
+ 73 170
+ 171 1
= 167 172
= 166 171
imp 173 174
* 128 95
+ 163 176
+ 0 177
+ 76 178
+ 179 1
= 180 8
= 179 5
imp 181 182
all 183
spec 40 147 111
spec 184 150 185
spec 175 158 186
mp 162 187 111
intro 188
+ 74 81
+ 163 82
+ 190 191
+ 95 192
* 193 0
+ 168 117
+ 99 195
+ 81 196
* 197 45
+ 194 198
+ 166 199
= 200 1
+ 150 155
+ 171 199
= 172 203
* 197 0
* 193 45
+ 205 206
= 1 207
refl 155
law 209
subst 208 155 158 111 210
refl 161
law 212
subst 204 158 155 211 213
* 1 74
* 1 76
* 5 74
* 5 76
+ 81 73
+ 95 219
+ 17 220
+ 218 221
+ 217 222
+ 216 223
+ 215 224
+ 171 207
= 1 226
= 226 1
+ 217 81
+ 216 229
+ 95 73
+ 17 231
+ 218 232
+ 215 233
+ 230 234
* 5 112
* 17 76
+ 237 73
+ 236 238
* 17 112
+ 81 74
+ 95 241
+ 240 242
+ 218 243
+ 239 244
= 245 1
+ 215 223
+ 216 247
+ 218 1
+ 236 249
+ 236 1
+ 218 251
= 250 252
* 17 128
+ 254 8
+ 254 1
+ 5 256
= 255 257
all 258
spec 34 216 111
spec 259 215 260
spec 253 223 261
+ 229 234
+ 216 263
+ 238 244
+ 236 265
= 266 251
= 265 1
+ 215 222
+ 217 269
+ 237 249
+ 237 1
+ 218 272
= 271 273
* 95 112
+ 275 8
+ 275 1
+ 5 277
= 276 278
all 279
spec 34 217 111
spec 280 215 281
spec 274 222 282
+ 81 234
+ 217 284
+ 73 244
+ 237 286
= 287 272
= 286 1
+ 81 233
+ 215 290
+ 73 243
+ 218 292
= 293 249
= 292 1
+ 81 232
+ 218 296
+ 73 242
+ 240 298
+ 240 1
= 299 300
= 298 1
+ 81 231
+ 17 303
+ 73 241
+ 95 305
+ 95 1
= 306 307
+ 81 1
+ 73 309
+ 73 1
+ 81 311
= 310 312
+ 74 8
+ 74 1
+ 5 315
= 314 316
all 317
spec 34 81 111
spec 318 95 319
spec 313 73 320
refl 304
law 322
subst 308 303 220 321 323
+ 73 307
+ 95 311
= 325 326
spec 318 17 319
spec 327 231 328
subst 302 304 221 324 329
refl 297
law 331
subst 301 296 221 330 332
+ 73 300
+ 240 311
= 334 335
spec 318 218 319
spec 336 232 337
subst 295 297 222 333 338
refl 291
law 340
subst 294 290 222 339 341
+ 73 249
+ 218 311
= 343 344
spec 318 215 319
spec 345 233 346
subst 289 291 269 342 347
refl 285
law 349
subst 288 284 269 348 350
+ 238 1
+ 237 311
= 352 353
+ 275 5
+ 355 1
= 356 276
all 357
spec 23 217 111
spec 358 81 359
spec 354 234 360
subst 268 285 270 351 361
subst 268 270 247 283 362
refl 264
law 364
subst 267 263 247 363 365
+ 239 1
+ 236 352
= 367 368
+ 254 5
+ 370 1
= 371 255
all 372
spec 23 216 111
spec 373 229 374
spec 369 234 375
subst 246 264 248 366 376
subst 246 248 225 262 377
+ 230 155
+ 239 207
= 380 367
= 207 1
+ 0 234
spec 3 234 111
+ 0 154
+ 0 206
= 386 2
= 206 1
* 234 45
* 244 45
= 390 1
* 215 45
* 233 45
+ 392 393
* 218 45
* 243 45
+ 395 396
= 397 1
+ 215 393
+ 218 396
= 400 249
= 396 1
* 232 45
+ 395 403
* 240 45
* 242 45
+ 405 406
= 407 1
+ 218 403
+ 240 406
= 410 300
= 406 1
* 17 45
* 231 45
+ 413 414
* 95 45
* 241 45
+ 416 417
= 418 1
+ 17 414
+ 95 417
= 421 307
= 417 1
* 73 45
+ 416 424
* 81 45
* 74 45
+ 426 427
= 428 1
+ 95 424
+ 81 427
= 431 309
spec 47 73 111
refl 430
law 434
subst 432 424 73 433 435
+ 1 427
= 428 437
spec 47 95 111
refl 425
law 440
subst 438 416 95 439 441
subst 429 430 231 436 442
* 241 1
* 81 1
+ 445 83
= 444 446
+ 73 5
* 448 1
* 73 1
+ 450 50
= 449 451
all 452
spec 71 95 111
spec 453 73 454
spec 447 45 455
subst 423 425 231 443 456
refl 420
law 458
subst 422 414 231 457 459
+ 1 417
= 418 461
spec 47 17 111
refl 415
law 464
subst 462 413 17 463 465
subst 419 420 232 460 466
* 242 1
* 95 1
+ 469 444
= 468 470
+ 81 5
* 472 1
+ 445 50
= 473 474
all 475
spec 71 17 111
spec 476 231 477
spec 471 45 478
subst 412 415 232 467 479
refl 409
law 481
subst 411 403 232 480 482
+ 1 406
= 407 484
spec 47 218 111
refl 404
law 487
subst 485 395 218 486 488
subst 408 409 233 483 489
* 243 1
* 240 1
+ 492 468
= 491 493
* 95 128
+ 495 5
* 496 1
* 495 1
+ 498 50
= 497 499
all 500
spec 71 218 111
spec 501 232 502
spec 494 45 503
subst 402 404 233 490 504
refl 399
law 506
subst 401 393 233 505 507
+ 1 396
= 397 509
spec 47 215 111
refl 394
law 512
subst 510 392 215 511 513
subst 398 399 234 508 514
* 244 1
* 218 1
+ 517 491
= 516 518
+ 240 5
* 520 1
+ 492 50
= 521 522
all 523
spec 71 215 111
spec 524 233 525
spec 519 45 526
subst 391 394 234 515 527
= 206 46
= 193 1
+ 218 231
+ 215 531
+ 17 532
+ 240 241
+ 218 534
+ 95 535
= 536 1
+ 17 531
+ 215 538
+ 95 534
+ 218 540
= 541 249
+ 95 300
+ 240 307
= 543 544
+ 81 8
+ 5 309
= 546 547
all 548
spec 34 17 111
spec 549 218 550
spec 545 231 551
refl 539
law 553
subst 542 538 233 552 554
+ 95 249
+ 218 307
= 556 557
spec 549 215 550
spec 558 531 559
subst 537 539 234 555 560
= 193 307
= 192 1
+ 215 218
+ 231 564
+ 218 240
+ 241 566
= 567 1
+ 218 73
+ 215 569
+ 95 570
+ 240 74
+ 218 572
+ 81 573
= 574 1
+ 95 569
+ 215 576
+ 81 572
+ 218 578
= 579 249
+ 81 300
+ 240 309
= 581 582
+ 73 8
+ 5 311
= 584 585
all 586
spec 34 95 111
spec 587 218 588
spec 583 73 589
refl 577
law 591
subst 580 576 531 590 592
+ 81 249
+ 218 309
= 594 595
spec 587 215 588
spec 596 569 597
subst 575 577 532 593 598
+ 73 564
+ 95 600
+ 74 566
+ 81 602
= 603 309
= 602 1
+ 73 218
+ 215 606
+ 74 240
+ 218 608
= 609 249
+ 1 74
= 315 611
spec 15 73 111
spec 612 218 613
refl 607
law 615
subst 610 606 569 614 616
+ 74 249
+ 218 315
= 618 619
+ 76 8
+ 76 1
+ 5 622
= 621 623
all 624
spec 34 73 111
spec 625 215 626
spec 620 218 627
subst 605 607 570 617 628
refl 601
law 630
subst 604 600 570 629 631
+ 241 1
+ 81 315
= 633 634
+ 448 1
= 636 584
all 637
spec 23 95 111
spec 638 73 639
spec 635 564 640
subst 568 601 571 632 641
subst 568 571 532 599 642
+ 231 84
+ 241 191
= 645 633
= 191 1
+ 218 215
+ 1 240
= 300 649
spec 15 218 111
spec 650 215 651
+ 218 83
+ 240 82
= 654 300
= 77 216
spec 57 74 111
spec 656 1 657
refl 653
law 659
subst 655 83 215 658 660
+ 1 82
= 191 662
* 1 112
= 113 664
spec 57 76 111
spec 665 5 666
refl 84
law 668
subst 663 82 218 667 669
subst 647 653 648 661 670
subst 647 648 564 652 671
refl 644
law 673
subst 646 84 564 672 674
+ 1 191
= 192 676
spec 612 95 613
refl 100
law 679
subst 677 99 231 678 680
subst 563 644 565 675 681
subst 563 565 532 643 682
refl 101
law 684
subst 562 100 532 683 685
subst 530 533 234 561 686
refl 154
law 688
subst 529 101 234 687 689
subst 388 389 234 528 690
refl 385
law 692
subst 387 154 234 691 693
+ 1 206
= 207 695
= 205 1
+ 95 81
+ 17 698
+ 217 699
+ 216 700
* 701 0
mul0 701
law 703
* 1 0
= 205 705
= 197 1
+ 17 81
+ 217 708
+ 216 709
+ 95 710
+ 237 231
+ 236 712
+ 81 713
= 714 1
+ 95 709
+ 216 716
+ 81 712
+ 236 718
= 719 251
= 718 1
+ 95 708
+ 217 722
+ 237 303
= 724 272
+ 81 307
+ 95 309
= 726 727
spec 587 17 588
spec 728 81 729
refl 723
law 731
subst 725 722 699 730 732
+ 81 272
+ 237 309
= 734 735
spec 587 217 588
spec 736 708 737
subst 721 723 700 733 738
refl 717
law 740
subst 720 716 700 739 741
+ 81 251
+ 236 309
= 743 744
spec 587 216 588
spec 745 709 746
subst 715 717 701 742 747
= 197 309
= 196 1
+ 216 217
+ 708 751
+ 236 237
+ 231 753
= 754 1
+ 17 230
+ 95 239
= 757 1
+ 17 229
+ 216 759
+ 95 238
+ 236 761
= 762 251
+ 95 272
+ 237 307
= 764 765
spec 549 217 550
spec 766 81 767
refl 760
law 769
subst 763 759 709 768 770
+ 95 251
+ 236 307
= 772 773
spec 549 216 550
spec 774 229 775
subst 758 760 710 771 776
+ 81 751
+ 17 778
+ 73 753
+ 95 780
= 781 307
= 780 1
+ 81 217
+ 216 784
+ 73 237
+ 236 786
= 787 251
+ 1 73
= 311 789
spec 15 81 111
spec 790 217 791
refl 785
law 793
subst 788 784 229 792 794
+ 73 251
+ 236 311
= 796 797
spec 318 216 319
spec 798 217 799
subst 783 785 230 795 800
refl 779
law 802
subst 782 778 230 801 803
+ 231 1
= 805 326
+ 472 1
= 807 546
all 808
spec 23 17 111
spec 809 81 810
spec 806 751 811
subst 755 779 756 804 812
subst 755 756 710 777 813
+ 708 78
+ 231 195
= 816 805
= 195 1
+ 217 216
+ 1 237
= 272 820
spec 15 217 111
spec 821 216 822
+ 217 77
+ 237 117
= 825 272
spec 665 1 666
refl 824
law 828
subst 826 77 216 827 829
+ 1 117
= 195 831
spec 656 5 657
refl 78
law 834
subst 832 75 217 833 835
subst 818 824 819 830 836
subst 818 819 751 823 837
refl 815
law 839
subst 817 78 751 838 840
+ 1 195
= 196 842
spec 790 17 791
refl 97
law 845
subst 843 96 708 844 846
subst 750 815 752 841 847
subst 750 752 710 814 848
refl 98
law 850
subst 749 97 710 849 851
subst 707 711 701 748 852
refl 153
law 854
subst 706 98 701 853 855
subst 697 702 0 704 856
subst 696 153 0 857 210
subst 382 385 383 694 858
subst 382 383 234 384 859
refl 379
law 861
subst 381 155 234 860 862
+ 1 207
= 226 864
= 171 1
= 171 311
= 170 1
+ 0 751
spec 3 751 111
= 170 2
= 169 1
+ 216 75
+ 236 168
= 874 251
refl 873
law 876
subst 875 75 217 833 877
+ 1 168
= 169 879
refl 148
law 881
subst 880 77 216 827 882
subst 872 873 751 878 883
refl 149
law 885
subst 871 148 751 884 886
subst 868 869 751 870 887
refl 150
law 889
subst 867 149 751 888 890
subst 866 778 230 801 891
refl 202
law 893
subst 865 150 230 892 894
subst 228 379 235 863 895
subst 228 235 225 378 896
subst 227 202 225 897 894
+ 570 701
+ 237 220
+ 236 900
+ 573 901
= 902 1
+ 569 701
+ 215 904
+ 572 901
+ 218 906
= 907 249
= 906 1
+ 217 221
+ 216 910
+ 218 911
+ 73 74
+ 81 913
+ 95 914
+ 237 915
+ 236 916
+ 240 917
= 918 1
+ 218 910
+ 216 920
+ 240 916
+ 236 922
= 923 251
+ 240 272
+ 237 300
= 925 926
+ 495 8
+ 495 1
+ 5 929
= 928 930
all 931
spec 34 218 111
spec 932 217 933
spec 927 221 934
refl 921
law 936
subst 924 920 223 935 937
+ 240 251
+ 236 300
= 939 940
spec 932 216 933
spec 941 910 942
subst 919 921 224 938 943
+ 73 701
+ 218 945
+ 74 901
+ 240 947
= 948 300
= 947 1
+ 73 700
+ 216 951
+ 74 900
+ 236 953
= 954 251
= 953 1
+ 73 699
+ 217 957
+ 74 220
+ 237 959
= 960 272
= 959 1
+ 73 698
+ 17 963
+ 74 219
+ 95 965
= 966 307
= 965 1
+ 73 81
+ 95 969
+ 74 73
+ 81 971
= 972 309
spec 612 81 613
refl 970
law 975
subst 973 969 219 974 976
+ 74 309
= 978 634
spec 625 95 626
spec 979 81 980
subst 968 970 220 977 981
refl 964
law 983
subst 967 963 220 982 984
+ 74 307
+ 95 315
= 986 987
spec 625 17 626
spec 988 698 989
subst 962 964 221 985 990
refl 958
law 992
subst 961 957 221 991 993
+ 74 272
+ 237 315
= 995 996
spec 625 217 626
spec 997 699 998
subst 956 958 910 994 999
refl 952
law 1001
subst 955 951 910 1000 1002
+ 74 251
+ 236 315
= 1004 1005
spec 625 216 626
spec 1006 700 1007
subst 950 952 911 1003 1008
refl 946
law 1010
subst 949 945 911 1009 1011
+ 572 1
+ 240 315
= 1013 1014
+ 496 1
= 1016 928
all 1017
spec 23 218 111
spec 1018 73 1019
spec 1015 701 1020
subst 909 946 912 1012 1021
subst 909 912 224 944 1022
refl 905
law 1024
subst 908 904 224 1023 1025
+ 573 1
+ 218 1013
= 1027 1028
+ 520 1
+ 240 8
= 1030 1031
all 1032
spec 23 215 111
spec 1033 569 1034
spec 1029 701 1035
subst 903 905 225 1026 1036
+ 570 158
+ 573 199
= 1039 1027
= 199 1
+ 0 701
spec 3 701 111
+ 0 157
+ 0 198
= 1045 2
= 198 1
* 701 45
* 901 45
= 1049 1
* 216 45
* 700 45
+ 1051 1052
* 236 45
* 900 45
+ 1054 1055
= 1056 1
+ 216 1052
+ 236 1055
= 1059 251
= 1055 1
* 217 45
* 699 45
+ 1062 1063
* 237 45
* 220 45
+ 1065 1066
= 1067 1
+ 217 1063
+ 237 1066
= 1070 272
= 1066 1
* 698 45
+ 413 1073
* 219 45
+ 416 1075
= 1076 1
+ 17 1073
+ 95 1075
= 1079 307
= 1075 1
+ 416 426
+ 426 424
= 1083 1
+ 95 426
+ 81 424
= 1086 309
spec 47 81 111
refl 1085
law 1089
subst 1087 426 81 1088 1090
+ 1 424
= 1083 1092
refl 1082
law 1094
subst 1093 416 95 439 1095
subst 1084 1085 698 1091 1096
* 219 1
+ 445 450
= 1098 1099
spec 453 81 454
spec 1100 45 1101
subst 1081 1082 698 1097 1102
refl 1078
law 1104
subst 1080 1073 698 1103 1105
+ 1 1075
= 1076 1107
refl 1074
law 1109
subst 1108 413 17 463 1110
subst 1077 1078 699 1106 1111
* 220 1
+ 469 1098
= 1113 1114
spec 476 698 477
spec 1115 45 1116
subst 1072 1074 699 1112 1117
refl 1069
law 1119
subst 1071 1063 699 1118 1120
+ 1 1066
= 1067 1122
spec 47 217 111
refl 1064
law 1125
subst 1123 1062 217 1124 1126
subst 1068 1069 700 1121 1127
* 900 1
* 237 1
+ 1130 1113
= 1129 1131
* 355 1
* 275 1
+ 1134 50
= 1133 1135
all 1136
spec 71 217 111
spec 1137 699 1138
spec 1132 45 1139
subst 1061 1064 700 1128 1140
refl 1058
law 1142
subst 1060 1052 700 1141 1143
+ 1 1055
= 1056 1145
spec 47 216 111
refl 1053
law 1148
subst 1146 1051 216 1147 1149
subst 1057 1058 701 1144 1150
* 901 1
* 236 1
+ 1153 1129
= 1152 1154
* 370 1
* 254 1
+ 1157 50
= 1156 1158
all 1159
spec 71 216 111
spec 1160 700 1161
spec 1155 45 1162
subst 1050 1053 701 1151 1163
= 198 46
refl 157
law 1166
subst 1165 98 701 853 1167
subst 1047 1048 701 1164 1168
refl 1044
law 1170
subst 1046 157 701 1169 1171
+ 1 198
= 199 1173
= 194 1
* 234 0
mul0 234
law 1177
= 194 705
refl 156
law 1180
subst 1179 101 234 687 1181
subst 1175 1176 0 1178 1182
refl 158
law 1184
subst 1174 156 0 1183 1185
subst 1041 1044 1042 1172 1186
subst 1041 1042 701 1043 1187
refl 1038
law 1189
subst 1040 158 701 1188 1190
+ 1 199
= 200 1192
= 166 1
= 166 315
= 165 1
+ 0 564
spec 3 564 111
= 165 2
= 164 1
+ 215 82
+ 218 163
= 1202 249
refl 1201
law 1204
subst 1203 82 218 667 1205
+ 1 163
= 164 1207
refl 145
law 1209
subst 1208 83 215 658 1210
subst 1200 1201 564 1206 1211
refl 146
law 1213
subst 1199 145 564 1212 1214
subst 1196 1197 564 1198 1215
refl 147
law 1217
subst 1195 146 564 1216 1218
subst 1194 600 570 629 1219
refl 160
law 1221
subst 1193 147 570 1220 1222
subst 201 1038 899 1191 1223
subst 201 899 225 1037 1224
subst 201 225 202 898 1225
subst 201 202 161 214 1226
mp 162 189 1227
intro 1228
+ 705 206
+ 194 46
= 1230 1231
= 1 197
subst 1233 98 101 111 851
+ 156 154
refl 1235
law 1236
subst 1232 101 98 1234 1237
mp 159 1229 1238
mp 151 152 1239
intro 1240
mp 124 144 1241
intro 1242
mp 143 111 1243
intro 1244
gen 1245
mp 104 111 1246
intro 1247
dne 1248
mp 127 111 1249
intro 1250
gen 1251
mp 107 111 1252
intro 1253
dne 1254
intro 1255
mp 110 111 1256
+ 99 114
+ 81 1258
+ 190 118
+ 95 1260
= 1259 1261
imp 1262 88
all 1263
imp 1264 88
imp 1265 88
all 1266
imp 1267 88
+ 190 130
+ 73 1269
+ 76 73
+ 1271 134
+ 81 1272
= 1270 1273
imp 1274 88
all 1275
imp 1276 88
imp 1277 88
all 1278
imp 1279 88
spec 1278 1 111
+ 96 145
+ 95 1282
+ 99 148
+ 17 1284
= 1283 1285
spec 1263 5 111
* 80 0
* 86 45
+ 1288 1289
* 86 0
* 80 45
+ 1291 1292
= 1290 1293
+ 1283 1293
+ 1285 1293
= 1295 1296
+ 99 164
+ 81 1298
+ 1299 1
+ 190 169
+ 95 1301
+ 1302 1
= 1300 1303
= 1299 1302
imp 1304 1305
+ 190 177
+ 73 1307
+ 1308 1
= 1309 8
= 1308 5
imp 1310 1311
all 1312
spec 40 1283 111
spec 1313 1285 1314
spec 1306 1293 1315
mp 1297 1316 111
intro 1317
+ 0 191
+ 73 1319
* 1320 0
+ 0 195
+ 74 1322
* 1323 45
+ 1321 1324
+ 1299 1325
= 1326 1
+ 1285 1290
+ 1302 1325
= 1303 1329
* 1323 0
* 1320 45
+ 1331 1332
= 1 1333
refl 1290
law 1335
subst 1334 1290 1293 111 1336
refl 1296
law 1338
subst 1330 1293 1290 1337 1339
+ 1302 1333
= 1 1341
= 1341 1
+ 217 232
+ 216 1344
+ 218 81
+ 215 1346
+ 1345 1347
+ 237 242
+ 236 1349
+ 240 73
+ 218 1351
+ 1350 1352
= 1353 1
+ 1344 1347
+ 216 1355
+ 1349 1352
+ 236 1357
= 1358 251
= 1357 1
+ 232 1347
+ 217 1361
+ 242 1352
+ 237 1363
= 1364 272
= 1363 1
+ 218 220
+ 215 1367
+ 17 1368
+ 240 914
+ 218 1370
+ 95 1371
= 1372 1
+ 17 1367
+ 215 1374
+ 95 1370
+ 218 1376
= 1377 249
spec 545 220 551
refl 1375
law 1380
subst 1378 1374 222 1379 1381
spec 558 1367 559
subst 1373 1375 269 1382 1383
+ 231 1347
+ 17 1385
+ 241 1352
+ 95 1387
= 1388 307
= 1387 1
+ 218 219
+ 215 1391
+ 95 1392
+ 240 913
+ 218 1394
+ 81 1395
= 1396 1
+ 95 1391
+ 215 1398
+ 81 1394
+ 218 1400
= 1401 249
spec 583 219 589
refl 1399
law 1404
subst 1402 1398 1367 1403 1405
spec 596 1391 597
subst 1397 1399 1368 1406 1407
+ 73 1347
+ 95 1409
+ 74 1352
+ 81 1411
= 1412 309
= 1411 1
+ 73 1346
+ 215 1415
+ 74 1351
+ 218 1417
= 1418 249
= 1417 1
+ 218 969
+ 240 971
= 1422 300
refl 1421
law 1424
subst 1423 969 219 974 1425
+ 74 300
= 1427 1014
spec 625 218 626
spec 1428 81 1429
subst 1420 1421 1391 1426 1430
refl 1416
law 1432
subst 1419 1415 1391 1431 1433
spec 620 1346 627
subst 1414 1416 1392 1434 1435
refl 1410
law 1437
subst 1413 1409 1392 1436 1438
spec 635 1347 640
subst 1390 1410 1393 1439 1440
subst 1390 1393 1368 1408 1441
refl 1386
law 1443
subst 1389 1385 1368 1442 1444
+ 242 1
+ 95 633
= 1446 1447
spec 809 231 810
spec 1448 1347 1449
subst 1366 1386 1369 1445 1450
subst 1366 1369 269 1384 1451
refl 1362
law 1453
subst 1365 1361 269 1452 1454
+ 1349 1
+ 237 1446
= 1456 1457
spec 358 232 359
spec 1458 1347 1459
subst 1360 1362 270 1455 1460
subst 1360 270 247 283 1461
refl 1356
law 1463
subst 1359 1355 247 1462 1464
+ 1350 1
+ 236 1456
= 1466 1467
spec 373 1344 374
spec 1468 1347 1469
subst 1354 1356 248 1465 1470
subst 1354 248 225 262 1471
+ 1345 1290
+ 1350 1333
= 1474 1466
= 1333 1
+ 0 1347
spec 3 1347 111
+ 0 1289
+ 0 1332
= 1480 2
= 1332 1
* 1347 45
* 1352 45
= 1484 1
* 1346 45
+ 392 1486
* 1351 45
+ 395 1488
= 1489 1
+ 215 1486
+ 218 1488
= 1492 249
= 1488 1
+ 395 426
+ 405 424
= 1496 1
+ 218 426
+ 240 424
= 1499 300
refl 1498
law 1501
subst 1500 426 81 1088 1502
= 1496 1092
refl 1495
law 1505
subst 1504 395 218 486 1506
subst 1497 1498 1346 1503 1507
* 1351 1
+ 492 450
= 1509 1510
spec 501 81 502
spec 1511 45 1512
subst 1494 1495 1346 1508 1513
refl 1491
law 1515
subst 1493 1486 1346 1514 1516
+ 1 1488
= 1489 1518
refl 1487
law 1520
subst 1519 392 215 511 1521
subst 1490 1491 1347 1517 1522
* 1352 1
+ 517 1509
= 1524 1525
spec 524 1346 525
spec 1526 45 1527
subst 1485 1487 1347 1523 1528
= 1332 46
= 1320 1
+ 81 564
+ 73 566
= 1533 1
+ 81 218
+ 215 1535
+ 73 240
+ 218 1537
= 1538 249
spec 790 218 791
refl 1536
law 1541
subst 1539 1535 1346 1540 1542
spec 345 218 346
subst 1534 1536 1347 1543 1544
= 1320 311
= 1319 1
= 1319 2
refl 85
law 1549
subst 1548 84 564 672 1550
subst 1547 1197 564 1198 1551
refl 86
law 1553
subst 1546 85 564 1552 1554
subst 1531 1532 1347 1545 1555
refl 1289
law 1557
subst 1530 86 1347 1556 1558
subst 1482 1483 1347 1529 1559
refl 1479
law 1561
subst 1481 1289 1347 1560 1562
+ 1 1332
= 1333 1564
= 1331 1
+ 217 73
+ 216 1567
* 1568 0
mul0 1568
law 1570
= 1331 705
= 1323 1
+ 73 751
+ 74 753
= 1575 1
+ 73 217
+ 216 1577
+ 74 237
+ 236 1579
= 1580 251
spec 612 217 613
refl 1578
law 1583
subst 1581 1577 1567 1582 1584
spec 1006 217 1007
subst 1576 1578 1568 1585 1586
= 1323 315
= 1322 1
= 1322 2
refl 79
law 1591
subst 1590 78 751 838 1592
subst 1589 869 751 870 1593
refl 80
law 1595
subst 1588 79 751 1594 1596
subst 1573 1574 1568 1587 1597
refl 1288
law 1599
subst 1572 80 1568 1598 1600
subst 1566 1569 0 1571 1601
subst 1565 1288 0 1602 1336
subst 1476 1479 1477 1563 1603
subst 1476 1477 1347 1478 1604
refl 1473
law 1606
subst 1475 1290 1347 1605 1607
+ 1 1333
= 1341 1609
= 1302 1
+ 217 231
+ 216 1612
+ 17 1613
+ 237 241
+ 236 1615
+ 95 1616
= 1617 1
+ 17 1612
+ 216 1619
+ 95 1615
+ 236 1621
= 1622 251
spec 766 231 767
refl 1620
law 1625
subst 1623 1619 1344 1624 1626
spec 774 1612 775
subst 1618 1620 1345 1627 1628
= 1302 307
= 1301 1
+ 231 751
+ 241 753
= 1633 1
+ 95 1568
+ 237 74
+ 236 1636
+ 81 1637
= 1638 1
+ 95 1567
+ 216 1640
+ 81 1636
+ 236 1642
= 1643 251
spec 736 73 737
refl 1641
law 1646
subst 1644 1640 1612 1645 1647
spec 745 1567 746
subst 1639 1641 1613 1648 1649
+ 95 1574
+ 81 1575
= 1652 309
refl 1651
law 1654
subst 1653 1574 1568 1587 1655
spec 635 751 640
subst 1634 1651 1635 1656 1657
subst 1634 1635 1613 1650 1658
+ 231 148
+ 241 169
= 1661 633
refl 1660
law 1663
subst 1662 148 751 884 1664
+ 1 169
= 1301 1666
refl 1284
law 1668
subst 1667 99 231 678 1669
subst 1631 1660 1632 1665 1670
subst 1631 1632 1613 1659 1671
refl 1285
law 1673
subst 1630 1284 1613 1672 1674
subst 1611 1614 1345 1629 1675
refl 1328
law 1677
subst 1610 1285 1345 1676 1678
subst 1343 1473 1348 1608 1679
subst 1343 1348 225 1472 1680
subst 1342 1328 225 1681 1678
+ 218 699
+ 215 1683
+ 1684 1568
+ 240 220
+ 218 1686
+ 1687 1637
= 1688 1
+ 1683 1568
+ 215 1690
+ 1686 1637
+ 218 1692
= 1693 249
= 1692 1
+ 699 1568
+ 218 1696
+ 220 1637
+ 240 1698
= 1699 300
= 1698 1
+ 217 220
+ 216 1702
+ 17 1703
+ 237 914
+ 236 1705
+ 95 1706
= 1707 1
+ 17 1702
+ 216 1709
+ 95 1705
+ 236 1711
= 1712 251
spec 766 220 767
refl 1710
law 1715
subst 1713 1709 910 1714 1716
spec 774 1702 775
subst 1708 1710 911 1717 1718
+ 698 1568
+ 17 1720
+ 219 1637
+ 95 1722
= 1723 307
= 1722 1
+ 217 219
+ 216 1726
+ 95 1727
+ 237 913
+ 236 1729
+ 81 1730
= 1731 1
+ 95 1726
+ 216 1733
+ 81 1729
+ 236 1735
= 1736 251
spec 736 219 737
refl 1734
law 1739
subst 1737 1733 1702 1738 1740
spec 745 1726 746
subst 1732 1734 1703 1741 1742
+ 81 1568
+ 95 1744
+ 73 1637
+ 81 1746
= 1747 309
= 1746 1
+ 81 1567
+ 216 1750
+ 73 1636
+ 236 1752
= 1753 251
+ 73 272
= 1755 353
spec 318 217 319
spec 1756 73 1757
refl 1751
law 1759
subst 1754 1750 1726 1758 1760
spec 798 1567 799
subst 1749 1751 1727 1761 1762
refl 1745
law 1764
subst 1748 1744 1727 1763 1765
+ 219 1
= 1767 312
spec 638 81 639
spec 1768 1568 1769
subst 1725 1745 1728 1766 1770
subst 1725 1728 1703 1743 1771
refl 1721
law 1773
subst 1724 1720 1703 1772 1774
+ 220 1
+ 95 1767
= 1776 1777
spec 809 698 810
spec 1778 1568 1779
subst 1701 1721 1704 1775 1780
subst 1701 1704 911 1719 1781
refl 1697
law 1783
subst 1700 1696 911 1782 1784
+ 1686 1
+ 240 1776
= 1786 1787
spec 1018 699 1019
spec 1788 1568 1789
subst 1695 1697 912 1785 1790
subst 1695 912 224 944 1791
refl 1691
law 1793
subst 1694 1690 224 1792 1794
+ 1687 1
+ 218 1786
= 1796 1797
spec 1033 1683 1034
spec 1798 1568 1799
subst 1689 1691 225 1795 1800
+ 1684 1293
+ 1687 1325
= 1803 1796
= 1325 1
+ 0 1568
spec 3 1568 111
+ 0 1292
+ 0 1324
= 1809 2
= 1324 1
* 1568 45
* 1637 45
= 1813 1
* 1567 45
+ 1051 1815
* 1636 45
+ 1054 1817
= 1818 1
+ 216 1815
+ 236 1817
= 1821 251
= 1817 1
+ 1062 424
+ 1065 427
= 1825 1
+ 217 424
+ 237 427
= 1828 272
refl 1827
law 1830
subst 1829 424 73 433 1831
= 1825 437
refl 1824
law 1834
subst 1833 1062 217 1124 1835
subst 1826 1827 1567 1832 1836
* 1636 1
+ 1130 83
= 1838 1839
spec 1137 73 1138
spec 1840 45 1841
subst 1823 1824 1567 1837 1842
refl 1820
law 1844
subst 1822 1815 1567 1843 1845
+ 1 1817
= 1818 1847
refl 1816
law 1849
subst 1848 1051 216 1147 1850
subst 1819 1820 1568 1846 1851
* 1637 1
+ 1153 1838
= 1853 1854
spec 1160 1567 1161
spec 1855 45 1856
subst 1814 1816 1568 1852 1857
= 1324 46
refl 1292
law 1860
subst 1859 80 1568 1598 1861
subst 1811 1812 1568 1858 1862
refl 1808
law 1864
subst 1810 1292 1568 1863 1865
+ 1 1324
= 1325 1867
= 1321 1
* 1347 0
mul0 1347
law 1871
= 1321 705
refl 1291
law 1874
subst 1873 86 1347 1556 1875
subst 1869 1870 0 1872 1876
refl 1293
law 1878
subst 1868 1291 0 1877 1879
subst 1805 1808 1806 1866 1880
subst 1805 1806 1568 1807 1881
refl 1802
law 1883
subst 1804 1293 1568 1882 1884
+ 1 1325
= 1326 1886
= 1299 1
+ 218 708
+ 215 1889
+ 95 1890
+ 240 231
+ 218 1892
+ 81 1893
= 1894 1
+ 95 1889
+ 215 1896
+ 81 1892
+ 218 1898
= 1899 249
= 1898 1
+ 218 722
+ 240 303
= 1903 300
refl 1902
law 1905
subst 1904 722 699 730 1906
spec 583 708 589
subst 1901 1902 1683 1907 1908
refl 1897
law 1910
subst 1900 1896 1683 1909 1911
spec 596 1889 597
subst 1895 1897 1684 1912 1913
= 1299 309
= 1298 1
+ 708 564
+ 231 566
= 1918 1
+ 17 1347
+ 95 1352
= 1921 1
+ 17 1346
+ 215 1923
+ 95 1351
+ 218 1925
= 1926 249
spec 545 81 551
refl 1924
law 1929
subst 1927 1923 1889 1928 1930
spec 558 1346 559
subst 1922 1924 1890 1931 1932
+ 17 1532
+ 95 1533
= 1935 307
refl 1934
law 1937
subst 1936 1532 1347 1545 1938
spec 806 564 811
subst 1919 1934 1920 1939 1940
subst 1919 1920 1890 1933 1941
+ 708 145
+ 231 164
= 1944 805
refl 1943
law 1946
subst 1945 145 564 1212 1947
+ 1 164
= 1298 1949
refl 1282
law 1951
subst 1950 96 708 844 1952
subst 1916 1943 1917 1948 1953
subst 1916 1917 1890 1942 1954
refl 1283
law 1956
subst 1915 1282 1890 1955 1957
subst 1888 1891 1684 1914 1958
refl 1295
law 1960
subst 1887 1283 1684 1959 1961
subst 1327 1802 1685 1885 1962
subst 1327 1685 225 1801 1963
subst 1327 225 1328 1682 1964
subst 1327 1328 1296 1340 1965
mp 1297 1318 1966
intro 1967
+ 705 1332
+ 1321 46
= 1969 1970
= 1 1323
subst 1972 80 86 111 1596
+ 1291 1289
refl 1974
law 1975
subst 1971 86 80 1973 1976
mp 1294 1968 1977
mp 1286 1287 1978
intro 1979
mp 1265 1281 1980
intro 1981
mp 1280 111 1982
intro 1983
gen 1984
mp 90 111 1985
intro 1986
dne 1987
mp 1268 111 1988
intro 1989
gen 1990
mp 93 111 1991
intro 1992
dne 1993
intro 1994
mp 109 1257 1995
intro 1996
gen 1997
gen 1998
gen 1999
gen 2000
gen 2001
gen 2002
intro 2003
+ 95 17
* 2005 5
= 2006 1
* 1 18
* 5 2005
= 2009 1
* 1 17
+ 2011 55
* 5 95
* 5 17
+ 2013 2014
= 2015 1
+ 61 55
* 95 5
+ 2018 2014
+ 2018 1
= 2019 2020
spec 57 1 111
spec 56 5 2022
refl 2017
law 2024
subst 2021 55 50 2023 2025
+ 1 2014
= 2015 2027
spec 56 17 2022
refl 2012
law 2030
subst 2028 2011 61 2029 2031
subst 2016 2017 68 2026 2032
* 5 307
+ 2013 50
= 2034 2035
spec 65 1 111
spec 64 17 2037
spec 2036 5 2038
subst 2010 2012 68 2033 2039
* 2005 1
* 1 2005
= 2041 2042
spec 57 18 111
spec 2043 1 2044
subst 2007 2008 68 2040 2045
gen 2046
gen 2047
gen 2048
mp 72 2004 2049
intro 2050
s 1
+ 5 2052
* 17 2053
* 17 2052
+ 60 2055
= 2054 2056
imp 63 2057
all 2058
+ 1 0
* 5 2060
* 5 0
+ 50 2062
= 2061 2063
ind 63
+ 5 0
* 17 2066
= 2067 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 2071 2072
* 17 0
= 1 2074
mul0 5
law 2076
refl 2062
law 2078
subst 2075 2062 0 2077 2079
refl 2070
law 2081
subst 2073 0 2062 2080 2082
= 1 2071
add0 50
law 2085
subst 2084 2070 50 2086 2082
subst 2069 2070 2063 2083 2087
= 2067 61
add0 1
law 2090
refl 2061
law 2092
subst 2089 2060 1 2091 2093
subst 2068 50 2063 2088 2094
mp 2064 2065 2095
+ 17 6
* 95 2097
= 2098 1
* 17 9
s 18
* 95 2101
= 2102 1
+ 59 17
* 95 18
+ 2105 95
= 2106 1
+ 62 17
* 95 17
+ 2109 2018
+ 2110 95
= 2111 1
+ 61 17
+ 60 2113
+ 2018 95
+ 2109 2115
+ 2109 1
= 2116 2117
* 95 6
= 1 2119
mulS 17 1
law 2121
refl 2055
law 2123
subst 2120 2055 2113 2122 2124
refl 2114
law 2126
subst 2118 2113 2055 2125 2127
+ 2110 1
+ 2109 2020
= 2129 2130
* 81 95
+ 2132 5
+ 2133 1
+ 2132 8
= 2134 2135
all 2136
spec 23 60 111
spec 2137 61 2138
spec 2131 17 2139
subst 2112 2114 2056 2128 2140
+ 1 95
= 2106 2142
refl 2104
law 2144
subst 2143 59 62 111 2145
subst 2107 2108 2056 2141 2146
mulS 17 8
law 2148
subst 2103 2104 2056 2147 2149
= 2098 469
addS 5 1
law 2152
refl 2054
law 2154
subst 2151 2053 9 2153 2155
subst 2099 2100 2056 2150 2156
intro 2157
gen 2158
mp 2059 2096 2159
gen 2160
gen 2161
mp 66 2051 2162
intro 2163
* 5 2052
* 2052 5
= 2165 2166
imp 56 2167
all 2168
= 705 42
ind 56
= 2062 1
* 0 5
= 1 2173
spec 43 1 111
refl 42
law 2176
subst 2174 42 0 2175 2177
mul0 1
law 2179
subst 2172 0 42 2178 2180
mp 2170 2171 2181
* 17 6
= 2183 1
+ 50 5
+ 60 17
= 2186 1
+ 55 5
* 6 17
= 1 2189
spec 53 1 111
spec 52 5 2191
refl 2166
law 2193
subst 2190 2166 2188 2192 2194
+ 1 17
= 2186 2196
refl 2185
law 2198
subst 2197 50 55 111 2199
subst 2187 2188 2166 2195 2200
mulS 5 1
law 2202
subst 2184 2185 2166 2201 2203
intro 2204
gen 2205
mp 2169 2182 2206
gen 2207
mp 58 2164 2208
intro 2209
* 6 2052
+ 2165 2052
= 2211 2212
imp 52 2213
all 2214
* 2052 0
+ 705 0
= 2216 2217
ind 52
* 6 0
= 2220 1
= 0 1
+ 2062 0
= 1 2223
add0 705
law 2225
refl 2217
law 2227
subst 2224 2217 705 2226 2228
= 1 2062
refl 705
law 2231
subst 2230 705 0 2180 2232
subst 2222 705 2217 2229 2233
mul0 2052
law 2235
subst 2221 0 2217 2234 2236
mp 2218 2219 2237
s 17
* 2239 6
= 2240 1
+ 49 6
* 2239 5
+ 2243 2239
= 2244 1
+ 51 6
+ 60 5
+ 2247 2239
= 2248 1
+ 51 5
s 2250
+ 2247 17
s 2252
= 2253 1
+ 2185 1
s 2255
+ 2186 5
s 2257
= 2258 1
+ 2185 2052
+ 2186 6
+ 1 6
= 2261 2262
= 1 2183
refl 2165
law 2265
subst 2264 2165 2185 2203 2266
refl 2260
law 2268
subst 2263 2185 2165 2267 2269
= 1 2261
addS 2185 1
law 2272
subst 2271 2260 2256 2273 2269
subst 2259 2260 2212 2270 2274
= 2253 2052
+ 2247 1
+ 2072 5
= 2277 2278
+ 2109 5
+ 2280 1
+ 2117 5
= 2281 2282
all 2283
spec 29 50 111
spec 2284 1 2285
spec 2279 5 2286
refl 2251
law 2288
subst 2276 2250 2255 2287 2289
subst 2254 2256 2212 2275 2290
addS 51 5
law 2292
subst 2249 2251 2212 2291 2293
+ 1 2239
= 2244 2295
refl 2242
law 2297
subst 2296 49 51 111 2298
subst 2245 2246 2212 2294 2299
mulS 6 1
law 2301
subst 2241 2242 2212 2300 2302
intro 2303
gen 2304
mp 2215 2238 2305
gen 2306
mp 54 2210 2307
intro 2308
* 5 45
= 2310 1
+ 705 1
+ 2062 5
= 2313 1
spec 3 1 111
= 2313 13
refl 2312
law 2317
subst 2316 705 0 2180 2318
subst 2314 2 1 2315 2319
mulS 1 0
law 2321
subst 2311 2312 1 2320 2322
gen 2323
mp 48 2309 2324
intro 2325
* 0 2052
= 2327 0
imp 43 2328
all 2329
* 0 0
= 2331 0
ind 43
mul0 0
law 2334
mp 2332 2333 2335
* 0 6
= 2337 1
+ 42 0
+ 2173 0
= 2340 1
add0 42
law 2342
subst 2341 42 0 111 2343
mulS 0 1
law 2345
subst 2338 2339 0 2344 2346
intro 2347
gen 2348
mp 2330 2336 2349
mp 44 2326 2350
intro 2351
+ 17 2052
= 2353 2053
imp 2354 37
imp 38 2355
all 2356
= 2066 2060
= 5 1
imp 2358 2359
ind 38
= 17 1
+ 17 0
= 2363 1
subst 2364 2060 1 2091 111
= 1 2363
add0 5
law 2367
refl 2066
law 2369
subst 2366 2066 5 2368 2370
subst 2362 2066 1 2365 2371
intro 2372
mp 2360 2361 2373
s 25
= 2375 9
inj 25 8
law 2377
+ 95 5
s 2379
= 2380 1
+ 95 6
= 2382 1
subst 2383 2053 9 2153 111
= 1 2382
addS 17 1
law 2386
refl 2353
law 2388
subst 2385 2353 2375 2387 2389
subst 2381 2353 9 2384 2390
mp 2376 2378 2391
mp 36 111 2392
intro 2393
intro 2394
gen 2395
mp 2357 2374 2396
gen 2397
gen 2398
mp 41 2352 2399
intro 2400
+ 95 18
= 2402 1
+ 2005 5
= 2404 1
+ 5 17
+ 2406 1
+ 17 95
+ 2408 1
+ 17 307
= 2409 2410
+ 2379 1
+ 95 8
= 2412 2413
all 2414
spec 23 5 111
spec 2415 17 2416
spec 2411 1 2417
= 2404 13
= 307 2142
spec 15 17 111
spec 2420 5 2421
refl 19
law 2423
subst 2419 18 2406 2422 2424
subst 2405 2407 31 2418 2425
= 1 2404
+ 2005 1
+ 95 25
= 2428 2429
spec 809 5 810
spec 2430 1 2431
subst 2427 19 20 2432 2424
subst 2403 19 31 2426 2433
gen 2434
gen 2435
gen 2436
mp 35 2401 2437
intro 2438
+ 17 13
+ 2379 17
= 1 2441
spec 809 1 810
spec 2414 5 2443
refl 26
law 2445
subst 2442 26 2440 2444 2446
= 2402 307
= 25 2196
spec 15 5 111
spec 2449 1 2450
refl 20
law 2452
subst 2448 8 13 2451 2453
subst 2403 2440 26 2447 2454
subst 2405 20 26 2455 2432
gen 2456
gen 2457
gen 2458
mp 30 2439 2459
intro 2460
+ 18 2052
+ 17 2053
= 2462 2463
imp 21 2464
all 2465
+ 8 0
+ 5 2060
= 2467 2468
ind 21
+ 18 0
= 2471 1
= 18 25
= 1 2066
refl 2060
law 2475
subst 2474 2060 1 2091 2476
refl 8
law 2478
subst 2473 1 2060 2477 2479
add0 8
law 2481
subst 2472 8 2468 2480 2482
mp 2469 2470 2483
+ 2005 6
= 2485 1
s 19
s 2404
= 2488 1
s 20
s 2402
= 2491 1
+ 17 9
+ 95 2101
= 2494 307
= 1 2097
refl 2053
law 2497
subst 2496 2053 9 2153 2498
refl 2493
law 2500
subst 2495 9 2053 2499 2501
= 1 2494
addS 17 8
law 2504
subst 2503 2493 2490 2505 2501
subst 2492 2493 2463 2502 2506
= 2488 2052
refl 2487
law 2509
subst 2508 19 20 111 2510
subst 2489 2490 2463 2507 2511
addS 18 1
law 2513
subst 2486 2487 2463 2512 2514
intro 2515
gen 2516
mp 2466 2484 2517
gen 2518
gen 2519
mp 24 2461 2520
intro 2521
+ 2052 5
= 2053 2523
imp 14 2524
all 2525
= 2060 2
ind 14
= 2066 1
+ 0 5
= 1 2530
refl 2
law 2532
subst 2531 2 1 2315 2533
subst 2529 1 2 2534 2091
mp 2527 2528 2535
= 2097 1
= 2101 1
s 13
+ 6 17
= 1 2540
spec 11 1 111
spec 10 5 2542
refl 2523
law 2544
subst 2541 2523 2539 2543 2545
= 2101 2052
refl 9
law 2548
subst 2547 8 13 111 2549
subst 2538 2539 2523 2546 2550
subst 2537 9 2523 2551 2153
intro 2552
gen 2553
mp 2526 2536 2554
gen 2555
mp 16 2522 2556
intro 2557
+ 6 2052
s 2053
= 2559 2560
imp 10 2561
all 2562
+ 2052 0
s 2060
= 2564 2565
ind 10
+ 6 0
= 2568 1
= 6 2052
refl 2052
law 2571
subst 2570 1 2060 2477 2572
add0 2052
law 2574
subst 2569 2052 2565 2573 2575
mp 2566 2567 2576
+ 2239 6
= 2578 1
s 7
+ 2239 5
s 2581
= 2582 1
s 9
s 2101
= 2585 2052
refl 2584
law 2587
subst 2586 9 2053 2499 2588
= 2582 2052
refl 2580
law 2591
subst 2590 7 9 111 2592
subst 2583 2584 2560 2589 2593
addS 6 1
law 2595
subst 2579 2580 2560 2594 2596
intro 2597
gen 2598
mp 2563 2577 2599
gen 2600
mp 12 2558 2601
intro 2602
+ 0 2052
= 2604 2052
imp 3 2605
all 2606
+ 0 0
= 2608 0
ind 3
add0 0
law 2611
mp 2609 2610 2612
+ 0 6
= 2614 1
s 2
s 2530
= 2617 2052
refl 2616
law 2619
subst 2618 2 1 111 2620
addS 0 1
law 2622
subst 2615 2616 2052 2621 2623
intro 2624
gen 2625
mp 2607 2613 2626
mp 4 2603 2627"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((n3 + n5) + ((n1 * n6) + (n0 * n7)))) = (n5 + ((n2 + n4) + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (0 + ((n1 * n6) + (n0 * n7)))) = (n3 + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (0 + ((n1 * n6) + (n0 * n7)))) = (n3 + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((n3 + n5) + ((n1 * n6) + (n0 * n7)))) = (n5 + ((n2 + n4) + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((n3 + n5) + ((n1 * n6) + (n0 * n7)))) = (n5 + ((n2 + n4) + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (0 + ((n1 * n6) + (n0 * n7)))) = (n3 + (0 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (0 + ((n1 * n6) + (n0 * n7)))) = (n3 + (0 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((n3 + n5) + ((n1 * n6) + (n0 * n7)))) = (n5 + ((n2 + n4) + ((n0 * n6) + (n1 * n7))))))))))))))) :=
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
