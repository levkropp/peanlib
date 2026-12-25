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
v n2
v n6
v n1
* 4 5
v n7
v n0
* 7 8
+ 6 9
+ 3 10
+ 2 11
v n4
+ 13 3
* 7 5
* 4 8
+ 15 16
+ 1 17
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
+ 0 29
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
+ 73 95
+ 17 78
+ 96 97
+ 81 17
+ 95 84
+ 99 100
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
* 76 17
+ 144 113
+ 0 145
+ 74 146
* 112 17
+ 148 77
+ 0 149
+ 73 150
= 147 151
imp 152 88
all 153
imp 154 88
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
+ 86 163
= 165 166
+ 144 117
+ 0 168
+ 74 169
+ 170 1
+ 148 82
+ 0 172
+ 73 173
+ 174 1
= 171 175
= 170 174
imp 176 177
* 112 95
* 128 17
+ 179 180
+ 0 181
+ 76 182
+ 183 1
= 184 8
= 183 5
imp 185 186
all 187
spec 40 80 111
spec 188 86 189
spec 178 163 190
mp 167 191 111
intro 192
+ 81 172
+ 96 194
* 195 45
+ 74 81
+ 95 168
+ 197 198
* 199 0
+ 196 200
+ 170 201
= 202 1
+ 86 160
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
+ 81 73
+ 95 221
+ 17 222
+ 220 223
+ 219 224
+ 218 225
+ 217 226
+ 174 209
= 1 228
= 228 1
+ 220 81
+ 217 231
+ 95 73
+ 17 233
+ 219 234
+ 218 235
+ 232 236
* 17 112
+ 238 73
+ 220 239
* 5 112
* 17 76
+ 81 74
+ 95 243
+ 242 244
+ 241 245
+ 240 246
= 247 1
+ 231 236
+ 217 249
+ 239 246
+ 220 251
+ 220 1
= 252 253
= 251 1
+ 219 223
+ 218 256
+ 220 257
+ 73 74
+ 81 259
+ 95 260
+ 242 261
+ 241 262
+ 238 263
= 264 1
+ 220 256
+ 218 266
+ 238 262
+ 241 268
+ 241 1
= 269 270
+ 242 1
+ 238 272
+ 238 1
+ 242 274
= 273 275
* 95 128
+ 277 8
+ 277 1
+ 5 279
= 278 280
all 281
spec 34 220 111
spec 282 219 283
spec 276 223 284
refl 267
law 286
subst 271 266 225 285 287
+ 238 270
+ 241 274
= 289 290
spec 282 218 283
spec 291 256 292
subst 265 267 226 288 293
+ 81 236
+ 220 295
+ 73 246
+ 238 297
= 298 274
= 297 1
+ 81 235
+ 218 301
+ 73 245
+ 241 303
= 304 270
= 303 1
+ 81 234
+ 219 307
+ 73 244
+ 242 309
= 310 272
= 309 1
+ 81 233
+ 17 313
+ 73 243
+ 95 315
+ 95 1
= 316 317
+ 81 1
+ 73 319
+ 73 1
+ 81 321
= 320 322
+ 74 8
+ 74 1
+ 5 325
= 324 326
all 327
spec 34 81 111
spec 328 95 329
spec 323 73 330
refl 314
law 332
subst 318 313 222 331 333
+ 73 317
+ 95 321
= 335 336
spec 328 17 329
spec 337 233 338
subst 312 314 223 334 339
refl 308
law 341
subst 311 307 223 340 342
+ 73 272
+ 242 321
= 344 345
spec 328 219 329
spec 346 234 347
subst 306 308 256 343 348
refl 302
law 350
subst 305 301 256 349 351
+ 73 270
+ 241 321
= 353 354
spec 328 218 329
spec 355 235 356
subst 300 302 257 352 357
refl 296
law 359
subst 299 295 257 358 360
+ 239 1
+ 238 321
= 362 363
+ 277 5
+ 365 1
= 366 278
all 367
spec 23 220 111
spec 368 81 369
spec 364 236 370
subst 255 296 258 361 371
subst 255 258 226 294 372
refl 250
law 374
subst 254 249 226 373 375
+ 240 1
+ 220 362
= 377 378
+ 238 5
+ 380 1
+ 238 8
= 381 382
all 383
spec 23 217 111
spec 384 231 385
spec 379 236 386
subst 248 250 227 376 387
+ 232 160
+ 240 209
= 390 377
= 209 1
+ 236 0
add0 236
law 394
+ 236 159
+ 246 208
+ 246 1
= 397 398
= 208 1
+ 95 81
+ 17 401
+ 220 402
+ 217 403
* 404 0
mul0 404
law 406
* 1 0
= 208 408
= 195 1
+ 17 81
+ 220 95
+ 217 412
+ 411 413
+ 238 81
+ 220 415
+ 233 416
= 417 1
+ 220 401
+ 217 419
+ 17 420
+ 238 221
+ 220 422
+ 95 423
= 424 1
+ 17 419
+ 217 426
+ 95 422
+ 220 428
= 429 253
+ 95 274
+ 238 317
= 431 432
+ 81 8
+ 5 319
= 434 435
all 436
spec 34 17 111
spec 437 220 438
spec 433 401 439
refl 427
law 441
subst 430 426 403 440 442
+ 95 253
+ 220 317
= 444 445
spec 437 217 438
spec 446 419 447
subst 425 427 404 443 448
+ 81 413
+ 17 450
+ 73 416
+ 95 452
= 453 317
= 452 1
+ 81 412
+ 217 456
+ 73 415
+ 220 458
= 459 253
= 458 1
+ 81 95
+ 220 462
+ 73 81
+ 238 464
= 465 274
+ 1 73
= 321 467
spec 15 81 111
spec 468 95 469
refl 463
law 471
subst 466 462 401 470 472
+ 73 274
= 474 363
spec 328 220 329
spec 475 95 476
subst 461 463 419 473 477
refl 457
law 479
subst 460 456 419 478 480
+ 73 253
+ 220 321
= 482 483
spec 328 217 329
spec 484 412 485
subst 455 457 420 481 486
refl 451
law 488
subst 454 450 420 487 489
+ 233 1
= 491 336
+ 81 5
+ 493 1
= 494 434
all 495
spec 23 17 111
spec 496 81 497
spec 492 413 498
subst 418 451 421 490 499
subst 418 421 404 449 500
+ 411 100
+ 233 194
= 503 491
= 194 1
+ 217 220
+ 95 506
+ 220 238
+ 81 508
= 509 1
+ 95 220
+ 217 511
+ 81 238
+ 220 513
= 514 253
+ 1 81
= 319 516
spec 15 95 111
spec 517 220 518
refl 512
law 520
subst 515 511 412 519 521
+ 81 253
+ 220 319
= 523 524
+ 73 8
+ 5 321
= 526 527
all 528
spec 34 95 111
spec 529 217 530
spec 525 220 531
subst 510 512 413 522 532
= 194 319
= 172 1
+ 220 217
+ 1 238
= 274 537
spec 15 220 111
spec 538 217 539
+ 220 83
+ 238 82
= 542 274
= 77 218
spec 57 74 111
spec 544 1 545
refl 541
law 547
subst 543 83 217 546 548
+ 1 82
= 172 550
* 1 112
= 113 552
spec 57 76 111
spec 553 5 554
refl 84
law 556
subst 551 82 220 555 557
subst 535 541 536 549 558
subst 535 536 506 540 559
refl 100
law 561
subst 534 84 506 560 562
subst 505 507 413 533 563
refl 502
law 565
subst 504 100 413 564 566
+ 1 194
= 195 568
spec 468 17 469
refl 101
law 571
subst 569 99 411 570 572
subst 410 502 414 567 573
subst 410 414 404 501 574
refl 159
law 576
subst 409 101 404 575 577
subst 400 405 0 407 578
refl 396
law 580
subst 399 159 0 579 581
+ 1 208
= 209 583
= 207 1
* 236 45
* 246 45
= 587 1
* 218 45
* 235 45
+ 589 590
* 241 45
* 245 45
+ 592 593
= 594 1
+ 218 590
+ 241 593
= 597 270
= 593 1
* 219 45
* 234 45
+ 600 601
* 242 45
* 244 45
+ 603 604
= 605 1
+ 219 601
+ 242 604
= 608 272
= 604 1
* 17 45
* 233 45
+ 611 612
* 95 45
* 243 45
+ 614 615
= 616 1
+ 17 612
+ 95 615
= 619 317
= 615 1
* 73 45
+ 614 622
* 81 45
* 74 45
+ 624 625
= 626 1
+ 95 622
+ 81 625
= 629 319
spec 47 73 111
refl 628
law 632
subst 630 622 73 631 633
+ 1 625
= 626 635
spec 47 95 111
refl 623
law 638
subst 636 614 95 637 639
subst 627 628 233 634 640
* 243 1
* 81 1
+ 643 83
= 642 644
+ 73 5
* 646 1
* 73 1
+ 648 50
= 647 649
all 650
spec 71 95 111
spec 651 73 652
spec 645 45 653
subst 621 623 233 641 654
refl 618
law 656
subst 620 612 233 655 657
+ 1 615
= 616 659
spec 47 17 111
refl 613
law 662
subst 660 611 17 661 663
subst 617 618 234 658 664
* 244 1
* 95 1
+ 667 642
= 666 668
* 493 1
+ 643 50
= 670 671
all 672
spec 71 17 111
spec 673 233 674
spec 669 45 675
subst 610 613 234 665 676
refl 607
law 678
subst 609 601 234 677 679
+ 1 604
= 605 681
spec 47 219 111
refl 602
law 684
subst 682 600 219 683 685
subst 606 607 235 680 686
* 245 1
* 242 1
+ 689 666
= 688 690
* 95 112
+ 692 5
* 693 1
* 692 1
+ 695 50
= 694 696
all 697
spec 71 219 111
spec 698 234 699
spec 691 45 700
subst 599 602 235 687 701
refl 596
law 703
subst 598 590 235 702 704
+ 1 593
= 594 706
spec 47 218 111
refl 591
law 709
subst 707 589 218 708 710
subst 595 596 236 705 711
* 246 1
* 241 1
+ 714 688
= 713 715
* 17 128
+ 717 5
* 718 1
* 717 1
+ 720 50
= 719 721
all 722
spec 71 218 111
spec 723 235 724
spec 716 45 725
subst 588 591 236 712 726
= 207 46
= 199 1
+ 219 17
+ 218 730
+ 233 731
+ 242 95
+ 241 733
+ 243 734
= 735 1
+ 17 73
+ 219 737
+ 218 738
+ 95 739
+ 95 74
+ 242 741
+ 241 742
+ 81 743
= 744 1
+ 95 738
+ 218 746
+ 81 742
+ 241 748
= 749 270
= 748 1
+ 95 737
+ 219 752
+ 81 741
+ 242 754
= 755 272
+ 81 317
+ 95 319
= 757 758
spec 529 17 530
spec 759 73 760
refl 753
law 762
subst 756 752 234 761 763
+ 81 272
+ 242 319
= 765 766
spec 529 219 530
spec 767 737 768
subst 751 753 235 764 769
refl 747
law 771
subst 750 746 235 770 772
+ 81 270
+ 241 319
= 774 775
spec 529 218 530
spec 776 738 777
subst 745 747 236 773 778
+ 73 731
+ 95 780
+ 74 734
+ 81 782
= 783 319
= 782 1
+ 73 730
+ 218 786
+ 74 733
+ 241 788
= 789 270
= 788 1
+ 73 17
+ 219 792
+ 74 95
+ 242 794
= 795 272
+ 1 74
= 325 797
spec 15 73 111
spec 798 17 799
refl 793
law 801
subst 796 792 737 800 802
+ 74 272
+ 242 325
= 804 805
+ 76 8
+ 76 1
+ 5 808
= 807 809
all 810
spec 34 73 111
spec 811 219 812
spec 806 17 813
subst 791 793 738 803 814
refl 787
law 816
subst 790 786 738 815 817
+ 74 270
+ 241 325
= 819 820
spec 811 218 812
spec 821 730 822
subst 785 787 739 818 823
refl 781
law 825
subst 784 780 739 824 826
+ 243 1
+ 81 325
= 828 829
+ 646 1
= 831 526
all 832
spec 23 95 111
spec 833 73 834
spec 830 731 835
subst 736 781 740 827 836
subst 736 740 236 779 837
+ 233 97
+ 243 198
= 840 828
= 198 1
+ 218 219
+ 17 843
+ 241 242
+ 95 845
= 846 1
+ 17 219
+ 218 848
+ 95 242
+ 241 850
= 851 270
+ 1 95
= 317 853
spec 15 17 111
spec 854 219 855
refl 849
law 857
subst 852 848 730 856 858
+ 95 270
+ 241 317
= 860 861
spec 437 218 438
spec 862 219 863
subst 847 849 731 859 864
= 198 317
= 168 1
+ 219 218
+ 1 242
= 272 869
spec 15 219 111
spec 870 218 871
+ 219 77
+ 242 117
= 874 272
spec 553 1 554
refl 873
law 877
subst 875 77 218 876 878
+ 1 117
= 168 880
spec 544 5 545
refl 78
law 883
subst 881 75 219 882 884
subst 867 873 868 879 885
subst 867 868 843 872 886
refl 97
law 888
subst 866 78 843 887 889
subst 842 844 731 865 890
refl 839
law 892
subst 841 97 731 891 893
+ 1 198
= 199 895
spec 798 95 799
refl 98
law 898
subst 896 96 233 897 899
subst 729 839 732 894 900
subst 729 732 236 838 901
refl 158
law 903
subst 728 98 236 902 904
subst 585 586 236 727 905
subst 584 158 236 906 212
subst 392 396 393 582 907
subst 392 393 236 395 908
refl 389
law 910
subst 391 160 236 909 911
+ 1 209
= 228 913
= 174 1
+ 81 506
+ 73 508
= 917 1
+ 81 220
+ 217 919
+ 73 238
+ 220 921
= 922 253
spec 468 220 469
refl 920
law 925
subst 923 919 231 924 926
spec 484 220 485
subst 918 920 232 927 928
= 174 321
= 173 1
+ 0 506
spec 3 506 111
= 173 2
refl 85
law 935
subst 934 84 506 560 936
subst 931 932 506 933 937
refl 86
law 939
subst 930 85 506 938 940
subst 915 916 232 929 941
refl 204
law 943
subst 914 86 232 942 944
subst 230 389 237 912 945
subst 230 237 227 388 946
subst 229 204 227 947 944
+ 219 73
+ 218 949
+ 950 404
+ 242 74
+ 241 952
+ 238 222
+ 220 954
+ 953 955
= 956 1
+ 217 225
+ 218 958
+ 241 253
+ 220 270
= 960 961
+ 717 8
+ 717 1
+ 5 964
= 963 965
all 966
spec 34 218 111
spec 967 217 968
spec 962 225 969
+ 949 404
+ 218 971
+ 952 955
+ 241 973
= 974 270
= 973 1
+ 217 224
+ 219 977
+ 242 253
+ 220 272
= 979 980
+ 692 8
+ 692 1
+ 5 983
= 982 984
all 985
spec 34 219 111
spec 986 217 987
spec 981 224 988
+ 73 404
+ 219 990
+ 74 955
+ 242 992
= 993 272
= 992 1
+ 73 403
+ 217 996
+ 74 954
+ 220 998
= 999 253
= 998 1
+ 73 402
+ 220 1002
+ 74 222
+ 238 1004
= 1005 274
= 1004 1
+ 73 401
+ 17 1008
+ 74 221
+ 95 1010
= 1011 317
= 1010 1
+ 95 464
+ 74 73
+ 81 1015
= 1016 319
spec 798 81 799
refl 1014
law 1019
subst 1017 464 221 1018 1020
+ 74 319
= 1022 829
spec 811 95 812
spec 1023 81 1024
subst 1013 1014 222 1021 1025
refl 1009
law 1027
subst 1012 1008 222 1026 1028
+ 74 317
+ 95 325
= 1030 1031
spec 811 17 812
spec 1032 401 1033
subst 1007 1009 223 1029 1034
refl 1003
law 1036
subst 1006 1002 223 1035 1037
+ 74 274
+ 238 325
= 1039 1040
spec 811 220 812
spec 1041 402 1042
subst 1001 1003 224 1038 1043
refl 997
law 1045
subst 1000 996 224 1044 1046
+ 74 253
+ 220 325
= 1048 1049
spec 811 217 812
spec 1050 403 1051
subst 995 997 977 1047 1052
refl 991
law 1054
subst 994 990 977 1053 1055
+ 952 1
= 1057 805
+ 693 1
= 1059 982
all 1060
spec 23 219 111
spec 1061 73 1062
spec 1058 404 1063
subst 976 991 978 1056 1064
subst 976 978 958 989 1065
refl 972
law 1067
subst 975 971 958 1066 1068
+ 953 1
+ 241 1057
= 1070 1071
+ 718 1
= 1073 963
all 1074
spec 23 218 111
spec 1075 949 1076
spec 1072 404 1077
subst 957 972 959 1069 1078
subst 957 959 227 970 1079
+ 950 163
+ 953 201
= 1082 1070
= 201 1
+ 404 0
add0 404
law 1086
+ 404 162
+ 955 200
+ 955 1
= 1089 1090
= 200 1
* 236 0
mul0 236
law 1094
= 200 408
refl 162
law 1097
subst 1096 98 236 902 1098
subst 1092 1093 0 1095 1099
refl 1088
law 1101
subst 1091 162 0 1100 1102
+ 1 200
= 201 1104
= 196 1
* 404 45
* 955 45
= 1108 1
* 217 45
* 403 45
+ 1110 1111
* 220 45
* 954 45
+ 1113 1114
= 1115 1
+ 217 1111
+ 220 1114
= 1118 253
= 1114 1
* 402 45
+ 1113 1121
* 238 45
* 222 45
+ 1123 1124
= 1125 1
+ 220 1121
+ 238 1124
= 1128 274
= 1124 1
* 401 45
+ 611 1131
* 221 45
+ 614 1133
= 1134 1
+ 17 1131
+ 95 1133
= 1137 317
= 1133 1
+ 614 624
+ 624 622
= 1141 1
+ 95 624
+ 81 622
= 1144 319
spec 47 81 111
refl 1143
law 1147
subst 1145 624 81 1146 1148
+ 1 622
= 1141 1150
refl 1140
law 1152
subst 1151 614 95 637 1153
subst 1142 1143 401 1149 1154
* 221 1
+ 643 648
= 1156 1157
spec 651 81 652
spec 1158 45 1159
subst 1139 1140 401 1155 1160
refl 1136
law 1162
subst 1138 1131 401 1161 1163
+ 1 1133
= 1134 1165
refl 1132
law 1167
subst 1166 611 17 661 1168
subst 1135 1136 402 1164 1169
* 222 1
+ 667 1156
= 1171 1172
spec 673 401 674
spec 1173 45 1174
subst 1130 1132 402 1170 1175
refl 1127
law 1177
subst 1129 1121 402 1176 1178
+ 1 1124
= 1125 1180
spec 47 220 111
refl 1122
law 1183
subst 1181 1113 220 1182 1184
subst 1126 1127 403 1179 1185
* 954 1
* 238 1
+ 1188 1171
= 1187 1189
* 365 1
* 277 1
+ 1192 50
= 1191 1193
all 1194
spec 71 220 111
spec 1195 402 1196
spec 1190 45 1197
subst 1120 1122 403 1186 1198
refl 1117
law 1200
subst 1119 1111 403 1199 1201
+ 1 1114
= 1115 1203
spec 47 217 111
refl 1112
law 1206
subst 1204 1110 217 1205 1207
subst 1116 1117 404 1202 1208
* 955 1
* 220 1
+ 1211 1187
= 1210 1212
* 380 1
+ 1188 50
= 1214 1215
all 1216
spec 71 217 111
spec 1217 403 1218
spec 1213 45 1219
subst 1109 1112 404 1209 1220
= 196 46
refl 161
law 1223
subst 1222 101 404 575 1224
subst 1106 1107 404 1221 1225
refl 163
law 1227
subst 1105 161 404 1226 1228
subst 1084 1088 1085 1103 1229
subst 1084 1085 404 1087 1230
refl 1081
law 1232
subst 1083 163 404 1231 1233
+ 1 201
= 202 1235
= 170 1
+ 73 843
+ 74 845
= 1239 1
+ 73 219
+ 218 1241
+ 74 242
+ 241 1243
= 1244 270
spec 798 219 799
refl 1242
law 1247
subst 1245 1241 949 1246 1248
spec 821 219 822
subst 1240 1242 950 1249 1250
= 170 325
= 169 1
+ 0 843
spec 3 843 111
= 169 2
refl 79
law 1257
subst 1256 78 843 887 1258
subst 1253 1254 843 1255 1259
refl 80
law 1261
subst 1252 79 843 1260 1262
subst 1237 1238 950 1251 1263
refl 165
law 1265
subst 1236 80 950 1264 1266
subst 203 1081 951 1234 1267
subst 203 951 227 1080 1268
subst 203 227 204 948 1269
subst 203 204 166 216 1270
mp 167 193 1271
intro 1272
+ 46 208
+ 196 408
= 1274 1275
= 1 199
subst 1277 98 101 111 899
+ 161 159
refl 1279
law 1280
subst 1276 101 98 1278 1281
mp 164 1273 1282
mp 87 157 1283
intro 1284
mp 155 156 1285
intro 1286
mp 143 111 1287
intro 1288
gen 1289
mp 104 111 1290
intro 1291
dne 1292
mp 127 111 1293
intro 1294
gen 1295
mp 107 111 1296
intro 1297
dne 1298
intro 1299
mp 110 111 1300
+ 95 114
+ 197 1302
+ 81 118
+ 96 1304
= 1303 1305
imp 1306 88
all 1307
imp 1308 88
imp 1309 88
all 1310
imp 1311 88
+ 76 73
+ 81 130
+ 1313 1314
+ 73 134
+ 197 1316
= 1315 1317
imp 1318 88
all 1319
imp 1320 88
imp 1321 88
all 1322
imp 1323 88
+ 95 145
+ 197 1325
+ 81 149
+ 96 1327
= 1326 1328
imp 1329 88
all 1330
imp 1331 88
spec 1322 5 111
spec 1330 1 111
* 80 45
* 86 0
+ 1335 1336
* 86 45
* 80 0
+ 1338 1339
= 1337 1340
+ 98 1340
+ 101 1340
= 1342 1343
+ 199 1
+ 195 1
= 1345 1346
= 199 195
imp 1347 1348
+ 81 181
+ 1313 1350
+ 1351 1
= 1352 8
= 1351 5
imp 1353 1354
all 1355
spec 40 98 111
spec 1356 101 1357
spec 1349 1340 1358
mp 1344 1359 111
intro 1360
* 174 45
* 170 0
+ 1362 1363
+ 199 1364
= 1365 1
+ 101 1337
+ 195 1364
= 1346 1368
* 170 45
* 174 0
+ 1370 1371
= 1 1372
refl 1337
law 1374
subst 1373 1337 1340 111 1375
refl 1343
law 1377
subst 1369 1340 1337 1376 1378
+ 195 1372
= 1 1380
= 1380 1
+ 404 950
+ 955 953
= 1384 1
+ 403 950
+ 217 1386
+ 954 953
+ 220 1388
= 1389 253
= 1388 1
+ 402 950
+ 220 1392
+ 222 953
+ 238 1394
= 1395 274
= 1394 1
+ 219 222
+ 218 1398
+ 17 1399
+ 242 260
+ 241 1401
+ 95 1402
= 1403 1
+ 17 1398
+ 218 1405
+ 95 1401
+ 241 1407
= 1408 270
+ 95 272
+ 242 317
= 1410 1411
spec 437 219 438
spec 1412 222 1413
refl 1406
law 1415
subst 1409 1405 256 1414 1416
spec 862 1398 863
subst 1404 1406 257 1417 1418
+ 401 950
+ 17 1420
+ 221 953
+ 95 1422
= 1423 317
= 1422 1
+ 219 221
+ 218 1426
+ 95 1427
+ 242 259
+ 241 1429
+ 81 1430
= 1431 1
+ 95 1426
+ 218 1433
+ 81 1429
+ 241 1435
= 1436 270
spec 767 221 768
refl 1434
law 1439
subst 1437 1433 1398 1438 1440
spec 776 1426 777
subst 1432 1434 1399 1441 1442
+ 81 950
+ 95 1444
+ 73 953
+ 81 1446
= 1447 319
= 1446 1
+ 81 949
+ 218 1450
+ 73 952
+ 241 1452
= 1453 270
spec 346 73 347
refl 1451
law 1456
subst 1454 1450 1426 1455 1457
spec 355 949 356
subst 1449 1451 1427 1458 1459
refl 1445
law 1461
subst 1448 1444 1427 1460 1462
+ 221 1
= 1464 322
spec 833 81 834
spec 1465 950 1466
subst 1425 1445 1428 1463 1467
subst 1425 1428 1399 1443 1468
refl 1421
law 1470
subst 1424 1420 1399 1469 1471
+ 222 1
+ 95 1464
= 1473 1474
spec 496 401 497
spec 1475 950 1476
subst 1397 1421 1400 1472 1477
subst 1397 1400 257 1419 1478
refl 1393
law 1480
subst 1396 1392 257 1479 1481
+ 954 1
+ 238 1473
= 1483 1484
spec 368 402 369
spec 1485 950 1486
subst 1391 1393 258 1482 1487
subst 1391 258 226 294 1488
refl 1387
law 1490
subst 1390 1386 226 1489 1491
+ 220 1483
= 1090 1493
spec 384 403 385
spec 1494 950 1495
subst 1385 1387 227 1492 1496
+ 404 1337
+ 955 1372
= 1499 1090
= 1372 1
+ 950 0
add0 950
law 1503
+ 950 1336
+ 953 1371
= 1506 1070
= 1371 1
* 232 0
mul0 232
law 1510
= 1371 408
refl 1336
law 1513
subst 1512 86 232 942 1514
subst 1508 1509 0 1511 1515
refl 1505
law 1517
subst 1507 1336 0 1516 1518
+ 1 1371
= 1372 1520
= 1370 1
* 950 45
* 953 45
= 1524 1
* 949 45
+ 589 1526
* 952 45
+ 592 1528
= 1529 1
+ 218 1526
+ 241 1528
= 1532 270
= 1528 1
+ 600 622
+ 603 625
= 1536 1
+ 219 622
+ 242 625
= 1539 272
refl 1538
law 1541
subst 1540 622 73 631 1542
= 1536 635
refl 1535
law 1545
subst 1544 600 219 683 1546
subst 1537 1538 949 1543 1547
* 952 1
+ 689 83
= 1549 1550
spec 698 73 699
spec 1551 45 1552
subst 1534 1535 949 1548 1553
refl 1531
law 1555
subst 1533 1526 949 1554 1556
+ 1 1528
= 1529 1558
refl 1527
law 1560
subst 1559 589 218 708 1561
subst 1530 1531 950 1557 1562
* 953 1
+ 714 1549
= 1564 1565
spec 723 949 724
spec 1566 45 1567
subst 1525 1527 950 1563 1568
= 1370 46
refl 1335
law 1571
subst 1570 80 950 1264 1572
subst 1522 1523 950 1569 1573
subst 1521 1335 950 1574 1375
subst 1501 1505 1502 1519 1575
subst 1501 1502 950 1504 1576
refl 1498
law 1578
subst 1500 1337 950 1577 1579
+ 1 1372
= 1380 1581
refl 1367
law 1583
subst 1582 101 404 575 1584
subst 1382 1498 1383 1580 1585
subst 1382 1383 227 1497 1586
subst 1381 1367 227 1587 1584
+ 236 232
+ 246 240
= 1590 1
+ 235 232
+ 218 1592
+ 245 240
+ 241 1594
= 1595 270
= 1594 1
+ 234 232
+ 219 1598
+ 244 240
+ 242 1600
= 1601 272
= 1600 1
+ 220 222
+ 217 1604
+ 17 1605
+ 238 260
+ 220 1607
+ 95 1608
= 1609 1
+ 17 1604
+ 217 1611
+ 95 1607
+ 220 1613
= 1614 253
spec 433 222 439
refl 1612
law 1617
subst 1615 1611 224 1616 1618
spec 446 1604 447
subst 1610 1612 977 1619 1620
+ 233 232
+ 17 1622
+ 243 240
+ 95 1624
= 1625 317
= 1624 1
+ 220 221
+ 217 1628
+ 95 1629
+ 238 259
+ 220 1631
+ 81 1632
= 1633 1
+ 95 1628
+ 217 1635
+ 81 1631
+ 220 1637
= 1638 253
+ 81 274
+ 238 319
= 1640 1641
spec 529 220 530
spec 1642 221 1643
refl 1636
law 1645
subst 1639 1635 1604 1644 1646
spec 525 1628 531
subst 1634 1636 1605 1647 1648
+ 73 232
+ 95 1650
+ 74 240
+ 81 1652
= 1653 319
= 1652 1
+ 73 231
+ 217 1656
+ 74 239
+ 220 1658
= 1659 253
= 1658 1
+ 220 464
+ 238 1015
= 1663 274
refl 1662
law 1665
subst 1664 464 221 1018 1666
spec 1041 81 1042
subst 1661 1662 1628 1667 1668
refl 1657
law 1670
subst 1660 1656 1628 1669 1671
spec 1050 231 1051
subst 1655 1657 1629 1672 1673
refl 1651
law 1675
subst 1654 1650 1629 1674 1676
spec 830 232 835
subst 1627 1651 1630 1677 1678
subst 1627 1630 1605 1649 1679
refl 1623
law 1681
subst 1626 1622 1605 1680 1682
+ 244 1
+ 95 828
= 1684 1685
spec 496 233 497
spec 1686 232 1687
subst 1603 1623 1606 1683 1688
subst 1603 1606 977 1621 1689
refl 1599
law 1691
subst 1602 1598 977 1690 1692
+ 245 1
+ 242 1684
= 1694 1695
spec 1061 234 1062
spec 1696 232 1697
subst 1597 1599 978 1693 1698
subst 1597 978 958 989 1699
refl 1593
law 1701
subst 1596 1592 958 1700 1702
+ 241 1694
= 398 1704
spec 1075 235 1076
spec 1705 232 1706
subst 1591 1593 959 1703 1707
subst 1591 959 227 970 1708
+ 236 1340
+ 246 1364
= 1711 398
= 1364 1
+ 232 0
add0 232
law 1715
+ 232 1339
+ 240 1363
= 1718 377
= 1363 1
* 950 0
mul0 950
law 1722
= 1363 408
refl 1339
law 1725
subst 1724 80 950 1264 1726
subst 1720 1721 0 1723 1727
refl 1717
law 1729
subst 1719 1339 0 1728 1730
+ 1 1363
= 1364 1732
= 1362 1
* 232 45
* 240 45
= 1736 1
* 231 45
+ 1110 1738
* 239 45
+ 1113 1740
= 1741 1
+ 217 1738
+ 220 1740
= 1744 253
= 1740 1
+ 1113 624
+ 1123 622
= 1748 1
+ 220 624
+ 238 622
= 1751 274
refl 1750
law 1753
subst 1752 624 81 1146 1754
= 1748 1150
refl 1747
law 1757
subst 1756 1113 220 1182 1758
subst 1749 1750 231 1755 1759
* 239 1
+ 1188 648
= 1761 1762
spec 1195 81 1196
spec 1763 45 1764
subst 1746 1747 231 1760 1765
refl 1743
law 1767
subst 1745 1738 231 1766 1768
+ 1 1740
= 1741 1770
refl 1739
law 1772
subst 1771 1110 217 1205 1773
subst 1742 1743 232 1769 1774
* 240 1
+ 1211 1761
= 1776 1777
spec 1217 231 1218
spec 1778 45 1779
subst 1737 1739 232 1775 1780
= 1362 46
refl 1338
law 1783
subst 1782 86 232 942 1784
subst 1734 1735 232 1781 1785
refl 1340
law 1787
subst 1733 1338 232 1786 1788
subst 1713 1717 1714 1731 1789
subst 1713 1714 232 1716 1790
refl 1710
law 1792
subst 1712 1340 232 1791 1793
+ 1 1364
= 1365 1795
refl 1342
law 1797
subst 1796 98 236 902 1798
subst 1366 1710 1589 1794 1799
subst 1366 1589 227 1709 1800
subst 1366 227 1367 1588 1801
subst 1366 1367 1343 1379 1802
mp 1344 1361 1803
intro 1804
+ 46 1371
+ 1362 408
= 1806 1807
= 1 170
subst 1809 80 86 111 1262
+ 1338 1336
refl 1811
law 1812
subst 1808 86 80 1810 1813
mp 1341 1805 1814
mp 102 1334 1815
intro 1816
mp 1332 1333 1817
intro 1818
mp 1324 111 1819
intro 1820
gen 1821
mp 90 111 1822
intro 1823
dne 1824
mp 1312 111 1825
intro 1826
gen 1827
mp 93 111 1828
intro 1829
dne 1830
intro 1831
mp 109 1301 1832
intro 1833
gen 1834
gen 1835
gen 1836
gen 1837
gen 1838
gen 1839
intro 1840
+ 95 17
* 1842 5
= 1843 1
* 1 18
* 5 1842
= 1846 1
* 1 17
+ 1848 55
* 5 95
* 5 17
+ 1850 1851
= 1852 1
+ 61 55
* 95 5
+ 1855 1851
+ 1855 1
= 1856 1857
spec 57 1 111
spec 56 5 1859
refl 1854
law 1861
subst 1858 55 50 1860 1862
+ 1 1851
= 1852 1864
spec 56 17 1859
refl 1849
law 1867
subst 1865 1848 61 1866 1868
subst 1853 1854 68 1863 1869
* 5 317
+ 1850 50
= 1871 1872
spec 65 1 111
spec 64 17 1874
spec 1873 5 1875
subst 1847 1849 68 1870 1876
* 1842 1
* 1 1842
= 1878 1879
spec 57 18 111
spec 1880 1 1881
subst 1844 1845 68 1877 1882
gen 1883
gen 1884
gen 1885
mp 72 1841 1886
intro 1887
s 1
+ 5 1889
* 17 1890
* 17 1889
+ 60 1892
= 1891 1893
imp 63 1894
all 1895
+ 1 0
* 5 1897
* 5 0
+ 50 1899
= 1898 1900
ind 63
+ 5 0
* 17 1903
= 1904 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 1908 1909
* 17 0
= 1 1911
mul0 5
law 1913
refl 1899
law 1915
subst 1912 1899 0 1914 1916
refl 1907
law 1918
subst 1910 0 1899 1917 1919
= 1 1908
add0 50
law 1922
subst 1921 1907 50 1923 1919
subst 1906 1907 1900 1920 1924
= 1904 61
add0 1
law 1927
refl 1898
law 1929
subst 1926 1897 1 1928 1930
subst 1905 50 1900 1925 1931
mp 1901 1902 1932
+ 17 6
* 95 1934
= 1935 1
* 17 9
s 18
* 95 1938
= 1939 1
+ 59 17
* 95 18
+ 1942 95
= 1943 1
+ 62 17
* 95 17
+ 1946 1855
+ 1947 95
= 1948 1
+ 61 17
+ 60 1950
+ 1855 95
+ 1946 1952
+ 1946 1
= 1953 1954
* 95 6
= 1 1956
mulS 17 1
law 1958
refl 1892
law 1960
subst 1957 1892 1950 1959 1961
refl 1951
law 1963
subst 1955 1950 1892 1962 1964
+ 1947 1
+ 1946 1857
= 1966 1967
* 81 95
+ 1969 5
+ 1970 1
+ 1969 8
= 1971 1972
all 1973
spec 23 60 111
spec 1974 61 1975
spec 1968 17 1976
subst 1949 1951 1893 1965 1977
= 1943 853
refl 1941
law 1980
subst 1979 59 62 111 1981
subst 1944 1945 1893 1978 1982
mulS 17 8
law 1984
subst 1940 1941 1893 1983 1985
= 1935 667
addS 5 1
law 1988
refl 1891
law 1990
subst 1987 1890 9 1989 1991
subst 1936 1937 1893 1986 1992
intro 1993
gen 1994
mp 1896 1933 1995
gen 1996
gen 1997
mp 66 1888 1998
intro 1999
* 5 1889
* 1889 5
= 2001 2002
imp 56 2003
all 2004
= 408 42
ind 56
= 1899 1
* 0 5
= 1 2009
spec 43 1 111
refl 42
law 2012
subst 2010 42 0 2011 2013
mul0 1
law 2015
subst 2008 0 42 2014 2016
mp 2006 2007 2017
* 17 6
= 2019 1
+ 50 5
+ 60 17
= 2022 1
+ 55 5
* 6 17
= 1 2025
spec 53 1 111
spec 52 5 2027
refl 2002
law 2029
subst 2026 2002 2024 2028 2030
+ 1 17
= 2022 2032
refl 2021
law 2034
subst 2033 50 55 111 2035
subst 2023 2024 2002 2031 2036
mulS 5 1
law 2038
subst 2020 2021 2002 2037 2039
intro 2040
gen 2041
mp 2005 2018 2042
gen 2043
mp 58 2000 2044
intro 2045
* 6 1889
+ 2001 1889
= 2047 2048
imp 52 2049
all 2050
* 1889 0
+ 408 0
= 2052 2053
ind 52
* 6 0
= 2056 1
= 0 1
+ 1899 0
= 1 2059
add0 408
law 2061
refl 2053
law 2063
subst 2060 2053 408 2062 2064
= 1 1899
refl 408
law 2067
subst 2066 408 0 2016 2068
subst 2058 408 2053 2065 2069
mul0 1889
law 2071
subst 2057 0 2053 2070 2072
mp 2054 2055 2073
s 17
* 2075 6
= 2076 1
+ 49 6
* 2075 5
+ 2079 2075
= 2080 1
+ 51 6
+ 60 5
+ 2083 2075
= 2084 1
+ 51 5
s 2086
+ 2083 17
s 2088
= 2089 1
+ 2021 1
s 2091
+ 2022 5
s 2093
= 2094 1
+ 2021 1889
+ 2022 6
+ 1 6
= 2097 2098
= 1 2019
refl 2001
law 2101
subst 2100 2001 2021 2039 2102
refl 2096
law 2104
subst 2099 2021 2001 2103 2105
= 1 2097
addS 2021 1
law 2108
subst 2107 2096 2092 2109 2105
subst 2095 2096 2048 2106 2110
= 2089 1889
+ 2083 1
+ 1909 5
= 2113 2114
+ 1946 5
+ 2116 1
+ 1954 5
= 2117 2118
all 2119
spec 29 50 111
spec 2120 1 2121
spec 2115 5 2122
refl 2087
law 2124
subst 2112 2086 2091 2123 2125
subst 2090 2092 2048 2111 2126
addS 51 5
law 2128
subst 2085 2087 2048 2127 2129
+ 1 2075
= 2080 2131
refl 2078
law 2133
subst 2132 49 51 111 2134
subst 2081 2082 2048 2130 2135
mulS 6 1
law 2137
subst 2077 2078 2048 2136 2138
intro 2139
gen 2140
mp 2051 2074 2141
gen 2142
mp 54 2046 2143
intro 2144
* 5 45
= 2146 1
+ 408 1
+ 1899 5
= 2149 1
spec 3 1 111
= 2149 13
refl 2148
law 2153
subst 2152 408 0 2016 2154
subst 2150 2 1 2151 2155
mulS 1 0
law 2157
subst 2147 2148 1 2156 2158
gen 2159
mp 48 2145 2160
intro 2161
* 0 1889
= 2163 0
imp 43 2164
all 2165
* 0 0
= 2167 0
ind 43
mul0 0
law 2170
mp 2168 2169 2171
* 0 6
= 2173 1
+ 42 0
+ 2009 0
= 2176 1
add0 42
law 2178
subst 2177 42 0 111 2179
mulS 0 1
law 2181
subst 2174 2175 0 2180 2182
intro 2183
gen 2184
mp 2166 2172 2185
mp 44 2162 2186
intro 2187
+ 17 1889
= 2189 1890
imp 2190 37
imp 38 2191
all 2192
= 1903 1897
= 5 1
imp 2194 2195
ind 38
= 17 1
+ 17 0
= 2199 1
subst 2200 1897 1 1928 111
= 1 2199
add0 5
law 2203
refl 1903
law 2205
subst 2202 1903 5 2204 2206
subst 2198 1903 1 2201 2207
intro 2208
mp 2196 2197 2209
s 25
= 2211 9
inj 25 8
law 2213
+ 95 5
s 2215
= 2216 1
+ 95 6
= 2218 1
subst 2219 1890 9 1989 111
= 1 2218
addS 17 1
law 2222
refl 2189
law 2224
subst 2221 2189 2211 2223 2225
subst 2217 2189 9 2220 2226
mp 2212 2214 2227
mp 36 111 2228
intro 2229
intro 2230
gen 2231
mp 2193 2210 2232
gen 2233
gen 2234
mp 41 2188 2235
intro 2236
+ 95 18
= 2238 1
+ 1842 5
= 2240 1
+ 5 17
+ 2242 1
+ 17 95
+ 2244 1
+ 17 317
= 2245 2246
+ 2215 1
+ 95 8
= 2248 2249
all 2250
spec 23 5 111
spec 2251 17 2252
spec 2247 1 2253
= 2240 13
spec 854 5 855
refl 19
law 2257
subst 2255 18 2242 2256 2258
subst 2241 2243 31 2254 2259
= 1 2240
+ 1842 1
+ 95 25
= 2262 2263
spec 496 5 497
spec 2264 1 2265
subst 2261 19 20 2266 2258
subst 2239 19 31 2260 2267
gen 2268
gen 2269
gen 2270
mp 35 2237 2271
intro 2272
+ 17 13
+ 2215 17
= 1 2275
spec 496 1 497
spec 2250 5 2277
refl 26
law 2279
subst 2276 26 2274 2278 2280
= 2238 317
= 25 2032
spec 15 5 111
spec 2283 1 2284
refl 20
law 2286
subst 2282 8 13 2285 2287
subst 2239 2274 26 2281 2288
subst 2241 20 26 2289 2266
gen 2290
gen 2291
gen 2292
mp 30 2273 2293
intro 2294
+ 18 1889
+ 17 1890
= 2296 2297
imp 21 2298
all 2299
+ 8 0
+ 5 1897
= 2301 2302
ind 21
+ 18 0
= 2305 1
= 18 25
= 1 1903
refl 1897
law 2309
subst 2308 1897 1 1928 2310
refl 8
law 2312
subst 2307 1 1897 2311 2313
add0 8
law 2315
subst 2306 8 2302 2314 2316
mp 2303 2304 2317
+ 1842 6
= 2319 1
s 19
s 2240
= 2322 1
s 20
s 2238
= 2325 1
+ 17 9
+ 95 1938
= 2328 317
= 1 1934
refl 1890
law 2331
subst 2330 1890 9 1989 2332
refl 2327
law 2334
subst 2329 9 1890 2333 2335
= 1 2328
addS 17 8
law 2338
subst 2337 2327 2324 2339 2335
subst 2326 2327 2297 2336 2340
= 2322 1889
refl 2321
law 2343
subst 2342 19 20 111 2344
subst 2323 2324 2297 2341 2345
addS 18 1
law 2347
subst 2320 2321 2297 2346 2348
intro 2349
gen 2350
mp 2300 2318 2351
gen 2352
gen 2353
mp 24 2295 2354
intro 2355
+ 1889 5
= 1890 2357
imp 14 2358
all 2359
= 1897 2
ind 14
= 1903 1
+ 0 5
= 1 2364
refl 2
law 2366
subst 2365 2 1 2151 2367
subst 2363 1 2 2368 1928
mp 2361 2362 2369
= 1934 1
= 1938 1
s 13
+ 6 17
= 1 2374
spec 11 1 111
spec 10 5 2376
refl 2357
law 2378
subst 2375 2357 2373 2377 2379
= 1938 1889
refl 9
law 2382
subst 2381 8 13 111 2383
subst 2372 2373 2357 2380 2384
subst 2371 9 2357 2385 1989
intro 2386
gen 2387
mp 2360 2370 2388
gen 2389
mp 16 2356 2390
intro 2391
+ 6 1889
s 1890
= 2393 2394
imp 10 2395
all 2396
+ 1889 0
s 1897
= 2398 2399
ind 10
+ 6 0
= 2402 1
= 6 1889
refl 1889
law 2405
subst 2404 1 1897 2311 2406
add0 1889
law 2408
subst 2403 1889 2399 2407 2409
mp 2400 2401 2410
+ 2075 6
= 2412 1
s 7
+ 2075 5
s 2415
= 2416 1
s 9
s 1938
= 2419 1889
refl 2418
law 2421
subst 2420 9 1890 2333 2422
= 2416 1889
refl 2414
law 2425
subst 2424 7 9 111 2426
subst 2417 2418 2394 2423 2427
addS 6 1
law 2429
subst 2413 2414 2394 2428 2430
intro 2431
gen 2432
mp 2397 2411 2433
gen 2434
mp 12 2392 2435
intro 2436
+ 0 1889
= 2438 1889
imp 3 2439
all 2440
+ 0 0
= 2442 0
ind 3
add0 0
law 2445
mp 2443 2444 2446
+ 0 6
= 2448 1
s 2
s 2364
= 2451 1889
refl 2450
law 2453
subst 2452 2 1 111 2454
addS 0 1
law 2456
subst 2449 2450 1889 2455 2457
intro 2458
gen 2459
mp 2441 2447 2460
mp 4 2437 2461"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, ((((n2 + n4) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n5) + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (0 + ((n1 * n6) + (n0 * n7)))) = (n3 + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (0 + ((n1 * n6) + (n0 * n7)))) = (n3 + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((n2 + n4) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n5) + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, (((n2 + n4) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n5) + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (0 + ((n1 * n6) + (n0 * n7)))) = (n3 + (0 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (0 + ((n1 * n6) + (n0 * n7)))) = (n3 + (0 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, (((n2 + n4) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n5) + (n4 + ((n0 * n6) + (n1 * n7))))))))))))))) :=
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
