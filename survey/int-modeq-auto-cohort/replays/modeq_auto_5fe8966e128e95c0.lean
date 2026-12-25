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
v n9
* 0 1
v n4
v n8
* 3 4
+ 2 5
v n7
+ 6 7
v n2
v n1
* 4 10
v n0
* 1 12
+ 11 13
+ 9 14
+ 8 15
* 3 1
* 0 4
+ 17 18
v n6
+ 19 20
v n3
* 1 10
* 4 12
+ 23 24
+ 22 25
+ 21 26
= 16 27
bot
imp 28 29
all 30
imp 31 29
imp 32 29
all 33
imp 34 29
+ 7 15
+ 20 26
= 36 37
imp 38 29
all 39
imp 40 29
imp 41 29
all 42
imp 43 29
imp 35 44
imp 44 35
imp 46 29
imp 45 47
imp 48 29
all 49
all 50
all 51
all 52
all 53
all 54
all 55
all 56"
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
* 96 76
v n4
* 98 74
+ 97 99
+ 100 73
+ 101 79
* 98 76
* 96 74
+ 103 104
+ 105 81
+ 106 86
= 102 107
imp 108 89
all 109
imp 110 89
imp 111 89
all 112
imp 113 89
imp 95 114
imp 114 95
hyp
v n10
* 118 1
+ 83 119
+ 82 120
+ 74 121
* 118 5
+ 123 77
+ 98 124
+ 73 125
= 122 126
imp 127 89
all 128
imp 129 89
imp 130 89
all 131
imp 132 89
v n11
* 134 1
+ 123 135
+ 98 136
+ 76 137
* 134 5
+ 139 119
+ 96 140
+ 74 141
= 138 142
imp 143 89
all 144
imp 145 89
imp 146 89
all 147
imp 148 89
+ 96 17
* 76 150
+ 151 119
+ 82 152
+ 74 153
* 118 150
+ 155 77
+ 98 156
+ 73 157
= 154 158
imp 159 89
all 160
imp 161 89
+ 98 5
spec 147 163 117
* 74 163
+ 96 1
* 76 166
+ 165 167
+ 17 168
+ 73 169
* 76 163
* 74 166
+ 171 172
+ 82 173
+ 81 174
= 170 175
spec 160 166 117
* 102 45
* 107 0
+ 178 179
* 107 45
* 102 0
+ 181 182
= 180 183
+ 170 183
+ 175 183
= 185 186
+ 81 5
* 118 188
+ 151 189
+ 82 190
+ 74 191
+ 192 1
* 76 188
+ 155 194
+ 98 195
+ 73 196
+ 197 1
= 193 198
= 192 197
imp 199 200
+ 81 82
* 118 202
+ 73 17
* 134 204
+ 203 205
+ 98 206
+ 76 207
+ 208 1
= 209 8
= 208 5
imp 210 211
all 212
spec 40 170 117
spec 213 175 214
spec 201 183 215
mp 187 216 117
intro 217
* 96 118
* 81 76
+ 219 220
+ 221 73
* 118 17
+ 223 83
+ 98 224
+ 222 225
* 226 45
* 81 118
+ 228 97
+ 229 74
* 76 17
+ 231 123
+ 82 232
+ 230 233
* 234 0
+ 227 235
+ 192 236
= 237 1
+ 175 180
+ 197 236
= 198 240
* 234 45
* 226 0
+ 242 243
= 1 244
refl 180
law 246
subst 245 180 183 117 247
refl 186
law 249
subst 241 183 180 248 250
* 1 74
* 1 76
* 5 74
* 5 76
+ 81 73
+ 97 256
+ 104 257
+ 103 258
+ 99 259
+ 82 260
+ 17 261
+ 255 262
+ 254 263
+ 253 264
+ 252 265
+ 197 244
= 1 267
= 267 1
+ 104 81
+ 103 270
+ 82 271
+ 255 272
+ 252 273
+ 97 73
+ 99 275
+ 17 276
+ 254 277
+ 253 278
+ 274 279
* 17 118
+ 220 73
+ 219 282
+ 98 283
+ 281 284
+ 255 285
* 5 118
* 17 76
+ 228 74
+ 97 289
+ 82 290
+ 288 291
+ 287 292
+ 286 293
= 294 1
+ 273 279
+ 252 296
+ 285 293
+ 255 298
+ 255 1
= 299 300
= 298 1
+ 254 262
+ 253 303
+ 255 304
+ 73 74
+ 228 306
+ 220 307
+ 219 308
+ 97 309
+ 98 310
+ 82 311
+ 288 312
+ 287 313
+ 281 314
= 315 1
+ 255 303
+ 253 317
+ 281 313
+ 287 319
+ 287 1
= 320 321
+ 288 1
+ 281 323
+ 281 1
+ 288 325
= 324 326
* 82 134
+ 328 8
+ 328 1
+ 5 330
= 329 331
all 332
spec 34 255 117
spec 333 254 334
spec 327 262 335
refl 318
law 337
subst 322 317 264 336 338
+ 281 321
+ 287 325
= 340 341
spec 333 253 334
spec 342 303 343
subst 316 318 265 339 344
+ 272 279
+ 255 346
+ 284 293
+ 281 348
= 349 325
= 348 1
+ 17 260
+ 254 352
+ 253 353
+ 82 354
+ 82 310
+ 288 356
+ 287 357
+ 98 358
= 359 1
+ 82 353
+ 253 361
+ 98 357
+ 287 363
= 364 321
= 363 1
+ 82 352
+ 254 367
+ 98 356
+ 288 369
= 370 323
+ 82 1
+ 98 372
+ 98 1
+ 82 374
= 373 375
+ 96 8
+ 5 166
= 377 378
all 379
spec 34 82 117
spec 380 17 381
spec 376 260 382
refl 368
law 384
subst 371 367 262 383 385
+ 98 323
+ 288 374
= 387 388
spec 380 254 381
spec 389 352 390
subst 366 368 303 386 391
refl 362
law 393
subst 365 361 303 392 394
+ 98 321
+ 287 374
= 396 397
spec 380 253 381
spec 398 353 399
subst 360 362 304 395 400
+ 271 279
+ 82 402
+ 283 293
+ 98 404
= 405 374
= 404 1
+ 99 258
+ 17 408
+ 254 409
+ 253 410
+ 103 411
+ 97 308
+ 82 413
+ 288 414
+ 287 415
+ 219 416
= 417 1
+ 103 410
+ 253 419
+ 219 415
+ 287 421
= 422 321
= 421 1
+ 103 409
+ 254 425
+ 219 414
+ 288 427
= 428 323
= 427 1
+ 103 408
+ 17 431
+ 219 413
+ 82 433
= 434 372
+ 97 1
+ 219 436
+ 219 1
+ 97 438
= 437 439
* 81 134
+ 441 8
+ 441 1
+ 5 443
= 442 444
all 445
spec 34 103 117
spec 446 99 447
spec 440 258 448
refl 432
law 450
subst 435 431 260 449 451
+ 219 372
+ 82 438
= 453 454
spec 446 17 447
spec 455 408 456
subst 430 432 352 452 457
refl 426
law 459
subst 429 425 352 458 460
+ 219 323
+ 288 438
= 462 463
spec 446 254 447
spec 464 409 465
subst 424 426 353 461 466
refl 420
law 468
subst 423 419 353 467 469
+ 219 321
+ 287 438
= 471 472
spec 446 253 447
spec 473 410 474
subst 418 420 354 470 475
+ 270 279
+ 103 477
+ 282 293
+ 219 479
= 480 438
= 479 1
+ 99 257
+ 17 483
+ 254 484
+ 253 485
+ 104 486
+ 97 307
+ 82 488
+ 288 489
+ 287 490
+ 220 491
= 492 1
+ 104 485
+ 253 494
+ 220 490
+ 287 496
= 497 321
= 496 1
+ 104 484
+ 254 500
+ 220 489
+ 288 502
= 503 323
= 502 1
+ 104 483
+ 17 506
+ 220 488
+ 82 508
= 509 372
+ 220 436
+ 220 1
+ 97 512
= 511 513
* 73 118
+ 515 8
+ 515 1
+ 5 517
= 516 518
all 519
spec 34 104 117
spec 520 99 521
spec 514 257 522
refl 507
law 524
subst 510 506 408 523 525
+ 220 372
+ 82 512
= 527 528
spec 520 17 521
spec 529 483 530
subst 505 507 409 526 531
refl 501
law 533
subst 504 500 409 532 534
+ 220 323
+ 288 512
= 536 537
spec 520 254 521
spec 538 484 539
subst 499 501 410 535 540
refl 495
law 542
subst 498 494 410 541 543
+ 220 321
+ 287 512
= 545 546
spec 520 253 521
spec 547 485 548
subst 493 495 411 544 549
+ 81 279
+ 104 551
+ 73 293
+ 220 553
= 554 512
= 553 1
+ 81 278
+ 253 557
+ 73 292
+ 287 559
= 560 321
= 559 1
+ 81 277
+ 254 563
+ 73 291
+ 288 565
= 566 323
= 565 1
+ 81 276
+ 17 569
+ 73 290
+ 82 571
= 572 372
= 571 1
+ 81 275
+ 99 575
+ 73 289
+ 97 577
= 578 436
+ 228 1
+ 73 580
+ 73 1
+ 228 582
= 581 583
+ 74 8
+ 74 1
+ 5 586
= 585 587
all 588
spec 34 81 117
spec 589 97 590
spec 584 73 591
refl 576
law 593
subst 579 575 257 592 594
+ 73 436
+ 97 582
= 596 597
spec 589 99 590
spec 598 275 599
subst 574 576 483 595 600
refl 570
law 602
subst 573 569 483 601 603
+ 73 372
+ 82 582
= 605 606
spec 589 17 590
spec 607 276 608
subst 568 570 484 604 609
refl 564
law 611
subst 567 563 484 610 612
+ 73 323
+ 288 582
= 614 615
spec 589 254 590
spec 616 277 617
subst 562 564 485 613 618
refl 558
law 620
subst 561 557 485 619 621
+ 73 321
+ 287 582
= 623 624
spec 589 253 590
spec 625 278 626
subst 556 558 486 622 627
refl 552
law 629
subst 555 551 486 628 630
+ 282 1
+ 220 582
= 632 633
+ 515 5
+ 635 1
= 636 516
all 637
spec 23 104 117
spec 638 81 639
spec 634 279 640
subst 482 552 487 631 641
subst 482 487 411 550 642
refl 478
law 644
subst 481 477 411 643 645
+ 283 1
+ 219 632
= 647 648
+ 441 5
+ 650 1
= 651 442
all 652
spec 23 103 117
spec 653 270 654
spec 649 279 655
subst 407 478 412 646 656
subst 407 412 354 476 657
refl 403
law 659
subst 406 402 354 658 660
+ 284 1
+ 98 647
= 662 663
+ 96 5
+ 665 1
= 666 377
all 667
spec 23 82 117
spec 668 271 669
spec 664 279 670
subst 351 403 355 661 671
subst 351 355 304 401 672
refl 347
law 674
subst 350 346 304 673 675
+ 285 1
+ 281 662
= 677 678
+ 328 5
+ 680 1
= 681 329
all 682
spec 23 255 117
spec 683 272 684
spec 679 279 685
subst 302 347 305 676 686
subst 302 305 265 345 687
refl 297
law 689
subst 301 296 265 688 690
+ 286 1
+ 255 677
= 692 693
+ 281 5
+ 695 1
+ 281 8
= 696 697
all 698
spec 23 252 117
spec 699 273 700
spec 694 279 701
subst 295 297 266 691 702
+ 274 180
+ 286 244
= 705 692
= 244 1
+ 279 0
add0 279
law 709
+ 279 179
+ 293 243
+ 293 1
= 712 713
= 243 1
* 274 0
mul0 274
law 717
* 1 0
= 243 719
= 226 1
+ 255 82
+ 252 722
+ 271 723
+ 281 98
+ 255 725
+ 283 726
= 727 1
+ 82 270
+ 255 729
+ 252 730
+ 103 731
+ 98 282
+ 281 733
+ 255 734
+ 219 735
= 736 1
+ 103 730
+ 252 738
+ 219 734
+ 255 740
= 741 300
= 740 1
+ 103 729
+ 255 744
+ 219 733
+ 281 746
= 747 325
+ 219 374
+ 98 438
= 749 750
spec 446 82 447
spec 751 270 752
refl 745
law 754
subst 748 744 272 753 755
+ 219 325
+ 281 438
= 757 758
spec 446 255 447
spec 759 729 760
subst 743 745 273 756 761
refl 739
law 763
subst 742 738 273 762 764
+ 219 300
+ 255 438
= 766 767
spec 446 252 447
spec 768 730 769
subst 737 739 274 765 770
+ 270 723
+ 103 772
+ 282 726
+ 219 774
= 775 438
= 774 1
+ 82 81
+ 255 778
+ 252 779
+ 104 780
+ 98 73
+ 281 782
+ 255 783
+ 220 784
= 785 1
+ 104 779
+ 252 787
+ 220 783
+ 255 789
= 790 300
= 789 1
+ 104 778
+ 255 793
+ 220 782
+ 281 795
= 796 325
+ 220 374
+ 98 512
= 798 799
spec 520 82 521
spec 800 81 801
refl 794
law 803
subst 797 793 729 802 804
+ 220 325
+ 281 512
= 806 807
spec 520 255 521
spec 808 778 809
subst 792 794 730 805 810
refl 788
law 812
subst 791 787 730 811 813
+ 220 300
+ 255 512
= 815 816
spec 520 252 521
spec 817 779 818
subst 786 788 731 814 819
+ 81 723
+ 104 821
+ 73 726
+ 220 823
= 824 512
= 823 1
+ 81 722
+ 252 827
+ 73 725
+ 255 829
= 830 300
= 829 1
+ 255 202
+ 73 98
+ 281 834
= 835 325
+ 1 73
= 582 837
spec 15 81 117
spec 838 82 839
refl 833
law 841
subst 836 202 778 840 842
+ 73 325
+ 281 582
= 844 845
spec 589 255 590
spec 846 82 847
subst 832 833 779 843 848
refl 828
law 850
subst 831 827 779 849 851
+ 73 300
+ 255 582
= 853 854
spec 589 252 590
spec 855 722 856
subst 826 828 780 852 857
refl 822
law 859
subst 825 821 780 858 860
spec 634 723 640
subst 777 822 781 861 862
subst 777 781 731 820 863
refl 773
law 865
subst 776 772 731 864 866
spec 649 723 655
subst 728 773 732 867 868
subst 728 732 274 771 869
+ 271 86
+ 283 225
= 872 647
= 225 1
+ 252 255
+ 82 875
+ 255 281
+ 98 877
= 878 1
+ 82 255
+ 252 880
+ 98 281
+ 255 882
= 883 300
+ 1 98
= 374 885
spec 15 82 117
spec 886 255 887
refl 881
law 889
subst 884 880 722 888 890
+ 98 300
+ 255 374
= 892 893
spec 380 252 381
spec 894 255 895
subst 879 881 723 891 896
= 225 374
= 224 1
+ 255 252
+ 1 281
= 325 901
spec 15 255 117
spec 902 252 903
+ 255 84
+ 281 83
= 906 325
= 77 253
spec 57 74 117
spec 908 1 909
refl 905
law 911
subst 907 84 252 910 912
+ 1 83
= 224 914
* 1 118
= 119 916
spec 57 76 117
spec 917 5 918
refl 85
law 920
subst 915 83 255 919 921
subst 899 905 900 913 922
subst 899 900 875 904 923
refl 86
law 925
subst 898 85 875 924 926
subst 874 876 723 897 927
refl 871
law 929
subst 873 86 723 928 930
+ 1 225
= 226 932
+ 221 1
+ 219 512
= 934 935
spec 653 104 654
spec 936 81 937
refl 107
law 939
subst 933 106 271 938 940
subst 721 871 724 931 941
subst 721 724 274 870 942
refl 179
law 944
subst 720 107 274 943 945
subst 715 716 0 718 946
refl 711
law 948
subst 714 179 0 947 949
+ 1 243
= 244 951
= 242 1
* 279 45
* 293 45
= 955 1
* 253 45
* 278 45
+ 957 958
* 287 45
* 292 45
+ 960 961
= 962 1
+ 253 958
+ 287 961
= 965 321
= 961 1
* 254 45
* 277 45
+ 968 969
* 288 45
* 291 45
+ 971 972
= 973 1
+ 254 969
+ 288 972
= 976 323
= 972 1
* 17 45
* 276 45
+ 979 980
* 82 45
* 290 45
+ 982 983
= 984 1
+ 17 980
+ 82 983
= 987 372
= 983 1
* 99 45
* 275 45
+ 990 991
* 97 45
* 289 45
+ 993 994
= 995 1
+ 99 991
+ 97 994
= 998 436
= 994 1
* 73 45
+ 993 1001
* 228 45
* 74 45
+ 1003 1004
= 1005 1
+ 97 1001
+ 228 1004
= 1008 580
spec 47 73 117
refl 1007
law 1011
subst 1009 1001 73 1010 1012
+ 1 1004
= 1005 1014
spec 47 97 117
refl 1002
law 1017
subst 1015 993 97 1016 1018
subst 1006 1007 275 1013 1019
* 289 1
* 228 1
+ 1022 84
= 1021 1023
* 73 134
+ 1025 5
* 1026 1
* 1025 1
+ 1028 50
= 1027 1029
all 1030
spec 71 97 117
spec 1031 73 1032
spec 1024 45 1033
subst 1000 1002 275 1020 1034
refl 997
law 1036
subst 999 991 275 1035 1037
+ 1 994
= 995 1039
spec 47 99 117
refl 992
law 1042
subst 1040 990 99 1041 1043
subst 996 997 276 1038 1044
* 290 1
* 97 1
+ 1047 1021
= 1046 1048
+ 228 5
* 1050 1
+ 1022 50
= 1051 1052
all 1053
spec 71 99 117
spec 1054 275 1055
spec 1049 45 1056
subst 989 992 276 1045 1057
refl 986
law 1059
subst 988 980 276 1058 1060
+ 1 983
= 984 1062
spec 47 17 117
refl 981
law 1065
subst 1063 979 17 1064 1066
subst 985 986 277 1061 1067
* 291 1
* 82 1
+ 1070 1046
= 1069 1071
* 163 1
* 98 1
+ 1074 50
= 1073 1075
all 1076
spec 71 17 117
spec 1077 276 1078
spec 1072 45 1079
subst 978 981 277 1068 1080
refl 975
law 1082
subst 977 969 277 1081 1083
+ 1 972
= 973 1085
spec 47 254 117
refl 970
law 1088
subst 1086 968 254 1087 1089
subst 974 975 278 1084 1090
* 292 1
* 288 1
+ 1093 1069
= 1092 1094
* 82 118
+ 1096 5
* 1097 1
* 1096 1
+ 1099 50
= 1098 1100
all 1101
spec 71 254 117
spec 1102 277 1103
spec 1095 45 1104
subst 967 970 278 1091 1105
refl 964
law 1107
subst 966 958 278 1106 1108
+ 1 961
= 962 1110
spec 47 253 117
refl 959
law 1113
subst 1111 957 253 1112 1114
subst 963 964 279 1109 1115
* 293 1
* 287 1
+ 1118 1092
= 1117 1119
* 17 134
+ 1121 5
* 1122 1
* 1121 1
+ 1124 50
= 1123 1125
all 1126
spec 71 253 117
spec 1127 278 1128
spec 1120 45 1129
subst 956 959 279 1116 1130
= 242 46
= 234 1
+ 254 17
+ 253 1134
+ 276 1135
+ 288 82
+ 287 1137
+ 290 1138
= 1139 1
+ 17 275
+ 254 1141
+ 253 1142
+ 99 1143
+ 82 289
+ 288 1145
+ 287 1146
+ 97 1147
= 1148 1
+ 99 1142
+ 253 1150
+ 97 1146
+ 287 1152
= 1153 321
= 1152 1
+ 99 1141
+ 254 1156
+ 97 1145
+ 288 1158
= 1159 323
+ 97 372
+ 82 436
= 1161 1162
+ 228 8
+ 5 580
= 1164 1165
all 1166
spec 34 99 117
spec 1167 17 1168
spec 1163 275 1169
refl 1157
law 1171
subst 1160 1156 277 1170 1172
+ 97 323
+ 288 436
= 1174 1175
spec 1167 254 1168
spec 1176 1141 1177
subst 1155 1157 278 1173 1178
refl 1151
law 1180
subst 1154 1150 278 1179 1181
+ 97 321
+ 287 436
= 1183 1184
spec 1167 253 1168
spec 1185 1142 1186
subst 1149 1151 279 1182 1187
+ 275 1135
+ 99 1189
+ 289 1138
+ 97 1191
= 1192 436
= 1191 1
+ 17 73
+ 254 1195
+ 253 1196
+ 97 1197
+ 82 74
+ 288 1199
+ 287 1200
+ 228 1201
= 1202 1
+ 97 1196
+ 253 1204
+ 228 1200
+ 287 1206
= 1207 321
= 1206 1
+ 97 1195
+ 254 1210
+ 228 1199
+ 288 1212
= 1213 323
+ 228 372
+ 82 580
= 1215 1216
+ 1025 8
+ 1025 1
+ 5 1219
= 1218 1220
all 1221
spec 34 97 117
spec 1222 17 1223
spec 1217 73 1224
refl 1211
law 1226
subst 1214 1210 1141 1225 1227
+ 228 323
+ 288 580
= 1229 1230
spec 1222 254 1223
spec 1231 1195 1232
subst 1209 1211 1142 1228 1233
refl 1205
law 1235
subst 1208 1204 1142 1234 1236
+ 228 321
+ 287 580
= 1238 1239
spec 1222 253 1223
spec 1240 1196 1241
subst 1203 1205 1143 1237 1242
+ 73 1135
+ 97 1244
+ 74 1138
+ 228 1246
= 1247 580
= 1246 1
+ 73 1134
+ 253 1250
+ 74 1137
+ 287 1252
= 1253 321
= 1252 1
+ 254 204
+ 74 82
+ 288 1257
= 1258 323
+ 1 74
= 586 1260
spec 15 73 117
spec 1261 17 1262
refl 1256
law 1264
subst 1259 204 1195 1263 1265
+ 74 323
+ 288 586
= 1267 1268
+ 76 8
+ 76 1
+ 5 1271
= 1270 1272
all 1273
spec 34 73 117
spec 1274 254 1275
spec 1269 17 1276
subst 1255 1256 1196 1266 1277
refl 1251
law 1279
subst 1254 1250 1196 1278 1280
+ 74 321
+ 287 586
= 1282 1283
spec 1274 253 1275
spec 1284 1134 1285
subst 1249 1251 1197 1281 1286
refl 1245
law 1288
subst 1248 1244 1197 1287 1289
+ 289 1
+ 228 586
= 1291 1292
+ 1026 1
= 1294 1218
all 1295
spec 23 97 117
spec 1296 73 1297
spec 1293 1135 1298
subst 1194 1245 1198 1290 1299
subst 1194 1198 1143 1243 1300
refl 1190
law 1302
subst 1193 1189 1143 1301 1303
+ 290 1
+ 97 1291
= 1305 1306
+ 1050 1
= 1308 1164
all 1309
spec 23 99 117
spec 1310 275 1311
spec 1307 1135 1312
subst 1140 1190 1144 1304 1313
subst 1140 1144 279 1188 1314
+ 276 79
+ 290 233
= 1317 1305
= 233 1
+ 253 254
+ 17 1320
+ 287 288
+ 82 1322
= 1323 1
+ 17 254
+ 253 1325
+ 82 288
+ 287 1327
= 1328 321
+ 1 82
= 372 1330
spec 15 17 117
spec 1331 254 1332
refl 1326
law 1334
subst 1329 1325 1134 1333 1335
+ 82 321
+ 287 372
= 1337 1338
+ 98 8
+ 5 374
= 1340 1341
all 1342
spec 34 17 117
spec 1343 253 1344
spec 1339 254 1345
subst 1324 1326 1135 1336 1346
= 233 372
= 232 1
+ 254 253
+ 1 288
= 323 1351
spec 15 254 117
spec 1352 253 1353
+ 254 77
+ 288 123
= 1356 323
spec 917 1 918
refl 1355
law 1359
subst 1357 77 253 1358 1360
+ 1 123
= 232 1362
spec 908 5 909
refl 78
law 1365
subst 1363 75 254 1364 1366
subst 1349 1355 1350 1361 1367
subst 1349 1350 1320 1354 1368
refl 79
law 1370
subst 1348 78 1320 1369 1371
subst 1319 1321 1135 1347 1372
refl 1316
law 1374
subst 1318 79 1135 1373 1375
+ 1 233
= 234 1377
= 230 1
+ 99 97
+ 1380 73
+ 97 228
+ 1382 1
+ 97 580
= 1383 1384
spec 1310 97 1311
spec 1385 73 1386
= 230 1260
+ 1 228
= 580 1389
spec 15 97 117
spec 1390 99 1391
refl 101
law 1393
subst 1388 100 1380 1392 1394
subst 1379 1381 276 1387 1395
refl 102
law 1397
subst 1378 101 276 1396 1398
subst 1133 1316 1136 1376 1399
subst 1133 1136 279 1315 1400
refl 178
law 1402
subst 1132 102 279 1401 1403
subst 953 954 279 1131 1404
subst 952 178 279 1405 247
subst 707 711 708 950 1406
subst 707 708 279 710 1407
refl 704
law 1409
subst 706 180 279 1408 1410
+ 1 244
= 267 1412
= 197 1
+ 82 105
+ 255 1415
+ 252 1416
+ 81 1417
+ 98 221
+ 281 1419
+ 255 1420
+ 73 1421
= 1422 1
+ 81 1416
+ 252 1424
+ 73 1420
+ 255 1426
= 1427 300
= 1426 1
+ 81 1415
+ 255 1430
+ 73 1419
+ 281 1432
= 1433 325
= 1432 1
+ 81 105
+ 82 1436
+ 73 221
+ 98 1438
= 1439 374
= 1438 1
+ 81 104
+ 103 1442
+ 73 220
+ 219 1444
= 1445 438
spec 838 104 839
refl 1443
law 1448
subst 1446 1442 270 1447 1449
+ 73 438
+ 219 582
= 1451 1452
spec 589 103 590
spec 1453 104 1454
subst 1441 1443 271 1450 1455
refl 1437
law 1457
subst 1440 1436 271 1456 1458
+ 73 374
+ 98 582
= 1460 1461
spec 589 82 590
spec 1462 105 1463
subst 1435 1437 272 1459 1464
refl 1431
law 1466
subst 1434 1430 272 1465 1467
spec 846 1415 847
subst 1429 1431 273 1468 1469
refl 1425
law 1471
subst 1428 1424 273 1470 1472
spec 855 1416 856
subst 1423 1425 274 1473 1474
= 197 582
= 196 1
+ 255 105
+ 252 1478
+ 82 1479
+ 281 221
+ 255 1481
+ 98 1482
= 1483 1
+ 82 1478
+ 252 1485
+ 98 1481
+ 255 1487
= 1488 300
+ 98 325
+ 281 374
= 1490 1491
spec 380 255 381
spec 1492 105 1493
refl 1486
law 1495
subst 1489 1485 1416 1494 1496
spec 894 1478 895
subst 1484 1486 1417 1497 1498
= 196 374
= 195 1
+ 255 103
+ 252 104
+ 1502 1503
+ 281 219
+ 255 220
+ 1505 1506
= 1507 1
+ 252 105
+ 255 1509
+ 281 300
+ 255 325
= 1511 1512
spec 333 252 334
spec 1513 105 1514
+ 103 1503
+ 255 1516
+ 219 1506
+ 281 1518
= 1519 325
spec 768 104 769
refl 1517
law 1522
subst 1520 1516 1509 1521 1523
+ 1505 1
= 1525 758
spec 683 103 684
spec 1526 1503 1527
subst 1508 1517 1510 1524 1528
subst 1508 1510 1479 1515 1529
+ 1502 172
+ 1505 194
= 1532 1525
= 194 1
+ 1 96
* 74 1535
+ 5 81
* 76 1537
= 1538 1
* 74 96
+ 84 1540
* 76 81
+ 83 1542
= 1543 1
+ 252 1540
+ 255 1542
= 1546 300
spec 908 96 909
refl 1545
law 1549
subst 1547 1540 104 1548 1550
+ 1 1542
= 1543 1552
refl 1541
law 1554
subst 1553 84 252 910 1555
subst 1544 1545 1503 1551 1556
* 76 8
+ 83 77
= 1558 1559
* 118 8
+ 123 119
= 1561 1562
all 1563
spec 65 74 117
spec 1564 1 1565
spec 1560 96 1566
subst 1539 1541 1503 1557 1567
= 194 77
+ 81 1
+ 1 81
= 1570 1571
spec 15 96 117
spec 1572 1 1573
refl 172
law 1575
subst 1569 166 1535 1574 1576
subst 1534 1536 1503 1568 1577
refl 1531
law 1579
subst 1533 172 1503 1578 1580
+ 1 194
= 195 1582
= 155 1
+ 5 98
* 76 1585
+ 17 96
* 118 1587
= 1588 1
* 76 98
+ 83 1590
* 118 96
+ 223 1592
= 1593 1
+ 255 1590
+ 281 1592
= 1596 325
spec 917 98 918
refl 1595
law 1599
subst 1597 1590 103 1598 1600
+ 1 1592
= 1593 1602
refl 1591
law 1604
subst 1603 83 255 919 1605
subst 1594 1595 1502 1601 1606
* 118 25
+ 223 119
= 1608 1609
* 134 8
+ 139 135
= 1611 1612
all 1613
spec 65 76 117
spec 1614 5 1615
spec 1610 98 1616
subst 1589 1591 1502 1607 1617
= 155 119
= 166 1535
spec 15 98 117
spec 1620 5 1621
refl 171
law 1623
subst 1619 163 1585 1622 1624
subst 1584 1586 1502 1618 1625
refl 173
law 1627
subst 1583 171 1502 1626 1628
subst 1501 1531 1504 1581 1629
subst 1501 1504 1479 1530 1630
refl 174
law 1632
subst 1500 173 1479 1631 1633
subst 1477 1480 1417 1499 1634
refl 175
law 1636
subst 1476 174 1417 1635 1637
subst 1414 1418 274 1475 1638
refl 239
law 1640
subst 1413 175 274 1639 1641
subst 269 704 280 1411 1642
subst 269 280 266 703 1643
subst 268 239 266 1644 1641
+ 279 274
+ 293 286
= 1647 1
+ 252 264
+ 253 1649
+ 287 300
+ 255 321
= 1651 1652
+ 1121 8
+ 1121 1
+ 5 1655
= 1654 1656
all 1657
spec 34 253 117
spec 1658 252 1659
spec 1653 264 1660
+ 278 274
+ 253 1662
+ 292 286
+ 287 1664
= 1665 321
= 1664 1
+ 252 263
+ 254 1668
+ 288 300
+ 255 323
= 1670 1671
+ 1096 8
+ 1096 1
+ 5 1674
= 1673 1675
all 1676
spec 34 254 117
spec 1677 252 1678
spec 1672 263 1679
+ 277 274
+ 254 1681
+ 291 286
+ 288 1683
= 1684 323
= 1683 1
+ 255 261
+ 252 1687
+ 17 1688
+ 281 311
+ 255 1690
+ 82 1691
= 1692 1
+ 17 1687
+ 252 1694
+ 82 1690
+ 255 1696
= 1697 300
+ 82 325
+ 281 372
= 1699 1700
spec 1343 255 1344
spec 1701 261 1702
refl 1695
law 1704
subst 1698 1694 263 1703 1705
+ 82 300
+ 255 372
= 1707 1708
spec 1343 252 1344
spec 1709 1687 1710
subst 1693 1695 1668 1706 1711
+ 276 274
+ 17 1713
+ 290 286
+ 82 1715
= 1716 372
= 1715 1
+ 82 259
+ 255 1719
+ 252 1720
+ 99 1721
+ 98 309
+ 281 1723
+ 255 1724
+ 97 1725
= 1726 1
+ 99 1720
+ 252 1728
+ 97 1724
+ 255 1730
= 1731 300
= 1730 1
+ 99 1719
+ 255 1734
+ 97 1723
+ 281 1736
= 1737 325
+ 97 374
+ 98 436
= 1739 1740
spec 1167 82 1168
spec 1741 259 1742
refl 1735
law 1744
subst 1738 1734 261 1743 1745
+ 97 325
+ 281 436
= 1747 1748
spec 1167 255 1168
spec 1749 1719 1750
subst 1733 1735 1687 1746 1751
refl 1729
law 1753
subst 1732 1728 1687 1752 1754
+ 97 300
+ 255 436
= 1756 1757
spec 1167 252 1168
spec 1758 1720 1759
subst 1727 1729 1688 1755 1760
+ 275 274
+ 99 1762
+ 289 286
+ 97 1764
= 1765 436
= 1764 1
+ 104 256
+ 103 1768
+ 82 1769
+ 255 1770
+ 252 1771
+ 97 1772
+ 220 306
+ 219 1774
+ 98 1775
+ 281 1776
+ 255 1777
+ 228 1778
= 1779 1
+ 97 1771
+ 252 1781
+ 228 1777
+ 255 1783
= 1784 300
= 1783 1
+ 97 1770
+ 255 1787
+ 228 1776
+ 281 1789
= 1790 325
= 1789 1
+ 97 1769
+ 82 1793
+ 228 1775
+ 98 1795
= 1796 374
= 1795 1
+ 97 1768
+ 103 1799
+ 228 1774
+ 219 1801
= 1802 438
+ 228 512
+ 220 580
= 1804 1805
spec 1222 104 1223
spec 1806 256 1807
refl 1800
law 1809
subst 1803 1799 258 1808 1810
+ 228 438
+ 219 580
= 1812 1813
spec 1222 103 1223
spec 1814 1768 1815
subst 1798 1800 259 1811 1816
refl 1794
law 1818
subst 1797 1793 259 1817 1819
+ 228 374
+ 98 580
= 1821 1822
spec 1222 82 1223
spec 1823 1769 1824
subst 1792 1794 1719 1820 1825
refl 1788
law 1827
subst 1791 1787 1719 1826 1828
+ 228 325
+ 281 580
= 1830 1831
spec 1222 255 1223
spec 1832 1770 1833
subst 1786 1788 1720 1829 1834
refl 1782
law 1836
subst 1785 1781 1720 1835 1837
+ 228 300
+ 255 580
= 1839 1840
spec 1222 252 1223
spec 1841 1771 1842
subst 1780 1782 1721 1838 1843
+ 73 274
+ 97 1845
+ 74 286
+ 228 1847
= 1848 580
= 1847 1
+ 73 273
+ 252 1851
+ 74 285
+ 255 1853
= 1854 300
= 1853 1
+ 73 272
+ 255 1857
+ 74 284
+ 281 1859
= 1860 325
= 1859 1
+ 73 271
+ 82 1863
+ 74 283
+ 98 1865
= 1866 374
= 1865 1
+ 73 270
+ 103 1869
+ 74 282
+ 219 1871
= 1872 438
= 1871 1
+ 73 81
+ 104 1875
+ 74 73
+ 220 1877
= 1878 512
spec 1261 81 1262
refl 1876
law 1881
subst 1879 1875 256 1880 1882
+ 74 512
+ 220 586
= 1884 1885
spec 1274 104 1275
spec 1886 81 1887
subst 1874 1876 1768 1883 1888
refl 1870
law 1890
subst 1873 1869 1768 1889 1891
+ 74 438
+ 219 586
= 1893 1894
spec 1274 103 1275
spec 1895 270 1896
subst 1868 1870 1769 1892 1897
refl 1864
law 1899
subst 1867 1863 1769 1898 1900
+ 74 374
+ 98 586
= 1902 1903
spec 1274 82 1275
spec 1904 271 1905
subst 1862 1864 1770 1901 1906
refl 1858
law 1908
subst 1861 1857 1770 1907 1909
+ 74 325
+ 281 586
= 1911 1912
spec 1274 255 1275
spec 1913 272 1914
subst 1856 1858 1771 1910 1915
refl 1852
law 1917
subst 1855 1851 1771 1916 1918
+ 74 300
+ 255 586
= 1920 1921
spec 1274 252 1275
spec 1922 273 1923
subst 1850 1852 1772 1919 1924
refl 1846
law 1926
subst 1849 1845 1772 1925 1927
spec 1293 274 1298
subst 1767 1846 1773 1928 1929
subst 1767 1773 1721 1844 1930
refl 1763
law 1932
subst 1766 1762 1721 1931 1933
spec 1307 274 1312
subst 1718 1763 1722 1934 1935
subst 1718 1722 1688 1761 1936
refl 1714
law 1938
subst 1717 1713 1688 1937 1939
+ 291 1
+ 82 1305
= 1941 1942
+ 163 1
= 1944 1340
all 1945
spec 23 17 117
spec 1946 276 1947
spec 1943 274 1948
subst 1686 1714 1689 1940 1949
subst 1686 1689 1668 1712 1950
refl 1682
law 1952
subst 1685 1681 1668 1951 1953
+ 292 1
+ 288 1941
= 1955 1956
+ 1097 1
= 1958 1673
all 1959
spec 23 254 117
spec 1960 277 1961
spec 1957 274 1962
subst 1667 1682 1669 1954 1963
subst 1667 1669 1649 1680 1964
refl 1663
law 1966
subst 1666 1662 1649 1965 1967
+ 287 1955
= 713 1969
+ 1122 1
= 1971 1654
all 1972
spec 23 253 117
spec 1973 278 1974
spec 1970 274 1975
subst 1648 1663 1650 1968 1976
subst 1648 1650 266 1661 1977
+ 279 183
+ 293 236
= 1980 713
= 236 1
+ 274 0
add0 274
law 1984
+ 274 182
+ 286 235
= 1987 692
= 235 1
* 279 0
mul0 279
law 1991
= 235 719
refl 182
law 1994
subst 1993 102 279 1401 1995
subst 1989 1990 0 1992 1996
refl 1986
law 1998
subst 1988 182 0 1997 1999
+ 1 235
= 236 2001
= 227 1
* 274 45
* 286 45
= 2005 1
* 252 45
* 273 45
+ 2007 2008
* 255 45
* 285 45
+ 2010 2011
= 2012 1
+ 252 2008
+ 255 2011
= 2015 300
= 2011 1
* 272 45
+ 2010 2018
* 281 45
* 284 45
+ 2020 2021
= 2022 1
+ 255 2018
+ 281 2021
= 2025 325
= 2021 1
* 271 45
+ 982 2028
* 98 45
* 283 45
+ 2030 2031
= 2032 1
+ 82 2028
+ 98 2031
= 2035 374
= 2031 1
* 103 45
* 270 45
+ 2038 2039
* 219 45
* 282 45
+ 2041 2042
= 2043 1
+ 103 2039
+ 219 2042
= 2046 438
= 2042 1
* 104 45
* 81 45
+ 2049 2050
* 220 45
+ 2052 1001
= 2053 1
+ 104 2050
+ 220 1001
= 2056 512
spec 47 81 117
refl 2055
law 2059
subst 2057 2050 81 2058 2060
+ 1 1001
= 2053 2062
spec 47 104 117
refl 2051
law 2065
subst 2063 2049 104 2064 2066
subst 2054 2055 270 2061 2067
* 282 1
* 220 1
* 73 1
+ 2070 2071
= 2069 2072
* 635 1
* 515 1
+ 2075 50
= 2074 2076
all 2077
spec 71 104 117
spec 2078 81 2079
spec 2073 45 2080
subst 2048 2051 270 2068 2081
refl 2045
law 2083
subst 2047 2039 270 2082 2084
+ 1 2042
= 2043 2086
spec 47 103 117
refl 2040
law 2089
subst 2087 2038 103 2088 2090
subst 2044 2045 271 2085 2091
* 283 1
* 219 1
+ 2094 2069
= 2093 2095
* 650 1
* 441 1
+ 2098 50
= 2097 2099
all 2100
spec 71 103 117
spec 2101 270 2102
spec 2096 45 2103
subst 2037 2040 271 2092 2104
refl 2034
law 2106
subst 2036 2028 271 2105 2107
+ 1 2031
= 2032 2109
spec 47 82 117
refl 2029
law 2112
subst 2110 982 82 2111 2113
subst 2033 2034 272 2108 2114
* 284 1
+ 1074 2093
= 2116 2117
* 665 1
* 96 1
+ 2120 50
= 2119 2121
all 2122
spec 71 82 117
spec 2123 271 2124
spec 2118 45 2125
subst 2027 2029 272 2115 2126
refl 2024
law 2128
subst 2026 2018 272 2127 2129
+ 1 2021
= 2022 2131
spec 47 255 117
refl 2019
law 2134
subst 2132 2010 255 2133 2135
subst 2023 2024 273 2130 2136
* 285 1
* 281 1
+ 2139 2116
= 2138 2140
* 680 1
* 328 1
+ 2143 50
= 2142 2144
all 2145
spec 71 255 117
spec 2146 272 2147
spec 2141 45 2148
subst 2017 2019 273 2137 2149
refl 2014
law 2151
subst 2016 2008 273 2150 2152
+ 1 2011
= 2012 2154
spec 47 252 117
refl 2009
law 2157
subst 2155 2007 252 2156 2158
subst 2013 2014 274 2153 2159
* 286 1
* 255 1
+ 2162 2138
= 2161 2163
* 695 1
+ 2139 50
= 2165 2166
all 2167
spec 71 252 117
spec 2168 273 2169
spec 2164 45 2170
subst 2006 2009 274 2160 2171
= 227 46
refl 181
law 2174
subst 2173 107 274 943 2175
subst 2003 2004 274 2172 2176
refl 183
law 2178
subst 2002 181 274 2177 2179
subst 1982 1986 1983 2000 2180
subst 1982 1983 274 1985 2181
refl 1979
law 2183
subst 1981 183 274 2182 2184
+ 1 236
= 237 2186
= 192 1
+ 17 1380
+ 254 2189
+ 253 2190
+ 73 2191
+ 82 1382
+ 288 2193
+ 287 2194
+ 74 2195
= 2196 1
+ 73 2190
+ 253 2198
+ 74 2194
+ 287 2200
= 2201 321
= 2200 1
+ 73 2189
+ 254 2204
+ 74 2193
+ 288 2206
= 2207 323
= 2206 1
+ 73 1380
+ 17 2210
+ 74 1382
+ 82 2212
= 2213 372
= 2212 1
+ 73 97
+ 99 2216
+ 74 228
+ 97 2218
= 2219 436
spec 1261 97 1262
refl 2217
law 2222
subst 2220 2216 275 2221 2223
+ 74 436
+ 97 586
= 2225 2226
spec 1274 99 1275
spec 2227 97 2228
subst 2215 2217 276 2224 2229
refl 2211
law 2231
subst 2214 2210 276 2230 2232
+ 74 372
+ 82 586
= 2234 2235
spec 1274 17 1275
spec 2236 1380 2237
subst 2209 2211 277 2233 2238
refl 2205
law 2240
subst 2208 2204 277 2239 2241
spec 1269 2189 1276
subst 2203 2205 278 2242 2243
refl 2199
law 2245
subst 2202 2198 278 2244 2246
spec 1284 2190 1285
subst 2197 2199 279 2247 2248
= 192 586
= 191 1
+ 254 1380
+ 253 2252
+ 17 2253
+ 288 1382
+ 287 2255
+ 82 2256
= 2257 1
+ 17 2252
+ 253 2259
+ 82 2255
+ 287 2261
= 2262 321
+ 82 323
+ 288 372
= 2264 2265
spec 1343 254 1344
spec 2266 1380 2267
refl 2260
law 2269
subst 2263 2259 2190 2268 2270
spec 1339 2252 1345
subst 2258 2260 2191 2271 2272
= 191 372
= 190 1
+ 254 99
+ 253 97
+ 2276 2277
+ 288 97
+ 287 228
+ 2279 2280
= 2281 1
+ 253 1380
+ 254 2283
+ 288 321
+ 287 323
= 2285 2286
spec 1677 253 1678
spec 2287 1380 2288
+ 99 2277
+ 254 2290
+ 97 2280
+ 288 2292
= 2293 323
spec 1185 97 1186
refl 2291
law 2296
subst 2294 2290 2283 2295 2297
+ 2279 1
= 2299 1175
spec 1960 99 1961
spec 2300 2277 2301
subst 2282 2291 2284 2298 2302
subst 2282 2284 2253 2289 2303
+ 2276 167
+ 2279 189
= 2306 2299
= 189 1
* 76 1535
* 118 1537
= 2310 1
* 76 96
+ 77 2312
* 118 81
+ 123 2314
= 2315 1
+ 253 2312
+ 287 2314
= 2318 321
spec 917 96 918
refl 2317
law 2321
subst 2319 2312 97 2320 2322
+ 1 2314
= 2315 2324
refl 2313
law 2326
subst 2325 77 253 1358 2327
subst 2316 2317 2277 2323 2328
spec 1614 1 1615
spec 1563 96 2330
subst 2311 2313 2277 2329 2331
= 189 119
refl 167
law 2334
subst 2333 166 1535 1574 2335
subst 2308 2309 2277 2332 2336
refl 2305
law 2338
subst 2307 167 2277 2337 2339
+ 1 189
= 190 2341
= 151 1
* 74 1585
* 76 1587
= 2345 1
* 74 98
+ 75 2347
+ 231 2312
= 2349 1
+ 254 2347
+ 288 2312
= 2352 323
spec 908 98 909
refl 2351
law 2355
subst 2353 2347 99 2354 2356
+ 1 2312
= 2349 2358
refl 2348
law 2360
subst 2359 75 254 1364 2361
subst 2350 2351 2276 2357 2362
* 76 25
+ 231 77
= 2364 2365
spec 1564 5 1565
spec 2366 98 2367
subst 2346 2348 2276 2363 2368
= 151 77
refl 165
law 2371
subst 2370 163 1585 1622 2372
subst 2343 2344 2276 2369 2373
refl 168
law 2375
subst 2342 165 2276 2374 2376
subst 2275 2305 2278 2340 2377
subst 2275 2278 2253 2304 2378
refl 169
law 2380
subst 2274 168 2253 2379 2381
subst 2251 2254 2191 2273 2382
refl 170
law 2384
subst 2250 169 2191 2383 2385
subst 2188 2192 279 2249 2386
refl 185
law 2388
subst 2187 170 279 2387 2389
subst 238 1979 1646 2185 2390
subst 238 1646 266 1978 2391
subst 238 266 239 1645 2392
subst 238 239 186 251 2393
mp 187 218 2394
intro 2395
+ 46 243
+ 227 719
= 2397 2398
= 1 234
subst 2400 102 107 117 1398
+ 181 179
refl 2402
law 2403
subst 2399 107 102 2401 2404
mp 184 2396 2405
mp 176 177 2406
intro 2407
mp 162 164 2408
intro 2409
mp 149 117 2410
intro 2411
gen 2412
mp 110 117 2413
intro 2414
dne 2415
mp 133 117 2416
intro 2417
gen 2418
mp 113 117 2419
intro 2420
dne 2421
intro 2422
mp 116 117 2423
+ 230 121
+ 222 125
= 2425 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
+ 1025 228
+ 2434 76
+ 2435 137
+ 441 515
+ 2437 74
+ 2438 141
= 2436 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
+ 81 17
* 76 2447
+ 2448 119
+ 82 2449
+ 230 2450
* 118 2447
+ 2452 77
+ 98 2453
+ 222 2454
= 2451 2455
imp 2456 89
all 2457
imp 2458 89
spec 2444 665 117
* 74 665
* 76 374
+ 2461 2462
+ 17 2463
+ 101 2464
* 76 665
* 74 374
+ 2466 2467
+ 82 2468
+ 106 2469
= 2465 2470
spec 2457 374 117
* 80 45
* 87 0
+ 2473 2474
* 87 45
* 80 0
+ 2476 2477
= 2475 2478
+ 2465 2478
+ 2470 2478
= 2480 2481
* 118 665
+ 2448 2483
+ 82 2484
+ 230 2485
+ 2486 1
+ 2452 2466
+ 98 2488
+ 222 2489
+ 2490 1
= 2487 2491
= 2486 2490
imp 2492 2493
+ 73 82
* 118 2495
* 134 2447
+ 2496 2497
+ 98 2498
+ 2435 2499
+ 2500 1
= 2501 8
= 2500 5
imp 2502 2503
all 2504
spec 40 2465 117
spec 2505 2470 2506
spec 2494 2478 2507
mp 2482 2508 117
intro 2509
+ 73 225
* 2511 45
+ 74 233
* 2513 0
+ 2512 2514
+ 2486 2515
= 2516 1
+ 2470 2475
+ 2490 2515
= 2491 2519
* 2513 45
* 2511 0
+ 2521 2522
= 1 2523
refl 2475
law 2525
subst 2524 2475 2478 117 2526
refl 2481
law 2528
subst 2520 2478 2475 2527 2529
+ 2490 2523
= 1 2531
= 2531 1
+ 97 81
+ 104 2534
+ 103 2535
+ 99 2536
+ 82 2537
+ 255 2538
+ 252 2539
+ 2540 1197
+ 228 73
+ 220 2542
+ 219 2543
+ 97 2544
+ 98 2545
+ 281 2546
+ 255 2547
+ 2548 1201
= 2549 1
+ 2539 1197
+ 252 2551
+ 2547 1201
+ 255 2553
= 2554 300
= 2553 1
+ 2538 1197
+ 255 2557
+ 2546 1201
+ 281 2559
= 2560 325
= 2559 1
+ 2537 1197
+ 82 2563
+ 2545 1201
+ 98 2565
= 2566 374
= 2565 1
+ 17 259
+ 254 2569
+ 253 2570
+ 99 2571
+ 82 309
+ 288 2573
+ 287 2574
+ 97 2575
= 2576 1
+ 99 2570
+ 253 2578
+ 97 2574
+ 287 2580
= 2581 321
= 2580 1
+ 99 2569
+ 254 2584
+ 97 2573
+ 288 2586
= 2587 323
spec 1163 259 1169
refl 2585
law 2590
subst 2588 2584 352 2589 2591
spec 1176 2569 1177
subst 2583 2585 353 2592 2593
refl 2579
law 2595
subst 2582 2578 353 2594 2596
spec 1185 2570 1186
subst 2577 2579 354 2597 2598
+ 2536 1197
+ 99 2600
+ 2544 1201
+ 97 2602
= 2603 436
= 2602 1
+ 17 258
+ 254 2606
+ 253 2607
+ 103 2608
+ 82 308
+ 288 2610
+ 287 2611
+ 219 2612
= 2613 1
+ 103 2607
+ 253 2615
+ 219 2611
+ 287 2617
= 2618 321
= 2617 1
+ 103 2606
+ 254 2621
+ 219 2610
+ 288 2623
= 2624 323
spec 455 258 456
refl 2622
law 2627
subst 2625 2621 2569 2626 2628
spec 464 2606 465
subst 2620 2622 2570 2629 2630
refl 2616
law 2632
subst 2619 2615 2570 2631 2633
spec 473 2607 474
subst 2614 2616 2571 2634 2635
+ 2535 1197
+ 103 2637
+ 2543 1201
+ 219 2639
= 2640 438
= 2639 1
+ 17 257
+ 254 2643
+ 253 2644
+ 104 2645
+ 82 307
+ 288 2647
+ 287 2648
+ 220 2649
= 2650 1
+ 104 2644
+ 253 2652
+ 220 2648
+ 287 2654
= 2655 321
= 2654 1
+ 104 2643
+ 254 2658
+ 220 2647
+ 288 2660
= 2661 323
spec 529 257 530
refl 2659
law 2664
subst 2662 2658 2606 2663 2665
spec 538 2643 539
subst 2657 2659 2607 2666 2667
refl 2653
law 2669
subst 2656 2652 2607 2668 2670
spec 547 2644 548
subst 2651 2653 2608 2671 2672
+ 2534 1197
+ 104 2674
+ 2542 1201
+ 220 2676
= 2677 512
= 2676 1
+ 17 256
+ 254 2680
+ 253 2681
+ 97 2682
+ 82 306
+ 288 2684
+ 287 2685
+ 228 2686
= 2687 1
+ 97 2681
+ 253 2689
+ 228 2685
+ 287 2691
= 2692 321
= 2691 1
+ 97 2680
+ 254 2695
+ 228 2684
+ 288 2697
= 2698 323
spec 1217 256 1224
refl 2696
law 2701
subst 2699 2695 2643 2700 2702
spec 1231 2680 1232
subst 2694 2696 2644 2703 2704
refl 2690
law 2706
subst 2693 2689 2644 2705 2707
spec 1240 2681 1241
subst 2688 2690 2645 2708 2709
+ 81 1197
+ 97 2711
+ 73 1201
+ 228 2713
= 2714 580
= 2713 1
+ 81 1196
+ 253 2717
+ 73 1200
+ 287 2719
= 2720 321
= 2719 1
+ 81 1195
+ 254 2723
+ 73 1199
+ 288 2725
= 2726 323
spec 607 73 608
refl 2724
law 2729
subst 2727 2723 2680 2728 2730
spec 616 1195 617
subst 2722 2724 2681 2731 2732
refl 2718
law 2734
subst 2721 2717 2681 2733 2735
spec 625 1196 626
subst 2716 2718 2682 2736 2737
refl 2712
law 2739
subst 2715 2711 2682 2738 2740
+ 2542 1
= 2742 583
spec 1296 81 1297
spec 2743 1197 2744
subst 2679 2712 2683 2741 2745
subst 2679 2683 2645 2710 2746
refl 2675
law 2748
subst 2678 2674 2645 2747 2749
+ 2543 1
+ 220 2742
= 2751 2752
spec 638 2534 639
spec 2753 1197 2754
subst 2642 2675 2646 2750 2755
subst 2642 2646 2608 2673 2756
refl 2638
law 2758
subst 2641 2637 2608 2757 2759
+ 2544 1
+ 219 2751
= 2761 2762
spec 653 2535 654
spec 2763 1197 2764
subst 2605 2638 2609 2760 2765
subst 2605 2609 2571 2636 2766
refl 2601
law 2768
subst 2604 2600 2571 2767 2769
+ 2545 1
+ 97 2761
= 2771 2772
spec 1310 2536 1311
spec 2773 1197 2774
subst 2568 2601 2572 2770 2775
subst 2568 2572 354 2599 2776
refl 2564
law 2778
subst 2567 2563 354 2777 2779
+ 2546 1
+ 98 2771
= 2781 2782
spec 668 2537 669
spec 2783 1197 2784
subst 2562 2564 355 2780 2785
subst 2562 355 304 401 2786
refl 2558
law 2788
subst 2561 2557 304 2787 2789
+ 2547 1
+ 281 2781
= 2791 2792
spec 683 2538 684
spec 2793 1197 2794
subst 2556 2558 305 2790 2795
subst 2556 305 265 345 2796
refl 2552
law 2798
subst 2555 2551 265 2797 2799
+ 2548 1
+ 255 2791
= 2801 2802
spec 699 2539 700
spec 2803 1197 2804
subst 2550 2552 266 2800 2805
+ 2540 2475
+ 2548 2523
= 2808 2801
= 2523 1
+ 1197 0
add0 1197
law 2812
+ 1197 2474
+ 1201 2522
+ 1201 1
= 2815 2816
= 2522 1
* 780 0
mul0 780
law 2820
= 2522 719
= 2511 1
= 2511 582
refl 87
law 2825
subst 2824 86 723 928 2826
subst 2823 821 780 858 2827
refl 2474
law 2829
subst 2822 87 780 2828 2830
subst 2818 2819 0 2821 2831
refl 2814
law 2833
subst 2817 2474 0 2832 2834
+ 1 2522
= 2523 2836
= 2521 1
* 1197 45
* 1201 45
= 2840 1
* 1196 45
+ 957 2842
* 1200 45
+ 960 2844
= 2845 1
+ 253 2842
+ 287 2844
= 2848 321
= 2844 1
* 1195 45
+ 968 2851
* 1199 45
+ 971 2853
= 2854 1
+ 254 2851
+ 288 2853
= 2857 323
= 2853 1
+ 979 1001
+ 982 1004
= 2861 1
+ 17 1001
+ 82 1004
= 2864 372
refl 2863
law 2866
subst 2865 1001 73 1010 2867
= 2861 1014
refl 2860
law 2870
subst 2869 979 17 1064 2871
subst 2862 2863 1195 2868 2872
* 1199 1
+ 1070 84
= 2874 2875
spec 1077 73 1078
spec 2876 45 2877
subst 2859 2860 1195 2873 2878
refl 2856
law 2880
subst 2858 2851 1195 2879 2881
+ 1 2853
= 2854 2883
refl 2852
law 2885
subst 2884 968 254 1087 2886
subst 2855 2856 1196 2882 2887
* 1200 1
+ 1093 2874
= 2889 2890
spec 1102 1195 1103
spec 2891 45 2892
subst 2850 2852 1196 2888 2893
refl 2847
law 2895
subst 2849 2842 1196 2894 2896
+ 1 2844
= 2845 2898
refl 2843
law 2900
subst 2899 957 253 1112 2901
subst 2846 2847 1197 2897 2902
* 1201 1
+ 1118 2889
= 2904 2905
spec 1127 1196 1128
spec 2906 45 2907
subst 2841 2843 1197 2903 2908
= 2521 46
= 2513 1
= 2513 586
refl 80
law 2913
subst 2912 79 1135 1373 2914
subst 2911 1244 1197 1287 2915
refl 2473
law 2917
subst 2910 80 1197 2916 2918
subst 2838 2839 1197 2909 2919
subst 2837 2473 1197 2920 2526
subst 2810 2814 2811 2835 2921
subst 2810 2811 1197 2813 2922
refl 2807
law 2924
subst 2809 2475 1197 2923 2925
+ 1 2523
= 2531 2927
= 2490 1
+ 82 1380
+ 255 2930
+ 252 2931
+ 271 2932
+ 98 1382
+ 281 2934
+ 255 2935
+ 283 2936
= 2937 1
+ 99 2535
+ 82 2939
+ 255 2940
+ 252 2941
+ 103 2942
+ 97 2543
+ 98 2944
+ 281 2945
+ 255 2946
+ 219 2947
= 2948 1
+ 103 2941
+ 252 2950
+ 219 2946
+ 255 2952
= 2953 300
= 2952 1
+ 103 2940
+ 255 2956
+ 219 2945
+ 281 2958
= 2959 325
= 2958 1
+ 103 2939
+ 82 2962
+ 219 2944
+ 98 2964
= 2965 374
spec 440 2535 448
refl 2963
law 2968
subst 2966 2962 2537 2967 2969
spec 751 2939 752
subst 2961 2963 2538 2970 2971
refl 2957
law 2973
subst 2960 2956 2538 2972 2974
spec 759 2940 760
subst 2955 2957 2539 2975 2976
refl 2951
law 2978
subst 2954 2950 2539 2977 2979
spec 768 2941 769
subst 2949 2951 2540 2980 2981
+ 270 2932
+ 103 2983
+ 282 2936
+ 219 2985
= 2986 438
= 2985 1
+ 99 2534
+ 82 2989
+ 255 2990
+ 252 2991
+ 104 2992
+ 97 2542
+ 98 2994
+ 281 2995
+ 255 2996
+ 220 2997
= 2998 1
+ 104 2991
+ 252 3000
+ 220 2996
+ 255 3002
= 3003 300
= 3002 1
+ 104 2990
+ 255 3006
+ 220 2995
+ 281 3008
= 3009 325
= 3008 1
+ 104 2989
+ 82 3012
+ 220 2994
+ 98 3014
= 3015 374
spec 514 2534 522
refl 3013
law 3018
subst 3016 3012 2939 3017 3019
spec 800 2989 801
subst 3011 3013 2940 3020 3021
refl 3007
law 3023
subst 3010 3006 2940 3022 3024
spec 808 2990 809
subst 3005 3007 2941 3025 3026
refl 3001
law 3028
subst 3004 3000 2941 3027 3029
spec 817 2991 818
subst 2999 3001 2942 3030 3031
+ 81 2932
+ 104 3033
+ 73 2936
+ 220 3035
= 3036 512
= 3035 1
+ 81 2931
+ 252 3039
+ 73 2935
+ 255 3041
= 3042 300
= 3041 1
+ 81 2930
+ 255 3045
+ 73 2934
+ 281 3047
= 3048 325
= 3047 1
+ 81 1380
+ 82 3051
+ 73 1382
+ 98 3053
= 3054 374
= 3053 1
+ 81 97
+ 99 3057
+ 73 228
+ 97 3059
= 3060 436
spec 838 97 839
refl 3058
law 3063
subst 3061 3057 2534 3062 3064
spec 598 97 599
subst 3056 3058 2989 3065 3066
refl 3052
law 3068
subst 3055 3051 2989 3067 3069
spec 1462 1380 1463
subst 3050 3052 2990 3070 3071
refl 3046
law 3073
subst 3049 3045 2990 3072 3074
spec 846 2930 847
subst 3044 3046 2991 3075 3076
refl 3040
law 3078
subst 3043 3039 2991 3077 3079
spec 855 2931 856
subst 3038 3040 2992 3080 3081
refl 3034
law 3083
subst 3037 3033 2992 3082 3084
spec 634 2932 640
subst 2988 3034 2993 3085 3086
subst 2988 2993 2942 3032 3087
refl 2984
law 3089
subst 2987 2983 2942 3088 3090
spec 649 2932 655
subst 2938 2984 2943 3091 3092
subst 2938 2943 2540 2982 3093
+ 271 2469
+ 283 2489
= 3096 647
= 2489 1
+ 255 1380
+ 252 3099
+ 82 3100
+ 281 1382
+ 255 3102
+ 98 3103
= 3104 1
+ 82 3099
+ 252 3106
+ 98 3102
+ 255 3108
= 3109 300
spec 1492 1380 1493
refl 3107
law 3112
subst 3110 3106 2931 3111 3113
spec 894 3099 895
subst 3105 3107 2932 3114 3115
= 2489 374
= 2488 1
+ 255 97
+ 252 99
+ 3119 3120
+ 281 228
+ 3122 3119
= 3123 1
+ 252 1380
+ 255 3125
spec 1513 1380 1514
+ 97 3120
+ 255 3128
+ 228 3119
+ 281 3130
= 3131 325
= 3130 1
+ 252 100
+ 255 229
= 3135 300
refl 3134
law 3137
subst 3136 100 1380 1392 3138
spec 1841 99 1842
subst 3133 3134 3125 3139 3140
refl 3129
law 3142
subst 3132 3128 3125 3141 3143
+ 3122 1
= 3145 1831
spec 683 97 684
spec 3146 3120 3147
subst 3124 3129 3126 3144 3148
subst 3124 3126 3100 3127 3149
+ 3119 2467
+ 3122 2466
= 3152 3145
= 2466 1
* 74 885
+ 5 96
* 76 3156
= 3157 1
+ 84 2347
+ 83 2312
= 3160 1
+ 252 2347
+ 255 2312
= 3163 300
refl 3162
law 3165
subst 3164 2347 99 2354 3166
= 3160 2358
refl 3159
law 3169
subst 3168 84 252 910 3170
subst 3161 3162 3120 3167 3171
spec 1560 98 1566
subst 3158 3159 3120 3172 3173
= 2466 77
spec 1620 1 1621
refl 2467
law 3177
subst 3175 374 885 3176 3178
subst 3154 3155 3120 3174 3179
refl 3151
law 3181
subst 3153 2467 3120 3180 3182
+ 1 2466
= 2488 3184
= 2452 1
+ 17 81
* 118 3187
= 3188 1
+ 223 2314
= 3190 1
+ 281 2314
= 3192 325
refl 3163
law 3194
subst 3193 2312 97 2320 3195
= 3190 2324
refl 3160
law 3198
subst 3197 83 255 919 3199
subst 3191 3163 3119 3196 3200
spec 1610 96 1616
subst 3189 3160 3119 3201 3202
= 2452 119
spec 1572 5 1573
refl 2466
law 3206
subst 3204 665 3156 3205 3207
subst 3186 3157 3119 3203 3208
refl 2468
law 3210
subst 3185 2466 3119 3209 3211
subst 3118 3151 3121 3183 3212
subst 3118 3121 3100 3150 3213
refl 2469
law 3215
subst 3117 2468 3100 3214 3216
subst 3098 3101 2932 3116 3217
refl 3095
law 3219
subst 3097 2469 2932 3218 3220
+ 1 2489
= 2490 3222
refl 2470
law 3224
subst 3223 106 271 938 3225
subst 2929 3095 2933 3221 3226
subst 2929 2933 2540 3094 3227
refl 2518
law 3229
subst 2928 2470 2540 3228 3230
subst 2533 2807 2541 2926 3231
subst 2533 2541 266 2806 3232
subst 2532 2518 266 3233 3230
+ 104 275
+ 103 3235
+ 99 3236
+ 17 3237
+ 254 3238
+ 253 3239
+ 3240 780
+ 220 289
+ 219 3242
+ 97 3243
+ 82 3244
+ 288 3245
+ 287 3246
+ 3247 784
= 3248 1
+ 3239 780
+ 253 3250
+ 3246 784
+ 287 3252
= 3253 321
= 3252 1
+ 3238 780
+ 254 3256
+ 3245 784
+ 288 3258
= 3259 323
= 3258 1
+ 3237 780
+ 17 3262
+ 3244 784
+ 82 3264
= 3265 372
= 3264 1
+ 3236 780
+ 99 3268
+ 3243 784
+ 97 3270
= 3271 436
= 3270 1
+ 82 258
+ 255 3274
+ 252 3275
+ 103 3276
+ 98 308
+ 281 3278
+ 255 3279
+ 219 3280
= 3281 1
+ 103 3275
+ 252 3283
+ 219 3279
+ 255 3285
= 3286 300
= 3285 1
+ 103 3274
+ 255 3289
+ 219 3278
+ 281 3291
= 3292 325
spec 751 258 752
refl 3290
law 3295
subst 3293 3289 1719 3294 3296
spec 759 3274 760
subst 3288 3290 1720 3297 3298
refl 3284
law 3300
subst 3287 3283 1720 3299 3301
spec 768 3275 769
subst 3282 3284 1721 3302 3303
+ 3235 780
+ 103 3305
+ 3242 784
+ 219 3307
= 3308 438
= 3307 1
+ 82 257
+ 255 3311
+ 252 3312
+ 104 3313
+ 98 307
+ 281 3315
+ 255 3316
+ 220 3317
= 3318 1
+ 104 3312
+ 252 3320
+ 220 3316
+ 255 3322
= 3323 300
= 3322 1
+ 104 3311
+ 255 3326
+ 220 3315
+ 281 3328
= 3329 325
spec 800 257 801
refl 3327
law 3332
subst 3330 3326 3274 3331 3333
spec 808 3311 809
subst 3325 3327 3275 3334 3335
refl 3321
law 3337
subst 3324 3320 3275 3336 3338
spec 817 3312 818
subst 3319 3321 3276 3339 3340
+ 275 780
+ 104 3342
+ 289 784
+ 220 3344
= 3345 512
= 3344 1
+ 82 256
+ 255 3348
+ 252 3349
+ 97 3350
+ 98 306
+ 281 3352
+ 255 3353
+ 228 3354
= 3355 1
+ 97 3349
+ 252 3357
+ 228 3353
+ 255 3359
= 3360 300
= 3359 1
+ 97 3348
+ 255 3363
+ 228 3352
+ 281 3365
= 3366 325
spec 1823 256 1824
refl 3364
law 3369
subst 3367 3363 3311 3368 3370
spec 1832 3348 1833
subst 3362 3364 3312 3371 3372
refl 3358
law 3374
subst 3361 3357 3312 3373 3375
spec 1841 3349 1842
subst 3356 3358 3313 3376 3377
+ 73 780
+ 97 3379
+ 74 784
+ 228 3381
= 3382 580
= 3381 1
+ 73 779
+ 252 3385
+ 74 783
+ 255 3387
= 3388 300
= 3387 1
+ 73 778
+ 255 3391
+ 74 782
+ 281 3393
= 3394 325
= 3393 1
+ 82 1875
+ 98 1877
= 3398 374
refl 3397
law 3400
subst 3399 1875 256 1880 3401
spec 1904 81 1905
subst 3396 3397 3348 3402 3403
refl 3392
law 3405
subst 3395 3391 3348 3404 3406
spec 1913 778 1914
subst 3390 3392 3349 3407 3408
refl 3386
law 3410
subst 3389 3385 3349 3409 3411
spec 1922 779 1923
subst 3384 3386 3350 3412 3413
refl 3380
law 3415
subst 3383 3379 3350 3414 3416
spec 1293 780 1298
subst 3347 3380 3351 3417 3418
subst 3347 3351 3313 3378 3419
refl 3343
law 3421
subst 3346 3342 3313 3420 3422
+ 3242 1
+ 220 1291
= 3424 3425
spec 638 275 639
spec 3426 780 3427
subst 3310 3343 3314 3423 3428
subst 3310 3314 3276 3341 3429
refl 3306
law 3431
subst 3309 3305 3276 3430 3432
+ 3243 1
+ 219 3424
= 3434 3435
spec 653 3235 654
spec 3436 780 3437
subst 3273 3306 3277 3433 3438
subst 3273 3277 1721 3304 3439
refl 3269
law 3441
subst 3272 3268 1721 3440 3442
+ 3244 1
+ 97 3434
= 3444 3445
spec 1310 3236 1311
spec 3446 780 3447
subst 3267 3269 1722 3443 3448
subst 3267 1722 1688 1761 3449
refl 3263
law 3451
subst 3266 3262 1688 3450 3452
+ 3245 1
+ 82 3444
= 3454 3455
spec 1946 3237 1947
spec 3456 780 3457
subst 3261 3263 1689 3453 3458
subst 3261 1689 1668 1712 3459
refl 3257
law 3461
subst 3260 3256 1668 3460 3462
+ 3246 1
+ 288 3454
= 3464 3465
spec 1960 3238 1961
spec 3466 780 3467
subst 3255 3257 1669 3463 3468
subst 3255 1669 1649 1680 3469
refl 3251
law 3471
subst 3254 3250 1649 3470 3472
+ 3247 1
+ 287 3464
= 3474 3475
spec 1973 3239 1974
spec 3476 780 3477
subst 3249 3251 1650 3473 3478
subst 3249 1650 266 1661 3479
+ 3240 2478
+ 3247 2515
= 3482 3474
= 2515 1
+ 780 0
add0 780
law 3486
+ 780 2477
+ 784 2514
+ 784 1
= 3489 3490
= 2514 1
* 1197 0
mul0 1197
law 3494
= 2514 719
refl 2477
law 3497
subst 3496 80 1197 2916 3498
subst 3492 3493 0 3495 3499
refl 3488
law 3501
subst 3491 2477 0 3500 3502
+ 1 2514
= 2515 3504
= 2512 1
* 780 45
* 784 45
= 3508 1
* 779 45
+ 2007 3510
* 783 45
+ 2010 3512
= 3513 1
+ 252 3510
+ 255 3512
= 3516 300
= 3512 1
* 778 45
+ 2010 3519
* 782 45
+ 2020 3521
= 3522 1
+ 255 3519
+ 281 3521
= 3525 325
= 3521 1
+ 982 2050
+ 2030 1001
= 3529 1
+ 82 2050
+ 98 1001
= 3532 374
refl 3531
law 3534
subst 3533 2050 81 2058 3535
= 3529 2062
refl 3528
law 3538
subst 3537 982 82 2111 3539
subst 3530 3531 778 3536 3540
* 782 1
+ 1074 2071
= 3542 3543
spec 2123 81 2124
spec 3544 45 3545
subst 3527 3528 778 3541 3546
refl 3524
law 3548
subst 3526 3519 778 3547 3549
+ 1 3521
= 3522 3551
refl 3520
law 3553
subst 3552 2010 255 2133 3554
subst 3523 3524 779 3550 3555
* 783 1
+ 2139 3542
= 3557 3558
spec 2146 778 2147
spec 3559 45 3560
subst 3518 3520 779 3556 3561
refl 3515
law 3563
subst 3517 3510 779 3562 3564
+ 1 3512
= 3513 3566
refl 3511
law 3568
subst 3567 2007 252 2156 3569
subst 3514 3515 780 3565 3570
* 784 1
+ 2162 3557
= 3572 3573
spec 2168 779 2169
spec 3574 45 3575
subst 3509 3511 780 3571 3576
= 2512 46
refl 2476
law 3579
subst 3578 87 780 2828 3580
subst 3506 3507 780 3577 3581
refl 2478
law 3583
subst 3505 2476 780 3582 3584
subst 3484 3488 3485 3503 3585
subst 3484 3485 780 3487 3586
refl 3481
law 3588
subst 3483 2478 780 3587 3589
+ 1 2515
= 2516 3591
= 2486 1
+ 17 105
+ 254 3594
+ 253 3595
+ 276 3596
+ 82 221
+ 288 3598
+ 287 3599
+ 290 3600
= 3601 1
+ 17 3236
+ 254 3603
+ 253 3604
+ 99 3605
+ 82 3243
+ 288 3607
+ 287 3608
+ 97 3609
= 3610 1
+ 99 3604
+ 253 3612
+ 97 3608
+ 287 3614
= 3615 321
= 3614 1
+ 99 3603
+ 254 3618
+ 97 3607
+ 288 3620
= 3621 323
spec 1163 3236 1169
refl 3619
law 3624
subst 3622 3618 3238 3623 3625
spec 1176 3603 1177
subst 3617 3619 3239 3626 3627
refl 3613
law 3629
subst 3616 3612 3239 3628 3630
spec 1185 3604 1186
subst 3611 3613 3240 3631 3632
+ 275 3596
+ 99 3634
+ 289 3600
+ 97 3636
= 3637 436
= 3636 1
+ 104 73
+ 103 3640
+ 17 3641
+ 254 3642
+ 253 3643
+ 97 3644
+ 220 74
+ 219 3646
+ 82 3647
+ 288 3648
+ 287 3649
+ 228 3650
= 3651 1
+ 97 3643
+ 253 3653
+ 228 3649
+ 287 3655
= 3656 321
= 3655 1
+ 97 3642
+ 254 3659
+ 228 3648
+ 288 3661
= 3662 323
= 3661 1
+ 97 3641
+ 17 3665
+ 228 3647
+ 82 3667
= 3668 372
= 3667 1
+ 97 3640
+ 103 3671
+ 228 3646
+ 219 3673
= 3674 438
spec 1806 73 1807
refl 3672
law 3677
subst 3675 3671 3235 3676 3678
spec 1814 3640 1815
subst 3670 3672 3236 3679 3680
refl 3666
law 3682
subst 3669 3665 3236 3681 3683
spec 1217 3641 1224
subst 3664 3666 3603 3684 3685
refl 3660
law 3687
subst 3663 3659 3603 3686 3688
spec 1231 3642 1232
subst 3658 3660 3604 3689 3690
refl 3654
law 3692
subst 3657 3653 3604 3691 3693
spec 1240 3643 1241
subst 3652 3654 3605 3694 3695
+ 73 3596
+ 97 3697
+ 74 3600
+ 228 3699
= 3700 580
= 3699 1
+ 73 3595
+ 253 3703
+ 74 3599
+ 287 3705
= 3706 321
= 3705 1
+ 73 3594
+ 254 3709
+ 74 3598
+ 288 3711
= 3712 323
= 3711 1
+ 73 105
+ 17 3715
+ 74 221
+ 82 3717
= 3718 372
= 3717 1
+ 73 104
+ 103 3721
+ 74 220
+ 219 3723
= 3724 438
spec 1261 104 1262
refl 3722
law 3727
subst 3725 3721 3640 3726 3728
spec 1895 104 1896
subst 3720 3722 3641 3729 3730
refl 3716
law 3732
subst 3719 3715 3641 3731 3733
spec 2236 105 2237
subst 3714 3716 3642 3734 3735
refl 3710
law 3737
subst 3713 3709 3642 3736 3738
spec 1269 3594 1276
subst 3708 3710 3643 3739 3740
refl 3704
law 3742
subst 3707 3703 3643 3741 3743
spec 1284 3595 1285
subst 3702 3704 3644 3744 3745
refl 3698
law 3747
subst 3701 3697 3644 3746 3748
spec 1293 3596 1298
subst 3639 3698 3645 3749 3750
subst 3639 3645 3605 3696 3751
refl 3635
law 3753
subst 3638 3634 3605 3752 3754
spec 1307 3596 1312
subst 3602 3635 3606 3755 3756
subst 3602 3606 3240 3633 3757
+ 276 2464
+ 290 2485
= 3760 1305
= 2485 1
+ 254 105
+ 253 3763
+ 17 3764
+ 288 221
+ 287 3766
+ 82 3767
= 3768 1
+ 17 3763
+ 253 3770
+ 82 3766
+ 287 3772
= 3773 321
spec 2266 105 2267
refl 3771
law 3776
subst 3774 3770 3595 3775 3777
spec 1339 3763 1345
subst 3769 3771 3596 3778 3779
= 2485 372
= 2484 1
+ 254 104
+ 253 103
+ 3783 3784
+ 288 220
+ 287 219
+ 3786 3787
= 3788 1
+ 253 105
+ 254 3790
spec 2287 105 2288
+ 104 3784
+ 254 3793
+ 220 3787
+ 288 3795
= 3796 323
= 3795 1
+ 104 103
+ 253 3799
+ 220 219
+ 287 3801
= 3802 321
+ 1 220
= 512 3804
spec 15 104 117
spec 3805 103 3806
refl 3800
law 3808
subst 3803 3799 105 3807 3809
spec 547 103 548
subst 3798 3800 3790 3810 3811
refl 3794
law 3813
subst 3797 3793 3790 3812 3814
+ 3786 1
= 3816 537
spec 1960 104 1961
spec 3817 3784 3818
subst 3789 3794 3791 3815 3819
subst 3789 3791 3764 3792 3820
+ 3783 2462
+ 3786 2483
= 3823 3816
= 2483 1
* 76 885
* 118 3156
= 3827 1
+ 77 1590
+ 123 1592
= 3830 1
+ 253 1590
+ 287 1592
= 3833 321
refl 3832
law 3835
subst 3834 1590 103 1598 3836
= 3830 1602
refl 3829
law 3839
subst 3838 77 253 1358 3840
subst 3831 3832 3784 3837 3841
spec 1563 98 2330
subst 3828 3829 3784 3842 3843
= 2483 119
refl 2462
law 3846
subst 3845 374 885 3176 3847
subst 3825 3826 3784 3844 3848
refl 3822
law 3850
subst 3824 2462 3784 3849 3851
+ 1 2483
= 2484 3853
= 2448 1
* 74 3156
* 76 3187
= 3857 1
+ 75 1540
+ 231 1542
= 3860 1
+ 254 1540
+ 288 1542
= 3863 323
refl 3862
law 3865
subst 3864 1540 104 1548 3866
= 3860 1552
refl 3859
law 3869
subst 3868 75 254 1364 3870
subst 3861 3862 3783 3867 3871
spec 2366 96 2367
subst 3858 3859 3783 3872 3873
= 2448 77
refl 2461
law 3876
subst 3875 665 3156 3205 3877
subst 3855 3856 3783 3874 3878
refl 2463
law 3880
subst 3854 2461 3783 3879 3881
subst 3782 3822 3785 3852 3882
subst 3782 3785 3764 3821 3883
refl 2464
law 3885
subst 3781 2463 3764 3884 3886
subst 3762 3765 3596 3780 3887
refl 3759
law 3889
subst 3761 2464 3596 3888 3890
+ 1 2485
= 2486 3892
refl 2465
law 3894
subst 3893 101 276 1396 3895
subst 3593 3759 3597 3891 3896
subst 3593 3597 3240 3758 3897
refl 2480
law 3899
subst 3592 2465 3240 3898 3900
subst 2517 3481 3241 3590 3901
subst 2517 3241 266 3480 3902
subst 2517 266 2518 3234 3903
subst 2517 2518 2481 2530 3904
mp 2482 2510 3905
intro 3906
+ 46 2522
+ 2512 719
= 3908 3909
= 1 2513
subst 3911 80 87 117 2914
+ 2476 2474
refl 3913
law 3914
subst 3910 87 80 3912 3915
mp 2479 3907 3916
mp 2471 2472 3917
intro 3918
mp 2459 2460 3919
intro 3920
mp 2446 117 3921
intro 3922
gen 3923
mp 91 117 3924
intro 3925
dne 3926
mp 2433 117 3927
intro 3928
gen 3929
mp 94 117 3930
intro 3931
dne 3932
intro 3933
mp 115 2424 3934
intro 3935
gen 3936
gen 3937
gen 3938
gen 3939
gen 3940
gen 3941
gen 3942
gen 3943
intro 3944
+ 82 17
* 3946 5
= 3947 1
* 1 18
* 5 3946
= 3950 1
* 1 17
+ 3952 55
* 5 82
* 5 17
+ 3954 3955
= 3956 1
+ 61 55
* 82 5
+ 3959 3955
+ 3959 1
= 3960 3961
spec 57 1 117
spec 56 5 3963
refl 3958
law 3965
subst 3962 55 50 3964 3966
+ 1 3955
= 3956 3968
spec 56 17 3963
refl 3953
law 3971
subst 3969 3952 61 3970 3972
subst 3957 3958 68 3967 3973
* 5 372
+ 3954 50
= 3975 3976
spec 65 1 117
spec 64 17 3978
spec 3977 5 3979
subst 3951 3953 68 3974 3980
* 3946 1
* 1 3946
= 3982 3983
spec 57 18 117
spec 3984 1 3985
subst 3948 3949 68 3981 3986
gen 3987
gen 3988
gen 3989
mp 72 3945 3990
intro 3991
s 1
+ 5 3993
* 17 3994
* 17 3993
+ 60 3996
= 3995 3997
imp 63 3998
all 3999
+ 1 0
* 5 4001
* 5 0
+ 50 4003
= 4002 4004
ind 63
+ 5 0
* 17 4007
= 4008 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 4012 4013
* 17 0
= 1 4015
mul0 5
law 4017
refl 4003
law 4019
subst 4016 4003 0 4018 4020
refl 4011
law 4022
subst 4014 0 4003 4021 4023
= 1 4012
add0 50
law 4026
subst 4025 4011 50 4027 4023
subst 4010 4011 4004 4024 4028
= 4008 61
add0 1
law 4031
refl 4002
law 4033
subst 4030 4001 1 4032 4034
subst 4009 50 4004 4029 4035
mp 4005 4006 4036
+ 17 6
* 82 4038
= 4039 1
* 17 9
s 18
* 82 4042
= 4043 1
+ 59 17
* 82 18
+ 4046 82
= 4047 1
+ 62 17
* 82 17
+ 4050 3959
+ 4051 82
= 4052 1
+ 61 17
+ 60 4054
+ 3959 82
+ 4050 4056
+ 4050 1
= 4057 4058
* 82 6
= 1 4060
mulS 17 1
law 4062
refl 3996
law 4064
subst 4061 3996 4054 4063 4065
refl 4055
law 4067
subst 4059 4054 3996 4066 4068
+ 4051 1
+ 4050 3961
= 4070 4071
* 98 82
+ 4073 5
+ 4074 1
+ 4073 8
= 4075 4076
all 4077
spec 23 60 117
spec 4078 61 4079
spec 4072 17 4080
subst 4053 4055 3997 4069 4081
= 4047 1330
refl 4045
law 4084
subst 4083 59 62 117 4085
subst 4048 4049 3997 4082 4086
mulS 17 8
law 4088
subst 4044 4045 3997 4087 4089
= 4039 1070
addS 5 1
law 4092
refl 3995
law 4094
subst 4091 3994 9 4093 4095
subst 4040 4041 3997 4090 4096
intro 4097
gen 4098
mp 4000 4037 4099
gen 4100
gen 4101
mp 66 3992 4102
intro 4103
* 5 3993
* 3993 5
= 4105 4106
imp 56 4107
all 4108
= 719 42
ind 56
= 4003 1
* 0 5
= 1 4113
spec 43 1 117
refl 42
law 4116
subst 4114 42 0 4115 4117
mul0 1
law 4119
subst 4112 0 42 4118 4120
mp 4110 4111 4121
* 17 6
= 4123 1
+ 50 5
+ 60 17
= 4126 1
+ 55 5
* 6 17
= 1 4129
spec 53 1 117
spec 52 5 4131
refl 4106
law 4133
subst 4130 4106 4128 4132 4134
+ 1 17
= 4126 4136
refl 4125
law 4138
subst 4137 50 55 117 4139
subst 4127 4128 4106 4135 4140
mulS 5 1
law 4142
subst 4124 4125 4106 4141 4143
intro 4144
gen 4145
mp 4109 4122 4146
gen 4147
mp 58 4104 4148
intro 4149
* 6 3993
+ 4105 3993
= 4151 4152
imp 52 4153
all 4154
* 3993 0
+ 719 0
= 4156 4157
ind 52
* 6 0
= 4160 1
= 0 1
+ 4003 0
= 1 4163
add0 719
law 4165
refl 4157
law 4167
subst 4164 4157 719 4166 4168
= 1 4003
refl 719
law 4171
subst 4170 719 0 4120 4172
subst 4162 719 4157 4169 4173
mul0 3993
law 4175
subst 4161 0 4157 4174 4176
mp 4158 4159 4177
s 17
* 4179 6
= 4180 1
+ 49 6
* 4179 5
+ 4183 4179
= 4184 1
+ 51 6
+ 60 5
+ 4187 4179
= 4188 1
+ 51 5
s 4190
+ 4187 17
s 4192
= 4193 1
+ 4125 1
s 4195
+ 4126 5
s 4197
= 4198 1
+ 4125 3993
+ 4126 6
+ 1 6
= 4201 4202
= 1 4123
refl 4105
law 4205
subst 4204 4105 4125 4143 4206
refl 4200
law 4208
subst 4203 4125 4105 4207 4209
= 1 4201
addS 4125 1
law 4212
subst 4211 4200 4196 4213 4209
subst 4199 4200 4152 4210 4214
= 4193 3993
+ 4187 1
+ 4013 5
= 4217 4218
+ 4050 5
+ 4220 1
+ 4058 5
= 4221 4222
all 4223
spec 29 50 117
spec 4224 1 4225
spec 4219 5 4226
refl 4191
law 4228
subst 4216 4190 4195 4227 4229
subst 4194 4196 4152 4215 4230
addS 51 5
law 4232
subst 4189 4191 4152 4231 4233
+ 1 4179
= 4184 4235
refl 4182
law 4237
subst 4236 49 51 117 4238
subst 4185 4186 4152 4234 4239
mulS 6 1
law 4241
subst 4181 4182 4152 4240 4242
intro 4243
gen 4244
mp 4155 4178 4245
gen 4246
mp 54 4150 4247
intro 4248
* 5 45
= 4250 1
+ 719 1
+ 4003 5
= 4253 1
spec 3 1 117
= 4253 13
refl 4252
law 4257
subst 4256 719 0 4120 4258
subst 4254 2 1 4255 4259
mulS 1 0
law 4261
subst 4251 4252 1 4260 4262
gen 4263
mp 48 4249 4264
intro 4265
* 0 3993
= 4267 0
imp 43 4268
all 4269
* 0 0
= 4271 0
ind 43
mul0 0
law 4274
mp 4272 4273 4275
* 0 6
= 4277 1
+ 42 0
+ 4113 0
= 4280 1
add0 42
law 4282
subst 4281 42 0 117 4283
mulS 0 1
law 4285
subst 4278 4279 0 4284 4286
intro 4287
gen 4288
mp 4270 4276 4289
mp 44 4266 4290
intro 4291
+ 17 3993
= 4293 3994
imp 4294 37
imp 38 4295
all 4296
= 4007 4001
= 5 1
imp 4298 4299
ind 38
= 17 1
+ 17 0
= 4303 1
subst 4304 4001 1 4032 117
= 1 4303
add0 5
law 4307
refl 4007
law 4309
subst 4306 4007 5 4308 4310
subst 4302 4007 1 4305 4311
intro 4312
mp 4300 4301 4313
s 25
= 4315 9
inj 25 8
law 4317
+ 82 5
s 4319
= 4320 1
+ 82 6
= 4322 1
subst 4323 3994 9 4093 117
= 1 4322
addS 17 1
law 4326
refl 4293
law 4328
subst 4325 4293 4315 4327 4329
subst 4321 4293 9 4324 4330
mp 4316 4318 4331
mp 36 117 4332
intro 4333
intro 4334
gen 4335
mp 4297 4314 4336
gen 4337
gen 4338
mp 41 4292 4339
intro 4340
+ 82 18
= 4342 1
+ 3946 5
= 4344 1
+ 5 17
+ 4346 1
+ 17 82
+ 4348 1
+ 17 372
= 4349 4350
+ 4319 1
+ 82 8
= 4352 4353
all 4354
spec 23 5 117
spec 4355 17 4356
spec 4351 1 4357
= 4344 13
spec 1331 5 1332
refl 19
law 4361
subst 4359 18 4346 4360 4362
subst 4345 4347 31 4358 4363
= 1 4344
+ 3946 1
+ 82 25
= 4366 4367
spec 1946 5 1947
spec 4368 1 4369
subst 4365 19 20 4370 4362
subst 4343 19 31 4364 4371
gen 4372
gen 4373
gen 4374
mp 35 4341 4375
intro 4376
+ 17 13
+ 4319 17
= 1 4379
spec 1946 1 1947
spec 4354 5 4381
refl 26
law 4383
subst 4380 26 4378 4382 4384
= 4342 372
= 25 4136
spec 15 5 117
spec 4387 1 4388
refl 20
law 4390
subst 4386 8 13 4389 4391
subst 4343 4378 26 4385 4392
subst 4345 20 26 4393 4370
gen 4394
gen 4395
gen 4396
mp 30 4377 4397
intro 4398
+ 18 3993
+ 17 3994
= 4400 4401
imp 21 4402
all 4403
+ 8 0
+ 5 4001
= 4405 4406
ind 21
+ 18 0
= 4409 1
= 18 25
= 1 4007
refl 4001
law 4413
subst 4412 4001 1 4032 4414
refl 8
law 4416
subst 4411 1 4001 4415 4417
add0 8
law 4419
subst 4410 8 4406 4418 4420
mp 4407 4408 4421
+ 3946 6
= 4423 1
s 19
s 4344
= 4426 1
s 20
s 4342
= 4429 1
+ 17 9
+ 82 4042
= 4432 372
= 1 4038
refl 3994
law 4435
subst 4434 3994 9 4093 4436
refl 4431
law 4438
subst 4433 9 3994 4437 4439
= 1 4432
addS 17 8
law 4442
subst 4441 4431 4428 4443 4439
subst 4430 4431 4401 4440 4444
= 4426 3993
refl 4425
law 4447
subst 4446 19 20 117 4448
subst 4427 4428 4401 4445 4449
addS 18 1
law 4451
subst 4424 4425 4401 4450 4452
intro 4453
gen 4454
mp 4404 4422 4455
gen 4456
gen 4457
mp 24 4399 4458
intro 4459
+ 3993 5
= 3994 4461
imp 14 4462
all 4463
= 4001 2
ind 14
= 4007 1
+ 0 5
= 1 4468
refl 2
law 4470
subst 4469 2 1 4255 4471
subst 4467 1 2 4472 4032
mp 4465 4466 4473
= 4038 1
= 4042 1
s 13
+ 6 17
= 1 4478
spec 11 1 117
spec 10 5 4480
refl 4461
law 4482
subst 4479 4461 4477 4481 4483
= 4042 3993
refl 9
law 4486
subst 4485 8 13 117 4487
subst 4476 4477 4461 4484 4488
subst 4475 9 4461 4489 4093
intro 4490
gen 4491
mp 4464 4474 4492
gen 4493
mp 16 4460 4494
intro 4495
+ 6 3993
s 3994
= 4497 4498
imp 10 4499
all 4500
+ 3993 0
s 4001
= 4502 4503
ind 10
+ 6 0
= 4506 1
= 6 3993
refl 3993
law 4509
subst 4508 1 4001 4415 4510
add0 3993
law 4512
subst 4507 3993 4503 4511 4513
mp 4504 4505 4514
+ 4179 6
= 4516 1
s 7
+ 4179 5
s 4519
= 4520 1
s 9
s 4042
= 4523 3993
refl 4522
law 4525
subst 4524 9 3994 4437 4526
= 4520 3993
refl 4518
law 4529
subst 4528 7 9 117 4530
subst 4521 4522 4498 4527 4531
addS 6 1
law 4533
subst 4517 4518 4498 4532 4534
intro 4535
gen 4536
mp 4501 4515 4537
gen 4538
mp 12 4496 4539
intro 4540
+ 0 3993
= 4542 3993
imp 3 4543
all 4544
+ 0 0
= 4546 0
ind 3
add0 0
law 4549
mp 4547 4548 4550
+ 0 6
= 4552 1
s 2
s 4468
= 4555 3993
refl 4554
law 4557
subst 4556 2 1 117 4558
addS 0 1
law 4560
subst 4553 4554 3993 4559 4561
intro 4562
gen 4563
mp 4545 4551 4564
mp 4 4541 4565"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, ((((((n4 * n0) + (n5 * n1)) + n2) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((((n5 * n0) + (n4 * n1)) + n3) + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((((n4 * n0) + (n5 * n1)) + n2) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((((n5 * n0) + (n4 * n1)) + n3) + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (∃ n9 : Nat, (((((n4 * n0) + (n5 * n1)) + n2) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((((n5 * n0) + (n4 * n1)) + n3) + (n6 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((((n4 * n0) + (n5 * n1)) + n2) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((((n5 * n0) + (n4 * n1)) + n3) + (n6 + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
