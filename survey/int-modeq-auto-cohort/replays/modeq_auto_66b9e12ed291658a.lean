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
v n2
+ 26 8
+ 12 27
v n3
+ 29 15
+ 1 30
= 28 31
imp 32 19
all 33
imp 34 19
imp 35 19
all 36
imp 37 19
+ 0 27
+ 11 30
= 39 40
imp 41 19
all 42
imp 43 19
imp 44 19
all 45
imp 46 19
imp 38 47
imp 25 48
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
v n3
v n10
* 98 1
+ 84 99
+ 97 100
+ 82 101
* 98 5
+ 103 78
+ 74 104
+ 83 105
= 102 106
imp 107 90
all 108
imp 109 90
imp 110 90
all 111
imp 112 90
+ 75 101
+ 73 105
= 114 115
imp 116 90
all 117
imp 118 90
imp 119 90
all 120
imp 121 90
imp 113 122
v n11
* 124 1
+ 103 125
+ 74 126
+ 73 127
* 124 5
+ 129 99
+ 83 130
+ 82 131
= 128 132
imp 133 90
all 134
imp 135 90
imp 136 90
all 137
imp 138 90
+ 77 127
+ 75 131
= 140 141
imp 142 90
all 143
imp 144 90
imp 145 90
all 146
imp 147 90
imp 139 148
v n12
* 150 1
+ 129 151
+ 83 152
+ 98 153
* 150 5
+ 155 125
+ 82 156
+ 77 157
= 154 158
imp 159 90
all 160
imp 161 90
imp 162 90
all 163
imp 164 90
v n13
* 166 1
+ 155 167
+ 82 168
+ 124 169
* 166 5
+ 171 151
+ 73 172
+ 98 173
= 170 174
imp 175 90
all 176
imp 177 90
imp 178 90
all 179
imp 180 90
+ 74 17
* 124 182
+ 183 151
+ 83 184
+ 98 185
* 150 182
+ 187 125
+ 82 188
+ 77 189
= 186 190
imp 191 90
all 192
imp 193 90
+ 97 5
spec 179 195 96
* 98 195
* 124 25
+ 197 198
+ 74 199
+ 77 200
* 124 195
* 98 25
+ 202 203
+ 83 204
+ 75 205
= 201 206
spec 192 25 96
* 98 97
* 124 17
+ 209 210
+ 82 211
+ 77 212
* 213 45
* 124 97
* 98 17
+ 215 216
+ 73 217
+ 75 218
* 219 0
+ 214 220
* 128 45
* 132 0
+ 222 223
+ 221 224
* 219 45
* 213 0
+ 226 227
* 132 45
* 128 0
+ 229 230
+ 228 231
= 225 232
+ 201 232
+ 206 232
= 234 235
* 150 195
+ 183 237
+ 83 238
+ 98 239
+ 240 1
+ 187 202
+ 82 242
+ 77 243
+ 244 1
= 241 245
= 240 244
imp 246 247
+ 83 97
* 150 249
* 166 182
+ 250 251
+ 82 252
+ 124 253
+ 254 1
= 255 8
= 254 5
imp 256 257
all 258
spec 40 201 96
spec 259 206 260
spec 248 232 261
mp 236 262 96
intro 263
* 150 74
+ 265 215
+ 75 266
+ 77 267
* 268 45
* 124 74
* 150 97
+ 270 271
+ 73 272
+ 98 273
* 274 0
+ 269 275
* 150 17
+ 277 129
+ 82 278
+ 73 279
* 280 45
+ 210 155
+ 83 282
+ 75 283
* 284 0
+ 281 285
+ 276 286
+ 240 287
= 288 1
+ 206 225
+ 244 287
= 245 291
* 274 45
* 268 0
+ 293 294
* 284 45
* 280 0
+ 296 297
+ 295 298
= 1 299
refl 225
law 301
subst 300 225 232 96 302
refl 235
law 304
subst 292 232 225 303 305
* 1 98
* 1 124
* 5 98
* 5 124
* 17 98
* 17 124
* 97 98
* 97 124
+ 75 77
+ 73 315
+ 82 316
+ 83 317
+ 74 318
+ 314 319
+ 313 320
+ 312 321
+ 311 322
+ 310 323
+ 309 324
+ 308 325
+ 307 326
+ 244 299
= 1 328
= 328 1
+ 83 75
+ 314 331
+ 311 332
+ 310 333
+ 307 334
+ 73 77
+ 82 336
+ 74 337
+ 313 338
+ 312 339
+ 309 340
+ 308 341
+ 335 342
* 17 150
* 74 150
+ 82 77
+ 345 346
+ 314 347
+ 344 348
+ 310 349
* 5 150
* 97 150
* 74 124
+ 75 98
+ 73 354
+ 83 355
+ 353 356
+ 352 357
+ 312 358
+ 351 359
+ 350 360
= 361 1
+ 334 342
+ 307 363
+ 349 360
+ 310 365
+ 310 1
= 366 367
= 365 1
+ 309 323
+ 308 370
+ 310 371
+ 77 98
+ 75 373
+ 73 374
+ 82 375
+ 83 376
+ 345 377
+ 353 378
+ 352 379
+ 314 380
+ 312 381
+ 351 382
+ 344 383
= 384 1
+ 310 370
+ 308 386
+ 344 382
+ 351 388
+ 351 1
= 389 390
+ 312 1
+ 344 392
+ 344 1
+ 312 394
= 393 395
* 97 166
+ 397 8
+ 397 1
+ 5 399
= 398 400
all 401
spec 34 310 96
spec 402 309 403
spec 396 323 404
refl 387
law 406
subst 391 386 325 405 407
+ 344 390
+ 351 394
= 409 410
spec 402 308 403
spec 411 370 412
subst 385 387 326 408 413
+ 333 342
+ 310 415
+ 348 360
+ 344 417
= 418 394
= 417 1
+ 309 322
+ 308 421
+ 311 422
+ 312 380
+ 351 424
+ 314 425
= 426 1
+ 311 421
+ 308 428
+ 314 424
+ 351 430
= 431 390
+ 314 392
+ 314 1
+ 312 434
= 433 435
+ 345 8
+ 345 1
+ 5 438
= 437 439
all 440
spec 34 311 96
spec 441 309 442
spec 436 322 443
refl 429
law 445
subst 432 428 370 444 446
+ 314 390
+ 351 434
= 448 449
spec 441 308 442
spec 450 421 451
subst 427 429 371 447 452
+ 332 342
+ 311 454
+ 347 360
+ 314 456
= 457 434
= 456 1
+ 313 319
+ 312 460
+ 309 461
+ 308 462
+ 314 463
+ 353 377
+ 352 465
+ 312 466
+ 351 467
+ 345 468
= 469 1
+ 314 462
+ 308 471
+ 345 467
+ 351 473
= 474 390
= 473 1
+ 314 461
+ 309 477
+ 345 466
+ 312 479
= 480 392
= 479 1
+ 314 460
+ 312 483
+ 345 465
+ 352 485
+ 352 1
= 486 487
+ 353 1
+ 345 489
+ 353 438
= 490 491
* 83 166
+ 493 8
+ 493 1
+ 5 495
= 494 496
all 497
spec 34 314 96
spec 498 313 499
spec 492 319 500
refl 484
law 502
subst 488 483 321 501 503
+ 345 487
+ 352 438
= 505 506
spec 498 312 499
spec 507 460 508
subst 482 484 322 504 509
refl 478
law 511
subst 481 477 322 510 512
+ 345 392
+ 312 438
= 514 515
spec 498 309 499
spec 516 461 517
subst 476 478 421 513 518
refl 472
law 520
subst 475 471 421 519 521
+ 345 390
+ 351 438
= 523 524
spec 498 308 499
spec 525 462 526
subst 470 472 422 522 527
+ 331 342
+ 314 529
+ 346 360
+ 345 531
= 532 438
= 531 1
+ 74 317
+ 313 535
+ 312 536
+ 309 537
+ 308 538
+ 83 539
+ 83 375
+ 353 541
+ 352 542
+ 312 543
+ 351 544
+ 82 545
= 546 1
+ 83 538
+ 308 548
+ 82 544
+ 351 550
= 551 390
= 550 1
+ 83 537
+ 309 554
+ 82 543
+ 312 556
= 557 392
= 556 1
+ 83 536
+ 312 560
+ 82 542
+ 352 562
= 563 487
= 562 1
+ 83 535
+ 313 566
+ 82 541
+ 353 568
= 569 489
+ 83 1
+ 82 571
+ 82 1
+ 83 573
= 572 574
+ 73 8
+ 73 1
+ 5 577
= 576 578
all 579
spec 34 83 96
spec 580 74 581
spec 575 317 582
refl 567
law 584
subst 570 566 319 583 585
+ 82 489
+ 353 573
= 587 588
spec 580 313 581
spec 589 535 590
subst 565 567 460 586 591
refl 561
law 593
subst 564 560 460 592 594
+ 82 487
+ 352 573
= 596 597
spec 580 312 581
spec 598 536 599
subst 559 561 461 595 600
refl 555
law 602
subst 558 554 461 601 603
+ 82 392
+ 312 573
= 605 606
spec 580 309 581
spec 607 537 608
subst 553 555 462 604 609
refl 549
law 611
subst 552 548 462 610 612
+ 82 390
+ 351 573
= 614 615
spec 580 308 581
spec 616 538 617
subst 547 549 463 613 618
+ 75 342
+ 83 620
+ 77 360
+ 82 622
= 623 573
= 622 1
+ 75 341
+ 308 626
+ 77 359
+ 351 628
= 629 390
= 628 1
+ 75 340
+ 309 632
+ 77 358
+ 312 634
= 635 392
= 634 1
+ 75 339
+ 312 638
+ 77 357
+ 352 640
= 641 487
= 640 1
+ 75 338
+ 313 644
+ 77 356
+ 353 646
= 647 489
= 646 1
+ 75 337
+ 74 650
+ 77 355
+ 83 652
= 653 571
= 652 1
+ 75 336
+ 82 656
+ 77 354
+ 73 658
= 659 577
+ 75 1
+ 77 661
+ 77 1
+ 75 663
= 662 664
+ 98 8
+ 98 1
+ 5 667
= 666 668
all 669
spec 34 75 96
spec 670 73 671
spec 665 77 672
refl 657
law 674
subst 660 656 316 673 675
+ 77 577
+ 73 663
= 677 678
spec 670 82 671
spec 679 336 680
subst 655 657 317 676 681
refl 651
law 683
subst 654 650 317 682 684
+ 77 571
+ 83 663
= 686 687
spec 670 74 671
spec 688 337 689
subst 649 651 535 685 690
refl 645
law 692
subst 648 644 535 691 693
+ 77 489
+ 353 663
= 695 696
spec 670 313 671
spec 697 338 698
subst 643 645 536 694 699
refl 639
law 701
subst 642 638 536 700 702
+ 77 487
+ 352 663
= 704 705
spec 670 312 671
spec 706 339 707
subst 637 639 537 703 708
refl 633
law 710
subst 636 632 537 709 711
+ 77 392
+ 312 663
= 713 714
spec 670 309 671
spec 715 340 716
subst 631 633 538 712 717
refl 627
law 719
subst 630 626 538 718 720
+ 77 390
+ 351 663
= 722 723
spec 670 308 671
spec 724 341 725
subst 625 627 539 721 726
refl 621
law 728
subst 624 620 539 727 729
+ 346 1
+ 82 663
= 731 732
+ 73 5
+ 734 1
= 735 576
all 736
spec 23 83 96
spec 737 75 738
spec 733 342 739
subst 534 621 540 730 740
subst 534 540 463 619 741
refl 530
law 743
subst 533 529 463 742 744
+ 347 1
+ 345 731
= 746 747
+ 493 5
+ 749 1
= 750 494
all 751
spec 23 314 96
spec 752 331 753
spec 748 342 754
subst 459 530 464 745 755
subst 459 464 422 528 756
refl 455
law 758
subst 458 454 422 757 759
+ 348 1
+ 314 746
= 761 762
+ 345 5
+ 764 1
= 765 437
all 766
spec 23 311 96
spec 767 332 768
spec 763 342 769
subst 420 455 423 760 770
subst 420 423 371 453 771
refl 416
law 773
subst 419 415 371 772 774
+ 349 1
+ 344 761
= 776 777
+ 397 5
+ 779 1
= 780 398
all 781
spec 23 310 96
spec 782 333 783
spec 778 342 784
subst 369 416 372 775 785
subst 369 372 326 414 786
refl 364
law 788
subst 368 363 326 787 789
+ 350 1
+ 310 776
= 791 792
+ 344 5
+ 794 1
+ 344 8
= 795 796
all 797
spec 23 307 96
spec 798 334 799
spec 793 342 800
subst 362 364 327 790 801
+ 335 225
+ 350 299
= 804 791
= 299 1
+ 313 346
+ 312 807
+ 74 73
+ 309 809
+ 308 810
+ 808 811
+ 73 98
+ 353 813
+ 352 814
+ 312 331
+ 351 816
+ 815 817
= 818 1
+ 309 339
+ 308 820
+ 312 821
+ 312 357
+ 351 823
+ 352 824
= 825 1
+ 312 820
+ 308 827
+ 352 823
+ 351 829
= 830 390
+ 352 392
+ 312 487
= 832 833
* 74 166
+ 835 8
+ 835 1
+ 5 837
= 836 838
all 839
spec 34 312 96
spec 840 309 841
spec 834 339 842
refl 828
law 844
subst 831 827 341 843 845
+ 352 390
+ 351 487
= 847 848
spec 840 308 841
spec 849 820 850
subst 826 828 342 846 851
+ 807 811
+ 312 853
+ 814 817
+ 352 855
= 856 487
= 855 1
+ 309 338
+ 308 859
+ 313 860
+ 312 356
+ 351 862
+ 353 863
= 864 1
+ 313 859
+ 308 866
+ 353 862
+ 351 868
= 869 390
+ 353 392
+ 312 489
= 871 872
* 83 150
+ 874 8
+ 874 1
+ 5 876
= 875 877
all 878
spec 34 313 96
spec 879 309 880
spec 873 338 881
refl 867
law 883
subst 870 866 820 882 884
+ 353 390
+ 351 489
= 886 887
spec 879 308 880
spec 888 859 889
subst 865 867 821 885 890
+ 346 811
+ 313 892
+ 813 817
+ 353 894
= 895 489
= 894 1
+ 74 336
+ 309 898
+ 308 899
+ 82 900
+ 83 354
+ 312 902
+ 351 903
+ 73 904
= 905 1
+ 82 899
+ 308 907
+ 73 903
+ 351 909
= 910 390
= 909 1
+ 82 898
+ 309 913
+ 73 902
+ 312 915
= 916 392
+ 73 571
+ 83 577
= 918 919
+ 75 8
+ 5 661
= 921 922
all 923
spec 34 82 96
spec 924 74 925
spec 920 336 926
refl 914
law 928
subst 917 913 338 927 929
+ 73 392
+ 312 577
= 931 932
spec 924 309 925
spec 933 898 934
subst 912 914 859 930 935
refl 908
law 937
subst 911 907 859 936 938
+ 73 390
+ 351 577
= 940 941
spec 924 308 925
spec 942 899 943
subst 906 908 860 939 944
+ 77 811
+ 82 946
+ 98 817
+ 73 948
= 949 577
= 948 1
+ 77 810
+ 308 952
+ 98 816
+ 351 954
= 955 390
= 954 1
+ 77 809
+ 309 958
+ 98 331
+ 312 960
= 961 392
= 960 1
+ 77 73
+ 74 964
+ 98 75
+ 83 966
= 967 571
+ 1 98
= 667 969
spec 15 77 96
spec 970 73 971
refl 965
law 973
subst 968 964 336 972 974
+ 98 571
+ 83 667
= 976 977
+ 124 8
+ 124 1
+ 5 980
= 979 981
all 982
spec 34 77 96
spec 983 74 984
spec 978 73 985
subst 963 965 898 975 986
refl 959
law 988
subst 962 958 898 987 989
+ 98 392
+ 312 667
= 991 992
spec 983 309 984
spec 993 809 994
subst 957 959 899 990 995
refl 953
law 997
subst 956 952 899 996 998
+ 98 390
+ 351 667
= 1000 1001
spec 983 308 984
spec 1002 810 1003
subst 951 953 900 999 1004
refl 947
law 1006
subst 950 946 900 1005 1007
+ 813 1
+ 73 667
= 1009 1010
+ 75 5
+ 1012 1
= 1013 921
all 1014
spec 23 82 96
spec 1015 77 1016
spec 1011 811 1017
subst 897 947 901 1008 1018
subst 897 901 860 945 1019
refl 893
law 1021
subst 896 892 860 1020 1022
+ 814 1
+ 353 1009
= 1024 1025
+ 874 5
+ 1027 1
= 1028 875
all 1029
spec 23 313 96
spec 1030 346 1031
spec 1026 811 1032
subst 858 893 861 1023 1033
subst 858 861 821 891 1034
refl 854
law 1036
subst 857 853 821 1035 1037
+ 815 1
+ 352 1024
= 1039 1040
+ 835 5
+ 1042 1
= 1043 836
all 1044
spec 23 312 96
spec 1045 807 1046
spec 1041 811 1047
subst 819 854 822 1038 1048
subst 819 822 342 852 1049
+ 808 224
+ 815 298
= 1052 1039
= 298 1
+ 811 0
add0 811
law 1056
+ 811 223
+ 817 297
+ 817 1
= 1059 1060
= 297 1
+ 83 82
+ 310 1063
+ 307 1064
* 1065 0
mul0 1065
law 1067
* 1 0
= 297 1069
= 280 1
+ 310 83
+ 307 1072
+ 82 1073
+ 344 82
+ 310 1075
+ 73 1076
= 1077 1
+ 82 1072
+ 307 1079
+ 73 1075
+ 310 1081
= 1082 367
= 1081 1
+ 82 83
+ 310 1085
+ 73 82
+ 344 1087
= 1088 394
+ 1 73
= 577 1090
spec 15 82 96
spec 1091 83 1092
refl 1086
law 1094
subst 1089 1085 1063 1093 1095
+ 73 394
+ 344 577
= 1097 1098
spec 924 310 925
spec 1099 83 1100
subst 1084 1086 1064 1096 1101
refl 1080
law 1103
subst 1083 1079 1064 1102 1104
+ 73 367
+ 310 577
= 1106 1107
spec 924 307 925
spec 1108 1072 1109
subst 1078 1080 1065 1105 1110
= 280 577
= 279 1
+ 307 310
+ 83 1114
+ 310 344
+ 82 1116
= 1117 1
+ 83 310
+ 307 1119
+ 82 344
+ 310 1121
= 1122 367
+ 1 82
= 573 1124
spec 15 83 96
spec 1125 310 1126
refl 1120
law 1128
subst 1123 1119 1072 1127 1129
+ 82 367
+ 310 573
= 1131 1132
spec 580 307 581
spec 1133 310 1134
subst 1118 1120 1073 1130 1135
= 279 573
= 278 1
+ 310 307
+ 1 344
= 394 1140
spec 15 310 96
spec 1141 307 1142
+ 310 99
+ 344 129
= 1145 394
= 125 308
spec 57 98 96
spec 1147 1 1148
refl 1144
law 1150
subst 1146 99 307 1149 1151
+ 1 129
= 278 1153
* 1 150
= 151 1155
spec 57 124 96
spec 1156 5 1157
refl 130
law 1159
subst 1154 129 310 1158 1160
subst 1138 1144 1139 1152 1161
subst 1138 1139 1114 1143 1162
refl 131
law 1164
subst 1137 130 1114 1163 1165
subst 1113 1115 1073 1136 1166
refl 132
law 1168
subst 1112 131 1073 1167 1169
subst 1071 1074 1065 1111 1170
refl 223
law 1172
subst 1070 132 1065 1171 1173
subst 1062 1066 0 1068 1174
refl 1058
law 1176
subst 1061 223 0 1175 1177
+ 1 297
= 298 1179
= 296 1
* 811 45
* 817 45
= 1183 1
* 308 45
* 810 45
+ 1185 1186
* 351 45
* 816 45
+ 1188 1189
= 1190 1
+ 308 1186
+ 351 1189
= 1193 390
= 1189 1
* 309 45
* 809 45
+ 1196 1197
* 312 45
* 331 45
+ 1199 1200
= 1201 1
+ 309 1197
+ 312 1200
= 1204 392
= 1200 1
* 74 45
* 73 45
+ 1207 1208
* 83 45
* 75 45
+ 1210 1211
= 1212 1
+ 74 1208
+ 83 1211
= 1215 571
spec 47 73 96
refl 1214
law 1218
subst 1216 1208 73 1217 1219
+ 1 1211
= 1212 1221
spec 47 74 96
refl 1209
law 1224
subst 1222 1207 74 1223 1225
subst 1213 1214 809 1220 1226
* 331 1
* 83 1
+ 1229 85
= 1228 1230
+ 82 5
* 1232 1
* 82 1
+ 1234 50
= 1233 1235
all 1236
spec 71 74 96
spec 1237 73 1238
spec 1231 45 1239
subst 1206 1209 809 1227 1240
refl 1203
law 1242
subst 1205 1197 809 1241 1243
+ 1 1200
= 1201 1245
spec 47 309 96
refl 1198
law 1248
subst 1246 1196 309 1247 1249
subst 1202 1203 810 1244 1250
* 816 1
* 312 1
+ 1253 1228
= 1252 1254
+ 352 5
* 1256 1
* 352 1
+ 1258 50
= 1257 1259
all 1260
spec 71 309 96
spec 1261 809 1262
spec 1255 45 1263
subst 1195 1198 810 1251 1264
refl 1192
law 1266
subst 1194 1186 810 1265 1267
+ 1 1189
= 1190 1269
spec 47 308 96
refl 1187
law 1272
subst 1270 1185 308 1271 1273
subst 1191 1192 811 1268 1274
* 817 1
* 351 1
+ 1277 1252
= 1276 1278
* 17 166
+ 1280 5
* 1281 1
* 1280 1
+ 1283 50
= 1282 1284
all 1285
spec 71 308 96
spec 1286 810 1287
spec 1279 45 1288
subst 1184 1187 811 1275 1289
= 296 46
= 284 1
+ 309 74
+ 308 1293
+ 73 1294
+ 312 83
+ 351 1296
+ 75 1297
= 1298 1
+ 73 1293
+ 308 1300
+ 75 1296
+ 351 1302
= 1303 390
= 1302 1
+ 73 74
+ 309 1306
+ 75 83
+ 312 1308
= 1309 392
+ 1 75
= 661 1311
spec 15 73 96
spec 1312 74 1313
refl 1307
law 1315
subst 1310 1306 809 1314 1316
+ 75 392
+ 312 661
= 1318 1319
+ 77 8
+ 5 663
= 1321 1322
all 1323
spec 34 73 96
spec 1324 309 1325
spec 1320 74 1326
subst 1305 1307 810 1317 1327
refl 1301
law 1329
subst 1304 1300 810 1328 1330
+ 75 390
+ 351 661
= 1332 1333
spec 1324 308 1325
spec 1334 1293 1335
subst 1299 1301 811 1331 1336
= 284 661
= 283 1
+ 308 309
+ 74 1340
+ 351 312
+ 83 1342
= 1343 1
+ 74 309
+ 308 1345
+ 83 312
+ 351 1347
= 1348 390
+ 1 83
= 571 1350
spec 15 74 96
spec 1351 309 1352
refl 1346
law 1354
subst 1349 1345 1293 1353 1355
+ 83 390
+ 351 571
= 1357 1358
+ 82 8
+ 5 573
= 1360 1361
all 1362
spec 34 74 96
spec 1363 308 1364
spec 1359 309 1365
subst 1344 1346 1294 1356 1366
= 283 571
= 282 1
+ 309 308
+ 1 312
= 392 1371
spec 15 309 96
spec 1372 308 1373
+ 309 125
+ 312 155
= 1376 392
spec 1156 1 1157
refl 1375
law 1379
subst 1377 125 308 1378 1380
+ 1 155
= 282 1382
spec 1147 5 1148
refl 126
law 1385
subst 1383 103 309 1384 1386
subst 1369 1375 1370 1381 1387
subst 1369 1370 1340 1374 1388
refl 127
law 1390
subst 1368 126 1340 1389 1391
subst 1339 1341 1294 1367 1392
refl 128
law 1394
subst 1338 127 1294 1393 1395
subst 1292 1295 811 1337 1396
refl 222
law 1398
subst 1291 128 811 1397 1399
subst 1181 1182 811 1290 1400
refl 224
law 1402
subst 1180 222 811 1401 1403
subst 1054 1058 1055 1178 1404
subst 1054 1055 811 1057 1405
refl 1051
law 1407
subst 1053 224 811 1406 1408
+ 1 298
= 299 1410
= 295 1
+ 808 0
add0 808
law 1414
+ 808 220
+ 815 294
= 1417 1039
= 294 1
+ 73 75
+ 314 1420
+ 311 1421
* 1422 0
mul0 1422
law 1424
= 294 1069
= 268 1
+ 314 73
+ 311 1428
+ 75 1429
+ 345 75
+ 314 1431
+ 77 1432
= 1433 1
+ 75 1428
+ 311 1435
+ 77 1431
+ 314 1437
= 1438 434
= 1437 1
+ 75 73
+ 314 1441
+ 77 75
+ 345 1443
= 1444 438
+ 1 77
= 663 1446
spec 15 75 96
spec 1447 73 1448
refl 1442
law 1450
subst 1445 1441 1420 1449 1451
+ 77 438
+ 345 663
= 1453 1454
spec 670 314 671
spec 1455 73 1456
subst 1440 1442 1421 1452 1457
refl 1436
law 1459
subst 1439 1435 1421 1458 1460
+ 77 434
+ 314 663
= 1462 1463
spec 670 311 671
spec 1464 1428 1465
subst 1434 1436 1422 1461 1466
= 268 663
= 267 1
+ 311 314
+ 73 1470
+ 314 345
+ 75 1472
= 1473 1
+ 73 314
+ 311 1475
+ 75 345
+ 314 1477
= 1478 434
spec 1312 314 1313
refl 1476
law 1481
subst 1479 1475 1428 1480 1482
+ 75 434
+ 314 661
= 1484 1485
spec 1324 311 1325
spec 1486 314 1487
subst 1474 1476 1429 1483 1488
= 267 661
= 266 1
+ 314 311
+ 1 345
= 438 1493
spec 15 314 96
spec 1494 311 1495
+ 314 216
+ 345 215
= 1498 438
spec 1147 17 1148
refl 1497
law 1501
subst 1499 216 311 1500 1502
+ 1 215
= 266 1504
spec 1156 97 1157
refl 217
law 1507
subst 1505 215 314 1506 1508
subst 1491 1497 1492 1503 1509
subst 1491 1492 1470 1496 1510
refl 218
law 1512
subst 1490 217 1470 1511 1513
subst 1469 1471 1429 1489 1514
refl 219
law 1516
subst 1468 218 1429 1515 1517
subst 1427 1430 1422 1467 1518
refl 220
law 1520
subst 1426 219 1422 1519 1521
subst 1419 1423 0 1425 1522
refl 1416
law 1524
subst 1418 220 0 1523 1525
+ 1 294
= 295 1527
= 293 1
* 808 45
* 815 45
= 1531 1
* 807 45
+ 1199 1533
* 352 45
* 814 45
+ 1535 1536
= 1537 1
+ 312 1533
+ 352 1536
= 1540 487
= 1536 1
* 313 45
* 346 45
+ 1543 1544
* 353 45
* 813 45
+ 1546 1547
= 1548 1
+ 313 1544
+ 353 1547
= 1551 489
= 1547 1
* 82 45
* 77 45
+ 1554 1555
* 98 45
+ 1208 1557
= 1558 1
+ 82 1555
+ 73 1557
= 1561 577
spec 47 77 96
refl 1560
law 1564
subst 1562 1555 77 1563 1565
+ 1 1557
= 1558 1567
spec 47 82 96
refl 1556
law 1570
subst 1568 1554 82 1569 1571
subst 1559 1560 346 1566 1572
* 813 1
* 73 1
+ 1575 99
= 1574 1576
* 1012 1
+ 85 50
= 1578 1579
all 1580
spec 71 82 96
spec 1581 77 1582
spec 1577 45 1583
subst 1553 1556 346 1573 1584
refl 1550
law 1586
subst 1552 1544 346 1585 1587
+ 1 1547
= 1548 1589
spec 47 313 96
refl 1545
law 1592
subst 1590 1543 313 1591 1593
subst 1549 1550 807 1588 1594
* 814 1
* 353 1
+ 1597 1574
= 1596 1598
* 1027 1
* 874 1
+ 1601 50
= 1600 1602
all 1603
spec 71 313 96
spec 1604 346 1605
spec 1599 45 1606
subst 1542 1545 807 1595 1607
refl 1539
law 1609
subst 1541 1533 807 1608 1610
+ 1 1536
= 1537 1612
spec 47 312 96
refl 1534
law 1615
subst 1613 1199 312 1614 1616
subst 1538 1539 808 1611 1617
* 815 1
+ 1258 1596
= 1619 1620
* 1042 1
* 835 1
+ 1623 50
= 1622 1624
all 1625
spec 71 312 96
spec 1626 807 1627
spec 1621 45 1628
subst 1532 1534 808 1618 1629
= 293 46
= 274 1
+ 313 82
+ 312 1633
+ 77 1634
+ 353 73
+ 352 1636
+ 98 1637
= 1638 1
+ 77 1633
+ 312 1640
+ 98 1636
+ 352 1642
= 1643 487
= 1642 1
+ 77 82
+ 313 1646
+ 98 73
+ 353 1648
= 1649 489
spec 970 82 971
refl 1647
law 1652
subst 1650 1646 346 1651 1653
+ 98 489
+ 353 667
= 1655 1656
spec 983 313 984
spec 1657 82 1658
subst 1645 1647 807 1654 1659
refl 1641
law 1661
subst 1644 1640 807 1660 1662
+ 98 487
+ 352 667
= 1664 1665
spec 983 312 984
spec 1666 1633 1667
subst 1639 1641 808 1663 1668
= 274 667
= 273 1
+ 312 313
+ 82 1672
+ 352 353
+ 73 1674
= 1675 1
+ 82 313
+ 312 1677
+ 73 353
+ 352 1679
= 1680 487
spec 1091 313 1092
refl 1678
law 1683
subst 1681 1677 1633 1682 1684
+ 73 487
+ 352 577
= 1686 1687
spec 924 312 925
spec 1688 313 1689
subst 1676 1678 1634 1685 1690
= 273 577
= 272 1
+ 313 312
+ 1 353
= 489 1695
spec 15 313 96
spec 1696 312 1697
+ 313 210
+ 353 271
= 1700 489
spec 1156 17 1157
refl 1699
law 1703
subst 1701 210 312 1702 1704
+ 1 271
= 272 1706
spec 1147 97 1148
refl 211
law 1709
subst 1707 209 313 1708 1710
subst 1693 1699 1694 1705 1711
subst 1693 1694 1672 1698 1712
refl 212
law 1714
subst 1692 211 1672 1713 1715
subst 1671 1673 1634 1691 1716
refl 213
law 1718
subst 1670 212 1634 1717 1719
subst 1632 1635 808 1669 1720
refl 214
law 1722
subst 1631 213 808 1721 1723
subst 1529 1530 808 1630 1724
refl 221
law 1726
subst 1528 214 808 1725 1727
subst 1412 1416 1413 1526 1728
subst 1412 1413 808 1415 1729
subst 1411 221 808 1730 302
subst 806 1051 812 1409 1731
subst 806 812 342 1050 1732
refl 803
law 1734
subst 805 225 342 1733 1735
+ 1 299
= 328 1737
= 244 1
+ 314 83
+ 311 1740
+ 310 1741
+ 307 1742
+ 75 1743
+ 345 82
+ 314 1745
+ 344 1746
+ 310 1747
+ 77 1748
= 1749 1
+ 75 1742
+ 307 1751
+ 77 1747
+ 310 1753
= 1754 367
= 1753 1
+ 75 1741
+ 310 1757
+ 77 1746
+ 344 1759
= 1760 394
= 1759 1
+ 75 1740
+ 311 1763
+ 77 1745
+ 314 1765
= 1766 434
= 1765 1
+ 314 1308
+ 345 1646
= 1770 438
spec 1447 83 1448
refl 1769
law 1773
subst 1771 1308 331 1772 1774
spec 1455 83 1456
subst 1768 1769 332 1775 1776
refl 1764
law 1778
subst 1767 1763 332 1777 1779
spec 1464 1740 1465
subst 1762 1764 333 1780 1781
refl 1758
law 1783
subst 1761 1757 333 1782 1784
+ 77 394
+ 344 663
= 1786 1787
spec 670 310 671
spec 1788 1741 1789
subst 1756 1758 334 1785 1790
refl 1752
law 1792
subst 1755 1751 334 1791 1793
+ 77 367
+ 310 663
= 1795 1796
spec 670 307 671
spec 1797 1742 1798
subst 1750 1752 335 1794 1799
= 244 663
= 243 1
+ 310 1470
+ 307 1803
+ 83 1804
+ 344 1472
+ 310 1806
+ 82 1807
= 1808 1
+ 83 1803
+ 307 1810
+ 82 1806
+ 310 1812
= 1813 367
= 1812 1
+ 83 1470
+ 310 1816
+ 82 1472
+ 344 1818
= 1819 394
= 1818 1
+ 83 314
+ 311 1822
+ 82 345
+ 314 1824
= 1825 434
spec 1125 314 1126
refl 1823
law 1828
subst 1826 1822 1740 1827 1829
+ 82 434
+ 314 573
= 1831 1832
spec 580 311 581
spec 1833 314 1834
subst 1821 1823 1741 1830 1835
refl 1817
law 1837
subst 1820 1816 1741 1836 1838
+ 82 394
+ 344 573
= 1840 1841
spec 580 310 581
spec 1842 1470 1843
subst 1815 1817 1742 1839 1844
refl 1811
law 1846
subst 1814 1810 1742 1845 1847
spec 1133 1803 1134
subst 1809 1811 1743 1848 1849
= 243 573
= 242 1
+ 310 314
+ 307 311
+ 1853 1854
+ 344 345
+ 1856 1853
= 1857 1
+ 307 1470
+ 310 1859
+ 344 367
+ 310 394
= 1861 1862
spec 402 307 403
spec 1863 1470 1864
+ 314 1854
+ 310 1866
+ 345 1853
+ 344 1868
= 1869 394
= 1868 1
+ 307 1492
+ 345 314
+ 310 1873
= 1874 367
refl 1872
law 1876
subst 1875 1492 1470 1496 1877
+ 345 367
+ 310 438
= 1879 1880
spec 498 307 499
spec 1881 311 1882
subst 1871 1872 1859 1878 1883
refl 1867
law 1885
subst 1870 1866 1859 1884 1886
+ 1856 1
+ 344 438
= 1888 1889
spec 782 314 783
spec 1890 1854 1891
subst 1858 1867 1860 1887 1892
subst 1858 1860 1804 1865 1893
+ 1853 203
+ 1856 202
= 1896 1888
= 202 1
+ 1 17
* 98 1899
+ 5 97
* 124 1901
= 1902 1
+ 99 216
+ 129 215
= 1905 1
+ 307 216
+ 310 215
= 1908 367
refl 1907
law 1910
subst 1909 216 311 1500 1911
= 1905 1504
refl 1904
law 1914
subst 1913 99 307 1149 1915
subst 1906 1907 1854 1912 1916
* 124 8
+ 129 125
= 1918 1919
* 150 8
+ 155 151
= 1921 1922
all 1923
spec 65 98 96
spec 1924 1 1925
spec 1920 17 1926
subst 1903 1904 1854 1917 1927
= 202 125
+ 97 1
+ 1 97
= 1930 1931
spec 15 17 96
spec 1932 1 1933
refl 203
law 1935
subst 1929 25 1899 1934 1936
subst 1898 1900 1854 1928 1937
refl 1895
law 1939
subst 1897 203 1854 1938 1940
+ 1 202
= 242 1942
= 187 1
+ 17 74
* 150 1945
= 1946 1
+ 277 265
= 1948 1
+ 344 265
= 1950 394
refl 1908
law 1952
subst 1951 215 314 1506 1953
+ 1 265
= 1948 1955
refl 1905
law 1957
subst 1956 129 310 1158 1958
subst 1949 1908 1853 1954 1959
* 150 25
+ 277 151
= 1961 1962
* 166 8
+ 171 167
= 1964 1965
all 1966
spec 65 124 96
spec 1967 5 1968
spec 1963 97 1969
subst 1947 1905 1853 1960 1970
= 187 151
+ 74 1
+ 1 74
= 1973 1974
spec 15 97 96
spec 1975 5 1976
refl 202
law 1978
subst 1972 195 1901 1977 1979
subst 1944 1902 1853 1971 1980
refl 204
law 1982
subst 1943 202 1853 1981 1983
subst 1852 1895 1855 1941 1984
subst 1852 1855 1804 1894 1985
refl 205
law 1987
subst 1851 204 1804 1986 1988
subst 1802 1805 1743 1850 1989
refl 206
law 1991
subst 1801 205 1743 1990 1992
subst 1739 1744 335 1800 1993
refl 290
law 1995
subst 1738 206 335 1994 1996
subst 330 803 343 1736 1997
subst 330 343 327 802 1998
subst 329 290 327 1999 1996
+ 74 77
+ 313 2001
+ 312 2002
+ 309 2003
+ 308 2004
+ 82 1420
+ 83 2006
+ 314 2007
+ 311 2008
+ 310 2009
+ 307 2010
+ 2005 2011
+ 83 98
+ 353 2013
+ 352 2014
+ 312 2015
+ 351 2016
+ 345 317
+ 314 2018
+ 344 2019
+ 310 2020
+ 2017 2021
= 2022 1
+ 307 325
+ 308 2024
+ 351 367
+ 310 390
= 2026 2027
+ 1280 8
+ 1280 1
+ 5 2030
= 2029 2031
all 2032
spec 34 308 96
spec 2033 307 2034
spec 2028 325 2035
+ 2004 2011
+ 308 2037
+ 2016 2021
+ 351 2039
= 2040 390
= 2039 1
+ 307 324
+ 309 2043
+ 312 367
+ 310 392
= 2045 2046
+ 352 8
+ 5 487
= 2048 2049
all 2050
spec 34 309 96
spec 2051 307 2052
spec 2047 324 2053
+ 2003 2011
+ 309 2055
+ 2015 2021
+ 312 2057
= 2058 392
= 2057 1
+ 311 321
+ 310 2061
+ 307 2062
+ 312 2063
+ 314 379
+ 344 2065
+ 310 2066
+ 352 2067
= 2068 1
+ 312 2062
+ 307 2070
+ 352 2066
+ 310 2072
= 2073 367
= 2072 1
+ 312 2061
+ 310 2076
+ 352 2065
+ 344 2078
= 2079 394
+ 352 434
+ 314 487
= 2081 2082
spec 840 311 841
spec 2083 321 2084
refl 2077
law 2086
subst 2080 2076 323 2085 2087
+ 352 394
+ 344 487
= 2089 2090
spec 840 310 841
spec 2091 2061 2092
subst 2075 2077 324 2088 2093
refl 2071
law 2095
subst 2074 2070 324 2094 2096
+ 352 367
+ 310 487
= 2098 2099
spec 840 307 841
spec 2100 2062 2101
subst 2069 2071 2043 2097 2102
+ 2002 2011
+ 312 2104
+ 2014 2021
+ 352 2106
= 2107 487
= 2106 1
+ 311 320
+ 310 2110
+ 307 2111
+ 313 2112
+ 314 378
+ 344 2114
+ 310 2115
+ 353 2116
= 2117 1
+ 313 2111
+ 307 2119
+ 353 2115
+ 310 2121
= 2122 367
= 2121 1
+ 313 2110
+ 310 2125
+ 353 2114
+ 344 2127
= 2128 394
+ 353 434
+ 314 489
= 2130 2131
spec 879 311 880
spec 2132 320 2133
refl 2126
law 2135
subst 2129 2125 2061 2134 2136
+ 353 394
+ 344 489
= 2138 2139
spec 879 310 880
spec 2140 2110 2141
subst 2124 2126 2062 2137 2142
refl 2120
law 2144
subst 2123 2119 2062 2143 2145
+ 353 367
+ 310 489
= 2147 2148
spec 879 307 880
spec 2149 2111 2150
subst 2118 2120 2063 2146 2151
+ 2001 2011
+ 313 2153
+ 2013 2021
+ 353 2155
= 2156 489
= 2155 1
+ 314 318
+ 311 2159
+ 310 2160
+ 307 2161
+ 74 2162
+ 345 376
+ 314 2164
+ 344 2165
+ 310 2166
+ 83 2167
= 2168 1
+ 74 2161
+ 307 2170
+ 83 2166
+ 310 2172
= 2173 367
= 2172 1
+ 74 2160
+ 310 2176
+ 83 2165
+ 344 2178
= 2179 394
= 2178 1
+ 74 2159
+ 311 2182
+ 83 2164
+ 314 2184
= 2185 434
+ 83 438
+ 345 571
= 2187 2188
spec 1363 314 1364
spec 2189 318 2190
refl 2183
law 2192
subst 2186 2182 320 2191 2193
+ 83 434
+ 314 571
= 2195 2196
spec 1363 311 1364
spec 2197 2159 2198
subst 2181 2183 2110 2194 2199
refl 2177
law 2201
subst 2180 2176 2110 2200 2202
+ 83 394
+ 344 571
= 2204 2205
spec 1363 310 1364
spec 2206 2160 2207
subst 2175 2177 2111 2203 2208
refl 2171
law 2210
subst 2174 2170 2111 2209 2211
+ 83 367
+ 310 571
= 2213 2214
spec 1363 307 1364
spec 2215 2161 2216
subst 2169 2171 2112 2212 2217
+ 77 2011
+ 74 2219
+ 98 2021
+ 83 2221
= 2222 571
= 2221 1
+ 77 2010
+ 307 2225
+ 98 2020
+ 310 2227
= 2228 367
= 2227 1
+ 77 2009
+ 310 2231
+ 98 2019
+ 344 2233
= 2234 394
= 2233 1
+ 77 2008
+ 311 2237
+ 98 2018
+ 314 2239
= 2240 434
= 2239 1
+ 77 2007
+ 314 2243
+ 98 317
+ 345 2245
= 2246 438
= 2245 1
+ 77 2006
+ 83 2249
+ 98 316
+ 82 2251
= 2252 573
= 2251 1
+ 77 1420
+ 82 2255
+ 98 315
+ 73 2257
= 2258 577
= 2257 1
+ 73 1443
+ 98 77
+ 75 2262
= 2263 661
spec 970 75 971
refl 2261
law 2266
subst 2264 1443 315 2265 2267
+ 98 661
+ 75 667
= 2269 2270
spec 983 73 984
spec 2271 75 2272
subst 2260 2261 316 2268 2273
refl 2256
law 2275
subst 2259 2255 316 2274 2276
+ 98 577
= 2278 1010
spec 983 82 984
spec 2279 1420 2280
subst 2254 2256 317 2277 2281
refl 2250
law 2283
subst 2253 2249 317 2282 2284
+ 98 573
+ 82 667
= 2286 2287
spec 983 83 984
spec 2288 2006 2289
subst 2248 2250 318 2285 2290
refl 2244
law 2292
subst 2247 2243 318 2291 2293
+ 98 438
+ 345 667
= 2295 2296
spec 983 314 984
spec 2297 2007 2298
subst 2242 2244 2159 2294 2299
refl 2238
law 2301
subst 2241 2237 2159 2300 2302
+ 98 434
+ 314 667
= 2304 2305
spec 983 311 984
spec 2306 2008 2307
subst 2236 2238 2160 2303 2308
refl 2232
law 2310
subst 2235 2231 2160 2309 2311
+ 98 394
+ 344 667
= 2313 2314
spec 983 310 984
spec 2315 2009 2316
subst 2230 2232 2161 2312 2317
refl 2226
law 2319
subst 2229 2225 2161 2318 2320
+ 98 367
+ 310 667
= 2322 2323
spec 983 307 984
spec 2324 2010 2325
subst 2224 2226 2162 2321 2326
refl 2220
law 2328
subst 2223 2219 2162 2327 2329
+ 2013 1
= 2331 977
+ 1232 1
= 2333 1360
all 2334
spec 23 74 96
spec 2335 77 2336
spec 2332 2011 2337
subst 2158 2220 2163 2330 2338
subst 2158 2163 2112 2218 2339
refl 2154
law 2341
subst 2157 2153 2112 2340 2342
+ 2014 1
+ 353 2331
= 2344 2345
spec 1030 2001 1031
spec 2346 2011 2347
subst 2109 2154 2113 2343 2348
subst 2109 2113 2063 2152 2349
refl 2105
law 2351
subst 2108 2104 2063 2350 2352
+ 2015 1
+ 352 2344
= 2354 2355
spec 1045 2002 1046
spec 2356 2011 2357
subst 2060 2105 2064 2353 2358
subst 2060 2064 2043 2103 2359
refl 2056
law 2361
subst 2059 2055 2043 2360 2362
+ 2016 1
+ 312 2354
= 2364 2365
+ 1256 1
= 2367 2048
all 2368
spec 23 309 96
spec 2369 2003 2370
spec 2366 2011 2371
subst 2042 2056 2044 2363 2372
subst 2042 2044 2024 2054 2373
refl 2038
law 2375
subst 2041 2037 2024 2374 2376
+ 2017 1
+ 351 2364
= 2378 2379
+ 1281 1
= 2381 2029
all 2382
spec 23 308 96
spec 2383 2004 2384
spec 2380 2011 2385
subst 2023 2038 2025 2377 2386
subst 2023 2025 327 2036 2387
+ 2005 232
+ 2017 287
= 2390 2378
= 287 1
+ 1422 1065
+ 345 315
+ 314 2394
+ 82 73
+ 344 2396
+ 310 2397
+ 2395 2398
= 2399 1
+ 310 2008
+ 307 2401
+ 311 2402
+ 344 2018
+ 310 2404
+ 314 2405
= 2406 1
+ 311 2401
+ 307 2408
+ 314 2404
+ 310 2410
= 2411 367
+ 314 394
+ 344 434
= 2413 2414
spec 441 310 442
spec 2415 2008 2416
refl 2409
law 2418
subst 2412 2408 2010 2417 2419
+ 314 367
+ 310 434
= 2421 2422
spec 441 307 442
spec 2423 2401 2424
subst 2407 2409 2011 2420 2425
+ 1421 1065
+ 311 2427
+ 2394 2398
+ 314 2429
= 2430 434
= 2429 1
+ 310 2007
+ 307 2433
+ 314 2434
+ 344 317
+ 310 2436
+ 345 2437
= 2438 1
+ 314 2433
+ 307 2440
+ 345 2436
+ 310 2442
= 2443 367
+ 345 394
= 2445 1889
spec 498 310 499
spec 2446 2007 2447
refl 2441
law 2449
subst 2444 2440 2401 2448 2450
spec 1881 2433 1882
subst 2439 2441 2402 2451 2452
+ 1420 1065
+ 314 2454
+ 315 2398
+ 345 2456
= 2457 438
= 2456 1
+ 82 75
+ 83 2460
+ 310 2461
+ 307 2462
+ 73 2463
+ 344 337
+ 310 2465
+ 75 2466
= 2467 1
+ 73 2462
+ 307 2469
+ 75 2465
+ 310 2471
= 2472 367
= 2471 1
+ 73 2461
+ 310 2475
+ 344 650
= 2477 394
= 650 1
+ 73 2460
+ 83 2480
= 657 573
+ 75 577
+ 73 661
= 2483 2484
spec 1324 82 1325
spec 2485 75 2486
refl 2481
law 2488
subst 2482 2480 2006 2487 2489
+ 75 573
+ 82 661
= 2491 2492
spec 1324 83 1325
spec 2493 2460 2494
subst 2479 2481 2007 2490 2495
refl 2476
law 2497
subst 2478 2475 2007 2496 2498
+ 75 394
+ 344 661
= 2500 2501
spec 1324 310 1325
spec 2502 2461 2503
subst 2474 2476 2433 2499 2504
refl 2470
law 2506
subst 2473 2469 2433 2505 2507
+ 75 367
+ 310 661
= 2509 2510
spec 1324 307 1325
spec 2511 2462 2512
subst 2468 2470 2434 2508 2513
+ 75 1065
+ 73 2515
+ 77 2398
+ 75 2517
= 2518 661
= 2517 1
+ 75 1064
+ 307 2521
+ 77 2397
+ 310 2523
= 2524 367
= 2523 1
+ 75 1063
+ 310 2527
+ 77 2396
+ 344 2529
= 2530 394
= 2529 1
+ 75 82
+ 83 2533
+ 82 964
= 2535 573
spec 1447 82 1448
refl 2534
law 2538
subst 2536 2533 2460 2537 2539
+ 77 573
= 2541 732
spec 670 83 671
spec 2542 82 2543
subst 2532 2534 2461 2540 2544
refl 2528
law 2546
subst 2531 2527 2461 2545 2547
spec 1788 1063 1789
subst 2526 2528 2462 2548 2549
refl 2522
law 2551
subst 2525 2521 2462 2550 2552
spec 1797 1064 1798
subst 2520 2522 2463 2553 2554
refl 2516
law 2556
subst 2519 2515 2463 2555 2557
+ 315 1
= 2559 664
+ 77 5
+ 2561 1
= 2562 1321
all 2563
spec 23 73 96
spec 2564 75 2565
spec 2560 1065 2566
subst 2459 2516 2464 2558 2567
subst 2459 2464 2434 2514 2568
refl 2455
law 2570
subst 2458 2454 2434 2569 2571
+ 2394 1
+ 345 2559
= 2573 2574
spec 752 1420 753
spec 2575 1065 2576
subst 2432 2455 2435 2572 2577
subst 2432 2435 2402 2453 2578
refl 2428
law 2580
subst 2431 2427 2402 2579 2581
+ 2395 1
+ 314 2573
= 2583 2584
spec 767 1421 768
spec 2585 1065 2586
subst 2400 2428 2403 2582 2587
subst 2400 2403 2011 2426 2588
+ 1422 231
+ 2395 286
= 2591 2583
= 286 1
+ 1065 0
add0 1065
law 2595
+ 1065 230
+ 2398 285
+ 2398 1
= 2598 2599
= 285 1
* 811 0
mul0 811
law 2603
= 285 1069
refl 230
law 2606
subst 2605 128 811 1397 2607
subst 2601 2602 0 2604 2608
refl 2597
law 2610
subst 2600 230 0 2609 2611
+ 1 285
= 286 2613
= 281 1
* 1065 45
* 2398 45
= 2617 1
* 307 45
* 1064 45
+ 2619 2620
* 310 45
* 2397 45
+ 2622 2623
= 2624 1
+ 307 2620
+ 310 2623
= 2627 367
= 2623 1
* 1063 45
+ 2622 2630
* 344 45
* 2396 45
+ 2632 2633
= 2634 1
+ 310 2630
+ 344 2633
= 2637 394
= 2633 1
+ 1210 1554
+ 1554 1208
= 2641 1
+ 83 1554
+ 82 1208
= 2644 573
refl 2643
law 2646
subst 2645 1554 82 1569 2647
+ 1 1208
= 2641 2649
spec 47 83 96
refl 2640
law 2652
subst 2650 1210 83 2651 2653
subst 2642 2643 1063 2648 2654
* 2396 1
+ 1234 1575
= 2656 2657
* 734 1
+ 1575 50
= 2659 2660
all 2661
spec 71 83 96
spec 2662 82 2663
spec 2658 45 2664
subst 2639 2640 1063 2655 2665
refl 2636
law 2667
subst 2638 2630 1063 2666 2668
+ 1 2633
= 2634 2670
spec 47 310 96
refl 2631
law 2673
subst 2671 2622 310 2672 2674
subst 2635 2636 1064 2669 2675
* 2397 1
* 344 1
+ 2678 2656
= 2677 2679
* 779 1
* 397 1
+ 2682 50
= 2681 2683
all 2684
spec 71 310 96
spec 2685 1063 2686
spec 2680 45 2687
subst 2629 2631 1064 2676 2688
refl 2626
law 2690
subst 2628 2620 1064 2689 2691
+ 1 2623
= 2624 2693
spec 47 307 96
refl 2621
law 2696
subst 2694 2619 307 2695 2697
subst 2625 2626 1065 2692 2698
* 2398 1
* 310 1
+ 2701 2677
= 2700 2702
* 794 1
+ 2678 50
= 2704 2705
all 2706
spec 71 307 96
spec 2707 1064 2708
spec 2703 45 2709
subst 2618 2621 1065 2699 2710
= 281 46
refl 229
law 2713
subst 2712 132 1065 1171 2714
subst 2615 2616 1065 2711 2715
refl 231
law 2717
subst 2614 229 1065 2716 2718
subst 2593 2597 2594 2612 2719
subst 2593 2594 1065 2596 2720
refl 2590
law 2722
subst 2592 231 1065 2721 2723
+ 1 286
= 287 2725
= 276 1
+ 1422 0
add0 1422
law 2729
+ 1422 227
+ 2395 275
= 2732 2583
= 275 1
* 808 0
mul0 808
law 2736
= 275 1069
refl 227
law 2739
subst 2738 213 808 1721 2740
subst 2734 2735 0 2737 2741
refl 2731
law 2743
subst 2733 227 0 2742 2744
+ 1 275
= 276 2746
= 269 1
* 1422 45
* 2395 45
= 2750 1
* 311 45
* 1421 45
+ 2752 2753
* 314 45
* 2394 45
+ 2755 2756
= 2757 1
+ 311 2753
+ 314 2756
= 2760 434
= 2756 1
* 1420 45
+ 2755 2763
* 345 45
* 315 45
+ 2765 2766
= 2767 1
+ 314 2763
+ 345 2766
= 2770 438
= 2766 1
+ 1208 1211
+ 1211 1555
= 2774 1
+ 73 1211
+ 75 1555
= 2777 661
spec 47 75 96
refl 2776
law 2780
subst 2778 1211 75 2779 2781
+ 1 1555
= 2774 2783
refl 2773
law 2785
subst 2784 1208 73 1217 2786
subst 2775 2776 1420 2782 2787
* 315 1
+ 85 78
= 2789 2790
* 2561 1
+ 78 50
= 2792 2793
all 2794
spec 71 73 96
spec 2795 75 2796
spec 2791 45 2797
subst 2772 2773 1420 2788 2798
refl 2769
law 2800
subst 2771 2763 1420 2799 2801
+ 1 2766
= 2767 2803
spec 47 314 96
refl 2764
law 2806
subst 2804 2755 314 2805 2807
subst 2768 2769 1421 2802 2808
* 2394 1
* 345 1
+ 2811 2789
= 2810 2812
* 749 1
* 493 1
+ 2815 50
= 2814 2816
all 2817
spec 71 314 96
spec 2818 1420 2819
spec 2813 45 2820
subst 2762 2764 1421 2809 2821
refl 2759
law 2823
subst 2761 2753 1421 2822 2824
+ 1 2756
= 2757 2826
spec 47 311 96
refl 2754
law 2829
subst 2827 2752 311 2828 2830
subst 2758 2759 1422 2825 2831
* 2395 1
* 314 1
+ 2834 2810
= 2833 2835
* 764 1
+ 2811 50
= 2837 2838
all 2839
spec 71 311 96
spec 2840 1421 2841
spec 2836 45 2842
subst 2751 2754 1422 2832 2843
= 269 46
refl 226
law 2846
subst 2845 219 1422 1519 2847
subst 2748 2749 1422 2844 2848
refl 228
law 2850
subst 2747 226 1422 2849 2851
subst 2727 2731 2728 2745 2852
subst 2727 2728 1422 2730 2853
refl 232
law 2855
subst 2726 228 1422 2854 2856
subst 2392 2590 2393 2724 2857
subst 2392 2393 2011 2589 2858
refl 2389
law 2860
subst 2391 232 2011 2859 2861
+ 1 287
= 288 2863
= 240 1
+ 313 74
+ 312 2866
+ 309 2867
+ 308 2868
+ 77 2869
+ 353 83
+ 352 2871
+ 312 2872
+ 351 2873
+ 98 2874
= 2875 1
+ 77 2868
+ 308 2877
+ 98 2873
+ 351 2879
= 2880 390
= 2879 1
+ 77 2867
+ 309 2883
+ 98 2872
+ 312 2885
= 2886 392
= 2885 1
+ 77 2866
+ 312 2889
+ 98 2871
+ 352 2891
= 2892 487
= 2891 1
+ 77 74
+ 313 2895
+ 98 83
+ 353 2897
= 2898 489
spec 970 74 971
refl 2896
law 2901
subst 2899 2895 2001 2900 2902
spec 1657 74 1658
subst 2894 2896 2002 2903 2904
refl 2890
law 2906
subst 2893 2889 2002 2905 2907
spec 1666 2866 1667
subst 2888 2890 2003 2908 2909
refl 2884
law 2911
subst 2887 2883 2003 2910 2912
spec 993 2867 994
subst 2882 2884 2004 2913 2914
refl 2878
law 2916
subst 2881 2877 2004 2915 2917
spec 1002 2868 1003
subst 2876 2878 2005 2918 2919
= 240 667
= 239 1
+ 309 1672
+ 308 2923
+ 74 2924
+ 312 1674
+ 351 2926
+ 83 2927
= 2928 1
+ 74 2923
+ 308 2930
+ 83 2926
+ 351 2932
= 2933 390
= 2932 1
+ 74 1672
+ 309 2936
+ 83 1674
+ 312 2938
= 2939 392
= 2938 1
+ 74 313
+ 312 2942
+ 83 353
+ 352 2944
= 2945 487
spec 1351 313 1352
refl 2943
law 2948
subst 2946 2942 2866 2947 2949
+ 83 487
+ 352 571
= 2951 2952
spec 1363 312 1364
spec 2953 313 2954
subst 2941 2943 2867 2950 2955
refl 2937
law 2957
subst 2940 2936 2867 2956 2958
+ 83 392
+ 312 571
= 2960 2961
spec 1363 309 1364
spec 2962 1672 2963
subst 2935 2937 2868 2959 2964
refl 2931
law 2966
subst 2934 2930 2868 2965 2967
spec 1359 2923 1365
subst 2929 2931 2869 2968 2969
= 239 571
= 238 1
+ 309 313
+ 308 312
+ 2973 2974
+ 312 353
+ 351 352
+ 2976 2977
= 2978 1
+ 308 1672
+ 309 2980
+ 312 390
+ 351 392
= 2982 2983
spec 2051 308 2052
spec 2984 1672 2985
+ 313 2974
+ 309 2987
+ 353 2977
+ 312 2989
= 2990 392
= 2989 1
+ 308 1694
+ 353 352
+ 351 2994
= 2995 390
refl 2993
law 2997
subst 2996 1694 1672 1698 2998
spec 888 312 889
subst 2992 2993 2980 2999 3000
refl 2988
law 3002
subst 2991 2987 2980 3001 3003
+ 2976 1
= 3005 872
spec 2369 313 2370
spec 3006 2974 3007
subst 2979 2988 2981 3004 3008
subst 2979 2981 2924 2986 3009
+ 2973 198
+ 2976 237
= 3012 3005
= 237 1
* 124 1899
* 150 1901
= 3016 1
+ 125 210
+ 155 271
= 3019 1
+ 308 210
+ 351 271
= 3022 390
refl 3021
law 3024
subst 3023 210 312 1702 3025
= 3019 1706
refl 3018
law 3028
subst 3027 125 308 1378 3029
subst 3020 3021 2974 3026 3030
spec 1967 1 1968
spec 1923 17 3032
subst 3017 3018 2974 3031 3033
= 237 151
refl 198
law 3036
subst 3035 25 1899 1934 3037
subst 3014 3015 2974 3034 3038
refl 3011
law 3040
subst 3013 198 2974 3039 3041
+ 1 237
= 238 3043
= 183 1
* 98 1901
* 124 1945
= 3047 1
+ 103 209
+ 210 270
= 3050 1
+ 309 209
+ 312 270
= 3053 392
refl 3052
law 3055
subst 3054 209 313 1708 3056
+ 1 270
= 3050 3058
refl 3049
law 3060
subst 3059 103 309 1384 3061
subst 3051 3052 2973 3057 3062
+ 210 125
= 198 3064
spec 1924 5 1925
spec 3065 97 3066
subst 3048 3049 2973 3063 3067
= 183 125
refl 197
law 3070
subst 3069 195 1901 1977 3071
subst 3045 3046 2973 3068 3072
refl 199
law 3074
subst 3044 197 2973 3073 3075
subst 2972 3011 2975 3042 3076
subst 2972 2975 2924 3010 3077
refl 200
law 3079
subst 2971 199 2924 3078 3080
subst 2922 2925 2869 2970 3081
refl 201
law 3083
subst 2921 200 2869 3082 3084
subst 2865 2870 2005 2920 3085
refl 234
law 3087
subst 2864 201 2005 3086 3088
subst 289 2389 2012 2862 3089
subst 289 2012 327 2388 3090
subst 289 327 290 2000 3091
subst 289 290 235 306 3092
mp 236 264 3093
intro 3094
+ 46 297
+ 295 3096
+ 281 1069
+ 276 3098
= 3097 3099
= 1 284
subst 3101 128 132 96 1395
+ 46 294
+ 281 297
+ 3103 3104
+ 269 1069
+ 3106 3104
= 3105 3107
= 1 274
subst 3109 213 219 96 1719
+ 226 220
+ 229 223
+ 3111 3112
refl 3113
law 3114
subst 3108 219 213 3110 3115
subst 3100 132 128 3102 3116
mp 233 3095 3117
mp 207 208 3118
intro 3119
mp 194 196 3120
intro 3121
mp 181 96 3122
intro 3123
gen 3124
mp 135 96 3125
intro 3126
dne 3127
mp 165 96 3128
intro 3129
gen 3130
mp 138 96 3131
intro 3132
dne 3133
intro 3134
mp 149 96 3135
intro 3136
gen 3137
mp 92 96 3138
intro 3139
dne 3140
mp 123 96 3141
intro 3142
gen 3143
mp 95 96 3144
intro 3145
dne 3146
intro 3147
gen 3148
gen 3149
gen 3150
gen 3151
gen 3152
gen 3153
gen 3154
gen 3155
intro 3156
+ 97 17
* 3158 5
= 3159 1
* 1 18
* 5 3158
= 3162 1
* 1 17
+ 3164 55
* 5 97
* 5 17
+ 3166 3167
= 3168 1
+ 61 55
* 97 5
+ 3171 3167
+ 3171 1
= 3172 3173
spec 57 1 96
spec 56 5 3175
refl 3170
law 3177
subst 3174 55 50 3176 3178
+ 1 3167
= 3168 3180
spec 56 17 3175
refl 3165
law 3183
subst 3181 3164 61 3182 3184
subst 3169 3170 68 3179 3185
* 5 1930
+ 3166 50
= 3187 3188
spec 65 1 96
spec 64 17 3190
spec 3189 5 3191
subst 3163 3165 68 3186 3192
* 3158 1
* 1 3158
= 3194 3195
spec 57 18 96
spec 3196 1 3197
subst 3160 3161 68 3193 3198
gen 3199
gen 3200
gen 3201
mp 72 3157 3202
intro 3203
s 1
+ 5 3205
* 17 3206
* 17 3205
+ 60 3208
= 3207 3209
imp 63 3210
all 3211
+ 1 0
* 5 3213
* 5 0
+ 50 3215
= 3214 3216
ind 63
+ 5 0
* 17 3219
= 3220 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 3224 3225
* 17 0
= 1 3227
mul0 5
law 3229
refl 3215
law 3231
subst 3228 3215 0 3230 3232
refl 3223
law 3234
subst 3226 0 3215 3233 3235
= 1 3224
add0 50
law 3238
subst 3237 3223 50 3239 3235
subst 3222 3223 3216 3236 3240
= 3220 61
add0 1
law 3243
refl 3214
law 3245
subst 3242 3213 1 3244 3246
subst 3221 50 3216 3241 3247
mp 3217 3218 3248
+ 17 6
* 97 3250
= 3251 1
* 17 9
s 18
* 97 3254
= 3255 1
+ 59 17
* 97 18
+ 3258 97
= 3259 1
+ 62 17
* 97 17
+ 3262 3171
+ 3263 97
= 3264 1
+ 61 17
+ 60 3266
+ 3171 97
+ 3262 3268
+ 3262 1
= 3269 3270
* 97 6
= 1 3272
mulS 17 1
law 3274
refl 3208
law 3276
subst 3273 3208 3266 3275 3277
refl 3267
law 3279
subst 3271 3266 3208 3278 3280
+ 3263 1
+ 3262 3173
= 3282 3283
* 74 97
+ 3285 5
+ 3286 1
+ 3285 8
= 3287 3288
all 3289
spec 23 60 96
spec 3290 61 3291
spec 3284 17 3292
subst 3265 3267 3209 3281 3293
= 3259 1931
refl 3257
law 3296
subst 3295 59 62 96 3297
subst 3260 3261 3209 3294 3298
mulS 17 8
law 3300
subst 3256 3257 3209 3299 3301
* 97 1
= 3251 3303
addS 5 1
law 3305
refl 3207
law 3307
subst 3304 3206 9 3306 3308
subst 3252 3253 3209 3302 3309
intro 3310
gen 3311
mp 3212 3249 3312
gen 3313
gen 3314
mp 66 3204 3315
intro 3316
* 5 3205
* 3205 5
= 3318 3319
imp 56 3320
all 3321
= 1069 42
ind 56
= 3215 1
* 0 5
= 1 3326
spec 43 1 96
refl 42
law 3329
subst 3327 42 0 3328 3330
mul0 1
law 3332
subst 3325 0 42 3331 3333
mp 3323 3324 3334
* 17 6
= 3336 1
+ 50 5
+ 60 17
= 3339 1
+ 55 5
* 6 17
= 1 3342
spec 53 1 96
spec 52 5 3344
refl 3319
law 3346
subst 3343 3319 3341 3345 3347
= 3339 1899
refl 3338
law 3350
subst 3349 50 55 96 3351
subst 3340 3341 3319 3348 3352
mulS 5 1
law 3354
subst 3337 3338 3319 3353 3355
intro 3356
gen 3357
mp 3322 3335 3358
gen 3359
mp 58 3317 3360
intro 3361
* 6 3205
+ 3318 3205
= 3363 3364
imp 52 3365
all 3366
* 3205 0
+ 1069 0
= 3368 3369
ind 52
* 6 0
= 3372 1
= 0 1
+ 3215 0
= 1 3375
add0 1069
law 3377
refl 3369
law 3379
subst 3376 3369 1069 3378 3380
= 1 3215
refl 1069
law 3383
subst 3382 1069 0 3333 3384
subst 3374 1069 3369 3381 3385
mul0 3205
law 3387
subst 3373 0 3369 3386 3388
mp 3370 3371 3389
s 17
* 3391 6
= 3392 1
+ 49 6
* 3391 5
+ 3395 3391
= 3396 1
+ 51 6
+ 60 5
+ 3399 3391
= 3400 1
+ 51 5
s 3402
+ 3399 17
s 3404
= 3405 1
+ 3338 1
s 3407
+ 3339 5
s 3409
= 3410 1
+ 3338 3205
+ 3339 6
+ 1 6
= 3413 3414
= 1 3336
refl 3318
law 3417
subst 3416 3318 3338 3355 3418
refl 3412
law 3420
subst 3415 3338 3318 3419 3421
= 1 3413
addS 3338 1
law 3424
subst 3423 3412 3408 3425 3421
subst 3411 3412 3364 3422 3426
= 3405 3205
+ 3399 1
+ 3225 5
= 3429 3430
+ 3262 5
+ 3432 1
+ 3270 5
= 3433 3434
all 3435
spec 29 50 96
spec 3436 1 3437
spec 3431 5 3438
refl 3403
law 3440
subst 3428 3402 3407 3439 3441
subst 3406 3408 3364 3427 3442
addS 51 5
law 3444
subst 3401 3403 3364 3443 3445
+ 1 3391
= 3396 3447
refl 3394
law 3449
subst 3448 49 51 96 3450
subst 3397 3398 3364 3446 3451
mulS 6 1
law 3453
subst 3393 3394 3364 3452 3454
intro 3455
gen 3456
mp 3367 3390 3457
gen 3458
mp 54 3362 3459
intro 3460
* 5 45
= 3462 1
+ 1069 1
+ 3215 5
= 3465 1
spec 3 1 96
= 3465 13
refl 3464
law 3469
subst 3468 1069 0 3333 3470
subst 3466 2 1 3467 3471
mulS 1 0
law 3473
subst 3463 3464 1 3472 3474
gen 3475
mp 48 3461 3476
intro 3477
* 0 3205
= 3479 0
imp 43 3480
all 3481
* 0 0
= 3483 0
ind 43
mul0 0
law 3486
mp 3484 3485 3487
* 0 6
= 3489 1
+ 42 0
+ 3326 0
= 3492 1
add0 42
law 3494
subst 3493 42 0 96 3495
mulS 0 1
law 3497
subst 3490 3491 0 3496 3498
intro 3499
gen 3500
mp 3482 3488 3501
mp 44 3478 3502
intro 3503
+ 17 3205
= 3505 3206
imp 3506 37
imp 38 3507
all 3508
= 3219 3213
= 5 1
imp 3510 3511
ind 38
= 17 1
+ 17 0
= 3515 1
subst 3516 3213 1 3244 96
= 1 3515
add0 5
law 3519
refl 3219
law 3521
subst 3518 3219 5 3520 3522
subst 3514 3219 1 3517 3523
intro 3524
mp 3512 3513 3525
s 25
= 3527 9
inj 25 8
law 3529
s 195
= 3531 1
+ 97 6
= 3533 1
subst 3534 3206 9 3306 96
= 1 3533
addS 17 1
law 3537
refl 3505
law 3539
subst 3536 3505 3527 3538 3540
subst 3532 3505 9 3535 3541
mp 3528 3530 3542
mp 36 96 3543
intro 3544
intro 3545
gen 3546
mp 3509 3526 3547
gen 3548
gen 3549
mp 41 3504 3550
intro 3551
+ 97 18
= 3553 1
+ 3158 5
= 3555 1
+ 5 17
+ 3557 1
+ 17 97
+ 3559 1
+ 17 1930
= 3560 3561
+ 195 1
+ 97 8
= 3563 3564
all 3565
spec 23 5 96
spec 3566 17 3567
spec 3562 1 3568
= 3555 13
spec 1932 5 1933
refl 19
law 3572
subst 3570 18 3557 3571 3573
subst 3556 3558 31 3569 3574
= 1 3555
+ 3158 1
+ 97 25
= 3577 3578
+ 74 5
+ 3580 1
+ 74 8
= 3581 3582
all 3583
spec 23 17 96
spec 3584 5 3585
spec 3579 1 3586
subst 3576 19 20 3587 3573
subst 3554 19 31 3575 3588
gen 3589
gen 3590
gen 3591
mp 35 3552 3592
intro 3593
+ 17 13
+ 195 17
= 1 3596
spec 3584 1 3585
spec 3565 5 3598
refl 26
law 3600
subst 3597 26 3595 3599 3601
= 3553 1930
= 25 1899
spec 15 5 96
spec 3604 1 3605
refl 20
law 3607
subst 3603 8 13 3606 3608
subst 3554 3595 26 3602 3609
subst 3556 20 26 3610 3587
gen 3611
gen 3612
gen 3613
mp 30 3594 3614
intro 3615
+ 18 3205
+ 17 3206
= 3617 3618
imp 21 3619
all 3620
+ 8 0
+ 5 3213
= 3622 3623
ind 21
+ 18 0
= 3626 1
= 18 25
= 1 3219
refl 3213
law 3630
subst 3629 3213 1 3244 3631
refl 8
law 3633
subst 3628 1 3213 3632 3634
add0 8
law 3636
subst 3627 8 3623 3635 3637
mp 3624 3625 3638
+ 3158 6
= 3640 1
s 19
s 3555
= 3643 1
s 20
s 3553
= 3646 1
+ 17 9
+ 97 3254
= 3649 1930
= 1 3250
refl 3206
law 3652
subst 3651 3206 9 3306 3653
refl 3648
law 3655
subst 3650 9 3206 3654 3656
= 1 3649
addS 17 8
law 3659
subst 3658 3648 3645 3660 3656
subst 3647 3648 3618 3657 3661
= 3643 3205
refl 3642
law 3664
subst 3663 19 20 96 3665
subst 3644 3645 3618 3662 3666
addS 18 1
law 3668
subst 3641 3642 3618 3667 3669
intro 3670
gen 3671
mp 3621 3639 3672
gen 3673
gen 3674
mp 24 3616 3675
intro 3676
+ 3205 5
= 3206 3678
imp 14 3679
all 3680
= 3213 2
ind 14
= 3219 1
+ 0 5
= 1 3685
refl 2
law 3687
subst 3686 2 1 3467 3688
subst 3684 1 2 3689 3244
mp 3682 3683 3690
= 3250 1
= 3254 1
s 13
+ 6 17
= 1 3695
spec 11 1 96
spec 10 5 3697
refl 3678
law 3699
subst 3696 3678 3694 3698 3700
= 3254 3205
refl 9
law 3703
subst 3702 8 13 96 3704
subst 3693 3694 3678 3701 3705
subst 3692 9 3678 3706 3306
intro 3707
gen 3708
mp 3681 3691 3709
gen 3710
mp 16 3677 3711
intro 3712
+ 6 3205
s 3206
= 3714 3715
imp 10 3716
all 3717
+ 3205 0
s 3213
= 3719 3720
ind 10
+ 6 0
= 3723 1
= 6 3205
refl 3205
law 3726
subst 3725 1 3213 3632 3727
add0 3205
law 3729
subst 3724 3205 3720 3728 3730
mp 3721 3722 3731
+ 3391 6
= 3733 1
s 7
+ 3391 5
s 3736
= 3737 1
s 9
s 3254
= 3740 3205
refl 3739
law 3742
subst 3741 9 3206 3654 3743
= 3737 3205
refl 3735
law 3746
subst 3745 7 9 96 3747
subst 3738 3739 3715 3744 3748
addS 6 1
law 3750
subst 3734 3735 3715 3749 3751
intro 3752
gen 3753
mp 3718 3732 3754
gen 3755
mp 12 3713 3756
intro 3757
+ 0 3205
= 3759 3205
imp 3 3760
all 3761
+ 0 0
= 3763 0
ind 3
add0 0
law 3766
mp 3764 3765 3767
+ 0 6
= 3769 1
s 2
s 3685
= 3772 3205
refl 3771
law 3774
subst 3773 2 1 96 3775
addS 0 1
law 3777
subst 3770 3771 3205 3776 3778
intro 3779
gen 3780
mp 3762 3768 3781
mp 4 3758 3782"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n4 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n5 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, ((n4 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n5 + (n6 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
