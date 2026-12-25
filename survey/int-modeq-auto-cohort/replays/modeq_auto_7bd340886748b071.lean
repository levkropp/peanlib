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
v n6
+ 0 1
v n2
v n1
* 1 4
v n7
v n0
* 6 7
+ 5 8
+ 3 9
+ 2 10
v n4
+ 12 6
v n3
* 6 4
* 1 7
+ 15 16
+ 14 17
+ 13 18
= 11 19
bot
imp 20 21
all 22
imp 23 21
imp 24 21
all 25
imp 26 21
+ 0 10
+ 12 18
= 28 29
imp 30 21
all 31
imp 32 21
imp 33 21
all 34
imp 35 21
imp 27 36
imp 36 27
imp 38 21
imp 37 39
imp 40 21
all 41
all 42
all 43
all 44
all 45
all 46"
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
imp 94 89
+ 73 74
+ 96 79
+ 81 76
+ 98 86
= 97 99
imp 100 89
all 101
imp 102 89
imp 103 89
all 104
imp 105 89
imp 95 106
imp 106 95
hyp
v n8
* 110 1
+ 83 111
+ 82 112
+ 74 113
* 110 5
+ 115 77
+ 81 116
+ 73 117
= 114 118
imp 119 89
all 120
imp 121 89
imp 122 89
all 123
imp 124 89
v n9
* 126 1
+ 115 127
+ 81 128
+ 76 129
* 126 5
+ 131 111
+ 73 132
+ 74 133
= 130 134
imp 135 89
all 136
imp 137 89
imp 138 89
all 139
imp 140 89
+ 45 17
* 76 142
+ 143 111
+ 82 144
+ 74 145
* 110 142
+ 147 77
+ 81 148
+ 73 149
= 146 150
imp 151 89
all 152
imp 153 89
+ 45 5
spec 139 155 109
* 74 155
+ 157 77
+ 17 158
+ 73 159
* 76 155
+ 161 84
+ 82 162
+ 81 163
= 160 164
spec 152 1 109
* 97 45
* 99 0
+ 167 168
* 99 45
* 97 0
+ 170 171
= 169 172
+ 160 172
+ 164 172
= 174 175
+ 143 115
+ 82 177
+ 74 178
+ 179 1
+ 147 83
+ 81 181
+ 73 182
+ 183 1
= 180 184
= 179 183
imp 185 186
+ 45 82
* 110 188
* 126 17
+ 189 190
+ 81 191
+ 76 192
+ 193 1
= 194 8
= 193 5
imp 195 196
all 197
spec 40 160 109
spec 198 164 199
spec 187 172 200
mp 176 201 109
intro 202
+ 73 110
* 110 17
+ 205 83
+ 81 206
+ 204 207
* 208 45
+ 74 76
* 76 17
+ 211 115
+ 82 212
+ 210 213
* 214 0
+ 209 215
+ 179 216
= 217 1
+ 164 169
+ 183 216
= 184 220
* 214 45
* 208 0
+ 222 223
= 1 224
refl 169
law 226
subst 225 169 172 109 227
refl 175
law 229
subst 221 172 169 228 230
* 1 74
* 1 76
* 5 74
* 5 76
+ 73 210
+ 81 236
+ 82 237
+ 17 238
+ 235 239
+ 234 240
+ 233 241
+ 232 242
+ 183 224
= 1 244
= 244 1
+ 82 98
+ 235 247
+ 232 248
+ 17 96
+ 234 250
+ 233 251
+ 249 252
* 17 110
+ 81 204
+ 254 255
+ 235 256
* 5 110
* 17 76
+ 82 210
+ 259 260
+ 258 261
+ 257 262
= 263 1
+ 248 252
+ 232 265
+ 256 262
+ 235 267
+ 235 1
= 268 269
= 267 1
+ 234 239
+ 233 272
+ 235 273
+ 76 110
+ 74 275
+ 73 276
+ 81 277
+ 82 278
+ 259 279
+ 258 280
+ 254 281
= 282 1
+ 235 272
+ 233 284
+ 254 280
+ 258 286
+ 258 1
= 287 288
+ 259 1
+ 254 290
+ 254 1
+ 259 292
= 291 293
* 82 126
+ 295 8
+ 295 1
+ 5 297
= 296 298
all 299
spec 34 235 109
spec 300 234 301
spec 294 239 302
refl 285
law 304
subst 289 284 241 303 305
+ 254 288
+ 258 292
= 307 308
spec 300 233 301
spec 309 272 310
subst 283 285 242 306 311
+ 247 252
+ 235 313
+ 255 262
+ 254 315
= 316 292
= 315 1
+ 17 237
+ 234 319
+ 233 320
+ 82 321
+ 82 277
+ 259 323
+ 258 324
+ 81 325
= 326 1
+ 82 320
+ 233 328
+ 81 324
+ 258 330
= 331 288
= 330 1
+ 82 319
+ 234 334
+ 81 323
+ 259 336
= 337 290
+ 82 1
+ 81 339
+ 81 1
+ 82 341
= 340 342
+ 73 8
+ 73 1
+ 5 345
= 344 346
all 347
spec 34 82 109
spec 348 17 349
spec 343 237 350
refl 335
law 352
subst 338 334 239 351 353
+ 81 290
+ 259 341
= 355 356
spec 348 234 349
spec 357 319 358
subst 333 335 272 354 359
refl 329
law 361
subst 332 328 272 360 362
+ 81 288
+ 258 341
= 364 365
spec 348 233 349
spec 366 320 367
subst 327 329 273 363 368
+ 98 252
+ 82 370
+ 204 262
+ 81 372
= 373 341
= 372 1
+ 17 236
+ 234 376
+ 233 377
+ 81 378
+ 82 276
+ 259 380
+ 258 381
+ 73 382
= 383 1
+ 81 377
+ 233 385
+ 73 381
+ 258 387
= 388 288
= 387 1
+ 81 376
+ 234 391
+ 73 380
+ 259 393
= 394 290
+ 73 339
+ 82 345
= 396 397
+ 74 8
+ 74 1
+ 5 400
= 399 401
all 402
spec 34 81 109
spec 403 17 404
spec 398 236 405
refl 392
law 407
subst 395 391 319 406 408
+ 73 290
+ 259 345
= 410 411
spec 403 234 404
spec 412 376 413
subst 390 392 320 409 414
refl 386
law 416
subst 389 385 320 415 417
+ 73 288
+ 258 345
= 419 420
spec 403 233 404
spec 421 377 422
subst 384 386 321 418 423
+ 76 252
+ 81 425
+ 110 262
+ 73 427
= 428 345
= 427 1
+ 76 251
+ 233 431
+ 110 261
+ 258 433
= 434 288
= 433 1
+ 76 250
+ 234 437
+ 110 260
+ 259 439
= 440 290
= 439 1
+ 76 96
+ 17 443
+ 110 210
+ 82 445
= 446 339
= 445 1
+ 76 74
+ 73 449
+ 110 76
+ 74 451
= 452 400
+ 110 1
+ 1 110
= 454 455
spec 15 76 109
spec 456 74 457
refl 450
law 459
subst 453 449 210 458 460
+ 110 400
+ 74 454
= 462 463
+ 126 8
+ 126 1
+ 5 466
= 465 467
all 468
spec 34 76 109
spec 469 73 470
spec 464 74 471
subst 448 450 236 461 472
refl 444
law 474
subst 447 443 236 473 475
+ 110 339
+ 82 454
= 477 478
spec 469 17 470
spec 479 96 480
subst 442 444 376 476 481
refl 438
law 483
subst 441 437 376 482 484
+ 110 290
+ 259 454
= 486 487
spec 469 234 470
spec 488 250 489
subst 436 438 377 485 490
refl 432
law 492
subst 435 431 377 491 493
+ 110 288
+ 258 454
= 495 496
spec 469 233 470
spec 497 251 498
subst 430 432 378 494 499
refl 426
law 501
subst 429 425 378 500 502
+ 204 1
+ 73 454
= 504 505
+ 74 5
+ 507 1
= 508 399
all 509
spec 23 81 109
spec 510 76 511
spec 506 252 512
subst 375 426 379 503 513
subst 375 379 321 424 514
refl 371
law 516
subst 374 370 321 515 517
+ 255 1
+ 81 504
= 519 520
+ 73 5
+ 522 1
= 523 344
all 524
spec 23 82 109
spec 525 98 526
spec 521 252 527
subst 318 371 322 518 528
subst 318 322 273 369 529
refl 314
law 531
subst 317 313 273 530 532
+ 256 1
+ 254 519
= 534 535
+ 295 5
+ 537 1
= 538 296
all 539
spec 23 235 109
spec 540 247 541
spec 536 252 542
subst 271 314 274 533 543
subst 271 274 242 312 544
refl 266
law 546
subst 270 265 242 545 547
+ 257 1
+ 235 534
= 549 550
+ 254 5
+ 552 1
+ 254 8
= 553 554
all 555
spec 23 232 109
spec 556 248 557
spec 551 252 558
subst 264 266 243 548 559
+ 249 169
+ 257 224
= 562 549
= 224 1
+ 252 0
add0 252
law 566
+ 252 168
+ 262 223
+ 262 1
= 569 570
= 223 1
* 249 0
mul0 249
law 574
* 1 0
= 223 576
= 208 1
+ 235 82
+ 232 579
+ 98 580
+ 254 81
+ 235 582
+ 204 583
= 584 1
+ 82 76
+ 235 586
+ 232 587
+ 81 588
+ 81 110
+ 254 590
+ 235 591
+ 73 592
= 593 1
+ 81 587
+ 232 595
+ 73 591
+ 235 597
= 598 269
= 597 1
+ 81 586
+ 235 601
+ 73 590
+ 254 603
= 604 292
+ 73 341
+ 81 345
= 606 607
spec 403 82 404
spec 608 76 609
refl 602
law 611
subst 605 601 247 610 612
+ 73 292
+ 254 345
= 614 615
spec 403 235 404
spec 616 586 617
subst 600 602 248 613 618
refl 596
law 620
subst 599 595 248 619 621
+ 73 269
+ 235 345
= 623 624
spec 403 232 404
spec 625 587 626
subst 594 596 249 622 627
+ 76 580
+ 81 629
+ 110 583
+ 73 631
= 632 345
= 631 1
+ 76 579
+ 232 635
+ 110 582
+ 235 637
= 638 269
= 637 1
+ 76 82
+ 235 641
+ 110 81
+ 254 643
= 644 292
spec 456 82 457
refl 642
law 647
subst 645 641 586 646 648
+ 110 292
+ 254 454
= 650 651
spec 469 235 470
spec 652 82 653
subst 640 642 587 649 654
refl 636
law 656
subst 639 635 587 655 657
+ 110 269
+ 235 454
= 659 660
spec 469 232 470
spec 661 579 662
subst 634 636 588 658 663
refl 630
law 665
subst 633 629 588 664 666
spec 506 580 512
subst 585 630 589 667 668
subst 585 589 249 628 669
= 208 504
= 207 1
+ 232 235
+ 82 673
+ 235 254
+ 81 675
= 676 1
+ 82 235
+ 232 678
+ 81 254
+ 235 680
= 681 269
+ 1 81
= 341 683
spec 15 82 109
spec 684 235 685
refl 679
law 687
subst 682 678 579 686 688
+ 81 269
+ 235 341
= 690 691
spec 348 232 349
spec 692 235 693
subst 677 679 580 689 694
= 207 341
= 206 1
+ 235 232
+ 1 254
= 292 699
spec 15 235 109
spec 700 232 701
+ 235 84
+ 254 83
= 704 292
= 77 233
spec 57 74 109
spec 706 1 707
refl 703
law 709
subst 705 84 232 708 710
+ 1 83
= 206 712
* 1 110
= 111 714
spec 57 76 109
spec 715 5 716
refl 85
law 718
subst 713 83 235 717 719
subst 697 703 698 711 720
subst 697 698 673 702 721
refl 86
law 723
subst 696 85 673 722 724
subst 672 674 580 695 725
refl 99
law 727
subst 671 86 580 726 728
subst 578 581 249 670 729
refl 168
law 731
subst 577 99 249 730 732
subst 572 573 0 575 733
refl 568
law 735
subst 571 168 0 734 736
+ 1 223
= 224 738
= 222 1
* 252 45
* 262 45
= 742 1
* 233 45
* 251 45
+ 744 745
* 258 45
* 261 45
+ 747 748
= 749 1
+ 233 745
+ 258 748
= 752 288
= 748 1
* 234 45
* 250 45
+ 755 756
* 259 45
* 260 45
+ 758 759
= 760 1
+ 234 756
+ 259 759
= 763 290
= 759 1
* 17 45
* 96 45
+ 766 767
* 82 45
* 210 45
+ 769 770
= 771 1
+ 17 767
+ 82 770
= 774 339
= 770 1
* 73 45
* 74 45
+ 777 778
* 76 45
+ 778 780
= 781 1
+ 73 778
+ 74 780
= 784 400
spec 47 74 109
refl 783
law 787
subst 785 778 74 786 788
+ 1 780
= 781 790
spec 47 73 109
refl 779
law 793
subst 791 777 73 792 794
subst 782 783 96 789 795
* 210 1
+ 84 77
= 797 798
+ 76 5
* 800 1
+ 77 50
= 801 802
all 803
spec 71 73 109
spec 804 74 805
spec 799 45 806
subst 776 779 96 796 807
refl 773
law 809
subst 775 767 96 808 810
+ 1 770
= 771 812
spec 47 17 109
refl 768
law 815
subst 813 766 17 814 816
subst 772 773 250 811 817
* 260 1
* 82 1
+ 820 797
= 819 821
+ 81 5
* 823 1
* 81 1
+ 825 50
= 824 826
all 827
spec 71 17 109
spec 828 96 829
spec 822 45 830
subst 765 768 250 818 831
refl 762
law 833
subst 764 756 250 832 834
+ 1 759
= 760 836
spec 47 234 109
refl 757
law 839
subst 837 755 234 838 840
subst 761 762 251 835 841
* 261 1
* 259 1
+ 844 819
= 843 845
* 82 110
+ 847 5
* 848 1
* 847 1
+ 850 50
= 849 851
all 852
spec 71 234 109
spec 853 250 854
spec 846 45 855
subst 754 757 251 842 856
refl 751
law 858
subst 753 745 251 857 859
+ 1 748
= 749 861
spec 47 233 109
refl 746
law 864
subst 862 744 233 863 865
subst 750 751 252 860 866
* 262 1
* 258 1
+ 869 843
= 868 870
* 17 126
+ 872 5
* 873 1
* 872 1
+ 875 50
= 874 876
all 877
spec 71 233 109
spec 878 251 879
spec 871 45 880
subst 743 746 252 867 881
= 222 46
= 214 1
+ 234 17
+ 233 885
+ 96 886
+ 259 82
+ 258 888
+ 210 889
= 890 1
+ 17 74
+ 234 892
+ 233 893
+ 73 894
+ 259 586
+ 258 896
+ 74 897
= 898 1
+ 73 893
+ 233 900
+ 74 896
+ 258 902
= 903 288
= 902 1
+ 73 892
+ 234 906
+ 74 586
+ 259 908
= 909 290
+ 74 339
+ 82 400
= 911 912
+ 76 8
+ 76 1
+ 5 915
= 914 916
all 917
spec 34 73 109
spec 918 17 919
spec 913 74 920
refl 907
law 922
subst 910 906 250 921 923
+ 74 290
+ 259 400
= 925 926
spec 918 234 919
spec 927 892 928
subst 905 907 251 924 929
refl 901
law 931
subst 904 900 251 930 932
+ 74 288
+ 258 400
= 934 935
spec 918 233 919
spec 936 893 937
subst 899 901 252 933 938
+ 74 886
+ 73 940
+ 76 889
+ 74 942
= 943 400
= 942 1
+ 74 885
+ 233 946
+ 76 888
+ 258 948
= 949 288
= 948 1
+ 74 17
+ 234 952
+ 259 641
= 954 290
+ 1 76
= 915 956
spec 15 74 109
spec 957 17 958
refl 953
law 960
subst 955 952 892 959 961
+ 76 290
+ 259 915
= 963 964
+ 110 8
+ 5 454
= 966 967
all 968
spec 34 74 109
spec 969 234 970
spec 965 17 971
subst 951 953 893 962 972
refl 947
law 974
subst 950 946 893 973 975
+ 76 288
+ 258 915
= 977 978
spec 969 233 970
spec 979 885 980
subst 945 947 894 976 981
refl 941
law 983
subst 944 940 894 982 984
+ 210 1
+ 74 915
= 986 987
+ 800 1
= 989 914
all 990
spec 23 73 109
spec 991 74 992
spec 988 886 993
subst 891 941 895 985 994
subst 891 895 252 939 995
= 214 986
= 213 1
+ 233 234
+ 17 999
+ 258 259
+ 82 1001
= 1002 1
+ 17 234
+ 233 1004
+ 82 259
+ 258 1006
= 1007 288
+ 1 82
= 339 1009
spec 15 17 109
spec 1010 234 1011
refl 1005
law 1013
subst 1008 1004 885 1012 1014
+ 82 288
+ 258 339
= 1016 1017
+ 81 8
+ 5 341
= 1019 1020
all 1021
spec 34 17 109
spec 1022 233 1023
spec 1018 234 1024
subst 1003 1005 886 1015 1025
= 213 339
= 212 1
+ 234 233
+ 1 259
= 290 1030
spec 15 234 109
spec 1031 233 1032
+ 234 77
+ 259 115
= 1035 290
spec 715 1 716
refl 1034
law 1038
subst 1036 77 233 1037 1039
+ 1 115
= 212 1041
spec 706 5 707
refl 78
law 1044
subst 1042 75 234 1043 1045
subst 1028 1034 1029 1040 1046
subst 1028 1029 999 1033 1047
refl 79
law 1049
subst 1027 78 999 1048 1050
subst 998 1000 886 1026 1051
refl 97
law 1053
subst 997 79 886 1052 1054
subst 884 887 252 996 1055
refl 167
law 1057
subst 883 97 252 1056 1058
subst 740 741 252 882 1059
subst 739 167 252 1060 227
subst 564 568 565 737 1061
subst 564 565 252 567 1062
refl 561
law 1064
subst 563 169 252 1063 1065
+ 1 224
= 244 1067
= 183 1
= 183 345
= 182 1
+ 235 76
+ 232 1072
+ 82 1073
+ 254 110
+ 235 1075
+ 81 1076
= 1077 1
+ 82 1072
+ 232 1079
+ 81 1075
+ 235 1081
= 1082 269
+ 81 292
+ 254 341
= 1084 1085
spec 348 235 349
spec 1086 76 1087
refl 1080
law 1089
subst 1083 1079 587 1088 1090
spec 692 1072 693
subst 1078 1080 588 1091 1092
= 182 341
= 181 1
+ 1072 232
+ 1075 235
= 1097 1
+ 232 76
+ 235 1099
+ 254 269
+ 235 292
= 1101 1102
spec 300 232 301
spec 1103 76 1104
+ 76 232
+ 235 1106
+ 110 235
+ 254 1108
= 1109 292
spec 456 232 457
refl 1107
law 1112
subst 1110 1106 1099 1111 1113
+ 1075 1
= 1115 651
spec 540 76 541
spec 1116 232 1117
subst 1098 1107 1100 1114 1118
subst 1098 1100 1073 1105 1119
+ 1072 84
+ 1075 83
= 1122 1115
refl 1121
law 1124
subst 1123 84 232 708 1125
= 181 712
= 147 1
+ 76 235
spec 456 235 457
+ 780 83
* 110 45
+ 1132 205
= 1133 1
+ 76 83
+ 110 205
= 1136 454
refl 1135
law 1138
subst 1137 83 235 717 1139
+ 1 205
= 1133 1141
spec 47 76 109
refl 1131
law 1144
subst 1142 780 76 1143 1145
subst 1134 1135 1129 1140 1146
+ 45 1
* 110 1148
+ 1132 111
= 1149 1150
* 126 8
+ 131 127
= 1152 1153
all 1154
spec 65 76 109
spec 1155 45 1156
spec 1151 5 1157
subst 1128 1131 1129 1147 1158
subst 1128 1129 1072 1130 1159
refl 162
law 1161
subst 1127 161 1072 1160 1162
subst 1095 1121 1096 1126 1163
subst 1095 1096 1073 1120 1164
refl 163
law 1166
subst 1094 162 1073 1165 1167
subst 1071 1074 588 1093 1168
refl 164
law 1170
subst 1070 163 588 1169 1171
subst 1069 589 249 628 1172
refl 219
law 1174
subst 1068 164 249 1173 1175
subst 246 561 253 1066 1176
subst 246 253 243 560 1177
subst 245 219 243 1178 1175
+ 252 249
+ 262 257
= 1181 1
+ 232 241
+ 233 1183
+ 258 269
+ 235 288
= 1185 1186
+ 872 8
+ 872 1
+ 5 1189
= 1188 1190
all 1191
spec 34 233 109
spec 1192 232 1193
spec 1187 241 1194
+ 251 249
+ 233 1196
+ 261 257
+ 258 1198
= 1199 288
= 1198 1
+ 232 240
+ 234 1202
+ 259 269
+ 235 290
= 1204 1205
+ 847 8
+ 847 1
+ 5 1208
= 1207 1209
all 1210
spec 34 234 109
spec 1211 232 1212
spec 1206 240 1213
+ 250 249
+ 234 1215
+ 260 257
+ 259 1217
= 1218 290
= 1217 1
+ 235 238
+ 232 1221
+ 17 1222
+ 254 278
+ 235 1224
+ 82 1225
= 1226 1
+ 17 1221
+ 232 1228
+ 82 1224
+ 235 1230
= 1231 269
+ 82 292
+ 254 339
= 1233 1234
spec 1022 235 1023
spec 1235 238 1236
refl 1229
law 1238
subst 1232 1228 240 1237 1239
+ 82 269
+ 235 339
= 1241 1242
spec 1022 232 1023
spec 1243 1221 1244
subst 1227 1229 1202 1240 1245
+ 96 249
+ 17 1247
+ 210 257
+ 82 1249
= 1250 339
= 1249 1
+ 81 210
+ 82 1253
+ 235 1254
+ 232 1255
+ 73 1256
+ 73 275
+ 81 1258
+ 254 1259
+ 235 1260
+ 74 1261
= 1262 1
+ 73 1255
+ 232 1264
+ 74 1260
+ 235 1266
= 1267 269
= 1266 1
+ 73 1254
+ 235 1270
+ 74 1259
+ 254 1272
= 1273 292
= 1272 1
+ 73 1253
+ 82 1276
+ 74 1258
+ 81 1278
= 1279 341
+ 74 345
+ 73 400
= 1281 1282
spec 918 81 919
spec 1283 210 1284
refl 1277
law 1286
subst 1280 1276 237 1285 1287
+ 74 341
+ 81 400
= 1289 1290
spec 918 82 919
spec 1291 1253 1292
subst 1275 1277 238 1288 1293
refl 1271
law 1295
subst 1274 1270 238 1294 1296
+ 74 292
+ 254 400
= 1298 1299
spec 918 235 919
spec 1300 1254 1301
subst 1269 1271 1221 1297 1302
refl 1265
law 1304
subst 1268 1264 1221 1303 1305
+ 74 269
+ 235 400
= 1307 1308
spec 918 232 919
spec 1309 1255 1310
subst 1263 1265 1222 1306 1311
+ 74 249
+ 73 1313
+ 76 257
+ 74 1315
= 1316 400
= 1315 1
+ 74 248
+ 232 1319
+ 76 256
+ 235 1321
= 1322 269
= 1321 1
+ 74 247
+ 235 1325
+ 76 255
+ 254 1327
= 1328 292
= 1327 1
+ 74 98
+ 82 1331
+ 76 204
+ 81 1333
= 1334 341
+ 76 345
+ 73 915
= 1336 1337
spec 969 81 970
spec 1338 76 1339
refl 1332
law 1341
subst 1335 1331 1253 1340 1342
+ 76 341
+ 81 915
= 1344 1345
spec 969 82 970
spec 1346 98 1347
subst 1330 1332 1254 1343 1348
refl 1326
law 1350
subst 1329 1325 1254 1349 1351
+ 76 292
+ 254 915
= 1353 1354
spec 969 235 970
spec 1355 247 1356
subst 1324 1326 1255 1352 1357
refl 1320
law 1359
subst 1323 1319 1255 1358 1360
+ 76 269
+ 235 915
= 1362 1363
spec 969 232 970
spec 1364 248 1365
subst 1318 1320 1256 1361 1366
refl 1314
law 1368
subst 1317 1313 1256 1367 1369
spec 988 249 993
subst 1252 1314 1257 1370 1371
subst 1252 1257 1222 1312 1372
refl 1248
law 1374
subst 1251 1247 1222 1373 1375
+ 260 1
+ 82 986
= 1377 1378
+ 823 1
= 1380 1019
all 1381
spec 23 17 109
spec 1382 96 1383
spec 1379 249 1384
subst 1220 1248 1223 1376 1385
subst 1220 1223 1202 1246 1386
refl 1216
law 1388
subst 1219 1215 1202 1387 1389
+ 261 1
+ 259 1377
= 1391 1392
+ 848 1
= 1394 1207
all 1395
spec 23 234 109
spec 1396 250 1397
spec 1393 249 1398
subst 1201 1216 1203 1390 1399
subst 1201 1203 1183 1214 1400
refl 1197
law 1402
subst 1200 1196 1183 1401 1403
+ 258 1391
= 570 1405
+ 873 1
= 1407 1188
all 1408
spec 23 233 109
spec 1409 251 1410
spec 1406 249 1411
subst 1182 1197 1184 1404 1412
subst 1182 1184 243 1195 1413
+ 252 172
+ 262 216
= 1416 570
= 216 1
+ 249 0
add0 249
law 1420
+ 249 171
+ 257 215
= 1423 549
= 215 1
* 252 0
mul0 252
law 1427
= 215 576
refl 171
law 1430
subst 1429 97 252 1056 1431
subst 1425 1426 0 1428 1432
refl 1422
law 1434
subst 1424 171 0 1433 1435
+ 1 215
= 216 1437
= 209 1
* 249 45
* 257 45
= 1441 1
* 232 45
* 248 45
+ 1443 1444
* 235 45
* 256 45
+ 1446 1447
= 1448 1
+ 232 1444
+ 235 1447
= 1451 269
= 1447 1
* 247 45
+ 1446 1454
* 254 45
* 255 45
+ 1456 1457
= 1458 1
+ 235 1454
+ 254 1457
= 1461 292
= 1457 1
* 98 45
+ 769 1464
* 81 45
* 204 45
+ 1466 1467
= 1468 1
+ 82 1464
+ 81 1467
= 1471 341
= 1467 1
+ 1466 780
+ 777 1132
= 1475 1
+ 81 780
+ 73 1132
= 1478 345
refl 1477
law 1480
subst 1479 780 76 1143 1481
+ 1 1132
= 1475 1483
spec 47 81 109
refl 1474
law 1486
subst 1484 1466 81 1485 1487
subst 1476 1477 98 1482 1488
* 204 1
* 73 1
+ 1491 111
= 1490 1492
* 507 1
+ 84 50
= 1494 1495
all 1496
spec 71 81 109
spec 1497 76 1498
spec 1493 45 1499
subst 1473 1474 98 1489 1500
refl 1470
law 1502
subst 1472 1464 98 1501 1503
+ 1 1467
= 1468 1505
spec 47 82 109
refl 1465
law 1508
subst 1506 769 82 1507 1509
subst 1469 1470 247 1504 1510
* 255 1
+ 825 1490
= 1512 1513
* 522 1
+ 1491 50
= 1515 1516
all 1517
spec 71 82 109
spec 1518 98 1519
spec 1514 45 1520
subst 1463 1465 247 1511 1521
refl 1460
law 1523
subst 1462 1454 247 1522 1524
+ 1 1457
= 1458 1526
spec 47 235 109
refl 1455
law 1529
subst 1527 1446 235 1528 1530
subst 1459 1460 248 1525 1531
* 256 1
* 254 1
+ 1534 1512
= 1533 1535
* 537 1
* 295 1
+ 1538 50
= 1537 1539
all 1540
spec 71 235 109
spec 1541 247 1542
spec 1536 45 1543
subst 1453 1455 248 1532 1544
refl 1450
law 1546
subst 1452 1444 248 1545 1547
+ 1 1447
= 1448 1549
spec 47 232 109
refl 1445
law 1552
subst 1550 1443 232 1551 1553
subst 1449 1450 249 1548 1554
* 257 1
* 235 1
+ 1557 1533
= 1556 1558
* 552 1
+ 1534 50
= 1560 1561
all 1562
spec 71 232 109
spec 1563 248 1564
spec 1559 45 1565
subst 1442 1445 249 1555 1566
= 209 46
refl 170
law 1569
subst 1568 99 249 730 1570
subst 1439 1440 249 1567 1571
refl 172
law 1573
subst 1438 170 249 1572 1574
subst 1418 1422 1419 1436 1575
subst 1418 1419 249 1421 1576
refl 1415
law 1578
subst 1417 172 249 1577 1579
+ 1 216
= 217 1581
= 179 1
= 179 400
= 178 1
+ 234 74
+ 233 1586
+ 17 1587
+ 259 76
+ 258 1589
+ 82 1590
= 1591 1
+ 17 1586
+ 233 1593
+ 82 1589
+ 258 1595
= 1596 288
+ 82 290
+ 259 339
= 1598 1599
spec 1022 234 1023
spec 1600 74 1601
refl 1594
law 1603
subst 1597 1593 893 1602 1604
spec 1018 1586 1024
subst 1592 1594 894 1605 1606
= 178 339
= 177 1
+ 1586 233
+ 1589 258
= 1611 1
+ 233 74
+ 234 1613
+ 259 288
+ 258 290
= 1615 1616
spec 1211 233 1212
spec 1617 74 1618
+ 74 233
+ 234 1620
+ 76 258
+ 259 1622
= 1623 290
spec 957 233 958
refl 1621
law 1626
subst 1624 1620 1613 1625 1627
+ 1589 1
= 1629 964
spec 1396 74 1397
spec 1630 233 1631
subst 1612 1621 1614 1628 1632
subst 1612 1614 1587 1619 1633
+ 1586 77
+ 1589 115
= 1636 1629
refl 1635
law 1638
subst 1637 77 233 1037 1639
= 177 1041
= 143 1
+ 74 234
spec 957 234 958
+ 778 75
+ 780 211
= 1646 1
+ 74 75
+ 76 211
= 1649 915
refl 1648
law 1651
subst 1650 75 234 1043 1652
+ 1 211
= 1646 1654
refl 1645
law 1656
subst 1655 778 74 786 1657
subst 1647 1648 1643 1653 1658
* 76 1148
+ 780 77
= 1660 1661
* 110 8
+ 115 111
= 1663 1664
all 1665
spec 65 74 109
spec 1666 45 1667
spec 1662 5 1668
subst 1642 1645 1643 1659 1669
subst 1642 1643 1586 1644 1670
refl 158
law 1672
subst 1641 157 1586 1671 1673
subst 1609 1635 1610 1640 1674
subst 1609 1610 1587 1634 1675
refl 159
law 1677
subst 1608 158 1587 1676 1678
subst 1585 1588 894 1607 1679
refl 160
law 1681
subst 1584 159 894 1680 1682
subst 1583 895 252 939 1683
refl 174
law 1685
subst 1582 160 252 1684 1686
subst 218 1415 1180 1580 1687
subst 218 1180 243 1414 1688
subst 218 243 219 1179 1689
subst 218 219 175 231 1690
mp 176 203 1691
intro 1692
+ 46 223
+ 209 576
= 1694 1695
= 1 214
subst 1697 97 99 109 1054
+ 170 168
refl 1699
law 1700
subst 1696 99 97 1698 1701
mp 173 1693 1702
mp 165 166 1703
intro 1704
mp 154 156 1705
intro 1706
mp 141 109 1707
intro 1708
gen 1709
mp 102 109 1710
intro 1711
dne 1712
mp 125 109 1713
intro 1714
gen 1715
mp 105 109 1716
intro 1717
dne 1718
intro 1719
mp 108 109 1720
+ 210 113
+ 204 117
= 1722 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
+ 275 129
+ 74 126
+ 1732 133
= 1731 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
+ 211 111
+ 82 1741
+ 210 1742
+ 205 77
+ 81 1744
+ 204 1745
= 1743 1746
imp 1747 89
all 1748
imp 1749 89
spec 1738 5 109
+ 75 1660
+ 17 1752
+ 96 1753
* 74 1148
+ 83 1755
+ 82 1756
+ 98 1757
= 1754 1758
spec 1748 1148 109
* 80 45
* 87 0
+ 1761 1762
* 87 45
* 80 0
+ 1764 1765
= 1763 1766
+ 1754 1766
+ 1758 1766
= 1768 1769
* 110 155
+ 211 1771
+ 82 1772
+ 210 1773
+ 1774 1
+ 205 161
+ 81 1776
+ 204 1777
+ 1778 1
= 1775 1779
= 1774 1778
imp 1780 1781
* 110 82
* 126 142
+ 1783 1784
+ 81 1785
+ 275 1786
+ 1787 1
= 1788 8
= 1787 5
imp 1789 1790
all 1791
spec 40 1754 109
spec 1792 1758 1793
spec 1782 1766 1794
mp 1770 1795 109
intro 1796
+ 73 207
* 1798 45
+ 74 213
* 1800 0
+ 1799 1801
+ 1774 1802
= 1803 1
+ 1758 1763
+ 1778 1802
= 1779 1806
* 1800 45
* 1798 0
+ 1808 1809
= 1 1810
refl 1763
law 1812
subst 1811 1763 1766 109 1813
refl 1769
law 1815
subst 1807 1766 1763 1814 1816
+ 1778 1810
= 1 1818
= 1818 1
+ 17 73
+ 234 1821
+ 233 1822
+ 1256 1823
+ 82 74
+ 259 1825
+ 258 1826
+ 1261 1827
= 1828 1
+ 1255 1823
+ 232 1830
+ 1260 1827
+ 235 1832
= 1833 269
= 1832 1
+ 1254 1823
+ 235 1836
+ 1259 1827
+ 254 1838
= 1839 292
= 1838 1
+ 1253 1823
+ 82 1842
+ 1258 1827
+ 81 1844
= 1845 341
= 1844 1
+ 210 1823
+ 81 1848
+ 275 1827
+ 73 1850
= 1851 345
= 1850 1
+ 73 76
+ 17 1854
+ 234 1855
+ 233 1856
+ 74 1857
+ 74 110
+ 82 1859
+ 259 1860
+ 258 1861
+ 76 1862
= 1863 1
+ 74 1856
+ 233 1865
+ 76 1861
+ 258 1867
= 1868 288
= 1867 1
+ 74 1855
+ 234 1871
+ 76 1860
+ 259 1873
= 1874 290
= 1873 1
+ 74 1854
+ 17 1877
+ 76 1859
+ 82 1879
= 1880 339
+ 76 400
= 1882 987
spec 969 73 970
spec 1883 76 1884
refl 1878
law 1886
subst 1881 1877 236 1885 1887
+ 76 339
+ 82 915
= 1889 1890
spec 969 17 970
spec 1891 1854 1892
subst 1876 1878 376 1888 1893
refl 1872
law 1895
subst 1875 1871 376 1894 1896
spec 965 1855 971
subst 1870 1872 377 1897 1898
refl 1866
law 1900
subst 1869 1865 377 1899 1901
spec 979 1856 980
subst 1864 1866 378 1902 1903
+ 76 1823
+ 74 1905
+ 110 1827
+ 76 1907
= 1908 915
= 1907 1
+ 76 1822
+ 233 1911
+ 110 1826
+ 258 1913
= 1914 288
= 1913 1
+ 76 1821
+ 234 1917
+ 110 1825
+ 259 1919
= 1920 290
= 1919 1
+ 76 73
+ 17 1923
+ 110 74
+ 82 1925
= 1926 339
spec 456 73 457
refl 1924
law 1929
subst 1927 1923 1854 1928 1930
spec 479 73 480
subst 1922 1924 1855 1931 1932
refl 1918
law 1934
subst 1921 1917 1855 1933 1935
spec 488 1821 489
subst 1916 1918 1856 1936 1937
refl 1912
law 1939
subst 1915 1911 1856 1938 1940
spec 497 1822 498
subst 1910 1912 1857 1941 1942
refl 1906
law 1944
subst 1909 1905 1857 1943 1945
+ 275 1
+ 76 454
= 1947 1948
+ 110 5
+ 1950 1
= 1951 966
all 1952
spec 23 74 109
spec 1953 76 1954
spec 1949 1823 1955
subst 1853 1906 1858 1946 1956
subst 1853 1858 378 1904 1957
refl 1849
law 1959
subst 1852 1848 378 1958 1960
+ 1258 1
+ 73 1947
= 1962 1963
spec 510 210 511
spec 1964 1823 1965
subst 1847 1849 379 1961 1966
subst 1847 379 321 424 1967
refl 1843
law 1969
subst 1846 1842 321 1968 1970
+ 1259 1
+ 81 1962
= 1972 1973
spec 525 1253 526
spec 1974 1823 1975
subst 1841 1843 322 1971 1976
subst 1841 322 273 369 1977
refl 1837
law 1979
subst 1840 1836 273 1978 1980
+ 1260 1
+ 254 1972
= 1982 1983
spec 540 1254 541
spec 1984 1823 1985
subst 1835 1837 274 1981 1986
subst 1835 274 242 312 1987
refl 1831
law 1989
subst 1834 1830 242 1988 1990
+ 1261 1
+ 235 1982
= 1992 1993
spec 556 1255 557
spec 1994 1823 1995
subst 1829 1831 243 1991 1996
+ 1256 1763
+ 1261 1810
= 1999 1992
= 1810 1
+ 1823 0
add0 1823
law 2003
+ 1823 1762
+ 1827 1809
+ 1827 1
= 2006 2007
= 1809 1
+ 82 81
+ 235 2010
+ 232 2011
* 2012 0
mul0 2012
law 2014
= 1809 576
= 1798 1
+ 81 580
+ 73 583
= 2019 1
+ 81 579
+ 232 2021
+ 73 582
+ 235 2023
= 2024 269
= 2023 1
+ 81 82
+ 235 2027
+ 73 81
+ 254 2029
= 2030 292
+ 1 73
= 345 2032
spec 15 81 109
spec 2033 82 2034
refl 2028
law 2036
subst 2031 2027 2010 2035 2037
spec 616 82 617
subst 2026 2028 2011 2038 2039
refl 2022
law 2041
subst 2025 2021 2011 2040 2042
spec 625 579 626
subst 2020 2022 2012 2043 2044
= 1798 345
refl 87
law 2047
subst 2046 86 580 726 2048
subst 2017 2018 2012 2045 2049
refl 1762
law 2051
subst 2016 87 2012 2050 2052
subst 2009 2013 0 2015 2053
refl 2005
law 2055
subst 2008 1762 0 2054 2056
+ 1 1809
= 1810 2058
= 1808 1
* 1823 45
* 1827 45
= 2062 1
* 1822 45
+ 744 2064
* 1826 45
+ 747 2066
= 2067 1
+ 233 2064
+ 258 2066
= 2070 288
= 2066 1
* 1821 45
+ 755 2073
* 1825 45
+ 758 2075
= 2076 1
+ 234 2073
+ 259 2075
= 2079 290
= 2075 1
+ 766 777
+ 769 778
= 2083 1
+ 17 777
+ 82 778
= 2086 339
refl 2085
law 2088
subst 2087 777 73 792 2089
+ 1 778
= 2083 2091
refl 2082
law 2093
subst 2092 766 17 814 2094
subst 2084 2085 1821 2090 2095
* 1825 1
+ 820 84
= 2097 2098
spec 828 73 829
spec 2099 45 2100
subst 2081 2082 1821 2096 2101
refl 2078
law 2103
subst 2080 2073 1821 2102 2104
+ 1 2075
= 2076 2106
refl 2074
law 2108
subst 2107 755 234 838 2109
subst 2077 2078 1822 2105 2110
* 1826 1
+ 844 2097
= 2112 2113
spec 853 1821 854
spec 2114 45 2115
subst 2072 2074 1822 2111 2116
refl 2069
law 2118
subst 2071 2064 1822 2117 2119
+ 1 2066
= 2067 2121
refl 2065
law 2123
subst 2122 744 233 863 2124
subst 2068 2069 1823 2120 2125
* 1827 1
+ 869 2112
= 2127 2128
spec 878 1822 879
spec 2129 45 2130
subst 2063 2065 1823 2126 2131
= 1808 46
= 1800 1
+ 73 886
+ 74 889
= 2136 1
+ 73 885
+ 233 2138
+ 74 888
+ 258 2140
= 2141 288
= 2140 1
+ 73 17
+ 234 2144
+ 74 82
+ 259 2146
= 2147 290
+ 1 74
= 400 2149
spec 15 73 109
spec 2150 17 2151
refl 2145
law 2153
subst 2148 2144 1821 2152 2154
spec 927 17 928
subst 2143 2145 1822 2155 2156
refl 2139
law 2158
subst 2142 2138 1822 2157 2159
spec 936 885 937
subst 2137 2139 1823 2160 2161
= 1800 400
refl 80
law 2164
subst 2163 79 886 1052 2165
subst 2134 2135 1823 2162 2166
refl 1761
law 2168
subst 2133 80 1823 2167 2169
subst 2060 2061 1823 2132 2170
subst 2059 1761 1823 2171 1813
subst 2001 2005 2002 2057 2172
subst 2001 2002 1823 2004 2173
refl 1998
law 2175
subst 2000 1763 1823 2174 2176
+ 1 1810
= 1818 2178
= 1778 1
+ 235 1825
+ 232 2181
+ 98 2182
+ 254 98
+ 235 2184
+ 204 2185
= 2186 1
+ 235 260
+ 232 2188
+ 81 2189
+ 81 275
+ 254 2191
+ 235 2192
+ 73 2193
= 2194 1
+ 81 2188
+ 232 2196
+ 73 2192
+ 235 2198
= 2199 269
= 2198 1
+ 81 260
+ 235 2202
+ 73 2191
+ 254 2204
= 2205 292
spec 608 210 609
refl 2203
law 2208
subst 2206 2202 1254 2207 2209
spec 616 260 617
subst 2201 2203 1255 2210 2211
refl 2197
law 2213
subst 2200 2196 1255 2212 2214
spec 625 2188 626
subst 2195 2197 1256 2215 2216
+ 76 2182
+ 81 2218
+ 110 2185
+ 73 2220
= 2221 345
= 2220 1
+ 76 2181
+ 232 2224
+ 110 2184
+ 235 2226
= 2227 269
= 2226 1
+ 76 1825
+ 235 2230
+ 110 98
+ 254 2232
= 2233 292
= 2232 1
+ 82 449
+ 81 451
= 2237 341
refl 2236
law 2239
subst 2238 449 210 458 2240
+ 110 341
+ 81 454
= 2242 2243
spec 469 82 470
spec 2244 74 2245
subst 2235 2236 260 2241 2246
refl 2231
law 2248
subst 2234 2230 260 2247 2249
spec 652 1825 653
subst 2229 2231 2188 2250 2251
refl 2225
law 2253
subst 2228 2224 2188 2252 2254
spec 661 2181 662
subst 2223 2225 2189 2255 2256
refl 2219
law 2258
subst 2222 2218 2189 2257 2259
spec 506 2182 512
subst 2187 2219 2190 2260 2261
subst 2187 2190 1256 2217 2262
= 1778 504
= 1777 1
+ 235 74
+ 232 2266
+ 82 2267
+ 254 76
+ 235 2269
+ 81 2270
= 2271 1
+ 82 2266
+ 232 2273
+ 81 2269
+ 235 2275
= 2276 269
spec 1086 74 1087
refl 2274
law 2279
subst 2277 2273 2181 2278 2280
spec 692 2266 693
subst 2272 2274 2182 2281 2282
= 1777 341
= 1776 1
+ 232 74
+ 235 2286
spec 1103 74 1104
+ 235 1755
+ 254 161
= 2290 292
= 161 1
+ 74 232
spec 957 232 958
+ 778 84
= 1131 1
+ 74 84
= 1135 915
refl 2297
law 2299
subst 2298 84 232 708 2300
= 1131 712
refl 2295
law 2303
subst 2302 778 74 786 2304
subst 2296 2297 2293 2301 2305
spec 1662 1 1668
subst 2292 2295 2293 2306 2307
subst 2292 2293 2286 2294 2308
refl 2289
law 2310
subst 2291 1755 2286 2309 2311
+ 1 161
= 1776 2313
refl 1756
law 2315
subst 2314 83 235 717 2316
subst 2285 2289 2287 2312 2317
subst 2285 2287 2267 2288 2318
refl 1757
law 2320
subst 2284 1756 2267 2319 2321
subst 2265 2268 2182 2283 2322
refl 1758
law 2324
subst 2264 1757 2182 2323 2325
subst 2180 2183 1256 2263 2326
refl 1805
law 2328
subst 2179 1758 1256 2327 2329
subst 1820 1998 1824 2177 2330
subst 1820 1824 243 1997 2331
subst 1819 1805 243 2332 2329
+ 378 2012
+ 81 73
+ 254 2335
+ 235 2336
+ 382 2337
= 2338 1
+ 377 2012
+ 233 2340
+ 381 2337
+ 258 2342
= 2343 288
= 2342 1
+ 376 2012
+ 234 2346
+ 380 2337
+ 259 2348
= 2349 290
= 2348 1
+ 236 2012
+ 17 2352
+ 276 2337
+ 82 2354
= 2355 339
= 2354 1
+ 210 2012
+ 73 2358
+ 275 2337
+ 74 2360
= 2361 400
= 2360 1
+ 76 2012
+ 74 2364
+ 110 2337
+ 76 2366
= 2367 915
= 2366 1
+ 76 2011
+ 232 2370
+ 110 2336
+ 235 2372
= 2373 269
= 2372 1
+ 76 2010
+ 235 2376
+ 110 2335
+ 254 2378
= 2379 292
= 2378 1
+ 76 81
+ 82 2382
+ 110 73
+ 81 2384
= 2385 341
spec 456 81 457
refl 2383
law 2388
subst 2386 2382 98 2387 2389
spec 2244 81 2245
subst 2381 2383 247 2390 2391
refl 2377
law 2393
subst 2380 2376 247 2392 2394
spec 652 2010 653
subst 2375 2377 248 2395 2396
refl 2371
law 2398
subst 2374 2370 248 2397 2399
spec 661 2011 662
subst 2369 2371 249 2400 2401
refl 2365
law 2403
subst 2368 2364 249 2402 2404
spec 1949 2012 1955
subst 2363 2365 1313 2405 2406
subst 2363 1313 1256 1367 2407
refl 2359
law 2409
subst 2362 2358 1256 2408 2410
+ 276 1
+ 74 1947
= 2412 2413
spec 991 210 992
spec 2414 2012 2415
subst 2357 2359 1257 2411 2416
subst 2357 1257 1222 1312 2417
refl 2353
law 2419
subst 2356 2352 1222 2418 2420
+ 380 1
+ 82 2412
= 2422 2423
spec 1382 236 1383
spec 2424 2012 2425
subst 2351 2353 1223 2421 2426
subst 2351 1223 1202 1246 2427
refl 2347
law 2429
subst 2350 2346 1202 2428 2430
+ 381 1
+ 259 2422
= 2432 2433
spec 1396 376 1397
spec 2434 2012 2435
subst 2345 2347 1203 2431 2436
subst 2345 1203 1183 1214 2437
refl 2341
law 2439
subst 2344 2340 1183 2438 2440
+ 382 1
+ 258 2432
= 2442 2443
spec 1409 377 1410
spec 2444 2012 2445
subst 2339 2341 1184 2441 2446
subst 2339 1184 243 1195 2447
+ 378 1766
+ 382 1802
= 2450 2442
= 1802 1
+ 2012 0
add0 2012
law 2454
+ 2012 1765
+ 2337 1801
+ 2337 1
= 2457 2458
= 1801 1
* 1823 0
mul0 1823
law 2462
= 1801 576
refl 1765
law 2465
subst 2464 80 1823 2167 2466
subst 2460 2461 0 2463 2467
refl 2456
law 2469
subst 2459 1765 0 2468 2470
+ 1 1801
= 1802 2472
= 1799 1
* 2012 45
* 2337 45
= 2476 1
* 2011 45
+ 1443 2478
* 2336 45
+ 1446 2480
= 2481 1
+ 232 2478
+ 235 2480
= 2484 269
= 2480 1
* 2010 45
+ 1446 2487
* 2335 45
+ 1456 2489
= 2490 1
+ 235 2487
+ 254 2489
= 2493 292
= 2489 1
+ 769 1466
+ 1466 777
= 2497 1
+ 82 1466
+ 81 777
= 2500 341
refl 2499
law 2502
subst 2501 1466 81 1485 2503
+ 1 777
= 2497 2505
refl 2496
law 2507
subst 2506 769 82 1507 2508
subst 2498 2499 2010 2504 2509
* 2335 1
+ 825 1491
= 2511 2512
spec 1518 81 1519
spec 2513 45 2514
subst 2495 2496 2010 2510 2515
refl 2492
law 2517
subst 2494 2487 2010 2516 2518
+ 1 2489
= 2490 2520
refl 2488
law 2522
subst 2521 1446 235 1528 2523
subst 2491 2492 2011 2519 2524
* 2336 1
+ 1534 2511
= 2526 2527
spec 1541 2010 1542
spec 2528 45 2529
subst 2486 2488 2011 2525 2530
refl 2483
law 2532
subst 2485 2478 2011 2531 2533
+ 1 2480
= 2481 2535
refl 2479
law 2537
subst 2536 1443 232 1551 2538
subst 2482 2483 2012 2534 2539
* 2337 1
+ 1557 2526
= 2541 2542
spec 1563 2011 1564
spec 2543 45 2544
subst 2477 2479 2012 2540 2545
= 1799 46
refl 1764
law 2548
subst 2547 87 2012 2050 2549
subst 2474 2475 2012 2546 2550
refl 1766
law 2552
subst 2473 1764 2012 2551 2553
subst 2452 2456 2453 2471 2554
subst 2452 2453 2012 2455 2555
refl 2449
law 2557
subst 2451 1766 2012 2556 2558
+ 1 1802
= 1803 2560
= 1774 1
+ 17 76
+ 234 2563
+ 233 2564
+ 96 2565
+ 82 110
+ 259 2567
+ 258 2568
+ 210 2569
= 2570 1
+ 17 210
+ 234 2572
+ 233 2573
+ 73 2574
+ 82 275
+ 259 2576
+ 258 2577
+ 74 2578
= 2579 1
+ 73 2573
+ 233 2581
+ 74 2577
+ 258 2583
= 2584 288
= 2583 1
+ 73 2572
+ 234 2587
+ 74 2576
+ 259 2589
= 2590 290
spec 913 210 920
refl 2588
law 2593
subst 2591 2587 376 2592 2594
spec 927 2572 928
subst 2586 2588 377 2595 2596
refl 2582
law 2598
subst 2585 2581 377 2597 2599
spec 936 2573 937
subst 2580 2582 378 2600 2601
+ 74 2565
+ 73 2603
+ 76 2569
+ 74 2605
= 2606 400
= 2605 1
+ 74 2564
+ 233 2609
+ 76 2568
+ 258 2611
= 2612 288
= 2611 1
+ 74 2563
+ 234 2615
+ 76 2567
+ 259 2617
= 2618 290
spec 1891 76 1892
refl 2616
law 2621
subst 2619 2615 2572 2620 2622
spec 965 2563 971
subst 2614 2616 2573 2623 2624
refl 2610
law 2626
subst 2613 2609 2573 2625 2627
spec 979 2564 980
subst 2608 2610 2574 2628 2629
refl 2604
law 2631
subst 2607 2603 2574 2630 2632
spec 988 2565 993
subst 2571 2604 2575 2633 2634
subst 2571 2575 378 2602 2635
= 1774 986
= 1773 1
+ 234 76
+ 233 2639
+ 17 2640
+ 259 110
+ 258 2642
+ 82 2643
= 2644 1
+ 17 2639
+ 233 2646
+ 82 2642
+ 258 2648
= 2649 288
spec 1600 76 1601
refl 2647
law 2652
subst 2650 2646 2564 2651 2653
spec 1018 2639 1024
subst 2645 2647 2565 2654 2655
= 1773 339
= 1772 1
+ 233 76
+ 234 2659
spec 1617 76 1618
+ 234 1660
+ 259 1771
= 2663 290
= 1771 1
+ 76 233
spec 456 233 457
+ 1132 115
= 2668 1
+ 76 77
+ 110 115
= 2671 454
refl 2670
law 2673
subst 2672 77 233 1037 2674
= 2668 1041
refl 1661
law 2677
subst 2676 780 76 1143 2678
subst 2669 2670 2666 2675 2679
spec 1151 1 1157
subst 2665 1661 2666 2680 2681
subst 2665 2666 2659 2667 2682
refl 2662
law 2684
subst 2664 1660 2659 2683 2685
+ 1 1771
= 1772 2687
refl 1752
law 2689
subst 2688 75 234 1043 2690
subst 2658 2662 2660 2686 2691
subst 2658 2660 2640 2661 2692
refl 1753
law 2694
subst 2657 1752 2640 2693 2695
subst 2638 2641 2565 2656 2696
refl 1754
law 2698
subst 2637 1753 2565 2697 2699
subst 2562 2566 378 2636 2700
refl 1768
law 2702
subst 2561 1754 378 2701 2703
subst 1804 2449 2334 2559 2704
subst 1804 2334 243 2448 2705
subst 1804 243 1805 2333 2706
subst 1804 1805 1769 1817 2707
mp 1770 1797 2708
intro 2709
+ 46 1809
+ 1799 576
= 2711 2712
= 1 1800
subst 2714 80 87 109 2165
+ 1764 1762
refl 2716
law 2717
subst 2713 87 80 2715 2718
mp 1767 2710 2719
mp 1759 1760 2720
intro 2721
mp 1750 1751 2722
intro 2723
mp 1740 109 2724
intro 2725
gen 2726
mp 91 109 2727
intro 2728
dne 2729
mp 1730 109 2730
intro 2731
gen 2732
mp 94 109 2733
intro 2734
dne 2735
intro 2736
mp 107 1721 2737
intro 2738
gen 2739
gen 2740
gen 2741
gen 2742
gen 2743
gen 2744
intro 2745
+ 82 17
* 2747 5
= 2748 1
* 1 18
* 5 2747
= 2751 1
* 1 17
+ 2753 55
* 5 82
* 5 17
+ 2755 2756
= 2757 1
+ 61 55
* 82 5
+ 2760 2756
+ 2760 1
= 2761 2762
spec 57 1 109
spec 56 5 2764
refl 2759
law 2766
subst 2763 55 50 2765 2767
+ 1 2756
= 2757 2769
spec 56 17 2764
refl 2754
law 2772
subst 2770 2753 61 2771 2773
subst 2758 2759 68 2768 2774
* 5 339
+ 2755 50
= 2776 2777
spec 65 1 109
spec 64 17 2779
spec 2778 5 2780
subst 2752 2754 68 2775 2781
* 2747 1
* 1 2747
= 2783 2784
spec 57 18 109
spec 2785 1 2786
subst 2749 2750 68 2782 2787
gen 2788
gen 2789
gen 2790
mp 72 2746 2791
intro 2792
s 1
+ 5 2794
* 17 2795
* 17 2794
+ 60 2797
= 2796 2798
imp 63 2799
all 2800
+ 1 0
* 5 2802
* 5 0
+ 50 2804
= 2803 2805
ind 63
+ 5 0
* 17 2808
= 2809 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 2813 2814
* 17 0
= 1 2816
mul0 5
law 2818
refl 2804
law 2820
subst 2817 2804 0 2819 2821
refl 2812
law 2823
subst 2815 0 2804 2822 2824
= 1 2813
add0 50
law 2827
subst 2826 2812 50 2828 2824
subst 2811 2812 2805 2825 2829
= 2809 61
add0 1
law 2832
refl 2803
law 2834
subst 2831 2802 1 2833 2835
subst 2810 50 2805 2830 2836
mp 2806 2807 2837
+ 17 6
* 82 2839
= 2840 1
* 17 9
s 18
* 82 2843
= 2844 1
+ 59 17
* 82 18
+ 2847 82
= 2848 1
+ 62 17
* 82 17
+ 2851 2760
+ 2852 82
= 2853 1
+ 61 17
+ 60 2855
+ 2760 82
+ 2851 2857
+ 2851 1
= 2858 2859
* 82 6
= 1 2861
mulS 17 1
law 2863
refl 2797
law 2865
subst 2862 2797 2855 2864 2866
refl 2856
law 2868
subst 2860 2855 2797 2867 2869
+ 2852 1
+ 2851 2762
= 2871 2872
* 81 82
+ 2874 5
+ 2875 1
+ 2874 8
= 2876 2877
all 2878
spec 23 60 109
spec 2879 61 2880
spec 2873 17 2881
subst 2854 2856 2798 2870 2882
= 2848 1009
refl 2846
law 2885
subst 2884 59 62 109 2886
subst 2849 2850 2798 2883 2887
mulS 17 8
law 2889
subst 2845 2846 2798 2888 2890
= 2840 820
addS 5 1
law 2893
refl 2796
law 2895
subst 2892 2795 9 2894 2896
subst 2841 2842 2798 2891 2897
intro 2898
gen 2899
mp 2801 2838 2900
gen 2901
gen 2902
mp 66 2793 2903
intro 2904
* 5 2794
* 2794 5
= 2906 2907
imp 56 2908
all 2909
= 576 42
ind 56
= 2804 1
* 0 5
= 1 2914
spec 43 1 109
refl 42
law 2917
subst 2915 42 0 2916 2918
mul0 1
law 2920
subst 2913 0 42 2919 2921
mp 2911 2912 2922
* 17 6
= 2924 1
+ 50 5
+ 60 17
= 2927 1
+ 55 5
* 6 17
= 1 2930
spec 53 1 109
spec 52 5 2932
refl 2907
law 2934
subst 2931 2907 2929 2933 2935
+ 1 17
= 2927 2937
refl 2926
law 2939
subst 2938 50 55 109 2940
subst 2928 2929 2907 2936 2941
mulS 5 1
law 2943
subst 2925 2926 2907 2942 2944
intro 2945
gen 2946
mp 2910 2923 2947
gen 2948
mp 58 2905 2949
intro 2950
* 6 2794
+ 2906 2794
= 2952 2953
imp 52 2954
all 2955
* 2794 0
+ 576 0
= 2957 2958
ind 52
* 6 0
= 2961 1
= 0 1
+ 2804 0
= 1 2964
add0 576
law 2966
refl 2958
law 2968
subst 2965 2958 576 2967 2969
= 1 2804
refl 576
law 2972
subst 2971 576 0 2921 2973
subst 2963 576 2958 2970 2974
mul0 2794
law 2976
subst 2962 0 2958 2975 2977
mp 2959 2960 2978
s 17
* 2980 6
= 2981 1
+ 49 6
* 2980 5
+ 2984 2980
= 2985 1
+ 51 6
+ 60 5
+ 2988 2980
= 2989 1
+ 51 5
s 2991
+ 2988 17
s 2993
= 2994 1
+ 2926 1
s 2996
+ 2927 5
s 2998
= 2999 1
+ 2926 2794
+ 2927 6
+ 1 6
= 3002 3003
= 1 2924
refl 2906
law 3006
subst 3005 2906 2926 2944 3007
refl 3001
law 3009
subst 3004 2926 2906 3008 3010
= 1 3002
addS 2926 1
law 3013
subst 3012 3001 2997 3014 3010
subst 3000 3001 2953 3011 3015
= 2994 2794
+ 2988 1
+ 2814 5
= 3018 3019
+ 2851 5
+ 3021 1
+ 2859 5
= 3022 3023
all 3024
spec 29 50 109
spec 3025 1 3026
spec 3020 5 3027
refl 2992
law 3029
subst 3017 2991 2996 3028 3030
subst 2995 2997 2953 3016 3031
addS 51 5
law 3033
subst 2990 2992 2953 3032 3034
+ 1 2980
= 2985 3036
refl 2983
law 3038
subst 3037 49 51 109 3039
subst 2986 2987 2953 3035 3040
mulS 6 1
law 3042
subst 2982 2983 2953 3041 3043
intro 3044
gen 3045
mp 2956 2979 3046
gen 3047
mp 54 2951 3048
intro 3049
* 5 45
= 3051 1
+ 576 1
+ 2804 5
= 3054 1
spec 3 1 109
= 3054 13
refl 3053
law 3058
subst 3057 576 0 2921 3059
subst 3055 2 1 3056 3060
mulS 1 0
law 3062
subst 3052 3053 1 3061 3063
gen 3064
mp 48 3050 3065
intro 3066
* 0 2794
= 3068 0
imp 43 3069
all 3070
* 0 0
= 3072 0
ind 43
mul0 0
law 3075
mp 3073 3074 3076
* 0 6
= 3078 1
+ 42 0
+ 2914 0
= 3081 1
add0 42
law 3083
subst 3082 42 0 109 3084
mulS 0 1
law 3086
subst 3079 3080 0 3085 3087
intro 3088
gen 3089
mp 3071 3077 3090
mp 44 3067 3091
intro 3092
+ 17 2794
= 3094 2795
imp 3095 37
imp 38 3096
all 3097
= 2808 2802
= 5 1
imp 3099 3100
ind 38
= 17 1
+ 17 0
= 3104 1
subst 3105 2802 1 2833 109
= 1 3104
add0 5
law 3108
refl 2808
law 3110
subst 3107 2808 5 3109 3111
subst 3103 2808 1 3106 3112
intro 3113
mp 3101 3102 3114
s 25
= 3116 9
inj 25 8
law 3118
+ 82 5
s 3120
= 3121 1
+ 82 6
= 3123 1
subst 3124 2795 9 2894 109
= 1 3123
addS 17 1
law 3127
refl 3094
law 3129
subst 3126 3094 3116 3128 3130
subst 3122 3094 9 3125 3131
mp 3117 3119 3132
mp 36 109 3133
intro 3134
intro 3135
gen 3136
mp 3098 3115 3137
gen 3138
gen 3139
mp 41 3093 3140
intro 3141
+ 82 18
= 3143 1
+ 2747 5
= 3145 1
+ 5 17
+ 3147 1
+ 17 82
+ 3149 1
+ 17 339
= 3150 3151
+ 3120 1
+ 82 8
= 3153 3154
all 3155
spec 23 5 109
spec 3156 17 3157
spec 3152 1 3158
= 3145 13
spec 1010 5 1011
refl 19
law 3162
subst 3160 18 3147 3161 3163
subst 3146 3148 31 3159 3164
= 1 3145
+ 2747 1
+ 82 25
= 3167 3168
spec 1382 5 1383
spec 3169 1 3170
subst 3166 19 20 3171 3163
subst 3144 19 31 3165 3172
gen 3173
gen 3174
gen 3175
mp 35 3142 3176
intro 3177
+ 17 13
+ 3120 17
= 1 3180
spec 1382 1 1383
spec 3155 5 3182
refl 26
law 3184
subst 3181 26 3179 3183 3185
= 3143 339
= 25 2937
spec 15 5 109
spec 3188 1 3189
refl 20
law 3191
subst 3187 8 13 3190 3192
subst 3144 3179 26 3186 3193
subst 3146 20 26 3194 3171
gen 3195
gen 3196
gen 3197
mp 30 3178 3198
intro 3199
+ 18 2794
+ 17 2795
= 3201 3202
imp 21 3203
all 3204
+ 8 0
+ 5 2802
= 3206 3207
ind 21
+ 18 0
= 3210 1
= 18 25
= 1 2808
refl 2802
law 3214
subst 3213 2802 1 2833 3215
refl 8
law 3217
subst 3212 1 2802 3216 3218
add0 8
law 3220
subst 3211 8 3207 3219 3221
mp 3208 3209 3222
+ 2747 6
= 3224 1
s 19
s 3145
= 3227 1
s 20
s 3143
= 3230 1
+ 17 9
+ 82 2843
= 3233 339
= 1 2839
refl 2795
law 3236
subst 3235 2795 9 2894 3237
refl 3232
law 3239
subst 3234 9 2795 3238 3240
= 1 3233
addS 17 8
law 3243
subst 3242 3232 3229 3244 3240
subst 3231 3232 3202 3241 3245
= 3227 2794
refl 3226
law 3248
subst 3247 19 20 109 3249
subst 3228 3229 3202 3246 3250
addS 18 1
law 3252
subst 3225 3226 3202 3251 3253
intro 3254
gen 3255
mp 3205 3223 3256
gen 3257
gen 3258
mp 24 3200 3259
intro 3260
+ 2794 5
= 2795 3262
imp 14 3263
all 3264
= 2802 2
ind 14
= 2808 1
+ 0 5
= 1 3269
refl 2
law 3271
subst 3270 2 1 3056 3272
subst 3268 1 2 3273 2833
mp 3266 3267 3274
= 2839 1
= 2843 1
s 13
+ 6 17
= 1 3279
spec 11 1 109
spec 10 5 3281
refl 3262
law 3283
subst 3280 3262 3278 3282 3284
= 2843 2794
refl 9
law 3287
subst 3286 8 13 109 3288
subst 3277 3278 3262 3285 3289
subst 3276 9 3262 3290 2894
intro 3291
gen 3292
mp 3265 3275 3293
gen 3294
mp 16 3261 3295
intro 3296
+ 6 2794
s 2795
= 3298 3299
imp 10 3300
all 3301
+ 2794 0
s 2802
= 3303 3304
ind 10
+ 6 0
= 3307 1
= 6 2794
refl 2794
law 3310
subst 3309 1 2802 3216 3311
add0 2794
law 3313
subst 3308 2794 3304 3312 3314
mp 3305 3306 3315
+ 2980 6
= 3317 1
s 7
+ 2980 5
s 3320
= 3321 1
s 9
s 2843
= 3324 2794
refl 3323
law 3326
subst 3325 9 2795 3238 3327
= 3321 2794
refl 3319
law 3330
subst 3329 7 9 109 3331
subst 3322 3323 3299 3328 3332
addS 6 1
law 3334
subst 3318 3319 3299 3333 3335
intro 3336
gen 3337
mp 3302 3316 3338
gen 3339
mp 12 3297 3340
intro 3341
+ 0 2794
= 3343 2794
imp 3 3344
all 3345
+ 0 0
= 3347 0
ind 3
add0 0
law 3350
mp 3348 3349 3351
+ 0 6
= 3353 1
s 2
s 3269
= 3356 2794
refl 3355
law 3358
subst 3357 2 1 109 3359
addS 0 1
law 3361
subst 3354 3355 2794 3360 3362
intro 3363
gen 3364
mp 3346 3352 3365
mp 4 3342 3366"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, ((((n2 + n1) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n0) + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((n2 + n1) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n0) + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, (((n2 + n1) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n0) + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, (((n2 + n1) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n0) + (n4 + ((n0 * n6) + (n1 * n7))))))))))))))) :=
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
