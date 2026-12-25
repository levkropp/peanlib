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
z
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
v n5
v n2
* 11 3
* 0 6
+ 27 28
+ 26 29
+ 25 30
v n4
v n3
* 0 3
* 11 6
+ 34 35
+ 33 36
+ 32 37
= 31 38
imp 39 18
all 40
imp 41 18
imp 42 18
all 43
imp 44 18
+ 26 8
+ 25 46
+ 33 14
+ 32 48
= 47 49
imp 50 18
all 51
imp 52 18
imp 53 18
all 54
imp 55 18
imp 45 56
imp 24 57
all 58
all 59
all 60
all 61
all 62
all 63
all 64
all 65"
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
* 60 1
* 17 50
= 73 74
all 75
all 76
all 77
v n7
v n8
* 80 5
v n9
* 82 1
+ 81 83
+ 0 84
+ 79 85
v n6
* 82 5
* 80 1
+ 88 89
+ 0 90
+ 87 91
= 86 92
bot
imp 93 94
all 95
imp 96 94
imp 97 94
all 98
hyp
v n3
* 79 5
+ 102 89
+ 101 103
+ 87 104
v n5
v n4
* 79 1
+ 81 108
+ 107 109
+ 106 110
= 105 111
imp 112 94
all 113
imp 114 94
imp 115 94
all 116
imp 117 94
v n10
* 119 1
+ 88 120
+ 101 121
+ 87 122
* 119 5
+ 124 83
+ 107 125
+ 106 126
= 123 127
imp 128 94
all 129
imp 130 94
imp 131 94
all 132
imp 133 94
imp 118 134
+ 107 84
+ 79 136
+ 106 90
+ 87 138
= 137 139
imp 140 94
all 141
imp 142 94
imp 143 94
all 144
imp 145 94
v n11
* 147 1
+ 124 148
+ 107 149
+ 79 150
* 147 5
+ 152 120
+ 106 153
+ 87 154
= 151 155
imp 156 94
all 157
imp 158 94
imp 159 94
all 160
imp 161 94
imp 146 162
v n12
* 164 1
+ 152 165
+ 106 166
+ 80 167
* 164 5
+ 169 148
+ 87 170
+ 79 171
= 168 172
imp 173 94
all 174
imp 175 94
imp 176 94
all 177
imp 178 94
v n13
* 180 1
+ 169 181
+ 87 182
+ 82 183
* 180 5
+ 185 165
+ 79 186
+ 80 187
= 184 188
imp 189 94
all 190
imp 191 94
imp 192 94
all 193
imp 194 94
* 107 17
* 101 5
+ 196 197
* 147 198
+ 199 165
+ 106 200
+ 80 201
* 164 198
+ 203 148
+ 87 204
+ 79 205
= 202 206
imp 207 94
all 208
imp 209 94
+ 197 61
spec 193 211 100
* 119 211
* 101 1
* 5 17
+ 214 215
* 147 216
+ 213 217
+ 107 218
+ 79 219
* 147 211
* 119 216
+ 221 222
+ 106 223
+ 87 224
= 220 225
spec 208 216 100
* 119 101
* 147 17
+ 228 229
+ 0 230
+ 82 231
* 232 5
* 147 101
* 119 17
+ 234 235
+ 0 236
+ 80 237
* 238 1
+ 233 239
* 137 45
* 139 0
+ 241 242
+ 240 243
* 238 5
* 232 1
+ 245 246
* 139 45
* 137 0
+ 248 249
+ 247 250
= 244 251
+ 220 251
+ 225 251
= 253 254
* 107 5
* 17 101
+ 256 257
* 164 258
+ 199 259
+ 106 260
+ 80 261
+ 262 1
* 147 258
+ 203 264
+ 87 265
+ 79 266
+ 267 1
= 263 268
= 262 267
imp 269 270
* 106 101
+ 272 196
* 164 273
* 106 17
* 101 107
+ 275 276
* 180 277
+ 274 278
+ 87 279
+ 82 280
+ 281 1
= 282 8
= 281 5
imp 283 284
all 285
spec 40 220 100
spec 286 225 287
spec 271 251 288
mp 255 289 100
intro 290
* 164 107
+ 292 234
+ 0 293
+ 82 294
* 295 17
* 147 107
* 164 101
+ 297 298
+ 0 299
+ 119 300
* 301 5
+ 296 302
+ 235 88
+ 87 304
+ 79 305
* 306 45
* 82 17
+ 308 124
+ 106 309
+ 80 310
* 311 0
+ 307 312
+ 303 313
+ 262 314
= 315 1
+ 225 244
+ 267 314
= 268 318
* 301 17
* 295 5
+ 320 321
* 311 45
* 306 0
+ 323 324
+ 322 325
= 1 326
refl 244
law 328
subst 327 244 251 100 329
refl 254
law 331
subst 319 251 244 330 332
* 17 119
* 1 334
* 17 147
* 1 336
* 101 119
* 1 338
* 101 147
* 1 340
* 1 80
* 1 82
* 5 334
* 5 336
* 5 338
* 5 340
* 5 80
* 5 82
+ 87 79
+ 106 350
+ 107 351
+ 349 352
+ 348 353
+ 347 354
+ 346 355
+ 345 356
+ 344 357
+ 343 358
+ 342 359
+ 341 360
+ 339 361
+ 337 362
+ 335 363
+ 267 326
= 1 365
= 365 1
+ 106 87
+ 347 368
+ 344 369
+ 339 370
+ 337 371
+ 107 79
+ 349 373
+ 348 374
+ 346 375
+ 345 376
+ 343 377
+ 342 378
+ 341 379
+ 335 380
+ 372 381
* 101 164
* 5 383
* 107 147
* 5 385
* 17 340
* 107 164
* 17 388
+ 389 350
+ 387 390
+ 386 391
+ 384 392
* 5 388
* 5 119
* 17 383
* 17 385
* 17 82
+ 106 80
+ 334 399
+ 398 400
+ 397 401
+ 396 402
+ 395 403
+ 349 404
+ 394 405
+ 347 406
+ 393 407
= 408 1
+ 335 362
+ 337 410
+ 347 1
+ 384 412
+ 384 1
+ 347 414
= 413 415
* 107 180
* 17 417
+ 418 8
+ 418 1
+ 5 420
= 419 421
all 422
spec 34 337 100
spec 423 335 424
spec 416 362 425
+ 371 381
+ 337 427
+ 392 407
+ 384 429
= 430 414
= 429 1
+ 335 361
+ 339 433
+ 386 412
+ 386 1
+ 347 436
= 435 437
* 106 164
* 17 439
+ 440 8
+ 440 1
+ 5 442
= 441 443
all 444
spec 34 339 100
spec 445 335 446
spec 438 361 447
+ 370 381
+ 339 449
+ 391 407
+ 386 451
= 452 436
= 451 1
+ 343 357
+ 342 455
+ 341 456
+ 335 457
+ 344 458
+ 79 80
+ 87 460
+ 106 461
+ 334 462
+ 398 463
+ 389 464
+ 397 465
+ 396 466
+ 395 467
+ 349 468
+ 394 469
+ 347 470
+ 387 471
= 472 1
+ 344 457
+ 335 474
+ 387 470
+ 347 476
= 477 412
= 476 1
+ 344 456
+ 341 480
+ 387 469
+ 394 482
+ 394 1
= 483 484
= 482 1
+ 344 455
+ 342 487
+ 387 468
+ 349 489
+ 349 1
= 490 491
+ 395 1
+ 387 493
+ 387 1
+ 395 495
= 494 496
* 101 388
+ 498 8
+ 498 1
+ 5 500
= 499 501
all 502
spec 34 344 100
spec 503 343 504
spec 497 357 505
refl 488
law 507
subst 492 487 359 506 508
+ 387 491
+ 349 495
= 510 511
spec 503 342 504
spec 512 455 513
subst 486 488 360 509 514
refl 481
law 516
subst 485 480 360 515 517
+ 387 484
+ 394 495
= 519 520
spec 503 341 504
spec 521 456 522
subst 479 481 361 518 523
refl 475
law 525
subst 478 474 361 524 526
+ 387 412
+ 347 495
= 528 529
spec 503 335 504
spec 530 457 531
subst 473 475 433 527 532
+ 369 381
+ 344 534
+ 390 407
+ 387 536
= 537 495
= 536 1
+ 346 354
+ 345 540
+ 343 541
+ 342 542
+ 341 543
+ 335 544
+ 347 545
+ 397 464
+ 396 547
+ 395 548
+ 349 549
+ 394 550
+ 347 551
+ 389 552
= 553 1
+ 347 544
+ 335 555
+ 389 551
+ 347 557
= 558 412
= 557 1
+ 347 543
+ 341 561
+ 389 550
+ 394 563
= 564 484
= 563 1
+ 347 542
+ 342 567
+ 389 549
+ 349 569
= 570 491
= 569 1
+ 347 541
+ 343 573
+ 389 548
+ 395 575
= 576 493
= 575 1
+ 347 540
+ 345 579
+ 389 547
+ 396 581
+ 396 1
= 582 583
+ 397 1
+ 389 585
+ 389 1
+ 397 587
= 586 588
* 106 180
* 101 590
+ 591 8
+ 591 1
+ 5 593
= 592 594
all 595
spec 34 347 100
spec 596 346 597
spec 589 354 598
refl 580
law 600
subst 584 579 356 599 601
+ 389 583
+ 396 587
= 603 604
spec 596 345 597
spec 605 540 606
subst 578 580 357 602 607
refl 574
law 609
subst 577 573 357 608 610
+ 389 493
+ 395 587
= 612 613
spec 596 343 597
spec 614 541 615
subst 572 574 455 611 616
refl 568
law 618
subst 571 567 455 617 619
+ 389 491
+ 349 587
= 621 622
spec 596 342 597
spec 623 542 624
subst 566 568 456 620 625
refl 562
law 627
subst 565 561 456 626 628
+ 389 484
+ 394 587
= 630 631
spec 596 341 597
spec 632 543 633
subst 560 562 457 629 634
refl 556
law 636
subst 559 555 457 635 637
+ 389 412
+ 347 587
= 639 640
spec 596 335 597
spec 641 544 642
subst 554 556 458 638 643
+ 368 381
+ 347 645
+ 350 407
+ 389 647
= 648 587
= 647 1
+ 107 350
+ 349 651
+ 348 652
+ 346 653
+ 345 654
+ 343 655
+ 342 656
+ 341 657
+ 335 658
+ 106 659
+ 106 460
+ 334 661
+ 398 662
+ 397 663
+ 396 664
+ 395 665
+ 349 666
+ 394 667
+ 347 668
+ 87 669
= 670 1
+ 106 658
+ 335 672
+ 87 668
+ 347 674
= 675 412
= 674 1
+ 106 657
+ 341 678
+ 87 667
+ 394 680
= 681 484
= 680 1
+ 106 656
+ 342 684
+ 87 666
+ 349 686
= 687 491
= 686 1
+ 106 655
+ 343 690
+ 87 665
+ 395 692
= 693 493
= 692 1
+ 106 654
+ 345 696
+ 87 664
+ 396 698
= 699 583
= 698 1
+ 106 653
+ 346 702
+ 87 663
+ 397 704
= 705 585
= 704 1
+ 106 652
+ 348 708
+ 87 662
+ 398 710
+ 398 1
= 711 712
= 710 1
+ 106 651
+ 349 715
+ 87 661
+ 334 717
+ 334 1
= 718 719
+ 106 1
+ 87 721
+ 87 1
+ 106 723
= 722 724
+ 79 8
+ 79 1
+ 5 727
= 726 728
all 729
spec 34 106 100
spec 730 107 731
spec 725 350 732
refl 716
law 734
subst 720 715 352 733 735
+ 87 719
+ 334 723
= 737 738
spec 730 349 731
spec 739 651 740
subst 714 716 353 736 741
refl 709
law 743
subst 713 708 353 742 744
+ 87 712
+ 398 723
= 746 747
spec 730 348 731
spec 748 652 749
subst 707 709 354 745 750
refl 703
law 752
subst 706 702 354 751 753
+ 87 585
+ 397 723
= 755 756
spec 730 346 731
spec 757 653 758
subst 701 703 540 754 759
refl 697
law 761
subst 700 696 540 760 762
+ 87 583
+ 396 723
= 764 765
spec 730 345 731
spec 766 654 767
subst 695 697 541 763 768
refl 691
law 770
subst 694 690 541 769 771
+ 87 493
+ 395 723
= 773 774
spec 730 343 731
spec 775 655 776
subst 689 691 542 772 777
refl 685
law 779
subst 688 684 542 778 780
+ 87 491
+ 349 723
= 782 783
spec 730 342 731
spec 784 656 785
subst 683 685 543 781 786
refl 679
law 788
subst 682 678 543 787 789
+ 87 484
+ 394 723
= 791 792
spec 730 341 731
spec 793 657 794
subst 677 679 544 790 795
refl 673
law 797
subst 676 672 544 796 798
+ 87 412
+ 347 723
= 800 801
spec 730 335 731
spec 802 658 803
subst 671 673 545 799 804
+ 87 381
+ 106 806
+ 79 407
+ 87 808
= 809 723
= 808 1
+ 87 380
+ 335 812
+ 79 406
+ 347 814
= 815 412
= 814 1
+ 87 379
+ 341 818
+ 79 405
+ 394 820
= 821 484
= 820 1
+ 87 378
+ 342 824
+ 79 404
+ 349 826
= 827 491
= 826 1
+ 87 377
+ 343 830
+ 79 403
+ 395 832
= 833 493
= 832 1
+ 87 376
+ 345 836
+ 79 402
+ 396 838
= 839 583
= 838 1
+ 87 375
+ 346 842
+ 79 401
+ 397 844
= 845 585
= 844 1
+ 87 374
+ 348 848
+ 79 400
+ 398 850
= 851 712
= 850 1
+ 87 373
+ 349 854
+ 79 399
+ 334 856
= 857 719
+ 79 721
+ 106 727
= 859 860
+ 80 8
+ 80 1
+ 5 863
= 862 864
all 865
spec 34 87 100
spec 866 107 867
spec 861 79 868
refl 855
law 870
subst 858 854 651 869 871
+ 79 719
+ 334 727
= 873 874
spec 866 349 867
spec 875 373 876
subst 853 855 652 872 877
refl 849
law 879
subst 852 848 652 878 880
+ 79 712
+ 398 727
= 882 883
spec 866 348 867
spec 884 374 885
subst 847 849 653 881 886
refl 843
law 888
subst 846 842 653 887 889
+ 79 585
+ 397 727
= 891 892
spec 866 346 867
spec 893 375 894
subst 841 843 654 890 895
refl 837
law 897
subst 840 836 654 896 898
+ 79 583
+ 396 727
= 900 901
spec 866 345 867
spec 902 376 903
subst 835 837 655 899 904
refl 831
law 906
subst 834 830 655 905 907
+ 79 493
+ 395 727
= 909 910
spec 866 343 867
spec 911 377 912
subst 829 831 656 908 913
refl 825
law 915
subst 828 824 656 914 916
+ 79 491
+ 349 727
= 918 919
spec 866 342 867
spec 920 378 921
subst 823 825 657 917 922
refl 819
law 924
subst 822 818 657 923 925
+ 79 484
+ 394 727
= 927 928
spec 866 341 867
spec 929 379 930
subst 817 819 658 926 931
refl 813
law 933
subst 816 812 658 932 934
+ 79 412
+ 347 727
= 936 937
spec 866 335 867
spec 938 380 939
subst 811 813 659 935 940
refl 807
law 942
subst 810 806 659 941 943
+ 350 1
+ 87 727
= 945 946
+ 79 5
+ 948 1
= 949 726
all 950
spec 23 106 100
spec 951 87 952
spec 947 381 953
subst 650 807 660 944 954
subst 650 660 545 805 955
refl 646
law 957
subst 649 645 545 956 958
+ 390 1
+ 389 945
= 960 961
+ 591 5
+ 963 1
= 964 592
all 965
spec 23 347 100
spec 966 368 967
spec 962 381 968
subst 539 646 546 959 969
subst 539 546 458 644 970
refl 535
law 972
subst 538 534 458 971 973
+ 391 1
+ 387 960
= 975 976
+ 498 5
+ 978 1
= 979 499
all 980
spec 23 344 100
spec 981 369 982
spec 977 381 983
subst 454 535 459 974 984
subst 454 459 433 533 985
refl 450
law 987
subst 453 449 433 986 988
+ 392 1
+ 386 975
= 990 991
+ 440 5
+ 993 1
= 994 441
all 995
spec 23 339 100
spec 996 370 997
spec 992 381 998
subst 432 450 434 989 999
subst 432 434 410 448 1000
refl 428
law 1002
subst 431 427 410 1001 1003
+ 393 1
+ 384 990
= 1005 1006
+ 418 5
+ 1008 1
= 1009 419
all 1010
spec 23 337 100
spec 1011 371 1012
spec 1007 381 1013
subst 409 428 411 1004 1014
subst 409 411 364 426 1015
+ 372 244
+ 393 326
= 1018 1005
= 326 1
+ 346 349
+ 345 1021
+ 342 1022
+ 341 1023
+ 335 1024
+ 348 373
+ 343 1026
+ 1025 1027
+ 397 334
+ 396 1029
+ 349 1030
+ 394 1031
+ 347 1032
+ 398 399
+ 395 1034
+ 1033 1035
= 1036 1
+ 1024 1027
+ 335 1038
+ 1032 1035
+ 347 1040
= 1041 412
= 1040 1
+ 1023 1027
+ 341 1044
+ 1031 1035
+ 394 1046
= 1047 484
= 1046 1
+ 1022 1027
+ 342 1050
+ 1030 1035
+ 349 1052
= 1053 491
= 1052 1
+ 343 376
+ 345 1056
+ 396 493
+ 395 583
= 1058 1059
* 101 417
+ 1061 8
+ 1061 1
+ 5 1063
= 1062 1064
all 1065
spec 34 345 100
spec 1066 343 1067
spec 1060 376 1068
+ 1021 1027
+ 345 1070
+ 1029 1035
+ 396 1072
= 1073 583
= 1072 1
+ 343 375
+ 346 1076
+ 397 493
+ 395 585
= 1078 1079
* 101 439
+ 1081 8
+ 1081 1
+ 5 1083
= 1082 1084
all 1085
spec 34 346 100
spec 1086 343 1087
spec 1080 375 1088
+ 349 1027
+ 346 1090
+ 334 1035
+ 397 1092
= 1093 585
= 1092 1
+ 349 1026
+ 343 1096
+ 334 1034
+ 395 1098
= 1099 493
+ 334 712
+ 398 719
= 1101 1102
+ 340 8
+ 340 1
+ 5 1105
= 1104 1106
all 1107
spec 34 349 100
spec 1108 348 1109
spec 1103 373 1110
refl 1097
law 1112
subst 1100 1096 375 1111 1113
+ 334 493
+ 395 719
= 1115 1116
spec 1108 343 1109
spec 1117 1026 1118
subst 1095 1097 1076 1114 1119
refl 1091
law 1121
subst 1094 1090 1076 1120 1122
+ 1029 1
+ 397 719
= 1124 1125
+ 1081 5
+ 1127 1
= 1128 1082
all 1129
spec 23 346 100
spec 1130 349 1131
spec 1126 1027 1132
subst 1075 1091 1077 1123 1133
subst 1075 1077 1056 1089 1134
refl 1071
law 1136
subst 1074 1070 1056 1135 1137
+ 1030 1
+ 396 1124
= 1139 1140
+ 1061 5
+ 1142 1
= 1143 1062
all 1144
spec 23 345 100
spec 1145 1021 1146
spec 1141 1027 1147
subst 1055 1071 1057 1138 1148
subst 1055 1057 378 1069 1149
refl 1051
law 1151
subst 1054 1050 378 1150 1152
+ 1031 1
+ 349 1139
= 1154 1155
+ 334 5
+ 1157 1
+ 334 8
= 1158 1159
all 1160
spec 23 342 100
spec 1161 1022 1162
spec 1156 1027 1163
subst 1049 1051 379 1153 1164
refl 1045
law 1166
subst 1048 1044 379 1165 1167
+ 1032 1
+ 394 1154
= 1169 1170
* 17 590
+ 1172 5
+ 1173 1
+ 1172 8
= 1174 1175
all 1176
spec 23 341 100
spec 1177 1023 1178
spec 1171 1027 1179
subst 1043 1045 380 1168 1180
refl 1039
law 1182
subst 1042 1038 380 1181 1183
+ 1033 1
+ 347 1169
= 1185 1186
+ 389 5
+ 1188 1
+ 389 8
= 1189 1190
all 1191
spec 23 335 100
spec 1192 1024 1193
spec 1187 1027 1194
subst 1037 1039 381 1184 1195
+ 1025 243
+ 1033 325
= 1198 1185
= 325 1
+ 1027 0
add0 1027
law 1202
+ 1027 242
+ 1035 324
+ 1035 1
= 1205 1206
= 324 1
+ 349 368
+ 342 1209
* 1210 0
mul0 1210
law 1212
* 1 0
= 324 1214
= 306 1
+ 349 106
+ 342 1217
+ 87 1218
+ 334 87
+ 349 1220
+ 79 1221
= 1222 1
+ 87 1217
+ 342 1224
+ 79 1220
+ 349 1226
= 1227 491
= 1226 1
+ 87 106
+ 349 1230
+ 79 87
+ 334 1232
= 1233 719
+ 1 79
= 727 1235
spec 15 87 100
spec 1236 106 1237
refl 1231
law 1239
subst 1234 1230 368 1238 1240
spec 875 106 876
subst 1229 1231 1209 1241 1242
refl 1225
law 1244
subst 1228 1224 1209 1243 1245
spec 920 1217 921
subst 1223 1225 1210 1246 1247
= 306 727
= 305 1
+ 342 349
+ 106 1251
+ 349 334
+ 87 1253
= 1254 1
+ 106 349
+ 342 1256
+ 87 334
+ 349 1258
= 1259 491
+ 1 87
= 723 1261
spec 15 106 100
spec 1262 349 1263
refl 1257
law 1265
subst 1260 1256 1217 1264 1266
spec 784 349 785
subst 1255 1257 1218 1267 1268
= 305 723
= 304 1
+ 349 342
+ 1 334
= 719 1273
spec 15 349 100
spec 1274 342 1275
+ 349 89
+ 334 88
= 1278 719
= 83 343
spec 57 80 100
spec 1280 1 1281
refl 1277
law 1283
subst 1279 89 342 1282 1284
+ 1 88
= 304 1286
* 1 119
= 120 1288
spec 57 82 100
spec 1289 5 1290
refl 90
law 1292
subst 1287 88 349 1291 1293
subst 1271 1277 1272 1285 1294
subst 1271 1272 1251 1276 1295
refl 138
law 1297
subst 1270 90 1251 1296 1298
subst 1250 1252 1218 1269 1299
refl 139
law 1301
subst 1249 138 1218 1300 1302
subst 1216 1219 1210 1248 1303
refl 242
law 1305
subst 1215 139 1210 1304 1306
subst 1208 1211 0 1213 1307
refl 1204
law 1309
subst 1207 242 0 1308 1310
+ 1 324
= 325 1312
= 323 1
* 1027 45
* 1035 45
= 1316 1
* 343 45
* 1026 45
+ 1318 1319
* 395 45
* 1034 45
+ 1321 1322
= 1323 1
+ 343 1319
+ 395 1322
= 1326 493
= 1322 1
* 348 45
* 373 45
+ 1329 1330
* 398 45
* 399 45
+ 1332 1333
= 1334 1
+ 348 1330
+ 398 1333
= 1337 712
= 1333 1
* 107 45
* 79 45
+ 1340 1341
* 106 45
* 80 45
+ 1343 1344
= 1345 1
+ 107 1341
+ 106 1344
= 1348 721
spec 47 79 100
refl 1347
law 1351
subst 1349 1341 79 1350 1352
+ 1 1344
= 1345 1354
spec 47 107 100
refl 1342
law 1357
subst 1355 1340 107 1356 1358
subst 1346 1347 373 1353 1359
* 399 1
* 106 1
+ 1362 89
= 1361 1363
+ 87 5
* 1365 1
* 87 1
+ 1367 50
= 1366 1368
all 1369
spec 71 107 100
spec 1370 79 1371
spec 1364 45 1372
subst 1339 1342 373 1360 1373
refl 1336
law 1375
subst 1338 1330 373 1374 1376
+ 1 1333
= 1334 1378
spec 47 348 100
refl 1331
law 1381
subst 1379 1329 348 1380 1382
subst 1335 1336 1026 1377 1383
* 1034 1
* 398 1
+ 1386 1361
= 1385 1387
+ 338 5
* 1389 1
* 338 1
+ 1391 50
= 1390 1392
all 1393
spec 71 348 100
spec 1394 373 1395
spec 1388 45 1396
subst 1328 1331 1026 1384 1397
refl 1325
law 1399
subst 1327 1319 1026 1398 1400
+ 1 1322
= 1323 1402
spec 47 343 100
refl 1320
law 1405
subst 1403 1318 343 1404 1406
subst 1324 1325 1027 1401 1407
* 1035 1
* 395 1
+ 1410 1385
= 1409 1411
+ 336 5
* 1413 1
* 336 1
+ 1415 50
= 1414 1416
all 1417
spec 71 343 100
spec 1418 1026 1419
spec 1412 45 1420
subst 1317 1320 1027 1408 1421
= 323 46
= 311 1
+ 348 107
+ 343 1425
+ 79 1426
+ 398 106
+ 395 1428
+ 80 1429
= 1430 1
+ 79 1425
+ 343 1432
+ 80 1428
+ 395 1434
= 1435 493
= 1434 1
+ 79 107
+ 348 1438
+ 80 106
+ 398 1440
= 1441 712
+ 1 80
= 863 1443
spec 15 79 100
spec 1444 107 1445
refl 1439
law 1447
subst 1442 1438 373 1446 1448
+ 80 712
+ 398 863
= 1450 1451
+ 82 8
+ 82 1
+ 5 1454
= 1453 1455
all 1456
spec 34 79 100
spec 1457 348 1458
spec 1452 107 1459
subst 1437 1439 1026 1449 1460
refl 1433
law 1462
subst 1436 1432 1026 1461 1463
+ 80 493
+ 395 863
= 1465 1466
spec 1457 343 1458
spec 1467 1425 1468
subst 1431 1433 1027 1464 1469
= 311 863
= 310 1
+ 343 348
+ 107 1473
+ 395 398
+ 106 1475
= 1476 1
+ 107 348
+ 343 1478
+ 106 398
+ 395 1480
= 1481 493
+ 1 106
= 721 1483
spec 15 107 100
spec 1484 348 1485
refl 1479
law 1487
subst 1482 1478 1425 1486 1488
+ 106 493
+ 395 721
= 1490 1491
+ 87 8
+ 5 723
= 1493 1494
all 1495
spec 34 107 100
spec 1496 343 1497
spec 1492 348 1498
subst 1477 1479 1426 1489 1499
= 310 721
= 309 1
+ 348 343
+ 1 398
= 712 1504
spec 15 348 100
spec 1505 343 1506
+ 348 83
+ 398 124
= 1509 712
spec 1289 1 1290
refl 1508
law 1512
subst 1510 83 343 1511 1513
+ 1 124
= 309 1515
spec 1280 5 1281
refl 84
law 1518
subst 1516 81 348 1517 1519
subst 1502 1508 1503 1514 1520
subst 1502 1503 1473 1507 1521
refl 136
law 1523
subst 1501 84 1473 1522 1524
subst 1472 1474 1426 1500 1525
refl 137
law 1527
subst 1471 136 1426 1526 1528
subst 1424 1427 1027 1470 1529
refl 241
law 1531
subst 1423 137 1027 1530 1532
subst 1314 1315 1027 1422 1533
refl 243
law 1535
subst 1313 241 1027 1534 1536
subst 1200 1204 1201 1311 1537
subst 1200 1201 1027 1203 1538
refl 1197
law 1540
subst 1199 243 1027 1539 1541
+ 1 325
= 326 1543
= 322 1
+ 341 342
+ 335 1546
+ 1022 1547
+ 394 349
+ 347 1549
+ 1030 1550
= 1551 1
+ 342 1021
+ 341 1553
+ 335 1554
+ 345 1555
+ 349 1029
+ 394 1557
+ 347 1558
+ 396 1559
= 1560 1
+ 345 1554
+ 335 1562
+ 396 1558
+ 347 1564
= 1565 412
= 1564 1
+ 345 1553
+ 341 1568
+ 396 1557
+ 394 1570
= 1571 484
+ 396 491
+ 349 583
= 1573 1574
spec 1066 342 1067
spec 1575 1021 1576
refl 1569
law 1578
subst 1572 1568 1023 1577 1579
+ 396 484
+ 394 583
= 1581 1582
spec 1066 341 1067
spec 1583 1553 1584
subst 1567 1569 1024 1580 1585
refl 1563
law 1587
subst 1566 1562 1024 1586 1588
+ 396 412
+ 347 583
= 1590 1591
spec 1066 335 1067
spec 1592 1554 1593
subst 1561 1563 1025 1589 1594
+ 1021 1547
+ 345 1596
+ 1029 1550
+ 396 1598
= 1599 583
= 1598 1
+ 341 1251
+ 335 1602
+ 346 1603
+ 394 1253
+ 347 1605
+ 397 1606
= 1607 1
+ 346 1602
+ 335 1609
+ 397 1605
+ 347 1611
= 1612 412
= 1611 1
+ 346 1251
+ 341 1615
+ 397 1253
+ 394 1617
= 1618 484
+ 397 491
+ 349 585
= 1620 1621
spec 1086 342 1087
spec 1622 349 1623
refl 1616
law 1625
subst 1619 1615 1553 1624 1626
+ 397 484
+ 394 585
= 1628 1629
spec 1086 341 1087
spec 1630 1251 1631
subst 1614 1616 1554 1627 1632
refl 1610
law 1634
subst 1613 1609 1554 1633 1635
+ 397 412
+ 347 585
= 1637 1638
spec 1086 335 1087
spec 1639 1602 1640
subst 1608 1610 1555 1636 1641
+ 349 1547
+ 346 1643
+ 334 1550
+ 397 1645
= 1646 585
= 1645 1
+ 349 1546
+ 335 1649
+ 334 1549
+ 347 1651
= 1652 412
= 1651 1
+ 341 1272
+ 334 349
+ 394 1656
= 1657 484
refl 1655
law 1659
subst 1658 1272 1251 1276 1660
+ 334 484
+ 394 719
= 1662 1663
spec 1108 341 1109
spec 1664 342 1665
subst 1654 1655 1602 1661 1666
refl 1650
law 1668
subst 1653 1649 1602 1667 1669
+ 334 412
+ 347 719
= 1671 1672
spec 1108 335 1109
spec 1673 1546 1674
subst 1648 1650 1603 1670 1675
refl 1644
law 1677
subst 1647 1643 1603 1676 1678
spec 1126 1547 1132
subst 1601 1644 1604 1679 1680
subst 1601 1604 1555 1642 1681
refl 1597
law 1683
subst 1600 1596 1555 1682 1684
spec 1141 1547 1147
subst 1552 1597 1556 1685 1686
subst 1552 1556 1025 1595 1687
+ 1022 239
+ 1030 321
= 1690 1139
= 321 1
+ 340 80
+ 334 1693
* 1694 1
+ 388 82
+ 340 1696
* 1697 5
= 1698 1
* 334 1
* 1693 1
+ 1700 1701
* 340 5
* 1696 5
+ 1703 1704
= 1705 1
+ 335 1701
+ 347 1704
= 1708 412
= 1704 1
* 340 1
+ 1711 89
* 388 5
+ 1713 88
= 1714 1
+ 341 89
+ 394 88
= 1717 484
refl 1716
law 1719
subst 1718 89 342 1282 1720
= 1714 1286
= 1713 1
* 1 147
* 101 1724
* 5 164
* 107 1726
= 1727 1
* 1 101
* 1729 147
* 5 107
* 1731 1
* 107 1
* 5 1733
= 1732 1734
spec 77 1 100
spec 76 101 1736
spec 1735 147 1737
* 214 147
* 256 164
* 1 164
= 1740 1741
* 1 107
= 1733 1743
spec 57 101 100
spec 1744 1 1745
refl 1739
law 1747
subst 1742 214 1729 1746 1748
= 1 1740
* 256 1
* 107 50
= 1751 1752
* 106 5
* 1754 1
* 106 50
= 1755 1756
all 1757
spec 77 101 100
spec 1758 1 1759
spec 1753 147 1760
subst 1750 1739 1725 1761 1748
subst 1728 1739 1730 1749 1762
subst 1728 1730 341 1738 1763
* 101 148
* 107 169
= 1766 1733
= 165 1741
spec 57 147 100
spec 1768 1 1769
refl 1765
law 1771
subst 1767 148 1724 1770 1772
* 388 1
* 107 165
= 1774 1775
spec 1758 147 1759
spec 1776 1 1777
subst 1723 1765 1725 1773 1778
subst 1723 1725 341 1764 1779
refl 1712
law 1781
subst 1722 1711 341 1780 1782
subst 1715 1716 1546 1721 1783
* 1696 1
+ 1774 83
= 1785 1786
+ 590 5
* 1788 1
* 590 1
+ 1790 50
= 1789 1791
all 1792
spec 71 340 100
spec 1793 80 1794
spec 1787 1 1795
subst 1710 1712 1546 1784 1796
refl 1707
law 1798
subst 1709 1701 1546 1797 1799
+ 1 1704
= 1705 1801
= 1703 1
* 17 1288
* 5 147
* 101 1805
= 1806 1
* 1 17
* 1808 119
* 5 101
* 1810 1
* 5 214
= 1811 1812
spec 76 17 1736
spec 1813 119 1814
* 61 119
* 197 147
= 1817 1724
= 214 1729
spec 57 17 100
spec 1819 1 1820
refl 1816
law 1822
subst 1818 61 1808 1821 1823
= 1 1817
* 197 1
* 101 50
= 1826 1827
all 1753
spec 77 17 100
spec 1829 1 1830
spec 1828 119 1831
subst 1825 1816 1804 1832 1823
subst 1807 1816 1809 1824 1833
subst 1807 1809 335 1815 1834
* 17 120
* 101 152
= 1837 214
= 148 1724
spec 57 119 100
spec 1839 1 1840
refl 1836
law 1842
subst 1838 120 1288 1841 1843
= 1711 1765
spec 1829 119 1830
spec 1845 1 1846
subst 1803 1836 1804 1844 1847
subst 1803 1804 335 1835 1848
refl 1702
law 1850
subst 1802 1700 335 1849 1851
subst 1706 1707 1547 1800 1852
* 1697 1
+ 1711 1785
= 1854 1855
+ 388 5
* 1857 1
+ 1774 50
= 1858 1859
all 1860
spec 71 334 100
spec 1861 1693 1862
spec 1856 1 1863
subst 1699 1702 1547 1853 1864
= 321 55
= 295 1
+ 334 340
+ 80 1868
+ 340 388
+ 82 1870
= 1871 1
+ 80 340
+ 334 1873
+ 82 388
+ 340 1875
= 1876 1105
+ 1 82
= 1454 1878
spec 15 80 100
spec 1879 340 1880
refl 1874
law 1882
subst 1877 1873 1693 1881 1883
+ 82 1105
+ 340 1454
= 1885 1886
+ 119 8
+ 119 1
+ 5 1889
= 1888 1890
all 1891
spec 34 80 100
spec 1892 334 1893
spec 1887 340 1894
subst 1872 1874 1694 1884 1895
= 295 1454
= 294 1
+ 0 1868
spec 3 1868 100
= 294 2
= 293 1
+ 340 334
+ 388 1
+ 1 388
= 1904 1905
spec 15 340 100
spec 1906 334 1907
+ 340 235
+ 388 234
= 1910 1904
spec 1839 17 1840
refl 1909
law 1913
subst 1911 235 334 1912 1914
+ 1 234
= 293 1916
spec 1768 101 1769
refl 236
law 1919
subst 1917 234 340 1918 1920
subst 1902 1909 1903 1915 1921
subst 1902 1903 1868 1908 1922
refl 237
law 1924
subst 1901 236 1868 1923 1925
subst 1898 1899 1868 1900 1926
refl 238
law 1928
subst 1897 237 1868 1927 1929
subst 1867 1869 1694 1896 1930
refl 239
law 1932
subst 1866 238 1694 1931 1933
subst 1692 1695 1547 1865 1934
refl 1689
law 1936
subst 1691 239 1547 1935 1937
+ 1 321
= 322 1939
= 320 1
+ 338 82
+ 336 1942
* 1943 5
+ 385 119
+ 383 1945
* 1946 17
= 1947 1
* 336 5
* 1942 5
+ 1949 1950
* 383 17
* 1945 17
+ 1952 1953
= 1954 1
+ 345 1950
+ 396 1953
= 1957 583
= 1953 1
* 338 5
+ 1960 88
* 385 17
+ 1962 235
= 1963 1
+ 346 88
+ 397 235
= 1966 585
refl 1965
law 1968
subst 1967 88 349 1291 1969
+ 1 235
= 1963 1971
= 1962 1
* 101 395
* 107 336
= 1975 1
* 1810 119
* 17 107
* 1978 1
* 17 1733
= 1979 1980
all 1828
spec 77 5 100
spec 1982 101 1983
spec 1981 119 1984
* 197 119
* 196 147
= 1987 1724
spec 1744 5 1745
refl 1986
law 1990
subst 1988 197 1810 1989 1991
= 1 1987
* 196 1
* 107 61
= 1994 1995
spec 1758 5 1759
spec 1996 119 1997
subst 1993 1986 1974 1998 1991
subst 1976 1986 1977 1992 1999
subst 1976 1977 346 1985 2000
* 101 124
* 107 229
= 2003 1733
spec 1839 5 1840
refl 2002
law 2006
subst 2004 124 395 2005 2007
* 385 1
* 107 148
= 2009 2010
spec 1758 119 1759
spec 2011 5 2012
subst 1973 2002 1974 2008 2013
subst 1973 1974 346 2001 2014
refl 1961
law 2016
subst 1972 1960 346 2015 2017
subst 1964 1965 1021 1970 2018
* 1945 1
+ 2009 120
= 2020 2021
+ 439 5
* 2023 1
* 439 1
+ 2025 50
= 2024 2026
all 2027
spec 71 338 100
spec 2028 82 2029
spec 2022 5 2030
subst 1959 1961 1021 2019 2031
refl 1956
law 2033
subst 1958 1950 1021 2032 2034
+ 1 1953
= 1954 2036
= 1952 1
* 17 1805
* 17 164
* 101 2040
= 2041 1
* 215 147
* 257 1
* 17 214
= 2044 2045
spec 1982 17 1983
spec 2046 147 2047
* 60 147
* 101 17
* 2050 164
= 2051 1741
spec 1819 5 1820
refl 2049
law 2054
subst 2052 60 215 2053 2055
= 1 2051
* 2050 1
* 101 61
= 2058 2059
spec 1829 5 1830
spec 2060 147 2061
subst 2057 2049 2039 2062 2055
subst 2042 2049 2043 2056 2063
subst 2042 2043 345 2048 2064
* 17 152
* 164 17
* 101 2067
= 2068 214
spec 1768 5 1769
refl 2066
law 2071
subst 2069 152 1805 2070 2072
* 383 1
* 101 165
= 2074 2075
spec 1829 147 1830
spec 2076 5 2077
subst 2038 2066 2039 2073 2078
subst 2038 2039 345 2065 2079
refl 1951
law 2081
subst 2037 1949 345 2080 2082
subst 1955 1956 1022 2035 2083
* 1946 1
+ 2074 2020
= 2085 2086
+ 417 5
* 2088 1
* 417 1
+ 2090 50
= 2089 2091
all 2092
spec 71 336 100
spec 2093 1942 2094
spec 2087 5 2095
subst 1948 1951 1022 2084 2096
= 320 1808
= 301 1
+ 336 338
+ 82 2100
+ 383 385
+ 119 2102
= 2103 1
+ 82 338
+ 336 2105
+ 119 385
+ 383 2107
+ 383 1
= 2108 2109
+ 1 119
= 1889 2111
spec 15 82 100
spec 2112 338 2113
refl 2106
law 2115
subst 2110 2105 1942 2114 2116
+ 119 2109
+ 383 1889
= 2118 2119
+ 147 8
+ 147 1
+ 5 2122
= 2121 2123
all 2124
spec 34 82 100
spec 2125 336 2126
spec 2120 338 2127
subst 2104 2106 1943 2117 2128
= 301 1889
= 300 1
+ 0 2100
spec 3 2100 100
= 300 2
= 299 1
+ 338 336
+ 385 1
+ 1 385
= 2137 2138
spec 15 338 100
spec 2139 336 2140
+ 338 229
+ 385 298
= 2143 2137
spec 1768 17 1769
refl 2142
law 2146
subst 2144 229 336 2145 2147
+ 1 298
= 299 2149
spec 1839 101 1840
refl 230
law 2152
subst 2150 228 338 2151 2153
subst 2135 2142 2136 2148 2154
subst 2135 2136 2100 2141 2155
refl 231
law 2157
subst 2134 230 2100 2156 2158
subst 2131 2132 2100 2133 2159
refl 232
law 2161
subst 2130 231 2100 2160 2162
subst 2099 2101 1943 2129 2163
refl 233
law 2165
subst 2098 232 1943 2164 2166
subst 1941 1944 1022 2097 2167
refl 240
law 2169
subst 1940 233 1022 2168 2170
subst 1545 1689 1548 1938 2171
subst 1545 1548 1025 1688 2172
subst 1544 240 1025 2173 329
subst 1020 1197 1028 1542 2174
subst 1020 1028 381 1196 2175
refl 1017
law 2177
subst 1019 244 381 2176 2178
+ 1 326
= 365 2180
= 267 1
+ 347 106
+ 344 2183
+ 339 2184
+ 337 2185
+ 87 2186
+ 389 87
+ 387 2188
+ 386 2189
+ 384 2190
+ 79 2191
= 2192 1
+ 87 2185
+ 337 2194
+ 79 2190
+ 384 2196
= 2197 414
= 2196 1
+ 87 2184
+ 339 2200
+ 79 2189
+ 386 2202
= 2203 436
= 2202 1
+ 87 2183
+ 344 2206
+ 79 2188
+ 387 2208
= 2209 495
= 2208 1
+ 347 1230
+ 389 1232
= 2213 587
refl 2212
law 2215
subst 2214 1230 368 1238 2216
+ 79 587
+ 389 727
= 2218 2219
spec 866 347 867
spec 2220 106 2221
subst 2211 2212 369 2217 2222
refl 2207
law 2224
subst 2210 2206 369 2223 2225
+ 79 495
+ 387 727
= 2227 2228
spec 866 344 867
spec 2229 2183 2230
subst 2205 2207 370 2226 2231
refl 2201
law 2233
subst 2204 2200 370 2232 2234
+ 79 436
+ 386 727
= 2236 2237
spec 866 339 867
spec 2238 2184 2239
subst 2199 2201 371 2235 2240
refl 2195
law 2242
subst 2198 2194 371 2241 2243
+ 79 414
+ 384 727
= 2245 2246
spec 866 337 867
spec 2247 2185 2248
subst 2193 2195 372 2244 2249
= 267 727
= 266 1
+ 344 347
+ 339 2253
+ 337 2254
+ 106 2255
+ 387 389
+ 386 2257
+ 384 2258
+ 87 2259
= 2260 1
+ 106 2254
+ 337 2262
+ 87 2258
+ 384 2264
= 2265 414
= 2264 1
+ 106 2253
+ 339 2268
+ 87 2257
+ 386 2270
= 2271 436
= 2270 1
+ 106 347
+ 344 2274
+ 87 389
+ 387 2276
= 2277 495
spec 1262 347 1263
refl 2275
law 2280
subst 2278 2274 2183 2279 2281
+ 87 495
+ 387 723
= 2283 2284
spec 730 344 731
spec 2285 347 2286
subst 2273 2275 2184 2282 2287
refl 2269
law 2289
subst 2272 2268 2184 2288 2290
+ 87 436
+ 386 723
= 2292 2293
spec 730 339 731
spec 2294 2253 2295
subst 2267 2269 2185 2291 2296
refl 2263
law 2298
subst 2266 2262 2185 2297 2299
+ 87 414
+ 384 723
= 2301 2302
spec 730 337 731
spec 2303 2254 2304
subst 2261 2263 2186 2300 2305
= 266 723
= 265 1
+ 337 347
+ 339 344
+ 2309 2310
+ 384 389
+ 386 387
+ 2312 2313
= 2314 1
+ 347 2310
+ 337 2316
+ 389 2313
+ 384 2318
= 2319 414
= 2318 1
+ 347 344
+ 339 2322
+ 389 387
+ 386 2324
= 2325 436
+ 1 389
= 587 2327
spec 15 347 100
spec 2328 344 2329
refl 2323
law 2331
subst 2326 2322 2253 2330 2332
+ 389 436
+ 386 587
= 2334 2335
spec 596 339 597
spec 2336 344 2337
subst 2321 2323 2254 2333 2338
refl 2317
law 2340
subst 2320 2316 2254 2339 2341
+ 2312 1
+ 384 587
= 2343 2344
spec 1011 347 1012
spec 2345 2310 2346
subst 2315 2317 2255 2342 2347
+ 2309 222
+ 2312 264
= 2350 2343
= 264 1
+ 1729 215
* 119 2353
+ 1731 257
* 147 2355
= 2356 1
* 119 1729
* 119 215
+ 2358 2359
* 147 1731
* 147 257
+ 2361 2362
= 2363 1
+ 339 2359
+ 386 2362
= 2366 436
= 2362 1
* 5 235
* 17 234
= 2370 61
refl 2369
law 2372
subst 2371 235 334 1912 2373
* 395 17
* 17 148
= 1415 2376
spec 1982 119 1983
spec 2377 17 2378
* 124 17
* 229 101
= 2381 1729
refl 2380
law 2383
subst 2382 124 395 2005 2384
= 1 2381
* 229 1
* 147 61
= 2387 2388
* 169 1
* 164 50
= 2390 2391
all 2392
spec 77 119 100
spec 2393 5 2394
spec 2389 17 2395
subst 2386 2380 2359 2396 2384
subst 2368 2380 2375 2385 2397
subst 2368 2375 2369 2379 2398
subst 2368 2369 344 2374 2399
refl 2365
law 2401
subst 2367 2359 344 2400 2402
+ 1 2362
= 2363 2404
= 2361 1
* 1 228
* 5 297
= 2408 50
refl 2407
law 2410
subst 2409 228 338 2151 2411
* 1288 101
* 1805 1
* 5 148
= 2414 2415
spec 76 119 1736
spec 2416 101 2417
* 120 101
* 152 107
= 2420 1743
refl 2419
law 2422
subst 2421 120 1288 1841 2423
= 1 2420
* 152 1
* 147 50
= 2426 2427
spec 2393 1 2394
spec 2428 101 2429
subst 2425 2419 2358 2430 2423
subst 2406 2419 2413 2424 2431
subst 2406 2413 2407 2418 2432
subst 2406 2407 339 2412 2433
refl 2360
law 2435
subst 2405 2358 339 2434 2436
subst 2364 2365 2310 2403 2437
+ 1731 1
* 147 2439
+ 2361 148
= 2440 2441
* 164 8
+ 169 165
= 2443 2444
all 2445
spec 65 119 100
spec 2446 1729 2447
spec 2442 215 2448
subst 2357 2360 2310 2438 2449
= 264 148
+ 1 257
= 258 2452
refl 216
law 2454
subst 2453 214 1729 1746 2455
refl 222
law 2457
subst 2451 216 2353 2456 2458
subst 2352 2354 2310 2450 2459
refl 2349
law 2461
subst 2351 222 2310 2460 2462
+ 1 264
= 265 2464
= 203 1
+ 1808 1810
* 147 2467
+ 1810 1978
* 164 2469
= 2470 1
* 147 1808
* 147 1810
+ 2472 2473
* 164 1810
* 164 1978
+ 2475 2476
= 2477 1
+ 337 2473
+ 384 2476
= 2480 414
= 2476 1
* 5 234
* 17 292
= 2484 61
refl 2483
law 2486
subst 2485 234 340 1918 2487
* 1805 101
* 2040 1
* 17 165
= 2490 2491
spec 1982 147 1983
spec 2492 101 2493
* 152 101
* 2067 107
= 2496 1743
refl 2495
law 2498
subst 2497 152 1805 2070 2499
= 1 2496
* 2067 1
* 164 61
= 2502 2503
* 185 1
* 180 50
= 2505 2506
all 2507
spec 77 147 100
spec 2508 5 2509
spec 2504 101 2510
subst 2501 2495 2473 2511 2499
subst 2482 2495 2489 2500 2512
subst 2482 2489 2483 2494 2513
subst 2482 2483 347 2488 2514
refl 2479
law 2516
subst 2481 2473 347 2515 2517
+ 1 2476
= 2477 2519
= 2475 1
* 1 229
* 5 298
= 2523 50
refl 2522
law 2525
subst 2524 229 336 2145 2526
* 1724 17
* 1726 1
* 5 165
= 2529 2530
spec 76 147 1736
spec 2531 17 2532
* 148 17
* 169 101
= 2535 1729
refl 2534
law 2537
subst 2536 148 1724 1770 2538
= 1 2535
spec 2508 1 2509
spec 2392 17 2541
subst 2540 2534 2472 2542 2538
subst 2521 2534 2528 2539 2543
subst 2521 2528 2522 2533 2544
subst 2521 2522 337 2527 2545
refl 2474
law 2547
subst 2520 2472 337 2546 2548
subst 2478 2479 2309 2518 2549
+ 1810 1
* 164 2551
+ 2475 165
= 2552 2553
* 180 8
+ 185 181
= 2555 2556
all 2557
spec 65 147 100
spec 2558 1808 2559
spec 2554 1810 2560
subst 2471 2474 2309 2550 2561
= 203 165
= 198 1
+ 1810 1808
+ 1978 1
+ 1 1978
= 2566 2567
spec 15 1810 100
spec 2568 1808 2569
+ 1810 61
+ 1978 197
= 2572 2566
refl 2571
law 2574
subst 2573 61 1808 1821 2575
+ 1 197
= 198 2577
refl 211
law 2579
subst 2578 197 1810 1989 2580
subst 2564 2571 2565 2576 2581
subst 2564 2565 2467 2570 2582
refl 221
law 2584
subst 2563 211 2467 2583 2585
subst 2466 2468 2309 2562 2586
refl 223
law 2588
subst 2465 221 2309 2587 2589
subst 2308 2349 2311 2463 2590
subst 2308 2311 2255 2348 2591
refl 224
law 2593
subst 2307 223 2255 2592 2594
subst 2252 2256 2186 2306 2595
refl 225
law 2597
subst 2251 224 2186 2596 2598
subst 2182 2187 372 2250 2599
refl 317
law 2601
subst 2181 225 372 2600 2602
subst 367 1017 382 2179 2603
subst 367 382 364 1016 2604
subst 366 317 364 2605 2602
+ 346 373
+ 345 2607
+ 341 2608
+ 335 2609
+ 348 1209
+ 347 2611
+ 344 2612
+ 343 2613
+ 342 2614
+ 339 2615
+ 337 2616
+ 2610 2617
+ 397 399
+ 396 2619
+ 394 2620
+ 347 2621
+ 334 350
+ 398 2623
+ 389 2624
+ 387 2625
+ 395 2626
+ 349 2627
+ 386 2628
+ 384 2629
+ 2622 2630
= 2631 1
+ 2609 2617
+ 335 2633
+ 2621 2630
+ 347 2635
= 2636 412
= 2635 1
+ 339 360
+ 337 2639
+ 341 2640
+ 387 467
+ 395 2642
+ 349 2643
+ 386 2644
+ 384 2645
+ 394 2646
= 2647 1
+ 341 2639
+ 337 2649
+ 394 2645
+ 384 2651
= 2652 414
+ 394 436
+ 386 484
= 2654 2655
+ 1172 1
+ 5 2657
= 1175 2658
all 2659
spec 34 341 100
spec 2660 339 2661
spec 2656 360 2662
refl 2650
law 2664
subst 2653 2649 362 2663 2665
+ 394 414
+ 384 484
= 2667 2668
spec 2660 337 2661
spec 2669 2639 2670
subst 2648 2650 363 2666 2671
+ 2608 2617
+ 341 2673
+ 2620 2630
+ 394 2675
= 2676 484
= 2675 1
+ 344 356
+ 343 2679
+ 342 2680
+ 339 2681
+ 337 2682
+ 345 2683
+ 387 466
+ 395 2685
+ 349 2686
+ 386 2687
+ 384 2688
+ 396 2689
= 2690 1
+ 345 2682
+ 337 2692
+ 396 2688
+ 384 2694
= 2695 414
= 2694 1
+ 345 2681
+ 339 2698
+ 396 2687
+ 386 2700
= 2701 436
= 2700 1
+ 345 2680
+ 342 2704
+ 396 2686
+ 349 2706
= 2707 491
= 2706 1
+ 345 2679
+ 343 2710
+ 396 2685
+ 395 2712
= 2713 493
+ 396 495
+ 387 583
= 2715 2716
spec 1066 344 1067
spec 2717 356 2718
refl 2711
law 2720
subst 2714 2710 358 2719 2721
spec 1060 2679 1068
subst 2709 2711 359 2722 2723
refl 2705
law 2725
subst 2708 2704 359 2724 2726
spec 1575 2680 1576
subst 2703 2705 360 2727 2728
refl 2699
law 2730
subst 2702 2698 360 2729 2731
+ 396 436
+ 386 583
= 2733 2734
spec 1066 339 1067
spec 2735 2681 2736
subst 2697 2699 2639 2732 2737
refl 2693
law 2739
subst 2696 2692 2639 2738 2740
+ 396 414
+ 384 583
= 2742 2743
spec 1066 337 1067
spec 2744 2682 2745
subst 2691 2693 2640 2741 2746
+ 2607 2617
+ 345 2748
+ 2619 2630
+ 396 2750
= 2751 583
= 2750 1
+ 344 355
+ 343 2754
+ 342 2755
+ 339 2756
+ 337 2757
+ 346 2758
+ 387 465
+ 395 2760
+ 349 2761
+ 386 2762
+ 384 2763
+ 397 2764
= 2765 1
+ 346 2757
+ 337 2767
+ 397 2763
+ 384 2769
= 2770 414
= 2769 1
+ 346 2756
+ 339 2773
+ 397 2762
+ 386 2775
= 2776 436
= 2775 1
+ 346 2755
+ 342 2779
+ 397 2761
+ 349 2781
= 2782 491
= 2781 1
+ 346 2754
+ 343 2785
+ 397 2760
+ 395 2787
= 2788 493
+ 397 495
+ 387 585
= 2790 2791
spec 1086 344 1087
spec 2792 355 2793
refl 2786
law 2795
subst 2789 2785 2679 2794 2796
spec 1080 2754 1088
subst 2784 2786 2680 2797 2798
refl 2780
law 2800
subst 2783 2779 2680 2799 2801
spec 1622 2755 1623
subst 2778 2780 2681 2802 2803
refl 2774
law 2805
subst 2777 2773 2681 2804 2806
+ 397 436
+ 386 585
= 2808 2809
spec 1086 339 1087
spec 2810 2756 2811
subst 2772 2774 2682 2807 2812
refl 2768
law 2814
subst 2771 2767 2682 2813 2815
+ 397 414
+ 384 585
= 2817 2818
spec 1086 337 1087
spec 2819 2757 2820
subst 2766 2768 2683 2816 2821
+ 373 2617
+ 346 2823
+ 399 2630
+ 397 2825
= 2826 585
= 2825 1
+ 349 351
+ 348 2829
+ 347 2830
+ 344 2831
+ 343 2832
+ 342 2833
+ 339 2834
+ 337 2835
+ 107 2836
+ 334 461
+ 398 2838
+ 389 2839
+ 387 2840
+ 395 2841
+ 349 2842
+ 386 2843
+ 384 2844
+ 106 2845
= 2846 1
+ 107 2835
+ 337 2848
+ 106 2844
+ 384 2850
= 2851 414
= 2850 1
+ 107 2834
+ 339 2854
+ 106 2843
+ 386 2856
= 2857 436
= 2856 1
+ 107 2833
+ 342 2860
+ 106 2842
+ 349 2862
= 2863 491
= 2862 1
+ 107 2832
+ 343 2866
+ 106 2841
+ 395 2868
= 2869 493
= 2868 1
+ 107 2831
+ 344 2872
+ 106 2840
+ 387 2874
= 2875 495
= 2874 1
+ 107 2830
+ 347 2878
+ 106 2839
+ 389 2880
= 2881 587
= 2880 1
+ 107 2829
+ 348 2884
+ 106 2838
+ 398 2886
= 2887 712
+ 106 719
+ 334 721
= 2889 2890
spec 1496 349 1497
spec 2891 351 2892
refl 2885
law 2894
subst 2888 2884 353 2893 2895
+ 106 712
+ 398 721
= 2897 2898
spec 1496 348 1497
spec 2899 2829 2900
subst 2883 2885 354 2896 2901
refl 2879
law 2903
subst 2882 2878 354 2902 2904
+ 106 587
+ 389 721
= 2906 2907
spec 1496 347 1497
spec 2908 2830 2909
subst 2877 2879 355 2905 2910
refl 2873
law 2912
subst 2876 2872 355 2911 2913
+ 106 495
+ 387 721
= 2915 2916
spec 1496 344 1497
spec 2917 2831 2918
subst 2871 2873 2754 2914 2919
refl 2867
law 2921
subst 2870 2866 2754 2920 2922
spec 1492 2832 1498
subst 2865 2867 2755 2923 2924
refl 2861
law 2926
subst 2864 2860 2755 2925 2927
+ 106 491
+ 349 721
= 2929 2930
spec 1496 342 1497
spec 2931 2833 2932
subst 2859 2861 2756 2928 2933
refl 2855
law 2935
subst 2858 2854 2756 2934 2936
+ 106 436
+ 386 721
= 2938 2939
spec 1496 339 1497
spec 2940 2834 2941
subst 2853 2855 2757 2937 2942
refl 2849
law 2944
subst 2852 2848 2757 2943 2945
+ 106 414
+ 384 721
= 2947 2948
spec 1496 337 1497
spec 2949 2835 2950
subst 2847 2849 2758 2946 2951
+ 79 2617
+ 107 2953
+ 80 2630
+ 106 2955
= 2956 721
= 2955 1
+ 79 2616
+ 337 2959
+ 80 2629
+ 384 2961
= 2962 414
= 2961 1
+ 79 2615
+ 339 2965
+ 80 2628
+ 386 2967
= 2968 436
= 2967 1
+ 79 2614
+ 342 2971
+ 80 2627
+ 349 2973
= 2974 491
= 2973 1
+ 79 2613
+ 343 2977
+ 80 2626
+ 395 2979
= 2980 493
= 2979 1
+ 79 2612
+ 344 2983
+ 80 2625
+ 387 2985
= 2986 495
= 2985 1
+ 79 2611
+ 347 2989
+ 80 2624
+ 389 2991
= 2992 587
= 2991 1
+ 79 1209
+ 348 2995
+ 80 2623
+ 398 2997
= 2998 712
= 2997 1
+ 79 368
+ 349 3001
+ 80 350
+ 334 3003
= 3004 719
= 3003 1
+ 106 1232
+ 80 79
+ 87 3008
= 3009 723
spec 1444 87 1445
refl 3007
law 3012
subst 3010 1232 350 3011 3013
+ 80 723
+ 87 863
= 3015 3016
spec 1457 106 1458
spec 3017 87 3018
subst 3006 3007 351 3014 3019
refl 3002
law 3021
subst 3005 3001 351 3020 3022
+ 80 719
+ 334 863
= 3024 3025
spec 1457 349 1458
spec 3026 368 3027
subst 3000 3002 2829 3023 3028
refl 2996
law 3030
subst 2999 2995 2829 3029 3031
spec 1452 1209 1459
subst 2994 2996 2830 3032 3033
refl 2990
law 3035
subst 2993 2989 2830 3034 3036
+ 80 587
+ 389 863
= 3038 3039
spec 1457 347 1458
spec 3040 2611 3041
subst 2988 2990 2831 3037 3042
refl 2984
law 3044
subst 2987 2983 2831 3043 3045
+ 80 495
+ 387 863
= 3047 3048
spec 1457 344 1458
spec 3049 2612 3050
subst 2982 2984 2832 3046 3051
refl 2978
law 3053
subst 2981 2977 2832 3052 3054
spec 1467 2613 1468
subst 2976 2978 2833 3055 3056
refl 2972
law 3058
subst 2975 2971 2833 3057 3059
+ 80 491
+ 349 863
= 3061 3062
spec 1457 342 1458
spec 3063 2614 3064
subst 2970 2972 2834 3060 3065
refl 2966
law 3067
subst 2969 2965 2834 3066 3068
+ 80 436
+ 386 863
= 3070 3071
spec 1457 339 1458
spec 3072 2615 3073
subst 2964 2966 2835 3069 3074
refl 2960
law 3076
subst 2963 2959 2835 3075 3077
+ 80 414
+ 384 863
= 3079 3080
spec 1457 337 1458
spec 3081 2616 3082
subst 2958 2960 2836 3078 3083
refl 2954
law 3085
subst 2957 2953 2836 3084 3086
+ 399 1
+ 106 863
= 3088 3089
+ 1365 1
= 3091 1493
all 3092
spec 23 107 100
spec 3093 79 3094
spec 3090 2617 3095
subst 2828 2954 2837 3087 3096
subst 2828 2837 2758 2952 3097
refl 2824
law 3099
subst 2827 2823 2758 3098 3100
+ 2619 1
+ 397 3088
= 3102 3103
spec 1130 373 1131
spec 3104 2617 3105
subst 2753 2824 2759 3101 3106
subst 2753 2759 2683 2822 3107
refl 2749
law 3109
subst 2752 2748 2683 3108 3110
+ 2620 1
+ 396 3102
= 3112 3113
spec 1145 2607 1146
spec 3114 2617 3115
subst 2678 2749 2684 3111 3116
subst 2678 2684 2640 2747 3117
refl 2674
law 3119
subst 2677 2673 2640 3118 3120
+ 2621 1
+ 394 3112
= 3122 3123
spec 1177 2608 1178
spec 3124 2617 3125
subst 2638 2674 2641 3121 3126
subst 2638 2641 363 2672 3127
refl 2634
law 3129
subst 2637 2633 363 3128 3130
+ 2622 1
+ 347 3122
= 3132 3133
spec 1192 2609 1193
spec 3134 2617 3135
subst 2632 2634 364 3131 3136
+ 2610 251
+ 2622 314
= 3139 3132
= 314 1
+ 347 348
+ 344 3142
+ 343 3143
+ 339 3144
+ 337 3145
+ 3146 1210
+ 389 398
+ 387 3148
+ 395 3149
+ 386 3150
+ 384 3151
+ 349 2623
+ 3152 3153
= 3154 1
+ 3145 1210
+ 337 3156
+ 3151 3153
+ 384 3158
= 3159 414
= 3158 1
+ 3144 1210
+ 339 3162
+ 3150 3153
+ 386 3164
= 3165 436
= 3164 1
+ 342 2613
+ 343 3168
+ 395 491
+ 349 493
= 3170 3171
+ 336 8
+ 336 1
+ 5 3174
= 3173 3175
all 3176
spec 34 343 100
spec 3177 342 3178
spec 3172 2613 3179
+ 3143 1210
+ 343 3181
+ 3149 3153
+ 395 3183
= 3184 493
= 3183 1
+ 342 2612
+ 344 3187
spec 512 2612 513
+ 3142 1210
+ 344 3190
+ 3148 3153
+ 387 3192
= 3193 495
= 3192 1
+ 342 2611
+ 347 3196
spec 623 2611 624
+ 348 1210
+ 347 3199
+ 398 3153
+ 389 3201
= 3202 587
+ 398 491
+ 349 712
= 3204 3205
+ 338 8
+ 338 1
+ 5 3208
= 3207 3209
all 3210
spec 34 348 100
spec 3211 342 3212
spec 3206 1209 3213
refl 3200
law 3215
subst 3203 3199 3196 3214 3216
+ 3148 1
+ 389 712
= 3218 3219
spec 966 348 967
spec 3220 1210 3221
subst 3195 3200 3197 3217 3222
subst 3195 3197 3187 3198 3223
refl 3191
law 3225
subst 3194 3190 3187 3224 3226
+ 3149 1
+ 387 3218
= 3228 3229
spec 981 3142 982
spec 3230 1210 3231
subst 3186 3191 3188 3227 3232
subst 3186 3188 3168 3189 3233
refl 3182
law 3235
subst 3185 3181 3168 3234 3236
+ 3150 1
+ 395 3228
= 3238 3239
+ 1413 1
= 3241 3173
all 3242
spec 23 343 100
spec 3243 3143 3244
spec 3240 1210 3245
subst 3167 3182 3169 3237 3246
subst 3167 3169 2615 3180 3247
refl 3163
law 3249
subst 3166 3162 2615 3248 3250
+ 3151 1
+ 386 3238
= 3252 3253
spec 996 3144 997
spec 3254 1210 3255
subst 3161 3163 2616 3251 3256
refl 3157
law 3258
subst 3160 3156 2616 3257 3259
+ 3152 1
+ 384 3252
= 3261 3262
spec 1011 3145 1012
spec 3263 1210 3264
subst 3155 3157 2617 3260 3265
+ 3146 250
+ 3152 313
= 3268 3261
= 313 1
+ 1210 0
add0 1210
law 3272
+ 1210 249
+ 3153 312
+ 3153 1
= 3275 3276
= 312 1
* 1027 0
mul0 1027
law 3280
= 312 1214
refl 249
law 3283
subst 3282 137 1027 1530 3284
subst 3278 3279 0 3281 3285
refl 3274
law 3287
subst 3277 249 0 3286 3288
+ 1 312
= 313 3290
= 307 1
* 1210 45
* 3153 45
= 3294 1
* 342 45
* 1209 45
+ 3296 3297
* 349 45
* 2623 45
+ 3299 3300
= 3301 1
+ 342 3297
+ 349 3300
= 3304 491
= 3300 1
* 368 45
+ 3299 3307
* 334 45
* 350 45
+ 3309 3310
= 3311 1
+ 349 3307
+ 334 3310
= 3314 719
= 3310 1
* 87 45
+ 1343 3317
+ 3317 1341
= 3319 1
+ 106 3317
+ 87 1341
= 3322 723
spec 47 87 100
refl 3321
law 3325
subst 3323 3317 87 3324 3326
+ 1 1341
= 3319 3328
spec 47 106 100
refl 3318
law 3331
subst 3329 1343 106 3330 3332
subst 3320 3321 368 3327 3333
* 350 1
+ 1367 108
= 3335 3336
* 948 1
+ 108 50
= 3338 3339
all 3340
spec 71 106 100
spec 3341 87 3342
spec 3337 45 3343
subst 3316 3318 368 3334 3344
refl 3313
law 3346
subst 3315 3307 368 3345 3347
+ 1 3310
= 3311 3349
spec 47 349 100
refl 3308
law 3352
subst 3350 3299 349 3351 3353
subst 3312 3313 1209 3348 3354
* 2623 1
+ 1700 3335
= 3356 3357
+ 340 5
* 3359 1
+ 1711 50
= 3360 3361
all 3362
spec 71 349 100
spec 3363 368 3364
spec 3358 45 3365
subst 3306 3308 1209 3355 3366
refl 3303
law 3368
subst 3305 3297 1209 3367 3369
+ 1 3300
= 3301 3371
spec 47 342 100
refl 3298
law 3374
subst 3372 3296 342 3373 3375
subst 3302 3303 1210 3370 3376
* 3153 1
* 349 1
+ 3379 3356
= 3378 3380
* 1157 1
+ 1700 50
= 3382 3383
all 3384
spec 71 342 100
spec 3385 1209 3386
spec 3381 45 3387
subst 3295 3298 1210 3377 3388
= 307 46
refl 248
law 3391
subst 3390 139 1210 1304 3392
subst 3292 3293 1210 3389 3393
refl 250
law 3395
subst 3291 248 1210 3394 3396
subst 3270 3274 3271 3289 3397
subst 3270 3271 1210 3273 3398
refl 3267
law 3400
subst 3269 250 1210 3399 3401
+ 1 313
= 314 3403
= 303 1
+ 339 343
+ 337 3406
+ 3143 3407
+ 386 395
+ 384 3409
+ 3149 3410
= 3411 1
+ 343 3142
+ 339 3413
+ 337 3414
+ 344 3415
+ 395 3148
+ 386 3417
+ 384 3418
+ 387 3419
= 3420 1
+ 344 3414
+ 337 3422
+ 387 3418
+ 384 3424
= 3425 414
= 3424 1
+ 344 3413
+ 339 3428
+ 387 3417
+ 386 3430
= 3431 436
spec 497 3142 505
refl 3429
law 3434
subst 3432 3428 3144 3433 3435
+ 387 436
+ 386 495
= 3437 3438
spec 503 339 504
spec 3439 3413 3440
subst 3427 3429 3145 3436 3441
refl 3423
law 3443
subst 3426 3422 3145 3442 3444
+ 387 414
+ 384 495
= 3446 3447
spec 503 337 504
spec 3448 3414 3449
subst 3421 3423 3146 3445 3450
+ 3142 3407
+ 344 3452
+ 3148 3410
+ 387 3454
= 3455 495
= 3454 1
+ 339 1473
+ 337 3458
+ 347 3459
+ 386 1475
+ 384 3461
+ 389 3462
= 3463 1
+ 347 3458
+ 337 3465
+ 389 3461
+ 384 3467
= 3468 414
= 3467 1
+ 347 1473
+ 339 3471
+ 389 1475
+ 386 3473
= 3474 436
spec 614 348 615
refl 3472
law 3477
subst 3475 3471 3413 3476 3478
spec 2336 1473 2337
subst 3470 3472 3414 3479 3480
refl 3466
law 3482
subst 3469 3465 3414 3481 3483
+ 389 414
= 3485 2344
spec 596 337 597
spec 3486 3458 3487
subst 3464 3466 3415 3484 3488
+ 348 3407
+ 347 3490
+ 398 3410
+ 389 3492
= 3493 587
= 3492 1
+ 348 3406
+ 337 3496
+ 398 3409
+ 384 3498
= 3499 414
= 3498 1
+ 339 1503
+ 398 395
+ 386 3503
= 3504 436
refl 3502
law 3506
subst 3505 1503 1473 1507 3507
+ 398 436
+ 386 712
= 3509 3510
spec 3211 339 3212
spec 3511 343 3512
subst 3501 3502 3458 3508 3513
refl 3497
law 3515
subst 3500 3496 3458 3514 3516
+ 398 414
+ 384 712
= 3518 3519
spec 3211 337 3212
spec 3520 3406 3521
subst 3495 3497 3459 3517 3522
refl 3491
law 3524
subst 3494 3490 3459 3523 3525
spec 3220 3407 3221
subst 3457 3491 3460 3526 3527
subst 3457 3460 3415 3489 3528
refl 3453
law 3530
subst 3456 3452 3415 3529 3531
spec 3230 3407 3231
subst 3412 3453 3416 3532 3533
subst 3412 3416 3146 3451 3534
+ 3143 246
+ 3149 302
= 3537 3228
= 302 1
* 1943 1
* 1946 5
= 3541 1
* 1942 1
+ 1415 3543
* 383 5
* 1945 5
+ 3545 3546
= 3547 1
+ 337 3543
+ 384 3546
= 3550 414
= 3546 1
+ 1391 83
* 385 5
+ 3554 124
= 3555 1
+ 339 83
+ 386 124
= 3558 436
refl 3557
law 3560
subst 3559 83 343 1511 3561
= 3555 1515
= 3554 1
* 101 1288
* 107 1805
= 3566 1
* 1729 119
spec 1735 119 1737
* 214 119
* 256 147
= 3571 1724
refl 3570
law 3573
subst 3572 214 1729 1746 3574
= 1 3571
spec 1753 119 1760
subst 3576 3570 3565 3577 3574
subst 3567 3570 3568 3575 3578
subst 3567 3568 339 3569 3579
* 101 120
* 107 152
= 3582 1733
refl 3581
law 3584
subst 3583 120 1288 1841 3585
spec 2011 1 2012
subst 3564 3581 3565 3586 3587
subst 3564 3565 339 3580 3588
refl 3553
law 3590
subst 3563 1391 339 3589 3591
subst 3556 3557 3406 3562 3592
spec 2022 1 2030
subst 3552 3553 3406 3593 3594
refl 3549
law 3596
subst 3551 3543 3406 3595 3597
+ 1 3546
= 3547 3599
= 3545 1
* 17 1724
* 101 1726
= 3603 1
* 1808 147
spec 1813 147 1814
* 61 147
* 197 164
= 3608 1741
refl 3607
law 3610
subst 3609 61 1808 1821 3611
= 1 3608
spec 1828 147 1831
subst 3613 3607 3602 3614 3611
subst 3604 3607 3605 3612 3615
subst 3604 3605 337 3606 3616
* 101 169
= 3618 214
refl 2376
law 3620
subst 3619 148 1724 1770 3621
spec 2076 1 2077
subst 3601 2376 3602 3622 3623
subst 3601 3602 337 3617 3624
refl 3544
law 3626
subst 3600 1415 337 3625 3627
subst 3548 3549 3407 3598 3628
spec 2087 1 2095
subst 3542 3544 3407 3629 3630
= 302 55
refl 246
law 3633
subst 3632 232 1943 2164 3634
subst 3539 3540 3407 3631 3635
refl 3536
law 3637
subst 3538 246 3407 3636 3638
+ 1 302
= 303 3640
= 296 1
* 1694 5
* 1697 17
= 3644 1
* 334 5
* 1693 5
+ 3646 3647
* 340 17
* 1696 17
+ 3649 3650
= 3651 1
+ 344 3647
+ 387 3650
= 3654 495
= 3650 1
+ 1703 81
* 388 17
+ 3658 308
= 3659 1
+ 347 81
+ 389 308
= 3662 587
refl 3661
law 3664
subst 3663 81 348 1517 3665
+ 1 308
= 3659 3667
= 3658 1
* 107 2040
= 3670 1
* 1810 147
spec 1981 147 1984
* 196 164
= 3674 1741
refl 1817
law 3676
subst 3675 197 1810 1989 3677
= 1 3674
spec 1996 147 1997
subst 3679 1817 1806 3680 3677
subst 3671 1817 3672 3678 3681
subst 3671 3672 347 3673 3682
* 107 2067
= 3684 1733
refl 1837
law 3686
subst 3685 152 1805 2070 3687
spec 1776 5 1777
subst 3669 1837 1806 3688 3689
subst 3669 1806 347 3683 3690
refl 3657
law 3692
subst 3668 1703 347 3691 3693
subst 3660 3661 3142 3666 3694
spec 1787 5 1795
subst 3656 3657 3142 3695 3696
refl 3653
law 3698
subst 3655 3647 3142 3697 3699
+ 1 3650
= 3651 3701
= 3649 1
* 17 395
* 101 336
= 3705 1
* 215 119
spec 2046 119 2047
* 60 119
* 2050 147
= 3710 1724
refl 3709
law 3712
subst 3711 60 215 2053 3713
= 1 3710
spec 2060 119 2061
subst 3715 3709 3704 3716 3713
subst 3706 3709 3707 3714 3717
subst 3706 3707 344 3708 3718
* 17 124
* 101 229
= 3721 214
refl 3720
law 3723
subst 3722 124 395 2005 3724
spec 1845 5 1846
subst 3703 3720 3704 3725 3726
subst 3703 3704 344 3719 3727
refl 3648
law 3729
subst 3702 3646 344 3728 3730
subst 3652 3653 3143 3700 3731
spec 1856 5 1863
subst 3645 3648 3143 3732 3733
= 296 1808
refl 245
law 3736
subst 3735 238 1694 1931 3737
subst 3642 3643 3143 3734 3738
refl 247
law 3740
subst 3641 245 3143 3739 3741
subst 3405 3536 3408 3639 3742
subst 3405 3408 3146 3535 3743
refl 251
law 3745
subst 3404 247 3146 3744 3746
subst 3141 3267 3147 3402 3747
subst 3141 3147 2617 3266 3748
refl 3138
law 3750
subst 3140 251 2617 3749 3751
+ 1 314
= 315 3753
= 262 1
+ 346 107
+ 345 3756
+ 341 3757
+ 335 3758
+ 79 3759
+ 397 106
+ 396 3761
+ 394 3762
+ 347 3763
+ 80 3764
= 3765 1
+ 79 3758
+ 335 3767
+ 80 3763
+ 347 3769
= 3770 412
= 3769 1
+ 79 3757
+ 341 3773
+ 80 3762
+ 394 3775
= 3776 484
= 3775 1
+ 79 3756
+ 345 3779
+ 80 3761
+ 396 3781
= 3782 583
= 3781 1
+ 346 1438
+ 397 1440
= 3786 585
refl 3785
law 3788
subst 3787 1438 373 1446 3789
+ 80 585
+ 397 863
= 3791 3792
spec 1457 346 1458
spec 3793 107 3794
subst 3784 3785 2607 3790 3795
refl 3780
law 3797
subst 3783 3779 2607 3796 3798
+ 80 583
+ 396 863
= 3800 3801
spec 1457 345 1458
spec 3802 3756 3803
subst 3778 3780 2608 3799 3804
refl 3774
law 3806
subst 3777 3773 2608 3805 3807
+ 80 484
+ 394 863
= 3809 3810
spec 1457 341 1458
spec 3811 3757 3812
subst 3772 3774 2609 3808 3813
refl 3768
law 3815
subst 3771 3767 2609 3814 3816
+ 80 412
+ 347 863
= 3818 3819
spec 1457 335 1458
spec 3820 3758 3821
subst 3766 3768 2610 3817 3822
= 262 863
= 261 1
+ 345 346
+ 341 3826
+ 335 3827
+ 107 3828
+ 396 397
+ 394 3830
+ 347 3831
+ 106 3832
= 3833 1
+ 107 3827
+ 335 3835
+ 106 3831
+ 347 3837
= 3838 412
= 3837 1
+ 107 3826
+ 341 3841
+ 106 3830
+ 394 3843
= 3844 484
= 3843 1
+ 107 346
+ 345 3847
+ 106 397
+ 396 3849
= 3850 583
spec 1484 346 1485
refl 3848
law 3853
subst 3851 3847 3756 3852 3854
+ 106 583
+ 396 721
= 3856 3857
spec 1496 345 1497
spec 3858 346 3859
subst 3846 3848 3757 3855 3860
refl 3842
law 3862
subst 3845 3841 3757 3861 3863
+ 106 484
+ 394 721
= 3865 3866
spec 1496 341 1497
spec 3867 3826 3868
subst 3840 3842 3758 3864 3869
refl 3836
law 3871
subst 3839 3835 3758 3870 3872
+ 106 412
+ 347 721
= 3874 3875
spec 1496 335 1497
spec 3876 3827 3877
subst 3834 3836 3759 3873 3878
= 261 721
= 260 1
+ 335 346
+ 341 345
+ 3882 3883
+ 347 397
+ 394 396
+ 3885 3886
= 3887 1
+ 346 3883
+ 335 3889
+ 397 3886
+ 347 3891
= 3892 412
= 3891 1
+ 346 345
+ 341 3895
+ 397 396
+ 394 3897
= 3898 484
+ 1 397
= 585 3900
spec 15 346 100
spec 3901 345 3902
refl 3896
law 3904
subst 3899 3895 3826 3903 3905
spec 1630 345 1631
subst 3894 3896 3827 3906 3907
refl 3890
law 3909
subst 3893 3889 3827 3908 3910
+ 3885 1
= 3912 1638
spec 1192 346 1193
spec 3913 3883 3914
subst 3888 3890 3828 3911 3915
+ 3882 217
+ 3885 259
= 3918 3912
= 259 1
* 147 2353
* 164 2355
= 3922 1
* 147 1729
* 147 215
+ 3924 3925
* 164 1731
* 164 257
+ 3927 3928
= 3929 1
+ 341 3925
+ 394 3928
= 3932 484
= 3928 1
* 5 229
* 17 298
= 3936 61
refl 3935
law 3938
subst 3937 229 336 2145 3939
* 1805 17
spec 2492 17 2493
* 152 17
* 2067 101
= 3944 1729
refl 3943
law 3946
subst 3945 152 1805 2070 3947
= 1 3944
spec 2504 17 2510
subst 3949 3943 3925 3950 3947
subst 3934 3943 3941 3948 3951
subst 3934 3941 3935 3942 3952
subst 3934 3935 345 3940 3953
refl 3931
law 3955
subst 3933 3925 345 3954 3956
+ 1 3928
= 3929 3958
= 3927 1
* 1 234
* 5 292
= 3962 50
refl 3961
law 3964
subst 3963 234 340 1918 3965
* 1724 101
spec 2531 101 2532
* 148 101
* 169 107
= 3970 1743
refl 3969
law 3972
subst 3971 148 1724 1770 3973
= 1 3970
spec 2392 101 2541
subst 3975 3969 3924 3976 3973
subst 3960 3969 3967 3974 3977
subst 3960 3967 3961 3968 3978
subst 3960 3961 341 3966 3979
refl 3926
law 3981
subst 3959 3924 341 3980 3982
subst 3930 3931 3883 3957 3983
* 164 2439
+ 3927 165
= 3985 3986
spec 2558 1729 2559
spec 3987 215 3988
subst 3923 3926 3883 3984 3989
= 259 165
refl 217
law 3992
subst 3991 216 2353 2456 3993
subst 3920 3921 3883 3990 3994
refl 3917
law 3996
subst 3919 217 3883 3995 3997
+ 1 259
= 260 3999
= 199 1
* 119 2467
* 147 2469
= 4003 1
* 119 1808
* 119 1810
+ 4005 4006
* 147 1978
+ 2473 4008
= 4009 1
+ 335 4006
+ 347 4008
= 4012 412
= 4008 1
* 5 228
* 17 297
= 4016 61
refl 4015
law 4018
subst 4017 228 338 2151 4019
* 395 101
spec 2377 101 2378
* 124 101
* 229 107
= 4024 1743
refl 4023
law 4026
subst 4025 124 395 2005 4027
= 1 4024
spec 2389 101 2395
subst 4029 4023 4006 4030 4027
subst 4014 4023 4021 4028 4031
subst 4014 4021 4015 4022 4032
subst 4014 4015 346 4020 4033
refl 4011
law 4035
subst 4013 4006 346 4034 4036
+ 1 4008
= 4009 4038
= 2473 1
* 1 235
= 2483 50
refl 4041
law 4043
subst 4042 235 334 1912 4044
* 1288 17
spec 2416 17 2417
* 120 17
= 2495 1729
refl 4048
law 4050
subst 4049 120 1288 1841 4051
= 1 2495
spec 2428 17 2429
subst 4053 4048 4005 4054 4051
subst 4040 4048 4046 4052 4055
subst 4040 4046 4041 4047 4056
subst 4040 4041 335 4045 4057
refl 4007
law 4059
subst 4039 4005 335 4058 4060
subst 4010 4011 3882 4037 4061
* 147 2551
+ 2473 148
= 4063 4064
spec 2446 1808 2447
spec 4065 1810 4066
subst 4004 4007 3882 4062 4067
= 199 148
refl 213
law 4070
subst 4069 211 2467 2583 4071
subst 4001 4002 3882 4068 4072
refl 218
law 4074
subst 4000 213 3882 4073 4075
subst 3881 3917 3884 3998 4076
subst 3881 3884 3828 3916 4077
refl 219
law 4079
subst 3880 218 3828 4078 4080
subst 3825 3829 3759 3879 4081
refl 220
law 4083
subst 3824 219 3759 4082 4084
subst 3755 3760 2610 3823 4085
refl 253
law 4087
subst 3754 220 2610 4086 4088
subst 316 3138 2618 3752 4089
subst 316 2618 364 3137 4090
subst 316 364 317 2606 4091
subst 316 317 254 333 4092
mp 255 291 4093
intro 4094
+ 46 324
+ 322 4096
+ 307 1214
+ 303 4098
= 4097 4099
= 1 311
subst 4101 137 139 100 1528
+ 1808 321
+ 307 324
+ 4103 4104
+ 296 55
+ 4106 4104
= 4105 4107
= 1 301
subst 4109 232 238 100 2162
+ 245 239
+ 248 242
+ 4111 4112
refl 4113
law 4114
subst 4108 238 232 4110 4115
subst 4100 139 137 4102 4116
mp 252 4095 4117
mp 226 227 4118
intro 4119
mp 210 212 4120
intro 4121
mp 195 100 4122
intro 4123
gen 4124
mp 142 100 4125
intro 4126
dne 4127
mp 179 100 4128
intro 4129
gen 4130
mp 145 100 4131
intro 4132
dne 4133
intro 4134
mp 163 100 4135
intro 4136
gen 4137
mp 96 100 4138
intro 4139
dne 4140
mp 135 100 4141
intro 4142
gen 4143
mp 99 100 4144
intro 4145
dne 4146
intro 4147
gen 4148
gen 4149
gen 4150
gen 4151
gen 4152
gen 4153
gen 4154
gen 4155
intro 4156
s 1
* 60 4158
* 5 4158
* 17 4160
= 4159 4161
imp 75 4162
all 4163
* 50 0
* 5 1214
= 4165 4166
ind 75
* 60 0
= 4169 1
= 0 1
* 5 0
* 17 0
= 4173 61
= 1 4172
mul0 1
law 4176
refl 1214
law 4178
subst 4175 1214 0 4177 4179
refl 4172
law 4181
subst 4174 0 1214 4180 4182
= 1 4173
mul0 5
law 4185
subst 4184 4172 0 4186 4182
subst 4171 4172 4166 4183 4187
mul0 50
law 4189
subst 4170 0 4166 4188 4190
mp 4167 4168 4191
* 2050 6
= 4193 1
+ 73 60
* 2050 5
+ 4196 2050
= 4197 1
+ 74 60
* 101 60
+ 4200 2050
= 4201 1
+ 50 5
* 17 4203
+ 60 17
* 101 4205
= 4206 214
* 17 6
= 1 4208
mulS 5 1
law 4210
refl 4160
law 4212
subst 4209 4160 4203 4211 4213
refl 4204
law 4215
subst 4207 4203 4160 4214 4216
= 1 4206
+ 60 1
* 101 4219
+ 4200 214
= 4220 4221
* 107 8
+ 256 1733
= 4223 4224
all 4225
spec 65 17 100
spec 4226 50 4227
spec 4222 5 4228
subst 4218 4204 4199 4229 4216
subst 4202 4204 4161 4217 4230
+ 1 2050
= 4197 4232
refl 4195
law 4234
subst 4233 73 74 100 4235
subst 4198 4199 4161 4231 4236
mulS 60 1
law 4238
subst 4194 4195 4161 4237 4239
intro 4240
gen 4241
mp 4164 4192 4242
gen 4243
gen 4244
mp 78 4157 4245
intro 4246
+ 101 17
* 4248 5
= 4249 1
* 1 18
* 5 4248
= 4252 1
+ 1808 55
+ 1810 215
= 4255 1
+ 61 55
+ 197 215
+ 197 1
= 4258 4259
spec 57 1 100
spec 56 5 4261
refl 4257
law 4263
subst 4260 55 50 4262 4264
+ 1 215
= 4255 4266
spec 56 17 4261
refl 4254
law 4269
subst 4267 1808 61 4268 4270
subst 4256 4257 68 4265 4271
+ 101 1
* 5 4273
+ 1810 50
= 4274 4275
spec 65 1 100
spec 64 17 4277
spec 4276 5 4278
subst 4253 4254 68 4272 4279
* 4248 1
* 1 4248
= 4281 4282
spec 57 18 100
spec 4283 1 4284
subst 4250 4251 68 4280 4285
gen 4286
gen 4287
gen 4288
mp 72 4247 4289
intro 4290
+ 5 4158
* 17 4292
* 17 4158
+ 60 4294
= 4293 4295
imp 63 4296
all 4297
+ 1 0
* 5 4299
+ 50 4172
= 4300 4301
ind 63
+ 5 0
* 17 4304
= 4305 1
= 60 1
+ 50 0
+ 60 0
= 4309 4219
refl 4308
law 4311
subst 4310 0 4172 4187 4312
= 1 4309
add0 50
law 4315
subst 4314 4308 50 4316 4312
subst 4307 4308 4301 4313 4317
= 4305 61
add0 1
law 4320
refl 4300
law 4322
subst 4319 4299 1 4321 4323
subst 4306 50 4301 4318 4324
mp 4302 4303 4325
+ 17 6
* 101 4327
= 4328 1
* 17 9
s 18
* 101 4331
= 4332 1
+ 59 17
* 101 18
+ 4335 101
= 4336 1
+ 62 17
+ 2050 197
+ 4339 101
= 4340 1
+ 61 17
+ 60 4342
+ 197 101
+ 2050 4344
+ 2050 1
= 4345 4346
* 101 6
= 1 4348
mulS 17 1
law 4350
refl 4294
law 4352
subst 4349 4294 4342 4351 4353
refl 4343
law 4355
subst 4347 4342 4294 4354 4356
+ 4339 1
+ 2050 4259
= 4358 4359
* 107 101
+ 4361 5
+ 4362 1
+ 4361 8
= 4363 4364
all 4365
spec 23 60 100
spec 4366 61 4367
spec 4360 17 4368
subst 4341 4343 4295 4357 4369
+ 1 101
= 4336 4371
refl 4334
law 4373
subst 4372 59 62 100 4374
subst 4337 4338 4295 4370 4375
mulS 17 8
law 4377
subst 4333 4334 4295 4376 4378
= 4328 214
addS 5 1
law 4381
refl 4293
law 4383
subst 4380 4292 9 4382 4384
subst 4329 4330 4295 4379 4385
intro 4386
gen 4387
mp 4298 4326 4388
gen 4389
gen 4390
mp 66 4291 4391
intro 4392
* 4158 5
= 4160 4394
imp 56 4395
all 4396
= 1214 42
ind 56
= 4172 1
* 0 5
= 1 4401
spec 43 1 100
refl 42
law 4404
subst 4402 42 0 4403 4405
subst 4400 0 42 4406 4177
mp 4398 4399 4407
= 4208 1
= 4205 1
+ 55 5
* 6 17
= 1 4412
spec 53 1 100
spec 52 5 4414
refl 4394
law 4416
subst 4413 4394 4411 4415 4417
+ 1 17
= 4205 4419
refl 4203
law 4421
subst 4420 50 55 100 4422
subst 4410 4411 4394 4418 4423
subst 4409 4203 4394 4424 4211
intro 4425
gen 4426
mp 4397 4408 4427
gen 4428
mp 58 4393 4429
intro 4430
* 6 4158
+ 4160 4158
= 4432 4433
imp 52 4434
all 4435
* 4158 0
+ 1214 0
= 4437 4438
ind 52
* 6 0
= 4441 1
+ 4172 0
= 1 4443
add0 1214
law 4445
refl 4438
law 4447
subst 4444 4438 1214 4446 4448
subst 4171 1214 4438 4449 4180
mul0 4158
law 4451
subst 4442 0 4438 4450 4452
mp 4439 4440 4453
s 17
* 4455 6
= 4456 1
+ 49 6
* 4455 5
+ 4459 4455
= 4460 1
+ 51 6
+ 60 5
+ 4463 4455
= 4464 1
+ 51 5
s 4466
+ 4463 17
s 4468
= 4469 1
+ 4203 1
s 4471
+ 4205 5
s 4473
= 4474 1
+ 4203 4158
+ 4205 6
+ 1 6
= 4477 4478
refl 4476
law 4480
subst 4479 4203 4160 4214 4481
= 1 4477
addS 4203 1
law 4484
subst 4483 4476 4472 4485 4481
subst 4475 4476 4433 4482 4486
= 4469 4158
+ 4463 1
+ 4219 5
= 4489 4490
+ 2050 5
+ 4492 1
+ 4346 5
= 4493 4494
all 4495
spec 29 50 100
spec 4496 1 4497
spec 4491 5 4498
refl 4467
law 4500
subst 4488 4466 4471 4499 4501
subst 4470 4472 4433 4487 4502
addS 51 5
law 4504
subst 4465 4467 4433 4503 4505
+ 1 4455
= 4460 4507
refl 4458
law 4509
subst 4508 49 51 100 4510
subst 4461 4462 4433 4506 4511
mulS 6 1
law 4513
subst 4457 4458 4433 4512 4514
intro 4515
gen 4516
mp 4436 4454 4517
gen 4518
mp 54 4431 4519
intro 4520
* 5 45
= 4522 1
+ 1214 1
+ 4172 5
= 4525 1
spec 3 1 100
= 4525 13
refl 4524
law 4529
subst 4528 1214 0 4177 4530
subst 4526 2 1 4527 4531
mulS 1 0
law 4533
subst 4523 4524 1 4532 4534
gen 4535
mp 48 4521 4536
intro 4537
* 0 4158
= 4539 0
imp 43 4540
all 4541
* 0 0
= 4543 0
ind 43
mul0 0
law 4546
mp 4544 4545 4547
* 0 6
= 4549 1
+ 42 0
+ 4401 0
= 4552 1
add0 42
law 4554
subst 4553 42 0 100 4555
mulS 0 1
law 4557
subst 4550 4551 0 4556 4558
intro 4559
gen 4560
mp 4542 4548 4561
mp 44 4538 4562
intro 4563
+ 17 4158
= 4565 4292
imp 4566 37
imp 38 4567
all 4568
= 4304 4299
= 5 1
imp 4570 4571
ind 38
= 17 1
+ 17 0
= 4575 1
subst 4576 4299 1 4321 100
= 1 4575
add0 5
law 4579
refl 4304
law 4581
subst 4578 4304 5 4580 4582
subst 4574 4304 1 4577 4583
intro 4584
mp 4572 4573 4585
s 25
= 4587 9
inj 25 8
law 4589
+ 101 5
s 4591
= 4592 1
+ 101 6
= 4594 1
subst 4595 4292 9 4382 100
= 1 4594
addS 17 1
law 4598
refl 4565
law 4600
subst 4597 4565 4587 4599 4601
subst 4593 4565 9 4596 4602
mp 4588 4590 4603
mp 36 100 4604
intro 4605
intro 4606
gen 4607
mp 4569 4586 4608
gen 4609
gen 4610
mp 41 4564 4611
intro 4612
+ 101 18
= 4614 1
+ 4248 5
= 4616 1
+ 5 17
+ 4618 1
+ 17 101
+ 4620 1
+ 17 4273
= 4621 4622
+ 4591 1
+ 101 8
= 4624 4625
all 4626
spec 23 5 100
spec 4627 17 4628
spec 4623 1 4629
= 4616 13
= 4273 4371
spec 15 17 100
spec 4632 5 4633
refl 19
law 4635
subst 4631 18 4618 4634 4636
subst 4617 4619 31 4630 4637
= 1 4616
+ 4248 1
+ 101 25
= 4640 4641
+ 107 5
+ 4643 1
+ 107 8
= 4644 4645
all 4646
spec 23 17 100
spec 4647 5 4648
spec 4642 1 4649
subst 4639 19 20 4650 4636
subst 4615 19 31 4638 4651
gen 4652
gen 4653
gen 4654
mp 35 4613 4655
intro 4656
+ 17 13
+ 4591 17
= 1 4659
spec 4647 1 4648
spec 4626 5 4661
refl 26
law 4663
subst 4660 26 4658 4662 4664
= 4614 4273
= 25 4419
spec 15 5 100
spec 4667 1 4668
refl 20
law 4670
subst 4666 8 13 4669 4671
subst 4615 4658 26 4665 4672
subst 4617 20 26 4673 4650
gen 4674
gen 4675
gen 4676
mp 30 4657 4677
intro 4678
+ 18 4158
+ 17 4292
= 4680 4681
imp 21 4682
all 4683
+ 8 0
+ 5 4299
= 4685 4686
ind 21
+ 18 0
= 4689 1
= 18 25
= 1 4304
refl 4299
law 4693
subst 4692 4299 1 4321 4694
refl 8
law 4696
subst 4691 1 4299 4695 4697
add0 8
law 4699
subst 4690 8 4686 4698 4700
mp 4687 4688 4701
+ 4248 6
= 4703 1
s 19
s 4616
= 4706 1
s 20
s 4614
= 4709 1
+ 17 9
+ 101 4331
= 4712 4273
= 1 4327
refl 4292
law 4715
subst 4714 4292 9 4382 4716
refl 4711
law 4718
subst 4713 9 4292 4717 4719
= 1 4712
addS 17 8
law 4722
subst 4721 4711 4708 4723 4719
subst 4710 4711 4681 4720 4724
= 4706 4158
refl 4705
law 4727
subst 4726 19 20 100 4728
subst 4707 4708 4681 4725 4729
addS 18 1
law 4731
subst 4704 4705 4681 4730 4732
intro 4733
gen 4734
mp 4684 4702 4735
gen 4736
gen 4737
mp 24 4679 4738
intro 4739
+ 4158 5
= 4292 4741
imp 14 4742
all 4743
= 4299 2
ind 14
= 4304 1
+ 0 5
= 1 4748
refl 2
law 4750
subst 4749 2 1 4527 4751
subst 4747 1 2 4752 4321
mp 4745 4746 4753
= 4327 1
= 4331 1
s 13
+ 6 17
= 1 4758
spec 11 1 100
spec 10 5 4760
refl 4741
law 4762
subst 4759 4741 4757 4761 4763
= 4331 4158
refl 9
law 4766
subst 4765 8 13 100 4767
subst 4756 4757 4741 4764 4768
subst 4755 9 4741 4769 4382
intro 4770
gen 4771
mp 4744 4754 4772
gen 4773
mp 16 4740 4774
intro 4775
+ 6 4158
s 4292
= 4777 4778
imp 10 4779
all 4780
+ 4158 0
s 4299
= 4782 4783
ind 10
+ 6 0
= 4786 1
= 6 4158
refl 4158
law 4789
subst 4788 1 4299 4695 4790
add0 4158
law 4792
subst 4787 4158 4783 4791 4793
mp 4784 4785 4794
+ 4455 6
= 4796 1
s 7
+ 4455 5
s 4799
= 4800 1
s 9
s 4331
= 4803 4158
refl 4802
law 4805
subst 4804 9 4292 4717 4806
= 4800 4158
refl 4798
law 4809
subst 4808 7 9 100 4810
subst 4801 4802 4778 4807 4811
addS 6 1
law 4813
subst 4797 4798 4778 4812 4814
intro 4815
gen 4816
mp 4781 4795 4817
gen 4818
mp 12 4776 4819
intro 4820
+ 0 4158
= 4822 4158
imp 3 4823
all 4824
+ 0 0
= 4826 0
ind 3
add0 0
law 4829
mp 4827 4828 4830
+ 0 6
= 4832 1
s 2
s 4748
= 4835 4158
refl 4834
law 4837
subst 4836 2 1 100 4838
addS 0 1
law 4840
subst 4833 4834 4158 4839 4841
intro 4842
gen 4843
mp 4825 4831 4844
mp 4 4821 4845"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (0 + ((n1 * n8) + (n0 * n9)))) = (n3 + (0 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n4 + (n7 + ((n3 * n8) + (n2 * n9)))) = (n5 + (n6 + ((n2 * n8) + (n3 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n4 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n5 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (0 + ((n1 * n8) + (n0 * n9)))) = (n3 + (0 + ((n0 * n8) + (n1 * n9))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, ((n4 + (n7 + ((n3 * n8) + (n2 * n9)))) = (n5 + (n6 + ((n2 * n8) + (n3 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n4 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n5 + (n6 + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
