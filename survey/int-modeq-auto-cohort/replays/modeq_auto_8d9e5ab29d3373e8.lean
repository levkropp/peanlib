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
v n2
v n4
v n3
+ 2 3
v n1
* 4 5
+ 0 1
v n0
* 7 8
+ 6 9
+ 1 10
+ 0 11
* 7 5
* 4 8
+ 13 14
+ 3 15
+ 2 16
= 12 17
bot
imp 18 19
all 20
imp 21 19
imp 22 19
all 23
imp 24 19
all 25
all 26
all 27
all 28"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
v n4
v n3
+ 68 17
* 69 39
+ 67 5
* 71 1
+ 70 72
+ 5 73
+ 67 74
* 71 39
* 69 1
+ 76 77
+ 17 78
+ 68 79
= 75 80
bot
imp 81 82
all 83
imp 84 82
v n5
+ 67 68
* 87 5
+ 86 17
* 89 1
+ 88 90
+ 17 91
+ 86 92
* 89 5
* 87 1
+ 94 95
+ 68 96
+ 67 97
= 93 98
imp 99 82
all 100
imp 101 82
imp 102 82
hyp
spec 103 39 104
* 18 39
+ 68 1
* 107 0
+ 106 108
+ 1 109
+ 68 110
* 107 39
* 18 0
+ 112 113
+ 5 114
+ 17 115
= 111 116
spec 83 0 104
* 71 0
+ 70 119
+ 5 120
+ 67 121
= 122 1
+ 17 68
+ 5 124
+ 1 125
* 69 0
+ 76 127
+ 17 128
+ 68 129
= 1 130
= 130 1
+ 5 68
+ 1 133
+ 17 134
+ 17 67
+ 5 136
+ 68 137
= 138 1
+ 17 133
+ 1 140
+ 68 136
+ 5 142
= 143 8
+ 68 25
+ 17 107
= 145 146
+ 67 8
+ 67 1
+ 5 149
= 148 150
all 151
spec 34 17 104
spec 152 5 153
spec 147 68 154
refl 141
law 156
subst 144 140 125 155 157
+ 68 8
+ 5 107
= 159 160
spec 152 1 153
spec 161 133 162
subst 139 141 126 158 163
= 130 107
= 129 1
+ 1 68
+ 5 167
all 161
spec 34 5 104
spec 169 1 170
spec 32 68 171
= 129 25
= 128 1
+ 167 0
add0 167
law 176
+ 167 113
+ 5 67
+ 179 127
+ 179 1
= 180 181
= 127 1
+ 5 17
* 184 0
mul0 184
law 186
* 1 0
= 127 188
= 107 167
spec 15 17 104
spec 190 5 191
refl 113
law 193
subst 189 18 184 192 194
subst 183 185 0 187 195
refl 178
law 197
subst 182 113 0 196 198
+ 1 127
= 128 200
= 76 1
* 167 39
* 179 39
= 204 1
* 68 39
+ 40 206
* 5 39
* 67 39
+ 208 209
= 210 1
+ 1 206
+ 5 209
= 213 8
spec 41 68 104
refl 212
law 216
subst 214 206 68 215 217
+ 1 209
= 210 219
spec 41 1 104
refl 207
law 222
subst 220 40 1 221 223
subst 211 212 167 218 224
* 179 1
* 67 1
+ 44 227
= 226 228
spec 65 1 104
spec 64 68 230
spec 229 39 231
subst 205 207 167 225 232
= 76 40
+ 1 67
= 149 235
spec 15 68 104
spec 236 1 237
refl 112
law 239
subst 234 107 167 238 240
subst 202 203 167 233 241
refl 114
law 243
subst 201 112 167 242 244
subst 174 178 175 199 245
subst 174 175 167 177 246
refl 115
law 248
subst 173 114 167 247 249
subst 166 168 134 172 250
refl 116
law 252
subst 165 115 134 251 253
subst 132 135 126 164 254
subst 131 116 126 255 253
+ 1 184
+ 68 257
+ 67 125
= 259 1
+ 68 184
+ 1 261
+ 67 124
+ 5 263
= 264 8
= 263 1
+ 5 69
+ 17 87
= 268 25
spec 236 17 237
refl 267
law 271
subst 269 69 124 270 272
+ 67 25
+ 17 149
= 274 275
+ 86 8
+ 86 1
+ 5 278
= 277 279
all 280
spec 34 68 104
spec 281 5 282
spec 276 17 283
subst 266 267 125 273 284
refl 262
law 286
subst 265 261 125 285 287
spec 281 1 282
spec 151 184 289
subst 260 262 126 288 290
= 122 149
= 121 8
= 120 1
+ 184 0
add0 184
law 296
+ 184 108
+ 124 119
+ 124 1
= 299 300
= 119 1
* 167 0
mul0 167
law 304
= 119 188
refl 108
law 307
subst 306 107 167 238 308
subst 302 303 0 305 309
refl 298
law 311
subst 301 108 0 310 312
+ 1 119
= 120 314
= 70 1
* 184 39
* 124 39
= 318 1
* 17 39
+ 208 320
+ 320 206
= 322 1
+ 5 320
+ 17 206
= 325 25
spec 41 17 104
refl 324
law 328
subst 326 320 17 327 329
= 322 212
spec 41 5 104
refl 321
law 333
subst 331 208 5 332 334
subst 323 324 184 330 335
* 124 1
* 68 1
+ 55 338
= 337 339
+ 68 5
* 341 1
+ 338 44
= 342 343
all 344
spec 65 5 104
spec 345 17 346
spec 340 39 347
subst 319 321 184 336 348
= 70 40
refl 106
law 351
subst 350 18 184 192 352
subst 316 317 184 349 353
refl 109
law 355
subst 315 106 184 354 356
subst 294 298 295 313 357
subst 294 295 184 297 358
refl 110
law 360
subst 293 109 184 359 361
refl 111
law 363
subst 292 110 257 362 364
subst 123 258 126 291 365
subst 123 126 116 256 366
mp 117 118 367
intro 368
mp 85 105 369
intro 370
gen 371
gen 372
gen 373
gen 374
intro 375
* 69 5
= 377 1
* 1 18
* 5 69
= 380 1
* 1 17
+ 382 49
* 5 68
* 5 17
+ 384 385
= 386 1
+ 55 49
* 68 5
+ 389 385
+ 389 1
= 390 391
spec 51 1 104
spec 50 5 393
refl 388
law 395
subst 392 49 44 394 396
+ 1 385
= 386 398
spec 50 17 393
refl 383
law 401
subst 399 382 55 400 402
subst 387 388 62 397 403
* 5 107
+ 384 44
= 405 406
spec 59 1 104
spec 58 17 408
spec 407 5 409
subst 381 383 62 404 410
* 1 69
= 77 412
spec 51 18 104
spec 413 1 414
subst 378 379 62 411 415
gen 416
gen 417
gen 418
mp 66 376 419
intro 420
s 1
+ 5 422
* 17 423
* 17 422
+ 54 425
= 424 426
imp 57 427
all 428
+ 1 0
* 5 430
* 5 0
+ 44 432
= 431 433
ind 57
+ 5 0
* 17 436
= 437 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 441 442
* 17 0
= 1 444
mul0 5
law 446
refl 432
law 448
subst 445 432 0 447 449
refl 440
law 451
subst 443 0 432 450 452
= 1 441
add0 44
law 455
subst 454 440 44 456 452
subst 439 440 433 453 457
= 437 55
add0 1
law 460
refl 431
law 462
subst 459 430 1 461 463
subst 438 44 433 458 464
mp 434 435 465
+ 17 6
* 68 467
= 468 1
* 17 9
s 18
* 68 471
= 472 1
+ 53 17
* 68 18
+ 475 68
= 476 1
+ 56 17
* 68 17
+ 479 389
+ 480 68
= 481 1
+ 55 17
+ 54 483
+ 389 68
+ 479 485
+ 479 1
= 486 487
* 68 6
= 1 489
mulS 17 1
law 491
refl 425
law 493
subst 490 425 483 492 494
refl 484
law 496
subst 488 483 425 495 497
+ 480 1
+ 479 391
= 499 500
* 67 68
+ 502 5
+ 503 1
+ 502 8
= 504 505
all 506
spec 23 54 104
spec 507 55 508
spec 501 17 509
subst 482 484 426 498 510
= 476 167
refl 474
law 513
subst 512 53 56 104 514
subst 477 478 426 511 515
mulS 17 8
law 517
subst 473 474 426 516 518
= 468 338
addS 5 1
law 521
refl 424
law 523
subst 520 423 9 522 524
subst 469 470 426 519 525
intro 526
gen 527
mp 429 466 528
gen 529
gen 530
mp 60 421 531
intro 532
* 5 422
* 422 5
= 534 535
imp 50 536
all 537
= 188 36
ind 50
= 432 1
* 0 5
= 1 542
spec 37 1 104
refl 36
law 545
subst 543 36 0 544 546
mul0 1
law 548
subst 541 0 36 547 549
mp 539 540 550
* 17 6
= 552 1
+ 44 5
+ 54 17
= 555 1
+ 49 5
* 6 17
= 1 558
spec 47 1 104
spec 46 5 560
refl 535
law 562
subst 559 535 557 561 563
+ 1 17
= 555 565
refl 554
law 567
subst 566 44 49 104 568
subst 556 557 535 564 569
mulS 5 1
law 571
subst 553 554 535 570 572
intro 573
gen 574
mp 538 551 575
gen 576
mp 52 533 577
intro 578
* 6 422
+ 534 422
= 580 581
imp 46 582
all 583
* 422 0
+ 188 0
= 585 586
ind 46
* 6 0
= 589 1
= 0 1
+ 432 0
= 1 592
add0 188
law 594
refl 586
law 596
subst 593 586 188 595 597
= 1 432
refl 188
law 600
subst 599 188 0 549 601
subst 591 188 586 598 602
mul0 422
law 604
subst 590 0 586 603 605
mp 587 588 606
s 17
* 608 6
= 609 1
+ 43 6
* 608 5
+ 612 608
= 613 1
+ 45 6
+ 54 5
+ 616 608
= 617 1
+ 45 5
s 619
+ 616 17
s 621
= 622 1
+ 554 1
s 624
+ 555 5
s 626
= 627 1
+ 554 422
+ 555 6
+ 1 6
= 630 631
= 1 552
refl 534
law 634
subst 633 534 554 572 635
refl 629
law 637
subst 632 554 534 636 638
= 1 630
addS 554 1
law 641
subst 640 629 625 642 638
subst 628 629 581 639 643
= 622 422
+ 616 1
+ 442 5
= 646 647
+ 479 5
+ 649 1
+ 487 5
= 650 651
all 652
spec 29 44 104
spec 653 1 654
spec 648 5 655
refl 620
law 657
subst 645 619 624 656 658
subst 623 625 581 644 659
addS 45 5
law 661
subst 618 620 581 660 662
+ 1 608
= 613 664
refl 611
law 666
subst 665 43 45 104 667
subst 614 615 581 663 668
mulS 6 1
law 670
subst 610 611 581 669 671
intro 672
gen 673
mp 584 607 674
gen 675
mp 48 579 676
intro 677
= 208 1
+ 188 1
+ 432 5
= 681 1
spec 3 1 104
= 681 13
refl 680
law 685
subst 684 188 0 549 686
subst 682 2 1 683 687
mulS 1 0
law 689
subst 679 680 1 688 690
gen 691
mp 42 678 692
intro 693
* 0 422
= 695 0
imp 37 696
all 697
* 0 0
= 699 0
ind 37
mul0 0
law 702
mp 700 701 703
* 0 6
= 705 1
+ 36 0
+ 542 0
= 708 1
add0 36
law 710
subst 709 36 0 104 711
mulS 0 1
law 713
subst 706 707 0 712 714
intro 715
gen 716
mp 698 704 717
mp 38 694 718
intro 719
+ 68 18
= 721 1
+ 69 5
= 723 1
+ 184 1
= 300 146
+ 341 1
= 727 159
all 728
spec 23 5 104
spec 729 17 730
spec 726 1 731
= 723 13
refl 19
law 734
subst 733 18 184 192 735
subst 724 725 31 732 736
= 1 723
+ 69 1
= 739 145
+ 71 1
= 741 148
all 742
spec 23 17 104
spec 743 5 744
spec 740 1 745
subst 738 19 20 746 735
subst 722 19 31 737 747
gen 748
gen 749
gen 750
mp 35 720 751
intro 752
+ 17 13
+ 341 17
= 1 755
spec 743 1 744
spec 728 5 757
refl 26
law 759
subst 756 26 754 758 760
= 721 107
= 25 565
spec 15 5 104
spec 763 1 764
refl 20
law 766
subst 762 8 13 765 767
subst 722 754 26 761 768
subst 724 20 26 769 746
gen 770
gen 771
gen 772
mp 30 753 773
intro 774
+ 18 422
+ 17 423
= 776 777
imp 21 778
all 779
+ 8 0
+ 5 430
= 781 782
ind 21
+ 18 0
= 785 1
= 18 25
= 1 436
refl 430
law 789
subst 788 430 1 461 790
refl 8
law 792
subst 787 1 430 791 793
add0 8
law 795
subst 786 8 782 794 796
mp 783 784 797
+ 69 6
= 799 1
s 19
s 723
= 802 1
s 20
s 721
= 805 1
+ 17 9
+ 68 471
= 808 107
= 1 467
refl 423
law 811
subst 810 423 9 522 812
refl 807
law 814
subst 809 9 423 813 815
= 1 808
addS 17 8
law 818
subst 817 807 804 819 815
subst 806 807 777 816 820
= 802 422
refl 801
law 823
subst 822 19 20 104 824
subst 803 804 777 821 825
addS 18 1
law 827
subst 800 801 777 826 828
intro 829
gen 830
mp 780 798 831
gen 832
gen 833
mp 24 775 834
intro 835
+ 422 5
= 423 837
imp 14 838
all 839
= 430 2
ind 14
= 436 1
+ 0 5
= 1 844
refl 2
law 846
subst 845 2 1 683 847
subst 843 1 2 848 461
mp 841 842 849
= 467 1
= 471 1
s 13
+ 6 17
= 1 854
spec 11 1 104
spec 10 5 856
refl 837
law 858
subst 855 837 853 857 859
= 471 422
refl 9
law 862
subst 861 8 13 104 863
subst 852 853 837 860 864
subst 851 9 837 865 522
intro 866
gen 867
mp 840 850 868
gen 869
mp 16 836 870
intro 871
+ 6 422
s 423
= 873 874
imp 10 875
all 876
+ 422 0
s 430
= 878 879
ind 10
+ 6 0
= 882 1
= 6 422
refl 422
law 885
subst 884 1 430 791 886
add0 422
law 888
subst 883 422 879 887 889
mp 880 881 890
+ 608 6
= 892 1
s 7
+ 608 5
s 895
= 896 1
s 9
s 471
= 899 422
refl 898
law 901
subst 900 9 423 813 902
= 896 422
refl 894
law 905
subst 904 7 9 104 906
subst 897 898 874 903 907
addS 6 1
law 909
subst 893 894 874 908 910
intro 911
gen 912
mp 877 891 913
gen 914
mp 12 872 915
intro 916
+ 0 422
= 918 422
imp 3 919
all 920
+ 0 0
= 922 0
ind 3
add0 0
law 925
mp 923 924 926
+ 0 6
= 928 1
s 2
s 844
= 931 422
refl 930
law 933
subst 932 2 1 104 934
addS 0 1
law 936
subst 929 930 422 935 937
intro 938
gen 939
mp 921 927 940
mp 4 917 941"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n3 + (((n1 + n2) * n4) + ((n0 + n3) * n5)))) = (n1 + (n2 + (((n0 + n3) * n4) + ((n1 + n2) * n5))))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n3 + (((n1 + n2) * n4) + ((n0 + n3) * n5)))) = (n1 + (n2 + (((n0 + n3) * n4) + ((n1 + n2) * n5))))))))))) :=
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
