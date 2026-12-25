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
v n3
* 26 0
v n2
* 28 11
+ 27 29
* 28 12
* 26 1
+ 31 32
+ 33 8
+ 30 34
* 28 0
* 26 11
+ 36 37
* 26 12
* 28 1
+ 39 40
+ 41 15
+ 38 42
= 35 43
imp 44 19
all 45
imp 46 19
imp 47 19
all 48
imp 49 19
imp 25 50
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
* 6 1
* 5 1
+ 46 1
= 45 47
all 48
all 49
* 1 5
= 46 51
all 52
all 53
* 17 8
* 17 5
* 17 1
+ 56 57
= 55 58
all 59
all 60
all 61
* 18 1
+ 57 46
= 63 64
all 65
all 66
all 67
* 56 1
* 17 46
= 69 70
all 71
all 72
all 73
v n7
v n4
v n8
* 77 5
v n9
* 79 1
+ 78 80
+ 76 81
+ 75 82
v n6
v n5
* 79 5
* 77 1
+ 86 87
+ 85 88
+ 84 89
= 83 90
bot
imp 91 92
all 93
imp 94 92
imp 95 92
all 96
hyp
* 76 77
v n3
* 100 75
+ 99 101
* 100 84
* 76 85
+ 103 104
v n10
* 106 1
+ 86 107
+ 105 108
+ 102 109
* 100 77
* 76 75
+ 111 112
* 76 84
* 100 85
+ 114 115
* 106 5
+ 117 80
+ 116 118
+ 113 119
= 110 120
imp 121 92
all 122
imp 123 92
imp 124 92
all 125
imp 126 92
* 85 79
+ 128 99
* 85 84
+ 112 130
v n11
* 132 1
+ 117 133
+ 131 134
+ 129 135
* 76 79
* 85 77
+ 137 138
* 85 75
+ 140 114
* 132 5
+ 142 107
+ 141 143
+ 139 144
= 136 145
imp 146 92
all 147
imp 148 92
imp 149 92
all 150
imp 151 92
* 100 5
* 76 17
+ 153 154
* 79 155
+ 156 107
+ 105 157
+ 102 158
* 106 155
+ 160 80
+ 116 161
+ 113 162
= 159 163
imp 164 92
all 165
imp 166 92
+ 57 153
spec 150 168 98
* 17 84
+ 101 170
* 17 85
* 100 76
+ 172 173
* 77 168
* 100 1
+ 56 176
* 79 177
+ 175 178
+ 174 179
+ 171 180
* 17 75
+ 182 103
* 17 76
+ 115 184
* 79 168
* 77 177
+ 186 187
+ 185 188
+ 183 189
= 181 190
spec 165 177 98
* 83 100
* 90 17
+ 193 194
* 90 100
* 83 17
+ 196 197
= 195 198
+ 181 198
+ 190 198
= 200 201
* 100 17
* 76 5
+ 203 204
* 106 205
+ 156 206
+ 105 207
+ 102 208
+ 209 1
* 79 205
+ 160 211
+ 116 212
+ 113 213
+ 214 1
= 210 215
= 209 214
imp 216 217
* 85 100
+ 154 219
* 106 220
* 76 100
* 85 17
+ 222 223
* 132 224
+ 221 225
+ 131 226
+ 129 227
+ 228 1
= 229 8
= 228 5
imp 230 231
all 232
spec 40 181 98
spec 233 190 234
spec 218 198 235
mp 202 236 98
intro 237
* 106 17
+ 239 86
+ 84 240
+ 75 241
* 242 76
* 79 17
+ 244 117
+ 85 245
+ 77 246
* 247 100
+ 243 248
+ 209 249
= 250 1
+ 190 195
+ 214 249
= 215 253
* 247 76
* 242 100
+ 255 256
= 1 257
refl 195
law 259
subst 258 195 198 98 260
refl 201
law 262
subst 254 198 195 261 263
* 17 77
* 1 265
* 17 79
* 1 267
* 1 111
* 100 79
* 1 270
* 5 265
* 5 267
* 5 111
* 5 270
+ 103 101
+ 115 276
+ 173 277
+ 182 278
+ 170 279
+ 172 280
+ 184 281
+ 275 282
+ 274 283
+ 273 284
+ 272 285
+ 271 286
+ 269 287
+ 268 288
+ 266 289
+ 214 257
= 1 291
= 291 1
+ 115 103
+ 182 294
+ 184 295
+ 275 296
+ 272 297
+ 269 298
+ 268 299
+ 173 101
+ 170 301
+ 172 302
+ 274 303
+ 273 304
+ 271 305
+ 266 306
+ 300 307
* 100 106
* 5 309
* 5 137
* 17 270
* 76 106
* 17 313
+ 114 112
+ 111 315
+ 115 316
+ 314 317
+ 312 318
+ 311 319
+ 310 320
* 5 313
* 17 309
* 17 137
+ 104 99
+ 101 325
+ 103 326
+ 324 327
+ 323 328
+ 322 329
+ 275 330
+ 321 331
= 332 1
+ 266 288
+ 268 334
+ 275 1
+ 310 336
+ 310 1
+ 275 338
= 337 339
* 76 132
* 17 341
+ 342 8
+ 342 1
+ 5 344
= 343 345
all 346
spec 34 268 98
spec 347 266 348
spec 340 288 349
+ 299 307
+ 268 351
+ 320 331
+ 310 353
= 354 338
= 353 1
+ 266 287
+ 269 357
+ 311 336
+ 311 1
+ 275 360
= 359 361
* 85 106
* 17 363
+ 364 8
+ 364 1
+ 5 366
= 365 367
all 368
spec 34 269 98
spec 369 266 370
spec 362 287 371
+ 298 307
+ 269 373
+ 319 331
+ 311 375
= 376 360
= 375 1
+ 271 285
+ 266 379
+ 272 380
+ 112 99
+ 114 382
+ 104 383
+ 111 384
+ 101 385
+ 103 386
+ 115 387
+ 314 388
+ 324 389
+ 323 390
+ 322 391
+ 275 392
+ 312 393
= 394 1
+ 272 379
+ 266 396
+ 312 392
+ 275 398
= 399 336
+ 322 1
+ 312 401
+ 312 1
+ 322 403
= 402 404
* 100 313
+ 406 8
+ 406 1
+ 5 408
= 407 409
all 410
spec 34 272 98
spec 411 271 412
spec 405 285 413
refl 397
law 415
subst 400 396 287 414 416
+ 312 336
+ 275 403
= 418 419
spec 411 266 412
spec 420 379 421
subst 395 397 357 417 422
+ 297 307
+ 272 424
+ 318 331
+ 312 426
= 427 403
= 426 1
+ 274 282
+ 273 430
+ 271 431
+ 266 432
+ 275 433
+ 324 388
+ 323 435
+ 322 436
+ 275 437
+ 314 438
= 439 1
+ 275 432
+ 266 441
+ 314 437
+ 275 443
= 444 336
= 443 1
+ 275 431
+ 271 447
+ 314 436
+ 322 449
= 450 401
= 449 1
+ 275 430
+ 273 453
+ 314 435
+ 323 455
+ 323 1
= 456 457
+ 324 1
+ 314 459
+ 314 1
+ 324 461
= 460 462
* 85 132
* 100 464
+ 465 8
+ 465 1
+ 5 467
= 466 468
all 469
spec 34 275 98
spec 470 274 471
spec 463 282 472
refl 454
law 474
subst 458 453 284 473 475
+ 314 457
+ 323 461
= 477 478
spec 470 273 471
spec 479 430 480
subst 452 454 285 476 481
refl 448
law 483
subst 451 447 285 482 484
+ 314 401
+ 322 461
= 486 487
spec 470 271 471
spec 488 431 489
subst 446 448 379 485 490
refl 442
law 492
subst 445 441 379 491 493
+ 314 336
+ 275 461
= 495 496
spec 470 266 471
spec 497 432 498
subst 440 442 380 494 499
+ 296 307
+ 275 501
+ 317 331
+ 314 503
= 504 461
= 503 1
+ 274 281
+ 273 507
+ 271 508
+ 266 509
+ 184 510
+ 324 387
+ 323 512
+ 322 513
+ 275 514
+ 115 515
= 516 1
+ 184 509
+ 266 518
+ 115 514
+ 275 520
= 521 336
= 520 1
+ 184 508
+ 271 524
+ 115 513
+ 322 526
= 527 401
= 526 1
+ 184 507
+ 273 530
+ 115 512
+ 323 532
= 533 457
+ 115 459
+ 115 1
+ 324 536
= 535 537
+ 114 8
+ 114 1
+ 5 540
= 539 541
all 542
spec 34 184 98
spec 543 274 544
spec 538 281 545
refl 531
law 547
subst 534 530 430 546 548
+ 115 457
+ 323 536
= 550 551
spec 543 273 544
spec 552 507 553
subst 529 531 431 549 554
refl 525
law 556
subst 528 524 431 555 557
+ 115 401
+ 322 536
= 559 560
spec 543 271 544
spec 561 508 562
subst 523 525 432 558 563
refl 519
law 565
subst 522 518 432 564 566
+ 115 336
+ 275 536
= 568 569
spec 543 266 544
spec 570 509 571
subst 517 519 433 567 572
+ 295 307
+ 184 574
+ 316 331
+ 115 576
= 577 536
= 576 1
+ 170 278
+ 172 580
+ 274 581
+ 273 582
+ 271 583
+ 266 584
+ 182 585
+ 101 384
+ 103 587
+ 324 588
+ 323 589
+ 322 590
+ 275 591
+ 111 592
= 593 1
+ 182 584
+ 266 595
+ 111 591
+ 275 597
= 598 336
= 597 1
+ 182 583
+ 271 601
+ 111 590
+ 322 603
= 604 401
= 603 1
+ 182 582
+ 273 607
+ 111 589
+ 323 609
= 610 457
= 609 1
+ 182 581
+ 274 613
+ 111 588
+ 324 615
= 616 459
= 615 1
+ 182 580
+ 172 619
+ 111 587
+ 103 621
+ 103 1
= 622 623
+ 101 1
+ 111 625
+ 111 1
+ 101 627
= 626 628
+ 137 8
+ 137 1
+ 5 631
= 630 632
all 633
spec 34 182 98
spec 634 170 635
spec 629 278 636
refl 620
law 638
subst 624 619 280 637 639
+ 111 623
+ 103 627
= 641 642
spec 634 172 635
spec 643 580 644
subst 618 620 281 640 645
refl 614
law 647
subst 617 613 281 646 648
+ 111 459
+ 324 627
= 650 651
spec 634 274 635
spec 652 581 653
subst 612 614 507 649 654
refl 608
law 656
subst 611 607 507 655 657
+ 111 457
+ 323 627
= 659 660
spec 634 273 635
spec 661 582 662
subst 606 608 508 658 663
refl 602
law 665
subst 605 601 508 664 666
+ 111 401
+ 322 627
= 668 669
spec 634 271 635
spec 670 583 671
subst 600 602 509 667 672
refl 596
law 674
subst 599 595 509 673 675
+ 111 336
+ 275 627
= 677 678
spec 634 266 635
spec 679 584 680
subst 594 596 510 676 681
+ 294 307
+ 182 683
+ 315 331
+ 111 685
= 686 627
= 685 1
+ 173 276
+ 170 689
+ 172 690
+ 274 691
+ 273 692
+ 271 693
+ 266 694
+ 115 695
+ 104 382
+ 101 697
+ 103 698
+ 324 699
+ 323 700
+ 322 701
+ 275 702
+ 114 703
= 704 1
+ 115 694
+ 266 706
+ 114 702
+ 275 708
= 709 336
= 708 1
+ 115 693
+ 271 712
+ 114 701
+ 322 714
= 715 401
= 714 1
+ 115 692
+ 273 718
+ 114 700
+ 323 720
= 721 457
= 720 1
+ 115 691
+ 274 724
+ 114 699
+ 324 726
= 727 459
= 726 1
+ 115 690
+ 172 730
+ 114 698
+ 103 732
= 733 623
= 732 1
+ 115 689
+ 170 736
+ 114 697
+ 101 738
= 739 625
+ 104 1
+ 114 741
+ 104 540
= 742 743
+ 140 8
+ 140 1
+ 5 746
= 745 747
all 748
spec 34 115 98
spec 749 173 750
spec 744 276 751
refl 737
law 753
subst 740 736 278 752 754
+ 114 625
+ 101 540
= 756 757
spec 749 170 750
spec 758 689 759
subst 735 737 580 755 760
refl 731
law 762
subst 734 730 580 761 763
+ 114 623
+ 103 540
= 765 766
spec 749 172 750
spec 767 690 768
subst 729 731 581 764 769
refl 725
law 771
subst 728 724 581 770 772
+ 114 459
+ 324 540
= 774 775
spec 749 274 750
spec 776 691 777
subst 723 725 582 773 778
refl 719
law 780
subst 722 718 582 779 781
+ 114 457
+ 323 540
= 783 784
spec 749 273 750
spec 785 692 786
subst 717 719 583 782 787
refl 713
law 789
subst 716 712 583 788 790
+ 114 401
+ 322 540
= 792 793
spec 749 271 750
spec 794 693 795
subst 711 713 584 791 796
refl 707
law 798
subst 710 706 584 797 799
+ 114 336
+ 275 540
= 801 802
spec 749 266 750
spec 803 694 804
subst 705 707 585 800 805
+ 103 307
+ 115 807
+ 112 331
+ 114 809
= 810 540
= 809 1
+ 103 306
+ 266 813
+ 112 330
+ 275 815
= 816 336
= 815 1
+ 103 305
+ 271 819
+ 112 329
+ 322 821
= 822 401
= 821 1
+ 103 304
+ 273 825
+ 112 328
+ 323 827
= 828 457
= 827 1
+ 103 303
+ 274 831
+ 112 327
+ 324 833
= 834 459
= 833 1
+ 103 302
+ 172 837
+ 112 326
+ 103 839
= 840 623
= 839 1
+ 103 301
+ 170 843
+ 112 325
+ 101 845
= 846 625
+ 112 741
+ 112 1
+ 104 849
= 848 850
+ 138 8
+ 138 1
+ 5 853
= 852 854
all 855
spec 34 103 98
spec 856 173 857
spec 851 101 858
refl 844
law 860
subst 847 843 689 859 861
+ 112 625
+ 101 849
= 863 864
spec 856 170 857
spec 865 301 866
subst 842 844 690 862 867
refl 838
law 869
subst 841 837 690 868 870
+ 112 623
+ 103 849
= 872 873
spec 856 172 857
spec 874 302 875
subst 836 838 691 871 876
refl 832
law 878
subst 835 831 691 877 879
+ 112 459
+ 324 849
= 881 882
spec 856 274 857
spec 883 303 884
subst 830 832 692 880 885
refl 826
law 887
subst 829 825 692 886 888
+ 112 457
+ 323 849
= 890 891
spec 856 273 857
spec 892 304 893
subst 824 826 693 889 894
refl 820
law 896
subst 823 819 693 895 897
+ 112 401
+ 322 849
= 899 900
spec 856 271 857
spec 901 305 902
subst 818 820 694 898 903
refl 814
law 905
subst 817 813 694 904 906
+ 112 336
+ 275 849
= 908 909
spec 856 266 857
spec 910 306 911
subst 812 814 695 907 912
refl 808
law 914
subst 811 807 695 913 915
+ 315 1
+ 114 849
= 917 918
+ 140 5
+ 920 1
= 921 745
all 922
spec 23 115 98
spec 923 103 924
spec 919 307 925
subst 688 808 696 916 926
subst 688 696 585 806 927
refl 684
law 929
subst 687 683 585 928 930
+ 316 1
+ 111 917
= 932 933
+ 137 5
+ 935 1
= 936 630
all 937
spec 23 182 98
spec 938 294 939
spec 934 307 940
subst 579 684 586 931 941
subst 579 586 510 682 942
refl 575
law 944
subst 578 574 510 943 945
+ 317 1
+ 115 932
= 947 948
+ 114 5
+ 950 1
= 951 539
all 952
spec 23 184 98
spec 953 295 954
spec 949 307 955
subst 506 575 511 946 956
subst 506 511 433 573 957
refl 502
law 959
subst 505 501 433 958 960
+ 318 1
+ 314 947
= 962 963
+ 465 5
+ 965 1
= 966 466
all 967
spec 23 275 98
spec 968 296 969
spec 964 307 970
subst 429 502 434 961 971
subst 429 434 380 500 972
refl 425
law 974
subst 428 424 380 973 975
+ 319 1
+ 312 962
= 977 978
+ 406 5
+ 980 1
= 981 407
all 982
spec 23 272 98
spec 983 297 984
spec 979 307 985
subst 378 425 381 976 986
subst 378 381 357 423 987
refl 374
law 989
subst 377 373 357 988 990
+ 320 1
+ 311 977
= 992 993
+ 364 5
+ 995 1
= 996 365
all 997
spec 23 269 98
spec 998 298 999
spec 994 307 1000
subst 356 374 358 991 1001
subst 356 358 334 372 1002
refl 352
law 1004
subst 355 351 334 1003 1005
+ 321 1
+ 310 992
= 1007 1008
+ 342 5
+ 1010 1
= 1011 343
all 1012
spec 23 268 98
spec 1013 299 1014
spec 1009 307 1015
subst 333 352 335 1006 1016
subst 333 335 290 350 1017
+ 300 195
+ 321 257
= 1020 1007
= 257 1
+ 274 301
+ 271 1023
+ 172 170
+ 273 1025
+ 266 1026
+ 1024 1027
+ 324 325
+ 322 1029
+ 323 276
+ 275 1031
+ 1030 1032
= 1033 1
+ 266 305
+ 271 1035
+ 322 336
+ 275 401
= 1037 1038
* 17 464
+ 1040 8
+ 1040 1
+ 5 1042
= 1041 1043
all 1044
spec 34 271 98
spec 1045 266 1046
spec 1039 305 1047
+ 1023 1027
+ 271 1049
+ 1029 1032
+ 322 1051
= 1052 401
= 1051 1
+ 273 303
+ 266 1055
+ 274 1056
+ 323 327
+ 275 1058
+ 324 1059
= 1060 1
+ 274 1055
+ 266 1062
+ 324 1058
+ 275 1064
= 1065 336
+ 324 457
+ 323 459
= 1067 1068
* 100 363
+ 1070 8
+ 1070 1
+ 5 1072
= 1071 1073
all 1074
spec 34 274 98
spec 1075 273 1076
spec 1069 303 1077
refl 1063
law 1079
subst 1066 1062 305 1078 1080
+ 324 336
+ 275 459
= 1082 1083
spec 1075 266 1076
spec 1084 1055 1085
subst 1061 1063 1035 1081 1086
+ 301 1027
+ 274 1088
+ 325 1032
+ 324 1090
= 1091 459
= 1090 1
+ 170 101
+ 172 1094
+ 273 1095
+ 266 1096
+ 173 1097
+ 101 99
+ 103 1099
+ 323 1100
+ 275 1101
+ 104 1102
= 1103 1
+ 173 1096
+ 266 1105
+ 104 1101
+ 275 1107
= 1108 336
= 1107 1
+ 173 1095
+ 273 1111
+ 104 1100
+ 323 1113
= 1114 457
= 1113 1
+ 173 1094
+ 172 1117
+ 104 1099
+ 103 1119
= 1120 623
+ 104 625
+ 101 741
= 1122 1123
+ 130 8
+ 130 1
+ 5 1126
= 1125 1127
all 1128
spec 34 173 98
spec 1129 170 1130
spec 1124 101 1131
refl 1118
law 1133
subst 1121 1117 302 1132 1134
+ 104 623
+ 103 741
= 1136 1137
spec 1129 172 1130
spec 1138 1094 1139
subst 1116 1118 303 1135 1140
refl 1112
law 1142
subst 1115 1111 303 1141 1143
+ 104 457
+ 323 741
= 1145 1146
spec 1129 273 1130
spec 1147 1095 1148
subst 1110 1112 1055 1144 1149
refl 1106
law 1151
subst 1109 1105 1055 1150 1152
+ 104 336
+ 275 741
= 1154 1155
spec 1129 266 1130
spec 1156 1096 1157
subst 1104 1106 1056 1153 1158
+ 101 1027
+ 173 1160
+ 99 1032
+ 104 1162
= 1163 741
= 1162 1
+ 101 1026
+ 266 1166
+ 99 1031
+ 275 1168
= 1169 336
= 1168 1
+ 101 1025
+ 273 1172
+ 99 276
+ 323 1174
= 1175 457
= 1174 1
+ 172 171
+ 103 102
= 1179 623
+ 99 1
+ 1 99
= 1181 1182
spec 15 101 98
spec 1183 170 1184
refl 1178
law 1186
subst 1180 171 1094 1185 1187
+ 99 623
+ 103 1181
= 1189 1190
+ 128 8
+ 128 1
+ 5 1193
= 1192 1194
all 1195
spec 34 101 98
spec 1196 172 1197
spec 1191 170 1198
subst 1177 1178 1095 1188 1199
refl 1173
law 1201
subst 1176 1172 1095 1200 1202
+ 99 457
+ 323 1181
= 1204 1205
spec 1196 273 1197
spec 1206 1025 1207
subst 1171 1173 1096 1203 1208
refl 1167
law 1210
subst 1170 1166 1096 1209 1211
+ 99 336
+ 275 1181
= 1213 1214
spec 1196 266 1197
spec 1215 1026 1216
subst 1165 1167 1097 1212 1217
refl 1161
law 1219
subst 1164 1160 1097 1218 1220
+ 325 1
+ 104 1181
= 1222 1223
+ 130 5
+ 1225 1
= 1226 1125
all 1227
spec 23 173 98
spec 1228 101 1229
spec 1224 1027 1230
subst 1093 1161 1098 1221 1231
subst 1093 1098 1056 1159 1232
refl 1089
law 1234
subst 1092 1088 1056 1233 1235
+ 1029 1
+ 324 1222
= 1237 1238
+ 1070 5
+ 1240 1
= 1241 1071
all 1242
spec 23 274 98
spec 1243 301 1244
spec 1239 1027 1245
subst 1054 1089 1057 1236 1246
subst 1054 1057 1035 1087 1247
refl 1050
law 1249
subst 1053 1049 1035 1248 1250
+ 1030 1
+ 322 1237
= 1252 1253
+ 1040 5
+ 1255 1
= 1256 1041
all 1257
spec 23 271 98
spec 1258 1023 1259
spec 1254 1027 1260
subst 1034 1050 1036 1251 1261
subst 1034 1036 307 1048 1262
+ 1024 194
+ 1030 256
= 1265 1252
= 256 1
* 1 77
* 5 79
+ 85 84
+ 1269 1270
+ 1268 1271
* 1272 17
* 17 106
+ 84 75
+ 1274 1275
+ 1269 1276
* 1277 100
= 1278 1
* 1268 17
* 1271 17
+ 1280 1281
* 1269 100
* 1276 100
+ 1283 1284
= 1285 1
+ 266 1281
+ 275 1284
= 1288 336
= 1284 1
* 1269 17
* 1270 17
+ 1291 1292
* 1274 100
* 1275 100
+ 1294 1295
= 1296 1
+ 273 1292
+ 323 1295
= 1299 457
= 1295 1
* 84 17
+ 223 1302
* 84 100
* 75 100
+ 1304 1305
= 1306 1
+ 172 1302
+ 103 1305
= 1309 623
* 75 1
* 1 75
= 1311 1312
spec 53 84 98
spec 1313 17 1314
refl 1308
law 1316
subst 1310 1302 170 1315 1317
+ 1 1305
= 1306 1319
* 84 1
* 1 84
= 1321 1322
spec 53 85 98
spec 1323 17 1324
refl 1303
law 1326
subst 1320 223 172 1325 1327
subst 1307 1308 1025 1318 1328
* 1275 1
+ 1321 1311
= 1330 1331
+ 75 5
* 1333 1
+ 1311 46
= 1334 1335
all 1336
spec 67 85 98
spec 1337 84 1338
spec 1332 17 1339
subst 1301 1303 1025 1329 1340
refl 1298
law 1342
subst 1300 1292 1025 1341 1343
+ 1 1295
= 1296 1345
= 1294 1
* 5 244
* 106 100
* 17 1349
= 1350 57
* 1 106
= 107 1352
spec 53 79 98
spec 1353 17 1354
refl 1348
law 1356
subst 1351 244 267 1355 1357
* 1274 1
* 17 107
= 1359 1360
* 153 1
* 100 46
= 1362 1363
all 1364
spec 73 5 98
spec 1365 79 1366
spec 1361 17 1367
subst 1347 1348 273 1358 1368
refl 1293
law 1370
subst 1346 1291 273 1369 1371
subst 1297 1298 1026 1344 1372
* 1276 1
+ 1359 1330
= 1374 1375
* 100 132
+ 1377 5
* 1378 1
* 1377 1
+ 1380 46
= 1379 1381
all 1382
spec 67 1269 98
spec 1383 1270 1384
spec 1376 17 1385
subst 1290 1293 1026 1373 1386
refl 1287
law 1388
subst 1289 1281 1026 1387 1389
+ 1 1284
= 1285 1391
= 1283 1
* 77 17
* 1 1394
* 79 100
* 5 1396
= 1397 46
* 1 79
= 80 1399
spec 53 77 98
spec 1400 17 1401
refl 1395
law 1403
subst 1398 1394 265 1402 1404
* 1269 1
* 5 80
= 1406 1407
spec 73 1 98
spec 72 77 1409
spec 1408 17 1410
subst 1393 1395 266 1405 1411
refl 1282
law 1413
subst 1392 1280 266 1412 1414
subst 1286 1287 1027 1390 1415
* 1277 1
+ 1406 1374
= 1417 1418
+ 1274 5
* 1420 1
+ 1359 46
= 1421 1422
all 1423
spec 67 1268 98
spec 1424 1271 1425
spec 1419 17 1426
subst 1279 1282 1027 1416 1427
* 1 100
= 256 1429
= 242 1
+ 1269 85
+ 1268 1432
+ 84 1433
+ 1274 84
+ 1269 1435
+ 75 1436
= 1437 1
+ 84 1432
+ 1268 1439
+ 75 1435
+ 1269 1441
+ 1269 1
= 1442 1443
= 1441 1
+ 84 85
+ 1269 1446
+ 75 84
+ 1274 1448
+ 1274 1
= 1449 1450
+ 75 1
+ 1 75
= 1452 1453
spec 15 84 98
spec 1454 85 1455
refl 1447
law 1457
subst 1451 1446 1270 1456 1458
+ 75 1450
+ 1274 1452
= 1460 1461
+ 77 8
+ 77 1
+ 5 1464
= 1463 1465
all 1466
spec 34 84 98
spec 1467 1269 1468
spec 1462 85 1469
subst 1445 1447 1271 1459 1470
refl 1440
law 1472
subst 1444 1439 1271 1471 1473
+ 75 1443
+ 1269 1452
= 1475 1476
spec 1467 1268 1468
spec 1477 1432 1478
subst 1438 1440 1272 1474 1479
= 242 1452
= 241 1
+ 1268 1269
+ 85 1483
+ 1269 1274
+ 84 1485
= 1486 1
+ 85 1269
+ 1268 1488
+ 84 1274
+ 1269 1490
= 1491 1443
+ 84 1
+ 1 84
= 1493 1494
spec 15 85 98
spec 1495 1269 1496
refl 1489
law 1498
subst 1492 1488 1432 1497 1499
+ 84 1443
+ 1269 1493
= 1501 1502
+ 75 8
+ 5 1452
= 1504 1505
all 1506
spec 34 85 98
spec 1507 1268 1508
spec 1503 1269 1509
subst 1487 1489 1433 1500 1510
= 241 1493
= 240 1
+ 1269 1268
+ 1 1274
= 1450 1515
spec 15 1269 98
spec 1516 1268 1517
+ 1269 87
+ 1274 86
= 1520 1450
spec 1400 1 1401
refl 1519
law 1523
subst 1521 87 1268 1522 1524
+ 1 86
= 240 1526
spec 1353 5 1354
refl 88
law 1529
subst 1527 86 1269 1528 1530
subst 1513 1519 1514 1525 1531
subst 1513 1514 1483 1518 1532
refl 89
law 1534
subst 1512 88 1483 1533 1535
subst 1482 1484 1433 1511 1536
refl 90
law 1538
subst 1481 89 1433 1537 1539
subst 1431 1434 1272 1480 1540
refl 194
law 1542
subst 1430 90 1272 1541 1543
subst 1267 1273 1027 1428 1544
refl 1264
law 1546
subst 1266 194 1027 1545 1547
+ 1 256
= 257 1549
= 255 1
* 5 77
+ 76 75
+ 1552 1553
+ 1399 1554
* 1555 100
* 5 106
+ 85 77
+ 267 1558
+ 1557 1559
* 1560 76
= 1561 1
* 1399 100
* 1554 100
+ 1563 1564
* 1557 76
* 1559 76
+ 1566 1567
= 1568 1
+ 271 1564
+ 322 1567
= 1571 401
= 1567 1
* 1552 100
* 1553 100
+ 1574 1575
* 267 76
* 1558 76
+ 1577 1578
= 1579 1
+ 274 1575
+ 324 1578
= 1582 459
= 1578 1
+ 222 1305
* 85 76
* 77 76
+ 1586 1587
= 1588 1
+ 173 1305
+ 104 1587
= 1591 741
= 87 1268
spec 53 75 98
spec 1593 100 1594
refl 1590
law 1596
subst 1592 1305 101 1595 1597
+ 1 1587
= 1588 1599
* 85 1
* 1 85
= 1601 1602
spec 53 76 98
spec 1603 100 1604
refl 1585
law 1606
subst 1600 222 173 1605 1607
subst 1589 1590 301 1598 1608
* 1558 1
+ 1601 87
= 1610 1611
+ 84 5
* 1613 1
+ 1321 46
= 1614 1615
all 1616
spec 67 76 98
spec 1617 75 1618
spec 1612 100 1619
subst 1584 1585 301 1609 1620
refl 1581
law 1622
subst 1583 1575 301 1621 1623
+ 1 1578
= 1579 1625
= 1577 1
* 77 100
* 5 1628
* 79 76
* 17 1630
= 1631 57
spec 1400 100 1401
refl 1629
law 1634
subst 1632 1628 111 1633 1635
* 267 1
* 17 80
= 1637 1638
spec 1365 77 1366
spec 1639 100 1640
subst 1627 1629 274 1636 1641
refl 1576
law 1643
subst 1626 1574 274 1642 1644
subst 1580 1581 1023 1624 1645
* 1559 1
+ 1637 1610
= 1647 1648
+ 309 5
* 1650 1
* 309 1
+ 1652 46
= 1651 1653
all 1654
spec 67 1552 98
spec 1655 1553 1656
spec 1649 100 1657
subst 1573 1576 1023 1646 1658
refl 1570
law 1660
subst 1572 1564 1023 1659 1661
+ 1 1567
= 1568 1663
= 1566 1
* 1 1396
* 106 76
* 5 1667
= 1668 46
spec 1353 100 1354
refl 1666
law 1671
subst 1669 1396 270 1670 1672
* 1557 1
* 5 107
= 1674 1675
spec 72 79 1409
spec 1676 100 1677
subst 1665 1666 271 1673 1678
refl 1565
law 1680
subst 1664 1563 271 1679 1681
subst 1569 1570 1024 1662 1682
* 1560 1
+ 1674 1647
= 1684 1685
* 17 132
+ 1687 5
* 1688 1
* 1687 1
+ 1690 46
= 1689 1691
all 1692
spec 67 1399 98
spec 1693 1554 1694
spec 1686 100 1695
subst 1562 1565 1024 1683 1696
* 1 76
= 255 1698
= 247 1
+ 1552 76
+ 1399 1701
+ 75 1702
+ 267 85
+ 1557 1704
+ 77 1705
= 1706 1
+ 75 1701
+ 1399 1708
+ 77 1704
+ 1557 1710
+ 1557 1
= 1711 1712
= 1710 1
+ 75 76
+ 1552 1715
+ 77 85
+ 267 1717
+ 267 1
= 1718 1719
+ 1 77
= 1464 1721
spec 15 75 98
spec 1722 76 1723
refl 1716
law 1725
subst 1720 1715 1553 1724 1726
+ 77 1719
+ 267 1464
= 1728 1729
+ 79 8
+ 79 1
+ 5 1732
= 1731 1733
all 1734
spec 34 75 98
spec 1735 1552 1736
spec 1730 76 1737
subst 1714 1716 1554 1727 1738
refl 1709
law 1740
subst 1713 1708 1554 1739 1741
+ 77 1712
+ 1557 1464
= 1743 1744
spec 1735 1399 1736
spec 1745 1701 1746
subst 1707 1709 1555 1742 1747
= 247 1464
= 246 1
+ 1399 1552
+ 76 1751
+ 1557 267
+ 85 1753
= 1754 1
+ 76 1552
+ 1399 1756
+ 85 267
+ 1557 1758
= 1759 1712
+ 85 1
+ 1 85
= 1761 1762
spec 15 76 98
spec 1763 1552 1764
refl 1757
law 1766
subst 1760 1756 1701 1765 1767
+ 85 1712
+ 1557 1761
= 1769 1770
+ 84 8
+ 5 1493
= 1772 1773
all 1774
spec 34 76 98
spec 1775 1399 1776
spec 1771 1552 1777
subst 1755 1757 1702 1768 1778
= 246 1761
= 245 1
+ 1552 1399
+ 1 267
= 1719 1783
spec 15 1552 98
spec 1784 1399 1785
+ 1552 80
+ 267 117
= 1788 1719
spec 1353 1 1354
refl 1787
law 1791
subst 1789 80 1399 1790 1792
+ 1 117
= 245 1794
spec 1400 5 1401
refl 81
law 1797
subst 1795 78 1552 1796 1798
subst 1781 1787 1782 1793 1799
subst 1781 1782 1751 1786 1800
refl 82
law 1802
subst 1780 81 1751 1801 1803
subst 1750 1752 1702 1779 1804
refl 83
law 1806
subst 1749 82 1702 1805 1807
subst 1700 1703 1555 1748 1808
refl 193
law 1810
subst 1699 83 1555 1809 1811
subst 1551 1556 1024 1697 1812
subst 1550 193 1024 1813 260
subst 1022 1264 1028 1548 1814
subst 1022 1028 307 1263 1815
refl 1019
law 1817
subst 1021 195 307 1816 1818
+ 1 257
= 291 1820
= 214 1
+ 184 115
+ 275 1823
+ 272 1824
+ 269 1825
+ 268 1826
+ 183 1827
+ 115 114
+ 314 1829
+ 312 1830
+ 311 1831
+ 310 1832
+ 113 1833
= 1834 1
+ 184 294
+ 275 1836
+ 272 1837
+ 269 1838
+ 268 1839
+ 182 1840
+ 115 315
+ 314 1842
+ 312 1843
+ 311 1844
+ 310 1845
+ 111 1846
= 1847 1
+ 182 1839
+ 268 1849
+ 111 1845
+ 310 1851
= 1852 338
= 1851 1
+ 182 1838
+ 269 1855
+ 111 1844
+ 311 1857
= 1858 360
= 1857 1
+ 182 1837
+ 272 1861
+ 111 1843
+ 312 1863
= 1864 403
= 1863 1
+ 182 1836
+ 275 1867
+ 111 1842
+ 314 1869
= 1870 461
+ 111 536
+ 115 627
= 1872 1873
spec 634 184 635
spec 1874 294 1875
refl 1868
law 1877
subst 1871 1867 296 1876 1878
+ 111 461
+ 314 627
= 1880 1881
spec 634 275 635
spec 1882 1836 1883
subst 1866 1868 297 1879 1884
refl 1862
law 1886
subst 1865 1861 297 1885 1887
+ 111 403
+ 312 627
= 1889 1890
spec 634 272 635
spec 1891 1837 1892
subst 1860 1862 298 1888 1893
refl 1856
law 1895
subst 1859 1855 298 1894 1896
+ 111 360
+ 311 627
= 1898 1899
spec 634 269 635
spec 1900 1838 1901
subst 1854 1856 299 1897 1902
refl 1850
law 1904
subst 1853 1849 299 1903 1905
+ 111 338
+ 310 627
= 1907 1908
spec 634 268 635
spec 1909 1839 1910
subst 1848 1850 300 1906 1911
+ 103 1827
+ 182 1913
+ 112 1833
+ 111 1915
= 1916 627
= 1915 1
+ 103 1826
+ 268 1919
+ 112 1832
+ 310 1921
= 1922 338
= 1921 1
+ 103 1825
+ 269 1925
+ 112 1831
+ 311 1927
= 1928 360
= 1927 1
+ 103 1824
+ 272 1931
+ 112 1830
+ 312 1933
= 1934 403
= 1933 1
+ 103 1823
+ 275 1937
+ 112 1829
+ 314 1939
= 1940 461
= 1939 1
+ 103 115
+ 184 1943
+ 112 114
+ 115 1945
= 1946 536
+ 1 112
= 849 1948
spec 15 103 98
spec 1949 115 1950
refl 1944
law 1952
subst 1947 1943 294 1951 1953
+ 112 536
+ 115 849
= 1955 1956
spec 856 184 857
spec 1957 115 1958
subst 1942 1944 1836 1954 1959
refl 1938
law 1961
subst 1941 1937 1836 1960 1962
+ 112 461
+ 314 849
= 1964 1965
spec 856 275 857
spec 1966 1823 1967
subst 1936 1938 1837 1963 1968
refl 1932
law 1970
subst 1935 1931 1837 1969 1971
+ 112 403
+ 312 849
= 1973 1974
spec 856 272 857
spec 1975 1824 1976
subst 1930 1932 1838 1972 1977
refl 1926
law 1979
subst 1929 1925 1838 1978 1980
+ 112 360
+ 311 849
= 1982 1983
spec 856 269 857
spec 1984 1825 1985
subst 1924 1926 1839 1981 1986
refl 1920
law 1988
subst 1923 1919 1839 1987 1989
+ 112 338
+ 310 849
= 1991 1992
spec 856 268 857
spec 1993 1826 1994
subst 1918 1920 1840 1990 1995
refl 1914
law 1997
subst 1917 1913 1840 1996 1998
+ 113 1
+ 111 849
= 2000 2001
spec 938 103 939
spec 2002 1827 2003
subst 1835 1914 1841 1999 2004
subst 1835 1841 300 1912 2005
= 214 2000
= 213 1
+ 272 275
+ 269 2009
+ 268 2010
+ 1823 2011
+ 312 314
+ 311 2013
+ 310 2014
+ 1829 2015
= 2016 1
+ 275 115
+ 272 2018
+ 269 2019
+ 268 2020
+ 184 2021
+ 314 114
+ 312 2023
+ 311 2024
+ 310 2025
+ 115 2026
= 2027 1
+ 184 2020
+ 268 2029
+ 115 2025
+ 310 2031
= 2032 338
= 2031 1
+ 184 2019
+ 269 2035
+ 115 2024
+ 311 2037
= 2038 360
= 2037 1
+ 184 2018
+ 272 2041
+ 115 2023
+ 312 2043
= 2044 403
+ 115 461
+ 314 536
= 2046 2047
spec 543 275 544
spec 2048 115 2049
refl 2042
law 2051
subst 2045 2041 1824 2050 2052
+ 115 403
+ 312 536
= 2054 2055
spec 543 272 544
spec 2056 2018 2057
subst 2040 2042 1825 2053 2058
refl 2036
law 2060
subst 2039 2035 1825 2059 2061
+ 115 360
+ 311 536
= 2063 2064
spec 543 269 544
spec 2065 2019 2066
subst 2034 2036 1826 2062 2067
refl 2030
law 2069
subst 2033 2029 1826 2068 2070
+ 115 338
+ 310 536
= 2072 2073
spec 543 268 544
spec 2074 2020 2075
subst 2028 2030 1827 2071 2076
+ 115 2011
+ 184 2078
+ 114 2015
+ 115 2080
= 2081 536
= 2080 1
+ 115 2010
+ 268 2084
+ 114 2014
+ 310 2086
= 2087 338
= 2086 1
+ 115 2009
+ 269 2090
+ 114 2013
+ 311 2092
= 2093 360
= 2092 1
+ 115 275
+ 272 2096
+ 114 314
+ 312 2098
= 2099 403
+ 1 114
= 540 2101
spec 15 115 98
spec 2102 275 2103
refl 2097
law 2105
subst 2100 2096 2018 2104 2106
+ 114 403
+ 312 540
= 2108 2109
spec 749 272 750
spec 2110 275 2111
subst 2095 2097 2019 2107 2112
refl 2091
law 2114
subst 2094 2090 2019 2113 2115
+ 114 360
+ 311 540
= 2117 2118
spec 749 269 750
spec 2119 2009 2120
subst 2089 2091 2020 2116 2121
refl 2085
law 2123
subst 2088 2084 2020 2122 2124
+ 114 338
+ 310 540
= 2126 2127
spec 749 268 750
spec 2128 2010 2129
subst 2083 2085 2021 2125 2130
refl 2079
law 2132
subst 2082 2078 2021 2131 2133
+ 1829 1
+ 115 540
= 2135 2136
spec 953 115 954
spec 2137 2011 2138
subst 2017 2079 2022 2134 2139
subst 2017 2022 1827 2077 2140
+ 1823 188
+ 1829 212
= 2143 2135
= 212 1
+ 268 275
+ 269 272
+ 2146 2147
+ 310 314
+ 311 312
+ 2149 2150
= 2151 1
+ 275 2147
+ 268 2153
+ 314 2150
+ 310 2155
= 2156 338
= 2155 1
+ 275 272
+ 269 2159
+ 314 312
+ 311 2161
= 2162 360
+ 1 314
= 461 2164
spec 15 275 98
spec 2165 272 2166
refl 2160
law 2168
subst 2163 2159 2009 2167 2169
+ 314 360
+ 311 461
= 2171 2172
spec 470 269 471
spec 2173 272 2174
subst 2158 2160 2010 2170 2175
refl 2154
law 2177
subst 2157 2153 2010 2176 2178
+ 2149 1
+ 310 461
= 2180 2181
spec 1013 275 1014
spec 2182 2147 2183
subst 2152 2154 2011 2179 2184
+ 2146 187
+ 2149 211
= 2187 2180
= 211 1
* 5 17
+ 1429 2190
* 77 2191
* 5 76
* 17 100
+ 2193 2194
* 79 2195
= 2196 1
* 77 1429
* 77 2190
+ 2198 2199
* 79 2193
* 79 2194
+ 2201 2202
= 2203 1
+ 269 2199
+ 311 2202
= 2206 360
= 2202 1
* 5 1394
* 17 1396
= 2210 57
refl 2209
law 2212
subst 2211 1394 265 1402 2213
* 1552 17
spec 1639 17 1640
* 78 17
* 244 100
= 2218 1429
refl 2217
law 2220
subst 2219 78 1552 1796 2221
= 1 2218
* 244 1
* 79 57
= 2224 2225
* 117 1
* 106 46
= 2227 2228
all 2229
spec 73 77 98
spec 2230 5 2231
spec 2226 17 2232
subst 2223 2217 2199 2233 2221
subst 2208 2217 2215 2222 2234
subst 2208 2215 2209 2216 2235
subst 2208 2209 272 2214 2236
refl 2205
law 2238
subst 2207 2199 272 2237 2239
+ 1 2202
= 2203 2241
= 2201 1
* 1 1628
* 5 1630
= 2245 46
refl 2244
law 2247
subst 2246 1628 111 1633 2248
* 1268 100
spec 1408 100 1410
* 87 100
* 86 76
= 2253 1698
refl 2252
law 2255
subst 2254 87 1268 1522 2256
= 1 2253
* 86 1
* 79 46
= 2259 2260
spec 2230 1 2231
spec 2261 100 2262
subst 2258 2252 2198 2263 2256
subst 2243 2252 2250 2257 2264
subst 2243 2250 2244 2251 2265
subst 2243 2244 269 2249 2266
refl 2200
law 2268
subst 2242 2198 269 2267 2269
subst 2204 2205 2147 2240 2270
+ 2193 1
* 79 2272
+ 2201 80
= 2273 2274
* 106 8
+ 117 107
= 2276 2277
all 2278
spec 61 77 98
spec 2279 1429 2280
spec 2275 2190 2281
subst 2197 2200 2147 2271 2282
= 211 80
= 205 1
+ 2190 1429
+ 2194 1
+ 1 2194
= 2287 2288
spec 15 2190 98
spec 2289 1429 2290
+ 2190 176
+ 2194 204
= 2293 2287
* 76 1
= 2295 1698
spec 53 100 98
spec 2296 1 2297
refl 2292
law 2299
subst 2294 176 1429 2298 2300
+ 1 204
= 205 2302
= 176 1429
spec 53 17 98
spec 2304 5 2305
refl 177
law 2307
subst 2303 56 2190 2306 2308
subst 2285 2292 2286 2301 2309
subst 2285 2286 2191 2291 2310
refl 187
law 2312
subst 2284 177 2191 2311 2313
subst 2189 2192 2147 2283 2314
refl 2186
law 2316
subst 2188 187 2147 2315 2317
+ 1 211
= 212 2319
= 160 1
* 1 17
* 5 100
+ 2322 2323
* 79 2324
+ 2323 184
* 106 2326
= 2327 1
* 79 2322
* 79 2323
+ 2329 2330
* 106 2323
* 106 184
+ 2332 2333
= 2334 1
+ 268 2330
+ 310 2333
= 2337 338
= 2333 1
* 17 1667
= 2340 57
refl 1397
law 2342
subst 2341 1396 270 1670 2343
spec 1361 100 1367
* 86 100
* 239 76
= 2347 1698
refl 2346
law 2349
subst 2348 86 1269 1528 2350
= 1 2347
* 239 1
* 106 57
= 2353 2354
* 142 1
* 132 46
= 2356 2357
all 2358
spec 73 79 98
spec 2359 5 2360
spec 2355 100 2361
subst 2352 2346 2330 2362 2350
subst 2339 2346 1283 2351 2363
subst 2339 1283 1397 2345 2364
subst 2339 1397 275 2344 2365
refl 2336
law 2367
subst 2338 2330 275 2366 2368
+ 1 2333
= 2334 2370
= 2332 1
* 1 244
* 5 1349
= 2374 46
refl 2373
law 2376
subst 2375 244 267 1355 2377
* 1399 17
spec 1676 17 1677
* 80 17
* 117 100
= 2382 1429
refl 2381
law 2384
subst 2383 80 1399 1790 2385
= 1 2382
spec 2359 1 2360
spec 2229 17 2388
subst 2387 2381 2329 2389 2385
subst 2372 2381 2379 2386 2390
subst 2372 2379 2373 2380 2391
subst 2372 2373 268 2378 2392
refl 2331
law 2394
subst 2371 2329 268 2393 2395
subst 2335 2336 2146 2369 2396
+ 2323 1
* 106 2398
+ 2332 107
= 2399 2400
* 132 8
+ 142 133
= 2402 2403
all 2404
spec 61 79 98
spec 2405 2322 2406
spec 2401 2323 2407
subst 2328 2331 2146 2397 2408
= 160 107
= 155 1
+ 2322 153
+ 2323 154
= 2413 2398
spec 2296 5 2297
refl 2412
law 2416
subst 2414 153 2323 2415 2417
+ 1 154
= 155 2419
spec 2304 1 2305
refl 168
law 2422
subst 2420 57 2322 2421 2423
subst 2411 2412 2324 2418 2424
refl 186
law 2426
subst 2410 168 2324 2425 2427
subst 2321 2325 2146 2409 2428
refl 188
law 2430
subst 2320 186 2146 2429 2431
subst 2145 2186 2148 2318 2432
subst 2145 2148 2011 2185 2433
refl 2142
law 2435
subst 2144 188 2011 2434 2436
+ 1 212
= 213 2438
spec 2102 184 2103
refl 189
law 2441
subst 2439 185 1823 2440 2442
subst 2008 2142 2012 2437 2443
subst 2008 2012 1827 2141 2444
refl 190
law 2446
subst 2007 189 1827 2445 2447
subst 1822 1828 300 2006 2448
refl 252
law 2450
subst 1821 190 300 2449 2451
subst 293 1019 308 1819 2452
subst 293 308 290 1018 2453
subst 292 252 290 2454 2451
+ 307 300
+ 331 321
= 2457 1
+ 306 300
+ 266 2459
+ 330 321
+ 275 2461
= 2462 336
= 2461 1
+ 269 286
+ 268 2465
+ 271 2466
+ 312 391
+ 311 2468
+ 310 2469
+ 322 2470
= 2471 1
+ 271 2465
+ 268 2473
+ 322 2469
+ 310 2475
= 2476 338
+ 322 360
+ 311 401
= 2478 2479
spec 1045 269 1046
spec 2480 286 2481
refl 2474
law 2483
subst 2477 2473 288 2482 2484
+ 322 338
+ 310 401
= 2486 2487
spec 1045 268 1046
spec 2488 2465 2489
subst 2472 2474 289 2485 2490
+ 305 300
+ 271 2492
+ 329 321
+ 322 2494
= 2495 401
= 2494 1
+ 272 284
+ 269 2498
+ 268 2499
+ 273 2500
+ 312 390
+ 311 2502
+ 310 2503
+ 323 2504
= 2505 1
+ 273 2499
+ 268 2507
+ 323 2503
+ 310 2509
= 2510 338
= 2509 1
+ 273 2498
+ 269 2513
+ 323 2502
+ 311 2515
= 2516 360
+ 323 403
+ 312 457
= 2518 2519
* 100 341
+ 2521 8
+ 2521 1
+ 5 2523
= 2522 2524
all 2525
spec 34 273 98
spec 2526 272 2527
spec 2520 284 2528
refl 2514
law 2530
subst 2517 2513 286 2529 2531
+ 323 360
+ 311 457
= 2533 2534
spec 2526 269 2527
spec 2535 2498 2536
subst 2512 2514 2465 2532 2537
refl 2508
law 2539
subst 2511 2507 2465 2538 2540
+ 323 338
+ 310 457
= 2542 2543
spec 2526 268 2527
spec 2544 2499 2545
subst 2506 2508 2466 2541 2546
+ 304 300
+ 273 2548
+ 328 321
+ 323 2550
= 2551 457
= 2550 1
+ 272 283
+ 269 2554
+ 268 2555
+ 274 2556
+ 312 389
+ 311 2558
+ 310 2559
+ 324 2560
= 2561 1
+ 274 2555
+ 268 2563
+ 324 2559
+ 310 2565
= 2566 338
= 2565 1
+ 274 2554
+ 269 2569
+ 324 2558
+ 311 2571
= 2572 360
+ 324 403
+ 312 459
= 2574 2575
spec 1075 272 1076
spec 2576 283 2577
refl 2570
law 2579
subst 2573 2569 2498 2578 2580
+ 324 360
+ 311 459
= 2582 2583
spec 1075 269 1076
spec 2584 2554 2585
subst 2568 2570 2499 2581 2586
refl 2564
law 2588
subst 2567 2563 2499 2587 2589
+ 324 338
+ 310 459
= 2591 2592
spec 1075 268 1076
spec 2593 2555 2594
subst 2562 2564 2500 2590 2595
+ 303 300
+ 274 2597
+ 327 321
+ 324 2599
= 2600 459
= 2599 1
+ 184 280
+ 275 2603
+ 272 2604
+ 269 2605
+ 268 2606
+ 172 2607
+ 115 386
+ 314 2609
+ 312 2610
+ 311 2611
+ 310 2612
+ 103 2613
= 2614 1
+ 172 2606
+ 268 2616
+ 103 2612
+ 310 2618
= 2619 338
= 2618 1
+ 172 2605
+ 269 2622
+ 103 2611
+ 311 2624
= 2625 360
= 2624 1
+ 172 2604
+ 272 2628
+ 103 2610
+ 312 2630
= 2631 403
= 2630 1
+ 172 2603
+ 275 2634
+ 103 2609
+ 314 2636
= 2637 461
+ 103 536
+ 115 623
= 2639 2640
+ 112 8
+ 5 849
= 2642 2643
all 2644
spec 34 172 98
spec 2645 184 2646
spec 2641 280 2647
refl 2635
law 2649
subst 2638 2634 282 2648 2650
+ 103 461
+ 314 623
= 2652 2653
spec 2645 275 2646
spec 2654 2603 2655
subst 2633 2635 283 2651 2656
refl 2629
law 2658
subst 2632 2628 283 2657 2659
+ 103 403
+ 312 623
= 2661 2662
spec 2645 272 2646
spec 2663 2604 2664
subst 2627 2629 2554 2660 2665
refl 2623
law 2667
subst 2626 2622 2554 2666 2668
+ 103 360
+ 311 623
= 2670 2671
spec 2645 269 2646
spec 2672 2605 2673
subst 2621 2623 2555 2669 2674
refl 2617
law 2676
subst 2620 2616 2555 2675 2677
+ 103 338
+ 310 623
= 2679 2680
spec 2645 268 2646
spec 2681 2606 2682
subst 2615 2617 2556 2678 2683
+ 302 300
+ 172 2685
+ 326 321
+ 103 2687
= 2688 623
= 2687 1
+ 184 279
+ 275 2691
+ 272 2692
+ 269 2693
+ 268 2694
+ 170 2695
+ 115 385
+ 314 2697
+ 312 2698
+ 311 2699
+ 310 2700
+ 101 2701
= 2702 1
+ 170 2694
+ 268 2704
+ 101 2700
+ 310 2706
= 2707 338
= 2706 1
+ 170 2693
+ 269 2710
+ 101 2699
+ 311 2712
= 2713 360
= 2712 1
+ 170 2692
+ 272 2716
+ 101 2698
+ 312 2718
= 2719 403
= 2718 1
+ 170 2691
+ 275 2722
+ 101 2697
+ 314 2724
= 2725 461
+ 101 536
+ 115 625
= 2727 2728
+ 99 8
+ 5 1181
= 2730 2731
all 2732
spec 34 170 98
spec 2733 184 2734
spec 2729 279 2735
refl 2723
law 2737
subst 2726 2722 2603 2736 2738
+ 101 461
+ 314 625
= 2740 2741
spec 2733 275 2734
spec 2742 2691 2743
subst 2721 2723 2604 2739 2744
refl 2717
law 2746
subst 2720 2716 2604 2745 2747
+ 101 403
+ 312 625
= 2749 2750
spec 2733 272 2734
spec 2751 2692 2752
subst 2715 2717 2605 2748 2753
refl 2711
law 2755
subst 2714 2710 2605 2754 2756
+ 101 360
+ 311 625
= 2758 2759
spec 2733 269 2734
spec 2760 2693 2761
subst 2709 2711 2606 2757 2762
refl 2705
law 2764
subst 2708 2704 2606 2763 2765
+ 101 338
+ 310 625
= 2767 2768
spec 2733 268 2734
spec 2769 2694 2770
subst 2703 2705 2607 2766 2771
+ 301 300
+ 170 2773
+ 325 321
+ 101 2775
= 2776 625
= 2775 1
+ 182 277
+ 184 2779
+ 275 2780
+ 272 2781
+ 269 2782
+ 268 2783
+ 173 2784
+ 111 383
+ 115 2786
+ 314 2787
+ 312 2788
+ 311 2789
+ 310 2790
+ 104 2791
= 2792 1
+ 173 2783
+ 268 2794
+ 104 2790
+ 310 2796
= 2797 338
= 2796 1
+ 173 2782
+ 269 2800
+ 104 2789
+ 311 2802
= 2803 360
= 2802 1
+ 173 2781
+ 272 2806
+ 104 2788
+ 312 2808
= 2809 403
= 2808 1
+ 173 2780
+ 275 2812
+ 104 2787
+ 314 2814
= 2815 461
= 2814 1
+ 173 2779
+ 184 2818
+ 104 2786
+ 115 2820
= 2821 536
+ 104 627
+ 111 741
= 2823 2824
spec 1129 182 1130
spec 2825 277 2826
refl 2819
law 2828
subst 2822 2818 279 2827 2829
+ 104 536
+ 115 741
= 2831 2832
spec 1129 184 1130
spec 2833 2779 2834
subst 2817 2819 2691 2830 2835
refl 2813
law 2837
subst 2816 2812 2691 2836 2838
+ 104 461
+ 314 741
= 2840 2841
spec 1129 275 1130
spec 2842 2780 2843
subst 2811 2813 2692 2839 2844
refl 2807
law 2846
subst 2810 2806 2692 2845 2847
+ 104 403
+ 312 741
= 2849 2850
spec 1129 272 1130
spec 2851 2781 2852
subst 2805 2807 2693 2848 2853
refl 2801
law 2855
subst 2804 2800 2693 2854 2856
+ 104 360
+ 311 741
= 2858 2859
spec 1129 269 1130
spec 2860 2782 2861
subst 2799 2801 2694 2857 2862
refl 2795
law 2864
subst 2798 2794 2694 2863 2865
+ 104 338
+ 310 741
= 2867 2868
spec 1129 268 1130
spec 2869 2783 2870
subst 2793 2795 2695 2866 2871
+ 101 300
+ 173 2873
+ 99 321
+ 104 2875
= 2876 741
= 2875 1
+ 101 299
+ 268 2879
+ 99 320
+ 310 2881
= 2882 338
= 2881 1
+ 101 298
+ 269 2885
+ 99 319
+ 311 2887
= 2888 360
= 2887 1
+ 101 297
+ 272 2891
+ 99 318
+ 312 2893
= 2894 403
= 2893 1
+ 101 296
+ 275 2897
+ 99 317
+ 314 2899
= 2900 461
= 2899 1
+ 101 295
+ 184 2903
+ 99 316
+ 115 2905
= 2906 536
= 2905 1
+ 101 294
+ 182 2909
+ 99 315
+ 111 2911
= 2912 627
= 2911 1
+ 101 103
+ 115 2915
+ 99 112
+ 114 2917
= 2918 540
spec 1183 103 1184
refl 2916
law 2921
subst 2919 2915 276 2920 2922
+ 99 540
+ 114 1181
= 2924 2925
spec 1196 115 1197
spec 2926 103 2927
subst 2914 2916 277 2923 2928
refl 2910
law 2930
subst 2913 2909 277 2929 2931
+ 99 627
+ 111 1181
= 2933 2934
spec 1196 182 1197
spec 2935 294 2936
subst 2908 2910 2779 2932 2937
refl 2904
law 2939
subst 2907 2903 2779 2938 2940
+ 99 536
+ 115 1181
= 2942 2943
spec 1196 184 1197
spec 2944 295 2945
subst 2902 2904 2780 2941 2946
refl 2898
law 2948
subst 2901 2897 2780 2947 2949
+ 99 461
+ 314 1181
= 2951 2952
spec 1196 275 1197
spec 2953 296 2954
subst 2896 2898 2781 2950 2955
refl 2892
law 2957
subst 2895 2891 2781 2956 2958
+ 99 403
+ 312 1181
= 2960 2961
spec 1196 272 1197
spec 2962 297 2963
subst 2890 2892 2782 2959 2964
refl 2886
law 2966
subst 2889 2885 2782 2965 2967
+ 99 360
+ 311 1181
= 2969 2970
spec 1196 269 1197
spec 2971 298 2972
subst 2884 2886 2783 2968 2973
refl 2880
law 2975
subst 2883 2879 2783 2974 2976
+ 99 338
+ 310 1181
= 2978 2979
spec 1196 268 1197
spec 2980 299 2981
subst 2878 2880 2784 2977 2982
refl 2874
law 2984
subst 2877 2873 2784 2983 2985
spec 1224 300 1230
subst 2778 2874 2785 2986 2987
subst 2778 2785 2695 2872 2988
refl 2774
law 2990
subst 2777 2773 2695 2989 2991
+ 326 1
+ 101 1222
= 2993 2994
+ 99 5
+ 2996 1
= 2997 2730
all 2998
spec 23 170 98
spec 2999 301 3000
spec 2995 300 3001
subst 2690 2774 2696 2992 3002
subst 2690 2696 2607 2772 3003
refl 2686
law 3005
subst 2689 2685 2607 3004 3006
+ 327 1
+ 103 2993
= 3008 3009
+ 112 5
+ 3011 1
= 3012 2642
all 3013
spec 23 172 98
spec 3014 302 3015
spec 3010 300 3016
subst 2602 2686 2608 3007 3017
subst 2602 2608 2556 2684 3018
refl 2598
law 3020
subst 2601 2597 2556 3019 3021
+ 328 1
+ 324 3008
= 3023 3024
spec 1243 303 1244
spec 3025 300 3026
subst 2553 2598 2557 3022 3027
subst 2553 2557 2500 2596 3028
refl 2549
law 3030
subst 2552 2548 2500 3029 3031
+ 329 1
+ 323 3023
= 3033 3034
+ 2521 5
+ 3036 1
= 3037 2522
all 3038
spec 23 273 98
spec 3039 304 3040
spec 3035 300 3041
subst 2497 2549 2501 3032 3042
subst 2497 2501 2466 2547 3043
refl 2493
law 3045
subst 2496 2492 2466 3044 3046
+ 330 1
+ 322 3033
= 3048 3049
spec 1258 305 1259
spec 3050 300 3051
subst 2464 2493 2467 3047 3052
subst 2464 2467 289 2491 3053
refl 2460
law 3055
subst 2463 2459 289 3054 3056
+ 331 1
+ 275 3048
= 3058 3059
+ 314 5
+ 3061 1
+ 314 8
= 3062 3063
all 3064
spec 23 266 98
spec 3065 306 3066
spec 3060 300 3067
subst 2458 2460 290 3057 3068
+ 307 198
+ 331 249
= 3071 3058
= 249 1
+ 275 294
+ 269 3074
+ 184 182
+ 272 3076
+ 268 3077
+ 3075 3078
+ 314 315
+ 311 3080
+ 115 111
+ 312 3082
+ 310 3083
+ 3081 3084
= 3085 1
+ 268 298
+ 269 3087
+ 311 338
+ 310 360
= 3089 3090
spec 369 268 370
spec 3091 298 3092
+ 3074 3078
+ 269 3094
+ 3080 3084
+ 311 3096
= 3097 360
= 3096 1
+ 272 296
+ 268 3100
+ 275 3101
+ 312 317
+ 310 3103
+ 314 3104
= 3105 1
+ 275 3100
+ 268 3107
+ 314 3103
+ 310 3109
= 3110 338
+ 314 403
+ 312 461
= 3112 3113
spec 470 272 471
spec 3114 296 3115
refl 3108
law 3117
subst 3111 3107 298 3116 3118
+ 314 338
= 3120 2181
spec 470 268 471
spec 3121 3100 3122
subst 3106 3108 3087 3119 3123
+ 294 3078
+ 275 3125
+ 315 3084
+ 314 3127
= 3128 461
= 3127 1
+ 184 183
+ 272 3131
+ 268 3132
+ 115 3133
+ 115 113
+ 312 3135
+ 310 3136
+ 114 3137
= 3138 1
+ 115 3132
+ 268 3140
+ 114 3136
+ 310 3142
= 3143 338
= 3142 1
+ 115 3131
+ 272 3146
+ 114 3135
+ 312 3148
= 3149 403
= 3148 1
+ 115 183
+ 184 3152
+ 114 113
+ 115 3154
= 3155 536
+ 114 627
+ 111 540
= 3157 3158
spec 749 182 750
spec 3159 103 3160
refl 3153
law 3162
subst 3156 3152 295 3161 3163
+ 114 536
= 3165 2136
spec 749 184 750
spec 3166 183 3167
subst 3151 3153 296 3164 3168
refl 3147
law 3170
subst 3150 3146 296 3169 3171
spec 2110 3131 2111
subst 3145 3147 3100 3172 3173
refl 3141
law 3175
subst 3144 3140 3100 3174 3176
spec 2128 3132 2129
subst 3139 3141 3101 3177 3178
+ 103 3078
+ 115 3180
+ 112 3084
+ 114 3182
= 3183 540
= 3182 1
+ 103 3077
+ 268 3186
+ 112 3083
+ 310 3188
= 3189 338
= 3188 1
+ 103 3076
+ 272 3192
+ 112 3082
+ 312 3194
= 3195 403
= 3194 1
+ 103 182
+ 184 3198
+ 112 111
+ 115 3200
= 3201 536
spec 1949 182 1950
refl 3199
law 3204
subst 3202 3198 183 3203 3205
spec 1957 182 1958
subst 3197 3199 3131 3206 3207
refl 3193
law 3209
subst 3196 3192 3131 3208 3210
spec 1975 3076 1976
subst 3191 3193 3132 3211 3212
refl 3187
law 3214
subst 3190 3186 3132 3213 3215
spec 1993 3077 1994
subst 3185 3187 3133 3216 3217
refl 3181
law 3219
subst 3184 3180 3133 3218 3220
spec 919 3078 925
subst 3130 3181 3134 3221 3222
subst 3130 3134 3101 3179 3223
refl 3126
law 3225
subst 3129 3125 3101 3224 3226
+ 3080 1
+ 314 917
= 3228 3229
spec 968 294 969
spec 3230 3078 3231
subst 3099 3126 3102 3227 3232
subst 3099 3102 3087 3124 3233
refl 3095
law 3235
subst 3098 3094 3087 3234 3236
+ 3081 1
+ 311 3228
= 3238 3239
spec 998 3074 999
spec 3240 3078 3241
subst 3086 3095 3088 3237 3242
subst 3086 3088 300 3093 3243
+ 3075 197
+ 3081 248
= 3246 3238
= 248 1
* 1555 17
* 1560 100
= 3250 1
* 1554 17
+ 2379 3252
* 1557 100
* 1559 100
+ 3254 3255
= 3256 1
+ 268 3252
+ 310 3255
= 3259 338
= 3255 1
* 1553 17
+ 2215 3262
* 267 100
* 1558 100
+ 3264 3265
= 3266 1
+ 272 3262
+ 312 3265
= 3269 403
= 3265 1
* 75 17
+ 154 3272
+ 219 1628
= 3274 1
+ 184 3272
+ 115 1628
= 3277 536
spec 1593 17 1594
refl 3276
law 3280
subst 3278 3272 182 3279 3281
+ 1 1628
= 3274 3283
spec 1603 17 1604
refl 3273
law 3286
subst 3284 154 184 3285 3287
subst 3275 3276 3076 3282 3288
spec 1612 17 1619
subst 3271 3273 3076 3289 3290
refl 3268
law 3292
subst 3270 3262 3076 3291 3293
+ 1 3265
= 3266 3295
= 3264 1
subst 3297 2209 272 2214 2216
refl 3263
law 3299
subst 3296 2215 272 3298 3300
subst 3267 3268 3077 3294 3301
spec 1649 17 1657
subst 3261 3263 3077 3302 3303
refl 3258
law 3305
subst 3260 3252 3077 3304 3306
+ 1 3255
= 3256 3308
= 3254 1
subst 3310 2373 268 2378 2380
refl 3253
law 3312
subst 3309 2379 268 3311 3313
subst 3257 3258 3078 3307 3314
spec 1686 17 1695
subst 3251 3253 3078 3315 3316
= 248 1429
refl 197
law 3319
subst 3318 83 1555 1809 3320
subst 3248 3249 3078 3317 3321
refl 3245
law 3323
subst 3247 197 3078 3322 3324
+ 1 248
= 249 3326
= 243 1
* 1272 100
* 1277 76
= 3330 1
* 1271 100
+ 2250 3332
* 1269 76
* 1276 76
+ 3334 3335
= 3336 1
+ 269 3332
+ 311 3335
= 3339 360
= 3335 1
* 1270 100
+ 1283 3342
* 1274 76
* 1275 76
+ 3344 3345
= 3346 1
+ 275 3342
+ 314 3345
= 3349 461
= 3345 1
+ 219 1304
* 84 76
* 75 76
+ 3353 3354
= 3355 1
+ 115 1304
+ 114 3354
= 3358 540
spec 1313 100 1314
refl 3357
law 3361
subst 3359 1304 103 3360 3362
+ 1 3354
= 3355 3364
spec 1323 100 1324
refl 3352
law 3367
subst 3365 219 115 3366 3368
subst 3356 3357 294 3363 3369
spec 1332 100 1339
subst 3351 3352 294 3370 3371
refl 3348
law 3373
subst 3350 3342 294 3372 3374
+ 1 3345
= 3346 3376
= 3344 1
subst 3378 1397 275 2344 2345
refl 3343
law 3380
subst 3377 1283 275 3379 3381
subst 3347 3348 3074 3375 3382
spec 1376 100 1385
subst 3341 3343 3074 3383 3384
refl 3338
law 3386
subst 3340 3332 3074 3385 3387
+ 1 3335
= 3336 3389
= 3334 1
subst 3391 2244 269 2249 2251
refl 3333
law 3393
subst 3390 2250 269 3392 3394
subst 3337 3338 3075 3388 3395
spec 1419 100 1426
subst 3331 3333 3075 3396 3397
= 243 1698
refl 196
law 3400
subst 3399 90 1272 1541 3401
subst 3328 3329 3075 3398 3402
refl 198
law 3404
subst 3327 196 3075 3403 3405
subst 3073 3245 3079 3325 3406
subst 3073 3079 300 3244 3407
refl 3070
law 3409
subst 3072 198 300 3408 3410
+ 1 249
= 250 3412
= 209 1
+ 274 174
+ 273 3415
+ 271 3416
+ 266 3417
+ 1094 3418
+ 324 105
+ 323 3420
+ 322 3421
+ 275 3422
+ 1099 3423
= 3424 1
+ 172 301
+ 274 3426
+ 273 3427
+ 271 3428
+ 266 3429
+ 170 3430
+ 103 325
+ 324 3432
+ 323 3433
+ 322 3434
+ 275 3435
+ 101 3436
= 3437 1
+ 170 3429
+ 266 3439
+ 101 3435
+ 275 3441
= 3442 336
= 3441 1
+ 170 3428
+ 271 3445
+ 101 3434
+ 322 3447
= 3448 401
= 3447 1
+ 170 3427
+ 273 3451
+ 101 3433
+ 323 3453
= 3454 457
= 3453 1
+ 170 3426
+ 274 3457
+ 101 3432
+ 324 3459
= 3460 459
+ 101 623
+ 103 625
= 3462 3463
spec 2733 172 2734
spec 3464 301 3465
refl 3458
law 3467
subst 3461 3457 303 3466 3468
+ 101 459
+ 324 625
= 3470 3471
spec 2733 274 2734
spec 3472 3426 3473
subst 3456 3458 304 3469 3474
refl 3452
law 3476
subst 3455 3451 304 3475 3477
+ 101 457
+ 323 625
= 3479 3480
spec 2733 273 2734
spec 3481 3427 3482
subst 3450 3452 305 3478 3483
refl 3446
law 3485
subst 3449 3445 305 3484 3486
+ 101 401
+ 322 625
= 3488 3489
spec 2733 271 2734
spec 3490 3428 3491
subst 3444 3446 306 3487 3492
refl 3440
law 3494
subst 3443 3439 306 3493 3495
+ 101 336
+ 275 625
= 3497 3498
spec 2733 266 2734
spec 3499 3429 3500
subst 3438 3440 307 3496 3501
+ 101 3418
+ 170 3503
+ 99 3423
+ 101 3505
= 3506 625
= 3505 1
+ 101 3417
+ 266 3509
+ 99 3422
+ 275 3511
= 3512 336
= 3511 1
+ 101 3416
+ 271 3515
+ 99 3421
+ 322 3517
= 3518 401
= 3517 1
+ 101 3415
+ 273 3521
+ 99 3420
+ 323 3523
= 3524 457
= 3523 1
+ 101 174
+ 274 3527
+ 99 105
+ 324 3529
= 3530 459
= 3529 1
+ 101 173
+ 172 3533
+ 99 104
+ 103 3535
= 3536 623
spec 1183 173 1184
refl 3534
law 3539
subst 3537 3533 301 3538 3540
spec 1191 173 1198
subst 3532 3534 3426 3541 3542
refl 3528
law 3544
subst 3531 3527 3426 3543 3545
+ 99 459
+ 324 1181
= 3547 3548
spec 1196 274 1197
spec 3549 174 3550
subst 3526 3528 3427 3546 3551
refl 3522
law 3553
subst 3525 3521 3427 3552 3554
spec 1206 3415 1207
subst 3520 3522 3428 3555 3556
refl 3516
law 3558
subst 3519 3515 3428 3557 3559
+ 99 401
+ 322 1181
= 3561 3562
spec 1196 271 1197
spec 3563 3416 3564
subst 3514 3516 3429 3560 3565
refl 3510
law 3567
subst 3513 3509 3429 3566 3568
spec 1215 3417 1216
subst 3508 3510 3430 3569 3570
refl 3504
law 3572
subst 3507 3503 3430 3571 3573
+ 1099 1
+ 101 1181
= 3575 3576
spec 2999 101 3000
spec 3577 3418 3578
subst 3425 3504 3431 3574 3579
subst 3425 3431 307 3502 3580
+ 1094 180
+ 1099 208
= 3583 3575
= 208 1
+ 273 274
+ 271 3586
+ 266 3587
+ 174 3588
+ 323 324
+ 322 3590
+ 275 3591
+ 105 3592
= 3593 1
+ 274 173
+ 273 3595
+ 271 3596
+ 266 3597
+ 172 3598
+ 324 104
+ 323 3600
+ 322 3601
+ 275 3602
+ 103 3603
= 3604 1
+ 172 3597
+ 266 3606
+ 103 3602
+ 275 3608
= 3609 336
= 3608 1
+ 172 3596
+ 271 3612
+ 103 3601
+ 322 3614
= 3615 401
= 3614 1
+ 172 3595
+ 273 3618
+ 103 3600
+ 323 3620
= 3621 457
+ 103 459
+ 324 623
= 3623 3624
spec 2645 274 2646
spec 3625 173 3626
refl 3619
law 3628
subst 3622 3618 3415 3627 3629
+ 103 457
+ 323 623
= 3631 3632
spec 2645 273 2646
spec 3633 3595 3634
subst 3617 3619 3416 3630 3635
refl 3613
law 3637
subst 3616 3612 3416 3636 3638
+ 103 401
+ 322 623
= 3640 3641
spec 2645 271 2646
spec 3642 3596 3643
subst 3611 3613 3417 3639 3644
refl 3607
law 3646
subst 3610 3606 3417 3645 3647
+ 103 336
+ 275 623
= 3649 3650
spec 2645 266 2646
spec 3651 3597 3652
subst 3605 3607 3418 3648 3653
+ 173 3588
+ 172 3655
+ 104 3592
+ 103 3657
= 3658 623
= 3657 1
+ 173 3587
+ 266 3661
+ 104 3591
+ 275 3663
= 3664 336
= 3663 1
+ 173 3586
+ 271 3667
+ 104 3590
+ 322 3669
= 3670 401
= 3669 1
+ 173 274
+ 273 3673
+ 104 324
+ 323 3675
= 3676 457
+ 1 104
= 741 3678
spec 15 173 98
spec 3679 274 3680
refl 3674
law 3682
subst 3677 3673 3595 3681 3683
spec 1147 274 1148
subst 3672 3674 3596 3684 3685
refl 3668
law 3687
subst 3671 3667 3596 3686 3688
+ 104 401
+ 322 741
= 3690 3691
spec 1129 271 1130
spec 3692 3586 3693
subst 3666 3668 3597 3689 3694
refl 3662
law 3696
subst 3665 3661 3597 3695 3697
spec 1156 3587 1157
subst 3660 3662 3598 3698 3699
refl 3656
law 3701
subst 3659 3655 3598 3700 3702
+ 105 1
= 3704 1137
spec 3014 173 3015
spec 3705 3588 3706
subst 3594 3656 3599 3703 3707
subst 3594 3599 3418 3654 3708
= 208 3704
= 207 1
+ 266 274
+ 271 273
+ 3712 3713
+ 275 324
+ 322 323
+ 3715 3716
= 3717 1
+ 274 3713
+ 266 3719
+ 324 3716
+ 275 3721
= 3722 336
= 3721 1
+ 274 273
+ 271 3725
+ 324 323
+ 322 3727
= 3728 401
+ 1 324
= 459 3730
spec 15 274 98
spec 3731 273 3732
refl 3726
law 3734
subst 3729 3725 3586 3733 3735
+ 324 401
+ 322 459
= 3737 3738
spec 1075 271 1076
spec 3739 273 3740
subst 3724 3726 3587 3736 3741
refl 3720
law 3743
subst 3723 3719 3587 3742 3744
+ 3715 1
= 3746 1083
spec 3065 274 3066
spec 3747 3713 3748
subst 3718 3720 3588 3745 3749
+ 3712 178
+ 3715 206
= 3752 3746
= 206 1
* 79 2191
* 106 2195
= 3756 1
* 79 1429
* 79 2190
+ 3758 3759
* 106 2193
* 106 2194
+ 3761 3762
= 3763 1
+ 271 3759
+ 322 3762
= 3766 401
= 3762 1
* 86 17
* 239 100
= 3770 1429
refl 3769
law 3772
subst 3771 86 1269 1528 3773
= 1 3770
spec 2355 17 2361
subst 3775 3769 3759 3776 3773
subst 3768 3769 1291 3774 3777
subst 3768 1291 1348 1368 3778
subst 3768 1348 273 1358 3779
refl 3765
law 3781
subst 3767 3759 273 3780 3782
+ 1 3762
= 3763 3784
= 3761 1
* 80 100
* 117 76
= 3788 1698
refl 3787
law 3790
subst 3789 80 1399 1790 3791
= 1 3788
spec 2229 100 2388
subst 3793 3787 3758 3794 3791
subst 3786 3787 1563 3792 3795
subst 3786 1563 1666 1678 3796
subst 3786 1666 271 1673 3797
refl 3760
law 3799
subst 3785 3758 271 3798 3800
subst 3764 3765 3713 3783 3801
* 106 2272
+ 3761 107
= 3803 3804
spec 2405 1429 2406
spec 3805 2190 3806
subst 3757 3760 3713 3802 3807
= 206 107
refl 178
law 3810
subst 3809 177 2191 2311 3811
subst 3754 3755 3713 3808 3812
refl 3751
law 3814
subst 3753 178 3713 3813 3815
+ 1 206
= 207 3817
= 156 1
* 77 2324
* 79 2326
= 3821 1
* 77 2322
* 77 2323
+ 3823 3824
* 79 184
+ 2330 3826
= 3827 1
+ 266 3824
+ 275 3826
= 3830 336
= 3826 1
* 78 100
* 244 76
= 3834 1698
refl 3833
law 3836
subst 3835 78 1552 1796 3837
= 1 3834
spec 2226 100 2232
subst 3839 3833 3824 3840 3837
subst 3832 3833 1574 3838 3841
subst 3832 1574 1629 1641 3842
subst 3832 1629 274 1636 3843
refl 3829
law 3845
subst 3831 3824 274 3844 3846
+ 1 3826
= 3827 3848
= 2330 1
* 87 17
= 2346 1429
refl 3851
law 3853
subst 3852 87 1268 1522 3854
= 1 2346
spec 2261 17 2262
subst 3856 3851 3823 3857 3854
subst 3850 3851 1280 3855 3858
subst 3850 1280 1395 1411 3859
subst 3850 1395 266 1405 3860
refl 3825
law 3862
subst 3849 3823 266 3861 3863
subst 3828 3829 3712 3847 3864
* 79 2398
+ 2330 80
= 3866 3867
spec 2279 2322 2280
spec 3868 2323 3869
subst 3822 3825 3712 3865 3870
= 156 80
refl 175
law 3873
subst 3872 168 2324 2425 3874
subst 3819 3820 3712 3871 3875
refl 179
law 3877
subst 3818 175 3712 3876 3878
subst 3711 3751 3714 3816 3879
subst 3711 3714 3588 3750 3880
refl 180
law 3882
subst 3710 179 3588 3881 3883
subst 3585 3589 3418 3709 3884
refl 3582
law 3886
subst 3584 180 3418 3885 3887
+ 1 208
= 209 3889
refl 181
law 3891
subst 3890 171 1094 1185 3892
subst 3414 3582 3419 3888 3893
subst 3414 3419 307 3581 3894
refl 200
law 3896
subst 3413 181 307 3895 3897
subst 251 3070 2456 3411 3898
subst 251 2456 290 3069 3899
subst 251 290 252 2455 3900
subst 251 252 201 264 3901
mp 202 238 3902
intro 3903
+ 1698 256
+ 243 1429
= 3905 3906
= 1 247
subst 3908 83 90 98 1807
+ 196 194
refl 3910
law 3911
subst 3907 90 83 3909 3912
mp 199 3904 3913
mp 191 192 3914
intro 3915
mp 167 169 3916
intro 3917
mp 152 98 3918
intro 3919
gen 3920
mp 94 98 3921
intro 3922
dne 3923
mp 127 98 3924
intro 3925
gen 3926
mp 97 98 3927
intro 3928
dne 3929
intro 3930
gen 3931
gen 3932
gen 3933
gen 3934
gen 3935
gen 3936
gen 3937
gen 3938
intro 3939
s 1
* 56 3941
* 5 3941
* 17 3943
= 3942 3944
imp 71 3945
all 3946
* 46 0
* 1 0
* 5 3949
= 3948 3950
ind 71
* 56 0
= 3953 1
= 0 1
* 5 0
* 17 0
= 3957 57
= 1 3956
mul0 1
law 3960
refl 3949
law 3962
subst 3959 3949 0 3961 3963
refl 3956
law 3965
subst 3958 0 3949 3964 3966
= 1 3957
mul0 5
law 3969
subst 3968 3956 0 3970 3966
subst 3955 3956 3950 3967 3971
mul0 46
law 3973
subst 3954 0 3950 3972 3974
mp 3951 3952 3975
* 203 6
= 3977 1
+ 69 56
* 203 5
+ 3980 203
= 3981 1
+ 70 56
* 100 56
+ 3984 203
= 3985 1
+ 46 5
* 17 3987
+ 56 17
* 100 3989
= 3990 176
* 17 6
= 1 3992
mulS 5 1
law 3994
refl 3943
law 3996
subst 3993 3943 3987 3995 3997
refl 3988
law 3999
subst 3991 3987 3943 3998 4000
= 1 3990
+ 56 1
* 100 4003
+ 3984 176
= 4004 4005
* 76 8
+ 204 2295
= 4007 4008
all 4009
spec 61 17 98
spec 4010 46 4011
spec 4006 5 4012
subst 4002 3988 3983 4013 4000
subst 3986 3988 3944 4001 4014
+ 1 203
= 3981 4016
refl 3979
law 4018
subst 4017 69 70 98 4019
subst 3982 3983 3944 4015 4020
mulS 56 1
law 4022
subst 3978 3979 3944 4021 4023
intro 4024
gen 4025
mp 3947 3976 4026
gen 4027
gen 4028
mp 74 3940 4029
intro 4030
+ 100 17
* 4032 5
= 4033 1
* 1 18
* 5 4032
= 4036 1
+ 2322 51
+ 2323 2190
= 4039 1
+ 57 51
+ 153 2190
+ 153 1
= 4042 4043
spec 53 1 98
spec 52 5 4045
refl 4041
law 4047
subst 4044 51 46 4046 4048
+ 1 2190
= 4039 4050
spec 52 17 4045
refl 4038
law 4053
subst 4051 2322 57 4052 4054
subst 4040 4041 64 4049 4055
+ 100 1
* 5 4057
+ 2323 46
= 4058 4059
spec 61 1 98
spec 60 17 4061
spec 4060 5 4062
subst 4037 4038 64 4056 4063
* 4032 1
* 1 4032
= 4065 4066
spec 53 18 98
spec 4067 1 4068
subst 4034 4035 64 4064 4069
gen 4070
gen 4071
gen 4072
mp 68 4031 4073
intro 4074
+ 5 3941
* 17 4076
* 17 3941
+ 56 4078
= 4077 4079
imp 59 4080
all 4081
+ 1 0
* 5 4083
+ 46 3956
= 4084 4085
ind 59
+ 5 0
* 17 4088
= 4089 1
= 56 1
+ 46 0
+ 56 0
= 4093 4003
refl 4092
law 4095
subst 4094 0 3956 3971 4096
= 1 4093
add0 46
law 4099
subst 4098 4092 46 4100 4096
subst 4091 4092 4085 4097 4101
= 4089 57
add0 1
law 4104
refl 4084
law 4106
subst 4103 4083 1 4105 4107
subst 4090 46 4085 4102 4108
mp 4086 4087 4109
+ 17 6
* 100 4111
= 4112 1
* 17 9
s 18
* 100 4115
= 4116 1
+ 55 17
* 100 18
+ 4119 100
= 4120 1
+ 58 17
+ 203 153
+ 4123 100
= 4124 1
+ 57 17
+ 56 4126
+ 153 100
+ 203 4128
+ 203 1
= 4129 4130
* 100 6
= 1 4132
mulS 17 1
law 4134
refl 4078
law 4136
subst 4133 4078 4126 4135 4137
refl 4127
law 4139
subst 4131 4126 4078 4138 4140
+ 4123 1
+ 203 4043
= 4142 4143
+ 222 5
+ 4145 1
+ 222 8
= 4146 4147
all 4148
spec 23 56 98
spec 4149 57 4150
spec 4144 17 4151
subst 4125 4127 4079 4141 4152
+ 1 100
= 4120 4154
refl 4118
law 4156
subst 4155 55 58 98 4157
subst 4121 4122 4079 4153 4158
mulS 17 8
law 4160
subst 4117 4118 4079 4159 4161
= 4112 176
addS 5 1
law 4164
refl 4077
law 4166
subst 4163 4076 9 4165 4167
subst 4113 4114 4079 4162 4168
intro 4169
gen 4170
mp 4082 4110 4171
gen 4172
gen 4173
mp 62 4075 4174
intro 4175
* 3941 5
= 3943 4177
imp 52 4178
all 4179
= 3949 42
ind 52
= 3956 1
* 0 5
= 1 4184
spec 43 1 98
refl 42
law 4187
subst 4185 42 0 4186 4188
subst 4183 0 42 4189 3961
mp 4181 4182 4190
= 3992 1
= 3989 1
+ 51 5
* 6 17
= 1 4195
spec 49 1 98
spec 48 5 4197
refl 4177
law 4199
subst 4196 4177 4194 4198 4200
+ 1 17
= 3989 4202
refl 3987
law 4204
subst 4203 46 51 98 4205
subst 4193 4194 4177 4201 4206
subst 4192 3987 4177 4207 3995
intro 4208
gen 4209
mp 4180 4191 4210
gen 4211
mp 54 4176 4212
intro 4213
* 6 3941
+ 3943 3941
= 4215 4216
imp 48 4217
all 4218
* 3941 0
+ 3949 0
= 4220 4221
ind 48
* 6 0
= 4224 1
+ 3956 0
= 1 4226
add0 3949
law 4228
refl 4221
law 4230
subst 4227 4221 3949 4229 4231
subst 3955 3949 4221 4232 3964
mul0 3941
law 4234
subst 4225 0 4221 4233 4235
mp 4222 4223 4236
s 17
* 4238 6
= 4239 1
+ 45 6
* 4238 5
+ 4242 4238
= 4243 1
+ 47 6
+ 56 5
+ 4246 4238
= 4247 1
+ 47 5
s 4249
+ 4246 17
s 4251
= 4252 1
+ 3987 1
s 4254
+ 3989 5
s 4256
= 4257 1
+ 3987 3941
+ 3989 6
+ 1 6
= 4260 4261
refl 4259
law 4263
subst 4262 3987 3943 3998 4264
= 1 4260
addS 3987 1
law 4267
subst 4266 4259 4255 4268 4264
subst 4258 4259 4216 4265 4269
= 4252 3941
+ 4246 1
+ 4003 5
= 4272 4273
+ 203 5
+ 4275 1
+ 4130 5
= 4276 4277
all 4278
spec 29 46 98
spec 4279 1 4280
spec 4274 5 4281
refl 4250
law 4283
subst 4271 4249 4254 4282 4284
subst 4253 4255 4216 4270 4285
addS 47 5
law 4287
subst 4248 4250 4216 4286 4288
+ 1 4238
= 4243 4290
refl 4241
law 4292
subst 4291 45 47 98 4293
subst 4244 4245 4216 4289 4294
mulS 6 1
law 4296
subst 4240 4241 4216 4295 4297
intro 4298
gen 4299
mp 4219 4237 4300
gen 4301
mp 50 4214 4302
intro 4303
* 0 3941
= 4305 0
imp 43 4306
all 4307
* 0 0
= 4309 0
ind 43
mul0 0
law 4312
mp 4310 4311 4313
* 0 6
= 4315 1
+ 42 0
+ 4184 0
= 4318 1
add0 42
law 4320
subst 4319 42 0 98 4321
mulS 0 1
law 4323
subst 4316 4317 0 4322 4324
intro 4325
gen 4326
mp 4308 4314 4327
mp 44 4304 4328
intro 4329
+ 17 3941
= 4331 4076
imp 4332 37
imp 38 4333
all 4334
= 4088 4083
= 5 1
imp 4336 4337
ind 38
= 17 1
+ 17 0
= 4341 1
subst 4342 4083 1 4105 98
= 1 4341
add0 5
law 4345
refl 4088
law 4347
subst 4344 4088 5 4346 4348
subst 4340 4088 1 4343 4349
intro 4350
mp 4338 4339 4351
s 25
= 4353 9
inj 25 8
law 4355
+ 100 5
s 4357
= 4358 1
+ 100 6
= 4360 1
subst 4361 4076 9 4165 98
= 1 4360
addS 17 1
law 4364
refl 4331
law 4366
subst 4363 4331 4353 4365 4367
subst 4359 4331 9 4362 4368
mp 4354 4356 4369
mp 36 98 4370
intro 4371
intro 4372
gen 4373
mp 4335 4352 4374
gen 4375
gen 4376
mp 41 4330 4377
intro 4378
+ 100 18
= 4380 1
+ 4032 5
= 4382 1
+ 5 17
+ 4384 1
+ 17 100
+ 4386 1
+ 17 4057
= 4387 4388
+ 4357 1
+ 100 8
= 4390 4391
all 4392
spec 23 5 98
spec 4393 17 4394
spec 4389 1 4395
= 4382 13
= 4057 4154
spec 15 17 98
spec 4398 5 4399
refl 19
law 4401
subst 4397 18 4384 4400 4402
subst 4383 4385 31 4396 4403
= 1 4382
+ 4032 1
+ 100 25
= 4406 4407
+ 76 5
+ 4409 1
+ 76 8
= 4410 4411
all 4412
spec 23 17 98
spec 4413 5 4414
spec 4408 1 4415
subst 4405 19 20 4416 4402
subst 4381 19 31 4404 4417
gen 4418
gen 4419
gen 4420
mp 35 4379 4421
intro 4422
+ 17 13
+ 4357 17
= 1 4425
spec 4413 1 4414
spec 4392 5 4427
refl 26
law 4429
subst 4426 26 4424 4428 4430
= 4380 4057
= 25 4202
spec 15 5 98
spec 4433 1 4434
refl 20
law 4436
subst 4432 8 13 4435 4437
subst 4381 4424 26 4431 4438
subst 4383 20 26 4439 4416
gen 4440
gen 4441
gen 4442
mp 30 4423 4443
intro 4444
+ 18 3941
+ 17 4076
= 4446 4447
imp 21 4448
all 4449
+ 8 0
+ 5 4083
= 4451 4452
ind 21
+ 18 0
= 4455 1
= 18 25
= 1 4088
refl 4083
law 4459
subst 4458 4083 1 4105 4460
refl 8
law 4462
subst 4457 1 4083 4461 4463
add0 8
law 4465
subst 4456 8 4452 4464 4466
mp 4453 4454 4467
+ 4032 6
= 4469 1
s 19
s 4382
= 4472 1
s 20
s 4380
= 4475 1
+ 17 9
+ 100 4115
= 4478 4057
= 1 4111
refl 4076
law 4481
subst 4480 4076 9 4165 4482
refl 4477
law 4484
subst 4479 9 4076 4483 4485
= 1 4478
addS 17 8
law 4488
subst 4487 4477 4474 4489 4485
subst 4476 4477 4447 4486 4490
= 4472 3941
refl 4471
law 4493
subst 4492 19 20 98 4494
subst 4473 4474 4447 4491 4495
addS 18 1
law 4497
subst 4470 4471 4447 4496 4498
intro 4499
gen 4500
mp 4450 4468 4501
gen 4502
gen 4503
mp 24 4445 4504
intro 4505
+ 3941 5
= 4076 4507
imp 14 4508
all 4509
= 4083 2
ind 14
= 4088 1
+ 0 5
= 1 4514
spec 3 1 98
refl 2
law 4517
subst 4515 2 1 4516 4518
subst 4513 1 2 4519 4105
mp 4511 4512 4520
= 4111 1
= 4115 1
s 13
+ 6 17
= 1 4525
spec 11 1 98
spec 10 5 4527
refl 4507
law 4529
subst 4526 4507 4524 4528 4530
= 4115 3941
refl 9
law 4533
subst 4532 8 13 98 4534
subst 4523 4524 4507 4531 4535
subst 4522 9 4507 4536 4165
intro 4537
gen 4538
mp 4510 4521 4539
gen 4540
mp 16 4506 4541
intro 4542
+ 6 3941
s 4076
= 4544 4545
imp 10 4546
all 4547
+ 3941 0
s 4083
= 4549 4550
ind 10
+ 6 0
= 4553 1
= 6 3941
refl 3941
law 4556
subst 4555 1 4083 4461 4557
add0 3941
law 4559
subst 4554 3941 4550 4558 4560
mp 4551 4552 4561
+ 4238 6
= 4563 1
s 7
+ 4238 5
s 4566
= 4567 1
s 9
s 4115
= 4570 3941
refl 4569
law 4572
subst 4571 9 4076 4483 4573
= 4567 3941
refl 4565
law 4576
subst 4575 7 9 98 4577
subst 4568 4569 4545 4574 4578
addS 6 1
law 4580
subst 4564 4565 4545 4579 4581
intro 4582
gen 4583
mp 4548 4562 4584
gen 4585
mp 12 4543 4586
intro 4587
+ 0 3941
= 4589 3941
imp 3 4590
all 4591
+ 0 0
= 4593 0
ind 3
add0 0
law 4596
mp 4594 4595 4597
+ 0 6
= 4599 1
s 2
s 4514
= 4602 3941
refl 4601
law 4604
subst 4603 2 1 98 4605
addS 0 1
law 4607
subst 4600 4601 3941 4606 4608
intro 4609
gen 4610
mp 4592 4598 4611
mp 4 4588 4612"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((n6 * n2) + (n7 * n3)) + (((n7 * n4) + (n6 * n5)) + ((n1 * n8) + (n0 * n9)))) = (((n7 * n2) + (n6 * n3)) + (((n6 * n4) + (n7 * n5)) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((((n6 * n2) + (n7 * n3)) + (((n7 * n4) + (n6 * n5)) + ((n1 * n8) + (n0 * n9)))) = (((n7 * n2) + (n6 * n3)) + (((n6 * n4) + (n7 * n5)) + ((n0 * n8) + (n1 * n9)))))))))))))))) :=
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
