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
v n9
v n3
* 2 3
v n8
v n2
* 5 6
+ 4 7
+ 1 8
v n1
* 5 10
v n0
* 2 12
+ 11 13
+ 9 14
+ 0 15
v n6
v n5
* 5 3
* 2 6
+ 19 20
+ 18 21
* 2 10
* 5 12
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
* 77 97
* 75 17
+ 98 99
+ 74 100
+ 101 79
+ 73 102
* 75 97
* 77 17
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
+ 97 17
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
spec 149 18 119
* 75 18
+ 97 1
* 77 167
+ 166 168
+ 74 169
+ 73 170
* 77 18
* 75 167
+ 172 173
+ 83 174
+ 82 175
= 171 176
spec 162 167 119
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
+ 74 5
* 120 189
+ 153 190
+ 83 191
+ 75 192
+ 193 1
* 77 189
+ 157 195
+ 82 196
+ 73 197
+ 198 1
= 194 199
= 193 198
imp 200 201
+ 74 97
* 120 203
+ 83 17
* 136 205
+ 204 206
+ 82 207
+ 77 208
+ 209 1
= 210 8
= 209 5
imp 211 212
all 213
spec 40 171 119
spec 214 176 215
spec 202 184 216
mp 188 217 119
intro 218
* 77 74
* 120 97
+ 220 221
+ 82 222
* 120 17
+ 224 84
+ 223 225
+ 73 226
* 227 45
* 120 74
+ 229 98
+ 83 230
+ 105 125
+ 231 232
+ 75 233
* 234 0
+ 228 235
+ 193 236
= 237 1
+ 176 181
+ 198 236
= 199 240
* 234 45
* 227 0
+ 242 243
= 1 244
refl 181
law 246
subst 245 181 184 119 247
refl 187
law 249
subst 241 184 181 248 250
* 1 75
* 1 77
* 5 75
* 5 77
* 17 75
* 17 77
* 97 75
* 97 77
+ 82 73
+ 83 260
+ 74 261
+ 259 262
+ 258 263
+ 257 264
+ 256 265
+ 255 266
+ 254 267
+ 253 268
+ 252 269
+ 198 244
= 1 271
= 271 1
+ 83 82
+ 258 274
+ 257 275
+ 255 276
+ 252 277
+ 74 73
+ 259 279
+ 256 280
+ 254 281
+ 253 282
+ 278 283
* 17 120
* 97 120
* 74 77
+ 287 260
+ 286 288
+ 285 289
+ 255 290
* 5 120
* 74 120
+ 83 75
+ 293 294
+ 259 295
+ 257 296
+ 292 297
+ 291 298
= 299 1
+ 277 283
+ 252 301
+ 290 298
+ 255 303
+ 255 1
= 304 305
= 303 1
+ 254 266
+ 253 308
+ 255 309
+ 73 75
+ 82 311
+ 83 312
+ 293 313
+ 287 314
+ 286 315
+ 259 316
+ 257 317
+ 292 318
+ 285 319
= 320 1
+ 255 308
+ 253 322
+ 285 318
+ 292 324
+ 292 1
= 325 326
+ 257 1
+ 285 328
+ 285 1
+ 257 330
= 329 331
* 97 136
+ 333 8
+ 333 1
+ 5 335
= 334 336
all 337
spec 34 255 119
spec 338 254 339
spec 332 266 340
refl 323
law 342
subst 327 322 268 341 343
+ 285 326
+ 292 330
= 345 346
spec 338 253 339
spec 347 308 348
subst 321 323 269 344 349
+ 276 283
+ 255 351
+ 289 298
+ 285 353
= 354 330
= 353 1
+ 256 264
+ 254 357
+ 253 358
+ 257 359
+ 259 315
+ 257 361
+ 292 362
+ 286 363
= 364 1
+ 257 358
+ 253 366
+ 286 362
+ 292 368
= 369 326
= 368 1
+ 257 357
+ 254 372
+ 286 361
+ 257 374
= 375 328
+ 259 1
+ 286 377
+ 286 1
+ 259 379
= 378 380
* 74 136
+ 382 8
+ 382 1
+ 5 384
= 383 385
all 386
spec 34 257 119
spec 387 256 388
spec 381 264 389
refl 373
law 391
subst 376 372 266 390 392
+ 286 328
+ 257 379
= 394 395
spec 387 254 388
spec 396 357 397
subst 371 373 308 393 398
refl 367
law 400
subst 370 366 308 399 401
+ 286 326
+ 292 379
= 403 404
spec 387 253 388
spec 405 358 406
subst 365 367 309 402 407
+ 275 283
+ 257 409
+ 288 298
+ 286 411
= 412 379
= 411 1
+ 256 263
+ 254 415
+ 253 416
+ 258 417
+ 259 314
+ 257 419
+ 292 420
+ 287 421
= 422 1
+ 258 416
+ 253 424
+ 287 420
+ 292 426
= 427 326
= 426 1
+ 258 415
+ 254 430
+ 287 419
+ 257 432
= 433 328
+ 287 377
+ 287 1
+ 259 436
= 435 437
* 83 120
+ 439 8
+ 439 1
+ 5 441
= 440 442
all 443
spec 34 258 119
spec 444 256 445
spec 438 263 446
refl 431
law 448
subst 434 430 357 447 449
+ 287 328
+ 257 436
= 451 452
spec 444 254 445
spec 453 415 454
subst 429 431 358 450 455
refl 425
law 457
subst 428 424 358 456 458
+ 287 326
+ 292 436
= 460 461
spec 444 253 445
spec 462 416 463
subst 423 425 359 459 464
+ 274 283
+ 258 466
+ 260 298
+ 287 468
= 469 436
= 468 1
+ 74 260
+ 259 472
+ 256 473
+ 254 474
+ 253 475
+ 83 476
+ 83 311
+ 293 478
+ 259 479
+ 257 480
+ 292 481
+ 82 482
= 483 1
+ 83 475
+ 253 485
+ 82 481
+ 292 487
= 488 326
= 487 1
+ 83 474
+ 254 491
+ 82 480
+ 257 493
= 494 328
= 493 1
+ 83 473
+ 256 497
+ 82 479
+ 259 499
= 500 377
= 499 1
+ 83 472
+ 259 503
+ 82 478
+ 293 505
+ 293 1
= 506 507
+ 83 1
+ 82 509
+ 82 1
+ 83 511
= 510 512
+ 73 8
+ 73 1
+ 5 515
= 514 516
all 517
spec 34 83 119
spec 518 74 519
spec 513 260 520
refl 504
law 522
subst 508 503 262 521 523
+ 82 507
+ 293 511
= 525 526
spec 518 259 519
spec 527 472 528
subst 502 504 263 524 529
refl 498
law 531
subst 501 497 263 530 532
+ 82 377
+ 259 511
= 534 535
spec 518 256 519
spec 536 473 537
subst 496 498 415 533 538
refl 492
law 540
subst 495 491 415 539 541
+ 82 328
+ 257 511
= 543 544
spec 518 254 519
spec 545 474 546
subst 490 492 416 542 547
refl 486
law 549
subst 489 485 416 548 550
+ 82 326
+ 292 511
= 552 553
spec 518 253 519
spec 554 475 555
subst 484 486 417 551 556
+ 82 283
+ 83 558
+ 73 298
+ 82 560
= 561 511
= 560 1
+ 82 282
+ 253 564
+ 73 297
+ 292 566
= 567 326
= 566 1
+ 82 281
+ 254 570
+ 73 296
+ 257 572
= 573 328
= 572 1
+ 82 280
+ 256 576
+ 73 295
+ 259 578
= 579 377
= 578 1
+ 82 279
+ 259 582
+ 73 294
+ 293 584
= 585 507
+ 73 509
+ 83 515
= 587 588
+ 75 8
+ 75 1
+ 5 591
= 590 592
all 593
spec 34 82 119
spec 594 74 595
spec 589 73 596
refl 583
law 598
subst 586 582 472 597 599
+ 73 507
+ 293 515
= 601 602
spec 594 259 595
spec 603 279 604
subst 581 583 473 600 605
refl 577
law 607
subst 580 576 473 606 608
+ 73 377
+ 259 515
= 610 611
spec 594 256 595
spec 612 280 613
subst 575 577 474 609 614
refl 571
law 616
subst 574 570 474 615 617
+ 73 328
+ 257 515
= 619 620
spec 594 254 595
spec 621 281 622
subst 569 571 475 618 623
refl 565
law 625
subst 568 564 475 624 626
+ 73 326
+ 292 515
= 628 629
spec 594 253 595
spec 630 282 631
subst 563 565 476 627 632
refl 559
law 634
subst 562 558 476 633 635
+ 260 1
+ 82 515
= 637 638
+ 73 5
+ 640 1
= 641 514
all 642
spec 23 83 119
spec 643 82 644
spec 639 283 645
subst 471 559 477 636 646
subst 471 477 417 557 647
refl 467
law 649
subst 470 466 417 648 650
+ 288 1
+ 287 637
= 652 653
+ 439 5
+ 655 1
= 656 440
all 657
spec 23 258 119
spec 658 274 659
spec 654 283 660
subst 414 467 418 651 661
subst 414 418 359 465 662
refl 410
law 664
subst 413 409 359 663 665
+ 289 1
+ 286 652
= 667 668
+ 382 5
+ 670 1
= 671 383
all 672
spec 23 257 119
spec 673 275 674
spec 669 283 675
subst 356 410 360 666 676
subst 356 360 309 408 677
refl 352
law 679
subst 355 351 309 678 680
+ 290 1
+ 285 667
= 682 683
+ 333 5
+ 685 1
= 686 334
all 687
spec 23 255 119
spec 688 276 689
spec 684 283 690
subst 307 352 310 681 691
subst 307 310 269 350 692
refl 302
law 694
subst 306 301 269 693 695
+ 291 1
+ 255 682
= 697 698
+ 285 5
+ 700 1
+ 285 8
= 701 702
all 703
spec 23 252 119
spec 704 277 705
spec 699 283 706
subst 300 302 270 696 707
+ 278 181
+ 291 244
= 710 697
= 244 1
+ 283 0
add0 283
law 714
+ 283 180
+ 298 243
+ 298 1
= 717 718
= 243 1
* 278 0
mul0 278
law 722
* 1 0
= 243 724
= 227 1
+ 258 83
+ 257 727
+ 255 728
+ 252 729
+ 82 730
+ 287 82
+ 286 732
+ 285 733
+ 255 734
+ 73 735
= 736 1
+ 82 729
+ 252 738
+ 73 734
+ 255 740
= 741 305
= 740 1
+ 82 728
+ 255 744
+ 73 733
+ 285 746
= 747 330
= 746 1
+ 82 727
+ 257 750
+ 73 732
+ 286 752
= 753 379
= 752 1
+ 82 83
+ 258 756
+ 73 82
+ 287 758
= 759 436
+ 1 73
= 515 761
spec 15 82 119
spec 762 83 763
refl 757
law 765
subst 760 756 274 764 766
+ 73 436
+ 287 515
= 768 769
spec 594 258 595
spec 770 83 771
subst 755 757 275 767 772
refl 751
law 774
subst 754 750 275 773 775
+ 73 379
+ 286 515
= 777 778
spec 594 257 595
spec 779 727 780
subst 749 751 276 776 781
refl 745
law 783
subst 748 744 276 782 784
+ 73 330
+ 285 515
= 786 787
spec 594 255 595
spec 788 728 789
subst 743 745 277 785 790
refl 739
law 792
subst 742 738 277 791 793
+ 73 305
+ 255 515
= 795 796
spec 594 252 595
spec 797 729 798
subst 737 739 278 794 799
= 227 515
= 226 1
+ 252 255
+ 728 803
+ 255 285
+ 733 805
= 806 1
+ 255 727
+ 252 808
+ 257 809
+ 285 732
+ 255 811
+ 286 812
= 813 1
+ 257 808
+ 252 815
+ 286 811
+ 255 817
= 818 305
+ 286 330
+ 285 379
= 820 821
spec 387 255 388
spec 822 727 823
refl 816
law 825
subst 819 815 729 824 826
+ 286 305
+ 255 379
= 828 829
spec 387 252 388
spec 830 808 831
subst 814 816 730 827 832
+ 727 803
+ 257 834
+ 732 805
+ 286 836
= 837 379
= 836 1
+ 255 83
+ 252 840
+ 258 841
+ 285 82
+ 255 843
+ 287 844
= 845 1
+ 258 840
+ 252 847
+ 287 843
+ 255 849
= 850 305
+ 287 330
+ 285 436
= 852 853
spec 444 255 445
spec 854 83 855
refl 848
law 857
subst 851 847 808 856 858
+ 287 305
+ 255 436
= 860 861
spec 444 252 445
spec 862 840 863
subst 846 848 809 859 864
+ 83 803
+ 258 866
+ 82 805
+ 287 868
= 869 436
= 868 1
+ 83 255
+ 252 872
+ 82 285
+ 255 874
= 875 305
+ 1 82
= 511 877
spec 15 83 119
spec 878 255 879
refl 873
law 881
subst 876 872 840 880 882
+ 82 305
+ 255 511
= 884 885
spec 518 252 519
spec 886 255 887
subst 871 873 841 883 888
refl 867
law 890
subst 870 866 841 889 891
+ 732 1
+ 287 511
= 893 894
spec 658 83 659
spec 895 803 896
subst 839 867 842 892 897
subst 839 842 809 865 898
refl 835
law 900
subst 838 834 809 899 901
+ 733 1
+ 286 893
= 903 904
spec 673 727 674
spec 905 803 906
subst 807 835 810 902 907
subst 807 810 730 833 908
+ 728 86
+ 733 225
= 911 903
= 225 1
+ 255 252
+ 1 285
= 330 915
spec 15 255 119
spec 916 252 917
+ 255 85
+ 285 84
= 920 330
= 78 253
spec 57 75 119
spec 922 1 923
refl 919
law 925
subst 921 85 252 924 926
+ 1 84
= 225 928
* 1 120
= 121 930
spec 57 77 119
spec 931 5 932
refl 86
law 934
subst 929 84 255 933 935
subst 913 919 914 927 936
subst 913 914 803 918 937
refl 910
law 939
subst 912 86 803 938 940
+ 1 225
= 226 942
= 223 1
+ 257 258
+ 83 945
+ 286 287
+ 82 947
= 948 1
+ 83 258
+ 257 950
+ 82 287
+ 286 952
= 953 379
spec 878 258 879
refl 951
law 956
subst 954 950 727 955 957
+ 82 379
+ 286 511
= 959 960
spec 518 257 519
spec 961 258 962
subst 949 951 728 958 963
= 223 511
= 222 1
+ 258 257
+ 1 287
= 436 968
spec 15 258 119
spec 969 257 970
+ 258 105
+ 287 221
= 973 436
spec 931 17 932
refl 972
law 976
subst 974 105 257 975 977
+ 1 221
= 222 979
spec 922 97 923
refl 106
law 982
subst 980 104 258 981 983
subst 966 972 967 978 984
subst 966 967 945 971 985
refl 107
law 987
subst 965 106 945 986 988
subst 944 946 728 964 989
refl 108
law 991
subst 943 107 728 990 992
subst 802 910 804 941 993
subst 802 804 730 909 994
refl 109
law 996
subst 801 108 730 995 997
subst 726 731 278 800 998
refl 180
law 1000
subst 725 109 278 999 1001
subst 720 721 0 723 1002
refl 716
law 1004
subst 719 180 0 1003 1005
+ 1 243
= 244 1007
= 242 1
* 283 45
* 298 45
= 1011 1
* 253 45
* 282 45
+ 1013 1014
* 292 45
* 297 45
+ 1016 1017
= 1018 1
+ 253 1014
+ 292 1017
= 1021 326
= 1017 1
* 254 45
* 281 45
+ 1024 1025
* 257 45
* 296 45
+ 1027 1028
= 1029 1
+ 254 1025
+ 257 1028
= 1032 328
= 1028 1
* 256 45
* 280 45
+ 1035 1036
* 259 45
* 295 45
+ 1038 1039
= 1040 1
+ 256 1036
+ 259 1039
= 1043 377
= 1039 1
* 279 45
+ 1038 1046
* 293 45
* 294 45
+ 1048 1049
= 1050 1
+ 259 1046
+ 293 1049
= 1053 507
= 1049 1
* 74 45
* 73 45
+ 1056 1057
* 83 45
* 75 45
+ 1059 1060
= 1061 1
+ 74 1057
+ 83 1060
= 1064 509
spec 47 73 119
refl 1063
law 1067
subst 1065 1057 73 1066 1068
+ 1 1060
= 1061 1070
spec 47 74 119
refl 1058
law 1073
subst 1071 1056 74 1072 1074
subst 1062 1063 279 1069 1075
* 294 1
* 83 1
+ 1078 85
= 1077 1079
+ 82 5
* 1081 1
* 82 1
+ 1083 50
= 1082 1084
all 1085
spec 71 74 119
spec 1086 73 1087
spec 1080 45 1088
subst 1055 1058 279 1076 1089
refl 1052
law 1091
subst 1054 1046 279 1090 1092
+ 1 1049
= 1050 1094
spec 47 259 119
refl 1047
law 1097
subst 1095 1038 259 1096 1098
subst 1051 1052 280 1093 1099
* 295 1
* 293 1
+ 1102 1077
= 1101 1103
* 83 136
+ 1105 5
* 1106 1
* 1105 1
+ 1108 50
= 1107 1109
all 1110
spec 71 259 119
spec 1111 279 1112
spec 1104 45 1113
subst 1045 1047 280 1100 1114
refl 1042
law 1116
subst 1044 1036 280 1115 1117
+ 1 1039
= 1040 1119
spec 47 256 119
refl 1037
law 1122
subst 1120 1035 256 1121 1123
subst 1041 1042 281 1118 1124
* 296 1
* 259 1
+ 1127 1101
= 1126 1128
+ 293 5
* 1130 1
+ 1102 50
= 1131 1132
all 1133
spec 71 256 119
spec 1134 280 1135
spec 1129 45 1136
subst 1034 1037 281 1125 1137
refl 1031
law 1139
subst 1033 1025 281 1138 1140
+ 1 1028
= 1029 1142
spec 47 254 119
refl 1026
law 1145
subst 1143 1024 254 1144 1146
subst 1030 1031 282 1141 1147
* 297 1
* 257 1
+ 1150 1126
= 1149 1151
+ 286 5
* 1153 1
* 286 1
+ 1155 50
= 1154 1156
all 1157
spec 71 254 119
spec 1158 281 1159
spec 1152 45 1160
subst 1023 1026 282 1148 1161
refl 1020
law 1163
subst 1022 1014 282 1162 1164
+ 1 1017
= 1018 1166
spec 47 253 119
refl 1015
law 1169
subst 1167 1013 253 1168 1170
subst 1019 1020 283 1165 1171
* 298 1
* 292 1
+ 1174 1149
= 1173 1175
* 17 136
+ 1177 5
* 1178 1
* 1177 1
+ 1180 50
= 1179 1181
all 1182
spec 71 253 119
spec 1183 282 1184
spec 1176 45 1185
subst 1012 1015 283 1172 1186
= 242 46
= 234 1
+ 259 74
+ 256 1190
+ 254 1191
+ 253 1192
+ 73 1193
+ 293 83
+ 259 1195
+ 257 1196
+ 292 1197
+ 75 1198
= 1199 1
+ 73 1192
+ 253 1201
+ 75 1197
+ 292 1203
= 1204 326
= 1203 1
+ 73 1191
+ 254 1207
+ 75 1196
+ 257 1209
= 1210 328
= 1209 1
+ 73 1190
+ 256 1213
+ 75 1195
+ 259 1215
= 1216 377
= 1215 1
+ 73 74
+ 259 1219
+ 75 83
+ 293 1221
= 1222 507
+ 1 75
= 591 1224
spec 15 73 119
spec 1225 74 1226
refl 1220
law 1228
subst 1223 1219 279 1227 1229
+ 75 507
+ 293 591
= 1231 1232
+ 77 8
+ 77 1
+ 5 1235
= 1234 1236
all 1237
spec 34 73 119
spec 1238 259 1239
spec 1233 74 1240
subst 1218 1220 280 1230 1241
refl 1214
law 1243
subst 1217 1213 280 1242 1244
+ 75 377
+ 259 591
= 1246 1247
spec 1238 256 1239
spec 1248 1190 1249
subst 1212 1214 281 1245 1250
refl 1208
law 1252
subst 1211 1207 281 1251 1253
+ 75 328
+ 257 591
= 1255 1256
spec 1238 254 1239
spec 1257 1191 1258
subst 1206 1208 282 1254 1259
refl 1202
law 1261
subst 1205 1201 282 1260 1262
+ 75 326
+ 292 591
= 1264 1265
spec 1238 253 1239
spec 1266 1192 1267
subst 1200 1202 283 1263 1268
= 234 591
= 233 1
+ 253 254
+ 1191 1272
+ 292 257
+ 1196 1274
= 1275 1
+ 254 1190
+ 253 1277
+ 256 1278
+ 257 1195
+ 292 1280
+ 259 1281
= 1282 1
+ 256 1277
+ 253 1284
+ 259 1280
+ 292 1286
= 1287 326
+ 259 328
+ 257 377
= 1289 1290
+ 293 8
+ 5 507
= 1292 1293
all 1294
spec 34 256 119
spec 1295 254 1296
spec 1291 1190 1297
refl 1285
law 1299
subst 1288 1284 1192 1298 1300
+ 259 326
+ 292 377
= 1302 1303
spec 1295 253 1296
spec 1304 1277 1305
subst 1283 1285 1193 1301 1306
+ 1190 1272
+ 256 1308
+ 1195 1274
+ 259 1310
= 1311 377
= 1310 1
+ 254 74
+ 253 1314
+ 259 1315
+ 257 83
+ 292 1317
+ 293 1318
= 1319 1
+ 259 1314
+ 253 1321
+ 293 1317
+ 292 1323
= 1324 326
+ 293 328
+ 257 507
= 1326 1327
+ 1105 8
+ 1105 1
+ 5 1330
= 1329 1331
all 1332
spec 34 259 119
spec 1333 254 1334
spec 1328 74 1335
refl 1322
law 1337
subst 1325 1321 1277 1336 1338
+ 293 326
+ 292 507
= 1340 1341
spec 1333 253 1334
spec 1342 1314 1343
subst 1320 1322 1278 1339 1344
+ 74 1272
+ 259 1346
+ 83 1274
+ 293 1348
= 1349 507
= 1348 1
+ 74 254
+ 253 1352
+ 83 257
+ 292 1354
= 1355 326
+ 1 83
= 509 1357
spec 15 74 119
spec 1358 254 1359
refl 1353
law 1361
subst 1356 1352 1314 1360 1362
+ 83 326
+ 292 509
= 1364 1365
+ 82 8
+ 5 511
= 1367 1368
all 1369
spec 34 74 119
spec 1370 253 1371
spec 1366 254 1372
subst 1351 1353 1315 1363 1373
refl 1347
law 1375
subst 1350 1346 1315 1374 1376
+ 1195 1
+ 293 509
= 1378 1379
+ 1106 1
= 1381 1329
all 1382
spec 23 259 119
spec 1383 74 1384
spec 1380 1272 1385
subst 1313 1347 1316 1377 1386
subst 1313 1316 1278 1345 1387
refl 1309
law 1389
subst 1312 1308 1278 1388 1390
+ 1196 1
+ 259 1378
= 1392 1393
+ 1130 1
= 1395 1292
all 1396
spec 23 256 119
spec 1397 1190 1398
spec 1394 1272 1399
subst 1276 1309 1279 1391 1400
subst 1276 1279 1193 1307 1401
+ 1191 79
+ 1196 232
= 1404 1392
= 232 1
+ 254 253
+ 1 257
= 328 1408
spec 15 254 119
spec 1409 253 1410
+ 254 78
+ 257 125
= 1413 328
spec 931 1 932
refl 1412
law 1416
subst 1414 78 253 1415 1417
+ 1 125
= 232 1419
spec 922 5 923
refl 79
law 1422
subst 1420 76 254 1421 1423
subst 1406 1412 1407 1418 1424
subst 1406 1407 1272 1411 1425
refl 1403
law 1427
subst 1405 79 1272 1426 1428
+ 1 232
= 233 1430
= 231 1
+ 256 259
+ 74 1433
+ 259 293
+ 83 1435
= 1436 1
+ 74 259
+ 256 1438
+ 83 293
+ 259 1440
= 1441 377
spec 1358 259 1359
refl 1439
law 1444
subst 1442 1438 1190 1443 1445
+ 83 377
+ 259 509
= 1447 1448
spec 1370 256 1371
spec 1449 259 1450
subst 1437 1439 1191 1446 1451
= 231 509
= 230 1
+ 259 256
+ 1 293
= 507 1456
spec 15 259 119
spec 1457 256 1458
+ 259 99
+ 293 98
= 1461 507
spec 922 17 923
refl 1460
law 1464
subst 1462 99 256 1463 1465
+ 1 98
= 230 1467
spec 931 97 932
refl 100
law 1470
subst 1468 98 259 1469 1471
subst 1454 1460 1455 1466 1472
subst 1454 1455 1433 1459 1473
refl 101
law 1475
subst 1453 100 1433 1474 1476
subst 1432 1434 1191 1452 1477
refl 102
law 1479
subst 1431 101 1191 1478 1480
subst 1271 1403 1273 1429 1481
subst 1271 1273 1193 1402 1482
refl 103
law 1484
subst 1270 102 1193 1483 1485
subst 1189 1194 283 1269 1486
refl 179
law 1488
subst 1188 103 283 1487 1489
subst 1009 1010 283 1187 1490
subst 1008 179 283 1491 247
subst 712 716 713 1006 1492
subst 712 713 283 715 1493
refl 709
law 1495
subst 711 181 283 1494 1496
+ 1 244
= 271 1498
= 198 1
= 198 515
= 197 1
+ 255 945
+ 252 1503
+ 83 1504
+ 285 947
+ 255 1506
+ 82 1507
= 1508 1
+ 83 1503
+ 252 1510
+ 82 1506
+ 255 1512
= 1513 305
= 1512 1
+ 255 946
+ 285 948
= 1517 330
refl 1516
law 1519
subst 1518 946 728 964 1520
+ 82 330
+ 285 511
= 1522 1523
spec 518 255 519
spec 1524 945 1525
subst 1515 1516 729 1521 1526
refl 1511
law 1528
subst 1514 1510 729 1527 1529
spec 886 1503 887
subst 1509 1511 730 1530 1531
= 197 511
= 196 1
+ 255 257
+ 252 258
+ 1535 1536
+ 285 286
+ 255 287
+ 1538 1539
= 1540 1
+ 252 945
+ 255 1542
+ 285 305
+ 255 330
= 1544 1545
spec 338 252 339
spec 1546 945 1547
+ 257 1536
+ 255 1549
+ 286 1539
+ 285 1551
= 1552 330
spec 830 258 831
refl 1550
law 1555
subst 1553 1549 1542 1554 1556
+ 1538 1
= 1558 821
spec 688 257 689
spec 1559 1536 1560
subst 1541 1550 1543 1557 1561
subst 1541 1543 1504 1548 1562
+ 1535 173
+ 1538 195
= 1565 1558
= 195 1
+ 1 97
* 75 1568
+ 5 74
* 77 1570
= 1571 1
+ 85 104
+ 84 220
= 1574 1
+ 252 104
+ 255 220
= 1577 305
refl 1576
law 1579
subst 1578 104 258 981 1580
+ 1 220
= 1574 1582
refl 1573
law 1584
subst 1583 85 252 924 1585
subst 1575 1576 1536 1581 1586
* 77 8
+ 84 78
= 1588 1589
* 120 8
+ 125 121
= 1591 1592
all 1593
spec 65 75 119
spec 1594 1 1595
spec 1590 97 1596
subst 1572 1573 1536 1587 1597
= 195 78
+ 74 1
+ 1 74
= 1600 1601
spec 15 97 119
spec 1602 1 1603
refl 173
law 1605
subst 1599 167 1568 1604 1606
subst 1567 1569 1536 1598 1607
refl 1564
law 1609
subst 1566 173 1536 1608 1610
+ 1 195
= 196 1612
= 157 1
+ 5 17
* 77 1615
+ 17 97
* 120 1617
= 1618 1
+ 84 105
+ 224 221
= 1621 1
+ 255 105
+ 285 221
= 1624 330
refl 1623
law 1626
subst 1625 105 257 975 1627
= 1621 979
refl 1620
law 1630
subst 1629 84 255 933 1631
subst 1622 1623 1535 1628 1632
* 120 25
+ 224 121
= 1634 1635
* 136 8
+ 141 137
= 1637 1638
all 1639
spec 65 77 119
spec 1640 5 1641
spec 1636 17 1642
subst 1619 1620 1535 1633 1643
= 157 121
= 167 1568
spec 15 17 119
spec 1646 5 1647
refl 172
law 1649
subst 1645 18 1615 1648 1650
subst 1614 1616 1535 1644 1651
refl 174
law 1653
subst 1613 172 1535 1652 1654
subst 1534 1564 1537 1611 1655
subst 1534 1537 1504 1563 1656
refl 175
law 1658
subst 1533 174 1504 1657 1659
subst 1502 1505 730 1532 1660
refl 176
law 1662
subst 1501 175 730 1661 1663
subst 1500 731 278 800 1664
refl 239
law 1666
subst 1499 176 278 1665 1667
subst 273 709 284 1497 1668
subst 273 284 270 708 1669
subst 272 239 270 1670 1667
+ 283 278
+ 298 291
= 1673 1
+ 252 268
+ 253 1675
+ 292 305
+ 255 326
= 1677 1678
+ 1177 8
+ 1177 1
+ 5 1681
= 1680 1682
all 1683
spec 34 253 119
spec 1684 252 1685
spec 1679 268 1686
+ 282 278
+ 253 1688
+ 297 291
+ 292 1690
= 1691 326
= 1690 1
+ 252 267
+ 254 1694
+ 257 305
+ 255 328
= 1696 1697
+ 286 8
+ 5 379
= 1699 1700
all 1701
spec 34 254 119
spec 1702 252 1703
spec 1698 267 1704
+ 281 278
+ 254 1706
+ 296 291
+ 257 1708
= 1709 328
= 1708 1
+ 255 265
+ 252 1712
+ 256 1713
+ 285 316
+ 255 1715
+ 259 1716
= 1717 1
+ 256 1712
+ 252 1719
+ 259 1715
+ 255 1721
= 1722 305
+ 259 330
+ 285 377
= 1724 1725
spec 1295 255 1296
spec 1726 265 1727
refl 1720
law 1729
subst 1723 1719 267 1728 1730
+ 259 305
+ 255 377
= 1732 1733
spec 1295 252 1296
spec 1734 1712 1735
subst 1718 1720 1694 1731 1736
+ 280 278
+ 256 1738
+ 295 291
+ 259 1740
= 1741 377
= 1740 1
+ 258 262
+ 257 1744
+ 255 1745
+ 252 1746
+ 259 1747
+ 287 313
+ 286 1749
+ 285 1750
+ 255 1751
+ 293 1752
= 1753 1
+ 259 1746
+ 252 1755
+ 293 1751
+ 255 1757
= 1758 305
= 1757 1
+ 259 1745
+ 255 1761
+ 293 1750
+ 285 1763
= 1764 330
= 1763 1
+ 259 1744
+ 257 1767
+ 293 1749
+ 286 1769
= 1770 379
+ 293 436
+ 287 507
= 1772 1773
spec 1333 258 1334
spec 1774 262 1775
refl 1768
law 1777
subst 1771 1767 264 1776 1778
+ 293 379
+ 286 507
= 1780 1781
spec 1333 257 1334
spec 1782 1744 1783
subst 1766 1768 265 1779 1784
refl 1762
law 1786
subst 1765 1761 265 1785 1787
+ 293 330
+ 285 507
= 1789 1790
spec 1333 255 1334
spec 1791 1745 1792
subst 1760 1762 1712 1788 1793
refl 1756
law 1795
subst 1759 1755 1712 1794 1796
+ 293 305
+ 255 507
= 1798 1799
spec 1333 252 1334
spec 1800 1746 1801
subst 1754 1756 1713 1797 1802
+ 279 278
+ 259 1804
+ 294 291
+ 293 1806
= 1807 507
= 1806 1
+ 258 261
+ 257 1810
+ 255 1811
+ 252 1812
+ 74 1813
+ 287 312
+ 286 1815
+ 285 1816
+ 255 1817
+ 83 1818
= 1819 1
+ 74 1812
+ 252 1821
+ 83 1817
+ 255 1823
= 1824 305
= 1823 1
+ 74 1811
+ 255 1827
+ 83 1816
+ 285 1829
= 1830 330
= 1829 1
+ 74 1810
+ 257 1833
+ 83 1815
+ 286 1835
= 1836 379
+ 83 436
+ 287 509
= 1838 1839
spec 1370 258 1371
spec 1840 261 1841
refl 1834
law 1843
subst 1837 1833 1744 1842 1844
+ 83 379
+ 286 509
= 1846 1847
spec 1370 257 1371
spec 1848 1810 1849
subst 1832 1834 1745 1845 1850
refl 1828
law 1852
subst 1831 1827 1745 1851 1853
+ 83 330
+ 285 509
= 1855 1856
spec 1370 255 1371
spec 1857 1811 1858
subst 1826 1828 1746 1854 1859
refl 1822
law 1861
subst 1825 1821 1746 1860 1862
+ 83 305
+ 255 509
= 1864 1865
spec 1370 252 1371
spec 1866 1812 1867
subst 1820 1822 1747 1863 1868
+ 73 278
+ 74 1870
+ 75 291
+ 83 1872
= 1873 509
= 1872 1
+ 73 277
+ 252 1876
+ 75 290
+ 255 1878
= 1879 305
= 1878 1
+ 73 276
+ 255 1882
+ 75 289
+ 285 1884
= 1885 330
= 1884 1
+ 73 275
+ 257 1888
+ 75 288
+ 286 1890
= 1891 379
= 1890 1
+ 73 274
+ 258 1894
+ 75 260
+ 287 1896
= 1897 436
= 1896 1
+ 83 758
+ 75 73
+ 82 1901
= 1902 511
spec 1225 82 1226
refl 1900
law 1905
subst 1903 758 260 1904 1906
+ 75 511
+ 82 591
= 1908 1909
spec 1238 83 1239
spec 1910 82 1911
subst 1899 1900 261 1907 1912
refl 1895
law 1914
subst 1898 1894 261 1913 1915
+ 75 436
+ 287 591
= 1917 1918
spec 1238 258 1239
spec 1919 274 1920
subst 1893 1895 1810 1916 1921
refl 1889
law 1923
subst 1892 1888 1810 1922 1924
+ 75 379
+ 286 591
= 1926 1927
spec 1238 257 1239
spec 1928 275 1929
subst 1887 1889 1811 1925 1930
refl 1883
law 1932
subst 1886 1882 1811 1931 1933
+ 75 330
+ 285 591
= 1935 1936
spec 1238 255 1239
spec 1937 276 1938
subst 1881 1883 1812 1934 1939
refl 1877
law 1941
subst 1880 1876 1812 1940 1942
+ 75 305
+ 255 591
= 1944 1945
spec 1238 252 1239
spec 1946 277 1947
subst 1875 1877 1813 1943 1948
refl 1871
law 1950
subst 1874 1870 1813 1949 1951
+ 294 1
+ 83 591
= 1953 1954
+ 1081 1
= 1956 1367
all 1957
spec 23 74 119
spec 1958 73 1959
spec 1955 278 1960
subst 1809 1871 1814 1952 1961
subst 1809 1814 1747 1869 1962
refl 1805
law 1964
subst 1808 1804 1747 1963 1965
+ 295 1
+ 293 1953
= 1967 1968
spec 1383 279 1384
spec 1969 278 1970
subst 1743 1805 1748 1966 1971
subst 1743 1748 1713 1803 1972
refl 1739
law 1974
subst 1742 1738 1713 1973 1975
+ 296 1
+ 259 1967
= 1977 1978
spec 1397 280 1398
spec 1979 278 1980
subst 1711 1739 1714 1976 1981
subst 1711 1714 1694 1737 1982
refl 1707
law 1984
subst 1710 1706 1694 1983 1985
+ 297 1
+ 257 1977
= 1987 1988
+ 1153 1
= 1990 1699
all 1991
spec 23 254 119
spec 1992 281 1993
spec 1989 278 1994
subst 1693 1707 1695 1986 1995
subst 1693 1695 1675 1705 1996
refl 1689
law 1998
subst 1692 1688 1675 1997 1999
+ 292 1987
= 718 2001
+ 1178 1
= 2003 1680
all 2004
spec 23 253 119
spec 2005 282 2006
spec 2002 278 2007
subst 1674 1689 1676 2000 2008
subst 1674 1676 270 1687 2009
+ 283 184
+ 298 236
= 2012 718
= 236 1
+ 278 0
add0 278
law 2016
+ 278 183
+ 291 235
= 2019 697
= 235 1
* 283 0
mul0 283
law 2023
= 235 724
refl 183
law 2026
subst 2025 103 283 1487 2027
subst 2021 2022 0 2024 2028
refl 2018
law 2030
subst 2020 183 0 2029 2031
+ 1 235
= 236 2033
= 228 1
* 278 45
* 291 45
= 2037 1
* 252 45
* 277 45
+ 2039 2040
* 255 45
* 290 45
+ 2042 2043
= 2044 1
+ 252 2040
+ 255 2043
= 2047 305
= 2043 1
* 276 45
+ 2042 2050
* 285 45
* 289 45
+ 2052 2053
= 2054 1
+ 255 2050
+ 285 2053
= 2057 330
= 2053 1
* 275 45
+ 1027 2060
* 286 45
* 288 45
+ 2062 2063
= 2064 1
+ 257 2060
+ 286 2063
= 2067 379
= 2063 1
* 258 45
* 274 45
+ 2070 2071
* 287 45
* 260 45
+ 2073 2074
= 2075 1
+ 258 2071
+ 287 2074
= 2078 436
= 2074 1
* 82 45
+ 1059 2081
+ 2081 1057
= 2083 1
+ 83 2081
+ 82 1057
= 2086 511
spec 47 82 119
refl 2085
law 2089
subst 2087 2081 82 2088 2090
+ 1 1057
= 2083 2092
spec 47 83 119
refl 2082
law 2095
subst 2093 1059 83 2094 2096
subst 2084 2085 274 2091 2097
* 260 1
* 73 1
+ 1083 2100
= 2099 2101
* 640 1
+ 2100 50
= 2103 2104
all 2105
spec 71 83 119
spec 2106 82 2107
spec 2102 45 2108
subst 2080 2082 274 2098 2109
refl 2077
law 2111
subst 2079 2071 274 2110 2112
+ 1 2074
= 2075 2114
spec 47 258 119
refl 2072
law 2117
subst 2115 2070 258 2116 2118
subst 2076 2077 275 2113 2119
* 288 1
* 287 1
+ 2122 2099
= 2121 2123
* 655 1
* 439 1
+ 2126 50
= 2125 2127
all 2128
spec 71 258 119
spec 2129 274 2130
spec 2124 45 2131
subst 2069 2072 275 2120 2132
refl 2066
law 2134
subst 2068 2060 275 2133 2135
+ 1 2063
= 2064 2137
spec 47 257 119
refl 2061
law 2140
subst 2138 1027 257 2139 2141
subst 2065 2066 276 2136 2142
* 289 1
+ 1155 2121
= 2144 2145
* 670 1
* 382 1
+ 2148 50
= 2147 2149
all 2150
spec 71 257 119
spec 2151 275 2152
spec 2146 45 2153
subst 2059 2061 276 2143 2154
refl 2056
law 2156
subst 2058 2050 276 2155 2157
+ 1 2053
= 2054 2159
spec 47 255 119
refl 2051
law 2162
subst 2160 2042 255 2161 2163
subst 2055 2056 277 2158 2164
* 290 1
* 285 1
+ 2167 2144
= 2166 2168
* 685 1
* 333 1
+ 2171 50
= 2170 2172
all 2173
spec 71 255 119
spec 2174 276 2175
spec 2169 45 2176
subst 2049 2051 277 2165 2177
refl 2046
law 2179
subst 2048 2040 277 2178 2180
+ 1 2043
= 2044 2182
spec 47 252 119
refl 2041
law 2185
subst 2183 2039 252 2184 2186
subst 2045 2046 278 2181 2187
* 291 1
* 255 1
+ 2190 2166
= 2189 2191
* 700 1
+ 2167 50
= 2193 2194
all 2195
spec 71 252 119
spec 2196 277 2197
spec 2192 45 2198
subst 2038 2041 278 2188 2199
= 228 46
refl 182
law 2202
subst 2201 109 278 999 2203
subst 2035 2036 278 2200 2204
refl 184
law 2206
subst 2034 182 278 2205 2207
subst 2014 2018 2015 2032 2208
subst 2014 2015 278 2017 2209
refl 2011
law 2211
subst 2013 184 278 2210 2212
+ 1 236
= 237 2214
= 193 1
= 193 591
= 192 1
+ 254 1433
+ 253 2219
+ 74 2220
+ 257 1435
+ 292 2222
+ 83 2223
= 2224 1
+ 74 2219
+ 253 2226
+ 83 2222
+ 292 2228
= 2229 326
= 2228 1
+ 254 1434
+ 257 1436
= 2233 328
refl 2232
law 2235
subst 2234 1434 1191 1452 2236
+ 83 328
+ 257 509
= 2238 2239
spec 1370 254 1371
spec 2240 1433 2241
subst 2231 2232 1192 2237 2242
refl 2227
law 2244
subst 2230 2226 1192 2243 2245
spec 1366 2219 1372
subst 2225 2227 1193 2246 2247
= 192 509
= 191 1
+ 254 256
+ 253 259
+ 2251 2252
+ 257 259
+ 292 293
+ 2254 2255
= 2256 1
+ 253 1433
+ 254 2258
+ 257 326
+ 292 328
= 2260 2261
spec 1702 253 1703
spec 2262 1433 2263
+ 256 2252
+ 254 2265
+ 259 2255
+ 257 2267
= 2268 328
spec 1304 259 1305
refl 2266
law 2271
subst 2269 2265 2258 2270 2272
+ 2254 1
= 2274 1290
spec 1992 256 1993
spec 2275 2252 2276
subst 2257 2266 2259 2273 2277
subst 2257 2259 2220 2264 2278
+ 2251 168
+ 2254 190
= 2281 2274
= 190 1
* 77 1568
* 120 1570
= 2285 1
+ 78 98
+ 125 229
= 2288 1
+ 253 98
+ 292 229
= 2291 326
refl 2290
law 2293
subst 2292 98 259 1469 2294
+ 1 229
= 2288 2296
refl 2287
law 2298
subst 2297 78 253 1415 2299
subst 2289 2290 2252 2295 2300
spec 1640 1 1641
spec 1593 97 2302
subst 2286 2287 2252 2301 2303
= 190 121
refl 168
law 2306
subst 2305 167 1568 1604 2307
subst 2283 2284 2252 2304 2308
refl 2280
law 2310
subst 2282 168 2252 2309 2311
+ 1 190
= 191 2313
= 153 1
* 75 1615
* 77 1617
= 2317 1
+ 76 99
+ 105 98
= 2320 1
+ 254 99
+ 257 98
= 2323 328
refl 2322
law 2325
subst 2324 99 256 1463 2326
= 2320 1467
refl 2319
law 2329
subst 2328 76 254 1421 2330
subst 2321 2322 2251 2327 2331
* 77 25
+ 105 78
= 2333 2334
spec 1594 5 1595
spec 2335 17 2336
subst 2318 2319 2251 2332 2337
= 153 78
refl 166
law 2340
subst 2339 18 1615 1648 2341
subst 2315 2316 2251 2338 2342
refl 169
law 2344
subst 2314 166 2251 2343 2345
subst 2250 2280 2253 2312 2346
subst 2250 2253 2220 2279 2347
refl 170
law 2349
subst 2249 169 2220 2348 2350
subst 2218 2221 1193 2248 2351
refl 171
law 2353
subst 2217 170 1193 2352 2354
subst 2216 1194 283 1269 2355
refl 186
law 2357
subst 2215 171 283 2356 2358
subst 238 2011 1672 2213 2359
subst 238 1672 270 2010 2360
subst 238 270 239 1671 2361
subst 238 239 187 251 2362
mp 188 219 2363
intro 2364
+ 46 243
+ 228 724
= 2366 2367
= 1 234
subst 2369 103 109 119 1485
+ 182 180
refl 2371
law 2372
subst 2368 109 103 2370 2373
mp 185 2365 2374
mp 177 178 2375
intro 2376
mp 164 165 2377
intro 2378
mp 151 119 2379
intro 2380
gen 2381
mp 112 119 2382
intro 2383
dne 2384
mp 135 119 2385
intro 2386
gen 2387
mp 115 119 2388
intro 2389
dne 2390
intro 2391
mp 118 119 2392
+ 231 122
+ 75 2394
+ 223 126
+ 73 2396
= 2395 2397
imp 2398 90
all 2399
imp 2400 90
imp 2401 90
all 2402
imp 2403 90
* 136 83
+ 2405 229
+ 82 2406
+ 2407 138
+ 77 2408
* 120 83
* 136 74
+ 2410 2411
+ 73 2412
+ 2413 142
+ 75 2414
= 2409 2415
imp 2416 90
all 2417
imp 2418 90
imp 2419 90
all 2420
imp 2421 90
+ 74 17
* 77 2423
+ 2424 121
+ 231 2425
+ 75 2426
* 120 2423
+ 2428 78
+ 223 2429
+ 73 2430
= 2427 2431
imp 2432 90
all 2433
imp 2434 90
+ 97 5
spec 2420 2436 119
* 75 2436
+ 2438 2333
+ 101 2439
+ 73 2440
* 77 2436
* 75 25
+ 2442 2443
+ 107 2444
+ 82 2445
= 2441 2446
spec 2433 25 119
* 81 45
* 88 0
+ 2449 2450
* 88 45
* 81 0
+ 2452 2453
= 2451 2454
+ 2441 2454
+ 2446 2454
= 2456 2457
* 120 2436
+ 2424 2459
+ 231 2460
+ 75 2461
+ 2462 1
+ 2428 2442
+ 223 2464
+ 73 2465
+ 2466 1
= 2463 2467
= 2462 2466
imp 2468 2469
+ 83 97
* 120 2471
* 136 2423
+ 2472 2473
+ 2407 2474
+ 77 2475
+ 2476 1
= 2477 8
= 2476 5
imp 2478 2479
all 2480
spec 40 2441 119
spec 2481 2446 2482
spec 2470 2454 2483
mp 2458 2484 119
intro 2485
+ 82 225
+ 73 2487
* 2488 45
+ 83 232
+ 75 2490
* 2491 0
+ 2489 2492
+ 2462 2493
= 2494 1
+ 2446 2451
+ 2466 2493
= 2467 2497
* 2491 45
* 2488 0
+ 2499 2500
= 1 2501
refl 2451
law 2503
subst 2502 2451 2454 119 2504
refl 2457
law 2506
subst 2498 2454 2451 2505 2507
+ 2466 2501
= 1 2509
= 2509 1
+ 259 274
+ 258 2512
+ 257 2513
+ 256 2514
+ 255 2515
+ 252 2516
+ 254 279
+ 253 2518
+ 2517 2519
+ 293 260
+ 287 2521
+ 286 2522
+ 259 2523
+ 285 2524
+ 255 2525
+ 257 294
+ 292 2527
+ 2526 2528
= 2529 1
+ 2516 2519
+ 252 2531
+ 2525 2528
+ 255 2533
= 2534 305
= 2533 1
+ 2515 2519
+ 255 2537
+ 2524 2528
+ 285 2539
= 2540 330
= 2539 1
+ 254 265
+ 253 2543
+ 256 2544
+ 257 316
+ 292 2546
+ 259 2547
= 2548 1
+ 256 2543
+ 253 2550
+ 259 2546
+ 292 2552
= 2553 326
spec 1291 265 1297
refl 2551
law 2556
subst 2554 2550 308 2555 2557
spec 1304 2543 1305
subst 2549 2551 309 2558 2559
+ 2514 2519
+ 256 2561
+ 2523 2528
+ 259 2563
= 2564 377
= 2563 1
+ 254 264
+ 253 2567
+ 257 2568
+ 257 315
+ 292 2570
+ 286 2571
= 2572 1
+ 257 2567
+ 253 2574
+ 286 2570
+ 292 2576
= 2577 326
spec 396 264 397
refl 2575
law 2580
subst 2578 2574 2543 2579 2581
spec 405 2567 406
subst 2573 2575 2544 2582 2583
+ 2513 2519
+ 257 2585
+ 2522 2528
+ 286 2587
= 2588 379
= 2587 1
+ 254 263
+ 253 2591
+ 258 2592
+ 257 314
+ 292 2594
+ 287 2595
= 2596 1
+ 258 2591
+ 253 2598
+ 287 2594
+ 292 2600
= 2601 326
spec 453 263 454
refl 2599
law 2604
subst 2602 2598 2567 2603 2605
spec 462 2591 463
subst 2597 2599 2568 2606 2607
+ 2512 2519
+ 258 2609
+ 2521 2528
+ 287 2611
= 2612 436
= 2611 1
+ 254 262
+ 253 2615
+ 259 2616
+ 257 313
+ 292 2618
+ 293 2619
= 2620 1
+ 259 2615
+ 253 2622
+ 293 2618
+ 292 2624
= 2625 326
spec 1328 262 1335
refl 2623
law 2628
subst 2626 2622 2591 2627 2629
spec 1342 2615 1343
subst 2621 2623 2592 2630 2631
+ 274 2519
+ 259 2633
+ 260 2528
+ 293 2635
= 2636 507
= 2635 1
+ 254 472
+ 253 2639
+ 83 2640
+ 257 478
+ 292 2642
+ 82 2643
= 2644 1
+ 83 2639
+ 253 2646
+ 82 2642
+ 292 2648
= 2649 326
= 2648 1
+ 254 503
+ 257 505
= 2653 328
refl 2652
law 2655
subst 2654 503 262 521 2656
spec 545 472 546
subst 2651 2652 2615 2657 2658
refl 2647
law 2660
subst 2650 2646 2615 2659 2661
spec 554 2639 555
subst 2645 2647 2616 2662 2663
+ 82 2519
+ 83 2665
+ 73 2528
+ 82 2667
= 2668 511
= 2667 1
+ 82 2518
+ 253 2671
+ 73 2527
+ 292 2673
= 2674 326
= 2673 1
+ 254 582
+ 257 584
= 2678 328
refl 2677
law 2680
subst 2679 582 472 597 2681
spec 621 279 622
subst 2676 2677 2639 2682 2683
refl 2672
law 2685
subst 2675 2671 2639 2684 2686
spec 630 2518 631
subst 2670 2672 2640 2687 2688
refl 2666
law 2690
subst 2669 2665 2640 2689 2691
spec 639 2519 645
subst 2638 2666 2641 2692 2693
subst 2638 2641 2616 2664 2694
refl 2634
law 2696
subst 2637 2633 2616 2695 2697
+ 2521 1
+ 293 637
= 2699 2700
spec 1383 274 1384
spec 2701 2519 2702
subst 2614 2634 2617 2698 2703
subst 2614 2617 2592 2632 2704
refl 2610
law 2706
subst 2613 2609 2592 2705 2707
+ 2522 1
+ 287 2699
= 2709 2710
spec 658 2512 659
spec 2711 2519 2712
subst 2590 2610 2593 2708 2713
subst 2590 2593 2568 2608 2714
refl 2586
law 2716
subst 2589 2585 2568 2715 2717
+ 2523 1
+ 286 2709
= 2719 2720
spec 673 2513 674
spec 2721 2519 2722
subst 2566 2586 2569 2718 2723
subst 2566 2569 2544 2584 2724
refl 2562
law 2726
subst 2565 2561 2544 2725 2727
+ 2524 1
+ 259 2719
= 2729 2730
spec 1397 2514 1398
spec 2731 2519 2732
subst 2542 2562 2545 2728 2733
subst 2542 2545 309 2560 2734
refl 2538
law 2736
subst 2541 2537 309 2735 2737
+ 2525 1
+ 285 2729
= 2739 2740
spec 688 2515 689
spec 2741 2519 2742
subst 2536 2538 310 2738 2743
subst 2536 310 269 350 2744
refl 2532
law 2746
subst 2535 2531 269 2745 2747
+ 2526 1
+ 255 2739
= 2749 2750
spec 704 2516 705
spec 2751 2519 2752
subst 2530 2532 270 2748 2753
+ 2517 2451
+ 2526 2501
= 2756 2749
= 2501 1
+ 2519 0
add0 2519
law 2760
+ 2519 2450
+ 2528 2500
+ 2528 1
= 2763 2764
= 2500 1
+ 255 274
+ 252 2767
* 2768 0
mul0 2768
law 2770
= 2500 724
= 2488 1
+ 82 841
+ 73 844
= 2775 1
+ 82 840
+ 252 2777
+ 73 843
+ 255 2779
= 2780 305
= 2779 1
+ 255 756
+ 285 758
= 2784 330
refl 2783
law 2786
subst 2785 756 274 764 2787
spec 788 83 789
subst 2782 2783 2767 2788 2789
refl 2778
law 2791
subst 2781 2777 2767 2790 2792
spec 797 840 798
subst 2776 2778 2768 2793 2794
= 2488 515
= 2487 1
= 2487 511
refl 87
law 2799
subst 2798 86 803 938 2800
subst 2797 866 841 889 2801
refl 88
law 2803
subst 2796 87 841 2802 2804
subst 2773 2774 2768 2795 2805
refl 2450
law 2807
subst 2772 88 2768 2806 2808
subst 2766 2769 0 2771 2809
refl 2762
law 2811
subst 2765 2450 0 2810 2812
+ 1 2500
= 2501 2814
= 2499 1
* 2519 45
* 2528 45
= 2818 1
* 2518 45
+ 1013 2820
* 2527 45
+ 1016 2822
= 2823 1
+ 253 2820
+ 292 2822
= 2826 326
= 2822 1
+ 1024 1046
+ 1027 1049
= 2830 1
+ 254 1046
+ 257 1049
= 2833 328
refl 2832
law 2835
subst 2834 1046 279 1090 2836
= 2830 1094
refl 2829
law 2839
subst 2838 1024 254 1144 2840
subst 2831 2832 2518 2837 2841
* 2527 1
+ 1150 1077
= 2843 2844
spec 1158 279 1159
spec 2845 45 2846
subst 2828 2829 2518 2842 2847
refl 2825
law 2849
subst 2827 2820 2518 2848 2850
+ 1 2822
= 2823 2852
refl 2821
law 2854
subst 2853 1013 253 1168 2855
subst 2824 2825 2519 2851 2856
* 2528 1
+ 1174 2843
= 2858 2859
spec 1183 2518 1184
spec 2860 45 2861
subst 2819 2821 2519 2857 2862
= 2499 46
= 2491 1
+ 73 1315
+ 75 1318
= 2867 1
+ 73 1314
+ 253 2869
+ 75 1317
+ 292 2871
= 2872 326
= 2871 1
+ 254 1219
+ 257 1221
= 2876 328
refl 2875
law 2878
subst 2877 1219 279 1227 2879
spec 1257 74 1258
subst 2874 2875 2518 2880 2881
refl 2870
law 2883
subst 2873 2869 2518 2882 2884
spec 1266 1314 1267
subst 2868 2870 2519 2885 2886
= 2491 591
= 2490 1
= 2490 509
refl 80
law 2891
subst 2890 79 1272 1426 2892
subst 2889 1346 1315 1374 2893
refl 81
law 2895
subst 2888 80 1315 2894 2896
subst 2865 2866 2519 2887 2897
refl 2449
law 2899
subst 2864 81 2519 2898 2900
subst 2816 2817 2519 2863 2901
subst 2815 2449 2519 2902 2504
subst 2758 2762 2759 2813 2903
subst 2758 2759 2519 2761 2904
refl 2755
law 2906
subst 2757 2451 2519 2905 2907
+ 1 2501
= 2509 2909
= 2466 1
+ 259 83
+ 258 2912
+ 257 2913
+ 256 2914
+ 255 2915
+ 252 2916
+ 82 2917
+ 293 82
+ 287 2919
+ 286 2920
+ 259 2921
+ 285 2922
+ 255 2923
+ 73 2924
= 2925 1
+ 82 2916
+ 252 2927
+ 73 2923
+ 255 2929
= 2930 305
= 2929 1
+ 82 2915
+ 255 2933
+ 73 2922
+ 285 2935
= 2936 330
= 2935 1
+ 82 2914
+ 256 2939
+ 73 2921
+ 259 2941
= 2942 377
= 2941 1
+ 82 2913
+ 257 2945
+ 73 2920
+ 286 2947
= 2948 379
= 2947 1
+ 82 2912
+ 258 2951
+ 73 2919
+ 287 2953
= 2954 436
= 2953 1
+ 259 756
+ 293 758
= 2958 507
refl 2957
law 2960
subst 2959 756 274 764 2961
spec 603 83 604
subst 2956 2957 2512 2962 2963
refl 2952
law 2965
subst 2955 2951 2512 2964 2966
spec 770 2912 771
subst 2950 2952 2513 2967 2968
refl 2946
law 2970
subst 2949 2945 2513 2969 2971
spec 779 2913 780
subst 2944 2946 2514 2972 2973
refl 2940
law 2975
subst 2943 2939 2514 2974 2976
spec 612 2914 613
subst 2938 2940 2515 2977 2978
refl 2934
law 2980
subst 2937 2933 2515 2979 2981
spec 788 2915 789
subst 2932 2934 2516 2982 2983
refl 2928
law 2985
subst 2931 2927 2516 2984 2986
spec 797 2916 798
subst 2926 2928 2517 2987 2988
= 2466 515
= 2465 1
+ 255 1433
+ 252 2992
+ 728 2993
+ 285 1435
+ 255 2995
+ 733 2996
= 2997 1
+ 256 2913
+ 255 2999
+ 252 3000
+ 257 3001
+ 259 2920
+ 285 3003
+ 255 3004
+ 286 3005
= 3006 1
+ 257 3000
+ 252 3008
+ 286 3004
+ 255 3010
= 3011 305
= 3010 1
+ 257 2999
+ 255 3014
+ 286 3003
+ 285 3016
= 3017 330
spec 381 2913 389
refl 3015
law 3020
subst 3018 3014 2915 3019 3021
spec 822 2999 823
subst 3013 3015 2916 3022 3023
refl 3009
law 3025
subst 3012 3008 2916 3024 3026
spec 830 3000 831
subst 3007 3009 2917 3027 3028
+ 727 2993
+ 257 3030
+ 732 2996
+ 286 3032
= 3033 379
= 3032 1
+ 256 2912
+ 255 3036
+ 252 3037
+ 258 3038
+ 259 2919
+ 285 3040
+ 255 3041
+ 287 3042
= 3043 1
+ 258 3037
+ 252 3045
+ 287 3041
+ 255 3047
= 3048 305
= 3047 1
+ 258 3036
+ 255 3051
+ 287 3040
+ 285 3053
= 3054 330
spec 438 2912 446
refl 3052
law 3057
subst 3055 3051 2999 3056 3058
spec 854 3036 855
subst 3050 3052 3000 3059 3060
refl 3046
law 3062
subst 3049 3045 3000 3061 3063
spec 862 3037 863
subst 3044 3046 3001 3064 3065
+ 83 2993
+ 258 3067
+ 82 2996
+ 287 3069
= 3070 436
= 3069 1
+ 83 2992
+ 252 3073
+ 82 2995
+ 255 3075
= 3076 305
= 3075 1
+ 83 1433
+ 255 3079
+ 82 1435
+ 285 3081
= 3082 330
= 3081 1
+ 83 259
+ 256 3085
+ 82 293
+ 259 3087
= 3088 377
spec 878 259 879
refl 3086
law 3091
subst 3089 3085 2912 3090 3092
spec 536 259 537
subst 3084 3086 3036 3093 3094
refl 3080
law 3096
subst 3083 3079 3036 3095 3097
spec 1524 1433 1525
subst 3078 3080 3037 3098 3099
refl 3074
law 3101
subst 3077 3073 3037 3100 3102
spec 886 2992 887
subst 3072 3074 3038 3103 3104
refl 3068
law 3106
subst 3071 3067 3038 3105 3107
spec 895 2993 896
subst 3035 3068 3039 3108 3109
subst 3035 3039 3001 3066 3110
refl 3031
law 3112
subst 3034 3030 3001 3111 3113
spec 905 2993 906
subst 2998 3031 3002 3114 3115
subst 2998 3002 2917 3029 3116
+ 728 2444
+ 733 2464
= 3119 903
= 2464 1
+ 255 259
+ 252 256
+ 3122 3123
+ 285 293
+ 3125 3122
= 3126 1
+ 252 1433
+ 255 3128
spec 1546 1433 1547
+ 259 3123
+ 255 3131
+ 293 3122
+ 285 3133
= 3134 330
= 3133 1
+ 252 1455
+ 293 259
+ 255 3138
= 3139 305
refl 3137
law 3141
subst 3140 1455 1433 1459 3142
spec 1800 256 1801
subst 3136 3137 3128 3143 3144
refl 3132
law 3146
subst 3135 3131 3128 3145 3147
+ 3125 1
= 3149 1790
spec 688 259 689
spec 3150 3123 3151
subst 3127 3132 3129 3148 3152
subst 3127 3129 2993 3130 3153
+ 3122 2443
+ 3125 2442
= 3156 3149
= 2442 1
+ 1 17
* 75 3159
+ 5 97
* 77 3161
= 3162 1
+ 85 99
+ 84 98
= 3165 1
+ 252 99
+ 255 98
= 3168 305
refl 3167
law 3170
subst 3169 99 256 1463 3171
= 3165 1467
refl 3164
law 3174
subst 3173 85 252 924 3175
subst 3166 3167 3123 3172 3176
spec 1590 17 1596
subst 3163 3164 3123 3177 3178
= 2442 78
spec 1646 1 1647
refl 2443
law 3182
subst 3180 25 3159 3181 3183
subst 3158 3160 3123 3179 3184
refl 3155
law 3186
subst 3157 2443 3123 3185 3187
+ 1 2442
= 2464 3189
= 2428 1
+ 17 74
* 120 3192
= 3193 1
+ 224 229
= 3195 1
+ 285 229
= 3197 330
refl 3168
law 3199
subst 3198 98 259 1469 3200
= 3195 2296
refl 3165
law 3203
subst 3202 84 255 933 3204
subst 3196 3168 3122 3201 3205
spec 1636 97 1642
subst 3194 3165 3122 3206 3207
= 2428 121
spec 1602 5 1603
refl 2442
law 3211
subst 3209 2436 3161 3210 3212
subst 3191 3162 3122 3208 3213
refl 2444
law 3215
subst 3190 2442 3122 3214 3216
subst 3121 3155 3124 3188 3217
subst 3121 3124 2993 3154 3218
refl 3118
law 3220
subst 3120 2444 2993 3219 3221
+ 1 2464
= 2465 3223
refl 2445
law 3225
subst 3224 107 728 990 3226
subst 2991 3118 2994 3222 3227
subst 2991 2994 2917 3117 3228
refl 2446
law 3230
subst 2990 2445 2917 3229 3231
subst 2911 2918 2517 2989 3232
refl 2496
law 3234
subst 2910 2446 2517 3233 3235
subst 2511 2755 2520 2908 3236
subst 2511 2520 270 2754 3237
subst 2510 2496 270 3238 3235
+ 258 280
+ 257 3240
+ 256 3241
+ 254 3242
+ 253 3243
+ 3244 2768
+ 287 295
+ 286 3246
+ 259 3247
+ 257 3248
+ 292 3249
+ 285 260
+ 255 3251
+ 3250 3252
= 3253 1
+ 3243 2768
+ 253 3255
+ 3249 3252
+ 292 3257
= 3258 326
= 3257 1
+ 3242 2768
+ 254 3261
+ 3248 3252
+ 257 3263
= 3264 328
= 3263 1
+ 3241 2768
+ 256 3267
+ 3247 3252
+ 259 3269
= 3270 377
= 3269 1
+ 255 264
+ 252 3273
+ 257 3274
+ 285 315
+ 255 3276
+ 286 3277
= 3278 1
+ 257 3273
+ 252 3280
+ 286 3276
+ 255 3282
= 3283 305
spec 822 264 823
refl 3281
law 3286
subst 3284 3280 1712 3285 3287
spec 830 3273 831
subst 3279 3281 1713 3288 3289
+ 3240 2768
+ 257 3291
+ 3246 3252
+ 286 3293
= 3294 379
= 3293 1
+ 255 263
+ 252 3297
+ 258 3298
+ 285 314
+ 255 3300
+ 287 3301
= 3302 1
+ 258 3297
+ 252 3304
+ 287 3300
+ 255 3306
= 3307 305
spec 854 263 855
refl 3305
law 3310
subst 3308 3304 3273 3309 3311
spec 862 3297 863
subst 3303 3305 3274 3312 3313
+ 280 2768
+ 258 3315
+ 295 3252
+ 287 3317
= 3318 436
= 3317 1
+ 255 262
+ 252 3321
+ 259 3322
+ 285 313
+ 255 3324
+ 293 3325
= 3326 1
+ 259 3321
+ 252 3328
+ 293 3324
+ 255 3330
= 3331 305
spec 1791 262 1792
refl 3329
law 3334
subst 3332 3328 3297 3333 3335
spec 1800 3321 1801
subst 3327 3329 3298 3336 3337
+ 279 2768
+ 259 3339
+ 294 3252
+ 293 3341
= 3342 507
= 3341 1
+ 255 261
+ 252 3345
+ 74 3346
+ 285 312
+ 255 3348
+ 83 3349
= 3350 1
+ 74 3345
+ 252 3352
+ 83 3348
+ 255 3354
= 3355 305
spec 1857 261 1858
refl 3353
law 3358
subst 3356 3352 3321 3357 3359
spec 1866 3345 1867
subst 3351 3353 3322 3360 3361
+ 73 2768
+ 74 3363
+ 75 3252
+ 83 3365
= 3366 509
= 3365 1
+ 73 2767
+ 252 3369
+ 75 3251
+ 255 3371
= 3372 305
= 3371 1
+ 255 1894
+ 285 1896
= 3376 330
refl 3375
law 3378
subst 3377 1894 261 1913 3379
spec 1937 274 1938
subst 3374 3375 3345 3380 3381
refl 3370
law 3383
subst 3373 3369 3345 3382 3384
spec 1946 2767 1947
subst 3368 3370 3346 3385 3386
refl 3364
law 3388
subst 3367 3363 3346 3387 3389
spec 1955 2768 1960
subst 3344 3364 3347 3390 3391
subst 3344 3347 3322 3362 3392
refl 3340
law 3394
subst 3343 3339 3322 3393 3395
spec 1969 2768 1970
subst 3320 3340 3323 3396 3397
subst 3320 3323 3298 3338 3398
refl 3316
law 3400
subst 3319 3315 3298 3399 3401
+ 3246 1
+ 287 1967
= 3403 3404
spec 658 280 659
spec 3405 2768 3406
subst 3296 3316 3299 3402 3407
subst 3296 3299 3274 3314 3408
refl 3292
law 3410
subst 3295 3291 3274 3409 3411
+ 3247 1
+ 286 3403
= 3413 3414
spec 673 3240 674
spec 3415 2768 3416
subst 3272 3292 3275 3412 3417
subst 3272 3275 1713 3290 3418
refl 3268
law 3420
subst 3271 3267 1713 3419 3421
+ 3248 1
+ 259 3413
= 3423 3424
spec 1397 3241 1398
spec 3425 2768 3426
subst 3266 3268 1714 3422 3427
subst 3266 1714 1694 1737 3428
refl 3262
law 3430
subst 3265 3261 1694 3429 3431
+ 3249 1
+ 257 3423
= 3433 3434
spec 1992 3242 1993
spec 3435 2768 3436
subst 3260 3262 1695 3432 3437
subst 3260 1695 1675 1705 3438
refl 3256
law 3440
subst 3259 3255 1675 3439 3441
+ 3250 1
+ 292 3433
= 3443 3444
spec 2005 3243 2006
spec 3445 2768 3446
subst 3254 3256 1676 3442 3447
subst 3254 1676 270 1687 3448
+ 3244 2454
+ 3250 2493
= 3451 3443
= 2493 1
+ 2768 0
add0 2768
law 3455
+ 2768 2453
+ 3252 2492
+ 3252 1
= 3458 3459
= 2492 1
* 2519 0
mul0 2519
law 3463
= 2492 724
refl 2453
law 3466
subst 3465 81 2519 2898 3467
subst 3461 3462 0 3464 3468
refl 3457
law 3470
subst 3460 2453 0 3469 3471
+ 1 2492
= 2493 3473
= 2489 1
* 2768 45
* 3252 45
= 3477 1
* 2767 45
+ 2039 3479
* 3251 45
+ 2042 3481
= 3482 1
+ 252 3479
+ 255 3481
= 3485 305
= 3481 1
+ 2042 2071
+ 2052 2074
= 3489 1
+ 255 2071
+ 285 2074
= 3492 330
refl 3491
law 3494
subst 3493 2071 274 2110 3495
= 3489 2114
refl 3488
law 3498
subst 3497 2042 255 2161 3499
subst 3490 3491 2767 3496 3500
* 3251 1
+ 2167 2099
= 3502 3503
spec 2174 274 2175
spec 3504 45 3505
subst 3487 3488 2767 3501 3506
refl 3484
law 3508
subst 3486 3479 2767 3507 3509
+ 1 3481
= 3482 3511
refl 3480
law 3513
subst 3512 2039 252 2184 3514
subst 3483 3484 2768 3510 3515
* 3252 1
+ 2190 3502
= 3517 3518
spec 2196 2767 2197
spec 3519 45 3520
subst 3478 3480 2768 3516 3521
= 2489 46
refl 2452
law 3524
subst 3523 88 2768 2806 3525
subst 3475 3476 2768 3522 3526
refl 2454
law 3528
subst 3474 2452 2768 3527 3529
subst 3453 3457 3454 3472 3530
subst 3453 3454 2768 3456 3531
refl 3450
law 3533
subst 3452 2454 2768 3532 3534
+ 1 2493
= 2494 3536
= 2462 1
+ 258 1190
+ 257 3539
+ 256 3540
+ 254 3541
+ 253 3542
+ 73 3543
+ 287 1195
+ 286 3545
+ 259 3546
+ 257 3547
+ 292 3548
+ 75 3549
= 3550 1
+ 73 3542
+ 253 3552
+ 75 3548
+ 292 3554
= 3555 326
= 3554 1
+ 73 3541
+ 254 3558
+ 75 3547
+ 257 3560
= 3561 328
= 3560 1
+ 73 3540
+ 256 3564
+ 75 3546
+ 259 3566
= 3567 377
= 3566 1
+ 73 3539
+ 257 3570
+ 75 3545
+ 286 3572
= 3573 379
= 3572 1
+ 258 1213
+ 287 1215
= 3577 436
refl 3576
law 3579
subst 3578 1213 280 1242 3580
spec 1919 1190 1920
subst 3575 3576 3240 3581 3582
refl 3571
law 3584
subst 3574 3570 3240 3583 3585
spec 1928 3539 1929
subst 3569 3571 3241 3586 3587
refl 3565
law 3589
subst 3568 3564 3241 3588 3590
spec 1248 3540 1249
subst 3563 3565 3242 3591 3592
refl 3559
law 3594
subst 3562 3558 3242 3593 3595
spec 1257 3541 1258
subst 3557 3559 3243 3596 3597
refl 3553
law 3599
subst 3556 3552 3243 3598 3600
spec 1266 3542 1267
subst 3551 3553 3244 3601 3602
= 2462 591
= 2461 1
+ 254 945
+ 253 3606
+ 1191 3607
+ 257 947
+ 292 3609
+ 1196 3610
= 3611 1
+ 254 3540
+ 253 3613
+ 256 3614
+ 257 3546
+ 292 3616
+ 259 3617
= 3618 1
+ 256 3613
+ 253 3620
+ 259 3616
+ 292 3622
= 3623 326
spec 1291 3540 1297
refl 3621
law 3626
subst 3624 3620 3542 3625 3627
spec 1304 3613 1305
subst 3619 3621 3543 3628 3629
+ 1190 3607
+ 256 3631
+ 1195 3610
+ 259 3633
= 3634 377
= 3633 1
+ 258 74
+ 257 3637
+ 254 3638
+ 253 3639
+ 259 3640
+ 287 83
+ 286 3642
+ 257 3643
+ 292 3644
+ 293 3645
= 3646 1
+ 259 3639
+ 253 3648
+ 293 3644
+ 292 3650
= 3651 326
= 3650 1
+ 259 3638
+ 254 3654
+ 293 3643
+ 257 3656
= 3657 328
= 3656 1
+ 259 3637
+ 257 3660
+ 293 3642
+ 286 3662
= 3663 379
spec 1774 74 1775
refl 3661
law 3666
subst 3664 3660 3539 3665 3667
spec 1782 3637 1783
subst 3659 3661 3540 3668 3669
refl 3655
law 3671
subst 3658 3654 3540 3670 3672
spec 1328 3638 1335
subst 3653 3655 3613 3673 3674
refl 3649
law 3676
subst 3652 3648 3613 3675 3677
spec 1342 3639 1343
subst 3647 3649 3614 3678 3679
+ 74 3607
+ 259 3681
+ 83 3610
+ 293 3683
= 3684 507
= 3683 1
+ 74 3606
+ 253 3687
+ 83 3609
+ 292 3689
= 3690 326
= 3689 1
+ 74 945
+ 254 3693
+ 83 947
+ 257 3695
= 3696 328
= 3695 1
+ 74 258
+ 257 3699
+ 83 287
+ 286 3701
= 3702 379
spec 1358 258 1359
refl 3700
law 3705
subst 3703 3699 3637 3704 3706
spec 1848 258 1849
subst 3698 3700 3638 3707 3708
refl 3694
law 3710
subst 3697 3693 3638 3709 3711
spec 2240 945 2241
subst 3692 3694 3639 3712 3713
refl 3688
law 3715
subst 3691 3687 3639 3714 3716
spec 1366 3606 1372
subst 3686 3688 3640 3717 3718
refl 3682
law 3720
subst 3685 3681 3640 3719 3721
spec 1380 3607 1385
subst 3636 3682 3641 3722 3723
subst 3636 3641 3614 3680 3724
refl 3632
law 3726
subst 3635 3631 3614 3725 3727
spec 1394 3607 1399
subst 3612 3632 3615 3728 3729
subst 3612 3615 3543 3630 3730
+ 1191 2439
+ 1196 2460
= 3733 1392
= 2460 1
+ 254 258
+ 253 257
+ 3736 3737
+ 257 287
+ 292 286
+ 3739 3740
= 3741 1
+ 253 945
+ 254 3743
spec 2262 945 2263
+ 258 3737
+ 254 3746
+ 287 3740
+ 257 3748
= 3749 328
= 3748 1
+ 253 967
+ 287 286
+ 292 3753
= 3754 326
refl 3752
law 3756
subst 3755 967 945 971 3757
spec 462 257 463
subst 3751 3752 3743 3758 3759
refl 3747
law 3761
subst 3750 3746 3743 3760 3762
+ 3739 1
= 3764 452
spec 1992 258 1993
spec 3765 3737 3766
subst 3742 3747 3744 3763 3767
subst 3742 3744 3607 3745 3768
+ 3736 2333
+ 3739 2459
= 3771 3764
= 2459 1
* 77 3159
* 120 3161
= 3775 1
+ 78 105
+ 125 221
= 3778 1
+ 253 105
+ 292 221
= 3781 326
refl 3780
law 3783
subst 3782 105 257 975 3784
= 3778 979
refl 3777
law 3787
subst 3786 78 253 1415 3788
subst 3779 3780 3737 3785 3789
spec 1593 17 2302
subst 3776 3777 3737 3790 3791
= 2459 121
refl 2333
law 3794
subst 3793 25 3159 3181 3795
subst 3773 3774 3737 3792 3796
refl 3770
law 3798
subst 3772 2333 3737 3797 3799
+ 1 2459
= 2460 3801
= 2424 1
* 75 3161
* 77 3192
= 3805 1
+ 76 104
+ 105 220
= 3808 1
+ 254 104
+ 257 220
= 3811 328
refl 3810
law 3813
subst 3812 104 258 981 3814
= 3808 1582
refl 3807
law 3817
subst 3816 76 254 1421 3818
subst 3809 3810 3736 3815 3819
spec 2335 97 2336
subst 3806 3807 3736 3820 3821
= 2424 78
refl 2438
law 3824
subst 3823 2436 3161 3210 3825
subst 3803 3804 3736 3822 3826
refl 2439
law 3828
subst 3802 2438 3736 3827 3829
subst 3735 3770 3738 3800 3830
subst 3735 3738 3607 3769 3831
refl 3732
law 3833
subst 3734 2439 3607 3832 3834
+ 1 2460
= 2461 3836
refl 2440
law 3838
subst 3837 101 1191 1478 3839
subst 3605 3732 3608 3835 3840
subst 3605 3608 3543 3731 3841
refl 2441
law 3843
subst 3604 2440 3543 3842 3844
subst 3538 3544 3244 3603 3845
refl 2456
law 3847
subst 3537 2441 3244 3846 3848
subst 2495 3450 3245 3535 3849
subst 2495 3245 270 3449 3850
subst 2495 270 2496 3239 3851
subst 2495 2496 2457 2508 3852
mp 2458 2486 3853
intro 3854
+ 46 2500
+ 2489 724
= 3856 3857
= 1 2491
subst 3859 81 88 119 2896
+ 2452 2450
refl 3861
law 3862
subst 3858 88 81 3860 3863
mp 2455 3855 3864
mp 2447 2448 3865
intro 3866
mp 2435 2437 3867
intro 3868
mp 2422 119 3869
intro 3870
gen 3871
mp 92 119 3872
intro 3873
dne 3874
mp 2404 119 3875
intro 3876
gen 3877
mp 95 119 3878
intro 3879
dne 3880
intro 3881
mp 117 2393 3882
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
* 152 5
= 3894 1
* 1 18
* 5 152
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
* 5 167
+ 3901 50
= 3922 3923
spec 65 1 119
spec 64 17 3925
spec 3924 5 3926
subst 3898 3900 68 3921 3927
* 152 1
* 1 152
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
= 3994 1568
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
= 724 42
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
= 4074 3159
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
+ 724 0
= 4103 4104
ind 52
* 6 0
= 4107 1
= 0 1
+ 3950 0
= 1 4110
add0 724
law 4112
refl 4104
law 4114
subst 4111 4104 724 4113 4115
= 1 3950
refl 724
law 4118
subst 4117 724 0 4068 4119
subst 4109 724 4104 4116 4120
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
+ 724 1
+ 3950 5
= 4200 1
spec 3 1 119
= 4200 13
refl 4199
law 4204
subst 4203 724 0 4068 4205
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
s 2436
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
+ 152 5
= 4290 1
+ 1615 1
+ 1617 1
+ 17 167
= 4293 4294
+ 2436 1
+ 97 8
= 4296 4297
all 4298
spec 23 5 119
spec 4299 17 4300
spec 4295 1 4301
= 4290 13
refl 19
law 4304
subst 4303 18 1615 1648 4305
subst 4291 4292 31 4302 4306
= 1 4290
+ 152 1
+ 97 25
= 4309 4310
+ 189 1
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
+ 2436 17
= 1 4327
spec 4315 1 4316
spec 4298 5 4329
refl 26
law 4331
subst 4328 26 4326 4330 4332
= 4288 167
= 25 3159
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
+ 152 6
= 4371 1
s 19
s 4290
= 4374 1
s 20
s 4288
= 4377 1
+ 17 9
+ 97 3989
= 4380 167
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + ((n5 + ((n0 * n6) + (n1 * n7))) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((n4 + ((n1 * n6) + (n0 * n7))) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + ((n5 + ((n0 * n6) + (n1 * n7))) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((n4 + ((n1 * n6) + (n0 * n7))) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + ((n5 + ((n0 * n6) + (n1 * n7))) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((n4 + ((n1 * n6) + (n0 * n7))) + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + ((n5 + ((n0 * n6) + (n1 * n7))) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((n4 + ((n1 * n6) + (n0 * n7))) + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
