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
v n1
* 8 9
* 5 3
* 2 6
+ 11 12
v n0
* 13 14
+ 10 15
+ 1 16
+ 0 17
v n6
v n5
* 13 9
* 8 14
+ 21 22
+ 20 23
+ 19 24
= 18 25
bot
imp 26 27
all 28
imp 29 27
imp 30 27
all 31
imp 32 27
* 2 9
* 5 14
+ 34 35
+ 1 36
+ 0 37
* 5 9
* 2 14
+ 39 40
+ 20 41
+ 19 42
= 38 43
imp 44 27
all 45
imp 46 27
imp 47 27
all 48
imp 49 27
imp 33 50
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
* 60 1
* 17 50
= 73 74
all 75
all 76
all 77
v n7
v n4
v n8
v n3
* 81 82
v n9
* 84 17
+ 83 85
* 86 5
* 84 82
* 81 17
+ 88 89
* 90 1
+ 87 91
+ 80 92
+ 79 93
v n6
v n5
* 90 5
* 86 1
+ 97 98
+ 96 99
+ 95 100
= 94 101
bot
imp 102 103
all 104
imp 105 103
imp 106 103
all 107
hyp
* 84 5
v n10
* 111 1
+ 110 112
+ 96 113
+ 81 114
* 111 5
* 84 1
+ 116 117
+ 95 118
+ 79 119
= 115 120
imp 121 103
all 122
imp 123 103
imp 124 103
all 125
imp 126 103
v n11
* 128 1
+ 116 129
+ 95 130
+ 84 131
* 128 5
+ 133 112
+ 79 134
+ 81 135
= 132 136
imp 137 103
all 138
imp 139 103
imp 140 103
all 141
imp 142 103
* 82 5
* 80 17
+ 144 145
* 84 146
+ 147 112
+ 96 148
+ 81 149
* 111 146
+ 151 117
+ 95 152
+ 79 153
= 150 154
imp 155 103
all 156
imp 157 103
+ 61 144
spec 141 159 109
* 81 159
* 82 1
+ 60 162
* 84 163
+ 161 164
+ 80 165
+ 79 166
* 84 159
* 81 163
+ 168 169
+ 96 170
+ 95 171
= 167 172
spec 156 163 109
* 94 45
* 101 0
+ 175 176
* 101 45
* 94 0
+ 178 179
= 177 180
+ 167 180
+ 172 180
= 182 183
* 82 17
* 80 5
+ 185 186
* 111 187
+ 147 188
+ 96 189
+ 81 190
+ 191 1
* 84 187
+ 151 193
+ 95 194
+ 79 195
+ 196 1
= 192 197
= 191 196
imp 198 199
* 96 82
+ 145 201
* 111 202
* 80 82
* 96 17
+ 204 205
* 128 206
+ 203 207
+ 95 208
+ 84 209
+ 210 1
= 211 8
= 210 5
imp 212 213
all 214
spec 40 167 109
spec 215 172 216
spec 200 180 217
mp 184 218 109
intro 219
* 111 80
+ 221 88
* 222 17
* 84 80
* 111 82
+ 224 225
* 226 5
+ 223 227
+ 95 228
+ 79 229
* 230 45
* 226 17
* 222 5
+ 232 233
+ 96 234
+ 81 235
* 236 0
+ 231 237
+ 191 238
= 239 1
+ 172 177
+ 196 238
= 197 242
* 236 45
* 230 0
+ 244 245
= 1 246
refl 177
law 248
subst 247 177 180 109 249
refl 183
law 251
subst 243 180 177 250 252
* 17 81
* 1 254
* 17 84
* 1 256
* 82 81
* 1 258
* 82 84
* 1 260
* 5 254
* 5 256
* 5 258
* 5 260
+ 95 79
+ 96 266
+ 80 267
+ 265 268
+ 264 269
+ 263 270
+ 262 271
+ 261 272
+ 259 273
+ 257 274
+ 255 275
+ 196 246
= 1 277
= 277 1
+ 96 95
+ 265 280
+ 262 281
+ 259 282
+ 257 283
+ 80 79
+ 264 285
+ 263 286
+ 261 287
+ 255 288
+ 284 289
* 82 111
* 5 291
* 80 84
* 5 293
* 17 260
* 80 111
* 17 296
+ 297 266
+ 295 298
+ 294 299
+ 292 300
* 5 296
* 17 291
* 17 293
+ 96 81
+ 304 305
+ 303 306
+ 302 307
+ 265 308
+ 301 309
= 310 1
+ 255 274
+ 257 312
+ 265 1
+ 292 314
+ 292 1
+ 265 316
= 315 317
* 80 128
* 17 319
+ 320 8
+ 320 1
+ 5 322
= 321 323
all 324
spec 34 257 109
spec 325 255 326
spec 318 274 327
+ 283 289
+ 257 329
+ 300 309
+ 292 331
= 332 316
= 331 1
+ 255 273
+ 259 335
+ 294 314
+ 294 1
+ 265 338
= 337 339
* 96 111
* 17 341
+ 342 8
+ 342 1
+ 5 344
= 343 345
all 346
spec 34 259 109
spec 347 255 348
spec 340 273 349
+ 282 289
+ 259 351
+ 299 309
+ 294 353
= 354 338
= 353 1
+ 261 271
+ 255 357
+ 262 358
+ 79 81
+ 95 360
+ 96 361
+ 297 362
+ 304 363
+ 303 364
+ 302 365
+ 265 366
+ 295 367
= 368 1
+ 262 357
+ 255 370
+ 295 366
+ 265 372
= 373 314
+ 302 1
+ 295 375
+ 295 1
+ 302 377
= 376 378
* 82 296
+ 380 8
+ 380 1
+ 5 382
= 381 383
all 384
spec 34 262 109
spec 385 261 386
spec 379 271 387
refl 371
law 389
subst 374 370 273 388 390
+ 295 314
+ 265 377
= 392 393
spec 385 255 386
spec 394 357 395
subst 369 371 335 391 396
+ 281 289
+ 262 398
+ 298 309
+ 295 400
= 401 377
= 400 1
+ 264 268
+ 263 404
+ 261 405
+ 255 406
+ 265 407
+ 304 362
+ 303 409
+ 302 410
+ 265 411
+ 297 412
= 413 1
+ 265 406
+ 255 415
+ 297 411
+ 265 417
= 418 314
= 417 1
+ 265 405
+ 261 421
+ 297 410
+ 302 423
= 424 375
= 423 1
+ 265 404
+ 263 427
+ 297 409
+ 303 429
+ 303 1
= 430 431
+ 304 1
+ 297 433
+ 297 1
+ 304 435
= 434 436
* 96 128
* 82 438
+ 439 8
+ 439 1
+ 5 441
= 440 442
all 443
spec 34 265 109
spec 444 264 445
spec 437 268 446
refl 428
law 448
subst 432 427 270 447 449
+ 297 431
+ 303 435
= 451 452
spec 444 263 445
spec 453 404 454
subst 426 428 271 450 455
refl 422
law 457
subst 425 421 271 456 458
+ 297 375
+ 302 435
= 460 461
spec 444 261 445
spec 462 405 463
subst 420 422 357 459 464
refl 416
law 466
subst 419 415 357 465 467
+ 297 314
+ 265 435
= 469 470
spec 444 255 445
spec 471 406 472
subst 414 416 358 468 473
+ 280 289
+ 265 475
+ 266 309
+ 297 477
= 478 435
= 477 1
+ 80 266
+ 264 481
+ 263 482
+ 261 483
+ 255 484
+ 96 485
+ 96 360
+ 304 487
+ 303 488
+ 302 489
+ 265 490
+ 95 491
= 492 1
+ 96 484
+ 255 494
+ 95 490
+ 265 496
= 497 314
= 496 1
+ 96 483
+ 261 500
+ 95 489
+ 302 502
= 503 375
= 502 1
+ 96 482
+ 263 506
+ 95 488
+ 303 508
= 509 431
= 508 1
+ 96 481
+ 264 512
+ 95 487
+ 304 514
= 515 433
+ 96 1
+ 95 517
+ 95 1
+ 96 519
= 518 520
+ 79 8
+ 79 1
+ 5 523
= 522 524
all 525
spec 34 96 109
spec 526 80 527
spec 521 266 528
refl 513
law 530
subst 516 512 268 529 531
+ 95 433
+ 304 519
= 533 534
spec 526 264 527
spec 535 481 536
subst 511 513 404 532 537
refl 507
law 539
subst 510 506 404 538 540
+ 95 431
+ 303 519
= 542 543
spec 526 263 527
spec 544 482 545
subst 505 507 405 541 546
refl 501
law 548
subst 504 500 405 547 549
+ 95 375
+ 302 519
= 551 552
spec 526 261 527
spec 553 483 554
subst 499 501 406 550 555
refl 495
law 557
subst 498 494 406 556 558
+ 95 314
+ 265 519
= 560 561
spec 526 255 527
spec 562 484 563
subst 493 495 407 559 564
+ 95 289
+ 96 566
+ 79 309
+ 95 568
= 569 519
= 568 1
+ 95 288
+ 255 572
+ 79 308
+ 265 574
= 575 314
= 574 1
+ 95 287
+ 261 578
+ 79 307
+ 302 580
= 581 375
= 580 1
+ 95 286
+ 263 584
+ 79 306
+ 303 586
= 587 431
= 586 1
+ 95 285
+ 264 590
+ 79 305
+ 304 592
= 593 433
+ 79 517
+ 96 523
= 595 596
+ 81 8
+ 81 1
+ 5 599
= 598 600
all 601
spec 34 95 109
spec 602 80 603
spec 597 79 604
refl 591
law 606
subst 594 590 481 605 607
+ 79 433
+ 304 523
= 609 610
spec 602 264 603
spec 611 285 612
subst 589 591 482 608 613
refl 585
law 615
subst 588 584 482 614 616
+ 79 431
+ 303 523
= 618 619
spec 602 263 603
spec 620 286 621
subst 583 585 483 617 622
refl 579
law 624
subst 582 578 483 623 625
+ 79 375
+ 302 523
= 627 628
spec 602 261 603
spec 629 287 630
subst 577 579 484 626 631
refl 573
law 633
subst 576 572 484 632 634
+ 79 314
+ 265 523
= 636 637
spec 602 255 603
spec 638 288 639
subst 571 573 485 635 640
refl 567
law 642
subst 570 566 485 641 643
+ 266 1
+ 95 523
= 645 646
+ 79 5
+ 648 1
= 649 522
all 650
spec 23 96 109
spec 651 95 652
spec 647 289 653
subst 480 567 486 644 654
subst 480 486 407 565 655
refl 476
law 657
subst 479 475 407 656 658
+ 298 1
+ 297 645
= 660 661
+ 439 5
+ 663 1
= 664 440
all 665
spec 23 265 109
spec 666 280 667
spec 662 289 668
subst 403 476 408 659 669
subst 403 408 358 474 670
refl 399
law 672
subst 402 398 358 671 673
+ 299 1
+ 295 660
= 675 676
+ 380 5
+ 678 1
= 679 381
all 680
spec 23 262 109
spec 681 281 682
spec 677 289 683
subst 356 399 359 674 684
subst 356 359 335 397 685
refl 352
law 687
subst 355 351 335 686 688
+ 300 1
+ 294 675
= 690 691
+ 342 5
+ 693 1
= 694 343
all 695
spec 23 259 109
spec 696 282 697
spec 692 289 698
subst 334 352 336 689 699
subst 334 336 312 350 700
refl 330
law 702
subst 333 329 312 701 703
+ 301 1
+ 292 690
= 705 706
+ 320 5
+ 708 1
= 709 321
all 710
spec 23 257 109
spec 711 283 712
spec 707 289 713
subst 311 330 313 704 714
subst 311 313 276 328 715
+ 284 177
+ 301 246
= 718 705
= 246 1
+ 289 0
add0 289
law 722
+ 289 176
+ 309 245
+ 309 1
= 725 726
= 245 1
* 284 0
mul0 284
law 730
* 1 0
= 245 732
= 230 1
+ 265 96
+ 262 735
+ 259 736
+ 257 737
+ 95 738
+ 297 95
+ 295 740
+ 294 741
+ 292 742
+ 79 743
= 744 1
+ 95 737
+ 257 746
+ 79 742
+ 292 748
= 749 316
= 748 1
+ 95 736
+ 259 752
+ 79 741
+ 294 754
= 755 338
= 754 1
+ 95 735
+ 262 758
+ 79 740
+ 295 760
= 761 377
= 760 1
+ 95 96
+ 265 764
+ 79 95
+ 297 766
= 767 435
+ 1 79
= 523 769
spec 15 95 109
spec 770 96 771
refl 765
law 773
subst 768 764 280 772 774
+ 79 435
+ 297 523
= 776 777
spec 602 265 603
spec 778 96 779
subst 763 765 281 775 780
refl 759
law 782
subst 762 758 281 781 783
+ 79 377
+ 295 523
= 785 786
spec 602 262 603
spec 787 735 788
subst 757 759 282 784 789
refl 753
law 791
subst 756 752 282 790 792
+ 79 338
+ 294 523
= 794 795
spec 602 259 603
spec 796 736 797
subst 751 753 283 793 798
refl 747
law 800
subst 750 746 283 799 801
+ 79 316
+ 292 523
= 803 804
spec 602 257 603
spec 805 737 806
subst 745 747 284 802 807
= 230 523
= 229 1
+ 262 265
+ 259 811
+ 257 812
+ 96 813
+ 295 297
+ 294 815
+ 292 816
+ 95 817
= 818 1
+ 96 812
+ 257 820
+ 95 816
+ 292 822
= 823 316
= 822 1
+ 96 811
+ 259 826
+ 95 815
+ 294 828
= 829 338
= 828 1
+ 96 265
+ 262 832
+ 95 297
+ 295 834
= 835 377
+ 1 95
= 519 837
spec 15 96 109
spec 838 265 839
refl 833
law 841
subst 836 832 735 840 842
+ 95 377
+ 295 519
= 844 845
spec 526 262 527
spec 846 265 847
subst 831 833 736 843 848
refl 827
law 850
subst 830 826 736 849 851
+ 95 338
+ 294 519
= 853 854
spec 526 259 527
spec 855 811 856
subst 825 827 737 852 857
refl 821
law 859
subst 824 820 737 858 860
+ 95 316
+ 292 519
= 862 863
spec 526 257 527
spec 864 812 865
subst 819 821 738 861 866
= 229 519
= 228 1
+ 257 259
+ 811 870
+ 292 294
+ 815 872
= 873 1
+ 259 265
+ 257 875
+ 262 876
+ 294 297
+ 292 878
+ 295 879
= 880 1
+ 262 875
+ 257 882
+ 295 878
+ 292 884
= 885 316
+ 295 338
+ 294 377
= 887 888
spec 385 259 386
spec 889 265 890
refl 883
law 892
subst 886 882 812 891 893
+ 295 316
+ 292 377
= 895 896
spec 385 257 386
spec 897 875 898
subst 881 883 813 894 899
+ 265 870
+ 262 901
+ 297 872
+ 295 903
= 904 377
= 903 1
+ 265 259
+ 257 907
+ 297 294
+ 292 909
= 910 316
+ 1 297
= 435 912
spec 15 265 109
spec 913 259 914
refl 908
law 916
subst 911 907 875 915 917
+ 297 316
+ 292 435
= 919 920
spec 444 257 445
spec 921 259 922
subst 906 908 876 918 923
refl 902
law 925
subst 905 901 876 924 926
+ 815 1
+ 295 435
= 928 929
spec 681 265 682
spec 930 870 931
subst 874 902 877 927 932
subst 874 877 813 900 933
+ 811 98
+ 815 227
= 936 928
= 227 1
+ 256 258
* 939 1
+ 291 293
* 941 5
= 942 1
* 256 1
* 258 1
+ 944 945
* 291 5
* 293 5
+ 947 948
= 949 1
+ 257 945
+ 292 948
= 952 316
= 948 1
* 1 81
* 82 955
* 5 84
* 80 957
= 958 1
* 1 82
* 960 81
* 5 80
* 962 1
* 80 1
* 5 964
= 963 965
spec 77 1 109
spec 76 82 967
spec 966 81 968
* 162 81
* 186 84
* 1 84
= 971 972
* 1 80
= 964 974
spec 57 82 109
spec 975 1 976
refl 970
law 978
subst 973 162 960 977 979
= 1 971
* 186 1
* 80 50
= 982 983
* 96 5
* 985 1
* 96 50
= 986 987
all 988
spec 77 82 109
spec 989 1 990
spec 984 81 991
subst 981 970 956 992 979
subst 959 970 961 980 993
subst 959 961 259 969 994
* 81 1
* 82 996
* 80 110
= 998 964
= 117 972
spec 57 81 109
spec 1000 1 1001
refl 997
law 1003
subst 999 996 955 1002 1004
* 293 1
* 80 117
= 1006 1007
spec 989 81 990
spec 1008 1 1009
subst 954 997 956 1005 1010
subst 954 956 259 995 1011
refl 951
law 1013
subst 953 945 259 1012 1014
+ 1 948
= 949 1016
= 947 1
* 17 972
* 5 111
* 82 1020
= 1021 1
* 1 17
* 1023 84
* 5 82
* 1025 1
* 5 162
= 1026 1027
spec 76 17 967
spec 1028 84 1029
* 61 84
* 144 111
* 1 111
= 1032 1033
= 162 960
spec 57 17 109
spec 1035 1 1036
refl 1031
law 1038
subst 1034 61 1023 1037 1039
= 1 1032
* 144 1
* 82 50
= 1042 1043
all 984
spec 77 17 109
spec 1045 1 1046
spec 1044 84 1047
subst 1041 1031 1019 1048 1039
subst 1022 1031 1024 1040 1049
subst 1022 1024 257 1030 1050
* 17 117
* 82 116
= 1053 162
= 112 1033
spec 57 84 109
spec 1055 1 1056
refl 1052
law 1058
subst 1054 117 972 1057 1059
* 291 1
* 82 112
= 1061 1062
spec 1045 84 1046
spec 1063 1 1064
subst 1018 1052 1019 1060 1065
subst 1018 1019 257 1051 1066
refl 946
law 1068
subst 1017 944 257 1067 1069
subst 950 951 870 1015 1070
* 941 1
+ 1061 1006
= 1072 1073
+ 319 5
* 1075 1
* 319 1
+ 1077 50
= 1076 1078
all 1079
spec 71 256 109
spec 1080 258 1081
spec 1074 1 1082
subst 943 946 870 1071 1083
= 227 55
= 226 1
+ 258 256
+ 293 1
+ 1 293
= 1088 1089
spec 15 258 109
spec 1090 256 1091
+ 258 85
+ 293 225
= 1094 1088
spec 1055 17 1056
refl 1093
law 1097
subst 1095 85 256 1096 1098
+ 1 225
= 226 1100
spec 1000 82 1001
refl 86
law 1103
subst 1101 83 258 1102 1104
subst 1086 1093 1087 1099 1105
subst 1086 1087 939 1092 1106
refl 98
law 1108
subst 1085 86 939 1107 1109
subst 938 940 870 1084 1110
refl 935
law 1112
subst 937 98 870 1111 1113
+ 1 227
= 228 1115
= 223 1
+ 254 260
* 1118 5
+ 260 296
* 1120 17
= 1121 1
* 254 5
* 260 5
+ 1123 1124
* 260 17
* 296 17
+ 1126 1127
= 1128 1
+ 262 1124
+ 295 1127
= 1131 377
= 1127 1
* 82 957
* 17 111
* 80 1135
= 1136 1
* 1025 84
* 17 80
* 1139 1
* 17 964
= 1140 1141
all 1044
spec 77 5 109
spec 1143 82 1144
spec 1142 84 1145
* 144 84
* 145 111
= 1148 1033
spec 975 5 976
refl 1147
law 1151
subst 1149 144 1025 1150 1152
= 1 1148
* 145 1
* 80 61
= 1155 1156
spec 989 5 990
spec 1157 84 1158
subst 1154 1147 1134 1159 1152
subst 1137 1147 1138 1153 1160
subst 1137 1138 265 1146 1161
* 82 110
* 111 17
* 80 1164
= 1165 964
spec 1055 5 1056
refl 1163
law 1168
subst 1166 110 957 1167 1169
* 296 1
* 80 112
= 1171 1172
spec 989 84 990
spec 1173 5 1174
subst 1133 1163 1134 1170 1175
subst 1133 1134 265 1162 1176
refl 1130
law 1178
subst 1132 1124 265 1177 1179
+ 1 1127
= 1128 1181
= 1126 1
* 5 81
* 17 1184
* 82 256
= 1186 1
* 5 17
* 1188 81
* 17 82
* 1190 1
* 17 162
= 1191 1192
spec 1143 17 1144
spec 1193 81 1194
* 60 81
* 185 84
= 1197 972
spec 1035 5 1036
refl 1196
law 1200
subst 1198 60 1188 1199 1201
= 1 1197
* 185 1
* 82 61
= 1204 1205
spec 1045 5 1046
spec 1206 81 1207
subst 1203 1196 1185 1208 1201
subst 1187 1196 1189 1202 1209
subst 1187 1189 262 1195 1210
* 81 5
* 17 1212
* 82 85
= 1214 162
spec 1000 5 1001
refl 1213
law 1217
subst 1215 1212 1184 1216 1218
* 260 1
* 82 117
= 1220 1221
spec 1045 81 1046
spec 1222 5 1223
subst 1183 1213 1185 1219 1224
subst 1183 1185 262 1211 1225
refl 1125
law 1227
subst 1182 1123 262 1226 1228
subst 1129 1130 811 1180 1229
* 1120 1
+ 1220 1171
= 1231 1232
+ 296 5
* 1234 1
+ 1171 50
= 1235 1236
all 1237
spec 71 254 109
spec 1238 260 1239
spec 1233 5 1240
subst 1122 1125 811 1230 1241
= 223 1023
= 222 1
+ 260 254
+ 296 1
+ 1 296
= 1246 1247
spec 15 260 109
spec 1248 254 1249
+ 260 89
+ 296 88
= 1252 1246
spec 1000 17 1001
refl 1251
law 1255
subst 1253 89 254 1254 1256
+ 1 88
= 222 1258
spec 1055 82 1056
refl 90
law 1261
subst 1259 88 260 1260 1262
subst 1244 1251 1245 1257 1263
subst 1244 1245 1118 1250 1264
refl 97
law 1266
subst 1243 90 1118 1265 1267
subst 1117 1119 811 1242 1268
refl 99
law 1270
subst 1116 97 811 1269 1271
subst 869 935 871 1114 1272
subst 869 871 813 934 1273
refl 100
law 1275
subst 868 99 813 1274 1276
subst 810 814 738 867 1277
refl 101
law 1279
subst 809 100 738 1278 1280
subst 734 739 284 808 1281
refl 176
law 1283
subst 733 101 284 1282 1284
subst 728 729 0 731 1285
refl 724
law 1287
subst 727 176 0 1286 1288
+ 1 245
= 246 1290
= 244 1
* 289 45
* 309 45
= 1294 1
* 255 45
* 288 45
+ 1296 1297
* 265 45
* 308 45
+ 1299 1300
= 1301 1
+ 255 1297
+ 265 1300
= 1304 314
= 1300 1
* 261 45
* 287 45
+ 1307 1308
* 302 45
* 307 45
+ 1310 1311
= 1312 1
+ 261 1308
+ 302 1311
= 1315 375
= 1311 1
* 263 45
* 286 45
+ 1318 1319
* 303 45
* 306 45
+ 1321 1322
= 1323 1
+ 263 1319
+ 303 1322
= 1326 431
= 1322 1
* 264 45
* 285 45
+ 1329 1330
* 304 45
* 305 45
+ 1332 1333
= 1334 1
+ 264 1330
+ 304 1333
= 1337 433
= 1333 1
* 80 45
* 79 45
+ 1340 1341
* 96 45
* 81 45
+ 1343 1344
= 1345 1
+ 80 1341
+ 96 1344
= 1348 517
spec 47 79 109
refl 1347
law 1351
subst 1349 1341 79 1350 1352
+ 1 1344
= 1345 1354
spec 47 80 109
refl 1342
law 1357
subst 1355 1340 80 1356 1358
subst 1346 1347 285 1353 1359
* 305 1
* 96 1
+ 1362 996
= 1361 1363
+ 95 5
* 1365 1
* 95 1
+ 1367 50
= 1366 1368
all 1369
spec 71 80 109
spec 1370 79 1371
spec 1364 45 1372
subst 1339 1342 285 1360 1373
refl 1336
law 1375
subst 1338 1330 285 1374 1376
+ 1 1333
= 1334 1378
spec 47 264 109
refl 1331
law 1381
subst 1379 1329 264 1380 1382
subst 1335 1336 286 1377 1383
* 306 1
* 304 1
+ 1386 1361
= 1385 1387
* 82 341
+ 1389 5
* 1390 1
* 1389 1
+ 1392 50
= 1391 1393
all 1394
spec 71 264 109
spec 1395 285 1396
spec 1388 45 1397
subst 1328 1331 286 1384 1398
refl 1325
law 1400
subst 1327 1319 286 1399 1401
+ 1 1322
= 1323 1403
spec 47 263 109
refl 1320
law 1406
subst 1404 1318 263 1405 1407
subst 1324 1325 287 1402 1408
* 307 1
* 303 1
+ 1411 1385
= 1410 1412
* 82 319
+ 1414 5
* 1415 1
* 1414 1
+ 1417 50
= 1416 1418
all 1419
spec 71 263 109
spec 1420 286 1421
spec 1413 45 1422
subst 1317 1320 287 1409 1423
refl 1314
law 1425
subst 1316 1308 287 1424 1426
+ 1 1311
= 1312 1428
spec 47 261 109
refl 1309
law 1431
subst 1429 1307 261 1430 1432
subst 1313 1314 288 1427 1433
* 308 1
* 302 1
+ 1436 1410
= 1435 1437
* 17 438
+ 1439 5
* 1440 1
* 1439 1
+ 1442 50
= 1441 1443
all 1444
spec 71 261 109
spec 1445 287 1446
spec 1438 45 1447
subst 1306 1309 288 1434 1448
refl 1303
law 1450
subst 1305 1297 288 1449 1451
+ 1 1300
= 1301 1453
spec 47 255 109
refl 1298
law 1456
subst 1454 1296 255 1455 1457
subst 1302 1303 289 1452 1458
* 309 1
* 265 1
+ 1461 1435
= 1460 1462
+ 297 5
* 1464 1
* 297 1
+ 1466 50
= 1465 1467
all 1468
spec 71 255 109
spec 1469 288 1470
spec 1463 45 1471
subst 1295 1298 289 1459 1472
= 244 46
= 236 1
+ 264 80
+ 263 1476
+ 261 1477
+ 255 1478
+ 79 1479
+ 304 96
+ 303 1481
+ 302 1482
+ 265 1483
+ 81 1484
= 1485 1
+ 79 1478
+ 255 1487
+ 81 1483
+ 265 1489
= 1490 314
= 1489 1
+ 79 1477
+ 261 1493
+ 81 1482
+ 302 1495
= 1496 375
= 1495 1
+ 79 1476
+ 263 1499
+ 81 1481
+ 303 1501
= 1502 431
= 1501 1
+ 79 80
+ 264 1505
+ 81 96
+ 304 1507
= 1508 433
+ 1 81
= 599 1510
spec 15 79 109
spec 1511 80 1512
refl 1506
law 1514
subst 1509 1505 285 1513 1515
+ 81 433
+ 304 599
= 1517 1518
+ 84 8
+ 84 1
+ 5 1521
= 1520 1522
all 1523
spec 34 79 109
spec 1524 264 1525
spec 1519 80 1526
subst 1504 1506 286 1516 1527
refl 1500
law 1529
subst 1503 1499 286 1528 1530
+ 81 431
+ 303 599
= 1532 1533
spec 1524 263 1525
spec 1534 1476 1535
subst 1498 1500 287 1531 1536
refl 1494
law 1538
subst 1497 1493 287 1537 1539
+ 81 375
+ 302 599
= 1541 1542
spec 1524 261 1525
spec 1543 1477 1544
subst 1492 1494 288 1540 1545
refl 1488
law 1547
subst 1491 1487 288 1546 1548
+ 81 314
+ 265 599
= 1550 1551
spec 1524 255 1525
spec 1552 1478 1553
subst 1486 1488 289 1549 1554
= 236 599
= 235 1
+ 263 264
+ 261 1558
+ 255 1559
+ 80 1560
+ 303 304
+ 302 1562
+ 265 1563
+ 96 1564
= 1565 1
+ 80 1559
+ 255 1567
+ 96 1563
+ 265 1569
= 1570 314
= 1569 1
+ 80 1558
+ 261 1573
+ 96 1562
+ 302 1575
= 1576 375
= 1575 1
+ 80 264
+ 263 1579
+ 96 304
+ 303 1581
= 1582 431
+ 1 96
= 517 1584
spec 15 80 109
spec 1585 264 1586
refl 1580
law 1588
subst 1583 1579 1476 1587 1589
+ 96 431
+ 303 517
= 1591 1592
+ 95 8
+ 5 519
= 1594 1595
all 1596
spec 34 80 109
spec 1597 263 1598
spec 1593 264 1599
subst 1578 1580 1477 1590 1600
refl 1574
law 1602
subst 1577 1573 1477 1601 1603
+ 96 375
+ 302 517
= 1605 1606
spec 1597 261 1598
spec 1607 1558 1608
subst 1572 1574 1478 1604 1609
refl 1568
law 1611
subst 1571 1567 1478 1610 1612
+ 96 314
+ 265 517
= 1614 1615
spec 1597 255 1598
spec 1616 1559 1617
subst 1566 1568 1479 1613 1618
= 235 517
= 234 1
+ 255 261
+ 1558 1622
+ 265 302
+ 1562 1624
= 1625 1
+ 261 264
+ 255 1627
+ 263 1628
+ 302 304
+ 265 1630
+ 303 1631
= 1632 1
+ 263 1627
+ 255 1634
+ 303 1630
+ 265 1636
= 1637 314
+ 303 375
+ 302 431
= 1639 1640
+ 1414 8
+ 1414 1
+ 5 1643
= 1642 1644
all 1645
spec 34 263 109
spec 1646 261 1647
spec 1641 264 1648
refl 1635
law 1650
subst 1638 1634 1559 1649 1651
+ 303 314
+ 265 431
= 1653 1654
spec 1646 255 1647
spec 1655 1627 1656
subst 1633 1635 1560 1652 1657
+ 264 1622
+ 263 1659
+ 304 1624
+ 303 1661
= 1662 431
= 1661 1
+ 264 261
+ 255 1665
+ 304 302
+ 265 1667
= 1668 314
+ 1 304
= 433 1670
spec 15 264 109
spec 1671 261 1672
refl 1666
law 1674
subst 1669 1665 1627 1673 1675
+ 304 314
+ 265 433
= 1677 1678
+ 1389 8
+ 1389 1
+ 5 1681
= 1680 1682
all 1683
spec 34 264 109
spec 1684 255 1685
spec 1679 261 1686
subst 1664 1666 1628 1676 1687
refl 1660
law 1689
subst 1663 1659 1628 1688 1690
+ 1562 1
+ 303 433
= 1692 1693
+ 1415 1
= 1695 1642
all 1696
spec 23 263 109
spec 1697 264 1698
spec 1694 1622 1699
subst 1626 1660 1629 1691 1700
subst 1626 1629 1560 1658 1701
+ 1558 91
+ 1562 233
= 1704 1692
= 233 1
* 1118 1
* 1120 5
= 1708 1
* 254 1
+ 1710 1220
* 296 5
+ 1124 1712
= 1713 1
+ 255 1220
+ 265 1712
= 1716 314
= 1712 1
* 82 972
* 80 1020
= 1720 1
* 960 84
spec 966 84 968
* 162 84
* 186 111
= 1725 1033
refl 1724
law 1727
subst 1726 162 960 977 1728
= 1 1725
spec 984 84 991
subst 1730 1724 1719 1731 1728
subst 1721 1724 1722 1729 1732
subst 1721 1722 261 1723 1733
* 80 116
= 1735 964
refl 1221
law 1737
subst 1736 117 972 1057 1738
spec 1173 1 1174
subst 1718 1221 1719 1739 1740
subst 1718 1719 261 1734 1741
refl 1715
law 1743
subst 1717 1220 261 1742 1744
+ 1 1712
= 1713 1746
= 1124 1
* 17 955
= 1134 1
* 1023 81
spec 1028 81 1029
* 61 81
= 1147 972
refl 1753
law 1755
subst 1754 61 1023 1037 1756
= 1 1147
spec 1044 81 1047
subst 1758 1753 1749 1759 1756
subst 1750 1753 1751 1757 1760
subst 1750 1751 255 1752 1761
* 17 996
= 1163 162
refl 1763
law 1765
subst 1764 996 955 1002 1766
spec 1222 1 1223
subst 1748 1763 1749 1767 1768
subst 1748 1749 255 1762 1769
refl 1711
law 1771
subst 1747 1710 255 1770 1772
subst 1714 1715 1622 1745 1773
spec 1233 1 1240
subst 1709 1711 1622 1774 1775
= 233 55
refl 91
law 1778
subst 1777 90 1118 1265 1779
subst 1706 1707 1622 1776 1780
refl 1703
law 1782
subst 1705 91 1622 1781 1783
+ 1 233
= 234 1785
= 232 1
* 939 5
* 941 17
= 1789 1
* 256 5
* 258 5
+ 1791 1792
* 291 17
* 293 17
+ 1794 1795
= 1796 1
+ 263 1792
+ 303 1795
= 1799 431
= 1795 1
* 82 1184
* 80 256
= 1803 1
* 1025 81
spec 1142 81 1145
* 144 81
* 145 84
= 1808 972
refl 1807
law 1810
subst 1809 144 1025 1150 1811
= 1 1808
spec 1157 81 1158
subst 1813 1807 1802 1814 1811
subst 1804 1807 1805 1812 1815
subst 1804 1805 264 1806 1816
* 82 1212
* 80 85
= 1819 964
refl 1818
law 1821
subst 1820 1212 1184 1216 1822
spec 1008 5 1009
subst 1801 1818 1802 1823 1824
subst 1801 1802 264 1817 1825
refl 1798
law 1827
subst 1800 1792 264 1826 1828
+ 1 1795
= 1796 1830
= 1794 1
* 17 957
* 82 1135
= 1834 1
* 1188 84
spec 1193 84 1194
* 60 84
* 185 111
= 1839 1033
refl 1838
law 1841
subst 1840 60 1188 1199 1842
= 1 1839
spec 1206 84 1207
subst 1844 1838 1833 1845 1842
subst 1835 1838 1836 1843 1846
subst 1835 1836 263 1837 1847
* 17 110
* 82 1164
= 1850 162
refl 1849
law 1852
subst 1851 110 957 1167 1853
spec 1063 5 1064
subst 1832 1849 1833 1854 1855
subst 1832 1833 263 1848 1856
refl 1793
law 1858
subst 1831 1791 263 1857 1859
subst 1797 1798 1558 1829 1860
spec 1074 5 1082
subst 1790 1793 1558 1861 1862
= 232 1023
refl 87
law 1865
subst 1864 86 939 1107 1866
subst 1787 1788 1558 1863 1867
refl 92
law 1869
subst 1786 87 1558 1868 1870
subst 1621 1703 1623 1784 1871
subst 1621 1623 1560 1702 1872
refl 93
law 1874
subst 1620 92 1560 1873 1875
subst 1557 1561 1479 1619 1876
refl 94
law 1878
subst 1556 93 1479 1877 1879
subst 1475 1480 289 1555 1880
refl 175
law 1882
subst 1474 94 289 1881 1883
subst 1292 1293 289 1473 1884
subst 1291 175 289 1885 249
subst 720 724 721 1289 1886
subst 720 721 289 723 1887
refl 717
law 1889
subst 719 177 289 1888 1890
+ 1 246
= 277 1892
= 196 1
= 196 523
= 195 1
= 195 519
= 194 1
+ 257 265
+ 259 262
+ 1899 1900
+ 292 297
+ 294 295
+ 1902 1903
= 1904 1
+ 265 1900
+ 257 1906
+ 297 1903
+ 292 1908
= 1909 316
= 1908 1
+ 265 262
+ 259 1912
+ 297 295
+ 294 1914
= 1915 338
spec 913 262 914
refl 1913
law 1918
subst 1916 1912 811 1917 1919
+ 297 338
+ 294 435
= 1921 1922
spec 444 259 445
spec 1923 262 1924
subst 1911 1913 812 1920 1925
refl 1907
law 1927
subst 1910 1906 812 1926 1928
+ 1902 1
= 1930 920
spec 711 265 712
spec 1931 1900 1932
subst 1905 1907 813 1929 1933
+ 1899 169
+ 1902 193
= 1936 1930
= 193 1
+ 960 1188
* 81 1939
+ 962 1190
* 84 1941
= 1942 1
* 81 960
* 81 1188
+ 1944 1945
* 84 962
* 84 1190
+ 1947 1948
= 1949 1
+ 259 1945
+ 294 1948
= 1952 338
= 1948 1
* 5 89
* 17 88
= 1956 61
refl 1955
law 1958
subst 1957 89 254 1254 1959
* 1184 17
= 944 1052
spec 1143 81 1144
spec 1962 17 1963
* 1212 17
* 85 82
= 1966 960
refl 1965
law 1968
subst 1967 1212 1184 1216 1969
= 1 1966
* 85 1
* 84 61
= 1972 1973
* 116 1
* 111 50
= 1975 1976
all 1977
spec 77 81 109
spec 1978 5 1979
spec 1974 17 1980
subst 1971 1965 1945 1981 1969
subst 1954 1965 1961 1970 1982
subst 1954 1961 1955 1964 1983
subst 1954 1955 262 1960 1984
refl 1951
law 1986
subst 1953 1945 262 1985 1987
+ 1 1948
= 1949 1989
= 1947 1
* 1 83
* 5 224
= 1993 50
refl 1992
law 1995
subst 1994 83 258 1102 1996
* 955 82
* 957 1
* 5 117
= 1999 2000
spec 76 81 967
spec 2001 82 2002
* 996 82
* 110 80
= 2005 974
refl 2004
law 2007
subst 2006 996 955 1002 2008
= 1 2005
* 110 1
* 84 50
= 2011 2012
spec 1978 1 1979
spec 2013 82 2014
subst 2010 2004 1944 2015 2008
subst 1991 2004 1998 2009 2016
subst 1991 1998 1992 2003 2017
subst 1991 1992 259 1997 2018
refl 1946
law 2020
subst 1990 1944 259 2019 2021
subst 1950 1951 1900 1988 2022
+ 962 1
* 84 2024
+ 1947 117
= 2025 2026
* 111 8
+ 116 112
= 2028 2029
all 2030
spec 65 81 109
spec 2031 960 2032
spec 2027 1188 2033
subst 1943 1946 1900 2023 2034
= 193 117
= 187 1
+ 1188 960
+ 1190 1
+ 1 1190
= 2039 2040
spec 15 1188 109
spec 2041 960 2042
+ 1188 162
+ 1190 186
= 2045 2039
refl 2044
law 2047
subst 2046 162 960 977 2048
+ 1 186
= 187 2050
refl 163
law 2052
subst 2051 60 1188 1199 2053
subst 2037 2044 2038 2049 2054
subst 2037 2038 1939 2043 2055
refl 169
law 2057
subst 2036 163 1939 2056 2058
subst 1938 1940 1900 2035 2059
refl 1935
law 2061
subst 1937 169 1900 2060 2062
+ 1 193
= 194 2064
= 151 1
+ 1023 1025
* 84 2067
+ 1025 1139
* 111 2069
= 2070 1
* 84 1023
* 84 1025
+ 2072 2073
* 111 1025
* 111 1139
+ 2075 2076
= 2077 1
+ 257 2073
+ 292 2076
= 2080 316
= 2076 1
* 5 88
* 17 221
= 2084 61
refl 2083
law 2086
subst 2085 88 260 1260 2087
* 957 82
* 1135 1
* 17 112
= 2090 2091
spec 1143 84 1144
spec 2092 82 2093
* 110 82
* 1164 80
= 2096 974
refl 2095
law 2098
subst 2097 110 957 1167 2099
= 1 2096
* 1164 1
* 111 61
= 2102 2103
* 133 1
* 128 50
= 2105 2106
all 2107
spec 77 84 109
spec 2108 5 2109
spec 2104 82 2110
subst 2101 2095 2073 2111 2099
subst 2082 2095 2089 2100 2112
subst 2082 2089 2083 2094 2113
subst 2082 2083 265 2088 2114
refl 2079
law 2116
subst 2081 2073 265 2115 2117
+ 1 2076
= 2077 2119
= 2075 1
* 1 85
* 5 225
= 2123 50
refl 2122
law 2125
subst 2124 85 256 1096 2126
* 972 17
* 1020 1
* 5 112
= 2129 2130
spec 76 84 967
spec 2131 17 2132
* 117 17
* 116 82
= 2135 960
refl 2134
law 2137
subst 2136 117 972 1057 2138
= 1 2135
spec 2108 1 2109
spec 1977 17 2141
subst 2140 2134 2072 2142 2138
subst 2121 2134 2128 2139 2143
subst 2121 2128 2122 2133 2144
subst 2121 2122 257 2127 2145
refl 2074
law 2147
subst 2120 2072 257 2146 2148
subst 2078 2079 1899 2118 2149
+ 1025 1
* 111 2151
+ 2075 112
= 2152 2153
* 128 8
+ 133 129
= 2155 2156
all 2157
spec 65 84 109
spec 2158 1023 2159
spec 2154 1025 2160
subst 2071 2074 1899 2150 2161
= 151 112
= 146 1
+ 1023 144
+ 1025 145
= 2166 2151
refl 2165
law 2168
subst 2167 144 1025 1150 2169
+ 1 145
= 146 2171
refl 159
law 2173
subst 2172 61 1023 1037 2174
subst 2164 2165 2067 2170 2175
refl 168
law 2177
subst 2163 159 2067 2176 2178
subst 2066 2068 1899 2162 2179
refl 170
law 2181
subst 2065 168 1899 2180 2182
subst 1898 1935 1901 2063 2183
subst 1898 1901 813 1934 2184
refl 171
law 2186
subst 1897 170 813 2185 2187
subst 1896 814 738 867 2188
refl 172
law 2190
subst 1895 171 738 2189 2191
subst 1894 739 284 808 2192
refl 241
law 2194
subst 1893 172 284 2193 2195
subst 279 717 290 1891 2196
subst 279 290 276 716 2197
subst 278 241 276 2198 2195
+ 289 284
+ 309 301
= 2201 1
+ 288 284
+ 255 2203
+ 308 301
+ 265 2205
= 2206 314
= 2205 1
+ 259 272
+ 257 2209
+ 261 2210
+ 295 365
+ 294 2212
+ 292 2213
+ 302 2214
= 2215 1
+ 261 2209
+ 257 2217
+ 302 2213
+ 292 2219
= 2220 316
+ 302 338
+ 294 375
= 2222 2223
+ 1439 8
+ 1439 1
+ 5 2226
= 2225 2227
all 2228
spec 34 261 109
spec 2229 259 2230
spec 2224 272 2231
refl 2218
law 2233
subst 2221 2217 274 2232 2234
+ 302 316
+ 292 375
= 2236 2237
spec 2229 257 2230
spec 2238 2209 2239
subst 2216 2218 275 2235 2240
+ 287 284
+ 261 2242
+ 307 301
+ 302 2244
= 2245 375
= 2244 1
+ 262 270
+ 259 2248
+ 257 2249
+ 263 2250
+ 295 364
+ 294 2252
+ 292 2253
+ 303 2254
= 2255 1
+ 263 2249
+ 257 2257
+ 303 2253
+ 292 2259
= 2260 316
= 2259 1
+ 263 2248
+ 259 2263
+ 303 2252
+ 294 2265
= 2266 338
+ 303 377
+ 295 431
= 2268 2269
spec 1646 262 1647
spec 2270 270 2271
refl 2264
law 2273
subst 2267 2263 272 2272 2274
+ 303 338
+ 294 431
= 2276 2277
spec 1646 259 1647
spec 2278 2248 2279
subst 2262 2264 2209 2275 2280
refl 2258
law 2282
subst 2261 2257 2209 2281 2283
+ 303 316
+ 292 431
= 2285 2286
spec 1646 257 1647
spec 2287 2249 2288
subst 2256 2258 2210 2284 2289
+ 286 284
+ 263 2291
+ 306 301
+ 303 2293
= 2294 431
= 2293 1
+ 262 269
+ 259 2297
+ 257 2298
+ 264 2299
+ 295 363
+ 294 2301
+ 292 2302
+ 304 2303
= 2304 1
+ 264 2298
+ 257 2306
+ 304 2302
+ 292 2308
= 2309 316
= 2308 1
+ 264 2297
+ 259 2312
+ 304 2301
+ 294 2314
= 2315 338
+ 304 377
+ 295 433
= 2317 2318
spec 1684 262 1685
spec 2319 269 2320
refl 2313
law 2322
subst 2316 2312 2248 2321 2323
+ 304 338
+ 294 433
= 2325 2326
spec 1684 259 1685
spec 2327 2297 2328
subst 2311 2313 2249 2324 2329
refl 2307
law 2331
subst 2310 2306 2249 2330 2332
+ 304 316
+ 292 433
= 2334 2335
spec 1684 257 1685
spec 2336 2298 2337
subst 2305 2307 2250 2333 2338
+ 285 284
+ 264 2340
+ 305 301
+ 304 2342
= 2343 433
= 2342 1
+ 265 267
+ 262 2346
+ 259 2347
+ 257 2348
+ 80 2349
+ 297 361
+ 295 2351
+ 294 2352
+ 292 2353
+ 96 2354
= 2355 1
+ 80 2348
+ 257 2357
+ 96 2353
+ 292 2359
= 2360 316
= 2359 1
+ 80 2347
+ 259 2363
+ 96 2352
+ 294 2365
= 2366 338
= 2365 1
+ 80 2346
+ 262 2369
+ 96 2351
+ 295 2371
= 2372 377
+ 96 435
+ 297 517
= 2374 2375
spec 1597 265 1598
spec 2376 267 2377
refl 2370
law 2379
subst 2373 2369 269 2378 2380
+ 96 377
+ 295 517
= 2382 2383
spec 1597 262 1598
spec 2384 2346 2385
subst 2368 2370 2297 2381 2386
refl 2364
law 2388
subst 2367 2363 2297 2387 2389
+ 96 338
+ 294 517
= 2391 2392
spec 1597 259 1598
spec 2393 2347 2394
subst 2362 2364 2298 2390 2395
refl 2358
law 2397
subst 2361 2357 2298 2396 2398
+ 96 316
+ 292 517
= 2400 2401
spec 1597 257 1598
spec 2402 2348 2403
subst 2356 2358 2299 2399 2404
+ 79 284
+ 80 2406
+ 81 301
+ 96 2408
= 2409 517
= 2408 1
+ 79 283
+ 257 2412
+ 81 300
+ 292 2414
= 2415 316
= 2414 1
+ 79 282
+ 259 2418
+ 81 299
+ 294 2420
= 2421 338
= 2420 1
+ 79 281
+ 262 2424
+ 81 298
+ 295 2426
= 2427 377
= 2426 1
+ 79 280
+ 265 2430
+ 81 266
+ 297 2432
= 2433 435
= 2432 1
+ 96 766
+ 81 79
+ 95 2437
= 2438 519
spec 1511 95 1512
refl 2436
law 2441
subst 2439 766 266 2440 2442
+ 81 519
+ 95 599
= 2444 2445
spec 1524 96 1525
spec 2446 95 2447
subst 2435 2436 267 2443 2448
refl 2431
law 2450
subst 2434 2430 267 2449 2451
+ 81 435
+ 297 599
= 2453 2454
spec 1524 265 1525
spec 2455 280 2456
subst 2429 2431 2346 2452 2457
refl 2425
law 2459
subst 2428 2424 2346 2458 2460
+ 81 377
+ 295 599
= 2462 2463
spec 1524 262 1525
spec 2464 281 2465
subst 2423 2425 2347 2461 2466
refl 2419
law 2468
subst 2422 2418 2347 2467 2469
+ 81 338
+ 294 599
= 2471 2472
spec 1524 259 1525
spec 2473 282 2474
subst 2417 2419 2348 2470 2475
refl 2413
law 2477
subst 2416 2412 2348 2476 2478
+ 81 316
+ 292 599
= 2480 2481
spec 1524 257 1525
spec 2482 283 2483
subst 2411 2413 2349 2479 2484
refl 2407
law 2486
subst 2410 2406 2349 2485 2487
+ 305 1
+ 96 599
= 2489 2490
+ 1365 1
= 2492 1594
all 2493
spec 23 80 109
spec 2494 79 2495
spec 2491 284 2496
subst 2345 2407 2350 2488 2497
subst 2345 2350 2299 2405 2498
refl 2341
law 2500
subst 2344 2340 2299 2499 2501
+ 306 1
+ 304 2489
= 2503 2504
+ 1390 1
= 2506 1680
all 2507
spec 23 264 109
spec 2508 285 2509
spec 2505 284 2510
subst 2296 2341 2300 2502 2511
subst 2296 2300 2250 2339 2512
refl 2292
law 2514
subst 2295 2291 2250 2513 2515
+ 307 1
+ 303 2503
= 2517 2518
spec 1697 286 1698
spec 2519 284 2520
subst 2247 2292 2251 2516 2521
subst 2247 2251 2210 2290 2522
refl 2243
law 2524
subst 2246 2242 2210 2523 2525
+ 308 1
+ 302 2517
= 2527 2528
+ 1440 1
= 2530 2225
all 2531
spec 23 261 109
spec 2532 287 2533
spec 2529 284 2534
subst 2208 2243 2211 2526 2535
subst 2208 2211 275 2241 2536
refl 2204
law 2538
subst 2207 2203 275 2537 2539
+ 265 2527
= 726 2541
+ 1464 1
+ 297 8
= 2543 2544
all 2545
spec 23 255 109
spec 2546 288 2547
spec 2542 284 2548
subst 2202 2204 276 2540 2549
+ 289 180
+ 309 238
= 2552 726
= 238 1
+ 284 0
add0 284
law 2556
+ 284 179
+ 301 237
= 2559 705
= 237 1
* 289 0
mul0 289
law 2563
= 237 732
refl 179
law 2566
subst 2565 94 289 1881 2567
subst 2561 2562 0 2564 2568
refl 2558
law 2570
subst 2560 179 0 2569 2571
+ 1 237
= 238 2573
= 231 1
* 284 45
* 301 45
= 2577 1
* 257 45
* 283 45
+ 2579 2580
* 292 45
* 300 45
+ 2582 2583
= 2584 1
+ 257 2580
+ 292 2583
= 2587 316
= 2583 1
* 259 45
* 282 45
+ 2590 2591
* 294 45
* 299 45
+ 2593 2594
= 2595 1
+ 259 2591
+ 294 2594
= 2598 338
= 2594 1
* 262 45
* 281 45
+ 2601 2602
* 295 45
* 298 45
+ 2604 2605
= 2606 1
+ 262 2602
+ 295 2605
= 2609 377
= 2605 1
* 280 45
+ 1299 2612
* 297 45
* 266 45
+ 2614 2615
= 2616 1
+ 265 2612
+ 297 2615
= 2619 435
= 2615 1
* 95 45
+ 1343 2622
+ 2622 1341
= 2624 1
+ 96 2622
+ 95 1341
= 2627 519
spec 47 95 109
refl 2626
law 2630
subst 2628 2622 95 2629 2631
+ 1 1341
= 2624 2633
spec 47 96 109
refl 2623
law 2636
subst 2634 1343 96 2635 2637
subst 2625 2626 280 2632 2638
* 266 1
* 79 1
+ 1367 2641
= 2640 2642
* 648 1
+ 2641 50
= 2644 2645
all 2646
spec 71 96 109
spec 2647 95 2648
spec 2643 45 2649
subst 2621 2623 280 2639 2650
refl 2618
law 2652
subst 2620 2612 280 2651 2653
+ 1 2615
= 2616 2655
spec 47 265 109
refl 2613
law 2658
subst 2656 1299 265 2657 2659
subst 2617 2618 281 2654 2660
* 298 1
+ 1466 2640
= 2662 2663
* 663 1
* 439 1
+ 2666 50
= 2665 2667
all 2668
spec 71 265 109
spec 2669 280 2670
spec 2664 45 2671
subst 2611 2613 281 2661 2672
refl 2608
law 2674
subst 2610 2602 281 2673 2675
+ 1 2605
= 2606 2677
spec 47 262 109
refl 2603
law 2680
subst 2678 2601 262 2679 2681
subst 2607 2608 282 2676 2682
* 299 1
* 295 1
+ 2685 2662
= 2684 2686
* 678 1
* 380 1
+ 2689 50
= 2688 2690
all 2691
spec 71 262 109
spec 2692 281 2693
spec 2687 45 2694
subst 2600 2603 282 2683 2695
refl 2597
law 2697
subst 2599 2591 282 2696 2698
+ 1 2594
= 2595 2700
spec 47 259 109
refl 2592
law 2703
subst 2701 2590 259 2702 2704
subst 2596 2597 283 2699 2705
* 300 1
* 294 1
+ 2708 2684
= 2707 2709
* 693 1
* 342 1
+ 2712 50
= 2711 2713
all 2714
spec 71 259 109
spec 2715 282 2716
spec 2710 45 2717
subst 2589 2592 283 2706 2718
refl 2586
law 2720
subst 2588 2580 283 2719 2721
+ 1 2583
= 2584 2723
spec 47 257 109
refl 2581
law 2726
subst 2724 2579 257 2725 2727
subst 2585 2586 284 2722 2728
* 301 1
* 292 1
+ 2731 2707
= 2730 2732
* 708 1
* 320 1
+ 2735 50
= 2734 2736
all 2737
spec 71 257 109
spec 2738 283 2739
spec 2733 45 2740
subst 2578 2581 284 2729 2741
= 231 46
refl 178
law 2744
subst 2743 101 284 1282 2745
subst 2575 2576 284 2742 2746
refl 180
law 2748
subst 2574 178 284 2747 2749
subst 2554 2558 2555 2572 2750
subst 2554 2555 284 2557 2751
refl 2551
law 2753
subst 2553 180 284 2752 2754
+ 1 238
= 239 2756
= 191 1
= 191 599
= 190 1
= 190 517
= 189 1
+ 255 264
+ 261 263
+ 2763 2764
+ 265 304
+ 302 303
+ 2766 2767
= 2768 1
+ 264 2764
+ 255 2770
+ 304 2767
+ 265 2772
= 2773 314
= 2772 1
+ 264 263
+ 261 2776
+ 304 303
+ 302 2778
= 2779 375
spec 1671 263 1672
refl 2777
law 2782
subst 2780 2776 1558 2781 2783
+ 304 375
+ 302 433
= 2785 2786
spec 1684 261 1685
spec 2787 263 2788
subst 2775 2777 1559 2784 2789
refl 2771
law 2791
subst 2774 2770 1559 2790 2792
+ 2766 1
= 2794 1678
spec 2546 264 2547
spec 2795 2764 2796
subst 2769 2771 1560 2793 2797
+ 2763 164
+ 2766 188
= 2800 2794
= 188 1
* 84 1939
* 111 1941
= 2804 1
* 84 960
* 84 1188
+ 2806 2807
* 111 962
* 111 1190
+ 2809 2810
= 2811 1
+ 261 2807
+ 302 2810
= 2814 375
= 2810 1
* 5 85
* 17 225
= 2818 61
refl 2817
law 2820
subst 2819 85 256 1096 2821
* 957 17
spec 2092 17 2093
* 110 17
* 1164 82
= 2826 960
refl 2825
law 2828
subst 2827 110 957 1167 2829
= 1 2826
spec 2104 17 2110
subst 2831 2825 2807 2832 2829
subst 2816 2825 2823 2830 2833
subst 2816 2823 2817 2824 2834
subst 2816 2817 263 2822 2835
refl 2813
law 2837
subst 2815 2807 263 2836 2838
+ 1 2810
= 2811 2840
= 2809 1
* 1 88
* 5 221
= 2844 50
refl 2843
law 2846
subst 2845 88 260 1260 2847
* 972 82
spec 2131 82 2132
* 117 82
* 116 80
= 2852 974
refl 2851
law 2854
subst 2853 117 972 1057 2855
= 1 2852
spec 1977 82 2141
subst 2857 2851 2806 2858 2855
subst 2842 2851 2849 2856 2859
subst 2842 2849 2843 2850 2860
subst 2842 2843 261 2848 2861
refl 2808
law 2863
subst 2841 2806 261 2862 2864
subst 2812 2813 2764 2839 2865
* 111 2024
+ 2809 112
= 2867 2868
spec 2158 960 2159
spec 2869 1188 2870
subst 2805 2808 2764 2866 2871
= 188 112
refl 164
law 2874
subst 2873 163 1939 2056 2875
subst 2802 2803 2764 2872 2876
refl 2799
law 2878
subst 2801 164 2764 2877 2879
+ 1 188
= 189 2881
= 147 1
* 81 2067
* 84 2069
= 2885 1
* 81 1023
* 81 1025
+ 2887 2888
* 84 1139
+ 2073 2890
= 2891 1
+ 255 2888
+ 265 2890
= 2894 314
= 2890 1
* 5 83
* 17 224
= 2898 61
refl 2897
law 2900
subst 2899 83 258 1102 2901
* 1184 82
spec 1962 82 1963
* 1212 82
* 85 80
= 2906 974
refl 2905
law 2908
subst 2907 1212 1184 1216 2909
= 1 2906
spec 1974 82 1980
subst 2911 2905 2888 2912 2909
subst 2896 2905 2903 2910 2913
subst 2896 2903 2897 2904 2914
subst 2896 2897 264 2902 2915
refl 2893
law 2917
subst 2895 2888 264 2916 2918
+ 1 2890
= 2891 2920
= 2073 1
* 1 89
= 2083 50
refl 2923
law 2925
subst 2924 89 254 1254 2926
* 955 17
spec 2001 17 2002
* 996 17
= 2095 960
refl 2930
law 2932
subst 2931 996 955 1002 2933
= 1 2095
spec 2013 17 2014
subst 2935 2930 2887 2936 2933
subst 2922 2930 2928 2934 2937
subst 2922 2928 2923 2929 2938
subst 2922 2923 255 2927 2939
refl 2889
law 2941
subst 2921 2887 255 2940 2942
subst 2892 2893 2763 2919 2943
* 84 2151
+ 2073 117
= 2945 2946
spec 2031 1023 2032
spec 2947 1025 2948
subst 2886 2889 2763 2944 2949
= 147 117
refl 161
law 2952
subst 2951 159 2067 2176 2953
subst 2883 2884 2763 2950 2954
refl 165
law 2956
subst 2882 161 2763 2955 2957
subst 2762 2799 2765 2880 2958
subst 2762 2765 1560 2798 2959
refl 166
law 2961
subst 2761 165 1560 2960 2962
subst 2760 1561 1479 1619 2963
refl 167
law 2965
subst 2759 166 1479 2964 2966
subst 2758 1480 289 1555 2967
refl 182
law 2969
subst 2757 167 289 2968 2970
subst 240 2551 2200 2755 2971
subst 240 2200 276 2550 2972
subst 240 276 241 2199 2973
subst 240 241 183 253 2974
mp 184 220 2975
intro 2976
+ 46 245
+ 231 732
= 2978 2979
= 1 236
subst 2981 94 101 109 1879
+ 178 176
refl 2983
law 2984
subst 2980 101 94 2982 2985
mp 181 2977 2986
mp 173 174 2987
intro 2988
mp 158 160 2989
intro 2990
mp 143 109 2991
intro 2992
gen 2993
mp 105 109 2994
intro 2995
dne 2996
mp 127 109 2997
intro 2998
gen 2999
mp 108 109 3000
intro 3001
dne 3002
intro 3003
gen 3004
gen 3005
gen 3006
gen 3007
gen 3008
gen 3009
gen 3010
gen 3011
intro 3012
s 1
* 60 3014
* 5 3014
* 17 3016
= 3015 3017
imp 75 3018
all 3019
* 50 0
* 5 732
= 3021 3022
ind 75
* 60 0
= 3025 1
= 0 1
* 5 0
* 17 0
= 3029 61
= 1 3028
mul0 1
law 3032
refl 732
law 3034
subst 3031 732 0 3033 3035
refl 3028
law 3037
subst 3030 0 732 3036 3038
= 1 3029
mul0 5
law 3041
subst 3040 3028 0 3042 3038
subst 3027 3028 3022 3039 3043
mul0 50
law 3045
subst 3026 0 3022 3044 3046
mp 3023 3024 3047
* 185 6
= 3049 1
+ 73 60
* 185 5
+ 3052 185
= 3053 1
+ 74 60
* 82 60
+ 3056 185
= 3057 1
+ 50 5
* 17 3059
+ 60 17
* 82 3061
= 3062 162
* 17 6
= 1 3064
mulS 5 1
law 3066
refl 3016
law 3068
subst 3065 3016 3059 3067 3069
refl 3060
law 3071
subst 3063 3059 3016 3070 3072
= 1 3062
+ 60 1
* 82 3075
+ 3056 162
= 3076 3077
* 80 8
+ 186 964
= 3079 3080
all 3081
spec 65 17 109
spec 3082 50 3083
spec 3078 5 3084
subst 3074 3060 3055 3085 3072
subst 3058 3060 3017 3073 3086
+ 1 185
= 3053 3088
refl 3051
law 3090
subst 3089 73 74 109 3091
subst 3054 3055 3017 3087 3092
mulS 60 1
law 3094
subst 3050 3051 3017 3093 3095
intro 3096
gen 3097
mp 3020 3048 3098
gen 3099
gen 3100
mp 78 3013 3101
intro 3102
+ 82 17
* 3104 5
= 3105 1
* 1 18
* 5 3104
= 3108 1
+ 1023 55
+ 1025 1188
= 3111 1
+ 61 55
+ 144 1188
+ 144 1
= 3114 3115
spec 57 1 109
spec 56 5 3117
refl 3113
law 3119
subst 3116 55 50 3118 3120
+ 1 1188
= 3111 3122
spec 56 17 3117
refl 3110
law 3125
subst 3123 1023 61 3124 3126
subst 3112 3113 68 3121 3127
+ 82 1
* 5 3129
+ 1025 50
= 3130 3131
spec 65 1 109
spec 64 17 3133
spec 3132 5 3134
subst 3109 3110 68 3128 3135
* 3104 1
* 1 3104
= 3137 3138
spec 57 18 109
spec 3139 1 3140
subst 3106 3107 68 3136 3141
gen 3142
gen 3143
gen 3144
mp 72 3103 3145
intro 3146
+ 5 3014
* 17 3148
* 17 3014
+ 60 3150
= 3149 3151
imp 63 3152
all 3153
+ 1 0
* 5 3155
+ 50 3028
= 3156 3157
ind 63
+ 5 0
* 17 3160
= 3161 1
= 60 1
+ 50 0
+ 60 0
= 3165 3075
refl 3164
law 3167
subst 3166 0 3028 3043 3168
= 1 3165
add0 50
law 3171
subst 3170 3164 50 3172 3168
subst 3163 3164 3157 3169 3173
= 3161 61
add0 1
law 3176
refl 3156
law 3178
subst 3175 3155 1 3177 3179
subst 3162 50 3157 3174 3180
mp 3158 3159 3181
+ 17 6
* 82 3183
= 3184 1
* 17 9
s 18
* 82 3187
= 3188 1
+ 59 17
* 82 18
+ 3191 82
= 3192 1
+ 62 17
+ 185 144
+ 3195 82
= 3196 1
+ 61 17
+ 60 3198
+ 144 82
+ 185 3200
+ 185 1
= 3201 3202
* 82 6
= 1 3204
mulS 17 1
law 3206
refl 3150
law 3208
subst 3205 3150 3198 3207 3209
refl 3199
law 3211
subst 3203 3198 3150 3210 3212
+ 3195 1
+ 185 3115
= 3214 3215
+ 204 5
+ 3217 1
+ 204 8
= 3218 3219
all 3220
spec 23 60 109
spec 3221 61 3222
spec 3216 17 3223
subst 3197 3199 3151 3213 3224
+ 1 82
= 3192 3226
refl 3190
law 3228
subst 3227 59 62 109 3229
subst 3193 3194 3151 3225 3230
mulS 17 8
law 3232
subst 3189 3190 3151 3231 3233
= 3184 162
addS 5 1
law 3236
refl 3149
law 3238
subst 3235 3148 9 3237 3239
subst 3185 3186 3151 3234 3240
intro 3241
gen 3242
mp 3154 3182 3243
gen 3244
gen 3245
mp 66 3147 3246
intro 3247
* 3014 5
= 3016 3249
imp 56 3250
all 3251
= 732 42
ind 56
= 3028 1
* 0 5
= 1 3256
spec 43 1 109
refl 42
law 3259
subst 3257 42 0 3258 3260
subst 3255 0 42 3261 3033
mp 3253 3254 3262
= 3064 1
= 3061 1
+ 55 5
* 6 17
= 1 3267
spec 53 1 109
spec 52 5 3269
refl 3249
law 3271
subst 3268 3249 3266 3270 3272
+ 1 17
= 3061 3274
refl 3059
law 3276
subst 3275 50 55 109 3277
subst 3265 3266 3249 3273 3278
subst 3264 3059 3249 3279 3067
intro 3280
gen 3281
mp 3252 3263 3282
gen 3283
mp 58 3248 3284
intro 3285
* 6 3014
+ 3016 3014
= 3287 3288
imp 52 3289
all 3290
* 3014 0
+ 732 0
= 3292 3293
ind 52
* 6 0
= 3296 1
+ 3028 0
= 1 3298
add0 732
law 3300
refl 3293
law 3302
subst 3299 3293 732 3301 3303
subst 3027 732 3293 3304 3036
mul0 3014
law 3306
subst 3297 0 3293 3305 3307
mp 3294 3295 3308
s 17
* 3310 6
= 3311 1
+ 49 6
* 3310 5
+ 3314 3310
= 3315 1
+ 51 6
+ 60 5
+ 3318 3310
= 3319 1
+ 51 5
s 3321
+ 3318 17
s 3323
= 3324 1
+ 3059 1
s 3326
+ 3061 5
s 3328
= 3329 1
+ 3059 3014
+ 3061 6
+ 1 6
= 3332 3333
refl 3331
law 3335
subst 3334 3059 3016 3070 3336
= 1 3332
addS 3059 1
law 3339
subst 3338 3331 3327 3340 3336
subst 3330 3331 3288 3337 3341
= 3324 3014
+ 3318 1
+ 3075 5
= 3344 3345
+ 185 5
+ 3347 1
+ 3202 5
= 3348 3349
all 3350
spec 29 50 109
spec 3351 1 3352
spec 3346 5 3353
refl 3322
law 3355
subst 3343 3321 3326 3354 3356
subst 3325 3327 3288 3342 3357
addS 51 5
law 3359
subst 3320 3322 3288 3358 3360
+ 1 3310
= 3315 3362
refl 3313
law 3364
subst 3363 49 51 109 3365
subst 3316 3317 3288 3361 3366
mulS 6 1
law 3368
subst 3312 3313 3288 3367 3369
intro 3370
gen 3371
mp 3291 3309 3372
gen 3373
mp 54 3286 3374
intro 3375
* 5 45
= 3377 1
+ 732 1
+ 3028 5
= 3380 1
spec 3 1 109
= 3380 13
refl 3379
law 3384
subst 3383 732 0 3033 3385
subst 3381 2 1 3382 3386
mulS 1 0
law 3388
subst 3378 3379 1 3387 3389
gen 3390
mp 48 3376 3391
intro 3392
* 0 3014
= 3394 0
imp 43 3395
all 3396
* 0 0
= 3398 0
ind 43
mul0 0
law 3401
mp 3399 3400 3402
* 0 6
= 3404 1
+ 42 0
+ 3256 0
= 3407 1
add0 42
law 3409
subst 3408 42 0 109 3410
mulS 0 1
law 3412
subst 3405 3406 0 3411 3413
intro 3414
gen 3415
mp 3397 3403 3416
mp 44 3393 3417
intro 3418
+ 17 3014
= 3420 3148
imp 3421 37
imp 38 3422
all 3423
= 3160 3155
= 5 1
imp 3425 3426
ind 38
= 17 1
+ 17 0
= 3430 1
subst 3431 3155 1 3177 109
= 1 3430
add0 5
law 3434
refl 3160
law 3436
subst 3433 3160 5 3435 3437
subst 3429 3160 1 3432 3438
intro 3439
mp 3427 3428 3440
s 25
= 3442 9
inj 25 8
law 3444
+ 82 5
s 3446
= 3447 1
+ 82 6
= 3449 1
subst 3450 3148 9 3237 109
= 1 3449
addS 17 1
law 3453
refl 3420
law 3455
subst 3452 3420 3442 3454 3456
subst 3448 3420 9 3451 3457
mp 3443 3445 3458
mp 36 109 3459
intro 3460
intro 3461
gen 3462
mp 3424 3441 3463
gen 3464
gen 3465
mp 41 3419 3466
intro 3467
+ 82 18
= 3469 1
+ 3104 5
= 3471 1
+ 5 17
+ 3473 1
+ 17 82
+ 3475 1
+ 17 3129
= 3476 3477
+ 3446 1
+ 82 8
= 3479 3480
all 3481
spec 23 5 109
spec 3482 17 3483
spec 3478 1 3484
= 3471 13
= 3129 3226
spec 15 17 109
spec 3487 5 3488
refl 19
law 3490
subst 3486 18 3473 3489 3491
subst 3472 3474 31 3485 3492
= 1 3471
+ 3104 1
+ 82 25
= 3495 3496
+ 80 5
+ 3498 1
+ 80 8
= 3499 3500
all 3501
spec 23 17 109
spec 3502 5 3503
spec 3497 1 3504
subst 3494 19 20 3505 3491
subst 3470 19 31 3493 3506
gen 3507
gen 3508
gen 3509
mp 35 3468 3510
intro 3511
+ 17 13
+ 3446 17
= 1 3514
spec 3502 1 3503
spec 3481 5 3516
refl 26
law 3518
subst 3515 26 3513 3517 3519
= 3469 3129
= 25 3274
spec 15 5 109
spec 3522 1 3523
refl 20
law 3525
subst 3521 8 13 3524 3526
subst 3470 3513 26 3520 3527
subst 3472 20 26 3528 3505
gen 3529
gen 3530
gen 3531
mp 30 3512 3532
intro 3533
+ 18 3014
+ 17 3148
= 3535 3536
imp 21 3537
all 3538
+ 8 0
+ 5 3155
= 3540 3541
ind 21
+ 18 0
= 3544 1
= 18 25
= 1 3160
refl 3155
law 3548
subst 3547 3155 1 3177 3549
refl 8
law 3551
subst 3546 1 3155 3550 3552
add0 8
law 3554
subst 3545 8 3541 3553 3555
mp 3542 3543 3556
+ 3104 6
= 3558 1
s 19
s 3471
= 3561 1
s 20
s 3469
= 3564 1
+ 17 9
+ 82 3187
= 3567 3129
= 1 3183
refl 3148
law 3570
subst 3569 3148 9 3237 3571
refl 3566
law 3573
subst 3568 9 3148 3572 3574
= 1 3567
addS 17 8
law 3577
subst 3576 3566 3563 3578 3574
subst 3565 3566 3536 3575 3579
= 3561 3014
refl 3560
law 3582
subst 3581 19 20 109 3583
subst 3562 3563 3536 3580 3584
addS 18 1
law 3586
subst 3559 3560 3536 3585 3587
intro 3588
gen 3589
mp 3539 3557 3590
gen 3591
gen 3592
mp 24 3534 3593
intro 3594
+ 3014 5
= 3148 3596
imp 14 3597
all 3598
= 3155 2
ind 14
= 3160 1
+ 0 5
= 1 3603
refl 2
law 3605
subst 3604 2 1 3382 3606
subst 3602 1 2 3607 3177
mp 3600 3601 3608
= 3183 1
= 3187 1
s 13
+ 6 17
= 1 3613
spec 11 1 109
spec 10 5 3615
refl 3596
law 3617
subst 3614 3596 3612 3616 3618
= 3187 3014
refl 9
law 3621
subst 3620 8 13 109 3622
subst 3611 3612 3596 3619 3623
subst 3610 9 3596 3624 3237
intro 3625
gen 3626
mp 3599 3609 3627
gen 3628
mp 16 3595 3629
intro 3630
+ 6 3014
s 3148
= 3632 3633
imp 10 3634
all 3635
+ 3014 0
s 3155
= 3637 3638
ind 10
+ 6 0
= 3641 1
= 6 3014
refl 3014
law 3644
subst 3643 1 3155 3550 3645
add0 3014
law 3647
subst 3642 3014 3638 3646 3648
mp 3639 3640 3649
+ 3310 6
= 3651 1
s 7
+ 3310 5
s 3654
= 3655 1
s 9
s 3187
= 3658 3014
refl 3657
law 3660
subst 3659 9 3148 3572 3661
= 3655 3014
refl 3653
law 3664
subst 3663 7 9 109 3665
subst 3656 3657 3633 3662 3666
addS 6 1
law 3668
subst 3652 3653 3633 3667 3669
intro 3670
gen 3671
mp 3636 3650 3672
gen 3673
mp 12 3631 3674
intro 3675
+ 0 3014
= 3677 3014
imp 3 3678
all 3679
+ 0 0
= 3681 0
ind 3
add0 0
law 3684
mp 3682 3683 3685
+ 0 6
= 3687 1
s 2
s 3603
= 3690 3014
refl 3689
law 3692
subst 3691 2 1 109 3693
addS 0 1
law 3695
subst 3688 3689 3014 3694 3696
intro 3697
gen 3698
mp 3680 3686 3699
mp 4 3676 3700"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((((n1 * n6) + (n0 * n7)) * n8) + (((n0 * n6) + (n1 * n7)) * n9)))) = (n3 + (n4 + ((((n0 * n6) + (n1 * n7)) * n8) + (((n1 * n6) + (n0 * n7)) * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((((n1 * n6) + (n0 * n7)) * n8) + (((n0 * n6) + (n1 * n7)) * n9)))) = (n3 + (n4 + ((((n0 * n6) + (n1 * n7)) * n8) + (((n1 * n6) + (n0 * n7)) * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9)))))))))))))))) :=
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
