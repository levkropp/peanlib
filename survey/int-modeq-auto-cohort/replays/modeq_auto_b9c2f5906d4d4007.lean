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
  peanis_table% "v n9
v n6
v n10
v n1
* 2 3
v n11
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n8
v n7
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
v n5
+ 0 26
v n2
+ 1 28
+ 29 8
+ 27 30
v n4
+ 11 32
v n3
+ 12 34
+ 35 15
+ 33 36
= 31 37
imp 38 19
all 39
imp 40 19
imp 41 19
all 42
imp 43 19
+ 28 8
+ 26 45
+ 34 15
+ 32 47
= 46 48
imp 49 19
all 50
imp 51 19
imp 52 19
all 53
imp 54 19
imp 44 55
imp 25 56
all 57
all 58
all 59
all 60
all 61
all 62
all 63
all 64
all 65
all 66"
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
v n9
v n6
v n10
* 75 5
v n11
* 77 1
+ 76 78
+ 74 79
+ 73 80
v n8
v n7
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
+ 75 74
v n3
+ 83 98
v n12
* 100 1
+ 84 101
+ 99 102
+ 97 103
v n5
+ 73 105
v n4
+ 82 107
* 100 5
+ 109 78
+ 108 110
+ 106 111
= 104 112
imp 113 90
all 114
imp 115 90
imp 116 90
all 117
imp 118 90
+ 98 102
+ 74 120
+ 107 110
+ 105 122
= 121 123
imp 124 90
all 125
imp 126 90
imp 127 90
all 128
imp 129 90
imp 119 130
+ 77 83
v n13
* 133 1
+ 109 134
+ 108 135
+ 132 136
* 133 5
+ 138 101
+ 106 139
+ 97 140
= 137 141
imp 142 90
all 143
imp 144 90
imp 145 90
all 146
imp 147 90
+ 107 135
+ 83 149
+ 105 139
+ 74 151
= 150 152
imp 153 90
all 154
imp 155 90
imp 156 90
all 157
imp 158 90
imp 148 159
v n14
* 161 1
+ 138 162
+ 105 163
+ 82 164
* 161 5
+ 166 134
+ 74 167
+ 83 168
= 165 169
imp 170 90
all 171
imp 172 90
imp 173 90
all 174
imp 175 90
v n15
* 177 1
+ 166 178
+ 74 179
+ 73 180
* 177 5
+ 182 162
+ 83 183
+ 82 184
= 181 185
imp 186 90
all 187
imp 188 90
imp 189 90
all 190
imp 191 90
+ 17 98
* 133 193
+ 194 162
+ 105 195
+ 82 196
* 161 193
+ 198 134
+ 74 199
+ 83 200
= 197 201
imp 202 90
all 203
imp 204 90
+ 5 17
spec 190 206 96
* 100 206
+ 98 1
* 133 209
+ 208 210
+ 107 211
+ 83 212
* 133 206
* 100 209
+ 214 215
+ 105 216
+ 74 217
= 213 218
spec 203 209 96
* 100 98
* 133 17
+ 221 222
+ 82 223
+ 77 224
* 225 0
* 133 98
* 100 17
+ 227 228
+ 73 229
+ 75 230
* 231 45
+ 226 232
* 137 45
* 141 0
+ 234 235
+ 233 236
* 231 0
* 225 45
+ 238 239
* 141 45
* 137 0
+ 241 242
+ 240 243
= 237 244
+ 213 244
+ 218 244
= 246 247
+ 107 5
* 161 249
+ 194 250
+ 105 251
+ 82 252
+ 253 1
* 133 249
+ 198 255
+ 74 256
+ 83 257
+ 258 1
= 254 259
= 253 258
imp 260 261
+ 98 107
* 161 263
+ 105 17
* 177 265
+ 264 266
+ 74 267
+ 73 268
+ 269 1
= 270 8
= 269 5
imp 271 272
all 273
spec 40 213 96
spec 274 218 275
spec 262 244 276
mp 248 277 96
intro 278
* 161 107
+ 280 227
+ 75 281
+ 77 282
* 283 0
* 133 107
* 161 98
+ 285 286
+ 73 287
+ 100 288
* 289 45
+ 284 290
* 161 17
+ 292 138
+ 97 293
+ 132 294
* 295 45
+ 100 82
+ 222 166
+ 106 298
+ 297 299
* 300 0
+ 296 301
+ 291 302
+ 253 303
= 304 1
+ 218 237
+ 258 303
= 259 307
* 289 0
* 283 45
+ 309 310
* 300 45
* 295 0
+ 312 313
+ 311 314
= 1 315
refl 237
law 317
subst 316 237 244 96 318
refl 247
law 320
subst 308 244 237 319 321
* 1 100
* 1 133
* 5 100
* 5 133
* 17 100
* 17 133
* 98 100
* 98 133
+ 75 77
+ 73 331
+ 82 332
+ 83 333
+ 74 334
+ 105 335
+ 107 336
+ 330 337
+ 329 338
+ 328 339
+ 327 340
+ 326 341
+ 325 342
+ 324 343
+ 323 344
+ 258 315
= 1 346
= 346 1
+ 105 74
+ 329 349
+ 328 350
+ 326 351
+ 323 352
+ 107 334
+ 330 354
+ 327 355
+ 325 356
+ 324 357
+ 353 358
* 17 161
* 98 161
* 107 133
+ 74 83
+ 362 363
+ 361 364
+ 360 365
+ 326 366
* 5 161
* 107 161
+ 77 100
+ 75 370
+ 73 371
+ 82 372
+ 105 373
+ 369 374
+ 330 375
+ 328 376
+ 368 377
+ 367 378
= 379 1
+ 352 358
+ 323 381
+ 366 378
+ 326 383
+ 326 1
= 384 385
= 383 1
+ 325 341
+ 324 388
+ 326 389
+ 83 373
+ 74 391
+ 105 392
+ 369 393
+ 362 394
+ 361 395
+ 330 396
+ 328 397
+ 368 398
+ 360 399
= 400 1
+ 326 388
+ 324 402
+ 360 398
+ 368 404
+ 368 1
= 405 406
+ 328 1
+ 360 408
+ 360 1
+ 328 410
= 409 411
* 98 177
+ 413 8
+ 413 1
+ 5 415
= 414 416
all 417
spec 34 326 96
spec 418 325 419
spec 412 341 420
refl 403
law 422
subst 407 402 343 421 423
+ 360 406
+ 368 410
= 425 426
spec 418 324 419
spec 427 388 428
subst 401 403 344 424 429
+ 351 358
+ 326 431
+ 365 378
+ 360 433
= 434 410
= 433 1
+ 327 339
+ 325 437
+ 324 438
+ 328 439
+ 330 395
+ 328 441
+ 368 442
+ 361 443
= 444 1
+ 328 438
+ 324 446
+ 361 442
+ 368 448
= 449 406
= 448 1
+ 328 437
+ 325 452
+ 361 441
+ 328 454
= 455 408
+ 330 1
+ 361 457
+ 361 1
+ 330 459
= 458 460
* 107 177
+ 462 8
+ 462 1
+ 5 464
= 463 465
all 466
spec 34 328 96
spec 467 327 468
spec 461 339 469
refl 453
law 471
subst 456 452 341 470 472
+ 361 408
+ 328 459
= 474 475
spec 467 325 468
spec 476 437 477
subst 451 453 388 473 478
refl 447
law 480
subst 450 446 388 479 481
+ 361 406
+ 368 459
= 483 484
spec 467 324 468
spec 485 438 486
subst 445 447 389 482 487
+ 350 358
+ 328 489
+ 364 378
+ 361 491
= 492 459
= 491 1
+ 327 338
+ 325 495
+ 324 496
+ 329 497
+ 330 394
+ 328 499
+ 368 500
+ 362 501
= 502 1
+ 329 496
+ 324 504
+ 362 500
+ 368 506
= 507 406
= 506 1
+ 329 495
+ 325 510
+ 362 499
+ 328 512
= 513 408
+ 362 457
+ 362 1
+ 330 516
= 515 517
* 105 161
+ 519 8
+ 519 1
+ 5 521
= 520 522
all 523
spec 34 329 96
spec 524 327 525
spec 518 338 526
refl 511
law 528
subst 514 510 437 527 529
+ 362 408
+ 328 516
= 531 532
spec 524 325 525
spec 533 495 534
subst 509 511 438 530 535
refl 505
law 537
subst 508 504 438 536 538
+ 362 406
+ 368 516
= 540 541
spec 524 324 525
spec 542 496 543
subst 503 505 439 539 544
+ 349 358
+ 329 546
+ 363 378
+ 362 548
= 549 516
= 548 1
+ 107 335
+ 330 552
+ 327 553
+ 325 554
+ 324 555
+ 105 556
+ 105 391
+ 369 558
+ 330 559
+ 328 560
+ 368 561
+ 74 562
= 563 1
+ 105 555
+ 324 565
+ 74 561
+ 368 567
= 568 406
= 567 1
+ 105 554
+ 325 571
+ 74 560
+ 328 573
= 574 408
= 573 1
+ 105 553
+ 327 577
+ 74 559
+ 330 579
= 580 457
= 579 1
+ 105 552
+ 330 583
+ 74 558
+ 369 585
+ 369 1
= 586 587
+ 105 1
+ 74 589
+ 74 1
+ 105 591
= 590 592
+ 83 8
+ 83 1
+ 5 595
= 594 596
all 597
spec 34 105 96
spec 598 107 599
spec 593 335 600
refl 584
law 602
subst 588 583 337 601 603
+ 74 587
+ 369 591
= 605 606
spec 598 330 599
spec 607 552 608
subst 582 584 338 604 609
refl 578
law 611
subst 581 577 338 610 612
+ 74 457
+ 330 591
= 614 615
spec 598 327 599
spec 616 553 617
subst 576 578 495 613 618
refl 572
law 620
subst 575 571 495 619 621
+ 74 408
+ 328 591
= 623 624
spec 598 325 599
spec 625 554 626
subst 570 572 496 622 627
refl 566
law 629
subst 569 565 496 628 630
+ 74 406
+ 368 591
= 632 633
spec 598 324 599
spec 634 555 635
subst 564 566 497 631 636
+ 74 358
+ 105 638
+ 83 378
+ 74 640
= 641 591
= 640 1
+ 74 357
+ 324 644
+ 83 377
+ 368 646
= 647 406
= 646 1
+ 74 356
+ 325 650
+ 83 376
+ 328 652
= 653 408
= 652 1
+ 74 355
+ 327 656
+ 83 375
+ 330 658
= 659 457
= 658 1
+ 74 354
+ 330 662
+ 83 374
+ 369 664
= 665 587
+ 83 589
+ 105 595
= 667 668
+ 82 8
+ 82 1
+ 5 671
= 670 672
all 673
spec 34 74 96
spec 674 107 675
spec 669 334 676
refl 663
law 678
subst 666 662 552 677 679
+ 83 587
+ 369 595
= 681 682
spec 674 330 675
spec 683 354 684
subst 661 663 553 680 685
refl 657
law 687
subst 660 656 553 686 688
+ 83 457
+ 330 595
= 690 691
spec 674 327 675
spec 692 355 693
subst 655 657 554 689 694
refl 651
law 696
subst 654 650 554 695 697
+ 83 408
+ 328 595
= 699 700
spec 674 325 675
spec 701 356 702
subst 649 651 555 698 703
refl 645
law 705
subst 648 644 555 704 706
+ 83 406
+ 368 595
= 708 709
spec 674 324 675
spec 710 357 711
subst 643 645 556 707 712
refl 639
law 714
subst 642 638 556 713 715
+ 363 1
+ 74 595
= 717 718
+ 83 5
+ 720 1
= 721 594
all 722
spec 23 105 96
spec 723 74 724
spec 719 358 725
subst 551 639 557 716 726
subst 551 557 497 637 727
refl 547
law 729
subst 550 546 497 728 730
+ 364 1
+ 362 717
= 732 733
+ 519 5
+ 735 1
= 736 520
all 737
spec 23 329 96
spec 738 349 739
spec 734 358 740
subst 494 547 498 731 741
subst 494 498 439 545 742
refl 490
law 744
subst 493 489 439 743 745
+ 365 1
+ 361 732
= 747 748
+ 462 5
+ 750 1
= 751 463
all 752
spec 23 328 96
spec 753 350 754
spec 749 358 755
subst 436 490 440 746 756
subst 436 440 389 488 757
refl 432
law 759
subst 435 431 389 758 760
+ 366 1
+ 360 747
= 762 763
+ 413 5
+ 765 1
= 766 414
all 767
spec 23 326 96
spec 768 351 769
spec 764 358 770
subst 387 432 390 761 771
subst 387 390 344 430 772
refl 382
law 774
subst 386 381 344 773 775
+ 367 1
+ 326 762
= 777 778
+ 360 5
+ 780 1
+ 360 8
= 781 782
all 783
spec 23 323 96
spec 784 352 785
spec 779 358 786
subst 380 382 345 776 787
+ 353 237
+ 367 315
= 790 777
= 315 1
+ 73 75
+ 330 793
+ 327 794
+ 82 77
+ 83 796
+ 107 797
+ 325 798
+ 324 799
+ 795 800
+ 369 331
+ 330 802
+ 73 100
+ 82 804
+ 105 805
+ 328 806
+ 368 807
+ 803 808
= 809 1
+ 325 355
+ 324 811
+ 327 812
+ 328 375
+ 368 814
+ 330 815
= 816 1
+ 327 811
+ 324 818
+ 330 814
+ 368 820
= 821 406
+ 330 408
+ 328 457
= 823 824
+ 369 8
+ 5 587
= 826 827
all 828
spec 34 327 96
spec 829 325 830
spec 825 355 831
refl 819
law 833
subst 822 818 357 832 834
+ 330 406
+ 368 457
= 836 837
spec 829 324 830
spec 838 811 839
subst 817 819 358 835 840
+ 794 800
+ 327 842
+ 802 808
+ 330 844
= 845 457
= 844 1
+ 325 354
+ 324 848
+ 330 849
+ 328 374
+ 368 851
+ 369 852
= 853 1
+ 330 848
+ 324 855
+ 369 851
+ 368 857
= 858 406
+ 369 408
+ 328 587
= 860 861
* 105 177
+ 863 8
+ 863 1
+ 5 865
= 864 866
all 867
spec 34 330 96
spec 868 325 869
spec 862 354 870
refl 856
law 872
subst 859 855 811 871 873
+ 369 406
+ 368 587
= 875 876
spec 868 324 869
spec 877 848 878
subst 854 856 812 874 879
+ 793 800
+ 330 881
+ 331 808
+ 369 883
= 884 587
= 883 1
+ 82 331
+ 83 887
+ 107 888
+ 325 889
+ 324 890
+ 73 891
+ 73 370
+ 82 893
+ 105 894
+ 328 895
+ 368 896
+ 75 897
= 898 1
+ 73 890
+ 324 900
+ 75 896
+ 368 902
= 903 406
= 902 1
+ 73 889
+ 325 906
+ 75 895
+ 328 908
= 909 408
= 908 1
+ 73 888
+ 107 912
+ 75 894
+ 105 914
= 915 589
= 914 1
+ 73 887
+ 83 918
+ 75 893
+ 82 920
= 921 671
+ 73 1
+ 75 923
+ 75 1
+ 73 925
= 924 926
+ 77 8
+ 77 1
+ 5 929
= 928 930
all 931
spec 34 73 96
spec 932 82 933
spec 927 331 934
refl 919
law 936
subst 922 918 333 935 937
+ 75 671
+ 82 925
= 939 940
spec 932 83 933
spec 941 887 942
subst 917 919 334 938 943
refl 913
law 945
subst 916 912 334 944 946
+ 75 589
+ 105 925
= 948 949
spec 932 107 933
spec 950 888 951
subst 911 913 354 947 952
refl 907
law 954
subst 910 906 354 953 955
+ 75 408
+ 328 925
= 957 958
spec 932 325 933
spec 959 889 960
subst 905 907 848 956 961
refl 901
law 963
subst 904 900 848 962 964
+ 75 406
+ 368 925
= 966 967
spec 932 324 933
spec 968 890 969
subst 899 901 849 965 970
+ 75 800
+ 73 972
+ 77 808
+ 75 974
= 975 925
= 974 1
+ 75 799
+ 324 978
+ 77 807
+ 368 980
= 981 406
= 980 1
+ 75 798
+ 325 984
+ 77 806
+ 328 986
= 987 408
= 986 1
+ 75 797
+ 107 990
+ 77 805
+ 105 992
= 993 589
= 992 1
+ 75 796
+ 83 996
+ 77 804
+ 82 998
= 999 671
+ 77 923
+ 73 929
= 1001 1002
+ 100 8
+ 100 1
+ 5 1005
= 1004 1006
all 1007
spec 34 75 96
spec 1008 82 1009
spec 1003 77 1010
refl 997
law 1012
subst 1000 996 887 1011 1013
+ 77 671
+ 82 929
= 1015 1016
spec 1008 83 1009
spec 1017 796 1018
subst 995 997 888 1014 1019
refl 991
law 1021
subst 994 990 888 1020 1022
+ 77 589
+ 105 929
= 1024 1025
spec 1008 107 1009
spec 1026 797 1027
subst 989 991 889 1023 1028
refl 985
law 1030
subst 988 984 889 1029 1031
+ 77 408
+ 328 929
= 1033 1034
spec 1008 325 1009
spec 1035 798 1036
subst 983 985 890 1032 1037
refl 979
law 1039
subst 982 978 890 1038 1040
+ 77 406
+ 368 929
= 1042 1043
spec 1008 324 1009
spec 1044 799 1045
subst 977 979 891 1041 1046
refl 973
law 1048
subst 976 972 891 1047 1049
+ 331 1
+ 75 929
= 1051 1052
+ 77 5
+ 1054 1
= 1055 928
all 1056
spec 23 73 96
spec 1057 75 1058
spec 1053 800 1059
subst 886 973 892 1050 1060
subst 886 892 849 971 1061
refl 882
law 1063
subst 885 881 849 1062 1064
+ 802 1
+ 369 1051
= 1066 1067
+ 863 5
+ 1069 1
= 1070 864
all 1071
spec 23 330 96
spec 1072 793 1073
spec 1068 800 1074
subst 847 882 850 1065 1075
subst 847 850 812 880 1076
refl 843
law 1078
subst 846 842 812 1077 1079
+ 803 1
+ 330 1066
= 1081 1082
+ 369 5
+ 1084 1
= 1085 826
all 1086
spec 23 327 96
spec 1087 794 1088
spec 1083 800 1089
subst 810 843 813 1080 1090
subst 810 813 358 841 1091
+ 795 236
+ 803 314
= 1094 1081
= 314 1
+ 800 0
add0 800
law 1098
+ 800 235
+ 808 313
+ 808 1
= 1101 1102
= 313 1
+ 74 793
+ 105 1105
+ 326 1106
+ 323 1107
* 1108 0
mul0 1108
law 1110
* 1 0
= 313 1112
= 295 1
+ 74 75
+ 105 73
+ 326 1116
+ 323 1117
+ 1115 1118
+ 83 77
+ 360 1115
+ 326 1121
+ 1120 1122
= 1123 1
+ 105 793
+ 326 1125
+ 323 1126
+ 74 1127
+ 74 331
+ 360 1129
+ 326 1130
+ 83 1131
= 1132 1
+ 74 1126
+ 323 1134
+ 83 1130
+ 326 1136
= 1137 385
= 1136 1
+ 74 1125
+ 326 1140
+ 83 1129
+ 360 1142
= 1143 410
+ 83 591
= 1145 718
spec 674 105 675
spec 1146 793 1147
refl 1141
law 1149
subst 1144 1140 1106 1148 1150
+ 83 410
+ 360 595
= 1152 1153
spec 674 326 675
spec 1154 1125 1155
subst 1139 1141 1107 1151 1156
refl 1135
law 1158
subst 1138 1134 1107 1157 1159
+ 83 385
+ 326 595
= 1161 1162
spec 674 323 675
spec 1163 1126 1164
subst 1133 1135 1108 1160 1165
+ 75 1118
+ 74 1167
+ 77 1122
+ 83 1169
= 1170 595
= 1169 1
+ 75 1117
+ 323 1173
+ 77 1121
+ 326 1175
= 1176 385
= 1175 1
+ 75 1116
+ 326 1179
+ 77 1115
+ 360 1181
= 1182 410
= 1181 1
+ 75 73
+ 105 1185
+ 77 75
+ 74 1187
= 1188 591
+ 1 77
= 929 1190
spec 15 75 96
spec 1191 73 1192
refl 1186
law 1194
subst 1189 1185 793 1193 1195
+ 77 591
+ 74 929
= 1197 1198
spec 1008 105 1009
spec 1199 73 1200
subst 1184 1186 1125 1196 1201
refl 1180
law 1203
subst 1183 1179 1125 1202 1204
+ 77 410
+ 360 929
= 1206 1207
spec 1008 326 1009
spec 1208 1116 1209
subst 1178 1180 1126 1205 1210
refl 1174
law 1212
subst 1177 1173 1126 1211 1213
+ 77 385
+ 326 929
= 1215 1216
spec 1008 323 1009
spec 1217 1117 1218
subst 1172 1174 1127 1214 1219
refl 1168
law 1221
subst 1171 1167 1127 1220 1222
+ 1120 1
+ 83 929
= 1224 1225
+ 82 5
+ 1227 1
= 1228 670
all 1229
spec 23 74 96
spec 1230 75 1231
spec 1226 1118 1232
subst 1124 1168 1128 1223 1233
subst 1124 1128 1108 1166 1234
+ 1115 140
+ 1120 294
= 1237 1224
= 294 1
+ 323 326
+ 1116 1240
+ 326 360
+ 1115 1242
= 1243 1
+ 326 73
+ 323 1245
+ 105 1246
+ 360 75
+ 326 1248
+ 74 1249
= 1250 1
+ 105 1245
+ 323 1252
+ 74 1248
+ 326 1254
= 1255 385
+ 74 410
+ 360 591
= 1257 1258
spec 598 326 599
spec 1259 73 1260
refl 1253
law 1262
subst 1256 1252 1117 1261 1263
+ 74 385
+ 326 591
= 1265 1266
spec 598 323 599
spec 1267 1245 1268
subst 1251 1253 1118 1264 1269
+ 73 1240
+ 105 1271
+ 75 1242
+ 74 1273
= 1274 591
= 1273 1
+ 73 326
+ 323 1277
+ 75 360
+ 326 1279
= 1280 385
+ 1 75
= 925 1282
spec 15 73 96
spec 1283 326 1284
refl 1278
law 1286
subst 1281 1277 1245 1285 1287
+ 75 385
+ 326 925
= 1289 1290
spec 932 323 933
spec 1291 326 1292
subst 1276 1278 1246 1288 1293
refl 1272
law 1295
subst 1275 1271 1246 1294 1296
+ 1115 1
+ 74 925
= 1298 1299
spec 723 73 724
spec 1300 1240 1301
subst 1244 1272 1247 1297 1302
subst 1244 1247 1118 1270 1303
+ 1116 139
+ 1115 293
= 1306 1298
= 293 1
+ 326 323
+ 1 360
= 410 1310
spec 15 326 96
spec 1311 323 1312
+ 326 101
+ 360 138
= 1315 410
= 134 324
spec 57 100 96
spec 1317 1 1318
refl 1314
law 1320
subst 1316 101 323 1319 1321
+ 1 138
= 293 1323
* 1 161
= 162 1325
spec 57 133 96
spec 1326 5 1327
refl 139
law 1329
subst 1324 138 326 1328 1330
subst 1308 1314 1309 1322 1331
subst 1308 1309 1240 1313 1332
refl 1305
law 1334
subst 1307 139 1240 1333 1335
+ 1 293
= 294 1337
spec 1283 105 1284
refl 140
law 1340
subst 1338 106 1116 1339 1341
subst 1239 1305 1241 1336 1342
subst 1239 1241 1118 1304 1343
refl 1236
law 1345
subst 1238 140 1118 1344 1346
+ 1 294
= 295 1348
spec 1191 74 1192
refl 141
law 1351
subst 1349 97 1115 1350 1352
subst 1114 1236 1119 1347 1353
subst 1114 1119 1108 1235 1354
refl 235
law 1356
subst 1113 141 1108 1355 1357
subst 1104 1109 0 1111 1358
refl 1100
law 1360
subst 1103 235 0 1359 1361
+ 1 313
= 314 1363
= 312 1
* 800 45
* 808 45
= 1367 1
* 324 45
* 799 45
+ 1369 1370
* 368 45
* 807 45
+ 1372 1373
= 1374 1
+ 324 1370
+ 368 1373
= 1377 406
= 1373 1
* 325 45
* 798 45
+ 1380 1381
* 328 45
* 806 45
+ 1383 1384
= 1385 1
+ 325 1381
+ 328 1384
= 1388 408
= 1384 1
* 107 45
* 797 45
+ 1391 1392
* 105 45
* 805 45
+ 1394 1395
= 1396 1
+ 107 1392
+ 105 1395
= 1399 589
= 1395 1
* 83 45
* 796 45
+ 1402 1403
* 82 45
* 804 45
+ 1405 1406
= 1407 1
+ 83 1403
+ 82 1406
= 1410 671
= 1406 1
* 77 45
+ 1405 1413
* 73 45
* 100 45
+ 1415 1416
= 1417 1
+ 82 1413
+ 73 1416
= 1420 923
spec 47 77 96
refl 1419
law 1423
subst 1421 1413 77 1422 1424
+ 1 1416
= 1417 1426
spec 47 82 96
refl 1414
law 1429
subst 1427 1405 82 1428 1430
subst 1418 1419 796 1425 1431
* 804 1
* 73 1
+ 1434 101
= 1433 1435
+ 75 5
* 1437 1
+ 85 50
= 1438 1439
all 1440
spec 71 82 96
spec 1441 77 1442
spec 1436 45 1443
subst 1412 1414 796 1432 1444
refl 1409
law 1446
subst 1411 1403 796 1445 1447
+ 1 1406
= 1407 1449
spec 47 83 96
refl 1404
law 1452
subst 1450 1402 83 1451 1453
subst 1408 1409 797 1448 1454
* 805 1
* 82 1
+ 1457 1433
= 1456 1458
+ 73 5
* 1460 1
+ 1434 50
= 1461 1462
all 1463
spec 71 83 96
spec 1464 796 1465
spec 1459 45 1466
subst 1401 1404 797 1455 1467
refl 1398
law 1469
subst 1400 1392 797 1468 1470
+ 1 1395
= 1396 1472
spec 47 107 96
refl 1393
law 1475
subst 1473 1391 107 1474 1476
subst 1397 1398 798 1471 1477
* 806 1
* 105 1
+ 1480 1456
= 1479 1481
+ 74 5
* 1483 1
* 74 1
+ 1485 50
= 1484 1486
all 1487
spec 71 107 96
spec 1488 797 1489
spec 1482 45 1490
subst 1390 1393 798 1478 1491
refl 1387
law 1493
subst 1389 1381 798 1492 1494
+ 1 1384
= 1385 1496
spec 47 325 96
refl 1382
law 1499
subst 1497 1380 325 1498 1500
subst 1386 1387 799 1495 1501
* 807 1
* 328 1
+ 1504 1479
= 1503 1505
+ 361 5
* 1507 1
* 361 1
+ 1509 50
= 1508 1510
all 1511
spec 71 325 96
spec 1512 798 1513
spec 1506 45 1514
subst 1379 1382 799 1502 1515
refl 1376
law 1517
subst 1378 1370 799 1516 1518
+ 1 1373
= 1374 1520
spec 47 324 96
refl 1371
law 1523
subst 1521 1369 324 1522 1524
subst 1375 1376 800 1519 1525
* 808 1
* 368 1
+ 1528 1503
= 1527 1529
* 17 177
+ 1531 5
* 1532 1
* 1531 1
+ 1534 50
= 1533 1535
all 1536
spec 71 324 96
spec 1537 799 1538
spec 1530 45 1539
subst 1368 1371 800 1526 1540
= 312 46
= 300 1
+ 107 82
+ 325 1544
+ 324 1545
+ 1120 1546
+ 82 100
+ 328 1116
+ 368 1549
+ 1548 1550
= 1551 1
+ 107 796
+ 325 1553
+ 324 1554
+ 83 1555
+ 105 804
+ 328 1557
+ 368 1558
+ 82 1559
= 1560 1
+ 83 1554
+ 324 1562
+ 82 1558
+ 368 1564
= 1565 406
= 1564 1
+ 83 1553
+ 325 1568
+ 82 1557
+ 328 1570
= 1571 408
+ 82 589
+ 105 671
= 1573 1574
+ 73 8
+ 5 923
= 1576 1577
all 1578
spec 34 83 96
spec 1579 107 1580
spec 1575 796 1581
refl 1569
law 1583
subst 1572 1568 798 1582 1584
+ 82 408
+ 328 671
= 1586 1587
spec 1579 325 1580
spec 1588 1553 1589
subst 1567 1569 799 1585 1590
refl 1563
law 1592
subst 1566 1562 799 1591 1593
+ 82 406
+ 368 671
= 1595 1596
spec 1579 324 1580
spec 1597 1554 1598
subst 1561 1563 800 1594 1599
+ 77 1546
+ 83 1601
+ 100 1550
+ 82 1603
= 1604 671
= 1603 1
+ 77 1545
+ 324 1607
+ 100 1549
+ 368 1609
= 1610 406
= 1609 1
+ 77 1544
+ 325 1613
+ 100 1116
+ 328 1615
= 1616 408
= 1615 1
+ 77 82
+ 107 1619
+ 100 73
+ 105 1621
= 1622 589
+ 1 100
= 1005 1624
spec 15 77 96
spec 1625 82 1626
refl 1620
law 1628
subst 1623 1619 796 1627 1629
+ 100 589
+ 105 1005
= 1631 1632
+ 133 8
+ 133 1
+ 5 1635
= 1634 1636
all 1637
spec 34 77 96
spec 1638 107 1639
spec 1633 82 1640
subst 1618 1620 1553 1630 1641
refl 1614
law 1643
subst 1617 1613 1553 1642 1644
+ 100 408
+ 328 1005
= 1646 1647
spec 1638 325 1639
spec 1648 1544 1649
subst 1612 1614 1554 1645 1650
refl 1608
law 1652
subst 1611 1607 1554 1651 1653
+ 100 406
+ 368 1005
= 1655 1656
spec 1638 324 1639
spec 1657 1545 1658
subst 1606 1608 1555 1654 1659
refl 1602
law 1661
subst 1605 1601 1555 1660 1662
+ 1548 1
+ 82 1005
= 1664 1665
+ 1460 1
= 1667 1576
all 1668
spec 23 83 96
spec 1669 77 1670
spec 1666 1546 1671
subst 1552 1602 1556 1663 1672
subst 1552 1556 800 1600 1673
+ 1120 136
+ 1548 299
= 1676 1664
= 299 1
+ 324 325
+ 1544 1679
+ 368 328
+ 1116 1681
= 1682 1
+ 325 82
+ 324 1684
+ 107 1685
+ 328 73
+ 368 1687
+ 105 1688
= 1689 1
+ 107 1684
+ 324 1691
+ 105 1687
+ 368 1693
= 1694 406
+ 105 408
+ 328 589
= 1696 1697
+ 74 8
+ 5 591
= 1699 1700
all 1701
spec 34 107 96
spec 1702 325 1703
spec 1698 82 1704
refl 1692
law 1706
subst 1695 1691 1545 1705 1707
+ 105 406
+ 368 589
= 1709 1710
spec 1702 324 1703
spec 1711 1684 1712
subst 1690 1692 1546 1708 1713
+ 82 1679
+ 107 1715
+ 73 1681
+ 105 1717
= 1718 589
= 1717 1
+ 82 325
+ 324 1721
+ 73 328
+ 368 1723
= 1724 406
+ 1 73
= 923 1726
spec 15 82 96
spec 1727 325 1728
refl 1722
law 1730
subst 1725 1721 1684 1729 1731
+ 73 406
+ 368 923
= 1733 1734
+ 75 8
+ 5 925
= 1736 1737
all 1738
spec 34 82 96
spec 1739 324 1740
spec 1735 325 1741
subst 1720 1722 1685 1732 1742
refl 1716
law 1744
subst 1719 1715 1685 1743 1745
+ 1116 1
+ 105 923
= 1747 1748
+ 1483 1
= 1750 1699
all 1751
spec 23 107 96
spec 1752 82 1753
spec 1749 1679 1754
subst 1683 1716 1686 1746 1755
subst 1683 1686 1546 1714 1756
+ 1544 135
+ 1116 298
= 1759 1747
= 298 1
+ 325 324
+ 1 328
= 408 1763
spec 15 325 96
spec 1764 324 1765
+ 325 134
+ 328 166
= 1768 408
spec 1326 1 1327
refl 1767
law 1771
subst 1769 134 324 1770 1772
+ 1 166
= 298 1774
spec 1317 5 1318
refl 135
law 1777
subst 1775 109 325 1776 1778
subst 1761 1767 1762 1773 1779
subst 1761 1762 1679 1766 1780
refl 1758
law 1782
subst 1760 135 1679 1781 1783
+ 1 298
= 299 1785
spec 1727 107 1728
refl 136
law 1788
subst 1786 108 1544 1787 1789
subst 1678 1758 1680 1784 1790
subst 1678 1680 1546 1757 1791
refl 1675
law 1793
subst 1677 136 1546 1792 1794
+ 1 299
= 300 1796
spec 1625 83 1626
refl 137
law 1799
subst 1797 132 1120 1798 1800
subst 1543 1675 1547 1795 1801
subst 1543 1547 800 1674 1802
refl 234
law 1804
subst 1542 137 800 1803 1805
subst 1365 1366 800 1541 1806
refl 236
law 1808
subst 1364 234 800 1807 1809
subst 1096 1100 1097 1362 1810
subst 1096 1097 800 1099 1811
refl 1093
law 1813
subst 1095 236 800 1812 1814
+ 1 314
= 315 1816
= 311 1
+ 0 795
spec 3 795 96
+ 0 232
+ 0 310
= 1822 2
= 310 1
* 795 45
* 803 45
= 1826 1
* 327 45
* 794 45
+ 1828 1829
* 330 45
* 802 45
+ 1831 1832
= 1833 1
+ 327 1829
+ 330 1832
= 1836 457
= 1832 1
* 793 45
+ 1831 1839
* 369 45
* 331 45
+ 1841 1842
= 1843 1
+ 330 1839
+ 369 1842
= 1846 587
= 1842 1
* 75 45
+ 1415 1849
+ 1849 1413
= 1851 1
+ 73 1849
+ 75 1413
= 1854 925
spec 47 75 96
refl 1853
law 1857
subst 1855 1849 75 1856 1858
+ 1 1413
= 1851 1860
spec 47 73 96
refl 1850
law 1863
subst 1861 1415 73 1862 1864
subst 1852 1853 793 1859 1865
* 331 1
+ 85 78
= 1867 1868
* 1054 1
+ 78 50
= 1870 1871
all 1872
spec 71 73 96
spec 1873 75 1874
spec 1869 45 1875
subst 1848 1850 793 1866 1876
refl 1845
law 1878
subst 1847 1839 793 1877 1879
+ 1 1842
= 1843 1881
spec 47 330 96
refl 1840
law 1884
subst 1882 1831 330 1883 1885
subst 1844 1845 794 1880 1886
* 802 1
* 369 1
+ 1889 1867
= 1888 1890
* 1069 1
* 863 1
+ 1893 50
= 1892 1894
all 1895
spec 71 330 96
spec 1896 793 1897
spec 1891 45 1898
subst 1838 1840 794 1887 1899
refl 1835
law 1901
subst 1837 1829 794 1900 1902
+ 1 1832
= 1833 1904
spec 47 327 96
refl 1830
law 1907
subst 1905 1828 327 1906 1908
subst 1834 1835 795 1903 1909
* 803 1
* 330 1
+ 1912 1888
= 1911 1913
* 1084 1
+ 1889 50
= 1915 1916
all 1917
spec 71 327 96
spec 1918 794 1919
spec 1914 45 1920
subst 1827 1830 795 1910 1921
= 310 46
= 283 1
+ 330 73
+ 327 1925
+ 75 1926
+ 369 75
+ 330 1928
+ 77 1929
= 1930 1
+ 75 1925
+ 327 1932
+ 77 1928
+ 330 1934
= 1935 457
= 1934 1
+ 330 1185
+ 369 1187
= 1939 587
refl 1938
law 1941
subst 1940 1185 793 1193 1942
+ 77 587
+ 369 929
= 1944 1945
spec 1008 330 1009
spec 1946 73 1947
subst 1937 1938 794 1943 1948
refl 1933
law 1950
subst 1936 1932 794 1949 1951
+ 77 457
+ 330 929
= 1953 1954
spec 1008 327 1009
spec 1955 1925 1956
subst 1931 1933 795 1952 1957
= 283 929
= 282 1
+ 327 330
+ 73 1961
+ 330 369
+ 75 1963
= 1964 1
+ 73 330
+ 327 1966
+ 75 369
+ 330 1968
= 1969 457
spec 1283 330 1284
refl 1967
law 1972
subst 1970 1966 1925 1971 1973
+ 75 457
+ 330 925
= 1975 1976
spec 932 327 933
spec 1977 330 1978
subst 1965 1967 1926 1974 1979
= 282 925
= 281 1
+ 330 327
+ 1 369
= 587 1984
spec 15 330 96
spec 1985 327 1986
+ 330 228
+ 369 227
= 1989 587
spec 1317 17 1318
refl 1988
law 1992
subst 1990 228 327 1991 1993
+ 1 227
= 281 1995
spec 1326 98 1327
refl 229
law 1998
subst 1996 227 330 1997 1999
subst 1982 1988 1983 1994 2000
subst 1982 1983 1961 1987 2001
refl 230
law 2003
subst 1981 229 1961 2002 2004
subst 1960 1962 1926 1980 2005
refl 231
law 2007
subst 1959 230 1926 2006 2008
subst 1924 1927 795 1958 2009
refl 232
law 2011
subst 1923 231 795 2010 2012
subst 1824 1825 795 1922 2013
refl 1821
law 2015
subst 1823 232 795 2014 2016
+ 1 310
= 311 2018
= 309 1
+ 329 796
+ 328 2021
* 2022 0
mul0 2022
law 2024
= 309 1112
= 289 1
+ 329 82
+ 328 2028
+ 77 2029
+ 362 73
+ 361 2031
+ 100 2032
= 2033 1
+ 77 2028
+ 328 2035
+ 100 2031
+ 361 2037
= 2038 459
= 2037 1
+ 329 1619
+ 362 1621
= 2042 516
refl 2041
law 2044
subst 2043 1619 796 1627 2045
+ 100 516
+ 362 1005
= 2047 2048
spec 1638 329 1639
spec 2049 82 2050
subst 2040 2041 2021 2046 2051
refl 2036
law 2053
subst 2039 2035 2021 2052 2054
+ 100 459
+ 361 1005
= 2056 2057
spec 1638 328 1639
spec 2058 2028 2059
subst 2034 2036 2022 2055 2060
= 289 1005
= 288 1
+ 328 329
+ 82 2064
+ 361 362
+ 73 2066
= 2067 1
+ 82 329
+ 328 2069
+ 73 362
+ 361 2071
= 2072 459
spec 1727 329 1728
refl 2070
law 2075
subst 2073 2069 2028 2074 2076
+ 73 459
+ 361 923
= 2078 2079
spec 1739 328 1740
spec 2080 329 2081
subst 2068 2070 2029 2077 2082
= 288 923
= 287 1
+ 329 328
+ 1 362
= 516 2087
spec 15 329 96
spec 2088 328 2089
+ 329 222
+ 362 286
= 2092 516
spec 1326 17 1327
refl 2091
law 2095
subst 2093 222 328 2094 2096
+ 1 286
= 287 2098
spec 1317 98 1318
refl 223
law 2101
subst 2099 221 329 2100 2102
subst 2085 2091 2086 2097 2103
subst 2085 2086 2064 2090 2104
refl 224
law 2106
subst 2084 223 2064 2105 2107
subst 2063 2065 2029 2083 2108
refl 225
law 2110
subst 2062 224 2029 2109 2111
subst 2027 2030 2022 2061 2112
refl 226
law 2114
subst 2026 225 2022 2113 2115
subst 2020 2023 0 2025 2116
refl 233
law 2118
subst 2019 226 0 2117 2119
subst 1818 1821 1819 2017 2120
subst 1818 1819 795 1820 2121
subst 1817 233 795 2122 318
subst 792 1093 801 1815 2123
subst 792 801 358 1092 2124
refl 789
law 2126
subst 791 237 358 2125 2127
+ 1 315
= 346 2129
= 258 1
+ 329 105
+ 328 2132
+ 326 2133
+ 323 2134
+ 74 2135
+ 362 74
+ 361 2137
+ 360 2138
+ 326 2139
+ 83 2140
= 2141 1
+ 74 2134
+ 323 2143
+ 83 2139
+ 326 2145
= 2146 385
= 2145 1
+ 74 2133
+ 326 2149
+ 83 2138
+ 360 2151
= 2152 410
= 2151 1
+ 74 2132
+ 328 2155
+ 83 2137
+ 361 2157
= 2158 459
= 2157 1
+ 74 105
+ 329 2161
+ 83 74
+ 362 2163
= 2164 516
+ 1 83
= 595 2166
spec 15 74 96
spec 2167 105 2168
refl 2162
law 2170
subst 2165 2161 349 2169 2171
+ 83 516
+ 362 595
= 2173 2174
spec 674 329 675
spec 2175 105 2176
subst 2160 2162 350 2172 2177
refl 2156
law 2179
subst 2159 2155 350 2178 2180
+ 83 459
+ 361 595
= 2182 2183
spec 674 328 675
spec 2184 2132 2185
subst 2154 2156 351 2181 2186
refl 2150
law 2188
subst 2153 2149 351 2187 2189
spec 1154 2133 1155
subst 2148 2150 352 2190 2191
refl 2144
law 2193
subst 2147 2143 352 2192 2194
spec 1163 2134 1164
subst 2142 2144 353 2195 2196
= 258 595
= 257 1
+ 326 2064
+ 323 2200
+ 105 2201
+ 360 2066
+ 326 2203
+ 74 2204
= 2205 1
+ 105 2200
+ 323 2207
+ 74 2203
+ 326 2209
= 2210 385
= 2209 1
+ 105 2064
+ 326 2213
+ 74 2066
+ 360 2215
= 2216 410
= 2215 1
+ 105 329
+ 328 2219
+ 74 362
+ 361 2221
= 2222 459
+ 1 74
= 591 2224
spec 15 105 96
spec 2225 329 2226
refl 2220
law 2228
subst 2223 2219 2132 2227 2229
+ 74 459
+ 361 591
= 2231 2232
spec 598 328 599
spec 2233 329 2234
subst 2218 2220 2133 2230 2235
refl 2214
law 2237
subst 2217 2213 2133 2236 2238
spec 1259 2064 1260
subst 2212 2214 2134 2239 2240
refl 2208
law 2242
subst 2211 2207 2134 2241 2243
spec 1267 2200 1268
subst 2206 2208 2135 2244 2245
= 257 591
= 256 1
+ 326 328
+ 323 329
+ 2249 2250
+ 360 361
+ 326 362
+ 2252 2253
= 2254 1
+ 323 2064
+ 326 2256
+ 360 385
+ 326 410
= 2258 2259
spec 418 323 419
spec 2260 2064 2261
+ 328 2250
+ 326 2263
+ 361 2253
+ 360 2265
= 2266 410
+ 361 385
+ 326 459
= 2268 2269
spec 467 323 468
spec 2270 329 2271
refl 2264
law 2273
subst 2267 2263 2256 2272 2274
+ 2252 1
+ 360 459
= 2276 2277
spec 768 328 769
spec 2278 2250 2279
subst 2255 2264 2257 2275 2280
subst 2255 2257 2201 2262 2281
+ 2249 215
+ 2252 255
= 2284 2276
= 255 1
+ 1 98
* 100 2287
+ 5 107
* 133 2289
= 2290 1
+ 101 221
+ 138 285
= 2293 1
+ 323 221
+ 326 285
= 2296 385
refl 2295
law 2298
subst 2297 221 329 2100 2299
+ 1 285
= 2293 2301
refl 2292
law 2303
subst 2302 101 323 1319 2304
subst 2294 2295 2250 2300 2305
* 133 8
+ 138 134
= 2307 2308
* 161 8
+ 166 162
= 2310 2311
all 2312
spec 65 100 96
spec 2313 1 2314
spec 2309 98 2315
subst 2291 2292 2250 2306 2316
= 255 134
+ 107 1
+ 1 107
= 2319 2320
spec 15 98 96
spec 2321 1 2322
refl 215
law 2324
subst 2318 209 2287 2323 2325
subst 2286 2288 2250 2317 2326
refl 2283
law 2328
subst 2285 215 2250 2327 2329
+ 1 255
= 256 2331
= 198 1
+ 138 222
+ 292 286
= 2335 1
+ 326 222
+ 360 286
= 2338 410
refl 2337
law 2340
subst 2339 222 328 2094 2341
= 2335 2098
refl 2334
law 2344
subst 2343 138 326 1328 2345
subst 2336 2337 2249 2342 2346
* 161 25
+ 292 162
= 2348 2349
* 177 8
+ 182 178
= 2351 2352
all 2353
spec 65 133 96
spec 2354 5 2355
spec 2350 17 2356
subst 2333 2334 2249 2347 2357
refl 216
law 2359
subst 2332 214 2249 2358 2360
subst 2248 2283 2251 2330 2361
subst 2248 2251 2201 2282 2362
refl 217
law 2364
subst 2247 216 2201 2363 2365
subst 2199 2202 2135 2246 2366
refl 218
law 2368
subst 2198 217 2135 2367 2369
subst 2131 2136 353 2197 2370
refl 306
law 2372
subst 2130 218 353 2371 2373
subst 348 789 359 2128 2374
subst 348 359 345 788 2375
subst 347 306 345 2376 2373
+ 107 83
+ 330 2378
+ 327 2379
+ 325 2380
+ 324 2381
+ 74 333
+ 105 2383
+ 329 2384
+ 328 2385
+ 326 2386
+ 323 2387
+ 2382 2388
+ 105 82
+ 369 2390
+ 330 2391
+ 328 2392
+ 368 2393
+ 83 372
+ 74 2395
+ 362 2396
+ 361 2397
+ 360 2398
+ 326 2399
+ 2394 2400
= 2401 1
+ 323 343
+ 324 2403
+ 368 385
+ 326 406
= 2405 2406
+ 1531 8
+ 1531 1
+ 5 2409
= 2408 2410
all 2411
spec 34 324 96
spec 2412 323 2413
spec 2407 343 2414
+ 2381 2388
+ 324 2416
+ 2393 2400
+ 368 2418
= 2419 406
= 2418 1
+ 323 342
+ 325 2422
+ 328 385
+ 326 408
= 2424 2425
+ 361 8
+ 5 459
= 2427 2428
all 2429
spec 34 325 96
spec 2430 323 2431
spec 2426 342 2432
+ 2380 2388
+ 325 2434
+ 2392 2400
+ 328 2436
= 2437 408
= 2436 1
+ 326 340
+ 323 2440
+ 327 2441
+ 360 396
+ 326 2443
+ 330 2444
= 2445 1
+ 327 2440
+ 323 2447
+ 330 2443
+ 326 2449
= 2450 385
+ 330 410
+ 360 457
= 2452 2453
spec 829 326 830
spec 2454 340 2455
refl 2448
law 2457
subst 2451 2447 342 2456 2458
+ 330 385
+ 326 457
= 2460 2461
spec 829 323 830
spec 2462 2440 2463
subst 2446 2448 2422 2459 2464
+ 2379 2388
+ 327 2466
+ 2391 2400
+ 330 2468
= 2469 457
= 2468 1
+ 329 337
+ 328 2472
+ 326 2473
+ 323 2474
+ 330 2475
+ 362 393
+ 361 2477
+ 360 2478
+ 326 2479
+ 369 2480
= 2481 1
+ 330 2474
+ 323 2483
+ 369 2479
+ 326 2485
= 2486 385
= 2485 1
+ 330 2473
+ 326 2489
+ 369 2478
+ 360 2491
= 2492 410
= 2491 1
+ 330 2472
+ 328 2495
+ 369 2477
+ 361 2497
= 2498 459
+ 369 516
+ 362 587
= 2500 2501
spec 868 329 869
spec 2502 337 2503
refl 2496
law 2505
subst 2499 2495 339 2504 2506
+ 369 459
+ 361 587
= 2508 2509
spec 868 328 869
spec 2510 2472 2511
subst 2494 2496 340 2507 2512
refl 2490
law 2514
subst 2493 2489 340 2513 2515
+ 369 410
+ 360 587
= 2517 2518
spec 868 326 869
spec 2519 2473 2520
subst 2488 2490 2440 2516 2521
refl 2484
law 2523
subst 2487 2483 2440 2522 2524
+ 369 385
+ 326 587
= 2526 2527
spec 868 323 869
spec 2528 2474 2529
subst 2482 2484 2441 2525 2530
+ 2378 2388
+ 330 2532
+ 2390 2400
+ 369 2534
= 2535 587
= 2534 1
+ 329 336
+ 328 2538
+ 326 2539
+ 323 2540
+ 107 2541
+ 362 392
+ 361 2543
+ 360 2544
+ 326 2545
+ 105 2546
= 2547 1
+ 107 2540
+ 323 2549
+ 105 2545
+ 326 2551
= 2552 385
= 2551 1
+ 107 2539
+ 326 2555
+ 105 2544
+ 360 2557
= 2558 410
= 2557 1
+ 107 2538
+ 328 2561
+ 105 2543
+ 361 2563
= 2564 459
+ 105 516
+ 362 589
= 2566 2567
spec 1702 329 1703
spec 2568 336 2569
refl 2562
law 2571
subst 2565 2561 2472 2570 2572
+ 105 459
+ 361 589
= 2574 2575
spec 1702 328 1703
spec 2576 2538 2577
subst 2560 2562 2473 2573 2578
refl 2556
law 2580
subst 2559 2555 2473 2579 2581
+ 105 410
+ 360 589
= 2583 2584
spec 1702 326 1703
spec 2585 2539 2586
subst 2554 2556 2474 2582 2587
refl 2550
law 2589
subst 2553 2549 2474 2588 2590
+ 105 385
+ 326 589
= 2592 2593
spec 1702 323 1703
spec 2594 2540 2595
subst 2548 2550 2475 2591 2596
+ 83 2388
+ 107 2598
+ 82 2400
+ 105 2600
= 2601 589
= 2600 1
+ 83 2387
+ 323 2604
+ 82 2399
+ 326 2606
= 2607 385
= 2606 1
+ 83 2386
+ 326 2610
+ 82 2398
+ 360 2612
= 2613 410
= 2612 1
+ 83 2385
+ 328 2616
+ 82 2397
+ 361 2618
= 2619 459
= 2618 1
+ 83 2384
+ 329 2622
+ 82 2396
+ 362 2624
= 2625 516
= 2624 1
+ 83 2383
+ 105 2628
+ 82 2395
+ 74 2630
= 2631 591
+ 82 595
+ 83 671
= 2633 2634
spec 1579 74 1580
spec 2635 333 2636
refl 2629
law 2638
subst 2632 2628 335 2637 2639
+ 82 591
+ 74 671
= 2641 2642
spec 1579 105 1580
spec 2643 2383 2644
subst 2627 2629 336 2640 2645
refl 2623
law 2647
subst 2626 2622 336 2646 2648
+ 82 516
+ 362 671
= 2650 2651
spec 1579 329 1580
spec 2652 2384 2653
subst 2621 2623 2538 2649 2654
refl 2617
law 2656
subst 2620 2616 2538 2655 2657
+ 82 459
+ 361 671
= 2659 2660
spec 1579 328 1580
spec 2661 2385 2662
subst 2615 2617 2539 2658 2663
refl 2611
law 2665
subst 2614 2610 2539 2664 2666
+ 82 410
+ 360 671
= 2668 2669
spec 1579 326 1580
spec 2670 2386 2671
subst 2609 2611 2540 2667 2672
refl 2605
law 2674
subst 2608 2604 2540 2673 2675
+ 82 385
+ 326 671
= 2677 2678
spec 1579 323 1580
spec 2679 2387 2680
subst 2603 2605 2541 2676 2681
refl 2599
law 2683
subst 2602 2598 2541 2682 2684
+ 2390 1
= 2686 1574
spec 1752 83 1753
spec 2687 2388 2688
subst 2537 2599 2542 2685 2689
subst 2537 2542 2475 2597 2690
refl 2533
law 2692
subst 2536 2532 2475 2691 2693
+ 2391 1
+ 369 2686
= 2695 2696
spec 1072 2378 1073
spec 2697 2388 2698
subst 2471 2533 2476 2694 2699
subst 2471 2476 2441 2531 2700
refl 2467
law 2702
subst 2470 2466 2441 2701 2703
+ 2392 1
+ 330 2695
= 2705 2706
spec 1087 2379 1088
spec 2707 2388 2708
subst 2439 2467 2442 2704 2709
subst 2439 2442 2422 2465 2710
refl 2435
law 2712
subst 2438 2434 2422 2711 2713
+ 2393 1
+ 328 2705
= 2715 2716
+ 1507 1
= 2718 2427
all 2719
spec 23 325 96
spec 2720 2380 2721
spec 2717 2388 2722
subst 2421 2435 2423 2714 2723
subst 2421 2423 2403 2433 2724
refl 2417
law 2726
subst 2420 2416 2403 2725 2727
+ 2394 1
+ 368 2715
= 2729 2730
+ 1532 1
= 2732 2408
all 2733
spec 23 324 96
spec 2734 2381 2735
spec 2731 2388 2736
subst 2402 2417 2404 2728 2737
subst 2402 2404 345 2415 2738
+ 2382 244
+ 2394 303
= 2741 2729
= 303 1
+ 2022 1108
+ 362 804
+ 361 2745
+ 83 331
+ 74 2747
+ 360 2748
+ 326 2749
+ 2746 2750
= 2751 1
+ 326 2385
+ 323 2753
+ 328 2754
+ 360 2397
+ 326 2756
+ 361 2757
= 2758 1
+ 328 2753
+ 323 2760
+ 361 2756
+ 326 2762
= 2763 385
+ 361 410
= 2765 2277
spec 467 326 468
spec 2766 2385 2767
refl 2761
law 2769
subst 2764 2760 2387 2768 2770
spec 2270 2753 2271
subst 2759 2761 2388 2771 2772
+ 2021 1108
+ 328 2774
+ 2745 2750
+ 361 2776
= 2777 459
= 2776 1
+ 326 2384
+ 323 2780
+ 329 2781
+ 360 2396
+ 326 2783
+ 362 2784
= 2785 1
+ 329 2780
+ 323 2787
+ 362 2783
+ 326 2789
= 2790 385
+ 362 410
+ 360 516
= 2792 2793
spec 524 326 525
spec 2794 2384 2795
refl 2788
law 2797
subst 2791 2787 2753 2796 2798
+ 362 385
+ 326 516
= 2800 2801
spec 524 323 525
spec 2802 2780 2803
subst 2786 2788 2754 2799 2804
+ 796 1108
+ 329 2806
+ 804 2750
+ 362 2808
= 2809 516
= 2808 1
+ 74 332
+ 105 2812
+ 326 2813
+ 323 2814
+ 82 2815
+ 83 371
+ 74 2817
+ 360 2818
+ 326 2819
+ 73 2820
= 2821 1
+ 82 2814
+ 323 2823
+ 73 2819
+ 326 2825
= 2826 385
= 2825 1
+ 82 2813
+ 326 2829
+ 73 2818
+ 360 2831
= 2832 410
= 2831 1
+ 82 2812
+ 105 2835
+ 73 2817
+ 74 2837
= 2838 591
+ 73 595
+ 83 923
= 2840 2841
spec 1739 74 1740
spec 2842 332 2843
refl 2836
law 2845
subst 2839 2835 2383 2844 2846
+ 73 591
+ 74 923
= 2848 2849
spec 1739 105 1740
spec 2850 2812 2851
subst 2834 2836 2384 2847 2852
refl 2830
law 2854
subst 2833 2829 2384 2853 2855
+ 73 410
+ 360 923
= 2857 2858
spec 1739 326 1740
spec 2859 2813 2860
subst 2828 2830 2780 2856 2861
refl 2824
law 2863
subst 2827 2823 2780 2862 2864
+ 73 385
+ 326 923
= 2866 2867
spec 1739 323 1740
spec 2868 2814 2869
subst 2822 2824 2781 2865 2870
+ 77 1108
+ 82 2872
+ 100 2750
+ 73 2874
= 2875 923
= 2874 1
+ 77 1107
+ 323 2878
+ 100 2749
+ 326 2880
= 2881 385
= 2880 1
+ 77 1106
+ 326 2884
+ 100 2748
+ 360 2886
= 2887 410
= 2886 1
+ 77 1105
+ 105 2890
+ 100 2747
+ 74 2892
= 2893 591
= 2892 1
+ 77 793
+ 74 2896
+ 100 331
+ 83 2898
= 2899 595
= 2898 1
+ 73 1187
+ 100 77
+ 75 2903
= 2904 925
spec 1625 75 1626
refl 2902
law 2907
subst 2905 1187 331 2906 2908
+ 100 925
+ 75 1005
= 2910 2911
spec 1638 73 1639
spec 2912 75 2913
subst 2901 2902 332 2909 2914
refl 2897
law 2916
subst 2900 2896 332 2915 2917
+ 100 595
+ 83 1005
= 2919 2920
spec 1638 74 1639
spec 2921 793 2922
subst 2895 2897 2812 2918 2923
refl 2891
law 2925
subst 2894 2890 2812 2924 2926
+ 100 591
+ 74 1005
= 2928 2929
spec 1638 105 1639
spec 2930 1105 2931
subst 2889 2891 2813 2927 2932
refl 2885
law 2934
subst 2888 2884 2813 2933 2935
+ 100 410
+ 360 1005
= 2937 2938
spec 1638 326 1639
spec 2939 1106 2940
subst 2883 2885 2814 2936 2941
refl 2879
law 2943
subst 2882 2878 2814 2942 2944
+ 100 385
+ 326 1005
= 2946 2947
spec 1638 323 1639
spec 2948 1107 2949
subst 2877 2879 2815 2945 2950
refl 2873
law 2952
subst 2876 2872 2815 2951 2953
+ 804 1
+ 73 1005
= 2955 2956
+ 1437 1
= 2958 1736
all 2959
spec 23 82 96
spec 2960 77 2961
spec 2957 1108 2962
subst 2811 2873 2816 2954 2963
subst 2811 2816 2781 2871 2964
refl 2807
law 2966
subst 2810 2806 2781 2965 2967
+ 2745 1
+ 362 2955
= 2969 2970
spec 738 796 739
spec 2971 1108 2972
subst 2779 2807 2782 2968 2973
subst 2779 2782 2754 2805 2974
refl 2775
law 2976
subst 2778 2774 2754 2975 2977
+ 2746 1
+ 361 2969
= 2979 2980
spec 753 2021 754
spec 2981 1108 2982
subst 2752 2775 2755 2978 2983
subst 2752 2755 2388 2773 2984
+ 2022 243
+ 2746 302
= 2987 2979
= 302 1
+ 1108 0
add0 1108
law 2991
+ 1108 242
+ 2750 301
+ 2750 1
= 2994 2995
= 301 1
* 800 0
mul0 800
law 2999
= 301 1112
refl 242
law 3002
subst 3001 137 800 1803 3003
subst 2997 2998 0 3000 3004
refl 2993
law 3006
subst 2996 242 0 3005 3007
+ 1 301
= 302 3009
= 296 1
* 1108 45
* 2750 45
= 3013 1
* 323 45
* 1107 45
+ 3015 3016
* 326 45
* 2749 45
+ 3018 3019
= 3020 1
+ 323 3016
+ 326 3019
= 3023 385
= 3019 1
* 1106 45
+ 3018 3026
* 360 45
* 2748 45
+ 3028 3029
= 3030 1
+ 326 3026
+ 360 3029
= 3033 410
= 3029 1
* 1105 45
+ 1394 3036
* 74 45
* 2747 45
+ 3038 3039
= 3040 1
+ 105 3036
+ 74 3039
= 3043 591
= 3039 1
+ 3038 1839
+ 1402 1842
= 3047 1
+ 74 1839
+ 83 1842
= 3050 595
refl 3049
law 3052
subst 3051 1839 793 1877 3053
= 3047 1881
spec 47 74 96
refl 3046
law 3057
subst 3055 3038 74 3056 3058
subst 3048 3049 1105 3054 3059
* 2747 1
* 83 1
+ 3062 1867
= 3061 3063
* 1227 1
+ 1457 50
= 3065 3066
all 3067
spec 71 74 96
spec 3068 793 3069
spec 3064 45 3070
subst 3045 3046 1105 3060 3071
refl 3042
law 3073
subst 3044 3036 1105 3072 3074
+ 1 3039
= 3040 3076
spec 47 105 96
refl 3037
law 3079
subst 3077 1394 105 3078 3080
subst 3041 3042 1106 3075 3081
* 2748 1
+ 1485 3061
= 3083 3084
* 720 1
+ 3062 50
= 3086 3087
all 3088
spec 71 105 96
spec 3089 1105 3090
spec 3085 45 3091
subst 3035 3037 1106 3082 3092
refl 3032
law 3094
subst 3034 3026 1106 3093 3095
+ 1 3029
= 3030 3097
spec 47 326 96
refl 3027
law 3100
subst 3098 3018 326 3099 3101
subst 3031 3032 1107 3096 3102
* 2749 1
* 360 1
+ 3105 3083
= 3104 3106
* 765 1
* 413 1
+ 3109 50
= 3108 3110
all 3111
spec 71 326 96
spec 3112 1106 3113
spec 3107 45 3114
subst 3025 3027 1107 3103 3115
refl 3022
law 3117
subst 3024 3016 1107 3116 3118
+ 1 3019
= 3020 3120
spec 47 323 96
refl 3017
law 3123
subst 3121 3015 323 3122 3124
subst 3021 3022 1108 3119 3125
* 2750 1
* 326 1
+ 3128 3104
= 3127 3129
* 780 1
+ 3105 50
= 3131 3132
all 3133
spec 71 323 96
spec 3134 1107 3135
spec 3130 45 3136
subst 3014 3017 1108 3126 3137
= 296 46
refl 241
law 3140
subst 3139 141 1108 1355 3141
subst 3011 3012 1108 3138 3142
refl 243
law 3144
subst 3010 241 1108 3143 3145
subst 2989 2993 2990 3008 3146
subst 2989 2990 1108 2992 3147
refl 2986
law 3149
subst 2988 243 1108 3148 3150
+ 1 302
= 303 3152
= 291 1
+ 0 2022
spec 3 2022 96
+ 0 239
+ 0 290
= 3158 2
= 290 1
* 2022 45
* 2746 45
= 3162 1
* 2021 45
+ 1383 3164
* 361 45
* 2745 45
+ 3166 3167
= 3168 1
+ 328 3164
+ 361 3167
= 3171 459
= 3167 1
* 329 45
+ 3174 1403
* 362 45
+ 3176 1406
= 3177 1
+ 329 1403
+ 362 1406
= 3180 516
refl 3179
law 3182
subst 3181 1403 796 1445 3183
= 3177 1449
spec 47 329 96
refl 3175
law 3187
subst 3185 3174 329 3186 3188
subst 3178 3179 2021 3184 3189
* 2745 1
* 362 1
+ 3192 1433
= 3191 3193
* 735 1
* 519 1
+ 3196 50
= 3195 3197
all 3198
spec 71 329 96
spec 3199 796 3200
spec 3194 45 3201
subst 3173 3175 2021 3190 3202
refl 3170
law 3204
subst 3172 3164 2021 3203 3205
+ 1 3167
= 3168 3207
spec 47 328 96
refl 3165
law 3210
subst 3208 1383 328 3209 3211
subst 3169 3170 2022 3206 3212
* 2746 1
+ 1509 3191
= 3214 3215
* 750 1
* 462 1
+ 3218 50
= 3217 3219
all 3220
spec 71 328 96
spec 3221 2021 3222
spec 3216 45 3223
subst 3163 3165 2022 3213 3224
= 290 46
refl 239
law 3227
subst 3226 225 2022 2113 3228
subst 3160 3161 2022 3225 3229
refl 3157
law 3231
subst 3159 239 2022 3230 3232
+ 1 290
= 291 3234
= 284 1
* 795 0
mul0 795
law 3238
= 284 1112
refl 238
law 3241
subst 3240 231 795 2010 3242
subst 3236 3237 0 3239 3243
refl 240
law 3245
subst 3235 238 0 3244 3246
subst 3154 3157 3155 3233 3247
subst 3154 3155 2022 3156 3248
refl 244
law 3250
subst 3153 240 2022 3249 3251
subst 2743 2986 2744 3151 3252
subst 2743 2744 2388 2985 3253
refl 2740
law 3255
subst 2742 244 2388 3254 3256
+ 1 303
= 304 3258
= 253 1
+ 330 107
+ 327 3261
+ 325 3262
+ 324 3263
+ 83 3264
+ 369 105
+ 330 3266
+ 328 3267
+ 368 3268
+ 82 3269
= 3270 1
+ 83 3263
+ 324 3272
+ 82 3268
+ 368 3274
= 3275 406
= 3274 1
+ 83 3262
+ 325 3278
+ 82 3267
+ 328 3280
= 3281 408
= 3280 1
+ 83 3261
+ 327 3284
+ 82 3266
+ 330 3286
= 3287 457
= 3286 1
+ 83 107
+ 330 3290
+ 82 105
+ 369 3292
= 3293 587
+ 1 82
= 671 3295
spec 15 83 96
spec 3296 107 3297
refl 3291
law 3299
subst 3294 3290 2378 3298 3300
+ 82 587
+ 369 671
= 3302 3303
spec 1579 330 1580
spec 3304 107 3305
subst 3289 3291 2379 3301 3306
refl 3285
law 3308
subst 3288 3284 2379 3307 3309
+ 82 457
+ 330 671
= 3311 3312
spec 1579 327 1580
spec 3313 3261 3314
subst 3283 3285 2380 3310 3315
refl 3279
law 3317
subst 3282 3278 2380 3316 3318
spec 1588 3262 1589
subst 3277 3279 2381 3319 3320
refl 3273
law 3322
subst 3276 3272 2381 3321 3323
spec 1597 3263 1598
subst 3271 3273 2382 3324 3325
= 253 671
= 252 1
+ 325 1961
+ 324 3329
+ 107 3330
+ 328 1963
+ 368 3332
+ 105 3333
= 3334 1
+ 107 3329
+ 324 3336
+ 105 3332
+ 368 3338
= 3339 406
= 3338 1
+ 107 1961
+ 325 3342
+ 105 1963
+ 328 3344
= 3345 408
= 3344 1
+ 107 330
+ 327 3348
+ 105 369
+ 330 3350
= 3351 457
+ 1 105
= 589 3353
spec 15 107 96
spec 3354 330 3355
refl 3349
law 3357
subst 3352 3348 3261 3356 3358
+ 105 457
+ 330 589
= 3360 3361
spec 1702 327 1703
spec 3362 330 3363
subst 3347 3349 3262 3359 3364
refl 3343
law 3366
subst 3346 3342 3262 3365 3367
spec 1698 1961 1704
subst 3341 3343 3263 3368 3369
refl 3337
law 3371
subst 3340 3336 3263 3370 3372
spec 1711 3329 1712
subst 3335 3337 3264 3373 3374
= 252 589
= 251 1
+ 325 327
+ 324 330
+ 3378 3379
+ 328 330
+ 368 369
+ 3381 3382
= 3383 1
+ 324 1961
+ 325 3385
+ 328 406
+ 368 408
= 3387 3388
spec 2430 324 2431
spec 3389 1961 3390
+ 327 3379
+ 325 3392
+ 330 3382
+ 328 3394
= 3395 408
spec 838 330 839
refl 3393
law 3398
subst 3396 3392 3385 3397 3399
+ 3381 1
= 3401 824
spec 2720 327 2721
spec 3402 3379 3403
subst 3384 3393 3386 3400 3404
subst 3384 3386 3330 3391 3405
+ 3378 210
+ 3381 250
= 3408 3401
= 250 1
* 133 2287
* 161 2289
= 3412 1
+ 134 227
+ 166 280
= 3415 1
+ 324 227
+ 368 280
= 3418 406
refl 3417
law 3420
subst 3419 227 330 1997 3421
+ 1 280
= 3415 3423
refl 3414
law 3425
subst 3424 134 324 1770 3426
subst 3416 3417 3379 3422 3427
spec 2354 1 2355
spec 2312 98 3429
subst 3413 3414 3379 3428 3430
= 250 162
refl 210
law 3433
subst 3432 209 2287 2323 3434
subst 3410 3411 3379 3431 3435
refl 3407
law 3437
subst 3409 210 3379 3436 3438
+ 1 250
= 251 3440
= 194 1
+ 109 228
+ 222 227
= 3444 1
+ 325 228
+ 328 227
= 3447 408
refl 3446
law 3449
subst 3448 228 327 1991 3450
= 3444 1995
refl 3443
law 3453
subst 3452 109 325 1776 3454
subst 3445 3446 3378 3451 3455
* 133 25
+ 222 134
= 3457 3458
spec 2313 5 2314
spec 3459 17 3460
subst 3442 3443 3378 3456 3461
refl 211
law 3463
subst 3441 208 3378 3462 3464
subst 3377 3407 3380 3439 3465
subst 3377 3380 3330 3406 3466
refl 212
law 3468
subst 3376 211 3330 3467 3469
subst 3328 3331 3264 3375 3470
refl 213
law 3472
subst 3327 212 3264 3471 3473
subst 3260 3265 2382 3326 3474
refl 246
law 3476
subst 3259 213 2382 3475 3477
subst 305 2740 2389 3257 3478
subst 305 2389 345 2739 3479
subst 305 345 306 2377 3480
subst 305 306 247 322 3481
mp 248 279 3482
intro 3483
+ 46 313
+ 311 3485
+ 296 1112
+ 291 3487
= 3486 3488
= 1 300
subst 3490 137 141 96 1800
+ 1112 310
+ 296 313
+ 3492 3493
+ 284 46
+ 3495 3493
= 3494 3496
= 1 289
subst 3498 225 231 96 2111
+ 238 232
+ 241 235
+ 3500 3501
refl 3502
law 3503
subst 3497 231 225 3499 3504
subst 3489 141 137 3491 3505
mp 245 3484 3506
mp 219 220 3507
intro 3508
mp 205 207 3509
intro 3510
mp 192 96 3511
intro 3512
gen 3513
mp 144 96 3514
intro 3515
dne 3516
mp 176 96 3517
intro 3518
gen 3519
mp 147 96 3520
intro 3521
dne 3522
intro 3523
mp 160 96 3524
intro 3525
gen 3526
mp 92 96 3527
intro 3528
dne 3529
mp 131 96 3530
intro 3531
gen 3532
mp 95 96 3533
intro 3534
dne 3535
intro 3536
gen 3537
gen 3538
gen 3539
gen 3540
gen 3541
gen 3542
gen 3543
gen 3544
gen 3545
gen 3546
intro 3547
+ 98 17
* 3549 5
= 3550 1
* 1 18
* 5 3549
= 3553 1
* 1 17
+ 3555 55
* 5 98
* 5 17
+ 3557 3558
= 3559 1
+ 61 55
* 98 5
+ 3562 3558
+ 3562 1
= 3563 3564
spec 57 1 96
spec 56 5 3566
refl 3561
law 3568
subst 3565 55 50 3567 3569
+ 1 3558
= 3559 3571
spec 56 17 3566
refl 3556
law 3574
subst 3572 3555 61 3573 3575
subst 3560 3561 68 3570 3576
* 5 209
+ 3557 50
= 3578 3579
spec 65 1 96
spec 64 17 3581
spec 3580 5 3582
subst 3554 3556 68 3577 3583
* 3549 1
* 1 3549
= 3585 3586
spec 57 18 96
spec 3587 1 3588
subst 3551 3552 68 3584 3589
gen 3590
gen 3591
gen 3592
mp 72 3548 3593
intro 3594
s 1
+ 5 3596
* 17 3597
* 17 3596
+ 60 3599
= 3598 3600
imp 63 3601
all 3602
+ 1 0
* 5 3604
* 5 0
+ 50 3606
= 3605 3607
ind 63
+ 5 0
* 17 3610
= 3611 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 3615 3616
* 17 0
= 1 3618
mul0 5
law 3620
refl 3606
law 3622
subst 3619 3606 0 3621 3623
refl 3614
law 3625
subst 3617 0 3606 3624 3626
= 1 3615
add0 50
law 3629
subst 3628 3614 50 3630 3626
subst 3613 3614 3607 3627 3631
= 3611 61
add0 1
law 3634
refl 3605
law 3636
subst 3633 3604 1 3635 3637
subst 3612 50 3607 3632 3638
mp 3608 3609 3639
+ 17 6
* 98 3641
= 3642 1
* 17 9
s 18
* 98 3645
= 3646 1
+ 59 17
* 98 18
+ 3649 98
= 3650 1
+ 62 17
* 98 17
+ 3653 3562
+ 3654 98
= 3655 1
+ 61 17
+ 60 3657
+ 3562 98
+ 3653 3659
+ 3653 1
= 3660 3661
* 98 6
= 1 3663
mulS 17 1
law 3665
refl 3599
law 3667
subst 3664 3599 3657 3666 3668
refl 3658
law 3670
subst 3662 3657 3599 3669 3671
+ 3654 1
+ 3653 3564
= 3673 3674
* 107 98
+ 3676 5
+ 3677 1
+ 3676 8
= 3678 3679
all 3680
spec 23 60 96
spec 3681 61 3682
spec 3675 17 3683
subst 3656 3658 3600 3672 3684
= 3650 2287
refl 3648
law 3687
subst 3686 59 62 96 3688
subst 3651 3652 3600 3685 3689
mulS 17 8
law 3691
subst 3647 3648 3600 3690 3692
* 98 1
= 3642 3694
addS 5 1
law 3696
refl 3598
law 3698
subst 3695 3597 9 3697 3699
subst 3643 3644 3600 3693 3700
intro 3701
gen 3702
mp 3603 3640 3703
gen 3704
gen 3705
mp 66 3595 3706
intro 3707
* 5 3596
* 3596 5
= 3709 3710
imp 56 3711
all 3712
= 1112 42
ind 56
= 3606 1
* 0 5
= 1 3717
spec 43 1 96
refl 42
law 3720
subst 3718 42 0 3719 3721
mul0 1
law 3723
subst 3716 0 42 3722 3724
mp 3714 3715 3725
* 17 6
= 3727 1
+ 50 5
+ 60 17
= 3730 1
+ 55 5
* 6 17
= 1 3733
spec 53 1 96
spec 52 5 3735
refl 3710
law 3737
subst 3734 3710 3732 3736 3738
+ 1 17
= 3730 3740
refl 3729
law 3742
subst 3741 50 55 96 3743
subst 3731 3732 3710 3739 3744
mulS 5 1
law 3746
subst 3728 3729 3710 3745 3747
intro 3748
gen 3749
mp 3713 3726 3750
gen 3751
mp 58 3708 3752
intro 3753
* 6 3596
+ 3709 3596
= 3755 3756
imp 52 3757
all 3758
* 3596 0
+ 1112 0
= 3760 3761
ind 52
* 6 0
= 3764 1
= 0 1
+ 3606 0
= 1 3767
add0 1112
law 3769
refl 3761
law 3771
subst 3768 3761 1112 3770 3772
= 1 3606
refl 1112
law 3775
subst 3774 1112 0 3724 3776
subst 3766 1112 3761 3773 3777
mul0 3596
law 3779
subst 3765 0 3761 3778 3780
mp 3762 3763 3781
s 17
* 3783 6
= 3784 1
+ 49 6
* 3783 5
+ 3787 3783
= 3788 1
+ 51 6
+ 60 5
+ 3791 3783
= 3792 1
+ 51 5
s 3794
+ 3791 17
s 3796
= 3797 1
+ 3729 1
s 3799
+ 3730 5
s 3801
= 3802 1
+ 3729 3596
+ 3730 6
+ 1 6
= 3805 3806
= 1 3727
refl 3709
law 3809
subst 3808 3709 3729 3747 3810
refl 3804
law 3812
subst 3807 3729 3709 3811 3813
= 1 3805
addS 3729 1
law 3816
subst 3815 3804 3800 3817 3813
subst 3803 3804 3756 3814 3818
= 3797 3596
+ 3791 1
+ 3616 5
= 3821 3822
+ 3653 5
+ 3824 1
+ 3661 5
= 3825 3826
all 3827
spec 29 50 96
spec 3828 1 3829
spec 3823 5 3830
refl 3795
law 3832
subst 3820 3794 3799 3831 3833
subst 3798 3800 3756 3819 3834
addS 51 5
law 3836
subst 3793 3795 3756 3835 3837
+ 1 3783
= 3788 3839
refl 3786
law 3841
subst 3840 49 51 96 3842
subst 3789 3790 3756 3838 3843
mulS 6 1
law 3845
subst 3785 3786 3756 3844 3846
intro 3847
gen 3848
mp 3759 3782 3849
gen 3850
mp 54 3754 3851
intro 3852
* 5 45
= 3854 1
+ 1112 1
+ 3606 5
= 3857 1
spec 3 1 96
= 3857 13
refl 3856
law 3861
subst 3860 1112 0 3724 3862
subst 3858 2 1 3859 3863
mulS 1 0
law 3865
subst 3855 3856 1 3864 3866
gen 3867
mp 48 3853 3868
intro 3869
* 0 3596
= 3871 0
imp 43 3872
all 3873
* 0 0
= 3875 0
ind 43
mul0 0
law 3878
mp 3876 3877 3879
* 0 6
= 3881 1
+ 42 0
+ 3717 0
= 3884 1
add0 42
law 3886
subst 3885 42 0 96 3887
mulS 0 1
law 3889
subst 3882 3883 0 3888 3890
intro 3891
gen 3892
mp 3874 3880 3893
mp 44 3870 3894
intro 3895
+ 17 3596
= 3897 3597
imp 3898 37
imp 38 3899
all 3900
= 3610 3604
= 5 1
imp 3902 3903
ind 38
= 17 1
+ 17 0
= 3907 1
subst 3908 3604 1 3635 96
= 1 3907
add0 5
law 3911
refl 3610
law 3913
subst 3910 3610 5 3912 3914
subst 3906 3610 1 3909 3915
intro 3916
mp 3904 3905 3917
s 25
= 3919 9
inj 25 8
law 3921
+ 98 5
s 3923
= 3924 1
+ 98 6
= 3926 1
subst 3927 3597 9 3697 96
= 1 3926
addS 17 1
law 3930
refl 3897
law 3932
subst 3929 3897 3919 3931 3933
subst 3925 3897 9 3928 3934
mp 3920 3922 3935
mp 36 96 3936
intro 3937
intro 3938
gen 3939
mp 3901 3918 3940
gen 3941
gen 3942
mp 41 3896 3943
intro 3944
+ 98 18
= 3946 1
+ 3549 5
= 3948 1
+ 206 1
+ 193 1
+ 17 209
= 3951 3952
+ 3923 1
+ 98 8
= 3954 3955
all 3956
spec 23 5 96
spec 3957 17 3958
spec 3953 1 3959
= 3948 13
= 209 2287
spec 15 17 96
spec 3962 5 3963
refl 19
law 3965
subst 3961 18 206 3964 3966
subst 3949 3950 31 3960 3967
= 1 3948
+ 3549 1
+ 98 25
= 3970 3971
+ 249 1
+ 107 8
= 3973 3974
all 3975
spec 23 17 96
spec 3976 5 3977
spec 3972 1 3978
subst 3969 19 20 3979 3966
subst 3947 19 31 3968 3980
gen 3981
gen 3982
gen 3983
mp 35 3945 3984
intro 3985
+ 17 13
+ 3923 17
= 1 3988
spec 3976 1 3977
spec 3956 5 3990
refl 26
law 3992
subst 3989 26 3987 3991 3993
= 3946 209
= 25 3740
spec 15 5 96
spec 3996 1 3997
refl 20
law 3999
subst 3995 8 13 3998 4000
subst 3947 3987 26 3994 4001
subst 3949 20 26 4002 3979
gen 4003
gen 4004
gen 4005
mp 30 3986 4006
intro 4007
+ 18 3596
+ 17 3597
= 4009 4010
imp 21 4011
all 4012
+ 8 0
+ 5 3604
= 4014 4015
ind 21
+ 18 0
= 4018 1
= 18 25
= 1 3610
refl 3604
law 4022
subst 4021 3604 1 3635 4023
refl 8
law 4025
subst 4020 1 3604 4024 4026
add0 8
law 4028
subst 4019 8 4015 4027 4029
mp 4016 4017 4030
+ 3549 6
= 4032 1
s 19
s 3948
= 4035 1
s 20
s 3946
= 4038 1
+ 17 9
+ 98 3645
= 4041 209
= 1 3641
refl 3597
law 4044
subst 4043 3597 9 3697 4045
refl 4040
law 4047
subst 4042 9 3597 4046 4048
= 1 4041
addS 17 8
law 4051
subst 4050 4040 4037 4052 4048
subst 4039 4040 4010 4049 4053
= 4035 3596
refl 4034
law 4056
subst 4055 19 20 96 4057
subst 4036 4037 4010 4054 4058
addS 18 1
law 4060
subst 4033 4034 4010 4059 4061
intro 4062
gen 4063
mp 4013 4031 4064
gen 4065
gen 4066
mp 24 4008 4067
intro 4068
+ 3596 5
= 3597 4070
imp 14 4071
all 4072
= 3604 2
ind 14
= 3610 1
+ 0 5
= 1 4077
refl 2
law 4079
subst 4078 2 1 3859 4080
subst 4076 1 2 4081 3635
mp 4074 4075 4082
= 3641 1
= 3645 1
s 13
+ 6 17
= 1 4087
spec 11 1 96
spec 10 5 4089
refl 4070
law 4091
subst 4088 4070 4086 4090 4092
= 3645 3596
refl 9
law 4095
subst 4094 8 13 96 4096
subst 4085 4086 4070 4093 4097
subst 4084 9 4070 4098 3697
intro 4099
gen 4100
mp 4073 4083 4101
gen 4102
mp 16 4069 4103
intro 4104
+ 6 3596
s 3597
= 4106 4107
imp 10 4108
all 4109
+ 3596 0
s 3604
= 4111 4112
ind 10
+ 6 0
= 4115 1
= 6 3596
refl 3596
law 4118
subst 4117 1 3604 4024 4119
add0 3596
law 4121
subst 4116 3596 4112 4120 4122
mp 4113 4114 4123
+ 3783 6
= 4125 1
s 7
+ 3783 5
s 4128
= 4129 1
s 9
s 3645
= 4132 3596
refl 4131
law 4134
subst 4133 9 3597 4046 4135
= 4129 3596
refl 4127
law 4138
subst 4137 7 9 96 4139
subst 4130 4131 4107 4136 4140
addS 6 1
law 4142
subst 4126 4127 4107 4141 4143
intro 4144
gen 4145
mp 4110 4124 4146
gen 4147
mp 12 4105 4148
intro 4149
+ 0 3596
= 4151 3596
imp 3 4152
all 4153
+ 0 0
= 4155 0
ind 3
add0 0
law 4158
mp 4156 4157 4159
+ 0 6
= 4161 1
s 2
s 4077
= 4164 3596
refl 4163
law 4166
subst 4165 2 1 96 4167
addS 0 1
law 4169
subst 4162 4163 3596 4168 4170
intro 4171
gen 4172
mp 4154 4160 4173
mp 4 4150 4174"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((n2 + (n5 + ((n1 * n10) + (n0 * n11)))) = (n3 + (n4 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n2 + n6) + ((n5 + n9) + ((n1 * n10) + (n0 * n11)))) = ((n3 + n7) + ((n4 + n8) + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n6 + (n9 + ((n1 * n10) + (n0 * n11)))) = (n7 + (n8 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, ((n2 + (n5 + ((n1 * n10) + (n0 * n11)))) = (n3 + (n4 + ((n0 * n10) + (n1 * n11))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n6) + ((n5 + n9) + ((n1 * n10) + (n0 * n11)))) = ((n3 + n7) + ((n4 + n8) + ((n0 * n10) + (n1 * n11))))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((n6 + (n9 + ((n1 * n10) + (n0 * n11)))) = (n7 + (n8 + ((n0 * n10) + (n1 * n11))))))))))))))))))) :=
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
