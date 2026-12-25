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
v n7
+ 0 1
v n2
v n6
v n1
* 4 5
v n0
* 1 7
+ 6 8
+ 3 9
+ 2 10
v n4
+ 12 4
v n3
* 1 5
* 4 7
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
+ 73 76
+ 96 79
+ 81 74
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
* 76 17
+ 142 111
+ 82 143
+ 74 144
* 110 17
+ 146 77
+ 81 147
+ 73 148
= 145 149
imp 150 89
all 151
imp 152 89
spec 139 5 109
+ 45 1
* 76 155
+ 75 156
+ 17 157
+ 73 158
* 74 155
+ 83 160
+ 82 161
+ 81 162
= 159 163
spec 151 155 109
* 97 45
* 99 0
+ 166 167
* 99 45
* 97 0
+ 169 170
= 168 171
+ 159 171
+ 163 171
= 173 174
+ 45 5
* 110 176
+ 142 177
+ 82 178
+ 74 179
+ 180 1
* 76 176
+ 146 182
+ 81 183
+ 73 184
+ 185 1
= 181 186
= 180 185
imp 187 188
* 110 82
+ 45 17
* 126 191
+ 190 192
+ 81 193
+ 76 194
+ 195 1
= 196 8
= 195 5
imp 197 198
all 199
spec 40 159 109
spec 200 163 201
spec 189 171 202
mp 175 203 109
intro 204
+ 146 83
+ 81 206
+ 96 207
* 208 45
+ 74 110
+ 142 115
+ 82 211
+ 210 212
* 213 0
+ 209 214
+ 180 215
= 216 1
+ 163 168
+ 185 215
= 186 219
* 213 45
* 208 0
+ 221 222
= 1 223
refl 168
law 225
subst 224 168 171 109 226
refl 174
law 228
subst 220 171 168 227 229
* 1 74
* 1 76
* 5 74
* 5 76
+ 74 76
+ 73 235
+ 81 236
+ 82 237
+ 17 238
+ 234 239
+ 233 240
+ 232 241
+ 231 242
+ 185 223
= 1 244
= 244 1
+ 82 98
+ 234 247
+ 231 248
+ 17 96
+ 233 250
+ 232 251
+ 249 252
* 17 110
+ 81 96
+ 254 255
+ 234 256
* 5 110
* 17 76
+ 82 210
+ 259 260
+ 258 261
+ 257 262
= 263 1
+ 248 252
+ 231 265
+ 256 262
+ 234 267
+ 234 1
= 268 269
= 267 1
+ 233 239
+ 232 272
+ 234 273
+ 76 110
+ 74 275
+ 73 276
+ 81 277
+ 82 278
+ 259 279
+ 258 280
+ 254 281
= 282 1
+ 234 272
+ 232 284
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
spec 34 234 109
spec 300 233 301
spec 294 239 302
refl 285
law 304
subst 289 284 241 303 305
+ 254 288
+ 258 292
= 307 308
spec 300 232 301
spec 309 272 310
subst 283 285 242 306 311
+ 247 252
+ 234 313
+ 255 262
+ 254 315
= 316 292
= 315 1
+ 17 237
+ 233 319
+ 232 320
+ 82 321
+ 82 277
+ 259 323
+ 258 324
+ 81 325
= 326 1
+ 82 320
+ 232 328
+ 81 324
+ 258 330
= 331 288
= 330 1
+ 82 319
+ 233 334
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
spec 348 233 349
spec 357 319 358
subst 333 335 272 354 359
refl 329
law 361
subst 332 328 272 360 362
+ 81 288
+ 258 341
= 364 365
spec 348 232 349
spec 366 320 367
subst 327 329 273 363 368
+ 98 252
+ 82 370
+ 96 262
+ 81 372
= 373 341
= 372 1
+ 17 236
+ 233 376
+ 232 377
+ 81 378
+ 82 276
+ 259 380
+ 258 381
+ 73 382
= 383 1
+ 81 377
+ 232 385
+ 73 381
+ 258 387
= 388 288
= 387 1
+ 81 376
+ 233 391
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
spec 403 233 404
spec 412 376 413
subst 390 392 320 409 414
refl 386
law 416
subst 389 385 320 415 417
+ 73 288
+ 258 345
= 419 420
spec 403 232 404
spec 421 377 422
subst 384 386 321 418 423
+ 74 252
+ 81 425
+ 76 262
+ 73 427
= 428 345
= 427 1
+ 74 251
+ 232 431
+ 76 261
+ 258 433
= 434 288
= 433 1
+ 74 250
+ 233 437
+ 76 260
+ 259 439
= 440 290
= 439 1
+ 74 96
+ 17 443
+ 76 210
+ 82 445
= 446 339
+ 76 400
+ 76 1
+ 74 449
= 448 450
+ 110 8
+ 110 1
+ 5 453
= 452 454
all 455
spec 34 74 109
spec 456 73 457
spec 451 76 458
refl 444
law 460
subst 447 443 236 459 461
+ 76 339
+ 82 449
= 463 464
spec 456 17 457
spec 465 96 466
subst 442 444 376 462 467
refl 438
law 469
subst 441 437 376 468 470
+ 76 290
+ 259 449
= 472 473
spec 456 233 457
spec 474 250 475
subst 436 438 377 471 476
refl 432
law 478
subst 435 431 377 477 479
+ 76 288
+ 258 449
= 481 482
spec 456 232 457
spec 483 251 484
subst 430 432 378 480 485
refl 426
law 487
subst 429 425 378 486 488
+ 96 1
+ 73 449
= 490 491
+ 74 5
+ 493 1
= 494 399
all 495
spec 23 81 109
spec 496 74 497
spec 492 252 498
subst 375 426 379 489 499
subst 375 379 321 424 500
refl 371
law 502
subst 374 370 321 501 503
+ 255 1
+ 81 490
= 505 506
+ 73 5
+ 508 1
= 509 344
all 510
spec 23 82 109
spec 511 98 512
spec 507 252 513
subst 318 371 322 504 514
subst 318 322 273 369 515
refl 314
law 517
subst 317 313 273 516 518
+ 256 1
+ 254 505
= 520 521
+ 295 5
+ 523 1
= 524 296
all 525
spec 23 234 109
spec 526 247 527
spec 522 252 528
subst 271 314 274 519 529
subst 271 274 242 312 530
refl 266
law 532
subst 270 265 242 531 533
+ 257 1
+ 234 520
= 535 536
+ 254 5
+ 538 1
+ 254 8
= 539 540
all 541
spec 23 231 109
spec 542 248 543
spec 537 252 544
subst 264 266 243 534 545
+ 249 168
+ 257 223
= 548 535
= 223 1
+ 252 0
add0 252
law 552
+ 252 167
+ 262 222
+ 262 1
= 555 556
= 222 1
* 249 0
mul0 249
law 560
* 1 0
= 222 562
= 208 1
+ 234 82
+ 231 565
+ 98 566
+ 254 81
+ 234 568
+ 96 569
= 570 1
+ 82 74
+ 234 572
+ 231 573
+ 81 574
+ 81 76
+ 254 576
+ 234 577
+ 73 578
= 579 1
+ 81 573
+ 231 581
+ 73 577
+ 234 583
= 584 269
= 583 1
+ 81 572
+ 234 587
+ 73 576
+ 254 589
= 590 292
+ 73 341
+ 81 345
= 592 593
spec 403 82 404
spec 594 74 595
refl 588
law 597
subst 591 587 247 596 598
+ 73 292
+ 254 345
= 600 601
spec 403 234 404
spec 602 572 603
subst 586 588 248 599 604
refl 582
law 606
subst 585 581 248 605 607
+ 73 269
+ 234 345
= 609 610
spec 403 231 404
spec 611 573 612
subst 580 582 249 608 613
+ 74 566
+ 81 615
+ 76 569
+ 73 617
= 618 345
= 617 1
+ 74 565
+ 231 621
+ 76 568
+ 234 623
= 624 269
= 623 1
+ 74 82
+ 234 627
+ 76 81
+ 254 629
= 630 292
+ 1 76
= 449 632
spec 15 74 109
spec 633 82 634
refl 628
law 636
subst 631 627 572 635 637
+ 76 292
+ 254 449
= 639 640
spec 456 234 457
spec 641 82 642
subst 626 628 573 638 643
refl 622
law 645
subst 625 621 573 644 646
+ 76 269
+ 234 449
= 648 649
spec 456 231 457
spec 650 565 651
subst 620 622 574 647 652
refl 616
law 654
subst 619 615 574 653 655
spec 492 566 498
subst 571 616 575 656 657
subst 571 575 249 614 658
= 208 490
= 207 1
+ 231 234
+ 82 662
+ 234 254
+ 81 664
= 665 1
+ 82 234
+ 231 667
+ 81 254
+ 234 669
= 670 269
+ 1 81
= 341 672
spec 15 82 109
spec 673 234 674
refl 668
law 676
subst 671 667 565 675 677
+ 81 269
+ 234 341
= 679 680
spec 348 231 349
spec 681 234 682
subst 666 668 566 678 683
= 207 341
= 206 1
+ 234 231
+ 1 254
= 292 688
spec 15 234 109
spec 689 231 690
+ 234 84
+ 254 83
= 693 292
= 77 232
spec 57 74 109
spec 695 1 696
refl 692
law 698
subst 694 84 231 697 699
+ 1 83
= 206 701
* 1 110
= 111 703
spec 57 76 109
spec 704 5 705
refl 85
law 707
subst 702 83 234 706 708
subst 686 692 687 700 709
subst 686 687 662 691 710
refl 86
law 712
subst 685 85 662 711 713
subst 661 663 566 684 714
refl 99
law 716
subst 660 86 566 715 717
subst 564 567 249 659 718
refl 167
law 720
subst 563 99 249 719 721
subst 558 559 0 561 722
refl 554
law 724
subst 557 167 0 723 725
+ 1 222
= 223 727
= 221 1
* 252 45
* 262 45
= 731 1
* 232 45
* 251 45
+ 733 734
* 258 45
* 261 45
+ 736 737
= 738 1
+ 232 734
+ 258 737
= 741 288
= 737 1
* 233 45
* 250 45
+ 744 745
* 259 45
* 260 45
+ 747 748
= 749 1
+ 233 745
+ 259 748
= 752 290
= 748 1
* 17 45
* 96 45
+ 755 756
* 82 45
* 210 45
+ 758 759
= 760 1
+ 17 756
+ 82 759
= 763 339
= 759 1
* 73 45
* 76 45
+ 766 767
* 74 45
* 110 45
+ 769 770
= 771 1
+ 73 767
+ 74 770
= 774 400
spec 47 76 109
refl 773
law 777
subst 775 767 76 776 778
+ 1 770
= 771 780
spec 47 73 109
refl 768
law 783
subst 781 766 73 782 784
subst 772 773 96 779 785
* 210 1
+ 84 111
= 787 788
+ 76 5
* 790 1
+ 77 50
= 791 792
all 793
spec 71 73 109
spec 794 76 795
spec 789 45 796
subst 765 768 96 786 797
refl 762
law 799
subst 764 756 96 798 800
+ 1 759
= 760 802
spec 47 17 109
refl 757
law 805
subst 803 755 17 804 806
subst 761 762 250 801 807
* 260 1
* 82 1
+ 810 787
= 809 811
+ 81 5
* 813 1
* 81 1
+ 815 50
= 814 816
all 817
spec 71 17 109
spec 818 96 819
spec 812 45 820
subst 754 757 250 808 821
refl 751
law 823
subst 753 745 250 822 824
+ 1 748
= 749 826
spec 47 233 109
refl 746
law 829
subst 827 744 233 828 830
subst 750 751 251 825 831
* 261 1
* 259 1
+ 834 809
= 833 835
* 82 110
+ 837 5
* 838 1
* 837 1
+ 840 50
= 839 841
all 842
spec 71 233 109
spec 843 250 844
spec 836 45 845
subst 743 746 251 832 846
refl 740
law 848
subst 742 734 251 847 849
+ 1 737
= 738 851
spec 47 232 109
refl 735
law 854
subst 852 733 232 853 855
subst 739 740 252 850 856
* 262 1
* 258 1
+ 859 833
= 858 860
* 17 126
+ 862 5
* 863 1
* 862 1
+ 865 50
= 864 866
all 867
spec 71 232 109
spec 868 251 869
spec 861 45 870
subst 732 735 252 857 871
= 221 46
= 213 1
+ 233 17
+ 232 875
+ 96 876
+ 259 82
+ 258 878
+ 210 879
= 880 1
+ 17 76
+ 233 882
+ 232 883
+ 73 884
+ 82 110
+ 259 886
+ 258 887
+ 74 888
= 889 1
+ 73 883
+ 232 891
+ 74 887
+ 258 893
= 894 288
= 893 1
+ 73 882
+ 233 897
+ 74 886
+ 259 899
= 900 290
+ 74 339
+ 82 400
= 902 903
+ 76 8
+ 5 449
= 905 906
all 907
spec 34 73 109
spec 908 17 909
spec 904 76 910
refl 898
law 912
subst 901 897 250 911 913
+ 74 290
+ 259 400
= 915 916
spec 908 233 909
spec 917 882 918
subst 896 898 251 914 919
refl 892
law 921
subst 895 891 251 920 922
+ 74 288
+ 258 400
= 924 925
spec 908 232 909
spec 926 883 927
subst 890 892 252 923 928
+ 76 876
+ 73 930
+ 110 879
+ 74 932
= 933 400
= 932 1
+ 76 875
+ 232 936
+ 110 878
+ 258 938
= 939 288
= 938 1
+ 76 17
+ 233 942
+ 110 82
+ 259 944
= 945 290
+ 1 110
= 453 947
spec 15 76 109
spec 948 17 949
refl 943
law 951
subst 946 942 882 950 952
+ 110 290
+ 259 453
= 954 955
+ 126 8
+ 126 1
+ 5 958
= 957 959
all 960
spec 34 76 109
spec 961 233 962
spec 956 17 963
subst 941 943 883 953 964
refl 937
law 966
subst 940 936 883 965 967
+ 110 288
+ 258 453
= 969 970
spec 961 232 962
spec 971 875 972
subst 935 937 884 968 973
refl 931
law 975
subst 934 930 884 974 976
+ 210 1
+ 74 453
= 978 979
+ 790 1
= 981 905
all 982
spec 23 73 109
spec 983 76 984
spec 980 876 985
subst 881 931 885 977 986
subst 881 885 252 929 987
= 213 978
= 212 1
+ 232 233
+ 17 991
+ 258 259
+ 82 993
= 994 1
+ 17 233
+ 232 996
+ 82 259
+ 258 998
= 999 288
+ 1 82
= 339 1001
spec 15 17 109
spec 1002 233 1003
refl 997
law 1005
subst 1000 996 875 1004 1006
+ 82 288
+ 258 339
= 1008 1009
+ 81 8
+ 5 341
= 1011 1012
all 1013
spec 34 17 109
spec 1014 232 1015
spec 1010 233 1016
subst 995 997 876 1007 1017
= 212 339
= 211 1
+ 233 232
+ 1 259
= 290 1022
spec 15 233 109
spec 1023 232 1024
+ 233 77
+ 259 115
= 1027 290
spec 704 1 705
refl 1026
law 1030
subst 1028 77 232 1029 1031
+ 1 115
= 211 1033
spec 695 5 696
refl 78
law 1036
subst 1034 75 233 1035 1037
subst 1020 1026 1021 1032 1038
subst 1020 1021 991 1025 1039
refl 79
law 1041
subst 1019 78 991 1040 1042
subst 990 992 876 1018 1043
refl 97
law 1045
subst 989 79 876 1044 1046
subst 874 877 252 988 1047
refl 166
law 1049
subst 873 97 252 1048 1050
subst 729 730 252 872 1051
subst 728 166 252 1052 226
subst 550 554 551 726 1053
subst 550 551 252 553 1054
refl 547
law 1056
subst 549 168 252 1055 1057
+ 1 223
= 244 1059
= 185 1
= 185 345
= 184 1
+ 234 74
+ 231 1064
+ 82 1065
+ 254 76
+ 234 1067
+ 81 1068
= 1069 1
+ 82 1064
+ 231 1071
+ 81 1067
+ 234 1073
= 1074 269
+ 81 292
+ 254 341
= 1076 1077
spec 348 234 349
spec 1078 74 1079
refl 1072
law 1081
subst 1075 1071 573 1080 1082
spec 681 1064 682
subst 1070 1072 574 1083 1084
= 184 341
= 183 1
+ 231 74
+ 234 1088
+ 254 269
+ 234 292
= 1090 1091
spec 300 231 301
spec 1092 74 1093
+ 234 160
+ 254 182
= 1096 292
= 182 1
+ 74 231
spec 633 231 634
+ 769 84
+ 767 83
= 1102 1
+ 74 84
+ 76 83
= 1105 449
refl 1104
law 1107
subst 1106 84 231 697 1108
= 1102 701
spec 47 74 109
refl 1101
law 1112
subst 1110 769 74 1111 1113
subst 1103 1104 1099 1109 1114
+ 767 77
= 156 1116
* 110 8
+ 115 111
= 1118 1119
all 1120
spec 65 74 109
spec 1121 45 1122
spec 1117 1 1123
subst 1098 1101 1099 1115 1124
subst 1098 1099 1088 1100 1125
refl 1095
law 1127
subst 1097 160 1088 1126 1128
+ 1 182
= 183 1130
refl 161
law 1132
subst 1131 83 234 706 1133
subst 1087 1095 1089 1129 1134
subst 1087 1089 1065 1094 1135
refl 162
law 1137
subst 1086 161 1065 1136 1138
subst 1063 1066 574 1085 1139
refl 163
law 1141
subst 1062 162 574 1140 1142
subst 1061 575 249 614 1143
refl 218
law 1145
subst 1060 163 249 1144 1146
subst 246 547 253 1058 1147
subst 246 253 243 546 1148
subst 245 218 243 1149 1146
+ 252 249
+ 262 257
= 1152 1
+ 231 241
+ 232 1154
+ 258 269
+ 234 288
= 1156 1157
+ 862 8
+ 862 1
+ 5 1160
= 1159 1161
all 1162
spec 34 232 109
spec 1163 231 1164
spec 1158 241 1165
+ 251 249
+ 232 1167
+ 261 257
+ 258 1169
= 1170 288
= 1169 1
+ 231 240
+ 233 1173
+ 259 269
+ 234 290
= 1175 1176
+ 837 8
+ 837 1
+ 5 1179
= 1178 1180
all 1181
spec 34 233 109
spec 1182 231 1183
spec 1177 240 1184
+ 250 249
+ 233 1186
+ 260 257
+ 259 1188
= 1189 290
= 1188 1
+ 234 238
+ 231 1192
+ 17 1193
+ 254 278
+ 234 1195
+ 82 1196
= 1197 1
+ 17 1192
+ 231 1199
+ 82 1195
+ 234 1201
= 1202 269
+ 82 292
+ 254 339
= 1204 1205
spec 1014 234 1015
spec 1206 238 1207
refl 1200
law 1209
subst 1203 1199 240 1208 1210
+ 82 269
+ 234 339
= 1212 1213
spec 1014 231 1015
spec 1214 1192 1215
subst 1198 1200 1173 1211 1216
+ 96 249
+ 17 1218
+ 210 257
+ 82 1220
= 1221 339
= 1220 1
+ 81 235
+ 82 1224
+ 234 1225
+ 231 1226
+ 73 1227
+ 73 275
+ 81 1229
+ 254 1230
+ 234 1231
+ 74 1232
= 1233 1
+ 73 1226
+ 231 1235
+ 74 1231
+ 234 1237
= 1238 269
= 1237 1
+ 73 1225
+ 234 1241
+ 74 1230
+ 254 1243
= 1244 292
= 1243 1
+ 73 1224
+ 82 1247
+ 74 1229
+ 81 1249
= 1250 341
+ 74 345
+ 73 400
= 1252 1253
spec 908 81 909
spec 1254 235 1255
refl 1248
law 1257
subst 1251 1247 237 1256 1258
+ 74 341
+ 81 400
= 1260 1261
spec 908 82 909
spec 1262 1224 1263
subst 1246 1248 238 1259 1264
refl 1242
law 1266
subst 1245 1241 238 1265 1267
+ 74 292
+ 254 400
= 1269 1270
spec 908 234 909
spec 1271 1225 1272
subst 1240 1242 1192 1268 1273
refl 1236
law 1275
subst 1239 1235 1192 1274 1276
+ 74 269
+ 234 400
= 1278 1279
spec 908 231 909
spec 1280 1226 1281
subst 1234 1236 1193 1277 1282
+ 76 249
+ 73 1284
+ 110 257
+ 74 1286
= 1287 400
= 1286 1
+ 76 248
+ 231 1290
+ 110 256
+ 234 1292
= 1293 269
= 1292 1
+ 76 247
+ 234 1296
+ 110 255
+ 254 1298
= 1299 292
= 1298 1
+ 76 98
+ 82 1302
+ 110 96
+ 81 1304
= 1305 341
= 1304 1
+ 76 74
+ 81 1308
+ 110 76
+ 73 1310
= 1311 345
spec 948 74 949
refl 1309
law 1314
subst 1312 1308 235 1313 1315
+ 110 345
+ 73 453
= 1317 1318
spec 961 81 962
spec 1319 74 1320
subst 1307 1309 1224 1316 1321
refl 1303
law 1323
subst 1306 1302 1224 1322 1324
+ 110 341
+ 81 453
= 1326 1327
spec 961 82 962
spec 1328 98 1329
subst 1301 1303 1225 1325 1330
refl 1297
law 1332
subst 1300 1296 1225 1331 1333
+ 110 292
+ 254 453
= 1335 1336
spec 961 234 962
spec 1337 247 1338
subst 1295 1297 1226 1334 1339
refl 1291
law 1341
subst 1294 1290 1226 1340 1342
+ 110 269
+ 234 453
= 1344 1345
spec 961 231 962
spec 1346 248 1347
subst 1289 1291 1227 1343 1348
refl 1285
law 1350
subst 1288 1284 1227 1349 1351
spec 980 249 985
subst 1223 1285 1228 1352 1353
subst 1223 1228 1193 1283 1354
refl 1219
law 1356
subst 1222 1218 1193 1355 1357
+ 260 1
+ 82 978
= 1359 1360
+ 813 1
= 1362 1011
all 1363
spec 23 17 109
spec 1364 96 1365
spec 1361 249 1366
subst 1191 1219 1194 1358 1367
subst 1191 1194 1173 1217 1368
refl 1187
law 1370
subst 1190 1186 1173 1369 1371
+ 261 1
+ 259 1359
= 1373 1374
+ 838 1
= 1376 1178
all 1377
spec 23 233 109
spec 1378 250 1379
spec 1375 249 1380
subst 1172 1187 1174 1372 1381
subst 1172 1174 1154 1185 1382
refl 1168
law 1384
subst 1171 1167 1154 1383 1385
+ 258 1373
= 556 1387
+ 863 1
= 1389 1159
all 1390
spec 23 232 109
spec 1391 251 1392
spec 1388 249 1393
subst 1153 1168 1155 1386 1394
subst 1153 1155 243 1166 1395
+ 252 171
+ 262 215
= 1398 556
= 215 1
+ 249 0
add0 249
law 1402
+ 249 170
+ 257 214
= 1405 535
= 214 1
* 252 0
mul0 252
law 1409
= 214 562
refl 170
law 1412
subst 1411 97 252 1048 1413
subst 1407 1408 0 1410 1414
refl 1404
law 1416
subst 1406 170 0 1415 1417
+ 1 214
= 215 1419
= 209 1
* 249 45
* 257 45
= 1423 1
* 231 45
* 248 45
+ 1425 1426
* 234 45
* 256 45
+ 1428 1429
= 1430 1
+ 231 1426
+ 234 1429
= 1433 269
= 1429 1
* 247 45
+ 1428 1436
* 254 45
* 255 45
+ 1438 1439
= 1440 1
+ 234 1436
+ 254 1439
= 1443 292
= 1439 1
* 98 45
+ 758 1446
* 81 45
+ 1448 756
= 1449 1
+ 82 1446
+ 81 756
= 1452 341
= 756 1
+ 1448 769
= 768 1
+ 81 769
= 773 345
refl 1457
law 1459
subst 1458 769 74 1111 1460
+ 1 767
= 768 1462
spec 47 81 109
refl 1455
law 1465
subst 1463 1448 81 1464 1466
subst 1456 1457 98 1461 1467
* 96 1
* 73 1
+ 1470 77
= 1469 1471
* 493 1
+ 84 50
= 1473 1474
all 1475
spec 71 81 109
spec 1476 74 1477
spec 1472 45 1478
subst 1454 1455 98 1468 1479
refl 1451
law 1481
subst 1453 1446 98 1480 1482
+ 1 756
= 1449 1484
spec 47 82 109
refl 1447
law 1487
subst 1485 758 82 1486 1488
subst 1450 1451 247 1483 1489
* 255 1
+ 815 1469
= 1491 1492
* 508 1
+ 1470 50
= 1494 1495
all 1496
spec 71 82 109
spec 1497 98 1498
spec 1493 45 1499
subst 1445 1447 247 1490 1500
refl 1442
law 1502
subst 1444 1436 247 1501 1503
+ 1 1439
= 1440 1505
spec 47 234 109
refl 1437
law 1508
subst 1506 1428 234 1507 1509
subst 1441 1442 248 1504 1510
* 256 1
* 254 1
+ 1513 1491
= 1512 1514
* 523 1
* 295 1
+ 1517 50
= 1516 1518
all 1519
spec 71 234 109
spec 1520 247 1521
spec 1515 45 1522
subst 1435 1437 248 1511 1523
refl 1432
law 1525
subst 1434 1426 248 1524 1526
+ 1 1429
= 1430 1528
spec 47 231 109
refl 1427
law 1531
subst 1529 1425 231 1530 1532
subst 1431 1432 249 1527 1533
* 257 1
* 234 1
+ 1536 1512
= 1535 1537
* 538 1
+ 1513 50
= 1539 1540
all 1541
spec 71 231 109
spec 1542 248 1543
spec 1538 45 1544
subst 1424 1427 249 1534 1545
= 209 46
refl 169
law 1548
subst 1547 99 249 719 1549
subst 1421 1422 249 1546 1550
refl 171
law 1552
subst 1420 169 249 1551 1553
subst 1400 1404 1401 1418 1554
subst 1400 1401 249 1403 1555
refl 1397
law 1557
subst 1399 171 249 1556 1558
+ 1 215
= 216 1560
= 180 1
= 180 400
= 179 1
+ 233 76
+ 232 1565
+ 17 1566
+ 259 110
+ 258 1568
+ 82 1569
= 1570 1
+ 17 1565
+ 232 1572
+ 82 1568
+ 258 1574
= 1575 288
+ 82 290
+ 259 339
= 1577 1578
spec 1014 233 1015
spec 1579 76 1580
refl 1573
law 1582
subst 1576 1572 883 1581 1583
spec 1010 1565 1016
subst 1571 1573 884 1584 1585
= 179 339
= 178 1
+ 232 76
+ 233 1589
+ 259 288
+ 258 290
= 1591 1592
spec 1182 232 1183
spec 1593 76 1594
+ 233 156
+ 259 177
= 1597 290
= 177 1
+ 76 232
spec 948 232 949
+ 770 115
= 1602 1
+ 76 77
+ 110 115
= 1605 453
refl 1604
law 1607
subst 1606 77 232 1029 1608
= 1602 1033
refl 1116
law 1611
subst 1610 767 76 776 1612
subst 1603 1604 1600 1609 1613
* 110 155
+ 770 111
= 1615 1616
* 126 8
+ 131 127
= 1618 1619
all 1620
spec 65 76 109
spec 1621 45 1622
spec 1617 1 1623
subst 1599 1116 1600 1614 1624
subst 1599 1600 1589 1601 1625
refl 1596
law 1627
subst 1598 156 1589 1626 1628
+ 1 177
= 178 1630
refl 157
law 1632
subst 1631 75 233 1035 1633
subst 1588 1596 1590 1629 1634
subst 1588 1590 1566 1595 1635
refl 158
law 1637
subst 1587 157 1566 1636 1638
subst 1564 1567 884 1586 1639
refl 159
law 1641
subst 1563 158 884 1640 1642
subst 1562 885 252 929 1643
refl 173
law 1645
subst 1561 159 252 1644 1646
subst 217 1397 1151 1559 1647
subst 217 1151 243 1396 1648
subst 217 243 218 1150 1649
subst 217 218 174 230 1650
mp 175 205 1651
intro 1652
+ 46 222
+ 209 562
= 1654 1655
= 1 213
subst 1657 97 99 109 1046
+ 169 167
refl 1659
law 1660
subst 1656 99 97 1658 1661
mp 172 1653 1662
mp 164 165 1663
intro 1664
mp 153 154 1665
intro 1666
mp 141 109 1667
intro 1668
gen 1669
mp 102 109 1670
intro 1671
dne 1672
mp 125 109 1673
intro 1674
gen 1675
mp 105 109 1676
intro 1677
dne 1678
intro 1679
mp 108 109 1680
+ 210 113
+ 96 117
= 1682 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
+ 76 126
+ 1691 129
+ 210 133
= 1692 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
* 76 191
+ 1701 111
+ 82 1702
+ 210 1703
* 110 191
+ 1705 77
+ 81 1706
+ 96 1707
= 1704 1708
imp 1709 89
all 1710
imp 1711 89
spec 1698 176 109
* 74 176
+ 1714 77
+ 17 1715
+ 96 1716
+ 182 84
+ 82 1718
+ 98 1719
= 1717 1720
spec 1710 1 109
* 80 45
* 87 0
+ 1723 1724
* 87 45
* 80 0
+ 1726 1727
= 1725 1728
+ 1717 1728
+ 1720 1728
= 1730 1731
+ 1701 115
+ 82 1733
+ 210 1734
+ 1735 1
+ 1705 83
+ 81 1737
+ 96 1738
+ 1739 1
= 1736 1740
= 1735 1739
imp 1741 1742
+ 45 82
* 110 1744
* 126 17
+ 1745 1746
+ 81 1747
+ 1691 1748
+ 1749 1
= 1750 8
= 1749 5
imp 1751 1752
all 1753
spec 40 1717 109
spec 1754 1720 1755
spec 1743 1728 1756
mp 1732 1757 109
intro 1758
+ 73 207
* 1760 45
+ 74 212
* 1762 0
+ 1761 1763
+ 1735 1764
= 1765 1
+ 1720 1725
+ 1739 1764
= 1740 1768
* 1762 45
* 1760 0
+ 1770 1771
= 1 1772
refl 1725
law 1774
subst 1773 1725 1728 109 1775
refl 1731
law 1777
subst 1769 1728 1725 1776 1778
+ 1739 1772
= 1 1780
= 1780 1
+ 17 73
+ 233 1783
+ 232 1784
+ 1227 1785
+ 259 572
+ 258 1787
+ 1232 1788
= 1789 1
+ 1226 1785
+ 231 1791
+ 1231 1788
+ 234 1793
= 1794 269
= 1793 1
+ 1225 1785
+ 234 1797
+ 1230 1788
+ 254 1799
= 1800 292
= 1799 1
+ 1224 1785
+ 82 1803
+ 1229 1788
+ 81 1805
= 1806 341
= 1805 1
+ 235 1785
+ 81 1809
+ 275 1788
+ 73 1811
= 1812 345
= 1811 1
+ 76 1785
+ 74 1815
+ 110 1788
+ 76 1817
= 1818 449
= 1817 1
+ 76 1784
+ 232 1821
+ 110 1787
+ 258 1823
= 1824 288
= 1823 1
+ 76 1783
+ 233 1827
+ 110 572
+ 259 1829
= 1830 290
= 1829 1
+ 76 73
+ 17 1833
+ 110 74
+ 82 1835
= 1836 339
spec 948 73 949
refl 1834
law 1839
subst 1837 1833 96 1838 1840
+ 110 339
+ 82 453
= 1842 1843
spec 961 17 962
spec 1844 73 1845
subst 1832 1834 250 1841 1846
refl 1828
law 1848
subst 1831 1827 250 1847 1849
spec 956 1783 963
subst 1826 1828 251 1850 1851
refl 1822
law 1853
subst 1825 1821 251 1852 1854
spec 971 1784 972
subst 1820 1822 252 1855 1856
refl 1816
law 1858
subst 1819 1815 252 1857 1859
+ 275 1
+ 76 453
= 1861 1862
+ 110 5
+ 1864 1
= 1865 452
all 1866
spec 23 74 109
spec 1867 76 1868
spec 1863 1785 1869
subst 1814 1816 425 1860 1870
subst 1814 425 378 486 1871
refl 1810
law 1873
subst 1813 1809 378 1872 1874
+ 1229 1
+ 73 1861
= 1876 1877
spec 496 235 497
spec 1878 1785 1879
subst 1808 1810 379 1875 1880
subst 1808 379 321 424 1881
refl 1804
law 1883
subst 1807 1803 321 1882 1884
+ 1230 1
+ 81 1876
= 1886 1887
spec 511 1224 512
spec 1888 1785 1889
subst 1802 1804 322 1885 1890
subst 1802 322 273 369 1891
refl 1798
law 1893
subst 1801 1797 273 1892 1894
+ 1231 1
+ 254 1886
= 1896 1897
spec 526 1225 527
spec 1898 1785 1899
subst 1796 1798 274 1895 1900
subst 1796 274 242 312 1901
refl 1792
law 1903
subst 1795 1791 242 1902 1904
+ 1232 1
+ 234 1896
= 1906 1907
spec 542 1226 543
spec 1908 1785 1909
subst 1790 1792 243 1905 1910
+ 1227 1725
+ 1232 1772
= 1913 1906
= 1772 1
+ 1785 0
add0 1785
law 1917
+ 1785 1724
+ 1788 1771
+ 1788 1
= 1920 1921
= 1771 1
+ 82 81
+ 234 1924
+ 231 1925
* 1926 0
mul0 1926
law 1928
= 1771 562
= 1760 1
+ 81 566
+ 73 569
= 1933 1
+ 81 565
+ 231 1935
+ 73 568
+ 234 1937
= 1938 269
= 1937 1
+ 81 82
+ 234 1941
+ 73 81
+ 254 1943
= 1944 292
+ 1 73
= 345 1946
spec 15 81 109
spec 1947 82 1948
refl 1942
law 1950
subst 1945 1941 1924 1949 1951
spec 602 82 603
subst 1940 1942 1925 1952 1953
refl 1936
law 1955
subst 1939 1935 1925 1954 1956
spec 611 565 612
subst 1934 1936 1926 1957 1958
= 1760 345
refl 87
law 1961
subst 1960 86 566 715 1962
subst 1931 1932 1926 1959 1963
refl 1724
law 1965
subst 1930 87 1926 1964 1966
subst 1923 1927 0 1929 1967
refl 1919
law 1969
subst 1922 1724 0 1968 1970
+ 1 1771
= 1772 1972
= 1770 1
* 1785 45
* 1788 45
= 1976 1
* 1784 45
+ 733 1978
* 1787 45
+ 736 1980
= 1981 1
+ 232 1978
+ 258 1980
= 1984 288
= 1980 1
* 1783 45
+ 744 1987
* 572 45
+ 747 1989
= 1990 1
+ 233 1987
+ 259 1989
= 1993 290
= 1989 1
+ 755 766
+ 758 769
= 1997 1
+ 17 766
+ 82 769
= 2000 339
refl 1999
law 2002
subst 2001 766 73 782 2003
+ 1 769
= 1997 2005
refl 1996
law 2007
subst 2006 755 17 804 2008
subst 1998 1999 1783 2004 2009
* 572 1
+ 810 84
= 2011 2012
spec 818 73 819
spec 2013 45 2014
subst 1995 1996 1783 2010 2015
refl 1992
law 2017
subst 1994 1987 1783 2016 2018
+ 1 1989
= 1990 2020
refl 1988
law 2022
subst 2021 744 233 828 2023
subst 1991 1992 1784 2019 2024
* 1787 1
+ 834 2011
= 2026 2027
spec 843 1783 844
spec 2028 45 2029
subst 1986 1988 1784 2025 2030
refl 1983
law 2032
subst 1985 1978 1784 2031 2033
+ 1 1980
= 1981 2035
refl 1979
law 2037
subst 2036 733 232 853 2038
subst 1982 1983 1785 2034 2039
* 1788 1
+ 859 2026
= 2041 2042
spec 868 1784 869
spec 2043 45 2044
subst 1977 1979 1785 2040 2045
= 1770 46
= 1762 1
+ 73 876
+ 74 879
= 2050 1
+ 73 875
+ 232 2052
+ 74 878
+ 258 2054
= 2055 288
= 2054 1
+ 73 17
+ 233 2058
+ 259 627
= 2060 290
+ 1 74
= 400 2062
spec 15 73 109
spec 2063 17 2064
refl 2059
law 2066
subst 2061 2058 1783 2065 2067
spec 917 17 918
subst 2057 2059 1784 2068 2069
refl 2053
law 2071
subst 2056 2052 1784 2070 2072
spec 926 875 927
subst 2051 2053 1785 2073 2074
= 1762 400
refl 80
law 2077
subst 2076 79 876 1044 2078
subst 2048 2049 1785 2075 2079
refl 1723
law 2081
subst 2047 80 1785 2080 2082
subst 1974 1975 1785 2046 2083
subst 1973 1723 1785 2084 1775
subst 1915 1919 1916 1971 2085
subst 1915 1916 1785 1918 2086
refl 1912
law 2088
subst 1914 1725 1785 2087 2089
+ 1 1772
= 1780 2091
= 1739 1
+ 82 76
+ 234 2094
+ 231 2095
+ 98 2096
+ 81 110
+ 254 2098
+ 234 2099
+ 96 2100
= 2101 1
+ 82 235
+ 234 2103
+ 231 2104
+ 81 2105
+ 81 275
+ 254 2107
+ 234 2108
+ 73 2109
= 2110 1
+ 81 2104
+ 231 2112
+ 73 2108
+ 234 2114
= 2115 269
= 2114 1
+ 81 2103
+ 234 2118
+ 73 2107
+ 254 2120
= 2121 292
spec 594 235 595
refl 2119
law 2124
subst 2122 2118 1225 2123 2125
spec 602 2103 603
subst 2117 2119 1226 2126 2127
refl 2113
law 2129
subst 2116 2112 1226 2128 2130
spec 611 2104 612
subst 2111 2113 1227 2131 2132
+ 74 2096
+ 81 2134
+ 76 2100
+ 73 2136
= 2137 345
= 2136 1
+ 74 2095
+ 231 2140
+ 76 2099
+ 234 2142
= 2143 269
= 2142 1
+ 74 2094
+ 234 2146
+ 76 2098
+ 254 2148
= 2149 292
+ 76 341
+ 81 449
= 2151 2152
spec 456 82 457
spec 2153 76 2154
refl 2147
law 2156
subst 2150 2146 2103 2155 2157
spec 641 2094 642
subst 2145 2147 2104 2158 2159
refl 2141
law 2161
subst 2144 2140 2104 2160 2162
spec 650 2095 651
subst 2139 2141 2105 2163 2164
refl 2135
law 2166
subst 2138 2134 2105 2165 2167
spec 492 2096 498
subst 2102 2135 2106 2168 2169
subst 2102 2106 1227 2133 2170
= 1739 490
= 1738 1
+ 234 76
+ 231 2174
+ 82 2175
+ 254 110
+ 234 2177
+ 81 2178
= 2179 1
+ 82 2174
+ 231 2181
+ 81 2177
+ 234 2183
= 2184 269
spec 1078 76 1079
refl 2182
law 2187
subst 2185 2181 2095 2186 2188
spec 681 2174 682
subst 2180 2182 2096 2189 2190
= 1738 341
= 1737 1
+ 2174 231
+ 2177 234
= 2195 1
+ 231 76
+ 234 2197
spec 1092 76 1093
+ 76 231
+ 234 2200
+ 110 234
+ 254 2202
= 2203 292
spec 948 231 949
refl 2201
law 2206
subst 2204 2200 2197 2205 2207
+ 2177 1
= 2209 1336
spec 526 76 527
spec 2210 231 2211
subst 2196 2201 2198 2208 2212
subst 2196 2198 2175 2199 2213
+ 2174 84
+ 2177 83
= 2216 2209
refl 2215
law 2218
subst 2217 84 231 697 2219
= 1737 701
= 1705 1
+ 76 234
spec 948 234 949
+ 770 146
= 2225 1
+ 110 146
= 2227 453
refl 1105
law 2229
subst 2228 83 234 706 2230
+ 1 146
= 2225 2232
refl 1102
law 2234
subst 2233 767 76 776 2235
subst 2226 1105 2223 2231 2236
spec 1617 5 1623
subst 2222 1102 2223 2237 2238
subst 2222 2223 2174 2224 2239
refl 1718
law 2241
subst 2221 182 2174 2240 2242
subst 2193 2215 2194 2220 2243
subst 2193 2194 2175 2214 2244
refl 1719
law 2246
subst 2192 1718 2175 2245 2247
subst 2173 2176 2096 2191 2248
refl 1720
law 2250
subst 2172 1719 2096 2249 2251
subst 2093 2097 1227 2171 2252
refl 1767
law 2254
subst 2092 1720 1227 2253 2255
subst 1782 1912 1786 2090 2256
subst 1782 1786 243 1911 2257
subst 1781 1767 243 2258 2255
+ 378 1926
+ 81 73
+ 254 2261
+ 234 2262
+ 382 2263
= 2264 1
+ 377 1926
+ 232 2266
+ 381 2263
+ 258 2268
= 2269 288
= 2268 1
+ 376 1926
+ 233 2272
+ 380 2263
+ 259 2274
= 2275 290
= 2274 1
+ 236 1926
+ 17 2278
+ 276 2263
+ 82 2280
= 2281 339
= 2280 1
+ 235 1926
+ 73 2284
+ 275 2263
+ 74 2286
= 2287 400
= 2286 1
+ 82 576
+ 234 2290
+ 231 2291
+ 74 2292
+ 73 110
+ 81 2294
+ 254 2295
+ 234 2296
+ 76 2297
= 2298 1
+ 74 2291
+ 231 2300
+ 76 2296
+ 234 2302
= 2303 269
= 2302 1
+ 74 2290
+ 234 2306
+ 76 2295
+ 254 2308
= 2309 292
= 2308 1
+ 74 576
+ 82 2312
+ 76 2294
+ 81 2314
= 2315 341
+ 76 345
= 2317 491
spec 456 81 457
spec 2318 76 2319
refl 2313
law 2321
subst 2316 2312 1224 2320 2322
spec 2153 576 2154
subst 2311 2313 1225 2323 2324
refl 2307
law 2326
subst 2310 2306 1225 2325 2327
spec 641 2290 642
subst 2305 2307 1226 2328 2329
refl 2301
law 2331
subst 2304 2300 1226 2330 2332
spec 650 2291 651
subst 2299 2301 1227 2333 2334
+ 76 1926
+ 74 2336
+ 110 2263
+ 76 2338
= 2339 449
= 2338 1
+ 76 1925
+ 231 2342
+ 110 2262
+ 234 2344
= 2345 269
= 2344 1
+ 76 1924
+ 234 2348
+ 110 2261
+ 254 2350
= 2351 292
= 2350 1
+ 82 629
+ 110 73
+ 81 2355
= 2356 341
spec 948 81 949
refl 2354
law 2359
subst 2357 629 576 2358 2360
spec 1328 81 1329
subst 2353 2354 2290 2361 2362
refl 2349
law 2364
subst 2352 2348 2290 2363 2365
spec 1337 1924 1338
subst 2347 2349 2291 2366 2367
refl 2343
law 2369
subst 2346 2342 2291 2368 2370
spec 1346 1925 1347
subst 2341 2343 2292 2371 2372
refl 2337
law 2374
subst 2340 2336 2292 2373 2375
spec 1863 1926 1869
subst 2289 2337 2293 2376 2377
subst 2289 2293 1227 2335 2378
refl 2285
law 2380
subst 2288 2284 1227 2379 2381
+ 276 1
+ 74 1861
= 2383 2384
spec 983 235 984
spec 2385 1926 2386
subst 2283 2285 1228 2382 2387
subst 2283 1228 1193 1283 2388
refl 2279
law 2390
subst 2282 2278 1193 2389 2391
+ 380 1
+ 82 2383
= 2393 2394
spec 1364 236 1365
spec 2395 1926 2396
subst 2277 2279 1194 2392 2397
subst 2277 1194 1173 1217 2398
refl 2273
law 2400
subst 2276 2272 1173 2399 2401
+ 381 1
+ 259 2393
= 2403 2404
spec 1378 376 1379
spec 2405 1926 2406
subst 2271 2273 1174 2402 2407
subst 2271 1174 1154 1185 2408
refl 2267
law 2410
subst 2270 2266 1154 2409 2411
+ 382 1
+ 258 2403
= 2413 2414
spec 1391 377 1392
spec 2415 1926 2416
subst 2265 2267 1155 2412 2417
subst 2265 1155 243 1166 2418
+ 378 1728
+ 382 1764
= 2421 2413
= 1764 1
+ 1926 0
add0 1926
law 2425
+ 1926 1727
+ 2263 1763
+ 2263 1
= 2428 2429
= 1763 1
* 1785 0
mul0 1785
law 2433
= 1763 562
refl 1727
law 2436
subst 2435 80 1785 2080 2437
subst 2431 2432 0 2434 2438
refl 2427
law 2440
subst 2430 1727 0 2439 2441
+ 1 1763
= 1764 2443
= 1761 1
* 1926 45
* 2263 45
= 2447 1
* 1925 45
+ 1425 2449
* 2262 45
+ 1428 2451
= 2452 1
+ 231 2449
+ 234 2451
= 2455 269
= 2451 1
* 1924 45
+ 1428 2458
* 2261 45
+ 1438 2460
= 2461 1
+ 234 2458
+ 254 2460
= 2464 292
= 2460 1
+ 758 1448
+ 1448 766
= 2468 1
+ 82 1448
+ 81 766
= 2471 341
refl 2470
law 2473
subst 2472 1448 81 1464 2474
+ 1 766
= 2468 2476
refl 2467
law 2478
subst 2477 758 82 1486 2479
subst 2469 2470 1924 2475 2480
* 2261 1
+ 815 1470
= 2482 2483
spec 1497 81 1498
spec 2484 45 2485
subst 2466 2467 1924 2481 2486
refl 2463
law 2488
subst 2465 2458 1924 2487 2489
+ 1 2460
= 2461 2491
refl 2459
law 2493
subst 2492 1428 234 1507 2494
subst 2462 2463 1925 2490 2495
* 2262 1
+ 1513 2482
= 2497 2498
spec 1520 1924 1521
spec 2499 45 2500
subst 2457 2459 1925 2496 2501
refl 2454
law 2503
subst 2456 2449 1925 2502 2504
+ 1 2451
= 2452 2506
refl 2450
law 2508
subst 2507 1425 231 1530 2509
subst 2453 2454 1926 2505 2510
* 2263 1
+ 1536 2497
= 2512 2513
spec 1542 1925 1543
spec 2514 45 2515
subst 2448 2450 1926 2511 2516
= 1761 46
refl 1726
law 2519
subst 2518 87 1926 1964 2520
subst 2445 2446 1926 2517 2521
refl 1728
law 2523
subst 2444 1726 1926 2522 2524
subst 2423 2427 2424 2442 2525
subst 2423 2424 1926 2426 2526
refl 2420
law 2528
subst 2422 1728 1926 2527 2529
+ 1 1764
= 1765 2531
= 1735 1
+ 17 74
+ 233 2534
+ 232 2535
+ 96 2536
+ 259 2094
+ 258 2538
+ 210 2539
= 2540 1
+ 17 235
+ 233 2542
+ 232 2543
+ 73 2544
+ 82 275
+ 259 2546
+ 258 2547
+ 74 2548
= 2549 1
+ 73 2543
+ 232 2551
+ 74 2547
+ 258 2553
= 2554 288
= 2553 1
+ 73 2542
+ 233 2557
+ 74 2546
+ 259 2559
= 2560 290
spec 904 235 910
refl 2558
law 2563
subst 2561 2557 376 2562 2564
spec 917 2542 918
subst 2556 2558 377 2565 2566
refl 2552
law 2568
subst 2555 2551 377 2567 2569
spec 926 2543 927
subst 2550 2552 378 2570 2571
+ 76 2536
+ 73 2573
+ 110 2539
+ 74 2575
= 2576 400
= 2575 1
+ 76 2535
+ 232 2579
+ 110 2538
+ 258 2581
= 2582 288
= 2581 1
+ 76 2534
+ 233 2585
+ 110 2094
+ 259 2587
= 2588 290
= 2587 1
+ 17 1308
+ 82 1310
= 2592 339
refl 2591
law 2594
subst 2593 1308 235 1313 2595
spec 1844 74 1845
subst 2590 2591 2542 2596 2597
refl 2586
law 2599
subst 2589 2585 2542 2598 2600
spec 956 2534 963
subst 2584 2586 2543 2601 2602
refl 2580
law 2604
subst 2583 2579 2543 2603 2605
spec 971 2535 972
subst 2578 2580 2544 2606 2607
refl 2574
law 2609
subst 2577 2573 2544 2608 2610
spec 980 2536 985
subst 2541 2574 2545 2611 2612
subst 2541 2545 378 2572 2613
= 1735 978
= 1734 1
+ 233 74
+ 232 2617
+ 17 2618
+ 259 76
+ 258 2620
+ 82 2621
= 2622 1
+ 17 2617
+ 232 2624
+ 82 2620
+ 258 2626
= 2627 288
spec 1579 74 1580
refl 2625
law 2630
subst 2628 2624 2535 2629 2631
spec 1010 2617 1016
subst 2623 2625 2536 2632 2633
= 1734 339
= 1733 1
+ 2617 232
+ 2620 258
= 2638 1
+ 232 74
+ 233 2640
spec 1593 74 1594
+ 74 232
+ 233 2643
+ 76 258
+ 259 2645
= 2646 290
spec 633 232 634
refl 2644
law 2649
subst 2647 2643 2640 2648 2650
+ 2620 1
= 2652 473
spec 1378 74 1379
spec 2653 232 2654
subst 2639 2644 2641 2651 2655
subst 2639 2641 2618 2642 2656
+ 2617 77
+ 2620 115
= 2659 2652
refl 2658
law 2661
subst 2660 77 232 1029 2662
= 1733 1033
= 1701 1
+ 74 233
spec 633 233 634
+ 769 75
+ 767 142
= 2669 1
+ 74 75
+ 76 142
= 2672 449
refl 2671
law 2674
subst 2673 75 233 1035 2675
+ 1 142
= 2669 2677
refl 2668
law 2679
subst 2678 769 74 1111 2680
subst 2670 2671 2666 2676 2681
spec 1117 5 1123
subst 2665 2668 2666 2682 2683
subst 2665 2666 2617 2667 2684
refl 1715
law 2686
subst 2664 1714 2617 2685 2687
subst 2636 2658 2637 2663 2688
subst 2636 2637 2618 2657 2689
refl 1716
law 2691
subst 2635 1715 2618 2690 2692
subst 2616 2619 2536 2634 2693
refl 1717
law 2695
subst 2615 1716 2536 2694 2696
subst 2533 2537 378 2614 2697
refl 1730
law 2699
subst 2532 1717 378 2698 2700
subst 1766 2420 2260 2530 2701
subst 1766 2260 243 2419 2702
subst 1766 243 1767 2259 2703
subst 1766 1767 1731 1779 2704
mp 1732 1759 2705
intro 2706
+ 46 1771
+ 1761 562
= 2708 2709
= 1 1762
subst 2711 80 87 109 2078
+ 1726 1724
refl 2713
law 2714
subst 2710 87 80 2712 2715
mp 1729 2707 2716
mp 1721 1722 2717
intro 2718
mp 1712 1713 2719
intro 2720
mp 1700 109 2721
intro 2722
gen 2723
mp 91 109 2724
intro 2725
dne 2726
mp 1690 109 2727
intro 2728
gen 2729
mp 94 109 2730
intro 2731
dne 2732
intro 2733
mp 107 1681 2734
intro 2735
gen 2736
gen 2737
gen 2738
gen 2739
gen 2740
gen 2741
intro 2742
+ 82 17
* 2744 5
= 2745 1
* 1 18
* 5 2744
= 2748 1
* 1 17
+ 2750 55
* 5 82
* 5 17
+ 2752 2753
= 2754 1
+ 61 55
* 82 5
+ 2757 2753
+ 2757 1
= 2758 2759
spec 57 1 109
spec 56 5 2761
refl 2756
law 2763
subst 2760 55 50 2762 2764
+ 1 2753
= 2754 2766
spec 56 17 2761
refl 2751
law 2769
subst 2767 2750 61 2768 2770
subst 2755 2756 68 2765 2771
* 5 339
+ 2752 50
= 2773 2774
spec 65 1 109
spec 64 17 2776
spec 2775 5 2777
subst 2749 2751 68 2772 2778
* 2744 1
* 1 2744
= 2780 2781
spec 57 18 109
spec 2782 1 2783
subst 2746 2747 68 2779 2784
gen 2785
gen 2786
gen 2787
mp 72 2743 2788
intro 2789
s 1
+ 5 2791
* 17 2792
* 17 2791
+ 60 2794
= 2793 2795
imp 63 2796
all 2797
+ 1 0
* 5 2799
* 5 0
+ 50 2801
= 2800 2802
ind 63
+ 5 0
* 17 2805
= 2806 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 2810 2811
* 17 0
= 1 2813
mul0 5
law 2815
refl 2801
law 2817
subst 2814 2801 0 2816 2818
refl 2809
law 2820
subst 2812 0 2801 2819 2821
= 1 2810
add0 50
law 2824
subst 2823 2809 50 2825 2821
subst 2808 2809 2802 2822 2826
= 2806 61
add0 1
law 2829
refl 2800
law 2831
subst 2828 2799 1 2830 2832
subst 2807 50 2802 2827 2833
mp 2803 2804 2834
+ 17 6
* 82 2836
= 2837 1
* 17 9
s 18
* 82 2840
= 2841 1
+ 59 17
* 82 18
+ 2844 82
= 2845 1
+ 62 17
* 82 17
+ 2848 2757
+ 2849 82
= 2850 1
+ 61 17
+ 60 2852
+ 2757 82
+ 2848 2854
+ 2848 1
= 2855 2856
* 82 6
= 1 2858
mulS 17 1
law 2860
refl 2794
law 2862
subst 2859 2794 2852 2861 2863
refl 2853
law 2865
subst 2857 2852 2794 2864 2866
+ 2849 1
+ 2848 2759
= 2868 2869
* 81 82
+ 2871 5
+ 2872 1
+ 2871 8
= 2873 2874
all 2875
spec 23 60 109
spec 2876 61 2877
spec 2870 17 2878
subst 2851 2853 2795 2867 2879
= 2845 1001
refl 2843
law 2882
subst 2881 59 62 109 2883
subst 2846 2847 2795 2880 2884
mulS 17 8
law 2886
subst 2842 2843 2795 2885 2887
= 2837 810
addS 5 1
law 2890
refl 2793
law 2892
subst 2889 2792 9 2891 2893
subst 2838 2839 2795 2888 2894
intro 2895
gen 2896
mp 2798 2835 2897
gen 2898
gen 2899
mp 66 2790 2900
intro 2901
* 5 2791
* 2791 5
= 2903 2904
imp 56 2905
all 2906
= 562 42
ind 56
= 2801 1
* 0 5
= 1 2911
spec 43 1 109
refl 42
law 2914
subst 2912 42 0 2913 2915
mul0 1
law 2917
subst 2910 0 42 2916 2918
mp 2908 2909 2919
* 17 6
= 2921 1
+ 50 5
+ 60 17
= 2924 1
+ 55 5
* 6 17
= 1 2927
spec 53 1 109
spec 52 5 2929
refl 2904
law 2931
subst 2928 2904 2926 2930 2932
+ 1 17
= 2924 2934
refl 2923
law 2936
subst 2935 50 55 109 2937
subst 2925 2926 2904 2933 2938
mulS 5 1
law 2940
subst 2922 2923 2904 2939 2941
intro 2942
gen 2943
mp 2907 2920 2944
gen 2945
mp 58 2902 2946
intro 2947
* 6 2791
+ 2903 2791
= 2949 2950
imp 52 2951
all 2952
* 2791 0
+ 562 0
= 2954 2955
ind 52
* 6 0
= 2958 1
= 0 1
+ 2801 0
= 1 2961
add0 562
law 2963
refl 2955
law 2965
subst 2962 2955 562 2964 2966
= 1 2801
refl 562
law 2969
subst 2968 562 0 2918 2970
subst 2960 562 2955 2967 2971
mul0 2791
law 2973
subst 2959 0 2955 2972 2974
mp 2956 2957 2975
s 17
* 2977 6
= 2978 1
+ 49 6
* 2977 5
+ 2981 2977
= 2982 1
+ 51 6
+ 60 5
+ 2985 2977
= 2986 1
+ 51 5
s 2988
+ 2985 17
s 2990
= 2991 1
+ 2923 1
s 2993
+ 2924 5
s 2995
= 2996 1
+ 2923 2791
+ 2924 6
+ 1 6
= 2999 3000
= 1 2921
refl 2903
law 3003
subst 3002 2903 2923 2941 3004
refl 2998
law 3006
subst 3001 2923 2903 3005 3007
= 1 2999
addS 2923 1
law 3010
subst 3009 2998 2994 3011 3007
subst 2997 2998 2950 3008 3012
= 2991 2791
+ 2985 1
+ 2811 5
= 3015 3016
+ 2848 5
+ 3018 1
+ 2856 5
= 3019 3020
all 3021
spec 29 50 109
spec 3022 1 3023
spec 3017 5 3024
refl 2989
law 3026
subst 3014 2988 2993 3025 3027
subst 2992 2994 2950 3013 3028
addS 51 5
law 3030
subst 2987 2989 2950 3029 3031
+ 1 2977
= 2982 3033
refl 2980
law 3035
subst 3034 49 51 109 3036
subst 2983 2984 2950 3032 3037
mulS 6 1
law 3039
subst 2979 2980 2950 3038 3040
intro 3041
gen 3042
mp 2953 2976 3043
gen 3044
mp 54 2948 3045
intro 3046
* 5 45
= 3048 1
+ 562 1
+ 2801 5
= 3051 1
spec 3 1 109
= 3051 13
refl 3050
law 3055
subst 3054 562 0 2918 3056
subst 3052 2 1 3053 3057
mulS 1 0
law 3059
subst 3049 3050 1 3058 3060
gen 3061
mp 48 3047 3062
intro 3063
* 0 2791
= 3065 0
imp 43 3066
all 3067
* 0 0
= 3069 0
ind 43
mul0 0
law 3072
mp 3070 3071 3073
* 0 6
= 3075 1
+ 42 0
+ 2911 0
= 3078 1
add0 42
law 3080
subst 3079 42 0 109 3081
mulS 0 1
law 3083
subst 3076 3077 0 3082 3084
intro 3085
gen 3086
mp 3068 3074 3087
mp 44 3064 3088
intro 3089
+ 17 2791
= 3091 2792
imp 3092 37
imp 38 3093
all 3094
= 2805 2799
= 5 1
imp 3096 3097
ind 38
= 17 1
+ 17 0
= 3101 1
subst 3102 2799 1 2830 109
= 1 3101
add0 5
law 3105
refl 2805
law 3107
subst 3104 2805 5 3106 3108
subst 3100 2805 1 3103 3109
intro 3110
mp 3098 3099 3111
s 25
= 3113 9
inj 25 8
law 3115
+ 82 5
s 3117
= 3118 1
+ 82 6
= 3120 1
subst 3121 2792 9 2891 109
= 1 3120
addS 17 1
law 3124
refl 3091
law 3126
subst 3123 3091 3113 3125 3127
subst 3119 3091 9 3122 3128
mp 3114 3116 3129
mp 36 109 3130
intro 3131
intro 3132
gen 3133
mp 3095 3112 3134
gen 3135
gen 3136
mp 41 3090 3137
intro 3138
+ 82 18
= 3140 1
+ 2744 5
= 3142 1
+ 5 17
+ 3144 1
+ 17 82
+ 3146 1
+ 17 339
= 3147 3148
+ 3117 1
+ 82 8
= 3150 3151
all 3152
spec 23 5 109
spec 3153 17 3154
spec 3149 1 3155
= 3142 13
spec 1002 5 1003
refl 19
law 3159
subst 3157 18 3144 3158 3160
subst 3143 3145 31 3156 3161
= 1 3142
+ 2744 1
+ 82 25
= 3164 3165
spec 1364 5 1365
spec 3166 1 3167
subst 3163 19 20 3168 3160
subst 3141 19 31 3162 3169
gen 3170
gen 3171
gen 3172
mp 35 3139 3173
intro 3174
+ 17 13
+ 3117 17
= 1 3177
spec 1364 1 1365
spec 3152 5 3179
refl 26
law 3181
subst 3178 26 3176 3180 3182
= 3140 339
= 25 2934
spec 15 5 109
spec 3185 1 3186
refl 20
law 3188
subst 3184 8 13 3187 3189
subst 3141 3176 26 3183 3190
subst 3143 20 26 3191 3168
gen 3192
gen 3193
gen 3194
mp 30 3175 3195
intro 3196
+ 18 2791
+ 17 2792
= 3198 3199
imp 21 3200
all 3201
+ 8 0
+ 5 2799
= 3203 3204
ind 21
+ 18 0
= 3207 1
= 18 25
= 1 2805
refl 2799
law 3211
subst 3210 2799 1 2830 3212
refl 8
law 3214
subst 3209 1 2799 3213 3215
add0 8
law 3217
subst 3208 8 3204 3216 3218
mp 3205 3206 3219
+ 2744 6
= 3221 1
s 19
s 3142
= 3224 1
s 20
s 3140
= 3227 1
+ 17 9
+ 82 2840
= 3230 339
= 1 2836
refl 2792
law 3233
subst 3232 2792 9 2891 3234
refl 3229
law 3236
subst 3231 9 2792 3235 3237
= 1 3230
addS 17 8
law 3240
subst 3239 3229 3226 3241 3237
subst 3228 3229 3199 3238 3242
= 3224 2791
refl 3223
law 3245
subst 3244 19 20 109 3246
subst 3225 3226 3199 3243 3247
addS 18 1
law 3249
subst 3222 3223 3199 3248 3250
intro 3251
gen 3252
mp 3202 3220 3253
gen 3254
gen 3255
mp 24 3197 3256
intro 3257
+ 2791 5
= 2792 3259
imp 14 3260
all 3261
= 2799 2
ind 14
= 2805 1
+ 0 5
= 1 3266
refl 2
law 3268
subst 3267 2 1 3053 3269
subst 3265 1 2 3270 2830
mp 3263 3264 3271
= 2836 1
= 2840 1
s 13
+ 6 17
= 1 3276
spec 11 1 109
spec 10 5 3278
refl 3259
law 3280
subst 3277 3259 3275 3279 3281
= 2840 2791
refl 9
law 3284
subst 3283 8 13 109 3285
subst 3274 3275 3259 3282 3286
subst 3273 9 3259 3287 2891
intro 3288
gen 3289
mp 3262 3272 3290
gen 3291
mp 16 3258 3292
intro 3293
+ 6 2791
s 2792
= 3295 3296
imp 10 3297
all 3298
+ 2791 0
s 2799
= 3300 3301
ind 10
+ 6 0
= 3304 1
= 6 2791
refl 2791
law 3307
subst 3306 1 2799 3213 3308
add0 2791
law 3310
subst 3305 2791 3301 3309 3311
mp 3302 3303 3312
+ 2977 6
= 3314 1
s 7
+ 2977 5
s 3317
= 3318 1
s 9
s 2840
= 3321 2791
refl 3320
law 3323
subst 3322 9 2792 3235 3324
= 3318 2791
refl 3316
law 3327
subst 3326 7 9 109 3328
subst 3319 3320 3296 3325 3329
addS 6 1
law 3331
subst 3315 3316 3296 3330 3332
intro 3333
gen 3334
mp 3299 3313 3335
gen 3336
mp 12 3294 3337
intro 3338
+ 0 2791
= 3340 2791
imp 3 3341
all 3342
+ 0 0
= 3344 0
ind 3
add0 0
law 3347
mp 3345 3346 3348
+ 0 6
= 3350 1
s 2
s 3266
= 3353 2791
refl 3352
law 3355
subst 3354 2 1 109 3356
addS 0 1
law 3358
subst 3351 3352 2791 3357 3359
intro 3360
gen 3361
mp 3343 3349 3362
mp 4 3339 3363"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, ((((n2 + n0) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n1) + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((n2 + n0) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n1) + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, (((n2 + n0) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n1) + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, (((n2 + n0) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n3 + n1) + (n4 + ((n0 * n6) + (n1 * n7))))))))))))))) :=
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
