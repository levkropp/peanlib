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
+ 26 0
v n2
+ 28 1
+ 29 8
+ 27 30
+ 28 11
+ 26 12
+ 33 15
+ 32 34
= 31 35
imp 36 19
all 37
imp 38 19
imp 39 19
all 40
imp 41 19
imp 25 42
all 43
all 44
all 45
all 46
all 47
all 48
all 49
all 50"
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
+ 74 75
v n3
+ 98 83
v n10
* 100 1
+ 84 101
+ 99 102
+ 97 103
+ 98 73
+ 74 82
* 100 5
+ 107 78
+ 106 108
+ 105 109
= 104 110
imp 111 90
all 112
imp 113 90
imp 114 90
all 115
imp 116 90
+ 83 77
v n11
* 119 1
+ 107 120
+ 106 121
+ 118 122
+ 83 73
* 119 5
+ 125 101
+ 124 126
+ 97 127
= 123 128
imp 129 90
all 130
imp 131 90
imp 132 90
all 133
imp 134 90
* 77 17
+ 136 101
+ 99 137
+ 97 138
* 100 17
+ 140 78
+ 106 141
+ 105 142
= 139 143
imp 144 90
all 145
imp 146 90
spec 133 5 96
+ 17 74
+ 149 79
+ 105 150
+ 17 82
+ 99 86
+ 152 153
= 151 154
spec 145 1 96
* 81 45
* 88 0
+ 157 158
* 88 45
* 81 0
+ 160 161
= 159 162
+ 151 162
+ 154 162
= 164 165
+ 136 107
+ 99 167
+ 97 168
+ 169 1
+ 140 84
+ 106 171
+ 105 172
+ 173 1
= 170 174
= 169 173
imp 175 176
* 100 98
* 119 17
+ 178 179
+ 106 180
+ 118 181
+ 182 1
= 183 8
= 182 5
imp 184 185
all 186
spec 40 151 96
spec 187 154 188
spec 177 162 189
mp 166 190 96
intro 191
+ 82 171
+ 73 193
* 194 45
+ 83 167
+ 75 196
* 197 0
+ 195 198
+ 169 199
= 200 1
+ 154 159
+ 173 199
= 174 203
* 197 45
* 194 0
+ 205 206
= 1 207
refl 159
law 209
subst 208 159 162 96 210
refl 165
law 212
subst 204 162 159 211 213
* 1 75
* 1 77
* 5 75
* 5 77
+ 82 73
+ 83 219
+ 74 220
+ 98 221
+ 17 222
+ 218 223
+ 217 224
+ 216 225
+ 215 226
+ 173 207
= 1 228
= 228 1
+ 83 82
+ 98 231
+ 17 232
+ 218 233
+ 215 234
+ 74 73
+ 217 236
+ 216 237
+ 235 238
* 17 100
+ 74 219
+ 98 241
+ 240 242
+ 218 243
* 5 100
* 17 77
+ 83 75
+ 246 247
+ 245 248
+ 244 249
= 250 1
+ 234 238
+ 215 252
+ 243 249
+ 218 254
+ 218 1
= 255 256
= 254 1
+ 217 223
+ 216 259
+ 218 260
+ 73 75
+ 82 262
+ 83 263
+ 74 264
+ 98 265
+ 246 266
+ 245 267
+ 240 268
= 269 1
+ 218 259
+ 216 271
+ 240 267
+ 245 273
+ 245 1
= 274 275
+ 246 1
+ 240 277
+ 240 1
+ 246 279
= 278 280
* 98 119
+ 282 8
+ 282 1
+ 5 284
= 283 285
all 286
spec 34 218 96
spec 287 217 288
spec 281 223 289
refl 272
law 291
subst 276 271 225 290 292
+ 240 275
+ 245 279
= 294 295
spec 287 216 288
spec 296 259 297
subst 270 272 226 293 298
+ 233 238
+ 218 300
+ 242 249
+ 240 302
= 303 279
= 302 1
+ 217 222
+ 216 306
+ 17 307
+ 246 265
+ 245 309
+ 98 310
= 311 1
+ 17 306
+ 216 313
+ 98 309
+ 245 315
= 316 275
+ 98 277
+ 98 1
+ 246 319
= 318 320
+ 74 8
+ 74 1
+ 5 323
= 322 324
all 325
spec 34 17 96
spec 326 217 327
spec 321 222 328
refl 314
law 330
subst 317 313 259 329 331
+ 98 275
+ 245 319
= 333 334
spec 326 216 327
spec 335 306 336
subst 312 314 260 332 337
+ 232 238
+ 17 339
+ 241 249
+ 98 341
= 342 319
= 341 1
+ 217 221
+ 216 345
+ 98 346
+ 246 264
+ 245 348
+ 74 349
= 350 1
+ 98 345
+ 216 352
+ 74 348
+ 245 354
= 355 275
+ 74 277
+ 246 323
= 357 358
+ 83 8
+ 83 1
+ 5 361
= 360 362
all 363
spec 34 98 96
spec 364 217 365
spec 359 221 366
refl 353
law 368
subst 356 352 306 367 369
+ 74 275
+ 245 323
= 371 372
spec 364 216 365
spec 373 345 374
subst 351 353 307 370 375
+ 231 238
+ 98 377
+ 219 249
+ 74 379
= 380 323
= 379 1
+ 217 241
+ 216 383
+ 83 384
+ 83 262
+ 246 386
+ 245 387
+ 82 388
= 389 1
+ 83 383
+ 216 391
+ 82 387
+ 245 393
= 394 275
= 393 1
+ 83 241
+ 217 397
+ 82 386
+ 246 399
= 400 277
+ 82 361
+ 82 1
+ 83 403
= 402 404
+ 73 8
+ 73 1
+ 5 407
= 406 408
all 409
spec 34 83 96
spec 410 74 411
spec 405 219 412
refl 398
law 414
subst 401 397 221 413 415
+ 82 277
+ 246 403
= 417 418
spec 410 217 411
spec 419 241 420
subst 396 398 345 416 421
refl 392
law 423
subst 395 391 345 422 424
+ 82 275
+ 245 403
= 426 427
spec 410 216 411
spec 428 383 429
subst 390 392 346 425 430
+ 82 238
+ 83 432
+ 73 249
+ 82 434
= 435 403
= 434 1
+ 82 237
+ 216 438
+ 73 248
+ 245 440
= 441 275
= 440 1
+ 82 236
+ 217 444
+ 73 247
+ 246 446
= 447 277
+ 73 361
+ 83 407
= 449 450
+ 75 8
+ 75 1
+ 5 453
= 452 454
all 455
spec 34 82 96
spec 456 74 457
spec 451 73 458
refl 445
law 460
subst 448 444 241 459 461
+ 73 277
+ 246 407
= 463 464
spec 456 217 457
spec 465 236 466
subst 443 445 383 462 467
refl 439
law 469
subst 442 438 383 468 470
+ 73 275
+ 245 407
= 472 473
spec 456 216 457
spec 474 237 475
subst 437 439 384 471 476
refl 433
law 478
subst 436 432 384 477 479
+ 219 1
+ 82 407
= 481 482
+ 73 5
+ 484 1
= 485 406
all 486
spec 23 83 96
spec 487 82 488
spec 483 238 489
subst 382 433 385 480 490
subst 382 385 346 431 491
refl 378
law 493
subst 381 377 346 492 494
+ 241 1
+ 74 481
= 496 497
+ 83 5
+ 499 1
= 500 360
all 501
spec 23 98 96
spec 502 231 503
spec 498 238 504
subst 344 378 347 495 505
subst 344 347 307 376 506
refl 340
law 508
subst 343 339 307 507 509
+ 242 1
+ 98 496
= 511 512
+ 74 5
+ 514 1
= 515 322
all 516
spec 23 17 96
spec 517 232 518
spec 513 238 519
subst 305 340 308 510 520
subst 305 308 260 338 521
refl 301
law 523
subst 304 300 260 522 524
+ 243 1
+ 240 511
= 526 527
+ 282 5
+ 529 1
= 530 283
all 531
spec 23 218 96
spec 532 233 533
spec 528 238 534
subst 258 301 261 525 535
subst 258 261 226 299 536
refl 253
law 538
subst 257 252 226 537 539
+ 244 1
+ 218 526
= 541 542
+ 240 5
+ 544 1
+ 240 8
= 545 546
all 547
spec 23 215 96
spec 548 234 549
spec 543 238 550
subst 251 253 227 540 551
+ 235 159
+ 244 207
= 554 541
= 207 1
+ 238 0
add0 238
law 558
+ 238 158
+ 249 206
+ 249 1
= 561 562
= 206 1
+ 218 231
+ 215 565
* 566 0
mul0 566
law 568
* 1 0
= 206 570
= 194 1
+ 218 83
+ 215 573
+ 82 574
+ 240 82
+ 218 576
+ 73 577
= 578 1
+ 82 573
+ 215 580
+ 73 576
+ 218 582
= 583 256
= 582 1
+ 82 83
+ 218 586
+ 73 82
+ 240 588
= 589 279
+ 1 73
= 407 591
spec 15 82 96
spec 592 83 593
refl 587
law 595
subst 590 586 231 594 596
+ 73 279
+ 240 407
= 598 599
spec 456 218 457
spec 600 83 601
subst 585 587 565 597 602
refl 581
law 604
subst 584 580 565 603 605
+ 73 256
+ 218 407
= 607 608
spec 456 215 457
spec 609 573 610
subst 579 581 566 606 611
= 194 407
= 193 1
+ 215 218
+ 83 615
+ 218 240
+ 82 617
= 618 1
+ 83 218
+ 215 620
+ 82 240
+ 218 622
= 623 256
+ 1 82
= 403 625
spec 15 83 96
spec 626 218 627
refl 621
law 629
subst 624 620 573 628 630
+ 82 256
+ 218 403
= 632 633
spec 410 215 411
spec 634 218 635
subst 619 621 574 631 636
= 193 403
= 171 1
+ 218 215
+ 1 240
= 279 641
spec 15 218 96
spec 642 215 643
+ 218 85
+ 240 84
= 646 279
= 78 216
spec 57 75 96
spec 648 1 649
refl 645
law 651
subst 647 85 215 650 652
+ 1 84
= 171 654
* 1 100
= 101 656
spec 57 77 96
spec 657 5 658
refl 86
law 660
subst 655 84 218 659 661
subst 639 645 640 653 662
subst 639 640 615 644 663
refl 87
law 665
subst 638 86 615 664 666
subst 614 616 574 637 667
refl 88
law 669
subst 613 87 574 668 670
subst 572 575 566 612 671
refl 158
law 673
subst 571 88 566 672 674
subst 564 567 0 569 675
refl 560
law 677
subst 563 158 0 676 678
+ 1 206
= 207 680
= 205 1
* 238 45
* 249 45
= 684 1
* 216 45
* 237 45
+ 686 687
* 245 45
* 248 45
+ 689 690
= 691 1
+ 216 687
+ 245 690
= 694 275
= 690 1
* 217 45
* 236 45
+ 697 698
* 246 45
* 247 45
+ 700 701
= 702 1
+ 217 698
+ 246 701
= 705 277
= 701 1
* 74 45
* 73 45
+ 708 709
* 83 45
* 75 45
+ 711 712
= 713 1
+ 74 709
+ 83 712
= 716 361
spec 47 73 96
refl 715
law 719
subst 717 709 73 718 720
+ 1 712
= 713 722
spec 47 74 96
refl 710
law 725
subst 723 708 74 724 726
subst 714 715 236 721 727
* 247 1
* 83 1
+ 730 85
= 729 731
+ 82 5
* 733 1
* 82 1
+ 735 50
= 734 736
all 737
spec 71 74 96
spec 738 73 739
spec 732 45 740
subst 707 710 236 728 741
refl 704
law 743
subst 706 698 236 742 744
+ 1 701
= 702 746
spec 47 217 96
refl 699
law 749
subst 747 697 217 748 750
subst 703 704 237 745 751
* 248 1
* 246 1
+ 754 729
= 753 755
* 98 100
+ 757 5
* 758 1
* 757 1
+ 760 50
= 759 761
all 762
spec 71 217 96
spec 763 236 764
spec 756 45 765
subst 696 699 237 752 766
refl 693
law 768
subst 695 687 237 767 769
+ 1 690
= 691 771
spec 47 216 96
refl 688
law 774
subst 772 686 216 773 775
subst 692 693 238 770 776
* 249 1
* 245 1
+ 779 753
= 778 780
* 17 119
+ 782 5
* 783 1
* 782 1
+ 785 50
= 784 786
all 787
spec 71 216 96
spec 788 237 789
spec 781 45 790
subst 685 688 238 777 791
= 205 46
= 197 1
+ 217 74
+ 216 795
+ 73 796
+ 246 83
+ 245 798
+ 75 799
= 800 1
+ 73 795
+ 216 802
+ 75 798
+ 245 804
= 805 275
= 804 1
+ 73 74
+ 217 808
+ 75 83
+ 246 810
= 811 277
+ 1 75
= 453 813
spec 15 73 96
spec 814 74 815
refl 809
law 817
subst 812 808 236 816 818
+ 75 277
+ 246 453
= 820 821
+ 77 8
+ 77 1
+ 5 824
= 823 825
all 826
spec 34 73 96
spec 827 217 828
spec 822 74 829
subst 807 809 237 819 830
refl 803
law 832
subst 806 802 237 831 833
+ 75 275
+ 245 453
= 835 836
spec 827 216 828
spec 837 795 838
subst 801 803 238 834 839
= 197 453
= 196 1
+ 216 217
+ 74 843
+ 245 246
+ 83 845
= 846 1
+ 74 217
+ 216 848
+ 83 246
+ 245 850
= 851 275
+ 1 83
= 361 853
spec 15 74 96
spec 854 217 855
refl 849
law 857
subst 852 848 795 856 858
+ 83 275
+ 245 361
= 860 861
+ 82 8
+ 5 403
= 863 864
all 865
spec 34 74 96
spec 866 216 867
spec 862 217 868
subst 847 849 796 859 869
= 196 361
= 167 1
+ 217 216
+ 1 246
= 277 874
spec 15 217 96
spec 875 216 876
+ 217 78
+ 246 107
= 879 277
spec 657 1 658
refl 878
law 882
subst 880 78 216 881 883
+ 1 107
= 167 885
spec 648 5 649
refl 79
law 888
subst 886 76 217 887 889
subst 872 878 873 884 890
subst 872 873 843 877 891
refl 80
law 893
subst 871 79 843 892 894
subst 842 844 796 870 895
refl 81
law 897
subst 841 80 796 896 898
subst 794 797 238 840 899
refl 157
law 901
subst 793 81 238 900 902
subst 682 683 238 792 903
subst 681 157 238 904 210
subst 556 560 557 679 905
subst 556 557 238 559 906
refl 553
law 908
subst 555 159 238 907 909
+ 1 207
= 228 911
= 173 1
+ 218 99
+ 215 914
+ 152 915
+ 240 106
+ 218 917
+ 105 918
= 919 1
+ 218 232
+ 215 921
+ 17 922
+ 240 241
+ 218 924
+ 98 925
= 926 1
+ 17 921
+ 215 928
+ 98 924
+ 218 930
= 931 256
+ 98 279
+ 240 319
= 933 934
spec 326 218 327
spec 935 232 936
refl 929
law 938
subst 932 928 234 937 939
+ 98 256
+ 218 319
= 941 942
spec 326 215 327
spec 943 921 944
subst 927 929 235 940 945
+ 82 915
+ 17 947
+ 73 918
+ 98 949
= 950 319
= 949 1
+ 82 914
+ 215 953
+ 73 917
+ 218 955
= 956 256
= 955 1
+ 82 99
+ 218 959
+ 73 106
+ 240 961
= 962 279
= 961 1
+ 98 586
+ 74 588
= 966 323
refl 965
law 968
subst 967 586 231 594 969
+ 73 323
+ 74 407
= 971 972
spec 456 98 457
spec 973 83 974
subst 964 965 232 970 975
refl 960
law 977
subst 963 959 232 976 978
spec 600 99 601
subst 958 960 921 979 980
refl 954
law 982
subst 957 953 921 981 983
spec 609 914 610
subst 952 954 922 984 985
refl 948
law 987
subst 951 947 922 986 988
+ 105 1
+ 98 407
= 990 991
spec 517 82 518
spec 992 915 993
subst 920 948 923 989 994
subst 920 923 235 946 995
= 173 990
= 172 1
+ 99 615
+ 106 617
= 1000 1
+ 98 574
+ 74 577
= 1003 1
+ 98 573
+ 215 1005
+ 74 576
+ 218 1007
= 1008 256
+ 74 279
+ 240 323
= 1010 1011
spec 364 218 365
spec 1012 83 1013
refl 1006
law 1015
subst 1009 1005 914 1014 1016
+ 74 256
+ 218 323
= 1018 1019
spec 364 215 365
spec 1020 573 1021
subst 1004 1006 915 1017 1022
+ 98 616
+ 74 618
= 1025 323
refl 1024
law 1027
subst 1026 616 574 637 1028
+ 106 1
+ 74 403
= 1030 1031
spec 502 83 503
spec 1032 615 1033
subst 1001 1024 1002 1029 1034
subst 1001 1002 915 1023 1035
= 172 1030
refl 153
law 1038
subst 1037 86 615 664 1039
subst 998 999 915 1036 1040
refl 154
law 1042
subst 997 153 915 1041 1043
subst 913 916 235 996 1044
refl 202
law 1046
subst 912 154 235 1045 1047
subst 230 553 239 910 1048
subst 230 239 227 552 1049
subst 229 202 227 1050 1047
+ 98 236
+ 17 1052
+ 217 1053
+ 216 1054
+ 1055 566
+ 74 247
+ 98 1057
+ 246 1058
+ 245 1059
+ 240 219
+ 218 1061
+ 1060 1062
= 1063 1
+ 215 225
+ 216 1065
+ 245 256
+ 218 275
= 1067 1068
+ 782 8
+ 782 1
+ 5 1071
= 1070 1072
all 1073
spec 34 216 96
spec 1074 215 1075
spec 1069 225 1076
+ 1054 566
+ 216 1078
+ 1059 1062
+ 245 1080
= 1081 275
= 1080 1
+ 215 224
+ 217 1084
+ 246 256
+ 218 277
= 1086 1087
+ 757 8
+ 757 1
+ 5 1090
= 1089 1091
all 1092
spec 34 217 96
spec 1093 215 1094
spec 1088 224 1095
+ 1053 566
+ 217 1097
+ 1058 1062
+ 246 1099
= 1100 277
= 1099 1
+ 218 222
+ 215 1103
+ 17 1104
+ 240 265
+ 218 1106
+ 98 1107
= 1108 1
+ 17 1103
+ 215 1110
+ 98 1106
+ 218 1112
= 1113 256
spec 935 222 936
refl 1111
law 1116
subst 1114 1110 224 1115 1117
spec 943 1103 944
subst 1109 1111 1084 1118 1119
+ 1052 566
+ 17 1121
+ 1057 1062
+ 98 1123
= 1124 319
= 1123 1
+ 218 221
+ 215 1127
+ 98 1128
+ 240 264
+ 218 1130
+ 74 1131
= 1132 1
+ 98 1127
+ 215 1134
+ 74 1130
+ 218 1136
= 1137 256
spec 1012 221 1013
refl 1135
law 1140
subst 1138 1134 1103 1139 1141
spec 1020 1127 1021
subst 1133 1135 1104 1142 1143
+ 236 566
+ 98 1145
+ 247 1062
+ 74 1147
= 1148 323
= 1147 1
+ 218 220
+ 215 1151
+ 74 1152
+ 240 263
+ 218 1154
+ 83 1155
= 1156 1
+ 74 1151
+ 215 1158
+ 83 1154
+ 218 1160
= 1161 256
+ 83 279
+ 240 361
= 1163 1164
spec 866 218 867
spec 1165 220 1166
refl 1159
law 1168
subst 1162 1158 1127 1167 1169
+ 83 256
+ 218 361
= 1171 1172
spec 866 215 867
spec 1173 1151 1174
subst 1157 1159 1128 1170 1175
+ 73 566
+ 74 1177
+ 75 1062
+ 83 1179
= 1180 361
= 1179 1
+ 73 565
+ 215 1183
+ 75 1061
+ 218 1185
= 1186 256
= 1185 1
+ 73 231
+ 218 1189
+ 75 219
+ 240 1191
= 1192 279
= 1191 1
+ 83 588
+ 75 73
+ 82 1196
= 1197 403
spec 814 82 815
refl 1195
law 1200
subst 1198 588 219 1199 1201
+ 75 403
+ 82 453
= 1203 1204
spec 827 83 828
spec 1205 82 1206
subst 1194 1195 220 1202 1207
refl 1190
law 1209
subst 1193 1189 220 1208 1210
+ 75 279
+ 240 453
= 1212 1213
spec 827 218 828
spec 1214 231 1215
subst 1188 1190 1151 1211 1216
refl 1184
law 1218
subst 1187 1183 1151 1217 1219
+ 75 256
+ 218 453
= 1221 1222
spec 827 215 828
spec 1223 565 1224
subst 1182 1184 1152 1220 1225
refl 1178
law 1227
subst 1181 1177 1152 1226 1228
+ 247 1
+ 83 453
= 1230 1231
+ 733 1
= 1233 863
all 1234
spec 23 74 96
spec 1235 73 1236
spec 1232 566 1237
subst 1150 1178 1153 1229 1238
subst 1150 1153 1128 1176 1239
refl 1146
law 1241
subst 1149 1145 1128 1240 1242
+ 1057 1
+ 74 1230
= 1244 1245
spec 502 236 503
spec 1246 566 1247
subst 1126 1146 1129 1243 1248
subst 1126 1129 1104 1144 1249
refl 1122
law 1251
subst 1125 1121 1104 1250 1252
+ 1058 1
+ 98 1244
= 1254 1255
spec 517 1052 518
spec 1256 566 1257
subst 1102 1122 1105 1253 1258
subst 1102 1105 1084 1120 1259
refl 1098
law 1261
subst 1101 1097 1084 1260 1262
+ 1059 1
+ 246 1254
= 1264 1265
+ 758 1
= 1267 1089
all 1268
spec 23 217 96
spec 1269 1053 1270
spec 1266 566 1271
subst 1083 1098 1085 1263 1272
subst 1083 1085 1065 1096 1273
refl 1079
law 1275
subst 1082 1078 1065 1274 1276
+ 1060 1
+ 245 1264
= 1278 1279
+ 783 1
= 1281 1070
all 1282
spec 23 216 96
spec 1283 1054 1284
spec 1280 566 1285
subst 1064 1079 1066 1277 1286
subst 1064 1066 227 1077 1287
+ 1055 162
+ 1060 199
= 1290 1278
= 199 1
+ 566 0
add0 566
law 1294
+ 566 161
+ 1062 198
+ 1062 1
= 1297 1298
= 198 1
* 238 0
mul0 238
law 1302
= 198 570
refl 161
law 1305
subst 1304 81 238 900 1306
subst 1300 1301 0 1303 1307
refl 1296
law 1309
subst 1299 161 0 1308 1310
+ 1 198
= 199 1312
= 195 1
* 566 45
* 1062 45
= 1316 1
* 215 45
* 565 45
+ 1318 1319
* 218 45
* 1061 45
+ 1321 1322
= 1323 1
+ 215 1319
+ 218 1322
= 1326 256
= 1322 1
* 231 45
+ 1321 1329
* 240 45
* 219 45
+ 1331 1332
= 1333 1
+ 218 1329
+ 240 1332
= 1336 279
= 1332 1
* 82 45
+ 711 1339
+ 1339 709
= 1341 1
+ 83 1339
+ 82 709
= 1344 403
spec 47 82 96
refl 1343
law 1347
subst 1345 1339 82 1346 1348
+ 1 709
= 1341 1350
spec 47 83 96
refl 1340
law 1353
subst 1351 711 83 1352 1354
subst 1342 1343 231 1349 1355
* 219 1
* 73 1
+ 735 1358
= 1357 1359
* 484 1
+ 1358 50
= 1361 1362
all 1363
spec 71 83 96
spec 1364 82 1365
spec 1360 45 1366
subst 1338 1340 231 1356 1367
refl 1335
law 1369
subst 1337 1329 231 1368 1370
+ 1 1332
= 1333 1372
spec 47 218 96
refl 1330
law 1375
subst 1373 1321 218 1374 1376
subst 1334 1335 565 1371 1377
* 1061 1
* 240 1
+ 1380 1357
= 1379 1381
* 529 1
* 282 1
+ 1384 50
= 1383 1385
all 1386
spec 71 218 96
spec 1387 231 1388
spec 1382 45 1389
subst 1328 1330 565 1378 1390
refl 1325
law 1392
subst 1327 1319 565 1391 1393
+ 1 1322
= 1323 1395
spec 47 215 96
refl 1320
law 1398
subst 1396 1318 215 1397 1399
subst 1324 1325 566 1394 1400
* 1062 1
* 218 1
+ 1403 1379
= 1402 1404
* 544 1
+ 1380 50
= 1406 1407
all 1408
spec 71 215 96
spec 1409 565 1410
spec 1405 45 1411
subst 1317 1320 566 1401 1412
= 195 46
refl 160
law 1415
subst 1414 88 566 672 1416
subst 1314 1315 566 1413 1417
refl 162
law 1419
subst 1313 160 566 1418 1420
subst 1292 1296 1293 1311 1421
subst 1292 1293 566 1295 1422
refl 1289
law 1424
subst 1291 162 566 1423 1425
+ 1 199
= 200 1427
= 169 1
+ 217 149
+ 216 1430
+ 105 1431
+ 246 99
+ 245 1433
+ 97 1434
= 1435 1
+ 17 236
+ 217 1437
+ 216 1438
+ 98 1439
+ 98 247
+ 246 1441
+ 245 1442
+ 74 1443
= 1444 1
+ 98 1438
+ 216 1446
+ 74 1442
+ 245 1448
= 1449 275
= 1448 1
+ 98 1437
+ 217 1452
+ 74 1441
+ 246 1454
= 1455 277
+ 74 319
+ 98 323
= 1457 1458
spec 364 17 365
spec 1459 236 1460
refl 1453
law 1462
subst 1456 1452 1053 1461 1463
spec 359 1437 366
subst 1451 1453 1054 1464 1465
refl 1447
law 1467
subst 1450 1446 1054 1466 1468
spec 373 1438 374
subst 1445 1447 1055 1469 1470
+ 73 1431
+ 98 1472
+ 75 1434
+ 74 1474
= 1475 323
= 1474 1
+ 73 1430
+ 216 1478
+ 75 1433
+ 245 1480
= 1481 275
= 1480 1
+ 73 149
+ 217 1484
+ 75 99
+ 246 1486
= 1487 277
= 1486 1
+ 17 808
+ 98 810
= 1491 319
refl 1490
law 1493
subst 1492 808 236 816 1494
+ 75 319
+ 98 453
= 1496 1497
spec 827 17 828
spec 1498 74 1499
subst 1489 1490 1437 1495 1500
refl 1485
law 1502
subst 1488 1484 1437 1501 1503
spec 822 149 829
subst 1483 1485 1438 1504 1505
refl 1479
law 1507
subst 1482 1478 1438 1506 1508
spec 837 1430 838
subst 1477 1479 1439 1509 1510
refl 1473
law 1512
subst 1476 1472 1439 1511 1513
+ 97 1
+ 74 453
= 1515 1516
spec 502 73 503
spec 1517 1431 1518
subst 1436 1473 1440 1514 1519
subst 1436 1440 1055 1471 1520
= 169 1515
= 168 1
+ 149 843
+ 99 845
= 1525 1
+ 17 796
+ 98 799
= 1528 1
+ 17 795
+ 216 1530
+ 98 798
+ 245 1532
= 1533 275
spec 321 74 328
refl 1531
law 1536
subst 1534 1530 1430 1535 1537
spec 335 795 336
subst 1529 1531 1431 1538 1539
+ 17 844
+ 98 846
= 1542 319
refl 1541
law 1544
subst 1543 844 796 870 1545
+ 99 1
+ 98 361
= 1547 1548
spec 517 74 518
spec 1549 843 1550
subst 1526 1541 1527 1546 1551
subst 1526 1527 1431 1540 1552
= 168 1547
refl 150
law 1555
subst 1554 79 843 892 1556
subst 1523 1524 1431 1553 1557
refl 151
law 1559
subst 1522 150 1431 1558 1560
subst 1429 1432 1055 1521 1561
refl 164
law 1563
subst 1428 151 1055 1562 1564
subst 201 1289 1056 1426 1565
subst 201 1056 227 1288 1566
subst 201 227 202 1051 1567
subst 201 202 165 214 1568
mp 166 192 1569
intro 1570
+ 46 206
+ 195 570
= 1572 1573
= 1 197
subst 1575 81 88 96 898
+ 160 158
refl 1577
law 1578
subst 1574 88 81 1576 1579
mp 163 1571 1580
mp 155 156 1581
intro 1582
mp 147 148 1583
intro 1584
mp 135 96 1585
intro 1586
gen 1587
mp 92 96 1588
intro 1589
dne 1590
mp 117 96 1591
intro 1592
gen 1593
mp 95 96 1594
intro 1595
dne 1596
intro 1597
gen 1598
gen 1599
gen 1600
gen 1601
gen 1602
gen 1603
gen 1604
gen 1605
intro 1606
+ 98 17
* 1608 5
= 1609 1
* 1 18
* 5 1608
= 1612 1
* 1 17
+ 1614 55
* 5 98
* 5 17
+ 1616 1617
= 1618 1
+ 61 55
* 98 5
+ 1621 1617
+ 1621 1
= 1622 1623
spec 57 1 96
spec 56 5 1625
refl 1620
law 1627
subst 1624 55 50 1626 1628
+ 1 1617
= 1618 1630
spec 56 17 1625
refl 1615
law 1633
subst 1631 1614 61 1632 1634
subst 1619 1620 68 1629 1635
* 5 319
+ 1616 50
= 1637 1638
spec 65 1 96
spec 64 17 1640
spec 1639 5 1641
subst 1613 1615 68 1636 1642
* 1608 1
* 1 1608
= 1644 1645
spec 57 18 96
spec 1646 1 1647
subst 1610 1611 68 1643 1648
gen 1649
gen 1650
gen 1651
mp 72 1607 1652
intro 1653
s 1
+ 5 1655
* 17 1656
* 17 1655
+ 60 1658
= 1657 1659
imp 63 1660
all 1661
+ 1 0
* 5 1663
* 5 0
+ 50 1665
= 1664 1666
ind 63
+ 5 0
* 17 1669
= 1670 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 1674 1675
* 17 0
= 1 1677
mul0 5
law 1679
refl 1665
law 1681
subst 1678 1665 0 1680 1682
refl 1673
law 1684
subst 1676 0 1665 1683 1685
= 1 1674
add0 50
law 1688
subst 1687 1673 50 1689 1685
subst 1672 1673 1666 1686 1690
= 1670 61
add0 1
law 1693
refl 1664
law 1695
subst 1692 1663 1 1694 1696
subst 1671 50 1666 1691 1697
mp 1667 1668 1698
+ 17 6
* 98 1700
= 1701 1
* 17 9
s 18
* 98 1704
= 1705 1
+ 59 17
* 98 18
+ 1708 98
= 1709 1
+ 62 17
* 98 17
+ 1712 1621
+ 1713 98
= 1714 1
+ 61 17
+ 60 1716
+ 1621 98
+ 1712 1718
+ 1712 1
= 1719 1720
* 98 6
= 1 1722
mulS 17 1
law 1724
refl 1658
law 1726
subst 1723 1658 1716 1725 1727
refl 1717
law 1729
subst 1721 1716 1658 1728 1730
+ 1713 1
+ 1712 1623
= 1732 1733
* 74 98
+ 1735 5
+ 1736 1
+ 1735 8
= 1737 1738
all 1739
spec 23 60 96
spec 1740 61 1741
spec 1734 17 1742
subst 1715 1717 1659 1731 1743
+ 1 98
= 1709 1745
refl 1707
law 1747
subst 1746 59 62 96 1748
subst 1710 1711 1659 1744 1749
mulS 17 8
law 1751
subst 1706 1707 1659 1750 1752
* 98 1
= 1701 1754
addS 5 1
law 1756
refl 1657
law 1758
subst 1755 1656 9 1757 1759
subst 1702 1703 1659 1753 1760
intro 1761
gen 1762
mp 1662 1699 1763
gen 1764
gen 1765
mp 66 1654 1766
intro 1767
* 5 1655
* 1655 5
= 1769 1770
imp 56 1771
all 1772
= 570 42
ind 56
= 1665 1
* 0 5
= 1 1777
spec 43 1 96
refl 42
law 1780
subst 1778 42 0 1779 1781
mul0 1
law 1783
subst 1776 0 42 1782 1784
mp 1774 1775 1785
* 17 6
= 1787 1
+ 50 5
+ 60 17
= 1790 1
+ 55 5
* 6 17
= 1 1793
spec 53 1 96
spec 52 5 1795
refl 1770
law 1797
subst 1794 1770 1792 1796 1798
+ 1 17
= 1790 1800
refl 1789
law 1802
subst 1801 50 55 96 1803
subst 1791 1792 1770 1799 1804
mulS 5 1
law 1806
subst 1788 1789 1770 1805 1807
intro 1808
gen 1809
mp 1773 1786 1810
gen 1811
mp 58 1768 1812
intro 1813
* 6 1655
+ 1769 1655
= 1815 1816
imp 52 1817
all 1818
* 1655 0
+ 570 0
= 1820 1821
ind 52
* 6 0
= 1824 1
= 0 1
+ 1665 0
= 1 1827
add0 570
law 1829
refl 1821
law 1831
subst 1828 1821 570 1830 1832
= 1 1665
refl 570
law 1835
subst 1834 570 0 1784 1836
subst 1826 570 1821 1833 1837
mul0 1655
law 1839
subst 1825 0 1821 1838 1840
mp 1822 1823 1841
s 17
* 1843 6
= 1844 1
+ 49 6
* 1843 5
+ 1847 1843
= 1848 1
+ 51 6
+ 60 5
+ 1851 1843
= 1852 1
+ 51 5
s 1854
+ 1851 17
s 1856
= 1857 1
+ 1789 1
s 1859
+ 1790 5
s 1861
= 1862 1
+ 1789 1655
+ 1790 6
+ 1 6
= 1865 1866
= 1 1787
refl 1769
law 1869
subst 1868 1769 1789 1807 1870
refl 1864
law 1872
subst 1867 1789 1769 1871 1873
= 1 1865
addS 1789 1
law 1876
subst 1875 1864 1860 1877 1873
subst 1863 1864 1816 1874 1878
= 1857 1655
+ 1851 1
+ 1675 5
= 1881 1882
+ 1712 5
+ 1884 1
+ 1720 5
= 1885 1886
all 1887
spec 29 50 96
spec 1888 1 1889
spec 1883 5 1890
refl 1855
law 1892
subst 1880 1854 1859 1891 1893
subst 1858 1860 1816 1879 1894
addS 51 5
law 1896
subst 1853 1855 1816 1895 1897
+ 1 1843
= 1848 1899
refl 1846
law 1901
subst 1900 49 51 96 1902
subst 1849 1850 1816 1898 1903
mulS 6 1
law 1905
subst 1845 1846 1816 1904 1906
intro 1907
gen 1908
mp 1819 1842 1909
gen 1910
mp 54 1814 1911
intro 1912
* 5 45
= 1914 1
+ 570 1
+ 1665 5
= 1917 1
spec 3 1 96
= 1917 13
refl 1916
law 1921
subst 1920 570 0 1784 1922
subst 1918 2 1 1919 1923
mulS 1 0
law 1925
subst 1915 1916 1 1924 1926
gen 1927
mp 48 1913 1928
intro 1929
* 0 1655
= 1931 0
imp 43 1932
all 1933
* 0 0
= 1935 0
ind 43
mul0 0
law 1938
mp 1936 1937 1939
* 0 6
= 1941 1
+ 42 0
+ 1777 0
= 1944 1
add0 42
law 1946
subst 1945 42 0 96 1947
mulS 0 1
law 1949
subst 1942 1943 0 1948 1950
intro 1951
gen 1952
mp 1934 1940 1953
mp 44 1930 1954
intro 1955
+ 17 1655
= 1957 1656
imp 1958 37
imp 38 1959
all 1960
= 1669 1663
= 5 1
imp 1962 1963
ind 38
= 17 1
+ 17 0
= 1967 1
subst 1968 1663 1 1694 96
= 1 1967
add0 5
law 1971
refl 1669
law 1973
subst 1970 1669 5 1972 1974
subst 1966 1669 1 1969 1975
intro 1976
mp 1964 1965 1977
s 25
= 1979 9
inj 25 8
law 1981
+ 98 5
s 1983
= 1984 1
+ 98 6
= 1986 1
subst 1987 1656 9 1757 96
= 1 1986
addS 17 1
law 1990
refl 1957
law 1992
subst 1989 1957 1979 1991 1993
subst 1985 1957 9 1988 1994
mp 1980 1982 1995
mp 36 96 1996
intro 1997
intro 1998
gen 1999
mp 1961 1978 2000
gen 2001
gen 2002
mp 41 1956 2003
intro 2004
+ 98 18
= 2006 1
+ 1608 5
= 2008 1
+ 5 17
+ 2010 1
+ 17 98
+ 2012 1
+ 17 319
= 2013 2014
+ 1983 1
+ 98 8
= 2016 2017
all 2018
spec 23 5 96
spec 2019 17 2020
spec 2015 1 2021
= 2008 13
= 319 1745
spec 15 17 96
spec 2024 5 2025
refl 19
law 2027
subst 2023 18 2010 2026 2028
subst 2009 2011 31 2022 2029
= 1 2008
+ 1608 1
+ 98 25
= 2032 2033
spec 517 5 518
spec 2034 1 2035
subst 2031 19 20 2036 2028
subst 2007 19 31 2030 2037
gen 2038
gen 2039
gen 2040
mp 35 2005 2041
intro 2042
+ 17 13
+ 1983 17
= 1 2045
spec 517 1 518
spec 2018 5 2047
refl 26
law 2049
subst 2046 26 2044 2048 2050
= 2006 319
= 25 1800
spec 15 5 96
spec 2053 1 2054
refl 20
law 2056
subst 2052 8 13 2055 2057
subst 2007 2044 26 2051 2058
subst 2009 20 26 2059 2036
gen 2060
gen 2061
gen 2062
mp 30 2043 2063
intro 2064
+ 18 1655
+ 17 1656
= 2066 2067
imp 21 2068
all 2069
+ 8 0
+ 5 1663
= 2071 2072
ind 21
+ 18 0
= 2075 1
= 18 25
= 1 1669
refl 1663
law 2079
subst 2078 1663 1 1694 2080
refl 8
law 2082
subst 2077 1 1663 2081 2083
add0 8
law 2085
subst 2076 8 2072 2084 2086
mp 2073 2074 2087
+ 1608 6
= 2089 1
s 19
s 2008
= 2092 1
s 20
s 2006
= 2095 1
+ 17 9
+ 98 1704
= 2098 319
= 1 1700
refl 1656
law 2101
subst 2100 1656 9 1757 2102
refl 2097
law 2104
subst 2099 9 1656 2103 2105
= 1 2098
addS 17 8
law 2108
subst 2107 2097 2094 2109 2105
subst 2096 2097 2067 2106 2110
= 2092 1655
refl 2091
law 2113
subst 2112 19 20 96 2114
subst 2093 2094 2067 2111 2115
addS 18 1
law 2117
subst 2090 2091 2067 2116 2118
intro 2119
gen 2120
mp 2070 2088 2121
gen 2122
gen 2123
mp 24 2065 2124
intro 2125
+ 1655 5
= 1656 2127
imp 14 2128
all 2129
= 1663 2
ind 14
= 1669 1
+ 0 5
= 1 2134
refl 2
law 2136
subst 2135 2 1 1919 2137
subst 2133 1 2 2138 1694
mp 2131 2132 2139
= 1700 1
= 1704 1
s 13
+ 6 17
= 1 2144
spec 11 1 96
spec 10 5 2146
refl 2127
law 2148
subst 2145 2127 2143 2147 2149
= 1704 1655
refl 9
law 2152
subst 2151 8 13 96 2153
subst 2142 2143 2127 2150 2154
subst 2141 9 2127 2155 1757
intro 2156
gen 2157
mp 2130 2140 2158
gen 2159
mp 16 2126 2160
intro 2161
+ 6 1655
s 1656
= 2163 2164
imp 10 2165
all 2166
+ 1655 0
s 1663
= 2168 2169
ind 10
+ 6 0
= 2172 1
= 6 1655
refl 1655
law 2175
subst 2174 1 1663 2081 2176
add0 1655
law 2178
subst 2173 1655 2169 2177 2179
mp 2170 2171 2180
+ 1843 6
= 2182 1
s 7
+ 1843 5
s 2185
= 2186 1
s 9
s 1704
= 2189 1655
refl 2188
law 2191
subst 2190 9 1656 2103 2192
= 2186 1655
refl 2184
law 2195
subst 2194 7 9 96 2196
subst 2187 2188 2164 2193 2197
addS 6 1
law 2199
subst 2183 2184 2164 2198 2200
intro 2201
gen 2202
mp 2167 2181 2203
gen 2204
mp 12 2162 2205
intro 2206
+ 0 1655
= 2208 1655
imp 3 2209
all 2210
+ 0 0
= 2212 0
ind 3
add0 0
law 2215
mp 2213 2214 2216
+ 0 6
= 2218 1
s 2
s 2134
= 2221 1655
refl 2220
law 2223
subst 2222 2 1 96 2224
addS 0 1
law 2226
subst 2219 2220 1655 2225 2227
intro 2228
gen 2229
mp 2211 2217 2230
mp 4 2207 2231"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((n6 + n2) + ((n7 + n5) + ((n1 * n8) + (n0 * n9)))) = ((n7 + n3) + ((n6 + n4) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((n6 + n2) + ((n7 + n5) + ((n1 * n8) + (n0 * n9)))) = ((n7 + n3) + ((n6 + n4) + ((n0 * n8) + (n1 * n9)))))))))))))))) :=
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
