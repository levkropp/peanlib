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
  peanis_table% "v n4
v n3
v n6
v n1
* 2 3
v n7
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n5
v n2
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
+ 12 8
+ 11 26
+ 1 15
+ 0 28
= 27 29
imp 30 19
all 31
imp 32 19
imp 33 19
all 34
imp 35 19
imp 25 36
imp 36 25
imp 38 19
imp 37 39
imp 40 19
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
+ 82 78
+ 81 96
+ 17 85
+ 73 98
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
spec 139 1 109
+ 84 83
+ 17 143
+ 73 144
+ 77 75
+ 82 146
+ 81 147
= 145 148
spec 120 5 109
* 97 0
* 99 45
+ 151 152
* 99 0
* 97 45
+ 154 155
= 153 156
+ 145 156
+ 148 156
= 158 159
* 110 17
+ 83 161
+ 82 162
+ 74 163
+ 164 1
* 76 17
+ 115 166
+ 81 167
+ 73 168
+ 169 1
= 165 170
= 164 169
imp 171 172
* 126 82
+ 161 174
+ 81 175
+ 76 176
+ 177 1
= 178 8
= 177 5
imp 179 180
all 181
spec 40 145 109
spec 182 148 183
spec 173 156 184
mp 160 185 109
intro 186
+ 161 83
+ 82 188
+ 74 189
* 190 0
+ 166 115
+ 81 192
+ 73 193
* 194 45
+ 191 195
+ 164 196
= 197 1
+ 148 153
+ 169 196
= 170 200
* 194 0
* 190 45
+ 202 203
= 1 204
refl 153
law 206
subst 205 153 156 109 207
refl 159
law 209
subst 201 156 153 208 210
* 1 74
* 1 76
* 5 74
* 5 76
+ 81 73
+ 82 216
+ 17 217
+ 215 218
+ 214 219
+ 213 220
+ 212 221
+ 169 204
= 1 223
= 223 1
+ 82 81
+ 214 226
+ 213 227
+ 17 73
+ 215 229
+ 212 230
+ 228 231
* 5 110
* 17 76
+ 234 216
+ 233 235
* 17 110
+ 82 74
+ 237 238
+ 215 239
+ 236 240
= 241 1
+ 212 220
+ 213 243
+ 215 1
+ 233 245
+ 233 1
+ 215 247
= 246 248
* 17 126
+ 250 8
+ 250 1
+ 5 252
= 251 253
all 254
spec 34 213 109
spec 255 212 256
spec 249 220 257
+ 227 231
+ 213 259
+ 235 240
+ 233 261
= 262 247
= 261 1
+ 212 219
+ 214 265
+ 234 245
+ 234 1
+ 215 268
= 267 269
* 82 110
+ 271 8
+ 271 1
+ 5 273
= 272 274
all 275
spec 34 214 109
spec 276 212 277
spec 270 219 278
+ 226 231
+ 214 280
+ 216 240
+ 234 282
= 283 268
= 282 1
+ 17 216
+ 215 286
+ 212 287
+ 82 288
+ 73 74
+ 82 290
+ 237 291
+ 215 292
+ 81 293
= 294 1
+ 82 287
+ 212 296
+ 81 292
+ 215 298
= 299 245
= 298 1
+ 82 286
+ 215 302
+ 81 291
+ 237 304
+ 237 1
= 305 306
+ 82 1
+ 81 308
+ 81 1
+ 82 310
= 309 311
+ 73 8
+ 73 1
+ 5 314
= 313 315
all 316
spec 34 82 109
spec 317 17 318
spec 312 216 319
refl 303
law 321
subst 307 302 218 320 322
+ 81 306
+ 237 310
= 324 325
spec 317 215 318
spec 326 286 327
subst 301 303 219 323 328
refl 297
law 330
subst 300 296 219 329 331
+ 81 245
+ 215 310
= 333 334
spec 317 212 318
spec 335 287 336
subst 295 297 265 332 337
+ 81 231
+ 82 339
+ 73 240
+ 81 341
= 342 310
= 341 1
+ 81 230
+ 212 345
+ 73 239
+ 215 347
= 348 245
= 347 1
+ 81 229
+ 215 351
+ 73 238
+ 237 353
= 354 306
+ 73 308
+ 82 314
= 356 357
+ 74 8
+ 74 1
+ 5 360
= 359 361
all 362
spec 34 81 109
spec 363 17 364
spec 358 73 365
refl 352
law 367
subst 355 351 286 366 368
+ 73 306
+ 237 314
= 370 371
spec 363 215 364
spec 372 229 373
subst 350 352 287 369 374
refl 346
law 376
subst 349 345 287 375 377
+ 73 245
+ 215 314
= 379 380
spec 363 212 364
spec 381 230 382
subst 344 346 288 378 383
refl 340
law 385
subst 343 339 288 384 386
+ 216 1
+ 81 314
= 388 389
+ 73 5
+ 391 1
= 392 313
all 393
spec 23 82 109
spec 394 81 395
spec 390 231 396
subst 285 340 289 387 397
subst 285 289 265 338 398
refl 281
law 400
subst 284 280 265 399 401
+ 235 1
+ 234 388
= 403 404
+ 271 5
+ 406 1
= 407 272
all 408
spec 23 214 109
spec 409 226 410
spec 405 231 411
subst 264 281 266 402 412
subst 264 266 243 279 413
refl 260
law 415
subst 263 259 243 414 416
+ 236 1
+ 233 403
= 418 419
+ 250 5
+ 421 1
= 422 251
all 423
spec 23 213 109
spec 424 227 425
spec 420 231 426
subst 242 260 244 417 427
subst 242 244 222 258 428
+ 228 153
+ 236 204
= 431 418
= 204 1
+ 0 231
spec 3 231 109
+ 0 152
+ 0 203
= 437 2
= 203 1
* 231 45
* 240 45
= 441 1
* 212 45
* 230 45
+ 443 444
* 215 45
* 239 45
+ 446 447
= 448 1
+ 212 444
+ 215 447
= 451 245
= 447 1
* 229 45
+ 446 454
* 237 45
* 238 45
+ 456 457
= 458 1
+ 215 454
+ 237 457
= 461 306
= 457 1
* 17 45
* 73 45
+ 464 465
* 82 45
* 74 45
+ 467 468
= 469 1
+ 17 465
+ 82 468
= 472 308
spec 47 73 109
refl 471
law 475
subst 473 465 73 474 476
+ 1 468
= 469 478
spec 47 17 109
refl 466
law 481
subst 479 464 17 480 482
subst 470 471 229 477 483
* 238 1
* 82 1
+ 486 84
= 485 487
+ 81 5
* 489 1
* 81 1
+ 491 50
= 490 492
all 493
spec 71 17 109
spec 494 73 495
spec 488 45 496
subst 463 466 229 484 497
refl 460
law 499
subst 462 454 229 498 500
+ 1 457
= 458 502
spec 47 215 109
refl 455
law 505
subst 503 446 215 504 506
subst 459 460 230 501 507
* 239 1
* 237 1
+ 510 485
= 509 511
* 82 126
+ 513 5
* 514 1
* 513 1
+ 516 50
= 515 517
all 518
spec 71 215 109
spec 519 229 520
spec 512 45 521
subst 453 455 230 508 522
refl 450
law 524
subst 452 444 230 523 525
+ 1 447
= 448 527
spec 47 212 109
refl 445
law 530
subst 528 443 212 529 531
subst 449 450 231 526 532
* 240 1
* 215 1
+ 535 509
= 534 536
+ 237 5
* 538 1
+ 510 50
= 539 540
all 541
spec 71 212 109
spec 542 230 543
spec 537 45 544
subst 442 445 231 533 545
= 203 46
= 190 1
+ 215 17
+ 212 549
+ 73 550
+ 237 82
+ 215 552
+ 74 553
= 554 1
+ 73 549
+ 212 556
+ 74 552
+ 215 558
= 559 245
= 558 1
+ 73 17
+ 215 562
+ 74 82
+ 237 564
= 565 306
+ 1 74
= 360 567
spec 15 73 109
spec 568 17 569
refl 563
law 571
subst 566 562 229 570 572
+ 74 306
+ 237 360
= 574 575
+ 76 8
+ 76 1
+ 5 578
= 577 579
all 580
spec 34 73 109
spec 581 215 582
spec 576 17 583
subst 561 563 230 573 584
refl 557
law 586
subst 560 556 230 585 587
+ 74 245
+ 215 360
= 589 590
spec 581 212 582
spec 591 549 592
subst 555 557 231 588 593
= 190 360
= 189 1
+ 212 215
+ 17 597
+ 215 237
+ 82 599
= 600 1
+ 17 215
+ 212 602
+ 82 237
+ 215 604
= 605 245
+ 1 82
= 308 607
spec 15 17 109
spec 608 215 609
refl 603
law 611
subst 606 602 549 610 612
+ 82 245
+ 215 308
= 614 615
+ 81 8
+ 5 310
= 617 618
all 619
spec 34 17 109
spec 620 212 621
spec 616 215 622
subst 601 603 550 613 623
= 189 308
= 188 1
+ 215 212
+ 1 237
= 306 628
spec 15 215 109
spec 629 212 630
+ 215 84
+ 237 83
= 633 306
= 77 213
spec 57 74 109
spec 635 1 636
refl 632
law 638
subst 634 84 212 637 639
+ 1 83
= 188 641
* 1 110
= 111 643
spec 57 76 109
spec 644 5 645
refl 85
law 647
subst 642 83 215 646 648
subst 626 632 627 640 649
subst 626 627 597 631 650
refl 98
law 652
subst 625 85 597 651 653
subst 596 598 550 624 654
refl 99
law 656
subst 595 98 550 655 657
subst 548 551 231 594 658
refl 152
law 660
subst 547 99 231 659 661
subst 439 440 231 546 662
refl 436
law 664
subst 438 152 231 663 665
+ 1 203
= 204 667
= 202 1
* 228 0
mul0 228
law 671
* 1 0
= 202 673
= 194 1
+ 214 82
+ 213 676
+ 81 677
+ 234 81
+ 233 679
+ 73 680
= 681 1
+ 81 676
+ 213 683
+ 73 679
+ 233 685
= 686 247
= 685 1
+ 81 82
+ 214 689
+ 73 81
+ 234 691
= 692 268
+ 1 73
= 314 694
spec 15 81 109
spec 695 82 696
refl 690
law 698
subst 693 689 226 697 699
+ 73 268
+ 234 314
= 701 702
spec 363 214 364
spec 703 82 704
subst 688 690 227 700 705
refl 684
law 707
subst 687 683 227 706 708
+ 73 247
+ 233 314
= 710 711
spec 363 213 364
spec 712 676 713
subst 682 684 228 709 714
= 194 314
= 193 1
+ 213 214
+ 82 718
+ 233 234
+ 81 720
= 721 1
+ 82 214
+ 213 723
+ 81 234
+ 233 725
= 726 247
+ 1 81
= 310 728
spec 15 82 109
spec 729 214 730
refl 724
law 732
subst 727 723 676 731 733
+ 81 247
+ 233 310
= 735 736
spec 317 213 318
spec 737 214 738
subst 722 724 677 734 739
= 193 310
= 192 1
+ 214 213
+ 1 234
= 268 744
spec 15 214 109
spec 745 213 746
+ 214 77
+ 234 115
= 749 268
spec 644 1 645
refl 748
law 752
subst 750 77 213 751 753
+ 1 115
= 192 755
spec 635 5 636
refl 78
law 758
subst 756 75 214 757 759
subst 742 748 743 754 760
subst 742 743 718 747 761
refl 96
law 763
subst 741 78 718 762 764
subst 717 719 677 740 765
refl 97
law 767
subst 716 96 677 766 768
subst 675 678 228 715 769
refl 151
law 771
subst 674 97 228 770 772
subst 669 670 0 672 773
subst 668 151 0 774 207
subst 433 436 434 666 775
subst 433 434 231 435 776
refl 430
law 778
subst 432 153 231 777 779
+ 1 204
= 223 781
= 169 1
= 169 314
= 168 1
= 168 310
= 167 1
+ 213 75
+ 233 166
= 789 247
refl 788
law 791
subst 790 75 214 757 792
+ 1 166
= 167 794
refl 146
law 796
subst 795 77 213 751 797
subst 787 788 718 793 798
refl 147
law 800
subst 786 146 718 799 801
subst 785 719 677 740 802
refl 148
law 804
subst 784 147 677 803 805
subst 783 678 228 715 806
refl 199
law 808
subst 782 148 228 807 809
subst 225 430 232 780 810
subst 225 232 222 429 811
subst 224 199 222 812 809
+ 231 228
+ 240 236
= 815 1
+ 230 228
+ 212 817
+ 239 236
+ 215 819
= 820 245
= 819 1
+ 214 218
+ 213 823
+ 215 824
+ 81 290
+ 82 826
+ 234 827
+ 233 828
+ 237 829
= 830 1
+ 215 823
+ 213 832
+ 237 828
+ 233 834
= 835 247
+ 237 268
+ 234 306
= 837 838
+ 513 8
+ 513 1
+ 5 841
= 840 842
all 843
spec 34 215 109
spec 844 214 845
spec 839 218 846
refl 833
law 848
subst 836 832 220 847 849
+ 237 247
+ 233 306
= 851 852
spec 844 213 845
spec 853 823 854
subst 831 833 221 850 855
+ 229 228
+ 215 857
+ 238 236
+ 237 859
= 860 306
= 859 1
+ 214 217
+ 213 863
+ 17 864
+ 234 826
+ 233 866
+ 82 867
= 868 1
+ 17 863
+ 213 870
+ 82 866
+ 233 872
= 873 247
+ 82 268
+ 234 308
= 875 876
spec 620 214 621
spec 877 217 878
refl 871
law 880
subst 874 870 823 879 881
+ 82 247
+ 233 308
= 883 884
spec 620 213 621
spec 885 863 886
subst 869 871 824 882 887
+ 73 228
+ 17 889
+ 74 236
+ 82 891
= 892 308
= 891 1
+ 73 227
+ 213 895
+ 74 235
+ 233 897
= 898 247
= 897 1
+ 73 226
+ 214 901
+ 74 216
+ 234 903
= 904 268
= 903 1
+ 82 691
+ 74 73
+ 81 908
= 909 310
spec 568 81 569
refl 907
law 912
subst 910 691 216 911 913
+ 74 310
+ 81 360
= 915 916
spec 581 82 582
spec 917 81 918
subst 906 907 217 914 919
refl 902
law 921
subst 905 901 217 920 922
+ 74 268
+ 234 360
= 924 925
spec 581 214 582
spec 926 226 927
subst 900 902 863 923 928
refl 896
law 930
subst 899 895 863 929 931
+ 74 247
+ 233 360
= 933 934
spec 581 213 582
spec 935 227 936
subst 894 896 864 932 937
refl 890
law 939
subst 893 889 864 938 940
+ 238 1
+ 82 360
= 942 943
+ 489 1
= 945 617
all 946
spec 23 17 109
spec 947 73 948
spec 944 228 949
subst 862 890 865 941 950
subst 862 865 824 888 951
refl 858
law 953
subst 861 857 824 952 954
+ 239 1
+ 237 942
= 956 957
+ 514 1
= 959 840
all 960
spec 23 215 109
spec 961 229 962
spec 958 228 963
subst 822 858 825 955 964
subst 822 825 221 856 965
refl 818
law 967
subst 821 817 221 966 968
+ 240 1
+ 215 956
= 970 971
+ 538 1
+ 237 8
= 973 974
all 975
spec 23 212 109
spec 976 230 977
spec 972 228 978
subst 816 818 222 969 979
+ 231 156
+ 240 196
= 982 970
= 196 1
+ 0 228
spec 3 228 109
+ 0 155
+ 0 195
= 988 2
= 195 1
* 228 45
* 236 45
= 992 1
* 213 45
* 227 45
+ 994 995
* 233 45
* 235 45
+ 997 998
= 999 1
+ 213 995
+ 233 998
= 1002 247
= 998 1
* 214 45
* 226 45
+ 1005 1006
* 234 45
* 216 45
+ 1008 1009
= 1010 1
+ 214 1006
+ 234 1009
= 1013 268
= 1009 1
* 81 45
+ 467 1016
+ 1016 465
= 1018 1
+ 82 1016
+ 81 465
= 1021 310
spec 47 81 109
refl 1020
law 1024
subst 1022 1016 81 1023 1025
+ 1 465
= 1018 1027
spec 47 82 109
refl 1017
law 1030
subst 1028 467 82 1029 1031
subst 1019 1020 226 1026 1032
* 216 1
* 73 1
+ 491 1035
= 1034 1036
* 391 1
+ 1035 50
= 1038 1039
all 1040
spec 71 82 109
spec 1041 81 1042
spec 1037 45 1043
subst 1015 1017 226 1033 1044
refl 1012
law 1046
subst 1014 1006 226 1045 1047
+ 1 1009
= 1010 1049
spec 47 214 109
refl 1007
law 1052
subst 1050 1005 214 1051 1053
subst 1011 1012 227 1048 1054
* 235 1
* 234 1
+ 1057 1034
= 1056 1058
* 406 1
* 271 1
+ 1061 50
= 1060 1062
all 1063
spec 71 214 109
spec 1064 226 1065
spec 1059 45 1066
subst 1004 1007 227 1055 1067
refl 1001
law 1069
subst 1003 995 227 1068 1070
+ 1 998
= 999 1072
spec 47 213 109
refl 996
law 1075
subst 1073 994 213 1074 1076
subst 1000 1001 228 1071 1077
* 236 1
* 233 1
+ 1080 1056
= 1079 1081
* 421 1
* 250 1
+ 1084 50
= 1083 1085
all 1086
spec 71 213 109
spec 1087 227 1088
spec 1082 45 1089
subst 993 996 228 1078 1090
= 195 46
refl 155
law 1093
subst 1092 97 228 770 1094
subst 990 991 228 1091 1095
refl 987
law 1097
subst 989 155 228 1096 1098
+ 1 195
= 196 1100
= 191 1
* 231 0
mul0 231
law 1104
= 191 673
refl 154
law 1107
subst 1106 99 231 659 1108
subst 1102 1103 0 1105 1109
refl 156
law 1111
subst 1101 154 0 1110 1112
subst 984 987 985 1099 1113
subst 984 985 228 986 1114
refl 981
law 1116
subst 983 156 228 1115 1117
+ 1 196
= 197 1119
= 164 1
= 164 360
= 163 1
= 163 308
= 162 1
+ 212 83
+ 215 161
= 1127 245
refl 1126
law 1129
subst 1128 83 215 646 1130
+ 1 161
= 162 1132
refl 143
law 1134
subst 1133 84 212 637 1135
subst 1125 1126 597 1131 1136
refl 144
law 1138
subst 1124 143 597 1137 1139
subst 1123 598 550 624 1140
refl 145
law 1142
subst 1122 144 550 1141 1143
subst 1121 551 231 594 1144
refl 158
law 1146
subst 1120 145 231 1145 1147
subst 198 981 814 1118 1148
subst 198 814 222 980 1149
subst 198 222 199 813 1150
subst 198 199 159 211 1151
mp 160 187 1152
intro 1153
+ 673 203
+ 191 46
= 1155 1156
= 1 194
subst 1158 97 99 109 768
+ 154 152
refl 1160
law 1161
subst 1157 99 97 1159 1162
mp 157 1154 1163
mp 149 150 1164
intro 1165
mp 122 142 1166
intro 1167
mp 141 109 1168
intro 1169
gen 1170
mp 102 109 1171
intro 1172
dne 1173
mp 125 109 1174
intro 1175
gen 1176
mp 105 109 1177
intro 1178
dne 1179
intro 1180
mp 108 109 1181
+ 81 112
+ 73 1183
+ 82 116
+ 74 1185
= 1184 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
+ 73 128
+ 74 1194
+ 81 132
+ 76 1196
= 1195 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
spec 1202 1 109
+ 82 143
+ 81 1206
+ 17 146
+ 73 1208
= 1207 1209
spec 1188 5 109
* 80 0
* 87 45
+ 1212 1213
* 87 0
* 80 45
+ 1215 1216
= 1214 1217
+ 1207 1217
+ 1209 1217
= 1219 1220
+ 81 162
+ 73 1222
+ 1223 1
+ 82 167
+ 74 1225
+ 1226 1
= 1224 1227
= 1223 1226
imp 1228 1229
+ 73 175
+ 74 1231
+ 1232 1
= 1233 8
= 1232 5
imp 1234 1235
all 1236
spec 40 1207 109
spec 1237 1209 1238
spec 1230 1217 1239
mp 1221 1240 109
intro 1241
+ 81 188
+ 73 1243
* 1244 0
+ 82 192
+ 74 1246
* 1247 45
+ 1245 1248
+ 1223 1249
= 1250 1
+ 1209 1214
+ 1226 1249
= 1227 1253
* 1247 0
* 1244 45
+ 1255 1256
= 1 1257
refl 1214
law 1259
subst 1258 1214 1217 109 1260
refl 1220
law 1262
subst 1254 1217 1214 1261 1263
+ 1226 1257
= 1 1265
= 1265 1
+ 214 229
+ 213 1268
+ 215 226
+ 212 1270
+ 1269 1271
+ 234 238
+ 233 1273
+ 237 216
+ 215 1275
+ 1274 1276
= 1277 1
+ 1268 1271
+ 213 1279
+ 1273 1276
+ 233 1281
= 1282 247
= 1281 1
+ 229 1271
+ 214 1285
+ 238 1276
+ 234 1287
= 1288 268
= 1287 1
+ 215 217
+ 212 1291
+ 17 1292
+ 237 826
+ 215 1294
+ 82 1295
= 1296 1
+ 17 1291
+ 212 1298
+ 82 1294
+ 215 1300
= 1301 245
+ 82 306
+ 237 308
= 1303 1304
spec 620 215 621
spec 1305 217 1306
refl 1299
law 1308
subst 1302 1298 219 1307 1309
spec 616 1291 622
subst 1297 1299 265 1310 1311
+ 73 1271
+ 17 1313
+ 74 1276
+ 82 1315
= 1316 308
= 1315 1
+ 73 1270
+ 212 1319
+ 74 1275
+ 215 1321
= 1322 245
= 1321 1
+ 215 901
+ 237 903
= 1326 306
refl 1325
law 1328
subst 1327 901 217 920 1329
spec 576 226 583
subst 1324 1325 1291 1330 1331
refl 1320
law 1333
subst 1323 1319 1291 1332 1334
spec 591 1270 592
subst 1318 1320 1292 1335 1336
refl 1314
law 1338
subst 1317 1313 1292 1337 1339
spec 944 1271 949
subst 1290 1314 1293 1340 1341
subst 1290 1293 265 1312 1342
refl 1286
law 1344
subst 1289 1285 265 1343 1345
+ 1273 1
+ 234 942
= 1347 1348
spec 409 229 410
spec 1349 1271 1350
subst 1284 1286 266 1346 1351
subst 1284 266 243 279 1352
refl 1280
law 1354
subst 1283 1279 243 1353 1355
+ 1274 1
+ 233 1347
= 1357 1358
spec 424 1268 425
spec 1359 1271 1360
subst 1278 1280 244 1356 1361
subst 1278 244 222 258 1362
+ 1269 1214
+ 1274 1257
= 1365 1357
= 1257 1
+ 0 1271
spec 3 1271 109
+ 0 1213
+ 0 1256
= 1371 2
= 1256 1
* 1271 45
* 1276 45
= 1375 1
* 1270 45
+ 443 1377
* 1275 45
+ 446 1379
= 1380 1
+ 212 1377
+ 215 1379
= 1383 245
= 1379 1
+ 446 1006
+ 456 1009
= 1387 1
+ 215 1006
+ 237 1009
= 1390 306
refl 1389
law 1392
subst 1391 1006 226 1045 1393
= 1387 1049
refl 1386
law 1396
subst 1395 446 215 504 1397
subst 1388 1389 1270 1394 1398
* 1275 1
+ 510 1034
= 1400 1401
spec 519 226 520
spec 1402 45 1403
subst 1385 1386 1270 1399 1404
refl 1382
law 1406
subst 1384 1377 1270 1405 1407
+ 1 1379
= 1380 1409
refl 1378
law 1411
subst 1410 443 212 529 1412
subst 1381 1382 1271 1408 1413
* 1276 1
+ 535 1400
= 1415 1416
spec 542 1270 543
spec 1417 45 1418
subst 1376 1378 1271 1414 1419
= 1256 46
= 1244 1
+ 215 82
+ 212 1423
+ 81 1424
+ 237 81
+ 215 1426
+ 73 1427
= 1428 1
+ 81 1423
+ 212 1430
+ 73 1426
+ 215 1432
= 1433 245
= 1432 1
+ 215 689
+ 237 691
= 1437 306
refl 1436
law 1439
subst 1438 689 226 697 1440
spec 372 82 373
subst 1435 1436 1270 1441 1442
refl 1431
law 1444
subst 1434 1430 1270 1443 1445
spec 381 1423 382
subst 1429 1431 1271 1446 1447
= 1244 314
= 1243 1
+ 82 597
+ 81 599
= 1452 1
+ 82 215
+ 212 1454
+ 81 237
+ 215 1456
= 1457 245
spec 729 215 730
refl 1455
law 1460
subst 1458 1454 1423 1459 1461
spec 335 215 336
subst 1453 1455 1424 1462 1463
= 1243 310
refl 86
law 1466
subst 1465 85 597 651 1467
subst 1450 1451 1424 1464 1468
refl 87
law 1470
subst 1449 86 1424 1469 1471
subst 1422 1425 1271 1448 1472
refl 1213
law 1474
subst 1421 87 1271 1473 1475
subst 1373 1374 1271 1420 1476
refl 1370
law 1478
subst 1372 1213 1271 1477 1479
+ 1 1256
= 1257 1481
= 1255 1
* 1269 0
mul0 1269
law 1485
= 1255 673
= 1247 1
+ 214 17
+ 213 1489
+ 73 1490
+ 234 82
+ 233 1492
+ 74 1493
= 1494 1
+ 73 1489
+ 213 1496
+ 74 1492
+ 233 1498
= 1499 247
= 1498 1
+ 214 562
+ 234 564
= 1503 268
refl 1502
law 1505
subst 1504 562 229 570 1506
spec 926 17 927
subst 1501 1502 1268 1507 1508
refl 1497
law 1510
subst 1500 1496 1268 1509 1511
spec 935 1489 936
subst 1495 1497 1269 1512 1513
= 1247 360
= 1246 1
+ 17 718
+ 82 720
= 1518 1
+ 17 214
+ 213 1520
+ 82 234
+ 233 1522
= 1523 247
spec 608 214 609
refl 1521
law 1526
subst 1524 1520 1489 1525 1527
spec 885 214 886
subst 1519 1521 1490 1528 1529
= 1246 308
refl 79
law 1532
subst 1531 78 718 762 1533
subst 1516 1517 1490 1530 1534
refl 80
law 1536
subst 1515 79 1490 1535 1537
subst 1488 1491 1269 1514 1538
refl 1212
law 1540
subst 1487 80 1269 1539 1541
subst 1483 1484 0 1486 1542
subst 1482 1212 0 1543 1260
subst 1367 1370 1368 1480 1544
subst 1367 1368 1271 1369 1545
refl 1364
law 1547
subst 1366 1214 1271 1546 1548
+ 1 1257
= 1265 1550
= 1226 1
= 1226 360
= 1225 1
= 1225 308
refl 1208
law 1556
subst 1555 146 718 799 1557
subst 1554 1517 1490 1530 1558
refl 1209
law 1560
subst 1553 1208 1490 1559 1561
subst 1552 1491 1269 1514 1562
refl 1252
law 1564
subst 1551 1209 1269 1563 1565
subst 1267 1364 1272 1549 1566
subst 1267 1272 222 1363 1567
subst 1266 1252 222 1568 1565
+ 1271 1269
+ 1276 1274
= 1571 1
+ 1270 1269
+ 212 1573
+ 1275 1274
+ 215 1575
= 1576 245
= 1575 1
+ 226 1269
+ 215 1579
+ 216 1274
+ 237 1581
= 1582 306
= 1581 1
+ 214 286
+ 213 1585
+ 82 1586
+ 234 291
+ 233 1588
+ 81 1589
= 1590 1
+ 82 1585
+ 213 1592
+ 81 1588
+ 233 1594
= 1595 247
= 1594 1
+ 214 302
+ 234 304
= 1599 268
refl 1598
law 1601
subst 1600 302 218 320 1602
+ 81 268
+ 234 310
= 1604 1605
spec 317 214 318
spec 1606 286 1607
subst 1597 1598 823 1603 1608
refl 1593
law 1610
subst 1596 1592 823 1609 1611
spec 737 1585 738
subst 1591 1593 824 1612 1613
+ 81 1269
+ 82 1615
+ 73 1274
+ 81 1617
= 1618 310
= 1617 1
+ 81 1268
+ 213 1621
+ 73 1273
+ 233 1623
= 1624 247
= 1623 1
+ 214 351
+ 234 353
= 1628 268
refl 1627
law 1630
subst 1629 351 286 366 1631
spec 703 229 704
subst 1626 1627 1585 1632 1633
refl 1622
law 1635
subst 1625 1621 1585 1634 1636
spec 712 1268 713
subst 1620 1622 1586 1637 1638
refl 1616
law 1640
subst 1619 1615 1586 1639 1641
spec 390 1269 396
subst 1584 1616 1587 1642 1643
subst 1584 1587 824 1614 1644
refl 1580
law 1646
subst 1583 1579 824 1645 1647
+ 1275 1
+ 237 388
= 1649 1650
spec 961 226 962
spec 1651 1269 1652
subst 1578 1580 825 1648 1653
subst 1578 825 221 856 1654
refl 1574
law 1656
subst 1577 1573 221 1655 1657
+ 1276 1
+ 215 1649
= 1659 1660
spec 976 1270 977
spec 1661 1269 1662
subst 1572 1574 222 1658 1663
+ 1271 1217
+ 1276 1249
= 1666 1659
= 1249 1
+ 0 1269
spec 3 1269 109
+ 0 1216
+ 0 1248
= 1672 2
= 1248 1
* 1269 45
* 1274 45
= 1676 1
* 1268 45
+ 994 1678
* 1273 45
+ 997 1680
= 1681 1
+ 213 1678
+ 233 1680
= 1684 247
= 1680 1
+ 1005 454
+ 1008 457
= 1688 1
+ 214 454
+ 234 457
= 1691 268
refl 1690
law 1693
subst 1692 454 229 498 1694
= 1688 502
refl 1687
law 1697
subst 1696 1005 214 1051 1698
subst 1689 1690 1268 1695 1699
* 1273 1
+ 1057 485
= 1701 1702
spec 1064 229 1065
spec 1703 45 1704
subst 1686 1687 1268 1700 1705
refl 1683
law 1707
subst 1685 1678 1268 1706 1708
+ 1 1680
= 1681 1710
refl 1679
law 1712
subst 1711 994 213 1074 1713
subst 1682 1683 1269 1709 1714
* 1274 1
+ 1080 1701
= 1716 1717
spec 1087 1268 1088
spec 1718 45 1719
subst 1677 1679 1269 1715 1720
= 1248 46
refl 1216
law 1723
subst 1722 80 1269 1539 1724
subst 1674 1675 1269 1721 1725
refl 1671
law 1727
subst 1673 1216 1269 1726 1728
+ 1 1248
= 1249 1730
= 1245 1
* 1271 0
mul0 1271
law 1734
= 1245 673
refl 1215
law 1737
subst 1736 87 1271 1473 1738
subst 1732 1733 0 1735 1739
refl 1217
law 1741
subst 1731 1215 0 1740 1742
subst 1668 1671 1669 1729 1743
subst 1668 1669 1269 1670 1744
refl 1665
law 1746
subst 1667 1217 1269 1745 1747
+ 1 1249
= 1250 1749
= 1223 1
= 1223 314
= 1222 1
= 1222 310
refl 1206
law 1755
subst 1754 143 597 1137 1756
subst 1753 1451 1424 1464 1757
refl 1207
law 1759
subst 1752 1206 1424 1758 1760
subst 1751 1425 1271 1448 1761
refl 1219
law 1763
subst 1750 1207 1271 1762 1764
subst 1251 1665 1570 1748 1765
subst 1251 1570 222 1664 1766
subst 1251 222 1252 1569 1767
subst 1251 1252 1220 1264 1768
mp 1221 1242 1769
intro 1770
+ 673 1256
+ 1245 46
= 1772 1773
= 1 1247
subst 1775 80 87 109 1537
+ 1215 1213
refl 1777
law 1778
subst 1774 87 80 1776 1779
mp 1218 1771 1780
mp 1210 1211 1781
intro 1782
mp 1190 1205 1783
intro 1784
mp 1204 109 1785
intro 1786
gen 1787
mp 91 109 1788
intro 1789
dne 1790
mp 1193 109 1791
intro 1792
gen 1793
mp 94 109 1794
intro 1795
dne 1796
intro 1797
mp 107 1182 1798
intro 1799
gen 1800
gen 1801
gen 1802
gen 1803
gen 1804
gen 1805
intro 1806
+ 82 17
* 1808 5
= 1809 1
* 1 18
* 5 1808
= 1812 1
* 1 17
+ 1814 55
* 5 82
* 5 17
+ 1816 1817
= 1818 1
+ 61 55
* 82 5
+ 1821 1817
+ 1821 1
= 1822 1823
spec 57 1 109
spec 56 5 1825
refl 1820
law 1827
subst 1824 55 50 1826 1828
+ 1 1817
= 1818 1830
spec 56 17 1825
refl 1815
law 1833
subst 1831 1814 61 1832 1834
subst 1819 1820 68 1829 1835
* 5 308
+ 1816 50
= 1837 1838
spec 65 1 109
spec 64 17 1840
spec 1839 5 1841
subst 1813 1815 68 1836 1842
* 1808 1
* 1 1808
= 1844 1845
spec 57 18 109
spec 1846 1 1847
subst 1810 1811 68 1843 1848
gen 1849
gen 1850
gen 1851
mp 72 1807 1852
intro 1853
s 1
+ 5 1855
* 17 1856
* 17 1855
+ 60 1858
= 1857 1859
imp 63 1860
all 1861
+ 1 0
* 5 1863
* 5 0
+ 50 1865
= 1864 1866
ind 63
+ 5 0
* 17 1869
= 1870 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 1874 1875
* 17 0
= 1 1877
mul0 5
law 1879
refl 1865
law 1881
subst 1878 1865 0 1880 1882
refl 1873
law 1884
subst 1876 0 1865 1883 1885
= 1 1874
add0 50
law 1888
subst 1887 1873 50 1889 1885
subst 1872 1873 1866 1886 1890
= 1870 61
add0 1
law 1893
refl 1864
law 1895
subst 1892 1863 1 1894 1896
subst 1871 50 1866 1891 1897
mp 1867 1868 1898
+ 17 6
* 82 1900
= 1901 1
* 17 9
s 18
* 82 1904
= 1905 1
+ 59 17
* 82 18
+ 1908 82
= 1909 1
+ 62 17
* 82 17
+ 1912 1821
+ 1913 82
= 1914 1
+ 61 17
+ 60 1916
+ 1821 82
+ 1912 1918
+ 1912 1
= 1919 1920
* 82 6
= 1 1922
mulS 17 1
law 1924
refl 1858
law 1926
subst 1923 1858 1916 1925 1927
refl 1917
law 1929
subst 1921 1916 1858 1928 1930
+ 1913 1
+ 1912 1823
= 1932 1933
* 81 82
+ 1935 5
+ 1936 1
+ 1935 8
= 1937 1938
all 1939
spec 23 60 109
spec 1940 61 1941
spec 1934 17 1942
subst 1915 1917 1859 1931 1943
= 1909 607
refl 1907
law 1946
subst 1945 59 62 109 1947
subst 1910 1911 1859 1944 1948
mulS 17 8
law 1950
subst 1906 1907 1859 1949 1951
= 1901 486
addS 5 1
law 1954
refl 1857
law 1956
subst 1953 1856 9 1955 1957
subst 1902 1903 1859 1952 1958
intro 1959
gen 1960
mp 1862 1899 1961
gen 1962
gen 1963
mp 66 1854 1964
intro 1965
* 5 1855
* 1855 5
= 1967 1968
imp 56 1969
all 1970
= 673 42
ind 56
= 1865 1
* 0 5
= 1 1975
spec 43 1 109
refl 42
law 1978
subst 1976 42 0 1977 1979
mul0 1
law 1981
subst 1974 0 42 1980 1982
mp 1972 1973 1983
* 17 6
= 1985 1
+ 50 5
+ 60 17
= 1988 1
+ 55 5
* 6 17
= 1 1991
spec 53 1 109
spec 52 5 1993
refl 1968
law 1995
subst 1992 1968 1990 1994 1996
+ 1 17
= 1988 1998
refl 1987
law 2000
subst 1999 50 55 109 2001
subst 1989 1990 1968 1997 2002
mulS 5 1
law 2004
subst 1986 1987 1968 2003 2005
intro 2006
gen 2007
mp 1971 1984 2008
gen 2009
mp 58 1966 2010
intro 2011
* 6 1855
+ 1967 1855
= 2013 2014
imp 52 2015
all 2016
* 1855 0
+ 673 0
= 2018 2019
ind 52
* 6 0
= 2022 1
= 0 1
+ 1865 0
= 1 2025
add0 673
law 2027
refl 2019
law 2029
subst 2026 2019 673 2028 2030
= 1 1865
refl 673
law 2033
subst 2032 673 0 1982 2034
subst 2024 673 2019 2031 2035
mul0 1855
law 2037
subst 2023 0 2019 2036 2038
mp 2020 2021 2039
s 17
* 2041 6
= 2042 1
+ 49 6
* 2041 5
+ 2045 2041
= 2046 1
+ 51 6
+ 60 5
+ 2049 2041
= 2050 1
+ 51 5
s 2052
+ 2049 17
s 2054
= 2055 1
+ 1987 1
s 2057
+ 1988 5
s 2059
= 2060 1
+ 1987 1855
+ 1988 6
+ 1 6
= 2063 2064
= 1 1985
refl 1967
law 2067
subst 2066 1967 1987 2005 2068
refl 2062
law 2070
subst 2065 1987 1967 2069 2071
= 1 2063
addS 1987 1
law 2074
subst 2073 2062 2058 2075 2071
subst 2061 2062 2014 2072 2076
= 2055 1855
+ 2049 1
+ 1875 5
= 2079 2080
+ 1912 5
+ 2082 1
+ 1920 5
= 2083 2084
all 2085
spec 29 50 109
spec 2086 1 2087
spec 2081 5 2088
refl 2053
law 2090
subst 2078 2052 2057 2089 2091
subst 2056 2058 2014 2077 2092
addS 51 5
law 2094
subst 2051 2053 2014 2093 2095
+ 1 2041
= 2046 2097
refl 2044
law 2099
subst 2098 49 51 109 2100
subst 2047 2048 2014 2096 2101
mulS 6 1
law 2103
subst 2043 2044 2014 2102 2104
intro 2105
gen 2106
mp 2017 2040 2107
gen 2108
mp 54 2012 2109
intro 2110
* 5 45
= 2112 1
+ 673 1
+ 1865 5
= 2115 1
spec 3 1 109
= 2115 13
refl 2114
law 2119
subst 2118 673 0 1982 2120
subst 2116 2 1 2117 2121
mulS 1 0
law 2123
subst 2113 2114 1 2122 2124
gen 2125
mp 48 2111 2126
intro 2127
* 0 1855
= 2129 0
imp 43 2130
all 2131
* 0 0
= 2133 0
ind 43
mul0 0
law 2136
mp 2134 2135 2137
* 0 6
= 2139 1
+ 42 0
+ 1975 0
= 2142 1
add0 42
law 2144
subst 2143 42 0 109 2145
mulS 0 1
law 2147
subst 2140 2141 0 2146 2148
intro 2149
gen 2150
mp 2132 2138 2151
mp 44 2128 2152
intro 2153
+ 17 1855
= 2155 1856
imp 2156 37
imp 38 2157
all 2158
= 1869 1863
= 5 1
imp 2160 2161
ind 38
= 17 1
+ 17 0
= 2165 1
subst 2166 1863 1 1894 109
= 1 2165
add0 5
law 2169
refl 1869
law 2171
subst 2168 1869 5 2170 2172
subst 2164 1869 1 2167 2173
intro 2174
mp 2162 2163 2175
s 25
= 2177 9
inj 25 8
law 2179
+ 82 5
s 2181
= 2182 1
+ 82 6
= 2184 1
subst 2185 1856 9 1955 109
= 1 2184
addS 17 1
law 2188
refl 2155
law 2190
subst 2187 2155 2177 2189 2191
subst 2183 2155 9 2186 2192
mp 2178 2180 2193
mp 36 109 2194
intro 2195
intro 2196
gen 2197
mp 2159 2176 2198
gen 2199
gen 2200
mp 41 2154 2201
intro 2202
+ 82 18
= 2204 1
+ 1808 5
= 2206 1
+ 5 17
+ 2208 1
+ 17 82
+ 2210 1
+ 17 308
= 2211 2212
+ 2181 1
+ 82 8
= 2214 2215
all 2216
spec 23 5 109
spec 2217 17 2218
spec 2213 1 2219
= 2206 13
spec 608 5 609
refl 19
law 2223
subst 2221 18 2208 2222 2224
subst 2207 2209 31 2220 2225
= 1 2206
+ 1808 1
+ 82 25
= 2228 2229
spec 947 5 948
spec 2230 1 2231
subst 2227 19 20 2232 2224
subst 2205 19 31 2226 2233
gen 2234
gen 2235
gen 2236
mp 35 2203 2237
intro 2238
+ 17 13
+ 2181 17
= 1 2241
spec 947 1 948
spec 2216 5 2243
refl 26
law 2245
subst 2242 26 2240 2244 2246
= 2204 308
= 25 1998
spec 15 5 109
spec 2249 1 2250
refl 20
law 2252
subst 2248 8 13 2251 2253
subst 2205 2240 26 2247 2254
subst 2207 20 26 2255 2232
gen 2256
gen 2257
gen 2258
mp 30 2239 2259
intro 2260
+ 18 1855
+ 17 1856
= 2262 2263
imp 21 2264
all 2265
+ 8 0
+ 5 1863
= 2267 2268
ind 21
+ 18 0
= 2271 1
= 18 25
= 1 1869
refl 1863
law 2275
subst 2274 1863 1 1894 2276
refl 8
law 2278
subst 2273 1 1863 2277 2279
add0 8
law 2281
subst 2272 8 2268 2280 2282
mp 2269 2270 2283
+ 1808 6
= 2285 1
s 19
s 2206
= 2288 1
s 20
s 2204
= 2291 1
+ 17 9
+ 82 1904
= 2294 308
= 1 1900
refl 1856
law 2297
subst 2296 1856 9 1955 2298
refl 2293
law 2300
subst 2295 9 1856 2299 2301
= 1 2294
addS 17 8
law 2304
subst 2303 2293 2290 2305 2301
subst 2292 2293 2263 2302 2306
= 2288 1855
refl 2287
law 2309
subst 2308 19 20 109 2310
subst 2289 2290 2263 2307 2311
addS 18 1
law 2313
subst 2286 2287 2263 2312 2314
intro 2315
gen 2316
mp 2266 2284 2317
gen 2318
gen 2319
mp 24 2261 2320
intro 2321
+ 1855 5
= 1856 2323
imp 14 2324
all 2325
= 1863 2
ind 14
= 1869 1
+ 0 5
= 1 2330
refl 2
law 2332
subst 2331 2 1 2117 2333
subst 2329 1 2 2334 1894
mp 2327 2328 2335
= 1900 1
= 1904 1
s 13
+ 6 17
= 1 2340
spec 11 1 109
spec 10 5 2342
refl 2323
law 2344
subst 2341 2323 2339 2343 2345
= 1904 1855
refl 9
law 2348
subst 2347 8 13 109 2349
subst 2338 2339 2323 2346 2350
subst 2337 9 2323 2351 1955
intro 2352
gen 2353
mp 2326 2336 2354
gen 2355
mp 16 2322 2356
intro 2357
+ 6 1855
s 1856
= 2359 2360
imp 10 2361
all 2362
+ 1855 0
s 1863
= 2364 2365
ind 10
+ 6 0
= 2368 1
= 6 1855
refl 1855
law 2371
subst 2370 1 1863 2277 2372
add0 1855
law 2374
subst 2369 1855 2365 2373 2375
mp 2366 2367 2376
+ 2041 6
= 2378 1
s 7
+ 2041 5
s 2381
= 2382 1
s 9
s 1904
= 2385 1855
refl 2384
law 2387
subst 2386 9 1856 2299 2388
= 2382 1855
refl 2380
law 2391
subst 2390 7 9 109 2392
subst 2383 2384 2360 2389 2393
addS 6 1
law 2395
subst 2379 2380 2360 2394 2396
intro 2397
gen 2398
mp 2363 2377 2399
gen 2400
mp 12 2358 2401
intro 2402
+ 0 1855
= 2404 1855
imp 3 2405
all 2406
+ 0 0
= 2408 0
ind 3
add0 0
law 2411
mp 2409 2410 2412
+ 0 6
= 2414 1
s 2
s 2330
= 2417 1855
refl 2416
law 2419
subst 2418 2 1 109 2420
addS 0 1
law 2422
subst 2415 2416 1855 2421 2423
intro 2424
gen 2425
mp 2407 2413 2426
mp 4 2403 2427"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((n3 + (n4 + ((n1 * n6) + (n0 * n7)))) = (n2 + (n5 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n3 + (n4 + ((n1 * n6) + (n0 * n7)))) = (n2 + (n5 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, ((n3 + (n4 + ((n1 * n6) + (n0 * n7)))) = (n2 + (n5 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n3 + (n4 + ((n1 * n6) + (n0 * n7)))) = (n2 + (n5 + ((n0 * n6) + (n1 * n7))))))))))))))) :=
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
