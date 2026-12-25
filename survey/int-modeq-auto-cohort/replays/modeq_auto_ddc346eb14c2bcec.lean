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
v n2
+ 1 2
v n1
* 1 4
v n7
v n0
* 6 7
+ 5 8
+ 3 9
+ 0 10
v n4
v n3
+ 6 13
* 6 4
* 1 7
+ 15 16
+ 14 17
+ 12 18
= 11 19
bot
imp 20 21
all 22
imp 23 21
imp 24 21
all 25
imp 26 21
+ 2 9
+ 0 28
+ 13 17
+ 12 30
= 29 31
imp 32 21
all 33
imp 34 21
imp 35 21
all 36
imp 37 21
imp 27 38
imp 38 27
imp 40 21
imp 39 41
imp 42 21
all 43
all 44
all 45
all 46
all 47
all 48"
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
+ 74 17
+ 96 78
+ 73 97
+ 76 82
+ 99 85
+ 81 100
= 98 101
imp 102 89
all 103
imp 104 89
imp 105 89
all 106
imp 107 89
imp 95 108
imp 108 95
hyp
v n8
* 112 1
+ 83 113
+ 82 114
+ 74 115
* 112 5
+ 117 77
+ 81 118
+ 73 119
= 116 120
imp 121 89
all 122
imp 123 89
imp 124 89
all 125
imp 126 89
v n9
* 128 1
+ 117 129
+ 81 130
+ 76 131
* 128 5
+ 133 113
+ 73 134
+ 74 135
= 132 136
imp 137 89
all 138
imp 139 89
imp 140 89
all 141
imp 142 89
+ 45 17
* 76 144
+ 145 113
+ 82 146
+ 74 147
* 112 144
+ 149 77
+ 81 150
+ 73 151
= 148 152
imp 153 89
all 154
imp 155 89
+ 45 5
spec 141 157 111
* 74 157
+ 159 77
+ 17 160
+ 73 161
* 76 157
+ 163 84
+ 82 164
+ 81 165
= 162 166
spec 154 1 111
* 98 45
* 101 0
+ 169 170
* 101 45
* 98 0
+ 172 173
= 171 174
+ 162 174
+ 166 174
= 176 177
+ 145 117
+ 82 179
+ 74 180
+ 181 1
+ 149 83
+ 81 183
+ 73 184
+ 185 1
= 182 186
= 181 185
imp 187 188
+ 45 82
* 112 190
* 128 17
+ 191 192
+ 81 193
+ 76 194
+ 195 1
= 196 8
= 195 5
imp 197 198
all 199
spec 40 162 111
spec 200 166 201
spec 189 174 202
mp 178 203 111
intro 204
+ 112 81
* 112 17
+ 207 83
+ 206 208
+ 73 209
* 210 45
* 76 17
+ 212 117
+ 99 213
+ 74 214
* 215 0
+ 211 216
+ 181 217
= 218 1
+ 166 171
+ 185 217
= 186 221
* 215 45
* 210 0
+ 223 224
= 1 225
refl 171
law 227
subst 226 171 174 111 228
refl 177
law 230
subst 222 174 171 229 231
* 1 74
* 1 76
* 5 74
* 5 76
+ 74 76
+ 73 237
+ 81 238
+ 82 239
+ 17 240
+ 236 241
+ 235 242
+ 234 243
+ 233 244
+ 185 225
= 1 246
= 246 1
+ 81 76
+ 82 249
+ 236 250
+ 233 251
+ 73 74
+ 17 253
+ 235 254
+ 234 255
+ 252 256
* 17 112
+ 73 112
+ 81 259
+ 258 260
+ 236 261
* 5 112
* 17 76
+ 82 237
+ 264 265
+ 263 266
+ 262 267
= 268 1
+ 251 256
+ 233 270
+ 261 267
+ 236 272
+ 236 1
= 273 274
= 272 1
+ 235 241
+ 234 277
+ 236 278
+ 76 112
+ 74 280
+ 73 281
+ 81 282
+ 82 283
+ 264 284
+ 263 285
+ 258 286
= 287 1
+ 236 277
+ 234 289
+ 258 285
+ 263 291
+ 263 1
= 292 293
+ 264 1
+ 258 295
+ 258 1
+ 264 297
= 296 298
* 82 128
+ 300 8
+ 300 1
+ 5 302
= 301 303
all 304
spec 34 236 111
spec 305 235 306
spec 299 241 307
refl 290
law 309
subst 294 289 243 308 310
+ 258 293
+ 263 297
= 312 313
spec 305 234 306
spec 314 277 315
subst 288 290 244 311 316
+ 250 256
+ 236 318
+ 260 267
+ 258 320
= 321 297
= 320 1
+ 17 239
+ 235 324
+ 234 325
+ 82 326
+ 82 282
+ 264 328
+ 263 329
+ 81 330
= 331 1
+ 82 325
+ 234 333
+ 81 329
+ 263 335
= 336 293
= 335 1
+ 82 324
+ 235 339
+ 81 328
+ 264 341
= 342 295
+ 82 1
+ 81 344
+ 81 1
+ 82 346
= 345 347
+ 73 8
+ 73 1
+ 5 350
= 349 351
all 352
spec 34 82 111
spec 353 17 354
spec 348 239 355
refl 340
law 357
subst 343 339 241 356 358
+ 81 295
+ 264 346
= 360 361
spec 353 235 354
spec 362 324 363
subst 338 340 277 359 364
refl 334
law 366
subst 337 333 277 365 367
+ 81 293
+ 263 346
= 369 370
spec 353 234 354
spec 371 325 372
subst 332 334 278 368 373
+ 249 256
+ 82 375
+ 259 267
+ 81 377
= 378 346
= 377 1
+ 17 238
+ 235 381
+ 234 382
+ 81 383
+ 82 281
+ 264 385
+ 263 386
+ 73 387
= 388 1
+ 81 382
+ 234 390
+ 73 386
+ 263 392
= 393 293
= 392 1
+ 81 381
+ 235 396
+ 73 385
+ 264 398
= 399 295
+ 73 344
+ 82 350
= 401 402
+ 74 8
+ 74 1
+ 5 405
= 404 406
all 407
spec 34 81 111
spec 408 17 409
spec 403 238 410
refl 397
law 412
subst 400 396 324 411 413
+ 73 295
+ 264 350
= 415 416
spec 408 235 409
spec 417 381 418
subst 395 397 325 414 419
refl 391
law 421
subst 394 390 325 420 422
+ 73 293
+ 263 350
= 424 425
spec 408 234 409
spec 426 382 427
subst 389 391 326 423 428
+ 76 256
+ 81 430
+ 112 267
+ 73 432
= 433 350
= 432 1
+ 76 255
+ 234 436
+ 112 266
+ 263 438
= 439 293
= 438 1
+ 76 254
+ 235 442
+ 112 265
+ 264 444
= 445 295
= 444 1
+ 76 253
+ 17 448
+ 112 237
+ 82 450
= 451 344
= 450 1
+ 76 74
+ 73 454
+ 112 76
+ 74 456
= 457 405
+ 112 1
+ 1 112
= 459 460
spec 15 76 111
spec 461 74 462
refl 455
law 464
subst 458 454 237 463 465
+ 112 405
+ 74 459
= 467 468
+ 128 8
+ 128 1
+ 5 471
= 470 472
all 473
spec 34 76 111
spec 474 73 475
spec 469 74 476
subst 453 455 238 466 477
refl 449
law 479
subst 452 448 238 478 480
+ 112 344
+ 82 459
= 482 483
spec 474 17 475
spec 484 253 485
subst 447 449 381 481 486
refl 443
law 488
subst 446 442 381 487 489
+ 112 295
+ 264 459
= 491 492
spec 474 235 475
spec 493 254 494
subst 441 443 382 490 495
refl 437
law 497
subst 440 436 382 496 498
+ 112 293
+ 263 459
= 500 501
spec 474 234 475
spec 502 255 503
subst 435 437 383 499 504
refl 431
law 506
subst 434 430 383 505 507
+ 259 1
+ 73 459
= 509 510
+ 74 5
+ 512 1
= 513 404
all 514
spec 23 81 111
spec 515 76 516
spec 511 256 517
subst 380 431 384 508 518
subst 380 384 326 429 519
refl 376
law 521
subst 379 375 326 520 522
+ 260 1
+ 81 509
= 524 525
+ 73 5
+ 527 1
= 528 349
all 529
spec 23 82 111
spec 530 249 531
spec 526 256 532
subst 323 376 327 523 533
subst 323 327 278 374 534
refl 319
law 536
subst 322 318 278 535 537
+ 261 1
+ 258 524
= 539 540
+ 300 5
+ 542 1
= 543 301
all 544
spec 23 236 111
spec 545 250 546
spec 541 256 547
subst 276 319 279 538 548
subst 276 279 244 317 549
refl 271
law 551
subst 275 270 244 550 552
+ 262 1
+ 236 539
= 554 555
+ 258 5
+ 557 1
+ 258 8
= 558 559
all 560
spec 23 233 111
spec 561 251 562
spec 556 256 563
subst 269 271 245 553 564
+ 252 171
+ 262 225
= 567 554
= 225 1
+ 256 0
add0 256
law 571
+ 256 170
+ 267 224
+ 267 1
= 574 575
= 224 1
* 252 0
mul0 252
law 579
* 1 0
= 224 581
= 210 1
+ 82 76
+ 236 584
+ 233 585
+ 81 586
+ 81 112
+ 258 588
+ 236 589
+ 73 590
= 591 1
+ 81 585
+ 233 593
+ 73 589
+ 236 595
= 596 274
= 595 1
+ 81 584
+ 236 599
+ 73 588
+ 258 601
= 602 297
+ 73 346
+ 81 350
= 604 605
spec 408 82 409
spec 606 76 607
refl 600
law 609
subst 603 599 250 608 610
+ 73 297
+ 258 350
= 612 613
spec 408 236 409
spec 614 584 615
subst 598 600 251 611 616
refl 594
law 618
subst 597 593 251 617 619
+ 73 274
+ 236 350
= 621 622
spec 408 233 409
spec 623 585 624
subst 592 594 252 620 625
= 210 350
= 209 1
+ 233 236
+ 584 629
+ 236 258
+ 588 631
= 632 1
+ 236 76
+ 233 634
+ 82 635
+ 258 112
+ 236 637
+ 81 638
= 639 1
+ 82 634
+ 233 641
+ 81 637
+ 236 643
= 644 274
+ 81 297
+ 258 346
= 646 647
spec 353 236 354
spec 648 76 649
refl 642
law 651
subst 645 641 585 650 652
+ 81 274
+ 236 346
= 654 655
spec 353 233 354
spec 656 634 657
subst 640 642 586 653 658
+ 76 629
+ 82 660
+ 112 631
+ 81 662
= 663 346
= 662 1
+ 76 236
+ 233 666
+ 112 258
+ 236 668
= 669 274
spec 461 236 462
refl 667
law 672
subst 670 666 634 671 673
+ 112 274
+ 236 459
= 675 676
spec 474 233 475
spec 677 236 678
subst 665 667 635 674 679
refl 661
law 681
subst 664 660 635 680 682
+ 588 1
+ 81 459
= 684 685
spec 530 76 531
spec 686 629 687
subst 633 661 636 683 688
subst 633 636 586 659 689
+ 584 85
+ 588 208
= 692 684
= 208 1
+ 236 233
+ 1 258
= 297 696
spec 15 236 111
spec 697 233 698
+ 236 84
+ 258 83
= 701 297
= 77 234
spec 57 74 111
spec 703 1 704
refl 700
law 706
subst 702 84 233 705 707
+ 1 83
= 208 709
* 1 112
= 113 711
spec 57 76 111
spec 712 5 713
refl 85
law 715
subst 710 83 236 714 716
subst 694 700 695 708 717
subst 694 695 629 699 718
refl 691
law 720
subst 693 85 629 719 721
+ 1 208
= 209 723
spec 461 82 462
refl 100
law 726
subst 724 99 584 725 727
subst 628 691 630 722 728
subst 628 630 586 690 729
refl 101
law 731
subst 627 100 586 730 732
subst 583 587 252 626 733
refl 170
law 735
subst 582 101 252 734 736
subst 577 578 0 580 737
refl 573
law 739
subst 576 170 0 738 740
+ 1 224
= 225 742
= 223 1
* 256 45
* 267 45
= 746 1
* 234 45
* 255 45
+ 748 749
* 263 45
* 266 45
+ 751 752
= 753 1
+ 234 749
+ 263 752
= 756 293
= 752 1
* 235 45
* 254 45
+ 759 760
* 264 45
* 265 45
+ 762 763
= 764 1
+ 235 760
+ 264 763
= 767 295
= 763 1
* 17 45
* 253 45
+ 770 771
* 82 45
* 237 45
+ 773 774
= 775 1
+ 17 771
+ 82 774
= 778 344
= 774 1
* 73 45
* 74 45
+ 781 782
* 76 45
+ 782 784
= 785 1
+ 73 782
+ 74 784
= 788 405
spec 47 74 111
refl 787
law 791
subst 789 782 74 790 792
+ 1 784
= 785 794
spec 47 73 111
refl 783
law 797
subst 795 781 73 796 798
subst 786 787 253 793 799
* 237 1
+ 84 77
= 801 802
+ 76 5
* 804 1
+ 77 50
= 805 806
all 807
spec 71 73 111
spec 808 74 809
spec 803 45 810
subst 780 783 253 800 811
refl 777
law 813
subst 779 771 253 812 814
+ 1 774
= 775 816
spec 47 17 111
refl 772
law 819
subst 817 770 17 818 820
subst 776 777 254 815 821
* 265 1
* 82 1
+ 824 801
= 823 825
+ 81 5
* 827 1
* 81 1
+ 829 50
= 828 830
all 831
spec 71 17 111
spec 832 253 833
spec 826 45 834
subst 769 772 254 822 835
refl 766
law 837
subst 768 760 254 836 838
+ 1 763
= 764 840
spec 47 235 111
refl 761
law 843
subst 841 759 235 842 844
subst 765 766 255 839 845
* 266 1
* 264 1
+ 848 823
= 847 849
* 82 112
+ 851 5
* 852 1
* 851 1
+ 854 50
= 853 855
all 856
spec 71 235 111
spec 857 254 858
spec 850 45 859
subst 758 761 255 846 860
refl 755
law 862
subst 757 749 255 861 863
+ 1 752
= 753 865
spec 47 234 111
refl 750
law 868
subst 866 748 234 867 869
subst 754 755 256 864 870
* 267 1
* 263 1
+ 873 847
= 872 874
* 17 128
+ 876 5
* 877 1
* 876 1
+ 879 50
= 878 880
all 881
spec 71 234 111
spec 882 255 883
spec 875 45 884
subst 747 750 256 871 885
= 223 46
= 215 1
+ 17 74
+ 235 889
+ 234 890
+ 73 891
+ 264 584
+ 263 893
+ 74 894
= 895 1
+ 73 890
+ 234 897
+ 74 893
+ 263 899
= 900 293
= 899 1
+ 73 889
+ 235 903
+ 74 584
+ 264 905
= 906 295
+ 74 344
+ 82 405
= 908 909
+ 76 8
+ 76 1
+ 5 912
= 911 913
all 914
spec 34 73 111
spec 915 17 916
spec 910 74 917
refl 904
law 919
subst 907 903 254 918 920
+ 74 295
+ 264 405
= 922 923
spec 915 235 916
spec 924 889 925
subst 902 904 255 921 926
refl 898
law 928
subst 901 897 255 927 929
+ 74 293
+ 263 405
= 931 932
spec 915 234 916
spec 933 890 934
subst 896 898 256 930 935
= 215 405
= 214 1
+ 234 235
+ 889 939
+ 263 264
+ 584 941
= 942 1
+ 235 74
+ 234 944
+ 17 945
+ 264 76
+ 263 947
+ 82 948
= 949 1
+ 17 944
+ 234 951
+ 82 947
+ 263 953
= 954 293
+ 82 295
+ 264 344
= 956 957
+ 81 8
+ 5 346
= 959 960
all 961
spec 34 17 111
spec 962 235 963
spec 958 74 964
refl 952
law 966
subst 955 951 890 965 967
+ 82 293
+ 263 344
= 969 970
spec 962 234 963
spec 971 944 972
subst 950 952 891 968 973
+ 74 939
+ 17 975
+ 76 941
+ 82 977
= 978 344
= 977 1
+ 74 235
+ 234 981
+ 76 264
+ 263 983
= 984 293
+ 1 76
= 912 986
spec 15 74 111
spec 987 235 988
refl 982
law 990
subst 985 981 944 989 991
+ 76 293
+ 263 912
= 993 994
+ 112 8
+ 5 459
= 996 997
all 998
spec 34 74 111
spec 999 234 1000
spec 995 235 1001
subst 980 982 945 992 1002
refl 976
law 1004
subst 979 975 945 1003 1005
+ 584 1
+ 82 912
= 1007 1008
+ 827 1
= 1010 959
all 1011
spec 23 17 111
spec 1012 74 1013
spec 1009 939 1014
subst 943 976 946 1006 1015
subst 943 946 891 974 1016
+ 889 78
+ 584 213
= 1019 1007
= 213 1
+ 235 234
+ 1 264
= 295 1023
spec 15 235 111
spec 1024 234 1025
+ 235 77
+ 264 117
= 1028 295
spec 712 1 713
refl 1027
law 1031
subst 1029 77 234 1030 1032
+ 1 117
= 213 1034
spec 703 5 704
refl 78
law 1037
subst 1035 75 235 1036 1038
subst 1021 1027 1022 1033 1039
subst 1021 1022 939 1026 1040
refl 1018
law 1042
subst 1020 78 939 1041 1043
+ 1 213
= 214 1045
spec 987 17 988
refl 97
law 1048
subst 1046 96 889 1047 1049
subst 938 1018 940 1044 1050
subst 938 940 891 1017 1051
refl 98
law 1053
subst 937 97 891 1052 1054
subst 888 892 256 936 1055
refl 169
law 1057
subst 887 98 256 1056 1058
subst 744 745 256 886 1059
subst 743 169 256 1060 228
subst 569 573 570 741 1061
subst 569 570 256 572 1062
refl 566
law 1064
subst 568 171 256 1063 1065
+ 1 225
= 246 1067
= 185 1
= 185 350
= 184 1
= 184 346
= 183 1
+ 634 233
+ 637 236
= 1075 1
+ 233 76
+ 236 1077
+ 258 274
+ 236 297
= 1079 1080
spec 305 233 306
spec 1081 76 1082
+ 76 233
+ 236 1084
+ 112 236
+ 258 1086
= 1087 297
spec 461 233 462
refl 1085
law 1090
subst 1088 1084 1077 1089 1091
+ 637 1
+ 258 459
= 1093 1094
spec 545 76 546
spec 1095 233 1096
subst 1076 1085 1078 1092 1097
subst 1076 1078 635 1083 1098
+ 634 84
+ 637 83
= 1101 1093
refl 1100
law 1103
subst 1102 84 233 705 1104
= 183 709
= 149 1
+ 784 83
* 112 45
+ 1109 207
= 1110 1
+ 76 83
+ 112 207
= 1113 459
refl 1112
law 1115
subst 1114 83 236 714 1116
+ 1 207
= 1110 1118
spec 47 76 111
refl 1108
law 1121
subst 1119 784 76 1120 1122
subst 1111 1112 666 1117 1123
+ 45 1
* 112 1125
+ 1109 113
= 1126 1127
* 128 8
+ 133 129
= 1129 1130
all 1131
spec 65 76 111
spec 1132 45 1133
spec 1128 5 1134
subst 1107 1108 666 1124 1135
subst 1107 666 634 671 1136
refl 164
law 1138
subst 1106 163 634 1137 1139
subst 1073 1100 1074 1105 1140
subst 1073 1074 635 1099 1141
refl 165
law 1143
subst 1072 164 635 1142 1144
subst 1071 636 586 659 1145
refl 166
law 1147
subst 1070 165 586 1146 1148
subst 1069 587 252 626 1149
refl 220
law 1151
subst 1068 166 252 1150 1152
subst 248 566 257 1066 1153
subst 248 257 245 565 1154
subst 247 220 245 1155 1152
+ 256 252
+ 267 262
= 1158 1
+ 233 243
+ 234 1160
+ 263 274
+ 236 293
= 1162 1163
+ 876 8
+ 876 1
+ 5 1166
= 1165 1167
all 1168
spec 34 234 111
spec 1169 233 1170
spec 1164 243 1171
+ 255 252
+ 234 1173
+ 266 262
+ 263 1175
= 1176 293
= 1175 1
+ 233 242
+ 235 1179
+ 264 274
+ 236 295
= 1181 1182
+ 851 8
+ 851 1
+ 5 1185
= 1184 1186
all 1187
spec 34 235 111
spec 1188 233 1189
spec 1183 242 1190
+ 254 252
+ 235 1192
+ 265 262
+ 264 1194
= 1195 295
= 1194 1
+ 236 240
+ 233 1198
+ 17 1199
+ 258 283
+ 236 1201
+ 82 1202
= 1203 1
+ 17 1198
+ 233 1205
+ 82 1201
+ 236 1207
= 1208 274
+ 82 297
+ 258 344
= 1210 1211
spec 962 236 963
spec 1212 240 1213
refl 1206
law 1215
subst 1209 1205 242 1214 1216
+ 82 274
+ 236 344
= 1218 1219
spec 962 233 963
spec 1220 1198 1221
subst 1204 1206 1179 1217 1222
+ 253 252
+ 17 1224
+ 237 262
+ 82 1226
= 1227 344
= 1226 1
+ 81 237
+ 82 1230
+ 236 1231
+ 233 1232
+ 73 1233
+ 73 280
+ 81 1235
+ 258 1236
+ 236 1237
+ 74 1238
= 1239 1
+ 73 1232
+ 233 1241
+ 74 1237
+ 236 1243
= 1244 274
= 1243 1
+ 73 1231
+ 236 1247
+ 74 1236
+ 258 1249
= 1250 297
= 1249 1
+ 73 1230
+ 82 1253
+ 74 1235
+ 81 1255
= 1256 346
+ 74 350
+ 73 405
= 1258 1259
spec 915 81 916
spec 1260 237 1261
refl 1254
law 1263
subst 1257 1253 239 1262 1264
+ 74 346
+ 81 405
= 1266 1267
spec 915 82 916
spec 1268 1230 1269
subst 1252 1254 240 1265 1270
refl 1248
law 1272
subst 1251 1247 240 1271 1273
+ 74 297
+ 258 405
= 1275 1276
spec 915 236 916
spec 1277 1231 1278
subst 1246 1248 1198 1274 1279
refl 1242
law 1281
subst 1245 1241 1198 1280 1282
+ 74 274
+ 236 405
= 1284 1285
spec 915 233 916
spec 1286 1232 1287
subst 1240 1242 1199 1283 1288
+ 74 252
+ 73 1290
+ 76 262
+ 74 1292
= 1293 405
= 1292 1
+ 74 251
+ 233 1296
+ 76 261
+ 236 1298
= 1299 274
= 1298 1
+ 74 250
+ 236 1302
+ 76 260
+ 258 1304
= 1305 297
= 1304 1
+ 74 249
+ 82 1308
+ 76 259
+ 81 1310
= 1311 346
+ 76 350
+ 73 912
= 1313 1314
spec 999 81 1000
spec 1315 76 1316
refl 1309
law 1318
subst 1312 1308 1230 1317 1319
+ 76 346
+ 81 912
= 1321 1322
spec 999 82 1000
spec 1323 249 1324
subst 1307 1309 1231 1320 1325
refl 1303
law 1327
subst 1306 1302 1231 1326 1328
+ 76 297
+ 258 912
= 1330 1331
spec 999 236 1000
spec 1332 250 1333
subst 1301 1303 1232 1329 1334
refl 1297
law 1336
subst 1300 1296 1232 1335 1337
+ 76 274
+ 236 912
= 1339 1340
spec 999 233 1000
spec 1341 251 1342
subst 1295 1297 1233 1338 1343
refl 1291
law 1345
subst 1294 1290 1233 1344 1346
+ 237 1
+ 74 912
= 1348 1349
+ 804 1
= 1351 911
all 1352
spec 23 73 111
spec 1353 74 1354
spec 1350 252 1355
subst 1229 1291 1234 1347 1356
subst 1229 1234 1199 1289 1357
refl 1225
law 1359
subst 1228 1224 1199 1358 1360
+ 265 1
+ 82 1348
= 1362 1363
spec 1012 253 1013
spec 1364 252 1365
subst 1197 1225 1200 1361 1366
subst 1197 1200 1179 1223 1367
refl 1193
law 1369
subst 1196 1192 1179 1368 1370
+ 266 1
+ 264 1362
= 1372 1373
+ 852 1
= 1375 1184
all 1376
spec 23 235 111
spec 1377 254 1378
spec 1374 252 1379
subst 1178 1193 1180 1371 1380
subst 1178 1180 1160 1191 1381
refl 1174
law 1383
subst 1177 1173 1160 1382 1384
+ 263 1372
= 575 1386
+ 877 1
= 1388 1165
all 1389
spec 23 234 111
spec 1390 255 1391
spec 1387 252 1392
subst 1159 1174 1161 1385 1393
subst 1159 1161 245 1172 1394
+ 256 174
+ 267 217
= 1397 575
= 217 1
+ 252 0
add0 252
law 1401
+ 252 173
+ 262 216
= 1404 554
= 216 1
* 256 0
mul0 256
law 1408
= 216 581
refl 173
law 1411
subst 1410 98 256 1056 1412
subst 1406 1407 0 1409 1413
refl 1403
law 1415
subst 1405 173 0 1414 1416
+ 1 216
= 217 1418
= 211 1
* 252 45
* 262 45
= 1422 1
* 233 45
* 251 45
+ 1424 1425
* 236 45
* 261 45
+ 1427 1428
= 1429 1
+ 233 1425
+ 236 1428
= 1432 274
= 1428 1
* 250 45
+ 1427 1435
* 258 45
* 260 45
+ 1437 1438
= 1439 1
+ 236 1435
+ 258 1438
= 1442 297
= 1438 1
* 249 45
+ 773 1445
* 81 45
* 259 45
+ 1447 1448
= 1449 1
+ 82 1445
+ 81 1448
= 1452 346
= 1448 1
+ 1447 784
+ 781 1109
= 1456 1
+ 81 784
+ 73 1109
= 1459 350
refl 1458
law 1461
subst 1460 784 76 1120 1462
+ 1 1109
= 1456 1464
spec 47 81 111
refl 1455
law 1467
subst 1465 1447 81 1466 1468
subst 1457 1458 249 1463 1469
* 259 1
* 73 1
+ 1472 113
= 1471 1473
* 512 1
+ 84 50
= 1475 1476
all 1477
spec 71 81 111
spec 1478 76 1479
spec 1474 45 1480
subst 1454 1455 249 1470 1481
refl 1451
law 1483
subst 1453 1445 249 1482 1484
+ 1 1448
= 1449 1486
spec 47 82 111
refl 1446
law 1489
subst 1487 773 82 1488 1490
subst 1450 1451 250 1485 1491
* 260 1
+ 829 1471
= 1493 1494
* 527 1
+ 1472 50
= 1496 1497
all 1498
spec 71 82 111
spec 1499 249 1500
spec 1495 45 1501
subst 1444 1446 250 1492 1502
refl 1441
law 1504
subst 1443 1435 250 1503 1505
+ 1 1438
= 1439 1507
spec 47 236 111
refl 1436
law 1510
subst 1508 1427 236 1509 1511
subst 1440 1441 251 1506 1512
* 261 1
* 258 1
+ 1515 1493
= 1514 1516
* 542 1
* 300 1
+ 1519 50
= 1518 1520
all 1521
spec 71 236 111
spec 1522 250 1523
spec 1517 45 1524
subst 1434 1436 251 1513 1525
refl 1431
law 1527
subst 1433 1425 251 1526 1528
+ 1 1428
= 1429 1530
spec 47 233 111
refl 1426
law 1533
subst 1531 1424 233 1532 1534
subst 1430 1431 252 1529 1535
* 262 1
* 236 1
+ 1538 1514
= 1537 1539
* 557 1
+ 1515 50
= 1541 1542
all 1543
spec 71 233 111
spec 1544 251 1545
spec 1540 45 1546
subst 1423 1426 252 1536 1547
= 211 46
refl 172
law 1550
subst 1549 101 252 734 1551
subst 1420 1421 252 1548 1552
refl 174
law 1554
subst 1419 172 252 1553 1555
subst 1399 1403 1400 1417 1556
subst 1399 1400 252 1402 1557
refl 1396
law 1559
subst 1398 174 252 1558 1560
+ 1 217
= 218 1562
= 181 1
= 181 405
= 180 1
= 180 344
= 179 1
+ 944 234
+ 947 263
= 1570 1
+ 234 74
+ 235 1572
+ 264 293
+ 263 295
= 1574 1575
spec 1188 234 1189
spec 1576 74 1577
+ 74 234
+ 235 1579
+ 76 263
+ 264 1581
= 1582 295
spec 987 234 988
refl 1580
law 1585
subst 1583 1579 1572 1584 1586
+ 947 1
+ 264 912
= 1588 1589
spec 1377 74 1378
spec 1590 234 1591
subst 1571 1580 1573 1587 1592
subst 1571 1573 945 1578 1593
+ 944 77
+ 947 117
= 1596 1588
refl 1595
law 1598
subst 1597 77 234 1030 1599
= 179 1034
= 145 1
+ 782 75
+ 784 212
= 1604 1
+ 74 75
+ 76 212
= 1607 912
refl 1606
law 1609
subst 1608 75 235 1036 1610
+ 1 212
= 1604 1612
refl 1603
law 1614
subst 1613 782 74 790 1615
subst 1605 1606 981 1611 1616
* 76 1125
+ 784 77
= 1618 1619
* 112 8
+ 117 113
= 1621 1622
all 1623
spec 65 74 111
spec 1624 45 1625
spec 1620 5 1626
subst 1602 1603 981 1617 1627
subst 1602 981 944 989 1628
refl 160
law 1630
subst 1601 159 944 1629 1631
subst 1568 1595 1569 1600 1632
subst 1568 1569 945 1594 1633
refl 161
law 1635
subst 1567 160 945 1634 1636
subst 1566 946 891 974 1637
refl 162
law 1639
subst 1565 161 891 1638 1640
subst 1564 892 256 936 1641
refl 176
law 1643
subst 1563 162 256 1642 1644
subst 219 1396 1157 1561 1645
subst 219 1157 245 1395 1646
subst 219 245 220 1156 1647
subst 219 220 177 232 1648
mp 178 205 1649
intro 1650
+ 46 224
+ 211 581
= 1652 1653
= 1 215
subst 1655 98 101 111 1054
+ 172 170
refl 1657
law 1658
subst 1654 101 98 1656 1659
mp 175 1651 1660
mp 167 168 1661
intro 1662
mp 156 158 1663
intro 1664
mp 143 111 1665
intro 1666
gen 1667
mp 104 111 1668
intro 1669
dne 1670
mp 127 111 1671
intro 1672
gen 1673
mp 107 111 1674
intro 1675
dne 1676
intro 1677
mp 110 111 1678
+ 99 114
+ 74 1680
+ 206 118
+ 73 1682
= 1681 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
+ 206 130
+ 76 1691
+ 128 73
+ 1693 134
+ 74 1694
= 1692 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
+ 212 113
+ 99 1703
+ 74 1704
+ 207 77
+ 206 1706
+ 73 1707
= 1705 1708
imp 1709 89
all 1710
imp 1711 89
spec 1700 5 111
+ 75 1618
+ 96 1714
+ 73 1715
* 74 1125
+ 83 1717
+ 99 1718
+ 81 1719
= 1716 1720
spec 1710 1125 111
* 80 45
* 87 0
+ 1723 1724
* 87 45
* 80 0
+ 1726 1727
= 1725 1728
+ 1716 1728
+ 1720 1728
= 1730 1731
* 112 157
+ 212 1733
+ 99 1734
+ 74 1735
+ 1736 1
+ 207 163
+ 206 1738
+ 73 1739
+ 1740 1
= 1737 1741
= 1736 1740
imp 1742 1743
* 112 82
* 128 144
+ 1745 1746
+ 206 1747
+ 76 1748
+ 1749 1
= 1750 8
= 1749 5
imp 1751 1752
all 1753
spec 40 1716 111
spec 1754 1720 1755
spec 1744 1728 1756
mp 1732 1757 111
intro 1758
+ 81 208
+ 73 1760
* 1761 45
+ 82 213
+ 74 1763
* 1764 0
+ 1762 1765
+ 1736 1766
= 1767 1
+ 1720 1725
+ 1740 1766
= 1741 1770
* 1764 45
* 1761 0
+ 1772 1773
= 1 1774
refl 1725
law 1776
subst 1775 1725 1728 111 1777
refl 1731
law 1779
subst 1771 1728 1725 1778 1780
+ 1740 1774
= 1 1782
= 1782 1
+ 17 73
+ 235 1785
+ 234 1786
+ 1233 1787
+ 82 74
+ 264 1789
+ 263 1790
+ 1238 1791
= 1792 1
+ 1232 1787
+ 233 1794
+ 1237 1791
+ 236 1796
= 1797 274
= 1796 1
+ 1231 1787
+ 236 1800
+ 1236 1791
+ 258 1802
= 1803 297
= 1802 1
+ 1230 1787
+ 82 1806
+ 1235 1791
+ 81 1808
= 1809 346
= 1808 1
+ 237 1787
+ 81 1812
+ 280 1791
+ 73 1814
= 1815 350
= 1814 1
+ 73 76
+ 17 1818
+ 235 1819
+ 234 1820
+ 74 1821
+ 74 112
+ 82 1823
+ 264 1824
+ 263 1825
+ 76 1826
= 1827 1
+ 74 1820
+ 234 1829
+ 76 1825
+ 263 1831
= 1832 293
= 1831 1
+ 74 1819
+ 235 1835
+ 76 1824
+ 264 1837
= 1838 295
= 1837 1
+ 74 1818
+ 17 1841
+ 76 1823
+ 82 1843
= 1844 344
+ 76 405
= 1846 1349
spec 999 73 1000
spec 1847 76 1848
refl 1842
law 1850
subst 1845 1841 238 1849 1851
+ 76 344
= 1853 1008
spec 999 17 1000
spec 1854 1818 1855
subst 1840 1842 381 1852 1856
refl 1836
law 1858
subst 1839 1835 381 1857 1859
+ 76 295
= 1861 1589
spec 999 235 1000
spec 1862 1819 1863
subst 1834 1836 382 1860 1864
refl 1830
law 1866
subst 1833 1829 382 1865 1867
spec 995 1820 1001
subst 1828 1830 383 1868 1869
+ 76 1787
+ 74 1871
+ 112 1791
+ 76 1873
= 1874 912
= 1873 1
+ 76 1786
+ 234 1877
+ 112 1790
+ 263 1879
= 1880 293
= 1879 1
+ 76 1785
+ 235 1883
+ 112 1789
+ 264 1885
= 1886 295
= 1885 1
+ 76 73
+ 17 1889
+ 112 74
+ 82 1891
= 1892 344
spec 461 73 462
refl 1890
law 1895
subst 1893 1889 1818 1894 1896
spec 484 73 485
subst 1888 1890 1819 1897 1898
refl 1884
law 1900
subst 1887 1883 1819 1899 1901
spec 493 1785 494
subst 1882 1884 1820 1902 1903
refl 1878
law 1905
subst 1881 1877 1820 1904 1906
spec 502 1786 503
subst 1876 1878 1821 1907 1908
refl 1872
law 1910
subst 1875 1871 1821 1909 1911
+ 280 1
+ 76 459
= 1913 1914
+ 112 5
+ 1916 1
= 1917 996
all 1918
spec 23 74 111
spec 1919 76 1920
spec 1915 1787 1921
subst 1817 1872 1822 1912 1922
subst 1817 1822 383 1870 1923
refl 1813
law 1925
subst 1816 1812 383 1924 1926
+ 1235 1
+ 73 1913
= 1928 1929
spec 515 237 516
spec 1930 1787 1931
subst 1811 1813 384 1927 1932
subst 1811 384 326 429 1933
refl 1807
law 1935
subst 1810 1806 326 1934 1936
+ 1236 1
+ 81 1928
= 1938 1939
spec 530 1230 531
spec 1940 1787 1941
subst 1805 1807 327 1937 1942
subst 1805 327 278 374 1943
refl 1801
law 1945
subst 1804 1800 278 1944 1946
+ 1237 1
+ 258 1938
= 1948 1949
spec 545 1231 546
spec 1950 1787 1951
subst 1799 1801 279 1947 1952
subst 1799 279 244 317 1953
refl 1795
law 1955
subst 1798 1794 244 1954 1956
+ 1238 1
+ 236 1948
= 1958 1959
spec 561 1232 562
spec 1960 1787 1961
subst 1793 1795 245 1957 1962
+ 1233 1725
+ 1238 1774
= 1965 1958
= 1774 1
+ 1787 0
add0 1787
law 1969
+ 1787 1724
+ 1791 1773
+ 1791 1
= 1972 1973
= 1773 1
+ 82 81
+ 236 1976
+ 233 1977
* 1978 0
mul0 1978
law 1980
= 1773 581
= 1761 1
+ 236 82
+ 233 1984
+ 81 1985
+ 258 81
+ 236 1987
+ 73 1988
= 1989 1
+ 81 1984
+ 233 1991
+ 73 1987
+ 236 1993
= 1994 274
= 1993 1
+ 81 82
+ 236 1997
+ 73 81
+ 258 1999
= 2000 297
+ 1 73
= 350 2002
spec 15 81 111
spec 2003 82 2004
refl 1998
law 2006
subst 2001 1997 1976 2005 2007
spec 614 82 615
subst 1996 1998 1977 2008 2009
refl 1992
law 2011
subst 1995 1991 1977 2010 2012
spec 623 1984 624
subst 1990 1992 1978 2013 2014
= 1761 350
= 1760 1
+ 82 629
+ 81 631
= 2019 1
+ 82 236
+ 233 2021
+ 81 258
+ 236 2023
= 2024 274
+ 1 81
= 346 2026
spec 15 82 111
spec 2027 236 2028
refl 2022
law 2030
subst 2025 2021 1984 2029 2031
spec 656 236 657
subst 2020 2022 1985 2032 2033
= 1760 346
refl 86
law 2036
subst 2035 85 629 719 2037
subst 2017 2018 1985 2034 2038
refl 87
law 2040
subst 2016 86 1985 2039 2041
subst 1983 1986 1978 2015 2042
refl 1724
law 2044
subst 1982 87 1978 2043 2045
subst 1975 1979 0 1981 2046
refl 1971
law 2048
subst 1974 1724 0 2047 2049
+ 1 1773
= 1774 2051
= 1772 1
* 1787 45
* 1791 45
= 2055 1
* 1786 45
+ 748 2057
* 1790 45
+ 751 2059
= 2060 1
+ 234 2057
+ 263 2059
= 2063 293
= 2059 1
* 1785 45
+ 759 2066
* 1789 45
+ 762 2068
= 2069 1
+ 235 2066
+ 264 2068
= 2072 295
= 2068 1
+ 770 781
+ 773 782
= 2076 1
+ 17 781
+ 82 782
= 2079 344
refl 2078
law 2081
subst 2080 781 73 796 2082
+ 1 782
= 2076 2084
refl 2075
law 2086
subst 2085 770 17 818 2087
subst 2077 2078 1785 2083 2088
* 1789 1
+ 824 84
= 2090 2091
spec 832 73 833
spec 2092 45 2093
subst 2074 2075 1785 2089 2094
refl 2071
law 2096
subst 2073 2066 1785 2095 2097
+ 1 2068
= 2069 2099
refl 2067
law 2101
subst 2100 759 235 842 2102
subst 2070 2071 1786 2098 2103
* 1790 1
+ 848 2090
= 2105 2106
spec 857 1785 858
spec 2107 45 2108
subst 2065 2067 1786 2104 2109
refl 2062
law 2111
subst 2064 2057 1786 2110 2112
+ 1 2059
= 2060 2114
refl 2058
law 2116
subst 2115 748 234 867 2117
subst 2061 2062 1787 2113 2118
* 1791 1
+ 873 2105
= 2120 2121
spec 882 1786 883
spec 2122 45 2123
subst 2056 2058 1787 2119 2124
= 1772 46
= 1764 1
+ 235 17
+ 234 2128
+ 73 2129
+ 264 82
+ 263 2131
+ 74 2132
= 2133 1
+ 73 2128
+ 234 2135
+ 74 2131
+ 263 2137
= 2138 293
= 2137 1
+ 73 17
+ 235 2141
+ 74 82
+ 264 2143
= 2144 295
+ 1 74
= 405 2146
spec 15 73 111
spec 2147 17 2148
refl 2142
law 2150
subst 2145 2141 1785 2149 2151
spec 924 17 925
subst 2140 2142 1786 2152 2153
refl 2136
law 2155
subst 2139 2135 1786 2154 2156
spec 933 2128 934
subst 2134 2136 1787 2157 2158
= 1764 405
= 1763 1
+ 17 939
+ 82 941
= 2163 1
+ 17 235
+ 234 2165
+ 82 264
+ 263 2167
= 2168 293
+ 1 82
= 344 2170
spec 15 17 111
spec 2171 235 2172
refl 2166
law 2174
subst 2169 2165 2128 2173 2175
spec 971 235 972
subst 2164 2166 2129 2176 2177
= 1763 344
refl 79
law 2180
subst 2179 78 939 1041 2181
subst 2161 2162 2129 2178 2182
refl 80
law 2184
subst 2160 79 2129 2183 2185
subst 2127 2130 1787 2159 2186
refl 1723
law 2188
subst 2126 80 1787 2187 2189
subst 2053 2054 1787 2125 2190
subst 2052 1723 1787 2191 1777
subst 1967 1971 1968 2050 2192
subst 1967 1968 1787 1970 2193
refl 1964
law 2195
subst 1966 1725 1787 2194 2196
+ 1 1774
= 1782 2198
= 1740 1
+ 236 265
+ 233 2201
+ 81 2202
+ 81 280
+ 258 2204
+ 236 2205
+ 73 2206
= 2207 1
+ 81 2201
+ 233 2209
+ 73 2205
+ 236 2211
= 2212 274
= 2211 1
+ 81 265
+ 236 2215
+ 73 2204
+ 258 2217
= 2218 297
spec 606 237 607
refl 2216
law 2221
subst 2219 2215 1231 2220 2222
spec 614 265 615
subst 2214 2216 1232 2223 2224
refl 2210
law 2226
subst 2213 2209 1232 2225 2227
spec 623 2201 624
subst 2208 2210 1233 2228 2229
= 1740 350
= 1739 1
+ 236 74
+ 233 2233
+ 584 2234
+ 258 76
+ 236 2236
+ 588 2237
= 2238 1
+ 236 237
+ 233 2240
+ 82 2241
+ 258 280
+ 236 2243
+ 81 2244
= 2245 1
+ 82 2240
+ 233 2247
+ 81 2243
+ 236 2249
= 2250 274
spec 648 237 649
refl 2248
law 2253
subst 2251 2247 2201 2252 2254
spec 656 2240 657
subst 2246 2248 2202 2255 2256
+ 76 2234
+ 82 2258
+ 112 2237
+ 81 2260
= 2261 346
= 2260 1
+ 76 2233
+ 233 2264
+ 112 2236
+ 236 2266
= 2267 274
= 2266 1
+ 236 454
+ 258 456
= 2271 297
refl 2270
law 2273
subst 2272 454 237 463 2274
+ 112 297
= 2276 1094
spec 474 236 475
spec 2277 74 2278
subst 2269 2270 2240 2275 2279
refl 2265
law 2281
subst 2268 2264 2240 2280 2282
spec 677 2233 678
subst 2263 2265 2241 2283 2284
refl 2259
law 2286
subst 2262 2258 2241 2285 2287
spec 686 2234 687
subst 2239 2259 2242 2288 2289
subst 2239 2242 2202 2257 2290
+ 584 1718
+ 588 1738
= 2293 684
= 1738 1
+ 233 74
+ 236 2296
spec 1081 74 1082
+ 236 1717
+ 258 163
= 2300 297
= 163 1
+ 74 233
spec 987 233 988
+ 782 84
= 1108 1
+ 74 84
= 1112 912
refl 2307
law 2309
subst 2308 84 233 705 2310
= 1108 709
refl 2305
law 2313
subst 2312 782 74 790 2314
subst 2306 2307 2303 2311 2315
spec 1620 1 1626
subst 2302 2305 2303 2316 2317
subst 2302 2303 2296 2304 2318
refl 2299
law 2320
subst 2301 1717 2296 2319 2321
+ 1 163
= 1738 2323
refl 1718
law 2325
subst 2324 83 236 714 2326
subst 2295 2299 2297 2322 2327
subst 2295 2297 2234 2298 2328
refl 2292
law 2330
subst 2294 1718 2234 2329 2331
+ 1 1738
= 1739 2333
refl 1719
law 2335
subst 2334 99 584 725 2336
subst 2232 2292 2235 2332 2337
subst 2232 2235 2202 2291 2338
refl 1720
law 2340
subst 2231 1719 2202 2339 2341
subst 2200 2203 1233 2230 2342
refl 1769
law 2344
subst 2199 1720 1233 2343 2345
subst 1784 1964 1788 2197 2346
subst 1784 1788 245 1963 2347
subst 1783 1769 245 2348 2345
+ 383 1978
+ 81 73
+ 258 2351
+ 236 2352
+ 387 2353
= 2354 1
+ 382 1978
+ 234 2356
+ 386 2353
+ 263 2358
= 2359 293
= 2358 1
+ 381 1978
+ 235 2362
+ 385 2353
+ 264 2364
= 2365 295
= 2364 1
+ 238 1978
+ 17 2368
+ 281 2353
+ 82 2370
= 2371 344
= 2370 1
+ 237 1978
+ 73 2374
+ 280 2353
+ 74 2376
= 2377 405
= 2376 1
+ 76 1978
+ 74 2380
+ 112 2353
+ 76 2382
= 2383 912
= 2382 1
+ 76 1977
+ 233 2386
+ 112 2352
+ 236 2388
= 2389 274
= 2388 1
+ 76 1976
+ 236 2392
+ 112 2351
+ 258 2394
= 2395 297
= 2394 1
+ 76 81
+ 82 2398
+ 112 73
+ 81 2400
= 2401 346
spec 461 81 462
refl 2399
law 2404
subst 2402 2398 249 2403 2405
+ 112 346
= 2407 685
spec 474 82 475
spec 2408 81 2409
subst 2397 2399 250 2406 2410
refl 2393
law 2412
subst 2396 2392 250 2411 2413
spec 2277 1976 2278
subst 2391 2393 251 2414 2415
refl 2387
law 2417
subst 2390 2386 251 2416 2418
spec 677 1977 678
subst 2385 2387 252 2419 2420
refl 2381
law 2422
subst 2384 2380 252 2421 2423
spec 1915 1978 1921
subst 2379 2381 1290 2424 2425
subst 2379 1290 1233 1344 2426
refl 2375
law 2428
subst 2378 2374 1233 2427 2429
+ 281 1
+ 74 1913
= 2431 2432
spec 1353 237 1354
spec 2433 1978 2434
subst 2373 2375 1234 2430 2435
subst 2373 1234 1199 1289 2436
refl 2369
law 2438
subst 2372 2368 1199 2437 2439
+ 385 1
+ 82 2431
= 2441 2442
spec 1012 238 1013
spec 2443 1978 2444
subst 2367 2369 1200 2440 2445
subst 2367 1200 1179 1223 2446
refl 2363
law 2448
subst 2366 2362 1179 2447 2449
+ 386 1
+ 264 2441
= 2451 2452
spec 1377 381 1378
spec 2453 1978 2454
subst 2361 2363 1180 2450 2455
subst 2361 1180 1160 1191 2456
refl 2357
law 2458
subst 2360 2356 1160 2457 2459
+ 387 1
+ 263 2451
= 2461 2462
spec 1390 382 1391
spec 2463 1978 2464
subst 2355 2357 1161 2460 2465
subst 2355 1161 245 1172 2466
+ 383 1728
+ 387 1766
= 2469 2461
= 1766 1
+ 1978 0
add0 1978
law 2473
+ 1978 1727
+ 2353 1765
+ 2353 1
= 2476 2477
= 1765 1
* 1787 0
mul0 1787
law 2481
= 1765 581
refl 1727
law 2484
subst 2483 80 1787 2187 2485
subst 2479 2480 0 2482 2486
refl 2475
law 2488
subst 2478 1727 0 2487 2489
+ 1 1765
= 1766 2491
= 1762 1
* 1978 45
* 2353 45
= 2495 1
* 1977 45
+ 1424 2497
* 2352 45
+ 1427 2499
= 2500 1
+ 233 2497
+ 236 2499
= 2503 274
= 2499 1
* 1976 45
+ 1427 2506
* 2351 45
+ 1437 2508
= 2509 1
+ 236 2506
+ 258 2508
= 2512 297
= 2508 1
+ 773 1447
+ 1447 781
= 2516 1
+ 82 1447
+ 81 781
= 2519 346
refl 2518
law 2521
subst 2520 1447 81 1466 2522
+ 1 781
= 2516 2524
refl 2515
law 2526
subst 2525 773 82 1488 2527
subst 2517 2518 1976 2523 2528
* 2351 1
+ 829 1472
= 2530 2531
spec 1499 81 1500
spec 2532 45 2533
subst 2514 2515 1976 2529 2534
refl 2511
law 2536
subst 2513 2506 1976 2535 2537
+ 1 2508
= 2509 2539
refl 2507
law 2541
subst 2540 1427 236 1509 2542
subst 2510 2511 1977 2538 2543
* 2352 1
+ 1515 2530
= 2545 2546
spec 1522 1976 1523
spec 2547 45 2548
subst 2505 2507 1977 2544 2549
refl 2502
law 2551
subst 2504 2497 1977 2550 2552
+ 1 2499
= 2500 2554
refl 2498
law 2556
subst 2555 1424 233 1532 2557
subst 2501 2502 1978 2553 2558
* 2353 1
+ 1538 2545
= 2560 2561
spec 1544 1977 1545
spec 2562 45 2563
subst 2496 2498 1978 2559 2564
= 1762 46
refl 1726
law 2567
subst 2566 87 1978 2043 2568
subst 2493 2494 1978 2565 2569
refl 1728
law 2571
subst 2492 1726 1978 2570 2572
subst 2471 2475 2472 2490 2573
subst 2471 2472 1978 2474 2574
refl 2468
law 2576
subst 2470 1728 1978 2575 2577
+ 1 1766
= 1767 2579
= 1736 1
+ 17 237
+ 235 2582
+ 234 2583
+ 73 2584
+ 82 280
+ 264 2586
+ 263 2587
+ 74 2588
= 2589 1
+ 73 2583
+ 234 2591
+ 74 2587
+ 263 2593
= 2594 293
= 2593 1
+ 73 2582
+ 235 2597
+ 74 2586
+ 264 2599
= 2600 295
spec 910 237 917
refl 2598
law 2603
subst 2601 2597 381 2602 2604
spec 924 2582 925
subst 2596 2598 382 2605 2606
refl 2592
law 2608
subst 2595 2591 382 2607 2609
spec 933 2583 934
subst 2590 2592 383 2610 2611
= 1736 405
= 1735 1
+ 235 76
+ 234 2615
+ 889 2616
+ 264 112
+ 263 2618
+ 584 2619
= 2620 1
+ 235 237
+ 234 2622
+ 17 2623
+ 264 280
+ 263 2625
+ 82 2626
= 2627 1
+ 17 2622
+ 234 2629
+ 82 2625
+ 263 2631
= 2632 293
spec 958 237 964
refl 2630
law 2635
subst 2633 2629 2583 2634 2636
spec 971 2622 972
subst 2628 2630 2584 2637 2638
+ 74 2616
+ 17 2640
+ 76 2619
+ 82 2642
= 2643 344
= 2642 1
+ 74 2615
+ 234 2646
+ 76 2618
+ 263 2648
= 2649 293
spec 1862 76 1863
refl 2647
law 2652
subst 2650 2646 2622 2651 2653
spec 995 2615 1001
subst 2645 2647 2623 2654 2655
refl 2641
law 2657
subst 2644 2640 2623 2656 2658
spec 1009 2616 1014
subst 2621 2641 2624 2659 2660
subst 2621 2624 2584 2639 2661
+ 889 1714
+ 584 1734
= 2664 1007
= 1734 1
+ 234 76
+ 235 2667
spec 1576 76 1577
+ 235 1618
+ 264 1733
= 2671 295
= 1733 1
+ 76 234
spec 461 234 462
+ 1109 117
= 2676 1
+ 76 77
+ 112 117
= 2679 459
refl 2678
law 2681
subst 2680 77 234 1030 2682
= 2676 1034
refl 1619
law 2685
subst 2684 784 76 1120 2686
subst 2677 2678 2674 2683 2687
spec 1128 1 1134
subst 2673 1619 2674 2688 2689
subst 2673 2674 2667 2675 2690
refl 2670
law 2692
subst 2672 1618 2667 2691 2693
+ 1 1733
= 1734 2695
refl 1714
law 2697
subst 2696 75 235 1036 2698
subst 2666 2670 2668 2694 2699
subst 2666 2668 2616 2669 2700
refl 2663
law 2702
subst 2665 1714 2616 2701 2703
+ 1 1734
= 1735 2705
refl 1715
law 2707
subst 2706 96 889 1047 2708
subst 2614 2663 2617 2704 2709
subst 2614 2617 2584 2662 2710
refl 1716
law 2712
subst 2613 1715 2584 2711 2713
subst 2581 2585 383 2612 2714
refl 1730
law 2716
subst 2580 1716 383 2715 2717
subst 1768 2468 2350 2578 2718
subst 1768 2350 245 2467 2719
subst 1768 245 1769 2349 2720
subst 1768 1769 1731 1781 2721
mp 1732 1759 2722
intro 2723
+ 46 1773
+ 1762 581
= 2725 2726
= 1 1764
subst 2728 80 87 111 2185
+ 1726 1724
refl 2730
law 2731
subst 2727 87 80 2729 2732
mp 1729 2724 2733
mp 1721 1722 2734
intro 2735
mp 1712 1713 2736
intro 2737
mp 1702 111 2738
intro 2739
gen 2740
mp 91 111 2741
intro 2742
dne 2743
mp 1690 111 2744
intro 2745
gen 2746
mp 94 111 2747
intro 2748
dne 2749
intro 2750
mp 109 1679 2751
intro 2752
gen 2753
gen 2754
gen 2755
gen 2756
gen 2757
gen 2758
intro 2759
+ 82 17
* 2761 5
= 2762 1
* 1 18
* 5 2761
= 2765 1
* 1 17
+ 2767 55
* 5 82
* 5 17
+ 2769 2770
= 2771 1
+ 61 55
* 82 5
+ 2774 2770
+ 2774 1
= 2775 2776
spec 57 1 111
spec 56 5 2778
refl 2773
law 2780
subst 2777 55 50 2779 2781
+ 1 2770
= 2771 2783
spec 56 17 2778
refl 2768
law 2786
subst 2784 2767 61 2785 2787
subst 2772 2773 68 2782 2788
* 5 344
+ 2769 50
= 2790 2791
spec 65 1 111
spec 64 17 2793
spec 2792 5 2794
subst 2766 2768 68 2789 2795
* 2761 1
* 1 2761
= 2797 2798
spec 57 18 111
spec 2799 1 2800
subst 2763 2764 68 2796 2801
gen 2802
gen 2803
gen 2804
mp 72 2760 2805
intro 2806
s 1
+ 5 2808
* 17 2809
* 17 2808
+ 60 2811
= 2810 2812
imp 63 2813
all 2814
+ 1 0
* 5 2816
* 5 0
+ 50 2818
= 2817 2819
ind 63
+ 5 0
* 17 2822
= 2823 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 2827 2828
* 17 0
= 1 2830
mul0 5
law 2832
refl 2818
law 2834
subst 2831 2818 0 2833 2835
refl 2826
law 2837
subst 2829 0 2818 2836 2838
= 1 2827
add0 50
law 2841
subst 2840 2826 50 2842 2838
subst 2825 2826 2819 2839 2843
= 2823 61
add0 1
law 2846
refl 2817
law 2848
subst 2845 2816 1 2847 2849
subst 2824 50 2819 2844 2850
mp 2820 2821 2851
+ 17 6
* 82 2853
= 2854 1
* 17 9
s 18
* 82 2857
= 2858 1
+ 59 17
* 82 18
+ 2861 82
= 2862 1
+ 62 17
* 82 17
+ 2865 2774
+ 2866 82
= 2867 1
+ 61 17
+ 60 2869
+ 2774 82
+ 2865 2871
+ 2865 1
= 2872 2873
* 82 6
= 1 2875
mulS 17 1
law 2877
refl 2811
law 2879
subst 2876 2811 2869 2878 2880
refl 2870
law 2882
subst 2874 2869 2811 2881 2883
+ 2866 1
+ 2865 2776
= 2885 2886
* 81 82
+ 2888 5
+ 2889 1
+ 2888 8
= 2890 2891
all 2892
spec 23 60 111
spec 2893 61 2894
spec 2887 17 2895
subst 2868 2870 2812 2884 2896
= 2862 2170
refl 2860
law 2899
subst 2898 59 62 111 2900
subst 2863 2864 2812 2897 2901
mulS 17 8
law 2903
subst 2859 2860 2812 2902 2904
= 2854 824
addS 5 1
law 2907
refl 2810
law 2909
subst 2906 2809 9 2908 2910
subst 2855 2856 2812 2905 2911
intro 2912
gen 2913
mp 2815 2852 2914
gen 2915
gen 2916
mp 66 2807 2917
intro 2918
* 5 2808
* 2808 5
= 2920 2921
imp 56 2922
all 2923
= 581 42
ind 56
= 2818 1
* 0 5
= 1 2928
spec 43 1 111
refl 42
law 2931
subst 2929 42 0 2930 2932
mul0 1
law 2934
subst 2927 0 42 2933 2935
mp 2925 2926 2936
* 17 6
= 2938 1
+ 50 5
+ 60 17
= 2941 1
+ 55 5
* 6 17
= 1 2944
spec 53 1 111
spec 52 5 2946
refl 2921
law 2948
subst 2945 2921 2943 2947 2949
+ 1 17
= 2941 2951
refl 2940
law 2953
subst 2952 50 55 111 2954
subst 2942 2943 2921 2950 2955
mulS 5 1
law 2957
subst 2939 2940 2921 2956 2958
intro 2959
gen 2960
mp 2924 2937 2961
gen 2962
mp 58 2919 2963
intro 2964
* 6 2808
+ 2920 2808
= 2966 2967
imp 52 2968
all 2969
* 2808 0
+ 581 0
= 2971 2972
ind 52
* 6 0
= 2975 1
= 0 1
+ 2818 0
= 1 2978
add0 581
law 2980
refl 2972
law 2982
subst 2979 2972 581 2981 2983
= 1 2818
refl 581
law 2986
subst 2985 581 0 2935 2987
subst 2977 581 2972 2984 2988
mul0 2808
law 2990
subst 2976 0 2972 2989 2991
mp 2973 2974 2992
s 17
* 2994 6
= 2995 1
+ 49 6
* 2994 5
+ 2998 2994
= 2999 1
+ 51 6
+ 60 5
+ 3002 2994
= 3003 1
+ 51 5
s 3005
+ 3002 17
s 3007
= 3008 1
+ 2940 1
s 3010
+ 2941 5
s 3012
= 3013 1
+ 2940 2808
+ 2941 6
+ 1 6
= 3016 3017
= 1 2938
refl 2920
law 3020
subst 3019 2920 2940 2958 3021
refl 3015
law 3023
subst 3018 2940 2920 3022 3024
= 1 3016
addS 2940 1
law 3027
subst 3026 3015 3011 3028 3024
subst 3014 3015 2967 3025 3029
= 3008 2808
+ 3002 1
+ 2828 5
= 3032 3033
+ 2865 5
+ 3035 1
+ 2873 5
= 3036 3037
all 3038
spec 29 50 111
spec 3039 1 3040
spec 3034 5 3041
refl 3006
law 3043
subst 3031 3005 3010 3042 3044
subst 3009 3011 2967 3030 3045
addS 51 5
law 3047
subst 3004 3006 2967 3046 3048
+ 1 2994
= 2999 3050
refl 2997
law 3052
subst 3051 49 51 111 3053
subst 3000 3001 2967 3049 3054
mulS 6 1
law 3056
subst 2996 2997 2967 3055 3057
intro 3058
gen 3059
mp 2970 2993 3060
gen 3061
mp 54 2965 3062
intro 3063
* 5 45
= 3065 1
+ 581 1
+ 2818 5
= 3068 1
spec 3 1 111
= 3068 13
refl 3067
law 3072
subst 3071 581 0 2935 3073
subst 3069 2 1 3070 3074
mulS 1 0
law 3076
subst 3066 3067 1 3075 3077
gen 3078
mp 48 3064 3079
intro 3080
* 0 2808
= 3082 0
imp 43 3083
all 3084
* 0 0
= 3086 0
ind 43
mul0 0
law 3089
mp 3087 3088 3090
* 0 6
= 3092 1
+ 42 0
+ 2928 0
= 3095 1
add0 42
law 3097
subst 3096 42 0 111 3098
mulS 0 1
law 3100
subst 3093 3094 0 3099 3101
intro 3102
gen 3103
mp 3085 3091 3104
mp 44 3081 3105
intro 3106
+ 17 2808
= 3108 2809
imp 3109 37
imp 38 3110
all 3111
= 2822 2816
= 5 1
imp 3113 3114
ind 38
= 17 1
+ 17 0
= 3118 1
subst 3119 2816 1 2847 111
= 1 3118
add0 5
law 3122
refl 2822
law 3124
subst 3121 2822 5 3123 3125
subst 3117 2822 1 3120 3126
intro 3127
mp 3115 3116 3128
s 25
= 3130 9
inj 25 8
law 3132
+ 82 5
s 3134
= 3135 1
+ 82 6
= 3137 1
subst 3138 2809 9 2908 111
= 1 3137
addS 17 1
law 3141
refl 3108
law 3143
subst 3140 3108 3130 3142 3144
subst 3136 3108 9 3139 3145
mp 3131 3133 3146
mp 36 111 3147
intro 3148
intro 3149
gen 3150
mp 3112 3129 3151
gen 3152
gen 3153
mp 41 3107 3154
intro 3155
+ 82 18
= 3157 1
+ 2761 5
= 3159 1
+ 5 17
+ 3161 1
+ 17 82
+ 3163 1
+ 17 344
= 3164 3165
+ 3134 1
+ 82 8
= 3167 3168
all 3169
spec 23 5 111
spec 3170 17 3171
spec 3166 1 3172
= 3159 13
spec 2171 5 2172
refl 19
law 3176
subst 3174 18 3161 3175 3177
subst 3160 3162 31 3173 3178
= 1 3159
+ 2761 1
+ 82 25
= 3181 3182
spec 1012 5 1013
spec 3183 1 3184
subst 3180 19 20 3185 3177
subst 3158 19 31 3179 3186
gen 3187
gen 3188
gen 3189
mp 35 3156 3190
intro 3191
+ 17 13
+ 3134 17
= 1 3194
spec 1012 1 1013
spec 3169 5 3196
refl 26
law 3198
subst 3195 26 3193 3197 3199
= 3157 344
= 25 2951
spec 15 5 111
spec 3202 1 3203
refl 20
law 3205
subst 3201 8 13 3204 3206
subst 3158 3193 26 3200 3207
subst 3160 20 26 3208 3185
gen 3209
gen 3210
gen 3211
mp 30 3192 3212
intro 3213
+ 18 2808
+ 17 2809
= 3215 3216
imp 21 3217
all 3218
+ 8 0
+ 5 2816
= 3220 3221
ind 21
+ 18 0
= 3224 1
= 18 25
= 1 2822
refl 2816
law 3228
subst 3227 2816 1 2847 3229
refl 8
law 3231
subst 3226 1 2816 3230 3232
add0 8
law 3234
subst 3225 8 3221 3233 3235
mp 3222 3223 3236
+ 2761 6
= 3238 1
s 19
s 3159
= 3241 1
s 20
s 3157
= 3244 1
+ 17 9
+ 82 2857
= 3247 344
= 1 2853
refl 2809
law 3250
subst 3249 2809 9 2908 3251
refl 3246
law 3253
subst 3248 9 2809 3252 3254
= 1 3247
addS 17 8
law 3257
subst 3256 3246 3243 3258 3254
subst 3245 3246 3216 3255 3259
= 3241 2808
refl 3240
law 3262
subst 3261 19 20 111 3263
subst 3242 3243 3216 3260 3264
addS 18 1
law 3266
subst 3239 3240 3216 3265 3267
intro 3268
gen 3269
mp 3219 3237 3270
gen 3271
gen 3272
mp 24 3214 3273
intro 3274
+ 2808 5
= 2809 3276
imp 14 3277
all 3278
= 2816 2
ind 14
= 2822 1
+ 0 5
= 1 3283
refl 2
law 3285
subst 3284 2 1 3070 3286
subst 3282 1 2 3287 2847
mp 3280 3281 3288
= 2853 1
= 2857 1
s 13
+ 6 17
= 1 3293
spec 11 1 111
spec 10 5 3295
refl 3276
law 3297
subst 3294 3276 3292 3296 3298
= 2857 2808
refl 9
law 3301
subst 3300 8 13 111 3302
subst 3291 3292 3276 3299 3303
subst 3290 9 3276 3304 2908
intro 3305
gen 3306
mp 3279 3289 3307
gen 3308
mp 16 3275 3309
intro 3310
+ 6 2808
s 2809
= 3312 3313
imp 10 3314
all 3315
+ 2808 0
s 2816
= 3317 3318
ind 10
+ 6 0
= 3321 1
= 6 2808
refl 2808
law 3324
subst 3323 1 2816 3230 3325
add0 2808
law 3327
subst 3322 2808 3318 3326 3328
mp 3319 3320 3329
+ 2994 6
= 3331 1
s 7
+ 2994 5
s 3334
= 3335 1
s 9
s 2857
= 3338 2808
refl 3337
law 3340
subst 3339 9 2809 3252 3341
= 3335 2808
refl 3333
law 3344
subst 3343 7 9 111 3345
subst 3336 3337 3313 3342 3346
addS 6 1
law 3348
subst 3332 3333 3313 3347 3349
intro 3350
gen 3351
mp 3316 3330 3352
gen 3353
mp 12 3311 3354
intro 3355
+ 0 2808
= 3357 2808
imp 3 3358
all 3359
+ 0 0
= 3361 0
ind 3
add0 0
law 3364
mp 3362 3363 3365
+ 0 6
= 3367 1
s 2
s 3283
= 3370 2808
refl 3369
law 3372
subst 3371 2 1 111 3373
addS 0 1
law 3375
subst 3368 3369 2808 3374 3376
intro 3377
gen 3378
mp 3360 3366 3379
mp 4 3356 3380"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + ((n1 + n5) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n0 + n4) + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + ((n1 + n5) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n0 + n4) + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + ((n1 + n5) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n0 + n4) + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + ((n1 + n5) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n0 + n4) + ((n0 * n6) + (n1 * n7))))))))))))))) :=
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
