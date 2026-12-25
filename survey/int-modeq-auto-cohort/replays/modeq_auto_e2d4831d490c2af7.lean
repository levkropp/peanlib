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
v n9
v n5
* 1 2
v n8
v n4
* 4 5
+ 3 6
+ 0 7
v n2
v n1
* 4 10
v n0
* 1 12
+ 11 13
+ 9 14
+ 8 15
v n6
* 4 2
* 1 5
+ 18 19
+ 17 20
v n3
* 1 10
* 4 12
+ 23 24
+ 22 25
+ 21 26
= 16 27
bot
imp 28 29
all 30
imp 31 29
imp 32 29
all 33
imp 34 29
+ 0 15
+ 17 26
= 36 37
imp 38 29
all 39
imp 40 29
imp 41 29
all 42
imp 43 29
imp 35 44
imp 44 35
imp 46 29
imp 45 47
imp 48 29
all 49
all 50
all 51
all 52
all 53
all 54
all 55
all 56"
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
v n8
* 74 5
v n9
* 76 1
+ 75 77
+ 17 78
+ 73 79
v n6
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
v n5
* 76 96
v n4
* 74 98
+ 97 99
+ 73 100
+ 101 79
* 74 96
* 76 98
+ 103 104
+ 81 105
+ 106 86
= 102 107
imp 108 89
all 109
imp 110 89
imp 111 89
all 112
imp 113 89
imp 95 114
imp 114 95
hyp
v n10
* 118 1
+ 83 119
+ 82 120
+ 74 121
* 118 5
+ 123 77
+ 98 124
+ 73 125
= 122 126
imp 127 89
all 128
imp 129 89
imp 130 89
all 131
imp 132 89
v n11
* 134 1
+ 123 135
+ 98 136
+ 76 137
* 134 5
+ 139 119
+ 96 140
+ 74 141
= 138 142
imp 143 89
all 144
imp 145 89
imp 146 89
all 147
imp 148 89
+ 96 17
* 76 150
+ 151 119
+ 82 152
+ 74 153
* 118 150
+ 155 77
+ 98 156
+ 73 157
= 154 158
imp 159 89
all 160
imp 161 89
+ 98 5
spec 147 163 117
* 74 163
+ 96 1
* 76 166
+ 165 167
+ 17 168
+ 73 169
* 76 163
* 74 166
+ 171 172
+ 82 173
+ 81 174
= 170 175
spec 160 166 117
* 102 45
* 107 0
+ 178 179
* 107 45
* 102 0
+ 181 182
= 180 183
+ 170 183
+ 175 183
= 185 186
+ 81 5
* 118 188
+ 151 189
+ 82 190
+ 74 191
+ 192 1
* 76 188
+ 155 194
+ 98 195
+ 73 196
+ 197 1
= 193 198
= 192 197
imp 199 200
+ 81 82
* 118 202
+ 73 17
* 134 204
+ 203 205
+ 98 206
+ 76 207
+ 208 1
= 209 8
= 208 5
imp 210 211
all 212
spec 40 170 117
spec 213 175 214
spec 201 183 215
mp 187 216 117
intro 217
* 76 81
* 118 96
+ 219 220
+ 73 221
* 118 17
+ 223 83
+ 98 224
+ 222 225
* 226 45
* 118 81
+ 228 97
+ 74 229
* 76 17
+ 231 123
+ 82 232
+ 230 233
* 234 0
+ 227 235
+ 192 236
= 237 1
+ 175 180
+ 197 236
= 198 240
* 234 45
* 226 0
+ 242 243
= 1 244
refl 180
law 246
subst 245 180 183 117 247
refl 186
law 249
subst 241 183 180 248 250
* 1 74
* 1 76
* 5 74
* 5 76
* 98 74
* 98 76
* 96 74
* 96 76
+ 81 73
+ 259 260
+ 258 261
+ 257 262
+ 256 263
+ 82 264
+ 17 265
+ 255 266
+ 254 267
+ 253 268
+ 252 269
+ 197 244
= 1 271
= 271 1
+ 258 81
+ 257 274
+ 82 275
+ 255 276
+ 252 277
+ 259 73
+ 256 279
+ 17 280
+ 254 281
+ 253 282
+ 278 283
* 17 118
* 96 118
* 81 76
+ 287 73
+ 286 288
+ 98 289
+ 285 290
+ 255 291
* 5 118
* 17 76
* 81 118
+ 295 74
+ 259 296
+ 82 297
+ 294 298
+ 293 299
+ 292 300
= 301 1
+ 277 283
+ 252 303
+ 291 300
+ 255 305
+ 255 1
= 306 307
= 305 1
+ 254 266
+ 253 310
+ 255 311
+ 73 74
+ 295 313
+ 287 314
+ 286 315
+ 259 316
+ 98 317
+ 82 318
+ 294 319
+ 293 320
+ 285 321
= 322 1
+ 255 310
+ 253 324
+ 285 320
+ 293 326
+ 293 1
= 327 328
+ 294 1
+ 285 330
+ 285 1
+ 294 332
= 331 333
* 82 134
+ 335 8
+ 335 1
+ 5 337
= 336 338
all 339
spec 34 255 117
spec 340 254 341
spec 334 266 342
refl 325
law 344
subst 329 324 268 343 345
+ 285 328
+ 293 332
= 347 348
spec 340 253 341
spec 349 310 350
subst 323 325 269 346 351
+ 276 283
+ 255 353
+ 290 300
+ 285 355
= 356 332
= 355 1
+ 17 264
+ 254 359
+ 253 360
+ 82 361
+ 82 317
+ 294 363
+ 293 364
+ 98 365
= 366 1
+ 82 360
+ 253 368
+ 98 364
+ 293 370
= 371 328
= 370 1
+ 82 359
+ 254 374
+ 98 363
+ 294 376
= 377 330
+ 82 1
+ 98 379
+ 98 1
+ 82 381
= 380 382
+ 96 8
+ 5 166
= 384 385
all 386
spec 34 82 117
spec 387 17 388
spec 383 264 389
refl 375
law 391
subst 378 374 266 390 392
+ 98 330
+ 294 381
= 394 395
spec 387 254 388
spec 396 359 397
subst 373 375 310 393 398
refl 369
law 400
subst 372 368 310 399 401
+ 98 328
+ 293 381
= 403 404
spec 387 253 388
spec 405 360 406
subst 367 369 311 402 407
+ 275 283
+ 82 409
+ 289 300
+ 98 411
= 412 381
= 411 1
+ 256 262
+ 17 415
+ 254 416
+ 253 417
+ 257 418
+ 259 315
+ 82 420
+ 294 421
+ 293 422
+ 286 423
= 424 1
+ 257 417
+ 253 426
+ 286 422
+ 293 428
= 429 328
= 428 1
+ 257 416
+ 254 432
+ 286 421
+ 294 434
= 435 330
= 434 1
+ 257 415
+ 17 438
+ 286 420
+ 82 440
= 441 379
+ 259 1
+ 286 443
+ 286 1
+ 259 445
= 444 446
* 81 134
+ 448 8
+ 448 1
+ 5 450
= 449 451
all 452
spec 34 257 117
spec 453 256 454
spec 447 262 455
refl 439
law 457
subst 442 438 264 456 458
+ 286 379
+ 82 445
= 460 461
spec 453 17 454
spec 462 415 463
subst 437 439 359 459 464
refl 433
law 466
subst 436 432 359 465 467
+ 286 330
+ 294 445
= 469 470
spec 453 254 454
spec 471 416 472
subst 431 433 360 468 473
refl 427
law 475
subst 430 426 360 474 476
+ 286 328
+ 293 445
= 478 479
spec 453 253 454
spec 480 417 481
subst 425 427 361 477 482
+ 274 283
+ 257 484
+ 288 300
+ 286 486
= 487 445
= 486 1
+ 256 261
+ 17 490
+ 254 491
+ 253 492
+ 258 493
+ 259 314
+ 82 495
+ 294 496
+ 293 497
+ 287 498
= 499 1
+ 258 492
+ 253 501
+ 287 497
+ 293 503
= 504 328
= 503 1
+ 258 491
+ 254 507
+ 287 496
+ 294 509
= 510 330
= 509 1
+ 258 490
+ 17 513
+ 287 495
+ 82 515
= 516 379
+ 287 443
+ 287 1
+ 259 519
= 518 520
* 73 118
+ 522 8
+ 522 1
+ 5 524
= 523 525
all 526
spec 34 258 117
spec 527 256 528
spec 521 261 529
refl 514
law 531
subst 517 513 415 530 532
+ 287 379
+ 82 519
= 534 535
spec 527 17 528
spec 536 490 537
subst 512 514 416 533 538
refl 508
law 540
subst 511 507 416 539 541
+ 287 330
+ 294 519
= 543 544
spec 527 254 528
spec 545 491 546
subst 506 508 417 542 547
refl 502
law 549
subst 505 501 417 548 550
+ 287 328
+ 293 519
= 552 553
spec 527 253 528
spec 554 492 555
subst 500 502 418 551 556
+ 81 283
+ 258 558
+ 73 300
+ 287 560
= 561 519
= 560 1
+ 81 282
+ 253 564
+ 73 299
+ 293 566
= 567 328
= 566 1
+ 81 281
+ 254 570
+ 73 298
+ 294 572
= 573 330
= 572 1
+ 81 280
+ 17 576
+ 73 297
+ 82 578
= 579 379
= 578 1
+ 81 279
+ 256 582
+ 73 296
+ 259 584
= 585 443
+ 295 1
+ 73 587
+ 73 1
+ 295 589
= 588 590
+ 74 8
+ 74 1
+ 5 593
= 592 594
all 595
spec 34 81 117
spec 596 259 597
spec 591 73 598
refl 583
law 600
subst 586 582 261 599 601
+ 73 443
+ 259 589
= 603 604
spec 596 256 597
spec 605 279 606
subst 581 583 490 602 607
refl 577
law 609
subst 580 576 490 608 610
+ 73 379
+ 82 589
= 612 613
spec 596 17 597
spec 614 280 615
subst 575 577 491 611 616
refl 571
law 618
subst 574 570 491 617 619
+ 73 330
+ 294 589
= 621 622
spec 596 254 597
spec 623 281 624
subst 569 571 492 620 625
refl 565
law 627
subst 568 564 492 626 628
+ 73 328
+ 293 589
= 630 631
spec 596 253 597
spec 632 282 633
subst 563 565 493 629 634
refl 559
law 636
subst 562 558 493 635 637
+ 288 1
+ 287 589
= 639 640
+ 522 5
+ 642 1
= 643 523
all 644
spec 23 258 117
spec 645 81 646
spec 641 283 647
subst 489 559 494 638 648
subst 489 494 418 557 649
refl 485
law 651
subst 488 484 418 650 652
+ 289 1
+ 286 639
= 654 655
+ 448 5
+ 657 1
= 658 449
all 659
spec 23 257 117
spec 660 274 661
spec 656 283 662
subst 414 485 419 653 663
subst 414 419 361 483 664
refl 410
law 666
subst 413 409 361 665 667
+ 290 1
+ 98 654
= 669 670
+ 96 5
+ 672 1
= 673 384
all 674
spec 23 82 117
spec 675 275 676
spec 671 283 677
subst 358 410 362 668 678
subst 358 362 311 408 679
refl 354
law 681
subst 357 353 311 680 682
+ 291 1
+ 285 669
= 684 685
+ 335 5
+ 687 1
= 688 336
all 689
spec 23 255 117
spec 690 276 691
spec 686 283 692
subst 309 354 312 683 693
subst 309 312 269 352 694
refl 304
law 696
subst 308 303 269 695 697
+ 292 1
+ 255 684
= 699 700
+ 285 5
+ 702 1
+ 285 8
= 703 704
all 705
spec 23 252 117
spec 706 277 707
spec 701 283 708
subst 302 304 270 698 709
+ 278 180
+ 292 244
= 712 699
= 244 1
+ 283 0
add0 283
law 716
+ 283 179
+ 300 243
+ 300 1
= 719 720
= 243 1
* 278 0
mul0 278
law 724
* 1 0
= 243 726
= 226 1
+ 255 82
+ 252 729
+ 275 730
+ 285 98
+ 255 732
+ 289 733
= 734 1
+ 82 274
+ 255 736
+ 252 737
+ 257 738
+ 98 288
+ 285 740
+ 255 741
+ 286 742
= 743 1
+ 257 737
+ 252 745
+ 286 741
+ 255 747
= 748 307
= 747 1
+ 257 736
+ 255 751
+ 286 740
+ 285 753
= 754 332
+ 286 381
+ 98 445
= 756 757
spec 453 82 454
spec 758 274 759
refl 752
law 761
subst 755 751 276 760 762
+ 286 332
+ 285 445
= 764 765
spec 453 255 454
spec 766 736 767
subst 750 752 277 763 768
refl 746
law 770
subst 749 745 277 769 771
+ 286 307
+ 255 445
= 773 774
spec 453 252 454
spec 775 737 776
subst 744 746 278 772 777
+ 274 730
+ 257 779
+ 288 733
+ 286 781
= 782 445
= 781 1
+ 82 81
+ 255 785
+ 252 786
+ 258 787
+ 98 73
+ 285 789
+ 255 790
+ 287 791
= 792 1
+ 258 786
+ 252 794
+ 287 790
+ 255 796
= 797 307
= 796 1
+ 258 785
+ 255 800
+ 287 789
+ 285 802
= 803 332
+ 287 381
+ 98 519
= 805 806
spec 527 82 528
spec 807 81 808
refl 801
law 810
subst 804 800 736 809 811
+ 287 332
+ 285 519
= 813 814
spec 527 255 528
spec 815 785 816
subst 799 801 737 812 817
refl 795
law 819
subst 798 794 737 818 820
+ 287 307
+ 255 519
= 822 823
spec 527 252 528
spec 824 786 825
subst 793 795 738 821 826
+ 81 730
+ 258 828
+ 73 733
+ 287 830
= 831 519
= 830 1
+ 81 729
+ 252 834
+ 73 732
+ 255 836
= 837 307
= 836 1
+ 255 202
+ 73 98
+ 285 841
= 842 332
+ 1 73
= 589 844
spec 15 81 117
spec 845 82 846
refl 840
law 848
subst 843 202 785 847 849
+ 73 332
+ 285 589
= 851 852
spec 596 255 597
spec 853 82 854
subst 839 840 786 850 855
refl 835
law 857
subst 838 834 786 856 858
+ 73 307
+ 255 589
= 860 861
spec 596 252 597
spec 862 729 863
subst 833 835 787 859 864
refl 829
law 866
subst 832 828 787 865 867
spec 641 730 647
subst 784 829 788 868 869
subst 784 788 738 827 870
refl 780
law 872
subst 783 779 738 871 873
spec 656 730 662
subst 735 780 739 874 875
subst 735 739 278 778 876
+ 275 86
+ 289 225
= 879 654
= 225 1
+ 252 255
+ 82 882
+ 255 285
+ 98 884
= 885 1
+ 82 255
+ 252 887
+ 98 285
+ 255 889
= 890 307
+ 1 98
= 381 892
spec 15 82 117
spec 893 255 894
refl 888
law 896
subst 891 887 729 895 897
+ 98 307
+ 255 381
= 899 900
spec 387 252 388
spec 901 255 902
subst 886 888 730 898 903
= 225 381
= 224 1
+ 255 252
+ 1 285
= 332 908
spec 15 255 117
spec 909 252 910
+ 255 84
+ 285 83
= 913 332
= 77 253
spec 57 74 117
spec 915 1 916
refl 912
law 918
subst 914 84 252 917 919
+ 1 83
= 224 921
* 1 118
= 119 923
spec 57 76 117
spec 924 5 925
refl 85
law 927
subst 922 83 255 926 928
subst 906 912 907 920 929
subst 906 907 882 911 930
refl 86
law 932
subst 905 85 882 931 933
subst 881 883 730 904 934
refl 878
law 936
subst 880 86 730 935 937
+ 1 225
= 226 939
= 222 1
+ 257 258
+ 81 942
+ 286 287
+ 73 944
= 945 1
+ 81 258
+ 257 947
+ 73 287
+ 286 949
= 950 445
spec 845 258 846
refl 948
law 953
subst 951 947 274 952 954
+ 73 445
+ 286 589
= 956 957
spec 596 257 597
spec 958 258 959
subst 946 948 275 955 960
= 222 589
= 221 1
+ 258 257
+ 1 287
= 519 965
spec 15 258 117
spec 966 257 967
+ 258 104
+ 287 220
= 970 519
spec 924 98 925
refl 969
law 973
subst 971 104 257 972 974
+ 1 220
= 221 976
spec 915 96 916
refl 105
law 979
subst 977 103 258 978 980
subst 963 969 964 975 981
subst 963 964 942 968 982
refl 106
law 984
subst 962 105 942 983 985
subst 941 943 275 961 986
refl 107
law 988
subst 940 106 275 987 989
subst 728 878 731 938 990
subst 728 731 278 877 991
refl 179
law 993
subst 727 107 278 992 994
subst 722 723 0 725 995
refl 718
law 997
subst 721 179 0 996 998
+ 1 243
= 244 1000
= 242 1
* 283 45
* 300 45
= 1004 1
* 253 45
* 282 45
+ 1006 1007
* 293 45
* 299 45
+ 1009 1010
= 1011 1
+ 253 1007
+ 293 1010
= 1014 328
= 1010 1
* 254 45
* 281 45
+ 1017 1018
* 294 45
* 298 45
+ 1020 1021
= 1022 1
+ 254 1018
+ 294 1021
= 1025 330
= 1021 1
* 17 45
* 280 45
+ 1028 1029
* 82 45
* 297 45
+ 1031 1032
= 1033 1
+ 17 1029
+ 82 1032
= 1036 379
= 1032 1
* 256 45
* 279 45
+ 1039 1040
* 259 45
* 296 45
+ 1042 1043
= 1044 1
+ 256 1040
+ 259 1043
= 1047 443
= 1043 1
* 73 45
+ 1042 1050
* 295 45
* 74 45
+ 1052 1053
= 1054 1
+ 259 1050
+ 295 1053
= 1057 587
spec 47 73 117
refl 1056
law 1060
subst 1058 1050 73 1059 1061
+ 1 1053
= 1054 1063
spec 47 259 117
refl 1051
law 1066
subst 1064 1042 259 1065 1067
subst 1055 1056 279 1062 1068
* 296 1
* 295 1
+ 1071 84
= 1070 1072
* 73 134
+ 1074 5
* 1075 1
* 1074 1
+ 1077 50
= 1076 1078
all 1079
spec 71 259 117
spec 1080 73 1081
spec 1073 45 1082
subst 1049 1051 279 1069 1083
refl 1046
law 1085
subst 1048 1040 279 1084 1086
+ 1 1043
= 1044 1088
spec 47 256 117
refl 1041
law 1091
subst 1089 1039 256 1090 1092
subst 1045 1046 280 1087 1093
* 297 1
* 259 1
+ 1096 1070
= 1095 1097
+ 295 5
* 1099 1
+ 1071 50
= 1100 1101
all 1102
spec 71 256 117
spec 1103 279 1104
spec 1098 45 1105
subst 1038 1041 280 1094 1106
refl 1035
law 1108
subst 1037 1029 280 1107 1109
+ 1 1032
= 1033 1111
spec 47 17 117
refl 1030
law 1114
subst 1112 1028 17 1113 1115
subst 1034 1035 281 1110 1116
* 298 1
* 82 1
+ 1119 1095
= 1118 1120
* 163 1
* 98 1
+ 1123 50
= 1122 1124
all 1125
spec 71 17 117
spec 1126 280 1127
spec 1121 45 1128
subst 1027 1030 281 1117 1129
refl 1024
law 1131
subst 1026 1018 281 1130 1132
+ 1 1021
= 1022 1134
spec 47 254 117
refl 1019
law 1137
subst 1135 1017 254 1136 1138
subst 1023 1024 282 1133 1139
* 299 1
* 294 1
+ 1142 1118
= 1141 1143
* 82 118
+ 1145 5
* 1146 1
* 1145 1
+ 1148 50
= 1147 1149
all 1150
spec 71 254 117
spec 1151 281 1152
spec 1144 45 1153
subst 1016 1019 282 1140 1154
refl 1013
law 1156
subst 1015 1007 282 1155 1157
+ 1 1010
= 1011 1159
spec 47 253 117
refl 1008
law 1162
subst 1160 1006 253 1161 1163
subst 1012 1013 283 1158 1164
* 300 1
* 293 1
+ 1167 1141
= 1166 1168
* 17 134
+ 1170 5
* 1171 1
* 1170 1
+ 1173 50
= 1172 1174
all 1175
spec 71 253 117
spec 1176 282 1177
spec 1169 45 1178
subst 1005 1008 283 1165 1179
= 242 46
= 234 1
+ 254 17
+ 253 1183
+ 280 1184
+ 294 82
+ 293 1186
+ 297 1187
= 1188 1
+ 17 279
+ 254 1190
+ 253 1191
+ 256 1192
+ 82 296
+ 294 1194
+ 293 1195
+ 259 1196
= 1197 1
+ 256 1191
+ 253 1199
+ 259 1195
+ 293 1201
= 1202 328
= 1201 1
+ 256 1190
+ 254 1205
+ 259 1194
+ 294 1207
= 1208 330
+ 259 379
+ 82 443
= 1210 1211
+ 295 8
+ 5 587
= 1213 1214
all 1215
spec 34 256 117
spec 1216 17 1217
spec 1212 279 1218
refl 1206
law 1220
subst 1209 1205 281 1219 1221
+ 259 330
+ 294 443
= 1223 1224
spec 1216 254 1217
spec 1225 1190 1226
subst 1204 1206 282 1222 1227
refl 1200
law 1229
subst 1203 1199 282 1228 1230
+ 259 328
+ 293 443
= 1232 1233
spec 1216 253 1217
spec 1234 1191 1235
subst 1198 1200 283 1231 1236
+ 279 1184
+ 256 1238
+ 296 1187
+ 259 1240
= 1241 443
= 1240 1
+ 17 73
+ 254 1244
+ 253 1245
+ 259 1246
+ 82 74
+ 294 1248
+ 293 1249
+ 295 1250
= 1251 1
+ 259 1245
+ 253 1253
+ 295 1249
+ 293 1255
= 1256 328
= 1255 1
+ 259 1244
+ 254 1259
+ 295 1248
+ 294 1261
= 1262 330
+ 295 379
+ 82 587
= 1264 1265
+ 1074 8
+ 1074 1
+ 5 1268
= 1267 1269
all 1270
spec 34 259 117
spec 1271 17 1272
spec 1266 73 1273
refl 1260
law 1275
subst 1263 1259 1190 1274 1276
+ 295 330
+ 294 587
= 1278 1279
spec 1271 254 1272
spec 1280 1244 1281
subst 1258 1260 1191 1277 1282
refl 1254
law 1284
subst 1257 1253 1191 1283 1285
+ 295 328
+ 293 587
= 1287 1288
spec 1271 253 1272
spec 1289 1245 1290
subst 1252 1254 1192 1286 1291
+ 73 1184
+ 259 1293
+ 74 1187
+ 295 1295
= 1296 587
= 1295 1
+ 73 1183
+ 253 1299
+ 74 1186
+ 293 1301
= 1302 328
= 1301 1
+ 254 204
+ 74 82
+ 294 1306
= 1307 330
+ 1 74
= 593 1309
spec 15 73 117
spec 1310 17 1311
refl 1305
law 1313
subst 1308 204 1244 1312 1314
+ 74 330
+ 294 593
= 1316 1317
+ 76 8
+ 76 1
+ 5 1320
= 1319 1321
all 1322
spec 34 73 117
spec 1323 254 1324
spec 1318 17 1325
subst 1304 1305 1245 1315 1326
refl 1300
law 1328
subst 1303 1299 1245 1327 1329
+ 74 328
+ 293 593
= 1331 1332
spec 1323 253 1324
spec 1333 1183 1334
subst 1298 1300 1246 1330 1335
refl 1294
law 1337
subst 1297 1293 1246 1336 1338
+ 296 1
+ 295 593
= 1340 1341
+ 1075 1
= 1343 1267
all 1344
spec 23 259 117
spec 1345 73 1346
spec 1342 1184 1347
subst 1243 1294 1247 1339 1348
subst 1243 1247 1192 1292 1349
refl 1239
law 1351
subst 1242 1238 1192 1350 1352
+ 297 1
+ 259 1340
= 1354 1355
+ 1099 1
= 1357 1213
all 1358
spec 23 256 117
spec 1359 279 1360
spec 1356 1184 1361
subst 1189 1239 1193 1353 1362
subst 1189 1193 283 1237 1363
+ 280 79
+ 297 233
= 1366 1354
= 233 1
+ 253 254
+ 17 1369
+ 293 294
+ 82 1371
= 1372 1
+ 17 254
+ 253 1374
+ 82 294
+ 293 1376
= 1377 328
+ 1 82
= 379 1379
spec 15 17 117
spec 1380 254 1381
refl 1375
law 1383
subst 1378 1374 1183 1382 1384
+ 82 328
+ 293 379
= 1386 1387
+ 98 8
+ 5 381
= 1389 1390
all 1391
spec 34 17 117
spec 1392 253 1393
spec 1388 254 1394
subst 1373 1375 1184 1385 1395
= 233 379
= 232 1
+ 254 253
+ 1 294
= 330 1400
spec 15 254 117
spec 1401 253 1402
+ 254 77
+ 294 123
= 1405 330
spec 924 1 925
refl 1404
law 1408
subst 1406 77 253 1407 1409
+ 1 123
= 232 1411
spec 915 5 916
refl 78
law 1414
subst 1412 75 254 1413 1415
subst 1398 1404 1399 1410 1416
subst 1398 1399 1369 1403 1417
refl 79
law 1419
subst 1397 78 1369 1418 1420
subst 1368 1370 1184 1396 1421
refl 1365
law 1423
subst 1367 79 1184 1422 1424
+ 1 233
= 234 1426
= 230 1
+ 256 259
+ 73 1429
+ 259 295
+ 74 1431
= 1432 1
+ 73 259
+ 256 1434
+ 74 295
+ 259 1436
= 1437 443
spec 1310 259 1311
refl 1435
law 1440
subst 1438 1434 279 1439 1441
+ 74 443
+ 259 593
= 1443 1444
spec 1323 256 1324
spec 1445 259 1446
subst 1433 1435 280 1442 1447
= 230 593
= 229 1
+ 259 256
+ 1 295
= 587 1452
spec 15 259 117
spec 1453 256 1454
+ 259 99
+ 295 97
= 1457 587
spec 915 98 916
refl 1456
law 1460
subst 1458 99 256 1459 1461
+ 1 97
= 229 1463
spec 924 96 925
refl 100
law 1466
subst 1464 97 259 1465 1467
subst 1450 1456 1451 1462 1468
subst 1450 1451 1429 1455 1469
refl 101
law 1471
subst 1449 100 1429 1470 1472
subst 1428 1430 280 1448 1473
refl 102
law 1475
subst 1427 101 280 1474 1476
subst 1182 1365 1185 1425 1477
subst 1182 1185 283 1364 1478
refl 178
law 1480
subst 1181 102 283 1479 1481
subst 1002 1003 283 1180 1482
subst 1001 178 283 1483 247
subst 714 718 715 999 1484
subst 714 715 283 717 1485
refl 711
law 1487
subst 713 180 283 1486 1488
+ 1 244
= 271 1490
= 197 1
+ 82 942
+ 255 1493
+ 252 1494
+ 81 1495
+ 98 944
+ 285 1497
+ 255 1498
+ 73 1499
= 1500 1
+ 81 1494
+ 252 1502
+ 73 1498
+ 255 1504
= 1505 307
= 1504 1
+ 81 1493
+ 255 1508
+ 73 1497
+ 285 1510
= 1511 332
= 1510 1
+ 82 943
+ 98 945
= 1515 381
refl 1514
law 1517
subst 1516 943 275 961 1518
+ 73 381
+ 98 589
= 1520 1521
spec 596 82 597
spec 1522 942 1523
subst 1513 1514 276 1519 1524
refl 1509
law 1526
subst 1512 1508 276 1525 1527
spec 853 1493 854
subst 1507 1509 277 1528 1529
refl 1503
law 1531
subst 1506 1502 277 1530 1532
spec 862 1494 863
subst 1501 1503 278 1533 1534
= 197 589
= 196 1
+ 255 942
+ 252 1538
+ 82 1539
+ 285 944
+ 255 1541
+ 98 1542
= 1543 1
+ 82 1538
+ 252 1545
+ 98 1541
+ 255 1547
= 1548 307
+ 98 332
+ 285 381
= 1550 1551
spec 387 255 388
spec 1552 942 1553
refl 1546
law 1555
subst 1549 1545 1494 1554 1556
spec 901 1538 902
subst 1544 1546 1495 1557 1558
= 196 381
= 195 1
+ 255 257
+ 252 258
+ 1562 1563
+ 285 286
+ 255 287
+ 1565 1566
= 1567 1
+ 252 942
+ 255 1569
+ 285 307
+ 255 332
= 1571 1572
spec 340 252 341
spec 1573 942 1574
+ 257 1563
+ 255 1576
+ 286 1566
+ 285 1578
= 1579 332
spec 775 258 776
refl 1577
law 1582
subst 1580 1576 1569 1581 1583
+ 1565 1
= 1585 765
spec 690 257 691
spec 1586 1563 1587
subst 1568 1577 1570 1584 1588
subst 1568 1570 1539 1575 1589
+ 1562 172
+ 1565 194
= 1592 1585
= 194 1
+ 1 96
* 74 1595
+ 5 81
* 76 1597
= 1598 1
+ 84 103
+ 83 219
= 1601 1
+ 252 103
+ 255 219
= 1604 307
refl 1603
law 1606
subst 1605 103 258 978 1607
+ 1 219
= 1601 1609
refl 1600
law 1611
subst 1610 84 252 917 1612
subst 1602 1603 1563 1608 1613
* 76 8
+ 83 77
= 1615 1616
* 118 8
+ 123 119
= 1618 1619
all 1620
spec 65 74 117
spec 1621 1 1622
spec 1617 96 1623
subst 1599 1600 1563 1614 1624
= 194 77
+ 81 1
+ 1 81
= 1627 1628
spec 15 96 117
spec 1629 1 1630
refl 172
law 1632
subst 1626 166 1595 1631 1633
subst 1594 1596 1563 1625 1634
refl 1591
law 1636
subst 1593 172 1563 1635 1637
+ 1 194
= 195 1639
= 155 1
+ 5 98
* 76 1642
+ 17 96
* 118 1644
= 1645 1
+ 83 104
+ 223 220
= 1648 1
+ 255 104
+ 285 220
= 1651 332
refl 1650
law 1653
subst 1652 104 257 972 1654
= 1648 976
refl 1647
law 1657
subst 1656 83 255 926 1658
subst 1649 1650 1562 1655 1659
* 118 25
+ 223 119
= 1661 1662
* 134 8
+ 139 135
= 1664 1665
all 1666
spec 65 76 117
spec 1667 5 1668
spec 1663 98 1669
subst 1646 1647 1562 1660 1670
= 155 119
= 166 1595
spec 15 98 117
spec 1673 5 1674
refl 171
law 1676
subst 1672 163 1642 1675 1677
subst 1641 1643 1562 1671 1678
refl 173
law 1680
subst 1640 171 1562 1679 1681
subst 1561 1591 1564 1638 1682
subst 1561 1564 1539 1590 1683
refl 174
law 1685
subst 1560 173 1539 1684 1686
subst 1537 1540 1495 1559 1687
refl 175
law 1689
subst 1536 174 1495 1688 1690
subst 1492 1496 278 1535 1691
refl 239
law 1693
subst 1491 175 278 1692 1694
subst 273 711 284 1489 1695
subst 273 284 270 710 1696
subst 272 239 270 1697 1694
+ 283 278
+ 300 292
= 1700 1
+ 252 268
+ 253 1702
+ 293 307
+ 255 328
= 1704 1705
+ 1170 8
+ 1170 1
+ 5 1708
= 1707 1709
all 1710
spec 34 253 117
spec 1711 252 1712
spec 1706 268 1713
+ 282 278
+ 253 1715
+ 299 292
+ 293 1717
= 1718 328
= 1717 1
+ 252 267
+ 254 1721
+ 294 307
+ 255 330
= 1723 1724
+ 1145 8
+ 1145 1
+ 5 1727
= 1726 1728
all 1729
spec 34 254 117
spec 1730 252 1731
spec 1725 267 1732
+ 281 278
+ 254 1734
+ 298 292
+ 294 1736
= 1737 330
= 1736 1
+ 255 265
+ 252 1740
+ 17 1741
+ 285 318
+ 255 1743
+ 82 1744
= 1745 1
+ 17 1740
+ 252 1747
+ 82 1743
+ 255 1749
= 1750 307
+ 82 332
+ 285 379
= 1752 1753
spec 1392 255 1393
spec 1754 265 1755
refl 1748
law 1757
subst 1751 1747 267 1756 1758
+ 82 307
+ 255 379
= 1760 1761
spec 1392 252 1393
spec 1762 1740 1763
subst 1746 1748 1721 1759 1764
+ 280 278
+ 17 1766
+ 297 292
+ 82 1768
= 1769 379
= 1768 1
+ 82 263
+ 255 1772
+ 252 1773
+ 256 1774
+ 98 316
+ 285 1776
+ 255 1777
+ 259 1778
= 1779 1
+ 256 1773
+ 252 1781
+ 259 1777
+ 255 1783
= 1784 307
= 1783 1
+ 256 1772
+ 255 1787
+ 259 1776
+ 285 1789
= 1790 332
+ 259 381
+ 98 443
= 1792 1793
spec 1216 82 1217
spec 1794 263 1795
refl 1788
law 1797
subst 1791 1787 265 1796 1798
+ 259 332
+ 285 443
= 1800 1801
spec 1216 255 1217
spec 1802 1772 1803
subst 1786 1788 1740 1799 1804
refl 1782
law 1806
subst 1785 1781 1740 1805 1807
+ 259 307
+ 255 443
= 1809 1810
spec 1216 252 1217
spec 1811 1773 1812
subst 1780 1782 1741 1808 1813
+ 279 278
+ 256 1815
+ 296 292
+ 259 1817
= 1818 443
= 1817 1
+ 258 260
+ 257 1821
+ 82 1822
+ 255 1823
+ 252 1824
+ 259 1825
+ 287 313
+ 286 1827
+ 98 1828
+ 285 1829
+ 255 1830
+ 295 1831
= 1832 1
+ 259 1824
+ 252 1834
+ 295 1830
+ 255 1836
= 1837 307
= 1836 1
+ 259 1823
+ 255 1840
+ 295 1829
+ 285 1842
= 1843 332
= 1842 1
+ 259 1822
+ 82 1846
+ 295 1828
+ 98 1848
= 1849 381
= 1848 1
+ 259 1821
+ 257 1852
+ 295 1827
+ 286 1854
= 1855 445
+ 295 519
+ 287 587
= 1857 1858
spec 1271 258 1272
spec 1859 260 1860
refl 1853
law 1862
subst 1856 1852 262 1861 1863
+ 295 445
+ 286 587
= 1865 1866
spec 1271 257 1272
spec 1867 1821 1868
subst 1851 1853 263 1864 1869
refl 1847
law 1871
subst 1850 1846 263 1870 1872
+ 295 381
+ 98 587
= 1874 1875
spec 1271 82 1272
spec 1876 1822 1877
subst 1845 1847 1772 1873 1878
refl 1841
law 1880
subst 1844 1840 1772 1879 1881
+ 295 332
+ 285 587
= 1883 1884
spec 1271 255 1272
spec 1885 1823 1886
subst 1839 1841 1773 1882 1887
refl 1835
law 1889
subst 1838 1834 1773 1888 1890
+ 295 307
+ 255 587
= 1892 1893
spec 1271 252 1272
spec 1894 1824 1895
subst 1833 1835 1774 1891 1896
+ 73 278
+ 259 1898
+ 74 292
+ 295 1900
= 1901 587
= 1900 1
+ 73 277
+ 252 1904
+ 74 291
+ 255 1906
= 1907 307
= 1906 1
+ 73 276
+ 255 1910
+ 74 290
+ 285 1912
= 1913 332
= 1912 1
+ 73 275
+ 82 1916
+ 74 289
+ 98 1918
= 1919 381
= 1918 1
+ 73 274
+ 257 1922
+ 74 288
+ 286 1924
= 1925 445
= 1924 1
+ 73 81
+ 258 1928
+ 74 73
+ 287 1930
= 1931 519
spec 1310 81 1311
refl 1929
law 1934
subst 1932 1928 260 1933 1935
+ 74 519
+ 287 593
= 1937 1938
spec 1323 258 1324
spec 1939 81 1940
subst 1927 1929 1821 1936 1941
refl 1923
law 1943
subst 1926 1922 1821 1942 1944
+ 74 445
+ 286 593
= 1946 1947
spec 1323 257 1324
spec 1948 274 1949
subst 1921 1923 1822 1945 1950
refl 1917
law 1952
subst 1920 1916 1822 1951 1953
+ 74 381
+ 98 593
= 1955 1956
spec 1323 82 1324
spec 1957 275 1958
subst 1915 1917 1823 1954 1959
refl 1911
law 1961
subst 1914 1910 1823 1960 1962
+ 74 332
+ 285 593
= 1964 1965
spec 1323 255 1324
spec 1966 276 1967
subst 1909 1911 1824 1963 1968
refl 1905
law 1970
subst 1908 1904 1824 1969 1971
+ 74 307
+ 255 593
= 1973 1974
spec 1323 252 1324
spec 1975 277 1976
subst 1903 1905 1825 1972 1977
refl 1899
law 1979
subst 1902 1898 1825 1978 1980
spec 1342 278 1347
subst 1820 1899 1826 1981 1982
subst 1820 1826 1774 1897 1983
refl 1816
law 1985
subst 1819 1815 1774 1984 1986
spec 1356 278 1361
subst 1771 1816 1775 1987 1988
subst 1771 1775 1741 1814 1989
refl 1767
law 1991
subst 1770 1766 1741 1990 1992
+ 298 1
+ 82 1354
= 1994 1995
+ 163 1
= 1997 1389
all 1998
spec 23 17 117
spec 1999 280 2000
spec 1996 278 2001
subst 1739 1767 1742 1993 2002
subst 1739 1742 1721 1765 2003
refl 1735
law 2005
subst 1738 1734 1721 2004 2006
+ 299 1
+ 294 1994
= 2008 2009
+ 1146 1
= 2011 1726
all 2012
spec 23 254 117
spec 2013 281 2014
spec 2010 278 2015
subst 1720 1735 1722 2007 2016
subst 1720 1722 1702 1733 2017
refl 1716
law 2019
subst 1719 1715 1702 2018 2020
+ 293 2008
= 720 2022
+ 1171 1
= 2024 1707
all 2025
spec 23 253 117
spec 2026 282 2027
spec 2023 278 2028
subst 1701 1716 1703 2021 2029
subst 1701 1703 270 1714 2030
+ 283 183
+ 300 236
= 2033 720
= 236 1
+ 278 0
add0 278
law 2037
+ 278 182
+ 292 235
= 2040 699
= 235 1
* 283 0
mul0 283
law 2044
= 235 726
refl 182
law 2047
subst 2046 102 283 1479 2048
subst 2042 2043 0 2045 2049
refl 2039
law 2051
subst 2041 182 0 2050 2052
+ 1 235
= 236 2054
= 227 1
* 278 45
* 292 45
= 2058 1
* 252 45
* 277 45
+ 2060 2061
* 255 45
* 291 45
+ 2063 2064
= 2065 1
+ 252 2061
+ 255 2064
= 2068 307
= 2064 1
* 276 45
+ 2063 2071
* 285 45
* 290 45
+ 2073 2074
= 2075 1
+ 255 2071
+ 285 2074
= 2078 332
= 2074 1
* 275 45
+ 1031 2081
* 98 45
* 289 45
+ 2083 2084
= 2085 1
+ 82 2081
+ 98 2084
= 2088 381
= 2084 1
* 257 45
* 274 45
+ 2091 2092
* 286 45
* 288 45
+ 2094 2095
= 2096 1
+ 257 2092
+ 286 2095
= 2099 445
= 2095 1
* 258 45
* 81 45
+ 2102 2103
* 287 45
+ 2105 1050
= 2106 1
+ 258 2103
+ 287 1050
= 2109 519
spec 47 81 117
refl 2108
law 2112
subst 2110 2103 81 2111 2113
+ 1 1050
= 2106 2115
spec 47 258 117
refl 2104
law 2118
subst 2116 2102 258 2117 2119
subst 2107 2108 274 2114 2120
* 288 1
* 287 1
* 73 1
+ 2123 2124
= 2122 2125
* 642 1
* 522 1
+ 2128 50
= 2127 2129
all 2130
spec 71 258 117
spec 2131 81 2132
spec 2126 45 2133
subst 2101 2104 274 2121 2134
refl 2098
law 2136
subst 2100 2092 274 2135 2137
+ 1 2095
= 2096 2139
spec 47 257 117
refl 2093
law 2142
subst 2140 2091 257 2141 2143
subst 2097 2098 275 2138 2144
* 289 1
* 286 1
+ 2147 2122
= 2146 2148
* 657 1
* 448 1
+ 2151 50
= 2150 2152
all 2153
spec 71 257 117
spec 2154 274 2155
spec 2149 45 2156
subst 2090 2093 275 2145 2157
refl 2087
law 2159
subst 2089 2081 275 2158 2160
+ 1 2084
= 2085 2162
spec 47 82 117
refl 2082
law 2165
subst 2163 1031 82 2164 2166
subst 2086 2087 276 2161 2167
* 290 1
+ 1123 2146
= 2169 2170
* 672 1
* 96 1
+ 2173 50
= 2172 2174
all 2175
spec 71 82 117
spec 2176 275 2177
spec 2171 45 2178
subst 2080 2082 276 2168 2179
refl 2077
law 2181
subst 2079 2071 276 2180 2182
+ 1 2074
= 2075 2184
spec 47 255 117
refl 2072
law 2187
subst 2185 2063 255 2186 2188
subst 2076 2077 277 2183 2189
* 291 1
* 285 1
+ 2192 2169
= 2191 2193
* 687 1
* 335 1
+ 2196 50
= 2195 2197
all 2198
spec 71 255 117
spec 2199 276 2200
spec 2194 45 2201
subst 2070 2072 277 2190 2202
refl 2067
law 2204
subst 2069 2061 277 2203 2205
+ 1 2064
= 2065 2207
spec 47 252 117
refl 2062
law 2210
subst 2208 2060 252 2209 2211
subst 2066 2067 278 2206 2212
* 292 1
* 255 1
+ 2215 2191
= 2214 2216
* 702 1
+ 2192 50
= 2218 2219
all 2220
spec 71 252 117
spec 2221 277 2222
spec 2217 45 2223
subst 2059 2062 278 2213 2224
= 227 46
refl 181
law 2227
subst 2226 107 278 992 2228
subst 2056 2057 278 2225 2229
refl 183
law 2231
subst 2055 181 278 2230 2232
subst 2035 2039 2036 2053 2233
subst 2035 2036 278 2038 2234
refl 2032
law 2236
subst 2034 183 278 2235 2237
+ 1 236
= 237 2239
= 192 1
+ 17 1429
+ 254 2242
+ 253 2243
+ 73 2244
+ 82 1431
+ 294 2246
+ 293 2247
+ 74 2248
= 2249 1
+ 73 2243
+ 253 2251
+ 74 2247
+ 293 2253
= 2254 328
= 2253 1
+ 73 2242
+ 254 2257
+ 74 2246
+ 294 2259
= 2260 330
= 2259 1
+ 17 1430
+ 82 1432
= 2264 379
refl 2263
law 2266
subst 2265 1430 280 1448 2267
+ 74 379
+ 82 593
= 2269 2270
spec 1323 17 1324
spec 2271 1429 2272
subst 2262 2263 281 2268 2273
refl 2258
law 2275
subst 2261 2257 281 2274 2276
spec 1318 2242 1325
subst 2256 2258 282 2277 2278
refl 2252
law 2280
subst 2255 2251 282 2279 2281
spec 1333 2243 1334
subst 2250 2252 283 2282 2283
= 192 593
= 191 1
+ 254 1429
+ 253 2287
+ 17 2288
+ 294 1431
+ 293 2290
+ 82 2291
= 2292 1
+ 17 2287
+ 253 2294
+ 82 2290
+ 293 2296
= 2297 328
+ 82 330
+ 294 379
= 2299 2300
spec 1392 254 1393
spec 2301 1429 2302
refl 2295
law 2304
subst 2298 2294 2243 2303 2305
spec 1388 2287 1394
subst 2293 2295 2244 2306 2307
= 191 379
= 190 1
+ 254 256
+ 253 259
+ 2311 2312
+ 294 259
+ 293 295
+ 2314 2315
= 2316 1
+ 253 1429
+ 254 2318
+ 294 328
+ 293 330
= 2320 2321
spec 1730 253 1731
spec 2322 1429 2323
+ 256 2312
+ 254 2325
+ 259 2315
+ 294 2327
= 2328 330
spec 1234 259 1235
refl 2326
law 2331
subst 2329 2325 2318 2330 2332
+ 2314 1
= 2334 1224
spec 2013 256 2014
spec 2335 2312 2336
subst 2317 2326 2319 2333 2337
subst 2317 2319 2288 2324 2338
+ 2311 167
+ 2314 189
= 2341 2334
= 189 1
* 76 1595
* 118 1597
= 2345 1
+ 77 97
+ 123 228
= 2348 1
+ 253 97
+ 293 228
= 2351 328
refl 2350
law 2353
subst 2352 97 259 1465 2354
+ 1 228
= 2348 2356
refl 2347
law 2358
subst 2357 77 253 1407 2359
subst 2349 2350 2312 2355 2360
spec 1667 1 1668
spec 1620 96 2362
subst 2346 2347 2312 2361 2363
= 189 119
refl 167
law 2366
subst 2365 166 1595 1631 2367
subst 2343 2344 2312 2364 2368
refl 2340
law 2370
subst 2342 167 2312 2369 2371
+ 1 189
= 190 2373
= 151 1
* 74 1642
* 76 1644
= 2377 1
+ 75 99
+ 231 97
= 2380 1
+ 254 99
+ 294 97
= 2383 330
refl 2382
law 2385
subst 2384 99 256 1459 2386
= 2380 1463
refl 2379
law 2389
subst 2388 75 254 1413 2390
subst 2381 2382 2311 2387 2391
* 76 25
+ 231 77
= 2393 2394
spec 1621 5 1622
spec 2395 98 2396
subst 2378 2379 2311 2392 2397
= 151 77
refl 165
law 2400
subst 2399 163 1642 1675 2401
subst 2375 2376 2311 2398 2402
refl 168
law 2404
subst 2374 165 2311 2403 2405
subst 2310 2340 2313 2372 2406
subst 2310 2313 2288 2339 2407
refl 169
law 2409
subst 2309 168 2288 2408 2410
subst 2286 2289 2244 2308 2411
refl 170
law 2413
subst 2285 169 2244 2412 2414
subst 2241 2245 283 2284 2415
refl 185
law 2417
subst 2240 170 283 2416 2418
subst 238 2032 1699 2238 2419
subst 238 1699 270 2031 2420
subst 238 270 239 1698 2421
subst 238 239 186 251 2422
mp 187 218 2423
intro 2424
+ 46 243
+ 227 726
= 2426 2427
= 1 234
subst 2429 102 107 117 1476
+ 181 179
refl 2431
law 2432
subst 2428 107 102 2430 2433
mp 184 2425 2434
mp 176 177 2435
intro 2436
mp 162 164 2437
intro 2438
mp 149 117 2439
intro 2440
gen 2441
mp 110 117 2442
intro 2443
dne 2444
mp 133 117 2445
intro 2446
gen 2447
mp 113 117 2448
intro 2449
dne 2450
intro 2451
mp 116 117 2452
+ 230 121
+ 222 125
= 2454 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
* 134 73
+ 2463 228
+ 76 2464
+ 2465 137
* 118 73
* 134 81
+ 2467 2468
+ 74 2469
+ 2470 141
= 2466 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
+ 81 17
* 76 2479
+ 2480 119
+ 82 2481
+ 230 2482
* 118 2479
+ 2484 77
+ 98 2485
+ 222 2486
= 2483 2487
imp 2488 89
all 2489
imp 2490 89
spec 2476 672 117
* 74 672
* 76 381
+ 2493 2494
+ 17 2495
+ 101 2496
* 76 672
* 74 381
+ 2498 2499
+ 82 2500
+ 106 2501
= 2497 2502
spec 2489 381 117
* 80 45
* 87 0
+ 2505 2506
* 87 45
* 80 0
+ 2508 2509
= 2507 2510
+ 2497 2510
+ 2502 2510
= 2512 2513
* 118 672
+ 2480 2515
+ 82 2516
+ 230 2517
+ 2518 1
+ 2484 2498
+ 98 2520
+ 222 2521
+ 2522 1
= 2519 2523
= 2518 2522
imp 2524 2525
+ 73 82
* 118 2527
* 134 2479
+ 2528 2529
+ 98 2530
+ 2465 2531
+ 2532 1
= 2533 8
= 2532 5
imp 2534 2535
all 2536
spec 40 2497 117
spec 2537 2502 2538
spec 2526 2510 2539
mp 2514 2540 117
intro 2541
+ 73 225
* 2543 45
+ 74 233
* 2545 0
+ 2544 2546
+ 2518 2547
= 2548 1
+ 2502 2507
+ 2522 2547
= 2523 2551
* 2545 45
* 2543 0
+ 2553 2554
= 1 2555
refl 2507
law 2557
subst 2556 2507 2510 117 2558
refl 2513
law 2560
subst 2552 2510 2507 2559 2561
+ 2522 2555
= 1 2563
= 2563 1
+ 259 81
+ 258 2566
+ 257 2567
+ 256 2568
+ 82 2569
+ 255 2570
+ 252 2571
+ 2572 1246
+ 295 73
+ 287 2574
+ 286 2575
+ 259 2576
+ 98 2577
+ 285 2578
+ 255 2579
+ 2580 1250
= 2581 1
+ 2571 1246
+ 252 2583
+ 2579 1250
+ 255 2585
= 2586 307
= 2585 1
+ 2570 1246
+ 255 2589
+ 2578 1250
+ 285 2591
= 2592 332
= 2591 1
+ 2569 1246
+ 82 2595
+ 2577 1250
+ 98 2597
= 2598 381
= 2597 1
+ 17 263
+ 254 2601
+ 253 2602
+ 256 2603
+ 82 316
+ 294 2605
+ 293 2606
+ 259 2607
= 2608 1
+ 256 2602
+ 253 2610
+ 259 2606
+ 293 2612
= 2613 328
= 2612 1
+ 256 2601
+ 254 2616
+ 259 2605
+ 294 2618
= 2619 330
spec 1212 263 1218
refl 2617
law 2622
subst 2620 2616 359 2621 2623
spec 1225 2601 1226
subst 2615 2617 360 2624 2625
refl 2611
law 2627
subst 2614 2610 360 2626 2628
spec 1234 2602 1235
subst 2609 2611 361 2629 2630
+ 2568 1246
+ 256 2632
+ 2576 1250
+ 259 2634
= 2635 443
= 2634 1
+ 17 262
+ 254 2638
+ 253 2639
+ 257 2640
+ 82 315
+ 294 2642
+ 293 2643
+ 286 2644
= 2645 1
+ 257 2639
+ 253 2647
+ 286 2643
+ 293 2649
= 2650 328
= 2649 1
+ 257 2638
+ 254 2653
+ 286 2642
+ 294 2655
= 2656 330
spec 462 262 463
refl 2654
law 2659
subst 2657 2653 2601 2658 2660
spec 471 2638 472
subst 2652 2654 2602 2661 2662
refl 2648
law 2664
subst 2651 2647 2602 2663 2665
spec 480 2639 481
subst 2646 2648 2603 2666 2667
+ 2567 1246
+ 257 2669
+ 2575 1250
+ 286 2671
= 2672 445
= 2671 1
+ 17 261
+ 254 2675
+ 253 2676
+ 258 2677
+ 82 314
+ 294 2679
+ 293 2680
+ 287 2681
= 2682 1
+ 258 2676
+ 253 2684
+ 287 2680
+ 293 2686
= 2687 328
= 2686 1
+ 258 2675
+ 254 2690
+ 287 2679
+ 294 2692
= 2693 330
spec 536 261 537
refl 2691
law 2696
subst 2694 2690 2638 2695 2697
spec 545 2675 546
subst 2689 2691 2639 2698 2699
refl 2685
law 2701
subst 2688 2684 2639 2700 2702
spec 554 2676 555
subst 2683 2685 2640 2703 2704
+ 2566 1246
+ 258 2706
+ 2574 1250
+ 287 2708
= 2709 519
= 2708 1
+ 17 260
+ 254 2712
+ 253 2713
+ 259 2714
+ 82 313
+ 294 2716
+ 293 2717
+ 295 2718
= 2719 1
+ 259 2713
+ 253 2721
+ 295 2717
+ 293 2723
= 2724 328
= 2723 1
+ 259 2712
+ 254 2727
+ 295 2716
+ 294 2729
= 2730 330
spec 1266 260 1273
refl 2728
law 2733
subst 2731 2727 2675 2732 2734
spec 1280 2712 1281
subst 2726 2728 2676 2735 2736
refl 2722
law 2738
subst 2725 2721 2676 2737 2739
spec 1289 2713 1290
subst 2720 2722 2677 2740 2741
+ 81 1246
+ 259 2743
+ 73 1250
+ 295 2745
= 2746 587
= 2745 1
+ 81 1245
+ 253 2749
+ 73 1249
+ 293 2751
= 2752 328
= 2751 1
+ 81 1244
+ 254 2755
+ 73 1248
+ 294 2757
= 2758 330
spec 614 73 615
refl 2756
law 2761
subst 2759 2755 2712 2760 2762
spec 623 1244 624
subst 2754 2756 2713 2763 2764
refl 2750
law 2766
subst 2753 2749 2713 2765 2767
spec 632 1245 633
subst 2748 2750 2714 2768 2769
refl 2744
law 2771
subst 2747 2743 2714 2770 2772
+ 2574 1
= 2774 590
spec 1345 81 1346
spec 2775 1246 2776
subst 2711 2744 2715 2773 2777
subst 2711 2715 2677 2742 2778
refl 2707
law 2780
subst 2710 2706 2677 2779 2781
+ 2575 1
+ 287 2774
= 2783 2784
spec 645 2566 646
spec 2785 1246 2786
subst 2674 2707 2678 2782 2787
subst 2674 2678 2640 2705 2788
refl 2670
law 2790
subst 2673 2669 2640 2789 2791
+ 2576 1
+ 286 2783
= 2793 2794
spec 660 2567 661
spec 2795 1246 2796
subst 2637 2670 2641 2792 2797
subst 2637 2641 2603 2668 2798
refl 2633
law 2800
subst 2636 2632 2603 2799 2801
+ 2577 1
+ 259 2793
= 2803 2804
spec 1359 2568 1360
spec 2805 1246 2806
subst 2600 2633 2604 2802 2807
subst 2600 2604 361 2631 2808
refl 2596
law 2810
subst 2599 2595 361 2809 2811
+ 2578 1
+ 98 2803
= 2813 2814
spec 675 2569 676
spec 2815 1246 2816
subst 2594 2596 362 2812 2817
subst 2594 362 311 408 2818
refl 2590
law 2820
subst 2593 2589 311 2819 2821
+ 2579 1
+ 285 2813
= 2823 2824
spec 690 2570 691
spec 2825 1246 2826
subst 2588 2590 312 2822 2827
subst 2588 312 269 352 2828
refl 2584
law 2830
subst 2587 2583 269 2829 2831
+ 2580 1
+ 255 2823
= 2833 2834
spec 706 2571 707
spec 2835 1246 2836
subst 2582 2584 270 2832 2837
+ 2572 2507
+ 2580 2555
= 2840 2833
= 2555 1
+ 1246 0
add0 1246
law 2844
+ 1246 2506
+ 1250 2554
+ 1250 1
= 2847 2848
= 2554 1
* 787 0
mul0 787
law 2852
= 2554 726
= 2543 1
= 2543 589
refl 87
law 2857
subst 2856 86 730 935 2858
subst 2855 828 787 865 2859
refl 2506
law 2861
subst 2854 87 787 2860 2862
subst 2850 2851 0 2853 2863
refl 2846
law 2865
subst 2849 2506 0 2864 2866
+ 1 2554
= 2555 2868
= 2553 1
* 1246 45
* 1250 45
= 2872 1
* 1245 45
+ 1006 2874
* 1249 45
+ 1009 2876
= 2877 1
+ 253 2874
+ 293 2876
= 2880 328
= 2876 1
* 1244 45
+ 1017 2883
* 1248 45
+ 1020 2885
= 2886 1
+ 254 2883
+ 294 2885
= 2889 330
= 2885 1
+ 1028 1050
+ 1031 1053
= 2893 1
+ 17 1050
+ 82 1053
= 2896 379
refl 2895
law 2898
subst 2897 1050 73 1059 2899
= 2893 1063
refl 2892
law 2902
subst 2901 1028 17 1113 2903
subst 2894 2895 1244 2900 2904
* 1248 1
+ 1119 84
= 2906 2907
spec 1126 73 1127
spec 2908 45 2909
subst 2891 2892 1244 2905 2910
refl 2888
law 2912
subst 2890 2883 1244 2911 2913
+ 1 2885
= 2886 2915
refl 2884
law 2917
subst 2916 1017 254 1136 2918
subst 2887 2888 1245 2914 2919
* 1249 1
+ 1142 2906
= 2921 2922
spec 1151 1244 1152
spec 2923 45 2924
subst 2882 2884 1245 2920 2925
refl 2879
law 2927
subst 2881 2874 1245 2926 2928
+ 1 2876
= 2877 2930
refl 2875
law 2932
subst 2931 1006 253 1161 2933
subst 2878 2879 1246 2929 2934
* 1250 1
+ 1167 2921
= 2936 2937
spec 1176 1245 1177
spec 2938 45 2939
subst 2873 2875 1246 2935 2940
= 2553 46
= 2545 1
= 2545 593
refl 80
law 2945
subst 2944 79 1184 1422 2946
subst 2943 1293 1246 1336 2947
refl 2505
law 2949
subst 2942 80 1246 2948 2950
subst 2870 2871 1246 2941 2951
subst 2869 2505 1246 2952 2558
subst 2842 2846 2843 2867 2953
subst 2842 2843 1246 2845 2954
refl 2839
law 2956
subst 2841 2507 1246 2955 2957
+ 1 2555
= 2563 2959
= 2522 1
+ 82 1429
+ 255 2962
+ 252 2963
+ 275 2964
+ 98 1431
+ 285 2966
+ 255 2967
+ 289 2968
= 2969 1
+ 256 2567
+ 82 2971
+ 255 2972
+ 252 2973
+ 257 2974
+ 259 2575
+ 98 2976
+ 285 2977
+ 255 2978
+ 286 2979
= 2980 1
+ 257 2973
+ 252 2982
+ 286 2978
+ 255 2984
= 2985 307
= 2984 1
+ 257 2972
+ 255 2988
+ 286 2977
+ 285 2990
= 2991 332
= 2990 1
+ 257 2971
+ 82 2994
+ 286 2976
+ 98 2996
= 2997 381
spec 447 2567 455
refl 2995
law 3000
subst 2998 2994 2569 2999 3001
spec 758 2971 759
subst 2993 2995 2570 3002 3003
refl 2989
law 3005
subst 2992 2988 2570 3004 3006
spec 766 2972 767
subst 2987 2989 2571 3007 3008
refl 2983
law 3010
subst 2986 2982 2571 3009 3011
spec 775 2973 776
subst 2981 2983 2572 3012 3013
+ 274 2964
+ 257 3015
+ 288 2968
+ 286 3017
= 3018 445
= 3017 1
+ 256 2566
+ 82 3021
+ 255 3022
+ 252 3023
+ 258 3024
+ 259 2574
+ 98 3026
+ 285 3027
+ 255 3028
+ 287 3029
= 3030 1
+ 258 3023
+ 252 3032
+ 287 3028
+ 255 3034
= 3035 307
= 3034 1
+ 258 3022
+ 255 3038
+ 287 3027
+ 285 3040
= 3041 332
= 3040 1
+ 258 3021
+ 82 3044
+ 287 3026
+ 98 3046
= 3047 381
spec 521 2566 529
refl 3045
law 3050
subst 3048 3044 2971 3049 3051
spec 807 3021 808
subst 3043 3045 2972 3052 3053
refl 3039
law 3055
subst 3042 3038 2972 3054 3056
spec 815 3022 816
subst 3037 3039 2973 3057 3058
refl 3033
law 3060
subst 3036 3032 2973 3059 3061
spec 824 3023 825
subst 3031 3033 2974 3062 3063
+ 81 2964
+ 258 3065
+ 73 2968
+ 287 3067
= 3068 519
= 3067 1
+ 81 2963
+ 252 3071
+ 73 2967
+ 255 3073
= 3074 307
= 3073 1
+ 81 2962
+ 255 3077
+ 73 2966
+ 285 3079
= 3080 332
= 3079 1
+ 81 1429
+ 82 3083
+ 73 1431
+ 98 3085
= 3086 381
= 3085 1
+ 81 259
+ 256 3089
+ 73 295
+ 259 3091
= 3092 443
spec 845 259 846
refl 3090
law 3095
subst 3093 3089 2566 3094 3096
spec 605 259 606
subst 3088 3090 3021 3097 3098
refl 3084
law 3100
subst 3087 3083 3021 3099 3101
spec 1522 1429 1523
subst 3082 3084 3022 3102 3103
refl 3078
law 3105
subst 3081 3077 3022 3104 3106
spec 853 2962 854
subst 3076 3078 3023 3107 3108
refl 3072
law 3110
subst 3075 3071 3023 3109 3111
spec 862 2963 863
subst 3070 3072 3024 3112 3113
refl 3066
law 3115
subst 3069 3065 3024 3114 3116
spec 641 2964 647
subst 3020 3066 3025 3117 3118
subst 3020 3025 2974 3064 3119
refl 3016
law 3121
subst 3019 3015 2974 3120 3122
spec 656 2964 662
subst 2970 3016 2975 3123 3124
subst 2970 2975 2572 3014 3125
+ 275 2501
+ 289 2521
= 3128 654
= 2521 1
+ 255 1429
+ 252 3131
+ 82 3132
+ 285 1431
+ 255 3134
+ 98 3135
= 3136 1
+ 82 3131
+ 252 3138
+ 98 3134
+ 255 3140
= 3141 307
spec 1552 1429 1553
refl 3139
law 3144
subst 3142 3138 2963 3143 3145
spec 901 3131 902
subst 3137 3139 2964 3146 3147
= 2521 381
= 2520 1
+ 255 259
+ 252 256
+ 3151 3152
+ 285 295
+ 3154 3151
= 3155 1
+ 252 1429
+ 255 3157
spec 1573 1429 1574
+ 259 3152
+ 255 3160
+ 295 3151
+ 285 3162
= 3163 332
= 3162 1
+ 252 1451
+ 295 259
+ 255 3167
= 3168 307
refl 3166
law 3170
subst 3169 1451 1429 1455 3171
spec 1894 256 1895
subst 3165 3166 3157 3172 3173
refl 3161
law 3175
subst 3164 3160 3157 3174 3176
+ 3154 1
= 3178 1884
spec 690 259 691
spec 3179 3152 3180
subst 3156 3161 3158 3177 3181
subst 3156 3158 3132 3159 3182
+ 3151 2499
+ 3154 2498
= 3185 3178
= 2498 1
* 74 892
+ 5 96
* 76 3189
= 3190 1
+ 84 99
+ 83 97
= 3193 1
+ 252 99
+ 255 97
= 3196 307
refl 3195
law 3198
subst 3197 99 256 1459 3199
= 3193 1463
refl 3192
law 3202
subst 3201 84 252 917 3203
subst 3194 3195 3152 3200 3204
spec 1617 98 1623
subst 3191 3192 3152 3205 3206
= 2498 77
spec 1673 1 1674
refl 2499
law 3210
subst 3208 381 892 3209 3211
subst 3187 3188 3152 3207 3212
refl 3184
law 3214
subst 3186 2499 3152 3213 3215
+ 1 2498
= 2520 3217
= 2484 1
+ 17 81
* 118 3220
= 3221 1
+ 223 228
= 3223 1
+ 285 228
= 3225 332
refl 3196
law 3227
subst 3226 97 259 1465 3228
= 3223 2356
refl 3193
law 3231
subst 3230 83 255 926 3232
subst 3224 3196 3151 3229 3233
spec 1663 96 1669
subst 3222 3193 3151 3234 3235
= 2484 119
spec 1629 5 1630
refl 2498
law 3239
subst 3237 672 3189 3238 3240
subst 3219 3190 3151 3236 3241
refl 2500
law 3243
subst 3218 2498 3151 3242 3244
subst 3150 3184 3153 3216 3245
subst 3150 3153 3132 3183 3246
refl 2501
law 3248
subst 3149 2500 3132 3247 3249
subst 3130 3133 2964 3148 3250
refl 3127
law 3252
subst 3129 2501 2964 3251 3253
+ 1 2521
= 2522 3255
refl 2502
law 3257
subst 3256 106 275 987 3258
subst 2961 3127 2965 3254 3259
subst 2961 2965 2572 3126 3260
refl 2550
law 3262
subst 2960 2502 2572 3261 3263
subst 2565 2839 2573 2958 3264
subst 2565 2573 270 2838 3265
subst 2564 2550 270 3266 3263
+ 258 279
+ 257 3268
+ 256 3269
+ 17 3270
+ 254 3271
+ 253 3272
+ 3273 787
+ 287 296
+ 286 3275
+ 259 3276
+ 82 3277
+ 294 3278
+ 293 3279
+ 3280 791
= 3281 1
+ 3272 787
+ 253 3283
+ 3279 791
+ 293 3285
= 3286 328
= 3285 1
+ 3271 787
+ 254 3289
+ 3278 791
+ 294 3291
= 3292 330
= 3291 1
+ 3270 787
+ 17 3295
+ 3277 791
+ 82 3297
= 3298 379
= 3297 1
+ 3269 787
+ 256 3301
+ 3276 791
+ 259 3303
= 3304 443
= 3303 1
+ 82 262
+ 255 3307
+ 252 3308
+ 257 3309
+ 98 315
+ 285 3311
+ 255 3312
+ 286 3313
= 3314 1
+ 257 3308
+ 252 3316
+ 286 3312
+ 255 3318
= 3319 307
= 3318 1
+ 257 3307
+ 255 3322
+ 286 3311
+ 285 3324
= 3325 332
spec 758 262 759
refl 3323
law 3328
subst 3326 3322 1772 3327 3329
spec 766 3307 767
subst 3321 3323 1773 3330 3331
refl 3317
law 3333
subst 3320 3316 1773 3332 3334
spec 775 3308 776
subst 3315 3317 1774 3335 3336
+ 3268 787
+ 257 3338
+ 3275 791
+ 286 3340
= 3341 445
= 3340 1
+ 82 261
+ 255 3344
+ 252 3345
+ 258 3346
+ 98 314
+ 285 3348
+ 255 3349
+ 287 3350
= 3351 1
+ 258 3345
+ 252 3353
+ 287 3349
+ 255 3355
= 3356 307
= 3355 1
+ 258 3344
+ 255 3359
+ 287 3348
+ 285 3361
= 3362 332
spec 807 261 808
refl 3360
law 3365
subst 3363 3359 3307 3364 3366
spec 815 3344 816
subst 3358 3360 3308 3367 3368
refl 3354
law 3370
subst 3357 3353 3308 3369 3371
spec 824 3345 825
subst 3352 3354 3309 3372 3373
+ 279 787
+ 258 3375
+ 296 791
+ 287 3377
= 3378 519
= 3377 1
+ 82 260
+ 255 3381
+ 252 3382
+ 259 3383
+ 98 313
+ 285 3385
+ 255 3386
+ 295 3387
= 3388 1
+ 259 3382
+ 252 3390
+ 295 3386
+ 255 3392
= 3393 307
= 3392 1
+ 259 3381
+ 255 3396
+ 295 3385
+ 285 3398
= 3399 332
spec 1876 260 1877
refl 3397
law 3402
subst 3400 3396 3344 3401 3403
spec 1885 3381 1886
subst 3395 3397 3345 3404 3405
refl 3391
law 3407
subst 3394 3390 3345 3406 3408
spec 1894 3382 1895
subst 3389 3391 3346 3409 3410
+ 73 787
+ 259 3412
+ 74 791
+ 295 3414
= 3415 587
= 3414 1
+ 73 786
+ 252 3418
+ 74 790
+ 255 3420
= 3421 307
= 3420 1
+ 73 785
+ 255 3424
+ 74 789
+ 285 3426
= 3427 332
= 3426 1
+ 82 1928
+ 98 1930
= 3431 381
refl 3430
law 3433
subst 3432 1928 260 1933 3434
spec 1957 81 1958
subst 3429 3430 3381 3435 3436
refl 3425
law 3438
subst 3428 3424 3381 3437 3439
spec 1966 785 1967
subst 3423 3425 3382 3440 3441
refl 3419
law 3443
subst 3422 3418 3382 3442 3444
spec 1975 786 1976
subst 3417 3419 3383 3445 3446
refl 3413
law 3448
subst 3416 3412 3383 3447 3449
spec 1342 787 1347
subst 3380 3413 3384 3450 3451
subst 3380 3384 3346 3411 3452
refl 3376
law 3454
subst 3379 3375 3346 3453 3455
+ 3275 1
+ 287 1340
= 3457 3458
spec 645 279 646
spec 3459 787 3460
subst 3343 3376 3347 3456 3461
subst 3343 3347 3309 3374 3462
refl 3339
law 3464
subst 3342 3338 3309 3463 3465
+ 3276 1
+ 286 3457
= 3467 3468
spec 660 3268 661
spec 3469 787 3470
subst 3306 3339 3310 3466 3471
subst 3306 3310 1774 3337 3472
refl 3302
law 3474
subst 3305 3301 1774 3473 3475
+ 3277 1
+ 259 3467
= 3477 3478
spec 1359 3269 1360
spec 3479 787 3480
subst 3300 3302 1775 3476 3481
subst 3300 1775 1741 1814 3482
refl 3296
law 3484
subst 3299 3295 1741 3483 3485
+ 3278 1
+ 82 3477
= 3487 3488
spec 1999 3270 2000
spec 3489 787 3490
subst 3294 3296 1742 3486 3491
subst 3294 1742 1721 1765 3492
refl 3290
law 3494
subst 3293 3289 1721 3493 3495
+ 3279 1
+ 294 3487
= 3497 3498
spec 2013 3271 2014
spec 3499 787 3500
subst 3288 3290 1722 3496 3501
subst 3288 1722 1702 1733 3502
refl 3284
law 3504
subst 3287 3283 1702 3503 3505
+ 3280 1
+ 293 3497
= 3507 3508
spec 2026 3272 2027
spec 3509 787 3510
subst 3282 3284 1703 3506 3511
subst 3282 1703 270 1714 3512
+ 3273 2510
+ 3280 2547
= 3515 3507
= 2547 1
+ 787 0
add0 787
law 3519
+ 787 2509
+ 791 2546
+ 791 1
= 3522 3523
= 2546 1
* 1246 0
mul0 1246
law 3527
= 2546 726
refl 2509
law 3530
subst 3529 80 1246 2948 3531
subst 3525 3526 0 3528 3532
refl 3521
law 3534
subst 3524 2509 0 3533 3535
+ 1 2546
= 2547 3537
= 2544 1
* 787 45
* 791 45
= 3541 1
* 786 45
+ 2060 3543
* 790 45
+ 2063 3545
= 3546 1
+ 252 3543
+ 255 3545
= 3549 307
= 3545 1
* 785 45
+ 2063 3552
* 789 45
+ 2073 3554
= 3555 1
+ 255 3552
+ 285 3554
= 3558 332
= 3554 1
+ 1031 2103
+ 2083 1050
= 3562 1
+ 82 2103
+ 98 1050
= 3565 381
refl 3564
law 3567
subst 3566 2103 81 2111 3568
= 3562 2115
refl 3561
law 3571
subst 3570 1031 82 2164 3572
subst 3563 3564 785 3569 3573
* 789 1
+ 1123 2124
= 3575 3576
spec 2176 81 2177
spec 3577 45 3578
subst 3560 3561 785 3574 3579
refl 3557
law 3581
subst 3559 3552 785 3580 3582
+ 1 3554
= 3555 3584
refl 3553
law 3586
subst 3585 2063 255 2186 3587
subst 3556 3557 786 3583 3588
* 790 1
+ 2192 3575
= 3590 3591
spec 2199 785 2200
spec 3592 45 3593
subst 3551 3553 786 3589 3594
refl 3548
law 3596
subst 3550 3543 786 3595 3597
+ 1 3545
= 3546 3599
refl 3544
law 3601
subst 3600 2060 252 2209 3602
subst 3547 3548 787 3598 3603
* 791 1
+ 2215 3590
= 3605 3606
spec 2221 786 2222
spec 3607 45 3608
subst 3542 3544 787 3604 3609
= 2544 46
refl 2508
law 3612
subst 3611 87 787 2860 3613
subst 3539 3540 787 3610 3614
refl 2510
law 3616
subst 3538 2508 787 3615 3617
subst 3517 3521 3518 3536 3618
subst 3517 3518 787 3520 3619
refl 3514
law 3621
subst 3516 2510 787 3620 3622
+ 1 2547
= 2548 3624
= 2518 1
+ 17 942
+ 254 3627
+ 253 3628
+ 280 3629
+ 82 944
+ 294 3631
+ 293 3632
+ 297 3633
= 3634 1
+ 17 3269
+ 254 3636
+ 253 3637
+ 256 3638
+ 82 3276
+ 294 3640
+ 293 3641
+ 259 3642
= 3643 1
+ 256 3637
+ 253 3645
+ 259 3641
+ 293 3647
= 3648 328
= 3647 1
+ 256 3636
+ 254 3651
+ 259 3640
+ 294 3653
= 3654 330
spec 1212 3269 1218
refl 3652
law 3657
subst 3655 3651 3271 3656 3658
spec 1225 3636 1226
subst 3650 3652 3272 3659 3660
refl 3646
law 3662
subst 3649 3645 3272 3661 3663
spec 1234 3637 1235
subst 3644 3646 3273 3664 3665
+ 279 3629
+ 256 3667
+ 296 3633
+ 259 3669
= 3670 443
= 3669 1
+ 258 73
+ 257 3673
+ 17 3674
+ 254 3675
+ 253 3676
+ 259 3677
+ 287 74
+ 286 3679
+ 82 3680
+ 294 3681
+ 293 3682
+ 295 3683
= 3684 1
+ 259 3676
+ 253 3686
+ 295 3682
+ 293 3688
= 3689 328
= 3688 1
+ 259 3675
+ 254 3692
+ 295 3681
+ 294 3694
= 3695 330
= 3694 1
+ 259 3674
+ 17 3698
+ 295 3680
+ 82 3700
= 3701 379
= 3700 1
+ 259 3673
+ 257 3704
+ 295 3679
+ 286 3706
= 3707 445
spec 1859 73 1860
refl 3705
law 3710
subst 3708 3704 3268 3709 3711
spec 1867 3673 1868
subst 3703 3705 3269 3712 3713
refl 3699
law 3715
subst 3702 3698 3269 3714 3716
spec 1266 3674 1273
subst 3697 3699 3636 3717 3718
refl 3693
law 3720
subst 3696 3692 3636 3719 3721
spec 1280 3675 1281
subst 3691 3693 3637 3722 3723
refl 3687
law 3725
subst 3690 3686 3637 3724 3726
spec 1289 3676 1290
subst 3685 3687 3638 3727 3728
+ 73 3629
+ 259 3730
+ 74 3633
+ 295 3732
= 3733 587
= 3732 1
+ 73 3628
+ 253 3736
+ 74 3632
+ 293 3738
= 3739 328
= 3738 1
+ 73 3627
+ 254 3742
+ 74 3631
+ 294 3744
= 3745 330
= 3744 1
+ 73 942
+ 17 3748
+ 74 944
+ 82 3750
= 3751 379
= 3750 1
+ 73 258
+ 257 3754
+ 74 287
+ 286 3756
= 3757 445
spec 1310 258 1311
refl 3755
law 3760
subst 3758 3754 3673 3759 3761
spec 1948 258 1949
subst 3753 3755 3674 3762 3763
refl 3749
law 3765
subst 3752 3748 3674 3764 3766
spec 2271 942 2272
subst 3747 3749 3675 3767 3768
refl 3743
law 3770
subst 3746 3742 3675 3769 3771
spec 1318 3627 1325
subst 3741 3743 3676 3772 3773
refl 3737
law 3775
subst 3740 3736 3676 3774 3776
spec 1333 3628 1334
subst 3735 3737 3677 3777 3778
refl 3731
law 3780
subst 3734 3730 3677 3779 3781
spec 1342 3629 1347
subst 3672 3731 3678 3782 3783
subst 3672 3678 3638 3729 3784
refl 3668
law 3786
subst 3671 3667 3638 3785 3787
spec 1356 3629 1361
subst 3635 3668 3639 3788 3789
subst 3635 3639 3273 3666 3790
+ 280 2496
+ 297 2517
= 3793 1354
= 2517 1
+ 254 942
+ 253 3796
+ 17 3797
+ 294 944
+ 293 3799
+ 82 3800
= 3801 1
+ 17 3796
+ 253 3803
+ 82 3799
+ 293 3805
= 3806 328
spec 2301 942 2302
refl 3804
law 3809
subst 3807 3803 3628 3808 3810
spec 1388 3796 1394
subst 3802 3804 3629 3811 3812
= 2517 379
= 2516 1
+ 254 258
+ 253 257
+ 3816 3817
+ 294 287
+ 293 286
+ 3819 3820
= 3821 1
+ 253 942
+ 254 3823
spec 2322 942 2323
+ 258 3817
+ 254 3826
+ 287 3820
+ 294 3828
= 3829 330
= 3828 1
+ 253 964
+ 287 286
+ 293 3833
= 3834 328
refl 3832
law 3836
subst 3835 964 942 968 3837
spec 554 257 555
subst 3831 3832 3823 3838 3839
refl 3827
law 3841
subst 3830 3826 3823 3840 3842
+ 3819 1
= 3844 544
spec 2013 258 2014
spec 3845 3817 3846
subst 3822 3827 3824 3843 3847
subst 3822 3824 3797 3825 3848
+ 3816 2494
+ 3819 2515
= 3851 3844
= 2515 1
* 76 892
* 118 3189
= 3855 1
+ 77 104
+ 123 220
= 3858 1
+ 253 104
+ 293 220
= 3861 328
refl 3860
law 3863
subst 3862 104 257 972 3864
= 3858 976
refl 3857
law 3867
subst 3866 77 253 1407 3868
subst 3859 3860 3817 3865 3869
spec 1620 98 2362
subst 3856 3857 3817 3870 3871
= 2515 119
refl 2494
law 3874
subst 3873 381 892 3209 3875
subst 3853 3854 3817 3872 3876
refl 3850
law 3878
subst 3852 2494 3817 3877 3879
+ 1 2515
= 2516 3881
= 2480 1
* 74 3189
* 76 3220
= 3885 1
+ 75 103
+ 231 219
= 3888 1
+ 254 103
+ 294 219
= 3891 330
refl 3890
law 3893
subst 3892 103 258 978 3894
= 3888 1609
refl 3887
law 3897
subst 3896 75 254 1413 3898
subst 3889 3890 3816 3895 3899
spec 2395 96 2396
subst 3886 3887 3816 3900 3901
= 2480 77
refl 2493
law 3904
subst 3903 672 3189 3238 3905
subst 3883 3884 3816 3902 3906
refl 2495
law 3908
subst 3882 2493 3816 3907 3909
subst 3815 3850 3818 3880 3910
subst 3815 3818 3797 3849 3911
refl 2496
law 3913
subst 3814 2495 3797 3912 3914
subst 3795 3798 3629 3813 3915
refl 3792
law 3917
subst 3794 2496 3629 3916 3918
+ 1 2517
= 2518 3920
refl 2497
law 3922
subst 3921 101 280 1474 3923
subst 3626 3792 3630 3919 3924
subst 3626 3630 3273 3791 3925
refl 2512
law 3927
subst 3625 2497 3273 3926 3928
subst 2549 3514 3274 3623 3929
subst 2549 3274 270 3513 3930
subst 2549 270 2550 3267 3931
subst 2549 2550 2513 2562 3932
mp 2514 2542 3933
intro 3934
+ 46 2554
+ 2544 726
= 3936 3937
= 1 2545
subst 3939 80 87 117 2946
+ 2508 2506
refl 3941
law 3942
subst 3938 87 80 3940 3943
mp 2511 3935 3944
mp 2503 2504 3945
intro 3946
mp 2491 2492 3947
intro 3948
mp 2478 117 3949
intro 3950
gen 3951
mp 91 117 3952
intro 3953
dne 3954
mp 2462 117 3955
intro 3956
gen 3957
mp 94 117 3958
intro 3959
dne 3960
intro 3961
mp 115 2453 3962
intro 3963
gen 3964
gen 3965
gen 3966
gen 3967
gen 3968
gen 3969
gen 3970
gen 3971
intro 3972
+ 82 17
* 3974 5
= 3975 1
* 1 18
* 5 3974
= 3978 1
* 1 17
+ 3980 55
* 5 82
* 5 17
+ 3982 3983
= 3984 1
+ 61 55
* 82 5
+ 3987 3983
+ 3987 1
= 3988 3989
spec 57 1 117
spec 56 5 3991
refl 3986
law 3993
subst 3990 55 50 3992 3994
+ 1 3983
= 3984 3996
spec 56 17 3991
refl 3981
law 3999
subst 3997 3980 61 3998 4000
subst 3985 3986 68 3995 4001
* 5 379
+ 3982 50
= 4003 4004
spec 65 1 117
spec 64 17 4006
spec 4005 5 4007
subst 3979 3981 68 4002 4008
* 3974 1
* 1 3974
= 4010 4011
spec 57 18 117
spec 4012 1 4013
subst 3976 3977 68 4009 4014
gen 4015
gen 4016
gen 4017
mp 72 3973 4018
intro 4019
s 1
+ 5 4021
* 17 4022
* 17 4021
+ 60 4024
= 4023 4025
imp 63 4026
all 4027
+ 1 0
* 5 4029
* 5 0
+ 50 4031
= 4030 4032
ind 63
+ 5 0
* 17 4035
= 4036 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 4040 4041
* 17 0
= 1 4043
mul0 5
law 4045
refl 4031
law 4047
subst 4044 4031 0 4046 4048
refl 4039
law 4050
subst 4042 0 4031 4049 4051
= 1 4040
add0 50
law 4054
subst 4053 4039 50 4055 4051
subst 4038 4039 4032 4052 4056
= 4036 61
add0 1
law 4059
refl 4030
law 4061
subst 4058 4029 1 4060 4062
subst 4037 50 4032 4057 4063
mp 4033 4034 4064
+ 17 6
* 82 4066
= 4067 1
* 17 9
s 18
* 82 4070
= 4071 1
+ 59 17
* 82 18
+ 4074 82
= 4075 1
+ 62 17
* 82 17
+ 4078 3987
+ 4079 82
= 4080 1
+ 61 17
+ 60 4082
+ 3987 82
+ 4078 4084
+ 4078 1
= 4085 4086
* 82 6
= 1 4088
mulS 17 1
law 4090
refl 4024
law 4092
subst 4089 4024 4082 4091 4093
refl 4083
law 4095
subst 4087 4082 4024 4094 4096
+ 4079 1
+ 4078 3989
= 4098 4099
* 98 82
+ 4101 5
+ 4102 1
+ 4101 8
= 4103 4104
all 4105
spec 23 60 117
spec 4106 61 4107
spec 4100 17 4108
subst 4081 4083 4025 4097 4109
= 4075 1379
refl 4073
law 4112
subst 4111 59 62 117 4113
subst 4076 4077 4025 4110 4114
mulS 17 8
law 4116
subst 4072 4073 4025 4115 4117
= 4067 1119
addS 5 1
law 4120
refl 4023
law 4122
subst 4119 4022 9 4121 4123
subst 4068 4069 4025 4118 4124
intro 4125
gen 4126
mp 4028 4065 4127
gen 4128
gen 4129
mp 66 4020 4130
intro 4131
* 5 4021
* 4021 5
= 4133 4134
imp 56 4135
all 4136
= 726 42
ind 56
= 4031 1
* 0 5
= 1 4141
spec 43 1 117
refl 42
law 4144
subst 4142 42 0 4143 4145
mul0 1
law 4147
subst 4140 0 42 4146 4148
mp 4138 4139 4149
* 17 6
= 4151 1
+ 50 5
+ 60 17
= 4154 1
+ 55 5
* 6 17
= 1 4157
spec 53 1 117
spec 52 5 4159
refl 4134
law 4161
subst 4158 4134 4156 4160 4162
+ 1 17
= 4154 4164
refl 4153
law 4166
subst 4165 50 55 117 4167
subst 4155 4156 4134 4163 4168
mulS 5 1
law 4170
subst 4152 4153 4134 4169 4171
intro 4172
gen 4173
mp 4137 4150 4174
gen 4175
mp 58 4132 4176
intro 4177
* 6 4021
+ 4133 4021
= 4179 4180
imp 52 4181
all 4182
* 4021 0
+ 726 0
= 4184 4185
ind 52
* 6 0
= 4188 1
= 0 1
+ 4031 0
= 1 4191
add0 726
law 4193
refl 4185
law 4195
subst 4192 4185 726 4194 4196
= 1 4031
refl 726
law 4199
subst 4198 726 0 4148 4200
subst 4190 726 4185 4197 4201
mul0 4021
law 4203
subst 4189 0 4185 4202 4204
mp 4186 4187 4205
s 17
* 4207 6
= 4208 1
+ 49 6
* 4207 5
+ 4211 4207
= 4212 1
+ 51 6
+ 60 5
+ 4215 4207
= 4216 1
+ 51 5
s 4218
+ 4215 17
s 4220
= 4221 1
+ 4153 1
s 4223
+ 4154 5
s 4225
= 4226 1
+ 4153 4021
+ 4154 6
+ 1 6
= 4229 4230
= 1 4151
refl 4133
law 4233
subst 4232 4133 4153 4171 4234
refl 4228
law 4236
subst 4231 4153 4133 4235 4237
= 1 4229
addS 4153 1
law 4240
subst 4239 4228 4224 4241 4237
subst 4227 4228 4180 4238 4242
= 4221 4021
+ 4215 1
+ 4041 5
= 4245 4246
+ 4078 5
+ 4248 1
+ 4086 5
= 4249 4250
all 4251
spec 29 50 117
spec 4252 1 4253
spec 4247 5 4254
refl 4219
law 4256
subst 4244 4218 4223 4255 4257
subst 4222 4224 4180 4243 4258
addS 51 5
law 4260
subst 4217 4219 4180 4259 4261
+ 1 4207
= 4212 4263
refl 4210
law 4265
subst 4264 49 51 117 4266
subst 4213 4214 4180 4262 4267
mulS 6 1
law 4269
subst 4209 4210 4180 4268 4270
intro 4271
gen 4272
mp 4183 4206 4273
gen 4274
mp 54 4178 4275
intro 4276
* 5 45
= 4278 1
+ 726 1
+ 4031 5
= 4281 1
spec 3 1 117
= 4281 13
refl 4280
law 4285
subst 4284 726 0 4148 4286
subst 4282 2 1 4283 4287
mulS 1 0
law 4289
subst 4279 4280 1 4288 4290
gen 4291
mp 48 4277 4292
intro 4293
* 0 4021
= 4295 0
imp 43 4296
all 4297
* 0 0
= 4299 0
ind 43
mul0 0
law 4302
mp 4300 4301 4303
* 0 6
= 4305 1
+ 42 0
+ 4141 0
= 4308 1
add0 42
law 4310
subst 4309 42 0 117 4311
mulS 0 1
law 4313
subst 4306 4307 0 4312 4314
intro 4315
gen 4316
mp 4298 4304 4317
mp 44 4294 4318
intro 4319
+ 17 4021
= 4321 4022
imp 4322 37
imp 38 4323
all 4324
= 4035 4029
= 5 1
imp 4326 4327
ind 38
= 17 1
+ 17 0
= 4331 1
subst 4332 4029 1 4060 117
= 1 4331
add0 5
law 4335
refl 4035
law 4337
subst 4334 4035 5 4336 4338
subst 4330 4035 1 4333 4339
intro 4340
mp 4328 4329 4341
s 25
= 4343 9
inj 25 8
law 4345
+ 82 5
s 4347
= 4348 1
+ 82 6
= 4350 1
subst 4351 4022 9 4121 117
= 1 4350
addS 17 1
law 4354
refl 4321
law 4356
subst 4353 4321 4343 4355 4357
subst 4349 4321 9 4352 4358
mp 4344 4346 4359
mp 36 117 4360
intro 4361
intro 4362
gen 4363
mp 4325 4342 4364
gen 4365
gen 4366
mp 41 4320 4367
intro 4368
+ 82 18
= 4370 1
+ 3974 5
= 4372 1
+ 5 17
+ 4374 1
+ 17 82
+ 4376 1
+ 17 379
= 4377 4378
+ 4347 1
+ 82 8
= 4380 4381
all 4382
spec 23 5 117
spec 4383 17 4384
spec 4379 1 4385
= 4372 13
spec 1380 5 1381
refl 19
law 4389
subst 4387 18 4374 4388 4390
subst 4373 4375 31 4386 4391
= 1 4372
+ 3974 1
+ 82 25
= 4394 4395
spec 1999 5 2000
spec 4396 1 4397
subst 4393 19 20 4398 4390
subst 4371 19 31 4392 4399
gen 4400
gen 4401
gen 4402
mp 35 4369 4403
intro 4404
+ 17 13
+ 4347 17
= 1 4407
spec 1999 1 2000
spec 4382 5 4409
refl 26
law 4411
subst 4408 26 4406 4410 4412
= 4370 379
= 25 4164
spec 15 5 117
spec 4415 1 4416
refl 20
law 4418
subst 4414 8 13 4417 4419
subst 4371 4406 26 4413 4420
subst 4373 20 26 4421 4398
gen 4422
gen 4423
gen 4424
mp 30 4405 4425
intro 4426
+ 18 4021
+ 17 4022
= 4428 4429
imp 21 4430
all 4431
+ 8 0
+ 5 4029
= 4433 4434
ind 21
+ 18 0
= 4437 1
= 18 25
= 1 4035
refl 4029
law 4441
subst 4440 4029 1 4060 4442
refl 8
law 4444
subst 4439 1 4029 4443 4445
add0 8
law 4447
subst 4438 8 4434 4446 4448
mp 4435 4436 4449
+ 3974 6
= 4451 1
s 19
s 4372
= 4454 1
s 20
s 4370
= 4457 1
+ 17 9
+ 82 4070
= 4460 379
= 1 4066
refl 4022
law 4463
subst 4462 4022 9 4121 4464
refl 4459
law 4466
subst 4461 9 4022 4465 4467
= 1 4460
addS 17 8
law 4470
subst 4469 4459 4456 4471 4467
subst 4458 4459 4429 4468 4472
= 4454 4021
refl 4453
law 4475
subst 4474 19 20 117 4476
subst 4455 4456 4429 4473 4477
addS 18 1
law 4479
subst 4452 4453 4429 4478 4480
intro 4481
gen 4482
mp 4432 4450 4483
gen 4484
gen 4485
mp 24 4427 4486
intro 4487
+ 4021 5
= 4022 4489
imp 14 4490
all 4491
= 4029 2
ind 14
= 4035 1
+ 0 5
= 1 4496
refl 2
law 4498
subst 4497 2 1 4283 4499
subst 4495 1 2 4500 4060
mp 4493 4494 4501
= 4066 1
= 4070 1
s 13
+ 6 17
= 1 4506
spec 11 1 117
spec 10 5 4508
refl 4489
law 4510
subst 4507 4489 4505 4509 4511
= 4070 4021
refl 9
law 4514
subst 4513 8 13 117 4515
subst 4504 4505 4489 4512 4516
subst 4503 9 4489 4517 4121
intro 4518
gen 4519
mp 4492 4502 4520
gen 4521
mp 16 4488 4522
intro 4523
+ 6 4021
s 4022
= 4525 4526
imp 10 4527
all 4528
+ 4021 0
s 4029
= 4530 4531
ind 10
+ 6 0
= 4534 1
= 6 4021
refl 4021
law 4537
subst 4536 1 4029 4443 4538
add0 4021
law 4540
subst 4535 4021 4531 4539 4541
mp 4532 4533 4542
+ 4207 6
= 4544 1
s 7
+ 4207 5
s 4547
= 4548 1
s 9
s 4070
= 4551 4021
refl 4550
law 4553
subst 4552 9 4022 4465 4554
= 4548 4021
refl 4546
law 4557
subst 4556 7 9 117 4558
subst 4549 4550 4526 4555 4559
addS 6 1
law 4561
subst 4545 4546 4526 4560 4562
intro 4563
gen 4564
mp 4529 4543 4565
gen 4566
mp 12 4524 4567
intro 4568
+ 0 4021
= 4570 4021
imp 3 4571
all 4572
+ 0 0
= 4574 0
ind 3
add0 0
law 4577
mp 4575 4576 4578
+ 0 6
= 4580 1
s 2
s 4496
= 4583 4021
refl 4582
law 4585
subst 4584 2 1 117 4586
addS 0 1
law 4588
subst 4581 4582 4021 4587 4589
intro 4590
gen 4591
mp 4573 4579 4592
mp 4 4569 4593"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, ((((n2 + ((n0 * n4) + (n1 * n5))) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((n3 + ((n1 * n4) + (n0 * n5))) + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((n2 + ((n0 * n4) + (n1 * n5))) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((n3 + ((n1 * n4) + (n0 * n5))) + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (∃ n9 : Nat, (((n2 + ((n0 * n4) + (n1 * n5))) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((n3 + ((n1 * n4) + (n0 * n5))) + (n6 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((n2 + ((n0 * n4) + (n1 * n5))) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((n3 + ((n1 * n4) + (n0 * n5))) + (n6 + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
