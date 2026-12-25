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
v n6
v n1
* 2 3
v n7
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n4
v n3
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
+ 11 8
+ 12 26
+ 0 15
+ 1 28
= 27 29
imp 30 19
all 31
imp 32 19
imp 33 19
all 34
imp 35 19
imp 25 36
all 37
all 38
all 39
all 40
all 41
all 42"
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
hyp
v n8
* 96 1
+ 83 97
+ 73 98
+ 81 99
* 96 5
+ 101 77
+ 74 102
+ 82 103
= 100 104
imp 105 89
all 106
imp 107 89
imp 108 89
all 109
imp 110 89
v n9
* 112 1
+ 101 113
+ 74 114
+ 73 115
* 112 5
+ 117 97
+ 76 118
+ 81 119
= 116 120
imp 121 89
all 122
imp 123 89
imp 124 89
all 125
imp 126 89
spec 125 1 95
+ 84 83
+ 81 129
+ 82 130
+ 77 75
+ 73 132
+ 17 133
= 131 134
spec 106 5 95
* 80 0
* 87 45
+ 137 138
* 87 0
* 80 45
+ 140 141
= 139 142
+ 131 142
+ 134 142
= 144 145
* 96 17
+ 83 147
+ 73 148
+ 81 149
+ 150 1
* 76 17
+ 101 152
+ 74 153
+ 82 154
+ 155 1
= 151 156
= 150 155
imp 157 158
* 112 82
+ 147 160
+ 74 161
+ 73 162
+ 163 1
= 164 8
= 163 5
imp 165 166
all 167
spec 40 131 95
spec 168 134 169
spec 159 142 170
mp 146 171 95
intro 172
+ 147 83
+ 81 174
+ 73 175
* 176 0
+ 152 101
+ 82 178
+ 74 179
* 180 45
+ 177 181
+ 150 182
= 183 1
+ 134 139
+ 155 182
= 156 186
* 180 0
* 176 45
+ 188 189
= 1 190
refl 139
law 192
subst 191 139 142 95 193
refl 145
law 195
subst 187 142 139 194 196
* 1 74
* 1 76
* 5 74
* 5 76
+ 81 73
+ 82 202
+ 17 203
+ 201 204
+ 200 205
+ 199 206
+ 198 207
+ 155 190
= 1 209
= 209 1
+ 17 73
+ 200 212
+ 199 213
+ 82 81
+ 201 215
+ 198 216
+ 214 217
* 5 96
* 17 76
+ 82 74
+ 220 221
+ 219 222
* 17 96
+ 224 202
+ 201 225
+ 223 226
= 227 1
+ 198 206
+ 199 229
+ 201 1
+ 219 231
+ 219 1
+ 201 233
= 232 234
* 17 112
+ 236 8
+ 236 1
+ 5 238
= 237 239
all 240
spec 34 199 95
spec 241 198 242
spec 235 206 243
+ 213 217
+ 199 245
+ 222 226
+ 219 247
= 248 233
= 247 1
+ 198 205
+ 200 251
+ 220 231
+ 220 1
+ 201 254
= 253 255
* 82 96
+ 257 8
+ 257 1
+ 5 259
= 258 260
all 261
spec 34 200 95
spec 262 198 263
spec 256 205 264
+ 212 217
+ 200 266
+ 221 226
+ 220 268
= 269 254
= 268 1
+ 201 203
+ 198 272
+ 17 273
+ 73 74
+ 81 275
+ 224 276
+ 201 277
+ 82 278
= 279 1
+ 17 272
+ 198 281
+ 82 277
+ 201 283
= 284 231
+ 224 1
+ 82 286
+ 82 1
+ 224 288
= 287 289
+ 81 8
+ 81 1
+ 5 292
= 291 293
all 294
spec 34 17 95
spec 295 201 296
spec 290 203 297
refl 282
law 299
subst 285 281 205 298 300
+ 82 231
+ 201 288
= 302 303
spec 295 198 296
spec 304 272 305
subst 280 282 251 301 306
+ 73 217
+ 17 308
+ 74 226
+ 82 310
= 311 288
= 310 1
+ 73 216
+ 198 314
+ 74 225
+ 201 316
= 317 231
= 316 1
+ 73 215
+ 201 320
+ 74 202
+ 224 322
= 323 286
= 322 1
+ 73 81
+ 82 326
+ 74 73
+ 81 328
= 329 292
+ 74 1
+ 1 74
= 331 332
spec 15 73 95
spec 333 81 334
refl 327
law 336
subst 330 326 202 335 337
+ 74 292
+ 81 331
= 339 340
+ 76 8
+ 76 1
+ 5 343
= 342 344
all 345
spec 34 73 95
spec 346 82 347
spec 341 81 348
subst 325 327 203 338 349
refl 321
law 351
subst 324 320 203 350 352
+ 74 286
+ 224 331
= 354 355
spec 346 201 347
spec 356 215 357
subst 319 321 272 353 358
refl 315
law 360
subst 318 314 272 359 361
+ 74 231
+ 201 331
= 363 364
spec 346 198 347
spec 365 216 366
subst 313 315 273 362 367
refl 309
law 369
subst 312 308 273 368 370
+ 221 1
+ 82 331
= 372 373
+ 81 5
+ 375 1
= 376 291
all 377
spec 23 17 95
spec 378 73 379
spec 374 217 380
subst 271 309 274 371 381
subst 271 274 251 307 382
refl 267
law 384
subst 270 266 251 383 385
+ 222 1
+ 220 372
= 387 388
+ 257 5
+ 390 1
= 391 258
all 392
spec 23 200 95
spec 393 212 394
spec 389 217 395
subst 250 267 252 386 396
subst 250 252 229 265 397
refl 246
law 399
subst 249 245 229 398 400
+ 223 1
+ 219 387
= 402 403
+ 236 5
+ 405 1
= 406 237
all 407
spec 23 199 95
spec 408 213 409
spec 404 217 410
subst 228 246 230 401 411
subst 228 230 208 244 412
+ 214 139
+ 223 190
= 415 402
= 190 1
+ 0 217
spec 3 217 95
+ 0 138
+ 0 189
= 421 2
= 189 1
* 217 45
* 226 45
= 425 1
* 198 45
* 216 45
+ 427 428
* 201 45
* 225 45
+ 430 431
= 432 1
+ 198 428
+ 201 431
= 435 231
= 431 1
* 215 45
+ 430 438
* 224 45
* 202 45
+ 440 441
= 442 1
+ 201 438
+ 224 441
= 445 286
= 441 1
* 82 45
* 81 45
+ 448 449
* 73 45
+ 449 451
= 452 1
+ 82 449
+ 81 451
= 455 292
spec 47 81 95
refl 454
law 458
subst 456 449 81 457 459
+ 1 451
= 452 461
spec 47 82 95
refl 450
law 464
subst 462 448 82 463 465
subst 453 454 215 460 466
* 202 1
* 81 1
* 73 1
+ 469 470
= 468 471
+ 73 5
* 473 1
+ 470 50
= 474 475
all 476
spec 71 82 95
spec 477 81 478
spec 472 45 479
subst 447 450 215 467 480
refl 444
law 482
subst 446 438 215 481 483
+ 1 441
= 442 485
spec 47 201 95
refl 439
law 488
subst 486 430 201 487 489
subst 443 444 216 484 490
* 225 1
* 224 1
+ 493 468
= 492 494
* 82 112
+ 496 5
* 497 1
* 496 1
+ 499 50
= 498 500
all 501
spec 71 201 95
spec 502 215 503
spec 495 45 504
subst 437 439 216 491 505
refl 434
law 507
subst 436 428 216 506 508
+ 1 431
= 432 510
spec 47 198 95
refl 429
law 513
subst 511 427 198 512 514
subst 433 434 217 509 515
* 226 1
* 201 1
+ 518 492
= 517 519
+ 224 5
* 521 1
+ 493 50
= 522 523
all 524
spec 71 198 95
spec 525 216 526
spec 520 45 527
subst 426 429 217 516 528
= 189 46
= 176 1
+ 201 82
+ 198 532
+ 81 533
+ 224 81
+ 201 535
+ 73 536
= 537 1
+ 81 532
+ 198 539
+ 73 535
+ 201 541
= 542 231
= 541 1
+ 81 82
+ 201 545
+ 224 326
= 547 286
+ 73 1
+ 1 73
= 549 550
spec 15 81 95
spec 551 82 552
refl 546
law 554
subst 548 545 215 553 555
+ 73 286
+ 224 549
= 557 558
+ 74 8
+ 5 331
= 560 561
all 562
spec 34 81 95
spec 563 201 564
spec 559 82 565
subst 544 546 216 556 566
refl 540
law 568
subst 543 539 216 567 569
+ 73 231
+ 201 549
= 571 572
spec 563 198 564
spec 573 532 574
subst 538 540 217 570 575
= 176 549
= 175 1
+ 198 201
+ 82 579
+ 201 224
+ 81 581
= 582 1
+ 82 201
+ 198 584
+ 81 224
+ 201 586
= 587 231
+ 1 81
= 292 589
spec 15 82 95
spec 590 201 591
refl 585
law 593
subst 588 584 532 592 594
+ 81 231
+ 201 292
= 596 597
+ 73 8
+ 5 549
= 599 600
all 601
spec 34 82 95
spec 602 198 603
spec 598 201 604
subst 583 585 533 595 605
= 175 292
= 174 1
+ 201 198
+ 1 224
= 286 610
spec 15 201 95
spec 611 198 612
+ 201 84
+ 224 83
= 615 286
= 77 199
spec 57 74 95
spec 617 1 618
refl 614
law 620
subst 616 84 198 619 621
+ 1 83
= 174 623
* 1 96
= 97 625
spec 57 76 95
spec 626 5 627
refl 85
law 629
subst 624 83 201 628 630
subst 608 614 609 622 631
subst 608 609 579 613 632
refl 86
law 634
subst 607 85 579 633 635
subst 578 580 533 606 636
refl 87
law 638
subst 577 86 533 637 639
subst 531 534 217 576 640
refl 138
law 642
subst 530 87 217 641 643
subst 423 424 217 529 644
refl 420
law 646
subst 422 138 217 645 647
+ 1 189
= 190 649
= 188 1
* 214 0
mul0 214
law 653
* 1 0
= 188 655
= 180 1
+ 200 17
+ 199 658
+ 73 659
+ 220 82
+ 219 661
+ 74 662
= 663 1
+ 73 658
+ 199 665
+ 74 661
+ 219 667
= 668 233
= 667 1
+ 73 17
+ 200 671
+ 74 82
+ 220 673
= 674 254
spec 333 17 334
refl 672
law 677
subst 675 671 212 676 678
+ 74 254
+ 220 331
= 680 681
spec 346 200 347
spec 682 17 683
subst 670 672 213 679 684
refl 666
law 686
subst 669 665 213 685 687
+ 74 233
+ 219 331
= 689 690
spec 346 199 347
spec 691 658 692
subst 664 666 214 688 693
= 180 331
= 179 1
+ 199 200
+ 17 697
+ 219 220
+ 82 699
= 700 1
+ 17 200
+ 199 702
+ 82 220
+ 219 704
= 705 233
+ 1 82
= 288 707
spec 15 17 95
spec 708 200 709
refl 703
law 711
subst 706 702 658 710 712
+ 82 233
+ 219 288
= 714 715
spec 295 199 296
spec 716 200 717
subst 701 703 659 713 718
= 179 288
= 178 1
+ 200 199
+ 1 220
= 254 723
spec 15 200 95
spec 724 199 725
+ 200 77
+ 220 101
= 728 254
spec 626 1 627
refl 727
law 731
subst 729 77 199 730 732
+ 1 101
= 178 734
spec 617 5 618
refl 78
law 737
subst 735 75 200 736 738
subst 721 727 722 733 739
subst 721 722 697 726 740
refl 79
law 742
subst 720 78 697 741 743
subst 696 698 659 719 744
refl 80
law 746
subst 695 79 659 745 747
subst 657 660 214 694 748
refl 137
law 750
subst 656 80 214 749 751
subst 651 652 0 654 752
subst 650 137 0 753 193
subst 417 420 418 648 754
subst 417 418 217 419 755
refl 414
law 757
subst 416 139 217 756 758
+ 1 190
= 209 760
= 155 1
+ 200 73
+ 199 763
+ 17 764
+ 220 74
+ 219 766
+ 82 767
= 768 1
+ 17 763
+ 199 770
+ 82 766
+ 219 772
= 773 233
+ 82 254
+ 220 288
= 775 776
spec 295 200 296
spec 777 73 778
refl 771
law 780
subst 774 770 213 779 781
spec 716 763 717
subst 769 771 214 782 783
= 155 288
= 154 1
+ 73 697
+ 74 699
= 788 1
+ 73 200
+ 199 790
+ 74 220
+ 219 792
= 793 233
spec 333 200 334
refl 791
law 796
subst 794 790 763 795 797
spec 691 200 692
subst 789 791 764 798 799
= 154 331
= 153 1
+ 199 75
+ 219 152
= 804 233
refl 803
law 806
subst 805 75 200 736 807
+ 1 152
= 153 809
refl 132
law 811
subst 810 77 199 730 812
subst 802 803 697 808 813
refl 133
law 815
subst 801 132 697 814 816
subst 786 787 764 800 817
refl 134
law 819
subst 785 133 764 818 820
subst 762 765 214 784 821
refl 185
law 823
subst 761 134 214 822 824
subst 211 414 218 759 825
subst 211 218 208 413 826
subst 210 185 208 827 824
+ 217 214
+ 226 223
= 830 1
+ 216 214
+ 198 832
+ 225 223
+ 201 834
= 835 231
= 834 1
+ 200 204
+ 199 838
+ 201 839
+ 82 276
+ 220 841
+ 219 842
+ 224 843
= 844 1
+ 201 838
+ 199 846
+ 224 842
+ 219 848
= 849 233
+ 224 254
+ 220 286
= 851 852
+ 496 8
+ 496 1
+ 5 855
= 854 856
all 857
spec 34 201 95
spec 858 200 859
spec 853 204 860
refl 847
law 862
subst 850 846 206 861 863
+ 224 233
+ 219 286
= 865 866
spec 858 199 859
spec 867 838 868
subst 845 847 207 864 869
+ 215 214
+ 201 871
+ 202 223
+ 224 873
= 874 286
= 873 1
+ 17 202
+ 200 877
+ 199 878
+ 82 879
+ 82 275
+ 220 881
+ 219 882
+ 81 883
= 884 1
+ 82 878
+ 199 886
+ 81 882
+ 219 888
= 889 233
= 888 1
+ 82 877
+ 200 892
+ 81 881
+ 220 894
= 895 254
+ 81 288
+ 82 292
= 897 898
spec 602 17 603
spec 899 202 900
refl 893
law 902
subst 896 892 204 901 903
+ 81 254
+ 220 292
= 905 906
spec 602 200 603
spec 907 877 908
subst 891 893 838 904 909
refl 887
law 911
subst 890 886 838 910 912
+ 81 233
+ 219 292
= 914 915
spec 602 199 603
spec 916 878 917
subst 885 887 839 913 918
+ 81 214
+ 82 920
+ 73 223
+ 81 922
= 923 292
= 922 1
+ 81 213
+ 199 926
+ 73 222
+ 219 928
= 929 233
= 928 1
+ 81 212
+ 200 932
+ 73 221
+ 220 934
= 935 254
+ 73 288
+ 82 549
= 937 938
spec 563 17 564
spec 939 73 940
refl 933
law 942
subst 936 932 877 941 943
+ 73 254
+ 220 549
= 945 946
spec 563 200 564
spec 947 212 948
subst 931 933 878 944 949
refl 927
law 951
subst 930 926 878 950 952
+ 73 233
+ 219 549
= 954 955
spec 563 199 564
spec 956 213 957
subst 925 927 879 953 958
refl 921
law 960
subst 924 920 879 959 961
+ 202 1
+ 81 549
= 963 964
+ 473 1
= 966 599
all 967
spec 23 82 95
spec 968 81 969
spec 965 214 970
subst 876 921 880 962 971
subst 876 880 839 919 972
refl 872
law 974
subst 875 871 839 973 975
+ 225 1
+ 224 963
= 977 978
+ 497 1
= 980 854
all 981
spec 23 201 95
spec 982 215 983
spec 979 214 984
subst 837 872 840 976 985
subst 837 840 207 870 986
refl 833
law 988
subst 836 832 207 987 989
+ 226 1
+ 201 977
= 991 992
+ 521 1
+ 224 8
= 994 995
all 996
spec 23 198 95
spec 997 216 998
spec 993 214 999
subst 831 833 208 990 1000
+ 217 142
+ 226 182
= 1003 991
= 182 1
+ 0 214
spec 3 214 95
+ 0 141
+ 0 181
= 1009 2
= 181 1
* 214 45
* 223 45
= 1013 1
* 199 45
* 213 45
+ 1015 1016
* 219 45
* 222 45
+ 1018 1019
= 1020 1
+ 199 1016
+ 219 1019
= 1023 233
= 1019 1
* 200 45
* 212 45
+ 1026 1027
* 220 45
* 221 45
+ 1029 1030
= 1031 1
+ 200 1027
+ 220 1030
= 1034 254
= 1030 1
* 17 45
+ 1037 451
* 74 45
+ 448 1039
= 1040 1
+ 17 451
+ 82 1039
= 1043 288
spec 47 73 95
refl 1042
law 1046
subst 1044 451 73 1045 1047
+ 1 1039
= 1040 1049
spec 47 17 95
refl 1038
law 1052
subst 1050 1037 17 1051 1053
subst 1041 1042 212 1048 1054
* 221 1
* 82 1
+ 1057 84
= 1056 1058
* 375 1
+ 469 50
= 1060 1061
all 1062
spec 71 17 95
spec 1063 73 1064
spec 1059 45 1065
subst 1036 1038 212 1055 1066
refl 1033
law 1068
subst 1035 1027 212 1067 1069
+ 1 1030
= 1031 1071
spec 47 200 95
refl 1028
law 1074
subst 1072 1026 200 1073 1075
subst 1032 1033 213 1070 1076
* 222 1
* 220 1
+ 1079 1056
= 1078 1080
* 390 1
* 257 1
+ 1083 50
= 1082 1084
all 1085
spec 71 200 95
spec 1086 212 1087
spec 1081 45 1088
subst 1025 1028 213 1077 1089
refl 1022
law 1091
subst 1024 1016 213 1090 1092
+ 1 1019
= 1020 1094
spec 47 199 95
refl 1017
law 1097
subst 1095 1015 199 1096 1098
subst 1021 1022 214 1093 1099
* 223 1
* 219 1
+ 1102 1078
= 1101 1103
* 405 1
* 236 1
+ 1106 50
= 1105 1107
all 1108
spec 71 199 95
spec 1109 213 1110
spec 1104 45 1111
subst 1014 1017 214 1100 1112
= 181 46
refl 141
law 1115
subst 1114 80 214 749 1116
subst 1011 1012 214 1113 1117
refl 1008
law 1119
subst 1010 141 214 1118 1120
+ 1 181
= 182 1122
= 177 1
* 217 0
mul0 217
law 1126
= 177 655
refl 140
law 1129
subst 1128 87 217 641 1130
subst 1124 1125 0 1127 1131
refl 142
law 1133
subst 1123 140 0 1132 1134
subst 1005 1008 1006 1121 1135
subst 1005 1006 214 1007 1136
refl 1002
law 1138
subst 1004 142 214 1137 1139
+ 1 182
= 183 1141
= 150 1
+ 201 81
+ 198 1144
+ 82 1145
+ 224 73
+ 201 1147
+ 81 1148
= 1149 1
+ 82 1144
+ 198 1151
+ 81 1147
+ 201 1153
= 1154 231
+ 81 286
+ 224 292
= 1156 1157
spec 602 201 603
spec 1158 81 1159
refl 1152
law 1161
subst 1155 1151 216 1160 1162
spec 598 1144 604
subst 1150 1152 217 1163 1164
= 150 292
= 149 1
+ 81 579
+ 73 581
= 1169 1
+ 81 201
+ 198 1171
+ 73 224
+ 201 1173
= 1174 231
spec 551 201 552
refl 1172
law 1177
subst 1175 1171 1144 1176 1178
spec 573 201 574
subst 1170 1172 1145 1179 1180
= 149 549
= 148 1
+ 198 83
+ 201 147
= 1185 231
refl 1184
law 1187
subst 1186 83 201 628 1188
+ 1 147
= 148 1190
refl 129
law 1192
subst 1191 84 198 619 1193
subst 1183 1184 579 1189 1194
refl 130
law 1196
subst 1182 129 579 1195 1197
subst 1167 1168 1145 1181 1198
refl 131
law 1200
subst 1166 130 1145 1199 1201
subst 1143 1146 217 1165 1202
refl 144
law 1204
subst 1142 131 217 1203 1205
subst 184 1002 829 1140 1206
subst 184 829 208 1001 1207
subst 184 208 185 828 1208
subst 184 185 145 197 1209
mp 146 173 1210
intro 1211
+ 655 189
+ 177 46
= 1213 1214
= 1 180
subst 1216 80 87 95 747
+ 140 138
refl 1218
law 1219
subst 1215 87 80 1217 1220
mp 143 1212 1221
mp 135 136 1222
intro 1223
mp 108 128 1224
intro 1225
mp 127 95 1226
intro 1227
gen 1228
mp 91 95 1229
intro 1230
dne 1231
mp 111 95 1232
intro 1233
gen 1234
mp 94 95 1235
intro 1236
dne 1237
intro 1238
gen 1239
gen 1240
gen 1241
gen 1242
gen 1243
gen 1244
intro 1245
+ 82 17
* 1247 5
= 1248 1
* 1 18
* 5 1247
= 1251 1
* 1 17
+ 1253 55
* 5 82
* 5 17
+ 1255 1256
= 1257 1
+ 61 55
* 82 5
+ 1260 1256
+ 1260 1
= 1261 1262
spec 57 1 95
spec 56 5 1264
refl 1259
law 1266
subst 1263 55 50 1265 1267
+ 1 1256
= 1257 1269
spec 56 17 1264
refl 1254
law 1272
subst 1270 1253 61 1271 1273
subst 1258 1259 68 1268 1274
* 5 288
+ 1255 50
= 1276 1277
spec 65 1 95
spec 64 17 1279
spec 1278 5 1280
subst 1252 1254 68 1275 1281
* 1247 1
* 1 1247
= 1283 1284
spec 57 18 95
spec 1285 1 1286
subst 1249 1250 68 1282 1287
gen 1288
gen 1289
gen 1290
mp 72 1246 1291
intro 1292
s 1
+ 5 1294
* 17 1295
* 17 1294
+ 60 1297
= 1296 1298
imp 63 1299
all 1300
+ 1 0
* 5 1302
* 5 0
+ 50 1304
= 1303 1305
ind 63
+ 5 0
* 17 1308
= 1309 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 1313 1314
* 17 0
= 1 1316
mul0 5
law 1318
refl 1304
law 1320
subst 1317 1304 0 1319 1321
refl 1312
law 1323
subst 1315 0 1304 1322 1324
= 1 1313
add0 50
law 1327
subst 1326 1312 50 1328 1324
subst 1311 1312 1305 1325 1329
= 1309 61
add0 1
law 1332
refl 1303
law 1334
subst 1331 1302 1 1333 1335
subst 1310 50 1305 1330 1336
mp 1306 1307 1337
+ 17 6
* 82 1339
= 1340 1
* 17 9
s 18
* 82 1343
= 1344 1
+ 59 17
* 82 18
+ 1347 82
= 1348 1
+ 62 17
* 82 17
+ 1351 1260
+ 1352 82
= 1353 1
+ 61 17
+ 60 1355
+ 1260 82
+ 1351 1357
+ 1351 1
= 1358 1359
* 82 6
= 1 1361
mulS 17 1
law 1363
refl 1297
law 1365
subst 1362 1297 1355 1364 1366
refl 1356
law 1368
subst 1360 1355 1297 1367 1369
+ 1352 1
+ 1351 1262
= 1371 1372
* 81 82
+ 1374 5
+ 1375 1
+ 1374 8
= 1376 1377
all 1378
spec 23 60 95
spec 1379 61 1380
spec 1373 17 1381
subst 1354 1356 1298 1370 1382
= 1348 707
refl 1346
law 1385
subst 1384 59 62 95 1386
subst 1349 1350 1298 1383 1387
mulS 17 8
law 1389
subst 1345 1346 1298 1388 1390
= 1340 1057
addS 5 1
law 1393
refl 1296
law 1395
subst 1392 1295 9 1394 1396
subst 1341 1342 1298 1391 1397
intro 1398
gen 1399
mp 1301 1338 1400
gen 1401
gen 1402
mp 66 1293 1403
intro 1404
* 5 1294
* 1294 5
= 1406 1407
imp 56 1408
all 1409
= 655 42
ind 56
= 1304 1
* 0 5
= 1 1414
spec 43 1 95
refl 42
law 1417
subst 1415 42 0 1416 1418
mul0 1
law 1420
subst 1413 0 42 1419 1421
mp 1411 1412 1422
* 17 6
= 1424 1
+ 50 5
+ 60 17
= 1427 1
+ 55 5
* 6 17
= 1 1430
spec 53 1 95
spec 52 5 1432
refl 1407
law 1434
subst 1431 1407 1429 1433 1435
+ 1 17
= 1427 1437
refl 1426
law 1439
subst 1438 50 55 95 1440
subst 1428 1429 1407 1436 1441
mulS 5 1
law 1443
subst 1425 1426 1407 1442 1444
intro 1445
gen 1446
mp 1410 1423 1447
gen 1448
mp 58 1405 1449
intro 1450
* 6 1294
+ 1406 1294
= 1452 1453
imp 52 1454
all 1455
* 1294 0
+ 655 0
= 1457 1458
ind 52
* 6 0
= 1461 1
= 0 1
+ 1304 0
= 1 1464
add0 655
law 1466
refl 1458
law 1468
subst 1465 1458 655 1467 1469
= 1 1304
refl 655
law 1472
subst 1471 655 0 1421 1473
subst 1463 655 1458 1470 1474
mul0 1294
law 1476
subst 1462 0 1458 1475 1477
mp 1459 1460 1478
s 17
* 1480 6
= 1481 1
+ 49 6
* 1480 5
+ 1484 1480
= 1485 1
+ 51 6
+ 60 5
+ 1488 1480
= 1489 1
+ 51 5
s 1491
+ 1488 17
s 1493
= 1494 1
+ 1426 1
s 1496
+ 1427 5
s 1498
= 1499 1
+ 1426 1294
+ 1427 6
+ 1 6
= 1502 1503
= 1 1424
refl 1406
law 1506
subst 1505 1406 1426 1444 1507
refl 1501
law 1509
subst 1504 1426 1406 1508 1510
= 1 1502
addS 1426 1
law 1513
subst 1512 1501 1497 1514 1510
subst 1500 1501 1453 1511 1515
= 1494 1294
+ 1488 1
+ 1314 5
= 1518 1519
+ 1351 5
+ 1521 1
+ 1359 5
= 1522 1523
all 1524
spec 29 50 95
spec 1525 1 1526
spec 1520 5 1527
refl 1492
law 1529
subst 1517 1491 1496 1528 1530
subst 1495 1497 1453 1516 1531
addS 51 5
law 1533
subst 1490 1492 1453 1532 1534
+ 1 1480
= 1485 1536
refl 1483
law 1538
subst 1537 49 51 95 1539
subst 1486 1487 1453 1535 1540
mulS 6 1
law 1542
subst 1482 1483 1453 1541 1543
intro 1544
gen 1545
mp 1456 1479 1546
gen 1547
mp 54 1451 1548
intro 1549
* 5 45
= 1551 1
+ 655 1
+ 1304 5
= 1554 1
spec 3 1 95
= 1554 13
refl 1553
law 1558
subst 1557 655 0 1421 1559
subst 1555 2 1 1556 1560
mulS 1 0
law 1562
subst 1552 1553 1 1561 1563
gen 1564
mp 48 1550 1565
intro 1566
* 0 1294
= 1568 0
imp 43 1569
all 1570
* 0 0
= 1572 0
ind 43
mul0 0
law 1575
mp 1573 1574 1576
* 0 6
= 1578 1
+ 42 0
+ 1414 0
= 1581 1
add0 42
law 1583
subst 1582 42 0 95 1584
mulS 0 1
law 1586
subst 1579 1580 0 1585 1587
intro 1588
gen 1589
mp 1571 1577 1590
mp 44 1567 1591
intro 1592
+ 17 1294
= 1594 1295
imp 1595 37
imp 38 1596
all 1597
= 1308 1302
= 5 1
imp 1599 1600
ind 38
= 17 1
+ 17 0
= 1604 1
subst 1605 1302 1 1333 95
= 1 1604
add0 5
law 1608
refl 1308
law 1610
subst 1607 1308 5 1609 1611
subst 1603 1308 1 1606 1612
intro 1613
mp 1601 1602 1614
s 25
= 1616 9
inj 25 8
law 1618
+ 82 5
s 1620
= 1621 1
+ 82 6
= 1623 1
subst 1624 1295 9 1394 95
= 1 1623
addS 17 1
law 1627
refl 1594
law 1629
subst 1626 1594 1616 1628 1630
subst 1622 1594 9 1625 1631
mp 1617 1619 1632
mp 36 95 1633
intro 1634
intro 1635
gen 1636
mp 1598 1615 1637
gen 1638
gen 1639
mp 41 1593 1640
intro 1641
+ 82 18
= 1643 1
+ 1247 5
= 1645 1
+ 5 17
+ 1647 1
+ 17 82
+ 1649 1
+ 17 288
= 1650 1651
+ 1620 1
+ 82 8
= 1653 1654
all 1655
spec 23 5 95
spec 1656 17 1657
spec 1652 1 1658
= 1645 13
spec 708 5 709
refl 19
law 1662
subst 1660 18 1647 1661 1663
subst 1646 1648 31 1659 1664
= 1 1645
+ 1247 1
+ 82 25
= 1667 1668
spec 378 5 379
spec 1669 1 1670
subst 1666 19 20 1671 1663
subst 1644 19 31 1665 1672
gen 1673
gen 1674
gen 1675
mp 35 1642 1676
intro 1677
+ 17 13
+ 1620 17
= 1 1680
spec 378 1 379
spec 1655 5 1682
refl 26
law 1684
subst 1681 26 1679 1683 1685
= 1643 288
= 25 1437
spec 15 5 95
spec 1688 1 1689
refl 20
law 1691
subst 1687 8 13 1690 1692
subst 1644 1679 26 1686 1693
subst 1646 20 26 1694 1671
gen 1695
gen 1696
gen 1697
mp 30 1678 1698
intro 1699
+ 18 1294
+ 17 1295
= 1701 1702
imp 21 1703
all 1704
+ 8 0
+ 5 1302
= 1706 1707
ind 21
+ 18 0
= 1710 1
= 18 25
= 1 1308
refl 1302
law 1714
subst 1713 1302 1 1333 1715
refl 8
law 1717
subst 1712 1 1302 1716 1718
add0 8
law 1720
subst 1711 8 1707 1719 1721
mp 1708 1709 1722
+ 1247 6
= 1724 1
s 19
s 1645
= 1727 1
s 20
s 1643
= 1730 1
+ 17 9
+ 82 1343
= 1733 288
= 1 1339
refl 1295
law 1736
subst 1735 1295 9 1394 1737
refl 1732
law 1739
subst 1734 9 1295 1738 1740
= 1 1733
addS 17 8
law 1743
subst 1742 1732 1729 1744 1740
subst 1731 1732 1702 1741 1745
= 1727 1294
refl 1726
law 1748
subst 1747 19 20 95 1749
subst 1728 1729 1702 1746 1750
addS 18 1
law 1752
subst 1725 1726 1702 1751 1753
intro 1754
gen 1755
mp 1705 1723 1756
gen 1757
gen 1758
mp 24 1700 1759
intro 1760
+ 1294 5
= 1295 1762
imp 14 1763
all 1764
= 1302 2
ind 14
= 1308 1
+ 0 5
= 1 1769
refl 2
law 1771
subst 1770 2 1 1556 1772
subst 1768 1 2 1773 1333
mp 1766 1767 1774
= 1339 1
= 1343 1
s 13
+ 6 17
= 1 1779
spec 11 1 95
spec 10 5 1781
refl 1762
law 1783
subst 1780 1762 1778 1782 1784
= 1343 1294
refl 9
law 1787
subst 1786 8 13 95 1788
subst 1777 1778 1762 1785 1789
subst 1776 9 1762 1790 1394
intro 1791
gen 1792
mp 1765 1775 1793
gen 1794
mp 16 1761 1795
intro 1796
+ 6 1294
s 1295
= 1798 1799
imp 10 1800
all 1801
+ 1294 0
s 1302
= 1803 1804
ind 10
+ 6 0
= 1807 1
= 6 1294
refl 1294
law 1810
subst 1809 1 1302 1716 1811
add0 1294
law 1813
subst 1808 1294 1804 1812 1814
mp 1805 1806 1815
+ 1480 6
= 1817 1
s 7
+ 1480 5
s 1820
= 1821 1
s 9
s 1343
= 1824 1294
refl 1823
law 1826
subst 1825 9 1295 1738 1827
= 1821 1294
refl 1819
law 1830
subst 1829 7 9 95 1831
subst 1822 1823 1799 1828 1832
addS 6 1
law 1834
subst 1818 1819 1799 1833 1835
intro 1836
gen 1837
mp 1802 1816 1838
gen 1839
mp 12 1797 1840
intro 1841
+ 0 1294
= 1843 1294
imp 3 1844
all 1845
+ 0 0
= 1847 0
ind 3
add0 0
law 1850
mp 1848 1849 1851
+ 0 6
= 1853 1
s 2
s 1769
= 1856 1294
refl 1855
law 1858
subst 1857 2 1 95 1859
addS 0 1
law 1861
subst 1854 1855 1294 1860 1862
intro 1863
gen 1864
mp 1846 1852 1865
mp 4 1842 1866"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (n3 + ((n1 * n6) + (n0 * n7)))) = (n5 + (n2 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (n3 + ((n1 * n6) + (n0 * n7)))) = (n5 + (n2 + ((n0 * n6) + (n1 * n7)))))))))))))) :=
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
