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



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
z
+ 0 1
v n0
+ 3 1
= 2 4
bot
imp 5 6
v n3
v n7
* 8 9
v n2
v n6
* 11 12
+ 10 13
v n5
* 11 15
v n4
* 8 17
+ 16 18
v n9
* 11 20
v n8
* 8 22
+ 21 23
* 24 0
* 8 20
* 11 22
+ 26 27
* 28 3
+ 25 29
+ 19 30
+ 14 31
* 11 9
* 8 12
+ 33 34
* 8 15
* 11 17
+ 36 37
* 28 0
* 24 3
+ 39 40
+ 38 41
+ 35 42
= 32 43
imp 44 6
all 45
imp 46 6
imp 47 6
all 48
imp 49 6
* 22 0
* 20 3
+ 51 52
+ 17 53
+ 9 54
* 20 0
* 22 3
+ 56 57
+ 15 58
+ 12 59
= 55 60
imp 61 6
all 62
imp 63 6
imp 64 6
all 65
imp 66 6
imp 50 67
imp 7 68
all 69
all 70
all 71
all 72
all 73
all 74
all 75
all 76"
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
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 2 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 25 5
imp 91 86
all 92
imp 93 86
s 17
+ 95 1
= 96 6
imp 97 86
all 98
imp 99 86
imp 94 100
all 101
all 102
= 1 0
imp 104 86
s 1
= 5 106
imp 107 86
all 108
imp 109 86
imp 105 110
all 111
imp 94 86
= 8 17
imp 114 86
all 115
imp 116 86
imp 113 117
all 118
all 119
= 8 0
imp 121 104
all 122
all 123
v n3
+ 125 1
= 126 17
imp 127 86
all 128
imp 129 86
* 17 106
* 5 106
= 131 132
imp 133 37
imp 130 134
all 135
all 136
all 137
all 134
all 139
all 140
= 125 17
imp 142 86
* 5 125
* 1 17
+ 144 145
* 1 125
* 5 17
+ 147 148
= 146 149
= 5 1
imp 150 151
imp 143 152
all 153
all 154
all 155
all 156
v n7
* 125 158
v n6
* 17 160
+ 159 161
v n5
* 17 163
v n4
* 125 165
+ 164 166
v n9
* 17 168
v n8
* 125 170
+ 169 171
* 172 5
* 125 168
* 17 170
+ 174 175
* 176 1
+ 173 177
+ 167 178
+ 162 179
* 17 158
* 125 160
+ 181 182
* 125 163
* 17 165
+ 184 185
* 176 5
* 172 1
+ 187 188
+ 186 189
+ 183 190
= 180 191
imp 192 86
all 193
imp 194 86
imp 195 86
all 196
hyp
* 168 5
v n10
* 200 1
+ 199 201
+ 163 202
+ 170 203
* 200 5
* 168 1
+ 205 206
+ 160 207
+ 158 208
= 204 209
imp 210 86
all 211
imp 212 86
imp 213 86
all 214
imp 215 86
v n11
* 217 1
+ 205 218
+ 160 219
+ 168 220
* 217 5
+ 222 201
+ 158 223
+ 170 224
= 221 225
imp 226 86
all 227
imp 228 86
imp 229 86
all 230
imp 231 86
* 168 17
+ 233 201
+ 163 234
+ 170 235
* 200 17
+ 237 206
+ 160 238
+ 158 239
= 236 240
imp 241 86
all 242
imp 243 86
spec 230 5 198
* 170 5
+ 246 206
+ 165 247
+ 158 248
* 170 1
+ 199 250
+ 163 251
+ 160 252
= 249 253
spec 242 1 198
+ 125 0
* 249 256
+ 17 0
* 253 258
+ 257 259
* 253 256
* 249 258
+ 261 262
= 260 263
= 256 258
imp 265 86
+ 165 0
= 267 256
imp 268 86
+ 233 205
+ 163 270
+ 170 271
* 272 267
* 1 256
+ 273 274
* 1 267
* 272 256
+ 276 277
= 275 278
= 272 1
imp 279 280
imp 269 281
+ 163 0
= 283 267
imp 284 86
* 5 283
+ 286 276
* 1 283
* 5 267
+ 288 289
= 287 290
imp 291 151
imp 285 292
all 293
+ 160 0
= 295 17
imp 296 86
* 5 295
+ 298 145
* 1 295
+ 300 148
= 299 301
imp 302 151
imp 297 303
all 304
all 305
spec 156 256 198
spec 306 258 307
spec 294 249 308
spec 282 253 309
mp 266 310 198
* 180 51
* 191 0
+ 312 313
* 191 51
* 180 0
+ 315 316
= 314 317
+ 260 317
+ 263 317
= 319 320
+ 237 199
+ 160 322
+ 158 323
* 324 256
+ 273 325
+ 326 1
* 324 267
+ 328 277
+ 329 1
= 327 330
= 326 329
imp 331 332
* 200 125
* 217 17
+ 334 335
+ 160 336
+ 168 337
* 338 283
* 217 125
+ 340 237
+ 158 341
+ 170 342
* 343 267
+ 339 344
+ 345 1
= 346 8
= 345 5
imp 347 348
all 349
spec 40 260 198
spec 350 263 351
spec 333 317 352
mp 321 353 198
intro 354
* 165 158
+ 171 356
* 165 160
+ 358 184
* 165 200
+ 360 174
* 361 17
* 125 200
* 165 168
+ 363 364
* 365 5
+ 362 366
+ 359 367
+ 357 368
* 369 51
* 165 170
+ 371 159
* 165 163
+ 182 373
* 365 17
* 361 5
+ 375 376
+ 374 377
+ 372 378
* 379 0
+ 370 380
+ 326 381
= 382 1
+ 263 314
+ 329 381
= 330 385
* 379 51
* 369 0
+ 387 388
= 1 389
refl 314
law 391
subst 390 314 317 198 392
refl 320
law 394
subst 386 317 314 393 395
* 1 175
* 1 169
* 1 171
* 1 174
* 5 175
* 5 169
* 5 171
* 5 174
+ 182 159
+ 184 405
+ 166 406
+ 181 407
+ 161 408
+ 164 409
+ 185 410
+ 404 411
+ 403 412
+ 402 413
+ 401 414
+ 400 415
+ 399 416
+ 398 417
+ 397 418
+ 329 389
= 1 420
= 420 1
+ 184 182
+ 181 423
+ 185 424
+ 404 425
+ 401 426
+ 399 427
+ 398 428
+ 166 159
+ 161 430
+ 164 431
+ 403 432
+ 402 433
+ 400 434
+ 397 435
+ 429 436
* 5 363
* 5 364
* 17 174
* 17 360
+ 358 356
+ 171 442
+ 184 443
+ 441 444
+ 440 445
+ 439 446
+ 438 447
* 5 360
* 17 363
* 17 364
+ 373 371
+ 159 452
+ 182 453
+ 451 454
+ 450 455
+ 449 456
+ 404 457
+ 448 458
= 459 1
+ 397 417
+ 398 461
+ 404 1
+ 438 463
+ 438 1
+ 404 465
= 464 466
* 165 217
* 17 468
+ 469 8
+ 469 1
+ 5 471
= 470 472
all 473
spec 34 398 198
spec 474 397 475
spec 467 417 476
+ 428 436
+ 398 478
+ 447 458
+ 438 480
= 481 465
= 480 1
+ 397 416
+ 399 484
+ 439 463
+ 439 1
+ 404 487
= 486 488
* 163 200
* 17 490
+ 491 8
+ 491 1
+ 5 493
= 492 494
all 495
spec 34 399 198
spec 496 397 497
spec 489 416 498
+ 427 436
+ 399 500
+ 446 458
+ 439 502
= 503 487
= 502 1
+ 400 414
+ 397 506
+ 401 507
+ 356 371
+ 358 509
+ 373 510
+ 171 511
+ 159 512
+ 182 513
+ 184 514
+ 441 515
+ 451 516
+ 450 517
+ 449 518
+ 404 519
+ 440 520
= 521 1
+ 401 506
+ 397 523
+ 440 519
+ 404 525
= 526 463
+ 449 1
+ 440 528
+ 440 1
+ 449 530
= 529 531
* 125 360
+ 533 8
+ 533 1
+ 5 535
= 534 536
all 537
spec 34 401 198
spec 538 400 539
spec 532 414 540
refl 524
law 542
subst 527 523 416 541 543
+ 440 463
+ 404 530
= 545 546
spec 538 397 539
spec 547 506 548
subst 522 524 484 544 549
+ 426 436
+ 401 551
+ 445 458
+ 440 553
= 554 530
= 553 1
+ 403 411
+ 402 557
+ 400 558
+ 397 559
+ 404 560
+ 451 515
+ 450 562
+ 449 563
+ 404 564
+ 441 565
= 566 1
+ 404 559
+ 397 568
+ 441 564
+ 404 570
= 571 463
= 570 1
+ 404 558
+ 400 574
+ 441 563
+ 449 576
= 577 528
= 576 1
+ 404 557
+ 402 580
+ 441 562
+ 450 582
+ 450 1
= 583 584
+ 451 1
+ 441 586
+ 441 1
+ 451 588
= 587 589
* 163 217
* 125 591
+ 592 8
+ 592 1
+ 5 594
= 593 595
all 596
spec 34 404 198
spec 597 403 598
spec 590 411 599
refl 581
law 601
subst 585 580 413 600 602
+ 441 584
+ 450 588
= 604 605
spec 597 402 598
spec 606 557 607
subst 579 581 414 603 608
refl 575
law 610
subst 578 574 414 609 611
+ 441 528
+ 449 588
= 613 614
spec 597 400 598
spec 615 558 616
subst 573 575 506 612 617
refl 569
law 619
subst 572 568 506 618 620
+ 441 463
+ 404 588
= 622 623
spec 597 397 598
spec 624 559 625
subst 567 569 507 621 626
+ 425 436
+ 404 628
+ 444 458
+ 441 630
= 631 588
= 630 1
+ 403 410
+ 402 634
+ 400 635
+ 397 636
+ 185 637
+ 451 514
+ 450 639
+ 449 640
+ 404 641
+ 184 642
= 643 1
+ 185 636
+ 397 645
+ 184 641
+ 404 647
= 648 463
= 647 1
+ 185 635
+ 400 651
+ 184 640
+ 449 653
= 654 528
= 653 1
+ 185 634
+ 402 657
+ 184 639
+ 450 659
= 660 584
+ 184 586
+ 184 1
+ 451 663
= 662 664
+ 358 8
+ 358 1
+ 5 667
= 666 668
all 669
spec 34 185 198
spec 670 403 671
spec 665 410 672
refl 658
law 674
subst 661 657 557 673 675
+ 184 584
+ 450 663
= 677 678
spec 670 402 671
spec 679 634 680
subst 656 658 558 676 681
refl 652
law 683
subst 655 651 558 682 684
+ 184 528
+ 449 663
= 686 687
spec 670 400 671
spec 688 635 689
subst 650 652 559 685 690
refl 646
law 692
subst 649 645 559 691 693
+ 184 463
+ 404 663
= 695 696
spec 670 397 671
spec 697 636 698
subst 644 646 560 694 699
+ 424 436
+ 185 701
+ 443 458
+ 184 703
= 704 663
= 703 1
+ 161 407
+ 164 707
+ 403 708
+ 402 709
+ 400 710
+ 397 711
+ 181 712
+ 159 511
+ 182 714
+ 451 715
+ 450 716
+ 449 717
+ 404 718
+ 171 719
= 720 1
+ 181 711
+ 397 722
+ 171 718
+ 404 724
= 725 463
= 724 1
+ 181 710
+ 400 728
+ 171 717
+ 449 730
= 731 528
= 730 1
+ 181 709
+ 402 734
+ 171 716
+ 450 736
= 737 584
= 736 1
+ 181 708
+ 403 740
+ 171 715
+ 451 742
= 743 586
= 742 1
+ 181 707
+ 164 746
+ 171 714
+ 182 748
+ 182 1
= 749 750
+ 159 1
+ 171 752
+ 171 1
+ 159 754
= 753 755
+ 364 8
+ 364 1
+ 5 758
= 757 759
all 760
spec 34 181 198
spec 761 161 762
spec 756 407 763
refl 747
law 765
subst 751 746 409 764 766
+ 171 750
+ 182 754
= 768 769
spec 761 164 762
spec 770 707 771
subst 745 747 410 767 772
refl 741
law 774
subst 744 740 410 773 775
+ 171 586
+ 451 754
= 777 778
spec 761 403 762
spec 779 708 780
subst 739 741 634 776 781
refl 735
law 783
subst 738 734 634 782 784
+ 171 584
+ 450 754
= 786 787
spec 761 402 762
spec 788 709 789
subst 733 735 635 785 790
refl 729
law 792
subst 732 728 635 791 793
+ 171 528
+ 449 754
= 795 796
spec 761 400 762
spec 797 710 798
subst 727 729 636 794 799
refl 723
law 801
subst 726 722 636 800 802
+ 171 463
+ 404 754
= 804 805
spec 761 397 762
spec 806 711 807
subst 721 723 637 803 808
+ 423 436
+ 181 810
+ 442 458
+ 171 812
= 813 754
= 812 1
+ 166 405
+ 161 816
+ 164 817
+ 403 818
+ 402 819
+ 400 820
+ 397 821
+ 184 822
+ 373 509
+ 159 824
+ 182 825
+ 451 826
+ 450 827
+ 449 828
+ 404 829
+ 358 830
= 831 1
+ 184 821
+ 397 833
+ 358 829
+ 404 835
= 836 463
= 835 1
+ 184 820
+ 400 839
+ 358 828
+ 449 841
= 842 528
= 841 1
+ 184 819
+ 402 845
+ 358 827
+ 450 847
= 848 584
= 847 1
+ 184 818
+ 403 851
+ 358 826
+ 451 853
= 854 586
= 853 1
+ 184 817
+ 164 857
+ 358 825
+ 182 859
= 860 750
= 859 1
+ 184 816
+ 161 863
+ 358 824
+ 159 865
= 866 752
+ 373 1
+ 358 868
+ 373 667
= 869 870
* 163 158
+ 872 8
+ 872 1
+ 5 874
= 873 875
all 876
spec 34 184 198
spec 877 166 878
spec 871 405 879
refl 864
law 881
subst 867 863 407 880 882
+ 358 752
+ 159 667
= 884 885
spec 877 161 878
spec 886 816 887
subst 862 864 707 883 888
refl 858
law 890
subst 861 857 707 889 891
+ 358 750
+ 182 667
= 893 894
spec 877 164 878
spec 895 817 896
subst 856 858 708 892 897
refl 852
law 899
subst 855 851 708 898 900
+ 358 586
+ 451 667
= 902 903
spec 877 403 878
spec 904 818 905
subst 850 852 709 901 906
refl 846
law 908
subst 849 845 709 907 909
+ 358 584
+ 450 667
= 911 912
spec 877 402 878
spec 913 819 914
subst 844 846 710 910 915
refl 840
law 917
subst 843 839 710 916 918
+ 358 528
+ 449 667
= 920 921
spec 877 400 878
spec 922 820 923
subst 838 840 711 919 924
refl 834
law 926
subst 837 833 711 925 927
+ 358 463
+ 404 667
= 929 930
spec 877 397 878
spec 931 821 932
subst 832 834 712 928 933
+ 182 436
+ 184 935
+ 356 458
+ 358 937
= 938 667
= 937 1
+ 182 435
+ 397 941
+ 356 457
+ 404 943
= 944 463
= 943 1
+ 182 434
+ 400 947
+ 356 456
+ 449 949
= 950 528
= 949 1
+ 182 433
+ 402 953
+ 356 455
+ 450 955
= 956 584
= 955 1
+ 182 432
+ 403 959
+ 356 454
+ 451 961
= 962 586
= 961 1
+ 182 431
+ 164 965
+ 356 453
+ 182 967
= 968 750
= 967 1
+ 182 430
+ 161 971
+ 356 452
+ 159 973
= 974 752
+ 356 868
+ 356 1
+ 373 977
= 976 978
* 163 170
+ 980 8
+ 980 1
+ 5 982
= 981 983
all 984
spec 34 182 198
spec 985 166 986
spec 979 159 987
refl 972
law 989
subst 975 971 816 988 990
+ 356 752
+ 159 977
= 992 993
spec 985 161 986
spec 994 430 995
subst 970 972 817 991 996
refl 966
law 998
subst 969 965 817 997 999
+ 356 750
+ 182 977
= 1001 1002
spec 985 164 986
spec 1003 431 1004
subst 964 966 818 1000 1005
refl 960
law 1007
subst 963 959 818 1006 1008
+ 356 586
+ 451 977
= 1010 1011
spec 985 403 986
spec 1012 432 1013
subst 958 960 819 1009 1014
refl 954
law 1016
subst 957 953 819 1015 1017
+ 356 584
+ 450 977
= 1019 1020
spec 985 402 986
spec 1021 433 1022
subst 952 954 820 1018 1023
refl 948
law 1025
subst 951 947 820 1024 1026
+ 356 528
+ 449 977
= 1028 1029
spec 985 400 986
spec 1030 434 1031
subst 946 948 821 1027 1032
refl 942
law 1034
subst 945 941 821 1033 1035
+ 356 463
+ 404 977
= 1037 1038
spec 985 397 986
spec 1039 435 1040
subst 940 942 822 1036 1041
refl 936
law 1043
subst 939 935 822 1042 1044
+ 442 1
+ 358 977
= 1046 1047
+ 872 5
+ 1049 1
= 1050 873
all 1051
spec 23 184 198
spec 1052 182 1053
spec 1048 436 1054
subst 815 936 823 1045 1055
subst 815 823 712 934 1056
refl 811
law 1058
subst 814 810 712 1057 1059
+ 443 1
+ 171 1046
= 1061 1062
+ 364 5
+ 1064 1
= 1065 757
all 1066
spec 23 181 198
spec 1067 423 1068
spec 1063 436 1069
subst 706 811 713 1060 1070
subst 706 713 637 809 1071
refl 702
law 1073
subst 705 701 637 1072 1074
+ 444 1
+ 184 1061
= 1076 1077
+ 358 5
+ 1079 1
= 1080 666
all 1081
spec 23 185 198
spec 1082 424 1083
spec 1078 436 1084
subst 633 702 638 1075 1085
subst 633 638 560 700 1086
refl 629
law 1088
subst 632 628 560 1087 1089
+ 445 1
+ 441 1076
= 1091 1092
+ 592 5
+ 1094 1
= 1095 593
all 1096
spec 23 404 198
spec 1097 425 1098
spec 1093 436 1099
subst 556 629 561 1090 1100
subst 556 561 507 627 1101
refl 552
law 1103
subst 555 551 507 1102 1104
+ 446 1
+ 440 1091
= 1106 1107
+ 533 5
+ 1109 1
= 1110 534
all 1111
spec 23 401 198
spec 1112 426 1113
spec 1108 436 1114
subst 505 552 508 1105 1115
subst 505 508 484 550 1116
refl 501
law 1118
subst 504 500 484 1117 1119
+ 447 1
+ 439 1106
= 1121 1122
+ 491 5
+ 1124 1
= 1125 492
all 1126
spec 23 399 198
spec 1127 427 1128
spec 1123 436 1129
subst 483 501 485 1120 1130
subst 483 485 461 499 1131
refl 479
law 1133
subst 482 478 461 1132 1134
+ 448 1
+ 438 1121
= 1136 1137
+ 469 5
+ 1139 1
= 1140 470
all 1141
spec 23 398 198
spec 1142 428 1143
spec 1138 436 1144
subst 460 479 462 1135 1145
subst 460 462 419 477 1146
+ 429 314
+ 448 389
= 1149 1136
= 389 1
+ 436 0
add0 436
law 1153
+ 436 313
+ 458 388
+ 458 1
= 1156 1157
= 388 1
* 429 0
mul0 429
law 1161
* 1 0
= 388 1163
= 369 1
+ 185 184
+ 404 1166
+ 401 1167
+ 399 1168
+ 398 1169
+ 183 1170
+ 184 358
+ 441 1172
+ 440 1173
+ 439 1174
+ 438 1175
+ 357 1176
= 1177 1
+ 185 423
+ 404 1179
+ 401 1180
+ 399 1181
+ 398 1182
+ 181 1183
+ 184 442
+ 441 1185
+ 440 1186
+ 439 1187
+ 438 1188
+ 171 1189
= 1190 1
+ 181 1182
+ 398 1192
+ 171 1188
+ 438 1194
= 1195 465
= 1194 1
+ 181 1181
+ 399 1198
+ 171 1187
+ 439 1200
= 1201 487
= 1200 1
+ 181 1180
+ 401 1204
+ 171 1186
+ 440 1206
= 1207 530
= 1206 1
+ 181 1179
+ 404 1210
+ 171 1185
+ 441 1212
= 1213 588
+ 171 663
+ 184 754
= 1215 1216
spec 761 185 762
spec 1217 423 1218
refl 1211
law 1220
subst 1214 1210 425 1219 1221
+ 171 588
+ 441 754
= 1223 1224
spec 761 404 762
spec 1225 1179 1226
subst 1209 1211 426 1222 1227
refl 1205
law 1229
subst 1208 1204 426 1228 1230
+ 171 530
+ 440 754
= 1232 1233
spec 761 401 762
spec 1234 1180 1235
subst 1203 1205 427 1231 1236
refl 1199
law 1238
subst 1202 1198 427 1237 1239
+ 171 487
+ 439 754
= 1241 1242
spec 761 399 762
spec 1243 1181 1244
subst 1197 1199 428 1240 1245
refl 1193
law 1247
subst 1196 1192 428 1246 1248
+ 171 465
+ 438 754
= 1250 1251
spec 761 398 762
spec 1252 1182 1253
subst 1191 1193 429 1249 1254
+ 182 1170
+ 181 1256
+ 356 1176
+ 171 1258
= 1259 754
= 1258 1
+ 182 1169
+ 398 1262
+ 356 1175
+ 438 1264
= 1265 465
= 1264 1
+ 182 1168
+ 399 1268
+ 356 1174
+ 439 1270
= 1271 487
= 1270 1
+ 182 1167
+ 401 1274
+ 356 1173
+ 440 1276
= 1277 530
= 1276 1
+ 182 1166
+ 404 1280
+ 356 1172
+ 441 1282
= 1283 588
= 1282 1
+ 182 184
+ 185 1286
+ 356 358
+ 184 1288
= 1289 663
+ 1 356
= 977 1291
spec 15 182 198
spec 1292 184 1293
refl 1287
law 1295
subst 1290 1286 423 1294 1296
+ 356 663
+ 184 977
= 1298 1299
spec 985 185 986
spec 1300 184 1301
subst 1285 1287 1179 1297 1302
refl 1281
law 1304
subst 1284 1280 1179 1303 1305
+ 356 588
+ 441 977
= 1307 1308
spec 985 404 986
spec 1309 1166 1310
subst 1279 1281 1180 1306 1311
refl 1275
law 1313
subst 1278 1274 1180 1312 1314
+ 356 530
+ 440 977
= 1316 1317
spec 985 401 986
spec 1318 1167 1319
subst 1273 1275 1181 1315 1320
refl 1269
law 1322
subst 1272 1268 1181 1321 1323
+ 356 487
+ 439 977
= 1325 1326
spec 985 399 986
spec 1327 1168 1328
subst 1267 1269 1182 1324 1329
refl 1263
law 1331
subst 1266 1262 1182 1330 1332
+ 356 465
+ 438 977
= 1334 1335
spec 985 398 986
spec 1336 1169 1337
subst 1261 1263 1183 1333 1338
refl 1257
law 1340
subst 1260 1256 1183 1339 1341
+ 357 1
+ 171 977
= 1343 1344
spec 1067 182 1068
spec 1345 1170 1346
subst 1178 1257 1184 1342 1347
subst 1178 1184 429 1255 1348
= 369 1343
= 368 1
+ 401 404
+ 399 1352
+ 398 1353
+ 1166 1354
+ 440 441
+ 439 1356
+ 438 1357
+ 1172 1358
= 1359 1
+ 404 184
+ 401 1361
+ 399 1362
+ 398 1363
+ 185 1364
+ 441 358
+ 440 1366
+ 439 1367
+ 438 1368
+ 184 1369
= 1370 1
+ 185 1363
+ 398 1372
+ 184 1368
+ 438 1374
= 1375 465
= 1374 1
+ 185 1362
+ 399 1378
+ 184 1367
+ 439 1380
= 1381 487
= 1380 1
+ 185 1361
+ 401 1384
+ 184 1366
+ 440 1386
= 1387 530
+ 184 588
+ 441 663
= 1389 1390
spec 670 404 671
spec 1391 184 1392
refl 1385
law 1394
subst 1388 1384 1167 1393 1395
+ 184 530
+ 440 663
= 1397 1398
spec 670 401 671
spec 1399 1361 1400
subst 1383 1385 1168 1396 1401
refl 1379
law 1403
subst 1382 1378 1168 1402 1404
+ 184 487
+ 439 663
= 1406 1407
spec 670 399 671
spec 1408 1362 1409
subst 1377 1379 1169 1405 1410
refl 1373
law 1412
subst 1376 1372 1169 1411 1413
+ 184 465
+ 438 663
= 1415 1416
spec 670 398 671
spec 1417 1363 1418
subst 1371 1373 1170 1414 1419
+ 184 1354
+ 185 1421
+ 358 1358
+ 184 1423
= 1424 663
= 1423 1
+ 184 1353
+ 398 1427
+ 358 1357
+ 438 1429
= 1430 465
= 1429 1
+ 184 1352
+ 399 1433
+ 358 1356
+ 439 1435
= 1436 487
= 1435 1
+ 184 404
+ 401 1439
+ 358 441
+ 440 1441
= 1442 530
+ 1 358
= 667 1444
spec 15 184 198
spec 1445 404 1446
refl 1440
law 1448
subst 1443 1439 1361 1447 1449
+ 358 530
+ 440 667
= 1451 1452
spec 877 401 878
spec 1453 404 1454
subst 1438 1440 1362 1450 1455
refl 1434
law 1457
subst 1437 1433 1362 1456 1458
+ 358 487
+ 439 667
= 1460 1461
spec 877 399 878
spec 1462 1352 1463
subst 1432 1434 1363 1459 1464
refl 1428
law 1466
subst 1431 1427 1363 1465 1467
+ 358 465
+ 438 667
= 1469 1470
spec 877 398 878
spec 1471 1353 1472
subst 1426 1428 1364 1468 1473
refl 1422
law 1475
subst 1425 1421 1364 1474 1476
+ 1172 1
+ 184 667
= 1478 1479
spec 1082 184 1083
spec 1480 1354 1481
subst 1360 1422 1365 1477 1482
subst 1360 1365 1170 1420 1483
+ 1166 189
+ 1172 367
= 1486 1478
= 367 1
+ 398 399
+ 1352 1489
+ 438 439
+ 1356 1491
= 1492 1
+ 399 404
+ 398 1494
+ 401 1495
+ 439 441
+ 438 1497
+ 440 1498
= 1499 1
+ 401 1494
+ 398 1501
+ 440 1497
+ 438 1503
= 1504 465
+ 440 487
+ 439 530
= 1506 1507
spec 538 399 539
spec 1508 404 1509
refl 1502
law 1511
subst 1505 1501 1353 1510 1512
+ 440 465
+ 438 530
= 1514 1515
spec 538 398 539
spec 1516 1494 1517
subst 1500 1502 1354 1513 1518
+ 404 1489
+ 401 1520
+ 441 1491
+ 440 1522
= 1523 530
= 1522 1
+ 404 399
+ 398 1526
+ 441 439
+ 438 1528
= 1529 465
+ 1 441
= 588 1531
spec 15 404 198
spec 1532 399 1533
refl 1527
law 1535
subst 1530 1526 1494 1534 1536
+ 441 465
+ 438 588
= 1538 1539
spec 597 398 598
spec 1540 399 1541
subst 1525 1527 1495 1537 1542
refl 1521
law 1544
subst 1524 1520 1495 1543 1545
+ 1356 1
+ 440 588
= 1547 1548
spec 1112 404 1113
spec 1549 1489 1550
subst 1493 1521 1496 1546 1551
subst 1493 1496 1354 1519 1552
+ 1352 188
+ 1356 366
= 1555 1547
= 366 1
* 169 1
* 171 1
+ 1558 1559
* 363 5
* 364 5
+ 1561 1562
= 1563 1
+ 398 1559
+ 438 1562
= 1566 465
= 1562 1
* 1 170
* 125 1569
* 5 168
* 165 1571
= 1572 1
* 147 170
* 5 165
* 1575 1
* 165 1
* 5 1577
= 1576 1578
spec 83 1 198
spec 82 125 1580
spec 1579 170 1581
* 125 1
* 1583 170
* 165 5
* 1585 168
* 1 168
= 1586 1587
* 1 165
= 1577 1589
spec 63 125 198
spec 1590 1 1591
refl 1584
law 1593
subst 1588 1583 147 1592 1594
= 1 1586
* 1585 1
* 165 56
= 1597 1598
* 163 5
* 1600 1
* 163 56
= 1601 1602
all 1603
spec 83 125 198
spec 1604 1 1605
spec 1599 170 1606
subst 1596 1584 1570 1607 1594
subst 1573 1584 1574 1595 1608
subst 1573 1574 399 1582 1609
* 125 250
* 165 199
= 1612 1577
= 206 1587
spec 63 170 198
spec 1614 1 1615
refl 1611
law 1617
subst 1613 250 1569 1616 1618
* 364 1
* 165 206
= 1620 1621
spec 1604 170 1605
spec 1622 1 1623
subst 1568 1611 1570 1619 1624
subst 1568 1570 399 1610 1625
refl 1565
law 1627
subst 1567 1559 399 1626 1628
+ 1 1562
= 1563 1630
= 1561 1
* 17 1587
* 5 200
* 125 1634
= 1635 1
* 145 168
* 144 1
* 5 1583
= 1638 1639
spec 82 17 1580
spec 1640 168 1641
* 67 168
* 125 5
* 1644 200
* 1 200
= 1645 1646
= 1583 147
spec 63 17 198
spec 1648 1 1649
refl 1643
law 1651
subst 1647 67 145 1650 1652
= 1 1645
* 1644 1
* 125 56
= 1655 1656
all 1599
spec 83 17 198
spec 1658 1 1659
spec 1657 168 1660
subst 1654 1643 1633 1661 1652
subst 1636 1643 1637 1653 1662
subst 1636 1637 398 1642 1663
* 17 206
* 125 205
= 1666 1583
= 201 1646
spec 63 168 198
spec 1668 1 1669
refl 1665
law 1671
subst 1667 206 1587 1670 1672
* 363 1
* 125 201
= 1674 1675
spec 1658 168 1659
spec 1676 1 1677
subst 1632 1665 1633 1673 1678
subst 1632 1633 398 1664 1679
refl 1560
law 1681
subst 1631 1558 398 1680 1682
subst 1564 1565 1489 1629 1683
* 365 1
+ 1674 1620
= 1685 1686
+ 468 5
* 1688 1
* 468 1
+ 1690 56
= 1689 1691
all 1692
spec 77 169 198
spec 1693 171 1694
spec 1687 1 1695
subst 1557 1560 1489 1684 1696
refl 1554
law 1698
subst 1556 188 1489 1697 1699
+ 1 366
= 367 1701
= 362 1
+ 175 174
* 1704 5
+ 174 360
* 1706 17
= 1707 1
* 175 5
* 174 5
+ 1709 1710
* 174 17
* 360 17
+ 1712 1713
= 1714 1
+ 401 1710
+ 440 1713
= 1717 530
= 1713 1
* 125 1571
* 17 200
* 165 1721
= 1722 1
* 144 168
* 185 1
* 17 1577
= 1725 1726
all 1657
spec 83 5 198
spec 1728 125 1729
spec 1727 168 1730
* 1644 168
* 165 17
* 1733 200
= 1734 1646
spec 1590 5 1591
refl 1732
law 1737
subst 1735 1644 144 1736 1738
= 1 1734
* 1733 1
* 165 67
= 1741 1742
spec 1604 5 1605
spec 1743 168 1744
subst 1740 1732 1720 1745 1738
subst 1723 1732 1724 1739 1746
subst 1723 1724 404 1731 1747
* 125 199
* 165 237
= 1750 1577
spec 1668 5 1669
refl 1749
law 1753
subst 1751 199 1571 1752 1754
* 360 1
* 165 201
= 1756 1757
spec 1604 168 1605
spec 1758 5 1759
subst 1719 1749 1720 1755 1760
subst 1719 1720 404 1748 1761
refl 1716
law 1763
subst 1718 1710 404 1762 1764
+ 1 1713
= 1714 1766
= 1712 1
* 5 170
* 17 1769
* 125 169
= 1771 1
* 148 170
* 17 125
* 1774 1
* 17 1583
= 1775 1776
spec 1728 17 1729
spec 1777 170 1778
* 66 170
* 125 17
* 1781 168
= 1782 1587
spec 1648 5 1649
refl 1780
law 1785
subst 1783 66 148 1784 1786
= 1 1782
* 1781 1
* 125 67
= 1789 1790
spec 1658 5 1659
spec 1791 170 1792
subst 1788 1780 1770 1793 1786
subst 1772 1780 1773 1787 1794
subst 1772 1773 401 1779 1795
* 17 246
* 125 233
= 1798 1583
spec 1614 5 1615
refl 1797
law 1801
subst 1799 246 1769 1800 1802
* 174 1
* 125 206
= 1804 1805
spec 1658 170 1659
spec 1806 5 1807
subst 1768 1797 1770 1803 1808
subst 1768 1770 401 1796 1809
refl 1711
law 1811
subst 1767 1709 401 1810 1812
subst 1715 1716 1352 1765 1813
* 1706 1
+ 1804 1756
= 1815 1816
+ 360 5
* 1818 1
+ 1756 56
= 1819 1820
all 1821
spec 77 175 198
spec 1822 174 1823
spec 1817 5 1824
subst 1708 1711 1352 1814 1825
= 362 145
+ 360 1
+ 1 360
= 1828 1829
spec 15 174 198
spec 1830 175 1831
refl 187
law 1833
subst 1827 176 1704 1832 1834
subst 1703 1705 1352 1826 1835
refl 189
law 1837
subst 1702 187 1352 1836 1838
subst 1488 1554 1490 1700 1839
subst 1488 1490 1354 1553 1840
refl 1485
law 1842
subst 1487 189 1354 1841 1843
+ 1 367
= 368 1845
spec 1445 185 1446
refl 190
law 1848
subst 1846 186 1166 1847 1849
subst 1351 1485 1355 1844 1850
subst 1351 1355 1170 1484 1851
refl 191
law 1853
subst 1350 190 1170 1852 1854
subst 1165 1171 429 1349 1855
refl 313
law 1857
subst 1164 191 429 1856 1858
subst 1159 1160 0 1162 1859
refl 1155
law 1861
subst 1158 313 0 1860 1862
+ 1 388
= 389 1864
= 387 1
* 436 51
* 458 51
= 1868 1
* 397 51
* 435 51
+ 1870 1871
* 404 51
* 457 51
+ 1873 1874
= 1875 1
+ 397 1871
+ 404 1874
= 1878 463
= 1874 1
* 400 51
* 434 51
+ 1881 1882
* 449 51
* 456 51
+ 1884 1885
= 1886 1
+ 400 1882
+ 449 1885
= 1889 528
= 1885 1
* 402 51
* 433 51
+ 1892 1893
* 450 51
* 455 51
+ 1895 1896
= 1897 1
+ 402 1893
+ 450 1896
= 1900 584
= 1896 1
* 403 51
* 432 51
+ 1903 1904
* 451 51
* 454 51
+ 1906 1907
= 1908 1
+ 403 1904
+ 451 1907
= 1911 586
= 1907 1
* 164 51
* 431 51
+ 1914 1915
* 182 51
* 453 51
+ 1917 1918
= 1919 1
+ 164 1915
+ 182 1918
= 1922 750
= 1918 1
* 161 51
* 430 51
+ 1925 1926
* 159 51
* 452 51
+ 1928 1929
= 1930 1
+ 161 1926
+ 159 1929
= 1933 752
= 1929 1
* 166 51
+ 1936 1928
* 373 51
* 371 51
+ 1938 1939
= 1940 1
+ 166 1928
+ 373 1939
= 1943 868
spec 53 159 198
refl 1942
law 1946
subst 1944 1928 159 1945 1947
+ 1 1939
= 1940 1949
spec 53 166 198
refl 1937
law 1952
subst 1950 1936 166 1951 1953
subst 1941 1942 430 1948 1954
* 452 1
* 373 1
* 371 1
+ 1957 1958
= 1956 1959
* 163 160
+ 1961 5
* 1962 1
* 1961 1
+ 1964 56
= 1963 1965
all 1966
spec 77 166 198
spec 1967 159 1968
spec 1960 51 1969
subst 1935 1937 430 1955 1970
refl 1932
law 1972
subst 1934 1926 430 1971 1973
+ 1 1929
= 1930 1975
spec 53 161 198
refl 1927
law 1978
subst 1976 1925 161 1977 1979
subst 1931 1932 431 1974 1980
* 453 1
* 159 1
+ 1983 1956
= 1982 1984
+ 371 5
* 1986 1
+ 1958 56
= 1987 1988
all 1989
spec 77 161 198
spec 1990 430 1991
spec 1985 51 1992
subst 1924 1927 431 1981 1993
refl 1921
law 1995
subst 1923 1915 431 1994 1996
+ 1 1918
= 1919 1998
spec 53 164 198
refl 1916
law 2001
subst 1999 1914 164 2000 2002
subst 1920 1921 432 1997 2003
* 454 1
* 182 1
+ 2006 1982
= 2005 2007
+ 356 5
* 2009 1
* 356 1
+ 2011 56
= 2010 2012
all 2013
spec 77 164 198
spec 2014 431 2015
spec 2008 51 2016
subst 1913 1916 432 2004 2017
refl 1910
law 2019
subst 1912 1904 432 2018 2020
+ 1 1907
= 1908 2022
spec 53 403 198
refl 1905
law 2025
subst 2023 1903 403 2024 2026
subst 1909 1910 433 2021 2027
* 455 1
* 451 1
+ 2030 2005
= 2029 2031
* 125 490
+ 2033 5
* 2034 1
* 2033 1
+ 2036 56
= 2035 2037
all 2038
spec 77 403 198
spec 2039 432 2040
spec 2032 51 2041
subst 1902 1905 433 2028 2042
refl 1899
law 2044
subst 1901 1893 433 2043 2045
+ 1 1896
= 1897 2047
spec 53 402 198
refl 1894
law 2050
subst 2048 1892 402 2049 2051
subst 1898 1899 434 2046 2052
* 456 1
* 450 1
+ 2055 2029
= 2054 2056
* 125 468
+ 2058 5
* 2059 1
* 2058 1
+ 2061 56
= 2060 2062
all 2063
spec 77 402 198
spec 2064 433 2065
spec 2057 51 2066
subst 1891 1894 434 2053 2067
refl 1888
law 2069
subst 1890 1882 434 2068 2070
+ 1 1885
= 1886 2072
spec 53 400 198
refl 1883
law 2075
subst 2073 1881 400 2074 2076
subst 1887 1888 435 2071 2077
* 457 1
* 449 1
+ 2080 2054
= 2079 2081
* 17 591
+ 2083 5
* 2084 1
* 2083 1
+ 2086 56
= 2085 2087
all 2088
spec 77 400 198
spec 2089 434 2090
spec 2082 51 2091
subst 1880 1883 435 2078 2092
refl 1877
law 2094
subst 1879 1871 435 2093 2095
+ 1 1874
= 1875 2097
spec 53 397 198
refl 1872
law 2100
subst 2098 1870 397 2099 2101
subst 1876 1877 436 2096 2102
* 458 1
* 404 1
+ 2105 2079
= 2104 2106
+ 441 5
* 2108 1
* 441 1
+ 2110 56
= 2109 2111
all 2112
spec 77 397 198
spec 2113 435 2114
spec 2107 51 2115
subst 1869 1872 436 2103 2116
= 387 52
= 379 1
+ 161 159
+ 403 167
+ 402 2121
+ 400 2122
+ 397 2123
+ 2120 2124
+ 159 371
+ 451 374
+ 450 2127
+ 449 2128
+ 404 2129
+ 2126 2130
= 2131 1
+ 164 430
+ 403 2133
+ 402 2134
+ 400 2135
+ 397 2136
+ 161 2137
+ 182 452
+ 451 2139
+ 450 2140
+ 449 2141
+ 404 2142
+ 159 2143
= 2144 1
+ 161 2136
+ 397 2146
+ 159 2142
+ 404 2148
= 2149 463
= 2148 1
+ 161 2135
+ 400 2152
+ 159 2141
+ 449 2154
= 2155 528
= 2154 1
+ 161 2134
+ 402 2158
+ 159 2140
+ 450 2160
= 2161 584
= 2160 1
+ 161 2133
+ 403 2164
+ 159 2139
+ 451 2166
= 2167 586
+ 159 750
+ 182 752
= 2169 2170
+ 371 8
+ 371 1
+ 5 2173
= 2172 2174
all 2175
spec 34 161 198
spec 2176 164 2177
spec 2171 430 2178
refl 2165
law 2180
subst 2168 2164 432 2179 2181
+ 159 586
+ 451 752
= 2183 2184
spec 2176 403 2177
spec 2185 2133 2186
subst 2163 2165 433 2182 2187
refl 2159
law 2189
subst 2162 2158 433 2188 2190
+ 159 584
+ 450 752
= 2192 2193
spec 2176 402 2177
spec 2194 2134 2195
subst 2157 2159 434 2191 2196
refl 2153
law 2198
subst 2156 2152 434 2197 2199
+ 159 528
+ 449 752
= 2201 2202
spec 2176 400 2177
spec 2203 2135 2204
subst 2151 2153 435 2200 2205
refl 2147
law 2207
subst 2150 2146 435 2206 2208
+ 159 463
+ 404 752
= 2210 2211
spec 2176 397 2177
spec 2212 2136 2213
subst 2145 2147 436 2209 2214
+ 159 2124
+ 161 2216
+ 371 2130
+ 159 2218
= 2219 752
= 2218 1
+ 159 2123
+ 397 2222
+ 371 2129
+ 404 2224
= 2225 463
= 2224 1
+ 159 2122
+ 400 2228
+ 371 2128
+ 449 2230
= 2231 528
= 2230 1
+ 159 2121
+ 402 2234
+ 371 2127
+ 450 2236
= 2237 584
= 2236 1
+ 159 167
+ 403 2240
+ 371 374
+ 451 2242
= 2243 586
= 2242 1
+ 159 166
+ 164 2246
+ 371 373
+ 182 2248
= 2249 750
+ 1 371
= 2173 2251
spec 15 159 198
spec 2252 166 2253
refl 2247
law 2255
subst 2250 2246 430 2254 2256
+ 371 750
+ 182 2173
= 2258 2259
* 163 168
+ 2261 8
+ 2261 1
+ 5 2263
= 2262 2264
all 2265
spec 34 159 198
spec 2266 164 2267
spec 2260 166 2268
subst 2245 2247 2133 2257 2269
refl 2241
law 2271
subst 2244 2240 2133 2270 2272
+ 371 586
+ 451 2173
= 2274 2275
spec 2266 403 2267
spec 2276 167 2277
subst 2239 2241 2134 2273 2278
refl 2235
law 2280
subst 2238 2234 2134 2279 2281
+ 371 584
+ 450 2173
= 2283 2284
spec 2266 402 2267
spec 2285 2121 2286
subst 2233 2235 2135 2282 2287
refl 2229
law 2289
subst 2232 2228 2135 2288 2290
+ 371 528
+ 449 2173
= 2292 2293
spec 2266 400 2267
spec 2294 2122 2295
subst 2227 2229 2136 2291 2296
refl 2223
law 2298
subst 2226 2222 2136 2297 2299
+ 371 463
+ 404 2173
= 2301 2302
spec 2266 397 2267
spec 2303 2123 2304
subst 2221 2223 2137 2300 2305
refl 2217
law 2307
subst 2220 2216 2137 2306 2308
+ 2126 1
+ 159 2173
= 2310 2311
+ 1986 1
= 2313 2172
all 2314
spec 23 161 198
spec 2315 159 2316
spec 2312 2124 2317
subst 2132 2217 2138 2309 2318
subst 2132 2138 436 2215 2319
+ 2120 179
+ 2126 378
= 2322 2310
= 378 1
+ 402 403
+ 400 2325
+ 397 2326
+ 167 2327
+ 450 451
+ 449 2329
+ 404 2330
+ 374 2331
= 2332 1
+ 403 166
+ 402 2334
+ 400 2335
+ 397 2336
+ 164 2337
+ 451 373
+ 450 2339
+ 449 2340
+ 404 2341
+ 182 2342
= 2343 1
+ 164 2336
+ 397 2345
+ 182 2341
+ 404 2347
= 2348 463
= 2347 1
+ 164 2335
+ 400 2351
+ 182 2340
+ 449 2353
= 2354 528
= 2353 1
+ 164 2334
+ 402 2357
+ 182 2339
+ 450 2359
= 2360 584
+ 182 586
+ 451 750
= 2362 2363
+ 356 8
+ 5 977
= 2365 2366
all 2367
spec 34 164 198
spec 2368 403 2369
spec 2364 166 2370
refl 2358
law 2372
subst 2361 2357 2121 2371 2373
+ 182 584
+ 450 750
= 2375 2376
spec 2368 402 2369
spec 2377 2334 2378
subst 2356 2358 2122 2374 2379
refl 2352
law 2381
subst 2355 2351 2122 2380 2382
+ 182 528
+ 449 750
= 2384 2385
spec 2368 400 2369
spec 2386 2335 2387
subst 2350 2352 2123 2383 2388
refl 2346
law 2390
subst 2349 2345 2123 2389 2391
+ 182 463
+ 404 750
= 2393 2394
spec 2368 397 2369
spec 2395 2336 2396
subst 2344 2346 2124 2392 2397
+ 166 2327
+ 164 2399
+ 373 2331
+ 182 2401
= 2402 750
= 2401 1
+ 166 2326
+ 397 2405
+ 373 2330
+ 404 2407
= 2408 463
= 2407 1
+ 166 2325
+ 400 2411
+ 373 2329
+ 449 2413
= 2414 528
= 2413 1
+ 166 403
+ 402 2417
+ 373 451
+ 450 2419
= 2420 584
+ 1 373
= 868 2422
spec 15 166 198
spec 2423 403 2424
refl 2418
law 2426
subst 2421 2417 2334 2425 2427
+ 373 584
+ 450 868
= 2429 2430
+ 1961 8
+ 1961 1
+ 5 2433
= 2432 2434
all 2435
spec 34 166 198
spec 2436 402 2437
spec 2431 403 2438
subst 2416 2418 2335 2428 2439
refl 2412
law 2441
subst 2415 2411 2335 2440 2442
+ 373 528
+ 449 868
= 2444 2445
spec 2436 400 2437
spec 2446 2325 2447
subst 2410 2412 2336 2443 2448
refl 2406
law 2450
subst 2409 2405 2336 2449 2451
+ 373 463
+ 404 868
= 2453 2454
spec 2436 397 2437
spec 2455 2326 2456
subst 2404 2406 2337 2452 2457
refl 2400
law 2459
subst 2403 2399 2337 2458 2460
+ 374 1
+ 182 868
= 2462 2463
+ 2009 1
= 2465 2365
all 2466
spec 23 164 198
spec 2467 166 2468
spec 2464 2327 2469
subst 2333 2400 2338 2461 2470
subst 2333 2338 2124 2398 2471
= 378 2462
= 377 1
+ 397 400
+ 2325 2475
+ 404 449
+ 2329 2477
= 2478 1
+ 400 403
+ 397 2480
+ 402 2481
+ 449 451
+ 404 2483
+ 450 2484
= 2485 1
+ 402 2480
+ 397 2487
+ 450 2483
+ 404 2489
= 2490 463
+ 450 528
+ 449 584
= 2492 2493
+ 2058 8
+ 2058 1
+ 5 2496
= 2495 2497
all 2498
spec 34 402 198
spec 2499 400 2500
spec 2494 403 2501
refl 2488
law 2503
subst 2491 2487 2326 2502 2504
+ 450 463
+ 404 584
= 2506 2507
spec 2499 397 2500
spec 2508 2480 2509
subst 2486 2488 2327 2505 2510
+ 403 2475
+ 402 2512
+ 451 2477
+ 450 2514
= 2515 584
= 2514 1
+ 403 400
+ 397 2518
+ 451 449
+ 404 2520
= 2521 463
+ 1 451
= 586 2523
spec 15 403 198
spec 2524 400 2525
refl 2519
law 2527
subst 2522 2518 2480 2526 2528
+ 451 463
+ 404 586
= 2530 2531
+ 2033 8
+ 2033 1
+ 5 2534
= 2533 2535
all 2536
spec 34 403 198
spec 2537 397 2538
spec 2532 400 2539
subst 2517 2519 2481 2529 2540
refl 2513
law 2542
subst 2516 2512 2481 2541 2543
+ 2329 1
+ 450 586
= 2545 2546
+ 2059 1
= 2548 2495
all 2549
spec 23 402 198
spec 2550 403 2551
spec 2547 2475 2552
subst 2479 2513 2482 2544 2553
subst 2479 2482 2327 2511 2554
+ 2325 177
+ 2329 376
= 2557 2545
= 376 1
* 1704 1
* 1706 5
= 2561 1
* 175 1
+ 2563 1804
* 360 5
+ 1710 2565
= 2566 1
+ 397 1804
+ 404 2565
= 2569 463
= 2565 1
* 125 1587
* 165 1634
= 2573 1
* 147 168
spec 1579 168 1581
* 1583 168
* 1585 200
= 2578 1646
refl 2577
law 2580
subst 2579 1583 147 1592 2581
= 1 2578
spec 1599 168 1606
subst 2583 2577 2572 2584 2581
subst 2574 2577 2575 2582 2585
subst 2574 2575 400 2576 2586
* 165 205
= 2588 1577
refl 1805
law 2590
subst 2589 206 1587 1670 2591
spec 1758 1 1759
subst 2571 1805 2572 2592 2593
subst 2571 2572 400 2587 2594
refl 2568
law 2596
subst 2570 1804 400 2595 2597
+ 1 2565
= 2566 2599
= 1710 1
* 17 1569
= 1720 1
* 145 170
spec 1640 170 1641
* 67 170
= 1732 1587
refl 2606
law 2608
subst 2607 67 145 1650 2609
= 1 1732
spec 1657 170 1660
subst 2611 2606 2602 2612 2609
subst 2603 2606 2604 2610 2613
subst 2603 2604 397 2605 2614
* 17 250
= 1749 1583
refl 2616
law 2618
subst 2617 250 1569 1616 2619
spec 1806 1 1807
subst 2601 2616 2602 2620 2621
subst 2601 2602 397 2615 2622
refl 2564
law 2624
subst 2600 2563 397 2623 2625
subst 2567 2568 2475 2598 2626
spec 1817 1 1824
subst 2562 2564 2475 2627 2628
= 376 61
refl 177
law 2631
subst 2630 176 1704 1832 2632
subst 2559 2560 2475 2629 2633
refl 2556
law 2635
subst 2558 177 2475 2634 2636
+ 1 376
= 377 2638
= 375 1
* 169 5
* 171 5
+ 2641 2642
* 363 17
* 364 17
+ 2644 2645
= 2646 1
+ 402 2642
+ 450 2645
= 2649 584
= 2645 1
* 125 1769
* 165 169
= 2653 1
* 144 170
spec 1727 170 1730
* 1644 170
* 1733 168
= 2658 1587
refl 2657
law 2660
subst 2659 1644 144 1736 2661
= 1 2658
spec 1743 170 1744
subst 2663 2657 2652 2664 2661
subst 2654 2657 2655 2662 2665
subst 2654 2655 403 2656 2666
* 125 246
* 165 233
= 2669 1577
refl 2668
law 2671
subst 2670 246 1769 1800 2672
spec 1622 5 1623
subst 2651 2668 2652 2673 2674
subst 2651 2652 403 2667 2675
refl 2648
law 2677
subst 2650 2642 403 2676 2678
+ 1 2645
= 2646 2680
= 2644 1
* 17 1571
* 125 1721
= 2684 1
* 148 168
spec 1777 168 1778
* 66 168
* 1781 200
= 2689 1646
refl 2688
law 2691
subst 2690 66 148 1784 2692
= 1 2689
spec 1791 168 1792
subst 2694 2688 2683 2695 2692
subst 2685 2688 2686 2693 2696
subst 2685 2686 402 2687 2697
* 17 199
* 125 237
= 2700 1583
refl 2699
law 2702
subst 2701 199 1571 1752 2703
spec 1676 5 1677
subst 2682 2699 2683 2704 2705
subst 2682 2683 402 2698 2706
refl 2643
law 2708
subst 2681 2641 402 2707 2709
subst 2647 2648 2325 2679 2710
spec 1687 5 1695
subst 2640 2643 2325 2711 2712
refl 178
law 2714
subst 2639 173 2325 2713 2715
subst 2474 2556 2476 2637 2716
subst 2474 2476 2327 2555 2717
refl 179
law 2719
subst 2473 178 2327 2718 2720
subst 2324 2328 2124 2472 2721
refl 2321
law 2723
subst 2323 179 2124 2722 2724
+ 1 378
= 379 2726
spec 2252 161 2253
refl 180
law 2729
subst 2727 162 2120 2728 2730
subst 2119 2321 2125 2725 2731
subst 2119 2125 436 2320 2732
refl 312
law 2734
subst 2118 180 436 2733 2735
subst 1866 1867 436 2117 2736
subst 1865 312 436 2737 392
subst 1151 1155 1152 1863 2738
subst 1151 1152 436 1154 2739
refl 1148
law 2741
subst 1150 314 436 2740 2742
+ 1 389
= 420 2744
= 329 1
+ 404 423
+ 399 2747
+ 185 181
+ 401 2749
+ 398 2750
+ 2748 2751
+ 441 442
+ 439 2753
+ 184 171
+ 440 2755
+ 438 2756
+ 2754 2757
= 2758 1
+ 398 427
+ 399 2760
+ 439 465
+ 438 487
= 2762 2763
spec 496 398 497
spec 2764 427 2765
+ 2747 2751
+ 399 2767
+ 2753 2757
+ 439 2769
= 2770 487
= 2769 1
+ 401 425
+ 398 2773
+ 404 2774
+ 440 444
+ 438 2776
+ 441 2777
= 2778 1
+ 404 2773
+ 398 2780
+ 441 2776
+ 438 2782
= 2783 465
+ 441 530
= 2785 1548
spec 597 401 598
spec 2786 425 2787
refl 2781
law 2789
subst 2784 2780 427 2788 2790
spec 1540 2773 1541
subst 2779 2781 2760 2791 2792
+ 423 2751
+ 404 2794
+ 442 2757
+ 441 2796
= 2797 588
= 2796 1
+ 185 183
+ 401 2800
+ 398 2801
+ 184 2802
+ 184 357
+ 440 2804
+ 438 2805
+ 358 2806
= 2807 1
+ 184 2801
+ 398 2809
+ 358 2805
+ 438 2811
= 2812 465
= 2811 1
+ 184 2800
+ 401 2815
+ 358 2804
+ 440 2817
= 2818 530
= 2817 1
+ 184 183
+ 185 2821
+ 358 357
+ 184 2823
= 2824 663
+ 358 754
+ 171 667
= 2826 2827
spec 877 181 878
spec 2828 182 2829
refl 2822
law 2831
subst 2825 2821 424 2830 2832
+ 358 663
= 2834 1479
spec 877 185 878
spec 2835 183 2836
subst 2820 2822 425 2833 2837
refl 2816
law 2839
subst 2819 2815 425 2838 2840
spec 1453 2800 1454
subst 2814 2816 2773 2841 2842
refl 2810
law 2844
subst 2813 2809 2773 2843 2845
spec 1471 2801 1472
subst 2808 2810 2774 2846 2847
+ 182 2751
+ 184 2849
+ 356 2757
+ 358 2851
= 2852 667
= 2851 1
+ 182 2750
+ 398 2855
+ 356 2756
+ 438 2857
= 2858 465
= 2857 1
+ 182 2749
+ 401 2861
+ 356 2755
+ 440 2863
= 2864 530
= 2863 1
+ 182 181
+ 185 2867
+ 356 171
+ 184 2869
= 2870 663
spec 1292 181 1293
refl 2868
law 2873
subst 2871 2867 183 2872 2874
spec 1300 181 1301
subst 2866 2868 2800 2875 2876
refl 2862
law 2878
subst 2865 2861 2800 2877 2879
spec 1318 2749 1319
subst 2860 2862 2801 2880 2881
refl 2856
law 2883
subst 2859 2855 2801 2882 2884
spec 1336 2750 1337
subst 2854 2856 2802 2885 2886
refl 2850
law 2888
subst 2853 2849 2802 2887 2889
spec 1048 2751 1054
subst 2799 2850 2803 2890 2891
subst 2799 2803 2774 2848 2892
refl 2795
law 2894
subst 2798 2794 2774 2893 2895
+ 2753 1
+ 441 1046
= 2897 2898
spec 1097 423 1098
spec 2899 2751 2900
subst 2772 2795 2775 2896 2901
subst 2772 2775 2760 2793 2902
refl 2768
law 2904
subst 2771 2767 2760 2903 2905
+ 2754 1
+ 439 2897
= 2907 2908
spec 1127 2747 1128
spec 2909 2751 2910
subst 2759 2768 2761 2906 2911
subst 2759 2761 429 2766 2912
+ 2748 262
+ 2754 277
= 2915 2907
= 277 1
+ 165 158
+ 1769 2918
+ 1587 2919
* 2920 17
+ 163 170
+ 169 2922
+ 1634 2923
* 2924 125
= 2925 1
* 1587 17
* 2919 17
+ 2927 2928
* 1634 125
* 2923 125
+ 2930 2931
= 2932 1
+ 398 2928
+ 438 2931
= 2935 465
= 2931 1
* 1769 17
* 2918 17
+ 2938 2939
* 169 125
* 2922 125
+ 2941 2942
= 2943 1
+ 401 2939
+ 440 2942
= 2946 530
= 2942 1
* 158 17
+ 1733 2949
* 163 125
* 170 125
+ 2951 2952
= 2953 1
+ 185 2949
+ 184 2952
= 2956 663
= 250 1569
spec 63 158 198
spec 2958 17 2959
refl 2955
law 2961
subst 2957 2949 181 2960 2962
+ 1 2952
= 2953 2964
* 163 1
* 1 163
= 2966 2967
spec 63 165 198
spec 2968 17 2969
refl 2950
law 2971
subst 2965 1733 185 2970 2972
subst 2954 2955 2749 2963 2973
* 2922 1
+ 2966 250
= 2975 2976
+ 160 5
* 2978 1
* 160 1
+ 2980 56
= 2979 2981
all 2982
spec 77 165 198
spec 2983 158 2984
spec 2977 17 2985
subst 2948 2950 2749 2974 2986
refl 2945
law 2988
subst 2947 2939 2749 2987 2989
+ 1 2942
= 2943 2991
= 2941 1
* 170 17
* 5 2994
* 168 125
* 17 2996
= 2997 67
spec 1614 17 1615
refl 2995
law 3000
subst 2998 2994 175 2999 3001
= 1558 1665
spec 1728 170 1729
spec 3003 17 3004
subst 2993 2995 401 3002 3005
refl 2940
law 3007
subst 2992 2938 401 3006 3008
subst 2944 2945 2750 2990 3009
* 2923 1
+ 1558 2975
= 3011 3012
+ 363 5
* 3014 1
+ 1674 56
= 3015 3016
all 3017
spec 77 1769 198
spec 3018 2918 3019
spec 3013 17 3020
subst 2937 2940 2750 3010 3021
refl 2934
law 3023
subst 2936 2928 2750 3022 3024
+ 1 2931
= 2932 3026
= 2930 1
* 1 233
* 5 334
= 3030 56
spec 1668 17 1669
refl 3029
law 3033
subst 3031 233 169 3032 3034
* 1634 1
* 5 201
= 3036 3037
spec 82 168 1580
spec 3038 17 3039
subst 3028 3029 398 3035 3040
refl 2929
law 3042
subst 3027 2927 398 3041 3043
subst 2933 2934 2751 3025 3044
* 2924 1
+ 3036 3011
= 3046 3047
* 17 217
+ 3049 5
* 3050 1
* 3049 1
+ 3052 56
= 3051 3053
all 3054
spec 77 1587 198
spec 3055 2919 3056
spec 3048 17 3057
subst 2926 2929 2751 3045 3058
* 2920 258
* 2924 256
= 3061 3046
add0 17
law 3063
refl 3060
law 3065
subst 3062 258 17 3064 3066
= 277 274
+ 1769 165
+ 1587 3069
+ 158 3070
+ 169 163
+ 1634 3072
+ 170 3073
= 3074 1
+ 158 3069
+ 1587 3076
+ 170 3072
+ 1634 3078
+ 1634 1
= 3079 3080
= 3078 1
+ 158 165
+ 1769 3083
+ 170 163
+ 169 3085
+ 169 1
= 3086 3087
+ 170 1
+ 1 170
= 3089 3090
spec 15 158 198
spec 3091 165 3092
refl 3084
law 3094
subst 3088 3083 2918 3093 3095
+ 170 3087
+ 169 3089
= 3097 3098
+ 168 8
+ 168 1
+ 5 3101
= 3100 3102
all 3103
spec 34 158 198
spec 3104 1769 3105
spec 3099 165 3106
subst 3082 3084 2919 3096 3107
refl 3077
law 3109
subst 3081 3076 2919 3108 3110
+ 170 3080
+ 1634 3089
= 3112 3113
spec 3104 1587 3105
spec 3114 3069 3115
subst 3075 3077 2920 3111 3116
= 272 3089
= 271 1
+ 1587 1769
+ 165 3120
+ 1634 169
+ 163 3122
= 3123 1
+ 165 1769
+ 1587 3125
+ 163 169
+ 1634 3127
= 3128 3080
+ 163 1
+ 1 163
= 3130 3131
spec 15 165 198
spec 3132 1769 3133
refl 3126
law 3135
subst 3129 3125 3069 3134 3136
+ 163 3080
+ 1634 3130
= 3138 3139
+ 160 8
+ 160 1
+ 5 3142
= 3141 3143
all 3144
spec 34 165 198
spec 3145 1587 3146
spec 3140 1769 3147
subst 3124 3126 3070 3137 3148
= 271 3130
= 270 1
+ 1769 1587
+ 1 169
= 3087 3153
spec 15 1769 198
spec 3154 1587 3155
+ 1769 206
+ 169 205
= 3158 3087
refl 3157
law 3160
subst 3159 206 1587 1670 3161
+ 1 205
= 270 3163
refl 247
law 3165
subst 3164 246 1769 1800 3166
subst 3151 3157 3152 3162 3167
subst 3151 3152 3120 3156 3168
refl 248
law 3170
subst 3150 247 3120 3169 3171
subst 3119 3121 3070 3149 3172
refl 249
law 3174
subst 3118 248 3070 3173 3175
subst 280 3071 2920 3117 3176
refl 262
law 3178
subst 3068 249 2920 3177 3179
subst 2917 3060 2921 3067 3180
subst 2917 2921 2751 3059 3181
refl 2914
law 3183
subst 2916 262 2751 3182 3184
+ 1 277
= 329 3186
= 328 1
+ 163 160
+ 1571 3189
+ 1569 3190
* 3191 125
+ 160 158
+ 1721 3193
+ 1571 3194
* 3195 165
= 3196 1
* 1569 125
* 3190 125
+ 3198 3199
* 1571 165
* 3194 165
+ 3201 3202
= 3203 1
+ 399 3199
+ 439 3202
= 3206 487
= 3202 1
* 1571 125
* 3189 125
+ 3209 3210
* 1721 165
* 3193 165
+ 3212 3213
= 3214 1
+ 404 3210
+ 441 3213
= 3217 588
= 3213 1
* 160 125
+ 2951 3220
* 160 165
* 158 165
+ 3222 3223
= 3224 1
+ 184 3220
+ 358 3223
= 3227 667
* 158 1
* 1 158
= 3229 3230
spec 63 160 198
spec 3231 125 3232
refl 3226
law 3234
subst 3228 3220 182 3233 3235
+ 1 3223
= 3224 3237
* 1 160
= 2980 3239
spec 63 163 198
spec 3240 125 3241
refl 3221
law 3243
subst 3238 2951 184 3242 3244
subst 3225 3226 423 3236 3245
* 3193 1
+ 2980 3229
= 3247 3248
+ 158 5
* 3250 1
+ 3229 56
= 3251 3252
all 3253
spec 77 163 198
spec 3254 160 3255
spec 3249 125 3256
subst 3219 3221 423 3246 3257
refl 3216
law 3259
subst 3218 3210 423 3258 3260
+ 1 3213
= 3214 3262
= 3212 1
* 5 2996
* 200 165
* 17 3266
= 3267 67
spec 1668 125 1669
refl 3265
law 3270
subst 3268 2996 174 3269 3271
* 1721 1
* 17 201
= 3273 3274
spec 1728 168 1729
spec 3275 125 3276
subst 3264 3265 404 3272 3277
refl 3211
law 3279
subst 3263 3209 404 3278 3280
subst 3215 3216 2747 3261 3281
* 3194 1
+ 3273 3247
= 3283 3284
* 125 217
+ 3286 5
* 3287 1
* 3286 1
+ 3289 56
= 3288 3290
all 3291
spec 77 1571 198
spec 3292 3189 3293
spec 3285 125 3294
subst 3208 3211 2747 3282 3295
refl 3205
law 3297
subst 3207 3199 2747 3296 3298
+ 1 3202
= 3203 3300
= 3201 1
* 1 2952
* 168 165
* 5 3304
= 3305 56
spec 1614 125 1615
refl 3303
law 3308
subst 3306 2952 171 3307 3309
* 1571 1
* 5 206
= 3311 3312
spec 82 170 1580
spec 3313 125 3314
subst 3302 3303 399 3310 3315
refl 3200
law 3317
subst 3301 3198 399 3316 3318
subst 3204 3205 2748 3299 3319
* 3195 1
+ 3311 3283
= 3321 3322
+ 1721 5
* 3324 1
+ 3273 56
= 3325 3326
all 3327
spec 77 1569 198
spec 3328 3190 3329
spec 3323 125 3330
subst 3197 3200 2748 3320 3331
* 3191 256
* 3195 267
= 3334 3321
add0 125
law 3336
refl 3333
law 3338
subst 3335 256 125 3337 3339
= 328 276
= 324 1
+ 1571 163
+ 1569 3343
+ 160 3344
+ 1721 160
+ 1571 3346
+ 158 3347
= 3348 1
+ 160 3343
+ 1569 3350
+ 158 3346
+ 1571 3352
+ 1571 1
= 3353 3354
= 3352 1
+ 160 163
+ 1571 3357
+ 158 160
+ 1721 3359
+ 1721 1
= 3360 3361
+ 158 1
+ 1 158
= 3363 3364
spec 15 160 198
spec 3365 163 3366
refl 3358
law 3368
subst 3362 3357 3189 3367 3369
+ 158 3361
+ 1721 3363
= 3371 3372
+ 170 8
+ 5 3089
= 3374 3375
all 3376
spec 34 160 198
spec 3377 1571 3378
spec 3373 163 3379
subst 3356 3358 3190 3370 3380
refl 3351
law 3382
subst 3355 3350 3190 3381 3383
+ 158 3354
+ 1571 3363
= 3385 3386
spec 3377 1569 3378
spec 3387 3343 3388
subst 3349 3351 3191 3384 3389
= 324 3363
= 323 1
+ 1569 1571
+ 163 3393
+ 1571 1721
+ 160 3395
= 3396 1
+ 163 1571
+ 1569 3398
+ 160 1721
+ 1571 3400
= 3401 3354
+ 1 160
= 3142 3403
spec 15 163 198
spec 3404 1571 3405
refl 3399
law 3407
subst 3402 3398 3343 3406 3408
+ 160 3354
+ 1571 3142
= 3410 3411
+ 158 8
+ 5 3363
= 3413 3414
all 3415
spec 34 163 198
spec 3416 1569 3417
spec 3412 1571 3418
subst 3397 3399 3344 3409 3419
= 323 3142
= 322 1
+ 1571 1569
+ 1 1721
= 3361 3424
spec 15 1571 198
spec 3425 1569 3426
+ 1571 250
+ 1721 199
= 3429 3361
refl 3428
law 3431
subst 3430 250 1569 1616 3432
+ 1 199
= 322 3434
refl 251
law 3436
subst 3435 199 1571 1752 3437
subst 3422 3428 3423 3433 3438
subst 3422 3423 3393 3427 3439
refl 252
law 3441
subst 3421 251 3393 3440 3442
subst 3392 3394 3344 3420 3443
refl 253
law 3445
subst 3391 252 3344 3444 3446
subst 3342 3345 3191 3390 3447
refl 261
law 3449
subst 3341 253 3191 3448 3450
subst 3188 3333 3192 3340 3451
subst 3188 3192 2748 3332 3452
refl 263
law 3454
subst 3187 261 2748 3453 3455
subst 2746 2914 2752 3185 3456
subst 2746 2752 429 2913 3457
refl 384
law 3459
subst 2745 263 429 3458 3460
subst 422 1148 437 2743 3461
subst 422 437 419 1147 3462
subst 421 384 419 3463 3460
+ 436 429
+ 458 448
= 3466 1
+ 435 429
+ 397 3468
+ 457 448
+ 404 3470
= 3471 463
= 3470 1
+ 399 415
+ 398 3474
+ 400 3475
+ 440 518
+ 439 3477
+ 438 3478
+ 449 3479
= 3480 1
+ 400 3474
+ 398 3482
+ 449 3478
+ 438 3484
= 3485 465
+ 449 487
+ 439 528
= 3487 3488
+ 2083 8
+ 2083 1
+ 5 3491
= 3490 3492
all 3493
spec 34 400 198
spec 3494 399 3495
spec 3489 415 3496
refl 3483
law 3498
subst 3486 3482 417 3497 3499
+ 449 465
+ 438 528
= 3501 3502
spec 3494 398 3495
spec 3503 3474 3504
subst 3481 3483 418 3500 3505
+ 434 429
+ 400 3507
+ 456 448
+ 449 3509
= 3510 528
= 3509 1
+ 401 413
+ 399 3513
+ 398 3514
+ 402 3515
+ 440 517
+ 439 3517
+ 438 3518
+ 450 3519
= 3520 1
+ 402 3514
+ 398 3522
+ 450 3518
+ 438 3524
= 3525 465
= 3524 1
+ 402 3513
+ 399 3528
+ 450 3517
+ 439 3530
= 3531 487
+ 450 530
+ 440 584
= 3533 3534
spec 2499 401 2500
spec 3535 413 3536
refl 3529
law 3538
subst 3532 3528 415 3537 3539
+ 450 487
+ 439 584
= 3541 3542
spec 2499 399 2500
spec 3543 3513 3544
subst 3527 3529 3474 3540 3545
refl 3523
law 3547
subst 3526 3522 3474 3546 3548
+ 450 465
+ 438 584
= 3550 3551
spec 2499 398 2500
spec 3552 3514 3553
subst 3521 3523 3475 3549 3554
+ 433 429
+ 402 3556
+ 455 448
+ 450 3558
= 3559 584
= 3558 1
+ 401 412
+ 399 3562
+ 398 3563
+ 403 3564
+ 440 516
+ 439 3566
+ 438 3567
+ 451 3568
= 3569 1
+ 403 3563
+ 398 3571
+ 451 3567
+ 438 3573
= 3574 465
= 3573 1
+ 403 3562
+ 399 3577
+ 451 3566
+ 439 3579
= 3580 487
+ 451 530
+ 440 586
= 3582 3583
spec 2537 401 2538
spec 3584 412 3585
refl 3578
law 3587
subst 3581 3577 3513 3586 3588
+ 451 487
+ 439 586
= 3590 3591
spec 2537 399 2538
spec 3592 3562 3593
subst 3576 3578 3514 3589 3594
refl 3572
law 3596
subst 3575 3571 3514 3595 3597
+ 451 465
+ 438 586
= 3599 3600
spec 2537 398 2538
spec 3601 3563 3602
subst 3570 3572 3515 3598 3603
+ 432 429
+ 403 3605
+ 454 448
+ 451 3607
= 3608 586
= 3607 1
+ 185 409
+ 404 3611
+ 401 3612
+ 399 3613
+ 398 3614
+ 164 3615
+ 184 513
+ 441 3617
+ 440 3618
+ 439 3619
+ 438 3620
+ 182 3621
= 3622 1
+ 164 3614
+ 398 3624
+ 182 3620
+ 438 3626
= 3627 465
= 3626 1
+ 164 3613
+ 399 3630
+ 182 3619
+ 439 3632
= 3633 487
= 3632 1
+ 164 3612
+ 401 3636
+ 182 3618
+ 440 3638
= 3639 530
= 3638 1
+ 164 3611
+ 404 3642
+ 182 3617
+ 441 3644
= 3645 588
+ 182 663
+ 184 750
= 3647 3648
spec 2368 185 2369
spec 3649 409 3650
refl 3643
law 3652
subst 3646 3642 411 3651 3653
+ 182 588
+ 441 750
= 3655 3656
spec 2368 404 2369
spec 3657 3611 3658
subst 3641 3643 412 3654 3659
refl 3637
law 3661
subst 3640 3636 412 3660 3662
+ 182 530
+ 440 750
= 3664 3665
spec 2368 401 2369
spec 3666 3612 3667
subst 3635 3637 3562 3663 3668
refl 3631
law 3670
subst 3634 3630 3562 3669 3671
+ 182 487
+ 439 750
= 3673 3674
spec 2368 399 2369
spec 3675 3613 3676
subst 3629 3631 3563 3672 3677
refl 3625
law 3679
subst 3628 3624 3563 3678 3680
+ 182 465
+ 438 750
= 3682 3683
spec 2368 398 2369
spec 3684 3614 3685
subst 3623 3625 3564 3681 3686
+ 431 429
+ 164 3688
+ 453 448
+ 182 3690
= 3691 750
= 3690 1
+ 185 408
+ 404 3694
+ 401 3695
+ 399 3696
+ 398 3697
+ 161 3698
+ 184 512
+ 441 3700
+ 440 3701
+ 439 3702
+ 438 3703
+ 159 3704
= 3705 1
+ 161 3697
+ 398 3707
+ 159 3703
+ 438 3709
= 3710 465
= 3709 1
+ 161 3696
+ 399 3713
+ 159 3702
+ 439 3715
= 3716 487
= 3715 1
+ 161 3695
+ 401 3719
+ 159 3701
+ 440 3721
= 3722 530
= 3721 1
+ 161 3694
+ 404 3725
+ 159 3700
+ 441 3727
= 3728 588
+ 159 663
+ 184 752
= 3730 3731
spec 2176 185 2177
spec 3732 408 3733
refl 3726
law 3735
subst 3729 3725 3611 3734 3736
+ 159 588
+ 441 752
= 3738 3739
spec 2176 404 2177
spec 3740 3694 3741
subst 3724 3726 3612 3737 3742
refl 3720
law 3744
subst 3723 3719 3612 3743 3745
+ 159 530
+ 440 752
= 3747 3748
spec 2176 401 2177
spec 3749 3695 3750
subst 3718 3720 3613 3746 3751
refl 3714
law 3753
subst 3717 3713 3613 3752 3754
+ 159 487
+ 439 752
= 3756 3757
spec 2176 399 2177
spec 3758 3696 3759
subst 3712 3714 3614 3755 3760
refl 3708
law 3762
subst 3711 3707 3614 3761 3763
+ 159 465
+ 438 752
= 3765 3766
spec 2176 398 2177
spec 3767 3697 3768
subst 3706 3708 3615 3764 3769
+ 430 429
+ 161 3771
+ 452 448
+ 159 3773
= 3774 752
= 3773 1
+ 181 406
+ 185 3777
+ 404 3778
+ 401 3779
+ 399 3780
+ 398 3781
+ 166 3782
+ 171 510
+ 184 3784
+ 441 3785
+ 440 3786
+ 439 3787
+ 438 3788
+ 373 3789
= 3790 1
+ 166 3781
+ 398 3792
+ 373 3788
+ 438 3794
= 3795 465
= 3794 1
+ 166 3780
+ 399 3798
+ 373 3787
+ 439 3800
= 3801 487
= 3800 1
+ 166 3779
+ 401 3804
+ 373 3786
+ 440 3806
= 3807 530
= 3806 1
+ 166 3778
+ 404 3810
+ 373 3785
+ 441 3812
= 3813 588
= 3812 1
+ 166 3777
+ 185 3816
+ 373 3784
+ 184 3818
= 3819 663
+ 373 754
+ 171 868
= 3821 3822
spec 2436 181 2437
spec 3823 406 3824
refl 3817
law 3826
subst 3820 3816 408 3825 3827
+ 373 663
+ 184 868
= 3829 3830
spec 2436 185 2437
spec 3831 3777 3832
subst 3815 3817 3694 3828 3833
refl 3811
law 3835
subst 3814 3810 3694 3834 3836
+ 373 588
+ 441 868
= 3838 3839
spec 2436 404 2437
spec 3840 3778 3841
subst 3809 3811 3695 3837 3842
refl 3805
law 3844
subst 3808 3804 3695 3843 3845
+ 373 530
+ 440 868
= 3847 3848
spec 2436 401 2437
spec 3849 3779 3850
subst 3803 3805 3696 3846 3851
refl 3799
law 3853
subst 3802 3798 3696 3852 3854
+ 373 487
+ 439 868
= 3856 3857
spec 2436 399 2437
spec 3858 3780 3859
subst 3797 3799 3697 3855 3860
refl 3793
law 3862
subst 3796 3792 3697 3861 3863
+ 373 465
+ 438 868
= 3865 3866
spec 2436 398 2437
spec 3867 3781 3868
subst 3791 3793 3698 3864 3869
+ 159 429
+ 166 3871
+ 371 448
+ 373 3873
= 3874 868
= 3873 1
+ 159 428
+ 398 3877
+ 371 447
+ 438 3879
= 3880 465
= 3879 1
+ 159 427
+ 399 3883
+ 371 446
+ 439 3885
= 3886 487
= 3885 1
+ 159 426
+ 401 3889
+ 371 445
+ 440 3891
= 3892 530
= 3891 1
+ 159 425
+ 404 3895
+ 371 444
+ 441 3897
= 3898 588
= 3897 1
+ 159 424
+ 185 3901
+ 371 443
+ 184 3903
= 3904 663
= 3903 1
+ 159 423
+ 181 3907
+ 371 442
+ 171 3909
= 3910 754
= 3909 1
+ 159 182
+ 184 3913
+ 371 356
+ 358 3915
= 3916 667
spec 2252 182 2253
refl 3914
law 3919
subst 3917 3913 405 3918 3920
+ 371 667
+ 358 2173
= 3922 3923
spec 2266 184 2267
spec 3924 182 3925
subst 3912 3914 406 3921 3926
refl 3908
law 3928
subst 3911 3907 406 3927 3929
+ 371 754
+ 171 2173
= 3931 3932
spec 2266 181 2267
spec 3933 423 3934
subst 3906 3908 3777 3930 3935
refl 3902
law 3937
subst 3905 3901 3777 3936 3938
+ 371 663
+ 184 2173
= 3940 3941
spec 2266 185 2267
spec 3942 424 3943
subst 3900 3902 3778 3939 3944
refl 3896
law 3946
subst 3899 3895 3778 3945 3947
+ 371 588
+ 441 2173
= 3949 3950
spec 2266 404 2267
spec 3951 425 3952
subst 3894 3896 3779 3948 3953
refl 3890
law 3955
subst 3893 3889 3779 3954 3956
+ 371 530
+ 440 2173
= 3958 3959
spec 2266 401 2267
spec 3960 426 3961
subst 3888 3890 3780 3957 3962
refl 3884
law 3964
subst 3887 3883 3780 3963 3965
+ 371 487
+ 439 2173
= 3967 3968
spec 2266 399 2267
spec 3969 427 3970
subst 3882 3884 3781 3966 3971
refl 3878
law 3973
subst 3881 3877 3781 3972 3974
+ 371 465
+ 438 2173
= 3976 3977
spec 2266 398 2267
spec 3978 428 3979
subst 3876 3878 3782 3975 3980
refl 3872
law 3982
subst 3875 3871 3782 3981 3983
+ 452 1
+ 373 2173
= 3985 3986
+ 1962 1
= 3988 2432
all 3989
spec 23 166 198
spec 3990 159 3991
spec 3987 429 3992
subst 3776 3872 3783 3984 3993
subst 3776 3783 3698 3870 3994
refl 3772
law 3996
subst 3775 3771 3698 3995 3997
+ 453 1
+ 159 3985
= 3999 4000
spec 2315 430 2316
spec 4001 429 4002
subst 3693 3772 3699 3998 4003
subst 3693 3699 3615 3770 4004
refl 3689
law 4006
subst 3692 3688 3615 4005 4007
+ 454 1
+ 182 3999
= 4009 4010
spec 2467 431 2468
spec 4011 429 4012
subst 3610 3689 3616 4008 4013
subst 3610 3616 3564 3687 4014
refl 3606
law 4016
subst 3609 3605 3564 4015 4017
+ 455 1
+ 451 4009
= 4019 4020
+ 2034 1
= 4022 2533
all 4023
spec 23 403 198
spec 4024 432 4025
spec 4021 429 4026
subst 3561 3606 3565 4018 4027
subst 3561 3565 3515 3604 4028
refl 3557
law 4030
subst 3560 3556 3515 4029 4031
+ 456 1
+ 450 4019
= 4033 4034
spec 2550 433 2551
spec 4035 429 4036
subst 3512 3557 3516 4032 4037
subst 3512 3516 3475 3555 4038
refl 3508
law 4040
subst 3511 3507 3475 4039 4041
+ 457 1
+ 449 4033
= 4043 4044
+ 2084 1
= 4046 3490
all 4047
spec 23 400 198
spec 4048 434 4049
spec 4045 429 4050
subst 3473 3508 3476 4042 4051
subst 3473 3476 418 3506 4052
refl 3469
law 4054
subst 3472 3468 418 4053 4055
+ 404 4043
= 1157 4057
+ 2108 1
+ 441 8
= 4059 4060
all 4061
spec 23 397 198
spec 4062 435 4063
spec 4058 429 4064
subst 3467 3469 419 4056 4065
+ 436 317
+ 458 381
= 4068 1157
= 381 1
+ 429 0
add0 429
law 4072
+ 429 316
+ 448 380
= 4075 1136
= 380 1
* 436 0
mul0 436
law 4079
= 380 1163
refl 316
law 4082
subst 4081 180 436 2733 4083
subst 4077 4078 0 4080 4084
refl 4074
law 4086
subst 4076 316 0 4085 4087
+ 1 380
= 381 4089
= 370 1
* 429 51
* 448 51
= 4093 1
* 398 51
* 428 51
+ 4095 4096
* 438 51
* 447 51
+ 4098 4099
= 4100 1
+ 398 4096
+ 438 4099
= 4103 465
= 4099 1
* 399 51
* 427 51
+ 4106 4107
* 439 51
* 446 51
+ 4109 4110
= 4111 1
+ 399 4107
+ 439 4110
= 4114 487
= 4110 1
* 401 51
* 426 51
+ 4117 4118
* 440 51
* 445 51
+ 4120 4121
= 4122 1
+ 401 4118
+ 440 4121
= 4125 530
= 4121 1
* 425 51
+ 1873 4128
* 441 51
* 444 51
+ 4130 4131
= 4132 1
+ 404 4128
+ 441 4131
= 4135 588
= 4131 1
* 185 51
* 424 51
+ 4138 4139
* 184 51
* 443 51
+ 4141 4142
= 4143 1
+ 185 4139
+ 184 4142
= 4146 663
= 4142 1
* 181 51
* 423 51
+ 4149 4150
* 171 51
* 442 51
+ 4152 4153
= 4154 1
+ 181 4150
+ 171 4153
= 4157 754
= 4153 1
+ 4141 1917
* 358 51
* 356 51
+ 4161 4162
= 4163 1
+ 184 1917
+ 358 4162
= 4166 667
spec 53 182 198
refl 4165
law 4169
subst 4167 1917 182 4168 4170
+ 1 4162
= 4163 4172
spec 53 184 198
refl 4160
law 4175
subst 4173 4141 184 4174 4176
subst 4164 4165 423 4171 4177
* 442 1
* 358 1
+ 4180 2011
= 4179 4181
* 1049 1
* 872 1
+ 4184 56
= 4183 4185
all 4186
spec 77 184 198
spec 4187 182 4188
spec 4182 51 4189
subst 4159 4160 423 4178 4190
refl 4156
law 4192
subst 4158 4150 423 4191 4193
+ 1 4153
= 4154 4195
spec 53 181 198
refl 4151
law 4198
subst 4196 4149 181 4197 4199
subst 4155 4156 424 4194 4200
* 443 1
+ 1559 4179
= 4202 4203
* 1064 1
+ 1620 56
= 4205 4206
all 4207
spec 77 181 198
spec 4208 423 4209
spec 4204 51 4210
subst 4148 4151 424 4201 4211
refl 4145
law 4213
subst 4147 4139 424 4212 4214
+ 1 4142
= 4143 4216
spec 53 185 198
refl 4140
law 4219
subst 4217 4138 185 4218 4220
subst 4144 4145 425 4215 4221
* 444 1
* 184 1
+ 4224 4202
= 4223 4225
* 1079 1
+ 4180 56
= 4227 4228
all 4229
spec 77 185 198
spec 4230 424 4231
spec 4226 51 4232
subst 4137 4140 425 4222 4233
refl 4134
law 4235
subst 4136 4128 425 4234 4236
+ 1 4131
= 4132 4238
spec 53 404 198
refl 4129
law 4241
subst 4239 1873 404 4240 4242
subst 4133 4134 426 4237 4243
* 445 1
+ 2110 4223
= 4245 4246
* 1094 1
* 592 1
+ 4249 56
= 4248 4250
all 4251
spec 77 404 198
spec 4252 425 4253
spec 4247 51 4254
subst 4127 4129 426 4244 4255
refl 4124
law 4257
subst 4126 4118 426 4256 4258
+ 1 4121
= 4122 4260
spec 53 401 198
refl 4119
law 4263
subst 4261 4117 401 4262 4264
subst 4123 4124 427 4259 4265
* 446 1
* 440 1
+ 4268 4245
= 4267 4269
* 1109 1
* 533 1
+ 4272 56
= 4271 4273
all 4274
spec 77 401 198
spec 4275 426 4276
spec 4270 51 4277
subst 4116 4119 427 4266 4278
refl 4113
law 4280
subst 4115 4107 427 4279 4281
+ 1 4110
= 4111 4283
spec 53 399 198
refl 4108
law 4286
subst 4284 4106 399 4285 4287
subst 4112 4113 428 4282 4288
* 447 1
* 439 1
+ 4291 4267
= 4290 4292
* 1124 1
* 491 1
+ 4295 56
= 4294 4296
all 4297
spec 77 399 198
spec 4298 427 4299
spec 4293 51 4300
subst 4105 4108 428 4289 4301
refl 4102
law 4303
subst 4104 4096 428 4302 4304
+ 1 4099
= 4100 4306
spec 53 398 198
refl 4097
law 4309
subst 4307 4095 398 4308 4310
subst 4101 4102 429 4305 4311
* 448 1
* 438 1
+ 4314 4290
= 4313 4315
* 1139 1
* 469 1
+ 4318 56
= 4317 4319
all 4320
spec 77 398 198
spec 4321 428 4322
spec 4316 51 4323
subst 4094 4097 429 4312 4324
= 370 52
refl 315
law 4327
subst 4326 191 429 1856 4328
subst 4091 4092 429 4325 4329
refl 317
law 4331
subst 4090 315 429 4330 4332
subst 4070 4074 4071 4088 4333
subst 4070 4071 429 4073 4334
refl 4067
law 4336
subst 4069 317 429 4335 4337
+ 1 381
= 382 4339
= 326 1
+ 403 430
+ 400 4342
+ 164 161
+ 402 4344
+ 397 4345
+ 4343 4346
+ 451 452
+ 449 4348
+ 450 405
+ 404 4350
+ 4349 4351
= 4352 1
+ 397 434
+ 400 4354
+ 449 463
+ 404 528
= 4356 4357
spec 3494 397 3495
spec 4358 434 4359
+ 4342 4346
+ 400 4361
+ 4348 4351
+ 449 4363
= 4364 528
= 4363 1
+ 402 432
+ 397 4367
+ 403 4368
+ 450 454
+ 404 4370
+ 451 4371
= 4372 1
+ 403 4367
+ 397 4374
+ 451 4370
+ 404 4376
= 4377 463
+ 451 584
= 4379 2546
spec 2537 402 2538
spec 4380 432 4381
refl 4375
law 4383
subst 4378 4374 434 4382 4384
spec 2532 4367 2539
subst 4373 4375 4354 4385 4386
+ 430 4346
+ 403 4388
+ 452 4351
+ 451 4390
= 4391 586
= 4390 1
+ 164 2120
+ 402 4394
+ 397 4395
+ 166 4396
+ 182 2126
+ 450 4398
+ 404 4399
+ 373 4400
= 4401 1
+ 166 4395
+ 397 4403
+ 373 4399
+ 404 4405
= 4406 463
= 4405 1
+ 166 4394
+ 402 4409
+ 373 4398
+ 450 4411
= 4412 584
= 4411 1
+ 166 2120
+ 164 4415
+ 373 2126
+ 182 4417
= 4418 750
+ 373 752
+ 159 868
= 4420 4421
spec 2436 161 2437
spec 4422 159 4423
refl 4416
law 4425
subst 4419 4415 431 4424 4426
+ 373 750
= 4428 2463
spec 2436 164 2437
spec 4429 2120 4430
subst 4414 4416 432 4427 4431
refl 4410
law 4433
subst 4413 4409 432 4432 4434
spec 2431 4394 2438
subst 4408 4410 4367 4435 4436
refl 4404
law 4438
subst 4407 4403 4367 4437 4439
spec 2455 4395 2456
subst 4402 4404 4368 4440 4441
+ 159 4346
+ 166 4443
+ 371 4351
+ 373 4445
= 4446 868
= 4445 1
+ 159 4345
+ 397 4449
+ 371 4350
+ 404 4451
= 4452 463
= 4451 1
+ 159 4344
+ 402 4455
+ 371 405
+ 450 4457
= 4458 584
= 4457 1
+ 164 162
+ 182 372
= 4462 750
refl 4461
law 4464
subst 4463 162 2120 2728 4465
spec 2260 161 2268
subst 4460 4461 4394 4466 4467
refl 4456
law 4469
subst 4459 4455 4394 4468 4470
spec 2285 4344 2286
subst 4454 4456 4395 4471 4472
refl 4450
law 4474
subst 4453 4449 4395 4473 4475
spec 2303 4345 2304
subst 4448 4450 4396 4476 4477
refl 4444
law 4479
subst 4447 4443 4396 4478 4480
spec 3987 4346 3992
subst 4393 4444 4397 4481 4482
subst 4393 4397 4368 4442 4483
refl 4389
law 4485
subst 4392 4388 4368 4484 4486
+ 4348 1
+ 451 3985
= 4488 4489
spec 4024 430 4025
spec 4490 4346 4491
subst 4366 4389 4369 4487 4492
subst 4366 4369 4354 4387 4493
refl 4362
law 4495
subst 4365 4361 4354 4494 4496
+ 4349 1
+ 449 4488
= 4498 4499
spec 4048 4342 4049
spec 4500 4346 4501
subst 4353 4362 4355 4497 4502
subst 4353 4355 436 4360 4503
+ 4343 259
+ 4349 325
= 4506 4498
= 325 1
* 3191 17
* 3195 125
= 4510 1
* 1569 17
* 3190 17
+ 4512 4513
* 3194 125
+ 3209 4515
= 4516 1
+ 397 4513
+ 404 4515
= 4519 463
= 4515 1
* 1571 17
* 3189 17
+ 4522 4523
* 1721 125
* 3193 125
+ 4525 4526
= 4527 1
+ 402 4523
+ 450 4526
= 4530 584
= 4526 1
* 163 17
* 160 17
+ 4533 4534
* 158 125
+ 3220 4536
= 4537 1
+ 164 4534
+ 182 4536
= 4540 750
spec 3231 17 3232
refl 4539
law 4543
subst 4541 4534 161 4542 4544
+ 1 4536
= 4537 4546
spec 3240 17 3241
refl 4535
law 4549
subst 4547 4533 164 4548 4550
subst 4538 4539 4344 4545 4551
spec 3249 17 3256
subst 4532 4535 4344 4552 4553
refl 4529
law 4555
subst 4531 4523 4344 4554 4556
+ 1 4526
= 4527 4558
= 4525 1
* 5 233
* 17 334
= 4562 67
refl 4561
law 4564
subst 4563 233 169 3032 4565
spec 3275 17 3276
subst 4560 4561 402 4566 4567
refl 4524
law 4569
subst 4559 4522 402 4568 4570
subst 4528 4529 4345 4557 4571
spec 3285 17 3294
subst 4521 4524 4345 4572 4573
refl 4518
law 4575
subst 4520 4513 4345 4574 4576
+ 1 4515
= 4516 4578
= 3209 1
* 1 2994
= 3265 56
refl 4581
law 4583
subst 4582 2994 175 2999 4584
spec 3313 17 3314
subst 4580 4581 397 4585 4586
refl 4514
law 4588
subst 4579 4512 397 4587 4589
subst 4517 4518 4346 4577 4590
spec 3323 17 3330
subst 4511 4514 4346 4591 4592
* 3191 258
* 3195 256
= 4595 3321
refl 4594
law 4597
subst 4596 258 17 3064 4598
= 325 274
refl 259
law 4601
subst 4600 253 3191 3448 4602
subst 4508 4594 4509 4599 4603
subst 4508 4509 4346 4593 4604
refl 4505
law 4606
subst 4507 259 4346 4605 4607
+ 1 325
= 326 4609
= 273 1
* 2920 125
* 2924 165
= 4613 1
* 1587 125
* 2919 125
+ 4615 4616
* 1634 165
* 2923 165
+ 4618 4619
= 4620 1
+ 400 4616
+ 449 4619
= 4623 528
= 4619 1
* 1769 125
* 2918 125
+ 4626 4627
* 169 165
* 2922 165
+ 4629 4630
= 4631 1
+ 403 4627
+ 451 4630
= 4634 586
= 4630 1
* 165 125
+ 4637 4536
* 163 165
* 170 165
+ 4639 4640
= 4641 1
+ 166 4536
+ 373 4640
= 4644 868
spec 2958 125 2959
refl 4643
law 4647
subst 4645 4536 159 4646 4648
+ 1 4640
= 4641 4650
spec 2968 125 2969
refl 4638
law 4653
subst 4651 4637 166 4652 4654
subst 4642 4643 430 4649 4655
spec 2977 125 2985
subst 4636 4638 430 4656 4657
refl 4633
law 4659
subst 4635 4627 430 4658 4660
+ 1 4630
= 4631 4662
= 4629 1
* 5 2952
* 17 3304
= 4666 67
refl 4665
law 4668
subst 4667 2952 171 3307 4669
spec 3003 125 3004
subst 4664 4665 403 4670 4671
refl 4628
law 4673
subst 4663 4626 403 4672 4674
subst 4632 4633 4342 4661 4675
spec 3013 125 3020
subst 4625 4628 4342 4676 4677
refl 4622
law 4679
subst 4624 4616 4342 4678 4680
+ 1 4619
= 4620 4682
= 4618 1
* 1 2996
* 5 3266
= 4686 56
refl 4685
law 4688
subst 4687 2996 174 3269 4689
spec 3038 125 3039
subst 4684 4685 400 4690 4691
refl 4617
law 4693
subst 4683 4615 400 4692 4694
subst 4621 4622 4343 4681 4695
spec 3048 125 3057
subst 4614 4617 4343 4696 4697
* 2920 256
* 2924 267
= 4700 3046
refl 4699
law 4702
subst 4701 256 125 3337 4703
= 273 276
refl 257
law 4706
subst 4705 249 2920 3177 4707
subst 4611 4699 4612 4704 4708
subst 4611 4612 4343 4698 4709
refl 260
law 4711
subst 4610 257 4343 4710 4712
subst 4341 4505 4347 4608 4713
subst 4341 4347 436 4504 4714
refl 319
law 4716
subst 4340 260 436 4715 4717
subst 383 4067 3465 4338 4718
subst 383 3465 419 4066 4719
subst 383 419 384 3464 4720
subst 383 384 320 396 4721
mp 321 355 4722
intro 4723
+ 52 388
+ 370 1163
= 4725 4726
= 1 379
subst 4728 180 191 198 2730
+ 315 313
refl 4730
law 4731
subst 4727 191 180 4729 4732
mp 318 4724 4733
mp 264 311 4734
mp 254 255 4735
intro 4736
mp 244 245 4737
intro 4738
mp 232 198 4739
intro 4740
gen 4741
mp 194 198 4742
intro 4743
dne 4744
mp 216 198 4745
intro 4746
gen 4747
mp 197 198 4748
intro 4749
dne 4750
intro 4751
intro 4752
gen 4753
gen 4754
gen 4755
gen 4756
gen 4757
gen 4758
gen 4759
gen 4760
intro 4761
+ 165 1
= 4763 125
imp 4764 86
all 4765
imp 4766 86
imp 4767 86
= 126 165
imp 4769 86
all 4770
imp 4771 86
= 17 125
imp 4773 86
+ 145 144
+ 148 147
= 4775 4776
spec 111 1 198
mp 105 4778 198
+ 165 106
= 4780 163
* 125 106
+ 185 166
+ 4782 4783
+ 131 4783
= 4784 4785
= 4782 131
* 165 106
= 4788 4782
= 165 125
imp 4789 4790
* 163 106
= 4792 132
= 163 5
imp 4793 4794
all 4795
spec 140 125 198
spec 4796 17 4797
spec 4791 1 4798
* 165 6
+ 4800 1
* 125 6
+ 4802 1
= 4801 4803
= 4800 4802
imp 4804 4805
* 163 95
+ 4807 1
= 4808 8
= 4807 5
imp 4809 4810
all 4811
spec 40 4782 198
spec 4812 131 4813
spec 4806 4783 4814
mp 4786 4815 198
mp 4787 4799 4816
intro 4817
+ 184 373
+ 4800 4819
= 4820 1
* 125 4780
+ 185 4822
+ 163 6
* 165 4824
+ 184 4825
= 4826 1
* 17 4780
+ 166 4828
* 125 4824
+ 373 4830
= 4831 1
+ 17 4783
+ 145 4833
+ 4802 4819
= 1 4835
= 4835 1
+ 145 17
+ 4838 4783
+ 144 125
+ 4840 1
+ 144 126
= 4841 4842
+ 185 5
+ 4844 1
+ 185 8
= 4845 4846
all 4847
spec 23 145 198
spec 4848 17 4849
spec 4843 4783 4850
+ 1 4819
= 4835 4852
= 4802 1
+ 51 1
* 17 4855
+ 51 5
* 125 4857
= 4858 1
+ 17 145
+ 1 125
= 126 4861
spec 15 17 198
spec 4862 145 4863
* 17 51
+ 4865 67
* 125 51
+ 4867 1644
= 4868 1
+ 17 67
+ 125 1644
= 4871 126
refl 4870
law 4873
subst 4872 67 145 1650 4874
+ 1 1644
= 4868 4876
spec 53 17 198
refl 4866
law 4879
subst 4877 4865 17 4878 4880
subst 4869 4870 4860 4875 4881
* 125 4855
+ 4867 1583
= 4883 4884
* 165 8
+ 1585 1577
= 4886 4887
all 4888
spec 71 17 198
spec 4889 51 4890
spec 4885 1 4891
subst 4859 4866 4860 4882 4892
subst 4859 4860 4838 4864 4893
= 4802 1583
= 6 1
+ 1 51
spec 15 1 198
spec 14 51 4898
+ 5 51
= 1 4900
= 4900 1
+ 1 0
s 4903
+ 5 0
s 4905
= 4906 106
add0 1
law 4908
refl 4904
law 4910
subst 4907 4903 1 4909 4911
addS 1 0
law 4913
subst 4902 4904 106 4912 4914
refl 4897
law 4916
subst 4901 4897 106 4915 4917
subst 4896 4897 4855 4899 4918
refl 131
law 4920
subst 4895 106 4855 4919 4921
subst 4854 4856 4838 4894 4922
refl 4785
law 4924
subst 4853 131 4838 4923 4925
subst 4837 4839 4834 4851 4926
subst 4836 4785 4834 4927 4925
+ 17 185
+ 145 4929
+ 166 4930
+ 125 184
+ 144 4932
+ 373 4933
= 4934 1
+ 166 4929
+ 145 4936
+ 373 4932
+ 144 4938
+ 144 1
= 4939 4940
= 4938 1
+ 166 185
+ 17 4943
+ 373 184
+ 125 4945
= 4946 126
spec 2423 185 2424
refl 4944
law 4949
subst 4947 4943 4783 4948 4950
+ 373 126
+ 125 868
= 4952 4953
spec 2436 17 2437
spec 4954 185 4955
subst 4942 4944 4833 4951 4956
refl 4937
law 4958
subst 4941 4936 4833 4957 4959
+ 373 4940
+ 144 868
= 4961 4962
spec 2436 145 2437
spec 4963 4929 4964
subst 4935 4937 4834 4960 4965
= 4831 868
= 4830 1
+ 1 165
+ 51 4969
* 17 4970
+ 5 163
+ 51 4972
* 125 4973
= 4974 1
+ 145 185
+ 17 4976
+ 125 4940
= 4978 4842
+ 165 8
+ 5 4763
= 4980 4981
all 4982
spec 34 17 198
spec 4983 145 4984
spec 4979 185 4985
* 17 4969
+ 4865 4987
* 125 4972
+ 4867 4989
= 4990 1
+ 17 4987
+ 125 4989
= 4993 126
= 4989 1
+ 67 185
+ 1644 184
+ 1 184
= 4997 4998
refl 4996
law 5000
subst 4999 67 145 1650 5001
* 125 8
+ 1644 1583
= 5003 5004
spec 4889 1 4890
spec 5005 165 5006
subst 4995 4996 4976 5002 5007
refl 4992
law 5009
subst 4994 4987 4976 5008 5010
+ 1 4989
= 4990 5012
refl 4988
law 5014
subst 5013 4865 17 4878 5015
subst 4991 4992 4977 5011 5016
spec 4885 4969 4891
subst 4975 4988 4977 5017 5018
subst 4975 4977 4930 4986 5019
= 4830 1583
= 4824 1
+ 165 4855
+ 163 4857
= 5024 1
+ 51 4763
+ 163 5
+ 51 5027
= 5028 4855
spec 3132 1 3133
refl 5026
law 5031
subst 5029 4763 4969 5030 5032
+ 163 4855
+ 51 3130
= 5034 5035
spec 3145 51 3146
spec 5036 1 5037
subst 5025 5026 4970 5033 5038
= 4824 3130
refl 4780
law 5041
subst 5040 106 4855 4919 5042
subst 5022 5023 4970 5039 5043
refl 4828
law 5045
subst 5021 4780 4970 5044 5046
subst 4968 4971 4930 5020 5047
refl 4829
law 5049
subst 4967 4828 4930 5048 5050
subst 4832 4931 4834 4966 5051
subst 4832 4834 4785 4928 5052
+ 184 1577
+ 373 1583
= 5054 5055
= 1 4824
subst 5057 4780 163 198 5042
subst 5056 163 4780 5058 198
subst 4827 4829 4785 5053 5059
+ 125 166
+ 185 5061
+ 147 5062
= 1 4826
+ 147 5061
+ 185 5065
+ 1575 1
+ 184 5067
+ 1575 663
= 5068 5069
spec 670 147 671
spec 5070 5061 5071
= 4826 663
= 4825 1
* 125 4970
* 165 4973
= 5076 1
+ 147 166
+ 125 5078
+ 165 5067
+ 1575 4763
= 5080 5081
+ 163 8
+ 5 3130
= 5083 5084
all 5085
spec 34 125 198
spec 5086 147 5087
spec 5082 166 5088
* 125 4969
+ 4867 5090
* 165 51
* 165 4972
+ 5092 5093
= 5094 1
+ 125 5090
+ 165 5093
= 5097 4763
= 5093 1
+ 1583 166
+ 1585 373
= 5101 2422
refl 5100
law 5103
subst 5102 1583 147 1592 5104
* 163 8
+ 1600 2966
= 5106 5107
all 5108
spec 71 125 198
spec 5109 1 5110
spec 4888 165 5111
subst 5099 5100 5078 5105 5112
refl 5096
law 5114
subst 5098 5090 5078 5113 5115
+ 1 5093
= 5094 5117
spec 53 125 198
refl 5091
law 5120
subst 5118 4867 125 5119 5121
subst 5095 5096 5079 5116 5122
* 165 4855
+ 5092 1577
= 5124 5125
spec 5109 51 5110
spec 5126 4969 5127
subst 5077 5091 5079 5123 5128
subst 5077 5079 5065 5089 5129
= 4825 1577
refl 4822
law 5132
subst 5131 4780 4970 5044 5133
subst 5074 5075 5065 5130 5134
refl 4823
law 5136
subst 5073 4822 5065 5135 5137
subst 4827 5066 5063 5072 5138
subst 5064 4823 5063 5139 5137
+ 147 125
+ 5141 4783
+ 1575 165
+ 5143 4819
= 5144 1
+ 125 4783
+ 147 5146
+ 165 4819
+ 1575 5148
= 5149 5067
+ 165 663
+ 184 4763
= 5151 5152
spec 5086 185 5087
spec 5153 166 5154
refl 5147
law 5156
subst 5150 5146 5062 5155 5157
+ 5143 1
= 5159 5081
+ 164 5
+ 5161 1
+ 164 8
= 5162 5163
all 5164
spec 23 147 198
spec 5165 125 5166
spec 5160 4783 5167
subst 5145 5147 5063 5158 5168
= 4820 4852
= 4800 1
* 165 4857
= 5172 1
+ 125 147
= 4763 4969
spec 15 125 198
spec 5175 147 5176
+ 5092 1585
= 5178 1
+ 125 1583
+ 165 1585
= 5181 4763
refl 5180
law 5183
subst 5182 1583 147 1592 5184
+ 1 1585
= 5178 5186
refl 4884
law 5188
subst 5187 4867 125 5119 5189
subst 5179 5180 5174 5185 5190
spec 5126 1 5127
subst 5173 4884 5174 5191 5192
subst 5173 5174 5141 5177 5193
= 4800 1577
refl 4782
law 5196
subst 5195 106 4855 4919 5197
subst 5171 4883 5141 5194 5198
refl 4784
law 5200
subst 5170 4782 5141 5199 5201
subst 4821 5142 5063 5169 5202
subst 4821 5063 4823 5140 5203
subst 4821 4823 4785 5060 5204
mp 4786 4818 5205
intro 5206
= 3130 160
= 1 6
= 1 17
refl 5
law 5211
subst 5210 5 106 198 5212
refl 106
law 5214
subst 5209 106 5 5213 5215
subst 5208 5 106 5216 198
mp 4781 5207 5217
mp 142 198 5218
intro 5219
gen 5220
mp 109 4779 5221
intro 5222
dne 5223
intro 5224
= 125 165
= 165 1
= 165 4763
= 1 5
refl 1
law 5230
subst 5229 1 0 198 5231
= 1 267
refl 256
law 5234
subst 5233 256 125 3337 5235
subst 5228 0 1 5232 5236
subst 5227 126 165 198 5237
mp 5226 198 5238
intro 5239
mp 105 5225 5240
mp 37 198 5241
intro 5242
gen 5243
mp 4771 198 5244
intro 5245
dne 5246
intro 5247
+ 144 185
= 5249 1
+ 185 144
= 5251 1
+ 1774 1575
= 1 5253
+ 1774 1
+ 1 1774
= 5255 5256
spec 15 148 198
spec 5257 147 5258
refl 4776
law 5260
subst 5254 4776 149 5259 5261
subst 5252 149 4776 5262 198
= 1 5251
+ 185 1
+ 1 185
= 5265 5266
spec 15 144 198
spec 5267 145 5268
refl 146
law 5270
subst 5264 146 4775 5269 5271
subst 5250 146 4776 5263 5272
mp 4777 5248 5273
intro 5274
= 1 125
refl 17
law 5277
subst 5276 17 125 198 5278
mp 142 198 5279
intro 5280
mp 4774 5275 5281
intro 5282
= 3130 5
imp 5284 86
all 5285
imp 5286 86
imp 5287 86
= 8 163
imp 5289 86
all 5290
imp 5291 86
imp 5288 5292
spec 119 125 198
spec 5293 17 5294
mp 4768 5295 198
mp 4772 5283 5296
mp 151 198 5297
intro 5298
+ 163 106
= 5300 165
+ 184 164
+ 131 5302
+ 4782 5302
= 5303 5304
= 131 4782
= 4782 4788
imp 5307 5226
= 4788 132
= 165 5
imp 5309 5310
all 5311
spec 140 17 198
spec 5312 125 5313
spec 5308 1 5314
= 4803 4801
= 4802 4800
imp 5316 5317
* 165 95
+ 5319 1
= 5320 8
= 5319 5
imp 5321 5322
all 5323
spec 40 131 198
spec 5324 4782 5325
spec 5318 5302 5326
mp 5305 5327 198
mp 5306 5315 5328
subst 5276 17 125 5329 5278
intro 5330
+ 358 182
+ 4802 5332
= 5333 1
* 17 5300
+ 184 5335
+ 160 6
* 125 5337
+ 358 5338
= 5339 1
* 125 5300
+ 164 5341
* 165 5337
+ 182 5343
= 5344 1
+ 164 4932
+ 147 5346
+ 4800 5332
= 1 5348
= 5348 1
+ 164 184
+ 5141 5351
+ 182 358
+ 5143 5353
= 5354 1
+ 125 5351
+ 147 5356
+ 165 5353
+ 1575 5358
= 5359 5067
+ 165 750
+ 182 4763
= 5361 5362
spec 5086 164 5087
spec 5363 184 5364
refl 5357
law 5366
subst 5360 5356 5346 5365 5367
spec 5160 5351 5167
subst 5355 5357 5347 5368 5369
+ 5141 5302
+ 5143 5332
= 5372 5159
spec 1445 164 1446
refl 5371
law 5375
subst 5373 5302 5351 5374 5376
+ 1 5332
= 5348 5378
refl 5304
law 5380
subst 5379 4782 5141 5199 5381
subst 5350 5371 5352 5377 5382
subst 5350 5352 5347 5370 5383
subst 5349 5304 5347 5384 5381
+ 147 4932
+ 164 5386
+ 182 5067
+ 1575 750
= 5388 5389
spec 2368 147 2369
spec 5390 4932 5391
= 5344 750
= 5343 1
+ 51 3131
* 125 5395
+ 5 160
+ 51 5397
* 165 5398
= 5399 1
+ 147 184
+ 125 5401
spec 5082 184 5088
* 125 3131
+ 4867 5404
* 165 5397
+ 5092 5406
= 5407 1
+ 125 5404
+ 165 5406
= 5410 4763
= 5406 1
+ 1583 184
+ 1585 358
= 5414 1444
refl 5413
law 5416
subst 5415 1583 147 1592 5417
spec 4888 163 5111
subst 5412 5413 5401 5418 5419
refl 5409
law 5421
subst 5411 5404 5401 5420 5422
+ 1 5406
= 5407 5424
refl 5405
law 5426
subst 5425 4867 125 5119 5427
subst 5408 5409 5402 5423 5428
spec 5126 3131 5127
subst 5400 5405 5402 5429 5430
subst 5400 5402 5386 5403 5431
= 5343 1577
= 5337 1
+ 160 4857
= 5435 1
+ 51 2978
= 5437 4855
spec 3404 1 3405
refl 5035
law 5440
subst 5438 3130 3131 5439 5441
+ 160 4855
+ 51 3142
= 5443 5444
spec 3416 51 3417
spec 5445 1 5446
subst 5436 5035 5395 5442 5447
= 5337 3142
refl 5300
law 5450
subst 5449 106 4855 4919 5451
subst 5434 5034 5395 5448 5452
refl 5341
law 5454
subst 5433 5300 5395 5453 5455
subst 5394 5396 5386 5432 5456
refl 5342
law 5458
subst 5393 5341 5386 5457 5459
subst 5345 5387 5347 5392 5460
subst 5345 5347 5304 5385 5461
+ 358 1583
+ 182 1577
= 5463 5464
= 1 5337
subst 5466 5300 165 198 5451
subst 5465 165 5300 5467 198
subst 5340 5342 5304 5462 5468
+ 17 5351
+ 145 5470
= 1 5339
+ 17 164
+ 145 5473
+ 184 5474
+ 125 182
+ 144 5476
+ 358 5477
= 5478 1
+ 184 5473
+ 145 5480
+ 358 5476
+ 144 5482
= 5483 4940
= 5482 1
+ 17 5302
+ 125 5332
= 5487 126
refl 5486
law 5489
subst 5488 5302 5351 5374 5490
+ 358 126
+ 125 667
= 5492 5493
spec 877 17 878
spec 5494 164 5495
subst 5485 5486 5470 5491 5496
refl 5481
law 5498
subst 5484 5480 5470 5497 5499
+ 358 4940
+ 144 667
= 5501 5502
spec 877 145 878
spec 5503 5473 5504
subst 5479 5481 5471 5500 5505
= 5339 667
= 5338 1
* 17 5395
* 125 5398
= 5510 1
+ 145 164
+ 17 5512
spec 4979 164 4985
* 17 3131
+ 4865 5515
* 125 5397
+ 4867 5517
= 5518 1
+ 17 5515
+ 125 5517
= 5521 126
= 5517 1
+ 67 164
+ 1644 182
+ 1 182
= 5525 5526
refl 5524
law 5528
subst 5527 67 145 1650 5529
spec 5005 163 5006
subst 5523 5524 5512 5530 5531
refl 5520
law 5533
subst 5522 5515 5512 5532 5534
+ 1 5517
= 5518 5536
refl 5516
law 5538
subst 5537 4865 17 4878 5539
subst 5519 5520 5513 5535 5540
spec 4885 3131 4891
subst 5511 5516 5513 5541 5542
subst 5511 5513 5474 5514 5543
= 5338 1583
refl 5335
law 5546
subst 5545 5300 5395 5453 5547
subst 5508 5509 5474 5544 5548
refl 5336
law 5550
subst 5507 5335 5474 5549 5551
subst 5340 5475 5471 5506 5552
subst 5472 5336 5471 5553 5551
+ 4838 5351
spec 4843 5351 4850
+ 4838 5302
+ 4840 5332
= 5558 4841
refl 5557
law 5560
subst 5559 5302 5351 5374 5561
= 5333 5378
refl 5303
law 5564
subst 5563 131 4838 4923 5565
subst 5334 5557 5555 5562 5566
subst 5334 5555 5471 5556 5567
subst 5334 5471 5336 5554 5568
subst 5334 5336 5304 5469 5569
mp 5305 5331 5570
intro 5571
= 3142 163
subst 5573 5 106 5216 198
mp 5301 5572 5574
mp 142 198 5575
intro 5576
gen 5577
mp 109 4779 5578
intro 5579
dne 5580
intro 5581
= 163 1
= 163 3130
= 1 283
add0 165
law 5586
refl 267
law 5588
subst 5585 267 165 5587 5589
subst 5584 0 1 5232 5590
subst 5583 4763 125 198 5591
mp 4790 198 5592
intro 5593
mp 105 5582 5594
mp 37 198 5595
intro 5596
gen 5597
mp 4766 198 5598
intro 5599
dne 5600
mp 151 198 5601
intro 5602
mp 4768 5299 5603
intro 5604
dne 5605
intro 5606
intro 5607
gen 5608
gen 5609
gen 5610
gen 5611
mp 157 4762 5612
intro 5613
imp 130 86
= 132 131
= 25 125
imp 5617 86
all 5618
imp 5619 86
imp 5306 4773
imp 4772 5621
= 4763 17
imp 5623 86
all 5624
imp 5625 86
= 4782 132
= 125 5
imp 5627 5628
imp 5626 5629
all 5630
spec 137 5 198
spec 5631 17 5632
spec 5622 1 5633
= 4763 5
imp 5635 86
all 5636
imp 5637 86
imp 5638 86
= 8 165
imp 5640 86
all 5641
imp 5642 86
imp 5639 5643
spec 119 17 198
spec 5644 5 5645
mp 5615 5646 198
mp 5620 5634 5647
= 1 4802
subst 5649 131 132 198 4921
mp 5616 5648 5650
subst 5210 5 17 5651 5212
mp 37 198 5652
intro 5653
imp 4787 142
imp 4767 5655
= 3130 17
imp 5657 86
all 5658
imp 5659 86
imp 5660 5311
all 5661
spec 137 17 198
spec 5662 5 5663
spec 5656 1 5664
mp 130 5665 198
mp 133 5666 198
mp 37 198 5667
intro 5668
mp 5615 5654 5669
intro 5670
dne 5671
intro 5672
gen 5673
gen 5674
gen 5675
mp 141 5614 5676
intro 5677
* 1 6
= 5679 0
subst 5227 126 17 198 5237
intro 5681
+ 61 1
= 5683 0
+ 148 1
= 5685 0
imp 5686 104
spec 123 61 198
spec 5687 1 5688
+ 148 5
= 5690 1
* 5 95
= 1 5692
mulS 1 5
law 5694
refl 5679
law 5696
subst 5693 5679 5683 5695 5697
subst 5691 5679 0 198 5698
mp 5684 5689 5699
mp 104 5682 5700
intro 5701
+ 4802 5679
+ 4802 0
= 5703 5704
+ 1 5692
= 5706 4903
= 5692 0
imp 5707 5708
s 125
* 17 5710
+ 1 5711
= 5712 13
= 5711 5
imp 5713 5714
all 5715
spec 46 5679 198
spec 5716 0 5717
spec 5709 4802 5718
+ 5319 5692
= 5720 1
* 126 6
+ 165 5
* 5723 95
= 5724 1
* 17 6
* 125 95
= 5727 1
+ 5319 0
= 1 5729
add0 4802
law 5731
refl 5704
law 5733
subst 5730 5704 4802 5732 5734
= 1 5319
refl 4802
law 5737
subst 5736 4802 5726 198 5738
subst 5728 4802 5704 5735 5739
* 1 95
= 5724 5741
refl 5722
law 5743
subst 5742 126 17 198 5744
subst 5725 5726 5704 5740 5745
+ 61 4840
+ 1 5747
= 1 5724
* 4861 4857
+ 5 165
+ 51 17
* 5751 5752
= 5753 1
+ 1 61
+ 5755 4840
+ 5 148
+ 5757 1
+ 5 5685
= 5758 5759
spec 23 1 198
spec 22 61 5761
spec 5760 4840 5762
* 1 4857
+ 5764 4858
* 5 5752
* 165 5752
+ 5766 5767
= 5768 1
+ 5755 4858
+ 5757 5767
= 5771 5758
= 5767 1
+ 125 144
spec 5175 144 5176
+ 5092 1733
= 5776 1
+ 165 1733
= 5778 4763
refl 4871
law 5780
subst 5779 1644 144 1736 5781
+ 1 1733
= 5776 5783
refl 4868
law 5785
subst 5784 4867 125 5119 5786
subst 5777 4871 5774 5782 5787
spec 5126 5 5127
subst 5773 4868 5774 5788 5789
subst 5773 5774 4840 5775 5790
refl 5770
law 5792
subst 5772 4858 4840 5791 5793
+ 1 5767
= 5768 5795
= 5766 1
+ 52 61
* 5 51
+ 5799 148
+ 1 148
= 5800 5801
spec 53 1 198
refl 5798
law 5804
subst 5802 52 1 5803 5805
* 5 4855
+ 5799 56
= 5807 5808
spec 71 1 198
spec 70 51 5810
spec 5809 5 5811
subst 5797 5798 5755 5806 5812
refl 5765
law 5814
subst 5796 5764 5755 5813 5815
subst 5769 5770 5756 5794 5816
* 5751 1
+ 56 1577
= 5818 5819
spec 77 1 198
spec 76 125 5821
spec 5820 4857 5822
subst 5754 5765 5756 5817 5823
subst 5754 5756 5748 5763 5824
* 4861 6
* 5751 95
= 5827 5818
= 95 1
= 25 42
spec 15 5 198
spec 5830 51 5831
+ 17 51
= 1 5833
= 5833 1
s 258
= 5836 106
add0 5
law 5838
refl 4906
law 5840
subst 5837 4905 5 5839 5841
addS 5 0
law 5843
subst 5835 4906 6 5842 5844
refl 4900
law 5846
subst 5834 4900 6 5845 5847
subst 5829 4900 4857 5832 5848
refl 5826
law 5850
subst 5828 6 4857 5849 5851
spec 5175 1 5176
subst 5742 126 4861 5853 5744
subst 5725 5826 5750 5852 5854
subst 5725 5750 5748 5825 5855
subst 5749 5722 5748 5856 5744
+ 4840 5755
+ 185 165
+ 5859 5757
= 5860 1
+ 61 125
+ 1 5862
+ 144 5863
+ 148 165
+ 5 5865
+ 185 5866
= 5867 1
+ 144 5862
+ 1 5869
+ 185 5865
+ 5 5871
= 5872 8
+ 185 5685
+ 148 5265
= 5874 5875
+ 184 8
+ 5 663
= 5877 5878
all 5879
spec 34 144 198
spec 5880 61 5881
spec 5876 125 5882
refl 5870
law 5884
subst 5873 5869 5747 5883 5885
+ 5 5265
= 4846 5887
spec 5880 1 5881
spec 5888 5862 5889
subst 5868 5870 5748 5886 5890
+ 125 5755
+ 144 5892
+ 165 5757
+ 185 5894
= 5895 5265
= 5894 1
+ 125 61
+ 1 5898
+ 165 148
+ 5 5900
= 5901 8
spec 5175 61 5176
refl 5899
law 5904
subst 5902 5898 5862 5903 5905
spec 5086 1 5087
spec 4982 61 5907
subst 5897 5899 5863 5906 5908
refl 5893
law 5910
subst 5896 5892 5863 5909 5911
+ 5859 1
+ 185 4763
= 5913 5914
+ 184 5
+ 5916 1
= 5917 5877
all 5918
spec 23 144 198
spec 5919 125 5920
spec 5915 5755 5921
subst 5861 5893 5864 5912 5922
subst 5861 5864 5748 5891 5923
+ 4840 5679
+ 5859 5692
= 5926 5913
= 5692 1
= 5692 56
subst 5929 6 4857 5849 5697
subst 5928 5764 5755 5813 5930
refl 5925
law 5932
subst 5927 5679 5755 5931 5933
= 5720 5706
= 5319 1
= 5319 1577
subst 5937 6 4857 5849 5738
subst 5936 4858 4840 5791 5938
refl 5703
law 5940
subst 5935 4802 4840 5939 5941
subst 5721 5925 5858 5934 5942
subst 5721 5858 5748 5924 5943
subst 5721 5748 5722 5857 5944
subst 5721 5722 5704 5746 5945
mp 5705 5719 5946
mp 5680 5702 5947
mp 142 198 5948
intro 5949
gen 5950
mp 129 198 5951
intro 5952
dne 5953
intro 5954
intro 5955
gen 5956
gen 5957
gen 5958
mp 138 5678 5959
intro 5960
+ 5 106
= 5962 0
= 106 0
imp 5963 5964
imp 122 5965
all 5966
= 4903 0
= 0 0
imp 5968 5969
ind 122
refl 0
law 5972
intro 5973
mp 5970 5971 5974
= 9 0
nz 8
law 5977
s 18
= 5979 1
+ 17 6
= 1 5981
addS 5 1
law 5983
refl 5962
law 5985
subst 5982 5962 9 5984 5986
subst 5980 5962 0 198 5987
mp 5976 5978 5988
intro 5989
dne 5990
intro 5991
intro 5992
gen 5993
mp 5967 5975 5994
gen 5995
mp 124 5961 5996
intro 5997
= 96 5
imp 5999 86
all 6000
imp 6001 86
imp 6002 86
= 8 95
imp 6004 86
all 6005
imp 6006 86
imp 6003 6007
all 6008
imp 119 6009
all 6010
imp 89 86
imp 121 86
all 6013
imp 6014 86
imp 6012 6015
all 6016
ind 119
spec 89 1 198
mp 89 198 6019
intro 6020
dne 6021
intro 6022
gen 6023
mp 6017 6018 6024
= 25 5710
imp 6026 86
all 6027
imp 6028 86
s 165
= 8 6030
imp 6031 86
all 6032
imp 6033 86
= 8 125
imp 6035 86
all 6036
imp 6037 86
spec 102 1 198
spec 101 17 6039
= 126 5
imp 6041 86
all 6042
imp 6043 86
imp 6044 86
spec 5644 1 198
+ 5710 1
= 6047 17
imp 6048 86
all 6049
imp 6050 86
+ 6030 1
= 6052 5
imp 6053 86
all 6054
imp 6055 86
= 6052 6
imp 6057 86
all 6058
imp 6059 86
imp 5638 6060
spec 102 17 198
spec 6061 1 6062
mp 6044 6063 198
subst 6056 106 5 5213 6064
mp 6051 198 6065
intro 6066
mp 6045 6046 6067
mp 6038 6040 6068
subst 6034 106 5 5213 6069
mp 6029 198 6070
intro 6071
gen 6072
mp 109 4779 6073
intro 6074
dne 6075
mp 6007 198 6076
intro 6077
= 8 5710
imp 6079 86
all 6080
imp 6081 86
spec 89 6 198
subst 6082 0 1 5232 6083
mp 6007 198 6084
intro 6085
mp 105 6078 6086
intro 6087
dne 6088
intro 6089
gen 6090
intro 6091
gen 6092
mp 6011 6025 6093
mp 120 5998 6094
intro 6095
imp 5964 86
= 6 106
imp 6098 86
all 6099
imp 6100 86
imp 6097 6101
imp 111 6102
all 6103
imp 5969 86
= 0 106
imp 6106 86
all 6107
imp 6108 86
imp 6105 6109
ind 111
mp 5969 198 5973
intro 6112
dne 6113
intro 6114
mp 6110 6111 6115
= 106 106
spec 6099 1 198
mp 6117 6118 5215
intro 6119
intro 6120
intro 6121
gen 6122
mp 6104 6116 6123
mp 112 6096 6124
intro 6125
= 6047 95
imp 6127 86
all 6128
imp 6129 86
spec 6128 1 198
+ 5710 5
= 6132 106
+ 125 5
= 1 6134
refl 25
law 6136
subst 6135 25 5 198 6137
subst 5210 5 25 6138 5212
= 6132 1
+ 51 42
s 25
s 6134
= 1 6143
= 6143 1
+ 42 51
+ 5 125
+ 6147 51
= 6148 1
+ 1 5752
+ 5 4855
+ 51 8
= 6151 6152
spec 34 1 198
spec 33 51 6154
spec 6153 17 6155
+ 1 5833
+ 125 51
+ 5 6158
= 6159 8
spec 4862 51 4863
refl 6157
law 6162
subst 6160 5833 5752 6161 6163
+ 6147 1
+ 5 126
= 6165 6166
spec 22 17 5761
spec 6167 51 6168
subst 6149 6157 6150 6164 6169
subst 6149 6150 6141 6156 6170
s 42
= 1 6148
+ 42 0
s 6174
+ 6147 0
s 6176
= 6177 106
add0 42
law 6179
refl 6175
law 6181
subst 6178 6174 42 6180 6182
addS 42 0
law 6184
subst 6149 6175 6172 6183 6185
refl 6146
law 6187
subst 6173 6146 6172 6186 6188
= 6143 106
spec 4862 1 4863
refl 6142
law 6192
subst 6190 25 42 6191 6193
subst 6145 6172 6146 6189 6194
subst 6145 6146 6141 6171 6195
subst 6144 6142 6141 6196 6193
+ 5752 1
+ 51 125
+ 6199 5
= 6200 1
+ 51 25
+ 51 6134
= 6203 4855
refl 6202
law 6205
subst 6204 25 42 6191 6206
+ 6199 1
+ 51 126
= 6208 6209
+ 4857 1
= 6211 6152
all 6212
spec 23 51 198
spec 6213 17 6214
spec 6210 1 6215
subst 6201 6202 6141 6207 6216
= 6132 13
= 5710 1
= 1 6158
= 6158 1
s 256
= 6222 106
refl 5836
law 6224
subst 6223 258 17 3064 6225
addS 17 0
law 6227
subst 6221 5836 95 6226 6228
refl 5833
law 6230
subst 6220 5833 95 6229 6231
subst 6219 5833 5752 6161 6232
refl 96
law 6234
subst 6218 95 5752 6233 6235
subst 6140 6198 6141 6217 6236
subst 6140 6141 6142 6197 6237
subst 6133 25 5 6139 6238
mp 97 6131 6239
intro 6240
mp 6130 198 6241
intro 6242
gen 6243
mp 93 198 6244
intro 6245
dne 6246
intro 6247
gen 6248
gen 6249
mp 103 6126 6250
intro 6251
spec 87 1 198
spec 3 1 198
mp 3 6253 6254
intro 6255
gen 6256
mp 90 6252 6257
intro 6258
* 66 106
* 17 132
= 6260 6261
imp 81 6262
all 6263
* 56 0
* 5 1163
= 6265 6266
ind 81
* 66 0
= 6269 1
= 0 1
* 5 0
* 17 0
= 6273 67
= 1 6272
mul0 1
law 6276
refl 1163
law 6278
subst 6275 1163 0 6277 6279
refl 6272
law 6281
subst 6274 0 1163 6280 6282
= 1 6273
mul0 5
law 6285
subst 6284 6272 0 6286 6282
subst 6271 6272 6266 6283 6287
mul0 56
law 6289
subst 6270 0 6266 6288 6290
mp 6267 6268 6291
* 1781 6
= 6293 1
+ 79 66
* 1781 5
+ 6296 1781
= 6297 1
+ 80 66
* 125 66
+ 6300 1781
= 6301 1
+ 56 5
* 17 6303
+ 66 17
* 125 6305
= 6306 1583
= 1 5726
mulS 5 1
law 6309
refl 132
law 6311
subst 6308 132 6303 6310 6312
refl 6304
law 6314
subst 6307 6303 132 6313 6315
= 1 6306
+ 66 1
* 125 6318
+ 6300 1583
= 6319 6320
spec 4889 56 4890
spec 6321 5 6322
subst 6317 6304 6299 6323 6315
subst 6302 6304 6261 6316 6324
+ 1 1781
= 6297 6326
refl 6295
law 6328
subst 6327 79 80 198 6329
subst 6298 6299 6261 6325 6330
mulS 66 1
law 6332
subst 6294 6295 6261 6331 6333
intro 6334
gen 6335
mp 6264 6292 6336
gen 6337
gen 6338
mp 84 6259 6339
intro 6340
+ 125 17
* 6342 5
= 6343 1
* 1 18
* 5 6342
= 6346 1
+ 145 61
+ 144 148
= 6349 1
+ 67 61
+ 1644 148
+ 1644 1
= 6352 6353
spec 63 1 198
spec 62 5 6355
refl 6351
law 6357
subst 6354 61 56 6356 6358
= 6349 5801
spec 62 17 6355
refl 6348
law 6362
subst 6360 145 67 6361 6363
subst 6350 6351 74 6359 6364
* 5 126
+ 144 56
= 6366 6367
spec 70 17 5810
spec 6368 5 6369
subst 6347 6348 74 6365 6370
* 6342 1
* 1 6342
= 6372 6373
spec 63 18 198
spec 6374 1 6375
subst 6344 6345 74 6371 6376
gen 6377
gen 6378
gen 6379
mp 78 6341 6380
intro 6381
* 17 5962
+ 66 131
= 6383 6384
imp 69 6385
all 6386
* 5 4903
+ 56 6272
= 6388 6389
ind 69
* 17 4905
= 6392 1
= 66 1
+ 56 0
+ 66 0
= 6396 6318
refl 6395
law 6398
subst 6397 0 6272 6287 6399
= 1 6396
add0 56
law 6402
subst 6401 6395 56 6403 6399
subst 6394 6395 6389 6400 6404
= 6392 67
refl 6388
law 6407
subst 6406 4903 1 4909 6408
subst 6393 56 6389 6405 6409
mp 6390 6391 6410
* 125 5981
= 6412 1
* 17 9
* 125 5979
= 6415 1
+ 65 17
* 125 18
+ 6418 125
= 6419 1
+ 68 17
+ 1781 1644
+ 6422 125
= 6423 1
+ 67 17
+ 66 6425
+ 1644 125
+ 1781 6427
+ 1781 1
= 6428 6429
mulS 17 1
law 6431
subst 5649 131 6425 6432 4921
refl 6426
law 6434
subst 6430 6425 131 6433 6435
+ 6422 1
+ 1781 6353
= 6437 6438
+ 4637 5
+ 6440 1
+ 4637 8
= 6441 6442
all 6443
spec 23 66 198
spec 6444 67 6445
spec 6439 17 6446
subst 6424 6426 6384 6436 6447
= 6419 4861
refl 6417
law 6450
subst 6449 65 68 198 6451
subst 6420 6421 6384 6448 6452
mulS 17 8
law 6454
subst 6416 6417 6384 6453 6455
= 6412 1583
refl 6383
law 6458
subst 6457 5962 9 5984 6459
subst 6413 6414 6384 6456 6460
intro 6461
gen 6462
mp 6387 6411 6463
gen 6464
gen 6465
mp 72 6382 6466
intro 6467
* 106 5
= 132 6469
imp 62 6470
all 6471
= 1163 48
ind 62
= 6272 1
* 0 5
= 1 6476
spec 49 1 198
refl 48
law 6479
subst 6477 48 0 6478 6480
subst 6475 0 48 6481 6277
mp 6473 6474 6482
= 5726 1
= 6305 1
+ 61 5
* 6 17
= 1 6487
spec 59 1 198
spec 58 5 6489
refl 6469
law 6491
subst 6488 6469 6486 6490 6492
= 6305 42
refl 6303
law 6495
subst 6494 56 61 198 6496
subst 6485 6486 6469 6493 6497
subst 6484 6303 6469 6498 6310
intro 6499
gen 6500
mp 6472 6483 6501
gen 6502
mp 64 6468 6503
intro 6504
* 6 106
+ 132 106
= 6506 6507
imp 58 6508
all 6509
* 106 0
+ 1163 0
= 6511 6512
ind 58
* 6 0
= 6515 1
+ 6272 0
= 1 6517
add0 1163
law 6519
refl 6512
law 6521
subst 6518 6512 1163 6520 6522
subst 6271 1163 6512 6523 6280
mul0 106
law 6525
subst 6516 0 6512 6524 6526
mp 6513 6514 6527
* 95 6
= 6529 1
+ 55 6
* 95 5
+ 6532 95
= 6533 1
+ 57 6
+ 66 5
+ 6536 95
= 6537 1
+ 57 5
s 6539
+ 6536 17
s 6541
= 6542 1
+ 6303 1
s 6544
+ 6305 5
s 6546
= 6547 1
+ 6303 106
+ 6305 6
+ 1 6
= 6550 6551
refl 6549
law 6553
subst 6552 6303 132 6313 6554
= 1 6550
addS 6303 1
law 6557
subst 6556 6549 6545 6558 6554
subst 6548 6549 6507 6555 6559
= 6542 106
+ 6536 1
+ 6318 5
= 6562 6563
+ 1781 5
+ 6565 1
+ 6429 5
= 6566 6567
all 6568
spec 29 56 198
spec 6569 1 6570
spec 6564 5 6571
refl 6540
law 6573
subst 6561 6539 6544 6572 6574
subst 6543 6545 6507 6560 6575
addS 57 5
law 6577
subst 6538 6540 6507 6576 6578
+ 1 95
= 6533 6580
refl 6531
law 6582
subst 6581 55 57 198 6583
subst 6534 6535 6507 6579 6584
mulS 6 1
law 6586
subst 6530 6531 6507 6585 6587
intro 6588
gen 6589
mp 6510 6528 6590
gen 6591
mp 60 6505 6592
intro 6593
= 5799 1
+ 1163 1
+ 6272 5
= 6597 1
= 6597 13
refl 6596
law 6600
subst 6599 1163 0 6277 6601
subst 6598 2 1 6254 6602
mulS 1 0
law 6604
subst 6595 6596 1 6603 6605
gen 6606
mp 54 6594 6607
intro 6608
* 0 106
= 6610 0
imp 49 6611
all 6612
* 0 0
= 6614 0
ind 49
mul0 0
law 6617
mp 6615 6616 6618
* 0 6
= 6620 1
+ 48 0
+ 6476 0
= 6623 1
add0 48
law 6625
subst 6624 48 0 198 6626
mulS 0 1
law 6628
subst 6621 6622 0 6627 6629
intro 6630
gen 6631
mp 6613 6619 6632
mp 50 6609 6633
intro 6634
= 126 25
imp 6636 142
= 4763 8
imp 6638 5310
all 6639
spec 40 17 198
spec 6640 5 6641
spec 6637 1 6642
= 6134 1
= 6147 1
spec 14 5 4898
subst 6645 13 8 6646 198
subst 6644 42 8 6647 6191
mp 36 6643 6648
intro 6649
gen 6650
gen 6651
gen 6652
mp 47 6635 6653
intro 6654
+ 17 106
= 6656 5962
imp 6657 37
imp 38 6658
all 6659
= 4905 4903
imp 6661 151
ind 38
= 17 1
= 258 1
subst 6665 4903 1 4909 198
= 1 258
refl 4905
law 6668
subst 6667 4905 5 5839 6669
subst 6664 4905 1 6666 6670
intro 6671
mp 6662 6663 6672
= 6142 9
inj 25 8
law 6675
+ 125 6
= 6677 1
subst 6678 5962 9 5984 198
= 1 6677
addS 17 1
law 6681
refl 6656
law 6683
subst 6680 6656 6142 6682 6684
subst 6145 6656 9 6679 6685
mp 6674 6676 6686
mp 36 198 6687
intro 6688
intro 6689
gen 6690
mp 6660 6673 6691
gen 6692
gen 6693
mp 41 6655 6694
intro 6695
+ 125 18
= 6697 1
+ 6342 5
= 6699 1
+ 5 17
+ 6701 1
+ 17 125
+ 6703 1
+ 17 126
= 6704 6705
+ 6134 1
+ 125 8
= 6707 6708
all 6709
spec 23 5 198
spec 6710 17 6711
spec 6706 1 6712
= 6699 13
spec 4862 5 4863
refl 19
law 6716
subst 6714 18 6701 6715 6717
subst 6700 6702 31 6713 6718
= 1 6699
+ 6342 1
+ 125 25
= 6721 6722
+ 5723 1
= 6724 4980
all 6725
spec 23 17 198
spec 6726 5 6727
spec 6723 1 6728
subst 6720 19 20 6729 6717
subst 6698 19 31 6719 6730
gen 6731
gen 6732
gen 6733
mp 35 6696 6734
intro 6735
+ 17 13
+ 6134 17
= 1 6738
spec 6726 1 6727
spec 6709 5 6740
refl 26
law 6742
subst 6739 26 6737 6741 6743
= 6697 126
spec 5830 1 5831
refl 20
law 6747
subst 6745 8 13 6746 6748
subst 6698 6737 26 6744 6749
subst 6700 20 26 6750 6729
gen 6751
gen 6752
gen 6753
mp 30 6736 6754
intro 6755
+ 18 106
+ 17 5962
= 6757 6758
imp 21 6759
all 6760
+ 8 0
+ 5 4903
= 6762 6763
ind 21
+ 18 0
= 6766 1
= 18 25
= 1 4905
refl 4903
law 6770
subst 6769 4903 1 4909 6771
refl 8
law 6773
subst 6768 1 4903 6772 6774
add0 8
law 6776
subst 6767 8 6763 6775 6777
mp 6764 6765 6778
+ 6342 6
= 6780 1
s 19
s 6699
= 6783 1
s 20
s 6697
= 6786 1
+ 17 9
+ 125 5979
= 6789 126
refl 6788
law 6791
subst 6790 9 5962 5987 6792
= 1 6789
addS 17 8
law 6795
subst 6794 6788 6785 6796 6792
subst 6787 6788 6758 6793 6797
= 6783 106
refl 6782
law 6800
subst 6799 19 20 198 6801
subst 6784 6785 6758 6798 6802
addS 18 1
law 6804
subst 6781 6782 6758 6803 6805
intro 6806
gen 6807
mp 6761 6779 6808
gen 6809
gen 6810
mp 24 6756 6811
intro 6812
+ 106 5
= 5962 6814
imp 14 6815
all 6816
= 4903 2
ind 14
= 4905 1
+ 0 5
= 1 6821
refl 2
law 6823
subst 6822 2 1 6254 6824
subst 6820 1 2 6825 4909
mp 6818 6819 6826
= 5981 1
s 13
+ 6 17
= 1 6830
spec 11 1 198
spec 10 5 6832
refl 6814
law 6834
subst 6831 6814 6829 6833 6835
= 5979 106
refl 9
law 6838
subst 6837 8 13 198 6839
subst 5980 6829 6814 6836 6840
subst 6828 9 6814 6841 5984
intro 6842
gen 6843
mp 6817 6827 6844
gen 6845
mp 16 6813 6846
intro 6847
+ 6 106
s 5962
= 6849 6850
imp 10 6851
all 6852
+ 106 0
= 6854 4904
ind 10
+ 6 0
= 6857 1
subst 6098 1 4903 6772 5215
add0 106
law 6860
subst 6858 106 4904 6859 6861
mp 6855 6856 6862
+ 95 6
= 6864 1
s 7
+ 95 5
s 6867
= 6868 1
s 9
s 5979
= 6871 106
refl 6870
law 6873
subst 6872 9 5962 5987 6874
= 6868 106
refl 6866
law 6877
subst 6876 7 9 198 6878
subst 6869 6870 6850 6875 6879
addS 6 1
law 6881
subst 6865 6866 6850 6880 6882
intro 6883
gen 6884
mp 6853 6863 6885
gen 6886
mp 12 6848 6887
intro 6888
+ 0 106
= 6890 106
imp 3 6891
all 6892
+ 0 0
= 6894 0
ind 3
add0 0
law 6897
mp 6895 6896 6898
+ 0 6
= 6900 1
s 2
s 6821
= 6903 106
refl 6902
law 6905
subst 6904 2 1 198 6906
addS 0 1
law 6908
subst 6901 6902 106 6907 6909
intro 6910
gen 6911
mp 6893 6899 6912
mp 4 6889 6913"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n6 + 0) = (n7 + 0)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n6 * n2) + (n7 * n3)) + (((n7 * n4) + (n6 * n5)) + ((((n7 * n0) + (n6 * n1)) * n8) + (((n6 * n0) + (n7 * n1)) * n9)))) = (((n7 * n2) + (n6 * n3)) + (((n6 * n4) + (n7 * n5)) + ((((n6 * n0) + (n7 * n1)) * n8) + (((n7 * n0) + (n6 * n1)) * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n6 + 0) = (n7 + 0)) → False) → ((∃ n8 : Nat, (∃ n9 : Nat, ((((n6 * n2) + (n7 * n3)) + (((n7 * n4) + (n6 * n5)) + ((((n7 * n0) + (n6 * n1)) * n8) + (((n6 * n0) + (n7 * n1)) * n9)))) = (((n7 * n2) + (n6 * n3)) + (((n6 * n4) + (n7 * n5)) + ((((n6 * n0) + (n7 * n1)) * n8) + (((n7 * n0) + (n6 * n1)) * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
