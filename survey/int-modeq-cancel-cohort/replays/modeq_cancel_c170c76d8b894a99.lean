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
imp 67 50
imp 69 6
imp 68 70
imp 71 6
imp 7 72
all 73
all 74
all 75
all 76
all 77
all 78
all 79
all 80"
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
v n4
v n8
* 160 5
v n9
* 162 1
+ 161 163
+ 159 164
+ 158 165
v n6
v n5
* 162 5
* 160 1
+ 169 170
+ 168 171
+ 167 172
= 166 173
imp 174 86
all 175
imp 176 86
imp 177 86
all 178
imp 179 86
* 125 158
* 17 167
+ 181 182
* 17 168
* 125 159
+ 184 185
* 17 162
* 125 160
+ 187 188
* 189 5
* 125 162
* 17 160
+ 191 192
* 193 1
+ 190 194
+ 186 195
+ 183 196
* 17 158
* 125 167
+ 198 199
* 125 168
* 17 159
+ 201 202
* 193 5
* 189 1
+ 204 205
+ 203 206
+ 200 207
= 197 208
imp 209 86
all 210
imp 211 86
imp 212 86
all 213
imp 214 86
imp 180 215
imp 215 180
hyp
v n10
* 219 1
+ 169 220
+ 168 221
+ 160 222
* 219 5
+ 224 163
+ 167 225
+ 158 226
= 223 227
imp 228 86
all 229
imp 230 86
imp 231 86
all 232
imp 233 86
v n11
* 235 1
+ 224 236
+ 167 237
+ 162 238
* 235 5
+ 240 220
+ 158 241
+ 160 242
= 239 243
imp 244 86
all 245
imp 246 86
imp 247 86
all 248
imp 249 86
* 162 17
+ 251 220
+ 168 252
+ 160 253
* 219 17
+ 255 163
+ 167 256
+ 158 257
= 254 258
imp 259 86
all 260
imp 261 86
spec 248 5 218
spec 260 1 218
+ 125 0
* 166 265
+ 17 0
* 173 267
+ 266 268
* 173 265
* 166 267
+ 270 271
= 269 272
= 265 267
imp 274 86
+ 159 0
= 276 265
imp 277 86
+ 251 224
+ 168 279
+ 160 280
* 281 276
* 1 265
+ 282 283
* 1 276
* 281 265
+ 285 286
= 284 287
= 281 1
imp 288 289
imp 278 290
+ 168 0
= 292 276
imp 293 86
* 5 292
+ 295 285
* 1 292
* 5 276
+ 297 298
= 296 299
imp 300 151
imp 294 301
all 302
+ 167 0
= 304 17
imp 305 86
* 5 304
+ 307 145
* 1 304
+ 309 148
= 308 310
imp 311 151
imp 306 312
all 313
all 314
spec 156 265 218
spec 315 267 316
spec 303 166 317
spec 291 173 318
mp 275 319 218
* 197 51
* 208 0
+ 321 322
* 208 51
* 197 0
+ 324 325
= 323 326
+ 269 326
+ 272 326
= 328 329
+ 255 169
+ 167 331
+ 158 332
* 333 265
+ 282 334
+ 335 1
* 333 276
+ 337 286
+ 338 1
= 336 339
= 335 338
imp 340 341
* 219 125
* 235 17
+ 343 344
+ 167 345
+ 162 346
* 347 292
* 235 125
+ 349 255
+ 158 350
+ 160 351
* 352 276
+ 348 353
+ 354 1
= 355 8
= 354 5
imp 356 357
all 358
spec 40 269 218
spec 359 272 360
spec 342 326 361
mp 330 362 218
intro 363
* 159 158
+ 188 365
* 159 167
+ 367 201
* 159 219
+ 369 191
* 370 17
* 125 219
* 159 162
+ 372 373
* 374 5
+ 371 375
+ 368 376
+ 366 377
* 378 51
* 159 160
+ 380 181
* 159 168
+ 199 382
* 374 17
* 370 5
+ 384 385
+ 383 386
+ 381 387
* 388 0
+ 379 389
+ 335 390
= 391 1
+ 272 323
+ 338 390
= 339 394
* 388 51
* 378 0
+ 396 397
= 1 398
refl 323
law 400
subst 399 323 326 218 401
refl 329
law 403
subst 395 326 323 402 404
* 1 192
* 1 187
* 1 188
* 1 191
* 5 192
* 5 187
* 5 188
* 5 191
+ 199 181
+ 201 414
+ 185 415
+ 198 416
+ 182 417
+ 184 418
+ 202 419
+ 413 420
+ 412 421
+ 411 422
+ 410 423
+ 409 424
+ 408 425
+ 407 426
+ 406 427
+ 338 398
= 1 429
= 429 1
+ 201 199
+ 198 432
+ 202 433
+ 413 434
+ 410 435
+ 408 436
+ 407 437
+ 185 181
+ 182 439
+ 184 440
+ 412 441
+ 411 442
+ 409 443
+ 406 444
+ 438 445
* 5 372
* 5 373
* 17 191
* 17 369
+ 367 365
+ 188 451
+ 201 452
+ 450 453
+ 449 454
+ 448 455
+ 447 456
* 5 369
* 17 372
* 17 373
+ 382 380
+ 181 461
+ 199 462
+ 460 463
+ 459 464
+ 458 465
+ 413 466
+ 457 467
= 468 1
+ 406 426
+ 407 470
+ 413 1
+ 447 472
+ 447 1
+ 413 474
= 473 475
* 159 235
* 17 477
+ 478 8
+ 478 1
+ 5 480
= 479 481
all 482
spec 34 407 218
spec 483 406 484
spec 476 426 485
+ 437 445
+ 407 487
+ 456 467
+ 447 489
= 490 474
= 489 1
+ 406 425
+ 408 493
+ 448 472
+ 448 1
+ 413 496
= 495 497
* 168 219
* 17 499
+ 500 8
+ 500 1
+ 5 502
= 501 503
all 504
spec 34 408 218
spec 505 406 506
spec 498 425 507
+ 436 445
+ 408 509
+ 455 467
+ 448 511
= 512 496
= 511 1
+ 409 423
+ 406 515
+ 410 516
+ 365 380
+ 367 518
+ 382 519
+ 188 520
+ 181 521
+ 199 522
+ 201 523
+ 450 524
+ 460 525
+ 459 526
+ 458 527
+ 413 528
+ 449 529
= 530 1
+ 410 515
+ 406 532
+ 449 528
+ 413 534
= 535 472
+ 458 1
+ 449 537
+ 449 1
+ 458 539
= 538 540
* 125 369
+ 542 8
+ 542 1
+ 5 544
= 543 545
all 546
spec 34 410 218
spec 547 409 548
spec 541 423 549
refl 533
law 551
subst 536 532 425 550 552
+ 449 472
+ 413 539
= 554 555
spec 547 406 548
spec 556 515 557
subst 531 533 493 553 558
+ 435 445
+ 410 560
+ 454 467
+ 449 562
= 563 539
= 562 1
+ 412 420
+ 411 566
+ 409 567
+ 406 568
+ 413 569
+ 460 524
+ 459 571
+ 458 572
+ 413 573
+ 450 574
= 575 1
+ 413 568
+ 406 577
+ 450 573
+ 413 579
= 580 472
= 579 1
+ 413 567
+ 409 583
+ 450 572
+ 458 585
= 586 537
= 585 1
+ 413 566
+ 411 589
+ 450 571
+ 459 591
+ 459 1
= 592 593
+ 460 1
+ 450 595
+ 450 1
+ 460 597
= 596 598
* 168 235
* 125 600
+ 601 8
+ 601 1
+ 5 603
= 602 604
all 605
spec 34 413 218
spec 606 412 607
spec 599 420 608
refl 590
law 610
subst 594 589 422 609 611
+ 450 593
+ 459 597
= 613 614
spec 606 411 607
spec 615 566 616
subst 588 590 423 612 617
refl 584
law 619
subst 587 583 423 618 620
+ 450 537
+ 458 597
= 622 623
spec 606 409 607
spec 624 567 625
subst 582 584 515 621 626
refl 578
law 628
subst 581 577 515 627 629
+ 450 472
+ 413 597
= 631 632
spec 606 406 607
spec 633 568 634
subst 576 578 516 630 635
+ 434 445
+ 413 637
+ 453 467
+ 450 639
= 640 597
= 639 1
+ 412 419
+ 411 643
+ 409 644
+ 406 645
+ 202 646
+ 460 523
+ 459 648
+ 458 649
+ 413 650
+ 201 651
= 652 1
+ 202 645
+ 406 654
+ 201 650
+ 413 656
= 657 472
= 656 1
+ 202 644
+ 409 660
+ 201 649
+ 458 662
= 663 537
= 662 1
+ 202 643
+ 411 666
+ 201 648
+ 459 668
= 669 593
+ 201 595
+ 201 1
+ 460 672
= 671 673
+ 367 8
+ 367 1
+ 5 676
= 675 677
all 678
spec 34 202 218
spec 679 412 680
spec 674 419 681
refl 667
law 683
subst 670 666 566 682 684
+ 201 593
+ 459 672
= 686 687
spec 679 411 680
spec 688 643 689
subst 665 667 567 685 690
refl 661
law 692
subst 664 660 567 691 693
+ 201 537
+ 458 672
= 695 696
spec 679 409 680
spec 697 644 698
subst 659 661 568 694 699
refl 655
law 701
subst 658 654 568 700 702
+ 201 472
+ 413 672
= 704 705
spec 679 406 680
spec 706 645 707
subst 653 655 569 703 708
+ 433 445
+ 202 710
+ 452 467
+ 201 712
= 713 672
= 712 1
+ 182 416
+ 184 716
+ 412 717
+ 411 718
+ 409 719
+ 406 720
+ 198 721
+ 181 520
+ 199 723
+ 460 724
+ 459 725
+ 458 726
+ 413 727
+ 188 728
= 729 1
+ 198 720
+ 406 731
+ 188 727
+ 413 733
= 734 472
= 733 1
+ 198 719
+ 409 737
+ 188 726
+ 458 739
= 740 537
= 739 1
+ 198 718
+ 411 743
+ 188 725
+ 459 745
= 746 593
= 745 1
+ 198 717
+ 412 749
+ 188 724
+ 460 751
= 752 595
= 751 1
+ 198 716
+ 184 755
+ 188 723
+ 199 757
+ 199 1
= 758 759
+ 181 1
+ 188 761
+ 188 1
+ 181 763
= 762 764
+ 373 8
+ 373 1
+ 5 767
= 766 768
all 769
spec 34 198 218
spec 770 182 771
spec 765 416 772
refl 756
law 774
subst 760 755 418 773 775
+ 188 759
+ 199 763
= 777 778
spec 770 184 771
spec 779 716 780
subst 754 756 419 776 781
refl 750
law 783
subst 753 749 419 782 784
+ 188 595
+ 460 763
= 786 787
spec 770 412 771
spec 788 717 789
subst 748 750 643 785 790
refl 744
law 792
subst 747 743 643 791 793
+ 188 593
+ 459 763
= 795 796
spec 770 411 771
spec 797 718 798
subst 742 744 644 794 799
refl 738
law 801
subst 741 737 644 800 802
+ 188 537
+ 458 763
= 804 805
spec 770 409 771
spec 806 719 807
subst 736 738 645 803 808
refl 732
law 810
subst 735 731 645 809 811
+ 188 472
+ 413 763
= 813 814
spec 770 406 771
spec 815 720 816
subst 730 732 646 812 817
+ 432 445
+ 198 819
+ 451 467
+ 188 821
= 822 763
= 821 1
+ 185 414
+ 182 825
+ 184 826
+ 412 827
+ 411 828
+ 409 829
+ 406 830
+ 201 831
+ 382 518
+ 181 833
+ 199 834
+ 460 835
+ 459 836
+ 458 837
+ 413 838
+ 367 839
= 840 1
+ 201 830
+ 406 842
+ 367 838
+ 413 844
= 845 472
= 844 1
+ 201 829
+ 409 848
+ 367 837
+ 458 850
= 851 537
= 850 1
+ 201 828
+ 411 854
+ 367 836
+ 459 856
= 857 593
= 856 1
+ 201 827
+ 412 860
+ 367 835
+ 460 862
= 863 595
= 862 1
+ 201 826
+ 184 866
+ 367 834
+ 199 868
= 869 759
= 868 1
+ 201 825
+ 182 872
+ 367 833
+ 181 874
= 875 761
+ 382 1
+ 367 877
+ 382 676
= 878 879
* 168 158
+ 881 8
+ 881 1
+ 5 883
= 882 884
all 885
spec 34 201 218
spec 886 185 887
spec 880 414 888
refl 873
law 890
subst 876 872 416 889 891
+ 367 761
+ 181 676
= 893 894
spec 886 182 887
spec 895 825 896
subst 871 873 716 892 897
refl 867
law 899
subst 870 866 716 898 900
+ 367 759
+ 199 676
= 902 903
spec 886 184 887
spec 904 826 905
subst 865 867 717 901 906
refl 861
law 908
subst 864 860 717 907 909
+ 367 595
+ 460 676
= 911 912
spec 886 412 887
spec 913 827 914
subst 859 861 718 910 915
refl 855
law 917
subst 858 854 718 916 918
+ 367 593
+ 459 676
= 920 921
spec 886 411 887
spec 922 828 923
subst 853 855 719 919 924
refl 849
law 926
subst 852 848 719 925 927
+ 367 537
+ 458 676
= 929 930
spec 886 409 887
spec 931 829 932
subst 847 849 720 928 933
refl 843
law 935
subst 846 842 720 934 936
+ 367 472
+ 413 676
= 938 939
spec 886 406 887
spec 940 830 941
subst 841 843 721 937 942
+ 199 445
+ 201 944
+ 365 467
+ 367 946
= 947 676
= 946 1
+ 199 444
+ 406 950
+ 365 466
+ 413 952
= 953 472
= 952 1
+ 199 443
+ 409 956
+ 365 465
+ 458 958
= 959 537
= 958 1
+ 199 442
+ 411 962
+ 365 464
+ 459 964
= 965 593
= 964 1
+ 199 441
+ 412 968
+ 365 463
+ 460 970
= 971 595
= 970 1
+ 199 440
+ 184 974
+ 365 462
+ 199 976
= 977 759
= 976 1
+ 199 439
+ 182 980
+ 365 461
+ 181 982
= 983 761
+ 365 877
+ 365 1
+ 382 986
= 985 987
* 168 160
+ 989 8
+ 989 1
+ 5 991
= 990 992
all 993
spec 34 199 218
spec 994 185 995
spec 988 181 996
refl 981
law 998
subst 984 980 825 997 999
+ 365 761
+ 181 986
= 1001 1002
spec 994 182 995
spec 1003 439 1004
subst 979 981 826 1000 1005
refl 975
law 1007
subst 978 974 826 1006 1008
+ 365 759
+ 199 986
= 1010 1011
spec 994 184 995
spec 1012 440 1013
subst 973 975 827 1009 1014
refl 969
law 1016
subst 972 968 827 1015 1017
+ 365 595
+ 460 986
= 1019 1020
spec 994 412 995
spec 1021 441 1022
subst 967 969 828 1018 1023
refl 963
law 1025
subst 966 962 828 1024 1026
+ 365 593
+ 459 986
= 1028 1029
spec 994 411 995
spec 1030 442 1031
subst 961 963 829 1027 1032
refl 957
law 1034
subst 960 956 829 1033 1035
+ 365 537
+ 458 986
= 1037 1038
spec 994 409 995
spec 1039 443 1040
subst 955 957 830 1036 1041
refl 951
law 1043
subst 954 950 830 1042 1044
+ 365 472
+ 413 986
= 1046 1047
spec 994 406 995
spec 1048 444 1049
subst 949 951 831 1045 1050
refl 945
law 1052
subst 948 944 831 1051 1053
+ 451 1
+ 367 986
= 1055 1056
+ 881 5
+ 1058 1
= 1059 882
all 1060
spec 23 201 218
spec 1061 199 1062
spec 1057 445 1063
subst 824 945 832 1054 1064
subst 824 832 721 943 1065
refl 820
law 1067
subst 823 819 721 1066 1068
+ 452 1
+ 188 1055
= 1070 1071
+ 373 5
+ 1073 1
= 1074 766
all 1075
spec 23 198 218
spec 1076 432 1077
spec 1072 445 1078
subst 715 820 722 1069 1079
subst 715 722 646 818 1080
refl 711
law 1082
subst 714 710 646 1081 1083
+ 453 1
+ 201 1070
= 1085 1086
+ 367 5
+ 1088 1
= 1089 675
all 1090
spec 23 202 218
spec 1091 433 1092
spec 1087 445 1093
subst 642 711 647 1084 1094
subst 642 647 569 709 1095
refl 638
law 1097
subst 641 637 569 1096 1098
+ 454 1
+ 450 1085
= 1100 1101
+ 601 5
+ 1103 1
= 1104 602
all 1105
spec 23 413 218
spec 1106 434 1107
spec 1102 445 1108
subst 565 638 570 1099 1109
subst 565 570 516 636 1110
refl 561
law 1112
subst 564 560 516 1111 1113
+ 455 1
+ 449 1100
= 1115 1116
+ 542 5
+ 1118 1
= 1119 543
all 1120
spec 23 410 218
spec 1121 435 1122
spec 1117 445 1123
subst 514 561 517 1114 1124
subst 514 517 493 559 1125
refl 510
law 1127
subst 513 509 493 1126 1128
+ 456 1
+ 448 1115
= 1130 1131
+ 500 5
+ 1133 1
= 1134 501
all 1135
spec 23 408 218
spec 1136 436 1137
spec 1132 445 1138
subst 492 510 494 1129 1139
subst 492 494 470 508 1140
refl 488
law 1142
subst 491 487 470 1141 1143
+ 457 1
+ 447 1130
= 1145 1146
+ 478 5
+ 1148 1
= 1149 479
all 1150
spec 23 407 218
spec 1151 437 1152
spec 1147 445 1153
subst 469 488 471 1144 1154
subst 469 471 428 486 1155
+ 438 323
+ 457 398
= 1158 1145
= 398 1
+ 445 0
add0 445
law 1162
+ 445 322
+ 467 397
+ 467 1
= 1165 1166
= 397 1
* 438 0
mul0 438
law 1170
* 1 0
= 397 1172
= 378 1
+ 202 201
+ 413 1175
+ 410 1176
+ 408 1177
+ 407 1178
+ 200 1179
+ 201 367
+ 450 1181
+ 449 1182
+ 448 1183
+ 447 1184
+ 366 1185
= 1186 1
+ 202 432
+ 413 1188
+ 410 1189
+ 408 1190
+ 407 1191
+ 198 1192
+ 201 451
+ 450 1194
+ 449 1195
+ 448 1196
+ 447 1197
+ 188 1198
= 1199 1
+ 198 1191
+ 407 1201
+ 188 1197
+ 447 1203
= 1204 474
= 1203 1
+ 198 1190
+ 408 1207
+ 188 1196
+ 448 1209
= 1210 496
= 1209 1
+ 198 1189
+ 410 1213
+ 188 1195
+ 449 1215
= 1216 539
= 1215 1
+ 198 1188
+ 413 1219
+ 188 1194
+ 450 1221
= 1222 597
+ 188 672
+ 201 763
= 1224 1225
spec 770 202 771
spec 1226 432 1227
refl 1220
law 1229
subst 1223 1219 434 1228 1230
+ 188 597
+ 450 763
= 1232 1233
spec 770 413 771
spec 1234 1188 1235
subst 1218 1220 435 1231 1236
refl 1214
law 1238
subst 1217 1213 435 1237 1239
+ 188 539
+ 449 763
= 1241 1242
spec 770 410 771
spec 1243 1189 1244
subst 1212 1214 436 1240 1245
refl 1208
law 1247
subst 1211 1207 436 1246 1248
+ 188 496
+ 448 763
= 1250 1251
spec 770 408 771
spec 1252 1190 1253
subst 1206 1208 437 1249 1254
refl 1202
law 1256
subst 1205 1201 437 1255 1257
+ 188 474
+ 447 763
= 1259 1260
spec 770 407 771
spec 1261 1191 1262
subst 1200 1202 438 1258 1263
+ 199 1179
+ 198 1265
+ 365 1185
+ 188 1267
= 1268 763
= 1267 1
+ 199 1178
+ 407 1271
+ 365 1184
+ 447 1273
= 1274 474
= 1273 1
+ 199 1177
+ 408 1277
+ 365 1183
+ 448 1279
= 1280 496
= 1279 1
+ 199 1176
+ 410 1283
+ 365 1182
+ 449 1285
= 1286 539
= 1285 1
+ 199 1175
+ 413 1289
+ 365 1181
+ 450 1291
= 1292 597
= 1291 1
+ 199 201
+ 202 1295
+ 365 367
+ 201 1297
= 1298 672
+ 1 365
= 986 1300
spec 15 199 218
spec 1301 201 1302
refl 1296
law 1304
subst 1299 1295 432 1303 1305
+ 365 672
+ 201 986
= 1307 1308
spec 994 202 995
spec 1309 201 1310
subst 1294 1296 1188 1306 1311
refl 1290
law 1313
subst 1293 1289 1188 1312 1314
+ 365 597
+ 450 986
= 1316 1317
spec 994 413 995
spec 1318 1175 1319
subst 1288 1290 1189 1315 1320
refl 1284
law 1322
subst 1287 1283 1189 1321 1323
+ 365 539
+ 449 986
= 1325 1326
spec 994 410 995
spec 1327 1176 1328
subst 1282 1284 1190 1324 1329
refl 1278
law 1331
subst 1281 1277 1190 1330 1332
+ 365 496
+ 448 986
= 1334 1335
spec 994 408 995
spec 1336 1177 1337
subst 1276 1278 1191 1333 1338
refl 1272
law 1340
subst 1275 1271 1191 1339 1341
+ 365 474
+ 447 986
= 1343 1344
spec 994 407 995
spec 1345 1178 1346
subst 1270 1272 1192 1342 1347
refl 1266
law 1349
subst 1269 1265 1192 1348 1350
+ 366 1
+ 188 986
= 1352 1353
spec 1076 199 1077
spec 1354 1179 1355
subst 1187 1266 1193 1351 1356
subst 1187 1193 438 1264 1357
= 378 1352
= 377 1
+ 410 413
+ 408 1361
+ 407 1362
+ 1175 1363
+ 449 450
+ 448 1365
+ 447 1366
+ 1181 1367
= 1368 1
+ 413 201
+ 410 1370
+ 408 1371
+ 407 1372
+ 202 1373
+ 450 367
+ 449 1375
+ 448 1376
+ 447 1377
+ 201 1378
= 1379 1
+ 202 1372
+ 407 1381
+ 201 1377
+ 447 1383
= 1384 474
= 1383 1
+ 202 1371
+ 408 1387
+ 201 1376
+ 448 1389
= 1390 496
= 1389 1
+ 202 1370
+ 410 1393
+ 201 1375
+ 449 1395
= 1396 539
+ 201 597
+ 450 672
= 1398 1399
spec 679 413 680
spec 1400 201 1401
refl 1394
law 1403
subst 1397 1393 1176 1402 1404
+ 201 539
+ 449 672
= 1406 1407
spec 679 410 680
spec 1408 1370 1409
subst 1392 1394 1177 1405 1410
refl 1388
law 1412
subst 1391 1387 1177 1411 1413
+ 201 496
+ 448 672
= 1415 1416
spec 679 408 680
spec 1417 1371 1418
subst 1386 1388 1178 1414 1419
refl 1382
law 1421
subst 1385 1381 1178 1420 1422
+ 201 474
+ 447 672
= 1424 1425
spec 679 407 680
spec 1426 1372 1427
subst 1380 1382 1179 1423 1428
+ 201 1363
+ 202 1430
+ 367 1367
+ 201 1432
= 1433 672
= 1432 1
+ 201 1362
+ 407 1436
+ 367 1366
+ 447 1438
= 1439 474
= 1438 1
+ 201 1361
+ 408 1442
+ 367 1365
+ 448 1444
= 1445 496
= 1444 1
+ 201 413
+ 410 1448
+ 367 450
+ 449 1450
= 1451 539
+ 1 367
= 676 1453
spec 15 201 218
spec 1454 413 1455
refl 1449
law 1457
subst 1452 1448 1370 1456 1458
+ 367 539
+ 449 676
= 1460 1461
spec 886 410 887
spec 1462 413 1463
subst 1447 1449 1371 1459 1464
refl 1443
law 1466
subst 1446 1442 1371 1465 1467
+ 367 496
+ 448 676
= 1469 1470
spec 886 408 887
spec 1471 1361 1472
subst 1441 1443 1372 1468 1473
refl 1437
law 1475
subst 1440 1436 1372 1474 1476
+ 367 474
+ 447 676
= 1478 1479
spec 886 407 887
spec 1480 1362 1481
subst 1435 1437 1373 1477 1482
refl 1431
law 1484
subst 1434 1430 1373 1483 1485
+ 1181 1
+ 201 676
= 1487 1488
spec 1091 201 1092
spec 1489 1363 1490
subst 1369 1431 1374 1486 1491
subst 1369 1374 1179 1429 1492
+ 1175 206
+ 1181 376
= 1495 1487
= 376 1
+ 407 408
+ 1361 1498
+ 447 448
+ 1365 1500
= 1501 1
+ 408 413
+ 407 1503
+ 410 1504
+ 448 450
+ 447 1506
+ 449 1507
= 1508 1
+ 410 1503
+ 407 1510
+ 449 1506
+ 447 1512
= 1513 474
+ 449 496
+ 448 539
= 1515 1516
spec 547 408 548
spec 1517 413 1518
refl 1511
law 1520
subst 1514 1510 1362 1519 1521
+ 449 474
+ 447 539
= 1523 1524
spec 547 407 548
spec 1525 1503 1526
subst 1509 1511 1363 1522 1527
+ 413 1498
+ 410 1529
+ 450 1500
+ 449 1531
= 1532 539
= 1531 1
+ 413 408
+ 407 1535
+ 450 448
+ 447 1537
= 1538 474
+ 1 450
= 597 1540
spec 15 413 218
spec 1541 408 1542
refl 1536
law 1544
subst 1539 1535 1503 1543 1545
+ 450 474
+ 447 597
= 1547 1548
spec 606 407 607
spec 1549 408 1550
subst 1534 1536 1504 1546 1551
refl 1530
law 1553
subst 1533 1529 1504 1552 1554
+ 1365 1
+ 449 597
= 1556 1557
spec 1121 413 1122
spec 1558 1498 1559
subst 1502 1530 1505 1555 1560
subst 1502 1505 1363 1528 1561
+ 1361 205
+ 1365 375
= 1564 1556
= 375 1
* 187 1
* 188 1
+ 1567 1568
* 372 5
* 373 5
+ 1570 1571
= 1572 1
+ 407 1568
+ 447 1571
= 1575 474
= 1571 1
* 1 160
* 125 1578
* 5 162
* 159 1580
= 1581 1
* 147 160
* 5 159
* 1584 1
* 159 1
* 5 1586
= 1585 1587
spec 83 1 218
spec 82 125 1589
spec 1588 160 1590
* 125 1
* 1592 160
* 159 5
* 1594 162
* 1 162
= 1595 1596
* 1 159
= 1586 1598
spec 63 125 218
spec 1599 1 1600
refl 1593
law 1602
subst 1597 1592 147 1601 1603
= 1 1595
* 1594 1
* 159 56
= 1606 1607
* 168 5
* 1609 1
* 168 56
= 1610 1611
all 1612
spec 83 125 218
spec 1613 1 1614
spec 1608 160 1615
subst 1605 1593 1579 1616 1603
subst 1582 1593 1583 1604 1617
subst 1582 1583 408 1591 1618
* 125 170
* 159 169
= 1621 1586
= 163 1596
spec 63 160 218
spec 1623 1 1624
refl 1620
law 1626
subst 1622 170 1578 1625 1627
* 373 1
* 159 163
= 1629 1630
spec 1613 160 1614
spec 1631 1 1632
subst 1577 1620 1579 1628 1633
subst 1577 1579 408 1619 1634
refl 1574
law 1636
subst 1576 1568 408 1635 1637
+ 1 1571
= 1572 1639
= 1570 1
* 17 1596
* 5 219
* 125 1643
= 1644 1
* 145 162
* 144 1
* 5 1592
= 1647 1648
spec 82 17 1589
spec 1649 162 1650
* 67 162
* 125 5
* 1653 219
* 1 219
= 1654 1655
= 1592 147
spec 63 17 218
spec 1657 1 1658
refl 1652
law 1660
subst 1656 67 145 1659 1661
= 1 1654
* 1653 1
* 125 56
= 1664 1665
all 1608
spec 83 17 218
spec 1667 1 1668
spec 1666 162 1669
subst 1663 1652 1642 1670 1661
subst 1645 1652 1646 1662 1671
subst 1645 1646 407 1651 1672
* 17 163
* 125 224
= 1675 1592
= 220 1655
spec 63 162 218
spec 1677 1 1678
refl 1674
law 1680
subst 1676 163 1596 1679 1681
* 372 1
* 125 220
= 1683 1684
spec 1667 162 1668
spec 1685 1 1686
subst 1641 1674 1642 1682 1687
subst 1641 1642 407 1673 1688
refl 1569
law 1690
subst 1640 1567 407 1689 1691
subst 1573 1574 1498 1638 1692
* 374 1
+ 1683 1629
= 1694 1695
+ 477 5
* 1697 1
* 477 1
+ 1699 56
= 1698 1700
all 1701
spec 77 187 218
spec 1702 188 1703
spec 1696 1 1704
subst 1566 1569 1498 1693 1705
refl 1563
law 1707
subst 1565 205 1498 1706 1708
+ 1 375
= 376 1710
= 371 1
+ 192 191
* 1713 5
+ 191 369
* 1715 17
= 1716 1
* 192 5
* 191 5
+ 1718 1719
* 191 17
* 369 17
+ 1721 1722
= 1723 1
+ 410 1719
+ 449 1722
= 1726 539
= 1722 1
* 125 1580
* 17 219
* 159 1730
= 1731 1
* 144 162
* 202 1
* 17 1586
= 1734 1735
all 1666
spec 83 5 218
spec 1737 125 1738
spec 1736 162 1739
* 1653 162
* 159 17
* 1742 219
= 1743 1655
spec 1599 5 1600
refl 1741
law 1746
subst 1744 1653 144 1745 1747
= 1 1743
* 1742 1
* 159 67
= 1750 1751
spec 1613 5 1614
spec 1752 162 1753
subst 1749 1741 1729 1754 1747
subst 1732 1741 1733 1748 1755
subst 1732 1733 413 1740 1756
* 125 169
* 159 255
= 1759 1586
spec 1677 5 1678
refl 1758
law 1762
subst 1760 169 1580 1761 1763
* 369 1
* 159 220
= 1765 1766
spec 1613 162 1614
spec 1767 5 1768
subst 1728 1758 1729 1764 1769
subst 1728 1729 413 1757 1770
refl 1725
law 1772
subst 1727 1719 413 1771 1773
+ 1 1722
= 1723 1775
= 1721 1
* 5 160
* 17 1778
* 125 187
= 1780 1
* 148 160
* 17 125
* 1783 1
* 17 1592
= 1784 1785
spec 1737 17 1738
spec 1786 160 1787
* 66 160
* 125 17
* 1790 162
= 1791 1596
spec 1657 5 1658
refl 1789
law 1794
subst 1792 66 148 1793 1795
= 1 1791
* 1790 1
* 125 67
= 1798 1799
spec 1667 5 1668
spec 1800 160 1801
subst 1797 1789 1779 1802 1795
subst 1781 1789 1782 1796 1803
subst 1781 1782 410 1788 1804
* 17 161
* 125 251
= 1807 1592
spec 1623 5 1624
refl 1806
law 1810
subst 1808 161 1778 1809 1811
* 191 1
* 125 163
= 1813 1814
spec 1667 160 1668
spec 1815 5 1816
subst 1777 1806 1779 1812 1817
subst 1777 1779 410 1805 1818
refl 1720
law 1820
subst 1776 1718 410 1819 1821
subst 1724 1725 1361 1774 1822
* 1715 1
+ 1813 1765
= 1824 1825
+ 369 5
* 1827 1
+ 1765 56
= 1828 1829
all 1830
spec 77 192 218
spec 1831 191 1832
spec 1826 5 1833
subst 1717 1720 1361 1823 1834
= 371 145
+ 369 1
+ 1 369
= 1837 1838
spec 15 191 218
spec 1839 192 1840
refl 204
law 1842
subst 1836 193 1713 1841 1843
subst 1712 1714 1361 1835 1844
refl 206
law 1846
subst 1711 204 1361 1845 1847
subst 1497 1563 1499 1709 1848
subst 1497 1499 1363 1562 1849
refl 1494
law 1851
subst 1496 206 1363 1850 1852
+ 1 376
= 377 1854
spec 1454 202 1455
refl 207
law 1857
subst 1855 203 1175 1856 1858
subst 1360 1494 1364 1853 1859
subst 1360 1364 1179 1493 1860
refl 208
law 1862
subst 1359 207 1179 1861 1863
subst 1174 1180 438 1358 1864
refl 322
law 1866
subst 1173 208 438 1865 1867
subst 1168 1169 0 1171 1868
refl 1164
law 1870
subst 1167 322 0 1869 1871
+ 1 397
= 398 1873
= 396 1
* 445 51
* 467 51
= 1877 1
* 406 51
* 444 51
+ 1879 1880
* 413 51
* 466 51
+ 1882 1883
= 1884 1
+ 406 1880
+ 413 1883
= 1887 472
= 1883 1
* 409 51
* 443 51
+ 1890 1891
* 458 51
* 465 51
+ 1893 1894
= 1895 1
+ 409 1891
+ 458 1894
= 1898 537
= 1894 1
* 411 51
* 442 51
+ 1901 1902
* 459 51
* 464 51
+ 1904 1905
= 1906 1
+ 411 1902
+ 459 1905
= 1909 593
= 1905 1
* 412 51
* 441 51
+ 1912 1913
* 460 51
* 463 51
+ 1915 1916
= 1917 1
+ 412 1913
+ 460 1916
= 1920 595
= 1916 1
* 184 51
* 440 51
+ 1923 1924
* 199 51
* 462 51
+ 1926 1927
= 1928 1
+ 184 1924
+ 199 1927
= 1931 759
= 1927 1
* 182 51
* 439 51
+ 1934 1935
* 181 51
* 461 51
+ 1937 1938
= 1939 1
+ 182 1935
+ 181 1938
= 1942 761
= 1938 1
* 185 51
+ 1945 1937
* 382 51
* 380 51
+ 1947 1948
= 1949 1
+ 185 1937
+ 382 1948
= 1952 877
spec 53 181 218
refl 1951
law 1955
subst 1953 1937 181 1954 1956
+ 1 1948
= 1949 1958
spec 53 185 218
refl 1946
law 1961
subst 1959 1945 185 1960 1962
subst 1950 1951 439 1957 1963
* 461 1
* 382 1
* 380 1
+ 1966 1967
= 1965 1968
* 168 167
+ 1970 5
* 1971 1
* 1970 1
+ 1973 56
= 1972 1974
all 1975
spec 77 185 218
spec 1976 181 1977
spec 1969 51 1978
subst 1944 1946 439 1964 1979
refl 1941
law 1981
subst 1943 1935 439 1980 1982
+ 1 1938
= 1939 1984
spec 53 182 218
refl 1936
law 1987
subst 1985 1934 182 1986 1988
subst 1940 1941 440 1983 1989
* 462 1
* 181 1
+ 1992 1965
= 1991 1993
+ 380 5
* 1995 1
+ 1967 56
= 1996 1997
all 1998
spec 77 182 218
spec 1999 439 2000
spec 1994 51 2001
subst 1933 1936 440 1990 2002
refl 1930
law 2004
subst 1932 1924 440 2003 2005
+ 1 1927
= 1928 2007
spec 53 184 218
refl 1925
law 2010
subst 2008 1923 184 2009 2011
subst 1929 1930 441 2006 2012
* 463 1
* 199 1
+ 2015 1991
= 2014 2016
+ 365 5
* 2018 1
* 365 1
+ 2020 56
= 2019 2021
all 2022
spec 77 184 218
spec 2023 440 2024
spec 2017 51 2025
subst 1922 1925 441 2013 2026
refl 1919
law 2028
subst 1921 1913 441 2027 2029
+ 1 1916
= 1917 2031
spec 53 412 218
refl 1914
law 2034
subst 2032 1912 412 2033 2035
subst 1918 1919 442 2030 2036
* 464 1
* 460 1
+ 2039 2014
= 2038 2040
* 125 499
+ 2042 5
* 2043 1
* 2042 1
+ 2045 56
= 2044 2046
all 2047
spec 77 412 218
spec 2048 441 2049
spec 2041 51 2050
subst 1911 1914 442 2037 2051
refl 1908
law 2053
subst 1910 1902 442 2052 2054
+ 1 1905
= 1906 2056
spec 53 411 218
refl 1903
law 2059
subst 2057 1901 411 2058 2060
subst 1907 1908 443 2055 2061
* 465 1
* 459 1
+ 2064 2038
= 2063 2065
* 125 477
+ 2067 5
* 2068 1
* 2067 1
+ 2070 56
= 2069 2071
all 2072
spec 77 411 218
spec 2073 442 2074
spec 2066 51 2075
subst 1900 1903 443 2062 2076
refl 1897
law 2078
subst 1899 1891 443 2077 2079
+ 1 1894
= 1895 2081
spec 53 409 218
refl 1892
law 2084
subst 2082 1890 409 2083 2085
subst 1896 1897 444 2080 2086
* 466 1
* 458 1
+ 2089 2063
= 2088 2090
* 17 600
+ 2092 5
* 2093 1
* 2092 1
+ 2095 56
= 2094 2096
all 2097
spec 77 409 218
spec 2098 443 2099
spec 2091 51 2100
subst 1889 1892 444 2087 2101
refl 1886
law 2103
subst 1888 1880 444 2102 2104
+ 1 1883
= 1884 2106
spec 53 406 218
refl 1881
law 2109
subst 2107 1879 406 2108 2110
subst 1885 1886 445 2105 2111
* 467 1
* 413 1
+ 2114 2088
= 2113 2115
+ 450 5
* 2117 1
* 450 1
+ 2119 56
= 2118 2120
all 2121
spec 77 406 218
spec 2122 444 2123
spec 2116 51 2124
subst 1878 1881 445 2112 2125
= 396 52
= 388 1
+ 182 181
+ 412 186
+ 411 2130
+ 409 2131
+ 406 2132
+ 2129 2133
+ 181 380
+ 460 383
+ 459 2136
+ 458 2137
+ 413 2138
+ 2135 2139
= 2140 1
+ 184 439
+ 412 2142
+ 411 2143
+ 409 2144
+ 406 2145
+ 182 2146
+ 199 461
+ 460 2148
+ 459 2149
+ 458 2150
+ 413 2151
+ 181 2152
= 2153 1
+ 182 2145
+ 406 2155
+ 181 2151
+ 413 2157
= 2158 472
= 2157 1
+ 182 2144
+ 409 2161
+ 181 2150
+ 458 2163
= 2164 537
= 2163 1
+ 182 2143
+ 411 2167
+ 181 2149
+ 459 2169
= 2170 593
= 2169 1
+ 182 2142
+ 412 2173
+ 181 2148
+ 460 2175
= 2176 595
+ 181 759
+ 199 761
= 2178 2179
+ 380 8
+ 380 1
+ 5 2182
= 2181 2183
all 2184
spec 34 182 218
spec 2185 184 2186
spec 2180 439 2187
refl 2174
law 2189
subst 2177 2173 441 2188 2190
+ 181 595
+ 460 761
= 2192 2193
spec 2185 412 2186
spec 2194 2142 2195
subst 2172 2174 442 2191 2196
refl 2168
law 2198
subst 2171 2167 442 2197 2199
+ 181 593
+ 459 761
= 2201 2202
spec 2185 411 2186
spec 2203 2143 2204
subst 2166 2168 443 2200 2205
refl 2162
law 2207
subst 2165 2161 443 2206 2208
+ 181 537
+ 458 761
= 2210 2211
spec 2185 409 2186
spec 2212 2144 2213
subst 2160 2162 444 2209 2214
refl 2156
law 2216
subst 2159 2155 444 2215 2217
+ 181 472
+ 413 761
= 2219 2220
spec 2185 406 2186
spec 2221 2145 2222
subst 2154 2156 445 2218 2223
+ 181 2133
+ 182 2225
+ 380 2139
+ 181 2227
= 2228 761
= 2227 1
+ 181 2132
+ 406 2231
+ 380 2138
+ 413 2233
= 2234 472
= 2233 1
+ 181 2131
+ 409 2237
+ 380 2137
+ 458 2239
= 2240 537
= 2239 1
+ 181 2130
+ 411 2243
+ 380 2136
+ 459 2245
= 2246 593
= 2245 1
+ 181 186
+ 412 2249
+ 380 383
+ 460 2251
= 2252 595
= 2251 1
+ 181 185
+ 184 2255
+ 380 382
+ 199 2257
= 2258 759
+ 1 380
= 2182 2260
spec 15 181 218
spec 2261 185 2262
refl 2256
law 2264
subst 2259 2255 439 2263 2265
+ 380 759
+ 199 2182
= 2267 2268
* 168 162
+ 2270 8
+ 2270 1
+ 5 2272
= 2271 2273
all 2274
spec 34 181 218
spec 2275 184 2276
spec 2269 185 2277
subst 2254 2256 2142 2266 2278
refl 2250
law 2280
subst 2253 2249 2142 2279 2281
+ 380 595
+ 460 2182
= 2283 2284
spec 2275 412 2276
spec 2285 186 2286
subst 2248 2250 2143 2282 2287
refl 2244
law 2289
subst 2247 2243 2143 2288 2290
+ 380 593
+ 459 2182
= 2292 2293
spec 2275 411 2276
spec 2294 2130 2295
subst 2242 2244 2144 2291 2296
refl 2238
law 2298
subst 2241 2237 2144 2297 2299
+ 380 537
+ 458 2182
= 2301 2302
spec 2275 409 2276
spec 2303 2131 2304
subst 2236 2238 2145 2300 2305
refl 2232
law 2307
subst 2235 2231 2145 2306 2308
+ 380 472
+ 413 2182
= 2310 2311
spec 2275 406 2276
spec 2312 2132 2313
subst 2230 2232 2146 2309 2314
refl 2226
law 2316
subst 2229 2225 2146 2315 2317
+ 2135 1
+ 181 2182
= 2319 2320
+ 1995 1
= 2322 2181
all 2323
spec 23 182 218
spec 2324 181 2325
spec 2321 2133 2326
subst 2141 2226 2147 2318 2327
subst 2141 2147 445 2224 2328
+ 2129 196
+ 2135 387
= 2331 2319
= 387 1
+ 411 412
+ 409 2334
+ 406 2335
+ 186 2336
+ 459 460
+ 458 2338
+ 413 2339
+ 383 2340
= 2341 1
+ 412 185
+ 411 2343
+ 409 2344
+ 406 2345
+ 184 2346
+ 460 382
+ 459 2348
+ 458 2349
+ 413 2350
+ 199 2351
= 2352 1
+ 184 2345
+ 406 2354
+ 199 2350
+ 413 2356
= 2357 472
= 2356 1
+ 184 2344
+ 409 2360
+ 199 2349
+ 458 2362
= 2363 537
= 2362 1
+ 184 2343
+ 411 2366
+ 199 2348
+ 459 2368
= 2369 593
+ 199 595
+ 460 759
= 2371 2372
+ 365 8
+ 5 986
= 2374 2375
all 2376
spec 34 184 218
spec 2377 412 2378
spec 2373 185 2379
refl 2367
law 2381
subst 2370 2366 2130 2380 2382
+ 199 593
+ 459 759
= 2384 2385
spec 2377 411 2378
spec 2386 2343 2387
subst 2365 2367 2131 2383 2388
refl 2361
law 2390
subst 2364 2360 2131 2389 2391
+ 199 537
+ 458 759
= 2393 2394
spec 2377 409 2378
spec 2395 2344 2396
subst 2359 2361 2132 2392 2397
refl 2355
law 2399
subst 2358 2354 2132 2398 2400
+ 199 472
+ 413 759
= 2402 2403
spec 2377 406 2378
spec 2404 2345 2405
subst 2353 2355 2133 2401 2406
+ 185 2336
+ 184 2408
+ 382 2340
+ 199 2410
= 2411 759
= 2410 1
+ 185 2335
+ 406 2414
+ 382 2339
+ 413 2416
= 2417 472
= 2416 1
+ 185 2334
+ 409 2420
+ 382 2338
+ 458 2422
= 2423 537
= 2422 1
+ 185 412
+ 411 2426
+ 382 460
+ 459 2428
= 2429 593
+ 1 382
= 877 2431
spec 15 185 218
spec 2432 412 2433
refl 2427
law 2435
subst 2430 2426 2343 2434 2436
+ 382 593
+ 459 877
= 2438 2439
+ 1970 8
+ 1970 1
+ 5 2442
= 2441 2443
all 2444
spec 34 185 218
spec 2445 411 2446
spec 2440 412 2447
subst 2425 2427 2344 2437 2448
refl 2421
law 2450
subst 2424 2420 2344 2449 2451
+ 382 537
+ 458 877
= 2453 2454
spec 2445 409 2446
spec 2455 2334 2456
subst 2419 2421 2345 2452 2457
refl 2415
law 2459
subst 2418 2414 2345 2458 2460
+ 382 472
+ 413 877
= 2462 2463
spec 2445 406 2446
spec 2464 2335 2465
subst 2413 2415 2346 2461 2466
refl 2409
law 2468
subst 2412 2408 2346 2467 2469
+ 383 1
+ 199 877
= 2471 2472
+ 2018 1
= 2474 2374
all 2475
spec 23 184 218
spec 2476 185 2477
spec 2473 2336 2478
subst 2342 2409 2347 2470 2479
subst 2342 2347 2133 2407 2480
= 387 2471
= 386 1
+ 406 409
+ 2334 2484
+ 413 458
+ 2338 2486
= 2487 1
+ 409 412
+ 406 2489
+ 411 2490
+ 458 460
+ 413 2492
+ 459 2493
= 2494 1
+ 411 2489
+ 406 2496
+ 459 2492
+ 413 2498
= 2499 472
+ 459 537
+ 458 593
= 2501 2502
+ 2067 8
+ 2067 1
+ 5 2505
= 2504 2506
all 2507
spec 34 411 218
spec 2508 409 2509
spec 2503 412 2510
refl 2497
law 2512
subst 2500 2496 2335 2511 2513
+ 459 472
+ 413 593
= 2515 2516
spec 2508 406 2509
spec 2517 2489 2518
subst 2495 2497 2336 2514 2519
+ 412 2484
+ 411 2521
+ 460 2486
+ 459 2523
= 2524 593
= 2523 1
+ 412 409
+ 406 2527
+ 460 458
+ 413 2529
= 2530 472
+ 1 460
= 595 2532
spec 15 412 218
spec 2533 409 2534
refl 2528
law 2536
subst 2531 2527 2489 2535 2537
+ 460 472
+ 413 595
= 2539 2540
+ 2042 8
+ 2042 1
+ 5 2543
= 2542 2544
all 2545
spec 34 412 218
spec 2546 406 2547
spec 2541 409 2548
subst 2526 2528 2490 2538 2549
refl 2522
law 2551
subst 2525 2521 2490 2550 2552
+ 2338 1
+ 459 595
= 2554 2555
+ 2068 1
= 2557 2504
all 2558
spec 23 411 218
spec 2559 412 2560
spec 2556 2484 2561
subst 2488 2522 2491 2553 2562
subst 2488 2491 2336 2520 2563
+ 2334 194
+ 2338 385
= 2566 2554
= 385 1
* 1713 1
* 1715 5
= 2570 1
* 192 1
+ 2572 1813
* 369 5
+ 1719 2574
= 2575 1
+ 406 1813
+ 413 2574
= 2578 472
= 2574 1
* 125 1596
* 159 1643
= 2582 1
* 147 162
spec 1588 162 1590
* 1592 162
* 1594 219
= 2587 1655
refl 2586
law 2589
subst 2588 1592 147 1601 2590
= 1 2587
spec 1608 162 1615
subst 2592 2586 2581 2593 2590
subst 2583 2586 2584 2591 2594
subst 2583 2584 409 2585 2595
* 159 224
= 2597 1586
refl 1814
law 2599
subst 2598 163 1596 1679 2600
spec 1767 1 1768
subst 2580 1814 2581 2601 2602
subst 2580 2581 409 2596 2603
refl 2577
law 2605
subst 2579 1813 409 2604 2606
+ 1 2574
= 2575 2608
= 1719 1
* 17 1578
= 1729 1
* 145 160
spec 1649 160 1650
* 67 160
= 1741 1596
refl 2615
law 2617
subst 2616 67 145 1659 2618
= 1 1741
spec 1666 160 1669
subst 2620 2615 2611 2621 2618
subst 2612 2615 2613 2619 2622
subst 2612 2613 406 2614 2623
* 17 170
= 1758 1592
refl 2625
law 2627
subst 2626 170 1578 1625 2628
spec 1815 1 1816
subst 2610 2625 2611 2629 2630
subst 2610 2611 406 2624 2631
refl 2573
law 2633
subst 2609 2572 406 2632 2634
subst 2576 2577 2484 2607 2635
spec 1826 1 1833
subst 2571 2573 2484 2636 2637
= 385 61
refl 194
law 2640
subst 2639 193 1713 1841 2641
subst 2568 2569 2484 2638 2642
refl 2565
law 2644
subst 2567 194 2484 2643 2645
+ 1 385
= 386 2647
= 384 1
* 187 5
* 188 5
+ 2650 2651
* 372 17
* 373 17
+ 2653 2654
= 2655 1
+ 411 2651
+ 459 2654
= 2658 593
= 2654 1
* 125 1778
* 159 187
= 2662 1
* 144 160
spec 1736 160 1739
* 1653 160
* 1742 162
= 2667 1596
refl 2666
law 2669
subst 2668 1653 144 1745 2670
= 1 2667
spec 1752 160 1753
subst 2672 2666 2661 2673 2670
subst 2663 2666 2664 2671 2674
subst 2663 2664 412 2665 2675
* 125 161
* 159 251
= 2678 1586
refl 2677
law 2680
subst 2679 161 1778 1809 2681
spec 1631 5 1632
subst 2660 2677 2661 2682 2683
subst 2660 2661 412 2676 2684
refl 2657
law 2686
subst 2659 2651 412 2685 2687
+ 1 2654
= 2655 2689
= 2653 1
* 17 1580
* 125 1730
= 2693 1
* 148 162
spec 1786 162 1787
* 66 162
* 1790 219
= 2698 1655
refl 2697
law 2700
subst 2699 66 148 1793 2701
= 1 2698
spec 1800 162 1801
subst 2703 2697 2692 2704 2701
subst 2694 2697 2695 2702 2705
subst 2694 2695 411 2696 2706
* 17 169
* 125 255
= 2709 1592
refl 2708
law 2711
subst 2710 169 1580 1761 2712
spec 1685 5 1686
subst 2691 2708 2692 2713 2714
subst 2691 2692 411 2707 2715
refl 2652
law 2717
subst 2690 2650 411 2716 2718
subst 2656 2657 2334 2688 2719
spec 1696 5 1704
subst 2649 2652 2334 2720 2721
refl 195
law 2723
subst 2648 190 2334 2722 2724
subst 2483 2565 2485 2646 2725
subst 2483 2485 2336 2564 2726
refl 196
law 2728
subst 2482 195 2336 2727 2729
subst 2333 2337 2133 2481 2730
refl 2330
law 2732
subst 2332 196 2133 2731 2733
+ 1 387
= 388 2735
spec 2261 182 2262
refl 197
law 2738
subst 2736 183 2129 2737 2739
subst 2128 2330 2134 2734 2740
subst 2128 2134 445 2329 2741
refl 321
law 2743
subst 2127 197 445 2742 2744
subst 1875 1876 445 2126 2745
subst 1874 321 445 2746 401
subst 1160 1164 1161 1872 2747
subst 1160 1161 445 1163 2748
refl 1157
law 2750
subst 1159 323 445 2749 2751
+ 1 398
= 429 2753
= 338 1
+ 413 432
+ 408 2756
+ 202 198
+ 410 2758
+ 407 2759
+ 2757 2760
+ 450 451
+ 448 2762
+ 201 188
+ 449 2764
+ 447 2765
+ 2763 2766
= 2767 1
+ 407 436
+ 408 2769
+ 448 474
+ 447 496
= 2771 2772
spec 505 407 506
spec 2773 436 2774
+ 2756 2760
+ 408 2776
+ 2762 2766
+ 448 2778
= 2779 496
= 2778 1
+ 410 434
+ 407 2782
+ 413 2783
+ 449 453
+ 447 2785
+ 450 2786
= 2787 1
+ 413 2782
+ 407 2789
+ 450 2785
+ 447 2791
= 2792 474
+ 450 539
= 2794 1557
spec 606 410 607
spec 2795 434 2796
refl 2790
law 2798
subst 2793 2789 436 2797 2799
spec 1549 2782 1550
subst 2788 2790 2769 2800 2801
+ 432 2760
+ 413 2803
+ 451 2766
+ 450 2805
= 2806 597
= 2805 1
+ 202 200
+ 410 2809
+ 407 2810
+ 201 2811
+ 201 366
+ 449 2813
+ 447 2814
+ 367 2815
= 2816 1
+ 201 2810
+ 407 2818
+ 367 2814
+ 447 2820
= 2821 474
= 2820 1
+ 201 2809
+ 410 2824
+ 367 2813
+ 449 2826
= 2827 539
= 2826 1
+ 201 200
+ 202 2830
+ 367 366
+ 201 2832
= 2833 672
+ 367 763
+ 188 676
= 2835 2836
spec 886 198 887
spec 2837 199 2838
refl 2831
law 2840
subst 2834 2830 433 2839 2841
+ 367 672
= 2843 1488
spec 886 202 887
spec 2844 200 2845
subst 2829 2831 434 2842 2846
refl 2825
law 2848
subst 2828 2824 434 2847 2849
spec 1462 2809 1463
subst 2823 2825 2782 2850 2851
refl 2819
law 2853
subst 2822 2818 2782 2852 2854
spec 1480 2810 1481
subst 2817 2819 2783 2855 2856
+ 199 2760
+ 201 2858
+ 365 2766
+ 367 2860
= 2861 676
= 2860 1
+ 199 2759
+ 407 2864
+ 365 2765
+ 447 2866
= 2867 474
= 2866 1
+ 199 2758
+ 410 2870
+ 365 2764
+ 449 2872
= 2873 539
= 2872 1
+ 199 198
+ 202 2876
+ 365 188
+ 201 2878
= 2879 672
spec 1301 198 1302
refl 2877
law 2882
subst 2880 2876 200 2881 2883
spec 1309 198 1310
subst 2875 2877 2809 2884 2885
refl 2871
law 2887
subst 2874 2870 2809 2886 2888
spec 1327 2758 1328
subst 2869 2871 2810 2889 2890
refl 2865
law 2892
subst 2868 2864 2810 2891 2893
spec 1345 2759 1346
subst 2863 2865 2811 2894 2895
refl 2859
law 2897
subst 2862 2858 2811 2896 2898
spec 1057 2760 1063
subst 2808 2859 2812 2899 2900
subst 2808 2812 2783 2857 2901
refl 2804
law 2903
subst 2807 2803 2783 2902 2904
+ 2762 1
+ 450 1055
= 2906 2907
spec 1106 432 1107
spec 2908 2760 2909
subst 2781 2804 2784 2905 2910
subst 2781 2784 2769 2802 2911
refl 2777
law 2913
subst 2780 2776 2769 2912 2914
+ 2763 1
+ 448 2906
= 2916 2917
spec 1136 2756 1137
spec 2918 2760 2919
subst 2768 2777 2770 2915 2920
subst 2768 2770 438 2775 2921
+ 2757 271
+ 2763 286
= 2924 2916
= 286 1
+ 159 158
+ 1778 2927
+ 1596 2928
* 2929 17
+ 168 160
+ 187 2931
+ 1643 2932
* 2933 125
= 2934 1
* 1596 17
* 2928 17
+ 2936 2937
* 1643 125
* 2932 125
+ 2939 2940
= 2941 1
+ 407 2937
+ 447 2940
= 2944 474
= 2940 1
* 1778 17
* 2927 17
+ 2947 2948
* 187 125
* 2931 125
+ 2950 2951
= 2952 1
+ 410 2948
+ 449 2951
= 2955 539
= 2951 1
* 158 17
+ 1742 2958
* 168 125
* 160 125
+ 2960 2961
= 2962 1
+ 202 2958
+ 201 2961
= 2965 672
= 170 1578
spec 63 158 218
spec 2967 17 2968
refl 2964
law 2970
subst 2966 2958 198 2969 2971
+ 1 2961
= 2962 2973
* 168 1
* 1 168
= 2975 2976
spec 63 159 218
spec 2977 17 2978
refl 2959
law 2980
subst 2974 1742 202 2979 2981
subst 2963 2964 2758 2972 2982
* 2931 1
+ 2975 170
= 2984 2985
+ 167 5
* 2987 1
* 167 1
+ 2989 56
= 2988 2990
all 2991
spec 77 159 218
spec 2992 158 2993
spec 2986 17 2994
subst 2957 2959 2758 2983 2995
refl 2954
law 2997
subst 2956 2948 2758 2996 2998
+ 1 2951
= 2952 3000
= 2950 1
* 160 17
* 5 3003
* 162 125
* 17 3005
= 3006 67
spec 1623 17 1624
refl 3004
law 3009
subst 3007 3003 192 3008 3010
= 1567 1674
spec 1737 160 1738
spec 3012 17 3013
subst 3002 3004 410 3011 3014
refl 2949
law 3016
subst 3001 2947 410 3015 3017
subst 2953 2954 2759 2999 3018
* 2932 1
+ 1567 2984
= 3020 3021
+ 372 5
* 3023 1
+ 1683 56
= 3024 3025
all 3026
spec 77 1778 218
spec 3027 2927 3028
spec 3022 17 3029
subst 2946 2949 2759 3019 3030
refl 2943
law 3032
subst 2945 2937 2759 3031 3033
+ 1 2940
= 2941 3035
= 2939 1
* 1 251
* 5 343
= 3039 56
spec 1677 17 1678
refl 3038
law 3042
subst 3040 251 187 3041 3043
* 1643 1
* 5 220
= 3045 3046
spec 82 162 1589
spec 3047 17 3048
subst 3037 3038 407 3044 3049
refl 2938
law 3051
subst 3036 2936 407 3050 3052
subst 2942 2943 2760 3034 3053
* 2933 1
+ 3045 3020
= 3055 3056
* 17 235
+ 3058 5
* 3059 1
* 3058 1
+ 3061 56
= 3060 3062
all 3063
spec 77 1596 218
spec 3064 2928 3065
spec 3057 17 3066
subst 2935 2938 2760 3054 3067
* 2929 267
* 2933 265
= 3070 3055
add0 17
law 3072
refl 3069
law 3074
subst 3071 267 17 3073 3075
= 286 283
+ 1778 159
+ 1596 3078
+ 158 3079
+ 187 168
+ 1643 3081
+ 160 3082
= 3083 1
+ 158 3078
+ 1596 3085
+ 160 3081
+ 1643 3087
+ 1643 1
= 3088 3089
= 3087 1
+ 158 159
+ 1778 3092
+ 160 168
+ 187 3094
+ 187 1
= 3095 3096
+ 160 1
+ 1 160
= 3098 3099
spec 15 158 218
spec 3100 159 3101
refl 3093
law 3103
subst 3097 3092 2927 3102 3104
+ 160 3096
+ 187 3098
= 3106 3107
+ 162 8
+ 162 1
+ 5 3110
= 3109 3111
all 3112
spec 34 158 218
spec 3113 1778 3114
spec 3108 159 3115
subst 3091 3093 2928 3105 3116
refl 3086
law 3118
subst 3090 3085 2928 3117 3119
+ 160 3089
+ 1643 3098
= 3121 3122
spec 3113 1596 3114
spec 3123 3078 3124
subst 3084 3086 2929 3120 3125
= 281 3098
= 280 1
+ 1596 1778
+ 159 3129
+ 1643 187
+ 168 3131
= 3132 1
+ 159 1778
+ 1596 3134
+ 168 187
+ 1643 3136
= 3137 3089
+ 168 1
+ 1 168
= 3139 3140
spec 15 159 218
spec 3141 1778 3142
refl 3135
law 3144
subst 3138 3134 3078 3143 3145
+ 168 3089
+ 1643 3139
= 3147 3148
+ 167 8
+ 167 1
+ 5 3151
= 3150 3152
all 3153
spec 34 159 218
spec 3154 1596 3155
spec 3149 1778 3156
subst 3133 3135 3079 3146 3157
= 280 3139
= 279 1
+ 1778 1596
+ 1 187
= 3096 3162
spec 15 1778 218
spec 3163 1596 3164
+ 1778 163
+ 187 224
= 3167 3096
refl 3166
law 3169
subst 3168 163 1596 1679 3170
+ 1 224
= 279 3172
refl 164
law 3174
subst 3173 161 1778 1809 3175
subst 3160 3166 3161 3171 3176
subst 3160 3161 3129 3165 3177
refl 165
law 3179
subst 3159 164 3129 3178 3180
subst 3128 3130 3079 3158 3181
refl 166
law 3183
subst 3127 165 3079 3182 3184
subst 289 3080 2929 3126 3185
refl 271
law 3187
subst 3077 166 2929 3186 3188
subst 2926 3069 2930 3076 3189
subst 2926 2930 2760 3068 3190
refl 2923
law 3192
subst 2925 271 2760 3191 3193
+ 1 286
= 338 3195
= 337 1
+ 168 167
+ 1580 3198
+ 1578 3199
* 3200 125
+ 167 158
+ 1730 3202
+ 1580 3203
* 3204 159
= 3205 1
* 1578 125
* 3199 125
+ 3207 3208
* 1580 159
* 3203 159
+ 3210 3211
= 3212 1
+ 408 3208
+ 448 3211
= 3215 496
= 3211 1
* 1580 125
* 3198 125
+ 3218 3219
* 1730 159
* 3202 159
+ 3221 3222
= 3223 1
+ 413 3219
+ 450 3222
= 3226 597
= 3222 1
* 167 125
+ 2960 3229
* 167 159
* 158 159
+ 3231 3232
= 3233 1
+ 201 3229
+ 367 3232
= 3236 676
* 158 1
* 1 158
= 3238 3239
spec 63 167 218
spec 3240 125 3241
refl 3235
law 3243
subst 3237 3229 199 3242 3244
+ 1 3232
= 3233 3246
* 1 167
= 2989 3248
spec 63 168 218
spec 3249 125 3250
refl 3230
law 3252
subst 3247 2960 201 3251 3253
subst 3234 3235 432 3245 3254
* 3202 1
+ 2989 3238
= 3256 3257
+ 158 5
* 3259 1
+ 3238 56
= 3260 3261
all 3262
spec 77 168 218
spec 3263 167 3264
spec 3258 125 3265
subst 3228 3230 432 3255 3266
refl 3225
law 3268
subst 3227 3219 432 3267 3269
+ 1 3222
= 3223 3271
= 3221 1
* 5 3005
* 219 159
* 17 3275
= 3276 67
spec 1677 125 1678
refl 3274
law 3279
subst 3277 3005 191 3278 3280
* 1730 1
* 17 220
= 3282 3283
spec 1737 162 1738
spec 3284 125 3285
subst 3273 3274 413 3281 3286
refl 3220
law 3288
subst 3272 3218 413 3287 3289
subst 3224 3225 2756 3270 3290
* 3203 1
+ 3282 3256
= 3292 3293
* 125 235
+ 3295 5
* 3296 1
* 3295 1
+ 3298 56
= 3297 3299
all 3300
spec 77 1580 218
spec 3301 3198 3302
spec 3294 125 3303
subst 3217 3220 2756 3291 3304
refl 3214
law 3306
subst 3216 3208 2756 3305 3307
+ 1 3211
= 3212 3309
= 3210 1
* 1 2961
* 162 159
* 5 3313
= 3314 56
spec 1623 125 1624
refl 3312
law 3317
subst 3315 2961 188 3316 3318
* 1580 1
* 5 163
= 3320 3321
spec 82 160 1589
spec 3322 125 3323
subst 3311 3312 408 3319 3324
refl 3209
law 3326
subst 3310 3207 408 3325 3327
subst 3213 3214 2757 3308 3328
* 3204 1
+ 3320 3292
= 3330 3331
+ 1730 5
* 3333 1
+ 3282 56
= 3334 3335
all 3336
spec 77 1578 218
spec 3337 3199 3338
spec 3332 125 3339
subst 3206 3209 2757 3329 3340
* 3200 265
* 3204 276
= 3343 3330
add0 125
law 3345
refl 3342
law 3347
subst 3344 265 125 3346 3348
= 337 285
= 333 1
+ 1580 168
+ 1578 3352
+ 167 3353
+ 1730 167
+ 1580 3355
+ 158 3356
= 3357 1
+ 167 3352
+ 1578 3359
+ 158 3355
+ 1580 3361
+ 1580 1
= 3362 3363
= 3361 1
+ 167 168
+ 1580 3366
+ 158 167
+ 1730 3368
+ 1730 1
= 3369 3370
+ 158 1
+ 1 158
= 3372 3373
spec 15 167 218
spec 3374 168 3375
refl 3367
law 3377
subst 3371 3366 3198 3376 3378
+ 158 3370
+ 1730 3372
= 3380 3381
+ 160 8
+ 5 3098
= 3383 3384
all 3385
spec 34 167 218
spec 3386 1580 3387
spec 3382 168 3388
subst 3365 3367 3199 3379 3389
refl 3360
law 3391
subst 3364 3359 3199 3390 3392
+ 158 3363
+ 1580 3372
= 3394 3395
spec 3386 1578 3387
spec 3396 3352 3397
subst 3358 3360 3200 3393 3398
= 333 3372
= 332 1
+ 1578 1580
+ 168 3402
+ 1580 1730
+ 167 3404
= 3405 1
+ 168 1580
+ 1578 3407
+ 167 1730
+ 1580 3409
= 3410 3363
+ 1 167
= 3151 3412
spec 15 168 218
spec 3413 1580 3414
refl 3408
law 3416
subst 3411 3407 3352 3415 3417
+ 167 3363
+ 1580 3151
= 3419 3420
+ 158 8
+ 5 3372
= 3422 3423
all 3424
spec 34 168 218
spec 3425 1578 3426
spec 3421 1580 3427
subst 3406 3408 3353 3418 3428
= 332 3151
= 331 1
+ 1580 1578
+ 1 1730
= 3370 3433
spec 15 1580 218
spec 3434 1578 3435
+ 1580 170
+ 1730 169
= 3438 3370
refl 3437
law 3440
subst 3439 170 1578 1625 3441
+ 1 169
= 331 3443
refl 171
law 3445
subst 3444 169 1580 1761 3446
subst 3431 3437 3432 3442 3447
subst 3431 3432 3402 3436 3448
refl 172
law 3450
subst 3430 171 3402 3449 3451
subst 3401 3403 3353 3429 3452
refl 173
law 3454
subst 3400 172 3353 3453 3455
subst 3351 3354 3200 3399 3456
refl 270
law 3458
subst 3350 173 3200 3457 3459
subst 3197 3342 3201 3349 3460
subst 3197 3201 2757 3341 3461
refl 272
law 3463
subst 3196 270 2757 3462 3464
subst 2755 2923 2761 3194 3465
subst 2755 2761 438 2922 3466
refl 393
law 3468
subst 2754 272 438 3467 3469
subst 431 1157 446 2752 3470
subst 431 446 428 1156 3471
subst 430 393 428 3472 3469
+ 445 438
+ 467 457
= 3475 1
+ 444 438
+ 406 3477
+ 466 457
+ 413 3479
= 3480 472
= 3479 1
+ 408 424
+ 407 3483
+ 409 3484
+ 449 527
+ 448 3486
+ 447 3487
+ 458 3488
= 3489 1
+ 409 3483
+ 407 3491
+ 458 3487
+ 447 3493
= 3494 474
+ 458 496
+ 448 537
= 3496 3497
+ 2092 8
+ 2092 1
+ 5 3500
= 3499 3501
all 3502
spec 34 409 218
spec 3503 408 3504
spec 3498 424 3505
refl 3492
law 3507
subst 3495 3491 426 3506 3508
+ 458 474
+ 447 537
= 3510 3511
spec 3503 407 3504
spec 3512 3483 3513
subst 3490 3492 427 3509 3514
+ 443 438
+ 409 3516
+ 465 457
+ 458 3518
= 3519 537
= 3518 1
+ 410 422
+ 408 3522
+ 407 3523
+ 411 3524
+ 449 526
+ 448 3526
+ 447 3527
+ 459 3528
= 3529 1
+ 411 3523
+ 407 3531
+ 459 3527
+ 447 3533
= 3534 474
= 3533 1
+ 411 3522
+ 408 3537
+ 459 3526
+ 448 3539
= 3540 496
+ 459 539
+ 449 593
= 3542 3543
spec 2508 410 2509
spec 3544 422 3545
refl 3538
law 3547
subst 3541 3537 424 3546 3548
+ 459 496
+ 448 593
= 3550 3551
spec 2508 408 2509
spec 3552 3522 3553
subst 3536 3538 3483 3549 3554
refl 3532
law 3556
subst 3535 3531 3483 3555 3557
+ 459 474
+ 447 593
= 3559 3560
spec 2508 407 2509
spec 3561 3523 3562
subst 3530 3532 3484 3558 3563
+ 442 438
+ 411 3565
+ 464 457
+ 459 3567
= 3568 593
= 3567 1
+ 410 421
+ 408 3571
+ 407 3572
+ 412 3573
+ 449 525
+ 448 3575
+ 447 3576
+ 460 3577
= 3578 1
+ 412 3572
+ 407 3580
+ 460 3576
+ 447 3582
= 3583 474
= 3582 1
+ 412 3571
+ 408 3586
+ 460 3575
+ 448 3588
= 3589 496
+ 460 539
+ 449 595
= 3591 3592
spec 2546 410 2547
spec 3593 421 3594
refl 3587
law 3596
subst 3590 3586 3522 3595 3597
+ 460 496
+ 448 595
= 3599 3600
spec 2546 408 2547
spec 3601 3571 3602
subst 3585 3587 3523 3598 3603
refl 3581
law 3605
subst 3584 3580 3523 3604 3606
+ 460 474
+ 447 595
= 3608 3609
spec 2546 407 2547
spec 3610 3572 3611
subst 3579 3581 3524 3607 3612
+ 441 438
+ 412 3614
+ 463 457
+ 460 3616
= 3617 595
= 3616 1
+ 202 418
+ 413 3620
+ 410 3621
+ 408 3622
+ 407 3623
+ 184 3624
+ 201 522
+ 450 3626
+ 449 3627
+ 448 3628
+ 447 3629
+ 199 3630
= 3631 1
+ 184 3623
+ 407 3633
+ 199 3629
+ 447 3635
= 3636 474
= 3635 1
+ 184 3622
+ 408 3639
+ 199 3628
+ 448 3641
= 3642 496
= 3641 1
+ 184 3621
+ 410 3645
+ 199 3627
+ 449 3647
= 3648 539
= 3647 1
+ 184 3620
+ 413 3651
+ 199 3626
+ 450 3653
= 3654 597
+ 199 672
+ 201 759
= 3656 3657
spec 2377 202 2378
spec 3658 418 3659
refl 3652
law 3661
subst 3655 3651 420 3660 3662
+ 199 597
+ 450 759
= 3664 3665
spec 2377 413 2378
spec 3666 3620 3667
subst 3650 3652 421 3663 3668
refl 3646
law 3670
subst 3649 3645 421 3669 3671
+ 199 539
+ 449 759
= 3673 3674
spec 2377 410 2378
spec 3675 3621 3676
subst 3644 3646 3571 3672 3677
refl 3640
law 3679
subst 3643 3639 3571 3678 3680
+ 199 496
+ 448 759
= 3682 3683
spec 2377 408 2378
spec 3684 3622 3685
subst 3638 3640 3572 3681 3686
refl 3634
law 3688
subst 3637 3633 3572 3687 3689
+ 199 474
+ 447 759
= 3691 3692
spec 2377 407 2378
spec 3693 3623 3694
subst 3632 3634 3573 3690 3695
+ 440 438
+ 184 3697
+ 462 457
+ 199 3699
= 3700 759
= 3699 1
+ 202 417
+ 413 3703
+ 410 3704
+ 408 3705
+ 407 3706
+ 182 3707
+ 201 521
+ 450 3709
+ 449 3710
+ 448 3711
+ 447 3712
+ 181 3713
= 3714 1
+ 182 3706
+ 407 3716
+ 181 3712
+ 447 3718
= 3719 474
= 3718 1
+ 182 3705
+ 408 3722
+ 181 3711
+ 448 3724
= 3725 496
= 3724 1
+ 182 3704
+ 410 3728
+ 181 3710
+ 449 3730
= 3731 539
= 3730 1
+ 182 3703
+ 413 3734
+ 181 3709
+ 450 3736
= 3737 597
+ 181 672
+ 201 761
= 3739 3740
spec 2185 202 2186
spec 3741 417 3742
refl 3735
law 3744
subst 3738 3734 3620 3743 3745
+ 181 597
+ 450 761
= 3747 3748
spec 2185 413 2186
spec 3749 3703 3750
subst 3733 3735 3621 3746 3751
refl 3729
law 3753
subst 3732 3728 3621 3752 3754
+ 181 539
+ 449 761
= 3756 3757
spec 2185 410 2186
spec 3758 3704 3759
subst 3727 3729 3622 3755 3760
refl 3723
law 3762
subst 3726 3722 3622 3761 3763
+ 181 496
+ 448 761
= 3765 3766
spec 2185 408 2186
spec 3767 3705 3768
subst 3721 3723 3623 3764 3769
refl 3717
law 3771
subst 3720 3716 3623 3770 3772
+ 181 474
+ 447 761
= 3774 3775
spec 2185 407 2186
spec 3776 3706 3777
subst 3715 3717 3624 3773 3778
+ 439 438
+ 182 3780
+ 461 457
+ 181 3782
= 3783 761
= 3782 1
+ 198 415
+ 202 3786
+ 413 3787
+ 410 3788
+ 408 3789
+ 407 3790
+ 185 3791
+ 188 519
+ 201 3793
+ 450 3794
+ 449 3795
+ 448 3796
+ 447 3797
+ 382 3798
= 3799 1
+ 185 3790
+ 407 3801
+ 382 3797
+ 447 3803
= 3804 474
= 3803 1
+ 185 3789
+ 408 3807
+ 382 3796
+ 448 3809
= 3810 496
= 3809 1
+ 185 3788
+ 410 3813
+ 382 3795
+ 449 3815
= 3816 539
= 3815 1
+ 185 3787
+ 413 3819
+ 382 3794
+ 450 3821
= 3822 597
= 3821 1
+ 185 3786
+ 202 3825
+ 382 3793
+ 201 3827
= 3828 672
+ 382 763
+ 188 877
= 3830 3831
spec 2445 198 2446
spec 3832 415 3833
refl 3826
law 3835
subst 3829 3825 417 3834 3836
+ 382 672
+ 201 877
= 3838 3839
spec 2445 202 2446
spec 3840 3786 3841
subst 3824 3826 3703 3837 3842
refl 3820
law 3844
subst 3823 3819 3703 3843 3845
+ 382 597
+ 450 877
= 3847 3848
spec 2445 413 2446
spec 3849 3787 3850
subst 3818 3820 3704 3846 3851
refl 3814
law 3853
subst 3817 3813 3704 3852 3854
+ 382 539
+ 449 877
= 3856 3857
spec 2445 410 2446
spec 3858 3788 3859
subst 3812 3814 3705 3855 3860
refl 3808
law 3862
subst 3811 3807 3705 3861 3863
+ 382 496
+ 448 877
= 3865 3866
spec 2445 408 2446
spec 3867 3789 3868
subst 3806 3808 3706 3864 3869
refl 3802
law 3871
subst 3805 3801 3706 3870 3872
+ 382 474
+ 447 877
= 3874 3875
spec 2445 407 2446
spec 3876 3790 3877
subst 3800 3802 3707 3873 3878
+ 181 438
+ 185 3880
+ 380 457
+ 382 3882
= 3883 877
= 3882 1
+ 181 437
+ 407 3886
+ 380 456
+ 447 3888
= 3889 474
= 3888 1
+ 181 436
+ 408 3892
+ 380 455
+ 448 3894
= 3895 496
= 3894 1
+ 181 435
+ 410 3898
+ 380 454
+ 449 3900
= 3901 539
= 3900 1
+ 181 434
+ 413 3904
+ 380 453
+ 450 3906
= 3907 597
= 3906 1
+ 181 433
+ 202 3910
+ 380 452
+ 201 3912
= 3913 672
= 3912 1
+ 181 432
+ 198 3916
+ 380 451
+ 188 3918
= 3919 763
= 3918 1
+ 181 199
+ 201 3922
+ 380 365
+ 367 3924
= 3925 676
spec 2261 199 2262
refl 3923
law 3928
subst 3926 3922 414 3927 3929
+ 380 676
+ 367 2182
= 3931 3932
spec 2275 201 2276
spec 3933 199 3934
subst 3921 3923 415 3930 3935
refl 3917
law 3937
subst 3920 3916 415 3936 3938
+ 380 763
+ 188 2182
= 3940 3941
spec 2275 198 2276
spec 3942 432 3943
subst 3915 3917 3786 3939 3944
refl 3911
law 3946
subst 3914 3910 3786 3945 3947
+ 380 672
+ 201 2182
= 3949 3950
spec 2275 202 2276
spec 3951 433 3952
subst 3909 3911 3787 3948 3953
refl 3905
law 3955
subst 3908 3904 3787 3954 3956
+ 380 597
+ 450 2182
= 3958 3959
spec 2275 413 2276
spec 3960 434 3961
subst 3903 3905 3788 3957 3962
refl 3899
law 3964
subst 3902 3898 3788 3963 3965
+ 380 539
+ 449 2182
= 3967 3968
spec 2275 410 2276
spec 3969 435 3970
subst 3897 3899 3789 3966 3971
refl 3893
law 3973
subst 3896 3892 3789 3972 3974
+ 380 496
+ 448 2182
= 3976 3977
spec 2275 408 2276
spec 3978 436 3979
subst 3891 3893 3790 3975 3980
refl 3887
law 3982
subst 3890 3886 3790 3981 3983
+ 380 474
+ 447 2182
= 3985 3986
spec 2275 407 2276
spec 3987 437 3988
subst 3885 3887 3791 3984 3989
refl 3881
law 3991
subst 3884 3880 3791 3990 3992
+ 461 1
+ 382 2182
= 3994 3995
+ 1971 1
= 3997 2441
all 3998
spec 23 185 218
spec 3999 181 4000
spec 3996 438 4001
subst 3785 3881 3792 3993 4002
subst 3785 3792 3707 3879 4003
refl 3781
law 4005
subst 3784 3780 3707 4004 4006
+ 462 1
+ 181 3994
= 4008 4009
spec 2324 439 2325
spec 4010 438 4011
subst 3702 3781 3708 4007 4012
subst 3702 3708 3624 3779 4013
refl 3698
law 4015
subst 3701 3697 3624 4014 4016
+ 463 1
+ 199 4008
= 4018 4019
spec 2476 440 2477
spec 4020 438 4021
subst 3619 3698 3625 4017 4022
subst 3619 3625 3573 3696 4023
refl 3615
law 4025
subst 3618 3614 3573 4024 4026
+ 464 1
+ 460 4018
= 4028 4029
+ 2043 1
= 4031 2542
all 4032
spec 23 412 218
spec 4033 441 4034
spec 4030 438 4035
subst 3570 3615 3574 4027 4036
subst 3570 3574 3524 3613 4037
refl 3566
law 4039
subst 3569 3565 3524 4038 4040
+ 465 1
+ 459 4028
= 4042 4043
spec 2559 442 2560
spec 4044 438 4045
subst 3521 3566 3525 4041 4046
subst 3521 3525 3484 3564 4047
refl 3517
law 4049
subst 3520 3516 3484 4048 4050
+ 466 1
+ 458 4042
= 4052 4053
+ 2093 1
= 4055 3499
all 4056
spec 23 409 218
spec 4057 443 4058
spec 4054 438 4059
subst 3482 3517 3485 4051 4060
subst 3482 3485 427 3515 4061
refl 3478
law 4063
subst 3481 3477 427 4062 4064
+ 413 4052
= 1166 4066
+ 2117 1
+ 450 8
= 4068 4069
all 4070
spec 23 406 218
spec 4071 444 4072
spec 4067 438 4073
subst 3476 3478 428 4065 4074
+ 445 326
+ 467 390
= 4077 1166
= 390 1
+ 438 0
add0 438
law 4081
+ 438 325
+ 457 389
= 4084 1145
= 389 1
* 445 0
mul0 445
law 4088
= 389 1172
refl 325
law 4091
subst 4090 197 445 2742 4092
subst 4086 4087 0 4089 4093
refl 4083
law 4095
subst 4085 325 0 4094 4096
+ 1 389
= 390 4098
= 379 1
* 438 51
* 457 51
= 4102 1
* 407 51
* 437 51
+ 4104 4105
* 447 51
* 456 51
+ 4107 4108
= 4109 1
+ 407 4105
+ 447 4108
= 4112 474
= 4108 1
* 408 51
* 436 51
+ 4115 4116
* 448 51
* 455 51
+ 4118 4119
= 4120 1
+ 408 4116
+ 448 4119
= 4123 496
= 4119 1
* 410 51
* 435 51
+ 4126 4127
* 449 51
* 454 51
+ 4129 4130
= 4131 1
+ 410 4127
+ 449 4130
= 4134 539
= 4130 1
* 434 51
+ 1882 4137
* 450 51
* 453 51
+ 4139 4140
= 4141 1
+ 413 4137
+ 450 4140
= 4144 597
= 4140 1
* 202 51
* 433 51
+ 4147 4148
* 201 51
* 452 51
+ 4150 4151
= 4152 1
+ 202 4148
+ 201 4151
= 4155 672
= 4151 1
* 198 51
* 432 51
+ 4158 4159
* 188 51
* 451 51
+ 4161 4162
= 4163 1
+ 198 4159
+ 188 4162
= 4166 763
= 4162 1
+ 4150 1926
* 367 51
* 365 51
+ 4170 4171
= 4172 1
+ 201 1926
+ 367 4171
= 4175 676
spec 53 199 218
refl 4174
law 4178
subst 4176 1926 199 4177 4179
+ 1 4171
= 4172 4181
spec 53 201 218
refl 4169
law 4184
subst 4182 4150 201 4183 4185
subst 4173 4174 432 4180 4186
* 451 1
* 367 1
+ 4189 2020
= 4188 4190
* 1058 1
* 881 1
+ 4193 56
= 4192 4194
all 4195
spec 77 201 218
spec 4196 199 4197
spec 4191 51 4198
subst 4168 4169 432 4187 4199
refl 4165
law 4201
subst 4167 4159 432 4200 4202
+ 1 4162
= 4163 4204
spec 53 198 218
refl 4160
law 4207
subst 4205 4158 198 4206 4208
subst 4164 4165 433 4203 4209
* 452 1
+ 1568 4188
= 4211 4212
* 1073 1
+ 1629 56
= 4214 4215
all 4216
spec 77 198 218
spec 4217 432 4218
spec 4213 51 4219
subst 4157 4160 433 4210 4220
refl 4154
law 4222
subst 4156 4148 433 4221 4223
+ 1 4151
= 4152 4225
spec 53 202 218
refl 4149
law 4228
subst 4226 4147 202 4227 4229
subst 4153 4154 434 4224 4230
* 453 1
* 201 1
+ 4233 4211
= 4232 4234
* 1088 1
+ 4189 56
= 4236 4237
all 4238
spec 77 202 218
spec 4239 433 4240
spec 4235 51 4241
subst 4146 4149 434 4231 4242
refl 4143
law 4244
subst 4145 4137 434 4243 4245
+ 1 4140
= 4141 4247
spec 53 413 218
refl 4138
law 4250
subst 4248 1882 413 4249 4251
subst 4142 4143 435 4246 4252
* 454 1
+ 2119 4232
= 4254 4255
* 1103 1
* 601 1
+ 4258 56
= 4257 4259
all 4260
spec 77 413 218
spec 4261 434 4262
spec 4256 51 4263
subst 4136 4138 435 4253 4264
refl 4133
law 4266
subst 4135 4127 435 4265 4267
+ 1 4130
= 4131 4269
spec 53 410 218
refl 4128
law 4272
subst 4270 4126 410 4271 4273
subst 4132 4133 436 4268 4274
* 455 1
* 449 1
+ 4277 4254
= 4276 4278
* 1118 1
* 542 1
+ 4281 56
= 4280 4282
all 4283
spec 77 410 218
spec 4284 435 4285
spec 4279 51 4286
subst 4125 4128 436 4275 4287
refl 4122
law 4289
subst 4124 4116 436 4288 4290
+ 1 4119
= 4120 4292
spec 53 408 218
refl 4117
law 4295
subst 4293 4115 408 4294 4296
subst 4121 4122 437 4291 4297
* 456 1
* 448 1
+ 4300 4276
= 4299 4301
* 1133 1
* 500 1
+ 4304 56
= 4303 4305
all 4306
spec 77 408 218
spec 4307 436 4308
spec 4302 51 4309
subst 4114 4117 437 4298 4310
refl 4111
law 4312
subst 4113 4105 437 4311 4313
+ 1 4108
= 4109 4315
spec 53 407 218
refl 4106
law 4318
subst 4316 4104 407 4317 4319
subst 4110 4111 438 4314 4320
* 457 1
* 447 1
+ 4323 4299
= 4322 4324
* 1148 1
* 478 1
+ 4327 56
= 4326 4328
all 4329
spec 77 407 218
spec 4330 437 4331
spec 4325 51 4332
subst 4103 4106 438 4321 4333
= 379 52
refl 324
law 4336
subst 4335 208 438 1865 4337
subst 4100 4101 438 4334 4338
refl 326
law 4340
subst 4099 324 438 4339 4341
subst 4079 4083 4080 4097 4342
subst 4079 4080 438 4082 4343
refl 4076
law 4345
subst 4078 326 438 4344 4346
+ 1 390
= 391 4348
= 335 1
+ 412 439
+ 409 4351
+ 184 182
+ 411 4353
+ 406 4354
+ 4352 4355
+ 460 461
+ 458 4357
+ 459 414
+ 413 4359
+ 4358 4360
= 4361 1
+ 406 443
+ 409 4363
+ 458 472
+ 413 537
= 4365 4366
spec 3503 406 3504
spec 4367 443 4368
+ 4351 4355
+ 409 4370
+ 4357 4360
+ 458 4372
= 4373 537
= 4372 1
+ 411 441
+ 406 4376
+ 412 4377
+ 459 463
+ 413 4379
+ 460 4380
= 4381 1
+ 412 4376
+ 406 4383
+ 460 4379
+ 413 4385
= 4386 472
+ 460 593
= 4388 2555
spec 2546 411 2547
spec 4389 441 4390
refl 4384
law 4392
subst 4387 4383 443 4391 4393
spec 2541 4376 2548
subst 4382 4384 4363 4394 4395
+ 439 4355
+ 412 4397
+ 461 4360
+ 460 4399
= 4400 595
= 4399 1
+ 184 2129
+ 411 4403
+ 406 4404
+ 185 4405
+ 199 2135
+ 459 4407
+ 413 4408
+ 382 4409
= 4410 1
+ 185 4404
+ 406 4412
+ 382 4408
+ 413 4414
= 4415 472
= 4414 1
+ 185 4403
+ 411 4418
+ 382 4407
+ 459 4420
= 4421 593
= 4420 1
+ 185 2129
+ 184 4424
+ 382 2135
+ 199 4426
= 4427 759
+ 382 761
+ 181 877
= 4429 4430
spec 2445 182 2446
spec 4431 181 4432
refl 4425
law 4434
subst 4428 4424 440 4433 4435
+ 382 759
= 4437 2472
spec 2445 184 2446
spec 4438 2129 4439
subst 4423 4425 441 4436 4440
refl 4419
law 4442
subst 4422 4418 441 4441 4443
spec 2440 4403 2447
subst 4417 4419 4376 4444 4445
refl 4413
law 4447
subst 4416 4412 4376 4446 4448
spec 2464 4404 2465
subst 4411 4413 4377 4449 4450
+ 181 4355
+ 185 4452
+ 380 4360
+ 382 4454
= 4455 877
= 4454 1
+ 181 4354
+ 406 4458
+ 380 4359
+ 413 4460
= 4461 472
= 4460 1
+ 181 4353
+ 411 4464
+ 380 414
+ 459 4466
= 4467 593
= 4466 1
+ 184 183
+ 199 381
= 4471 759
refl 4470
law 4473
subst 4472 183 2129 2737 4474
spec 2269 182 2277
subst 4469 4470 4403 4475 4476
refl 4465
law 4478
subst 4468 4464 4403 4477 4479
spec 2294 4353 2295
subst 4463 4465 4404 4480 4481
refl 4459
law 4483
subst 4462 4458 4404 4482 4484
spec 2312 4354 2313
subst 4457 4459 4405 4485 4486
refl 4453
law 4488
subst 4456 4452 4405 4487 4489
spec 3996 4355 4001
subst 4402 4453 4406 4490 4491
subst 4402 4406 4377 4451 4492
refl 4398
law 4494
subst 4401 4397 4377 4493 4495
+ 4357 1
+ 460 3994
= 4497 4498
spec 4033 439 4034
spec 4499 4355 4500
subst 4375 4398 4378 4496 4501
subst 4375 4378 4363 4396 4502
refl 4371
law 4504
subst 4374 4370 4363 4503 4505
+ 4358 1
+ 458 4497
= 4507 4508
spec 4057 4351 4058
spec 4509 4355 4510
subst 4362 4371 4364 4506 4511
subst 4362 4364 445 4369 4512
+ 4352 268
+ 4358 334
= 4515 4507
= 334 1
* 3200 17
* 3204 125
= 4519 1
* 1578 17
* 3199 17
+ 4521 4522
* 3203 125
+ 3218 4524
= 4525 1
+ 406 4522
+ 413 4524
= 4528 472
= 4524 1
* 1580 17
* 3198 17
+ 4531 4532
* 1730 125
* 3202 125
+ 4534 4535
= 4536 1
+ 411 4532
+ 459 4535
= 4539 593
= 4535 1
* 168 17
* 167 17
+ 4542 4543
* 158 125
+ 3229 4545
= 4546 1
+ 184 4543
+ 199 4545
= 4549 759
spec 3240 17 3241
refl 4548
law 4552
subst 4550 4543 182 4551 4553
+ 1 4545
= 4546 4555
spec 3249 17 3250
refl 4544
law 4558
subst 4556 4542 184 4557 4559
subst 4547 4548 4353 4554 4560
spec 3258 17 3265
subst 4541 4544 4353 4561 4562
refl 4538
law 4564
subst 4540 4532 4353 4563 4565
+ 1 4535
= 4536 4567
= 4534 1
* 5 251
* 17 343
= 4571 67
refl 4570
law 4573
subst 4572 251 187 3041 4574
spec 3284 17 3285
subst 4569 4570 411 4575 4576
refl 4533
law 4578
subst 4568 4531 411 4577 4579
subst 4537 4538 4354 4566 4580
spec 3294 17 3303
subst 4530 4533 4354 4581 4582
refl 4527
law 4584
subst 4529 4522 4354 4583 4585
+ 1 4524
= 4525 4587
= 3218 1
* 1 3003
= 3274 56
refl 4590
law 4592
subst 4591 3003 192 3008 4593
spec 3322 17 3323
subst 4589 4590 406 4594 4595
refl 4523
law 4597
subst 4588 4521 406 4596 4598
subst 4526 4527 4355 4586 4599
spec 3332 17 3339
subst 4520 4523 4355 4600 4601
* 3200 267
* 3204 265
= 4604 3330
refl 4603
law 4606
subst 4605 267 17 3073 4607
= 334 283
refl 268
law 4610
subst 4609 173 3200 3457 4611
subst 4517 4603 4518 4608 4612
subst 4517 4518 4355 4602 4613
refl 4514
law 4615
subst 4516 268 4355 4614 4616
+ 1 334
= 335 4618
= 282 1
* 2929 125
* 2933 159
= 4622 1
* 1596 125
* 2928 125
+ 4624 4625
* 1643 159
* 2932 159
+ 4627 4628
= 4629 1
+ 409 4625
+ 458 4628
= 4632 537
= 4628 1
* 1778 125
* 2927 125
+ 4635 4636
* 187 159
* 2931 159
+ 4638 4639
= 4640 1
+ 412 4636
+ 460 4639
= 4643 595
= 4639 1
* 159 125
+ 4646 4545
* 168 159
* 160 159
+ 4648 4649
= 4650 1
+ 185 4545
+ 382 4649
= 4653 877
spec 2967 125 2968
refl 4652
law 4656
subst 4654 4545 181 4655 4657
+ 1 4649
= 4650 4659
spec 2977 125 2978
refl 4647
law 4662
subst 4660 4646 185 4661 4663
subst 4651 4652 439 4658 4664
spec 2986 125 2994
subst 4645 4647 439 4665 4666
refl 4642
law 4668
subst 4644 4636 439 4667 4669
+ 1 4639
= 4640 4671
= 4638 1
* 5 2961
* 17 3313
= 4675 67
refl 4674
law 4677
subst 4676 2961 188 3316 4678
spec 3012 125 3013
subst 4673 4674 412 4679 4680
refl 4637
law 4682
subst 4672 4635 412 4681 4683
subst 4641 4642 4351 4670 4684
spec 3022 125 3029
subst 4634 4637 4351 4685 4686
refl 4631
law 4688
subst 4633 4625 4351 4687 4689
+ 1 4628
= 4629 4691
= 4627 1
* 1 3005
* 5 3275
= 4695 56
refl 4694
law 4697
subst 4696 3005 191 3278 4698
spec 3047 125 3048
subst 4693 4694 409 4699 4700
refl 4626
law 4702
subst 4692 4624 409 4701 4703
subst 4630 4631 4352 4690 4704
spec 3057 125 3066
subst 4623 4626 4352 4705 4706
* 2929 265
* 2933 276
= 4709 3055
refl 4708
law 4711
subst 4710 265 125 3346 4712
= 282 285
refl 266
law 4715
subst 4714 166 2929 3186 4716
subst 4620 4708 4621 4713 4717
subst 4620 4621 4352 4707 4718
refl 269
law 4720
subst 4619 266 4352 4719 4721
subst 4350 4514 4356 4617 4722
subst 4350 4356 445 4513 4723
refl 328
law 4725
subst 4349 269 445 4724 4726
subst 392 4076 3474 4347 4727
subst 392 3474 428 4075 4728
subst 392 428 393 3473 4729
subst 392 393 329 405 4730
mp 330 364 4731
intro 4732
+ 52 397
+ 379 1172
= 4734 4735
= 1 388
subst 4737 197 208 218 2739
+ 324 322
refl 4739
law 4740
subst 4736 208 197 4738 4741
mp 327 4733 4742
mp 273 320 4743
mp 174 264 4744
intro 4745
mp 262 263 4746
intro 4747
mp 250 218 4748
intro 4749
gen 4750
mp 211 218 4751
intro 4752
dne 4753
mp 234 218 4754
intro 4755
gen 4756
mp 214 218 4757
intro 4758
dne 4759
intro 4760
mp 217 218 4761
* 370 1
+ 375 4763
+ 383 4764
+ 381 4765
+ 385 1694
+ 368 4767
+ 366 4768
= 4766 4769
imp 4770 86
all 4771
imp 4772 86
imp 4773 86
all 4774
imp 4775 86
+ 2270 380
+ 365 1970
+ 477 499
* 4779 5
+ 600 369
* 4781 1
+ 4780 4782
+ 4778 4783
+ 4777 4784
+ 373 989
+ 881 367
* 4781 5
* 4779 1
+ 4788 4789
+ 4787 4790
+ 4786 4791
= 4785 4792
imp 4793 86
all 4794
imp 4795 86
imp 4796 86
all 4797
imp 4798 86
+ 384 4763
+ 383 4800
+ 381 4801
+ 371 1694
+ 368 4803
+ 366 4804
= 4802 4805
imp 4806 86
all 4807
imp 4808 86
spec 4797 5 218
spec 4807 1 218
* 166 125
* 173 17
+ 4812 4813
* 173 125
* 166 17
+ 4815 4816
= 4814 4817
+ 197 4817
+ 208 4817
= 4819 4820
+ 388 1
+ 378 1
= 4822 4823
= 388 378
imp 4824 4825
* 4779 125
* 4781 17
+ 4827 4828
+ 4778 4829
+ 4777 4830
+ 4831 1
= 4832 8
= 4831 5
imp 4833 4834
all 4835
spec 40 197 218
spec 4836 208 4837
spec 4826 4817 4838
mp 4821 4839 218
intro 4840
* 333 159
* 281 125
+ 4842 4843
+ 388 4844
= 4845 1
+ 208 4814
+ 378 4844
= 4823 4848
* 281 159
* 333 125
+ 4850 4851
= 1 4852
refl 4814
law 4854
subst 4853 4814 4817 218 4855
refl 4820
law 4857
subst 4849 4817 4814 4856 4858
+ 378 4852
= 1 4860
= 4860 1
+ 438 4814
+ 457 4852
= 4864 1145
= 4852 1
+ 4352 4813
+ 4358 4851
= 4868 4507
= 4851 1
= 4851 147
refl 4813
law 4872
subst 4871 173 3200 3457 4873
subst 4870 4518 4355 4602 4874
refl 4867
law 4876
subst 4869 4813 4355 4875 4877
+ 1 4851
= 4852 4879
= 4850 1
= 4850 1598
refl 4812
law 4883
subst 4882 166 2929 3186 4884
subst 4881 4621 4352 4707 4885
subst 4880 4812 4352 4886 4855
subst 4866 4867 4356 4878 4887
subst 4866 4356 445 4513 4888
refl 4863
law 4890
subst 4865 4814 445 4889 4891
+ 1 4852
= 4860 4893
refl 4847
law 4895
subst 4894 208 438 1865 4896
subst 4862 4863 446 4892 4897
subst 4862 446 428 1156 4898
subst 4861 4847 428 4899 4896
+ 445 4817
+ 467 4844
= 4902 1166
= 4844 1
+ 2757 4816
+ 2763 4843
= 4906 2916
= 4843 1
= 4843 147
refl 4816
law 4910
subst 4909 166 2929 3186 4911
subst 4908 2930 2760 3068 4912
refl 4905
law 4914
subst 4907 4816 2760 4913 4915
+ 1 4843
= 4844 4917
= 4842 1
= 4842 1598
refl 4815
law 4921
subst 4920 173 3200 3457 4922
subst 4919 3201 2757 3341 4923
refl 4817
law 4925
subst 4918 4815 2757 4924 4926
subst 4904 4905 2761 4916 4927
subst 4904 2761 438 2922 4928
refl 4901
law 4930
subst 4903 4817 438 4929 4931
+ 1 4844
= 4845 4933
refl 4819
law 4935
subst 4934 197 445 2742 4936
subst 4846 4901 3474 4932 4937
subst 4846 3474 428 4075 4938
subst 4846 428 4847 4900 4939
subst 4846 4847 4820 4859 4940
mp 4821 4841 4941
intro 4942
+ 1598 4851
+ 4842 147
= 4944 4945
= 1 281
subst 4947 166 173 218 3184
+ 4815 4813
refl 4949
law 4950
subst 4946 173 166 4948 4951
mp 4818 4943 4952
mp 209 4811 4953
intro 4954
mp 4809 4810 4955
intro 4956
mp 4799 218 4957
intro 4958
gen 4959
mp 176 218 4960
intro 4961
dne 4962
mp 4776 218 4963
intro 4964
gen 4965
mp 179 218 4966
intro 4967
dne 4968
intro 4969
mp 216 4762 4970
intro 4971
intro 4972
gen 4973
gen 4974
gen 4975
gen 4976
gen 4977
gen 4978
gen 4979
gen 4980
intro 4981
+ 159 1
= 4983 125
imp 4984 86
all 4985
imp 4986 86
imp 4987 86
= 126 159
imp 4989 86
all 4990
imp 4991 86
= 17 125
imp 4993 86
+ 145 144
+ 148 147
= 4995 4996
spec 111 1 218
mp 105 4998 218
+ 159 106
= 5000 168
* 125 106
+ 202 185
+ 5002 5003
+ 131 5003
= 5004 5005
= 5002 131
* 159 106
= 5008 5002
= 159 125
imp 5009 5010
* 168 106
= 5012 132
= 168 5
imp 5013 5014
all 5015
spec 140 125 218
spec 5016 17 5017
spec 5011 1 5018
* 159 6
+ 5020 1
* 125 6
+ 5022 1
= 5021 5023
= 5020 5022
imp 5024 5025
* 168 95
+ 5027 1
= 5028 8
= 5027 5
imp 5029 5030
all 5031
spec 40 5002 218
spec 5032 131 5033
spec 5026 5003 5034
mp 5006 5035 218
mp 5007 5019 5036
intro 5037
+ 201 382
+ 5020 5039
= 5040 1
* 125 5000
+ 202 5042
+ 168 6
* 159 5044
+ 201 5045
= 5046 1
* 17 5000
+ 185 5048
* 125 5044
+ 382 5050
= 5051 1
+ 17 5003
+ 145 5053
+ 5022 5039
= 1 5055
= 5055 1
+ 145 17
+ 5058 5003
+ 144 125
+ 5060 1
+ 144 126
= 5061 5062
+ 202 5
+ 5064 1
+ 202 8
= 5065 5066
all 5067
spec 23 145 218
spec 5068 17 5069
spec 5063 5003 5070
+ 1 5039
= 5055 5072
= 5022 1
+ 51 1
* 17 5075
+ 51 5
* 125 5077
= 5078 1
+ 17 145
+ 1 125
= 126 5081
spec 15 17 218
spec 5082 145 5083
* 17 51
+ 5085 67
* 125 51
+ 5087 1653
= 5088 1
+ 17 67
+ 125 1653
= 5091 126
refl 5090
law 5093
subst 5092 67 145 1659 5094
+ 1 1653
= 5088 5096
spec 53 17 218
refl 5086
law 5099
subst 5097 5085 17 5098 5100
subst 5089 5090 5080 5095 5101
* 125 5075
+ 5087 1592
= 5103 5104
* 159 8
+ 1594 1586
= 5106 5107
all 5108
spec 71 17 218
spec 5109 51 5110
spec 5105 1 5111
subst 5079 5086 5080 5102 5112
subst 5079 5080 5058 5084 5113
= 5022 1592
= 6 1
+ 1 51
spec 15 1 218
spec 14 51 5118
+ 5 51
= 1 5120
= 5120 1
+ 1 0
s 5123
+ 5 0
s 5125
= 5126 106
add0 1
law 5128
refl 5124
law 5130
subst 5127 5123 1 5129 5131
addS 1 0
law 5133
subst 5122 5124 106 5132 5134
refl 5117
law 5136
subst 5121 5117 106 5135 5137
subst 5116 5117 5075 5119 5138
refl 131
law 5140
subst 5115 106 5075 5139 5141
subst 5074 5076 5058 5114 5142
refl 5005
law 5144
subst 5073 131 5058 5143 5145
subst 5057 5059 5054 5071 5146
subst 5056 5005 5054 5147 5145
+ 17 202
+ 145 5149
+ 185 5150
+ 125 201
+ 144 5152
+ 382 5153
= 5154 1
+ 185 5149
+ 145 5156
+ 382 5152
+ 144 5158
+ 144 1
= 5159 5160
= 5158 1
+ 185 202
+ 17 5163
+ 382 201
+ 125 5165
= 5166 126
spec 2432 202 2433
refl 5164
law 5169
subst 5167 5163 5003 5168 5170
+ 382 126
+ 125 877
= 5172 5173
spec 2445 17 2446
spec 5174 202 5175
subst 5162 5164 5053 5171 5176
refl 5157
law 5178
subst 5161 5156 5053 5177 5179
+ 382 5160
+ 144 877
= 5181 5182
spec 2445 145 2446
spec 5183 5149 5184
subst 5155 5157 5054 5180 5185
= 5051 877
= 5050 1
+ 1 159
+ 51 5189
* 17 5190
+ 5 168
+ 51 5192
* 125 5193
= 5194 1
+ 145 202
+ 17 5196
+ 125 5160
= 5198 5062
+ 159 8
+ 5 4983
= 5200 5201
all 5202
spec 34 17 218
spec 5203 145 5204
spec 5199 202 5205
* 17 5189
+ 5085 5207
* 125 5192
+ 5087 5209
= 5210 1
+ 17 5207
+ 125 5209
= 5213 126
= 5209 1
+ 67 202
+ 1653 201
+ 1 201
= 5217 5218
refl 5216
law 5220
subst 5219 67 145 1659 5221
* 125 8
+ 1653 1592
= 5223 5224
spec 5109 1 5110
spec 5225 159 5226
subst 5215 5216 5196 5222 5227
refl 5212
law 5229
subst 5214 5207 5196 5228 5230
+ 1 5209
= 5210 5232
refl 5208
law 5234
subst 5233 5085 17 5098 5235
subst 5211 5212 5197 5231 5236
spec 5105 5189 5111
subst 5195 5208 5197 5237 5238
subst 5195 5197 5150 5206 5239
= 5050 1592
= 5044 1
+ 159 5075
+ 168 5077
= 5244 1
+ 51 4983
+ 168 5
+ 51 5247
= 5248 5075
spec 3141 1 3142
refl 5246
law 5251
subst 5249 4983 5189 5250 5252
+ 168 5075
+ 51 3139
= 5254 5255
spec 3154 51 3155
spec 5256 1 5257
subst 5245 5246 5190 5253 5258
= 5044 3139
refl 5000
law 5261
subst 5260 106 5075 5139 5262
subst 5242 5243 5190 5259 5263
refl 5048
law 5265
subst 5241 5000 5190 5264 5266
subst 5188 5191 5150 5240 5267
refl 5049
law 5269
subst 5187 5048 5150 5268 5270
subst 5052 5151 5054 5186 5271
subst 5052 5054 5005 5148 5272
+ 201 1586
+ 382 1592
= 5274 5275
= 1 5044
subst 5277 5000 168 218 5262
subst 5276 168 5000 5278 218
subst 5047 5049 5005 5273 5279
+ 125 185
+ 202 5281
+ 147 5282
= 1 5046
+ 147 5281
+ 202 5285
+ 1584 1
+ 201 5287
+ 1584 672
= 5288 5289
spec 679 147 680
spec 5290 5281 5291
= 5046 672
= 5045 1
* 125 5190
* 159 5193
= 5296 1
+ 147 185
+ 125 5298
+ 159 5287
+ 1584 4983
= 5300 5301
+ 168 8
+ 5 3139
= 5303 5304
all 5305
spec 34 125 218
spec 5306 147 5307
spec 5302 185 5308
* 125 5189
+ 5087 5310
* 159 51
* 159 5192
+ 5312 5313
= 5314 1
+ 125 5310
+ 159 5313
= 5317 4983
= 5313 1
+ 1592 185
+ 1594 382
= 5321 2431
refl 5320
law 5323
subst 5322 1592 147 1601 5324
* 168 8
+ 1609 2975
= 5326 5327
all 5328
spec 71 125 218
spec 5329 1 5330
spec 5108 159 5331
subst 5319 5320 5298 5325 5332
refl 5316
law 5334
subst 5318 5310 5298 5333 5335
+ 1 5313
= 5314 5337
spec 53 125 218
refl 5311
law 5340
subst 5338 5087 125 5339 5341
subst 5315 5316 5299 5336 5342
* 159 5075
+ 5312 1586
= 5344 5345
spec 5329 51 5330
spec 5346 5189 5347
subst 5297 5311 5299 5343 5348
subst 5297 5299 5285 5309 5349
= 5045 1586
refl 5042
law 5352
subst 5351 5000 5190 5264 5353
subst 5294 5295 5285 5350 5354
refl 5043
law 5356
subst 5293 5042 5285 5355 5357
subst 5047 5286 5283 5292 5358
subst 5284 5043 5283 5359 5357
+ 147 125
+ 5361 5003
+ 1584 159
+ 5363 5039
= 5364 1
+ 125 5003
+ 147 5366
+ 159 5039
+ 1584 5368
= 5369 5287
+ 159 672
+ 201 4983
= 5371 5372
spec 5306 202 5307
spec 5373 185 5374
refl 5367
law 5376
subst 5370 5366 5282 5375 5377
+ 5363 1
= 5379 5301
+ 184 5
+ 5381 1
+ 184 8
= 5382 5383
all 5384
spec 23 147 218
spec 5385 125 5386
spec 5380 5003 5387
subst 5365 5367 5283 5378 5388
= 5040 5072
= 5020 1
* 159 5077
= 5392 1
+ 125 147
= 4983 5189
spec 15 125 218
spec 5395 147 5396
+ 5312 1594
= 5398 1
+ 125 1592
+ 159 1594
= 5401 4983
refl 5400
law 5403
subst 5402 1592 147 1601 5404
+ 1 1594
= 5398 5406
refl 5104
law 5408
subst 5407 5087 125 5339 5409
subst 5399 5400 5394 5405 5410
spec 5346 1 5347
subst 5393 5104 5394 5411 5412
subst 5393 5394 5361 5397 5413
= 5020 1586
refl 5002
law 5416
subst 5415 106 5075 5139 5417
subst 5391 5103 5361 5414 5418
refl 5004
law 5420
subst 5390 5002 5361 5419 5421
subst 5041 5362 5283 5389 5422
subst 5041 5283 5043 5360 5423
subst 5041 5043 5005 5280 5424
mp 5006 5038 5425
intro 5426
= 3139 167
= 1 6
= 1 17
refl 5
law 5431
subst 5430 5 106 218 5432
refl 106
law 5434
subst 5429 106 5 5433 5435
subst 5428 5 106 5436 218
mp 5001 5427 5437
mp 142 218 5438
intro 5439
gen 5440
mp 109 4999 5441
intro 5442
dne 5443
intro 5444
= 125 159
= 159 1
= 159 4983
= 1 5
refl 1
law 5450
subst 5449 1 0 218 5451
= 1 276
refl 265
law 5454
subst 5453 265 125 3346 5455
subst 5448 0 1 5452 5456
subst 5447 126 159 218 5457
mp 5446 218 5458
intro 5459
mp 105 5445 5460
mp 37 218 5461
intro 5462
gen 5463
mp 4991 218 5464
intro 5465
dne 5466
intro 5467
+ 144 202
= 5469 1
+ 202 144
= 5471 1
+ 1783 1584
= 1 5473
+ 1783 1
+ 1 1783
= 5475 5476
spec 15 148 218
spec 5477 147 5478
refl 4996
law 5480
subst 5474 4996 149 5479 5481
subst 5472 149 4996 5482 218
= 1 5471
+ 202 1
+ 1 202
= 5485 5486
spec 15 144 218
spec 5487 145 5488
refl 146
law 5490
subst 5484 146 4995 5489 5491
subst 5470 146 4996 5483 5492
mp 4997 5468 5493
intro 5494
= 1 125
refl 17
law 5497
subst 5496 17 125 218 5498
mp 142 218 5499
intro 5500
mp 4994 5495 5501
intro 5502
= 3139 5
imp 5504 86
all 5505
imp 5506 86
imp 5507 86
= 8 168
imp 5509 86
all 5510
imp 5511 86
imp 5508 5512
spec 119 125 218
spec 5513 17 5514
mp 4988 5515 218
mp 4992 5503 5516
mp 151 218 5517
intro 5518
+ 168 106
= 5520 159
+ 201 184
+ 131 5522
+ 5002 5522
= 5523 5524
= 131 5002
= 5002 5008
imp 5527 5446
= 5008 132
= 159 5
imp 5529 5530
all 5531
spec 140 17 218
spec 5532 125 5533
spec 5528 1 5534
= 5023 5021
= 5022 5020
imp 5536 5537
* 159 95
+ 5539 1
= 5540 8
= 5539 5
imp 5541 5542
all 5543
spec 40 131 218
spec 5544 5002 5545
spec 5538 5522 5546
mp 5525 5547 218
mp 5526 5535 5548
subst 5496 17 125 5549 5498
intro 5550
+ 367 199
+ 5022 5552
= 5553 1
* 17 5520
+ 201 5555
+ 167 6
* 125 5557
+ 367 5558
= 5559 1
* 125 5520
+ 184 5561
* 159 5557
+ 199 5563
= 5564 1
+ 184 5152
+ 147 5566
+ 5020 5552
= 1 5568
= 5568 1
+ 184 201
+ 5361 5571
+ 199 367
+ 5363 5573
= 5574 1
+ 125 5571
+ 147 5576
+ 159 5573
+ 1584 5578
= 5579 5287
+ 159 759
+ 199 4983
= 5581 5582
spec 5306 184 5307
spec 5583 201 5584
refl 5577
law 5586
subst 5580 5576 5566 5585 5587
spec 5380 5571 5387
subst 5575 5577 5567 5588 5589
+ 5361 5522
+ 5363 5552
= 5592 5379
spec 1454 184 1455
refl 5591
law 5595
subst 5593 5522 5571 5594 5596
+ 1 5552
= 5568 5598
refl 5524
law 5600
subst 5599 5002 5361 5419 5601
subst 5570 5591 5572 5597 5602
subst 5570 5572 5567 5590 5603
subst 5569 5524 5567 5604 5601
+ 147 5152
+ 184 5606
+ 199 5287
+ 1584 759
= 5608 5609
spec 2377 147 2378
spec 5610 5152 5611
= 5564 759
= 5563 1
+ 51 3140
* 125 5615
+ 5 167
+ 51 5617
* 159 5618
= 5619 1
+ 147 201
+ 125 5621
spec 5302 201 5308
* 125 3140
+ 5087 5624
* 159 5617
+ 5312 5626
= 5627 1
+ 125 5624
+ 159 5626
= 5630 4983
= 5626 1
+ 1592 201
+ 1594 367
= 5634 1453
refl 5633
law 5636
subst 5635 1592 147 1601 5637
spec 5108 168 5331
subst 5632 5633 5621 5638 5639
refl 5629
law 5641
subst 5631 5624 5621 5640 5642
+ 1 5626
= 5627 5644
refl 5625
law 5646
subst 5645 5087 125 5339 5647
subst 5628 5629 5622 5643 5648
spec 5346 3140 5347
subst 5620 5625 5622 5649 5650
subst 5620 5622 5606 5623 5651
= 5563 1586
= 5557 1
+ 167 5077
= 5655 1
+ 51 2987
= 5657 5075
spec 3413 1 3414
refl 5255
law 5660
subst 5658 3139 3140 5659 5661
+ 167 5075
+ 51 3151
= 5663 5664
spec 3425 51 3426
spec 5665 1 5666
subst 5656 5255 5615 5662 5667
= 5557 3151
refl 5520
law 5670
subst 5669 106 5075 5139 5671
subst 5654 5254 5615 5668 5672
refl 5561
law 5674
subst 5653 5520 5615 5673 5675
subst 5614 5616 5606 5652 5676
refl 5562
law 5678
subst 5613 5561 5606 5677 5679
subst 5565 5607 5567 5612 5680
subst 5565 5567 5524 5605 5681
+ 367 1592
+ 199 1586
= 5683 5684
= 1 5557
subst 5686 5520 159 218 5671
subst 5685 159 5520 5687 218
subst 5560 5562 5524 5682 5688
+ 17 5571
+ 145 5690
= 1 5559
+ 17 184
+ 145 5693
+ 201 5694
+ 125 199
+ 144 5696
+ 367 5697
= 5698 1
+ 201 5693
+ 145 5700
+ 367 5696
+ 144 5702
= 5703 5160
= 5702 1
+ 17 5522
+ 125 5552
= 5707 126
refl 5706
law 5709
subst 5708 5522 5571 5594 5710
+ 367 126
+ 125 676
= 5712 5713
spec 886 17 887
spec 5714 184 5715
subst 5705 5706 5690 5711 5716
refl 5701
law 5718
subst 5704 5700 5690 5717 5719
+ 367 5160
+ 144 676
= 5721 5722
spec 886 145 887
spec 5723 5693 5724
subst 5699 5701 5691 5720 5725
= 5559 676
= 5558 1
* 17 5615
* 125 5618
= 5730 1
+ 145 184
+ 17 5732
spec 5199 184 5205
* 17 3140
+ 5085 5735
* 125 5617
+ 5087 5737
= 5738 1
+ 17 5735
+ 125 5737
= 5741 126
= 5737 1
+ 67 184
+ 1653 199
+ 1 199
= 5745 5746
refl 5744
law 5748
subst 5747 67 145 1659 5749
spec 5225 168 5226
subst 5743 5744 5732 5750 5751
refl 5740
law 5753
subst 5742 5735 5732 5752 5754
+ 1 5737
= 5738 5756
refl 5736
law 5758
subst 5757 5085 17 5098 5759
subst 5739 5740 5733 5755 5760
spec 5105 3140 5111
subst 5731 5736 5733 5761 5762
subst 5731 5733 5694 5734 5763
= 5558 1592
refl 5555
law 5766
subst 5765 5520 5615 5673 5767
subst 5728 5729 5694 5764 5768
refl 5556
law 5770
subst 5727 5555 5694 5769 5771
subst 5560 5695 5691 5726 5772
subst 5692 5556 5691 5773 5771
+ 5058 5571
spec 5063 5571 5070
+ 5058 5522
+ 5060 5552
= 5778 5061
refl 5777
law 5780
subst 5779 5522 5571 5594 5781
= 5553 5598
refl 5523
law 5784
subst 5783 131 5058 5143 5785
subst 5554 5777 5775 5782 5786
subst 5554 5775 5691 5776 5787
subst 5554 5691 5556 5774 5788
subst 5554 5556 5524 5689 5789
mp 5525 5551 5790
intro 5791
= 3151 168
subst 5793 5 106 5436 218
mp 5521 5792 5794
mp 142 218 5795
intro 5796
gen 5797
mp 109 4999 5798
intro 5799
dne 5800
intro 5801
= 168 1
= 168 3139
= 1 292
add0 159
law 5806
refl 276
law 5808
subst 5805 276 159 5807 5809
subst 5804 0 1 5452 5810
subst 5803 4983 125 218 5811
mp 5010 218 5812
intro 5813
mp 105 5802 5814
mp 37 218 5815
intro 5816
gen 5817
mp 4986 218 5818
intro 5819
dne 5820
mp 151 218 5821
intro 5822
mp 4988 5519 5823
intro 5824
dne 5825
intro 5826
intro 5827
gen 5828
gen 5829
gen 5830
gen 5831
mp 157 4982 5832
intro 5833
imp 130 86
= 132 131
= 25 125
imp 5837 86
all 5838
imp 5839 86
imp 5526 4993
imp 4992 5841
= 4983 17
imp 5843 86
all 5844
imp 5845 86
= 5002 132
= 125 5
imp 5847 5848
imp 5846 5849
all 5850
spec 137 5 218
spec 5851 17 5852
spec 5842 1 5853
= 4983 5
imp 5855 86
all 5856
imp 5857 86
imp 5858 86
= 8 159
imp 5860 86
all 5861
imp 5862 86
imp 5859 5863
spec 119 17 218
spec 5864 5 5865
mp 5835 5866 218
mp 5840 5854 5867
= 1 5022
subst 5869 131 132 218 5141
mp 5836 5868 5870
subst 5430 5 17 5871 5432
mp 37 218 5872
intro 5873
imp 5007 142
imp 4987 5875
= 3139 17
imp 5877 86
all 5878
imp 5879 86
imp 5880 5531
all 5881
spec 137 17 218
spec 5882 5 5883
spec 5876 1 5884
mp 130 5885 218
mp 133 5886 218
mp 37 218 5887
intro 5888
mp 5835 5874 5889
intro 5890
dne 5891
intro 5892
gen 5893
gen 5894
gen 5895
mp 141 5834 5896
intro 5897
* 1 6
= 5899 0
subst 5447 126 17 218 5457
intro 5901
+ 61 1
= 5903 0
+ 148 1
= 5905 0
imp 5906 104
spec 123 61 218
spec 5907 1 5908
+ 148 5
= 5910 1
* 5 95
= 1 5912
mulS 1 5
law 5914
refl 5899
law 5916
subst 5913 5899 5903 5915 5917
subst 5911 5899 0 218 5918
mp 5904 5909 5919
mp 104 5902 5920
intro 5921
+ 5022 5899
+ 5022 0
= 5923 5924
+ 1 5912
= 5926 5123
= 5912 0
imp 5927 5928
s 125
* 17 5930
+ 1 5931
= 5932 13
= 5931 5
imp 5933 5934
all 5935
spec 46 5899 218
spec 5936 0 5937
spec 5929 5022 5938
+ 5539 5912
= 5940 1
* 126 6
+ 159 5
* 5943 95
= 5944 1
* 17 6
* 125 95
= 5947 1
+ 5539 0
= 1 5949
add0 5022
law 5951
refl 5924
law 5953
subst 5950 5924 5022 5952 5954
= 1 5539
refl 5022
law 5957
subst 5956 5022 5946 218 5958
subst 5948 5022 5924 5955 5959
* 1 95
= 5944 5961
refl 5942
law 5963
subst 5962 126 17 218 5964
subst 5945 5946 5924 5960 5965
+ 61 5060
+ 1 5967
= 1 5944
* 5081 5077
+ 5 159
+ 51 17
* 5971 5972
= 5973 1
+ 1 61
+ 5975 5060
+ 5 148
+ 5977 1
+ 5 5905
= 5978 5979
spec 23 1 218
spec 22 61 5981
spec 5980 5060 5982
* 1 5077
+ 5984 5078
* 5 5972
* 159 5972
+ 5986 5987
= 5988 1
+ 5975 5078
+ 5977 5987
= 5991 5978
= 5987 1
+ 125 144
spec 5395 144 5396
+ 5312 1742
= 5996 1
+ 159 1742
= 5998 4983
refl 5091
law 6000
subst 5999 1653 144 1745 6001
+ 1 1742
= 5996 6003
refl 5088
law 6005
subst 6004 5087 125 5339 6006
subst 5997 5091 5994 6002 6007
spec 5346 5 5347
subst 5993 5088 5994 6008 6009
subst 5993 5994 5060 5995 6010
refl 5990
law 6012
subst 5992 5078 5060 6011 6013
+ 1 5987
= 5988 6015
= 5986 1
+ 52 61
* 5 51
+ 6019 148
+ 1 148
= 6020 6021
spec 53 1 218
refl 6018
law 6024
subst 6022 52 1 6023 6025
* 5 5075
+ 6019 56
= 6027 6028
spec 71 1 218
spec 70 51 6030
spec 6029 5 6031
subst 6017 6018 5975 6026 6032
refl 5985
law 6034
subst 6016 5984 5975 6033 6035
subst 5989 5990 5976 6014 6036
* 5971 1
+ 56 1586
= 6038 6039
spec 77 1 218
spec 76 125 6041
spec 6040 5077 6042
subst 5974 5985 5976 6037 6043
subst 5974 5976 5968 5983 6044
* 5081 6
* 5971 95
= 6047 6038
= 95 1
= 25 42
spec 15 5 218
spec 6050 51 6051
+ 17 51
= 1 6053
= 6053 1
s 267
= 6056 106
add0 5
law 6058
refl 5126
law 6060
subst 6057 5125 5 6059 6061
addS 5 0
law 6063
subst 6055 5126 6 6062 6064
refl 5120
law 6066
subst 6054 5120 6 6065 6067
subst 6049 5120 5077 6052 6068
refl 6046
law 6070
subst 6048 6 5077 6069 6071
spec 5395 1 5396
subst 5962 126 5081 6073 5964
subst 5945 6046 5970 6072 6074
subst 5945 5970 5968 6045 6075
subst 5969 5942 5968 6076 5964
+ 5060 5975
+ 202 159
+ 6079 5977
= 6080 1
+ 61 125
+ 1 6082
+ 144 6083
+ 148 159
+ 5 6085
+ 202 6086
= 6087 1
+ 144 6082
+ 1 6089
+ 202 6085
+ 5 6091
= 6092 8
+ 202 5905
+ 148 5485
= 6094 6095
+ 201 8
+ 5 672
= 6097 6098
all 6099
spec 34 144 218
spec 6100 61 6101
spec 6096 125 6102
refl 6090
law 6104
subst 6093 6089 5967 6103 6105
+ 5 5485
= 5066 6107
spec 6100 1 6101
spec 6108 6082 6109
subst 6088 6090 5968 6106 6110
+ 125 5975
+ 144 6112
+ 159 5977
+ 202 6114
= 6115 5485
= 6114 1
+ 125 61
+ 1 6118
+ 159 148
+ 5 6120
= 6121 8
spec 5395 61 5396
refl 6119
law 6124
subst 6122 6118 6082 6123 6125
spec 5306 1 5307
spec 5202 61 6127
subst 6117 6119 6083 6126 6128
refl 6113
law 6130
subst 6116 6112 6083 6129 6131
+ 6079 1
+ 202 4983
= 6133 6134
+ 201 5
+ 6136 1
= 6137 6097
all 6138
spec 23 144 218
spec 6139 125 6140
spec 6135 5975 6141
subst 6081 6113 6084 6132 6142
subst 6081 6084 5968 6111 6143
+ 5060 5899
+ 6079 5912
= 6146 6133
= 5912 1
= 5912 56
subst 6149 6 5077 6069 5917
subst 6148 5984 5975 6033 6150
refl 6145
law 6152
subst 6147 5899 5975 6151 6153
= 5940 5926
= 5539 1
= 5539 1586
subst 6157 6 5077 6069 5958
subst 6156 5078 5060 6011 6158
refl 5923
law 6160
subst 6155 5022 5060 6159 6161
subst 5941 6145 6078 6154 6162
subst 5941 6078 5968 6144 6163
subst 5941 5968 5942 6077 6164
subst 5941 5942 5924 5966 6165
mp 5925 5939 6166
mp 5900 5922 6167
mp 142 218 6168
intro 6169
gen 6170
mp 129 218 6171
intro 6172
dne 6173
intro 6174
intro 6175
gen 6176
gen 6177
gen 6178
mp 138 5898 6179
intro 6180
+ 5 106
= 6182 0
= 106 0
imp 6183 6184
imp 122 6185
all 6186
= 5123 0
= 0 0
imp 6188 6189
ind 122
refl 0
law 6192
intro 6193
mp 6190 6191 6194
= 9 0
nz 8
law 6197
s 18
= 6199 1
+ 17 6
= 1 6201
addS 5 1
law 6203
refl 6182
law 6205
subst 6202 6182 9 6204 6206
subst 6200 6182 0 218 6207
mp 6196 6198 6208
intro 6209
dne 6210
intro 6211
intro 6212
gen 6213
mp 6187 6195 6214
gen 6215
mp 124 6181 6216
intro 6217
= 96 5
imp 6219 86
all 6220
imp 6221 86
imp 6222 86
= 8 95
imp 6224 86
all 6225
imp 6226 86
imp 6223 6227
all 6228
imp 119 6229
all 6230
imp 89 86
imp 121 86
all 6233
imp 6234 86
imp 6232 6235
all 6236
ind 119
spec 89 1 218
mp 89 218 6239
intro 6240
dne 6241
intro 6242
gen 6243
mp 6237 6238 6244
= 25 5930
imp 6246 86
all 6247
imp 6248 86
s 159
= 8 6250
imp 6251 86
all 6252
imp 6253 86
= 8 125
imp 6255 86
all 6256
imp 6257 86
spec 102 1 218
spec 101 17 6259
= 126 5
imp 6261 86
all 6262
imp 6263 86
imp 6264 86
spec 5864 1 218
+ 5930 1
= 6267 17
imp 6268 86
all 6269
imp 6270 86
+ 6250 1
= 6272 5
imp 6273 86
all 6274
imp 6275 86
= 6272 6
imp 6277 86
all 6278
imp 6279 86
imp 5858 6280
spec 102 17 218
spec 6281 1 6282
mp 6264 6283 218
subst 6276 106 5 5433 6284
mp 6271 218 6285
intro 6286
mp 6265 6266 6287
mp 6258 6260 6288
subst 6254 106 5 5433 6289
mp 6249 218 6290
intro 6291
gen 6292
mp 109 4999 6293
intro 6294
dne 6295
mp 6227 218 6296
intro 6297
= 8 5930
imp 6299 86
all 6300
imp 6301 86
spec 89 6 218
subst 6302 0 1 5452 6303
mp 6227 218 6304
intro 6305
mp 105 6298 6306
intro 6307
dne 6308
intro 6309
gen 6310
intro 6311
gen 6312
mp 6231 6245 6313
mp 120 6218 6314
intro 6315
imp 6184 86
= 6 106
imp 6318 86
all 6319
imp 6320 86
imp 6317 6321
imp 111 6322
all 6323
imp 6189 86
= 0 106
imp 6326 86
all 6327
imp 6328 86
imp 6325 6329
ind 111
mp 6189 218 6193
intro 6332
dne 6333
intro 6334
mp 6330 6331 6335
= 106 106
spec 6319 1 218
mp 6337 6338 5435
intro 6339
intro 6340
intro 6341
gen 6342
mp 6324 6336 6343
mp 112 6316 6344
intro 6345
= 6267 95
imp 6347 86
all 6348
imp 6349 86
spec 6348 1 218
+ 5930 5
= 6352 106
+ 125 5
= 1 6354
refl 25
law 6356
subst 6355 25 5 218 6357
subst 5430 5 25 6358 5432
= 6352 1
+ 51 42
s 25
s 6354
= 1 6363
= 6363 1
+ 42 51
+ 5 125
+ 6367 51
= 6368 1
+ 1 5972
+ 5 5075
+ 51 8
= 6371 6372
spec 34 1 218
spec 33 51 6374
spec 6373 17 6375
+ 1 6053
+ 125 51
+ 5 6378
= 6379 8
spec 5082 51 5083
refl 6377
law 6382
subst 6380 6053 5972 6381 6383
+ 6367 1
+ 5 126
= 6385 6386
spec 22 17 5981
spec 6387 51 6388
subst 6369 6377 6370 6384 6389
subst 6369 6370 6361 6376 6390
s 42
= 1 6368
+ 42 0
s 6394
+ 6367 0
s 6396
= 6397 106
add0 42
law 6399
refl 6395
law 6401
subst 6398 6394 42 6400 6402
addS 42 0
law 6404
subst 6369 6395 6392 6403 6405
refl 6366
law 6407
subst 6393 6366 6392 6406 6408
= 6363 106
spec 5082 1 5083
refl 6362
law 6412
subst 6410 25 42 6411 6413
subst 6365 6392 6366 6409 6414
subst 6365 6366 6361 6391 6415
subst 6364 6362 6361 6416 6413
+ 5972 1
+ 51 125
+ 6419 5
= 6420 1
+ 51 25
+ 51 6354
= 6423 5075
refl 6422
law 6425
subst 6424 25 42 6411 6426
+ 6419 1
+ 51 126
= 6428 6429
+ 5077 1
= 6431 6372
all 6432
spec 23 51 218
spec 6433 17 6434
spec 6430 1 6435
subst 6421 6422 6361 6427 6436
= 6352 13
= 5930 1
= 1 6378
= 6378 1
s 265
= 6442 106
refl 6056
law 6444
subst 6443 267 17 3073 6445
addS 17 0
law 6447
subst 6441 6056 95 6446 6448
refl 6053
law 6450
subst 6440 6053 95 6449 6451
subst 6439 6053 5972 6381 6452
refl 96
law 6454
subst 6438 95 5972 6453 6455
subst 6360 6418 6361 6437 6456
subst 6360 6361 6362 6417 6457
subst 6353 25 5 6359 6458
mp 97 6351 6459
intro 6460
mp 6350 218 6461
intro 6462
gen 6463
mp 93 218 6464
intro 6465
dne 6466
intro 6467
gen 6468
gen 6469
mp 103 6346 6470
intro 6471
spec 87 1 218
spec 3 1 218
mp 3 6473 6474
intro 6475
gen 6476
mp 90 6472 6477
intro 6478
* 66 106
* 17 132
= 6480 6481
imp 81 6482
all 6483
* 56 0
* 5 1172
= 6485 6486
ind 81
* 66 0
= 6489 1
= 0 1
* 5 0
* 17 0
= 6493 67
= 1 6492
mul0 1
law 6496
refl 1172
law 6498
subst 6495 1172 0 6497 6499
refl 6492
law 6501
subst 6494 0 1172 6500 6502
= 1 6493
mul0 5
law 6505
subst 6504 6492 0 6506 6502
subst 6491 6492 6486 6503 6507
mul0 56
law 6509
subst 6490 0 6486 6508 6510
mp 6487 6488 6511
* 1790 6
= 6513 1
+ 79 66
* 1790 5
+ 6516 1790
= 6517 1
+ 80 66
* 125 66
+ 6520 1790
= 6521 1
+ 56 5
* 17 6523
+ 66 17
* 125 6525
= 6526 1592
= 1 5946
mulS 5 1
law 6529
refl 132
law 6531
subst 6528 132 6523 6530 6532
refl 6524
law 6534
subst 6527 6523 132 6533 6535
= 1 6526
+ 66 1
* 125 6538
+ 6520 1592
= 6539 6540
spec 5109 56 5110
spec 6541 5 6542
subst 6537 6524 6519 6543 6535
subst 6522 6524 6481 6536 6544
+ 1 1790
= 6517 6546
refl 6515
law 6548
subst 6547 79 80 218 6549
subst 6518 6519 6481 6545 6550
mulS 66 1
law 6552
subst 6514 6515 6481 6551 6553
intro 6554
gen 6555
mp 6484 6512 6556
gen 6557
gen 6558
mp 84 6479 6559
intro 6560
+ 125 17
* 6562 5
= 6563 1
* 1 18
* 5 6562
= 6566 1
+ 145 61
+ 144 148
= 6569 1
+ 67 61
+ 1653 148
+ 1653 1
= 6572 6573
spec 63 1 218
spec 62 5 6575
refl 6571
law 6577
subst 6574 61 56 6576 6578
= 6569 6021
spec 62 17 6575
refl 6568
law 6582
subst 6580 145 67 6581 6583
subst 6570 6571 74 6579 6584
* 5 126
+ 144 56
= 6586 6587
spec 70 17 6030
spec 6588 5 6589
subst 6567 6568 74 6585 6590
* 6562 1
* 1 6562
= 6592 6593
spec 63 18 218
spec 6594 1 6595
subst 6564 6565 74 6591 6596
gen 6597
gen 6598
gen 6599
mp 78 6561 6600
intro 6601
* 17 6182
+ 66 131
= 6603 6604
imp 69 6605
all 6606
* 5 5123
+ 56 6492
= 6608 6609
ind 69
* 17 5125
= 6612 1
= 66 1
+ 56 0
+ 66 0
= 6616 6538
refl 6615
law 6618
subst 6617 0 6492 6507 6619
= 1 6616
add0 56
law 6622
subst 6621 6615 56 6623 6619
subst 6614 6615 6609 6620 6624
= 6612 67
refl 6608
law 6627
subst 6626 5123 1 5129 6628
subst 6613 56 6609 6625 6629
mp 6610 6611 6630
* 125 6201
= 6632 1
* 17 9
* 125 6199
= 6635 1
+ 65 17
* 125 18
+ 6638 125
= 6639 1
+ 68 17
+ 1790 1653
+ 6642 125
= 6643 1
+ 67 17
+ 66 6645
+ 1653 125
+ 1790 6647
+ 1790 1
= 6648 6649
mulS 17 1
law 6651
subst 5869 131 6645 6652 5141
refl 6646
law 6654
subst 6650 6645 131 6653 6655
+ 6642 1
+ 1790 6573
= 6657 6658
+ 4646 5
+ 6660 1
+ 4646 8
= 6661 6662
all 6663
spec 23 66 218
spec 6664 67 6665
spec 6659 17 6666
subst 6644 6646 6604 6656 6667
= 6639 5081
refl 6637
law 6670
subst 6669 65 68 218 6671
subst 6640 6641 6604 6668 6672
mulS 17 8
law 6674
subst 6636 6637 6604 6673 6675
= 6632 1592
refl 6603
law 6678
subst 6677 6182 9 6204 6679
subst 6633 6634 6604 6676 6680
intro 6681
gen 6682
mp 6607 6631 6683
gen 6684
gen 6685
mp 72 6602 6686
intro 6687
* 106 5
= 132 6689
imp 62 6690
all 6691
= 1172 48
ind 62
= 6492 1
* 0 5
= 1 6696
spec 49 1 218
refl 48
law 6699
subst 6697 48 0 6698 6700
subst 6695 0 48 6701 6497
mp 6693 6694 6702
= 5946 1
= 6525 1
+ 61 5
* 6 17
= 1 6707
spec 59 1 218
spec 58 5 6709
refl 6689
law 6711
subst 6708 6689 6706 6710 6712
= 6525 42
refl 6523
law 6715
subst 6714 56 61 218 6716
subst 6705 6706 6689 6713 6717
subst 6704 6523 6689 6718 6530
intro 6719
gen 6720
mp 6692 6703 6721
gen 6722
mp 64 6688 6723
intro 6724
* 6 106
+ 132 106
= 6726 6727
imp 58 6728
all 6729
* 106 0
+ 1172 0
= 6731 6732
ind 58
* 6 0
= 6735 1
+ 6492 0
= 1 6737
add0 1172
law 6739
refl 6732
law 6741
subst 6738 6732 1172 6740 6742
subst 6491 1172 6732 6743 6500
mul0 106
law 6745
subst 6736 0 6732 6744 6746
mp 6733 6734 6747
* 95 6
= 6749 1
+ 55 6
* 95 5
+ 6752 95
= 6753 1
+ 57 6
+ 66 5
+ 6756 95
= 6757 1
+ 57 5
s 6759
+ 6756 17
s 6761
= 6762 1
+ 6523 1
s 6764
+ 6525 5
s 6766
= 6767 1
+ 6523 106
+ 6525 6
+ 1 6
= 6770 6771
refl 6769
law 6773
subst 6772 6523 132 6533 6774
= 1 6770
addS 6523 1
law 6777
subst 6776 6769 6765 6778 6774
subst 6768 6769 6727 6775 6779
= 6762 106
+ 6756 1
+ 6538 5
= 6782 6783
+ 1790 5
+ 6785 1
+ 6649 5
= 6786 6787
all 6788
spec 29 56 218
spec 6789 1 6790
spec 6784 5 6791
refl 6760
law 6793
subst 6781 6759 6764 6792 6794
subst 6763 6765 6727 6780 6795
addS 57 5
law 6797
subst 6758 6760 6727 6796 6798
+ 1 95
= 6753 6800
refl 6751
law 6802
subst 6801 55 57 218 6803
subst 6754 6755 6727 6799 6804
mulS 6 1
law 6806
subst 6750 6751 6727 6805 6807
intro 6808
gen 6809
mp 6730 6748 6810
gen 6811
mp 60 6725 6812
intro 6813
= 6019 1
+ 1172 1
+ 6492 5
= 6817 1
= 6817 13
refl 6816
law 6820
subst 6819 1172 0 6497 6821
subst 6818 2 1 6474 6822
mulS 1 0
law 6824
subst 6815 6816 1 6823 6825
gen 6826
mp 54 6814 6827
intro 6828
* 0 106
= 6830 0
imp 49 6831
all 6832
* 0 0
= 6834 0
ind 49
mul0 0
law 6837
mp 6835 6836 6838
* 0 6
= 6840 1
+ 48 0
+ 6696 0
= 6843 1
add0 48
law 6845
subst 6844 48 0 218 6846
mulS 0 1
law 6848
subst 6841 6842 0 6847 6849
intro 6850
gen 6851
mp 6833 6839 6852
mp 50 6829 6853
intro 6854
= 126 25
imp 6856 142
= 4983 8
imp 6858 5530
all 6859
spec 40 17 218
spec 6860 5 6861
spec 6857 1 6862
= 6354 1
= 6367 1
spec 14 5 5118
subst 6865 13 8 6866 218
subst 6864 42 8 6867 6411
mp 36 6863 6868
intro 6869
gen 6870
gen 6871
gen 6872
mp 47 6855 6873
intro 6874
+ 17 106
= 6876 6182
imp 6877 37
imp 38 6878
all 6879
= 5125 5123
imp 6881 151
ind 38
= 17 1
= 267 1
subst 6885 5123 1 5129 218
= 1 267
refl 5125
law 6888
subst 6887 5125 5 6059 6889
subst 6884 5125 1 6886 6890
intro 6891
mp 6882 6883 6892
= 6362 9
inj 25 8
law 6895
+ 125 6
= 6897 1
subst 6898 6182 9 6204 218
= 1 6897
addS 17 1
law 6901
refl 6876
law 6903
subst 6900 6876 6362 6902 6904
subst 6365 6876 9 6899 6905
mp 6894 6896 6906
mp 36 218 6907
intro 6908
intro 6909
gen 6910
mp 6880 6893 6911
gen 6912
gen 6913
mp 41 6875 6914
intro 6915
+ 125 18
= 6917 1
+ 6562 5
= 6919 1
+ 5 17
+ 6921 1
+ 17 125
+ 6923 1
+ 17 126
= 6924 6925
+ 6354 1
+ 125 8
= 6927 6928
all 6929
spec 23 5 218
spec 6930 17 6931
spec 6926 1 6932
= 6919 13
spec 5082 5 5083
refl 19
law 6936
subst 6934 18 6921 6935 6937
subst 6920 6922 31 6933 6938
= 1 6919
+ 6562 1
+ 125 25
= 6941 6942
+ 5943 1
= 6944 5200
all 6945
spec 23 17 218
spec 6946 5 6947
spec 6943 1 6948
subst 6940 19 20 6949 6937
subst 6918 19 31 6939 6950
gen 6951
gen 6952
gen 6953
mp 35 6916 6954
intro 6955
+ 17 13
+ 6354 17
= 1 6958
spec 6946 1 6947
spec 6929 5 6960
refl 26
law 6962
subst 6959 26 6957 6961 6963
= 6917 126
spec 6050 1 6051
refl 20
law 6967
subst 6965 8 13 6966 6968
subst 6918 6957 26 6964 6969
subst 6920 20 26 6970 6949
gen 6971
gen 6972
gen 6973
mp 30 6956 6974
intro 6975
+ 18 106
+ 17 6182
= 6977 6978
imp 21 6979
all 6980
+ 8 0
+ 5 5123
= 6982 6983
ind 21
+ 18 0
= 6986 1
= 18 25
= 1 5125
refl 5123
law 6990
subst 6989 5123 1 5129 6991
refl 8
law 6993
subst 6988 1 5123 6992 6994
add0 8
law 6996
subst 6987 8 6983 6995 6997
mp 6984 6985 6998
+ 6562 6
= 7000 1
s 19
s 6919
= 7003 1
s 20
s 6917
= 7006 1
+ 17 9
+ 125 6199
= 7009 126
refl 7008
law 7011
subst 7010 9 6182 6207 7012
= 1 7009
addS 17 8
law 7015
subst 7014 7008 7005 7016 7012
subst 7007 7008 6978 7013 7017
= 7003 106
refl 7002
law 7020
subst 7019 19 20 218 7021
subst 7004 7005 6978 7018 7022
addS 18 1
law 7024
subst 7001 7002 6978 7023 7025
intro 7026
gen 7027
mp 6981 6999 7028
gen 7029
gen 7030
mp 24 6976 7031
intro 7032
+ 106 5
= 6182 7034
imp 14 7035
all 7036
= 5123 2
ind 14
= 5125 1
+ 0 5
= 1 7041
refl 2
law 7043
subst 7042 2 1 6474 7044
subst 7040 1 2 7045 5129
mp 7038 7039 7046
= 6201 1
s 13
+ 6 17
= 1 7050
spec 11 1 218
spec 10 5 7052
refl 7034
law 7054
subst 7051 7034 7049 7053 7055
= 6199 106
refl 9
law 7058
subst 7057 8 13 218 7059
subst 6200 7049 7034 7056 7060
subst 7048 9 7034 7061 6204
intro 7062
gen 7063
mp 7037 7047 7064
gen 7065
mp 16 7033 7066
intro 7067
+ 6 106
s 6182
= 7069 7070
imp 10 7071
all 7072
+ 106 0
= 7074 5124
ind 10
+ 6 0
= 7077 1
subst 6318 1 5123 6992 5435
add0 106
law 7080
subst 7078 106 5124 7079 7081
mp 7075 7076 7082
+ 95 6
= 7084 1
s 7
+ 95 5
s 7087
= 7088 1
s 9
s 6199
= 7091 106
refl 7090
law 7093
subst 7092 9 6182 6207 7094
= 7088 106
refl 7086
law 7097
subst 7096 7 9 218 7098
subst 7089 7090 7070 7095 7099
addS 6 1
law 7101
subst 7085 7086 7070 7100 7102
intro 7103
gen 7104
mp 7073 7083 7105
gen 7106
mp 12 7068 7107
intro 7108
+ 0 106
= 7110 106
imp 3 7111
all 7112
+ 0 0
= 7114 0
ind 3
add0 0
law 7117
mp 7115 7116 7118
+ 0 6
= 7120 1
s 2
s 7041
= 7123 106
refl 7122
law 7125
subst 7124 2 1 218 7126
addS 0 1
law 7128
subst 7121 7122 106 7127 7129
intro 7130
gen 7131
mp 7113 7119 7132
mp 4 7109 7133"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n6 + 0) = (n7 + 0)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((n6 * n2) + (n7 * n3)) + (((n7 * n4) + (n6 * n5)) + ((((n7 * n0) + (n6 * n1)) * n8) + (((n6 * n0) + (n7 * n1)) * n9)))) = (((n7 * n2) + (n6 * n3)) + (((n6 * n4) + (n7 * n5)) + ((((n6 * n0) + (n7 * n1)) * n8) + (((n7 * n0) + (n6 * n1)) * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((n6 * n2) + (n7 * n3)) + (((n7 * n4) + (n6 * n5)) + ((((n7 * n0) + (n6 * n1)) * n8) + (((n6 * n0) + (n7 * n1)) * n9)))) = (((n7 * n2) + (n6 * n3)) + (((n6 * n4) + (n7 * n5)) + ((((n6 * n0) + (n7 * n1)) * n8) + (((n7 * n0) + (n6 * n1)) * n9))))) → False)) → False) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n6 + 0) = (n7 + 0)) → False) → (((∃ n8 : Nat, (∃ n9 : Nat, ((((n6 * n2) + (n7 * n3)) + (((n7 * n4) + (n6 * n5)) + ((((n7 * n0) + (n6 * n1)) * n8) + (((n6 * n0) + (n7 * n1)) * n9)))) = (((n7 * n2) + (n6 * n3)) + (((n6 * n4) + (n7 * n5)) + ((((n6 * n0) + (n7 * n1)) * n8) + (((n7 * n0) + (n6 * n1)) * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((((n6 * n2) + (n7 * n3)) + (((n7 * n4) + (n6 * n5)) + ((((n7 * n0) + (n6 * n1)) * n8) + (((n6 * n0) + (n7 * n1)) * n9)))) = (((n7 * n2) + (n6 * n3)) + (((n6 * n4) + (n7 * n5)) + ((((n6 * n0) + (n7 * n1)) * n8) + (((n7 * n0) + (n6 * n1)) * n9)))))))))))))))))) :=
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
