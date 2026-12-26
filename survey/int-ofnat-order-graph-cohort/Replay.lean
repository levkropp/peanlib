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
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
+ 0 9
+ 10 1
+ 9 3
= 11 12
imp 13 5
all 14
imp 15 5
imp 8 16
all 17
all 18
imp 16 8
all 20
all 21
s 0
+ 23 1
= 24 3
imp 25 5
all 26
imp 27 5
s 10
+ 29 1
= 30 12
imp 31 5
all 32
imp 33 5
imp 28 34
all 35
all 36
imp 34 28
all 38
all 39
imp 40 5
imp 37 41
imp 42 5
imp 43 5
imp 22 44
imp 45 5
imp 46 5
imp 19 47
imp 48 5"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
imp 166 83
imp 178 158
all 179
all 180
= 96 8
= 20 0
+ 96 20
= 184 11
imp 183 185
imp 182 186
all 187
all 188
all 189
all 190
+ 54 0
= 147 192
all 193
* 1 20
+ 195 0
= 8 196
imp 88 197
all 198
all 199
all 200
v n6
v n5
+ 202 203
= 204 20
+ 111 96
= 206 8
* 202 0
+ 208 111
* 203 0
+ 210 96
+ 209 211
+ 70 8
= 212 213
imp 207 214
imp 205 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
+ 20 1
+ 224 0
+ 1 8
= 225 226
imp 227 83
all 228
imp 229 83
imp 230 92
all 231
all 232
s 224
+ 234 0
= 235 226
imp 236 83
all 237
imp 238 83
imp 166 239
all 240
all 241
imp 239 166
all 243
all 244
imp 245 83
imp 242 246
imp 247 83
imp 248 83
imp 233 249
imp 250 83
imp 92 230
all 252
all 253
hyp
s 226
+ 256 0
= 257 224
imp 258 83
all 259
imp 260 83
imp 261 83
+ 1 20
s 263
+ 264 0
= 265 8
imp 266 83
all 267
imp 268 83
imp 269 83
= 11 263
imp 271 83
all 272
imp 273 83
imp 270 274
+ 8 1
spec 180 5 255
spec 275 276 277
+ 8 224
s 279
+ 280 0
= 281 279
imp 282 83
all 283
imp 284 83
+ 0 276
spec 143 286 255
+ 20 256
+ 288 0
= 289 279
imp 290 83
all 291
imp 292 83
= 281 288
imp 294 83
all 295
imp 296 83
+ 96 1
+ 20 298
s 299
+ 300 0
+ 96 264
= 301 302
imp 303 83
all 304
imp 305 83
+ 302 0
= 307 8
imp 308 83
all 309
imp 310 83
= 301 8
imp 312 83
all 313
imp 314 83
imp 311 315
imp 306 316
+ 111 1
+ 96 318
s 319
+ 320 0
= 321 20
imp 322 83
all 323
imp 324 83
= 321 8
imp 326 83
all 327
imp 328 83
imp 92 329
imp 325 330
all 331
s 5
+ 8 333
s 286
spec 109 335 255
spec 332 334 336
spec 317 286 337
+ 335 1
= 339 334
spec 295 1 255
+ 280 1
= 342 0
* 54 8
+ 344 54
+ 55 345
= 0 288
= 288 0
+ 344 1
+ 51 349
* 1 8
+ 351 54
+ 55 352
+ 350 353
+ 349 352
= 355 345
+ 1 54
= 357 54
* 54 20
+ 359 1
+ 195 54
+ 360 361
+ 359 54
= 362 363
+ 51 360
+ 55 361
+ 365 366
+ 55 363
= 367 368
imp 364 369
imp 358 370
* 54 96
+ 372 1
* 1 96
+ 374 54
+ 373 375
= 376 8
+ 51 373
+ 55 375
+ 378 379
+ 55 8
= 380 381
imp 377 382
imp 358 383
all 384
= 357 20
* 54 111
+ 387 1
* 1 111
+ 389 54
+ 388 390
= 391 8
+ 51 388
+ 55 390
+ 393 394
= 395 213
imp 392 396
imp 386 397
all 398
all 399
* 54 203
+ 401 1
+ 402 96
= 403 8
+ 51 402
+ 55 96
+ 405 406
= 407 213
imp 404 408
imp 386 409
all 410
all 411
all 412
+ 51 111
+ 414 406
= 415 213
imp 207 416
imp 386 417
all 418
all 419
all 420
all 421
+ 1 203
= 423 20
+ 414 211
= 425 213
imp 207 426
imp 424 427
all 428
all 429
all 430
all 431
all 432
spec 222 1 255
spec 433 54 434
spec 422 349 435
spec 413 352 436
spec 400 54 437
spec 385 345 438
spec 371 0 439
spec 6 54 255
mp 358 440 441
+ 54 1
= 443 54
+ 55 1
+ 51 54
+ 445 446
+ 55 54
= 447 448
imp 358 449
imp 444 450
= 357 8
= 447 381
imp 452 453
imp 444 454
all 455
= 443 20
= 447 213
imp 452 458
imp 457 459
all 460
all 461
+ 1 96
= 463 8
+ 51 96
+ 445 465
= 466 213
imp 464 467
imp 457 468
all 469
all 470
all 471
+ 55 111
+ 473 465
= 474 213
imp 207 475
imp 457 476
all 477
all 478
all 479
all 480
+ 54 203
= 482 20
+ 473 211
= 484 213
imp 207 485
imp 483 486
all 487
all 488
all 489
all 490
all 491
spec 222 54 255
spec 492 1 493
spec 481 1 494
spec 472 54 495
spec 462 54 496
spec 456 54 497
spec 451 8 498
spec 3 54 255
mp 444 499 500
mp 358 501 441
mp 356 442 502
= 333 353
= 8 350
+ 351 360
= 20 506
= 256 0
+ 506 0
= 288 509
imp 508 510
imp 507 511
= 264 0
= 302 11
imp 513 514
imp 182 515
all 516
= 111 8
= 117 11
imp 183 519
imp 518 520
all 521
all 522
spec 190 8 255
spec 523 333 524
spec 517 350 525
spec 512 353 526
= 0 506
= 506 0
spec 6 8 255
+ 1 349
+ 1 360
= 532 5
= 360 0
add0 8
law 535
= 360 2
spec 56 8 255
refl 349
law 539
subst 537 344 8 538 540
subst 534 276 8 536 541
refl 531
law 543
subst 533 349 8 542 544
+ 0 360
= 506 546
spec 52 0 255
refl 350
law 549
subst 547 51 1 548 550
subst 529 531 226 545 551
subst 529 226 8 530 552
subst 528 350 8 553 550
mp 505 527 554
+ 54 5
+ 54 226
= 557 0
+ 51 352
+ 351 1
+ 55 560
+ 559 561
+ 352 560
= 563 352
+ 195 1
+ 361 565
= 566 361
+ 51 361
+ 55 565
+ 568 569
= 570 366
imp 567 571
imp 358 572
+ 374 1
+ 375 574
= 575 8
+ 51 375
+ 55 574
+ 577 578
= 579 381
imp 576 580
imp 358 581
all 582
+ 389 1
+ 390 584
= 585 8
+ 51 390
+ 55 584
+ 587 588
= 589 213
imp 586 590
imp 386 591
all 592
all 593
* 1 203
+ 595 54
+ 596 96
= 597 8
+ 51 596
+ 599 406
= 600 213
imp 598 601
imp 386 602
all 603
all 604
all 605
spec 422 352 435
spec 606 560 607
spec 594 54 608
spec 583 352 609
spec 573 0 610
mp 358 611 441
+ 1 1
= 613 1
+ 51 1
+ 446 615
= 616 446
imp 444 617
imp 614 618
= 443 8
+ 51 8
= 616 621
imp 620 622
imp 614 623
all 624
= 613 20
= 616 213
imp 620 627
imp 626 628
all 629
all 630
+ 54 96
= 632 8
+ 446 465
= 634 213
imp 633 635
imp 626 636
all 637
all 638
all 639
+ 414 465
= 641 213
imp 207 642
imp 626 643
all 644
all 645
all 646
all 647
spec 433 1 434
spec 648 54 649
spec 640 1 650
spec 631 1 651
spec 625 54 652
spec 619 8 653
spec 3 1 255
mp 614 654 655
mp 444 656 500
mp 564 612 657
= 5 561
= 54 559
+ 351 361
= 54 661
= 226 0
+ 661 0
= 557 664
imp 663 665
imp 662 666
= 54 8
= 263 0
+ 54 263
= 670 11
imp 669 671
imp 668 672
all 673
+ 54 20
= 675 11
imp 183 676
imp 668 677
all 678
all 679
spec 190 54 255
spec 680 5 681
spec 674 559 682
spec 667 561 683
= 54 352
= 54 0
+ 351 0
= 54 687
imp 686 688
spec 200 0 255
spec 199 54 690
spec 689 352 691
= 54 54
= 54 196
imp 686 694
+ 374 0
= 8 696
imp 88 697
all 698
spec 200 8 255
spec 699 54 700
spec 695 54 701
refl 54
law 703
mp 693 702 704
mp 685 692 705
mp 660 684 706
+ 51 560
+ 708 561
+ 560 560
= 710 560
+ 565 565
= 712 565
+ 51 565
+ 714 569
= 715 569
imp 713 716
imp 358 717
+ 574 574
= 719 8
+ 51 574
+ 721 578
= 722 381
imp 720 723
imp 358 724
all 725
+ 584 584
= 727 8
+ 51 584
+ 729 588
= 730 213
imp 728 731
imp 386 732
all 733
all 734
+ 595 1
+ 736 96
= 737 8
+ 51 736
+ 739 406
= 740 213
imp 738 741
imp 386 742
all 743
all 744
all 745
spec 422 560 435
spec 746 560 747
spec 735 54 748
spec 726 560 749
spec 718 0 750
mp 358 751 441
+ 615 615
= 753 615
imp 614 754
imp 614 755
= 613 8
= 753 621
imp 757 758
imp 614 759
all 760
= 753 213
imp 757 762
imp 626 763
all 764
all 765
+ 615 465
= 767 213
imp 464 768
imp 626 769
all 770
all 771
all 772
spec 648 1 649
spec 773 1 774
spec 766 1 775
spec 761 1 776
spec 756 8 777
mp 614 778 655
mp 614 779 655
mp 711 752 780
= 0 561
= 1 708
+ 351 565
= 1 784
+ 784 0
= 226 786
imp 88 787
imp 785 788
= 1 8
= 263 11
imp 183 791
imp 790 792
all 793
all 794
spec 190 1 255
spec 795 0 796
spec 794 708 797
spec 789 561 798
= 1 560
= 1 0
= 1 687
imp 801 802
spec 199 1 690
spec 803 560 804
= 1 1
= 1 196
imp 801 807
spec 699 1 700
spec 808 1 809
refl 1
law 811
mp 806 810 812
mp 800 805 813
mp 783 799 814
+ 344 565
= 0 816
= 816 0
add0 0
law 819
+ 0 560
+ 8 565
= 822 11
= 565 0
add0 1
law 825
= 565 2
spec 52 8 255
refl 560
law 829
subst 827 351 1 828 830
subst 824 613 1 826 831
refl 821
law 833
subst 823 560 1 832 834
+ 0 565
= 816 836
spec 56 0 255
refl 561
law 839
subst 837 55 0 838 840
subst 818 821 2 835 841
subst 818 2 0 820 842
subst 817 561 0 843 840
mp 782 815 844
subst 663 709 561 781 845
mp 659 707 846
subst 558 562 353 658 847
spec 193 5 255
subst 508 556 353 848 849
mp 504 555 850
subst 348 354 346 503 851
refl 334
law 853
subst 347 334 346 852 854
+ 346 708
+ 345 560
= 857 345
+ 363 565
= 859 363
+ 368 714
= 861 368
imp 860 862
imp 444 863
+ 372 54
+ 865 574
= 866 8
+ 55 865
+ 868 721
= 869 381
imp 867 870
imp 444 871
all 872
+ 387 54
+ 874 584
= 875 8
+ 55 874
+ 877 729
= 878 213
imp 876 879
imp 457 880
all 881
all 882
+ 401 54
+ 884 96
= 885 8
+ 55 884
+ 887 465
= 888 213
imp 886 889
imp 457 890
all 891
all 892
all 893
spec 481 345 494
spec 894 560 895
spec 883 54 896
spec 873 345 897
spec 864 0 898
mp 444 899 500
+ 448 615
= 901 448
imp 444 902
imp 444 903
= 901 381
imp 620 905
imp 444 906
all 907
= 901 213
imp 620 909
imp 457 910
all 911
all 912
+ 448 465
= 914 213
imp 633 915
imp 457 916
all 917
all 918
all 919
spec 481 54 494
spec 920 1 921
spec 913 54 922
spec 908 54 923
spec 904 8 924
mp 444 925 500
mp 444 926 500
mp 858 900 927
= 335 346
+ 344 363
= 280 930
+ 930 0
= 342 932
imp 801 933
imp 931 934
= 300 8
+ 300 1
= 937 11
imp 801 938
imp 936 939
all 940
= 320 8
+ 320 20
= 943 11
imp 183 944
imp 942 945
all 946
all 947
spec 190 335 255
spec 948 1 949
spec 941 346 950
spec 935 708 951
= 280 0
+ 54 286
+ 54 279
= 955 0
+ 55 349
+ 559 957
+ 352 349
= 959 345
+ 361 360
= 961 363
+ 55 360
+ 568 963
= 964 368
imp 962 965
imp 358 966
+ 375 373
= 968 8
+ 55 373
+ 577 970
= 971 381
imp 969 972
imp 358 973
all 974
+ 390 388
= 976 8
+ 55 388
+ 587 978
= 979 213
imp 977 980
imp 386 981
all 982
all 983
spec 606 349 607
spec 984 54 985
spec 975 345 986
spec 967 0 987
mp 358 988 441
+ 446 445
= 990 448
imp 444 991
imp 358 992
= 990 381
imp 620 994
imp 358 995
all 996
= 990 213
imp 620 998
imp 386 999
all 1000
all 1001
+ 446 406
= 1003 213
imp 633 1004
imp 386 1005
all 1006
all 1007
all 1008
spec 422 54 435
spec 1009 1 1010
spec 1002 54 1011
spec 997 54 1012
spec 993 8 1013
mp 358 1014 441
mp 444 1015 500
mp 960 989 1016
= 286 957
= 279 0
= 955 664
imp 1019 1020
imp 662 1021
= 299 0
+ 54 299
= 1024 11
imp 1023 1025
imp 668 1026
all 1027
spec 680 286 681
spec 1028 559 1029
spec 1022 957 1030
mp 660 1031 706
+ 561 350
+ 560 349
= 1034 349
+ 565 360
= 1036 360
+ 569 365
= 1038 963
imp 1037 1039
imp 444 1040
+ 574 373
= 1042 8
+ 578 378
= 1044 381
imp 1043 1045
imp 444 1046
all 1047
+ 584 388
= 1049 8
+ 588 393
= 1051 213
imp 1050 1052
imp 457 1053
all 1054
all 1055
+ 55 736
+ 1057 465
= 1058 213
imp 738 1059
imp 457 1060
all 1061
all 1062
all 1063
spec 481 560 494
spec 1064 349 1065
spec 1056 54 1066
spec 1048 349 1067
spec 1041 0 1068
mp 444 1069 500
+ 615 445
= 1071 445
imp 614 1072
imp 358 1073
= 1071 381
imp 757 1075
imp 358 1076
all 1077
= 1071 213
imp 757 1079
imp 386 1080
all 1081
all 1082
+ 615 406
= 1084 213
imp 464 1085
imp 386 1086
all 1087
all 1088
all 1089
spec 422 1 435
spec 1090 1 1091
spec 1083 54 1092
spec 1078 1 1093
spec 1074 8 1094
mp 358 1095 441
mp 614 1096 655
mp 1035 1070 1097
= 276 350
= 8 816
= 224 0
+ 816 0
= 279 1102
imp 1101 1103
imp 1100 1104
= 298 0
= 299 11
imp 1106 1107
imp 40 1108
all 1109
spec 190 0 255
spec 189 276 1111
spec 1110 561 1112
spec 1105 350 1113
mp 782 1114 844
+ 350 708
+ 349 560
= 1117 349
+ 360 565
= 1119 360
+ 365 714
= 1121 365
imp 1120 1122
imp 614 1123
+ 373 574
= 1125 8
+ 378 721
= 1127 621
imp 1126 1128
imp 614 1129
all 1130
+ 388 584
= 1132 8
+ 393 729
= 1134 213
imp 1133 1135
imp 626 1136
all 1137
all 1138
+ 405 465
= 1140 213
imp 404 1141
imp 626 1142
all 1143
all 1144
all 1145
spec 648 349 649
spec 1146 560 1147
spec 1139 1 1148
spec 1131 349 1149
spec 1124 0 1150
mp 614 1151 655
+ 445 615
= 1153 445
imp 614 1154
imp 444 1155
= 1153 381
imp 757 1157
imp 444 1158
all 1159
= 1153 213
imp 757 1161
imp 457 1162
all 1163
all 1164
spec 472 1 495
spec 1165 54 1166
spec 1160 1 1167
spec 1156 8 1168
mp 444 1169 500
mp 614 1170 655
mp 1118 1152 1171
= 224 509
imp 801 1173
imp 507 1174
= 298 11
imp 801 1176
imp 182 1177
all 1178
spec 523 1 524
spec 1179 350 1180
spec 1175 708 1181
mp 505 1182 554
mp 783 1183 814
subst 1101 1116 350 1172 1184
mp 1099 1115 1185
subst 1019 1033 957 1098 1186
mp 1018 1032 1187
subst 956 958 346 1017 1188
spec 193 286 255
subst 953 954 346 1189 1190
mp 929 952 1191
mp 783 1192 814
subst 343 856 346 928 1193
subst 343 346 334 855 1194
mp 340 341 1195
intro 1196
mp 297 338 1197
= 307 21
imp 1199 83
all 1200
imp 1201 83
imp 269 1202
imp 101 1203
+ 203 0
= 1205 96
imp 1206 83
all 1207
imp 1208 83
+ 203 20
+ 1210 0
= 1211 119
imp 1212 83
all 1213
imp 1214 83
imp 92 1215
imp 1209 1216
all 1217
all 1218
spec 128 8 255
spec 1219 0 1220
spec 126 333 1221
spec 1204 276 1222
mp 92 1223 255
mp 261 1224 255
mp 293 1198 1225
mp 285 287 1226
intro 1227
mp 262 278 1228
intro 1229
gen 1230
gen 1231
mp 254 255 1232
imp 174 83
spec 180 0 255
spec 179 8 1235
+ 226 20
s 1237
+ 1238 0
= 1239 1237
imp 1240 83
all 1241
imp 1242 83
+ 5 8
spec 143 1244 255
+ 224 9
+ 1246 0
= 1247 1237
imp 1248 83
all 1249
imp 1250 83
= 1239 1246
imp 1252 83
all 1253
imp 1254 83
+ 263 96
s 1256
+ 1257 0
+ 298 130
= 1258 1259
imp 1260 83
all 1261
imp 1262 83
+ 1259 0
= 1264 8
imp 1265 83
all 1266
imp 1267 83
= 1258 8
imp 1269 83
all 1270
imp 1271 83
imp 1268 1272
imp 1263 1273
+ 463 111
s 1275
+ 1276 0
= 1277 20
imp 1278 83
all 1279
imp 1280 83
= 1277 8
imp 1282 83
all 1283
imp 1284 83
imp 92 1285
imp 1281 1286
all 1287
+ 276 147
s 1244
spec 109 1290 255
spec 1288 1289 1291
spec 1274 1244 1292
+ 1290 1
= 1294 1289
spec 1253 1 255
+ 1238 1
= 1297 0
= 0 1246
= 1246 0
= 147 353
= 224 506
= 9 0
= 1246 509
imp 1303 1304
imp 1302 1305
= 298 8
= 130 0
= 1259 11
imp 1308 1309
imp 1307 1310
all 1311
= 318 8
+ 318 20
= 1314 11
imp 183 1315
imp 1313 1316
all 1317
all 1318
spec 190 276 255
spec 1319 147 1320
spec 1312 350 1321
spec 1306 353 1322
mp 1099 1323 1185
+ 54 8
= 1325 0
= 1325 664
imp 88 1327
imp 662 1328
spec 680 0 681
spec 679 559 1330
spec 1329 561 1331
mp 660 1332 706
mp 782 1333 844
subst 1326 562 353 658 1334
spec 193 0 255
subst 1303 192 353 1335 1336
mp 1301 1324 1337
subst 1300 354 346 503 1338
refl 1289
law 1340
subst 1299 1289 346 1339 1341
= 1290 346
= 1238 930
= 1297 932
imp 801 1345
imp 1344 1346
= 1257 8
+ 1257 1
= 1349 11
imp 801 1350
imp 1348 1351
all 1352
= 1276 8
+ 1276 20
= 1355 11
imp 183 1356
imp 1354 1357
all 1358
all 1359
spec 190 1290 255
spec 1360 1 1361
spec 1353 346 1362
spec 1347 708 1363
= 1238 0
+ 54 1244
+ 54 1237
= 1367 0
= 1244 957
= 1237 0
= 1367 664
imp 1370 1371
imp 662 1372
= 1256 0
+ 54 1256
= 1375 11
imp 1374 1376
imp 668 1377
all 1378
spec 680 1244 681
spec 1379 559 1380
spec 1373 957 1381
mp 660 1382 706
= 226 816
= 1237 1102
imp 183 1385
imp 1384 1386
= 263 8
= 96 0
= 1256 11
imp 1389 1390
imp 1388 1391
all 1392
+ 463 20
= 1394 11
imp 183 1395
imp 464 1396
all 1397
all 1398
spec 190 5 255
spec 1399 8 1400
spec 1393 561 1401
spec 1387 350 1402
mp 659 1403 846
mp 505 1404 554
subst 1370 1033 957 1098 1405
mp 1369 1383 1406
subst 1368 958 346 1017 1407
spec 193 1244 255
subst 1365 1366 346 1408 1409
mp 1343 1364 1410
mp 783 1411 814
subst 1298 856 346 928 1412
subst 1298 346 1289 1342 1413
mp 1295 1296 1414
intro 1415
mp 1255 1293 1416
+ 298 0
= 1418 263
imp 1419 83
all 1420
imp 1421 83
+ 263 8
= 1264 1423
imp 1424 83
all 1425
imp 1426 83
imp 166 1427
imp 1422 1428
+ 318 0
= 1430 463
imp 1431 83
all 1432
imp 1433 83
+ 1314 0
+ 463 8
= 1435 1436
imp 1437 83
all 1438
imp 1439 83
imp 92 1440
imp 1434 1441
all 1442
+ 203 1
+ 1444 0
= 1445 96
imp 1446 83
all 1447
imp 1448 83
+ 1444 20
+ 1450 0
= 1451 119
imp 1452 83
all 1453
imp 1454 83
imp 92 1455
imp 1449 1456
all 1457
all 1458
spec 128 276 255
spec 1459 5 1460
spec 1443 147 1461
spec 1429 8 1462
mp 230 1463 255
mp 174 1464 255
mp 1251 1417 1465
mp 1243 1245 1466
intro 1467
mp 1234 1236 1468
intro 1469
gen 1470
gen 1471
mp 233 255 1472
+ 226 0
= 1474 224
imp 1475 83
all 1476
imp 1477 83
imp 1478 83
+ 263 0
= 1480 8
imp 1481 83
all 1482
imp 1483 83
imp 1484 83
= 10 263
imp 1486 83
all 1487
imp 1488 83
imp 1485 1489
spec 176 5 255
spec 1490 276 1491
+ 130 226
+ 1493 0
= 1494 279
imp 1495 83
all 1496
imp 1497 83
= 281 1493
imp 1499 83
all 1500
imp 1501 83
s 96
+ 1503 263
= 301 1504
imp 1505 83
all 1506
imp 1507 83
+ 1504 0
= 1509 8
imp 1510 83
all 1511
imp 1512 83
imp 1513 315
imp 1508 1514
+ 9 5
spec 332 1516 336
spec 1515 286 1517
= 339 1516
spec 1500 1 255
= 0 1493
= 1493 0
+ 51 345
+ 1523 561
+ 51 363
+ 1525 569
= 1526 368
imp 860 1527
imp 358 1528
+ 51 865
+ 1530 578
= 1531 381
imp 867 1532
imp 358 1533
all 1534
+ 51 874
+ 1536 588
= 1537 213
imp 876 1538
imp 386 1539
all 1540
all 1541
+ 51 884
+ 1543 406
= 1544 213
imp 886 1545
imp 386 1546
all 1547
all 1548
all 1549
spec 422 345 435
spec 1550 560 1551
spec 1542 54 1552
spec 1535 345 1553
spec 1529 0 1554
mp 358 1555 441
mp 858 1556 927
= 9 1523
+ 351 363
= 130 1559
+ 1559 0
= 1493 1561
imp 663 1562
imp 1560 1563
= 1503 8
= 1504 11
imp 669 1566
imp 1565 1567
all 1568
s 111
= 1570 8
+ 1570 20
= 1572 11
imp 183 1573
imp 1571 1574
all 1575
all 1576
spec 190 9 255
spec 1577 5 1578
spec 1569 1523 1579
spec 1564 561 1580
= 675 0
+ 559 350
+ 568 365
= 1584 1525
imp 962 1585
imp 614 1586
+ 577 378
= 1588 621
imp 969 1589
imp 614 1590
all 1591
+ 587 393
= 1593 213
imp 977 1594
imp 626 1595
all 1596
all 1597
+ 599 465
= 1599 213
imp 598 1600
imp 626 1601
all 1602
all 1603
all 1604
spec 648 352 649
spec 1605 349 1606
spec 1598 1 1607
spec 1592 345 1608
spec 1587 0 1609
mp 614 1610 655
mp 960 1611 1016
= 675 664
imp 183 1613
imp 662 1614
= 632 11
imp 1389 1616
imp 668 1617
all 1618
spec 680 8 681
spec 1619 559 1620
spec 1615 350 1621
mp 660 1622 706
mp 505 1623 554
subst 1582 1583 1523 1612 1624
spec 193 8 255
subst 1308 1325 1523 1625 1626
mp 1558 1581 1627
mp 659 1628 846
subst 1522 1524 346 1557 1629
refl 1516
law 1631
subst 1521 1516 346 1630 1632
subst 343 346 1516 1633 1194
mp 1519 1520 1634
intro 1635
mp 1502 1518 1636
+ 1503 0
= 1638 20
imp 1639 83
all 1640
imp 1641 83
= 1509 21
imp 1643 83
all 1644
imp 1645 83
imp 1484 1646
imp 1642 1647
+ 1570 0
= 1649 96
imp 1650 83
all 1651
imp 1652 83
+ 1572 0
= 1654 119
imp 1655 83
all 1656
imp 1657 83
imp 92 1658
imp 1653 1659
all 1660
s 203
+ 1662 0
= 1663 96
imp 1664 83
all 1665
imp 1666 83
+ 1662 20
+ 1668 0
= 1669 119
imp 1670 83
all 1671
imp 1672 83
imp 92 1673
imp 1667 1674
all 1675
all 1676
spec 128 9 255
spec 1677 0 1678
spec 1661 5 1679
spec 1648 276 1680
mp 166 1681 255
mp 1478 1682 255
mp 1498 1637 1683
mp 285 287 1684
intro 1685
mp 1479 1492 1686
intro 1687
gen 1688
gen 1689
mp 242 255 1690
imp 158 83
spec 176 0 255
spec 175 8 1693
+ 234 8
+ 1695 0
= 1696 1237
imp 1697 83
all 1698
imp 1699 83
= 1239 1695
imp 1701 83
all 1702
imp 1703 83
s 298
+ 1705 20
= 1258 1706
imp 1707 83
all 1708
imp 1709 83
+ 1706 0
= 1711 8
imp 1712 83
all 1713
imp 1714 83
imp 1715 1272
imp 1710 1716
s 276
+ 1718 0
spec 1288 1719 1291
spec 1717 1244 1720
= 1294 1719
spec 1702 1 255
= 0 1695
= 1695 0
= 1718 1523
= 234 1559
= 1695 1561
imp 88 1728
imp 1727 1729
= 1705 8
= 1706 11
imp 183 1732
imp 1731 1733
all 1734
s 318
= 1736 8
+ 1736 20
= 1738 11
imp 183 1739
imp 1737 1740
all 1741
all 1742
spec 190 1718 255
spec 1743 0 1744
spec 1735 1523 1745
spec 1730 561 1746
= 234 0
+ 54 276
+ 54 224
= 1750 0
= 1750 664
imp 1101 1752
imp 662 1753
+ 54 298
= 1755 11
imp 1106 1756
imp 668 1757
all 1758
spec 680 276 681
spec 1759 559 1760
spec 1754 350 1761
mp 660 1762 706
mp 1099 1763 1185
subst 1751 1583 1523 1612 1764
spec 193 276 255
subst 1748 1749 1523 1765 1766
mp 1726 1747 1767
mp 782 1768 844
subst 1725 1524 346 1557 1769
refl 1719
law 1771
subst 1724 1719 346 1770 1772
subst 1298 346 1719 1773 1413
mp 1722 1723 1774
intro 1775
mp 1704 1721 1776
+ 1705 0
= 1778 263
imp 1779 83
all 1780
imp 1781 83
= 1711 1423
imp 1783 83
all 1784
imp 1785 83
imp 92 1786
imp 1782 1787
+ 1736 0
= 1789 463
imp 1790 83
all 1791
imp 1792 83
+ 1738 0
= 1794 1436
imp 1795 83
all 1796
imp 1797 83
imp 92 1798
imp 1793 1799
all 1800
s 1444
+ 1802 0
= 1803 96
imp 1804 83
all 1805
imp 1806 83
+ 1802 20
+ 1808 0
= 1809 119
imp 1810 83
all 1811
imp 1812 83
imp 92 1813
imp 1807 1814
all 1815
all 1816
spec 128 1718 255
spec 1817 5 1818
spec 1801 0 1819
spec 1788 8 1820
mp 239 1821 255
mp 158 1822 255
mp 1700 1777 1823
mp 1243 1245 1824
intro 1825
mp 1692 1694 1826
intro 1827
gen 1828
gen 1829
mp 245 1691 1830
intro 1831
mp 248 1473 1832
intro 1833
mp 251 1233 1834
intro 1835
intro 1836
v n7
* 1838 8
+ 1839 203
* 202 8
+ 1841 111
+ 1840 1842
= 1843 0
* 204 0
+ 1845 206
+ 1838 202
* 1847 8
+ 203 111
+ 1848 1849
= 1850 0
+ 70 206
* 96 8
+ 1853 1849
+ 1853 0
= 1854 1855
refl 1852
law 1857
subst 1856 206 8 255 1858
+ 64 1849
= 1850 1860
refl 1846
law 1862
subst 1861 204 20 255 1863
subst 1851 1852 213 1859 1864
* 0 203
* 0 202
+ 96 111
+ 1867 1868
+ 1866 1869
= 0 1850
+ 1866 1867
+ 1872 1868
* 8 202
* 8 1838
+ 1874 1875
+ 1876 0
+ 1875 0
+ 1874 1878
= 1877 1879
* 20 1838
+ 1881 8
+ 1882 0
+ 1881 11
= 1883 1884
all 1885
spec 26 1866 255
spec 1886 1867 1887
spec 1880 1868 1888
+ 1872 206
+ 1876 1849
= 1891 1877
+ 0 203
= 1205 1893
spec 18 111 255
spec 1894 96 1895
refl 1890
law 1897
subst 1892 206 1868 1896 1898
+ 0 1849
= 1850 1900
= 1848 0
+ 203 202
* 1903 0
+ 202 1838
* 1905 8
= 1906 0
+ 210 208
+ 1841 1839
= 1909 0
+ 1866 208
+ 1874 1839
+ 1874 0
= 1912 1913
* 1838 0
* 0 1838
= 1915 1916
spec 66 202 255
spec 1917 0 1918
refl 1911
law 1920
subst 1914 208 1867 1919 1921
+ 0 1839
= 1909 1923
= 208 1867
spec 66 203 255
spec 1925 0 1926
refl 1908
law 1928
subst 1924 210 1866 1927 1929
subst 1910 1911 1872 1922 1930
* 1905 0
+ 208 1915
= 1932 1933
+ 1838 8
* 1935 0
+ 1915 59
= 1936 1937
all 1938
spec 80 203 255
spec 1939 202 1940
spec 1934 0 1941
subst 1907 1908 1872 1931 1942
= 1848 64
+ 1838 0
+ 0 1838
= 1945 1946
spec 18 202 255
spec 1947 203 1948
refl 1845
law 1950
subst 1944 204 1903 1949 1951
subst 1902 1904 1872 1943 1952
subst 1901 1845 1872 1953 1863
subst 1851 1890 1873 1899 1954
subst 1851 1873 1870 1889 1955
subst 1871 1846 1870 1956 1863
+ 1867 111
+ 1866 96
+ 1958 1959
+ 1875 203
+ 1874 111
+ 1961 1962
= 1963 0
+ 1866 1868
+ 1867 1965
+ 1875 1913
= 1967 1879
v n8
* 20 1969
+ 1970 11
+ 1970 0
+ 8 1972
= 1971 1973
all 1974
spec 37 1867 255
spec 1975 1866 1976
spec 1968 1868 1977
+ 111 1959
+ 1867 1979
+ 203 1962
+ 1875 1981
= 1982 1878
= 1981 0
+ 1866 206
+ 1874 1849
= 1986 1913
refl 1985
law 1988
subst 1987 206 1868 1896 1989
+ 203 1913
+ 1874 1205
= 1991 1992
+ 202 11
+ 202 0
+ 8 1995
= 1994 1996
all 1997
spec 37 111 255
spec 1998 1866 1999
spec 1993 96 2000
subst 1984 1985 1965 1990 2001
refl 1980
law 2003
subst 1983 1979 1965 2002 2004
+ 1961 0
+ 1875 1205
= 2006 2007
+ 1970 8
+ 2009 0
= 2010 1971
all 2011
spec 26 1867 255
spec 2012 111 2013
spec 2008 1959 2014
subst 1964 1980 1966 2005 2015
subst 1964 1966 1870 1978 2016
+ 1958 211
+ 1961 1842
= 2019 2006
+ 0 111
= 1842 2021
refl 211
law 2023
subst 2022 210 1866 1927 2024
refl 2018
law 2026
subst 2020 211 1959 2025 2027
+ 0 1842
= 1843 2029
= 1840 1893
refl 209
law 2032
subst 2031 208 1867 1919 2033
refl 212
law 2035
subst 2030 209 1958 2034 2036
subst 1844 2018 1960 2028 2037
subst 1844 1960 1870 2017 2038
subst 1844 1870 1846 1957 2039
subst 1844 1846 213 1865 2040
intro 2041
intro 2042
gen 2043
gen 2044
gen 2045
gen 2046
gen 2047
gen 2048
gen 2049
mp 223 1837 2050
intro 2051
+ 374 8
= 0 2053
= 2053 0
spec 6 0 255
= 2053 16
spec 52 20 255
refl 196
law 2059
subst 2057 195 1 2058 2060
subst 2055 5 0 2056 2061
subst 2054 196 0 2062 2060
subst 183 0 196 2063 255
intro 2064
gen 2065
gen 2066
gen 2067
mp 201 2052 2068
intro 2069
+ 0 54
spec 18 0 255
spec 17 54 2072
+ 8 54
= 0 2074
= 2074 0
s 2
= 1718 147
refl 2077
law 2079
subst 2078 2 0 820 2080
addS 0 1
law 2082
subst 2076 2077 147 2081 2083
refl 2071
law 2085
subst 2075 2071 147 2084 2086
subst 1303 2071 192 2073 2087
gen 2088
mp 194 2070 2089
intro 2090
= 206 0
+ 8 20
+ 20 96
= 2094 28
refl 2093
law 2096
subst 2095 20 0 255 2097
+ 0 96
= 206 2099
refl 184
law 2101
subst 2100 96 8 255 2102
subst 2092 2093 11 2098 2103
intro 2104
intro 2105
gen 2106
gen 2107
gen 2108
gen 2109
mp 191 2091 2110
intro 2111
mp 1692 1694 255
mp 166 255 2113
intro 2114
dne 2115
intro 2116
gen 2117
gen 2118
mp 181 2112 2119
intro 2120
= 0 8
imp 2122 83
spec 169 0 255
spec 168 8 2124
imp 105 83
= 11 96
imp 2127 83
all 2128
imp 2129 83
imp 2126 2130
spec 160 8 255
spec 2131 0 2132
mp 154 2133 255
mp 158 2125 2134
imp 183 105
spec 94 8 255
spec 2136 0 2137
refl 0
law 2139
subst 2122 0 8 255 2140
mp 88 2138 2141
mp 92 255 2142
intro 2143
mp 2123 2135 2144
intro 2145
gen 2146
gen 2147
mp 177 2121 2148
intro 2149
spec 152 0 255
mp 146 2151 255
spec 1651 0 255
+ 1570 8
= 2154 0
= 0 96
= 0 117
refl 119
law 2158
subst 2157 119 20 255 2159
refl 20
law 2161
subst 2156 20 119 2160 2162
= 2154 112
= 0 20
refl 8
law 2166
subst 2165 8 147 255 2167
+ 54 2099
+ 96 147
+ 111 9
= 0 2171
= 2171 0
+ 96 192
+ 111 1325
= 2175 0
+ 54 97
+ 111 8
+ 54 2178
= 2179 192
= 112 2021
spec 18 96 255
spec 2181 0 2182
refl 2177
law 2184
subst 2180 97 2099 2183 2185
+ 111 192
+ 54 112
= 2187 2188
+ 203 11
+ 8 1205
= 2190 2191
all 2192
spec 37 96 255
spec 2193 54 2194
spec 2189 0 2195
subst 2176 2177 2169 2186 2196
= 2171 112
refl 2170
law 2199
subst 2198 147 192 2088 2200
subst 2173 2174 2169 2197 2201
subst 2172 2170 2169 2202 2200
+ 632 0
+ 54 111
+ 2205 8
= 2206 0
+ 2205 0
= 2208 2188
+ 1325 0
+ 54 11
= 2210 2211
all 2212
spec 26 54 255
spec 2213 96 2214
spec 2209 0 2215
subst 2207 2177 2169 2186 2216
= 2154 16
= 1570 0
+ 96 54
spec 2181 54 2182
+ 111 54
= 0 2222
= 2222 0
= 1736 147
add0 96
law 2226
refl 1705
law 2228
subst 2225 298 96 2227 2229
addS 96 1
law 2231
subst 2224 1705 1503 2230 2232
refl 2220
law 2234
subst 2223 2220 1503 2233 2235
subst 2219 2220 632 2221 2236
refl 1638
law 2238
subst 2218 1503 632 2237 2239
subst 2155 2204 2169 2217 2240
subst 2155 2169 2170 2203 2241
subst 2164 147 8 2168 2242
subst 2155 119 20 2163 2243
mp 1639 2153 2244
intro 2245
mp 1653 255 2246
intro 2247
gen 2248
mp 150 2152 2249
intro 2250
dne 2251
mp 1642 255 2252
intro 2253
= 96 97
subst 2122 0 1 255 2140
= 0 298
add0 20
law 2258
refl 224
law 2260
subst 2257 224 20 2259 2261
subst 2255 1 0 2256 2262
subst 1389 28 8 255 2263
mp 40 255 2264
intro 2265
dne 2266
mp 1642 255 2267
intro 2268
mp 146 2254 2269
intro 2270
dne 2271
mp 1642 255 2272
intro 2273
gen 2274
mp 91 255 2275
intro 2276
dne 2277
intro 2278
intro 2279
gen 2280
gen 2281
mp 170 2150 2282
intro 2283
= 11 130
imp 2285 83
all 2286
imp 2287 83
imp 178 2288
all 2289
imp 160 2290
all 2291
imp 86 83
= 11 1
imp 2294 83
all 2295
imp 2296 83
imp 2293 2297
all 2298
ind 160
spec 86 0 255
mp 86 255 2301
intro 2302
dne 2303
intro 2304
gen 2305
mp 2299 2300 2306
= 28 1503
imp 2308 83
all 2309
imp 2310 83
= 11 1570
imp 2312 83
all 2313
imp 2314 83
spec 137 0 255
spec 136 20 2316
= 112 8
imp 2318 83
all 2319
imp 2320 83
imp 2321 83
= 11 111
imp 2323 83
all 2324
imp 2325 83
imp 2322 2326
spec 2327 0 255
= 1649 8
imp 2329 83
all 2330
imp 2331 83
= 1649 9
imp 2333 83
all 2334
imp 2335 83
imp 2321 2336
spec 137 20 255
spec 2337 0 2338
mp 105 2339 255
subst 2332 147 8 2168 2340
mp 1642 255 2341
intro 2342
mp 2126 2328 2343
mp 2130 2317 2344
subst 2315 147 8 2168 2345
mp 2311 255 2346
intro 2347
gen 2348
mp 150 2152 2349
intro 2350
dne 2351
mp 2288 255 2352
intro 2353
= 11 1503
imp 2355 83
all 2356
imp 2357 83
spec 86 9 255
subst 2358 1 0 2256 2359
mp 2288 255 2360
intro 2361
mp 146 2354 2362
intro 2363
dne 2364
intro 2365
gen 2366
intro 2367
gen 2368
mp 2292 2307 2369
mp 161 2284 2370
intro 2371
= 147 1
imp 2373 83
= 9 147
imp 2375 83
all 2376
imp 2377 83
imp 2374 2378
imp 152 2379
all 2380
imp 806 83
= 1 147
imp 2383 83
all 2384
imp 2385 83
imp 2382 2386
ind 152
mp 806 255 812
intro 2389
dne 2390
intro 2391
mp 2387 2388 2392
= 147 147
spec 2376 0 255
refl 147
law 2396
mp 2394 2395 2397
intro 2398
intro 2399
intro 2400
gen 2401
mp 2381 2393 2402
mp 153 2372 2403
intro 2404
nz 0
law 2406
+ 8 147
= 2408 276
+ 0 9
= 2410 2
= 9 1
imp 2411 2412
+ 0 130
= 2414 16
= 130 8
imp 2415 2416
all 2417
spec 49 147 255
spec 2418 1 2419
spec 2413 8 2420
+ 20 9
= 2422 0
+ 130 8
= 2424 0
= 0 224
refl 276
law 2427
subst 2426 276 8 536 2428
subst 2425 8 276 2429 255
+ 54 16
= 0 2424
+ 675 8
= 2433 0
+ 54 21
= 2435 192
= 28 45
spec 18 8 255
spec 2437 0 2438
refl 2211
law 2440
subst 2436 11 16 2439 2441
+ 675 0
+ 54 28
= 2443 2444
spec 2213 8 2214
spec 2445 0 2446
subst 2434 2211 2431 2442 2447
= 2424 16
spec 2437 54 2438
+ 20 54
= 0 2451
= 2451 0
= 234 147
refl 1718
law 2455
subst 2454 276 8 536 2456
addS 8 1
law 2458
subst 2453 1718 9 2457 2459
refl 2074
law 2461
subst 2452 2074 9 2460 2462
subst 1308 2074 1325 2450 2463
refl 10
law 2465
subst 2449 9 1325 2464 2466
subst 2425 2210 2431 2448 2467
subst 2432 10 2431 2468 2466
+ 8 192
+ 20 1325
= 2471 0
+ 20 192
= 2473 2444
+ 96 11
+ 8 97
= 2475 2476
all 2477
spec 37 8 255
spec 2478 54 2479
spec 2474 0 2480
subst 2472 2211 2431 2442 2481
= 2422 28
refl 2408
law 2484
subst 2483 147 192 2088 2485
subst 2423 2470 2431 2482 2486
subst 2423 2431 10 2469 2487
subst 2423 10 276 2430 2488
mp 2409 2421 2489
mp 2373 2407 2490
mp 83 255 2491
intro 2492
gen 2493
mp 141 255 2494
intro 2495
dne 2496
intro 2497
gen 2498
mp 144 2405 2499
intro 2500
= 1638 130
imp 2502 83
all 2503
imp 2504 83
spec 2503 0 255
+ 1503 8
= 2507 147
= 0 119
refl 28
law 2510
subst 2509 28 8 255 2511
subst 2165 8 28 2512 2167
= 2507 0
+ 54 45
s 28
s 119
= 0 2517
= 2517 0
+ 45 54
+ 8 96
+ 2521 54
= 2522 0
+ 0 675
= 2470 2211
spec 37 0 255
spec 36 54 2526
spec 2525 20 2527
+ 0 2451
+ 8 2220
= 2530 11
= 97 2099
spec 18 20 255
spec 2532 54 2533
refl 2529
law 2535
subst 2531 2451 675 2534 2536
+ 2521 0
= 2538 2476
spec 26 0 255
spec 25 20 2540
spec 2539 54 2541
subst 2523 2529 2524 2537 2542
subst 2523 2524 2515 2528 2543
s 45
= 0 2522
+ 45 1
s 2547
+ 2521 1
s 2549
= 2550 147
add0 45
law 2552
refl 2548
law 2554
subst 2551 2547 45 2553 2555
addS 45 1
law 2557
subst 2523 2548 2545 2556 2558
refl 2520
law 2560
subst 2546 2520 2545 2559 2561
= 2517 147
spec 2532 0 2533
refl 2516
law 2565
subst 2563 28 45 2564 2566
subst 2519 2545 2520 2562 2567
subst 2519 2520 2515 2544 2568
subst 2518 2516 2515 2569 2566
+ 632 8
= 2571 0
+ 54 119
= 2573 192
refl 2444
law 2575
subst 2574 28 45 2564 2576
= 2204 2177
spec 2213 20 2214
spec 2578 0 2579
subst 2572 2444 2515 2577 2580
= 2507 16
= 1503 0
= 0 2220
= 2220 0
= 1705 147
refl 234
law 2587
subst 2586 224 20 2259 2588
addS 20 1
law 2590
subst 2585 234 130 2589 2591
refl 2451
law 2593
subst 2584 2451 130 2592 2594
subst 2583 2451 675 2534 2595
refl 131
law 2597
subst 2582 130 675 2596 2598
subst 2514 2443 2515 2581 2599
subst 2514 2515 2516 2570 2600
subst 2508 28 8 2513 2601
mp 132 2506 2602
intro 2603
mp 2505 255 2604
intro 2605
gen 2606
mp 91 255 2607
intro 2608
dne 2609
intro 2610
gen 2611
gen 2612
mp 138 2501 2613
intro 2614
+ 203 96
+ 2616 0
= 2617 117
imp 2618 83
all 2619
imp 2620 83
+ 202 111
+ 2622 0
= 2623 2616
imp 2624 83
all 2625
imp 2626 83
+ 2616 11
= 2628 117
spec 2625 11 255
+ 2622 21
= 2631 2099
+ 203 8
= 0 203
+ 202 20
= 0 2635
refl 2633
law 2637
subst 2636 2633 111 255 2638
refl 111
law 2640
subst 2634 111 2633 2639 2641
+ 2635 0
= 2631 2643
= 0 2178
refl 97
law 2646
subst 2645 97 20 255 2647
subst 2156 20 97 2648 2162
= 2631 0
+ 96 203
+ 8 2651
+ 0 2652
+ 2633 97
+ 2635 2178
= 0 2655
= 2655 0
+ 8 203
+ 2658 2099
+ 20 202
+ 8 111
+ 2660 2661
= 2662 0
+ 0 2651
+ 8 2664
spec 2478 0 2479
spec 35 2651 2666
+ 203 2099
+ 8 2668
+ 202 2661
+ 20 2670
= 2671 28
= 2670 0
+ 0 2616
+ 8 2622
= 2675 11
+ 0 202
= 1995 2677
spec 18 203 255
spec 2678 96 2679
refl 2674
law 2681
subst 2676 2616 2651 2680 2682
+ 1838 11
+ 8 1945
= 2684 2685
all 2686
spec 37 203 255
spec 2687 0 2688
spec 1997 96 2689
subst 2673 2674 2664 2683 2690
refl 2669
law 2692
subst 2672 2668 2664 2691 2693
+ 2660 0
+ 20 1995
= 2695 2696
+ 119 0
= 2698 2475
all 2699
spec 26 8 255
spec 2700 203 2701
spec 2697 2099 2702
subst 2663 2669 2665 2694 2703
subst 2663 2665 2653 2667 2704
+ 2658 97
+ 2660 2178
= 2707 2695
refl 2706
law 2709
subst 2708 97 2099 2183 2710
+ 0 2178
= 2655 2712
spec 2678 8 2679
refl 2654
law 2715
subst 2713 2633 2658 2714 2716
subst 2657 2706 2659 2711 2717
subst 2657 2659 2653 2705 2718
subst 2656 2654 2653 2719 2716
+ 2651 16
+ 111 202
+ 2722 2093
= 2723 0
+ 0 2658
+ 96 2725
+ 8 2660
+ 111 2727
= 2728 0
+ 96 2658
+ 0 2730
+ 111 2660
+ 8 2732
= 2733 11
+ 111 28
+ 20 112
= 2735 2736
spec 2193 8 2194
spec 2737 203 2738
refl 2731
law 2740
subst 2734 2730 2652 2739 2741
+ 111 11
+ 8 112
= 2743 2744
spec 2193 0 2194
spec 2745 2658 2746
subst 2729 2731 2653 2742 2747
+ 203 16
+ 96 2749
+ 202 2093
+ 111 2751
= 2752 112
= 2751 0
+ 0 2633
+ 8 2635
= 2756 11
refl 2755
law 2758
subst 2757 2633 2658 2714 2759
spec 1997 8 2689
subst 2754 2755 2725 2760 2761
refl 2750
law 2763
subst 2753 2749 2725 2762 2764
+ 2722 0
+ 111 1995
= 2766 2767
+ 2633 0
= 2769 2190
all 2770
spec 26 96 255
spec 2771 203 2772
spec 2768 16 2773
subst 2724 2750 2726 2765 2774
subst 2724 2726 2653 2748 2775
+ 2651 11
+ 2722 21
= 2778 2766
refl 2777
law 2780
subst 2779 11 16 2439 2781
+ 0 21
= 2631 2783
refl 2628
law 2785
subst 2784 2616 2651 2680 2786
subst 2650 2777 2721 2782 2787
subst 2650 2721 2653 2776 2788
subst 2650 2653 2654 2720 2789
subst 2644 97 20 2649 2790
subst 2632 2633 111 2642 2791
mp 2629 2630 2792
intro 2793
mp 2627 255 2794
intro 2795
gen 2796
mp 100 255 2797
intro 2798
dne 2799
mp 2621 255 2800
intro 2801
gen 2802
mp 115 255 2803
intro 2804
dne 2805
intro 2806
intro 2807
gen 2808
gen 2809
gen 2810
gen 2811
mp 129 2615 2812
intro 2813
= 112 20
imp 2815 83
all 2816
imp 2817 83
= 2743 20
spec 1207 11 255
+ 203 21
= 2821 0
= 2821 16
= 0 111
= 0 1210
refl 2178
law 2826
subst 2825 2178 96 255 2827
refl 96
law 2829
subst 2824 96 2178 2828 2830
+ 0 2661
+ 2178 0
+ 1210 8
= 0 2834
= 2834 0
+ 2661 0
+ 20 203
+ 2838 8
= 2839 0
+ 8 2021
spec 35 111 2666
+ 20 2633
= 2843 28
spec 1894 0 1895
refl 2744
law 2846
subst 2844 112 2021 2845 2847
+ 2838 0
+ 20 1205
= 2849 2850
spec 2700 111 2701
spec 2851 0 2852
subst 2840 2744 2841 2848 2853
subst 2840 2841 2832 2842 2854
= 2834 16
spec 1894 8 1895
refl 2833
law 2858
subst 2856 2178 2661 2857 2859
subst 2836 2837 2832 2855 2860
subst 2835 2833 2832 2861 2859
+ 111 16
+ 203 2093
= 2864 0
+ 8 1210
= 2866 11
refl 2712
law 2868
subst 2867 2178 2661 2857 2869
spec 1998 0 1999
spec 2192 8 2871
subst 2865 2712 2832 2870 2872
= 2821 1205
refl 2743
law 2875
subst 2874 11 16 2439 2876
subst 2822 2863 2832 2873 2877
subst 2822 2832 2833 2862 2878
subst 2823 2178 96 2831 2879
subst 2822 97 20 2649 2880
mp 2819 2820 2881
intro 2882
mp 1209 255 2883
intro 2884
gen 2885
mp 100 255 2886
intro 2887
dne 2888
mp 2818 255 2889
intro 2890
gen 2891
mp 100 255 2892
intro 2893
dne 2894
intro 2895
intro 2896
gen 2897
gen 2898
gen 2899
mp 110 2814 2900
intro 2901
= 276 0
spec 90 1 255
subst 1101 8 0 255 536
mp 2903 2904 2905
intro 2906
intro 2907
gen 2908
gen 2909
mp 95 2902 2910
intro 2911
spec 84 0 255
mp 6 2913 2056
intro 2914
gen 2915
mp 87 2912 2916
intro 2917
* 184 8
= 2919 0
* 0 21
* 8 184
= 2922 0
* 0 20
+ 2924 64
* 8 96
* 8 20
+ 2926 2927
= 2928 0
+ 70 64
+ 1853 2927
= 2931 1855
spec 66 0 255
spec 65 8 2933
refl 2930
law 2935
subst 2932 64 59 2934 2936
+ 0 2927
= 2928 2938
spec 65 20 2933
refl 2925
law 2941
subst 2939 2924 70 2940 2942
subst 2929 2930 77 2937 2943
* 8 97
+ 2926 59
= 2945 2946
spec 74 0 255
spec 73 20 2948
spec 2947 8 2949
subst 2923 2925 77 2944 2950
* 184 0
* 0 184
= 2952 2953
spec 66 21 255
spec 2954 0 2955
subst 2920 2921 77 2951 2956
gen 2957
gen 2958
gen 2959
mp 81 2918 2960
intro 2961
* 20 2408
* 20 147
+ 69 2964
= 2963 2965
imp 72 2966
all 2967
* 8 2
* 8 1
+ 59 2970
= 2969 2971
ind 72
* 20 276
= 2974 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2978 2979
* 20 1
= 0 2981
mul0 8
law 2983
refl 2970
law 2985
subst 2982 2970 1 2984 2986
refl 2977
law 2988
subst 2980 1 2970 2987 2989
= 0 2978
add0 59
law 2992
subst 2991 2977 59 2993 2989
subst 2976 2977 2971 2990 2994
= 2974 70
refl 2969
law 2997
subst 2996 2 0 820 2998
subst 2975 59 2971 2995 2999
mp 2972 2973 3000
* 96 2422
= 3002 0
* 20 12
s 21
* 96 3005
= 3006 0
+ 68 20
* 96 21
+ 3009 96
= 3010 0
+ 71 20
* 96 20
+ 3013 1853
+ 3014 96
= 3015 0
+ 70 20
+ 69 3017
+ 1853 96
+ 3013 3019
+ 3013 0
= 3020 3021
* 96 9
= 0 3023
mulS 20 0
law 3025
refl 2964
law 3027
subst 3024 2964 3017 3026 3028
refl 3018
law 3030
subst 3022 3017 2964 3029 3031
+ 3014 0
+ 3013 1855
= 3033 3034
* 111 96
+ 3036 8
+ 3037 0
+ 3036 11
= 3038 3039
all 3040
spec 26 69 255
spec 3041 70 3042
spec 3035 20 3043
subst 3016 3018 2965 3032 3044
= 3010 2099
refl 3008
law 3047
subst 3046 68 71 255 3048
subst 3011 3012 2965 3045 3049
mulS 20 11
law 3051
subst 3007 3008 2965 3050 3052
* 96 0
= 3002 3054
addS 8 0
law 3056
refl 2963
law 3058
subst 3055 2408 12 3057 3059
subst 3003 3004 2965 3053 3060
intro 3061
gen 3062
mp 2968 3001 3063
gen 3064
gen 3065
mp 75 2962 3066
intro 3067
* 8 147
* 147 8
= 3069 3070
imp 65 3071
all 3072
* 0 1
= 3074 51
ind 65
= 2970 0
= 0 351
refl 51
law 3079
subst 3078 51 1 548 3080
mul0 0
law 3082
subst 3077 1 51 3081 3083
mp 3075 3076 3084
* 20 9
= 3086 0
+ 59 8
+ 69 20
= 3089 0
+ 64 8
* 9 20
= 0 3092
spec 62 0 255
spec 61 8 3094
refl 3070
law 3096
subst 3093 3070 3091 3095 3097
= 3089 45
refl 3088
law 3100
subst 3099 59 64 255 3101
subst 3090 3091 3070 3098 3102
mulS 8 0
law 3104
subst 3087 3088 3070 3103 3105
intro 3106
gen 3107
mp 3073 3085 3108
gen 3109
mp 67 3068 3110
intro 3111
* 9 147
+ 3069 147
= 3113 3114
imp 61 3115
all 3116
* 147 1
+ 3074 1
= 3118 3119
ind 61
* 9 1
= 3122 0
+ 2970 1
= 0 3124
add0 3074
law 3126
refl 3119
law 3128
subst 3125 3119 3074 3127 3129
= 0 2970
refl 3074
law 3132
subst 3131 3074 1 3083 3133
subst 801 3074 3119 3130 3134
mul0 147
law 3136
subst 3123 1 3119 3135 3137
mp 3120 3121 3138
* 130 9
= 3140 0
+ 58 9
* 130 8
+ 3143 130
= 3144 0
+ 60 9
+ 69 8
+ 3147 130
= 3148 0
+ 60 8
s 3150
+ 3147 20
s 3152
= 3153 0
+ 3088 0
s 3155
+ 3089 8
s 3157
= 3158 0
+ 3088 147
+ 3089 9
= 3161 2410
= 0 3086
refl 3069
law 3164
subst 3163 3069 3088 3105 3165
refl 3160
law 3167
subst 3162 3088 3069 3166 3168
= 0 3161
addS 3088 0
law 3171
subst 3170 3160 3156 3172 3168
subst 3159 3160 3114 3169 3173
= 3153 147
+ 3147 0
+ 2979 8
= 3176 3177
+ 3013 8
+ 3179 0
+ 3021 8
= 3180 3181
all 3182
spec 32 59 255
spec 3183 0 3184
spec 3178 8 3185
refl 3151
law 3187
subst 3175 3150 3155 3186 3188
subst 3154 3156 3114 3174 3189
addS 60 8
law 3191
subst 3149 3151 3114 3190 3192
= 3144 2414
refl 3142
law 3195
subst 3194 58 60 255 3196
subst 3145 3146 3114 3193 3197
mulS 9 0
law 3199
subst 3141 3142 3114 3198 3200
intro 3201
gen 3202
mp 3117 3139 3203
gen 3204
mp 63 3112 3205
intro 3206
* 54 147
= 3208 147
imp 56 3209
all 3210
* 54 1
= 3212 1
ind 56
mul0 54
law 3215
mp 3213 3214 3216
* 54 9
= 3218 0
= 345 0
s 445
s 349
= 3222 0
s 55
s 344
= 3225 147
refl 3224
law 3227
subst 3226 55 0 255 3228
= 3222 147
add0 55
law 3231
refl 3221
law 3233
subst 3230 445 55 3232 3234
subst 3223 3224 147 3229 3235
addS 55 1
law 3237
subst 3220 3221 147 3236 3238
mulS 54 0
law 3240
subst 3219 448 147 3239 3241
intro 3242
gen 3243
mp 3211 3217 3244
mp 57 3207 3245
intro 3246
* 1 147
= 3248 1
imp 52 3249
all 3250
* 1 1
= 3252 1
ind 52
mul0 1
law 3255
mp 3253 3254 3256
* 1 9
= 3258 0
= 560 0
add0 51
law 3261
subst 3260 51 1 255 3262
mulS 1 0
law 3264
subst 3259 615 1 3263 3265
intro 3266
gen 3267
mp 3251 3257 3268
mp 53 3247 3269
intro 3270
= 97 28
= 96 20
imp 3272 3273
= 112 11
imp 3275 518
all 3276
spec 43 20 255
spec 3277 8 3278
spec 3274 0 3279
= 119 0
= 2521 0
spec 17 8 2072
subst 3282 16 11 3283 255
subst 3281 45 11 3284 2564
mp 39 3280 3285
intro 3286
gen 3287
gen 3288
gen 3289
mp 50 3271 3290
intro 3291
+ 20 147
= 3293 2408
imp 3294 40
imp 41 3295
all 3296
= 276 2
imp 3298 88
ind 41
subst 1101 2 0 820 255
subst 183 276 0 3301 2429
intro 3302
mp 3299 3300 3303
= 2516 12
inj 28 11
law 3306
+ 96 9
= 3308 0
subst 3309 2408 12 3057 255
= 0 3308
addS 20 0
law 3312
refl 3293
law 3314
subst 3311 3293 2516 3313 3315
subst 2519 3293 12 3310 3316
mp 3305 3307 3317
mp 39 255 3318
intro 3319
intro 3320
gen 3321
mp 3297 3304 3322
gen 3323
gen 3324
mp 44 3292 3325
intro 3326
+ 96 21
= 3328 0
+ 184 8
= 3330 0
+ 2093 0
+ 2094 0
+ 20 97
= 3333 3334
spec 2700 20 2701
spec 3335 0 3336
= 3330 16
spec 2532 8 2533
refl 22
law 3340
subst 3338 21 2093 3339 3341
subst 3331 3332 34 3337 3342
= 0 3330
+ 184 0
+ 96 28
= 3345 3346
= 2833 2743
all 3348
spec 26 20 255
spec 3349 8 3350
spec 3347 0 3351
subst 3344 22 23 3352 3341
subst 3329 22 34 3343 3353
gen 3354
gen 3355
gen 3356
mp 38 3327 3357
intro 3358
+ 20 16
+ 119 20
= 0 3361
spec 3349 0 3350
spec 2699 8 3363
refl 29
law 3365
subst 3362 29 3360 3364 3366
= 3328 97
refl 23
law 3369
subst 3368 11 16 2439 3370
subst 3329 3360 29 3367 3371
subst 3331 23 29 3372 3352
gen 3373
gen 3374
gen 3375
mp 33 3359 3376
intro 3377
+ 21 147
+ 20 2408
= 3379 3380
imp 24 3381
all 3382
+ 11 1
+ 8 2
= 3384 3385
ind 24
+ 21 1
= 3388 0
= 21 28
= 0 276
refl 2
law 3392
subst 3391 2 0 820 3393
refl 11
law 3395
subst 3390 0 2 3394 3396
add0 11
law 3398
subst 3389 11 3385 3397 3399
mp 3386 3387 3400
+ 184 9
= 3402 0
s 22
s 3330
= 3405 0
s 23
s 3328
= 3408 0
+ 20 12
+ 96 3005
= 3411 97
= 0 2422
subst 3413 2408 12 3057 2485
refl 3410
law 3415
subst 3412 12 2408 3414 3416
= 0 3411
addS 20 11
law 3419
subst 3418 3410 3407 3420 3416
subst 3409 3410 3380 3417 3421
= 3405 147
refl 3404
law 3424
subst 3423 22 23 255 3425
subst 3406 3407 3380 3422 3426
addS 21 0
law 3428
subst 3403 3404 3380 3427 3429
intro 3430
gen 3431
mp 3383 3401 3432
gen 3433
gen 3434
mp 27 3378 3435
intro 3436
+ 147 8
= 2408 3438
imp 17 3439
all 3440
= 2 5
ind 17
= 0 226
refl 5
law 3445
subst 3444 5 0 2056 3446
subst 2903 0 5 3447 820
mp 3442 3443 3448
= 3005 0
s 16
+ 9 20
= 0 3452
spec 14 0 255
spec 13 8 3454
refl 3438
law 3456
subst 3453 3438 3451 3455 3457
= 3005 147
refl 12
law 3460
subst 3459 11 16 255 3461
subst 3450 3451 3438 3458 3462
subst 2423 12 3438 3463 3057
intro 3464
gen 3465
mp 3441 3449 3466
gen 3467
mp 19 3437 3468
intro 3469
+ 9 147
s 2408
= 3471 3472
imp 13 3473
all 3474
+ 147 1
= 3476 2077
ind 13
+ 9 1
= 3479 0
subst 2375 0 2 3394 2397
add0 147
law 3482
subst 3480 147 2077 3481 3483
mp 3477 3478 3484
+ 130 9
= 3486 0
s 10
s 2424
= 3489 0
s 12
s 3005
= 3492 147
refl 3491
law 3494
subst 3493 12 2408 3414 3495
= 3489 147
refl 3488
law 3498
subst 3497 10 12 255 3499
subst 3490 3491 3472 3496 3500
addS 9 0
law 3502
subst 3487 3488 3472 3501 3503
intro 3504
gen 3505
mp 3475 3485 3506
gen 3507
mp 15 3470 3508
intro 3509
+ 1 147
= 3511 147
imp 6 3512
all 3513
ind 6
mp 614 3515 826
+ 1 9
= 3517 0
= 256 147
refl 333
law 3520
subst 3519 5 0 255 3521
addS 1 0
law 3523
subst 3518 333 147 3522 3524
intro 3525
gen 3526
mp 3514 3516 3527
mp 7 3510 3528
intro 3529
gen 820
mp 4 3530 3531"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((n0 + 0) + n2) = (0 + n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 + 0) + n2) = (0 + n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (n0 + 0)) + n2) = (0 + n1)) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (n0 + 0)) + n2) = (0 + n1)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∃ n2 : Nat, (((n0 + 0) + n2) = (0 + n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((n0 + 0) + n2) = (0 + n1))) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ (n0 + 0)) + n2) = (0 + n1)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (n0 + 0)) + n2) = (0 + n1))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))))) :=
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
