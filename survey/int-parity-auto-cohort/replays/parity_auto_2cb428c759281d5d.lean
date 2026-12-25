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
  peanis_table% "z
s 0
s 1
v n1
* 2 3
v n0
+ 4 5
= 6 1
= 5 1
imp 7 8
all 9
all 10"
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
* 51 1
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
= 5 1
= 25 5
bot
imp 80 81
all 82
imp 83 81
imp 79 84
all 85
all 86
v n3
+ 88 1
= 89 17
imp 90 81
all 91
imp 92 81
= 89 5
imp 94 81
all 95
imp 96 81
imp 84 97
imp 93 98
all 99
all 100
all 101
= 7 5
imp 103 81
all 104
imp 105 81
imp 106 81
all 107
s 17
+ 109 1
= 110 5
imp 111 81
all 112
imp 113 81
imp 79 81
imp 114 115
all 116
all 117
= 1 0
imp 119 81
s 1
= 5 121
imp 122 81
all 123
imp 124 81
imp 120 125
all 126
= 5 0
imp 128 81
= 1 51
hyp
= 17 121
imp 132 81
all 133
spec 126 5 131
mp 129 135 131
= 5 51
s 51
+ 138 1
* 138 88
+ 140 17
= 139 141
imp 142 81
all 143
imp 144 81
* 138 17
+ 146 5
= 51 147
= 139 5
imp 149 81
all 150
imp 151 81
= 51 1
imp 153 81
imp 152 154
spec 117 51 131
spec 155 147 156
mp 145 157 131
= 1 141
refl 147
law 160
subst 159 147 51 131 161
mp 148 158 162
intro 163
dne 164
intro 165
* 138 1
+ 167 5
+ 138 168
= 169 147
spec 143 168 131
* 138 5
+ 172 17
+ 138 173
+ 167 17
= 174 175
= 1 88
refl 17
law 178
subst 177 17 121 131 179
= 174 1
+ 1 13
+ 51 182
+ 51 183
* 138 121
+ 185 5
* 138 6
+ 187 17
= 1 188
= 188 1
+ 1 1
+ 51 191
+ 51 192
+ 193 5
+ 5 5
+ 51 195
+ 51 196
+ 197 17
= 198 1
+ 192 5
+ 51 200
+ 196 17
+ 51 202
+ 51 1
= 203 204
= 202 1
+ 191 5
+ 51 207
+ 195 17
+ 51 209
= 210 204
+ 195 1
+ 5 8
= 212 213
spec 23 1 131
spec 22 1 215
spec 214 5 216
refl 208
law 218
subst 211 207 182 217 219
+ 196 1
+ 51 212
= 221 222
+ 51 5
+ 224 1
+ 51 8
= 225 226
all 227
spec 23 51 131
spec 228 191 229
spec 223 5 230
subst 206 208 183 220 231
refl 201
law 233
subst 205 200 183 232 234
+ 197 1
+ 51 221
= 236 237
spec 228 192 229
spec 238 5 239
subst 199 201 184 235 240
= 188 42
= 187 1
+ 51 51
* 244 204
* 244 224
= 246 1
+ 204 204
+ 224 224
= 249 1
+ 1 204
+ 51 251
+ 5 224
+ 51 253
= 254 204
+ 5 204
= 256 226
spec 34 1 131
spec 33 51 258
spec 257 1 259
refl 252
law 261
subst 255 251 192 260 262
spec 228 1 229
spec 227 204 264
subst 250 252 193 263 265
* 51 204
+ 267 267
* 51 224
+ 269 269
= 270 1
+ 204 267
+ 224 269
= 273 225
= 269 1
* 51 51
+ 276 52
* 51 5
+ 276 278
= 279 1
+ 51 52
+ 51 278
= 282 204
spec 53 1 131
refl 281
law 285
subst 283 52 1 284 286
+ 1 278
= 279 288
spec 53 51 131
refl 277
law 291
subst 289 276 51 290 292
subst 280 281 204 287 293
= 267 277
* 51 8
+ 278 52
= 296 297
all 298
spec 71 51 131
spec 299 51 300
spec 295 1 301
subst 275 277 204 294 302
refl 272
law 304
subst 274 267 204 303 305
+ 1 269
= 270 307
refl 268
law 309
subst 308 267 204 303 310
subst 271 272 248 306 311
* 244 1
+ 52 52
= 313 314
* 224 1
+ 52 56
= 316 317
all 318
spec 77 51 131
spec 319 51 320
spec 315 204 321
subst 247 268 248 312 322
subst 247 248 193 266 323
* 244 121
* 244 6
= 326 313
= 6 1
+ 1 51
spec 15 1 131
spec 14 51 330
+ 5 51
= 1 332
= 332 1
+ 1 0
s 335
+ 5 0
s 337
= 338 121
add0 1
law 340
refl 336
law 342
subst 339 335 1 341 343
addS 1 0
law 345
subst 334 336 121 344 346
refl 329
law 348
subst 333 329 121 347 349
subst 328 329 204 331 350
refl 325
law 352
subst 327 121 204 351 353
* 1 6
= 187 355
= 1 244
= 244 1
+ 51 0
s 359
= 360 121
add0 51
law 362
refl 360
law 364
subst 361 359 51 363 365
addS 51 0
law 367
subst 358 360 138 366 368
refl 244
law 370
subst 357 244 138 369 371
refl 185
law 373
subst 356 138 244 372 374
subst 243 325 245 354 375
subst 243 245 193 324 376
refl 186
law 378
subst 242 185 193 377 379
subst 190 194 184 241 380
subst 189 186 184 381 379
+ 244 182
+ 244 1
+ 51 204
= 384 385
spec 228 51 229
spec 386 182 387
+ 244 168
+ 244 173
= 390 384
= 173 1
= 173 42
= 172 1
* 244 5
= 395 1
+ 278 278
= 397 1
+ 1 52
+ 5 278
= 400 8
refl 399
law 402
subst 401 52 1 284 403
= 397 288
refl 314
law 406
subst 405 52 1 284 407
subst 398 399 191 404 408
spec 315 1 321
subst 396 314 191 409 410
= 172 61
refl 167
law 413
subst 412 138 244 372 414
subst 394 313 191 411 415
refl 168
law 417
subst 393 167 191 416 418
subst 392 207 182 217 419
refl 389
law 421
subst 391 168 182 420 422
+ 1 173
= 174 424
refl 169
law 426
subst 425 138 244 372 427
subst 181 389 383 423 428
subst 181 383 184 388 429
subst 181 184 186 382 430
subst 176 121 17 180 431
mp 170 171 432
intro 433
mp 145 166 434
mp 137 131 435
intro 436
gen 437
mp 134 136 438
intro 439
dne 440
mp 130 131 441
intro 442
+ 172 1
= 5 168
= 1 17
refl 5
law 447
subst 446 5 0 131 448
* 138 0
+ 450 5
= 1 451
+ 450 1
= 451 1
spec 3 1 131
= 451 13
= 450 1
* 244 0
mul0 244
law 459
* 1 0
= 450 461
refl 450
law 463
subst 462 138 244 372 464
subst 457 458 0 460 465
refl 453
law 467
subst 456 450 0 466 468
subst 454 2 1 455 469
subst 452 453 1 470 468
subst 445 0 5 449 471
subst 79 444 51 131 472
mp 130 131 473
intro 474
mp 129 443 475
intro 476
dne 477
intro 478
gen 479
gen 480
intro 481
= 121 0
imp 483 81
= 6 121
imp 485 81
all 486
imp 487 81
imp 484 488
imp 126 489
all 490
= 0 0
imp 492 81
= 0 121
imp 494 81
all 495
imp 496 81
imp 493 497
ind 126
refl 0
law 500
mp 492 131 501
intro 502
dne 503
intro 504
mp 498 499 505
= 121 121
spec 486 1 131
refl 121
law 509
mp 507 508 510
intro 511
intro 512
intro 513
gen 514
mp 491 506 515
mp 127 482 516
intro 517
= 110 17
imp 519 81
all 520
imp 521 81
spec 107 5 131
= 8 17
imp 524 81
all 525
imp 526 81
s 88
+ 528 1
= 529 17
imp 530 81
all 531
imp 532 81
= 529 5
imp 534 81
all 535
imp 536 81
imp 84 537
imp 533 538
v n4
s 540
+ 541 1
= 542 17
imp 543 81
all 544
imp 545 81
= 542 5
imp 547 81
all 548
imp 549 81
imp 84 550
imp 546 551
all 552
spec 101 6 131
spec 553 1 554
spec 539 5 555
mp 114 556 131
= 1 5
spec 86 1 131
spec 85 5 559
subst 446 5 1 131 448
mp 558 560 561
mp 527 557 562
mp 522 523 563
intro 564
intro 565
gen 566
gen 567
mp 118 518 568
intro 569
nz 1
law 571
+ 5 121
= 573 337
+ 1 6
= 575 335
= 6 0
imp 576 577
+ 1 109
= 579 13
= 109 5
imp 580 581
all 582
spec 46 121 131
spec 583 0 584
spec 578 5 585
+ 17 6
= 587 1
+ 109 5
= 589 1
+ 17 0
= 1 591
add0 5
law 593
refl 337
law 595
subst 592 337 5 594 596
subst 590 5 337 597 131
+ 51 13
= 1 589
+ 51 17
+ 601 5
= 602 1
+ 51 18
= 604 204
= 25 42
spec 15 5 131
spec 606 1 607
refl 226
law 609
subst 605 8 13 608 610
+ 601 1
+ 51 25
= 612 613
spec 228 5 229
spec 614 1 615
subst 603 226 599 611 616
= 589 13
= 109 1
spec 606 51 607
+ 17 51
= 1 621
= 621 1
s 591
= 624 121
refl 338
law 626
subst 625 337 5 594 627
addS 5 0
law 629
subst 623 338 6 628 630
refl 332
law 632
subst 622 332 6 631 633
subst 619 332 224 620 634
refl 7
law 636
subst 618 6 224 635 637
subst 590 225 599 617 638
subst 600 7 599 639 637
+ 17 224
= 641 1
+ 17 204
= 643 613
+ 88 8
+ 5 89
= 645 646
all 647
spec 34 5 131
spec 648 51 649
spec 644 1 650
subst 642 226 599 611 651
= 587 25
refl 573
law 654
subst 653 121 204 351 655
subst 588 256 599 652 656
subst 588 599 7 640 657
subst 588 7 337 598 658
mp 574 586 659
mp 483 572 660
mp 81 131 661
intro 662
gen 663
mp 105 131 664
intro 665
dne 666
intro 667
gen 668
mp 108 570 669
intro 670
+ 540 1
= 672 17
imp 673 81
all 674
imp 675 81
v n5
+ 677 1
= 678 88
imp 679 81
all 680
imp 681 81
+ 540 8
= 683 17
spec 680 8 131
+ 677 18
= 686 1
+ 540 5
= 1 688
refl 89
law 690
subst 689 89 17 131 691
subst 177 17 89 692 179
= 686 13
= 1 540
+ 677 17
= 1 696
refl 688
law 698
subst 697 688 88 131 699
refl 88
law 701
subst 695 88 688 700 702
+ 5 540
+ 1 704
+ 688 1
+ 696 5
= 1 707
= 707 1
+ 704 1
+ 17 677
+ 711 5
= 712 1
+ 1 540
+ 5 714
spec 648 1 649
spec 32 540 716
+ 5 672
+ 677 5
+ 17 719
= 720 25
+ 1 677
= 678 722
spec 15 540 131
spec 723 1 724
refl 718
law 726
subst 721 672 714 725 727
+ 711 1
+ 17 678
= 729 730
+ 88 5
+ 732 1
= 733 645
all 734
spec 23 5 131
spec 735 540 736
spec 731 1 737
subst 713 718 715 728 738
subst 713 715 705 717 739
= 707 13
spec 723 5 724
refl 706
law 743
subst 741 688 704 742 744
subst 709 710 705 740 745
subst 708 706 705 746 744
+ 540 13
+ 5 17
+ 677 749
= 750 1
+ 1 688
+ 5 696
= 753 8
refl 752
law 755
subst 754 688 704 742 756
+ 677 8
+ 5 678
= 758 759
v n6
+ 761 8
+ 761 1
+ 5 763
= 762 764
all 765
spec 34 540 131
spec 766 1 767
spec 760 5 768
subst 751 752 705 757 769
= 686 678
refl 683
law 772
subst 771 8 13 608 773
subst 687 748 705 770 774
subst 687 705 706 747 775
subst 694 688 88 703 776
subst 687 89 17 693 777
mp 684 685 778
intro 779
mp 682 131 780
intro 781
gen 782
mp 92 131 783
intro 784
dne 785
mp 676 131 786
intro 787
gen 788
mp 92 131 789
intro 790
dne 791
intro 792
intro 793
gen 794
gen 795
gen 796
mp 102 671 797
intro 798
= 337 1
spec 82 0 131
= 591 1
subst 802 5 1 131 594
mp 800 801 803
intro 804
intro 805
gen 806
gen 807
mp 87 799 808
intro 809
+ 88 17
* 811 5
= 812 1
* 1 18
* 5 811
= 815 1
* 1 17
+ 817 61
* 5 88
* 5 17
+ 819 820
= 821 1
+ 67 61
* 88 5
+ 824 820
+ 824 1
= 825 826
spec 63 1 131
spec 62 5 828
refl 823
law 830
subst 827 61 56 829 831
+ 1 820
= 821 833
spec 62 17 828
refl 818
law 836
subst 834 817 67 835 837
subst 822 823 74 832 838
* 5 89
+ 819 56
= 840 841
spec 71 1 131
spec 70 17 843
spec 842 5 844
subst 816 818 74 839 845
* 811 1
* 1 811
= 847 848
spec 63 18 131
spec 849 1 850
subst 813 814 74 846 851
gen 852
gen 853
gen 854
mp 78 810 855
intro 856
* 17 573
* 17 121
+ 66 859
= 858 860
imp 69 861
all 862
* 5 335
* 5 0
+ 56 865
= 864 866
ind 69
* 17 337
= 869 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 873 874
* 17 0
= 1 876
mul0 5
law 878
refl 865
law 880
subst 877 865 0 879 881
refl 872
law 883
subst 875 0 865 882 884
= 1 873
add0 56
law 887
subst 886 872 56 888 884
subst 871 872 866 885 889
= 869 67
refl 864
law 892
subst 891 335 1 341 893
subst 870 56 866 890 894
mp 867 868 895
* 88 587
= 897 1
* 17 9
s 18
* 88 900
= 901 1
+ 65 17
* 88 18
+ 904 88
= 905 1
+ 68 17
* 88 17
+ 908 824
+ 909 88
= 910 1
+ 67 17
+ 66 912
+ 824 88
+ 908 914
+ 908 1
= 915 916
* 88 6
= 1 918
mulS 17 1
law 920
refl 859
law 922
subst 919 859 912 921 923
refl 913
law 925
subst 917 912 859 924 926
+ 909 1
+ 908 826
= 928 929
* 540 88
+ 931 5
+ 932 1
+ 931 8
= 933 934
all 935
spec 23 66 131
spec 936 67 937
spec 930 17 938
subst 911 913 860 927 939
+ 1 88
= 905 941
refl 903
law 943
subst 942 65 68 131 944
subst 906 907 860 940 945
mulS 17 8
law 947
subst 902 903 860 946 948
* 88 1
= 897 950
addS 5 1
law 952
refl 858
law 954
subst 951 573 9 953 955
subst 898 899 860 949 956
intro 957
gen 958
mp 863 896 959
gen 960
gen 961
mp 72 857 962
intro 963
* 5 121
* 121 5
= 965 966
imp 62 967
all 968
= 461 48
ind 62
= 865 1
* 0 5
= 1 973
spec 49 1 131
refl 48
law 976
subst 974 48 0 975 977
mul0 1
law 979
subst 972 0 48 978 980
mp 970 971 981
* 17 6
= 983 1
+ 56 5
+ 66 17
= 986 1
+ 61 5
* 6 17
= 1 989
spec 59 1 131
spec 58 5 991
refl 966
law 993
subst 990 966 988 992 994
= 986 42
refl 985
law 997
subst 996 56 61 131 998
subst 987 988 966 995 999
mulS 5 1
law 1001
subst 984 985 966 1000 1002
intro 1003
gen 1004
mp 969 982 1005
gen 1006
mp 64 964 1007
intro 1008
* 6 121
+ 965 121
= 1010 1011
imp 58 1012
all 1013
* 121 0
+ 461 0
= 1015 1016
ind 58
* 6 0
= 1019 1
= 0 1
+ 865 0
= 1 1022
add0 461
law 1024
refl 1016
law 1026
subst 1023 1016 461 1025 1027
= 1 865
refl 461
law 1030
subst 1029 461 0 980 1031
subst 1021 461 1016 1028 1032
mul0 121
law 1034
subst 1020 0 1016 1033 1035
mp 1017 1018 1036
* 109 6
= 1038 1
+ 55 6
* 109 5
+ 1041 109
= 1042 1
+ 57 6
+ 66 5
+ 1045 109
= 1046 1
+ 57 5
s 1048
+ 1045 17
s 1050
= 1051 1
+ 985 1
s 1053
+ 986 5
s 1055
= 1056 1
+ 985 121
+ 986 6
= 1059 575
= 1 983
refl 965
law 1062
subst 1061 965 985 1002 1063
refl 1058
law 1065
subst 1060 985 965 1064 1066
= 1 1059
addS 985 1
law 1069
subst 1068 1058 1054 1070 1066
subst 1057 1058 1011 1067 1071
= 1051 121
+ 1045 1
+ 874 5
= 1074 1075
+ 908 5
+ 1077 1
+ 916 5
= 1078 1079
all 1080
spec 29 56 131
spec 1081 1 1082
spec 1076 5 1083
refl 1049
law 1085
subst 1073 1048 1053 1084 1086
subst 1052 1054 1011 1072 1087
addS 57 5
law 1089
subst 1047 1049 1011 1088 1090
= 1042 579
refl 1040
law 1093
subst 1092 55 57 131 1094
subst 1043 1044 1011 1091 1095
mulS 6 1
law 1097
subst 1039 1040 1011 1096 1098
intro 1099
gen 1100
mp 1014 1037 1101
gen 1102
mp 60 1009 1103
intro 1104
* 51 121
= 1106 121
imp 53 1107
all 1108
* 51 0
= 1110 0
ind 53
mul0 51
law 1113
mp 1111 1112 1114
* 51 6
= 1116 1
+ 52 51
+ 278 51
= 1119 1
+ 52 0
s 1121
+ 278 0
s 1123
= 1124 1
s 52
s 278
= 1127 121
refl 1126
law 1129
subst 1128 52 1 131 1130
= 1124 121
add0 52
law 1133
refl 1122
law 1135
subst 1132 1121 52 1134 1136
subst 1125 1126 121 1131 1137
addS 52 0
law 1139
subst 1120 1122 121 1138 1140
mulS 51 1
law 1142
subst 1117 1118 121 1141 1143
intro 1144
gen 1145
mp 1109 1115 1146
mp 54 1105 1147
intro 1148
* 0 121
= 1150 0
imp 49 1151
all 1152
* 0 0
= 1154 0
ind 49
mul0 0
law 1157
mp 1155 1156 1158
* 0 6
= 1160 1
+ 48 0
+ 973 0
= 1163 1
add0 48
law 1165
subst 1164 48 0 131 1166
mulS 0 1
law 1168
subst 1161 1162 0 1167 1169
intro 1170
gen 1171
mp 1153 1159 1172
mp 50 1149 1173
intro 1174
= 89 25
= 88 17
imp 1176 1177
= 672 8
= 540 5
imp 1179 1180
all 1181
spec 40 17 131
spec 1182 5 1183
spec 1178 1 1184
= 732 1
+ 5 88
= 1187 1
spec 14 5 330
subst 1188 13 8 1189 131
= 89 941
spec 15 17 131
spec 1191 1 1192
subst 1186 42 8 1190 1193
mp 36 1185 1194
intro 1195
gen 1196
gen 1197
gen 1198
mp 47 1175 1199
intro 1200
+ 17 121
= 1202 573
imp 1203 37
imp 38 1204
all 1205
= 337 335
imp 1207 79
ind 38
= 17 1
subst 802 335 1 341 131
subst 1210 337 1 1211 597
intro 1212
mp 1208 1209 1213
s 25
= 1215 9
inj 25 8
law 1217
s 732
= 1219 1
+ 88 6
= 1221 1
subst 1222 573 9 953 131
= 1 1221
addS 17 1
law 1225
refl 1202
law 1227
subst 1224 1202 1215 1226 1228
subst 1220 1202 9 1223 1229
mp 1216 1218 1230
mp 36 131 1231
intro 1232
intro 1233
gen 1234
mp 1206 1214 1235
gen 1236
gen 1237
mp 41 1201 1238
intro 1239
+ 88 18
= 1241 1
+ 811 5
= 1243 1
+ 749 1
+ 17 88
+ 1246 1
+ 17 89
= 1247 1248
spec 735 17 736
spec 1249 1 1250
= 1243 13
spec 1191 5 1192
refl 19
law 1254
subst 1252 18 749 1253 1255
subst 1244 1245 31 1251 1256
= 1 1243
+ 811 1
+ 88 25
= 1259 1260
= 706 683
all 1262
spec 23 17 131
spec 1263 5 1264
spec 1261 1 1265
subst 1258 19 20 1266 1255
subst 1242 19 31 1257 1267
gen 1268
gen 1269
gen 1270
mp 35 1240 1271
intro 1272
+ 17 13
+ 732 17
= 1 1275
spec 1263 1 1264
spec 734 5 1277
refl 26
law 1279
subst 1276 26 1274 1278 1280
= 1241 89
refl 20
law 1283
subst 1282 8 13 608 1284
subst 1242 1274 26 1281 1285
subst 1244 20 26 1286 1266
gen 1287
gen 1288
gen 1289
mp 30 1273 1290
intro 1291
+ 18 121
+ 17 573
= 1293 1294
imp 21 1295
all 1296
+ 8 0
+ 5 335
= 1298 1299
ind 21
+ 18 0
= 1302 1
= 18 25
= 1 337
refl 335
law 1306
subst 1305 335 1 341 1307
refl 8
law 1309
subst 1304 1 335 1308 1310
add0 8
law 1312
subst 1303 8 1299 1311 1313
mp 1300 1301 1314
+ 811 6
= 1316 1
s 19
s 1243
= 1319 1
s 20
s 1241
= 1322 1
+ 17 9
+ 88 900
= 1325 89
= 1 587
subst 1327 573 9 953 655
refl 1324
law 1329
subst 1326 9 573 1328 1330
= 1 1325
addS 17 8
law 1333
subst 1332 1324 1321 1334 1330
subst 1323 1324 1294 1331 1335
= 1319 121
refl 1318
law 1338
subst 1337 19 20 131 1339
subst 1320 1321 1294 1336 1340
addS 18 1
law 1342
subst 1317 1318 1294 1341 1343
intro 1344
gen 1345
mp 1297 1315 1346
gen 1347
gen 1348
mp 24 1292 1349
intro 1350
+ 121 5
= 573 1352
imp 14 1353
all 1354
= 335 2
ind 14
+ 0 5
= 1 1358
refl 2
law 1360
subst 1359 2 1 455 1361
subst 800 1 2 1362 341
mp 1356 1357 1363
= 900 1
s 13
+ 6 17
= 1 1367
spec 11 1 131
spec 10 5 1369
refl 1352
law 1371
subst 1368 1352 1366 1370 1372
= 900 121
refl 9
law 1375
subst 1374 8 13 131 1376
subst 1365 1366 1352 1373 1377
subst 588 9 1352 1378 953
intro 1379
gen 1380
mp 1355 1364 1381
gen 1382
mp 16 1351 1383
intro 1384
+ 6 121
s 573
= 1386 1387
imp 10 1388
all 1389
+ 121 0
= 1391 336
ind 10
+ 6 0
= 1394 1
subst 485 1 335 1308 510
add0 121
law 1397
subst 1395 121 336 1396 1398
mp 1392 1393 1399
+ 109 6
= 1401 1
s 7
s 589
= 1404 1
s 9
s 900
= 1407 121
refl 1406
law 1409
subst 1408 9 573 1328 1410
= 1404 121
refl 1403
law 1413
subst 1412 7 9 131 1414
subst 1405 1406 1387 1411 1415
addS 6 1
law 1417
subst 1402 1403 1387 1416 1418
intro 1419
gen 1420
mp 1390 1400 1421
gen 1422
mp 12 1385 1423
intro 1424
+ 0 121
= 1426 121
imp 3 1427
all 1428
+ 0 0
= 1430 0
ind 3
add0 0
law 1433
mp 1431 1432 1434
+ 0 6
= 1436 1
s 2
s 1358
= 1439 121
refl 1438
law 1441
subst 1440 2 1 131 1442
addS 0 1
law 1444
subst 1437 1438 121 1443 1445
intro 1446
gen 1447
mp 1429 1435 1448
mp 4 1425 1449"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + n1) = (Nat.succ 0)) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + n1) = (Nat.succ 0)) → (n1 = (Nat.succ 0))))) :=
  exportedNegative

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
