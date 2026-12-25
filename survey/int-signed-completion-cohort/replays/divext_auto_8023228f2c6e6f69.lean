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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
v n4
v n3
* 17 18
+ 19 10
* 17 0
+ 21 2
= 20 22
= 18 0
= 10 2
imp 25 6
imp 24 26
imp 27 6
imp 23 28
imp 28 23
imp 30 6
imp 29 31
imp 32 6
imp 16 33
imp 9 34
all 35
all 36
all 37
all 38
all 39"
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
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
= 2 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 1
= 25 5
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 1
= 97 17
imp 98 83
all 99
imp 100 83
= 97 5
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
s 17
+ 111 1
= 112 6
imp 113 83
all 114
imp 115 83
imp 92 116
all 117
all 118
= 7 5
imp 120 83
all 121
imp 122 83
imp 123 83
all 124
= 112 5
imp 126 83
all 127
imp 128 83
imp 88 83
imp 129 130
all 131
all 132
= 1 0
imp 134 83
s 1
= 5 136
imp 137 83
all 138
imp 139 83
imp 135 140
all 141
imp 92 83
= 8 17
imp 144 83
all 145
imp 146 83
imp 143 147
all 148
all 149
imp 130 129
imp 92 151
all 152
all 153
= 96 17
imp 155 130
imp 156 83
v n4
* 158 96
+ 159 5
* 158 17
+ 161 1
= 160 162
imp 157 163
imp 163 157
hyp
mp 155 166 166
+ 159 1
= 160 168
+ 1 96
= 170 13
= 96 5
imp 171 172
all 173
spec 46 5 166
spec 174 1 175
spec 44 159 176
v n5
* 178 158
+ 179 17
= 180 1
* 178 1
+ 182 5
+ 179 5
= 183 184
= 1 96
= 1 158
refl 96
law 188
subst 187 96 17 166 189
refl 17
law 191
subst 186 17 96 190 192
refl 168
law 194
subst 185 96 17 193 195
subst 181 162 168 196 166
mp 169 177 197
mp 88 167 198
intro 199
intro 200
+ 158 1
= 202 96
imp 203 83
all 204
imp 205 83
imp 206 83
= 97 158
imp 208 83
all 209
imp 210 83
= 17 96
imp 212 83
s 96
+ 214 1
= 215 158
imp 216 83
all 217
imp 218 83
* 178 96
+ 220 5
s 221
+ 222 1
= 223 180
imp 224 83
all 225
imp 226 83
= 162 160
v n6
* 229 158
+ 230 17
s 231
+ 232 1
= 233 5
imp 234 83
all 235
imp 236 83
= 221 1
imp 238 83
imp 237 239
spec 132 162 166
spec 240 160 241
mp 227 242 166
= 1 180
refl 160
law 245
subst 244 160 162 166 246
mp 228 243 247
intro 248
= 7 178
imp 250 83
all 251
* 229 178
+ 253 96
= 233 254
imp 255 83
all 256
imp 257 83
s 158
+ 259 1
= 260 178
imp 261 83
all 262
v n7
* 264 178
+ 265 96
s 266
+ 267 1
* 264 229
+ 269 158
= 268 270
imp 271 83
all 272
imp 273 83
* 229 1
+ 5 275
+ 276 96
+ 232 277
= 278 254
spec 272 277 166
* 264 5
+ 17 281
+ 282 158
+ 267 283
* 264 1
+ 285 158
= 284 286
= 1 229
s 178
+ 289 5
= 1 290
refl 260
law 292
subst 291 260 178 166 293
refl 178
law 295
subst 288 178 260 294 296
* 1 178
+ 298 96
s 299
+ 17 64
+ 301 158
+ 300 302
* 1 290
+ 304 158
= 303 305
+ 111 5
= 1 264
+ 214 17
= 1 309
refl 307
law 311
subst 310 307 229 166 312
refl 229
law 314
subst 308 229 307 313 315
* 309 178
+ 317 96
s 318
* 309 5
+ 17 320
+ 321 158
+ 319 322
= 323 1
* 1 17
* 5 158
* 17 158
+ 96 158
+ 327 328
+ 17 329
+ 326 330
+ 5 331
+ 325 332
+ 64 333
+ 1 334
+ 51 335
* 307 260
+ 337 96
* 309 290
+ 339 158
= 1 340
= 340 1
+ 327 158
+ 17 343
+ 326 344
+ 5 345
+ 325 346
+ 64 347
+ 1 348
+ 51 349
+ 350 96
* 5 17
* 5 96
* 17 178
* 96 178
+ 355 178
+ 96 356
+ 354 357
+ 17 358
+ 353 359
+ 352 360
+ 5 361
+ 51 362
+ 363 158
= 364 1
+ 349 96
+ 51 366
+ 362 158
+ 51 368
+ 51 1
= 369 370
= 368 1
+ 348 96
+ 1 373
+ 361 158
+ 5 375
= 376 8
= 375 1
+ 347 96
+ 64 379
+ 360 158
+ 352 381
+ 352 1
= 382 383
= 381 1
+ 346 96
+ 325 386
+ 359 158
+ 353 388
+ 353 1
= 389 390
= 388 1
+ 345 96
+ 5 393
+ 358 158
+ 17 395
= 396 25
= 395 1
+ 344 96
+ 326 399
+ 357 158
+ 354 401
+ 354 1
= 402 403
= 401 1
+ 343 96
+ 17 406
+ 356 158
+ 96 408
= 409 97
= 408 1
+ 158 96
+ 327 412
+ 178 158
+ 355 414
+ 355 1
= 415 416
+ 178 1
+ 1 178
= 418 419
spec 15 158 166
spec 420 96 421
refl 413
law 423
subst 417 412 328 422 424
+ 356 1
+ 355 418
= 426 427
* 158 229
+ 429 5
+ 430 1
+ 429 8
= 431 432
all 433
spec 23 327 166
spec 434 158 435
spec 428 96 436
subst 411 413 329 425 437
refl 407
law 439
subst 410 406 329 438 440
+ 357 1
+ 96 426
= 442 443
+ 158 5
+ 445 1
+ 158 8
= 446 447
all 448
spec 23 17 166
spec 449 343 450
spec 444 96 451
subst 405 407 330 441 452
refl 400
law 454
subst 404 399 330 453 455
+ 358 1
+ 354 442
= 457 458
* 96 229
+ 460 5
+ 461 1
+ 460 8
= 462 463
all 464
spec 23 326 166
spec 465 344 466
spec 459 96 467
subst 398 400 331 456 468
refl 394
law 470
subst 397 393 331 469 471
+ 359 1
+ 17 457
= 473 474
+ 96 5
+ 476 1
+ 96 8
= 477 478
all 479
spec 23 5 166
spec 480 345 481
spec 475 96 482
subst 392 394 332 472 483
refl 387
law 485
subst 391 386 332 484 486
+ 360 1
+ 353 473
= 488 489
+ 327 5
+ 491 1
+ 327 8
= 492 493
all 494
spec 23 325 166
spec 495 346 496
spec 490 96 497
subst 385 387 333 487 498
refl 380
law 500
subst 384 379 333 499 501
+ 361 1
+ 352 488
= 503 504
* 17 96
+ 506 5
+ 507 1
+ 506 8
= 508 509
all 510
spec 23 64 166
spec 511 347 512
spec 505 96 513
subst 378 380 334 502 514
refl 374
law 516
subst 377 373 334 515 517
+ 362 1
+ 5 503
= 519 520
spec 23 1 166
spec 22 348 522
spec 521 96 523
subst 372 374 335 518 524
refl 367
law 526
subst 371 366 335 525 527
+ 363 1
+ 51 519
= 529 530
+ 51 5
+ 532 1
+ 51 8
= 533 534
all 535
spec 23 51 166
spec 536 349 537
spec 531 96 538
subst 365 367 336 528 539
+ 1 158
= 340 541
= 339 1
+ 5 17
+ 51 544
+ 51 541
* 545 546
+ 17 96
+ 51 548
+ 5 178
+ 51 550
* 549 551
= 552 1
+ 17 327
+ 326 554
+ 5 555
+ 325 556
+ 64 557
+ 546 558
+ 96 355
+ 354 560
+ 17 561
+ 353 562
+ 352 563
+ 551 564
= 565 1
+ 541 558
+ 51 567
+ 550 564
+ 51 569
= 570 370
= 569 1
+ 158 558
+ 1 573
+ 178 564
+ 5 575
= 576 8
= 575 1
+ 158 557
+ 64 579
+ 178 563
+ 352 581
= 582 383
= 581 1
+ 158 556
+ 325 585
+ 178 562
+ 353 587
= 588 390
= 587 1
+ 158 555
+ 5 591
+ 178 561
+ 17 593
= 594 25
= 593 1
+ 158 554
+ 326 597
+ 178 560
+ 354 599
= 600 403
= 599 1
+ 158 327
+ 17 603
+ 178 355
+ 96 605
= 606 97
spec 420 327 421
refl 604
law 609
subst 607 603 343 608 610
+ 178 97
+ 96 418
= 612 613
+ 229 8
+ 229 1
+ 5 616
= 615 617
all 618
spec 34 158 166
spec 619 17 620
spec 614 327 621
subst 602 604 344 611 622
refl 598
law 624
subst 601 597 344 623 625
+ 178 403
+ 354 418
= 627 628
spec 619 326 620
spec 629 554 630
subst 596 598 345 626 631
refl 592
law 633
subst 595 591 345 632 634
+ 178 25
+ 17 418
= 636 637
spec 619 5 620
spec 638 555 639
subst 590 592 346 635 640
refl 586
law 642
subst 589 585 346 641 643
+ 178 390
+ 353 418
= 645 646
spec 619 325 620
spec 647 556 648
subst 584 586 347 644 649
refl 580
law 651
subst 583 579 347 650 652
+ 178 383
+ 352 418
= 654 655
spec 619 64 620
spec 656 557 657
subst 578 580 348 653 658
refl 574
law 660
subst 577 573 348 659 661
+ 550 1
+ 5 418
= 663 664
spec 22 158 522
spec 665 558 666
subst 572 574 349 662 667
refl 568
law 669
subst 571 567 349 668 670
+ 551 1
+ 51 663
= 672 673
spec 536 541 537
spec 674 558 675
subst 566 568 350 671 676
* 51 546
* 544 546
+ 678 679
* 51 551
* 548 551
+ 681 682
= 683 1
+ 546 679
+ 551 682
= 686 672
= 682 1
+ 5 326
+ 64 689
+ 325 554
+ 690 691
+ 17 354
+ 352 693
+ 353 560
+ 694 695
= 696 1
+ 689 691
+ 64 698
+ 693 695
+ 352 700
= 701 383
= 700 1
+ 325 555
+ 5 704
+ 17 390
+ 353 25
= 706 707
+ 5 97
= 478 709
all 710
spec 34 5 166
spec 711 325 712
spec 708 555 713
+ 326 691
+ 5 715
+ 354 695
+ 17 717
= 718 25
+ 354 390
+ 353 403
= 720 721
+ 460 1
+ 5 723
= 463 724
all 725
spec 34 326 166
spec 726 325 727
spec 722 554 728
refl 716
law 730
subst 719 715 704 729 731
+ 693 1
+ 17 403
= 733 734
spec 480 326 481
spec 735 691 736
subst 703 716 705 732 737
subst 703 705 557 714 738
refl 699
law 740
subst 702 698 557 739 741
+ 694 1
+ 352 733
= 743 744
spec 511 689 512
spec 745 691 746
subst 697 699 558 742 747
* 5 546
* 17 546
+ 749 750
* 17 551
* 96 551
+ 752 753
= 754 1
+ 690 750
+ 694 753
= 757 743
= 753 1
+ 325 327
+ 17 760
+ 96 390
+ 353 97
= 762 763
+ 5 202
= 447 765
all 766
spec 34 17 166
spec 767 325 768
spec 764 327 769
* 17 51
* 17 541
+ 771 772
* 96 51
* 96 550
+ 774 775
= 776 1
+ 17 772
+ 96 775
= 779 97
= 775 1
+ 70 327
* 96 5
+ 783 355
+ 1 355
= 784 785
* 96 1
* 1 96
= 787 788
spec 66 17 166
spec 789 1 790
refl 782
law 792
subst 786 70 325 791 793
* 96 8
+ 783 787
= 795 796
* 158 8
* 158 5
* 158 1
+ 799 800
= 798 801
all 802
spec 74 17 166
spec 803 1 804
spec 797 158 805
subst 781 782 760 794 806
refl 778
law 808
subst 780 772 760 807 809
+ 1 775
= 776 811
spec 53 17 166
refl 773
law 814
subst 812 771 17 813 815
subst 777 778 761 810 816
* 96 370
+ 774 787
= 818 819
spec 803 51 804
spec 820 541 821
subst 759 773 761 817 822
subst 759 761 691 770 823
refl 756
law 825
subst 758 750 691 824 826
+ 1 753
= 754 828
= 752 1
+ 64 326
+ 5 831
+ 17 383
+ 352 25
= 833 834
spec 711 64 712
spec 835 326 836
* 5 51
* 5 541
+ 838 839
* 17 550
+ 771 841
= 842 1
+ 5 839
+ 17 841
= 845 25
= 841 1
+ 59 326
+ 69 354
+ 1 354
= 849 850
= 70 325
spec 66 5 166
spec 852 1 853
refl 848
law 855
subst 851 59 64 854 856
all 797
spec 74 5 166
spec 858 1 859
spec 72 158 860
subst 847 848 831 857 861
refl 844
law 863
subst 846 839 831 862 864
+ 1 841
= 842 866
spec 53 5 166
refl 840
law 869
subst 867 838 5 868 870
subst 843 844 832 865 871
* 17 370
+ 771 70
= 873 874
spec 858 51 859
spec 875 541 876
subst 830 840 832 872 877
subst 830 832 690 837 878
refl 751
law 880
subst 829 749 690 879 881
subst 755 756 692 827 882
* 548 1
+ 70 787
= 884 885
* 476 1
+ 787 59
= 887 888
all 889
spec 80 5 166
spec 890 17 891
spec 886 546 892
subst 688 751 692 883 893
subst 688 692 558 748 894
refl 685
law 896
subst 687 679 558 895 897
+ 1 682
= 683 899
= 681 1
* 51 51
* 51 541
+ 902 903
* 51 550
+ 902 905
= 906 1
+ 51 903
+ 51 905
= 909 370
= 905 1
* 51 158
+ 55 912
* 51 5
* 51 178
+ 914 915
= 916 1
+ 1 912
+ 5 915
= 919 8
spec 56 158 166
refl 918
law 922
subst 920 912 158 921 923
+ 1 915
= 916 925
spec 56 1 166
refl 913
law 928
subst 926 55 1 927 929
subst 917 918 541 924 930
* 51 8
+ 914 55
= 932 933
all 934
spec 74 51 166
spec 935 1 936
spec 934 158 937
subst 911 913 541 931 938
refl 908
law 940
subst 910 903 541 939 941
+ 1 905
= 906 943
spec 56 51 166
refl 904
law 946
subst 944 902 51 945 947
subst 907 908 546 942 948
* 51 370
+ 902 55
= 950 951
spec 935 51 936
spec 952 541 953
subst 901 904 546 949 954
refl 680
law 956
subst 900 678 546 955 957
subst 684 685 559 898 958
* 549 1
+ 55 884
= 960 961
* 532 1
+ 55 59
= 963 964
all 965
spec 80 51 166
spec 966 544 967
spec 962 546 968
subst 553 680 559 959 969
subst 553 559 350 677 970
* 545 260
* 549 290
= 973 960
= 290 1
+ 51 158
+ 976 1
+ 51 178
+ 978 5
= 979 1
+ 51 202
+ 178 5
+ 51 982
= 983 370
spec 420 1 421
refl 981
law 986
subst 984 202 541 985 987
+ 978 1
+ 51 418
= 989 990
spec 536 158 537
spec 991 1 992
subst 980 981 546 988 993
= 290 13
= 289 1
+ 158 51
spec 420 51 421
+ 178 51
= 1 999
= 999 1
+ 158 0
s 1002
+ 178 0
s 1004
= 1005 136
add0 158
law 1007
refl 1003
law 1009
subst 1006 1002 158 1008 1010
addS 158 0
law 1012
subst 1001 1003 259 1011 1013
refl 997
law 1015
subst 1000 997 259 1014 1016
subst 996 997 976 998 1017
subst 995 259 976 1018 293
subst 975 977 546 994 1019
refl 972
law 1021
subst 974 260 546 1020 1022
= 339 304
= 309 1
+ 51 17
+ 1026 5
+ 51 96
+ 1028 17
= 1029 1
+ 51 18
+ 96 17
+ 51 1032
= 1033 370
= 97 170
spec 15 17 166
spec 1035 5 1036
refl 1031
law 1038
subst 1034 18 544 1037 1039
+ 1028 1
+ 51 97
= 1041 1042
spec 536 17 537
spec 1043 5 1044
subst 1030 1031 545 1040 1045
= 309 42
= 214 1
+ 17 51
spec 1035 51 1036
+ 96 51
= 1 1051
= 1051 1
+ 17 0
s 1054
+ 96 0
s 1056
= 1057 136
add0 17
law 1059
refl 1055
law 1061
subst 1058 1054 17 1060 1062
addS 17 0
law 1064
subst 1053 1055 111 1063 1065
refl 1049
law 1067
subst 1052 1049 111 1066 1068
subst 1048 1049 1026 1050 1069
subst 1047 111 1026 1070 312
subst 1025 1027 545 1046 1071
refl 337
law 1073
subst 1024 307 545 1072 1074
subst 543 972 547 1023 1075
subst 543 547 350 971 1076
refl 338
law 1078
subst 542 337 350 1077 1079
subst 342 351 336 540 1080
subst 341 338 336 1081 1079
+ 51 345
+ 5 96
+ 325 1084
+ 64 1085
+ 1 1086
+ 1083 1087
+ 51 358
+ 17 158
+ 353 1090
+ 352 1091
+ 5 1092
+ 1089 1093
= 1094 1
+ 345 1087
+ 51 1096
+ 358 1093
+ 51 1098
= 1099 370
= 1098 1
+ 5 330
+ 325 1102
+ 64 1103
+ 1 1104
+ 326 1105
+ 158 178
+ 355 1107
+ 96 1108
+ 17 1109
+ 353 1110
+ 352 1111
+ 5 1112
+ 354 1113
= 1114 1
+ 326 1104
+ 1 1116
+ 354 1112
+ 5 1118
= 1119 8
= 1118 1
+ 326 1103
+ 64 1122
+ 354 1111
+ 352 1124
= 1125 383
= 1124 1
+ 326 1102
+ 325 1128
+ 354 1110
+ 353 1130
= 1131 390
+ 354 25
= 1133 734
spec 726 5 727
spec 1134 330 1135
refl 1129
law 1137
subst 1132 1128 332 1136 1138
spec 722 1102 728
subst 1127 1129 333 1139 1140
refl 1123
law 1142
subst 1126 1122 333 1141 1143
+ 354 383
+ 352 403
= 1145 1146
spec 726 64 727
spec 1147 1103 1148
subst 1121 1123 334 1144 1149
refl 1117
law 1151
subst 1120 1116 334 1150 1152
+ 354 8
+ 5 403
= 1154 1155
spec 726 1 727
spec 1156 1104 1157
subst 1115 1117 335 1153 1158
+ 344 1087
+ 326 1160
+ 357 1093
+ 354 1162
= 1163 403
= 1162 1
+ 5 329
+ 325 1166
+ 64 1167
+ 1 1168
+ 17 1169
+ 17 1108
+ 353 1171
+ 352 1172
+ 5 1173
+ 96 1174
= 1175 1
+ 17 1168
+ 1 1177
+ 96 1173
+ 5 1179
= 1180 8
= 1179 1
+ 17 1167
+ 64 1183
+ 96 1172
+ 352 1185
= 1186 383
= 1185 1
+ 17 1166
+ 325 1189
+ 96 1171
+ 353 1191
= 1192 390
+ 96 25
+ 17 97
= 1194 1195
spec 767 5 768
spec 1196 329 1197
refl 1190
law 1199
subst 1193 1189 1102 1198 1200
spec 764 1166 769
subst 1188 1190 1103 1201 1202
refl 1184
law 1204
subst 1187 1183 1103 1203 1205
+ 96 383
+ 352 97
= 1207 1208
spec 767 64 768
spec 1209 1167 1210
subst 1182 1184 1104 1206 1211
refl 1178
law 1213
subst 1181 1177 1104 1212 1214
spec 767 1 768
spec 710 1168 1216
subst 1176 1178 1105 1215 1217
+ 343 1087
+ 17 1219
+ 356 1093
+ 96 1221
= 1222 97
= 1221 1
+ 5 328
+ 325 1225
+ 64 1226
+ 1 1227
+ 327 1228
+ 17 1107
+ 353 1230
+ 352 1231
+ 5 1232
+ 355 1233
= 1234 1
+ 327 1227
+ 1 1236
+ 355 1232
+ 5 1238
= 1239 8
= 1238 1
+ 327 1226
+ 64 1242
+ 355 1231
+ 352 1244
= 1245 383
= 1244 1
+ 327 1225
+ 325 1248
+ 355 1230
+ 353 1250
= 1251 390
+ 355 25
+ 17 416
= 1253 1254
+ 429 1
+ 5 1256
= 432 1257
all 1258
spec 34 327 166
spec 1259 5 1260
spec 1255 328 1261
refl 1249
law 1263
subst 1252 1248 1166 1262 1264
+ 355 390
+ 353 416
= 1266 1267
spec 1259 325 1260
spec 1268 1225 1269
subst 1247 1249 1167 1265 1270
refl 1243
law 1272
subst 1246 1242 1167 1271 1273
+ 355 383
+ 352 416
= 1275 1276
spec 1259 64 1260
spec 1277 1226 1278
subst 1241 1243 1168 1274 1279
refl 1237
law 1281
subst 1240 1236 1168 1280 1282
+ 355 8
+ 5 416
= 1284 1285
spec 1259 1 1260
spec 1286 1227 1287
subst 1235 1237 1169 1283 1288
+ 158 1087
+ 327 1290
+ 178 1093
+ 355 1292
= 1293 416
= 1292 1
+ 158 1086
+ 1 1296
+ 178 1092
+ 5 1298
= 1299 8
= 1298 1
+ 158 1085
+ 64 1302
+ 178 1091
+ 352 1304
= 1305 383
= 1304 1
+ 158 1084
+ 325 1308
+ 178 1090
+ 353 1310
= 1311 390
= 1310 1
+ 5 412
+ 17 414
= 1315 25
refl 1314
law 1317
subst 1316 412 328 422 1318
spec 638 96 639
subst 1313 1314 1225 1319 1320
refl 1309
law 1322
subst 1312 1308 1225 1321 1323
spec 647 1084 648
subst 1307 1309 1226 1324 1325
refl 1303
law 1327
subst 1306 1302 1226 1326 1328
spec 656 1085 657
subst 1301 1303 1227 1329 1330
refl 1297
law 1332
subst 1300 1296 1227 1331 1333
+ 178 8
= 1335 664
spec 619 1 620
spec 1336 1086 1337
subst 1295 1297 1228 1334 1338
refl 1291
law 1340
subst 1294 1290 1228 1339 1341
spec 428 1087 436
subst 1224 1291 1229 1342 1343
subst 1224 1229 1169 1289 1344
refl 1220
law 1346
subst 1223 1219 1169 1345 1347
spec 444 1087 451
subst 1165 1220 1170 1348 1349
subst 1165 1170 1105 1218 1350
refl 1161
law 1352
subst 1164 1160 1105 1351 1353
spec 459 1087 467
subst 1101 1161 1106 1354 1355
subst 1101 1106 335 1159 1356
refl 1097
law 1358
subst 1100 1096 335 1357 1359
+ 1089 1
+ 51 457
= 1361 1362
spec 536 345 537
spec 1363 1087 1364
subst 1095 1097 336 1360 1365
* 307 1
+ 5 1367
+ 1368 96
+ 1083 1369
+ 1089 322
= 1371 1361
= 322 1
+ 325 5
+ 64 1374
+ 1 1375
+ 1376 96
+ 353 17
+ 352 1378
+ 5 1379
+ 1380 158
= 1381 1
+ 1375 96
+ 1 1383
+ 1379 158
+ 5 1385
= 1386 8
= 1385 1
+ 1374 96
+ 64 1389
+ 1378 158
+ 352 1391
= 1392 383
+ 1378 1
= 1394 707
spec 495 5 496
spec 1395 96 1396
refl 1390
law 1398
subst 1393 1389 1085 1397 1399
+ 1379 1
+ 352 1394
= 1401 1402
spec 511 1374 512
spec 1403 96 1404
subst 1388 1390 1086 1400 1405
refl 1384
law 1407
subst 1387 1383 1086 1406 1408
+ 1380 1
+ 5 1401
= 1410 1411
spec 22 1375 522
spec 1412 96 1413
subst 1382 1384 1087 1409 1414
= 322 541
= 321 1
+ 64 325
+ 1 1418
+ 5 1419
+ 352 353
+ 5 1421
+ 17 1422
= 1423 1
+ 5 1418
+ 1 1425
+ 17 1421
+ 5 1427
= 1428 8
= 1427 1
+ 5 325
+ 64 1431
+ 17 353
+ 352 1433
= 1434 383
= 25 42
spec 15 5 166
spec 1436 325 1437
refl 1432
law 1439
subst 1435 1431 1374 1438 1440
spec 835 325 836
subst 1430 1432 1375 1441 1442
refl 1426
law 1444
subst 1429 1425 1375 1443 1445
spec 711 1 712
spec 32 1418 1447
subst 1424 1426 1376 1446 1448
= 321 25
= 320 1
* 545 1
* 549 5
= 1453 1
* 544 1
+ 55 1455
* 548 5
+ 914 1457
= 1458 1
+ 1 1455
+ 5 1457
= 1461 8
= 1457 1
+ 59 70
+ 69 783
= 1465 1
+ 64 70
+ 352 783
= 1468 383
refl 1467
law 1470
subst 1469 70 325 791 1471
+ 1 783
= 1465 1473
refl 1464
law 1475
subst 1474 59 64 854 1476
subst 1466 1467 1418 1472 1477
spec 886 1 892
subst 1463 1464 1418 1478 1479
refl 1460
law 1481
subst 1462 1455 1418 1480 1482
+ 1 1457
= 1458 1484
refl 1456
law 1486
subst 1485 55 1 927 1487
subst 1459 1460 1419 1483 1488
spec 962 1 968
subst 1454 1456 1419 1489 1490
= 320 64
refl 1367
law 1493
subst 1492 307 545 1072 1494
subst 1451 1452 1419 1491 1495
refl 1368
law 1497
subst 1450 1367 1419 1496 1498
subst 1417 1420 1376 1449 1499
refl 1369
law 1501
subst 1416 1368 1376 1500 1502
subst 1373 1377 1087 1415 1503
refl 1370
law 1505
subst 1372 1369 1087 1504 1506
+ 1 322
= 323 1508
* 307 158
+ 1510 17
s 1511
= 319 1
+ 345 51
+ 358 51
= 1515 1
+ 51 344
+ 326 1517
+ 354 370
+ 51 403
= 1519 1520
spec 726 51 727
spec 1521 344 1522
+ 344 51
+ 326 1524
+ 357 51
+ 354 1526
= 1527 403
= 1526 1
+ 51 343
+ 17 1530
+ 96 370
= 1532 1042
spec 767 51 768
spec 1533 343 1534
+ 343 51
+ 17 1536
+ 356 51
+ 96 1538
= 1539 97
= 1538 1
+ 327 976
+ 355 370
+ 51 416
= 1543 1544
spec 1259 51 1260
spec 1545 158 1546
+ 327 997
+ 355 999
= 1549 416
refl 1548
law 1551
subst 1550 997 976 998 1552
spec 428 51 436
subst 1541 1548 1542 1553 1554
subst 1541 1542 1530 1547 1555
refl 1537
law 1557
subst 1540 1536 1530 1556 1558
spec 444 51 451
subst 1529 1537 1531 1559 1560
subst 1529 1531 1517 1535 1561
refl 1525
law 1563
subst 1528 1524 1517 1562 1564
spec 459 51 467
subst 1516 1525 1518 1565 1566
subst 1516 1518 1083 1523 1567
s 345
= 1 1515
+ 345 0
s 1571
+ 358 0
s 1573
= 1574 136
add0 345
law 1576
refl 1572
law 1578
subst 1575 1571 345 1577 1579
addS 345 0
law 1581
subst 1516 1572 1569 1580 1582
refl 1514
law 1584
subst 1570 1514 1569 1583 1585
= 319 136
= 318 1
+ 326 343
+ 1589 17
+ 354 356
+ 1591 96
= 1592 1
+ 343 17
+ 326 1594
+ 356 96
+ 354 1596
= 1597 403
= 1596 1
+ 327 1090
+ 355 97
+ 96 416
= 1601 1602
spec 1259 17 1260
spec 1603 158 1604
+ 158 17
+ 327 1606
+ 178 96
+ 355 1608
= 1609 416
spec 420 17 421
refl 1607
law 1612
subst 1610 1606 1090 1611 1613
spec 428 17 436
subst 1599 1607 1600 1614 1615
subst 1599 1600 344 1605 1616
refl 1595
law 1618
subst 1598 1594 344 1617 1619
+ 1591 1
+ 354 426
= 1621 1622
spec 465 343 466
spec 1623 17 1624
subst 1593 1595 345 1620 1625
= 318 170
= 317 1
* 545 158
* 549 178
= 1630 1
+ 326 327
+ 158 1632
+ 354 355
+ 178 1634
= 1635 1
+ 326 603
+ 354 605
= 1638 403
refl 1637
law 1640
subst 1639 603 343 608 1641
spec 629 327 630
subst 1636 1637 1589 1642 1643
* 544 158
+ 912 1645
* 548 178
+ 915 1647
= 1648 1
+ 158 1645
+ 178 1647
= 1651 418
spec 886 158 892
refl 1650
law 1654
subst 1652 1645 1632 1653 1655
+ 1 1647
= 1648 1657
refl 1646
law 1659
subst 1658 912 158 921 1660
subst 1649 1650 1633 1656 1661
spec 962 158 968
subst 1631 1646 1633 1662 1663
subst 1631 1633 1589 1644 1664
= 317 298
refl 1510
law 1667
subst 1666 307 545 1072 1668
subst 1628 1629 1589 1665 1669
refl 1511
law 1671
subst 1627 1510 1589 1670 1672
subst 1588 1590 345 1626 1673
refl 1512
law 1675
subst 1587 1511 345 1674 1676
subst 1513 1569 1514 1586 1677
subst 1513 1514 1083 1568 1678
+ 1512 1369
refl 1680
law 1681
subst 1509 1512 1083 1679 1682
subst 324 1370 1088 1507 1683
subst 324 1088 336 1366 1684
subst 324 336 338 1082 1685
subst 306 307 229 316 1686
subst 287 260 178 297 1687
mp 279 280 1688
intro 1689
mp 274 166 1690
intro 1691
gen 1692
mp 263 166 1693
intro 1694
dne 1695
mp 258 166 1696
intro 1697
gen 1698
mp 252 166 1699
intro 1700
dne 1701
mp 227 249 1702
intro 1703
= 202 5
imp 1705 83
all 1706
imp 1707 83
= 96 1
imp 1709 83
= 260 5
imp 1711 83
all 1712
imp 1713 83
imp 1710 1714
imp 1708 1715
spec 153 17 166
spec 1716 96 1717
mp 211 1718 166
mp 213 1719 166
mp 219 1704 1720
intro 1721
subst 186 17 96 166 192
mp 155 166 1723
intro 1724
mp 213 1722 1725
intro 1726
= 418 5
imp 1728 83
all 1729
imp 1730 83
imp 1731 83
= 8 178
imp 1733 83
all 1734
imp 1735 83
imp 1732 1736
spec 149 96 166
spec 1737 17 1738
mp 207 1739 166
mp 211 1727 1740
mp 83 166 1741
intro 1742
= 260 96
imp 1744 83
all 1745
imp 1746 83
s 180
+ 1748 1
= 1749 221
imp 1750 83
all 1751
imp 1752 83
s 254
+ 1754 1
= 1755 5
imp 1756 83
all 1757
imp 1758 83
imp 181 83
imp 1759 1760
spec 132 160 166
spec 1761 162 1762
mp 1753 1763 166
mp 163 1764 166
intro 1765
= 112 178
imp 1767 83
all 1768
= 1755 231
imp 1770 83
all 1771
imp 1772 83
+ 289 1
= 1774 158
imp 1775 83
all 1776
s 270
+ 1778 1
= 1779 266
imp 1780 83
all 1781
imp 1782 83
+ 276 17
+ 1754 1784
= 1785 231
spec 1781 1784 166
+ 282 96
+ 1778 1788
+ 285 96
= 1789 1790
= 1 178
s 229
+ 1793 5
= 1 1794
refl 1774
law 1796
subst 1795 1774 158 166 1797
refl 158
law 1799
subst 1792 158 1774 1798 1800
* 1 229
+ 1802 158
s 1803
+ 301 96
+ 1804 1805
* 1 1794
+ 1807 96
= 1806 1808
+ 214 5
+ 259 17
= 1 1811
refl 1810
law 1813
subst 1812 1810 229 166 1814
subst 308 229 1810 1815 315
* 1811 229
+ 1817 158
s 1818
* 1811 5
+ 17 1820
+ 1821 96
+ 1819 1822
= 1823 1
* 5 178
+ 17 357
+ 1825 1826
+ 5 1827
+ 788 1828
+ 64 1829
+ 1 1830
+ 51 1831
* 1810 1774
+ 1833 17
* 1811 1794
+ 1835 96
= 1 1836
= 1836 1
+ 1825 357
+ 5 1839
+ 788 1840
+ 64 1841
+ 1 1842
+ 51 1843
+ 1844 17
* 17 229
+ 429 229
+ 158 1847
+ 1846 1848
+ 17 1849
+ 326 1850
+ 352 1851
+ 5 1852
+ 51 1853
+ 1854 96
= 1855 1
+ 1843 17
+ 51 1857
+ 1853 96
+ 51 1859
= 1860 370
= 1859 1
+ 1842 17
+ 1 1863
+ 1852 96
+ 5 1865
= 1866 8
= 1865 1
+ 1841 17
+ 64 1869
+ 1851 96
+ 352 1871
= 1872 383
= 1871 1
+ 1840 17
+ 788 1875
+ 1850 96
+ 326 1877
+ 326 1
= 1878 1879
= 1877 1
+ 1839 17
+ 5 1882
+ 1849 96
+ 17 1884
= 1885 25
= 1884 1
+ 357 17
+ 1825 1888
+ 1848 96
+ 1846 1890
+ 1846 1
= 1891 1892
= 1890 1
+ 17 356
+ 96 1895
+ 158 97
+ 96 202
= 1897 1898
all 1336
spec 34 96 166
spec 1900 17 1901
spec 1899 356 1902
+ 356 17
+ 96 1904
+ 1847 96
+ 158 1906
= 1907 202
= 1906 1
+ 17 178
+ 355 1910
+ 429 97
+ 96 1256
= 1912 1913
* 178 264
+ 1915 8
+ 1915 1
+ 5 1917
= 1916 1918
all 1919
spec 34 355 166
spec 1920 17 1921
spec 1914 178 1922
+ 178 17
+ 355 1924
+ 229 96
+ 429 1926
= 1927 1256
+ 1 229
= 616 1929
spec 15 178 166
spec 1930 17 1931
refl 1925
law 1933
subst 1928 1924 1910 1932 1934
+ 1847 1
+ 429 616
= 1936 1937
+ 1915 5
+ 1939 1
= 1940 1916
all 1941
spec 23 355 166
spec 1942 178 1943
spec 1938 17 1944
subst 1909 1925 1911 1935 1945
subst 1909 1911 1895 1923 1946
refl 1905
law 1948
subst 1908 1904 1895 1947 1949
+ 1848 1
+ 158 1936
= 1951 1952
+ 982 1
= 1954 1335
all 1955
spec 23 96 166
spec 1956 356 1957
spec 1953 17 1958
subst 1894 1905 1896 1950 1959
subst 1894 1896 1826 1903 1960
refl 1889
law 1962
subst 1893 1888 1826 1961 1963
+ 1849 1
+ 1846 1951
= 1965 1966
* 96 264
+ 1968 5
+ 1969 1
+ 1968 8
= 1970 1971
all 1972
spec 23 1825 166
spec 1973 357 1974
spec 1967 17 1975
subst 1887 1889 1827 1964 1976
refl 1883
law 1978
subst 1886 1882 1827 1977 1979
+ 1850 1
+ 17 1965
= 1981 1982
spec 480 1839 481
spec 1983 17 1984
subst 1881 1883 1828 1980 1985
refl 1876
law 1987
subst 1880 1875 1828 1986 1988
+ 1851 1
+ 326 1981
= 1990 1991
+ 354 5
+ 1993 1
= 1994 1154
all 1995
spec 23 788 166
spec 1996 1840 1997
spec 1992 17 1998
subst 1874 1876 1829 1989 1999
refl 1870
law 2001
subst 1873 1869 1829 2000 2002
+ 1852 1
+ 352 1990
= 2004 2005
spec 511 1841 512
spec 2006 17 2007
subst 1868 1870 1830 2003 2008
refl 1864
law 2010
subst 1867 1863 1830 2009 2011
+ 1853 1
+ 5 2004
= 2013 2014
spec 22 1842 522
spec 2015 17 2016
subst 1862 1864 1831 2012 2017
refl 1858
law 2019
subst 1861 1857 1831 2018 2020
+ 1854 1
+ 51 2013
= 2022 2023
spec 536 1843 537
spec 2024 17 2025
subst 1856 1858 1832 2021 2026
= 1836 170
= 1835 1
+ 51 1084
+ 51 419
* 2030 2031
+ 51 1090
+ 5 229
+ 51 2034
* 2033 2035
= 2036 1
+ 1825 560
+ 5 2038
+ 788 2039
+ 64 2040
+ 2031 2041
+ 158 429
+ 1846 2043
+ 17 2044
+ 326 2045
+ 352 2046
+ 2035 2047
= 2048 1
+ 419 2041
+ 51 2050
+ 2034 2047
+ 51 2052
= 2053 370
= 2052 1
+ 178 2041
+ 1 2056
+ 229 2047
+ 5 2058
= 2059 8
= 2058 1
+ 178 2040
+ 64 2062
+ 229 2046
+ 352 2064
= 2065 383
= 2064 1
+ 178 2039
+ 788 2068
+ 229 2045
+ 326 2070
= 2071 1879
= 2070 1
+ 178 2038
+ 5 2074
+ 229 2044
+ 17 2076
= 2077 25
= 2076 1
+ 1825 599
+ 229 2043
+ 1846 2081
= 2082 1892
= 2081 1
+ 229 429
+ 158 2085
= 2086 202
spec 1930 355 1931
refl 606
law 2089
subst 2087 605 356 2088 2090
+ 229 202
+ 158 616
= 2092 2093
+ 264 8
+ 264 1
+ 5 2096
= 2095 2097
all 2098
spec 34 178 166
spec 2099 96 2100
spec 2094 355 2101
subst 2084 606 357 2091 2102
refl 2080
law 2104
subst 2083 599 357 2103 2105
+ 229 1892
+ 1846 616
= 2107 2108
spec 2099 1825 2100
spec 2109 560 2110
subst 2079 2080 1839 2106 2111
refl 2075
law 2113
subst 2078 2074 1839 2112 2114
+ 229 25
+ 17 616
= 2116 2117
spec 2099 5 2100
spec 2118 2038 2119
subst 2073 2075 1840 2115 2120
refl 2069
law 2122
subst 2072 2068 1840 2121 2123
+ 229 1879
+ 326 616
= 2125 2126
spec 2099 788 2100
spec 2127 2039 2128
subst 2067 2069 1841 2124 2129
refl 2063
law 2131
subst 2066 2062 1841 2130 2132
+ 229 383
+ 352 616
= 2134 2135
spec 2099 64 2100
spec 2136 2040 2137
subst 2061 2063 1842 2133 2138
refl 2057
law 2140
subst 2060 2056 1842 2139 2141
+ 2034 1
= 2143 617
spec 22 178 522
spec 2144 2041 2145
subst 2055 2057 1843 2142 2146
refl 2051
law 2148
subst 2054 2050 1843 2147 2149
+ 2035 1
+ 51 2143
= 2151 2152
spec 536 419 537
spec 2153 2041 2154
subst 2049 2051 1844 2150 2155
* 51 2031
* 1084 2031
+ 2157 2158
* 51 2035
* 1090 2035
+ 2160 2161
= 2162 1
+ 2031 2158
+ 2035 2161
= 2165 2151
= 2161 1
+ 5 1825
+ 64 2168
+ 788 560
+ 2169 2170
+ 17 1846
+ 352 2172
+ 326 2043
+ 2173 2174
= 2175 1
+ 2168 2170
+ 64 2177
+ 2172 2174
+ 352 2179
= 2180 383
= 2179 1
+ 788 2038
+ 5 2183
+ 17 1879
+ 326 25
= 2185 2186
spec 711 788 712
spec 2187 2038 2188
+ 1825 2170
+ 5 2190
+ 1846 2174
+ 17 2192
= 2193 25
+ 1846 1879
+ 326 1892
= 2195 2196
+ 1968 1
+ 5 2198
= 1971 2199
all 2200
spec 34 1825 166
spec 2201 788 2202
spec 2197 560 2203
refl 2191
law 2205
subst 2194 2190 2183 2204 2206
+ 2172 1
+ 17 1892
= 2208 2209
spec 480 1825 481
spec 2210 2170 2211
subst 2182 2191 2184 2207 2212
subst 2182 2184 2040 2189 2213
refl 2178
law 2215
subst 2181 2177 2040 2214 2216
+ 2173 1
+ 352 2208
= 2218 2219
spec 511 2168 512
spec 2220 2170 2221
subst 2176 2178 2041 2217 2222
* 5 2031
* 96 2031
+ 2224 2225
* 17 2035
* 158 2035
+ 2227 2228
= 2229 1
+ 2169 2225
+ 2173 2228
= 2232 2218
= 2228 1
+ 788 355
+ 96 2235
+ 158 1879
+ 326 202
= 2237 2238
spec 1900 788 1901
spec 2239 355 2240
* 96 419
+ 774 2242
* 158 51
* 158 2034
+ 2244 2245
= 2246 1
+ 96 2242
+ 158 2245
= 2249 202
= 2245 1
+ 787 355
+ 799 429
+ 1 429
= 2253 2254
* 1 158
= 800 2256
spec 66 96 166
spec 2257 1 2258
refl 2252
law 2260
subst 2255 787 788 2259 2261
* 178 8
* 178 5
+ 2264 182
= 2263 2265
all 2266
spec 74 96 166
spec 2267 1 2268
spec 802 178 2269
subst 2251 2252 2235 2262 2270
refl 2248
law 2272
subst 2250 2242 2235 2271 2273
+ 1 2245
= 2246 2275
spec 53 96 166
refl 2243
law 2278
subst 2276 774 96 2277 2279
subst 2247 2248 2236 2274 2280
* 158 370
+ 2244 800
= 2282 2283
spec 2267 51 2268
spec 2284 419 2285
subst 2234 2243 2236 2281 2286
subst 2234 2236 2170 2241 2287
refl 2231
law 2289
subst 2233 2225 2170 2288 2290
+ 1 2228
= 2229 2292
= 2227 1
+ 64 1825
+ 5 2295
spec 835 1825 836
* 5 419
+ 838 2298
* 17 2034
+ 771 2300
= 2301 1
+ 5 2298
+ 17 2300
= 2304 25
= 2300 1
+ 59 1825
+ 69 1846
+ 1 1846
= 2308 2309
refl 2307
law 2311
subst 2310 59 64 854 2312
spec 72 178 860
subst 2306 2307 2295 2313 2314
refl 2303
law 2316
subst 2305 2298 2295 2315 2317
+ 1 2300
= 2301 2319
refl 2299
law 2321
subst 2320 838 5 868 2322
subst 2302 2303 2296 2318 2323
spec 875 419 876
subst 2294 2299 2296 2324 2325
subst 2294 2296 2169 2297 2326
refl 2226
law 2328
subst 2293 2224 2169 2327 2329
subst 2230 2231 2171 2291 2330
* 1090 1
+ 70 800
= 2332 2333
spec 890 96 891
spec 2334 2031 2335
subst 2167 2226 2171 2331 2336
subst 2167 2171 2041 2223 2337
refl 2164
law 2339
subst 2166 2158 2041 2338 2340
+ 1 2161
= 2162 2342
= 2160 1
* 51 419
+ 902 2345
* 51 2034
+ 902 2347
= 2348 1
+ 51 2345
+ 51 2347
= 2351 370
= 2347 1
+ 55 915
* 51 229
+ 914 2355
= 2356 1
+ 5 2355
= 2358 8
spec 56 178 166
refl 925
law 2361
subst 2359 915 178 2360 2362
+ 1 2355
= 2356 2364
refl 2354
law 2366
subst 2365 55 1 927 2367
subst 2357 925 419 2363 2368
spec 934 178 937
subst 2353 2354 419 2369 2370
refl 2350
law 2372
subst 2352 2345 419 2371 2373
+ 1 2347
= 2348 2375
refl 2346
law 2377
subst 2376 902 51 945 2378
subst 2349 2350 2031 2374 2379
spec 952 419 953
subst 2344 2346 2031 2380 2381
refl 2159
law 2383
subst 2343 2157 2031 2382 2384
subst 2163 2164 2042 2341 2385
* 2033 1
+ 55 2332
= 2387 2388
spec 966 1084 967
spec 2389 2031 2390
subst 2037 2159 2042 2386 2391
subst 2037 2042 1844 2156 2392
* 2030 1774
* 2033 1794
= 2395 2387
= 1794 1
+ 51 229
+ 2398 5
= 2399 1
+ 229 5
+ 51 2401
= 2402 370
spec 1930 1 1931
refl 990
law 2405
subst 2403 418 419 2404 2406
+ 2398 1
+ 51 616
= 2408 2409
spec 536 178 537
spec 2410 1 2411
subst 2400 990 2031 2407 2412
= 1794 13
= 1793 1
spec 1930 51 1931
+ 229 51
= 1 2417
= 2417 1
+ 229 0
s 2420
= 2421 136
add0 178
law 2423
refl 1005
law 2425
subst 2422 1004 178 2424 2426
addS 178 0
law 2428
subst 2419 1005 289 2427 2429
refl 999
law 2431
subst 2418 999 289 2430 2432
subst 2415 999 978 2416 2433
subst 2414 289 978 2434 1797
subst 2397 989 2031 2413 2435
refl 2394
law 2437
subst 2396 1774 2031 2436 2438
= 1835 1807
= 1811 1
+ 1028 5
+ 976 17
= 2443 1
+ 51 476
+ 51 1606
= 2446 370
= 202 541
spec 15 96 166
spec 2448 5 2449
refl 2445
law 2451
subst 2447 476 1084 2450 2452
= 977 981
spec 536 96 537
spec 2454 5 2455
subst 2444 2445 2030 2453 2456
= 1811 42
= 259 1
spec 2448 51 2449
= 1 997
= 997 1
= 1003 136
add0 96
law 2464
refl 1057
law 2466
subst 2463 1056 96 2465 2467
addS 96 0
law 2469
subst 2462 1057 214 2468 2470
refl 1051
law 2472
subst 2461 1051 214 2471 2473
subst 2459 1051 1028 2460 2474
subst 2458 214 1028 2475 1814
subst 2441 2442 2030 2457 2476
refl 1833
law 2478
subst 2440 1810 2030 2477 2479
subst 2029 2394 2032 2439 2480
subst 2029 2032 1844 2393 2481
refl 1834
law 2483
subst 2028 1833 1844 2482 2484
subst 1838 1845 1832 2027 2485
subst 1837 1834 1832 2486 2484
+ 51 1839
+ 788 544
+ 64 2489
+ 1 2490
+ 2488 2491
+ 51 1849
+ 326 548
+ 352 2494
+ 5 2495
+ 2493 2496
= 2497 1
+ 1839 2491
+ 51 2499
+ 1849 2496
+ 51 2501
= 2502 370
= 2501 1
+ 5 1826
+ 788 2505
+ 64 2506
+ 1 2507
+ 1825 2508
+ 96 1848
+ 17 2510
+ 326 2511
+ 352 2512
+ 5 2513
+ 1846 2514
= 2515 1
+ 1825 2507
+ 1 2517
+ 1846 2513
+ 5 2519
= 2520 8
= 2519 1
+ 1825 2506
+ 64 2523
+ 1846 2512
+ 352 2525
= 2526 383
= 2525 1
+ 1825 2505
+ 788 2529
+ 1846 2511
+ 326 2531
= 2532 1879
+ 1846 25
= 2534 2209
spec 2201 5 2202
spec 2535 1826 2536
refl 2530
law 2538
subst 2533 2529 1828 2537 2539
spec 2197 2505 2203
subst 2528 2530 1829 2540 2541
refl 2524
law 2543
subst 2527 2523 1829 2542 2544
+ 1846 383
+ 352 1892
= 2546 2547
spec 2201 64 2202
spec 2548 2506 2549
subst 2522 2524 1830 2545 2550
refl 2518
law 2552
subst 2521 2517 1830 2551 2553
+ 1846 8
+ 5 1892
= 2555 2556
spec 2201 1 2202
spec 2557 2507 2558
subst 2516 2518 1831 2554 2559
+ 357 2491
+ 1825 2561
+ 1848 2496
+ 1846 2563
= 2564 1892
= 2563 1
+ 5 1895
+ 788 2567
+ 64 2568
+ 1 2569
+ 96 2570
+ 96 1847
+ 17 2572
+ 326 2573
+ 352 2574
+ 5 2575
+ 158 2576
= 2577 1
+ 96 2569
+ 1 2579
+ 158 2575
+ 5 2581
= 2582 8
= 2581 1
+ 96 2568
+ 64 2585
+ 158 2574
+ 352 2587
= 2588 383
= 2587 1
+ 96 2567
+ 788 2591
+ 158 2573
+ 326 2593
= 2594 1879
= 2593 1
+ 5 1896
+ 158 2572
+ 17 2598
= 2599 25
refl 2597
law 2601
subst 2600 1896 1826 1903 2602
+ 158 25
+ 17 202
= 2604 2605
spec 1900 5 1901
spec 2606 1895 2607
subst 2596 2597 2505 2603 2608
refl 2592
law 2610
subst 2595 2591 2505 2609 2611
spec 2239 2567 2240
subst 2590 2592 2506 2612 2613
refl 2586
law 2615
subst 2589 2585 2506 2614 2616
+ 158 383
+ 352 202
= 2618 2619
spec 1900 64 1901
spec 2620 2568 2621
subst 2584 2586 2507 2617 2622
refl 2580
law 2624
subst 2583 2579 2507 2623 2625
spec 1900 1 1901
spec 766 2569 2627
subst 2578 2580 2508 2626 2628
+ 356 2491
+ 96 2630
+ 1847 2496
+ 158 2632
= 2633 202
= 2632 1
+ 5 1910
+ 788 2636
+ 64 2637
+ 1 2638
+ 355 2639
+ 96 229
+ 17 2641
+ 326 2642
+ 352 2643
+ 5 2644
+ 429 2645
= 2646 1
+ 355 2638
+ 1 2648
+ 429 2644
+ 5 2650
= 2651 8
= 2650 1
+ 355 2637
+ 64 2654
+ 429 2643
+ 352 2656
= 2657 383
= 2656 1
+ 355 2636
+ 788 2660
+ 429 2642
+ 326 2662
= 2663 1879
= 2662 1
+ 5 1911
+ 429 2641
+ 17 2667
= 2668 25
refl 2666
law 2670
subst 2669 1911 1895 1923 2671
+ 429 25
+ 17 1256
= 2673 2674
spec 1920 5 1921
spec 2675 1910 2676
subst 2665 2666 2567 2672 2677
refl 2661
law 2679
subst 2664 2660 2567 2678 2680
+ 429 1879
+ 326 1256
= 2682 2683
spec 1920 788 1921
spec 2684 2636 2685
subst 2659 2661 2568 2681 2686
refl 2655
law 2688
subst 2658 2654 2568 2687 2689
+ 429 383
+ 352 1256
= 2691 2692
spec 1920 64 1921
spec 2693 2637 2694
subst 2653 2655 2569 2690 2695
refl 2649
law 2697
subst 2652 2648 2569 2696 2698
spec 1920 1 1921
spec 1258 2638 2700
subst 2647 2649 2570 2699 2701
+ 178 2491
+ 355 2703
+ 229 2496
+ 429 2705
= 2706 1256
= 2705 1
+ 178 2490
+ 1 2709
+ 229 2495
+ 5 2711
= 2712 8
= 2711 1
+ 178 2489
+ 64 2715
+ 229 2494
+ 352 2717
= 2718 383
= 2717 1
+ 178 544
+ 788 2721
+ 229 548
+ 326 2723
= 2724 1879
= 2723 1
+ 5 1924
+ 17 1926
= 2728 25
refl 2727
law 2730
subst 2729 1924 1910 1932 2731
spec 2118 17 2119
subst 2726 2727 2636 2732 2733
refl 2722
law 2735
subst 2725 2721 2636 2734 2736
spec 2127 544 2128
subst 2720 2722 2637 2737 2738
refl 2716
law 2740
subst 2719 2715 2637 2739 2741
spec 2136 2489 2137
subst 2714 2716 2638 2742 2743
refl 2710
law 2745
subst 2713 2709 2638 2744 2746
spec 2099 1 2100
spec 618 2490 2748
subst 2708 2710 2639 2747 2749
refl 2704
law 2751
subst 2707 2703 2639 2750 2752
spec 1938 2491 1944
subst 2635 2704 2640 2753 2754
subst 2635 2640 2570 2702 2755
refl 2631
law 2757
subst 2634 2630 2570 2756 2758
spec 1953 2491 1958
subst 2566 2631 2571 2759 2760
subst 2566 2571 2508 2629 2761
refl 2562
law 2763
subst 2565 2561 2508 2762 2764
spec 1967 2491 1975
subst 2504 2562 2509 2765 2766
subst 2504 2509 1831 2560 2767
refl 2500
law 2769
subst 2503 2499 1831 2768 2770
+ 2493 1
+ 51 1965
= 2772 2773
spec 536 1839 537
spec 2774 2491 2775
subst 2498 2500 1832 2771 2776
* 1810 1
+ 5 2778
+ 2779 17
+ 2488 2780
+ 2493 1822
= 2782 2772
= 1822 1
+ 788 5
+ 64 2785
+ 1 2786
+ 2787 17
+ 326 17
+ 352 2789
+ 5 2790
+ 2791 96
= 2792 1
+ 2786 17
+ 1 2794
+ 2790 96
+ 5 2796
= 2797 8
= 2796 1
+ 2785 17
+ 64 2800
+ 2789 96
+ 352 2802
= 2803 383
+ 2789 1
= 2805 2186
spec 1996 5 1997
spec 2806 17 2807
refl 2801
law 2809
subst 2804 2800 2489 2808 2810
+ 2790 1
+ 352 2805
= 2812 2813
spec 511 2785 512
spec 2814 17 2815
subst 2799 2801 2490 2811 2816
refl 2795
law 2818
subst 2798 2794 2490 2817 2819
+ 2791 1
+ 5 2812
= 2821 2822
spec 22 2786 522
spec 2823 17 2824
subst 2793 2795 2491 2820 2825
= 1822 170
= 1821 1
+ 64 788
+ 1 2829
+ 5 2830
+ 352 326
+ 5 2832
+ 17 2833
= 2834 1
+ 5 2829
+ 1 2836
+ 17 2832
+ 5 2838
= 2839 8
= 2838 1
+ 5 788
+ 64 2842
+ 17 326
+ 352 2844
= 2845 383
spec 1436 788 1437
refl 2843
law 2848
subst 2846 2842 2785 2847 2849
spec 835 788 836
subst 2841 2843 2786 2850 2851
refl 2837
law 2853
subst 2840 2836 2786 2852 2854
spec 32 2829 1447
subst 2835 2837 2787 2855 2856
= 1821 25
= 1820 1
* 2030 1
* 2033 5
= 2861 1
* 1084 1
+ 55 2863
* 1090 5
+ 914 2865
= 2866 1
+ 1 2863
+ 5 2865
= 2869 8
= 2865 1
+ 59 787
+ 69 799
= 2873 1
+ 64 787
+ 352 799
= 2876 383
refl 2875
law 2878
subst 2877 787 788 2259 2879
+ 1 799
= 2873 2881
refl 2872
law 2883
subst 2882 59 64 854 2884
subst 2874 2875 2829 2880 2885
spec 2334 1 2335
subst 2871 2872 2829 2886 2887
refl 2868
law 2889
subst 2870 2863 2829 2888 2890
+ 1 2865
= 2866 2892
refl 2864
law 2894
subst 2893 55 1 927 2895
subst 2867 2868 2830 2891 2896
spec 2389 1 2390
subst 2862 2864 2830 2897 2898
= 1820 64
refl 2778
law 2901
subst 2900 1810 2030 2477 2902
subst 2859 2860 2830 2899 2903
refl 2779
law 2905
subst 2858 2778 2830 2904 2906
subst 2828 2831 2787 2857 2907
refl 2780
law 2909
subst 2827 2779 2787 2908 2910
subst 2784 2788 2491 2826 2911
refl 2781
law 2913
subst 2783 2780 2491 2912 2914
+ 1 1822
= 1823 2916
* 1810 178
+ 2918 96
s 2919
= 1819 1
+ 1839 51
+ 1849 51
= 2923 1
+ 51 357
+ 1825 2925
+ 1846 370
+ 51 1892
= 2927 2928
spec 2201 51 2202
spec 2929 357 2930
+ 1825 1526
+ 1848 51
+ 1846 2933
= 2934 1892
= 2933 1
+ 51 356
+ 96 2937
+ 158 370
= 2939 981
spec 1900 51 1901
spec 2940 356 2941
+ 1847 51
+ 158 2943
= 2944 202
= 2943 1
+ 355 978
+ 429 370
+ 51 1256
= 2948 2949
spec 1920 51 1921
spec 2950 178 2951
+ 429 2417
= 2953 1256
refl 1549
law 2955
subst 2954 999 978 2416 2956
spec 1938 51 1944
subst 2946 1549 2947 2957 2958
subst 2946 2947 2937 2952 2959
refl 1539
law 2961
subst 2945 1538 2937 2960 2962
spec 1953 51 1958
subst 2936 1539 2938 2963 2964
subst 2936 2938 2925 2942 2965
refl 2932
law 2967
subst 2935 1526 2925 2966 2968
spec 1967 51 1975
subst 2924 2932 2926 2969 2970
subst 2924 2926 2488 2931 2971
s 1839
= 1 2923
+ 1839 0
s 2975
+ 1849 0
s 2977
= 2978 136
add0 1839
law 2980
refl 2976
law 2982
subst 2979 2975 1839 2981 2983
addS 1839 0
law 2985
subst 2924 2976 2973 2984 2986
refl 2922
law 2988
subst 2974 2922 2973 2987 2989
= 1819 136
= 1818 1
+ 1825 356
+ 2993 96
+ 1846 1847
+ 2995 158
= 2996 1
+ 1825 1596
+ 1847 158
+ 1846 2999
= 3000 1892
= 2999 1
+ 96 178
+ 355 3003
+ 429 202
+ 158 1256
= 3005 3006
spec 1920 96 1921
spec 3007 178 3008
+ 229 158
+ 429 3010
= 3011 1256
spec 1930 96 1931
refl 1609
law 3014
subst 3012 1608 3003 3013 3015
spec 1938 96 1944
subst 3002 1609 3004 3016 3017
subst 3002 3004 357 3009 3018
refl 2998
law 3020
subst 3001 1596 357 3019 3021
+ 2995 1
+ 1846 1936
= 3023 3024
spec 1973 356 1974
spec 3025 96 3026
subst 2997 2998 1839 3022 3027
= 1818 541
= 1817 1
* 2030 178
* 2033 229
= 3032 1
+ 1825 355
+ 178 3034
+ 1846 429
+ 229 3036
= 3037 1
+ 1825 605
+ 1846 2085
= 3040 1892
refl 3039
law 3042
subst 3041 605 356 2088 3043
spec 2109 355 2110
subst 3038 3039 2993 3044 3045
* 1084 178
+ 915 3047
* 1090 229
+ 2355 3049
= 3050 1
+ 178 3047
+ 229 3049
= 3053 616
spec 2334 178 2335
refl 3052
law 3056
subst 3054 3047 3034 3055 3057
+ 1 3049
= 3050 3059
refl 3048
law 3061
subst 3060 915 178 2360 3062
subst 3051 3052 3035 3058 3063
spec 2389 178 2390
subst 3033 3048 3035 3064 3065
subst 3033 3035 2993 3046 3066
= 1817 1802
refl 2918
law 3069
subst 3068 1810 2030 2477 3070
subst 3030 3031 2993 3067 3071
refl 2919
law 3073
subst 3029 2918 2993 3072 3074
subst 2992 2994 1839 3028 3075
refl 2920
law 3077
subst 2991 2919 1839 3076 3078
subst 2921 2973 2922 2990 3079
subst 2921 2922 2488 2972 3080
+ 2920 2780
refl 3082
law 3083
subst 2917 2920 2488 3081 3084
subst 1824 2781 2492 2915 3085
subst 1824 2492 1832 2777 3086
subst 1824 1832 1834 2487 3087
subst 1809 1810 229 1816 3088
subst 1791 1774 158 1801 3089
mp 1786 1787 3090
intro 3091
mp 1783 166 3092
intro 3093
gen 3094
mp 1777 166 3095
intro 3096
dne 3097
mp 1773 166 3098
intro 3099
gen 3100
mp 1769 166 3101
intro 3102
dne 3103
mp 1753 1766 3104
intro 3105
imp 155 83
= 158 1
imp 3108 83
= 1774 5
imp 3110 83
all 3111
imp 3112 83
imp 3109 3113
imp 1731 3114
spec 153 96 166
spec 3115 17 3116
mp 206 3117 166
mp 3107 3118 166
mp 1747 3106 3119
mp 83 166 3120
intro 3121
mp 207 1743 3122
intro 3123
dne 3124
intro 3125
dne 3126
mp 155 201 3127
intro 3128
mp 165 166 3129
+ 182 17
= 3131 221
+ 220 1
= 3133 221
= 1 17
refl 5
law 3136
subst 3135 5 1 166 3137
refl 162
law 3139
subst 3134 1 5 3138 3140
subst 3132 17 96 190 3141
intro 3142
mp 88 166 166
intro 3144
intro 3145
mp 156 166 3146
intro 3147
dne 3148
mp 88 3143 3149
intro 3150
intro 167
intro 3152
mp 156 166 3153
intro 3154
dne 3155
mp 155 3151 3156
intro 3157
mp 164 3130 3158
intro 3159
intro 3160
intro 3161
gen 3162
gen 3163
gen 3164
gen 3165
gen 3166
intro 3167
= 215 17
imp 3169 83
all 3170
imp 3171 83
spec 141 1 166
mp 135 3173 166
spec 1745 1 166
+ 259 5
= 3176 1
= 1 1606
refl 476
law 3179
subst 3178 476 17 166 3180
subst 186 17 476 3181 192
= 3176 202
subst 3135 5 136 166 3137
+ 51 170
+ 96 136
+ 158 6
= 1 3187
= 3187 1
+ 158 532
= 3190 1
+ 51 445
= 3192 370
spec 2448 1 2449
refl 1042
law 3195
subst 3193 97 170 3194 3196
spec 2940 1 2941
subst 3191 1042 3185 3197 3198
= 3187 202
= 6 1
+ 1 51
spec 15 1 166
spec 14 51 3203
+ 5 51
= 1 3205
= 3205 1
+ 1 0
s 3208
+ 5 0
s 3210
= 3211 136
add0 1
law 3213
refl 3209
law 3215
subst 3212 3208 1 3214 3216
addS 1 0
law 3218
subst 3207 3209 136 3217 3219
refl 3202
law 3221
subst 3206 3202 136 3220 3222
subst 3201 3202 370 3204 3223
refl 3186
law 3225
subst 3200 136 370 3224 3226
subst 3189 1532 3185 3199 3227
subst 3188 3186 3185 3228 3226
+ 976 5
= 3230 1
spec 2454 1 2455
subst 3231 1042 3185 3197 3232
= 3176 13
refl 215
law 3235
subst 3234 214 1028 2475 3236
subst 3177 1041 3185 3233 3237
subst 3177 3185 3186 3229 3238
subst 3183 136 5 3184 3239
subst 3177 476 17 3182 3240
mp 3169 3175 3241
intro 3242
mp 1747 166 3243
intro 3244
gen 3245
mp 139 3174 3246
intro 3247
dne 3248
mp 3172 166 3249
intro 3250
= 96 97
= 1 5
refl 1
law 3254
subst 3253 1 0 166 3255
= 1 1056
refl 1054
law 3258
subst 3257 1054 17 1060 3259
subst 3252 0 1 3256 3260
subst 1709 25 5 166 3261
mp 37 166 3262
intro 3263
dne 3264
mp 3172 166 3265
intro 3266
mp 135 3251 3267
intro 3268
dne 3269
mp 3172 166 3270
intro 3271
gen 3272
mp 91 166 3273
intro 3274
dne 3275
intro 3276
intro 3277
gen 3278
gen 3279
mp 154 3168 3280
intro 3281
imp 129 83
= 8 111
imp 3284 83
all 3285
imp 3286 83
imp 3283 3287
all 3288
imp 149 3289
all 3290
imp 86 83
= 8 0
imp 3293 83
all 3294
imp 3295 83
imp 3292 3296
all 3297
ind 149
spec 86 1 166
mp 86 166 3300
intro 3301
dne 3302
intro 3303
gen 3304
mp 3298 3299 3305
= 25 214
imp 3307 83
all 3308
imp 3309 83
= 8 259
imp 3311 83
all 3312
imp 3313 83
= 8 96
imp 3315 83
all 3316
imp 3317 83
spec 118 1 166
spec 117 17 3319
imp 105 83
imp 1708 83
= 8 158
imp 3323 83
all 3324
imp 3325 83
imp 3322 3326
spec 3327 1 166
= 260 6
imp 3329 83
all 3330
imp 3331 83
imp 1708 3332
spec 118 17 166
spec 3333 1 3334
mp 105 3335 166
subst 1714 136 5 3184 3336
mp 3172 166 3337
intro 3338
mp 3321 3328 3339
mp 3318 3320 3340
subst 3314 136 5 3184 3341
mp 3310 166 3342
intro 3343
gen 3344
mp 139 3174 3345
intro 3346
dne 3347
mp 3287 166 3348
intro 3349
= 8 214
imp 3351 83
all 3352
imp 3353 83
spec 86 6 166
subst 3354 0 1 3256 3355
mp 3287 166 3356
intro 3357
mp 135 3350 3358
intro 3359
dne 3360
intro 3361
gen 3362
intro 3363
gen 3364
mp 3291 3306 3365
mp 150 3282 3366
intro 3367
= 136 0
imp 3369 83
= 6 136
imp 3371 83
all 3372
imp 3373 83
imp 3370 3374
imp 141 3375
all 3376
= 0 0
imp 3378 83
= 0 136
imp 3380 83
all 3381
imp 3382 83
imp 3379 3383
ind 141
refl 0
law 3386
mp 3378 166 3387
intro 3388
dne 3389
intro 3390
mp 3384 3385 3391
= 136 136
spec 3372 1 166
refl 136
law 3395
mp 3393 3394 3396
intro 3397
intro 3398
intro 3399
gen 3400
mp 3377 3392 3401
mp 142 3368 3402
intro 3403
= 112 17
imp 3405 83
all 3406
imp 3407 83
spec 124 5 166
= 215 5
imp 3410 83
all 3411
imp 3412 83
imp 92 3413
imp 3172 3414
= 260 17
imp 3416 83
all 3417
imp 3418 83
imp 92 1714
imp 3419 3420
all 3421
spec 109 6 166
spec 3422 1 3423
spec 3415 5 3424
mp 129 3425 166
spec 94 1 166
spec 93 5 3427
mp 3253 3428 3138
mp 147 3426 3429
mp 3408 3409 3430
intro 3431
intro 3432
gen 3433
gen 3434
mp 133 3404 3435
intro 3436
nz 1
law 3438
+ 5 136
= 3440 3210
+ 1 6
= 3442 3208
= 6 0
imp 3443 3444
+ 1 111
= 3446 13
= 111 5
imp 3447 3448
all 3449
spec 46 136 166
spec 3450 0 3451
spec 3445 5 3452
+ 17 6
= 3454 1
= 307 1
= 1 1054
add0 5
law 3458
refl 3210
law 3460
subst 3457 3210 5 3459 3461
subst 3456 5 3210 3462 166
+ 51 13
= 1 307
= 1027 1
= 1031 370
spec 1436 1 1437
refl 534
law 3469
subst 3467 8 13 3468 3470
+ 1026 1
+ 51 25
= 3472 3473
spec 536 5 537
spec 3474 1 3475
subst 3466 534 3464 3471 3476
= 307 13
= 111 1
spec 1436 51 1437
= 1 1049
= 1049 1
= 1055 136
refl 3211
law 3484
subst 3483 3210 5 3459 3485
addS 5 0
law 3487
subst 3482 3211 6 3486 3488
refl 3205
law 3490
subst 3481 3205 6 3489 3491
subst 3479 3205 532 3480 3492
refl 7
law 3494
subst 3478 6 532 3493 3495
subst 3456 533 3464 3477 3496
subst 3465 7 3464 3497 3495
+ 5 370
+ 17 532
= 3500 1
+ 17 370
= 3502 3473
spec 711 51 712
spec 3503 1 3504
subst 3501 534 3464 3471 3505
= 3454 25
refl 3440
law 3508
subst 3507 136 370 3224 3509
subst 3455 3499 3464 3506 3510
subst 3455 3464 7 3498 3511
subst 3455 7 3210 3463 3512
mp 3441 3453 3513
mp 3369 3439 3514
mp 83 166 3515
intro 3516
gen 3517
mp 122 166 3518
intro 3519
dne 3520
intro 3521
gen 3522
mp 125 3437 3523
intro 3524
= 215 111
imp 3526 83
all 3527
imp 3528 83
spec 3527 1 166
= 1810 136
= 1 476
refl 25
law 3533
subst 3532 25 5 166 3534
subst 3135 5 25 3535 3137
= 1810 1
+ 51 42
s 25
s 476
= 1 3540
= 3540 1
+ 42 51
+ 1084 51
= 3544 1
+ 1 1026
= 3499 534
spec 34 1 166
spec 33 51 3548
spec 3547 17 3549
+ 1 1049
+ 5 1051
= 3552 8
refl 3551
law 3554
subst 3553 1049 1026 1050 3555
+ 1084 1
= 3557 709
spec 22 17 522
spec 3558 51 3559
subst 3545 3551 3546 3556 3560
subst 3545 3546 3538 3550 3561
s 42
= 1 3544
+ 42 0
s 3565
+ 1084 0
s 3567
= 3568 136
add0 42
law 3570
refl 3566
law 3572
subst 3569 3565 42 3571 3573
addS 42 0
law 3575
subst 3545 3566 3563 3574 3576
refl 3543
law 3578
subst 3564 3543 3563 3577 3579
= 3540 136
spec 1035 1 1036
refl 3539
law 3583
subst 3581 25 42 3582 3584
subst 3542 3563 3543 3580 3585
subst 3542 3543 3538 3562 3586
subst 3541 3539 3538 3587 3584
= 2442 1
= 2445 370
refl 3473
law 3591
subst 3590 25 42 3582 3592
spec 1043 1 1044
subst 3589 3473 3538 3593 3594
= 1810 13
refl 112
law 3597
subst 3596 111 1026 1070 3598
subst 3537 3472 3538 3595 3599
subst 3537 3538 3539 3588 3600
subst 3531 25 5 3536 3601
mp 113 3530 3602
intro 3603
mp 3529 166 3604
intro 3605
gen 3606
mp 91 166 3607
intro 3608
dne 3609
intro 3610
gen 3611
gen 3612
mp 119 3525 3613
intro 3614
= 202 17
imp 3616 83
all 3617
imp 3618 83
= 418 96
imp 3620 83
all 3621
imp 3622 83
= 447 17
spec 3621 8 166
+ 178 18
= 3626 1
= 1 445
refl 97
law 3629
subst 3628 97 17 166 3630
subst 186 17 97 3631 192
= 3626 13
= 1 1924
refl 445
law 3635
subst 3634 445 96 166 3636
subst 187 96 445 3637 189
+ 5 158
+ 1 3639
+ 1924 5
= 1 3641
= 3641 1
+ 3639 1
+ 1910 5
= 3645 1
+ 5 541
spec 32 158 1447
+ 17 982
= 3649 25
refl 765
law 3651
subst 3650 202 541 985 3652
+ 1910 1
= 3654 637
spec 480 158 481
spec 3655 1 3656
subst 3646 765 3647 3653 3657
subst 3646 3647 3640 3648 3658
= 3641 13
spec 420 5 421
refl 446
law 3662
subst 3660 445 3639 3661 3663
subst 3643 3644 3640 3659 3664
subst 3642 446 3640 3665 3663
+ 158 13
= 2721 1
+ 1 445
= 2727 8
refl 3669
law 3671
subst 3670 445 3639 3661 3672
spec 1336 5 1337
subst 3668 3669 3640 3673 3674
= 3626 418
refl 447
law 3677
subst 3676 8 13 3468 3678
subst 3627 3667 3640 3675 3679
subst 3627 3640 446 3666 3680
subst 3633 445 96 3638 3681
subst 3627 97 17 3632 3682
mp 3624 3625 3683
intro 3684
mp 3623 166 3685
intro 3686
gen 3687
mp 100 166 3688
intro 3689
dne 3690
mp 3619 166 3691
intro 3692
gen 3693
mp 100 166 3694
intro 3695
dne 3696
intro 3697
intro 3698
gen 3699
gen 3700
gen 3701
mp 110 3615 3702
intro 3703
= 3210 1
spec 90 0 166
= 1054 1
subst 3707 5 1 166 3459
mp 3705 3706 3708
intro 3709
intro 3710
gen 3711
gen 3712
mp 95 3704 3713
intro 3714
spec 84 1 166
spec 3 1 166
mp 3 3716 3717
intro 3718
gen 3719
mp 87 3715 3720
intro 3721
* 1032 5
= 3723 1
* 1 18
* 5 1032
= 3726 1
+ 325 64
+ 353 352
= 3729 1
+ 70 64
+ 783 352
+ 783 1
= 3732 3733
spec 66 1 166
spec 65 5 3735
refl 3731
law 3737
subst 3734 64 59 3736 3738
+ 1 352
= 3729 3740
spec 65 17 3735
refl 3728
law 3743
subst 3741 325 70 3742 3744
subst 3730 3731 77 3739 3745
* 5 97
+ 353 59
= 3747 3748
spec 74 1 166
spec 73 17 3750
spec 3749 5 3751
subst 3727 3728 77 3746 3752
* 1032 1
* 1 1032
= 3754 3755
spec 66 18 166
spec 3756 1 3757
subst 3724 3725 77 3753 3758
gen 3759
gen 3760
gen 3761
mp 81 3722 3762
intro 3763
* 17 3440
* 17 136
+ 69 3766
= 3765 3767
imp 72 3768
all 3769
* 5 3208
* 5 0
+ 59 3772
= 3771 3773
ind 72
* 17 3210
= 3776 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3780 3781
* 17 0
= 1 3783
mul0 5
law 3785
refl 3772
law 3787
subst 3784 3772 0 3786 3788
refl 3779
law 3790
subst 3782 0 3772 3789 3791
= 1 3780
add0 59
law 3794
subst 3793 3779 59 3795 3791
subst 3778 3779 3773 3792 3796
= 3776 70
refl 3771
law 3799
subst 3798 3208 1 3214 3800
subst 3777 59 3773 3797 3801
mp 3774 3775 3802
* 96 3454
= 3804 1
* 17 9
s 18
* 96 3807
= 3808 1
+ 68 17
* 96 18
+ 3811 96
= 3812 1
+ 71 17
* 96 17
+ 3815 783
+ 3816 96
= 3817 1
+ 70 17
+ 69 3819
+ 783 96
+ 3815 3821
+ 3815 1
= 3822 3823
* 96 6
= 1 3825
mulS 17 1
law 3827
refl 3766
law 3829
subst 3826 3766 3819 3828 3830
refl 3820
law 3832
subst 3824 3819 3766 3831 3833
+ 3816 1
+ 3815 3733
= 3835 3836
+ 160 1
+ 159 8
= 3838 3839
all 3840
spec 23 69 166
spec 3841 70 3842
spec 3837 17 3843
subst 3818 3820 3767 3834 3844
= 3812 170
refl 3810
law 3847
subst 3846 68 71 166 3848
subst 3813 3814 3767 3845 3849
mulS 17 8
law 3851
subst 3809 3810 3767 3850 3852
= 3804 787
addS 5 1
law 3855
refl 3765
law 3857
subst 3854 3440 9 3856 3858
subst 3805 3806 3767 3853 3859
intro 3860
gen 3861
mp 3770 3803 3862
gen 3863
gen 3864
mp 75 3764 3865
intro 3866
* 5 136
* 136 5
= 3868 3869
imp 65 3870
all 3871
* 1 0
= 3873 48
ind 65
= 3772 1
* 0 5
= 1 3877
spec 49 1 166
refl 48
law 3880
subst 3878 48 0 3879 3881
mul0 1
law 3883
subst 3876 0 48 3882 3884
mp 3874 3875 3885
* 17 6
= 3887 1
+ 59 5
+ 69 17
= 3890 1
+ 64 5
* 6 17
= 1 3893
spec 62 1 166
spec 61 5 3895
refl 3869
law 3897
subst 3894 3869 3892 3896 3898
= 3890 42
refl 3889
law 3901
subst 3900 59 64 166 3902
subst 3891 3892 3869 3899 3903
mulS 5 1
law 3905
subst 3888 3889 3869 3904 3906
intro 3907
gen 3908
mp 3872 3886 3909
gen 3910
mp 67 3867 3911
intro 3912
* 6 136
+ 3868 136
= 3914 3915
imp 61 3916
all 3917
* 136 0
+ 3873 0
= 3919 3920
ind 61
* 6 0
= 3923 1
= 0 1
+ 3772 0
= 1 3926
add0 3873
law 3928
refl 3920
law 3930
subst 3927 3920 3873 3929 3931
= 1 3772
refl 3873
law 3934
subst 3933 3873 0 3884 3935
subst 3925 3873 3920 3932 3936
mul0 136
law 3938
subst 3924 0 3920 3937 3939
mp 3921 3922 3940
* 111 6
= 3942 1
+ 58 6
* 111 5
+ 3945 111
= 3946 1
+ 60 6
+ 69 5
+ 3949 111
= 3950 1
+ 60 5
s 3952
+ 3949 17
s 3954
= 3955 1
+ 3889 1
s 3957
+ 3890 5
s 3959
= 3960 1
+ 3889 136
+ 3890 6
= 3963 3442
= 1 3887
refl 3868
law 3966
subst 3965 3868 3889 3906 3967
refl 3962
law 3969
subst 3964 3889 3868 3968 3970
= 1 3963
addS 3889 1
law 3973
subst 3972 3962 3958 3974 3970
subst 3961 3962 3915 3971 3975
= 3955 136
+ 3949 1
+ 3781 5
= 3978 3979
+ 3815 5
+ 3981 1
+ 3823 5
= 3982 3983
all 3984
spec 29 59 166
spec 3985 1 3986
spec 3980 5 3987
refl 3953
law 3989
subst 3977 3952 3957 3988 3990
subst 3956 3958 3915 3976 3991
addS 60 5
law 3993
subst 3951 3953 3915 3992 3994
= 3946 3446
refl 3944
law 3997
subst 3996 58 60 166 3998
subst 3947 3948 3915 3995 3999
mulS 6 1
law 4001
subst 3943 3944 3915 4000 4002
intro 4003
gen 4004
mp 3918 3941 4005
gen 4006
mp 63 3913 4007
intro 4008
* 51 136
= 4010 136
imp 56 4011
all 4012
* 51 0
= 4014 0
ind 56
mul0 51
law 4017
mp 4015 4016 4018
* 51 6
= 4020 1
+ 55 51
+ 914 51
= 4023 1
+ 55 0
s 4025
+ 914 0
s 4027
= 4028 1
s 55
s 914
= 4031 136
refl 4030
law 4033
subst 4032 55 1 166 4034
= 4028 136
add0 55
law 4037
refl 4026
law 4039
subst 4036 4025 55 4038 4040
subst 4029 4030 136 4035 4041
addS 55 0
law 4043
subst 4024 4026 136 4042 4044
mulS 51 1
law 4046
subst 4021 4022 136 4045 4047
intro 4048
gen 4049
mp 4013 4019 4050
mp 57 4009 4051
intro 4052
= 838 1
+ 3873 1
+ 3772 5
= 4056 1
= 4056 13
refl 4055
law 4059
subst 4058 3873 0 3884 4060
subst 4057 2 1 3717 4061
mulS 1 0
law 4063
subst 4054 4055 1 4062 4064
gen 4065
mp 54 4053 4066
intro 4067
* 0 136
= 4069 0
imp 49 4070
all 4071
* 0 0
= 4073 0
ind 49
mul0 0
law 4076
mp 4074 4075 4077
* 0 6
= 4079 1
+ 48 0
+ 3877 0
= 4082 1
add0 48
law 4084
subst 4083 48 0 166 4085
mulS 0 1
law 4087
subst 4080 4081 0 4086 4088
intro 4089
gen 4090
mp 4072 4078 4091
mp 50 4068 4092
intro 4093
= 97 25
imp 4095 155
= 202 8
= 158 5
imp 4097 4098
all 4099
spec 40 17 166
spec 4100 5 4101
spec 4096 1 4102
= 476 1
= 1084 1
spec 14 5 3203
subst 4105 13 8 4106 166
subst 4104 42 8 4107 3582
mp 36 4103 4108
intro 4109
gen 4110
gen 4111
gen 4112
mp 47 4094 4113
intro 4114
+ 17 136
= 4116 3440
imp 4117 37
imp 38 4118
all 4119
= 3210 3208
imp 4121 88
ind 38
= 17 1
subst 3707 3208 1 3214 166
subst 4124 3210 1 4125 3462
intro 4126
mp 4122 4123 4127
= 3539 9
inj 25 8
law 4130
+ 96 6
= 4132 1
subst 4133 3440 9 3856 166
= 1 4132
addS 17 1
law 4136
refl 4116
law 4138
subst 4135 4116 3539 4137 4139
subst 3542 4116 9 4134 4140
mp 4129 4131 4141
mp 36 166 4142
intro 4143
intro 4144
gen 4145
mp 4120 4128 4146
gen 4147
gen 4148
mp 41 4115 4149
intro 4150
+ 96 18
= 4152 1
+ 1032 5
= 4154 1
+ 544 1
+ 548 1
= 4157 1195
spec 480 17 481
spec 4158 1 4159
= 4154 13
refl 19
law 4162
subst 4161 18 544 1037 4163
subst 4155 4156 31 4160 4164
= 1 4154
+ 1032 1
= 4167 1194
spec 449 5 450
spec 4168 1 4169
subst 4166 19 20 4170 4163
subst 4153 19 31 4165 4171
gen 4172
gen 4173
gen 4174
mp 35 4151 4175
intro 4176
+ 17 13
+ 476 17
= 1 4179
spec 449 1 450
spec 479 5 4181
refl 26
law 4183
subst 4180 26 4178 4182 4184
= 4152 97
refl 20
law 4187
subst 4186 8 13 3468 4188
subst 4153 4178 26 4185 4189
subst 4155 20 26 4190 4170
gen 4191
gen 4192
gen 4193
mp 30 4177 4194
intro 4195
+ 18 136
+ 17 3440
= 4197 4198
imp 21 4199
all 4200
+ 8 0
+ 5 3208
= 4202 4203
ind 21
+ 18 0
= 4206 1
= 18 25
= 1 3210
refl 3208
law 4210
subst 4209 3208 1 3214 4211
refl 8
law 4213
subst 4208 1 3208 4212 4214
add0 8
law 4216
subst 4207 8 4203 4215 4217
mp 4204 4205 4218
+ 1032 6
= 4220 1
s 19
s 4154
= 4223 1
s 20
s 4152
= 4226 1
+ 17 9
+ 96 3807
= 4229 97
= 1 3454
subst 4231 3440 9 3856 3509
refl 4228
law 4233
subst 4230 9 3440 4232 4234
= 1 4229
addS 17 8
law 4237
subst 4236 4228 4225 4238 4234
subst 4227 4228 4198 4235 4239
= 4223 136
refl 4222
law 4242
subst 4241 19 20 166 4243
subst 4224 4225 4198 4240 4244
addS 18 1
law 4246
subst 4221 4222 4198 4245 4247
intro 4248
gen 4249
mp 4201 4219 4250
gen 4251
gen 4252
mp 24 4196 4253
intro 4254
+ 136 5
= 3440 4256
imp 14 4257
all 4258
= 3208 2
ind 14
+ 0 5
= 1 4262
refl 2
law 4264
subst 4263 2 1 3717 4265
subst 3705 1 2 4266 3214
mp 4260 4261 4267
= 3807 1
s 13
+ 6 17
= 1 4271
spec 11 1 166
spec 10 5 4273
refl 4256
law 4275
subst 4272 4256 4270 4274 4276
= 3807 136
refl 9
law 4279
subst 4278 8 13 166 4280
subst 4269 4270 4256 4277 4281
subst 3455 9 4256 4282 3856
intro 4283
gen 4284
mp 4259 4268 4285
gen 4286
mp 16 4255 4287
intro 4288
+ 6 136
s 3440
= 4290 4291
imp 10 4292
all 4293
+ 136 0
= 4295 3209
ind 10
+ 6 0
= 4298 1
subst 3371 1 3208 4212 3396
add0 136
law 4301
subst 4299 136 3209 4300 4302
mp 4296 4297 4303
+ 111 6
= 4305 1
s 7
s 307
= 4308 1
s 9
s 3807
= 4311 136
refl 4310
law 4313
subst 4312 9 3440 4232 4314
= 4308 136
refl 4307
law 4317
subst 4316 7 9 166 4318
subst 4309 4310 4291 4315 4319
addS 6 1
law 4321
subst 4306 4307 4291 4320 4322
intro 4323
gen 4324
mp 4294 4304 4325
gen 4326
mp 12 4289 4327
intro 4328
+ 0 136
= 4330 136
imp 3 4331
all 4332
+ 0 0
= 4334 0
ind 3
add0 0
law 4337
mp 4335 4336 4338
+ 0 6
= 4340 1
s 2
s 4262
= 4343 136
refl 4342
law 4345
subst 4344 2 1 166 4346
addS 0 1
law 4348
subst 4341 4342 136 4347 4349
intro 4350
gen 4351
mp 4333 4339 4352
mp 4 4329 4353"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → ((((((n0 * n1) + n3) = ((n0 * n2) + n4)) → (((n1 = n2) → ((n3 = n4) → False)) → False)) → (((((n1 = n2) → ((n3 = n4) → False)) → False) → (((n0 * n1) + n3) = ((n0 * n2) + n4))) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) → (((((n0 * n1) + n3) = ((n0 * n2) + n4)) → ((n1 = n2) ∧ (n3 = n4))) ∧ (((n1 = n2) ∧ (n3 = n4)) → (((n0 * n1) + n3) = ((n0 * n2) + n4))))))))))) :=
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
