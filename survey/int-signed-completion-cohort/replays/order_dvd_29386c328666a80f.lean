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
  peanis_table% "z
v n7
+ 0 1
s 2
v n0
+ 3 4
v n8
+ 0 6
= 5 7
bot
imp 8 9
all 10
imp 11 9
v n3
v n4
+ 13 14
v n6
v n1
* 16 17
* 1 4
+ 18 19
+ 15 20
v n2
v n5
+ 22 23
* 1 17
* 16 4
+ 25 26
+ 24 27
= 21 28
+ 6 16
+ 30 13
+ 31 4
+ 1 23
+ 33 14
= 32 34
imp 35 9
all 36
imp 37 9
+ 16 13
s 39
+ 40 4
+ 23 14
= 41 42
imp 43 9
all 44
imp 45 9
imp 38 46
imp 46 38
imp 48 9
imp 47 49
imp 50 9
imp 29 51
imp 12 52
all 53
all 54
all 55
all 56
all 57
all 58
all 59
all 60"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
* 121 17
+ 127 1
* 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
+ 106 5
+ 140 1
= 141 18
imp 142 83
all 143
imp 144 83
imp 145 111
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 83
all 153
imp 154 83
imp 102 155
all 156
all 157
= 7 5
imp 159 83
all 160
imp 161 83
imp 162 83
all 163
= 151 5
imp 165 83
all 166
imp 167 83
imp 98 83
imp 168 169
all 170
all 171
= 1 0
imp 173 83
s 1
= 5 175
imp 176 83
all 177
imp 178 83
imp 174 179
all 180
imp 102 83
= 8 17
imp 183 83
all 184
imp 185 83
imp 182 186
all 187
all 188
imp 169 168
imp 102 190
all 191
all 192
imp 186 98
imp 102 194
all 195
all 196
= 8 0
imp 198 173
all 199
all 200
* 17 175
* 5 175
= 202 203
imp 204 37
imp 111 205
all 206
all 207
all 208
all 205
all 210
all 211
* 106 6
+ 213 1
* 17 6
= 214 215
imp 216 83
all 217
imp 218 83
imp 219 111
all 220
all 221
all 222
= 106 17
imp 224 83
* 5 106
* 1 17
+ 226 227
* 1 106
* 5 17
+ 229 230
= 228 231
imp 232 98
imp 225 233
all 234
all 235
all 236
all 237
s 106
+ 239 1
= 240 121
imp 241 83
all 242
imp 243 83
* 17 121
+ 245 226
+ 246 1
* 5 121
* 17 106
+ 248 249
= 247 250
imp 251 83
all 252
imp 253 83
imp 102 254
imp 244 255
all 256
all 257
all 258
all 259
imp 254 102
imp 244 261
all 262
all 263
all 264
all 265
s 246
+ 267 1
= 268 250
imp 269 83
all 270
imp 271 83
imp 168 272
imp 244 273
all 274
all 275
all 276
all 277
imp 272 168
imp 244 279
all 280
all 281
all 282
all 283
v n6
+ 285 106
s 286
+ 287 1
v n5
+ 289 121
= 288 290
imp 291 83
all 292
imp 293 83
v n8
+ 295 285
+ 296 106
+ 297 1
v n7
+ 299 289
+ 300 121
= 298 301
imp 302 83
all 303
imp 304 83
imp 294 305
imp 305 294
hyp
+ 51 5
+ 309 1
+ 0 17
= 310 311
imp 312 83
all 313
imp 314 83
+ 0 5
s 316
+ 317 1
= 318 311
imp 319 83
all 320
imp 321 83
* 316 295
* 311 299
+ 323 324
s 325
+ 326 1
* 311 295
* 316 299
+ 328 329
= 327 330
imp 331 83
all 332
imp 333 83
+ 299 121
s 335
+ 336 1
+ 285 289
= 337 338
imp 339 83
all 340
imp 341 83
spec 340 1 308
+ 121 289
* 299 17
* 295 5
+ 345 346
+ 344 347
* 348 0
+ 106 285
* 295 17
* 299 5
+ 351 352
+ 350 353
* 354 51
+ 349 355
* 327 51
* 330 0
+ 357 358
+ 356 359
* 354 0
* 348 51
+ 361 362
* 330 51
* 327 0
+ 364 365
+ 363 366
= 360 367
+ 288 367
+ 290 367
= 369 370
+ 336 5
+ 372 1
+ 338 1
= 373 374
= 372 338
imp 375 376
+ 295 289
s 378
+ 379 17
+ 380 1
= 381 8
= 380 5
imp 382 383
all 384
spec 40 288 308
spec 385 290 386
spec 377 367 387
mp 371 388 308
intro 389
+ 121 299
v n9
* 392 106
+ 393 351
+ 391 394
* 395 0
+ 289 285
* 295 106
* 392 17
+ 398 399
+ 397 400
* 401 51
+ 396 402
+ 0 106
* 404 392
+ 405 328
* 406 51
* 311 392
* 404 295
+ 408 409
s 410
+ 411 5
* 412 0
+ 407 413
+ 403 414
+ 372 415
= 416 1
+ 290 360
+ 338 415
= 374 419
* 401 0
* 395 51
+ 421 422
* 412 51
* 406 0
+ 424 425
+ 423 426
= 1 427
refl 360
law 429
subst 428 360 367 308 430
refl 370
law 432
subst 420 367 360 431 433
* 5 299
* 5 295
* 17 299
* 17 295
+ 121 397
+ 106 439
+ 438 440
+ 437 441
+ 436 442
+ 435 443
+ 1 444
+ 51 445
+ 338 427
= 1 447
= 447 1
+ 438 350
+ 437 450
+ 436 451
+ 435 452
+ 1 453
+ 51 454
+ 344 455
* 17 392
* 106 295
* 106 392
+ 459 391
+ 458 460
+ 457 461
+ 438 462
+ 5 463
+ 51 464
+ 397 465
= 466 1
+ 106 397
+ 438 468
+ 437 469
+ 436 470
+ 435 471
+ 1 472
+ 51 473
+ 121 474
+ 285 299
+ 121 476
+ 459 477
+ 458 478
+ 457 479
+ 438 480
+ 5 481
+ 51 482
+ 289 483
= 484 1
+ 121 473
+ 51 486
+ 289 482
+ 51 488
+ 51 1
= 489 490
= 488 1
+ 121 472
+ 1 493
+ 289 481
+ 5 495
= 496 8
= 495 1
+ 121 471
+ 435 499
+ 289 480
+ 438 501
+ 438 1
= 502 503
= 501 1
+ 121 470
+ 436 506
+ 289 479
+ 457 508
+ 457 1
= 509 510
= 508 1
+ 121 469
+ 437 513
+ 289 478
+ 458 515
+ 458 1
= 516 517
= 515 1
+ 121 468
+ 438 520
+ 289 477
+ 459 522
+ 459 1
= 523 524
+ 289 122
+ 289 1
+ 121 527
= 526 528
+ 285 8
+ 285 1
+ 5 531
= 530 532
all 533
spec 34 121 308
spec 534 106 535
spec 529 397 536
refl 521
law 538
subst 525 520 440 537 539
+ 289 524
+ 459 527
= 541 542
spec 534 438 535
spec 543 468 544
subst 519 521 441 540 545
refl 514
law 547
subst 518 513 441 546 548
+ 289 517
+ 458 527
= 550 551
spec 534 437 535
spec 552 469 553
subst 512 514 442 549 554
refl 507
law 556
subst 511 506 442 555 557
+ 289 510
+ 457 527
= 559 560
spec 534 436 535
spec 561 470 562
subst 505 507 443 558 563
refl 500
law 565
subst 504 499 443 564 566
+ 289 503
+ 438 527
= 568 569
spec 534 435 535
spec 570 471 571
subst 498 500 444 567 572
refl 494
law 574
subst 497 493 444 573 575
+ 289 8
+ 5 527
= 577 578
spec 534 1 535
spec 579 472 580
subst 492 494 445 576 581
refl 487
law 583
subst 491 486 445 582 584
+ 289 490
+ 51 527
= 586 587
spec 534 51 535
spec 588 473 589
subst 485 487 446 585 590
+ 289 455
+ 121 592
+ 285 465
+ 289 594
= 595 527
= 594 1
+ 289 454
+ 51 598
+ 285 464
+ 51 600
= 601 490
= 600 1
+ 289 453
+ 1 604
+ 285 463
+ 5 606
= 607 8
= 606 1
+ 289 452
+ 435 610
+ 285 462
+ 438 612
= 613 503
= 612 1
+ 289 451
+ 436 616
+ 285 461
+ 457 618
= 619 510
= 618 1
+ 289 450
+ 437 622
+ 285 460
+ 458 624
= 625 517
= 624 1
+ 289 350
+ 438 628
+ 285 391
+ 459 630
= 631 524
+ 285 122
+ 121 531
= 633 634
+ 299 8
+ 299 1
+ 5 637
= 636 638
all 639
spec 34 289 308
spec 640 106 641
spec 635 285 642
refl 629
law 644
subst 632 628 468 643 645
+ 285 524
+ 459 531
= 647 648
spec 640 438 641
spec 649 350 650
subst 627 629 469 646 651
refl 623
law 653
subst 626 622 469 652 654
+ 285 517
+ 458 531
= 656 657
spec 640 437 641
spec 658 450 659
subst 621 623 470 655 660
refl 617
law 662
subst 620 616 470 661 663
+ 285 510
+ 457 531
= 665 666
spec 640 436 641
spec 667 451 668
subst 615 617 471 664 669
refl 611
law 671
subst 614 610 471 670 672
+ 285 503
+ 438 531
= 674 675
spec 640 435 641
spec 676 452 677
subst 609 611 472 673 678
refl 605
law 680
subst 608 604 472 679 681
spec 640 1 641
spec 533 453 683
subst 603 605 473 682 684
refl 599
law 686
subst 602 598 473 685 687
+ 285 490
+ 51 531
= 689 690
spec 640 51 641
spec 691 454 692
subst 597 599 474 688 693
refl 593
law 695
subst 596 592 474 694 696
+ 397 1
+ 289 531
= 698 699
+ 285 5
+ 701 1
= 702 530
all 703
spec 23 121 308
spec 704 289 705
spec 700 455 706
subst 467 593 475 697 707
subst 467 475 446 591 708
+ 344 360
+ 397 427
= 711 698
= 427 1
+ 435 450
+ 436 437
+ 1 715
+ 51 716
+ 714 717
+ 438 460
+ 457 458
+ 5 720
+ 51 721
+ 719 722
= 723 1
+ 1 452
+ 51 725
+ 435 726
+ 5 462
+ 51 728
+ 438 729
= 730 1
+ 435 725
+ 51 732
+ 438 728
+ 51 734
= 735 490
+ 438 8
+ 5 503
= 737 738
+ 459 8
+ 5 524
= 740 741
all 742
spec 34 435 308
spec 743 1 744
spec 739 452 745
refl 733
law 747
subst 736 732 454 746 748
+ 438 490
+ 51 503
= 750 751
spec 743 51 744
spec 752 725 753
subst 731 733 455 749 754
+ 450 717
+ 435 756
+ 460 722
+ 438 758
= 759 503
= 758 1
+ 437 350
+ 436 762
+ 1 763
+ 51 764
+ 438 765
+ 458 391
+ 457 767
+ 5 768
+ 51 769
+ 459 770
= 771 1
+ 438 764
+ 51 773
+ 459 769
+ 51 775
= 776 490
= 775 1
+ 438 763
+ 1 779
+ 459 768
+ 5 781
= 782 8
= 781 1
+ 438 762
+ 436 785
+ 459 767
+ 457 787
= 788 510
+ 459 517
+ 458 524
= 790 791
v n10
* 121 793
+ 794 8
+ 794 1
+ 5 796
= 795 797
all 798
spec 34 438 308
spec 799 437 800
spec 792 350 801
refl 786
law 803
subst 789 785 451 802 804
+ 459 510
+ 457 524
= 806 807
spec 799 436 800
spec 808 762 809
subst 784 786 452 805 810
refl 780
law 812
subst 783 779 452 811 813
spec 799 1 800
spec 742 763 815
subst 778 780 725 814 816
refl 774
law 818
subst 777 773 725 817 819
+ 459 490
+ 51 524
= 821 822
spec 799 51 800
spec 823 764 824
subst 772 774 726 820 825
+ 350 717
+ 438 827
+ 391 722
+ 459 829
= 830 524
= 829 1
+ 437 285
+ 436 833
+ 1 834
+ 51 835
+ 106 836
+ 458 299
+ 457 838
+ 5 839
+ 51 840
+ 121 841
= 842 1
+ 106 835
+ 51 844
+ 121 840
+ 51 846
= 847 490
= 846 1
+ 106 834
+ 1 850
+ 121 839
+ 5 852
= 853 8
= 852 1
+ 106 833
+ 436 856
+ 121 838
+ 457 858
= 859 510
+ 121 517
+ 458 122
= 861 862
all 579
spec 34 106 308
spec 864 437 865
spec 863 285 866
refl 857
law 868
subst 860 856 762 867 869
+ 121 510
+ 457 122
= 871 872
spec 864 436 865
spec 873 833 874
subst 855 857 763 870 875
refl 851
law 877
subst 854 850 763 876 878
+ 121 8
+ 5 122
= 880 881
spec 864 1 865
spec 882 834 883
subst 849 851 764 879 884
refl 845
law 886
subst 848 844 764 885 887
+ 121 490
+ 51 122
= 889 890
spec 864 51 865
spec 891 835 892
subst 843 845 765 888 893
+ 285 717
+ 106 895
+ 299 722
+ 121 897
= 898 122
= 897 1
+ 285 716
+ 51 901
+ 299 721
+ 51 903
= 904 490
= 903 1
+ 285 715
+ 1 907
+ 299 720
+ 5 909
= 910 8
= 909 1
+ 285 437
+ 436 913
+ 299 458
+ 457 915
= 916 510
+ 1 299
= 637 918
spec 15 285 308
spec 919 437 920
refl 914
law 922
subst 917 913 833 921 923
+ 299 510
+ 457 637
= 925 926
+ 295 8
+ 295 1
+ 5 929
= 928 930
all 931
spec 34 285 308
spec 932 436 933
spec 927 437 934
subst 912 914 834 924 935
refl 908
law 937
subst 911 907 834 936 938
spec 932 1 933
spec 639 715 940
subst 906 908 835 939 941
refl 902
law 943
subst 905 901 835 942 944
+ 299 490
+ 51 637
= 946 947
spec 932 51 933
spec 948 716 949
subst 900 902 836 945 950
refl 896
law 952
subst 899 895 836 951 953
+ 391 1
+ 121 637
= 955 956
+ 289 5
+ 958 1
= 959 577
all 960
spec 23 106 308
spec 961 285 962
spec 957 717 963
subst 832 896 837 954 964
subst 832 837 765 894 965
refl 828
law 967
subst 831 827 765 966 968
+ 460 1
+ 459 955
= 970 971
+ 794 5
+ 973 1
= 974 795
all 975
spec 23 438 308
spec 976 350 977
spec 972 717 978
subst 761 828 766 969 979
subst 761 766 726 826 980
refl 757
law 982
subst 760 756 726 981 983
+ 719 1
+ 438 970
= 985 986
+ 459 5
+ 988 1
= 989 740
all 990
spec 23 435 308
spec 991 450 992
spec 987 717 993
subst 724 757 727 984 994
subst 724 727 455 755 995
+ 714 359
+ 719 426
= 998 985
= 426 1
+ 717 0
add0 717
law 1002
+ 717 358
+ 722 425
+ 722 1
= 1005 1006
= 425 1
+ 435 438
* 1009 0
mul0 1009
law 1011
* 1 0
= 425 1013
= 406 1
+ 438 435
+ 1 459
= 524 1017
spec 15 438 308
spec 1018 435 1019
+ 438 329
+ 459 328
= 1022 524
* 1 295
= 328 1024
spec 3 5 308
refl 329
law 1027
subst 1025 316 5 1026 1028
refl 1021
law 1030
subst 1023 329 435 1029 1031
+ 1 328
= 406 1033
* 1 392
= 405 1035
spec 3 17 308
refl 328
law 1038
subst 1036 311 17 1037 1039
refl 330
law 1041
subst 1034 328 438 1040 1042
subst 1015 1021 1016 1032 1043
subst 1015 1016 1009 1020 1044
refl 358
law 1046
subst 1014 330 1009 1045 1047
subst 1008 1010 0 1012 1048
refl 1004
law 1050
subst 1007 358 0 1049 1051
+ 1 425
= 426 1053
= 424 1
* 717 51
* 722 51
= 1057 1
* 51 51
* 716 51
+ 1059 1060
* 721 51
+ 1059 1062
= 1063 1
+ 51 1060
+ 51 1062
= 1066 490
= 1062 1
* 715 51
+ 52 1069
* 5 51
* 720 51
+ 1071 1072
= 1073 1
+ 1 1069
+ 5 1072
= 1076 8
= 1072 1
* 436 51
* 437 51
+ 1079 1080
* 457 51
* 458 51
+ 1082 1083
= 1084 1
+ 436 1080
+ 457 1083
= 1087 510
spec 53 437 308
refl 1086
law 1090
subst 1088 1080 437 1089 1091
+ 1 1083
= 1084 1093
spec 53 436 308
refl 1081
law 1096
subst 1094 1079 436 1095 1097
subst 1085 1086 715 1092 1098
* 720 1
* 457 1
* 458 1
+ 1101 1102
= 1100 1103
* 106 793
+ 1105 5
* 1106 1
* 1105 1
+ 1108 59
= 1107 1109
all 1110
spec 80 436 308
spec 1111 437 1112
spec 1104 51 1113
subst 1078 1081 715 1099 1114
refl 1075
law 1116
subst 1077 1069 715 1115 1117
+ 1 1072
= 1073 1119
spec 53 1 308
refl 1070
law 1122
subst 1120 52 1 1121 1123
subst 1074 1075 716 1118 1124
* 721 1
+ 59 1100
= 1126 1127
spec 80 1 308
spec 79 715 1129
spec 1128 51 1130
subst 1068 1070 716 1125 1131
refl 1065
law 1133
subst 1067 1060 716 1132 1134
+ 1 1062
= 1063 1136
spec 56 51 308
refl 1061
law 1139
subst 1137 1059 51 1138 1140
subst 1064 1065 717 1135 1141
* 722 1
+ 55 1126
= 1143 1144
* 309 1
+ 55 59
= 1146 1147
all 1148
spec 80 51 308
spec 1149 716 1150
spec 1145 51 1151
subst 1058 1061 717 1142 1152
= 424 52
= 412 1
+ 51 715
+ 1156 1
+ 51 720
+ 1158 5
= 1159 1
+ 715 1
+ 51 1161
+ 720 5
+ 51 1163
= 1164 490
= 1163 1
+ 1 437
+ 436 1167
+ 457 8
+ 5 510
= 1169 1170
+ 1105 8
+ 1105 1
+ 5 1173
= 1172 1174
all 1175
spec 34 436 308
spec 1176 1 1177
spec 1171 437 1178
+ 437 1
+ 436 1180
+ 458 5
+ 457 1182
= 1183 510
+ 1 458
= 517 1185
spec 15 437 308
spec 1186 1 1187
refl 1181
law 1189
subst 1184 1180 1167 1188 1190
+ 720 1
+ 457 517
= 1192 1193
+ 1106 1
= 1195 1172
all 1196
spec 23 436 308
spec 1197 437 1198
spec 1194 1 1199
subst 1166 1181 1168 1191 1200
subst 1166 1168 716 1179 1201
refl 1162
law 1203
subst 1165 1161 716 1202 1204
+ 1158 1
+ 51 1192
= 1206 1207
+ 51 8
= 310 1209
all 1210
spec 23 51 308
spec 1211 715 1212
spec 1208 1 1213
subst 1160 1162 717 1205 1214
= 412 13
= 411 1
+ 715 51
+ 720 51
= 1219 1
+ 51 437
+ 436 1221
+ 457 490
+ 51 510
= 1223 1224
spec 1176 51 1177
spec 1225 437 1226
+ 437 51
+ 436 1228
+ 458 51
+ 457 1230
= 1231 510
spec 1186 51 1187
refl 1229
law 1234
subst 1232 1228 1221 1233 1235
spec 1194 51 1199
subst 1220 1229 1222 1236 1237
subst 1220 1222 1156 1227 1238
s 715
= 1 1219
+ 715 0
s 1242
+ 720 0
s 1244
= 1245 175
add0 715
law 1247
refl 1243
law 1249
subst 1246 1242 715 1248 1250
addS 715 0
law 1252
subst 1220 1243 1240 1251 1253
refl 1218
law 1255
subst 1241 1218 1240 1254 1256
= 411 175
= 410 1
+ 436 324
+ 457 409
= 1261 510
= 409 1024
refl 324
law 1264
subst 1263 311 17 1037 1265
refl 1260
law 1267
subst 1262 324 437 1266 1268
+ 1 409
= 410 1270
= 408 1035
refl 323
law 1273
subst 1272 316 5 1026 1274
refl 325
law 1276
subst 1271 323 436 1275 1277
subst 1259 1260 715 1269 1278
refl 326
law 1280
subst 1258 325 715 1279 1281
subst 1217 1240 1218 1257 1282
subst 1217 1218 1156 1239 1283
refl 327
law 1285
subst 1216 326 1156 1284 1286
subst 1155 1157 717 1215 1287
refl 357
law 1289
subst 1154 327 717 1288 1290
subst 1055 1056 717 1153 1291
refl 359
law 1293
subst 1054 357 717 1292 1294
subst 1000 1004 1001 1052 1295
subst 1000 1001 717 1003 1296
refl 997
law 1298
subst 999 359 717 1297 1299
+ 1 426
= 427 1301
= 423 1
+ 0 714
spec 3 714 308
+ 0 355
+ 0 422
= 1307 2
= 422 1
* 714 51
* 719 51
= 1311 1
* 435 51
* 450 51
+ 1313 1314
* 438 51
* 460 51
+ 1316 1317
= 1318 1
+ 435 1314
+ 438 1317
= 1321 503
= 1317 1
* 350 51
+ 1316 1324
* 459 51
* 391 51
+ 1326 1327
= 1328 1
+ 438 1324
+ 459 1327
= 1331 524
= 1327 1
* 106 51
* 285 51
+ 1334 1335
* 121 51
* 299 51
+ 1337 1338
= 1339 1
+ 106 1335
+ 121 1338
= 1342 122
spec 53 285 308
refl 1341
law 1345
subst 1343 1335 285 1344 1346
+ 1 1338
= 1339 1348
spec 53 106 308
refl 1336
law 1351
subst 1349 1334 106 1350 1352
subst 1340 1341 350 1347 1353
* 391 1
* 121 1
* 299 1
+ 1356 1357
= 1355 1358
* 958 1
* 289 1
+ 1361 59
= 1360 1362
all 1363
spec 80 106 308
spec 1364 285 1365
spec 1359 51 1366
subst 1333 1336 350 1354 1367
refl 1330
law 1369
subst 1332 1324 350 1368 1370
+ 1 1327
= 1328 1372
spec 53 438 308
refl 1325
law 1375
subst 1373 1316 438 1374 1376
subst 1329 1330 450 1371 1377
* 460 1
* 459 1
+ 1380 1355
= 1379 1381
* 973 1
* 794 1
+ 1384 59
= 1383 1385
all 1386
spec 80 438 308
spec 1387 350 1388
spec 1382 51 1389
subst 1323 1325 450 1378 1390
refl 1320
law 1392
subst 1322 1314 450 1391 1393
+ 1 1317
= 1318 1395
spec 53 435 308
refl 1315
law 1398
subst 1396 1313 435 1397 1399
subst 1319 1320 714 1394 1400
* 719 1
* 438 1
+ 1403 1379
= 1402 1404
* 988 1
+ 1380 59
= 1406 1407
all 1408
spec 80 435 308
spec 1409 450 1410
spec 1405 51 1411
subst 1312 1315 714 1401 1412
= 422 52
= 395 1
+ 350 1009
+ 438 459
+ 391 1417
= 1418 1
+ 438 285
+ 435 1420
+ 106 1421
+ 459 299
+ 438 1423
+ 121 1424
= 1425 1
+ 106 1420
+ 435 1427
+ 121 1423
+ 438 1429
= 1430 503
+ 121 524
+ 459 122
= 1432 1433
spec 864 438 865
spec 1434 285 1435
refl 1428
law 1437
subst 1431 1427 450 1436 1438
+ 121 503
+ 438 122
= 1440 1441
spec 864 435 865
spec 1442 1420 1443
subst 1426 1428 714 1439 1444
+ 285 1009
+ 106 1446
+ 299 1417
+ 121 1448
= 1449 122
= 1448 1
+ 285 438
+ 435 1452
+ 299 459
+ 438 1454
= 1455 503
spec 919 438 920
refl 1453
law 1458
subst 1456 1452 1420 1457 1459
+ 299 503
+ 438 637
= 1461 1462
spec 932 435 933
spec 1463 438 1464
subst 1451 1453 1421 1460 1465
refl 1447
law 1467
subst 1450 1446 1421 1466 1468
spec 957 1009 963
subst 1419 1447 1422 1469 1470
subst 1419 1422 714 1445 1471
= 395 955
= 394 1
+ 438 352
+ 459 351
= 1476 524
* 295 1
= 1478 1024
spec 66 299 308
spec 1479 5 1480
refl 1475
law 1482
subst 1477 352 435 1481 1483
+ 1 351
= 394 1485
* 392 1
= 1487 1035
spec 66 295 308
spec 1488 17 1489
refl 353
law 1491
subst 1486 351 438 1490 1492
subst 1474 1475 1016 1484 1493
subst 1474 1016 1009 1020 1494
refl 354
law 1496
subst 1473 353 1009 1495 1497
subst 1415 1416 714 1472 1498
refl 355
law 1500
subst 1414 354 714 1499 1501
subst 1309 1310 714 1413 1502
refl 1306
law 1504
subst 1308 355 714 1503 1505
+ 1 422
= 423 1507
= 421 1
+ 437 344
+ 436 1510
* 1511 0
mul0 1511
law 1513
= 421 1013
= 401 1
+ 344 715
+ 397 720
= 1518 1
+ 437 289
+ 436 1520
+ 121 1521
+ 458 285
+ 457 1523
+ 289 1524
= 1525 1
+ 121 1520
+ 436 1527
+ 289 1523
+ 457 1529
= 1530 510
spec 552 289 553
refl 1528
law 1533
subst 1531 1527 1510 1532 1534
spec 561 1520 562
subst 1526 1528 1511 1535 1536
+ 289 715
+ 121 1538
+ 285 720
+ 289 1540
= 1541 527
= 1540 1
+ 289 437
+ 436 1544
+ 285 458
+ 457 1546
= 1547 510
+ 1 285
= 531 1549
spec 15 289 308
spec 1550 437 1551
refl 1545
law 1553
subst 1548 1544 1520 1552 1554
spec 667 437 668
subst 1543 1545 1521 1555 1556
refl 1539
law 1558
subst 1542 1538 1521 1557 1559
spec 700 715 706
subst 1519 1539 1522 1560 1561
subst 1519 1522 1511 1537 1562
= 401 698
= 400 1
+ 437 436
spec 1186 436 1187
+ 437 346
+ 458 399
= 1569 517
spec 1488 5 1489
refl 1568
law 1572
subst 1570 346 436 1571 1573
+ 1 399
= 400 1575
spec 1479 17 1480
refl 347
law 1578
subst 1576 345 437 1577 1579
subst 1565 1568 1566 1574 1580
subst 1565 1566 715 1567 1581
refl 348
law 1583
subst 1564 347 715 1582 1584
subst 1516 1517 1511 1563 1585
refl 349
law 1587
subst 1515 348 1511 1586 1588
subst 1509 1512 0 1514 1589
refl 356
law 1591
subst 1508 349 0 1590 1592
subst 1303 1306 1304 1506 1593
subst 1303 1304 714 1305 1594
subst 1302 356 714 1595 430
subst 713 997 718 1300 1596
subst 713 718 455 996 1597
refl 710
law 1599
subst 712 360 455 1598 1600
+ 1 427
= 447 1602
spec 1550 121 1551
refl 418
law 1605
subst 1603 290 344 1604 1606
subst 449 710 456 1601 1607
subst 449 456 446 709 1608
subst 448 418 446 1609 1606
+ 1 350
+ 51 1611
+ 438 344
+ 437 1613
+ 436 1614
+ 435 1615
+ 1612 1616
+ 5 391
+ 51 1618
+ 459 397
+ 458 1620
+ 457 1621
+ 438 1622
+ 1619 1623
= 1624 1
+ 1611 1616
+ 51 1626
+ 1618 1623
+ 51 1628
= 1629 490
= 1628 1
+ 350 1616
+ 1 1632
+ 391 1623
+ 5 1634
= 1635 8
= 1634 1
+ 438 439
+ 437 1638
+ 436 1639
+ 435 1640
+ 106 1641
+ 289 476
+ 459 1643
+ 458 1644
+ 457 1645
+ 438 1646
+ 121 1647
= 1648 1
+ 106 1640
+ 435 1650
+ 121 1646
+ 438 1652
= 1653 503
= 1652 1
+ 106 1639
+ 436 1656
+ 121 1645
+ 457 1658
= 1659 510
= 1658 1
+ 106 1638
+ 437 1662
+ 121 1644
+ 458 1664
= 1665 517
spec 1434 439 1435
refl 1663
law 1668
subst 1666 1662 441 1667 1669
spec 863 1638 866
subst 1661 1663 442 1670 1671
refl 1657
law 1673
subst 1660 1656 442 1672 1674
spec 873 1639 874
subst 1655 1657 443 1675 1676
refl 1651
law 1678
subst 1654 1650 443 1677 1679
spec 1442 1640 1443
subst 1649 1651 444 1680 1681
+ 285 1616
+ 106 1683
+ 299 1623
+ 121 1685
= 1686 122
= 1685 1
+ 285 1615
+ 435 1689
+ 299 1622
+ 438 1691
= 1692 503
= 1691 1
+ 285 1614
+ 436 1695
+ 299 1621
+ 457 1697
= 1698 510
= 1697 1
+ 285 1613
+ 437 1701
+ 299 1620
+ 458 1703
= 1704 517
= 1703 1
+ 285 344
+ 438 1707
+ 299 397
+ 459 1709
= 1710 524
= 1709 1
+ 121 338
+ 299 285
+ 289 1714
= 1715 527
spec 919 289 920
refl 1713
law 1718
subst 1716 338 397 1717 1719
+ 299 527
+ 289 637
= 1721 1722
spec 932 121 933
spec 1723 289 1724
subst 1712 1713 439 1720 1725
refl 1708
law 1727
subst 1711 1707 439 1726 1728
+ 299 524
+ 459 637
= 1730 1731
spec 932 438 933
spec 1732 344 1733
subst 1706 1708 1638 1729 1734
refl 1702
law 1736
subst 1705 1701 1638 1735 1737
+ 299 517
+ 458 637
= 1739 1740
spec 932 437 933
spec 1741 1613 1742
subst 1700 1702 1639 1738 1743
refl 1696
law 1745
subst 1699 1695 1639 1744 1746
spec 927 1614 934
subst 1694 1696 1640 1747 1748
refl 1690
law 1750
subst 1693 1689 1640 1749 1751
spec 1463 1615 1464
subst 1688 1690 1641 1752 1753
refl 1684
law 1755
subst 1687 1683 1641 1754 1756
spec 957 1616 963
subst 1637 1684 1642 1757 1758
subst 1637 1642 444 1682 1759
refl 1633
law 1761
subst 1636 1632 444 1760 1762
+ 1618 1
+ 5 955
= 1764 1765
spec 23 1 308
spec 22 350 1767
spec 1766 1616 1768
subst 1631 1633 445 1763 1769
refl 1627
law 1771
subst 1630 1626 445 1770 1772
+ 1619 1
+ 51 1764
= 1774 1775
spec 1211 1611 1212
spec 1776 1616 1777
subst 1625 1627 446 1773 1778
+ 1612 367
+ 1619 415
= 1781 1774
= 415 1
+ 1511 1009
+ 458 397
+ 457 1785
+ 1786 1417
= 1787 1
+ 435 1614
+ 436 1789
+ 457 503
+ 438 510
= 1791 1792
spec 1176 435 1177
spec 1793 1614 1794
+ 1510 1009
+ 436 1796
+ 1785 1417
+ 457 1798
= 1799 510
= 1798 1
+ 435 1613
+ 437 1802
+ 458 503
+ 438 517
= 1804 1805
* 121 392
+ 1807 8
+ 1807 1
+ 5 1809
= 1808 1810
all 1811
spec 34 437 308
spec 1812 435 1813
spec 1806 1613 1814
+ 344 1009
+ 437 1816
+ 397 1417
+ 458 1818
= 1819 517
= 1818 1
+ 438 289
+ 435 1822
+ 121 1823
+ 459 285
+ 438 1825
+ 289 1826
= 1827 1
+ 121 1822
+ 435 1829
+ 289 1825
+ 438 1831
= 1832 503
spec 543 289 544
refl 1830
law 1835
subst 1833 1829 1613 1834 1836
spec 570 1822 571
subst 1828 1830 1802 1837 1838
+ 289 1009
+ 121 1840
+ 285 1417
+ 289 1842
= 1843 527
= 1842 1
+ 289 438
+ 435 1846
+ 285 459
+ 438 1848
= 1849 503
spec 1550 438 1551
refl 1847
law 1852
subst 1850 1846 1822 1851 1853
spec 676 438 677
subst 1845 1847 1823 1854 1855
refl 1841
law 1857
subst 1844 1840 1823 1856 1858
spec 700 1009 706
subst 1821 1841 1824 1859 1860
subst 1821 1824 1802 1839 1861
refl 1817
law 1863
subst 1820 1816 1802 1862 1864
+ 1785 1
+ 458 698
= 1866 1867
+ 1807 5
+ 1869 1
= 1870 1808
all 1871
spec 23 437 308
spec 1872 344 1873
spec 1868 1009 1874
subst 1801 1817 1803 1865 1875
subst 1801 1803 1789 1815 1876
refl 1797
law 1878
subst 1800 1796 1789 1877 1879
+ 1786 1
+ 457 1866
= 1881 1882
spec 1197 1510 1198
spec 1883 1009 1884
subst 1788 1797 1790 1880 1885
subst 1788 1790 1616 1795 1886
+ 1511 366
+ 1786 414
= 1889 1881
= 414 1
+ 1009 0
add0 1009
law 1893
+ 1009 365
+ 1417 413
+ 1417 1
= 1896 1897
= 413 1
* 717 0
mul0 717
law 1901
= 413 1013
refl 365
law 1904
subst 1903 327 717 1288 1905
subst 1899 1900 0 1902 1906
refl 1895
law 1908
subst 1898 365 0 1907 1909
+ 1 413
= 414 1911
= 407 1
* 1009 51
* 1417 51
= 1915 1
+ 1313 1316
+ 1316 1326
= 1918 1
+ 435 1316
+ 438 1326
= 1921 503
refl 1920
law 1923
subst 1922 1316 438 1374 1924
+ 1 1326
= 1918 1926
refl 1917
law 1928
subst 1927 1313 435 1397 1929
subst 1919 1920 1009 1925 1930
* 1417 1
+ 1403 1380
= 1932 1933
spec 1409 438 1410
spec 1934 51 1935
subst 1916 1917 1009 1931 1936
= 407 52
refl 364
law 1939
subst 1938 330 1009 1045 1940
subst 1913 1914 1009 1937 1941
refl 366
law 1943
subst 1912 364 1009 1942 1944
subst 1891 1895 1892 1910 1945
subst 1891 1892 1009 1894 1946
refl 1888
law 1948
subst 1890 366 1009 1947 1949
+ 1 414
= 415 1951
= 403 1
+ 0 1511
spec 3 1511 308
+ 0 362
+ 0 402
= 1957 2
= 402 1
* 1511 51
* 1786 51
= 1961 1
* 1510 51
+ 1079 1963
* 1785 51
+ 1082 1965
= 1966 1
+ 436 1963
+ 457 1965
= 1969 510
= 1965 1
* 344 51
+ 1080 1972
* 397 51
+ 1083 1974
= 1975 1
+ 437 1972
+ 458 1974
= 1978 517
= 1974 1
* 289 51
+ 1337 1981
+ 1981 1335
= 1983 1
+ 121 1981
+ 289 1335
= 1986 527
spec 53 289 308
refl 1985
law 1989
subst 1987 1981 289 1988 1990
+ 1 1335
= 1983 1992
spec 53 121 308
refl 1982
law 1995
subst 1993 1337 121 1994 1996
subst 1984 1985 344 1991 1997
* 397 1
* 285 1
+ 1361 2000
= 1999 2001
* 701 1
+ 2000 59
= 2003 2004
all 2005
spec 80 121 308
spec 2006 289 2007
spec 2002 51 2008
subst 1980 1982 344 1998 2009
refl 1977
law 2011
subst 1979 1972 344 2010 2012
+ 1 1974
= 1975 2014
refl 1973
law 2016
subst 2015 1080 437 1089 2017
subst 1976 1977 1510 2013 2018
* 1785 1
+ 1102 1999
= 2020 2021
* 1869 1
* 1807 1
+ 2024 59
= 2023 2025
all 2026
spec 80 437 308
spec 2027 344 2028
spec 2022 51 2029
subst 1971 1973 1510 2019 2030
refl 1968
law 2032
subst 1970 1963 1510 2031 2033
+ 1 1965
= 1966 2035
refl 1964
law 2037
subst 2036 1079 436 1095 2038
subst 1967 1968 1511 2034 2039
* 1786 1
+ 1101 2020
= 2041 2042
spec 1111 1510 1112
spec 2043 51 2044
subst 1962 1964 1511 2040 2045
= 402 52
refl 362
law 2048
subst 2047 348 1511 1586 2049
subst 1959 1960 1511 2046 2050
refl 1956
law 2052
subst 1958 362 1511 2051 2053
+ 1 402
= 403 2055
= 396 1
* 714 0
mul0 714
law 2059
= 396 1013
refl 361
law 2062
subst 2061 354 714 1499 2063
subst 2057 2058 0 2060 2064
refl 363
law 2066
subst 2056 361 0 2065 2067
subst 1953 1956 1954 2054 2068
subst 1953 1954 1511 1955 2069
refl 367
law 2071
subst 1952 363 1511 2070 2072
subst 1783 1888 1784 1950 2073
subst 1783 1784 1616 1887 2074
refl 1780
law 2076
subst 1782 367 1616 2075 2077
+ 1 415
= 416 2079
= 372 1
+ 51 350
+ 2082 1
+ 51 391
+ 2084 5
= 2085 1
+ 350 1
+ 51 2087
+ 391 5
+ 51 2089
= 2090 490
= 2089 1
+ 106 1549
spec 882 285 883
+ 106 531
+ 299 5
+ 121 2096
= 2097 122
spec 919 1 920
refl 2095
law 2100
subst 2098 531 1549 2099 2101
spec 957 1 963
subst 2092 2095 2093 2102 2103
subst 2092 2093 1611 2094 2104
refl 2088
law 2106
subst 2091 2087 1611 2105 2107
+ 2084 1
+ 51 955
= 2109 2110
spec 1211 350 1212
spec 2111 1 2112
subst 2086 2088 1612 2108 2113
= 372 13
= 336 1
+ 350 51
+ 391 51
= 2118 1
+ 51 285
+ 106 2120
spec 891 285 892
+ 285 51
+ 106 2123
+ 299 51
+ 121 2125
= 2126 122
spec 919 51 920
refl 2124
law 2129
subst 2127 2123 2120 2128 2130
spec 957 51 963
subst 2119 2124 2121 2131 2132
subst 2119 2121 2082 2122 2133
s 350
= 1 2118
+ 350 0
s 2137
+ 391 0
s 2139
= 2140 175
add0 350
law 2142
refl 2138
law 2144
subst 2141 2137 350 2143 2145
addS 350 0
law 2147
subst 2119 2138 2135 2146 2148
refl 2117
law 2150
subst 2136 2117 2135 2149 2151
= 336 175
spec 919 106 920
refl 287
law 2155
subst 2153 286 350 2154 2156
subst 2116 2135 2117 2152 2157
subst 2116 2117 2082 2134 2158
refl 288
law 2160
subst 2115 287 2082 2159 2161
subst 2081 2083 1612 2114 2162
refl 369
law 2164
subst 2080 288 1612 2163 2165
subst 417 1780 1617 2078 2166
subst 417 1617 446 1779 2167
subst 417 446 418 1610 2168
subst 417 418 370 434 2169
mp 371 390 2170
intro 2171
+ 52 425
+ 423 2173
+ 407 1013
+ 403 2175
= 2174 2176
= 1 412
subst 2178 327 330 308 1286
+ 1013 422
+ 407 425
+ 2180 2181
+ 396 52
+ 2183 2181
= 2182 2184
= 1 401
subst 2186 348 354 308 1584
+ 361 355
+ 364 358
+ 2188 2189
refl 2190
law 2191
subst 2185 354 348 2187 2192
subst 2177 330 327 2179 2193
mp 368 2172 2194
mp 291 343 2195
intro 2196
mp 342 308 2197
intro 2198
gen 2199
mp 333 308 2200
intro 2201
dne 2202
intro 2203
s 299
+ 2205 1
= 2206 295
imp 2207 83
all 2208
imp 2209 83
s 295
+ 2211 1
= 2212 392
imp 2213 83
all 2214
imp 2215 83
s 311
+ 2217 1
= 2218 5
imp 2219 83
all 2220
imp 2221 83
+ 408 436
s 2223
+ 2224 1
* 5 392
+ 2226 328
= 2225 2227
imp 2228 83
all 2229
imp 2230 83
imp 2222 2231
imp 2216 2232
s 392
+ 2234 1
= 2235 793
imp 2236 83
all 2237
imp 2238 83
* 17 793
+ 2240 2226
s 2241
+ 2242 1
* 5 793
+ 2244 457
= 2243 2245
imp 2246 83
all 2247
imp 2248 83
imp 168 2249
imp 2239 2250
all 2251
v n11
= 240 2253
imp 2254 83
all 2255
imp 2256 83
* 17 2253
+ 2258 226
s 2259
+ 2260 1
* 5 2253
+ 2262 249
= 2261 2263
imp 2264 83
all 2265
imp 2266 83
imp 168 2267
imp 2257 2268
all 2269
all 2270
spec 277 299 308
spec 2271 285 2272
spec 2252 2 2273
spec 2233 316 2274
= 7 392
imp 2276 83
all 2277
imp 2278 83
+ 0 285
= 1 299
+ 0 299
= 1 2282
spec 3 285 308
refl 2280
law 2285
subst 2283 2280 285 2284 2286
refl 285
law 2288
subst 2281 285 2280 2287 2289
+ 0 295
s 2291
+ 2292 1
= 2293 5
imp 2294 83
all 2295
imp 2296 83
= 1 295
= 1 2291
spec 3 299 308
refl 2282
law 2301
subst 2299 2282 299 2300 2302
refl 299
law 2304
subst 2298 299 2282 2303 2305
subst 2297 2282 299 2306 308
subst 2279 2280 285 2290 2307
mp 2210 2275 2308
mp 322 2309 308
mp 334 2204 2310
intro 2311
= 2218 404
imp 2313 83
all 2314
imp 2315 83
spec 2314 1 308
+ 2217 5
= 2318 1
+ 51 17
+ 2320 5
= 2321 1
refl 311
law 2323
subst 2322 311 311 2324 308
+ 51 13
= 1 2321
+ 51 18
= 2328 490
= 25 42
spec 15 5 308
spec 2330 1 2331
refl 1209
law 2333
subst 2329 8 13 2332 2334
+ 2320 1
+ 51 25
= 2336 2337
spec 1211 5 1212
spec 2338 1 2339
subst 2322 1209 2326 2335 2340
refl 310
law 2342
subst 2327 310 2326 2341 2343
= 2318 13
= 2217 1
+ 5 51
spec 2330 51 2331
+ 17 51
= 1 2349
= 2349 1
+ 5 0
s 2352
+ 17 0
s 2354
= 2355 175
add0 5
law 2357
refl 2353
law 2359
subst 2356 2352 5 2358 2360
addS 5 0
law 2362
subst 2351 2353 6 2361 2363
refl 2347
law 2365
subst 2350 2347 6 2364 2366
= 2217 175
refl 317
law 2369
subst 2368 316 5 1026 2370
subst 2346 6 2347 2367 2371
subst 2346 2347 309 2348 2372
refl 318
law 2374
subst 2345 317 309 2373 2375
subst 2319 310 2326 2341 2376
subst 2319 2326 310 2344 2377
subst 2319 310 311 2325 2378
mp 319 2317 2379
intro 2380
mp 2316 308 2381
intro 2382
gen 2383
mp 314 308 2384
intro 2385
dne 2386
mp 322 2312 2387
intro 2388
* 309 295
+ 2390 324
+ 2391 1
* 309 299
+ 328 2393
= 2392 2394
imp 2395 83
all 2396
imp 2397 83
* 2320 392
+ 2399 436
+ 2400 1
* 2320 295
+ 2226 2402
= 2401 2403
imp 2404 83
all 2405
imp 2406 83
= 2336 5
imp 2408 83
all 2409
imp 2410 83
imp 2407 2411
imp 2216 2412
+ 2241 1
= 2414 2245
imp 2415 83
all 2416
imp 2417 83
imp 2418 102
imp 2239 2419
all 2420
+ 2259 1
= 2422 2263
imp 2423 83
all 2424
imp 2425 83
imp 2426 102
imp 2257 2427
all 2428
all 2429
spec 265 299 308
spec 2430 285 2431
spec 2421 490 2432
spec 2413 316 2433
mp 2210 2434 2308
mp 2398 2435 308
intro 2436
+ 2399 409
+ 2438 1
+ 405 2402
= 2439 2440
imp 2441 83
all 2442
imp 2443 83
spec 2442 1 308
+ 362 361
* 298 51
* 301 0
+ 2447 2448
+ 2446 2449
+ 355 349
* 301 51
* 298 0
+ 2452 2453
+ 2451 2454
= 2450 2455
+ 2392 2455
+ 2394 2455
= 2457 2458
+ 2438 5
+ 2460 1
+ 2440 1
= 2461 2462
= 2460 2440
imp 2463 2464
+ 51 106
* 2466 793
+ 0 121
* 2468 392
+ 2467 2469
+ 2470 17
+ 2471 1
= 2472 8
= 2471 5
imp 2473 2474
all 2475
spec 40 2392 308
spec 2476 2394 2477
spec 2465 2455 2478
mp 2459 2479 308
intro 2480
+ 422 421
+ 296 289
* 2483 51
+ 392 299
+ 2485 121
+ 2486 5
* 2487 0
+ 2484 2488
+ 2482 2489
+ 2460 2490
= 2491 1
+ 2394 2450
+ 2440 2490
= 2462 2494
+ 402 396
* 2487 51
* 2483 0
+ 2497 2498
+ 2496 2499
= 1 2500
refl 2450
law 2502
subst 2501 2450 2455 308 2503
refl 2458
law 2505
subst 2495 2455 2450 2504 2506
+ 299 295
+ 285 2508
+ 289 2509
+ 121 2510
+ 106 2511
+ 438 2512
+ 437 2513
+ 436 2514
+ 435 2515
+ 1 2516
+ 2440 2500
= 1 2518
= 2518 1
+ 438 299
+ 435 2521
+ 285 295
+ 289 2523
+ 121 2524
+ 106 2525
+ 437 2526
+ 436 2527
+ 1 2528
+ 2522 2529
+ 459 295
+ 438 2531
+ 299 392
+ 285 2533
+ 289 2534
+ 121 2535
+ 458 2536
+ 457 2537
+ 5 2538
+ 2532 2539
= 2540 1
+ 1 2515
+ 435 2542
spec 739 2515 745
+ 2521 2529
+ 435 2545
+ 2531 2539
+ 438 2547
= 2548 503
= 2547 1
+ 437 2512
+ 436 2551
+ 1 2552
+ 438 2553
+ 295 392
+ 299 2555
+ 285 2556
+ 289 2557
+ 121 2558
+ 458 2559
+ 457 2560
+ 5 2561
+ 459 2562
= 2563 1
+ 438 2552
+ 1 2565
+ 459 2561
+ 5 2567
= 2568 8
= 2567 1
+ 438 2551
+ 436 2571
+ 459 2560
+ 457 2573
= 2574 510
spec 792 2512 801
refl 2572
law 2577
subst 2575 2571 2514 2576 2578
spec 808 2551 809
subst 2570 2572 2515 2579 2580
refl 2566
law 2582
subst 2569 2565 2515 2581 2583
spec 742 2552 815
subst 2564 2566 2542 2584 2585
+ 299 2529
+ 438 2587
+ 295 2539
+ 459 2589
= 2590 524
= 2589 1
+ 299 2528
+ 1 2593
+ 295 2538
+ 5 2595
= 2596 8
= 2595 1
+ 299 2527
+ 436 2599
+ 295 2537
+ 457 2601
= 2602 510
= 2601 1
+ 299 2526
+ 437 2605
+ 295 2536
+ 458 2607
= 2608 517
= 2607 1
+ 299 2525
+ 106 2611
+ 295 2535
+ 121 2613
= 2614 122
= 2613 1
+ 299 2524
+ 121 2617
+ 295 2534
+ 289 2619
= 2620 527
= 2619 1
+ 299 2523
+ 289 2623
+ 295 2533
+ 285 2625
= 2626 531
+ 295 637
+ 299 929
= 2628 2629
+ 392 8
+ 392 1
+ 5 2632
= 2631 2633
all 2634
spec 34 299 308
spec 2635 285 2636
spec 2630 295 2637
refl 2624
law 2639
subst 2627 2623 2509 2638 2640
+ 295 531
+ 285 929
= 2642 2643
spec 2635 289 2636
spec 2644 2523 2645
subst 2622 2624 2510 2641 2646
refl 2618
law 2648
subst 2621 2617 2510 2647 2649
+ 295 527
+ 289 929
= 2651 2652
spec 2635 121 2636
spec 2653 2524 2654
subst 2616 2618 2511 2650 2655
refl 2612
law 2657
subst 2615 2611 2511 2656 2658
+ 295 122
+ 121 929
= 2660 2661
spec 2635 106 2636
spec 2662 2525 2663
subst 2610 2612 2512 2659 2664
refl 2606
law 2666
subst 2609 2605 2512 2665 2667
+ 295 517
+ 458 929
= 2669 2670
spec 2635 437 2636
spec 2671 2526 2672
subst 2604 2606 2551 2668 2673
refl 2600
law 2675
subst 2603 2599 2551 2674 2676
+ 295 510
+ 457 929
= 2678 2679
spec 2635 436 2636
spec 2680 2527 2681
subst 2598 2600 2552 2677 2682
refl 2594
law 2684
subst 2597 2593 2552 2683 2685
spec 2635 1 2636
spec 931 2528 2687
subst 2592 2594 2553 2686 2688
refl 2588
law 2690
subst 2591 2587 2553 2689 2691
+ 2531 1
+ 459 929
= 2693 2694
spec 976 299 977
spec 2695 2529 2696
subst 2550 2588 2554 2692 2697
subst 2550 2554 2542 2586 2698
refl 2546
law 2700
subst 2549 2545 2542 2699 2701
+ 2532 1
+ 438 2693
= 2703 2704
spec 991 2521 992
spec 2705 2529 2706
subst 2541 2546 2543 2702 2707
subst 2541 2543 2517 2544 2708
+ 2522 2450
+ 2532 2500
= 2711 2703
= 2500 1
+ 106 2523
+ 1 2714
+ 1511 2715
+ 121 2533
+ 5 2717
+ 1786 2718
= 2719 1
+ 1 2527
+ 436 2721
spec 1171 2527 1178
+ 1510 2715
+ 436 2724
+ 1785 2718
+ 457 2726
= 2727 510
= 2726 1
+ 1 2526
+ 437 2730
+ 458 8
+ 5 517
= 2732 2733
spec 1812 1 1813
spec 2734 2526 2735
+ 344 2715
+ 437 2737
+ 397 2718
+ 458 2739
= 2740 517
= 2739 1
+ 106 2524
+ 1 2743
+ 121 2744
+ 121 2534
+ 5 2746
+ 289 2747
= 2748 1
+ 121 2743
+ 1 2750
+ 289 2746
+ 5 2752
= 2753 8
spec 529 2524 536
refl 2751
law 2756
subst 2754 2750 2526 2755 2757
spec 579 2743 580
subst 2749 2751 2730 2758 2759
+ 289 2715
+ 121 2761
+ 285 2718
+ 289 2763
= 2764 527
= 2763 1
+ 289 2714
+ 1 2767
+ 285 2717
+ 5 2769
= 2770 8
spec 635 2523 642
refl 2768
law 2773
subst 2771 2767 2743 2772 2774
spec 533 2714 683
subst 2766 2768 2744 2775 2776
refl 2762
law 2778
subst 2765 2761 2744 2777 2779
spec 700 2715 706
subst 2742 2762 2745 2780 2781
subst 2742 2745 2730 2760 2782
refl 2738
law 2784
subst 2741 2737 2730 2783 2785
spec 1868 2715 1874
subst 2729 2738 2731 2786 2787
subst 2729 2731 2721 2736 2788
refl 2725
law 2790
subst 2728 2724 2721 2789 2791
spec 1883 2715 1884
subst 2720 2725 2722 2792 2793
subst 2720 2722 2529 2723 2794
+ 1511 2449
+ 1786 2499
= 2797 1881
= 2499 1
+ 2715 0
add0 2715
law 2801
+ 2715 2448
+ 2718 2498
+ 2718 1
= 2804 2805
= 2498 1
+ 289 299
+ 121 2808
* 2809 0
mul0 2809
law 2811
= 2498 1013
= 2483 1
+ 2808 121
+ 2523 289
= 2816 1
+ 289 391
+ 285 527
= 2819 699
spec 640 121 641
spec 2820 299 2821
+ 289 335
+ 285 378
= 2824 531
+ 1 295
= 929 2826
spec 15 299 308
spec 2827 121 2828
refl 2823
law 2830
subst 2825 335 391 2829 2831
+ 2523 1
= 2833 2643
+ 2096 1
= 2835 636
all 2836
spec 23 289 308
spec 2837 299 2838
spec 2834 121 2839
subst 2817 2823 2818 2832 2840
subst 2817 2818 2809 2822 2841
+ 1 289
= 2483 2843
spec 2827 289 2828
refl 301
law 2846
subst 2844 300 2808 2845 2847
subst 2814 2815 2809 2842 2848
refl 2448
law 2850
subst 2813 301 2809 2849 2851
subst 2807 2810 0 2812 2852
refl 2803
law 2854
subst 2806 2448 0 2853 2855
+ 1 2498
= 2499 2857
= 2497 1
* 2715 51
* 2718 51
= 2861 1
* 2714 51
+ 52 2863
* 2717 51
+ 1071 2865
= 2866 1
+ 1 2863
+ 5 2865
= 2869 8
= 2865 1
* 2523 51
+ 1334 2872
* 2533 51
+ 1337 2874
= 2875 1
+ 106 2872
+ 121 2874
= 2878 122
= 2874 1
* 295 51
+ 1335 2881
* 392 51
+ 1338 2883
= 2884 1
+ 285 2881
+ 299 2883
= 2887 637
spec 53 295 308
refl 2886
law 2890
subst 2888 2881 295 2889 2891
+ 1 2883
= 2884 2893
refl 2882
law 2895
subst 2894 1335 285 1344 2896
subst 2885 2886 2523 2892 2897
* 2533 1
+ 1357 1487
= 2899 2900
+ 295 5
* 2902 1
+ 1478 59
= 2903 2904
all 2905
spec 80 285 308
spec 2906 295 2907
spec 2901 51 2908
subst 2880 2882 2523 2898 2909
refl 2877
law 2911
subst 2879 2872 2523 2910 2912
+ 1 2874
= 2875 2914
refl 2873
law 2916
subst 2915 1334 106 1350 2917
subst 2876 2877 2714 2913 2918
* 2717 1
+ 1356 2899
= 2920 2921
spec 1364 2523 1365
spec 2922 51 2923
subst 2871 2873 2714 2919 2924
refl 2868
law 2926
subst 2870 2863 2714 2925 2927
+ 1 2865
= 2866 2929
refl 2864
law 2931
subst 2930 52 1 1121 2932
subst 2867 2868 2715 2928 2933
* 2718 1
+ 59 2920
= 2935 2936
spec 79 2714 1129
spec 2937 51 2938
subst 2862 2864 2715 2934 2939
= 2497 52
= 2487 1
+ 2714 1
+ 2717 5
= 2944 1
+ 1 2523
+ 106 2946
spec 882 2523 883
+ 106 2833
+ 2533 5
+ 121 2950
= 2951 122
= 2950 1
+ 285 2826
spec 639 295 940
+ 392 5
+ 299 2956
= 2957 637
+ 1 392
= 2632 2959
spec 15 295 308
spec 2960 1 2961
refl 2643
law 2963
subst 2958 929 2826 2962 2964
+ 2533 1
+ 299 2632
= 2966 2967
+ 2902 1
= 2969 928
all 2970
spec 23 285 308
spec 2971 295 2972
spec 2968 1 2973
subst 2953 2643 2954 2965 2974
subst 2953 2954 2946 2955 2975
refl 2949
law 2977
subst 2952 2833 2946 2976 2978
+ 2717 1
+ 121 2966
= 2980 2981
spec 961 2523 962
spec 2982 1 2983
subst 2945 2949 2947 2979 2984
subst 2945 2947 2715 2948 2985
= 2487 13
= 2486 1
+ 2523 106
+ 2533 121
= 2990 1
+ 106 295
+ 285 2992
+ 299 122
= 2994 956
spec 932 106 933
spec 2995 295 2996
+ 295 106
+ 285 2998
+ 392 121
+ 299 3000
= 3001 637
spec 2960 106 2961
refl 2999
law 3004
subst 3002 2998 2992 3003 3005
spec 2968 106 2973
subst 2991 2999 2993 3006 3007
subst 2991 2993 2714 2997 3008
+ 1 121
= 2486 3010
spec 2960 285 2961
refl 297
law 3013
subst 3011 296 2523 3012 3014
subst 2988 2989 2714 3009 3015
refl 298
law 3017
subst 2987 297 2714 3016 3018
subst 2942 2943 2715 2986 3019
refl 2447
law 3021
subst 2941 298 2715 3020 3022
subst 2859 2860 2715 2940 3023
refl 2449
law 3025
subst 2858 2447 2715 3024 3026
subst 2799 2803 2800 2856 3027
subst 2799 2800 2715 2802 3028
refl 2796
law 3030
subst 2798 2449 2715 3029 3031
+ 1 2499
= 2500 3033
= 2496 1
+ 1511 0
add0 1511
law 3037
+ 1511 361
+ 1786 396
= 3040 1881
refl 3039
law 3042
subst 3041 361 0 2065 3043
+ 1 396
= 2496 3045
refl 2446
law 3047
subst 3046 362 1511 2051 3048
subst 3035 3039 3036 3044 3049
subst 3035 3036 1511 3038 3050
subst 3034 2446 1511 3051 2503
subst 2713 2796 2716 3032 3052
subst 2713 2716 2529 2795 3053
refl 2710
law 3055
subst 2712 2450 2529 3054 3056
+ 1 2500
= 2518 3058
= 2440 1
+ 435 299
+ 438 3061
+ 459 503
+ 438 524
= 3063 3064
spec 799 435 800
spec 3065 299 3066
+ 438 2393
+ 459 2402
= 3069 524
= 2402 1
+ 299 435
spec 2827 435 2828
* 51 299
+ 3074 435
* 51 295
+ 3076 438
+ 1 438
= 3077 3078
spec 56 299 308
refl 3075
law 3081
subst 3079 3074 299 3080 3082
* 2320 1
+ 55 70
= 3084 3085
spec 1149 5 1150
spec 3086 299 3087
subst 3071 3075 3072 3083 3088
subst 3071 3072 3061 3073 3089
refl 3068
law 3091
subst 3070 2393 3061 3090 3092
+ 1 2402
= 2440 3094
refl 2394
law 3096
subst 3095 328 438 1040 3097
subst 3060 3068 3062 3093 3098
subst 3060 3062 2522 3067 3099
refl 2493
law 3101
subst 3059 2394 2522 3100 3102
subst 2520 2710 2530 3057 3103
subst 2520 2530 2517 2709 3104
subst 2519 2493 2517 3105 3102
+ 437 295
+ 436 3107
+ 1 3108
+ 121 1643
+ 106 3110
+ 438 3111
+ 435 3112
+ 3109 3113
+ 458 392
+ 457 3115
+ 5 3116
+ 459 2511
+ 438 3118
+ 3117 3119
= 3120 1
+ 3108 3113
+ 1 3122
+ 3116 3119
+ 5 3124
= 3125 8
= 3124 1
+ 435 2514
+ 436 3128
spec 1793 2514 1794
+ 3107 3113
+ 436 3131
+ 3115 3119
+ 457 3133
= 3134 510
= 3133 1
+ 435 2513
+ 437 3137
spec 1806 2513 1814
+ 295 3113
+ 437 3140
+ 392 3119
+ 458 3142
= 3143 517
= 3142 1
+ 295 3112
+ 435 3146
+ 392 3118
+ 438 3148
= 3149 503
= 3148 1
+ 295 3111
+ 438 3152
+ 392 2511
+ 459 3154
= 3155 524
= 3154 1
+ 295 3110
+ 106 3158
+ 392 2510
+ 121 3160
= 3161 122
= 3160 1
+ 295 1643
+ 121 3164
+ 392 2509
+ 289 3166
= 3167 527
= 3166 1
+ 295 476
+ 289 3170
+ 392 2508
+ 285 3172
= 3173 531
= 3172 1
+ 295 299
+ 285 3176
+ 392 295
+ 299 3178
= 3179 637
spec 2960 299 2961
refl 3177
law 3182
subst 3180 3176 2508 3181 3183
+ 392 637
= 3185 2967
+ 793 8
+ 793 1
+ 5 3188
= 3187 3189
all 3190
spec 34 295 308
spec 3191 285 3192
spec 3186 299 3193
subst 3175 3177 2509 3184 3194
refl 3171
law 3196
subst 3174 3170 2509 3195 3197
+ 392 531
+ 285 2632
= 3199 3200
spec 3191 289 3192
spec 3201 476 3202
subst 3169 3171 2510 3198 3203
refl 3165
law 3205
subst 3168 3164 2510 3204 3206
+ 392 527
+ 289 2632
= 3208 3209
spec 3191 121 3192
spec 3210 1643 3211
subst 3163 3165 2511 3207 3212
refl 3159
law 3214
subst 3162 3158 2511 3213 3215
+ 392 122
+ 121 2632
= 3217 3218
spec 3191 106 3192
spec 3219 3110 3220
subst 3157 3159 2512 3216 3221
refl 3153
law 3223
subst 3156 3152 2512 3222 3224
+ 392 524
+ 459 2632
= 3226 3227
spec 3191 438 3192
spec 3228 3111 3229
subst 3151 3153 2513 3225 3230
refl 3147
law 3232
subst 3150 3146 2513 3231 3233
+ 392 503
+ 438 2632
= 3235 3236
spec 3191 435 3192
spec 3237 3112 3238
subst 3145 3147 3137 3234 3239
refl 3141
law 3241
subst 3144 3140 3137 3240 3242
+ 3115 1
+ 458 2632
= 3244 3245
spec 1872 295 1873
spec 3246 3113 3247
subst 3136 3141 3138 3243 3248
subst 3136 3138 3128 3139 3249
refl 3132
law 3251
subst 3135 3131 3128 3250 3252
+ 3116 1
+ 457 3244
= 3254 3255
spec 1197 3107 1198
spec 3256 3113 3257
subst 3127 3132 3129 3253 3258
subst 3127 3129 2516 3130 3259
refl 3123
law 3261
subst 3126 3122 2516 3260 3262
+ 3117 1
+ 5 3254
= 3264 3265
spec 22 3108 1767
spec 3266 3113 3267
subst 3121 3123 2517 3263 3268
+ 3109 2455
+ 3117 2490
= 3271 3264
= 2490 1
+ 714 2809
+ 719 2524
= 3275 1
+ 450 2809
+ 435 3277
+ 460 2524
+ 438 3279
= 3280 503
= 3279 1
+ 350 2809
+ 438 3283
+ 391 2524
+ 459 3285
= 3286 524
= 3285 1
+ 285 2809
+ 106 3289
= 2618 122
= 2617 1
+ 285 2808
+ 121 3293
= 2624 527
+ 299 531
+ 285 637
= 3296 3297
spec 932 289 933
spec 3298 299 3299
refl 3294
law 3301
subst 3295 3293 1643 3300 3302
spec 1723 2808 1724
subst 3292 3294 3110 3303 3304
refl 3290
law 3306
subst 3291 3289 3110 3305 3307
spec 957 2809 963
subst 3288 3290 3111 3308 3309
refl 3284
law 3311
subst 3287 3283 3111 3310 3312
spec 972 2809 978
subst 3282 3284 3112 3313 3314
refl 3278
law 3316
subst 3281 3277 3112 3315 3317
spec 987 2809 993
subst 3276 3278 3113 3318 3319
+ 714 2454
+ 719 2489
= 3322 985
= 2489 1
+ 2809 0
add0 2809
law 3326
+ 2809 2453
+ 2524 2488
+ 2524 1
= 3329 3330
= 2488 1
* 2715 0
mul0 2715
law 3334
= 2488 1013
refl 2453
law 3337
subst 3336 298 2715 3020 3338
subst 3332 3333 0 3335 3339
refl 3328
law 3341
subst 3331 2453 0 3340 3342
+ 1 2488
= 2489 3344
= 2484 1
* 2809 51
* 2524 51
= 3348 1
* 2808 51
+ 1337 3350
+ 1981 2872
= 3352 1
+ 121 3350
+ 289 2872
= 3355 527
= 2872 1
+ 1981 1338
= 2882 1
+ 289 1338
= 2886 531
spec 53 299 308
refl 3360
law 3363
subst 3361 1338 299 3362 3364
+ 1 2881
= 2882 3366
refl 3358
law 3368
subst 3367 1981 289 1988 3369
subst 3359 3360 2808 3365 3370
* 2523 1
+ 2000 1478
= 3372 3373
* 2096 1
+ 1357 59
= 3375 3376
all 3377
spec 80 289 308
spec 3378 299 3379
spec 3374 51 3380
subst 3357 3358 2808 3371 3381
refl 3354
law 3383
subst 3356 3350 2808 3382 3384
+ 1 2872
= 3352 3386
refl 3351
law 3388
subst 3387 1337 121 1994 3389
subst 3353 3354 2809 3385 3390
* 2524 1
+ 1361 3372
= 3392 3393
spec 2006 2808 2007
spec 3394 51 3395
subst 3349 3351 2809 3391 3396
= 2484 52
refl 2452
law 3399
subst 3398 301 2809 2849 3400
subst 3346 3347 2809 3397 3401
refl 2454
law 3403
subst 3345 2452 2809 3402 3404
subst 3324 3328 3325 3343 3405
subst 3324 3325 2809 3327 3406
refl 3321
law 3408
subst 3323 2454 2809 3407 3409
+ 1 2489
= 2490 3411
= 2482 1
+ 714 0
add0 714
law 3415
+ 714 349
+ 719 421
= 3418 985
refl 3417
law 3420
subst 3419 349 0 1590 3421
+ 1 421
= 2482 3423
refl 2451
law 3425
subst 3424 355 714 1503 3426
subst 3413 3417 3414 3422 3427
subst 3413 3414 714 3416 3428
refl 2455
law 3430
subst 3412 2451 714 3429 3431
subst 3273 3321 3274 3410 3432
subst 3273 3274 3113 3320 3433
refl 3270
law 3435
subst 3272 2455 3113 3434 3436
+ 1 2490
= 2491 3438
= 2460 1
+ 3108 1
+ 3116 5
= 3442 1
+ 1 3107
+ 436 3444
spec 1171 3107 1178
+ 3107 1
+ 436 3447
+ 3115 5
+ 457 3449
= 3450 510
= 3449 1
+ 437 2826
spec 2734 295 2735
+ 437 929
+ 458 2956
= 3456 517
refl 3455
law 3458
subst 3457 929 2826 2962 3459
spec 3246 1 3247
subst 3452 3455 3453 3460 3461
subst 3452 3453 3444 3454 3462
refl 3448
law 3464
subst 3451 3447 3444 3463 3465
spec 3256 1 3257
subst 3443 3448 3445 3466 3467
subst 3443 3445 3109 3446 3468
= 2460 13
= 2438 1
+ 436 295
+ 3472 437
+ 457 392
+ 3474 458
= 3475 1
+ 295 437
+ 436 3477
+ 392 458
+ 457 3479
= 3480 510
spec 2960 437 2961
refl 3478
law 3483
subst 3481 3477 3107 3482 3484
+ 3474 1
+ 457 2632
= 3486 3487
spec 1197 295 1198
spec 3488 437 3489
subst 3476 3478 3108 3485 3490
+ 3472 324
+ 3474 409
= 3493 3486
refl 3492
law 3495
subst 3494 324 437 1266 3496
= 2438 1270
= 2399 1
+ 295 436
spec 2960 436 2961
+ 3076 436
* 51 392
+ 3503 457
+ 1 457
= 3504 3505
spec 56 295 308
refl 3502
law 3508
subst 3506 3076 295 3507 3509
spec 3086 295 3087
subst 3499 3502 3500 3510 3511
subst 3499 3500 3472 3501 3512
refl 2391
law 3514
subst 3498 2390 3472 3513 3515
subst 3471 3492 3473 3497 3516
subst 3471 3473 3108 3491 3517
refl 2392
law 3519
subst 3470 2391 3108 3518 3520
subst 3440 3441 3109 3469 3521
refl 2457
law 3523
subst 3439 2392 3109 3522 3524
subst 2492 3270 3114 3437 3525
subst 2492 3114 2517 3269 3526
subst 2492 2517 2493 3106 3527
subst 2492 2493 2458 2507 3528
mp 2459 2481 3529
intro 3530
+ 52 2498
+ 2496 3532
+ 2484 1013
+ 2482 3534
= 3533 3535
= 1 2487
subst 3537 298 301 308 3018
+ 52 396
+ 2484 2498
+ 3539 3540
+ 422 1013
+ 3542 3540
= 3541 3543
+ 355 361
+ 2452 2448
+ 3545 3546
refl 3547
law 3548
subst 3544 354 348 2187 3549
subst 3536 301 298 3538 3550
mp 2456 3531 3551
mp 2395 2445 3552
intro 3553
mp 2444 308 3554
intro 3555
gen 3556
mp 304 308 3557
intro 3558
dne 3559
mp 2398 2437 3560
mp 315 2389 3561
intro 3562
mp 307 308 3563
+ 2486 1
= 3565 2483
imp 3566 83
all 3567
imp 3568 83
spec 3567 1 308
* 2392 51
* 2394 0
+ 3571 3572
+ 356 3573
* 2394 51
* 2392 0
+ 3575 3576
+ 363 3577
= 3574 3578
+ 298 3578
+ 301 3578
= 3580 3581
+ 2487 1
+ 2483 1
= 3583 3584
= 2487 2483
imp 3585 3586
+ 793 295
+ 3588 289
+ 3589 17
+ 3590 1
= 3591 8
= 3590 5
imp 3592 3593
all 3594
spec 40 298 308
spec 3595 301 3596
spec 3587 3578 3597
mp 3582 3598 308
intro 3599
* 2440 51
* 2460 0
+ 3601 3602
+ 403 3603
+ 2487 3604
= 3605 1
+ 301 3574
+ 2483 3604
= 3584 3608
* 2460 51
* 2440 0
+ 3610 3611
+ 423 3612
= 1 3613
refl 3574
law 3615
subst 3614 3574 3578 308 3616
refl 3581
law 3618
subst 3609 3578 3574 3617 3619
+ 2483 3613
= 1 3621
= 3621 1
+ 438 2714
+ 437 3624
+ 436 3625
+ 435 3626
+ 1 3627
+ 2809 3628
+ 459 2717
+ 458 3630
+ 457 3631
+ 438 3632
+ 5 3633
+ 2524 3634
= 3635 1
+ 106 2510
+ 438 3637
+ 437 3638
+ 436 3639
+ 435 3640
+ 1 3641
+ 121 3642
+ 121 2557
+ 459 3644
+ 458 3645
+ 457 3646
+ 438 3647
+ 5 3648
+ 289 3649
= 3650 1
+ 121 3641
+ 1 3652
+ 289 3648
+ 5 3654
= 3655 8
= 3654 1
+ 121 3640
+ 435 3658
+ 289 3647
+ 438 3660
= 3661 503
= 3660 1
+ 121 3639
+ 436 3664
+ 289 3646
+ 457 3666
= 3667 510
= 3666 1
+ 121 3638
+ 437 3670
+ 289 3645
+ 458 3672
= 3673 517
= 3672 1
+ 121 3637
+ 438 3676
+ 289 3644
+ 459 3678
= 3679 524
spec 529 2510 536
refl 3677
law 3682
subst 3680 3676 2512 3681 3683
spec 543 3637 544
subst 3675 3677 2513 3684 3685
refl 3671
law 3687
subst 3674 3670 2513 3686 3688
spec 552 3638 553
subst 3669 3671 2514 3689 3690
refl 3665
law 3692
subst 3668 3664 2514 3691 3693
spec 561 3639 562
subst 3663 3665 2515 3694 3695
refl 3659
law 3697
subst 3662 3658 2515 3696 3698
spec 570 3640 571
subst 3657 3659 2516 3699 3700
refl 3653
law 3702
subst 3656 3652 2516 3701 3703
spec 579 3641 580
subst 3651 3653 2517 3704 3705
+ 2808 3628
+ 121 3707
+ 2523 3634
+ 289 3709
= 3710 527
= 3709 1
+ 106 2509
+ 438 3713
+ 437 3714
+ 436 3715
+ 435 3716
+ 1 3717
+ 289 3718
+ 121 2556
+ 459 3720
+ 458 3721
+ 457 3722
+ 438 3723
+ 5 3724
+ 285 3725
= 3726 1
+ 289 3717
+ 1 3728
+ 285 3724
+ 5 3730
= 3731 8
= 3730 1
+ 289 3716
+ 435 3734
+ 285 3723
+ 438 3736
= 3737 503
= 3736 1
+ 289 3715
+ 436 3740
+ 285 3722
+ 457 3742
= 3743 510
= 3742 1
+ 289 3714
+ 437 3746
+ 285 3721
+ 458 3748
= 3749 517
= 3748 1
+ 289 3713
+ 438 3752
+ 285 3720
+ 459 3754
= 3755 524
spec 635 2509 642
refl 3753
law 3758
subst 3756 3752 3637 3757 3759
spec 649 3713 650
subst 3751 3753 3638 3760 3761
refl 3747
law 3763
subst 3750 3746 3638 3762 3764
spec 658 3714 659
subst 3745 3747 3639 3765 3766
refl 3741
law 3768
subst 3744 3740 3639 3767 3769
spec 667 3715 668
subst 3739 3741 3640 3770 3771
refl 3735
law 3773
subst 3738 3734 3640 3772 3774
spec 676 3716 677
subst 3733 3735 3641 3775 3776
refl 3729
law 3778
subst 3732 3728 3641 3777 3779
spec 533 3717 683
subst 3727 3729 3642 3780 3781
+ 299 3628
+ 289 3783
+ 295 3634
+ 285 3785
= 3786 531
= 3785 1
+ 299 3627
+ 1 3789
+ 295 3633
+ 5 3791
= 3792 8
= 3791 1
+ 299 3626
+ 435 3795
+ 295 3632
+ 438 3797
= 3798 503
= 3797 1
+ 299 3625
+ 436 3801
+ 295 3631
+ 457 3803
= 3804 510
= 3803 1
+ 299 3624
+ 437 3807
+ 295 3630
+ 458 3809
= 3810 517
= 3809 1
+ 299 2714
+ 438 3813
+ 295 2717
+ 459 3815
= 3816 524
= 3815 1
+ 106 2623
+ 121 2625
= 3820 122
refl 3819
law 3822
subst 3821 2623 2509 2638 3823
spec 2662 2523 2663
subst 3818 3819 3713 3824 3825
refl 3814
law 3827
subst 3817 3813 3713 3826 3828
+ 295 524
= 3830 2694
spec 2635 438 2636
spec 3831 2714 3832
subst 3812 3814 3714 3829 3833
refl 3808
law 3835
subst 3811 3807 3714 3834 3836
spec 2671 3624 2672
subst 3806 3808 3715 3837 3838
refl 3802
law 3840
subst 3805 3801 3715 3839 3841
spec 2680 3625 2681
subst 3800 3802 3716 3842 3843
refl 3796
law 3845
subst 3799 3795 3716 3844 3846
+ 295 503
+ 438 929
= 3848 3849
spec 2635 435 2636
spec 3850 3626 3851
subst 3794 3796 3717 3847 3852
refl 3790
law 3854
subst 3793 3789 3717 3853 3855
spec 931 3627 2687
subst 3788 3790 3718 3856 3857
refl 3784
law 3859
subst 3787 3783 3718 3858 3860
spec 2834 3628 2839
subst 3712 3784 3719 3861 3862
subst 3712 3719 3642 3782 3863
refl 3708
law 3865
subst 3711 3707 3642 3864 3866
+ 289 2833
= 3330 3868
spec 704 2808 705
spec 3869 3628 3870
subst 3636 3708 3643 3867 3871
subst 3636 3643 2517 3706 3872
+ 2809 3574
+ 2524 3613
= 3875 3330
= 3613 1
+ 714 3109
+ 719 3117
= 3879 1
+ 1 3626
+ 435 3881
spec 739 3626 745
+ 450 3109
+ 435 3884
+ 460 3117
+ 438 3886
= 3887 503
= 3886 1
+ 437 2714
+ 436 3890
+ 1 3891
+ 438 3892
+ 458 2717
+ 457 3894
+ 5 3895
+ 459 3896
= 3897 1
+ 438 3891
+ 1 3899
+ 459 3895
+ 5 3901
= 3902 8
= 3901 1
+ 438 3890
+ 436 3905
+ 459 3894
+ 457 3907
= 3908 510
spec 792 2714 801
refl 3906
law 3911
subst 3909 3905 3625 3910 3912
spec 808 3890 809
subst 3904 3906 3626 3913 3914
refl 3900
law 3916
subst 3903 3899 3626 3915 3917
spec 742 3891 815
subst 3898 3900 3881 3918 3919
+ 350 3109
+ 438 3921
+ 391 3117
+ 459 3923
= 3924 524
= 3923 1
+ 437 2523
+ 436 3927
+ 1 3928
+ 106 3929
+ 458 2533
+ 457 3931
+ 5 3932
+ 121 3933
= 3934 1
+ 106 3928
+ 1 3936
+ 121 3932
+ 5 3938
= 3939 8
= 3938 1
+ 106 3927
+ 436 3942
+ 121 3931
+ 457 3944
= 3945 510
spec 863 2523 866
refl 3943
law 3948
subst 3946 3942 3890 3947 3949
spec 873 3927 874
subst 3941 3943 3891 3950 3951
refl 3937
law 3953
subst 3940 3936 3891 3952 3954
spec 882 3928 883
subst 3935 3937 3892 3955 3956
+ 285 3109
+ 106 3958
+ 299 3117
+ 121 3960
= 3961 122
= 3960 1
+ 285 3108
+ 1 3964
+ 299 3116
+ 5 3966
= 3967 8
= 3966 1
+ 285 3107
+ 436 3970
+ 299 3115
+ 457 3972
= 3973 510
spec 1741 295 1742
refl 3971
law 3976
subst 3974 3970 3927 3975 3977
spec 927 3107 934
subst 3969 3971 3928 3978 3979
refl 3965
law 3981
subst 3968 3964 3928 3980 3982
spec 639 3108 940
subst 3963 3965 3929 3983 3984
refl 3959
law 3986
subst 3962 3958 3929 3985 3987
spec 957 3109 963
subst 3926 3959 3930 3988 3989
subst 3926 3930 3892 3957 3990
refl 3922
law 3992
subst 3925 3921 3892 3991 3993
spec 972 3109 978
subst 3889 3922 3893 3994 3995
subst 3889 3893 3881 3920 3996
refl 3885
law 3998
subst 3888 3884 3881 3997 3999
spec 987 3109 993
subst 3880 3885 3882 4000 4001
subst 3880 3882 3628 3883 4002
+ 714 3573
+ 719 3612
= 4005 985
= 3612 1
+ 3109 0
add0 3109
law 4009
+ 3109 3572
+ 3117 3611
= 4012 3264
= 3611 1
* 2522 0
mul0 2522
law 4016
= 3611 1013
refl 3572
law 4019
subst 4018 2394 2522 3100 4020
subst 4014 4015 0 4017 4021
refl 4011
law 4023
subst 4013 3572 0 4022 4024
+ 1 3611
= 3612 4026
= 3610 1
* 3109 51
* 3117 51
= 4030 1
* 3108 51
+ 52 4032
* 3116 51
+ 1071 4034
= 4035 1
+ 1 4032
+ 5 4034
= 4038 8
= 4034 1
* 3107 51
+ 1079 4041
* 3115 51
+ 1082 4043
= 4044 1
+ 436 4041
+ 457 4043
= 4047 510
= 4043 1
+ 1080 2881
+ 1083 2883
= 4051 1
+ 437 2881
+ 458 2883
= 4054 517
refl 4053
law 4056
subst 4055 2881 295 2889 4057
= 4051 2893
refl 4050
law 4060
subst 4059 1080 437 1089 4061
subst 4052 4053 3107 4058 4062
* 3115 1
+ 1102 1487
= 4064 4065
spec 2027 295 2028
spec 4066 51 4067
subst 4049 4050 3107 4063 4068
refl 4046
law 4070
subst 4048 4041 3107 4069 4071
+ 1 4043
= 4044 4073
refl 4042
law 4075
subst 4074 1079 436 1095 4076
subst 4045 4046 3108 4072 4077
* 3116 1
+ 1101 4064
= 4079 4080
spec 1111 3107 1112
spec 4081 51 4082
subst 4040 4042 3108 4078 4083
refl 4037
law 4085
subst 4039 4032 3108 4084 4086
+ 1 4034
= 4035 4088
refl 4033
law 4090
subst 4089 52 1 1121 4091
subst 4036 4037 3109 4087 4092
* 3117 1
+ 59 4079
= 4094 4095
spec 79 3108 1129
spec 4096 51 4097
subst 4031 4033 3109 4093 4098
= 3610 52
refl 3571
law 4101
subst 4100 2392 3109 3522 4102
subst 4028 4029 3109 4099 4103
refl 3573
law 4105
subst 4027 3571 3109 4104 4106
subst 4007 4011 4008 4025 4107
subst 4007 4008 3109 4010 4108
refl 4004
law 4110
subst 4006 3573 3109 4109 4111
+ 1 3612
= 3613 4113
subst 4114 356 714 1595 3616
subst 3877 4004 3878 4112 4115
subst 3877 3878 3628 4003 4116
refl 3874
law 4118
subst 3876 3574 3628 4117 4119
+ 1 3613
= 3621 4121
refl 3607
law 4123
subst 4122 301 2809 2849 4124
subst 3623 3874 3629 4120 4125
subst 3623 3629 2517 3873 4126
subst 3622 3607 2517 4127 4124
+ 438 2809
+ 437 4129
+ 436 4130
+ 435 4131
+ 2715 4132
+ 459 2524
+ 458 4134
+ 457 4135
+ 438 4136
+ 2718 4137
= 4138 1
+ 2714 4132
+ 1 4140
+ 2717 4137
+ 5 4142
= 4143 8
= 4142 1
+ 438 2511
+ 437 4146
+ 436 4147
+ 435 4148
+ 106 4149
+ 459 2558
+ 458 4151
+ 457 4152
+ 438 4153
+ 121 4154
= 4155 1
+ 106 4148
+ 435 4157
+ 121 4153
+ 438 4159
= 4160 503
= 4159 1
+ 106 4147
+ 436 4163
+ 121 4152
+ 457 4165
= 4166 510
= 4165 1
+ 106 4146
+ 437 4169
+ 121 4151
+ 458 4171
= 4172 517
spec 1434 2511 1435
refl 4170
law 4175
subst 4173 4169 2513 4174 4176
spec 863 4146 866
subst 4168 4170 2514 4177 4178
refl 4164
law 4180
subst 4167 4163 2514 4179 4181
spec 873 4147 874
subst 4162 4164 2515 4182 4183
refl 4158
law 4185
subst 4161 4157 2515 4184 4186
spec 1442 4148 1443
subst 4156 4158 2516 4187 4188
+ 2523 4132
+ 106 4190
+ 2533 4137
+ 121 4192
= 4193 122
= 4192 1
+ 289 2508
+ 121 4196
+ 438 4197
+ 437 4198
+ 436 4199
+ 435 4200
+ 285 4201
+ 285 2555
+ 289 4203
+ 459 4204
+ 458 4205
+ 457 4206
+ 438 4207
+ 299 4208
= 4209 1
+ 285 4200
+ 435 4211
+ 299 4207
+ 438 4213
= 4214 503
= 4213 1
+ 285 4199
+ 436 4217
+ 299 4206
+ 457 4219
= 4220 510
= 4219 1
+ 285 4198
+ 437 4223
+ 299 4205
+ 458 4225
= 4226 517
= 4225 1
+ 285 4197
+ 438 4229
+ 299 4204
+ 459 4231
= 4232 524
= 4231 1
+ 285 4196
+ 121 4235
+ 299 4203
+ 289 4237
= 4238 527
spec 3298 2508 3299
refl 4236
law 4241
subst 4239 4235 2510 4240 4242
spec 1723 4196 1724
subst 4234 4236 2511 4243 4244
refl 4230
law 4246
subst 4233 4229 2511 4245 4247
spec 1732 4197 1733
subst 4228 4230 4146 4248 4249
refl 4224
law 4251
subst 4227 4223 4146 4250 4252
spec 1741 4198 1742
subst 4222 4224 4147 4253 4254
refl 4218
law 4256
subst 4221 4217 4147 4255 4257
spec 927 4199 934
subst 4216 4218 4148 4258 4259
refl 4212
law 4261
subst 4215 4211 4148 4260 4262
spec 1463 4200 1464
subst 4210 4212 4149 4263 4264
+ 295 4132
+ 285 4266
+ 392 4137
+ 299 4268
= 4269 637
= 4268 1
+ 295 4131
+ 435 4272
+ 392 4136
+ 438 4274
= 4275 503
= 4274 1
+ 295 4130
+ 436 4278
+ 392 4135
+ 457 4280
= 4281 510
= 4280 1
+ 295 4129
+ 437 4284
+ 392 4134
+ 458 4286
= 4287 517
= 4286 1
+ 295 2809
+ 438 4290
+ 392 2524
+ 459 4292
= 4293 524
= 4292 1
+ 295 2808
+ 121 4296
+ 392 2523
+ 289 4298
= 4299 527
= 4298 1
+ 289 3176
+ 285 3178
= 4303 531
refl 4302
law 4305
subst 4304 3176 2508 3181 4306
spec 3201 299 3202
subst 4301 4302 4196 4307 4308
refl 4297
law 4310
subst 4300 4296 4196 4309 4311
spec 3210 2808 3211
subst 4295 4297 4197 4312 4313
refl 4291
law 4315
subst 4294 4290 4197 4314 4316
spec 3228 2809 3229
subst 4289 4291 4198 4317 4318
refl 4285
law 4320
subst 4288 4284 4198 4319 4321
+ 392 517
= 4323 3245
spec 3191 437 3192
spec 4324 4129 4325
subst 4283 4285 4199 4322 4326
refl 4279
law 4328
subst 4282 4278 4199 4327 4329
+ 392 510
= 4331 3487
spec 3191 436 3192
spec 4332 4130 4333
subst 4277 4279 4200 4330 4334
refl 4273
law 4336
subst 4276 4272 4200 4335 4337
spec 3237 4131 3238
subst 4271 4273 4201 4338 4339
refl 4267
law 4341
subst 4270 4266 4201 4340 4342
spec 2968 4132 2973
subst 4195 4267 4202 4343 4344
subst 4195 4202 4149 4265 4345
refl 4191
law 4347
subst 4194 4190 4149 4346 4348
spec 2982 4132 2983
subst 4145 4191 4150 4349 4350
subst 4145 4150 2516 4189 4351
refl 4141
law 4353
subst 4144 4140 2516 4352 4354
+ 5 2980
= 2805 4356
spec 22 2714 1767
spec 4357 4132 4358
subst 4139 4141 2517 4355 4359
+ 2715 3578
+ 2718 3604
= 4362 2805
= 3604 1
+ 1511 2522
+ 1786 2532
= 4366 1
+ 435 4130
+ 436 4368
spec 1793 4130 1794
+ 1510 2522
+ 436 4371
+ 1785 2532
+ 457 4373
= 4374 510
= 4373 1
+ 435 4129
+ 437 4377
spec 1806 4129 1814
+ 344 2522
+ 437 4380
+ 397 2532
+ 458 4382
= 4383 517
= 4382 1
+ 438 2808
+ 435 4386
+ 121 4387
+ 459 2523
+ 438 4389
+ 289 4390
= 4391 1
+ 121 4386
+ 435 4393
+ 289 4389
+ 438 4395
= 4396 503
spec 543 2808 544
refl 4394
law 4399
subst 4397 4393 4129 4398 4400
spec 570 4386 571
subst 4392 4394 4377 4401 4402
+ 289 2522
+ 121 4404
+ 285 2532
+ 289 4406
= 4407 527
= 4406 1
+ 289 2521
+ 435 4410
+ 285 2531
+ 438 4412
= 4413 503
spec 649 299 650
refl 4411
law 4416
subst 4414 4410 4386 4415 4417
spec 676 2521 677
subst 4409 4411 4387 4418 4419
refl 4405
law 4421
subst 4408 4404 4387 4420 4422
spec 700 2522 706
subst 4385 4405 4388 4423 4424
subst 4385 4388 4377 4403 4425
refl 4381
law 4427
subst 4384 4380 4377 4426 4428
spec 1868 2522 1874
subst 4376 4381 4378 4429 4430
subst 4376 4378 4368 4379 4431
refl 4372
law 4433
subst 4375 4371 4368 4432 4434
spec 1883 2522 1884
subst 4367 4372 4369 4435 4436
subst 4367 4369 4132 4370 4437
+ 1511 3577
+ 1786 3603
= 4440 1881
= 3603 1
+ 2522 0
add0 2522
law 4444
+ 2522 3576
+ 2532 3602
= 4447 2703
= 3602 1
* 3109 0
mul0 3109
law 4451
= 3602 1013
refl 3576
law 4454
subst 4453 2392 3109 3522 4455
subst 4449 4450 0 4452 4456
refl 4446
law 4458
subst 4448 3576 0 4457 4459
+ 1 3602
= 3603 4461
= 3601 1
* 2522 51
* 2532 51
= 4465 1
* 2521 51
+ 1313 4467
* 2531 51
+ 1316 4469
= 4470 1
+ 435 4467
+ 438 4469
= 4473 503
= 4469 1
+ 1316 1338
+ 1326 2881
= 4477 1
+ 438 1338
+ 459 2881
= 4480 524
refl 4479
law 4482
subst 4481 1338 299 3362 4483
= 4477 3366
refl 4476
law 4486
subst 4485 1316 438 1374 4487
subst 4478 4479 2521 4484 4488
* 2531 1
+ 1380 1478
= 4490 4491
spec 1387 299 1388
spec 4492 51 4493
subst 4475 4476 2521 4489 4494
refl 4472
law 4496
subst 4474 4467 2521 4495 4497
+ 1 4469
= 4470 4499
refl 4468
law 4501
subst 4500 1313 435 1397 4502
subst 4471 4472 2522 4498 4503
* 2532 1
+ 1403 4490
= 4505 4506
spec 1409 2521 1410
spec 4507 51 4508
subst 4466 4468 2522 4504 4509
= 3601 52
refl 3575
law 4512
subst 4511 2394 2522 3100 4513
subst 4463 4464 2522 4510 4514
refl 3577
law 4516
subst 4462 3575 2522 4515 4517
subst 4442 4446 4443 4460 4518
subst 4442 4443 2522 4445 4519
refl 4439
law 4521
subst 4441 3577 2522 4520 4522
+ 1 3603
= 3604 4524
refl 3578
law 4526
subst 4525 363 1511 2070 4527
subst 4364 4439 4365 4523 4528
subst 4364 4365 4132 4438 4529
refl 4361
law 4531
subst 4363 3578 4132 4530 4532
+ 1 3604
= 3605 4534
refl 3580
law 4536
subst 4535 298 2715 3020 4537
subst 3606 4361 4133 4533 4538
subst 3606 4133 2517 4360 4539
subst 3606 2517 3607 4128 4540
subst 3606 3607 3581 3620 4541
mp 3582 3600 4542
intro 4543
+ 52 3611
+ 423 4545
+ 3601 1013
+ 403 4547
= 4546 4548
= 1 2460
subst 4550 2392 2394 308 3520
+ 3601 3611
+ 2180 4552
+ 2183 4552
= 4553 4554
+ 3575 3572
+ 2188 4556
refl 4557
law 4558
subst 4555 354 348 2187 4559
subst 4549 2394 2392 4551 4560
mp 3579 4544 4561
mp 302 3570 4562
intro 4563
mp 3569 308 4564
intro 4565
gen 4566
mp 2397 308 4567
intro 4568
dne 4569
intro 4570
imp 2411 2407
imp 2216 4572
imp 102 2418
imp 2239 4574
all 4575
imp 102 2426
imp 2257 4577
all 4578
all 4579
spec 259 299 308
spec 4580 285 4581
spec 4576 490 4582
spec 4573 316 4583
mp 2210 4584 2308
mp 315 4585 308
mp 2398 4571 4586
intro 4587
= 2336 404
imp 4589 83
all 4590
imp 4591 83
spec 4590 1 308
subst 2319 311 311 2324 308
= 1 2318
subst 4595 318 2326 2377 2375
subst 2322 2326 318 4596 2341
subst 2322 318 311 4594 4597
mp 312 4593 4598
intro 4599
mp 4592 308 4600
intro 4601
gen 4602
mp 321 308 4603
intro 4604
dne 4605
mp 315 4588 4606
intro 4607
imp 2231 2222
imp 2216 4609
imp 2249 168
imp 2239 4611
all 4612
imp 2267 168
imp 2257 4614
all 4615
all 4616
spec 283 299 308
spec 4617 285 4618
spec 4613 2 4619
spec 4610 316 4620
mp 2210 4621 2308
mp 334 4622 308
intro 4623
+ 411 1
= 4625 406
imp 4626 83
all 4627
imp 4628 83
spec 4627 1 308
* 288 51
* 290 0
+ 4631 4632
+ 2446 4633
* 290 51
* 288 0
+ 4635 4636
+ 2451 4637
= 4634 4638
+ 327 4638
+ 330 4638
= 4640 4641
+ 412 1
+ 406 1
= 4643 4644
= 412 406
imp 4645 4646
* 404 793
+ 4648 2469
s 4649
+ 4650 17
+ 4651 1
= 4652 8
= 4651 5
imp 4653 4654
all 4655
spec 40 327 308
spec 4656 330 4657
spec 4647 4638 4658
mp 4642 4659 308
intro 4660
* 338 51
* 372 0
+ 4662 4663
+ 2482 4664
+ 412 4665
= 4666 1
+ 330 4634
+ 406 4665
= 4644 4669
* 372 51
* 338 0
+ 4671 4672
+ 2496 4673
= 1 4674
refl 4634
law 4676
subst 4675 4634 4638 308 4677
refl 4641
law 4679
subst 4670 4638 4634 4678 4680
+ 406 4674
= 1 4682
= 4682 1
+ 437 440
+ 436 4685
+ 1 4686
+ 51 4687
+ 1009 4688
+ 458 3110
+ 457 4690
+ 5 4691
+ 51 4692
+ 1417 4693
= 4694 1
+ 1 443
+ 51 4696
+ 435 4697
+ 459 3110
+ 458 4699
+ 457 4700
+ 5 4701
+ 51 4702
+ 438 4703
= 4704 1
+ 435 4696
+ 51 4706
+ 438 4702
+ 51 4708
= 4709 490
spec 739 443 745
refl 4707
law 4712
subst 4710 4706 445 4711 4713
spec 752 4696 753
subst 4705 4707 446 4714 4715
+ 438 4688
+ 435 4717
+ 459 4693
+ 438 4719
= 4720 503
= 4719 1
+ 438 4687
+ 51 4723
+ 459 4692
+ 51 4725
= 4726 490
= 4725 1
+ 438 4686
+ 1 4729
+ 459 4691
+ 5 4731
= 4732 8
= 4731 1
+ 438 4685
+ 436 4735
+ 459 4690
+ 457 4737
= 4738 510
spec 792 440 801
refl 4736
law 4741
subst 4739 4735 442 4740 4742
spec 808 4685 809
subst 4734 4736 443 4743 4744
refl 4730
law 4746
subst 4733 4729 443 4745 4747
spec 742 4686 815
subst 4728 4730 4696 4748 4749
refl 4724
law 4751
subst 4727 4723 4696 4750 4752
spec 823 4687 824
subst 4722 4724 4697 4753 4754
refl 4718
law 4756
subst 4721 4717 4697 4755 4757
= 1897 3064
spec 991 438 992
spec 4759 4688 4760
subst 4695 4718 4698 4758 4761
subst 4695 4698 446 4716 4762
+ 1009 4634
+ 1417 4674
= 4765 1897
= 4674 1
+ 1511 1612
+ 1786 1619
= 4769 1
+ 1 4685
+ 51 4771
+ 436 4772
+ 5 4690
+ 51 4774
+ 457 4775
= 4776 1
+ 436 4771
+ 51 4778
+ 457 4774
+ 51 4780
= 4781 490
spec 1171 4685 1178
refl 4779
law 4784
subst 4782 4778 4687 4783 4785
spec 1225 4771 1226
subst 4777 4779 4688 4786 4787
+ 1510 1612
+ 436 4789
+ 1785 1619
+ 457 4791
= 4792 510
= 4791 1
+ 1 440
+ 51 4795
+ 437 4796
+ 5 3110
+ 51 4798
+ 458 4799
= 4800 1
+ 437 4795
+ 51 4802
+ 458 4798
+ 51 4804
= 4805 490
spec 2734 440 2735
refl 4803
law 4808
subst 4806 4802 4771 4807 4809
+ 458 490
+ 51 517
= 4811 4812
spec 1812 51 1813
spec 4813 4795 4814
subst 4801 4803 4772 4810 4815
+ 344 1612
+ 437 4817
+ 397 1619
+ 458 4819
= 4820 517
= 4819 1
+ 1 468
+ 51 4823
+ 121 4824
+ 5 477
+ 51 4826
+ 289 4827
= 4828 1
+ 121 4823
+ 51 4830
+ 289 4826
+ 51 4832
= 4833 490
= 4832 1
+ 1 520
+ 5 522
= 4837 8
refl 4836
law 4839
subst 4838 520 440 537 4840
spec 579 468 580
subst 4835 4836 4795 4841 4842
refl 4831
law 4844
subst 4834 4830 4795 4843 4845
spec 588 4823 589
subst 4829 4831 4796 4846 4847
+ 289 1612
+ 121 4849
+ 285 1619
+ 289 4851
= 4852 527
= 4851 1
+ 289 1611
+ 51 4855
+ 285 1618
+ 51 4857
= 4858 490
= 4857 1
+ 1 628
+ 5 630
= 4862 8
refl 4861
law 4864
subst 4863 628 468 643 4865
spec 533 350 683
subst 4860 4861 4823 4866 4867
refl 4856
law 4869
subst 4859 4855 4823 4868 4870
spec 691 1611 692
subst 4854 4856 4824 4871 4872
refl 4850
law 4874
subst 4853 4849 4824 4873 4875
spec 700 1612 706
subst 4822 4850 4825 4876 4877
subst 4822 4825 4796 4848 4878
refl 4818
law 4880
subst 4821 4817 4796 4879 4881
spec 1868 1612 1874
subst 4794 4818 4797 4882 4883
subst 4794 4797 4772 4816 4884
refl 4790
law 4886
subst 4793 4789 4772 4885 4887
spec 1883 1612 1884
subst 4770 4790 4773 4888 4889
subst 4770 4773 4688 4788 4890
+ 1511 4633
+ 1786 4673
= 4893 1881
= 4673 1
+ 1612 0
add0 1612
law 4897
+ 1612 4632
+ 1619 4672
= 4900 1774
= 4672 1
* 344 0
mul0 344
law 4904
= 4672 1013
refl 4632
law 4907
subst 4906 290 344 1604 4908
subst 4902 4903 0 4905 4909
refl 4899
law 4911
subst 4901 4632 0 4910 4912
+ 1 4672
= 4673 4914
= 4671 1
* 1612 51
* 1619 51
= 4918 1
* 1611 51
+ 1059 4920
* 1618 51
+ 1059 4922
= 4923 1
+ 51 4920
+ 51 4922
= 4926 490
= 4922 1
+ 52 1324
+ 1071 1327
= 4930 1
+ 1 1324
+ 5 1327
= 4933 8
refl 4932
law 4935
subst 4934 1324 350 1368 4936
= 4930 1372
refl 4929
law 4939
subst 4938 52 1 1121 4940
subst 4931 4932 1611 4937 4941
* 1618 1
+ 59 1355
= 4943 4944
spec 79 350 1129
spec 4945 51 4946
subst 4928 4929 1611 4942 4947
refl 4925
law 4949
subst 4927 4920 1611 4948 4950
+ 1 4922
= 4923 4952
refl 4921
law 4954
subst 4953 1059 51 1138 4955
subst 4924 4925 1612 4951 4956
* 1619 1
+ 55 4943
= 4958 4959
spec 1149 1611 1150
spec 4960 51 4961
subst 4919 4921 1612 4957 4962
= 4671 52
refl 4631
law 4965
subst 4964 288 1612 2163 4966
subst 4916 4917 1612 4963 4967
refl 4633
law 4969
subst 4915 4631 1612 4968 4970
subst 4895 4899 4896 4913 4971
subst 4895 4896 1612 4898 4972
refl 4892
law 4974
subst 4894 4633 1612 4973 4975
+ 1 4673
= 4674 4977
subst 4978 2446 1511 3051 4677
subst 4767 4892 4768 4976 4979
subst 4767 4768 4688 4891 4980
refl 4764
law 4982
subst 4766 4634 4688 4981 4983
+ 1 4674
= 4682 4985
refl 4668
law 4987
subst 4986 330 1009 1045 4988
subst 4684 4764 4689 4984 4989
subst 4684 4689 446 4763 4990
subst 4683 4668 446 4991 4988
+ 435 441
+ 717 4993
+ 438 4699
+ 722 4995
= 4996 1
+ 716 4993
+ 51 4998
+ 721 4995
+ 51 5000
= 5001 490
= 5000 1
+ 715 4993
+ 1 5004
+ 720 4995
+ 5 5006
= 5007 8
= 5006 1
+ 435 442
+ 436 5010
spec 1793 442 1794
+ 437 4993
+ 436 5013
+ 458 4995
+ 457 5015
= 5016 510
spec 1806 441 1814
refl 5014
law 5019
subst 5017 5013 5010 5018 5020
spec 1194 4993 1199
subst 5009 5014 5011 5021 5022
subst 5009 5011 444 5012 5023
refl 5005
law 5025
subst 5008 5004 444 5024 5026
+ 721 1
+ 5 1192
= 5028 5029
spec 22 715 1767
spec 5030 4993 5031
subst 5003 5005 445 5027 5032
refl 4999
law 5034
subst 5002 4998 445 5033 5035
+ 51 5028
= 1006 5037
spec 1211 716 1212
spec 5038 4993 5039
subst 4997 4999 446 5036 5040
+ 717 4638
+ 722 4665
= 5043 1006
= 4665 1
+ 714 344
+ 719 397
= 5047 1
+ 450 344
+ 435 5049
+ 460 397
+ 438 5051
= 5052 503
= 5051 1
+ 350 344
+ 438 5055
+ 391 397
+ 459 5057
= 5058 524
= 5057 1
+ 106 1707
+ 121 1709
= 5062 122
refl 5061
law 5064
subst 5063 1707 439 1726 5065
spec 957 344 963
subst 5060 5061 440 5066 5067
refl 5056
law 5069
subst 5059 5055 440 5068 5070
spec 972 344 978
subst 5054 5056 441 5071 5072
refl 5050
law 5074
subst 5053 5049 441 5073 5075
spec 987 344 993
subst 5048 5050 4993 5076 5077
+ 714 4637
+ 719 4664
= 5080 985
= 4664 1
+ 344 0
add0 344
law 5084
+ 344 4636
+ 397 4663
= 5087 698
= 4663 1
* 1612 0
mul0 1612
law 5091
= 4663 1013
refl 4636
law 5094
subst 5093 288 1612 2163 5095
subst 5089 5090 0 5092 5096
refl 5086
law 5098
subst 5088 4636 0 5097 5099
+ 1 4663
= 4664 5101
= 4662 1
= 4662 52
refl 4635
law 5105
subst 5104 290 344 1604 5106
subst 5103 1972 344 2010 5107
refl 4637
law 5109
subst 5102 4635 344 5108 5110
subst 5082 5086 5083 5100 5111
subst 5082 5083 344 5085 5112
refl 5079
law 5114
subst 5081 4637 344 5113 5115
+ 1 4664
= 4665 5117
refl 4638
law 5119
subst 5118 2451 714 3429 5120
subst 5045 5079 5046 5116 5121
subst 5045 5046 4993 5078 5122
refl 5042
law 5124
subst 5044 4638 4993 5123 5125
+ 1 4665
= 4666 5127
refl 4640
law 5129
subst 5128 327 717 1288 5130
subst 4667 5042 4994 5126 5131
subst 4667 4994 446 5041 5132
subst 4667 446 4668 4992 5133
subst 4667 4668 4641 4681 5134
mp 4642 4661 5135
intro 5136
+ 52 4672
+ 2496 5138
+ 4662 1013
+ 2482 5140
= 5139 5141
= 1 372
subst 5143 288 290 308 2161
+ 4662 4672
+ 3539 5145
+ 3542 5145
= 5146 5147
+ 4635 4632
+ 3545 5149
refl 5150
law 5151
subst 5148 354 348 2187 5152
subst 5142 290 288 5144 5153
mp 4639 5137 5154
mp 331 4630 5155
intro 5156
mp 4629 308 5157
intro 5158
gen 5159
mp 293 308 5160
intro 5161
dne 5162
mp 334 4624 5163
mp 322 4608 5164
intro 5165
mp 306 3564 5166
intro 5167
intro 5168
intro 5169
gen 5170
gen 5171
gen 5172
gen 5173
gen 5174
gen 5175
gen 5176
gen 5177
intro 5178
= 17 1
imp 5180 83
= 240 5
imp 5182 83
all 5183
imp 5184 83
imp 5181 5185
imp 115 5186
spec 192 5 308
spec 5187 1 5188
mp 102 5189 308
* 106 289
+ 5191 245
s 5192
+ 5193 1
= 5194 5
imp 5195 83
all 5196
imp 5197 83
= 246 1
imp 5199 83
imp 5198 5200
spec 171 228 308
spec 5201 231 5202
mp 272 5203 308
* 1 121
+ 5205 226
+ 248 229
= 5206 5207
= 1 17
refl 5
law 5210
subst 5209 5 1 308 5211
+ 229 227
refl 5213
law 5214
subst 5208 1 5 5212 5215
mp 232 5204 5216
intro 5217
mp 169 5190 5218
intro 5219
s 121
+ 5221 1
= 5222 289
imp 5223 83
all 5224
imp 5225 83
+ 5191 248
+ 5227 1
* 5 289
* 106 121
+ 5229 5230
= 5228 5231
imp 5232 83
all 5233
imp 5234 83
imp 5235 115
imp 5226 5236
s 289
+ 5238 1
= 5239 285
imp 5240 83
all 5241
imp 5242 83
* 17 285
+ 5244 5229
+ 5245 1
* 5 285
* 17 289
+ 5247 5248
= 5246 5249
imp 5250 83
all 5251
imp 5252 83
imp 5253 102
imp 5243 5254
all 5255
= 240 299
imp 5257 83
all 5258
imp 5259 83
+ 437 226
+ 5261 1
+ 435 249
= 5262 5263
imp 5264 83
all 5265
imp 5266 83
imp 5267 102
imp 5260 5268
all 5269
all 5270
spec 265 106 308
spec 5271 17 5272
spec 5256 5 5273
spec 5237 1 5274
mp 244 5275 308
= 247 267
imp 5277 83
all 5278
imp 5279 83
+ 5192 1
= 5281 5193
imp 5282 83
all 5283
imp 5284 83
= 5281 5
imp 5286 83
all 5287
imp 5288 83
imp 5198 5289
imp 5285 5290
* 121 285
+ 5292 5191
+ 5293 1
= 5294 17
imp 5295 83
all 5296
imp 5297 83
= 5294 5
imp 5299 83
all 5300
imp 5301 83
imp 102 5302
imp 5298 5303
all 5304
s 228
spec 119 228 308
spec 5305 5306 5307
spec 5291 231 5308
spec 96 228 308
mp 5280 5309 5310
mp 272 5311 308
mp 254 5276 5312
mp 102 5220 5313
intro 5314
intro 5315
gen 5316
gen 5317
gen 5318
gen 5319
mp 284 5179 5320
intro 5321
imp 232 83
imp 5200 5198
imp 5289 5324
spec 192 228 308
spec 5325 231 5326
mp 254 5327 308
imp 5185 5181
spec 171 5 308
spec 5329 1 5330
mp 168 5331 308
= 121 106
imp 5333 83
+ 245 229
+ 5205 249
= 5335 5336
imp 5337 5180
imp 5334 5338
= 289 121
imp 5340 83
+ 5229 5205
* 1 289
+ 5343 248
= 5342 5344
imp 5345 98
imp 5341 5346
all 5347
= 285 17
imp 5349 83
+ 5247 227
* 1 285
+ 5352 230
= 5351 5353
imp 5354 98
imp 5350 5355
all 5356
all 5357
spec 237 106 308
spec 5358 17 5359
spec 5348 5 5360
spec 5339 1 5361
mp 225 5362 308
mp 232 5363 308
mp 98 5332 5364
intro 5365
mp 5323 5328 5366
intro 5367
imp 115 5235
imp 5226 5369
imp 102 5253
imp 5243 5371
all 5372
imp 102 5267
imp 5260 5374
all 5375
all 5376
spec 259 106 308
spec 5377 17 5378
spec 5373 5 5379
spec 5370 1 5380
mp 244 5381 308
= 25 150
imp 5383 83
all 5384
imp 5385 83
= 107 239
imp 5387 83
all 5388
imp 5389 83
imp 5185 115
imp 5390 5391
= 122 17
imp 5393 83
all 5394
imp 5395 83
= 122 5
imp 5397 83
all 5398
imp 5399 83
imp 102 5400
imp 5396 5401
all 5402
spec 119 5 308
spec 5403 6 5404
spec 5392 1 5405
spec 96 5 308
mp 5386 5406 5407
mp 168 5408 308
mp 102 5382 5409
mp 254 5368 5410
intro 5411
= 17 106
= 5222 5
imp 5414 83
all 5415
imp 5416 83
= 106 1
imp 5418 83
imp 5417 5419
spec 171 17 308
spec 5420 106 5421
mp 244 5422 308
= 1 121
refl 106
law 5425
subst 5424 106 17 308 5426
mp 5413 5423 5427
intro 5428
mp 225 5412 5429
intro 5430
intro 5431
gen 5432
gen 5433
gen 5434
gen 5435
mp 278 5322 5436
intro 5437
+ 106 175
= 5439 121
+ 249 226
+ 202 5441
= 5442 246
+ 203 5441
= 5444 250
+ 5230 245
+ 213 5446
+ 5447 1
+ 215 5446
= 5448 5449
imp 5450 83
all 5451
imp 5452 83
* 121 6
+ 5454 1
= 5455 213
imp 5456 83
all 5457
imp 5458 83
imp 5459 126
* 289 6
+ 5461 1
= 5462 215
imp 5463 83
all 5464
imp 5465 83
= 527 17
imp 5467 83
all 5468
imp 5469 83
imp 5466 5470
all 5471
spec 222 17 308
spec 5472 5 5473
spec 5460 1 5474
mp 219 5475 308
intro 5476
* 121 150
+ 5478 5
+ 5479 1
* 106 150
+ 5481 5
= 5480 5482
imp 5483 83
all 5484
imp 5485 83
+ 5478 1
= 5487 5481
imp 5488 83
all 5489
imp 5490 83
imp 5486 5491
* 289 239
+ 5493 5
+ 5494 1
= 5495 18
imp 5496 83
all 5497
imp 5498 83
+ 5493 1
= 5500 17
imp 5501 83
all 5502
imp 5503 83
imp 5499 5504
all 5505
spec 148 202 308
spec 5506 203 5507
spec 5492 5441 5508
mp 5453 5509 308
mp 219 5477 5510
intro 5511
* 121 289
+ 5513 5191
+ 5481 5514
= 8 5515
imp 5516 83
all 5517
imp 5518 83
= 1 5447
refl 5442
law 5521
subst 5520 5442 246 308 5522
= 1 5449
refl 5444
law 5525
subst 5524 5444 250 308 5526
subst 5302 250 5444 5527 308
subst 5519 246 5442 5523 5528
mp 5453 5512 5529
intro 5530
+ 70 5230
= 5449 5532
= 1 289
+ 121 6
= 1 5535
refl 5439
law 5537
subst 5536 5439 121 308 5538
refl 121
law 5540
subst 5534 121 5439 5539 5541
= 5449 1
+ 226 249
+ 5 5544
+ 64 5545
* 5 5439
+ 5547 249
* 17 5535
+ 5549 5230
= 1 5550
= 5550 1
+ 5 226
+ 64 5553
+ 5554 249
+ 17 245
+ 230 5556
+ 5557 5230
= 5558 1
+ 5553 249
+ 64 5560
+ 5556 5230
+ 230 5562
+ 230 1
= 5563 5564
+ 5556 1
+ 245 1
+ 17 5567
= 5566 5568
+ 106 8
= 141 5570
all 5571
spec 23 5 308
spec 5572 226 5573
spec 5569 249 5574
refl 5561
law 5576
subst 5565 5560 5545 5575 5577
+ 5557 1
+ 230 5566
= 5579 5580
+ 249 5
+ 5582 1
+ 249 8
= 5583 5584
all 5585
spec 23 64 308
spec 5586 5553 5587
spec 5581 249 5588
subst 5559 5561 5546 5578 5589
+ 1 5230
= 5550 5591
= 5549 1
+ 1 106
+ 51 5594
* 5 5595
+ 5 121
+ 51 5597
* 17 5598
= 5599 1
+ 64 226
+ 5 5601
+ 17 5564
+ 230 25
= 5603 5604
+ 5 107
= 5570 5606
all 5607
spec 34 5 308
spec 5608 64 5609
spec 5605 226 5610
* 5 5594
+ 1071 5612
* 17 51
* 17 5597
+ 5614 5615
= 5616 1
+ 5 5612
+ 17 5615
= 5619 25
= 5615 1
+ 59 226
+ 69 245
+ 1 245
= 5623 5624
= 70 227
spec 66 5 308
spec 5626 1 5627
refl 5622
law 5629
subst 5625 59 64 5628 5630
* 106 8
* 106 1
+ 129 5633
= 5632 5634
all 5635
spec 74 5 308
spec 5636 1 5637
spec 72 106 5638
subst 5621 5622 5601 5631 5639
refl 5618
law 5641
subst 5620 5612 5601 5640 5642
+ 1 5615
= 5616 5644
spec 53 5 308
refl 5613
law 5647
subst 5645 1071 5 5646 5648
subst 5617 5618 5602 5643 5649
* 17 490
+ 5614 70
= 5651 5652
spec 5636 51 5637
spec 5653 5594 5654
subst 5600 5613 5602 5650 5655
subst 5600 5602 5554 5611 5656
= 5549 70
= 5535 1
+ 106 490
+ 121 309
= 5661 1
+ 51 107
+ 121 5
+ 51 5664
= 5665 490
= 122 3010
spec 15 106 308
spec 5667 1 5668
refl 5663
law 5670
subst 5666 107 5594 5669 5671
spec 891 1 892
subst 5662 5663 5595 5672 5673
= 5535 122
= 6 1
+ 1 51
spec 15 1 308
spec 14 51 5678
= 1 2347
= 2347 1
+ 1 0
s 5682
= 2353 175
add0 1
law 5685
refl 5683
law 5687
subst 5684 5682 1 5686 5688
addS 1 0
law 5690
subst 5681 5683 175 5689 5691
refl 5677
law 5693
subst 5680 5677 175 5692 5694
subst 5676 5677 490 5679 5695
subst 5675 175 490 5696 5538
subst 5659 5660 5595 5674 5697
refl 5547
law 5699
subst 5658 5439 5595 5698 5700
subst 5593 5596 5554 5657 5701
refl 5548
law 5703
subst 5592 5547 5554 5702 5704
subst 5552 5555 5546 5590 5705
subst 5551 5548 5546 5706 5704
+ 64 5
+ 5708 5544
+ 230 17
+ 5710 1
= 5711 5604
spec 5586 5 5587
spec 5712 5544 5713
+ 5708 5441
+ 5710 5446
= 5716 5711
+ 5230 1
= 5718 5591
spec 15 249 308
spec 5719 226 5720
refl 5715
law 5722
subst 5717 5441 5544 5721 5723
+ 1 5446
= 5449 5725
= 215 1
* 5 490
* 17 309
= 5729 1
+ 5 64
spec 2330 64 2331
+ 1071 59
+ 5614 69
= 5734 1
+ 5 59
+ 17 69
= 5737 25
refl 5736
law 5739
subst 5738 59 64 5628 5740
+ 1 69
= 5734 5742
refl 5733
law 5744
subst 5743 1071 5 5646 5745
subst 5735 5736 5731 5741 5746
spec 5653 1 5654
subst 5730 5733 5731 5747 5748
subst 5730 5731 5708 5732 5749
= 215 70
refl 203
law 5752
subst 5751 175 490 5696 5753
subst 5727 5728 5708 5750 5754
subst 5726 203 5708 5755 5526
subst 5543 5715 5709 5724 5756
subst 5543 5709 5546 5714 5757
subst 5543 5546 5548 5707 5758
subst 5533 5439 121 5542 5759
mp 5445 5531 5760
intro 5761
+ 5633 245
= 5447 5763
= 5447 1
+ 17 249
+ 226 5766
+ 227 5767
* 17 5439
+ 5769 226
* 106 5535
+ 5771 245
= 1 5772
= 5772 1
+ 227 5766
+ 5775 226
+ 106 5230
+ 226 5777
+ 5778 245
= 5779 1
+ 5766 226
+ 227 5781
+ 5777 245
+ 226 5783
+ 226 1
= 5784 5785
= 5783 1
+ 17 5544
+ 106 5567
+ 245 107
= 5789 5790
all 882
spec 34 17 308
spec 5792 226 5793
spec 5791 249 5794
+ 17 5441
+ 106 5446
= 5797 107
refl 5796
law 5799
subst 5798 5441 5544 5721 5800
+ 5777 1
+ 106 5718
= 5802 5803
+ 5664 1
= 5805 880
all 5806
spec 23 17 308
spec 5807 249 5808
spec 5804 226 5809
subst 5787 5796 5788 5801 5810
subst 5787 5788 5767 5795 5811
refl 5782
law 5813
subst 5786 5781 5767 5812 5814
+ 5778 1
+ 226 5802
= 5816 5817
+ 245 5
+ 5819 1
+ 245 8
= 5820 5821
all 5822
spec 23 227 308
spec 5823 5766 5824
spec 5818 226 5825
subst 5780 5782 5768 5815 5826
= 5772 5624
= 5771 1
* 17 5595
* 106 5598
= 5831 1
+ 227 249
+ 17 5833
+ 106 5785
+ 226 107
= 5835 5836
spec 5792 227 5793
spec 5837 249 5838
* 17 5594
+ 5614 5840
* 106 5597
+ 1334 5842
= 5843 1
+ 17 5840
+ 106 5842
= 5846 107
= 5842 1
+ 70 249
+ 129 5230
= 5850 5591
= 5633 229
spec 66 17 308
spec 5852 1 5853
refl 5849
law 5855
subst 5851 70 227 5854 5856
* 121 8
* 121 5
+ 5859 1356
= 5858 5860
all 5861
spec 74 17 308
spec 5862 1 5863
spec 5635 106 5864
subst 5848 5849 5833 5857 5865
refl 5845
law 5867
subst 5847 5840 5833 5866 5868
+ 1 5842
= 5843 5870
spec 53 17 308
refl 5841
law 5873
subst 5871 5614 17 5872 5874
subst 5844 5845 5834 5869 5875
* 106 490
+ 1334 5633
= 5877 5878
spec 5862 51 5863
spec 5879 5594 5880
subst 5832 5841 5834 5876 5881
subst 5832 5834 5775 5839 5882
= 5771 5633
refl 5769
law 5885
subst 5884 5439 5595 5698 5886
subst 5829 5830 5775 5883 5887
refl 5770
law 5889
subst 5828 5769 5775 5888 5890
subst 5774 5776 5768 5827 5891
subst 5773 5770 5768 5892 5890
+ 227 17
+ 5894 5544
+ 226 106
+ 245 5230
+ 5896 5897
= 5898 1
+ 227 5788
+ 106 5897
+ 226 5901
= 5902 5785
refl 5900
law 5904
subst 5903 5788 5767 5795 5905
+ 5896 1
= 5907 5836
spec 5823 17 5824
spec 5908 5544 5909
subst 5899 5900 5768 5906 5910
+ 5894 5441
+ 5896 5446
= 5913 5907
refl 5912
law 5915
subst 5914 5441 5544 5721 5916
= 5447 5725
= 213 1
* 106 309
= 5920 1
+ 17 227
= 107 5594
spec 15 17 308
spec 5923 227 5924
+ 1334 129
= 5926 1
+ 17 70
+ 106 129
= 5929 107
refl 5928
law 5931
subst 5930 70 227 5854 5932
+ 1 129
= 5926 5934
refl 5652
law 5936
subst 5935 5614 17 5872 5937
subst 5927 5928 5922 5933 5938
spec 5879 1 5880
subst 5921 5652 5922 5939 5940
subst 5921 5922 5894 5925 5941
= 213 5633
refl 202
law 5944
subst 5943 175 490 5696 5945
subst 5919 5651 5894 5942 5946
subst 5918 202 5894 5947 5522
subst 5765 5912 5895 5917 5948
subst 5765 5895 5768 5911 5949
subst 5765 5768 5770 5893 5950
subst 5764 5439 121 5542 5951
mp 5443 5762 5952
intro 5953
+ 5221 5
= 1 5955
= 5955 1
+ 2466 1
+ 51 121
+ 5959 5
= 5960 1
+ 5959 1
= 5962 890
spec 1211 106 1212
spec 5963 1 5964
subst 5961 5663 5595 5672 5965
= 5955 13
= 5221 1
+ 106 51
spec 5667 51 5668
+ 121 51
= 1 5971
= 5971 1
+ 106 0
s 5974
+ 121 0
s 5976
= 5977 175
add0 106
law 5979
refl 5975
law 5981
subst 5978 5974 106 5980 5982
addS 106 0
law 5984
subst 5973 5975 239 5983 5985
refl 5969
law 5987
subst 5972 5969 239 5986 5988
subst 5968 5969 2466 5970 5989
refl 240
law 5991
subst 5967 239 2466 5990 5992
subst 5957 5958 5595 5966 5993
subst 5956 240 5595 5994 5992
subst 5659 5595 240 5995 5698
subst 5659 240 121 308 5996
mp 5440 5954 5997
mp 111 308 5998
intro 5999
gen 6000
mp 243 308 6001
intro 6002
dne 6003
intro 6004
intro 6005
gen 6006
gen 6007
gen 6008
gen 6009
mp 266 5438 6010
intro 6011
+ 5248 5230
= 5281 6013
imp 6014 83
all 6015
imp 6016 83
* 106 285
+ 6018 5513
= 5294 6019
imp 6020 83
all 6021
imp 6022 83
* 1 6
+ 5192 6024
= 6025 6013
spec 6021 6024 308
+ 1356 5191
* 5 150
+ 6028 6029
+ 5633 5513
= 6030 6031
= 1 285
+ 289 150
= 1 6034
refl 5535
law 6036
subst 6035 5535 289 308 6037
refl 289
law 6039
subst 6033 289 5535 6038 6040
* 121 6034
+ 6042 5343
+ 6043 6029
* 1 6034
+ 6045 5513
= 6044 6046
= 1 106
= 1 5664
refl 107
law 6050
subst 6049 107 17 308 6051
refl 17
law 6053
subst 6048 17 107 6052 6054
* 5664 289
+ 6042 6056
+ 6057 6029
= 6058 1
+ 5230 5230
+ 106 6060
+ 226 6061
+ 5205 6062
+ 64 6063
+ 1 6064
* 107 5535
+ 6066 5230
* 5664 6034
+ 6068 5513
= 1 6069
= 6069 1
+ 5205 5778
+ 64 6072
+ 1 6073
+ 6074 5230
+ 121 5513
+ 245 6076
+ 5229 6077
+ 230 6078
+ 5 6079
+ 6080 5513
= 6081 1
+ 6073 5230
+ 1 6083
+ 6079 5513
+ 5 6085
= 6086 8
= 6085 1
+ 6072 5230
+ 64 6089
+ 6078 5513
+ 230 6091
= 6092 5564
= 6091 1
+ 5778 5230
+ 5205 6095
+ 6077 5513
+ 5229 6097
+ 5229 1
= 6098 6099
= 6097 1
+ 5777 5230
+ 226 6102
+ 6076 5513
+ 245 6104
= 6105 5567
+ 6076 1
+ 5513 1
+ 121 6108
= 6107 6109
spec 961 5230 962
spec 6110 5230 6111
refl 6103
law 6113
subst 6106 6102 6061 6112 6114
+ 6077 1
+ 245 6107
= 6116 6117
+ 5191 5
+ 6119 1
+ 5191 8
= 6120 6121
all 6122
spec 23 226 308
spec 6123 5777 6124
spec 6118 5230 6125
subst 6101 6103 6062 6115 6126
refl 6096
law 6128
subst 6100 6095 6062 6127 6129
+ 6078 1
+ 5229 6116
= 6131 6132
+ 5244 5
+ 6134 1
+ 5244 8
= 6135 6136
all 6137
spec 23 5205 308
spec 6138 5778 6139
spec 6133 5230 6140
subst 6094 6096 6063 6130 6141
refl 6090
law 6143
subst 6093 6089 6063 6142 6144
+ 6079 1
+ 230 6131
= 6146 6147
spec 5586 6072 5587
spec 6148 5230 6149
subst 6088 6090 6064 6145 6150
refl 6084
law 6152
subst 6087 6083 6064 6151 6153
+ 6080 1
+ 5 6146
= 6155 6156
spec 22 6073 1767
spec 6157 5230 6158
subst 6082 6084 6065 6154 6159
+ 1 5513
= 6069 6161
= 6068 1
* 5594 5598
+ 17 289
+ 51 6165
* 5597 6166
= 6167 1
+ 64 5205
+ 1 6169
+ 6170 5778
+ 230 5229
+ 5 6172
+ 6173 6077
= 6174 1
+ 6169 5778
+ 1 6176
+ 6172 6077
+ 5 6178
= 6179 8
+ 6172 1
+ 230 6099
= 6181 6182
spec 5586 5205 5587
spec 6183 5778 6184
refl 6177
law 6186
subst 6180 6176 6073 6185 6187
+ 6173 1
+ 5 6181
= 6189 6190
spec 22 6169 1767
spec 6191 5778 6192
subst 6175 6177 6074 6188 6193
* 1 5598
+ 6195 5831
* 5 6166
* 121 6166
+ 6197 6198
= 6199 1
+ 6170 5831
+ 6173 6198
= 6202 6189
= 6198 1
+ 226 5230
+ 106 6205
+ 121 5567
+ 245 122
= 6207 6208
spec 864 226 865
spec 6209 5230 6210
* 121 6165
+ 1337 6212
= 6213 1
+ 121 6212
= 6215 122
= 6212 1
+ 127 5513
= 6218 6161
= 1356 5205
spec 66 106 308
spec 6220 5 6221
refl 5850
law 6223
subst 6219 129 226 6222 6224
* 121 25
+ 127 1356
= 6226 6227
* 289 8
* 289 5
+ 6230 1361
= 6229 6231
all 6232
spec 74 106 308
spec 6233 5 6234
spec 6228 121 6235
subst 6217 5850 6205 6225 6236
refl 5846
law 6238
subst 6216 5842 6205 6237 6239
+ 1 6212
= 6213 6241
refl 5843
law 6243
subst 6242 1334 106 1350 6244
subst 6214 5846 6206 6240 6245
* 121 490
+ 1337 1356
= 6247 6248
spec 6233 51 6234
spec 6249 5597 6250
subst 6204 5843 6206 6246 6251
subst 6204 6206 5778 6211 6252
refl 6201
law 6254
subst 6203 5831 5778 6253 6255
+ 1 6198
= 6199 6257
= 6197 1
* 1 5597
+ 52 6260
* 5 6165
+ 1071 6262
= 6263 1
+ 1 6260
+ 5 6262
= 6266 8
* 5 25
+ 230 59
= 6268 6269
spec 74 1 308
spec 73 5 6271
spec 6270 121 6272
refl 6265
law 6274
subst 6267 6260 6169 6273 6275
+ 1 6262
= 6263 6277
refl 6261
law 6279
subst 6278 52 1 1121 6280
subst 6264 6265 6170 6276 6281
= 5728 5733
spec 73 51 6271
spec 6283 5597 6284
subst 6259 6261 6170 6282 6285
refl 6196
law 6287
subst 6258 6195 6170 6286 6288
subst 6200 6201 6171 6256 6289
* 5597 1
+ 59 1356
= 6291 6292
spec 79 106 1129
spec 6293 5598 6294
subst 6168 6196 6171 6290 6295
subst 6168 6171 6074 6194 6296
* 5594 5535
* 5597 6034
= 6299 6291
= 6034 1
+ 289 2320
= 6302 1
+ 289 17
+ 51 6304
= 6305 490
= 527 2843
spec 15 121 308
spec 6307 5 6308
refl 5665
law 6310
subst 6306 5664 5597 6309 6311
spec 588 5 589
subst 6303 5665 5598 6312 6313
= 6034 527
= 150 1
subst 6316 2347 309 2348 2367
subst 6315 6 309 6317 6037
subst 6301 5661 5598 6314 6318
refl 6298
law 6320
subst 6300 5535 5598 6319 6321
= 6068 6045
refl 6066
law 6324
subst 6323 107 5594 5669 6325
subst 6163 6298 6164 6322 6326
subst 6163 6164 6074 6297 6327
refl 6067
law 6329
subst 6162 6066 6074 6328 6330
subst 6071 6075 6065 6160 6331
subst 6070 6067 6065 6332 6330
+ 1 64
+ 6063 6334
+ 5513 5513
+ 121 6336
+ 245 6337
+ 5229 6338
+ 5 230
+ 6339 6340
= 6341 1
+ 64 6062
+ 1 6343
+ 5205 6344
+ 230 6338
+ 5 6346
+ 5229 6347
= 6348 1
+ 5205 6343
+ 1 6350
+ 5229 6346
+ 5 6352
= 6353 8
+ 5229 5564
= 6355 6182
+ 5244 1
+ 5 6357
= 6136 6358
all 6359
spec 34 5205 308
spec 6360 64 6361
spec 6356 6062 6362
refl 6351
law 6364
subst 6354 6350 6064 6363 6365
+ 5229 8
+ 5 6099
= 6367 6368
spec 6360 1 6361
spec 6369 6343 6370
subst 6349 6351 6065 6366 6371
+ 6062 6334
+ 5205 6373
+ 6338 6340
+ 5229 6375
= 6376 6099
= 6375 1
+ 64 6061
+ 1 6379
+ 226 6380
+ 230 6337
+ 5 6382
+ 245 6383
= 6384 1
+ 226 6379
+ 1 6386
+ 245 6382
+ 5 6388
= 6389 8
+ 245 5564
+ 230 5567
= 6391 6392
+ 5191 1
+ 5 6394
= 6121 6395
all 6396
spec 34 226 308
spec 6397 64 6398
spec 6393 6061 6399
refl 6387
law 6401
subst 6390 6386 6343 6400 6402
+ 5 5567
= 5821 6404
spec 6397 1 6398
spec 6405 6379 6406
subst 6385 6387 6344 6403 6407
+ 6061 6334
+ 226 6409
+ 6337 6340
+ 245 6411
= 6412 5567
= 6411 1
+ 64 6060
+ 1 6415
+ 106 6416
+ 230 6336
+ 5 6418
+ 121 6419
= 6420 1
+ 106 6415
+ 1 6422
+ 121 6418
+ 5 6424
= 6425 8
+ 121 5564
+ 230 122
= 6427 6428
spec 864 64 865
spec 6429 6060 6430
refl 6423
law 6432
subst 6426 6422 6379 6431 6433
spec 882 6415 883
subst 6421 6423 6380 6434 6435
+ 6060 6334
+ 106 6437
+ 6336 6340
+ 121 6439
= 6440 122
= 6439 1
+ 64 5230
+ 1 6443
+ 5230 6444
+ 230 5513
+ 5 6446
+ 5513 6447
= 6448 1
+ 5230 6443
+ 1 6450
+ 5513 6446
+ 5 6452
= 6453 8
+ 5513 5564
+ 230 6108
= 6455 6456
* 289 285
+ 6458 8
+ 6458 1
+ 5 6460
= 6459 6461
all 6462
spec 34 5230 308
spec 6463 64 6464
spec 6457 5230 6465
refl 6451
law 6467
subst 6454 6450 6415 6466 6468
+ 5513 8
+ 5 6108
= 6470 6471
spec 6463 1 6464
spec 6472 6443 6473
subst 6449 6451 6416 6469 6474
+ 5230 6334
+ 5230 6476
+ 5513 6340
+ 5513 6478
= 6479 6108
= 6478 1
+ 5230 64
+ 1 6482
+ 5513 230
+ 5 6484
= 6485 8
= 6108 6161
spec 15 5230 308
spec 6487 64 6488
refl 6483
law 6490
subst 6486 6482 6443 6489 6491
spec 6472 64 6473
subst 6481 6483 6444 6492 6493
refl 6477
law 6495
subst 6480 6476 6444 6494 6496
+ 6336 1
+ 5513 6108
= 6498 6499
+ 6458 5
+ 6501 1
= 6502 6459
all 6503
spec 23 5230 308
spec 6504 5230 6505
spec 6500 6334 6506
subst 6442 6477 6445 6497 6507
subst 6442 6445 6416 6475 6508
refl 6438
law 6510
subst 6441 6437 6416 6509 6511
+ 6337 1
+ 121 6498
= 6513 6514
spec 961 6060 962
spec 6515 6334 6516
subst 6414 6438 6417 6512 6517
subst 6414 6417 6380 6436 6518
refl 6410
law 6520
subst 6413 6409 6380 6519 6521
+ 6338 1
+ 245 6513
= 6523 6524
spec 6123 6061 6124
spec 6525 6334 6526
subst 6378 6410 6381 6522 6527
subst 6378 6381 6344 6408 6528
refl 6374
law 6530
subst 6377 6373 6344 6529 6531
+ 6339 1
+ 5229 6523
= 6533 6534
spec 6138 6062 6139
spec 6535 6334 6536
subst 6342 6374 6345 6532 6537
subst 6342 6345 6065 6372 6538
+ 6063 6024
+ 6339 6029
= 6541 6533
= 6029 1
* 1 309
* 5 2320
= 6545 1
+ 52 64
+ 1071 230
+ 1 230
= 6548 6549
refl 6547
law 6551
subst 6550 52 1 1121 6552
spec 6283 5 6284
subst 6546 6547 6334 6553 6554
= 6029 59
refl 6024
law 6557
subst 6556 6 309 6317 6558
subst 6543 6544 6334 6555 6559
refl 6540
law 6561
subst 6542 6024 6334 6560 6562
+ 1 6029
= 6058 6564
* 107 121
+ 5771 6566
= 6057 1
+ 5205 5230
+ 5778 6569
+ 5229 5513
+ 6077 6571
= 6572 1
+ 5205 6061
+ 226 6574
+ 245 6099
+ 5229 5567
= 6576 6577
spec 6397 5205 6398
spec 6578 6061 6579
+ 5777 6569
+ 226 6581
+ 6076 6571
+ 245 6583
= 6584 5567
= 6583 1
+ 5205 6060
+ 106 6587
+ 121 6099
+ 5229 122
= 6589 6590
spec 864 5205 865
spec 6591 6060 6592
+ 5230 6569
+ 106 6594
+ 5513 6571
+ 121 6596
= 6597 122
+ 5513 6099
+ 5229 6108
= 6599 6600
spec 6463 5205 6464
spec 6601 5230 6602
refl 6595
law 6604
subst 6598 6594 6587 6603 6605
spec 6110 6569 6111
subst 6586 6595 6588 6606 6607
subst 6586 6588 6574 6593 6608
refl 6582
law 6610
subst 6585 6581 6574 6609 6611
spec 6118 6569 6125
subst 6573 6582 6575 6612 6613
subst 6573 6575 6063 6580 6614
+ 5778 6566
+ 6077 6056
= 6617 6116
= 6056 1
* 5594 121
spec 6293 121 6294
= 6056 5343
refl 6566
law 6623
subst 6622 107 5594 5669 6624
subst 6619 6620 6569 6621 6625
refl 6616
law 6627
subst 6618 6566 6569 6626 6628
+ 1 6056
= 6057 6630
= 6042 1
= 6042 1356
refl 5771
law 6634
subst 6633 5535 5598 6319 6635
subst 6632 5831 5778 6253 6636
refl 6567
law 6638
subst 6631 5771 5778 6637 6639
subst 6568 6616 6570 6629 6640
subst 6568 6570 6063 6615 6641
+ 6567 6024
refl 6643
law 6644
subst 6565 6567 6063 6642 6645
subst 6059 6540 6335 6563 6646
subst 6059 6335 6065 6539 6647
subst 6059 6065 6067 6333 6648
subst 6047 107 17 6055 6649
subst 6032 5535 289 6041 6650
mp 6026 6027 6651
intro 6652
mp 6023 308 6653
intro 6654
gen 6655
mp 110 308 6656
intro 6657
dne 6658
intro 6659
mp 5440 6660 5997
mp 6017 308 6661
intro 6662
gen 6663
mp 243 308 6664
intro 6665
dne 6666
intro 6667
intro 6668
gen 6669
gen 6670
gen 6671
gen 6672
mp 260 6012 6673
intro 6674
imp 126 83
= 107 121
imp 6677 83
all 6678
imp 6679 83
imp 5413 83
+ 227 226
+ 230 229
= 6682 6683
spec 180 1 308
mp 174 6685 308
+ 121 175
= 6687 289
* 106 175
+ 6689 5897
+ 202 5897
= 6690 6691
= 6689 202
* 121 175
= 6694 6689
imp 6695 5333
* 289 175
= 6697 203
= 289 5
imp 6698 6699
all 6700
spec 211 106 308
spec 6701 17 6702
spec 6696 1 6703
= 5455 214
= 5454 213
imp 6705 6706
* 289 150
+ 6708 1
= 6709 8
= 6708 5
imp 6710 6711
all 6712
spec 40 6689 308
spec 6713 202 6714
spec 6707 5897 6715
mp 6692 6716 308
mp 6693 6704 6717
intro 6718
+ 5191 5513
+ 5454 6720
= 6721 1
* 106 6687
+ 245 6723
+ 289 6
* 121 6725
+ 5191 6726
= 6727 1
* 17 6687
+ 5230 6729
* 106 6725
+ 5513 6731
= 6732 1
+ 17 5897
+ 227 6734
+ 213 6720
= 1 6736
= 6736 1
+ 5894 5897
spec 5908 5897 5909
+ 1 6720
= 6736 6741
refl 6691
law 6743
subst 6742 202 5894 5947 6744
subst 6738 6739 6735 6740 6745
subst 6737 6691 6735 6746 6744
+ 227 5556
+ 5230 6748
+ 106 5191
+ 226 6750
+ 5513 6751
= 6752 1
+ 5230 5556
+ 227 6754
+ 5513 6750
+ 226 6756
= 6757 5785
= 6756 1
+ 17 5446
+ 106 5514
= 6761 107
spec 6487 245 6488
refl 6760
law 6764
subst 6762 5446 5897 6763 6765
+ 5513 107
+ 106 6108
= 6767 6768
spec 6463 17 6464
spec 6769 245 6770
subst 6759 6760 6734 6766 6771
refl 6755
law 6773
subst 6758 6754 6734 6772 6774
+ 5513 5785
+ 226 6108
= 6776 6777
spec 6463 227 6464
spec 6778 5556 6779
subst 6753 6755 6735 6775 6780
= 6732 6108
= 6731 1
+ 51 3010
* 17 6784
+ 5 289
+ 51 6786
* 106 6787
= 6788 1
+ 227 245
+ 17 6790
spec 5837 245 5838
* 17 3010
+ 5614 6793
* 106 6786
+ 1334 6795
= 6796 1
+ 17 6793
+ 106 6795
= 6799 107
= 6795 1
+ 70 245
+ 129 5191
+ 1 5191
= 6803 6804
refl 6802
law 6806
subst 6805 70 227 5854 6807
spec 5635 121 5864
subst 6801 6802 6790 6808 6809
refl 6798
law 6811
subst 6800 6793 6790 6810 6812
+ 1 6795
= 6796 6814
refl 6794
law 6816
subst 6815 5614 17 5872 6817
subst 6797 6798 6791 6813 6818
spec 5879 3010 5880
subst 6789 6794 6791 6819 6820
subst 6789 6791 6748 6792 6821
= 6731 5633
= 6725 1
+ 289 309
= 6825 1
+ 51 958
= 6827 490
spec 6307 1 6308
refl 890
law 6830
subst 6828 122 3010 6829 6831
spec 588 1 589
subst 6826 890 6784 6832 6833
= 6725 527
refl 6687
law 6836
subst 6835 175 490 5696 6837
subst 6824 889 6784 6834 6838
refl 6729
law 6840
subst 6823 6687 6784 6839 6841
subst 6783 6785 6748 6822 6842
refl 6730
law 6844
subst 6782 6729 6748 6843 6845
subst 6733 6749 6735 6781 6846
subst 6733 6735 6691 6747 6847
+ 5191 1356
+ 5513 5633
= 6849 6850
= 1 6725
subst 6852 6687 289 308 6837
subst 6851 289 6687 6853 308
subst 6728 6730 6691 6848 6854
+ 245 5777
+ 229 6856
= 1 6727
+ 229 5777
+ 245 6859
+ 248 1
+ 5191 6861
+ 248 6394
= 6862 6863
+ 5292 8
+ 5292 1
+ 5 6866
= 6865 6867
all 6868
spec 34 245 308
spec 6869 229 6870
spec 6864 5777 6871
= 6727 6394
= 6726 1
* 106 6784
* 121 6787
= 6876 1
+ 229 5230
+ 106 6878
+ 121 6861
+ 248 122
= 6880 6881
spec 864 229 865
spec 6882 5230 6883
* 106 3010
+ 1334 6885
* 121 6786
+ 1337 6887
= 6888 1
+ 106 6885
+ 121 6887
= 6891 122
= 6887 1
+ 5633 5230
+ 5859 5513
= 6895 6161
spec 6220 1 6221
refl 6894
law 6898
subst 6896 5633 229 6897 6899
spec 6233 1 6234
spec 5861 121 6901
subst 6893 6894 6878 6900 6902
refl 6890
law 6904
subst 6892 6885 6878 6903 6905
+ 1 6887
= 6888 6907
refl 6886
law 6909
subst 6908 1334 106 1350 6910
subst 6889 6890 6879 6906 6911
spec 6249 3010 6250
subst 6877 6886 6879 6912 6913
subst 6877 6879 6859 6884 6914
= 6726 1356
refl 6723
law 6917
subst 6916 6687 6784 6839 6918
subst 6874 6875 6859 6915 6919
refl 6724
law 6921
subst 6873 6723 6859 6920 6922
subst 6728 6860 6857 6872 6923
subst 6858 6724 6857 6924 6922
+ 229 106
+ 6926 5897
+ 248 121
+ 6928 6720
= 6929 1
+ 229 5901
+ 121 6720
+ 248 6932
= 6933 6861
+ 121 6394
+ 5191 122
= 6935 6936
spec 864 245 865
spec 6937 5230 6938
refl 6931
law 6940
subst 6934 5901 6856 6939 6941
+ 6928 1
= 6943 6881
+ 5248 5
+ 6945 1
+ 5248 8
= 6946 6947
all 6948
spec 23 229 308
spec 6949 106 6950
spec 6944 5897 6951
subst 6930 6931 6857 6942 6952
= 6721 6741
= 5454 1
* 121 309
= 6956 1
+ 106 229
spec 5667 229 5668
+ 1337 5859
= 6960 1
+ 106 5633
+ 121 5859
= 6963 122
refl 6962
law 6965
subst 6964 5633 229 6897 6966
+ 1 5859
= 6960 6968
refl 5878
law 6970
subst 6969 1334 106 1350 6971
subst 6961 6962 6958 6967 6972
spec 6249 1 6250
subst 6957 5878 6958 6973 6974
subst 6957 6958 6926 6959 6975
= 5454 1356
refl 6689
law 6978
subst 6977 175 490 5696 6979
subst 6955 5877 6926 6976 6980
refl 6690
law 6982
subst 6954 6689 6926 6981 6983
subst 6722 6927 6857 6953 6984
subst 6722 6857 6724 6925 6985
subst 6722 6724 6691 6855 6986
mp 6692 6719 6987
intro 6988
= 527 285
= 1 6
subst 5209 5 175 308 5211
refl 175
law 6993
subst 6991 175 5 6992 6994
subst 6990 5 175 6995 308
mp 6688 6989 6996
mp 224 308 6997
intro 6998
gen 6999
mp 178 6686 7000
intro 7001
dne 7002
intro 7003
= 106 121
= 121 1
= 121 122
= 1 5
refl 1
law 7009
subst 7008 1 0 308 7010
= 1 5976
refl 5974
law 7013
subst 7012 5974 106 5980 7014
subst 7007 0 1 7011 7015
subst 7006 107 121 308 7016
mp 7005 308 7017
intro 7018
mp 174 7004 7019
mp 37 308 7020
intro 7021
gen 7022
mp 6679 308 7023
intro 7024
dne 7025
intro 7026
+ 226 245
= 7028 1
+ 249 248
= 1 7030
+ 249 1
+ 1 249
= 7032 7033
spec 15 230 308
spec 7034 229 7035
refl 6683
law 7037
subst 7031 6683 231 7036 7038
subst 5199 231 6683 7039 308
= 1 246
= 5567 5624
spec 15 226 308
spec 7042 227 7043
refl 228
law 7045
subst 7041 228 6682 7044 7046
subst 7029 228 6683 7040 7047
mp 6684 7027 7048
intro 7049
subst 6048 17 106 308 6054
mp 224 308 7051
intro 7052
mp 6681 7050 7053
intro 7054
= 527 5
imp 7056 83
all 7057
imp 7058 83
imp 7059 83
= 8 289
imp 7061 83
all 7062
imp 7063 83
imp 7060 7064
spec 188 106 308
spec 7065 17 7066
mp 6676 7067 308
mp 6680 7055 7068
mp 98 308 7069
intro 7070
+ 289 175
= 7072 121
+ 5191 5248
+ 202 7074
+ 6689 7074
= 7075 7076
= 202 6689
= 6689 6694
imp 7079 7005
= 6694 203
= 121 5
imp 7081 7082
all 7083
spec 211 17 308
spec 7084 106 7085
spec 7080 1 7086
= 214 5455
= 213 5454
imp 7088 7089
= 5487 8
= 5478 5
imp 7091 7092
all 7093
spec 40 202 308
spec 7094 6689 7095
spec 7090 7074 7096
mp 7077 7097 308
mp 7078 7087 7098
subst 6048 17 106 7099 6054
intro 7100
+ 5292 6018
+ 213 7102
= 7103 1
* 17 7072
+ 5191 7105
+ 285 6
* 106 7107
+ 5292 7108
= 7109 1
* 106 7072
+ 5248 7111
* 121 7107
+ 6018 7113
= 7114 1
+ 5248 6750
+ 229 7116
+ 5454 7102
= 1 7118
= 7118 1
+ 5248 5191
+ 6926 7121
+ 6018 5292
+ 6928 7123
= 7124 1
+ 106 7121
+ 229 7126
+ 121 7123
+ 248 7128
= 7129 6861
+ 6018 1
+ 121 7131
+ 6018 122
= 7132 7133
spec 864 5248 865
spec 7134 5191 7135
refl 7127
law 7137
subst 7130 7126 7116 7136 7138
spec 6944 7121 6951
subst 7125 7127 7117 7139 7140
+ 6926 7074
+ 6928 7102
= 7143 6943
+ 1 5292
= 6866 7145
spec 15 5191 308
spec 7146 5248 7147
refl 7142
law 7149
subst 7144 7074 7121 7148 7150
+ 1 7102
= 7118 7152
refl 7076
law 7154
subst 7153 6689 6926 6981 7155
subst 7120 7142 7122 7151 7156
subst 7120 7122 7117 7141 7157
subst 7119 7076 7117 7158 7155
+ 229 6750
+ 5248 7160
+ 6018 6861
+ 248 7131
= 7162 7163
* 121 299
+ 7165 8
+ 7165 1
+ 5 7167
= 7166 7168
all 7169
spec 34 5248 308
spec 7170 229 7171
spec 7164 6750 7172
= 7114 7131
= 7113 1
+ 51 2843
* 106 7176
+ 5 285
+ 51 7178
* 121 7179
= 7180 1
+ 229 5191
+ 106 7182
spec 6882 5191 6883
* 106 2843
+ 1334 7185
* 121 7178
+ 1337 7187
= 7188 1
+ 106 7185
+ 121 7187
= 7191 122
= 7187 1
+ 5633 5191
+ 5859 5292
= 7195 7145
refl 7194
law 7197
subst 7196 5633 229 6897 7198
spec 5861 289 6901
subst 7193 7194 7182 7199 7200
refl 7190
law 7202
subst 7192 7185 7182 7201 7203
+ 1 7187
= 7188 7205
refl 7186
law 7207
subst 7206 1334 106 1350 7208
subst 7189 7190 7183 7204 7209
spec 6249 2843 6250
subst 7181 7186 7183 7210 7211
subst 7181 7183 7160 7184 7212
= 7113 1356
= 7107 1
+ 285 309
= 7216 1
+ 51 701
= 7218 490
spec 1550 1 1551
refl 587
law 7221
subst 7219 527 2843 7220 7222
spec 691 1 692
subst 7217 587 7176 7223 7224
= 7107 531
refl 7072
law 7227
subst 7226 175 490 5696 7228
subst 7215 586 7176 7225 7229
refl 7111
law 7231
subst 7214 7072 7176 7230 7232
subst 7175 7177 7160 7213 7233
refl 7112
law 7235
subst 7174 7111 7160 7234 7236
subst 7115 7161 7117 7173 7237
subst 7115 7117 7076 7159 7238
+ 5292 5633
+ 6018 1356
= 7240 7241
= 1 7107
subst 7243 7072 121 308 7228
subst 7242 121 7072 7244 308
subst 7110 7112 7076 7239 7245
+ 17 7121
+ 227 7247
= 1 7109
+ 17 5248
+ 227 7250
+ 5191 7251
+ 106 6018
+ 226 7253
+ 5292 7254
= 7255 1
+ 5191 7250
+ 227 7257
+ 5292 7253
+ 226 7259
= 7260 5785
= 7259 1
+ 17 7074
+ 106 7102
= 7264 107
refl 7263
law 7266
subst 7265 7074 7121 7148 7267
+ 5292 107
+ 106 6866
= 7269 7270
* 289 299
+ 7272 8
+ 7272 1
+ 5 7274
= 7273 7275
all 7276
spec 34 5191 308
spec 7277 17 7278
spec 7271 5248 7279
subst 7262 7263 7247 7268 7280
refl 7258
law 7282
subst 7261 7257 7247 7281 7283
+ 5292 5785
+ 226 6866
= 7285 7286
spec 7277 227 7278
spec 7287 7250 7288
subst 7256 7258 7248 7284 7289
= 7109 6866
= 7108 1
* 17 7176
* 106 7179
= 7294 1
+ 227 5248
+ 17 7296
spec 5837 5248 5838
* 17 2843
+ 5614 7299
* 106 7178
+ 1334 7301
= 7302 1
+ 17 7299
+ 106 7301
= 7305 107
= 7301 1
+ 70 5248
+ 129 6018
+ 1 6018
= 7309 7310
refl 7308
law 7312
subst 7311 70 227 5854 7313
spec 5635 289 5864
subst 7307 7308 7296 7314 7315
refl 7304
law 7317
subst 7306 7299 7296 7316 7318
+ 1 7301
= 7302 7320
refl 7300
law 7322
subst 7321 5614 17 5872 7323
subst 7303 7304 7297 7319 7324
spec 5879 2843 5880
subst 7295 7300 7297 7325 7326
subst 7295 7297 7251 7298 7327
= 7108 5633
refl 7105
law 7330
subst 7329 7072 7176 7230 7331
subst 7292 7293 7251 7328 7332
refl 7106
law 7334
subst 7291 7105 7251 7333 7335
subst 7110 7252 7248 7290 7336
subst 7249 7106 7248 7337 7335
+ 5894 7121
spec 5908 7121 5909
+ 5894 7074
+ 5896 7102
= 7342 5907
refl 7341
law 7344
subst 7343 7074 7121 7148 7345
= 7103 7152
refl 7075
law 7348
subst 7347 202 5894 5947 7349
subst 7104 7341 7339 7346 7350
subst 7104 7339 7248 7340 7351
subst 7104 7248 7106 7338 7352
subst 7104 7106 7076 7246 7353
mp 7077 7101 7354
intro 7355
= 531 289
subst 7357 5 175 6995 308
mp 7073 7356 7358
mp 224 308 7359
intro 7360
gen 7361
mp 178 6686 7362
intro 7363
dne 7364
intro 7365
= 289 1
= 289 527
+ 289 0
= 1 7369
add0 121
law 7371
refl 5976
law 7373
subst 7370 5976 121 7372 7374
subst 7368 0 1 7011 7375
subst 7367 122 106 308 7376
mp 5333 308 7377
intro 7378
mp 174 7366 7379
mp 37 308 7380
intro 7381
gen 7382
mp 125 308 7383
intro 7384
dne 7385
mp 98 308 7386
intro 7387
mp 6676 7071 7388
intro 7389
dne 7390
intro 7391
intro 7392
gen 7393
gen 7394
gen 7395
gen 7396
mp 238 6675 7397
intro 7398
imp 111 83
imp 5418 5400
spec 104 17 308
spec 7401 5 7402
imp 6693 224
spec 7084 5 7085
spec 7404 1 7405
+ 215 1
= 7407 213
imp 7408 83
all 7409
imp 7410 83
= 5487 5
imp 7412 83
all 7413
imp 7414 83
= 8 5478
imp 7416 83
all 7417
imp 7418 83
imp 7419 5919
imp 7415 7420
spec 196 202 308
spec 7421 203 7422
mp 219 7423 308
= 7 6
imp 7425 83
all 7426
imp 7427 83
= 25 106
imp 7429 83
all 7430
imp 7431 83
+ 5481 1
= 7433 5859
imp 7434 83
all 7435
imp 7436 83
imp 168 7437
imp 6680 7438
= 122 289
imp 7440 83
all 7441
imp 7442 83
= 128 6230
imp 7444 83
all 7445
imp 7446 83
imp 102 7447
imp 7443 7448
all 7449
= 527 106
imp 7451 83
all 7452
imp 7453 83
* 289 17
+ 7455 1
= 7456 129
imp 7457 83
all 7458
imp 7459 83
imp 102 7460
imp 7454 7461
all 7462
all 7463
spec 138 5 308
spec 7464 17 7465
spec 7450 175 7466
spec 7439 175 7467
imp 5400 83
= 8 121
imp 7470 83
all 7471
imp 7472 83
imp 7469 7473
spec 188 17 308
spec 7474 5 7475
mp 7400 7476 308
mp 7432 7468 7477
spec 86 175 308
mp 7428 7478 7479
mp 7411 7424 7480
mp 204 7406 7481
mp 37 7403 7482
mp 111 308 7483
intro 7484
mp 111 308 308
intro 7486
mp 7400 7485 7487
intro 7488
dne 7489
intro 7490
gen 7491
gen 7492
gen 7493
mp 223 7399 7494
intro 7495
= 203 202
imp 7078 5413
imp 6680 7498
= 6689 203
= 106 5
imp 7500 7501
imp 5396 7502
all 7503
spec 208 5 308
spec 7504 17 7505
spec 7499 1 7506
mp 7432 7507 7477
= 1 213
subst 7509 202 203 308 5945
mp 7497 7508 7510
subst 5209 5 17 7511 5211
mp 37 308 7512
intro 7513
imp 126 7404
imp 5470 7083
all 7516
spec 208 17 308
spec 7517 5 7518
spec 7515 1 7519
mp 111 7520 308
mp 204 7521 308
mp 37 308 7522
intro 7523
mp 7400 7514 7524
intro 7525
dne 7526
intro 7527
gen 7528
gen 7529
gen 7530
mp 212 7496 7531
intro 7532
= 6024 0
subst 7006 107 17 308 7016
intro 7535
+ 64 1
= 7537 0
= 5564 0
imp 7539 173
spec 200 64 308
spec 7540 1 7541
+ 230 5
= 7543 1
= 1 6029
mulS 1 5
law 7546
subst 7545 6024 7537 7547 6558
subst 7544 6024 0 308 7548
mp 7538 7542 7549
mp 173 7536 7550
intro 7551
+ 213 6024
+ 213 0
= 7553 7554
= 6564 5682
= 6029 0
imp 7556 7557
* 17 239
+ 1 7559
= 7560 13
= 7559 5
imp 7561 7562
all 7563
spec 46 6024 308
spec 7564 0 7565
spec 7558 213 7566
+ 5478 6029
= 7568 1
* 107 6
* 5664 150
= 7571 1
= 5481 1
+ 5478 0
= 1 7574
add0 213
law 7576
refl 7554
law 7578
subst 7575 7554 213 7577 7579
= 1 5478
refl 213
law 7582
subst 7581 213 215 308 7583
subst 7573 213 7554 7580 7584
* 1 150
= 7571 7586
refl 7570
law 7588
subst 7587 107 17 308 7589
subst 7572 215 7554 7585 7590
+ 64 5896
+ 1 7592
= 1 7571
* 5594 309
* 5597 2320
= 7596 1
+ 6334 5896
+ 6340 1
+ 5 5564
= 7599 7600
spec 22 64 1767
spec 7601 5896 7602
+ 6544 5920
* 121 2320
+ 6545 7605
= 7606 1
+ 6334 5920
+ 6340 7605
= 7609 7599
= 7605 1
+ 106 226
spec 5667 226 5668
+ 1337 127
= 7614 1
+ 121 127
= 7616 122
refl 5929
law 7618
subst 7617 129 226 6222 7619
+ 1 127
= 7614 7621
refl 5926
law 7623
subst 7622 1334 106 1350 7624
subst 7615 5929 7612 7620 7625
spec 6249 5 6250
subst 7611 5926 7612 7626 7627
subst 7611 7612 5896 7613 7628
refl 7608
law 7630
subst 7610 5920 5896 7629 7631
+ 1 7605
= 7606 7633
refl 7604
law 7635
subst 7634 6544 6334 6555 7636
subst 7607 7608 7598 7632 7637
spec 6293 309 6294
subst 7597 7604 7598 7638 7639
subst 7597 7598 7593 7603 7640
* 5594 6
* 5597 150
= 7643 6291
refl 7642
law 7645
subst 7644 6 309 6317 7646
subst 7587 107 5594 5669 7589
subst 7572 7642 7595 7647 7648
subst 7572 7595 7593 7641 7649
subst 7594 7570 7593 7650 7589
+ 5896 6334
+ 245 121
+ 7653 6340
= 7654 1
+ 64 106
+ 1 7656
+ 226 7657
+ 230 121
+ 5 7659
+ 245 7660
= 7661 1
+ 226 7656
+ 1 7663
+ 245 7659
+ 5 7665
= 7666 8
spec 6393 106 6399
refl 7664
law 7669
subst 7667 7663 7592 7668 7670
spec 6405 7656 6406
subst 7662 7664 7593 7671 7672
+ 106 6334
+ 226 7674
+ 121 6340
+ 245 7676
= 7677 5567
= 7676 1
+ 106 64
+ 1 7680
+ 121 230
+ 5 7682
= 7683 8
spec 5667 64 5668
refl 7681
law 7686
subst 7684 7680 7656 7685 7687
spec 882 64 883
subst 7679 7681 7657 7688 7689
refl 7675
law 7691
subst 7678 7674 7657 7690 7692
+ 7653 1
= 7694 6208
spec 6123 106 6124
spec 7695 6334 7696
subst 7655 7675 7658 7693 7697
subst 7655 7658 7593 7673 7698
+ 5896 6024
+ 7653 6029
= 7701 7694
refl 7700
law 7703
subst 7702 6024 6334 6560 7704
= 7568 6564
= 5478 1
= 5478 1356
subst 7708 6 309 6317 7583
subst 7707 5920 5896 7629 7709
refl 7553
law 7711
subst 7706 213 5896 7710 7712
subst 7569 7700 7652 7705 7713
subst 7569 7652 7593 7699 7714
subst 7569 7593 7570 7651 7715
subst 7569 7570 7554 7591 7716
mp 7555 7567 7717
mp 7534 7552 7718
mp 224 308 7719
intro 7720
gen 7721
mp 110 308 7722
intro 7723
dne 7724
intro 7725
intro 7726
gen 7727
gen 7728
gen 7729
mp 209 7533 7730
intro 7731
+ 5 175
= 7733 0
= 175 0
imp 7734 7735
imp 199 7736
all 7737
= 5682 0
= 0 0
imp 7739 7740
ind 199
refl 0
law 7743
intro 7744
mp 7741 7742 7745
= 9 0
nz 8
law 7748
s 18
= 7750 1
+ 17 6
= 1 7752
addS 5 1
law 7754
refl 7733
law 7756
subst 7753 7733 9 7755 7757
subst 7751 7733 0 308 7758
mp 7747 7749 7759
intro 7760
dne 7761
intro 7762
intro 7763
gen 7764
mp 7738 7746 7765
gen 7766
mp 201 7732 7767
intro 7768
= 151 17
imp 7770 83
all 7771
imp 7772 83
spec 163 5 308
= 240 17
imp 7775 83
all 7776
imp 7777 83
imp 102 5185
imp 7778 7779
= 5222 17
imp 7781 83
all 7782
imp 7783 83
imp 102 5417
imp 7784 7785
all 7786
spec 119 6 308
spec 7787 1 7788
spec 7780 5 7789
mp 169 5190 308
mp 168 7790 7791
mp 186 7792 308
mp 7773 7774 7793
intro 7794
dne 7795
intro 7796
intro 7797
gen 7798
gen 7799
mp 197 7769 7800
intro 7801
= 5222 106
imp 7803 83
all 7804
imp 7805 83
spec 7804 1 308
+ 121 17
= 1 7808
refl 140
law 7810
subst 7809 140 17 308 7811
subst 6048 17 140 7812 6054
= 5955 122
subst 5536 5439 5595 5698 5538
subst 5957 5595 5439 7815 5994
subst 7814 175 5 6992 7816
subst 5957 140 17 7813 7817
mp 7775 7807 7818
intro 7819
mp 7806 308 7820
intro 7821
gen 7822
mp 178 6686 7823
intro 7824
dne 7825
mp 7778 308 7826
intro 7827
= 106 107
= 1 5974
add0 17
law 7831
refl 2354
law 7833
subst 7830 2354 17 7832 7834
subst 7829 0 1 7011 7835
subst 5418 25 5 308 7836
mp 37 308 7837
intro 7838
dne 7839
mp 7778 308 7840
intro 7841
mp 174 7828 7842
intro 7843
dne 7844
mp 7778 308 7845
intro 7846
gen 7847
mp 101 308 7848
intro 7849
dne 7850
intro 7851
intro 7852
gen 7853
gen 7854
mp 193 7802 7855
intro 7856
imp 168 83
= 8 150
imp 7859 83
all 7860
imp 7861 83
imp 7858 7862
all 7863
imp 188 7864
all 7865
imp 91 83
imp 198 83
all 7868
imp 7869 83
imp 7867 7870
all 7871
ind 188
spec 91 1 308
mp 91 308 7874
intro 7875
dne 7876
intro 7877
gen 7878
mp 7872 7873 7879
= 25 239
imp 7881 83
all 7882
imp 7883 83
= 8 5221
imp 7885 83
all 7886
imp 7887 83
= 8 106
imp 7889 83
all 7890
imp 7891 83
spec 157 1 308
spec 156 17 7893
imp 115 83
spec 7474 1 308
= 5222 6
imp 7897 83
all 7898
imp 7899 83
imp 5400 7900
spec 157 17 308
spec 7901 1 7902
mp 115 7903 308
subst 5417 175 5 6992 7904
mp 7778 308 7905
intro 7906
mp 7895 7896 7907
mp 7892 7894 7908
subst 7888 175 5 6992 7909
mp 7884 308 7910
intro 7911
gen 7912
mp 178 6686 7913
intro 7914
dne 7915
mp 7862 308 7916
intro 7917
= 8 239
imp 7919 83
all 7920
imp 7921 83
spec 91 6 308
subst 7922 0 1 7011 7923
mp 7862 308 7924
intro 7925
mp 174 7918 7926
intro 7927
dne 7928
intro 7929
gen 7930
intro 7931
gen 7932
mp 7866 7880 7933
mp 189 7857 7934
intro 7935
imp 7735 83
= 6 175
imp 7938 83
all 7939
imp 7940 83
imp 7937 7941
imp 180 7942
all 7943
imp 7740 83
= 0 175
imp 7946 83
all 7947
imp 7948 83
imp 7945 7949
ind 180
mp 7740 308 7744
intro 7952
dne 7953
intro 7954
mp 7950 7951 7955
= 175 175
spec 7939 1 308
mp 7957 7958 6994
intro 7959
intro 7960
intro 7961
gen 7962
mp 7944 7956 7963
mp 181 7936 7964
intro 7965
mp 168 7790 308
spec 104 1 308
spec 103 5 7968
mp 7008 7969 5212
mp 186 7967 7970
mp 7773 7774 7971
intro 7972
intro 7973
gen 7974
gen 7975
mp 172 7966 7976
intro 7977
nz 1
law 7979
= 7733 2352
+ 1 6
= 7982 5682
= 6 0
imp 7983 7984
+ 1 150
= 7986 13
= 150 5
imp 7987 7988
all 7989
spec 46 175 308
spec 7990 0 7991
spec 7985 5 7992
= 7752 1
+ 150 5
= 7995 1
= 1 2354
refl 2352
law 7998
subst 7997 2352 5 2358 7999
subst 7996 5 2352 8000 308
= 1 7995
= 7995 13
refl 7
law 8004
subst 8003 6 309 6317 8005
subst 7996 310 2326 2341 8006
subst 8002 7 2326 8007 8005
+ 5 490
+ 17 309
= 8010 1
+ 17 490
= 8012 2337
spec 5608 51 5609
spec 8013 1 8014
subst 8011 1209 2326 2335 8015
= 7752 25
subst 8017 175 490 5696 7757
subst 7994 8009 2326 8016 8018
subst 7994 2326 7 8008 8019
subst 7994 7 2352 8001 8020
mp 7981 7993 8021
mp 7735 7980 8022
mp 83 308 8023
intro 8024
gen 8025
mp 161 308 8026
intro 8027
dne 8028
intro 8029
gen 8030
mp 164 7978 8031
intro 8032
= 240 150
imp 8034 83
all 8035
imp 8036 83
spec 8035 1 308
+ 239 5
= 8039 175
= 1 140
refl 25
law 8042
subst 8041 25 5 308 8043
subst 5209 5 25 8044 5211
= 8039 1
+ 51 42
s 25
s 140
= 1 8049
= 8049 1
+ 42 51
+ 5 106
+ 8053 51
= 8054 1
+ 1 2320
= 8009 1209
spec 34 1 308
spec 33 51 8058
spec 8057 17 8059
+ 1 2349
+ 5 5969
= 8062 8
spec 5923 51 5924
refl 8061
law 8065
subst 8063 2349 2320 8064 8066
+ 8053 1
= 8068 5606
spec 22 17 1767
spec 8069 51 8070
subst 8055 8061 8056 8067 8071
subst 8055 8056 8047 8060 8072
s 42
= 1 8054
+ 42 0
s 8076
+ 8053 0
s 8078
= 8079 175
add0 42
law 8081
refl 8077
law 8083
subst 8080 8076 42 8082 8084
addS 42 0
law 8086
subst 8055 8077 8074 8085 8087
refl 8052
law 8089
subst 8075 8052 8074 8088 8090
= 8049 175
spec 5923 1 5924
refl 8048
law 8094
subst 8092 25 42 8093 8095
subst 8051 8074 8052 8091 8096
subst 8051 8052 8047 8073 8097
subst 8050 8048 8047 8098 8095
+ 2466 5
= 8100 1
+ 51 140
= 8102 490
refl 2337
law 8104
subst 8103 25 42 8093 8105
= 5958 5663
spec 1211 17 1212
spec 8107 1 8108
subst 8101 2337 8047 8106 8109
= 8039 13
= 239 1
= 1 5969
= 5969 1
= 5975 175
refl 2355
law 8116
subst 8115 2354 17 7832 8117
addS 17 0
law 8119
subst 8114 2355 150 8118 8120
refl 2349
law 8122
subst 8113 2349 150 8121 8123
subst 8112 2349 2320 8064 8124
refl 151
law 8126
subst 8111 150 2320 8125 8127
subst 8046 2336 8047 8110 8128
subst 8046 8047 8048 8099 8129
subst 8040 25 5 8045 8130
mp 152 8038 8131
intro 8132
mp 8037 308 8133
intro 8134
gen 8135
mp 101 308 8136
intro 8137
dne 8138
intro 8139
gen 8140
gen 8141
mp 158 8033 8142
intro 8143
spec 124 1 308
+ 107 5
= 8146 18
= 5805 107
= 5664 106
imp 8148 8149
+ 6304 1
= 8151 8
= 6304 5
imp 8152 8153
all 8154
spec 40 107 308
spec 8155 17 8156
spec 8150 5 8157
+ 5664 17
= 8159 1
+ 1 8053
+ 7808 5
= 1 8162
= 8162 1
+ 17 121
+ 8165 5
= 8166 1
+ 5 5594
spec 5608 1 5609
spec 32 106 8169
+ 17 5664
= 8171 25
refl 5606
law 8173
subst 8172 107 5594 5669 8174
+ 8165 1
+ 17 122
= 8176 8177
spec 5572 106 5573
spec 8178 1 8179
subst 8167 5606 8168 8175 8180
subst 8167 8168 8161 8170 8181
= 8162 13
spec 5667 5 5668
refl 141
law 8185
subst 8183 140 8053 8184 8186
subst 8164 8068 8161 8182 8187
subst 8163 141 8161 8188 8186
+ 5594 5
+ 5597 17
= 8191 1
+ 1 140
+ 5 7808
= 8194 8
refl 8193
law 8196
subst 8195 140 8053 8184 8197
+ 5597 1
= 8199 881
spec 22 106 1767
spec 8200 5 8201
subst 8192 8193 8161 8198 8202
= 8159 42
refl 8146
law 8205
subst 8204 107 5594 5669 8206
subst 8160 8190 8161 8203 8207
subst 8160 8161 141 8189 8208
subst 8160 141 18 308 8209
mp 8147 8158 8210
mp 108 8145 8211
intro 8212
mp 126 308 8213
intro 8214
gen 8215
mp 144 308 8216
intro 8217
dne 8218
intro 8219
gen 8220
gen 8221
gen 8222
mp 149 8144 8223
intro 8224
* 289 106
+ 8226 1
= 8227 127
imp 8228 83
all 8229
imp 8230 83
* 285 121
+ 8232 1
= 8233 8226
imp 8234 83
all 8235
imp 8236 83
+ 226 1356
+ 8226 8238
= 8239 127
spec 8235 8238 308
+ 245 64
+ 8232 8242
= 8243 229
+ 285 17
= 1 8245
refl 958
law 8247
subst 8246 958 121 308 8248
subst 5534 121 958 8249 5541
* 8245 5
+ 245 8251
+ 8232 8252
* 8245 1
= 8253 8254
= 8253 1
+ 226 5191
+ 5343 8257
+ 64 8258
* 958 107
* 8245 5664
= 1 8261
= 8261 1
* 6786 5594
+ 17 285
* 8265 5597
= 8266 1
+ 5343 5191
+ 5601 8268
+ 230 245
+ 5247 5292
+ 8270 8271
= 8272 1
+ 226 8268
+ 64 8274
+ 245 8271
+ 230 8276
= 8277 5564
+ 5247 1
+ 245 8279
+ 5247 5567
= 8280 8281
spec 6397 5343 6398
spec 8282 5191 8283
refl 8275
law 8285
subst 8278 8274 8258 8284 8286
+ 8270 1
= 8288 6392
spec 5586 226 5587
spec 8289 8268 8290
subst 8273 8275 8259 8287 8291
* 289 5594
+ 5612 8293
* 285 5597
+ 5615 8295
= 8296 1
+ 5601 8293
+ 8270 8295
= 8299 8288
= 8295 1
+ 1361 8226
* 285 5
+ 8303 8232
= 8304 1
+ 5343 8226
+ 5247 8232
= 8307 8279
= 2000 5352
spec 66 289 308
spec 8309 106 8310
refl 8306
law 8312
subst 8308 8226 5191 8311 8313
+ 1 8232
= 8304 8315
spec 8309 1 8310
refl 8302
law 8318
subst 8316 1361 5343 8317 8319
subst 8305 8306 8268 8314 8320
* 285 8
+ 8303 2000
= 8322 8323
* 299 8
+ 352 1357
= 8325 8326
all 8327
spec 74 289 308
spec 8328 1 8329
spec 8324 106 8330
subst 8301 8302 8268 8321 8331
refl 8298
law 8333
subst 8300 8293 8268 8332 8334
+ 1 8295
= 8296 8336
refl 8294
law 8338
subst 8337 5612 5601 5640 8339
subst 8297 8298 8269 8335 8340
* 8265 1
+ 70 2000
= 8342 8343
* 140 1
+ 5633 59
= 8345 8346
all 8347
spec 80 5 308
spec 8348 289 8349
spec 8344 5594 8350
subst 8267 8294 8269 8341 8351
subst 8267 8269 8259 8292 8352
* 6786 107
* 8265 5664
= 8355 8342
refl 8354
law 8357
subst 8356 107 5594 5669 8358
* 1 5664
= 8261 8360
spec 1550 5 1551
refl 8260
law 8363
subst 8361 958 6786 8362 8364
subst 8263 8354 8264 8359 8365
subst 8263 8264 8259 8353 8366
subst 8262 8260 8259 8367 8364
+ 5343 226
+ 64 8369
+ 5191 8370
+ 5247 245
+ 230 8372
+ 5292 8373
= 8374 1
+ 5191 8369
+ 64 8376
+ 5292 8372
+ 230 8378
= 8379 5564
= 8378 1
+ 5191 226
+ 5343 8382
+ 5292 245
+ 5247 8384
= 8385 8279
spec 7146 226 7147
refl 8383
law 8388
subst 8386 8382 8257 8387 8389
+ 5292 8279
+ 5247 6866
= 8391 8392
spec 7277 5343 7278
spec 8393 226 8394
subst 8381 8383 8258 8390 8395
refl 8377
law 8397
subst 8380 8376 8258 8396 8398
+ 5292 5564
+ 230 6866
= 8400 8401
spec 7277 64 7278
spec 8402 8369 8403
subst 8375 8377 8259 8399 8404
+ 226 1360
+ 5191 8406
+ 5292 8252
= 8408 6866
= 8252 1
+ 64 5343
+ 226 8411
+ 230 5247
+ 245 8413
= 8414 1
+ 226 5343
+ 64 8416
+ 245 5247
+ 230 8418
= 8419 5564
spec 7042 5343 7043
refl 8417
law 8422
subst 8420 8416 8369 8421 8423
spec 6393 5343 6399
subst 8415 8417 8370 8424 8425
= 8252 5567
= 8251 1
* 6786 1
* 8265 5
= 8430 1
+ 59 1361
+ 69 8303
= 8433 1
+ 64 1361
+ 230 8303
= 8436 5564
refl 8435
law 8438
subst 8437 1361 5343 8317 8439
+ 1 8303
= 8433 8441
refl 8432
law 8443
subst 8442 59 64 5628 8444
subst 8434 8435 8411 8440 8445
spec 8344 1 8350
subst 8431 8432 8411 8446 8447
= 8251 64
refl 1360
law 8450
subst 8449 958 6786 8362 8451
subst 8428 8429 8411 8448 8452
refl 8406
law 8454
subst 8427 1360 8411 8453 8455
subst 8410 8412 8370 8426 8456
refl 8407
law 8458
subst 8409 8406 8370 8457 8459
+ 1 8252
= 8253 8461
+ 8226 8406
refl 8463
law 8464
subst 8462 8226 5191 8311 8465
subst 8256 8407 8371 8460 8466
subst 8256 8371 8259 8405 8467
subst 8256 8259 8260 8368 8468
subst 8255 107 17 6055 8469
subst 8244 958 121 8250 8470
mp 8240 8241 8471
intro 8472
mp 8237 308 8473
intro 8474
gen 8475
mp 110 308 8476
intro 8477
dne 8478
mp 8231 308 8479
intro 8480
gen 8481
mp 125 308 8482
intro 8483
dne 8484
intro 8485
intro 8486
gen 8487
gen 8488
gen 8489
gen 8490
mp 139 8225 8491
intro 8492
= 880 17
spec 7452 8 308
+ 289 18
= 8496 1
= 8496 13
= 1 6304
refl 5664
law 8500
subst 8499 5664 106 308 8501
subst 5424 106 5664 8502 5426
+ 1 5597
+ 6304 5
= 1 8505
= 8505 1
+ 6165 5
= 8508 1
+ 5 3010
spec 32 121 8169
+ 17 958
= 8512 25
refl 881
law 8514
subst 8513 122 3010 6829 8515
+ 6165 1
+ 17 527
= 8517 8518
spec 5572 121 5573
spec 8519 1 8520
subst 8509 881 8510 8516 8521
subst 8509 8510 8504 8511 8522
= 8505 13
refl 5805
law 8525
subst 8524 5664 5597 6309 8526
subst 8507 8199 8504 8523 8527
subst 8506 5805 8504 8528 8526
+ 121 13
+ 5 17
+ 289 8531
= 8532 1
+ 1 5664
+ 5 6304
= 8535 8
refl 8534
law 8537
subst 8536 5664 5597 6309 8538
spec 579 5 580
subst 8533 8534 8504 8539 8540
= 8496 527
refl 880
law 8543
subst 8542 8 13 2332 8544
subst 8497 8530 8504 8541 8545
subst 8497 8504 5805 8529 8546
subst 8498 5664 106 8503 8547
subst 8497 107 17 6055 8548
mp 8494 8495 8549
intro 8550
mp 7454 308 8551
intro 8552
gen 8553
mp 110 308 8554
intro 8555
dne 8556
mp 5396 308 8557
intro 8558
gen 8559
mp 110 308 8560
intro 8561
dne 8562
intro 8563
intro 8564
gen 8565
gen 8566
gen 8567
mp 120 8493 8568
intro 8569
= 2352 1
spec 100 0 308
= 2354 1
subst 8573 5 1 308 2358
mp 8571 8572 8574
intro 8575
intro 8576
gen 8577
gen 8578
mp 105 8570 8579
intro 8580
= 5677 175
spec 94 51 308
subst 6991 175 490 5696 6994
subst 5681 490 175 8584 5679
mp 8582 8583 8585
intro 8586
gen 8587
mp 97 8581 8588
intro 8589
spec 89 1 308
spec 3 1 308
mp 3 8591 8592
intro 8593
gen 8594
mp 92 8590 8595
intro 8596
= 5682 1
spec 84 0 308
mp 8598 8599 5686
intro 8600
gen 8601
mp 87 8597 8602
intro 8603
+ 106 17
* 8605 5
= 8606 1
* 1 18
* 5 8605
= 8609 1
+ 227 64
+ 226 230
= 8612 1
+ 70 64
+ 129 230
+ 129 1
= 8615 8616
spec 66 1 308
spec 65 5 8618
refl 8614
law 8620
subst 8617 64 59 8619 8621
= 8612 6549
spec 65 17 8618
refl 8611
law 8625
subst 8623 227 70 8624 8626
subst 8613 8614 77 8622 8627
* 5 107
+ 226 59
= 8629 8630
spec 73 17 6271
spec 8631 5 8632
subst 8610 8611 77 8628 8633
* 8605 1
* 1 8605
= 8635 8636
spec 66 18 308
spec 8637 1 8638
subst 8607 8608 77 8634 8639
gen 8640
gen 8641
gen 8642
mp 81 8604 8643
intro 8644
* 17 7733
+ 69 202
= 8646 8647
imp 72 8648
all 8649
* 5 5682
* 5 0
+ 59 8652
= 8651 8653
ind 72
* 17 2352
= 8656 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 8660 8661
* 17 0
= 1 8663
mul0 5
law 8665
refl 8652
law 8667
subst 8664 8652 0 8666 8668
refl 8659
law 8670
subst 8662 0 8652 8669 8671
= 1 8660
add0 59
law 8674
subst 8673 8659 59 8675 8671
subst 8658 8659 8653 8672 8676
= 8656 70
refl 8651
law 8679
subst 8678 5682 1 5686 8680
subst 8657 59 8653 8677 8681
mp 8654 8655 8682
* 106 7752
= 8684 1
* 17 9
* 106 7750
= 8687 1
+ 68 17
* 106 18
+ 8690 106
= 8691 1
+ 71 17
* 106 17
+ 8694 129
+ 8695 106
= 8696 1
+ 70 17
+ 69 8698
+ 129 106
+ 8694 8700
+ 8694 1
= 8701 8702
mulS 17 1
law 8704
subst 7509 202 8698 8705 5945
refl 8699
law 8707
subst 8703 8698 202 8706 8708
+ 8695 1
+ 8694 8616
= 8710 8711
* 121 106
+ 8713 5
+ 8714 1
+ 8713 8
= 8715 8716
all 8717
spec 23 69 308
spec 8718 70 8719
spec 8712 17 8720
subst 8697 8699 8647 8709 8721
= 8691 5594
refl 8689
law 8724
subst 8723 68 71 308 8725
subst 8692 8693 8647 8722 8726
mulS 17 8
law 8728
subst 8688 8689 8647 8727 8729
= 8684 5633
refl 8646
law 8732
subst 8731 7733 9 7755 8733
subst 8685 8686 8647 8730 8734
intro 8735
gen 8736
mp 8650 8683 8737
gen 8738
gen 8739
mp 75 8645 8740
intro 8741
* 175 5
= 203 8743
imp 65 8744
all 8745
= 1013 48
ind 65
= 8652 1
* 0 5
= 1 8750
spec 49 1 308
refl 48
law 8753
subst 8751 48 0 8752 8754
mul0 1
law 8756
subst 8749 0 48 8755 8757
mp 8747 8748 8758
+ 59 5
+ 69 17
= 8761 1
* 6 17
= 1 8763
spec 62 1 308
spec 61 5 8765
refl 8743
law 8767
subst 8764 8743 5708 8766 8768
= 8761 42
refl 8760
law 8771
subst 8770 59 64 308 8772
subst 8762 5708 8743 8769 8773
mulS 5 1
law 8775
subst 5727 8760 8743 8774 8776
intro 8777
gen 8778
mp 8746 8759 8779
gen 8780
mp 67 8742 8781
intro 8782
* 6 175
+ 203 175
= 8784 8785
imp 61 8786
all 8787
* 175 0
+ 1013 0
= 8789 8790
ind 61
* 6 0
= 8793 1
= 0 1
+ 8652 0
= 1 8796
add0 1013
law 8798
refl 8790
law 8800
subst 8797 8790 1013 8799 8801
= 1 8652
refl 1013
law 8804
subst 8803 1013 0 8757 8805
subst 8795 1013 8790 8802 8806
mul0 175
law 8808
subst 8794 0 8790 8807 8809
mp 8791 8792 8810
* 150 6
= 8812 1
+ 58 6
* 150 5
+ 8815 150
= 8816 1
+ 60 6
+ 69 5
+ 8819 150
= 8820 1
+ 60 5
s 8822
+ 8819 17
s 8824
= 8825 1
+ 8760 1
s 8827
+ 8761 5
s 8829
= 8830 1
+ 8760 175
+ 8761 6
= 8833 7982
= 1 215
subst 8835 203 8760 8776 5753
refl 8832
law 8837
subst 8834 8760 203 8836 8838
= 1 8833
addS 8760 1
law 8841
subst 8840 8832 8828 8842 8838
subst 8831 8832 8785 8839 8843
= 8825 175
+ 8819 1
+ 8661 5
= 8846 8847
+ 8694 5
+ 8849 1
+ 8702 5
= 8850 8851
all 8852
spec 29 59 308
spec 8853 1 8854
spec 8848 5 8855
refl 8823
law 8857
subst 8845 8822 8827 8856 8858
subst 8826 8828 8785 8844 8859
addS 60 5
law 8861
subst 8821 8823 8785 8860 8862
= 8816 7986
refl 8814
law 8865
subst 8864 58 60 308 8866
subst 8817 8818 8785 8863 8867
mulS 6 1
law 8869
subst 8813 8814 8785 8868 8870
intro 8871
gen 8872
mp 8788 8811 8873
gen 8874
mp 63 8783 8875
intro 8876
* 51 175
= 8878 175
imp 56 8879
all 8880
* 51 0
= 8882 0
ind 56
mul0 51
law 8885
mp 8883 8884 8886
* 51 6
= 8888 1
+ 55 51
* 51 5
+ 8891 51
= 8892 1
+ 55 0
s 8894
+ 8891 0
s 8896
= 8897 1
s 55
s 8891
= 8900 175
refl 8899
law 8902
subst 8901 55 1 308 8903
= 8897 175
add0 55
law 8906
refl 8895
law 8908
subst 8905 8894 55 8907 8909
subst 8898 8899 175 8904 8910
addS 55 0
law 8912
subst 8893 8895 175 8911 8913
mulS 51 1
law 8915
subst 8889 8890 175 8914 8916
intro 8917
gen 8918
mp 8881 8887 8919
mp 57 8877 8920
intro 8921
= 1071 1
+ 1013 1
+ 8652 5
= 8925 1
= 8925 13
refl 8924
law 8928
subst 8927 1013 0 8757 8929
subst 8926 2 1 8592 8930
mulS 1 0
law 8932
subst 8923 8924 1 8931 8933
gen 8934
mp 54 8922 8935
intro 8936
* 0 175
= 8938 0
imp 49 8939
all 8940
* 0 0
= 8942 0
ind 49
mul0 0
law 8945
mp 8943 8944 8946
* 0 6
= 8948 1
+ 48 0
+ 8750 0
= 8951 1
add0 48
law 8953
subst 8952 48 0 308 8954
mulS 0 1
law 8956
subst 8949 8950 0 8955 8957
intro 8958
gen 8959
mp 8941 8947 8960
mp 50 8937 8961
intro 8962
= 107 25
imp 8964 224
= 122 8
imp 8966 7082
all 8967
spec 40 17 308
spec 8968 5 8969
spec 8965 1 8970
= 140 1
= 8053 1
spec 14 5 5678
subst 8973 13 8 8974 308
subst 8972 42 8 8975 8093
mp 36 8971 8976
intro 8977
gen 8978
gen 8979
gen 8980
mp 47 8963 8981
intro 8982
+ 17 175
= 8984 7733
imp 8985 37
imp 38 8986
all 8987
= 2352 5682
imp 8989 98
ind 38
subst 8573 5682 1 5686 308
subst 5180 2352 1 8992 8000
intro 8993
mp 8990 8991 8994
= 8048 9
inj 25 8
law 8997
+ 106 6
= 8999 1
subst 9000 7733 9 7755 308
= 1 8999
addS 17 1
law 9003
refl 8984
law 9005
subst 9002 8984 8048 9004 9006
subst 8051 8984 9 9001 9007
mp 8996 8998 9008
mp 36 308 9009
intro 9010
intro 9011
gen 9012
mp 8988 8995 9013
gen 9014
gen 9015
mp 41 8983 9016
intro 9017
+ 106 18
= 9019 1
+ 8605 5
= 9021 1
+ 8531 1
+ 17 106
+ 9024 1
+ 17 107
= 9025 9026
spec 5572 17 5573
spec 9027 1 9028
= 9021 13
spec 5923 5 5924
refl 19
law 9032
subst 9030 18 8531 9031 9033
subst 9022 9023 31 9029 9034
= 1 9021
+ 8605 1
+ 106 25
= 9037 9038
spec 5807 5 5808
spec 9039 1 9040
subst 9036 19 20 9041 9033
subst 9020 19 31 9035 9042
gen 9043
gen 9044
gen 9045
mp 35 9018 9046
intro 9047
+ 17 13
+ 140 17
= 1 9050
spec 5807 1 5808
spec 5571 5 9052
refl 26
law 9054
subst 9051 26 9049 9053 9055
= 9019 107
refl 20
law 9058
subst 9057 8 13 2332 9059
subst 9020 9049 26 9056 9060
subst 9022 20 26 9061 9041
gen 9062
gen 9063
gen 9064
mp 30 9048 9065
intro 9066
+ 18 175
+ 17 7733
= 9068 9069
imp 21 9070
all 9071
+ 8 0
+ 5 5682
= 9073 9074
ind 21
+ 18 0
= 9077 1
= 18 25
= 1 2352
refl 5682
law 9081
subst 9080 5682 1 5686 9082
refl 8
law 9084
subst 9079 1 5682 9083 9085
add0 8
law 9087
subst 9078 8 9074 9086 9088
mp 9075 9076 9089
+ 8605 6
= 9091 1
s 19
s 9021
= 9094 1
s 20
s 9019
= 9097 1
+ 17 9
+ 106 7750
= 9100 107
refl 9099
law 9102
subst 9101 9 7733 7758 9103
= 1 9100
addS 17 8
law 9106
subst 9105 9099 9096 9107 9103
subst 9098 9099 9069 9104 9108
= 9094 175
refl 9093
law 9111
subst 9110 19 20 308 9112
subst 9095 9096 9069 9109 9113
addS 18 1
law 9115
subst 9092 9093 9069 9114 9116
intro 9117
gen 9118
mp 9072 9090 9119
gen 9120
gen 9121
mp 24 9067 9122
intro 9123
+ 175 5
= 7733 9125
imp 14 9126
all 9127
= 5682 2
ind 14
= 1 316
refl 2
law 9132
subst 9131 2 1 8592 9133
subst 8571 1 2 9134 5686
mp 9129 9130 9135
s 13
+ 6 17
= 1 9138
spec 11 1 308
spec 10 5 9140
refl 9125
law 9142
subst 9139 9125 9137 9141 9143
= 7750 175
refl 9
law 9146
subst 9145 8 13 308 9147
subst 7751 9137 9125 9144 9148
subst 7994 9 9125 9149 7755
intro 9150
gen 9151
mp 9128 9136 9152
gen 9153
mp 16 9124 9154
intro 9155
+ 6 175
s 7733
= 9157 9158
imp 10 9159
all 9160
+ 175 0
= 9162 5683
ind 10
+ 6 0
= 9165 1
subst 7938 1 5682 9083 6994
add0 175
law 9168
subst 9166 175 5683 9167 9169
mp 9163 9164 9170
+ 150 6
= 9172 1
s 7
s 7995
= 9175 1
s 9
s 7750
= 9178 175
refl 9177
law 9180
subst 9179 9 7733 7758 9181
= 9175 175
refl 9174
law 9184
subst 9183 7 9 308 9185
subst 9176 9177 9158 9182 9186
addS 6 1
law 9188
subst 9173 9174 9158 9187 9189
intro 9190
gen 9191
mp 9161 9171 9192
gen 9193
mp 12 9156 9194
intro 9195
+ 0 175
= 9197 175
imp 3 9198
all 9199
+ 0 0
= 9201 0
ind 3
add0 0
law 9204
mp 9202 9203 9205
+ 0 6
= 9207 1
s 2
= 317 175
refl 9209
law 9211
subst 9210 2 1 308 9212
addS 0 1
law 9214
subst 9208 9209 175 9213 9215
intro 9216
gen 9217
mp 9200 9206 9218
mp 4 9196 9219"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 3 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (0 + n1)) + n8) = (0 + n0)) → False)) → False) → ((((n4 + n3) + ((n1 * n6) + (n0 * n7))) = ((n5 + n2) + ((n0 * n6) + (n1 * n7)))) → (((((∀ n8 : Nat, (((((n0 + n2) + n5) + n8) = ((n1 + n3) + n4)) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ (n2 + n5)) + n8) = (n3 + n4)) → False)) → False)) → ((((∀ n8 : Nat, ((((Nat.succ (n2 + n5)) + n8) = (n3 + n4)) → False)) → False) → ((∀ n8 : Nat, (((((n0 + n2) + n5) + n8) = ((n1 + n3) + n4)) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (0 + n1)) + n8) = (0 + n0))) → ((((n4 + n3) + ((n1 * n6) + (n0 * n7))) = ((n5 + n2) + ((n0 * n6) + (n1 * n7)))) → (((∃ n8 : Nat, ((((n0 + n2) + n5) + n8) = ((n1 + n3) + n4))) → (∃ n8 : Nat, (((Nat.succ (n2 + n5)) + n8) = (n3 + n4)))) ∧ ((∃ n8 : Nat, (((Nat.succ (n2 + n5)) + n8) = (n3 + n4))) → (∃ n8 : Nat, ((((n0 + n2) + n5) + n8) = ((n1 + n3) + n4))))))))))))))) :=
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
