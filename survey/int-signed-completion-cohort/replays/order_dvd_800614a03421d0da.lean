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
v n5
+ 0 1
v n0
+ 2 3
v n6
+ 0 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
v n3
+ 5 12
s 13
+ 14 3
v n4
+ 1 16
= 15 17
imp 18 8
all 19
imp 20 8
v n2
v n1
* 22 23
* 12 3
+ 24 25
+ 1 26
* 12 23
* 22 3
+ 28 29
+ 16 30
= 27 31
+ 1 0
+ 16 0
= 33 34
imp 32 35
imp 21 36
imp 11 37
all 38
all 39
all 40
all 41
all 42
all 43"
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
+ 0 106
s 285
+ 286 1
+ 0 121
= 287 288
imp 289 83
all 290
imp 291 83
+ 0 5
+ 293 1
+ 0 17
= 294 295
imp 296 83
all 297
imp 298 83
+ 17 0
s 300
+ 301 1
+ 5 51
= 302 303
imp 304 83
all 305
imp 306 83
+ 5 0
+ 1 0
= 308 309
v n5
* 106 1
+ 69 312
+ 311 313
* 314 51
+ 129 70
+ 121 316
* 317 0
+ 315 318
* 308 106
* 309 17
+ 320 321
+ 319 322
* 317 51
* 314 0
+ 324 325
* 309 106
* 308 17
+ 327 328
+ 326 329
= 323 330
+ 311 0
+ 332 330
+ 121 0
+ 334 330
= 333 335
v n6
+ 337 0
+ 338 1
+ 332 1
= 339 340
= 338 332
imp 341 342
v n7
+ 344 0
+ 345 1
= 346 8
= 345 5
imp 347 348
all 349
hyp
spec 40 332 351
spec 350 334 352
spec 343 330 353
mp 336 354 351
intro 355
+ 127 129
+ 311 357
* 358 51
* 106 17
* 121 5
+ 360 361
+ 337 362
* 363 0
+ 359 364
* 308 121
* 300 106
+ 366 367
+ 365 368
+ 338 369
= 370 1
+ 334 323
+ 332 369
= 340 373
* 363 51
* 358 0
+ 375 376
* 300 121
+ 378 320
+ 377 379
= 1 380
refl 323
law 382
subst 381 323 330 351 383
refl 335
law 385
subst 374 330 323 384 386
+ 121 311
+ 226 388
+ 230 389
+ 229 390
+ 227 391
+ 332 380
= 1 393
= 393 1
+ 226 311
+ 230 396
+ 229 397
+ 227 398
+ 121 399
+ 245 337
+ 249 401
+ 248 402
+ 226 403
+ 311 404
= 405 1
+ 121 398
+ 227 407
+ 311 403
+ 226 409
+ 226 1
= 410 411
= 409 1
+ 121 397
+ 229 414
+ 311 402
+ 248 416
+ 248 1
= 417 418
= 416 1
+ 121 396
+ 230 421
+ 311 401
+ 249 423
+ 249 1
= 424 425
+ 245 1
+ 311 427
+ 311 1
+ 245 429
= 428 430
+ 337 8
+ 337 1
+ 5 433
= 432 434
all 435
spec 34 121 351
spec 436 226 437
spec 431 311 438
refl 422
law 440
subst 426 421 389 439 441
+ 311 425
+ 249 429
= 443 444
spec 436 230 437
spec 445 396 446
subst 420 422 390 442 447
refl 415
law 449
subst 419 414 390 448 450
+ 311 418
+ 248 429
= 452 453
spec 436 229 437
spec 454 397 455
subst 413 415 391 451 456
refl 408
law 458
subst 412 407 391 457 459
+ 311 411
+ 226 429
= 461 462
spec 436 227 437
spec 463 398 464
subst 406 408 392 460 465
+ 121 323
+ 311 380
= 468 429
= 380 1
+ 230 311
+ 229 471
+ 227 226
+ 472 473
+ 249 337
+ 248 475
+ 226 245
+ 476 477
= 478 1
+ 227 397
+ 229 480
+ 248 411
+ 226 418
= 482 483
* 17 311
+ 485 8
+ 485 1
+ 5 487
= 486 488
all 489
spec 34 229 351
spec 490 227 491
spec 484 397 492
+ 471 473
+ 229 494
+ 475 477
+ 248 496
= 497 418
= 496 1
+ 227 396
+ 230 500
+ 249 411
+ 226 425
= 502 503
* 106 121
+ 505 8
+ 505 1
+ 5 507
= 506 508
all 509
spec 34 230 351
spec 510 227 511
spec 504 396 512
+ 311 473
+ 230 514
+ 337 477
+ 249 516
= 517 425
= 516 1
+ 311 226
+ 227 520
+ 337 245
+ 226 522
= 523 411
+ 1 337
= 433 525
spec 15 311 351
spec 526 226 527
refl 521
law 529
subst 524 520 396 528 530
+ 337 411
+ 226 433
= 532 533
+ 344 8
+ 344 1
+ 5 536
= 535 537
all 538
spec 34 311 351
spec 539 227 540
spec 534 226 541
subst 519 521 500 531 542
refl 515
law 544
subst 518 514 500 543 545
+ 475 1
+ 249 433
= 547 548
+ 505 5
+ 550 1
= 551 506
all 552
spec 23 230 351
spec 553 311 554
spec 549 473 555
subst 499 515 501 546 556
subst 499 501 480 513 557
refl 495
law 559
subst 498 494 480 558 560
+ 476 1
+ 248 547
= 562 563
+ 485 5
+ 565 1
= 566 486
all 567
spec 23 229 351
spec 568 471 569
spec 564 473 570
subst 479 495 481 561 571
subst 479 481 399 493 572
+ 472 322
+ 476 379
= 575 562
= 379 1
+ 1 245
= 427 578
spec 15 226 351
spec 579 227 580
+ 226 321
+ 245 320
= 583 427
= 320 229
add0 1
law 586
refl 321
law 588
subst 585 309 1 587 589
refl 582
law 591
subst 584 321 227 590 592
+ 1 320
= 379 594
* 1 121
= 378 596
add0 5
law 598
refl 320
law 600
subst 597 308 5 599 601
refl 322
law 603
subst 595 320 226 602 604
subst 577 582 228 593 605
subst 577 228 473 581 606
refl 574
law 608
subst 576 322 473 607 609
+ 1 379
= 380 611
= 377 1
+ 472 0
add0 472
law 615
+ 472 318
+ 476 376
= 618 562
= 376 1
+ 226 121
+ 227 621
* 622 0
mul0 622
law 624
* 1 0
= 376 626
= 358 1
+ 121 473
+ 311 477
= 630 1
+ 121 226
+ 227 632
+ 311 245
+ 226 634
= 635 411
+ 1 311
= 429 637
spec 15 121 351
spec 638 226 639
refl 633
law 641
subst 636 632 621 640 642
spec 463 226 464
subst 631 633 622 643 644
= 358 429
= 357 1
+ 226 70
+ 245 129
= 649 427
= 312 229
spec 66 17 351
spec 651 1 652
refl 648
law 654
subst 650 70 227 653 655
+ 1 129
= 357 657
* 121 1
= 659 596
spec 66 106 351
spec 660 5 661
refl 316
law 663
subst 658 129 226 662 664
subst 647 648 228 656 665
subst 647 228 473 581 666
refl 317
law 668
subst 646 316 473 667 669
subst 628 629 622 645 670
refl 318
law 672
subst 627 317 622 671 673
subst 620 623 0 625 674
refl 617
law 676
subst 619 318 0 675 677
+ 1 376
= 377 679
= 375 1
* 472 51
* 476 51
= 683 1
* 229 51
* 471 51
+ 685 686
* 248 51
* 475 51
+ 688 689
= 690 1
+ 229 686
+ 248 689
= 693 418
= 689 1
* 230 51
* 311 51
+ 696 697
* 249 51
* 337 51
+ 699 700
= 701 1
+ 230 697
+ 249 700
= 704 425
spec 53 311 351
refl 703
law 707
subst 705 697 311 706 708
+ 1 700
= 701 710
spec 53 230 351
refl 698
law 713
subst 711 696 230 712 714
subst 702 703 471 709 715
* 475 1
* 249 1
* 337 1
+ 718 719
= 717 720
* 550 1
* 505 1
+ 723 59
= 722 724
all 725
spec 80 230 351
spec 726 311 727
spec 721 51 728
subst 695 698 471 716 729
refl 692
law 731
subst 694 686 471 730 732
+ 1 689
= 690 734
spec 53 229 351
refl 687
law 737
subst 735 685 229 736 738
subst 691 692 472 733 739
* 476 1
* 248 1
+ 742 717
= 741 743
* 565 1
* 485 1
+ 746 59
= 745 747
all 748
spec 80 229 351
spec 749 471 750
spec 744 51 751
subst 684 687 472 740 752
= 375 52
= 363 1
+ 311 231
+ 337 250
= 757 1
+ 311 230
+ 229 759
+ 337 249
+ 248 761
= 762 418
spec 526 230 527
refl 760
law 765
subst 763 759 471 764 766
+ 337 418
+ 248 433
= 768 769
spec 539 229 540
spec 770 230 771
subst 758 760 472 767 772
= 363 433
= 362 1
+ 230 229
+ 1 249
= 425 777
spec 15 230 351
spec 778 229 779
+ 230 312
+ 249 361
= 782 425
spec 660 1 661
refl 781
law 785
subst 783 312 229 784 786
+ 1 361
= 362 788
spec 651 5 652
refl 313
law 791
subst 789 69 230 790 792
subst 775 781 776 787 793
subst 775 776 231 780 794
refl 314
law 796
subst 774 313 231 795 797
subst 755 756 472 773 798
refl 315
law 800
subst 754 314 472 799 801
subst 681 682 472 753 802
refl 319
law 804
subst 680 315 472 803 805
subst 613 617 614 678 806
subst 613 614 472 616 807
subst 612 319 472 808 383
subst 470 574 474 610 809
subst 470 474 399 573 810
refl 467
law 812
subst 469 323 399 811 813
+ 1 380
= 393 815
add0 121
law 817
refl 372
law 819
subst 816 334 121 818 820
subst 395 467 400 814 821
subst 395 400 392 466 822
subst 394 372 392 823 820
+ 230 621
+ 229 825
+ 227 826
+ 311 827
+ 245 311
+ 249 829
+ 248 830
+ 226 831
+ 337 832
= 833 1
+ 311 826
+ 227 835
+ 337 831
+ 226 837
= 838 411
= 837 1
+ 311 825
+ 229 841
+ 337 830
+ 248 843
= 844 418
= 843 1
+ 311 621
+ 230 847
+ 337 829
+ 249 849
= 850 425
= 849 1
+ 311 121
+ 226 853
+ 337 311
+ 245 855
= 856 427
spec 526 121 527
refl 854
law 859
subst 857 853 388 858 860
+ 337 427
+ 245 433
= 862 863
spec 539 226 540
spec 864 121 865
subst 852 854 389 861 866
refl 848
law 868
subst 851 847 389 867 869
+ 337 425
= 871 548
spec 539 230 540
spec 872 621 873
subst 846 848 390 870 874
refl 842
law 876
subst 845 841 390 875 877
spec 770 825 771
subst 840 842 391 878 879
refl 836
law 881
subst 839 835 391 880 882
spec 534 826 541
subst 834 836 392 883 884
+ 311 330
+ 337 369
= 887 433
= 369 1
+ 622 231
+ 226 829
+ 891 250
= 892 1
+ 621 231
+ 227 894
+ 829 250
+ 226 896
= 897 411
= 896 1
+ 230 121
+ 229 900
+ 226 901
+ 249 311
+ 248 903
+ 245 904
= 905 1
+ 226 900
+ 229 907
+ 245 903
+ 248 909
= 910 418
+ 245 425
+ 249 427
= 912 913
* 106 311
+ 915 8
+ 915 1
+ 5 917
= 916 918
all 919
spec 34 226 351
spec 920 230 921
spec 914 121 922
refl 908
law 924
subst 911 907 825 923 925
+ 245 418
+ 248 427
= 927 928
spec 920 229 921
spec 929 900 930
subst 906 908 826 926 931
+ 121 231
+ 226 933
+ 311 250
+ 245 935
= 936 427
= 935 1
+ 121 230
+ 229 939
+ 311 249
+ 248 941
= 942 418
spec 638 230 639
refl 940
law 945
subst 943 939 900 944 946
spec 454 230 455
subst 938 940 901 947 948
refl 934
law 950
subst 937 933 901 949 951
+ 829 1
= 953 430
+ 915 5
+ 955 1
= 956 916
all 957
spec 23 226 351
spec 958 121 959
spec 954 231 960
subst 899 934 902 952 961
subst 899 902 826 932 962
refl 895
law 964
subst 898 894 826 963 965
+ 891 1
+ 226 953
= 967 968
+ 245 5
+ 970 1
+ 245 8
= 971 972
all 973
spec 23 227 351
spec 974 621 975
spec 969 231 976
subst 893 895 827 966 977
+ 622 329
+ 891 368
= 980 967
= 368 1
+ 229 328
+ 248 367
= 984 418
= 367 229
refl 328
law 987
subst 986 308 5 599 988
refl 983
law 990
subst 985 328 230 989 991
+ 1 367
= 368 993
= 366 596
refl 327
law 996
subst 995 309 1 587 997
refl 329
law 999
subst 994 327 229 998 1000
subst 982 983 231 992 1001
refl 979
law 1003
subst 981 329 231 1002 1004
+ 1 368
= 369 1006
= 365 1
+ 622 0
add0 622
law 1010
+ 622 325
+ 891 364
= 1013 967
= 364 1
* 472 0
mul0 472
law 1017
= 364 626
refl 325
law 1020
subst 1019 314 472 799 1021
subst 1015 1016 0 1018 1022
refl 1012
law 1024
subst 1014 325 0 1023 1025
+ 1 364
= 365 1027
= 359 1
* 622 51
* 891 51
= 1031 1
* 227 51
* 621 51
+ 1033 1034
* 226 51
* 829 51
+ 1036 1037
= 1038 1
+ 227 1034
+ 226 1037
= 1041 411
= 1037 1
* 121 51
+ 1036 1044
* 245 51
+ 1046 697
= 1047 1
+ 226 1044
+ 245 697
= 1050 427
spec 53 121 351
refl 1049
law 1053
subst 1051 1044 121 1052 1054
+ 1 697
= 1047 1056
spec 53 226 351
refl 1045
law 1059
subst 1057 1036 226 1058 1060
subst 1048 1049 621 1055 1061
* 829 1
* 245 1
* 311 1
+ 1064 1065
= 1063 1066
* 955 1
* 915 1
+ 1069 59
= 1068 1070
all 1071
spec 80 226 351
spec 1072 121 1073
spec 1067 51 1074
subst 1043 1045 621 1062 1075
refl 1040
law 1077
subst 1042 1034 621 1076 1078
+ 1 1037
= 1038 1080
spec 53 227 351
refl 1035
law 1083
subst 1081 1033 227 1082 1084
subst 1039 1040 622 1079 1085
* 891 1
* 226 1
+ 1088 1063
= 1087 1089
* 970 1
+ 1064 59
= 1091 1092
all 1093
spec 80 227 351
spec 1094 621 1095
spec 1090 51 1096
subst 1032 1035 622 1086 1097
= 359 52
refl 324
law 1100
subst 1099 317 622 671 1101
subst 1029 1030 622 1098 1102
refl 326
law 1104
subst 1028 324 622 1103 1105
subst 1008 1012 1009 1026 1106
subst 1008 1009 622 1011 1107
refl 330
law 1109
subst 1007 326 622 1108 1110
subst 889 979 890 1005 1111
subst 889 890 827 978 1112
refl 886
law 1114
subst 888 330 827 1113 1115
+ 1 369
= 370 1117
add0 311
law 1119
refl 333
law 1121
subst 1118 332 311 1120 1122
subst 371 886 828 1116 1123
subst 371 828 392 885 1124
subst 371 392 372 824 1125
subst 371 372 335 387 1126
mp 336 356 1127
intro 1128
+ 596 320
+ 377 1130
+ 366 229
+ 365 1132
= 1131 1133
= 1 300
refl 308
law 1136
subst 1135 308 309 351 1137
+ 52 376
+ 366 320
+ 1139 1140
+ 359 626
+ 1142 1140
= 1141 1143
= 1 363
subst 1145 314 317 351 797
+ 324 318
+ 327 321
+ 1147 1148
refl 1149
law 1150
subst 1144 317 314 1146 1151
subst 1134 309 308 1138 1152
mp 331 1129 1153
intro 1154
= 300 308
+ 106 0
s 1157
+ 1158 1
+ 17 51
= 1159 1160
imp 1161 83
all 1162
= 1157 300
= 5 0
= 334 1
= 288 1
+ 295 5
+ 285 1
= 1169 1157
= 1 17
refl 5
law 1172
subst 1171 5 0 351 1173
+ 285 0
= 1175 1
= 1 1157
add0 17
law 1178
refl 300
law 1180
subst 1177 300 17 1179 1181
= 1175 309
spec 3 17 351
+ 295 0
refl 1185
law 1186
subst 1183 295 17 1184 1187
subst 1176 300 17 1179 1188
subst 1176 17 300 1182 1189
subst 1170 0 5 1174 1190
+ 285 17
= 1 1192
refl 1168
law 1194
subst 1193 1168 285 351 1195
subst 1167 1168 300 1191 1196
= 1 288
spec 3 106 351
refl 285
law 1200
subst 1198 285 106 1199 1201
add0 106
law 1203
subst 1166 106 285 1202 1204
subst 1166 285 300 1197 1205
intro 1206
= 13 0
spec 200 1 351
spec 199 5 1209
+ 5 17
= 1211 1
= 1 18
= 25 42
spec 15 5 351
spec 1214 1 1215
refl 8
law 1217
subst 1213 8 13 1216 1218
subst 1212 8 0 351 1219
mp 1208 1210 1220
mp 1165 1207 1221
intro 1222
* 1168 51
* 285 0
+ 1224 1225
* 1159 51
* 1160 0
+ 1227 1228
+ 1226 1229
* 285 51
* 1168 0
+ 1231 1232
* 1160 51
* 1159 0
+ 1234 1235
+ 1233 1236
= 1230 1237
+ 8 1237
+ 0 1237
= 1239 1240
= 19 2
= 18 0
imp 1242 1243
+ 106 17
+ 1245 1
= 1246 8
= 1245 5
imp 1247 1248
all 1249
spec 40 8 351
spec 1250 0 1251
spec 1244 1237 1252
mp 1241 1253 351
intro 1254
* 288 51
* 1192 0
+ 1256 1257
+ 106 51
* 1259 51
s 334
+ 1261 5
* 1262 0
+ 1260 1263
+ 1258 1264
+ 18 1265
= 1266 1
+ 0 1230
+ 0 1265
= 2 1269
* 1192 51
* 288 0
+ 1271 1272
* 1262 51
* 1259 0
+ 1274 1275
+ 1273 1276
= 1 1277
refl 1230
law 1279
subst 1278 1230 1237 351 1280
refl 1240
law 1282
subst 1270 1237 1230 1281 1283
+ 17 106
+ 5 1285
+ 1 1286
+ 51 1287
+ 0 1277
= 1 1289
= 1289 1
+ 0 1288
spec 3 1288 351
= 1289 2
= 1277 1
+ 1 106
+ 51 1296
+ 1211 1297
+ 5 121
+ 51 1299
+ 1285 1300
= 1301 1
+ 1 1285
+ 51 1303
+ 5 1304
+ 106 121
+ 5 1306
+ 51 1307
+ 17 1308
= 1309 1
+ 5 1303
+ 51 1311
+ 17 1307
+ 51 1313
+ 51 1
= 1314 1315
+ 106 8
+ 5 107
= 1317 1318
all 1319
spec 34 5 351
spec 1320 1 1321
spec 32 1285 1322
refl 1312
law 1324
subst 1316 1311 1287 1323 1325
+ 17 1315
+ 51 25
= 1327 1328
spec 1320 51 1321
spec 1329 1303 1330
subst 1310 1312 1288 1326 1331
+ 17 1297
+ 5 1333
+ 106 1300
+ 17 1335
= 1336 25
= 1335 1
+ 17 1296
+ 51 1339
+ 106 1299
+ 51 1341
= 1342 1315
+ 121 8
+ 5 122
= 1344 1345
all 1346
spec 34 17 351
spec 1347 1 1348
spec 1319 106 1349
refl 1340
law 1351
subst 1343 1339 1303 1350 1352
+ 106 1315
+ 51 107
= 1354 1355
spec 1347 51 1348
spec 1356 1296 1357
subst 1338 1340 1304 1353 1358
refl 1334
law 1360
subst 1337 1333 1304 1359 1361
+ 1285 1
+ 17 107
= 1363 1364
= 141 1317
all 1366
spec 23 5 351
spec 1367 17 1368
spec 1365 1297 1369
subst 1302 1334 1305 1362 1370
subst 1302 1305 1288 1332 1371
+ 1211 1229
+ 1285 1276
= 1374 1363
= 1276 1
+ 1297 0
add0 1297
law 1378
+ 1297 1228
+ 1300 1275
+ 1300 1
= 1381 1382
= 1275 1
+ 51 17
* 1385 0
mul0 1385
law 1387
= 1275 626
= 107 1296
spec 15 17 351
spec 1390 51 1391
refl 1228
law 1393
subst 1389 1160 1385 1392 1394
subst 1384 1386 0 1388 1395
refl 1380
law 1397
subst 1383 1228 0 1396 1398
+ 1 1275
= 1276 1400
= 1274 1
* 1297 51
* 1300 51
= 1404 1
* 51 51
* 1296 51
+ 1406 1407
* 1299 51
+ 1406 1409
= 1410 1
+ 51 1407
+ 51 1409
= 1413 1315
= 1409 1
* 106 51
+ 52 1416
* 5 51
+ 1418 1044
= 1419 1
+ 1 1416
+ 5 1044
= 1422 8
spec 53 106 351
refl 1421
law 1425
subst 1423 1416 106 1424 1426
+ 1 1044
= 1419 1428
spec 53 1 351
refl 1417
law 1431
subst 1429 52 1 1430 1432
subst 1420 1421 1296 1427 1433
* 1299 1
+ 59 659
= 1435 1436
spec 80 1 351
spec 79 106 1438
spec 1437 51 1439
subst 1415 1417 1296 1434 1440
refl 1412
law 1442
subst 1414 1407 1296 1441 1443
+ 1 1409
= 1410 1445
spec 56 51 351
refl 1408
law 1448
subst 1446 1406 51 1447 1449
subst 1411 1412 1297 1444 1450
* 1300 1
+ 55 1435
= 1452 1453
+ 51 5
* 1455 1
+ 55 59
= 1456 1457
all 1458
spec 80 51 351
spec 1459 1296 1460
spec 1454 51 1461
subst 1405 1408 1297 1451 1462
= 1274 52
= 1262 1
+ 51 106
+ 1466 1
+ 51 121
+ 1468 5
= 1469 1
+ 121 5
+ 51 1471
= 1472 1315
+ 1 121
= 122 1474
spec 15 106 351
spec 1475 1 1476
refl 1355
law 1478
subst 1473 107 1296 1477 1479
+ 1468 1
+ 51 122
= 1481 1482
+ 1455 1
+ 51 8
= 1484 1485
all 1486
spec 23 51 351
spec 1487 106 1488
spec 1483 1 1489
subst 1470 1355 1297 1480 1490
= 1262 13
= 1261 1
spec 1475 51 1476
+ 121 51
= 1 1495
= 1495 1
= 1261 175
refl 1158
law 1499
subst 1498 1157 106 1204 1500
addS 106 0
law 1502
subst 1497 1158 239 1501 1503
refl 1259
law 1505
subst 1496 1259 239 1504 1506
subst 1493 239 1259 1507 1501
subst 1493 1259 1466 1494 1508
refl 1159
law 1510
subst 1492 1158 1466 1509 1511
subst 1465 1467 1297 1491 1512
refl 1227
law 1514
subst 1464 1159 1297 1513 1515
subst 1402 1403 1297 1463 1516
refl 1229
law 1518
subst 1401 1227 1297 1517 1519
subst 1376 1380 1377 1399 1520
subst 1376 1377 1297 1379 1521
refl 1373
law 1523
subst 1375 1229 1297 1522 1524
+ 1 1276
= 1277 1526
= 1273 1
+ 1211 0
add0 1211
law 1530
+ 1211 1225
+ 1285 1272
= 1533 1363
= 1272 1
* 106 0
mul0 106
law 1537
= 1272 626
refl 1225
law 1540
subst 1539 285 106 1199 1541
subst 1535 1536 0 1538 1542
refl 1532
law 1544
subst 1534 1225 0 1543 1545
+ 1 1272
= 1273 1547
= 1271 1
* 1211 51
* 1285 51
= 1551 1
* 17 51
+ 1418 1553
+ 1553 1416
= 1555 1
+ 5 1553
+ 17 1416
= 1558 25
spec 53 17 351
refl 1557
law 1561
subst 1559 1553 17 1560 1562
= 1555 1421
spec 53 5 351
refl 1554
law 1566
subst 1564 1418 5 1565 1567
subst 1556 1557 1211 1563 1568
* 1285 1
+ 70 312
= 1570 1571
* 140 1
+ 312 59
= 1573 1574
all 1575
spec 80 5 351
spec 1576 17 1577
spec 1572 51 1578
subst 1552 1554 1211 1569 1579
= 1271 52
= 1192 1
spec 1390 5 1391
= 1192 42
subst 1584 295 17 1184 1195
subst 1582 18 1211 1583 1585
refl 1224
law 1587
subst 1581 1168 1211 1586 1588
subst 1549 1550 1211 1580 1589
refl 1226
law 1591
subst 1548 1224 1211 1590 1592
subst 1528 1532 1529 1546 1593
subst 1528 1529 1211 1531 1594
subst 1527 1226 1211 1595 1280
subst 1295 1373 1298 1525 1596
subst 1295 1298 1288 1372 1597
refl 1268
law 1599
subst 1294 1230 1288 1598 1600
subst 1291 1292 1288 1293 1601
subst 1290 1268 1288 1602 1600
+ 51 1285
+ 13 1604
+ 51 1306
+ 1211 1606
= 1607 1
+ 51 1286
+ 1 1609
+ 5 1315
= 1611 1485
spec 34 1 351
spec 33 51 1613
spec 1612 1286 1614
+ 5 1604
+ 1 1616
+ 17 1606
+ 5 1618
= 1619 8
spec 1329 1285 1330
refl 1617
law 1622
subst 1620 1616 1609 1621 1623
+ 1211 1
= 1625 31
spec 23 1 351
spec 22 5 1627
spec 1626 1604 1628
subst 1608 1617 1610 1624 1629
subst 1608 1610 1288 1615 1630
+ 13 1237
+ 1211 1265
= 1633 1625
= 1265 1
+ 106 1385
+ 121 1466
= 1637 1
+ 51 1245
+ 121 106
+ 51 1640
= 1641 1315
spec 1475 17 1476
refl 1639
law 1644
subst 1642 1245 1285 1643 1645
+ 121 1315
= 1647 1482
+ 311 8
+ 5 429
= 1649 1650
all 1651
spec 34 106 351
spec 1652 51 1653
spec 1648 17 1654
subst 1638 1639 1604 1646 1655
+ 106 1236
+ 121 1264
= 1658 122
= 1264 1
+ 1385 0
add0 1385
law 1662
+ 1385 1235
+ 1466 1263
= 1665 1467
= 1263 1
* 1297 0
mul0 1297
law 1669
= 1263 626
refl 1235
law 1672
subst 1671 1159 1297 1513 1673
subst 1667 1668 0 1670 1674
refl 1664
law 1676
subst 1666 1235 0 1675 1677
+ 1 1263
= 1264 1679
= 1260 1
* 1385 51
* 1466 51
= 1683 1
+ 1406 1553
+ 1406 1416
= 1686 1
+ 51 1553
+ 51 1416
= 1689 1315
refl 1688
law 1691
subst 1690 1553 17 1560 1692
= 1686 1421
refl 1685
law 1695
subst 1694 1406 51 1447 1696
subst 1687 1688 1385 1693 1697
* 1466 1
+ 55 312
= 1699 1700
spec 1459 17 1460
spec 1701 51 1702
subst 1684 1685 1385 1698 1703
= 1260 52
refl 1234
law 1706
subst 1705 1160 1385 1392 1707
subst 1681 1682 1385 1704 1708
refl 1236
law 1710
subst 1680 1234 1385 1709 1711
subst 1660 1664 1661 1678 1712
subst 1660 1661 1385 1663 1713
refl 1657
law 1715
subst 1659 1236 1385 1714 1716
+ 1 1264
= 1265 1718
= 1258 1
+ 106 1232
+ 121 1257
= 1722 122
= 1257 1
* 1211 0
mul0 1211
law 1726
= 1257 626
refl 1232
law 1729
subst 1728 1168 1211 1586 1730
subst 1724 1725 0 1727 1731
refl 1721
law 1733
subst 1723 1232 0 1732 1734
+ 1 1257
= 1258 1736
= 1256 1
= 1256 52
refl 1231
law 1740
subst 1739 285 106 1199 1741
subst 1738 1416 106 1424 1742
refl 1233
law 1744
subst 1737 1231 106 1743 1745
subst 1720 1721 1157 1735 1746
subst 1720 1157 106 1204 1747
refl 1237
law 1749
subst 1719 1233 106 1748 1750
subst 1635 1657 1636 1717 1751
subst 1635 1636 1604 1656 1752
refl 1632
law 1754
subst 1634 1237 1604 1753 1755
+ 1 1265
= 1266 1757
refl 1239
law 1759
subst 1758 8 13 1216 1760
subst 1267 1632 1605 1756 1761
subst 1267 1605 1288 1631 1762
subst 1267 1288 1268 1603 1763
subst 1267 1268 1240 1284 1764
mp 1241 1255 1765
intro 1766
+ 52 1275
+ 1273 1768
+ 1260 626
+ 1258 1770
= 1769 1771
= 1 1262
subst 1773 1159 1160 351 1511
+ 52 1272
+ 1260 1275
+ 1775 1776
+ 1256 626
+ 1778 1776
= 1777 1779
+ 1231 1225
+ 1234 1228
+ 1781 1782
refl 1783
law 1784
subst 1780 285 1168 1196 1785
subst 1772 1160 1159 1774 1786
mp 1238 1767 1787
mp 198 1223 1788
mp 1164 351 1789
intro 1790
gen 1791
mp 1163 351 1792
intro 1793
dne 1794
mp 1156 351 1795
intro 1796
gen 1797
mp 298 351 1798
intro 1799
dne 1800
mp 310 1155 1801
intro 1802
* 303 106
+ 378 1804
s 1805
+ 1806 1
* 303 121
+ 1808 367
= 1807 1809
imp 1810 83
all 1811
imp 1812 83
s 121
+ 1814 1
= 1815 311
imp 1816 83
all 1817
imp 1818 83
* 1157 311
+ 1820 248
s 1821
+ 1822 1
* 5 311
* 1157 121
+ 1824 1825
= 1823 1826
imp 1827 83
all 1828
imp 1829 83
= 1159 5
imp 1831 83
all 1832
imp 1833 83
imp 1830 1834
imp 1819 1835
+ 1 51
s 311
+ 1838 1
= 1839 337
imp 1840 83
all 1841
imp 1842 83
* 17 337
+ 1844 1824
s 1845
+ 1846 1
* 5 337
+ 1848 485
= 1847 1849
imp 1850 83
all 1851
imp 1852 83
imp 1853 168
imp 1843 1854
all 1855
= 240 344
imp 1857 83
all 1858
imp 1859 83
* 17 344
+ 1861 226
s 1862
+ 1863 1
* 5 344
+ 1865 249
= 1864 1866
imp 1867 83
all 1868
imp 1869 83
imp 1870 168
imp 1860 1871
all 1872
all 1873
spec 283 106 351
spec 1874 17 1875
spec 1856 308 1876
spec 1836 1837 1877
= 7 311
imp 1879 83
all 1880
imp 1881 83
= 1 106
= 1 285
refl 295
law 1885
subst 1884 295 17 1184 1886
refl 17
law 1888
subst 1883 17 295 1887 1889
s 288
+ 1891 1
= 1892 5
imp 1893 83
all 1894
imp 1895 83
= 1 121
refl 106
law 1898
subst 1897 106 285 1202 1899
subst 1896 285 106 1900 351
subst 1882 295 17 1890 1901
mp 244 1878 1902
mp 1813 1903 351
intro 1904
+ 337 106
s 1906
+ 1907 1
= 1908 853
imp 1909 83
all 1910
* 1160 121
+ 1820 1912
s 1913
+ 1914 1
* 1160 311
+ 1916 1825
= 1915 1917
imp 1918 83
all 1919
imp 1920 83
spec 1919 1 351
+ 364 359
* 1908 51
* 853 0
+ 1924 1925
+ 1923 1926
+ 376 375
* 853 51
* 1908 0
+ 1929 1930
+ 1928 1931
= 1927 1932
+ 1807 1932
+ 1809 1932
= 1934 1935
+ 1914 5
+ 1937 1
+ 1917 1
= 1938 1939
= 1937 1917
imp 1940 1941
* 334 337
* 1259 311
+ 1943 1944
s 1945
+ 1946 17
+ 1947 1
= 1948 8
= 1947 5
imp 1949 1950
all 1951
spec 40 1807 351
spec 1952 1809 1953
spec 1942 1932 1954
mp 1936 1955 351
intro 1956
* 311 106
+ 1958 127
+ 337 1959
* 1960 0
* 121 106
* 311 17
+ 1962 1963
+ 344 1964
* 1965 51
+ 1961 1966
* 855 51
+ 344 121
s 1969
+ 1970 5
* 1971 0
+ 1968 1972
+ 1967 1973
+ 1937 1974
= 1975 1
+ 1809 1927
+ 1917 1974
= 1939 1978
* 1965 0
* 1960 51
+ 1980 1981
* 1971 51
* 855 0
+ 1983 1984
+ 1982 1985
= 1 1986
refl 1927
law 1988
subst 1987 1927 1932 351 1989
refl 1935
law 1991
subst 1979 1932 1927 1990 1992
+ 311 337
+ 121 1994
+ 106 1995
+ 245 1996
+ 249 1997
+ 248 1998
+ 226 1999
+ 1 2000
+ 51 2001
+ 1917 1986
= 1 2003
= 2003 1
+ 249 121
+ 248 2006
+ 106 1994
+ 245 2008
+ 226 2009
+ 1 2010
+ 51 2011
+ 2007 2012
+ 505 311
+ 485 2014
+ 337 344
+ 121 2016
+ 915 2017
+ 245 2018
+ 5 2019
+ 51 2020
+ 2015 2021
= 2022 1
+ 226 1998
+ 1 2024
+ 51 2025
+ 248 2026
+ 311 2016
+ 121 2028
+ 915 2029
+ 505 2030
+ 245 2031
+ 5 2032
+ 51 2033
+ 485 2034
= 2035 1
+ 248 2025
+ 51 2037
+ 485 2033
+ 51 2039
= 2040 1315
= 2039 1
+ 248 2024
+ 1 2043
+ 485 2032
+ 5 2045
= 2046 8
+ 485 427
+ 245 487
= 2048 2049
* 106 337
+ 2051 8
+ 2051 1
+ 5 2053
= 2052 2054
all 2055
spec 34 248 351
spec 2056 226 2057
spec 2050 1998 2058
refl 2044
law 2060
subst 2047 2043 2000 2059 2061
spec 2056 1 2057
spec 489 2024 2063
subst 2042 2044 2001 2062 2064
refl 2038
law 2066
subst 2041 2037 2001 2065 2067
+ 485 1315
+ 51 487
= 2069 2070
spec 2056 51 2057
spec 2071 2025 2072
subst 2036 2038 2002 2068 2073
+ 2006 2012
+ 248 2075
+ 2014 2021
+ 485 2077
= 2078 487
= 2077 1
+ 226 1997
+ 1 2081
+ 51 2082
+ 249 2083
+ 245 2030
+ 5 2085
+ 51 2086
+ 505 2087
= 2088 1
+ 249 2082
+ 51 2090
+ 505 2086
+ 51 2092
= 2093 1315
= 2092 1
+ 249 2081
+ 1 2096
+ 505 2085
+ 5 2098
= 2099 8
+ 505 427
+ 245 507
= 2101 2102
* 121 311
+ 2104 8
+ 2104 1
+ 5 2106
= 2105 2107
all 2108
spec 34 249 351
spec 2109 226 2110
spec 2103 1997 2111
refl 2097
law 2113
subst 2100 2096 2024 2112 2114
spec 2109 1 2110
spec 509 2081 2116
subst 2095 2097 2025 2115 2117
refl 2091
law 2119
subst 2094 2090 2025 2118 2120
+ 505 1315
+ 51 507
= 2122 2123
spec 2109 51 2110
spec 2124 2082 2125
subst 2089 2091 2026 2121 2126
+ 121 2012
+ 249 2128
+ 311 2021
+ 505 2130
= 2131 507
= 2130 1
+ 121 2011
+ 51 2134
+ 311 2020
+ 51 2136
= 2137 1315
= 2136 1
+ 121 2010
+ 1 2140
+ 311 2019
+ 5 2142
= 2143 8
= 2142 1
+ 121 2009
+ 226 2146
+ 311 2018
+ 245 2148
= 2149 427
= 2148 1
+ 121 2008
+ 245 2152
+ 311 2017
+ 915 2154
= 2155 917
+ 311 122
+ 121 429
= 2157 2158
spec 436 106 437
spec 2159 1994 2160
refl 2153
law 2162
subst 2156 2152 1996 2161 2163
+ 311 917
+ 915 429
= 2165 2166
spec 436 245 437
spec 2167 2008 2168
subst 2151 2153 1997 2164 2169
refl 2147
law 2171
subst 2150 2146 1997 2170 2172
spec 431 2009 438
subst 2145 2147 2081 2173 2174
refl 2141
law 2176
subst 2144 2140 2081 2175 2177
spec 436 1 437
spec 1651 2010 2179
subst 2139 2141 2082 2178 2180
refl 2135
law 2182
subst 2138 2134 2082 2181 2183
+ 311 1315
+ 51 429
= 2185 2186
spec 436 51 437
spec 2187 2011 2188
subst 2133 2135 2083 2184 2189
refl 2129
law 2191
subst 2132 2128 2083 2190 2192
+ 2014 1
+ 505 429
= 2194 2195
+ 2104 5
+ 2197 1
= 2198 2105
all 2199
spec 23 249 351
spec 2200 121 2201
spec 2196 2012 2202
subst 2080 2129 2084 2193 2203
subst 2080 2084 2026 2127 2204
refl 2076
law 2206
subst 2079 2075 2026 2205 2207
+ 2015 1
+ 485 2194
= 2209 2210
+ 2051 5
+ 2212 1
= 2213 2052
all 2214
spec 23 248 351
spec 2215 2006 2216
spec 2211 2012 2217
subst 2023 2076 2027 2208 2218
subst 2023 2027 2002 2074 2219
+ 2007 1927
+ 2015 1986
= 2222 2209
= 1986 1
+ 106 337
+ 1 2225
+ 51 2226
+ 891 2227
+ 915 337
+ 245 2229
+ 121 344
+ 5 2231
+ 51 2232
+ 2230 2233
= 2234 1
+ 1 2009
+ 51 2236
+ 226 2237
+ 5 2018
+ 51 2239
+ 245 2240
= 2241 1
+ 226 2236
+ 51 2243
+ 245 2239
+ 51 2245
= 2246 1315
+ 5 427
= 972 2248
spec 920 1 921
spec 2249 2009 2250
refl 2244
law 2252
subst 2247 2243 2011 2251 2253
+ 245 1315
+ 51 427
= 2255 2256
spec 920 51 921
spec 2257 2236 2258
subst 2242 2244 2012 2254 2259
+ 829 2227
+ 226 2261
+ 2229 2233
+ 245 2263
= 2264 427
= 2263 1
+ 1 2008
+ 51 2267
+ 245 2268
+ 5 2017
+ 51 2270
+ 915 2271
= 2272 1
+ 245 2267
+ 51 2274
+ 915 2270
+ 51 2276
= 2277 1315
* 121 337
+ 2279 8
+ 2279 1
+ 5 2281
= 2280 2282
all 2283
spec 34 245 351
spec 2284 1 2285
spec 919 2008 2286
refl 2275
law 2288
subst 2278 2274 2236 2287 2289
+ 915 1315
+ 51 917
= 2291 2292
spec 2284 51 2285
spec 2293 2267 2294
subst 2273 2275 2237 2290 2295
+ 311 2227
+ 245 2297
+ 337 2233
+ 915 2299
= 2300 917
= 2299 1
+ 311 2226
+ 51 2303
+ 337 2232
+ 51 2305
= 2306 1315
= 2305 1
+ 311 2225
+ 1 2309
+ 337 2231
+ 5 2311
= 2312 8
+ 337 122
+ 121 433
= 2314 2315
spec 539 106 540
spec 2316 337 2317
refl 2310
law 2319
subst 2313 2309 2008 2318 2320
spec 539 1 540
spec 435 2225 2322
subst 2308 2310 2267 2321 2323
refl 2304
law 2325
subst 2307 2303 2267 2324 2326
+ 337 1315
+ 51 433
= 2328 2329
spec 539 51 540
spec 2330 2226 2331
subst 2302 2304 2268 2327 2332
refl 2298
law 2334
subst 2301 2297 2268 2333 2335
+ 2229 1
+ 915 433
= 2337 2338
+ 2279 5
+ 2340 1
= 2341 2280
all 2342
spec 23 245 351
spec 2343 311 2344
spec 2339 2227 2345
subst 2266 2298 2269 2336 2346
subst 2266 2269 2237 2296 2347
refl 2262
law 2349
subst 2265 2261 2237 2348 2350
+ 2230 1
+ 245 2337
= 2352 2353
spec 958 829 959
spec 2354 2227 2355
subst 2235 2262 2238 2351 2356
subst 2235 2238 2012 2260 2357
+ 891 1926
+ 2230 1985
= 2360 2352
= 1985 1
+ 2227 0
add0 2227
law 2364
+ 2227 1925
+ 2233 1984
+ 2233 1
= 2367 2368
= 1984 1
* 388 0
mul0 388
law 2372
= 1984 626
refl 1925
law 2375
subst 2374 853 388 858 2376
subst 2370 2371 0 2373 2377
refl 2366
law 2379
subst 2369 1925 0 2378 2380
+ 1 1984
= 1985 2382
= 1983 1
* 2227 51
* 2233 51
= 2386 1
* 2226 51
+ 1406 2388
* 2232 51
+ 1406 2390
= 2391 1
+ 51 2388
+ 51 2390
= 2394 1315
= 2390 1
* 2225 51
+ 52 2397
* 2231 51
+ 1418 2399
= 2400 1
+ 1 2397
+ 5 2399
= 2403 8
= 2399 1
+ 1416 700
* 344 51
+ 1044 2407
= 2408 1
+ 106 700
+ 121 2407
= 2411 122
spec 53 337 351
refl 2410
law 2414
subst 2412 700 337 2413 2415
+ 1 2407
= 2408 2417
refl 2406
law 2419
subst 2418 1416 106 1424 2420
subst 2409 2410 2225 2416 2421
* 2231 1
* 344 1
+ 659 2424
= 2423 2425
+ 311 5
* 2427 1
+ 1065 59
= 2428 2429
all 2430
spec 80 106 351
spec 2431 337 2432
spec 2426 51 2433
subst 2405 2406 2225 2422 2434
refl 2402
law 2436
subst 2404 2397 2225 2435 2437
+ 1 2399
= 2400 2439
refl 2398
law 2441
subst 2440 52 1 1430 2442
subst 2401 2402 2226 2438 2443
* 2232 1
+ 59 2423
= 2445 2446
spec 79 2225 1438
spec 2447 51 2448
subst 2396 2398 2226 2444 2449
refl 2393
law 2451
subst 2395 2388 2226 2450 2452
+ 1 2390
= 2391 2454
refl 2389
law 2456
subst 2455 1406 51 1447 2457
subst 2392 2393 2227 2453 2458
* 2233 1
+ 55 2445
= 2460 2461
spec 1459 2226 1460
spec 2462 51 2463
subst 2387 2389 2227 2459 2464
= 1983 52
= 1971 1
+ 51 2225
+ 2468 1
+ 51 2231
+ 2470 5
= 2471 1
+ 2225 1
+ 51 2473
+ 2231 5
+ 51 2475
= 2476 1315
= 2475 1
+ 106 525
spec 1652 1 1653
spec 1346 337 2480
+ 106 433
+ 344 5
+ 121 2483
= 2484 122
+ 1 344
= 536 2486
spec 15 337 351
spec 2487 1 2488
refl 2482
law 2490
subst 2485 433 525 2489 2491
+ 2231 1
+ 121 536
= 2493 2494
+ 2427 1
= 2496 1649
all 2497
spec 23 106 351
spec 2498 337 2499
spec 2495 1 2500
subst 2478 2482 2479 2492 2501
subst 2478 2479 2226 2481 2502
refl 2474
law 2504
subst 2477 2473 2226 2503 2505
+ 2470 1
+ 51 2493
= 2507 2508
spec 1487 2225 1488
spec 2509 1 2510
subst 2472 2474 2227 2506 2511
= 1971 13
= 1970 1
+ 2225 51
+ 2231 51
= 2516 1
+ 51 337
+ 106 2518
spec 1648 337 1654
+ 337 51
+ 106 2521
+ 344 51
+ 121 2523
= 2524 122
spec 2487 51 2488
refl 2522
law 2527
subst 2525 2521 2518 2526 2528
spec 2495 51 2500
subst 2517 2522 2519 2529 2530
subst 2517 2519 2468 2520 2531
s 2225
= 1 2516
+ 2225 0
s 2535
+ 2231 0
s 2537
= 2538 175
add0 2225
law 2540
refl 2536
law 2542
subst 2539 2535 2225 2541 2543
addS 2225 0
law 2545
subst 2517 2536 2533 2544 2546
refl 2515
law 2548
subst 2534 2515 2533 2547 2549
= 1970 175
spec 2487 106 2488
refl 1907
law 2553
subst 2551 1906 2225 2552 2554
subst 2514 2533 2515 2550 2555
subst 2514 2515 2468 2532 2556
refl 1908
law 2558
subst 2513 1907 2468 2557 2559
subst 2467 2469 2227 2512 2560
refl 1924
law 2562
subst 2466 1908 2227 2561 2563
subst 2384 2385 2227 2465 2564
refl 1926
law 2566
subst 2383 1924 2227 2565 2567
subst 2362 2366 2363 2381 2568
subst 2362 2363 2227 2365 2569
refl 2359
law 2571
subst 2361 1926 2227 2570 2572
+ 1 1985
= 1986 2574
= 1982 1
+ 0 891
spec 3 891 351
+ 0 359
+ 0 1981
= 2580 2
= 1981 1
* 2230 51
= 2583 1
* 2229 51
+ 1046 2585
= 2586 1
+ 245 2585
= 2588 427
= 2585 1
* 915 51
+ 2591 700
= 2592 1
+ 915 700
= 2594 917
refl 1050
law 2596
subst 2595 697 311 706 2597
= 2592 710
spec 53 245 351
refl 1047
law 2601
subst 2599 1046 245 2600 2602
subst 2593 1050 829 2598 2603
* 2229 1
+ 1069 719
= 2605 2606
* 2340 1
* 2279 1
+ 2609 59
= 2608 2610
all 2611
spec 80 245 351
spec 2612 311 2613
spec 2607 51 2614
subst 2590 1047 829 2604 2615
refl 1041
law 2617
subst 2589 1037 829 2616 2618
+ 1 2585
= 2586 2620
refl 1038
law 2622
subst 2621 1036 226 1058 2623
subst 2587 1041 891 2619 2624
* 2230 1
+ 1064 2605
= 2626 2627
spec 1072 829 1073
spec 2628 51 2629
subst 2584 1038 891 2625 2630
= 1981 52
= 1960 1
+ 245 915
+ 337 2634
= 2635 1
+ 337 915
+ 245 2637
= 2638 427
spec 526 245 527
refl 635
law 2641
subst 2639 634 829 2640 2642
spec 864 245 865
subst 2636 635 891 2643 2644
= 1960 433
= 1959 1
+ 1 915
= 917 2648
spec 15 245 351
spec 2649 226 2650
+ 915 127
= 2652 917
refl 649
law 2654
subst 2653 129 226 662 2655
+ 1 127
= 1959 2657
* 1 311
= 1065 2659
spec 66 121 351
spec 2660 17 2661
refl 357
law 2663
subst 2658 127 245 2662 2664
subst 2647 649 246 2656 2665
subst 2647 246 477 2651 2666
refl 358
law 2668
subst 2646 357 477 2667 2669
subst 2633 630 891 2645 2670
refl 359
law 2672
subst 2632 358 891 2671 2673
subst 2582 1031 891 2631 2674
refl 2579
law 2676
subst 2581 359 891 2675 2677
+ 1 1981
= 1982 2679
= 1980 1
* 476 0
mul0 476
law 2683
= 1980 626
= 1965 1
+ 485 505
+ 344 2687
= 2688 1
+ 344 505
+ 485 2690
= 2691 487
spec 2487 249 2488
refl 762
law 2694
subst 2692 761 475 2693 2695
+ 344 487
+ 485 536
= 2697 2698
v n8
+ 2700 8
+ 2700 1
+ 5 2702
= 2701 2703
all 2704
spec 34 337 351
spec 2705 248 2706
spec 2699 249 2707
subst 2689 762 476 2696 2708
= 1965 536
= 1964 1
+ 249 248
+ 1 505
= 507 2713
spec 15 249 351
spec 2714 248 2715
+ 505 1963
= 2717 507
spec 2660 5 2661
refl 782
law 2720
subst 2718 361 248 2719 2721
+ 1 1963
= 1964 2723
spec 660 17 661
refl 362
law 2726
subst 2724 360 249 2725 2727
subst 2711 782 2712 2722 2728
subst 2711 2712 250 2716 2729
refl 363
law 2731
subst 2710 362 250 2730 2732
subst 2686 757 476 2709 2733
refl 364
law 2735
subst 2685 363 476 2734 2736
subst 2681 2682 0 2684 2737
refl 1923
law 2739
subst 2680 364 0 2738 2740
subst 2576 2579 2577 2678 2741
subst 2576 2577 891 2578 2742
subst 2575 1923 891 2743 1989
subst 2224 2359 2228 2573 2744
subst 2224 2228 2012 2358 2745
refl 2221
law 2747
subst 2223 1927 2012 2746 2748
+ 1 1986
= 2003 2750
= 1917 1
+ 248 121
+ 2753 249
+ 485 311
+ 2755 505
= 2756 1
+ 121 249
+ 248 2758
+ 311 505
+ 485 2760
= 2761 487
spec 638 249 639
refl 2759
law 2764
subst 2762 2758 2006 2763 2765
+ 2755 1
+ 485 429
= 2767 2768
spec 2215 121 2216
spec 2769 249 2770
subst 2757 2759 2007 2766 2771
+ 2753 367
+ 2755 1825
= 2774 2767
= 1825 596
refl 367
law 2777
subst 2776 300 17 1179 2778
refl 2773
law 2780
subst 2775 367 249 2779 2781
+ 1 1825
= 1917 2783
= 1916 1
* 1455 121
* 1385 311
= 2787 1
+ 121 248
spec 638 248 639
* 51 121
+ 2791 248
* 51 311
+ 2793 485
+ 1 485
= 2794 2795
spec 56 121 351
refl 2792
law 2798
subst 2796 2791 121 2797 2799
* 1385 1
+ 55 70
= 2801 2802
spec 1459 5 1460
spec 2803 121 2804
subst 2788 2792 2789 2800 2805
subst 2788 2789 2753 2790 2806
= 1916 2659
spec 1214 51 1215
refl 1808
law 2810
subst 2808 303 1455 2809 2811
subst 2785 2786 2753 2807 2812
refl 1809
law 2814
subst 2784 1808 2753 2813 2815
subst 2752 2773 2754 2782 2816
subst 2752 2754 2007 2772 2817
refl 1977
law 2819
subst 2751 1809 2007 2818 2820
subst 2005 2221 2013 2749 2821
subst 2005 2013 2002 2220 2822
subst 2004 1977 2002 2823 2820
+ 245 106
+ 226 2825
+ 1 2826
+ 51 2827
+ 249 1995
+ 248 2829
+ 2828 2830
+ 915 121
+ 245 2832
+ 5 2833
+ 51 2834
+ 505 2028
+ 485 2836
+ 2835 2837
= 2838 1
+ 2827 2830
+ 51 2840
+ 2834 2837
+ 51 2842
= 2843 1315
= 2842 1
+ 2826 2830
+ 1 2846
+ 2833 2837
+ 5 2848
= 2849 8
= 2848 1
+ 2825 2830
+ 226 2852
+ 2832 2837
+ 245 2854
= 2855 427
= 2854 1
+ 249 1996
+ 248 2858
+ 245 2859
+ 505 2029
+ 485 2861
+ 915 2862
= 2863 1
+ 245 2858
+ 248 2865
+ 915 2861
+ 485 2867
= 2868 487
+ 915 507
+ 505 917
= 2870 2871
spec 2284 249 2285
spec 2872 1996 2873
refl 2866
law 2875
subst 2869 2865 1998 2874 2876
+ 915 487
+ 485 917
= 2878 2879
spec 2284 248 2285
spec 2880 2858 2881
subst 2864 2866 1999 2877 2882
+ 106 2830
+ 245 2884
+ 121 2837
+ 915 2886
= 2887 917
= 2886 1
+ 106 2829
+ 248 2890
+ 121 2836
+ 485 2892
= 2893 487
+ 121 507
+ 505 122
= 2895 2896
spec 1652 249 1653
spec 2897 1995 2898
refl 2891
law 2900
subst 2894 2890 2858 2899 2901
+ 121 487
+ 485 122
= 2903 2904
spec 1652 248 1653
spec 2905 2829 2906
subst 2889 2891 2859 2902 2907
refl 2885
law 2909
subst 2888 2884 2859 2908 2910
+ 2832 1
+ 915 122
= 2912 2913
spec 2343 106 2344
spec 2914 2830 2915
subst 2857 2885 2860 2911 2916
subst 2857 2860 1999 2883 2917
refl 2853
law 2919
subst 2856 2852 1999 2918 2920
+ 2833 1
+ 245 2912
= 2922 2923
spec 958 2825 959
spec 2924 2830 2925
subst 2851 2853 2000 2921 2926
refl 2847
law 2928
subst 2850 2846 2000 2927 2929
+ 2834 1
+ 5 2922
= 2931 2932
spec 22 2826 1627
spec 2933 2830 2934
subst 2845 2847 2001 2930 2935
refl 2841
law 2937
subst 2844 2840 2001 2936 2938
+ 2835 1
+ 51 2931
= 2940 2941
spec 1487 2827 1488
spec 2942 2830 2943
subst 2839 2841 2002 2939 2944
+ 2828 1932
+ 2835 1974
= 2947 2940
= 1974 1
+ 476 388
+ 505 344
+ 485 2951
+ 2952 1994
= 2953 1
+ 475 388
+ 248 2955
+ 2951 1994
+ 485 2957
= 2958 487
= 2957 1
+ 337 388
+ 249 2961
+ 344 1994
+ 505 2963
= 2964 507
= 2963 1
+ 121 855
+ 344 337
+ 311 2968
= 2969 429
spec 2487 311 2488
refl 2967
law 2972
subst 2970 855 1994 2971 2973
+ 344 429
+ 311 536
= 2975 2976
spec 2705 121 2706
spec 2977 311 2978
subst 2966 2967 1995 2974 2979
refl 2962
law 2981
subst 2965 2961 1995 2980 2982
+ 2951 1
+ 505 536
= 2984 2985
spec 2200 337 2201
spec 2986 388 2987
subst 2960 2962 2829 2983 2988
refl 2956
law 2990
subst 2959 2955 2829 2989 2991
+ 2952 1
+ 485 2984
= 2993 2994
spec 2215 475 2216
spec 2995 388 2996
subst 2954 2956 2830 2992 2997
+ 476 1931
+ 2952 1973
= 3000 2993
= 1973 1
+ 388 0
add0 388
law 3004
+ 388 1930
+ 1994 1972
+ 1994 1
= 3007 3008
= 1972 1
* 2227 0
mul0 2227
law 3012
= 1972 626
refl 1930
law 3015
subst 3014 1908 2227 2561 3016
subst 3010 3011 0 3013 3017
refl 3006
law 3019
subst 3009 1930 0 3018 3020
+ 1 1972
= 1973 3022
= 1968 1
* 388 51
* 1994 51
= 3026 1
+ 1044 697
+ 697 700
= 3029 1
+ 121 697
+ 311 700
= 3032 429
refl 3031
law 3034
subst 3033 697 311 706 3035
= 3029 710
refl 3028
law 3038
subst 3037 1044 121 1052 3039
subst 3030 3031 388 3036 3040
* 1994 1
+ 1065 719
= 3042 3043
+ 337 5
* 3045 1
+ 719 59
= 3046 3047
all 3048
spec 80 121 351
spec 3049 311 3050
spec 3044 51 3051
subst 3027 3028 388 3041 3052
= 1968 52
refl 1929
law 3055
subst 3054 853 388 858 3056
subst 3024 3025 388 3053 3057
refl 1931
law 3059
subst 3023 1929 388 3058 3060
subst 3002 3006 3003 3021 3061
subst 3002 3003 388 3005 3062
refl 2999
law 3064
subst 3001 1931 388 3063 3065
+ 1 1973
= 1974 3067
= 1967 1
+ 0 476
spec 3 476 351
+ 0 375
+ 0 1966
= 3073 2
= 1966 1
* 2952 51
= 3076 1
* 485 51
* 2951 51
+ 3078 3079
= 3080 1
+ 485 3079
= 3082 487
= 3079 1
* 505 51
+ 3085 2407
= 3086 1
+ 505 2407
= 3088 507
refl 704
law 3090
subst 3089 700 337 2413 3091
= 3086 2417
spec 53 249 351
refl 701
law 3095
subst 3093 699 249 3094 3096
subst 3087 704 475 3092 3097
* 2951 1
+ 723 2424
= 3099 3100
* 2197 1
* 2104 1
+ 3103 59
= 3102 3104
all 3105
spec 80 249 351
spec 3106 337 3107
spec 3101 51 3108
subst 3084 701 475 3098 3109
refl 693
law 3111
subst 3083 689 475 3110 3112
+ 1 3079
= 3080 3114
spec 53 248 351
refl 690
law 3117
subst 3115 688 248 3116 3118
subst 3081 693 476 3113 3119
* 2952 1
+ 746 3099
= 3121 3122
* 2212 1
* 2051 1
+ 3125 59
= 3124 3126
all 3127
spec 80 248 351
spec 3128 475 3129
spec 3123 51 3130
subst 3077 690 476 3120 3131
= 1966 52
refl 375
law 3134
subst 3133 363 476 2734 3135
subst 3075 683 476 3132 3136
refl 3072
law 3138
subst 3074 375 476 3137 3139
+ 1 1966
= 1967 3141
= 1961 1
* 891 0
mul0 891
law 3145
= 1961 626
refl 376
law 3148
subst 3147 358 891 2671 3149
subst 3143 3144 0 3146 3150
refl 1928
law 3152
subst 3142 376 0 3151 3153
subst 3069 3072 3070 3140 3154
subst 3069 3070 476 3071 3155
refl 1932
law 3157
subst 3068 1928 476 3156 3158
subst 2949 2999 2950 3066 3159
subst 2949 2950 2830 2998 3160
refl 2946
law 3162
subst 2948 1932 2830 3161 3163
+ 1 1974
= 1975 3165
= 1937 1
+ 51 2826
+ 3168 1
+ 51 2833
+ 3170 5
= 3171 1
+ 2826 1
+ 51 3173
+ 2833 5
+ 51 3175
= 3176 1315
= 3175 1
+ 1 2825
+ 226 3179
spec 2249 2825 2250
+ 2825 1
+ 226 3182
+ 2832 5
+ 245 3184
= 3185 427
= 3184 1
+ 245 1296
spec 919 106 2286
+ 245 107
+ 915 1471
= 3191 917
refl 3190
law 3193
subst 3192 107 1296 1477 3194
spec 2914 1 2915
subst 3187 3190 3188 3195 3196
subst 3187 3188 3179 3189 3197
refl 3183
law 3199
subst 3186 3182 3179 3198 3200
spec 2924 1 2925
subst 3178 3183 3180 3201 3202
subst 3178 3180 2827 3181 3203
refl 3174
law 3205
subst 3177 3173 2827 3204 3206
+ 3170 1
+ 51 2922
= 3208 3209
spec 1487 2826 1488
spec 3210 1 3211
subst 3172 3174 2828 3207 3212
= 1937 13
= 1914 1
+ 2826 51
+ 2833 51
= 3217 1
+ 51 2825
+ 226 3219
spec 2257 2825 2258
+ 2825 51
+ 226 3222
+ 2832 51
+ 245 3224
= 3225 427
= 3224 1
+ 245 1466
spec 2293 106 2294
+ 245 1259
+ 915 1495
= 3231 917
refl 3230
law 3233
subst 3232 1259 1466 1494 3234
spec 2914 51 2915
subst 3227 3230 3228 3235 3236
subst 3227 3228 3219 3229 3237
refl 3223
law 3239
subst 3226 3222 3219 3238 3240
spec 2924 51 2925
subst 3218 3223 3220 3241 3242
subst 3218 3220 3168 3221 3243
s 2826
= 1 3217
+ 2826 0
s 3247
+ 2833 0
s 3249
= 3250 175
add0 2826
law 3252
refl 3248
law 3254
subst 3251 3247 2826 3253 3255
addS 2826 0
law 3257
subst 3218 3248 3245 3256 3258
refl 3216
law 3260
subst 3246 3216 3245 3259 3261
= 1914 175
= 1913 1
+ 226 106
+ 245 3265
+ 915 427
+ 245 917
= 3267 3268
spec 2284 226 2285
spec 3269 106 3270
+ 245 1804
+ 915 1912
= 3273 917
= 1912 1
* 1455 106
* 1385 121
= 3277 1
+ 106 226
spec 1475 226 1476
* 51 106
+ 3281 226
+ 2791 245
= 3283 578
spec 56 106 351
refl 3282
law 3286
subst 3284 3281 106 3285 3287
spec 2803 106 2804
subst 3278 3282 3279 3288 3289
subst 3278 3279 3265 3280 3290
= 1912 596
refl 1804
law 3293
subst 3292 303 1455 2809 3294
subst 3275 3276 3265 3291 3295
refl 3272
law 3297
subst 3274 1804 3265 3296 3298
+ 1 1912
= 1913 3300
= 1820 2659
refl 378
law 3303
subst 3302 300 17 1179 3304
refl 1805
law 3306
subst 3301 378 245 3305 3307
subst 3264 3272 3266 3299 3308
subst 3264 3266 2826 3271 3309
refl 1806
law 3311
subst 3263 1805 2826 3310 3312
subst 3215 3245 3216 3262 3313
subst 3215 3216 3168 3244 3314
refl 1807
law 3316
subst 3214 1806 3168 3315 3317
subst 3167 3169 2828 3213 3318
refl 1934
law 3320
subst 3166 1807 2828 3319 3321
subst 1976 2946 2831 3164 3322
subst 1976 2831 2002 2945 3323
subst 1976 2002 1977 2824 3324
subst 1976 1977 1935 1993 3325
mp 1936 1957 3326
intro 3327
+ 52 1984
+ 1982 3329
+ 1968 626
+ 1967 3331
= 3330 3332
= 1 1971
subst 3334 1908 853 351 2559
+ 626 1981
+ 1968 1984
+ 3336 3337
+ 1961 52
+ 3339 3337
= 3338 3340
= 1 1965
subst 3342 363 358 351 2732
+ 376 359
+ 1929 1925
+ 3344 3345
refl 3346
law 3347
subst 3341 358 363 3343 3348
subst 3333 853 1908 3335 3349
mp 1933 3328 3350
mp 1810 1922 3351
intro 3352
mp 1921 351 3353
intro 3354
gen 3355
mp 1911 351 3356
intro 3357
dne 3358
mp 1813 1905 3359
mp 307 1803 3360
intro 3361
* 293 121
* 295 106
+ 3363 3364
+ 3365 1
* 295 121
* 293 106
+ 3367 3368
= 3366 3369
imp 3370 83
all 3371
imp 3372 83
* 295 311
+ 3374 248
+ 3375 1
+ 1824 3367
= 3376 3377
imp 3378 83
all 3379
imp 3380 83
+ 295 1
= 3382 5
imp 3383 83
all 3384
imp 3385 83
imp 3381 3386
imp 1819 3387
+ 1845 1
= 3389 1849
imp 3390 83
all 3391
imp 3392 83
imp 3393 102
imp 1843 3394
all 3395
+ 1862 1
= 3397 1866
imp 3398 83
all 3399
imp 3400 83
imp 3401 102
imp 1860 3402
all 3403
all 3404
spec 265 106 351
spec 3405 17 3406
spec 3396 2 3407
spec 3388 293 3408
mp 244 3409 1902
mp 3373 3410 351
intro 3411
+ 0 311
+ 3413 1
+ 0 337
= 3414 3415
imp 3416 83
all 3417
* 285 121
+ 3374 3419
+ 3420 1
* 285 311
+ 3422 3367
= 3421 3423
imp 3424 83
all 3425
imp 3426 83
spec 3425 1 351
* 3414 51
* 3415 0
+ 3429 3430
+ 377 3431
* 3415 51
* 3414 0
+ 3433 3434
+ 365 3435
= 3432 3436
+ 3366 3436
+ 3369 3436
= 3438 3439
+ 3420 5
+ 3441 1
+ 3423 1
= 3442 3443
= 3441 3423
imp 3444 3445
* 285 337
* 288 311
+ 3447 3448
+ 3449 17
+ 3450 1
= 3451 8
= 3450 5
imp 3452 3453
all 3454
spec 40 3366 351
spec 3455 3369 3456
spec 3446 3436 3457
mp 3440 3458 351
intro 3459
+ 1981 1980
+ 0 344
* 3462 51
+ 3415 5
* 3464 0
+ 3463 3465
+ 3461 3466
+ 3441 3467
= 3468 1
+ 3369 3432
+ 3423 3467
= 3443 3471
+ 1966 1961
* 3464 51
* 3462 0
+ 3474 3475
+ 3473 3476
= 1 3477
refl 3432
law 3479
subst 3478 3432 3436 351 3480
refl 3439
law 3482
subst 3472 3436 3432 3481 3483
+ 245 1994
+ 249 3485
+ 248 3486
+ 226 3487
+ 1 3488
+ 3423 3477
= 1 3490
= 3490 1
+ 249 1994
+ 248 3493
+ 1 3494
+ 477 3495
+ 505 2016
+ 485 3497
+ 5 3498
+ 2634 3499
= 3500 1
+ 1 3487
+ 226 3502
spec 2249 3487 2250
+ 245 3495
+ 226 3505
+ 915 3499
+ 245 3507
= 3508 427
= 3507 1
+ 245 3494
+ 1 3511
+ 915 3498
+ 5 3513
= 3514 8
= 3513 1
+ 245 3493
+ 248 3517
+ 915 3497
+ 485 3519
= 3520 487
spec 2872 1994 2873
refl 3518
law 3523
subst 3521 3517 3486 3522 3524
spec 2880 3493 2881
subst 3516 3518 3487 3525 3526
refl 3512
law 3528
subst 3515 3511 3487 3527 3529
spec 919 3494 2286
subst 3510 3512 3502 3530 3531
refl 3506
law 3533
subst 3509 3505 3502 3532 3534
+ 2634 1
= 3536 3268
spec 958 245 959
spec 3537 3495 3538
subst 3501 3506 3503 3535 3539
subst 3501 3503 3489 3504 3540
+ 477 3432
+ 2634 3477
= 3543 3536
= 3477 1
+ 476 637
+ 5 337
+ 2952 3547
= 3548 1
+ 1 3493
+ 248 3550
spec 489 3493 2063
+ 475 637
+ 248 3553
+ 2951 3547
+ 485 3555
= 3556 487
= 3555 1
+ 1 1994
+ 249 3559
spec 509 1994 2116
+ 337 637
+ 249 3562
+ 344 3547
+ 505 3564
= 3565 507
= 3564 1
+ 1 855
+ 5 2968
= 3569 8
refl 3568
law 3571
subst 3570 855 1994 2971 3572
spec 2705 1 2706
spec 538 311 3574
subst 3567 3568 3559 3573 3575
refl 3563
law 3577
subst 3566 3562 3559 3576 3578
spec 2986 637 2987
subst 3558 3563 3560 3579 3580
subst 3558 3560 3550 3561 3581
refl 3554
law 3583
subst 3557 3553 3550 3582 3584
spec 2995 637 2996
subst 3549 3554 3551 3585 3586
subst 3549 3551 3495 3552 3587
+ 476 3431
+ 2952 3476
= 3590 2993
= 3476 1
+ 637 0
add0 637
law 3594
+ 637 3430
+ 3547 3475
+ 3547 1
= 3597 3598
= 3475 1
* 337 0
mul0 337
law 3602
= 3475 626
spec 3 337 351
refl 3430
law 3606
subst 3604 3415 337 3605 3607
subst 3600 3601 0 3603 3608
refl 3596
law 3610
subst 3599 3430 0 3609 3611
+ 1 3475
= 3476 3613
= 3474 1
* 637 51
* 3547 51
= 3617 1
+ 52 697
+ 1418 700
= 3620 1
+ 5 700
= 3622 8
refl 1056
law 3624
subst 3623 697 311 706 3625
= 3620 710
refl 3619
law 3628
subst 3627 52 1 1430 3629
subst 3621 1056 637 3626 3630
* 3547 1
+ 59 719
= 3632 3633
spec 79 311 1438
spec 3634 51 3635
subst 3618 3619 637 3631 3636
= 3474 52
= 3464 1
spec 526 1 527
= 3464 13
spec 3 311 351
refl 3414
law 3643
subst 3641 3413 311 3642 3644
subst 3639 429 637 3640 3645
refl 3429
law 3647
subst 3638 3414 637 3646 3648
subst 3615 3616 637 3637 3649
refl 3431
law 3651
subst 3614 3429 637 3650 3652
subst 3592 3596 3593 3612 3653
subst 3592 3593 637 3595 3654
refl 3589
law 3656
subst 3591 3431 637 3655 3657
+ 1 3476
= 3477 3659
= 3473 1
+ 476 0
add0 476
law 3663
+ 2952 1961
= 3665 2993
refl 618
law 3667
subst 3666 376 0 3151 3668
+ 1 1961
= 3473 3670
refl 377
law 3672
subst 3671 375 476 3137 3673
subst 3661 618 3662 3669 3674
subst 3661 3662 476 3664 3675
subst 3660 377 476 3676 3480
subst 3545 3589 3546 3658 3677
subst 3545 3546 3495 3588 3678
refl 3542
law 3680
subst 3544 3432 3495 3679 3681
+ 1 3477
= 3490 3683
= 3423 1
+ 245 3368
+ 915 3367
= 3687 917
= 3367 596
spec 3 5 351
refl 3368
law 3691
subst 3689 293 5 3690 3692
refl 3686
law 3694
subst 3688 3368 226 3693 3695
+ 1 3367
= 3423 3697
= 3422 2659
refl 3367
law 3700
subst 3699 295 17 1184 3701
refl 3369
law 3703
subst 3698 3367 245 3702 3704
subst 3685 3686 246 3696 3705
subst 3685 246 477 2651 3706
refl 3470
law 3708
subst 3684 3369 477 3707 3709
subst 3492 3542 3496 3682 3710
subst 3492 3496 3489 3541 3711
subst 3491 3470 3489 3712 3709
+ 1 250
+ 226 3485
+ 3714 3715
+ 5 2687
+ 915 2016
+ 245 3718
+ 3717 3719
= 3720 1
+ 250 3715
+ 1 3722
+ 2687 3719
+ 5 3724
= 3725 8
= 3724 1
+ 226 3486
+ 248 3728
spec 2050 3486 2058
+ 249 3715
+ 248 3731
+ 505 3719
+ 485 3733
= 3734 487
spec 2103 3485 2111
refl 3732
law 3737
subst 3735 3731 3728 3736 3738
+ 2687 1
+ 485 507
= 3740 3741
spec 2215 249 2216
spec 3742 3715 3743
subst 3727 3732 3729 3739 3744
subst 3727 3729 3488 3730 3745
refl 3723
law 3747
subst 3726 3722 3488 3746 3748
+ 3717 1
+ 5 3740
= 3750 3751
spec 22 250 1627
spec 3752 3715 3753
subst 3721 3723 3489 3749 3754
+ 3714 3436
+ 3717 3467
= 3757 3750
= 3467 1
+ 891 337
+ 2230 344
= 3761 1
+ 829 337
+ 226 3763
+ 2229 344
+ 245 3765
= 3766 427
spec 2339 337 2345
refl 3764
law 3769
subst 3767 3763 3485 3768 3770
spec 2354 337 2355
subst 3762 3764 3715 3771 3772
+ 891 3435
+ 2230 3466
= 3775 2352
= 3466 1
add0 337
law 3778
+ 337 3434
+ 344 3465
= 3781 536
= 3465 1
* 637 0
mul0 637
law 3785
= 3465 626
refl 3434
law 3788
subst 3787 3414 637 3646 3789
subst 3783 3784 0 3786 3790
refl 3780
law 3792
subst 3782 3434 0 3791 3793
+ 1 3465
= 3466 3795
= 3463 1
= 3463 52
refl 3433
law 3799
subst 3798 3415 337 3605 3800
subst 3797 700 337 2413 3801
refl 3435
law 3803
subst 3796 3433 337 3802 3804
subst 3777 3780 338 3794 3805
subst 3777 338 337 3779 3806
refl 3774
law 3808
subst 3776 3435 337 3807 3809
+ 1 3466
= 3467 3811
= 3461 1
+ 891 0
add0 891
law 3815
+ 2230 1980
= 3817 2352
refl 1013
law 3819
subst 3818 364 0 2738 3820
+ 1 1980
= 3461 3822
refl 365
law 3824
subst 3823 359 891 2675 3825
subst 3813 1013 3814 3821 3826
subst 3813 3814 891 3816 3827
refl 3436
law 3829
subst 3812 365 891 3828 3830
subst 3759 3774 3760 3810 3831
subst 3759 3760 3715 3773 3832
refl 3756
law 3834
subst 3758 3436 3715 3833 3835
+ 1 3467
= 3468 3837
= 3441 1
+ 250 1
+ 2687 5
= 3841 1
+ 248 777
spec 489 249 2063
+ 248 425
+ 485 550
= 3846 487
spec 2714 1 2715
refl 3845
law 3849
subst 3847 425 777 3848 3850
spec 3742 1 3743
subst 3842 3845 3843 3851 3852
subst 3842 3843 3714 3844 3853
= 3441 13
= 3420 1
+ 248 3364
+ 485 3419
= 3858 487
= 3419 596
refl 3364
law 3861
subst 3860 295 17 1184 3862
refl 3857
law 3864
subst 3859 3364 249 3863 3865
+ 1 3419
= 3420 3867
= 3374 2659
refl 3363
law 3870
subst 3869 293 5 3690 3871
refl 3365
law 3873
subst 3868 3363 248 3872 3874
subst 3856 3857 250 3866 3875
refl 3366
law 3877
subst 3855 3365 250 3876 3878
subst 3839 3840 3714 3854 3879
refl 3438
law 3881
subst 3838 3366 3714 3880 3882
subst 3469 3756 3716 3836 3883
subst 3469 3716 3489 3755 3884
subst 3469 3489 3470 3713 3885
subst 3469 3470 3439 3484 3886
mp 3440 3460 3887
intro 3888
+ 52 3475
+ 3473 3890
+ 3463 626
+ 3461 3892
= 3891 3893
= 1 3464
subst 3895 3414 3415 351 3644
+ 52 1961
+ 3463 3475
+ 3897 3898
+ 1981 626
+ 3900 3898
= 3899 3901
+ 359 376
+ 3433 3430
+ 3903 3904
refl 3905
law 3906
subst 3902 358 363 3343 3907
subst 3894 3415 3414 3896 3908
mp 3437 3889 3909
mp 3370 3428 3910
intro 3911
mp 3427 351 3912
intro 3913
gen 3914
mp 3418 351 3915
intro 3916
dne 3917
mp 3373 3412 3918
mp 299 3362 3919
intro 3920
= 1892 3413
imp 3922 83
all 3923
imp 3924 83
+ 1970 1
= 3926 855
imp 3927 83
all 3928
s 3413
+ 3930 1
= 3931 3415
imp 3932 83
all 3933
imp 3934 83
+ 1891 8
= 3936 3413
spec 3933 8 351
* 3926 51
+ 3939 1984
+ 3476 3940
* 3926 0
+ 1968 3942
+ 3466 3943
= 3941 3944
+ 3936 3944
+ 3413 3944
= 3946 3947
+ 3930 18
+ 3949 1
+ 3415 1
= 3950 3951
= 3949 3415
imp 3952 3953
s 3415
+ 3955 1245
+ 3956 1
= 3957 8
= 3956 5
imp 3958 3959
all 3960
spec 40 3936 351
spec 3961 3413 3962
spec 3954 3944 3963
mp 3948 3964 351
intro 3965
+ 0 2700
* 3967 51
+ 3462 17
* 3969 0
+ 3968 3970
* 2968 51
+ 2700 311
s 3973
+ 3974 5
* 3975 0
+ 3972 3976
+ 3971 3977
+ 3949 3978
= 3979 1
+ 3413 3941
+ 3415 3978
= 3951 3982
* 3969 51
* 3967 0
+ 3984 3985
* 3975 51
* 2968 0
+ 3987 3988
+ 3986 3989
= 1 3990
refl 3941
law 3992
subst 3991 3941 3944 351 3993
refl 3947
law 3995
subst 3983 3944 3941 3994 3996
+ 5 2029
+ 1 3998
+ 51 3999
+ 3415 3990
= 1 4001
= 4001 1
+ 1 2270
+ 51 4004
+ 311 4005
+ 344 2700
+ 311 4007
+ 17 4008
+ 5 4009
+ 51 4010
+ 337 4011
= 4012 1
+ 311 4004
+ 51 4014
+ 337 4010
+ 51 4016
= 4017 1315
= 4016 1
+ 311 2270
+ 1 4020
+ 337 4009
+ 5 4022
= 4023 8
= 4022 1
+ 5 2154
+ 337 4008
+ 17 4027
= 4028 25
+ 337 429
+ 311 433
= 4030 4031
spec 539 121 540
spec 4032 2016 4033
refl 4026
law 4035
subst 4029 2154 2029 4034 4036
+ 337 25
+ 17 433
= 4038 4039
spec 539 5 540
spec 4040 2017 4041
subst 4025 4026 3998 4037 4042
refl 4021
law 4044
subst 4024 4020 3998 4043 4045
spec 435 2270 2322
subst 4019 4021 3999 4046 4047
refl 4015
law 4049
subst 4018 4014 3999 4048 4050
spec 2330 4004 2331
subst 4013 4015 4000 4051 4052
+ 311 3941
+ 337 3990
= 4055 433
= 3990 1
+ 1 2231
+ 51 4058
+ 3547 4059
+ 17 344
+ 311 2700
+ 5 4062
+ 51 4063
+ 4061 4064
= 4065 1
+ 1 2017
+ 51 4067
+ 5 4068
+ 5 4008
+ 51 4070
+ 17 4071
= 4072 1
+ 5 4067
+ 51 4074
+ 17 4070
+ 51 4076
= 4077 1315
spec 32 2017 1322
refl 4075
law 4080
subst 4078 4074 4004 4079 4081
spec 1329 4067 1330
subst 4073 4075 4005 4082 4083
+ 337 4059
+ 5 4085
+ 344 4064
+ 17 4087
= 4088 25
= 4087 1
+ 337 4058
+ 51 4091
+ 344 4063
+ 51 4093
= 4094 1315
= 4093 1
+ 1 2311
+ 344 4062
+ 5 4098
= 4099 8
spec 2977 344 2978
refl 4097
law 4102
subst 4100 2311 2017 4101 4103
spec 538 2231 3574
subst 4096 4097 4067 4104 4105
refl 4092
law 4107
subst 4095 4091 4067 4106 4108
+ 344 1315
+ 51 536
= 4110 4111
spec 2705 51 2706
spec 4112 4058 4113
subst 4090 4092 4068 4109 4114
refl 4086
law 4116
subst 4089 4085 4068 4115 4117
+ 4061 1
+ 17 536
= 4119 4120
spec 1367 337 1368
spec 4121 4059 4122
subst 4066 4086 4069 4118 4123
subst 4066 4069 4005 4084 4124
+ 3547 3940
+ 4061 3989
= 4127 4119
= 3989 1
+ 4059 0
add0 4059
law 4131
+ 4059 1984
+ 4064 3988
+ 4064 1
= 4134 4135
= 3988 1
* 1994 0
mul0 1994
law 4139
= 3988 626
refl 1984
law 4142
subst 4141 855 1994 2971 4143
subst 4137 4138 0 4140 4144
refl 4133
law 4146
subst 4136 1984 0 4145 4147
+ 1 3988
= 3989 4149
= 3987 1
* 4059 51
* 4064 51
= 4153 1
* 4058 51
+ 1406 4155
* 4063 51
+ 1406 4157
= 4158 1
+ 51 4155
+ 51 4157
= 4161 1315
= 4157 1
+ 52 2399
* 4062 51
+ 1418 4165
= 4166 1
+ 5 4165
= 4168 8
= 4165 1
* 2700 51
+ 697 4171
= 4172 1
+ 311 4171
= 4174 429
spec 53 344 351
refl 2411
law 4177
subst 4175 2407 344 4176 4178
+ 1 4171
= 4172 4180
refl 2408
law 4182
subst 4181 1044 121 1052 4183
subst 4173 2411 2231 4179 4184
* 4062 1
* 2700 1
+ 1065 4187
= 4186 4188
spec 3049 344 3050
spec 4189 51 4190
subst 4170 2408 2231 4185 4191
refl 2439
law 4193
subst 4169 2399 2231 4192 4194
+ 1 4165
= 4166 4196
refl 4164
law 4198
subst 4197 52 1 1430 4199
subst 4167 2439 4058 4195 4200
* 4063 1
+ 59 4186
= 4202 4203
spec 79 2231 1438
spec 4204 51 4205
subst 4163 4164 4058 4201 4206
refl 4160
law 4208
subst 4162 4155 4058 4207 4209
+ 1 4157
= 4158 4211
refl 4156
law 4213
subst 4212 1406 51 1447 4214
subst 4159 4160 4059 4210 4215
* 4064 1
+ 55 4202
= 4217 4218
spec 1459 4058 1460
spec 4219 51 4220
subst 4154 4156 4059 4216 4221
= 3987 52
= 3975 1
+ 51 4062
+ 4225 5
= 4226 1
+ 4062 5
+ 51 4228
= 4229 1315
= 4228 1
+ 121 2486
spec 1651 344 2179
+ 2700 5
+ 311 4234
= 4235 429
+ 1 2700
= 2702 4237
spec 15 344 351
spec 4238 1 4239
refl 2494
law 4241
subst 4236 536 2486 4240 4242
+ 4062 1
+ 311 2702
= 4244 4245
+ 3045 1
= 4247 432
all 4248
spec 23 121 351
spec 4249 344 4250
spec 4246 1 4251
subst 4231 2494 4232 4243 4252
subst 4231 4232 4058 4233 4253
refl 2508
law 4255
subst 4230 2493 4058 4254 4256
+ 4225 1
+ 51 4244
= 4258 4259
spec 1487 2231 1488
spec 4260 1 4261
subst 4227 2508 4059 4257 4262
= 3975 13
= 3974 1
+ 4062 51
= 4266 1
+ 51 344
+ 121 4268
spec 2187 344 2188
+ 2700 51
+ 311 4271
= 4272 429
spec 4238 51 4239
refl 2524
law 4275
subst 4273 2523 4268 4274 4276
spec 4246 51 4251
subst 4267 2524 4269 4277 4278
subst 4267 4269 2470 4270 4279
s 2231
= 1 4266
+ 4062 0
s 4283
= 4284 175
add0 2231
law 4286
refl 2538
law 4288
subst 4285 2537 2231 4287 4289
addS 2231 0
law 4291
subst 4267 2538 4281 4290 4292
refl 2516
law 4294
subst 4282 2516 4281 4293 4295
= 3974 175
spec 4238 121 4239
refl 1970
law 4299
subst 4297 1969 2231 4298 4300
subst 4265 4281 2516 4296 4301
subst 4265 2516 2470 4280 4302
refl 3926
law 4304
subst 4264 1970 2470 4303 4305
subst 4224 2507 4059 4263 4306
refl 3939
law 4308
subst 4223 3926 4059 4307 4309
subst 4151 4152 4059 4222 4310
refl 3940
law 4312
subst 4150 3939 4059 4311 4313
subst 4129 4133 4130 4148 4314
subst 4129 4130 4059 4132 4315
refl 4126
law 4317
subst 4128 3940 4059 4316 4318
+ 1 3989
= 3990 4320
= 3986 1
+ 3547 0
add0 3547
law 4324
+ 4061 3985
= 4326 4119
= 3985 1
* 344 0
mul0 344
law 4330
= 3985 626
spec 3 344 351
refl 3475
law 4334
subst 4332 3462 344 4333 4335
subst 4328 4329 0 4331 4336
refl 3597
law 4338
subst 4327 3475 0 4337 4339
+ 1 3985
= 3986 4341
= 3984 1
* 4061 51
= 4344 1
+ 1553 2407
= 4346 1
+ 17 2407
= 4348 25
refl 3622
law 4350
subst 4349 700 337 2413 4351
= 4346 2417
refl 3620
law 4354
subst 4353 1418 5 1565 4355
subst 4347 3622 3547 4352 4356
* 4061 1
+ 70 2424
= 4358 4359
spec 1576 337 1577
spec 4360 51 4361
subst 4345 3620 3547 4357 4362
= 3984 52
= 3969 1
spec 2487 5 2488
= 3969 42
refl 3464
law 4368
subst 4367 3415 337 3605 4369
subst 4365 3045 3547 4366 4370
refl 3474
law 4372
subst 4364 3464 3547 4371 4373
subst 4343 3617 3547 4363 4374
refl 3476
law 4376
subst 4342 3474 3547 4375 4377
subst 4322 3597 4323 4340 4378
subst 4322 4323 3547 4325 4379
subst 4321 3476 3547 4380 3993
subst 4057 4126 4060 4319 4381
subst 4057 4060 4005 4125 4382
refl 4054
law 4384
subst 4056 3941 4005 4383 4385
+ 1 3990
= 4001 4387
refl 3981
law 4389
subst 4388 3413 311 3642 4390
subst 4003 4054 4006 4386 4391
subst 4003 4006 4000 4053 4392
subst 4002 3981 4000 4393 4390
+ 1 1299
+ 51 4395
+ 4396 2028
+ 17 311
+ 5 4398
+ 51 4399
+ 337 4007
+ 4400 4401
= 4402 1
+ 4395 2028
+ 51 4404
+ 4399 4401
+ 51 4406
= 4407 1315
= 4406 1
+ 1299 2028
+ 1 4410
+ 4398 4401
+ 5 4412
= 4413 8
+ 4398 1
+ 17 429
= 4415 4416
spec 1367 121 1368
spec 4417 2028 4418
refl 4411
law 4420
subst 4414 4410 3998 4419 4421
+ 4399 1
+ 5 4415
= 4423 4424
spec 22 1299 1627
spec 4425 2028 4426
subst 4409 4411 3999 4422 4427
refl 4405
law 4429
subst 4408 4404 3999 4428 4430
+ 4400 1
+ 51 4423
= 4432 4433
spec 1487 4395 1488
spec 4434 2028 4435
subst 4403 4405 4000 4431 4436
+ 4396 3944
+ 4400 3978
= 4439 4432
= 3978 1
+ 2700 2016
= 4442 1
+ 2700 344
+ 337 4444
= 4445 433
spec 4238 337 4239
refl 2969
law 4448
subst 4446 2968 2016 4447 4449
+ 2700 433
+ 337 2702
= 4451 4452
v n9
+ 4454 8
+ 4454 1
+ 5 4456
= 4455 4457
all 4458
spec 34 344 351
spec 4459 311 4460
spec 4453 337 4461
subst 4443 2969 2028 4450 4462
+ 344 3943
+ 2700 3977
= 4465 2702
= 3977 1
+ 1994 0
add0 1994
law 4469
+ 1994 3942
+ 2016 3976
+ 2016 1
= 4472 4473
= 3976 1
* 4059 0
mul0 4059
law 4477
= 3976 626
refl 3942
law 4480
subst 4479 3926 4059 4307 4481
subst 4475 4476 0 4478 4482
refl 4471
law 4484
subst 4474 3942 0 4483 4485
+ 1 3976
= 3977 4487
= 3972 1
* 2016 51
= 4490 1
+ 700 2407
= 4492 1
+ 337 2407
= 4494 433
refl 3032
law 4496
subst 4495 700 337 2413 4497
= 4492 2417
refl 3029
law 4500
subst 4499 697 311 706 4501
subst 4493 3032 1994 4498 4502
* 2016 1
+ 719 2424
= 4504 4505
* 2483 1
+ 2424 59
= 4507 4508
all 4509
spec 80 311 351
spec 4510 337 4511
spec 4506 51 4512
subst 4491 3029 1994 4503 4513
= 3972 52
refl 1968
law 4516
subst 4515 855 1994 2971 4517
subst 4489 3026 1994 4514 4518
refl 3943
law 4520
subst 4488 1968 1994 4519 4521
subst 4467 4471 4468 4486 4522
subst 4467 4468 1994 4470 4523
refl 4464
law 4525
subst 4466 3943 1994 4524 4526
+ 1 3977
= 3978 4528
= 3971 1
add0 344
law 4531
+ 2700 3970
= 4533 2702
= 3970 1
* 3547 0
mul0 3547
law 4537
= 3970 626
refl 3465
law 4540
subst 4539 3464 3547 4371 4541
subst 4535 4536 0 4538 4542
refl 3781
law 4544
subst 4534 3465 0 4543 4545
+ 1 3970
= 3971 4547
= 3968 1
= 3968 52
refl 3463
law 4551
subst 4550 3462 344 4333 4552
subst 4549 2407 344 4176 4553
refl 3466
law 4555
subst 4548 3463 344 4554 4556
subst 4530 3781 345 4546 4557
subst 4530 345 344 4532 4558
refl 3944
law 4560
subst 4529 3466 344 4559 4561
subst 4441 4464 2963 4527 4562
subst 4441 2963 2028 4463 4563
refl 4438
law 4565
subst 4440 3944 2028 4564 4566
+ 1 3978
= 3979 4568
= 3949 1
+ 1468 13
+ 51 311
+ 4572 1211
= 4573 1
+ 121 13
+ 51 4575
+ 311 1211
+ 51 4577
= 4578 1315
= 4577 1
+ 1 1471
+ 311 17
+ 5 4582
= 4583 8
spec 638 5 639
refl 4581
law 4586
subst 4584 1471 1299 4585 4587
spec 1651 5 2179
subst 4580 4581 4395 4588 4589
refl 4576
law 4591
subst 4579 4575 4395 4590 4592
+ 4572 1
= 4594 2186
spec 1487 121 1488
spec 4595 13 4596
subst 4574 4576 4396 4593 4597
+ 1468 8
+ 4572 18
= 4600 4594
refl 4599
law 4602
subst 4601 8 13 1216 4603
+ 1 18
= 3949 4605
= 3930 1
spec 638 51 639
+ 311 51
= 1 4609
= 4609 1
s 332
= 4612 175
refl 1261
law 4614
subst 4613 334 121 818 4615
addS 121 0
law 4617
subst 4611 1261 1814 4616 4618
refl 1495
law 4620
subst 4610 1495 1814 4619 4621
= 3930 175
spec 3 121 351
refl 1891
law 4625
subst 4623 288 121 4624 4626
subst 4607 1814 1495 4622 4627
subst 4607 1495 1468 4608 4628
refl 3936
law 4630
subst 4606 1891 1468 4629 4631
subst 4570 4599 4571 4604 4632
subst 4570 4571 4396 4598 4633
refl 3946
law 4635
subst 4569 3936 4396 4634 4636
subst 3980 4438 4397 4567 4637
subst 3980 4397 4000 4437 4638
subst 3980 4000 3981 4394 4639
subst 3980 3981 3947 3997 4640
mp 3948 3966 4641
intro 4642
+ 52 3988
+ 3986 4644
+ 3972 626
+ 3971 4646
= 4645 4647
= 1 3975
subst 4649 3926 855 351 4305
+ 52 3985
+ 3972 3988
+ 4651 4652
+ 3968 626
+ 4654 4652
= 4653 4655
= 1 3969
subst 4657 3464 3462 351 4369
+ 3898 3337
refl 4659
law 4660
subst 4656 3462 3464 4658 4661
subst 4648 855 3926 4650 4662
mp 3945 4643 4663
mp 3937 3938 4664
intro 4665
mp 3935 351 4666
intro 4667
gen 4668
mp 3929 351 4669
intro 4670
dne 4671
mp 3925 351 4672
intro 4673
gen 4674
mp 3418 351 4675
intro 4676
dne 4677
mp 292 3921 4678
intro 4679
intro 4680
intro 4681
gen 4682
gen 4683
gen 4684
gen 4685
gen 4686
gen 4687
intro 4688
= 17 1
imp 4690 83
= 240 5
imp 4692 83
all 4693
imp 4694 83
imp 4691 4695
imp 115 4696
spec 192 5 351
spec 4697 1 4698
mp 102 4699 351
+ 915 245
s 4701
+ 4702 1
= 4703 5
imp 4704 83
all 4705
imp 4706 83
= 246 1
imp 4708 83
imp 4707 4709
spec 171 228 351
spec 4710 231 4711
mp 272 4712 351
+ 596 226
+ 248 229
= 4714 4715
subst 1171 5 1 351 1173
+ 229 227
refl 4718
law 4719
subst 4716 1 5 4717 4720
mp 232 4713 4721
intro 4722
mp 169 4700 4723
intro 4724
+ 915 248
+ 4726 1
+ 1824 505
= 4727 4728
imp 4729 83
all 4730
imp 4731 83
imp 4732 115
imp 1819 4733
spec 3396 5 3407
spec 4734 1 4735
mp 244 4736 351
= 247 267
imp 4738 83
all 4739
imp 4740 83
+ 4701 1
= 4742 4702
imp 4743 83
all 4744
imp 4745 83
= 4742 5
imp 4747 83
all 4748
imp 4749 83
imp 4707 4750
imp 4746 4751
+ 2279 915
+ 4753 1
= 4754 17
imp 4755 83
all 4756
imp 4757 83
= 4754 5
imp 4759 83
all 4760
imp 4761 83
imp 102 4762
imp 4758 4763
all 4764
s 228
spec 119 228 351
spec 4765 4766 4767
spec 4752 231 4768
spec 96 228 351
mp 4741 4769 4770
mp 272 4771 351
mp 254 4737 4772
mp 102 4725 4773
intro 4774
intro 4775
gen 4776
gen 4777
gen 4778
gen 4779
mp 284 4689 4780
intro 4781
imp 232 83
imp 4709 4707
imp 4750 4784
spec 192 228 351
spec 4785 231 4786
mp 254 4787 351
imp 4695 4691
spec 171 5 351
spec 4789 1 4790
mp 168 4791 351
= 121 106
imp 4793 83
+ 245 229
+ 596 249
= 4795 4796
imp 4797 4690
imp 4794 4798
= 311 121
imp 4800 83
+ 1824 596
+ 2659 248
= 4802 4803
imp 4804 98
imp 4801 4805
all 4806
= 337 17
imp 4808 83
+ 1848 227
* 1 337
+ 4811 230
= 4810 4812
imp 4813 98
imp 4809 4814
all 4815
all 4816
spec 237 106 351
spec 4817 17 4818
spec 4807 5 4819
spec 4799 1 4820
mp 225 4821 351
mp 232 4822 351
mp 98 4792 4823
intro 4824
mp 4783 4788 4825
intro 4826
imp 115 4732
imp 1819 4828
imp 102 3393
imp 1843 4830
all 4831
imp 102 3401
imp 1860 4833
all 4834
all 4835
spec 259 106 351
spec 4836 17 4837
spec 4832 5 4838
spec 4829 1 4839
mp 244 4840 351
= 25 150
imp 4842 83
all 4843
imp 4844 83
= 107 239
imp 4846 83
all 4847
imp 4848 83
imp 4695 115
imp 4849 4850
= 122 17
imp 4852 83
all 4853
imp 4854 83
= 122 5
imp 4856 83
all 4857
imp 4858 83
imp 102 4859
imp 4855 4860
all 4861
spec 119 5 351
spec 4862 6 4863
spec 4851 1 4864
spec 96 5 351
mp 4845 4865 4866
mp 168 4867 351
mp 102 4841 4868
mp 254 4827 4869
intro 4870
= 17 106
= 1815 5
imp 4873 83
all 4874
imp 4875 83
= 106 1
imp 4877 83
imp 4876 4878
spec 171 17 351
spec 4879 106 4880
mp 244 4881 351
subst 1897 106 17 351 1899
mp 4872 4882 4883
intro 4884
mp 225 4871 4885
intro 4886
intro 4887
gen 4888
gen 4889
gen 4890
gen 4891
mp 278 4782 4892
intro 4893
+ 106 175
= 4895 121
+ 249 226
+ 202 4897
= 4898 246
+ 203 4897
= 4900 250
+ 505 245
+ 213 4902
+ 4903 1
+ 215 4902
= 4904 4905
imp 4906 83
all 4907
imp 4908 83
* 121 6
+ 4910 1
= 4911 213
imp 4912 83
all 4913
imp 4914 83
imp 4915 126
* 311 6
+ 4917 1
= 4918 215
imp 4919 83
all 4920
imp 4921 83
= 429 17
imp 4923 83
all 4924
imp 4925 83
imp 4922 4926
all 4927
spec 222 17 351
spec 4928 5 4929
spec 4916 1 4930
mp 219 4931 351
intro 4932
* 121 150
+ 4934 5
+ 4935 1
* 106 150
+ 4937 5
= 4936 4938
imp 4939 83
all 4940
imp 4941 83
+ 4934 1
= 4943 4937
imp 4944 83
all 4945
imp 4946 83
imp 4942 4947
* 311 239
+ 4949 5
+ 4950 1
= 4951 18
imp 4952 83
all 4953
imp 4954 83
+ 4949 1
= 4956 17
imp 4957 83
all 4958
imp 4959 83
imp 4955 4960
all 4961
spec 148 202 351
spec 4962 203 4963
spec 4948 4897 4964
mp 4909 4965 351
mp 219 4933 4966
intro 4967
+ 2104 915
+ 4937 4969
= 8 4970
imp 4971 83
all 4972
imp 4973 83
= 1 4903
refl 4898
law 4976
subst 4975 4898 246 351 4977
= 1 4905
refl 4900
law 4980
subst 4979 4900 250 351 4981
subst 4762 250 4900 4982 351
subst 4974 246 4898 4978 4983
mp 4909 4968 4984
intro 4985
+ 70 505
= 4905 4987
= 1 311
+ 121 6
= 1 4990
refl 4895
law 4992
subst 4991 4895 121 351 4993
refl 121
law 4995
subst 4989 121 4895 4994 4996
= 4905 1
+ 226 249
+ 5 4999
+ 64 5000
* 5 4895
+ 5002 249
* 17 4990
+ 5004 505
= 1 5005
= 5005 1
+ 5 226
+ 64 5008
+ 5009 249
+ 17 245
+ 230 5011
+ 5012 505
= 5013 1
+ 5008 249
+ 64 5015
+ 5011 505
+ 230 5017
+ 230 1
= 5018 5019
+ 5011 1
+ 17 427
= 5021 5022
spec 1367 226 1368
spec 5023 249 5024
refl 5016
law 5026
subst 5020 5015 5000 5025 5027
+ 5012 1
+ 230 5021
= 5029 5030
+ 249 5
+ 5032 1
+ 249 8
= 5033 5034
all 5035
spec 23 64 351
spec 5036 5008 5037
spec 5031 249 5038
subst 5014 5016 5001 5028 5039
= 5005 2713
= 5004 1
* 5 1297
* 17 1300
= 5044 1
+ 64 226
+ 5 5046
+ 17 5019
+ 230 25
= 5048 5049
spec 1320 64 1321
spec 5050 226 5051
* 5 1296
+ 1418 5053
* 17 1299
+ 1553 5055
= 5056 1
+ 5 5053
+ 17 5055
= 5059 25
= 5055 1
+ 59 226
+ 69 245
= 5063 578
= 70 227
spec 66 5 351
spec 5065 1 5066
refl 5062
law 5068
subst 5064 59 64 5067 5069
* 106 8
+ 129 312
= 5071 5072
all 5073
spec 74 5 351
spec 5074 1 5075
spec 72 106 5076
subst 5061 5062 5046 5070 5077
refl 5058
law 5079
subst 5060 5053 5046 5078 5080
+ 1 5055
= 5056 5082
refl 5054
law 5084
subst 5083 1418 5 1565 5085
subst 5057 5058 5047 5081 5086
* 17 1315
+ 1553 70
= 5088 5089
spec 5074 51 5075
spec 5090 1296 5091
subst 5045 5054 5047 5087 5092
subst 5045 5047 5009 5052 5093
= 5004 70
= 4990 1
+ 121 1455
= 5097 1
spec 1648 1 1654
subst 5098 1355 1297 1480 5099
= 4990 122
= 6 1
spec 15 1 351
spec 14 51 5103
= 1 303
= 303 1
s 309
s 308
= 5108 175
refl 5107
law 5110
subst 5109 309 1 587 5111
addS 1 0
law 5113
subst 5106 5107 175 5112 5114
refl 1837
law 5116
subst 5105 1837 175 5115 5117
subst 5102 1837 1315 5104 5118
subst 5101 175 1315 5119 4993
subst 5096 1354 1297 5100 5120
refl 5002
law 5122
subst 5095 4895 1297 5121 5123
subst 5042 5043 5009 5094 5124
refl 5003
law 5126
subst 5041 5002 5009 5125 5127
subst 5007 5010 5001 5040 5128
subst 5006 5003 5001 5129 5127
+ 64 5
+ 5131 4999
+ 230 17
+ 5133 1
= 5134 5049
spec 5036 5 5037
spec 5135 4999 5136
+ 5131 4897
+ 5133 4902
= 5139 5134
spec 2714 226 2715
refl 5138
law 5142
subst 5140 4897 4999 5141 5143
+ 1 4902
= 4905 5145
= 215 1
* 5 1315
* 17 1455
= 5149 1
+ 5 64
spec 1214 64 1215
+ 1418 59
+ 1553 69
= 5154 1
+ 5 59
+ 17 69
= 5157 25
refl 5156
law 5159
subst 5158 59 64 5067 5160
+ 1 69
= 5154 5162
refl 5153
law 5164
subst 5163 1418 5 1565 5165
subst 5155 5156 5151 5161 5166
spec 5090 1 5091
subst 5150 5153 5151 5167 5168
subst 5150 5151 5131 5152 5169
= 215 70
refl 203
law 5172
subst 5171 175 1315 5119 5173
subst 5147 5148 5131 5170 5174
subst 5146 203 5131 5175 4981
subst 4998 5138 5132 5144 5176
subst 4998 5132 5001 5137 5177
subst 4998 5001 5003 5130 5178
subst 4988 4895 121 4997 5179
mp 4901 4986 5180
intro 5181
+ 312 245
= 4903 5183
= 4903 1
+ 17 249
+ 226 5186
+ 227 5187
* 17 4895
+ 5189 226
* 106 4990
+ 5191 245
= 1 5192
= 5192 1
+ 227 5186
+ 5195 226
+ 106 505
+ 226 5197
+ 5198 245
= 5199 1
+ 5186 226
+ 227 5201
+ 5197 245
+ 226 5203
= 5204 411
= 5203 1
+ 17 4999
+ 106 427
= 5208 3190
spec 1347 226 1348
spec 5209 249 5210
+ 17 4897
+ 106 4902
= 5213 107
refl 5212
law 5215
subst 5214 4897 4999 5141 5216
+ 5197 1
+ 106 507
= 5218 5219
+ 1471 1
= 5221 1344
all 5222
spec 23 17 351
spec 5223 249 5224
spec 5220 226 5225
subst 5206 5212 5207 5217 5226
subst 5206 5207 5187 5211 5227
refl 5202
law 5229
subst 5205 5201 5187 5228 5230
+ 5198 1
+ 226 5218
= 5232 5233
spec 974 5186 975
spec 5234 226 5235
subst 5200 5202 5188 5231 5236
= 5192 578
= 5191 1
* 17 1297
* 106 1300
= 5241 1
+ 227 249
+ 17 5243
+ 106 411
+ 226 107
= 5245 5246
spec 1347 227 1348
spec 5247 249 5248
* 17 1296
+ 1553 5250
* 106 1299
+ 1416 5252
= 5253 1
+ 17 5250
+ 106 5252
= 5256 107
= 5252 1
+ 70 249
+ 129 505
= 5260 2713
refl 5259
law 5262
subst 5261 70 227 653 5263
* 121 8
+ 361 659
= 5265 5266
all 5267
spec 74 17 351
spec 5268 1 5269
spec 5073 106 5270
subst 5258 5259 5243 5264 5271
refl 5255
law 5273
subst 5257 5250 5243 5272 5274
+ 1 5252
= 5253 5276
refl 5251
law 5278
subst 5277 1553 17 1560 5279
subst 5254 5255 5244 5275 5280
* 106 1315
+ 1416 312
= 5282 5283
spec 5268 51 5269
spec 5284 1296 5285
subst 5242 5251 5244 5281 5286
subst 5242 5244 5195 5249 5287
= 5191 312
refl 5189
law 5290
subst 5289 4895 1297 5121 5291
subst 5239 5240 5195 5288 5292
refl 5190
law 5294
subst 5238 5189 5195 5293 5295
subst 5194 5196 5188 5237 5296
subst 5193 5190 5188 5297 5295
+ 227 17
+ 5299 4999
+ 245 505
+ 3265 5301
= 5302 1
+ 227 5207
+ 106 5301
+ 226 5305
= 5306 411
refl 5304
law 5308
subst 5307 5207 5187 5211 5309
+ 3265 1
= 5311 5246
spec 974 17 975
spec 5312 4999 5313
subst 5303 5304 5188 5310 5314
+ 5299 4897
+ 3265 4902
= 5317 5311
refl 5316
law 5319
subst 5318 4897 4999 5141 5320
= 4903 5145
= 213 1
* 106 1455
= 5324 1
+ 17 227
spec 1390 227 1391
+ 1416 129
= 5328 1
+ 17 70
+ 106 129
= 5331 107
refl 5330
law 5333
subst 5332 70 227 653 5334
= 5328 657
refl 5089
law 5337
subst 5336 1553 17 1560 5338
subst 5329 5330 5326 5335 5339
spec 5284 1 5285
subst 5325 5089 5326 5340 5341
subst 5325 5326 5299 5327 5342
= 213 312
refl 202
law 5345
subst 5344 175 1315 5119 5346
subst 5323 5088 5299 5343 5347
subst 5322 202 5299 5348 4977
subst 5185 5316 5300 5321 5349
subst 5185 5300 5188 5315 5350
subst 5185 5188 5190 5298 5351
subst 5184 4895 121 4997 5352
mp 4899 5182 5353
intro 5354
+ 1814 5
= 1 5356
= 5356 1
= 5356 13
= 1814 1
subst 5360 1259 1466 1494 1507
refl 240
law 5362
subst 5359 239 1466 5361 5363
subst 5358 1467 1297 1491 5364
subst 5357 240 1297 5365 5363
subst 5096 1297 240 5366 5121
subst 5096 240 121 351 5367
mp 4896 5355 5368
mp 111 351 5369
intro 5370
gen 5371
mp 243 351 5372
intro 5373
dne 5374
intro 5375
intro 5376
gen 5377
gen 5378
gen 5379
gen 5380
mp 266 4894 5381
intro 5382
= 4742 2687
imp 5384 83
all 5385
imp 5386 83
+ 2051 2104
= 4754 5388
imp 5389 83
all 5390
imp 5391 83
* 1 6
+ 4701 5393
= 5394 2687
spec 5390 5393 351
+ 659 915
* 5 150
+ 5397 5398
+ 312 2104
= 5399 5400
= 1 337
+ 311 150
= 1 5403
refl 4990
law 5405
subst 5404 4990 311 351 5406
refl 311
law 5408
subst 5402 311 4990 5407 5409
* 121 5403
+ 5411 2659
+ 5412 5398
* 1 5403
+ 5414 2104
= 5413 5415
= 1 1471
refl 107
law 5418
subst 5417 107 17 351 5419
subst 1883 17 107 5420 1889
* 1471 311
+ 5411 5422
+ 5423 5398
= 5424 1
+ 505 505
+ 106 5426
+ 226 5427
+ 596 5428
+ 64 5429
+ 1 5430
* 107 4990
+ 5432 505
* 1471 5403
+ 5434 2104
= 1 5435
= 5435 1
+ 596 5198
+ 64 5438
+ 1 5439
+ 5440 505
+ 121 2104
+ 245 5442
+ 1824 5443
+ 230 5444
+ 5 5445
+ 5446 2104
= 5447 1
+ 5439 505
+ 1 5449
+ 5445 2104
+ 5 5451
= 5452 8
= 5451 1
+ 5438 505
+ 64 5455
+ 5444 2104
+ 230 5457
= 5458 5019
= 5457 1
+ 5198 505
+ 596 5461
+ 5443 2104
+ 1824 5463
+ 1824 1
= 5464 5465
= 5463 1
+ 5197 505
+ 226 5468
+ 5442 2104
+ 245 5470
= 5471 427
+ 5442 1
+ 121 2106
= 5473 5474
spec 2498 505 2499
spec 5475 505 5476
refl 5469
law 5478
subst 5472 5468 5427 5477 5479
+ 5443 1
+ 245 5473
= 5481 5482
spec 958 5197 959
spec 5483 505 5484
subst 5467 5469 5428 5480 5485
refl 5462
law 5487
subst 5466 5461 5428 5486 5488
+ 5444 1
+ 1824 5481
= 5490 5491
+ 1844 5
+ 5493 1
+ 1844 8
= 5494 5495
all 5496
spec 23 596 351
spec 5497 5198 5498
spec 5492 505 5499
subst 5460 5462 5429 5489 5500
refl 5456
law 5502
subst 5459 5455 5429 5501 5503
+ 5445 1
+ 230 5490
= 5505 5506
spec 5036 5438 5037
spec 5507 505 5508
subst 5454 5456 5430 5504 5509
refl 5450
law 5511
subst 5453 5449 5430 5510 5512
+ 5446 1
+ 5 5505
= 5514 5515
spec 22 5439 1627
spec 5516 505 5517
subst 5448 5450 5431 5513 5518
+ 1 2104
= 5435 5520
= 5434 1
* 1296 1300
+ 51 4398
* 1299 5524
= 5525 1
+ 64 596
+ 1 5527
+ 5528 5198
+ 230 1824
+ 5 5530
+ 5531 5443
= 5532 1
+ 5527 5198
+ 1 5534
+ 5530 5443
+ 5 5536
= 5537 8
+ 5530 1
+ 230 5465
= 5539 5540
spec 5036 596 5037
spec 5541 5198 5542
refl 5535
law 5544
subst 5538 5534 5439 5543 5545
+ 5531 1
+ 5 5539
= 5547 5548
spec 22 5527 1627
spec 5549 5198 5550
subst 5533 5535 5440 5546 5551
* 1 1300
+ 5553 5241
* 5 5524
* 121 5524
+ 5555 5556
= 5557 1
+ 5528 5241
+ 5531 5556
= 5560 5547
= 5556 1
+ 226 505
+ 106 5563
+ 121 427
+ 245 122
= 5565 5566
spec 1652 226 1653
spec 5567 505 5568
* 121 4398
+ 1044 5570
= 5571 1
+ 121 5570
= 5573 122
= 5570 1
+ 127 2104
= 5576 5520
refl 5260
law 5578
subst 5577 129 226 662 5579
* 121 25
+ 127 659
= 5581 5582
* 311 8
* 311 5
+ 5585 1065
= 5584 5586
all 5587
spec 74 106 351
spec 5588 5 5589
spec 5583 121 5590
subst 5575 5260 5563 5580 5591
refl 5256
law 5593
subst 5574 5252 5563 5592 5594
+ 1 5570
= 5571 5596
refl 5253
law 5598
subst 5597 1416 106 1424 5599
subst 5572 5256 5564 5595 5600
* 121 1315
+ 1044 659
= 5602 5603
spec 5588 51 5589
spec 5604 1299 5605
subst 5562 5253 5564 5601 5606
subst 5562 5564 5198 5569 5607
refl 5559
law 5609
subst 5561 5241 5198 5608 5610
+ 1 5556
= 5557 5612
= 5555 1
* 1 1299
+ 52 5615
* 5 4398
+ 1418 5617
= 5618 1
+ 1 5615
+ 5 5617
= 5621 8
* 5 25
+ 230 59
= 5623 5624
spec 74 1 351
spec 73 5 5626
spec 5625 121 5627
refl 5620
law 5629
subst 5622 5615 5527 5628 5630
+ 1 5617
= 5618 5632
refl 5616
law 5634
subst 5633 52 1 1430 5635
subst 5619 5620 5528 5631 5636
= 5148 5153
spec 73 51 5626
spec 5638 1299 5639
subst 5614 5616 5528 5637 5640
refl 5554
law 5642
subst 5613 5553 5528 5641 5643
subst 5558 5559 5529 5611 5644
spec 1437 1300 1439
subst 5526 5554 5529 5645 5646
subst 5526 5529 5440 5552 5647
* 1296 4990
* 1299 5403
= 5650 1435
= 5403 1
+ 311 1385
= 5653 1
+ 51 4582
= 5655 1315
refl 1472
law 5657
subst 5656 1471 1299 4585 5658
spec 2187 5 2188
subst 5654 1472 1300 5659 5660
= 5403 429
= 150 1
= 1 1160
= 1160 1
= 301 175
refl 5108
law 5667
subst 5666 308 5 599 5668
addS 5 0
law 5670
subst 5665 5108 6 5669 5671
refl 303
law 5673
subst 5664 303 6 5672 5674
subst 5663 303 1455 2809 5675
subst 5662 6 1455 5676 5406
subst 5652 5097 1300 5661 5677
refl 5649
law 5679
subst 5651 4990 1300 5678 5680
= 5434 5414
refl 5432
law 5683
subst 5682 107 1296 1477 5684
subst 5522 5649 5523 5681 5685
subst 5522 5523 5440 5648 5686
refl 5433
law 5688
subst 5521 5432 5440 5687 5689
subst 5437 5441 5431 5519 5690
subst 5436 5433 5431 5691 5689
+ 1 64
+ 5429 5693
+ 2104 2104
+ 121 5695
+ 245 5696
+ 1824 5697
+ 5 230
+ 5698 5699
= 5700 1
+ 64 5428
+ 1 5702
+ 596 5703
+ 230 5697
+ 5 5705
+ 1824 5706
= 5707 1
+ 596 5702
+ 1 5709
+ 1824 5705
+ 5 5711
= 5712 8
+ 1824 5019
= 5714 5540
+ 1844 1
+ 5 5716
= 5495 5717
all 5718
spec 34 596 351
spec 5719 64 5720
spec 5715 5428 5721
refl 5710
law 5723
subst 5713 5709 5430 5722 5724
+ 1824 8
+ 5 5465
= 5726 5727
spec 5719 1 5720
spec 5728 5702 5729
subst 5708 5710 5431 5725 5730
+ 5428 5693
+ 596 5732
+ 5697 5699
+ 1824 5734
= 5735 5465
= 5734 1
+ 64 5427
+ 1 5738
+ 226 5739
+ 230 5696
+ 5 5741
+ 245 5742
= 5743 1
+ 226 5738
+ 1 5745
+ 245 5741
+ 5 5747
= 5748 8
+ 245 5019
+ 230 427
= 5750 5751
spec 920 64 921
spec 5752 5427 5753
refl 5746
law 5755
subst 5749 5745 5702 5754 5756
spec 2249 5738 2250
subst 5744 5746 5703 5757 5758
+ 5427 5693
+ 226 5760
+ 5696 5699
+ 245 5762
= 5763 427
= 5762 1
+ 64 5426
+ 1 5766
+ 106 5767
+ 230 5695
+ 5 5769
+ 121 5770
= 5771 1
+ 106 5766
+ 1 5773
+ 121 5769
+ 5 5775
= 5776 8
+ 121 5019
+ 230 122
= 5778 5779
spec 1652 64 1653
spec 5780 5426 5781
refl 5774
law 5783
subst 5777 5773 5738 5782 5784
spec 1346 5766 2480
subst 5772 5774 5739 5785 5786
+ 5426 5693
+ 106 5788
+ 5695 5699
+ 121 5790
= 5791 122
= 5790 1
+ 64 505
+ 1 5794
+ 505 5795
+ 230 2104
+ 5 5797
+ 2104 5798
= 5799 1
+ 505 5794
+ 1 5801
+ 2104 5797
+ 5 5803
= 5804 8
+ 2104 5019
+ 230 2106
= 5806 5807
* 311 337
+ 5809 8
+ 5809 1
+ 5 5811
= 5810 5812
all 5813
spec 34 505 351
spec 5814 64 5815
spec 5808 505 5816
refl 5802
law 5818
subst 5805 5801 5766 5817 5819
spec 5814 1 5815
spec 2108 5794 5821
subst 5800 5802 5767 5820 5822
+ 505 5693
+ 505 5824
+ 2104 5699
+ 2104 5826
= 5827 2106
= 5826 1
+ 505 64
+ 1 5830
+ 2104 230
+ 5 5832
= 5833 8
= 2106 5520
spec 15 505 351
spec 5835 64 5836
refl 5831
law 5838
subst 5834 5830 5794 5837 5839
spec 2108 64 5821
subst 5829 5831 5795 5840 5841
refl 5825
law 5843
subst 5828 5824 5795 5842 5844
+ 5695 1
+ 2104 2106
= 5846 5847
+ 5809 5
+ 5849 1
= 5850 5810
all 5851
spec 23 505 351
spec 5852 505 5853
spec 5848 5693 5854
subst 5793 5825 5796 5845 5855
subst 5793 5796 5767 5823 5856
refl 5789
law 5858
subst 5792 5788 5767 5857 5859
+ 5696 1
+ 121 5846
= 5861 5862
spec 2498 5426 2499
spec 5863 5693 5864
subst 5765 5789 5768 5860 5865
subst 5765 5768 5739 5787 5866
refl 5761
law 5868
subst 5764 5760 5739 5867 5869
+ 5697 1
+ 245 5861
= 5871 5872
spec 958 5427 959
spec 5873 5693 5874
subst 5737 5761 5740 5870 5875
subst 5737 5740 5703 5759 5876
refl 5733
law 5878
subst 5736 5732 5703 5877 5879
+ 5698 1
+ 1824 5871
= 5881 5882
spec 5497 5428 5498
spec 5883 5693 5884
subst 5701 5733 5704 5880 5885
subst 5701 5704 5431 5731 5886
+ 5429 5393
+ 5698 5398
= 5889 5881
= 5398 1
* 1 1455
* 5 1385
= 5893 1
+ 52 64
+ 1418 230
+ 1 230
= 5896 5897
refl 5895
law 5899
subst 5898 52 1 1430 5900
spec 5638 5 5639
subst 5894 5895 5693 5901 5902
= 5398 59
refl 5393
law 5905
subst 5904 6 1455 5676 5906
subst 5891 5892 5693 5903 5907
refl 5888
law 5909
subst 5890 5393 5693 5908 5910
+ 1 5398
= 5424 5912
* 107 121
+ 5191 5914
= 5423 1
+ 596 505
+ 5198 5917
+ 1824 2104
+ 5443 5919
= 5920 1
+ 596 5427
+ 226 5922
+ 245 5465
+ 1824 427
= 5924 5925
spec 920 596 921
spec 5926 5427 5927
+ 5197 5917
+ 226 5929
+ 5442 5919
+ 245 5931
= 5932 427
= 5931 1
+ 596 5426
+ 106 5935
+ 121 5465
+ 1824 122
= 5937 5938
spec 1652 596 1653
spec 5939 5426 5940
+ 505 5917
+ 106 5942
+ 2104 5919
+ 121 5944
= 5945 122
+ 2104 5465
+ 1824 2106
= 5947 5948
spec 5814 596 5815
spec 5949 505 5950
refl 5943
law 5952
subst 5946 5942 5935 5951 5953
spec 5475 5917 5476
subst 5934 5943 5936 5954 5955
subst 5934 5936 5922 5941 5956
refl 5930
law 5958
subst 5933 5929 5922 5957 5959
spec 5483 5917 5484
subst 5921 5930 5923 5960 5961
subst 5921 5923 5429 5928 5962
+ 5198 5914
+ 5443 5422
= 5965 5481
= 5422 1
* 1296 121
spec 1437 121 1439
= 5422 2659
refl 5914
law 5971
subst 5970 107 1296 1477 5972
subst 5967 5968 5917 5969 5973
refl 5964
law 5975
subst 5966 5914 5917 5974 5976
+ 1 5422
= 5423 5978
= 5411 1
= 5411 659
refl 5191
law 5982
subst 5981 4990 1300 5678 5983
subst 5980 5241 5198 5608 5984
refl 5915
law 5986
subst 5979 5191 5198 5985 5987
subst 5916 5964 5918 5977 5988
subst 5916 5918 5429 5963 5989
+ 5915 5393
refl 5991
law 5992
subst 5913 5915 5429 5990 5993
subst 5425 5888 5694 5911 5994
subst 5425 5694 5431 5887 5995
subst 5425 5431 5433 5692 5996
subst 5416 107 17 5421 5997
subst 5401 4990 311 5410 5998
mp 5395 5396 5999
intro 6000
mp 5392 351 6001
intro 6002
gen 6003
mp 110 351 6004
intro 6005
dne 6006
intro 6007
mp 4896 6008 5368
mp 5387 351 6009
intro 6010
gen 6011
mp 243 351 6012
intro 6013
dne 6014
intro 6015
intro 6016
gen 6017
gen 6018
gen 6019
gen 6020
mp 260 5383 6021
intro 6022
imp 126 83
= 107 121
imp 6025 83
all 6026
imp 6027 83
imp 4872 83
= 473 776
spec 180 1 351
mp 174 6031 351
+ 121 175
= 6033 311
* 106 175
+ 6035 5301
+ 202 5301
= 6036 6037
= 6035 202
* 121 175
= 6040 6035
imp 6041 4793
* 311 175
= 6043 203
= 311 5
imp 6044 6045
all 6046
spec 211 106 351
spec 6047 17 6048
spec 6042 1 6049
= 4911 214
= 4910 213
imp 6051 6052
* 311 150
+ 6054 1
= 6055 8
= 6054 5
imp 6056 6057
all 6058
spec 40 6035 351
spec 6059 202 6060
spec 6053 5301 6061
mp 6038 6062 351
mp 6039 6050 6063
intro 6064
+ 915 2104
+ 4910 6066
= 6067 1
* 106 6033
+ 245 6069
+ 311 6
* 121 6071
+ 915 6072
= 6073 1
* 17 6033
+ 505 6075
* 106 6071
+ 2104 6077
= 6078 1
+ 17 5301
+ 227 6080
+ 213 6066
= 1 6082
= 6082 1
+ 5299 5301
spec 5312 5301 5313
+ 1 6066
= 6082 6087
refl 6037
law 6089
subst 6088 202 5299 5348 6090
subst 6084 6085 6081 6086 6091
subst 6083 6037 6081 6092 6090
+ 227 5011
+ 505 6094
+ 106 915
+ 226 6096
+ 2104 6097
= 6098 1
+ 505 5011
+ 227 6100
+ 2104 6096
+ 226 6102
= 6103 411
= 6102 1
+ 17 4902
+ 106 4969
= 6107 107
spec 5835 245 5836
refl 6106
law 6110
subst 6108 4902 5301 6109 6111
+ 2104 107
+ 106 2106
= 6113 6114
spec 5814 17 5815
spec 6115 245 6116
subst 6105 6106 6080 6112 6117
refl 6101
law 6119
subst 6104 6100 6080 6118 6120
+ 2104 411
+ 226 2106
= 6122 6123
spec 5814 227 5815
spec 6124 5011 6125
subst 6099 6101 6081 6121 6126
= 6078 2106
= 6077 1
+ 51 1474
* 17 6130
+ 5 311
+ 51 6132
* 106 6133
= 6134 1
+ 227 245
+ 17 6136
spec 5247 245 5248
* 17 1474
+ 1553 6139
* 106 6132
+ 1416 6141
= 6142 1
+ 17 6139
+ 106 6141
= 6145 107
= 6141 1
+ 70 245
+ 129 915
= 6149 2648
refl 6148
law 6151
subst 6150 70 227 653 6152
spec 5073 121 5270
subst 6147 6148 6136 6153 6154
refl 6144
law 6156
subst 6146 6139 6136 6155 6157
+ 1 6141
= 6142 6159
refl 6140
law 6161
subst 6160 1553 17 1560 6162
subst 6143 6144 6137 6158 6163
spec 5284 1474 5285
subst 6135 6140 6137 6164 6165
subst 6135 6137 6094 6138 6166
= 6077 312
= 6071 1
+ 311 1455
= 6170 1
+ 51 2427
= 6172 1315
spec 638 1 639
refl 1482
law 6175
subst 6173 122 1474 6174 6176
spec 2187 1 2188
subst 6171 1482 6130 6177 6178
= 6071 429
refl 6033
law 6181
subst 6180 175 1315 5119 6182
subst 6169 1647 6130 6179 6183
refl 6075
law 6185
subst 6168 6033 6130 6184 6186
subst 6129 6131 6094 6167 6187
refl 6076
law 6189
subst 6128 6075 6094 6188 6190
subst 6079 6095 6081 6127 6191
subst 6079 6081 6037 6093 6192
+ 915 659
+ 2104 312
= 6194 6195
= 1 6071
subst 6197 6033 311 351 6182
subst 6196 311 6033 6198 351
subst 6074 6076 6037 6193 6199
+ 245 5197
+ 229 6201
= 1 6073
+ 229 5197
+ 245 6204
+ 915 418
+ 248 917
= 6206 6207
spec 2284 229 2285
spec 6208 5197 6209
= 6073 917
= 6072 1
* 106 6130
* 121 6133
= 6214 1
+ 229 505
+ 106 6216
+ 121 418
+ 248 122
= 6218 6219
spec 1652 229 1653
spec 6220 505 6221
* 106 1474
+ 1416 6223
* 121 6132
+ 1044 6225
= 6226 1
+ 106 6223
+ 121 6225
= 6229 122
= 6225 1
+ 312 505
+ 361 2104
= 6233 5520
refl 6232
law 6235
subst 6234 312 229 784 6236
spec 5588 1 5589
spec 5267 121 6238
subst 6231 6232 6216 6237 6239
refl 6228
law 6241
subst 6230 6223 6216 6240 6242
+ 1 6225
= 6226 6244
refl 6224
law 6246
subst 6245 1416 106 1424 6247
subst 6227 6228 6217 6243 6248
spec 5604 1474 5605
subst 6215 6224 6217 6249 6250
subst 6215 6217 6204 6222 6251
= 6072 659
refl 6069
law 6254
subst 6253 6033 6130 6184 6255
subst 6212 6213 6204 6252 6256
refl 6070
law 6258
subst 6211 6069 6204 6257 6259
subst 6074 6205 6202 6210 6260
subst 6203 6070 6202 6261 6259
+ 229 106
+ 6263 5301
+ 2753 6066
= 6265 1
+ 229 5305
+ 121 6066
+ 248 6268
= 6269 418
+ 121 917
= 6271 2913
spec 1652 245 1653
spec 6272 505 6273
refl 6267
law 6275
subst 6270 5305 6201 6274 6276
+ 2753 1
= 6278 6219
spec 568 106 569
spec 6279 5301 6280
subst 6266 6267 6202 6277 6281
= 6067 6087
= 4910 1
* 121 1455
= 6285 1
+ 106 229
spec 1475 229 1476
+ 1044 361
= 6289 1
+ 106 312
+ 121 361
= 6292 122
refl 6291
law 6294
subst 6293 312 229 784 6295
= 6289 788
refl 5283
law 6298
subst 6297 1416 106 1424 6299
subst 6290 6291 6287 6296 6300
spec 5604 1 5605
subst 6286 5283 6287 6301 6302
subst 6286 6287 6263 6288 6303
= 4910 659
refl 6035
law 6306
subst 6305 175 1315 5119 6307
subst 6284 5282 6263 6304 6308
refl 6036
law 6310
subst 6283 6035 6263 6309 6311
subst 6068 6264 6202 6282 6312
subst 6068 6202 6070 6262 6313
subst 6068 6070 6037 6200 6314
mp 6038 6065 6315
intro 6316
= 429 337
= 1 6
subst 1171 5 175 351 1173
refl 175
law 6321
subst 6319 175 5 6320 6322
subst 6318 5 175 6323 351
mp 6034 6317 6324
mp 224 351 6325
intro 6326
gen 6327
mp 178 6032 6328
intro 6329
dne 6330
intro 6331
= 106 121
= 121 1
= 121 122
= 1 5
refl 1
law 6337
subst 6336 1 0 351 6338
= 1 334
refl 1157
law 6341
subst 6340 1157 106 1204 6342
subst 6335 0 1 6339 6343
subst 6334 107 121 351 6344
mp 6333 351 6345
intro 6346
mp 174 6332 6347
mp 37 351 6348
intro 6349
gen 6350
mp 6027 351 6351
intro 6352
dne 6353
intro 6354
= 477 1
= 1 2712
refl 776
law 6358
subst 6357 776 231 780 6359
subst 4708 231 776 6360 351
= 1 246
refl 228
law 6363
subst 6362 228 473 581 6364
subst 6356 228 776 6361 6365
mp 6030 6355 6366
intro 6367
subst 1883 17 106 351 1889
mp 224 351 6369
intro 6370
mp 6029 6368 6371
intro 6372
= 429 5
imp 6374 83
all 6375
imp 6376 83
imp 6377 83
= 8 311
imp 6379 83
all 6380
imp 6381 83
imp 6378 6382
spec 188 106 351
spec 6383 17 6384
mp 6024 6385 351
mp 6028 6373 6386
mp 98 351 6387
intro 6388
+ 311 175
= 6390 121
+ 915 485
+ 202 6392
+ 6035 6392
= 6393 6394
= 202 6035
= 6035 6040
imp 6397 6333
= 6040 203
= 121 5
imp 6399 6400
all 6401
spec 211 17 351
spec 6402 106 6403
spec 6398 1 6404
= 214 4911
= 213 4910
imp 6406 6407
= 4943 8
= 4934 5
imp 6409 6410
all 6411
spec 40 202 351
spec 6412 6035 6413
spec 6408 6392 6414
mp 6395 6415 351
mp 6396 6405 6416
subst 1883 17 106 6417 1889
intro 6418
+ 2279 2051
+ 213 6420
= 6421 1
* 17 6390
+ 915 6423
+ 337 6
* 106 6425
+ 2279 6426
= 6427 1
* 106 6390
+ 485 6429
* 121 6425
+ 2051 6431
= 6432 1
+ 485 6096
+ 229 6434
+ 4910 6420
= 1 6436
= 6436 1
+ 485 915
+ 6263 6439
+ 2051 2279
+ 2753 6441
= 6442 1
+ 106 6439
+ 229 6444
+ 121 6441
+ 248 6446
= 6447 418
+ 121 2053
+ 2051 122
= 6449 6450
spec 1652 485 1653
spec 6451 915 6452
refl 6445
law 6454
subst 6448 6444 6434 6453 6455
spec 6279 6439 6280
subst 6443 6445 6435 6456 6457
+ 6263 6392
+ 2753 6420
= 6460 6278
+ 1 2279
= 2281 6462
spec 15 915 351
spec 6463 485 6464
refl 6459
law 6466
subst 6461 6392 6439 6465 6467
+ 1 6420
= 6436 6469
refl 6394
law 6471
subst 6470 6035 6263 6309 6472
subst 6438 6459 6440 6468 6473
subst 6438 6440 6435 6458 6474
subst 6437 6394 6435 6475 6472
+ 229 6096
+ 485 6477
+ 2051 418
+ 248 2053
= 6479 6480
* 121 344
+ 6482 8
+ 6482 1
+ 5 6484
= 6483 6485
all 6486
spec 34 485 351
spec 6487 229 6488
spec 6481 6096 6489
= 6432 2053
= 6431 1
+ 51 637
* 106 6493
+ 51 3547
* 121 6495
= 6496 1
+ 229 915
+ 106 6498
spec 6220 915 6221
* 106 637
+ 1416 6501
* 121 3547
+ 1044 6503
= 6504 1
+ 106 6501
+ 121 6503
= 6507 122
= 6503 1
+ 312 915
+ 361 2279
= 6511 6462
refl 6510
law 6513
subst 6512 312 229 784 6514
spec 5267 311 6238
subst 6509 6510 6498 6515 6516
refl 6506
law 6518
subst 6508 6501 6498 6517 6519
+ 1 6503
= 6504 6521
refl 6502
law 6523
subst 6522 1416 106 1424 6524
subst 6505 6506 6499 6520 6525
spec 5604 637 5605
subst 6497 6502 6499 6526 6527
subst 6497 6499 6477 6500 6528
= 6431 659
= 6425 1
+ 337 1455
= 6532 1
+ 51 3045
= 6534 1315
refl 2186
law 6536
subst 6535 429 637 3640 6537
spec 2330 1 2331
subst 6533 2186 6493 6538 6539
= 6425 433
refl 6390
law 6542
subst 6541 175 1315 5119 6543
subst 6531 2185 6493 6540 6544
refl 6429
law 6546
subst 6530 6390 6493 6545 6547
subst 6492 6494 6477 6529 6548
refl 6430
law 6550
subst 6491 6429 6477 6549 6551
subst 6433 6478 6435 6490 6552
subst 6433 6435 6394 6476 6553
+ 2279 312
+ 2051 659
= 6555 6556
= 1 6425
subst 6558 6390 121 351 6543
subst 6557 121 6390 6559 351
subst 6428 6430 6394 6554 6560
+ 17 6439
+ 227 6562
= 1 6427
+ 17 485
+ 227 6565
+ 915 6566
+ 106 2051
+ 226 6568
+ 2279 6569
= 6570 1
+ 915 6565
+ 227 6572
+ 2279 6568
+ 226 6574
= 6575 411
= 6574 1
+ 17 6392
+ 106 6420
= 6579 107
refl 6578
law 6581
subst 6580 6392 6439 6465 6582
+ 2279 107
+ 106 2281
= 6584 6585
* 311 344
+ 6587 8
+ 6587 1
+ 5 6589
= 6588 6590
all 6591
spec 34 915 351
spec 6592 17 6593
spec 6586 485 6594
subst 6577 6578 6562 6583 6595
refl 6573
law 6597
subst 6576 6572 6562 6596 6598
+ 2279 411
+ 226 2281
= 6600 6601
spec 6592 227 6593
spec 6602 6565 6603
subst 6571 6573 6563 6599 6604
= 6427 2281
= 6426 1
* 17 6493
* 106 6495
= 6609 1
+ 227 485
+ 17 6611
spec 5247 485 5248
* 17 637
+ 1553 6614
* 106 3547
+ 1416 6616
= 6617 1
+ 17 6614
+ 106 6616
= 6620 107
= 6616 1
+ 70 485
+ 129 2051
+ 1 2051
= 6624 6625
refl 6623
law 6627
subst 6626 70 227 653 6628
spec 5073 311 5270
subst 6622 6623 6611 6629 6630
refl 6619
law 6632
subst 6621 6614 6611 6631 6633
+ 1 6616
= 6617 6635
refl 6615
law 6637
subst 6636 1553 17 1560 6638
subst 6618 6619 6612 6634 6639
spec 5284 637 5285
subst 6610 6615 6612 6640 6641
subst 6610 6612 6566 6613 6642
= 6426 312
refl 6423
law 6645
subst 6644 6390 6493 6545 6646
subst 6607 6608 6566 6643 6647
refl 6424
law 6649
subst 6606 6423 6566 6648 6650
subst 6428 6567 6563 6605 6651
subst 6564 6424 6563 6652 6650
+ 5299 6439
spec 5312 6439 5313
+ 5299 6392
+ 3265 6420
= 6657 5311
refl 6656
law 6659
subst 6658 6392 6439 6465 6660
= 6421 6469
refl 6393
law 6663
subst 6662 202 5299 5348 6664
subst 6422 6656 6654 6661 6665
subst 6422 6654 6563 6655 6666
subst 6422 6563 6424 6653 6667
subst 6422 6424 6394 6561 6668
mp 6395 6419 6669
intro 6670
= 433 311
subst 6672 5 175 6323 351
mp 6391 6671 6673
mp 224 351 6674
intro 6675
gen 6676
mp 178 6032 6677
intro 6678
dne 6679
intro 6680
= 311 1
= 311 429
= 1 332
refl 334
law 6685
subst 6684 334 121 818 6686
subst 6683 0 1 6339 6687
subst 6682 122 106 351 6688
mp 4793 351 6689
intro 6690
mp 174 6681 6691
mp 37 351 6692
intro 6693
gen 6694
mp 125 351 6695
intro 6696
dne 6697
mp 98 351 6698
intro 6699
mp 6024 6389 6700
intro 6701
dne 6702
intro 6703
intro 6704
gen 6705
gen 6706
gen 6707
gen 6708
mp 238 6023 6709
intro 6710
imp 111 83
imp 4877 4859
spec 104 17 351
spec 6713 5 6714
imp 6039 224
spec 6402 5 6403
spec 6716 1 6717
+ 215 1
= 6719 213
imp 6720 83
all 6721
imp 6722 83
= 4943 5
imp 6724 83
all 6725
imp 6726 83
= 8 4934
imp 6728 83
all 6729
imp 6730 83
imp 6731 5323
imp 6727 6732
spec 196 202 351
spec 6733 203 6734
mp 219 6735 351
= 7 6
imp 6737 83
all 6738
imp 6739 83
= 25 106
imp 6741 83
all 6742
imp 6743 83
+ 4937 1
= 6745 361
imp 6746 83
all 6747
imp 6748 83
imp 168 6749
imp 6028 6750
= 122 311
imp 6752 83
all 6753
imp 6754 83
= 128 5585
imp 6756 83
all 6757
imp 6758 83
imp 102 6759
imp 6755 6760
all 6761
= 429 106
imp 6763 83
all 6764
imp 6765 83
+ 1963 1
= 6767 129
imp 6768 83
all 6769
imp 6770 83
imp 102 6771
imp 6766 6772
all 6773
all 6774
spec 138 5 351
spec 6775 17 6776
spec 6762 175 6777
spec 6751 175 6778
imp 4859 83
= 8 121
imp 6781 83
all 6782
imp 6783 83
imp 6780 6784
spec 188 17 351
spec 6785 5 6786
mp 6712 6787 351
mp 6744 6779 6788
spec 86 175 351
mp 6740 6789 6790
mp 6723 6736 6791
mp 204 6718 6792
mp 37 6715 6793
mp 111 351 6794
intro 6795
mp 111 351 351
intro 6797
mp 6712 6796 6798
intro 6799
dne 6800
intro 6801
gen 6802
gen 6803
gen 6804
mp 223 6711 6805
intro 6806
= 203 202
imp 6396 4872
imp 6028 6809
= 6035 203
= 106 5
imp 6811 6812
imp 4855 6813
all 6814
spec 208 5 351
spec 6815 17 6816
spec 6810 1 6817
mp 6744 6818 6788
= 1 213
subst 6820 202 203 351 5346
mp 6808 6819 6821
subst 1171 5 17 6822 1173
mp 37 351 6823
intro 6824
imp 126 6716
imp 4926 6401
all 6827
spec 208 17 351
spec 6828 5 6829
spec 6826 1 6830
mp 111 6831 351
mp 204 6832 351
mp 37 351 6833
intro 6834
mp 6712 6825 6835
intro 6836
dne 6837
intro 6838
gen 6839
gen 6840
gen 6841
mp 212 6807 6842
intro 6843
= 5393 0
subst 6334 107 17 351 6344
intro 6846
+ 64 1
= 6848 0
= 5019 0
imp 6850 173
spec 200 64 351
spec 6851 1 6852
+ 230 5
= 6854 1
= 1 5398
mulS 1 5
law 6857
subst 6856 5393 6848 6858 5906
subst 6855 5393 0 351 6859
mp 6849 6853 6860
mp 173 6847 6861
intro 6862
+ 213 5393
+ 213 0
= 6864 6865
= 5912 309
= 5398 0
imp 6867 6868
* 17 239
+ 1 6870
= 6871 13
= 6870 5
imp 6872 6873
all 6874
spec 46 5393 351
spec 6875 0 6876
spec 6869 213 6877
+ 4934 5398
= 6879 1
* 107 6
* 1471 150
= 6882 1
= 4937 1
+ 4934 0
= 1 6885
add0 213
law 6887
refl 6865
law 6889
subst 6886 6865 213 6888 6890
= 1 4934
refl 213
law 6893
subst 6892 213 215 351 6894
subst 6884 213 6865 6891 6895
* 1 150
= 6882 6897
refl 6881
law 6899
subst 6898 107 17 351 6900
subst 6883 215 6865 6896 6901
+ 64 3265
+ 1 6903
= 1 6882
* 1296 1455
* 1299 1385
= 6907 1
+ 5693 3265
+ 5699 1
+ 5 5019
= 6910 6911
spec 22 64 1627
spec 6912 3265 6913
+ 5892 5324
* 121 1385
+ 5893 6916
= 6917 1
+ 5693 5324
+ 5699 6916
= 6920 6910
= 6916 1
+ 1044 127
= 6923 1
+ 121 127
= 6925 122
refl 5331
law 6927
subst 6926 129 226 662 6928
= 6923 2657
refl 5328
law 6931
subst 6930 1416 106 1424 6932
subst 6924 5331 3279 6929 6933
spec 5604 5 5605
subst 6922 5328 3279 6934 6935
subst 6922 3279 3265 3280 6936
refl 6919
law 6938
subst 6921 5324 3265 6937 6939
+ 1 6916
= 6917 6941
refl 6915
law 6943
subst 6942 5892 5693 5903 6944
subst 6918 6919 6909 6940 6945
spec 1437 1455 1439
subst 6908 6915 6909 6946 6947
subst 6908 6909 6904 6914 6948
* 1296 6
* 1299 150
= 6951 1435
refl 6950
law 6953
subst 6952 6 1455 5676 6954
subst 6898 107 1296 1477 6900
subst 6883 6950 6906 6955 6956
subst 6883 6906 6904 6949 6957
subst 6905 6881 6904 6958 6900
+ 3265 5693
+ 245 121
+ 6961 5699
= 6962 1
+ 64 106
+ 1 6964
+ 226 6965
+ 5 900
+ 245 6967
= 6968 1
+ 226 6964
+ 1 6970
+ 245 900
+ 5 6972
= 6973 8
spec 5752 106 5753
refl 6971
law 6976
subst 6974 6970 6903 6975 6977
spec 2249 6964 2250
subst 6969 6971 6904 6978 6979
+ 106 5693
+ 226 6981
+ 121 5699
+ 245 6983
= 6984 427
= 6983 1
+ 106 64
+ 1 6987
+ 5 939
= 6989 8
spec 1475 64 1476
refl 6988
law 6992
subst 6990 6987 6964 6991 6993
spec 1346 64 2480
subst 6986 6988 6965 6994 6995
refl 6982
law 6997
subst 6985 6981 6965 6996 6998
+ 6961 1
= 7000 5566
spec 958 106 959
spec 7001 5693 7002
subst 6963 6982 6966 6999 7003
subst 6963 6966 6904 6980 7004
+ 3265 5393
+ 6961 5398
= 7007 7000
refl 7006
law 7009
subst 7008 5393 5693 5908 7010
= 6879 5912
= 4934 1
= 4934 659
subst 7014 6 1455 5676 6894
subst 7013 5324 3265 6937 7015
refl 6864
law 7017
subst 7012 213 3265 7016 7018
subst 6880 7006 6960 7011 7019
subst 6880 6960 6904 7005 7020
subst 6880 6904 6881 6959 7021
subst 6880 6881 6865 6902 7022
mp 6866 6878 7023
mp 6845 6863 7024
mp 224 351 7025
intro 7026
gen 7027
mp 110 351 7028
intro 7029
dne 7030
intro 7031
intro 7032
gen 7033
gen 7034
gen 7035
mp 209 6844 7036
intro 7037
+ 5 175
= 7039 0
= 175 0
imp 7040 7041
imp 199 7042
all 7043
= 309 0
= 0 0
imp 7045 7046
ind 199
refl 0
law 7049
intro 7050
mp 7047 7048 7051
= 9 0
nz 8
law 7054
s 18
= 7056 1
+ 17 6
= 1 7058
addS 5 1
law 7060
refl 7039
law 7062
subst 7059 7039 9 7061 7063
subst 7057 7039 0 351 7064
mp 7053 7055 7065
intro 7066
dne 7067
intro 7068
intro 7069
gen 7070
mp 7044 7052 7071
gen 7072
mp 201 7038 7073
intro 7074
= 151 17
imp 7076 83
all 7077
imp 7078 83
spec 163 5 351
= 240 17
imp 7081 83
all 7082
imp 7083 83
imp 102 4695
imp 7084 7085
= 1815 17
imp 7087 83
all 7088
imp 7089 83
imp 102 4876
imp 7090 7091
all 7092
spec 119 6 351
spec 7093 1 7094
spec 7086 5 7095
mp 169 4700 351
mp 168 7096 7097
mp 186 7098 351
mp 7079 7080 7099
intro 7100
dne 7101
intro 7102
intro 7103
gen 7104
gen 7105
mp 197 7075 7106
intro 7107
= 1815 106
imp 7109 83
all 7110
imp 7111 83
spec 7110 1 351
+ 121 17
= 1 7114
refl 140
law 7116
subst 7115 140 17 351 7117
subst 1883 17 140 7118 1889
= 5356 122
subst 4991 4895 1297 5121 4993
subst 5358 1297 4895 7121 5365
subst 7120 175 5 6320 7122
subst 5358 140 17 7119 7123
mp 7081 7113 7124
intro 7125
mp 7112 351 7126
intro 7127
gen 7128
mp 178 6032 7129
intro 7130
dne 7131
mp 7084 351 7132
intro 7133
= 106 107
subst 7135 0 1 6339 1182
subst 4877 25 5 351 7136
mp 37 351 7137
intro 7138
dne 7139
mp 7084 351 7140
intro 7141
mp 174 7134 7142
intro 7143
dne 7144
mp 7084 351 7145
intro 7146
gen 7147
mp 101 351 7148
intro 7149
dne 7150
intro 7151
intro 7152
gen 7153
gen 7154
mp 193 7108 7155
intro 7156
imp 168 83
= 8 150
imp 7159 83
all 7160
imp 7161 83
imp 7158 7162
all 7163
imp 188 7164
all 7165
imp 91 83
imp 198 83
all 7168
imp 7169 83
imp 7167 7170
all 7171
ind 188
spec 91 1 351
mp 91 351 7174
intro 7175
dne 7176
intro 7177
gen 7178
mp 7172 7173 7179
= 25 239
imp 7181 83
all 7182
imp 7183 83
= 8 1814
imp 7185 83
all 7186
imp 7187 83
= 8 106
imp 7189 83
all 7190
imp 7191 83
spec 157 1 351
spec 156 17 7193
imp 115 83
spec 6785 1 351
= 1815 6
imp 7197 83
all 7198
imp 7199 83
imp 4859 7200
spec 157 17 351
spec 7201 1 7202
mp 115 7203 351
subst 4876 175 5 6320 7204
mp 7084 351 7205
intro 7206
mp 7195 7196 7207
mp 7192 7194 7208
subst 7188 175 5 6320 7209
mp 7184 351 7210
intro 7211
gen 7212
mp 178 6032 7213
intro 7214
dne 7215
mp 7162 351 7216
intro 7217
= 8 239
imp 7219 83
all 7220
imp 7221 83
spec 91 6 351
subst 7222 0 1 6339 7223
mp 7162 351 7224
intro 7225
mp 174 7218 7226
intro 7227
dne 7228
intro 7229
gen 7230
intro 7231
gen 7232
mp 7166 7180 7233
mp 189 7157 7234
intro 7235
imp 7041 83
= 6 175
imp 7238 83
all 7239
imp 7240 83
imp 7237 7241
imp 180 7242
all 7243
imp 7046 83
= 0 175
imp 7246 83
all 7247
imp 7248 83
imp 7245 7249
ind 180
mp 7046 351 7050
intro 7252
dne 7253
intro 7254
mp 7250 7251 7255
= 175 175
spec 7239 1 351
mp 7257 7258 6322
intro 7259
intro 7260
intro 7261
gen 7262
mp 7244 7256 7263
mp 181 7236 7264
intro 7265
mp 168 7096 351
spec 104 1 351
spec 103 5 7268
mp 6336 7269 4717
mp 186 7267 7270
mp 7079 7080 7271
intro 7272
intro 7273
gen 7274
gen 7275
mp 172 7266 7276
intro 7277
nz 1
law 7279
= 7039 308
+ 1 6
= 7282 309
= 6 0
imp 7283 7284
+ 1 150
= 7286 13
= 150 5
imp 7287 7288
all 7289
spec 46 175 351
spec 7290 0 7291
spec 7285 5 7292
= 7058 1
+ 150 5
= 7295 1
subst 1135 308 5 599 1137
subst 7296 5 308 7297 351
+ 51 13
= 1 7295
+ 1385 5
= 7301 1
+ 51 18
= 7303 1315
refl 1485
law 7305
subst 7304 8 13 1216 7306
+ 1385 1
= 7308 1328
spec 1487 5 1488
spec 7309 1 7310
subst 7302 1485 7299 7307 7311
= 7295 13
refl 7
law 7314
subst 7313 6 1455 5676 7315
subst 7296 1484 7299 7312 7316
subst 7300 7 7299 7317 7315
+ 17 1455
= 7319 1
spec 1329 1 1330
subst 7320 1485 7299 7307 7321
= 7058 25
subst 7323 175 1315 5119 7063
subst 7294 1611 7299 7322 7324
subst 7294 7299 7 7318 7325
subst 7294 7 308 7298 7326
mp 7281 7293 7327
mp 7041 7280 7328
mp 83 351 7329
intro 7330
gen 7331
mp 161 351 7332
intro 7333
dne 7334
intro 7335
gen 7336
mp 164 7278 7337
intro 7338
= 240 150
imp 7340 83
all 7341
imp 7342 83
spec 7341 1 351
+ 239 5
= 7345 175
= 1 140
refl 25
law 7348
subst 7347 25 5 351 7349
subst 1171 5 25 7350 1173
= 7345 1
+ 51 42
s 25
s 140
= 1 7355
= 7355 1
+ 42 51
+ 5 106
+ 7359 51
= 7360 1
+ 1 1385
spec 1612 17 1614
+ 1 1160
+ 5 1259
= 7365 8
refl 7364
law 7367
subst 7366 1160 1385 1392 7368
+ 7359 1
= 7370 1318
spec 22 17 1627
spec 7371 51 7372
subst 7361 7364 7362 7369 7373
subst 7361 7362 7353 7363 7374
s 42
= 1 7360
+ 42 0
s 7378
+ 7359 0
s 7380
= 7381 175
add0 42
law 7383
refl 7379
law 7385
subst 7382 7378 42 7384 7386
addS 42 0
law 7388
subst 7361 7379 7376 7387 7389
refl 7358
law 7391
subst 7377 7358 7376 7390 7392
= 7355 175
spec 1390 1 1391
refl 7354
law 7396
subst 7394 25 42 7395 7397
subst 7357 7376 7358 7393 7398
subst 7357 7358 7353 7375 7399
subst 7356 7354 7353 7400 7397
+ 1466 5
= 7402 1
+ 51 140
= 7404 1315
refl 1328
law 7406
subst 7405 25 42 7395 7407
= 1467 1355
spec 1487 17 1488
spec 7409 1 7410
subst 7403 1328 7353 7408 7411
= 7345 13
= 239 1
= 1 1259
= 1259 1
= 1158 175
refl 301
law 7418
subst 7417 300 17 1179 7419
addS 17 0
law 7421
subst 7416 301 150 7420 7422
refl 1160
law 7424
subst 7415 1160 150 7423 7425
subst 7414 1160 1385 1392 7426
refl 151
law 7428
subst 7413 150 1385 7427 7429
subst 7352 7308 7353 7412 7430
subst 7352 7353 7354 7401 7431
subst 7346 25 5 7351 7432
mp 152 7344 7433
intro 7434
mp 7343 351 7435
intro 7436
gen 7437
mp 101 351 7438
intro 7439
dne 7440
intro 7441
gen 7442
gen 7443
mp 158 7339 7444
intro 7445
spec 124 1 351
+ 107 5
= 7448 18
= 5221 107
= 1471 106
imp 7450 7451
+ 4582 1
= 7453 8
= 4582 5
imp 7454 7455
all 7456
spec 40 107 351
spec 7457 17 7458
spec 7452 5 7459
+ 1471 17
= 7461 1
+ 1 7359
+ 7114 5
= 1 7464
= 7464 1
+ 17 121
+ 7467 5
= 7468 1
+ 5 1296
spec 32 106 1322
+ 17 1471
= 7472 25
refl 1318
law 7474
subst 7473 107 1296 1477 7475
+ 7467 1
+ 17 122
= 7477 7478
spec 1367 106 1368
spec 7479 1 7480
subst 7469 1318 7470 7476 7481
subst 7469 7470 7463 7471 7482
= 7464 13
spec 1475 5 1476
refl 141
law 7486
subst 7484 140 7359 7485 7487
subst 7466 7370 7463 7483 7488
subst 7465 141 7463 7489 7487
+ 1296 5
+ 1299 17
= 7492 1
+ 1 140
+ 5 7114
= 7495 8
refl 7494
law 7497
subst 7496 140 7359 7485 7498
+ 1299 1
= 7500 1345
spec 22 106 1627
spec 7501 5 7502
subst 7493 7494 7463 7499 7503
= 7461 42
refl 7448
law 7506
subst 7505 107 1296 1477 7507
subst 7462 7491 7463 7504 7508
subst 7462 7463 141 7490 7509
subst 7462 141 18 351 7510
mp 7449 7460 7511
mp 108 7447 7512
intro 7513
mp 126 351 7514
intro 7515
gen 7516
mp 144 351 7517
intro 7518
dne 7519
intro 7520
gen 7521
gen 7522
gen 7523
mp 149 7446 7524
intro 7525
+ 1958 1
= 7527 127
imp 7528 83
all 7529
imp 7530 83
* 337 121
+ 7532 1
= 7533 1958
imp 7534 83
all 7535
imp 7536 83
+ 226 659
+ 1958 7538
= 7539 127
spec 7535 7538 351
+ 245 64
+ 7532 7542
= 7543 229
+ 337 17
= 1 7545
refl 2427
law 7547
subst 7546 2427 121 351 7548
subst 4989 121 2427 7549 4996
* 7545 5
+ 245 7551
+ 7532 7552
* 7545 1
= 7553 7554
= 7553 1
+ 226 915
+ 2659 7557
+ 64 7558
* 2427 107
* 7545 1471
= 1 7561
= 7561 1
* 6132 1296
+ 17 337
* 7565 1299
= 7566 1
+ 2659 915
+ 5046 7568
+ 230 245
+ 1848 2279
+ 7570 7571
= 7572 1
+ 226 7568
+ 64 7574
+ 245 7571
+ 230 7576
= 7577 5019
+ 1848 1
+ 245 7579
+ 1848 427
= 7580 7581
spec 920 2659 921
spec 7582 915 7583
refl 7575
law 7585
subst 7578 7574 7558 7584 7586
+ 7570 1
= 7588 5751
spec 5036 226 5037
spec 7589 7568 7590
subst 7573 7575 7559 7587 7591
* 311 1296
+ 5053 7593
* 337 1299
+ 5055 7595
= 7596 1
+ 5046 7593
+ 7570 7595
= 7599 7588
= 7595 1
+ 1065 1958
* 337 5
+ 7603 7532
= 7604 1
+ 2659 1958
+ 1848 7532
= 7607 7579
= 719 4811
spec 66 311 351
spec 7609 106 7610
refl 7606
law 7612
subst 7608 1958 915 7611 7613
+ 1 7532
= 7604 7615
spec 7609 1 7610
refl 7602
law 7618
subst 7616 1065 2659 7617 7619
subst 7605 7606 7568 7614 7620
* 337 8
+ 7603 719
= 7622 7623
* 344 8
* 344 5
+ 7626 2424
= 7625 7627
all 7628
spec 74 311 351
spec 7629 1 7630
spec 7624 106 7631
subst 7601 7602 7568 7621 7632
refl 7598
law 7634
subst 7600 7593 7568 7633 7635
+ 1 7595
= 7596 7637
refl 7594
law 7639
subst 7638 5053 5046 5078 7640
subst 7597 7598 7569 7636 7641
* 7565 1
+ 70 719
= 7643 7644
spec 1576 311 1577
spec 7645 1296 7646
subst 7567 7594 7569 7642 7647
subst 7567 7569 7559 7592 7648
* 6132 107
* 7565 1471
= 7651 7643
refl 7650
law 7653
subst 7652 107 1296 1477 7654
* 1 1471
= 7561 7656
spec 526 5 527
refl 7560
law 7659
subst 7657 2427 6132 7658 7660
subst 7563 7650 7564 7655 7661
subst 7563 7564 7559 7649 7662
subst 7562 7560 7559 7663 7660
+ 2659 226
+ 64 7665
+ 915 7666
+ 1848 245
+ 230 7668
+ 2279 7669
= 7670 1
+ 915 7665
+ 64 7672
+ 2279 7668
+ 230 7674
= 7675 5019
= 7674 1
+ 915 226
+ 2659 7678
+ 2279 245
+ 1848 7680
= 7681 7579
spec 6463 226 6464
refl 7679
law 7684
subst 7682 7678 7557 7683 7685
+ 2279 7579
+ 1848 2281
= 7687 7688
spec 6592 2659 6593
spec 7689 226 7690
subst 7677 7679 7558 7686 7691
refl 7673
law 7693
subst 7676 7672 7558 7692 7694
+ 2279 5019
+ 230 2281
= 7696 7697
spec 6592 64 6593
spec 7698 7665 7699
subst 7671 7673 7559 7695 7700
+ 226 2428
+ 915 7702
+ 2279 7552
= 7704 2281
= 7552 1
+ 64 2659
+ 226 7707
+ 230 1848
+ 245 7709
= 7710 1
+ 226 2659
+ 64 7712
+ 245 1848
+ 230 7714
= 7715 5019
spec 579 2659 580
refl 7713
law 7718
subst 7716 7712 7665 7717 7719
spec 5752 2659 5753
subst 7711 7713 7666 7720 7721
= 7552 427
= 7551 1
* 6132 1
* 7565 5
= 7726 1
+ 59 1065
+ 69 7603
= 7729 1
+ 64 1065
+ 230 7603
= 7732 5019
refl 7731
law 7734
subst 7733 1065 2659 7617 7735
+ 1 7603
= 7729 7737
refl 7728
law 7739
subst 7738 59 64 5067 7740
subst 7730 7731 7707 7736 7741
spec 7645 1 7646
subst 7727 7728 7707 7742 7743
= 7551 64
refl 2428
law 7746
subst 7745 2427 6132 7658 7747
subst 7724 7725 7707 7744 7748
refl 7702
law 7750
subst 7723 2428 7707 7749 7751
subst 7706 7708 7666 7722 7752
refl 7703
law 7754
subst 7705 7702 7666 7753 7755
+ 1 7552
= 7553 7757
+ 1958 7702
refl 7759
law 7760
subst 7758 1958 915 7611 7761
subst 7556 7703 7667 7756 7762
subst 7556 7667 7559 7701 7763
subst 7556 7559 7560 7664 7764
subst 7555 107 17 5421 7765
subst 7544 2427 121 7550 7766
mp 7540 7541 7767
intro 7768
mp 7537 351 7769
intro 7770
gen 7771
mp 110 351 7772
intro 7773
dne 7774
mp 7531 351 7775
intro 7776
gen 7777
mp 125 351 7778
intro 7779
dne 7780
intro 7781
intro 7782
gen 7783
gen 7784
gen 7785
gen 7786
mp 139 7526 7787
intro 7788
= 1344 17
spec 6764 8 351
+ 311 18
= 7792 1
= 7792 13
= 1 4582
refl 1471
law 7796
subst 7795 1471 106 351 7797
subst 1897 106 1471 7798 1899
+ 4582 5
= 1 7800
= 7800 1
+ 4398 5
= 7803 1
+ 5 1474
spec 32 121 1322
+ 17 2427
= 7807 25
refl 1345
law 7809
subst 7808 122 1474 6174 7810
spec 4417 1 4418
subst 7804 1345 7805 7811 7812
subst 7804 7805 4395 7806 7813
= 7800 13
refl 5221
law 7816
subst 7815 1471 1299 4585 7817
subst 7802 7500 4395 7814 7818
subst 7801 5221 4395 7819 7817
= 7792 429
refl 1344
law 7822
subst 7821 8 13 1216 7823
subst 7793 4575 4395 4590 7824
subst 7793 4395 5221 7820 7825
subst 7794 1471 106 7799 7826
subst 7793 107 17 5421 7827
mp 7790 7791 7828
intro 7829
mp 6766 351 7830
intro 7831
gen 7832
mp 110 351 7833
intro 7834
dne 7835
mp 4855 351 7836
intro 7837
gen 7838
mp 110 351 7839
intro 7840
dne 7841
intro 7842
intro 7843
gen 7844
gen 7845
gen 7846
mp 120 7789 7847
intro 7848
= 308 1
spec 100 0 351
= 300 1
subst 7852 5 1 351 599
mp 7850 7851 7853
intro 7854
intro 7855
gen 7856
gen 7857
mp 105 7849 7858
intro 7859
= 1837 175
spec 94 51 351
subst 6319 175 1315 5119 6322
subst 5106 1315 175 7863 5104
mp 7861 7862 7864
intro 7865
gen 7866
mp 97 7860 7867
intro 7868
spec 89 1 351
spec 3 1 351
mp 3 7870 7871
intro 7872
gen 7873
mp 92 7869 7874
intro 7875
= 309 1
spec 84 0 351
mp 7877 7878 587
intro 7879
gen 7880
mp 87 7876 7881
intro 7882
* 1245 5
= 7884 1
* 1 18
* 5 1245
= 7887 1
+ 227 64
+ 226 230
= 7890 1
+ 70 64
+ 129 230
+ 129 1
= 7893 7894
spec 66 1 351
spec 65 5 7896
refl 7892
law 7898
subst 7895 64 59 7897 7899
= 7890 5897
spec 65 17 7896
refl 7889
law 7903
subst 7901 227 70 7902 7904
subst 7891 7892 77 7900 7905
* 5 107
+ 226 59
= 7907 7908
spec 73 17 5626
spec 7909 5 7910
subst 7888 7889 77 7906 7911
* 1245 1
* 1 1245
= 7913 7914
spec 66 18 351
spec 7915 1 7916
subst 7885 7886 77 7912 7917
gen 7918
gen 7919
gen 7920
mp 81 7883 7921
intro 7922
* 17 7039
+ 69 202
= 7924 7925
imp 72 7926
all 7927
* 5 309
* 5 0
+ 59 7930
= 7929 7931
ind 72
* 17 308
= 7934 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 7938 7939
* 17 0
= 1 7941
mul0 5
law 7943
refl 7930
law 7945
subst 7942 7930 0 7944 7946
refl 7937
law 7948
subst 7940 0 7930 7947 7949
= 1 7938
add0 59
law 7952
subst 7951 7937 59 7953 7949
subst 7936 7937 7931 7950 7954
= 7934 70
refl 7929
law 7957
subst 7956 309 1 587 7958
subst 7935 59 7931 7955 7959
mp 7932 7933 7960
* 106 7058
= 7962 1
* 17 9
* 106 7056
= 7965 1
+ 68 17
* 106 18
+ 7968 106
= 7969 1
+ 71 17
+ 360 129
+ 7972 106
= 7973 1
+ 70 17
+ 69 7975
+ 129 106
+ 360 7977
+ 360 1
= 7978 7979
mulS 17 1
law 7981
subst 6820 202 7975 7982 5346
refl 7976
law 7984
subst 7980 7975 202 7983 7985
+ 7972 1
+ 360 7894
= 7987 7988
+ 1962 5
+ 7990 1
+ 1962 8
= 7991 7992
all 7993
spec 23 69 351
spec 7994 70 7995
spec 7989 17 7996
subst 7974 7976 7925 7986 7997
= 7969 1296
refl 7967
law 8000
subst 7999 68 71 351 8001
subst 7970 7971 7925 7998 8002
mulS 17 8
law 8004
subst 7966 7967 7925 8003 8005
= 7962 312
refl 7924
law 8008
subst 8007 7039 9 7061 8009
subst 7963 7964 7925 8006 8010
intro 8011
gen 8012
mp 7928 7961 8013
gen 8014
gen 8015
mp 75 7923 8016
intro 8017
* 175 5
= 203 8019
imp 65 8020
all 8021
= 626 48
ind 65
= 7930 1
* 0 5
= 1 8026
spec 49 1 351
refl 48
law 8029
subst 8027 48 0 8028 8030
mul0 1
law 8032
subst 8025 0 48 8031 8033
mp 8023 8024 8034
+ 59 5
+ 69 17
= 8037 1
* 6 17
= 1 8039
spec 62 1 351
spec 61 5 8041
refl 8019
law 8043
subst 8040 8019 5131 8042 8044
= 8037 42
refl 8036
law 8047
subst 8046 59 64 351 8048
subst 8038 5131 8019 8045 8049
mulS 5 1
law 8051
subst 5147 8036 8019 8050 8052
intro 8053
gen 8054
mp 8022 8035 8055
gen 8056
mp 67 8018 8057
intro 8058
* 6 175
+ 203 175
= 8060 8061
imp 61 8062
all 8063
* 175 0
+ 626 0
= 8065 8066
ind 61
* 6 0
= 8069 1
= 0 1
+ 7930 0
= 1 8072
add0 626
law 8074
refl 8066
law 8076
subst 8073 8066 626 8075 8077
= 1 7930
refl 626
law 8080
subst 8079 626 0 8033 8081
subst 8071 626 8066 8078 8082
mul0 175
law 8084
subst 8070 0 8066 8083 8085
mp 8067 8068 8086
* 150 6
= 8088 1
+ 58 6
* 150 5
+ 8091 150
= 8092 1
+ 60 6
+ 69 5
+ 8095 150
= 8096 1
+ 60 5
s 8098
+ 8095 17
s 8100
= 8101 1
+ 8036 1
s 8103
+ 8037 5
s 8105
= 8106 1
+ 8036 175
+ 8037 6
= 8109 7282
= 1 215
subst 8111 203 8036 8052 5173
refl 8108
law 8113
subst 8110 8036 203 8112 8114
= 1 8109
addS 8036 1
law 8117
subst 8116 8108 8104 8118 8114
subst 8107 8108 8061 8115 8119
= 8101 175
+ 8095 1
+ 7939 5
= 8122 8123
+ 360 5
+ 8125 1
+ 7979 5
= 8126 8127
all 8128
spec 29 59 351
spec 8129 1 8130
spec 8124 5 8131
refl 8099
law 8133
subst 8121 8098 8103 8132 8134
subst 8102 8104 8061 8120 8135
addS 60 5
law 8137
subst 8097 8099 8061 8136 8138
= 8092 7286
refl 8090
law 8141
subst 8140 58 60 351 8142
subst 8093 8094 8061 8139 8143
mulS 6 1
law 8145
subst 8089 8090 8061 8144 8146
intro 8147
gen 8148
mp 8064 8087 8149
gen 8150
mp 63 8059 8151
intro 8152
* 51 175
= 8154 175
imp 56 8155
all 8156
* 51 0
= 8158 0
ind 56
mul0 51
law 8161
mp 8159 8160 8162
* 51 6
= 8164 1
+ 55 51
* 51 5
+ 8167 51
= 8168 1
+ 55 0
s 8170
+ 8167 0
s 8172
= 8173 1
s 55
s 8167
= 8176 175
refl 8175
law 8178
subst 8177 55 1 351 8179
= 8173 175
add0 55
law 8182
refl 8171
law 8184
subst 8181 8170 55 8183 8185
subst 8174 8175 175 8180 8186
addS 55 0
law 8188
subst 8169 8171 175 8187 8189
mulS 51 1
law 8191
subst 8165 8166 175 8190 8192
intro 8193
gen 8194
mp 8157 8163 8195
mp 57 8153 8196
intro 8197
= 1418 1
+ 626 1
+ 7930 5
= 8201 1
= 8201 13
refl 8200
law 8204
subst 8203 626 0 8033 8205
subst 8202 2 1 7871 8206
mulS 1 0
law 8208
subst 8199 8200 1 8207 8209
gen 8210
mp 54 8198 8211
intro 8212
* 0 175
= 8214 0
imp 49 8215
all 8216
* 0 0
= 8218 0
ind 49
mul0 0
law 8221
mp 8219 8220 8222
* 0 6
= 8224 1
+ 48 0
+ 8026 0
= 8227 1
add0 48
law 8229
subst 8228 48 0 351 8230
mulS 0 1
law 8232
subst 8225 8226 0 8231 8233
intro 8234
gen 8235
mp 8217 8223 8236
mp 50 8213 8237
intro 8238
= 107 25
imp 8240 224
= 122 8
imp 8242 6400
all 8243
spec 40 17 351
spec 8244 5 8245
spec 8241 1 8246
= 140 1
= 7359 1
spec 14 5 5103
subst 8249 13 8 8250 351
subst 8248 42 8 8251 7395
mp 36 8247 8252
intro 8253
gen 8254
gen 8255
gen 8256
mp 47 8239 8257
intro 8258
+ 17 175
= 8260 7039
imp 8261 37
imp 38 8262
all 8263
imp 310 98
ind 38
subst 7852 309 1 587 351
subst 4690 308 1 8267 7297
intro 8268
mp 8265 8266 8269
= 7354 9
inj 25 8
law 8272
+ 106 6
= 8274 1
subst 8275 7039 9 7061 351
= 1 8274
addS 17 1
law 8278
refl 8260
law 8280
subst 8277 8260 7354 8279 8281
subst 7357 8260 9 8276 8282
mp 8271 8273 8283
mp 36 351 8284
intro 8285
intro 8286
gen 8287
mp 8264 8270 8288
gen 8289
gen 8290
mp 41 8259 8291
intro 8292
+ 106 18
= 8294 1
+ 1245 5
= 8296 1
spec 1365 1 1369
= 8296 13
refl 19
law 8300
subst 8299 18 1211 1583 8301
subst 8297 1625 31 8298 8302
= 1 8296
+ 106 25
= 1246 8305
spec 5223 5 5224
spec 8306 1 8307
subst 8304 19 20 8308 8301
subst 8295 19 31 8303 8309
gen 8310
gen 8311
gen 8312
mp 35 8293 8313
intro 8314
+ 17 13
+ 140 17
= 1 8317
spec 5223 1 5224
spec 1366 5 8319
refl 26
law 8321
subst 8318 26 8316 8320 8322
= 8294 107
refl 20
law 8325
subst 8324 8 13 1216 8326
subst 8295 8316 26 8323 8327
subst 8297 20 26 8328 8308
gen 8329
gen 8330
gen 8331
mp 30 8315 8332
intro 8333
+ 18 175
+ 17 7039
= 8335 8336
imp 21 8337
all 8338
+ 8 0
+ 5 309
= 8340 8341
ind 21
+ 18 0
= 8344 1
= 18 25
= 1 308
refl 309
law 8348
subst 8347 309 1 587 8349
subst 8346 1 309 8350 1218
add0 8
law 8352
subst 8345 8 8341 8351 8353
mp 8342 8343 8354
+ 1245 6
= 8356 1
s 19
s 8296
= 8359 1
s 20
s 8294
= 8362 1
+ 17 9
+ 106 7056
= 8365 107
refl 8364
law 8367
subst 8366 9 7039 7064 8368
= 1 8365
addS 17 8
law 8371
subst 8370 8364 8361 8372 8368
subst 8363 8364 8336 8369 8373
= 8359 175
refl 8358
law 8376
subst 8375 19 20 351 8377
subst 8360 8361 8336 8374 8378
addS 18 1
law 8380
subst 8357 8358 8336 8379 8381
intro 8382
gen 8383
mp 8339 8355 8384
gen 8385
gen 8386
mp 24 8334 8387
intro 8388
+ 175 5
= 7039 8390
imp 14 8391
all 8392
= 309 2
ind 14
= 1 293
refl 2
law 8397
subst 8396 2 1 7871 8398
subst 7850 1 2 8399 587
mp 8394 8395 8400
s 13
+ 6 17
= 1 8403
spec 11 1 351
spec 10 5 8405
refl 8390
law 8407
subst 8404 8390 8402 8406 8408
= 7056 175
refl 9
law 8411
subst 8410 8 13 351 8412
subst 7057 8402 8390 8409 8413
subst 7294 9 8390 8414 7061
intro 8415
gen 8416
mp 8393 8401 8417
gen 8418
mp 16 8389 8419
intro 8420
+ 6 175
s 7039
= 8422 8423
imp 10 8424
all 8425
+ 175 0
= 8427 5107
ind 10
+ 6 0
= 8430 1
subst 7238 1 309 8350 6322
add0 175
law 8433
subst 8431 175 5107 8432 8434
mp 8428 8429 8435
+ 150 6
= 8437 1
s 7
s 7295
= 8440 1
s 9
s 7056
= 8443 175
refl 8442
law 8445
subst 8444 9 7039 7064 8446
= 8440 175
refl 8439
law 8449
subst 8448 7 9 351 8450
subst 8441 8442 8423 8447 8451
addS 6 1
law 8453
subst 8438 8439 8423 8452 8454
intro 8455
gen 8456
mp 8426 8436 8457
gen 8458
mp 12 8421 8459
intro 8460
+ 0 175
= 8462 175
imp 3 8463
all 8464
+ 0 0
= 8466 0
ind 3
add0 0
law 8469
mp 8467 8468 8470
+ 0 6
= 8472 1
s 2
s 293
= 8475 175
refl 8474
law 8477
subst 8476 2 1 351 8478
addS 0 1
law 8480
subst 8473 8474 175 8479 8481
intro 8482
gen 8483
mp 8465 8471 8484
mp 4 8461 8485"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((0 + n1) + n6) = (0 + n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (n0 + n3)) + n6) = (n1 + n2)) → False)) → False) → (((n0 + ((n3 * n4) + (n2 * n5))) = (n1 + ((n2 * n4) + (n3 * n5)))) → ((n0 + 0) = (n1 + 0))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((0 + n1) + n6) = (0 + n0))) → ((∃ n6 : Nat, (((Nat.succ (n0 + n3)) + n6) = (n1 + n2))) → (((n0 + ((n3 * n4) + (n2 * n5))) = (n1 + ((n2 * n4) + (n3 * n5)))) → ((n0 + 0) = (n1 + 0))))))))))) :=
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
