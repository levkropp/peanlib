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
v n0
= 0 1
* 0 0
* 1 1
= 3 4
imp 2 5
imp 5 2
bot
imp 7 8
imp 6 9
imp 10 8
all 11
all 12"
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
= 8 6
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
s 17
+ 116 1
= 117 6
imp 118 83
all 119
imp 120 83
imp 97 121
all 122
all 123
= 7 5
imp 125 83
all 126
imp 127 83
imp 128 83
all 129
= 117 5
imp 131 83
all 132
imp 133 83
imp 93 83
imp 134 135
all 136
all 137
= 1 0
imp 139 83
s 1
= 5 141
imp 142 83
all 143
imp 144 83
imp 140 145
all 146
imp 97 83
= 8 17
imp 149 83
all 150
imp 151 83
imp 148 152
all 153
all 154
imp 135 134
imp 97 156
all 157
all 158
imp 152 93
imp 97 160
all 161
all 162
* 17 17
s 164
+ 165 1
* 5 5
= 166 167
imp 168 83
all 169
imp 170 83
imp 134 171
all 172
all 173
+ 164 1
= 175 167
imp 176 83
all 177
imp 178 83
imp 179 97
all 180
all 181
* 1 1
= 167 183
imp 184 93
imp 93 184
hyp
= 183 167
= 1 17
refl 5
law 190
subst 189 5 1 187 191
refl 183
law 193
subst 188 1 5 192 194
intro 195
mp 186 187 196
+ 167 1
= 198 164
imp 199 83
all 200
imp 201 83
= 8 101
imp 203 83
all 204
imp 205 83
= 17 1
imp 206 207
imp 110 208
spec 162 5 187
spec 209 1 210
mp 97 211 187
mp 152 212 187
intro 213
spec 181 1 187
spec 180 5 215
mp 202 216 187
mp 152 214 217
intro 218
= 167 1
= 175 5
imp 221 83
all 222
imp 223 83
imp 220 224
spec 99 183 187
spec 225 167 226
= 1 164
refl 167
law 229
subst 228 167 183 187 230
mp 188 227 231
mp 202 219 232
intro 233
* 101 101
+ 235 1
= 236 167
imp 237 83
all 238
imp 239 83
imp 240 110
spec 181 5 187
spec 241 1 242
mp 179 243 187
mp 97 234 244
intro 245
= 164 1
= 236 5
imp 248 83
all 249
imp 250 83
imp 247 251
spec 99 167 187
spec 252 183 253
mp 184 254 187
mp 179 246 255
intro 256
mp 185 197 257
intro 258
gen 259
gen 260
intro 261
= 1 5
imp 263 83
= 7 17
imp 265 83
all 266
imp 267 83
s 167
+ 269 1
= 270 164
imp 271 83
all 272
imp 273 83
= 166 5
imp 275 83
all 276
imp 277 83
imp 220 83
imp 278 279
spec 137 183 187
spec 280 167 281
mp 274 282 187
mp 188 283 187
intro 284
= 8 164
imp 286 83
all 287
imp 288 83
imp 289 220
imp 224 290
spec 162 183 187
spec 291 167 292
mp 202 293 187
mp 179 294 187
mp 188 285 295
intro 296
= 198 269
imp 298 83
all 299
imp 300 83
= 175 165
imp 302 83
all 303
imp 304 83
imp 278 224
imp 305 306
= 236 17
imp 308 83
all 309
imp 310 83
imp 97 251
imp 311 312
all 313
s 183
spec 114 183 187
spec 314 315 316
spec 307 167 317
spec 91 183 187
mp 301 318 319
mp 274 320 187
mp 202 297 321
intro 322
spec 173 1 187
spec 172 5 324
mp 268 325 187
mp 274 323 326
intro 327
spec 158 1 187
spec 157 5 329
mp 152 330 187
mp 264 331 187
mp 268 328 332
intro 333
imp 207 110
spec 99 5 187
spec 335 1 336
refl 1
law 338
subst 263 1 5 187 339
mp 93 337 340
mp 97 187 341
intro 342
mp 264 334 343
intro 344
imp 110 83
imp 346 206
spec 154 5 187
spec 347 1 348
mp 148 349 187
mp 152 345 350
intro 351
dne 352
intro 353
gen 354
gen 355
mp 182 262 356
intro 357
s 235
+ 359 1
= 360 164
imp 361 83
all 362
imp 363 83
v n4
* 365 365
s 366
+ 367 1
= 368 167
imp 369 83
all 370
imp 371 83
s 101
+ 373 5
= 1 374
refl 117
law 376
subst 375 117 5 187 377
subst 189 5 117 378 191
s 51
* 380 17
* 381 141
+ 382 183
* 380 1
+ 383 384
+ 165 385
* 117 117
= 386 387
* 374 374
= 360 389
imp 390 83
spec 391 385 187
* 380 101
* 393 6
+ 394 167
* 380 5
+ 395 396
+ 359 397
= 398 1
* 1 17
+ 17 164
+ 17 401
+ 400 402
+ 400 403
+ 183 404
+ 1 405
+ 1 406
+ 51 407
= 1 389
= 389 1
+ 51 42
* 411 411
+ 5 101
+ 51 413
* 414 414
= 415 1
+ 400 401
+ 400 417
+ 183 418
+ 1 419
+ 411 420
* 5 101
+ 101 235
+ 422 423
+ 422 424
+ 167 425
+ 5 426
+ 414 427
= 428 1
+ 42 420
+ 51 430
+ 413 427
+ 51 432
+ 51 1
= 433 434
= 432 1
+ 17 420
+ 1 437
+ 101 427
+ 5 439
= 440 8
= 439 1
+ 17 419
+ 1 443
+ 101 426
+ 5 445
= 446 8
= 445 1
+ 17 418
+ 183 449
+ 101 425
+ 167 451
= 452 198
= 451 1
+ 17 417
+ 400 455
+ 101 424
+ 422 457
+ 422 1
= 458 459
+ 101 459
+ 422 102
= 461 462
+ 365 8
+ 365 1
+ 5 465
= 464 466
all 467
spec 34 17 187
spec 468 400 469
spec 463 401 470
refl 456
law 472
subst 460 455 403 471 473
spec 463 417 470
subst 454 456 404 474 475
refl 450
law 477
subst 453 449 404 476 478
+ 101 198
+ 167 102
= 480 481
spec 468 183 469
spec 482 418 483
subst 448 450 405 479 484
refl 444
law 486
subst 447 443 405 485 487
+ 101 8
+ 5 102
= 489 490
spec 468 1 469
spec 491 419 492
subst 442 444 406 488 493
refl 438
law 495
subst 441 437 406 494 496
+ 413 1
= 498 490
spec 23 1 187
spec 22 17 500
spec 499 420 501
subst 436 438 407 497 502
refl 431
law 504
subst 435 430 407 503 505
+ 414 1
+ 51 498
= 507 508
+ 51 5
+ 510 1
+ 51 8
= 511 512
all 513
spec 23 51 187
spec 514 42 515
spec 509 420 516
subst 429 431 408 506 517
* 51 411
* 42 411
+ 519 520
* 51 414
* 413 414
+ 522 523
= 524 1
+ 411 520
+ 414 523
= 527 507
= 523 1
+ 183 400
+ 1 530
+ 531 417
+ 167 422
+ 5 533
+ 534 424
= 535 1
+ 530 417
+ 1 537
+ 533 424
+ 5 539
= 540 8
+ 533 1
+ 167 459
= 542 543
+ 164 5
+ 545 1
+ 164 8
= 546 547
all 548
spec 23 183 187
spec 549 400 550
spec 544 417 551
refl 538
law 553
subst 541 537 419 552 554
+ 534 1
+ 5 542
= 556 557
spec 22 530 500
spec 558 417 559
subst 536 538 420 555 560
* 1 411
* 17 411
+ 562 563
* 5 414
* 101 414
+ 565 566
= 567 1
+ 531 563
+ 534 566
= 570 556
= 566 1
+ 400 164
+ 17 573
spec 463 164 470
* 17 51
* 17 42
+ 576 577
* 101 51
* 101 413
+ 579 580
= 581 1
+ 17 577
+ 101 580
= 584 102
= 580 1
+ 70 164
* 101 5
+ 588 235
+ 1 235
= 589 590
* 101 1
* 1 101
= 592 593
spec 66 17 187
spec 594 1 595
refl 587
law 597
subst 591 70 400 596 598
* 101 8
+ 588 592
= 600 601
* 365 8
* 365 5
* 365 1
+ 604 605
= 603 606
all 607
spec 74 17 187
spec 608 1 609
spec 602 17 610
subst 586 587 573 599 611
refl 583
law 613
subst 585 577 573 612 614
+ 1 580
= 581 616
spec 53 17 187
refl 578
law 619
subst 617 576 17 618 620
subst 582 583 574 615 621
* 101 434
+ 579 592
= 623 624
spec 608 51 609
spec 625 42 626
subst 572 578 574 622 627
subst 572 574 417 575 628
refl 569
law 630
subst 571 563 417 629 631
+ 1 566
= 567 633
= 565 1
* 1 42
+ 52 636
* 5 51
* 5 413
+ 638 639
= 640 1
+ 1 636
+ 5 639
= 643 8
* 5 8
+ 167 59
= 645 646
spec 74 1 187
spec 73 1 648
spec 647 17 649
refl 642
law 651
subst 644 636 530 650 652
+ 1 639
= 640 654
spec 53 1 187
refl 637
law 657
subst 655 52 1 656 658
subst 641 642 531 653 659
* 5 434
+ 638 59
= 661 662
spec 73 51 648
spec 663 42 664
subst 635 637 531 660 665
refl 564
law 667
subst 634 562 531 666 668
subst 568 569 532 632 669
* 413 1
+ 59 592
= 671 672
spec 80 1 187
spec 79 17 674
spec 673 411 675
subst 529 564 532 670 676
subst 529 532 420 561 677
refl 526
law 679
subst 528 520 420 678 680
+ 1 523
= 524 682
= 522 1
* 51 51
* 51 42
+ 685 686
* 51 413
+ 685 688
= 689 1
+ 51 686
+ 51 688
= 692 434
= 688 1
* 51 17
+ 55 695
* 51 5
* 51 101
+ 697 698
= 699 1
+ 1 695
+ 5 698
= 702 8
spec 56 17 187
refl 701
law 705
subst 703 695 17 704 706
+ 1 698
= 699 708
spec 56 1 187
refl 696
law 711
subst 709 55 1 710 712
subst 700 701 42 707 713
* 51 8
+ 697 55
= 715 716
all 717
spec 74 51 187
spec 718 1 719
spec 717 17 720
subst 694 696 42 714 721
refl 691
law 723
subst 693 686 42 722 724
+ 1 688
= 689 726
spec 56 51 187
refl 687
law 729
subst 727 685 51 728 730
subst 690 691 411 725 731
* 51 434
+ 685 55
= 733 734
spec 718 51 719
spec 735 42 736
subst 684 687 411 732 737
refl 521
law 739
subst 683 519 411 738 740
subst 525 526 421 681 741
* 414 1
+ 55 671
= 743 744
* 510 1
+ 55 59
= 746 747
all 748
spec 80 51 187
spec 749 42 750
spec 745 411 751
subst 416 521 421 742 752
subst 416 421 408 518 753
* 411 117
* 414 374
= 756 743
= 374 1
+ 51 17
+ 759 1
+ 51 101
+ 761 5
= 762 1
+ 51 25
+ 101 5
+ 51 765
= 766 434
+ 1 101
= 102 768
spec 15 17 187
spec 769 1 770
refl 764
law 772
subst 767 25 42 771 773
+ 761 1
+ 51 102
= 775 776
spec 514 17 515
spec 777 1 778
subst 763 764 411 774 779
= 374 13
= 373 1
+ 17 51
spec 769 51 770
+ 101 51
= 1 785
= 785 1
+ 17 0
s 788
+ 101 0
s 790
= 791 141
add0 17
law 793
refl 789
law 795
subst 792 788 17 794 796
addS 17 0
law 798
subst 787 789 116 797 799
refl 783
law 801
subst 786 783 116 800 802
subst 782 783 759 784 803
subst 781 116 759 804 377
subst 758 760 411 780 805
refl 755
law 807
subst 757 117 411 806 808
* 1 374
= 389 810
refl 387
law 812
subst 811 117 411 806 813
subst 410 755 412 809 814
subst 410 412 408 754 815
subst 409 387 408 816 813
+ 51 164
+ 17 17
+ 400 819
+ 400 820
+ 183 821
+ 1 822
+ 1 823
+ 818 824
+ 51 235
+ 101 101
+ 422 827
+ 422 828
+ 167 829
+ 5 830
+ 5 831
+ 826 832
= 833 1
+ 164 824
+ 51 835
+ 235 832
+ 51 837
= 838 434
= 837 1
+ 164 823
+ 1 841
+ 235 831
+ 5 843
= 844 8
= 843 1
+ 164 822
+ 1 847
+ 235 830
+ 5 849
= 850 8
= 849 1
+ 164 821
+ 183 853
+ 235 829
+ 167 855
= 856 198
= 855 1
+ 164 820
+ 400 859
+ 235 828
+ 422 861
= 862 459
= 861 1
+ 164 819
+ 400 865
+ 235 827
+ 422 867
= 868 459
= 867 1
+ 164 17
+ 17 871
+ 235 101
+ 101 873
= 874 102
= 236 590
spec 15 164 187
spec 876 17 877
refl 872
law 879
subst 875 871 401 878 880
+ 235 102
+ 101 236
= 882 883
+ 366 8
+ 366 1
+ 5 886
= 885 887
all 888
spec 34 164 187
spec 889 17 890
spec 884 17 891
subst 870 872 402 881 892
refl 866
law 894
subst 869 865 402 893 895
+ 235 459
+ 422 236
= 897 898
spec 889 400 890
spec 899 819 900
subst 864 866 403 896 901
refl 860
law 903
subst 863 859 403 902 904
spec 899 820 900
subst 858 860 404 905 906
refl 854
law 908
subst 857 853 404 907 909
+ 235 198
+ 167 236
= 911 912
spec 889 183 890
spec 913 821 914
subst 852 854 405 910 915
refl 848
law 917
subst 851 847 405 916 918
+ 235 8
+ 5 236
= 920 921
spec 889 1 890
spec 922 822 923
subst 846 848 406 919 924
refl 842
law 926
subst 845 841 406 925 927
spec 922 823 923
subst 840 842 407 928 929
refl 836
law 931
subst 839 835 407 930 932
+ 826 1
+ 51 236
= 934 935
spec 514 164 515
spec 936 824 937
subst 834 836 408 933 938
+ 818 385
+ 826 397
= 941 934
= 397 1
+ 1 1
+ 822 944
+ 5 5
+ 830 946
= 947 1
+ 1 821
+ 1 949
+ 183 950
+ 5 829
+ 5 952
+ 167 953
= 954 1
+ 183 949
+ 1 956
+ 167 952
+ 5 958
= 959 8
+ 167 8
+ 5 198
= 961 962
+ 5 175
= 547 964
all 965
spec 34 183 187
spec 966 1 967
spec 963 821 968
refl 957
law 970
subst 960 956 823 969 971
spec 963 949 968
subst 955 957 824 972 973
+ 821 944
+ 183 975
+ 829 946
+ 167 977
= 978 198
= 977 1
+ 1 820
+ 1 981
+ 400 982
+ 5 828
+ 5 984
+ 422 985
= 986 1
+ 400 981
+ 1 988
+ 422 984
+ 5 990
= 991 8
+ 422 8
+ 5 459
= 993 994
* 17 365
+ 996 8
+ 996 1
+ 5 998
= 997 999
all 1000
spec 34 400 187
spec 1001 1 1002
spec 995 820 1003
refl 989
law 1005
subst 992 988 949 1004 1006
spec 995 981 1003
subst 987 989 950 1007 1008
+ 820 944
+ 400 1010
+ 828 946
+ 422 1012
= 1013 459
= 1012 1
+ 1 819
+ 1 1016
+ 400 1017
+ 5 827
+ 5 1019
+ 422 1020
= 1021 1
+ 400 1016
+ 1 1023
+ 422 1019
+ 5 1025
= 1026 8
spec 995 819 1003
refl 1024
law 1029
subst 1027 1023 981 1028 1030
spec 995 1016 1003
subst 1022 1024 982 1031 1032
+ 819 944
+ 400 1034
+ 827 946
+ 422 1036
= 1037 459
= 1036 1
+ 1 42
+ 17 1040
+ 5 413
+ 101 1042
= 1043 1
+ 17 42
+ 1 1045
+ 101 413
+ 5 1047
= 1048 8
spec 491 17 492
refl 1046
law 1051
subst 1049 1045 1016 1050 1052
spec 491 42 492
subst 1044 1046 1017 1053 1054
+ 17 944
+ 17 1056
+ 101 946
+ 101 1058
= 1059 102
= 1058 1
+ 1 25
+ 5 765
= 1063 8
refl 1062
law 1065
subst 1064 25 42 771 1066
spec 491 1 492
subst 1061 1062 1040 1067 1068
refl 1057
law 1070
subst 1060 1056 1040 1069 1071
+ 827 1
+ 101 102
= 1073 1074
+ 365 5
+ 1076 1
= 1077 464
all 1078
spec 23 17 187
spec 1079 17 1080
spec 1075 944 1081
subst 1039 1057 1041 1072 1082
subst 1039 1041 1017 1055 1083
refl 1035
law 1085
subst 1038 1034 1017 1084 1086
+ 828 1
+ 422 1073
= 1088 1089
+ 996 5
+ 1091 1
= 1092 997
all 1093
spec 23 400 187
spec 1094 819 1095
spec 1090 944 1096
subst 1015 1035 1018 1087 1097
subst 1015 1018 982 1033 1098
refl 1011
law 1100
subst 1014 1010 982 1099 1101
+ 829 1
+ 422 1088
= 1103 1104
spec 1094 820 1095
spec 1105 944 1106
subst 980 1011 983 1102 1107
subst 980 983 950 1009 1108
refl 976
law 1110
subst 979 975 950 1109 1111
+ 830 1
+ 167 1103
= 1113 1114
spec 549 821 550
spec 1115 944 1116
subst 948 976 951 1112 1117
subst 948 951 824 974 1118
+ 822 384
+ 830 396
= 1121 1113
= 396 1
+ 51 51
* 1124 1
* 1124 5
= 1126 1
+ 55 55
+ 697 697
= 1129 1
+ 1 55
+ 5 697
= 1132 8
refl 1131
law 1134
subst 1133 55 1 710 1135
+ 1 697
= 1129 1137
refl 1128
law 1139
subst 1138 55 1 710 1140
subst 1130 1131 944 1136 1141
= 1125 1128
spec 749 51 750
spec 1143 1 1144
subst 1127 1128 944 1142 1145
= 396 64
= 1 1124
= 1124 1
+ 51 0
s 1150
= 1151 141
add0 51
law 1153
refl 1151
law 1155
subst 1152 1150 51 1154 1156
addS 51 0
law 1158
subst 1149 1151 380 1157 1159
refl 1124
law 1161
subst 1148 1124 380 1160 1162
refl 384
law 1164
subst 1147 380 1124 1163 1165
subst 1123 1125 944 1146 1166
refl 1120
law 1168
subst 1122 384 944 1167 1169
+ 1 396
= 397 1171
= 395 1
+ 821 183
+ 829 167
= 1175 1
+ 183 820
+ 400 1177
+ 422 198
= 1179 543
spec 1001 183 1002
spec 1180 820 1181
+ 820 183
+ 400 1183
+ 828 167
+ 422 1185
= 1186 459
= 1185 1
+ 183 819
+ 400 1189
spec 1180 819 1181
+ 819 183
+ 400 1192
+ 827 167
+ 422 1194
= 1195 459
= 1194 1
+ 183 17
+ 17 1198
spec 482 17 483
+ 17 183
+ 17 1201
+ 101 167
+ 101 1203
= 1204 102
spec 769 183 770
refl 1202
law 1207
subst 1205 1201 1198 1206 1208
spec 1075 183 1081
subst 1197 1202 1199 1209 1210
subst 1197 1199 1189 1200 1211
refl 1193
law 1213
subst 1196 1192 1189 1212 1214
spec 1090 183 1096
subst 1188 1193 1190 1215 1216
subst 1188 1190 1177 1191 1217
refl 1184
law 1219
subst 1187 1183 1177 1218 1220
spec 1105 183 1106
subst 1176 1184 1178 1221 1222
subst 1176 1178 822 1182 1223
+ 1 167
= 395 1225
= 394 1
* 819 434
* 827 510
= 1229 1
+ 400 17
+ 1231 1231
+ 422 101
+ 1233 1233
= 1234 1
+ 17 1231
+ 400 1236
+ 101 1233
+ 422 1238
= 1239 459
spec 463 17 470
refl 1237
law 1242
subst 1240 1236 820 1241 1243
+ 1233 1
= 1245 462
spec 1094 17 1095
spec 1246 1231 1247
subst 1235 1237 821 1244 1248
* 17 434
+ 1250 1250
* 101 510
+ 1252 1252
= 1253 1
+ 1231 1250
+ 1233 1252
= 1256 1245
= 1252 1
+ 17 400
spec 769 400 770
+ 576 70
+ 579 588
= 1262 1
+ 17 70
+ 101 588
= 1265 102
refl 1264
law 1267
subst 1266 70 400 596 1268
+ 1 588
= 1262 1270
refl 1261
law 1272
subst 1271 576 17 618 1273
subst 1263 1264 1259 1269 1274
spec 625 1 626
subst 1258 1261 1259 1275 1276
subst 1258 1259 1231 1260 1277
refl 1255
law 1279
subst 1257 1250 1231 1278 1280
+ 1 1252
= 1253 1282
refl 1251
law 1284
subst 1283 1250 1231 1278 1285
subst 1254 1255 1232 1281 1286
* 827 1
+ 592 592
= 1288 1289
* 1076 1
+ 605 59
= 1291 1292
all 1293
spec 80 17 187
spec 1294 17 1295
spec 1290 434 1296
subst 1230 1251 1232 1287 1297
subst 1230 1232 821 1249 1298
* 819 141
* 827 6
= 1301 1288
= 6 1
+ 1 51
spec 15 1 187
spec 14 51 1305
+ 5 51
= 1 1307
= 1307 1
+ 1 0
s 1310
+ 5 0
s 1312
= 1313 141
add0 1
law 1315
refl 1311
law 1317
subst 1314 1310 1 1316 1318
addS 1 0
law 1320
subst 1309 1311 141 1319 1321
refl 1304
law 1323
subst 1308 1304 141 1322 1324
subst 1303 1304 434 1306 1325
refl 1300
law 1327
subst 1302 141 434 1326 1328
* 1 6
= 394 1330
= 393 1
* 1124 17
* 1124 101
= 1334 1
+ 695 695
+ 698 698
= 1337 1
+ 17 695
+ 101 698
= 1340 102
refl 1339
law 1342
subst 1341 695 17 704 1343
= 1337 708
refl 1336
law 1346
subst 1345 695 17 704 1347
subst 1338 1339 819 1344 1348
spec 1143 17 1144
subst 1335 1336 819 1349 1350
= 393 593
refl 381
law 1353
subst 1352 380 1124 1163 1354
subst 1332 1333 819 1351 1355
refl 382
law 1357
subst 1331 381 819 1356 1358
subst 1227 1300 1228 1329 1359
subst 1227 1228 821 1299 1360
refl 383
law 1362
subst 1226 382 821 1361 1363
subst 1173 1174 822 1224 1364
refl 385
law 1366
subst 1172 383 822 1365 1367
subst 943 1120 945 1170 1368
subst 943 945 824 1119 1369
refl 940
law 1371
subst 942 385 824 1370 1372
+ 1 397
= 398 1374
= 359 1
+ 164 51
spec 876 51 877
+ 235 51
= 1 1379
= 1379 1
+ 164 0
s 1382
+ 235 0
s 1384
= 1385 141
add0 164
law 1387
refl 1383
law 1389
subst 1386 1382 164 1388 1390
addS 164 0
law 1392
subst 1381 1383 165 1391 1393
refl 1377
law 1395
subst 1380 1377 165 1394 1396
subst 1376 1377 818 1378 1397
refl 386
law 1399
subst 1375 165 818 1398 1400
subst 399 940 825 1373 1401
subst 399 825 408 939 1402
subst 399 408 387 817 1403
mp 388 392 1404
intro 1405
subst 372 117 5 379 1406
mp 364 187 1407
intro 1408
gen 1409
mp 133 187 1410
intro 1411
dne 1412
intro 1413
gen 1414
gen 1415
mp 174 358 1416
intro 1417
= 117 17
imp 1419 83
all 1420
imp 1421 83
spec 129 5 187
+ 373 1
= 1424 17
imp 1425 83
all 1426
imp 1427 83
= 1424 5
imp 1429 83
all 1430
imp 1431 83
imp 97 1432
imp 1428 1433
s 365
+ 1435 1
= 1436 17
imp 1437 83
all 1438
imp 1439 83
= 1436 5
imp 1441 83
all 1442
imp 1443 83
imp 97 1444
imp 1440 1445
all 1446
spec 114 6 187
spec 1447 1 1448
spec 1434 5 1449
imp 207 83
imp 1451 1432
imp 110 1452
spec 158 5 187
spec 1453 1 1454
mp 97 1455 187
mp 135 1456 187
mp 134 1450 1457
mp 152 1458 187
mp 1422 1423 1459
intro 1460
dne 1461
intro 1462
intro 1463
gen 1464
gen 1465
mp 163 1418 1466
intro 1467
spec 146 1 187
mp 140 1469 187
= 1436 101
imp 1471 83
all 1472
imp 1473 83
spec 1472 1 187
+ 1435 5
= 1476 1
= 1 101
+ 365 17
= 1 1479
refl 765
law 1481
subst 1480 765 17 187 1482
refl 17
law 1484
subst 1478 17 765 1483 1485
= 1476 465
subst 189 5 141 187 191
+ 51 768
+ 101 141
+ 365 6
= 1 1491
= 1491 1
+ 101 434
+ 365 510
= 1495 1
+ 51 1076
= 1497 434
+ 1 365
= 465 1499
spec 15 101 187
spec 1500 1 1501
refl 776
law 1503
subst 1498 102 768 1502 1504
+ 365 434
+ 51 465
= 1506 1507
v n5
+ 1509 8
+ 1509 1
+ 5 1511
= 1510 1512
all 1513
spec 34 101 187
spec 1514 51 1515
spec 1508 1 1516
subst 1496 776 1489 1505 1517
= 1491 465
refl 1490
law 1520
subst 1519 141 434 1326 1521
subst 1493 1494 1489 1518 1522
subst 1492 1490 1489 1523 1521
+ 51 365
+ 1525 5
= 1526 1
+ 1525 1
= 1528 1507
spec 514 101 515
spec 1529 1 1530
subst 1527 776 1489 1505 1531
= 1476 13
= 1435 1
spec 1500 51 1501
+ 365 51
= 1 1536
= 1536 1
+ 365 0
s 1539
= 1540 141
add0 101
law 1542
refl 791
law 1544
subst 1541 790 101 1543 1545
addS 101 0
law 1547
subst 1538 791 373 1546 1548
refl 785
law 1550
subst 1537 785 373 1549 1551
subst 1534 785 761 1535 1552
refl 1424
law 1554
subst 1533 373 761 1553 1555
subst 1477 775 1489 1532 1556
subst 1477 1489 1490 1524 1557
subst 1487 141 5 1488 1558
subst 1477 765 17 1486 1559
mp 1425 1475 1560
intro 1561
mp 1474 187 1562
intro 1563
gen 1564
mp 144 1470 1565
intro 1566
dne 1567
mp 1428 187 1568
intro 1569
= 101 1
= 101 102
subst 263 1 0 187 339
= 1 790
refl 788
law 1575
subst 1574 788 17 794 1576
subst 1572 0 1 1573 1577
subst 1571 25 5 187 1578
mp 37 187 1579
intro 1580
dne 1581
mp 1428 187 1582
intro 1583
mp 140 1570 1584
intro 1585
dne 1586
mp 1428 187 1587
intro 1588
gen 1589
mp 96 187 1590
intro 1591
dne 1592
intro 1593
intro 1594
gen 1595
gen 1596
mp 159 1468 1597
intro 1598
imp 134 83
= 8 116
imp 1601 83
all 1602
imp 1603 83
imp 1600 1604
all 1605
imp 154 1606
all 1607
imp 86 83
= 8 0
imp 1610 83
all 1611
imp 1612 83
imp 1609 1613
all 1614
ind 154
spec 86 1 187
mp 86 187 1617
intro 1618
dne 1619
intro 1620
gen 1621
mp 1615 1616 1622
= 25 373
imp 1624 83
all 1625
imp 1626 83
= 8 1435
imp 1628 83
all 1629
imp 1630 83
spec 123 1 187
spec 122 17 1632
= 465 5
imp 1634 83
all 1635
imp 1636 83
imp 1637 83
= 8 365
imp 1639 83
all 1640
imp 1641 83
imp 1638 1642
spec 1643 1 187
= 1436 6
imp 1645 83
all 1646
imp 1647 83
imp 1637 1648
spec 123 17 187
spec 1649 1 1650
mp 110 1651 187
subst 1444 141 5 1488 1652
mp 1428 187 1653
intro 1654
mp 346 1644 1655
mp 206 1633 1656
subst 1631 141 5 1488 1657
mp 1627 187 1658
intro 1659
gen 1660
mp 144 1470 1661
intro 1662
dne 1663
mp 1604 187 1664
intro 1665
= 8 373
imp 1667 83
all 1668
imp 1669 83
spec 86 6 187
subst 1670 0 1 1573 1671
mp 1604 187 1672
intro 1673
mp 140 1666 1674
intro 1675
dne 1676
intro 1677
gen 1678
intro 1679
gen 1680
mp 1608 1623 1681
mp 155 1599 1682
intro 1683
= 141 0
imp 1685 83
= 6 141
imp 1687 83
all 1688
imp 1689 83
imp 1686 1690
imp 146 1691
all 1692
= 0 0
imp 1694 83
= 0 141
imp 1696 83
all 1697
imp 1698 83
imp 1695 1699
ind 146
refl 0
law 1702
mp 1694 187 1703
intro 1704
dne 1705
intro 1706
mp 1700 1701 1707
= 141 141
spec 1688 1 187
refl 141
law 1711
mp 1709 1710 1712
intro 1713
intro 1714
intro 1715
gen 1716
mp 1693 1708 1717
mp 147 1684 1718
intro 1719
mp 134 1450 187
spec 99 1 187
spec 98 5 1722
mp 263 1723 192
mp 152 1721 1724
mp 1422 1423 1725
intro 1726
intro 1727
gen 1728
gen 1729
mp 138 1720 1730
intro 1731
nz 1
law 1733
+ 5 141
= 1735 1312
+ 1 6
= 1737 1310
= 6 0
imp 1738 1739
+ 1 116
= 1741 13
= 116 5
imp 1742 1743
all 1744
spec 46 141 187
spec 1745 0 1746
spec 1740 5 1747
+ 17 6
= 1749 1
+ 116 5
= 1751 1
= 1 788
add0 5
law 1754
refl 1312
law 1756
subst 1753 1312 5 1755 1757
subst 1752 5 1312 1758 187
+ 51 13
= 1 1751
+ 759 5
= 1762 1
+ 51 18
= 1764 434
= 25 42
spec 15 5 187
spec 1766 1 1767
refl 512
law 1769
subst 1765 8 13 1768 1770
= 760 764
spec 514 5 515
spec 1772 1 1773
subst 1763 512 1760 1771 1774
= 1751 13
= 116 1
spec 1766 51 1767
= 1 783
= 783 1
= 789 141
refl 1313
law 1782
subst 1781 1312 5 1755 1783
addS 5 0
law 1785
subst 1780 1313 6 1784 1786
refl 1307
law 1788
subst 1779 1307 6 1787 1789
subst 1777 1307 510 1778 1790
refl 7
law 1792
subst 1776 6 510 1791 1793
subst 1752 511 1760 1775 1794
subst 1761 7 1760 1795 1793
+ 5 434
+ 17 510
= 1798 1
+ 17 434
= 1800 764
all 491
spec 34 5 187
spec 1802 51 1803
spec 1801 1 1804
subst 1799 512 1760 1771 1805
= 1749 25
refl 1735
law 1808
subst 1807 141 434 1326 1809
subst 1750 1797 1760 1806 1810
subst 1750 1760 7 1796 1811
subst 1750 7 1312 1759 1812
mp 1736 1748 1813
mp 1685 1734 1814
mp 83 187 1815
intro 1816
gen 1817
mp 127 187 1818
intro 1819
dne 1820
intro 1821
gen 1822
mp 130 1732 1823
intro 1824
= 1424 116
imp 1826 83
all 1827
imp 1828 83
spec 1827 1 187
= 374 141
= 1 765
refl 25
law 1833
subst 1832 25 5 187 1834
subst 189 5 25 1835 191
s 25
s 765
= 1 1838
= 1838 1
+ 42 51
+ 413 51
= 1842 1
+ 1 759
= 1797 512
spec 34 1 187
spec 33 51 1846
spec 1845 17 1847
+ 1 783
+ 5 785
= 1850 8
refl 1849
law 1852
subst 1851 783 759 784 1853
spec 499 51 501
subst 1843 1849 1844 1854 1855
subst 1843 1844 411 1848 1856
s 42
= 1 1842
+ 42 0
s 1860
+ 413 0
s 1862
= 1863 141
add0 42
law 1865
refl 1861
law 1867
subst 1864 1860 42 1866 1868
addS 42 0
law 1870
subst 1843 1861 1858 1869 1871
refl 1841
law 1873
subst 1859 1841 1858 1872 1874
= 1838 141
refl 1837
law 1877
subst 1876 25 42 771 1878
subst 1840 1858 1841 1875 1879
subst 1840 1841 411 1857 1880
subst 1839 1837 411 1881 1878
subst 758 411 1837 1882 806
subst 1831 25 5 1836 1883
mp 118 1830 1884
intro 1885
mp 1829 187 1886
intro 1887
gen 1888
mp 96 187 1889
intro 1890
dne 1891
intro 1892
gen 1893
gen 1894
mp 124 1825 1895
intro 1896
= 465 17
imp 1898 83
all 1899
imp 1900 83
= 1511 101
imp 1902 83
all 1903
imp 1904 83
= 464 17
spec 1903 8 187
+ 1509 18
= 1908 1
= 1 1076
refl 102
law 1911
subst 1910 102 17 187 1912
subst 1478 17 102 1913 1485
= 1908 13
= 1 365
+ 1509 17
= 1 1917
refl 1076
law 1919
subst 1918 1076 101 187 1920
refl 101
law 1922
subst 1916 101 1076 1921 1923
+ 5 365
+ 1 1925
+ 1917 5
= 1 1927
= 1927 1
+ 1925 1
+ 17 1509
+ 1931 5
= 1932 1
+ 5 1499
spec 1802 1 1803
spec 32 365 1935
+ 1509 5
+ 17 1937
= 1938 25
+ 1 1509
= 1511 1940
spec 15 365 187
spec 1941 1 1942
refl 466
law 1944
subst 1939 465 1499 1943 1945
+ 1931 1
+ 17 1511
= 1947 1948
+ 765 1
= 1950 489
all 1951
spec 23 5 187
spec 1952 365 1953
spec 1949 1 1954
subst 1933 466 1934 1946 1955
subst 1933 1934 1926 1936 1956
= 1927 13
spec 1941 5 1942
refl 1077
law 1960
subst 1958 1076 1925 1959 1961
subst 1929 1930 1926 1957 1962
subst 1928 1077 1926 1963 1961
+ 365 13
+ 5 17
+ 1509 1966
= 1967 1
+ 1 1076
+ 5 1917
= 1970 8
refl 1969
law 1972
subst 1971 1076 1925 1959 1973
v n6
+ 1975 8
+ 1975 1
+ 5 1977
= 1976 1978
all 1979
spec 34 365 187
spec 1980 1 1981
spec 1513 5 1982
subst 1968 1969 1926 1974 1983
= 1908 1511
refl 464
law 1986
subst 1985 8 13 1768 1987
subst 1909 1965 1926 1984 1988
subst 1909 1926 1077 1964 1989
subst 1915 1076 101 1924 1990
subst 1909 102 17 1914 1991
mp 1906 1907 1992
intro 1993
mp 1905 187 1994
intro 1995
gen 1996
mp 105 187 1997
intro 1998
dne 1999
mp 1901 187 2000
intro 2001
gen 2002
mp 105 187 2003
intro 2004
dne 2005
intro 2006
intro 2007
gen 2008
gen 2009
gen 2010
mp 115 1897 2011
intro 2012
= 1312 1
spec 95 0 187
= 788 1
subst 2016 5 1 187 1755
mp 2014 2015 2017
intro 2018
intro 2019
gen 2020
gen 2021
mp 100 2013 2022
intro 2023
= 1304 141
spec 89 51 187
= 1 6
subst 2027 141 434 1326 1712
subst 1309 434 141 2028 1306
mp 2025 2026 2029
intro 2030
gen 2031
mp 92 2024 2032
intro 2033
spec 84 1 187
spec 3 1 187
mp 3 2035 2036
intro 2037
gen 2038
mp 87 2034 2039
intro 2040
+ 101 17
* 2042 5
= 2043 1
* 1 18
* 5 2042
= 2046 1
+ 400 64
* 5 17
+ 422 2049
= 2050 1
+ 70 64
+ 588 2049
+ 588 1
= 2053 2054
spec 66 1 187
spec 65 5 2056
refl 2052
law 2058
subst 2055 64 59 2057 2059
+ 1 2049
= 2050 2061
spec 65 17 2056
refl 2048
law 2064
subst 2062 400 70 2063 2065
subst 2051 2052 77 2060 2066
* 5 102
+ 422 59
= 2068 2069
spec 73 17 648
spec 2070 5 2071
subst 2047 2048 77 2067 2072
* 2042 1
* 1 2042
= 2074 2075
spec 66 18 187
spec 2076 1 2077
subst 2044 2045 77 2073 2078
gen 2079
gen 2080
gen 2081
mp 81 2041 2082
intro 2083
* 17 1735
* 17 141
+ 69 2086
= 2085 2087
imp 72 2088
all 2089
* 5 1310
* 5 0
+ 59 2092
= 2091 2093
ind 72
* 17 1312
= 2096 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2100 2101
* 17 0
= 1 2103
mul0 5
law 2105
refl 2092
law 2107
subst 2104 2092 0 2106 2108
refl 2099
law 2110
subst 2102 0 2092 2109 2111
= 1 2100
add0 59
law 2114
subst 2113 2099 59 2115 2111
subst 2098 2099 2093 2112 2116
= 2096 70
refl 2091
law 2119
subst 2118 1310 1 1316 2120
subst 2097 59 2093 2117 2121
mp 2094 2095 2122
* 101 1749
= 2124 1
* 17 9
s 18
* 101 2127
= 2128 1
+ 68 17
* 101 18
+ 2131 101
= 2132 1
+ 71 17
* 101 17
+ 2135 588
+ 2136 101
= 2137 1
+ 70 17
+ 69 2139
+ 588 101
+ 2135 2141
+ 2135 1
= 2142 2143
* 101 6
= 1 2145
mulS 17 1
law 2147
refl 2086
law 2149
subst 2146 2086 2139 2148 2150
refl 2140
law 2152
subst 2144 2139 2086 2151 2153
+ 2136 1
+ 2135 2054
= 2155 2156
* 365 101
+ 2158 5
+ 2159 1
+ 2158 8
= 2160 2161
all 2162
spec 23 69 187
spec 2163 70 2164
spec 2157 17 2165
subst 2138 2140 2087 2154 2166
= 2132 768
refl 2130
law 2169
subst 2168 68 71 187 2170
subst 2133 2134 2087 2167 2171
mulS 17 8
law 2173
subst 2129 2130 2087 2172 2174
= 2124 592
addS 5 1
law 2177
refl 2085
law 2179
subst 2176 1735 9 2178 2180
subst 2125 2126 2087 2175 2181
intro 2182
gen 2183
mp 2090 2123 2184
gen 2185
gen 2186
mp 75 2084 2187
intro 2188
* 5 141
* 141 5
= 2190 2191
imp 65 2192
all 2193
* 1 0
= 2195 48
ind 65
= 2092 1
* 0 5
= 1 2199
spec 49 1 187
refl 48
law 2202
subst 2200 48 0 2201 2203
mul0 1
law 2205
subst 2198 0 48 2204 2206
mp 2196 2197 2207
* 17 6
= 2209 1
+ 59 5
+ 69 17
= 2212 1
+ 64 5
* 6 17
= 1 2215
spec 62 1 187
spec 61 5 2217
refl 2191
law 2219
subst 2216 2191 2214 2218 2220
= 2212 42
refl 2211
law 2223
subst 2222 59 64 187 2224
subst 2213 2214 2191 2221 2225
mulS 5 1
law 2227
subst 2210 2211 2191 2226 2228
intro 2229
gen 2230
mp 2194 2208 2231
gen 2232
mp 67 2189 2233
intro 2234
* 6 141
+ 2190 141
= 2236 2237
imp 61 2238
all 2239
* 141 0
+ 2195 0
= 2241 2242
ind 61
* 6 0
= 2245 1
= 0 1
+ 2092 0
= 1 2248
add0 2195
law 2250
refl 2242
law 2252
subst 2249 2242 2195 2251 2253
= 1 2092
refl 2195
law 2256
subst 2255 2195 0 2206 2257
subst 2247 2195 2242 2254 2258
mul0 141
law 2260
subst 2246 0 2242 2259 2261
mp 2243 2244 2262
* 116 6
= 2264 1
+ 58 6
* 116 5
+ 2267 116
= 2268 1
+ 60 6
+ 69 5
+ 2271 116
= 2272 1
+ 60 5
s 2274
+ 2271 17
s 2276
= 2277 1
+ 2211 1
s 2279
+ 2212 5
s 2281
= 2282 1
+ 2211 141
+ 2212 6
= 2285 1737
= 1 2209
refl 2190
law 2288
subst 2287 2190 2211 2228 2289
refl 2284
law 2291
subst 2286 2211 2190 2290 2292
= 1 2285
addS 2211 1
law 2295
subst 2294 2284 2280 2296 2292
subst 2283 2284 2237 2293 2297
= 2277 141
+ 2271 1
+ 2101 5
= 2300 2301
+ 2135 5
+ 2303 1
+ 2143 5
= 2304 2305
all 2306
spec 29 59 187
spec 2307 1 2308
spec 2302 5 2309
refl 2275
law 2311
subst 2299 2274 2279 2310 2312
subst 2278 2280 2237 2298 2313
addS 60 5
law 2315
subst 2273 2275 2237 2314 2316
= 2268 1741
refl 2266
law 2319
subst 2318 58 60 187 2320
subst 2269 2270 2237 2317 2321
mulS 6 1
law 2323
subst 2265 2266 2237 2322 2324
intro 2325
gen 2326
mp 2240 2263 2327
gen 2328
mp 63 2235 2329
intro 2330
* 51 141
= 2332 141
imp 56 2333
all 2334
* 51 0
= 2336 0
ind 56
mul0 51
law 2339
mp 2337 2338 2340
* 51 6
= 2342 1
+ 55 51
+ 697 51
= 2345 1
+ 55 0
s 2347
+ 697 0
s 2349
= 2350 1
s 55
s 697
= 2353 141
refl 2352
law 2355
subst 2354 55 1 187 2356
= 2350 141
add0 55
law 2359
refl 2348
law 2361
subst 2358 2347 55 2360 2362
subst 2351 2352 141 2357 2363
addS 55 0
law 2365
subst 2346 2348 141 2364 2366
mulS 51 1
law 2368
subst 2343 2344 141 2367 2369
intro 2370
gen 2371
mp 2335 2341 2372
mp 57 2331 2373
intro 2374
= 638 1
+ 2195 1
+ 2092 5
= 2378 1
= 2378 13
refl 2377
law 2381
subst 2380 2195 0 2206 2382
subst 2379 2 1 2036 2383
mulS 1 0
law 2385
subst 2376 2377 1 2384 2386
gen 2387
mp 54 2375 2388
intro 2389
* 0 141
= 2391 0
imp 49 2392
all 2393
* 0 0
= 2395 0
ind 49
mul0 0
law 2398
mp 2396 2397 2399
* 0 6
= 2401 1
+ 48 0
+ 2199 0
= 2404 1
add0 48
law 2406
subst 2405 48 0 187 2407
mulS 0 1
law 2409
subst 2402 2403 0 2408 2410
intro 2411
gen 2412
mp 2394 2400 2413
mp 50 2390 2414
intro 2415
= 102 25
= 101 17
imp 2417 2418
= 465 8
= 365 5
imp 2420 2421
all 2422
spec 40 17 187
spec 2423 5 2424
spec 2419 1 2425
= 765 1
= 413 1
spec 14 5 1305
subst 2428 13 8 2429 187
subst 2427 42 8 2430 771
mp 36 2426 2431
intro 2432
gen 2433
gen 2434
gen 2435
mp 47 2416 2436
intro 2437
+ 17 141
= 2439 1735
imp 2440 37
imp 38 2441
all 2442
= 1312 1310
imp 2444 93
ind 38
subst 2016 1310 1 1316 187
subst 207 1312 1 2447 1758
intro 2448
mp 2445 2446 2449
= 1837 9
inj 25 8
law 2452
+ 101 6
= 2454 1
subst 2455 1735 9 2178 187
= 1 2454
addS 17 1
law 2458
refl 2439
law 2460
subst 2457 2439 1837 2459 2461
subst 1840 2439 9 2456 2462
mp 2451 2453 2463
mp 36 187 2464
intro 2465
intro 2466
gen 2467
mp 2443 2450 2468
gen 2469
gen 2470
mp 41 2438 2471
intro 2472
+ 101 18
= 2474 1
+ 2042 5
= 2476 1
+ 1966 1
+ 17 101
+ 2479 1
+ 17 102
= 2480 2481
spec 1952 17 1953
spec 2482 1 2483
= 2476 13
spec 769 5 770
refl 19
law 2487
subst 2485 18 1966 2486 2488
subst 2477 2478 31 2484 2489
= 1 2476
+ 2042 1
+ 101 25
= 2492 2493
spec 1079 5 1080
spec 2494 1 2495
subst 2491 19 20 2496 2488
subst 2475 19 31 2490 2497
gen 2498
gen 2499
gen 2500
mp 35 2473 2501
intro 2502
+ 17 13
+ 765 17
= 1 2505
spec 1079 1 1080
spec 1951 5 2507
refl 26
law 2509
subst 2506 26 2504 2508 2510
= 2474 102
refl 20
law 2513
subst 2512 8 13 1768 2514
subst 2475 2504 26 2511 2515
subst 2477 20 26 2516 2496
gen 2517
gen 2518
gen 2519
mp 30 2503 2520
intro 2521
+ 18 141
+ 17 1735
= 2523 2524
imp 21 2525
all 2526
+ 8 0
+ 5 1310
= 2528 2529
ind 21
+ 18 0
= 2532 1
= 18 25
= 1 1312
refl 1310
law 2536
subst 2535 1310 1 1316 2537
refl 8
law 2539
subst 2534 1 1310 2538 2540
add0 8
law 2542
subst 2533 8 2529 2541 2543
mp 2530 2531 2544
+ 2042 6
= 2546 1
s 19
s 2476
= 2549 1
s 20
s 2474
= 2552 1
+ 17 9
+ 101 2127
= 2555 102
= 1 1749
subst 2557 1735 9 2178 1809
refl 2554
law 2559
subst 2556 9 1735 2558 2560
= 1 2555
addS 17 8
law 2563
subst 2562 2554 2551 2564 2560
subst 2553 2554 2524 2561 2565
= 2549 141
refl 2548
law 2568
subst 2567 19 20 187 2569
subst 2550 2551 2524 2566 2570
addS 18 1
law 2572
subst 2547 2548 2524 2571 2573
intro 2574
gen 2575
mp 2527 2545 2576
gen 2577
gen 2578
mp 24 2522 2579
intro 2580
+ 141 5
= 1735 2582
imp 14 2583
all 2584
= 1310 2
ind 14
+ 0 5
= 1 2588
refl 2
law 2590
subst 2589 2 1 2036 2591
subst 2014 1 2 2592 1316
mp 2586 2587 2593
= 2127 1
s 13
+ 6 17
= 1 2597
spec 11 1 187
spec 10 5 2599
refl 2582
law 2601
subst 2598 2582 2596 2600 2602
= 2127 141
refl 9
law 2605
subst 2604 8 13 187 2606
subst 2595 2596 2582 2603 2607
subst 1750 9 2582 2608 2178
intro 2609
gen 2610
mp 2585 2594 2611
gen 2612
mp 16 2581 2613
intro 2614
+ 6 141
s 1735
= 2616 2617
imp 10 2618
all 2619
+ 141 0
= 2621 1311
ind 10
+ 6 0
= 2624 1
subst 1687 1 1310 2538 1712
add0 141
law 2627
subst 2625 141 1311 2626 2628
mp 2622 2623 2629
+ 116 6
= 2631 1
s 7
s 1751
= 2634 1
s 9
s 2127
= 2637 141
refl 2636
law 2639
subst 2638 9 1735 2558 2640
= 2634 141
refl 2633
law 2643
subst 2642 7 9 187 2644
subst 2635 2636 2617 2641 2645
addS 6 1
law 2647
subst 2632 2633 2617 2646 2648
intro 2649
gen 2650
mp 2620 2630 2651
gen 2652
mp 12 2615 2653
intro 2654
+ 0 141
= 2656 141
imp 3 2657
all 2658
+ 0 0
= 2660 0
ind 3
add0 0
law 2663
mp 2661 2662 2664
+ 0 6
= 2666 1
s 2
s 2588
= 2669 141
refl 2668
law 2671
subst 2670 2 1 187 2672
addS 0 1
law 2674
subst 2667 2668 141 2673 2675
intro 2676
gen 2677
mp 2659 2665 2678
mp 4 2655 2679"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = n1) → ((n0 * n0) = (n1 * n1))) → ((((n0 * n0) = (n1 * n1)) → (n0 = n1)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = n1) → ((n0 * n0) = (n1 * n1))) ∧ (((n0 * n0) = (n1 * n1)) → (n0 = n1))))) :=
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
