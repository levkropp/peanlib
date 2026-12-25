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
* 0 0
+ 9 1
* 3 3
= 10 11
imp 12 5
all 13
imp 14 5
imp 8 15
imp 15 8
imp 17 5
imp 16 18
imp 19 5
all 20
all 21"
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
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
* 116 17
+ 122 1
* 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
s 17
+ 135 1
= 136 6
imp 137 83
all 138
imp 139 83
imp 97 140
all 141
all 142
= 7 5
imp 144 83
all 145
imp 146 83
imp 147 83
all 148
= 136 5
imp 150 83
all 151
imp 152 83
imp 93 83
imp 153 154
all 155
all 156
= 1 0
imp 158 83
s 1
= 5 160
imp 161 83
all 162
imp 163 83
imp 159 164
all 165
imp 97 83
= 8 17
imp 168 83
all 169
imp 170 83
imp 167 171
all 172
all 173
imp 154 153
imp 97 175
all 176
all 177
imp 171 93
imp 97 179
all 180
all 181
* 17 17
s 183
+ 184 1
* 5 5
= 185 186
imp 187 83
all 188
imp 189 83
imp 153 190
all 191
all 192
+ 183 1
= 194 186
imp 195 83
all 196
imp 197 83
imp 198 97
all 199
all 200
imp 97 198
hyp
* 101 101
+ 204 1
= 205 69
imp 206 83
all 207
imp 208 83
imp 110 209
imp 106 210
v n5
+ 212 1
= 213 101
imp 214 83
all 215
imp 216 83
* 212 17
+ 218 1
= 219 124
imp 220 83
all 221
imp 222 83
imp 97 223
imp 217 224
all 225
all 226
spec 133 5 203
spec 227 1 228
spec 131 5 229
spec 211 1 230
mp 97 231 203
mp 97 232 203
intro 233
mp 202 203 234
= 205 186
imp 236 83
all 237
imp 238 83
imp 239 110
spec 200 5 203
spec 240 1 241
mp 198 242 203
intro 243
mp 199 235 244
intro 245
gen 246
gen 247
intro 248
= 1 5
imp 250 83
= 7 17
imp 252 83
all 253
imp 254 83
s 186
+ 256 1
= 257 183
imp 258 83
all 259
imp 260 83
+ 186 1
= 262 183
imp 263 83
all 264
imp 265 83
* 1 1
= 267 186
= 185 5
imp 269 83
all 270
imp 271 83
= 186 1
imp 273 83
imp 272 274
spec 156 267 203
spec 275 186 276
mp 261 277 203
mp 268 278 203
intro 279
= 194 5
imp 281 83
all 282
imp 283 83
= 8 183
imp 285 83
all 286
imp 287 83
imp 288 273
imp 284 289
spec 181 267 203
spec 290 186 291
mp 266 292 203
mp 198 293 203
mp 268 280 294
intro 295
= 262 256
imp 297 83
all 298
imp 299 83
= 194 184
imp 301 83
all 302
imp 303 83
imp 272 284
imp 304 305
= 205 17
imp 307 83
all 308
imp 309 83
= 205 5
imp 311 83
all 312
imp 313 83
imp 97 314
imp 310 315
all 316
s 267
spec 114 267 203
spec 317 318 319
spec 306 186 320
spec 91 267 203
mp 300 321 322
mp 261 323 203
mp 266 296 324
intro 325
spec 192 1 203
spec 191 5 327
mp 255 328 203
mp 261 326 329
intro 330
spec 177 1 203
spec 176 5 332
mp 171 333 203
mp 251 334 203
mp 255 331 335
intro 336
= 17 1
imp 338 110
spec 99 5 203
spec 339 1 340
refl 1
law 342
subst 250 1 5 203 343
mp 93 341 344
mp 97 203 345
intro 346
mp 251 337 347
intro 348
imp 110 83
= 8 101
imp 351 83
all 352
imp 353 83
imp 350 354
spec 173 5 203
spec 355 1 356
mp 167 357 203
mp 171 349 358
intro 359
dne 360
intro 361
gen 362
gen 363
mp 201 249 364
intro 365
s 204
+ 367 1
= 368 183
imp 369 83
all 370
imp 371 83
* 116 116
s 373
+ 374 1
= 375 186
imp 376 83
all 377
imp 378 83
= 1 17
s 101
+ 381 5
= 1 382
refl 136
law 384
subst 383 136 5 203 385
refl 5
law 387
subst 380 5 136 386 388
s 51
* 390 17
* 391 160
+ 392 267
* 390 1
+ 393 394
+ 184 395
* 136 136
= 396 397
* 382 382
= 368 399
imp 400 83
spec 401 395 203
* 390 101
* 403 6
+ 404 186
* 390 5
+ 405 406
+ 367 407
= 408 1
* 1 17
+ 17 183
+ 17 411
+ 410 412
+ 410 413
+ 267 414
+ 1 415
+ 1 416
+ 51 417
= 1 399
= 399 1
+ 51 42
* 421 421
+ 5 101
+ 51 423
* 424 424
= 425 1
+ 410 411
+ 410 427
+ 267 428
+ 1 429
+ 421 430
* 5 101
+ 101 204
+ 432 433
+ 432 434
+ 186 435
+ 5 436
+ 424 437
= 438 1
+ 42 430
+ 51 440
+ 423 437
+ 51 442
+ 51 1
= 443 444
= 442 1
+ 17 430
+ 1 447
+ 101 437
+ 5 449
= 450 8
= 449 1
+ 17 429
+ 1 453
+ 101 436
+ 5 455
= 456 8
= 455 1
+ 17 428
+ 267 459
+ 101 435
+ 186 461
= 462 262
= 461 1
+ 17 427
+ 410 465
+ 101 434
+ 432 467
+ 432 1
= 468 469
+ 101 469
+ 432 102
= 471 472
+ 116 8
+ 5 117
= 474 475
all 476
spec 34 17 203
spec 477 410 478
spec 473 411 479
refl 466
law 481
subst 470 465 413 480 482
spec 473 427 479
subst 464 466 414 483 484
refl 460
law 486
subst 463 459 414 485 487
+ 101 262
+ 186 102
= 489 490
spec 477 267 478
spec 491 428 492
subst 458 460 415 488 493
refl 454
law 495
subst 457 453 415 494 496
+ 101 8
+ 5 102
= 498 499
spec 477 1 478
spec 500 429 501
subst 452 454 416 497 502
refl 448
law 504
subst 451 447 416 503 505
+ 423 1
= 507 499
spec 23 1 203
spec 22 17 509
spec 508 430 510
subst 446 448 417 506 511
refl 441
law 513
subst 445 440 417 512 514
+ 424 1
+ 51 507
= 516 517
+ 51 5
+ 519 1
+ 51 8
= 520 521
all 522
spec 23 51 203
spec 523 42 524
spec 518 430 525
subst 439 441 418 515 526
* 51 421
* 42 421
+ 528 529
* 51 424
* 423 424
+ 531 532
= 533 1
+ 421 529
+ 424 532
= 536 516
= 532 1
+ 267 410
+ 1 539
+ 540 427
+ 186 432
+ 5 542
+ 543 434
= 544 1
+ 539 427
+ 1 546
+ 542 434
+ 5 548
= 549 8
+ 542 1
+ 186 469
= 551 552
+ 183 5
+ 554 1
+ 183 8
= 555 556
all 557
spec 23 267 203
spec 558 410 559
spec 553 427 560
refl 547
law 562
subst 550 546 429 561 563
+ 543 1
+ 5 551
= 565 566
spec 22 539 509
spec 567 427 568
subst 545 547 430 564 569
* 1 421
* 17 421
+ 571 572
* 5 424
* 101 424
+ 574 575
= 576 1
+ 540 572
+ 543 575
= 579 565
= 575 1
+ 410 183
+ 17 582
spec 473 183 479
* 17 51
* 17 42
+ 585 586
* 101 51
* 101 423
+ 588 589
= 590 1
+ 17 586
+ 101 589
= 593 102
= 589 1
+ 70 183
+ 124 204
+ 1 204
= 597 598
* 101 1
* 1 101
= 600 601
spec 66 17 203
spec 602 1 603
refl 596
law 605
subst 599 70 410 604 606
* 101 8
+ 124 600
= 608 609
* 116 8
* 116 5
* 116 1
+ 612 613
= 611 614
all 615
spec 74 17 203
spec 616 1 617
spec 610 17 618
subst 595 596 582 607 619
refl 592
law 621
subst 594 586 582 620 622
+ 1 589
= 590 624
spec 53 17 203
refl 587
law 627
subst 625 585 17 626 628
subst 591 592 583 623 629
* 101 444
+ 588 600
= 631 632
spec 616 51 617
spec 633 42 634
subst 581 587 583 630 635
subst 581 583 427 584 636
refl 578
law 638
subst 580 572 427 637 639
+ 1 575
= 576 641
= 574 1
* 1 42
+ 52 644
* 5 51
* 5 423
+ 646 647
= 648 1
+ 1 644
+ 5 647
= 651 8
* 5 8
+ 186 59
= 653 654
spec 74 1 203
spec 73 1 656
spec 655 17 657
refl 650
law 659
subst 652 644 539 658 660
+ 1 647
= 648 662
spec 53 1 203
refl 645
law 665
subst 663 52 1 664 666
subst 649 650 540 661 667
* 5 444
+ 646 59
= 669 670
spec 73 51 656
spec 671 42 672
subst 643 645 540 668 673
refl 573
law 675
subst 642 571 540 674 676
subst 577 578 541 640 677
* 423 1
+ 59 600
= 679 680
spec 80 1 203
spec 79 17 682
spec 681 421 683
subst 538 573 541 678 684
subst 538 541 430 570 685
refl 535
law 687
subst 537 529 430 686 688
+ 1 532
= 533 690
= 531 1
* 51 51
* 51 42
+ 693 694
* 51 423
+ 693 696
= 697 1
+ 51 694
+ 51 696
= 700 444
= 696 1
* 51 17
+ 55 703
* 51 5
* 51 101
+ 705 706
= 707 1
+ 1 703
+ 5 706
= 710 8
spec 56 17 203
refl 709
law 713
subst 711 703 17 712 714
+ 1 706
= 707 716
spec 56 1 203
refl 704
law 719
subst 717 55 1 718 720
subst 708 709 42 715 721
* 51 8
+ 705 55
= 723 724
all 725
spec 74 51 203
spec 726 1 727
spec 725 17 728
subst 702 704 42 722 729
refl 699
law 731
subst 701 694 42 730 732
+ 1 696
= 697 734
spec 56 51 203
refl 695
law 737
subst 735 693 51 736 738
subst 698 699 421 733 739
* 51 444
+ 693 55
= 741 742
spec 726 51 727
spec 743 42 744
subst 692 695 421 740 745
refl 530
law 747
subst 691 528 421 746 748
subst 534 535 431 689 749
* 424 1
+ 55 679
= 751 752
* 519 1
+ 55 59
= 754 755
all 756
spec 80 51 203
spec 757 42 758
spec 753 421 759
subst 426 530 431 750 760
subst 426 431 418 527 761
* 421 136
* 424 382
= 764 751
= 382 1
+ 51 17
+ 767 1
+ 51 101
+ 769 5
= 770 1
+ 51 25
+ 101 5
+ 51 773
= 774 444
+ 1 101
= 102 776
spec 15 17 203
spec 777 1 778
refl 772
law 780
subst 775 25 42 779 781
+ 769 1
+ 51 102
= 783 784
spec 523 17 524
spec 785 1 786
subst 771 772 421 782 787
= 382 13
= 381 1
+ 17 51
spec 777 51 778
+ 101 51
= 1 793
= 793 1
+ 17 0
s 796
+ 101 0
s 798
= 799 160
add0 17
law 801
refl 797
law 803
subst 800 796 17 802 804
addS 17 0
law 806
subst 795 797 135 805 807
refl 791
law 809
subst 794 791 135 808 810
subst 790 791 767 792 811
subst 789 135 767 812 385
subst 766 768 421 788 813
refl 763
law 815
subst 765 136 421 814 816
* 1 382
= 399 818
refl 397
law 820
subst 819 136 421 814 821
subst 420 763 422 817 822
subst 420 422 418 762 823
subst 419 397 418 824 821
+ 51 183
+ 17 17
+ 410 827
+ 410 828
+ 267 829
+ 1 830
+ 1 831
+ 826 832
+ 51 204
+ 101 101
+ 432 835
+ 432 836
+ 186 837
+ 5 838
+ 5 839
+ 834 840
= 841 1
+ 183 832
+ 51 843
+ 204 840
+ 51 845
= 846 444
= 845 1
+ 183 831
+ 1 849
+ 204 839
+ 5 851
= 852 8
= 851 1
+ 183 830
+ 1 855
+ 204 838
+ 5 857
= 858 8
= 857 1
+ 183 829
+ 267 861
+ 204 837
+ 186 863
= 864 262
= 863 1
+ 183 828
+ 410 867
+ 204 836
+ 432 869
= 870 469
= 869 1
+ 183 827
+ 410 873
+ 204 835
+ 432 875
= 876 469
= 875 1
+ 183 17
+ 17 879
+ 204 101
+ 101 881
= 882 102
= 205 598
spec 15 183 203
spec 884 17 885
refl 880
law 887
subst 883 879 411 886 888
+ 204 102
+ 101 205
= 890 891
+ 373 8
+ 373 1
+ 5 894
= 893 895
all 896
spec 34 183 203
spec 897 17 898
spec 892 17 899
subst 878 880 412 889 900
refl 874
law 902
subst 877 873 412 901 903
+ 204 469
+ 432 205
= 905 906
spec 897 410 898
spec 907 827 908
subst 872 874 413 904 909
refl 868
law 911
subst 871 867 413 910 912
spec 907 828 908
subst 866 868 414 913 914
refl 862
law 916
subst 865 861 414 915 917
+ 204 262
+ 186 205
= 919 920
spec 897 267 898
spec 921 829 922
subst 860 862 415 918 923
refl 856
law 925
subst 859 855 415 924 926
+ 204 8
+ 5 205
= 928 929
spec 897 1 898
spec 930 830 931
subst 854 856 416 927 932
refl 850
law 934
subst 853 849 416 933 935
spec 930 831 931
subst 848 850 417 936 937
refl 844
law 939
subst 847 843 417 938 940
+ 834 1
+ 51 205
= 942 943
spec 523 183 524
spec 944 832 945
subst 842 844 418 941 946
+ 826 395
+ 834 407
= 949 942
= 407 1
+ 1 1
+ 830 952
+ 5 5
+ 838 954
= 955 1
+ 1 829
+ 1 957
+ 267 958
+ 5 837
+ 5 960
+ 186 961
= 962 1
+ 267 957
+ 1 964
+ 186 960
+ 5 966
= 967 8
+ 186 8
+ 5 262
= 969 970
+ 5 194
= 556 972
all 973
spec 34 267 203
spec 974 1 975
spec 971 829 976
refl 965
law 978
subst 968 964 831 977 979
spec 971 957 976
subst 963 965 832 980 981
+ 829 952
+ 267 983
+ 837 954
+ 186 985
= 986 262
= 985 1
+ 1 828
+ 1 989
+ 410 990
+ 5 836
+ 5 992
+ 432 993
= 994 1
+ 410 989
+ 1 996
+ 432 992
+ 5 998
= 999 8
+ 432 8
+ 5 469
= 1001 1002
* 17 116
+ 1004 8
+ 1004 1
+ 5 1006
= 1005 1007
all 1008
spec 34 410 203
spec 1009 1 1010
spec 1003 828 1011
refl 997
law 1013
subst 1000 996 957 1012 1014
spec 1003 989 1011
subst 995 997 958 1015 1016
+ 828 952
+ 410 1018
+ 836 954
+ 432 1020
= 1021 469
= 1020 1
+ 1 827
+ 1 1024
+ 410 1025
+ 5 835
+ 5 1027
+ 432 1028
= 1029 1
+ 410 1024
+ 1 1031
+ 432 1027
+ 5 1033
= 1034 8
spec 1003 827 1011
refl 1032
law 1037
subst 1035 1031 989 1036 1038
spec 1003 1024 1011
subst 1030 1032 990 1039 1040
+ 827 952
+ 410 1042
+ 835 954
+ 432 1044
= 1045 469
= 1044 1
+ 1 42
+ 17 1048
+ 5 423
+ 101 1050
= 1051 1
+ 17 42
+ 1 1053
+ 101 423
+ 5 1055
= 1056 8
spec 500 17 501
refl 1054
law 1059
subst 1057 1053 1024 1058 1060
spec 500 42 501
subst 1052 1054 1025 1061 1062
+ 17 952
+ 17 1064
+ 101 954
+ 101 1066
= 1067 102
= 1066 1
+ 1 25
+ 5 773
= 1071 8
refl 1070
law 1073
subst 1072 25 42 779 1074
spec 500 1 501
subst 1069 1070 1048 1075 1076
refl 1065
law 1078
subst 1068 1064 1048 1077 1079
+ 835 1
+ 101 102
= 1081 1082
+ 116 5
+ 1084 1
= 1085 474
all 1086
spec 23 17 203
spec 1087 17 1088
spec 1083 952 1089
subst 1047 1065 1049 1080 1090
subst 1047 1049 1025 1063 1091
refl 1043
law 1093
subst 1046 1042 1025 1092 1094
+ 836 1
+ 432 1081
= 1096 1097
+ 1004 5
+ 1099 1
= 1100 1005
all 1101
spec 23 410 203
spec 1102 827 1103
spec 1098 952 1104
subst 1023 1043 1026 1095 1105
subst 1023 1026 990 1041 1106
refl 1019
law 1108
subst 1022 1018 990 1107 1109
+ 837 1
+ 432 1096
= 1111 1112
spec 1102 828 1103
spec 1113 952 1114
subst 988 1019 991 1110 1115
subst 988 991 958 1017 1116
refl 984
law 1118
subst 987 983 958 1117 1119
+ 838 1
+ 186 1111
= 1121 1122
spec 558 829 559
spec 1123 952 1124
subst 956 984 959 1120 1125
subst 956 959 832 982 1126
+ 830 394
+ 838 406
= 1129 1121
= 406 1
+ 51 51
* 1132 1
* 1132 5
= 1134 1
+ 55 55
+ 705 705
= 1137 1
+ 1 55
+ 5 705
= 1140 8
refl 1139
law 1142
subst 1141 55 1 718 1143
+ 1 705
= 1137 1145
refl 1136
law 1147
subst 1146 55 1 718 1148
subst 1138 1139 952 1144 1149
= 1133 1136
spec 757 51 758
spec 1151 1 1152
subst 1135 1136 952 1150 1153
= 406 64
= 1 1132
= 1132 1
+ 51 0
s 1158
= 1159 160
add0 51
law 1161
refl 1159
law 1163
subst 1160 1158 51 1162 1164
addS 51 0
law 1166
subst 1157 1159 390 1165 1167
refl 1132
law 1169
subst 1156 1132 390 1168 1170
refl 394
law 1172
subst 1155 390 1132 1171 1173
subst 1131 1133 952 1154 1174
refl 1128
law 1176
subst 1130 394 952 1175 1177
+ 1 406
= 407 1179
= 405 1
+ 829 267
+ 837 186
= 1183 1
+ 267 828
+ 410 1185
+ 432 262
= 1187 552
spec 1009 267 1010
spec 1188 828 1189
+ 828 267
+ 410 1191
+ 836 186
+ 432 1193
= 1194 469
= 1193 1
+ 267 827
+ 410 1197
spec 1188 827 1189
+ 827 267
+ 410 1200
+ 835 186
+ 432 1202
= 1203 469
= 1202 1
+ 267 17
+ 17 1206
spec 491 17 492
+ 17 267
+ 17 1209
+ 101 186
+ 101 1211
= 1212 102
spec 777 267 778
refl 1210
law 1215
subst 1213 1209 1206 1214 1216
spec 1083 267 1089
subst 1205 1210 1207 1217 1218
subst 1205 1207 1197 1208 1219
refl 1201
law 1221
subst 1204 1200 1197 1220 1222
spec 1098 267 1104
subst 1196 1201 1198 1223 1224
subst 1196 1198 1185 1199 1225
refl 1192
law 1227
subst 1195 1191 1185 1226 1228
spec 1113 267 1114
subst 1184 1192 1186 1229 1230
subst 1184 1186 830 1190 1231
+ 1 186
= 405 1233
= 404 1
* 827 444
* 835 519
= 1237 1
+ 410 17
+ 1239 1239
+ 432 101
+ 1241 1241
= 1242 1
+ 17 1239
+ 410 1244
+ 101 1241
+ 432 1246
= 1247 469
spec 473 17 479
refl 1245
law 1250
subst 1248 1244 828 1249 1251
+ 1241 1
= 1253 472
spec 1102 17 1103
spec 1254 1239 1255
subst 1243 1245 829 1252 1256
* 17 444
+ 1258 1258
* 101 519
+ 1260 1260
= 1261 1
+ 1239 1258
+ 1241 1260
= 1264 1253
= 1260 1
+ 17 410
spec 777 410 778
+ 585 70
+ 588 124
= 1270 1
+ 17 70
+ 101 124
= 1273 102
refl 1272
law 1275
subst 1274 70 410 604 1276
+ 1 124
= 1270 1278
refl 1269
law 1280
subst 1279 585 17 626 1281
subst 1271 1272 1267 1277 1282
spec 633 1 634
subst 1266 1269 1267 1283 1284
subst 1266 1267 1239 1268 1285
refl 1263
law 1287
subst 1265 1258 1239 1286 1288
+ 1 1260
= 1261 1290
refl 1259
law 1292
subst 1291 1258 1239 1286 1293
subst 1262 1263 1240 1289 1294
* 835 1
+ 600 600
= 1296 1297
* 1084 1
+ 613 59
= 1299 1300
all 1301
spec 80 17 203
spec 1302 17 1303
spec 1298 444 1304
subst 1238 1259 1240 1295 1305
subst 1238 1240 829 1257 1306
* 827 160
* 835 6
= 1309 1296
= 6 1
+ 1 51
spec 15 1 203
spec 14 51 1313
+ 5 51
= 1 1315
= 1315 1
+ 1 0
s 1318
+ 5 0
s 1320
= 1321 160
add0 1
law 1323
refl 1319
law 1325
subst 1322 1318 1 1324 1326
addS 1 0
law 1328
subst 1317 1319 160 1327 1329
refl 1312
law 1331
subst 1316 1312 160 1330 1332
subst 1311 1312 444 1314 1333
refl 1308
law 1335
subst 1310 160 444 1334 1336
* 1 6
= 404 1338
= 403 1
* 1132 17
* 1132 101
= 1342 1
+ 703 703
+ 706 706
= 1345 1
+ 17 703
+ 101 706
= 1348 102
refl 1347
law 1350
subst 1349 703 17 712 1351
= 1345 716
refl 1344
law 1354
subst 1353 703 17 712 1355
subst 1346 1347 827 1352 1356
spec 1151 17 1152
subst 1343 1344 827 1357 1358
= 403 601
refl 391
law 1361
subst 1360 390 1132 1171 1362
subst 1340 1341 827 1359 1363
refl 392
law 1365
subst 1339 391 827 1364 1366
subst 1235 1308 1236 1337 1367
subst 1235 1236 829 1307 1368
refl 393
law 1370
subst 1234 392 829 1369 1371
subst 1181 1182 830 1232 1372
refl 395
law 1374
subst 1180 393 830 1373 1375
subst 951 1128 953 1178 1376
subst 951 953 832 1127 1377
refl 948
law 1379
subst 950 395 832 1378 1380
+ 1 407
= 408 1382
= 367 1
+ 183 51
spec 884 51 885
+ 204 51
= 1 1387
= 1387 1
+ 183 0
s 1390
+ 204 0
s 1392
= 1393 160
add0 183
law 1395
refl 1391
law 1397
subst 1394 1390 183 1396 1398
addS 183 0
law 1400
subst 1389 1391 184 1399 1401
refl 1385
law 1403
subst 1388 1385 184 1402 1404
subst 1384 1385 826 1386 1405
refl 396
law 1407
subst 1383 184 826 1406 1408
subst 409 948 833 1381 1409
subst 409 833 418 947 1410
subst 409 418 397 825 1411
mp 398 402 1412
intro 1413
subst 379 136 5 389 1414
mp 372 203 1415
intro 1416
gen 1417
mp 152 203 1418
intro 1419
dne 1420
intro 1421
gen 1422
gen 1423
mp 193 366 1424
intro 1425
= 136 17
imp 1427 83
all 1428
imp 1429 83
spec 148 5 203
+ 381 1
= 1432 17
imp 1433 83
all 1434
imp 1435 83
= 1432 5
imp 1437 83
all 1438
imp 1439 83
imp 97 1440
imp 1436 1441
s 116
+ 1443 1
= 1444 17
imp 1445 83
all 1446
imp 1447 83
= 1444 5
imp 1449 83
all 1450
imp 1451 83
imp 97 1452
imp 1448 1453
all 1454
spec 114 6 203
spec 1455 1 1456
spec 1442 5 1457
imp 338 83
imp 1459 1440
imp 110 1460
spec 177 5 203
spec 1461 1 1462
mp 97 1463 203
mp 154 1464 203
mp 153 1458 1465
mp 171 1466 203
mp 1430 1431 1467
intro 1468
dne 1469
intro 1470
intro 1471
gen 1472
gen 1473
mp 182 1426 1474
intro 1475
spec 165 1 203
mp 159 1477 203
= 1444 101
imp 1479 83
all 1480
imp 1481 83
spec 1480 1 203
+ 1443 5
= 1484 1
= 1 101
+ 116 17
= 1 1487
refl 773
law 1489
subst 1488 773 17 203 1490
refl 17
law 1492
subst 1486 17 773 1491 1493
= 1484 117
subst 380 5 160 203 388
+ 51 776
+ 101 160
+ 116 6
= 1 1499
= 1499 1
+ 101 444
+ 116 519
= 1503 1
+ 51 1084
= 1505 444
+ 1 116
= 117 1507
spec 15 101 203
spec 1508 1 1509
refl 784
law 1511
subst 1506 102 776 1510 1512
+ 116 444
+ 51 117
= 1514 1515
+ 212 8
+ 5 213
= 1517 1518
all 1519
spec 34 101 203
spec 1520 51 1521
spec 1516 1 1522
subst 1504 784 1497 1513 1523
= 1499 117
refl 1498
law 1526
subst 1525 160 444 1334 1527
subst 1501 1502 1497 1524 1528
subst 1500 1498 1497 1529 1527
+ 51 116
+ 1531 5
= 1532 1
+ 1531 1
= 1534 1515
spec 523 101 524
spec 1535 1 1536
subst 1533 784 1497 1513 1537
= 1484 13
= 1443 1
spec 1508 51 1509
+ 116 51
= 1 1542
= 1542 1
+ 116 0
s 1545
= 1546 160
add0 101
law 1548
refl 799
law 1550
subst 1547 798 101 1549 1551
addS 101 0
law 1553
subst 1544 799 381 1552 1554
refl 793
law 1556
subst 1543 793 381 1555 1557
subst 1540 793 769 1541 1558
refl 1432
law 1560
subst 1539 381 769 1559 1561
subst 1485 783 1497 1538 1562
subst 1485 1497 1498 1530 1563
subst 1495 160 5 1496 1564
subst 1485 773 17 1494 1565
mp 1433 1483 1566
intro 1567
mp 1482 203 1568
intro 1569
gen 1570
mp 163 1478 1571
intro 1572
dne 1573
mp 1436 203 1574
intro 1575
= 101 1
= 101 102
subst 250 1 0 203 343
= 1 798
refl 796
law 1581
subst 1580 796 17 802 1582
subst 1578 0 1 1579 1583
subst 1577 25 5 203 1584
mp 37 203 1585
intro 1586
dne 1587
mp 1436 203 1588
intro 1589
mp 159 1576 1590
intro 1591
dne 1592
mp 1436 203 1593
intro 1594
gen 1595
mp 96 203 1596
intro 1597
dne 1598
intro 1599
intro 1600
gen 1601
gen 1602
mp 178 1476 1603
intro 1604
imp 153 83
= 8 135
imp 1607 83
all 1608
imp 1609 83
imp 1606 1610
all 1611
imp 173 1612
all 1613
imp 86 83
= 8 0
imp 1616 83
all 1617
imp 1618 83
imp 1615 1619
all 1620
ind 173
spec 86 1 203
mp 86 203 1623
intro 1624
dne 1625
intro 1626
gen 1627
mp 1621 1622 1628
= 25 381
imp 1630 83
all 1631
imp 1632 83
= 8 1443
imp 1634 83
all 1635
imp 1636 83
spec 142 1 203
spec 141 17 1638
= 117 5
imp 1640 83
all 1641
imp 1642 83
imp 1643 83
= 8 116
imp 1645 83
all 1646
imp 1647 83
imp 1644 1648
spec 1649 1 203
= 1444 6
imp 1651 83
all 1652
imp 1653 83
imp 1643 1654
spec 142 17 203
spec 1655 1 1656
mp 110 1657 203
subst 1452 160 5 1496 1658
mp 1436 203 1659
intro 1660
mp 350 1650 1661
mp 354 1639 1662
subst 1637 160 5 1496 1663
mp 1633 203 1664
intro 1665
gen 1666
mp 163 1478 1667
intro 1668
dne 1669
mp 1610 203 1670
intro 1671
= 8 381
imp 1673 83
all 1674
imp 1675 83
spec 86 6 203
subst 1676 0 1 1579 1677
mp 1610 203 1678
intro 1679
mp 159 1672 1680
intro 1681
dne 1682
intro 1683
gen 1684
intro 1685
gen 1686
mp 1614 1629 1687
mp 174 1605 1688
intro 1689
= 160 0
imp 1691 83
= 6 160
imp 1693 83
all 1694
imp 1695 83
imp 1692 1696
imp 165 1697
all 1698
= 0 0
imp 1700 83
= 0 160
imp 1702 83
all 1703
imp 1704 83
imp 1701 1705
ind 165
refl 0
law 1708
mp 1700 203 1709
intro 1710
dne 1711
intro 1712
mp 1706 1707 1713
= 160 160
spec 1694 1 203
refl 160
law 1717
mp 1715 1716 1718
intro 1719
intro 1720
intro 1721
gen 1722
mp 1699 1714 1723
mp 166 1690 1724
intro 1725
mp 153 1458 203
spec 99 1 203
spec 98 5 1728
subst 380 5 1 203 388
mp 250 1729 1730
mp 171 1727 1731
mp 1430 1431 1732
intro 1733
intro 1734
gen 1735
gen 1736
mp 157 1726 1737
intro 1738
nz 1
law 1740
+ 5 160
= 1742 1320
+ 1 6
= 1744 1318
= 6 0
imp 1745 1746
+ 1 135
= 1748 13
= 135 5
imp 1749 1750
all 1751
spec 46 160 203
spec 1752 0 1753
spec 1747 5 1754
+ 17 6
= 1756 1
+ 135 5
= 1758 1
= 1 796
add0 5
law 1761
refl 1320
law 1763
subst 1760 1320 5 1762 1764
subst 1759 5 1320 1765 203
+ 51 13
= 1 1758
+ 767 5
= 1769 1
+ 51 18
= 1771 444
= 25 42
spec 15 5 203
spec 1773 1 1774
refl 521
law 1776
subst 1772 8 13 1775 1777
= 768 772
spec 523 5 524
spec 1779 1 1780
subst 1770 521 1767 1778 1781
= 1758 13
= 135 1
spec 1773 51 1774
= 1 791
= 791 1
= 797 160
refl 1321
law 1789
subst 1788 1320 5 1762 1790
addS 5 0
law 1792
subst 1787 1321 6 1791 1793
refl 1315
law 1795
subst 1786 1315 6 1794 1796
subst 1784 1315 519 1785 1797
refl 7
law 1799
subst 1783 6 519 1798 1800
subst 1759 520 1767 1782 1801
subst 1768 7 1767 1802 1800
+ 5 444
+ 17 519
= 1805 1
+ 17 444
= 1807 772
all 500
spec 34 5 203
spec 1809 51 1810
spec 1808 1 1811
subst 1806 521 1767 1778 1812
= 1756 25
refl 1742
law 1815
subst 1814 160 444 1334 1816
subst 1757 1804 1767 1813 1817
subst 1757 1767 7 1803 1818
subst 1757 7 1320 1766 1819
mp 1743 1755 1820
mp 1691 1741 1821
mp 83 203 1822
intro 1823
gen 1824
mp 146 203 1825
intro 1826
dne 1827
intro 1828
gen 1829
mp 149 1739 1830
intro 1831
= 1432 135
imp 1833 83
all 1834
imp 1835 83
spec 1834 1 203
= 382 160
= 1 773
refl 25
law 1840
subst 1839 25 5 203 1841
subst 380 5 25 1842 388
s 25
s 773
= 1 1845
= 1845 1
+ 42 51
+ 423 51
= 1849 1
+ 1 767
= 1804 521
spec 34 1 203
spec 33 51 1853
spec 1852 17 1854
+ 1 791
+ 5 793
= 1857 8
refl 1856
law 1859
subst 1858 791 767 792 1860
spec 508 51 510
subst 1850 1856 1851 1861 1862
subst 1850 1851 421 1855 1863
s 42
= 1 1849
+ 42 0
s 1867
+ 423 0
s 1869
= 1870 160
add0 42
law 1872
refl 1868
law 1874
subst 1871 1867 42 1873 1875
addS 42 0
law 1877
subst 1850 1868 1865 1876 1878
refl 1848
law 1880
subst 1866 1848 1865 1879 1881
= 1845 160
refl 1844
law 1884
subst 1883 25 42 779 1885
subst 1847 1865 1848 1882 1886
subst 1847 1848 421 1864 1887
subst 1846 1844 421 1888 1885
subst 766 421 1844 1889 814
subst 1838 25 5 1843 1890
mp 137 1837 1891
intro 1892
mp 1836 203 1893
intro 1894
gen 1895
mp 96 203 1896
intro 1897
dne 1898
intro 1899
gen 1900
gen 1901
mp 143 1832 1902
intro 1903
* 212 101
+ 1905 1
= 1906 122
imp 1907 83
all 1908
imp 1909 83
v n6
* 1911 116
+ 1912 1
= 1913 1905
imp 1914 83
all 1915
imp 1916 83
+ 432 613
+ 1905 1918
= 1919 122
spec 1915 1918 203
+ 1004 64
+ 1912 1922
= 1923 601
+ 212 5
= 1 212
+ 1911 17
= 1 1927
refl 1925
law 1929
subst 1928 1925 116 203 1930
refl 116
law 1932
subst 1926 116 1925 1931 1933
* 1927 5
+ 1004 1935
+ 1912 1936
* 1927 1
= 1937 1938
= 1 1084
refl 102
law 1941
subst 1940 102 17 203 1942
subst 1486 17 102 1943 1493
= 1937 1
* 1 212
* 101 212
+ 432 1947
+ 1946 1948
+ 64 1949
* 1925 102
* 1927 1084
= 1 1952
= 1952 1
+ 5 212
* 1955 776
+ 17 1911
+ 5 116
* 1957 1958
= 1959 1
+ 64 432
+ 1946 1947
+ 1961 1962
* 5 17
+ 1964 1004
* 5 1911
* 116 1911
+ 1966 1967
+ 1965 1968
= 1969 1
+ 432 1962
+ 64 1971
+ 1004 1968
+ 1964 1973
+ 1964 1
= 1974 1975
+ 1966 1
+ 1004 1977
+ 1966 1006
= 1978 1979
+ 1947 8
+ 1947 1
+ 5 1982
= 1981 1983
all 1984
spec 34 432 203
spec 1985 1946 1986
spec 1980 1947 1987
refl 1972
law 1989
subst 1976 1971 1949 1988 1990
+ 1965 1
+ 1964 1006
= 1992 1993
* 17 101
+ 1995 5
+ 1996 1
+ 1995 8
= 1997 1998
all 1999
spec 23 64 203
spec 2000 432 2001
spec 1994 1962 2002
subst 1970 1972 1950 1991 2003
* 5 776
* 212 776
+ 2005 2006
* 17 1958
* 1911 1958
+ 2008 2009
= 2010 1
+ 1961 2006
+ 1965 2009
= 2013 1992
= 2009 1
* 212 1
+ 2016 1905
* 1911 5
+ 2018 1912
= 2019 1
+ 1946 1905
+ 1966 1912
= 2022 1977
* 1911 1
* 1 1911
= 2024 2025
spec 66 212 203
spec 2026 101 2027
refl 2021
law 2029
subst 2023 1905 1947 2028 2030
+ 1 1912
= 2019 2032
spec 2026 1 2027
refl 2017
law 2035
subst 2033 2016 1946 2034 2036
subst 2020 2021 1962 2031 2037
* 1911 8
+ 2018 2024
= 2039 2040
v n7
* 2042 8
* 2042 5
* 2042 1
+ 2044 2045
= 2043 2046
all 2047
spec 74 212 203
spec 2048 1 2049
spec 2041 101 2050
subst 2015 2017 1962 2038 2051
refl 2012
law 2053
subst 2014 2006 1962 2052 2054
+ 1 2009
= 2010 2056
= 2008 1
+ 59 432
+ 69 1004
+ 1 1004
= 2060 2061
= 70 410
spec 66 5 203
spec 2063 1 2064
refl 2059
law 2066
subst 2062 59 64 2065 2067
all 610
spec 74 5 203
spec 2069 1 2070
spec 72 101 2071
subst 2058 2059 1961 2068 2072
refl 2007
law 2074
subst 2057 2005 1961 2073 2075
subst 2011 2012 1963 2055 2076
* 1957 1
+ 70 2024
= 2078 2079
* 773 1
+ 600 59
= 2081 2082
all 2083
spec 80 5 203
spec 2084 212 2085
spec 2080 776 2086
subst 1960 2007 1963 2077 2087
subst 1960 1963 1950 2004 2088
* 1955 102
* 1957 1084
= 2091 2078
refl 2090
law 2093
subst 2092 102 776 1510 2094
* 1 1084
= 1952 2096
+ 1911 1
+ 1 1911
= 2098 2099
spec 15 212 203
spec 2100 5 2101
refl 1951
law 2103
subst 2097 1925 1955 2102 2104
subst 1954 2090 1956 2095 2105
subst 1954 1956 1950 2089 2106
subst 1953 1951 1950 2107 2104
+ 1946 432
+ 64 2109
+ 1947 2110
+ 1966 1004
+ 1964 2112
+ 1967 2113
= 2114 1
+ 1947 2109
+ 64 2116
+ 1967 2112
+ 1964 2118
= 2119 1975
= 2118 1
+ 1947 432
+ 1946 2122
+ 1967 1004
+ 1966 2124
= 2125 1977
+ 1967 1
+ 1 1967
= 2127 2128
spec 15 1947 203
spec 2129 432 2130
refl 2123
law 2132
subst 2126 2122 1948 2131 2133
+ 1967 1977
+ 1966 2127
= 2135 2136
* 212 2042
+ 2138 8
+ 2138 1
+ 5 2140
= 2139 2141
all 2142
spec 34 1947 203
spec 2143 1946 2144
spec 2137 432 2145
subst 2121 2123 1949 2134 2146
refl 2117
law 2148
subst 2120 2116 1949 2147 2149
+ 1967 1975
+ 1964 2127
= 2151 2152
spec 2143 64 2144
spec 2153 2109 2154
subst 2115 2117 1950 2150 2155
* 1925 1
+ 432 2157
+ 1947 2158
+ 1967 1936
= 2160 2127
= 1936 1
+ 64 1946
+ 432 2163
+ 1964 1966
+ 1004 2165
= 2166 1
+ 432 1946
+ 64 2168
+ 1004 1966
+ 1964 2170
= 2171 1975
= 1006 2061
spec 15 432 203
spec 2173 1946 2174
refl 2169
law 2176
subst 2172 2168 2109 2175 2177
+ 1004 1975
= 2179 1993
spec 1985 64 1986
spec 2180 1946 2181
subst 2167 2169 2110 2178 2182
= 1936 1006
= 1935 1
* 1955 1
* 1957 5
= 2187 1
+ 59 2016
+ 69 2018
= 2190 1
+ 64 2016
+ 1964 2018
= 2193 1975
refl 2192
law 2195
subst 2194 2016 1946 2034 2196
+ 1 2018
= 2190 2198
refl 2189
law 2200
subst 2199 59 64 2065 2201
subst 2191 2192 2163 2197 2202
spec 2080 1 2086
subst 2188 2189 2163 2203 2204
= 1935 64
refl 2157
law 2207
subst 2206 1925 1955 2102 2208
subst 2185 2186 2163 2205 2209
refl 2158
law 2211
subst 2184 2157 2163 2210 2212
subst 2162 2164 2110 2183 2213
refl 2159
law 2215
subst 2161 2158 2110 2214 2216
+ 1 1936
= 1937 2218
+ 1905 2158
refl 2220
law 2221
subst 2219 1905 1947 2028 2222
subst 1945 2159 2111 2217 2223
subst 1945 2111 1950 2156 2224
subst 1945 1950 1951 2108 2225
subst 1939 102 17 1944 2226
subst 1924 1925 116 1934 2227
mp 1920 1921 2228
intro 2229
mp 1917 203 2230
intro 2231
gen 2232
mp 105 203 2233
intro 2234
dne 2235
mp 1910 203 2236
intro 2237
gen 2238
mp 120 203 2239
intro 2240
dne 2241
intro 2242
intro 2243
gen 2244
gen 2245
gen 2246
gen 2247
mp 134 1904 2248
intro 2249
= 117 17
imp 2251 83
all 2252
imp 2253 83
= 474 17
spec 215 8 203
+ 212 18
= 2257 1
= 2257 13
= 1 116
+ 212 17
= 1 2261
refl 1084
law 2263
subst 2262 1084 101 203 2264
refl 101
law 2266
subst 2260 101 1084 2265 2267
+ 1 1958
+ 2261 5
= 1 2270
= 2270 1
+ 1958 1
+ 17 212
+ 2274 5
= 2275 1
+ 5 1507
spec 1809 1 1810
spec 32 116 2278
+ 17 1925
= 2280 25
+ 1 212
= 213 2282
spec 15 116 203
spec 2283 1 2284
refl 475
law 2286
subst 2281 117 1507 2285 2287
+ 2274 1
+ 17 213
= 2289 2290
+ 773 1
= 2292 498
all 2293
spec 23 5 203
spec 2294 116 2295
spec 2291 1 2296
subst 2276 475 2277 2288 2297
subst 2276 2277 2269 2279 2298
= 2270 13
spec 2283 5 2284
refl 1085
law 2302
subst 2300 1084 1958 2301 2303
subst 2272 2273 2269 2299 2304
subst 2271 1085 2269 2305 2303
+ 116 13
+ 5 17
+ 212 2308
= 2309 1
+ 1 1084
+ 5 2261
= 2312 8
refl 2311
law 2314
subst 2313 1084 1958 2301 2315
+ 1911 8
+ 5 2098
= 2317 2318
all 2319
spec 34 116 203
spec 2320 1 2321
spec 1519 5 2322
subst 2310 2311 2269 2316 2323
= 2257 213
refl 474
law 2326
subst 2325 8 13 1775 2327
subst 2258 2307 2269 2324 2328
subst 2258 2269 1085 2306 2329
subst 2259 1084 101 2268 2330
subst 2258 102 17 1944 2331
mp 2255 2256 2332
intro 2333
mp 217 203 2334
intro 2335
gen 2336
mp 105 203 2337
intro 2338
dne 2339
mp 2254 203 2340
intro 2341
gen 2342
mp 105 203 2343
intro 2344
dne 2345
intro 2346
intro 2347
gen 2348
gen 2349
gen 2350
mp 115 2250 2351
intro 2352
= 1320 1
spec 95 0 203
= 796 1
subst 2356 5 1 203 1762
mp 2354 2355 2357
intro 2358
intro 2359
gen 2360
gen 2361
mp 100 2353 2362
intro 2363
= 1312 160
spec 89 51 203
= 1 6
subst 2367 160 444 1334 1718
subst 1317 444 160 2368 1314
mp 2365 2366 2369
intro 2370
gen 2371
mp 92 2364 2372
intro 2373
spec 84 1 203
spec 3 1 203
mp 3 2375 2376
intro 2377
gen 2378
mp 87 2374 2379
intro 2380
+ 101 17
* 2382 5
= 2383 1
* 1 18
* 5 2382
= 2386 1
+ 410 64
+ 432 1964
= 2389 1
+ 70 64
+ 124 1964
+ 124 1
= 2392 2393
spec 66 1 203
spec 65 5 2395
refl 2391
law 2397
subst 2394 64 59 2396 2398
+ 1 1964
= 2389 2400
spec 65 17 2395
refl 2388
law 2403
subst 2401 410 70 2402 2404
subst 2390 2391 77 2399 2405
* 5 102
+ 432 59
= 2407 2408
spec 73 17 656
spec 2409 5 2410
subst 2387 2388 77 2406 2411
* 2382 1
* 1 2382
= 2413 2414
spec 66 18 203
spec 2415 1 2416
subst 2384 2385 77 2412 2417
gen 2418
gen 2419
gen 2420
mp 81 2381 2421
intro 2422
* 17 1742
* 17 160
+ 69 2425
= 2424 2426
imp 72 2427
all 2428
* 5 1318
* 5 0
+ 59 2431
= 2430 2432
ind 72
* 17 1320
= 2435 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2439 2440
* 17 0
= 1 2442
mul0 5
law 2444
refl 2431
law 2446
subst 2443 2431 0 2445 2447
refl 2438
law 2449
subst 2441 0 2431 2448 2450
= 1 2439
add0 59
law 2453
subst 2452 2438 59 2454 2450
subst 2437 2438 2432 2451 2455
= 2435 70
refl 2430
law 2458
subst 2457 1318 1 1324 2459
subst 2436 59 2432 2456 2460
mp 2433 2434 2461
* 101 1756
= 2463 1
* 17 9
s 18
* 101 2466
= 2467 1
+ 68 17
* 101 18
+ 2470 101
= 2471 1
+ 71 17
* 101 17
+ 2474 124
+ 2475 101
= 2476 1
+ 70 17
+ 69 2478
+ 124 101
+ 2474 2480
+ 2474 1
= 2481 2482
* 101 6
= 1 2484
mulS 17 1
law 2486
refl 2425
law 2488
subst 2485 2425 2478 2487 2489
refl 2479
law 2491
subst 2483 2478 2425 2490 2492
+ 2475 1
+ 2474 2393
= 2494 2495
* 116 101
+ 2497 5
+ 2498 1
+ 2497 8
= 2499 2500
all 2501
spec 23 69 203
spec 2502 70 2503
spec 2496 17 2504
subst 2477 2479 2426 2493 2505
= 2471 776
refl 2469
law 2508
subst 2507 68 71 203 2509
subst 2472 2473 2426 2506 2510
mulS 17 8
law 2512
subst 2468 2469 2426 2511 2513
= 2463 600
addS 5 1
law 2516
refl 2424
law 2518
subst 2515 1742 9 2517 2519
subst 2464 2465 2426 2514 2520
intro 2521
gen 2522
mp 2429 2462 2523
gen 2524
gen 2525
mp 75 2423 2526
intro 2527
* 5 160
* 160 5
= 2529 2530
imp 65 2531
all 2532
* 1 0
= 2534 48
ind 65
= 2431 1
* 0 5
= 1 2538
spec 49 1 203
refl 48
law 2541
subst 2539 48 0 2540 2542
mul0 1
law 2544
subst 2537 0 48 2543 2545
mp 2535 2536 2546
* 17 6
= 2548 1
+ 59 5
+ 69 17
= 2551 1
+ 64 5
* 6 17
= 1 2554
spec 62 1 203
spec 61 5 2556
refl 2530
law 2558
subst 2555 2530 2553 2557 2559
= 2551 42
refl 2550
law 2562
subst 2561 59 64 203 2563
subst 2552 2553 2530 2560 2564
mulS 5 1
law 2566
subst 2549 2550 2530 2565 2567
intro 2568
gen 2569
mp 2533 2547 2570
gen 2571
mp 67 2528 2572
intro 2573
* 6 160
+ 2529 160
= 2575 2576
imp 61 2577
all 2578
* 160 0
+ 2534 0
= 2580 2581
ind 61
* 6 0
= 2584 1
= 0 1
+ 2431 0
= 1 2587
add0 2534
law 2589
refl 2581
law 2591
subst 2588 2581 2534 2590 2592
= 1 2431
refl 2534
law 2595
subst 2594 2534 0 2545 2596
subst 2586 2534 2581 2593 2597
mul0 160
law 2599
subst 2585 0 2581 2598 2600
mp 2582 2583 2601
* 135 6
= 2603 1
+ 58 6
* 135 5
+ 2606 135
= 2607 1
+ 60 6
+ 69 5
+ 2610 135
= 2611 1
+ 60 5
s 2613
+ 2610 17
s 2615
= 2616 1
+ 2550 1
s 2618
+ 2551 5
s 2620
= 2621 1
+ 2550 160
+ 2551 6
= 2624 1744
= 1 2548
refl 2529
law 2627
subst 2626 2529 2550 2567 2628
refl 2623
law 2630
subst 2625 2550 2529 2629 2631
= 1 2624
addS 2550 1
law 2634
subst 2633 2623 2619 2635 2631
subst 2622 2623 2576 2632 2636
= 2616 160
+ 2610 1
+ 2440 5
= 2639 2640
+ 2474 5
+ 2642 1
+ 2482 5
= 2643 2644
all 2645
spec 29 59 203
spec 2646 1 2647
spec 2641 5 2648
refl 2614
law 2650
subst 2638 2613 2618 2649 2651
subst 2617 2619 2576 2637 2652
addS 60 5
law 2654
subst 2612 2614 2576 2653 2655
= 2607 1748
refl 2605
law 2658
subst 2657 58 60 203 2659
subst 2608 2609 2576 2656 2660
mulS 6 1
law 2662
subst 2604 2605 2576 2661 2663
intro 2664
gen 2665
mp 2579 2602 2666
gen 2667
mp 63 2574 2668
intro 2669
* 51 160
= 2671 160
imp 56 2672
all 2673
* 51 0
= 2675 0
ind 56
mul0 51
law 2678
mp 2676 2677 2679
* 51 6
= 2681 1
+ 55 51
+ 705 51
= 2684 1
+ 55 0
s 2686
+ 705 0
s 2688
= 2689 1
s 55
s 705
= 2692 160
refl 2691
law 2694
subst 2693 55 1 203 2695
= 2689 160
add0 55
law 2698
refl 2687
law 2700
subst 2697 2686 55 2699 2701
subst 2690 2691 160 2696 2702
addS 55 0
law 2704
subst 2685 2687 160 2703 2705
mulS 51 1
law 2707
subst 2682 2683 160 2706 2708
intro 2709
gen 2710
mp 2674 2680 2711
mp 57 2670 2712
intro 2713
= 646 1
+ 2534 1
+ 2431 5
= 2717 1
= 2717 13
refl 2716
law 2720
subst 2719 2534 0 2545 2721
subst 2718 2 1 2376 2722
mulS 1 0
law 2724
subst 2715 2716 1 2723 2725
gen 2726
mp 54 2714 2727
intro 2728
* 0 160
= 2730 0
imp 49 2731
all 2732
* 0 0
= 2734 0
ind 49
mul0 0
law 2737
mp 2735 2736 2738
* 0 6
= 2740 1
+ 48 0
+ 2538 0
= 2743 1
add0 48
law 2745
subst 2744 48 0 203 2746
mulS 0 1
law 2748
subst 2741 2742 0 2747 2749
intro 2750
gen 2751
mp 2733 2739 2752
mp 50 2729 2753
intro 2754
= 102 25
= 101 17
imp 2756 2757
= 117 8
= 116 5
imp 2759 2760
all 2761
spec 40 17 203
spec 2762 5 2763
spec 2758 1 2764
= 773 1
= 423 1
spec 14 5 1313
subst 2767 13 8 2768 203
subst 2766 42 8 2769 779
mp 36 2765 2770
intro 2771
gen 2772
gen 2773
gen 2774
mp 47 2755 2775
intro 2776
+ 17 160
= 2778 1742
imp 2779 37
imp 38 2780
all 2781
= 1320 1318
imp 2783 93
ind 38
subst 2356 1318 1 1324 203
subst 338 1320 1 2786 1765
intro 2787
mp 2784 2785 2788
= 1844 9
inj 25 8
law 2791
+ 101 6
= 2793 1
subst 2794 1742 9 2517 203
= 1 2793
addS 17 1
law 2797
refl 2778
law 2799
subst 2796 2778 1844 2798 2800
subst 1847 2778 9 2795 2801
mp 2790 2792 2802
mp 36 203 2803
intro 2804
intro 2805
gen 2806
mp 2782 2789 2807
gen 2808
gen 2809
mp 41 2777 2810
intro 2811
+ 101 18
= 2813 1
+ 2382 5
= 2815 1
+ 2308 1
+ 17 101
+ 2818 1
+ 17 102
= 2819 2820
spec 2294 17 2295
spec 2821 1 2822
= 2815 13
spec 777 5 778
refl 19
law 2826
subst 2824 18 2308 2825 2827
subst 2816 2817 31 2823 2828
= 1 2815
+ 2382 1
+ 101 25
= 2831 2832
spec 1087 5 1088
spec 2833 1 2834
subst 2830 19 20 2835 2827
subst 2814 19 31 2829 2836
gen 2837
gen 2838
gen 2839
mp 35 2812 2840
intro 2841
+ 17 13
+ 773 17
= 1 2844
spec 1087 1 1088
spec 2293 5 2846
refl 26
law 2848
subst 2845 26 2843 2847 2849
= 2813 102
refl 20
law 2852
subst 2851 8 13 1775 2853
subst 2814 2843 26 2850 2854
subst 2816 20 26 2855 2835
gen 2856
gen 2857
gen 2858
mp 30 2842 2859
intro 2860
+ 18 160
+ 17 1742
= 2862 2863
imp 21 2864
all 2865
+ 8 0
+ 5 1318
= 2867 2868
ind 21
+ 18 0
= 2871 1
= 18 25
= 1 1320
refl 1318
law 2875
subst 2874 1318 1 1324 2876
refl 8
law 2878
subst 2873 1 1318 2877 2879
add0 8
law 2881
subst 2872 8 2868 2880 2882
mp 2869 2870 2883
+ 2382 6
= 2885 1
s 19
s 2815
= 2888 1
s 20
s 2813
= 2891 1
+ 17 9
+ 101 2466
= 2894 102
= 1 1756
subst 2896 1742 9 2517 1816
refl 2893
law 2898
subst 2895 9 1742 2897 2899
= 1 2894
addS 17 8
law 2902
subst 2901 2893 2890 2903 2899
subst 2892 2893 2863 2900 2904
= 2888 160
refl 2887
law 2907
subst 2906 19 20 203 2908
subst 2889 2890 2863 2905 2909
addS 18 1
law 2911
subst 2886 2887 2863 2910 2912
intro 2913
gen 2914
mp 2866 2884 2915
gen 2916
gen 2917
mp 24 2861 2918
intro 2919
+ 160 5
= 1742 2921
imp 14 2922
all 2923
= 1318 2
ind 14
+ 0 5
= 1 2927
refl 2
law 2929
subst 2928 2 1 2376 2930
subst 2354 1 2 2931 1324
mp 2925 2926 2932
= 2466 1
s 13
+ 6 17
= 1 2936
spec 11 1 203
spec 10 5 2938
refl 2921
law 2940
subst 2937 2921 2935 2939 2941
= 2466 160
refl 9
law 2944
subst 2943 8 13 203 2945
subst 2934 2935 2921 2942 2946
subst 1757 9 2921 2947 2517
intro 2948
gen 2949
mp 2924 2933 2950
gen 2951
mp 16 2920 2952
intro 2953
+ 6 160
s 1742
= 2955 2956
imp 10 2957
all 2958
+ 160 0
= 2960 1319
ind 10
+ 6 0
= 2963 1
subst 1693 1 1318 2877 1718
add0 160
law 2966
subst 2964 160 1319 2965 2967
mp 2961 2962 2968
+ 135 6
= 2970 1
s 7
s 1758
= 2973 1
s 9
s 2466
= 2976 160
refl 2975
law 2978
subst 2977 9 1742 2897 2979
= 2973 160
refl 2972
law 2982
subst 2981 7 9 203 2983
subst 2974 2975 2956 2980 2984
addS 6 1
law 2986
subst 2971 2972 2956 2985 2987
intro 2988
gen 2989
mp 2959 2969 2990
gen 2991
mp 12 2954 2992
intro 2993
+ 0 160
= 2995 160
imp 3 2996
all 2997
+ 0 0
= 2999 0
ind 3
add0 0
law 3002
mp 3000 3001 3003
+ 0 6
= 3005 1
s 2
s 2927
= 3008 160
refl 3007
law 3010
subst 3009 2 1 203 3011
addS 0 1
law 3013
subst 3006 3007 160 3012 3014
intro 3015
gen 3016
mp 2998 3004 3017
mp 4 2994 3018"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 5 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((n0 * n0) + n2) = (n1 * n1)) → False)) → False)) → ((((∀ n2 : Nat, ((((n0 * n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n2) = n1)) → (∃ n2 : Nat, (((n0 * n0) + n2) = (n1 * n1)))) ∧ ((∃ n2 : Nat, (((n0 * n0) + n2) = (n1 * n1))) → (∃ n2 : Nat, ((n0 + n2) = n1)))))) :=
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
