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
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 0 0
s 10
+ 11 2
* 4 4
= 12 13
imp 14 6
all 15
imp 16 6
imp 9 17
all 18
all 19"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
s 17
+ 70 1
= 71 5
bot
imp 72 73
all 74
hyp
v n3
* 77 77
s 78
+ 79 1
* 17 17
= 80 81
imp 82 73
all 83
imp 84 73
v n4
* 86 86
s 87
+ 88 1
* 5 5
= 89 90
imp 91 73
all 92
imp 93 73
= 1 17
s 77
+ 96 5
= 1 97
refl 71
law 99
subst 98 71 5 76 100
refl 5
law 102
subst 95 5 71 101 103
s 81
s 39
* 106 17
s 1
* 107 108
* 1 1
+ 109 110
* 106 1
+ 111 112
+ 105 113
* 71 71
= 114 115
* 97 97
= 80 117
imp 118 73
spec 119 113 76
* 106 77
* 121 6
+ 122 90
* 106 5
+ 123 124
+ 79 125
= 126 1
* 1 17
+ 17 81
+ 17 129
+ 128 130
+ 128 131
+ 110 132
+ 1 133
+ 1 134
+ 39 135
= 1 117
= 117 1
+ 1 17
+ 39 139
* 140 140
+ 5 77
+ 39 142
* 143 143
= 144 1
+ 128 129
+ 128 146
+ 110 147
+ 1 148
+ 140 149
* 5 77
+ 77 78
+ 151 152
+ 151 153
+ 90 154
+ 5 155
+ 143 156
= 157 1
+ 139 149
+ 39 159
+ 142 156
+ 39 161
+ 39 1
= 162 163
= 161 1
+ 17 149
+ 1 166
+ 77 156
+ 5 168
= 169 8
= 168 1
+ 17 148
+ 1 172
+ 77 155
+ 5 174
= 175 8
= 174 1
+ 17 147
+ 110 178
+ 77 154
+ 90 180
+ 90 1
= 181 182
= 180 1
+ 17 146
+ 128 185
+ 77 153
+ 151 187
+ 151 1
= 188 189
+ 77 189
+ 77 1
+ 151 192
= 191 193
+ 86 8
+ 86 1
+ 5 196
= 195 197
all 198
spec 34 17 76
spec 199 128 200
spec 194 129 201
refl 186
law 203
subst 190 185 131 202 204
spec 194 146 201
subst 184 186 132 205 206
refl 179
law 208
subst 183 178 132 207 209
+ 77 182
+ 90 192
= 211 212
spec 199 110 200
spec 213 147 214
subst 177 179 133 210 215
refl 173
law 217
subst 176 172 133 216 218
+ 77 8
+ 5 192
= 220 221
spec 199 1 200
spec 222 148 223
subst 171 173 134 219 224
refl 167
law 226
subst 170 166 134 225 227
+ 142 1
= 229 221
spec 23 1 76
spec 22 17 231
spec 230 149 232
subst 165 167 135 228 233
refl 160
law 235
subst 164 159 135 234 236
+ 143 1
+ 39 229
= 238 239
+ 39 5
+ 241 1
+ 39 8
= 242 243
all 244
spec 23 39 76
spec 245 139 246
spec 240 149 247
subst 158 160 136 237 248
* 39 140
* 139 140
+ 250 251
* 39 143
* 142 143
+ 253 254
= 255 1
+ 140 251
+ 143 254
= 258 238
= 254 1
+ 110 128
+ 1 261
+ 262 146
+ 90 151
+ 5 264
+ 265 153
= 266 1
+ 261 146
+ 1 268
+ 264 153
+ 5 270
= 271 8
+ 264 1
+ 90 189
= 273 274
+ 81 5
+ 276 1
+ 81 8
= 277 278
all 279
spec 23 110 76
spec 280 128 281
spec 275 146 282
refl 269
law 284
subst 272 268 148 283 285
+ 265 1
+ 5 273
= 287 288
spec 22 261 231
spec 289 146 290
subst 267 269 149 286 291
* 1 140
* 17 140
+ 293 294
* 5 143
* 77 143
+ 296 297
= 298 1
+ 262 294
+ 265 297
= 301 287
= 297 1
+ 128 81
+ 17 304
spec 194 81 201
* 17 39
* 17 139
+ 307 308
* 77 39
* 77 142
+ 310 311
= 312 1
+ 17 308
+ 77 311
= 315 192
= 311 1
+ 58 81
* 77 5
+ 319 78
+ 1 78
= 320 321
* 77 1
* 1 77
= 323 324
spec 54 17 76
spec 325 1 326
refl 318
law 328
subst 322 58 128 327 329
* 77 8
+ 319 323
= 331 332
* 86 8
* 86 5
* 86 1
+ 335 336
= 334 337
all 338
spec 62 17 76
spec 339 1 340
spec 333 17 341
subst 317 318 304 330 342
refl 314
law 344
subst 316 308 304 343 345
+ 1 311
= 312 347
spec 41 17 76
refl 309
law 350
subst 348 307 17 349 351
subst 313 314 305 346 352
* 77 163
+ 310 323
= 354 355
spec 339 39 340
spec 356 139 357
subst 303 309 305 353 358
subst 303 305 146 306 359
refl 300
law 361
subst 302 294 146 360 362
+ 1 297
= 298 364
= 296 1
* 1 139
+ 40 367
* 5 39
* 5 142
+ 369 370
= 371 1
+ 1 367
+ 5 370
= 374 8
* 5 8
+ 90 47
= 376 377
spec 62 1 76
spec 61 1 379
spec 378 17 380
refl 373
law 382
subst 375 367 261 381 383
+ 1 370
= 371 385
spec 41 1 76
refl 368
law 388
subst 386 40 1 387 389
subst 372 373 262 384 390
* 5 163
+ 369 47
= 392 393
spec 61 39 379
spec 394 139 395
subst 366 368 262 391 396
refl 295
law 398
subst 365 293 262 397 399
subst 299 300 263 363 400
* 142 1
+ 47 323
= 402 403
spec 68 1 76
spec 67 17 405
spec 404 140 406
subst 260 295 263 401 407
subst 260 263 149 292 408
refl 257
law 410
subst 259 251 149 409 411
+ 1 254
= 255 413
= 253 1
* 39 39
* 39 139
+ 416 417
* 39 142
+ 416 419
= 420 1
+ 39 417
+ 39 419
= 423 163
= 419 1
* 39 17
+ 43 426
* 39 5
* 39 77
+ 428 429
= 430 1
+ 1 426
+ 5 429
= 433 8
spec 44 17 76
refl 432
law 436
subst 434 426 17 435 437
+ 1 429
= 430 439
spec 44 1 76
refl 427
law 442
subst 440 43 1 441 443
subst 431 432 139 438 444
* 39 8
+ 428 43
= 446 447
all 448
spec 62 39 76
spec 449 1 450
spec 448 17 451
subst 425 427 139 445 452
refl 422
law 454
subst 424 417 139 453 455
+ 1 419
= 420 457
spec 44 39 76
refl 418
law 460
subst 458 416 39 459 461
subst 421 422 140 456 462
* 39 163
+ 416 43
= 464 465
spec 449 39 450
spec 466 139 467
subst 415 418 140 463 468
refl 252
law 470
subst 414 250 140 469 471
subst 256 257 150 412 472
* 143 1
+ 43 402
= 474 475
* 241 1
+ 43 47
= 477 478
all 479
spec 68 39 76
spec 480 139 481
spec 476 140 482
subst 145 252 150 473 483
subst 145 150 136 249 484
* 140 71
* 143 97
= 487 474
= 97 1
+ 39 17
+ 490 1
+ 39 77
+ 492 5
= 493 1
+ 39 25
+ 77 5
+ 39 496
= 497 163
+ 1 77
= 192 499
spec 15 17 76
spec 500 1 501
refl 495
law 503
subst 498 25 139 502 504
+ 492 1
+ 39 192
= 506 507
spec 245 17 246
spec 508 1 509
subst 494 495 140 505 510
= 97 13
= 96 1
+ 17 39
spec 500 39 501
+ 77 39
= 1 516
= 516 1
+ 17 0
s 519
+ 77 0
s 521
= 522 108
add0 17
law 524
refl 520
law 526
subst 523 519 17 525 527
addS 17 0
law 529
subst 518 520 70 528 530
refl 514
law 532
subst 517 514 70 531 533
subst 513 514 490 515 534
subst 512 70 490 535 100
subst 489 491 140 511 536
refl 486
law 538
subst 488 71 140 537 539
* 1 97
= 117 541
refl 115
law 543
subst 542 71 140 537 544
subst 138 486 141 540 545
subst 138 141 136 485 546
subst 137 115 136 547 544
+ 39 81
+ 17 17
+ 128 550
+ 128 551
+ 110 552
+ 1 553
+ 1 554
+ 549 555
+ 39 78
+ 77 77
+ 151 558
+ 151 559
+ 90 560
+ 5 561
+ 5 562
+ 557 563
= 564 1
+ 81 555
+ 39 566
+ 78 563
+ 39 568
= 569 163
= 568 1
+ 81 554
+ 1 572
+ 78 562
+ 5 574
= 575 8
= 574 1
+ 81 553
+ 1 578
+ 78 561
+ 5 580
= 581 8
= 580 1
+ 81 552
+ 110 584
+ 78 560
+ 90 586
= 587 182
= 586 1
+ 81 551
+ 128 590
+ 78 559
+ 151 592
= 593 189
= 592 1
+ 81 550
+ 128 596
+ 78 558
+ 151 598
= 599 189
= 598 1
+ 81 17
+ 17 602
+ 78 77
+ 77 604
= 605 192
+ 78 1
= 607 321
spec 15 81 76
spec 608 17 609
refl 603
law 611
subst 606 602 129 610 612
+ 78 192
+ 77 607
= 614 615
+ 87 8
+ 87 1
+ 5 618
= 617 619
all 620
spec 34 81 76
spec 621 17 622
spec 616 17 623
subst 601 603 130 613 624
refl 597
law 626
subst 600 596 130 625 627
+ 78 189
+ 151 607
= 629 630
spec 621 128 622
spec 631 550 632
subst 595 597 131 628 633
refl 591
law 635
subst 594 590 131 634 636
spec 631 551 632
subst 589 591 132 637 638
refl 585
law 640
subst 588 584 132 639 641
+ 78 182
+ 90 607
= 643 644
spec 621 110 622
spec 645 552 646
subst 583 585 133 642 647
refl 579
law 649
subst 582 578 133 648 650
+ 78 8
+ 5 607
= 652 653
spec 621 1 622
spec 654 553 655
subst 577 579 134 651 656
refl 573
law 658
subst 576 572 134 657 659
spec 654 554 655
subst 571 573 135 660 661
refl 567
law 663
subst 570 566 135 662 664
+ 557 1
+ 39 607
= 666 667
spec 245 81 246
spec 668 555 669
subst 565 567 136 665 670
+ 549 113
+ 557 125
= 673 666
= 125 1
+ 1 1
+ 553 676
+ 5 5
+ 561 678
= 679 1
+ 1 552
+ 1 681
+ 110 682
+ 5 560
+ 5 684
+ 90 685
= 686 1
+ 110 681
+ 1 688
+ 90 684
+ 5 690
= 691 8
+ 90 8
+ 5 182
= 693 694
+ 81 1
+ 5 696
= 278 697
all 698
spec 34 110 76
spec 699 1 700
spec 695 552 701
refl 689
law 703
subst 692 688 554 702 704
spec 695 681 701
subst 687 689 555 705 706
+ 552 676
+ 110 708
+ 560 678
+ 90 710
= 711 182
= 710 1
+ 1 551
+ 1 714
+ 128 715
+ 5 559
+ 5 717
+ 151 718
= 719 1
+ 128 714
+ 1 721
+ 151 717
+ 5 723
= 724 8
+ 151 8
+ 5 189
= 726 727
* 17 86
+ 729 8
+ 729 1
+ 5 731
= 730 732
all 733
spec 34 128 76
spec 734 1 735
spec 728 551 736
refl 722
law 738
subst 725 721 681 737 739
spec 728 714 736
subst 720 722 682 740 741
+ 551 676
+ 128 743
+ 559 678
+ 151 745
= 746 189
= 745 1
+ 1 550
+ 1 749
+ 128 750
+ 5 558
+ 5 752
+ 151 753
= 754 1
+ 128 749
+ 1 756
+ 151 752
+ 5 758
= 759 8
spec 728 550 736
refl 757
law 762
subst 760 756 714 761 763
spec 728 749 736
subst 755 757 715 764 765
+ 550 676
+ 128 767
+ 558 678
+ 151 769
= 770 189
= 769 1
+ 1 139
+ 17 773
+ 5 142
+ 77 775
= 776 1
+ 17 139
+ 1 778
+ 77 142
+ 5 780
= 781 8
spec 222 17 223
refl 779
law 784
subst 782 778 749 783 785
spec 222 139 223
subst 777 779 750 786 787
+ 17 676
+ 17 789
+ 77 678
+ 77 791
= 792 192
= 791 1
+ 1 25
+ 5 496
= 796 8
refl 795
law 798
subst 797 25 139 502 799
spec 222 1 223
subst 794 795 773 800 801
refl 790
law 803
subst 793 789 773 802 804
+ 558 1
+ 77 192
= 806 807
+ 86 5
+ 809 1
= 810 195
all 811
spec 23 17 76
spec 812 17 813
spec 808 676 814
subst 772 790 774 805 815
subst 772 774 750 788 816
refl 768
law 818
subst 771 767 750 817 819
+ 559 1
+ 151 806
= 821 822
+ 729 5
+ 824 1
= 825 730
all 826
spec 23 128 76
spec 827 550 828
spec 823 676 829
subst 748 768 751 820 830
subst 748 751 715 766 831
refl 744
law 833
subst 747 743 715 832 834
+ 560 1
+ 151 821
= 836 837
spec 827 551 828
spec 838 676 839
subst 713 744 716 835 840
subst 713 716 682 742 841
refl 709
law 843
subst 712 708 682 842 844
+ 561 1
+ 90 836
= 846 847
spec 280 552 281
spec 848 676 849
subst 680 709 683 845 850
subst 680 683 555 707 851
+ 553 112
+ 561 124
= 854 846
= 124 1
+ 39 39
* 857 1
* 857 5
= 859 1
+ 43 43
+ 428 428
= 862 1
+ 1 43
+ 5 428
= 865 8
refl 864
law 867
subst 866 43 1 441 868
+ 1 428
= 862 870
refl 861
law 872
subst 871 43 1 441 873
subst 863 864 676 869 874
= 858 861
spec 480 39 481
spec 876 1 877
subst 860 861 676 875 878
= 124 52
= 1 857
= 857 1
+ 39 0
s 883
= 884 108
add0 39
law 886
refl 884
law 888
subst 885 883 39 887 889
addS 39 0
law 891
subst 882 884 106 890 892
refl 857
law 894
subst 881 857 106 893 895
refl 112
law 897
subst 880 106 857 896 898
subst 856 858 676 879 899
refl 853
law 901
subst 855 112 676 900 902
+ 1 124
= 125 904
= 123 1
+ 552 110
+ 560 90
= 908 1
+ 110 551
+ 128 910
+ 151 182
= 912 274
spec 734 110 735
spec 913 551 914
+ 551 110
+ 128 916
+ 559 90
+ 151 918
= 919 189
= 918 1
+ 110 550
+ 128 922
spec 913 550 914
+ 550 110
+ 128 925
+ 558 90
+ 151 927
= 928 189
= 927 1
+ 110 17
+ 17 931
spec 213 17 214
+ 17 110
+ 17 934
+ 77 90
+ 77 936
= 937 192
spec 500 110 501
refl 935
law 940
subst 938 934 931 939 941
spec 808 110 814
subst 930 935 932 942 943
subst 930 932 922 933 944
refl 926
law 946
subst 929 925 922 945 947
spec 823 110 829
subst 921 926 923 948 949
subst 921 923 910 924 950
refl 917
law 952
subst 920 916 910 951 953
spec 838 110 839
subst 909 917 911 954 955
subst 909 911 553 915 956
+ 1 90
= 123 958
= 122 1
* 550 163
* 558 241
= 962 1
+ 128 17
+ 964 964
+ 151 77
+ 966 966
= 967 1
+ 17 964
+ 128 969
+ 77 966
+ 151 971
= 972 189
spec 194 17 201
refl 970
law 975
subst 973 969 551 974 976
+ 966 1
= 978 193
spec 827 17 828
spec 979 964 980
subst 968 970 552 977 981
* 17 163
+ 983 983
* 77 241
+ 985 985
= 986 1
+ 964 983
+ 966 985
= 989 978
= 985 1
+ 17 128
spec 500 128 501
+ 307 58
+ 310 319
= 995 1
+ 17 58
+ 77 319
= 998 192
refl 997
law 1000
subst 999 58 128 327 1001
+ 1 319
= 995 1003
refl 994
law 1005
subst 1004 307 17 349 1006
subst 996 997 992 1002 1007
spec 356 1 357
subst 991 994 992 1008 1009
subst 991 992 964 993 1010
refl 988
law 1012
subst 990 983 964 1011 1013
+ 1 985
= 986 1015
refl 984
law 1017
subst 1016 983 964 1011 1018
subst 987 988 965 1014 1019
* 558 1
+ 323 323
= 1021 1022
* 809 1
+ 336 47
= 1024 1025
all 1026
spec 68 17 76
spec 1027 17 1028
spec 1023 163 1029
subst 963 984 965 1020 1030
subst 963 965 552 982 1031
* 550 108
* 558 6
= 1034 1021
= 6 1
+ 1 39
spec 15 1 76
spec 14 39 1038
+ 5 39
= 1 1040
= 1040 1
+ 1 0
s 1043
+ 5 0
s 1045
= 1046 108
add0 1
law 1048
refl 1044
law 1050
subst 1047 1043 1 1049 1051
addS 1 0
law 1053
subst 1042 1044 108 1052 1054
refl 1037
law 1056
subst 1041 1037 108 1055 1057
subst 1036 1037 163 1039 1058
refl 1033
law 1060
subst 1035 108 163 1059 1061
* 1 6
= 122 1063
= 121 1
* 857 17
* 857 77
= 1067 1
+ 426 426
+ 429 429
= 1070 1
+ 17 426
+ 77 429
= 1073 192
refl 1072
law 1075
subst 1074 426 17 435 1076
= 1070 439
refl 1069
law 1079
subst 1078 426 17 435 1080
subst 1071 1072 550 1077 1081
spec 876 17 877
subst 1068 1069 550 1082 1083
= 121 324
refl 107
law 1086
subst 1085 106 857 896 1087
subst 1065 1066 550 1084 1088
refl 109
law 1090
subst 1064 107 550 1089 1091
subst 960 1033 961 1062 1092
subst 960 961 552 1032 1093
refl 111
law 1095
subst 959 109 552 1094 1096
subst 906 907 553 957 1097
refl 113
law 1099
subst 905 111 553 1098 1100
subst 675 853 677 903 1101
subst 675 677 555 852 1102
refl 672
law 1104
subst 674 113 555 1103 1105
+ 1 125
= 126 1107
= 79 1
+ 81 39
spec 608 39 609
+ 78 39
= 1 1112
= 1112 1
+ 81 0
s 1115
+ 78 0
s 1117
= 1118 108
add0 81
law 1120
refl 1116
law 1122
subst 1119 1115 81 1121 1123
addS 81 0
law 1125
subst 1114 1116 105 1124 1126
refl 1110
law 1128
subst 1113 1110 105 1127 1129
subst 1109 1110 549 1111 1130
refl 114
law 1132
subst 1108 105 549 1131 1133
subst 127 672 556 1106 1134
subst 127 556 136 671 1135
subst 127 136 115 548 1136
mp 116 120 1137
intro 1138
subst 94 71 5 104 1139
mp 85 76 1140
intro 1141
gen 1142
mp 75 76 1143
intro 1144
dne 1145
intro 1146
gen 1147
gen 1148
intro 1149
+ 77 17
* 1151 5
= 1152 1
* 1 18
* 5 1151
= 1155 1
+ 128 52
* 5 17
+ 151 1158
= 1159 1
+ 58 52
+ 319 1158
+ 319 1
= 1162 1163
spec 54 1 76
spec 53 5 1165
refl 1161
law 1167
subst 1164 52 47 1166 1168
+ 1 1158
= 1159 1170
spec 53 17 1165
refl 1157
law 1173
subst 1171 128 58 1172 1174
subst 1160 1161 65 1169 1175
* 5 192
+ 151 47
= 1177 1178
spec 61 17 379
spec 1179 5 1180
subst 1156 1157 65 1176 1181
* 1151 1
* 1 1151
= 1183 1184
spec 54 18 76
spec 1185 1 1186
subst 1153 1154 65 1182 1187
gen 1188
gen 1189
gen 1190
mp 69 1150 1191
intro 1192
+ 5 108
* 17 1194
* 17 108
+ 57 1196
= 1195 1197
imp 60 1198
all 1199
* 5 1043
* 5 0
+ 47 1202
= 1201 1203
ind 60
* 17 1045
= 1206 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 1210 1211
* 17 0
= 1 1213
mul0 5
law 1215
refl 1202
law 1217
subst 1214 1202 0 1216 1218
refl 1209
law 1220
subst 1212 0 1202 1219 1221
= 1 1210
add0 47
law 1224
subst 1223 1209 47 1225 1221
subst 1208 1209 1203 1222 1226
= 1206 58
refl 1201
law 1229
subst 1228 1043 1 1049 1230
subst 1207 47 1203 1227 1231
mp 1204 1205 1232
+ 17 6
* 77 1234
= 1235 1
* 17 9
s 18
* 77 1238
= 1239 1
+ 56 17
* 77 18
+ 1242 77
= 1243 1
+ 59 17
* 77 17
+ 1246 319
+ 1247 77
= 1248 1
+ 58 17
+ 57 1250
+ 319 77
+ 1246 1252
+ 1246 1
= 1253 1254
* 77 6
= 1 1256
mulS 17 1
law 1258
refl 1196
law 1260
subst 1257 1196 1250 1259 1261
refl 1251
law 1263
subst 1255 1250 1196 1262 1264
+ 1247 1
+ 1246 1163
= 1266 1267
* 86 77
+ 1269 5
+ 1270 1
+ 1269 8
= 1271 1272
all 1273
spec 23 57 76
spec 1274 58 1275
spec 1268 17 1276
subst 1249 1251 1197 1265 1277
= 1243 499
refl 1241
law 1280
subst 1279 56 59 76 1281
subst 1244 1245 1197 1278 1282
mulS 17 8
law 1284
subst 1240 1241 1197 1283 1285
= 1235 323
addS 5 1
law 1288
refl 1195
law 1290
subst 1287 1194 9 1289 1291
subst 1236 1237 1197 1286 1292
intro 1293
gen 1294
mp 1200 1233 1295
gen 1296
gen 1297
mp 63 1193 1298
intro 1299
* 5 108
* 108 5
= 1301 1302
imp 53 1303
all 1304
* 1 0
= 1306 36
ind 53
= 1202 1
* 0 5
= 1 1310
spec 37 1 76
refl 36
law 1313
subst 1311 36 0 1312 1314
mul0 1
law 1316
subst 1309 0 36 1315 1317
mp 1307 1308 1318
* 17 6
= 1320 1
+ 47 5
+ 57 17
= 1323 1
+ 52 5
* 6 17
= 1 1326
spec 50 1 76
spec 49 5 1328
refl 1302
law 1330
subst 1327 1302 1325 1329 1331
= 1323 139
refl 1322
law 1334
subst 1333 47 52 76 1335
subst 1324 1325 1302 1332 1336
mulS 5 1
law 1338
subst 1321 1322 1302 1337 1339
intro 1340
gen 1341
mp 1305 1319 1342
gen 1343
mp 55 1300 1344
intro 1345
* 6 108
+ 1301 108
= 1347 1348
imp 49 1349
all 1350
* 108 0
+ 1306 0
= 1352 1353
ind 49
* 6 0
= 1356 1
= 0 1
+ 1202 0
= 1 1359
add0 1306
law 1361
refl 1353
law 1363
subst 1360 1353 1306 1362 1364
= 1 1202
refl 1306
law 1367
subst 1366 1306 0 1317 1368
subst 1358 1306 1353 1365 1369
mul0 108
law 1371
subst 1357 0 1353 1370 1372
mp 1354 1355 1373
* 70 6
= 1375 1
+ 46 6
* 70 5
+ 1378 70
= 1379 1
+ 48 6
+ 57 5
+ 1382 70
= 1383 1
+ 48 5
s 1385
+ 1382 17
s 1387
= 1388 1
+ 1322 1
s 1390
+ 1323 5
s 1392
= 1393 1
+ 1322 108
+ 1323 6
+ 1 6
= 1396 1397
= 1 1320
refl 1301
law 1400
subst 1399 1301 1322 1339 1401
refl 1395
law 1403
subst 1398 1322 1301 1402 1404
= 1 1396
addS 1322 1
law 1407
subst 1406 1395 1391 1408 1404
subst 1394 1395 1348 1405 1409
= 1388 108
+ 1382 1
+ 1211 5
= 1412 1413
+ 1246 5
+ 1415 1
+ 1254 5
= 1416 1417
all 1418
spec 29 47 76
spec 1419 1 1420
spec 1414 5 1421
refl 1386
law 1423
subst 1411 1385 1390 1422 1424
subst 1389 1391 1348 1410 1425
addS 48 5
law 1427
subst 1384 1386 1348 1426 1428
+ 1 70
= 1379 1430
refl 1377
law 1432
subst 1431 46 48 76 1433
subst 1380 1381 1348 1429 1434
mulS 6 1
law 1436
subst 1376 1377 1348 1435 1437
intro 1438
gen 1439
mp 1351 1374 1440
gen 1441
mp 51 1346 1442
intro 1443
* 39 108
= 1445 108
imp 44 1446
all 1447
* 39 0
= 1449 0
ind 44
mul0 39
law 1452
mp 1450 1451 1453
* 39 6
= 1455 1
+ 43 39
+ 428 39
= 1458 1
+ 43 0
s 1460
+ 428 0
s 1462
= 1463 1
s 43
s 428
= 1466 108
refl 1465
law 1468
subst 1467 43 1 76 1469
= 1463 108
add0 43
law 1472
refl 1461
law 1474
subst 1471 1460 43 1473 1475
subst 1464 1465 108 1470 1476
addS 43 0
law 1478
subst 1459 1461 108 1477 1479
mulS 39 1
law 1481
subst 1456 1457 108 1480 1482
intro 1483
gen 1484
mp 1448 1454 1485
mp 45 1444 1486
intro 1487
= 369 1
+ 1306 1
+ 1202 5
= 1491 1
spec 3 1 76
= 1491 13
refl 1490
law 1495
subst 1494 1306 0 1317 1496
subst 1492 2 1 1493 1497
mulS 1 0
law 1499
subst 1489 1490 1 1498 1500
gen 1501
mp 42 1488 1502
intro 1503
* 0 108
= 1505 0
imp 37 1506
all 1507
* 0 0
= 1509 0
ind 37
mul0 0
law 1512
mp 1510 1511 1513
* 0 6
= 1515 1
+ 36 0
+ 1310 0
= 1518 1
add0 36
law 1520
subst 1519 36 0 76 1521
mulS 0 1
law 1523
subst 1516 1517 0 1522 1524
intro 1525
gen 1526
mp 1508 1514 1527
mp 38 1504 1528
intro 1529
+ 77 18
= 1531 1
+ 1151 5
= 1533 1
+ 5 17
+ 1535 1
+ 17 77
+ 1537 1
+ 17 192
= 1538 1539
+ 496 1
= 1541 220
all 1542
spec 23 5 76
spec 1543 17 1544
spec 1540 1 1545
= 1533 13
spec 500 5 501
refl 19
law 1549
subst 1547 18 1535 1548 1550
subst 1534 1536 31 1546 1551
= 1 1533
+ 1151 1
+ 77 25
= 1554 1555
spec 812 5 813
spec 1556 1 1557
subst 1553 19 20 1558 1550
subst 1532 19 31 1552 1559
gen 1560
gen 1561
gen 1562
mp 35 1530 1563
intro 1564
+ 17 13
+ 496 17
= 1 1567
spec 812 1 813
spec 1542 5 1569
refl 26
law 1571
subst 1568 26 1566 1570 1572
= 1531 192
= 25 139
spec 15 5 76
spec 1575 1 1576
refl 20
law 1578
subst 1574 8 13 1577 1579
subst 1532 1566 26 1573 1580
subst 1534 20 26 1581 1558
gen 1582
gen 1583
gen 1584
mp 30 1565 1585
intro 1586
+ 18 108
+ 17 1194
= 1588 1589
imp 21 1590
all 1591
+ 8 0
+ 5 1043
= 1593 1594
ind 21
+ 18 0
= 1597 1
= 18 25
= 1 1045
refl 1043
law 1601
subst 1600 1043 1 1049 1602
refl 8
law 1604
subst 1599 1 1043 1603 1605
add0 8
law 1607
subst 1598 8 1594 1606 1608
mp 1595 1596 1609
+ 1151 6
= 1611 1
s 19
s 1533
= 1614 1
s 20
s 1531
= 1617 1
+ 17 9
+ 77 1238
= 1620 192
= 1 1234
refl 1194
law 1623
subst 1622 1194 9 1289 1624
refl 1619
law 1626
subst 1621 9 1194 1625 1627
= 1 1620
addS 17 8
law 1630
subst 1629 1619 1616 1631 1627
subst 1618 1619 1589 1628 1632
= 1614 108
refl 1613
law 1635
subst 1634 19 20 76 1636
subst 1615 1616 1589 1633 1637
addS 18 1
law 1639
subst 1612 1613 1589 1638 1640
intro 1641
gen 1642
mp 1592 1610 1643
gen 1644
gen 1645
mp 24 1587 1646
intro 1647
+ 108 5
= 1194 1649
imp 14 1650
all 1651
= 1043 2
ind 14
= 1045 1
+ 0 5
= 1 1656
refl 2
law 1658
subst 1657 2 1 1493 1659
subst 1655 1 2 1660 1049
mp 1653 1654 1661
= 1234 1
= 1238 1
s 13
+ 6 17
= 1 1666
spec 11 1 76
spec 10 5 1668
refl 1649
law 1670
subst 1667 1649 1665 1669 1671
= 1238 108
refl 9
law 1674
subst 1673 8 13 76 1675
subst 1664 1665 1649 1672 1676
subst 1663 9 1649 1677 1289
intro 1678
gen 1679
mp 1652 1662 1680
gen 1681
mp 16 1648 1682
intro 1683
+ 6 108
s 1194
= 1685 1686
imp 10 1687
all 1688
+ 108 0
= 1690 1044
ind 10
+ 6 0
= 1693 1
= 6 108
refl 108
law 1696
subst 1695 1 1043 1603 1697
add0 108
law 1699
subst 1694 108 1044 1698 1700
mp 1691 1692 1701
+ 70 6
= 1703 1
s 7
+ 70 5
s 1706
= 1707 1
s 9
s 1238
= 1710 108
refl 1709
law 1712
subst 1711 9 1194 1625 1713
= 1707 108
refl 1705
law 1716
subst 1715 7 9 76 1717
subst 1708 1709 1686 1714 1718
addS 6 1
law 1720
subst 1704 1705 1686 1719 1721
intro 1722
gen 1723
mp 1689 1702 1724
gen 1725
mp 12 1684 1726
intro 1727
+ 0 108
= 1729 108
imp 3 1730
all 1731
+ 0 0
= 1733 0
ind 3
add0 0
law 1736
mp 1734 1735 1737
+ 0 6
= 1739 1
s 2
s 1656
= 1742 108
refl 1741
law 1744
subst 1743 2 1 76 1745
addS 0 1
law 1747
subst 1740 1741 108 1746 1748
intro 1749
gen 1750
mp 1732 1738 1751
mp 4 1728 1752"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (n0 * n0)) + n2) = (n1 * n1)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ (n0 * n0)) + n2) = (n1 * n1)))))) :=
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
