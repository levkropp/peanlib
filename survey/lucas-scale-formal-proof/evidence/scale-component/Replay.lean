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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
s 83
+ 84 2
= 85 6
imp 86 10
all 87
imp 88 10
* 6 2
= 90 14
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 6
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
s 26
+ 104 2
= 105 40
imp 106 10
all 107
imp 108 10
+ 5 2
= 110 40
imp 111 10
all 112
imp 113 10
* 40 33
+ 115 26
s 116
+ 117 2
v n5
* 40 119
+ 120 4
= 118 121
imp 122 10
all 123
imp 124 10
= 14 82
imp 125 126
+ 121 2
= 128 116
imp 129 10
all 130
imp 131 10
v n11
* 133 40
+ 134 33
+ 135 0
v n10
* 133 137
v n9
+ 138 139
= 136 140
* 83 6
s 142
= 85 143
imp 144 10
all 145
imp 146 10
* 2 143
+ 148 83
= 14 149
imp 150 10
all 151
imp 152 10
imp 153 10
imp 147 154
imp 155 10
v n16
v n15
* 157 158
v n14
+ 159 160
= 25 161
imp 162 10
all 163
imp 164 10
* 24 6
s 166
+ 167 2
s 24
* 169 0
s 170
= 168 171
imp 172 10
all 173
imp 174 10
* 2 171
+ 176 166
= 4 177
imp 178 10
all 179
imp 180 10
imp 181 10
imp 175 182
imp 183 10
imp 64 184
imp 165 185
all 186
all 187
s 119
+ 189 2
v n13
* 160 191
v n12
+ 192 193
s 194
* 195 6
s 196
= 190 197
imp 198 10
all 199
imp 200 10
* 2 197
+ 202 119
= 14 203
imp 204 10
all 205
imp 206 10
imp 207 10
imp 201 208
imp 209 10
imp 210 10
imp 188 211
imp 212 10
imp 213 10
imp 156 214
imp 215 10
imp 216 10
all 217
imp 218 10
imp 219 10
all 220
imp 221 10
* 157 191
+ 223 193
= 25 224
imp 225 10
all 226
imp 227 10
imp 228 185
all 229
all 230
* 160 133
+ 232 137
s 233
* 234 6
s 235
= 110 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 4
= 14 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 249 10
imp 231 250
imp 251 10
imp 252 10
imp 156 253
imp 254 10
imp 255 10
all 256
imp 257 10
imp 258 10
all 259
imp 260 10
= 25 40
imp 262 10
all 263
imp 264 10
imp 265 185
all 266
all 267
* 104 6
s 269
= 3 270
imp 271 10
all 272
imp 273 10
* 2 270
+ 275 0
= 14 276
imp 277 10
all 278
imp 279 10
imp 280 10
imp 274 281
imp 282 10
imp 283 10
imp 268 284
imp 285 10
imp 286 10
imp 156 287
imp 288 10
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
* 90 26
= 296 14
imp 297 10
imp 295 298
imp 299 10
imp 300 10
imp 261 301
imp 302 10
imp 303 10
imp 222 304
imp 305 10
imp 306 10
imp 141 307
imp 308 10
imp 309 10
all 310
imp 311 10
imp 312 10
all 313
imp 314 10
imp 315 10
all 316
imp 317 10
imp 318 10
all 319
imp 320 10
imp 132 321
imp 322 10
imp 127 323
imp 324 10
= 105 4
imp 326 10
all 327
imp 328 10
= 6 82
imp 329 330
+ 4 2
= 332 26
imp 333 10
all 334
imp 335 10
+ 33 0
= 337 139
= 25 160
imp 339 10
all 340
imp 341 10
imp 342 185
all 343
all 344
s 193
* 346 6
s 347
= 190 348
imp 349 10
all 350
imp 351 10
* 2 348
+ 353 119
= 14 354
imp 355 10
all 356
imp 357 10
imp 358 10
imp 352 359
imp 360 10
imp 361 10
imp 345 362
imp 363 10
imp 364 10
imp 156 365
imp 366 10
imp 367 10
all 368
imp 369 10
imp 370 10
all 371
imp 372 10
= 25 193
imp 374 10
all 375
imp 376 10
imp 377 185
all 378
all 379
s 137
* 381 6
s 382
= 110 383
imp 384 10
all 385
imp 386 10
* 2 383
+ 388 4
= 14 389
imp 390 10
all 391
imp 392 10
imp 393 10
imp 387 394
imp 395 10
imp 396 10
imp 380 397
imp 398 10
imp 399 10
imp 156 400
imp 401 10
imp 402 10
all 403
imp 404 10
imp 405 10
all 406
imp 407 10
* 90 119
= 409 14
imp 410 10
imp 295 411
imp 412 10
imp 413 10
imp 408 414
imp 415 10
imp 416 10
imp 373 417
imp 418 10
imp 419 10
imp 338 420
imp 421 10
imp 422 10
all 423
imp 424 10
imp 425 10
all 426
imp 427 10
imp 428 10
all 429
imp 430 10
imp 431 10
all 432
imp 433 10
imp 336 434
imp 435 10
imp 331 436
imp 437 10
s 33
+ 439 2
= 440 119
imp 441 10
all 442
imp 443 10
= 2 82
imp 444 445
+ 119 2
= 447 33
imp 448 10
all 449
imp 450 10
+ 40 0
= 452 137
= 25 158
imp 454 10
all 455
imp 456 10
imp 457 185
all 458
all 459
s 191
* 461 6
s 462
= 190 463
imp 464 10
all 465
imp 466 10
* 2 463
+ 468 119
= 14 469
imp 470 10
all 471
imp 472 10
imp 473 10
imp 467 474
imp 475 10
imp 476 10
imp 460 477
imp 478 10
imp 479 10
imp 156 480
imp 481 10
imp 482 10
all 483
imp 484 10
imp 485 10
all 486
imp 487 10
= 25 191
imp 489 10
all 490
imp 491 10
imp 492 185
all 493
all 494
s 133
* 496 6
s 497
= 110 498
imp 499 10
all 500
imp 501 10
* 2 498
+ 503 4
= 14 504
imp 505 10
all 506
imp 507 10
imp 508 10
imp 502 509
imp 510 10
imp 511 10
imp 495 512
imp 513 10
imp 514 10
imp 156 515
imp 516 10
imp 517 10
all 518
imp 519 10
imp 520 10
all 521
imp 522 10
* 90 4
= 524 14
imp 525 10
imp 295 526
imp 527 10
imp 528 10
imp 523 529
imp 530 10
imp 531 10
imp 488 532
imp 533 10
imp 534 10
imp 453 535
imp 536 10
imp 537 10
all 538
imp 539 10
imp 540 10
all 541
imp 542 10
imp 543 10
all 544
imp 545 10
imp 546 10
all 547
imp 548 10
imp 451 549
imp 550 10
imp 446 551
imp 552 10
* 139 6
+ 4 554
* 0 14
* 139 2
+ 556 557
= 555 558
imp 559 10
all 560
imp 561 10
imp 562 10
all 563
imp 564 10
imp 553 565
imp 438 566
imp 325 567
imp 114 568
imp 109 569
all 570
all 571
all 572
all 573
all 574
all 575
all 576
imp 103 577
all 578
imp 579 10
imp 81 580
imp 581 10
= 85 119
imp 583 10
all 584
imp 585 10
= 90 26
imp 587 10
all 588
imp 589 10
= 2 119
imp 96 591
imp 590 592
all 593
imp 594 10
imp 586 595
imp 596 10
* 119 4
s 598
+ 599 2
* 119 0
= 600 601
imp 602 10
all 603
imp 604 10
imp 605 330
+ 601 2
= 607 598
imp 608 10
all 609
imp 610 10
* 40 26
+ 612 0
= 613 115
* 191 193
= 25 615
imp 616 10
all 617
imp 618 10
imp 619 185
all 620
all 621
s 138
* 623 6
s 624
= 190 625
imp 626 10
all 627
imp 628 10
* 2 625
+ 630 119
= 14 631
imp 632 10
all 633
imp 634 10
imp 635 10
imp 629 636
imp 637 10
imp 638 10
imp 622 639
imp 640 10
imp 641 10
imp 156 642
imp 643 10
imp 644 10
all 645
imp 646 10
imp 647 10
all 648
imp 649 10
* 191 133
= 25 651
imp 652 10
all 653
imp 654 10
imp 655 185
all 656
all 657
* 133 139
s 659
* 660 6
s 661
= 110 662
imp 663 10
all 664
imp 665 10
* 2 662
+ 667 4
= 14 668
imp 669 10
all 670
imp 671 10
imp 672 10
imp 666 673
imp 674 10
imp 675 10
imp 658 676
imp 677 10
imp 678 10
imp 156 679
imp 680 10
imp 681 10
all 682
imp 683 10
imp 684 10
all 685
imp 686 10
imp 687 414
imp 688 10
imp 689 10
imp 650 690
imp 691 10
imp 692 10
imp 614 693
imp 694 10
imp 695 10
all 696
imp 697 10
imp 698 10
all 699
imp 700 10
imp 701 10
all 702
imp 703 10
imp 704 10
all 705
imp 706 10
imp 611 707
imp 708 10
imp 606 709
imp 710 10
= 110 0
imp 712 10
all 713
imp 714 10
imp 715 445
+ 0 2
= 717 4
imp 718 10
all 719
imp 720 10
+ 26 0
= 722 33
= 190 383
imp 724 10
all 725
imp 726 10
+ 388 119
= 14 728
imp 729 10
all 730
imp 731 10
imp 732 10
imp 727 733
imp 734 10
imp 735 10
imp 380 736
imp 737 10
imp 738 10
imp 156 739
imp 740 10
imp 741 10
all 742
imp 743 10
imp 744 10
all 745
imp 746 10
= 25 133
imp 748 10
all 749
imp 750 10
imp 751 185
all 752
all 753
s 139
* 755 6
s 756
= 110 757
imp 758 10
all 759
imp 760 10
* 2 757
+ 762 4
= 14 763
imp 764 10
all 765
imp 766 10
imp 767 10
imp 761 768
imp 769 10
imp 770 10
imp 754 771
imp 772 10
imp 773 10
imp 156 774
imp 775 10
imp 776 10
all 777
imp 778 10
imp 779 10
all 780
imp 781 10
imp 782 529
imp 783 10
imp 784 10
imp 747 785
imp 786 10
imp 787 10
imp 723 788
imp 789 10
imp 790 10
all 791
imp 792 10
imp 793 10
all 794
imp 795 10
imp 796 10
all 797
imp 798 10
imp 799 10
all 800
imp 801 10
imp 721 802
imp 803 10
imp 716 804
imp 805 10
* 26 6
+ 0 807
* 26 2
+ 14 809
= 808 810
imp 811 10
all 812
imp 813 10
imp 814 10
all 815
imp 816 10
imp 806 817
imp 711 818
imp 597 819
all 820
all 821
all 822
all 823
all 824
= 85 0
imp 826 10
all 827
imp 828 10
= 90 4
imp 830 10
all 831
imp 832 10
= 2 0
imp 96 834
imp 833 835
all 836
imp 837 10
imp 829 838
imp 839 10
* 6 133
s 841
+ 842 2
= 843 171
imp 844 10
all 845
imp 846 10
+ 176 841
= 4 848
imp 849 10
all 850
imp 851 10
imp 852 10
imp 847 853
imp 854 10
imp 64 855
imp 265 856
all 857
all 858
= 190 270
imp 860 10
all 861
imp 862 10
+ 275 119
= 14 864
imp 865 10
all 866
imp 867 10
imp 868 10
imp 863 869
imp 870 10
imp 871 10
imp 859 872
imp 873 10
imp 874 10
imp 156 875
imp 876 10
imp 877 10
all 878
imp 879 10
imp 880 10
all 881
imp 882 10
* 0 26
s 884
+ 885 2
* 0 119
= 886 887
imp 888 10
all 889
imp 890 10
imp 891 330
+ 887 2
= 893 884
imp 894 10
all 895
imp 896 10
* 26 40
+ 898 0
* 26 139
= 899 900
* 133 160
= 25 902
imp 903 10
all 904
imp 905 10
imp 906 185
all 907
all 908
* 139 193
s 910
* 911 6
s 912
= 190 913
imp 914 10
all 915
imp 916 10
* 2 913
+ 918 119
= 14 919
imp 920 10
all 921
imp 922 10
imp 923 10
imp 917 924
imp 925 10
imp 926 10
imp 909 927
imp 928 10
imp 929 10
imp 156 930
imp 931 10
imp 932 10
all 933
imp 934 10
imp 935 10
all 936
imp 937 10
* 133 191
= 25 939
imp 940 10
all 941
imp 942 10
imp 943 185
all 944
all 945
* 139 133
s 947
* 948 6
s 949
= 110 950
imp 951 10
all 952
imp 953 10
* 2 950
+ 955 4
= 14 956
imp 957 10
all 958
imp 959 10
imp 960 10
imp 954 961
imp 962 10
imp 963 10
imp 946 964
imp 965 10
imp 966 10
imp 156 967
imp 968 10
imp 969 10
all 970
imp 971 10
imp 972 10
all 973
imp 974 10
imp 975 414
imp 976 10
imp 977 10
imp 938 978
imp 979 10
imp 980 10
imp 901 981
imp 982 10
imp 983 10
all 984
imp 985 10
imp 986 10
all 987
imp 988 10
imp 989 10
all 990
imp 991 10
imp 992 10
all 993
imp 994 10
imp 897 995
imp 996 10
imp 892 997
imp 998 10
= 105 119
imp 1000 10
all 1001
imp 1002 10
imp 1003 445
= 447 26
imp 1005 10
all 1006
imp 1007 10
= 452 139
imp 373 532
imp 1010 10
imp 1011 10
imp 1009 1012
imp 1013 10
imp 1014 10
all 1015
imp 1016 10
imp 1017 10
all 1018
imp 1019 10
imp 1020 10
all 1021
imp 1022 10
imp 1023 10
all 1024
imp 1025 10
imp 1008 1026
imp 1027 10
imp 1004 1028
imp 1029 10
* 40 6
+ 0 1031
* 40 2
+ 14 1033
= 1032 1034
imp 1035 10
all 1036
imp 1037 10
imp 1038 10
all 1039
imp 1040 10
imp 1030 1041
imp 999 1042
imp 883 1043
all 1044
all 1045
all 1046
all 1047
imp 840 1048
all 1049
all 1050
all 1051
imp 1052 10
imp 825 1053
imp 1054 10
imp 582 1055"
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
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
= 232 5
imp 233 89
all 234
imp 235 89
= 59 17
imp 237 89
all 238
imp 239 89
= 1 51
imp 241 89
= 1 5
imp 242 243
imp 240 244
all 245
imp 246 89
imp 236 247
imp 248 89
+ 51 1
= 250 5
imp 251 89
all 252
imp 253 89
imp 249 254
all 255
* 51 5
s 257
= 232 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 51
= 17 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
= 169 0
imp 272 89
all 273
imp 274 89
* 168 112
s 276
= 7 277
imp 278 89
all 279
imp 280 89
* 1 277
+ 282 5
= 127 283
imp 284 89
all 285
imp 286 89
imp 287 89
imp 281 288
imp 289 89
* 168 5
s 291
+ 292 1
s 168
* 294 112
s 295
= 293 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 291
= 127 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
imp 290 309
imp 275 310
all 311
all 312
imp 271 89
imp 313 314
imp 315 89
imp 316 89
imp 271 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 322 89
all 323
imp 324 89
= 250 6
imp 326 89
all 327
imp 328 89
all 329
= 250 17
imp 331 89
all 332
imp 333 89
= 250 69
imp 335 89
all 336
imp 337 89
imp 254 338
imp 334 339
all 340
all 341
* 112 1
= 343 17
imp 344 89
all 345
imp 346 89
= 343 69
imp 348 89
all 349
imp 350 89
imp 347 351
all 352
all 353
all 354
imp 173 108
all 356
all 357
= 25 69
imp 359 89
all 360
imp 361 89
imp 254 362
all 363
all 364
= 8 112
imp 366 89
all 367
imp 368 89
imp 369 240
imp 254 370
all 371
imp 121 89
imp 372 373
imp 374 89
imp 375 89
imp 254 376
imp 377 89
imp 378 89
all 379
imp 380 89
all 381
all 382
s 112
= 7 384
imp 385 89
all 386
imp 387 89
* 384 1
+ 389 5
= 390 17
imp 391 89
all 392
imp 393 89
imp 394 89
imp 388 395
imp 396 89
imp 397 89
all 398
imp 399 89
all 400
all 401
* 277 1
+ 403 5
= 404 127
imp 405 89
all 406
imp 407 89
imp 408 89
imp 281 409
imp 410 89
imp 411 290
all 412
all 413
all 414
all 415
imp 290 89
all 417
imp 418 89
all 419
all 420
all 421
imp 254 197
all 423
* 5 5
* 5 425
s 426
= 58 427
imp 428 89
all 429
imp 430 89
imp 254 431
all 432
* 112 17
* 434 59
* 148 70
= 435 436
all 437
all 438
all 439
all 440
= 250 127
imp 442 89
all 443
imp 444 89
= 8 127
imp 446 89
all 447
imp 448 89
v n5
= 59 450
imp 451 89
all 452
imp 453 89
imp 449 454
imp 254 455
all 456
= 25 112
imp 458 89
all 459
imp 460 89
= 7 17
imp 462 89
all 463
imp 464 89
* 168 450
s 466
* 467 5
* 384 450
s 469
* 470 1
s 471
= 468 472
imp 473 89
all 474
imp 475 89
imp 476 89
all 477
imp 478 89
imp 465 479
imp 461 480
imp 457 481
imp 445 482
all 483
all 484
all 485
all 486
s 70
* 5 488
+ 489 1
* 17 490
s 491
s 69
* 493 488
= 492 494
all 495
all 496
all 497
= 59 112
imp 499 89
all 500
imp 501 89
imp 204 502
imp 254 503
all 504
= 7 112
imp 506 89
all 507
imp 508 89
* 6 127
s 510
* 511 1
* 384 127
s 513
* 514 17
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 509 520
all 521
imp 522 89
all 523
imp 524 89
imp 505 525
imp 334 526
all 527
all 528
s 389
+ 434 5
* 530 531
+ 17 532
* 1 531
+ 534 17
* 535 384
+ 536 5
= 533 537
all 538
all 539
all 540
all 541
= 169 514
imp 543 89
all 544
imp 545 89
* 1 514
+ 547 17
= 450 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
* 514 1
= 556 5
imp 557 89
all 558
imp 559 89
+ 450 5
= 561 548
imp 562 89
all 563
imp 564 89
imp 565 89
imp 546 566
imp 567 89
imp 560 568
imp 555 569
all 570
all 571
all 572
all 573
all 574
= 250 112
imp 576 89
all 577
imp 578 89
= 59 127
imp 580 89
all 581
imp 582 89
imp 369 583
imp 254 584
all 585
= 5 548
imp 587 89
all 588
imp 589 89
imp 590 89
imp 546 591
imp 592 89
= 169 450
imp 594 89
all 595
imp 596 89
v n6
* 168 598
s 599
= 7 600
imp 601 89
all 602
imp 603 89
v n7
* 1 600
+ 606 5
= 605 607
imp 608 89
all 609
imp 610 89
imp 611 89
imp 604 612
imp 613 89
= 112 607
imp 615 89
all 616
imp 617 89
imp 618 89
imp 604 619
imp 620 89
imp 614 621
imp 597 622
all 623
all 624
imp 625 89
imp 593 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 369 631
imp 586 632
imp 579 633
all 634
all 635
all 636
all 637
imp 290 449
all 639
all 640
all 641
all 642
imp 200 465
all 644
all 645
s 127
+ 647 1
s 450
= 648 649
imp 650 89
all 651
imp 652 89
* 647 5
+ 654 112
= 655 450
* 647 1
+ 657 17
= 658 450
imp 659 204
imp 656 660
imp 653 661
all 662
all 663
all 664
all 665
all 666
all 667
= 169 384
imp 669 89
all 670
imp 671 89
+ 389 17
= 673 127
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
= 390 127
imp 681 89
all 682
imp 683 89
imp 684 89
imp 388 685
imp 686 89
imp 687 104
imp 680 688
all 689
all 690
all 691
all 692
imp 290 411
all 694
all 695
all 696
all 697
= 7 514
imp 699 89
all 700
imp 701 89
+ 547 5
= 450 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
imp 710 104
imp 555 711
all 712
all 713
all 714
all 715
all 716
= 128 5
imp 718 89
all 719
imp 720 89
* 168 127
s 722
= 7 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 5
= 112 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
imp 614 736
imp 597 737
all 738
all 739
imp 740 89
all 741
imp 742 89
imp 721 743
imp 372 744
imp 254 745
all 746
all 747
all 748
all 749
+ 384 1
s 654
= 751 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 112
= 17 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
= 169 598
imp 766 89
all 767
imp 768 89
* 168 605
s 770
= 7 771
imp 772 89
all 773
imp 774 89
v n8
* 1 771
+ 777 5
= 776 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 775 783
imp 784 89
imp 785 290
imp 769 786
all 787
all 788
imp 789 89
imp 765 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
all 798
all 799
all 800
all 801
* 168 776
s 803
= 7 804
imp 805 89
all 806
imp 807 89
v n9
* 1 804
+ 810 5
= 809 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 808 816
imp 817 89
imp 818 614
imp 597 819
all 820
all 821
= 169 112
imp 823 89
all 824
imp 825 89
= 450 729
imp 827 89
all 828
imp 829 89
imp 830 89
imp 727 831
imp 832 89
imp 833 614
imp 826 834
imp 822 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
imp 769 310
all 844
all 845
imp 765 89
imp 846 847
imp 848 89
imp 849 89
imp 271 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
s 598
= 169 859
imp 860 89
all 861
imp 862 89
imp 863 310
all 864
all 865
* 647 112
s 867
+ 868 1
s 647
* 870 5
s 871
= 869 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 867
= 17 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
imp 885 89
imp 866 886
imp 887 89
imp 888 89
imp 271 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 858 897
all 898
all 899
imp 858 89
all 901
imp 902 89
all 903
+ 450 112
= 905 598
v n11
= 169 907
imp 908 89
all 909
imp 910 89
imp 911 310
all 912
all 913
+ 649 1
s 809
* 916 5
s 917
= 915 918
imp 919 89
all 920
imp 921 89
* 1 918
+ 923 450
= 17 924
imp 925 89
all 926
imp 927 89
imp 928 89
imp 922 929
imp 930 89
imp 931 89
imp 914 932
imp 933 89
imp 934 89
imp 271 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 940 89
all 941
imp 942 89
v n10
= 169 944
imp 945 89
all 946
imp 947 89
imp 948 310
all 949
all 950
s 776
* 952 5
s 953
= 648 954
imp 955 89
all 956
imp 957 89
* 1 954
+ 959 127
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 958 965
imp 966 89
imp 967 89
imp 951 968
imp 969 89
imp 970 89
imp 271 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 169 776
imp 980 89
all 981
imp 982 89
imp 983 310
all 984
all 985
* 859 5
s 987
= 751 988
imp 989 89
all 990
imp 991 89
* 1 988
+ 993 112
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 992 999
imp 1000 89
imp 1001 89
imp 986 1002
imp 1003 89
imp 1004 89
imp 271 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
* 59 127
= 1014 17
s 605
+ 1016 1
= 1017 598
imp 1018 89
all 1019
imp 1020 89
= 127 0
imp 1021 1022
+ 598 1
= 1024 605
imp 1025 89
all 1026
imp 1027 89
+ 809 112
= 1029 944
v n15
= 169 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 310
all 1036
all 1037
v n13
s 1039
* 1040 5
s 1041
= 915 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 450
= 17 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
imp 1055 89
imp 1038 1056
imp 1057 89
imp 1058 89
imp 271 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
v n14
= 169 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 310
all 1073
all 1074
v n12
s 1076
* 1077 5
s 1078
= 648 1079
imp 1080 89
all 1081
imp 1082 89
* 1 1079
+ 1084 127
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1083 1090
imp 1091 89
imp 1092 89
imp 1075 1093
imp 1094 89
imp 1095 89
imp 271 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
* 59 776
= 1105 17
imp 1106 89
imp 1013 1107
imp 1108 89
imp 1109 89
imp 1104 1110
imp 1111 89
imp 1112 89
imp 1067 1113
imp 1114 89
imp 1115 89
imp 1030 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1028 1130
imp 1131 89
imp 1023 1132
imp 1133 89
imp 1015 1134
imp 1013 1135
imp 979 1136
imp 943 1137
imp 906 1138
all 1139
all 1140
all 1141
all 1142
all 1143
all 1144
all 1145
= 7 0
imp 1147 89
all 1148
imp 1149 89
= 51 0
imp 1150 1151
+ 0 112
= 1153 127
= 169 809
imp 1155 89
all 1156
imp 1157 89
imp 1158 310
all 1159
all 1160
* 1016 5
s 1162
= 915 1163
imp 1164 89
all 1165
imp 1166 89
* 1 1163
+ 1168 450
= 17 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1167 1174
imp 1175 89
imp 1176 89
imp 1161 1177
imp 1178 89
imp 1179 89
imp 271 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
= 648 258
imp 1189 89
all 1190
imp 1191 89
+ 263 127
= 17 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1192 1198
imp 1199 89
imp 1200 89
imp 313 1201
imp 1202 89
imp 1203 89
imp 271 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
* 59 51
= 1213 17
imp 1214 89
imp 1013 1215
imp 1216 89
imp 1217 89
imp 1212 1218
imp 1219 89
imp 1220 89
imp 1188 1221
imp 1222 89
imp 1223 89
imp 1154 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 97 1238
imp 1239 89
imp 1152 1240
imp 1241 89
all 1242
imp 186 89
imp 1244 204
all 1245
all 1246
= 751 258
imp 1248 89
all 1249
imp 1250 89
+ 263 112
= 17 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1251 1257
imp 1258 89
imp 1259 89
imp 313 1260
imp 1261 89
imp 1262 89
imp 271 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 241
all 1272
= 751 872
imp 1274 89
all 1275
imp 1276 89
+ 877 112
= 17 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1277 1283
imp 1284 89
imp 1285 89
imp 866 1286
imp 1287 89
imp 1288 89
imp 271 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
= 169 605
imp 1298 89
all 1299
imp 1300 89
imp 1301 310
all 1302
all 1303
* 649 5
s 1305
= 751 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 112
= 17 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
imp 1319 89
imp 1304 1320
imp 1321 89
imp 1322 89
imp 271 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
* 168 1
= 5 1332
imp 1333 89
imp 1331 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1297 1339
all 1340
all 1341
imp 858 254
all 1343
all 1344
= 648 1306
imp 1346 89
all 1347
imp 1348 89
+ 1311 127
= 17 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1349 1355
imp 1356 89
imp 1357 89
imp 1304 1358
imp 1359 89
imp 1360 89
imp 271 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1331 104
imp 1369 1370
all 1371
all 1372
all 1373
imp 1013 1015
imp 979 1375
imp 943 1376
imp 906 1377
imp 1134 1378
all 1379
all 1380
all 1381
all 1382
all 1383
all 1384
all 1385
= 751 17
imp 1387 89
all 1388
imp 1389 89
imp 1390 191
imp 1015 89
imp 1013 1392
imp 1393 89
imp 1394 89
imp 979 1395
imp 1396 89
imp 1397 89
imp 943 1398
imp 1399 89
imp 1400 89
imp 906 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 461 1415
imp 1416 89
imp 1391 1417
imp 1418 89
imp 1419 191
imp 1390 1420
all 1421
all 1422
all 1423
= 648 112
imp 1425 89
all 1426
imp 1427 89
= 5 0
imp 1428 1429
= 113 127
imp 1431 89
all 1432
imp 1433 89
+ 598 112
= 1435 605
= 169 1076
imp 1437 89
all 1438
imp 1439 89
imp 1440 310
all 1441
all 1442
s 944
* 1444 5
s 1445
= 915 1446
imp 1447 89
all 1448
imp 1449 89
* 1 1446
+ 1451 450
= 17 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1450 1457
imp 1458 89
imp 1459 89
imp 1443 1460
imp 1461 89
imp 1462 89
imp 271 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
= 648 918
imp 1472 89
all 1473
imp 1474 89
+ 923 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 89
imp 914 1484
imp 1485 89
imp 1486 89
imp 271 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
* 59 450
= 1496 17
imp 1497 89
imp 1013 1498
imp 1499 89
imp 1500 89
imp 1495 1501
imp 1502 89
imp 1503 89
imp 1471 1504
imp 1505 89
imp 1506 89
imp 1436 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1434 1521
imp 1522 89
imp 1430 1523
imp 1524 89
imp 1428 191
imp 1495 1395
imp 1527 89
imp 1528 89
imp 1471 1529
imp 1530 89
imp 1531 89
imp 1436 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1434 1546
imp 1547 89
imp 1526 1548
imp 1549 89
imp 1550 104
imp 1525 1551
all 1552
all 1553
all 1554
all 1555
* 5 598
s 1557
+ 1558 1
= 1559 296
imp 1560 89
all 1561
imp 1562 89
+ 301 1557
= 127 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1563 1569
imp 1570 89
imp 290 1571
imp 275 1572
all 1573
all 1574
imp 1575 1260
imp 1576 89
imp 1577 89
imp 271 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 241
all 1587
all 1588
+ 17 148
+ 17 343
= 1590 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
all 1598
all 1599
* 5 450
s 1601
+ 1602 1
= 1603 296
imp 1604 89
all 1605
imp 1606 89
+ 301 1601
= 127 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1607 1613
imp 1614 89
imp 290 1615
imp 275 1616
all 1617
all 1618
imp 1619 314
imp 1620 89
imp 1621 89
imp 271 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
all 1630
* 5 605
s 1632
+ 1633 1
= 1634 296
imp 1635 89
all 1636
imp 1637 89
+ 301 1632
= 127 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 290 1646
imp 769 1647
all 1648
all 1649
imp 1650 847
imp 1651 89
imp 1652 89
imp 271 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 863 1647
all 1662
all 1663
* 112 450
s 1665
+ 1666 1
= 1667 872
imp 1668 89
all 1669
imp 1670 89
+ 877 1665
= 17 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
imp 1679 89
imp 1664 1680
imp 1681 89
imp 1682 89
imp 271 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1661 1691
all 1692
all 1693
all 1694
imp 1661 89
all 1696
imp 1697 89
all 1698
all 1699
= 0 0
imp 186 1701
+ 127 112
= 1703 450
= 915 954
imp 1705 89
all 1706
imp 1707 89
+ 959 450
= 17 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1708 1714
imp 1715 89
imp 1716 89
imp 951 1717
imp 1718 89
imp 1719 89
imp 271 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
= 648 1163
imp 1729 89
all 1730
imp 1731 89
+ 1168 127
= 17 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1732 1738
imp 1739 89
imp 1740 89
imp 1161 1741
imp 1742 89
imp 1743 89
imp 271 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
* 59 0
= 1753 17
imp 1754 89
imp 1013 1755
imp 1756 89
imp 1757 89
imp 1752 1758
imp 1759 89
imp 1760 89
imp 1728 1761
imp 1762 89
imp 1763 89
imp 1704 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 204 1778
imp 1779 89
imp 1702 1780
imp 1781 89
imp 186 1782
all 1783
all 1784
+ 384 17
= 1786 127
= 915 127
imp 1788 89
all 1789
imp 1790 89
imp 1791 1429
= 128 450
imp 1793 89
all 1794
imp 1795 89
+ 605 112
= 1797 776
= 169 1039
imp 1799 89
all 1800
imp 1801 89
imp 1802 310
all 1803
all 1804
s 907
* 1806 5
s 1807
= 915 1808
imp 1809 89
all 1810
imp 1811 89
* 1 1808
+ 1813 450
= 17 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1812 1819
imp 1820 89
imp 1821 89
imp 1805 1822
imp 1823 89
imp 1824 89
imp 271 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
= 648 1446
imp 1834 89
all 1835
imp 1836 89
+ 1451 127
= 17 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1837 1843
imp 1844 89
imp 1845 89
imp 1443 1846
imp 1847 89
imp 1848 89
imp 271 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 1501
imp 1858 89
imp 1859 89
imp 1833 1860
imp 1861 89
imp 1862 89
imp 1798 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1796 1877
imp 1878 89
imp 1792 1879
imp 1880 89
= 915 647
imp 1882 89
all 1883
imp 1884 89
imp 1885 191
= 648 450
imp 1887 89
all 1888
imp 1889 89
+ 1016 112
= 1891 776
= 169 1077
imp 1893 89
all 1894
imp 1895 89
imp 1896 310
all 1897
all 1898
s 1444
* 1900 5
s 1901
= 648 1902
imp 1903 89
all 1904
imp 1905 89
* 1 1902
+ 1907 127
= 17 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1906 1913
imp 1914 89
imp 1915 89
imp 1899 1916
imp 1917 89
imp 1918 89
imp 271 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 1395
imp 1928 89
imp 1929 89
imp 1833 1930
imp 1931 89
imp 1932 89
imp 1892 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1890 1947
imp 1948 89
imp 1886 1949
imp 1950 89
s 649
+ 1952 1
= 1953 647
imp 1954 89
all 1955
imp 1956 89
imp 1957 216
= 1891 952
= 169 1040
imp 1960 89
all 1961
imp 1962 89
imp 1963 310
all 1964
all 1965
s 1806
* 1967 5
s 1968
= 915 1969
imp 1970 89
all 1971
imp 1972 89
* 1 1969
+ 1974 450
= 17 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1973 1980
imp 1981 89
imp 1982 89
imp 1966 1983
imp 1984 89
imp 1985 89
imp 271 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
+ 450 127
* 59 1995
= 1996 17
imp 1997 89
imp 1013 1998
imp 1999 89
imp 2000 89
imp 1927 2001
imp 2002 89
imp 2003 89
imp 1994 2004
imp 2005 89
imp 2006 89
imp 1959 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 653 2021
imp 2022 89
imp 1958 2023
imp 2024 89
imp 1951 2025
imp 1881 2026
imp 1787 2027
all 2028
all 2029
all 2030
all 2031
all 2032
imp 180 1151
= 1703 127
imp 1752 1218
imp 2036 89
imp 2037 89
imp 1188 2038
imp 2039 89
imp 2040 89
imp 2035 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 92 2055
imp 2056 89
imp 2034 2057
imp 2058 89
all 2059
= 648 384
imp 2061 89
all 2062
imp 2063 89
imp 2064 191
= 751 127
imp 2066 89
all 2067
imp 2068 89
+ 859 112
= 2070 605
= 169 1806
imp 2072 89
all 2073
imp 2074 89
imp 2075 310
all 2076
all 2077
s 916
* 2079 5
s 2080
= 648 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 127
= 17 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
imp 2094 89
imp 2078 2095
imp 2096 89
imp 2097 89
imp 271 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 1395
imp 2107 89
imp 2108 89
imp 1471 2109
imp 2110 89
imp 2111 89
imp 2071 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2069 2126
imp 2127 89
imp 2065 2128
imp 2129 89
+ 870 1
= 2131 384
imp 2132 89
all 2133
imp 2134 89
imp 2135 216
= 751 647
imp 2137 89
all 2138
imp 2139 89
= 2070 1016
= 915 1902
imp 2142 89
all 2143
imp 2144 89
+ 1907 450
= 17 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2145 2151
imp 2152 89
imp 2153 89
imp 1899 2154
imp 2155 89
imp 2156 89
imp 271 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2106 2001
imp 2166 89
imp 2167 89
imp 2165 2168
imp 2169 89
imp 2170 89
imp 2141 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2140 2185
imp 2186 89
imp 2136 2187
imp 2188 89
imp 2130 2189
imp 1525 2190
all 2191
all 2192
all 2193
all 2194
imp 1419 89
all 2196
imp 2197 89
all 2198
all 2199
* 450 5
+ 127 2201
* 450 1
+ 112 2203
= 2202 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
+ 112 2201
+ 17 2203
= 2212 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
= 2202 2213
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2220 2227
imp 2211 2228
all 2229
all 2230
all 2231
all 2232
imp 1664 1286
imp 2234 89
imp 2235 89
imp 271 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
* 5 776
s 2245
+ 2246 1
= 2247 296
imp 2248 89
all 2249
imp 2250 89
+ 301 2245
= 127 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2251 2257
imp 2258 89
imp 290 2259
imp 1301 2260
all 2261
all 2262
imp 2263 1320
imp 2264 89
imp 2265 89
imp 271 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
* 1 112
= 5 2275
imp 2276 89
imp 2274 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2244 2282
all 2283
all 2284
all 2285
imp 2263 1358
imp 2287 89
imp 2288 89
imp 271 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2274 104
imp 2297 2298
all 2299
all 2300
all 2301
all 2302
= 169 1016
imp 2304 89
all 2305
imp 2306 89
imp 2307 2260
all 2308
all 2309
* 1952 5
s 2311
= 751 2312
imp 2313 89
all 2314
imp 2315 89
* 1 2312
+ 2317 112
= 17 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2316 2323
imp 2324 89
imp 2325 89
imp 2310 2326
imp 2327 89
imp 2328 89
imp 271 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
* 5 112
= 1 2338
imp 2337 2339
imp 2297 2340
all 2341
all 2342
all 2343
all 2344
= 232 450
imp 2346 89
all 2347
imp 2348 89
= 59 598
imp 2350 89
all 2351
imp 2352 89
= 1 450
imp 242 2354
imp 2353 2355
all 2356
imp 2357 89
imp 2349 2358
imp 2359 89
* 450 127
s 2361
+ 2362 1
* 450 112
= 2363 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 1429
+ 2364 1
= 2370 2361
imp 2371 89
all 2372
imp 2373 89
* 776 598
+ 2375 112
* 776 605
= 2376 2377
* 1039 1076
= 169 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 310
all 2384
all 2385
* 907 944
s 2387
* 2388 5
s 2389
= 915 2390
imp 2391 89
all 2392
imp 2393 89
* 1 2390
+ 2395 450
= 17 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2394 2401
imp 2402 89
imp 2403 89
imp 2386 2404
imp 2405 89
imp 2406 89
imp 271 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
* 1039 907
= 169 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 310
all 2421
all 2422
* 907 809
s 2424
* 2425 5
s 2426
= 648 2427
imp 2428 89
all 2429
imp 2430 89
* 1 2427
+ 2432 127
= 17 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2431 2438
imp 2439 89
imp 2440 89
imp 2423 2441
imp 2442 89
imp 2443 89
imp 271 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 1501
imp 2453 89
imp 2454 89
imp 2415 2455
imp 2456 89
imp 2457 89
imp 2378 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2374 2472
imp 2473 89
imp 2369 2474
imp 2475 89
* 598 5
+ 112 2477
* 598 1
+ 17 2479
= 2478 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 1550 2487
imp 2476 2488
imp 2360 2489
all 2490
all 2491
all 2492
all 2493
all 2494
= 232 112
imp 2496 89
all 2497
imp 2498 89
= 1 112
imp 242 2500
imp 583 2501
all 2502
imp 2503 89
imp 2499 2504
imp 2505 89
* 5 907
s 2507
+ 2508 1
= 2509 296
imp 2510 89
all 2511
imp 2512 89
+ 301 2507
= 127 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2513 2519
imp 2520 89
imp 290 2521
imp 983 2522
all 2523
all 2524
= 915 988
imp 2526 89
all 2527
imp 2528 89
+ 993 450
= 17 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2529 2535
imp 2536 89
imp 2537 89
imp 2525 2538
imp 2539 89
imp 2540 89
imp 271 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
* 112 598
s 2550
+ 2551 1
= 2552 1665
imp 2553 89
all 2554
imp 2555 89
imp 2556 1429
+ 1665 1
= 2558 2550
imp 2559 89
all 2560
imp 2561 89
* 598 776
+ 2563 112
* 598 809
= 2564 2565
* 907 1068
= 169 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 310
all 2572
all 2573
* 809 1076
s 2575
* 2576 5
s 2577
= 915 2578
imp 2579 89
all 2580
imp 2581 89
* 1 2578
+ 2583 450
= 17 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2582 2589
imp 2590 89
imp 2591 89
imp 2574 2592
imp 2593 89
imp 2594 89
imp 271 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
* 907 1039
= 169 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 310
all 2609
all 2610
* 809 907
s 2612
* 2613 5
s 2614
= 648 2615
imp 2616 89
all 2617
imp 2618 89
* 1 2615
+ 2620 127
= 17 2621
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2619 2626
imp 2627 89
imp 2628 89
imp 2611 2629
imp 2630 89
imp 2631 89
imp 271 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 1501
imp 2641 89
imp 2642 89
imp 2603 2643
imp 2644 89
imp 2645 89
imp 2566 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2562 2660
imp 2661 89
imp 2557 2662
imp 2663 89
+ 859 1
= 2665 450
imp 2666 89
all 2667
imp 2668 89
imp 2669 191
+ 450 1
= 2671 598
imp 2672 89
all 2673
imp 2674 89
+ 776 112
= 2676 809
= 915 1079
imp 2678 89
all 2679
imp 2680 89
+ 1084 450
= 17 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2681 2687
imp 2688 89
imp 2689 89
imp 1075 2690
imp 2691 89
imp 2692 89
imp 271 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
= 648 1808
imp 2702 89
all 2703
imp 2704 89
+ 1813 127
= 17 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2705 2711
imp 2712 89
imp 2713 89
imp 1805 2714
imp 2715 89
imp 2716 89
imp 271 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 1395
imp 2726 89
imp 2727 89
imp 2701 2728
imp 2729 89
imp 2730 89
imp 2677 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2675 2745
imp 2746 89
imp 2670 2747
imp 2748 89
* 776 5
+ 112 2750
* 776 1
+ 17 2752
= 2751 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2749 2760
imp 2664 2761
imp 2549 2762
all 2763
all 2764
all 2765
all 2766
imp 2506 2767
all 2768
all 2769
all 2770
hyp
mp 2495 2772 2772
= 169 952
imp 2774 89
all 2775
imp 2776 89
imp 2777 2522
all 2778
all 2779
s 859
* 2781 5
s 2782
= 915 2783
imp 2784 89
all 2785
imp 2786 89
* 1 2783
+ 2788 450
= 17 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2787 2794
imp 2795 89
imp 2796 89
imp 2780 2797
imp 2798 89
imp 2799 89
imp 271 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 2762
all 2809
all 2810
all 2811
imp 2766 2812
all 2813
* 5 944
s 2815
+ 2816 1
= 2817 296
imp 2818 89
all 2819
imp 2820 89
+ 301 2815
= 127 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2821 2827
imp 2828 89
imp 290 2829
imp 275 2830
all 2831
all 2832
= 915 258
imp 2834 89
all 2835
imp 2836 89
+ 263 450
= 17 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
imp 2845 89
imp 2833 2846
imp 2847 89
imp 2848 89
imp 271 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
* 112 127
= 1667 2858
imp 2859 89
all 2860
imp 2861 89
imp 2862 1429
+ 2858 1
= 2864 1665
imp 2865 89
all 2866
imp 2867 89
* 598 605
+ 2869 112
= 2870 2563
= 915 2615
imp 2872 89
all 2873
imp 2874 89
+ 2620 450
= 17 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2875 2881
imp 2882 89
imp 2883 89
imp 2611 2884
imp 2885 89
imp 2886 89
imp 271 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
* 907 1076
= 169 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 310
all 2901
all 2902
* 809 944
s 2904
* 2905 5
s 2906
= 648 2907
imp 2908 89
all 2909
imp 2910 89
* 1 2907
+ 2912 127
= 17 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
imp 2920 89
imp 2903 2921
imp 2922 89
imp 2923 89
imp 271 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 1501
imp 2933 89
imp 2934 89
imp 2895 2935
imp 2936 89
imp 2937 89
imp 2871 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2868 2952
imp 2953 89
imp 2863 2954
imp 2955 89
imp 1791 191
imp 1857 1395
imp 2958 89
imp 2959 89
imp 1833 2960
imp 2961 89
imp 2962 89
imp 1798 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 1796 2977
imp 2978 89
imp 2957 2979
imp 2980 89
* 605 5
+ 112 2982
* 605 1
+ 17 2984
= 2983 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2981 2992
imp 2956 2993
imp 2857 2994
all 2995
all 2996
all 2997
ind 2766
+ 127 2750
= 3000 2753
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
= 17 0
imp 2669 3008
* 59 598
= 3010 17
imp 3011 89
imp 1013 3012
imp 3013 89
imp 3014 89
imp 2725 3015
imp 3016 89
imp 3017 89
imp 2701 3018
imp 3019 89
imp 3020 89
imp 2677 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 2675 3035
imp 3036 89
imp 3009 3037
imp 3038 89
= 17 1
imp 2749 3040
imp 3039 3041
imp 1021 1429
imp 1104 1501
imp 3044 89
imp 3045 89
imp 1067 3046
imp 3047 89
imp 3048 89
imp 1030 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 1028 3063
imp 3064 89
imp 3043 3065
imp 3066 89
imp 1021 191
imp 1104 1395
imp 3069 89
imp 3070 89
imp 1067 3071
imp 3072 89
imp 3073 89
imp 1030 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 1028 3088
imp 3089 89
imp 3068 3090
imp 3091 89
imp 3092 104
imp 3067 3093
all 3094
+ 952 1
= 3096 112
imp 3097 89
all 3098
imp 3099 89
imp 3100 1429
= 113 776
imp 3102 89
all 3103
imp 3104 89
= 1435 907
v n16
= 169 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 310
all 3112
all 3113
s 1068
* 3115 5
s 3116
= 915 3117
imp 3118 89
all 3119
imp 3120 89
* 1 3117
+ 3122 450
= 17 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3121 3128
imp 3129 89
imp 3130 89
imp 3114 3131
imp 3132 89
imp 3133 89
imp 271 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 1504
imp 3143 89
imp 3144 89
imp 3106 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3105 3159
imp 3160 89
imp 3101 3161
imp 3162 89
imp 3100 191
imp 3142 1529
imp 3165 89
imp 3166 89
imp 3106 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3105 3181
imp 3182 89
imp 3164 3183
imp 3184 89
imp 3185 104
imp 3163 3186
all 3187
all 3188
spec 1555 127 2772
spec 3189 112 3190
spec 3095 5 3191
spec 3042 1 3192
= 2665 5
imp 3194 89
all 3195
imp 3196 89
imp 3197 3008
= 8 598
imp 3199 89
all 3200
imp 3201 89
= 1703 809
imp 1752 3015
imp 3204 89
imp 3205 89
imp 2701 3206
imp 3207 89
imp 3208 89
imp 3203 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3202 3223
imp 3224 89
imp 3198 3225
imp 3226 89
* 17 112
= 2858 1
* 51 112
spec 56 112 2772
* 1 127
= 2858 3232
imp 275 2522
all 3234
all 3235
imp 3236 1260
imp 3237 89
imp 3238 89
imp 271 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 241
spec 1588 450 2772
spec 3248 17 3249
mp 2857 3250 2772
refl 3228
law 3252
subst 3233 17 51 3251 3253
subst 3229 3230 112 3231 3254
* 127 450
= 7 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 3008
+ 3256 1
= 3262 5
imp 3263 89
all 3264
imp 3265 89
* 605 776
+ 3267 112
= 3268 127
* 1076 1039
= 169 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 310
all 3275
all 3276
* 944 907
s 3278
* 3279 5
s 3280
= 648 3281
imp 3282 89
all 3283
imp 3284 89
* 1 3281
+ 3286 127
= 17 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 3285 3292
imp 3293 89
imp 3294 89
imp 3277 3295
imp 3296 89
imp 3297 89
imp 271 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 3015
imp 3307 89
imp 3308 89
imp 1188 3309
imp 3310 89
imp 3311 89
imp 3269 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3266 3326
imp 3327 89
imp 3261 3328
imp 3329 89
* 17 127
= 1665 1
* 51 127
spec 56 127 2772
* 1 450
= 1665 3335
refl 3331
law 3337
subst 3336 17 51 3251 3338
subst 3332 3333 127 3334 3339
subst 3330 3331 127 3340 2772
subst 3227 3228 112 3255 3341
mp 1881 3193 3342
mp 2981 3343 2772
+ 17 2750
= 3345 2753
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
spec 1599 450 2772
spec 3352 5 3353
subst 3007 5 1 3344 3354
intro 3355
intro 3356
intro 3357
gen 3358
gen 3359
gen 3360
mp 2998 2999 3361
* 5 1076
s 3363
+ 3364 1
= 3365 296
imp 3366 89
all 3367
imp 3368 89
+ 301 3363
= 127 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3369 3375
imp 3376 89
imp 290 3377
imp 1158 3378
all 3379
all 3380
= 751 1163
imp 3382 89
all 3383
imp 3384 89
+ 1168 112
= 17 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3385 3391
imp 3392 89
imp 3393 89
imp 3381 3394
imp 3395 89
imp 3396 89
imp 271 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
* 5 1039
s 3408
+ 3409 1
= 3410 296
imp 3411 89
all 3412
imp 3413 89
+ 301 3408
= 127 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3414 3420
imp 3421 89
imp 290 3422
imp 769 3423
all 3424
all 3425
imp 3426 847
imp 3427 89
imp 3428 89
imp 271 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
spec 1699 598 2772
spec 3440 112 3441
* 809 5
+ 127 3443
* 809 1
+ 112 3445
= 3444 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
* 17 776
s 3454
+ 3455 1
* 17 605
= 3456 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 191
+ 3457 1
= 3463 3454
imp 3464 89
all 3465
imp 3466 89
* 450 944
+ 3468 112
* 450 907
= 3469 3470
* 944 3107
= 169 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 310
all 3477
all 3478
* 776 1068
s 3480
* 3481 5
s 3482
= 915 3483
imp 3484 89
all 3485
imp 3486 89
* 1 3483
+ 3488 450
= 17 3489
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 3487 3494
imp 3495 89
imp 3496 89
imp 3479 3497
imp 3498 89
imp 3499 89
imp 271 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
* 944 1031
= 169 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 310
all 3514
all 3515
* 776 1039
s 3517
* 3518 5
s 3519
= 648 3520
imp 3521 89
all 3522
imp 3523 89
* 1 3520
+ 3525 127
= 17 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3524 3531
imp 3532 89
imp 3533 89
imp 3516 3534
imp 3535 89
imp 3536 89
imp 271 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 1395
imp 3546 89
imp 3547 89
imp 3508 3548
imp 3549 89
imp 3550 89
imp 3471 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3467 3565
imp 3566 89
imp 3462 3567
imp 3568 89
imp 3569 89
all 3570
* 112 809
s 3572
+ 3573 1
= 3574 17
imp 3575 89
all 3576
imp 3577 89
imp 3578 191
= 25 3572
imp 3580 89
all 3581
imp 3582 89
* 598 1076
= 905 3584
v n17
* 907 3586
= 169 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 310
all 3592
all 3593
* 809 1031
s 3595
* 3596 5
s 3597
= 915 3598
imp 3599 89
all 3600
imp 3601 89
* 1 3598
+ 3603 450
= 17 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3602 3609
imp 3610 89
imp 3611 89
imp 3594 3612
imp 3613 89
imp 3614 89
imp 271 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 1398
imp 3624 89
imp 3625 89
imp 3585 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3583 3640
imp 3641 89
imp 3579 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
* 1 598
spec 2199 3648 2772
spec 3647 3335 3649
* 944 5
+ 450 3651
* 944 1
+ 127 3653
= 3652 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
+ 17 3651
= 3662 3654
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
+ 17 3653
= 3652 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
* 907 5
+ 598 3678
* 907 1
+ 112 3680
= 3679 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
+ 112 3678
+ 17 3680
= 3689 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
= 3679 3690
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3697 3704
imp 3688 3705
* 1076 5
+ 605 3707
* 1076 1
+ 112 3709
= 3708 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
+ 112 3707
+ 17 3709
= 3718 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
= 3708 3719
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3726 3733
imp 3717 3734
all 3735
* 1039 5
+ 127 3737
* 1039 1
+ 112 3739
= 3738 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
+ 112 3737
+ 17 3739
= 3748 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
= 3738 3749
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3756 3763
imp 3747 3764
all 3765
all 3766
spec 2232 776 2772
spec 3767 112 3768
spec 3736 1 3769
spec 3706 17 3770
* 809 3454
s 3772
+ 3773 1
* 809 3457
= 3774 3775
imp 3776 89
all 3777
imp 3778 89
= 112 0
imp 3779 3780
+ 3775 1
= 3782 3772
imp 3783 89
all 3784
imp 3785 89
* 1076 3468
+ 3787 112
* 1076 3470
= 3788 3789
* 3586 3472
= 169 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 310
all 3796
all 3797
* 1031 3480
s 3799
* 3800 5
s 3801
= 915 3802
imp 3803 89
all 3804
imp 3805 89
* 1 3802
+ 3807 450
= 17 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
imp 3815 89
imp 3798 3816
imp 3817 89
imp 3818 89
imp 271 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
* 3586 3509
= 169 3828
imp 3829 89
all 3830
imp 3831 89
imp 3832 310
all 3833
all 3834
* 1031 3517
s 3836
* 3837 5
s 3838
= 648 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 127
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
imp 3852 89
imp 3835 3853
imp 3854 89
imp 3855 89
imp 271 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
* 59 605
= 3865 17
imp 3866 89
imp 1013 3867
imp 3868 89
imp 3869 89
imp 3864 3870
imp 3871 89
imp 3872 89
imp 3827 3873
imp 3874 89
imp 3875 89
imp 3790 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3786 3890
imp 3891 89
imp 3781 3892
imp 3893 89
= 232 809
imp 3895 89
all 3896
imp 3897 89
= 59 944
imp 3899 89
all 3900
imp 3901 89
= 1 809
imp 242 3903
imp 3902 3904
all 3905
imp 3906 89
imp 3898 3907
imp 3908 89
= 232 944
imp 3910 89
all 3911
imp 3912 89
= 59 907
imp 3914 89
all 3915
imp 3916 89
= 1 944
imp 242 3918
imp 3917 3919
all 3920
imp 3921 89
imp 3913 3922
imp 3923 89
* 944 3572
s 3925
+ 3926 1
* 112 776
* 944 3928
= 3927 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 1022
+ 3929 1
= 3935 3925
imp 3936 89
all 3937
imp 3938 89
* 598 907
* 1039 3940
+ 3941 112
* 1039 3584
= 3942 3943
v n18
* 3945 3587
= 169 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 310
all 3951
all 3952
* 3107 3595
s 3954
* 3955 5
s 3956
= 915 3957
imp 3958 89
all 3959
imp 3960 89
* 1 3957
+ 3962 450
= 17 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3961 3968
imp 3969 89
imp 3970 89
imp 3953 3971
imp 3972 89
imp 3973 89
imp 271 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
* 907 3107
* 3945 3983
= 169 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 310
all 3989
all 3990
* 809 1068
* 3107 3992
s 3993
* 3994 5
s 3995
= 648 3996
imp 3997 89
all 3998
imp 3999 89
* 1 3996
+ 4001 127
= 17 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4000 4007
imp 4008 89
imp 4009 89
imp 3991 4010
imp 4011 89
imp 4012 89
imp 271 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 1110
imp 4022 89
imp 4023 89
imp 3982 4024
imp 4025 89
imp 4026 89
imp 3944 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 3939 4041
imp 4042 89
imp 3934 4043
imp 4044 89
= 3574 3928
imp 4046 89
all 4047
imp 4048 89
imp 4049 191
+ 3928 1
= 4051 3572
imp 4052 89
all 4053
imp 4054 89
+ 3940 112
= 4056 3584
= 169 3983
imp 4058 89
all 4059
imp 4060 89
imp 4061 310
all 4062
all 4063
s 3992
* 4065 5
s 4066
= 648 4067
imp 4068 89
all 4069
imp 4070 89
* 1 4067
+ 4072 127
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4071 4078
imp 4079 89
imp 4080 89
imp 4064 4081
imp 4082 89
imp 4083 89
imp 271 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 1395
imp 4093 89
imp 4094 89
imp 3623 4095
imp 4096 89
imp 4097 89
imp 4057 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4055 4112
imp 4113 89
imp 4050 4114
imp 4115 89
imp 4116 3704
imp 4045 4117
imp 3924 4118
= 232 907
imp 4120 89
all 4121
imp 4122 89
= 59 1076
imp 4124 89
all 4125
imp 4126 89
= 1 907
imp 242 4128
imp 4127 4129
all 4130
imp 4131 89
imp 4123 4132
imp 4133 89
* 127 944
* 907 4135
s 4136
+ 4137 1
* 127 809
* 907 4139
= 4138 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 1429
+ 4140 1
= 4146 4136
imp 4147 89
all 4148
imp 4149 89
* 605 1076
* 1068 4151
+ 4152 112
* 605 1039
* 1068 4154
= 4153 4155
v n19
* 1076 3945
* 4157 4158
= 169 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 310
all 4164
all 4165
s 3791
* 4167 5
s 4168
= 915 4169
imp 4170 89
all 4171
imp 4172 89
* 1 4169
+ 4174 450
= 17 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4173 4180
imp 4181 89
imp 4182 89
imp 4166 4183
imp 4184 89
imp 4185 89
imp 271 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
* 1076 3586
* 4157 4195
= 169 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 310
all 4201
all 4202
s 3828
* 4204 5
s 4205
= 648 4206
imp 4207 89
all 4208
imp 4209 89
* 1 4206
+ 4211 127
= 17 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4210 4217
imp 4218 89
imp 4219 89
imp 4203 4220
imp 4221 89
imp 4222 89
imp 271 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 1501
imp 4232 89
imp 4233 89
imp 4194 4234
imp 4235 89
imp 4236 89
imp 4156 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4150 4251
imp 4252 89
imp 4145 4253
imp 4254 89
s 4135
+ 4256 1
= 4257 4139
imp 4258 89
all 4259
imp 4260 89
imp 4261 191
+ 4139 1
= 4263 4135
imp 4264 89
all 4265
imp 4266 89
+ 4151 112
= 4268 4154
= 169 4158
imp 4270 89
all 4271
imp 4272 89
imp 4273 310
all 4274
all 4275
s 3472
* 4277 5
s 4278
= 915 4279
imp 4280 89
all 4281
imp 4282 89
* 1 4279
+ 4284 450
= 17 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4283 4290
imp 4291 89
imp 4292 89
imp 4276 4293
imp 4294 89
imp 4295 89
imp 271 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
= 169 4195
imp 4305 89
all 4306
imp 4307 89
imp 4308 310
all 4309
all 4310
s 3509
* 4312 5
s 4313
= 648 4314
imp 4315 89
all 4316
imp 4317 89
* 1 4314
+ 4319 127
= 17 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4318 4325
imp 4326 89
imp 4327 89
imp 4311 4328
imp 4329 89
imp 4330 89
imp 271 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 1395
imp 4340 89
imp 4341 89
imp 4304 4342
imp 4343 89
imp 4344 89
imp 4269 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4267 4359
imp 4360 89
imp 4262 4361
imp 4362 89
imp 4363 3726
imp 4255 4364
imp 4134 4365
all 4366
= 232 1076
imp 4368 89
all 4369
imp 4370 89
= 59 1039
imp 4372 89
all 4373
imp 4374 89
= 1 1076
imp 242 4376
imp 4375 4377
all 4378
imp 4379 89
imp 4371 4380
imp 4381 89
s 3789
+ 4383 1
* 1076 112
= 4384 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 1429
+ 4385 1
= 4391 3789
imp 4392 89
all 4393
imp 4394 89
* 1031 598
+ 4396 112
= 4397 3799
v n20
* 1039 4157
* 4399 4400
= 169 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 310
all 4406
all 4407
s 3946
* 4409 5
s 4410
= 915 4411
imp 4412 89
all 4413
imp 4414 89
* 1 4411
+ 4416 450
= 17 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4415 4422
imp 4423 89
imp 4424 89
imp 4408 4425
imp 4426 89
imp 4427 89
imp 271 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
* 4399 907
= 169 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 310
all 4442
all 4443
* 3945 809
s 4445
* 4446 5
s 4447
= 648 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 127
= 17 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
imp 4461 89
imp 4444 4462
imp 4463 89
imp 4464 89
imp 271 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 1501
imp 4474 89
imp 4475 89
imp 4436 4476
imp 4477 89
imp 4478 89
imp 4398 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4395 4493
imp 4494 89
imp 4390 4495
imp 4496 89
s 3470
+ 4498 1
= 4499 112
imp 4500 89
all 4501
imp 4502 89
imp 4503 191
= 113 3470
imp 4505 89
all 4506
imp 4507 89
= 1435 3480
= 169 4400
imp 4510 89
all 4511
imp 4512 89
imp 4513 310
all 4514
all 4515
s 3587
* 4517 5
s 4518
= 915 4519
imp 4520 89
all 4521
imp 4522 89
* 1 4519
+ 4524 450
= 17 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4523 4530
imp 4531 89
imp 4532 89
imp 4516 4533
imp 4534 89
imp 4535 89
imp 271 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 1529
imp 4545 89
imp 4546 89
imp 4509 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4508 4561
imp 4562 89
imp 4504 4563
imp 4564 89
imp 4565 3756
imp 4497 4566
imp 4382 4567
all 4568
all 4569
= 232 1039
imp 4571 89
all 4572
imp 4573 89
= 59 1068
imp 4575 89
all 4576
imp 4577 89
= 1 1039
imp 242 4579
imp 4578 4580
all 4581
imp 4582 89
imp 4574 4583
imp 4584 89
* 1039 127
s 4586
+ 4587 1
* 1039 112
= 4588 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 1429
+ 4589 1
= 4595 4586
imp 4596 89
all 4597
imp 4598 89
* 3107 598
+ 4600 112
* 3107 605
= 4601 4602
v n21
* 4604 1076
= 169 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 310
all 4610
all 4611
* 4157 944
s 4613
* 4614 5
s 4615
= 915 4616
imp 4617 89
all 4618
imp 4619 89
* 1 4616
+ 4621 450
= 17 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4620 4627
imp 4628 89
imp 4629 89
imp 4612 4630
imp 4631 89
imp 4632 89
imp 271 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
* 4604 907
= 169 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 310
all 4647
all 4648
* 4157 809
s 4650
* 4651 5
s 4652
= 648 4653
imp 4654 89
all 4655
imp 4656 89
* 1 4653
+ 4658 127
= 17 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4657 4664
imp 4665 89
imp 4666 89
imp 4649 4667
imp 4668 89
imp 4669 89
imp 271 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 1501
imp 4679 89
imp 4680 89
imp 4641 4681
imp 4682 89
imp 4683 89
imp 4603 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4599 4698
imp 4699 89
imp 4594 4700
imp 4701 89
* 1068 5
+ 112 4703
* 1068 1
+ 17 4705
= 4704 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 1550 4713
imp 4702 4714
imp 4585 4715
all 4716
all 4717
all 4718
spec 2494 776 2772
spec 4719 1632 4720
spec 4570 1557 4721
spec 4367 112 4722
spec 4119 1 4723
mp 3909 4724 2772
= 3927 5
imp 4726 89
all 4727
imp 4728 89
imp 4729 1022
= 8 3925
imp 4731 89
all 4732
imp 4733 89
= 1703 3943
imp 1752 1110
imp 4736 89
imp 4737 89
imp 3982 4738
imp 4739 89
imp 4740 89
imp 4735 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4734 4755
imp 4756 89
imp 4730 4757
imp 4758 89
* 127 598
* 776 1557
* 450 605
= 4762 1
* 2245 598
* 17 809
* 4765 605
= 4766 1
* 5 2563
= 1 3775
= 3775 1
* 5 2375
* 809 605
* 17 4772
= 4773 70
* 1 809
= 3445 4775
spec 66 776 2772
spec 4776 598 4777
refl 4771
law 4779
subst 4774 2375 2563 4778 4780
* 4765 1
* 17 3445
= 4782 4783
* 148 1
* 112 59
= 4785 4786
all 4787
spec 86 5 2772
spec 4788 776 4789
spec 4784 598 4790
* 2750 598
* 809 17
* 4793 605
* 1 605
= 4794 4795
spec 4776 5 4777
refl 4792
law 4798
subst 4796 2750 2245 4797 4799
= 1 4794
* 4793 1
* 809 70
= 4802 4803
* 3651 1
* 944 59
= 4805 4806
all 4807
spec 86 776 2772
spec 4808 5 4809
spec 4804 598 4810
subst 4801 4792 4761 4811 4799
subst 4770 4792 4764 4800 4812
subst 4770 4764 4771 4791 4813
subst 4770 4771 4768 4781 4814
refl 4761
law 4816
subst 4769 4761 4768 4815 4817
subst 4767 4771 4768 4781 4791
subst 4767 4768 4761 4818 4819
= 4762 4795
= 169 1444
imp 4822 89
all 4823
imp 4824 89
imp 4825 3423
all 4826
all 4827
s 952
* 4829 5
s 4830
= 1017 4831
imp 4832 89
all 4833
imp 4834 89
* 1 4831
+ 4836 605
= 17 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4835 4842
imp 4843 89
imp 4844 89
imp 4828 4845
imp 4846 89
imp 4847 89
imp 271 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 948 3423
all 4857
all 4858
imp 4859 968
imp 4860 89
imp 4861 89
imp 271 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
* 5 1068
s 4871
+ 4872 1
= 4873 296
imp 4874 89
all 4875
imp 4876 89
+ 301 4871
= 127 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4877 4883
imp 4884 89
imp 290 4885
imp 911 4886
all 4887
all 4888
imp 4889 932
imp 4890 89
imp 4891 89
imp 271 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 2075 4886
all 4901
all 4902
= 751 2081
imp 4904 89
all 4905
imp 4906 89
+ 2086 112
= 17 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4907 4913
imp 4914 89
imp 4915 89
imp 4903 4916
imp 4917 89
imp 4918 89
imp 271 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
= 1 4765
imp 4927 4928
imp 4900 4929
* 5 1031
s 4931
+ 4932 1
= 4933 296
imp 4934 89
all 4935
imp 4936 89
+ 301 4931
= 127 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4937 4943
imp 4944 89
imp 290 4945
imp 1440 4946
all 4947
all 4948
imp 4949 1846
imp 4950 89
imp 4951 89
imp 271 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 1896 4946
all 4961
all 4962
= 751 1902
imp 4964 89
all 4965
imp 4966 89
+ 1907 112
= 17 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4967 4973
imp 4974 89
imp 4975 89
imp 4963 4976
imp 4977 89
imp 4978 89
imp 271 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
= 1 2815
imp 4987 4988
imp 4960 4989
all 4990
* 5 3107
s 4992
+ 4993 1
= 4994 296
imp 4995 89
all 4996
imp 4997 89
+ 301 4992
= 127 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4998 5004
imp 5005 89
imp 290 5006
imp 1301 5007
all 5008
all 5009
imp 5010 1358
imp 5011 89
imp 5012 89
imp 271 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 2307 5007
all 5022
all 5023
imp 5024 2326
imp 5025 89
imp 5026 89
imp 271 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
= 1 2507
imp 5035 5036
imp 5021 5037
all 5038
all 5039
spec 2344 776 2772
spec 5040 450 5041
spec 4991 5 5042
spec 4930 127 5043
mp 4870 5044 2772
mp 4856 5045 2772
refl 4760
law 5047
subst 4821 127 2245 5046 5048
subst 4763 4764 4761 4820 5049
= 7 2563
imp 5051 89
all 5052
imp 5053 89
imp 5054 1022
+ 2563 1
= 5056 5
imp 5057 89
all 5058
imp 5059 89
+ 2612 112
= 5061 127
* 1068 3107
= 169 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 310
all 5068
all 5069
* 1076 1068
s 5071
* 5072 5
s 5073
= 648 5074
imp 5075 89
all 5076
imp 5077 89
* 1 5074
+ 5079 127
= 17 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 5078 5085
imp 5086 89
imp 5087 89
imp 5070 5088
imp 5089 89
imp 5090 89
imp 271 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 1110
imp 5100 89
imp 5101 89
imp 1188 5102
imp 5103 89
imp 5104 89
imp 5062 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5060 5119
imp 5120 89
imp 5055 5121
imp 5122 89
* 127 605
* 776 1632
* 450 776
= 5126 1
* 2245 605
* 4765 776
= 5129 1
* 5 3267
= 1 3772
= 3772 1
* 5 2377
* 809 776
* 17 5135
= 5136 70
spec 4776 605 4777
refl 5134
law 5139
subst 5137 2377 3267 5138 5140
spec 4784 605 4790
* 2750 605
* 4793 776
* 1 776
= 5144 5145
refl 5143
law 5147
subst 5146 2750 2245 4797 5148
= 1 5144
spec 4804 605 4810
subst 5150 5143 5125 5151 5148
subst 5133 5143 5128 5149 5152
subst 5133 5128 5134 5142 5153
subst 5133 5134 5131 5141 5154
refl 5125
law 5156
subst 5132 5125 5131 5155 5157
subst 5130 5134 5131 5141 5142
subst 5130 5131 5125 5158 5159
= 5126 5145
refl 5124
law 5162
subst 5161 127 2245 5046 5163
subst 5127 5128 5125 5160 5164
subst 5123 5124 5125 5165 2772
subst 4759 4760 4761 5050 5166
mp 3894 4725 5167
mp 3569 5168 2772
mp 3677 3771 5169
= 3096 605
imp 5171 89
all 5172
imp 5173 89
imp 5174 3008
+ 605 1
= 5176 776
imp 5177 89
all 5178
imp 5179 89
+ 944 112
= 5181 907
= 648 1042
imp 5183 89
all 5184
imp 5185 89
+ 1047 127
= 17 5187
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 5186 5192
imp 5193 89
imp 5194 89
imp 1038 5195
imp 5196 89
imp 5197 89
imp 271 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 3015
imp 5207 89
imp 5208 89
imp 3142 5209
imp 5210 89
imp 5211 89
imp 5182 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5180 5226
imp 5227 89
imp 5175 5228
imp 5229 89
imp 4049 1429
imp 4092 1501
imp 5232 89
imp 5233 89
imp 3623 5234
imp 5235 89
imp 5236 89
imp 4057 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 4055 5251
imp 5252 89
imp 5231 5253
imp 5254 89
+ 916 1
= 5256 776
imp 5257 89
all 5258
imp 5259 89
imp 5260 191
+ 776 1
= 5262 809
imp 5263 89
all 5264
imp 5265 89
+ 907 112
= 5267 1076
= 169 3586
imp 5269 89
all 5270
imp 5271 89
imp 5272 310
all 5273
all 5274
s 1031
* 5276 5
s 5277
= 915 5278
imp 5279 89
all 5280
imp 5281 89
* 1 5278
+ 5283 450
= 17 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
imp 5291 89
imp 5275 5292
imp 5293 89
imp 5294 89
imp 271 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
= 648 3117
imp 5304 89
all 5305
imp 5306 89
+ 3122 127
= 17 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5307 5313
imp 5314 89
imp 5315 89
imp 3114 5316
imp 5317 89
imp 5318 89
imp 271 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 1395
imp 5328 89
imp 5329 89
imp 5303 5330
imp 5331 89
imp 5332 89
imp 5268 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5266 5347
imp 5348 89
imp 5261 5349
imp 5350 89
imp 5351 3697
imp 5255 5352
imp 4900 5353
= 2665 1446
imp 5355 89
all 5356
imp 5357 89
+ 1451 598
= 17 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5358 5364
imp 5365 89
imp 5366 89
imp 4949 5367
imp 5368 89
imp 5369 89
imp 271 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 4261 1429
imp 4339 1501
imp 5380 89
imp 5381 89
imp 4304 5382
imp 5383 89
imp 5384 89
imp 4269 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 4267 5399
imp 5400 89
imp 5379 5401
imp 5402 89
+ 1444 1
= 5404 809
imp 5405 89
all 5406
imp 5407 89
imp 5408 191
+ 809 1
= 5410 944
imp 5411 89
all 5412
imp 5413 89
+ 1076 112
= 5415 1039
= 169 3945
imp 5417 89
all 5418
imp 5419 89
imp 5420 310
all 5421
all 5422
s 3107
* 5424 5
s 5425
= 915 5426
imp 5427 89
all 5428
imp 5429 89
* 1 5426
+ 5431 450
= 17 5432
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 5430 5437
imp 5438 89
imp 5439 89
imp 5423 5440
imp 5441 89
imp 5442 89
imp 271 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
= 648 5278
imp 5452 89
all 5453
imp 5454 89
+ 5283 127
= 17 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5455 5461
imp 5462 89
imp 5463 89
imp 5275 5464
imp 5465 89
imp 5466 89
imp 271 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 1395
imp 5476 89
imp 5477 89
imp 5451 5478
imp 5479 89
imp 5480 89
imp 5416 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5414 5495
imp 5496 89
imp 5409 5497
imp 5498 89
imp 5499 3726
imp 5403 5500
imp 5378 5501
all 5502
imp 1802 5007
all 5504
all 5505
imp 5506 1822
imp 5507 89
imp 5508 89
imp 271 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
* 112 907
s 5518
+ 5519 1
* 112 944
= 5520 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 1429
+ 5521 1
= 5527 5518
imp 5528 89
all 5529
imp 5530 89
* 598 1039
+ 5532 112
* 598 1068
= 5533 5534
* 907 4157
= 169 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 310
all 5541
all 5542
* 809 3586
s 5544
* 5545 5
s 5546
= 915 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 450
= 17 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
imp 5560 89
imp 5543 5561
imp 5562 89
imp 5563 89
imp 271 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
* 907 3945
= 169 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 310
all 5578
all 5579
* 809 3107
s 5581
* 5582 5
s 5583
= 648 5584
imp 5585 89
all 5586
imp 5587 89
* 1 5584
+ 5589 127
= 17 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5588 5595
imp 5596 89
imp 5597 89
imp 5580 5598
imp 5599 89
imp 5600 89
imp 271 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 1501
imp 5610 89
imp 5611 89
imp 5572 5612
imp 5613 89
imp 5614 89
imp 5535 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5531 5629
imp 5630 89
imp 5526 5631
imp 5632 89
+ 1806 1
= 5634 944
imp 5635 89
all 5636
imp 5637 89
imp 5638 191
+ 944 1
= 5640 907
imp 5641 89
all 5642
imp 5643 89
+ 1039 112
= 5645 1068
= 169 4157
imp 5647 89
all 5648
imp 5649 89
imp 5650 310
all 5651
all 5652
s 3586
* 5654 5
s 5655
= 915 5656
imp 5657 89
all 5658
imp 5659 89
* 1 5656
+ 5661 450
= 17 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5660 5667
imp 5668 89
imp 5669 89
imp 5653 5670
imp 5671 89
imp 5672 89
imp 271 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
= 648 5426
imp 5682 89
all 5683
imp 5684 89
+ 5431 127
= 17 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5685 5691
imp 5692 89
imp 5693 89
imp 5423 5694
imp 5695 89
imp 5696 89
imp 271 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 1395
imp 5706 89
imp 5707 89
imp 5681 5708
imp 5709 89
imp 5710 89
imp 5646 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5644 5725
imp 5726 89
imp 5639 5727
imp 5728 89
imp 5729 3756
imp 5633 5730
imp 5517 5731
all 5732
all 5733
spec 5734 5 2772
spec 5503 1 5735
spec 5354 17 5736
mp 4870 5737 2772
mp 3569 5738 2772
mp 5230 5739 2772
mp 3669 5170 5740
mp 3661 2772 5741
intro 5742
gen 5743
mp 3571 3650 5744
intro 5745
dne 5746
mp 3453 2772 5747
intro 5748
gen 5749
mp 3407 3442 5750
intro 5751
dne 5752
intro 5753
intro 5754
intro 5755
gen 5756
gen 5757
gen 5758
intro 5759
gen 5760
mp 2814 3362 5761
intro 5762
gen 5763
gen 5764
gen 5765
mp 2771 2773 5766
intro 5767
intro 5768
+ 127 2982
= 5770 2985
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
spec 56 1 2772
= 250 0
imp 5779 89
all 5780
imp 5781 89
imp 5782 1151
= 2 0
imp 5784 89
all 5785
imp 5786 89
= 1153 0
imp 313 2846
imp 5789 89
imp 5790 89
imp 271 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 1221
imp 5800 89
imp 5801 89
imp 5788 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5787 5816
imp 5817 89
imp 5783 5818
imp 5819 89
+ 2361 0
s 5821
+ 5822 1
+ 2364 0
= 5823 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 1429
+ 5824 1
= 5830 5821
imp 5831 89
all 5832
imp 5833 89
+ 2375 0
+ 5835 112
+ 2377 0
= 5836 5837
+ 2379 0
= 169 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 310
all 5844
all 5845
+ 2387 0
s 5847
* 5848 5
s 5849
= 915 5850
imp 5851 89
all 5852
imp 5853 89
* 1 5850
+ 5855 450
= 17 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5854 5861
imp 5862 89
imp 5863 89
imp 5846 5864
imp 5865 89
imp 5866 89
imp 271 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
+ 2416 0
= 169 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 310
all 5881
all 5882
+ 2424 0
s 5884
* 5885 5
s 5886
= 648 5887
imp 5888 89
all 5889
imp 5890 89
* 1 5887
+ 5892 127
= 17 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5891 5898
imp 5899 89
imp 5900 89
imp 5883 5901
imp 5902 89
imp 5903 89
imp 271 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 1501
imp 5913 89
imp 5914 89
imp 5875 5915
imp 5916 89
imp 5917 89
imp 5838 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5834 5932
imp 5933 89
imp 5829 5934
imp 5935 89
= 250 450
imp 5937 89
all 5938
imp 5939 89
= 250 598
imp 5941 89
all 5942
imp 5943 89
* 598 450
+ 5945 0
s 5946
+ 5947 1
* 598 127
+ 5949 0
= 5948 5950
imp 5951 89
all 5952
imp 5953 89
imp 5954 3008
+ 5950 1
= 5956 5946
imp 5957 89
all 5958
imp 5959 89
+ 4772 0
+ 5961 112
+ 5135 0
= 5962 5963
* 1068 1039
+ 5965 0
= 169 5966
imp 5967 89
all 5968
imp 5969 89
imp 5970 310
all 5971
all 5972
* 1076 907
+ 5974 0
s 5975
* 5976 5
s 5977
= 915 5978
imp 5979 89
all 5980
imp 5981 89
* 1 5978
+ 5983 450
= 17 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5982 5989
imp 5990 89
imp 5991 89
imp 5973 5992
imp 5993 89
imp 5994 89
imp 271 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
* 1068 1076
+ 6004 0
= 169 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 310
all 6010
all 6011
* 1076 944
+ 6013 0
s 6014
* 6015 5
s 6016
= 648 6017
imp 6018 89
all 6019
imp 6020 89
* 1 6017
+ 6022 127
= 17 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6021 6028
imp 6029 89
imp 6030 89
imp 6012 6031
imp 6032 89
imp 6033 89
imp 271 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 3015
imp 6043 89
imp 6044 89
imp 6003 6045
imp 6046 89
imp 6047 89
imp 5964 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 5960 6062
imp 6063 89
imp 5955 6064
imp 6065 89
* 51 17
+ 6067 2984
= 5770 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 2981 6075
imp 5820 6076
imp 6066 6077
imp 5944 6078
imp 5944 6079
= 250 605
imp 6081 89
all 6082
imp 6083 89
* 605 598
+ 6085 0
s 6086
+ 6087 1
* 605 450
+ 6089 0
= 6088 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 3780
+ 6090 1
= 6096 6086
imp 6097 89
all 6098
imp 6099 89
* 944 776
+ 6101 0
+ 6102 112
* 944 809
+ 6104 0
= 6103 6105
* 1031 1068
+ 6107 0
= 169 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 310
all 6113
all 6114
s 5839
* 6116 5
s 6117
= 915 6118
imp 6119 89
all 6120
imp 6121 89
* 1 6118
+ 6123 450
= 17 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6122 6129
imp 6130 89
imp 6131 89
imp 6115 6132
imp 6133 89
imp 6134 89
imp 271 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
* 1031 1039
+ 6144 0
= 169 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 310
all 6150
all 6151
s 5876
* 6153 5
s 6154
= 648 6155
imp 6156 89
all 6157
imp 6158 89
* 1 6155
+ 6160 127
= 17 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6159 6166
imp 6167 89
imp 6168 89
imp 6152 6169
imp 6170 89
imp 6171 89
imp 271 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 3870
imp 6181 89
imp 6182 89
imp 6143 6183
imp 6184 89
imp 6185 89
imp 6106 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6100 6200
imp 6201 89
imp 6095 6202
imp 6203 89
imp 5782 1429
imp 1212 1501
imp 6206 89
imp 6207 89
imp 5799 6208
imp 6209 89
imp 6210 89
imp 5788 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 5787 6225
imp 6226 89
imp 6205 6227
imp 6228 89
+ 450 2750
+ 434 2752
= 6230 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 2749 6238
imp 6229 6239
imp 6204 6240
imp 6084 6241
imp 6084 6242
all 6243
= 250 776
imp 6245 89
all 6246
imp 6247 89
s 5837
+ 6249 1
= 6250 5835
imp 6251 89
all 6252
imp 6253 89
imp 6254 3008
+ 5835 1
= 6256 5837
imp 6257 89
all 6258
imp 6259 89
+ 5884 112
= 6261 5847
* 3107 1031
+ 6263 0
= 169 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 310
all 6269
all 6270
s 5966
* 6272 5
s 6273
= 915 6274
imp 6275 89
all 6276
imp 6277 89
* 1 6274
+ 6279 450
= 17 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 6278 6285
imp 6286 89
imp 6287 89
imp 6271 6288
imp 6289 89
imp 6290 89
imp 271 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
* 3107 1068
+ 6300 0
= 169 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 310
all 6306
all 6307
s 6005
* 6309 5
s 6310
= 648 6311
imp 6312 89
all 6313
imp 6314 89
* 1 6311
+ 6316 127
= 17 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6315 6322
imp 6323 89
imp 6324 89
imp 6308 6325
imp 6326 89
imp 6327 89
imp 271 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 3015
imp 6337 89
imp 6338 89
imp 6299 6339
imp 6340 89
imp 6341 89
imp 6262 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6260 6356
imp 6357 89
imp 6255 6358
imp 6359 89
+ 434 3445
= 3444 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 3092 6368
imp 6229 6369
imp 6360 6370
imp 6248 6371
imp 6248 6372
all 6373
all 6374
= 250 809
imp 6376 89
all 6377
imp 6378 89
= 648 809
imp 6380 89
all 6381
imp 6382 89
s 5963
+ 6384 1
+ 4772 127
= 6385 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 3008
+ 6386 1
= 6392 5963
imp 6393 89
all 6394
imp 6395 89
+ 6013 605
+ 6397 112
= 6398 5975
* 3586 3107
+ 6400 0
= 169 6401
imp 6402 89
all 6403
imp 6404 89
imp 6405 310
all 6406
all 6407
s 6108
* 6409 5
s 6410
= 915 6411
imp 6412 89
all 6413
imp 6414 89
* 1 6411
+ 6416 450
= 17 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6415 6422
imp 6423 89
imp 6424 89
imp 6408 6425
imp 6426 89
imp 6427 89
imp 271 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
* 3586 1031
+ 6437 1076
= 169 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 310
all 6443
all 6444
+ 6144 944
s 6446
* 6447 5
s 6448
= 648 6449
imp 6450 89
all 6451
imp 6452 89
* 1 6449
+ 6454 127
= 17 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6453 6460
imp 6461 89
imp 6462 89
imp 6445 6463
imp 6464 89
imp 6465 89
imp 271 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 3015
imp 6475 89
imp 6476 89
imp 6436 6477
imp 6478 89
imp 6479 89
imp 6399 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6396 6494
imp 6495 89
imp 6391 6496
imp 6497 89
imp 445 1429
= 128 0
imp 6500 89
all 6501
imp 6502 89
= 1797 0
imp 5799 1860
imp 6505 89
imp 6506 89
imp 6504 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6503 6521
imp 6522 89
imp 6499 6523
imp 6524 89
imp 5174 191
imp 5206 1395
imp 6527 89
imp 6528 89
imp 3142 6529
imp 6530 89
imp 6531 89
imp 5182 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 5180 6546
imp 6547 89
imp 6526 6548
imp 6549 89
+ 127 3651
+ 434 3653
= 6551 6552
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6550 6559
imp 6525 6560
imp 6498 6561
imp 6383 6562
imp 6379 6563
all 6564
all 6565
all 6566
= 250 944
imp 6568 89
all 6569
imp 6570 89
= 648 944
imp 6572 89
all 6573
imp 6574 89
s 6105
+ 6576 1
* 944 450
+ 6578 127
= 6577 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 3008
+ 6579 1
= 6585 6105
imp 6586 89
all 6587
imp 6588 89
* 1039 776
+ 6590 605
+ 6591 112
= 6592 5839
* 3945 3586
+ 6594 0
= 169 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 310
all 6600
all 6601
s 6264
* 6603 5
s 6604
= 915 6605
imp 6606 89
all 6607
imp 6608 89
* 1 6605
+ 6610 450
= 17 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6609 6616
imp 6617 89
imp 6618 89
imp 6602 6619
imp 6620 89
imp 6621 89
imp 271 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
* 3945 1039
+ 6631 1076
= 169 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 310
all 6637
all 6638
* 3107 907
+ 6640 944
s 6641
* 6642 5
s 6643
= 648 6644
imp 6645 89
all 6646
imp 6647 89
* 1 6644
+ 6649 127
= 17 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 6648 6655
imp 6656 89
imp 6657 89
imp 6639 6658
imp 6659 89
imp 6660 89
imp 271 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 3015
imp 6670 89
imp 6671 89
imp 6630 6672
imp 6673 89
imp 6674 89
imp 6593 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6589 6689
imp 6690 89
imp 6584 6691
imp 6692 89
= 5256 450
imp 6694 89
all 6695
imp 6696 89
imp 6697 191
= 2671 809
imp 6699 89
all 6700
imp 6701 89
= 2676 1076
imp 5303 2728
imp 6704 89
imp 6705 89
imp 6703 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6702 6720
imp 6721 89
imp 6698 6722
imp 6723 89
+ 127 3678
+ 434 3680
= 6725 6726
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6724 6733
imp 6525 6734
imp 6693 6735
imp 6575 6736
imp 6571 6737
all 6738
all 6739
all 6740
all 6741
= 2665 907
imp 6743 89
all 6744
imp 6745 89
= 648 907
imp 6747 89
all 6748
imp 6749 89
+ 2387 598
s 6751
+ 6752 1
* 907 450
+ 6754 127
= 6753 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 3008
+ 6755 1
= 6761 6751
imp 6762 89
all 6763
imp 6764 89
* 1068 776
+ 6766 605
+ 6767 112
+ 5965 809
= 6768 6769
* 4157 3945
+ 6771 1068
= 169 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 310
all 6777
all 6778
+ 6400 1076
s 6780
* 6781 5
s 6782
= 915 6783
imp 6784 89
all 6785
imp 6786 89
* 1 6783
+ 6788 450
= 17 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 6787 6794
imp 6795 89
imp 6796 89
imp 6779 6797
imp 6798 89
imp 6799 89
imp 271 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
* 4157 1039
+ 6809 1076
= 169 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 310
all 6815
all 6816
* 3586 907
+ 6818 944
s 6819
* 6820 5
s 6821
= 648 6822
imp 6823 89
all 6824
imp 6825 89
* 1 6822
+ 6827 127
= 17 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6826 6833
imp 6834 89
imp 6835 89
imp 6817 6836
imp 6837 89
imp 6838 89
imp 271 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 3015
imp 6848 89
imp 6849 89
imp 6808 6850
imp 6851 89
imp 6852 89
imp 6770 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6765 6867
imp 6868 89
imp 6760 6869
imp 6870 89
= 2665 127
imp 6872 89
all 6873
imp 6874 89
imp 6875 1429
= 128 598
imp 6877 89
all 6878
imp 6879 89
= 1797 809
imp 2701 1860
imp 6882 89
imp 6883 89
imp 6881 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6880 6898
imp 6899 89
imp 6876 6900
imp 6901 89
= 5404 450
imp 6903 89
all 6904
imp 6905 89
imp 6906 191
= 2671 944
imp 6908 89
all 6909
imp 6910 89
= 2676 1039
imp 5451 2728
imp 6913 89
imp 6914 89
imp 6912 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6911 6929
imp 6930 89
imp 6907 6931
imp 6932 89
+ 127 3707
+ 434 3709
= 6934 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6933 6942
imp 6902 6943
imp 6871 6944
imp 6750 6945
imp 6746 6946
all 6947
all 6948
all 6949
all 6950
all 6951
= 2665 1076
imp 6953 89
all 6954
imp 6955 89
= 648 1076
imp 6957 89
all 6958
imp 6959 89
* 1076 605
+ 6961 598
s 6962
+ 6963 1
* 1076 450
+ 6965 127
= 6964 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 3008
+ 6966 1
= 6972 6962
imp 6973 89
all 6974
imp 6975 89
* 1031 776
+ 6977 605
+ 6978 112
* 1031 944
+ 6980 809
= 6979 6981
* 4399 1031
+ 6983 1068
= 169 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 310
all 6989
all 6990
s 6632
* 6992 5
s 6993
= 915 6994
imp 6995 89
all 6996
imp 6997 89
* 1 6994
+ 6999 450
= 17 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6998 7005
imp 7006 89
imp 7007 89
imp 6991 7008
imp 7009 89
imp 7010 89
imp 271 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
* 4399 1039
+ 7020 1076
= 169 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 310
all 7026
all 7027
* 3945 907
+ 7029 944
s 7030
* 7031 5
s 7032
= 648 7033
imp 7034 89
all 7035
imp 7036 89
* 1 7033
+ 7038 127
= 17 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 7037 7044
imp 7045 89
imp 7046 89
imp 7028 7047
imp 7048 89
imp 7049 89
imp 271 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 3015
imp 7059 89
imp 7060 89
imp 7019 7061
imp 7062 89
imp 7063 89
imp 6982 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 6976 7078
imp 7079 89
imp 6971 7080
imp 7081 89
= 1017 450
imp 7083 89
all 7084
imp 7085 89
imp 7086 191
= 2671 605
imp 7088 89
all 7089
imp 7090 89
= 2676 944
imp 1067 2728
imp 7093 89
imp 7094 89
imp 7092 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7091 7109
imp 7110 89
imp 7087 7111
imp 7112 89
+ 434 3739
= 3738 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7113 7121
imp 6902 7122
imp 7082 7123
imp 6960 7124
imp 6956 7125
all 7126
all 7127
all 7128
all 7129
all 7130
all 7131
= 2665 776
imp 7133 89
all 7134
imp 7135 89
= 648 776
imp 7137 89
all 7138
imp 7139 89
+ 2377 598
s 7141
+ 7142 1
* 776 450
+ 7144 127
= 7143 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 3008
+ 7145 1
= 7151 7141
imp 7152 89
all 7153
imp 7154 89
* 907 776
+ 7156 605
+ 7157 112
+ 2387 809
= 7158 7159
+ 6263 1068
= 169 7161
imp 7162 89
all 7163
imp 7164 89
imp 7165 310
all 7166
all 7167
+ 5965 1076
s 7169
* 7170 5
s 7171
= 915 7172
imp 7173 89
all 7174
imp 7175 89
* 1 7172
+ 7177 450
= 17 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7176 7183
imp 7184 89
imp 7185 89
imp 7168 7186
imp 7187 89
imp 7188 89
imp 271 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
* 3107 1039
+ 7198 1076
= 169 7199
imp 7200 89
all 7201
imp 7202 89
imp 7203 310
all 7204
all 7205
* 1068 907
+ 7207 944
s 7208
* 7209 5
s 7210
= 648 7211
imp 7212 89
all 7213
imp 7214 89
* 1 7211
+ 7216 127
= 17 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7215 7222
imp 7223 89
imp 7224 89
imp 7206 7225
imp 7226 89
imp 7227 89
imp 271 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 3015
imp 7237 89
imp 7238 89
imp 7197 7239
imp 7240 89
imp 7241 89
imp 7160 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7155 7256
imp 7257 89
imp 7150 7258
imp 7259 89
imp 7113 6368
imp 6902 7261
imp 7260 7262
imp 7140 7263
imp 7136 7264
all 7265
all 7266
all 7267
all 7268
all 7269
all 7270
all 7271
imp 249 7272
all 7273
imp 7274 89
imp 802 7275
mp 7274 2772 2772
intro 7277
intro 7278
mp 7276 2772 7279
intro 7280
dne 7281
spec 7273 127 7282
mp 2360 7283 2772
spec 7132 112 7284
spec 6952 0 7285
spec 6742 17 7286
spec 6567 0 7287
spec 6375 5 7288
spec 6244 51 7289
spec 6080 1 7290
spec 255 127 2772
mp 2360 7292 2772
mp 5940 7291 7293
mp 5940 7294 7293
= 5948 5
imp 7296 89
all 7297
imp 7298 89
imp 7299 3008
= 8 5946
imp 7301 89
all 7302
imp 7303 89
= 1703 5963
imp 6003 3206
imp 7306 89
imp 7307 89
imp 7305 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7304 7322
imp 7323 89
imp 7300 7324
imp 7325 89
+ 146 0
= 2364 1
= 1 5824
= 5824 1
+ 3331 0
add0 3331
law 7332
+ 1 0
= 5824 7334
= 2203 3335
spec 66 127 2772
spec 7336 17 7337
refl 7327
law 7339
subst 7335 146 3331 7338 7340
subst 7330 7331 3331 7333 7341
subst 7329 7327 3331 7342 7340
subst 7328 3331 7327 7343 7338
= 7 5949
imp 7345 89
all 7346
imp 7347 89
imp 7348 3008
+ 5949 1
= 7350 5
imp 7351 89
all 7352
imp 7353 89
+ 4772 112
= 7355 127
= 169 6004
imp 7357 89
all 7358
imp 7359 89
imp 7360 310
all 7361
all 7362
s 6013
* 7364 5
s 7365
= 648 7366
imp 7367 89
all 7368
imp 7369 89
* 1 7366
+ 7371 127
= 17 7372
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 7370 7377
imp 7378 89
imp 7379 89
imp 7363 7380
imp 7381 89
imp 7382 89
imp 271 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 3015
imp 7392 89
imp 7393 89
imp 1188 7394
imp 7395 89
imp 7396 89
imp 7356 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7354 7411
imp 7412 89
imp 7349 7413
imp 7414 89
* 127 112
+ 7416 0
= 2361 1
= 1 5821
= 5821 1
+ 2858 0
add0 2858
law 7422
= 5821 7334
spec 7336 112 7337
refl 7417
law 7426
subst 7424 7416 2858 7425 7427
subst 7420 7421 2858 7423 7428
subst 7419 7417 2858 7429 7427
subst 7418 2858 7417 7430 7425
subst 7415 7416 7417 7431 2772
subst 7326 146 7327 7344 7432
mp 5936 7295 7433
spec 1242 0 2772
mp 5820 7434 7435
mp 1550 7436 2772
subst 5777 55 1 5778 7437
intro 7438
intro 7439
intro 7440
gen 7441
gen 7442
gen 7443
gen 7444
gen 7445
mp 2495 5769 7446
intro 7447
intro 7448
s 4760
+ 7450 1
= 7451 2312
imp 7452 89
all 7453
imp 7454 89
+ 2317 4760
= 17 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7455 7461
imp 7462 89
imp 7463 89
imp 2310 7464
imp 7465 89
imp 7466 89
imp 271 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
* 5 809
s 7476
+ 7477 1
= 7478 296
imp 7479 89
all 7480
imp 7481 89
+ 301 7476
= 127 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7482 7488
imp 7489 89
imp 290 7490
imp 2777 7491
all 7492
all 7493
= 648 2783
imp 7495 89
all 7496
imp 7497 89
+ 2788 127
= 17 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7498 7504
imp 7505 89
imp 7506 89
imp 7494 7507
imp 7508 89
imp 7509 89
imp 271 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
= 751 2783
imp 7519 89
all 7520
imp 7521 89
+ 2788 112
= 17 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7522 7528
imp 7529 89
imp 7530 89
imp 7494 7531
imp 7532 89
imp 7533 89
imp 271 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 104
imp 7518 7543
= 169 916
imp 7545 89
all 7546
imp 7547 89
imp 7548 2830
all 7549
all 7550
s 1016
* 7552 5
s 7553
= 648 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 127
= 17 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
imp 7567 89
imp 7551 7568
imp 7569 89
imp 7570 89
imp 271 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
= 751 7554
imp 7580 89
all 7581
imp 7582 89
+ 7559 112
= 17 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7583 7589
imp 7590 89
imp 7591 89
imp 7551 7592
imp 7593 89
imp 7594 89
imp 271 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 104
imp 7579 7604
all 7605
imp 1301 2522
all 7607
all 7608
imp 7609 1358
imp 7610 89
imp 7611 89
imp 271 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7609 1320
imp 7621 89
imp 7622 89
imp 271 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 104
imp 7620 7632
all 7633
all 7634
spec 2302 112 2772
spec 7635 168 7636
spec 7606 1 7637
spec 7544 2338 7638
mp 2337 7639 2772
imp 983 7491
all 7641
all 7642
imp 7643 1002
imp 7644 89
imp 7645 89
imp 271 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
* 112 605
s 7655
+ 7656 1
= 7657 2783
imp 7658 89
all 7659
imp 7660 89
+ 2788 7655
= 17 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7661 7667
imp 7668 89
imp 7669 89
imp 7494 7670
imp 7671 89
imp 7672 89
imp 271 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7654 7681
imp 769 2830
all 7683
all 7684
imp 7685 847
imp 7686 89
imp 7687 89
imp 271 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 863 2830
all 7697
all 7698
s 3928
+ 7700 1
= 7701 872
imp 7702 89
all 7703
imp 7704 89
+ 877 3928
= 17 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 7705 7711
imp 7712 89
imp 7713 89
imp 7699 7714
imp 7715 89
imp 7716 89
imp 271 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7696 7725
all 7726
spec 1694 112 2772
spec 7727 17 7728
spec 7682 5 7729
mp 2297 7730 2772
mp 7475 7640 7731
intro 7732
intro 7733
gen 7734
gen 7735
gen 7736
gen 7737
mp 2345 7449 7738
intro 7739
= 648 2312
imp 7741 89
all 7742
imp 7743 89
+ 2317 127
= 17 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7744 7750
imp 7751 89
imp 7752 89
imp 2310 7753
imp 7754 89
imp 7755 89
imp 271 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 2337 104
imp 7764 7765
all 7766
all 7767
imp 2301 7768
all 7769
imp 275 1647
all 7771
all 7772
imp 7773 1201
imp 7774 89
imp 7775 89
imp 271 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7773 1260
imp 7785 89
imp 7786 89
imp 271 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 104
imp 7784 7796
all 7797
all 7798
ind 2301
imp 275 2260
all 7801
all 7802
imp 7803 1260
imp 7804 89
imp 7805 89
imp 271 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 241
spec 1588 17 2772
spec 7815 1 7816
mp 7795 7817 2772
refl 1
law 7819
subst 243 1 51 7818 7820
spec 7815 5 7816
mp 7784 7822 2772
subst 3040 51 1 7821 7823
intro 7824
intro 7825
gen 7826
gen 7827
mp 7799 7800 7828
= 17 3232
imp 7830 89
imp 7654 7831
imp 7832 89
imp 7833 89
all 7834
imp 1158 2830
all 7836
all 7837
imp 7838 3394
imp 7839 89
imp 7840 89
imp 271 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
= 5 3335
imp 7850 89
imp 7849 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7542 7856
imp 7699 1286
imp 7858 89
imp 7859 89
imp 271 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
= 5 3648
imp 7869 89
imp 7631 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7868 7875
all 7876
spec 2285 112 2772
spec 7877 17 7878
spec 7857 5 7879
mp 7764 7880 2772
= 17 3335
imp 7882 89
imp 7849 7883
imp 7884 89
imp 7885 89
all 7886
imp 948 2522
all 7888
all 7889
= 751 954
imp 7891 89
all 7892
imp 7893 89
+ 959 112
= 17 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
imp 7894 7900
imp 7901 89
imp 7902 89
imp 7890 7903
imp 7904 89
imp 7905 89
imp 271 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 7870
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7603 7919
imp 863 2522
all 7921
all 7922
imp 7923 1286
imp 7924 89
imp 7925 89
imp 271 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 1301 3378
all 7935
all 7936
imp 7937 1320
imp 7938 89
imp 7939 89
imp 271 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
= 5 4795
imp 7949 89
imp 7948 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7934 7955
all 7956
spec 2285 127 2772
spec 7957 112 7958
spec 7920 5 7959
mp 7518 7960 2772
= 112 17
= 127 1
* 17 598
= 7964 1
mp 7882 2772 2772
intro 7966
intro 7967
mp 7884 2772 7968
intro 7969
dne 7970
refl 17
law 7972
subst 2500 17 3335 7971 7973
= 7964 3648
imp 7838 1741
imp 7976 89
imp 7977 89
imp 271 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7890 1717
imp 7987 89
imp 7988 89
imp 271 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7914 3040
imp 7997 7998
imp 911 3378
all 8000
all 8001
imp 8002 1484
imp 8003 89
imp 8004 89
imp 271 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
= 751 918
imp 8014 89
all 8015
imp 8016 89
+ 923 112
= 17 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8017 8023
imp 8024 89
imp 8025 89
imp 8002 8026
imp 8027 89
imp 8028 89
imp 271 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 104
imp 8013 8038
all 8039
spec 8040 5 2772
spec 7999 1 8041
= 112 1601
imp 8043 89
imp 7986 8044
mp 7986 2772 2772
intro 8046
intro 8047
mp 8045 2772 8048
intro 8049
dne 8050
mp 7986 8042 8051
mp 7849 2772 2772
intro 8053
intro 8054
mp 7884 2772 8055
intro 8056
dne 8057
mp 7849 8052 8058
refl 1601
law 8060
subst 7975 5 1 8059 8061
subst 7965 3335 17 7974 8062
mp 8043 2772 2772
intro 8064
intro 8065
mp 8045 2772 8066
intro 8067
dne 8068
subst 7963 1601 17 8063 8069
mp 7962 2772 8070
intro 8071
gen 8072
mp 7887 7961 8073
intro 8074
dne 8075
mp 37 2772 8076
intro 8077
gen 8078
mp 7835 7881 8079
intro 8080
dne 8081
intro 8082
intro 8083
gen 8084
gen 8085
intro 8086
gen 8087
mp 7770 7829 8088
gen 8089
mp 2303 7740 8090
intro 8091
imp 7835 89
= 112 3335
imp 8094 89
imp 7849 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
* 649 17
s 8101
= 7 8102
imp 8103 89
all 8104
imp 8105 89
* 1 8102
+ 8107 5
= 112 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8106 8113
imp 8114 89
imp 8115 89
all 8116
= 450 283
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 281 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
all 8127
spec 421 5 2772
spec 8128 1 8129
spec 419 112 8130
= 127 3648
imp 8132 89
imp 7914 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
spec 8136 1 2772
= 127 264
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
imp 262 8144
imp 8145 89
= 598 283
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 281 8151
imp 8152 89
= 598 7483
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 7482 8158
imp 8159 89
imp 8153 8160
imp 983 8161
all 8162
all 8163
= 169 988
imp 8165 89
all 8166
imp 8167 89
+ 993 17
= 127 8169
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 8168 8174
imp 8175 89
imp 8176 89
imp 8164 8177
imp 8178 89
imp 8179 89
imp 8146 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
spec 7847 17 2772
s 6067
= 232 8187
imp 8188 89
all 8189
imp 8190 89
* 1 8187
+ 8192 51
= 112 8193
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 8191 8198
imp 8199 89
* 294 127
s 8201
= 2247 8202
imp 8203 89
all 8204
imp 8205 89
* 1 8202
+ 8207 2245
= 450 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8206 8213
imp 8214 89
imp 833 8215
imp 1301 8216
all 8217
all 8218
imp 8219 8116
imp 8220 89
imp 8221 89
imp 8200 8222
imp 8223 89
spec 8183 5 2772
mp 8200 2772 2772
= 751 952
imp 8227 89
all 8228
imp 8229 89
= 7 470
imp 8231 89
all 8232
imp 8233 89
* 1 470
+ 8235 5
= 598 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 8234 8241
imp 8242 89
s 384
* 8244 450
s 8245
= 7478 8246
imp 8247 89
all 8248
imp 8249 89
* 1 8246
+ 8251 7476
= 598 8252
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 8250 8257
imp 8258 89
imp 8243 8259
imp 8230 8260
* 294 598
s 8262
= 2817 8263
imp 8264 89
all 8265
imp 8266 89
* 1 8263
+ 8268 2815
= 605 8269
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
imp 8267 8274
imp 8275 89
imp 614 8276
imp 7548 8277
all 8278
spec 8279 5 2772
spec 8261 1 8280
= 5176 1016
imp 8282 89
all 8283
imp 8284 89
= 751 776
imp 8286 89
all 8287
imp 8288 89
= 5262 5
imp 8290 89
all 8291
imp 8292 89
= 751 5
imp 8294 89
all 8295
imp 8296 89
imp 8293 8297
imp 8289 8298
= 648 17
imp 8300 89
all 8301
imp 8302 89
= 648 5
imp 8304 89
all 8305
imp 8306 89
imp 108 8307
imp 8303 8308
all 8309
spec 125 6 2772
spec 8310 598 8311
spec 8299 859 8312
mp 1301 8313 2772
spec 102 598 2772
mp 8285 8314 8315
mp 2307 8281 8316
mp 833 8317 2772
intro 8318
intro 8319
gen 8320
gen 8321
mp 8219 2772 8322
mp 8115 8323 2772
intro 8324
mp 8221 8226 8325
intro 8326
mp 8224 8225 8327
intro 8328
mp 8185 8186 8329
intro 8330
mp 7849 2772 8331
* 1952 17
s 8333
= 1559 8334
imp 8335 89
all 8336
imp 8337 89
* 1 8334
+ 8339 1557
= 112 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 8338 8345
imp 8346 89
= 648 8334
imp 8348 89
all 8349
imp 8350 89
+ 8339 127
= 112 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8351 8357
imp 8358 89
* 2781 112
s 8360
= 915 8361
imp 8362 89
all 8363
imp 8364 89
* 1 8361
+ 8366 450
= 127 8367
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 8365 8372
imp 8373 89
= 7 8361
imp 8375 89
all 8376
imp 8377 89
+ 8366 5
= 127 8379
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8378 8384
imp 8385 89
imp 8386 7963
imp 8374 8387
* 7552 127
s 8389
= 169 8390
imp 8391 89
all 8392
imp 8393 89
* 1 8390
+ 8395 17
= 450 8396
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 8394 8401
imp 8402 89
= 7 8390
imp 8404 89
all 8405
imp 8406 89
+ 8395 5
= 450 8408
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
imp 8407 8413
imp 8414 89
imp 8415 104
imp 8403 8416
all 8417
= 169 470
imp 8419 89
all 8420
imp 8421 89
+ 8235 17
= 598 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8422 8428
imp 8429 89
imp 8243 104
imp 8430 8431
all 8432
all 8433
= 605 548
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 546 8439
imp 8440 89
= 605 703
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 702 8446
imp 8447 89
imp 8448 104
imp 8441 8449
all 8450
all 8451
all 8452
spec 716 17 2772
spec 8453 5 8454
spec 8434 647 8455
spec 8418 112 8456
spec 8388 3335 8457
mp 8359 8458 2772
= 915 649
imp 8460 89
all 8461
imp 8462 89
= 2665 859
imp 8464 89
all 8465
imp 8466 89
* 859 112
s 8468
= 7 8469
imp 8470 89
all 8471
imp 8472 89
* 1 8469
+ 8474 5
= 127 8475
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 8473 8480
imp 8481 89
= 1634 8361
imp 8483 89
all 8484
imp 8485 89
+ 8366 1632
= 127 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 8486 8492
imp 8493 89
imp 8482 8494
imp 8467 8495
imp 2307 8216
all 8497
spec 8498 127 2772
spec 8496 1 8499
spec 92 647 2772
mp 8463 8500 8501
mp 8115 8502 2772
mp 8347 8459 8503
mp 8094 8332 8504
intro 8505
mp 8097 8139 8506
intro 8507
mp 8138 2772 8508
intro 8509
gen 8510
mp 8117 8131 8511
intro 8512
dne 8513
intro 8514
mp 1285 2772 2772
intro 8516
intro 8517
mp 2234 2772 8518
intro 8519
dne 8520
mp 1285 8515 8521
intro 8522
mp 1664 2772 2772
intro 8524
intro 8525
mp 2234 2772 8526
intro 8527
dne 8528
mp 1664 8523 8529
intro 8530
mp 2235 2772 2772
intro 8532
intro 8533
mp 2237 2772 8534
intro 8535
dne 8536
mp 2235 8531 8537
intro 8538
mp 271 2772 2772
intro 8540
intro 8541
mp 2237 2772 8542
intro 8543
dne 8544
mp 271 8539 8545
intro 8546
mp 2238 8547 2772
mp 8100 2772 8548
intro 8549
gen 8550
mp 2240 2772 8551
intro 8552
dne 8553
mp 8093 2772 8554
intro 8555
gen 8556
mp 2243 2772 8557
intro 8558
dne 8559
intro 8560
gen 8561
gen 8562
gen 8563
mp 2286 8092 8564
intro 8565
+ 450 2477
+ 112 2479
= 8567 8568
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
+ 598 2982
+ 127 2984
= 8576 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
+ 450 2982
= 8585 8577
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
+ 605 2750
+ 450 2752
= 8592 8593
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
+ 776 3443
+ 598 3445
= 8601 8602
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
* 776 133
+ 605 8610
= 8611 8593
imp 8612 89
all 8613
imp 8614 89
spec 8607 135 2772
* 605 135
+ 598 8617
* 605 25
+ 127 8619
= 8618 8620
spec 8613 25 2772
= 8611 1
* 605 112
+ 598 8624
+ 8625 2982
* 776 127
+ 605 8627
* 776 17
+ 8628 8629
= 8630 1
* 605 17
+ 450 8632
+ 8633 2982
* 776 112
+ 598 8635
+ 8636 8629
= 8637 1
+ 8585 8632
+ 598 8629
+ 8640 8635
= 8641 1
+ 8577 8632
+ 6230 8635
= 8644 1
+ 3457 127
+ 4795 8646
* 776 135
+ 450 8648
= 1 8649
= 8649 1
+ 4795 3457
+ 127 8652
+ 2245 3928
+ 450 8654
= 8655 1
+ 127 3457
+ 4795 8657
+ 450 3928
+ 2245 8659
+ 2245 1
= 8660 8661
+ 1 450
= 2671 8663
spec 15 127 2772
spec 8664 3457 8665
refl 8658
law 8667
subst 8662 8657 8646 8666 8668
+ 450 8661
+ 2245 2671
= 8670 8671
+ 598 8
+ 5 1024
= 8673 8674
all 8675
spec 34 127 2772
spec 8676 4795 8677
spec 8672 3457 8678
subst 8656 8658 8647 8669 8679
= 8649 2671
= 8648 1
* 605 42
+ 5 112
* 776 8684
= 8685 1
+ 2984 8632
+ 2750 8635
= 8688 1
+ 4795 8632
+ 2245 8635
= 8691 8661
= 2752 5145
spec 66 605 2772
spec 8693 17 8694
refl 8690
law 8696
subst 8692 8632 3457 8695 8697
+ 1 8635
= 8688 8699
spec 8693 1 8694
refl 8687
law 8702
subst 8700 2984 4795 8701 8703
subst 8689 8690 8652 8698 8704
* 776 8
+ 2750 2752
= 8706 8707
* 809 8
+ 3443 3445
= 8709 8710
all 8711
spec 74 605 2772
spec 8712 1 8713
spec 8708 17 8714
subst 8686 8687 8652 8705 8715
= 8648 2752
+ 1 112
= 113 8718
spec 15 17 2772
spec 8719 1 8720
refl 8619
law 8722
subst 8717 25 42 8721 8723
subst 8682 8683 8652 8716 8724
refl 8620
law 8726
subst 8681 8619 8652 8725 8727
subst 8651 8653 8647 8680 8728
subst 8650 8620 8647 8729 8727
+ 4795 127
+ 8731 3457
+ 2245 450
+ 8733 3928
= 8734 1
+ 8733 1
= 8736 8671
+ 4765 5
+ 8738 1
+ 4765 8
= 8739 8740
all 8741
spec 23 4795 2772
spec 8742 127 8743
spec 8737 3457 8744
subst 8735 8658 8647 8669 8745
+ 8731 8632
+ 8733 8635
= 8748 8736
refl 8747
law 8750
subst 8749 8632 3457 8695 8751
= 8644 8699
= 6230 1
+ 127 4795
spec 8664 4795 8665
= 6230 2671
refl 8577
law 8758
subst 8757 2984 4795 8701 8759
subst 8754 8755 8731 8756 8760
refl 8643
law 8762
subst 8753 8577 8731 8761 8763
subst 8645 8747 8732 8752 8764
subst 8645 8732 8647 8746 8765
subst 8645 8647 8620 8730 8766
= 8641 8699
refl 8639
law 8769
subst 8768 8585 8577 2772 8770
subst 8642 8643 8620 8767 8771
+ 3457 450
+ 1632 8773
= 1 8641
+ 1632 450
+ 8776 3457
+ 3454 598
+ 8778 3928
= 8779 1
+ 450 3457
+ 1632 8781
+ 598 3928
+ 3454 8783
+ 3454 1
= 8784 8785
+ 1 598
= 1024 8787
spec 15 450 2772
spec 8788 3457 8789
refl 8782
law 8791
subst 8786 8781 8773 8790 8792
+ 8778 1
+ 3454 1024
= 8794 8795
+ 3572 5
+ 8797 1
+ 3572 8
= 8798 8799
all 8800
spec 23 1632 2772
spec 8801 450 8802
spec 8796 3457 8803
subst 8780 8782 8774 8793 8804
+ 8776 8632
+ 8778 8635
= 8807 8794
refl 8806
law 8809
subst 8808 8632 3457 8695 8810
= 8640 1
+ 450 1632
spec 8788 1632 8789
= 8640 1024
spec 8693 5 8694
refl 8585
law 8817
subst 8815 2982 1632 8816 8818
subst 8812 8813 8776 8814 8819
subst 8768 8585 8776 8820 8770
subst 8642 8806 8777 8811 8821
subst 8642 8777 8774 8805 8822
subst 8775 8639 8774 8823 8770
+ 8773 1632
+ 3928 598
+ 8826 3454
= 8827 1
+ 3457 8776
+ 3928 8785
+ 3454 4051
= 8830 8831
+ 4139 8
+ 5 4263
= 8833 8834
all 8835
spec 34 3457 2772
spec 8836 1632 8837
spec 8832 450 8838
+ 3457 8813
+ 598 3454
+ 3928 8841
= 8842 4051
refl 8840
law 8844
subst 8843 8813 8776 8814 8845
+ 8826 1
+ 3928 1024
= 8847 8848
+ 4139 5
+ 8850 1
= 8851 8833
all 8852
spec 23 3457 2772
spec 8853 450 8854
spec 8849 1632 8855
subst 8828 8840 8829 8846 8856
subst 8828 8829 8774 8839 8857
+ 8773 2982
+ 8826 8629
= 8860 8847
refl 8859
law 8862
subst 8861 2982 1632 8816 8863
+ 1 8629
= 8637 8865
= 8636 1
= 8636 1024
refl 8633
law 8869
subst 8868 8632 3457 8695 8870
subst 8867 8781 8773 8790 8871
refl 8634
law 8873
subst 8866 8633 8773 8872 8874
subst 8638 8859 8825 8864 8875
subst 8638 8825 8774 8858 8876
subst 8638 8774 8639 8824 8877
subst 8638 8639 8620 8772 8878
= 8630 8865
refl 8626
law 8881
subst 8880 8625 8633 2772 8882
subst 8631 8634 8620 8879 8883
+ 7655 598
+ 1632 8885
= 1 8630
+ 8885 1632
* 127 776
+ 8889 605
+ 8890 3454
= 8891 1
+ 1632 598
+ 7655 8893
+ 8889 8785
+ 8889 1
+ 3454 8896
= 8895 8897
* 450 809
+ 8899 8
+ 8899 1
+ 5 8901
= 8900 8902
all 8903
spec 34 7655 2772
spec 8904 1632 8905
spec 8898 598 8906
+ 598 1632
+ 7655 8908
+ 605 3454
+ 8889 8910
= 8911 8896
+ 1 605
= 5176 8913
spec 15 598 2772
spec 8914 1632 8915
refl 8909
law 8917
subst 8912 8908 8893 8916 8918
+ 8890 1
+ 8889 5176
= 8920 8921
+ 8899 5
+ 8923 1
= 8924 8900
all 8925
spec 23 7655 2772
spec 8926 598 8927
spec 8922 1632 8928
subst 8892 8909 8894 8919 8929
subst 8892 8894 8886 8907 8930
+ 8885 2982
+ 8890 8629
= 8933 8920
refl 8932
law 8935
subst 8934 2982 1632 8816 8936
= 8628 1
+ 598 7655
spec 8914 7655 8915
= 8628 5176
spec 8693 112 8694
refl 8625
law 8943
subst 8941 8624 7655 8942 8944
subst 8938 8939 8885 8940 8945
subst 8880 8625 8885 8946 8882
subst 8631 8932 8888 8937 8947
subst 8631 8888 8886 8931 8948
subst 8887 8626 8886 8949 8882
+ 1632 7655
+ 598 8951
+ 3454 8889
+ 605 8953
= 8954 1
+ 1632 8939
+ 605 8889
+ 3454 8957
= 8958 8785
refl 8956
law 8960
subst 8959 8939 8885 8940 8961
+ 605 8785
+ 3454 5176
= 8963 8964
+ 776 8
+ 5 5262
= 8966 8967
all 8968
spec 34 598 2772
spec 8969 1632 8970
spec 8965 7655 8971
subst 8955 8956 8886 8962 8972
= 8611 5176
= 8610 1
* 605 8684
+ 17 127
* 776 8977
= 8978 1
+ 2982 8624
+ 8629 8627
= 8981 1
+ 1632 8624
+ 3454 8627
= 8984 8785
refl 8983
law 8986
subst 8985 8624 7655 8942 8987
+ 1 8627
= 8981 8989
refl 8980
law 8991
subst 8990 2982 1632 8816 8992
subst 8982 8983 8951 8988 8993
* 776 25
+ 8629 2752
= 8995 8996
spec 8712 5 8713
spec 8997 112 8998
subst 8979 8980 8951 8994 8999
= 8610 2752
+ 1 127
= 128 9002
spec 15 112 2772
spec 9003 5 9004
refl 8617
law 9006
subst 9001 135 8684 9005 9007
subst 8975 8976 8951 9000 9008
refl 8618
law 9010
subst 8974 8617 8951 9009 9011
subst 8623 8952 8886 8973 9012
subst 8623 8886 8626 8950 9013
subst 8623 8626 8620 8884 9014
mp 8621 8622 9015
intro 9016
mp 8615 8616 9017
intro 9018
mp 8609 2772 9019
intro 9020
gen 9021
mp 8588 2772 9022
intro 9023
dne 9024
mp 8600 2772 9025
intro 9026
gen 9027
mp 8591 2772 9028
intro 9029
dne 9030
mp 8584 2772 9031
intro 9032
gen 9033
mp 2207 2772 9034
intro 9035
dne 9036
mp 8575 2772 9037
intro 9038
gen 9039
mp 2210 2772 9040
intro 9041
dne 9042
intro 9043
intro 9044
gen 9045
gen 9046
gen 9047
gen 9048
mp 2233 8566 9049
intro 9050
+ 8244 1
= 9052 17
imp 9053 89
all 9054
imp 9055 89
imp 9056 191
= 25 384
imp 9058 89
all 9059
imp 9060 89
= 905 859
= 915 2081
imp 9063 89
all 9064
imp 9065 89
+ 2086 450
= 17 9067
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
imp 9066 9072
imp 9073 89
imp 9074 89
imp 2078 9075
imp 9076 89
imp 9077 89
imp 271 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 1398
imp 9087 89
imp 9088 89
imp 9062 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9061 9103
imp 9104 89
imp 9057 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
all 9110
imp 2199 9111
all 9112
imp 334 191
= 25 0
imp 9115 89
all 9116
imp 9117 89
= 905 0
imp 5799 1398
imp 9120 89
imp 9121 89
imp 9119 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9118 9136
imp 9137 89
imp 9114 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
all 9143
ind 2199
imp 254 1701
imp 216 89
all 9147
imp 9148 89
= 1703 0
imp 5799 1761
imp 9151 89
imp 9152 89
imp 9150 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9149 9167
imp 9168 89
imp 9146 9169
imp 9170 89
spec 9141 0 2772
imp 254 9171
spec 1784 0 2772
spec 9173 1 9174
= 0 1
imp 9176 89
imp 9177 254
imp 97 9178
spec 210 0 2772
spec 9179 1 9180
spec 97 1 2772
mp 97 9181 9182
refl 0
law 9184
subst 191 0 1 2772 9185
mp 191 2772 9186
intro 9187
mp 9177 9183 9188
mp 254 9175 9189
mp 9171 9172 9190
intro 9191
mp 9143 2772 9192
intro 9193
imp 254 1151
imp 5799 2038
imp 9196 89
imp 9197 89
imp 9150 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9149 9212
imp 9213 89
imp 9195 9214
imp 9215 89
spec 9141 51 2772
subst 243 1 0 2772 7820
subst 9216 0 1 9218 7435
mp 9216 9217 9219
intro 9220
mp 9143 2772 9221
intro 9222
mp 192 9194 9223
intro 9224
dne 9225
gen 9226
mp 9144 9145 9227
spec 198 1 2772
mp 192 9229 2772
= 2131 112
imp 9231 89
all 9232
imp 9233 89
imp 9234 191
= 113 647
imp 9236 89
all 9237
imp 9238 89
= 1435 1016
imp 2165 1529
imp 9241 89
imp 9242 89
imp 9240 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9239 9257
imp 9258 89
imp 9235 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 8303 191
= 25 127
imp 9266 89
all 9267
imp 9268 89
= 905 605
imp 1471 1398
imp 9271 89
imp 9272 89
imp 9270 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9269 9287
imp 9288 89
imp 9265 9289
imp 9290 89
imp 9291 89
all 9292
= 915 17
imp 9294 89
all 9295
imp 9296 89
imp 9297 191
= 25 450
imp 9299 89
all 9300
imp 9301 89
= 905 776
imp 1833 1398
imp 9304 89
imp 9305 89
imp 9303 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9302 9320
imp 9321 89
imp 9298 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
spec 9327 1 2772
= 1953 127
imp 9329 89
all 9330
imp 9331 89
imp 9332 191
= 128 649
imp 9334 89
all 9335
imp 9336 89
= 1797 952
imp 1994 2960
imp 9339 89
imp 9340 89
imp 9338 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9337 9355
imp 9356 89
imp 9333 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
= 915 384
imp 9363 89
all 9364
imp 9365 89
imp 9366 191
= 751 450
imp 9368 89
all 9369
imp 9370 89
= 2070 776
imp 1833 2109
imp 9373 89
imp 9374 89
imp 9372 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 9371 9389
imp 9390 89
imp 9367 9391
imp 9392 89
imp 9393 89
all 9394
= 2665 17
imp 9396 89
all 9397
imp 9398 89
imp 9399 191
= 25 598
imp 9401 89
all 9402
imp 9403 89
= 905 809
imp 2701 1398
imp 9406 89
imp 9407 89
imp 9405 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9404 9422
imp 9423 89
imp 9400 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
spec 9429 6 2772
+ 2781 1
= 9431 450
imp 9432 89
all 9433
imp 9434 89
imp 9435 191
= 2671 859
imp 9437 89
all 9438
imp 9439 89
= 2676 916
= 169 3115
imp 9442 89
all 9443
imp 9444 89
imp 9445 310
all 9446
all 9447
s 1077
* 9449 5
s 9450
= 915 9451
imp 9452 89
all 9453
imp 9454 89
* 1 9451
+ 9456 450
= 17 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 9455 9462
imp 9463 89
imp 9464 89
imp 9448 9465
imp 9466 89
imp 9467 89
imp 271 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 2728
imp 9477 89
imp 9478 89
imp 9441 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9440 9493
imp 9494 89
imp 9436 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9332 216
imp 1857 2001
imp 9502 89
imp 9503 89
imp 1994 9504
imp 9505 89
imp 9506 89
imp 9338 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9337 9521
imp 9522 89
imp 9501 9523
imp 9524 89
spec 9498 8 2772
= 9431 5
imp 9527 89
all 9528
imp 9529 89
= 18 0
imp 9530 9531
= 8 859
imp 9533 89
all 9534
imp 9535 89
= 1703 916
+ 598 450
* 59 9538
= 9539 17
imp 9540 89
imp 1013 9541
imp 9542 89
imp 9543 89
imp 1752 9544
imp 9545 89
imp 9546 89
imp 9476 9547
imp 9548 89
imp 9549 89
imp 9537 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9536 9564
imp 9565 89
imp 9532 9566
imp 9567 89
= 1 127
refl 112
law 9570
subst 9569 112 168 2772 9571
= 915 112
imp 9573 89
all 9574
imp 9575 89
imp 9576 1429
= 113 450
imp 9578 89
all 9579
imp 9580 89
= 1435 776
imp 1833 1504
imp 9583 89
imp 9584 89
imp 9582 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9581 9599
imp 9600 89
imp 9577 9601
imp 9602 89
imp 6875 3008
imp 1857 3015
imp 9605 89
imp 9606 89
imp 2701 9607
imp 9608 89
imp 9609 89
imp 6881 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 6880 9624
imp 9625 89
imp 9604 9626
imp 9627 89
= 2665 647
imp 9629 89
all 9630
imp 9631 89
imp 9632 191
= 648 598
imp 9634 89
all 9635
imp 9636 89
= 1891 809
imp 2701 1930
imp 9639 89
imp 9640 89
imp 9638 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9637 9655
imp 9656 89
imp 9633 9657
imp 9658 89
= 9431 647
imp 9660 89
all 9661
imp 9662 89
imp 9663 9115
= 648 859
imp 9665 89
all 9666
imp 9667 89
= 1891 916
+ 598 127
* 59 9670
= 9671 17
imp 9672 89
imp 1013 9673
imp 9674 89
imp 9675 89
imp 1927 9676
imp 9677 89
imp 9678 89
imp 9476 9679
imp 9680 89
imp 9681 89
imp 9669 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9668 9696
imp 9697 89
imp 9664 9698
imp 9699 89
imp 9659 9700
imp 9628 9701
imp 7086 1429
imp 2725 1501
imp 9704 89
imp 9705 89
imp 1067 9706
imp 9707 89
imp 9708 89
imp 7092 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 7091 9723
imp 9724 89
imp 9703 9725
imp 9726 89
= 1017 649
imp 9728 89
all 9729
imp 9730 89
imp 9731 191
= 915 605
imp 9733 89
all 9734
imp 9735 89
+ 952 112
= 9737 944
= 648 1969
imp 9739 89
all 9740
imp 9741 89
+ 1974 127
= 17 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9742 9748
imp 9749 89
imp 9750 89
imp 1966 9751
imp 9752 89
imp 9753 89
imp 271 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 1395
imp 9763 89
imp 9764 89
imp 1067 9765
imp 9766 89
imp 9767 89
imp 9738 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9736 9782
imp 9783 89
imp 9732 9784
imp 9785 89
+ 7552 1
= 9787 649
imp 9788 89
all 9789
imp 9790 89
imp 9791 216
= 915 1016
imp 9793 89
all 9794
imp 9795 89
= 9737 1444
= 169 5276
imp 9798 89
all 9799
imp 9800 89
imp 9801 310
all 9802
all 9803
s 1040
* 9805 5
s 9806
= 915 9807
imp 9808 89
all 9809
imp 9810 89
* 1 9807
+ 9812 450
= 17 9813
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
imp 9811 9818
imp 9819 89
imp 9820 89
imp 9804 9821
imp 9822 89
imp 9823 89
imp 271 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9762 2001
imp 9833 89
imp 9834 89
imp 9832 9835
imp 9836 89
imp 9837 89
imp 9797 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9796 9852
imp 9853 89
imp 9792 9854
imp 9855 89
imp 9786 9856
imp 9727 9857
all 9858
= 3096 384
imp 9860 89
all 9861
imp 9862 89
imp 9863 191
= 2070 907
imp 3142 2109
imp 9866 89
imp 9867 89
imp 9865 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 8289 9882
imp 9883 89
imp 9864 9884
imp 9885 89
+ 4829 1
= 9887 384
imp 9888 89
all 9889
imp 9890 89
imp 9891 216
= 2070 1806
= 169 5424
imp 9894 89
all 9895
imp 9896 89
imp 9897 310
all 9898
all 9899
s 3115
* 9901 5
s 9902
= 915 9903
imp 9904 89
all 9905
imp 9906 89
* 1 9903
+ 9908 450
= 17 9909
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
imp 9907 9914
imp 9915 89
imp 9916 89
imp 9900 9917
imp 9918 89
imp 9919 89
imp 271 9920
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 2168
imp 9929 89
imp 9930 89
imp 9893 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 8230 9945
imp 9946 89
imp 9892 9947
imp 9948 89
imp 9886 9949
imp 3163 9950
all 9951
all 9952
spec 2194 127 2772
spec 9953 17 9954
spec 9859 5 9955
spec 9702 1 9956
mp 9603 9957 2772
mp 9393 9958 2772
subst 9568 168 112 9572 9959
mp 9525 9526 9960
intro 9961
mp 9500 2772 9962
intro 9963
gen 9964
mp 9395 9430 9965
intro 9966
dne 9967
mp 9362 2772 9968
intro 9969
gen 9970
mp 9293 9328 9971
intro 9972
dne 9973
mp 9264 2772 9974
intro 9975
gen 9976
mp 196 9230 9977
intro 9978
dne 9979
mp 9110 2772 9980
intro 9981
+ 294 1
= 9983 5
imp 9984 89
all 9985
imp 9986 89
imp 9987 1151
= 8 168
imp 9989 89
all 9990
imp 9991 89
= 1703 649
imp 4825 310
all 9994
all 9995
= 915 4831
imp 9997 89
all 9998
imp 9999 89
+ 4836 450
= 17 10001
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
imp 10000 10006
imp 10007 89
imp 10008 89
imp 9996 10009
imp 10010 89
imp 10011 89
imp 271 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 2038
imp 10021 89
imp 10022 89
imp 9993 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 9992 10037
imp 10038 89
imp 9988 10039
imp 10040 89
spec 9108 51 2772
= 9052 5
imp 10043 89
all 10044
imp 10045 89
imp 10046 1151
= 8 384
imp 10048 89
all 10049
imp 10050 89
= 1703 859
imp 9086 2038
imp 10053 89
imp 10054 89
imp 10052 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10051 10069
imp 10070 89
imp 10047 10071
imp 10072 89
spec 1242 6 2772
subst 10073 0 1 9218 10074
mp 10041 10042 10075
intro 10076
mp 9110 2772 10077
intro 10078
mp 192 9982 10079
intro 10080
dne 10081
gen 10082
intro 10083
gen 10084
mp 9113 9228 10085
mp 2200 9051 10086
intro 10087
imp 1428 89
imp 7962 89
= 17 112
imp 10091 89
= 112 1
imp 10093 89
imp 10094 8307
imp 721 10095
spec 210 17 2772
spec 10096 112 10097
= 915 5
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
= 8 450
imp 10104 89
all 10105
imp 10106 89
imp 10103 10107
spec 1246 112 2772
spec 10108 17 10109
mp 10089 10110 2772
mp 1434 10098 10111
subst 2500 17 112 2772 7973
mp 7962 2772 10113
intro 10114
mp 10092 10112 10115
imp 1957 9531
imp 1927 9544
imp 10118 89
imp 10119 89
imp 1994 10120
imp 10121 89
imp 10122 89
imp 1959 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 653 10137
imp 10138 89
imp 10117 10139
imp 10140 89
imp 1885 1429
imp 1927 1501
imp 10143 89
imp 10144 89
imp 1833 10145
imp 10146 89
imp 10147 89
imp 1892 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 1890 10162
imp 10163 89
imp 10142 10164
imp 10165 89
imp 1791 3008
imp 1833 9607
imp 10168 89
imp 10169 89
imp 1798 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 1796 10184
imp 10185 89
imp 10167 10186
imp 10187 89
+ 647 5
= 10189 450
imp 2669 3780
imp 2725 3870
imp 10192 89
imp 10193 89
imp 2701 10194
imp 10195 89
imp 10196 89
imp 2677 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 2675 10211
imp 10212 89
imp 10191 10213
imp 10214 89
= 2665 649
imp 10216 89
all 10217
imp 10218 89
imp 10219 191
= 915 598
imp 10221 89
all 10222
imp 10223 89
= 9737 809
imp 2701 9765
imp 10226 89
imp 10227 89
imp 10225 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10224 10242
imp 10243 89
imp 10220 10244
imp 10245 89
= 9431 649
imp 10247 89
all 10248
imp 10249 89
= 113 0
imp 10250 10251
= 915 859
imp 10253 89
all 10254
imp 10255 89
= 9737 916
+ 605 127
* 59 10258
= 10259 17
imp 10260 89
imp 1013 10261
imp 10262 89
imp 10263 89
imp 9762 10264
imp 10265 89
imp 10266 89
imp 9476 10267
imp 10268 89
imp 10269 89
imp 10257 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10256 10284
imp 10285 89
imp 10252 10286
imp 10287 89
imp 10246 10288
imp 10215 10289
imp 10190 10290
+ 649 17
= 10292 598
= 1017 859
imp 10294 89
all 10295
imp 10296 89
imp 10297 191
= 2665 605
imp 10299 89
all 10300
imp 10301 89
+ 916 112
= 10303 944
= 648 9451
imp 10305 89
all 10306
imp 10307 89
+ 9456 127
= 17 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10308 10314
imp 10315 89
imp 10316 89
imp 9448 10317
imp 10318 89
imp 10319 89
imp 271 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 1395
imp 10329 89
imp 10330 89
imp 1067 10331
imp 10332 89
imp 10333 89
imp 10304 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10302 10348
imp 10349 89
imp 10298 10350
imp 10351 89
= 9787 859
imp 10353 89
all 10354
imp 10355 89
imp 10356 216
= 2665 1016
imp 10358 89
all 10359
imp 10360 89
= 10303 1444
imp 10328 2001
imp 10363 89
imp 10364 89
imp 9832 10365
imp 10366 89
imp 10367 89
imp 10362 10368
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10361 10382
imp 10383 89
imp 10357 10384
imp 10385 89
imp 10352 10386
imp 3067 10387
imp 10293 10388
all 10389
+ 859 17
= 10391 605
imp 5174 1429
imp 5206 1501
imp 10394 89
imp 10395 89
imp 3142 10396
imp 10397 89
imp 10398 89
imp 5182 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 5180 10413
imp 10414 89
imp 10393 10415
imp 10416 89
= 3096 1016
imp 10418 89
all 10419
imp 10420 89
imp 10421 191
= 1017 776
imp 10423 89
all 10424
imp 10425 89
+ 1444 112
= 10427 907
= 648 9807
imp 10429 89
all 10430
imp 10431 89
+ 9812 127
= 17 10433
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
imp 10432 10438
imp 10439 89
imp 10440 89
imp 9804 10441
imp 10442 89
imp 10443 89
imp 271 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10452 1395
imp 10453 89
imp 10454 89
imp 3142 10455
imp 10456 89
imp 10457 89
imp 10428 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10426 10472
imp 10473 89
imp 10422 10474
imp 10475 89
= 9887 1016
imp 10477 89
all 10478
imp 10479 89
imp 10480 216
= 1017 952
imp 10482 89
all 10483
imp 10484 89
= 10427 1806
imp 10452 2001
imp 10487 89
imp 10488 89
imp 9928 10489
imp 10490 89
imp 10491 89
imp 10486 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10485 10506
imp 10507 89
imp 10481 10508
imp 10509 89
imp 10476 10510
imp 10417 10511
imp 10392 10512
all 10513
all 10514
= 1786 776
= 5256 127
imp 10517 89
all 10518
imp 10519 89
imp 10520 1429
= 128 809
imp 10522 89
all 10523
imp 10524 89
= 1797 1076
imp 5303 1860
imp 10527 89
imp 10528 89
imp 10526 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10525 10543
imp 10544 89
imp 10521 10545
imp 10546 89
= 5256 647
imp 10548 89
all 10549
imp 10550 89
imp 10551 191
= 1891 1076
imp 5303 1930
imp 10554 89
imp 10555 89
imp 10553 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 6383 10570
imp 10571 89
imp 10552 10572
imp 10573 89
+ 2079 1
= 10575 647
imp 10576 89
all 10577
imp 10578 89
imp 10579 216
= 648 916
imp 10581 89
all 10582
imp 10583 89
= 1891 1077
= 169 5654
imp 10586 89
all 10587
imp 10588 89
imp 10589 310
all 10590
all 10591
s 5276
* 10593 5
s 10594
= 915 10595
imp 10596 89
all 10597
imp 10598 89
* 1 10595
+ 10600 450
= 17 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 10599 10606
imp 10607 89
imp 10608 89
imp 10592 10609
imp 10610 89
imp 10611 89
imp 271 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 2004
imp 10621 89
imp 10622 89
imp 10585 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10584 10637
imp 10638 89
imp 10580 10639
imp 10640 89
imp 10574 10641
imp 10547 10642
imp 10516 10643
all 10644
all 10645
all 10646
spec 2032 127 2772
spec 10647 112 10648
spec 10515 1 10649
spec 10390 17 10650
spec 10291 5 10651
mp 2066 10652 2772
mp 10188 10653 2772
mp 10166 10654 2772
mp 10141 2772 10655
intro 10656
gen 10657
mp 2068 10116 10658
intro 10659
dne 10660
mp 2189 2772 10661
intro 10662
imp 1957 191
imp 1994 1930
imp 10665 89
imp 10666 89
imp 1959 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 653 10681
imp 10682 89
imp 10664 10683
imp 10684 89
= 1 18
= 13 51
= 1 17
= 751 112
imp 10689 89
all 10690
imp 10691 89
imp 10692 1151
= 113 112
imp 10694 89
all 10695
imp 10696 89
= 1435 598
imp 1495 1218
imp 10699 89
imp 10700 89
imp 943 10701
imp 10702 89
imp 10703 89
imp 10698 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10697 10718
imp 10719 89
imp 10693 10720
imp 10721 89
imp 10692 1429
imp 943 1504
imp 10724 89
imp 10725 89
imp 10698 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10697 10740
imp 10741 89
imp 10723 10742
imp 10743 89
= 648 127
imp 10745 89
all 10746
imp 10747 89
imp 10748 3008
= 128 127
imp 10750 89
all 10751
imp 10752 89
= 1797 605
imp 1471 9607
imp 10755 89
imp 10756 89
imp 10754 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10753 10771
imp 10772 89
imp 10749 10773
imp 10774 89
imp 10748 191
imp 1471 2960
imp 10777 89
imp 10778 89
imp 10754 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 10753 10793
imp 10794 89
imp 10776 10795
imp 10796 89
imp 10797 3040
imp 10775 10798
= 915 450
imp 10800 89
all 10801
imp 10802 89
imp 10803 1429
= 2671 450
imp 10805 89
all 10806
imp 10807 89
= 2676 776
imp 1833 9706
imp 10810 89
imp 10811 89
imp 10809 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10808 10826
imp 10827 89
imp 10804 10828
imp 10829 89
imp 10803 191
imp 1833 2728
imp 10832 89
imp 10833 89
imp 10809 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 10808 10848
imp 10849 89
imp 10831 10850
imp 10851 89
imp 10852 104
imp 10830 10853
all 10854
= 2665 112
imp 10856 89
all 10857
imp 10858 89
imp 10859 1429
= 113 598
imp 10861 89
all 10862
imp 10863 89
= 1435 809
imp 2701 1504
imp 10866 89
imp 10867 89
imp 10865 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10864 10882
imp 10883 89
imp 10860 10884
imp 10885 89
imp 10859 191
imp 2701 1529
imp 10888 89
imp 10889 89
imp 10865 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
imp 10864 10904
imp 10905 89
imp 10887 10906
imp 10907 89
imp 10908 104
imp 10886 10909
all 10910
all 10911
spec 1555 17 2772
spec 10912 17 10913
spec 10855 5 10914
spec 10799 51 10915
= 7 127
imp 10917 89
all 10918
imp 10919 89
imp 10920 3008
= 1797 127
imp 1188 9607
imp 10923 89
imp 10924 89
imp 10922 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 721 10939
imp 10940 89
imp 10921 10941
imp 10942 89
subst 10943 112 17 2772 2772
mp 10744 10916 10944
spec 2059 17 2772
mp 10722 10945 10946
refl 5
law 10948
subst 10688 5 51 10947 10949
= 250 51
imp 1951 191
imp 1885 10952
imp 9426 191
imp 9399 10954
all 10955
spec 1423 112 2772
spec 10956 168 10957
spec 10953 1 10958
= 7 647
imp 10960 89
all 10961
imp 10962 89
subst 9569 112 17 2772 9571
spec 92 168 2772
subst 10963 17 112 10964 10965
mp 2064 10959 10966
mp 2130 10967 2772
subst 243 1 0 10968 7820
add0 51
law 10970
subst 10951 0 1 10969 10971
subst 10687 51 5 10950 10972
refl 8
law 10974
subst 10686 8 51 10973 10975
imp 10963 1151
= 1891 127
imp 1927 1218
imp 10979 89
imp 10980 89
imp 1188 10981
imp 10982 89
imp 10983 89
imp 10978 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 8307 10998
imp 10999 89
imp 10977 11000
imp 11001 89
= 384 193
refl 168
law 11004
subst 11003 17 112 10964 11005
spec 2059 168 2772
subst 11002 168 384 11006 11007
subst 10685 51 8 10976 11008
mp 2189 2772 11009
intro 11010
mp 10090 10663 11011
intro 11012
dne 11013
mp 2189 2772 11014
intro 11015
= 13 0
imp 2981 191
imp 1791 11018
spec 10956 17 10957
spec 11019 5 11020
mp 1428 11021 2772
mp 1525 11022 2772
subst 10688 5 0 11023 10949
= 113 384
imp 11025 89
all 11026
imp 11027 89
imp 721 10102
imp 1791 11029
imp 108 3197
imp 9399 11031
all 11032
spec 125 384 2772
spec 11033 17 11034
spec 11030 168 11035
mp 1428 11036 2772
spec 102 17 2772
mp 11028 11037 11038
mp 2064 10959 11039
mp 2130 11040 2772
subst 243 1 0 11041 7820
add0 0
law 11043
subst 5784 0 1 11042 11044
subst 11017 0 5 11024 11045
subst 10686 8 0 11046 10975
= 1953 5
imp 11048 89
all 11049
imp 11050 89
imp 11051 1701
= 8 649
imp 11053 89
all 11054
imp 11055 89
= 1703 952
imp 1994 1761
imp 11058 89
imp 11059 89
imp 11057 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11056 11074
imp 11075 89
imp 11052 11076
imp 11077 89
imp 11051 11078
spec 1784 384 2772
spec 11079 168 11080
= 1953 6
imp 11082 89
all 11083
imp 11084 89
imp 10102 11085
spec 175 384 2772
spec 11086 17 11087
mp 1428 11088 2772
mp 2135 11081 11089
subst 10685 0 8 11047 11090
mp 2189 2772 11091
intro 11092
mp 10089 11016 11093
intro 11094
dne 11095
intro 11096
intro 11097
gen 11098
gen 11099
gen 11100
gen 11101
mp 2195 10088 11102
intro 11103
spec 903 1 2772
= 169 17
imp 11106 89
all 11107
imp 11108 89
imp 11109 1151
= 25 17
imp 11111 89
all 11112
imp 11113 89
= 905 450
imp 979 1218
imp 11116 89
imp 11117 89
imp 1728 11118
imp 11119 89
imp 11120 89
imp 11115 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11114 11135
imp 11136 89
imp 11110 11137
imp 11138 89
* 52 51
= 11140 1
+ 5 0
= 11142 5
+ 17 0
= 11144 17
= 1213 5
imp 11146 10722
imp 1271 11147
imp 1369 11148
imp 1369 11149
imp 11145 11150
+ 112 0
= 11152 112
imp 986 2538
imp 11154 89
imp 11155 89
imp 271 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
= 648 988
imp 11165 89
all 11166
imp 11167 89
+ 993 127
= 17 11169
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 11168 11174
imp 11175 89
imp 11176 89
imp 986 11177
imp 11178 89
imp 11179 89
imp 271 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 10748 1151
imp 1857 1218
imp 11190 89
imp 11191 89
imp 1471 11192
imp 11193 89
imp 11194 89
imp 10754 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 10753 11209
imp 11210 89
imp 11189 11211
imp 11212 89
imp 1214 11213
imp 1271 11214
imp 11188 11215
imp 11164 11216
imp 11153 11217
all 11218
+ 127 0
= 11220 127
imp 10803 1151
imp 2725 1218
imp 11223 89
imp 11224 89
imp 1833 11225
imp 11226 89
imp 11227 89
imp 10809 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 10808 11242
imp 11243 89
imp 11222 11244
imp 11245 89
imp 1214 11246
imp 1271 11247
imp 1752 11248
imp 1188 11249
imp 11221 11250
all 11251
all 11252
= 2665 598
imp 11254 89
all 11255
imp 11256 89
imp 11257 1151
= 1024 598
imp 11259 89
all 11260
imp 11261 89
= 1029 809
imp 1104 1218
imp 11264 89
imp 11265 89
imp 2701 11266
imp 11267 89
imp 11268 89
imp 11263 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 11262 11283
imp 11284 89
imp 11258 11285
imp 11286 89
imp 1214 11287
imp 1013 11288
imp 979 11289
imp 1728 11290
imp 11115 11291
all 11292
all 11293
all 11294
= 1017 605
imp 11296 89
all 11297
imp 11298 89
imp 11299 1022
= 5176 605
imp 11301 89
all 11302
imp 11303 89
= 5181 944
imp 5206 1110
imp 11306 89
imp 11307 89
imp 1067 11308
imp 11309 89
imp 11310 89
imp 11305 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11304 11325
imp 11326 89
imp 11300 11327
imp 11328 89
imp 1015 11329
imp 1013 11330
imp 1495 11331
imp 943 11332
imp 10698 11333
all 11334
all 11335
all 11336
all 11337
= 3096 598
imp 11339 89
all 11340
imp 11341 89
imp 11342 1022
= 1024 776
imp 11344 89
all 11345
imp 11346 89
= 1029 907
imp 3142 1113
imp 11349 89
imp 11350 89
imp 11348 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11347 11365
imp 11366 89
imp 11343 11367
imp 11368 89
imp 1015 11369
imp 1013 11370
imp 979 11371
imp 1471 11372
imp 9270 11373
all 11374
all 11375
all 11376
all 11377
all 11378
spec 1145 5 2772
spec 11379 5 11380
spec 11338 51 11381
spec 11295 0 11382
spec 11253 1 11383
spec 11219 1 11384
spec 11151 51 11385
add0 5
law 11387
mp 11143 11386 11388
mp 858 11389 2772
mp 858 11390 2772
mp 325 11391 2772
* 5 51
* 11393 51
= 11394 1
spec 53 1 2772
= 11394 52
refl 11140
law 11398
subst 11397 52 1 11396 11399
subst 11395 52 1 11396 11400
mp 11141 11392 11401
mp 11139 2772 11402
intro 11403
gen 11404
mp 902 11105 11405
intro 11406
dne 11407
gen 11408
mp 2060 11104 11409
intro 11410
imp 951 7903
imp 11412 89
imp 11413 89
imp 271 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
spec 903 127 2772
imp 10250 9531
imp 9762 9544
imp 11427 89
imp 11428 89
imp 9476 11429
imp 11430 89
imp 11431 89
imp 10257 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 10256 11446
imp 11447 89
imp 11426 11448
imp 11449 89
+ 112 17
= 11451 0
imp 10356 11452
+ 605 598
* 59 11454
= 11455 17
imp 11456 89
imp 1013 11457
imp 11458 89
imp 11459 89
imp 10328 11460
imp 11461 89
imp 11462 89
imp 9832 11463
imp 11464 89
imp 11465 89
imp 10362 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 10361 11480
imp 11481 89
imp 11453 11482
imp 11483 89
imp 10480 9150
+ 776 605
* 59 11486
= 11487 17
imp 11488 89
imp 1013 11489
imp 11490 89
imp 11491 89
imp 10452 11492
imp 11493 89
imp 11494 89
imp 9928 11495
imp 11496 89
imp 11497 89
imp 10486 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 10485 11512
imp 11513 89
imp 11485 11514
imp 11515 89
* 649 1
* 987 11517
* 11518 1703
* 1016 17
= 11519 11520
* 952 112
s 11522
+ 11523 1
= 11524 4831
imp 11525 89
all 11526
imp 11527 89
+ 4836 11522
= 17 11529
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
imp 11528 11534
imp 11535 89
imp 11536 89
imp 9996 11537
imp 11538 89
imp 11539 89
imp 271 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
* 916 127
s 11549
+ 11550 1
= 11551 2081
imp 11552 89
all 11553
imp 11554 89
+ 2086 11549
= 17 11556
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
imp 11555 11561
imp 11562 89
imp 11563 89
imp 2078 11564
imp 11565 89
imp 11566 89
imp 271 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
* 1444 450
s 11576
+ 11577 1
= 11578 1902
imp 11579 89
all 11580
imp 11581 89
+ 1907 11576
= 17 11583
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 11582 11588
imp 11589 89
imp 11590 89
imp 1899 11591
imp 11592 89
imp 11593 89
imp 271 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
+ 859 649
= 11603 1016
+ 1016 859
= 11605 952
* 1806 598
s 11607
+ 11608 1
= 11609 1969
imp 11610 89
all 11611
imp 11612 89
+ 1974 11607
= 17 11614
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
imp 11613 11619
imp 11620 89
imp 11621 89
imp 1966 11622
imp 11623 89
imp 11624 89
imp 271 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 2078 4916
imp 11634 89
imp 11635 89
imp 271 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
* 11520 1
* 11645 1995
= 11646 11522
= 10575 952
imp 11648 89
all 11649
imp 11650 89
= 1995 0
imp 11651 11652
= 3096 916
imp 11654 89
all 11655
imp 11656 89
+ 1806 112
= 11658 1077
= 648 9903
imp 11660 89
all 11661
imp 11662 89
+ 9908 127
= 17 11664
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
imp 11663 11669
imp 11670 89
imp 11671 89
imp 9900 11672
imp 11673 89
imp 11674 89
imp 271 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
+ 809 776
* 59 11684
= 11685 17
imp 11686 89
imp 1013 11687
imp 11688 89
imp 11689 89
imp 11683 11690
imp 11691 89
imp 11692 89
imp 10620 11693
imp 11694 89
imp 11695 89
imp 11659 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 11657 11710
imp 11711 89
imp 11653 11712
imp 11713 89
imp 11647 11714
imp 11644 11715
imp 11602 11716
imp 11633 11717
imp 11606 11718
+ 952 1016
= 11720 916
* 1077 605
s 11722
+ 11723 1
= 11724 9451
imp 11725 89
all 11726
imp 11727 89
+ 9456 11722
= 17 11729
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
imp 11728 11734
imp 11735 89
imp 11736 89
imp 9448 11737
imp 11738 89
imp 11739 89
imp 271 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
all 11746
imp 11747 89
imp 1899 4976
imp 11749 89
imp 11750 89
imp 271 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
= 9539 11549
+ 1900 1
= 11761 916
imp 11762 89
all 11763
imp 11764 89
= 9538 0
imp 11765 11766
= 5256 1444
imp 11768 89
all 11769
imp 11770 89
+ 1077 112
= 11772 1040
s 3945
= 169 11774
imp 11775 89
all 11776
imp 11777 89
imp 11778 310
all 11779
all 11780
s 5424
* 11782 5
s 11783
= 915 11784
imp 11785 89
all 11786
imp 11787 89
* 1 11784
+ 11789 450
= 17 11790
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
imp 11788 11795
imp 11796 89
imp 11797 89
imp 11781 11798
imp 11799 89
imp 11800 89
imp 271 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
= 648 10595
imp 11810 89
all 11811
imp 11812 89
+ 10600 127
= 17 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11813 11819
imp 11820 89
imp 11821 89
imp 10592 11822
imp 11823 89
imp 11824 89
imp 271 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
+ 944 809
* 59 11834
= 11835 17
imp 11836 89
imp 1013 11837
imp 11838 89
imp 11839 89
imp 11833 11840
imp 11841 89
imp 11842 89
imp 11809 11843
imp 11844 89
imp 11845 89
imp 11773 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11771 11860
imp 11861 89
imp 11767 11862
imp 11863 89
imp 11760 11864
imp 11759 11865
imp 9762 11866
imp 11748 11867
imp 11721 11868
all 11869
+ 916 952
= 11871 1444
= 751 1969
imp 11873 89
all 11874
imp 11875 89
+ 1974 112
= 17 11877
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
imp 11876 11882
imp 11883 89
imp 11884 89
imp 1966 11885
imp 11886 89
imp 11887 89
imp 271 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
+ 1967 1
= 11897 1444
imp 11898 89
all 11899
imp 11900 89
= 11454 0
imp 11901 11902
= 5404 1806
imp 11904 89
all 11905
imp 11906 89
+ 1040 112
= 11908 3115
s 4157
= 169 11910
imp 11911 89
all 11912
imp 11913 89
imp 11914 310
all 11915
all 11916
s 5654
* 11918 5
s 11919
= 915 11920
imp 11921 89
all 11922
imp 11923 89
* 1 11920
+ 11925 450
= 17 11926
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 11924 11931
imp 11932 89
imp 11933 89
imp 11917 11934
imp 11935 89
imp 11936 89
imp 271 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
= 648 11784
imp 11946 89
all 11947
imp 11948 89
+ 11789 127
= 17 11950
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
imp 11949 11955
imp 11956 89
imp 11957 89
imp 11781 11958
imp 11959 89
imp 11960 89
imp 271 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
+ 907 944
* 59 11970
= 11971 17
imp 11972 89
imp 1013 11973
imp 11974 89
imp 11975 89
imp 11969 11976
imp 11977 89
imp 11978 89
imp 11945 11979
imp 11980 89
imp 11981 89
imp 11909 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
imp 11907 11996
imp 11997 89
imp 11903 11998
imp 11999 89
imp 11456 12000
imp 11896 12001
imp 10328 12002
imp 9832 12003
imp 11872 12004
all 12005
all 12006
+ 9449 1
= 12008 1806
imp 12009 89
all 12010
imp 12011 89
= 11486 0
imp 12012 12013
= 5634 1077
imp 12015 89
all 12016
imp 12017 89
+ 3115 112
= 12019 5276
s 4399
= 169 12021
imp 12022 89
all 12023
imp 12024 89
imp 12025 310
all 12026
all 12027
s 11774
* 12029 5
s 12030
= 915 12031
imp 12032 89
all 12033
imp 12034 89
* 1 12031
+ 12036 450
= 17 12037
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
imp 12035 12042
imp 12043 89
imp 12044 89
imp 12028 12045
imp 12046 89
imp 12047 89
imp 271 12048
imp 12049 89
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
= 648 11920
imp 12057 89
all 12058
imp 12059 89
+ 11925 127
= 17 12061
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
imp 12060 12066
imp 12067 89
imp 12068 89
imp 11917 12069
imp 12070 89
imp 12071 89
imp 271 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
+ 1076 907
* 59 12081
= 12082 17
imp 12083 89
imp 1013 12084
imp 12085 89
imp 12086 89
imp 12080 12087
imp 12088 89
imp 12089 89
imp 12056 12090
imp 12091 89
imp 12092 89
imp 12020 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 12018 12107
imp 12108 89
imp 12014 12109
imp 12110 89
imp 11488 12111
imp 1013 12112
imp 10452 12113
imp 9928 12114
imp 10486 12115
all 12116
all 12117
all 12118
+ 9805 1
= 12120 1077
imp 12121 89
all 12122
imp 12123 89
imp 12124 1022
+ 1077 1
= 12126 1040
imp 12127 89
all 12128
imp 12129 89
+ 5276 112
= 12131 5424
s 4604
= 169 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 310
all 12138
all 12139
s 11910
* 12141 5
s 12142
= 915 12143
imp 12144 89
all 12145
imp 12146 89
* 1 12143
+ 12148 450
= 17 12149
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
imp 12147 12154
imp 12155 89
imp 12156 89
imp 12140 12157
imp 12158 89
imp 12159 89
imp 271 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
= 648 12031
imp 12169 89
all 12170
imp 12171 89
+ 12036 127
= 17 12173
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 12172 12178
imp 12179 89
imp 12180 89
imp 12028 12181
imp 12182 89
imp 12183 89
imp 271 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 12192 1110
imp 12193 89
imp 12194 89
imp 12168 12195
imp 12196 89
imp 12197 89
imp 12132 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 12130 12212
imp 12213 89
imp 12125 12214
imp 12215 89
imp 1015 12216
imp 1013 12217
imp 11683 12218
imp 10620 12219
imp 11659 12220
all 12221
all 12222
all 12223
all 12224
= 905 1040
+ 9901 1
= 12227 598
imp 12228 89
all 12229
imp 12230 89
imp 12231 1022
= 1024 3115
imp 12233 89
all 12234
imp 12235 89
= 1029 5654
v n22
s 12238
= 169 12239
imp 12240 89
all 12241
imp 12242 89
imp 12243 310
all 12244
all 12245
s 12021
* 12247 5
s 12248
= 915 12249
imp 12250 89
all 12251
imp 12252 89
* 1 12249
+ 12254 450
= 17 12255
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
imp 12253 12260
imp 12261 89
imp 12262 89
imp 12246 12263
imp 12264 89
imp 12265 89
imp 271 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 12274 1113
imp 12275 89
imp 12276 89
imp 12237 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12236 12291
imp 12292 89
imp 12232 12293
imp 12294 89
imp 1015 12295
imp 1013 12296
imp 979 12297
imp 11809 12298
imp 12226 12299
all 12300
all 12301
all 12302
all 12303
all 12304
spec 1145 1016 2772
spec 12305 859 12306
spec 12225 1703 12307
spec 12119 649 12308
spec 12007 11520 12309
spec 11870 987 12310
spec 11719 11517 12311
= 11605 1
+ 859 450
s 12314
+ 1016 598
s 12316
= 12317 193
refl 12315
law 12319
subst 12318 12314 605 2772 12320
+ 450 598
+ 51 12322
+ 51 12323
= 1 12317
= 12317 1
+ 12323 51
+ 598 605
+ 51 12328
+ 12329 51
= 12330 1
+ 12322 51
+ 51 12332
+ 12328 51
+ 51 12334
= 12335 250
= 12334 1
+ 51 598
+ 450 12338
+ 598 250
+ 51 1024
= 12340 12341
+ 605 8
+ 5 5176
= 12343 12344
all 12345
spec 34 450 2772
spec 12346 51 12347
spec 12342 598 12348
+ 598 51
+ 450 12350
+ 605 51
+ 598 12352
= 12353 1024
spec 8914 51 8915
refl 12351
law 12356
subst 12354 12350 12338 12355 12357
+ 12328 1
+ 598 5176
= 12359 12360
+ 605 5
+ 12362 1
= 12363 12343
all 12364
spec 23 450 2772
spec 12365 598 12366
spec 12361 51 12367
subst 12337 12351 12339 12358 12368
subst 12337 12339 12323 12349 12369
refl 12333
law 12371
subst 12336 12332 12323 12370 12372
+ 12329 1
+ 51 12359
= 12374 12375
+ 51 5
+ 12377 1
+ 51 8
= 12378 12379
all 12380
spec 23 51 2772
spec 12381 12322 12382
spec 12376 51 12383
subst 12331 12333 12324 12373 12384
s 12323
= 1 12330
+ 12323 0
s 12388
+ 12329 0
s 12390
= 12391 193
add0 12323
law 12393
refl 12389
law 12395
subst 12392 12388 12323 12394 12396
addS 12323 0
law 12398
subst 12331 12389 12386 12397 12399
refl 12327
law 12401
subst 12387 12327 12386 12400 12402
= 12316 1
+ 12338 450
+ 51 605
+ 12406 598
= 12407 1
+ 51 9538
+ 51 11454
= 12410 250
spec 8914 450 8915
refl 12409
law 12413
subst 12411 9538 12322 12412 12414
+ 12406 1
+ 51 5176
= 12416 12417
spec 12381 598 12382
spec 12418 450 12419
subst 12408 12409 12323 12415 12420
= 12316 8787
= 1016 1
= 1 12352
= 12352 1
+ 598 0
s 12426
+ 605 0
s 12428
= 12429 193
add0 598
law 12431
refl 12427
law 12433
subst 12430 12426 598 12432 12434
addS 598 0
law 12436
subst 12425 12427 859 12435 12437
refl 12350
law 12439
subst 12424 12350 859 12438 12440
subst 12423 12350 12338 12355 12441
refl 12314
law 12443
subst 12422 859 12338 12442 12444
subst 12404 12405 12323 12421 12445
subst 12318 12314 12323 12446 12320
subst 12326 12386 12327 12403 12447
subst 12326 12327 12324 12385 12448
subst 12325 12315 12324 12449 12320
+ 51 450
+ 12338 12451
+ 12406 12338
= 12453 1
+ 598 12451
+ 51 12455
+ 605 12338
+ 51 12457
= 12458 250
= 12457 1
+ 605 250
= 12461 12417
spec 8969 51 8970
spec 12462 450 12463
subst 12460 12409 12323 12415 12464
refl 12456
law 12466
subst 12459 12455 12323 12465 12467
spec 12418 12451 12419
subst 12454 12456 12324 12468 12469
+ 12338 649
+ 12406 859
= 12472 12416
= 859 1
+ 450 51
spec 8788 51 8789
= 1 12350
= 12350 1
+ 450 0
s 12479
= 12427 193
add0 450
law 12482
refl 12480
law 12484
subst 12481 12479 450 12483 12485
addS 450 0
law 12487
subst 12478 12480 649 12486 12488
refl 12475
law 12490
subst 12477 12475 649 12489 12491
subst 12474 12475 12451 12476 12492
refl 12471
law 12494
subst 12473 649 12451 12493 12495
+ 1 859
= 11605 12497
refl 11603
law 12499
subst 12498 859 12338 12442 12500
subst 12313 12471 12452 12496 12501
subst 12313 12452 12324 12470 12502
subst 12313 12324 12315 12450 12503
subst 12313 12315 1016 12321 12504
mp 11604 12312 12505
= 751 1808
imp 12507 89
all 12508
imp 12509 89
+ 1813 112
= 17 12511
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 12510 12516
imp 12517 89
imp 12518 89
imp 1805 12519
imp 12520 89
imp 12521 89
imp 271 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
* 1806 112
s 12531
+ 12532 1
= 12533 1969
imp 12534 89
all 12535
imp 12536 89
+ 1974 12531
= 17 12538
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 12537 12543
imp 12544 89
imp 12545 89
imp 1966 12546
imp 12547 89
imp 12548 89
imp 271 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 12530 12557
spec 899 605 2772
spec 12558 17 12559
mp 1471 12560 2772
mp 11602 12506 12561
= 751 1446
imp 12563 89
all 12564
imp 12565 89
+ 1451 112
= 17 12567
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
imp 12566 12572
imp 12573 89
imp 12574 89
imp 1443 12575
imp 12576 89
imp 12577 89
imp 271 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
* 1444 112
s 12587
+ 12588 1
= 12589 1902
imp 12590 89
all 12591
imp 12592 89
+ 1907 12587
= 17 12594
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
imp 12593 12599
imp 12600 89
imp 12601 89
imp 1899 12602
imp 12603 89
imp 12604 89
imp 271 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
imp 12586 12613
spec 899 598 2772
spec 12614 5 12615
mp 1495 12616 2772
mp 11575 12562 12617
imp 914 8026
imp 12619 89
imp 12620 89
imp 271 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
* 916 112
s 12630
+ 12631 1
= 12632 2081
imp 12633 89
all 12634
imp 12635 89
+ 2086 12630
= 17 12637
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 12636 12642
imp 12643 89
imp 12644 89
imp 2078 12645
imp 12646 89
imp 12647 89
imp 271 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 12629 12656
spec 899 450 2772
spec 12657 1 12658
mp 11422 12659 2772
mp 11548 12618 12660
* 11520 987
* 12662 1995
= 12663 1
* 5 11517
* 12665 127
* 859 12666
* 987 1
* 12668 112
* 649 12669
+ 12667 12670
* 17 987
* 12672 450
* 1016 12673
* 11520 5
* 12675 127
* 859 12676
+ 12674 12677
= 12678 1
* 859 17
+ 12680 8101
* 1016 112
+ 12682 8468
* 193 112
= 12683 12684
= 1 776
= 1 12316
subst 12687 12314 605 2772 12444
refl 605
law 12689
subst 12686 605 12314 12688 12690
= 12683 1
* 17 450
+ 12693 7964
+ 17 12694
+ 17 12695
* 12315 17
* 12317 112
= 1 12698
= 12698 1
* 12324 17
+ 51 12329
* 12702 112
= 12703 1
* 12323 17
+ 6067 12705
* 12329 112
+ 3230 12707
= 12708 1
+ 17 12705
+ 112 12707
= 12711 113
= 12707 1
* 12322 17
+ 6067 12714
* 12328 112
+ 3230 12716
= 12717 1
+ 17 12714
+ 112 12716
= 12720 113
= 12716 1
* 450 17
* 598 17
+ 12723 12724
* 598 112
+ 12726 8624
= 12727 1
+ 12693 12724
+ 2550 8624
+ 2550 1
= 12730 12731
= 2984 4795
spec 66 598 2772
spec 12733 17 12734
refl 12729
law 12736
subst 12732 12724 7964 12735 12737
+ 1 8624
= 12727 12739
= 2479 3648
spec 66 450 2772
spec 12741 17 12742
refl 12725
law 12744
subst 12740 12723 12693 12743 12745
subst 12728 12729 12694 12738 12746
* 12328 1
+ 2479 2984
= 12748 12749
* 12362 1
+ 2984 59
= 12751 12752
all 12753
spec 80 450 2772
spec 12754 598 12755
spec 12750 17 12756
subst 12722 12725 12694 12747 12757
refl 12719
law 12759
subst 12721 12714 12694 12758 12760
+ 1 12716
= 12717 12762
spec 56 17 2772
refl 12715
law 12765
subst 12763 6067 17 12764 12766
subst 12718 12719 12695 12761 12767
* 12329 1
+ 55 12748
= 12769 12770
* 12377 1
+ 55 59
= 12772 12773
all 12774
spec 80 51 2772
spec 12775 12322 12776
spec 12771 17 12777
subst 12713 12715 12695 12768 12778
refl 12710
law 12780
subst 12712 12705 12695 12779 12781
+ 1 12707
= 12708 12783
refl 12706
law 12785
subst 12784 6067 17 12764 12786
subst 12709 12710 12696 12782 12787
* 12702 1
+ 55 12769
= 12789 12790
spec 12775 12323 12776
spec 12791 17 12792
subst 12704 12706 12696 12788 12793
= 12698 2275
refl 12697
law 12796
subst 12795 12315 12324 12449 12797
subst 12700 12701 12696 12794 12798
subst 12699 12697 12696 12799 12797
+ 17 7964
+ 17 12693
+ 12801 12802
+ 112 7655
+ 112 2550
+ 12804 12805
= 12806 1
+ 7964 12802
+ 17 12808
+ 7655 12805
+ 112 12810
= 12811 113
= 12810 1
+ 7964 12693
+ 17 12814
+ 7655 2550
+ 112 12816
= 12817 113
+ 7655 1
+ 1 7655
= 12819 12820
spec 15 7964 2772
spec 12821 12693 12822
refl 12815
law 12824
subst 12818 12814 12694 12823 12825
+ 7655 113
+ 112 12819
= 12827 12828
+ 8889 8
+ 5 8896
= 12830 12831
all 12832
spec 34 7964 2772
spec 12833 17 12834
spec 12829 12693 12835
subst 12813 12815 12695 12826 12836
refl 12809
law 12838
subst 12812 12808 12695 12837 12839
+ 12804 1
= 12841 12828
+ 127 5
+ 12843 1
+ 127 8
= 12844 12845
all 12846
spec 23 17 2772
spec 12847 7964 12848
spec 12842 12802 12849
subst 12807 12809 12696 12840 12850
+ 12801 8101
+ 12804 8468
= 12853 12841
= 8468 1
* 12451 17
* 12338 112
= 12857 1
+ 6067 12723
+ 3230 12726
= 12860 1
+ 17 12723
+ 112 12726
= 12863 113
refl 12862
law 12865
subst 12864 12723 12693 12743 12866
+ 1 12726
= 12860 12868
refl 12859
law 12870
subst 12869 6067 17 12764 12871
subst 12861 12862 12802 12867 12872
* 12338 1
+ 55 2479
= 12874 12875
spec 12775 450 12776
spec 12876 17 12877
subst 12858 12859 12802 12873 12878
= 8468 2275
refl 8101
law 12881
subst 12880 649 12451 12493 12882
subst 12855 12856 12802 12879 12883
refl 12852
law 12885
subst 12854 8101 12802 12884 12886
+ 1 8468
= 12683 12888
= 12682 1
* 12338 17
* 12406 112
= 12892 1
+ 6067 12724
+ 3230 8624
= 12895 1
+ 17 12724
+ 112 8624
= 12898 113
refl 12897
law 12900
subst 12899 12724 7964 12735 12901
= 12895 12739
refl 12894
law 12904
subst 12903 6067 17 12764 12905
subst 12896 12897 12801 12902 12906
* 12406 1
+ 55 2984
= 12908 12909
spec 12775 598 12776
spec 12910 17 12911
subst 12893 12894 12801 12907 12912
= 12682 2275
refl 12680
law 12915
subst 12914 859 12338 12442 12916
subst 12890 12891 12801 12913 12917
refl 12681
law 12919
subst 12889 12680 12801 12918 12920
subst 12692 12852 12803 12887 12921
subst 12692 12803 12696 12851 12922
subst 12692 12696 12697 12800 12923
subst 12685 12314 605 12691 12924
* 1016 1
+ 12926 12677
= 12927 12683
= 1 12673
+ 598 649
= 12930 605
imp 5174 1022
imp 3142 11308
imp 12933 89
imp 12934 89
imp 5182 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 5180 12949
imp 12950 89
imp 12932 12951
imp 12952 89
= 450 0
imp 5260 12954
* 59 809
= 12956 17
imp 12957 89
imp 1013 12958
imp 12959 89
imp 12960 89
imp 5327 12961
imp 12962 89
imp 12963 89
imp 5303 12964
imp 12965 89
imp 12966 89
imp 5268 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 5266 12981
imp 12982 89
imp 12955 12983
imp 12984 89
+ 605 859
= 12986 776
= 2665 1808
imp 12988 89
all 12989
imp 12990 89
+ 1813 598
= 17 12992
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
imp 12991 12997
imp 12998 89
imp 12999 89
imp 1805 13000
imp 13001 89
imp 13002 89
imp 271 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
* 70 450
= 13012 112
imp 11644 13013
imp 1471 13014
imp 13011 13015
imp 12987 13016
imp 12985 13017
= 598 0
imp 5408 13019
* 59 944
= 13021 17
imp 13022 89
imp 1013 13023
imp 13024 89
imp 13025 89
imp 5475 13026
imp 13027 89
imp 13028 89
imp 5451 13029
imp 13030 89
imp 13031 89
imp 5416 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 5414 13046
imp 13047 89
imp 13020 13048
imp 13049 89
+ 776 1016
= 13051 809
= 1017 1079
imp 13053 89
all 13054
imp 13055 89
+ 1084 605
= 17 13057
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 13056 13062
imp 13063 89
imp 13064 89
imp 1075 13065
imp 13066 89
imp 13067 89
imp 271 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
= 3010 127
imp 11759 13077
imp 2725 13078
imp 13076 13079
imp 13052 13080
imp 13050 13081
all 13082
= 605 0
imp 5638 13084
* 59 907
= 13086 17
imp 13087 89
imp 1013 13088
imp 13089 89
imp 13090 89
imp 5705 13091
imp 13092 89
imp 13093 89
imp 5681 13094
imp 13095 89
imp 13096 89
imp 5646 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 5644 13111
imp 13112 89
imp 13085 13113
imp 13114 89
+ 809 952
= 13116 944
imp 11896 3866
imp 1104 13118
imp 1067 13119
imp 13117 13120
imp 13115 13121
all 13122
all 13123
= 12126 907
imp 13125 89
all 13126
imp 13127 89
= 776 0
imp 13128 13129
+ 907 1
= 13131 1076
imp 13132 89
all 13133
imp 13134 89
+ 1068 112
= 13136 1031
= 169 4399
imp 13138 89
all 13139
imp 13140 89
imp 13141 310
all 13142
all 13143
* 11774 5
s 13145
= 915 13146
imp 13147 89
all 13148
imp 13149 89
* 1 13146
+ 13151 450
= 17 13152
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
imp 13150 13157
imp 13158 89
imp 13159 89
imp 13144 13160
imp 13161 89
imp 13162 89
imp 271 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
= 648 5656
imp 13172 89
all 13173
imp 13174 89
+ 5661 127
= 17 13176
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
imp 13175 13181
imp 13182 89
imp 13183 89
imp 5653 13184
imp 13185 89
imp 13186 89
imp 271 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
* 59 1076
= 13196 17
imp 13197 89
imp 1013 13198
imp 13199 89
imp 13200 89
imp 13195 13201
imp 13202 89
imp 13203 89
imp 13171 13204
imp 13205 89
imp 13206 89
imp 13137 13207
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13135 13221
imp 13222 89
imp 13130 13223
imp 13224 89
imp 1013 1106
imp 5206 13226
imp 3142 13227
imp 5182 13228
imp 13225 13229
all 13230
all 13231
all 13232
+ 1040 1
= 13234 1076
imp 13235 89
all 13236
imp 13237 89
imp 13238 1022
+ 1076 1
= 13240 1039
imp 13241 89
all 13242
imp 13243 89
+ 1031 112
= 13245 3107
= 169 4604
imp 13247 89
all 13248
imp 13249 89
imp 13250 310
all 13251
all 13252
* 11910 5
s 13254
= 915 13255
imp 13256 89
all 13257
imp 13258 89
* 1 13255
+ 13260 450
= 17 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13259 13266
imp 13267 89
imp 13268 89
imp 13253 13269
imp 13270 89
imp 13271 89
imp 271 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
= 648 13146
imp 13281 89
all 13282
imp 13283 89
+ 13151 127
= 17 13285
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
imp 13284 13290
imp 13291 89
imp 13292 89
imp 13144 13293
imp 13294 89
imp 13295 89
imp 271 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13304 1110
imp 13305 89
imp 13306 89
imp 13280 13307
imp 13308 89
imp 13309 89
imp 13246 13310
imp 13311 89
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13244 13324
imp 13325 89
imp 13239 13326
imp 13327 89
imp 5327 1375
imp 5303 13329
imp 5268 13330
imp 13328 13331
all 13332
all 13333
all 13334
all 13335
+ 3115 1
= 13337 598
imp 13338 89
all 13339
imp 13340 89
imp 13341 1022
= 1024 1068
imp 13343 89
all 13344
imp 13345 89
= 1029 3586
= 169 12238
imp 13348 89
all 13349
imp 13350 89
imp 13351 310
all 13352
all 13353
* 12021 5
s 13355
= 915 13356
imp 13357 89
all 13358
imp 13359 89
* 1 13356
+ 13361 450
= 17 13362
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 13360 13367
imp 13368 89
imp 13369 89
imp 13354 13370
imp 13371 89
imp 13372 89
imp 271 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 1113
imp 13382 89
imp 13383 89
imp 13347 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 13346 13398
imp 13399 89
imp 13342 13400
imp 13401 89
= 905 1039
imp 5451 1376
imp 13403 13404
imp 13402 13405
all 13406
all 13407
all 13408
all 13409
all 13410
spec 1385 605 2772
spec 13411 598 13412
spec 13336 127 13413
spec 13233 649 13414
spec 13124 17 13415
spec 13083 5 13416
spec 13018 11517 13417
mp 12953 13418 2772
= 12986 1
subst 12687 12314 12323 12446 12444
= 12986 5176
refl 12930
law 13423
subst 13422 649 12451 12493 13424
subst 13420 12455 12323 12465 13425
subst 13420 12323 12314 13421 13426
subst 13420 12314 605 2772 13427
mp 12931 13419 13428
mp 1471 13429 2772
mp 1495 13430 2772
mp 11548 13431 12660
refl 12666
law 13433
subst 12929 12666 17 13432 13434
* 859 1
+ 12682 13436
= 13437 12683
= 1 12676
= 12314 605
imp 10421 3780
imp 10452 3870
imp 13442 89
imp 13443 89
imp 3142 13444
imp 13445 89
imp 13446 89
imp 10428 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
imp 10426 13461
imp 13462 89
imp 13441 13463
imp 13464 89
= 5256 952
imp 13466 89
all 13467
imp 13468 89
imp 13469 1022
= 3096 809
imp 13471 89
all 13472
imp 13473 89
= 11658 1076
imp 11683 1110
imp 13476 89
imp 13477 89
imp 5303 13478
imp 13479 89
imp 13480 89
imp 13475 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13474 13495
imp 13496 89
imp 13470 13497
imp 13498 89
= 12316 776
* 11645 127
= 13501 112
imp 12629 13502
imp 11602 13503
imp 13011 13504
imp 13500 13505
imp 13499 13506
= 5404 916
imp 13508 89
all 13509
imp 13510 89
imp 13511 12954
= 5256 944
imp 13513 89
all 13514
imp 13515 89
= 11772 1039
imp 11833 12961
imp 13518 89
imp 13519 89
imp 5451 13520
imp 13521 89
imp 13522 89
imp 13517 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
imp 13516 13537
imp 13538 89
imp 13512 13539
imp 13540 89
+ 952 605
= 13542 809
= 1496 127
imp 12586 13544
imp 9762 13545
imp 13076 13546
imp 13543 13547
imp 13541 13548
all 13549
= 5634 1444
imp 13551 89
all 13552
imp 13553 89
imp 13554 13019
= 5404 907
imp 13556 89
all 13557
imp 13558 89
= 11908 1068
imp 11969 13026
imp 13561 89
imp 13562 89
imp 5681 13563
imp 13564 89
imp 13565 89
imp 13560 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13559 13580
imp 13581 89
imp 13555 13582
imp 13583 89
+ 916 776
= 13585 944
imp 12530 3011
imp 10328 13587
imp 1067 13588
imp 13586 13589
imp 13584 13590
all 13591
all 13592
= 12126 1806
imp 13594 89
all 13595
imp 13596 89
imp 13597 13084
= 5634 1076
imp 13599 89
all 13600
imp 13601 89
= 12019 1031
imp 12080 13091
imp 13604 89
imp 13605 89
imp 13171 13606
imp 13607 89
imp 13608 89
imp 13603 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13602 13623
imp 13624 89
imp 13598 13625
imp 13626 89
imp 1013 3866
imp 10452 13628
imp 3142 13629
imp 10428 13630
imp 13627 13631
all 13632
all 13633
all 13634
= 13234 1077
imp 13636 89
all 13637
imp 13638 89
imp 13639 1022
= 12126 1039
imp 13641 89
all 13642
imp 13643 89
= 12131 3107
imp 13280 12195
imp 13646 89
imp 13647 89
imp 13645 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13644 13662
imp 13663 89
imp 13640 13664
imp 13665 89
imp 11683 1375
imp 5303 13667
imp 13475 13668
imp 13666 13669
all 13670
all 13671
all 13672
all 13673
spec 13411 859 13412
spec 13674 112 13675
spec 13635 450 13676
spec 13593 17 13677
spec 13550 987 13678
spec 13507 1 13679
mp 13465 13680 2772
mp 13440 13681 2772
mp 1471 13682 2772
mp 11575 13683 12617
mp 11422 13684 2772
refl 12669
law 13686
subst 13439 12669 17 13685 13687
subst 13438 17 12669 13688 12920
subst 12928 17 12666 13435 13689
subst 12679 12681 11520 12925 13690
* 1 2338
* 5 1665
* 1 13693
* 450 598
* 112 13695
* 5 13696
* 1 13697
* 5 2550
* 1 13699
* 5 127
* 1 13701
* 5 3256
* 1 13703
* 127 13695
* 5 13705
* 1 13706
* 5 4760
* 1 13708
+ 13707 13709
+ 13704 13710
+ 13702 13711
+ 13700 13712
+ 13698 13713
+ 13694 13714
+ 13692 13715
= 1 12678
+ 13698 13700
+ 13694 13718
+ 13692 13719
+ 13712 13720
* 5 12693
* 17 13695
* 5 13723
* 450 2869
* 17 13725
* 5 13726
* 17 4762
* 5 13728
+ 13727 13729
+ 13724 13730
+ 13722 13731
* 5 3331
* 17 4760
* 5 13734
* 127 2869
* 17 13736
* 5 13737
* 17 5124
* 5 13739
+ 13738 13740
+ 13735 13741
+ 13733 13742
+ 13732 13743
= 13744 1
+ 13700 13711
+ 13698 13746
+ 13694 13747
+ 13692 13748
+ 13702 13749
+ 13740 13731
+ 13738 13751
+ 13735 13752
+ 13733 13753
+ 13722 13754
= 13755 1
+ 13702 13748
+ 13692 13757
+ 13722 13753
+ 13733 13759
+ 13733 1
= 13760 13761
= 13759 1
+ 13702 13747
+ 13694 13764
+ 13722 13752
+ 13735 13766
+ 13735 1
= 13767 13768
= 13766 1
+ 13702 13746
+ 13698 13771
+ 13722 13751
+ 13738 13773
+ 13738 1
= 13774 13775
+ 13740 1
+ 13722 13777
+ 13722 1
+ 13740 13779
= 13778 13780
* 17 2550
+ 13782 8
+ 13782 1
+ 5 13784
= 13783 13785
all 13786
spec 34 13702 2772
spec 13787 13700 13788
spec 13781 13711 13789
refl 13772
law 13791
subst 13776 13771 13713 13790 13792
+ 13722 13775
+ 13738 13779
= 13794 13795
spec 13787 13698 13788
spec 13796 13746 13797
subst 13770 13772 13714 13793 13798
refl 13765
law 13800
subst 13769 13764 13714 13799 13801
+ 13722 13768
+ 13735 13779
= 13803 13804
spec 13787 13694 13788
spec 13805 13747 13806
subst 13763 13765 13715 13802 13807
refl 13758
law 13809
subst 13762 13757 13715 13808 13810
+ 13722 13761
+ 13733 13779
= 13812 13813
spec 13787 13692 13788
spec 13814 13748 13815
subst 13756 13758 13716 13811 13816
+ 13711 13720
+ 13702 13818
+ 13731 13743
+ 13722 13820
= 13821 13779
= 13820 1
+ 13700 13710
+ 13698 13824
+ 13694 13825
+ 13692 13826
+ 13704 13827
+ 13740 13730
+ 13738 13829
+ 13735 13830
+ 13733 13831
+ 13724 13832
= 13833 1
+ 13704 13826
+ 13692 13835
+ 13724 13831
+ 13733 13837
= 13838 13761
= 13837 1
+ 13704 13825
+ 13694 13841
+ 13724 13830
+ 13735 13843
= 13844 13768
= 13843 1
+ 13704 13824
+ 13698 13847
+ 13724 13829
+ 13738 13849
= 13850 13775
+ 13724 13777
+ 13724 1
+ 13740 13853
= 13852 13854
* 112 2869
* 17 13856
+ 13857 8
+ 13857 1
+ 5 13859
= 13858 13860
all 13861
spec 34 13704 2772
spec 13862 13700 13863
spec 13855 13710 13864
refl 13848
law 13866
subst 13851 13847 13746 13865 13867
+ 13724 13775
+ 13738 13853
= 13869 13870
spec 13862 13698 13863
spec 13871 13824 13872
subst 13846 13848 13747 13868 13873
refl 13842
law 13875
subst 13845 13841 13747 13874 13876
+ 13724 13768
+ 13735 13853
= 13878 13879
spec 13862 13694 13863
spec 13880 13825 13881
subst 13840 13842 13748 13877 13882
refl 13836
law 13884
subst 13839 13835 13748 13883 13885
+ 13724 13761
+ 13733 13853
= 13887 13888
spec 13862 13692 13863
spec 13889 13826 13890
subst 13834 13836 13749 13886 13891
+ 13710 13720
+ 13704 13893
+ 13730 13743
+ 13724 13895
= 13896 13853
= 13895 1
+ 13700 13709
+ 13698 13899
+ 13694 13900
+ 13692 13901
+ 13707 13902
+ 13740 13729
+ 13738 13904
+ 13735 13905
+ 13733 13906
+ 13727 13907
= 13908 1
+ 13707 13901
+ 13692 13910
+ 13727 13906
+ 13733 13912
= 13913 13761
= 13912 1
+ 13707 13900
+ 13694 13916
+ 13727 13905
+ 13735 13918
= 13919 13768
= 13918 1
+ 13707 13899
+ 13698 13922
+ 13727 13904
+ 13738 13924
= 13925 13775
+ 13727 13777
+ 13727 1
+ 13740 13928
= 13927 13929
* 598 3267
* 112 13931
* 17 13932
+ 13933 8
+ 13933 1
+ 5 13935
= 13934 13936
all 13937
spec 34 13707 2772
spec 13938 13700 13939
spec 13930 13709 13940
refl 13923
law 13942
subst 13926 13922 13824 13941 13943
+ 13727 13775
+ 13738 13928
= 13945 13946
spec 13938 13698 13939
spec 13947 13899 13948
subst 13921 13923 13825 13944 13949
refl 13917
law 13951
subst 13920 13916 13825 13950 13952
+ 13727 13768
+ 13735 13928
= 13954 13955
spec 13938 13694 13939
spec 13956 13900 13957
subst 13915 13917 13826 13953 13958
refl 13911
law 13960
subst 13914 13910 13826 13959 13961
+ 13727 13761
+ 13733 13928
= 13963 13964
spec 13938 13692 13939
spec 13965 13901 13966
subst 13909 13911 13827 13962 13967
+ 13709 13720
+ 13707 13969
+ 13729 13743
+ 13727 13971
= 13972 13928
= 13971 1
+ 13709 13719
+ 13692 13975
+ 13729 13742
+ 13733 13977
= 13978 13761
= 13977 1
+ 13709 13718
+ 13694 13981
+ 13729 13741
+ 13735 13983
= 13984 13768
= 13983 1
+ 13709 13700
+ 13698 13987
+ 13729 13740
+ 13738 13989
= 13990 13775
+ 13729 1
+ 1 13729
= 13992 13993
spec 15 13709 2772
spec 13994 13700 13995
refl 13988
law 13997
subst 13991 13987 13899 13996 13998
+ 13729 13775
+ 13738 13992
= 14000 14001
* 112 2563
* 17 14003
+ 14004 8
+ 14004 1
+ 5 14006
= 14005 14007
all 14008
spec 34 13709 2772
spec 14009 13698 14010
spec 14002 13700 14011
subst 13986 13988 13900 13999 14012
refl 13982
law 14014
subst 13985 13981 13900 14013 14015
+ 13729 13768
+ 13735 13992
= 14017 14018
spec 14009 13694 14010
spec 14019 13718 14020
subst 13980 13982 13901 14016 14021
refl 13976
law 14023
subst 13979 13975 13901 14022 14024
+ 13729 13761
+ 13733 13992
= 14026 14027
spec 14009 13692 14010
spec 14028 13719 14029
subst 13974 13976 13902 14025 14030
refl 13970
law 14032
subst 13973 13969 13902 14031 14033
+ 13730 1
+ 13727 13992
= 14035 14036
+ 13933 5
+ 14038 1
= 14039 13934
all 14040
spec 23 13707 2772
spec 14041 13709 14042
spec 14037 13720 14043
subst 13898 13970 13903 14034 14044
subst 13898 13903 13827 13968 14045
refl 13894
law 14047
subst 13897 13893 13827 14046 14048
+ 13731 1
+ 13724 14035
= 14050 14051
+ 13857 5
+ 14053 1
= 14054 13858
all 14055
spec 23 13704 2772
spec 14056 13710 14057
spec 14052 13720 14058
subst 13823 13894 13828 14049 14059
subst 13823 13828 13749 13892 14060
refl 13819
law 14062
subst 13822 13818 13749 14061 14063
+ 13732 1
+ 13722 14050
= 14065 14066
+ 13782 5
+ 14068 1
= 14069 13783
all 14070
spec 23 13702 2772
spec 14071 13711 14072
spec 14067 13720 14073
subst 13745 13819 13750 14064 14074
subst 13745 13750 13716 13817 14075
+ 13712 12670
+ 13732 12677
= 14078 14065
= 12677 1
+ 13692 13700
* 12451 14081
+ 13733 13740
* 12338 14083
= 14084 1
+ 13694 13698
+ 14081 14086
+ 13735 13738
+ 14083 14088
= 14089 1
+ 13700 14086
+ 13692 14091
+ 13740 14088
+ 13733 14093
= 14094 13761
= 14093 1
+ 13700 13698
+ 13694 14097
+ 13740 13738
+ 13735 14099
= 14100 13768
+ 1 13740
= 13777 14102
spec 15 13700 2772
spec 14103 13698 14104
refl 14098
law 14106
subst 14101 14097 13718 14105 14107
+ 13740 13768
+ 13735 13777
= 14109 14110
* 112 5126
* 17 14112
+ 14113 8
+ 14113 1
+ 5 14115
= 14114 14116
all 14117
spec 34 13700 2772
spec 14118 13694 14119
spec 14111 13698 14120
subst 14096 14098 13719 14108 14121
refl 14092
law 14123
subst 14095 14091 13719 14122 14124
+ 14083 1
+ 13733 13777
= 14126 14127
* 17 1665
+ 14129 5
+ 14130 1
+ 14129 8
= 14131 14132
all 14133
spec 23 13692 2772
spec 14134 13700 14135
spec 14128 14086 14136
subst 14090 14092 13720 14125 14137
* 51 14081
* 450 14081
+ 14139 14140
* 51 14083
* 598 14083
+ 14142 14143
= 14144 1
+ 14081 14140
+ 14083 14143
= 14147 14126
= 14143 1
* 450 13692
* 450 13700
+ 14150 14151
* 598 13733
* 598 13740
+ 14153 14154
= 14155 1
+ 13694 14151
+ 13735 14154
= 14158 13768
= 14154 1
* 450 13699
* 1 14161
* 598 13739
* 5 14163
= 14164 59
= 14163 1
* 450 2550
* 5 14167
* 598 5124
* 17 14169
= 14170 70
= 14169 1
* 1665 598
* 4760 1
* 127 2479
= 14174 14175
* 2201 1
* 450 59
= 14177 14178
all 14179
spec 86 112 2772
spec 14180 450 14181
spec 14176 598 14182
* 2364 598
* 5949 605
= 14185 4795
spec 12741 112 12742
refl 14184
law 14188
subst 14186 2364 1665 14187 14189
= 1 14185
* 5949 1
* 127 1
* 598 14193
= 14192 14194
* 2982 1
* 605 59
= 14196 14197
all 14198
spec 86 450 2772
spec 14199 112 14200
spec 14195 598 14201
subst 14191 14184 14167 14202 14189
subst 14172 14184 14173 14190 14203
subst 14172 14173 13696 14183 14204
refl 14168
law 14206
subst 14171 14167 13696 14205 14207
* 1601 2550
* 7964 1
* 17 2479
= 14210 14211
spec 4788 450 4789
spec 14212 2550 14213
* 2201 2550
* 12724 5124
* 1 5124
= 14216 14217
spec 12741 5 12742
refl 14215
law 14220
subst 14218 2201 1601 14219 14221
= 1 14216
* 12724 1
* 598 70
= 14224 14225
spec 14199 5 14200
spec 14226 2550 14227
subst 14223 14215 14161 14228 14221
subst 14166 14215 14209 14222 14229
subst 14166 14209 14168 14214 14230
subst 14166 14168 13697 14208 14231
refl 14162
law 14233
subst 14165 14161 13697 14232 14234
* 3335 13699
* 1557 1
* 5 2479
= 14237 14238
spec 86 1 2772
spec 85 450 14240
spec 14239 13699 14241
* 2203 13699
* 2477 13739
* 1 13739
= 14244 14245
spec 12741 1 12742
refl 14243
law 14248
subst 14246 2203 3335 14247 14249
= 1 14244
* 2477 1
* 598 59
= 14252 14253
spec 14199 1 14200
spec 14254 13699 14255
subst 14251 14243 14151 14256 14249
subst 14160 14243 14236 14250 14257
subst 14160 14236 14162 14242 14258
subst 14160 14162 13698 14235 14259
refl 14157
law 14261
subst 14159 14151 13698 14260 14262
+ 1 14154
= 14155 14264
= 14153 1
* 450 2338
* 1 14267
* 598 3331
* 5 14269
= 14270 59
= 14269 1
* 5 2364
* 17 5949
= 14274 70
refl 14273
law 14276
subst 14275 2364 1665 14187 14277
* 1601 112
spec 14212 112 14213
* 2201 112
* 12724 127
= 14282 3232
refl 14281
law 14284
subst 14283 2201 1601 14219 14285
= 1 14282
spec 14226 112 14227
subst 14287 14281 14267 14288 14285
subst 14272 14281 14279 14286 14289
subst 14272 14279 14273 14280 14290
subst 14272 14273 13693 14278 14291
refl 14268
law 14293
subst 14271 14267 13693 14292 14294
* 3335 2338
spec 14239 2338 14241
* 2203 2338
* 2477 3331
* 1 3331
= 14299 14300
refl 14298
law 14302
subst 14301 2203 3335 14247 14303
= 1 14299
spec 14254 2338 14255
subst 14305 14298 14150 14306 14303
subst 14266 14298 14296 14304 14307
subst 14266 14296 14268 14297 14308
subst 14266 14268 13694 14295 14309
refl 14152
law 14311
subst 14265 14150 13694 14310 14312
subst 14156 14157 14086 14263 14313
* 598 13761
+ 14153 2479
= 14315 14316
* 605 8
+ 2982 2984
= 14318 14319
all 14320
spec 74 450 2772
spec 14321 13692 14322
spec 14317 13700 14323
subst 14149 14152 14086 14314 14324
refl 14146
law 14326
subst 14148 14140 14086 14325 14327
+ 1 14143
= 14144 14329
= 14142 1
* 51 13692
* 51 13700
+ 14332 14333
* 51 13733
* 51 13740
+ 14335 14336
= 14337 1
+ 13692 14333
+ 13733 14336
= 14340 13761
spec 56 13700 2772
refl 14339
law 14343
subst 14341 14333 13700 14342 14344
+ 1 14336
= 14337 14346
spec 56 13692 2772
refl 14334
law 14349
subst 14347 14332 13692 14348 14350
subst 14338 14339 14081 14345 14351
* 51 13761
+ 14335 55
= 14353 14354
* 51 8
+ 257 55
= 14356 14357
all 14358
spec 74 51 2772
spec 14359 13692 14360
spec 14355 13700 14361
subst 14331 14334 14081 14352 14362
refl 14141
law 14364
subst 14330 14139 14081 14363 14365
subst 14145 14146 14087 14328 14366
spec 12876 14081 12877
subst 14085 14141 14087 14367 14368
subst 14085 14087 13720 14138 14369
* 12451 12669
* 12338 12676
= 14372 12874
= 12676 1
* 1 1557
+ 64 14375
* 14376 112
* 5 17
* 5 3457
+ 14378 14379
* 14380 127
= 14381 1
* 64 112
* 14375 112
+ 14383 14384
* 14378 127
* 14379 127
+ 14386 14387
= 14388 1
+ 13692 14384
+ 13733 14387
= 14391 13761
= 14387 1
* 1557 112
* 1 14394
* 3457 127
* 5 14396
= 14397 59
= 14396 1
* 5 12726
* 605 127
* 17 14401
= 14402 70
spec 12733 112 12734
refl 14400
law 14405
subst 14403 12726 2550 14404 14406
* 3457 1
* 17 2984
= 14408 14409
spec 4788 598 4789
spec 14410 112 14411
subst 14399 14400 13699 14407 14412
refl 14395
law 14414
subst 14398 14394 13699 14413 14415
* 14379 1
* 5 14408
= 14417 14418
spec 85 1557 14240
spec 14419 112 14420
subst 14393 14395 13700 14416 14421
refl 14390
law 14423
subst 14392 14384 13700 14422 14424
+ 1 14387
= 14388 14426
* 14378 1
* 5 70
= 14428 14429
spec 85 5 14240
spec 14430 112 14431
refl 14385
law 14433
subst 14427 14383 13692 14432 14434
subst 14389 14390 14081 14425 14435
* 14380 1
+ 14428 14417
= 14437 14438
+ 3228 5
* 14440 1
* 3228 1
+ 14442 59
= 14441 14443
all 14444
spec 80 64 2772
spec 14445 14375 14446
spec 14439 112 14447
subst 14382 14385 14081 14436 14448
= 12676 3232
= 12675 1
+ 5 1557
* 14452 1
+ 17 3457
* 14454 5
= 14455 1
+ 59 14237
* 3457 5
+ 69 14458
= 14459 1
+ 64 14237
+ 14378 14458
+ 14378 1
= 14462 14463
= 14458 1
* 5 3648
* 17 1632
= 14467 1
* 64 598
spec 14430 598 14431
* 69 605
= 14471 4795
* 1 17
= 70 14473
spec 66 5 2772
spec 14474 1 14475
refl 3010
law 14477
subst 14472 59 64 14476 14478
= 1 14471
spec 4788 1 4789
spec 84 598 14481
subst 14480 3010 14466 14482 14478
subst 14468 3010 14469 14479 14483
subst 14468 14469 14375 14470 14484
* 17 2982
= 14486 70
spec 12733 1 12734
refl 14238
law 14489
subst 14487 2479 3648 14488 14490
spec 14410 1 14411
subst 14465 14238 14466 14491 14492
subst 14465 14466 14375 14485 14493
refl 14461
law 14495
subst 14464 14237 14375 14494 14496
+ 1 14458
= 14459 14498
refl 14457
law 14500
subst 14499 59 64 14476 14501
subst 14460 14461 14376 14497 14502
* 14454 1
+ 70 14408
= 14504 14505
* 135 1
+ 343 59
= 14507 14508
all 14509
spec 80 5 2772
spec 14510 1557 14511
spec 14506 1 14512
subst 14456 14457 14376 14503 14513
= 12675 64
= 11520 1
* 12338 5
* 12406 17
= 14518 1
+ 257 2477
+ 6067 8632
= 14521 1
+ 5 2477
+ 17 8632
= 14524 25
spec 12733 5 12734
refl 14523
law 14527
subst 14525 2477 1557 14526 14528
+ 1 8632
= 14521 14530
spec 56 5 2772
refl 14520
law 14533
subst 14531 257 5 14532 14534
subst 14522 14523 14452 14529 14535
spec 12910 5 12911
subst 14519 14520 14452 14536 14537
= 11520 14473
refl 987
law 14540
subst 14539 859 12338 12442 14541
subst 14516 14517 14452 14538 14542
refl 12668
law 14544
subst 14515 987 14452 14543 14545
subst 14451 14453 14376 14514 14546
subst 14450 12668 14376 14547 13687
subst 14374 14377 14081 14449 14548
refl 14371
law 14550
subst 14373 12669 14081 14549 14551
* 1 12676
= 12677 14553
refl 12670
law 14555
subst 14554 649 12451 12493 14556
subst 14080 14371 14082 14552 14557
subst 14080 14082 13720 14370 14558
refl 14077
law 14560
subst 14079 12670 13720 14559 14561
+ 1 12677
= 12678 14563
= 12674 1
+ 13702 13704
* 12338 14566
+ 13722 13724
* 12406 14568
= 14569 1
+ 14566 13710
+ 14568 1
+ 13722 13853
= 14572 14573
spec 14071 13704 14072
spec 14574 13710 14575
* 51 14566
* 598 14566
+ 14577 14578
* 51 14568
* 605 14568
+ 14580 14581
= 14582 1
+ 14566 14578
+ 14568 14581
= 14585 14572
= 14581 1
+ 13709 13707
spec 13994 13707 13995
* 598 13702
* 598 13704
+ 14590 14591
* 605 13722
* 605 13724
+ 14593 14594
= 14595 1
+ 13709 14591
+ 13729 14594
= 14598 13992
= 14594 1
* 598 13703
* 1 14601
* 605 13723
* 5 14603
= 14604 59
= 14603 1
* 598 3256
* 5 14607
* 605 13695
* 17 14609
= 14610 70
= 14609 1
* 127 5945
* 450 6085
= 14614 2203
spec 12733 450 12734
refl 14613
law 14617
subst 14615 5945 13695 14616 14618
* 4760 450
* 4762 1
* 450 2984
= 14621 14622
all 14254
spec 86 127 2772
spec 14624 598 14625
spec 14623 450 14626
* 5949 450
* 6089 598
= 14629 3648
spec 12733 127 12734
refl 14628
law 14632
subst 14630 5949 4760 14631 14633
= 1 14629
* 6089 1
* 605 2203
= 14636 14637
* 2750 1
* 776 59
= 14639 14640
all 14641
spec 86 598 2772
spec 14642 127 14643
spec 14638 450 14644
subst 14635 14628 14607 14645 14633
subst 14612 14628 14620 14634 14646
subst 14612 14620 14613 14627 14647
subst 14612 14613 13705 14619 14648
refl 14608
law 14650
subst 14611 14607 13705 14649 14651
* 1557 3256
spec 14410 3256 14411
* 2477 3256
* 8632 13695
* 1 13695
= 14656 14657
refl 14655
law 14659
subst 14658 2477 1557 14526 14660
= 1 14656
* 8632 1
* 605 70
= 14663 14664
spec 14642 5 14643
spec 14665 3256 14666
subst 14662 14655 14601 14667 14660
subst 14606 14655 14653 14661 14668
subst 14606 14653 14608 14654 14669
subst 14606 14608 13706 14652 14670
refl 14602
law 14672
subst 14605 14601 13706 14671 14673
* 3648 13703
* 1632 1
* 5 2984
= 14676 14677
spec 85 598 14240
spec 14678 13703 14679
* 2479 13703
* 2982 13723
* 1 13723
= 14682 14683
refl 14681
law 14685
subst 14684 2479 3648 14488 14686
= 1 14682
spec 14642 1 14643
spec 14198 13703 14689
subst 14688 14681 14591 14690 14686
subst 14600 14681 14675 14687 14691
subst 14600 14675 14602 14680 14692
subst 14600 14602 13707 14674 14693
refl 14597
law 14695
subst 14599 14591 13707 14694 14696
+ 1 14594
= 14595 14698
= 14593 1
* 598 13701
* 1 14701
* 605 12693
* 5 14703
= 14704 59
= 14703 1
* 5 5949
* 17 6089
= 14708 70
refl 14707
law 14710
subst 14709 5949 4760 14631 14711
* 1557 127
spec 14410 127 14411
* 2477 127
* 8632 450
= 14716 3335
refl 14715
law 14718
subst 14717 2477 1557 14526 14719
= 1 14716
spec 14665 127 14666
subst 14721 14715 14701 14722 14719
subst 14706 14715 14713 14720 14723
subst 14706 14713 14707 14714 14724
subst 14706 14707 13708 14712 14725
refl 14702
law 14727
subst 14705 14701 13708 14726 14728
* 3648 13701
spec 14678 13701 14679
* 2479 13701
* 2982 12693
* 1 12693
= 14733 14734
refl 14732
law 14736
subst 14735 2479 3648 14488 14737
= 1 14733
spec 14198 13701 14689
subst 14739 14732 14590 14740 14737
subst 14700 14732 14730 14738 14741
subst 14700 14730 14702 14731 14742
subst 14700 14702 13709 14729 14743
refl 14592
law 14745
subst 14699 14590 13709 14744 14746
subst 14596 14597 14588 14697 14747
* 605 13779
+ 14593 2984
= 14749 14750
all 8708
spec 74 598 2772
spec 14752 13702 14753
spec 14751 13704 14754
subst 14587 14592 14588 14748 14755
subst 14587 14588 13710 14589 14756
refl 14584
law 14758
subst 14586 14578 13710 14757 14759
+ 1 14581
= 14582 14761
= 14580 1
* 51 13702
* 51 13704
+ 14764 14765
* 51 13722
* 51 13724
+ 14767 14768
= 14769 1
+ 13702 14765
+ 13722 14768
= 14772 13779
spec 56 13704 2772
refl 14771
law 14775
subst 14773 14765 13704 14774 14776
+ 1 14768
= 14769 14778
spec 56 13702 2772
refl 14766
law 14781
subst 14779 14764 13702 14780 14782
subst 14770 14771 14566 14777 14783
* 51 13779
+ 14767 55
= 14785 14786
spec 14359 13702 14360
spec 14787 13704 14788
subst 14763 14766 14566 14784 14789
refl 14579
law 14791
subst 14762 14577 14566 14790 14792
subst 14583 14584 14571 14760 14793
spec 12910 14566 12911
subst 14570 14579 14571 14794 14795
subst 14570 14571 13712 14576 14796
* 12338 12666
* 12406 12673
= 14799 12908
= 12673 1
* 1 1601
+ 64 14802
* 14803 127
* 5 7964
+ 14378 14805
* 14806 450
= 14807 1
* 64 127
* 14802 127
+ 14809 14810
* 14378 450
* 14805 450
+ 14812 14813
= 14814 1
+ 13702 14810
+ 13722 14813
= 14817 13779
= 14813 1
* 1601 127
* 1 14820
* 7964 450
* 5 14822
= 14823 59
= 14822 1
* 5 2361
* 17 5945
= 14827 70
spec 12741 127 12742
refl 14826
law 14830
subst 14828 2361 3256 14829 14831
spec 14212 127 14213
subst 14825 14826 13703 14832 14833
refl 14821
law 14835
subst 14824 14820 13703 14834 14836
* 14805 1
* 5 14210
= 14838 14839
spec 85 1601 14240
spec 14840 127 14841
subst 14819 14821 13704 14837 14842
refl 14816
law 14844
subst 14818 14810 13704 14843 14845
+ 1 14813
= 14814 14847
spec 14430 127 14431
refl 14811
law 14850
subst 14848 14809 13702 14849 14851
subst 14815 14816 14566 14846 14852
* 14806 1
+ 14428 14838
= 14854 14855
spec 14445 14802 14446
spec 14856 127 14857
subst 14808 14811 14566 14853 14858
= 12673 3335
= 12672 1
+ 1 3335
* 5 14862
* 17 14452
= 14864 1
* 5 3335
+ 59 14866
* 17 1557
+ 69 14868
= 14869 1
+ 64 14866
+ 14378 14868
= 14872 14463
= 14868 1
* 64 450
spec 14430 450 14431
* 69 598
= 14877 3648
refl 1496
law 14879
subst 14878 59 64 14476 14880
= 1 14877
spec 84 450 14481
subst 14882 1496 14866 14883 14880
subst 14874 1496 14875 14881 14884
subst 14874 14875 14802 14876 14885
refl 14871
law 14887
subst 14873 14866 14802 14886 14888
+ 1 14868
= 14869 14890
refl 14867
law 14892
subst 14891 59 64 14476 14893
subst 14870 14871 14803 14889 14894
* 112 8
+ 148 343
= 14896 14897
all 14898
spec 74 5 2772
spec 14899 1 14900
spec 72 3335 14901
subst 14865 14867 14803 14895 14902
= 12672 70
= 987 1
* 12451 1
= 14517 1
+ 55 2203
= 14520 1
+ 1 2203
= 14523 8
refl 14910
law 14912
subst 14911 2203 3335 14247 14913
+ 1 2477
= 14520 14915
refl 14908
law 14917
subst 14916 55 1 5778 14918
subst 14909 14910 14862 14914 14919
spec 12876 1 12877
subst 14907 14908 14862 14920 14921
= 987 64
refl 11517
law 14924
subst 14923 649 12451 12493 14925
subst 14905 14906 14862 14922 14926
refl 12665
law 14928
subst 14904 11517 14862 14927 14929
subst 14861 14863 14803 14903 14930
subst 14860 12665 14803 14931 13434
subst 14801 14804 14566 14859 14932
refl 14798
law 14934
subst 14800 12666 14566 14933 14935
* 1 12673
= 12674 14937
refl 12667
law 14939
subst 14938 859 12338 12442 14940
subst 14565 14798 14567 14936 14941
subst 14565 14567 13712 14797 14942
refl 12671
law 14944
subst 14564 12667 13712 14943 14945
subst 12679 14077 13721 14562 14946
subst 12679 13721 13716 14076 14947
subst 13717 12671 13716 14948 14945
* 5 13695
* 1 14950
+ 14951 14375
+ 14802 14952
+ 64 14953
+ 112 127
* 14954 14955
* 17 2869
* 5 14957
+ 14958 14379
+ 14805 14959
+ 14378 14960
+ 127 450
* 14961 14962
= 14963 1
+ 13692 13702
+ 14965 13748
+ 13733 13722
+ 14967 13753
= 14968 1
+ 14967 1
= 14970 13813
spec 14134 13702 14135
spec 14971 13748 14972
subst 14969 13758 13716 13811 14973
* 64 14955
* 14953 14955
+ 14975 14976
* 14378 14962
* 14960 14962
+ 14978 14979
= 14980 1
+ 14965 14976
+ 14967 14979
= 14983 14970
= 14979 1
+ 13694 13704
+ 14986 13825
+ 13735 13724
+ 14988 13830
= 14989 1
+ 14988 1
= 14991 13879
* 112 4762
* 17 14993
+ 14994 5
+ 14995 1
+ 14994 8
= 14996 14997
all 14998
spec 23 13694 2772
spec 14999 13704 15000
spec 14992 13825 15001
subst 14990 13842 13748 13877 15002
* 14802 14955
* 14952 14955
+ 15004 15005
* 14805 14962
* 14959 14962
+ 15007 15008
= 15009 1
+ 14986 15005
+ 14988 15008
= 15012 14991
= 15008 1
+ 13698 13707
+ 15015 13899
+ 13738 13727
+ 15017 13904
= 15018 1
+ 15017 1
= 15020 13946
* 450 3267
* 112 15022
* 17 15023
+ 15024 5
+ 15025 1
+ 15024 8
= 15026 15027
all 15028
spec 23 13698 2772
spec 15029 13707 15030
spec 15021 13899 15031
subst 15019 13923 13825 13944 15032
* 14951 14955
* 14375 14955
+ 15034 15035
* 14958 14962
* 14379 14962
+ 15037 15038
= 15039 1
+ 15015 15035
+ 15017 15038
= 15042 15020
= 15038 1
* 14375 127
+ 14384 15045
* 14379 450
+ 14387 15047
= 15048 1
+ 13700 15045
+ 13740 15047
= 15051 13777
= 15047 1
* 1 14713
* 3457 450
* 5 15055
= 15056 59
= 15055 1
subst 15058 14707 13708 14712 14714
refl 15054
law 15060
subst 15057 14713 13708 15059 15061
spec 14419 127 14420
subst 15053 15054 13709 15062 15063
refl 15050
law 15065
subst 15052 15045 13709 15064 15066
+ 1 15047
= 15048 15068
refl 15046
law 15070
subst 15069 14384 13700 14422 15071
subst 15049 15050 13899 15067 15072
* 14379 128
+ 14387 14417
= 15074 15075
* 17 3928
* 15077 8
* 15077 5
* 15077 1
+ 15079 15080
= 15078 15081
all 15082
spec 74 14375 2772
spec 15083 112 15084
spec 15076 127 15085
subst 15044 15046 13899 15073 15086
refl 15041
law 15088
subst 15043 15035 13899 15087 15089
+ 1 15038
= 15039 15091
= 15037 1
* 14951 112
* 14951 127
+ 15094 15095
* 14958 127
* 14958 450
+ 15097 15098
= 15099 1
+ 13698 15095
+ 13738 15098
= 15102 13775
= 15098 1
* 14950 127
* 1 15105
* 14957 450
* 5 15107
= 15108 59
= 15107 1
* 13695 127
* 5 15111
* 2869 450
* 17 15113
= 15114 70
= 15113 1
* 450 4760
* 598 4762
= 15118 1
* 3256 598
* 13695 1
* 450 2479
= 15121 15122
spec 14624 450 14625
spec 15123 598 15124
* 2361 598
* 5945 605
= 15127 4795
refl 15126
law 15129
subst 15128 2361 3256 14829 15130
= 1 15127
* 5945 1
* 598 2203
= 15133 15134
spec 14199 127 14200
spec 15135 598 15136
subst 15132 15126 15117 15137 15130
subst 15119 15126 15120 15131 15138
subst 15119 15120 13705 15125 15139
* 450 5949
* 598 6089
= 15142 2479
refl 15141
law 15144
subst 15143 5949 4760 14631 15145
* 2869 1
* 598 2984
= 15147 15148
spec 14199 598 14200
spec 15149 127 15150
subst 15116 15141 15117 15146 15151
subst 15116 15117 13705 15140 15152
refl 15112
law 15154
subst 15115 15111 13705 15153 15155
* 14957 1
* 17 15147
= 15157 15158
spec 4788 13695 4789
spec 15159 127 15160
subst 15110 15112 13706 15156 15161
refl 15106
law 15163
subst 15109 15105 13706 15162 15164
* 14958 1
* 5 15157
= 15166 15167
spec 85 14950 14240
spec 15168 127 15169
subst 15104 15106 13707 15165 15170
refl 15101
law 15172
subst 15103 15095 13707 15171 15173
+ 1 15098
= 15099 15175
= 15097 1
* 14950 112
* 1 15178
* 14957 127
* 5 15180
= 15181 59
= 15180 1
* 13695 112
* 5 15184
* 2869 127
* 17 15186
= 15187 70
= 15186 1
* 450 12726
* 598 14401
= 15191 2479
refl 15190
law 15193
subst 15192 12726 2550 14404 15194
spec 15149 112 15150
subst 15189 15190 14167 15195 15196
subst 15189 14167 13696 14205 15197
refl 15185
law 15199
subst 15188 15184 13696 15198 15200
spec 15159 112 15160
subst 15183 15185 13697 15201 15202
refl 15179
law 15204
subst 15182 15178 13697 15203 15205
spec 15168 112 15169
subst 15177 15179 13698 15206 15207
refl 15096
law 15209
subst 15176 15094 13698 15208 15210
subst 15100 15101 15015 15174 15211
* 14958 128
+ 15097 15166
= 15213 15214
* 112 3267
* 17 15216
* 15217 8
* 15217 5
* 15217 1
+ 15219 15220
= 15218 15221
all 15222
spec 74 14951 2772
spec 15223 112 15224
spec 15215 127 15225
subst 15093 15096 15015 15212 15226
refl 15036
law 15228
subst 15092 15034 15015 15227 15229
subst 15040 15041 15016 15090 15230
* 14959 1
+ 15166 14417
= 15232 15233
+ 15217 5
* 15235 1
+ 15220 59
= 15236 15237
all 15238
spec 80 14951 2772
spec 15239 14375 15240
spec 15234 14955 15241
subst 15014 15036 15016 15231 15242
subst 15014 15016 13825 15033 15243
refl 15011
law 15245
subst 15013 15005 13825 15244 15246
+ 1 15008
= 15009 15248
= 15007 1
* 14802 112
+ 15251 14810
* 14805 127
+ 15253 14813
= 15254 1
+ 13694 14810
+ 13735 14813
= 15257 13768
refl 15256
law 15259
subst 15258 14810 13704 14843 15260
= 15254 14847
= 15253 1
* 1 14279
* 7964 127
* 5 15265
= 15266 59
= 15265 1
subst 15268 14273 13693 14278 14280
refl 15264
law 15270
subst 15267 14279 13693 15269 15271
spec 14840 112 14841
subst 15263 15264 13694 15272 15273
refl 15252
law 15275
subst 15262 15251 13694 15274 15276
subst 15255 15256 14986 15261 15277
* 14805 128
+ 15253 14838
= 15279 15280
* 17 7655
* 15282 8
* 15282 5
* 15282 1
+ 15284 15285
= 15283 15286
all 15287
spec 74 14802 2772
spec 15288 112 15289
spec 15281 127 15290
subst 15250 15252 14986 15278 15291
refl 15006
law 15293
subst 15249 15004 14986 15292 15294
subst 15010 15011 14987 15247 15295
* 14960 1
+ 14838 15232
= 15297 15298
+ 15282 5
* 15300 1
+ 15285 59
= 15301 15302
all 15303
spec 80 14802 2772
spec 15304 14952 15305
spec 15299 14955 15306
subst 14985 15006 14987 15296 15307
subst 14985 14987 13748 15003 15308
refl 14982
law 15310
subst 14984 14976 13748 15309 15311
+ 1 14979
= 14980 15313
= 14978 1
+ 14383 14809
+ 14386 14812
= 15317 1
+ 13692 14809
+ 13733 14812
= 15320 13761
refl 15319
law 15322
subst 15321 14809 13702 14849 15323
+ 1 14812
= 15317 15325
refl 15316
law 15327
subst 15326 14383 13692 14432 15328
subst 15318 15319 14965 15324 15329
* 14378 128
+ 14386 14428
= 15331 15332
* 3228 8
* 3228 5
+ 15335 14442
= 15334 15336
all 15337
spec 74 64 2772
spec 15338 112 15339
spec 15333 127 15340
subst 15315 15316 14965 15330 15341
refl 14977
law 15343
subst 15314 14975 14965 15342 15344
subst 14981 14982 14966 15312 15345
* 14961 1
+ 14428 15297
= 15347 15348
spec 14445 14953 14446
spec 15349 14955 15350
subst 14964 14977 14966 15346 15351
subst 14964 14966 13716 14974 15352
* 14954 1703
* 14961 1995
= 15355 15347
spec 8664 112 8665
refl 15354
law 15358
subst 15356 1703 14955 15357 15359
* 1 1995
= 12663 15361
= 12662 1
* 14452 14862
* 14454 14452
= 15365 1
+ 14803 14952
+ 14806 1
+ 14805 1
+ 14378 15369
= 15368 15370
+ 14440 1
+ 3228 8
= 15372 15373
all 15374
spec 23 64 2772
spec 15375 14802 15376
spec 15371 14952 15377
* 1557 14862
+ 14863 15379
* 3457 14452
+ 14864 15381
= 15382 1
+ 14803 15379
+ 14806 15381
= 15385 15368
= 15381 1
+ 14375 14951
+ 14379 1
+ 1 14379
= 15389 15390
spec 15 14375 2772
spec 15391 14951 15392
* 1557 3335
+ 14237 15394
* 3457 1557
+ 14458 15396
= 15397 1
+ 14375 15394
+ 14379 15396
= 15400 15389
= 15396 1
* 5 14657
* 5 2869
* 17 15404
= 15405 1
* 64 13695
spec 14430 13695 14431
* 59 13695
* 69 2869
* 1 2869
= 15410 15411
refl 15409
law 15413
subst 15412 59 64 14476 15414
= 1 15410
spec 84 13695 14481
subst 15416 15409 15403 15417 15414
subst 15406 15409 15407 15415 15418
subst 15406 15407 14951 15408 15419
* 598 3335
* 5 15421
* 605 1557
* 17 15423
= 15424 70
= 15423 1
* 1 5945
* 5 6085
= 15428 59
refl 15427
law 15430
subst 15429 5945 13695 14616 15431
* 3648 450
spec 14678 450 14679
* 2479 450
* 2982 598
= 15436 3648
refl 15435
law 15438
subst 15437 2479 3648 14488 15439
= 1 15436
spec 14198 450 14689
subst 15441 15435 15421 15442 15439
subst 15426 15435 15433 15440 15443
subst 15426 15433 15427 15434 15444
subst 15426 15427 14657 15432 15445
refl 15422
law 15447
subst 15425 15421 14657 15446 15448
spec 14410 3335 14411
subst 15402 15422 15403 15449 15450
subst 15402 15403 14951 15420 15451
refl 15399
law 15453
subst 15401 15394 14951 15452 15454
+ 1 15396
= 15397 15456
refl 15395
law 15458
subst 15457 14237 14375 14494 15459
subst 15398 15399 15388 15455 15460
* 3457 8
+ 14458 14408
= 15462 15463
* 3928 8
* 3928 5
* 3928 1
+ 15466 15467
= 15465 15468
all 15469
spec 74 1557 2772
spec 15470 1 15471
spec 15464 3335 15472
subst 15387 15395 15388 15461 15473
subst 15387 15388 14952 15393 15474
refl 15384
law 15476
subst 15386 15379 14952 15475 15477
+ 1 15381
= 15382 15479
refl 15380
law 15481
subst 15480 14863 14803 14903 15482
subst 15383 15384 15367 15478 15483
spec 14506 14862 14512
subst 15366 15380 15367 15484 15485
subst 15366 15367 14954 15378 15486
* 14452 11517
* 14454 987
= 15489 14504
refl 15488
law 15491
subst 15490 11517 14862 14927 15492
* 1 987
= 12662 15494
refl 11518
law 15496
subst 15495 987 14452 14543 15497
subst 15363 15488 15364 15493 15498
subst 15363 15364 14954 15487 15499
refl 11519
law 15501
subst 15362 11518 14954 15500 15502
subst 12664 15354 14956 15360 15503
subst 12664 14956 13716 15353 15504
subst 12664 13716 12671 14949 15505
subst 12664 12671 11520 13691 15506
mp 11521 12661 15507
mp 11516 2772 15508
intro 15509
gen 15510
mp 11424 11425 15511
intro 15512
dne 15513
mp 11484 2772 15514
intro 15515
gen 15516
mp 11424 11425 15517
intro 15518
dne 15519
mp 11450 2772 15520
intro 15521
gen 15522
mp 11424 11425 15523
intro 15524
dne 15525
intro 15526
intro 15527
intro 15528
gen 15529
gen 15530
gen 15531
gen 15532
gen 15533
mp 2033 11411 15534
intro 15535
intro 9185
mp 1702 2772 15537
spec 181 5 2772
imp 108 8297
imp 1390 15540
spec 8310 1 8311
spec 15541 5 15542
mp 186 15543 2772
mp 204 15544 2772
mp 11109 15539 15545
intro 15546
dne 15547
intro 15548
mp 1779 15538 15549
intro 15550
intro 15551
gen 15552
gen 15553
mp 1785 15536 15554
intro 15555
imp 2244 89
all 15557
imp 15558 89
imp 1698 15559
all 15560
imp 1586 89
all 15562
imp 15563 89
ind 1698
spec 15562 51 2772
spec 1630 1 2772
mp 1630 15566 15567
intro 15568
mp 15564 15565 15569
imp 2337 89
all 15571
imp 15572 89
spec 15571 14473 2772
= 2552 2312
imp 15575 89
all 15576
imp 15577 89
+ 2317 2550
= 17 15579
imp 15580 89
all 15581
imp 15582 89
imp 15583 89
imp 15578 15584
imp 15585 89
imp 15586 89
imp 2310 15587
imp 15588 89
imp 15589 89
imp 271 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
imp 2274 15598
imp 769 7491
all 15600
all 15601
imp 15602 847
imp 15603 89
imp 15604 89
imp 271 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
all 15611
imp 15612 89
imp 863 7491
all 15614
all 15615
= 7657 872
imp 15617 89
all 15618
imp 15619 89
+ 877 7655
= 17 15621
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
imp 15620 15626
imp 15627 89
imp 15628 89
imp 15616 15629
imp 15630 89
imp 15631 89
imp 271 15632
imp 15633 89
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
imp 15613 15640
all 15641
spec 1694 17 2772
spec 15642 5 15643
spec 15599 1 15644
mp 1661 15645 2772
mp 1691 15574 15646
intro 15647
mp 15573 2772 15648
intro 15649
gen 15650
mp 1697 2772 15651
intro 15652
dne 15653
intro 15654
gen 15655
mp 15561 15570 15656
gen 15657
mp 1700 15556 15658
intro 15659
s 4762
+ 15661 1
= 15662 2783
imp 15663 89
all 15664
imp 15665 89
+ 2788 4762
= 17 15667
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
imp 15666 15672
imp 15673 89
imp 15674 89
imp 7494 15675
imp 15676 89
imp 15677 89
imp 271 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
= 7 467
imp 15687 89
all 15688
imp 15689 89
* 1 467
+ 15691 5
= 598 15692
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
imp 15690 15697
imp 15698 89
imp 15699 290
imp 2777 15700
all 15701
all 15702
imp 15703 89
imp 15674 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
all 15710
imp 614 290
imp 7548 15712
all 15713
all 15714
imp 15715 89
imp 7591 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
all 15722
imp 15723 89
= 809 778
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
imp 775 15729
imp 15730 89
imp 15731 290
imp 769 15732
all 15733
all 15734
imp 15735 89
imp 765 15736
imp 15737 89
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
all 15744
all 15745
spec 801 5 2772
spec 15746 1 15747
spec 799 384 15748
spec 15724 3331 15749
s 2563
+ 15751 1
= 15752 7554
imp 15753 89
all 15754
imp 15755 89
+ 7559 2563
= 17 15757
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
imp 15756 15762
imp 15763 89
imp 15764 89
imp 7551 15765
imp 15766 89
imp 15767 89
imp 271 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
all 15774
imp 15775 89
imp 4825 2522
all 15777
all 15778
* 605 809
s 15780
+ 15781 1
= 15782 4831
imp 15783 89
all 15784
imp 15785 89
+ 4836 15780
= 17 15787
imp 15788 89
all 15789
imp 15790 89
imp 15791 89
imp 15786 15792
imp 15793 89
imp 15794 89
imp 15779 15795
imp 15796 89
imp 15797 89
imp 271 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
= 112 264
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
imp 262 15811
imp 15812 89
= 450 2822
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
imp 2821 15818
imp 15819 89
imp 8124 15820
imp 7548 15821
all 15822
all 15823
= 112 15757
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
imp 15756 15829
imp 15830 89
imp 15831 89
imp 15824 15832
imp 15833 89
imp 15834 89
imp 15813 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
spec 15804 5 2772
spec 15838 1 2772
s 3230
= 232 15843
imp 15844 89
all 15845
imp 15846 89
* 1 15843
+ 15848 51
= 127 15849
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 15847 15854
imp 15855 89
= 250 859
imp 15857 89
all 15858
imp 15859 89
= 250 1016
imp 15861 89
all 15862
imp 15863 89
s 3333
= 7 15865
imp 15866 89
all 15867
imp 15868 89
* 1 15865
+ 15870 5
= 450 15871
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
imp 15869 15876
imp 15877 89
= 7 8187
imp 15879 89
all 15880
imp 15881 89
+ 8192 5
= 112 15883
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
imp 15882 15888
imp 15889 89
imp 15878 15890
imp 15864 15891
spec 15702 0 2772
spec 15892 51 15893
spec 329 450 2772
mp 15860 15894 15895
mp 15856 15896 2772
mp 271 2772 15897
= 5 605
imp 15899 89
* 294 450
s 15901
= 7478 15902
imp 15903 89
all 15904
imp 15905 89
* 1 15902
+ 15907 7476
= 598 15908
imp 15909 89
all 15910
imp 15911 89
imp 15912 89
imp 15906 15913
imp 15914 89
= 9983 952
imp 15916 89
all 15917
imp 15918 89
= 9052 916
imp 15920 89
all 15921
imp 15922 89
* 8244 598
s 15924
= 7 15925
imp 15926 89
all 15927
imp 15928 89
* 1 15925
+ 15930 5
= 605 15931
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
imp 15929 15936
imp 15937 89
* 8244 127
s 15939
= 7 15940
imp 15941 89
all 15942
imp 15943 89
* 1 15940
+ 15945 5
= 450 15946
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
imp 15944 15951
imp 15952 89
imp 15938 15953
imp 15923 15954
imp 785 15699
imp 4825 15956
all 15957
spec 15958 6 2772
spec 15955 5145 15959
= 9052 6
imp 15961 89
all 15962
imp 15963 89
imp 8297 15964
spec 175 6 2772
spec 15965 605 15966
mp 983 15967 2772
mp 15919 15960 15968
= 751 809
imp 15970 89
all 15971
imp 15972 89
* 384 598
s 15974
= 7 15975
imp 15976 89
all 15977
imp 15978 89
* 1 15975
+ 15980 5
= 605 15981
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 15979 15986
imp 15987 89
= 2817 15925
imp 15989 89
all 15990
imp 15991 89
+ 15930 2815
= 605 15993
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
imp 15992 15998
imp 15999 89
imp 15988 16000
imp 15973 16001
* 294 605
s 16003
= 2509 16004
imp 16005 89
all 16006
imp 16007 89
* 1 16004
+ 16009 2507
= 776 16010
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
imp 16008 16015
imp 16016 89
imp 785 16017
imp 948 16018
all 16019
spec 16020 5 2772
spec 16002 1 16021
mp 983 16022 2772
all 15958
imp 2075 819
all 16025
all 16026
= 751 916
imp 16028 89
all 16029
imp 16030 89
imp 710 15988
imp 16031 16032
imp 16027 16033
* 168 809
s 16035
= 7 16036
imp 16037 89
all 16038
imp 16039 89
* 1 16036
+ 16041 5
= 944 16042
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
imp 16040 16047
imp 16048 89
imp 16049 785
imp 1896 16050
all 16051
all 16052
imp 15699 785
imp 4825 16054
imp 16053 16055
all 16056
* 168 944
s 16058
= 7 16059
imp 16060 89
all 16061
imp 16062 89
* 1 16059
+ 16064 5
= 907 16065
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 16063 16070
imp 16071 89
imp 16072 818
imp 597 16073
all 16074
all 16075
imp 614 818
imp 826 16077
imp 16076 16078
all 16079
all 16080
* 168 907
s 16082
= 7 16083
imp 16084 89
all 16085
imp 16086 89
* 1 16083
+ 16088 5
= 1076 16089
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
imp 16087 16094
imp 16095 89
= 944 607
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
imp 604 16101
imp 16102 89
imp 16096 16103
imp 597 16104
all 16105
all 16106
= 776 729
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
imp 727 16112
imp 16113 89
imp 16114 16049
imp 826 16115
imp 16107 16116
all 16117
all 16118
all 16119
* 168 1076
s 16121
= 7 16122
imp 16123 89
all 16124
imp 16125 89
* 1 16122
+ 16127 5
= 1039 16128
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16126 16133
imp 16134 89
imp 16135 614
imp 597 16136
all 16137
all 16138
imp 833 16072
imp 826 16140
imp 16139 16141
all 16142
all 16143
all 16144
all 16145
= 1068 811
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
imp 808 16151
imp 16152 89
imp 16153 614
imp 597 16154
all 16155
all 16156
= 1076 607
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
imp 604 16162
imp 16163 89
imp 833 16164
imp 826 16165
imp 16157 16166
all 16167
all 16168
all 16169
all 16170
all 16171
spec 842 450 2772
spec 16172 127 16173
spec 16146 112 16174
spec 16120 17 16175
spec 16081 1016 16176
spec 16057 5 16177
spec 16034 1 16178
mp 16024 16179 2772
mp 2777 16180 2772
mp 290 16181 2772
mp 15699 16023 16182
mp 15915 15969 16183
intro 16184
= 25 776
imp 16186 89
all 16187
imp 16188 89
imp 3040 89
imp 16190 8297
imp 121 16191
spec 210 5 2772
spec 16192 605 16193
= 751 6
imp 16195 89
all 16196
imp 16197 89
imp 16198 121
spec 357 5 2772
spec 16199 605 16200
mp 2777 16201 2772
mp 16189 16194 16202
mp 15900 16203 2772
mp 983 16185 16204
mp 7490 2772 16205
intro 16206
* 17 944
s 16208
+ 16209 1
s 6
* 16211 127
s 16212
= 16210 16213
imp 16214 89
all 16215
imp 16216 89
* 1 16213
+ 16218 16208
= 450 16219
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
imp 16217 16224
imp 16225 89
subst 10688 5 605 2772 10949
* 2079 127
s 16228
= 2817 16229
imp 16230 89
all 16231
imp 16232 89
* 1 16229
+ 16234 2815
= 450 16235
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
imp 16233 16240
imp 16241 89
= 7 11523
imp 16243 89
all 16244
imp 16245 89
* 1 11523
+ 16247 5
= 127 16248
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
imp 16246 16253
imp 16254 89
= 1017 11523
imp 16256 89
all 16257
imp 16258 89
+ 16247 605
= 127 16260
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 16259 16265
imp 16266 89
= 3096 11550
imp 16268 89
all 16269
imp 16270 89
* 1 11550
+ 16272 776
= 450 16273
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
imp 16271 16278
imp 16279 89
= 7 11550
imp 16281 89
all 16282
imp 16283 89
+ 16272 5
= 450 16285
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
imp 16284 16290
imp 16291 89
= 605 1
imp 16292 16293
imp 16280 16294
= 169 11577
imp 16296 89
all 16297
imp 16298 89
* 1 11577
+ 16300 17
= 598 16301
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
imp 16299 16306
imp 16307 89
= 7 11577
imp 16309 89
all 16310
imp 16311 89
+ 16300 5
= 598 16313
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
imp 16312 16318
imp 16319 89
imp 16320 104
imp 16308 16321
all 16322
= 169 15975
imp 16324 89
all 16325
imp 16326 89
+ 15980 17
= 605 16328
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
imp 16327 16333
imp 16334 89
imp 15988 104
imp 16335 16336
all 16337
all 16338
= 776 548
imp 16340 89
all 16341
imp 16342 89
imp 16343 89
imp 546 16344
imp 16345 89
= 776 703
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
imp 702 16351
imp 16352 89
imp 16353 104
imp 16346 16354
all 16355
all 16356
all 16357
spec 716 112 2772
spec 16358 17 16359
spec 16339 605 16360
spec 16323 598 16361
spec 16295 1 16362
* 952 450
s 16364
= 1017 16365
imp 16366 89
all 16367
imp 16368 89
* 1 16365
+ 16370 605
= 598 16371
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
imp 16369 16376
imp 16377 89
= 3096 952
imp 16379 89
all 16380
imp 16381 89
= 5256 916
imp 16383 89
all 16384
imp 16385 89
* 916 598
s 16387
= 7 16388
imp 16389 89
all 16390
imp 16391 89
* 1 16388
+ 16393 5
= 605 16394
imp 16395 89
all 16396
imp 16397 89
imp 16398 89
imp 16392 16399
imp 16400 89
imp 16401 16292
imp 16386 16402
spec 15958 605 2772
spec 16403 598 16404
spec 92 1016 2772
mp 16382 16405 16406
mp 16378 16407 2772
mp 16267 16363 16408
= 169 511
imp 16410 89
all 16411
imp 16412 89
* 1 511
+ 16414 17
= 450 16415
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 16413 16420
imp 16421 89
subst 16422 5 605 2772 2772
mp 16255 16409 16423
subst 16242 598 1 16424 2772
subst 16226 605 5 16227 16425
mp 7490 2772 16426
intro 16427
mp 15900 16207 16428
intro 16429
dne 16430
intro 16431
intro 16432
gen 16433
gen 16434
mp 7494 2772 16435
mp 15674 16436 2772
intro 16437
mp 15677 15898 16438
intro 16439
mp 15680 15842 16440
intro 16441
mp 15840 15841 16442
intro 16443
intro 16444
mp 15703 2772 2772
intro 16446
intro 16447
mp 15705 2772 16448
intro 16449
dne 16450
mp 15703 16445 16451
intro 16452
mp 15674 2772 2772
intro 16454
intro 16455
mp 15705 2772 16456
intro 16457
dne 16458
mp 15674 16453 16459
intro 16460
mp 15706 16461 2772
mp 15806 2772 16462
intro 16463
gen 16464
mp 15708 2772 16465
intro 16466
dne 16467
mp 15776 2772 16468
intro 16469
gen 16470
mp 15711 15750 16471
intro 16472
dne 16473
intro 16474
mp 765 2772 2772
intro 16476
intro 16477
mp 1651 2772 16478
intro 16479
dne 16480
mp 765 16475 16481
intro 16482
mp 1650 2772 2772
intro 16484
intro 16485
mp 1651 2772 16486
intro 16487
dne 16488
mp 1650 16483 16489
intro 16490
mp 1652 2772 2772
intro 16492
intro 16493
mp 1654 2772 16494
intro 16495
dne 16496
mp 1652 16491 16497
intro 16498
mp 1654 2772 8542
intro 16500
dne 16501
mp 271 16499 16502
intro 16503
mp 1655 16504 2772
mp 15686 2772 16505
intro 16506
gen 16507
mp 1657 2772 16508
intro 16509
dne 16510
mp 7475 2772 16511
intro 16512
gen 16513
mp 1660 2772 16514
intro 16515
dne 16516
intro 16517
gen 16518
gen 16519
gen 16520
mp 1695 15660 16521
intro 16522
= 51 264
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
imp 262 16528
imp 16529 89
= 51 283
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
imp 281 16535
imp 16536 89
s 13701
+ 16538 1
= 16539 296
imp 16540 89
all 16541
imp 16542 89
+ 301 13701
= 51 16544
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 16543 16549
imp 16550 89
imp 16537 16551
imp 275 16552
all 16553
all 16554
imp 16530 89
imp 16555 16556
imp 16557 89
imp 16558 89
imp 16530 16559
imp 16560 89
imp 16561 89
all 16562
imp 16563 89
spec 1628 51 2772
* 51 51
s 16566
= 232 16567
imp 16568 89
all 16569
imp 16570 89
* 1 16567
+ 16572 51
= 51 16573
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
imp 16571 16578
imp 16579 89
* 168 51
s 16581
= 7 16582
imp 16583 89
all 16584
imp 16585 89
* 1 16582
+ 16587 5
= 51 16588
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
imp 16586 16593
imp 16594 89
s 2338
+ 16596 1
* 294 51
s 16598
= 16597 16599
imp 16600 89
all 16601
imp 16602 89
* 1 16599
+ 16604 2338
= 51 16605
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
imp 16603 16610
imp 16611 89
imp 16595 16612
imp 275 16613
all 16614
all 16615
imp 16580 89
imp 16616 16617
imp 16618 89
imp 16619 89
imp 16580 16620
imp 16621 89
spec 16562 51 2772
+ 231 0
= 16624 16567
spec 16569 0 2772
= 16624 1
+ 51 51
= 1 16567
= 16567 1
= 1 16628
= 16628 1
+ 51 0
s 16633
= 16634 193
refl 16634
law 16636
subst 16635 16633 51 10971 16637
addS 51 0
law 16639
subst 16632 16634 231 16638 16640
refl 16628
law 16642
subst 16631 16628 231 16641 16643
= 16567 193
spec 56 51 2772
refl 16567
law 16647
subst 16645 16566 51 16646 16648
subst 16630 231 16628 16644 16649
subst 16629 16567 16628 16650 16648
+ 16628 0
add0 16628
law 16653
= 16624 7334
refl 16624
law 16656
subst 16655 231 16628 16644 16657
subst 16627 16652 16628 16654 16658
subst 16627 16628 16567 16651 16659
mp 16625 16626 16660
intro 16661
mp 16571 2772 16662
* 0 16567
+ 16664 51
= 51 16665
spec 16575 0 2772
= 1 16665
= 16665 1
+ 0 51
spec 3 51 2772
+ 1 51
= 16665 16672
= 16664 1
* 0 16628
spec 49 16628 2772
= 16664 48
refl 16664
law 16678
subst 16677 16567 16628 16650 16679
subst 16674 16675 0 16676 16680
refl 16665
law 16682
subst 16673 16664 0 16681 16683
subst 16669 16670 51 16671 16684
subst 16668 16665 51 16685 16683
mp 16666 16667 16686
intro 16687
mp 16577 16663 16688
intro 16689
mp 16580 2772 16690
= 2 17
imp 16692 89
all 16693
imp 16694 89
= 751 0
imp 16696 89
all 16697
imp 16698 89
imp 97 8297
imp 16699 16700
spec 8310 0 8311
spec 16701 5 16702
mp 275 16703 2772
spec 97 5 2772
mp 16695 16704 16705
mp 11109 15539 16706
intro 16707
dne 16708
intro 16709
intro 16710
gen 16711
gen 16712
mp 16616 2772 16713
mp 16580 16714 16690
intro 16715
mp 16619 16691 16716
intro 16717
mp 16622 16623 16718
intro 16719
mp 16564 16565 16720
intro 16721
gen 16722
mp 1631 16523 16723
intro 16724
* 17 0
+ 5 16726
+ 5 70
= 16727 16728
imp 16729 89
all 16730
imp 16731 89
spec 1596 0 2772
* 5 0
+ 1 16734
= 16735 16735
spec 16730 0 2772
refl 16735
law 16738
mp 16736 16737 16739
intro 16740
mp 16732 16733 16741
intro 16742
gen 16743
gen 16744
mp 1600 16725 16745
intro 16746
= 5 51
= 17 51
= 648 8187
imp 16750 89
all 16751
imp 16752 89
+ 8192 127
= 112 16754
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
imp 16753 16759
imp 16760 89
imp 15890 10093
imp 16761 16762
= 169 15843
imp 16764 89
all 16765
imp 16766 89
+ 15848 17
= 127 16768
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
imp 16767 16773
imp 16774 89
= 7 15843
imp 16776 89
all 16777
imp 16778 89
+ 15848 5
= 127 16780
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
imp 16779 16785
imp 16786 89
imp 16787 104
imp 16775 16788
all 16789
= 598 548
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
imp 546 16795
imp 16796 89
= 598 703
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
imp 702 16802
imp 16803 89
imp 16804 104
imp 16797 16805
all 16806
all 16807
all 16808
spec 716 5 2772
spec 16809 1 16810
spec 714 0 16811
spec 16790 17 16812
spec 16763 51 16813
mp 1259 16814 2772
mp 271 16815 2772
intro 16816
mp 1259 2772 2772
intro 16818
intro 16819
mp 1576 2772 16820
intro 16821
dne 16822
mp 1259 16817 16823
intro 16824
mp 1575 2772 2772
intro 16826
intro 16827
mp 1576 2772 16828
intro 16829
dne 16830
mp 1575 16825 16831
intro 16832
mp 1577 2772 2772
intro 16834
intro 16835
mp 1579 2772 16836
intro 16837
dne 16838
mp 1577 16833 16839
intro 16840
mp 1579 2772 8542
intro 16842
dne 16843
mp 271 16841 16844
intro 16845
mp 1580 16846 2772
mp 16749 2772 16847
intro 16848
gen 16849
mp 1582 2772 16850
intro 16851
dne 16852
mp 16748 2772 16853
intro 16854
gen 16855
mp 1585 2772 16856
intro 16857
dne 16858
intro 16859
gen 16860
gen 16861
mp 1589 16747 16862
intro 16863
= 127 112
imp 1013 89
all 16866
spec 903 17 2772
= 450 127
= 69 193
imp 16870 89
all 16871
= 59 0
imp 16873 89
spec 198 59 2772
= 0 59
imp 254 9177
spec 189 0 2772
spec 16877 59 16878
= 250 148
imp 16880 89
all 16881
imp 16882 89
imp 254 16883
imp 579 16884
spec 341 5 2772
spec 16885 1 16886
imp 12586 254
spec 1344 598 2772
spec 16888 5 16889
mp 1495 16890 2772
mp 334 16887 16891
imp 1161 3394
imp 16893 89
imp 16894 89
imp 271 16895
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 16900 89
all 16901
imp 16902 89
imp 16903 254
spec 1344 112 2772
spec 16904 1 16905
mp 1013 16906 2772
mp 254 16892 16907
mp 338 16879 16908
= 1 69
refl 59
law 16911
subst 16910 59 0 2772 16912
mp 16876 16909 16913
intro 16914
mp 16874 16875 16915
= 598 450
* 598 193
* 450 193
= 16918 16919
* 605 193
= 16921 16918
= 605 598
imp 16922 16923
* 776 193
= 16925 221
= 776 5
imp 16926 16927
all 16928
spec 229 598 2772
spec 16929 450 16930
spec 16924 1 16931
= 2984 2479
* 605 434
= 16934 1
* 450 69
* 434 605
= 16937 1
* 69 450
* 434 598
= 16940 1
* 598 434
= 1 16942
= 16942 1
* 450 14378
* 598 3228
= 16946 1
* 5 12723
* 17 12726
= 16949 70
refl 16948
law 16951
subst 16950 12723 12693 12743 16952
* 1601 17
spec 14212 17 14213
* 2201 17
* 12724 112
= 16957 2275
refl 16956
law 16959
subst 16958 2201 1601 14219 16960
= 1 16957
spec 14226 17 14227
subst 16962 16956 16945 16963 16960
subst 16947 16956 16954 16961 16964
subst 16947 16954 16948 16955 16965
subst 16947 16948 13722 16953 16966
= 16942 2479
= 343 2275
spec 66 17 2772
spec 16969 5 16970
refl 16936
law 16972
subst 16968 69 14378 16971 16973
subst 16944 16945 13722 16967 16974
subst 16943 16936 13722 16975 16973
* 17 343
= 14442 16977
spec 4788 17 4789
spec 16978 450 16979
= 16940 3648
refl 16939
law 16982
subst 16981 69 14378 16971 16983
subst 16941 14812 13722 16980 16984
subst 16941 13722 16936 16976 16985
= 1 16940
= 10258 776
+ 776 450
= 16989 809
* 343 598
= 16991 127
imp 11422 16992
imp 13011 16993
imp 13076 16994
imp 16990 16995
imp 13050 16996
+ 809 598
= 16998 944
= 3096 1042
imp 17000 89
all 17001
imp 17002 89
+ 1047 776
= 17 17004
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
imp 17003 17009
imp 17010 89
imp 17011 89
imp 1038 17012
imp 17013 89
imp 17014 89
imp 271 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
all 17021
imp 17022 89
= 3865 450
imp 12629 17024
imp 1104 17025
imp 17023 17026
imp 16999 17027
imp 13115 17028
all 17029
+ 944 605
= 17031 907
imp 12586 1106
imp 5206 17033
imp 3142 17034
imp 17032 17035
imp 13225 17036
all 17037
all 17038
= 809 0
imp 13238 17040
* 59 1039
= 17042 17
imp 17043 89
imp 1013 17044
imp 17045 89
imp 17046 89
imp 13304 17047
imp 17048 89
imp 17049 89
imp 13280 17050
imp 17051 89
imp 17052 89
imp 13246 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
imp 13244 17067
imp 17068 89
imp 17041 17069
imp 17070 89
imp 1013 12957
imp 5327 17072
imp 5303 17073
imp 5268 17074
imp 17071 17075
all 17076
all 17077
all 17078
= 13337 1039
imp 17080 89
all 17081
imp 17082 89
imp 17083 1022
+ 1039 1
= 17085 1068
imp 17086 89
all 17087
imp 17088 89
+ 3107 112
= 17090 3586
= 648 13255
imp 17092 89
all 17093
imp 17094 89
+ 13260 127
= 17 17096
imp 17097 89
all 17098
imp 17099 89
imp 17100 89
imp 17095 17101
imp 17102 89
imp 17103 89
imp 13253 17104
imp 17105 89
imp 17106 89
imp 271 17107
imp 17108 89
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17115 1110
imp 17116 89
imp 17117 89
imp 13381 17118
imp 17119 89
imp 17120 89
imp 17091 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
imp 17132 89
all 17133
imp 17134 89
imp 17089 17135
imp 17136 89
imp 17084 17137
imp 17138 89
imp 5475 1375
imp 5451 17140
imp 5416 17141
imp 17139 17142
all 17143
all 17144
all 17145
all 17146
+ 5276 1
= 17148 598
imp 17149 89
all 17150
imp 17151 89
imp 17152 1022
= 1024 1031
imp 17154 89
all 17155
imp 17156 89
= 1029 3945
v n23
= 169 17159
imp 17160 89
all 17161
imp 17162 89
imp 17163 310
all 17164
all 17165
* 12133 5
s 17167
= 915 17168
imp 17169 89
all 17170
imp 17171 89
* 1 17168
+ 17173 450
= 17 17174
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
imp 17172 17179
imp 17180 89
imp 17181 89
imp 17166 17182
imp 17183 89
imp 17184 89
imp 271 17185
imp 17186 89
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
imp 17193 1113
imp 17194 89
imp 17195 89
imp 17158 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
all 17208
imp 17209 89
imp 17157 17210
imp 17211 89
imp 17153 17212
imp 17213 89
= 905 1068
imp 5681 1376
imp 17215 17216
imp 17214 17217
all 17218
all 17219
all 17220
all 17221
all 17222
spec 1385 776 2772
spec 17223 605 17224
spec 17147 450 17225
spec 17079 127 17226
spec 17039 112 17227
spec 17030 17 17228
spec 16997 5 17229
mp 12985 17230 2772
mp 16988 17231 2772
mp 13011 17232 2772
mp 1471 17233 2772
mp 1752 17234 2772
subst 16987 16939 112 17235 16983
subst 7963 16939 16936 16986 17236
imp 5260 13019
imp 5327 13026
imp 17239 89
imp 17240 89
imp 5303 17241
imp 17242 89
imp 17243 89
imp 5268 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
imp 5266 17258
imp 17259 89
imp 17238 17260
imp 17261 89
imp 5408 13084
imp 5475 13091
imp 17264 89
imp 17265 89
imp 5451 17266
imp 17267 89
imp 17268 89
imp 5416 17269
imp 17270 89
imp 17271 89
all 17272
imp 17273 89
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
all 17281
imp 17282 89
imp 5414 17283
imp 17284 89
imp 17263 17285
imp 17286 89
* 343 605
= 17288 127
imp 11422 17289
imp 13011 17290
imp 13076 17291
imp 16990 17292
imp 17287 17293
imp 5638 13129
imp 5705 13201
imp 17296 89
imp 17297 89
imp 5681 17298
imp 17299 89
imp 17300 89
imp 5646 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
imp 5644 17315
imp 17316 89
imp 17295 17317
imp 17318 89
= 1105 450
imp 12629 17320
imp 1104 17321
imp 17023 17322
imp 16999 17323
imp 17319 17324
all 17325
imp 13128 17040
imp 13195 17047
imp 17328 89
imp 17329 89
imp 13171 17330
imp 17331 89
imp 17332 89
imp 13137 17333
imp 17334 89
imp 17335 89
all 17336
imp 17337 89
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
all 17345
imp 17346 89
imp 13135 17347
imp 17348 89
imp 17327 17349
imp 17350 89
imp 12586 12957
imp 5206 17352
imp 3142 17353
imp 17032 17354
imp 17351 17355
all 17356
all 17357
= 944 0
imp 13238 17359
* 59 1068
= 17361 17
imp 17362 89
imp 1013 17363
imp 17364 89
imp 17365 89
imp 13304 17366
imp 17367 89
imp 17368 89
imp 13280 17369
imp 17370 89
imp 17371 89
imp 13246 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
all 17384
imp 17385 89
imp 13244 17386
imp 17387 89
imp 17360 17388
imp 17389 89
imp 1013 13022
imp 5327 17391
imp 5303 17392
imp 5268 17393
imp 17390 17394
all 17395
all 17396
all 17397
spec 17147 598 17225
spec 17398 127 17399
spec 17358 112 17400
spec 17326 17 17401
spec 17294 5 17402
mp 17262 17403 2772
mp 16988 17404 2772
mp 13011 17405 2772
mp 1471 17406 2772
mp 1752 17407 2772
subst 16938 112 16936 17237 17408
= 1 16937
* 14378 598
spec 16978 598 16979
= 16937 4795
refl 14877
law 17414
subst 17413 69 14378 16971 17415
subst 16938 17411 14805 17412 17416
subst 17410 14877 14805 17417 17415
* 598 14378
* 605 3228
= 17420 1
* 5 12724
* 17 8624
= 17423 70
refl 17422
law 17425
subst 17424 12724 7964 12735 17426
* 1557 17
spec 14410 17 14411
* 2477 17
* 8632 112
= 17431 2275
refl 17430
law 17433
subst 17432 2477 1557 14526 17434
= 1 17431
spec 14665 17 14666
subst 17436 17430 17419 17437 17434
subst 17421 17430 17428 17435 17438
subst 17421 17428 17422 17429 17439
subst 17421 17422 14805 17427 17440
= 16934 2984
* 598 69
refl 17443
law 17444
subst 17442 69 14378 16971 17445
subst 16935 17419 14805 17441 17446
subst 16935 14805 14877 17418 17447
subst 16935 14877 16936 17409 17448
subst 16933 69 193 2772 17449
mp 16920 16932 17450
mp 16917 2772 17451
intro 17452
gen 17453
mp 16872 16916 17454
intro 17455
dne 17456
mp 16869 2772 17457
intro 17458
gen 17459
mp 16867 16868 17460
intro 17461
dne 17462
mp 16865 2772 17463
intro 17464
gen 17465
mp 11424 11425 17466
intro 17467
dne 17468
mp 7962 2772 17469
intro 17470
gen 17471
mp 11424 11425 17472
intro 17473
dne 17474
mp 37 2772 17475
intro 17476
gen 17477
mp 1433 10111 17478
intro 17479
dne 17480
mp 104 2772 17481
intro 17482
spec 11019 1 11020
mp 1428 17484 2772
mp 1550 17485 2772
subst 243 1 0 17486 7820
subst 3040 0 1 17487 11023
mp 104 2772 17488
intro 17489
mp 10089 17483 17490
intro 17491
dne 17492
intro 17493
intro 17494
gen 17495
gen 17496
gen 17497
gen 17498
mp 1556 16864 17499
intro 17500
mp 1391 2772 2772
intro 17502
intro 17503
mp 1418 2772 17504
intro 17505
dne 17506
mp 1390 17507 2772
intro 17508
intro 17509
gen 17510
gen 17511
gen 17512
mp 1424 17501 17513
intro 17514
mp 1131 2772 2772
intro 17516
intro 17517
mp 1133 2772 17518
intro 17519
dne 17520
spec 1026 112 2772
mp 906 17522 2772
intro 17523
mp 1028 17521 17524
= 16939 112
= 16940 127
* 7416 605
= 17528 450
* 2361 776
= 17530 598
* 5945 809
= 17532 1
= 1 605
= 5256 1042
imp 17535 89
all 17536
imp 17537 89
+ 1047 809
= 17 17539
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 17538 17544
imp 17545 89
imp 17546 89
imp 1038 17547
imp 17548 89
imp 17549 89
imp 271 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
= 5404 3117
imp 17559 89
all 17560
imp 17561 89
+ 3122 944
= 17 17563
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
imp 17562 17568
imp 17569 89
imp 17570 89
imp 3114 17571
imp 17572 89
imp 17573 89
imp 271 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
= 751 3117
imp 17583 89
all 17584
imp 17585 89
+ 3122 112
= 17 17587
imp 17588 89
all 17589
imp 17590 89
imp 17591 89
imp 17586 17592
imp 17593 89
imp 17594 89
imp 3114 17595
imp 17596 89
imp 17597 89
imp 271 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17606 16293
imp 17582 17607
= 751 5278
imp 17609 89
all 17610
imp 17611 89
+ 5283 112
= 17 17613
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
imp 17612 17618
imp 17619 89
imp 17620 89
imp 5275 17621
imp 17622 89
imp 17623 89
imp 271 17624
imp 17625 89
imp 17626 89
all 17627
imp 17628 89
imp 17629 89
all 17630
imp 17631 89
imp 17632 104
imp 5475 17633
all 17634
spec 1373 944 2772
spec 17635 598 17636
spec 17608 17 17637
mp 17558 17638 2772
mp 1067 17639 2772
refl 598
law 17641
subst 17534 598 17 17640 17642
* 3335 809
= 17644 112
= 1 598
= 3096 1079
imp 17647 89
all 17648
imp 17649 89
+ 1084 776
= 17 17651
imp 17652 89
all 17653
imp 17654 89
imp 17655 89
imp 17650 17656
imp 17657 89
imp 17658 89
imp 1075 17659
imp 17660 89
imp 17661 89
imp 271 17662
imp 17663 89
imp 17664 89
all 17665
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
= 751 1042
imp 17671 89
all 17672
imp 17673 89
+ 1047 112
= 17 17675
imp 17676 89
all 17677
imp 17678 89
imp 17679 89
imp 17674 17680
imp 17681 89
imp 17682 89
imp 1038 17683
imp 17684 89
imp 17685 89
imp 271 17686
imp 17687 89
imp 17688 89
all 17689
imp 17690 89
imp 17691 89
all 17692
imp 17693 89
= 598 1
imp 17694 17695
imp 17558 17696
imp 17606 104
imp 5327 17698
all 17699
spec 1373 809 2772
spec 17700 450 17701
spec 17697 5 17702
mp 17670 17703 2772
mp 1104 17704 2772
refl 450
law 17706
subst 17646 450 5 17705 17707
* 70 809
= 17709 112
= 1017 1446
imp 17711 89
all 17712
imp 17713 89
+ 1451 605
= 17 17715
imp 17716 89
all 17717
imp 17718 89
imp 17719 89
imp 17714 17720
imp 17721 89
imp 17722 89
imp 1443 17723
imp 17724 89
imp 17725 89
imp 271 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
= 3096 1808
imp 17735 89
all 17736
imp 17737 89
+ 1813 776
= 17 17739
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
imp 17738 17744
imp 17745 89
imp 17746 89
imp 1805 17747
imp 17748 89
imp 17749 89
imp 271 17750
imp 17751 89
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
= 450 1
imp 12530 17759
imp 17758 17760
= 751 1079
imp 17762 89
all 17763
imp 17764 89
+ 1084 112
= 17 17766
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
imp 17765 17771
imp 17772 89
imp 17773 89
imp 1075 17774
imp 17775 89
imp 17776 89
imp 271 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
imp 17785 104
imp 1104 17786
all 17787
spec 1373 605 2772
spec 17788 127 17789
spec 17761 1 17790
mp 17734 17791 2772
imp 597 310
all 17793
all 17794
* 384 5
s 17796
= 648 17797
imp 17798 89
all 17799
imp 17800 89
* 1 17797
+ 17802 127
= 17 17803
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
imp 17801 17808
imp 17809 89
imp 17810 89
imp 17795 17811
imp 17812 89
imp 17813 89
imp 271 17814
imp 17815 89
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
+ 809 605
= 1029 17823
+ 1 776
= 9002 17825
= 127 776
imp 17826 17827
= 8663 13
= 450 5
imp 17829 17830
all 17831
spec 46 112 2772
spec 17832 605 17833
spec 17828 809 17834
+ 944 127
= 17836 1
+ 944 776
= 1 17838
refl 17823
law 17840
subst 17839 17823 944 2772 17841
subst 17837 944 17823 17842 2772
mp 17824 17835 17843
subst 17822 112 605 17844 2772
mp 12586 17792 17845
refl 127
law 17847
subst 2354 127 1 17846 17848
subst 17710 1 127 17849 2772
subst 17645 5 450 17708 17850
subst 17533 17 598 17643 17851
intro 17852
mp 1106 2772 2772
intro 17854
intro 17855
mp 1108 2772 17856
intro 17857
dne 17858
mp 1106 17853 17859
intro 17860
mp 1013 2772 2772
intro 17862
intro 17863
mp 1108 2772 17864
intro 17865
dne 17866
mp 1013 17861 17867
intro 17868
mp 1109 2772 2772
intro 17870
intro 17871
mp 1111 2772 17872
intro 17873
dne 17874
mp 1109 17869 17875
intro 17876
mp 1104 2772 2772
intro 17878
intro 17879
mp 1111 2772 17880
intro 17881
dne 17882
mp 1104 17877 17883
intro 17884
mp 1112 2772 2772
intro 17886
intro 17887
mp 1114 2772 17888
intro 17889
dne 17890
mp 1112 17885 17891
intro 17892
mp 1067 2772 2772
intro 17894
intro 17895
mp 1114 2772 17896
intro 17897
dne 17898
mp 1067 17893 17899
intro 17900
mp 1115 2772 2772
intro 17902
intro 17903
mp 1117 2772 17904
intro 17905
dne 17906
mp 1115 17901 17907
intro 17908
mp 1030 2772 2772
intro 17910
intro 17911
mp 1117 2772 17912
intro 17913
dne 17914
mp 1030 17909 17915
intro 17916
mp 1118 17917 2772
mp 17531 2772 17918
intro 17919
gen 17920
mp 1120 2772 17921
intro 17922
dne 17923
mp 17529 2772 17924
intro 17925
gen 17926
mp 1123 2772 17927
intro 17928
dne 17929
mp 17527 2772 17930
intro 17931
gen 17932
mp 1126 2772 17933
intro 17934
dne 17935
mp 17526 2772 17936
intro 17937
gen 17938
mp 1129 17525 17939
intro 17940
dne 17941
intro 17942
intro 17943
intro 17944
intro 17945
intro 17946
gen 17947
gen 17948
gen 17949
gen 17950
gen 17951
gen 17952
gen 17953
mp 1386 17515 17954
intro 17955
imp 2307 310
all 17957
all 17958
imp 17959 7753
imp 17960 89
imp 17961 89
imp 271 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
imp 17967 89
all 17968
imp 17969 89
imp 17959 2326
imp 17971 89
imp 17972 89
imp 271 17973
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
imp 17981 104
imp 17970 17982
all 17983
all 17984
imp 1373 17985
all 17986
imp 1271 104
imp 1212 17988
all 17989
all 17990
ind 1373
spec 1272 1 2772
mp 1271 17993 2772
subst 243 1 51 17994 7820
spec 1272 5 2772
mp 1212 17996 2772
subst 3040 51 1 17995 17997
intro 17998
intro 17999
gen 18000
gen 18001
mp 17991 17992 18002
= 17 389
imp 18004 89
imp 1013 18005
imp 18006 89
imp 18007 89
all 18008
imp 2777 310
all 18010
all 18011
imp 18012 7531
imp 18013 89
imp 18014 89
imp 271 18015
imp 18016 89
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
= 5 657
imp 18024 89
imp 16903 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
imp 18023 18030
spec 1341 17 2772
spec 18031 5 18032
mp 17970 18033 2772
= 17 657
imp 18035 89
imp 16903 18036
imp 18037 89
imp 18038 89
all 18039
imp 18012 7507
imp 18041 89
imp 18042 89
imp 271 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
imp 7548 310
all 18052
all 18053
imp 18054 7592
imp 18055 89
imp 18056 89
imp 271 18057
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
all 18063
imp 18064 89
= 5 11517
imp 18066 89
imp 11422 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 18065 18072
spec 1341 112 2772
spec 18073 5 18074
mp 18051 18075 2772
= 8101 1
mp 18035 2772 2772
intro 18078
intro 18079
mp 18037 2772 18080
intro 18081
dne 18082
subst 2500 17 657 18083 7973
= 8101 11517
imp 11422 3040
imp 1728 18086
imp 12629 104
imp 1495 18088
all 18089
spec 18090 5 2772
spec 18087 1 18091
= 112 654
imp 18093 89
imp 1752 18094
mp 1752 2772 2772
intro 18096
intro 18097
mp 18095 2772 18098
intro 18099
dne 18100
mp 1752 18092 18101
mp 16903 2772 2772
intro 18103
intro 18104
mp 18037 2772 18105
intro 18106
dne 18107
mp 16903 18102 18108
refl 654
law 18110
subst 18085 5 1 18109 18111
subst 18077 657 17 18084 18112
mp 18093 2772 2772
intro 18114
intro 18115
mp 18095 2772 18116
intro 18117
dne 18118
subst 7963 654 17 18113 18119
mp 7962 2772 18120
intro 18121
gen 18122
mp 18040 18076 18123
intro 18124
dne 18125
mp 37 2772 18126
intro 18127
gen 18128
mp 18009 18034 18129
intro 18130
dne 18131
intro 18132
intro 18133
gen 18134
gen 18135
intro 18136
gen 18137
mp 17987 18003 18138
mp 1374 17956 18139
intro 18140
imp 1297 254
all 18142
imp 1344 18143
all 18144
imp 1271 254
all 18146
ind 1344
spec 329 0 2772
subst 254 51 1 17995 18149
intro 18150
gen 18151
mp 18147 18148 18152
= 5 389
imp 18154 89
imp 1013 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
imp 17981 18160
spec 1341 5 2772
spec 18161 1 18162
mp 1297 18163 2772
subst 10688 5 1332 2772 10949
= 250 384
imp 18166 89
all 18167
imp 18168 89
= 250 647
imp 18170 89
all 18171
imp 18172 89
= 250 654
imp 18174 89
all 18175
imp 18176 89
imp 254 18177
imp 18173 18178
spec 341 168 2772
spec 18179 1 18180
spec 329 17 2772
mp 18169 18181 18182
imp 1013 254
spec 18184 1 2772
mp 1331 18185 2772
mp 254 18183 18186
subst 254 1332 5 18165 18187
intro 18188
mp 1333 2772 2772
intro 18190
intro 18191
mp 1335 2772 18192
intro 18193
dne 18194
mp 1333 18189 18195
intro 18196
mp 1331 2772 2772
intro 18198
intro 18199
mp 1335 2772 18200
intro 18201
dne 18202
mp 1331 18197 18203
intro 18204
mp 1336 18205 2772
mp 334 2772 18206
intro 18207
gen 18208
mp 1338 18164 18209
intro 18210
dne 18211
intro 18212
gen 18213
intro 18214
gen 18215
mp 18145 18153 18216
mp 1345 18141 18217
intro 18218
imp 18009 89
= 112 657
imp 18221 89
imp 16903 18222
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
= 127 11517
imp 18228 89
imp 11422 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
spec 18232 1 2772
= 598 302
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
imp 300 18240
imp 18241 89
imp 8153 18242
imp 983 18243
all 18244
all 18245
imp 18246 8177
imp 18247 89
imp 18248 89
imp 8146 18249
imp 18250 89
imp 18251 89
all 18252
imp 18253 89
spec 16901 17 2772
= 293 8202
imp 18256 89
all 18257
imp 18258 89
+ 8207 291
= 450 18260
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
imp 18259 18265
imp 18266 89
imp 833 18267
imp 1301 18268
all 18269
all 18270
imp 18271 8116
imp 18272 89
imp 18273 89
imp 8200 18274
imp 18275 89
spec 18252 5 2772
+ 17797 1
= 18278 8246
imp 18279 89
all 18280
imp 18281 89
+ 8251 17796
= 598 18283
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
imp 18282 18288
imp 18289 89
imp 8243 18290
imp 8230 18291
= 293 8263
imp 18293 89
all 18294
imp 18295 89
+ 8268 291
= 605 18297
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
imp 18296 18302
imp 18303 89
imp 614 18304
imp 7548 18305
all 18306
spec 18307 5 2772
spec 18292 1 18308
mp 2307 18309 8316
mp 833 18310 2772
intro 18311
intro 18312
gen 18313
gen 18314
mp 18271 2772 18315
mp 8115 18316 2772
intro 18317
mp 18273 8226 18318
intro 18319
mp 18276 18277 18320
intro 18321
mp 18254 18255 18322
intro 18323
mp 16903 2772 18324
+ 1306 1
= 18326 8334
imp 18327 89
all 18328
imp 18329 89
+ 8339 1305
= 112 18331
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
imp 18330 18336
imp 18337 89
spec 8388 657 8457
mp 8359 18339 2772
+ 988 1
= 18341 8361
imp 18342 89
all 18343
imp 18344 89
+ 8366 987
= 127 18346
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
imp 18345 18351
imp 18352 89
imp 8482 18353
imp 8467 18354
imp 2307 18268
all 18356
spec 18357 127 2772
spec 18355 1 18358
mp 8463 18359 8501
mp 8115 18360 2772
mp 18338 18340 18361
mp 18221 18325 18362
intro 18363
mp 18224 18235 18364
intro 18365
mp 18234 2772 18366
intro 18367
gen 18368
mp 8117 8131 18369
intro 18370
dne 18371
intro 18372
mp 1287 2772 8518
intro 18374
dne 18375
mp 1285 18373 18376
intro 18377
mp 866 2772 2772
intro 18379
intro 18380
mp 1287 2772 18381
intro 18382
dne 18383
mp 866 18378 18384
intro 18385
mp 1288 2772 2772
intro 18387
intro 18388
mp 1290 2772 18389
intro 18390
dne 18391
mp 1288 18386 18392
intro 18393
mp 1290 2772 8542
intro 18395
dne 18396
mp 271 18394 18397
intro 18398
mp 1291 18399 2772
mp 18227 2772 18400
intro 18401
gen 18402
mp 1293 2772 18403
intro 18404
dne 18405
mp 18220 2772 18406
intro 18407
gen 18408
mp 1296 2772 18409
intro 18410
dne 18411
intro 18412
gen 18413
gen 18414
mp 1342 18219 18415
intro 18416
mp 1261 2772 16820
intro 18418
dne 18419
mp 1259 16817 18420
intro 18421
mp 313 2772 2772
intro 18423
intro 18424
mp 1261 2772 18425
intro 18426
dne 18427
mp 313 18422 18428
intro 18429
mp 1262 2772 2772
intro 18431
intro 18432
mp 1264 2772 18433
intro 18434
dne 18435
mp 1262 18430 18436
intro 18437
mp 1264 2772 8542
intro 18439
dne 18440
mp 271 18438 18441
intro 18442
mp 1265 18443 2772
mp 16749 2772 18444
intro 18445
gen 18446
mp 1267 2772 18447
intro 18448
dne 18449
mp 16748 2772 18450
intro 18451
gen 18452
mp 1270 2772 18453
intro 18454
dne 18455
intro 18456
gen 18457
mp 1273 18417 18458
intro 18459
imp 204 89
spec 645 1 2772
spec 644 5 18462
mp 18461 18463 2772
mp 186 2772 18464
intro 18465
dne 18466
intro 18467
gen 18468
gen 18469
mp 1247 18460 18470
intro 18471
imp 275 1151
= 1153 450
imp 1728 1221
imp 18475 89
imp 18476 89
imp 18474 18477
imp 18478 89
imp 18479 89
all 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 16695 18491
imp 18492 89
imp 18473 18493
imp 18494 89
* 55 51
= 18496 1
+ 0 5
= 18498 5
+ 0 17
= 18500 17
= 18496 5
imp 16699 1151
= 2 112
imp 18504 89
all 18505
imp 18506 89
= 1153 598
imp 943 1221
imp 18509 89
imp 18510 89
imp 18508 18511
imp 18512 89
imp 18513 89
all 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
imp 18507 18525
imp 18526 89
imp 18503 18527
imp 18528 89
imp 18502 18529
imp 1331 18530
imp 325 18531
imp 1369 18532
imp 18501 18533
= 1153 112
= 648 0
imp 18536 89
all 18537
imp 18538 89
imp 18539 1151
= 2 127
imp 18541 89
all 18542
imp 18543 89
= 1153 605
imp 1471 1221
imp 18546 89
imp 18547 89
imp 18545 18548
imp 18549 89
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
all 18560
imp 18561 89
imp 18544 18562
imp 18563 89
imp 18540 18564
imp 18565 89
imp 1214 18566
imp 1013 18567
imp 1212 18568
imp 11164 18569
imp 18535 18570
all 18571
+ 0 127
= 18573 127
= 915 0
imp 18575 89
all 18576
imp 18577 89
imp 18578 1151
= 2 450
imp 18580 89
all 18581
imp 18582 89
= 1153 776
imp 1833 1221
imp 18585 89
imp 18586 89
imp 18584 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 18592 89
all 18593
imp 18594 89
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 18583 18601
imp 18602 89
imp 18579 18603
imp 18604 89
imp 1214 18605
imp 16903 18606
imp 1212 18607
imp 1188 18608
imp 18574 18609
all 18610
all 18611
= 2665 0
imp 18613 89
all 18614
imp 18615 89
imp 18616 1151
= 2 598
imp 18618 89
all 18619
imp 18620 89
= 1153 809
imp 2701 1221
imp 18623 89
imp 18624 89
imp 18622 18625
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
all 18631
imp 18632 89
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
imp 18621 18639
imp 18640 89
imp 18617 18641
imp 18642 89
imp 1214 18643
imp 1013 18644
imp 1212 18645
imp 1728 18646
imp 18474 18647
all 18648
all 18649
all 18650
= 1017 0
imp 18652 89
all 18653
imp 18654 89
imp 18655 1022
= 2 605
imp 18657 89
all 18658
imp 18659 89
= 1153 944
imp 1212 1110
imp 18662 89
imp 18663 89
imp 1067 18664
imp 18665 89
imp 18666 89
imp 18661 18667
imp 18668 89
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 18660 18681
imp 18682 89
imp 18656 18683
imp 18684 89
imp 1015 18685
imp 1013 18686
imp 1212 18687
imp 943 18688
imp 18508 18689
all 18690
all 18691
all 18692
all 18693
spec 11379 0 11380
spec 18694 51 18695
spec 18651 5 18696
spec 18612 1 18697
spec 18572 51 18698
spec 18534 1 18699
spec 3 5 2772
mp 18499 18700 18701
mp 858 18702 2772
mp 325 18703 2772
mp 858 18704 2772
* 257 51
= 18706 1
= 18706 52
refl 18496
law 18709
subst 18708 55 1 5778 18710
subst 18707 52 1 11396 18711
mp 18497 18705 18712
mp 18495 2772 18713
intro 18714
gen 18715
mp 902 11105 18716
intro 18717
dne 18718
gen 18719
mp 1243 18472 18720
intro 18721
spec 181 598 2772
= 5176 5
imp 18724 89
all 18725
imp 18726 89
= 3096 5
imp 18728 89
all 18729
imp 18730 89
imp 18727 18731
imp 5174 18732
= 5256 17
imp 18734 89
all 18735
imp 18736 89
= 5256 5
imp 18738 89
all 18739
imp 18740 89
imp 108 18741
imp 18737 18742
all 18743
spec 125 859 2772
spec 18744 450 18745
spec 18733 598 18746
mp 1021 18747 2772
mp 1028 18748 17524
mp 11299 18723 18749
intro 18750
dne 18751
intro 18752
mp 1023 2772 18753
+ 776 598
= 18755 809
imp 12629 3867
imp 18757 89
imp 18758 89
imp 2725 18759
imp 18760 89
imp 18761 89
imp 2701 18762
imp 18763 89
imp 18764 89
imp 18756 18765
imp 18766 89
imp 18767 89
all 18768
imp 18769 89
imp 18770 89
all 18771
imp 18772 89
imp 18773 89
all 18774
imp 18775 89
spec 1128 112 2772
+ 605 450
= 18778 776
= 1017 1808
imp 18780 89
all 18781
imp 18782 89
+ 1813 605
= 17 18784
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
imp 18783 18789
imp 18790 89
imp 18791 89
imp 1805 18792
imp 18793 89
imp 18794 89
imp 271 18795
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
imp 18800 89
all 18801
imp 18802 89
imp 13077 89
imp 11422 18804
imp 18805 89
imp 18806 89
imp 1857 18807
imp 18808 89
imp 18809 89
imp 18803 18810
imp 18811 89
imp 18812 89
imp 18779 18813
imp 18814 89
imp 18815 89
all 18816
imp 18817 89
imp 18818 89
all 18819
imp 18820 89
spec 18774 17 2772
= 9670 605
imp 1443 5367
imp 18824 89
imp 18825 89
imp 271 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 13013 89
imp 16903 18835
imp 18836 89
imp 18837 89
imp 943 18838
imp 18839 89
imp 18840 89
imp 18834 18841
imp 18842 89
imp 18843 89
imp 18823 18844
imp 18845 89
imp 18846 89
all 18847
imp 18848 89
spec 18819 5 2772
spec 18847 1 2772
mp 906 2772 2772
mp 943 2772 2772
mp 979 2772 2772
mp 1015 17862 2772
intro 18855
mp 1394 18854 18856
intro 18857
mp 1397 18853 18858
intro 18859
mp 1400 18852 18860
intro 18861
mp 1403 18851 18862
intro 18863
mp 18849 18850 18864
intro 18865
mp 18821 18822 18866
intro 18867
mp 18776 18777 18868
intro 18869
intro 18870
mp 1131 18754 18871
intro 18872
intro 18873
intro 18874
intro 18875
intro 18876
intro 18877
gen 18878
gen 18879
gen 18880
gen 18881
gen 18882
gen 18883
gen 18884
mp 1146 18722 18885
intro 18886
imp 1297 89
all 18888
imp 18889 89
imp 903 18890
all 18891
imp 1271 89
all 18893
imp 18894 89
ind 903
spec 18893 51 2772
mp 325 18897 2772
intro 18898
mp 18895 18896 18899
imp 17981 89
all 18901
imp 18902 89
spec 18901 58 2772
* 649 112
s 18905
+ 18906 1
= 18907 2312
imp 18908 89
all 18909
imp 18910 89
+ 2317 18905
= 17 18912
imp 18913 89
all 18914
imp 18915 89
imp 18916 89
imp 18911 18917
imp 18918 89
imp 18919 89
imp 17959 18920
imp 18921 89
imp 18922 89
imp 271 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
imp 1331 18931
spec 899 5 2772
spec 18932 1 18933
mp 858 18934 2772
mp 897 18904 18935
intro 18936
mp 18903 2772 18937
intro 18938
gen 18939
mp 902 2772 18940
intro 18941
dne 18942
intro 18943
gen 18944
mp 18892 18900 18945
mp 904 18887 18946
intro 18947
* 649 127
s 18949
+ 18950 1
= 18951 2312
imp 18952 89
all 18953
imp 18954 89
+ 2317 18949
= 17 18956
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
imp 18955 18961
imp 18962 89
imp 18963 89
imp 17959 18964
imp 18965 89
imp 18966 89
imp 271 18967
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
all 18973
imp 18974 89
* 859 450
s 18976
+ 18977 1
= 18978 2783
imp 18979 89
all 18980
imp 18981 89
+ 2788 18976
= 17 18983
imp 18984 89
all 18985
imp 18986 89
imp 18987 89
imp 18982 18988
imp 18989 89
imp 18990 89
imp 18012 18991
imp 18992 89
imp 18993 89
imp 271 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
imp 18990 15704
imp 19003 89
imp 19004 89
all 19005
imp 19006 89
imp 19007 89
all 19008
* 384 17
spec 15724 19010 15749
* 1016 598
s 19012
+ 19013 1
= 19014 7554
imp 19015 89
all 19016
imp 19017 89
+ 7559 19012
= 17 19019
imp 19020 89
all 19021
imp 19022 89
imp 19023 89
imp 19018 19024
imp 19025 89
imp 19026 89
imp 18054 19027
imp 19028 89
imp 19029 89
imp 271 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
* 952 605
s 19039
+ 19040 1
= 19041 4831
imp 19042 89
all 19043
imp 19044 89
+ 4836 19039
= 17 19046
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
imp 19045 19051
imp 19052 89
imp 19053 89
imp 9996 19054
imp 19055 89
imp 19056 89
imp 271 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
= 450 302
imp 19066 89
all 19067
imp 19068 89
imp 19069 89
imp 300 19070
imp 19071 89
imp 8124 19072
imp 7548 19073
all 19074
all 19075
= 112 19019
imp 19077 89
all 19078
imp 19079 89
imp 19080 89
imp 19018 19081
imp 19082 89
imp 19083 89
imp 19076 19084
imp 19085 89
imp 19086 89
imp 15813 19087
imp 19088 89
imp 19089 89
all 19090
imp 19091 89
spec 19063 5 2772
spec 19090 1 2772
= 293 15902
imp 19095 89
all 19096
imp 19097 89
+ 15907 291
= 598 19099
imp 19100 89
all 19101
imp 19102 89
imp 19103 89
imp 19098 19104
imp 19105 89
spec 15955 58 15959
mp 15919 19107 15968
= 18278 15925
imp 19109 89
all 19110
imp 19111 89
+ 15930 17796
= 605 19113
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
imp 19112 19118
imp 19119 89
imp 15988 19120
imp 15973 19121
= 293 16004
imp 19123 89
all 19124
imp 19125 89
+ 16009 291
= 776 19127
imp 19128 89
all 19129
imp 19130 89
imp 19131 89
imp 19126 19132
imp 19133 89
imp 785 19134
imp 948 19135
all 19136
spec 19137 5 2772
spec 19122 1 19138
mp 983 19139 2772
mp 15699 19140 16182
mp 19106 19108 19141
intro 19142
mp 983 19143 16204
mp 309 2772 19144
intro 19145
* 6 17
s 19147
+ 19148 1
= 19149 16213
imp 19150 89
all 19151
imp 19152 89
+ 16218 19147
= 450 19154
imp 19155 89
all 19156
imp 19157 89
imp 19158 89
imp 19153 19159
imp 19160 89
+ 918 1
= 19162 16229
imp 19163 89
all 19164
imp 19165 89
+ 16234 917
= 450 19167
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
imp 19166 19172
imp 19173 89
subst 19174 598 1 16424 2772
subst 19161 605 5 16227 19175
mp 309 2772 19176
intro 19177
mp 15900 19146 19178
intro 19179
dne 19180
intro 19181
intro 19182
gen 19183
gen 19184
mp 18012 2772 19185
mp 18990 19186 2772
intro 19187
mp 18993 15898 19188
intro 19189
mp 18996 19094 19190
intro 19191
mp 19092 19093 19192
intro 19193
intro 19194
mp 19003 2772 16448
intro 19196
dne 19197
mp 15703 19195 19198
intro 19199
mp 18990 2772 2772
intro 19201
intro 19202
mp 19003 2772 19203
intro 19204
dne 19205
mp 18990 19200 19206
intro 19207
mp 19004 19208 2772
mp 19065 2772 19209
intro 19210
gen 19211
mp 19006 2772 19212
intro 19213
dne 19214
mp 19038 2772 19215
intro 19216
gen 19217
mp 19009 19011 19218
intro 19219
dne 19220
intro 19221
mp 848 2772 16478
intro 19223
dne 19224
mp 765 19222 19225
intro 19226
mp 846 2772 2772
intro 19228
intro 19229
mp 848 2772 19230
intro 19231
dne 19232
mp 846 19227 19233
intro 19234
mp 849 2772 2772
intro 19236
intro 19237
mp 851 2772 19238
intro 19239
dne 19240
mp 849 19235 19241
intro 19242
mp 851 2772 8542
intro 19244
dne 19245
mp 271 19243 19246
intro 19247
mp 852 19248 2772
mp 19002 2772 19249
intro 19250
gen 19251
mp 854 2772 19252
intro 19253
dne 19254
mp 18975 2772 19255
intro 19256
gen 19257
mp 857 2772 19258
intro 19259
dne 19260
intro 19261
gen 19262
gen 19263
mp 900 18948 19264
intro 19265
* 384 605
s 19267
= 7 19268
imp 19269 89
all 19270
imp 19271 89
* 1 19268
+ 19273 5
= 776 19274
imp 19275 89
all 19276
imp 19277 89
imp 19278 89
imp 19272 19279
imp 19280 89
imp 19281 89
all 19282
imp 818 89
all 19284
imp 19285 89
= 944 283
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
imp 281 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
all 19296
spec 421 598 2772
spec 19297 450 19298
spec 19286 5 19299
= 169 19268
imp 19301 89
all 19302
imp 19303 89
+ 19273 17
= 776 19305
imp 19306 89
all 19307
imp 19308 89
imp 19309 89
imp 19304 19310
imp 19311 89
* 647 776
s 19313
= 7 19314
imp 19315 89
all 19316
imp 19317 89
* 1 19314
+ 19319 5
= 809 19320
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
imp 19318 19325
imp 19326 89
* 647 598
s 19328
= 169 19329
imp 19330 89
all 19331
imp 19332 89
* 1 19329
+ 19334 17
= 605 19335
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
imp 19333 19340
imp 19341 89
= 7 19329
imp 19343 89
all 19344
imp 19345 89
+ 19334 5
= 605 19347
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
imp 19346 19352
imp 19353 89
imp 19354 104
imp 19342 19355
* 649 605
s 19357
= 169 19358
imp 19359 89
all 19360
imp 19361 89
* 1 19358
+ 19363 17
= 776 19364
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 19362 19369
imp 19370 89
= 7 19358
imp 19372 89
all 19373
imp 19374 89
+ 19363 5
= 776 19376
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
imp 19375 19381
imp 19382 89
imp 19383 104
imp 19371 19384
all 19385
* 384 776
s 19387
= 169 19388
imp 19389 89
all 19390
imp 19391 89
* 1 19388
+ 19393 17
= 809 19394
imp 19395 89
all 19396
imp 19397 89
imp 19398 89
imp 19392 19399
imp 19400 89
= 7 19388
imp 19402 89
all 19403
imp 19404 89
+ 19393 5
= 809 19406
imp 19407 89
all 19408
imp 19409 89
imp 19410 89
imp 19405 19411
imp 19412 89
imp 19413 104
imp 19401 19414
all 19415
all 19416
= 944 548
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
imp 546 19422
imp 19423 89
= 944 703
imp 19425 89
all 19426
imp 19427 89
imp 19428 89
imp 702 19429
imp 19430 89
imp 19431 104
imp 19424 19432
all 19433
all 19434
all 19435
spec 716 450 2772
spec 19436 127 19437
spec 19417 17 19438
spec 19386 1 19439
spec 19356 5 19440
imp 19327 19354
imp 1890 19442
imp 769 16050
all 19444
spec 19445 17 2772
spec 19443 1 19446
mp 2069 19447 2772
mp 19281 19448 2772
mp 8243 19441 19449
mp 8430 19450 2772
subst 19327 1 5 19451 2772
mp 19312 2772 19452
intro 19453
gen 19454
mp 19283 19300 19455
intro 19456
dne 19457
intro 19458
intro 19459
intro 19460
gen 19461
gen 19462
gen 19463
gen 19464
gen 19465
gen 19466
gen 19467
mp 843 19266 19468
intro 19469
imp 449 240
imp 254 19471
all 19472
+ 450 17
+ 19474 1
= 19475 5
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
imp 19473 19480
imp 19481 89
imp 19482 89
imp 254 19483
imp 19484 89
imp 19485 89
all 19486
+ 1435 1
= 19488 5
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
imp 372 19493
imp 19494 89
imp 19495 89
imp 254 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
spec 382 113 2772
spec 19501 5 19502
imp 818 290
imp 1301 19504
all 19505
all 19506
imp 19507 89
imp 1357 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
all 19514
imp 19515 89
imp 785 736
imp 769 19517
all 19518
all 19519
imp 19520 89
all 19521
= 2671 5
imp 19523 89
all 19524
imp 19525 89
imp 10107 240
imp 254 19527
all 19528
= 1024 5
imp 19530 89
all 19531
imp 19532 89
imp 818 736
imp 1301 19534
all 19535
all 19536
imp 19537 89
all 19538
imp 19539 89
imp 19533 19540
imp 19529 19541
imp 254 19542
imp 16049 736
imp 597 19544
all 19545
all 19546
imp 19547 89
all 19548
imp 19549 89
imp 18727 19550
imp 372 19551
imp 254 19552
all 19553
= 907 607
imp 19555 89
all 19556
imp 19557 89
imp 19558 89
imp 604 19559
imp 19560 89
imp 19561 736
imp 597 19562
all 19563
all 19564
imp 19565 89
all 19566
imp 19567 89
imp 8293 19568
imp 372 19569
imp 254 19570
all 19571
all 19572
spec 749 127 2772
spec 19573 112 19574
spec 19554 17 19575
spec 19543 1 19576
mp 254 19577 2772
mp 19473 19578 2772
= 2671 19474
imp 19580 89
all 19581
imp 19582 89
= 1024 1435
imp 19584 89
all 19585
imp 19586 89
imp 19492 19533
imp 19587 19588
= 5176 17
imp 19590 89
all 19591
imp 19592 89
imp 108 18727
imp 19593 19594
all 19595
spec 125 127 2772
spec 19596 12843 19597
spec 19589 1 19598
= 12843 12843
spec 19581 5 2772
refl 12843
law 19602
mp 19600 19601 19603
intro 19604
mp 19583 19599 19605
mp 19479 19606 2772
mp 19526 19579 19607
imp 16049 290
imp 983 19609
all 19610
all 19611
imp 19612 89
imp 2537 19613
imp 19614 89
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
= 648 18906
imp 19622 89
all 19623
imp 19624 89
* 1 18906
+ 19626 127
= 5 19627
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
imp 19625 19632
imp 19633 89
= 127 15692
imp 19635 89
all 19636
imp 19637 89
imp 19638 89
imp 15690 19639
imp 19640 89
= 112 15692
imp 19642 89
all 19643
imp 19644 89
imp 19645 89
imp 15690 19646
imp 19647 89
imp 19641 19648
imp 1301 19649
all 19650
all 19651
imp 19652 89
imp 19634 19653
imp 19654 89
imp 19655 89
all 19656
imp 10107 502
imp 254 19658
all 19659
imp 3202 583
imp 254 19661
all 19662
* 859 127
s 19664
= 169 19665
imp 19666 89
all 19667
imp 19668 89
* 1 19665
+ 19670 17
= 5 19671
imp 19672 89
all 19673
imp 19674 89
imp 19675 89
imp 19669 19676
imp 19677 89
= 450 607
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
imp 604 19683
imp 19684 89
imp 19685 621
imp 983 19686
all 19687
all 19688
imp 19689 89
imp 19678 19690
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
imp 369 19695
imp 19663 19696
imp 579 19697
imp 369 454
imp 254 19699
all 19700
= 5 8423
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 8422 19706
imp 19707 89
= 598 778
imp 19709 89
all 19710
imp 19711 89
imp 19712 89
imp 775 19713
imp 19714 89
= 112 778
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
imp 775 19720
imp 19721 89
imp 19715 19722
imp 597 19723
all 19724
all 19725
imp 19726 89
imp 19708 19727
imp 19728 89
imp 19729 89
all 19730
imp 19731 89
imp 449 19732
imp 19701 19733
imp 445 19734
all 19735
spec 637 1 2772
spec 636 5 19737
spec 19736 112 19738
spec 19698 17 19739
mp 334 19740 2772
mp 19660 19741 2772
= 19488 17
imp 19743 89
all 19744
imp 19745 89
= 113 1435
imp 19747 89
all 19748
imp 19749 89
= 128 10258
imp 19751 89
all 19752
imp 19753 89
+ 10258 1
= 19755 5
imp 19756 89
all 19757
imp 19758 89
imp 19759 721
imp 19754 19760
= 2671 17
imp 19762 89
all 19763
imp 19764 89
imp 108 19526
imp 19765 19766
all 19767
spec 125 17 2772
spec 19768 19474 19769
spec 19761 5 19770
+ 17 450
= 19772 19474
spec 19748 450 2772
spec 8719 450 8720
mp 19773 19774 19775
intro 19776
mp 19750 19771 19777
mp 19746 19778 2772
mp 117 19742 19779
= 2665 1163
imp 19781 89
all 19782
imp 19783 89
+ 1168 598
= 17 19785
imp 19786 89
all 19787
imp 19788 89
imp 19789 89
imp 19784 19790
imp 19791 89
imp 16072 290
imp 1158 19793
all 19794
all 19795
imp 19796 89
imp 19792 19797
imp 19798 89
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
all 19803
imp 19804 89
spec 19803 1 2772
imp 818 19648
imp 1301 19807
all 19808
all 19809
imp 19810 89
imp 19634 19811
imp 19812 89
spec 19616 17 2772
mp 19634 2772 2772
= 450 15981
imp 19816 89
all 19817
imp 19818 89
imp 19819 89
imp 15979 19820
imp 19821 89
= 127 15981
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
imp 15979 19827
imp 19828 89
imp 19822 19829
imp 8289 19830
= 450 778
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
imp 775 19836
imp 19837 89
imp 19715 19838
imp 1158 19839
all 19840
spec 19841 5 2772
spec 19831 1 19842
mp 1301 19843 2772
* 384 809
s 19845
= 7 19846
imp 19847 89
all 19848
imp 19849 89
* 1 19846
+ 19851 5
= 944 19852
imp 19853 89
all 19854
imp 19855 89
imp 19856 89
imp 19850 19857
imp 19858 89
imp 19859 19822
imp 8289 19860
imp 16072 19715
imp 1158 19862
all 19863
spec 19864 5 2772
spec 19861 1 19865
mp 1301 19866 2772
mp 818 19867 2772
mp 19641 19844 19868
intro 19869
intro 19870
gen 19871
gen 19872
mp 19810 19815 19873
intro 19874
mp 19813 19814 19875
intro 19876
mp 19618 19806 19877
intro 19878
intro 19879
mp 19652 2772 2772
intro 19881
intro 19882
mp 19654 2772 19883
intro 19884
dne 19885
mp 19652 19880 19886
intro 19887
intro 19815
intro 19889
mp 19654 2772 19890
intro 19891
dne 19892
mp 19634 19888 19893
intro 19894
mp 19655 19895 2772
mp 19805 2772 19896
intro 19897
gen 19898
mp 19657 19780 19899
intro 19900
dne 19901
mp 19621 2772 19902
intro 19903
gen 19904
mp 19522 19608 19905
intro 19906
dne 19907
intro 19908
mp 19479 2772 2772
intro 19910
intro 19911
mp 19481 2772 19912
intro 19913
dne 19914
mp 19479 19909 19915
intro 19916
mp 19473 2772 2772
intro 19918
intro 19919
mp 19481 2772 19920
intro 19921
dne 19922
mp 19473 19917 19923
intro 19924
mp 19482 2772 2772
intro 19926
intro 19927
mp 19484 2772 19928
intro 19929
dne 19930
mp 19482 19925 19931
intro 19932
mp 254 2772 2772
intro 19934
intro 19935
mp 19484 2772 19936
intro 19937
dne 19938
mp 254 19933 19939
intro 19940
mp 19485 19941 2772
mp 19516 2772 19942
intro 19943
gen 19944
mp 19487 19503 19945
intro 19946
dne 19947
gen 19948
gen 19949
gen 19950
gen 19951
mp 802 19470 19952
intro 19953
= 169 127
imp 19955 89
all 19956
imp 19957 89
imp 785 19648
imp 19958 19959
all 19960
all 19961
imp 19962 89
all 19963
imp 19964 89
imp 369 19965
all 19966
spec 19966 5 2772
spec 92 5 2772
mp 11114 19968 19969
intro 19970
= 169 647
imp 19972 89
all 19973
imp 19974 89
imp 19975 19959
all 19976
all 19977
imp 19978 89
all 19979
imp 19980 89
imp 509 19981
imp 19966 19982
all 19983
imp 275 737
all 19985
all 19986
imp 19987 89
all 19988
imp 19989 89
imp 16695 19990
ind 19966
= 0 283
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
imp 281 19997
imp 19998 89
imp 15699 19999
imp 275 20000
all 20001
all 20002
spec 19988 0 2772
mp 20003 20004 16713
intro 20005
intro 20006
mp 19991 19992 20007
mp 369 2772 2772
= 169 649
imp 20010 89
all 20011
imp 20012 89
imp 818 621
imp 20013 20014
all 20015
all 20016
imp 20017 89
all 20018
imp 20019 89
imp 15988 89
all 20021
imp 785 89
all 20023
imp 20024 89
= 809 283
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
imp 281 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
all 20035
spec 421 450 2772
spec 20036 127 20037
spec 20025 5 20038
imp 16049 19722
imp 863 20040
all 20041
all 20042
imp 20043 89
all 20044
imp 20045 89
* 647 450
s 20047
= 169 20048
imp 20049 89
all 20050
imp 20051 89
* 1 20048
+ 20053 17
= 5 20054
imp 20055 89
all 20056
imp 20057 89
imp 20058 89
imp 20052 20059
imp 20060 89
imp 19838 19722
imp 769 20062
all 20063
all 20064
imp 20065 89
imp 20061 20066
imp 20067 89
imp 20068 89
all 20069
imp 10107 2353
imp 254 20071
all 20072
* 649 598
s 20074
= 169 20075
imp 20076 89
all 20077
imp 20078 89
* 1 20075
+ 20080 17
= 5 20081
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
imp 20079 20086
imp 20087 89
= 598 811
imp 20089 89
all 20090
imp 20091 89
imp 20092 89
imp 808 20093
imp 20094 89
= 112 811
imp 20096 89
all 20097
imp 20098 89
imp 20099 89
imp 808 20100
imp 20101 89
imp 20095 20102
imp 1301 20103
all 20104
all 20105
imp 20106 89
imp 20088 20107
imp 20108 89
imp 20109 89
all 20110
imp 20111 89
imp 10107 20112
imp 20073 20113
imp 5940 20114
= 59 605
imp 20116 89
all 20117
imp 20118 89
imp 369 20119
imp 254 20120
all 20121
= 5 19305
imp 20123 89
all 20124
imp 20125 89
imp 20126 89
imp 19304 20127
imp 20128 89
= 605 16042
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
imp 16040 20134
imp 20135 89
= 112 16042
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
imp 16040 20141
imp 20142 89
imp 20136 20143
imp 597 20144
all 20145
all 20146
imp 20147 89
imp 20129 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 3202 20153
imp 20122 20154
imp 5944 20155
all 20156
= 776 607
imp 20158 89
all 20159
imp 20160 89
imp 20161 89
imp 604 20162
imp 20163 89
imp 20164 621
imp 597 20165
all 20166
all 20167
imp 20168 89
imp 593 20169
imp 20170 89
imp 20171 89
all 20172
imp 20173 89
imp 369 20174
imp 586 20175
imp 579 20176
all 20177
all 20178
spec 637 5 2772
spec 20179 112 20180
spec 20157 17 20181
spec 20115 1 20182
mp 445 20183 2772
= 8 605
imp 20185 89
all 20186
imp 20187 89
imp 20188 2353
imp 254 20189
spec 20190 1 2772
mp 254 20191 2772
imp 19526 108
imp 9302 20193
spec 125 1 2772
spec 124 112 20195
spec 20194 450 20196
mp 449 20197 2772
mp 6880 20198 2772
mp 3202 20192 20199
intro 20200
intro 20201
gen 20202
mp 457 20184 20203
= 5176 127
imp 20205 89
all 20206
imp 20207 89
imp 8293 108
imp 16189 20209
spec 124 598 20195
spec 20210 112 20211
* 647 605
s 20213
= 7 20214
imp 20215 89
all 20216
imp 20217 89
* 1 20214
+ 20219 5
= 776 20220
imp 20221 89
all 20222
imp 20223 89
imp 20224 89
imp 20218 20225
imp 20226 89
= 8 776
imp 20228 89
all 20229
imp 20230 89
imp 20227 20231
= 8 809
imp 20233 89
all 20234
imp 20235 89
imp 818 20236
all 20237
= 8 944
imp 20239 89
all 20240
imp 20241 89
imp 19293 20242
all 20243
all 20244
spec 642 598 2772
spec 20245 450 20246
spec 20238 17 20247
spec 20232 1 20248
mp 15988 20249 2772
mp 20188 20212 20250
mp 20208 20251 2772
mp 449 20204 20252
imp 16072 20102
imp 2307 20254
all 20255
all 20256
imp 20257 89
all 20258
imp 20259 89
spec 20258 1 2772
= 5 450
imp 20262 89
= 751 605
imp 20264 89
all 20265
imp 20266 89
= 598 19406
imp 20268 89
all 20269
imp 20270 89
imp 20271 89
imp 19405 20272
imp 20273 89
= 127 19406
imp 20275 89
all 20276
imp 20277 89
imp 20278 89
imp 19405 20279
imp 20280 89
imp 20274 20281
imp 20267 20282
= 450 16042
imp 20284 89
all 20285
imp 20286 89
imp 20287 89
imp 16040 20288
imp 20289 89
imp 20136 20290
imp 983 20291
all 20292
spec 20293 5 2772
spec 20283 1 20294
mp 769 20295 2772
* 384 944
s 20297
= 7 20298
imp 20299 89
all 20300
imp 20301 89
* 1 20298
+ 20303 5
= 907 20304
imp 20305 89
all 20306
imp 20307 89
imp 20308 89
imp 20302 20309
imp 20310 89
imp 20311 20274
imp 20267 20312
imp 16096 20136
imp 983 20314
all 20315
spec 20316 5 2772
spec 20313 1 20317
mp 769 20318 2772
mp 16049 20319 2772
mp 19838 20296 20320
intro 20321
spec 16192 450 16193
spec 16199 450 16200
mp 863 20324 2772
mp 9404 20323 20325
mp 20263 20326 2772
mp 769 20322 20327
mp 19722 2772 20328
intro 20329
* 6 776
s 20331
= 169 20332
imp 20333 89
all 20334
imp 20335 89
* 1 20332
+ 20337 17
= 127 20338
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
imp 20336 20343
imp 20344 89
subst 10688 5 450 2772 10949
* 859 809
s 20347
= 7 20348
imp 20349 89
all 20350
imp 20351 89
* 1 20348
+ 20353 5
= 944 20354
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
imp 20352 20359
imp 20360 89
* 1016 776
s 20362
= 7 20363
imp 20364 89
all 20365
imp 20366 89
* 1 20363
+ 20368 5
= 127 20369
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
imp 20367 20374
imp 20375 89
= 648 20348
imp 20377 89
all 20378
imp 20379 89
+ 20353 127
= 944 20381
imp 20382 89
all 20383
imp 20384 89
imp 20385 89
imp 20380 20386
imp 20387 89
* 1016 944
s 20389
= 915 20390
imp 20391 89
all 20392
imp 20393 89
* 1 20390
+ 20395 450
= 907 20396
imp 20397 89
all 20398
imp 20399 89
imp 20400 89
imp 20394 20401
imp 20402 89
= 7 20390
imp 20404 89
all 20405
imp 20406 89
+ 20395 5
= 907 20408
imp 20409 89
all 20410
imp 20411 89
imp 20412 89
imp 20407 20413
imp 20414 89
imp 20415 7963
imp 20403 20416
* 952 907
s 20418
= 169 20419
imp 20420 89
all 20421
imp 20422 89
* 1 20419
+ 20424 17
= 1076 20425
imp 20426 89
all 20427
imp 20428 89
imp 20429 89
imp 20423 20430
imp 20431 89
= 7 20419
imp 20433 89
all 20434
imp 20435 89
+ 20424 5
= 1076 20437
imp 20438 89
all 20439
imp 20440 89
imp 20441 89
imp 20436 20442
imp 20443 89
imp 20444 104
imp 20432 20445
all 20446
* 384 1076
s 20448
= 169 20449
imp 20450 89
all 20451
imp 20452 89
* 1 20449
+ 20454 17
= 1039 20455
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
imp 20453 20460
imp 20461 89
= 7 20449
imp 20463 89
all 20464
imp 20465 89
+ 20454 5
= 1039 20467
imp 20468 89
all 20469
imp 20470 89
imp 20471 89
imp 20466 20472
imp 20473 89
imp 20474 104
imp 20462 20475
all 20476
all 20477
= 1068 548
imp 20479 89
all 20480
imp 20481 89
imp 20482 89
imp 546 20483
imp 20484 89
= 1068 703
imp 20486 89
all 20487
imp 20488 89
imp 20489 89
imp 702 20490
imp 20491 89
imp 20492 104
imp 20485 20493
all 20494
all 20495
all 20496
spec 716 809 2772
spec 20497 776 20498
spec 20478 450 20499
spec 20447 112 20500
spec 20417 1 20501
mp 20388 20502 2772
mp 20361 20503 2772
subst 20376 112 1 20504 2772
intro 20505
* 6 944
s 20507
= 169 20508
imp 20509 89
all 20510
imp 20511 89
* 1 20508
+ 20513 17
= 907 20514
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
imp 20512 20519
imp 20520 89
subst 17646 450 5 20346 17707
subst 20521 5 450 20522 2772
mp 20361 20506 20523
subst 20345 450 5 20346 20524
mp 19722 2772 20525
intro 20526
mp 20263 20330 20527
intro 20528
dne 20529
intro 20530
intro 20531
gen 20532
gen 20533
mp 20043 20261 20534
intro 20535
intro 20536
mp 20065 2772 2772
intro 20538
intro 20539
mp 20067 2772 20540
intro 20541
dne 20542
mp 20065 20537 20543
intro 20544
mp 20061 2772 2772
intro 20546
intro 20547
mp 20067 2772 20548
intro 20549
dne 20550
mp 20061 20545 20551
intro 20552
mp 20068 20553 2772
mp 20260 2772 20554
intro 20555
gen 20556
mp 20070 20253 20557
intro 20558
dne 20559
mp 20046 2772 20560
intro 20561
gen 20562
mp 20022 20039 20563
intro 20564
dne 20565
mp 20020 2772 20566
intro 20567
gen 20568
mp 19964 20009 20569
intro 20570
dne 20571
intro 20572
= 25 168
imp 20574 89
all 20575
imp 20576 89
imp 186 108
imp 20577 20578
spec 124 193 20195
spec 20579 17 20580
spec 102 1 2772
mp 102 20581 20582
mp 509 20583 2772
mp 369 20573 20584
intro 20585
intro 20586
gen 20587
mp 19984 20008 20588
mp 19967 19971 20589
intro 20590
intro 20591
intro 20592
gen 20593
gen 20594
gen 20595
gen 20596
mp 750 19954 20597
intro 20598
+ 556 5
= 20600 450
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
imp 702 20605
imp 20606 89
+ 556 17
= 20608 450
imp 20609 89
all 20610
imp 20611 89
imp 20612 89
imp 546 20613
imp 20614 89
= 751 20048
imp 20616 89
all 20617
imp 20618 89
* 20048 1
+ 20620 112
= 20621 598
imp 20622 89
all 20623
imp 20624 89
imp 20625 89
imp 20619 20626
imp 20627 89
= 7 20048
imp 20629 89
all 20630
imp 20631 89
+ 20620 5
= 20633 598
imp 20634 89
all 20635
imp 20636 89
imp 20637 89
imp 20632 20638
imp 20639 89
imp 20640 3040
imp 20628 20641
* 20075 1
+ 20643 17
= 20644 605
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
imp 20079 20649
imp 20650 89
= 7 20075
imp 20652 89
all 20653
imp 20654 89
+ 20643 5
= 20656 605
imp 20657 89
all 20658
imp 20659 89
imp 20660 89
imp 20655 20661
imp 20662 89
imp 20663 104
imp 20651 20664
all 20665
= 673 776
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 672 20671
imp 20672 89
= 390 776
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
imp 388 20678
imp 20679 89
imp 20680 104
imp 20673 20681
all 20682
all 20683
spec 692 127 2772
spec 20684 276 20685
spec 20666 5 20686
spec 20642 1 20687
+ 20053 5
= 598 20689
imp 20690 89
all 20691
imp 20692 89
imp 20693 89
imp 20632 20694
imp 20695 89
imp 20696 20640
* 600 1
+ 20698 5
= 20699 605
imp 20700 89
all 20701
imp 20702 89
imp 20703 89
imp 604 20704
imp 20705 89
imp 614 20706
all 20707
= 776 283
imp 20709 89
all 20710
imp 20711 89
imp 20712 89
imp 281 20713
imp 20714 89
= 404 776
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 281 20720
imp 20721 89
imp 20715 20722
all 20723
all 20724
spec 697 127 2772
spec 20725 112 20726
spec 20708 17 20727
spec 20697 5 20728
mp 555 20729 2772
mp 20615 20688 20730
spec 20697 1 20728
mp 710 20732 2772
mp 20607 20731 20733
intro 20734
intro 20735
gen 20736
gen 20737
gen 20738
gen 20739
gen 20740
mp 717 20599 20741
intro 20742
mp 281 2772 2772
intro 20744
intro 20745
mp 289 2772 20746
intro 20747
dne 20748
mp 281 2772 20749
mp 287 2772 2772
intro 20751
intro 20752
mp 289 2772 20753
intro 20754
dne 20755
spec 20610 1 2772
* 514 5
+ 20758 17
= 20759 1
subst 2354 127 283 2772 17848
= 20759 42
= 556 547
spec 66 277 2772
spec 20763 1 20764
refl 404
law 20766
subst 20762 403 282 20765 20767
subst 20760 283 127 20761 20768
mp 405 20757 20769
intro 20770
mp 20612 2772 20771
intro 20772
gen 20773
mp 286 20756 20774
intro 20775
dne 20776
mp 408 20750 20777
intro 20778
intro 20779
gen 20780
gen 20781
gen 20782
gen 20783
mp 698 20743 20784
intro 20785
imp 659 89
all 20787
+ 654 17
= 655 20789
= 9002 8718
imp 20791 16865
spec 17832 17 17833
spec 20792 654 20793
+ 8101 127
= 20795 1
+ 11517 112
+ 8101 112
= 20797 20798
imp 369 3040
imp 121 20800
spec 214 5 2772
spec 20801 1 20802
= 751 649
imp 20804 89
all 20805
imp 20806 89
+ 1305 112
= 20808 598
+ 11517 127
= 20810 598
imp 20811 204
imp 20809 20812
imp 9668 20813
+ 987 127
= 20815 605
+ 13436 450
= 20817 605
imp 20818 204
imp 20816 20819
imp 9796 20820
all 20821
= 2665 952
imp 20823 89
all 20824
imp 20825 89
+ 1162 450
= 20827 776
+ 12926 17
= 20829 776
imp 20830 204
imp 20828 20831
imp 20826 20832
all 20833
all 20834
+ 953 112
= 20836 809
* 952 1
+ 20838 17
= 20839 809
imp 20840 204
imp 20837 20841
imp 10584 20842
all 20843
all 20844
all 20845
= 655 944
= 658 944
imp 20848 204
imp 20847 20849
imp 653 20850
all 20851
all 20852
all 20853
all 20854
spec 667 450 2772
spec 20855 127 20856
spec 20846 17 20857
spec 20835 112 20858
spec 20822 1 20859
spec 20814 5 20860
mp 20807 20861 2772
mp 659 20862 2772
mp 656 20863 2772
mp 108 20803 20864
= 20795 598
= 20797 598
imp 20867 369
imp 20866 20868
imp 10256 20869
+ 987 450
= 20871 605
+ 13436 127
= 20873 605
imp 20874 204
imp 20872 20875
imp 10361 20876
all 20877
+ 1162 598
= 20879 776
imp 20880 20831
imp 10485 20881
all 20882
all 20883
spec 20846 112 20857
spec 20884 17 20885
spec 20878 5 20886
spec 20870 1 20887
mp 653 20888 2772
mp 656 20889 2772
mp 659 20890 2772
mp 204 20865 20891
subst 10688 5 1 20892 10949
subst 243 1 5 20893 7820
refl 20789
law 20895
subst 20799 5 1 20894 20896
= 1 20808
refl 658
law 20899
subst 20898 658 450 2772 20900
subst 17695 658 20789 20897 20901
subst 20796 450 20789 20902 2772
mp 20790 20794 20903
mp 7962 2772 20904
intro 20905
gen 20906
mp 20788 2772 20907
intro 20908
dne 20909
mp 37 2772 20910
intro 20911
gen 20912
mp 676 2772 20913
intro 20914
dne 20915
intro 20916
mp 684 2772 2772
intro 20918
intro 20919
mp 686 2772 20920
intro 20921
dne 20922
mp 684 20917 20923
intro 20924
mp 388 2772 2772
intro 20926
intro 20927
mp 686 2772 20928
intro 20929
dne 20930
mp 388 20925 20931
intro 20932
mp 687 20933 2772
intro 20934
mp 677 2772 2772
intro 20936
intro 20937
mp 679 2772 20938
intro 20939
dne 20940
mp 677 20935 20941
intro 20942
mp 672 2772 2772
intro 20944
intro 20945
mp 679 2772 20946
intro 20947
dne 20948
mp 672 20943 20949
intro 20950
mp 680 20951 2772
intro 20952
intro 20953
gen 20954
gen 20955
gen 20956
gen 20957
mp 693 20786 20958
intro 20959
s 20795
+ 20961 1
= 20962 20795
imp 20963 89
all 20964
imp 20965 89
spec 181 655 2772
+ 20808 1
= 20968 20795
imp 20969 89
all 20970
imp 20971 89
= 20962 20808
imp 20973 89
all 20974
imp 20975 89
+ 8468 450
s 20977
+ 20978 1
+ 12680 127
= 20979 20980
imp 20981 89
all 20982
imp 20983 89
+ 20980 1
= 20985 5
imp 20986 89
all 20987
imp 20988 89
= 20979 5
imp 20990 89
all 20991
imp 20992 89
imp 20989 20993
imp 20984 20994
* 1016 127
+ 20996 598
s 20997
+ 20998 1
= 20999 17
imp 21000 89
all 21001
imp 21002 89
= 20999 5
imp 21004 89
all 21005
imp 21006 89
imp 108 21007
imp 21003 21008
all 21009
s 655
spec 125 21011 2772
spec 21010 658 21012
spec 20995 655 21013
+ 8101 649
+ 21015 1
= 21016 20808
imp 21017 89
all 21018
imp 21019 89
= 20962 21015
imp 21021 89
all 21022
imp 21023 89
+ 8468 859
= 20979 21025
imp 21026 89
all 21027
imp 21028 89
+ 21025 1
= 21030 5
imp 21031 89
all 21032
imp 21033 89
imp 21034 20993
imp 21029 21035
+ 654 647
spec 21010 21037 21012
spec 21036 658 21038
+ 8101 647
+ 21040 1
= 21041 21015
imp 21042 89
all 21043
imp 21044 89
= 20962 21040
imp 21046 89
all 21047
imp 21048 89
+ 8468 649
= 20979 21050
imp 21051 89
all 21052
imp 21053 89
+ 21050 1
= 21055 5
imp 21056 89
all 21057
imp 21058 89
imp 21059 20993
imp 21054 21060
+ 654 384
spec 21010 21062 21012
spec 21061 21037 21063
= 21011 21062
= 20961 1
imp 21066 20993
spec 110 21011 2772
spec 21067 21062 21068
= 1 21040
addS 654 112
law 21071
refl 21062
law 21073
subst 21070 21062 21011 21072 21074
mp 21065 21069 21075
mp 21049 21064 21076
+ 8101 1
= 21078 8101
imp 21079 89
all 21080
imp 21081 89
+ 8468 1
= 21083 8468
imp 21084 89
all 21085
imp 21086 89
+ 8468 5
= 21055 21088
imp 21089 89
all 21090
imp 21091 89
imp 10102 21092
imp 21087 21093
+ 20996 1
= 21095 20996
imp 21096 89
all 21097
imp 21098 89
+ 20996 17
+ 21100 1
+ 20996 5
= 21101 21102
imp 21103 89
all 21104
imp 21105 89
imp 108 21106
imp 21099 21107
all 21108
+ 16364 1
= 21110 112
imp 21111 89
all 21112
imp 21113 89
+ 16364 17
+ 21115 1
= 21116 135
imp 21117 89
all 21118
imp 21119 89
imp 108 21120
imp 21114 21121
all 21122
all 21123
spec 144 654 2772
spec 21124 654 21125
spec 21109 384 21126
spec 21094 647 21127
spec 92 654 2772
mp 21082 21128 21129
mp 653 21130 2772
mp 21045 21077 21131
mp 21024 21039 21132
+ 1305 1
= 21134 20808
imp 21135 89
all 21136
imp 21137 89
= 21016 1305
imp 21139 89
all 21140
imp 21141 89
= 21030 12680
imp 21143 89
all 21144
imp 21145 89
+ 12680 1
= 21147 5
imp 21148 89
all 21149
imp 21150 89
imp 21151 21034
imp 21146 21152
+ 20996 1016
+ 21154 1
= 21155 17
imp 21156 89
all 21157
imp 21158 89
= 21155 5
imp 21160 89
all 21161
imp 21162 89
imp 108 21163
imp 21159 21164
all 21165
spec 125 21037 2772
spec 21166 657 21167
spec 21153 658 21168
* 649 168
+ 21170 1
= 21171 1305
imp 21172 89
all 21173
imp 21174 89
= 21016 21170
imp 21176 89
all 21177
imp 21178 89
* 859 384
= 21030 21180
imp 21181 89
all 21182
imp 21183 89
+ 21180 1
= 21185 5
imp 21186 89
all 21187
imp 21188 89
imp 21189 21034
imp 21184 21190
* 647 6
spec 21166 21192 21167
spec 21191 657 21193
= 21037 21192
= 21015 1
imp 21196 21034
spec 110 21037 2772
spec 21197 21192 21198
= 1 21170
mulS 647 5
law 21201
refl 21192
law 21203
subst 21200 21192 21037 21202 21204
mp 21195 21199 21205
mp 21179 21194 21206
= 21185 987
imp 21208 89
all 21209
imp 21210 89
imp 8297 21211
imp 8467 21212
= 1017 1016
imp 21214 89
all 21215
imp 21216 89
+ 11520 1
= 21218 1162
imp 21219 89
all 21220
imp 21221 89
imp 108 21222
imp 21217 21223
all 21224
* 952 17
+ 21226 1
= 21227 148
imp 21228 89
all 21229
imp 21230 89
imp 108 21231
imp 3100 21232
all 21233
all 21234
spec 157 647 2772
spec 21235 647 21236
spec 21225 6 21237
spec 21213 1 21238
mp 8463 21239 8501
mp 186 21240 2772
mp 21175 21207 21241
mp 21142 21169 21242
= 658 658
spec 21136 17 2772
mp 21244 21245 20900
intro 21246
mp 21138 21243 21247
mp 21020 21133 21248
mp 20976 21014 21249
= 658 655
= 20808 1
imp 21252 20989
spec 110 658 2772
spec 21253 655 21254
= 1 20795
refl 655
law 21257
subst 21256 655 450 2772 21258
subst 21252 450 655 21259 2772
mp 21251 21255 21260
mp 20972 21250 21261
mp 20966 20967 21262
intro 21263
mp 186 21264 18464
intro 21265
dne 21266
intro 21267
intro 21268
intro 21269
gen 21270
gen 21271
gen 21272
gen 21273
gen 21274
gen 21275
mp 668 20960 21276
intro 21277
imp 243 89
spec 210 1 2772
spec 209 5 21280
imp 373 369
spec 206 5 2772
spec 21282 1 21283
mp 200 21284 2772
mp 204 21281 21285
imp 3040 121
spec 110 5 2772
spec 21287 1 21288
subst 243 1 5 2772 7820
mp 104 21289 21290
mp 108 2772 21291
intro 21292
mp 21279 21286 21293
intro 21294
gen 21295
gen 21296
mp 646 21278 21297
intro 21298
+ 5 282
= 21300 127
spec 9300 282 2772
* 5 514
+ 17 21303
= 21304 1
= 25 42
spec 15 5 2772
spec 21306 282 21307
subst 21305 283 127 20761 21308
mp 21301 21302 21309
intro 21310
mp 9302 2772 21311
intro 21312
gen 21313
mp 286 20756 21314
intro 21315
dne 21316
intro 21317
gen 21318
gen 21319
gen 21320
gen 21321
mp 643 21299 21322
intro 21323
* 6 450
s 21325
* 21326 1
* 20048 17
s 21328
= 21327 21329
imp 21330 89
all 21331
imp 21332 89
imp 10920 21333
all 21334
imp 21335 89
all 21336
imp 204 454
imp 254 21338
all 21339
* 6 598
s 21341
* 21342 1
* 15975 17
s 21344
= 21343 21345
imp 21346 89
all 21347
imp 21348 89
imp 509 21349
all 21350
imp 21351 89
all 21352
imp 21353 89
imp 21340 21354
imp 445 21355
spec 528 17 2772
spec 21356 5 21357
mp 579 21358 2772
mp 586 21359 2772
+ 20053 112
= 5 21361
imp 21362 89
all 21363
imp 21364 89
imp 21365 89
imp 20619 21366
imp 21367 89
imp 785 19722
imp 769 21369
all 21370
all 21371
imp 21372 89
imp 21368 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
s 20758
* 513 450
+ 21380 17
* 21379 21381
+ 450 21382
= 21383 548
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
imp 546 21388
imp 21389 89
* 20075 112
s 21391
* 20074 605
+ 21393 127
* 21392 21394
+ 605 21395
= 21396 607
imp 21397 89
all 21398
imp 21399 89
imp 21400 89
imp 604 21401
imp 21402 89
imp 614 21403
imp 597 21404
all 21405
all 21406
imp 21407 89
imp 21390 21408
imp 21409 89
s 403
* 276 127
+ 21412 5
* 21411 21413
+ 127 21414
spec 21376 21415 2772
= 25 513
imp 21417 89
all 21418
imp 21419 89
imp 121 16198
spec 175 5 2772
spec 21421 276 21422
= 128 513
imp 21424 89
all 21425
imp 21426 89
imp 19526 121
imp 9581 21428
= 128 17
imp 21430 89
all 21431
imp 21432 89
imp 108 721
imp 21433 21434
all 21435
spec 125 5 2772
spec 21436 112 21437
spec 21429 276 21438
mp 9269 21439 2772
+ 3333 1
= 21441 513
imp 21442 89
all 21443
imp 21444 89
= 128 3333
imp 21446 89
all 21447
imp 21448 89
* 51 450
= 2671 21450
imp 21451 89
all 21452
imp 21453 89
+ 21450 1
= 21455 5
imp 21456 89
all 21457
imp 21458 89
imp 21459 19526
imp 21454 21460
= 1024 17
imp 21462 89
all 21463
imp 21464 89
imp 108 19533
imp 21465 21466
all 21467
spec 125 112 2772
spec 21468 3230 21469
spec 21461 276 21470
= 112 3230
imp 7963 19526
spec 110 112 2772
spec 21473 3230 21474
= 1 3333
refl 3230
law 21477
subst 21476 3230 112 3231 21478
mp 21472 21475 21479
mp 21449 21471 21480
= 21455 654
imp 21482 89
all 21483
imp 21484 89
imp 19526 21485
imp 18173 21486
= 250 649
imp 21488 89
all 21489
imp 21490 89
+ 6067 1
= 21492 1305
imp 21493 89
all 21494
imp 21495 89
imp 108 21496
imp 21491 21497
all 21498
= 21492 148
imp 21500 89
all 21501
imp 21502 89
imp 108 21503
imp 579 21504
all 21505
all 21506
spec 157 51 2772
spec 21507 168 21508
spec 21499 112 21509
spec 21487 112 21510
mp 18169 21511 18182
spec 92 112 2772
mp 10753 21512 21513
mp 21445 21481 21514
mp 21427 21440 21515
mp 21420 21423 21516
mp 546 2772 21517
* 1 21413
+ 21519 127
* 21520 277
+ 21521 5
= 21415 21522
spec 21385 21520 2772
s 556
* 21525 21381
+ 450 21526
* 1 21381
+ 21528 450
* 21529 514
+ 21530 17
= 21527 21531
s 20620
* 20047 598
+ 21534 5
* 21533 21535
+ 598 21536
* 1 21535
+ 21538 598
* 21539 20048
+ 21540 5
= 21537 21541
all 21542
s 20643
* 20074 17
+ 21545 5
* 21544 21546
+ 17 21547
* 1 21546
+ 21549 17
* 21550 20075
+ 21551 5
= 21548 21552
all 21553
all 21554
spec 541 276 2772
spec 21555 127 21556
spec 21543 5 21557
spec 21532 1 21558
mp 21523 21524 21559
intro 21560
mp 21387 21518 21561
intro 21562
mp 21390 2772 21563
= 20698 21395
imp 21565 89
all 21566
imp 21567 89
* 19268 1
= 21569 5
imp 21570 89
all 21571
imp 21572 89
+ 776 5
= 21574 19305
imp 21575 89
all 21576
imp 21577 89
imp 21578 89
imp 19304 21579
imp 21580 89
imp 21573 21581
imp 19312 21582
+ 21534 112
* 21329 21584
= 169 19314
imp 21586 89
all 21587
imp 21588 89
+ 19319 17
= 809 21590
imp 21591 89
all 21592
imp 21593 89
imp 21594 89
imp 21589 21595
imp 21596 89
* 19314 1
= 21598 5
imp 21599 89
all 21600
imp 21601 89
+ 809 5
= 21603 21590
imp 21604 89
all 21605
imp 21606 89
imp 21607 89
imp 21589 21608
imp 21609 89
imp 21602 21610
imp 21597 21611
all 21612
= 169 19846
imp 21614 89
all 21615
imp 21616 89
+ 19851 17
= 944 21618
imp 21619 89
all 21620
imp 21621 89
imp 21622 89
imp 21617 21623
imp 21624 89
* 19846 1
= 21626 5
imp 21627 89
all 21628
imp 21629 89
+ 944 5
= 21631 21618
imp 21632 89
all 21633
imp 21634 89
imp 21635 89
imp 21617 21636
imp 21637 89
imp 21630 21638
imp 21625 21639
all 21640
all 21641
= 907 548
imp 21643 89
all 21644
imp 21645 89
imp 21646 89
imp 546 21647
imp 21648 89
+ 907 5
= 21650 548
imp 21651 89
all 21652
imp 21653 89
imp 21654 89
imp 546 21655
imp 21656 89
imp 560 21657
imp 21649 21658
all 21659
all 21660
all 21661
spec 574 598 2772
spec 21662 450 21663
spec 21642 5 21664
spec 21613 1 21665
spec 21583 21585 21666
mp 614 21667 2772
= 20698 21392
imp 21669 89
all 21670
imp 21671 89
* 859 605
s 21673
* 21674 127
s 21675
= 21569 21676
imp 21677 89
all 21678
imp 21679 89
* 21676 5
= 21569 21681
imp 21682 89
all 21683
imp 21684 89
imp 21680 21685
= 21598 17
imp 21687 89
all 21688
imp 21689 89
= 21598 69
imp 21691 89
all 21692
imp 21693 89
imp 21690 21694
all 21695
spec 354 21326 2772
spec 21696 21329 21697
spec 21686 21584 21698
= 7 598
imp 21700 89
all 21701
imp 21702 89
* 6 605
s 21704
* 21705 1
= 21706 21676
imp 21707 89
all 21708
imp 21709 89
imp 21703 21710
spec 21711 5 2772
mp 597 21712 2772
mp 21672 21699 21713
mp 21568 21668 21714
intro 21715
intro 21716
gen 21717
gen 21718
mp 21407 21564 21719
intro 21720
mp 21410 21416 21721
intro 21722
mp 21378 2772 21723
intro 21724
gen 21725
mp 21337 21360 21726
intro 21727
dne 21728
intro 21729
intro 21730
intro 21731
gen 21732
gen 21733
gen 21734
gen 21735
mp 638 21324 21736
intro 21737
mp 546 2772 2772
intro 21739
intro 21740
mp 554 2772 21741
intro 21742
dne 21743
mp 546 2772 21744
mp 552 2772 2772
intro 21746
intro 21747
mp 554 2772 21748
intro 21749
dne 21750
+ 598 17
= 21752 21361
imp 21753 89
all 21754
imp 21755 89
= 20620 17
imp 21757 89
all 21758
+ 20080 127
= 1797 21760
imp 21761 89
all 21762
imp 21763 89
* 8 20048
+ 21765 112
= 21752 21766
spec 21762 8 2772
* 18 20075
+ 21769 127
= 8718 21770
* 5 20048
+ 21772 112
subst 17534 598 21773 2772 17642
* 17 20075
+ 21775 127
+ 21776 1
= 21777 21770
* 20075 5
= 1 21779
refl 20620
law 21781
subst 21780 20620 17 2772 21782
subst 2500 17 20620 21783 7973
+ 21776 21779
= 21785 1
* 1 3256
+ 1601 112
+ 13703 21788
+ 5 21789
+ 3335 21790
+ 21787 21791
+ 1 21792
= 1 21770
= 21770 1
+ 13703 1601
+ 5 21796
+ 3335 21797
+ 21787 21798
+ 1 21799
+ 21800 112
+ 13723 7964
+ 17 21802
+ 1557 21803
+ 14950 21804
+ 5 21805
+ 21806 127
= 21807 1
+ 21799 112
+ 1 21809
+ 21805 127
+ 5 21811
= 21812 8
= 21811 1
+ 21798 112
+ 21787 21815
+ 21804 127
+ 14950 21817
+ 14950 1
= 21818 21819
= 21817 1
+ 21797 112
+ 3335 21822
+ 21803 127
+ 1557 21824
+ 1557 1
= 21825 21826
= 21824 1
+ 21796 112
+ 5 21829
+ 21802 127
+ 17 21831
= 21832 25
+ 21802 1
+ 7964 1
+ 13723 21835
= 21834 21836
+ 13856 5
+ 21838 1
+ 13856 8
= 21839 21840
all 21841
spec 23 13703 2772
spec 21842 1601 21843
spec 21837 112 21844
refl 21830
law 21846
subst 21833 21829 21789 21845 21847
+ 21803 1
+ 17 21834
= 21849 21850
+ 112 8
= 159 21852
all 21853
spec 23 5 2772
spec 21854 21796 21855
spec 21851 112 21856
subst 21828 21830 21790 21848 21857
refl 21823
law 21859
subst 21827 21822 21790 21858 21860
+ 21804 1
+ 1557 21849
= 21862 21863
+ 3457 5
+ 21865 1
+ 3457 8
= 21866 21867
all 21868
spec 23 3335 2772
spec 21869 21797 21870
spec 21864 112 21871
subst 21821 21823 21791 21861 21872
refl 21816
law 21874
subst 21820 21815 21791 21873 21875
+ 21805 1
+ 14950 21862
= 21877 21878
+ 14957 5
+ 21880 1
+ 14957 8
= 21881 21882
all 21883
spec 23 21787 2772
spec 21884 21798 21885
spec 21879 112 21886
subst 21814 21816 21792 21876 21887
refl 21810
law 21889
subst 21813 21809 21792 21888 21890
+ 21806 1
+ 5 21877
= 21892 21893
spec 23 1 2772
spec 22 21799 21895
spec 21894 112 21896
subst 21808 21810 21793 21891 21897
= 21770 9002
= 21769 1
+ 3256 450
+ 51 21901
* 13 21902
+ 5 17
+ 13695 598
+ 51 21905
* 21904 21906
= 21907 1
+ 21787 3335
+ 1 21909
+ 21910 21797
+ 14950 1557
+ 5 21912
+ 21913 21803
= 21914 1
+ 21909 21797
+ 1 21916
+ 21912 21803
+ 5 21918
= 21919 8
+ 21912 1
+ 14950 21826
= 21921 21922
spec 21884 3335 21885
spec 21923 21797 21924
refl 21917
law 21926
subst 21920 21916 21799 21925 21927
+ 21913 1
+ 5 21921
= 21929 21930
spec 22 21909 21895
spec 21931 21797 21932
subst 21915 21917 21800 21928 21933
* 1 21902
* 5 21902
+ 21935 21936
* 5 21906
* 17 21906
+ 21938 21939
= 21940 1
+ 21910 21936
+ 21913 21939
= 21943 21929
= 21939 1
* 5 21901
+ 11393 21946
* 17 51
* 17 21905
+ 21948 21949
= 21950 1
+ 5 21946
+ 17 21949
= 21953 25
+ 13695 1
* 17 21955
+ 13723 70
= 21956 21957
spec 14899 3256 14900
spec 21958 450 21959
refl 21952
law 21961
subst 21954 21946 21796 21960 21962
+ 1 21949
= 21950 21964
spec 53 5 2772
refl 21947
law 21967
subst 21965 11393 5 21966 21968
subst 21951 21952 21797 21963 21969
* 17 250
+ 21948 70
= 21971 21972
spec 14899 51 14900
spec 21973 21901 21974
subst 21945 21947 21797 21970 21975
refl 21942
law 21977
subst 21944 21936 21797 21976 21978
+ 1 21939
= 21940 21980
= 21938 1
* 1 21901
+ 52 21983
* 5 21905
+ 11393 21985
= 21986 1
+ 1 21983
+ 5 21985
= 21989 8
* 5 21955
+ 14950 59
= 21991 21992
spec 74 1 2772
spec 73 3256 21994
spec 21993 450 21995
refl 21988
law 21997
subst 21990 21983 21909 21996 21998
+ 1 21985
= 21986 22000
refl 21984
law 22002
subst 22001 52 1 11396 22003
subst 21987 21988 21910 21999 22004
* 5 250
+ 11393 59
= 22006 22007
spec 73 51 21994
spec 22008 21901 22009
subst 21982 21984 21910 22005 22010
refl 21937
law 22012
subst 21981 21935 21910 22011 22013
subst 21941 21942 21911 21979 22014
* 21904 1
+ 59 70
= 22016 22017
spec 80 1 2772
spec 79 5 22019
spec 22018 21902 22020
subst 21908 21937 21911 22015 22021
subst 21908 21911 21800 21934 22022
* 13 20048
* 21904 20075
= 22025 22016
= 20075 1
+ 21901 51
+ 21905 51
= 22029 1
+ 3256 12451
+ 13695 250
+ 51 21955
= 22032 22033
+ 2869 8
+ 2869 1
+ 5 22036
= 22035 22037
all 22038
spec 34 3256 2772
spec 22039 51 22040
spec 22034 450 22041
+ 3256 12475
+ 13695 12350
= 22044 21955
refl 22043
law 22046
subst 22045 12475 12451 12476 22047
+ 21905 1
+ 13695 1024
= 22049 22050
+ 2869 5
+ 22052 1
= 22053 22035
all 22054
spec 23 3256 2772
spec 22055 450 22056
spec 22051 51 22057
subst 22030 22043 22031 22048 22058
subst 22030 22031 21902 22042 22059
s 21901
= 1 22029
+ 21901 0
s 22063
+ 21905 0
s 22065
= 22066 193
add0 21901
law 22068
refl 22064
law 22070
subst 22067 22063 21901 22069 22071
addS 21901 0
law 22073
subst 22030 22064 22061 22072 22074
refl 22028
law 22076
subst 22062 22028 22061 22075 22077
= 20075 193
= 20074 1
+ 51 127
* 22081 450
* 12451 598
= 22083 1
+ 450 3256
spec 8788 3256 8789
+ 21450 3256
* 51 598
+ 22088 13695
+ 1 13695
= 22089 22090
spec 56 450 2772
refl 22087
law 22093
subst 22091 21450 450 22092 22094
= 14906 14908
spec 12775 127 12776
spec 22096 450 22097
subst 22084 22087 22085 22095 22098
subst 22084 22085 21901 22086 22099
= 20074 3648
= 649 1
+ 127 51
spec 8664 51 8665
= 1 12475
= 12475 1
s 11220
= 12480 193
add0 127
law 22109
refl 22107
law 22111
subst 22108 11220 127 22110 22112
addS 127 0
law 22114
subst 22106 22107 647 22113 22115
refl 22103
law 22117
subst 22105 22103 647 22116 22118
subst 22102 22103 22081 22104 22119
refl 20047
law 22121
subst 22101 647 22081 22120 22122
subst 22080 22082 21901 22100 22123
refl 20048
law 22125
subst 22079 20047 21901 22124 22126
subst 22027 22061 22028 22078 22127
subst 22027 22028 21902 22060 22128
refl 22024
law 22130
subst 22026 20048 21902 22129 22131
= 21769 20080
spec 21306 1 21307
refl 21765
law 22135
subst 22133 8 13 22134 22136
subst 21900 22024 21903 22132 22137
subst 21900 21903 21800 22023 22138
refl 21766
law 22140
subst 21899 21765 21800 22139 22141
subst 21795 21801 21793 21898 22142
subst 21794 21766 21793 22143 22141
+ 21790 21910
+ 7964 127
+ 13723 22146
+ 17 22147
+ 22148 21913
= 22149 1
+ 3335 21789
+ 21787 22151
+ 1 22152
+ 5 22153
+ 1557 22147
+ 14950 22155
+ 5 22156
+ 17 22157
= 22158 1
+ 5 22152
+ 1 22160
+ 17 22156
+ 5 22162
= 22163 8
= 22162 1
+ 5 22151
+ 21787 22166
+ 17 22155
+ 14950 22168
= 22169 21819
+ 17 21826
+ 1557 25
= 22171 22172
+ 5 113
= 21852 22174
all 22175
spec 34 5 2772
spec 22176 3335 22177
spec 22173 21789 22178
refl 22167
law 22180
subst 22170 22166 21791 22179 22181
+ 17 21819
+ 14950 25
= 22183 22184
spec 22176 21787 22177
spec 22185 22151 22186
subst 22165 22167 21792 22182 22187
refl 22161
law 22189
subst 22164 22160 21792 22188 22190
spec 22176 1 22177
spec 32 22152 22192
subst 22159 22161 21793 22191 22193
+ 21789 21910
+ 5 22195
+ 22147 21913
+ 17 22197
= 22198 25
= 22197 1
+ 3335 21788
+ 21787 22201
+ 1 22202
+ 13703 22203
+ 1557 22146
+ 14950 22205
+ 5 22206
+ 13723 22207
= 22208 1
+ 13703 22202
+ 1 22210
+ 13723 22206
+ 5 22212
= 22213 8
= 22212 1
+ 13703 22201
+ 21787 22216
+ 13723 22205
+ 14950 22218
= 22219 21819
+ 13723 21826
+ 13723 1
+ 1557 22222
= 22221 22223
+ 13856 1
+ 5 22225
= 21840 22226
all 22227
spec 34 13703 2772
spec 22228 3335 22229
spec 22224 21788 22230
refl 22217
law 22232
subst 22220 22216 22151 22231 22233
+ 13723 21819
+ 14950 22222
= 22235 22236
spec 22228 21787 22229
spec 22237 22201 22238
subst 22215 22217 22152 22234 22239
refl 22211
law 22241
subst 22214 22210 22152 22240 22242
+ 13723 8
+ 5 22222
= 22244 22245
spec 22228 1 22229
spec 22246 22202 22247
subst 22209 22211 22153 22243 22248
+ 21788 21910
+ 13703 22250
+ 22146 21913
+ 13723 22252
= 22253 22222
= 22252 1
+ 3335 112
+ 21787 22256
+ 1 22257
+ 1601 22258
+ 1557 127
+ 14950 22260
+ 5 22261
+ 7964 22262
= 22263 1
+ 1601 22257
+ 1 22265
+ 7964 22261
+ 5 22267
= 22268 8
= 22267 1
+ 1601 22256
+ 21787 22271
+ 7964 22260
+ 14950 22273
= 22274 21819
+ 7964 21826
+ 1557 21835
= 22276 22277
+ 7655 8
+ 5 12819
= 22279 22280
all 22281
spec 34 1601 2772
spec 22282 3335 22283
spec 22278 112 22284
refl 22272
law 22286
subst 22275 22271 22201 22285 22287
+ 7964 21819
+ 14950 21835
= 22289 22290
spec 22282 21787 22283
spec 22291 22256 22292
subst 22270 22272 22202 22288 22293
refl 22266
law 22295
subst 22269 22265 22202 22294 22296
+ 7964 8
+ 5 21835
= 22298 22299
spec 22282 1 22283
spec 22300 22257 22301
subst 22264 22266 22203 22297 22302
+ 112 21910
+ 1601 22304
+ 127 21913
+ 7964 22306
= 22307 21835
= 22306 1
+ 112 21909
+ 1 22310
+ 127 21912
+ 5 22312
= 22313 8
= 22312 1
+ 112 3335
+ 21787 22316
+ 127 1557
+ 14950 22318
= 22319 21819
spec 9003 3335 9004
refl 22317
law 22322
subst 22320 22316 22256 22321 22323
+ 127 21819
+ 14950 128
= 22325 22326
+ 450 8
+ 5 2671
= 22328 22329
all 22330
spec 34 112 2772
spec 22331 21787 22332
spec 22327 3335 22333
subst 22315 22317 22257 22324 22334
refl 22311
law 22336
subst 22314 22310 22257 22335 22337
+ 5 128
= 12845 22339
spec 22331 1 22332
spec 22340 21909 22341
subst 22309 22311 22258 22338 22342
refl 22305
law 22344
subst 22308 22304 22258 22343 22345
+ 22146 1
+ 7964 128
= 22347 22348
+ 7655 5
+ 22350 1
= 22351 22279
all 22352
spec 23 1601 2772
spec 22353 112 22354
spec 22349 21910 22355
subst 22255 22305 22259 22346 22356
subst 22255 22259 22203 22303 22357
refl 22251
law 22359
subst 22254 22250 22203 22358 22360
+ 22147 1
+ 13723 22347
= 22362 22363
spec 21842 21788 21843
spec 22364 21910 22365
subst 22200 22251 22204 22361 22366
subst 22200 22204 22153 22249 22367
refl 22196
law 22369
subst 22199 22195 22153 22368 22370
+ 22148 1
+ 17 22362
= 22372 22373
spec 21854 21789 21855
spec 22374 21910 22375
subst 22150 22196 22154 22371 22376
subst 22150 22154 21793 22194 22377
+ 21790 20620
+ 22148 21779
= 22380 22372
= 21779 1
* 21902 1
* 21906 5
= 22384 1
* 21901 1
+ 55 22386
* 21905 5
+ 257 22388
= 22389 1
+ 1 22386
+ 5 22388
= 22392 8
= 22388 1
* 3256 1
+ 22395 2203
* 13695 5
+ 22397 2477
= 22398 1
+ 21787 2203
+ 14950 2477
= 22401 21819
refl 22400
law 22403
subst 22402 2203 3335 14247 22404
= 22398 14915
= 22397 1
* 127 3335
* 450 1557
= 22409 1
* 3232 450
* 1601 1
* 5 2203
= 22412 22413
spec 85 127 14240
spec 22414 450 22415
* 14193 450
* 2201 598
= 22418 3648
spec 7336 1 7337
refl 22417
law 22421
subst 22419 14193 3232 22420 22422
= 1 22418
spec 14624 1 14625
spec 14179 450 22425
subst 22424 22417 22408 22426 22422
subst 22410 22417 22411 22423 22427
subst 22410 22411 21787 22416 22428
* 127 2203
* 450 2477
= 22431 2203
refl 22430
law 22433
subst 22432 2203 3335 14247 22434
spec 15123 1 15124
subst 22407 22430 22408 22435 22436
subst 22407 22408 21787 22429 22437
refl 22396
law 22439
subst 22406 22395 21787 22438 22440
subst 22399 22400 21909 22405 22441
* 21905 1
+ 15121 2479
= 22443 22444
* 22052 1
+ 15147 59
= 22446 22447
all 22448
spec 80 3256 2772
spec 22449 450 22450
spec 22445 1 22451
subst 22394 22396 21909 22442 22452
refl 22391
law 22454
subst 22393 22386 21909 22453 22455
+ 1 22388
= 22389 22457
refl 22387
law 22459
subst 22458 55 1 5778 22460
subst 22390 22391 21910 22456 22461
* 21906 1
+ 55 22443
= 22463 22464
spec 12775 21901 12776
spec 22465 1 22466
subst 22385 22387 21910 22462 22467
= 21779 64
subst 22469 20048 21902 22129 21782
subst 22382 22383 21910 22468 22470
refl 22379
law 22472
subst 22381 20620 21910 22471 22473
+ 1 21779
= 21785 22475
= 21776 1
= 21776 9002
= 21775 1
= 21775 70
refl 21772
law 22481
subst 22480 20048 21902 22129 22482
subst 22479 21936 21797 21976 22483
refl 21773
law 22485
subst 22478 21772 21797 22484 22486
subst 22477 21822 21790 21858 22487
+ 21773 20620
refl 22489
law 22490
subst 22476 21773 21790 22488 22491
subst 21786 22379 22145 22474 22492
subst 21786 22145 21793 22378 22493
subst 21786 21793 21766 22144 22494
subst 21778 20620 17 21784 22495
subst 21771 21773 598 21774 22496
mp 21767 21768 22497
intro 22498
mp 21764 2772 22499
intro 22500
gen 22501
mp 21759 2772 22502
intro 22503
dne 22504
mp 21756 2772 22505
intro 22506
gen 22507
mp 551 21751 22508
intro 22509
dne 22510
mp 565 21745 22511
intro 22512
intro 22513
intro 22514
gen 22515
gen 22516
gen 22517
gen 22518
gen 22519
mp 575 21738 22520
intro 22521
+ 7416 17
* 752 22523
+ 112 22524
= 22525 1
* 1 3228
* 112 112
* 17 22528
* 1 22529
+ 17 3228
+ 5 22531
+ 22530 22532
+ 22527 22533
+ 13692 22534
+ 64 22535
* 5 22523
+ 22537 112
* 22538 647
+ 22539 17
= 1 22540
= 22540 1
+ 22530 22531
+ 22527 22543
+ 13692 22544
+ 64 22545
+ 22546 5
* 5 2858
* 127 127
* 112 22549
* 5 22550
+ 112 2858
+ 22551 22552
+ 22548 22553
+ 13733 22554
+ 14378 22555
+ 22556 17
= 22557 1
+ 22545 5
+ 64 22559
+ 22555 17
+ 14378 22561
= 22562 14463
= 22561 1
+ 22544 5
+ 13692 22565
+ 22554 17
+ 13733 22567
= 22568 13761
= 22567 1
+ 22543 5
+ 22527 22571
+ 22553 17
+ 22548 22573
+ 22548 1
= 22574 22575
= 22573 1
+ 22531 5
+ 22530 22578
+ 22552 17
+ 22551 22580
+ 22551 1
= 22581 22582
= 22580 1
+ 5 3228
+ 17 22585
+ 112 25
+ 17 113
= 22587 22588
all 22340
spec 34 17 2772
spec 22590 5 22591
spec 22589 3228 22592
+ 17 14440
+ 2858 17
+ 112 22595
= 22596 113
+ 1 2858
= 2864 22598
spec 15 3228 2772
spec 22599 5 22600
refl 22594
law 22602
subst 22597 14440 22585 22601 22603
+ 22552 1
+ 112 2864
= 22605 22606
spec 12847 3228 12848
spec 22607 5 22608
subst 22584 22594 22586 22604 22609
subst 22584 22586 22532 22593 22610
refl 22579
law 22612
subst 22583 22578 22532 22611 22613
+ 22553 1
+ 22551 22605
= 22615 22616
* 450 450
* 127 22618
* 17 22619
+ 22620 5
+ 22621 1
+ 22620 8
= 22622 22623
all 22624
spec 23 22530 2772
spec 22625 22531 22626
spec 22617 5 22627
subst 22577 22579 22533 22614 22628
refl 22572
law 22630
subst 22576 22571 22533 22629 22631
+ 22554 1
+ 22548 22615
= 22633 22634
* 17 3256
+ 22636 5
+ 22637 1
+ 22636 8
= 22638 22639
all 22640
spec 23 22527 2772
spec 22641 22543 22642
spec 22635 5 22643
subst 22570 22572 22534 22632 22644
refl 22566
law 22646
subst 22569 22565 22534 22645 22647
+ 22555 1
+ 13733 22633
= 22649 22650
spec 14134 22544 14135
spec 22651 5 22652
subst 22564 22566 22535 22648 22653
refl 22560
law 22655
subst 22563 22559 22535 22654 22656
+ 22556 1
+ 14378 22649
= 22658 22659
spec 15375 22545 15376
spec 22660 5 22661
subst 22558 22560 22536 22657 22662
= 22540 42
= 22539 1
+ 22527 17
+ 64 22666
+ 51 112
* 22667 22668
+ 22548 112
+ 14378 22670
* 22671 22081
= 22672 1
+ 64 13692
+ 22674 22544
+ 14378 13733
+ 22676 1
+ 14378 13761
= 22677 22678
spec 15375 13692 15376
spec 22679 22544 22680
* 64 22668
* 22666 22668
+ 22682 22683
* 14378 22081
* 22670 22081
+ 22685 22686
= 22687 1
+ 22674 22683
+ 22676 22686
= 22690 22677
= 22686 1
+ 22527 22530
+ 22693 22531
+ 22548 22551
+ 22695 1
+ 22548 22582
= 22696 22697
spec 22641 22530 22642
spec 22698 22531 22699
* 22527 22668
* 17 22668
+ 22701 22702
* 22548 22081
* 112 22081
+ 22704 22705
= 22706 1
+ 22693 22702
+ 22695 22705
= 22709 22696
= 22705 1
+ 21948 3228
* 112 51
+ 22713 2858
= 22714 22598
spec 53 17 2772
refl 22712
law 22717
subst 22715 21948 17 22716 22718
* 112 250
+ 22713 343
= 22720 22721
* 127 8
* 127 5
+ 22724 14193
= 22723 22725
all 22726
spec 74 17 2772
spec 22727 51 22728
spec 22722 112 22729
subst 22711 22712 22531 22719 22730
refl 22708
law 22732
subst 22710 22702 22531 22731 22733
+ 1 22705
= 22706 22735
= 22704 1
* 22527 51
* 22527 112
+ 22738 22739
* 22548 51
* 22548 127
+ 22741 22742
= 22743 1
+ 22527 22739
+ 22548 22742
= 22746 22575
= 22742 1
* 3228 112
* 1 22749
* 2858 127
* 5 22751
= 22752 59
* 2858 1
* 112 14193
= 22754 22755
* 22724 1
* 127 59
= 22757 22758
all 22759
spec 86 17 2772
spec 22760 112 22761
spec 22756 112 22762
refl 22750
law 22764
subst 22753 22749 22529 22763 22765
* 22548 1
* 5 22754
= 22767 22768
spec 85 3228 14240
spec 22769 112 22770
subst 22748 22750 22530 22766 22771
refl 22745
law 22773
subst 22747 22739 22530 22772 22774
+ 1 22742
= 22743 22776
spec 53 22527 2772
refl 22740
law 22779
subst 22777 22738 22527 22778 22780
subst 22744 22745 22693 22775 22781
* 22548 250
+ 22741 22767
= 22783 22784
* 22636 8
* 22636 5
* 22636 1
+ 22787 22788
= 22786 22789
all 22790
spec 74 22527 2772
spec 22791 51 22792
spec 22785 112 22793
subst 22737 22740 22693 22782 22794
refl 22703
law 22796
subst 22736 22701 22693 22795 22797
subst 22707 22708 22694 22734 22798
* 22670 1
+ 22767 343
= 22800 22801
* 22637 1
+ 22788 59
= 22803 22804
all 22805
spec 80 22527 2772
spec 22806 17 22807
spec 22802 22668 22808
subst 22692 22703 22694 22799 22809
subst 22692 22694 22544 22700 22810
refl 22689
law 22812
subst 22691 22683 22544 22811 22813
+ 1 22686
= 22687 22815
= 22685 1
* 64 51
+ 22818 14383
* 14378 51
+ 22820 14386
= 22821 1
+ 64 14383
+ 14378 14386
= 22824 14463
refl 22823
law 22826
subst 22825 14383 13692 14432 22827
+ 1 14386
= 22821 22829
spec 53 64 2772
refl 22819
law 22832
subst 22830 22818 64 22831 22833
subst 22822 22823 22674 22828 22834
* 14378 250
+ 22820 14428
= 22836 22837
spec 15338 51 15339
spec 22838 112 22839
subst 22817 22819 22674 22835 22840
refl 22684
law 22842
subst 22816 22682 22674 22841 22843
subst 22688 22689 22675 22814 22844
* 22671 1
+ 14428 22800
= 22846 22847
spec 14445 22666 14446
spec 22848 22668 22849
subst 22673 22684 22675 22845 22850
subst 22673 22675 22546 22681 22851
* 22667 384
* 22671 647
= 22854 22846
= 647 1
+ 112 51
spec 9003 51 9004
= 1 22103
= 22103 1
s 11152
= 22107 193
add0 112
law 22863
refl 22861
law 22865
subst 22862 11152 112 22864 22866
addS 112 0
law 22868
subst 22860 22861 384 22867 22869
refl 22857
law 22871
subst 22859 22857 384 22870 22872
subst 22856 22857 22668 22858 22873
refl 22853
law 22875
subst 22855 384 22668 22874 22876
* 1 647
= 22539 22878
= 22538 1
+ 64 22527
+ 22881 17
+ 14378 22548
+ 22883 1
+ 14378 22575
= 22884 22885
spec 15375 22527 15376
spec 22886 17 22887
= 22538 8718
= 22537 1
* 1 22585
* 5 25
+ 14378 59
= 22892 22893
spec 73 5 21994
spec 22894 3228 22895
= 22537 59
= 22523 1
= 22523 42
= 14193 3232
spec 66 112 2772
spec 22900 17 22901
refl 531
law 22903
subst 22899 434 3228 22902 22904
subst 22898 14440 22585 22601 22905
refl 534
law 22907
subst 22897 531 22585 22906 22908
subst 22890 22891 22881 22896 22909
refl 535
law 22911
subst 22889 534 22881 22910 22912
subst 22880 22882 22667 22888 22913
refl 536
law 22915
subst 22879 535 22667 22914 22916
subst 22665 22853 22669 22877 22917
subst 22665 22669 22546 22852 22918
refl 537
law 22920
subst 22664 536 22546 22919 22921
subst 22542 22547 22536 22663 22922
subst 22541 537 22536 22923 22921
+ 22530 22585
+ 22527 22925
+ 13692 22926
+ 64 22927
+ 17 22928
+ 17 2858
+ 22551 22930
+ 22548 22931
+ 13733 22932
+ 14378 22933
+ 112 22934
= 22935 1
+ 17 22927
+ 64 22937
+ 112 22933
+ 14378 22939
= 22940 14463
= 22939 1
+ 17 22926
+ 13692 22943
+ 112 22932
+ 13733 22945
= 22946 13761
= 22945 1
+ 17 22925
+ 22527 22949
+ 112 22931
+ 22548 22951
= 22952 22575
= 22951 1
+ 22530 22586
+ 112 22930
+ 22551 22956
= 22957 22582
refl 22955
law 22959
subst 22958 22586 22532 22593 22960
+ 112 22582
+ 22551 113
= 22962 22963
spec 22590 22530 22591
spec 22964 22585 22965
subst 22954 22955 22533 22961 22966
refl 22950
law 22968
subst 22953 22949 22533 22967 22969
+ 112 22575
+ 22548 113
= 22971 22972
spec 22590 22527 22591
spec 22973 22925 22974
subst 22948 22950 22534 22970 22975
refl 22944
law 22977
subst 22947 22943 22534 22976 22978
+ 112 13761
+ 13733 113
= 22980 22981
spec 22590 13692 22591
spec 22982 22926 22983
subst 22942 22944 22535 22979 22984
refl 22938
law 22986
subst 22941 22937 22535 22985 22987
+ 112 14463
+ 14378 113
= 22989 22990
spec 22590 64 22591
spec 22991 22927 22992
subst 22936 22938 22536 22988 22993
= 22525 113
= 22524 1
+ 1 2275
+ 51 22997
* 22998 22585
+ 5 13701
+ 51 23000
* 23001 22930
= 23002 1
+ 13692 22693
+ 64 23004
+ 22585 23005
+ 13733 22695
+ 14378 23007
+ 22930 23008
= 23009 1
+ 22530 3228
+ 22527 23011
+ 13692 23012
+ 64 23013
+ 5 23014
+ 22551 2858
+ 22548 23016
+ 13733 23017
+ 14378 23018
+ 17 23019
= 23020 1
+ 5 23013
+ 64 23022
+ 17 23018
+ 14378 23024
= 23025 14463
= 23024 1
+ 5 23012
+ 13692 23028
+ 17 23017
+ 13733 23030
= 23031 13761
= 23030 1
+ 5 23011
+ 22527 23034
+ 17 23016
+ 22548 23036
= 23037 22575
+ 17 22582
+ 22551 25
= 23039 23040
spec 22176 22530 22177
spec 23041 3228 23042
refl 23035
law 23044
subst 23038 23034 22925 23043 23045
+ 17 22575
+ 22548 25
= 23047 23048
spec 22176 22527 22177
spec 23049 23011 23050
subst 23033 23035 22926 23046 23051
refl 23029
law 23053
subst 23032 23028 22926 23052 23054
+ 17 13761
+ 13733 25
= 23056 23057
spec 22176 13692 22177
spec 23058 23012 23059
subst 23027 23029 22927 23055 23060
refl 23023
law 23062
subst 23026 23022 22927 23061 23063
+ 17 14463
+ 14378 25
= 23065 23066
spec 22176 64 22177
spec 23067 23013 23068
subst 23021 23023 22928 23064 23069
+ 3228 23005
+ 5 23071
+ 2858 23008
+ 17 23073
= 23074 25
= 23073 1
+ 3228 23004
+ 64 23077
+ 2858 23007
+ 14378 23079
= 23080 14463
= 23079 1
+ 3228 22693
+ 13692 23083
+ 2858 22695
+ 13733 23085
= 23086 13761
= 23085 1
+ 3228 22530
+ 22527 23089
+ 2858 22551
+ 22548 23091
= 23092 22575
spec 22599 22530 22600
refl 23090
law 23095
subst 23093 23089 23011 23094 23096
+ 2858 22575
+ 22548 2864
= 23098 23099
+ 3256 8
+ 5 3262
= 23101 23102
all 23103
spec 34 3228 2772
spec 23104 22527 23105
spec 23100 22530 23106
subst 23088 23090 23012 23097 23107
refl 23084
law 23109
subst 23087 23083 23012 23108 23110
+ 2858 13761
+ 13733 2864
= 23112 23113
spec 23104 13692 23105
spec 23114 22693 23115
subst 23082 23084 23013 23111 23116
refl 23078
law 23118
subst 23081 23077 23013 23117 23119
+ 2858 14463
+ 14378 2864
= 23121 23122
spec 23104 64 23105
spec 23123 23004 23124
subst 23076 23078 23014 23120 23125
refl 23072
law 23127
subst 23075 23071 23014 23126 23128
+ 22930 1
+ 17 2864
= 23130 23131
spec 21854 3228 21855
spec 23132 23005 23133
subst 23010 23072 23015 23129 23134
subst 23010 23015 22928 23070 23135
* 51 22585
* 22997 22585
+ 23137 23138
* 51 22930
* 23000 22930
+ 23140 23141
= 23142 1
+ 22585 23138
+ 22930 23141
= 23145 23130
= 23141 1
+ 13692 22530
+ 22881 23148
+ 13733 22551
+ 22883 23150
= 23151 1
+ 22527 23148
+ 64 23153
+ 22548 23150
+ 14378 23155
= 23156 14463
+ 22548 13761
+ 13733 22575
= 23158 23159
+ 22636 1
+ 5 23161
= 22639 23162
all 23163
spec 34 22527 2772
spec 23164 13692 23165
spec 23160 22530 23166
refl 23154
law 23168
subst 23157 23153 23004 23167 23169
spec 22886 23148 22887
subst 23152 23154 23005 23170 23171
* 2275 22585
+ 22891 23173
* 5 22930
* 13701 22930
+ 23175 23176
= 23177 1
+ 22881 23173
+ 22883 23176
= 23180 22884
= 23176 1
* 2275 5
* 2275 3228
+ 23183 23184
* 13701 17
* 13701 2858
+ 23186 23187
= 23188 1
+ 13692 23184
+ 13733 23187
= 23191 13761
= 23187 1
* 112 3228
* 1 23194
* 127 2858
* 5 23196
= 23197 59
= 23196 1
* 434 112
* 7416 127
= 23201 3232
refl 23200
law 23203
subst 23202 434 3228 22902 23204
= 1 23201
* 7416 1
* 127 343
= 23207 23208
spec 14180 17 14181
spec 23209 112 23210
subst 23206 23200 23194 23211 23204
subst 23199 23200 22749 23205 23212
subst 23199 22749 22529 22763 23213
refl 23195
law 23215
subst 23198 23194 22529 23214 23216
* 13701 1
* 5 14193
= 23218 23219
spec 85 112 14240
spec 23220 3228 23221
subst 23193 23195 22530 23217 23222
refl 23190
law 23224
subst 23192 23184 22530 23223 23225
+ 1 23187
= 23188 23227
= 23186 1
* 1 148
* 5 146
= 23231 59
spec 22900 5 22901
refl 23230
law 23234
subst 23232 148 2338 23233 23235
spec 23220 5 23221
subst 23229 23230 13692 23236 23237
refl 23185
law 23239
subst 23228 23183 13692 23238 23240
subst 23189 23190 23148 23226 23241
* 13701 25
+ 23186 23218
= 23243 23244
* 12693 8
* 12693 5
* 12693 1
+ 23247 23248
= 23246 23249
all 23250
spec 74 2275 2772
spec 23251 5 23252
spec 23245 3228 23253
subst 23182 23185 23148 23242 23254
refl 23179
law 23256
subst 23181 23173 23148 23255 23257
+ 1 23176
= 23177 23259
refl 23174
law 23261
subst 23260 22891 22881 22896 23262
subst 23178 23179 23149 23258 23263
* 23000 1
+ 59 23218
= 23265 23266
spec 79 2275 22019
spec 23267 22585 23268
subst 23147 23174 23149 23264 23269
subst 23147 23149 23005 23172 23270
refl 23144
law 23272
subst 23146 23138 23005 23271 23273
+ 1 23141
= 23142 23275
= 23140 1
* 51 3228
+ 257 23278
* 51 2858
+ 6067 23280
= 23281 1
+ 5 23278
+ 17 23280
= 23284 25
spec 56 3228 2772
refl 23283
law 23287
subst 23285 23278 3228 23286 23288
+ 1 23280
= 23281 23290
refl 23279
law 23292
subst 23291 257 5 14532 23293
subst 23282 23283 22585 23289 23294
* 51 25
+ 6067 55
= 23296 23297
spec 14359 5 14360
spec 23298 3228 23299
subst 23277 23279 22585 23295 23300
refl 23139
law 23302
subst 23276 23137 22585 23301 23303
subst 23143 23144 23006 23274 23304
* 23001 1
+ 55 23265
= 23306 23307
spec 12775 22997 12776
spec 23308 22585 23309
subst 23003 23139 23006 23305 23310
subst 23003 23006 22928 23136 23311
* 22998 531
* 23001 22523
= 23314 23306
refl 23313
law 23316
subst 23315 531 22585 22906 23317
* 1 22523
= 22524 23319
= 752 1
+ 22997 51
+ 23000 51
= 23323 1
+ 51 2275
+ 1 23325
+ 5 250
= 23327 12379
spec 34 1 2772
spec 33 51 23329
spec 23328 2275 23330
+ 2275 51
+ 1 23332
+ 13701 51
+ 5 23334
= 23335 8
+ 13701 1
+ 1 13701
= 23337 23338
spec 15 2275 2772
spec 23339 51 23340
refl 23333
law 23342
subst 23336 23332 23325 23341 23343
+ 23000 1
+ 5 23337
= 23345 23346
spec 22 2275 21895
spec 23347 51 23348
subst 23324 23333 23326 23344 23349
subst 23324 23326 22998 23331 23350
s 22997
= 1 23323
+ 22997 0
s 23354
+ 23000 0
s 23356
= 23357 193
add0 22997
law 23359
refl 23355
law 23361
subst 23358 23354 22997 23360 23362
addS 22997 0
law 23364
subst 23324 23355 23352 23363 23365
refl 23322
law 23367
subst 23353 23322 23352 23366 23368
= 752 193
= 654 1
* 22668 1
* 22081 5
= 23373 1
+ 55 343
+ 257 22724
= 23376 1
+ 1 343
+ 5 22724
= 23379 8
spec 22900 1 22901
refl 23378
law 23382
subst 23380 343 2275 23381 23383
+ 1 22724
= 23376 23385
refl 23375
law 23387
subst 23386 55 1 5778 23388
subst 23377 23378 22997 23384 23389
* 22081 1
+ 55 14193
= 23391 23392
spec 12775 112 12776
spec 23393 1 23394
subst 23374 23375 22997 23390 23395
= 654 64
refl 389
law 23398
subst 23397 384 22668 22874 23399
subst 23371 23372 22997 23396 23400
refl 530
law 23402
subst 23370 389 22997 23401 23403
subst 23321 23352 23322 23369 23404
subst 23321 23322 22998 23351 23405
refl 532
law 23407
subst 23320 530 22998 23406 23408
subst 22996 23313 22999 23318 23409
subst 22996 22999 22928 23312 23410
refl 533
law 23412
subst 22995 532 22928 23411 23413
subst 22526 22929 22536 22994 23414
subst 22526 22536 537 22924 23415
gen 23416
gen 23417
gen 23418
gen 23419
mp 542 22522 23420
intro 23421
imp 509 21333
all 23423
imp 23424 89
all 23425
imp 23426 89
imp 204 23427
all 23428
spec 23428 1 2772
spec 92 1 2772
mp 92 23430 23431
intro 23432
imp 388 21333
all 23434
imp 23435 89
all 23436
imp 23437 89
imp 465 23438
imp 23428 23439
all 23440
imp 1150 520
all 23442
imp 23443 89
all 23444
imp 23445 89
imp 97 23446
ind 23428
* 6 112
s 23449
* 23450 1
* 277 0
s 23452
= 23451 23453
imp 23454 89
all 23455
imp 23456 89
imp 1150 23457
all 23458
spec 23444 0 2772
spec 181 1 2772
imp 97 186
imp 275 23462
all 15541
spec 125 193 2772
spec 23464 0 23465
spec 23463 1 23466
mp 1150 23467 2772
mp 97 23468 9182
mp 180 23461 23469
intro 23470
dne 23471
intro 23472
gen 23473
mp 23459 23460 23474
intro 23475
intro 23476
mp 23447 23448 23477
spec 20579 5 20580
mp 102 23479 20582
mp 465 23480 2772
mp 204 2772 23481
* 20075 17
s 23483
= 21343 23484
imp 23485 89
all 23486
imp 23487 89
imp 10963 23488
all 23489
imp 23490 89
all 23491
imp 23492 89
* 470 5
= 23494 21533
imp 23495 89
all 23496
imp 23497 89
imp 23498 89
all 23499
* 600 5
= 23501 21544
imp 23502 89
all 23503
imp 23504 89
imp 23505 89
all 23506
imp 23507 89
imp 10920 23508
imp 10753 23509
imp 20073 23510
imp 5940 23511
imp 3202 20119
imp 254 23513
all 23514
* 771 5
s 21569
= 23516 23517
imp 23518 89
all 23519
imp 23520 89
imp 23521 89
all 23522
imp 23523 89
imp 465 23524
imp 9302 23525
imp 23515 23526
imp 5944 23527
all 23528
= 59 776
imp 23530 89
all 23531
imp 23532 89
imp 449 23533
imp 254 23534
all 23535
* 804 5
* 19388 1
s 23538
= 23537 23539
imp 23540 89
all 23541
imp 23542 89
imp 23543 89
all 23544
imp 23545 89
imp 465 23546
imp 461 23547
imp 23536 23548
imp 6084 23549
all 23550
all 23551
spec 486 112 2772
spec 23552 17 23553
spec 23529 17 23554
spec 23512 5 23555
mp 445 23556 2772
mp 457 23557 2772
spec 92 17 2772
mp 10697 23558 23559
mp 826 23560 2772
= 7 649
imp 23562 89
all 23563
imp 23564 89
* 21674 17
s 23566
= 21706 23567
imp 23568 89
all 23569
imp 23570 89
imp 23565 23571
all 23572
imp 23573 89
all 23574
imp 23575 89
= 7 859
imp 23577 89
all 23578
imp 23579 89
* 20332 1
* 20363 17
s 23582
= 23581 23583
imp 23584 89
all 23585
imp 23586 89
imp 23580 23587
all 23588
imp 23589 89
all 23590
imp 23591 89
* 127 23567
+ 23593 17
* 21674 23594
s 23595
= 21706 23596
imp 23597 89
all 23598
imp 23599 89
imp 23565 23600
all 23601
* 17 21533
+ 23603 1
spec 23590 23604 2772
* 804 1
= 23606 5
imp 23607 89
all 23608
imp 23609 89
s 21779
* 21392 23611
* 112 23611
+ 23613 5
* 20075 23614
s 23615
= 1 23596
* 21674 1
s 23618
* 127 23619
+ 23620 1
* 21674 23621
s 23622
* 21676 23619
= 23623 23624
* 20363 1
s 23626
* 5 23627
+ 23628 1
* 20363 23629
s 23630
* 20363 5
s 23632
* 23633 23627
= 23631 23634
all 23635
spec 497 20075 2772
spec 23636 112 23637
spec 23625 5 23638
refl 23616
law 23640
subst 23617 23616 23612 23639 23641
imp 9569 89
* 21676 23567
= 21706 23644
imp 23645 89
all 23646
imp 23647 89
* 20363 450
s 23649
= 23606 23650
imp 23651 89
all 23652
imp 23653 89
* 23650 5
= 23606 23655
imp 23656 89
all 23657
imp 23658 89
imp 23654 23659
= 21626 17
imp 23661 89
all 23662
imp 23663 89
= 21626 69
imp 23665 89
all 23666
imp 23667 89
imp 23664 23668
all 23669
* 193 598
s 23671
spec 354 23672 2772
spec 23670 21392 23673
spec 23660 23611 23674
= 7 450
imp 23676 89
all 23677
imp 23678 89
= 23581 23650
imp 23680 89
all 23681
imp 23682 89
imp 21703 23683
spec 23684 1 2772
spec 209 127 21280
spec 357 1 2772
spec 356 127 23687
mp 23565 23688 2772
mp 10107 23686 23689
mp 23643 23690 2772
mp 23679 23685 23691
mp 21710 23675 23692
mp 23648 2772 23693
intro 23694
* 20363 112
s 23696
* 23650 23697
= 23581 23698
imp 23699 89
all 23700
imp 23701 89
subst 243 1 127 2772 7820
* 859 776
s 23704
* 23705 1
= 23706 5
imp 23707 89
all 23708
imp 23709 89
* 23611 21392
= 1 23644
* 21676 1
* 1 21676
= 23713 23714
spec 66 21392 2772
spec 23715 23611 23716
refl 23612
law 23718
subst 23712 23612 23711 23717 23719
* 19358 1
= 23721 23567
imp 23722 89
all 23723
imp 23724 89
= 23706 23697
imp 23726 89
all 23727
imp 23728 89
* 23697 5
= 23706 23730
imp 23731 89
all 23732
imp 23733 89
imp 23729 23734
* 1016 809
s 23736
* 23737 1
= 23738 17
imp 23739 89
all 23740
imp 23741 89
= 23738 69
imp 23743 89
all 23744
imp 23745 89
imp 23742 23746
all 23747
spec 354 19329 2772
spec 23748 23611 23749
spec 23735 21392 23750
* 19329 17
= 23752 23611
spec 23723 17 2772
mp 23753 23754 2772
intro 23755
mp 23725 23751 23756
subst 23710 23711 23612 23720 23757
subst 23702 127 1 23703 23758
mp 23648 2772 23759
intro 23760
mp 23643 23695 23761
intro 23762
dne 23763
subst 23610 23612 23616 23642 23764
intro 23765
gen 23766
mp 23602 23605 23767
intro 23768
mp 23592 2772 23769
intro 23770
gen 23771
mp 23497 2772 23772
intro 23773
dne 23774
mp 23576 2772 23775
intro 23776
gen 23777
mp 23500 23561 23778
intro 23779
dne 23780
mp 23493 2772 23781
intro 23782
gen 23783
mp 23426 23482 23784
intro 23785
dne 23786
intro 23787
intro 23788
gen 23789
mp 23441 23478 23790
mp 23429 23433 23791
intro 23792
intro 23793
gen 23794
gen 23795
mp 529 23422 23796
intro 23797
s 148
* 17 23799
+ 23800 5
* 112 23801
s 23802
= 23803 1
* 17 17
* 5 23805
* 1 23806
+ 14473 14378
+ 23807 23808
+ 51 23809
s 434
* 23811 23799
= 1 23812
= 23812 1
+ 51 14378
+ 51 14473
* 23815 23816
+ 51 3228
+ 51 2338
* 23818 23819
= 23820 1
+ 23807 14378
+ 23816 23822
* 5 22529
+ 23824 3228
+ 23819 23825
= 23826 1
+ 14473 23822
+ 51 23828
+ 2338 23825
+ 51 23830
= 23831 250
+ 23824 1
+ 2338 23833
+ 2338 1
+ 23824 23835
= 23834 23836
+ 3331 8
+ 3331 1
+ 5 23839
= 23838 23840
all 23841
spec 34 14473 2772
spec 23842 23807 23843
spec 23837 14378 23844
refl 23829
law 23846
subst 23832 23828 23809 23845 23847
+ 23819 1
+ 51 23835
= 23849 23850
spec 12381 14473 12382
spec 23851 23822 23852
subst 23827 23829 23810 23848 23853
* 51 23816
* 14378 23816
+ 23855 23856
* 51 23819
* 3228 23819
+ 23858 23859
= 23860 1
+ 23816 23856
+ 23819 23859
= 23863 23849
= 23859 1
+ 14378 23807
+ 3228 1
+ 1 3228
= 23867 23868
spec 15 14378 2772
spec 23869 23807 23870
* 14378 14473
+ 22820 23872
* 3228 51
* 3228 2338
+ 23874 23875
= 23876 1
+ 14378 23872
+ 3228 23875
= 23879 23867
= 23875 1
* 1 23805
* 5 23882
* 5 22528
* 17 23884
= 23885 1
* 64 23805
spec 14430 23805 14431
* 59 23805
* 69 22528
* 1 22528
= 23890 23891
refl 23889
law 23893
subst 23892 59 64 14476 23894
= 1 23890
spec 84 23805 14481
subst 23896 23889 23883 23897 23894
subst 23886 23889 23887 23895 23898
subst 23886 23887 23807 23888 23899
* 17 14473
* 5 23901
* 112 2338
* 17 23903
= 23904 70
= 23903 1
* 14473 17
* 2338 1
* 5 343
= 23908 23909
spec 85 17 14240
spec 23910 17 23911
* 70 17
* 148 112
= 23914 2275
spec 16969 1 16970
refl 23913
law 23917
subst 23915 70 14473 23916 23918
= 1 23914
spec 22760 1 22761
spec 4787 17 23921
subst 23920 23913 23901 23922 23918
subst 23906 23913 23907 23919 23923
subst 23906 23907 23882 23912 23924
refl 23902
law 23926
subst 23905 23901 23882 23925 23927
spec 16978 14473 16979
subst 23881 23902 23883 23928 23929
subst 23881 23883 23807 23900 23930
refl 23878
law 23932
subst 23880 23872 23807 23931 23933
+ 1 23875
= 23876 23935
spec 53 14378 2772
refl 23873
law 23938
subst 23936 22820 14378 23937 23939
subst 23877 23878 23866 23934 23940
* 3228 250
+ 23874 14442
= 23942 23943
* 2858 8
* 2858 5
+ 23946 22754
= 23945 23947
all 23948
spec 74 14378 2772
spec 23949 51 23950
spec 23944 14473 23951
subst 23865 23873 23866 23941 23952
subst 23865 23866 23822 23871 23953
refl 23862
law 23955
subst 23864 23856 23822 23954 23956
+ 1 23859
= 23860 23958
= 23858 1
* 51 14473
+ 16566 23961
* 51 2338
+ 16566 23963
= 23964 1
+ 51 23961
+ 51 23963
= 23967 250
spec 56 14473 2772
refl 23966
law 23970
subst 23968 23961 14473 23969 23971
+ 1 23963
= 23964 23973
refl 23962
law 23975
subst 23974 16566 51 16646 23976
subst 23965 23966 23816 23972 23977
* 51 250
+ 16566 55
= 23979 23980
spec 14359 51 14360
spec 23981 14473 23982
subst 23960 23962 23816 23978 23983
refl 23857
law 23985
subst 23959 23855 23816 23984 23986
subst 23861 23862 23823 23957 23987
* 23818 1
+ 55 14442
= 23989 23990
spec 12775 14378 12776
spec 23991 23816 23992
subst 23821 23857 23823 23988 23993
subst 23821 23823 23810 23854 23994
* 23815 488
* 23818 23799
= 23997 23989
= 23799 1
+ 14473 51
+ 1 2338
= 23835 24001
spec 15 14473 2772
spec 24002 51 24003
s 14473
+ 2338 51
= 1 24006
= 24006 1
+ 14473 0
s 24009
+ 2338 0
s 24011
= 24012 193
add0 14473
law 24014
refl 24010
law 24016
subst 24013 24009 14473 24015 24017
addS 14473 0
law 24019
subst 24008 24010 24005 24018 24020
refl 24000
law 24022
subst 24007 24000 24005 24021 24023
= 23799 193
refl 488
law 24026
subst 24025 70 14473 23916 24027
subst 23999 24005 24000 24024 24028
subst 23999 24000 23816 24004 24029
refl 23996
law 24031
subst 23998 488 23816 24030 24032
* 1 23799
= 23812 24034
= 23811 1
+ 14378 51
spec 23869 51 23870
s 14378
+ 3228 51
= 1 24040
= 24040 1
+ 14378 0
s 24043
+ 3228 0
s 24045
= 24046 193
add0 14378
law 24048
refl 24044
law 24050
subst 24047 24043 14378 24049 24051
addS 14378 0
law 24053
subst 24042 24044 24039 24052 24054
refl 24037
law 24056
subst 24041 24037 24039 24055 24057
= 23811 193
refl 493
law 24060
subst 24059 69 14378 16971 24061
subst 24036 24039 24037 24058 24062
subst 24036 24037 23815 24038 24063
refl 494
law 24065
subst 24035 493 23815 24064 24066
subst 23814 23996 23817 24033 24067
subst 23814 23817 23810 23995 24068
subst 23813 494 23810 24069 24066
+ 23809 51
+ 2338 3228
+ 23824 24072
+ 24073 51
= 24074 1
+ 51 23808
+ 23807 24076
+ 23824 250
+ 51 23833
= 24078 24079
* 17 22550
+ 24081 8
+ 24081 1
+ 5 24083
= 24082 24084
all 24085
spec 34 23807 2772
spec 24086 51 24087
spec 24080 23808 24088
+ 23808 51
+ 23807 24090
+ 24072 51
+ 23824 24092
= 24093 23833
= 24092 1
+ 14473 23815
+ 2338 250
= 24097 23850
spec 23842 51 23843
spec 24098 14378 24099
+ 14473 24037
+ 2338 24040
= 24102 23835
refl 24101
law 24104
subst 24103 24037 23815 24038 24105
+ 24072 1
+ 2338 23867
= 24107 24108
+ 3331 5
+ 24110 1
= 24111 23838
all 24112
spec 23 14473 2772
spec 24113 14378 24114
spec 24109 51 24115
subst 24095 24101 24096 24106 24116
subst 24095 24096 24076 24100 24117
refl 24091
law 24119
subst 24094 24090 24076 24118 24120
+ 24073 1
+ 23824 24107
= 24122 24123
+ 24081 5
+ 24125 1
= 24126 24082
all 24127
spec 23 23807 2772
spec 24128 23808 24129
spec 24124 51 24130
subst 24075 24091 24077 24121 24131
subst 24075 24077 23810 24089 24132
s 23809
= 1 24074
+ 23809 0
s 24136
+ 24073 0
s 24138
= 24139 193
add0 23809
law 24141
refl 24137
law 24143
subst 24140 24136 23809 24142 24144
addS 23809 0
law 24146
subst 24075 24137 24134 24145 24147
refl 24071
law 24149
subst 24135 24071 24134 24148 24150
= 23803 193
= 23802 1
* 1 14378
+ 24154 5
+ 1 24155
* 17 24156
* 5 3228
+ 24158 17
+ 5 24159
* 112 24160
= 24161 1
* 17 24155
+ 70 24163
* 112 24159
+ 148 24165
= 24166 1
+ 14473 24163
+ 2338 24165
= 24169 23835
= 24165 1
* 17 24154
+ 24172 69
* 112 24158
+ 24174 434
= 24175 1
+ 23807 69
+ 23824 434
= 24178 23833
refl 24177
law 24180
subst 24179 69 14378 16971 24181
+ 1 434
= 24175 24183
= 24174 1
* 17 14378
* 1 24186
* 5 23194
= 24188 59
= 23194 1
* 14378 17
spec 16978 17 16979
* 69 17
= 23200 2275
refl 24193
law 24195
subst 24194 69 14378 16971 24196
= 1 23200
* 434 1
* 112 70
= 24199 24200
spec 22760 5 22761
spec 24201 17 24202
subst 24198 24193 24186 24203 24196
subst 24190 24193 24191 24197 24204
subst 24190 24191 23806 24192 24205
refl 24187
law 24207
subst 24189 24186 23806 24206 24208
* 14473 14378
spec 23910 14378 23911
* 70 14378
* 148 3228
= 24213 22527
refl 24212
law 24215
subst 24214 70 14473 23916 24216
= 1 24213
spec 4787 14378 23921
subst 24218 24212 24172 24219 24216
subst 24185 24212 24210 24217 24220
subst 24185 24210 24187 24211 24221
subst 24185 24187 23807 24209 24222
refl 24173
law 24224
subst 24184 24172 23807 24223 24225
subst 24176 24177 23822 24182 24226
+ 24158 1
* 112 24228
+ 24174 343
= 24229 24230
spec 22727 24154 22728
spec 24231 5 24232
subst 24171 24173 23822 24227 24233
refl 24168
law 24235
subst 24170 24163 23822 24234 24236
+ 1 24165
= 24166 24238
refl 24164
law 24240
subst 24239 70 14473 23916 24241
subst 24167 24168 23828 24237 24242
spec 22727 1 22728
spec 14898 24155 24244
subst 24162 24164 23828 24243 24245
subst 24162 23828 23809 23845 24246
= 23802 343
= 23801 1
+ 24155 1
+ 24159 5
= 24251 1
+ 24154 13
+ 24158 8
+ 5 24228
= 24254 24255
* 17 2858
+ 24257 8
+ 24257 1
+ 5 24259
= 24258 24260
all 24261
spec 34 24154 2772
spec 24262 1 24263
spec 24256 5 24264
+ 24154 8
+ 24158 18
= 24267 24228
refl 24266
law 24269
subst 24268 8 13 22134 24270
+ 24159 1
+ 24158 25
= 24272 24273
+ 24257 5
+ 24275 1
= 24276 24258
all 24277
spec 23 24154 2772
spec 24278 5 24279
spec 24274 1 24280
subst 24252 24266 24253 24271 24281
subst 24252 24253 24156 24265 24282
= 23801 13
= 23800 1
* 5 23816
* 17 23819
= 24287 1
+ 5 24154
spec 21306 24154 21307
* 5 14473
+ 11393 24291
* 17 2338
+ 21948 24293
= 24294 1
+ 5 24291
+ 17 24293
= 24297 25
= 24293 1
* 64 17
spec 14430 17 14431
* 59 17
* 69 112
= 24303 2275
refl 24302
law 24305
subst 24304 59 64 14476 24306
= 1 24303
spec 84 17 14481
subst 24308 24302 24291 24309 24306
subst 24299 24302 24300 24307 24310
subst 24299 24300 24154 24301 24311
refl 24296
law 24313
subst 24298 24291 24154 24312 24314
+ 1 24293
= 24294 24316
refl 24292
law 24318
subst 24317 11393 5 21966 24319
subst 24295 24296 24289 24315 24320
spec 21973 14473 21974
subst 24288 24292 24289 24321 24322
subst 24288 24289 24155 24290 24323
= 23800 70
refl 489
law 24326
subst 24325 488 23816 24030 24327
subst 24285 24286 24155 24324 24328
refl 490
law 24330
subst 24284 489 24155 24329 24331
subst 24249 24250 24156 24283 24332
refl 491
law 24334
subst 24248 490 24156 24333 24335
subst 24153 24157 23809 24247 24336
refl 492
law 24338
subst 24152 491 23809 24337 24339
subst 23804 24134 24071 24151 24340
subst 23804 24071 23810 24133 24341
subst 23804 23810 494 24070 24342
gen 24343
gen 24344
gen 24345
mp 498 23798 24346
intro 24347
* 15975 5
* 19329 1
s 24350
= 24349 24351
imp 24352 89
all 24353
imp 24354 89
imp 24355 89
all 24356
imp 24357 89
= 58 450
imp 24359 89
all 24360
spec 20072 193 2772
spec 329 1 2772
mp 329 24362 24363
imp 721 186
imp 19958 24365
spec 23464 17 23465
spec 24366 112 24367
+ 193 5
= 24369 17
spec 507 5 2772
+ 6 17
= 24372 1
+ 51 13
+ 168 5
= 1 24375
= 24375 1
+ 51 17
+ 24378 5
= 24379 1
+ 51 18
= 24381 250
refl 12379
law 24383
subst 24382 8 13 22134 24384
+ 24378 1
+ 51 25
= 24386 24387
spec 12381 5 12382
spec 24388 1 24389
subst 24380 12379 24374 24385 24390
= 24375 13
= 168 1
+ 5 51
spec 21306 51 21307
+ 17 51
= 1 24396
= 24396 1
s 11142
s 11144
= 24400 193
refl 24399
law 24402
subst 24401 11142 5 11388 24403
addS 5 0
law 24405
subst 24398 24399 6 24404 24406
refl 24394
law 24408
subst 24397 24394 6 24407 24409
subst 24393 24394 12377 24395 24410
refl 7
law 24412
subst 24392 6 12377 24411 24413
subst 24377 12378 24374 24391 24414
subst 24376 7 24374 24415 24413
+ 250 5
spec 12381 1 12382
spec 12380 5 24418
= 24372 42
= 6 1
spec 15 1 2772
spec 14 51 24422
= 1 24394
= 24394 1
s 7334
= 24399 193
add0 1
law 24428
refl 24426
law 24430
subst 24427 7334 1 24429 24431
addS 1 0
law 24433
subst 24425 24426 193 24432 24434
refl 16672
law 24436
subst 24424 16672 193 24435 24437
subst 24421 16672 250 24423 24438
refl 24369
law 24440
subst 24420 193 250 24439 24441
subst 24373 24417 24374 24419 24442
subst 24373 24374 7 24416 24443
subst 24373 7 17 2772 24444
mp 24370 24371 24445
intro 24446
mp 509 24368 24447
mp 1434 24448 2772
mp 10920 24364 24449
* 20214 5
s 23721
= 24451 24452
imp 24453 89
all 24454
imp 24455 89
imp 24456 89
all 24457
imp 24458 89
* 15975 1
* 15974 15974
* 15974 24461
s 24462
= 24460 24463
imp 24464 89
all 24465
= 250 15974
imp 24467 89
all 24468
imp 24469 89
spec 432 466 2772
spec 18179 450 18180
mp 18169 24472 18182
mp 5944 24473 2772
mp 24470 24471 24474
* 649 776
s 24476
* 24477 5
s 23706
= 24478 24479
imp 24480 89
all 24481
imp 24482 89
imp 24483 89
all 24484
imp 24485 89
* 647 17
* 647 20213
* 24487 24488
+ 24489 5
* 20214 24490
= 24491 24452
imp 24492 89
all 24493
imp 24494 89
* 384 15974
* 17796 24496
+ 24497 1
spec 24484 24498 2772
* 15975 24498
* 19329 24497
s 24501
= 24500 24502
spec 24493 24497 2772
= 24491 1
* 15975 24497
+ 24506 24460
* 20214 24489
+ 24508 24451
= 24509 1
+ 24506 24463
* 20213 20213
* 20213 24512
s 24513
+ 24508 24514
= 24515 1
* 599 24497
s 24517
+ 24506 24518
* 19267 24489
s 24520
+ 24508 24521
= 24522 1
+ 15975 599
* 24524 24497
s 24525
+ 20214 19267
* 24527 24489
s 24528
* 1 24489
s 24530
= 24529 24531
= 1 19358
= 19358 1
+ 384 168
* 24535 598
s 24536
+ 647 384
* 24538 605
s 24539
= 24540 1
+ 15974 599
s 24542
= 1 24527
+ 20214 1
+ 20213 1
s 24546
= 24545 24547
spec 11 15974 2772
spec 24548 599 24549
refl 24524
law 24551
subst 24544 24524 24543 24550 24552
= 24540 193
* 24538 1
+ 657 389
= 24555 24556
+ 649 5
* 24558 1
+ 11517 59
= 24559 24560
all 24561
spec 80 384 2772
spec 24562 168 24563
spec 24557 598 24564
refl 24537
law 24566
subst 24554 24536 24542 24565 24567
subst 24541 24543 24524 24553 24568
s 4795
= 19358 24570
s 1786
= 1 24538
addS 384 17
law 24574
refl 24535
law 24576
subst 24573 24535 24572 24575 24577
= 649 193
+ 647 112
= 1 24580
refl 1786
law 24582
subst 24581 1786 127 2772 24583
refl 647
law 24585
subst 24579 127 1786 24584 24586
subst 22102 24572 24535 24578 24587
refl 19329
law 24589
subst 24571 647 24535 24588 24590
subst 24534 24537 24524 24569 24591
subst 24533 19329 24524 24592 24590
refl 24526
law 24594
subst 24532 24524 19329 24593 24595
+ 24506 24517
s 24597
+ 24508 24520
s 24599
= 24600 193
= 1 24528
* 24527 1
* 20214 1
* 19267 1
+ 24604 24605
= 24603 24606
+ 24477 5
* 24608 1
* 24477 1
+ 24610 59
= 24609 24611
all 24612
spec 80 15975 2772
spec 24613 599 24614
spec 24607 24497 24615
refl 24525
law 24617
subst 24602 24525 24597 24616 24618
refl 24598
law 24620
subst 24601 24597 24525 24619 24621
addS 24506 24517
law 24623
subst 24523 24598 24526 24622 24624
subst 24523 24526 24502 24596 24625
+ 24508 193
= 24515 24627
= 1 24520
= 24520 1
* 168 17796
* 598 24496
* 24631 24632
* 605 24488
* 1 24634
= 24635 24513
* 384 24487
= 1 24637
= 24637 1
* 384 291
* 647 19010
= 24641 657
refl 24640
law 24643
subst 24642 291 598 2772 24644
+ 24158 2338
+ 14378 24646
+ 5 24647
= 1 24641
= 24641 1
+ 5 14378
* 22668 24651
* 22081 22531
= 24653 1
+ 24651 24646
+ 22531 1
+ 17 23867
= 24656 24657
spec 21854 14378 21855
spec 24658 24646 24659
* 51 24651
* 112 24651
+ 24661 24662
* 51 22531
* 127 22531
+ 24664 24665
= 24666 1
+ 24651 24662
+ 22531 24665
= 24669 24656
= 24665 1
+ 2338 24158
+ 1 3331
= 23839 24673
spec 15 2338 2772
spec 24674 24158 24675
* 112 14378
+ 148 24677
* 127 3228
+ 146 24679
= 24680 1
+ 2338 24677
+ 3331 24679
= 24683 23839
= 24679 1
* 5 434
* 17 7416
= 24687 70
refl 24686
law 24689
subst 24688 434 3228 22902 24690
* 2338 17
* 3331 1
* 17 14193
= 24693 24694
spec 4788 112 4789
spec 24695 17 24696
* 148 17
* 146 112
= 24699 2275
refl 24698
law 24701
subst 24700 148 2338 23233 24702
= 1 24699
* 146 1
* 127 70
= 24705 24706
spec 14180 5 14181
spec 24707 17 24708
subst 24704 24698 24677 24709 24702
subst 24685 24698 24692 24703 24710
subst 24685 24692 24686 24697 24711
subst 24685 24686 24158 24691 24712
refl 24682
law 24714
subst 24684 24677 24158 24713 24715
+ 1 24679
= 24680 24717
refl 24678
law 24719
subst 24718 148 2338 23233 24720
subst 24681 24682 24672 24716 24721
* 127 25
+ 146 14193
= 24723 24724
* 450 8
+ 2201 2203
= 24726 24727
all 24728
spec 74 112 2772
spec 24729 5 24730
spec 24725 14378 24731
subst 24671 24678 24672 24722 24732
subst 24671 24672 24646 24676 24733
refl 24668
law 24735
subst 24670 24662 24646 24734 24736
+ 1 24665
= 24666 24738
= 24664 1
* 51 14378
+ 257 24741
+ 6067 23278
= 24743 1
+ 5 24741
+ 17 23278
= 24746 25
spec 56 14378 2772
refl 24745
law 24749
subst 24747 24741 14378 24748 24750
+ 1 23278
= 24743 24752
refl 24742
law 24754
subst 24753 257 5 14532 24755
subst 24744 24745 24651 24751 24756
spec 23298 14378 23299
subst 24740 24742 24651 24757 24758
refl 24663
law 24760
subst 24739 24661 24651 24759 24761
subst 24667 24668 24655 24737 24762
spec 23393 24651 23394
subst 24654 24663 24655 24763 24764
subst 24654 24655 24648 24660 24765
* 22668 291
* 22081 19010
= 24768 23391
= 19010 1
* 24378 5
* 22668 17
= 24772 1
+ 257 69
+ 6067 434
= 24775 1
+ 5 69
+ 17 434
= 24778 25
refl 24777
law 24780
subst 24779 69 14378 16971 24781
= 24775 24183
refl 24774
law 24784
subst 24783 257 5 14532 24785
subst 24776 24777 24651 24782 24786
= 23372 23375
spec 12775 17 12776
spec 24788 5 24789
subst 24773 24774 24651 24787 24790
= 19010 14473
= 384 1
spec 8719 51 8720
= 1 22857
= 22857 1
= 22861 193
add0 17
law 24798
refl 24400
law 24800
subst 24797 11144 17 24799 24801
addS 17 0
law 24803
subst 24796 24400 168 24802 24804
refl 24396
law 24806
subst 24795 24396 168 24805 24807
subst 24793 24396 24378 24794 24808
refl 291
law 24810
subst 24792 168 24378 24809 24811
subst 24770 24771 24651 24791 24812
refl 24767
law 24814
subst 24769 291 24651 24813 24815
* 1 19010
= 24641 24817
subst 24818 384 22668 22874 24644
subst 24650 24767 24652 24816 24819
subst 24650 24652 24648 24766 24820
subst 24649 24640 24648 24821 24644
+ 5 2338
* 24378 24823
+ 17 3331
* 22668 24825
= 24826 1
+ 14378 24158
+ 24823 24828
+ 3228 24257
+ 24825 24830
= 24831 1
+ 2338 24828
+ 5 24833
+ 3331 24830
+ 17 24835
= 24836 25
= 24835 1
+ 14378 24672
+ 3331 24257
+ 3228 24840
= 24841 23867
refl 24839
law 24843
subst 24842 24672 24646 24676 24844
+ 3331 23867
+ 3228 23839
= 24846 24847
+ 1665 8
+ 5 2558
= 24849 24850
all 24851
spec 34 2338 2772
spec 24852 14378 24853
spec 24848 24158 24854
subst 24838 24839 24647 24845 24855
refl 24834
law 24857
subst 24837 24833 24647 24856 24858
+ 24825 1
+ 17 23839
= 24860 24861
spec 21854 2338 21855
spec 24862 24828 24863
subst 24832 24834 24648 24859 24864
* 51 24823
* 17 24823
+ 24866 24867
* 51 24825
* 112 24825
+ 24869 24870
= 24871 1
+ 24823 24867
+ 24825 24870
= 24874 24860
= 24870 1
+ 69 24293
* 112 3331
+ 434 24878
= 24879 1
+ 14378 24293
+ 3228 24878
= 24882 23867
= 24878 1
* 14378 112
spec 16978 112 16979
* 434 127
= 24887 3232
refl 24303
law 24889
subst 24888 69 14378 16971 24890
= 1 24887
spec 24201 112 24202
subst 24892 24303 24293 24893 24890
subst 24884 24303 24885 24891 24894
subst 24884 24885 24158 24886 24895
refl 24881
law 24897
subst 24883 24293 24158 24896 24898
+ 1 24878
= 24879 24900
refl 24877
law 24902
subst 24901 69 14378 16971 24903
subst 24880 24881 24828 24899 24904
* 112 25
+ 434 343
= 24906 24907
spec 22727 5 22728
spec 24908 2338 24909
subst 24876 24877 24828 24905 24910
refl 24873
law 24912
subst 24875 24867 24828 24911 24913
+ 1 24870
= 24871 24915
= 24869 1
+ 257 23963
* 51 3331
+ 6067 24919
= 24920 1
+ 5 23963
+ 17 24919
= 24923 25
spec 56 2338 2772
refl 24922
law 24926
subst 24924 23963 2338 24925 24927
+ 1 24919
= 24920 24929
refl 24918
law 24931
subst 24930 257 5 14532 24932
subst 24921 24922 24823 24928 24933
spec 23298 2338 23299
subst 24917 24918 24823 24934 24935
refl 24868
law 24937
subst 24916 24866 24823 24936 24938
subst 24872 24873 24829 24914 24939
spec 24788 24823 24789
subst 24827 24868 24829 24940 24941
subst 24827 24829 24648 24865 24942
* 24378 17796
* 22668 24487
= 24945 23372
= 24487 1
* 22668 5
* 22081 17
= 24949 1
+ 257 148
+ 6067 146
= 24952 1
+ 5 148
+ 17 146
= 24955 25
refl 24954
law 24957
subst 24956 148 2338 23233 24958
+ 1 146
= 24952 24960
refl 24951
law 24962
subst 24961 257 5 14532 24963
subst 24953 24954 24823 24959 24964
spec 23393 5 23394
subst 24950 24951 24823 24965 24966
= 24487 14473
refl 17796
law 24969
subst 24968 384 22668 22874 24970
subst 24947 24948 24823 24967 24971
refl 24944
law 24973
subst 24946 17796 24823 24972 24974
* 1 24487
= 24637 24976
refl 24631
law 24978
subst 24977 168 24378 24809 24979
subst 24639 24944 24824 24975 24980
subst 24639 24824 24648 24943 24981
subst 24639 24648 24640 24822 24982
subst 24639 24640 15974 24645 24983
subst 24638 24631 15974 24984 24979
* 20213 1
= 24986 24513
= 1 24634
= 24634 1
* 598 384
* 24990 15974
* 605 647
* 24992 20213
* 1 20213
= 24993 24994
spec 12733 384 12734
refl 24991
law 24997
subst 24995 24990 15974 24996 24998
= 1 24993
* 24992 1
* 605 657
= 25001 25002
spec 14642 384 14643
spec 25003 15974 25004
subst 25000 24991 24632 25005 24998
subst 24989 24991 24461 24999 25006
refl 24632
law 25008
subst 24988 24632 24461 25007 25009
refl 24462
law 25011
subst 24987 24461 24632 25010 25012
subst 24636 15974 24631 24985 25013
* 24487 1
* 19267 25015
* 24637 2984
= 25016 25017
* 19313 59
* 654 2752
= 25019 25020
all 25021
* 8101 59
* 1305 70
= 25023 25024
all 25025
all 25026
spec 440 168 2772
spec 25027 598 25028
spec 25022 17796 25029
spec 25018 24496 25030
subst 24630 24633 24462 25014 25031
refl 24517
law 25033
subst 24629 24517 24462 25032 25034
refl 24511
law 25036
subst 24628 24462 24517 25035 25037
subst 24516 24519 24502 24626 25038
+ 24508 1
= 24509 25040
refl 24507
law 25042
subst 25041 24460 24463 2772 25043
subst 24510 24511 24502 25039 25044
+ 24489 1
* 20214 25046
+ 24508 24604
= 25047 25048
* 24477 8
+ 24478 24610
= 25050 25051
all 25052
spec 74 15975 2772
spec 25053 24497 25054
spec 25049 1 25055
subst 24505 24507 24502 25045 25056
mp 24503 24504 25057
intro 25058
mp 24495 24499 25059
intro 25060
mp 24486 2772 25061
intro 25062
gen 25063
mp 24466 24475 25064
intro 25065
dne 25066
mp 24459 2772 25067
intro 25068
gen 25069
mp 24361 24450 25070
intro 25071
dne 25072
mp 24358 2772 25073
intro 25074
gen 25075
mp 464 2772 25076
intro 25077
dne 25078
intro 25079
intro 25080
intro 25081
intro 25082
gen 25083
gen 25084
gen 25085
gen 25086
mp 487 24348 25087
intro 25088
* 7416 69
= 25090 1
* 112 83
* 112 69
* 127 25093
= 25094 1
* 112 14429
* 146 148
= 1 25097
spec 24707 70 24708
refl 436
law 25100
subst 25098 436 25096 25099 25101
= 25094 14193
= 25093 1
* 17 148
= 1 25105
= 25105 1
= 25105 70
refl 14429
law 25109
subst 25108 70 14473 23916 25110
subst 25107 24291 24154 24312 25111
subst 25106 14429 24154 25112 25110
* 17 64
= 24677 1
* 1 69
= 24686 59
refl 25116
law 25118
subst 25117 69 14378 16971 25119
* 14473 5
spec 23910 5 23911
* 70 5
= 24698 14473
refl 25123
law 25125
subst 25124 70 14473 23916 25126
= 1 24698
spec 4787 5 23921
subst 25128 25123 25114 25129 25126
subst 25115 25123 25121 25127 25130
subst 25115 25121 25116 25122 25131
subst 25115 25116 24154 25120 25132
= 25093 343
refl 83
law 25135
subst 25134 59 64 14476 25136
subst 25104 25114 24154 25133 25137
subst 25104 24154 14429 25113 25138
refl 25092
law 25140
subst 25103 83 14429 25139 25141
subst 25095 25096 436 25102 25142
spec 23209 59 23210
subst 25091 25092 436 25143 25144
gen 25145
gen 25146
gen 25147
gen 25148
mp 441 25089 25149
intro 25150
spec 423 1 2772
mp 254 25152 2772
* 17 23805
s 25154
= 1332 25155
imp 25156 89
all 25157
imp 25158 89
s 59
* 6 25160
= 25161 427
spec 25157 25160 2772
s 64
* 193 25164
* 1 1
* 1 25166
s 25167
= 25165 25168
subst 10688 5 193 2772 10949
* 6 5
s 25171
* 16211 25172
= 25173 1
+ 25166 25167
+ 25166 25175
+ 25166 25176
+ 1 25177
+ 1 25178
+ 1 25179
+ 51 25180
+ 51 25181
* 193 193
* 193 25183
s 25184
* 6 6
* 6 25186
s 25187
= 1 25188
= 25188 1
+ 25181 51
+ 425 426
+ 425 25192
+ 425 25193
+ 5 25194
+ 5 25195
+ 5 25196
+ 51 25197
+ 25198 51
= 25199 1
+ 25180 51
+ 51 25201
+ 25197 51
+ 51 25203
= 25204 250
= 25203 1
+ 51 25179
+ 1 25207
spec 23328 25179 23330
+ 25179 51
+ 1 25210
+ 25196 51
+ 5 25212
= 25213 8
= 25212 1
+ 51 25178
+ 1 25216
spec 23328 25178 23330
+ 25178 51
+ 1 25219
+ 25195 51
+ 5 25221
= 25222 8
= 25221 1
+ 51 25177
+ 1 25225
spec 23328 25177 23330
+ 25177 51
+ 1 25228
+ 25194 51
+ 5 25230
= 25231 8
= 25230 1
+ 51 25176
+ 25166 25234
+ 425 250
+ 425 1
+ 51 25237
= 25236 25238
+ 23805 8
+ 23805 1
+ 5 25241
= 25240 25242
all 25243
spec 34 25166 2772
spec 25244 51 25245
spec 25239 25176 25246
+ 25176 51
+ 25166 25248
+ 25193 51
+ 425 25250
= 25251 25237
= 25250 1
+ 51 25175
+ 25166 25254
spec 25239 25175 25246
+ 25175 51
+ 25166 25257
+ 25192 51
+ 425 25259
= 25260 25237
= 25259 1
+ 51 25167
+ 25166 25263
spec 25239 25167 25246
+ 25167 51
+ 25166 25266
+ 426 51
+ 425 25268
= 25269 25237
+ 426 1
+ 1 426
= 25271 25272
spec 15 25167 2772
spec 25273 51 25274
refl 25267
law 25276
subst 25270 25266 25263 25275 25277
+ 25192 1
+ 425 25271
= 25279 25280
+ 23805 5
+ 25282 1
= 25283 25240
all 25284
spec 23 25166 2772
spec 25285 25167 25286
spec 25281 51 25287
subst 25262 25267 25264 25278 25288
subst 25262 25264 25254 25265 25289
refl 25258
law 25291
subst 25261 25257 25254 25290 25292
+ 25193 1
+ 425 25279
= 25294 25295
spec 25285 25175 25286
spec 25296 51 25297
subst 25253 25258 25255 25293 25298
subst 25253 25255 25234 25256 25299
refl 25249
law 25301
subst 25252 25248 25234 25300 25302
+ 25194 1
+ 425 25294
= 25304 25305
spec 25285 25176 25286
spec 25306 51 25307
subst 25233 25249 25235 25303 25308
subst 25233 25235 25225 25247 25309
refl 25229
law 25311
subst 25232 25228 25225 25310 25312
+ 25195 1
+ 5 25304
= 25314 25315
spec 22 25177 21895
spec 25316 51 25317
subst 25224 25229 25226 25313 25318
subst 25224 25226 25216 25227 25319
refl 25220
law 25321
subst 25223 25219 25216 25320 25322
+ 25196 1
+ 5 25314
= 25324 25325
spec 22 25178 21895
spec 25326 51 25327
subst 25215 25220 25217 25323 25328
subst 25215 25217 25207 25218 25329
refl 25211
law 25331
subst 25214 25210 25207 25330 25332
+ 25197 1
+ 5 25324
= 25334 25335
spec 22 25179 21895
spec 25336 51 25337
subst 25206 25211 25208 25333 25338
subst 25206 25208 25181 25209 25339
refl 25202
law 25341
subst 25205 25201 25181 25340 25342
+ 25198 1
+ 51 25334
= 25344 25345
spec 12381 25180 12382
spec 25346 51 25347
subst 25200 25202 25182 25343 25348
s 25181
= 1 25199
+ 25181 0
s 25352
+ 25198 0
s 25354
= 25355 193
add0 25181
law 25357
refl 25353
law 25359
subst 25356 25352 25181 25358 25360
addS 25181 0
law 25362
subst 25200 25353 25350 25361 25363
refl 25191
law 25365
subst 25351 25191 25350 25364 25366
= 25188 193
= 25187 1
+ 1 25166
+ 1 25370
+ 51 25371
* 250 25372
+ 5 425
+ 5 25374
+ 51 25375
* 12377 25376
= 25377 1
+ 1 25176
+ 25372 25379
+ 5 25193
+ 25376 25381
= 25382 1
+ 25371 25379
+ 51 25384
+ 25375 25381
+ 51 25386
= 25387 250
= 25386 1
+ 25370 25379
+ 1 25390
+ 25374 25381
+ 5 25392
= 25393 8
= 25392 1
+ 25166 25379
+ 1 25396
+ 425 25381
+ 5 25398
= 25399 8
+ 425 8
+ 5 25237
= 25401 25402
spec 25244 1 25245
spec 25403 25176 25404
refl 25397
law 25406
subst 25400 25396 25178 25405 25407
+ 25374 1
= 25409 25402
spec 22 25166 21895
spec 25410 25379 25411
subst 25395 25397 25179 25408 25412
refl 25391
law 25414
subst 25394 25390 25179 25413 25415
+ 25375 1
+ 5 25409
= 25417 25418
spec 22 25370 21895
spec 25419 25379 25420
subst 25389 25391 25180 25416 25421
refl 25385
law 25423
subst 25388 25384 25180 25422 25424
+ 25376 1
+ 51 25417
= 25426 25427
spec 12381 25371 12382
spec 25428 25379 25429
subst 25383 25385 25181 25425 25430
* 51 25372
* 1 25372
+ 25432 25433
* 51 25376
* 5 25376
+ 25435 25436
= 25437 1
+ 25372 25433
+ 25376 25436
= 25440 25426
= 25436 1
* 1 25371
+ 52 25443
* 5 25375
+ 11393 25445
= 25446 1
+ 1 25443
+ 5 25445
= 25449 8
= 25445 1
* 1 25370
+ 25166 25452
* 5 25374
+ 425 25454
= 25455 25237
* 5 8
+ 425 59
= 25457 25458
spec 73 1 21994
spec 25459 25166 25460
refl 25453
law 25462
subst 25456 25452 25175 25461 25463
spec 25459 25370 25460
subst 25451 25453 25176 25464 25465
refl 25448
law 25467
subst 25450 25443 25176 25466 25468
+ 1 25445
= 25446 25470
refl 25444
law 25472
subst 25471 52 1 11396 25473
subst 25447 25448 25379 25469 25474
spec 22008 25371 22009
subst 25442 25444 25379 25475 25476
refl 25439
law 25478
subst 25441 25433 25379 25477 25479
+ 1 25436
= 25437 25481
= 25435 1
* 51 25371
+ 16566 25484
* 51 25375
+ 16566 25486
= 25487 1
+ 51 25484
+ 51 25486
= 25490 250
= 25486 1
* 51 25370
+ 55 25493
* 51 25374
+ 257 25495
= 25496 1
+ 1 25493
+ 5 25495
= 25499 8
= 25495 1
* 51 25166
+ 55 25502
* 51 425
+ 257 25504
= 25505 1
+ 1 25502
+ 5 25504
= 25508 8
spec 56 25166 2772
refl 25507
law 25511
subst 25509 25502 25166 25510 25512
+ 1 25504
= 25505 25514
refl 25503
law 25516
subst 25515 55 1 5778 25517
subst 25506 25507 25370 25513 25518
spec 14359 1 14360
spec 14358 25166 25520
subst 25501 25503 25370 25519 25521
refl 25498
law 25523
subst 25500 25493 25370 25522 25524
+ 1 25495
= 25496 25526
refl 25494
law 25528
subst 25527 55 1 5778 25529
subst 25497 25498 25371 25525 25530
spec 14358 25370 25520
subst 25492 25494 25371 25531 25532
refl 25489
law 25534
subst 25491 25484 25371 25533 25535
+ 1 25486
= 25487 25537
refl 25485
law 25539
subst 25538 16566 51 16646 25540
subst 25488 25489 25372 25536 25541
spec 23981 25371 23982
subst 25483 25485 25372 25542 25543
refl 25434
law 25545
subst 25482 25432 25372 25544 25546
subst 25438 25439 25380 25480 25547
spec 12775 1 12776
spec 12774 25372 25549
subst 25378 25434 25380 25548 25550
subst 25378 25380 25181 25431 25551
* 250 25183
* 12377 25186
= 25554 12772
= 25186 1
* 250 250
* 12377 12377
= 25558 1
+ 250 25370
spec 12380 25370 24418
* 1 250
+ 23979 25562
* 51 12377
* 5 12377
+ 25564 25565
= 25566 1
+ 250 25562
+ 12377 25565
= 25569 12378
= 25565 1
+ 52 25166
+ 11393 425
+ 1 425
= 25573 25574
refl 25572
law 25576
subst 25575 52 1 11396 25577
spec 22008 1 22009
subst 25571 25572 25370 25578 25579
refl 25568
law 25581
subst 25570 25562 25370 25580 25582
+ 1 25565
= 25566 25584
= 25564 1
+ 16566 257
= 25587 1
+ 51 55
+ 51 257
= 25590 250
refl 25589
law 25592
subst 25591 55 1 5778 25593
+ 1 257
= 25587 25595
refl 23980
law 25597
subst 25596 16566 51 16646 25598
subst 25588 25589 250 25594 25599
spec 23981 1 23982
subst 25586 23980 250 25600 25601
refl 25563
law 25603
subst 25585 23979 250 25602 25604
subst 25567 25568 25560 25583 25605
spec 12774 250 25549
subst 25559 25563 25560 25606 25607
subst 25559 25560 25372 25561 25608
* 250 193
* 12377 6
= 25611 12772
refl 25610
law 25613
subst 25612 193 250 24439 25614
* 1 6
= 25186 25616
refl 25183
law 25618
subst 25617 193 250 24439 25619
subst 25556 25610 25557 25615 25620
subst 25556 25557 25372 25609 25621
refl 25553
law 25623
subst 25555 25183 25372 25622 25624
* 1 25186
= 25187 25626
refl 25184
law 25628
subst 25627 193 250 24439 25629
subst 25369 25553 25373 25625 25630
subst 25369 25373 25181 25552 25631
refl 25185
law 25633
subst 25368 25184 25181 25632 25634
subst 25190 25350 25191 25367 25635
subst 25190 25191 25182 25349 25636
subst 25189 25185 25182 25637 25634
+ 51 250
+ 51 25370
* 25639 25640
+ 51 12377
+ 51 25374
* 25642 25643
= 25644 1
+ 1 25379
+ 51 25646
+ 25640 25647
+ 5 25381
+ 51 25649
+ 25643 25650
= 25651 1
+ 25370 25647
+ 51 25653
+ 25374 25650
+ 51 25655
= 25656 250
= 25655 1
+ 25166 25647
+ 1 25659
+ 425 25650
+ 5 25661
= 25662 8
= 25661 1
+ 25166 25646
+ 51 25665
+ 425 25649
+ 51 25667
= 25668 250
= 25667 1
spec 25403 25379 25404
subst 25670 25397 25179 25408 25671
refl 25666
law 25673
subst 25669 25665 25179 25672 25674
spec 25239 25646 25246
subst 25664 25666 25207 25675 25676
refl 25660
law 25678
subst 25663 25659 25207 25677 25679
spec 25410 25647 25411
subst 25658 25660 25208 25680 25681
subst 25658 25208 25181 25209 25682
refl 25654
law 25684
subst 25657 25653 25181 25683 25685
+ 25643 1
+ 51 25409
= 25687 25688
spec 12381 25370 12382
spec 25689 25647 25690
subst 25652 25654 25182 25686 25691
* 51 25640
* 250 25640
+ 25693 25694
* 51 25643
* 12377 25643
+ 25696 25697
= 25698 1
+ 25640 25694
+ 25643 25697
= 25701 25687
= 25697 1
+ 1 25175
+ 25640 25704
+ 5 25192
+ 25643 25706
= 25707 1
+ 25370 25704
+ 51 25709
+ 25374 25706
+ 51 25711
= 25712 250
= 25711 1
+ 25166 25704
+ 1 25715
+ 425 25706
+ 5 25717
= 25718 8
spec 25403 25175 25404
refl 25716
law 25721
subst 25719 25715 25379 25720 25722
spec 25410 25704 25411
subst 25714 25716 25646 25723 25724
refl 25710
law 25726
subst 25713 25709 25646 25725 25727
spec 25689 25704 25690
subst 25708 25710 25647 25728 25729
* 1 25640
+ 25693 25731
* 5 25643
+ 25696 25733
= 25734 1
+ 25640 25731
+ 25643 25733
= 25737 25687
= 25733 1
+ 52 25452
+ 11393 25454
= 25741 1
+ 1 25452
+ 5 25454
= 25744 8
refl 25743
law 25746
subst 25745 25452 25175 25461 25747
+ 1 25454
= 25741 25749
refl 25740
law 25751
subst 25750 52 1 11396 25752
subst 25742 25743 25704 25748 25753
spec 22008 25370 22009
subst 25739 25740 25704 25754 25755
refl 25736
law 25757
subst 25738 25731 25704 25756 25758
+ 1 25733
= 25734 25760
= 25696 1
+ 16566 25493
+ 16566 25495
= 25764 1
+ 51 25493
+ 51 25495
= 25767 250
refl 25766
law 25769
subst 25768 25493 25370 25522 25770
= 25764 25526
refl 25763
law 25773
subst 25772 16566 51 16646 25774
subst 25765 25766 25640 25771 25775
spec 23981 25370 23982
subst 25762 25763 25640 25776 25777
refl 25732
law 25779
subst 25761 25693 25640 25778 25780
subst 25735 25736 25705 25759 25781
spec 12774 25640 25549
subst 25703 25732 25705 25782 25783
subst 25703 25705 25647 25730 25784
refl 25700
law 25786
subst 25702 25694 25647 25785 25787
+ 1 25697
= 25698 25789
refl 25695
law 25791
subst 25790 25693 25640 25778 25792
subst 25699 25700 25648 25788 25793
* 25642 1
+ 55 12772
= 25795 25796
spec 12775 250 12776
spec 25797 25640 25798
subst 25645 25695 25648 25794 25799
subst 25645 25648 25182 25692 25800
* 193 1
s 25802
* 25639 25803
* 25642 25172
= 25805 25795
= 25172 1
+ 25370 51
+ 25374 51
= 25809 1
+ 51 25166
+ 1 25811
spec 23328 25166 23330
+ 25166 51
+ 1 25814
+ 425 51
+ 5 25816
= 25817 8
= 25237 25574
spec 15 25166 2772
spec 25819 51 25820
refl 25815
law 25822
subst 25818 25814 25811 25821 25823
spec 25410 51 25411
subst 25810 25815 25812 25824 25825
subst 25810 25812 25640 25813 25826
s 25370
= 1 25809
+ 25370 0
s 25830
+ 25374 0
s 25832
= 25833 193
add0 25370
law 25835
refl 25831
law 25837
subst 25834 25830 25370 25836 25838
addS 25370 0
law 25840
subst 25810 25831 25828 25839 25841
refl 25808
law 25843
subst 25829 25808 25828 25842 25844
= 25172 193
= 25171 1
* 250 1
* 12377 5
= 25849 1
+ 55 25166
+ 257 425
= 25852 25574
refl 25851
law 25854
subst 25853 55 1 5778 25855
spec 12774 1 25549
subst 25850 25851 25370 25856 25857
= 25171 64
refl 25802
law 25860
subst 25859 193 250 24439 25861
subst 25847 25848 25370 25858 25862
refl 25803
law 25864
subst 25846 25802 25370 25863 25865
subst 25807 25828 25808 25845 25866
subst 25807 25808 25640 25827 25867
refl 25804
law 25869
subst 25806 25803 25640 25868 25870
* 1 25172
= 25173 25872
s 193
= 16211 1
+ 250 51
+ 12377 51
= 25877 1
+ 51 16672
+ 51 24394
= 25880 250
refl 25879
law 25882
subst 25881 16672 250 24423 25883
spec 12380 51 24418
subst 25878 25879 25639 25884 25885
s 250
= 1 25877
+ 250 0
s 25889
+ 12377 0
s 25891
= 25892 193
add0 250
law 25894
refl 25890
law 25896
subst 25893 25889 250 25895 25897
addS 250 0
law 25899
subst 25878 25890 25887 25898 25900
refl 25876
law 25902
subst 25888 25876 25887 25901 25903
= 16211 193
refl 25874
law 25906
subst 25905 193 250 24439 25907
subst 25875 25887 25876 25904 25908
subst 25875 25876 25639 25886 25909
* 25874 25803
refl 25911
law 25912
subst 25873 25874 25639 25910 25913
subst 25174 25804 25641 25871 25914
subst 25174 25641 25182 25801 25915
subst 25174 25182 25185 25638 25916
subst 25169 193 5 25170 25917
mp 25162 25163 25918
intro 25919
mp 25159 2772 25920
intro 25921
gen 25922
mp 196 25153 25923
intro 25924
dne 25925
intro 25926
gen 25927
mp 433 25151 25928
intro 25929
spec 16877 1 16878
mp 254 25931 2772
mp 9176 25932 9218
intro 25933
mp 192 9229 25934
intro 25935
gen 25936
mp 424 25930 25937
intro 25938
imp 411 89
all 25940
= 20600 17
imp 25942 89
all 25943
imp 25944 89
imp 25945 89
imp 702 25946
imp 25947 89
imp 25948 89
all 25949
imp 25950 89
* 193 5
spec 401 25952 2772
spec 25951 17 25953
imp 710 89
all 25955
imp 25956 89
spec 25955 1 2772
imp 20607 710
* 467 1
+ 25960 5
= 25961 598
imp 25962 89
all 25963
imp 25964 89
imp 25965 89
imp 15690 25966
imp 25967 89
imp 25968 15699
all 25969
= 404 605
imp 25971 89
all 25972
imp 25973 89
imp 25974 89
imp 281 25975
imp 25976 89
= 605 283
imp 25978 89
all 25979
imp 25980 89
imp 25981 89
imp 281 25982
imp 25983 89
imp 25977 25984
all 25985
all 25986
spec 415 112 2772
spec 25987 17 25988
spec 25970 5 25989
spec 25959 1 25990
mp 411 25991 2772
mp 290 25958 25992
intro 25993
mp 25957 2772 25994
intro 25995
gen 25996
mp 25941 25954 25997
intro 25998
dne 25999
gen 26000
gen 26001
gen 26002
mp 422 25939 26003
intro 26004
mp 410 2772 20746
intro 26006
dne 26007
mp 281 2772 26008
mp 408 2772 2772
intro 26010
intro 26011
mp 410 2772 26012
intro 26013
dne 26014
spec 550 1 2772
= 1 20759
subst 26017 404 127 2772 20767
subst 17759 404 283 20768 26018
mp 284 26016 26019
intro 26020
mp 552 2772 26021
intro 26022
gen 26023
mp 407 26015 26024
intro 26025
dne 26026
mp 287 26009 26027
intro 26028
intro 26029
gen 26030
gen 26031
gen 26032
gen 26033
mp 416 26005 26034
intro 26035
= 390 168
imp 26037 89
all 26038
imp 26039 89
imp 26040 89
imp 388 26041
imp 26042 89
imp 26043 89
all 26044
imp 26045 89
imp 400 26046
all 26047
= 7 168
imp 26049 89
all 26050
imp 26051 89
+ 1332 5
= 26053 0
imp 26054 89
all 26055
imp 26056 89
imp 26057 89
imp 26052 26058
imp 26059 89
imp 26060 89
all 26061
imp 26062 89
ind 400
+ 58 0
= 26065 0
imp 26066 89
all 26067
imp 26068 89
imp 26069 89
imp 329 26070
imp 26071 89
spec 26061 0 2772
mp 329 2772 24363
* 193 0
+ 26075 0
= 26076 0
spec 26067 0 2772
* 6 0
+ 26079 0
= 26080 1
mul0 193
law 26082
add0 26075
law 26084
subst 26081 26075 0 26083 26085
mp 26077 26078 26086
intro 26087
mp 26069 26074 26088
intro 26089
mp 26072 26073 26090
intro 26091
mp 26063 26064 26092
+ 657 5
= 26094 384
imp 26095 89
all 26096
imp 26097 89
imp 26098 89
imp 10963 26099
imp 26100 89
imp 26101 89
all 26102
imp 26103 89
mp 394 2772 2772
intro 26105
intro 26106
mp 396 2772 26107
intro 26108
dne 26109
+ 11517 5
= 26111 647
imp 26112 89
all 26113
imp 26114 89
imp 26115 89
imp 23565 26116
imp 26117 89
imp 26118 89
all 26119
imp 26120 89
= 6 384
imp 26122 89
= 9983 647
imp 26124 89
all 26125
imp 26126 89
+ 657 168
= 26128 384
imp 26129 89
all 26130
imp 26131 89
imp 26132 89
imp 26127 26133
imp 26134 89
spec 26119 6 2772
imp 24393 89
imp 26137 10046
imp 8297 26138
spec 210 6 2772
spec 26139 384 26140
mp 19975 26141 2772
mp 26123 26142 2772
mp 26127 2772 26143
+ 389 6
= 26145 168
spec 26130 1 2772
+ 654 168
= 26148 1
s 390
s 20789
= 26151 193
refl 26150
law 26153
subst 26152 390 17 2772 26154
addS 389 5
law 26156
subst 26149 26150 168 26155 26157
mp 26146 26147 26158
intro 26159
mp 26132 26144 26160
intro 26161
mp 26135 26136 26162
intro 26163
mp 26121 2772 26164
intro 26165
+ 657 0
= 26167 384
imp 26168 89
all 26169
imp 26170 89
imp 26171 89
imp 18173 26172
imp 26173 89
spec 26119 0 2772
spec 329 112 2772
mp 18173 2772 26176
* 384 193
+ 26178 0
= 26179 168
spec 26169 193 2772
+ 21192 0
= 26182 1
+ 389 384
= 21037 1
+ 64 1
+ 64 168
= 26186 26187
= 1 647
= 1 168
refl 6
law 26191
subst 26190 6 384 2772 26192
refl 384
law 26194
subst 26189 384 6 26193 26195
+ 58 6
refl 26197
law 26198
subst 26188 6 384 26196 26199
subst 26185 26145 168 26158 26200
mulS 384 1
law 26202
add0 26178
law 26204
subst 26183 26178 26184 26203 26205
subst 26183 26184 168 26201 26206
mp 26180 26181 26207
intro 26208
mp 26171 26177 26209
intro 26210
mp 26174 26175 26211
intro 26212
mp 26121 2772 26213
intro 26214
mp 26123 26166 26215
intro 26216
dne 26217
mp 26121 2772 26218
intro 26219
gen 26220
mp 393 26110 26221
intro 26222
dne 26223
intro 26224
mp 396 2772 20928
intro 26226
dne 26227
mp 388 26225 26228
mp 26104 2772 26229
intro 26230
gen 26231
mp 399 2772 26232
intro 26233
dne 26234
intro 26235
gen 26236
mp 26048 26093 26237
gen 26238
mp 402 26036 26239
intro 26240
imp 10051 240
imp 254 26242
all 26243
imp 26244 373
imp 26245 89
imp 26246 89
imp 254 26247
imp 26248 89
imp 26249 89
all 26250
imp 26251 89
imp 381 26252
all 26253
imp 9149 240
imp 254 26255
all 26256
imp 26257 200
imp 26258 89
imp 26259 89
imp 254 26260
imp 26261 89
imp 26262 89
all 26263
imp 26264 89
ind 381
= 59 168
imp 26267 89
all 26268
imp 26269 89
imp 9149 26270
imp 254 26271
all 26272
imp 102 89
imp 26273 26274
imp 26275 89
imp 26276 89
imp 329 26277
imp 26278 89
spec 26263 193 2772
spec 181 0 2772
imp 108 254
imp 334 26282
all 26283
spec 125 51 2772
spec 26284 1 26285
spec 26283 0 26286
mp 254 26287 2772
mp 9149 26288 2772
mp 5782 26281 26289
intro 26290
dne 26291
intro 26292
intro 26293
gen 26294
mp 26273 2772 26295
mp 102 26296 20582
intro 26297
mp 26276 26074 26298
intro 26299
mp 26279 26280 26300
intro 26301
mp 26265 26266 26302
= 8 647
imp 26304 89
all 26305
imp 26306 89
imp 26307 240
imp 254 26308
all 26309
imp 721 89
imp 26310 26311
imp 26312 89
imp 26313 89
imp 254 26314
imp 26315 89
imp 26316 89
all 26317
imp 26318 89
* 5 168
= 250 26320
imp 26321 89
all 26322
imp 26323 89
* 17 384
= 59 26325
imp 26326 89
all 26327
imp 26328 89
imp 10051 26329
imp 254 26330
all 26331
= 113 26320
imp 26333 89
all 26334
imp 26335 89
imp 26336 89
imp 26332 26337
imp 26338 89
imp 26339 89
imp 26324 26340
imp 26341 89
spec 26317 25616 2772
= 250 168
imp 26344 89
all 26345
imp 26346 89
spec 341 1 2772
spec 340 6 26348
mp 254 26349 2772
spec 329 5 2772
mp 26347 26350 26351
mp 26324 2772 26352
imp 26190 89
= 70 112
imp 26355 89
all 26356
imp 26357 89
= 70 148
imp 26359 89
all 26360
imp 26361 89
imp 26358 26362
spec 354 1 2772
spec 353 5 26364
spec 26363 168 26365
imp 449 502
imp 254 26367
spec 26368 1 2772
mp 254 26369 2772
spec 356 17 23687
spec 209 168 21280
mp 10051 26372 2772
mp 26354 26373 2772
mp 388 26371 26374
mp 369 26370 26375
mp 240 26366 26376
mp 26329 2772 26377
intro 26378
= 64 26320
spec 26327 5 2772
= 14473 26325
subst 243 1 168 2772 7820
* 1 384
= 389 26384
spec 66 168 2772
spec 26385 5 26386
subst 26382 168 1 26383 26387
mp 26380 26381 26388
intro 26389
mp 26329 2772 26390
intro 26391
mp 26354 26379 26392
intro 26393
dne 26394
intro 26395
intro 26396
gen 26397
mp 26332 2772 26398
= 8 26320
imp 26400 89
all 26401
imp 26402 89
spec 19768 1 19769
spec 21435 25616 26404
mp 121 26405 2772
spec 364 1 2772
spec 363 6 26407
mp 26347 26408 26351
mp 26403 26406 26409
mp 26336 26399 26410
intro 26411
mp 26339 26353 26412
intro 26413
mp 26342 26343 26414
intro 26415
intro 26416
mp 121 2772 2772
intro 26418
intro 26419
mp 374 2772 26420
intro 26421
dne 26422
mp 121 26417 26423
intro 26424
mp 372 2772 2772
intro 26426
intro 26427
mp 374 2772 26428
intro 26429
dne 26430
mp 372 26425 26431
intro 26432
mp 375 2772 2772
intro 26434
intro 26435
mp 377 2772 26436
intro 26437
dne 26438
mp 375 26433 26439
intro 26440
mp 377 2772 19936
intro 26442
dne 26443
mp 254 26441 26444
intro 26445
mp 378 26446 2772
mp 26319 2772 26447
intro 26448
gen 26449
mp 380 2772 26450
intro 26451
dne 26452
intro 26453
gen 26454
mp 26254 26303 26455
gen 26456
mp 383 26241 26457
intro 26458
+ 21948 1
= 26460 69
imp 26461 89
all 26462
imp 26463 89
= 25 21948
imp 26465 89
all 26466
imp 26467 89
= 113 22713
imp 26469 89
all 26470
imp 26471 89
+ 22713 1
= 26473 5
imp 26474 89
all 26475
imp 26476 89
imp 26477 121
imp 26472 26478
spec 21436 11393 21437
spec 26479 59 26480
= 5 11393
spec 21287 11393 21288
= 1 21948
refl 11393
law 26485
subst 26484 11393 5 21966 26486
mp 26482 26483 26487
mp 26468 26481 26488
= 26473 148
imp 26490 89
all 26491
imp 26492 89
imp 254 26493
imp 10697 26494
= 147 22724
imp 26496 89
all 26497
imp 26498 89
imp 108 26499
imp 10753 26500
all 26501
= 2671 112
imp 26503 89
all 26504
imp 26505 89
+ 12723 1
= 26507 148
imp 26508 89
all 26509
imp 26510 89
imp 108 26511
imp 26506 26512
all 26513
all 26514
spec 157 5 2772
spec 26515 5 26516
spec 26502 51 26517
spec 26495 1 26518
mp 11114 26519 19969
mp 254 26520 2772
mp 26464 26489 26521
intro 26522
gen 26523
gen 26524
mp 365 26459 26525
intro 26526
+ 24396 1
= 26528 24394
imp 26529 89
all 26530
imp 26531 89
= 12844 18
imp 26533 89
all 26534
imp 26535 89
imp 26536 21433
all 26537
spec 166 5 2772
spec 26538 1 26539
spec 164 51 26540
= 169 24394
imp 26542 89
all 26543
imp 26544 89
= 26528 168
imp 26546 89
all 26547
imp 26548 89
+ 22857 1
= 26550 384
imp 26551 89
all 26552
imp 26553 89
= 26550 5
imp 26555 89
all 26556
imp 26557 89
imp 8297 26558
imp 26554 26559
+ 22103 1
= 26561 17
imp 26562 89
all 26563
imp 26564 89
= 26561 5
imp 26566 89
all 26567
imp 26568 89
imp 108 26569
imp 26565 26570
all 26571
spec 125 24394 2772
spec 26572 6 26573
spec 26560 16672 26574
= 24394 6
imp 24398 26558
spec 110 24394 2772
spec 26577 6 26578
subst 26190 6 12377 24411 26192
subst 24398 12377 6 26580 24395
mp 26576 26579 26581
mp 26549 26575 26582
= 7 24394
imp 26584 89
all 26585
imp 26586 89
= 751 168
imp 26588 89
all 26589
imp 26590 89
imp 186 8297
imp 26591 26592
spec 8310 193 8311
spec 26593 16672 26594
mp 173 26595 2772
= 193 16672
imp 24421 186
spec 110 193 2772
spec 26598 16672 26599
subst 24424 16672 250 24423 24437
subst 24421 250 16672 26601 24439
mp 26597 26600 26602
mp 26587 26596 26603
mp 26545 26583 26604
mp 26532 26541 26605
intro 26606
gen 26607
gen 26608
mp 358 26527 26609
intro 26610
= 14193 434
imp 26612 89
all 26613
imp 26614 89
* 112 64
= 26616 69
spec 26613 64 2772
* 127 14378
= 26619 1
* 343 5
* 22724 17
= 26622 14473
refl 26621
law 26624
subst 26623 343 17 2772 26625
= 1 26622
spec 14180 1 14181
spec 22759 5 26628
subst 26627 26621 26616 26629 26625
subst 26620 26621 69 26626 26630
mp 26617 26618 26631
intro 26632
mp 26615 2772 26633
intro 26634
gen 26635
mp 346 2772 26636
intro 26637
dne 26638
intro 26639
gen 26640
gen 26641
gen 26642
mp 355 26611 26643
intro 26644
+ 16566 1
= 26646 69
imp 26647 89
all 26648
imp 26649 89
= 250 16566
imp 26651 89
all 26652
imp 26653 89
= 26646 5
imp 26655 89
all 26656
imp 26657 89
imp 26658 254
imp 26654 26659
spec 26284 16566 26285
spec 26660 59 26661
= 51 16566
= 51 1
imp 26664 254
spec 110 51 2772
spec 26665 16566 26666
= 1 16566
refl 16566
law 26669
subst 26668 16566 51 16646 26670
mp 26663 26667 26671
mp 26654 26662 26672
= 26646 148
imp 26674 89
all 26675
imp 26676 89
imp 254 26677
imp 579 26678
= 21492 22724
imp 26680 89
all 26681
imp 26682 89
imp 108 26683
imp 445 26684
all 26685
spec 21507 5 21508
spec 26686 51 26687
spec 26679 1 26688
mp 334 26689 2772
mp 254 26690 2772
mp 26650 26673 26691
intro 26692
intro 26693
gen 26694
gen 26695
mp 342 26645 26696
intro 26697
imp 97 329
spec 175 0 2772
spec 26699 1 26700
mp 97 26701 9182
gen 26702
mp 330 26698 26703
intro 26704
= 51 302
imp 26706 89
all 26707
imp 26708 89
imp 26709 89
imp 300 26710
imp 26711 89
imp 16537 26712
imp 275 26713
all 26714
all 26715
imp 26716 16556
imp 26717 89
imp 26718 89
imp 16530 26719
imp 26720 89
imp 26721 89
all 26722
imp 26723 89
spec 323 51 2772
= 293 16599
imp 26726 89
all 26727
imp 26728 89
+ 16604 291
= 51 26730
imp 26731 89
all 26732
imp 26733 89
imp 26734 89
imp 26729 26735
imp 26736 89
imp 16595 26737
imp 275 26738
all 26739
all 26740
imp 26741 16617
imp 26742 89
imp 26743 89
imp 16580 26744
imp 26745 89
spec 26722 51 2772
mp 26741 2772 16713
mp 16580 26748 16690
intro 26749
mp 26743 16691 26750
intro 26751
mp 26746 26747 26752
intro 26753
mp 26724 26725 26754
intro 26755
mp 325 26705 26756
intro 26757
= 250 231
imp 26759 89
all 26760
imp 26761 89
imp 236 254
imp 26762 26763
spec 26284 231 26285
spec 26764 1 26765
spec 102 51 2772
mp 26762 26766 26767
mp 236 2772 2772
intro 26769
intro 26770
mp 248 2772 26771
intro 26772
dne 26773
mp 236 26768 26774
intro 26775
gen 26776
mp 256 26758 26777
intro 26778
imp 117 89
= 221 220
* 112 193
= 220 26782
imp 26783 10091
imp 1434 26784
= 26782 221
= 112 5
imp 26786 26787
imp 21433 26788
all 26789
spec 226 5 2772
spec 26790 17 26791
spec 26785 1 26792
imp 26311 449
spec 206 17 2772
spec 26794 5 26795
mp 26780 26796 2772
mp 461 26793 26797
* 112 6
= 1 26799
refl 220
law 26801
subst 26800 220 221 2772 26802
mp 26781 26798 26803
subst 10688 5 17 26804 10949
mp 37 2772 26805
intro 26806
= 26782 220
imp 26808 7962
imp 132 26809
* 127 193
= 26811 221
= 127 5
imp 26812 26813
imp 19765 26814
all 26815
spec 226 17 2772
spec 26816 5 26817
spec 26810 1 26818
mp 117 26819 2772
mp 222 26820 2772
mp 37 2772 26821
intro 26822
mp 26780 26807 26823
intro 26824
dne 26825
intro 26826
gen 26827
gen 26828
gen 26829
mp 230 26779 26830
intro 26831
= 25616 0
= 127 128
= 1 11220
refl 11152
law 26836
subst 26835 11152 112 22864 26837
subst 26834 0 1 9218 26838
subst 7963 113 17 2772 26839
intro 26840
= 26186 0
= 14463 0
imp 26843 191
spec 218 64 2772
spec 26844 1 26845
+ 14378 5
= 26847 1
= 1 26320
mulS 1 5
law 26850
refl 25616
law 26852
subst 26849 25616 26186 26851 26853
subst 26848 25616 0 2772 26854
mp 26842 26846 26855
mp 191 26841 26856
intro 26857
+ 26799 25616
+ 26799 0
= 26859 26860
+ 1 26320
= 26862 7334
= 26320 0
imp 26863 26864
+ 1 26325
= 26866 13
= 26325 5
imp 26867 26868
all 26869
spec 46 25616 2772
spec 26870 0 26871
spec 26865 26799 26872
* 127 168
+ 26874 26320
= 26875 1
* 113 6
* 12843 168
= 26878 1
* 17 6
* 112 168
= 26881 1
+ 26874 0
= 1 26883
add0 26799
law 26885
refl 26860
law 26887
subst 26884 26860 26799 26886 26888
= 1 26874
refl 26799
law 26891
subst 26890 26799 26880 2772 26892
subst 26882 26799 26860 26889 26893
* 1 168
= 26878 26895
refl 26877
law 26897
subst 26896 113 17 2772 26898
subst 26879 26880 26860 26894 26899
+ 2338 112
+ 64 26901
+ 1 26902
= 1 26878
* 8718 12377
+ 5 127
* 26906 24378
= 26907 1
+ 1 64
+ 26909 26901
+ 24651 1
+ 5 14463
= 26911 26912
spec 22 64 21895
spec 26913 26901 26914
* 1 12377
* 112 12377
+ 26916 26917
* 5 24378
* 127 24378
+ 26919 26920
= 26921 1
+ 26909 26917
+ 24651 26920
= 26924 26911
= 26920 1
+ 112 2338
spec 9003 2338 9004
+ 22713 148
* 127 51
+ 26930 146
= 26931 1
+ 112 148
+ 127 146
= 26934 128
refl 26933
law 26936
subst 26935 148 2338 23233 26937
= 26931 24960
spec 53 112 2772
refl 26929
law 26941
subst 26939 22713 112 26940 26942
subst 26932 26933 26927 26938 26943
* 127 250
+ 26930 14193
= 26945 26946
spec 24729 51 24730
spec 26947 5 26948
subst 26926 26929 26927 26944 26949
subst 26926 26927 26901 26928 26950
refl 26923
law 26952
subst 26925 26917 26901 26951 26953
+ 1 26920
= 26921 26955
= 26919 1
+ 52 64
+ 11393 14378
+ 1 14378
= 26959 26960
refl 26958
law 26962
subst 26961 52 1 11396 26963
spec 22008 5 22009
subst 26957 26958 26909 26964 26965
refl 26918
law 26967
subst 26956 26916 26909 26966 26968
subst 26922 26923 26910 26954 26969
* 26906 1
+ 59 14193
= 26971 26972
spec 79 112 22019
spec 26973 12377 26974
subst 26908 26918 26910 26970 26975
subst 26908 26910 26903 26915 26976
* 8718 6
* 26906 168
= 26979 26971
refl 26978
law 26981
subst 26980 6 12377 24411 26982
spec 9003 1 9004
subst 26896 113 8718 26984 26898
subst 26879 26978 26905 26983 26985
subst 26879 26905 26903 26977 26986
subst 26904 26877 26903 26987 26898
+ 26901 26909
+ 3331 127
+ 26990 24651
= 26991 1
+ 64 112
+ 1 26993
+ 2338 26994
+ 14378 127
+ 5 26996
+ 3331 26997
= 26998 1
+ 2338 26993
+ 1 27000
+ 3331 26996
+ 5 27002
= 27003 8
+ 3331 14463
+ 14378 23839
= 27005 27006
spec 24852 64 24853
spec 27007 112 27008
refl 27001
law 27010
subst 27004 27000 26902 27009 27011
spec 24852 1 24853
spec 23841 26993 27013
subst 26999 27001 26903 27012 27014
+ 112 26909
+ 2338 27016
+ 127 24651
+ 3331 27018
= 27019 23839
= 27018 1
+ 112 64
+ 1 27022
+ 127 14378
+ 5 27024
= 27025 8
spec 9003 64 9004
refl 27023
law 27028
subst 27026 27022 26993 27027 27029
spec 22340 64 22341
subst 27021 27023 26994 27030 27031
refl 27017
law 27033
subst 27020 27016 26994 27032 27034
+ 26990 1
+ 3331 128
= 27036 27037
+ 1665 5
+ 27039 1
= 27040 24849
all 27041
spec 23 2338 2772
spec 27042 112 27043
spec 27038 26909 27044
subst 26992 27017 26995 27035 27045
subst 26992 26995 26903 27015 27046
+ 26901 25616
+ 26990 26320
= 27049 27036
= 26320 1
= 26320 59
subst 27052 6 12377 24411 26853
subst 27051 26916 26909 26966 27053
refl 27048
law 27055
subst 27050 25616 26909 27054 27056
= 26875 26862
= 26874 1
= 26874 14193
subst 27060 6 12377 24411 26892
subst 27059 26917 26901 26951 27061
refl 26859
law 27063
subst 27058 26799 26901 27062 27064
subst 26876 27048 26989 27057 27065
subst 26876 26989 26903 27047 27066
subst 26876 26903 26877 26988 27067
subst 26876 26877 26860 26900 27068
mp 26861 26873 27069
mp 26833 26858 27070
mp 7962 2772 27071
intro 27072
gen 27073
mp 116 2772 27074
intro 27075
dne 27076
intro 27077
intro 27078
gen 27079
gen 27080
gen 27081
mp 227 26832 27082
intro 27083
+ 5 193
= 27085 0
= 193 0
imp 27086 27087
imp 217 27088
all 27089
= 7334 0
imp 27091 1701
ind 217
mp 27092 27093 15537
= 9 0
nz 8
law 27096
s 18
= 27098 1
+ 17 6
= 1 27100
addS 5 1
law 27102
refl 27085
law 27104
subst 27101 27085 9 27103 27105
subst 27099 27085 0 2772 27106
mp 27095 27097 27107
intro 27108
dne 27109
intro 27110
intro 27111
gen 27112
mp 27090 27094 27113
gen 27114
mp 219 27084 27115
intro 27116
spec 16192 1 16193
mp 108 27118 2772
mp 187 27119 2772
mp 186 15543 27120
mp 204 27121 2772
mp 11109 15539 27122
intro 27123
dne 27124
intro 27125
intro 27126
gen 27127
gen 27128
mp 215 27117 27129
intro 27130
spec 1426 1 2772
= 10189 1
= 1 133
refl 135
law 27135
subst 27134 135 17 2772 27136
subst 2500 17 135 27137 7973
= 10189 128
+ 51 8718
+ 112 193
+ 127 6
= 1 27142
= 27142 1
+ 112 250
+ 127 12377
= 27146 1
+ 51 113
+ 51 12843
= 27149 250
refl 27148
law 27151
subst 27150 113 8718 26984 27152
+ 127 250
+ 51 128
= 27154 27155
spec 22331 51 22332
spec 27156 1 27157
subst 27147 27148 27140 27153 27158
= 27142 128
refl 27141
law 27161
subst 27160 193 250 24439 27162
subst 27144 27145 27140 27159 27163
subst 27143 27141 27140 27164 27162
+ 22668 1
+ 22081 5
= 27167 1
+ 22081 1
= 27169 27155
spec 12381 112 12382
spec 27170 1 27171
subst 27168 27148 27140 27153 27172
= 10189 13
refl 751
law 27175
subst 27174 384 22668 22874 27176
subst 27133 27166 27140 27173 27177
subst 27133 27140 27141 27165 27178
subst 27139 193 5 25170 27179
subst 27133 135 17 27138 27180
mp 1387 27132 27181
intro 27182
mp 1428 2772 27183
intro 27184
gen 27185
mp 196 9230 27186
intro 27187
dne 27188
mp 1390 2772 27189
intro 27190
= 112 113
= 1 11152
refl 11144
law 27194
subst 27193 11144 17 24799 27195
subst 27192 0 1 9218 27196
subst 10093 25 5 2772 27197
mp 37 2772 27198
intro 27199
dne 27200
mp 1390 2772 27201
intro 27202
mp 192 27191 27203
intro 27204
dne 27205
mp 1390 2772 27206
intro 27207
gen 27208
mp 107 2772 27209
intro 27210
dne 27211
intro 27212
intro 27213
gen 27214
gen 27215
mp 211 27131 27216
intro 27217
imp 1244 9992
all 27219
imp 206 27220
all 27221
imp 97 89
imp 27223 9149
all 27224
ind 206
mp 97 2772 9182
intro 27227
dne 27228
intro 27229
gen 27230
mp 27225 27226 27231
spec 175 1 2772
spec 174 17 27233
spec 26794 1 2772
= 648 6
imp 27236 89
all 27237
imp 27238 89
imp 721 27239
spec 175 17 2772
spec 27240 1 27241
mp 121 27242 2772
subst 8307 193 5 25170 27243
mp 1390 2772 27244
intro 27245
mp 373 27235 27246
mp 369 27234 27247
subst 26307 193 5 25170 27248
mp 9061 2772 27249
intro 27250
gen 27251
mp 196 9230 27252
intro 27253
dne 27254
mp 9992 2772 27255
intro 27256
spec 97 6 2772
subst 10051 0 1 9218 27258
mp 9992 2772 27259
intro 27260
mp 192 27257 27261
intro 27262
dne 27263
intro 27264
gen 27265
intro 27266
gen 27267
mp 27222 27232 27268
mp 207 27218 27269
intro 27270
imp 27087 89
= 6 193
imp 27273 89
all 27274
imp 27275 89
imp 27272 27276
imp 198 27277
all 27278
imp 1701 89
= 0 193
imp 27281 89
all 27282
imp 27283 89
imp 27280 27284
ind 198
mp 1701 2772 9185
intro 27287
dne 27288
intro 27289
mp 27285 27286 27290
= 193 193
spec 27274 1 2772
refl 193
law 27294
mp 27292 27293 27295
intro 27296
intro 27297
intro 27298
gen 27299
mp 27279 27291 27300
mp 199 27271 27301
intro 27302
spec 110 1 2772
spec 109 5 27304
subst 10688 5 1 2772 10949
mp 243 27305 27306
mp 204 15544 27307
mp 11109 15539 27308
intro 27309
intro 27310
gen 27311
gen 27312
mp 190 27303 27313
intro 27314
nz 1
law 27316
= 27085 11142
+ 1 6
= 27319 7334
= 6 0
imp 27320 27321
+ 1 168
= 27323 13
= 168 5
imp 27324 27325
all 27326
spec 46 193 2772
spec 27327 0 27328
spec 27322 5 27329
= 27100 1
= 1 11144
refl 11142
law 27333
subst 27332 11142 5 11388 27334
subst 24377 5 11142 27335 2772
+ 17 12377
= 27337 1
+ 17 250
= 27339 24387
spec 22176 51 22177
spec 27340 1 27341
subst 27338 12379 24374 24385 27342
= 27100 25
subst 27344 193 250 24439 27105
subst 27331 23327 24374 27343 27345
subst 27331 24374 7 24416 27346
subst 27331 7 11142 27336 27347
mp 27318 27330 27348
mp 27087 27317 27349
mp 89 2772 27350
intro 27351
gen 27352
mp 179 2772 27353
intro 27354
dne 27355
intro 27356
gen 27357
mp 182 27315 27358
intro 27359
spec 26589 1 2772
+ 384 5
= 27362 193
= 1 135
refl 25
law 27365
subst 27364 25 5 2772 27366
subst 10688 5 25 27367 10949
= 27362 1
+ 51 42
s 25
s 135
= 1 27372
= 27372 1
+ 42 51
+ 8684 51
= 27376 1
+ 1 24378
spec 23328 17 23330
+ 1 24396
+ 5 22857
= 27381 8
refl 27380
law 27383
subst 27382 24396 24378 24794 27384
+ 8684 1
= 27386 22174
spec 22 17 21895
spec 27387 51 27388
subst 27377 27380 27378 27385 27389
subst 27377 27378 27370 27379 27390
s 42
= 1 27376
+ 42 0
s 27394
+ 8684 0
s 27396
= 27397 193
add0 42
law 27399
refl 27395
law 27401
subst 27398 27394 42 27400 27402
addS 42 0
law 27404
subst 27377 27395 27392 27403 27405
refl 27375
law 27407
subst 27393 27375 27392 27406 27408
= 27372 193
refl 27371
law 27411
subst 27410 25 42 8721 27412
subst 27374 27392 27375 27409 27413
subst 27374 27375 27370 27391 27414
subst 27373 27371 27370 27415 27412
+ 22668 5
= 27417 1
+ 51 135
= 27419 250
refl 24387
law 27421
subst 27420 25 42 8721 27422
= 27166 27148
spec 12381 17 12382
spec 27424 1 27425
subst 27418 24387 27370 27423 27426
= 27362 13
refl 169
law 27429
subst 27428 168 24378 24809 27430
subst 27369 24386 27370 27427 27431
subst 27369 27370 27371 27416 27432
subst 27363 25 5 27368 27433
mp 170 27361 27434
intro 27435
mp 26591 2772 27436
intro 27437
gen 27438
mp 107 2772 27439
intro 27440
dne 27441
intro 27442
gen 27443
gen 27444
mp 176 27360 27445
intro 27446
spec 130 1 2772
+ 113 5
= 27449 18
= 12844 113
= 12843 112
imp 27451 27452
= 19475 8
= 19474 5
imp 27454 27455
all 27456
spec 40 113 2772
spec 27457 17 27458
spec 27453 5 27459
+ 12843 17
= 27461 1
+ 1 8684
+ 133 5
= 1 27464
= 27464 1
+ 8977 5
= 27467 1
+ 5 8718
spec 32 112 22192
+ 17 12843
= 27471 25
refl 22174
law 27473
subst 27472 113 8718 26984 27474
+ 8977 1
+ 17 128
= 27476 27477
spec 21854 112 21855
spec 27478 1 27479
subst 27468 22174 27469 27475 27480
subst 27468 27469 27463 27470 27481
= 27464 13
refl 159
law 27484
subst 27483 135 8684 9005 27485
subst 27466 27386 27463 27482 27486
subst 27465 159 27463 27487 27485
+ 8718 5
+ 26906 17
= 27490 1
+ 1 135
+ 5 133
= 27493 8
refl 27492
law 27495
subst 27494 135 8684 9005 27496
+ 26906 1
= 27498 22339
spec 22 112 21895
spec 27499 5 27500
subst 27491 27492 27463 27497 27501
= 27461 42
refl 27449
law 27504
subst 27503 113 8718 26984 27505
subst 27462 27489 27463 27502 27506
subst 27462 27463 159 27488 27507
subst 27462 159 18 2772 27508
mp 27450 27460 27509
mp 114 27448 27510
intro 27511
mp 132 2772 27512
intro 27513
gen 27514
mp 162 2772 27515
intro 27516
dne 27517
intro 27518
gen 27519
gen 27520
gen 27521
mp 167 27447 27522
intro 27523
= 2370 146
imp 27525 89
all 27526
imp 27527 89
= 7350 2364
imp 27529 89
all 27530
imp 27531 89
+ 2338 14193
+ 2364 27533
= 27534 146
spec 27530 27533 2772
+ 3331 64
+ 5949 27537
= 27538 2275
= 1 21752
refl 561
law 27541
subst 27540 561 127 2772 27542
subst 2354 127 561 27543 17848
* 21752 5
+ 3331 27545
+ 5949 27546
* 21752 1
= 27547 27548
= 1 12843
refl 113
law 27551
subst 27550 113 17 2772 27552
subst 2500 17 113 27553 7973
= 27547 1
+ 2338 1665
+ 3335 27556
+ 64 27557
* 561 113
* 21752 12843
= 1 27560
= 27560 1
+ 5 450
* 27563 8718
+ 17 598
* 27565 26906
= 27566 1
+ 64 2338
+ 3335 1665
+ 27568 27569
+ 14378 3331
+ 1557 4760
+ 27571 27572
= 27573 1
+ 2338 27569
+ 64 27575
+ 3331 27572
+ 14378 27577
= 27578 14463
+ 3331 21826
+ 1557 23839
= 27580 27581
spec 24852 3335 24853
spec 27582 1665 27583
refl 27576
law 27585
subst 27579 27575 27557 27584 27586
+ 27571 1
= 27588 27006
spec 15375 2338 15376
spec 27589 27569 27590
subst 27574 27576 27558 27587 27591
* 5 8718
* 450 8718
+ 27593 27594
* 17 26906
* 598 26906
+ 27596 27597
= 27598 1
+ 27568 27594
+ 27571 27597
= 27601 27588
= 27597 1
+ 2203 2364
+ 2477 5949
= 27605 1
+ 3335 2364
+ 1557 5949
= 27608 21826
refl 27607
law 27610
subst 27609 2364 1665 14187 27611
+ 1 5949
= 27605 27613
refl 27604
law 27615
subst 27614 2203 3335 14247 27616
subst 27606 27607 27569 27612 27617
* 598 8
+ 2477 2479
= 27619 27620
spec 14321 1 14322
spec 27621 112 27622
subst 27603 27604 27569 27618 27623
refl 27600
law 27625
subst 27602 27594 27569 27624 27626
+ 1 27597
= 27598 27628
= 27596 1
+ 59 2338
+ 69 3331
= 27632 24673
refl 27631
law 27634
subst 27633 59 64 14476 27635
spec 72 112 14901
subst 27630 27631 27568 27636 27637
refl 27595
law 27639
subst 27629 27593 27568 27638 27640
subst 27599 27600 27570 27627 27641
* 27565 1
+ 70 2479
= 27643 27644
spec 14510 450 14511
spec 27645 8718 27646
subst 27567 27595 27570 27642 27647
subst 27567 27570 27558 27592 27648
* 27563 113
* 27565 12843
= 27651 27643
refl 27650
law 27653
subst 27652 113 8718 26984 27654
* 1 12843
= 27560 27656
spec 8788 5 8789
refl 27559
law 27659
subst 27657 561 27563 27658 27660
subst 27562 27650 27564 27655 27661
subst 27562 27564 27558 27649 27662
subst 27561 27559 27558 27663 27660
+ 3335 2338
+ 64 27665
+ 1665 27666
+ 1557 3331
+ 14378 27668
+ 4760 27669
= 27670 1
+ 1665 27665
+ 64 27672
+ 4760 27668
+ 14378 27674
= 27675 14463
= 27674 1
+ 1665 2338
+ 3335 27678
+ 4760 3331
+ 1557 27680
= 27681 21826
+ 4760 1
+ 1 4760
= 27683 27684
spec 15 1665 2772
spec 27685 2338 27686
refl 27679
law 27688
subst 27682 27678 27556 27687 27689
+ 4760 21826
+ 1557 27683
= 27691 27692
+ 4762 8
+ 4762 1
+ 5 27695
= 27694 27696
all 27697
spec 34 1665 2772
spec 27698 3335 27699
spec 27693 2338 27700
subst 27677 27679 27557 27690 27701
refl 27673
law 27703
subst 27676 27672 27557 27702 27704
+ 4760 14463
+ 14378 27683
= 27706 27707
spec 27698 64 27699
spec 27708 27665 27709
subst 27671 27673 27558 27705 27710
* 561 1
+ 2338 27712
+ 1665 27713
+ 4760 27546
= 27715 27683
= 27546 1
+ 64 3335
+ 2338 27718
+ 14378 1557
+ 3331 27720
= 27721 1
+ 2338 3335
+ 64 27723
+ 3331 1557
+ 14378 27725
= 27726 14463
spec 24674 3335 24675
refl 27724
law 27729
subst 27727 27723 27665 27728 27730
spec 27007 3335 27008
subst 27722 27724 27666 27731 27732
= 27546 23839
= 27545 1
* 27563 1
* 27565 5
= 27737 1
+ 59 2203
+ 69 2477
= 27740 1
+ 64 2203
+ 14378 2477
= 27743 14463
refl 27742
law 27745
subst 27744 2203 3335 14247 27746
= 27740 14915
refl 27739
law 27749
subst 27748 59 64 14476 27750
subst 27741 27742 27718 27747 27751
spec 27645 1 27646
subst 27738 27739 27718 27752 27753
= 27545 64
refl 27712
law 27756
subst 27755 561 27563 27658 27757
subst 27735 27736 27718 27754 27758
refl 27713
law 27760
subst 27734 27712 27718 27759 27761
subst 27717 27719 27666 27733 27762
refl 27714
law 27764
subst 27716 27713 27666 27763 27765
+ 1 27546
= 27547 27767
+ 2364 27713
refl 27769
law 27770
subst 27768 2364 1665 14187 27771
subst 27555 27714 27667 27766 27772
subst 27555 27667 27558 27711 27773
subst 27555 27558 27559 27664 27774
subst 27549 113 17 27554 27775
subst 27539 561 127 27544 27776
mp 27535 27536 27777
intro 27778
mp 27532 2772 27779
intro 27780
gen 27781
mp 116 2772 27782
intro 27783
dne 27784
mp 27528 2772 27785
intro 27786
gen 27787
mp 131 2772 27788
intro 27789
dne 27790
intro 27791
intro 27792
gen 27793
gen 27794
gen 27795
gen 27796
mp 158 27524 27797
intro 27798
+ 905 1
= 27800 133
imp 27801 89
all 27802
imp 27803 89
+ 9670 1
= 27805 905
imp 27806 89
all 27807
imp 27808 89
+ 905 8
= 27810 133
spec 27807 8 2772
+ 9670 18
= 27813 8718
+ 21752 1
= 27813 27815
= 27813 1
+ 112 450
+ 5 27818
+ 1 27819
+ 561 113
+ 21752 12843
= 1 27822
= 27822 1
+ 27563 8718
+ 27565 26906
= 27826 1
+ 1 27818
+ 5 27828
spec 32 27818 22192
+ 450 8718
+ 5 27831
+ 598 26906
+ 17 27833
= 27834 25
= 27833 1
+ 1 905
+ 5 9670
= 27838 8
spec 8788 112 8789
refl 27837
law 27841
subst 27839 905 27818 27840 27842
spec 12346 1 12347
spec 8675 112 27844
subst 27836 27837 27828 27843 27845
refl 27832
law 27847
subst 27835 27831 27828 27846 27848
+ 27565 1
+ 17 1024
= 27850 27851
spec 21854 450 21855
spec 27852 8718 27853
subst 27827 27832 27829 27849 27854
subst 27827 27829 27820 27830 27855
+ 27563 113
+ 27565 12843
= 27858 27850
refl 27857
law 27860
subst 27859 113 8718 26984 27861
+ 1 12843
= 27822 27863
refl 27821
law 27865
subst 27864 561 27563 27658 27866
subst 27824 27857 27825 27862 27867
subst 27824 27825 27820 27856 27868
subst 27823 27821 27820 27869 27866
+ 27818 13
+ 127 598
+ 27872 21904
= 27873 1
+ 1 27563
+ 112 27875
+ 5 27565
+ 127 27877
= 27878 1
+ 112 27563
+ 1 27880
+ 127 27565
+ 5 27882
= 27883 8
+ 127 25
= 27885 27477
spec 22331 5 22332
spec 27886 450 27887
refl 27881
law 27889
subst 27884 27880 27819 27888 27890
spec 22340 27563 22341
subst 27879 27881 27820 27891 27892
+ 450 13
+ 112 27894
+ 598 21904
+ 127 27896
= 27897 128
= 27896 1
+ 1 561
+ 5 21752
= 27901 8
refl 27900
law 27903
subst 27902 561 27563 27658 27904
spec 8675 5 27844
subst 27899 27900 27875 27905 27906
refl 27895
law 27908
subst 27898 27894 27875 27907 27909
+ 27872 1
+ 127 1024
= 27911 27912
+ 561 1
= 27914 22328
all 27915
spec 23 112 2772
spec 27916 450 27917
spec 27913 13 27918
subst 27874 27895 27876 27910 27919
subst 27874 27876 27820 27893 27920
+ 27818 8
+ 27872 18
= 27923 27911
refl 27922
law 27925
subst 27924 8 13 22134 27926
+ 1 18
= 27813 27928
refl 27810
law 27930
subst 27929 905 27818 27840 27931
subst 27817 27922 27871 27927 27932
subst 27817 27871 27820 27921 27933
subst 27817 27820 27821 27870 27934
subst 27816 113 17 27554 27935
subst 27814 561 127 27544 27936
mp 27811 27812 27937
intro 27938
mp 27809 2772 27939
intro 27940
gen 27941
mp 116 2772 27942
intro 27943
dne 27944
mp 27804 2772 27945
intro 27946
gen 27947
mp 131 2772 27948
intro 27949
dne 27950
intro 27951
intro 27952
gen 27953
gen 27954
gen 27955
gen 27956
mp 145 27799 27957
intro 27958
= 12845 17
spec 26504 8 2772
+ 450 18
= 27962 1
= 27962 13
= 1 19474
subst 27965 12843 112 2772 19603
subst 9569 112 12843 27966 9571
+ 1 26906
+ 19474 5
= 1 27969
= 27969 1
+ 19772 5
= 27972 1
+ 5 9002
spec 32 127 22192
+ 17 561
= 27976 25
spec 8664 1 8665
refl 22339
law 27979
subst 27977 128 9002 27978 27980
+ 19772 1
+ 17 2671
= 27982 27983
spec 21854 127 21855
spec 27984 1 27985
subst 27973 22339 27974 27981 27986
subst 27973 27974 27968 27975 27987
= 27969 13
spec 8664 5 8665
refl 12844
law 27991
subst 27989 12843 26906 27990 27992
subst 27971 27498 27968 27988 27993
subst 27970 12844 27968 27994 27992
+ 127 13
+ 450 21904
= 27997 1
+ 5 19474
= 27999 8
refl 27863
law 28001
subst 28000 12843 26906 27990 28002
spec 8676 1 8677
spec 22330 5 28004
subst 27998 27863 27968 28003 28005
= 27962 2671
refl 12845
law 28008
subst 28007 8 13 22134 28009
subst 27963 27996 27968 28006 28010
subst 27963 27968 12844 27995 28011
subst 27964 12843 112 27967 28012
subst 27963 113 17 27554 28013
mp 27960 27961 28014
intro 28015
mp 26506 2772 28016
intro 28017
gen 28018
mp 116 2772 28019
intro 28020
dne 28021
mp 21433 2772 28022
intro 28023
gen 28024
mp 116 2772 28025
intro 28026
dne 28027
intro 28028
intro 28029
gen 28030
gen 28031
gen 28032
mp 126 27959 28033
intro 28034
= 11142 1
spec 106 0 2772
= 11144 1
subst 28038 5 1 2772 11388
mp 28036 28037 28039
intro 28040
intro 28041
gen 28042
gen 28043
mp 111 28035 28044
intro 28045
= 16672 193
spec 100 51 2772
= 1 6
subst 28049 193 250 24439 27295
subst 24425 250 193 28050 24423
mp 28047 28048 28051
intro 28052
gen 28053
mp 103 28046 28054
intro 28055
spec 95 1 2772
spec 3 1 2772
mp 3 28057 28058
intro 28059
gen 28060
mp 98 28056 28061
intro 28062
= 7334 1
spec 90 0 2772
mp 28064 28065 24429
intro 28066
gen 28067
mp 93 28063 28068
intro 28069
* 69 193
* 17 221
= 28071 28072
imp 84 28073
all 28074
* 1 0
* 5 28076
= 1753 28077
ind 84
* 69 0
= 28080 1
= 16726 70
= 1 16734
mul0 1
law 28084
refl 28076
law 28086
subst 28083 28076 0 28085 28087
refl 16734
law 28089
subst 28082 0 28076 28088 28090
= 1 16726
mul0 5
law 28093
subst 28092 16734 0 28094 28090
subst 9176 16734 28077 28091 28095
mul0 59
law 28097
subst 28081 0 28077 28096 28098
mp 28078 28079 28099
* 434 6
= 28101 1
+ 82 69
* 434 5
+ 28104 434
= 28105 1
+ 83 69
+ 25093 434
= 28108 1
+ 59 5
* 17 28110
+ 69 17
* 112 28112
= 28113 343
= 1 26880
mulS 5 1
law 28116
refl 221
law 28118
subst 28115 221 28110 28117 28119
refl 28111
law 28121
subst 28114 28110 221 28120 28122
= 1 28113
+ 69 1
* 112 28125
+ 25093 343
= 28126 28127
spec 22727 59 22728
spec 28128 5 28129
subst 28124 28111 28107 28130 28122
subst 28109 28111 28072 28123 28131
= 28105 24183
refl 28103
law 28134
subst 28133 82 83 2772 28135
subst 28106 28107 28072 28132 28136
mulS 69 1
law 28138
subst 28102 28103 28072 28137 28139
intro 28140
gen 28141
mp 28075 28100 28142
gen 28143
gen 28144
mp 87 28070 28145
intro 28146
* 11451 5
= 28148 1
* 1 18
* 5 11451
= 28151 1
+ 14473 64
+ 2338 14378
= 28154 1
+ 70 64
+ 148 14378
+ 148 1
= 28157 28158
spec 66 1 2772
spec 65 5 28160
refl 28156
law 28162
subst 28159 64 59 28161 28163
= 28154 26960
spec 65 17 28160
refl 28153
law 28167
subst 28165 14473 70 28166 28168
subst 28155 28156 77 28164 28169
* 5 113
+ 2338 59
= 28171 28172
spec 73 17 21994
spec 28173 5 28174
subst 28152 28153 77 28170 28175
* 11451 1
* 1 11451
= 28177 28178
spec 66 18 2772
spec 28179 1 28180
subst 28149 28150 77 28176 28181
gen 28182
gen 28183
gen 28184
mp 81 28147 28185
intro 28186
* 17 27085
+ 69 220
= 28188 28189
imp 72 28190
all 28191
* 5 7334
+ 59 16734
= 28193 28194
ind 72
* 17 11142
= 28197 1
= 69 1
+ 59 0
+ 69 0
= 28201 28125
refl 28200
law 28203
subst 28202 0 16734 28095 28204
= 1 28201
add0 59
law 28207
subst 28206 28200 59 28208 28204
subst 28199 28200 28194 28205 28209
= 28197 70
refl 28193
law 28212
subst 28211 7334 1 24429 28213
subst 28198 59 28194 28210 28214
mp 28195 28196 28215
* 112 27100
= 28217 1
* 17 9
* 112 27098
= 28220 1
+ 68 17
* 112 18
+ 28223 112
= 28224 1
+ 71 17
+ 434 148
+ 28227 112
= 28228 1
+ 70 17
+ 69 28230
+ 148 112
+ 434 28232
+ 434 1
= 28233 28234
mulS 17 1
law 28236
subst 26800 220 28230 28237 26802
refl 28231
law 28239
subst 28235 28230 220 28238 28240
+ 28227 1
+ 434 28158
= 28242 28243
+ 7416 5
+ 28245 1
+ 7416 8
= 28246 28247
all 28248
spec 23 69 2772
spec 28249 70 28250
spec 28244 17 28251
subst 28229 28231 28189 28241 28252
= 28224 8718
refl 28222
law 28255
subst 28254 68 71 2772 28256
subst 28225 28226 28189 28253 28257
mulS 17 8
law 28259
subst 28221 28222 28189 28258 28260
= 28217 343
refl 28188
law 28263
subst 28262 27085 9 27103 28264
subst 28218 28219 28189 28261 28265
intro 28266
gen 28267
mp 28192 28216 28268
gen 28269
gen 28270
mp 75 28187 28271
intro 28272
= 221 25952
imp 65 28274
all 28275
= 28076 48
ind 65
= 16734 1
* 0 5
= 1 28280
spec 49 1 2772
refl 48
law 28283
subst 28281 48 0 28282 28284
subst 28279 0 48 28285 28085
mp 28277 28278 28286
= 26880 1
= 28112 1
+ 64 5
= 1 19147
spec 62 1 2772
spec 61 5 28292
refl 25952
law 28294
subst 28291 25952 28290 28293 28295
= 28112 42
refl 28110
law 28298
subst 28297 59 64 2772 28299
subst 28289 28290 25952 28296 28300
subst 28288 28110 25952 28301 28117
intro 28302
gen 28303
mp 28276 28287 28304
gen 28305
mp 67 28273 28306
intro 28307
* 6 193
+ 221 193
= 28309 28310
imp 61 28311
all 28312
+ 28076 0
= 26075 28314
ind 61
= 26079 1
+ 16734 0
= 1 28318
add0 28076
law 28320
refl 28314
law 28322
subst 28319 28314 28076 28321 28323
subst 9176 28076 28314 28324 28088
subst 28317 0 28314 28325 26083
mp 28315 28316 28326
* 168 6
= 28328 1
+ 291 168
= 28330 1
+ 60 6
+ 69 5
+ 28333 168
= 28334 1
+ 60 5
s 28336
+ 28333 17
s 28338
= 28339 1
+ 28110 1
s 28341
+ 28112 5
s 28343
= 28344 1
+ 28110 193
+ 28112 6
= 28347 27319
refl 28346
law 28349
subst 28348 28110 221 28120 28350
= 1 28347
addS 28110 1
law 28353
subst 28352 28346 28342 28354 28350
subst 28345 28346 28310 28351 28355
= 28339 193
+ 28333 1
+ 28125 5
= 28358 28359
+ 531 1
+ 28234 5
= 28361 28362
all 28363
spec 29 59 2772
spec 28364 1 28365
spec 28360 5 28366
refl 28337
law 28368
subst 28357 28336 28341 28367 28369
subst 28340 28342 28310 28356 28370
addS 60 5
law 28372
subst 28335 28337 28310 28371 28373
= 28330 27323
subst 28375 58 60 2772 26199
subst 28331 28332 28310 28374 28376
mulS 6 1
law 28378
subst 28329 26197 28310 28377 28379
intro 28380
gen 28381
mp 28313 28327 28382
gen 28383
mp 63 28308 28384
intro 28385
* 51 193
= 28387 193
imp 56 28388
all 28389
* 51 0
= 28391 0
ind 56
mul0 51
law 28394
mp 28392 28393 28395
* 51 6
= 28397 1
+ 55 51
+ 257 51
= 28400 1
+ 55 0
s 28402
+ 257 0
s 28404
= 28405 1
s 55
= 258 193
refl 28407
law 28409
subst 28408 55 1 2772 28410
= 28405 193
add0 55
law 28413
refl 28403
law 28415
subst 28412 28402 55 28414 28416
subst 28406 28407 193 28411 28417
addS 55 0
law 28419
subst 28401 28403 193 28418 28420
mulS 51 1
law 28422
subst 28398 28399 193 28421 28423
intro 28424
gen 28425
mp 28390 28396 28426
mp 57 28386 28427
intro 28428
= 11393 1
+ 28076 1
+ 16734 5
= 28432 1
= 28432 13
refl 28431
law 28435
subst 28434 28076 0 28085 28436
subst 28433 2 1 28058 28437
mulS 1 0
law 28439
subst 28430 28431 1 28438 28440
gen 28441
mp 54 28429 28442
intro 28443
* 0 193
= 28445 0
imp 49 28446
all 28447
* 0 0
= 28449 0
ind 49
mul0 0
law 28452
mp 28450 28451 28453
* 0 6
= 28455 1
+ 48 0
+ 28280 0
= 28458 1
add0 48
law 28460
subst 28459 48 0 2772 28461
mulS 0 1
law 28463
subst 28456 28457 0 28462 28464
intro 28465
gen 28466
mp 28448 28454 28467
mp 50 28444 28468
intro 28469
= 113 25
imp 28471 7962
= 128 8
imp 28473 26813
all 28474
spec 40 17 2772
spec 28475 5 28476
spec 28472 1 28477
= 135 1
= 8684 1
spec 14 5 24422
subst 28480 13 8 28481 2772
subst 28479 42 8 28482 8721
mp 36 28478 28483
intro 28484
gen 28485
gen 28486
gen 28487
mp 47 28470 28488
intro 28489
+ 17 193
= 28491 27085
imp 28492 37
imp 38 28493
all 28494
= 11142 7334
imp 28496 104
ind 38
subst 28038 7334 1 24429 2772
subst 3040 11142 1 28499 27335
intro 28500
mp 28497 28498 28501
= 27371 9
inj 25 8
law 28504
+ 112 6
= 28506 1
subst 28507 27085 9 27103 2772
= 1 28506
addS 17 1
law 28510
refl 28491
law 28512
subst 28509 28491 27371 28511 28513
subst 27374 28491 9 28508 28514
mp 28503 28505 28515
mp 36 2772 28516
intro 28517
intro 28518
gen 28519
mp 28495 28502 28520
gen 28521
gen 28522
mp 41 28490 28523
intro 28524
+ 112 18
= 28526 1
+ 11451 5
= 28528 1
+ 21904 1
+ 17 112
+ 28531 1
= 28532 22588
spec 21854 17 21855
spec 28533 1 28534
= 28528 13
spec 8719 5 8720
refl 19
law 28538
subst 28536 18 21904 28537 28539
subst 28529 28530 31 28535 28540
= 1 28528
+ 11451 1
= 28543 22587
spec 12847 5 12848
spec 28544 1 28545
subst 28542 19 20 28546 28539
subst 28527 19 31 28541 28547
gen 28548
gen 28549
gen 28550
mp 35 28525 28551
intro 28552
+ 17 13
+ 135 17
= 1 28555
spec 12847 1 12848
spec 21853 5 28557
refl 26
law 28559
subst 28556 26 28554 28558 28560
= 28526 113
refl 20
law 28563
subst 28562 8 13 22134 28564
subst 28527 28554 26 28561 28565
subst 28529 20 26 28566 28546
gen 28567
gen 28568
gen 28569
mp 30 28553 28570
intro 28571
+ 18 193
+ 17 27085
= 28573 28574
imp 21 28575
all 28576
+ 8 0
+ 5 7334
= 28578 28579
ind 21
+ 18 0
= 28582 1
= 18 25
= 1 11142
refl 7334
law 28586
subst 28585 7334 1 24429 28587
subst 28584 1 7334 28588 10975
add0 8
law 28590
subst 28583 8 28579 28589 28591
mp 28580 28581 28592
+ 11451 6
= 28594 1
s 19
s 28528
= 28597 1
s 20
s 28526
= 28600 1
+ 17 9
+ 112 27098
= 28603 113
refl 28602
law 28605
subst 28604 9 27085 27106 28606
= 1 28603
addS 17 8
law 28609
subst 28608 28602 28599 28610 28606
subst 28601 28602 28574 28607 28611
= 28597 193
refl 28596
law 28614
subst 28613 19 20 2772 28615
subst 28598 28599 28574 28612 28616
addS 18 1
law 28618
subst 28595 28596 28574 28617 28619
intro 28620
gen 28621
mp 28577 28593 28622
gen 28623
gen 28624
mp 24 28572 28625
intro 28626
= 27085 24369
imp 14 28628
all 28629
= 7334 2
ind 14
= 1 18498
refl 2
law 28634
subst 28633 2 1 28058 28635
subst 28036 1 2 28636 24429
mp 28631 28632 28637
s 13
= 1 24372
spec 11 1 2772
spec 10 5 28641
subst 28640 24369 28639 28642 24441
= 27098 193
refl 9
law 28645
subst 28644 8 13 2772 28646
subst 27099 28639 24369 28643 28647
subst 27331 9 24369 28648 27103
intro 28649
gen 28650
mp 28630 28638 28651
gen 28652
mp 16 28627 28653
intro 28654
+ 6 193
s 27085
= 28656 28657
imp 10 28658
all 28659
+ 193 0
= 28661 24426
ind 10
+ 6 0
= 28664 1
subst 27273 1 7334 28588 27295
add0 193
law 28667
subst 28665 193 24426 28666 28668
mp 28662 28663 28669
+ 168 6
= 28671 1
s 7
s 24375
= 28674 1
s 9
s 27098
= 28677 193
refl 28676
law 28679
subst 28678 9 27085 27106 28680
= 28674 193
refl 28673
law 28683
subst 28682 7 9 2772 28684
subst 28675 28676 28657 28681 28685
addS 6 1
law 28687
subst 28672 28673 28657 28686 28688
intro 28689
gen 28690
mp 28660 28670 28691
gen 28692
mp 12 28655 28693
intro 28694
+ 0 193
= 28696 193
imp 3 28697
all 28698
+ 0 0
= 28700 0
ind 3
mp 28701 28702 11044
+ 0 6
= 28704 1
s 2
s 18498
= 28707 193
refl 28706
law 28709
subst 28708 2 1 2772 28710
addS 0 1
law 28712
subst 28705 28706 193 28711 28713
intro 28714
gen 28715
mp 28699 28703 28716
mp 4 28695 28717"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 1 result13 bodyOk))))))))))))))
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n0) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ ((n0 * n1) + n2)) + n8) = ((n0 * n3) + n4)) → False)) → False) → (n5 = 0)) → ((((∀ n8 : Nat, (((((n0 * n3) + n4) + n8) = ((n0 * n1) + n2)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n0 * n3) + n4) + n8) = ((n0 * n1) + n2)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = ((n0 * n1) + n2)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ ((n0 * n1) + n2)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n1) + n2)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = ((n0 * n3) + n4)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ ((n0 * n3) + n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n3) + n4)) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n5) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n4) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n4 + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n4 + n8) = n2) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n3) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n3 + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n3 + n8) = n1) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n5 + (n0 * n8)) = ((n6 * n7) + (n0 * n9))) → False)) → False) → False)) → False))))))))))))))) → False)) → False) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (n0 * n1)) + n5) = (n0 * n2)) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, ((((n0 * n2) + n5) = (n0 * n1)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((n0 * n2) + n5) = (n0 * n1)) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (n0 * n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n0 * n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n0 * n1)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (n0 * n2)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (n0 * n2)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n0 * n2)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n2 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n2 + n5) = n1) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n4 + (n0 * n6))) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ (n4 * n1)) + n7) = (n4 * n2)) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, ((((n4 * n2) + n7) = (n4 * n1)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((((n4 * n2) + n7) = (n4 * n1)) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (n4 * n1)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (n4 * n1)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (n4 * n1)) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (n4 * n2)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n4 * n2)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (n4 * n2)) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n2) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n2 + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n2 + n7) = n1) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n5 + (n0 * n7)) = (n6 + (n0 * n8))) → False)) → False) → False)) → False)))))))))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n2) + n8) = n0)) → ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n0)) → ((((∃ n8 : Nat, (((Nat.succ ((n0 * n1) + n2)) + n8) = ((n0 * n3) + n4))) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((((n0 * n3) + n4) + n8) = ((n0 * n1) + n2))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((((n0 * n3) + n4) + n8) = ((n0 * n1) + n2)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = ((n0 * n1) + n2))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ ((n0 * n1) + n2)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n1) + n2)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = ((n0 * n3) + n4))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ ((n0 * n3) + n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n3) + n4)) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n5) = n9))))))))))) → ((((∃ n8 : Nat, (((Nat.succ n2) + n8) = n4)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n4 + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n4 + n8) = n2) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))) → ((((∃ n8 : Nat, (((Nat.succ n1) + n8) = n3)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n3 + n8) = n1)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n3 + n8) = n1) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n5 + (n0 * n8)) = ((n6 * n7) + (n0 * n9)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((((∃ n5 : Nat, (((Nat.succ (n0 * n1)) + n5) = (n0 * n2))) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((n0 * n2) + n5) = (n0 * n1))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((n0 * n2) + n5) = (n0 * n1)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (n0 * n1))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n0 * n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n0 * n1)) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (n0 * n2))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (n0 * n2)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n0 * n2)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n2 + n5) = n1) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n4 + (n0 * n6))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4)))))))) → ((((∃ n7 : Nat, (((Nat.succ (n4 * n1)) + n7) = (n4 * n2))) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((n4 * n2) + n7) = (n4 * n1))) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((((n4 * n2) + n7) = (n4 * n1)) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (n4 * n1))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (n4 * n1)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (n4 * n1)) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (n4 * n2))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n4 * n2)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (n4 * n2)) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))) → ((((∃ n7 : Nat, (((Nat.succ n1) + n7) = n2)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n2 + n7) = n1)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n2 + n7) = n1) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n5 + (n0 * n7)) = (n6 + (n0 * n8)))))))))))))))))) :=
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
