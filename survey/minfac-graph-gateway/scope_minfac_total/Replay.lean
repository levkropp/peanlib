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
s 1
= 0 2
v n0
= 4 2
imp 3 5
bot
imp 3 7
s 2
+ 9 4
= 10 0
imp 11 7
all 12
imp 13 7
* 0 4
v n2
= 15 16
imp 17 7
all 18
imp 19 7
s 0
+ 21 4
= 22 16
imp 23 7
all 24
imp 25 7
v n3
= 15 27
imp 28 7
all 29
imp 30 7
imp 31 7
imp 26 32
imp 14 33
all 34
imp 35 7
imp 20 36
imp 37 7
imp 38 7
imp 14 39
imp 40 7
imp 8 41
imp 42 7
imp 6 43
imp 44 7
imp 45 7
all 46
imp 47 7
all 48"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
s 0
* 1 43
= 44 1
all 45
* 5 1
= 47 5
bot
imp 48 49
all 50
imp 51 49
all 52
= 8 5
imp 54 49
all 55
imp 56 49
all 57
= 2 5
imp 59 49
all 60
imp 61 49
all 62
= 5 1
= 25 5
imp 65 49
all 66
imp 67 49
imp 64 68
all 69
all 70
v n3
+ 72 1
= 73 17
imp 74 49
all 75
imp 76 49
= 73 5
imp 78 49
all 79
imp 80 49
imp 68 81
imp 77 82
all 83
all 84
all 85
+ 72 5
+ 87 1
= 88 18
imp 89 49
all 90
imp 91 49
imp 92 77
all 93
all 94
all 95
s 17
+ 97 1
= 98 6
imp 99 49
all 100
imp 101 49
imp 68 102
all 103
all 104
= 7 5
imp 106 49
all 107
imp 108 49
imp 109 49
all 110
= 1 0
imp 112 49
s 1
= 5 114
imp 115 49
all 116
imp 117 49
imp 113 118
all 119
imp 68 49
= 8 17
imp 122 49
all 123
imp 124 49
imp 121 125
all 126
all 127
imp 64 49
= 98 5
imp 130 49
all 131
imp 132 49
imp 129 133
imp 68 134
all 135
all 136
imp 125 64
imp 68 138
all 139
all 140
imp 102 68
all 142
all 143
= 7 17
imp 145 49
all 146
imp 147 49
imp 121 148
all 149
all 150
imp 133 49
imp 152 125
all 153
all 154
s 43
+ 156 1
= 157 5
imp 158 49
all 159
imp 160 49
= 47 17
imp 162 49
all 163
imp 164 49
= 47 72
imp 166 49
all 167
imp 168 49
imp 169 49
imp 148 170
imp 161 171
all 172
imp 173 49
imp 165 174
imp 175 49
imp 176 49
imp 161 177
imp 178 49
imp 179 49
all 180
imp 181 49
imp 182 49
all 173
imp 183 184
all 185
v n4
= 47 187
imp 188 49
all 189
imp 190 49
imp 191 49
imp 148 192
imp 161 193
all 194
imp 195 49
imp 169 196
imp 197 49
imp 198 49
imp 161 199
imp 200 49
imp 201 49
all 202
imp 203 49
imp 165 204
imp 161 205
all 206
all 207
= 1 43
imp 209 49
= 5 43
imp 211 209
imp 211 49
imp 213 179
imp 214 49
imp 212 215
imp 216 49
imp 217 49
all 218
imp 219 49
hyp
spec 207 1 221
spec 206 1 222
= 43 1
imp 224 49
+ 43 1
= 226 5
imp 227 49
all 228
imp 229 49
imp 225 161
imp 230 231
spec 136 43 221
spec 232 1 233
= 0 1
imp 235 49
imp 236 230
imp 62 237
spec 136 0 221
spec 238 1 239
spec 62 1 221
mp 62 240 241
refl 0
law 243
subst 112 0 1 221 244
mp 112 221 245
intro 246
mp 236 242 247
mp 230 234 248
refl 43
law 250
subst 209 43 1 221 251
mp 209 221 252
intro 253
mp 225 249 254
mp 161 223 255
spec 52 1 221
mp 52 256 257
= 17 43
imp 259 209
imp 259 49
imp 261 201
imp 262 49
imp 260 263
imp 264 49
imp 265 49
all 266
imp 267 49
spec 266 1 221
mp 211 221 221
intro 270
dne 271
intro 272
mp 212 221 273
intro 221
mp 214 274 275
intro 276
mp 217 269 277
intro 278
mp 268 221 279
intro 280
gen 281
mp 181 258 282
intro 283
dne 284
mp 220 221 285
intro 286
* 156 1
= 288 5
imp 289 49
all 290
imp 291 49
= 157 156
imp 293 49
all 294
imp 295 49
spec 206 156 222
spec 57 156 221
mp 296 297 298
= 1 5
refl 1
law 301
subst 300 1 0 221 302
* 156 0
= 304 0
= 288 0
imp 306 49
spec 307 0 221
= 304 1
+ 43 43
* 310 0
mul0 310
law 312
* 1 0
= 304 314
= 1 310
= 310 1
+ 43 0
s 318
= 319 114
add0 43
law 321
refl 319
law 323
subst 320 318 43 322 324
addS 43 0
law 326
subst 317 319 156 325 327
refl 310
law 329
subst 316 310 156 328 330
refl 304
law 332
subst 315 156 310 331 333
subst 309 311 0 313 334
mp 305 308 335
intro 336
subst 292 0 1 303 337
mp 292 299 338
mp 181 339 282
intro 340
dne 341
mp 220 221 342
intro 343
mp 113 287 344
intro 345
dne 346
mp 220 221 347
intro 348
= 43 43
imp 209 350
= 157 43
imp 352 49
all 353
imp 354 49
* 43 1
= 356 5
imp 357 49
all 358
imp 359 49
= 7 43
imp 361 49
all 362
imp 363 49
imp 165 49
imp 364 365
imp 161 366
all 367
imp 368 49
imp 360 369
imp 370 49
imp 371 49
imp 355 372
imp 373 49
imp 210 374
imp 375 49
imp 351 376
imp 377 49
spec 218 43 221
intro 251
mp 351 221 380
mp 209 221 221
intro 382
dne 383
intro 384
mp 375 381 385
intro 386
mp 378 379 387
intro 388
mp 220 221 389
intro 390
mp 210 349 391
intro 392
dne 393
gen 394
intro 395
= 7 6
imp 397 49
all 398
imp 399 49
= 7 97
imp 401 49
all 402
imp 403 49
imp 404 170
imp 161 405
imp 204 49
spec 185 5 221
mp 407 408 221
spec 195 114 409
spec 406 1 410
mp 161 411 221
spec 57 114 221
mp 400 412 413
mp 165 414 221
intro 415
dne 416
intro 417
intro 418
gen 419
gen 420
mp 208 396 421
intro 422
all 406
imp 173 424
all 425
= 7 0
imp 427 49
all 428
imp 429 49
imp 430 365
imp 161 431
all 432
ind 173
spec 110 1 221
= 98 0
imp 436 49
all 437
imp 438 49
imp 62 133
imp 439 440
s 72
+ 442 1
= 443 17
imp 444 49
all 445
imp 446 49
= 443 5
imp 448 49
all 449
imp 450 49
imp 68 451
imp 447 452
all 453
spec 85 114 221
spec 454 0 455
spec 441 1 456
mp 430 457 221
mp 62 458 241
mp 109 435 459
intro 460
intro 461
intro 462
gen 463
mp 433 434 464
imp 148 49
v n5
= 47 467
imp 468 49
all 469
imp 470 49
imp 471 49
imp 148 472
imp 161 473
all 474
imp 475 49
imp 191 476
imp 477 49
imp 478 49
imp 161 479
imp 480 49
imp 481 49
all 482
imp 483 49
= 157 17
imp 485 49
all 486
imp 487 49
* 17 1
= 489 72
imp 490 49
all 491
imp 492 49
= 7 72
imp 494 49
all 495
imp 496 49
imp 497 192
imp 161 498
all 499
imp 500 49
imp 493 501
imp 502 49
imp 503 49
imp 488 504
imp 505 49
spec 482 5 221
spec 140 1 221
spec 139 5 508
spec 143 1 221
spec 142 5 510
mp 404 511 221
mp 125 509 512
spec 154 1 221
spec 153 5 514
mp 466 515 221
mp 68 513 516
subst 161 1 5 517 221
mp 488 221 518
subst 191 1 5 517 221
mp 493 221 520
mp 500 521 221
intro 522
mp 503 519 523
intro 524
mp 506 507 525
intro 526
mp 484 221 527
mp 49 221 528
intro 529
spec 499 1 221
mp 161 531 221
mp 148 532 221
mp 169 533 221
mp 49 221 534
intro 535
mp 466 530 536
intro 537
dne 538
intro 539
intro 540
intro 541
gen 542
intro 543
gen 544
mp 426 465 545
intro 546
gen 547
mp 186 423 548
intro 549
imp 125 49
spec 150 1 221
spec 149 5 552
mp 551 553 221
mp 133 221 554
intro 555
dne 556
intro 557
gen 558
gen 559
mp 155 550 560
intro 561
imp 300 49
spec 136 1 221
spec 135 5 564
imp 81 49
= 8 72
imp 567 49
all 568
imp 569 49
imp 566 570
spec 127 5 221
spec 571 1 572
mp 121 573 221
mp 125 565 574
= 17 1
imp 576 81
spec 70 5 221
spec 577 1 578
subst 300 1 5 221 302
mp 64 579 580
mp 68 221 581
intro 582
mp 563 575 583
intro 584
gen 585
gen 586
mp 151 562 587
intro 588
+ 17 43
+ 590 1
+ 5 43
= 591 592
imp 593 49
all 594
imp 595 49
+ 187 5
+ 597 1
= 598 18
imp 599 49
all 600
imp 601 49
+ 187 1
= 603 17
imp 604 49
all 605
imp 606 49
imp 602 607
all 608
spec 95 5 221
spec 609 1 610
spec 93 43 611
= 98 592
imp 613 49
all 614
imp 615 49
= 591 97
imp 617 49
all 618
imp 619 49
+ 72 43
+ 621 1
= 622 442
imp 623 49
all 624
imp 625 49
= 622 5
imp 627 49
all 628
imp 629 49
imp 451 630
imp 626 631
+ 1 43
+ 187 43
+ 634 1
= 635 17
imp 636 49
all 637
imp 638 49
= 635 5
imp 640 49
all 641
imp 642 49
imp 68 643
imp 639 644
all 645
spec 85 592 221
spec 646 6 647
spec 632 633 648
= 592 6
= 590 1
imp 651 630
spec 70 592 221
spec 652 6 653
+ 43 5
= 1 97
= 97 1
= 25 37
spec 15 5 221
spec 658 43 659
= 1 590
+ 5 0
s 662
+ 17 0
s 664
= 665 114
add0 5
law 667
refl 663
law 669
subst 666 662 5 668 670
addS 5 0
law 672
subst 651 663 6 671 673
refl 592
law 675
subst 661 592 6 674 676
subst 657 592 655 660 677
refl 6
law 679
subst 656 6 655 678 680
subst 651 655 6 681 660
mp 650 654 682
mp 620 649 683
= 7 592
imp 685 49
all 686
imp 687 49
= 443 97
imp 689 49
all 690
imp 691 49
imp 133 451
imp 692 693
s 187
+ 695 1
= 696 17
imp 697 49
all 698
imp 699 49
= 696 5
imp 701 49
all 702
imp 703 49
imp 68 704
imp 700 705
all 706
spec 85 6 221
spec 707 114 708
spec 694 633 709
mp 102 710 221
= 114 633
= 6 1
imp 713 133
spec 70 114 221
spec 714 633 715
= 1 592
spec 15 1 221
spec 14 43 718
refl 633
law 720
subst 717 633 226 719 721
= 592 1
+ 1 0
s 724
= 663 114
add0 1
law 727
refl 725
law 729
subst 726 724 1 728 730
addS 1 0
law 732
subst 723 725 114 731 733
subst 717 633 114 734 721
subst 713 633 226 719 735
subst 713 226 633 722 736
mp 712 716 737
mp 688 711 738
mp 616 684 739
mp 596 612 740
intro 741
gen 742
gen 743
mp 144 589 744
intro 745
= 98 17
imp 747 49
all 748
imp 749 49
spec 110 5 221
spec 707 1 708
spec 453 5 752
imp 576 49
imp 754 451
imp 81 755
spec 136 5 221
spec 756 1 757
mp 68 758 221
mp 129 759 221
mp 133 753 760
mp 125 761 221
mp 750 751 762
intro 763
dne 764
intro 765
intro 766
gen 767
gen 768
mp 141 746 769
intro 770
spec 119 1 221
mp 113 772 221
= 696 72
imp 774 49
all 775
imp 776 49
spec 775 1 221
+ 695 5
= 779 1
= 1 72
+ 187 17
= 1 782
refl 87
law 784
subst 783 87 17 221 785
refl 17
law 787
subst 781 17 87 786 788
= 779 603
= 1 17
refl 5
law 792
subst 791 5 114 221 793
+ 1 72
+ 43 795
+ 72 114
+ 187 6
= 1 798
= 798 1
+ 72 226
+ 187 655
= 802 1
+ 43 73
+ 43 597
= 805 226
+ 1 187
= 603 807
spec 15 72 221
spec 808 1 809
refl 804
law 811
subst 806 73 795 810 812
+ 187 226
+ 43 603
= 814 815
+ 467 8
+ 467 1
+ 5 818
= 817 819
all 820
spec 29 72 221
spec 821 43 822
spec 816 1 823
subst 803 804 796 813 824
= 798 603
refl 797
law 827
subst 826 114 226 736 828
subst 800 801 796 825 829
subst 799 797 796 830 828
+ 43 72
+ 832 1
+ 43 187
+ 834 5
= 835 1
+ 834 1
= 837 815
+ 655 1
+ 43 8
= 839 840
all 841
spec 23 43 221
spec 842 72 843
spec 838 1 844
subst 836 804 796 813 845
= 779 13
= 695 1
spec 808 43 809
= 1 634
= 634 1
+ 72 0
s 852
+ 187 0
s 854
= 855 114
add0 72
law 857
refl 853
law 859
subst 856 852 72 858 860
addS 72 0
law 862
subst 851 853 442 861 863
refl 621
law 865
subst 850 621 442 864 866
subst 848 621 832 849 867
refl 443
law 869
subst 847 442 832 868 870
subst 780 833 796 846 871
subst 780 796 797 831 872
subst 790 114 5 794 873
subst 780 87 17 789 874
mp 444 778 875
intro 876
mp 777 221 877
intro 878
gen 879
mp 117 773 880
intro 881
dne 882
mp 447 221 883
intro 884
= 72 1
= 72 73
= 1 852
add0 17
law 889
refl 664
law 891
subst 888 664 17 890 892
subst 887 0 1 303 893
subst 886 25 5 221 894
mp 32 221 895
intro 896
dne 897
mp 447 221 898
intro 899
mp 113 885 900
intro 901
dne 902
mp 447 221 903
intro 904
gen 905
mp 67 221 906
intro 907
dne 908
intro 909
intro 910
gen 911
gen 912
mp 137 771 913
intro 914
= 8 97
imp 916 49
all 917
imp 918 49
imp 152 919
all 920
imp 127 921
all 922
imp 62 49
= 8 0
imp 925 49
all 926
imp 927 49
imp 924 928
all 929
ind 127
mp 62 221 241
intro 932
dne 933
intro 934
gen 935
mp 930 931 936
= 25 442
imp 938 49
all 939
imp 940 49
= 8 695
imp 942 49
all 943
imp 944 49
spec 104 1 221
spec 103 17 946
= 603 5
imp 948 49
all 949
imp 950 49
imp 951 49
= 8 187
imp 953 49
all 954
imp 955 49
imp 952 956
spec 957 1 221
= 696 6
imp 959 49
all 960
imp 961 49
imp 951 962
spec 104 17 221
spec 963 1 964
mp 81 965 221
subst 704 114 5 794 966
mp 447 221 967
intro 968
mp 566 958 969
mp 570 947 970
subst 945 114 5 794 971
mp 941 221 972
intro 973
gen 974
mp 117 773 975
intro 976
dne 977
mp 919 221 978
intro 979
= 8 442
imp 981 49
all 982
imp 983 49
spec 62 6 221
subst 984 0 1 303 985
mp 919 221 986
intro 987
mp 113 980 988
intro 989
dne 990
intro 991
gen 992
intro 993
gen 994
mp 923 937 995
mp 128 915 996
intro 997
= 114 0
imp 999 49
= 6 114
imp 1001 49
all 1002
imp 1003 49
imp 1000 1004
imp 119 1005
all 1006
= 0 0
imp 1008 49
= 0 114
imp 1010 49
all 1011
imp 1012 49
imp 1009 1013
ind 119
mp 1008 221 244
intro 1016
dne 1017
intro 1018
mp 1014 1015 1019
= 114 114
spec 1002 1 221
refl 114
law 1023
mp 1021 1022 1024
intro 1025
intro 1026
intro 1027
gen 1028
mp 1007 1020 1029
mp 120 998 1030
intro 1031
nz 1
law 1033
+ 5 114
= 1035 662
+ 1 6
= 1037 724
= 6 0
imp 1038 1039
+ 1 97
= 1041 13
= 97 5
imp 1042 1043
all 1044
spec 41 114 221
spec 1045 0 1046
spec 1040 5 1047
+ 17 6
= 1049 1
+ 97 5
= 1051 1
= 1 664
refl 662
law 1054
subst 1053 662 5 668 1055
subst 1052 5 662 1056 221
+ 43 13
= 1 1051
+ 43 17
+ 1060 5
= 1061 1
+ 43 18
= 1063 226
spec 658 1 659
refl 840
law 1066
subst 1064 8 13 1065 1067
+ 1060 1
+ 43 25
= 1069 1070
spec 842 5 843
spec 1071 1 1072
subst 1062 840 1058 1068 1073
= 1051 13
refl 7
law 1076
subst 1075 6 655 678 1077
subst 1052 839 1058 1074 1078
subst 1059 7 1058 1079 1077
+ 5 226
+ 17 655
= 1082 1
+ 17 226
= 1084 1070
+ 72 8
+ 5 73
= 1086 1087
all 1088
spec 29 5 221
spec 1089 43 1090
spec 1085 1 1091
subst 1083 840 1058 1068 1092
= 1049 25
refl 1035
law 1095
subst 1094 114 226 736 1096
subst 1050 1081 1058 1093 1097
subst 1050 1058 7 1080 1098
subst 1050 7 662 1057 1099
mp 1036 1048 1100
mp 999 1034 1101
mp 49 221 1102
intro 1103
gen 1104
mp 108 221 1105
intro 1106
dne 1107
intro 1108
gen 1109
mp 111 1032 1110
intro 1111
spec 690 1 221
+ 442 5
= 1114 114
= 1 87
refl 25
law 1117
subst 1116 25 5 221 1118
subst 791 5 25 1119 793
= 1114 1
+ 43 37
s 25
s 87
= 1 1124
= 1124 1
+ 37 43
+ 5 72
+ 1128 43
= 1129 1
+ 1 1060
= 1081 840
spec 29 1 221
spec 28 43 1133
spec 1132 17 1134
+ 1 590
+ 5 621
= 1137 8
= 73 795
spec 15 17 221
spec 1139 43 1140
refl 1136
law 1142
subst 1138 590 1060 1141 1143
+ 1128 1
= 1145 1087
spec 23 1 221
spec 22 17 1147
spec 1146 43 1148
subst 1130 1136 1131 1144 1149
subst 1130 1131 1122 1135 1150
s 37
= 1 1129
+ 37 0
s 1154
+ 1128 0
s 1156
= 1157 114
add0 37
law 1159
refl 1155
law 1161
subst 1158 1154 37 1160 1162
addS 37 0
law 1164
subst 1130 1155 1152 1163 1165
refl 1127
law 1167
subst 1153 1127 1152 1166 1168
= 1124 114
spec 1139 1 1140
refl 1123
law 1172
subst 1170 25 37 1171 1173
subst 1126 1152 1127 1169 1174
subst 1126 1127 1122 1151 1175
subst 1125 1123 1122 1176 1173
+ 832 5
= 1178 1
+ 43 87
= 1180 226
refl 1070
law 1182
subst 1181 25 37 1171 1183
= 833 804
spec 842 17 843
spec 1185 1 1186
subst 1179 1070 1122 1184 1187
= 1114 13
= 442 1
= 1 621
= 621 1
= 853 114
refl 665
law 1194
subst 1193 664 17 890 1195
addS 17 0
law 1197
subst 1192 665 97 1196 1198
refl 590
law 1200
subst 1191 590 97 1199 1201
subst 1190 590 1060 1141 1202
refl 98
law 1204
subst 1189 97 1060 1203 1205
subst 1121 1069 1122 1188 1206
subst 1121 1122 1123 1177 1207
subst 1115 25 5 1120 1208
mp 99 1113 1209
intro 1210
mp 692 221 1211
intro 1212
gen 1213
mp 67 221 1214
intro 1215
dne 1216
intro 1217
gen 1218
gen 1219
mp 105 1112 1220
intro 1221
= 603 72
imp 1223 49
all 1224
imp 1225 49
spec 1224 1 221
+ 73 5
= 1228 18
= 598 73
= 597 72
imp 1230 1231
+ 467 17
+ 1233 1
= 1234 8
= 1233 5
imp 1235 1236
all 1237
spec 35 73 221
spec 1238 17 1239
spec 1232 5 1240
+ 597 17
= 1242 1
+ 1 1128
+ 782 5
= 1 1245
= 1245 1
+ 17 187
+ 1248 5
= 1249 1
+ 5 795
spec 1089 1 1090
spec 27 72 1252
+ 17 597
= 1254 25
refl 1087
law 1256
subst 1255 73 795 810 1257
+ 1248 1
+ 17 603
= 1259 1260
= 88 1086
all 1262
spec 23 5 221
spec 1263 72 1264
spec 1261 1 1265
subst 1250 1087 1251 1258 1266
subst 1250 1251 1244 1253 1267
= 1245 13
spec 808 5 809
refl 88
law 1271
subst 1269 87 1128 1270 1272
subst 1247 1145 1244 1268 1273
subst 1246 88 1244 1274 1272
+ 795 5
+ 5 187
+ 1277 17
= 1278 1
+ 1 87
+ 5 782
= 1281 8
refl 1280
law 1283
subst 1282 87 1128 1270 1284
+ 1277 1
+ 5 603
= 1286 1287
spec 22 72 1147
spec 1288 5 1289
subst 1279 1280 1244 1285 1290
= 1242 37
refl 1228
law 1293
subst 1292 73 795 810 1294
subst 1243 1276 1244 1291 1295
subst 1243 1244 88 1275 1296
subst 1243 88 18 221 1297
mp 1229 1241 1298
mp 74 1227 1299
intro 1300
mp 1226 221 1301
intro 1302
gen 1303
mp 91 221 1304
intro 1305
dne 1306
intro 1307
gen 1308
gen 1309
gen 1310
mp 96 1222 1311
intro 1312
= 818 72
imp 1314 49
all 1315
imp 1316 49
+ 187 8
= 1318 17
spec 1315 8 221
+ 467 18
= 1321 1
= 1 597
refl 73
law 1324
subst 1323 73 17 221 1325
subst 781 17 73 1326 788
= 1321 13
= 1 187
= 1 1233
refl 597
law 1331
subst 1330 597 72 221 1332
refl 72
law 1334
subst 1329 72 597 1333 1335
+ 1 1277
+ 1233 5
= 1 1338
= 1338 1
+ 17 467
+ 1341 5
= 1342 1
+ 5 807
spec 27 187 1252
+ 467 5
+ 17 1346
= 1347 25
+ 1 467
= 818 1349
spec 15 187 221
spec 1350 1 1351
refl 1287
law 1353
subst 1348 603 807 1352 1354
+ 1341 1
+ 17 818
= 1356 1357
spec 1263 187 1264
spec 1358 1 1359
subst 1343 1287 1344 1355 1360
subst 1343 1344 1337 1345 1361
= 1338 13
spec 1350 5 1351
refl 598
law 1365
subst 1363 597 1277 1364 1366
subst 1340 1286 1337 1362 1367
subst 1339 598 1337 1368 1366
+ 187 13
+ 5 17
+ 467 1371
= 1372 1
+ 1 597
+ 5 1233
= 1375 8
refl 1374
law 1377
subst 1376 597 1277 1364 1378
v n6
+ 1380 8
+ 1380 1
+ 5 1382
= 1381 1383
all 1384
spec 29 187 221
spec 1385 1 1386
spec 820 5 1387
subst 1373 1374 1337 1379 1388
= 1321 818
refl 1318
law 1391
subst 1390 8 13 1065 1392
subst 1322 1370 1337 1389 1393
subst 1322 1337 598 1369 1394
subst 1328 597 72 1336 1395
subst 1322 73 17 1327 1396
mp 1319 1320 1397
intro 1398
mp 1317 221 1399
intro 1400
gen 1401
mp 76 221 1402
intro 1403
dne 1404
mp 607 221 1405
intro 1406
gen 1407
mp 76 221 1408
intro 1409
dne 1410
intro 1411
intro 1412
gen 1413
gen 1414
gen 1415
mp 86 1313 1416
intro 1417
= 662 1
spec 66 0 221
= 664 1
subst 1421 5 1 221 668
mp 1419 1420 1422
intro 1423
intro 1424
gen 1425
gen 1426
mp 71 1418 1427
intro 1428
spec 60 1 221
spec 3 1 221
mp 3 1430 1431
intro 1432
gen 1433
mp 63 1429 1434
intro 1435
= 724 1
spec 55 0 221
mp 1437 1438 728
intro 1439
gen 1440
mp 58 1436 1441
intro 1442
spec 50 43 221
spec 45 1 221
mp 45 1444 1445
intro 1446
gen 1447
mp 53 1443 1448
intro 1449
* 5 43
= 1451 1
+ 314 1
* 5 0
+ 1454 5
= 1455 1
= 1455 13
mul0 1
law 1458
refl 1453
law 1460
subst 1457 314 0 1459 1461
subst 1456 2 1 1431 1462
mulS 1 0
law 1464
subst 1452 1453 1 1463 1465
gen 1466
mp 46 1450 1467
intro 1468
= 73 25
= 72 17
imp 1470 1471
= 603 8
= 187 5
imp 1473 1474
all 1475
spec 35 17 221
spec 1476 5 1477
spec 1472 1 1478
= 87 1
= 1128 1
spec 14 5 718
subst 1481 13 8 1482 221
subst 1480 37 8 1483 1171
mp 31 1479 1484
intro 1485
gen 1486
gen 1487
gen 1488
mp 42 1469 1489
intro 1490
+ 17 114
= 1492 1035
imp 1493 32
imp 33 1494
all 1495
= 662 724
imp 1497 64
ind 33
subst 1421 724 1 728 221
subst 576 662 1 1500 1056
intro 1501
mp 1498 1499 1502
= 1123 9
inj 25 8
law 1505
+ 72 6
= 1507 1
addS 5 1
law 1509
subst 1508 1035 9 1510 221
= 1 1507
addS 17 1
law 1513
refl 1492
law 1515
subst 1512 1492 1123 1514 1516
subst 1126 1492 9 1511 1517
mp 1504 1506 1518
mp 31 221 1519
intro 1520
intro 1521
gen 1522
mp 1496 1503 1523
gen 1524
gen 1525
mp 36 1491 1526
intro 1527
+ 72 18
= 1529 1
+ 72 17
+ 1531 5
= 1532 1
+ 1371 1
+ 17 72
+ 1535 1
+ 17 73
= 1536 1537
spec 1263 17 1264
spec 1538 1 1539
= 1532 13
spec 1139 5 1140
refl 19
law 1543
subst 1541 18 1371 1542 1544
subst 1533 1534 26 1540 1545
= 1 1532
+ 1531 1
+ 72 25
= 1548 1549
= 598 1318
all 1551
spec 23 17 221
spec 1552 5 1553
spec 1550 1 1554
subst 1547 19 20 1555 1544
subst 1530 19 26 1546 1556
gen 1557
gen 1558
gen 1559
mp 30 1528 1560
intro 1561
+ 18 114
+ 17 1035
= 1563 1564
imp 21 1565
all 1566
+ 8 0
+ 5 724
= 1568 1569
ind 21
+ 18 0
= 1572 1
= 18 25
= 1 662
refl 724
law 1576
subst 1575 724 1 728 1577
refl 8
law 1579
subst 1574 1 724 1578 1580
add0 8
law 1582
subst 1573 8 1569 1581 1583
mp 1570 1571 1584
+ 1531 6
= 1586 1
s 19
s 1532
= 1589 1
s 20
s 1529
= 1592 1
+ 17 9
s 18
+ 72 1595
= 1596 73
= 1 1049
subst 1598 1035 9 1510 1096
refl 1594
law 1600
subst 1597 9 1035 1599 1601
= 1 1596
addS 17 8
law 1604
subst 1603 1594 1591 1605 1601
subst 1593 1594 1564 1602 1606
= 1589 114
refl 1588
law 1609
subst 1608 19 20 221 1610
subst 1590 1591 1564 1607 1611
addS 18 1
law 1613
subst 1587 1588 1564 1612 1614
intro 1615
gen 1616
mp 1567 1585 1617
gen 1618
gen 1619
mp 24 1562 1620
intro 1621
+ 114 5
= 1035 1623
imp 14 1624
all 1625
= 724 2
ind 14
+ 0 5
= 1 1629
refl 2
law 1631
subst 1630 2 1 1431 1632
subst 1419 1 2 1633 728
mp 1627 1628 1634
= 1595 1
s 13
+ 6 17
= 1 1638
spec 11 1 221
spec 10 5 1640
refl 1623
law 1642
subst 1639 1623 1637 1641 1643
= 1595 114
refl 9
law 1646
subst 1645 8 13 221 1647
subst 1636 1637 1623 1644 1648
subst 1050 9 1623 1649 1510
intro 1650
gen 1651
mp 1626 1635 1652
gen 1653
mp 16 1622 1654
intro 1655
+ 6 114
s 1035
= 1657 1658
imp 10 1659
all 1660
+ 114 0
= 1662 725
ind 10
+ 6 0
= 1665 1
subst 1001 1 724 1578 1024
add0 114
law 1668
subst 1666 114 725 1667 1669
mp 1663 1664 1670
+ 97 6
= 1672 1
s 7
s 1051
= 1675 1
s 9
s 1595
= 1678 114
refl 1677
law 1680
subst 1679 9 1035 1599 1681
= 1675 114
refl 1674
law 1684
subst 1683 7 9 221 1685
subst 1676 1677 1658 1682 1686
addS 6 1
law 1688
subst 1673 1674 1658 1687 1689
intro 1690
gen 1691
mp 1661 1671 1692
gen 1693
mp 12 1656 1694
intro 1695
+ 0 114
= 1697 114
imp 3 1698
all 1699
+ 0 0
= 1701 0
ind 3
add0 0
law 1704
mp 1702 1703 1705
+ 0 6
= 1707 1
s 2
s 1629
= 1710 114
refl 1709
law 1712
subst 1711 2 1 221 1713
addS 0 1
law 1715
subst 1708 1709 114 1714 1716
intro 1717
gen 1718
mp 1700 1706 1719
mp 4 1696 1720"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))) :=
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
