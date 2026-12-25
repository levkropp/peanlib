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
s 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
= 4 11
imp 12 7
all 13
imp 14 7
+ 5 3
= 16 11
imp 17 7
all 18
imp 19 7
v n3
+ 21 3
= 22 1
imp 23 7
all 24
imp 25 7
= 11 0
imp 26 27
v n4
= 29 0
imp 30 27
= 4 21
imp 32 7
all 33
imp 34 7
+ 1 3
v n5
= 36 37
imp 38 7
all 39
imp 40 7
* 1 11
s 42
= 4 43
imp 44 7
all 45
imp 46 7
* 3 43
+ 48 1
= 5 49
imp 50 7
all 51
imp 52 7
imp 53 7
imp 47 54
imp 55 7
s 5
+ 57 3
v n7
= 58 59
imp 60 7
all 61
imp 62 7
s 11
+ 64 3
* 57 21
s 66
= 65 67
imp 68 7
all 69
imp 70 7
* 3 67
+ 72 11
= 29 73
imp 74 7
all 75
imp 76 7
imp 77 7
imp 71 78
imp 79 7
v n8
* 11 81
s 82
+ 83 3
s 57
* 85 21
s 86
= 84 87
imp 88 7
all 89
imp 90 7
* 3 87
+ 92 82
= 29 93
imp 94 7
all 95
imp 96 7
imp 97 7
imp 91 98
imp 99 7
imp 80 100
imp 63 101
all 102
all 103
s 21
+ 105 3
s 37
* 107 11
s 108
= 106 109
imp 110 7
all 111
imp 112 7
* 3 109
+ 114 21
= 5 115
imp 116 7
all 117
imp 118 7
imp 119 7
imp 113 120
imp 121 7
imp 122 7
imp 104 123
imp 124 7
imp 125 7
imp 56 126
imp 127 7
imp 128 7
all 129
imp 130 7
imp 131 7
all 132
imp 133 7
+ 11 3
v n6
= 135 136
imp 137 7
all 138
imp 139 7
s 136
+ 141 3
* 11 29
= 142 143
imp 144 7
all 145
imp 146 7
imp 147 7
imp 140 148
imp 149 7
imp 150 7
imp 134 151
imp 152 7
imp 153 7
all 154
imp 155 7
imp 41 156
imp 35 157
imp 158 7
imp 31 159
imp 160 7
imp 161 7
imp 28 162
imp 163 7
+ 29 3
= 165 1
imp 166 7
all 167
imp 168 7
= 3 0
imp 169 170
imp 30 170
= 4 29
imp 173 7
all 174
imp 175 7
= 58 136
imp 177 7
all 178
imp 179 7
v n9
* 11 181
s 182
+ 183 3
= 184 87
imp 185 7
all 186
imp 187 7
+ 92 182
= 29 189
imp 190 7
all 191
imp 192 7
imp 193 7
imp 188 194
imp 195 7
imp 80 196
imp 180 197
all 198
all 199
s 29
* 201 11
s 202
= 106 203
imp 204 7
all 205
imp 206 7
* 3 203
+ 208 21
= 5 209
imp 210 7
all 211
imp 212 7
imp 213 7
imp 207 214
imp 215 7
imp 216 7
imp 200 217
imp 218 7
imp 219 7
imp 56 220
imp 221 7
imp 222 7
all 223
imp 224 7
imp 225 7
all 226
imp 227 7
* 11 37
= 142 229
imp 230 7
all 231
imp 232 7
imp 233 7
imp 140 234
imp 235 7
imp 236 7
imp 228 237
imp 238 7
imp 239 7
all 240
imp 241 7
imp 41 242
imp 176 243
imp 244 7
imp 172 245
imp 246 7
imp 247 7
imp 171 248
imp 249 7
imp 250 20
imp 164 251
all 252
all 253
imp 20 254
imp 15 255
imp 10 256
all 257
all 258
all 259"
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
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 11 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 5 8
imp 97 92
all 98
imp 99 92
all 100
= 11 9
imp 102 92
all 103
imp 104 92
all 105
= 8 0
= 28 8
imp 108 92
all 109
imp 110 92
imp 107 111
all 112
all 113
v n3
+ 115 0
= 116 20
imp 117 92
all 118
imp 119 92
= 116 8
imp 121 92
all 122
imp 123 92
imp 111 124
imp 120 125
all 126
all 127
all 128
v n4
+ 130 0
= 131 115
imp 132 92
all 133
imp 134 92
+ 130 20
+ 136 0
+ 115 8
= 137 138
imp 139 92
all 140
imp 141 92
imp 111 142
imp 135 143
all 144
all 145
all 146
all 147
* 130 20
+ 149 0
* 115 8
= 150 151
imp 152 92
all 153
imp 154 92
imp 111 155
imp 135 156
all 157
all 158
all 159
all 160
+ 138 0
= 162 21
imp 163 92
all 164
imp 165 92
imp 166 120
all 167
all 168
all 169
s 20
+ 171 0
= 172 9
imp 173 92
all 174
imp 175 92
imp 111 176
all 177
all 178
= 10 8
imp 180 92
all 181
imp 182 92
imp 183 92
all 184
= 172 8
imp 186 92
all 187
imp 188 92
imp 107 92
imp 189 190
all 191
all 192
= 0 1
imp 194 92
s 0
= 8 196
imp 197 92
all 198
imp 199 92
imp 195 200
all 201
imp 111 92
= 11 20
imp 204 92
all 205
imp 206 92
imp 203 207
all 208
all 209
imp 190 189
imp 111 211
all 212
all 213
imp 207 107
imp 111 215
all 216
all 217
s 54
+ 219 0
* 54 8
s 221
= 220 222
imp 223 92
all 224
imp 225 92
* 0 222
+ 227 54
= 20 228
imp 229 92
all 230
imp 231 92
imp 232 92
imp 226 233
imp 234 92
= 172 1
imp 236 92
all 237
imp 238 92
* 171 115
s 240
= 10 241
imp 242 92
all 243
imp 244 92
* 0 241
+ 246 8
= 130 247
imp 248 92
all 249
imp 250 92
imp 251 92
imp 245 252
imp 253 92
v n5
* 8 255
s 256
+ 257 0
s 171
* 259 115
s 260
= 258 261
imp 262 92
all 263
imp 264 92
* 0 261
+ 266 256
= 130 267
imp 268 92
all 269
imp 270 92
imp 271 92
imp 265 272
imp 273 92
imp 254 274
imp 239 275
all 276
all 277
imp 235 92
imp 278 279
imp 280 92
imp 281 92
imp 235 282
imp 283 92
imp 284 92
all 285
imp 286 92
imp 287 92
all 288
imp 289 92
all 290
+ 54 0
= 292 9
imp 293 92
all 294
imp 295 92
all 296
= 292 20
imp 298 92
all 299
imp 300 92
= 292 8
imp 302 92
all 303
imp 304 92
= 292 72
imp 306 92
all 307
imp 308 92
imp 305 309
imp 301 310
all 311
all 312
* 115 0
= 314 20
imp 315 92
all 316
imp 317 92
= 314 72
imp 319 92
all 320
imp 321 92
imp 318 322
all 323
all 324
all 325
imp 176 111
all 327
all 328
= 28 72
imp 330 92
all 331
imp 332 92
imp 305 333
all 334
all 335
= 11 115
imp 337 92
all 338
imp 339 92
= 62 20
imp 341 92
all 342
imp 343 92
imp 340 344
imp 305 345
all 346
imp 124 92
imp 347 348
imp 349 92
imp 350 92
imp 305 351
imp 352 92
imp 353 92
all 354
imp 355 92
all 356
all 357
s 115
= 10 359
imp 360 92
all 361
imp 362 92
* 359 0
+ 364 8
= 365 20
imp 366 92
all 367
imp 368 92
imp 369 92
imp 363 370
imp 371 92
imp 372 92
all 373
imp 374 92
all 375
all 376
* 241 0
+ 378 8
= 379 130
imp 380 92
all 381
imp 382 92
imp 383 92
imp 245 384
imp 385 92
imp 386 254
all 387
all 388
all 389
all 390
imp 254 92
all 392
imp 393 92
all 394
all 395
all 396
imp 305 200
all 398
* 8 8
* 8 400
s 401
= 61 402
imp 403 92
all 404
imp 405 92
imp 305 406
all 407
* 115 20
* 409 62
* 151 73
= 410 411
all 412
all 413
all 414
all 415
= 292 130
imp 417 92
all 418
imp 419 92
= 11 130
imp 421 92
all 422
imp 423 92
= 62 255
imp 425 92
all 426
imp 427 92
imp 424 428
imp 305 429
all 430
= 28 115
imp 432 92
all 433
imp 434 92
= 10 20
imp 436 92
all 437
imp 438 92
* 171 255
s 440
* 441 8
* 359 255
s 443
* 444 0
s 445
= 442 446
imp 447 92
all 448
imp 449 92
imp 450 92
all 451
imp 452 92
imp 439 453
imp 435 454
imp 431 455
imp 420 456
all 457
all 458
all 459
all 460
s 73
* 8 462
+ 463 0
* 20 464
s 465
s 72
* 467 462
= 466 468
all 469
all 470
all 471
= 62 115
imp 473 92
all 474
imp 475 92
imp 207 476
imp 305 477
all 478
= 10 115
imp 480 92
all 481
imp 482 92
* 9 130
s 484
* 485 0
* 359 130
s 487
* 488 20
s 489
= 486 490
imp 491 92
all 492
imp 493 92
imp 483 494
all 495
imp 496 92
all 497
imp 498 92
imp 479 499
imp 301 500
all 501
all 502
s 364
+ 409 8
* 504 505
+ 20 506
* 0 505
+ 508 20
* 509 359
+ 510 8
= 507 511
all 512
all 513
all 514
all 515
= 172 488
imp 517 92
all 518
imp 519 92
* 0 488
+ 521 20
= 255 522
imp 523 92
all 524
imp 525 92
imp 526 92
imp 520 527
imp 528 92
* 488 0
= 530 8
imp 531 92
all 532
imp 533 92
+ 255 8
= 535 522
imp 536 92
all 537
imp 538 92
imp 539 92
imp 520 540
imp 541 92
imp 534 542
imp 529 543
all 544
all 545
all 546
all 547
all 548
= 292 115
imp 550 92
all 551
imp 552 92
= 62 130
imp 554 92
all 555
imp 556 92
imp 340 557
imp 305 558
all 559
= 8 522
imp 561 92
all 562
imp 563 92
imp 564 92
imp 520 565
imp 566 92
= 172 255
imp 568 92
all 569
imp 570 92
v n6
* 171 572
s 573
= 10 574
imp 575 92
all 576
imp 577 92
v n7
* 0 574
+ 580 8
= 579 581
imp 582 92
all 583
imp 584 92
imp 585 92
imp 578 586
imp 587 92
= 115 581
imp 589 92
all 590
imp 591 92
imp 592 92
imp 578 593
imp 594 92
imp 588 595
imp 571 596
all 597
all 598
imp 599 92
imp 567 600
imp 601 92
imp 602 92
all 603
imp 604 92
imp 340 605
imp 560 606
imp 553 607
all 608
all 609
all 610
all 611
imp 254 424
all 613
all 614
all 615
all 616
imp 203 439
all 618
all 619
s 130
+ 621 0
s 255
= 622 623
imp 624 92
all 625
imp 626 92
* 621 8
+ 628 115
= 629 255
* 621 0
+ 631 20
= 632 255
imp 633 207
imp 630 634
imp 627 635
all 636
all 637
all 638
all 639
all 640
all 641
= 172 359
imp 643 92
all 644
imp 645 92
+ 364 20
= 647 130
imp 648 92
all 649
imp 650 92
imp 651 92
imp 646 652
imp 653 92
= 365 130
imp 655 92
all 656
imp 657 92
imp 658 92
imp 363 659
imp 660 92
imp 661 107
imp 654 662
all 663
all 664
all 665
all 666
imp 254 386
all 668
all 669
all 670
all 671
= 10 488
imp 673 92
all 674
imp 675 92
+ 521 8
= 255 677
imp 678 92
all 679
imp 680 92
imp 681 92
imp 676 682
imp 683 92
imp 684 107
imp 529 685
all 686
all 687
all 688
all 689
all 690
= 131 8
imp 692 92
all 693
imp 694 92
* 171 130
s 696
= 10 697
imp 698 92
all 699
imp 700 92
* 0 697
+ 702 8
= 115 703
imp 704 92
all 705
imp 706 92
imp 707 92
imp 701 708
imp 709 92
imp 588 710
imp 571 711
all 712
all 713
imp 714 92
all 715
imp 716 92
imp 695 717
imp 347 718
imp 305 719
all 720
all 721
all 722
all 723
+ 359 0
s 628
= 725 726
imp 727 92
all 728
imp 729 92
* 0 726
+ 731 115
= 20 732
imp 733 92
all 734
imp 735 92
imp 736 92
imp 730 737
imp 738 92
= 172 572
imp 740 92
all 741
imp 742 92
* 171 579
s 744
= 10 745
imp 746 92
all 747
imp 748 92
v n8
* 0 745
+ 751 8
= 750 752
imp 753 92
all 754
imp 755 92
imp 756 92
imp 749 757
imp 758 92
imp 759 254
imp 743 760
all 761
all 762
imp 763 92
imp 739 764
imp 765 92
imp 766 92
all 767
imp 768 92
imp 769 92
all 770
imp 771 92
all 772
all 773
all 774
all 775
* 171 750
s 777
= 10 778
imp 779 92
all 780
imp 781 92
v n9
* 0 778
+ 784 8
= 783 785
imp 786 92
all 787
imp 788 92
imp 789 92
imp 782 790
imp 791 92
imp 792 588
imp 571 793
all 794
all 795
= 172 115
imp 797 92
all 798
imp 799 92
= 255 703
imp 801 92
all 802
imp 803 92
imp 804 92
imp 701 805
imp 806 92
imp 807 588
imp 800 808
imp 796 809
all 810
all 811
all 812
all 813
all 814
all 815
all 816
* 8 579
s 818
+ 819 0
= 820 261
imp 821 92
all 822
imp 823 92
+ 266 818
= 130 825
imp 826 92
all 827
imp 828 92
imp 829 92
imp 824 830
imp 831 92
imp 254 832
imp 743 833
all 834
all 835
imp 739 92
imp 836 837
imp 838 92
imp 839 92
imp 235 840
imp 841 92
imp 842 92
all 843
imp 844 92
imp 845 92
all 846
imp 847 92
s 572
= 172 849
imp 850 92
all 851
imp 852 92
imp 853 833
all 854
all 855
* 115 255
s 857
+ 858 0
s 621
* 860 8
s 861
= 859 862
imp 863 92
all 864
imp 865 92
* 0 862
+ 867 857
= 20 868
imp 869 92
all 870
imp 871 92
imp 872 92
imp 866 873
imp 874 92
imp 875 92
imp 856 876
imp 877 92
imp 878 92
imp 235 879
imp 880 92
imp 881 92
all 882
imp 883 92
imp 884 92
all 885
imp 886 92
imp 848 887
all 888
all 889
all 890
imp 848 92
all 892
imp 893 92
all 894
all 895
imp 189 92
imp 897 207
all 898
all 899
= 220 115
imp 901 92
all 902
imp 903 92
= 116 54
imp 905 92
all 906
imp 907 92
imp 908 194
= 8 1
imp 910 194
* 8 750
s 912
+ 913 0
= 914 261
imp 915 92
all 916
imp 917 92
+ 266 912
= 130 919
imp 920 92
all 921
imp 922 92
imp 923 92
imp 918 924
imp 925 92
imp 254 926
imp 743 927
all 928
all 929
imp 930 837
imp 931 92
imp 932 92
imp 235 933
imp 934 92
imp 935 92
all 936
imp 937 92
imp 938 92
all 939
imp 940 92
* 8 130
= 725 942
imp 943 92
all 944
imp 945 92
imp 946 92
imp 340 947
imp 948 92
imp 949 92
imp 941 950
imp 951 92
imp 952 92
all 953
imp 954 92
imp 301 955
imp 904 956
imp 957 92
imp 911 958
imp 959 92
imp 960 92
imp 909 961
imp 962 92
imp 963 955
imp 301 964
imp 904 965
all 966
all 967
all 968
= 73 8
imp 970 92
all 971
imp 972 92
imp 195 111
imp 973 974
all 975
all 976
* 8 572
s 978
+ 979 0
= 980 261
imp 981 92
all 982
imp 983 92
+ 266 978
= 130 985
imp 986 92
all 987
imp 988 92
imp 989 92
imp 984 990
imp 991 92
imp 254 992
imp 239 993
all 994
all 995
= 725 222
imp 997 92
all 998
imp 999 92
+ 227 115
= 20 1001
imp 1002 92
all 1003
imp 1004 92
imp 1005 92
imp 1000 1006
imp 1007 92
imp 1008 92
imp 996 1009
imp 1010 92
imp 1011 92
imp 235 1012
imp 1013 92
imp 1014 92
all 1015
imp 1016 92
imp 1017 92
all 1018
imp 1019 92
= 0 54
imp 1020 1021
all 1022
all 1023
= 725 862
imp 1025 92
all 1026
imp 1027 92
+ 867 115
= 20 1029
imp 1030 92
all 1031
imp 1032 92
imp 1033 92
imp 1028 1034
imp 1035 92
imp 1036 92
imp 856 1037
imp 1038 92
imp 1039 92
imp 235 1040
imp 1041 92
imp 1042 92
all 1043
imp 1044 92
imp 1045 92
all 1046
imp 1047 92
= 172 579
imp 1049 92
all 1050
imp 1051 92
imp 1052 927
all 1053
all 1054
* 623 8
s 1056
= 725 1057
imp 1058 92
all 1059
imp 1060 92
* 0 1057
+ 1062 115
= 20 1063
imp 1064 92
all 1065
imp 1066 92
imp 1067 92
imp 1061 1068
imp 1069 92
imp 1070 92
imp 1055 1071
imp 1072 92
imp 1073 92
imp 235 1074
imp 1075 92
imp 1076 92
all 1077
imp 1078 92
imp 1079 92
all 1080
imp 1081 92
* 0 115
= 8 1083
imp 1084 92
imp 1082 1085
imp 1086 92
imp 1087 92
all 1088
imp 1089 92
imp 1048 1090
all 1091
all 1092
all 1093
= 622 1057
imp 1095 92
all 1096
imp 1097 92
+ 1062 130
= 20 1099
imp 1100 92
all 1101
imp 1102 92
imp 1103 92
imp 1098 1104
imp 1105 92
imp 1106 92
imp 1055 1107
imp 1108 92
imp 1109 92
imp 235 1110
imp 1111 92
imp 1112 92
all 1113
imp 1114 92
imp 1115 92
all 1116
imp 1117 92
imp 1082 107
imp 1118 1119
all 1120
all 1121
all 1122
all 1123
* 8 783
s 1125
+ 1126 0
= 1127 261
imp 1128 92
all 1129
imp 1130 92
+ 266 1125
= 130 1132
imp 1133 92
all 1134
imp 1135 92
imp 1136 92
imp 1131 1137
imp 1138 92
imp 254 1139
imp 743 1140
all 1141
all 1142
imp 1143 837
imp 1144 92
imp 1145 92
imp 235 1146
imp 1147 92
imp 1148 92
all 1149
imp 1150 92
imp 1151 92
all 1152
imp 1153 92
+ 750 572
= 172 1155
imp 1156 92
all 1157
imp 1158 92
imp 1159 1140
all 1160
all 1161
* 255 115
s 1163
+ 1164 0
+ 572 130
s 1166
* 1167 8
s 1168
= 1165 1169
imp 1170 92
all 1171
imp 1172 92
* 0 1169
+ 1174 1163
= 20 1175
imp 1176 92
all 1177
imp 1178 92
imp 1179 92
imp 1173 1180
imp 1181 92
imp 1182 92
imp 1162 1183
imp 1184 92
imp 1185 92
imp 235 1186
imp 1187 92
imp 1188 92
all 1189
imp 1190 92
imp 1191 92
all 1192
imp 1193 92
imp 1154 1194
all 1195
all 1196
imp 848 1197
all 1198
all 1199
all 1200
= 172 750
imp 1202 92
all 1203
imp 1204 92
imp 1205 1140
all 1206
all 1207
* 849 8
s 1209
= 622 1210
imp 1211 92
all 1212
imp 1213 92
* 0 1210
+ 1215 130
= 20 1216
imp 1217 92
all 1218
imp 1219 92
imp 1220 92
imp 1214 1221
imp 1222 92
imp 1223 92
imp 1208 1224
imp 1225 92
imp 1226 92
imp 235 1227
imp 1228 92
imp 1229 92
all 1230
imp 1231 92
imp 1232 92
all 1233
imp 1234 92
imp 1052 1140
all 1236
all 1237
imp 1238 1071
imp 1239 92
imp 1240 92
imp 235 1241
imp 1242 92
imp 1243 92
all 1244
imp 1245 92
imp 1246 92
all 1247
imp 1248 92
imp 1249 973
imp 1235 1250
imp 135 1251
all 1252
all 1253
all 1254
all 1255
all 1256
imp 848 305
all 1258
all 1259
imp 305 1260
all 1261
= 292 255
imp 1263 92
all 1264
imp 1265 92
imp 1249 111
imp 1235 1267
imp 135 1268
imp 1266 1269
all 1270
all 1271
all 1272
all 1273
all 1274
= 220 255
imp 1276 92
all 1277
imp 1278 92
+ 255 0
= 1280 54
imp 1281 92
all 1282
imp 1283 92
= 20 1
imp 1284 1285
= 115 1
imp 1287 1285
v n10
* 8 1289
s 1290
+ 1291 0
= 1292 261
imp 1293 92
all 1294
imp 1295 92
+ 266 1290
= 130 1297
imp 1298 92
all 1299
imp 1300 92
imp 1301 92
imp 1296 1302
imp 1303 92
imp 254 1304
imp 1205 1305
all 1306
all 1307
= 725 1210
imp 1309 92
all 1310
imp 1311 92
+ 1215 115
= 20 1313
imp 1314 92
all 1315
imp 1316 92
imp 1317 92
imp 1312 1318
imp 1319 92
imp 1320 92
imp 1308 1321
imp 1322 92
imp 1323 92
imp 235 1324
imp 1325 92
imp 1326 92
all 1327
imp 1328 92
imp 1329 92
all 1330
imp 1331 92
= 11 255
imp 1333 92
all 1334
imp 1335 92
+ 623 0
= 1337 978
imp 1338 92
all 1339
imp 1340 92
imp 1341 92
imp 1336 1342
imp 1343 92
imp 1344 92
imp 1332 1345
imp 1346 92
imp 1347 92
all 1348
imp 1349 92
imp 420 1350
imp 1279 1351
imp 1352 92
imp 1288 1353
imp 1354 92
imp 1355 92
imp 1286 1356
imp 1357 92
= 725 20
imp 1359 92
all 1360
imp 1361 92
= 622 8
imp 1363 92
all 1364
imp 1365 92
imp 1154 1366
imp 1362 1367
imp 1358 1368
imp 420 1369
imp 1279 1370
all 1371
all 1372
all 1373
all 1374
all 1375
imp 424 435
imp 1154 1377
imp 1358 1378
imp 1279 1379
all 1380
all 1381
all 1382
all 1383
all 1384
imp 1238 1107
imp 1386 92
imp 1387 92
imp 235 1388
imp 1389 92
imp 1390 92
all 1391
imp 1392 92
imp 1393 92
all 1394
imp 1395 92
imp 1082 111
imp 1396 1397
all 1398
all 1399
all 1400
imp 111 1401
all 1402
all 1403
imp 1154 424
imp 435 1405
imp 1358 1406
imp 420 1407
imp 1279 1408
all 1409
all 1410
all 1411
all 1412
all 1413
= 11 1
imp 1415 92
all 1416
imp 1417 92
imp 1418 194
all 1419
imp 963 194
imp 908 1421
all 1422
all 1423
all 1424
all 1408
all 1426
all 1427
all 1428
all 1429
= 28 54
imp 1431 92
all 1432
imp 1433 92
imp 1434 194
= 1 1
imp 1436 194
= 220 20
imp 1438 92
all 1439
imp 1440 92
= 292 1
imp 1442 92
all 1443
imp 1444 92
* 8 115
= 292 1446
imp 1447 92
all 1448
imp 1449 92
imp 1450 92
imp 1418 1451
imp 1452 92
imp 1453 92
imp 848 1454
imp 1455 92
imp 1456 92
all 1457
imp 1458 92
imp 1445 1459
imp 1441 1460
imp 1461 92
imp 1437 1462
imp 1463 92
imp 1464 92
imp 1435 1465
imp 1466 92
imp 1467 194
all 1468
all 1469
= 220 130
imp 1471 92
all 1472
imp 1473 92
= 131 255
imp 1475 92
all 1476
imp 1477 92
imp 1284 910
imp 1285 910
imp 1052 1305
all 1481
all 1482
imp 1483 1071
imp 1484 92
imp 1485 92
imp 235 1486
imp 1487 92
imp 1488 92
all 1489
imp 1490 92
imp 1491 92
all 1492
imp 1493 92
= 622 978
imp 1495 92
all 1496
imp 1497 92
imp 1498 92
imp 424 1499
imp 1500 92
imp 1501 92
imp 1494 1502
imp 1503 92
imp 1504 92
all 1505
imp 1506 92
imp 553 1507
imp 1279 1508
imp 1509 92
imp 1480 1510
imp 1511 92
imp 1512 92
imp 1479 1513
imp 1514 92
= 131 54
imp 1516 92
all 1517
imp 1518 92
imp 1519 194
imp 1285 194
= 622 256
imp 1522 92
all 1523
imp 1524 92
imp 1525 92
imp 424 1526
imp 1527 92
imp 1528 92
imp 1154 1529
imp 1530 92
imp 1531 92
all 1532
imp 1533 92
imp 553 1534
imp 1474 1535
imp 1536 92
imp 1521 1537
imp 1538 92
imp 1539 92
imp 1520 1540
imp 1541 92
imp 1542 111
imp 1515 1543
imp 1478 1544
imp 1474 1545
all 1546
all 1547
all 1548
all 1549
all 1550
all 1544
all 1552
imp 435 1553
imp 1441 1554
all 1555
all 1556
all 1557
= 115 8
= 20 0
+ 115 20
= 1561 11
imp 1560 1562
imp 1559 1563
all 1564
all 1565
all 1566
all 1567
= 196 292
all 1569
* 1 20
+ 1571 0
= 8 1572
imp 107 1573
all 1574
all 1575
all 1576
+ 572 255
= 1578 20
+ 130 115
= 1580 8
* 572 0
+ 1582 130
* 255 0
+ 1584 115
+ 1583 1585
+ 73 8
= 1586 1587
imp 1581 1588
imp 1579 1589
all 1590
all 1591
all 1592
all 1593
all 1594
all 1595
all 1596
imp 1519 910
imp 1249 1529
imp 1599 92
imp 1600 92
all 1601
imp 1602 92
imp 553 1603
imp 1474 1604
imp 1605 92
imp 1480 1606
imp 1607 92
imp 1608 92
imp 1598 1609
imp 1610 92
imp 1284 194
imp 743 1305
all 1613
all 1614
imp 1615 837
imp 1616 92
imp 1617 92
imp 235 1618
imp 1619 92
imp 1620 92
all 1621
imp 1622 92
imp 1623 92
all 1624
imp 1625 92
imp 1626 1502
imp 1627 92
imp 1628 92
all 1629
imp 1630 92
imp 553 1631
imp 1279 1632
imp 1633 92
imp 1521 1634
imp 1635 92
imp 1636 92
imp 1612 1637
imp 1638 92
imp 1639 111
imp 1611 1640
all 1641
all 1642
imp 120 1643
imp 904 1644
hyp
spec 1557 0 1646
spec 1556 8 1647
spec 1645 20 1648
imp 1434 92
imp 348 483
spec 619 8 1646
spec 1651 54 1652
+ 20 54
s 1654
+ 1655 0
= 1656 1654
imp 1657 92
all 1658
imp 1659 92
+ 8 54
spec 184 1661 1646
+ 219 20
+ 1663 0
= 1664 1654
imp 1665 92
all 1666
imp 1667 92
= 1656 1663
imp 1669 92
all 1670
imp 1671 92
+ 115 54
s 1673
+ 1674 0
+ 219 115
= 1675 1676
imp 1677 92
all 1678
imp 1679 92
+ 1676 0
= 1681 8
imp 1682 92
all 1683
imp 1684 92
= 1675 8
imp 1686 92
all 1687
imp 1688 92
imp 1685 1689
imp 1680 1690
+ 130 54
s 1692
+ 1693 0
= 1694 20
imp 1695 92
all 1696
imp 1697 92
= 1694 8
imp 1699 92
all 1700
imp 1701 92
imp 111 1702
imp 1698 1703
all 1704
+ 219 8
s 1661
spec 128 1707 1646
spec 1705 1706 1708
spec 1691 1661 1709
+ 1707 1
= 1711 1706
spec 1670 1 1646
+ 1655 1
= 1714 0
+ 1571 219
+ 221 1716
+ 51 1717
= 0 1663
= 1663 0
* 1 8
+ 1721 1716
+ 51 1722
+ 1571 1
+ 221 1724
+ 51 1725
+ 1723 1726
+ 1722 1725
= 1728 1717
+ 1 1
= 1730 1
* 1 115
+ 1732 219
+ 1571 1733
* 54 20
+ 1732 1
+ 1735 1736
+ 1734 1737
+ 1735 1733
= 1738 1739
+ 51 1734
+ 51 1737
+ 1741 1742
+ 51 1739
= 1743 1744
imp 1740 1745
imp 1731 1746
* 1 130
+ 1748 219
+ 1732 1749
* 54 115
+ 1748 1
+ 1751 1752
+ 1750 1753
= 1754 8
+ 51 1750
+ 51 1753
+ 1756 1757
+ 51 8
= 1758 1759
imp 1755 1760
imp 1731 1761
all 1762
= 1730 20
* 1 255
+ 1765 219
+ 1748 1766
* 54 130
+ 1765 1
+ 1768 1769
+ 1767 1770
= 1771 8
+ 51 1767
+ 51 1770
+ 1773 1774
= 1775 1587
imp 1772 1776
imp 1764 1777
all 1778
all 1779
* 1 572
+ 1781 219
+ 1765 1782
+ 1783 115
= 1784 8
+ 51 1783
+ 51 115
+ 1786 1787
= 1788 1587
imp 1785 1789
imp 1764 1790
all 1791
all 1792
all 1793
+ 51 130
+ 1795 1787
= 1796 1587
imp 1581 1797
imp 1764 1798
all 1799
all 1800
all 1801
all 1802
+ 1 255
= 1804 20
+ 1795 1585
= 1806 1587
imp 1581 1807
imp 1805 1808
all 1809
all 1810
all 1811
all 1812
all 1813
spec 1596 1 1646
spec 1814 1 1815
spec 1803 1722 1816
spec 1794 1725 1817
spec 1780 1 1818
spec 1763 1717 1819
spec 1747 0 1820
spec 3 1 1646
mp 1731 1821 1822
+ 1716 1724
= 1824 1716
+ 1 54
= 1826 54
+ 1733 1736
= 1828 1733
+ 51 1733
+ 58 1736
+ 1830 1831
+ 58 1733
= 1832 1833
imp 1829 1834
imp 1827 1835
+ 1749 1752
= 1837 8
+ 51 1749
+ 58 1752
+ 1839 1840
+ 58 8
= 1841 1842
imp 1838 1843
imp 1827 1844
all 1845
= 1826 20
+ 1766 1769
= 1848 8
+ 51 1766
+ 58 1769
+ 1850 1851
= 1852 1587
imp 1849 1853
imp 1847 1854
all 1855
all 1856
+ 1782 115
= 1858 8
+ 51 1782
+ 58 115
+ 1860 1861
= 1862 1587
imp 1859 1863
imp 1847 1864
all 1865
all 1866
all 1867
+ 1795 1861
= 1869 1587
imp 1581 1870
imp 1847 1871
all 1872
all 1873
all 1874
all 1875
spec 1814 54 1815
spec 1876 1716 1877
spec 1868 1724 1878
spec 1857 54 1879
spec 1846 1716 1880
spec 1836 8 1881
spec 6 54 1646
mp 1827 1882 1883
+ 219 1
= 1885 219
+ 51 219
+ 51 1
+ 1887 1888
= 1889 1887
imp 1886 1890
imp 1731 1891
= 1885 8
= 1889 1759
imp 1893 1894
imp 1731 1895
all 1896
= 1889 1587
imp 1893 1898
imp 1764 1899
all 1900
all 1901
= 1676 8
+ 1887 1787
= 1904 1587
imp 1903 1905
imp 1764 1906
all 1907
all 1908
all 1909
spec 1803 219 1816
spec 1910 1 1911
spec 1902 1 1912
spec 1897 219 1913
spec 1892 20 1914
mp 1731 1915 1822
spec 3 219 1646
mp 1886 1916 1917
mp 1825 1884 1918
mp 1729 1823 1919
= 8 1726
= 219 1723
+ 1721 1734
= 219 1923
+ 1923 0
= 1663 1925
imp 1560 1926
imp 1924 1927
= 219 8
= 115 0
= 1676 11
imp 1930 1931
imp 1929 1932
all 1933
= 1663 11
imp 1560 1935
imp 1929 1936
all 1937
all 1938
spec 1567 219 1646
spec 1939 8 1940
spec 1934 1723 1941
spec 1928 1726 1942
= 219 0
+ 54 54
= 1945 0
+ 1571 54
+ 1721 1947
+ 51 1948
+ 1949 1949
+ 1948 1948
= 1951 1722
+ 1732 54
+ 1571 1953
+ 1954 1954
= 1955 1734
+ 51 1954
+ 1957 1957
= 1958 1741
imp 1956 1959
imp 1731 1960
+ 1748 54
+ 1732 1962
+ 1963 1963
= 1964 8
+ 51 1963
+ 1966 1966
= 1967 1759
imp 1965 1968
imp 1731 1969
all 1970
+ 1765 54
+ 1748 1972
+ 1973 1973
= 1974 8
+ 51 1973
+ 1976 1976
= 1977 1587
imp 1975 1978
imp 1764 1979
all 1980
all 1981
+ 1781 54
+ 1765 1983
+ 1984 115
= 1985 8
+ 51 1984
+ 1987 1787
= 1988 1587
imp 1986 1989
imp 1764 1990
all 1991
all 1992
all 1993
spec 1803 1948 1816
spec 1994 1948 1995
spec 1982 1 1996
spec 1971 1722 1997
spec 1961 0 1998
mp 1731 1999 1822
+ 1947 1947
= 2001 1716
+ 1953 1953
= 2003 1733
+ 51 1953
+ 2005 2005
= 2006 1830
imp 2004 2007
imp 1731 2008
+ 1962 1962
= 2010 8
+ 51 1962
+ 2012 2012
= 2013 1759
imp 2011 2014
imp 1731 2015
all 2016
+ 1972 1972
= 2018 8
+ 51 1972
+ 2020 2020
= 2021 1587
imp 2019 2022
imp 1764 2023
all 2024
all 2025
+ 1983 115
= 2027 8
+ 51 1983
+ 2029 1787
= 2030 1587
imp 2028 2031
imp 1764 2032
all 2033
all 2034
all 2035
spec 1803 1947 1816
spec 2036 1947 2037
spec 2026 1 2038
spec 2017 1716 2039
spec 2009 8 2040
mp 1731 2041 1822
= 1945 219
+ 51 54
+ 2044 2044
= 2045 1887
imp 2043 2046
imp 1731 2047
= 1945 8
= 2045 1759
imp 2049 2050
imp 1731 2051
all 2052
= 2045 1587
imp 2049 2054
imp 1764 2055
all 2056
all 2057
+ 54 115
= 2059 8
+ 2044 1787
= 2061 1587
imp 2060 2062
imp 1764 2063
all 2064
all 2065
all 2066
spec 1803 54 1816
spec 2067 54 2068
spec 2058 1 2069
spec 2053 219 2070
spec 2048 20 2071
mp 1731 2072 1822
+ 54 1
s 2074
= 2075 196
spec 3 54 1646
refl 2075
law 2078
subst 2076 2074 54 2077 2079
addS 54 1
law 2081
subst 1946 2075 219 2080 2082
mp 2043 2073 2083
mp 2002 2042 2084
mp 1952 2000 2085
= 54 1949
+ 1721 1954
= 54 2088
= 54 0
+ 2088 0
= 1945 2091
imp 2090 2092
imp 2089 2093
= 54 8
= 1945 11
imp 2090 2096
imp 2095 2097
all 2098
+ 54 20
= 2100 11
imp 1560 2101
imp 2095 2102
all 2103
all 2104
spec 1567 54 1646
spec 2105 54 2106
spec 2099 1949 2107
spec 2094 1949 2108
= 54 1948
+ 1721 0
= 54 2111
imp 2090 2112
spec 1576 0 1646
spec 1575 54 2114
spec 2113 1948 2115
= 54 1947
= 54 1572
imp 2090 2118
+ 1732 0
= 8 2120
imp 107 2121
all 2122
spec 1576 8 1646
spec 2123 54 2124
spec 2119 1947 2125
= 54 54
= 54 2120
imp 2090 2128
+ 1748 0
= 8 2130
imp 107 2131
all 2132
spec 1576 20 1646
spec 2133 54 2134
spec 2129 54 2135
refl 54
law 2137
mp 2127 2136 2138
mp 2117 2126 2139
mp 2110 2116 2140
mp 2087 2109 2141
mp 2087 2142 2141
subst 1946 1950 1723 2086 2143
spec 1569 54 1646
subst 1944 1945 1723 2144 2145
mp 1922 1943 2146
+ 1721 1737
= 0 2148
= 2148 0
+ 1 8
spec 6 8 1646
+ 1 1725
+ 1 1737
= 2154 5
= 1737 0
+ 8 1
add0 8
law 2158
+ 8 1724
+ 20 1736
= 2161 28
= 1736 0
add0 1
law 2164
= 1736 2
spec 52 20 1646
refl 1724
law 2168
subst 2166 1571 1 2167 2169
subst 2163 1730 1 2165 2170
refl 2160
law 2172
subst 2162 1724 1 2171 2173
+ 0 1736
= 1737 2175
spec 59 8 1646
refl 1725
law 2178
subst 2176 221 8 2177 2179
subst 2156 2160 2157 2174 2180
subst 2156 2157 8 2159 2181
refl 2153
law 2183
subst 2155 1725 8 2182 2184
+ 0 1737
= 2148 2186
spec 52 0 1646
refl 1726
law 2189
subst 2187 51 1 2188 2190
subst 2150 2153 2151 2185 2191
subst 2150 2151 8 2152 2192
subst 2149 1726 8 2193 2190
mp 1921 2147 2194
subst 1720 1727 1718 1920 2195
refl 1706
law 2197
subst 1719 1706 1718 2196 2198
+ 1721 1724
+ 51 2200
+ 1718 2201
+ 1717 2200
= 2203 1717
+ 1571 1736
+ 1739 2205
= 2206 1739
+ 51 2205
+ 1744 2208
= 2209 1744
imp 2207 2210
imp 1731 2211
+ 1751 1749
+ 1732 1752
+ 2213 2214
= 2215 8
+ 51 2213
+ 51 2214
+ 2217 2218
= 2219 1759
imp 2216 2220
imp 1731 2221
all 2222
+ 1768 1766
+ 1748 1769
+ 2224 2225
= 2226 8
+ 51 2224
+ 51 2225
+ 2228 2229
= 2230 1587
imp 2227 2231
imp 1764 2232
all 2233
all 2234
* 54 255
+ 2236 1782
+ 2237 115
= 2238 8
+ 51 2237
+ 2240 1787
= 2241 1587
imp 2239 2242
imp 1764 2243
all 2244
all 2245
all 2246
spec 1803 1717 1816
spec 2247 2200 2248
spec 2235 1 2249
spec 2223 1717 2250
spec 2212 0 2251
mp 1731 2252 1822
= 2074 54
+ 51 1736
+ 1833 2255
= 2256 1833
imp 1829 2257
imp 2254 2258
+ 58 1749
+ 51 1752
+ 2260 2261
= 2262 1842
imp 1838 2263
imp 2254 2264
all 2265
= 2074 20
+ 58 1766
+ 51 1769
+ 2268 2269
= 2270 1587
imp 1849 2271
imp 2267 2272
all 2273
all 2274
+ 58 1782
+ 2276 1787
= 2277 1587
imp 1859 2278
imp 2267 2279
all 2280
all 2281
all 2282
+ 58 130
+ 2284 1787
= 2285 1587
imp 1581 2286
imp 2267 2287
all 2288
all 2289
all 2290
all 2291
+ 54 255
= 2293 20
+ 2284 1585
= 2295 1587
imp 1581 2296
imp 2294 2297
all 2298
all 2299
all 2300
all 2301
all 2302
spec 1596 54 1646
spec 2303 1 2304
spec 2292 1716 2305
spec 2283 1724 2306
spec 2275 54 2307
spec 2266 1716 2308
spec 2259 8 2309
mp 2254 2310 2077
mp 1825 2311 1918
mp 2204 2253 2312
= 1 2201
= 1707 1718
+ 1721 1739
= 1655 2316
= 1 0
+ 2316 0
= 1714 2319
imp 2318 2320
imp 2317 2321
= 1674 8
+ 1674 1
= 2324 11
imp 2318 2325
imp 2323 2326
all 2327
= 1693 8
+ 1693 20
= 2330 11
imp 1560 2331
imp 2329 2332
all 2333
all 2334
spec 1567 1707 1646
spec 2335 1 2336
spec 2328 1718 2337
spec 2322 2201 2338
= 1655 0
+ 54 1661
+ 54 1654
= 2342 0
+ 221 1947
+ 51 2344
+ 1949 2345
+ 1948 2344
= 2347 1717
+ 1735 1953
+ 1954 2349
= 2350 1739
+ 51 2349
+ 1957 2352
= 2353 1744
imp 2351 2354
imp 1731 2355
+ 1751 1962
+ 1963 2357
= 2358 8
+ 51 2357
+ 1966 2360
= 2361 1759
imp 2359 2362
imp 1731 2363
all 2364
+ 1768 1972
+ 1973 2366
= 2367 8
+ 51 2366
+ 1976 2369
= 2370 1587
imp 2368 2371
imp 1764 2372
all 2373
all 2374
spec 1994 2344 1995
spec 2375 1 2376
spec 2365 1717 2377
spec 2356 0 2378
mp 1731 2379 1822
+ 58 1953
+ 2005 2381
= 2382 1833
imp 2004 2383
imp 1827 2384
+ 58 1962
+ 2012 2386
= 2387 1842
imp 2011 2388
imp 1827 2389
all 2390
+ 58 1972
+ 2020 2392
= 2393 1587
imp 2019 2394
imp 1847 2395
all 2396
all 2397
+ 2029 1861
= 2399 1587
imp 2028 2400
imp 1847 2401
all 2402
all 2403
all 2404
spec 1876 1947 1877
spec 2405 1947 2406
spec 2398 54 2407
spec 2391 1716 2408
spec 2385 8 2409
mp 1827 2410 1883
mp 2002 2411 2084
mp 2348 2380 2412
= 1661 2345
= 1654 0
= 2342 2091
imp 2415 2416
imp 2089 2417
= 1673 0
+ 54 1673
= 2420 11
imp 2419 2421
imp 2095 2422
all 2423
spec 2105 1661 2106
spec 2424 1949 2425
spec 2418 2345 2426
mp 2087 2427 2141
+ 1726 1949
+ 1725 1948
= 2430 2344
+ 1737 1954
= 2432 2349
+ 1742 1957
= 2434 2352
imp 2433 2435
imp 1731 2436
+ 1753 1963
= 2438 8
+ 1757 1966
= 2440 1759
imp 2439 2441
imp 1731 2442
all 2443
+ 1770 1973
= 2445 8
+ 1774 1976
= 2447 1587
imp 2446 2448
imp 1764 2449
all 2450
all 2451
+ 1781 1
+ 2236 2453
+ 2454 115
= 2455 8
+ 51 2454
+ 2457 1787
= 2458 1587
imp 2456 2459
imp 1764 2460
all 2461
all 2462
all 2463
spec 1803 1725 1816
spec 2464 1948 2465
spec 2452 1 2466
spec 2444 2344 2467
spec 2437 0 2468
mp 1731 2469 1822
+ 1724 1947
= 2471 1947
+ 1736 1953
= 2473 1953
+ 1831 2005
= 2475 2381
imp 2474 2476
imp 2254 2477
+ 1752 1962
= 2479 8
+ 1840 2012
= 2481 1842
imp 2480 2482
imp 2254 2483
all 2484
+ 1769 1972
= 2486 8
+ 1851 2020
= 2488 1587
imp 2487 2489
imp 2267 2490
all 2491
all 2492
+ 2453 115
= 2494 8
+ 58 2453
+ 2496 1787
= 2497 1587
imp 2495 2498
imp 2267 2499
all 2500
all 2501
all 2502
spec 2292 1724 2305
spec 2503 1947 2504
spec 2493 54 2505
spec 2485 1947 2506
spec 2478 8 2507
mp 2254 2508 2077
+ 1888 2044
= 2510 2044
imp 1827 2511
imp 1731 2512
= 1826 8
= 2510 1759
imp 2514 2515
imp 1731 2516
all 2517
= 2510 1587
imp 2514 2519
imp 1764 2520
all 2521
all 2522
+ 1 115
= 2524 8
+ 1888 1787
= 2526 1587
imp 2525 2527
imp 1764 2528
all 2529
all 2530
all 2531
spec 1803 1 1816
spec 2532 54 2533
spec 2523 1 2534
spec 2518 54 2535
spec 2513 20 2536
mp 1731 2537 1822
mp 1827 2538 1883
mp 2472 2509 2539
mp 2431 2470 2540
= 20 2148
+ 2148 0
= 1654 2543
imp 2090 2544
imp 2542 2545
= 1673 11
imp 2090 2547
imp 1559 2548
all 2549
= 130 8
= 136 11
imp 1560 2552
imp 2551 2553
all 2554
all 2555
spec 1567 8 1646
spec 2556 54 2557
spec 2550 1726 2558
spec 2546 1949 2559
mp 1921 2560 2194
mp 2087 2561 2141
subst 2415 2429 2345 2541 2562
mp 2414 2428 2563
subst 2343 2346 1718 2413 2564
spec 1569 1661 1646
subst 2340 2341 1718 2565 2566
mp 2315 2339 2567
= 1 2200
= 1 2111
imp 2318 2570
spec 1575 1 2114
spec 2571 2200 2572
= 1 1724
= 1 1572
imp 2318 2575
spec 2123 1 2124
spec 2576 1724 2577
= 1 2120
imp 2318 2579
spec 2133 1 2134
spec 2580 1 2581
refl 1
law 2583
mp 1436 2582 2584
mp 2574 2578 2585
mp 2569 2573 2586
mp 2314 2568 2587
subst 1715 2202 1718 2313 2588
subst 1715 1718 1706 2199 2589
mp 1712 1713 2590
intro 2591
mp 1672 1710 2592
= 1681 138
imp 2594 92
all 2595
imp 2596 92
imp 124 2597
imp 904 2598
+ 130 8
= 1664 2600
imp 2601 92
all 2602
imp 2603 92
imp 111 2604
imp 1474 2605
all 2606
= 1664 138
imp 2608 92
all 2609
imp 2610 92
imp 111 2611
imp 904 2612
all 2613
all 2614
spec 147 219 1646
spec 2615 8 2616
spec 2607 8 2617
spec 2599 54 2618
mp 1441 2619 1646
mp 1434 2620 1646
mp 1668 2593 2621
mp 1660 1662 2622
intro 2623
mp 1650 1653 2624
mp 1441 1649 2625
mp 111 2626 1646
intro 2627
intro 2628
intro 2629
gen 2630
gen 2631
gen 2632
intro 2633
* 579 8
+ 2635 255
* 572 8
+ 2637 130
+ 2636 2638
= 2639 0
* 1578 0
+ 2641 1580
+ 579 572
* 2643 8
+ 255 130
+ 2644 2645
= 2646 0
+ 73 1580
+ 151 2645
+ 151 0
= 2649 2650
refl 2648
law 2652
subst 2651 1580 8 1646 2653
+ 67 2645
= 2646 2655
refl 2642
law 2657
subst 2656 1578 20 1646 2658
subst 2647 2648 1587 2654 2659
* 0 255
* 0 572
+ 115 130
+ 2662 2663
+ 2661 2664
= 0 2646
+ 2661 2662
+ 2667 2663
+ 978 818
+ 2669 0
+ 818 0
+ 978 2671
= 2670 2672
* 20 579
+ 2674 8
+ 2675 0
+ 2674 11
= 2676 2677
all 2678
spec 26 2661 1646
spec 2679 2662 2680
spec 2673 2663 2681
+ 2667 1580
+ 2669 2645
= 2684 2670
+ 0 255
= 1280 2686
spec 18 130 1646
spec 2687 115 2688
refl 2683
law 2690
subst 2685 1580 2663 2689 2691
+ 0 2645
= 2646 2693
= 2644 0
+ 255 572
* 2696 0
+ 572 579
* 2698 8
= 2699 0
+ 1584 1582
+ 2637 2635
= 2702 0
+ 2661 1582
+ 978 2635
+ 978 0
= 2705 2706
* 579 0
* 0 579
= 2708 2709
spec 69 572 1646
spec 2710 0 2711
refl 2704
law 2713
subst 2707 1582 2662 2712 2714
+ 0 2635
= 2702 2716
= 1582 2662
spec 69 255 1646
spec 2718 0 2719
refl 2701
law 2721
subst 2717 1584 2661 2720 2722
subst 2703 2704 2667 2715 2723
* 2698 0
+ 1582 2708
= 2725 2726
+ 579 8
* 2728 0
+ 2708 62
= 2729 2730
all 2731
spec 83 255 1646
spec 2732 572 2733
spec 2727 0 2734
subst 2700 2701 2667 2724 2735
= 2644 67
+ 579 0
+ 0 579
= 2738 2739
spec 18 572 1646
spec 2740 255 2741
refl 2641
law 2743
subst 2737 1578 2696 2742 2744
subst 2695 2697 2667 2736 2745
subst 2694 2641 2667 2746 2658
subst 2647 2683 2668 2692 2747
subst 2647 2668 2665 2682 2748
subst 2666 2642 2665 2749 2658
+ 2662 130
+ 2661 115
+ 2751 2752
+ 818 255
+ 978 130
+ 2754 2755
= 2756 0
+ 2661 2663
+ 2662 2758
+ 818 2706
= 2760 2672
* 20 750
+ 2762 11
+ 2762 0
+ 8 2764
= 2763 2765
all 2766
spec 37 2662 1646
spec 2767 2661 2768
spec 2761 2663 2769
+ 130 2752
+ 2662 2771
+ 255 2755
+ 818 2773
= 2774 2671
= 2773 0
+ 2661 1580
+ 978 2645
= 2778 2706
refl 2777
law 2780
subst 2779 1580 2663 2689 2781
+ 255 2706
+ 978 1280
= 2783 2784
+ 572 11
+ 572 0
+ 8 2787
= 2786 2788
all 2789
spec 37 130 1646
spec 2790 2661 2791
spec 2785 115 2792
subst 2776 2777 2758 2782 2793
refl 2772
law 2795
subst 2775 2771 2758 2794 2796
+ 2754 0
+ 818 1280
= 2798 2799
+ 2762 8
+ 2801 0
= 2802 2763
all 2803
spec 26 2662 1646
spec 2804 130 2805
spec 2800 2752 2806
subst 2757 2772 2759 2797 2807
subst 2757 2759 2665 2770 2808
+ 2751 1585
+ 2754 2638
= 2811 2798
+ 0 130
= 2638 2813
refl 1585
law 2815
subst 2814 1584 2661 2720 2816
refl 2810
law 2818
subst 2812 1585 2752 2817 2819
+ 0 2638
= 2639 2821
= 2636 2686
refl 1583
law 2824
subst 2823 1582 2662 2712 2825
refl 1586
law 2827
subst 2822 1583 2751 2826 2828
subst 2640 2810 2753 2820 2829
subst 2640 2753 2665 2809 2830
subst 2640 2665 2642 2750 2831
subst 2640 2642 1587 2660 2832
intro 2833
intro 2834
gen 2835
gen 2836
gen 2837
gen 2838
gen 2839
gen 2840
gen 2841
mp 1597 2634 2842
intro 2843
+ 1732 8
= 0 2845
= 2845 0
spec 6 0 1646
= 2845 16
refl 1572
law 2850
subst 2849 1571 1 2167 2851
subst 2847 5 0 2848 2852
subst 2846 1572 0 2853 2851
subst 1560 0 1572 2854 1646
intro 2855
gen 2856
gen 2857
gen 2858
mp 1577 2844 2859
intro 2860
= 9 0
+ 0 54
spec 18 0 1646
spec 17 54 2864
= 0 1661
= 1661 0
s 2
s 2157
= 2869 196
add0 0
law 2871
refl 2868
law 2873
subst 2870 2 0 2872 2874
addS 0 1
law 2876
subst 2867 2868 196 2875 2877
refl 2863
law 2879
subst 2866 2863 196 2878 2880
subst 2862 2863 292 2865 2881
gen 2882
mp 1570 2861 2883
intro 2884
= 1580 0
+ 8 20
+ 20 115
= 2888 28
refl 2887
law 2890
subst 2889 20 0 1646 2891
+ 0 115
= 1580 2893
refl 1561
law 2895
subst 2894 115 8 1646 2896
subst 2886 2887 11 2892 2897
intro 2898
intro 2899
gen 2900
gen 2901
gen 2902
gen 2903
mp 1568 2885 2904
intro 2905
= 1280 572
imp 2907 92
all 2908
imp 2909 92
= 2787 54
imp 2911 92
all 2912
imp 2913 92
imp 2914 1285
= 220 572
imp 2916 92
all 2917
imp 2918 92
v n11
* 8 2920
s 2921
+ 2922 0
= 2923 261
imp 2924 92
all 2925
imp 2926 92
+ 266 2921
= 130 2928
imp 2929 92
all 2930
imp 2931 92
imp 2932 92
imp 2927 2933
imp 2934 92
imp 254 2935
imp 1205 2936
all 2937
all 2938
imp 2939 1321
imp 2940 92
imp 2941 92
imp 235 2942
imp 2943 92
imp 2944 92
all 2945
imp 2946 92
imp 2947 92
all 2948
imp 2949 92
= 1337 818
imp 2951 92
all 2952
imp 2953 92
imp 2954 92
imp 1336 2955
imp 2956 92
imp 2957 92
imp 2950 2958
imp 2959 92
imp 2960 92
all 2961
imp 2962 92
imp 420 2963
imp 2919 2964
imp 2965 92
imp 1288 2966
imp 2967 92
imp 2968 92
imp 2915 2969
imp 2970 92
imp 1287 194
imp 1626 1345
imp 2973 92
imp 2974 92
all 2975
imp 2976 92
imp 420 2977
imp 1279 2978
imp 2979 92
imp 2972 2980
imp 2981 92
imp 2982 92
imp 1612 2983
imp 2984 92
imp 2985 124
imp 2971 2986
imp 2910 2987
imp 1279 2988
= 2787 579
imp 2990 92
all 2991
imp 2992 92
= 2738 54
imp 2994 92
all 2995
imp 2996 92
imp 2997 910
= 130 1
imp 2999 910
= 220 579
imp 3001 92
all 3002
imp 3003 92
v n12
* 8 3005
s 3006
+ 3007 0
= 3008 261
imp 3009 92
all 3010
imp 3011 92
+ 266 3006
= 130 3013
imp 3014 92
all 3015
imp 3016 92
imp 3017 92
imp 3012 3018
imp 3019 92
imp 254 3020
imp 1052 3021
all 3022
all 3023
imp 3024 1071
imp 3025 92
imp 3026 92
imp 235 3027
imp 3028 92
imp 3029 92
all 3030
imp 3031 92
imp 3032 92
all 3033
imp 3034 92
= 11 572
imp 3036 92
all 3037
imp 3038 92
+ 849 0
= 3040 912
imp 3041 92
all 3042
imp 3043 92
imp 3044 92
imp 3039 3045
imp 3046 92
imp 3047 92
imp 3035 3048
imp 3049 92
imp 3050 92
all 3051
imp 3052 92
imp 1266 3053
imp 3004 3054
imp 3055 92
imp 3000 3056
imp 3057 92
imp 3058 92
imp 2998 3059
imp 3060 92
imp 2914 194
imp 2999 194
imp 743 2936
all 3064
all 3065
imp 3066 837
imp 3067 92
imp 3068 92
imp 235 3069
imp 3070 92
imp 3071 92
all 3072
imp 3073 92
imp 3074 92
all 3075
imp 3076 92
= 3040 818
imp 3078 92
all 3079
imp 3080 92
imp 3081 92
imp 3039 3082
imp 3083 92
imp 3084 92
imp 3077 3085
imp 3086 92
imp 3087 92
all 3088
imp 3089 92
imp 1266 3090
imp 2919 3091
imp 3092 92
imp 3063 3093
imp 3094 92
imp 3095 92
imp 3062 3096
imp 3097 92
imp 3098 111
imp 3061 3099
imp 2993 3100
imp 2919 3101
all 3102
= 2738 750
imp 3104 92
all 3105
imp 3106 92
+ 750 0
= 3108 54
imp 3109 92
all 3110
imp 3111 92
imp 3112 910
= 220 750
imp 3114 92
all 3115
imp 3116 92
v n13
* 8 3118
s 3119
+ 3120 0
= 3121 261
imp 3122 92
all 3123
imp 3124 92
+ 266 3119
= 130 3126
imp 3127 92
all 3128
imp 3129 92
imp 3130 92
imp 3125 3131
imp 3132 92
imp 254 3133
imp 1052 3134
all 3135
all 3136
imp 3137 1071
imp 3138 92
imp 3139 92
imp 235 3140
imp 3141 92
imp 3142 92
all 3143
imp 3144 92
imp 3145 92
all 3146
imp 3147 92
= 622 1125
imp 3149 92
all 3150
imp 3151 92
imp 3152 92
imp 424 3153
imp 3154 92
imp 3155 92
imp 3148 3156
imp 3157 92
imp 3158 92
all 3159
imp 3160 92
imp 553 3161
imp 3117 3162
imp 3163 92
imp 1480 3164
imp 3165 92
imp 3166 92
imp 3113 3167
imp 3168 92
imp 2997 194
imp 743 3021
all 3171
all 3172
imp 3173 837
imp 3174 92
imp 3175 92
imp 235 3176
imp 3177 92
imp 3178 92
all 3179
imp 3180 92
imp 3181 92
all 3182
imp 3183 92
= 622 912
imp 3185 92
all 3186
imp 3187 92
imp 3188 92
imp 424 3189
imp 3190 92
imp 3191 92
imp 3184 3192
imp 3193 92
imp 3194 92
all 3195
imp 3196 92
imp 553 3197
imp 3004 3198
imp 3199 92
imp 1521 3200
imp 3201 92
imp 3202 92
imp 3170 3203
imp 3204 92
imp 3205 111
imp 3169 3206
imp 3107 3207
imp 3004 3208
all 3209
all 3210
= 131 783
imp 3212 92
all 3213
imp 3214 92
+ 783 0
= 3216 54
imp 3217 92
all 3218
imp 3219 92
imp 3220 910
= 220 783
imp 3222 92
all 3223
imp 3224 92
v n14
* 8 3226
s 3227
+ 3228 0
= 3229 261
imp 3230 92
all 3231
imp 3232 92
+ 266 3227
= 130 3234
imp 3235 92
all 3236
imp 3237 92
imp 3238 92
imp 3233 3239
imp 3240 92
imp 254 3241
imp 1052 3242
all 3243
all 3244
imp 3245 1071
imp 3246 92
imp 3247 92
imp 235 3248
imp 3249 92
imp 3250 92
all 3251
imp 3252 92
imp 3253 92
all 3254
imp 3255 92
= 622 1290
imp 3257 92
all 3258
imp 3259 92
imp 3260 92
imp 424 3261
imp 3262 92
imp 3263 92
imp 3256 3264
imp 3265 92
imp 3266 92
all 3267
imp 3268 92
imp 553 3269
imp 3225 3270
imp 3271 92
imp 1480 3272
imp 3273 92
imp 3274 92
imp 3221 3275
imp 3276 92
imp 3277 1543
imp 3215 3278
imp 1474 3279
all 3280
all 3281
all 3282
spec 1550 130 1646
spec 3283 115 3284
spec 3211 20 3285
spec 3103 8 3286
spec 2989 0 3287
mp 1474 3288 1646
mp 1478 3289 1646
mp 1515 3290 1646
mp 1542 3291 1646
intro 3292
intro 3293
gen 3294
gen 3295
intro 3296
intro 3297
gen 3298
gen 3299
gen 3300
mp 1558 2906 3301
intro 3302
imp 1285 92
imp 1249 92
all 3305
imp 1626 92
all 3307
imp 3308 92
spec 895 115 1646
spec 3309 8 3310
imp 2950 92
all 3312
imp 3184 92
all 3314
imp 3315 92
spec 895 255 1646
spec 3316 20 3317
= 28 255
imp 3319 92
all 3320
imp 3321 92
imp 1308 1224
imp 3323 92
imp 3324 92
imp 235 3325
imp 3326 92
imp 3327 92
all 3328
imp 3329 92
imp 3330 92
all 3331
imp 3332 92
imp 2999 1285
imp 2950 3085
imp 3335 92
imp 3336 92
all 3337
imp 3338 92
imp 1266 3339
imp 2919 3340
imp 3341 92
imp 3334 3342
imp 3343 92
imp 3344 92
imp 2915 3345
imp 3346 92
imp 2997 1287
= 255 1
imp 3349 1287
= 292 572
imp 3351 92
all 3352
imp 3353 92
= 172 783
imp 3355 92
all 3356
imp 3357 92
imp 3358 3021
all 3359
all 3360
s 579
* 3362 8
s 3363
= 725 3364
imp 3365 92
all 3366
imp 3367 92
* 0 3364
+ 3369 115
= 20 3370
imp 3371 92
all 3372
imp 3373 92
imp 3374 92
imp 3368 3375
imp 3376 92
imp 3377 92
imp 3361 3378
imp 3379 92
imp 3380 92
imp 235 3381
imp 3382 92
imp 3383 92
all 3384
imp 3385 92
imp 3386 92
all 3387
imp 3388 92
= 11 579
imp 3390 92
all 3391
imp 3392 92
+ 3362 0
= 3394 912
imp 3395 92
all 3396
imp 3397 92
imp 3398 92
imp 3393 3399
imp 3400 92
imp 3401 92
imp 3389 3402
imp 3403 92
imp 3404 92
all 3405
imp 3406 92
imp 3354 3407
imp 3004 3408
imp 3409 92
imp 3350 3410
imp 3411 92
imp 3412 92
imp 3348 3413
imp 3414 92
imp 3358 2936
all 3416
all 3417
imp 3418 3378
imp 3419 92
imp 3420 92
imp 235 3421
imp 3422 92
imp 3423 92
all 3424
imp 3425 92
imp 3426 92
all 3427
imp 3428 92
= 1280 130
imp 3430 92
all 3431
imp 3432 92
imp 3039 3433
imp 3429 3434
imp 3415 3435
imp 3004 3436
imp 3112 2999
= 572 1
imp 3439 2999
= 292 579
imp 3441 92
all 3442
imp 3443 92
= 172 1289
imp 3445 92
all 3446
imp 3447 92
imp 3448 3134
all 3449
all 3450
s 750
* 3452 8
s 3453
= 725 3454
imp 3455 92
all 3456
imp 3457 92
* 0 3454
+ 3459 115
= 20 3460
imp 3461 92
all 3462
imp 3463 92
imp 3464 92
imp 3458 3465
imp 3466 92
imp 3467 92
imp 3451 3468
imp 3469 92
imp 3470 92
imp 235 3471
imp 3472 92
imp 3473 92
all 3474
imp 3475 92
imp 3476 92
all 3477
imp 3478 92
= 11 750
imp 3480 92
all 3481
imp 3482 92
+ 3452 0
= 3484 1125
imp 3485 92
all 3486
imp 3487 92
imp 3488 92
imp 3483 3489
imp 3490 92
imp 3491 92
imp 3479 3492
imp 3493 92
imp 3494 92
all 3495
imp 3496 92
imp 3444 3497
imp 3117 3498
imp 3499 92
imp 3440 3500
imp 3501 92
imp 3502 92
imp 3438 3503
imp 3504 92
imp 3393 3322
imp 3184 3506
imp 3505 3507
imp 3117 3508
all 3509
imp 3220 1285
= 579 1
imp 3512 1285
= 292 750
imp 3514 92
all 3515
imp 3516 92
imp 1205 3242
all 3518
all 3519
imp 3520 1321
imp 3521 92
imp 3522 92
imp 235 3523
imp 3524 92
imp 3525 92
all 3526
imp 3527 92
imp 3528 92
all 3529
imp 3530 92
= 11 783
imp 3532 92
all 3533
imp 3534 92
s 783
+ 3536 0
= 3537 1290
imp 3538 92
all 3539
imp 3540 92
imp 3541 92
imp 3535 3542
imp 3543 92
imp 3544 92
imp 3531 3545
imp 3546 92
imp 3547 92
all 3548
imp 3549 92
imp 3517 3550
imp 3225 3551
imp 3552 92
imp 3513 3553
imp 3554 92
imp 3555 92
imp 3511 3556
imp 3557 92
imp 743 3134
all 3559
all 3560
imp 3561 837
imp 3562 92
imp 3563 92
imp 235 3564
imp 3565 92
imp 3566 92
all 3567
imp 3568 92
imp 3569 92
all 3570
imp 3571 92
imp 3483 435
imp 3572 3573
imp 3558 3574
imp 3225 3575
all 3576
all 3577
= 220 1289
imp 3579 92
all 3580
imp 3581 92
+ 1289 0
= 3583 54
imp 3584 92
all 3585
imp 3586 92
imp 3587 1285
v n15
* 8 3589
s 3590
+ 3591 0
= 3592 261
imp 3593 92
all 3594
imp 3595 92
+ 266 3590
= 130 3597
imp 3598 92
all 3599
imp 3600 92
imp 3601 92
imp 3596 3602
imp 3603 92
imp 254 3604
imp 1205 3605
all 3606
all 3607
imp 3608 1321
imp 3609 92
imp 3610 92
imp 235 3611
imp 3612 92
imp 3613 92
all 3614
imp 3615 92
imp 3616 92
all 3617
imp 3618 92
= 1337 2921
imp 3620 92
all 3621
imp 3622 92
imp 3623 92
imp 1336 3624
imp 3625 92
imp 3626 92
imp 3619 3627
imp 3628 92
imp 3629 92
all 3630
imp 3631 92
imp 420 3632
imp 3582 3633
imp 3634 92
imp 1288 3635
imp 3636 92
imp 3637 92
imp 3588 3638
imp 3639 92
imp 743 3242
all 3641
all 3642
imp 3643 837
imp 3644 92
imp 3645 92
imp 235 3646
imp 3647 92
imp 3648 92
all 3649
imp 3650 92
imp 3651 92
all 3652
imp 3653 92
imp 3654 1377
imp 3640 3655
imp 3582 3656
all 3657
all 3658
all 3659
spec 1384 255 1646
spec 3660 130 3661
spec 3578 20 3662
spec 3510 115 3663
spec 3437 8 3664
mp 2919 3665 1646
mp 3347 3666 1646
mp 3333 3667 1646
= 131 20
imp 3669 92
all 3670
imp 3671 92
imp 111 695
imp 3672 3673
all 3674
spec 128 8 1646
spec 3675 0 3676
spec 126 130 3677
= 1337 3364
imp 3679 92
all 3680
imp 3681 92
+ 3369 255
= 20 3683
imp 3684 92
all 3685
imp 3686 92
imp 3687 92
imp 3682 3688
imp 3689 92
imp 3690 92
imp 3418 3691
imp 3692 92
imp 3693 92
imp 235 3694
imp 3695 92
imp 3696 92
all 3697
imp 3698 92
imp 3699 92
all 3700
imp 3701 92
imp 3389 124
imp 3702 3703
imp 3448 3021
all 3705
all 3706
= 622 3454
imp 3708 92
all 3709
imp 3710 92
+ 3459 130
= 20 3712
imp 3713 92
all 3714
imp 3715 92
imp 3716 92
imp 3711 3717
imp 3718 92
imp 3719 92
imp 3707 3720
imp 3721 92
imp 3722 92
imp 235 3723
imp 3724 92
imp 3725 92
all 3726
imp 3727 92
imp 3728 92
all 3729
imp 3730 92
imp 3479 111
imp 3731 3732
all 3733
imp 3137 1107
imp 3735 92
imp 3736 92
imp 235 3737
imp 3738 92
imp 3739 92
all 3740
imp 3741 92
imp 3742 92
all 3743
imp 3744 92
imp 3256 111
imp 3745 3746
all 3747
all 3748
= 2738 8
imp 3750 92
all 3751
imp 3752 92
imp 3245 1107
imp 3754 92
imp 3755 92
imp 235 3756
imp 3757 92
imp 3758 92
all 3759
imp 3760 92
imp 3761 92
all 3762
imp 3763 92
imp 3764 1397
all 3765
all 3766
all 3767
imp 3753 3768
spec 1403 255 1646
spec 3769 572 3770
mp 2993 3771 1646
spec 3749 115 3772
spec 3734 8 3773
spec 3704 0 3774
mp 3333 3775 1646
mp 2950 3776 1646
mp 111 3678 3777
= 131 130
imp 3779 92
all 3780
imp 3781 92
imp 2999 1287
imp 3389 3048
imp 3784 92
imp 3785 92
all 3786
imp 3787 92
imp 1266 3788
imp 3004 3789
imp 3790 92
imp 3783 3791
imp 3792 92
imp 3793 92
imp 3348 3794
imp 3795 92
imp 3349 2999
= 3394 1125
imp 3798 92
all 3799
imp 3800 92
imp 3801 92
imp 3393 3802
imp 3803 92
imp 3804 92
imp 3479 3805
imp 3806 92
imp 3807 92
all 3808
imp 3809 92
imp 3354 3810
imp 3117 3811
imp 3812 92
imp 3797 3813
imp 3814 92
imp 3815 92
imp 3438 3816
imp 3817 92
= 1280 255
imp 3819 92
all 3820
imp 3821 92
imp 3389 3039
imp 3822 3823
imp 3818 3824
imp 3354 3825
imp 3220 3349
imp 3439 3349
= 172 2920
imp 3829 92
all 3830
imp 3831 92
imp 3832 3242
all 3833
all 3834
* 3536 8
s 3836
= 725 3837
imp 3838 92
all 3839
imp 3840 92
* 0 3837
+ 3842 115
= 20 3843
imp 3844 92
all 3845
imp 3846 92
imp 3847 92
imp 3841 3848
imp 3849 92
imp 3850 92
imp 3835 3851
imp 3852 92
imp 3853 92
imp 235 3854
imp 3855 92
imp 3856 92
all 3857
imp 3858 92
imp 3859 92
all 3860
imp 3861 92
= 3484 1290
imp 3863 92
all 3864
imp 3865 92
imp 3866 92
imp 3483 3867
imp 3868 92
imp 3869 92
imp 3862 3870
imp 3871 92
imp 3872 92
all 3873
imp 3874 92
imp 3444 3875
imp 3225 3876
imp 3877 92
imp 3828 3878
imp 3879 92
imp 3880 92
imp 3827 3881
imp 3882 92
= 28 572
imp 3884 92
all 3885
imp 3886 92
imp 3572 3393
imp 3887 3888
imp 3883 3889
imp 3444 3890
all 3891
= 3537 2921
imp 3893 92
all 3894
imp 3895 92
imp 3896 92
imp 3535 3897
imp 3898 92
imp 3899 92
imp 3619 3900
imp 3901 92
imp 3902 92
all 3903
imp 3904 92
imp 3517 3905
imp 3582 3906
imp 3907 92
imp 3513 3908
imp 3909 92
imp 3910 92
imp 3588 3911
imp 3912 92
imp 3654 3483
imp 435 3914
imp 3913 3915
imp 3517 3916
all 3917
all 3918
+ 2920 0
= 3920 54
imp 3921 92
all 3922
imp 3923 92
imp 3924 1285
= 220 2920
imp 3926 92
all 3927
imp 3928 92
v n16
* 8 3930
s 3931
+ 3932 0
= 3933 261
imp 3934 92
all 3935
imp 3936 92
+ 266 3931
= 130 3938
imp 3939 92
all 3940
imp 3941 92
imp 3942 92
imp 3937 3943
imp 3944 92
imp 254 3945
imp 1205 3946
all 3947
all 3948
imp 3949 1321
imp 3950 92
imp 3951 92
imp 235 3952
imp 3953 92
imp 3954 92
all 3955
imp 3956 92
imp 3957 92
all 3958
imp 3959 92
= 1337 3006
imp 3961 92
all 3962
imp 3963 92
imp 3964 92
imp 1336 3965
imp 3966 92
imp 3967 92
imp 3960 3968
imp 3969 92
imp 3970 92
all 3971
imp 3972 92
imp 420 3973
imp 3929 3974
imp 3975 92
imp 1288 3976
imp 3977 92
imp 3978 92
imp 3925 3979
imp 3980 92
imp 743 3605
all 3982
all 3983
imp 3984 837
imp 3985 92
imp 3986 92
imp 235 3987
imp 3988 92
imp 3989 92
all 3990
imp 3991 92
imp 3992 92
all 3993
imp 3994 92
imp 3995 424
imp 435 3996
imp 3981 3997
imp 420 3998
all 3999
all 4000
all 4001
spec 1429 572 1646
spec 4002 130 4003
spec 3919 115 4004
spec 3892 115 4005
spec 3826 0 4006
= 1 130
imp 4008 92
= 5 255
imp 4010 92
all 4011
imp 4012 92
imp 2318 92
imp 4014 305
imp 100 4015
spec 213 1 1646
spec 4016 130 4017
spec 100 130 1646
mp 4013 4018 4019
subst 194 1 130 1646 2584
mp 2999 1646 4021
intro 4022
mp 4009 4020 4023
mp 1266 4007 4024
mp 3796 4025 1646
spec 95 115 1646
mp 3782 4026 4027
mp 2950 4028 1646
mp 1336 3778 4029
mp 3322 3668 4030
mp 135 1646 4031
intro 4032
gen 4033
mp 3313 3318 4034
intro 4035
dne 4036
mp 120 1646 4037
intro 4038
gen 4039
mp 3306 3311 4040
intro 4041
dne 4042
mp 111 1646 4043
intro 4044
= 0 20
imp 1436 910
= 292 978
imp 4048 92
all 4049
imp 4050 92
imp 4051 92
imp 1418 4052
imp 4053 92
imp 4054 92
imp 1494 4055
imp 4056 92
imp 4057 92
all 4058
imp 4059 92
imp 1445 4060
imp 1279 4061
imp 4062 92
imp 4047 4063
imp 4064 92
imp 4065 92
imp 1479 4066
imp 4067 92
= 292 818
imp 4069 92
all 4070
imp 4071 92
imp 4072 92
imp 1418 4073
imp 4074 92
imp 4075 92
imp 3077 4076
imp 4077 92
imp 4078 92
all 4079
imp 4080 92
imp 1445 4081
imp 2919 4082
imp 4083 92
imp 1437 4084
imp 4085 92
imp 4086 92
imp 3062 4087
imp 4088 92
imp 4089 194
spec 1469 130 1646
spec 4090 8 4091
imp 194 1285
= 172 818
imp 4094 92
all 4095
imp 4096 92
imp 4097 92
imp 207 4098
imp 4099 92
imp 4100 92
imp 2950 4101
imp 4102 92
imp 4103 92
all 4104
imp 4105 92
imp 305 4106
imp 2919 4107
imp 4108 92
imp 4093 4109
imp 4110 92
imp 4111 92
imp 2915 4112
imp 4113 92
subst 4114 20 1 1646 1646
mp 4068 4092 4115
refl 8
law 4117
subst 4046 8 1 4116 4118
spec 100 0 1646
subst 207 1 8 4119 4120
mp 111 1646 4121
intro 4122
mp 3304 4045 4123
intro 4124
dne 4125
intro 4126
intro 4127
intro 4128
intro 4129
gen 4130
gen 4131
gen 4132
gen 4133
gen 4134
mp 1551 3303 4135
intro 4136
mp 1464 1646 1646
intro 4138
intro 4139
mp 1466 1646 4140
intro 4141
dne 4142
mp 1437 1646 1646
intro 4144
intro 4145
mp 1463 4143 4146
intro 4147
dne 4148
mp 1436 4149 2584
intro 4150
gen 4151
gen 4152
mp 1470 4137 4153
intro 4154
imp 1284 92
imp 2914 1287
imp 3429 3085
imp 4158 92
imp 4159 92
all 4160
imp 4161 92
imp 1266 4162
imp 2919 4163
imp 4164 92
imp 3783 4165
imp 4166 92
imp 4167 92
imp 4157 4168
imp 4169 92
= 116 130
imp 4171 92
all 4172
imp 4173 92
imp 1494 1336
imp 4174 4175
imp 4170 4176
imp 1266 4177
imp 2919 4178
imp 2997 2999
imp 3707 3468
imp 4181 92
imp 4182 92
imp 235 4183
imp 4184 92
imp 4185 92
all 4186
imp 4187 92
imp 4188 92
all 4189
imp 4190 92
imp 4191 3402
imp 4192 92
imp 4193 92
all 4194
imp 4195 92
imp 3354 4196
imp 3004 4197
imp 4198 92
imp 3797 4199
imp 4200 92
imp 4201 92
imp 4180 4202
imp 4203 92
imp 3077 3039
imp 3322 4205
imp 4204 4206
imp 3354 4207
imp 3004 4208
all 4209
imp 3112 1285
imp 3439 1285
imp 1205 3134
all 4213
all 4214
imp 4215 1321
imp 4216 92
imp 4217 92
imp 235 4218
imp 4219 92
imp 4220 92
all 4221
imp 4222 92
imp 4223 92
all 4224
imp 4225 92
imp 4226 3492
imp 4227 92
imp 4228 92
all 4229
imp 4230 92
imp 3444 4231
imp 3117 4232
imp 4233 92
imp 4212 4234
imp 4235 92
imp 4236 92
imp 4211 4237
imp 4238 92
imp 3184 3393
imp 435 4240
imp 4239 4241
imp 3444 4242
imp 3117 4243
all 4244
all 4245
= 1337 1290
imp 4247 92
all 4248
imp 4249 92
imp 4250 92
imp 1336 4251
imp 4252 92
imp 4253 92
imp 3531 4254
imp 4255 92
imp 4256 92
all 4257
imp 4258 92
imp 420 4259
imp 3225 4260
imp 4261 92
imp 1288 4262
imp 4263 92
imp 4264 92
imp 3511 4265
imp 4266 92
imp 3572 424
imp 435 4268
imp 4267 4269
imp 420 4270
imp 3225 4271
all 4272
all 4273
all 4274
spec 1413 130 1646
spec 4275 115 4276
spec 4246 20 4277
spec 4210 8 4278
spec 4179 0 4279
= 2787 8
imp 4281 92
all 4282
imp 4283 92
imp 4284 92
= 10 572
imp 4286 92
all 4287
imp 4288 92
imp 4285 4289
spec 619 130 1646
spec 4290 54 4291
mp 4156 4292 1646
mp 1279 4280 4293
mp 420 4294 1646
mp 1358 4295 1646
mp 435 4296 1646
mp 1154 4297 1646
mp 424 1646 4298
intro 4299
= 0 8
imp 239 1140
all 4302
all 4303
imp 4304 1009
imp 4305 92
imp 4306 92
imp 235 4307
imp 4308 92
imp 4309 92
all 4310
imp 4311 92
imp 4312 92
all 4313
imp 4314 92
imp 239 1305
all 4316
all 4317
imp 4318 1009
imp 4319 92
imp 4320 92
imp 235 4321
imp 4322 92
imp 4323 92
all 4324
imp 4325 92
imp 4326 92
all 4327
imp 4328 92
imp 4329 1021
spec 1023 130 1646
spec 4330 0 4331
imp 571 1305
all 4333
all 4334
* 359 8
s 4336
= 622 4337
imp 4338 92
all 4339
imp 4340 92
* 0 4337
+ 4342 130
= 20 4343
imp 4344 92
all 4345
imp 4346 92
imp 4347 92
imp 4341 4348
imp 4349 92
imp 4350 92
imp 4335 4351
imp 4352 92
imp 4353 92
imp 235 4354
imp 4355 92
imp 4356 92
all 4357
imp 4358 92
imp 4359 92
all 4360
imp 4361 92
= 28 1
imp 4363 92
all 4364
imp 4365 92
spec 1419 8 1646
imp 3098 194
imp 2914 4368
= 725 912
imp 4370 92
all 4371
imp 4372 92
imp 4373 92
imp 340 4374
imp 4375 92
imp 4376 92
imp 3184 4377
imp 4378 92
imp 4379 92
all 4380
imp 4381 92
imp 301 4382
imp 3004 4383
imp 4384 92
imp 911 4385
imp 4386 92
imp 4387 92
imp 3170 4388
imp 4389 92
imp 4390 194
imp 2997 4391
all 4392
spec 1424 130 1646
spec 4393 115 4394
spec 4369 20 4395
mp 1284 4396 1646
mp 1358 4397 1646
subst 124 20 1 4398 1646
mp 4366 4367 4399
subst 4362 8 1 4400 1646
mp 4315 4332 4401
refl 0
law 4403
subst 4301 0 54 4402 4404
subst 1336 54 0 4405 1646
mp 424 1646 4406
intro 4407
mp 4156 4300 4408
intro 4409
dne 4410
intro 4411
intro 4412
intro 4413
intro 4414
gen 4415
gen 4416
gen 4417
gen 4418
gen 4419
mp 1430 4155 4420
intro 4421
mp 909 1646 1646
intro 4423
intro 4424
mp 962 1646 4425
intro 4426
dne 4427
mp 908 4428 1646
intro 4429
intro 4430
gen 4431
gen 4432
gen 4433
mp 1425 4422 4434
intro 4435
spec 217 0 1646
spec 216 1 4437
mp 1418 4438 1646
mp 100 4439 4120
intro 4440
gen 4441
mp 1420 4436 4442
intro 4443
imp 3098 3090
imp 1266 4445
imp 2919 4446
imp 4390 4382
imp 301 4448
imp 3004 4449
all 4450
spec 968 130 1646
spec 4451 115 4452
spec 4447 20 4453
mp 1279 4454 1646
mp 420 4455 1646
mp 1358 4456 1646
imp 1483 1107
imp 4458 92
imp 4459 92
imp 235 4460
imp 4461 92
imp 4462 92
all 4463
imp 4464 92
imp 4465 92
all 4466
imp 4467 92
= 1337 1210
imp 4469 92
all 4470
imp 4471 92
+ 1215 255
= 20 4473
imp 4474 92
all 4475
imp 4476 92
imp 4477 92
imp 4472 4478
imp 4479 92
imp 4480 92
imp 2939 4481
imp 4482 92
imp 4483 92
imp 235 4484
imp 4485 92
imp 4486 92
all 4487
imp 4488 92
imp 4489 92
all 4490
imp 4491 92
imp 3429 124
imp 4492 4493
imp 1478 4494
imp 3444 4495
= 622 3364
imp 4497 92
all 4498
imp 4499 92
+ 3369 130
= 20 4501
imp 4502 92
all 4503
imp 4504 92
imp 4505 92
imp 4500 4506
imp 4507 92
imp 4508 92
imp 3361 4509
imp 4510 92
imp 4511 92
imp 235 4512
imp 4513 92
imp 4514 92
all 4515
imp 4516 92
imp 4517 92
all 4518
imp 4519 92
imp 4191 111
imp 4520 4521
imp 2910 4522
imp 3517 4523
all 4524
= 292 783
imp 4526 92
all 4527
imp 4528 92
= 2787 115
imp 4530 92
all 4531
imp 4532 92
imp 3451 3720
imp 4534 92
imp 4535 92
imp 235 4536
imp 4537 92
imp 4538 92
all 4539
imp 4540 92
imp 4541 92
all 4542
imp 4543 92
imp 3148 111
imp 4544 4545
imp 4533 4546
imp 4529 4547
all 4548
all 4549
= 292 1289
imp 4551 92
all 4552
imp 4553 92
imp 3520 1224
imp 4555 92
imp 4556 92
imp 235 4557
imp 4558 92
imp 4559 92
all 4560
imp 4561 92
imp 4562 92
all 4563
imp 4564 92
imp 4565 3746
imp 135 4566
imp 4554 4567
all 4568
all 4569
all 4570
spec 1274 255 1646
spec 4571 20 4572
spec 4550 115 4573
spec 4525 8 4574
spec 4496 0 4575
= 292 219
imp 4577 92
all 4578
imp 4579 92
= 220 8
imp 4581 92
all 4582
imp 4583 92
imp 4584 305
imp 4580 4585
imp 111 305
imp 301 4587
all 4588
spec 128 54 1646
spec 4589 219 4590
spec 4586 255 4591
spec 105 54 1646
mp 4580 4592 4593
mp 2919 4594 1646
mp 3354 4576 4595
mp 4174 4596 1646
mp 4468 4597 1646
mp 1332 4598 1646
mp 111 3678 4599
mp 1336 4600 1646
intro 4601
mp 1341 1646 1646
intro 4603
intro 4604
mp 1343 1646 4605
intro 4606
dne 4607
mp 1341 4602 4608
intro 4609
mp 1336 1646 1646
intro 4611
intro 4612
mp 1343 1646 4613
intro 4614
dne 4615
mp 1336 4610 4616
intro 4617
mp 1344 1646 1646
intro 4619
intro 4620
mp 1346 1646 4621
intro 4622
dne 4623
mp 1344 4618 4624
intro 4625
mp 1332 1646 1646
intro 4627
intro 4628
mp 1346 1646 4629
intro 4630
dne 4631
mp 1332 4626 4632
intro 4633
mp 1347 4634 1646
mp 3322 1646 4635
intro 4636
gen 4637
mp 1349 4457 4638
intro 4639
dne 4640
intro 4641
intro 4642
intro 4643
intro 4644
intro 4645
gen 4646
gen 4647
gen 4648
gen 4649
gen 4650
mp 1414 4444 4651
intro 4652
= 172 3362
imp 4654 92
all 4655
imp 4656 92
imp 4657 1140
all 4658
all 4659
s 623
* 4661 8
s 4662
= 622 4663
imp 4664 92
all 4665
imp 4666 92
* 0 4663
+ 4668 130
= 20 4669
imp 4670 92
all 4671
imp 4672 92
imp 4673 92
imp 4667 4674
imp 4675 92
imp 4676 92
imp 4660 4677
imp 4678 92
imp 4679 92
imp 235 4680
imp 4681 92
imp 4682 92
all 4683
imp 4684 92
imp 4685 92
all 4686
imp 4687 92
imp 4657 927
all 4689
all 4690
= 725 4663
imp 4692 92
all 4693
imp 4694 92
+ 4668 115
= 20 4696
imp 4697 92
all 4698
imp 4699 92
imp 4700 92
imp 4695 4701
imp 4702 92
imp 4703 92
imp 4691 4704
imp 4705 92
imp 4706 92
imp 235 4707
imp 4708 92
imp 4709 92
all 4710
imp 4711 92
imp 4712 92
all 4713
imp 4714 92
imp 4715 111
imp 4688 4716
all 4717
all 4718
imp 1400 4719
all 4720
imp 239 927
all 4722
all 4723
= 622 222
imp 4725 92
all 4726
imp 4727 92
+ 227 130
= 20 4729
imp 4730 92
all 4731
imp 4732 92
imp 4733 92
imp 4728 4734
imp 4735 92
imp 4736 92
imp 4724 4737
imp 4738 92
imp 4739 92
imp 235 4740
imp 4741 92
imp 4742 92
all 4743
imp 4744 92
imp 4745 92
all 4746
imp 4747 92
imp 239 833
all 4749
all 4750
imp 4751 1009
imp 4752 92
imp 4753 92
imp 235 4754
imp 4755 92
imp 4756 92
all 4757
imp 4758 92
imp 4759 92
all 4760
imp 4761 92
imp 4762 111
imp 4748 4763
all 4764
all 4765
ind 1400
imp 1560 124
spec 113 8 1646
spec 4768 0 4769
imp 4315 1021
spec 1023 115 1646
spec 4771 8 4772
mp 4748 4773 1646
subst 4046 8 54 4774 4118
imp 4724 1009
imp 4776 92
imp 4777 92
imp 235 4778
imp 4779 92
imp 4780 92
all 4781
imp 4782 92
imp 4783 92
all 4784
imp 4785 92
imp 4786 1021
spec 1023 20 1646
spec 4787 0 4788
mp 4762 4789 1646
subst 4301 0 54 4790 4404
subst 2090 54 0 4791 2138
subst 4301 54 8 4775 4792
mp 107 4770 4793
intro 4794
intro 4795
gen 4796
gen 4797
mp 4766 4767 4798
= 20 2661
imp 4800 92
imp 1332 4801
imp 4802 92
imp 4803 92
all 4804
= 172 3452
imp 4806 92
all 4807
imp 4808 92
imp 4809 1305
all 4810
all 4811
s 849
* 4813 8
s 4814
= 725 4815
imp 4816 92
all 4817
imp 4818 92
* 0 4815
+ 4820 115
= 20 4821
imp 4822 92
all 4823
imp 4824 92
imp 4825 92
imp 4819 4826
imp 4827 92
imp 4828 92
imp 4812 4829
imp 4830 92
imp 4831 92
imp 235 4832
imp 4833 92
imp 4834 92
all 4835
imp 4836 92
imp 4837 92
all 4838
imp 4839 92
= 8 2662
imp 4841 92
imp 3429 4842
imp 4843 92
imp 4844 92
all 4845
imp 4846 92
imp 4840 4847
imp 853 2936
all 4849
all 4850
imp 4851 1037
imp 4852 92
imp 4853 92
imp 235 4854
imp 4855 92
imp 4856 92
all 4857
imp 4858 92
imp 4859 92
all 4860
imp 4861 92
= 8 2709
imp 4863 92
imp 3035 4864
imp 4865 92
imp 4866 92
all 4867
imp 4868 92
imp 4862 4869
all 4870
spec 1093 130 1646
spec 4871 20 4872
spec 4848 8 4873
mp 4688 4874 1646
imp 3358 1305
all 4876
all 4877
imp 4878 3378
imp 4879 92
imp 4880 92
imp 235 4881
imp 4882 92
imp 4883 92
all 4884
imp 4885 92
imp 4886 92
all 4887
imp 4888 92
imp 4889 4801
imp 4890 92
imp 4891 92
all 4892
imp 4809 1140
all 4894
all 4895
= 622 4815
imp 4897 92
all 4898
imp 4899 92
+ 4820 130
= 20 4901
imp 4902 92
all 4903
imp 4904 92
imp 4905 92
imp 4900 4906
imp 4907 92
imp 4908 92
imp 4896 4909
imp 4910 92
imp 4911 92
imp 235 4912
imp 4913 92
imp 4914 92
all 4915
imp 4916 92
imp 4917 92
all 4918
imp 4919 92
= 172 3536
imp 4921 92
all 4922
imp 4923 92
imp 4924 1305
all 4925
all 4926
s 3362
* 4928 8
s 4929
= 725 4930
imp 4931 92
all 4932
imp 4933 92
* 0 4930
+ 4935 115
= 20 4936
imp 4937 92
all 4938
imp 4939 92
imp 4940 92
imp 4934 4941
imp 4942 92
imp 4943 92
imp 4927 4944
imp 4945 92
imp 4946 92
imp 235 4947
imp 4948 92
imp 4949 92
all 4950
imp 4951 92
imp 4952 92
all 4953
imp 4954 92
imp 3448 2936
all 4956
all 4957
imp 4958 3468
imp 4959 92
imp 4960 92
imp 235 4961
imp 4962 92
imp 4963 92
all 4964
imp 4965 92
imp 4966 92
all 4967
imp 4968 92
imp 4969 4842
imp 4970 92
imp 4971 92
all 4972
imp 4973 92
imp 4955 4974
spec 4871 115 4872
spec 4975 8 4976
mp 4920 4977 1646
+ 2674 0
= 4979 115
imp 4980 92
all 4981
imp 4982 92
= 131 2674
imp 4984 92
all 4985
imp 4986 92
* 115 750
= 1280 4988
imp 4989 92
all 4990
imp 4991 92
+ 4988 0
= 4993 8
imp 4994 92
all 4995
imp 4996 92
= 1280 8
imp 4998 92
all 4999
imp 5000 92
imp 4997 5001
imp 4992 5002
= 2787 20
imp 5004 92
all 5005
imp 5006 92
imp 111 4284
imp 5007 5008
all 5009
spec 128 115 1646
spec 5010 978 5011
spec 5003 20 5012
= 115 978
= 130 0
imp 5015 5001
spec 113 115 1646
spec 5016 978 5017
mp 5014 5018 1646
mp 4987 5013 5019
= 2706 115
imp 5021 92
all 5022
imp 5023 92
= 4979 978
imp 5025 92
all 5026
imp 5027 92
= 4993 2674
imp 5029 92
all 5030
imp 5031 92
= 4979 8
imp 5033 92
all 5034
imp 5035 92
imp 5036 4997
imp 5032 5037
* 130 783
+ 5039 0
= 5040 20
imp 5041 92
all 5042
imp 5043 92
= 5040 8
imp 5045 92
all 5046
imp 5047 92
imp 111 5048
imp 5044 5049
all 5050
spec 128 978 1646
spec 5051 2661 5052
spec 5038 20 5053
= 2738 572
imp 5055 92
all 5056
imp 5057 92
= 3108 8
imp 5059 92
all 5060
imp 5061 92
= 4993 72
imp 5063 92
all 5064
imp 5065 92
imp 5062 5066
imp 120 5067
= 1280 115
imp 5069 92
all 5070
imp 5071 92
* 255 20
+ 5073 0
= 5074 151
imp 5075 92
all 5076
imp 5077 92
imp 111 5078
imp 5072 5079
all 5080
all 5081
spec 160 8 1646
spec 5082 0 5083
spec 158 572 5084
spec 5068 255 5085
imp 3418 4509
imp 5087 92
imp 5088 92
imp 235 5089
imp 5090 92
imp 5091 92
all 5092
imp 5093 92
imp 5094 92
all 5095
imp 5096 92
= 1337 3454
imp 5098 92
all 5099
imp 5100 92
+ 3459 255
= 20 5102
imp 5103 92
all 5104
imp 5105 92
imp 5106 92
imp 5101 5107
imp 5108 92
imp 5109 92
imp 3707 5110
imp 5111 92
imp 5112 92
imp 235 5113
imp 5114 92
imp 5115 92
all 5116
imp 5117 92
imp 5118 92
all 5119
imp 5120 92
imp 4969 124
imp 5121 5122
imp 3832 3134
all 5124
all 5125
= 622 3837
imp 5127 92
all 5128
imp 5129 92
+ 3842 130
= 20 5131
imp 5132 92
all 5133
imp 5134 92
imp 5135 92
imp 5130 5136
imp 5137 92
imp 5138 92
imp 5126 5139
imp 5140 92
imp 5141 92
imp 235 5142
imp 5143 92
imp 5144 92
all 5145
imp 5146 92
imp 5147 92
all 5148
imp 5149 92
imp 3832 3021
all 5151
all 5152
imp 5153 3851
imp 5154 92
imp 5155 92
imp 235 5156
imp 5157 92
imp 5158 92
all 5159
imp 5160 92
imp 5161 92
all 5162
imp 5163 92
imp 5164 111
imp 5150 5165
all 5166
spec 5167 8 1646
spec 5123 0 5168
mp 5097 5169 1646
mp 4889 5170 1646
mp 111 5086 5171
mp 5058 5172 1646
mp 5028 5054 5173
= 2661 20
= 978 0
imp 5176 5036
spec 113 2661 1646
spec 5177 20 5178
= 0 115
refl 20
law 5181
subst 5180 20 2661 1646 5182
mp 5175 5179 5183
mp 5024 5174 5184
mp 4983 5020 5185
intro 5186
mp 4800 1646 1646
intro 5188
intro 5189
mp 4890 1646 5190
intro 5191
dne 5192
mp 4800 5187 5193
intro 5194
mp 4889 1646 1646
intro 5196
intro 5197
mp 4890 1646 5198
intro 5199
dne 5200
mp 4889 5195 5201
intro 5202
mp 4891 5203 1646
mp 135 1646 5204
intro 5205
gen 5206
mp 4893 4978 5207
intro 5208
dne 5209
intro 5210
mp 4802 1646 5190
intro 5212
dne 5213
mp 4800 5211 5214
intro 5215
mp 4802 1646 4629
intro 5217
dne 5218
mp 1332 5216 5219
intro 5220
mp 4803 5221 1646
mp 120 1646 5222
intro 5223
gen 5224
mp 4805 4875 5225
intro 5226
dne 5227
intro 5228
intro 5229
gen 5230
gen 5231
intro 5232
gen 5233
mp 4721 4799 5234
intro 5235
gen 5236
gen 5237
mp 1404 4653 5238
intro 5239
imp 1362 92
imp 1366 92
imp 5242 424
spec 899 20 1646
spec 5243 8 5244
= 622 130
imp 5246 92
all 5247
imp 5248 92
spec 184 115 1646
= 1337 20
imp 5251 92
all 5252
imp 5253 92
= 1337 8
imp 5255 92
all 5256
imp 5257 92
imp 111 5258
imp 5254 5259
= 3040 20
imp 5261 92
all 5262
imp 5263 92
= 3040 8
imp 5265 92
all 5266
imp 5267 92
imp 111 5268
imp 5264 5269
all 5270
spec 128 359 1646
spec 5271 0 5272
spec 5260 115 5273
= 622 115
imp 5275 92
all 5276
imp 5277 92
imp 1494 5258
imp 5278 5279
imp 4170 5280
imp 1266 5281
imp 2919 5282
imp 3077 5268
imp 5254 5284
imp 4204 5285
imp 3354 5286
imp 3004 5287
all 5288
= 3394 8
imp 5290 92
all 5291
imp 5292 92
imp 3184 5293
imp 1362 5294
imp 4239 5295
imp 3444 5296
imp 3117 5297
all 5298
all 5299
imp 3572 1366
imp 1362 5301
imp 4267 5302
imp 420 5303
imp 3225 5304
all 5305
all 5306
all 5307
spec 1375 130 1646
spec 5308 115 5309
spec 5300 20 5310
spec 5289 8 5311
spec 5283 0 5312
mp 1279 5313 1646
spec 4589 0 4590
spec 4588 115 5315
imp 1494 305
imp 3077 305
all 5318
spec 1261 130 1646
spec 4586 130 4591
mp 4580 5321 4593
mp 1279 5322 1646
mp 1266 5320 5323
spec 5319 8 5324
spec 5317 0 5325
mp 1154 5326 1646
mp 305 5316 5327
mp 424 5328 1646
mp 420 5314 5329
mp 1358 5330 1646
mp 1362 5331 1646
mp 1154 5332 1646
mp 1366 5274 5333
mp 424 5334 1646
mp 5249 5250 5335
intro 5336
mp 5241 5245 5337
intro 5338
intro 5339
intro 5340
intro 5341
gen 5342
gen 5343
gen 5344
gen 5345
gen 5346
mp 1385 5240 5347
intro 5348
= 2706 20
imp 5350 92
all 5351
imp 5352 92
= 3040 2674
imp 5354 92
all 5355
imp 5356 92
imp 5036 5268
imp 5357 5358
= 3394 20
imp 5360 92
all 5361
imp 5362 92
imp 111 5293
imp 5363 5364
all 5365
spec 128 621 1646
spec 5366 2661 5367
spec 5359 8 5368
mp 1341 5369 1646
s 4988
+ 5371 0
= 5372 4815
imp 5373 92
all 5374
imp 5375 92
+ 4820 4988
= 20 5377
imp 5378 92
all 5379
imp 5380 92
imp 5381 92
imp 5376 5382
imp 5383 92
imp 5384 92
imp 4812 5385
imp 5386 92
imp 5387 92
imp 235 5388
imp 5389 92
imp 5390 92
all 5391
imp 5392 92
imp 5393 92
all 5394
imp 5395 92
= 1337 130
imp 5397 92
all 5398
imp 5399 92
imp 4924 2936
all 5401
all 5402
s 5039
+ 5404 0
= 5405 4930
imp 5406 92
all 5407
imp 5408 92
+ 4935 5039
= 20 5410
imp 5411 92
all 5412
imp 5413 92
imp 5414 92
imp 5409 5415
imp 5416 92
imp 5417 92
imp 5403 5418
imp 5419 92
imp 5420 92
imp 235 5421
imp 5422 92
imp 5423 92
all 5424
imp 5425 92
imp 5426 92
all 5427
imp 5428 92
imp 2950 5036
imp 5429 5430
imp 5400 5431
imp 3444 5432
= 3040 255
imp 5434 92
all 5435
imp 5436 92
s 1289
= 172 5438
imp 5439 92
all 5440
imp 5441 92
imp 5442 3021
all 5443
all 5444
s 3452
* 5446 8
s 5447
= 622 5448
imp 5449 92
all 5450
imp 5451 92
* 0 5448
+ 5453 130
= 20 5454
imp 5455 92
all 5456
imp 5457 92
imp 5458 92
imp 5452 5459
imp 5460 92
imp 5461 92
imp 5445 5462
imp 5463 92
imp 5464 92
imp 235 5465
imp 5466 92
imp 5467 92
all 5468
imp 5469 92
imp 5470 92
all 5471
imp 5472 92
imp 3389 111
imp 5473 5474
imp 5437 5475
imp 3517 5476
all 5477
= 3394 115
imp 5479 92
all 5480
imp 5481 92
s 2920
= 172 5483
imp 5484 92
all 5485
imp 5486 92
imp 5487 3134
all 5488
all 5489
s 3536
* 5491 8
s 5492
= 622 5493
imp 5494 92
all 5495
imp 5496 92
* 0 5493
+ 5498 130
= 20 5499
imp 5500 92
all 5501
imp 5502 92
imp 5503 92
imp 5497 5504
imp 5505 92
imp 5506 92
imp 5490 5507
imp 5508 92
imp 5509 92
imp 235 5510
imp 5511 92
imp 5512 92
all 5513
imp 5514 92
imp 5515 92
all 5516
imp 5517 92
imp 5518 4545
imp 5482 5519
imp 4529 5520
all 5521
all 5522
spec 4571 359 4572
spec 5523 20 5524
spec 5478 2661 5525
spec 5433 8 5526
mp 3354 5527 4595
mp 5278 5528 1646
* 115 783
s 5530
+ 5531 0
= 5532 4930
imp 5533 92
all 5534
imp 5535 92
+ 4935 5530
= 20 5537
imp 5538 92
all 5539
imp 5540 92
imp 5541 92
imp 5536 5542
imp 5543 92
imp 5544 92
imp 5403 5545
imp 5546 92
imp 5547 92
imp 235 5548
imp 5549 92
imp 5550 92
all 5551
imp 5552 92
imp 5553 92
all 5554
imp 5555 92
imp 3429 5556
imp 853 3021
all 5558
all 5559
* 115 1289
s 5561
+ 5562 0
= 5563 862
imp 5564 92
all 5565
imp 5566 92
+ 867 5561
= 20 5568
imp 5569 92
all 5570
imp 5571 92
imp 5572 92
imp 5567 5573
imp 5574 92
imp 5575 92
imp 5560 5576
imp 5577 92
imp 5578 92
imp 235 5579
imp 5580 92
imp 5581 92
all 5582
imp 5583 92
imp 5584 92
all 5585
imp 5586 92
imp 3184 5587
all 5588
spec 890 255 1646
spec 5589 115 5590
spec 5557 0 5591
mp 1332 5592 1646
mp 5396 5529 5593
mp 4468 5594 1646
mp 5353 5370 5595
intro 5596
mp 1341 5597 4608
intro 5598
mp 1336 5599 4616
intro 5600
mp 1344 5601 4624
intro 5602
mp 1332 5603 4632
intro 5604
mp 1347 5605 1646
mp 5254 1646 5606
intro 5607
gen 5608
mp 1349 4457 5609
intro 5610
dne 5611
intro 5612
intro 5613
intro 5614
intro 5615
intro 5616
gen 5617
gen 5618
gen 5619
gen 5620
gen 5621
mp 1376 5349 5622
intro 5623
= 314 8
imp 5625 92
all 5626
imp 5627 92
imp 195 124
imp 5628 5629
spec 976 8 1646
spec 5630 0 5631
imp 4878 3691
imp 5633 92
imp 5634 92
imp 235 5635
imp 5636 92
imp 5637 92
all 5638
imp 5639 92
imp 5640 92
all 5641
imp 5642 92
imp 1332 5628
imp 5643 5644
imp 3433 5645
= 2787 255
imp 5647 92
all 5648
imp 5649 92
imp 4958 3720
imp 5651 92
imp 5652 92
imp 235 5653
imp 5654 92
imp 5655 92
all 5656
imp 5657 92
imp 5658 92
all 5659
imp 5660 92
imp 3429 973
imp 5661 5662
imp 5650 5663
all 5664
= 2738 115
imp 5666 92
all 5667
imp 5668 92
imp 5153 5139
imp 5670 92
imp 5671 92
imp 235 5672
imp 5673 92
imp 5674 92
all 5675
imp 5676 92
imp 5677 92
all 5678
imp 5679 92
imp 3035 973
imp 5680 5681
imp 5669 5682
all 5683
all 5684
imp 4215 1224
imp 5686 92
imp 5687 92
imp 235 5688
imp 5689 92
imp 5690 92
all 5691
imp 5692 92
imp 5693 92
all 5694
imp 5695 92
imp 3148 973
imp 5696 5697
imp 135 5698
all 5699
all 5700
all 5701
spec 1256 130 1646
spec 5702 115 5703
spec 5685 20 5704
spec 5665 8 5705
spec 5646 0 5706
mp 135 5707 1646
mp 1235 5708 1646
mp 1249 5709 1646
mp 973 5632 5710
imp 305 4014
spec 192 1 1646
spec 5712 0 5713
imp 1332 305
mp 1266 5320 1646
spec 5319 20 5716
spec 5715 0 5717
mp 1249 5718 1646
mp 305 5714 5719
subst 4301 0 1 1646 4404
mp 2318 5720 5721
intro 5722
mp 195 5711 5723
intro 5724
intro 5725
intro 5726
intro 5727
gen 5728
gen 5729
gen 5730
gen 5731
gen 5732
mp 1275 5624 5733
intro 5734
imp 1048 305
all 5736
imp 1259 5737
all 5738
imp 1020 305
all 5740
ind 1259
imp 4762 1021
spec 1023 8 1646
spec 5743 0 5744
mp 1020 5745 1646
subst 4301 0 54 5746 4404
spec 95 54 1646
subst 305 54 0 5747 5748
intro 5749
gen 5750
mp 5741 5742 5751
imp 1208 1321
imp 5753 92
imp 5754 92
imp 235 5755
imp 5756 92
imp 5757 92
all 5758
imp 5759 92
imp 5760 92
all 5761
imp 5762 92
* 0 130
= 8 5764
imp 5765 92
imp 5763 5766
imp 5767 92
imp 5768 92
all 5769
imp 5770 92
imp 4715 5771
imp 853 1140
all 5773
all 5774
imp 5775 1037
imp 5776 92
imp 5777 92
imp 235 5778
imp 5779 92
imp 5780 92
all 5781
imp 5782 92
imp 5783 92
all 5784
imp 5785 92
= 8 2661
imp 5787 92
imp 1494 5788
imp 5789 92
imp 5790 92
all 5791
imp 5792 92
imp 5786 5793
all 5794
spec 1093 20 1646
spec 5795 8 5796
spec 5772 0 5797
mp 1048 5798 1646
mp 1084 1646 1646
intro 5800
intro 5801
mp 1086 1646 5802
intro 5803
dne 5804
subst 4046 8 1083 5805 4118
spec 312 0 1646
spec 311 115 5807
imp 5763 305
spec 5809 0 1646
mp 1082 1646 1646
intro 5811
intro 5812
mp 1086 1646 5813
intro 5814
dne 5815
mp 1082 5810 5816
mp 305 5808 5817
mp 420 5818 1646
subst 305 1083 8 5806 5819
mp 301 1646 5820
intro 5821
gen 5822
mp 1089 5799 5823
intro 5824
dne 5825
intro 5826
gen 5827
intro 5828
gen 5829
mp 5739 5752 5830
intro 5831
gen 5832
mp 1262 5735 5833
intro 5834
imp 3077 92
all 5836
spec 3316 0 3317
* 130 0
= 5839 115
imp 5840 92
all 5841
imp 5842 92
= 1584 8
imp 5844 92
all 5845
imp 5846 92
* 572 115
s 5848
+ 5849 0
= 5850 3364
imp 5851 92
all 5852
imp 5853 92
+ 3369 5848
= 20 5855
imp 5856 92
all 5857
imp 5858 92
imp 5859 92
imp 5854 5860
imp 5861 92
imp 5862 92
imp 3418 5863
imp 5864 92
imp 5865 92
imp 235 5866
imp 5867 92
imp 5868 92
all 5869
imp 5870 92
imp 5871 92
all 5872
imp 5873 92
* 579 130
s 5875
+ 5876 0
= 5877 3454
imp 5878 92
all 5879
imp 5880 92
+ 3459 5875
= 20 5882
imp 5883 92
all 5884
imp 5885 92
imp 5886 92
imp 5881 5887
imp 5888 92
imp 5889 92
imp 3707 5890
imp 5891 92
imp 5892 92
imp 235 5893
imp 5894 92
imp 5895 92
all 5896
imp 5897 92
imp 5898 92
all 5899
imp 5900 92
* 130 8
= 5902 0
imp 4191 5903
imp 5901 5904
imp 5126 3851
imp 5906 92
imp 5907 92
imp 235 5908
imp 5909 92
imp 5910 92
all 5911
imp 5912 92
imp 5913 92
all 5914
imp 5915 92
imp 5916 107
imp 5150 5917
all 5918
imp 3256 107
imp 3764 5920
all 5921
all 5922
spec 1123 572 1646
spec 5923 130 5924
spec 5919 314 5925
spec 5905 20 5926
imp 571 3021
all 5928
all 5929
= 5877 4337
imp 5931 92
all 5932
imp 5933 92
+ 4342 5875
= 20 5935
imp 5936 92
all 5937
imp 5938 92
imp 5939 92
imp 5934 5940
imp 5941 92
imp 5942 92
imp 5930 5943
imp 5944 92
imp 5945 92
imp 235 5946
imp 5947 92
imp 5948 92
all 5949
imp 5950 92
imp 5951 92
all 5952
imp 5953 92
+ 2920 579
= 172 5955
imp 5956 92
all 5957
imp 5958 92
imp 5959 3021
all 5960
all 5961
* 579 115
s 5963
+ 5964 0
+ 783 255
s 5966
* 5967 8
s 5968
= 5965 5969
imp 5970 92
all 5971
imp 5972 92
* 0 5969
+ 5974 5963
= 20 5975
imp 5976 92
all 5977
imp 5978 92
imp 5979 92
imp 5973 5980
imp 5981 92
imp 5982 92
imp 5962 5983
imp 5984 92
imp 5985 92
imp 235 5986
imp 5987 92
imp 5988 92
all 5989
imp 5990 92
imp 5991 92
all 5992
imp 5993 92
imp 3035 5994
+ 3005 572
= 172 5996
imp 5997 92
all 5998
imp 5999 92
imp 6000 3134
all 6001
all 6002
* 750 115
s 6004
+ 6005 0
+ 1289 130
s 6007
* 6008 8
s 6009
= 6006 6010
imp 6011 92
all 6012
imp 6013 92
* 0 6010
+ 6015 6004
= 20 6016
imp 6017 92
all 6018
imp 6019 92
imp 6020 92
imp 6014 6021
imp 6022 92
imp 6023 92
imp 6003 6024
imp 6025 92
imp 6026 92
imp 235 6027
imp 6028 92
imp 6029 92
all 6030
imp 6031 92
imp 6032 92
all 6033
imp 6034 92
imp 3572 6035
all 6036
= 3040 3454
imp 6038 92
all 6039
imp 6040 92
+ 3459 572
= 20 6042
imp 6043 92
all 6044
imp 6045 92
imp 6046 92
imp 6041 6047
imp 6048 92
imp 6049 92
imp 4958 6050
imp 6051 92
imp 6052 92
imp 235 6053
imp 6054 92
imp 6055 92
all 6056
imp 6057 92
imp 6058 92
all 6059
imp 6060 92
+ 3118 572
= 172 6062
imp 6063 92
all 6064
imp 6065 92
imp 6066 3242
all 6067
all 6068
+ 2920 130
s 6070
* 6071 8
s 6072
= 1165 6073
imp 6074 92
all 6075
imp 6076 92
* 0 6073
+ 6078 1163
= 20 6079
imp 6080 92
all 6081
imp 6082 92
imp 6083 92
imp 6077 6084
imp 6085 92
imp 6086 92
imp 6069 6087
imp 6088 92
imp 6089 92
imp 235 6090
imp 6091 92
imp 6092 92
all 6093
imp 6094 92
imp 6095 92
all 6096
imp 6097 92
imp 3654 6098
all 6099
all 6100
imp 5164 6101
imp 1159 3605
all 6103
all 6104
imp 6105 1183
imp 6106 92
imp 6107 92
imp 235 6108
imp 6109 92
imp 6110 92
all 6111
imp 6112 92
imp 6113 92
all 6114
imp 6115 92
imp 3995 6116
all 6117
all 6118
imp 3572 6119
all 6120
spec 1200 572 1646
spec 6121 255 6122
spec 6102 115 6123
mp 6061 6124 1646
spec 6037 8 6125
spec 5995 0 6126
mp 3077 6127 1646
subst 5954 535 130 1646 6128
mp 5874 5927 6129
mp 3702 6130 1646
= 314 314
= 5839 5902
imp 6133 92
spec 6134 0 1646
refl 314
law 6136
mp 6132 6135 6137
intro 6138
subst 5847 314 20 6131 6139
mp 5843 1646 6140
intro 6141
gen 6142
mp 5837 5838 6143
intro 6144
dne 6145
mp 318 1646 6146
intro 6147
gen 6148
mp 134 1646 6149
intro 6150
dne 6151
intro 6152
intro 6153
intro 6154
gen 6155
gen 6156
gen 6157
gen 6158
gen 6159
mp 1257 5835 6160
intro 6161
+ 750 849
= 172 6163
imp 6164 92
all 6165
imp 6166 92
imp 6167 1140
all 6168
all 6169
+ 572 621
s 6171
* 6172 8
s 6173
= 1165 6174
imp 6175 92
all 6176
imp 6177 92
* 0 6174
+ 6179 1163
= 20 6180
imp 6181 92
all 6182
imp 6183 92
imp 6184 92
imp 6178 6185
imp 6186 92
imp 6187 92
imp 6170 6188
imp 6189 92
imp 6190 92
imp 235 6191
imp 6192 92
imp 6193 92
all 6194
imp 6195 92
imp 6196 92
all 6197
imp 6198 92
imp 5786 6199
all 6200
imp 1196 6201
all 6202
+ 579 1
= 172 6204
imp 6205 92
all 6206
imp 6207 92
imp 6208 927
all 6209
all 6210
* 130 115
s 6212
+ 6213 0
+ 255 1
s 6215
* 6216 8
s 6217
= 6214 6218
imp 6219 92
all 6220
imp 6221 92
* 0 6218
+ 6223 6212
= 20 6224
imp 6225 92
all 6226
imp 6227 92
imp 6228 92
imp 6222 6229
imp 6230 92
imp 6231 92
imp 6211 6232
imp 6233 92
imp 6234 92
imp 235 6235
imp 6236 92
imp 6237 92
all 6238
imp 6239 92
imp 6240 92
all 6241
imp 6242 92
imp 4786 6243
all 6244
ind 1196
+ 750 1
= 172 6247
imp 6248 92
all 6249
imp 6250 92
imp 6251 1140
all 6252
all 6253
+ 572 1
s 6255
* 6256 8
s 6257
= 725 6258
imp 6259 92
all 6260
imp 6261 92
* 0 6258
+ 6263 115
= 20 6264
imp 6265 92
all 6266
imp 6267 92
imp 6268 92
imp 6262 6269
imp 6270 92
imp 6271 92
imp 6254 6272
imp 6273 92
imp 6274 92
imp 235 6275
imp 6276 92
imp 6277 92
all 6278
imp 6279 92
imp 6280 92
all 6281
imp 6282 92
= 0 72
= 73 20
spec 4771 0 4772
mp 4786 6286 1646
subst 4301 0 54 6287 4404
spec 56 8 1646
subst 6285 54 0 6288 6289
refl 62
law 6291
subst 6284 62 8 6290 6292
imp 571 1140
all 6294
all 6295
= 1337 4337
imp 6297 92
all 6298
imp 6299 92
+ 4342 255
= 20 6301
imp 6302 92
all 6303
imp 6304 92
imp 6305 92
imp 6300 6306
imp 6307 92
imp 6308 92
imp 6296 6309
imp 6310 92
imp 6311 92
imp 235 6312
imp 6313 92
imp 6314 92
all 6315
imp 6316 92
imp 6317 92
all 6318
imp 6319 92
+ 20 1
+ 115 1
= 0 6322
add0 20
law 6324
refl 6321
law 6326
subst 6323 6321 20 6325 6327
subst 6320 20 6321 6328 1646
subst 6283 8 62 6293 6329
intro 6330
gen 6331
mp 6245 6246 6332
imp 4657 1305
all 6334
all 6335
imp 6336 4704
imp 6337 92
imp 6338 92
imp 235 6339
imp 6340 92
imp 6341 92
all 6342
imp 6343 92
imp 6344 92
all 6345
imp 6346 92
imp 2950 4842
imp 6348 92
imp 6349 92
all 6350
imp 6351 92
imp 6347 6352
spec 4871 8 4872
spec 6353 0 6354
mp 5786 6355 1646
+ 783 3362
= 172 6357
imp 6358 92
all 6359
imp 6360 92
imp 6361 1305
all 6362
all 6363
* 572 130
s 6365
+ 6366 0
+ 579 623
s 6368
* 6369 8
s 6370
= 6367 6371
imp 6372 92
all 6373
imp 6374 92
* 0 6371
+ 6376 6365
= 20 6377
imp 6378 92
all 6379
imp 6380 92
imp 6381 92
imp 6375 6382
imp 6383 92
imp 6384 92
imp 6364 6385
imp 6386 92
imp 6387 92
imp 235 6388
imp 6389 92
imp 6390 92
all 6391
imp 6392 92
imp 6393 92
all 6394
imp 6395 92
+ 1289 3452
= 172 6397
imp 6398 92
all 6399
imp 6400 92
imp 6401 2936
all 6402
all 6403
s 6163
* 6405 8
s 6406
= 725 6407
imp 6408 92
all 6409
imp 6410 92
* 0 6407
+ 6412 115
= 20 6413
imp 6414 92
all 6415
imp 6416 92
imp 6417 92
imp 6411 6418
imp 6419 92
imp 6420 92
imp 6404 6421
imp 6422 92
imp 6423 92
imp 235 6424
imp 6425 92
imp 6426 92
all 6427
imp 6428 92
imp 6429 92
all 6430
imp 6431 92
* 314 255
* 5902 572
= 6434 0
* 115 2661
* 130 978
= 6437 5839
subst 4046 8 2661 1646 4118
refl 6436
law 6440
subst 6438 2661 8 6439 6441
* 0 857
= 0 6437
= 6437 0
* 1083 255
* 942 0
* 8 5839
= 6447 6448
spec 89 0 1646
spec 88 115 6450
spec 6449 255 6451
= 6434 2662
= 5839 5764
spec 69 115 1646
spec 6454 0 6455
refl 6433
law 6457
subst 6453 314 1083 6456 6458
= 0 6434
* 5902 0
* 130 62
= 6461 6462
* 255 8
* 6464 0
* 255 62
= 6465 6466
all 6467
spec 89 115 1646
spec 6468 0 6469
spec 6463 255 6470
subst 6460 6433 6436 6471 6458
subst 6445 6433 6446 6459 6472
subst 6445 6446 6443 6452 6473
subst 6444 6436 6443 6474 6441
subst 6435 6446 6443 6452 6459
subst 6435 6443 6436 6475 6476
subst 6435 6436 151 6442 6477
imp 571 2936
all 6479
all 6480
* 5875 783
s 6482
+ 6483 0
= 6484 4337
imp 6485 92
all 6486
imp 6487 92
+ 4342 6482
= 20 6489
imp 6490 92
all 6491
imp 6492 92
imp 6493 92
imp 6488 6494
imp 6495 92
imp 6496 92
imp 6481 6497
imp 6498 92
imp 6499 92
imp 235 6500
imp 6501 92
imp 6502 92
all 6503
imp 6504 92
imp 6505 92
all 6506
imp 6507 92
s 136
+ 130 171
+ 255 115
s 6511
= 6512 0
+ 20 130
+ 54 6514
+ 255 359
= 0 6516
= 6516 0
+ 130 2100
+ 255 2059
= 6520 0
+ 54 136
+ 54 6511
= 6523 292
spec 2687 20 2688
refl 6522
law 6526
subst 6524 136 6514 6525 6527
+ 255 292
+ 54 1280
= 6529 6530
spec 2790 54 2791
spec 6531 20 6532
subst 6521 6522 6515 6528 6533
= 6516 1280
= 359 0
= 116 2893
spec 18 20 1646
spec 6537 54 6538
= 0 1673
s 6321
s 6322
= 6542 196
refl 6541
law 6544
subst 6543 6321 20 6325 6545
addS 20 1
law 6547
subst 2419 6541 171 6546 6548
refl 1654
law 6550
subst 6540 1654 171 6549 6551
subst 6536 1654 2100 6539 6552
refl 6510
law 6554
subst 6535 171 2100 6553 6555
subst 6518 6519 6515 6534 6556
subst 6517 6510 6515 6557 6555
+ 6514 54
+ 115 255
+ 6560 54
= 6561 0
+ 54 130
+ 20 6563
+ 115 292
+ 54 116
= 6565 6566
+ 130 11
+ 8 131
= 6568 6569
all 6570
spec 37 20 1646
spec 6571 54 6572
spec 6567 130 6573
+ 20 1692
+ 255 54
+ 115 6576
= 6577 116
spec 2687 54 2688
refl 6575
law 6580
subst 6578 1692 6563 6579 6581
+ 6560 0
+ 115 1280
= 6583 6584
+ 2600 0
= 6586 6568
all 6587
spec 26 20 1646
spec 6588 130 6589
spec 6585 54 6590
subst 6562 6575 6564 6582 6591
subst 6562 6564 6515 6574 6592
s 6514
= 0 6561
+ 6514 1
s 6596
+ 6560 1
s 6598
= 6599 196
add0 6514
law 6601
refl 6597
law 6603
subst 6600 6596 6514 6602 6604
addS 6514 1
law 6606
subst 6562 6597 6594 6605 6607
refl 6559
law 6609
subst 6595 6559 6594 6608 6610
= 6512 196
refl 6509
law 6613
subst 6612 136 6514 6525 6614
subst 6513 6594 6559 6611 6615
subst 6513 6559 6515 6593 6616
subst 6513 6515 6510 6558 6617
+ 783 579
= 172 6619
imp 6620 92
all 6621
imp 6622 92
imp 6623 1305
all 6624
all 6625
+ 579 255
s 6627
* 6628 8
s 6629
= 5850 6630
imp 6631 92
all 6632
imp 6633 92
* 0 6630
+ 6635 5848
= 20 6636
imp 6637 92
all 6638
imp 6639 92
imp 6640 92
imp 6634 6641
imp 6642 92
imp 6643 92
imp 6626 6644
imp 6645 92
imp 6646 92
imp 235 6647
imp 6648 92
imp 6649 92
all 6650
imp 6651 92
imp 6652 92
all 6653
imp 6654 92
+ 1289 750
= 172 6656
imp 6657 92
all 6658
imp 6659 92
imp 6660 2936
all 6661
all 6662
s 1155
* 6664 8
s 6665
= 725 6666
imp 6667 92
all 6668
imp 6669 92
* 0 6666
+ 6671 115
= 20 6672
imp 6673 92
all 6674
imp 6675 92
imp 6676 92
imp 6670 6677
imp 6678 92
imp 6679 92
imp 6663 6680
imp 6681 92
imp 6682 92
imp 235 6683
imp 6684 92
imp 6685 92
all 6686
imp 6687 92
imp 6688 92
all 6689
imp 6690 92
s 6656
= 172 6692
imp 6693 92
all 6694
imp 6695 92
imp 6696 2936
all 6697
all 6698
s 6664
* 6700 8
s 6701
= 5532 6702
imp 6703 92
all 6704
imp 6705 92
* 0 6702
+ 6707 5530
= 20 6708
imp 6709 92
all 6710
imp 6711 92
imp 6712 92
imp 6706 6713
imp 6714 92
imp 6715 92
imp 6699 6716
imp 6717 92
imp 6718 92
imp 235 6719
imp 6720 92
imp 6721 92
all 6722
imp 6723 92
imp 6724 92
all 6725
imp 6726 92
imp 6691 6727
spec 5589 136 5590
spec 6728 314 6729
= 5965 6666
imp 6731 92
all 6732
imp 6733 92
+ 6671 5963
= 20 6735
imp 6736 92
all 6737
imp 6738 92
imp 6739 92
imp 6734 6740
imp 6741 92
imp 6742 92
imp 6663 6743
imp 6744 92
imp 6745 92
imp 235 6746
imp 6747 92
imp 6748 92
all 6749
imp 6750 92
imp 6751 92
all 6752
imp 6753 92
imp 2950 6754
spec 6755 0 1646
mp 1494 6756 1646
mp 6655 6730 6757
subst 6508 6509 6510 6618 6758
subst 6432 6433 151 6478 6759
intro 6760
mp 5787 1646 1646
intro 6762
intro 6763
mp 5789 1646 6764
intro 6765
dne 6766
mp 5787 6761 6767
intro 6768
mp 1494 1646 1646
intro 6770
intro 6771
mp 5789 1646 6772
intro 6773
dne 6774
mp 1494 6769 6775
intro 6776
mp 5790 6777 1646
mp 6396 1646 6778
intro 6779
gen 6780
mp 5792 6356 6781
intro 6782
dne 6783
intro 6784
gen 6785
intro 6786
gen 6787
mp 6203 6333 6788
intro 6789
gen 6790
gen 6791
gen 6792
mp 1201 6162 6793
intro 6794
imp 4691 4677
imp 6796 92
imp 6797 92
imp 235 6798
imp 6799 92
imp 6800 92
all 6801
imp 6802 92
imp 6803 92
all 6804
imp 6805 92
imp 4715 107
imp 6806 6807
all 6808
all 6809
imp 1122 6810
all 6811
imp 4751 4737
imp 6813 92
imp 6814 92
imp 235 6815
imp 6816 92
imp 6817 92
all 6818
imp 6819 92
imp 6820 92
all 6821
imp 6822 92
imp 4762 107
imp 6823 6824
all 6825
all 6826
ind 1122
spec 4787 8 4788
mp 6823 6829 1646
subst 1560 54 0 4791 6830
intro 6831
intro 6832
gen 6833
gen 6834
mp 6827 6828 6835
= 20 5764
imp 6837 92
imp 5763 6838
imp 6839 92
imp 6840 92
all 6841
imp 4896 4829
imp 6843 92
imp 6844 92
imp 235 6845
imp 6846 92
imp 6847 92
all 6848
imp 6849 92
imp 6850 92
all 6851
imp 6852 92
imp 4889 5788
imp 6854 92
imp 6855 92
all 6856
imp 6857 92
imp 6853 6858
imp 853 1305
all 6860
all 6861
imp 6862 1037
imp 6863 92
imp 6864 92
imp 235 6865
imp 6866 92
imp 6867 92
all 6868
imp 6869 92
imp 6870 92
all 6871
imp 6872 92
imp 1052 2936
all 6874
all 6875
imp 6876 1071
imp 6877 92
imp 6878 92
imp 235 6879
imp 6880 92
imp 6881 92
all 6882
imp 6883 92
imp 6884 92
all 6885
imp 6886 92
imp 6887 4842
imp 6888 92
imp 6889 92
all 6890
imp 6891 92
imp 6873 6892
all 6893
spec 1093 115 1646
spec 6894 20 6895
spec 6859 8 6896
mp 6806 6897 1646
= 115 20
* 20 572
= 6900 0
subst 5180 20 2661 5193 5182
= 6900 2662
imp 4878 4509
imp 6904 92
imp 6905 92
imp 235 6906
imp 6907 92
imp 6908 92
all 6909
imp 6910 92
imp 6911 92
all 6912
imp 6913 92
imp 4958 5110
imp 6915 92
imp 6916 92
imp 235 6917
imp 6918 92
imp 6919 92
all 6920
imp 6921 92
imp 6922 92
all 6923
imp 6924 92
imp 4969 1560
imp 6925 6926
imp 5164 107
imp 5680 6928
all 6929
spec 6930 8 1646
spec 6927 0 6931
= 115 256
imp 6933 92
imp 6914 6934
mp 6914 1646 1646
intro 6936
intro 6937
mp 6935 1646 6938
intro 6939
dne 6940
mp 6914 6932 6941
mp 4889 6942 5201
refl 256
law 6944
subst 6903 8 0 6943 6945
subst 6901 2661 20 6902 6946
mp 6933 1646 1646
intro 6948
intro 6949
mp 6935 1646 6950
intro 6951
dne 6952
subst 5015 256 20 6947 6953
mp 6899 1646 6954
intro 6955
gen 6956
mp 4893 4978 6957
intro 6958
dne 6959
mp 40 1646 6960
intro 6961
gen 6962
mp 6842 6898 6963
intro 6964
dne 6965
intro 6966
intro 6967
gen 6968
gen 6969
intro 6970
gen 6971
mp 6812 6836 6972
gen 6973
mp 1124 6795 6974
intro 6975
imp 6842 92
= 115 2661
imp 6978 92
imp 4889 6979
imp 6980 92
imp 6981 92
all 6982
imp 6983 92
* 623 20
s 6985
= 10 6986
imp 6987 92
all 6988
imp 6989 92
* 0 6986
+ 6991 8
= 115 6992
imp 6993 92
all 6994
imp 6995 92
imp 6996 92
imp 6990 6997
imp 6998 92
imp 6999 92
all 7000
= 255 247
imp 7002 92
all 7003
imp 7004 92
imp 7005 92
imp 245 7006
imp 7007 92
imp 7008 92
all 7009
imp 7010 92
all 7011
spec 396 8 1646
spec 7012 0 7013
spec 394 115 7014
= 130 2662
imp 7016 92
imp 4969 7017
imp 7018 92
imp 7019 92
all 7020
imp 7021 92
spec 7020 0 1646
= 130 228
imp 7024 92
all 7025
imp 7026 92
imp 7027 92
imp 226 7028
imp 7029 92
= 572 247
imp 7031 92
all 7032
imp 7033 92
imp 7034 92
imp 245 7035
imp 7036 92
= 572 1132
imp 7038 92
all 7039
imp 7040 92
imp 7041 92
imp 1131 7042
imp 7043 92
imp 7037 7044
imp 1205 7045
all 7046
all 7047
= 172 1210
imp 7049 92
all 7050
imp 7051 92
+ 1215 20
= 130 7053
imp 7054 92
all 7055
imp 7056 92
imp 7057 92
imp 7052 7058
imp 7059 92
imp 7060 92
imp 7048 7061
imp 7062 92
imp 7063 92
imp 7030 7064
imp 7065 92
imp 7066 92
all 7067
imp 7068 92
spec 4887 20 1646
s 1735
= 220 7071
imp 7072 92
all 7073
imp 7074 92
* 0 7071
+ 7076 54
= 115 7077
imp 7078 92
all 7079
imp 7080 92
imp 7081 92
imp 7075 7082
imp 7083 92
* 259 130
s 7085
= 914 7086
imp 7087 92
all 7088
imp 7089 92
* 0 7086
+ 7091 912
= 255 7092
imp 7093 92
all 7094
imp 7095 92
imp 7096 92
imp 7090 7097
imp 7098 92
imp 807 7099
imp 1052 7100
all 7101
all 7102
imp 7103 7000
imp 7104 92
imp 7105 92
imp 7084 7106
imp 7107 92
spec 7067 8 1646
mp 7084 1646 1646
= 725 3452
imp 7111 92
all 7112
imp 7113 92
= 10 444
imp 7115 92
all 7116
imp 7117 92
* 0 444
+ 7119 8
= 572 7120
imp 7121 92
all 7122
imp 7123 92
imp 7124 92
imp 7118 7125
imp 7126 92
s 359
* 7128 255
s 7129
= 1127 7130
imp 7131 92
all 7132
imp 7133 92
* 0 7130
+ 7135 1125
= 572 7136
imp 7137 92
all 7138
imp 7139 92
imp 7140 92
imp 7134 7141
imp 7142 92
imp 7127 7143
imp 7114 7144
* 259 572
s 7146
= 1292 7147
imp 7148 92
all 7149
imp 7150 92
* 0 7147
+ 7152 1290
= 579 7153
imp 7154 92
all 7155
imp 7156 92
imp 7157 92
imp 7151 7158
imp 7159 92
imp 588 7160
imp 4924 7161
all 7162
spec 7163 8 1646
spec 7145 0 7164
= 2738 3362
imp 7166 92
all 7167
imp 7168 92
= 725 750
imp 7170 92
all 7171
imp 7172 92
= 725 8
imp 7174 92
all 7175
imp 7176 92
imp 5062 7177
imp 7173 7178
= 622 20
imp 7180 92
all 7181
imp 7182 92
imp 111 1366
imp 7183 7184
all 7185
spec 128 9 1646
spec 7186 572 7187
spec 7179 849 7188
mp 1052 7189 1646
spec 105 572 1646
mp 7169 7190 7191
mp 4657 7165 7192
mp 807 7193 1646
intro 7194
intro 7195
gen 7196
gen 7197
mp 7103 1646 7198
mp 6999 7199 1646
intro 7200
mp 7105 7110 7201
intro 7202
mp 7108 7109 7203
intro 7204
mp 7069 7070 7205
intro 7206
mp 4889 1646 7207
* 4661 20
s 7209
= 980 7210
imp 7211 92
all 7212
imp 7213 92
* 0 7210
+ 7215 978
= 115 7216
imp 7217 92
all 7218
imp 7219 92
imp 7220 92
imp 7214 7221
imp 7222 92
= 622 7210
imp 7224 92
all 7225
imp 7226 92
+ 7215 130
= 115 7228
imp 7229 92
all 7230
imp 7231 92
imp 7232 92
imp 7227 7233
imp 7234 92
* 4813 115
s 7236
= 1337 7237
imp 7238 92
all 7239
imp 7240 92
* 0 7237
+ 7242 255
= 130 7243
imp 7244 92
all 7245
imp 7246 92
imp 7247 92
imp 7241 7248
imp 7249 92
= 10 7237
imp 7251 92
all 7252
imp 7253 92
+ 7242 8
= 130 7255
imp 7256 92
all 7257
imp 7258 92
imp 7259 92
imp 7254 7260
imp 7261 92
imp 7262 5015
imp 7250 7263
* 4928 130
s 7265
= 172 7266
imp 7267 92
all 7268
imp 7269 92
* 0 7266
+ 7271 20
= 255 7272
imp 7273 92
all 7274
imp 7275 92
imp 7276 92
imp 7270 7277
imp 7278 92
= 10 7266
imp 7280 92
all 7281
imp 7282 92
+ 7271 8
= 255 7284
imp 7285 92
all 7286
imp 7287 92
imp 7288 92
imp 7283 7289
imp 7290 92
imp 7291 107
imp 7279 7292
all 7293
= 172 444
imp 7295 92
all 7296
imp 7297 92
+ 7119 20
= 572 7299
imp 7300 92
all 7301
imp 7302 92
imp 7303 92
imp 7298 7304
imp 7305 92
imp 7127 107
imp 7306 7307
all 7308
all 7309
= 579 522
imp 7311 92
all 7312
imp 7313 92
imp 7314 92
imp 520 7315
imp 7316 92
= 579 677
imp 7318 92
all 7319
imp 7320 92
imp 7321 92
imp 676 7322
imp 7323 92
imp 7324 107
imp 7317 7325
all 7326
all 7327
all 7328
spec 690 20 1646
spec 7329 8 7330
spec 7310 621 7331
spec 7294 115 7332
spec 7264 2661 7333
mp 7235 7334 1646
= 1337 623
imp 7336 92
all 7337
imp 7338 92
= 3040 849
imp 7340 92
all 7341
imp 7342 92
* 849 115
s 7344
= 10 7345
imp 7346 92
all 7347
imp 7348 92
* 0 7345
+ 7350 8
= 130 7351
imp 7352 92
all 7353
imp 7354 92
imp 7355 92
imp 7349 7356
imp 7357 92
= 820 7237
imp 7359 92
all 7360
imp 7361 92
+ 7242 818
= 130 7363
imp 7364 92
all 7365
imp 7366 92
imp 7367 92
imp 7362 7368
imp 7369 92
imp 7358 7370
imp 7343 7371
imp 4657 7100
all 7373
spec 7374 130 1646
spec 7372 0 7375
spec 95 621 1646
mp 7339 7376 7377
mp 6999 7378 1646
mp 7223 7335 7379
mp 6978 7208 7380
intro 7381
mp 6981 7023 7382
intro 7383
mp 7022 1646 7384
intro 7385
gen 7386
mp 7001 7015 7387
intro 7388
dne 7389
intro 7390
mp 1036 1646 1646
intro 7392
intro 7393
mp 1038 1646 7394
intro 7395
dne 7396
mp 1036 7391 7397
intro 7398
mp 856 1646 1646
intro 7400
intro 7401
mp 1038 1646 7402
intro 7403
dne 7404
mp 856 7399 7405
intro 7406
mp 1039 1646 1646
intro 7408
intro 7409
mp 1041 1646 7410
intro 7411
dne 7412
mp 1039 7407 7413
intro 7414
mp 235 1646 1646
intro 7416
intro 7417
mp 1041 1646 7418
intro 7419
dne 7420
mp 235 7415 7421
intro 7422
mp 1042 7423 1646
mp 6984 1646 7424
intro 7425
gen 7426
mp 1044 1646 7427
intro 7428
dne 7429
mp 6977 1646 7430
intro 7431
gen 7432
mp 1047 1646 7433
intro 7434
dne 7435
intro 7436
gen 7437
gen 7438
gen 7439
mp 1094 6976 7440
intro 7441
= 8 54
= 20 54
= 622 7071
imp 7445 92
all 7446
imp 7447 92
+ 7076 130
= 115 7449
imp 7450 92
all 7451
imp 7452 92
imp 7453 92
imp 7448 7454
imp 7455 92
= 10 7071
imp 7457 92
all 7458
imp 7459 92
+ 7076 8
= 115 7461
imp 7462 92
all 7463
imp 7464 92
imp 7465 92
imp 7460 7466
imp 7467 92
imp 7468 1930
imp 7456 7469
s 1751
= 172 7471
imp 7472 92
all 7473
imp 7474 92
* 0 7471
+ 7476 20
= 130 7477
imp 7478 92
all 7479
imp 7480 92
imp 7481 92
imp 7475 7482
imp 7483 92
= 10 7471
imp 7485 92
all 7486
imp 7487 92
+ 7476 8
= 130 7489
imp 7490 92
all 7491
imp 7492 92
imp 7493 92
imp 7488 7494
imp 7495 92
imp 7496 107
imp 7484 7497
all 7498
= 572 522
imp 7500 92
all 7501
imp 7502 92
imp 7503 92
imp 520 7504
imp 7505 92
= 572 677
imp 7507 92
all 7508
imp 7509 92
imp 7510 92
imp 676 7511
imp 7512 92
imp 7513 107
imp 7506 7514
all 7515
all 7516
all 7517
spec 690 8 1646
spec 7518 0 7519
spec 688 1 7520
spec 7499 20 7521
spec 7470 54 7522
mp 1008 7523 1646
mp 235 7524 1646
intro 7525
mp 1008 1646 1646
intro 7527
intro 7528
mp 1010 1646 7529
intro 7530
dne 7531
mp 1008 7526 7532
intro 7533
mp 996 1646 1646
intro 7535
intro 7536
mp 1010 1646 7537
intro 7538
dne 7539
mp 996 7534 7540
intro 7541
mp 1011 1646 1646
intro 7543
intro 7544
mp 1013 1646 7545
intro 7546
dne 7547
mp 1011 7542 7548
intro 7549
mp 1013 1646 7418
intro 7551
dne 7552
mp 235 7550 7553
intro 7554
mp 1014 7555 1646
mp 7444 1646 7556
intro 7557
gen 7558
mp 1016 1646 7559
intro 7560
dne 7561
mp 7443 1646 7562
intro 7563
gen 7564
mp 1019 1646 7565
intro 7566
dne 7567
intro 7568
gen 7569
gen 7570
mp 1024 7442 7571
intro 7572
= 2650 20
imp 7574 92
all 7575
imp 7576 92
= 116 151
imp 7578 92
all 7579
imp 7580 92
= 131 149
imp 7582 92
all 7583
imp 7584 92
= 150 8
imp 7586 92
all 7587
imp 7588 92
imp 7589 695
imp 7585 7590
= 1280 20
imp 7592 92
all 7593
imp 7594 92
imp 111 5001
imp 7595 7596
all 7597
spec 128 20 1646
spec 7598 73 7599
spec 7591 8 7600
= 131 5902
imp 7602 92
all 7603
imp 7604 92
imp 305 7605
spec 335 20 1646
spec 7606 0 7607
spec 4016 0 4017
mp 100 7609 4120
subst 194 1 0 1646 2584
mp 194 1646 7611
intro 7612
mp 4014 7610 7613
mp 305 7608 7614
mp 7581 7601 7615
= 151 0
imp 7617 7589
spec 113 73 1646
spec 7618 8 7619
mp 970 7620 1646
mp 7577 7616 7621
intro 7622
* 20 1
mul0 20
law 7625
= 151 314
refl 73
law 7628
subst 7627 0 1 1646 7629
subst 7617 7624 1 7626 7630
= 0 151
subst 7632 73 8 1646 7629
subst 1560 73 1 7631 7633
mp 910 1646 7634
intro 7635
mp 195 7623 7636
mp 120 1646 7637
intro 7638
gen 7639
mp 972 1646 7640
intro 7641
dne 7642
intro 7643
intro 7644
gen 7645
gen 7646
mp 977 7573 7647
intro 7648
mp 960 1646 1646
intro 7650
intro 7651
mp 962 1646 7652
intro 7653
dne 7654
mp 957 1646 1646
intro 7656
intro 7657
mp 959 7655 7658
intro 7659
dne 7660
mp 904 7661 1646
mp 301 7662 1646
intro 7663
intro 7664
intro 7665
gen 7666
gen 7667
gen 7668
mp 969 7649 7669
intro 7670
imp 207 92
spec 619 0 1646
spec 618 8 7673
mp 7672 7674 1646
mp 189 1646 7675
intro 7676
dne 7677
intro 7678
gen 7679
gen 7680
mp 900 7671 7681
intro 7682
imp 1048 92
all 7684
imp 7685 92
imp 894 7686
all 7687
imp 1020 92
all 7689
imp 7690 92
ind 894
spec 7689 54 1646
spec 290 0 1646
mp 290 7693 7694
intro 7695
mp 7691 7692 7696
imp 4715 92
all 7698
imp 7699 92
* 0 20
spec 7698 7701 1646
* 115 572
s 7703
+ 7704 0
= 7705 4663
imp 7706 92
all 7707
imp 7708 92
+ 4668 7703
= 20 7710
imp 7711 92
all 7712
imp 7713 92
imp 7714 92
imp 7709 7715
imp 7716 92
imp 7717 92
imp 4691 7718
imp 7719 92
imp 7720 92
imp 235 7721
imp 7722 92
imp 7723 92
all 7724
imp 7725 92
imp 7726 92
all 7727
imp 7728 92
imp 1082 7729
* 115 579
s 7731
+ 7732 0
= 7733 862
imp 7734 92
all 7735
imp 7736 92
+ 867 7731
= 20 7738
imp 7739 92
all 7740
imp 7741 92
imp 7742 92
imp 7737 7743
imp 7744 92
imp 7745 92
imp 5775 7746
imp 7747 92
imp 7748 92
imp 235 7749
imp 7750 92
imp 7751 92
all 7752
imp 7753 92
imp 7754 92
all 7755
imp 7756 92
imp 1154 7757
all 7758
spec 890 20 1646
spec 7759 8 7760
spec 7730 0 7761
mp 848 7762 1646
mp 887 7702 7763
intro 7764
mp 7700 1646 7765
intro 7766
gen 7767
mp 893 1646 7768
intro 7769
dne 7770
intro 7771
gen 7772
mp 7688 7697 7773
gen 7774
mp 896 7683 7775
intro 7776
* 130 572
s 7778
+ 7779 0
= 7780 4663
imp 7781 92
all 7782
imp 7783 92
+ 4668 7778
= 20 7785
imp 7786 92
all 7787
imp 7788 92
imp 7789 92
imp 7784 7790
imp 7791 92
imp 7792 92
imp 4691 7793
imp 7794 92
imp 7795 92
imp 235 7796
imp 7797 92
imp 7798 92
all 7799
imp 7800 92
imp 7801 92
all 7802
imp 7803 92
* 255 579
s 7805
+ 7806 0
= 7807 4815
imp 7808 92
all 7809
imp 7810 92
+ 4820 7805
= 20 7812
imp 7813 92
all 7814
imp 7815 92
imp 7816 92
imp 7811 7817
imp 7818 92
imp 7819 92
imp 4896 7820
imp 7821 92
imp 7822 92
imp 235 7823
imp 7824 92
imp 7825 92
all 7826
imp 7827 92
imp 7828 92
all 7829
imp 7830 92
= 10 441
imp 7832 92
all 7833
imp 7834 92
* 0 441
+ 7836 8
= 572 7837
imp 7838 92
all 7839
imp 7840 92
imp 7841 92
imp 7835 7842
imp 7843 92
imp 7844 254
imp 4809 7845
all 7846
all 7847
imp 7848 92
imp 7819 7849
imp 7850 92
imp 7851 92
all 7852
imp 7853 92
imp 7854 92
all 7855
imp 588 254
imp 4924 7857
all 7858
all 7859
imp 7860 92
imp 4943 7861
imp 7862 92
imp 7863 92
all 7864
imp 7865 92
imp 7866 92
all 7867
imp 7868 92
* 20 130
= 783 752
imp 7871 92
all 7872
imp 7873 92
imp 7874 92
imp 749 7875
imp 7876 92
imp 7877 254
imp 743 7878
all 7879
all 7880
imp 7881 92
imp 739 7882
imp 7883 92
imp 7884 92
all 7885
imp 7886 92
imp 7887 92
all 7888
imp 7889 92
all 7890
all 7891
spec 775 8 1646
spec 7892 0 7893
spec 773 359 7894
spec 7869 7870 7895
* 572 750
s 7897
+ 7898 0
= 7899 4930
imp 7900 92
all 7901
imp 7902 92
+ 4935 7897
= 20 7904
imp 7905 92
all 7906
imp 7907 92
imp 7908 92
imp 7903 7909
imp 7910 92
imp 7911 92
imp 4927 7912
imp 7913 92
imp 7914 92
imp 235 7915
imp 7916 92
imp 7917 92
all 7918
imp 7919 92
imp 7920 92
all 7921
imp 7922 92
imp 5442 2936
all 7924
all 7925
* 579 783
s 7927
+ 7928 0
= 7929 5448
imp 7930 92
all 7931
imp 7932 92
+ 5453 7927
= 20 7934
imp 7935 92
all 7936
imp 7937 92
imp 7938 92
imp 7933 7939
imp 7940 92
imp 7941 92
imp 7926 7942
imp 7943 92
imp 7944 92
imp 235 7945
imp 7946 92
imp 7947 92
all 7948
imp 7949 92
imp 7950 92
all 7951
imp 7952 92
= 115 228
imp 7954 92
all 7955
imp 7956 92
imp 7957 92
imp 226 7958
imp 7959 92
= 255 1297
imp 7961 92
all 7962
imp 7963 92
imp 7964 92
imp 1296 7965
imp 7966 92
imp 7008 7967
imp 4924 7968
all 7969
all 7970
= 115 7904
imp 7972 92
all 7973
imp 7974 92
imp 7975 92
imp 7903 7976
imp 7977 92
imp 7978 92
imp 7971 7979
imp 7980 92
imp 7981 92
imp 7960 7982
imp 7983 92
imp 7984 92
all 7985
imp 7986 92
spec 7951 8 1646
spec 7985 0 1646
= 220 7471
imp 7990 92
all 7991
imp 7992 92
+ 7476 54
= 130 7994
imp 7995 92
all 7996
imp 7997 92
imp 7998 92
imp 7993 7999
imp 8000 92
= 292 849
imp 8002 92
all 8003
imp 8004 92
= 292 3362
imp 8006 92
all 8007
imp 8008 92
s 1768
= 10 8010
imp 8011 92
all 8012
imp 8013 92
* 0 8010
+ 8015 8
= 255 8016
imp 8017 92
all 8018
imp 8019 92
imp 8020 92
imp 8014 8021
imp 8022 92
imp 8023 7468
imp 8009 8024
spec 7847 1 1646
spec 8025 54 8026
spec 296 255 1646
mp 8005 8027 8028
mp 8001 8029 1646
mp 235 1646 8030
= 8 579
imp 8032 92
* 259 255
s 8034
= 1127 8035
imp 8036 92
all 8037
imp 8038 92
* 0 8035
+ 8040 1125
= 572 8041
imp 8042 92
all 8043
imp 8044 92
imp 8045 92
imp 8039 8046
imp 8047 92
+ 259 0
= 8049 3452
imp 8050 92
all 8051
imp 8052 92
+ 7128 0
= 8054 3536
imp 8055 92
all 8056
imp 8057 92
* 7128 572
s 8059
= 10 8060
imp 8061 92
all 8062
imp 8063 92
* 0 8060
+ 8065 8
= 579 8066
imp 8067 92
all 8068
imp 8069 92
imp 8070 92
imp 8064 8071
imp 8072 92
* 7128 130
s 8074
= 10 8075
imp 8076 92
all 8077
imp 8078 92
* 0 8075
+ 8080 8
= 255 8081
imp 8082 92
all 8083
imp 8084 92
imp 8085 92
imp 8079 8086
imp 8087 92
imp 8073 8088
imp 8058 8089
* 0 750
imp 759 7844
imp 5442 8092
all 8093
spec 8094 9 1646
spec 8090 8091 8095
= 8054 9
imp 8097 92
all 8098
imp 8099 92
imp 7177 8100
spec 178 9 1646
spec 8101 579 8102
mp 1205 8103 1646
mp 8053 8096 8104
= 725 783
imp 8106 92
all 8107
imp 8108 92
* 359 572
s 8110
= 10 8111
imp 8112 92
all 8113
imp 8114 92
* 0 8111
+ 8116 8
= 579 8117
imp 8118 92
all 8119
imp 8120 92
imp 8121 92
imp 8115 8122
imp 8123 92
= 1292 8060
imp 8125 92
all 8126
imp 8127 92
+ 8065 1290
= 579 8129
imp 8130 92
all 8131
imp 8132 92
imp 8133 92
imp 8128 8134
imp 8135 92
imp 8124 8136
imp 8109 8137
* 259 579
s 8139
= 2923 8140
imp 8141 92
all 8142
imp 8143 92
* 0 8140
+ 8145 2921
= 750 8146
imp 8147 92
all 8148
imp 8149 92
imp 8150 92
imp 8144 8151
imp 8152 92
imp 759 8153
imp 3448 8154
all 8155
spec 8156 8 1646
spec 8138 0 8157
mp 1205 8158 1646
all 8094
imp 5487 793
all 8161
all 8162
= 725 3536
imp 8164 92
all 8165
imp 8166 92
imp 684 8124
imp 8167 8168
imp 8163 8169
s 3005
= 172 8171
imp 8172 92
all 8173
imp 8174 92
* 171 783
s 8176
= 10 8177
imp 8178 92
all 8179
imp 8180 92
* 0 8177
+ 8182 8
= 1289 8183
imp 8184 92
all 8185
imp 8186 92
imp 8187 92
imp 8181 8188
imp 8189 92
imp 8190 759
imp 8175 8191
all 8192
all 8193
imp 7844 759
imp 5442 8195
imp 8194 8196
all 8197
* 171 1289
s 8199
= 10 8200
imp 8201 92
all 8202
imp 8203 92
* 0 8200
+ 8205 8
= 2920 8206
imp 8207 92
all 8208
imp 8209 92
imp 8210 92
imp 8204 8211
imp 8212 92
imp 8213 792
imp 571 8214
all 8215
all 8216
imp 588 792
imp 800 8218
imp 8217 8219
all 8220
all 8221
* 171 2920
s 8223
= 10 8224
imp 8225 92
all 8226
imp 8227 92
* 0 8224
+ 8229 8
= 3005 8230
imp 8231 92
all 8232
imp 8233 92
imp 8234 92
imp 8228 8235
imp 8236 92
= 1289 581
imp 8238 92
all 8239
imp 8240 92
imp 8241 92
imp 578 8242
imp 8243 92
imp 8237 8244
imp 571 8245
all 8246
all 8247
= 750 703
imp 8249 92
all 8250
imp 8251 92
imp 8252 92
imp 701 8253
imp 8254 92
imp 8255 8190
imp 800 8256
imp 8248 8257
all 8258
all 8259
all 8260
* 171 3005
s 8262
= 10 8263
imp 8264 92
all 8265
imp 8266 92
* 0 8263
+ 8268 8
= 3118 8269
imp 8270 92
all 8271
imp 8272 92
imp 8273 92
imp 8267 8274
imp 8275 92
imp 8276 588
imp 571 8277
all 8278
all 8279
imp 807 8213
imp 800 8281
imp 8280 8282
all 8283
all 8284
all 8285
all 8286
= 3226 785
imp 8288 92
all 8289
imp 8290 92
imp 8291 92
imp 782 8292
imp 8293 92
imp 8294 588
imp 571 8295
all 8296
all 8297
= 3005 581
imp 8299 92
all 8300
imp 8301 92
imp 8302 92
imp 578 8303
imp 8304 92
imp 807 8305
imp 800 8306
imp 8298 8307
all 8308
all 8309
all 8310
all 8311
all 8312
spec 816 255 1646
spec 8313 130 8314
spec 8287 115 8315
spec 8261 20 8316
spec 8222 3362 8317
spec 8198 8 8318
spec 8170 0 8319
mp 8160 8320 1646
mp 4809 8321 1646
mp 254 8322 1646
mp 7844 8159 8323
mp 8048 8105 8324
intro 8325
= 28 750
imp 8327 92
all 8328
imp 8329 92
imp 1560 92
imp 8331 7177
imp 124 8332
spec 213 8 1646
spec 8333 579 8334
= 725 9
imp 8336 92
all 8337
imp 8338 92
imp 8339 124
spec 328 8 1646
spec 8340 579 8341
mp 4809 8342 1646
mp 8330 8335 8343
mp 8033 8344 1646
mp 1205 8326 8345
mp 1139 1646 8346
intro 8347
* 20 1289
s 8349
+ 8350 0
s 9
* 8352 130
s 8353
= 8351 8354
imp 8355 92
all 8356
imp 8357 92
* 0 8354
+ 8359 8349
= 255 8360
imp 8361 92
all 8362
imp 8363 92
imp 8364 92
imp 8358 8365
imp 8366 92
subst 4046 8 579 1646 4118
* 5491 130
s 8369
= 1292 8370
imp 8371 92
all 8372
imp 8373 92
* 0 8370
+ 8375 1290
= 255 8376
imp 8377 92
all 8378
imp 8379 92
imp 8380 92
imp 8374 8381
imp 8382 92
* 3452 115
s 8384
= 10 8385
imp 8386 92
all 8387
imp 8388 92
* 0 8385
+ 8390 8
= 130 8391
imp 8392 92
all 8393
imp 8394 92
imp 8395 92
imp 8389 8396
imp 8397 92
= 3394 8385
imp 8399 92
all 8400
imp 8401 92
+ 8390 579
= 130 8403
imp 8404 92
all 8405
imp 8406 92
imp 8407 92
imp 8402 8408
imp 8409 92
* 3536 130
s 8411
= 3484 8412
imp 8413 92
all 8414
imp 8415 92
* 0 8412
+ 8417 750
= 255 8418
imp 8419 92
all 8420
imp 8421 92
imp 8422 92
imp 8416 8423
imp 8424 92
= 10 8412
imp 8426 92
all 8427
imp 8428 92
+ 8417 8
= 255 8430
imp 8431 92
all 8432
imp 8433 92
imp 8434 92
imp 8429 8435
imp 8436 92
= 579 0
imp 8437 8438
imp 8425 8439
* 5438 255
s 8441
= 172 8442
imp 8443 92
all 8444
imp 8445 92
* 0 8442
+ 8447 20
= 572 8448
imp 8449 92
all 8450
imp 8451 92
imp 8452 92
imp 8446 8453
imp 8454 92
= 10 8442
imp 8456 92
all 8457
imp 8458 92
+ 8447 8
= 572 8460
imp 8461 92
all 8462
imp 8463 92
imp 8464 92
imp 8459 8465
imp 8466 92
imp 8467 107
imp 8455 8468
all 8469
= 172 8111
imp 8471 92
all 8472
imp 8473 92
+ 8116 20
= 579 8475
imp 8476 92
all 8477
imp 8478 92
imp 8479 92
imp 8474 8480
imp 8481 92
imp 8124 107
imp 8482 8483
all 8484
all 8485
= 750 522
imp 8487 92
all 8488
imp 8489 92
imp 8490 92
imp 520 8491
imp 8492 92
= 750 677
imp 8494 92
all 8495
imp 8496 92
imp 8497 92
imp 676 8498
imp 8499 92
imp 8500 107
imp 8493 8501
all 8502
all 8503
all 8504
spec 690 115 1646
spec 8505 20 8506
spec 8486 579 8507
spec 8470 572 8508
spec 8440 0 8509
* 3452 255
s 8511
= 3394 8512
imp 8513 92
all 8514
imp 8515 92
* 0 8512
+ 8517 579
= 572 8518
imp 8519 92
all 8520
imp 8521 92
imp 8522 92
imp 8516 8523
imp 8524 92
= 3484 3452
imp 8526 92
all 8527
imp 8528 92
= 3537 3536
imp 8530 92
all 8531
imp 8532 92
* 3536 572
s 8534
= 10 8535
imp 8536 92
all 8537
imp 8538 92
* 0 8535
+ 8540 8
= 579 8541
imp 8542 92
all 8543
imp 8544 92
imp 8545 92
imp 8539 8546
imp 8547 92
imp 8548 8437
imp 8533 8549
spec 8094 579 1646
spec 8550 572 8551
spec 95 3362 1646
mp 8529 8552 8553
mp 8525 8554 1646
mp 8410 8510 8555
= 172 485
imp 8557 92
all 8558
imp 8559 92
* 0 485
+ 8561 20
= 255 8562
imp 8563 92
all 8564
imp 8565 92
imp 8566 92
imp 8560 8567
imp 8568 92
subst 8569 8 579 1646 1646
mp 8398 8556 8570
subst 8383 572 0 8571 1646
subst 8367 579 8 8368 8572
mp 1139 1646 8573
intro 8574
mp 8033 8348 8575
intro 8576
dne 8577
intro 8578
intro 8579
gen 8580
gen 8581
mp 4896 1646 8582
mp 7819 8583 1646
intro 8584
mp 7822 8031 8585
intro 8586
mp 7825 7989 8587
intro 8588
mp 7987 7988 8589
intro 8590
intro 8591
mp 7848 1646 1646
intro 8593
intro 8594
mp 7850 1646 8595
intro 8596
dne 8597
mp 7848 8592 8598
intro 8599
mp 7819 1646 1646
intro 8601
intro 8602
mp 7850 1646 8603
intro 8604
dne 8605
mp 7819 8600 8606
intro 8607
mp 7851 8608 1646
mp 7953 1646 8609
intro 8610
gen 8611
mp 7853 1646 8612
intro 8613
dne 8614
mp 7923 1646 8615
intro 8616
gen 8617
mp 7856 7896 8618
intro 8619
dne 8620
intro 8621
mp 739 1646 1646
intro 8623
intro 8624
mp 838 1646 8625
intro 8626
dne 8627
mp 739 8622 8628
intro 8629
mp 836 1646 1646
intro 8631
intro 8632
mp 838 1646 8633
intro 8634
dne 8635
mp 836 8630 8636
intro 8637
mp 839 1646 1646
intro 8639
intro 8640
mp 841 1646 8641
intro 8642
dne 8643
mp 839 8638 8644
intro 8645
mp 841 1646 7418
intro 8647
dne 8648
mp 235 8646 8649
intro 8650
mp 842 8651 1646
mp 7831 1646 8652
intro 8653
gen 8654
mp 844 1646 8655
intro 8656
dne 8657
mp 7804 1646 8658
intro 8659
gen 8660
mp 847 1646 8661
intro 8662
dne 8663
intro 8664
gen 8665
gen 8666
gen 8667
mp 891 7777 8668
intro 8669
* 359 579
s 8671
= 10 8672
imp 8673 92
all 8674
imp 8675 92
* 0 8672
+ 8677 8
= 750 8678
imp 8679 92
all 8680
imp 8681 92
imp 8682 92
imp 8676 8683
imp 8684 92
imp 8685 92
all 8686
imp 792 92
all 8688
imp 8689 92
= 1289 247
imp 8691 92
all 8692
imp 8693 92
imp 8694 92
imp 245 8695
imp 8696 92
imp 8697 92
all 8698
imp 8699 92
all 8700
spec 396 572 1646
spec 8701 255 8702
spec 8690 8 8703
= 172 8672
imp 8705 92
all 8706
imp 8707 92
+ 8677 20
= 750 8709
imp 8710 92
all 8711
imp 8712 92
imp 8713 92
imp 8708 8714
imp 8715 92
* 621 750
s 8717
= 10 8718
imp 8719 92
all 8720
imp 8721 92
* 0 8718
+ 8723 8
= 783 8724
imp 8725 92
all 8726
imp 8727 92
imp 8728 92
imp 8722 8729
imp 8730 92
* 621 572
s 8732
= 172 8733
imp 8734 92
all 8735
imp 8736 92
* 0 8733
+ 8738 20
= 579 8739
imp 8740 92
all 8741
imp 8742 92
imp 8743 92
imp 8737 8744
imp 8745 92
= 10 8733
imp 8747 92
all 8748
imp 8749 92
+ 8738 8
= 579 8751
imp 8752 92
all 8753
imp 8754 92
imp 8755 92
imp 8750 8756
imp 8757 92
imp 8758 107
imp 8746 8759
* 623 579
s 8761
= 172 8762
imp 8763 92
all 8764
imp 8765 92
* 0 8762
+ 8767 20
= 750 8768
imp 8769 92
all 8770
imp 8771 92
imp 8772 92
imp 8766 8773
imp 8774 92
= 10 8762
imp 8776 92
all 8777
imp 8778 92
+ 8767 8
= 750 8780
imp 8781 92
all 8782
imp 8783 92
imp 8784 92
imp 8779 8785
imp 8786 92
imp 8787 107
imp 8775 8788
all 8789
* 359 750
s 8791
= 172 8792
imp 8793 92
all 8794
imp 8795 92
* 0 8792
+ 8797 20
= 783 8798
imp 8799 92
all 8800
imp 8801 92
imp 8802 92
imp 8796 8803
imp 8804 92
= 10 8792
imp 8806 92
all 8807
imp 8808 92
+ 8797 8
= 783 8810
imp 8811 92
all 8812
imp 8813 92
imp 8814 92
imp 8809 8815
imp 8816 92
imp 8817 107
imp 8805 8818
all 8819
all 8820
= 1289 522
imp 8822 92
all 8823
imp 8824 92
imp 8825 92
imp 520 8826
imp 8827 92
= 1289 677
imp 8829 92
all 8830
imp 8831 92
imp 8832 92
imp 676 8833
imp 8834 92
imp 8835 107
imp 8828 8836
all 8837
all 8838
all 8839
spec 690 255 1646
spec 8840 130 8841
spec 8821 20 8842
spec 8790 0 8843
spec 8760 8 8844
= 725 130
imp 8846 92
all 8847
imp 8848 92
= 622 255
imp 8850 92
all 8851
imp 8852 92
imp 8731 8758
imp 8853 8854
imp 743 8191
all 8856
spec 8857 20 1646
spec 8855 0 8858
mp 8849 8859 1646
mp 8685 8860 1646
mp 7127 8845 8861
mp 7306 8862 1646
subst 8731 0 8 8863 1646
mp 8716 1646 8864
intro 8865
gen 8866
mp 8687 8704 8867
intro 8868
dne 8869
intro 8870
intro 8871
intro 8872
gen 8873
gen 8874
gen 8875
gen 8876
gen 8877
gen 8878
gen 8879
mp 817 8670 8880
intro 8881
imp 424 344
imp 305 8883
all 8884
+ 255 20
+ 8886 0
= 8887 8
imp 8888 92
all 8889
imp 8890 92
imp 8891 92
imp 8885 8892
imp 8893 92
imp 8894 92
imp 305 8895
imp 8896 92
imp 8897 92
all 8898
+ 572 115
+ 8900 0
= 8901 8
imp 8902 92
all 8903
imp 8904 92
imp 8905 92
imp 347 8906
imp 8907 92
imp 8908 92
imp 305 8909
imp 8910 92
imp 8911 92
all 8912
imp 8913 92
spec 357 116 1646
spec 8914 8 8915
imp 792 254
imp 1052 8917
all 8918
all 8919
imp 8920 92
imp 1106 8921
imp 8922 92
imp 8923 92
all 8924
imp 8925 92
imp 8926 92
all 8927
imp 8928 92
imp 759 710
imp 743 8930
all 8931
all 8932
imp 8933 92
all 8934
imp 1336 344
imp 305 8936
all 8937
imp 792 710
imp 1052 8939
all 8940
all 8941
imp 8942 92
all 8943
imp 8944 92
imp 4284 8945
imp 8938 8946
imp 305 8947
imp 8190 710
imp 571 8949
all 8950
all 8951
imp 8952 92
all 8953
imp 8954 92
imp 3753 8955
imp 347 8956
imp 305 8957
all 8958
= 2920 581
imp 8960 92
all 8961
imp 8962 92
imp 8963 92
imp 578 8964
imp 8965 92
imp 8966 710
imp 571 8967
all 8968
all 8969
imp 8970 92
all 8971
imp 8972 92
imp 5062 8973
imp 347 8974
imp 305 8975
all 8976
all 8977
spec 723 130 1646
spec 8978 115 8979
spec 8959 20 8980
spec 8948 0 8981
mp 305 8982 1646
mp 8885 8983 1646
= 1280 8886
imp 8985 92
all 8986
imp 8987 92
= 2787 8900
imp 8989 92
all 8990
imp 8991 92
imp 8905 4284
imp 8992 8993
= 2738 20
imp 8995 92
all 8996
imp 8997 92
imp 111 3753
imp 8998 8999
all 9000
spec 128 130 1646
spec 9001 2600 9002
spec 8994 0 9003
= 2600 2600
spec 8986 8 1646
refl 2600
law 9007
mp 9005 9006 9008
intro 9009
mp 8988 9004 9010
mp 8891 9011 1646
mp 5001 8984 9012
imp 8190 254
imp 1205 9014
all 9015
all 9016
imp 9017 92
imp 4480 9018
imp 9019 92
imp 9020 92
all 9021
imp 9022 92
imp 9023 92
all 9024
imp 9025 92
* 623 115
s 9027
= 622 9028
imp 9029 92
all 9030
imp 9031 92
* 0 9028
+ 9033 130
= 8 9034
imp 9035 92
all 9036
imp 9037 92
imp 9038 92
imp 9032 9039
imp 9040 92
= 130 7837
imp 9042 92
all 9043
imp 9044 92
imp 9045 92
imp 7835 9046
imp 9047 92
= 115 7837
imp 9049 92
all 9050
imp 9051 92
imp 9052 92
imp 7835 9053
imp 9054 92
imp 9048 9055
imp 1052 9056
all 9057
all 9058
imp 9059 92
imp 9041 9060
imp 9061 92
imp 9062 92
all 9063
imp 1336 476
imp 305 9065
all 9066
imp 3039 557
imp 305 9068
all 9069
* 849 130
s 9071
= 172 9072
imp 9073 92
all 9074
imp 9075 92
* 0 9072
+ 9077 20
= 8 9078
imp 9079 92
all 9080
imp 9081 92
imp 9082 92
imp 9076 9083
imp 9084 92
= 255 581
imp 9086 92
all 9087
imp 9088 92
imp 9089 92
imp 578 9090
imp 9091 92
imp 9092 595
imp 1205 9093
all 9094
all 9095
imp 9096 92
imp 9085 9097
imp 9098 92
imp 9099 92
all 9100
imp 9101 92
imp 340 9102
imp 9070 9103
imp 553 9104
imp 340 428
imp 305 9106
all 9107
= 8 7299
imp 9109 92
all 9110
imp 9111 92
imp 9112 92
imp 7298 9113
imp 9114 92
= 572 752
imp 9116 92
all 9117
imp 9118 92
imp 9119 92
imp 749 9120
imp 9121 92
= 115 752
imp 9123 92
all 9124
imp 9125 92
imp 9126 92
imp 749 9127
imp 9128 92
imp 9122 9129
imp 571 9130
all 9131
all 9132
imp 9133 92
imp 9115 9134
imp 9135 92
imp 9136 92
all 9137
imp 9138 92
imp 424 9139
imp 9108 9140
imp 420 9141
all 9142
spec 611 0 1646
spec 610 8 9144
spec 9143 115 9145
spec 9105 20 9146
mp 301 9147 1646
mp 9067 9148 1646
= 8901 20
imp 9150 92
all 9151
imp 9152 92
= 116 8900
imp 9154 92
all 9155
imp 9156 92
+ 579 130
= 131 9158
imp 9159 92
all 9160
imp 9161 92
+ 9158 0
= 9163 8
imp 9164 92
all 9165
imp 9166 92
imp 9167 695
imp 9162 9168
spec 7598 8886 7599
spec 9169 8 9170
+ 20 255
= 9172 8886
spec 9155 255 1646
spec 6537 255 6538
mp 9173 9174 9175
intro 9176
mp 9157 9171 9177
mp 9153 9178 1646
mp 120 9149 9179
= 3040 3364
imp 9181 92
all 9182
imp 9183 92
+ 3369 572
= 20 9185
imp 9186 92
all 9187
imp 9188 92
imp 9189 92
imp 9184 9190
imp 9191 92
imp 8213 254
imp 3358 9193
all 9194
all 9195
imp 9196 92
imp 9192 9197
imp 9198 92
imp 9199 92
all 9200
imp 9201 92
imp 9202 92
all 9203
imp 9204 92
spec 9203 0 1646
imp 792 9055
imp 1052 9207
all 9208
all 9209
imp 9210 92
imp 9041 9211
imp 9212 92
spec 9021 20 1646
mp 9041 1646 1646
= 255 8117
imp 9216 92
all 9217
imp 9218 92
imp 9219 92
imp 8115 9220
imp 9221 92
= 130 8117
imp 9223 92
all 9224
imp 9225 92
imp 9226 92
imp 8115 9227
imp 9228 92
imp 9222 9229
imp 7173 9230
= 255 752
imp 9232 92
all 9233
imp 9234 92
imp 9235 92
imp 749 9236
imp 9237 92
imp 9122 9238
imp 3358 9239
all 9240
spec 9241 8 1646
spec 9231 0 9242
mp 1052 9243 1646
* 359 783
s 9245
= 10 9246
imp 9247 92
all 9248
imp 9249 92
* 0 9246
+ 9251 8
= 1289 9252
imp 9253 92
all 9254
imp 9255 92
imp 9256 92
imp 9250 9257
imp 9258 92
imp 9259 9222
imp 7173 9260
imp 8213 9122
imp 3358 9262
all 9263
spec 9264 8 1646
spec 9261 0 9265
mp 1052 9266 1646
mp 792 9267 1646
mp 9048 9244 9268
intro 9269
intro 9270
gen 9271
gen 9272
mp 9210 9215 9273
intro 9274
mp 9213 9214 9275
intro 9276
mp 9023 9206 9277
intro 9278
intro 9279
mp 9059 1646 1646
intro 9281
intro 9282
mp 9061 1646 9283
intro 9284
dne 9285
mp 9059 9280 9286
intro 9287
intro 9215
intro 9289
mp 9061 1646 9290
intro 9291
dne 9292
mp 9041 9288 9293
intro 9294
mp 9062 9295 1646
mp 9205 1646 9296
intro 9297
gen 9298
mp 9064 9180 9299
intro 9300
dne 9301
mp 9026 1646 9302
intro 9303
gen 9304
mp 8935 9013 9305
intro 9306
dne 9307
intro 9308
mp 8891 1646 1646
intro 9310
intro 9311
mp 8893 1646 9312
intro 9313
dne 9314
mp 8891 9309 9315
intro 9316
mp 8885 1646 1646
intro 9318
intro 9319
mp 8893 1646 9320
intro 9321
dne 9322
mp 8885 9317 9323
intro 9324
mp 8894 1646 1646
intro 9326
intro 9327
mp 8896 1646 9328
intro 9329
dne 9330
mp 8894 9325 9331
intro 9332
mp 305 1646 1646
intro 9334
intro 9335
mp 8896 1646 9336
intro 9337
dne 9338
mp 305 9333 9339
intro 9340
mp 8897 9341 1646
mp 8929 1646 9342
intro 9343
gen 9344
mp 8899 8916 9345
intro 9346
dne 9347
gen 9348
gen 9349
gen 9350
gen 9351
mp 776 8882 9352
intro 9353
= 172 130
imp 9355 92
all 9356
imp 9357 92
imp 759 9055
imp 9358 9359
all 9360
all 9361
imp 9362 92
all 9363
imp 9364 92
imp 340 9365
all 9366
= 28 20
imp 9368 92
all 9369
imp 9370 92
spec 9366 8 1646
spec 95 8 1646
mp 9371 9372 9373
intro 9374
= 172 621
imp 9376 92
all 9377
imp 9378 92
imp 9379 9359
all 9380
all 9381
imp 9382 92
all 9383
imp 9384 92
imp 483 9385
imp 9366 9386
all 9387
= 5 20
imp 9389 92
all 9390
imp 9391 92
imp 239 711
all 9393
all 9394
imp 9395 92
all 9396
imp 9397 92
imp 9392 9398
ind 9366
= 1 247
imp 9401 92
all 9402
imp 9403 92
imp 9404 92
imp 245 9405
imp 9406 92
imp 7844 9407
imp 239 9408
all 9409
all 9410
spec 9396 1 1646
= 172 20
imp 9413 92
all 9414
imp 9415 92
spec 184 8 1646
= 725 1
imp 9418 92
all 9419
imp 9420 92
imp 100 7177
imp 9421 9422
spec 7186 1 7187
spec 9423 8 9424
mp 239 9425 1646
spec 100 8 1646
mp 9392 9426 9427
mp 9416 9417 9428
intro 9429
dne 9430
intro 9431
intro 9432
gen 9433
gen 9434
mp 9411 9412 9435
intro 9436
intro 9437
mp 9399 9400 9438
mp 340 1646 1646
= 172 623
imp 9441 92
all 9442
imp 9443 92
imp 792 595
imp 9444 9445
all 9446
all 9447
imp 9448 92
all 9449
imp 9450 92
imp 8124 92
all 9452
imp 759 92
all 9454
imp 9455 92
= 783 247
imp 9457 92
all 9458
imp 9459 92
imp 9460 92
imp 245 9461
imp 9462 92
imp 9463 92
all 9464
imp 9465 92
all 9466
spec 396 255 1646
spec 9467 130 9468
spec 9456 8 9469
imp 8190 9129
imp 853 9471
all 9472
all 9473
imp 9474 92
all 9475
imp 9476 92
* 621 255
s 9478
= 172 9479
imp 9480 92
all 9481
imp 9482 92
* 0 9479
+ 9484 20
= 8 9485
imp 9486 92
all 9487
imp 9488 92
imp 9489 92
imp 9483 9490
imp 9491 92
imp 9238 9129
imp 743 9493
all 9494
all 9495
imp 9496 92
imp 9492 9497
imp 9498 92
imp 9499 92
all 9500
= 62 572
imp 9502 92
all 9503
imp 9504 92
imp 1336 9505
imp 305 9506
all 9507
* 623 572
s 9509
= 172 9510
imp 9511 92
all 9512
imp 9513 92
* 0 9510
+ 9515 20
= 8 9516
imp 9517 92
all 9518
imp 9519 92
imp 9520 92
imp 9514 9521
imp 9522 92
= 572 785
imp 9524 92
all 9525
imp 9526 92
imp 9527 92
imp 782 9528
imp 9529 92
= 115 785
imp 9531 92
all 9532
imp 9533 92
imp 9534 92
imp 782 9535
imp 9536 92
imp 9530 9537
imp 1052 9538
all 9539
all 9540
imp 9541 92
imp 9523 9542
imp 9543 92
imp 9544 92
all 9545
imp 9546 92
imp 1336 9547
imp 9508 9548
imp 1266 9549
= 62 579
imp 9551 92
all 9552
imp 9553 92
imp 340 9554
imp 305 9555
all 9556
= 8 8709
imp 9558 92
all 9559
imp 9560 92
imp 9561 92
imp 8708 9562
imp 9563 92
= 579 8183
imp 9565 92
all 9566
imp 9567 92
imp 9568 92
imp 8181 9569
imp 9570 92
= 115 8183
imp 9572 92
all 9573
imp 9574 92
imp 9575 92
imp 8181 9576
imp 9577 92
imp 9571 9578
imp 571 9579
all 9580
all 9581
imp 9582 92
imp 9564 9583
imp 9584 92
imp 9585 92
all 9586
imp 9587 92
imp 3039 9588
imp 9557 9589
imp 3354 9590
all 9591
= 750 581
imp 9593 92
all 9594
imp 9595 92
imp 9596 92
imp 578 9597
imp 9598 92
imp 9599 595
imp 571 9600
all 9601
all 9602
imp 9603 92
imp 567 9604
imp 9605 92
imp 9606 92
all 9607
imp 9608 92
imp 340 9609
imp 560 9610
imp 553 9611
all 9612
all 9613
spec 611 8 1646
spec 9614 115 9615
spec 9592 20 9616
spec 9550 0 9617
mp 420 9618 1646
imp 3393 9505
imp 305 9620
spec 9621 0 1646
mp 305 9622 1646
= 131 572
imp 9624 92
all 9625
imp 9626 92
imp 5001 111
imp 3322 9628
spec 128 0 1646
spec 127 115 9630
spec 9629 255 9631
mp 424 9632 1646
mp 9627 9633 1646
mp 3039 9623 9634
intro 9635
intro 9636
gen 9637
mp 431 9619 9638
= 2738 130
imp 9640 92
all 9641
imp 9642 92
imp 5062 111
imp 8330 9644
spec 127 572 9630
spec 9645 115 9646
* 621 579
s 9648
= 10 9649
imp 9650 92
all 9651
imp 9652 92
* 0 9649
+ 9654 8
= 750 9655
imp 9656 92
all 9657
imp 9658 92
imp 9659 92
imp 9653 9660
imp 9661 92
imp 9662 3483
imp 792 3535
all 9664
= 11 1289
imp 9666 92
all 9667
imp 9668 92
imp 8697 9669
all 9670
all 9671
spec 616 572 1646
spec 9672 255 9673
spec 9665 20 9674
spec 9663 0 9675
mp 8124 9676 1646
mp 3393 9647 9677
mp 9643 9678 1646
mp 424 9639 9679
imp 8213 9537
imp 4657 9681
all 9682
all 9683
imp 9684 92
all 9685
imp 9686 92
spec 9685 0 1646
= 8 255
imp 9689 92
= 725 579
imp 9691 92
all 9692
imp 9693 92
= 572 8810
imp 9695 92
all 9696
imp 9697 92
imp 9698 92
imp 8809 9699
imp 9700 92
= 130 8810
imp 9702 92
all 9703
imp 9704 92
imp 9705 92
imp 8809 9706
imp 9707 92
imp 9701 9708
imp 9694 9709
= 255 8183
imp 9711 92
all 9712
imp 9713 92
imp 9714 92
imp 8181 9715
imp 9716 92
imp 9571 9717
imp 1205 9718
all 9719
spec 9720 8 1646
spec 9710 0 9721
mp 743 9722 1646
* 359 1289
s 9724
= 10 9725
imp 9726 92
all 9727
imp 9728 92
* 0 9725
+ 9730 8
= 2920 9731
imp 9732 92
all 9733
imp 9734 92
imp 9735 92
imp 9729 9736
imp 9737 92
imp 9738 9701
imp 9694 9739
imp 8237 9571
imp 1205 9741
all 9742
spec 9743 8 1646
spec 9740 0 9744
mp 743 9745 1646
mp 8190 9746 1646
mp 9238 9723 9747
intro 9748
spec 8333 255 8334
spec 8340 255 8341
mp 853 9751 1646
mp 3887 9750 9752
mp 9690 9753 1646
mp 743 9749 9754
mp 9129 1646 9755
intro 9756
* 9 750
s 9758
= 172 9759
imp 9760 92
all 9761
imp 9762 92
* 0 9759
+ 9764 20
= 130 9765
imp 9766 92
all 9767
imp 9768 92
imp 9769 92
imp 9763 9770
imp 9771 92
subst 4046 8 255 1646 4118
* 849 783
s 9774
= 10 9775
imp 9776 92
all 9777
imp 9778 92
* 0 9775
+ 9780 8
= 1289 9781
imp 9782 92
all 9783
imp 9784 92
imp 9785 92
imp 9779 9786
imp 9787 92
* 3362 750
s 9789
= 10 9790
imp 9791 92
all 9792
imp 9793 92
* 0 9790
+ 9795 8
= 130 9796
imp 9797 92
all 9798
imp 9799 92
imp 9800 92
imp 9794 9801
imp 9802 92
= 622 9775
imp 9804 92
all 9805
imp 9806 92
+ 9780 130
= 1289 9808
imp 9809 92
all 9810
imp 9811 92
imp 9812 92
imp 9807 9813
imp 9814 92
* 3362 1289
s 9816
= 1337 9817
imp 9818 92
all 9819
imp 9820 92
* 0 9817
+ 9822 255
= 2920 9823
imp 9824 92
all 9825
imp 9826 92
imp 9827 92
imp 9821 9828
imp 9829 92
= 10 9817
imp 9831 92
all 9832
imp 9833 92
+ 9822 8
= 2920 9835
imp 9836 92
all 9837
imp 9838 92
imp 9839 92
imp 9834 9840
imp 9841 92
imp 9842 5015
imp 9830 9843
* 3452 2920
s 9845
= 172 9846
imp 9847 92
all 9848
imp 9849 92
* 0 9846
+ 9851 20
= 3005 9852
imp 9853 92
all 9854
imp 9855 92
imp 9856 92
imp 9850 9857
imp 9858 92
= 10 9846
imp 9860 92
all 9861
imp 9862 92
+ 9851 8
= 3005 9864
imp 9865 92
all 9866
imp 9867 92
imp 9868 92
imp 9863 9869
imp 9870 92
imp 9871 107
imp 9859 9872
all 9873
* 359 3005
s 9875
= 172 9876
imp 9877 92
all 9878
imp 9879 92
* 0 9876
+ 9881 20
= 3118 9882
imp 9883 92
all 9884
imp 9885 92
imp 9886 92
imp 9880 9887
imp 9888 92
= 10 9876
imp 9890 92
all 9891
imp 9892 92
+ 9881 8
= 3118 9894
imp 9895 92
all 9896
imp 9897 92
imp 9898 92
imp 9893 9899
imp 9900 92
imp 9901 107
imp 9889 9902
all 9903
all 9904
= 3226 522
imp 9906 92
all 9907
imp 9908 92
imp 9909 92
imp 520 9910
imp 9911 92
= 3226 677
imp 9913 92
all 9914
imp 9915 92
imp 9916 92
imp 676 9917
imp 9918 92
imp 9919 107
imp 9912 9920
all 9921
all 9922
all 9923
spec 690 783 1646
spec 9924 750 9925
spec 9905 255 9926
spec 9874 115 9927
spec 9844 0 9928
mp 9815 9929 1646
mp 9788 9930 1646
subst 9803 115 0 9931 1646
intro 9932
* 9 1289
s 9934
= 172 9935
imp 9936 92
all 9937
imp 9938 92
* 0 9935
+ 9940 20
= 2920 9941
imp 9942 92
all 9943
imp 9944 92
imp 9945 92
imp 9939 9946
imp 9947 92
= 0 572
refl 255
law 9950
subst 9949 255 8 9773 9951
subst 9948 8 255 9952 1646
mp 9788 9933 9953
subst 9772 255 8 9773 9954
mp 9129 1646 9955
intro 9956
mp 9690 9757 9957
intro 9958
dne 9959
intro 9960
intro 9961
gen 9962
gen 9963
mp 9474 9688 9964
intro 9965
intro 9966
mp 9496 1646 1646
intro 9968
intro 9969
mp 9498 1646 9970
intro 9971
dne 9972
mp 9496 9967 9973
intro 9974
mp 9492 1646 1646
intro 9976
intro 9977
mp 9498 1646 9978
intro 9979
dne 9980
mp 9492 9975 9981
intro 9982
mp 9499 9983 1646
mp 9687 1646 9984
intro 9985
gen 9986
mp 9501 9680 9987
intro 9988
dne 9989
mp 9477 1646 9990
intro 9991
gen 9992
mp 9453 9470 9993
intro 9994
dne 9995
mp 9451 1646 9996
intro 9997
gen 9998
mp 9364 9440 9999
intro 10000
dne 10001
intro 10002
= 28 171
imp 10004 92
all 10005
imp 10006 92
imp 189 111
imp 10007 10008
spec 127 196 9630
spec 10009 20 10010
spec 105 0 1646
mp 105 10011 10012
mp 483 10013 1646
mp 340 10003 10014
intro 10015
intro 10016
gen 10017
mp 9388 9439 10018
mp 9367 9375 10019
intro 10020
intro 10021
intro 10022
gen 10023
gen 10024
gen 10025
gen 10026
mp 724 9354 10027
intro 10028
+ 530 8
= 10030 255
imp 10031 92
all 10032
imp 10033 92
imp 10034 92
imp 676 10035
imp 10036 92
+ 530 20
= 10038 255
imp 10039 92
all 10040
imp 10041 92
imp 10042 92
imp 520 10043
imp 10044 92
= 725 9479
imp 10046 92
all 10047
imp 10048 92
* 9479 0
+ 10050 115
= 10051 572
imp 10052 92
all 10053
imp 10054 92
imp 10055 92
imp 10049 10056
imp 10057 92
= 10 9479
imp 10059 92
all 10060
imp 10061 92
+ 10050 8
= 10063 572
imp 10064 92
all 10065
imp 10066 92
imp 10067 92
imp 10062 10068
imp 10069 92
imp 10070 1560
imp 10058 10071
* 9510 0
+ 10073 20
= 10074 579
imp 10075 92
all 10076
imp 10077 92
imp 10078 92
imp 9514 10079
imp 10080 92
= 10 9510
imp 10082 92
all 10083
imp 10084 92
+ 10073 8
= 10086 579
imp 10087 92
all 10088
imp 10089 92
imp 10090 92
imp 10085 10091
imp 10092 92
imp 10093 107
imp 10081 10094
all 10095
= 647 750
imp 10097 92
all 10098
imp 10099 92
imp 10100 92
imp 646 10101
imp 10102 92
= 365 750
imp 10104 92
all 10105
imp 10106 92
imp 10107 92
imp 363 10108
imp 10109 92
imp 10110 107
imp 10103 10111
all 10112
all 10113
spec 666 130 1646
spec 10114 240 10115
spec 10096 8 10116
spec 10072 0 10117
+ 9484 8
= 572 10119
imp 10120 92
all 10121
imp 10122 92
imp 10123 92
imp 10062 10124
imp 10125 92
imp 10126 10070
* 574 0
+ 10128 8
= 10129 579
imp 10130 92
all 10131
imp 10132 92
imp 10133 92
imp 578 10134
imp 10135 92
imp 588 10136
all 10137
= 750 247
imp 10139 92
all 10140
imp 10141 92
imp 10142 92
imp 245 10143
imp 10144 92
= 379 750
imp 10146 92
all 10147
imp 10148 92
imp 10149 92
imp 245 10150
imp 10151 92
imp 10145 10152
all 10153
all 10154
spec 671 130 1646
spec 10155 115 10156
spec 10138 20 10157
spec 10127 8 10158
mp 529 10159 1646
mp 10045 10118 10160
spec 10127 0 10158
mp 684 10162 1646
mp 10037 10161 10163
intro 10164
intro 10165
gen 10166
gen 10167
gen 10168
gen 10169
gen 10170
mp 691 10029 10171
intro 10172
mp 245 1646 1646
intro 10174
intro 10175
mp 253 1646 10176
intro 10177
dne 10178
mp 245 1646 10179
mp 251 1646 1646
intro 10181
intro 10182
mp 253 1646 10183
intro 10184
dne 10185
spec 10040 0 1646
* 488 8
+ 10188 20
= 10189 0
= 0 255
refl 130
law 10192
subst 10191 130 247 1646 10193
= 10189 45
= 530 521
spec 69 241 1646
spec 10196 0 10197
refl 379
law 10199
subst 10195 378 246 10198 10200
subst 10190 247 130 10194 10201
mp 380 10187 10202
intro 10203
mp 10042 1646 10204
intro 10205
gen 10206
mp 250 10186 10207
intro 10208
dne 10209
mp 383 10180 10210
intro 10211
intro 10212
gen 10213
gen 10214
gen 10215
gen 10216
mp 672 10173 10217
intro 10218
imp 633 92
all 10220
+ 628 20
= 629 10222
= 2813 2893
= 130 115
imp 10224 10225
= 2686 16
= 255 8
imp 10227 10228
all 10229
spec 49 115 1646
spec 10230 20 10231
spec 10226 628 10232
+ 6985 130
= 10234 0
= 572 0
* 623 0
+ 10237 115
+ 6985 115
= 10238 10239
imp 340 1560
imp 124 10241
spec 217 8 1646
spec 10242 0 10243
= 725 623
imp 10245 92
all 10246
imp 10247 92
= 622 849
imp 10249 92
all 10250
imp 10251 92
+ 1056 115
= 10253 572
+ 10237 130
= 10255 572
imp 10256 207
imp 10254 10257
imp 10252 10258
= 1337 3362
imp 10260 92
all 10261
imp 10262 92
+ 1209 130
= 10264 579
* 849 0
+ 10266 255
= 10267 579
imp 10268 207
imp 10265 10269
imp 10263 10270
all 10271
= 3040 3452
imp 10273 92
all 10274
imp 10275 92
+ 3363 255
= 10277 750
* 3362 0
+ 10279 20
= 10280 750
imp 10281 207
imp 10278 10282
imp 10276 10283
all 10284
all 10285
= 622 3536
imp 10287 92
all 10288
imp 10289 92
+ 3453 115
= 10291 783
* 3452 0
+ 10293 20
= 10294 783
imp 10295 207
imp 10292 10296
imp 10290 10297
all 10298
all 10299
all 10300
= 629 1289
= 632 1289
imp 10303 207
imp 10302 10304
imp 627 10305
all 10306
all 10307
all 10308
all 10309
spec 641 255 1646
spec 10310 130 10311
spec 10301 20 10312
spec 10286 115 10313
spec 10272 0 10314
spec 10259 8 10315
mp 10248 10316 1646
mp 633 10317 1646
mp 630 10318 1646
mp 111 10244 10319
= 1337 849
imp 10321 92
all 10322
imp 10323 92
= 10234 572
= 10238 572
imp 10326 340
imp 10325 10327
imp 10324 10328
= 3040 3362
imp 10330 92
all 10331
imp 10332 92
+ 1209 255
= 10334 579
+ 10266 130
= 10336 579
imp 10337 207
imp 10335 10338
imp 10333 10339
all 10340
= 3394 3452
imp 10342 92
all 10343
imp 10344 92
+ 3363 572
= 10346 750
imp 10347 10282
imp 10345 10348
all 10349
all 10350
spec 10301 115 10312
spec 10351 20 10352
spec 10341 8 10353
spec 10329 0 10354
mp 627 10355 1646
mp 630 10356 1646
mp 633 10357 1646
mp 207 10320 10358
subst 4046 8 0 10359 4118
subst 4301 0 8 10360 4404
refl 10222
law 10362
subst 10240 8 0 10361 10363
= 0 10253
refl 632
law 10366
subst 10365 632 255 1646 10367
subst 10236 632 10222 10364 10368
subst 10235 255 10222 10369 1646
mp 10223 10233 10370
mp 6899 1646 10371
intro 10372
gen 10373
mp 10221 1646 10374
intro 10375
dne 10376
mp 40 1646 10377
intro 10378
gen 10379
mp 650 1646 10380
intro 10381
dne 10382
intro 10383
mp 658 1646 1646
intro 10385
intro 10386
mp 660 1646 10387
intro 10388
dne 10389
mp 658 10384 10390
intro 10391
mp 363 1646 1646
intro 10393
intro 10394
mp 660 1646 10395
intro 10396
dne 10397
mp 363 10392 10398
intro 10399
mp 661 10400 1646
intro 10401
mp 651 1646 1646
intro 10403
intro 10404
mp 653 1646 10405
intro 10406
dne 10407
mp 651 10402 10408
intro 10409
mp 646 1646 1646
intro 10411
intro 10412
mp 653 1646 10413
intro 10414
dne 10415
mp 646 10410 10416
intro 10417
mp 654 10418 1646
intro 10419
intro 10420
gen 10421
gen 10422
gen 10423
gen 10424
mp 667 10219 10425
intro 10426
s 10234
+ 10428 0
= 10429 10234
imp 10430 92
all 10431
imp 10432 92
spec 184 629 1646
+ 10253 0
= 10435 10234
imp 10436 92
all 10437
imp 10438 92
= 10429 10253
imp 10440 92
all 10441
imp 10442 92
+ 7344 255
s 10444
+ 10445 0
* 849 20
+ 10447 130
= 10446 10448
imp 10449 92
all 10450
imp 10451 92
+ 10448 0
= 10453 8
imp 10454 92
all 10455
imp 10456 92
= 10446 8
imp 10458 92
all 10459
imp 10460 92
imp 10457 10461
imp 10452 10462
* 3362 130
+ 10464 572
s 10465
+ 10466 0
= 10467 20
imp 10468 92
all 10469
imp 10470 92
= 10467 8
imp 10472 92
all 10473
imp 10474 92
imp 111 10475
imp 10471 10476
all 10477
s 629
spec 128 10479 1646
spec 10478 632 10480
spec 10463 629 10481
+ 6985 623
+ 10483 0
= 10484 10253
imp 10485 92
all 10486
imp 10487 92
= 10429 10483
imp 10489 92
all 10490
imp 10491 92
+ 7344 849
= 10446 10493
imp 10494 92
all 10495
imp 10496 92
+ 10493 0
= 10498 8
imp 10499 92
all 10500
imp 10501 92
imp 10502 10461
imp 10497 10503
+ 628 621
spec 10478 10505 10480
spec 10504 632 10506
+ 6985 621
+ 10508 0
= 10509 10483
imp 10510 92
all 10511
imp 10512 92
= 10429 10508
imp 10514 92
all 10515
imp 10516 92
+ 7344 623
= 10446 10518
imp 10519 92
all 10520
imp 10521 92
+ 10518 0
= 10523 8
imp 10524 92
all 10525
imp 10526 92
imp 10527 10461
imp 10522 10528
+ 628 359
spec 10478 10530 10480
spec 10529 10505 10531
= 10479 10530
= 10428 0
imp 10534 10461
spec 113 10479 1646
spec 10535 10530 10536
= 0 10508
addS 628 115
law 10539
refl 10530
law 10541
subst 10538 10530 10479 10540 10542
mp 10533 10537 10543
mp 10517 10532 10544
+ 6985 0
= 10546 6985
imp 10547 92
all 10548
imp 10549 92
+ 7344 0
= 10551 7344
imp 10552 92
all 10553
imp 10554 92
+ 7344 8
= 10523 10556
imp 10557 92
all 10558
imp 10559 92
imp 5258 10560
imp 10555 10561
+ 10464 0
= 10563 10464
imp 10564 92
all 10565
imp 10566 92
+ 10464 20
+ 10568 0
+ 10464 8
= 10569 10570
imp 10571 92
all 10572
imp 10573 92
imp 111 10574
imp 10567 10575
all 10576
+ 8511 0
= 10578 115
imp 10579 92
all 10580
imp 10581 92
+ 8511 20
+ 10583 0
= 10584 138
imp 10585 92
all 10586
imp 10587 92
imp 111 10588
imp 10582 10589
all 10590
all 10591
spec 147 628 1646
spec 10592 628 10593
spec 10577 359 10594
spec 10562 621 10595
spec 95 628 1646
mp 10550 10596 10597
mp 627 10598 1646
mp 10513 10545 10599
mp 10492 10507 10600
+ 1056 0
= 10602 10253
imp 10603 92
all 10604
imp 10605 92
= 10484 1056
imp 10607 92
all 10608
imp 10609 92
= 10498 10447
imp 10611 92
all 10612
imp 10613 92
+ 10447 0
= 10615 8
imp 10616 92
all 10617
imp 10618 92
imp 10619 10502
imp 10614 10620
+ 10464 3362
+ 10622 0
= 10623 20
imp 10624 92
all 10625
imp 10626 92
= 10623 8
imp 10628 92
all 10629
imp 10630 92
imp 111 10631
imp 10627 10632
all 10633
spec 128 10505 1646
spec 10634 631 10635
spec 10621 632 10636
* 623 171
+ 10638 0
= 10639 1056
imp 10640 92
all 10641
imp 10642 92
= 10484 10638
imp 10644 92
all 10645
imp 10646 92
* 849 359
= 10498 10648
imp 10649 92
all 10650
imp 10651 92
+ 10648 0
= 10653 8
imp 10654 92
all 10655
imp 10656 92
imp 10657 10502
imp 10652 10658
* 621 9
spec 10634 10660 10635
spec 10659 631 10661
= 10505 10660
= 10483 0
imp 10664 10502
spec 113 10505 1646
spec 10665 10660 10666
= 0 10638
mulS 621 8
law 10669
refl 10660
law 10671
subst 10668 10660 10505 10670 10672
mp 10663 10667 10673
mp 10647 10662 10674
= 10653 1209
imp 10676 92
all 10677
imp 10678 92
imp 7177 10679
imp 7343 10680
= 3394 3362
imp 10682 92
all 10683
imp 10684 92
* 3362 20
+ 10686 0
= 10687 3363
imp 10688 92
all 10689
imp 10690 92
imp 111 10691
imp 10685 10692
all 10693
= 3484 115
imp 10695 92
all 10696
imp 10697 92
* 3452 20
+ 10699 0
= 10700 151
imp 10701 92
all 10702
imp 10703 92
imp 111 10704
imp 10698 10705
all 10706
all 10707
spec 160 621 1646
spec 10708 621 10709
spec 10694 9 10710
spec 10681 0 10711
mp 7339 10712 7377
mp 189 10713 1646
mp 10643 10675 10714
mp 10610 10637 10715
= 632 632
spec 10604 20 1646
mp 10717 10718 10367
intro 10719
mp 10606 10716 10720
mp 10488 10601 10721
mp 10443 10482 10722
= 632 629
= 10253 0
imp 10725 10457
spec 113 632 1646
spec 10726 629 10727
= 0 10234
refl 629
law 10730
subst 10729 629 255 1646 10731
subst 10725 255 629 10732 1646
mp 10724 10728 10733
mp 10439 10723 10734
mp 10433 10434 10735
intro 10736
mp 189 10737 7675
intro 10738
dne 10739
intro 10740
intro 10741
intro 10742
gen 10743
gen 10744
gen 10745
gen 10746
gen 10747
gen 10748
mp 642 10427 10749
intro 10750
imp 4301 92
spec 213 0 1646
spec 212 8 10753
imp 348 340
spec 209 8 1646
spec 10755 0 10756
mp 203 10757 1646
mp 207 10754 10758
subst 4301 0 8 1646 4404
mp 107 4770 10760
mp 111 1646 10761
intro 10762
mp 10752 10759 10763
intro 10764
gen 10765
gen 10766
mp 620 10751 10767
intro 10768
+ 8 246
= 10770 130
spec 3320 246 1646
* 8 488
+ 20 10773
= 10774 0
= 28 45
spec 18 8 1646
spec 10776 246 10777
subst 10775 247 130 10194 10778
mp 10771 10772 10779
intro 10780
mp 3322 1646 10781
intro 10782
gen 10783
mp 250 10186 10784
intro 10785
dne 10786
intro 10787
gen 10788
gen 10789
gen 10790
gen 10791
mp 617 10769 10792
intro 10793
= 10 130
imp 10795 92
all 10796
imp 10797 92
* 9 255
s 10799
* 10800 0
* 9479 20
s 10802
= 10801 10803
imp 10804 92
all 10805
imp 10806 92
imp 10798 10807
all 10808
imp 10809 92
all 10810
imp 207 428
imp 305 10812
all 10813
* 9 572
s 10815
* 10816 0
* 8111 20
s 10818
= 10817 10819
imp 10820 92
all 10821
imp 10822 92
imp 483 10823
all 10824
imp 10825 92
all 10826
imp 10827 92
imp 10814 10828
imp 420 10829
spec 502 20 1646
spec 10830 8 10831
mp 553 10832 1646
mp 560 10833 1646
+ 9484 115
= 8 10835
imp 10836 92
all 10837
imp 10838 92
imp 10839 92
imp 10049 10840
imp 10841 92
imp 759 9129
imp 743 10843
all 10844
all 10845
imp 10846 92
imp 10842 10847
imp 10848 92
imp 10849 92
all 10850
imp 10851 92
s 10188
* 487 255
+ 10854 20
* 10853 10855
+ 255 10856
= 10857 522
imp 10858 92
all 10859
imp 10860 92
imp 10861 92
imp 520 10862
imp 10863 92
* 9510 115
s 10865
* 9509 579
+ 10867 130
* 10866 10868
+ 579 10869
= 10870 581
imp 10871 92
all 10872
imp 10873 92
imp 10874 92
imp 578 10875
imp 10876 92
imp 588 10877
imp 571 10878
all 10879
all 10880
imp 10881 92
imp 10864 10882
imp 10883 92
s 378
* 240 130
+ 10886 8
* 10885 10887
+ 130 10888
spec 10850 10889 1646
= 28 487
imp 10891 92
all 10892
imp 10893 92
imp 124 8339
spec 178 8 1646
spec 10895 240 10896
= 131 487
imp 10898 92
all 10899
imp 10900 92
= 28 130
imp 10902 92
all 10903
imp 10904 92
= 116 255
imp 10906 92
all 10907
imp 10908 92
imp 5001 124
imp 10909 10910
spec 3675 115 3676
spec 10911 240 10912
mp 10905 10913 1646
+ 1768 0
= 10915 487
imp 10916 92
all 10917
imp 10918 92
= 131 1768
imp 10920 92
all 10921
imp 10922 92
= 1280 2236
imp 10924 92
all 10925
imp 10926 92
+ 2236 0
= 10928 8
imp 10929 92
all 10930
imp 10931 92
imp 10932 5001
imp 10927 10933
spec 5010 1751 5011
spec 10934 240 10935
= 115 1751
spec 5016 1751 5017
= 0 1768
spec 59 115 1646
refl 1751
law 10941
subst 10939 1751 115 10940 10942
mp 10937 10938 10943
mp 10923 10936 10944
= 292 359
imp 10946 92
all 10947
imp 10948 92
= 292 621
imp 10950 92
all 10951
imp 10952 92
= 10928 628
imp 10954 92
all 10955
imp 10956 92
imp 5001 10957
imp 10953 10958
= 292 623
imp 10960 92
all 10961
imp 10962 92
+ 1735 0
= 10964 1056
imp 10965 92
all 10966
imp 10967 92
imp 111 10968
imp 10963 10969
all 10970
= 10964 151
imp 10972 92
all 10973
imp 10974 92
imp 111 10975
imp 553 10976
all 10977
all 10978
spec 160 54 1646
spec 10979 171 10980
spec 10971 115 10981
spec 10959 115 10982
spec 296 20 1646
mp 10949 10983 10984
mp 3782 10985 4027
mp 10919 10945 10986
mp 10901 10914 10987
mp 10894 10897 10988
mp 520 1646 10989
* 0 10887
+ 10991 130
* 10992 241
+ 10993 8
= 10889 10994
spec 10859 10992 1646
s 530
* 10997 10855
+ 255 10998
* 0 10855
+ 11000 255
* 11001 488
+ 11002 20
= 10999 11003
s 10050
* 9478 572
+ 11006 8
* 11005 11007
+ 572 11008
* 0 11007
+ 11010 572
* 11011 9479
+ 11012 8
= 11009 11013
all 11014
s 10073
* 9509 20
+ 11017 8
* 11016 11018
+ 20 11019
* 0 11018
+ 11021 20
* 11022 9510
+ 11023 8
= 11020 11024
all 11025
all 11026
spec 515 240 1646
spec 11027 130 11028
spec 11015 8 11029
spec 11004 0 11030
mp 10995 10996 11031
intro 11032
mp 10861 10990 11033
intro 11034
mp 10864 1646 11035
= 10128 10869
imp 11037 92
all 11038
imp 11039 92
* 8672 0
= 11041 8
imp 11042 92
all 11043
imp 11044 92
+ 750 8
= 11046 8709
imp 11047 92
all 11048
imp 11049 92
imp 11050 92
imp 8708 11051
imp 11052 92
imp 11045 11053
imp 8716 11054
+ 11006 115
* 10803 11056
= 172 8718
imp 11058 92
all 11059
imp 11060 92
+ 8723 20
= 783 11062
imp 11063 92
all 11064
imp 11065 92
imp 11066 92
imp 11061 11067
imp 11068 92
* 8718 0
= 11070 8
imp 11071 92
all 11072
imp 11073 92
+ 783 8
= 11075 11062
imp 11076 92
all 11077
imp 11078 92
imp 11079 92
imp 11061 11080
imp 11081 92
imp 11074 11082
imp 11069 11083
all 11084
= 172 9246
imp 11086 92
all 11087
imp 11088 92
+ 9251 20
= 1289 11090
imp 11091 92
all 11092
imp 11093 92
imp 11094 92
imp 11089 11095
imp 11096 92
* 9246 0
= 11098 8
imp 11099 92
all 11100
imp 11101 92
+ 1289 8
= 11103 11090
imp 11104 92
all 11105
imp 11106 92
imp 11107 92
imp 11089 11108
imp 11109 92
imp 11102 11110
imp 11097 11111
all 11112
all 11113
= 2920 522
imp 11115 92
all 11116
imp 11117 92
imp 11118 92
imp 520 11119
imp 11120 92
+ 2920 8
= 11122 522
imp 11123 92
all 11124
imp 11125 92
imp 11126 92
imp 520 11127
imp 11128 92
imp 534 11129
imp 11121 11130
all 11131
all 11132
all 11133
spec 548 572 1646
spec 11134 255 11135
spec 11114 8 11136
spec 11085 0 11137
spec 11055 11057 11138
mp 588 11139 1646
= 10128 10866
imp 11141 92
all 11142
imp 11143 92
* 849 579
s 11145
* 11146 130
s 11147
= 11041 11148
imp 11149 92
all 11150
imp 11151 92
* 11148 8
= 11041 11153
imp 11154 92
all 11155
imp 11156 92
imp 11152 11157
= 11070 20
imp 11159 92
all 11160
imp 11161 92
= 11070 72
imp 11163 92
all 11164
imp 11165 92
imp 11162 11166
all 11167
spec 325 10800 1646
spec 11168 10803 11169
spec 11158 11056 11170
* 9 579
s 11172
* 11173 0
= 11174 11148
imp 11175 92
all 11176
imp 11177 92
imp 4289 11178
spec 11179 8 1646
mp 571 11180 1646
mp 11144 11171 11181
mp 11040 11140 11182
intro 11183
intro 11184
gen 11185
gen 11186
mp 10881 11036 11187
intro 11188
mp 10884 10890 11189
intro 11190
mp 10852 1646 11191
intro 11192
gen 11193
mp 10811 10834 11194
intro 11195
dne 11196
intro 11197
intro 11198
intro 11199
gen 11200
gen 11201
gen 11202
gen 11203
mp 612 10794 11204
intro 11205
mp 520 1646 1646
intro 11207
intro 11208
mp 528 1646 11209
intro 11210
dne 11211
mp 520 1646 11212
mp 526 1646 1646
intro 11214
intro 11215
mp 528 1646 11216
intro 11217
dne 11218
+ 572 20
= 11220 10835
imp 11221 92
all 11222
imp 11223 92
= 10050 20
imp 11225 92
all 11226
+ 579 115
+ 9515 130
= 11228 11229
imp 11230 92
all 11231
imp 11232 92
* 11 9479
+ 11234 115
= 11220 11235
spec 11231 11 1646
* 21 9510
+ 11238 130
= 2893 11239
* 8 9479
+ 11241 115
= 0 579
refl 572
law 11244
subst 11243 572 11242 1646 11245
* 20 9510
+ 11247 130
+ 11248 0
= 11249 11239
* 9510 8
= 0 11251
refl 10050
law 11253
subst 11252 10050 20 1646 11254
subst 5180 20 10050 11255 5182
+ 11248 11251
= 11257 0
* 130 255
* 0 11259
* 8 11259
+ 256 115
+ 11261 11262
+ 8 11263
+ 2661 11264
+ 11260 11265
+ 0 11266
= 0 11239
= 11239 0
+ 11261 256
+ 8 11270
+ 2661 11271
+ 11260 11272
+ 0 11273
+ 11274 115
* 255 572
* 8 11276
* 20 11276
+ 11278 6900
+ 20 11279
+ 978 11280
+ 11277 11281
+ 8 11282
+ 11283 130
= 11284 0
+ 11273 115
+ 0 11286
+ 11282 130
+ 8 11288
= 11289 11
= 11288 0
+ 11272 115
+ 11260 11292
+ 11281 130
+ 11277 11294
+ 11277 0
= 11295 11296
= 11294 0
+ 11271 115
+ 2661 11299
+ 11280 130
+ 978 11301
= 11302 2706
= 11301 0
+ 11270 115
+ 8 11305
+ 11279 130
+ 20 11307
= 11308 28
+ 11279 0
+ 6900 0
+ 11278 11311
= 11310 11312
* 572 579
* 115 11314
+ 11315 8
+ 11316 0
+ 11315 11
= 11317 11318
all 11319
spec 26 11261 1646
spec 11320 256 11321
spec 11313 115 11322
refl 11306
law 11324
subst 11309 11305 11263 11323 11325
+ 11280 0
+ 20 11310
= 11327 11328
+ 115 11
= 162 11330
all 11331
spec 26 8 1646
spec 11332 11270 11333
spec 11329 115 11334
subst 11304 11306 11264 11326 11335
refl 11300
law 11337
subst 11303 11299 11264 11336 11338
+ 11281 0
+ 978 11327
= 11340 11341
spec 2679 11271 2680
spec 11342 115 11343
subst 11298 11300 11265 11339 11344
refl 11293
law 11346
subst 11297 11292 11265 11345 11347
+ 11282 0
+ 11277 11340
= 11349 11350
* 20 11314
+ 11352 8
+ 11353 0
+ 11352 11
= 11354 11355
all 11356
spec 26 11260 1646
spec 11357 11272 11358
spec 11351 115 11359
subst 11291 11293 11266 11348 11360
refl 11287
law 11362
subst 11290 11286 11266 11361 11363
+ 11283 0
+ 8 11349
= 11365 11366
spec 26 0 1646
spec 25 11273 11368
spec 11367 115 11369
subst 11285 11287 11267 11364 11370
= 11239 2813
= 11238 0
+ 11259 255
+ 54 11374
* 16 11375
+ 11276 572
+ 54 11377
* 2887 11378
= 11379 0
+ 11260 2661
+ 0 11381
+ 11382 11271
+ 11277 978
+ 8 11384
+ 11385 11280
= 11386 0
+ 11381 11271
+ 0 11388
+ 11384 11280
+ 8 11390
= 11391 11
+ 11384 0
+ 11277 2706
= 11393 11394
spec 11357 2661 11358
spec 11395 11271 11396
refl 11389
law 11398
subst 11392 11388 11273 11397 11399
+ 11385 0
+ 8 11393
= 11401 11402
spec 25 11381 11368
spec 11403 11271 11404
subst 11387 11389 11274 11400 11405
* 0 11375
* 8 11375
+ 11407 11408
* 8 11378
* 20 11378
+ 11410 11411
= 11412 0
+ 11382 11408
+ 11385 11411
= 11415 11401
= 11411 0
* 8 54
* 8 11374
+ 11418 11419
* 20 54
* 20 11377
+ 11421 11422
= 11423 0
+ 8 11419
+ 20 11422
= 11426 28
+ 11276 0
* 20 11428
+ 11278 73
= 11429 11430
* 115 11
+ 151 314
= 11432 11433
all 11434
spec 77 8 1646
spec 11435 11259 11436
spec 11431 255 11437
refl 11425
law 11439
subst 11427 11419 11270 11438 11440
+ 0 11422
= 11423 11442
refl 11420
law 11444
subst 11443 11418 8 6289 11445
subst 11424 11425 11271 11441 11446
* 20 292
+ 11421 73
= 11448 11449
spec 11435 54 11436
spec 11450 11374 11451
subst 11417 11420 11271 11447 11452
refl 11414
law 11454
subst 11416 11408 11271 11453 11455
+ 0 11411
= 11412 11457
= 11410 0
* 0 11374
+ 55 11460
* 8 11377
+ 11418 11462
= 11463 0
+ 0 11460
+ 8 11462
= 11466 11
* 8 11428
+ 11277 62
= 11468 11469
spec 77 0 1646
spec 76 11259 11471
spec 11470 255 11472
refl 11465
law 11474
subst 11467 11460 11381 11473 11475
+ 0 11462
= 11463 11477
spec 56 0 1646
refl 11461
law 11480
subst 11478 55 0 11479 11481
subst 11464 11465 11382 11476 11482
* 8 292
+ 11418 62
= 11484 11485
spec 76 54 11471
spec 11486 11374 11487
subst 11459 11461 11382 11483 11488
refl 11409
law 11490
subst 11458 11407 11382 11489 11491
subst 11413 11414 11383 11456 11492
* 2887 0
+ 62 73
= 11494 11495
spec 83 0 1646
spec 82 8 11497
spec 11496 11375 11498
subst 11380 11409 11383 11493 11499
subst 11380 11383 11274 11406 11500
* 16 9479
* 2887 9510
= 11503 11494
= 9510 0
+ 11374 54
+ 11377 54
= 11507 0
+ 11259 2293
+ 11276 292
+ 54 11428
= 11510 11511
+ 11314 11
+ 11314 0
+ 8 11514
= 11513 11515
all 11516
spec 37 11259 1646
spec 11517 54 11518
spec 11512 255 11519
+ 11259 6576
+ 572 54
+ 11276 11522
= 11523 11428
+ 0 572
= 2787 11525
spec 18 255 1646
spec 11526 54 11527
refl 11521
law 11529
subst 11524 6576 2293 11528 11530
+ 11377 0
+ 11276 2787
= 11532 11533
+ 11314 8
+ 11535 0
= 11536 11513
all 11537
spec 26 11259 1646
spec 11538 255 11539
spec 11534 54 11540
subst 11508 11521 11509 11531 11541
subst 11508 11509 11375 11520 11542
s 11374
= 0 11507
+ 11374 1
s 11546
+ 11377 1
s 11548
= 11549 196
add0 11374
law 11551
refl 11547
law 11553
subst 11550 11546 11374 11552 11554
addS 11374 1
law 11556
subst 11508 11547 11544 11555 11557
refl 11506
law 11559
subst 11545 11506 11544 11558 11560
= 9510 196
= 9509 0
* 6563 255
* 2293 572
= 11565 0
+ 255 11259
spec 11526 11259 11527
+ 2236 11259
* 54 572
+ 11570 11276
+ 0 11276
= 11571 11572
spec 59 255 1646
refl 11569
law 11575
subst 11573 2236 255 11574 11576
* 2293 0
+ 58 1584
= 11578 11579
+ 54 8
* 11581 0
+ 58 62
= 11582 11583
all 11584
spec 83 54 1646
spec 11585 130 11586
spec 11580 255 11587
subst 11566 11569 11567 11577 11588
subst 11566 11567 11374 11568 11589
= 9509 2662
= 623 0
= 0 6576
= 6576 0
+ 130 1
s 11595
= 6216 196
add0 130
law 11598
refl 11596
law 11600
subst 11597 11595 130 11599 11601
addS 130 1
law 11603
subst 11594 11596 621 11602 11604
refl 1692
law 11606
subst 11593 1692 621 11605 11607
subst 11592 1692 6563 6579 11608
refl 9478
law 11610
subst 11591 621 6563 11609 11611
subst 11563 11564 11374 11590 11612
refl 9479
law 11614
subst 11562 9478 11374 11613 11615
subst 11505 11544 11506 11561 11616
subst 11505 11506 11375 11543 11617
refl 11502
law 11619
subst 11504 9479 11375 11618 11620
= 11238 9515
spec 10776 0 10777
refl 11234
law 11624
subst 11622 11 16 11623 11625
subst 11373 11502 11376 11621 11626
subst 11373 11376 11274 11501 11627
refl 11235
law 11629
subst 11372 11234 11274 11628 11630
subst 11269 11275 11267 11371 11631
subst 11268 11235 11267 11632 11630
+ 11264 11382
+ 6900 130
+ 11278 11635
+ 20 11636
+ 11637 11385
= 11638 0
+ 2661 11263
+ 11260 11640
+ 0 11641
+ 8 11642
+ 978 11636
+ 11277 11644
+ 8 11645
+ 20 11646
= 11647 0
+ 8 11641
+ 0 11649
+ 20 11645
+ 8 11651
= 11652 11
= 11651 0
+ 8 11640
+ 11260 11655
+ 20 11644
+ 11277 11657
= 11658 11296
+ 20 2706
+ 978 28
= 11660 11661
+ 8 116
= 11330 11663
all 11664
spec 37 8 1646
spec 11665 2661 11666
spec 11662 11263 11667
refl 11656
law 11669
subst 11659 11655 11265 11668 11670
+ 20 11296
+ 11277 28
= 11672 11673
spec 11665 11260 11666
spec 11674 11640 11675
subst 11654 11656 11266 11671 11676
refl 11650
law 11678
subst 11653 11649 11266 11677 11679
spec 11665 0 11666
spec 35 11641 11681
subst 11648 11650 11267 11680 11682
+ 11263 11382
+ 8 11684
+ 11636 11385
+ 20 11686
= 11687 28
= 11686 0
+ 2661 11262
+ 11260 11690
+ 0 11691
+ 11261 11692
+ 978 11635
+ 11277 11694
+ 8 11695
+ 11278 11696
= 11697 0
+ 11261 11691
+ 0 11699
+ 11278 11695
+ 8 11701
= 11702 11
= 11701 0
+ 11261 11690
+ 11260 11705
+ 11278 11694
+ 11277 11707
= 11708 11296
+ 11278 2706
+ 11278 0
+ 978 11711
= 11710 11712
+ 11315 0
+ 8 11714
= 11318 11715
all 11716
spec 37 11261 1646
spec 11717 2661 11718
spec 11713 11262 11719
refl 11706
law 11721
subst 11709 11705 11640 11720 11722
+ 11278 11296
+ 11277 11711
= 11724 11725
spec 11717 11260 11718
spec 11726 11690 11727
subst 11704 11706 11641 11723 11728
refl 11700
law 11730
subst 11703 11699 11641 11729 11731
+ 11278 11
+ 8 11711
= 11733 11734
spec 11717 0 11718
spec 11735 11691 11736
subst 11698 11700 11642 11732 11737
+ 11262 11382
+ 11261 11739
+ 11635 11385
+ 11278 11741
= 11742 11711
= 11741 0
+ 11260 2752
+ 0 11745
+ 256 11746
+ 11277 2755
+ 8 11748
+ 6900 11749
= 11750 0
+ 256 11745
+ 0 11752
+ 6900 11748
+ 8 11754
= 11755 11
= 11754 0
+ 256 2752
+ 11260 11758
+ 6900 2755
+ 11277 11760
= 11761 11296
+ 6900 2706
+ 978 11311
= 11763 11764
+ 7731 11
+ 7731 0
+ 8 11767
= 11766 11768
all 11769
spec 37 256 1646
spec 11770 2661 11771
spec 11765 115 11772
refl 11759
law 11774
subst 11762 11758 11690 11773 11775
+ 6900 11296
+ 11277 11311
= 11777 11778
spec 11770 11260 11771
spec 11779 2752 11780
subst 11757 11759 11691 11776 11781
refl 11753
law 11783
subst 11756 11752 11691 11782 11784
+ 6900 11
+ 8 11311
= 11786 11787
spec 11770 0 11771
spec 11788 11745 11789
subst 11751 11753 11692 11785 11790
+ 115 11382
+ 256 11792
+ 130 11385
+ 6900 11794
= 11795 11311
= 11794 0
+ 115 11381
+ 0 11798
+ 130 11384
+ 8 11800
= 11801 11
= 11800 0
+ 115 2661
+ 11260 11804
+ 130 978
+ 11277 11806
= 11807 11296
= 131 2813
spec 18 115 1646
spec 11809 2661 11810
refl 11805
law 11812
subst 11808 11804 2752 11811 11813
+ 130 11296
+ 11277 131
= 11815 11816
+ 255 11
+ 8 1280
= 11818 11819
all 11820
spec 37 115 1646
spec 11821 11260 11822
spec 11817 2661 11823
subst 11803 11805 11745 11814 11824
refl 11799
law 11826
subst 11802 11798 11745 11825 11827
spec 11821 0 11822
spec 6570 11381 11829
subst 11797 11799 11746 11828 11830
refl 11793
law 11832
subst 11796 11792 11746 11831 11833
+ 11635 0
+ 6900 131
= 11835 11836
+ 7731 8
+ 11838 0
= 11839 11766
all 11840
spec 26 256 1646
spec 11841 115 11842
spec 11837 11382 11843
subst 11744 11793 11747 11834 11844
subst 11744 11747 11692 11791 11845
refl 11740
law 11847
subst 11743 11739 11692 11846 11848
+ 11636 0
+ 11278 11835
= 11850 11851
spec 11320 11262 11321
spec 11852 11382 11853
subst 11689 11740 11693 11849 11854
subst 11689 11693 11642 11738 11855
refl 11685
law 11857
subst 11688 11684 11642 11856 11858
+ 11637 0
+ 20 11850
= 11860 11861
spec 11332 11263 11333
spec 11862 11382 11863
subst 11639 11685 11643 11859 11864
subst 11639 11643 11267 11683 11865
+ 11264 10050
+ 11637 11251
= 11868 11860
= 11251 0
* 11375 0
* 11378 8
= 11872 0
* 11374 0
+ 58 11874
* 11377 8
+ 221 11876
= 11877 0
+ 0 11874
+ 8 11876
= 11880 11
= 11876 0
* 11259 0
+ 11883 1584
* 11276 8
+ 11885 2637
= 11886 0
+ 11260 1584
+ 11277 2637
= 11889 11296
refl 11888
law 11891
subst 11890 1584 2661 2720 11892
+ 0 2637
= 11886 11894
= 11885 0
* 130 2661
* 255 978
= 11898 0
* 5764 255
* 256 0
* 8 1584
= 11901 11902
spec 88 130 6450
spec 11903 255 11904
* 5839 255
* 6464 572
= 11907 2662
= 1584 2661
spec 69 130 1646
spec 11909 0 11910
refl 11906
law 11912
subst 11908 5839 5764 11911 11913
= 0 11907
* 2637 0
* 572 62
= 11916 11917
all 11918
spec 89 130 1646
spec 11919 0 11920
spec 6467 255 11921
subst 11915 11906 11897 11922 11913
subst 11899 11906 11900 11914 11923
subst 11899 11900 11260 11905 11924
* 130 1584
* 255 2637
= 11927 1584
refl 11926
law 11929
subst 11928 1584 2661 2720 11930
* 11276 0
* 255 1582
= 11932 11933
spec 11919 255 11920
spec 11934 0 11935
subst 11896 11926 11897 11931 11936
subst 11896 11897 11260 11925 11937
refl 11884
law 11939
subst 11895 11883 11260 11938 11940
subst 11887 11888 11381 11893 11941
* 11377 0
+ 11932 1582
= 11943 11944
* 11535 0
* 11314 0
+ 11947 62
= 11946 11948
all 11949
spec 83 11259 1646
spec 11950 255 11951
spec 11945 0 11952
subst 11882 11884 11381 11942 11953
refl 11879
law 11955
subst 11881 11874 11381 11954 11956
+ 0 11876
= 11877 11958
spec 59 0 1646
refl 11875
law 11961
subst 11959 58 0 11960 11962
subst 11878 11879 11382 11957 11963
* 11378 0
+ 58 11943
= 11965 11966
spec 11585 11374 11586
spec 11967 0 11968
subst 11873 11875 11382 11964 11969
= 11251 67
subst 11971 9479 11375 11618 11254
subst 11870 11871 11382 11970 11972
refl 11867
law 11974
subst 11869 10050 11382 11973 11975
+ 0 11251
= 11257 11977
= 11248 0
= 11248 2813
= 11247 0
= 11247 73
refl 11241
law 11983
subst 11982 9479 11375 11618 11984
subst 11981 11408 11271 11453 11985
refl 11242
law 11987
subst 11980 11241 11271 11986 11988
subst 11979 11299 11264 11336 11989
+ 11242 10050
refl 11991
law 11992
subst 11978 11242 11264 11990 11993
subst 11258 11867 11634 11976 11994
subst 11258 11634 11267 11866 11995
subst 11258 11267 11235 11633 11996
subst 11250 10050 20 11256 11997
subst 11240 11242 572 11246 11998
mp 11236 11237 11999
intro 12000
mp 11233 1646 12001
intro 12002
gen 12003
mp 11227 1646 12004
intro 12005
dne 12006
mp 11224 1646 12007
intro 12008
gen 12009
mp 525 11219 12010
intro 12011
dne 12012
mp 539 11213 12013
intro 12014
intro 12015
intro 12016
gen 12017
gen 12018
gen 12019
gen 12020
gen 12021
mp 549 11206 12022
intro 12023
+ 6212 20
* 726 12025
+ 115 12026
= 12027 0
* 0 1446
* 20 115
* 0 12030
* 115 115
* 20 12032
* 0 12033
+ 20 12030
+ 8 12035
+ 12034 12036
+ 12031 12037
+ 12029 12038
+ 67 12039
* 8 12025
+ 12041 115
* 12042 621
+ 12043 20
= 0 12044
= 12044 0
+ 12034 12035
+ 12031 12047
+ 12029 12048
+ 67 12049
+ 12050 8
* 8 20
* 8 7870
* 115 130
* 8 12054
* 130 130
* 115 12056
* 8 12057
+ 115 12054
+ 12058 12059
+ 12055 12060
+ 12053 12061
+ 12052 12062
+ 12063 20
= 12064 0
+ 12049 8
+ 67 12066
+ 12062 20
+ 12052 12068
+ 12052 0
= 12069 12070
= 12068 0
+ 12048 8
+ 12029 12073
+ 12061 20
+ 12053 12075
+ 12053 0
= 12076 12077
= 12075 0
+ 12047 8
+ 12031 12080
+ 12060 20
+ 12055 12082
+ 12055 0
= 12083 12084
= 12082 0
+ 12035 8
+ 12034 12087
+ 12059 20
+ 12058 12089
+ 12058 0
= 12090 12091
= 12089 0
+ 8 12030
+ 20 12094
+ 115 28
+ 20 116
= 12096 12097
spec 6571 8 6572
spec 12098 12030 12099
+ 12030 8
+ 20 12101
+ 12054 20
+ 115 12103
= 12104 116
+ 12054 0
+ 0 12054
= 12106 12107
spec 18 12030 1646
spec 12108 8 12109
refl 12102
law 12111
subst 12105 12101 12094 12110 12112
+ 12059 0
+ 115 12106
= 12114 12115
spec 6588 12030 6589
spec 12116 8 12117
subst 12093 12102 12095 12113 12118
subst 12093 12095 12036 12100 12119
refl 12088
law 12121
subst 12092 12087 12036 12120 12122
+ 12060 0
+ 12058 12114
= 12124 12125
* 255 255
* 130 12127
* 20 12128
+ 12129 8
+ 12130 0
+ 12129 11
= 12131 12132
all 12133
spec 26 12034 1646
spec 12134 12035 12135
spec 12126 8 12136
subst 12086 12088 12037 12123 12137
refl 12081
law 12139
subst 12085 12080 12037 12138 12140
+ 12061 0
+ 12055 12124
= 12142 12143
* 20 11259
+ 12145 8
+ 12146 0
+ 12145 11
= 12147 12148
all 12149
spec 26 12031 1646
spec 12150 12047 12151
spec 12144 8 12152
subst 12079 12081 12038 12141 12153
refl 12074
law 12155
subst 12078 12073 12038 12154 12156
+ 12062 0
+ 12053 12142
= 12158 12159
* 20 857
+ 12161 8
+ 12162 0
+ 12161 11
= 12163 12164
all 12165
spec 26 12029 1646
spec 12166 12048 12167
spec 12160 8 12168
subst 12072 12074 12039 12157 12169
refl 12067
law 12171
subst 12071 12066 12039 12170 12172
+ 12063 0
+ 12052 12158
= 12174 12175
+ 12101 0
+ 12030 11
= 12177 12178
all 12179
spec 26 67 1646
spec 12180 12049 12181
spec 12176 8 12182
subst 12065 12067 12040 12173 12183
= 12044 45
= 12043 0
+ 12031 20
+ 67 12187
* 12188 2059
+ 12055 115
+ 12052 12190
* 12191 6563
= 12192 0
+ 67 12029
+ 12194 12048
+ 12052 12053
+ 12196 0
+ 12052 12077
= 12197 12198
spec 12180 12029 12181
spec 12199 12048 12200
* 67 2059
* 12187 2059
+ 12202 12203
* 12052 6563
* 12190 6563
+ 12205 12206
= 12207 0
+ 12194 12203
+ 12196 12206
= 12210 12197
= 12206 0
+ 12031 12034
+ 12213 12035
+ 12055 12058
+ 12215 0
+ 12055 12091
= 12216 12217
spec 12150 12034 12151
spec 12218 12035 12219
* 12031 2059
* 20 2059
+ 12221 12222
* 12055 6563
* 115 6563
+ 12224 12225
= 12226 0
+ 12213 12222
+ 12215 12225
= 12229 12216
= 12225 0
+ 11421 12030
* 115 54
+ 12233 12054
= 12234 12107
spec 56 20 1646
refl 12232
law 12237
subst 12235 11421 20 12236 12238
* 115 292
+ 12233 314
= 12240 12241
* 130 11
+ 5902 5839
= 12243 12244
all 12245
spec 77 20 1646
spec 12246 54 12247
spec 12242 115 12248
subst 12231 12232 12035 12239 12249
refl 12228
law 12251
subst 12230 12222 12035 12250 12252
+ 0 12225
= 12226 12254
= 12224 0
* 12031 54
* 12031 115
+ 12257 12258
* 12055 54
* 12055 130
+ 12260 12261
= 12262 0
+ 12031 12258
+ 12055 12261
= 12265 12084
= 12261 0
* 12030 115
* 0 12268
* 12054 130
* 8 12270
= 12271 62
* 12054 0
* 115 5839
= 12273 12274
all 6463
spec 89 20 1646
spec 12276 115 12277
spec 12275 115 12278
refl 12269
law 12280
subst 12272 12268 12033 12279 12281
* 12055 0
* 8 12273
= 12283 12284
spec 88 12030 6450
spec 12285 115 12286
subst 12267 12269 12034 12282 12287
refl 12264
law 12289
subst 12266 12258 12034 12288 12290
+ 0 12261
= 12262 12292
spec 56 12031 1646
refl 12259
law 12295
subst 12293 12257 12031 12294 12296
subst 12263 12264 12213 12291 12297
* 12055 292
+ 12260 12283
= 12299 12300
* 12145 11
* 12145 8
* 12145 0
+ 12303 12304
= 12302 12305
all 12306
spec 77 12031 1646
spec 12307 54 12308
spec 12301 115 12309
subst 12256 12259 12213 12298 12310
refl 12223
law 12312
subst 12255 12221 12213 12311 12313
subst 12227 12228 12214 12253 12314
* 12190 0
+ 12283 314
= 12316 12317
* 12146 0
+ 12304 62
= 12319 12320
all 12321
spec 83 12031 1646
spec 12322 20 12323
spec 12318 2059 12324
subst 12212 12223 12214 12315 12325
subst 12212 12214 12048 12220 12326
refl 12209
law 12328
subst 12211 12203 12048 12327 12329
+ 0 12206
= 12207 12331
= 12205 0
* 67 54
* 67 115
+ 12334 12335
* 12052 54
* 12052 130
+ 12337 12338
= 12339 0
+ 67 12335
+ 12052 12338
= 12342 12070
* 12052 0
* 8 73
= 12344 12345
spec 88 8 6450
spec 12346 115 12347
refl 12341
law 12349
subst 12343 12335 12029 12348 12350
+ 0 12338
= 12339 12352
spec 56 67 1646
refl 12336
law 12355
subst 12353 12334 67 12354 12356
subst 12340 12341 12194 12351 12357
* 12052 292
+ 12337 12344
= 12359 12360
* 12030 11
* 12030 8
* 12030 0
+ 12363 12364
= 12362 12365
all 12366
spec 77 67 1646
spec 12367 54 12368
spec 12361 115 12369
subst 12333 12336 12194 12358 12370
refl 12204
law 12372
subst 12332 12202 12194 12371 12373
subst 12208 12209 12195 12330 12374
* 12191 0
+ 12344 12316
= 12376 12377
* 12101 0
+ 12364 62
= 12379 12380
all 12381
spec 83 67 1646
spec 12382 12187 12383
spec 12378 2059 12384
subst 12193 12204 12195 12375 12385
subst 12193 12195 12050 12201 12386
* 12188 359
* 12191 621
= 12389 12376
= 621 0
spec 11809 54 11810
= 0 1692
= 1692 0
= 11596 196
add0 115
law 12396
refl 6542
law 12398
subst 12395 6322 115 12397 12399
addS 115 1
law 12401
subst 12394 6542 359 12400 12402
refl 1673
law 12404
subst 12393 1673 359 12403 12405
subst 12391 1673 2059 12392 12406
refl 12388
law 12408
subst 12390 359 2059 12407 12409
* 0 621
= 12043 12411
= 12042 0
+ 67 12031
+ 12414 20
+ 12052 12055
+ 12416 0
+ 12052 12084
= 12417 12418
spec 12180 12031 12181
spec 12419 20 12420
= 12042 2893
= 12041 0
* 0 12094
* 8 28
+ 12052 62
= 12425 12426
spec 76 8 11471
spec 12427 12030 12428
= 12041 62
= 12025 0
= 12025 45
spec 6454 20 6455
refl 505
law 12434
subst 12432 409 12030 12433 12435
subst 12431 12101 12094 12110 12436
refl 508
law 12438
subst 12430 505 12094 12437 12439
subst 12423 12424 12414 12429 12440
refl 509
law 12442
subst 12422 508 12414 12441 12443
subst 12413 12415 12188 12421 12444
refl 510
law 12446
subst 12412 509 12188 12445 12447
subst 12186 12388 12189 12410 12448
subst 12186 12189 12050 12387 12449
refl 511
law 12451
subst 12185 510 12050 12450 12452
subst 12046 12051 12040 12184 12453
subst 12045 511 12040 12454 12452
+ 12034 12094
+ 12031 12456
+ 12029 12457
+ 67 12458
+ 20 12459
+ 20 12054
+ 12058 12461
+ 12055 12462
+ 12053 12463
+ 12052 12464
+ 115 12465
= 12466 0
+ 20 12458
+ 67 12468
+ 115 12464
+ 12052 12470
= 12471 12070
= 12470 0
+ 20 12457
+ 12029 12474
+ 115 12463
+ 12053 12476
= 12477 12077
= 12476 0
+ 20 12456
+ 12031 12480
+ 115 12462
+ 12055 12482
= 12483 12084
= 12482 0
+ 12034 12095
+ 115 12461
+ 12058 12487
= 12488 12091
refl 12486
law 12490
subst 12489 12095 12036 12100 12491
+ 115 12091
+ 12058 116
= 12493 12494
spec 6571 12034 6572
spec 12495 12094 12496
subst 12485 12486 12037 12492 12497
refl 12481
law 12499
subst 12484 12480 12037 12498 12500
+ 115 12084
+ 12055 116
= 12502 12503
spec 6571 12031 6572
spec 12504 12456 12505
subst 12479 12481 12038 12501 12506
refl 12475
law 12508
subst 12478 12474 12038 12507 12509
+ 115 12077
+ 12053 116
= 12511 12512
spec 6571 12029 6572
spec 12513 12457 12514
subst 12473 12475 12039 12510 12515
refl 12469
law 12517
subst 12472 12468 12039 12516 12518
+ 115 12070
+ 12052 116
= 12520 12521
spec 6571 67 6572
spec 12522 12458 12523
subst 12467 12469 12040 12519 12524
= 12027 116
= 12026 0
+ 0 1083
+ 54 12528
* 12529 12094
+ 8 942
+ 54 12531
* 12532 12461
= 12533 0
+ 12029 12213
+ 67 12535
+ 12094 12536
+ 12053 12215
+ 12052 12538
+ 12461 12539
= 12540 0
+ 12034 12030
+ 12031 12542
+ 12029 12543
+ 67 12544
+ 8 12545
+ 12058 12054
+ 12055 12547
+ 12053 12548
+ 12052 12549
+ 20 12550
= 12551 0
+ 8 12544
+ 67 12553
+ 20 12549
+ 12052 12555
= 12556 12070
= 12555 0
+ 8 12543
+ 12029 12559
+ 20 12548
+ 12053 12561
= 12562 12077
= 12561 0
+ 8 12542
+ 12031 12565
+ 20 12547
+ 12055 12567
= 12568 12084
+ 20 12091
+ 12058 28
= 12570 12571
spec 11665 12034 11666
spec 12572 12030 12573
refl 12566
law 12575
subst 12569 12565 12456 12574 12576
+ 20 12084
+ 12055 28
= 12578 12579
spec 11665 12031 11666
spec 12580 12542 12581
subst 12564 12566 12457 12577 12582
refl 12560
law 12584
subst 12563 12559 12457 12583 12585
+ 20 12077
+ 12053 28
= 12587 12588
spec 11665 12029 11666
spec 12589 12543 12590
subst 12558 12560 12458 12586 12591
refl 12554
law 12593
subst 12557 12553 12458 12592 12594
+ 20 12070
+ 12052 28
= 12596 12597
spec 11665 67 11666
spec 12598 12544 12599
subst 12552 12554 12459 12595 12600
+ 12030 12536
+ 8 12602
+ 12054 12539
+ 20 12604
= 12605 28
= 12604 0
+ 12030 12535
+ 67 12608
+ 12054 12538
+ 12052 12610
= 12611 12070
= 12610 0
+ 12030 12213
+ 12029 12614
+ 12054 12215
+ 12053 12616
= 12617 12077
= 12616 0
+ 12030 12034
+ 12031 12620
+ 12054 12058
+ 12055 12622
= 12623 12084
spec 12108 12034 12109
refl 12621
law 12626
subst 12624 12620 12542 12625 12627
+ 12054 12084
+ 12055 12106
= 12629 12630
+ 11259 11
+ 11259 0
+ 8 12633
= 12632 12634
all 12635
spec 37 12030 1646
spec 12636 12031 12637
spec 12631 12034 12638
subst 12619 12621 12543 12628 12639
refl 12615
law 12641
subst 12618 12614 12543 12640 12642
+ 12054 12077
+ 12053 12106
= 12644 12645
spec 12636 12029 12637
spec 12646 12213 12647
subst 12613 12615 12544 12643 12648
refl 12609
law 12650
subst 12612 12608 12544 12649 12651
+ 12054 12070
+ 12052 12106
= 12653 12654
spec 12636 67 12637
spec 12655 12535 12656
subst 12607 12609 12545 12652 12657
refl 12603
law 12659
subst 12606 12602 12545 12658 12660
+ 12461 0
+ 20 12106
= 12662 12663
spec 11332 12030 11333
spec 12664 12536 12665
subst 12541 12603 12546 12661 12666
subst 12541 12546 12459 12601 12667
* 54 12094
* 12528 12094
+ 12669 12670
* 54 12461
* 12531 12461
+ 12672 12673
= 12674 0
+ 12094 12670
+ 12461 12673
= 12677 12662
= 12673 0
+ 12029 12034
+ 12414 12680
+ 12053 12058
+ 12416 12682
= 12683 0
+ 12031 12680
+ 67 12685
+ 12055 12682
+ 12052 12687
= 12688 12070
+ 12055 12077
+ 12053 12084
= 12690 12691
+ 12145 0
+ 8 12693
= 12148 12694
all 12695
spec 37 12031 1646
spec 12696 12029 12697
spec 12692 12034 12698
refl 12686
law 12700
subst 12689 12685 12535 12699 12701
spec 12419 12680 12420
subst 12684 12686 12536 12702 12703
* 1083 12094
+ 12424 12705
* 8 12461
* 942 12461
+ 12707 12708
= 12709 0
+ 12414 12705
+ 12416 12708
= 12712 12417
= 12708 0
* 1083 8
* 1083 12030
+ 12715 12716
* 942 20
* 942 12054
+ 12718 12719
= 12720 0
+ 12029 12716
+ 12053 12719
= 12723 12077
= 12719 0
* 115 12030
* 0 12726
* 130 12054
* 8 12728
= 12729 62
= 12728 0
* 409 115
* 6212 130
= 12733 5764
refl 12732
law 12735
subst 12734 409 12030 12433 12736
= 0 12733
* 6212 0
* 130 314
= 12739 12740
spec 6468 20 6469
spec 12741 115 12742
subst 12738 12732 12726 12743 12736
subst 12731 12732 12268 12737 12744
subst 12731 12268 12033 12279 12745
refl 12727
law 12747
subst 12730 12726 12033 12746 12748
spec 6449 12030 6451
subst 12725 12727 12034 12749 12750
refl 12722
law 12752
subst 12724 12716 12034 12751 12753
+ 0 12719
= 12720 12755
= 12718 0
* 0 151
* 8 149
= 12759 62
spec 6454 8 6455
refl 12758
law 12762
subst 12760 151 1446 12761 12763
spec 6449 8 6451
subst 12757 12758 12029 12764 12765
refl 12717
law 12767
subst 12756 12715 12029 12766 12768
subst 12721 12722 12680 12754 12769
* 942 28
+ 12718 6447
= 12771 12772
* 20 255
* 12774 11
* 12774 8
* 12774 0
+ 12776 12777
= 12775 12778
all 12779
spec 77 1083 1646
spec 12780 8 12781
spec 12773 12030 12782
subst 12714 12717 12680 12770 12783
refl 12711
law 12785
subst 12713 12705 12680 12784 12786
+ 0 12708
= 12709 12788
refl 12706
law 12790
subst 12789 12424 12414 12429 12791
subst 12710 12711 12681 12787 12792
* 12531 0
+ 62 6447
= 12794 12795
spec 82 1083 11497
spec 12796 12094 12797
subst 12679 12706 12681 12793 12798
subst 12679 12681 12536 12704 12799
refl 12676
law 12801
subst 12678 12670 12536 12800 12802
+ 0 12673
= 12674 12804
= 12672 0
* 54 12030
+ 221 12807
* 54 12054
+ 1735 12809
= 12810 0
+ 8 12807
+ 20 12809
= 12813 28
spec 59 12030 1646
refl 12812
law 12816
subst 12814 12807 12030 12815 12817
+ 0 12809
= 12810 12819
refl 12808
law 12821
subst 12820 221 8 2177 12822
subst 12811 12812 12094 12818 12823
* 54 28
+ 1735 58
= 12825 12826
* 54 11
+ 221 58
= 12828 12829
all 12830
spec 77 54 1646
spec 12831 8 12832
spec 12827 12030 12833
subst 12806 12808 12094 12824 12834
refl 12671
law 12836
subst 12805 12669 12094 12835 12837
subst 12675 12676 12537 12803 12838
* 12532 0
+ 58 12794
= 12840 12841
spec 11585 12528 11586
spec 12842 12094 12843
subst 12534 12671 12537 12839 12844
subst 12534 12537 12459 12668 12845
* 12529 505
* 12532 12025
= 12848 12840
refl 12847
law 12850
subst 12849 505 12094 12437 12851
* 0 12025
= 12026 12853
= 726 0
+ 12528 54
+ 12531 54
= 12857 0
+ 54 1083
+ 0 12859
+ 8 292
+ 54 11
= 12861 12862
spec 37 0 1646
spec 36 54 12864
spec 12863 1083 12865
+ 1083 54
+ 0 12867
+ 942 54
+ 8 12869
= 12870 11
+ 942 0
+ 0 942
= 12872 12873
spec 18 1083 1646
spec 12874 54 12875
refl 12868
law 12877
subst 12871 12867 12859 12876 12878
+ 12531 0
+ 8 12872
= 12880 12881
spec 25 1083 11368
spec 12882 54 12883
subst 12858 12868 12860 12879 12884
subst 12858 12860 12529 12866 12885
s 12528
= 0 12857
+ 12528 1
s 12889
+ 12531 1
s 12891
= 12892 196
add0 12528
law 12894
refl 12890
law 12896
subst 12893 12889 12528 12895 12897
addS 12528 1
law 12899
subst 12858 12890 12887 12898 12900
refl 12856
law 12902
subst 12888 12856 12887 12901 12903
= 726 196
= 628 0
* 2059 0
* 6563 8
= 12908 0
+ 58 314
+ 221 5902
= 12911 0
+ 0 314
+ 8 5902
= 12914 11
refl 12913
law 12916
subst 12915 314 1083 6456 12917
+ 0 5902
= 12911 12919
refl 12910
law 12921
subst 12920 58 0 11960 12922
subst 12912 12913 12528 12918 12923
* 6563 0
+ 58 5839
= 12925 12926
spec 11585 115 11586
spec 12927 0 12928
subst 12909 12910 12528 12924 12929
= 628 67
refl 364
law 12932
subst 12931 359 2059 12407 12933
subst 12906 12907 12528 12930 12934
refl 504
law 12936
subst 12905 364 12528 12935 12937
subst 12855 12887 12856 12904 12938
subst 12855 12856 12529 12886 12939
refl 506
law 12941
subst 12854 504 12529 12940 12942
subst 12527 12847 12530 12852 12943
subst 12527 12530 12459 12846 12944
refl 507
law 12946
subst 12526 506 12459 12945 12947
subst 12028 12460 12040 12525 12948
subst 12028 12040 511 12455 12949
gen 12950
gen 12951
gen 12952
gen 12953
mp 516 12024 12954
intro 12955
imp 483 10807
all 12957
imp 12958 92
all 12959
imp 12960 92
imp 207 12961
all 12962
spec 12962 0 1646
spec 95 0 1646
mp 95 12964 12965
intro 12966
imp 363 10807
all 12968
imp 12969 92
all 12970
imp 12971 92
imp 439 12972
imp 12962 12973
all 12974
= 10 1
imp 12976 92
all 12977
imp 12978 92
imp 12979 494
all 12980
imp 12981 92
all 12982
imp 12983 92
imp 100 12984
ind 12962
* 9 115
s 12987
* 12988 0
* 241 1
s 12990
= 12989 12991
imp 12992 92
all 12993
imp 12994 92
imp 12979 12995
all 12996
spec 12982 1 1646
spec 184 0 1646
imp 100 189
imp 239 13000
imp 111 7177
imp 1362 13002
all 13003
spec 128 196 1646
spec 13004 1 13005
spec 13001 0 13006
mp 12979 13007 1646
mp 100 13008 4120
mp 183 12999 13009
intro 13010
dne 13011
intro 13012
gen 13013
mp 12997 12998 13014
intro 13015
intro 13016
mp 12985 12986 13017
spec 10009 8 10010
mp 105 13019 10012
mp 439 13020 1646
mp 207 1646 13021
= 10 621
imp 13023 92
all 13024
imp 13025 92
* 9510 20
s 13027
= 10817 13028
imp 13029 92
all 13030
imp 13031 92
imp 13026 13032
all 13033
imp 13034 92
all 13035
imp 13036 92
* 444 8
= 13038 11005
imp 13039 92
all 13040
imp 13041 92
imp 13042 92
all 13043
= 116 115
imp 13045 92
all 13046
imp 13047 92
* 574 8
= 13049 11016
imp 13050 92
all 13051
imp 13052 92
imp 13053 92
all 13054
imp 13055 92
imp 10798 13056
imp 3782 13057
imp 9508 13058
imp 1266 13059
imp 3039 9554
imp 305 13061
all 13062
* 745 8
s 11041
= 13064 13065
imp 13066 92
all 13067
imp 13068 92
imp 13069 92
all 13070
imp 13071 92
imp 439 13072
imp 3322 13073
imp 13063 13074
imp 3354 13075
all 13076
= 62 750
imp 13078 92
all 13079
imp 13080 92
imp 424 13081
imp 305 13082
all 13083
* 778 8
* 8792 0
s 13086
= 13085 13087
imp 13088 92
all 13089
imp 13090 92
imp 13091 92
all 13092
imp 13093 92
imp 439 13094
imp 435 13095
imp 13084 13096
imp 3444 13097
all 13098
all 13099
spec 460 115 1646
spec 13100 20 13101
spec 13077 20 13102
spec 13060 8 13103
mp 420 13104 1646
mp 431 13105 1646
spec 95 20 1646
mp 13048 13106 13107
mp 800 13108 1646
= 10 623
imp 13110 92
all 13111
imp 13112 92
* 11146 20
s 13114
= 11174 13115
imp 13116 92
all 13117
imp 13118 92
imp 13113 13119
all 13120
imp 13121 92
all 13122
imp 13123 92
= 10 849
imp 13125 92
all 13126
imp 13127 92
* 9759 0
* 9790 20
s 13130
= 13129 13131
imp 13132 92
all 13133
imp 13134 92
imp 13128 13135
all 13136
imp 13137 92
all 13138
imp 13139 92
* 130 13115
+ 13141 20
* 11146 13142
s 13143
= 11174 13144
imp 13145 92
all 13146
imp 13147 92
imp 13113 13148
all 13149
* 20 11005
+ 13151 0
spec 13138 13152 1646
* 778 0
= 13154 8
imp 13155 92
all 13156
imp 13157 92
s 11251
* 10866 13159
* 115 13159
+ 13161 8
* 9510 13162
s 13163
= 0 13144
* 11146 0
s 13166
* 130 13167
+ 13168 0
* 11146 13169
s 13170
* 11148 13167
= 13171 13172
* 9790 0
s 13174
* 8 13175
+ 13176 0
* 9790 13177
s 13178
* 9790 8
s 13180
* 13181 13175
= 13179 13182
all 13183
spec 471 9510 1646
spec 13184 115 13185
spec 13173 8 13186
refl 13164
law 13188
subst 13165 13164 13160 13187 13189
= 0 130
imp 13191 92
* 11148 13115
= 11174 13193
imp 13194 92
all 13195
imp 13196 92
* 9790 255
s 13198
= 13154 13199
imp 13200 92
all 13201
imp 13202 92
* 13199 8
= 13154 13204
imp 13205 92
all 13206
imp 13207 92
imp 13203 13208
= 11098 20
imp 13210 92
all 13211
imp 13212 92
= 11098 72
imp 13214 92
all 13215
imp 13216 92
imp 13213 13217
all 13218
* 196 572
s 13220
spec 325 13221 1646
spec 13219 10866 13222
spec 13209 13159 13223
= 10 255
imp 13225 92
all 13226
imp 13227 92
= 13129 13199
imp 13229 92
all 13230
imp 13231 92
imp 4289 13232
spec 13233 0 1646
spec 212 130 10753
spec 328 0 1646
spec 327 130 13236
mp 13113 13237 1646
mp 1336 13235 13238
mp 13192 13239 1646
mp 13228 13234 13240
mp 11178 13224 13241
mp 13197 1646 13242
intro 13243
* 9790 115
s 13245
* 13199 13246
= 13129 13247
imp 13248 92
all 13249
imp 13250 92
subst 4301 0 130 1646 4404
* 849 750
s 13253
* 13254 0
= 13255 8
imp 13256 92
all 13257
imp 13258 92
* 13159 10866
= 0 13193
* 11148 0
* 0 11148
= 13262 13263
spec 69 10866 1646
spec 13264 13159 13265
refl 13160
law 13267
subst 13261 13160 13260 13266 13268
* 8762 0
= 13270 13115
imp 13271 92
all 13272
imp 13273 92
= 13255 13246
imp 13275 92
all 13276
imp 13277 92
* 13246 8
= 13255 13279
imp 13280 92
all 13281
imp 13282 92
imp 13278 13283
* 3362 783
s 13285
* 13286 0
= 13287 20
imp 13288 92
all 13289
imp 13290 92
= 13287 72
imp 13292 92
all 13293
imp 13294 92
imp 13291 13295
all 13296
spec 325 8733 1646
spec 13297 13159 13298
spec 13284 10866 13299
* 8733 20
= 13301 13159
spec 13272 20 1646
mp 13302 13303 1646
intro 13304
mp 13274 13300 13305
subst 13259 13260 13160 13269 13306
subst 13251 130 0 13252 13307
mp 13197 1646 13308
intro 13309
mp 13192 13244 13310
intro 13311
dne 13312
subst 13158 13160 13164 13190 13313
intro 13314
gen 13315
mp 13150 13153 13316
intro 13317
mp 13140 1646 13318
intro 13319
gen 13320
mp 13041 1646 13321
intro 13322
dne 13323
mp 13124 1646 13324
intro 13325
gen 13326
mp 13044 13109 13327
intro 13328
dne 13329
mp 13037 1646 13330
intro 13331
gen 13332
mp 12960 13022 13333
intro 13334
dne 13335
intro 13336
intro 13337
gen 13338
mp 12975 13018 13339
mp 12963 12967 13340
intro 13341
intro 13342
gen 13343
gen 13344
mp 503 12956 13345
intro 13346
s 151
* 20 13348
+ 13349 8
* 115 13350
s 13351
= 13352 0
* 20 20
* 8 13354
* 0 13355
+ 7701 12052
+ 13356 13357
+ 54 13358
s 409
* 13360 13348
= 0 13361
= 13361 0
+ 54 12052
+ 54 7701
* 13364 13365
+ 54 12030
+ 54 1446
* 13367 13368
= 13369 0
+ 13356 12052
+ 13365 13371
* 8 12033
+ 13373 12030
+ 13368 13374
= 13375 0
+ 7701 13371
+ 54 13377
+ 1446 13374
+ 54 13379
= 13380 292
+ 13373 0
+ 1446 13382
+ 1446 0
+ 13373 13384
= 13383 13385
+ 7870 11
+ 7870 0
+ 8 13388
= 13387 13389
all 13390
spec 37 7701 1646
spec 13391 13356 13392
spec 13386 12052 13393
refl 13378
law 13395
subst 13381 13377 13358 13394 13396
+ 13368 0
+ 54 13384
= 13398 13399
+ 11581 0
= 13401 12862
all 13402
spec 26 54 1646
spec 13403 7701 13404
spec 13400 13371 13405
subst 13376 13378 13359 13397 13406
* 54 13365
* 12052 13365
+ 13408 13409
* 54 13368
* 12030 13368
+ 13411 13412
= 13413 0
+ 13365 13409
+ 13368 13412
= 13416 13398
= 13412 0
+ 12052 13356
+ 12030 0
+ 0 12030
= 13420 13421
spec 18 12052 1646
spec 13422 13356 13423
* 12052 7701
+ 12337 13425
* 12030 54
* 12030 1446
+ 13427 13428
= 13429 0
+ 12052 13425
+ 12030 13428
= 13432 13420
= 13428 0
* 0 13354
* 8 13435
* 8 12032
* 20 13437
= 13438 0
* 67 13354
spec 12346 13354 12347
* 62 13354
* 72 12032
* 0 12032
= 13443 13444
= 73 7701
spec 69 8 1646
spec 13446 0 13447
refl 13442
law 13449
subst 13445 62 67 13448 13450
= 0 13443
* 151 0
* 115 62
= 13453 13454
all 13455
spec 89 8 1646
spec 13456 0 13457
spec 87 13354 13458
subst 13452 13442 13436 13459 13450
subst 13439 13442 13440 13451 13460
subst 13439 13440 13356 13441 13461
* 20 7701
* 8 13463
* 115 1446
* 20 13465
= 13466 73
= 13465 0
* 7701 20
* 1446 0
* 8 314
= 13470 13471
spec 88 20 6450
spec 13472 20 13473
* 73 20
* 151 115
= 13476 1083
= 314 1083
spec 69 20 1646
spec 13478 0 13479
refl 13475
law 13481
subst 13477 73 7701 13480 13482
= 0 13476
spec 12276 0 12277
spec 13455 20 13485
subst 13484 13475 13463 13486 13482
subst 13468 13475 13469 13483 13487
subst 13468 13469 13435 13474 13488
refl 13464
law 13490
subst 13467 13463 13435 13489 13491
* 20 314
= 12364 13493
spec 13456 20 13457
spec 13494 7701 13495
subst 13434 13464 13436 13492 13496
subst 13434 13436 13356 13462 13497
refl 13431
law 13499
subst 13433 13425 13356 13498 13500
+ 0 13428
= 13429 13502
spec 56 12052 1646
refl 13426
law 13505
subst 13503 12337 12052 13504 13506
subst 13430 13431 13419 13501 13507
* 12030 292
+ 13427 12364
= 13509 13510
* 12054 11
* 12054 8
+ 13513 12273
= 13512 13514
all 13515
spec 77 12052 1646
spec 13516 54 13517
spec 13511 7701 13518
subst 13418 13426 13419 13508 13519
subst 13418 13419 13371 13424 13520
refl 13415
law 13522
subst 13417 13409 13371 13521 13523
+ 0 13412
= 13413 13525
= 13411 0
* 54 54
* 54 7701
+ 13528 13529
* 54 1446
+ 13528 13531
= 13532 0
+ 54 13529
+ 54 13531
= 13535 292
spec 59 7701 1646
refl 13534
law 13538
subst 13536 13529 7701 13537 13539
+ 0 13531
= 13532 13541
spec 59 54 1646
refl 13530
law 13544
subst 13542 13528 54 13543 13545
subst 13533 13534 13365 13540 13546
* 54 292
+ 13528 58
= 13548 13549
spec 12831 54 12832
spec 13550 7701 13551
subst 13527 13530 13365 13547 13552
refl 13410
law 13554
subst 13526 13408 13365 13553 13555
subst 13414 13415 13372 13524 13556
* 13367 0
+ 58 12364
= 13558 13559
spec 11585 12052 11586
spec 13560 13365 13561
subst 13370 13410 13372 13557 13562
subst 13370 13372 13359 13407 13563
* 13364 462
* 13367 13348
= 13566 13558
= 13348 0
+ 7701 54
+ 0 1446
= 13384 13570
spec 18 7701 1646
spec 13571 54 13572
s 7701
+ 1446 54
= 0 13575
= 13575 0
+ 7701 1
s 13578
+ 1446 1
s 13580
= 13581 196
add0 7701
law 13583
refl 13579
law 13585
subst 13582 13578 7701 13584 13586
addS 7701 1
law 13588
subst 13577 13579 13574 13587 13589
refl 13569
law 13591
subst 13576 13569 13574 13590 13592
= 13348 196
refl 462
law 13595
subst 13594 73 7701 13480 13596
subst 13568 13574 13569 13593 13597
subst 13568 13569 13365 13573 13598
refl 13565
law 13600
subst 13567 462 13365 13599 13601
* 0 13348
= 13361 13603
= 13360 0
+ 12052 54
spec 13422 54 13423
s 12052
+ 12030 54
= 0 13609
= 13609 0
+ 12052 1
s 13612
+ 12030 1
s 13614
= 13615 196
add0 12052
law 13617
refl 13613
law 13619
subst 13616 13612 12052 13618 13620
addS 12052 1
law 13622
subst 13611 13613 13608 13621 13623
refl 13606
law 13625
subst 13610 13606 13608 13624 13626
= 13360 196
spec 13478 8 13479
refl 467
law 13630
subst 13628 72 12052 13629 13631
subst 13605 13608 13606 13627 13632
subst 13605 13606 13364 13607 13633
refl 468
law 13635
subst 13604 467 13364 13634 13636
subst 13363 13565 13366 13602 13637
subst 13363 13366 13359 13564 13638
subst 13362 468 13359 13639 13636
+ 13358 54
+ 1446 12030
+ 13373 13642
+ 13643 54
= 13644 0
+ 54 13357
+ 13356 13646
+ 13373 292
+ 54 13382
= 13648 13649
* 20 12057
+ 13651 11
+ 13651 0
+ 8 13653
= 13652 13654
all 13655
spec 37 13356 1646
spec 13656 54 13657
spec 13650 13357 13658
+ 13357 54
+ 13356 13660
+ 13642 54
+ 13373 13662
= 13663 13382
= 13662 0
+ 7701 13364
+ 1446 292
= 13667 13399
spec 13391 54 13392
spec 13668 12052 13669
+ 7701 13606
+ 1446 13609
= 13672 13384
refl 13671
law 13674
subst 13673 13606 13364 13607 13675
+ 13642 0
+ 1446 13420
= 13677 13678
+ 7870 8
+ 13680 0
= 13681 13387
all 13682
spec 26 7701 1646
spec 13683 12052 13684
spec 13679 54 13685
subst 13665 13671 13666 13676 13686
subst 13665 13666 13646 13670 13687
refl 13661
law 13689
subst 13664 13660 13646 13688 13690
+ 13643 0
+ 13373 13677
= 13692 13693
+ 13651 8
+ 13695 0
= 13696 13652
all 13697
spec 26 13356 1646
spec 13698 13357 13699
spec 13694 54 13700
subst 13645 13661 13647 13691 13701
subst 13645 13647 13359 13659 13702
s 13358
= 0 13644
+ 13358 1
s 13706
+ 13643 1
s 13708
= 13709 196
add0 13358
law 13711
refl 13707
law 13713
subst 13710 13706 13358 13712 13714
addS 13358 1
law 13716
subst 13645 13707 13704 13715 13717
refl 13641
law 13719
subst 13705 13641 13704 13718 13720
= 13352 196
= 13351 0
* 0 12052
+ 13724 8
+ 0 13725
* 20 13726
* 8 12030
+ 13728 20
+ 8 13729
* 115 13730
= 13731 0
* 20 13725
+ 73 13733
* 115 13729
+ 151 13735
= 13736 0
+ 7701 13733
+ 1446 13735
= 13739 13384
= 13735 0
* 20 13724
+ 13742 72
* 115 13728
+ 13744 409
= 13745 0
+ 13356 72
+ 13373 409
= 13748 13382
refl 13747
law 13750
subst 13749 72 12052 13629 13751
+ 0 409
= 13745 13753
= 13744 0
* 20 12052
* 0 13756
* 8 12726
= 13758 62
= 12726 0
* 12052 20
spec 13494 20 13495
* 72 20
= 12732 1083
refl 13763
law 13765
subst 13764 72 12052 13629 13766
= 0 12732
* 409 0
* 115 73
= 13769 13770
spec 12276 8 12277
spec 13771 20 13772
subst 13768 13763 13756 13773 13766
subst 13760 13763 13761 13767 13774
subst 13760 13761 13355 13762 13775
refl 13757
law 13777
subst 13759 13756 13355 13776 13778
* 7701 12052
spec 13472 12052 13473
* 73 12052
* 151 12030
= 13783 12031
refl 13782
law 13785
subst 13784 73 7701 13480 13786
= 0 13783
spec 13455 12052 13485
subst 13788 13782 13742 13789 13786
subst 13755 13782 13780 13787 13790
subst 13755 13780 13757 13781 13791
subst 13755 13757 13356 13779 13792
refl 13743
law 13794
subst 13754 13742 13356 13793 13795
subst 13746 13747 13371 13752 13796
+ 13728 0
* 115 13798
+ 13744 314
= 13799 13800
spec 12246 13724 12247
spec 13801 8 13802
subst 13741 13743 13371 13797 13803
refl 13738
law 13805
subst 13740 13733 13371 13804 13806
+ 0 13735
= 13736 13808
refl 13734
law 13810
subst 13809 73 7701 13480 13811
subst 13737 13738 13377 13807 13812
spec 12246 0 12247
spec 11434 13725 13814
subst 13732 13734 13377 13813 13815
subst 13732 13377 13358 13394 13816
= 13351 314
= 13350 0
+ 13725 0
+ 13729 8
= 13821 0
+ 13724 16
+ 13728 11
+ 8 13798
= 13824 13825
* 20 12054
+ 13827 11
+ 13827 0
+ 8 13829
= 13828 13830
all 13831
spec 37 13724 1646
spec 13832 0 13833
spec 13826 8 13834
+ 13724 11
+ 13728 21
= 13837 13798
refl 13836
law 13839
subst 13838 11 16 11623 13840
+ 13729 0
+ 13728 28
= 13842 13843
+ 13827 8
+ 13845 0
= 13846 13828
all 13847
spec 26 13724 1646
spec 13848 8 13849
spec 13844 0 13850
subst 13822 13836 13823 13841 13851
subst 13822 13823 13726 13835 13852
= 13350 16
= 13349 0
* 8 13365
* 20 13368
= 13857 0
+ 8 13724
spec 10776 13724 10777
* 8 7701
+ 11418 13861
* 20 1446
+ 11421 13863
= 13864 0
+ 8 13861
+ 20 13863
= 13867 28
= 13863 0
* 67 20
spec 12346 20 12347
* 62 20
* 72 115
= 13873 1083
refl 13872
law 13875
subst 13874 62 67 13448 13876
= 0 13873
spec 87 20 13458
subst 13878 13872 13861 13879 13876
subst 13869 13872 13870 13877 13880
subst 13869 13870 13724 13871 13881
refl 13866
law 13883
subst 13868 13861 13724 13882 13884
+ 0 13863
= 13864 13886
refl 13862
law 13888
subst 13887 11418 8 6289 13889
subst 13865 13866 13859 13885 13890
spec 11450 7701 11451
subst 13858 13862 13859 13891 13892
subst 13858 13859 13725 13860 13893
= 13349 73
refl 463
law 13896
subst 13895 462 13365 13599 13897
subst 13855 13856 13725 13894 13898
refl 464
law 13900
subst 13854 463 13725 13899 13901
subst 13819 13820 13726 13853 13902
refl 465
law 13904
subst 13818 464 13726 13903 13905
subst 13723 13727 13358 13817 13906
refl 466
law 13908
subst 13722 465 13358 13907 13909
subst 13353 13704 13641 13721 13910
subst 13353 13641 13359 13703 13911
subst 13353 13359 468 13640 13912
gen 13913
gen 13914
gen 13915
mp 472 13347 13916
intro 13917
* 8111 8
* 8733 0
s 13920
= 13919 13921
imp 13922 92
all 13923
imp 13924 92
imp 13925 92
all 13926
imp 13927 92
= 61 255
imp 13929 92
all 13930
spec 9507 196 1646
spec 296 0 1646
mp 296 13932 13933
imp 695 189
imp 9358 13935
spec 13004 20 13005
spec 13936 115 13937
+ 196 8
= 13939 20
spec 481 8 1646
+ 9 20
= 13942 0
+ 54 16
+ 171 8
= 0 13945
= 13945 0
+ 2100 8
= 13948 0
+ 54 21
= 13950 292
refl 12862
law 13952
subst 13951 11 16 11623 13953
+ 2100 0
+ 54 28
= 13955 13956
spec 13403 8 13404
spec 13957 0 13958
subst 13949 12862 13944 13954 13959
= 13945 16
= 171 0
spec 10776 54 10777
= 0 1654
= 6541 196
refl 2869
law 13966
subst 13965 2157 8 2159 13967
addS 8 1
law 13969
subst 2415 2869 9 13968 13970
refl 1661
law 13972
subst 13964 1661 9 13971 13973
subst 13962 1661 11581 13963 13974
refl 10
law 13976
subst 13961 9 11581 13975 13977
subst 13947 13401 13944 13960 13978
subst 13946 10 13944 13979 13977
+ 292 8
spec 13403 0 13404
spec 13402 8 13982
= 13942 45
refl 13939
law 13985
subst 13984 196 292 2882 13986
subst 13943 13981 13944 13983 13987
subst 13943 13944 10 13980 13988
subst 13943 10 20 1646 13989
mp 13940 13941 13990
intro 13991
mp 483 13938 13992
mp 4174 13993 1646
mp 10798 13934 13994
* 9649 8
s 13270
= 13996 13997
imp 13998 92
all 13999
imp 14000 92
imp 14001 92
all 14002
imp 14003 92
* 8111 0
* 8110 8110
* 8110 14006
s 14007
= 14005 14008
imp 14009 92
all 14010
= 292 8110
imp 14012 92
all 14013
imp 14014 92
spec 407 440 1646
= 292 628
imp 14017 92
all 14018
imp 14019 92
imp 305 14020
imp 10953 14021
spec 312 171 1646
spec 14022 255 14023
mp 10949 14024 10984
mp 3354 14025 1646
mp 14015 14016 14026
* 623 750
s 14028
* 14029 8
s 13255
= 14030 14031
imp 14032 92
all 14033
imp 14034 92
imp 14035 92
all 14036
imp 14037 92
* 621 20
* 621 9648
* 14039 14040
+ 14041 8
* 9649 14042
= 14043 13997
imp 14044 92
all 14045
imp 14046 92
* 359 8110
* 4336 14048
+ 14049 0
spec 14036 14050 1646
* 8111 14050
* 8733 14049
s 14053
= 14052 14054
spec 14045 14049 1646
= 14043 0
* 8111 14049
+ 14058 14005
* 9649 14041
+ 14060 13996
= 14061 0
+ 14058 14008
* 9648 9648
* 9648 14064
s 14065
+ 14060 14066
= 14067 0
* 573 14049
s 14069
+ 14058 14070
* 8671 14041
s 14072
+ 14060 14073
= 14074 0
+ 8111 573
* 14076 14049
s 14077
+ 9649 8671
* 14079 14041
s 14080
* 0 14041
s 14082
= 14081 14083
= 0 8762
= 8762 0
+ 359 171
* 14087 572
s 14088
+ 621 359
* 14090 579
s 14091
= 14092 0
+ 8110 573
s 14094
= 0 14079
+ 9649 0
+ 9648 0
s 14098
= 14097 14099
spec 14 8110 1646
spec 14100 573 14101
refl 14076
law 14103
subst 14096 14076 14095 14102 14104
= 14092 196
* 14090 0
+ 631 364
= 14107 14108
+ 623 8
* 14110 0
+ 10237 62
= 14111 14112
all 14113
spec 83 359 1646
spec 14114 171 14115
spec 14109 572 14116
refl 14089
law 14118
subst 14106 14088 14094 14117 14119
subst 14093 14095 14076 14105 14120
s 2709
= 8762 14122
+ 359 20
s 14124
= 0 14090
addS 359 20
law 14127
refl 14087
law 14129
subst 14126 14087 14125 14128 14130
= 623 196
+ 621 115
= 0 14133
refl 14124
law 14135
subst 14134 14124 130 1646 14136
refl 621
law 14138
subst 14132 130 14124 14137 14139
subst 11592 14125 14087 14131 14140
refl 8733
law 14142
subst 14123 621 14087 14141 14143
subst 14086 14089 14076 14121 14144
subst 14085 8733 14076 14145 14143
refl 14078
law 14147
subst 14084 14076 8733 14146 14148
+ 14058 14069
s 14150
+ 14060 14072
s 14152
= 14153 196
= 0 14080
* 14079 0
* 9649 0
* 8671 0
+ 14157 14158
= 14156 14159
+ 14029 8
* 14161 0
* 14029 0
+ 14163 62
= 14162 14164
all 14165
spec 83 8111 1646
spec 14166 573 14167
spec 14160 14049 14168
refl 14077
law 14170
subst 14155 14077 14150 14169 14171
refl 14151
law 14173
subst 14154 14150 14077 14172 14174
addS 14058 14069
law 14176
subst 14075 14151 14078 14175 14177
subst 14075 14078 14054 14149 14178
+ 14060 196
= 14067 14180
= 0 14072
= 14072 0
* 171 4336
* 572 14048
* 14184 14185
* 579 14040
* 0 14187
= 14188 14065
* 359 14039
= 0 14190
= 14190 0
* 171 8
* 359 14193
* 359 20
* 621 14195
= 14196 631
refl 14194
law 14198
subst 14197 14193 572 1646 14199
+ 13728 1446
+ 12052 14201
+ 8 14202
= 0 14196
= 14196 0
+ 8 12052
* 2059 14206
* 6563 12035
= 14208 0
+ 14206 14201
+ 12035 0
+ 20 13420
= 14211 14212
spec 11332 12052 11333
spec 14213 14201 14214
* 54 14206
* 115 14206
+ 14216 14217
* 54 12035
* 130 12035
+ 14219 14220
= 14221 0
+ 14206 14217
+ 12035 14220
= 14224 14211
= 14220 0
+ 1446 13728
+ 0 7870
= 13388 14228
spec 18 1446 1646
spec 14229 13728 14230
* 115 12052
+ 151 14232
* 130 12030
+ 149 14234
= 14235 0
+ 1446 14232
+ 7870 14234
= 14238 13388
= 14234 0
* 8 409
* 20 6212
= 14242 73
refl 14241
law 14244
subst 14243 409 12030 12433 14245
* 1446 20
* 7870 0
* 20 5839
= 14248 14249
spec 13456 115 13457
spec 14250 20 14251
* 151 20
* 149 115
= 14254 1083
refl 14253
law 14256
subst 14255 151 1446 12761 14257
= 0 14254
* 149 0
* 130 73
= 14260 14261
spec 6468 8 6469
spec 14262 20 14263
subst 14259 14253 14232 14264 14257
subst 14240 14253 14247 14258 14265
subst 14240 14247 14241 14252 14266
subst 14240 14241 13728 14246 14267
refl 14237
law 14269
subst 14239 14232 13728 14268 14270
+ 0 14234
= 14235 14272
refl 14233
law 14274
subst 14273 151 1446 12761 14275
subst 14236 14237 14227 14271 14276
* 130 28
+ 149 5839
= 14278 14279
* 255 11
+ 6464 1584
= 14281 14282
all 14283
spec 77 115 1646
spec 14284 8 14285
spec 14280 12052 14286
subst 14226 14233 14227 14277 14287
subst 14226 14227 14201 14231 14288
refl 14223
law 14290
subst 14225 14217 14201 14289 14291
+ 0 14220
= 14221 14293
= 14219 0
* 54 12052
+ 221 14296
+ 1735 12807
= 14298 0
+ 8 14296
+ 20 12807
= 14301 28
spec 59 12052 1646
refl 14300
law 14304
subst 14302 14296 12052 14303 14305
+ 0 12807
= 14298 14307
refl 14297
law 14309
subst 14308 221 8 2177 14310
subst 14299 14300 14206 14306 14311
spec 12827 12052 12833
subst 14295 14297 14206 14312 14313
refl 14218
law 14315
subst 14294 14216 14206 14314 14316
subst 14222 14223 14210 14292 14317
spec 12927 14206 12928
subst 14209 14218 14210 14318 14319
subst 14209 14210 14203 14215 14320
* 2059 14193
* 6563 14195
= 14323 12925
= 14195 0
* 2100 8
* 2059 20
= 14327 0
+ 221 72
+ 1735 409
= 14330 0
+ 8 72
+ 20 409
= 14333 28
refl 14332
law 14335
subst 14334 72 12052 13629 14336
= 14330 13753
refl 14329
law 14339
subst 14338 221 8 2177 14340
subst 14331 14332 14206 14337 14341
= 12907 12910
spec 11585 20 11586
spec 14343 8 14344
subst 14328 14329 14206 14342 14345
= 14195 7701
refl 14193
law 14348
subst 14347 171 2100 6553 14349
subst 14325 14326 14206 14346 14350
refl 14322
law 14352
subst 14324 14193 14206 14351 14353
* 0 14195
= 14196 14355
subst 14356 359 2059 12407 14199
subst 14205 14322 14207 14354 14357
subst 14205 14207 14203 14321 14358
subst 14204 14194 14203 14359 14199
+ 8 1446
* 2100 14361
+ 20 7870
* 2059 14363
= 14364 0
+ 12052 13728
+ 14361 14366
+ 12030 13827
+ 14363 14368
= 14369 0
+ 1446 14366
+ 8 14371
+ 7870 14368
+ 20 14373
= 14374 28
= 14373 0
+ 12052 14227
+ 7870 13827
+ 12030 14378
= 14379 13420
refl 14377
law 14381
subst 14380 14227 14201 14231 14382
+ 7870 13420
+ 12030 13388
= 14384 14385
+ 857 11
+ 857 0
+ 8 14388
= 14387 14389
all 14390
spec 37 1446 1646
spec 14391 12052 14392
spec 14386 13728 14393
subst 14376 14377 14202 14383 14394
refl 14372
law 14396
subst 14375 14371 14202 14395 14397
+ 14363 0
+ 20 13388
= 14399 14400
spec 11332 1446 11333
spec 14401 14366 14402
subst 14370 14372 14203 14398 14403
* 54 14361
* 20 14361
+ 14405 14406
* 54 14363
* 115 14363
+ 14408 14409
= 14410 0
+ 14361 14406
+ 14363 14409
= 14413 14399
= 14409 0
+ 72 13863
* 115 7870
+ 409 14417
= 14418 0
+ 12052 13863
+ 12030 14417
= 14421 13420
= 14417 0
* 12052 115
spec 13494 115 13495
* 409 130
= 14426 5764
refl 13873
law 14428
subst 14427 72 12052 13629 14429
= 0 14426
spec 13771 115 13772
subst 14431 13873 13863 14432 14429
subst 14423 13873 14424 14430 14433
subst 14423 14424 13728 14425 14434
refl 14420
law 14436
subst 14422 13863 13728 14435 14437
+ 0 14417
= 14418 14439
refl 14416
law 14441
subst 14440 72 12052 13629 14442
subst 14419 14420 14366 14438 14443
* 115 28
+ 409 314
= 14445 14446
spec 12246 8 12247
spec 14447 1446 14448
subst 14415 14416 14366 14444 14449
refl 14412
law 14451
subst 14414 14406 14366 14450 14452
+ 0 14409
= 14410 14454
= 14408 0
+ 221 13531
* 54 7870
+ 1735 14458
= 14459 0
+ 8 13531
+ 20 14458
= 14462 28
spec 59 1446 1646
refl 14461
law 14465
subst 14463 13531 1446 14464 14466
+ 0 14458
= 14459 14468
refl 14457
law 14470
subst 14469 221 8 2177 14471
subst 14460 14461 14361 14467 14472
spec 12827 1446 12833
subst 14456 14457 14361 14473 14474
refl 14407
law 14476
subst 14455 14405 14361 14475 14477
subst 14411 14412 14367 14453 14478
spec 14343 14361 14344
subst 14365 14407 14367 14479 14480
subst 14365 14367 14203 14404 14481
* 2100 4336
* 2059 14039
= 14484 12907
= 14039 0
* 2059 8
* 6563 20
= 14488 0
+ 221 151
+ 1735 149
= 14491 0
+ 8 151
+ 20 149
= 14494 28
refl 14493
law 14496
subst 14495 151 1446 12761 14497
+ 0 149
= 14491 14499
refl 14490
law 14501
subst 14500 221 8 2177 14502
subst 14492 14493 14361 14498 14503
spec 12927 8 12928
subst 14489 14490 14361 14504 14505
= 14039 7701
refl 4336
law 14508
subst 14507 359 2059 12407 14509
subst 14486 14487 14361 14506 14510
refl 14483
law 14512
subst 14485 4336 14361 14511 14513
* 0 14039
= 14190 14515
refl 14184
law 14517
subst 14516 171 2100 6553 14518
subst 14192 14483 14362 14514 14519
subst 14192 14362 14203 14482 14520
subst 14192 14203 14194 14360 14521
subst 14192 14194 8110 14200 14522
subst 14191 14184 8110 14523 14518
* 9648 0
= 14525 14065
= 0 14187
= 14187 0
* 572 359
* 14529 8110
* 579 621
* 14531 9648
* 0 9648
= 14532 14533
spec 2710 359 2711
refl 14530
law 14536
subst 14534 14529 8110 14535 14537
= 0 14532
* 14531 0
* 579 631
= 14540 14541
* 750 8
* 14543 0
* 750 62
= 14544 14545
all 14546
spec 89 572 1646
spec 14547 359 14548
spec 14542 8110 14549
subst 14539 14530 14185 14550 14537
subst 14528 14530 14006 14538 14551
refl 14185
law 14553
subst 14527 14185 14006 14552 14554
refl 14007
law 14556
subst 14526 14006 14185 14555 14557
subst 14189 8110 14184 14524 14558
* 14039 0
* 8671 14560
* 14190 2708
= 14561 14562
* 8717 62
* 750 0
* 628 14565
= 14564 14566
all 14567
* 6985 62
* 1056 73
= 14569 14570
all 14571
all 14572
spec 415 171 1646
spec 14573 572 14574
spec 14568 4336 14575
spec 14563 14048 14576
subst 14183 14186 14007 14559 14577
refl 14069
law 14579
subst 14182 14069 14007 14578 14580
refl 14063
law 14582
subst 14181 14007 14069 14581 14583
subst 14068 14071 14054 14179 14584
+ 14060 0
= 14061 14586
refl 14059
law 14588
subst 14587 14005 14008 1646 14589
subst 14062 14063 14054 14585 14590
+ 14041 0
* 9649 14592
+ 14060 14157
= 14593 14594
* 14029 11
+ 14030 14163
= 14596 14597
all 14598
spec 77 8111 1646
spec 14599 14049 14600
spec 14595 0 14601
subst 14057 14059 14054 14591 14602
mp 14055 14056 14603
intro 14604
mp 14047 14051 14605
intro 14606
mp 14038 1646 14607
intro 14608
gen 14609
mp 14011 14027 14610
intro 14611
dne 14612
mp 14004 1646 14613
intro 14614
gen 14615
mp 13931 13995 14616
intro 14617
dne 14618
mp 13928 1646 14619
intro 14620
gen 14621
mp 438 1646 14622
intro 14623
dne 14624
intro 14625
intro 14626
intro 14627
intro 14628
gen 14629
gen 14630
gen 14631
gen 14632
mp 461 13918 14633
intro 14634
* 6212 72
= 14636 0
* 115 86
* 115 72
* 130 14639
= 14640 0
* 115 12345
* 149 151
= 0 14643
spec 14262 73 14263
refl 411
law 14646
subst 14644 411 14642 14645 14647
= 14640 5839
= 14639 0
* 20 151
= 0 14651
= 14651 0
= 14651 73
refl 12345
law 14655
subst 14654 73 7701 13480 14656
subst 14653 13861 13724 13882 14657
subst 14652 12345 13724 14658 14656
* 20 67
= 14232 0
* 0 72
= 14241 62
refl 14662
law 14664
subst 14663 72 12052 13629 14665
* 7701 8
spec 13472 8 13473
* 73 8
= 14253 7701
refl 14669
law 14671
subst 14670 73 7701 13480 14672
= 0 14253
spec 13455 8 13485
subst 14674 14669 14660 14675 14672
subst 14661 14669 14667 14673 14676
subst 14661 14667 14662 14668 14677
subst 14661 14662 13724 14666 14678
= 14639 314
refl 86
law 14681
subst 14680 62 67 13448 14682
subst 14650 14660 13724 14679 14683
subst 14650 13724 12345 14659 14684
refl 14638
law 14686
subst 14649 86 12345 14685 14687
subst 14641 14642 411 14648 14688
spec 12741 62 12742
subst 14637 14638 411 14689 14690
gen 14691
gen 14692
gen 14693
gen 14694
mp 416 14635 14695
intro 14696
spec 398 0 1646
mp 305 14698 1646
* 171 0
* 20 13354
s 14701
= 14700 14702
imp 14703 92
all 14704
imp 14705 92
s 62
* 9 14707
= 14708 402
spec 14704 14707 1646
s 67
* 196 14711
* 0 0
* 0 14713
s 14714
= 14712 14715
subst 4046 8 196 1646 4118
* 9 8
s 14718
* 8352 14719
= 14720 0
+ 14713 14714
+ 14713 14722
+ 14713 14723
+ 0 14724
+ 0 14725
+ 0 14726
+ 54 14727
+ 54 14728
* 196 196
* 196 14730
s 14731
* 9 9
* 9 14733
s 14734
= 0 14735
= 14735 0
+ 14728 54
+ 400 401
+ 400 14739
+ 400 14740
+ 8 14741
+ 8 14742
+ 8 14743
+ 54 14744
+ 14745 54
= 14746 0
+ 14727 54
+ 54 14748
+ 14744 54
+ 54 14750
= 14751 292
= 14750 0
+ 54 14726
+ 0 14754
spec 12863 14726 12865
+ 14726 54
+ 0 14757
+ 14743 54
+ 8 14759
= 14760 11
= 14759 0
+ 54 14725
+ 0 14763
spec 12863 14725 12865
+ 14725 54
+ 0 14766
+ 14742 54
+ 8 14768
= 14769 11
= 14768 0
+ 54 14724
+ 0 14772
spec 12863 14724 12865
+ 14724 54
+ 0 14775
+ 14741 54
+ 8 14777
= 14778 11
= 14777 0
+ 54 14723
+ 14713 14781
+ 400 292
+ 400 0
+ 54 14784
= 14783 14785
+ 13354 11
+ 13354 0
+ 8 14788
= 14787 14789
all 14790
spec 37 14713 1646
spec 14791 54 14792
spec 14786 14723 14793
+ 14723 54
+ 14713 14795
+ 14740 54
+ 400 14797
= 14798 14784
= 14797 0
+ 54 14722
+ 14713 14801
spec 14786 14722 14793
+ 14722 54
+ 14713 14804
+ 14739 54
+ 400 14806
= 14807 14784
= 14806 0
+ 54 14714
+ 14713 14810
spec 14786 14714 14793
+ 14714 54
+ 14713 14813
+ 401 54
+ 400 14815
= 14816 14784
+ 401 0
+ 0 401
= 14818 14819
spec 18 14714 1646
spec 14820 54 14821
refl 14814
law 14823
subst 14817 14813 14810 14822 14824
+ 14739 0
+ 400 14818
= 14826 14827
+ 13354 8
+ 14829 0
= 14830 14787
all 14831
spec 26 14713 1646
spec 14832 14714 14833
spec 14828 54 14834
subst 14809 14814 14811 14825 14835
subst 14809 14811 14801 14812 14836
refl 14805
law 14838
subst 14808 14804 14801 14837 14839
+ 14740 0
+ 400 14826
= 14841 14842
spec 14832 14722 14833
spec 14843 54 14844
subst 14800 14805 14802 14840 14845
subst 14800 14802 14781 14803 14846
refl 14796
law 14848
subst 14799 14795 14781 14847 14849
+ 14741 0
+ 400 14841
= 14851 14852
spec 14832 14723 14833
spec 14853 54 14854
subst 14780 14796 14782 14850 14855
subst 14780 14782 14772 14794 14856
refl 14776
law 14858
subst 14779 14775 14772 14857 14859
+ 14742 0
+ 8 14851
= 14861 14862
spec 25 14724 11368
spec 14863 54 14864
subst 14771 14776 14773 14860 14865
subst 14771 14773 14763 14774 14866
refl 14767
law 14868
subst 14770 14766 14763 14867 14869
+ 14743 0
+ 8 14861
= 14871 14872
spec 25 14725 11368
spec 14873 54 14874
subst 14762 14767 14764 14870 14875
subst 14762 14764 14754 14765 14876
refl 14758
law 14878
subst 14761 14757 14754 14877 14879
+ 14744 0
+ 8 14871
= 14881 14882
spec 25 14726 11368
spec 14883 54 14884
subst 14753 14758 14755 14880 14885
subst 14753 14755 14728 14756 14886
refl 14749
law 14888
subst 14752 14748 14728 14887 14889
+ 14745 0
+ 54 14881
= 14891 14892
spec 13403 14727 13404
spec 14893 54 14894
subst 14747 14749 14729 14890 14895
s 14728
= 0 14746
+ 14728 1
s 14899
+ 14745 1
s 14901
= 14902 196
add0 14728
law 14904
refl 14900
law 14906
subst 14903 14899 14728 14905 14907
addS 14728 1
law 14909
subst 14747 14900 14897 14908 14910
refl 14738
law 14912
subst 14898 14738 14897 14911 14913
= 14735 196
= 14734 0
+ 0 14713
+ 0 14917
+ 54 14918
* 292 14919
+ 8 400
+ 8 14921
+ 54 14922
* 11581 14923
= 14924 0
+ 0 14723
+ 14919 14926
+ 8 14740
+ 14923 14928
= 14929 0
+ 14918 14926
+ 54 14931
+ 14922 14928
+ 54 14933
= 14934 292
= 14933 0
+ 14917 14926
+ 0 14937
+ 14921 14928
+ 8 14939
= 14940 11
= 14939 0
+ 14713 14926
+ 0 14943
+ 400 14928
+ 8 14945
= 14946 11
+ 400 11
+ 8 14784
= 14948 14949
spec 14791 0 14792
spec 14950 14723 14951
refl 14944
law 14953
subst 14947 14943 14725 14952 14954
+ 14921 0
= 14956 14949
spec 25 14713 11368
spec 14957 14926 14958
subst 14942 14944 14726 14955 14959
refl 14938
law 14961
subst 14941 14937 14726 14960 14962
+ 14922 0
+ 8 14956
= 14964 14965
spec 25 14917 11368
spec 14966 14926 14967
subst 14936 14938 14727 14963 14968
refl 14932
law 14970
subst 14935 14931 14727 14969 14971
+ 14923 0
+ 54 14964
= 14973 14974
spec 13403 14918 13404
spec 14975 14926 14976
subst 14930 14932 14728 14972 14977
* 54 14919
* 0 14919
+ 14979 14980
* 54 14923
* 8 14923
+ 14982 14983
= 14984 0
+ 14919 14980
+ 14923 14983
= 14987 14973
= 14983 0
* 0 14918
+ 55 14990
* 8 14922
+ 11418 14992
= 14993 0
+ 0 14990
+ 8 14992
= 14996 11
= 14992 0
* 0 14917
+ 14713 14999
* 8 14921
+ 400 15001
= 15002 14784
* 8 11
+ 400 62
= 15004 15005
spec 76 0 11471
spec 15006 14713 15007
refl 15000
law 15009
subst 15003 14999 14722 15008 15010
spec 15006 14917 15007
subst 14998 15000 14723 15011 15012
refl 14995
law 15014
subst 14997 14990 14723 15013 15015
+ 0 14992
= 14993 15017
refl 14991
law 15019
subst 15018 55 0 11479 15020
subst 14994 14995 14926 15016 15021
spec 11486 14918 11487
subst 14989 14991 14926 15022 15023
refl 14986
law 15025
subst 14988 14980 14926 15024 15026
+ 0 14983
= 14984 15028
= 14982 0
* 54 14918
+ 13528 15031
* 54 14922
+ 13528 15033
= 15034 0
+ 54 15031
+ 54 15033
= 15037 292
= 15033 0
* 54 14917
+ 58 15040
* 54 14921
+ 221 15042
= 15043 0
+ 0 15040
+ 8 15042
= 15046 11
= 15042 0
* 54 14713
+ 58 15049
* 54 400
+ 221 15051
= 15052 0
+ 0 15049
+ 8 15051
= 15055 11
spec 59 14713 1646
refl 15054
law 15058
subst 15056 15049 14713 15057 15059
+ 0 15051
= 15052 15061
refl 15050
law 15063
subst 15062 58 0 11960 15064
subst 15053 15054 14917 15060 15065
spec 12831 0 12832
spec 12830 14713 15067
subst 15048 15050 14917 15066 15068
refl 15045
law 15070
subst 15047 15040 14917 15069 15071
+ 0 15042
= 15043 15073
refl 15041
law 15075
subst 15074 58 0 11960 15076
subst 15044 15045 14918 15072 15077
spec 12830 14917 15067
subst 15039 15041 14918 15078 15079
refl 15036
law 15081
subst 15038 15031 14918 15080 15082
+ 0 15033
= 15034 15084
refl 15032
law 15086
subst 15085 13528 54 13543 15087
subst 15035 15036 14919 15083 15088
spec 13550 14918 13551
subst 15030 15032 14919 15089 15090
refl 14981
law 15092
subst 15029 14979 14919 15091 15093
subst 14985 14986 14927 15027 15094
spec 11585 0 11586
spec 11584 14919 15096
subst 14925 14981 14927 15095 15097
subst 14925 14927 14728 14978 15098
* 292 14730
* 11581 14733
= 15101 11582
= 14733 0
* 292 292
* 11581 11581
= 15105 0
+ 292 14917
spec 13402 14917 13982
* 0 292
+ 13548 15109
* 54 11581
* 8 11581
+ 15111 15112
= 15113 0
+ 292 15109
+ 11581 15112
= 15116 13401
= 15112 0
+ 55 14713
+ 11418 400
+ 0 400
= 15120 15121
refl 15119
law 15123
subst 15122 55 0 11479 15124
spec 11486 0 11487
subst 15118 15119 14917 15125 15126
refl 15115
law 15128
subst 15117 15109 14917 15127 15129
+ 0 15112
= 15113 15131
= 15111 0
+ 13528 221
= 15134 0
+ 54 58
+ 54 221
= 15137 292
refl 15136
law 15139
subst 15138 58 0 11960 15140
+ 0 221
= 15134 15142
refl 13549
law 15144
subst 15143 13528 54 13543 15145
subst 15135 15136 292 15141 15146
spec 13550 0 13551
subst 15133 13549 292 15147 15148
refl 15110
law 15150
subst 15132 13548 292 15149 15151
subst 15114 15115 15107 15130 15152
spec 11584 292 15096
subst 15106 15110 15107 15153 15154
subst 15106 15107 14919 15108 15155
* 292 196
* 11581 9
= 15158 11582
refl 15157
law 15160
subst 15159 196 292 2882 15161
* 0 9
= 14733 15163
refl 14730
law 15165
subst 15164 196 292 2882 15166
subst 15103 15157 15104 15162 15167
subst 15103 15104 14919 15156 15168
refl 15100
law 15170
subst 15102 14730 14919 15169 15171
* 0 14733
= 14734 15173
refl 14731
law 15175
subst 15174 196 292 2882 15176
subst 14916 15100 14920 15172 15177
subst 14916 14920 14728 15099 15178
refl 14732
law 15180
subst 14915 14731 14728 15179 15181
subst 14737 14897 14738 14914 15182
subst 14737 14738 14729 14896 15183
subst 14736 14732 14729 15184 15181
+ 54 292
+ 54 14917
* 15186 15187
+ 54 11581
+ 54 14921
* 15189 15190
= 15191 0
+ 0 14926
+ 54 15193
+ 15187 15194
+ 8 14928
+ 54 15196
+ 15190 15197
= 15198 0
+ 14917 15194
+ 54 15200
+ 14921 15197
+ 54 15202
= 15203 292
= 15202 0
+ 14713 15194
+ 0 15206
+ 400 15197
+ 8 15208
= 15209 11
= 15208 0
+ 14713 15193
+ 54 15212
+ 400 15196
+ 54 15214
= 15215 292
= 15214 0
spec 14950 14926 14951
subst 15217 14944 14726 14955 15218
refl 15213
law 15220
subst 15216 15212 14726 15219 15221
spec 14786 15193 14793
subst 15211 15213 14754 15222 15223
refl 15207
law 15225
subst 15210 15206 14754 15224 15226
spec 14957 15194 14958
subst 15205 15207 14755 15227 15228
subst 15205 14755 14728 14756 15229
refl 15201
law 15231
subst 15204 15200 14728 15230 15232
+ 15190 0
+ 54 14956
= 15234 15235
spec 13403 14917 13404
spec 15236 15194 15237
subst 15199 15201 14729 15233 15238
* 54 15187
* 292 15187
+ 15240 15241
* 54 15190
* 11581 15190
+ 15243 15244
= 15245 0
+ 15187 15241
+ 15190 15244
= 15248 15234
= 15244 0
+ 0 14722
+ 15187 15251
+ 8 14739
+ 15190 15253
= 15254 0
+ 14917 15251
+ 54 15256
+ 14921 15253
+ 54 15258
= 15259 292
= 15258 0
+ 14713 15251
+ 0 15262
+ 400 15253
+ 8 15264
= 15265 11
spec 14950 14722 14951
refl 15263
law 15268
subst 15266 15262 14926 15267 15269
spec 14957 15251 14958
subst 15261 15263 15193 15270 15271
refl 15257
law 15273
subst 15260 15256 15193 15272 15274
spec 15236 15251 15237
subst 15255 15257 15194 15275 15276
* 0 15187
+ 15240 15278
* 8 15190
+ 15243 15280
= 15281 0
+ 15187 15278
+ 15190 15280
= 15284 15234
= 15280 0
+ 55 14999
+ 11418 15001
= 15288 0
+ 0 14999
+ 8 15001
= 15291 11
refl 15290
law 15293
subst 15292 14999 14722 15008 15294
+ 0 15001
= 15288 15296
refl 15287
law 15298
subst 15297 55 0 11479 15299
subst 15289 15290 15251 15295 15300
spec 11486 14917 11487
subst 15286 15287 15251 15301 15302
refl 15283
law 15304
subst 15285 15278 15251 15303 15305
+ 0 15280
= 15281 15307
= 15243 0
+ 13528 15040
+ 13528 15042
= 15311 0
+ 54 15040
+ 54 15042
= 15314 292
refl 15313
law 15316
subst 15315 15040 14917 15069 15317
= 15311 15073
refl 15310
law 15320
subst 15319 13528 54 13543 15321
subst 15312 15313 15187 15318 15322
spec 13550 14917 13551
subst 15309 15310 15187 15323 15324
refl 15279
law 15326
subst 15308 15240 15187 15325 15327
subst 15282 15283 15252 15306 15328
spec 11584 15187 15096
subst 15250 15279 15252 15329 15330
subst 15250 15252 15194 15277 15331
refl 15247
law 15333
subst 15249 15241 15194 15332 15334
+ 0 15244
= 15245 15336
refl 15242
law 15338
subst 15337 15240 15187 15325 15339
subst 15246 15247 15195 15335 15340
* 15189 0
+ 58 11582
= 15342 15343
spec 11585 292 11586
spec 15344 15187 15345
subst 15192 15242 15195 15341 15346
subst 15192 15195 14729 15239 15347
* 196 0
s 15349
* 15186 15350
* 15189 14719
= 15352 15342
= 14719 0
+ 14917 54
+ 14921 54
= 15356 0
+ 54 14713
+ 0 15358
spec 12863 14713 12865
+ 14713 54
+ 0 15361
+ 400 54
+ 8 15363
= 15364 11
= 14784 15121
spec 18 14713 1646
spec 15366 54 15367
refl 15362
law 15369
subst 15365 15361 15358 15368 15370
spec 14957 54 14958
subst 15357 15362 15359 15371 15372
subst 15357 15359 15187 15360 15373
s 14917
= 0 15356
+ 14917 1
s 15377
+ 14921 1
s 15379
= 15380 196
add0 14917
law 15382
refl 15378
law 15384
subst 15381 15377 14917 15383 15385
addS 14917 1
law 15387
subst 15357 15378 15375 15386 15388
refl 15355
law 15390
subst 15376 15355 15375 15389 15391
= 14719 196
= 14718 0
* 292 0
* 11581 8
= 15396 0
+ 58 14713
+ 221 400
= 15399 15121
refl 15398
law 15401
subst 15400 58 0 11960 15402
spec 11584 0 15096
subst 15397 15398 14917 15403 15404
= 14718 67
refl 15349
law 15407
subst 15406 196 292 2882 15408
subst 15394 15395 14917 15405 15409
refl 15350
law 15411
subst 15393 15349 14917 15410 15412
subst 15354 15375 15355 15392 15413
subst 15354 15355 15187 15374 15414
refl 15351
law 15416
subst 15353 15350 15187 15415 15417
* 0 14719
= 14720 15419
s 196
= 8352 0
+ 292 54
+ 11581 54
= 15424 0
+ 54 2863
= 2341 292
refl 15426
law 15428
subst 15427 2863 292 2865 15429
spec 13402 54 13982
subst 15425 15426 15186 15430 15431
s 292
= 0 15424
+ 292 1
s 15435
+ 11581 1
s 15437
= 15438 196
add0 292
law 15440
refl 15436
law 15442
subst 15439 15435 292 15441 15443
addS 292 1
law 15445
subst 15425 15436 15433 15444 15446
refl 15423
law 15448
subst 15434 15423 15433 15447 15449
= 8352 196
refl 15421
law 15452
subst 15451 196 292 2882 15453
subst 15422 15433 15423 15450 15454
subst 15422 15423 15186 15432 15455
* 15421 15350
refl 15457
law 15458
subst 15420 15421 15186 15456 15459
subst 14721 15351 15188 15418 15460
subst 14721 15188 14729 15348 15461
subst 14721 14729 14732 15185 15462
subst 14716 196 8 14717 15463
mp 14709 14710 15464
intro 15465
mp 14706 1646 15466
intro 15467
gen 15468
mp 199 14699 15469
intro 15470
dne 15471
intro 15472
gen 15473
mp 408 14697 15474
intro 15475
spec 201 0 1646
mp 305 5714 1646
mp 2318 15478 5721
intro 15479
mp 195 15477 15480
intro 15481
gen 15482
mp 399 15476 15483
intro 15484
imp 386 92
all 15486
= 10030 20
imp 15488 92
all 15489
imp 15490 92
imp 15491 92
imp 676 15492
imp 15493 92
imp 15494 92
all 15495
imp 15496 92
* 196 8
spec 376 15498 1646
spec 15497 20 15499
imp 684 92
all 15501
imp 15502 92
spec 15501 0 1646
imp 10037 684
* 441 0
+ 15506 8
= 15507 572
imp 15508 92
all 15509
imp 15510 92
imp 15511 92
imp 7835 15512
imp 15513 92
imp 15514 7844
all 15515
= 379 579
imp 15517 92
all 15518
imp 15519 92
imp 15520 92
imp 245 15521
imp 15522 92
= 579 247
imp 15524 92
all 15525
imp 15526 92
imp 15527 92
imp 245 15528
imp 15529 92
imp 15523 15530
all 15531
all 15532
spec 390 115 1646
spec 15533 20 15534
spec 15516 8 15535
spec 15505 0 15536
mp 386 15537 1646
mp 254 15504 15538
intro 15539
mp 15503 1646 15540
intro 15541
gen 15542
mp 15487 15500 15543
intro 15544
dne 15545
gen 15546
gen 15547
gen 15548
mp 397 15485 15549
intro 15550
mp 385 1646 10176
intro 15552
dne 15553
mp 245 1646 15554
mp 383 1646 1646
intro 15556
intro 15557
mp 385 1646 15558
intro 15559
dne 15560
spec 524 0 1646
= 255 0
= 0 10189
subst 15564 379 130 1646 10200
subst 15563 379 247 10201 15565
mp 248 15562 15566
intro 15567
mp 526 1646 15568
intro 15569
gen 15570
mp 382 15561 15571
intro 15572
dne 15573
mp 251 15555 15574
intro 15575
intro 15576
gen 15577
gen 15578
gen 15579
gen 15580
mp 391 15551 15581
intro 15582
= 365 171
imp 15584 92
all 15585
imp 15586 92
imp 15587 92
imp 363 15588
imp 15589 92
imp 15590 92
all 15591
imp 15592 92
imp 375 15593
all 15594
= 10 171
imp 15596 92
all 15597
imp 15598 92
+ 14700 8
= 15600 1
imp 15601 92
all 15602
imp 15603 92
imp 15604 92
imp 15599 15605
imp 15606 92
imp 15607 92
all 15608
imp 15609 92
ind 375
+ 61 1
= 15612 1
imp 15613 92
all 15614
imp 15615 92
imp 15616 92
imp 296 15617
imp 15618 92
spec 15608 1 1646
mp 296 1646 13933
* 196 1
+ 15622 1
= 15623 1
spec 15614 1 1646
* 9 1
+ 15626 1
= 15627 0
mul0 196
law 15629
add0 15622
law 15631
subst 15628 15622 1 15630 15632
mp 15624 15625 15633
intro 15634
mp 15616 15621 15635
intro 15636
mp 15619 15620 15637
intro 15638
mp 15610 15611 15639
+ 631 8
= 15641 359
imp 15642 92
all 15643
imp 15644 92
imp 15645 92
imp 13026 15646
imp 15647 92
imp 15648 92
all 15649
imp 15650 92
mp 369 1646 1646
intro 15652
intro 15653
mp 371 1646 15654
intro 15655
dne 15656
+ 10237 8
= 15658 621
imp 15659 92
all 15660
imp 15661 92
imp 15662 92
imp 13113 15663
imp 15664 92
imp 15665 92
all 15666
imp 15667 92
= 9 359
imp 15669 92
= 8049 621
imp 15671 92
all 15672
imp 15673 92
+ 631 171
= 15675 359
imp 15676 92
all 15677
imp 15678 92
imp 15679 92
imp 15674 15680
imp 15681 92
spec 15666 9 1646
imp 13962 92
= 8054 8
imp 15685 92
all 15686
imp 15687 92
imp 15684 15688
imp 7177 15689
spec 213 9 1646
spec 15690 359 15691
mp 9379 15692 1646
mp 15670 15693 1646
mp 15674 1646 15694
+ 364 9
= 15696 171
spec 15677 0 1646
+ 628 171
= 15699 0
s 365
s 10222
= 15702 196
refl 15701
law 15704
subst 15703 365 20 1646 15705
addS 364 8
law 15707
subst 15700 15701 171 15706 15708
mp 15697 15698 15709
intro 15710
mp 15679 15695 15711
intro 15712
mp 15682 15683 15713
intro 15714
mp 15668 1646 15715
intro 15716
+ 631 1
= 15718 359
imp 15719 92
all 15720
imp 15721 92
imp 15722 92
imp 10953 15723
imp 15724 92
spec 15666 1 1646
spec 296 115 1646
mp 10953 1646 15727
* 359 196
+ 15729 1
= 15730 171
spec 15720 196 1646
+ 10660 1
= 15733 0
+ 364 359
= 10505 0
+ 67 0
+ 67 171
= 15737 15738
= 0 621
= 0 171
refl 9
law 15742
subst 15741 9 359 1646 15743
refl 359
law 15745
subst 15740 359 9 15744 15746
+ 61 9
refl 15748
law 15749
subst 15739 9 359 15747 15750
subst 15736 15696 171 15709 15751
mulS 359 0
law 15753
add0 15729
law 15755
subst 15734 15729 15735 15754 15756
subst 15734 15735 171 15752 15757
mp 15731 15732 15758
intro 15759
mp 15722 15728 15760
intro 15761
mp 15725 15726 15762
intro 15763
mp 15668 1646 15764
intro 15765
mp 15670 15717 15766
intro 15767
dne 15768
mp 15668 1646 15769
intro 15770
gen 15771
mp 368 15657 15772
intro 15773
dne 15774
intro 15775
mp 371 1646 10395
intro 15777
dne 15778
mp 363 15776 15779
mp 15651 1646 15780
intro 15781
gen 15782
mp 374 1646 15783
intro 15784
dne 15785
intro 15786
gen 15787
mp 15595 15640 15788
gen 15789
mp 377 15583 15790
intro 15791
= 11 359
imp 15793 92
all 15794
imp 15795 92
imp 15796 344
imp 305 15797
all 15798
imp 15799 348
imp 15800 92
imp 15801 92
imp 305 15802
imp 15803 92
imp 15804 92
all 15805
imp 15806 92
imp 356 15807
all 15808
imp 1418 344
imp 305 15810
all 15811
imp 15812 203
imp 15813 92
imp 15814 92
imp 305 15815
imp 15816 92
imp 15817 92
all 15818
imp 15819 92
ind 356
= 62 171
imp 15822 92
all 15823
imp 15824 92
imp 1418 15825
imp 305 15826
all 15827
imp 105 92
imp 15828 15829
imp 15830 92
imp 15831 92
imp 296 15832
imp 15833 92
spec 15818 196 1646
spec 184 1 1646
spec 4588 1 5315
mp 305 15837 1646
mp 1418 15838 1646
mp 1445 15836 15839
intro 15840
dne 15841
intro 15842
intro 15843
gen 15844
mp 15828 1646 15845
mp 105 15846 10012
intro 15847
mp 15831 15621 15848
intro 15849
mp 15834 15835 15850
intro 15851
mp 15820 15821 15852
= 11 621
imp 15854 92
all 15855
imp 15856 92
imp 15857 344
imp 305 15858
all 15859
imp 695 92
imp 15860 15861
imp 15862 92
imp 15863 92
imp 305 15864
imp 15865 92
imp 15866 92
all 15867
imp 15868 92
* 8 171
= 292 15870
imp 15871 92
all 15872
imp 15873 92
* 20 359
= 62 15875
imp 15876 92
all 15877
imp 15878 92
imp 15796 15879
imp 305 15880
all 15881
= 116 15870
imp 15883 92
all 15884
imp 15885 92
imp 15886 92
imp 15882 15887
imp 15888 92
imp 15889 92
imp 15874 15890
imp 15891 92
spec 15867 15163 1646
= 292 171
imp 15894 92
all 15895
imp 15896 92
spec 311 9 5807
mp 305 15898 1646
spec 296 8 1646
mp 15897 15899 15900
mp 15874 1646 15901
imp 15741 92
= 73 115
imp 15904 92
all 15905
imp 15906 92
= 73 151
imp 15908 92
all 15909
imp 15910 92
imp 15907 15911
spec 325 0 1646
spec 324 8 15913
spec 15912 171 15914
imp 424 476
imp 305 15916
spec 15917 0 1646
mp 305 15918 1646
spec 327 20 13236
spec 212 171 10753
mp 15796 15921 1646
mp 15903 15922 1646
mp 363 15920 15923
mp 340 15919 15924
mp 344 15915 15925
mp 15879 1646 15926
intro 15927
= 67 15870
spec 15877 8 1646
= 7701 15875
subst 4301 0 171 1646 4404
* 0 359
= 364 15933
spec 69 171 1646
spec 15934 8 15935
subst 15931 171 0 15932 15936
mp 15929 15930 15937
intro 15938
mp 15879 1646 15939
intro 15940
mp 15903 15928 15941
intro 15942
dne 15943
intro 15944
intro 15945
gen 15946
mp 15882 1646 15947
= 11 15870
imp 15949 92
all 15950
imp 15951 92
spec 7598 0 7599
spec 3674 15163 15953
mp 124 15954 1646
spec 335 0 1646
spec 334 9 15956
mp 15897 15957 15900
mp 15952 15955 15958
mp 15886 15948 15959
intro 15960
mp 15889 15902 15961
intro 15962
mp 15892 15893 15963
intro 15964
intro 15965
mp 124 1646 1646
intro 15967
intro 15968
mp 349 1646 15969
intro 15970
dne 15971
mp 124 15966 15972
intro 15973
mp 347 1646 1646
intro 15975
intro 15976
mp 349 1646 15977
intro 15978
dne 15979
mp 347 15974 15980
intro 15981
mp 350 1646 1646
intro 15983
intro 15984
mp 352 1646 15985
intro 15986
dne 15987
mp 350 15982 15988
intro 15989
mp 352 1646 9336
intro 15991
dne 15992
mp 305 15990 15993
intro 15994
mp 353 15995 1646
mp 15869 1646 15996
intro 15997
gen 15998
mp 355 1646 15999
intro 16000
dne 16001
intro 16002
gen 16003
mp 15809 15853 16004
gen 16005
mp 358 15792 16006
intro 16007
+ 11421 0
= 16009 72
imp 16010 92
all 16011
imp 16012 92
= 28 11421
imp 16014 92
all 16015
imp 16016 92
= 116 12233
imp 16018 92
all 16019
imp 16020 92
+ 12233 0
= 16022 8
imp 16023 92
all 16024
imp 16025 92
imp 16026 124
imp 16021 16027
spec 3675 11418 3676
spec 16028 62 16029
= 8 11418
spec 4768 11418 4769
= 0 11421
refl 11418
law 16034
subst 16033 11418 8 6289 16035
mp 16031 16032 16036
mp 16017 16030 16037
= 16022 151
imp 16039 92
all 16040
imp 16041 92
imp 305 16042
imp 13048 16043
= 150 5902
imp 16045 92
all 16046
imp 16047 92
imp 111 16048
imp 3782 16049
all 16050
spec 5082 8 5083
spec 16051 54 16052
spec 16044 0 16053
mp 9371 16054 9373
mp 305 16055 1646
mp 16013 16038 16056
intro 16057
gen 16058
gen 16059
mp 336 16008 16060
intro 16061
+ 1654 0
= 16063 1661
imp 16064 92
all 16065
imp 16066 92
= 6586 21
imp 16068 92
all 16069
imp 16070 92
imp 16071 3672
all 16072
spec 169 8 1646
spec 16073 0 16074
spec 167 54 16075
= 172 1661
imp 16077 92
all 16078
imp 16079 92
= 16063 171
imp 16081 92
all 16082
imp 16083 92
+ 1673 0
= 16085 359
imp 16086 92
all 16087
imp 16088 92
= 16085 8
imp 16090 92
all 16091
imp 16092 92
imp 7177 16093
imp 16089 16094
+ 1692 0
= 16096 20
imp 16097 92
all 16098
imp 16099 92
= 16096 8
imp 16101 92
all 16102
imp 16103 92
imp 111 16104
imp 16100 16105
all 16106
spec 128 1661 1646
spec 16107 9 16108
spec 16095 2863 16109
= 1661 9
imp 2415 16093
spec 113 1661 1646
spec 16112 9 16113
subst 15741 9 11581 13975 15743
subst 2415 11581 9 16115 13963
mp 16111 16114 16116
mp 16084 16110 16117
= 10 1661
imp 16119 92
all 16120
imp 16121 92
= 725 171
imp 16123 92
all 16124
imp 16125 92
imp 189 7177
imp 16126 16127
spec 7186 196 7187
spec 16128 2863 16129
mp 176 16130 1646
= 196 2863
imp 2862 189
spec 113 196 1646
spec 16133 2863 16134
subst 2866 2863 292 2865 2880
subst 2862 292 2863 16136 2882
mp 16132 16135 16137
mp 16122 16131 16138
mp 16080 16118 16139
mp 16067 16076 16140
intro 16141
gen 16142
gen 16143
mp 329 16062 16144
intro 16145
= 5839 409
imp 16147 92
all 16148
imp 16149 92
* 115 67
= 16151 72
spec 16148 67 1646
* 130 12052
= 16154 0
* 314 8
* 5902 20
= 16157 7701
refl 16156
law 16159
subst 16158 314 20 1646 16160
= 0 16157
spec 6463 8 6470
subst 16162 16156 16151 16163 16160
subst 16155 16156 72 16161 16164
mp 16152 16153 16165
intro 16166
mp 16150 1646 16167
intro 16168
gen 16169
mp 317 1646 16170
intro 16171
dne 16172
intro 16173
gen 16174
gen 16175
gen 16176
mp 326 16146 16177
intro 16178
+ 13528 0
= 16180 72
imp 16181 92
all 16182
imp 16183 92
= 292 13528
imp 16185 92
all 16186
imp 16187 92
= 16180 8
imp 16189 92
all 16190
imp 16191 92
imp 16192 305
imp 16188 16193
spec 4589 13528 4590
spec 16194 62 16195
= 54 13528
imp 2090 305
spec 113 54 1646
spec 16198 13528 16199
= 0 13528
refl 13528
law 16202
subst 16201 13528 54 13543 16203
mp 16197 16200 16204
mp 16188 16196 16205
= 16180 151
imp 16207 92
all 16208
imp 16209 92
imp 305 16210
imp 553 16211
= 10964 5902
imp 16213 92
all 16214
imp 16215 92
imp 111 16216
imp 420 16217
all 16218
spec 10979 8 10980
spec 16219 54 16220
spec 16212 0 16221
mp 301 16222 1646
mp 305 16223 1646
mp 16184 16206 16224
intro 16225
intro 16226
gen 16227
gen 16228
mp 313 16179 16229
intro 16230
imp 100 296
spec 178 1 1646
spec 16232 0 16233
mp 100 16234 4120
gen 16235
mp 297 16231 16236
intro 16237
= 54 228
imp 16239 92
all 16240
imp 16241 92
imp 16242 92
imp 226 16243
imp 16244 92
= 54 247
imp 16246 92
all 16247
imp 16248 92
imp 16249 92
imp 245 16250
imp 16251 92
s 942
+ 16253 0
= 16254 261
imp 16255 92
all 16256
imp 16257 92
+ 266 942
= 54 16259
imp 16260 92
all 16261
imp 16262 92
imp 16263 92
imp 16258 16264
imp 16265 92
imp 16252 16266
imp 239 16267
all 16268
all 16269
imp 16245 92
imp 16270 16271
imp 16272 92
imp 16273 92
imp 16245 16274
imp 16275 92
imp 16276 92
all 16277
imp 16278 92
spec 288 54 1646
s 13528
= 220 16281
imp 16282 92
all 16283
imp 16284 92
* 0 16281
+ 16286 54
= 54 16287
imp 16288 92
all 16289
imp 16290 92
imp 16291 92
imp 16285 16292
imp 16293 92
* 171 54
s 16295
= 10 16296
imp 16297 92
all 16298
imp 16299 92
* 0 16296
+ 16301 8
= 54 16302
imp 16303 92
all 16304
imp 16305 92
imp 16306 92
imp 16300 16307
imp 16308 92
s 1446
+ 16310 0
* 259 54
s 16312
= 16311 16313
imp 16314 92
all 16315
imp 16316 92
* 0 16313
+ 16318 1446
= 54 16319
imp 16320 92
all 16321
imp 16322 92
imp 16323 92
imp 16317 16324
imp 16325 92
imp 16309 16326
imp 239 16327
all 16328
all 16329
imp 16294 92
imp 16330 16331
imp 16332 92
imp 16333 92
imp 16294 16334
imp 16335 92
spec 16277 54 1646
= 1885 16281
spec 16283 1 1646
= 1885 0
= 0 16281
= 16281 0
= 0 1945
add0 54
law 16344
subst 2076 2074 54 16345 2079
subst 1946 2075 219 16346 2082
refl 1945
law 16348
subst 16343 1945 219 16347 16349
= 16281 196
refl 16281
law 16352
subst 16351 13528 54 13543 16353
subst 16342 219 1945 16350 16354
subst 16341 16281 1945 16355 16353
+ 1945 1
add0 1945
law 16358
= 1885 2
refl 1885
law 16361
subst 16360 219 1945 16350 16362
subst 16340 16357 1945 16359 16363
subst 16340 1945 16281 16356 16364
mp 16338 16339 16365
intro 16366
mp 16285 1646 16367
* 1 16281
+ 16369 54
= 54 16370
spec 16289 1 1646
= 0 16370
= 16370 0
= 16370 2863
= 16369 0
* 1 1945
spec 52 1945 1646
= 16369 51
refl 16369
law 16380
subst 16379 16281 1945 16355 16381
subst 16376 16377 1 16378 16382
refl 16370
law 16384
subst 16375 16369 1 16383 16385
subst 16374 1826 54 1883 16386
subst 16373 16370 54 16387 16385
mp 16371 16372 16388
intro 16389
mp 16291 16368 16390
intro 16391
mp 16294 1646 16392
mp 16330 1646 9435
mp 16294 16394 16392
intro 16395
mp 16333 16393 16396
intro 16397
mp 16336 16337 16398
intro 16399
mp 16279 16280 16400
intro 16401
gen 16402
mp 291 16238 16403
intro 16404
spec 7186 0 7187
spec 13003 8 16406
spec 8333 0 8334
mp 111 16408 1646
mp 190 16409 1646
mp 189 16407 16410
mp 207 16411 1646
mp 9416 9417 16412
intro 16413
dne 16414
intro 16415
intro 16416
gen 16417
gen 16418
mp 218 16405 16419
intro 16420
mp 195 15477 1646
spec 5276 0 1646
+ 621 8
= 16424 0
= 0 136
refl 138
law 16427
subst 16426 138 20 1646 16428
subst 5180 20 138 16429 5182
= 16424 131
+ 54 2893
+ 115 196
+ 130 9
= 0 16434
= 16434 0
+ 130 11581
= 16437 0
+ 54 2600
= 16439 292
spec 11809 0 11810
refl 6566
law 16442
subst 16440 116 2893 16441 16443
+ 130 292
+ 54 131
= 16445 16446
spec 11821 54 11822
spec 16447 0 16448
subst 16438 6566 16432 16444 16449
= 16434 131
refl 16433
law 16452
subst 16451 196 292 2882 16453
subst 16436 6565 16432 16450 16454
subst 16435 16433 16432 16455 16453
+ 2059 0
+ 6563 8
= 16458 0
+ 6563 0
= 16460 16446
spec 13403 115 13404
spec 16461 0 16462
subst 16459 6566 16432 16444 16463
= 16424 16
refl 725
law 16466
subst 16465 359 2059 12407 16467
subst 16425 16457 16432 16464 16468
subst 16425 16432 16433 16456 16469
subst 16431 196 8 14717 16470
subst 16425 138 20 16430 16471
mp 1359 16423 16472
intro 16473
mp 5278 1646 16474
intro 16475
gen 16476
mp 199 16422 16477
intro 16478
dne 16479
mp 1362 1646 16480
intro 16481
= 115 116
subst 16483 1 0 5721 6328
subst 1930 28 8 1646 16484
mp 40 1646 16485
intro 16486
dne 16487
mp 1362 1646 16488
intro 16489
mp 195 16482 16490
intro 16491
dne 16492
mp 1362 1646 16493
intro 16494
gen 16495
mp 110 1646 16496
intro 16497
dne 16498
intro 16499
intro 16500
gen 16501
gen 16502
mp 214 16421 16503
intro 16504
= 11 171
imp 16506 92
all 16507
imp 16508 92
imp 897 16509
all 16510
imp 209 16511
all 16512
imp 100 92
imp 16514 1418
all 16515
ind 209
mp 100 1646 4120
intro 16518
dne 16519
intro 16520
gen 16521
mp 16516 16517 16522
= 28 359
imp 16524 92
all 16525
imp 16526 92
spec 178 0 1646
spec 177 20 16528
imp 15861 424
spec 16530 0 1646
= 622 9
imp 16532 92
all 16533
imp 16534 92
imp 695 16535
spec 178 20 1646
spec 16536 0 16537
mp 124 16538 1646
subst 1366 196 8 14717 16539
mp 1362 1646 16540
intro 16541
mp 348 16531 16542
mp 340 16529 16543
subst 15857 196 8 14717 16544
mp 16527 1646 16545
intro 16546
gen 16547
mp 199 16422 16548
intro 16549
dne 16550
mp 16509 1646 16551
intro 16552
spec 100 9 1646
subst 15796 1 0 5721 16554
mp 16509 1646 16555
intro 16556
mp 195 16553 16557
intro 16558
dne 16559
intro 16560
gen 16561
intro 16562
gen 16563
mp 16513 16523 16564
mp 210 16505 16565
intro 16566
= 196 1
imp 16568 92
= 9 196
imp 16570 92
all 16571
imp 16572 92
imp 16569 16573
imp 201 16574
all 16575
imp 1436 92
= 1 196
imp 16578 92
all 16579
imp 16580 92
imp 16577 16581
ind 201
mp 1436 1646 2584
intro 16584
dne 16585
intro 16586
mp 16582 16583 16587
= 196 196
spec 16571 0 1646
refl 196
law 16591
mp 16589 16590 16592
intro 16593
intro 16594
intro 16595
gen 16596
mp 16576 16588 16597
mp 202 16567 16598
intro 16599
mp 189 16407 1646
spec 113 0 1646
spec 112 8 16602
subst 4046 8 0 1646 4118
mp 4301 16603 16604
mp 207 16601 16605
mp 9416 9417 16606
intro 16607
intro 16608
gen 16609
gen 16610
mp 193 16600 16611
intro 16612
nz 0
law 16614
+ 8 196
= 16616 2157
+ 0 9
= 16618 2
= 9 1
imp 16619 16620
+ 0 171
= 16622 16
= 171 8
imp 16623 16624
all 16625
spec 49 196 1646
spec 16626 1 16627
spec 16621 8 16628
+ 20 9
= 16630 0
= 0 6321
refl 2157
law 16633
subst 16632 2157 8 2159 16634
subst 13947 8 2157 16635 1646
+ 20 11581
= 16637 0
+ 20 292
= 16639 13956
spec 11665 54 11666
spec 16640 0 16641
subst 16638 12862 13944 13954 16642
= 16630 28
refl 16616
law 16645
subst 16644 196 292 2882 16646
subst 16631 12861 13944 16643 16647
subst 16631 13944 10 13980 16648
subst 16631 10 2157 16636 16649
mp 16617 16629 16650
mp 16568 16615 16651
mp 92 1646 16652
intro 16653
gen 16654
mp 182 1646 16655
intro 16656
dne 16657
intro 16658
gen 16659
mp 185 16613 16660
intro 16661
spec 16124 0 1646
+ 359 8
= 16664 196
= 0 138
refl 28
law 16667
subst 16666 28 8 1646 16668
subst 4046 8 28 16669 4118
= 16664 0
+ 54 45
s 28
s 138
= 0 16674
= 16674 0
+ 45 54
+ 8 115
+ 16678 54
= 16679 0
+ 0 2100
spec 12863 20 12865
+ 0 1654
+ 8 1673
= 16684 11
refl 16683
law 16686
subst 16685 1654 2100 6539 16687
+ 16678 0
= 16689 11663
spec 25 20 11368
spec 16690 54 16691
subst 16680 16683 16681 16688 16692
subst 16680 16681 16672 16682 16693
s 45
= 0 16679
+ 45 1
s 16697
+ 16678 1
s 16699
= 16700 196
add0 45
law 16702
refl 16698
law 16704
subst 16701 16697 45 16703 16705
addS 45 1
law 16707
subst 16680 16698 16695 16706 16708
refl 16677
law 16710
subst 16696 16677 16695 16709 16711
= 16674 196
spec 6537 0 6538
refl 16673
law 16715
subst 16713 28 45 16714 16716
subst 16676 16695 16677 16712 16717
subst 16676 16677 16672 16694 16718
subst 16675 16673 16672 16719 16716
+ 2059 8
= 16721 0
+ 54 138
= 16723 292
refl 13956
law 16725
subst 16724 28 45 16714 16726
= 16457 6566
spec 13403 20 13404
spec 16728 0 16729
subst 16722 13956 16672 16727 16730
= 16664 16
refl 172
law 16733
subst 16732 171 2100 6553 16734
subst 16671 13955 16672 16731 16735
subst 16671 16672 16673 16720 16736
subst 16665 28 8 16670 16737
mp 173 16663 16738
intro 16739
mp 16126 1646 16740
intro 16741
gen 16742
mp 110 1646 16743
intro 16744
dne 16745
intro 16746
gen 16747
gen 16748
mp 179 16662 16749
intro 16750
spec 133 0 1646
+ 116 8
= 16753 21
= 6586 116
= 2600 115
imp 16755 16756
= 8887 11
= 8886 8
imp 16758 16759
all 16760
spec 43 116 1646
spec 16761 20 16762
spec 16757 8 16763
+ 2600 20
= 16765 0
+ 0 16678
+ 136 8
= 0 16768
= 16768 0
+ 6514 8
= 16771 0
+ 8 2893
spec 35 115 11681
+ 20 2600
= 16775 28
refl 11663
law 16777
subst 16776 116 2893 16441 16778
+ 6514 0
+ 20 131
= 16780 16781
spec 11332 115 11333
spec 16782 0 16783
subst 16772 11663 16773 16779 16784
subst 16772 16773 16767 16774 16785
= 16768 16
spec 11809 8 11810
refl 162
law 16789
subst 16787 138 16678 16788 16790
subst 16770 16689 16767 16786 16791
subst 16769 162 16767 16792 16790
+ 2893 8
+ 8 130
+ 16795 20
= 16796 0
+ 0 138
+ 8 136
= 16799 11
refl 16798
law 16801
subst 16800 138 16678 16788 16802
+ 16795 0
= 16804 6569
spec 25 115 11368
spec 16805 8 16806
subst 16797 16798 16767 16803 16807
= 16765 45
refl 16753
law 16810
subst 16809 116 2893 16441 16811
subst 16766 16794 16767 16808 16812
subst 16766 16767 162 16793 16813
subst 16766 162 21 1646 16814
mp 16754 16764 16815
mp 117 16752 16816
intro 16817
mp 135 1646 16818
intro 16819
gen 16820
mp 165 1646 16821
intro 16822
dne 16823
intro 16824
gen 16825
gen 16826
gen 16827
mp 170 16751 16828
intro 16829
+ 1163 0
= 16831 149
imp 16832 92
all 16833
imp 16834 92
+ 6365 0
= 16836 1163
imp 16837 92
all 16838
imp 16839 92
+ 1446 5839
+ 1163 16841
= 16842 149
spec 16838 16841 1646
+ 7870 67
+ 6365 16845
= 16846 1083
= 0 11220
refl 535
law 16849
subst 16848 535 130 1646 16850
subst 10191 130 535 16851 10193
* 11220 8
+ 7870 16853
+ 6365 16854
* 11220 0
= 16855 16856
= 0 2600
refl 116
law 16859
subst 16858 116 20 1646 16860
subst 5180 20 116 16861 5182
= 16855 0
+ 1446 857
+ 2661 16864
+ 67 16865
* 535 116
* 11220 2600
= 0 16868
= 16868 0
+ 8 255
* 16871 2893
+ 20 572
* 16873 16795
= 16874 0
+ 67 1446
+ 2661 857
+ 16876 16877
+ 12052 7870
+ 978 7778
+ 16879 16880
= 16881 0
+ 1446 16877
+ 67 16883
+ 7870 16880
+ 12052 16885
= 16886 12070
+ 7870 2706
+ 978 13388
= 16888 16889
spec 14391 2661 14392
spec 16890 857 16891
refl 16884
law 16893
subst 16887 16883 16865 16892 16894
+ 16879 0
+ 12052 13388
= 16896 16897
spec 12180 1446 12181
spec 16898 16877 16899
subst 16882 16884 16866 16895 16900
* 8 2893
* 255 2893
+ 16902 16903
* 20 16795
* 572 16795
+ 16905 16906
= 16907 0
+ 16876 16903
+ 16879 16906
= 16910 16896
= 16906 0
+ 1584 1163
+ 2637 6365
= 16914 0
+ 2661 1163
+ 978 6365
= 16917 2706
spec 2718 115 2719
refl 16916
law 16920
subst 16918 1163 857 16919 16921
+ 0 6365
= 16914 16923
refl 16913
law 16925
subst 16924 1584 2661 2720 16926
subst 16915 16916 16877 16922 16927
* 572 11
+ 2637 1582
= 16929 16930
* 579 11
+ 2635 2708
= 16932 16933
all 16934
spec 77 255 1646
spec 16935 0 16936
spec 16931 115 16937
subst 16912 16913 16877 16928 16938
refl 16909
law 16940
subst 16911 16903 16877 16939 16941
+ 0 16906
= 16907 16943
= 16905 0
+ 62 1446
+ 72 7870
= 16947 14228
refl 16946
law 16949
subst 16948 62 67 13448 16950
spec 11435 0 11436
spec 75 115 16952
subst 16945 16946 16876 16951 16953
refl 16904
law 16955
subst 16944 16902 16876 16954 16956
subst 16908 16909 16878 16942 16957
* 16873 0
+ 73 1582
= 16959 16960
* 138 0
+ 314 62
= 16962 16963
all 16964
spec 83 8 1646
spec 16965 255 16966
spec 16961 2893 16967
subst 16875 16904 16878 16958 16968
subst 16875 16878 16866 16901 16969
* 16871 116
* 16873 2600
= 16972 16959
refl 16971
law 16974
subst 16973 116 2893 16441 16975
* 0 2600
= 16868 16977
spec 11526 8 11527
refl 16867
law 16980
subst 16978 535 16871 16979 16981
subst 16870 16971 16872 16976 16982
subst 16870 16872 16866 16970 16983
subst 16869 16867 16866 16984 16981
+ 2661 1446
+ 67 16986
+ 857 16987
+ 978 7870
+ 12052 16989
+ 7778 16990
= 16991 0
+ 857 16986
+ 67 16993
+ 7778 16989
+ 12052 16995
= 16996 12070
= 16995 0
+ 857 1446
+ 2661 16999
+ 7778 7870
+ 978 17001
= 17002 2706
+ 7778 0
+ 0 7778
= 17004 17005
spec 18 857 1646
spec 17006 1446 17007
refl 17000
law 17009
subst 17003 16999 16864 17008 17010
+ 7778 2706
+ 978 17004
= 17012 17013
+ 7805 11
+ 7805 0
+ 8 17016
= 17015 17017
all 17018
spec 37 857 1646
spec 17019 2661 17020
spec 17014 1446 17021
subst 16998 17000 16865 17011 17022
refl 16994
law 17024
subst 16997 16993 16865 17023 17025
+ 7778 12070
+ 12052 17004
= 17027 17028
spec 17019 67 17020
spec 17029 16986 17030
subst 16992 16994 16866 17026 17031
* 535 0
+ 1446 17033
+ 857 17034
+ 7778 16854
= 17036 17004
= 16854 0
+ 67 2661
+ 1446 17039
+ 12052 978
+ 7870 17041
= 17042 0
+ 1446 2661
+ 67 17044
+ 7870 978
+ 12052 17046
= 17047 12070
spec 14229 2661 14230
refl 17045
law 17050
subst 17048 17044 16986 17049 17051
+ 7870 12070
= 17053 16897
spec 14391 67 14392
spec 17054 2661 17055
subst 17043 17045 16987 17052 17056
= 16854 13388
= 16853 0
* 16871 0
* 16873 8
= 17061 0
+ 62 1584
+ 72 2637
= 17064 0
+ 67 1584
+ 12052 2637
= 17067 12070
refl 17066
law 17069
subst 17068 1584 2661 2720 17070
= 17064 11894
refl 17063
law 17073
subst 17072 62 67 13448 17074
subst 17065 17066 17039 17071 17075
spec 16961 0 16967
subst 17062 17063 17039 17076 17077
= 16853 67
refl 17033
law 17080
subst 17079 535 16871 16979 17081
subst 17059 17060 17039 17078 17082
refl 17034
law 17084
subst 17058 17033 17039 17083 17085
subst 17038 17040 16987 17057 17086
refl 17035
law 17088
subst 17037 17034 16987 17087 17089
+ 0 16854
= 16855 17091
+ 1163 17034
refl 17093
law 17094
subst 17092 1163 857 16919 17095
subst 16863 17035 16988 17090 17096
subst 16863 16988 16866 17032 17097
subst 16863 16866 16867 16985 17098
subst 16857 116 20 16862 17099
subst 16847 535 130 16852 17100
mp 16843 16844 17101
intro 17102
mp 16840 1646 17103
intro 17104
gen 17105
mp 119 1646 17106
intro 17107
dne 17108
mp 16835 1646 17109
intro 17110
gen 17111
mp 134 1646 17112
intro 17113
dne 17114
intro 17115
intro 17116
gen 17117
gen 17118
gen 17119
gen 17120
mp 161 16830 17121
intro 17122
+ 6511 0
= 17124 136
imp 17125 92
all 17126
imp 17127 92
+ 1166 0
= 17129 6511
imp 17130 92
all 17131
imp 17132 92
+ 6511 11
= 17134 136
spec 17131 11 1646
+ 1166 21
= 17137 2893
+ 11220 0
= 17137 17139
= 17137 0
+ 8 6560
+ 0 17142
+ 535 116
+ 11220 2600
= 0 17145
= 17145 0
+ 16871 2893
+ 16873 16795
= 17149 0
+ 0 6560
+ 8 17151
spec 35 6560 11681
+ 255 2893
+ 8 17154
+ 572 16795
+ 20 17156
= 17157 28
= 17156 0
+ 0 6511
+ 8 1166
= 17161 11
spec 11526 115 11527
refl 17160
law 17164
subst 17162 6511 6560 17163 17165
+ 579 11
+ 8 2738
= 17167 17168
all 17169
spec 37 255 1646
spec 17170 0 17171
spec 2789 115 17172
subst 17159 17160 17151 17166 17173
refl 17155
law 17175
subst 17158 17154 17151 17174 17176
+ 16873 0
+ 20 2787
= 17178 17179
spec 11332 255 11333
spec 17180 2893 17181
subst 17150 17155 17152 17177 17182
subst 17150 17152 17143 17153 17183
+ 16871 116
+ 16873 2600
= 17186 17178
refl 17185
law 17188
subst 17187 116 2893 16441 17189
+ 0 2600
= 17145 17191
refl 17144
law 17193
subst 17192 535 16871 16979 17194
subst 17147 17185 17148 17190 17195
subst 17147 17148 17143 17184 17196
subst 17146 17144 17143 17197 17194
+ 6560 16
+ 130 572
+ 17200 2887
= 17201 0
+ 0 16871
+ 115 17203
+ 8 16873
+ 130 17205
= 17206 0
+ 115 16871
+ 0 17208
+ 130 16873
+ 8 17210
= 17211 11
+ 130 28
= 17213 16781
spec 11821 8 11822
spec 17214 255 17215
refl 17209
law 17217
subst 17212 17208 17142 17216 17218
spec 6570 16871 11829
subst 17207 17209 17143 17219 17220
+ 255 16
+ 115 17222
+ 572 2887
+ 130 17224
= 17225 131
= 17224 0
+ 0 535
+ 8 11220
= 17229 11
refl 17228
law 17231
subst 17230 535 16871 16979 17232
spec 2789 8 17172
subst 17227 17228 17203 17233 17234
refl 17223
law 17236
subst 17226 17222 17203 17235 17237
+ 17200 0
+ 130 2787
= 17239 17240
+ 535 0
= 17242 11818
all 17243
spec 26 115 1646
spec 17244 255 17245
spec 17241 16 17246
subst 17202 17223 17204 17238 17247
subst 17202 17204 17143 17221 17248
+ 6560 11
+ 17200 21
= 17251 17239
refl 17250
law 17253
subst 17252 11 16 11623 17254
+ 0 21
= 17137 17256
refl 17134
law 17258
subst 17257 6511 6560 17163 17259
subst 17141 17250 17199 17255 17260
subst 17141 17199 17143 17249 17261
subst 17141 17143 17144 17198 17262
subst 17140 116 20 16862 17263
subst 17138 535 130 16852 17264
mp 17135 17136 17265
intro 17266
mp 17133 1646 17267
intro 17268
gen 17269
mp 119 1646 17270
intro 17271
dne 17272
mp 17128 1646 17273
intro 17274
gen 17275
mp 134 1646 17276
intro 17277
dne 17278
intro 17279
intro 17280
gen 17281
gen 17282
gen 17283
gen 17284
mp 148 17123 17285
intro 17286
= 6568 20
spec 5070 11 1646
+ 255 21
= 17290 0
= 17290 16
= 0 8886
subst 17293 2600 115 1646 9008
refl 115
law 17295
subst 13191 115 2600 17294 17296
+ 0 16795
+ 8886 8
= 0 17299
= 17299 0
+ 9172 8
= 17302 0
+ 8 2813
spec 35 130 11681
+ 20 535
= 17306 28
spec 2687 0 2688
refl 6569
law 17309
subst 17307 131 2813 17308 17310
+ 9172 0
+ 20 1280
= 17312 17313
spec 11332 130 11333
spec 17314 0 17315
subst 17303 6569 17304 17311 17316
subst 17303 17304 17298 17305 17317
= 17299 16
spec 2687 8 2688
refl 6586
law 17321
subst 17319 2600 16795 17320 17322
subst 17301 16804 17298 17318 17323
subst 17300 6586 17298 17324 17322
+ 130 16
+ 255 2887
= 17327 0
+ 8 8886
= 17329 11
refl 17191
law 17331
subst 17330 2600 16795 17320 17332
spec 2790 0 2791
spec 11820 8 17334
subst 17328 17191 17298 17333 17335
= 17290 1280
refl 6568
law 17338
subst 17337 11 16 11623 17339
subst 17291 17326 17298 17336 17340
subst 17291 17298 6586 17325 17341
subst 17292 2600 115 17297 17342
subst 17291 116 20 16862 17343
mp 17288 17289 17344
intro 17345
mp 5072 1646 17346
intro 17347
gen 17348
mp 119 1646 17349
intro 17350
dne 17351
mp 3672 1646 17352
intro 17353
gen 17354
mp 119 1646 17355
intro 17356
dne 17357
intro 17358
intro 17359
gen 17360
gen 17361
gen 17362
mp 129 17287 17363
intro 17364
= 2157 0
spec 109 1 1646
= 6321 0
subst 17368 8 0 1646 2159
mp 17366 17367 17369
intro 17370
intro 17371
gen 17372
gen 17373
mp 114 17365 17374
intro 17375
= 2863 196
spec 103 54 1646
= 0 9
subst 17379 196 292 2882 16592
subst 2867 292 196 17380 2865
mp 17377 17378 17381
intro 17382
gen 17383
mp 106 17376 17384
intro 17385
spec 98 0 1646
mp 6 17387 2848
intro 17388
gen 17389
mp 101 17386 17390
intro 17391
spec 93 1 1646
mp 3 17393 2872
intro 17394
gen 17395
mp 96 17392 17396
intro 17397
* 72 196
* 8 196
* 20 17400
= 17399 17401
imp 87 17402
all 17403
* 62 1
* 0 1
* 8 17406
= 17405 17407
ind 87
* 72 1
= 17410 0
* 8 1
= 7624 73
= 0 17412
mul0 0
law 17415
refl 17406
law 17417
subst 17414 17406 1 17416 17418
refl 17412
law 17420
subst 17413 1 17406 17419 17421
= 0 7624
mul0 8
law 17424
subst 17423 17412 1 17425 17421
subst 2318 17412 17407 17422 17426
mul0 62
law 17428
subst 17411 1 17407 17427 17429
mp 17408 17409 17430
* 409 9
= 17432 0
+ 85 72
* 409 8
+ 17435 409
= 17436 0
+ 86 72
+ 14639 409
= 17439 0
+ 62 8
* 20 17441
+ 72 20
* 115 17443
= 17444 314
* 20 9
= 0 17446
mulS 8 0
law 17448
refl 17400
law 17450
subst 17447 17400 17441 17449 17451
refl 17442
law 17453
subst 17445 17441 17400 17452 17454
= 0 17444
+ 72 0
* 115 17457
+ 14639 314
= 17458 17459
spec 12246 62 12247
spec 17460 8 17461
subst 17456 17442 17438 17462 17454
subst 17440 17442 17401 17455 17463
= 17436 13753
refl 17434
law 17466
subst 17465 85 86 1646 17467
subst 17437 17438 17401 17464 17468
mulS 72 0
law 17470
subst 17433 17434 17401 17469 17471
intro 17472
gen 17473
mp 17404 17431 17474
gen 17475
gen 17476
mp 90 17398 17477
intro 17478
* 1561 8
= 17480 0
* 0 21
* 8 1561
= 17483 0
+ 7701 67
+ 1446 12052
= 17486 0
+ 73 67
+ 151 12052
= 17489 2650
spec 69 0 1646
spec 68 8 17491
refl 17488
law 17493
subst 17490 67 62 17492 17494
+ 0 12052
= 17486 17496
spec 68 20 17491
refl 17485
law 17499
subst 17497 7701 73 17498 17500
subst 17487 17488 80 17495 17501
* 8 116
+ 1446 62
= 17503 17504
spec 76 20 11471
spec 17505 8 17506
subst 17484 17485 80 17502 17507
* 1561 0
* 0 1561
= 17509 17510
spec 69 21 1646
spec 17511 0 17512
subst 17481 17482 80 17508 17513
gen 17514
gen 17515
gen 17516
mp 84 17479 17517
intro 17518
* 20 16616
* 20 196
+ 72 17521
= 17520 17522
imp 75 17523
all 17524
* 8 2
+ 62 17412
= 17526 17527
ind 75
* 20 2157
= 17530 0
= 72 0
+ 62 1
+ 72 1
= 17534 17457
refl 17533
law 17536
subst 17535 1 17412 17426 17537
= 0 17534
add0 62
law 17540
subst 17539 17533 62 17541 17537
subst 17532 17533 17527 17538 17542
= 17530 73
refl 17526
law 17545
subst 17544 2 0 2872 17546
subst 17531 62 17527 17543 17547
mp 17528 17529 17548
* 115 16630
= 17550 0
* 20 12
s 21
* 115 17553
= 17554 0
+ 71 20
* 115 21
+ 17557 115
= 17558 0
+ 74 20
+ 409 151
+ 17561 115
= 17562 0
+ 73 20
+ 72 17564
+ 151 115
+ 409 17566
+ 409 0
= 17567 17568
* 115 9
= 0 17570
mulS 20 0
law 17572
refl 17521
law 17574
subst 17571 17521 17564 17573 17575
refl 17565
law 17577
subst 17569 17564 17521 17576 17578
+ 17561 0
+ 409 2650
= 17580 17581
+ 6212 8
+ 17583 0
+ 6212 11
= 17584 17585
all 17586
spec 26 72 1646
spec 17587 73 17588
spec 17582 20 17589
subst 17563 17565 17522 17579 17590
= 17558 2893
refl 17556
law 17593
subst 17592 71 74 1646 17594
subst 17559 17560 17522 17591 17595
mulS 20 11
law 17597
subst 17555 17556 17522 17596 17598
= 17550 314
addS 8 0
law 17601
refl 17520
law 17603
subst 17600 16616 12 17602 17604
subst 17551 17552 17522 17599 17605
intro 17606
gen 17607
mp 17525 17549 17608
gen 17609
gen 17610
mp 78 17519 17611
intro 17612
= 17400 15498
imp 68 17614
all 17615
= 17406 51
ind 68
= 17412 0
= 0 1721
refl 51
law 17621
subst 17620 51 1 2188 17622
subst 17619 1 51 17623 17416
mp 17617 17618 17624
= 17446 0
= 17443 0
+ 67 8
* 9 20
= 0 17629
spec 65 0 1646
spec 64 8 17631
refl 15498
law 17633
subst 17630 15498 17628 17632 17634
= 17443 45
refl 17441
law 17637
subst 17636 62 67 1646 17638
subst 17627 17628 15498 17635 17639
subst 17626 17441 15498 17640 17449
intro 17641
gen 17642
mp 17616 17625 17643
gen 17644
mp 70 17613 17645
intro 17646
* 9 196
+ 17400 196
= 17648 17649
imp 64 17650
all 17651
+ 17406 1
= 15622 17653
ind 64
= 15626 0
+ 17412 1
= 0 17657
add0 17406
law 17659
refl 17653
law 17661
subst 17658 17653 17406 17660 17662
subst 2318 17406 17653 17663 17419
subst 17656 1 17653 17664 15630
mp 17654 17655 17665
* 171 9
= 17667 0
+ 14193 171
= 17669 0
+ 63 9
+ 72 8
+ 17672 171
= 17673 0
+ 63 8
s 17675
+ 17672 20
s 17677
= 17678 0
+ 17441 0
s 17680
+ 17443 8
s 17682
= 17683 0
+ 17441 196
+ 17443 9
= 17686 16618
refl 17685
law 17688
subst 17687 17441 17400 17452 17689
= 0 17686
addS 17441 0
law 17692
subst 17691 17685 17681 17693 17689
subst 17684 17685 17649 17690 17694
= 17678 196
+ 17672 0
+ 17457 8
= 17697 17698
+ 505 0
+ 17568 8
= 17700 17701
all 17702
spec 32 62 1646
spec 17703 0 17704
spec 17699 8 17705
refl 17676
law 17707
subst 17696 17675 17680 17706 17708
subst 17679 17681 17649 17695 17709
addS 63 8
law 17711
subst 17674 17676 17649 17710 17712
= 17669 16622
subst 17714 61 63 1646 15750
subst 17670 17671 17649 17713 17715
mulS 9 0
law 17717
subst 17668 15748 17649 17716 17718
intro 17719
gen 17720
mp 17652 17666 17721
gen 17722
mp 66 17647 17723
intro 17724
* 54 196
= 17726 196
imp 59 17727
all 17728
* 54 1
= 17730 1
ind 59
mul0 54
law 17733
mp 17731 17732 17734
* 54 9
= 17736 0
+ 58 54
+ 221 54
= 17739 0
+ 58 1
s 17741
+ 221 1
s 17743
= 17744 0
s 58
= 222 196
refl 17746
law 17748
subst 17747 58 0 1646 17749
= 17744 196
add0 58
law 17752
refl 17742
law 17754
subst 17751 17741 58 17753 17755
subst 17745 17746 196 17750 17756
addS 58 1
law 17758
subst 17740 17742 196 17757 17759
mulS 54 0
law 17761
subst 17737 17738 196 17760 17762
intro 17763
gen 17764
mp 17729 17735 17765
mp 60 17725 17766
intro 17767
= 11418 0
+ 17406 0
+ 17412 8
= 17771 0
= 17771 16
refl 17770
law 17774
subst 17773 17406 1 17416 17775
subst 17772 5 0 2848 17776
mulS 0 1
law 17778
subst 17769 17770 0 17777 17779
gen 17780
mp 57 17768 17781
intro 17782
* 1 196
= 17784 1
imp 52 17785
all 17786
* 1 1
= 17788 1
ind 52
mul0 1
law 17791
mp 17789 17790 17792
* 1 9
= 17794 0
+ 1721 1
= 17796 0
add0 51
law 17798
subst 17797 51 1 1646 17799
mulS 1 0
law 17801
subst 17795 1888 1 17800 17802
intro 17803
gen 17804
mp 17787 17793 17805
mp 53 17783 17806
intro 17807
= 116 28
imp 17809 6899
= 131 11
imp 17811 2551
all 17812
spec 43 20 1646
spec 17813 8 17814
spec 17810 0 17815
= 138 0
= 16678 0
spec 17 8 2864
subst 17818 16 11 17819 1646
subst 17817 45 11 17820 16714
mp 39 17816 17821
intro 17822
gen 17823
gen 17824
gen 17825
mp 50 17808 17826
intro 17827
+ 20 196
= 17829 16616
imp 17830 40
imp 41 17831
all 17832
= 2157 2
imp 17834 107
ind 41
subst 17368 2 0 2872 1646
subst 1560 2157 0 17837 16635
intro 17838
mp 17835 17836 17839
= 16673 12
inj 28 11
law 17842
+ 115 9
= 17844 0
subst 17845 16616 12 17602 1646
= 0 17844
addS 20 0
law 17848
refl 17829
law 17850
subst 17847 17829 16673 17849 17851
subst 16676 17829 12 17846 17852
mp 17841 17843 17853
mp 39 1646 17854
intro 17855
intro 17856
gen 17857
mp 17833 17840 17858
gen 17859
gen 17860
mp 44 17828 17861
intro 17862
+ 115 21
= 17864 0
+ 1561 8
= 17866 0
+ 2887 0
+ 2888 0
= 17869 12097
spec 11332 20 11333
spec 17870 0 17871
= 17866 16
spec 6537 8 6538
refl 22
law 17875
subst 17873 21 2887 17874 17876
subst 17867 17868 34 17872 17877
= 0 17866
+ 1561 0
= 17880 12096
spec 6588 8 6589
spec 17881 0 17882
subst 17879 22 23 17883 17876
subst 17865 22 34 17878 17884
gen 17885
gen 17886
gen 17887
mp 38 17863 17888
intro 17889
+ 20 16
+ 138 20
= 0 17892
spec 6588 0 6589
spec 11331 8 17894
refl 29
law 17896
subst 17893 29 17891 17895 17897
= 17864 116
refl 23
law 17900
subst 17899 11 16 11623 17901
subst 17865 17891 29 17898 17902
subst 17867 23 29 17903 17883
gen 17904
gen 17905
gen 17906
mp 33 17890 17907
intro 17908
+ 21 196
+ 20 16616
= 17910 17911
imp 24 17912
all 17913
+ 11 1
+ 8 2
= 17915 17916
ind 24
+ 21 1
= 17919 0
= 21 28
= 0 2157
refl 2
law 17923
subst 17922 2 0 2872 17924
refl 11
law 17926
subst 17921 0 2 17925 17927
add0 11
law 17929
subst 17920 11 17916 17928 17930
mp 17917 17918 17931
+ 1561 9
= 17933 0
s 22
s 17866
= 17936 0
s 23
s 17864
= 17939 0
+ 20 12
+ 115 17553
= 17942 116
= 0 16630
subst 17944 16616 12 17602 16646
refl 17941
law 17946
subst 17943 12 16616 17945 17947
= 0 17942
addS 20 11
law 17950
subst 17949 17941 17938 17951 17947
subst 17940 17941 17911 17948 17952
= 17936 196
refl 17935
law 17955
subst 17954 22 23 1646 17956
subst 17937 17938 17911 17953 17957
addS 21 0
law 17959
subst 17934 17935 17911 17958 17960
intro 17961
gen 17962
mp 17914 17932 17963
gen 17964
gen 17965
mp 27 17909 17966
intro 17967
= 16616 13939
imp 17 17969
all 17970
= 2 5
ind 17
= 0 2151
refl 5
law 17975
subst 17974 5 0 2848 17976
subst 17366 0 5 17977 2872
mp 17972 17973 17978
= 17553 0
s 16
= 0 13942
spec 14 0 1646
spec 13 8 17983
subst 17982 13939 17981 17984 13986
= 17553 196
refl 12
law 17987
subst 17986 11 16 1646 17988
subst 17980 17981 13939 17985 17989
subst 16631 12 13939 17990 17602
intro 17991
gen 17992
mp 17971 17979 17993
gen 17994
mp 19 17968 17995
intro 17996
+ 9 196
s 16616
= 17998 17999
imp 13 18000
all 18001
+ 196 1
= 18003 2868
ind 13
+ 9 1
= 18006 0
subst 16570 0 2 17925 16592
add0 196
law 18009
subst 18007 196 2868 18008 18010
mp 18004 18005 18011
+ 171 9
= 18013 0
s 10
s 13945
= 18016 0
s 12
s 17553
= 18019 196
refl 18018
law 18021
subst 18020 12 16616 17945 18022
= 18016 196
refl 18015
law 18025
subst 18024 10 12 1646 18026
subst 18017 18018 17999 18023 18027
addS 9 0
law 18029
subst 18014 18015 17999 18028 18030
intro 18031
gen 18032
mp 18002 18012 18033
gen 18034
mp 15 17997 18035
intro 18036
+ 1 196
= 18038 196
imp 6 18039
all 18040
ind 6
mp 1731 18042 2165
+ 1 9
= 18044 0
s 5
s 2151
= 18047 196
refl 18046
law 18049
subst 18048 5 0 1646 18050
addS 1 0
law 18052
subst 18045 18046 196 18051 18053
intro 18054
gen 18055
mp 18041 18043 18056
mp 7 18037 18057
intro 18058
gen 2872
mp 4 18059 18060"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 8 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n2 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n0) + n6) = (n5 * n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n0 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n0) + n6) = (n5 * n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n2 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n0)) ∧ (∃ n6 : Nat, (((Nat.succ n0) + n6) = (n5 * n2)))))))))) → ((((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n0 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n0)) ∧ (∃ n6 : Nat, (((Nat.succ n0) + n6) = (n5 * n1)))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))))) :=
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
