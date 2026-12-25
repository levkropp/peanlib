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
v n3
* 2 3
+ 4 1
s 5
v n0
+ 6 7
= 8 3
bot
imp 9 10
all 11
imp 12 10
v n1
= 14 0
imp 13 15
+ 3 7
= 17 5
imp 18 10
all 19
imp 20 10
v n6
+ 22 3
* 2 22
+ 24 1
= 23 25
+ 2 7
* 1 14
s 28
= 27 29
imp 30 10
all 31
imp 32 10
v n2
* 7 29
+ 35 1
= 34 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 33 41
imp 42 10
s 34
+ 44 7
v n11
* 2 46
+ 47 1
= 45 48
imp 49 10
all 50
imp 51 10
s 14
+ 53 7
* 44 3
s 55
= 54 56
imp 57 10
all 58
imp 59 10
v n4
* 7 56
+ 62 14
= 61 63
imp 64 10
all 65
imp 66 10
imp 67 10
imp 60 68
imp 69 10
* 44 14
s 71
+ 72 7
s 44
* 74 3
s 75
= 73 76
imp 77 10
all 78
imp 79 10
* 7 76
+ 81 71
= 61 82
imp 83 10
all 84
imp 85 10
imp 86 10
imp 80 87
imp 88 10
imp 70 89
imp 52 90
all 91
all 92
v n5
s 94
+ 95 7
v n9
* 2 97
+ 98 1
s 99
* 100 14
s 101
= 96 102
imp 103 10
all 104
imp 105 10
* 7 102
+ 107 94
= 34 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
imp 115 10
imp 93 116
imp 117 10
imp 118 10
imp 43 119
imp 120 10
imp 121 10
all 122
imp 123 10
imp 124 10
all 125
imp 126 10
= 45 46
imp 128 10
all 129
imp 130 10
imp 131 90
all 132
all 133
s 61
+ 135 7
s 97
* 137 14
s 138
= 136 139
imp 140 10
all 141
imp 142 10
* 7 139
+ 144 61
= 34 145
imp 146 10
all 147
imp 148 10
imp 149 10
imp 143 150
imp 151 10
imp 152 10
imp 134 153
imp 154 10
imp 155 10
imp 43 156
imp 157 10
imp 158 10
all 159
imp 160 10
imp 161 10
all 162
imp 163 10
v n8
= 45 165
imp 166 10
all 167
imp 168 10
imp 169 90
all 170
all 171
s 3
+ 173 7
s 22
* 175 14
s 176
= 174 177
imp 178 10
all 179
imp 180 10
* 7 177
+ 182 3
= 34 183
imp 184 10
all 185
imp 186 10
imp 187 10
imp 181 188
imp 189 10
imp 190 10
imp 172 191
imp 192 10
imp 193 10
imp 43 194
imp 195 10
imp 196 10
all 197
imp 198 10
imp 199 10
all 200
imp 201 10
* 14 7
* 203 94
= 204 34
imp 205 10
imp 202 206
imp 207 10
imp 208 10
imp 164 209
imp 210 10
imp 211 10
imp 127 212
imp 213 10
imp 214 10
imp 26 215
imp 216 10
imp 217 10
all 218
imp 219 10
imp 220 10
all 221
imp 222 10
imp 223 10
all 224
imp 225 10
imp 226 10
all 227
imp 228 10
imp 21 229
imp 230 10
imp 16 231
imp 232 10
v n7
= 45 234
imp 235 10
all 236
imp 237 10
s 2
s 239
* 14 240
s 241
+ 242 7
= 243 76
imp 244 10
all 245
imp 246 10
+ 81 241
= 61 248
imp 249 10
all 250
imp 251 10
imp 252 10
imp 247 253
imp 254 10
imp 70 255
imp 238 256
all 257
all 258
* 95 14
s 260
= 174 261
imp 262 10
all 263
imp 264 10
* 7 261
+ 266 3
= 34 267
imp 268 10
all 269
imp 270 10
imp 271 10
imp 265 272
imp 273 10
imp 274 10
imp 259 275
imp 276 10
imp 277 10
imp 43 278
imp 279 10
imp 280 10
all 281
imp 282 10
imp 283 10
all 284
imp 285 10
+ 34 7
= 287 14
imp 288 10
all 289
imp 290 10
imp 286 291
imp 233 292
all 293
all 294
all 295"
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
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 0 0
imp 186 890
+ 127 112
= 892 435
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 286
all 899
all 900
+ 634 1
s 761
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 435
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 247 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 286
all 935
all 936
s 590
* 938 5
s 939
= 633 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 247 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 761
imp 966 89
all 967
imp 968 89
imp 969 286
all 970
all 971
* 844 5
s 973
= 736 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 247 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 435 112
= 1033 583
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 286
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 435
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 247 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 633 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 247 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 583
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 583 1
= 1104 590
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 286
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 435
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 247 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 286
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 633 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 247 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 761
= 1185 17
imp 1186 89
imp 999 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 999 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 435
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 234
imp 1259 89
all 1260
imp 1261 89
+ 239 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 289 1271
imp 1272 89
imp 1273 89
imp 247 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 999 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
all 1373
all 1374
* 634 5
s 1376
= 736 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 247 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 633 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 247 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 999 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 369 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 435
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 247 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 286
all 1508
all 1509
s 894
* 1511 5
s 1512
= 633 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
= 1539 17
imp 1540 89
imp 999 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 902 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 247 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 286
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 435
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 638 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 315
all 1725
all 1726
= 736 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 446 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 583 112
= 1771 590
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 247 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 247 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 892 127
imp 965 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 633 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 247 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 369
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 435
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
= 633 974
imp 2043 89
all 2044
imp 2045 89
+ 979 127
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
imp 2054 89
imp 972 2055
imp 2056 89
imp 2057 89
imp 247 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 1460 191
imp 1538 1618
imp 2068 89
imp 2069 89
imp 1503 2070
imp 2071 89
imp 2072 89
imp 1468 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 1466 2087
imp 2088 89
imp 2067 2089
imp 2090 89
= 17 59
imp 2092 89
imp 2091 2093
imp 2094 89
imp 2095 89
imp 2066 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
all 2107
all 2108
imp 1101 191
imp 1184 1618
imp 2111 89
imp 2112 89
imp 1147 2113
imp 2114 89
imp 2115 89
imp 1110 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 1108 2130
imp 2131 89
imp 2110 2132
imp 2133 89
= 127 59
imp 2135 89
imp 2134 2136
imp 2137 89
imp 2138 89
imp 1094 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2091 2092
imp 2066 2148
imp 2147 2149
all 2150
all 2151
all 2152
all 2153
all 2154
+ 844 1
= 2156 435
imp 2157 89
all 2158
imp 2159 89
imp 2160 191
+ 435 1
= 2162 583
imp 2163 89
all 2164
imp 2165 89
+ 761 112
= 2167 794
= 902 1159
imp 2169 89
all 2170
imp 2171 89
+ 1164 435
= 17 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2172 2178
imp 2179 89
imp 2180 89
imp 1155 2181
imp 2182 89
imp 2183 89
imp 247 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
= 633 1478
imp 2193 89
all 2194
imp 2195 89
+ 1483 127
= 17 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2196 2202
imp 2203 89
imp 2204 89
imp 1475 2205
imp 2206 89
imp 2207 89
imp 247 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 1618
imp 2217 89
imp 2218 89
imp 2192 2219
imp 2220 89
imp 2221 89
imp 2168 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2166 2236
imp 2237 89
imp 2161 2238
imp 2239 89
imp 2240 2093
imp 2241 89
imp 2242 89
imp 965 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 108
imp 1844 2252
all 2253
all 2254
all 2255
all 2256
= 633 0
imp 2258 89
all 2259
imp 2260 89
imp 2261 191
= 2 127
imp 2263 89
all 2264
imp 2265 89
= 1233 590
imp 1282 1618
imp 2268 89
imp 2269 89
imp 1796 2270
imp 2271 89
imp 2272 89
imp 2267 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2266 2287
imp 2288 89
imp 2262 2289
imp 2290 89
imp 2291 2093
imp 2292 89
imp 2293 89
imp 1282 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 1342
all 2303
all 2304
* 5 583
s 2306
+ 2307 1
= 2308 272
imp 2309 89
all 2310
imp 2311 89
+ 277 2306
= 127 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
imp 266 2320
imp 251 2321
all 2322
all 2323
imp 2324 1330
imp 2325 89
imp 2326 89
imp 247 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 1342
all 2336
all 2337
* 5 435
s 2339
+ 2340 1
= 2341 272
imp 2342 89
all 2343
imp 2344 89
+ 277 2339
= 127 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2345 2351
imp 2352 89
imp 266 2353
imp 251 2354
all 2355
all 2356
imp 2357 290
imp 2358 89
imp 2359 89
imp 247 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
all 2368
* 5 590
s 2370
+ 2371 1
= 2372 272
imp 2373 89
all 2374
imp 2375 89
+ 277 2370
= 127 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2376 2382
imp 2383 89
imp 266 2384
imp 754 2385
all 2386
all 2387
imp 2388 832
imp 2389 89
imp 2390 89
imp 247 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 848 2385
all 2400
all 2401
* 112 435
s 2403
+ 2404 1
= 2405 857
imp 2406 89
all 2407
imp 2408 89
+ 862 2403
= 17 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2409 2415
imp 2416 89
imp 2417 89
imp 2402 2418
imp 2419 89
imp 2420 89
imp 247 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2399 2429
all 2430
all 2431
all 2432
imp 2399 89
all 2434
imp 2435 89
all 2436
all 2437
imp 446 201
imp 117 191
imp 2440 89
imp 2439 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
all 2446
all 2447
imp 1977 191
imp 2007 1951
imp 2450 89
imp 2451 89
imp 1983 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 1982 2466
imp 2467 89
imp 2449 2468
imp 2469 89
* 369 5
* 1 168
= 2471 2472
imp 2470 2473
imp 1844 2474
all 2475
all 2476
all 2477
all 2478
= 17 0
imp 1460 2480
* 59 583
= 2482 17
imp 2483 89
imp 999 2484
imp 2485 89
imp 2486 89
imp 1538 2487
imp 2488 89
imp 2489 89
imp 1503 2490
imp 2491 89
imp 2492 89
imp 1468 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 1466 2507
imp 2508 89
imp 2481 2509
imp 2510 89
imp 1572 1461
imp 1614 1544
imp 2513 89
imp 2514 89
imp 1503 2515
imp 2516 89
imp 2517 89
imp 1579 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 1577 2532
imp 2533 89
imp 2512 2534
imp 2535 89
imp 1466 1767
= 2162 127
imp 2538 89
all 2539
imp 2540 89
imp 2541 191
imp 2542 89
imp 2537 2543
imp 2544 89
* 5 369
= 2546 70
imp 2545 2547
imp 2536 2548
imp 2511 2549
all 2550
all 2551
all 2552
all 2553
all 2554
+ 894 51
= 169 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 286
all 2561
all 2562
+ 761 51
s 2564
* 2565 5
s 2566
= 633 2567
imp 2568 89
all 2569
imp 2570 89
* 1 2567
+ 2572 127
= 17 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2571 2578
imp 2579 89
imp 2580 89
imp 2563 2581
imp 2582 89
imp 2583 89
imp 247 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
+ 583 51
= 1097 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 191
+ 2593 1
= 2599 590
imp 2600 89
all 2601
imp 2602 89
+ 794 51
+ 2604 112
= 2605 894
+ 1148 51
= 169 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 286
all 2612
all 2613
+ 1156 51
s 2615
* 2616 5
s 2617
= 633 2618
imp 2619 89
all 2620
imp 2621 89
* 1 2618
+ 2623 127
= 17 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2622 2629
imp 2630 89
imp 2631 89
imp 2614 2632
imp 2633 89
imp 2634 89
imp 247 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 1618
imp 2644 89
imp 2645 89
imp 1147 2646
imp 2647 89
imp 2648 89
imp 2606 2649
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
imp 2660 89
all 2661
imp 2662 89
imp 2603 2663
imp 2664 89
imp 2598 2665
imp 2666 89
imp 2667 2136
imp 2668 89
imp 2669 89
imp 2592 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
= 135 127
imp 1466 2679
imp 2541 1461
imp 2681 89
imp 2680 2682
imp 2683 89
imp 2134 2093
imp 2685 89
imp 2686 89
imp 1094 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 2092
imp 2684 2696
imp 2678 2697
all 2698
all 2699
all 2700
all 2701
all 2702
imp 2443 350
all 2704
all 2705
all 2706
imp 2402 1357
imp 2708 89
imp 2709 89
imp 247 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
* 5 761
s 2719
+ 2720 1
= 2721 272
imp 2722 89
all 2723
imp 2724 89
+ 277 2719
= 127 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2725 2731
imp 2732 89
imp 266 2733
imp 1372 2734
all 2735
all 2736
imp 2737 1391
imp 2738 89
imp 2739 89
imp 247 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
* 1 112
= 5 2749
imp 2750 89
imp 2748 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2718 2756
all 2757
all 2758
all 2759
imp 2737 1426
imp 2761 89
imp 2762 89
imp 247 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2748 104
imp 2771 2772
all 2773
all 2774
all 2775
all 2776
= 169 938
imp 2778 89
all 2779
imp 2780 89
imp 2781 2734
all 2782
all 2783
* 1643 5
s 2785
= 736 2786
imp 2787 89
all 2788
imp 2789 89
* 1 2786
+ 2791 112
= 17 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 2790 2797
imp 2798 89
imp 2799 89
imp 2784 2800
imp 2801 89
imp 2802 89
imp 247 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
* 5 112
= 1 2812
imp 2811 2813
imp 2771 2814
all 2815
all 2816
all 2817
all 2818
= 112 59
imp 2820 89
imp 2240 2821
imp 2822 89
imp 2823 89
imp 965 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2748 108
imp 2832 2833
all 2834
all 2835
all 2836
all 2837
imp 1844 2833
all 2839
all 2840
all 2841
all 2842
* 5 51
s 2844
+ 2845 1
= 2846 272
imp 2847 89
all 2848
imp 2849 89
+ 277 2844
= 127 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
imp 266 2858
imp 582 2859
all 2860
all 2861
s 2471
= 232 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 51
= 17 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
imp 2876 89
imp 2862 2877
imp 2878 89
imp 2879 89
imp 247 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
all 2888
imp 1648 2480
imp 1614 2487
imp 2891 89
imp 2892 89
imp 1685 2893
imp 2894 89
imp 2895 89
imp 1650 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 638 2910
imp 2911 89
imp 2890 2912
imp 2913 89
= 17 8
imp 1642 2915
imp 1568 2916
imp 2914 2917
all 2918
all 2919
all 2920
all 2921
all 2922
imp 2399 315
all 2924
all 2925
imp 315 2926
all 2927
= 1973 112
imp 2929 89
all 2930
imp 2931 89
imp 2932 1461
= 113 632
imp 2934 89
all 2935
imp 2936 89
= 1771 938
imp 2007 1823
imp 2939 89
imp 2940 89
imp 2938 2941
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
imp 2952 89
all 2953
imp 2954 89
imp 2937 2955
imp 2956 89
imp 2933 2957
imp 2958 89
* 5 231
s 2960
+ 2961 1
= 2962 272
imp 2963 89
all 2964
imp 2965 89
+ 277 2960
= 127 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2966 2972
imp 2973 89
imp 266 2974
imp 969 2975
all 2976
all 2977
imp 2978 988
imp 2979 89
imp 2980 89
imp 247 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 108
imp 2959 2990
all 2991
all 2992
all 2993
all 2994
+ 127 51
s 2996
+ 2997 1
= 2998 112
imp 2999 89
all 3000
imp 3001 89
imp 3002 1461
= 113 2996
imp 3004 89
all 3005
imp 3006 89
+ 590 51
= 1771 3008
= 169 2615
imp 3010 89
all 3011
imp 3012 89
imp 3013 286
all 3014
all 3015
s 2556
* 3017 5
s 3018
= 902 3019
imp 3020 89
all 3021
imp 3022 89
* 1 3019
+ 3024 435
= 17 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
imp 3032 89
imp 3016 3033
imp 3034 89
imp 3035 89
imp 247 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 1823
imp 3045 89
imp 3046 89
imp 3009 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3007 3061
imp 3062 89
imp 3003 3063
imp 3064 89
imp 3065 2990
all 3066
all 3067
all 3068
all 3069
* 5 794
s 3071
+ 3072 1
= 3073 272
imp 3074 89
all 3075
imp 3076 89
+ 277 3071
= 127 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3077 3083
imp 3084 89
imp 266 3085
imp 754 3086
all 3087
all 3088
imp 3089 832
imp 3090 89
imp 3091 89
imp 247 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
+ 761 583
= 169 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 3086
all 3106
all 3107
* 435 112
s 3109
+ 3110 1
+ 583 127
s 3112
* 3113 5
s 3114
= 3111 3115
imp 3116 89
all 3117
imp 3118 89
* 1 3115
+ 3120 3109
= 17 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
imp 3128 89
imp 3108 3129
imp 3130 89
imp 3131 89
imp 247 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3100 3140
all 3141
all 3142
imp 2399 3143
all 3144
all 3145
all 3146
* 761 583
= 169 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 3086
all 3153
all 3154
* 583 127
s 3156
* 3157 5
s 3158
= 736 3159
imp 3160 89
all 3161
imp 3162 89
* 1 3159
+ 3164 112
= 17 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3163 3170
imp 3171 89
imp 3172 89
imp 3155 3173
imp 3174 89
imp 3175 89
imp 247 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 2399 3184
all 3185
all 3186
imp 2399 3187
all 3188
all 3189
all 3190
= 169 51
imp 3192 89
all 3193
imp 3194 89
imp 3195 2354
all 3196
all 3197
* 231 5
s 3199
= 736 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 112
= 17 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
imp 3213 89
imp 3198 3214
imp 3215 89
imp 3216 89
imp 247 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
all 3225
= 169 231
imp 3227 89
all 3228
imp 3229 89
imp 3230 2354
all 3231
all 3232
* 112 112
s 3234
+ 3235 1
s 231
* 3237 5
s 3238
= 3236 3239
imp 3240 89
all 3241
imp 3242 89
* 1 3239
+ 3244 3234
= 17 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3243 3250
imp 3251 89
imp 3252 89
imp 3233 3253
imp 3254 89
imp 3255 89
imp 247 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
all 3264
* 231 590
= 169 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 2975
all 3271
all 3272
* 231 435
s 3274
* 3275 5
s 3276
= 736 3277
imp 3278 89
all 3279
imp 3280 89
* 1 3277
+ 3282 112
= 17 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3281 3288
imp 3289 89
imp 3290 89
imp 3273 3291
imp 3292 89
imp 3293 89
imp 247 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
* 231 112
+ 3303 51
s 3304
+ 3305 1
= 3306 112
imp 3307 89
all 3308
imp 3309 89
imp 3310 1461
= 113 3304
imp 3312 89
all 3313
imp 3314 89
* 231 583
+ 3316 51
= 1771 3317
* 231 1035
+ 3319 51
= 169 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 286
all 3325
all 3326
* 231 794
+ 3328 51
s 3329
* 3330 5
s 3331
= 902 3332
imp 3333 89
all 3334
imp 3335 89
* 1 3332
+ 3337 435
= 17 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3336 3343
imp 3344 89
imp 3345 89
imp 3327 3346
imp 3347 89
imp 3348 89
imp 247 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 1823
imp 3358 89
imp 3359 89
imp 3318 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3315 3374
imp 3375 89
imp 3311 3376
imp 3377 89
* 231 127
+ 3379 51
s 3380
+ 3381 1
= 3382 127
imp 3383 89
all 3384
imp 3385 89
imp 3386 2480
= 128 3380
imp 3388 89
all 3389
imp 3390 89
+ 3266 51
= 1467 3392
* 231 1156
+ 3394 51
= 169 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 286
all 3400
all 3401
* 231 894
+ 3403 51
s 3404
* 3405 5
s 3406
= 902 3407
imp 3408 89
all 3409
imp 3410 89
* 1 3407
+ 3412 435
= 17 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3411 3418
imp 3419 89
imp 3420 89
imp 3402 3421
imp 3422 89
imp 3423 89
imp 247 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 2490
imp 3433 89
imp 3434 89
imp 3393 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3391 3449
imp 3450 89
imp 3387 3451
imp 3452 89
* 231 761
= 169 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 2975
all 3459
all 3460
s 3316
* 3462 5
s 3463
= 736 3464
imp 3465 89
all 3466
imp 3467 89
* 1 3464
+ 3469 112
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3468 3475
imp 3476 89
imp 3477 89
imp 3461 3478
imp 3479 89
imp 3480 89
imp 247 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 121
imp 3453 3490
+ 3274 51
s 3492
+ 3493 1
= 3494 435
imp 3495 89
all 3496
imp 3497 89
imp 3498 1461
= 2162 3492
imp 3500 89
all 3501
imp 3502 89
+ 3454 51
= 2167 3504
* 231 1119
+ 3506 51
= 169 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 286
all 3512
all 3513
s 3320
* 3515 5
s 3516
= 902 3517
imp 3518 89
all 3519
imp 3520 89
* 1 3517
+ 3522 435
= 17 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3521 3528
imp 3529 89
imp 3530 89
imp 3514 3531
imp 3532 89
imp 3533 89
imp 247 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 2216 1544
imp 3543 89
imp 3544 89
imp 3542 3545
imp 3546 89
imp 3547 89
imp 3505 3548
imp 3549 89
imp 3550 89
all 3551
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
imp 3503 3562
imp 3563 89
imp 3499 3564
imp 3565 89
= 169 3328
imp 3567 89
all 3568
imp 3569 89
imp 3570 2975
all 3571
all 3572
s 3266
* 3574 5
s 3575
= 736 3576
imp 3577 89
all 3578
imp 3579 89
* 1 3576
+ 3581 112
= 17 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3580 3587
imp 3588 89
imp 3589 89
imp 3573 3590
imp 3591 89
imp 3592 89
imp 247 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 108
imp 3566 3602
all 3603
s 3317
+ 3605 1
= 3606 112
imp 3607 89
all 3608
imp 3609 89
imp 3610 1461
= 113 3317
imp 3612 89
all 3613
imp 3614 89
= 1771 3329
* 231 1148
+ 3617 51
= 169 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 286
all 3623
all 3624
s 3395
* 3626 5
s 3627
= 902 3628
imp 3629 89
all 3630
imp 3631 89
* 1 3628
+ 3633 435
= 17 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 3632 3639
imp 3640 89
imp 3641 89
imp 3625 3642
imp 3643 89
imp 3644 89
imp 247 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 1823
imp 3654 89
imp 3655 89
imp 3616 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3615 3670
imp 3671 89
imp 3611 3672
imp 3673 89
= 169 3403
imp 3675 89
all 3676
imp 3677 89
imp 3678 2975
all 3679
all 3680
s 3454
* 3682 5
s 3683
= 736 3684
imp 3685 89
all 3686
imp 3687 89
* 1 3684
+ 3689 112
= 17 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3688 3695
imp 3696 89
imp 3697 89
imp 3681 3698
imp 3699 89
imp 3700 89
imp 247 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 108
imp 3674 3710
all 3711
all 3712
* 231 17
hyp
spec 3069 3714 3715
spec 3713 17 3716
spec 3604 5 3717
spec 3491 1 3718
mp 3378 3719 3715
s 3237
* 5 3721
s 3722
+ 3723 1
= 3724 272
imp 3725 89
all 3726
imp 3727 89
+ 277 3722
= 127 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3728 3734
imp 3735 89
imp 266 3736
imp 1372 3737
all 3738
all 3739
imp 3740 1391
imp 3741 89
imp 3742 89
imp 247 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 969 3737
all 3752
all 3753
imp 3754 988
imp 3755 89
imp 3756 89
imp 247 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 3489
imp 754 3737
all 3767
all 3768
imp 3769 832
imp 3770 89
imp 3771 89
imp 247 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
= 169 3316
imp 3781 89
all 3782
imp 3783 89
imp 3784 2975
all 3785
all 3786
s 3379
* 3788 5
s 3789
= 736 3790
imp 3791 89
all 3792
imp 3793 89
* 1 3790
+ 3795 112
= 17 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3794 3801
imp 3802 89
imp 3803 89
imp 3787 3804
imp 3805 89
imp 3806 89
imp 247 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3780 3815
all 3816
imp 3230 2975
all 3818
all 3819
s 3721
+ 3821 1
= 3822 3239
imp 3823 89
all 3824
imp 3825 89
+ 3244 3721
= 17 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3826 3832
imp 3833 89
imp 3834 89
imp 3820 3835
imp 3836 89
imp 3837 89
imp 247 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
= 736 3239
imp 3847 89
all 3848
imp 3849 89
+ 3244 112
= 17 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3850 3856
imp 3857 89
imp 3858 89
imp 3820 3859
imp 3860 89
imp 3861 89
imp 247 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 2399 3815
all 3871
all 3872
imp 3870 3873
imp 754 2975
all 3875
all 3876
imp 3877 832
imp 3878 89
imp 3879 89
imp 247 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3152 2975
all 3889
all 3890
imp 3891 3173
imp 3892 89
imp 3893 89
imp 247 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 2399 3902
all 3903
all 3904
imp 3888 3905
all 3906
spec 3190 231 3715
spec 3907 231 3908
spec 3874 3721 3909
* 231 231
= 3911 1
+ 51 51
+ 51 3913
+ 51 3914
= 1 3721
= 3721 1
+ 3914 51
= 3918 1
+ 3913 51
+ 51 3920
= 3921 302
+ 3913 1
+ 51 302
= 3923 3924
+ 51 5
+ 3926 1
+ 51 8
= 3927 3928
all 3929
spec 23 51 3715
spec 3930 51 3931
spec 3925 51 3932
refl 3921
law 3934
subst 3922 3920 3914 3933 3935
+ 3914 1
+ 51 3923
= 3937 3938
spec 3930 3913 3931
spec 3939 51 3940
subst 3919 3921 3915 3936 3941
s 3914
= 1 3918
+ 3914 0
s 3945
= 3946 193
add0 3914
law 3948
refl 3946
law 3950
subst 3947 3945 3914 3949 3951
addS 3914 0
law 3953
subst 3919 3946 3943 3952 3954
refl 3918
law 3956
subst 3944 3918 3943 3955 3957
= 3721 193
= 3237 1
s 3913
= 1 3920
= 3920 1
+ 3913 0
s 3964
= 3965 193
add0 3913
law 3967
refl 3965
law 3969
subst 3966 3964 3913 3968 3970
addS 3913 0
law 3972
subst 3963 3965 3961 3971 3973
refl 3920
law 3975
subst 3962 3920 3961 3974 3976
= 3237 193
= 1 3913
= 3913 1
+ 51 0
s 3981
= 3982 193
add0 51
law 3984
refl 3982
law 3986
subst 3983 3981 51 3985 3987
addS 51 0
law 3989
subst 3980 3982 231 3988 3990
refl 3913
law 3992
subst 3979 3913 231 3991 3993
refl 3237
law 3995
subst 3978 231 3913 3994 3996
subst 3960 3961 3920 3977 3997
subst 3960 3920 3914 3933 3998
refl 3721
law 4000
subst 3959 3237 3914 3999 4001
subst 3917 3943 3918 3958 4002
subst 3917 3918 3915 3942 4003
subst 3916 3721 3915 4004 4001
* 3913 3913
= 4006 1
+ 3913 3913
spec 3925 3913 3932
* 51 3913
+ 4010 4010
= 4011 1
+ 3913 4010
= 4013 3923
= 4010 1
* 51 51
+ 4016 4016
= 4017 1
+ 51 4016
= 4019 302
spec 56 51 3715
refl 4019
law 4022
subst 4020 4016 51 4021 4023
+ 1 4016
= 4017 4025
refl 4017
law 4027
subst 4026 4016 51 4021 4028
subst 4018 4019 3913 4024 4029
* 51 302
+ 4016 55
= 4031 4032
* 51 8
+ 233 55
= 4034 4035
all 4036
spec 74 51 3715
spec 4037 51 4038
spec 4033 51 4039
subst 4015 4017 3913 4030 4040
refl 4013
law 4042
subst 4014 4010 3913 4041 4043
+ 1 4010
= 4011 4045
refl 4011
law 4047
subst 4046 4010 3913 4041 4048
subst 4012 4013 4008 4044 4049
* 3913 1
+ 55 55
= 4051 4052
* 3926 1
+ 55 59
= 4054 4055
all 4056
spec 80 51 3715
spec 4057 51 4058
spec 4053 3913 4059
subst 4007 4011 4008 4050 4060
subst 4007 4008 3915 4009 4061
* 3913 231
= 4063 4051
refl 4063
law 4065
subst 4064 231 3913 3994 4066
* 1 231
= 3911 4068
refl 3911
law 4070
subst 4069 231 3913 3994 4071
subst 3912 4063 4006 4067 4072
subst 3912 4006 3915 4062 4073
subst 3912 3915 3721 4005 4074
spec 3264 231 3715
subst 3870 3911 3721 4075 4076
mp 3846 3910 4077
spec 3817 17 4078
spec 3766 1 4079
mp 3751 4080 3715
mp 3302 3720 4081
intro 4082
intro 4083
gen 4084
gen 4085
gen 4086
intro 4087
imp 3195 2321
all 4089
all 4090
imp 4091 3214
imp 4092 89
imp 4093 89
imp 247 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 3230 2321
all 4103
all 4104
* 112 127
s 4106
+ 4107 1
= 4108 3239
imp 4109 89
all 4110
imp 4111 89
+ 3244 4106
= 17 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4112 4118
imp 4119 89
imp 4120 89
imp 4105 4121
imp 4122 89
imp 4123 89
imp 247 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4102 4132
spec 2432 1 3715
spec 2431 51 4134
spec 4133 1 4135
spec 3225 1 3715
mp 3225 4136 4137
gen 4138
mp 3265 4088 4139
intro 4140
spec 56 1 3715
= 4108 3200
imp 4143 89
all 4144
imp 4145 89
+ 3205 4106
= 17 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 4146 4152
imp 4153 89
imp 4154 89
imp 4091 4155
imp 4156 89
imp 4157 89
imp 247 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 2335 4166
spec 2431 0 4134
spec 4167 51 4168
spec 2368 1 3715
mp 2368 4169 4170
subst 4102 55 1 4142 4171
gen 4172
mp 3226 4141 4173
intro 4174
* 761 844
= 169 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 3086
all 4181
all 4182
* 583 632
s 4184
* 4185 5
s 4186
= 736 4187
imp 4188 89
all 4189
imp 4190 89
* 1 4187
+ 4192 112
= 17 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4191 4198
imp 4199 89
imp 4200 89
imp 4183 4201
imp 4202 89
imp 4203 89
imp 247 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 2718 4212
all 4213
imp 3186 4214
all 4215
* 590 0
= 169 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 2734
all 4222
all 4223
* 435 0
s 4225
* 4226 5
s 4227
= 736 4228
imp 4229 89
all 4230
imp 4231 89
* 1 4228
+ 4233 112
= 17 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4232 4239
imp 4240 89
imp 4241 89
imp 4224 4242
imp 4243 89
imp 4244 89
imp 247 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 2335 4253
all 4254
ind 3186
* 761 0
= 169 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 3086
all 4262
all 4263
* 583 0
s 4265
* 4266 5
s 4267
= 736 4268
imp 4269 89
all 4270
imp 4271 89
* 1 4268
+ 4273 112
= 17 4274
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 4272 4279
imp 4280 89
imp 4281 89
imp 4264 4282
imp 4283 89
imp 4284 89
imp 247 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
= 1 5
imp 251 2385
all 4295
all 4296
imp 4297 1330
imp 4298 89
imp 4299 89
imp 247 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 1342
spec 2337 5 3715
spec 4309 1 4310
mp 2335 4311 3715
refl 1
law 4313
subst 4294 1 51 4312 4314
imp 582 3086
all 4316
all 4317
imp 4318 2877
imp 4319 89
imp 4320 89
imp 247 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
* 17 0
* 112 0
= 1 4331
mul0 17
law 4333
refl 4330
law 4335
subst 4332 4330 0 4334 4336
spec 2368 112 3715
subst 4329 0 4330 4337 4338
subst 4293 51 1 4315 4339
intro 4340
gen 4341
mp 4255 4256 4342
imp 969 3086
all 4344
all 4345
imp 4346 988
imp 4347 89
imp 4348 89
imp 247 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
* 1 127
= 5 4358
imp 4359 89
imp 4357 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 2811 4365
imp 848 3086
all 4367
all 4368
imp 4369 1357
imp 4370 89
imp 4371 89
imp 247 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
* 5 894
s 4381
+ 4382 1
= 4383 272
imp 4384 89
all 4385
imp 4386 89
+ 277 4381
= 127 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 4387 4393
imp 4394 89
imp 266 4395
imp 1372 4396
all 4397
all 4398
imp 4399 1391
imp 4400 89
imp 4401 89
imp 247 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
* 1 435
= 5 4411
imp 4412 89
imp 4410 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4380 4418
all 4419
spec 2759 17 3715
spec 4420 5 4421
spec 4366 1 4422
mp 2718 4423 3715
* 794 938
= 169 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 4396
all 4430
all 4431
* 590 634
s 4433
* 4434 5
s 4435
= 633 4436
imp 4437 89
all 4438
imp 4439 89
* 1 4436
+ 4441 127
= 17 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4440 4447
imp 4448 89
imp 4449 89
imp 4432 4450
imp 4451 89
imp 4452 89
imp 247 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
* 894 903
= 169 4462
imp 4463 89
all 4464
imp 4465 89
* 5 1035
s 4467
+ 4468 1
= 4469 272
imp 4470 89
all 4471
imp 4472 89
+ 277 4467
= 127 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4473 4479
imp 4480 89
imp 266 4481
imp 4466 4482
all 4483
all 4484
s 4176
* 4486 5
s 4487
= 736 4488
imp 4489 89
all 4490
imp 4491 89
* 1 4488
+ 4493 112
= 17 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4492 4499
imp 4500 89
imp 4501 89
imp 4485 4502
imp 4503 89
imp 4504 89
imp 247 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
= 1 17
refl 5
law 4515
subst 4514 5 2749 3715 4516
imp 582 4482
all 4518
all 4519
* 127 590
s 4521
+ 4522 1
= 4523 2863
imp 4524 89
all 4525
imp 4526 89
+ 2868 4521
= 17 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4527 4533
imp 4534 89
imp 4535 89
imp 4520 4536
imp 4537 89
imp 4538 89
imp 247 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
+ 146 127
* 127 168
+ 3109 435
= 4550 1
* 17 127
+ 4552 127
* 435 369
= 1 4554
= 4554 1
+ 51 17
* 127 4557
+ 51 112
* 435 4559
= 4560 1
+ 127 4552
+ 1 435
= 2162 4563
spec 15 127 3715
spec 4564 4552 4565
* 127 51
+ 4567 146
* 435 51
+ 4569 3109
= 4570 1
+ 127 146
+ 435 3109
= 4573 2162
* 435 1
= 4575 4411
spec 66 127 3715
spec 4576 17 4577
refl 4572
law 4579
subst 4574 146 4552 4578 4580
+ 1 3109
= 4570 4582
spec 53 127 3715
refl 4568
law 4585
subst 4583 4567 127 4584 4586
subst 4571 4572 4562 4581 4587
* 435 302
+ 4569 4575
= 4589 4590
* 583 8
* 583 5
* 583 1
+ 4593 4594
= 4592 4595
all 4596
spec 74 127 3715
spec 4597 51 4598
spec 4591 17 4599
subst 4561 4568 4562 4588 4600
subst 4561 4562 4553 4566 4601
= 4554 4575
= 369 1
+ 17 51
+ 1 112
= 113 4606
spec 15 17 3715
spec 4607 51 4608
+ 112 51
= 1 4610
= 4610 1
+ 17 0
s 4613
+ 112 0
s 4615
= 4616 193
add0 17
law 4618
refl 4614
law 4620
subst 4617 4613 17 4619 4621
addS 17 0
law 4623
subst 4612 4614 168 4622 4624
refl 4605
law 4626
subst 4611 4605 168 4625 4627
subst 4604 4605 4557 4609 4628
refl 4549
law 4630
subst 4603 168 4557 4629 4631
subst 4556 4558 4553 4602 4632
subst 4555 4549 4553 4633 4631
= 4550 4563
refl 4548
law 4636
subst 4635 146 4552 4578 4637
subst 4551 4553 4549 4634 4638
imp 934 4396
all 4640
all 4641
= 2156 940
imp 4643 89
all 4644
imp 4645 89
+ 945 583
= 17 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4646 4652
imp 4653 89
imp 4654 89
imp 4642 4655
imp 4656 89
imp 4657 89
imp 247 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 898 4482
all 4667
all 4668
= 736 905
imp 4670 89
all 4671
imp 4672 89
+ 910 112
= 17 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4673 4679
imp 4680 89
imp 4681 89
imp 4669 4682
imp 4683 89
imp 4684 89
imp 247 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
* 894 761
+ 4694 894
= 169 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 4482
all 4700
all 4701
* 127 112
s 4703
+ 4704 1
+ 3148 761
s 4706
* 4707 5
s 4708
= 4705 4709
imp 4710 89
all 4711
imp 4712 89
* 1 4709
+ 4714 4703
= 17 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4713 4720
imp 4721 89
imp 4722 89
imp 4702 4723
imp 4724 89
imp 4725 89
imp 247 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4693 4734
* 5 1156
s 4736
+ 4737 1
= 4738 272
imp 4739 89
all 4740
imp 4741 89
+ 277 4736
= 127 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4742 4748
imp 4749 89
imp 266 4750
imp 754 4751
all 4752
all 4753
imp 4754 832
imp 4755 89
imp 4756 89
imp 247 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
* 1035 794
+ 4766 583
= 169 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 4751
all 4772
all 4773
* 794 590
+ 4775 127
s 4776
* 4777 5
s 4778
= 3111 4779
imp 4780 89
all 4781
imp 4782 89
* 1 4779
+ 4784 3109
= 17 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4783 4790
imp 4791 89
imp 4792 89
imp 4774 4793
imp 4794 89
imp 4795 89
imp 247 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4765 4804
all 4805
= 169 4775
imp 4807 89
all 4808
imp 4809 89
imp 4810 4396
all 4811
all 4812
* 590 435
s 4814
* 4815 5
s 4816
= 736 4817
imp 4818 89
all 4819
imp 4820 89
* 1 4817
+ 4822 112
= 17 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4821 4828
imp 4829 89
imp 4830 89
imp 4813 4831
imp 4832 89
imp 4833 89
imp 247 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
= 169 4694
imp 4843 89
all 4844
imp 4845 89
imp 4846 4482
all 4847
all 4848
s 3148
* 4850 5
s 4851
= 736 4852
imp 4853 89
all 4854
imp 4855 89
* 1 4852
+ 4857 112
= 17 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4856 4863
imp 4864 89
imp 4865 89
imp 4849 4866
imp 4867 89
imp 4868 89
imp 247 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
* 5 1119
s 4878
+ 4879 1
= 4880 272
imp 4881 89
all 4882
imp 4883 89
+ 277 4878
= 127 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4884 4890
imp 4891 89
imp 266 4892
imp 754 4893
all 4894
all 4895
imp 4896 832
imp 4897 89
imp 4898 89
imp 247 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
* 1156 894
+ 4908 583
= 169 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 4893
all 4914
all 4915
+ 4694 127
s 4917
* 4918 5
s 4919
= 3111 4920
imp 4921 89
all 4922
imp 4923 89
* 1 4920
+ 4925 3109
= 17 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4924 4931
imp 4932 89
imp 4933 89
imp 4916 4934
imp 4935 89
imp 4936 89
imp 247 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4907 4945
all 4946
all 4947
imp 4877 4948
* 5 1148
s 4950
+ 4951 1
= 4952 272
imp 4953 89
all 4954
imp 4955 89
+ 277 4950
= 127 4957
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 4956 4962
imp 4963 89
imp 266 4964
imp 754 4965
all 4966
all 4967
imp 4968 832
imp 4969 89
imp 4970 89
imp 247 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 3105 4965
all 4980
all 4981
imp 4982 3129
imp 4983 89
imp 4984 89
imp 247 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4979 4993
all 4994
all 4995
imp 4765 4996
all 4997
spec 3146 435 3715
spec 4998 146 4999
spec 4949 1 5000
imp 4357 4877
spec 5002 1 3715
mp 2748 5003 3715
mp 4842 5001 5004
spec 4806 127 5005
spec 4735 112 5006
mp 4666 5007 3715
subst 4547 4548 4549 4639 5008
subst 4513 2749 5 4517 5009
intro 5010
mp 2750 3715 3715
intro 5012
intro 5013
mp 2752 3715 5014
intro 5015
dne 5016
mp 2750 5011 5017
intro 5018
mp 2748 3715 3715
intro 5020
intro 5021
mp 2752 3715 5022
intro 5023
dne 5024
mp 2748 5019 5025
intro 5026
mp 2753 5027 3715
mp 4461 3715 5028
intro 5029
gen 5030
mp 2755 4424 5031
intro 5032
dne 5033
intro 5034
gen 5035
intro 5036
gen 5037
mp 4216 4343 5038
intro 5039
gen 5040
gen 5041
gen 5042
mp 3191 4175 5043
intro 5044
+ 761 844
= 169 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 3086
all 5051
all 5052
+ 583 632
s 5054
* 5055 5
s 5056
= 3111 5057
imp 5058 89
all 5059
imp 5060 89
* 1 5057
+ 5062 3109
= 17 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5061 5068
imp 5069 89
imp 5070 89
imp 5053 5071
imp 5072 89
imp 5073 89
imp 247 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 4380 5082
all 5083
imp 3142 5084
all 5085
imp 251 2734
all 5087
all 5088
imp 5089 1330
imp 5090 89
imp 5091 89
imp 247 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
+ 590 0
= 169 5101
imp 5102 89
all 5103
imp 5104 89
imp 5105 2734
all 5106
all 5107
+ 435 0
s 5109
* 5110 5
s 5111
= 4705 5112
imp 5113 89
all 5114
imp 5115 89
* 1 5112
+ 5117 4703
= 17 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5116 5123
imp 5124 89
imp 5125 89
imp 5108 5126
imp 5127 89
imp 5128 89
imp 247 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5100 5137
all 5138
ind 3142
+ 761 0
= 169 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 3086
all 5146
all 5147
+ 583 0
s 5149
* 5150 5
s 5151
= 736 5152
imp 5153 89
all 5154
imp 5155 89
* 1 5152
+ 5157 112
= 17 5158
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 5156 5163
imp 5164 89
imp 5165 89
imp 5148 5166
imp 5167 89
imp 5168 89
imp 247 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
= 1 69
= 70 17
imp 251 3086
all 5180
all 5181
imp 5182 1330
imp 5183 89
imp 5184 89
imp 247 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 1342
spec 2337 112 3715
spec 5194 1 5195
mp 5100 5196 3715
subst 4294 1 51 5197 4314
spec 53 5 3715
subst 5179 51 1 5198 5199
refl 59
law 5201
subst 5178 59 5 5200 5202
= 902 2863
imp 5204 89
all 5205
imp 5206 89
+ 2868 435
= 17 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5207 5213
imp 5214 89
imp 5215 89
imp 4318 5216
imp 5217 89
imp 5218 89
imp 247 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
= 1 4615
refl 4613
law 5229
subst 5228 4613 17 4619 5230
subst 5227 17 4613 5231 3715
subst 5177 5 59 5203 5232
intro 5233
gen 5234
mp 5139 5140 5235
imp 2781 4396
all 5237
all 5238
imp 5239 2800
imp 5240 89
imp 5241 89
imp 247 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 969 4482
all 5251
all 5252
imp 5253 988
imp 5254 89
imp 5255 89
imp 247 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
* 1 583
= 5 5265
imp 5266 89
imp 5264 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5250 5272
imp 848 4482
all 5274
all 5275
imp 5276 1357
imp 5277 89
imp 5278 89
imp 247 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 1372 4751
all 5288
all 5289
imp 5290 1391
imp 5291 89
imp 5292 89
imp 247 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
* 1 590
= 5 5302
imp 5303 89
imp 5301 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5287 5309
all 5310
spec 2759 127 3715
spec 5311 5 5312
spec 5273 1 5313
mp 4380 5314 3715
+ 794 938
= 169 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 4396
all 5321
all 5322
+ 3157 1
+ 590 634
s 5325
* 5326 5
s 5327
= 5324 5328
imp 5329 89
all 5330
imp 5331 89
* 1 5328
+ 5333 3156
= 17 5334
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 5332 5339
imp 5340 89
imp 5341 89
imp 5323 5342
imp 5343 89
imp 5344 89
imp 247 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
+ 894 903
= 169 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 4482
all 5359
all 5360
s 5046
* 5362 5
s 5363
= 736 5364
imp 5365 89
all 5366
imp 5367 89
* 1 5364
+ 5369 112
= 17 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5368 5375
imp 5376 89
imp 5377 89
imp 5361 5378
imp 5379 89
imp 5380 89
imp 247 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
* 324 435
* 127 5
* 5391 583
= 5392 1
* 112 4411
* 127 2306
* 127 1
= 5395 5396
subst 4514 5 4411 3715 4516
refl 5394
law 5399
subst 5397 4411 5 5398 5400
* 1 2403
= 1 5395
= 5395 1
* 2749 435
* 5 127
* 5406 1
* 5 5396
= 5407 5408
spec 86 1 3715
spec 85 112 5410
spec 5409 435 5411
= 5392 5265
= 5396 4358
spec 66 112 3715
spec 5414 1 5415
refl 5390
law 5417
subst 5413 324 2749 5416 5418
= 1 5392
* 5391 1
* 127 59
= 5421 5422
* 435 5
* 5424 1
* 435 59
= 5425 5426
all 5427
spec 86 112 3715
spec 5428 1 5429
spec 5423 435 5430
subst 5420 5390 5394 5431 5418
subst 5404 5390 5405 5419 5432
subst 5404 5405 5402 5412 5433
subst 5403 5394 5402 5434 5400
subst 5393 5405 5402 5412 5419
subst 5393 5402 5394 5435 5436
subst 5393 5394 148 5401 5437
* 590 127
* 5439 794
s 5440
+ 5441 1
= 5442 2863
imp 5443 89
all 5444
imp 5445 89
+ 2868 5440
= 17 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5446 5452
imp 5453 89
imp 5454 89
imp 4520 5455
imp 5456 89
imp 5457 89
imp 247 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
s 133
+ 127 168
s 1033
= 5469 1
+ 17 127
+ 51 5471
+ 435 369
= 1 5473
= 5473 1
+ 127 4557
+ 435 4559
= 5477 1
+ 51 133
+ 51 1033
= 5480 302
spec 4564 17 4565
refl 5479
law 5483
subst 5481 133 5471 5482 5484
+ 435 302
+ 51 2162
= 5486 5487
+ 583 8
+ 5 1104
= 5489 5490
all 5491
spec 34 127 3715
spec 5492 51 5493
spec 5488 17 5494
subst 5478 5479 5472 5485 5495
= 5473 2162
refl 5468
law 5498
subst 5497 168 4557 4629 5499
subst 5475 5476 5472 5496 5500
subst 5474 5468 5472 5501 5499
+ 5471 51
+ 112 435
+ 5504 51
= 5505 1
+ 51 127
+ 17 5507
+ 112 302
+ 51 113
= 5509 5510
+ 127 8
+ 5 128
= 5512 5513
all 5514
spec 34 17 3715
spec 5515 51 5516
spec 5511 127 5517
+ 17 2996
+ 435 51
+ 112 5520
= 5521 113
spec 4564 51 4565
refl 5519
law 5524
subst 5522 2996 5507 5523 5525
+ 5504 1
+ 112 2162
= 5527 5528
+ 127 5
+ 5530 1
= 5531 5512
all 5532
spec 23 17 3715
spec 5533 127 5534
spec 5529 51 5535
subst 5506 5519 5508 5526 5536
subst 5506 5508 5472 5518 5537
s 5471
= 1 5505
+ 5471 0
s 5541
+ 5504 0
s 5543
= 5544 193
add0 5471
law 5546
refl 5542
law 5548
subst 5545 5541 5471 5547 5549
addS 5471 0
law 5551
subst 5506 5542 5539 5550 5552
refl 5503
law 5554
subst 5540 5503 5539 5553 5555
= 5469 193
refl 5467
law 5558
subst 5557 133 5471 5482 5559
subst 5470 5539 5503 5556 5560
subst 5470 5503 5472 5538 5561
subst 5470 5472 5468 5502 5562
+ 794 590
= 169 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 4396
all 5569
all 5570
* 583 112
s 5572
+ 5573 1
+ 590 435
s 5575
* 5576 5
s 5577
= 5574 5578
imp 5579 89
all 5580
imp 5581 89
* 1 5578
+ 5583 5572
= 17 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5582 5589
imp 5590 89
imp 5591 89
imp 5571 5592
imp 5593 89
imp 5594 89
imp 247 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
+ 894 761
= 169 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 4482
all 5609
all 5610
s 3101
* 5612 5
s 5613
= 736 5614
imp 5615 89
all 5616
imp 5617 89
* 1 5614
+ 5619 112
= 17 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5618 5625
imp 5626 89
imp 5627 89
imp 5611 5628
imp 5629 89
imp 5630 89
imp 247 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
s 5604
= 169 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 4482
all 5645
all 5646
* 112 794
s 5648
+ 5649 1
s 5612
* 5651 5
s 5652
= 5650 5653
imp 5654 89
all 5655
imp 5656 89
* 1 5653
+ 5658 5648
= 17 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5657 5664
imp 5665 89
imp 5666 89
imp 5647 5667
imp 5668 89
imp 5669 89
imp 247 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5639 5678
imp 848 4751
all 5680
all 5681
* 112 894
s 5683
+ 5684 1
= 5685 857
imp 5686 89
all 5687
imp 5688 89
+ 862 5683
= 17 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5689 5695
imp 5696 89
imp 5697 89
imp 5682 5698
imp 5699 89
imp 5700 89
imp 247 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 4765 5709
all 5710
spec 2432 435 3715
spec 5711 133 5712
spec 5679 324 5713
* 590 112
s 5715
+ 5716 1
= 5717 5614
imp 5718 89
all 5719
imp 5720 89
+ 5619 5715
= 17 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5721 5727
imp 5728 89
imp 5729 89
imp 5611 5730
imp 5731 89
imp 5732 89
imp 247 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5264 5741
spec 5742 1 3715
mp 4410 5743 3715
mp 5603 5714 5744
subst 5466 5467 5468 5563 5745
subst 5389 5390 148 5438 5746
intro 5747
mp 4412 3715 3715
intro 5749
intro 5750
mp 4414 3715 5751
intro 5752
dne 5753
mp 4412 5748 5754
intro 5755
mp 4410 3715 3715
intro 5757
intro 5758
mp 4414 3715 5759
intro 5760
dne 5761
mp 4410 5756 5762
intro 5763
mp 4415 5764 3715
mp 5353 3715 5765
intro 5766
gen 5767
mp 4417 5315 5768
intro 5769
dne 5770
intro 5771
gen 5772
intro 5773
gen 5774
mp 5086 5236 5775
intro 5776
gen 5777
gen 5778
gen 5779
mp 3147 5045 5780
intro 5781
= 1644 127
imp 5783 89
all 5784
imp 5785 89
imp 5786 2480
= 128 634
imp 5788 89
all 5789
imp 5790 89
= 1467 903
imp 1685 2490
imp 5793 89
imp 5794 89
imp 5792 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5791 5809
imp 5810 89
imp 5787 5811
imp 5812 89
imp 934 2975
all 5814
all 5815
= 736 940
imp 5817 89
all 5818
imp 5819 89
+ 945 112
= 17 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5820 5826
imp 5827 89
imp 5828 89
imp 5816 5829
imp 5830 89
imp 5831 89
imp 247 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 121
imp 5813 5841
s 844
+ 5843 1
= 5844 435
imp 5845 89
all 5846
imp 5847 89
imp 5848 1461
= 2162 844
imp 5850 89
all 5851
imp 5852 89
= 2167 1043
s 1148
= 169 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 286
all 5860
all 5861
s 1157
* 5863 5
s 5864
= 902 5865
imp 5866 89
all 5867
imp 5868 89
* 1 5865
+ 5870 435
= 17 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5869 5876
imp 5877 89
imp 5878 89
imp 5862 5879
imp 5880 89
imp 5881 89
imp 247 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 3545
imp 5891 89
imp 5892 89
imp 5854 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5853 5907
imp 5908 89
imp 5849 5909
imp 5910 89
imp 898 2975
all 5912
all 5913
imp 5914 4682
imp 5915 89
imp 5916 89
imp 247 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 108
imp 5911 5926
all 5927
s 938
+ 5929 1
= 5930 112
imp 5931 89
all 5932
imp 5933 89
imp 5934 1461
= 113 938
imp 5936 89
all 5937
imp 5938 89
= 1771 1511
s 1111
= 169 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 286
all 5946
all 5947
s 1120
* 5949 5
s 5950
= 902 5951
imp 5952 89
all 5953
imp 5954 89
* 1 5951
+ 5956 435
= 17 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 5955 5962
imp 5963 89
imp 5964 89
imp 5948 5965
imp 5966 89
imp 5967 89
imp 247 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 1823
imp 5977 89
imp 5978 89
imp 5940 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5939 5993
imp 5994 89
imp 5935 5995
imp 5996 89
imp 1039 2975
all 5998
all 5999
= 736 1045
imp 6001 89
all 6002
imp 6003 89
+ 1050 112
= 17 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6004 6010
imp 6011 89
imp 6012 89
imp 6000 6013
imp 6014 89
imp 6015 89
imp 247 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 108
imp 5997 6025
all 6026
all 6027
spec 2994 112 3715
spec 6028 17 6029
spec 5928 5 6030
spec 5842 1 6031
= 7 127
imp 6033 89
all 6034
imp 6035 89
imp 6036 2480
= 1467 127
imp 1258 2490
imp 6039 89
imp 6040 89
imp 6038 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 706 6055
imp 6056 89
imp 6037 6057
imp 6058 89
= 2996 1
= 1 632
= 632 1
+ 1 127
= 128 6063
spec 15 112 3715
spec 6064 51 6065
= 1 2996
+ 127 0
s 6068
= 6069 193
add0 112
law 6071
refl 4616
law 6073
subst 6070 4615 112 6072 6074
addS 112 0
law 6076
subst 6060 4616 369 6075 6077
refl 4610
law 6079
subst 6067 4610 369 6078 6080
subst 6062 4610 4559 6066 6081
refl 369
law 6083
subst 6061 369 4559 6082 6084
subst 6060 4559 369 6085 6066
subst 6059 4610 369 6086 3715
mp 2959 6032 6087
mp 2989 6088 3715
intro 6089
intro 6090
gen 6091
gen 6092
gen 6093
gen 6094
mp 3070 5782 6095
intro 6096
s 855
+ 6098 1
= 6099 112
imp 6100 89
all 6101
imp 6102 89
imp 6103 1461
= 113 855
imp 6105 89
all 6106
imp 6107 89
= 1771 5929
= 169 5863
imp 6110 89
all 6111
imp 6112 89
imp 6113 286
all 6114
all 6115
s 1587
* 6117 5
s 6118
= 902 6119
imp 6120 89
all 6121
imp 6122 89
* 1 6119
+ 6124 435
= 17 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6123 6130
imp 6131 89
imp 6132 89
imp 6116 6133
imp 6134 89
imp 6135 89
imp 247 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 1823
imp 6145 89
imp 6146 89
imp 6109 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6108 6161
imp 6162 89
imp 6104 6163
imp 6164 89
= 169 903
imp 6166 89
all 6167
imp 6168 89
imp 6169 2975
all 6170
all 6171
* 5843 5
s 6173
= 736 6174
imp 6175 89
all 6176
imp 6177 89
* 1 6174
+ 6179 112
= 17 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6178 6185
imp 6186 89
imp 6187 89
imp 6172 6188
imp 6189 89
imp 6190 89
imp 247 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 108
imp 6165 6200
all 6201
all 6202
all 6203
imp 2994 6204
all 6205
= 232 112
imp 6207 89
all 6208
imp 6209 89
imp 6210 1461
= 113 51
imp 6212 89
all 6213
imp 6214 89
= 1771 51
imp 3195 286
all 6217
all 6218
= 902 3200
imp 6220 89
all 6221
imp 6222 89
+ 3205 435
= 17 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6223 6229
imp 6230 89
imp 6231 89
imp 6219 6232
imp 6233 89
imp 6234 89
imp 247 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 1823
imp 6244 89
imp 6245 89
imp 6216 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6215 6260
imp 6261 89
imp 6211 6262
imp 6263 89
imp 251 2975
all 6265
all 6266
imp 6267 1330
imp 6268 89
imp 6269 89
imp 247 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 108
imp 6264 6279
all 6280
all 6281
all 6282
ind 2994
= 25 51
imp 6285 89
all 6286
imp 6287 89
imp 315 121
imp 6215 6289
= 128 17
imp 6291 89
all 6292
imp 6293 89
imp 108 706
imp 6294 6295
all 6296
spec 125 5 3715
spec 6297 51 6298
spec 6290 1 6299
imp 1372 2859
all 6301
all 6302
= 232 1377
imp 6304 89
all 6305
imp 6306 89
+ 1382 51
= 17 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6307 6313
imp 6314 89
imp 6315 89
imp 6303 6316
imp 6317 89
imp 6318 89
imp 247 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
= 232 127
imp 6328 89
all 6329
imp 6330 89
imp 6331 2480
= 128 51
imp 6333 89
all 6334
imp 6335 89
= 1467 51
imp 6243 2490
imp 6338 89
imp 6339 89
imp 6337 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6336 6354
imp 6355 89
imp 6332 6356
imp 6357 89
imp 969 2859
all 6359
all 6360
imp 6361 988
imp 6362 89
imp 6363 89
imp 247 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 121
imp 6358 6373
= 232 435
imp 6375 89
all 6376
imp 6377 89
imp 6378 1461
= 2162 51
imp 6380 89
all 6381
imp 6382 89
= 2167 51
imp 6243 3545
imp 6385 89
imp 6386 89
imp 6384 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6383 6401
imp 6402 89
imp 6379 6403
imp 6404 89
imp 934 2859
all 6406
all 6407
imp 6408 5829
imp 6409 89
imp 6410 89
imp 247 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 108
imp 6405 6420
all 6421
imp 6303 1391
imp 6423 89
imp 6424 89
imp 247 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 108
imp 6264 6434
all 6435
all 6436
spec 2842 51 3715
spec 6437 17 6438
spec 6422 5 6439
spec 6374 51 6440
mp 6264 6441 3715
spec 2888 17 3715
mp 6327 6442 6443
mp 6288 6300 6444
= 51 1
imp 6446 315
spec 110 51 3715
spec 6447 1 6448
imp 6278 1342
spec 2337 231 3715
spec 6450 1 6451
mp 6278 6452 3715
subst 4294 1 51 6453 4314
mp 6446 6449 6454
mp 315 6445 6455
intro 6456
intro 6457
gen 6458
gen 6459
gen 6460
mp 6283 6284 6461
= 5 4068
imp 6463 89
imp 5840 6464
imp 6465 89
imp 6466 89
all 6467
= 169 1043
imp 6469 89
all 6470
imp 6471 89
imp 6472 2975
all 6473
all 6474
* 5929 5
s 6476
= 736 6477
imp 6478 89
all 6479
imp 6480 89
* 1 6477
+ 6482 112
= 17 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6481 6488
imp 6489 89
imp 6490 89
imp 6475 6491
imp 6492 89
imp 6493 89
imp 247 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 5925 6464
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6502 6507
imp 848 2975
all 6509
all 6510
imp 6511 1357
imp 6512 89
imp 6513 89
imp 247 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 1372 2975
all 6523
all 6524
imp 6525 1391
imp 6526 89
imp 6527 89
imp 247 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 6464
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6522 6541
all 6542
spec 2759 231 3715
spec 6543 112 6544
spec 6508 1 6545
mp 6199 6546 3715
= 112 0
imp 6548 89
= 127 193
imp 6550 89
all 6551
spec 198 112 3715
mp 6549 6553 3715
= 5930 17
imp 6555 89
all 6556
imp 6557 89
imp 6558 191
= 25 938
imp 6560 89
all 6561
imp 6562 89
= 1033 1511
imp 5976 1735
imp 6565 89
imp 6566 89
imp 6564 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6563 6581
imp 6582 89
imp 6559 6583
imp 6584 89
imp 6585 89
all 6586
s 903
+ 6588 1
= 6589 17
imp 6590 89
all 6591
imp 6592 89
imp 6593 191
= 25 903
imp 6595 89
all 6596
imp 6597 89
= 1033 1476
v n16
s 6600
= 169 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 286
all 6606
all 6607
s 5855
* 6609 5
s 6610
= 902 6611
imp 6612 89
all 6613
imp 6614 89
* 1 6611
+ 6616 435
= 17 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
imp 6624 89
imp 6608 6625
imp 6626 89
imp 6627 89
imp 247 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 1735
imp 6637 89
imp 6638 89
imp 6599 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6598 6653
imp 6654 89
imp 6594 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
spec 2041 634 3715
spec 6660 1 6661
= 6589 369
imp 6663 89
all 6664
imp 6665 89
imp 6666 191
= 736 903
imp 6668 89
all 6669
imp 6670 89
= 1912 1476
imp 6636 1951
imp 6673 89
imp 6674 89
imp 6672 6675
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
imp 6671 6689
imp 6690 89
imp 6667 6691
imp 6692 89
imp 6693 89
all 6694
+ 1921 1
= 6696 17
imp 6697 89
all 6698
imp 6699 89
imp 6700 191
= 25 1043
imp 6702 89
all 6703
imp 6704 89
= 1033 1157
v n17
s 6707
= 169 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 286
all 6713
all 6714
s 5941
* 6716 5
s 6717
= 902 6718
imp 6719 89
all 6720
imp 6721 89
* 1 6718
+ 6723 435
= 17 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6722 6729
imp 6730 89
imp 6731 89
imp 6715 6732
imp 6733 89
imp 6734 89
imp 247 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 1735
imp 6744 89
imp 6745 89
imp 6706 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6705 6760
imp 6761 89
imp 6701 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
spec 2041 844 3715
spec 6767 6 6768
= 1104 435
imp 6770 89
all 6771
imp 6772 89
= 8 583
imp 6774 89
all 6775
imp 6776 89
= 1 583
= 6589 112
imp 6779 89
all 6780
imp 6781 89
imp 6782 1461
= 113 903
imp 6784 89
all 6785
imp 6786 89
= 1771 1476
imp 6636 1823
imp 6789 89
imp 6790 89
imp 6788 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6787 6805
imp 6806 89
imp 6783 6807
imp 6808 89
s 6588
+ 6810 1
= 6811 369
imp 6812 89
all 6813
imp 6814 89
= 435 0
imp 6815 6816
= 736 6588
imp 6818 89
all 6819
imp 6820 89
= 1912 1658
s 6601
= 169 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 286
all 6828
all 6829
s 6609
* 6831 5
s 6832
= 902 6833
imp 6834 89
all 6835
imp 6836 89
* 1 6833
+ 6838 435
= 17 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
imp 6846 89
imp 6830 6847
imp 6848 89
imp 6849 89
imp 247 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
* 59 794
= 6859 17
imp 6860 89
imp 999 6861
imp 6862 89
imp 6863 89
imp 1948 6864
imp 6865 89
imp 6866 89
imp 6858 6867
imp 6868 89
imp 6869 89
imp 6822 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6821 6884
imp 6885 89
imp 6817 6886
imp 6887 89
s 1921
+ 6889 1
= 6890 632
imp 6891 89
all 6892
imp 6893 89
= 583 0
imp 6894 6895
= 633 1921
imp 6897 89
all 6898
imp 6899 89
= 1578 5863
s 6708
= 169 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 286
all 6907
all 6908
s 6716
* 6910 5
s 6911
= 902 6912
imp 6913 89
all 6914
imp 6915 89
* 1 6912
+ 6917 435
= 17 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6916 6923
imp 6924 89
imp 6925 89
imp 6909 6926
imp 6927 89
imp 6928 89
imp 247 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
* 59 894
= 6938 17
imp 6939 89
imp 999 6940
imp 6941 89
imp 6942 89
imp 1614 6943
imp 6944 89
imp 6945 89
imp 6937 6946
imp 6947 89
imp 6948 89
imp 6901 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6900 6963
imp 6964 89
imp 6896 6965
imp 6966 89
= 6696 127
imp 6968 89
all 6969
imp 6970 89
imp 6971 2480
= 128 1043
imp 6973 89
all 6974
imp 6975 89
= 1467 1157
imp 6743 2490
imp 6978 89
imp 6979 89
imp 6977 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6976 6994
imp 6995 89
imp 6972 6996
imp 6997 89
= 6696 632
imp 6999 89
all 7000
imp 7001 89
imp 7002 191
= 633 1043
imp 7004 89
all 7005
imp 7006 89
= 1578 1157
imp 6743 1621
imp 7009 89
imp 7010 89
imp 7008 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7007 7025
imp 7026 89
imp 7003 7027
imp 7028 89
= 583 25
imp 7029 7030
imp 6998 7031
imp 6967 7032
+ 6117 1
= 7034 634
imp 7035 89
all 7036
imp 7037 89
= 590 0
imp 7038 7039
= 902 1587
imp 7041 89
all 7042
imp 7043 89
+ 903 112
= 7045 5949
v n18
s 7047
s 7048
= 169 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 286
all 7054
all 7055
s 6823
* 7057 5
s 7058
= 902 7059
imp 7060 89
all 7061
imp 7062 89
* 1 7059
+ 7064 435
= 17 7065
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 7063 7070
imp 7071 89
imp 7072 89
imp 7056 7073
imp 7074 89
imp 7075 89
imp 247 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
= 633 1660
imp 7085 89
all 7086
imp 7087 89
+ 1665 127
= 17 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7088 7094
imp 7095 89
imp 7096 89
imp 1657 7097
imp 7098 89
imp 7099 89
imp 247 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
* 59 1035
= 7109 17
imp 7110 89
imp 999 7111
imp 7112 89
imp 7113 89
imp 7108 7114
imp 7115 89
imp 7116 89
imp 7084 7117
imp 7118 89
imp 7119 89
imp 7046 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7044 7134
imp 7135 89
imp 7040 7136
imp 7137 89
+ 1587 1
= 7139 435
imp 7140 89
all 7141
imp 7142 89
imp 7143 1461
= 2162 1511
imp 7145 89
all 7146
imp 7147 89
= 2167 1120
= 169 7048
imp 7150 89
all 7151
imp 7152 89
imp 7153 286
all 7154
all 7155
* 6823 5
s 7157
= 902 7158
imp 7159 89
all 7160
imp 7161 89
* 1 7158
+ 7163 435
= 17 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7162 7169
imp 7170 89
imp 7171 89
imp 7156 7172
imp 7173 89
imp 7174 89
imp 247 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 3545
imp 7184 89
imp 7185 89
imp 7149 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7148 7200
imp 7201 89
imp 7144 7202
imp 7203 89
= 7139 634
imp 7205 89
all 7206
imp 7207 89
imp 7208 191
= 902 1511
imp 7210 89
all 7211
imp 7212 89
= 7045 1120
imp 7108 1618
imp 7215 89
imp 7216 89
imp 7183 7217
imp 7218 89
imp 7219 89
imp 7214 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7213 7234
imp 7235 89
imp 7209 7236
imp 7237 89
= 590 8
imp 7238 7239
imp 7204 7240
imp 7138 7241
all 7242
s 1658
+ 7244 1
= 7245 844
imp 7246 89
all 7247
imp 7248 89
imp 7249 2480
= 2156 1658
imp 7251 89
all 7252
imp 7253 89
+ 1043 112
= 7255 6609
v n19
s 7257
s 7258
= 169 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 286
all 7264
all 7265
s 6902
* 7267 5
s 7268
= 902 7269
imp 7270 89
all 7271
imp 7272 89
* 1 7269
+ 7274 435
= 17 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7273 7280
imp 7281 89
imp 7282 89
imp 7266 7283
imp 7284 89
imp 7285 89
imp 247 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
= 633 5865
imp 7295 89
all 7296
imp 7297 89
+ 5870 127
= 17 7299
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7298 7304
imp 7305 89
imp 7306 89
imp 5862 7307
imp 7308 89
imp 7309 89
imp 247 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 2487
imp 7319 89
imp 7320 89
imp 7294 7321
imp 7322 89
imp 7323 89
imp 7256 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7254 7338
imp 7339 89
imp 7250 7340
imp 7341 89
+ 1658 1
= 7343 583
imp 7344 89
all 7345
imp 7346 89
imp 7347 1461
= 1104 1476
imp 7349 89
all 7350
imp 7351 89
= 1109 5855
= 169 7258
imp 7354 89
all 7355
imp 7356 89
imp 7357 286
all 7358
all 7359
* 6902 5
s 7361
= 902 7362
imp 7363 89
all 7364
imp 7365 89
* 1 7362
+ 7367 435
= 17 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7366 7373
imp 7374 89
imp 7375 89
imp 7360 7376
imp 7377 89
imp 7378 89
imp 247 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 1184 1544
imp 7388 89
imp 7389 89
imp 7387 7390
imp 7391 89
imp 7392 89
imp 7353 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7352 7407
imp 7408 89
imp 7348 7409
imp 7410 89
= 7343 844
imp 7412 89
all 7413
imp 7414 89
imp 7415 191
= 2156 1476
imp 7417 89
all 7418
imp 7419 89
= 7255 5855
imp 7318 1618
imp 7422 89
imp 7423 89
imp 7387 7424
imp 7425 89
imp 7426 89
imp 7421 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 7420 7441
imp 7442 89
imp 7416 7443
imp 7444 89
imp 7445 2915
imp 7411 7446
imp 7342 7447
all 7448
all 7449
s 5863
+ 7451 1
= 7452 632
imp 7453 89
all 7454
imp 7455 89
imp 7456 2480
= 633 5863
imp 7458 89
all 7459
imp 7460 89
= 1578 6716
v n20
s 7463
s 7464
= 169 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 286
all 7470
all 7471
s 7049
* 7473 5
s 7474
= 902 7475
imp 7476 89
all 7477
imp 7478 89
* 1 7475
+ 7480 435
= 17 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7479 7486
imp 7487 89
imp 7488 89
imp 7472 7489
imp 7490 89
imp 7491 89
imp 247 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 2893
imp 7501 89
imp 7502 89
imp 7462 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7461 7517
imp 7518 89
imp 7457 7519
imp 7520 89
+ 5863 1
= 7522 127
imp 7523 89
all 7524
imp 7525 89
imp 7526 1461
= 128 1157
imp 7528 89
all 7529
imp 7530 89
= 1467 5941
= 169 7464
imp 7533 89
all 7534
imp 7535 89
imp 7536 286
all 7537
all 7538
* 7049 5
s 7540
= 902 7541
imp 7542 89
all 7543
imp 7544 89
* 1 7541
+ 7546 435
= 17 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7545 7552
imp 7553 89
imp 7554 89
imp 7539 7555
imp 7556 89
imp 7557 89
imp 247 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 1547
imp 7567 89
imp 7568 89
imp 7532 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7531 7583
imp 7584 89
imp 7527 7585
imp 7586 89
= 7522 632
imp 7588 89
all 7589
imp 7590 89
imp 7591 191
= 633 1157
imp 7593 89
all 7594
imp 7595 89
= 1578 5941
imp 7566 1621
imp 7598 89
imp 7599 89
imp 7597 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7596 7614
imp 7615 89
imp 7592 7616
imp 7617 89
imp 7618 2915
imp 7587 7619
imp 7521 7620
all 7621
all 7622
all 7623
spec 2922 938 3715
spec 7624 17 7625
spec 7450 435 7626
spec 7243 5 7627
spec 7033 1 7628
= 6890 5
imp 7630 89
all 7631
imp 7632 89
imp 7633 6895
= 8 1921
imp 7635 89
all 7636
imp 7637 89
= 892 5863
imp 965 6943
imp 7640 89
imp 7641 89
imp 6937 7642
imp 7643 89
imp 7644 89
imp 7639 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7638 7659
imp 7660 89
imp 7634 7661
imp 7662 89
subst 7663 583 168 3715 3715
mp 6888 7629 7664
mp 6809 7665 3715
mp 6693 7666 3715
refl 435
law 7668
subst 6778 435 8 7667 7669
+ 112 17
+ 7671 1
= 7672 5
imp 7673 89
all 7674
imp 7675 89
* 112 231
= 1 435
refl 127
law 7679
subst 7678 127 7677 3715 7680
* 127 231
= 19 7682
imp 7683 89
all 7684
imp 7685 89
= 19 18
imp 7687 89
all 7688
imp 7689 89
= 7672 7671
imp 7691 89
all 7692
imp 7693 89
imp 7676 7676
imp 7694 7695
+ 892 1
= 7697 17
imp 7698 89
all 7699
imp 7700 89
= 7697 5
imp 7702 89
all 7703
imp 7704 89
imp 108 7705
imp 7701 7706
all 7707
spec 125 8 3715
spec 7708 8 7709
spec 7696 7677 7710
= 8 8
= 18 1
imp 7713 7676
spec 110 8 3715
spec 7714 8 7715
refl 8
law 7717
mp 7712 7716 7718
mp 7690 7711 7719
+ 127 127
+ 7721 1
= 7722 7682
imp 7723 89
all 7724
imp 7725 89
= 19 7721
imp 7727 89
all 7728
imp 7729 89
+ 435 435
= 7672 7731
imp 7732 89
all 7733
imp 7734 89
+ 7731 1
= 7736 5
imp 7737 89
all 7738
imp 7739 89
imp 7740 7676
imp 7735 7741
+ 112 112
spec 7708 7743 7709
spec 7742 7677 7744
= 25 127
imp 7746 89
all 7747
imp 7748 89
= 113 435
imp 7750 89
all 7751
imp 7752 89
= 7672 546
imp 7754 89
all 7755
imp 7756 89
imp 108 7757
imp 7753 7758
= 128 583
imp 7760 89
all 7761
imp 7762 89
+ 583 5
= 134 7764
imp 7765 89
all 7766
imp 7767 89
imp 108 7768
imp 7763 7769
all 7770
= 2162 112
imp 7772 89
all 7773
imp 7774 89
+ 435 17
+ 7776 1
= 7777 135
imp 7778 89
all 7779
imp 7780 89
imp 108 7781
imp 7775 7782
all 7783
all 7784
spec 144 5 3715
spec 7785 112 7786
spec 7771 1 7787
spec 7759 112 7788
imp 1507 2975
all 7790
all 7791
= 2156 1513
imp 7793 89
all 7794
imp 7795 89
+ 1518 583
= 17 7797
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 7796 7802
imp 7803 89
imp 7804 89
imp 7792 7805
imp 7806 89
imp 7807 89
imp 247 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 1472 2975
all 7817
all 7818
= 736 1478
imp 7820 89
all 7821
imp 7822 89
+ 1483 112
= 17 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 7823 7829
imp 7830 89
imp 7831 89
imp 7819 7832
imp 7833 89
imp 7834 89
imp 247 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 121
imp 6998 7844
imp 1152 2975
all 7846
all 7847
= 736 1159
imp 7849 89
all 7850
imp 7851 89
+ 1164 112
= 17 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7852 7858
imp 7859 89
imp 7860 89
imp 7848 7861
imp 7862 89
imp 7863 89
imp 247 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 108
imp 7204 7873
all 7874
= 7343 112
imp 7876 89
all 7877
imp 7878 89
imp 7879 1461
= 113 1476
imp 7881 89
all 7882
imp 7883 89
= 1771 5855
imp 7387 1823
imp 7886 89
imp 7887 89
imp 7885 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7884 7902
imp 7903 89
imp 7880 7904
imp 7905 89
imp 1115 2975
all 7907
all 7908
= 736 1122
imp 7910 89
all 7911
imp 7912 89
+ 1127 112
= 17 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7913 7919
imp 7920 89
imp 7921 89
imp 7909 7922
imp 7923 89
imp 7924 89
imp 247 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 108
imp 7906 7934
all 7935
all 7936
spec 7937 17 3715
spec 7875 5 7938
spec 7845 112 7939
mp 6809 7940 3715
mp 7816 7941 3715
mp 7749 7789 7942
imp 7002 1461
imp 6743 2515
imp 7945 89
imp 7946 89
imp 7008 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7007 7961
imp 7962 89
imp 7944 7963
imp 7964 89
imp 7843 108
imp 7965 7966
imp 7208 1461
imp 7108 1544
imp 7969 89
imp 7970 89
imp 7183 7971
imp 7972 89
imp 7973 89
imp 7214 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7213 7988
imp 7989 89
imp 7968 7990
imp 7991 89
imp 7992 7873
all 7993
spec 7937 168 3715
spec 7994 1 7995
spec 7967 112 7996
mp 6693 7997 3715
mp 7816 7998 3715
mp 434 7943 7999
mp 7730 7745 8000
= 7743 7677
= 7721 1
imp 8003 7740
spec 110 7743 3715
spec 8004 7677 8005
= 1 7682
= 7682 1
* 112 3913
* 127 3913
= 8010 1
* 112 51
+ 8012 8012
+ 4567 4567
= 8014 1
+ 112 8012
+ 127 4567
= 8017 128
spec 53 112 3715
refl 8016
law 8020
subst 8018 8012 112 8019 8021
+ 1 4567
= 8014 8023
refl 8013
law 8025
subst 8024 8012 112 8019 8026
subst 8015 8016 7743 8022 8027
* 127 302
+ 4567 5396
= 8029 8030
* 435 8
+ 5424 4575
= 8032 8033
all 8034
spec 74 112 3715
spec 8035 51 8036
spec 8031 51 8037
subst 8011 8013 7743 8028 8038
= 7682 5396
refl 7677
law 8041
subst 8040 231 3913 3994 8042
subst 8008 8009 7743 8039 8043
subst 8007 7677 7743 8044 8042
mp 8002 8006 8045
mp 7726 8001 8046
mp 7686 7720 8047
subst 7676 7677 127 7681 8048
subst 6777 8 435 7670 8049
mp 6773 3715 8050
intro 8051
gen 8052
mp 6695 6769 8053
intro 8054
dne 8055
mp 2541 3715 8056
intro 8057
gen 8058
mp 6587 6662 8059
intro 8060
dne 8061
mp 132 3715 8062
intro 8063
gen 8064
mp 6552 6554 8065
intro 8066
dne 8067
mp 117 3715 8068
intro 8069
= 1 112
s 1643
+ 8072 1
= 8073 0
imp 8074 89
all 8075
imp 8076 89
imp 8077 1231
= 2 1643
imp 8079 89
all 8080
imp 8081 89
= 1233 6588
= 169 5949
imp 8084 89
all 8085
imp 8086 89
imp 8087 286
all 8088
all 8089
* 7244 5
s 8091
= 902 8092
imp 8093 89
all 8094
imp 8095 89
* 1 8092
+ 8097 435
= 17 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8096 8103
imp 8104 89
imp 8105 89
imp 8090 8106
imp 8107 89
imp 8108 89
imp 247 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 1291
imp 8118 89
imp 8119 89
imp 8083 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8082 8134
imp 8135 89
imp 8078 8136
imp 8137 89
imp 8077 2480
imp 1282 2487
imp 8140 89
imp 8141 89
imp 8117 8142
imp 8143 89
imp 8144 89
imp 8083 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8082 8159
imp 8160 89
imp 8139 8161
imp 8162 89
s 5843
+ 8164 1
= 8165 0
imp 8166 89
all 8167
imp 8168 89
imp 8169 6548
= 2 5843
imp 8171 89
all 8172
imp 8173 89
= 1233 1921
= 169 6609
imp 8176 89
all 8177
imp 8178 89
imp 8179 286
all 8180
all 8181
* 7451 5
s 8183
= 902 8184
imp 8185 89
all 8186
imp 8187 89
* 1 8184
+ 8189 435
= 17 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8188 8195
imp 8196 89
imp 8197 89
imp 8182 8198
imp 8199 89
imp 8200 89
imp 247 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
* 59 590
= 8210 17
imp 8211 89
imp 999 8212
imp 8213 89
imp 8214 89
imp 1282 8215
imp 8216 89
imp 8217 89
imp 8209 8218
imp 8219 89
imp 8220 89
imp 8175 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8174 8235
imp 8236 89
imp 8170 8237
imp 8238 89
imp 8169 191
imp 8209 2270
imp 8241 89
imp 8242 89
imp 8175 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8174 8257
imp 8258 89
imp 8240 8259
imp 8260 89
= 112 1
imp 8261 8262
imp 8239 8263
s 5929
+ 8265 1
= 8266 0
imp 8267 89
all 8268
imp 8269 89
imp 8270 1461
= 2 5929
imp 8272 89
all 8273
imp 8274 89
= 1233 1587
= 169 6716
imp 8277 89
all 8278
imp 8279 89
imp 8280 286
all 8281
all 8282
s 5949
* 8284 5
s 8285
= 902 8286
imp 8287 89
all 8288
imp 8289 89
* 1 8286
+ 8291 435
= 17 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8290 8297
imp 8298 89
imp 8299 89
imp 8283 8300
imp 8301 89
imp 8302 89
imp 247 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 1282 1544
imp 8312 89
imp 8313 89
imp 8311 8314
imp 8315 89
imp 8316 89
imp 8276 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8275 8331
imp 8332 89
imp 8271 8333
imp 8334 89
imp 8270 191
imp 8311 2270
imp 8337 89
imp 8338 89
imp 8276 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8275 8353
imp 8354 89
imp 8336 8355
imp 8356 89
imp 8357 104
imp 8335 8358
all 8359
= 6811 112
imp 8361 89
all 8362
imp 8363 89
imp 8364 1461
= 113 6588
imp 8366 89
all 8367
imp 8368 89
= 1771 1658
imp 6858 1823
imp 8371 89
imp 8372 89
imp 8370 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8369 8387
imp 8388 89
imp 8365 8389
imp 8390 89
imp 8364 191
imp 6858 1848
imp 8393 89
imp 8394 89
imp 8370 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8369 8409
imp 8410 89
imp 8392 8411
imp 8412 89
imp 8413 104
imp 8391 8414
all 8415
all 8416
spec 1874 855 3715
spec 8417 0 8418
spec 8360 17 8419
spec 8264 51 8420
= 8165 5
imp 8422 89
all 8423
imp 8424 89
imp 8425 6548
= 8 5843
imp 8427 89
all 8428
imp 8429 89
= 892 1921
imp 965 8215
imp 8432 89
imp 8433 89
imp 8209 8434
imp 8435 89
imp 8436 89
imp 8431 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8430 8451
imp 8452 89
imp 8426 8453
imp 8454 89
subst 8455 112 0 3715 3715
mp 8163 8421 8456
spec 1312 855 3715
mp 8138 8457 8458
refl 17
law 8460
subst 8071 17 51 8459 8461
= 633 6477
imp 8463 89
all 8464
imp 8465 89
+ 6482 127
= 17 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8466 8472
imp 8473 89
imp 8474 89
imp 6475 8475
imp 8476 89
imp 8477 89
imp 247 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
= 169 1511
imp 8487 89
all 8488
imp 8489 89
imp 8490 2975
all 8491
all 8492
* 6588 5
s 8494
= 736 8495
imp 8496 89
all 8497
imp 8498 89
* 1 8495
+ 8500 112
= 17 8501
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 8499 8506
imp 8507 89
imp 8508 89
imp 8493 8509
imp 8510 89
imp 8511 89
imp 247 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8520 315
imp 3888 315
all 8522
= 302 231
imp 8524 89
all 8525
imp 8526 89
spec 2927 231 3715
spec 306 51 3715
mp 8527 8528 8529
spec 8523 632 8530
spec 8521 5 8531
mp 8486 8532 3715
subst 350 51 17 8462 8533
mp 117 3715 8534
intro 8535
mp 6549 8070 8536
intro 8537
dne 8538
intro 8539
mp 6463 3715 3715
intro 8541
intro 8542
mp 6465 3715 8543
intro 8544
dne 8545
mp 6463 8540 8546
intro 8547
mp 5840 3715 3715
intro 8549
intro 8550
mp 6465 3715 8551
intro 8552
dne 8553
mp 5840 8548 8554
intro 8555
mp 6466 8556 3715
mp 117 3715 8557
intro 8558
gen 8559
mp 6468 6547 8560
intro 8561
dne 8562
intro 8563
intro 8564
gen 8565
gen 8566
gen 8567
intro 8568
gen 8569
mp 6206 6462 8570
mp 2995 6097 8571
intro 8572
imp 2718 315
all 8574
imp 2925 8575
all 8576
imp 2335 315
all 8578
ind 2925
spec 92 51 3715
subst 315 51 1 4315 8581
intro 8582
gen 8583
mp 8579 8580 8584
subst 4514 5 2749 5017 4516
spec 322 1 3715
spec 321 112 8587
imp 4357 315
spec 8589 1 3715
mp 2748 8590 5025
mp 315 8588 8591
mp 430 8592 3715
subst 315 2749 5 8586 8593
mp 311 3715 8594
intro 8595
gen 8596
mp 2755 4424 8597
intro 8598
dne 8599
intro 8600
gen 8601
intro 8602
gen 8603
mp 8577 8585 8604
intro 8605
gen 8606
mp 2928 8573 8607
intro 8608
= 5844 634
imp 8610 89
all 8611
imp 8612 89
imp 8613 6548
= 902 844
imp 8615 89
all 8616
imp 8617 89
= 7045 1043
imp 7108 8215
imp 8620 89
imp 8621 89
imp 5890 8622
imp 8623 89
imp 8624 89
imp 8619 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8618 8639
imp 8640 89
imp 8614 8641
imp 8642 89
imp 8613 191
imp 5890 7217
imp 8645 89
imp 8646 89
imp 8619 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8618 8661
imp 8662 89
imp 8644 8663
imp 8664 89
imp 8665 8262
imp 8643 8666
= 5930 844
imp 8668 89
all 8669
imp 8670 89
imp 8671 1461
= 2156 938
imp 8673 89
all 8674
imp 8675 89
= 7255 1511
imp 7318 1544
imp 8678 89
imp 8679 89
imp 5976 8680
imp 8681 89
imp 8682 89
imp 8677 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8676 8697
imp 8698 89
imp 8672 8699
imp 8700 89
imp 8671 191
imp 5976 7424
imp 8703 89
imp 8704 89
imp 8677 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8676 8719
imp 8720 89
imp 8702 8721
imp 8722 89
imp 8723 104
imp 8701 8724
all 8725
imp 6782 191
imp 6636 1848
imp 8728 89
imp 8729 89
imp 6788 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 6787 8744
imp 8745 89
imp 8727 8746
imp 8747 89
imp 8748 104
imp 6809 8749
all 8750
all 8751
spec 1874 632 3715
spec 8752 369 8753
spec 8726 17 8754
spec 8667 8 8755
mp 2914 8756 3715
imp 2160 2480
imp 2216 2487
imp 8759 89
imp 8760 89
imp 2192 8761
imp 8762 89
imp 8763 89
imp 2168 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 2166 8778
imp 8779 89
imp 8758 8780
imp 8781 89
= 2156 634
imp 8783 89
all 8784
imp 8785 89
imp 8786 191
= 902 583
imp 8788 89
all 8789
imp 8790 89
= 7045 794
imp 2192 7217
imp 8793 89
imp 8794 89
imp 8792 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8791 8809
imp 8810 89
imp 8787 8811
imp 8812 89
= 25 0
imp 8613 8814
* 59 3112
= 8816 17
imp 8817 89
imp 999 8818
imp 8819 89
imp 8820 89
imp 7108 8821
imp 8822 89
imp 8823 89
imp 5890 8824
imp 8825 89
imp 8826 89
imp 8619 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8618 8841
imp 8842 89
imp 8815 8843
imp 8844 89
imp 8813 8845
imp 8782 8846
imp 1101 1461
imp 1147 7390
imp 8849 89
imp 8850 89
imp 1110 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 1108 8865
imp 8866 89
imp 8848 8867
imp 8868 89
= 1097 844
imp 8870 89
all 8871
imp 8872 89
imp 8873 191
= 2156 590
imp 8875 89
all 8876
imp 8877 89
= 7255 894
imp 1147 7424
imp 8880 89
imp 8881 89
imp 8879 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8878 8896
imp 8897 89
imp 8874 8898
imp 8899 89
imp 8671 216
imp 7318 1692
imp 8902 89
imp 8903 89
imp 5976 8904
imp 8905 89
imp 8906 89
imp 8677 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8676 8921
imp 8922 89
imp 8901 8923
imp 8924 89
imp 8900 8925
imp 8869 8926
all 8927
+ 903 1
= 8929 112
imp 8930 89
all 8931
imp 8932 89
imp 8933 1461
= 113 761
imp 8935 89
all 8936
imp 8937 89
= 1771 1035
= 169 6600
imp 8940 89
all 8941
imp 8942 89
imp 8943 286
all 8944
all 8945
* 5855 5
s 8947
= 902 8948
imp 8949 89
all 8950
imp 8951 89
* 1 8948
+ 8953 435
= 17 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 8952 8959
imp 8960 89
imp 8961 89
imp 8946 8962
imp 8963 89
imp 8964 89
imp 247 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 1823
imp 8974 89
imp 8975 89
imp 8939 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8938 8990
imp 8991 89
imp 8934 8992
imp 8993 89
= 8929 369
imp 8995 89
all 8996
imp 8997 89
imp 8998 191
= 736 761
imp 9000 89
all 9001
imp 9002 89
= 1912 1035
imp 8973 1951
imp 9005 89
imp 9006 89
imp 9004 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9003 9021
imp 9022 89
imp 8999 9023
imp 9024 89
imp 6666 216
imp 6636 2010
imp 9027 89
imp 9028 89
imp 6672 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 6671 9043
imp 9044 89
imp 9026 9045
imp 9046 89
imp 9025 9047
imp 8994 9048
all 9049
all 9050
spec 2036 127 3715
spec 9051 112 9052
spec 8928 5 9053
spec 8847 1 9054
mp 1568 9055 3715
mp 1642 9056 3715
mp 1716 8757 9057
intro 9058
intro 9059
intro 9060
gen 9061
gen 9062
gen 9063
gen 9064
gen 9065
mp 2923 8609 9066
intro 9067
= 169 634
imp 9069 89
all 9070
imp 9071 89
imp 9072 2859
all 9073
all 9074
s 369
* 9076 5
s 9077
= 232 9078
imp 9079 89
all 9080
imp 9081 89
* 1 9078
+ 9083 51
= 17 9084
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 9082 9089
imp 9090 89
imp 9091 89
imp 9075 9092
imp 9093 89
imp 9094 89
imp 247 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 2888 9103
all 9104
imp 251 2859
all 9106
all 9107
imp 9108 290
imp 9109 89
imp 9110 89
imp 247 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
ind 2888
spec 2368 51 3715
mp 9119 9120 9121
imp 848 2859
all 9123
all 9124
imp 9125 1357
imp 9126 89
imp 9127 89
imp 247 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 754 2859
all 9137
all 9138
imp 9139 832
imp 9140 89
imp 9141 89
imp 247 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
s 8012
+ 9151 1
= 9152 857
imp 9153 89
all 9154
imp 9155 89
+ 862 8012
= 17 9157
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 9156 9162
imp 9163 89
imp 9164 89
imp 9125 9165
imp 9166 89
imp 9167 89
imp 247 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9150 9176
all 9177
spec 2432 51 3715
spec 9178 1 9179
spec 9177 51 9180
mp 2888 9181 3715
subst 9136 4016 51 4021 9182
intro 9183
gen 9184
mp 9105 9122 9185
mp 2889 9068 9186
intro 9187
imp 2695 89
all 9189
= 8929 127
imp 9191 89
all 9192
imp 9193 89
imp 9194 191
= 128 761
imp 9196 89
all 9197
imp 9198 89
= 1467 1035
imp 8973 2070
imp 9201 89
imp 9202 89
imp 9200 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9199 9217
imp 9218 89
imp 9195 9219
imp 9220 89
imp 9221 2093
imp 9222 89
imp 9223 89
imp 2066 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
spec 2108 112 3715
spec 9235 17 9236
= 2162 17
imp 9238 89
all 9239
imp 9240 89
= 2162 5
imp 9242 89
all 9243
imp 9244 89
imp 108 9245
imp 9241 9246
all 9247
spec 125 17 3715
spec 9248 1 9249
spec 6296 5 9250
imp 2160 6548
imp 2216 8215
imp 9253 89
imp 9254 89
imp 2192 9255
imp 9256 89
imp 9257 89
imp 2168 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 2166 9272
imp 9273 89
imp 9252 9274
imp 9275 89
= 8929 590
imp 9277 89
all 9278
imp 9279 89
imp 9280 191
+ 590 1
= 9282 761
imp 9283 89
all 9284
imp 9285 89
+ 894 112
= 9287 1035
= 633 1122
imp 9289 89
all 9290
imp 9291 89
+ 1127 127
= 17 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 9292 9298
imp 9299 89
imp 9300 89
imp 1118 9301
imp 9302 89
imp 9303 89
imp 247 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 1618
imp 9313 89
imp 9314 89
imp 8973 9315
imp 9316 89
imp 9317 89
imp 9288 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9286 9332
imp 9333 89
imp 9281 9334
imp 9335 89
imp 9336 2093
imp 9337 89
imp 9338 89
imp 1820 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 706
imp 9276 9348
+ 1043 1
= 9350 761
imp 9351 89
all 9352
imp 9353 89
imp 9354 191
+ 761 1
= 9356 794
imp 9357 89
all 9358
imp 9359 89
+ 1035 112
= 9361 1156
= 169 6707
imp 9363 89
all 9364
imp 9365 89
imp 9366 286
all 9367
all 9368
* 5941 5
s 9370
= 902 9371
imp 9372 89
all 9373
imp 9374 89
* 1 9371
+ 9376 435
= 17 9377
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
imp 9375 9382
imp 9383 89
imp 9384 89
imp 9369 9385
imp 9386 89
imp 9387 89
imp 247 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
= 633 8948
imp 9397 89
all 9398
imp 9399 89
+ 8953 127
= 17 9401
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 9400 9406
imp 9407 89
imp 9408 89
imp 8946 9409
imp 9410 89
imp 9411 89
imp 247 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 1618
imp 9421 89
imp 9422 89
imp 9396 9423
imp 9424 89
imp 9425 89
imp 9362 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9360 9440
imp 9441 89
imp 9355 9442
imp 9443 89
imp 9444 2093
imp 9445 89
imp 9446 89
imp 1538 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9455 108
imp 8869 9456
all 9457
+ 1511 1
= 9459 435
imp 9460 89
all 9461
imp 9462 89
imp 9463 191
= 2162 894
imp 9465 89
all 9466
imp 9467 89
= 2167 1119
= 169 7047
imp 9470 89
all 9471
imp 9472 89
imp 9473 286
all 9474
all 9475
* 6601 5
s 9477
= 902 9478
imp 9479 89
all 9480
imp 9481 89
* 1 9478
+ 9483 435
= 17 9484
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
imp 9482 9489
imp 9490 89
imp 9491 89
imp 9476 9492
imp 9493 89
imp 9494 89
imp 247 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 2219
imp 9504 89
imp 9505 89
imp 9469 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 9468 9520
imp 9521 89
imp 9464 9522
imp 9523 89
imp 9524 2093
imp 9525 89
imp 9526 89
imp 965 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 108
imp 8994 9536
all 9537
all 9538
spec 2256 127 3715
spec 9539 112 9540
spec 9458 17 9541
spec 9349 1 9542
mp 2511 9543 3715
mp 2695 9544 3715
mp 121 9251 9545
imp 4346 2055
imp 9547 89
imp 9548 89
imp 247 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9336 2821
imp 9558 89
imp 9559 89
imp 1820 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 4642 5829
imp 9569 89
imp 9570 89
imp 247 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9579 108
imp 9568 9580
imp 9444 2821
imp 9582 89
imp 9583 89
imp 1538 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 4693 108
imp 9592 9593
all 9594
imp 9524 2821
imp 9596 89
imp 9597 89
imp 965 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 5301 108
imp 9606 9607
all 9608
all 9609
spec 2837 127 3715
spec 9610 112 9611
spec 9595 1 9612
spec 9581 5 9613
mp 2695 9614 3715
mp 9557 9615 3715
mp 204 9546 9616
mp 117 3715 9617
intro 9618
gen 9619
mp 9190 9237 9620
intro 9621
dne 9622
intro 9623
intro 9624
gen 9625
gen 9626
gen 9627
gen 9628
mp 2843 9188 9629
intro 9630
imp 6472 286
all 9632
all 9633
imp 9634 8475
imp 9635 89
imp 9636 89
imp 247 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 8813 2821
imp 9646 89
imp 9647 89
imp 9645 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 2811 108
imp 9656 9657
all 9658
all 9659
imp 2836 9660
all 9661
= 902 0
imp 9663 89
all 9664
imp 9665 89
imp 9666 191
= 2 435
imp 9668 89
all 9669
imp 9670 89
= 1233 761
imp 1503 2270
imp 9673 89
imp 9674 89
imp 9672 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9671 9689
imp 9690 89
imp 9667 9691
imp 9692 89
imp 9693 2821
imp 9694 89
imp 9695 89
imp 1282 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 4308 108
imp 9704 9705
all 9706
all 9707
ind 2836
= 17 1
imp 9710 121
spec 110 5 3715
spec 9711 1 9712
imp 5100 1342
spec 2337 17 3715
spec 9714 1 9715
mp 4308 9716 3715
subst 4294 1 51 9717 4314
= 2156 0
imp 9719 89
all 9720
imp 9721 89
imp 9722 191
= 2 583
imp 9724 89
all 9725
imp 9726 89
= 1233 794
imp 2192 2270
imp 9729 89
imp 9730 89
imp 9728 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9727 9745
imp 9746 89
imp 9723 9747
imp 9748 89
imp 9749 2093
imp 9750 89
imp 9751 89
imp 1282 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 1342
spec 2304 17 3715
spec 9761 5 9762
mp 9704 9763 3715
subst 9710 51 1 9718 9764
mp 104 9713 9765
intro 9766
intro 9767
gen 9768
gen 9769
mp 9708 9709 9770
imp 4357 89
all 9772
imp 754 4396
all 9774
all 9775
imp 9776 832
imp 9777 89
imp 9778 89
imp 247 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
spec 2437 112 3715
spec 9790 17 9791
imp 9347 89
all 9793
= 9350 127
imp 9795 89
all 9796
imp 9797 89
imp 9798 191
= 128 794
imp 9800 89
all 9801
imp 9802 89
= 1467 1156
imp 9396 2070
imp 9805 89
imp 9806 89
imp 9804 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 9803 9821
imp 9822 89
imp 9799 9823
imp 9824 89
imp 9825 2093
imp 9826 89
imp 9827 89
imp 2066 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
spec 2108 127 3715
spec 9839 112 9840
imp 1108 2163
= 9282 583
imp 9843 89
all 9844
imp 9845 89
imp 9846 191
imp 9847 89
imp 9842 9848
imp 9849 89
imp 9850 89
all 9851
= 25 761
imp 9853 89
all 9854
imp 9855 89
= 8 590
imp 9856 9857
= 9356 17
imp 9859 89
all 9860
imp 9861 89
imp 9862 191
imp 9863 89
imp 9858 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
spec 2447 435 3715
spec 9869 127 9870
* 5 17
+ 9872 1
= 9873 127
imp 9874 89
all 9875
imp 9876 89
= 2162 9872
imp 9878 89
all 9879
imp 9880 89
* 17 112
= 1104 9882
imp 9883 89
all 9884
imp 9885 89
+ 9882 1
= 9887 5
imp 9888 89
all 9889
imp 9890 89
= 1104 5
imp 9892 89
all 9893
imp 9894 89
imp 9891 9895
imp 9886 9896
= 9282 17
imp 9898 89
all 9899
imp 9900 89
= 9282 5
imp 9902 89
all 9903
imp 9904 89
imp 108 9905
imp 9901 9906
all 9907
spec 125 127 3715
spec 9908 64 9909
spec 9897 112 9910
= 127 64
= 435 1
imp 9913 9895
spec 110 127 3715
spec 9914 64 9915
= 633 3019
imp 9917 89
all 9918
imp 9919 89
+ 3024 127
= 17 9921
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
imp 9920 9926
imp 9927 89
imp 9928 89
imp 3016 9929
imp 9930 89
imp 9931 89
imp 247 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
= 9350 2564
imp 9941 89
all 9942
imp 9943 89
imp 9944 191
+ 2564 1
= 9946 794
imp 9947 89
all 9948
imp 9949 89
+ 1035 51
+ 9951 112
= 9952 1156
+ 6600 51
= 169 9954
imp 9955 89
all 9956
imp 9957 89
imp 9958 286
all 9959
all 9960
s 2607
* 9962 5
s 9963
= 633 9964
imp 9965 89
all 9966
imp 9967 89
* 1 9964
+ 9969 127
= 17 9970
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 9968 9975
imp 9976 89
imp 9977 89
imp 9961 9978
imp 9979 89
imp 9980 89
imp 247 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 1618
imp 9990 89
imp 9991 89
imp 9396 9992
imp 9993 89
imp 9994 89
imp 9953 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 9950 10009
imp 10010 89
imp 9945 10011
imp 10012 89
= 583 59
imp 10014 89
imp 10013 10015
imp 10016 89
imp 10017 89
imp 9940 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
+ 1119 51
= 169 10027
imp 10028 89
all 10029
imp 10030 89
imp 10031 286
all 10032
all 10033
s 9951
* 10035 5
s 10036
= 633 10037
imp 10038 89
all 10039
imp 10040 89
* 1 10037
+ 10042 127
= 17 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10041 10048
imp 10049 89
imp 10050 89
imp 10034 10051
imp 10052 89
imp 10053 89
imp 247 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
= 9459 2604
imp 10063 89
all 10064
imp 10065 89
imp 10066 191
+ 2604 1
= 10068 894
imp 10069 89
all 10070
imp 10071 89
+ 2615 112
= 10073 1119
+ 6707 51
= 169 10075
imp 10076 89
all 10077
imp 10078 89
imp 10079 286
all 10080
all 10081
+ 1111 51
s 10083
* 10084 5
s 10085
= 633 10086
imp 10087 89
all 10088
imp 10089 89
* 1 10086
+ 10091 127
= 17 10092
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 10090 10097
imp 10098 89
imp 10099 89
imp 10082 10100
imp 10101 89
imp 10102 89
imp 247 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 10111 1618
imp 10112 89
imp 10113 89
imp 9503 10114
imp 10115 89
imp 10116 89
imp 10074 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10072 10131
imp 10132 89
imp 10067 10133
imp 10134 89
= 590 59
imp 10136 89
imp 10135 10137
imp 10138 89
imp 10139 89
imp 10062 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
= 7764 590
imp 9286 10149
= 9356 590
imp 10151 89
all 10152
imp 10153 89
imp 10154 1461
imp 10155 89
imp 10150 10156
imp 10157 89
= 9459 794
imp 10159 89
all 10160
imp 10161 89
imp 10162 191
+ 794 1
= 10164 894
imp 10165 89
all 10166
imp 10167 89
+ 1156 112
= 10169 1119
= 633 9371
imp 10171 89
all 10172
imp 10173 89
+ 9376 127
= 17 10175
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
imp 10174 10180
imp 10181 89
imp 10182 89
imp 9369 10183
imp 10184 89
imp 10185 89
imp 247 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 1618
imp 10195 89
imp 10196 89
imp 9503 10197
imp 10198 89
imp 10199 89
imp 10170 10200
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
imp 10211 89
all 10212
imp 10213 89
imp 10168 10214
imp 10215 89
imp 10163 10216
imp 10217 89
imp 10218 2093
imp 10219 89
imp 10220 89
imp 2216 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
= 435 59
imp 10229 10230
imp 10158 10231
imp 10148 10232
+ 1476 1
= 10234 2556
imp 10235 89
all 10236
imp 10237 89
imp 10238 191
+ 2556 1
= 10240 1035
imp 10241 89
all 10242
imp 10243 89
+ 10027 112
= 10245 1148
= 169 7257
imp 10247 89
all 10248
imp 10249 89
imp 10250 286
all 10251
all 10252
* 6708 5
s 10254
= 902 10255
imp 10256 89
all 10257
imp 10258 89
* 1 10255
+ 10260 435
= 17 10261
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
imp 10259 10266
imp 10267 89
imp 10268 89
imp 10253 10269
imp 10270 89
imp 10271 89
imp 247 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
+ 7047 51
= 169 10281
imp 10282 89
all 10283
imp 10284 89
imp 10285 286
all 10286
all 10287
s 9954
* 10289 5
s 10290
= 633 10291
imp 10292 89
all 10293
imp 10294 89
* 1 10291
+ 10296 127
= 17 10297
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
imp 10295 10302
imp 10303 89
imp 10304 89
imp 10288 10305
imp 10306 89
imp 10307 89
imp 247 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 1618
imp 10317 89
imp 10318 89
imp 10280 10319
imp 10320 89
imp 10321 89
imp 10246 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 10244 10336
imp 10337 89
imp 10239 10338
imp 10339 89
= 761 59
imp 10341 89
imp 10340 10342
imp 10343 89
imp 10344 89
imp 2643 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
+ 590 5
= 10354 761
imp 9360 10355
= 10164 761
imp 10357 89
all 10358
imp 10359 89
imp 10360 1461
imp 10361 89
imp 10356 10362
imp 10363 89
= 10234 894
imp 10365 89
all 10366
imp 10367 89
imp 10368 191
+ 894 1
= 10370 1035
imp 10371 89
all 10372
imp 10373 89
+ 1119 112
= 10375 1148
= 633 9478
imp 10377 89
all 10378
imp 10379 89
+ 9483 127
= 17 10381
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 10380 10386
imp 10387 89
imp 10388 89
imp 9476 10389
imp 10390 89
imp 10391 89
imp 247 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 1618
imp 10401 89
imp 10402 89
imp 10280 10403
imp 10404 89
imp 10405 89
imp 10376 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 10374 10420
imp 10421 89
imp 10369 10422
imp 10423 89
imp 10424 2093
imp 10425 89
imp 10426 89
imp 1184 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10435 10014
imp 10364 10436
imp 10353 10437
all 10438
= 169 10083
imp 10440 89
all 10441
imp 10442 89
imp 10443 286
all 10444
all 10445
s 10027
* 10447 5
s 10448
= 633 10449
imp 10450 89
all 10451
imp 10452 89
* 1 10449
+ 10454 127
= 17 10455
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
imp 10453 10460
imp 10461 89
imp 10462 89
imp 10446 10463
imp 10464 89
imp 10465 89
imp 247 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
+ 1157 1
= 10475 9951
imp 10476 89
all 10477
imp 10478 89
imp 10479 191
+ 9951 1
= 10481 1156
imp 10482 89
all 10483
imp 10484 89
+ 2607 112
= 10486 1111
= 169 7463
imp 10488 89
all 10489
imp 10490 89
imp 10491 286
all 10492
all 10493
* 7048 5
s 10495
= 902 10496
imp 10497 89
all 10498
imp 10499 89
* 1 10496
+ 10501 435
= 17 10502
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
imp 10500 10507
imp 10508 89
imp 10509 89
imp 10494 10510
imp 10511 89
imp 10512 89
imp 247 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
+ 7257 51
= 169 10522
imp 10523 89
all 10524
imp 10525 89
imp 10526 286
all 10527
all 10528
s 10075
* 10530 5
s 10531
= 633 10532
imp 10533 89
all 10534
imp 10535 89
* 1 10532
+ 10537 127
= 17 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 10536 10543
imp 10544 89
imp 10545 89
imp 10529 10546
imp 10547 89
imp 10548 89
imp 247 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 1618
imp 10558 89
imp 10559 89
imp 10521 10560
imp 10561 89
imp 10562 89
imp 10487 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10485 10577
imp 10578 89
imp 10480 10579
imp 10580 89
imp 10581 2136
imp 10582 89
imp 10583 89
imp 10474 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
+ 761 5
= 10593 794
imp 10168 10594
= 10370 794
imp 10596 89
all 10597
imp 10598 89
imp 10599 1461
imp 10600 89
imp 10595 10601
imp 10602 89
= 10475 1035
imp 10604 89
all 10605
imp 10606 89
imp 10607 191
+ 1035 1
= 10609 1156
imp 10610 89
all 10611
imp 10612 89
+ 1148 112
= 10614 1111
= 633 10255
imp 10616 89
all 10617
imp 10618 89
+ 10260 127
= 17 10620
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 10619 10625
imp 10626 89
imp 10627 89
imp 10253 10628
imp 10629 89
imp 10630 89
imp 247 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 1618
imp 10640 89
imp 10641 89
imp 10521 10642
imp 10643 89
imp 10644 89
imp 10615 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 10613 10659
imp 10660 89
imp 10608 10661
imp 10662 89
imp 10663 2093
imp 10664 89
imp 10665 89
imp 9312 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10674 2092
imp 10603 10675
imp 10592 10676
all 10677
all 10678
+ 1120 1
= 10680 2593
imp 10681 89
all 10682
imp 10683 89
imp 10684 191
= 2599 1119
imp 10686 89
all 10687
imp 10688 89
= 2605 6600
v n21
= 169 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 286
all 10696
all 10697
* 7258 5
s 10699
= 902 10700
imp 10701 89
all 10702
imp 10703 89
* 1 10700
+ 10705 435
= 17 10706
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 10704 10711
imp 10712 89
imp 10713 89
imp 10698 10714
imp 10715 89
imp 10716 89
imp 247 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
imp 10725 2646
imp 10726 89
imp 10727 89
imp 10690 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10689 10742
imp 10743 89
imp 10685 10744
imp 10745 89
imp 10746 2136
imp 10747 89
imp 10748 89
imp 2592 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
= 128 1035
imp 10758 89
all 10759
imp 10760 89
= 135 894
imp 10761 10762
= 10609 127
imp 10764 89
all 10765
imp 10766 89
imp 10767 1461
imp 10768 89
imp 10763 10769
imp 10770 89
= 10680 583
imp 10772 89
all 10773
imp 10774 89
imp 10775 191
= 1104 1119
imp 10777 89
all 10778
imp 10779 89
= 1109 6600
imp 10725 2113
imp 10782 89
imp 10783 89
imp 10781 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 10780 10798
imp 10799 89
imp 10776 10800
imp 10801 89
imp 10802 2093
imp 10803 89
imp 10804 89
imp 1094 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 10813 2092
imp 10771 10814
imp 10757 10815
all 10816
all 10817
all 10818
spec 2702 583 3715
spec 10819 435 10820
spec 10679 127 10821
spec 10439 1 10822
spec 10233 5 10823
= 9459 112
imp 10825 89
all 10826
imp 10827 89
imp 10828 191
= 113 894
imp 10830 89
all 10831
imp 10832 89
= 1771 1119
imp 9503 1848
imp 10835 89
imp 10836 89
imp 10834 10837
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
imp 10848 89
all 10849
imp 10850 89
imp 10833 10851
imp 10852 89
imp 10829 10853
imp 10854 89
imp 10855 10137
imp 10856 89
imp 10857 89
imp 1437 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
= 844 1
+ 51 435
= 1 2593
+ 1 583
= 1104 10870
spec 15 435 3715
spec 10871 51 10872
refl 5520
law 10874
subst 10869 5520 10868 10873 10875
= 2593 1
= 5150 193
add0 435
law 10879
refl 5110
law 10881
subst 10878 5109 435 10880 10882
addS 435 0
law 10884
subst 10877 5110 634 10883 10885
subst 10869 5520 634 10886 10875
subst 10867 5520 10868 10873 10887
subst 10867 10868 5520 10876 10888
subst 10866 634 5520 10889 3715
mp 10026 10824 10890
mp 9850 10891 3715
mp 9592 10892 3715
mp 9912 9916 10893
mp 9881 9911 10894
+ 5715 1
= 10896 127
imp 10897 89
all 10898
imp 10899 89
= 9873 5715
imp 10901 89
all 10902
imp 10903 89
* 761 127
= 9887 10905
imp 10906 89
all 10907
imp 10908 89
+ 10905 1
= 10910 5
imp 10911 89
all 10912
imp 10913 89
imp 10914 9891
imp 10909 10915
+ 4106 1
= 10917 17
imp 10918 89
all 10919
imp 10920 89
= 10917 5
imp 10922 89
all 10923
imp 10924 89
imp 108 10925
imp 10921 10926
all 10927
* 583 17
spec 125 64 3715
spec 10928 10929 10930
spec 10916 112 10931
imp 9857 89
all 10933
imp 10934 89
* 761 5
= 9887 10936
imp 10937 89
all 10938
imp 10939 89
imp 121 10940
imp 9856 10941
= 113 794
imp 10943 89
all 10944
imp 10945 89
+ 419 1
* 794 5
= 10947 10948
imp 10949 89
all 10950
imp 10951 89
imp 108 10952
imp 10946 10953
all 10954
spec 157 1 3715
spec 156 583 10956
spec 10955 5 10957
spec 10942 17 10958
imp 9286 1105
imp 10154 191
imp 10961 89
imp 10960 10962
imp 10963 89
= 8 761
imp 10965 89
all 10966
imp 10967 89
imp 10964 10968
= 25 794
imp 10970 89
all 10971
imp 10972 89
imp 10973 10965
= 10164 17
imp 10975 89
all 10976
imp 10977 89
imp 10978 191
imp 10979 89
imp 10974 10980
imp 10981 89
= 8 794
imp 10983 89
all 10984
imp 10985 89
imp 10982 10986
all 10987
spec 2706 583 3715
spec 10988 435 10989
spec 10969 1 10990
mp 9850 10991 3715
mp 10935 10959 10992
imp 4669 919
imp 10994 89
imp 10995 89
imp 247 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 10218 2136
imp 11005 89
imp 11006 89
imp 2216 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 1039 4751
all 11016
all 11017
imp 11018 6013
imp 11019 89
imp 11020 89
imp 247 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 121
imp 11015 11030
imp 10424 2821
imp 11032 89
imp 11033 89
imp 1184 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 1507 4893
all 11043
all 11044
= 736 1513
imp 11046 89
all 11047
imp 11048 89
+ 1518 112
= 17 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11049 11055
imp 11056 89
imp 11057 89
imp 11045 11058
imp 11059 89
imp 11060 89
imp 247 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 11069 108
imp 11042 11070
all 11071
spec 11072 5 3715
spec 11031 17 11073
mp 9592 11074 3715
mp 11004 11075 3715
mp 446 10993 11076
mp 10904 10932 11077
= 10929 112
= 5715 1
imp 11080 10914
spec 110 10929 3715
spec 11081 112 11082
= 1 127
= 127 1
* 17 583
= 1 5715
* 590 1
= 11088 5302
spec 66 583 3715
spec 11089 17 11090
refl 10929
law 11092
subst 11087 10929 11086 11091 11093
imp 8490 4482
all 11095
all 11096
= 2156 8495
imp 11098 89
all 11099
imp 11100 89
+ 8500 583
= 17 11102
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 11101 11107
imp 11108 89
imp 11109 89
imp 11097 11110
imp 11111 89
imp 11112 89
imp 247 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
= 2156 1045
imp 11122 89
all 11123
imp 11124 89
+ 1050 583
= 17 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11125 11131
imp 11132 89
imp 11133 89
imp 11018 11134
imp 11135 89
imp 11136 89
imp 247 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 1917 4751
all 11146
all 11147
= 736 1923
imp 11149 89
all 11150
imp 11151 89
+ 1928 112
= 17 11153
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
imp 11152 11158
imp 11159 89
imp 11160 89
imp 11148 11161
imp 11162 89
imp 11163 89
imp 247 11164
imp 11165 89
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
* 112 590
= 1 11173
imp 11172 11174
imp 11145 11175
imp 11045 1527
imp 11177 89
imp 11178 89
imp 247 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 1583 4893
all 11188
all 11189
= 736 1589
imp 11191 89
all 11192
imp 11193 89
+ 1594 112
= 17 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11194 11200
imp 11201 89
imp 11202 89
imp 11190 11203
imp 11204 89
imp 11205 89
imp 247 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
= 1 2719
imp 11214 11215
imp 11187 11216
all 11217
imp 1372 4965
all 11219
all 11220
imp 11221 1426
imp 11222 89
imp 11223 89
imp 247 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 2781 4965
all 11233
all 11234
imp 11235 2800
imp 11236 89
imp 11237 89
imp 247 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
= 1 3071
imp 11246 11247
imp 11232 11248
all 11249
all 11250
spec 2818 583 3715
spec 11251 435 11252
spec 11218 17 11253
spec 11176 112 11254
mp 11004 11255 3715
mp 11121 11256 3715
subst 11085 11086 10929 11094 11257
refl 112
law 11259
subst 11084 112 10929 11258 11260
mp 11079 11083 11261
mp 10900 11078 11262
mp 9877 10895 11263
mp 2541 3715 11264
intro 11265
gen 11266
mp 9852 9871 11267
intro 11268
dne 11269
mp 132 3715 11270
intro 11271
gen 11272
mp 9794 9841 11273
intro 11274
dne 11275
mp 117 3715 11276
intro 11277
gen 11278
mp 9773 9792 11279
intro 11280
dne 11281
intro 11282
intro 11283
gen 11284
gen 11285
intro 11286
gen 11287
mp 9662 9771 11288
gen 11289
mp 2838 9631 11290
intro 11291
* 127 583
s 11293
+ 11294 1
= 11295 2786
imp 11296 89
all 11297
imp 11298 89
+ 2791 11293
= 17 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11299 11305
imp 11306 89
imp 11307 89
imp 2784 11308
imp 11309 89
imp 11310 89
imp 247 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 6169 3086
all 11320
all 11321
= 633 6174
imp 11323 89
all 11324
imp 11325 89
+ 6179 127
= 17 11327
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 11326 11332
imp 11333 89
imp 11334 89
imp 11322 11335
imp 11336 89
imp 11337 89
imp 247 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11322 6188
imp 11347 89
imp 11348 89
imp 247 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 11357 104
imp 11346 11358
imp 6472 4396
all 11360
all 11361
imp 11362 8475
imp 11363 89
imp 11364 89
imp 247 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11362 6491
imp 11374 89
imp 11375 89
imp 247 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 104
imp 11373 11385
all 11386
imp 1372 4482
all 11388
all 11389
imp 11390 1426
imp 11391 89
imp 11392 89
imp 247 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11390 1391
imp 11402 89
imp 11403 89
imp 247 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11412 104
imp 11401 11413
all 11414
all 11415
spec 2776 112 3715
spec 11416 168 11417
spec 11387 1 11418
spec 11359 2812 11419
mp 2811 11420 3715
s 11173
+ 11422 1
= 11423 6174
imp 11424 89
all 11425
imp 11426 89
+ 6179 11173
= 17 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11427 11433
imp 11434 89
imp 11435 89
imp 11322 11436
imp 11437 89
imp 11438 89
imp 247 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 4357 11447
imp 848 4396
all 11449
all 11450
* 112 761
s 11452
+ 11453 1
= 11454 857
imp 11455 89
all 11456
imp 11457 89
+ 862 11452
= 17 11459
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
imp 11458 11464
imp 11465 89
imp 11466 89
imp 11451 11467
imp 11468 89
imp 11469 89
imp 247 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 9787 11478
all 11479
spec 2432 112 3715
spec 11480 17 11481
spec 11448 5 11482
mp 2771 11483 3715
mp 11319 11421 11484
intro 11485
intro 11486
gen 11487
gen 11488
gen 11489
gen 11490
mp 2819 11292 11491
intro 11492
= 633 2786
imp 11494 89
all 11495
imp 11496 89
+ 2791 127
= 17 11498
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
imp 11497 11503
imp 11504 89
imp 11505 89
imp 2784 11506
imp 11507 89
imp 11508 89
imp 247 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
imp 2811 104
imp 11517 11518
all 11519
all 11520
imp 2775 11521
all 11522
imp 4297 1271
imp 11524 89
imp 11525 89
imp 247 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 4308 104
imp 11534 11535
all 11536
all 11537
ind 2775
spec 9714 5 9715
mp 11534 11540 3715
subst 9710 51 1 9718 11541
intro 11542
intro 11543
gen 11544
gen 11545
mp 11538 11539 11546
= 17 4358
imp 11548 89
imp 4357 11549
imp 11550 89
imp 11551 89
all 11552
imp 9579 4413
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11357 11558
imp 11451 1357
imp 11560 89
imp 11561 89
imp 247 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11412 5267
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 11570 11575
all 11576
spec 2759 112 3715
spec 11577 17 11578
spec 11559 5 11579
mp 11517 11580 3715
= 17 4411
imp 11582 89
imp 9579 11583
imp 11584 89
imp 11585 89
all 11586
imp 4693 5267
imp 11588 89
imp 11589 89
all 11590
imp 11591 89
imp 11384 11592
spec 5311 112 5312
spec 11593 5 11594
mp 11346 11595 3715
= 112 17
= 11086 1
mp 11582 3715 3715
intro 11599
intro 11600
mp 11584 3715 11601
intro 11602
dne 11603
subst 8071 17 4411 11604 8461
= 11086 5265
imp 4642 954
imp 11607 89
imp 11608 89
imp 247 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 4693 9710
imp 11004 11618
imp 11018 1809
imp 11620 89
imp 11621 89
imp 247 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 11029 104
imp 11630 11631
all 11632
spec 11633 5 3715
spec 11619 1 11634
= 112 2339
imp 11636 89
imp 11617 11637
mp 11617 3715 3715
intro 11639
intro 11640
mp 11638 3715 11641
intro 11642
dne 11643
mp 11617 11635 11644
mp 9579 3715 3715
intro 11646
intro 11647
mp 11584 3715 11648
intro 11649
dne 11650
mp 9579 11645 11651
refl 2339
law 11653
subst 11606 5 1 11652 11654
subst 11598 4411 17 11605 11655
mp 11636 3715 3715
intro 11657
intro 11658
mp 11638 3715 11659
intro 11660
dne 11661
subst 11085 2339 17 11656 11662
mp 11597 3715 11663
intro 11664
gen 11665
mp 11587 11596 11666
intro 11667
dne 11668
mp 37 3715 11669
intro 11670
gen 11671
mp 11553 11581 11672
intro 11673
dne 11674
intro 11675
intro 11676
gen 11677
gen 11678
intro 11679
gen 11680
mp 11523 11547 11681
gen 11682
mp 2777 11493 11683
intro 11684
imp 11553 89
= 112 4411
imp 11687 89
imp 9579 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
* 634 17
s 11694
= 7 11695
imp 11696 89
all 11697
imp 11698 89
* 1 11695
+ 11700 5
= 112 11701
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
imp 11699 11706
imp 11707 89
imp 11708 89
all 11709
= 435 259
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
imp 257 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
all 11720
spec 406 5 3715
spec 11721 1 11722
spec 404 112 11723
= 127 5265
imp 11725 89
imp 4693 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
spec 11729 1 3715
= 127 240
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 238 11737
imp 11738 89
= 583 259
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
imp 257 11744
imp 11745 89
= 583 3078
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
imp 3077 11751
imp 11752 89
imp 11746 11753
imp 969 11754
all 11755
all 11756
= 169 974
imp 11758 89
all 11759
imp 11760 89
+ 979 17
= 127 11762
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
imp 11761 11767
imp 11768 89
imp 11769 89
imp 11757 11770
imp 11771 89
imp 11772 89
imp 11739 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
spec 9577 17 3715
* 51 17
s 11780
= 232 11781
imp 11782 89
all 11783
imp 11784 89
* 1 11781
+ 11786 51
= 112 11787
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
imp 11785 11792
imp 11793 89
* 270 127
s 11795
= 2721 11796
imp 11797 89
all 11798
imp 11799 89
* 1 11796
+ 11801 2719
= 435 11802
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
imp 11800 11807
imp 11808 89
imp 818 11809
imp 1372 11810
all 11811
all 11812
imp 11813 11709
imp 11814 89
imp 11815 89
imp 11794 11816
imp 11817 89
spec 11776 5 3715
mp 11794 3715 3715
= 7 455
imp 11821 89
all 11822
imp 11823 89
* 1 455
+ 11825 5
= 583 11826
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 11824 11831
imp 11832 89
* 9076 435
s 11834
= 3073 11835
imp 11836 89
all 11837
imp 11838 89
* 1 11835
+ 11840 3071
= 583 11841
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
imp 11839 11846
imp 11847 89
imp 11833 11848
imp 6671 11849
* 270 583
s 11851
= 4383 11852
imp 11853 89
all 11854
imp 11855 89
* 1 11852
+ 11857 4381
= 590 11858
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
imp 11856 11863
imp 11864 89
imp 599 11865
imp 6472 11866
all 11867
spec 11868 5 3715
spec 11850 1 11869
= 9282 938
imp 11871 89
all 11872
imp 11873 89
= 9356 5
imp 11875 89
all 11876
imp 11877 89
= 736 5
imp 11879 89
all 11880
imp 11881 89
imp 11878 11882
imp 9003 11883
= 633 17
imp 11885 89
all 11886
imp 11887 89
= 633 5
imp 11889 89
all 11890
imp 11891 89
imp 108 11892
imp 11888 11893
all 11894
spec 125 6 3715
spec 11895 583 11896
spec 11884 844 11897
mp 1372 11898 3715
spec 102 583 3715
mp 11874 11899 11900
mp 2781 11870 11901
mp 818 11902 3715
intro 11903
intro 11904
gen 11905
gen 11906
mp 11813 3715 11907
mp 11708 11908 3715
intro 11909
mp 11815 11820 11910
intro 11911
mp 11818 11819 11912
intro 11913
mp 11778 11779 11914
intro 11915
mp 9579 3715 11916
* 1643 17
s 11918
= 2308 11919
imp 11920 89
all 11921
imp 11922 89
* 1 11919
+ 11924 2306
= 112 11925
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
imp 11923 11930
imp 11931 89
= 633 11919
imp 11933 89
all 11934
imp 11935 89
+ 11924 127
= 112 11937
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
imp 11936 11942
imp 11943 89
* 5843 112
s 11945
= 902 11946
imp 11947 89
all 11948
imp 11949 89
* 1 11946
+ 11951 435
= 127 11952
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 11950 11957
imp 11958 89
= 7 11946
imp 11960 89
all 11961
imp 11962 89
+ 11951 5
= 127 11964
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 11963 11969
imp 11970 89
imp 11971 11085
imp 11959 11972
* 5929 127
s 11974
= 169 11975
imp 11976 89
all 11977
imp 11978 89
* 1 11975
+ 11980 17
= 435 11981
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
imp 11979 11986
imp 11987 89
= 7 11975
imp 11989 89
all 11990
imp 11991 89
+ 11980 5
= 435 11993
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
imp 11992 11998
imp 11999 89
imp 12000 104
imp 11988 12001
all 12002
= 169 455
imp 12004 89
all 12005
imp 12006 89
+ 11825 17
= 583 12008
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
imp 12007 12013
imp 12014 89
imp 11833 104
imp 12015 12016
all 12017
all 12018
= 590 533
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
imp 531 12024
imp 12025 89
= 590 688
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 687 12031
imp 12032 89
imp 12033 104
imp 12026 12034
all 12035
all 12036
all 12037
spec 701 17 3715
spec 12038 5 12039
spec 12019 632 12040
spec 12003 112 12041
spec 11973 4411 12042
mp 11944 12043 3715
= 902 634
imp 12045 89
all 12046
imp 12047 89
= 2156 844
imp 12049 89
all 12050
imp 12051 89
* 844 112
s 12053
= 7 12054
imp 12055 89
all 12056
imp 12057 89
* 1 12054
+ 12059 5
= 127 12060
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
imp 12058 12065
imp 12066 89
= 2372 11946
imp 12068 89
all 12069
imp 12070 89
+ 11951 2370
= 127 12072
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
imp 12071 12077
imp 12078 89
imp 12067 12079
imp 12052 12080
imp 2781 11810
all 12082
spec 12083 127 3715
spec 12081 1 12084
spec 92 632 3715
mp 12048 12085 12086
mp 11708 12087 3715
mp 11932 12044 12088
mp 11687 11917 12089
intro 12090
mp 11690 11732 12091
intro 12092
mp 11731 3715 12093
intro 12094
gen 12095
mp 11710 11724 12096
intro 12097
dne 12098
intro 12099
mp 1356 3715 3715
intro 12101
intro 12102
mp 2708 3715 12103
intro 12104
dne 12105
mp 1356 12100 12106
intro 12107
mp 2402 3715 3715
intro 12109
intro 12110
mp 2708 3715 12111
intro 12112
dne 12113
mp 2402 12108 12114
intro 12115
mp 2709 3715 3715
intro 12117
intro 12118
mp 2711 3715 12119
intro 12120
dne 12121
mp 2709 12116 12122
intro 12123
mp 247 3715 3715
intro 12125
intro 12126
mp 2711 3715 12127
intro 12128
dne 12129
mp 247 12124 12130
intro 12131
mp 2712 12132 3715
mp 11693 3715 12133
intro 12134
gen 12135
mp 2714 3715 12136
intro 12137
dne 12138
mp 11686 3715 12139
intro 12140
gen 12141
mp 2717 3715 12142
intro 12143
dne 12144
intro 12145
gen 12146
gen 12147
gen 12148
mp 2760 11685 12149
intro 12150
imp 117 89
= 13 17
spec 348 5 3715
+ 5 17
= 12155 1
mp 2439 3715 3715
intro 12157
intro 12158
mp 2442 3715 12159
intro 12160
dne 12161
imp 706 89
imp 12163 434
spec 206 17 3715
spec 12164 5 12165
mp 12152 12166 3715
mp 446 12162 12167
spec 15 1 3715
spec 14 5 12169
subst 12156 8 17 12168 12170
mp 12153 12154 12171
intro 12172
mp 350 3715 12173
intro 12174
mp 2440 3715 3715
intro 12176
intro 12177
mp 2442 3715 12178
intro 12179
dne 12180
mp 117 12181 3715
subst 4294 1 0 12182 4314
spec 97 17 3715
subst 434 0 1 12183 12184
mp 350 3715 12185
intro 12186
mp 12152 12175 12187
intro 12188
dne 12189
intro 12190
gen 12191
gen 12192
gen 12193
mp 2707 12151 12194
intro 12195
imp 937 5829
imp 12197 89
imp 12198 89
imp 247 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
all 12208
spec 888 112 3715
= 112 69
imp 2134 89
all 12212
= 8929 17
imp 12214 89
all 12215
imp 12216 89
imp 12217 191
= 1033 1035
imp 8973 1735
imp 12220 89
imp 12221 89
imp 12219 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 9856 12236
imp 12237 89
imp 12218 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
spec 2041 435 3715
spec 12243 127 12244
= 127 419
= 8929 3008
imp 12247 89
all 12248
imp 12249 89
imp 12250 191
+ 3008 1
= 12252 761
imp 12253 89
all 12254
imp 12255 89
+ 2556 112
= 12257 1035
imp 10474 1618
imp 12259 89
imp 12260 89
imp 8973 12261
imp 12262 89
imp 12263 89
imp 12258 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12256 12278
imp 12279 89
imp 12251 12280
imp 12281 89
imp 12282 89
all 12283
= 9350 17
imp 12285 89
all 12286
imp 12287 89
imp 12288 191
= 1033 1156
imp 9396 1735
imp 12291 89
imp 12292 89
imp 12290 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
imp 10973 12307
imp 12308 89
imp 12289 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
spec 2041 583 3715
spec 12314 5520 12315
= 435 4703
= 583 1
* 844 17
* 12319 1
* 938 112
* 12321 5
= 12322 1
* 1 844
* 17 12324
* 5 938
* 112 12326
= 12327 1
* 17 5406
* 435 127
= 1 12330
* 17 435
* 112 12332
= 4575 12333
imp 9280 1461
imp 9312 1544
imp 12336 89
imp 12337 89
imp 8973 12338
imp 12339 89
imp 12340 89
imp 9288 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 9286 12355
imp 12356 89
imp 12335 12357
imp 12358 89
imp 10230 89
imp 10218 12360
imp 12361 89
imp 12362 89
imp 2216 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 10424 10015
imp 12372 89
imp 12373 89
imp 1184 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 1510 7805
imp 12383 89
imp 12384 89
imp 247 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
= 127 324
imp 9444 12394
imp 12393 12395
imp 12382 12396
imp 10663 10137
imp 12398 89
imp 12399 89
imp 9312 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 10218 10230
imp 2216 12409
imp 12408 12410
all 12411
= 10680 1156
imp 12413 89
all 12414
imp 12415 89
imp 12416 191
+ 1156 1
= 12418 1119
imp 12419 89
all 12420
imp 12421 89
+ 1111 112
= 12423 6600
= 633 10496
imp 12425 89
all 12426
imp 12427 89
+ 10501 127
= 17 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
imp 12428 12434
imp 12435 89
imp 12436 89
imp 10494 12437
imp 12438 89
imp 12439 89
imp 247 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
imp 12448 1618
imp 12449 89
imp 12450 89
imp 10725 12451
imp 12452 89
imp 12453 89
imp 12424 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12422 12468
imp 12469 89
imp 12417 12470
imp 12471 89
imp 12472 2136
imp 12473 89
imp 12474 89
imp 9420 12475
imp 12476 89
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 10424 2092
imp 1184 12484
imp 12483 12485
all 12486
all 12487
+ 5855 1
= 12489 583
imp 12490 89
all 12491
imp 12492 89
imp 12493 191
= 1104 1148
imp 12495 89
all 12496
imp 12497 89
= 1109 6707
v n22
= 169 12500
imp 12501 89
all 12502
imp 12503 89
imp 12504 286
all 12505
all 12506
* 7464 5
s 12508
= 902 12509
imp 12510 89
all 12511
imp 12512 89
* 1 12509
+ 12514 435
= 17 12515
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 12513 12520
imp 12521 89
imp 12522 89
imp 12507 12523
imp 12524 89
imp 12525 89
imp 247 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12534 2113
imp 12535 89
imp 12536 89
imp 12499 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 12498 12551
imp 12552 89
imp 12494 12553
imp 12554 89
imp 12555 2136
imp 12556 89
imp 12557 89
imp 1094 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
= 10475 127
imp 12567 89
all 12568
imp 12569 89
imp 12570 191
= 128 1156
imp 12572 89
all 12573
imp 12574 89
= 1467 1111
imp 10521 2070
imp 12577 89
imp 12578 89
imp 12576 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 12575 12593
imp 12594 89
imp 12571 12595
imp 12596 89
imp 12597 2092
imp 2066 12598
imp 12566 12599
all 12600
all 12601
all 12602
spec 2154 590 3715
spec 12603 583 12604
spec 12488 112 12605
spec 12412 17 12606
spec 12397 5 12607
mp 12371 12608 3715
mp 1070 12609 3715
mp 12359 12610 3715
subst 11084 112 69 12611 11260
* 435 419
= 12613 1
* 5 4552
= 1 12333
= 12333 1
* 9872 127
* 9882 1
* 17 324
= 12619 12620
* 148 1
* 112 59
= 12622 12623
all 12624
spec 86 5 3715
spec 12625 17 12626
spec 12621 127 12627
* 69 127
* 419 435
= 12630 4411
= 324 2749
spec 66 17 3715
spec 12632 5 12633
refl 12629
law 12635
subst 12631 69 9872 12634 12636
= 1 12630
* 419 1
* 112 70
= 12639 12640
all 5423
spec 86 17 3715
spec 12642 5 12643
spec 12641 127 12644
subst 12638 12629 12329 12645 12636
subst 12617 12629 12618 12637 12646
subst 12617 12618 12615 12628 12647
refl 12329
law 12649
subst 12616 12329 12615 12648 12650
* 127 9872
* 435 9882
= 12653 1
* 5 146
* 17 3109
= 12656 70
refl 12655
law 12658
subst 12657 146 4552 4578 12659
* 5406 17
* 12332 1
* 17 4575
= 12662 12663
spec 12625 127 12626
spec 12664 17 12665
* 5391 17
* 435 17
* 12668 112
= 12669 2749
spec 4576 5 4577
refl 12667
law 12672
subst 12670 5391 5406 12671 12673
= 1 12669
* 12668 1
* 435 70
= 12676 12677
* 4593 1
* 583 59
= 12679 12680
all 12681
spec 86 127 3715
spec 12682 5 12683
spec 12678 17 12684
subst 12675 12667 12652 12685 12673
subst 12654 12667 12661 12674 12686
subst 12654 12661 12655 12666 12687
subst 12654 12655 12615 12660 12688
= 12613 4575
* 127 69
refl 12691
law 12692
subst 12690 69 9872 12634 12693
subst 12614 12652 12615 12689 12694
subst 12614 12615 12329 12651 12695
subst 12334 69 112 12612 12696
refl 4703
law 12698
subst 12331 4703 12329 12697 12699
= 12327 324
= 3112 590
imp 9286 12702
imp 10154 1102
imp 12704 89
imp 12703 12705
imp 12706 89
= 8929 938
imp 12708 89
all 12709
imp 12710 89
imp 12711 191
= 1097 761
imp 12713 89
all 12714
imp 12715 89
+ 1511 112
= 12717 1035
= 633 5951
imp 12719 89
all 12720
imp 12721 89
+ 5956 127
= 17 12723
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
imp 12722 12728
imp 12729 89
imp 12730 89
imp 5948 12731
imp 12732 89
imp 12733 89
imp 247 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 12742 1618
imp 12743 89
imp 12744 89
imp 8973 12745
imp 12746 89
imp 12747 89
imp 12718 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
imp 12716 12762
imp 12763 89
imp 12712 12764
imp 12765 89
imp 9354 2480
imp 9420 2487
imp 12768 89
imp 12769 89
imp 9396 12770
imp 12771 89
imp 12772 89
imp 9362 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
imp 9360 12787
imp 12788 89
imp 12767 12789
imp 12790 89
= 9350 903
imp 12792 89
all 12793
imp 12794 89
imp 12795 1461
= 8929 794
imp 12797 89
all 12798
imp 12799 89
+ 1476 112
= 12801 1156
= 633 6611
imp 12803 89
all 12804
imp 12805 89
+ 6616 127
= 17 12807
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
imp 12806 12812
imp 12813 89
imp 12814 89
imp 6608 12815
imp 12816 89
imp 12817 89
imp 247 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 12826 1544
imp 12827 89
imp 12828 89
imp 9396 12829
imp 12830 89
imp 12831 89
imp 12802 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12800 12846
imp 12847 89
imp 12796 12848
imp 12849 89
imp 9360 9283
imp 10360 191
imp 12852 89
imp 12851 12853
imp 12854 89
= 12326 70
imp 12855 12856
imp 12850 12857
imp 12791 12858
imp 10162 6548
imp 10194 8215
imp 12861 89
imp 12862 89
imp 9503 12863
imp 12864 89
imp 12865 89
imp 10170 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 10168 12880
imp 12881 89
imp 12860 12882
imp 12883 89
= 9459 1043
imp 12885 89
all 12886
imp 12887 89
imp 12888 1461
= 9350 894
imp 12890 89
all 12891
imp 12892 89
+ 1157 112
= 12894 1119
= 633 6718
imp 12896 89
all 12897
imp 12898 89
+ 6723 127
= 17 12900
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
imp 12899 12905
imp 12906 89
imp 12907 89
imp 6715 12908
imp 12909 89
imp 12910 89
imp 247 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 12919 1544
imp 12920 89
imp 12921 89
imp 9503 12922
imp 12923 89
imp 12924 89
imp 12895 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
imp 12893 12939
imp 12940 89
imp 12889 12941
imp 12942 89
imp 10168 9357
imp 10599 191
imp 12945 89
imp 12944 12946
imp 12947 89
* 5 903
= 12949 324
imp 12948 12950
imp 12943 12951
imp 12884 12952
all 12953
imp 10368 2480
imp 10400 2487
imp 12956 89
imp 12957 89
imp 10280 12958
imp 12959 89
imp 12960 89
imp 10376 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 10374 12975
imp 12976 89
imp 12955 12977
imp 12978 89
= 10234 1511
imp 12980 89
all 12981
imp 12982 89
imp 12983 1461
= 9459 1035
imp 12985 89
all 12986
imp 12987 89
+ 1120 112
= 12989 1148
= 633 7158
imp 12991 89
all 12992
imp 12993 89
+ 7163 127
= 17 12995
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
imp 12994 13000
imp 13001 89
imp 13002 89
imp 7156 13003
imp 13004 89
imp 13005 89
imp 247 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 13014 1544
imp 13015 89
imp 13016 89
imp 10280 13017
imp 13018 89
imp 13019 89
imp 12990 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 12988 13034
imp 13035 89
imp 12984 13036
imp 13037 89
imp 10374 10165
= 10609 894
imp 13040 89
all 13041
imp 13042 89
imp 13043 191
imp 13044 89
imp 13039 13045
imp 13046 89
* 5 1043
= 13048 70
imp 13047 13049
imp 13038 13050
imp 12979 13051
all 13052
all 13053
imp 12570 2480
imp 10521 2490
imp 13056 89
imp 13057 89
imp 12576 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
imp 12575 13072
imp 13073 89
imp 13055 13074
imp 13075 89
= 10475 632
imp 13077 89
all 13078
imp 13079 89
imp 13080 1461
= 633 1156
imp 13082 89
all 13083
imp 13084 89
= 1578 1111
imp 10521 2515
imp 13087 89
imp 13088 89
imp 13086 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 13085 13103
imp 13104 89
imp 13081 13105
imp 13106 89
= 113 1035
imp 12575 13108
= 12418 127
imp 13110 89
all 13111
imp 13112 89
imp 13113 191
imp 13114 89
imp 13109 13115
imp 13116 89
imp 13117 2547
imp 13107 13118
imp 13076 13119
all 13120
all 13121
all 13122
spec 2554 590 3715
spec 13123 583 13124
spec 13054 5 13125
spec 12954 1 13126
spec 12859 127 13127
mp 12359 13128 3715
= 9350 5
imp 13130 89
all 13131
imp 13132 89
imp 13133 1461
= 892 1156
imp 965 1544
imp 13136 89
imp 13137 89
imp 9396 13138
imp 13139 89
imp 13140 89
imp 13135 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 10986 13155
imp 13156 89
imp 13134 13157
imp 13158 89
= 3008 1
+ 51 583
= 1 938
= 938 1
+ 1 590
= 9282 13164
spec 15 583 3715
spec 13165 51 13166
= 1 3008
s 5101
= 13169 193
add0 583
law 13171
refl 5150
law 13173
subst 13170 5149 583 13172 13174
addS 583 0
law 13176
subst 13160 5150 844 13175 13177
refl 2593
law 13179
subst 13168 2593 844 13178 13180
subst 13163 2593 13161 13167 13181
refl 844
law 13183
subst 13162 844 13161 13182 13184
subst 13160 13161 844 13185 13167
subst 13159 2593 844 13186 3715
mp 12766 13129 13187
mp 12707 13188 3715
refl 12325
law 13190
subst 12701 12324 5406 13189 13191
subst 12328 12329 4703 12700 13192
* 1 17
* 1 11086
+ 13194 13195
= 1 12327
+ 1 5265
* 17 13198
+ 5 2370
* 112 13200
= 13201 1
* 17 5265
+ 70 13203
* 112 2370
+ 148 13205
= 13206 1
+ 13194 13203
+ 2812 13205
+ 2812 1
= 13209 13210
= 13205 1
* 13194 583
* 2812 1
* 5 324
= 13214 13215
spec 85 17 5410
spec 13216 583 13217
* 70 583
* 148 590
= 13220 5302
spec 12632 1 12633
refl 13219
law 13223
subst 13221 70 13194 13222 13224
= 1 13220
spec 12642 1 12643
spec 12624 583 13227
subst 13226 13219 13203 13228 13224
subst 13212 13219 13213 13225 13229
subst 13212 13213 13195 13218 13230
refl 13208
law 13232
subst 13211 13203 13195 13231 13233
+ 1 13205
= 13206 13235
refl 13204
law 13237
subst 13236 70 13194 13222 13238
subst 13207 13208 13196 13234 13239
* 112 8
+ 148 324
= 13241 13242
* 127 8
+ 5391 5396
= 13244 13245
all 13246
spec 74 17 3715
spec 13247 1 13248
spec 13243 5265 13249
subst 13202 13204 13196 13240 13250
= 12326 1
* 1 13161
+ 51 590
* 5 13254
= 13255 1
+ 52 5265
+ 2844 2370
+ 1 2370
= 13258 13259
spec 53 1 3715
refl 13257
law 13262
subst 13260 52 1 13261 13263
* 5 302
+ 2844 59
= 13265 13266
spec 74 1 3715
spec 73 51 13268
spec 13267 583 13269
subst 13256 13257 13198 13264 13270
= 12326 59
refl 12324
law 13273
subst 13272 844 13161 13182 13274
subst 13252 13253 13198 13271 13275
subst 12701 12324 13198 13276 13191
subst 12328 13199 13196 13251 13277
subst 13197 12325 13196 13278 13191
+ 17 11086
* 13280 1
+ 112 11173
* 13282 5
= 13283 1
* 11086 1
+ 70 13285
* 11173 5
+ 148 13287
= 13288 1
+ 13194 13285
+ 2812 13287
= 13291 13210
= 13287 1
* 17 4594
* 590 5
* 112 13295
= 13296 324
spec 11089 1 11090
refl 13294
law 13299
subst 13297 4594 5265 13298 13300
* 11173 1
* 112 11088
= 13302 13303
spec 12642 583 12643
spec 13304 1 13305
subst 13293 13294 13203 13301 13306
subst 13293 13203 13195 13231 13307
refl 13290
law 13309
subst 13292 13285 13195 13308 13310
+ 1 13287
= 13288 13312
refl 13286
law 13314
subst 13313 70 13194 13222 13315
subst 13289 13290 13196 13311 13316
* 13282 1
+ 324 13302
= 13318 13319
* 5530 1
+ 5396 59
= 13321 13322
all 13323
spec 80 17 3715
spec 13324 11086 13325
spec 13320 1 13326
subst 13284 13286 13196 13317 13327
= 12322 64
= 12321 1
* 13161 17
* 13254 112
= 13332 1
+ 11780 10929
* 51 112
+ 13335 5715
= 13336 1
+ 17 10929
+ 112 5715
= 13339 113
refl 13338
law 13341
subst 13340 10929 11086 11091 13342
+ 1 5715
= 13336 13344
spec 56 17 3715
refl 13334
law 13347
subst 13345 11780 17 13346 13348
subst 13337 13338 13280 13343 13349
* 13254 1
+ 55 11088
= 13351 13352
spec 4057 583 4058
spec 13353 17 13354
subst 13333 13334 13280 13350 13355
= 12321 2749
refl 12319
law 13358
subst 13357 844 13161 13182 13359
subst 13330 13331 13280 13356 13360
refl 12320
law 13362
subst 13329 12319 13280 13361 13363
subst 12323 13281 13196 13328 13364
subst 12323 13196 12325 13279 13365
subst 12323 12325 4703 13193 13366
= 169 9951
imp 13368 89
all 13369
imp 13370 89
imp 13371 286
all 13372
all 13373
* 1043 435
s 13375
+ 13376 1
s 2604
* 13378 5
s 13379
= 13377 13380
imp 13381 89
all 13382
imp 13383 89
* 1 13380
+ 13385 13375
= 17 13386
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
imp 13384 13391
imp 13392 89
imp 13393 89
imp 13374 13394
imp 13395 89
imp 13396 89
imp 247 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
* 1511 583
s 13406
+ 13407 1
= 13408 3019
imp 13409 89
all 13410
imp 13411 89
+ 3024 13406
= 17 13413
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 13412 13418
imp 13419 89
imp 13420 89
imp 3016 13421
imp 13422 89
imp 13423 89
imp 247 13424
imp 13425 89
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
* 12321 1
= 583 13433
imp 10013 13434
imp 13432 13435
imp 10353 13436
= 794 59
imp 13438 89
imp 10581 13439
imp 13440 89
imp 13441 89
imp 10474 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 10135 10136
imp 10062 13451
imp 13450 13452
all 13453
= 10680 2615
imp 13455 89
all 13456
imp 13457 89
imp 13458 191
+ 2615 1
= 13460 1119
imp 13461 89
all 13462
imp 13463 89
+ 10083 112
= 13465 6600
+ 7463 51
= 169 13467
imp 13468 89
all 13469
imp 13470 89
imp 13471 286
all 13472
all 13473
s 10281
* 13475 5
s 13476
= 633 13477
imp 13478 89
all 13479
imp 13480 89
* 1 13477
+ 13482 127
= 17 13483
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
imp 13481 13488
imp 13489 89
imp 13490 89
imp 13474 13491
imp 13492 89
imp 13493 89
imp 247 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 1618
imp 13503 89
imp 13504 89
imp 10725 13505
imp 13506 89
imp 13507 89
imp 13466 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
imp 13464 13522
imp 13523 89
imp 13459 13524
imp 13525 89
imp 13526 2136
imp 13527 89
imp 13528 89
imp 9989 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
imp 10340 2092
imp 2643 13538
imp 13537 13539
all 13540
all 13541
spec 12603 2593 12604
spec 13542 435 13543
spec 13454 12319 13544
spec 13437 1 13545
mp 10148 13546 3715
imp 582 286
all 13548
all 13549
= 13408 2863
imp 13551 89
all 13552
imp 13553 89
+ 2868 13406
= 17 13555
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
imp 13554 13560
imp 13561 89
imp 13562 89
imp 13550 13563
imp 13564 89
imp 13565 89
imp 247 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
subst 13168 2593 13161 13167 13180
subst 13163 13161 2593 13575 13182
imp 1510 11058
imp 13577 89
imp 13578 89
imp 247 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
* 1511 112
s 13588
+ 13589 1
= 13590 1589
imp 13591 89
all 13592
imp 13593 89
+ 1594 13588
= 17 13595
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13594 13600
imp 13601 89
imp 13602 89
imp 1586 13603
imp 13604 89
imp 13605 89
imp 247 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 13587 13614
spec 884 583 3715
spec 13615 17 13616
mp 1070 13617 3715
subst 13574 844 2593 13576 13618
mp 13405 13547 13619
mp 12282 13620 3715
subst 12318 12320 4703 13367 13621
mp 12317 3715 13622
intro 13623
gen 13624
mp 12284 12316 13625
intro 13626
dne 13627
mp 12246 3715 13628
intro 13629
gen 13630
mp 12213 12245 13631
intro 13632
dne 13633
mp 12211 3715 13634
intro 13635
gen 13636
mp 12209 12210 13637
intro 13638
dne 13639
intro 13640
intro 13641
intro 13642
gen 13643
gen 13644
gen 13645
gen 13646
gen 13647
mp 2703 12196 13648
intro 13649
imp 1460 89
* 17 369
+ 2546 13652
+ 70 13652
= 13653 13654
* 17 632
+ 13656 1
+ 148 1
= 13657 13658
= 13656 148
imp 13659 13660
* 112 634
+ 13662 1
= 13663 8
= 13662 5
imp 13664 13665
all 13666
spec 40 2546 3715
spec 13667 70 13668
spec 13661 13652 13669
* 112 632
+ 13656 13671
= 13672 1
* 18 369
* 7671 632
= 13675 1
* 632 17
* 193 112
+ 148 13671
= 13678 13679
= 1 5530
mp 2537 3715 3715
intro 13682
intro 13683
mp 2544 3715 13684
intro 13685
dne 13686
= 2156 5
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 13692 6777
spec 1316 127 3715
spec 13693 112 13694
mp 13651 13695 3715
mp 1466 13687 13696
refl 113
law 13698
subst 13681 113 127 13697 13699
subst 7678 127 113 13700 7680
s 5530
* 13702 112
= 13703 1
+ 17 9882
+ 13194 13705
= 1 13679
= 13679 1
+ 13194 13652
+ 2812 13671
= 13710 13210
= 13671 1
* 17 4559
* 112 5507
= 13714 1
* 17 51
+ 13716 9882
+ 8012 4106
+ 1 4106
= 13718 13719
spec 53 17 3715
refl 13717
law 13722
subst 13720 13716 17 13721 13723
* 112 302
+ 8012 324
= 13725 13726
spec 13247 51 13248
spec 13727 112 13728
subst 13715 13717 13705 13724 13729
= 13671 324
refl 13652
law 13732
subst 13731 369 4559 6082 13733
subst 13712 13713 13705 13730 13734
refl 13709
law 13736
subst 13711 13652 13705 13735 13737
+ 1 13671
= 13679 13739
refl 13654
law 13741
subst 13740 70 13194 13222 13742
subst 13708 13709 13706 13738 13743
subst 13707 13654 13706 13744 13742
+ 51 4606
* 13746 17
+ 5 127
+ 51 13748
* 13749 112
= 13750 1
+ 13194 9882
+ 17 13752
+ 112 13210
+ 2812 113
= 13754 13755
spec 5515 13194 5516
spec 13756 9882 13757
* 4606 17
+ 11780 13759
* 13748 112
+ 13335 13761
= 13762 1
+ 17 13759
+ 112 13761
= 13765 113
= 13761 1
+ 13194 419
+ 2812 4703
= 13769 13210
spec 5414 17 5415
refl 13768
law 13772
subst 13770 419 9882 13771 13773
* 13748 1
+ 59 5396
= 13775 13776
spec 80 1 3715
spec 79 112 13778
spec 13777 17 13779
subst 13767 13768 13752 13774 13780
refl 13764
law 13782
subst 13766 13759 13752 13781 13783
+ 1 13761
= 13762 13785
refl 13760
law 13787
subst 13786 11780 17 13346 13788
subst 13763 13764 13753 13784 13789
* 13749 1
+ 55 13775
= 13791 13792
spec 4057 4606 4058
spec 13793 17 13794
subst 13751 13760 13753 13790 13795
subst 13751 13753 13706 13758 13796
= 13703 2749
s 113
= 13702 1
+ 4606 51
+ 13748 51
= 13802 1
+ 1 4559
+ 5 302
= 13805 3928
spec 34 1 3715
spec 33 51 13807
spec 13806 112 13808
+ 1 4610
+ 5 2996
= 13811 8
refl 13810
law 13813
subst 13812 4610 4559 6066 13814
+ 13748 1
= 13816 5513
spec 23 1 3715
spec 22 112 13818
spec 13817 51 13819
subst 13803 13810 13804 13815 13820
subst 13803 13804 13746 13809 13821
s 4606
= 1 13802
+ 4606 0
s 13825
+ 13748 0
s 13827
= 13828 193
add0 4606
law 13830
refl 13826
law 13832
subst 13829 13825 4606 13831 13833
addS 4606 0
law 13835
subst 13803 13826 13823 13834 13836
refl 13801
law 13838
subst 13824 13801 13823 13837 13839
= 13702 193
spec 6064 1 6065
refl 13799
law 13843
subst 13841 113 4606 13842 13844
subst 13800 13823 13801 13840 13845
subst 13800 13801 13746 13822 13846
* 13799 17
refl 13848
law 13849
subst 13798 13799 13746 13847 13850
subst 13704 13747 13706 13797 13851
subst 13704 13706 13654 13745 13852
subst 13680 113 127 13701 13853
* 634 112
= 1 13855
= 18 0
imp 1648 13857
+ 583 435
* 59 13859
= 13860 17
imp 13861 89
imp 999 13862
imp 13863 89
imp 13864 89
imp 1614 13865
imp 13866 89
imp 13867 89
imp 1685 13868
imp 13869 89
imp 13870 89
imp 1650 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
imp 638 13885
imp 13886 89
imp 13858 13887
imp 13888 89
* 1 632
= 13855 13890
imp 8665 13891
imp 9276 13892
* 1 634
= 973 13894
imp 8723 13895
imp 8869 13896
all 13897
= 939 2472
imp 6693 13899
imp 8994 13900
all 13901
all 13902
spec 2478 127 3715
spec 13903 112 13904
spec 13898 17 13905
spec 13893 18 13906
mp 2511 13907 3715
= 113 0
imp 8613 13909
+ 590 127
* 59 13911
= 13912 17
imp 13913 89
imp 999 13914
imp 13915 89
imp 13916 89
imp 7108 13917
imp 13918 89
imp 13919 89
imp 5890 13920
imp 13921 89
imp 13922 89
imp 8619 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
imp 8618 13937
imp 13938 89
imp 13910 13939
imp 13940 89
imp 8813 13941
imp 9276 13942
spec 8928 17 9053
spec 13943 5 13944
mp 2511 13945 3715
mp 2536 13946 3715
mp 13889 13908 13947
refl 13677
law 13949
subst 13856 13677 13674 13948 13950
subst 13676 13677 13654 13854 13951
+ 2812 13705
+ 5 13953
= 1 13675
* 12155 4559
+ 17 112
* 13957 5507
= 13958 1
+ 5 2812
+ 13960 13705
+ 17 4552
+ 13962 1
+ 4552 1
+ 17 13964
= 13963 13965
+ 112 8
= 159 13967
all 13968
spec 23 5 3715
spec 13969 2812 13970
spec 13966 13705 13971
* 5 4559
+ 13973 13713
* 17 5507
+ 13975 13714
= 13976 1
+ 13960 13713
+ 13962 13714
= 13979 13963
refl 13978
law 13981
subst 13980 13713 13705 13730 13982
+ 1 13714
= 13976 13984
= 13975 1
+ 2844 2812
+ 13716 4552
+ 1 4552
= 13988 13989
refl 13987
law 13991
subst 13990 2844 5 5199 13992
* 17 302
+ 13716 70
= 13994 13995
all 13243
spec 74 5 3715
spec 13997 51 13998
spec 13996 112 13999
subst 13986 13987 13960 13993 14000
refl 13974
law 14002
subst 13985 13973 13960 14001 14003
subst 13977 13978 13961 13983 14004
* 13957 1
+ 70 324
= 14006 14007
* 135 1
+ 324 59
= 14009 14010
all 14011
spec 80 5 3715
spec 14012 17 14013
spec 14008 4559 14014
subst 13959 13974 13961 14005 14015
subst 13959 13961 13954 13972 14016
* 12155 369
* 13957 632
= 14019 14006
refl 14018
law 14021
subst 14020 369 4559 6082 14022
= 13675 13890
spec 4607 5 4608
refl 13674
law 14026
subst 14024 18 12155 14025 14027
subst 13676 14018 13956 14023 14028
subst 13676 13956 13954 14017 14029
subst 13955 13674 13954 14030 14027
+ 13960 13652
+ 13962 13671
= 14033 13963
refl 14032
law 14035
subst 14034 13652 13705 13735 14036
= 13672 13739
= 13656 1
= 13656 70
refl 2546
law 14041
subst 14040 369 4559 6082 14042
subst 14039 13973 13960 14001 14043
refl 13653
law 14045
subst 14038 2546 13960 14044 14046
subst 13673 14032 13961 14037 14047
subst 13673 13961 13954 13972 14048
subst 13673 13954 13674 14031 14049
subst 13673 13674 13654 13952 14050
mp 13655 13670 14051
mp 2547 3715 14052
intro 14053
= 13656 64
imp 2240 191
imp 2160 14056
= 1097 17
imp 14058 89
all 14059
imp 14060 89
imp 14061 191
= 25 590
imp 14063 89
all 14064
imp 14065 89
= 1033 894
imp 1147 1735
imp 14068 89
imp 14069 89
imp 14067 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 14066 14084
imp 14085 89
imp 14062 14086
imp 14087 89
imp 14088 191
imp 14061 14089
all 14090
spec 1760 127 3715
spec 14091 112 14092
spec 14057 17 14093
mp 1460 14094 3715
mp 2511 14095 3715
subst 8071 17 0 14096 8461
* 0 5
= 13890 14098
imp 8813 191
imp 8786 14100
spec 14091 369 14092
spec 14101 5 14102
= 128 632
imp 14104 89
all 14105
imp 14106 89
imp 9245 13691
imp 2160 14108
= 1097 5
imp 14110 89
all 14111
imp 14112 89
imp 108 14113
imp 14061 14114
all 14115
spec 125 632 3715
spec 14116 112 14117
spec 14109 369 14118
mp 1460 14119 3715
spec 102 112 3715
mp 14107 14120 14121
mp 1572 14103 14122
mp 2536 14123 3715
subst 4514 5 0 14124 4516
* 0 632
= 14126 1
= 1 14098
spec 49 1 3715
refl 48
law 14130
subst 14128 48 0 14129 14131
* 0 4559
spec 49 4559 3715
= 14126 48
* 0 369
refl 14136
law 14137
subst 14135 369 4559 6082 14138
subst 14127 14133 0 14134 14139
subst 14127 0 48 14132 14140
subst 14099 0 5 14125 14141
subst 14055 0 17 14097 14142
mp 2547 3715 14143
intro 14144
mp 13651 14054 14145
intro 14146
dne 14147
intro 14148
intro 14149
intro 14150
gen 14151
gen 14152
gen 14153
gen 14154
gen 14155
mp 2555 13650 14156
intro 14157
imp 1765 89
= 902 5
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
= 8 435
imp 14165 89
all 14166
imp 14167 89
imp 14164 14168
spec 1316 112 3715
spec 14169 17 14170
mp 14159 14171 3715
= 13677 2546
imp 901 4682
imp 14174 89
imp 14175 89
imp 247 14176
imp 14177 89
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
all 14185
spec 888 127 3715
= 13855 13656
* 844 127
= 14189 13662
imp 999 89
all 14191
spec 888 17 3715
* 938 435
* 127 844
= 14194 14195
= 69 193
imp 14197 89
all 14198
= 59 0
imp 14200 89
spec 198 59 3715
= 0 59
= 0 1
imp 14204 89
imp 315 14205
spec 189 0 3715
spec 14206 59 14207
= 302 148
imp 14209 89
all 14210
imp 14211 89
imp 315 14212
imp 564 14213
spec 322 5 3715
spec 14214 1 14215
imp 13587 315
spec 1726 583 3715
spec 14217 5 14218
mp 1820 14219 3715
mp 311 14216 14220
imp 12207 315
spec 1726 112 3715
spec 14222 1 14223
mp 999 14224 3715
mp 315 14221 14225
mp 319 14208 14226
subst 5178 59 0 3715 5202
mp 14203 14227 14228
intro 14229
mp 14201 14202 14230
* 903 583
* 435 938
= 14232 14233
* 14232 193
* 14233 193
= 14235 14236
* 1043 590
* 14238 193
* 583 903
* 14240 193
= 14239 14241
= 14238 14240
imp 14242 14243
* 1511 761
* 14245 193
= 14246 221
= 14245 5
imp 14247 14248
all 14249
spec 229 14232 3715
spec 14250 14233 14251
spec 14244 1 14252
* 14238 1
* 14240 1
= 14254 14255
* 14238 419
= 14257 1
* 69 583
* 903 14259
* 14233 69
* 419 590
* 1043 14262
= 14263 1
* 903 112
* 1043 127
= 14266 1
* 938 17
* 14268 5
* 14269 435
* 14265 17
* 14271 583
= 14272 1
* 5 12332
* 435 590
* 17 14275
* 5 14276
+ 14274 14277
* 14240 419
= 1 14279
= 14279 1
+ 435 14275
* 14282 9872
* 583 761
+ 583 14284
* 14285 9882
= 14286 1
* 435 9872
* 14275 9872
+ 14288 14289
* 583 9882
* 14284 9882
+ 14291 14292
= 14293 1
+ 14274 14289
* 112 583
* 17 14296
+ 14297 14292
+ 14297 1
= 14298 14299
= 14292 1
* 17 590
* 5 14302
* 435 14303
* 17 11452
* 583 14305
= 14306 1
* 435 14302
* 5 14308
* 583 11452
* 17 14310
= 14311 70
= 14310 1
* 12332 590
* 14296 1
* 112 4594
= 14315 14316
spec 12642 435 12643
spec 14317 590 14318
* 12668 590
* 5572 761
* 1 761
= 14321 14322
= 4594 5265
spec 66 435 3715
spec 14324 17 14325
refl 14320
law 14327
subst 14323 12668 12332 14326 14328
= 1 14321
* 5572 1
* 583 324
= 14331 14332
* 13295 1
* 590 59
= 14334 14335
all 14336
spec 86 435 3715
spec 14337 17 14338
spec 14333 590 14339
subst 14330 14320 14308 14340 14328
subst 14313 14320 14314 14329 14341
subst 14313 14314 14276 14319 14342
refl 14309
law 14344
subst 14312 14308 14276 14343 14345
* 2339 14302
= 13285 13294
spec 12625 435 12626
spec 14348 14302 14349
* 5424 14302
* 10929 11452
* 1 11452
= 14352 14353
spec 14324 5 14325
refl 14351
law 14356
subst 14354 5424 2339 14355 14357
= 1 14352
* 10929 1
* 583 70
= 14360 14361
spec 14337 5 14338
spec 14362 14302 14363
subst 14359 14351 14304 14364 14357
subst 14307 14351 14347 14358 14365
subst 14307 14347 14309 14350 14366
subst 14307 14309 14277 14346 14367
* 590 9872
* 435 14369
* 761 9882
* 583 14371
= 14372 4594
= 14371 1
* 590 17
* 5 14375
* 761 112
* 17 14377
= 14378 70
* 761 1
= 14380 14322
spec 66 590 3715
spec 14381 17 14382
refl 14376
law 14384
subst 14379 14375 14302 14383 14385
* 2370 17
* 17 761
* 14388 1
* 17 14380
= 14389 14390
spec 12625 590 12626
spec 14391 17 14392
* 13295 17
* 761 17
* 14395 112
= 14396 2749
spec 14381 5 14382
refl 14394
law 14399
subst 14397 13295 2370 14398 14400
= 1 14396
* 14395 1
* 761 70
= 14403 14404
* 10948 1
* 794 59
= 14406 14407
all 14408
spec 86 590 3715
spec 14409 5 14410
spec 14405 17 14411
subst 14402 14394 14369 14412 14400
subst 14374 14394 14387 14401 14413
subst 14374 14387 14376 14393 14414
subst 14374 14376 14303 14386 14415
refl 14370
law 14417
subst 14373 14369 14303 14416 14418
* 14284 1
* 583 14380
= 14420 14421
spec 14337 590 14338
spec 14422 9872 14423
subst 14301 14370 14304 14419 14424
subst 14301 14304 14277 14368 14425
refl 14295
law 14427
subst 14300 14289 14277 14426 14428
+ 1 14292
= 14293 14430
= 14291 1
* 5 12668
* 17 5572
= 14434 70
refl 14433
law 14436
subst 14435 12668 12332 14326 14437
* 2339 17
spec 14348 17 14349
* 5424 17
* 10929 112
= 14442 2749
refl 14441
law 14444
subst 14443 5424 2339 14355 14445
= 1 14442
spec 14362 17 14363
subst 14447 14441 14288 14448 14445
subst 14432 14441 14439 14446 14449
subst 14432 14439 14433 14440 14450
subst 14432 14433 14274 14438 14451
refl 14290
law 14453
subst 14431 14288 14274 14452 14454
subst 14294 14295 14278 14429 14455
* 14285 1
+ 4594 14420
= 14457 14458
* 10354 1
+ 11088 59
= 14460 14461
all 14462
spec 80 435 3715
spec 14463 14275 14464
spec 14459 9872 14465
subst 14287 14290 14278 14456 14466
* 14282 69
* 14285 419
= 14469 14457
refl 14468
law 14471
subst 14470 69 9872 12634 14472
* 1 419
= 14279 14474
= 14240 1
* 435 13254
+ 51 761
* 583 14478
= 14479 1
+ 4569 14275
* 583 51
+ 14482 14284
+ 1 14284
= 14483 14484
spec 53 435 3715
refl 14481
law 14487
subst 14485 4569 435 14486 14488
* 583 302
+ 14482 4594
= 14490 14491
* 590 8
+ 13295 11088
= 14493 14494
all 14495
spec 74 435 3715
spec 14496 51 14497
spec 14492 590 14498
subst 14480 14481 14282 14489 14499
= 14240 4594
= 903 1
+ 1 761
= 9356 14503
spec 15 590 3715
spec 14504 51 14505
= 1 2564
= 2564 1
s 5141
= 14509 193
add0 590
law 14511
refl 13169
law 14513
subst 14510 5101 590 14512 14514
addS 590 0
law 14516
subst 14508 13169 938 14515 14517
refl 3008
law 14519
subst 14507 3008 938 14518 14520
subst 14502 3008 13254 14506 14521
refl 14233
law 14523
subst 14501 938 13254 14522 14524
subst 14476 14477 14282 14500 14525
refl 14261
law 14527
subst 14475 14233 14282 14526 14528
subst 14281 14468 14283 14473 14529
subst 14281 14283 14278 14467 14530
subst 14280 14261 14278 14531 14528
+ 9872 14303
* 14533 435
+ 9882 14305
* 14535 583
= 14536 1
* 9872 435
* 14303 435
+ 14538 14539
* 9882 583
* 14305 583
+ 14541 14542
= 14543 1
+ 14274 14539
+ 14297 14542
= 14546 14299
= 14542 1
* 14302 435
* 5 14549
* 11452 583
* 17 14551
= 14552 70
= 14551 1
* 17 4814
* 112 3148
= 14556 324
spec 14381 435 14382
refl 14555
law 14559
subst 14557 4814 14275 14558 14560
* 11452 1
* 112 14380
= 14562 14563
spec 12642 590 12643
spec 14564 435 14565
subst 14554 14555 14276 14561 14566
refl 14550
law 14568
subst 14553 14549 14276 14567 14569
* 14305 1
* 17 14562
= 14571 14572
spec 12625 14302 12626
spec 14573 435 14574
subst 14548 14550 14277 14570 14575
refl 14545
law 14577
subst 14547 14539 14277 14576 14578
+ 1 14542
= 14543 14580
spec 12621 435 12627
refl 14540
law 14583
subst 14581 14538 14274 14582 14584
subst 14544 14545 14278 14579 14585
* 14535 1
+ 12619 14571
= 14587 14588
+ 4106 5
* 14590 1
* 4106 1
+ 14592 59
= 14591 14593
all 14594
spec 80 9872 3715
spec 14595 14303 14596
spec 14589 435 14597
subst 14537 14540 14278 14586 14598
= 14272 5265
= 14271 1
+ 17 14302
* 14602 5
+ 112 11452
* 14604 17
= 14605 1
* 14302 5
+ 69 14607
* 11452 17
+ 419 14609
= 14610 1
+ 9872 14607
+ 9882 14609
= 14613 9887
= 14609 1
* 17 2370
* 112 14388
= 14617 1
* 9872 590
spec 12621 590 12627
* 69 590
* 419 761
= 14622 14322
refl 14621
law 14624
subst 14623 69 9872 12634 14625
= 1 14622
spec 12641 590 12644
subst 14627 14621 14616 14628 14625
subst 14618 14621 14619 14626 14629
subst 14618 14619 14303 14620 14630
* 17 13295
* 112 14395
= 14633 324
refl 14632
law 14635
subst 14634 13295 2370 14398 14636
spec 14564 5 14565
subst 14615 14632 14616 14637 14638
subst 14615 14616 14303 14631 14639
refl 14612
law 14641
subst 14614 14607 14303 14640 14642
+ 1 14609
= 14610 14644
refl 14608
law 14646
subst 14645 69 9872 12634 14647
subst 14611 14612 14533 14643 14648
* 14604 1
+ 324 14562
= 14650 14651
spec 13324 14302 13325
spec 14652 5 14653
subst 14606 14608 14533 14649 14654
= 14271 13194
= 14265 1
* 13254 17
* 14478 112
= 14659 1
+ 11780 14375
+ 13335 14377
= 14662 1
+ 17 14375
+ 112 14377
= 14665 113
refl 14664
law 14667
subst 14666 14375 14302 14383 14668
+ 1 14377
= 14662 14670
refl 14661
law 14672
subst 14671 11780 17 13346 14673
subst 14663 14664 14602 14669 14674
* 14478 1
+ 55 14380
= 14676 14677
spec 4057 590 4058
spec 14678 17 14679
subst 14660 14661 14602 14675 14680
= 14265 2749
refl 14268
law 14683
subst 14682 938 13254 14522 14684
subst 14657 14658 14602 14681 14685
refl 14269
law 14687
subst 14656 14268 14602 14686 14688
subst 14601 14603 14533 14655 14689
refl 14270
law 14691
subst 14600 14269 14533 14690 14692
subst 14273 14534 14278 14599 14693
subst 14273 14278 14261 14532 14694
= 1 14272
* 1511 435
s 14697
+ 14698 1
= 14699 1589
imp 14700 89
all 14701
imp 14702 89
+ 1594 14697
= 17 14704
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 14703 14709
imp 14710 89
imp 14711 89
imp 1586 14712
imp 14713 89
imp 14714 89
imp 247 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
* 1476 583
s 14724
+ 14725 1
= 14726 1660
imp 14727 89
all 14728
imp 14729 89
+ 1665 14724
= 17 14731
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 14730 14736
imp 14737 89
imp 14738 89
imp 1657 14739
imp 14740 89
imp 14741 89
imp 247 14742
imp 14743 89
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
+ 938 127
= 14751 903
= 6696 903
imp 14753 89
all 14754
imp 14755 89
imp 14756 6816
= 8929 1043
imp 14758 89
all 14759
imp 14760 89
= 12801 1157
imp 12826 6864
imp 14763 89
imp 14764 89
imp 6743 14765
imp 14766 89
imp 14767 89
imp 14762 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 14761 14782
imp 14783 89
imp 14757 14784
imp 14785 89
= 7139 1043
imp 14787 89
all 14788
imp 14789 89
imp 14790 6895
= 9350 1511
imp 14792 89
all 14793
imp 14794 89
= 12894 1120
imp 12919 6943
imp 14797 89
imp 14798 89
imp 7183 14799
imp 14800 89
imp 14801 89
imp 14796 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 14795 14816
imp 14817 89
imp 14791 14818
imp 14819 89
+ 903 435
= 14821 1043
* 1157 590
s 14823
+ 14824 1
= 14825 5865
imp 14826 89
all 14827
imp 14828 89
+ 5870 14823
= 17 14830
imp 14831 89
all 14832
imp 14833 89
imp 14834 89
imp 14829 14835
imp 14836 89
imp 14837 89
imp 5862 14838
imp 14839 89
imp 14840 89
imp 247 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
* 14265 1
* 14850 583
= 14851 14266
imp 14184 14852
imp 14750 14853
imp 14849 14854
imp 14822 14855
imp 14820 14856
= 7343 1511
imp 14858 89
all 14859
imp 14860 89
imp 14861 7039
= 9459 1476
imp 14863 89
all 14864
imp 14865 89
= 12989 5855
imp 13014 7114
imp 14868 89
imp 14869 89
imp 7387 14870
imp 14871 89
imp 14872 89
imp 14867 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14866 14887
imp 14888 89
imp 14862 14889
imp 14890 89
+ 1043 583
= 14892 1511
* 1120 761
s 14894
+ 14895 1
= 14896 5951
imp 14897 89
all 14898
imp 14899 89
+ 5956 14894
= 17 14901
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 14900 14906
imp 14907 89
imp 14908 89
imp 5948 14909
imp 14910 89
imp 14911 89
imp 247 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 1042 6013
imp 14921 89
imp 14922 89
imp 247 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
= 8210 14697
imp 14931 14932
imp 7318 14933
imp 14920 14934
imp 14893 14935
imp 14891 14936
all 14937
= 7522 1476
imp 14939 89
all 14940
imp 14941 89
= 761 0
imp 14942 14943
= 10234 1157
imp 14945 89
all 14946
imp 14947 89
+ 5855 112
= 14949 5941
= 633 7362
imp 14951 89
all 14952
imp 14953 89
+ 7367 127
= 17 14955
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
imp 14954 14960
imp 14961 89
imp 14962 89
imp 7360 14963
imp 14964 89
imp 14965 89
imp 247 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
* 59 1156
= 14975 17
imp 14976 89
imp 999 14977
imp 14978 89
imp 14979 89
imp 14974 14980
imp 14981 89
imp 14982 89
imp 7566 14983
imp 14984 89
imp 14985 89
imp 14950 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 14948 15000
imp 15001 89
imp 14944 15002
imp 15003 89
+ 1511 590
= 15005 1476
imp 13587 1186
imp 12742 15007
imp 6636 15008
imp 15006 15009
imp 15004 15010
all 15011
all 15012
+ 5949 1
= 15014 1157
imp 15015 89
all 15016
imp 15017 89
= 794 0
imp 15018 15019
= 10475 1120
imp 15021 89
all 15022
imp 15023 89
+ 5941 112
= 15025 6601
s 10691
= 169 15027
imp 15028 89
all 15029
imp 15030 89
imp 15031 286
all 15032
all 15033
* 7259 5
s 15035
= 902 15036
imp 15037 89
all 15038
imp 15039 89
* 1 15036
+ 15041 435
= 17 15042
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
imp 15040 15047
imp 15048 89
imp 15049 89
imp 15034 15050
imp 15051 89
imp 15052 89
imp 247 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
= 633 7541
imp 15062 89
all 15063
imp 15064 89
+ 7546 127
= 17 15066
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
imp 15065 15071
imp 15072 89
imp 15073 89
imp 7539 15074
imp 15075 89
imp 15076 89
imp 247 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
* 59 1119
= 15086 17
imp 15087 89
imp 999 15088
imp 15089 89
imp 15090 89
imp 15085 15091
imp 15092 89
imp 15093 89
imp 15061 15094
imp 15095 89
imp 15096 89
imp 15026 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15024 15111
imp 15112 89
imp 15020 15113
imp 15114 89
imp 999 6860
imp 12826 15116
imp 6743 15117
imp 14762 15118
imp 15115 15119
all 15120
all 15121
all 15122
+ 6609 1
= 15124 1120
imp 15125 89
all 15126
imp 15127 89
imp 15128 1102
= 10680 5855
imp 15130 89
all 15131
imp 15132 89
+ 6601 112
= 15134 6708
s 12500
= 169 15136
imp 15137 89
all 15138
imp 15139 89
imp 15140 286
all 15141
all 15142
* 7465 5
s 15144
= 902 15145
imp 15146 89
all 15147
imp 15148 89
* 1 15145
+ 15150 435
= 17 15151
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
imp 15149 15156
imp 15157 89
imp 15158 89
imp 15143 15159
imp 15160 89
imp 15161 89
imp 247 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
= 633 15036
imp 15171 89
all 15172
imp 15173 89
+ 15041 127
= 17 15175
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 15174 15180
imp 15181 89
imp 15182 89
imp 15034 15183
imp 15184 89
imp 15185 89
imp 247 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
imp 15194 1190
imp 15195 89
imp 15196 89
imp 15170 15197
imp 15198 89
imp 15199 89
imp 15135 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 15133 15214
imp 15215 89
imp 15129 15216
imp 15217 89
imp 12919 1443
imp 7183 15219
imp 14796 15220
imp 15218 15221
all 15222
all 15223
all 15224
all 15225
+ 6716 1
= 15227 583
imp 15228 89
all 15229
imp 15230 89
imp 15231 1102
= 1104 5941
imp 15233 89
all 15234
imp 15235 89
= 1109 7048
v n23
s 15238
= 169 15239
imp 15240 89
all 15241
imp 15242 89
imp 15243 286
all 15244
all 15245
s 15027
* 15247 5
s 15248
= 902 15249
imp 15250 89
all 15251
imp 15252 89
* 1 15249
+ 15254 435
= 17 15255
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
imp 15253 15260
imp 15261 89
imp 15262 89
imp 15246 15263
imp 15264 89
imp 15265 89
imp 247 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
imp 15274 1193
imp 15275 89
imp 15276 89
imp 15237 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 15236 15291
imp 15292 89
imp 15232 15293
imp 15294 89
= 1033 5855
imp 7387 1444
imp 15296 15297
imp 15295 15298
all 15299
all 15300
all 15301
all 15302
all 15303
spec 1453 903 3715
spec 15304 938 15305
spec 15226 435 15306
spec 15123 127 15307
spec 15013 14265 15308
spec 14938 14268 15309
spec 14857 5 15310
mp 14786 15311 3715
= 14821 1
s 13911
+ 761 435
s 15315
= 15316 193
refl 15314
law 15318
subst 15317 13911 761 3715 15319
+ 127 590
+ 51 15321
= 1 15316
= 15316 1
+ 15321 51
+ 435 761
+ 15326 51
= 15327 1
+ 127 13254
spec 5488 590 5494
+ 127 3008
+ 435 2564
= 15332 2162
refl 15331
law 15334
subst 15333 3008 13254 14506 15335
+ 15326 1
+ 435 9356
= 15337 15338
+ 7764 1
= 15340 5489
all 15341
spec 23 127 3715
spec 15342 590 15343
spec 15339 51 15344
subst 15328 15331 15329 15336 15345
subst 15328 15329 15322 15330 15346
s 15321
= 1 15327
+ 15321 0
s 15350
+ 15326 0
s 15352
= 15353 193
add0 15321
law 15355
refl 15351
law 15357
subst 15354 15350 15321 15356 15358
addS 15321 0
law 15360
subst 15328 15351 15348 15359 15361
refl 15325
law 15363
subst 15349 15325 15348 15362 15364
spec 14504 127 14505
subst 15317 13911 15321 15366 15319
subst 15324 15348 15325 15365 15367
subst 15324 15325 15322 15347 15368
subst 15323 15314 15322 15369 15319
+ 13254 127
+ 14478 435
= 15372 1
+ 51 13911
+ 51 15315
= 15375 302
refl 15374
law 15377
subst 15376 13911 15321 15366 15378
+ 14478 1
+ 51 9356
= 15380 15381
spec 3930 590 3931
spec 15382 127 15383
subst 15373 15374 15322 15379 15384
= 14821 4563
refl 14751
law 15387
subst 15386 938 13254 14522 15388
subst 15313 15371 15322 15385 15389
subst 15313 15322 15314 15370 15390
subst 15313 15314 903 15320 15391
mp 14752 15312 15392
= 2156 1478
imp 15394 89
all 15395
imp 15396 89
+ 1483 583
= 17 15398
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
imp 15397 15403
imp 15404 89
imp 15405 89
imp 1475 15406
imp 15407 89
imp 15408 89
imp 247 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
all 15415
imp 15416 89
imp 1155 7861
imp 15418 89
imp 15419 89
imp 247 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
* 1157 112
s 15429
+ 15430 1
= 15431 5865
imp 15432 89
all 15433
imp 15434 89
+ 5870 15429
= 17 15436
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 15435 15441
imp 15442 89
imp 15443 89
imp 5862 15444
imp 15445 89
imp 15446 89
imp 247 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 15428 15455
spec 884 761 3715
spec 15456 112 15457
mp 15417 15458 3715
mp 14750 15393 15459
imp 1475 7832
imp 15461 89
imp 15462 89
imp 247 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
* 1476 112
s 15472
+ 15473 1
= 15474 1660
imp 15475 89
all 15476
imp 15477 89
+ 1665 15472
= 17 15479
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
imp 15478 15484
imp 15485 89
imp 15486 89
imp 1657 15487
imp 15488 89
imp 15489 89
imp 247 15490
imp 15491 89
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 15471 15498
spec 884 590 3715
spec 15499 17 15500
mp 1796 15501 3715
mp 14723 15460 15502
mp 965 15503 3715
subst 14696 14270 14265 15504 14692
subst 14267 14270 14261 14695 15505
* 1043 1
= 14263 15507
= 13911 761
imp 9354 6895
imp 9420 6943
imp 15511 89
imp 15512 89
imp 9396 15513
imp 15514 89
imp 15515 89
imp 9362 15516
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
all 15528
imp 15529 89
imp 9360 15530
imp 15531 89
imp 15510 15532
imp 15533 89
imp 10162 7039
imp 10194 7114
imp 15536 89
imp 15537 89
imp 9503 15538
imp 15539 89
imp 15540 89
imp 10170 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
all 15550
imp 15551 89
imp 15552 89
all 15553
imp 15554 89
imp 10168 15555
imp 15556 89
imp 15535 15557
imp 15558 89
= 15315 794
= 1097 1159
imp 15561 89
all 15562
imp 15563 89
+ 1164 590
= 17 15565
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
imp 15564 15570
imp 15571 89
imp 15572 89
imp 1155 15573
imp 15574 89
imp 15575 89
imp 247 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
* 324 590
= 15585 127
imp 14184 15586
imp 15417 15587
imp 15584 15588
imp 15560 15589
imp 15559 15590
imp 10368 14943
imp 10400 14980
imp 15593 89
imp 15594 89
imp 10280 15595
imp 15596 89
imp 15597 89
imp 10376 15598
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
all 15610
imp 15611 89
imp 10374 15612
imp 15613 89
imp 15592 15614
imp 15615 89
+ 794 583
= 15617 894
= 8929 1122
imp 15619 89
all 15620
imp 15621 89
+ 1127 761
= 17 15623
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
imp 15622 15628
imp 15629 89
imp 15630 89
imp 1118 15631
imp 15632 89
imp 15633 89
imp 247 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
= 1185 435
imp 14931 15643
imp 1184 15644
imp 15642 15645
imp 15618 15646
imp 15616 15647
all 15648
imp 10607 15019
imp 10639 15091
imp 15651 89
imp 15652 89
imp 10521 15653
imp 15654 89
imp 15655 89
imp 10615 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 10613 15670
imp 15671 89
imp 15650 15672
imp 15673 89
+ 894 590
= 15675 1035
imp 13587 6860
imp 9312 15677
imp 8973 15678
imp 15676 15679
imp 15674 15680
all 15681
all 15682
= 894 0
imp 12416 15684
* 59 1148
= 15686 17
imp 15687 89
imp 999 15688
imp 15689 89
imp 15690 89
imp 12448 15691
imp 15692 89
imp 15693 89
imp 10725 15694
imp 15695 89
imp 15696 89
imp 12424 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
imp 12422 15711
imp 15712 89
imp 15685 15713
imp 15714 89
imp 999 6939
imp 9420 15716
imp 9396 15717
imp 9362 15718
imp 15715 15719
all 15720
all 15721
all 15722
= 12489 1119
imp 15724 89
all 15725
imp 15726 89
imp 15727 1102
+ 1119 1
= 15729 1148
imp 15730 89
all 15731
imp 15732 89
+ 6600 112
= 15734 6707
= 633 10700
imp 15736 89
all 15737
imp 15738 89
+ 10705 127
= 17 15740
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
imp 15739 15745
imp 15746 89
imp 15747 89
imp 10698 15748
imp 15749 89
imp 15750 89
imp 247 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
all 15757
imp 15758 89
imp 15759 1190
imp 15760 89
imp 15761 89
imp 12534 15762
imp 15763 89
imp 15764 89
imp 15735 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
all 15777
imp 15778 89
imp 15733 15779
imp 15780 89
imp 15728 15781
imp 15782 89
imp 10194 1443
imp 9503 15784
imp 10170 15785
imp 15783 15786
all 15787
all 15788
all 15789
all 15790
+ 5941 1
= 15792 583
imp 15793 89
all 15794
imp 15795 89
imp 15796 1102
= 1104 1111
imp 15798 89
all 15799
imp 15800 89
= 1109 7047
= 169 15238
imp 15803 89
all 15804
imp 15805 89
imp 15806 286
all 15807
all 15808
* 15027 5
s 15810
= 902 15811
imp 15812 89
all 15813
imp 15814 89
* 1 15811
+ 15816 435
= 17 15817
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
imp 15815 15822
imp 15823 89
imp 15824 89
imp 15809 15825
imp 15826 89
imp 15827 89
imp 247 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 15836 1193
imp 15837 89
imp 15838 89
imp 15802 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 15801 15853
imp 15854 89
imp 15797 15855
imp 15856 89
= 1033 1148
imp 10280 1444
imp 15858 15859
imp 15857 15860
all 15861
all 15862
all 15863
all 15864
all 15865
spec 1453 761 3715
spec 15866 590 15867
spec 15791 583 15868
spec 15723 127 15869
spec 15683 112 15870
spec 15649 17 15871
spec 15591 5 15872
mp 15534 15873 3715
mp 15509 15874 3715
mp 15417 15875 3715
mp 1796 15876 3715
mp 965 15877 3715
refl 14260
law 15879
subst 15508 14259 112 15878 15880
subst 14264 14265 14261 15506 15881
* 5 11086
* 17 14284
* 5 15884
+ 15883 15885
= 1 14263
* 14478 15883
+ 51 794
* 17 11173
* 15889 15890
= 15891 1
* 51 15883
* 761 15883
+ 15893 15894
* 51 15890
* 794 15890
+ 15896 15897
= 15898 1
+ 15883 15894
+ 15890 15897
+ 15890 1
= 15901 15902
= 15897 1
* 761 11086
* 5 15905
* 794 11173
* 17 15907
= 15908 70
= 15907 1
* 17 3148
* 112 4775
= 15912 324
* 794 1
* 1 794
= 15914 15915
spec 66 761 3715
spec 15916 583 15917
refl 15911
law 15919
subst 15913 3148 14284 15918 15920
* 14388 583
* 5648 1
* 112 15914
= 15923 15924
spec 12642 761 12643
spec 15925 583 15926
* 14395 583
* 794 112
* 15929 590
= 15930 5302
spec 15916 17 15917
refl 15928
law 15933
subst 15931 14395 14388 15932 15934
= 1 15930
* 15929 1
* 794 324
= 15937 15938
* 894 5
* 15940 1
* 894 59
= 15941 15942
all 15943
spec 86 761 3715
spec 15944 17 15945
spec 15939 583 15946
subst 15936 15928 15905 15947 15934
subst 15910 15928 15922 15935 15948
subst 15910 15922 15911 15927 15949
subst 15910 15911 15884 15921 15950
refl 15906
law 15952
subst 15909 15905 15884 15951 15953
* 2719 11086
* 17 794
* 15956 1
* 17 15914
= 15957 15958
spec 12625 761 12626
spec 15959 11086 15960
* 10936 11086
* 794 17
* 15963 11173
* 1 11173
= 15964 15965
spec 15916 5 15917
refl 15962
law 15968
subst 15966 10936 2719 15967 15969
= 1 15964
* 15963 1
* 794 70
= 15972 15973
spec 15944 5 15945
spec 15974 11086 15975
subst 15971 15962 15894 15976 15969
subst 15904 15962 15955 15970 15977
subst 15904 15955 15906 15961 15978
subst 15904 15906 15885 15954 15979
refl 15900
law 15981
subst 15903 15894 15885 15980 15982
+ 1 15897
= 15898 15984
spec 56 15883 3715
refl 15895
law 15987
subst 15985 15893 15883 15986 15988
subst 15899 15900 15886 15983 15989
* 15889 1
+ 55 15914
= 15991 15992
spec 4057 761 4058
spec 15993 15883 15994
subst 15892 15895 15886 15990 15995
* 14478 14259
* 15889 14262
= 15998 15991
= 14262 1
* 9872 583
spec 12621 583 12627
= 14262 5302
refl 14259
law 16004
subst 16003 69 9872 12634 16005
subst 16000 16001 15883 16002 16006
refl 15997
law 16008
subst 15999 14259 15883 16007 16009
* 1 14262
= 14263 16011
= 1043 1
+ 1 794
= 10164 16014
spec 15 761 3715
spec 16015 51 16016
= 1 2604
= 2604 1
+ 794 0
s 16020
= 16021 193
add0 761
law 16023
refl 14509
law 16025
subst 16022 5141 761 16024 16026
addS 761 0
law 16028
subst 16019 14509 903 16027 16029
refl 2564
law 16031
subst 16018 2564 903 16030 16032
subst 16013 2564 14478 16017 16033
subst 16012 903 14478 16034 15880
subst 14264 15997 15888 16010 16035
subst 14264 15888 15886 15996 16036
subst 15887 14260 15886 16037 15880
* 14285 9872
* 590 794
+ 590 16040
* 16041 9882
= 16042 1
* 583 9872
* 14284 9872
+ 16044 16045
* 590 9882
* 16040 9882
+ 16047 16048
= 16049 1
+ 15883 16045
+ 15890 16048
= 16052 15902
= 16048 1
* 5 14388
* 583 16055
* 17 5648
* 590 16057
= 16058 1
* 583 14388
* 5 16060
* 590 5648
* 17 16062
= 16063 70
= 16062 1
* 11086 761
spec 13304 761 13305
* 10929 761
* 5715 794
= 16069 15915
refl 16068
law 16071
subst 16070 10929 11086 11091 16072
= 1 16069
* 5715 1
* 590 324
= 16075 16076
* 10936 1
* 761 59
= 16078 16079
all 16080
spec 86 583 3715
spec 16081 17 16082
spec 16077 761 16083
subst 16074 16068 16060 16084 16072
subst 16065 16068 16066 16073 16085
subst 16065 16066 15884 16067 16086
refl 16061
law 16088
subst 16064 16060 15884 16087 16089
* 2306 14388
* 14302 1
* 17 11088
= 16092 16093
spec 12625 583 12626
spec 16094 14388 16095
* 4593 14388
* 14375 5648
* 1 5648
= 16098 16099
spec 11089 5 11090
refl 16097
law 16102
subst 16100 4593 2306 16101 16103
= 1 16098
* 14375 1
* 590 70
= 16106 16107
spec 16081 5 16082
spec 16108 14388 16109
subst 16105 16097 16056 16110 16103
subst 16059 16097 16091 16104 16111
subst 16059 16091 16061 16096 16112
subst 16059 16061 15885 16090 16113
* 761 9872
* 583 16115
* 794 9882
* 590 16117
= 16118 11088
= 16117 1
* 5 14395
* 17 15929
= 16122 70
refl 16121
law 16124
subst 16123 14395 14388 15932 16125
* 2719 17
spec 15959 17 15960
* 10936 17
* 15963 112
= 16130 2749
refl 16129
law 16132
subst 16131 10936 2719 15967 16133
= 1 16130
spec 15974 17 15975
subst 16135 16129 16115 16136 16133
subst 16120 16129 16127 16134 16137
subst 16120 16127 16121 16128 16138
subst 16120 16121 16055 16126 16139
refl 16116
law 16141
subst 16119 16115 16055 16140 16142
* 16040 1
* 590 15914
= 16144 16145
spec 16081 761 16082
spec 16146 9872 16147
subst 16054 16116 16056 16143 16148
subst 16054 16056 15885 16114 16149
refl 16051
law 16151
subst 16053 16045 15885 16150 16152
+ 1 16048
= 16049 16154
= 16047 1
* 5 10929
* 17 5715
= 16158 70
refl 16157
law 16160
subst 16159 10929 11086 11091 16161
* 2306 17
spec 16094 17 16095
* 4593 17
* 14375 112
= 16166 2749
refl 16165
law 16168
subst 16167 4593 2306 16101 16169
= 1 16166
spec 16108 17 16109
subst 16171 16165 16044 16172 16169
subst 16156 16165 16163 16170 16173
subst 16156 16163 16157 16164 16174
subst 16156 16157 15883 16162 16175
refl 16046
law 16177
subst 16155 16044 15883 16176 16178
subst 16050 16051 15886 16153 16179
* 16041 1
+ 11088 16144
= 16181 16182
* 10593 1
+ 14380 59
= 16184 16185
all 16186
spec 80 583 3715
spec 16187 14284 16188
spec 16183 9872 16189
subst 16043 16046 15886 16180 16190
* 14285 69
* 16041 419
= 16193 16181
refl 16192
law 16195
subst 16194 69 9872 12634 16196
= 14257 14474
= 14238 1
* 14478 583
* 15889 590
= 16201 1
* 51 583
+ 16203 3148
* 51 590
+ 16205 4775
= 16206 1
+ 583 3148
+ 590 4775
= 16209 9282
refl 16208
law 16211
subst 16210 3148 14284 15918 16212
+ 1 4775
= 16206 16214
spec 56 583 3715
refl 16204
law 16217
subst 16215 16203 583 16216 16218
subst 16207 16208 14285 16213 16219
spec 15993 583 15994
subst 16202 16204 14285 16220 16221
= 14238 5302
refl 14232
law 16224
subst 16223 903 14478 16034 16225
subst 16199 16200 14285 16222 16226
* 14232 69
refl 16228
law 16229
subst 16198 14232 14285 16227 16230
subst 14258 16192 16039 16197 16231
subst 14258 16039 15886 16191 16232
subst 14258 15886 14260 16038 16233
subst 14258 14260 14261 15882 16234
subst 14256 69 193 3715 16235
mp 14237 14253 16236
mp 14234 3715 16237
intro 16238
gen 16239
mp 14199 14231 16240
intro 16241
dne 16242
mp 14196 3715 16243
intro 16244
gen 16245
mp 14192 14193 16246
intro 16247
dne 16248
mp 14190 3715 16249
intro 16250
gen 16251
mp 14186 14187 16252
intro 16253
dne 16254
mp 14188 3715 16255
intro 16256
gen 16257
mp 14186 14187 16258
intro 16259
dne 16260
mp 14173 3715 16261
intro 16262
gen 16263
mp 1769 14172 16264
intro 16265
dne 16266
mp 2473 3715 16267
intro 16268
= 642 2546
imp 2091 191
imp 1460 16271
= 2156 17
imp 16273 89
all 16274
imp 16275 89
imp 16276 191
= 25 583
imp 16278 89
all 16279
imp 16280 89
= 1033 794
imp 2192 1735
imp 16283 89
imp 16284 89
imp 16282 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 16281 16299
imp 16300 89
imp 16277 16301
imp 16302 89
imp 16303 191
imp 16276 16304
all 16305
spec 1760 112 3715
spec 16306 17 16307
spec 16272 5 16308
mp 1765 16309 3715
mp 1844 16310 3715
subst 4514 5 0 16311 4516
* 632 0
* 1 369
= 16313 16314
imp 1648 191
imp 1685 1621
imp 16317 89
imp 16318 89
imp 1650 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
imp 16330 89
all 16331
imp 16332 89
imp 638 16333
imp 16334 89
imp 16316 16335
imp 16336 89
imp 16337 191
imp 1648 16338
= 5844 17
imp 16340 89
all 16341
imp 16342 89
imp 16343 191
= 25 844
imp 16345 89
all 16346
imp 16347 89
= 1033 1043
imp 5890 1735
imp 16350 89
imp 16351 89
imp 16349 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
imp 16348 16366
imp 16367 89
imp 16344 16368
imp 16369 89
imp 16370 191
imp 16343 16371
all 16372
spec 1760 369 3715
spec 16373 168 16374
spec 16339 1 16375
= 1644 6
imp 16377 89
all 16378
imp 16379 89
imp 14163 16380
spec 175 369 3715
spec 16381 17 16382
mp 1765 16383 3715
mp 1977 16376 16384
mp 2470 16385 3715
subst 4294 1 0 16386 4314
= 16313 1
* 0 168
= 1 14136
= 14136 1
* 0 4557
spec 49 4557 3715
= 14136 48
refl 16389
law 16395
subst 16394 168 4557 4629 16396
subst 16391 16392 0 16393 16397
subst 16390 16389 0 16398 16396
* 4559 0
mul0 4559
law 16401
* 1 0
= 16313 16403
* 369 0
refl 16405
law 16406
subst 16404 369 4559 6082 16407
subst 16388 16400 0 16402 16408
subst 16388 0 16389 16399 16409
subst 16315 0 1 16387 16410
subst 16270 0 5 16312 16411
mp 2473 3715 16412
intro 16413
mp 14159 16269 16414
intro 16415
dne 16416
intro 16417
intro 16418
gen 16419
gen 16420
gen 16421
gen 16422
mp 2479 14158 16423
intro 16424
imp 358 350
spec 206 5 3715
spec 16426 1 16427
mp 200 16428 3715
imp 1770 443
imp 132 191
imp 16431 89
imp 16430 16432
imp 16433 89
imp 16434 89
all 16435
imp 16436 89
spec 16435 1 3715
intro 3715
mp 2439 3715 16439
mp 117 3715 3715
intro 16441
dne 16442
intro 16443
mp 2440 16440 16444
intro 16445
mp 2443 16438 16446
intro 16447
mp 16437 3715 16448
intro 16449
gen 16450
mp 203 16429 16451
intro 16452
dne 16453
mp 2446 3715 16454
intro 16455
+ 1 0
= 16457 5
imp 204 16458
imp 108 890
imp 16460 89
imp 16459 16461
imp 16462 89
spec 2444 0 3715
+ 5 0
= 16465 1
spec 214 1 3715
spec 213 5 16467
mp 204 16468 3715
mp 108 16469 3715
add0 1
law 16471
subst 16466 1 5 16470 16472
intro 16473
mp 16459 3715 16474
refl 0
law 16476
intro 16477
mp 16460 16475 16478
intro 16479
mp 16463 16464 16480
intro 16481
mp 2446 3715 16482
intro 16483
mp 200 16456 16484
intro 16485
dne 16486
gen 16487
gen 16488
mp 2448 16425 16489
intro 16490
imp 2718 89
all 16492
imp 16493 89
imp 2436 16494
all 16495
imp 2335 89
all 16497
imp 16498 89
ind 2436
spec 16497 51 3715
mp 2368 16501 4170
intro 16502
mp 16499 16500 16503
imp 2811 89
all 16505
imp 16506 89
spec 16505 13194 3715
s 14296
+ 16509 1
= 16510 2786
imp 16511 89
all 16512
imp 16513 89
+ 2791 14296
= 17 16515
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
imp 16514 16520
imp 16521 89
imp 16522 89
imp 2784 16523
imp 16524 89
imp 16525 89
imp 247 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
imp 2748 16534
= 11423 857
imp 16536 89
all 16537
imp 16538 89
+ 862 11173
= 17 16540
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
imp 16539 16545
imp 16546 89
imp 16547 89
imp 4369 16548
imp 16549 89
imp 16550 89
imp 247 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
imp 3100 16559
all 16560
spec 2432 17 3715
spec 16561 5 16562
spec 16535 1 16563
mp 2399 16564 3715
mp 2429 16508 16565
intro 16566
mp 16507 3715 16567
intro 16568
gen 16569
mp 2435 3715 16570
intro 16571
dne 16572
intro 16573
gen 16574
mp 16496 16504 16575
gen 16576
mp 2438 16491 16577
intro 16578
s 14275
+ 16580 1
= 16581 6174
imp 16582 89
all 16583
imp 16584 89
+ 6179 14275
= 17 16586
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
imp 16585 16591
imp 16592 89
imp 16593 89
imp 11322 16594
imp 16595 89
imp 16596 89
imp 247 16597
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
all 16603
imp 16604 89
= 7 452
imp 16606 89
all 16607
imp 16608 89
* 1 452
+ 16610 5
= 583 16611
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
imp 16609 16616
imp 16617 89
imp 16618 266
imp 6169 16619
all 16620
all 16621
imp 16622 89
imp 16593 16623
imp 16624 89
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
all 16629
imp 599 266
imp 6472 16631
all 16632
all 16633
imp 16634 89
imp 6490 16635
imp 16636 89
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
all 16641
imp 16642 89
= 794 763
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 760 16648
imp 16649 89
imp 16650 266
imp 754 16651
all 16652
all 16653
imp 16654 89
imp 750 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
all 16663
all 16664
spec 786 5 3715
spec 16665 1 16666
spec 784 369 16667
spec 16643 4552 16668
s 14284
+ 16670 1
= 16671 6477
imp 16672 89
all 16673
imp 16674 89
+ 6482 14284
= 17 16676
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
imp 16675 16681
imp 16682 89
imp 16683 89
imp 11362 16684
imp 16685 89
imp 16686 89
imp 247 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
s 16040
+ 16696 1
= 16697 8495
imp 16698 89
all 16699
imp 16700 89
+ 8500 16040
= 17 16702
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
imp 16701 16707
imp 16708 89
imp 16709 89
imp 11097 16710
imp 16711 89
imp 16712 89
imp 247 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
= 112 240
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
imp 238 16726
imp 16727 89
= 435 4388
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 4387 16733
imp 16734 89
imp 11717 16735
imp 6472 16736
all 16737
all 16738
= 112 16676
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
imp 16675 16744
imp 16745 89
imp 16746 89
imp 16739 16747
imp 16748 89
imp 16749 89
imp 16728 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
spec 16719 5 3715
spec 16753 1 3715
s 13335
= 232 16758
imp 16759 89
all 16760
imp 16761 89
* 1 16758
+ 16763 51
= 127 16764
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
imp 16762 16769
imp 16770 89
= 302 844
imp 16772 89
all 16773
imp 16774 89
= 302 938
imp 16776 89
all 16777
imp 16778 89
* 51 127
s 16780
= 7 16781
imp 16782 89
all 16783
imp 16784 89
* 1 16781
+ 16786 5
= 435 16787
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
imp 16785 16792
imp 16793 89
= 7 11781
imp 16795 89
all 16796
imp 16797 89
+ 11786 5
= 112 16799
imp 16800 89
all 16801
imp 16802 89
imp 16803 89
imp 16798 16804
imp 16805 89
imp 16794 16806
imp 16779 16807
spec 16621 0 3715
spec 16808 51 16809
spec 306 435 3715
mp 16775 16810 16811
mp 16771 16812 3715
mp 247 3715 16813
= 5 590
imp 16815 89
* 270 435
s 16817
= 3073 16818
imp 16819 89
all 16820
imp 16821 89
* 1 16818
+ 16823 3071
= 583 16824
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
imp 16822 16829
imp 16830 89
+ 270 1
= 16832 903
imp 16833 89
all 16834
imp 16835 89
+ 9076 1
= 16837 1043
imp 16838 89
all 16839
imp 16840 89
* 9076 583
s 16842
= 7 16843
imp 16844 89
all 16845
imp 16846 89
* 1 16843
+ 16848 5
= 590 16849
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
imp 16847 16854
imp 16855 89
* 9076 127
s 16857
= 7 16858
imp 16859 89
all 16860
imp 16861 89
* 1 16858
+ 16863 5
= 435 16864
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
imp 16862 16869
imp 16870 89
imp 16856 16871
imp 16841 16872
imp 770 16618
imp 8490 16874
all 16875
spec 16876 6 3715
spec 16873 14322 16877
= 16837 6
imp 16879 89
all 16880
imp 16881 89
imp 11882 16882
spec 175 6 3715
spec 16883 590 16884
mp 969 16885 3715
mp 16836 16878 16886
= 736 794
imp 16888 89
all 16889
imp 16890 89
* 369 583
s 16892
= 7 16893
imp 16894 89
all 16895
imp 16896 89
* 1 16893
+ 16898 5
= 590 16899
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
imp 16897 16904
imp 16905 89
= 4383 16843
imp 16907 89
all 16908
imp 16909 89
+ 16848 4381
= 590 16911
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
imp 16910 16916
imp 16917 89
imp 16906 16918
imp 16891 16919
* 270 590
s 16921
= 4469 16922
imp 16923 89
all 16924
imp 16925 89
* 1 16922
+ 16927 4467
= 761 16928
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
imp 16926 16933
imp 16934 89
imp 770 16935
imp 898 16936
all 16937
spec 16938 5 3715
spec 16920 1 16939
mp 969 16940 3715
all 16876
imp 1917 804
all 16943
all 16944
= 736 1043
imp 16946 89
all 16947
imp 16948 89
imp 695 16906
imp 16949 16950
imp 16945 16951
* 168 794
s 16953
= 7 16954
imp 16955 89
all 16956
imp 16957 89
* 1 16954
+ 16959 5
= 894 16960
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
imp 16958 16965
imp 16966 89
imp 16967 770
imp 1583 16968
all 16969
all 16970
imp 16618 770
imp 8490 16972
imp 16971 16973
all 16974
* 168 894
s 16976
= 7 16977
imp 16978 89
all 16979
imp 16980 89
* 1 16977
+ 16982 5
= 1035 16983
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
imp 16981 16988
imp 16989 89
imp 16990 803
imp 582 16991
all 16992
all 16993
imp 599 803
imp 811 16995
imp 16994 16996
all 16997
all 16998
* 168 1035
s 17000
= 7 17001
imp 17002 89
all 17003
imp 17004 89
* 1 17001
+ 17006 5
= 1156 17007
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
imp 17005 17012
imp 17013 89
= 894 592
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
imp 589 17019
imp 17020 89
imp 17014 17021
imp 582 17022
all 17023
all 17024
= 761 714
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
imp 712 17030
imp 17031 89
imp 17032 16967
imp 811 17033
imp 17025 17034
all 17035
all 17036
all 17037
* 168 1156
s 17039
= 7 17040
imp 17041 89
all 17042
imp 17043 89
* 1 17040
+ 17045 5
= 1119 17046
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
imp 17044 17051
imp 17052 89
imp 17053 599
imp 582 17054
all 17055
all 17056
imp 818 16990
imp 811 17058
imp 17057 17059
all 17060
all 17061
all 17062
all 17063
= 1148 796
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
imp 793 17069
imp 17070 89
imp 17071 599
imp 582 17072
all 17073
all 17074
= 1156 592
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
imp 589 17080
imp 17081 89
imp 818 17082
imp 811 17083
imp 17075 17084
all 17085
all 17086
all 17087
all 17088
all 17089
spec 827 435 3715
spec 17090 127 17091
spec 17064 112 17092
spec 17038 17 17093
spec 16999 938 17094
spec 16975 5 17095
spec 16952 1 17096
mp 16942 17097 3715
mp 6169 17098 3715
mp 266 17099 3715
mp 16618 16941 17100
mp 16831 16887 17101
intro 17102
imp 9710 89
imp 17104 11882
imp 121 17105
spec 210 5 3715
spec 17106 590 17107
= 736 6
imp 17109 89
all 17110
imp 17111 89
imp 17112 121
spec 338 5 3715
spec 17113 590 17114
mp 6169 17115 3715
mp 9856 17108 17116
mp 16816 17117 3715
mp 969 17103 17118
mp 3085 3715 17119
intro 17120
* 17 894
s 17122
+ 17123 1
s 6
* 17125 127
s 17126
= 17124 17127
imp 17128 89
all 17129
imp 17130 89
* 1 17127
+ 17132 17122
= 435 17133
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
imp 17131 17138
imp 17139 89
subst 4514 5 590 3715 4516
* 1921 127
s 17142
= 4383 17143
imp 17144 89
all 17145
imp 17146 89
* 1 17143
+ 17148 4381
= 435 17149
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
imp 17147 17154
imp 17155 89
s 14265
= 7 17157
imp 17158 89
all 17159
imp 17160 89
* 1 17157
+ 17162 5
= 127 17163
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
imp 17161 17168
imp 17169 89
= 1097 17157
imp 17171 89
all 17172
imp 17173 89
+ 17162 590
= 127 17175
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
imp 17174 17180
imp 17181 89
s 14266
= 8929 17183
imp 17184 89
all 17185
imp 17186 89
* 1 17183
+ 17188 761
= 435 17189
imp 17190 89
all 17191
imp 17192 89
imp 17193 89
imp 17187 17194
imp 17195 89
= 7 17183
imp 17197 89
all 17198
imp 17199 89
+ 17188 5
= 435 17201
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
imp 17200 17206
imp 17207 89
= 590 1
imp 17208 17209
imp 17196 17210
= 169 14698
imp 17212 89
all 17213
imp 17214 89
* 1 14698
+ 17216 17
= 583 17217
imp 17218 89
all 17219
imp 17220 89
imp 17221 89
imp 17215 17222
imp 17223 89
= 7 14698
imp 17225 89
all 17226
imp 17227 89
+ 17216 5
= 583 17229
imp 17230 89
all 17231
imp 17232 89
imp 17233 89
imp 17228 17234
imp 17235 89
imp 17236 104
imp 17224 17237
all 17238
= 169 16893
imp 17240 89
all 17241
imp 17242 89
+ 16898 17
= 590 17244
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
imp 17243 17249
imp 17250 89
imp 16906 104
imp 17251 17252
all 17253
all 17254
= 761 533
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 531 17260
imp 17261 89
= 761 688
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
imp 687 17267
imp 17268 89
imp 17269 104
imp 17262 17270
all 17271
all 17272
all 17273
spec 701 112 3715
spec 17274 17 17275
spec 17255 590 17276
spec 17239 583 17277
spec 17211 1 17278
* 903 435
s 17280
= 1097 17281
imp 17282 89
all 17283
imp 17284 89
* 1 17281
+ 17286 590
= 583 17287
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
imp 17285 17292
imp 17293 89
= 8929 903
imp 17295 89
all 17296
imp 17297 89
= 9350 1043
imp 17299 89
all 17300
imp 17301 89
* 1043 583
s 17303
= 7 17304
imp 17305 89
all 17306
imp 17307 89
* 1 17304
+ 17309 5
= 590 17310
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
imp 17308 17315
imp 17316 89
imp 17317 17208
imp 17302 17318
spec 16876 590 3715
spec 17319 583 17320
spec 92 938 3715
mp 17298 17321 17322
mp 17294 17323 3715
mp 17182 17279 17324
= 169 496
imp 17326 89
all 17327
imp 17328 89
* 1 496
+ 17330 17
= 435 17331
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
imp 17329 17336
imp 17337 89
subst 17338 5 590 3715 3715
mp 17170 17325 17339
subst 17156 583 1 17340 3715
subst 17140 590 5 17141 17341
mp 3085 3715 17342
intro 17343
mp 16816 17121 17344
intro 17345
dne 17346
intro 17347
intro 17348
gen 17349
gen 17350
mp 11322 3715 17351
mp 16593 17352 3715
intro 17353
mp 16596 16814 17354
intro 17355
mp 16599 16757 17356
intro 17357
mp 16755 16756 17358
intro 17359
intro 17360
mp 16622 3715 3715
intro 17362
intro 17363
mp 16624 3715 17364
intro 17365
dne 17366
mp 16622 17361 17367
intro 17368
mp 16593 3715 3715
intro 17370
intro 17371
mp 16624 3715 17372
intro 17373
dne 17374
mp 16593 17369 17375
intro 17376
mp 16625 17377 3715
mp 16721 3715 17378
intro 17379
gen 17380
mp 16627 3715 17381
intro 17382
dne 17383
mp 16695 3715 17384
intro 17385
gen 17386
mp 16630 16669 17387
intro 17388
dne 17389
intro 17390
mp 750 3715 3715
intro 17392
intro 17393
mp 2389 3715 17394
intro 17395
dne 17396
mp 750 17391 17397
intro 17398
mp 2388 3715 3715
intro 17400
intro 17401
mp 2389 3715 17402
intro 17403
dne 17404
mp 2388 17399 17405
intro 17406
mp 2390 3715 3715
intro 17408
intro 17409
mp 2392 3715 17410
intro 17411
dne 17412
mp 2390 17407 17413
intro 17414
mp 2392 3715 12127
intro 17416
dne 17417
mp 247 17415 17418
intro 17419
mp 2393 17420 3715
mp 16605 3715 17421
intro 17422
gen 17423
mp 2395 3715 17424
intro 17425
dne 17426
mp 11319 3715 17427
intro 17428
gen 17429
mp 2398 3715 17430
intro 17431
dne 17432
intro 17433
gen 17434
gen 17435
gen 17436
mp 2433 16579 17437
intro 17438
= 51 240
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
imp 238 17444
imp 17445 89
= 51 259
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
imp 257 17451
imp 17452 89
s 5406
+ 17454 1
= 17455 272
imp 17456 89
all 17457
imp 17458 89
+ 277 5406
= 51 17460
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
imp 17459 17465
imp 17466 89
imp 17453 17467
imp 251 17468
all 17469
all 17470
imp 17446 89
imp 17471 17472
imp 17473 89
imp 17474 89
imp 17446 17475
imp 17476 89
imp 17477 89
all 17478
imp 17479 89
spec 2366 51 3715
s 4016
= 232 17482
imp 17483 89
all 17484
imp 17485 89
* 1 17482
+ 17487 51
= 51 17488
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
imp 17486 17493
imp 17494 89
* 168 51
s 17496
= 7 17497
imp 17498 89
all 17499
imp 17500 89
* 1 17497
+ 17502 5
= 51 17503
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
imp 17501 17508
imp 17509 89
s 2812
+ 17511 1
* 270 51
s 17513
= 17512 17514
imp 17515 89
all 17516
imp 17517 89
* 1 17514
+ 17519 2812
= 51 17520
imp 17521 89
all 17522
imp 17523 89
imp 17524 89
imp 17518 17525
imp 17526 89
imp 17510 17527
imp 251 17528
all 17529
all 17530
imp 17495 89
imp 17531 17532
imp 17533 89
imp 17534 89
imp 17495 17535
imp 17536 89
spec 17478 51 3715
+ 231 0
= 17539 17482
spec 17484 0 3715
= 17539 1
= 1 17482
= 17482 1
= 17482 193
refl 17482
law 17546
subst 17545 4016 51 4021 17547
subst 17544 231 3913 3994 17548
subst 17543 17482 3913 17549 17547
= 17539 16457
refl 17539
law 17552
subst 17551 231 3913 3994 17553
subst 17542 3964 3913 3968 17554
subst 17542 3913 17482 17550 17555
mp 17540 17541 17556
intro 17557
mp 17486 3715 17558
* 0 17482
+ 17560 51
= 51 17561
spec 17490 0 3715
= 1 17561
= 17561 1
+ 0 51
spec 3 51 3715
+ 1 51
= 17561 17568
= 17560 1
* 0 3913
spec 49 3913 3715
= 17560 48
refl 17560
law 17574
subst 17573 17482 3913 17549 17575
subst 17570 17571 0 17572 17576
refl 17561
law 17578
subst 17569 17560 0 17577 17579
subst 17565 17566 51 17567 17580
subst 17564 17561 51 17581 17579
mp 17562 17563 17582
intro 17583
mp 17492 17559 17584
intro 17585
mp 17495 3715 17586
= 169 17
imp 17588 89
all 17589
imp 17590 89
spec 181 5 3715
= 2 17
imp 17593 89
all 17594
imp 17595 89
= 736 0
imp 17597 89
all 17598
imp 17599 89
imp 97 11882
imp 17600 17601
spec 11895 0 11896
spec 17602 5 17603
mp 251 17604 3715
spec 97 5 3715
mp 17596 17605 17606
mp 17591 17592 17607
intro 17608
dne 17609
intro 17610
intro 17611
gen 17612
gen 17613
mp 17531 3715 17614
mp 17495 17615 17586
intro 17616
mp 17534 17587 17617
intro 17618
mp 17537 17538 17619
intro 17620
mp 17480 17481 17621
intro 17622
gen 17623
mp 2369 17439 17624
intro 17625
= 5 51
= 17 51
= 633 11781
imp 17629 89
all 17630
imp 17631 89
+ 11786 127
= 112 17633
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
imp 17632 17638
imp 17639 89
imp 16806 8262
imp 17640 17641
= 169 16758
imp 17643 89
all 17644
imp 17645 89
+ 16763 17
= 127 17647
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
imp 17646 17652
imp 17653 89
= 7 16758
imp 17655 89
all 17656
imp 17657 89
+ 16763 5
= 127 17659
imp 17660 89
all 17661
imp 17662 89
imp 17663 89
imp 17658 17664
imp 17665 89
imp 17666 104
imp 17654 17667
all 17668
= 583 533
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
imp 531 17674
imp 17675 89
= 583 688
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
imp 687 17681
imp 17682 89
imp 17683 104
imp 17676 17684
all 17685
all 17686
all 17687
spec 701 5 3715
spec 17688 1 17689
spec 699 0 17690
spec 17669 17 17691
spec 17642 51 17692
mp 1329 17693 3715
mp 247 17694 3715
intro 17695
mp 1329 3715 3715
intro 17697
intro 17698
mp 2325 3715 17699
intro 17700
dne 17701
mp 1329 17696 17702
intro 17703
mp 2324 3715 3715
intro 17705
intro 17706
mp 2325 3715 17707
intro 17708
dne 17709
mp 2324 17704 17710
intro 17711
mp 2326 3715 3715
intro 17713
intro 17714
mp 2328 3715 17715
intro 17716
dne 17717
mp 2326 17712 17718
intro 17719
mp 2328 3715 12127
intro 17721
dne 17722
mp 247 17720 17723
intro 17724
mp 2329 17725 3715
mp 17628 3715 17726
intro 17727
gen 17728
mp 2331 3715 17729
intro 17730
dne 17731
mp 17627 3715 17732
intro 17733
gen 17734
mp 2334 3715 17735
intro 17736
dne 17737
intro 17738
gen 17739
gen 17740
mp 2338 17626 17741
intro 17742
imp 251 1231
= 1233 435
imp 930 1291
imp 17746 89
imp 17747 89
imp 17745 17748
imp 17749 89
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
imp 17596 17762
imp 17763 89
imp 17744 17764
imp 17765 89
imp 17600 191
= 2 112
imp 17768 89
all 17769
imp 17770 89
= 1233 583
imp 1070 2270
imp 17773 89
imp 17774 89
imp 17772 17775
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
all 17787
imp 17788 89
imp 17771 17789
imp 17790 89
imp 17767 17791
imp 17792 89
= 5 55
imp 17793 17794
imp 301 17795
imp 9704 17796
imp 9749 2136
imp 17798 89
imp 17799 89
imp 1282 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
imp 17805 89
all 17806
imp 17807 89
imp 2291 2092
imp 1282 17809
imp 17808 17810
all 17811
= 1097 0
imp 17813 89
all 17814
imp 17815 89
imp 17816 191
= 2 590
imp 17818 89
all 17819
imp 17820 89
= 1233 894
imp 1147 2270
imp 17823 89
imp 17824 89
imp 17822 17825
imp 17826 89
imp 17827 89
all 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
imp 17821 17839
imp 17840 89
imp 17817 17841
imp 17842 89
imp 17843 2136
imp 17844 89
imp 17845 89
imp 1282 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
all 17852
imp 17853 89
imp 9693 2092
imp 1282 17855
imp 17854 17856
all 17857
all 17858
= 8929 583
imp 17860 89
all 17861
imp 17862 89
imp 17863 191
= 1104 761
imp 17865 89
all 17866
imp 17867 89
= 1109 1035
imp 8973 2113
imp 17870 89
imp 17871 89
imp 17869 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
all 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 17868 17886
imp 17887 89
imp 17864 17888
imp 17889 89
imp 17890 2136
imp 17891 89
imp 17892 89
imp 1094 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
= 2156 127
imp 17902 89
all 17903
imp 17904 89
imp 17905 191
= 1467 794
imp 2192 2070
imp 17908 89
imp 17909 89
imp 17907 17910
imp 17911 89
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
imp 7763 17924
imp 17925 89
imp 17906 17926
imp 17927 89
imp 17928 2092
imp 2066 17929
imp 17901 17930
all 17931
all 17932
all 17933
spec 2154 5 3715
spec 17934 0 17935
spec 17859 1 17936
spec 17812 51 17937
spec 17797 51 17938
mp 2302 17939 3715
mp 301 17940 3715
spec 1312 5 3715
mp 17766 17941 17942
subst 104 4016 51 4021 17943
intro 17944
gen 17945
gen 17946
mp 2305 17743 17947
intro 17948
+ 13335 1
= 17950 17
imp 17951 89
all 17952
imp 17953 89
= 113 13335
imp 17955 89
all 17956
imp 17957 89
= 128 16780
imp 17959 89
all 17960
imp 17961 89
+ 16780 1
= 17963 5
imp 17964 89
all 17965
imp 17966 89
imp 17967 706
imp 17962 17968
spec 9248 11780 9249
spec 17969 5 17970
= 17 11780
imp 8262 706
spec 110 17 3715
spec 17973 11780 17974
= 1 13335
refl 11780
law 17977
subst 17976 11780 17 13346 17978
mp 17972 17975 17979
mp 17958 17971 17980
= 13210 17
imp 17982 89
all 17983
imp 17984 89
= 17950 2812
imp 17986 89
all 17987
imp 17988 89
= 17963 4552
imp 17990 89
all 17991
imp 17992 89
= 13964 5
imp 17994 89
all 17995
imp 17996 89
imp 17997 17967
imp 17993 17998
* 51 435
+ 18000 1
= 18001 17
imp 18002 89
all 18003
imp 18004 89
= 18001 5
imp 18006 89
all 18007
imp 18008 89
imp 108 18009
imp 18005 18010
all 18011
spec 125 11780 3715
spec 18012 13194 18013
spec 17999 5 18014
= 113 112
imp 18016 89
all 18017
imp 18018 89
= 17963 69
imp 18020 89
all 18021
imp 18022 89
imp 706 18023
imp 311 18024
+ 11780 1
= 18026 148
imp 18027 89
all 18028
imp 18029 89
imp 108 18030
imp 564 18031
all 18032
all 18033
spec 157 51 3715
spec 18034 1 18035
spec 18033 17 18036
spec 18025 17 18037
mp 315 18038 14225
spec 92 17 3715
mp 18019 18039 18040
mp 17989 18015 18041
= 13194 5
= 2812 1
imp 18044 17997
spec 110 13194 3715
spec 18045 5 18046
imp 2134 2821
imp 18048 89
imp 18049 89
imp 1094 18050
imp 18051 89
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
all 18056
imp 18057 89
imp 9336 2136
imp 18059 89
imp 18060 89
imp 1820 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 2240 2092
imp 965 18070
imp 18069 18071
imp 9444 12360
imp 18073 89
imp 18074 89
imp 1538 18075
imp 18076 89
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
imp 2134 2820
imp 1094 18084
imp 18083 18085
all 18086
imp 9336 2092
imp 1820 18088
imp 11015 18089
all 18090
all 18091
= 10234 583
imp 18093 89
all 18094
imp 18095 89
imp 18096 191
= 1104 1035
imp 18098 89
all 18099
imp 18100 89
= 1109 1148
imp 10280 2113
imp 18103 89
imp 18104 89
imp 18102 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
all 18111
imp 18112 89
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
imp 18101 18119
imp 18120 89
imp 18097 18121
imp 18122 89
imp 18123 2136
imp 18124 89
imp 18125 89
imp 1094 18126
imp 18127 89
imp 18128 89
all 18129
imp 18130 89
imp 18131 89
all 18132
imp 18133 89
imp 9825 2092
imp 2066 18135
imp 18134 18136
all 18137
all 18138
all 18139
spec 2154 127 3715
spec 18140 112 18141
spec 18092 5 18142
spec 18087 1 18143
spec 18072 17 18144
mp 18058 18145 3715
mp 999 18146 3715
mp 2511 18147 3715
subst 4514 5 13194 18148 4516
mp 18043 18047 18149
mp 17985 18042 18150
mp 17954 17981 18151
mp 117 3715 18152
intro 18153
gen 18154
mp 14192 14193 18155
intro 18156
dne 18157
intro 18158
intro 18159
gen 18160
gen 18161
gen 18162
gen 18163
mp 2257 17949 18164
intro 18165
= 64 4703
= 2156 905
imp 18168 89
all 18169
imp 18170 89
+ 910 583
= 17 18172
imp 18173 89
all 18174
imp 18175 89
imp 18176 89
imp 18171 18177
imp 18178 89
imp 18179 89
imp 901 18180
imp 18181 89
imp 18182 89
imp 247 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 14931 9710
imp 1070 18192
imp 13587 104
imp 1538 18194
all 18195
spec 1441 435 3715
spec 18196 5 18197
spec 18193 112 18198
mp 1094 18199 3715
mp 18191 18200 3715
subst 4514 5 112 18201 4516
= 5396 4703
imp 1101 2480
imp 1184 2487
imp 18205 89
imp 18206 89
imp 1147 18207
imp 18208 89
imp 18209 89
imp 1110 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
all 18222
imp 18223 89
imp 1108 18224
imp 18225 89
imp 18204 18226
imp 18227 89
imp 9336 104
imp 12359 18229
imp 9354 1461
imp 9420 1544
imp 18232 89
imp 18233 89
imp 9396 18234
imp 18235 89
imp 18236 89
imp 9362 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
all 18246
imp 18247 89
imp 18248 89
all 18249
imp 18250 89
imp 9360 18251
imp 18252 89
imp 18231 18253
imp 18254 89
imp 9444 104
imp 18255 18256
all 18257
imp 10828 1461
imp 9503 1823
imp 18260 89
imp 18261 89
imp 10834 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 10833 18276
imp 18277 89
imp 18259 18278
imp 18279 89
imp 10855 104
imp 18280 18281
all 18282
all 18283
spec 1874 583 3715
spec 18284 435 18285
spec 18258 1 18286
spec 18230 17 18287
mp 2134 18288 3715
mp 18228 18289 3715
subst 4294 1 17 18290 4314
refl 419
law 18292
subst 18203 17 1 18291 18293
subst 18167 112 5 18202 18294
subst 9913 59 419 18295 3715
intro 18296
mp 2135 3715 3715
intro 18298
intro 18299
mp 2137 3715 18300
intro 18301
dne 18302
mp 2135 18297 18303
intro 18304
mp 2134 3715 3715
intro 18306
intro 18307
mp 2137 3715 18308
intro 18309
dne 18310
mp 2134 18305 18311
intro 18312
mp 2138 3715 3715
intro 18314
intro 18315
mp 2140 3715 18316
intro 18317
dne 18318
mp 2138 18313 18319
intro 18320
mp 1094 3715 3715
intro 18322
intro 18323
mp 2140 3715 18324
intro 18325
dne 18326
mp 1094 18321 18327
intro 18328
mp 2141 18329 3715
mp 12246 3715 18330
intro 18331
gen 18332
mp 2143 3715 18333
intro 18334
dne 18335
mp 12211 3715 18336
intro 18337
gen 18338
mp 2146 3715 18339
intro 18340
dne 18341
intro 18342
intro 18343
intro 18344
gen 18345
gen 18346
gen 18347
gen 18348
gen 18349
mp 2155 18166 18350
intro 18351
spec 888 1 3715
imp 2251 89
all 18354
imp 18355 89
imp 1869 89
all 18357
= 902 17
imp 18359 89
all 18360
imp 18361 89
imp 18362 191
= 25 435
imp 18364 89
all 18365
imp 18366 89
= 1033 761
imp 1503 1735
imp 18369 89
imp 18370 89
imp 18368 18371
imp 18372 89
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
all 18383
imp 18384 89
imp 18367 18385
imp 18386 89
imp 18363 18387
imp 18388 89
imp 18389 89
all 18390
imp 18391 89
spec 2041 17 3715
spec 18392 5 18393
imp 9190 89
= 419 59
imp 18396 89
imp 2240 18397
imp 18398 89
imp 18399 89
imp 965 18400
imp 18401 89
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
spec 9189 59 3715
= 902 974
imp 18410 89
all 18411
imp 18412 89
+ 979 435
= 17 18414
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 18413 18419
imp 18420 89
imp 18421 89
imp 972 18422
imp 18423 89
imp 18424 89
imp 247 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
= 69 70
imp 18434 89
imp 2091 18435
imp 18436 89
imp 18437 89
imp 18433 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
spec 18406 5 3715
= 59 59
imp 18445 89
imp 1869 18446
imp 18447 89
imp 18448 89
imp 1437 18449
imp 18450 89
spec 18441 1 3715
mp 1437 3715 3715
mp 1869 3715 3715
mp 18445 18454 5202
intro 18455
mp 18448 18453 18456
intro 18457
mp 18451 18452 18458
intro 18459
mp 18443 18444 18460
intro 18461
mp 18408 18409 18462
intro 18463
mp 18395 3715 18464
intro 18465
gen 18466
mp 18358 18394 18467
intro 18468
dne 18469
mp 18356 3715 18470
intro 18471
gen 18472
mp 887 18353 18473
intro 18474
dne 18475
gen 18476
gen 18477
mp 2109 18352 18478
intro 18479
= 16837 17
imp 18481 89
all 18482
imp 18483 89
imp 18484 191
= 25 369
imp 18486 89
all 18487
imp 18488 89
= 1033 844
= 902 1923
imp 18491 89
all 18492
imp 18493 89
+ 1928 435
= 17 18495
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
imp 18494 18500
imp 18501 89
imp 18502 89
imp 1920 18503
imp 18504 89
imp 18505 89
imp 247 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
imp 18514 1735
imp 18515 89
imp 18516 89
imp 18490 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
all 18529
imp 18530 89
imp 18489 18531
imp 18532 89
imp 18485 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
all 18538
imp 2041 18539
all 18540
imp 311 191
imp 8814 89
all 18543
imp 18544 89
= 1033 0
= 902 234
imp 18547 89
all 18548
imp 18549 89
+ 239 435
= 17 18551
imp 18552 89
all 18553
imp 18554 89
imp 18555 89
imp 18550 18556
imp 18557 89
imp 18558 89
imp 289 18559
imp 18560 89
imp 18561 89
imp 247 18562
imp 18563 89
imp 18564 89
all 18565
imp 18566 89
imp 18567 89
all 18568
imp 18569 89
imp 18570 1735
imp 18571 89
imp 18572 89
imp 18546 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
all 18582
imp 18583 89
imp 18584 89
all 18585
imp 18586 89
imp 18545 18587
imp 18588 89
imp 18542 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
all 18594
ind 2041
imp 315 890
imp 216 89
all 18598
imp 18599 89
= 892 0
imp 18570 1008
imp 18602 89
imp 18603 89
imp 18601 18604
imp 18605 89
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
all 18613
imp 18614 89
imp 18615 89
all 18616
imp 18617 89
imp 18600 18618
imp 18619 89
imp 18597 18620
imp 18621 89
spec 18592 0 3715
imp 315 18622
spec 1031 0 3715
spec 18624 1 18625
imp 14205 315
imp 97 18627
spec 210 0 3715
spec 18628 1 18629
spec 97 1 3715
mp 97 18630 18631
subst 191 0 1 3715 16477
mp 191 3715 18633
intro 18634
mp 14205 18632 18635
mp 315 18626 18636
mp 18622 18623 18637
intro 18638
mp 18594 3715 18639
intro 18640
imp 315 1231
imp 18570 1880
imp 18643 89
imp 18644 89
imp 18601 18645
imp 18646 89
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
all 18651
imp 18652 89
imp 18653 89
all 18654
imp 18655 89
imp 18656 89
all 18657
imp 18658 89
imp 18600 18659
imp 18660 89
imp 18642 18661
imp 18662 89
spec 18592 51 3715
subst 4294 1 0 3715 4314
spec 1312 0 3715
subst 18663 0 1 18665 18666
mp 18663 18664 18667
intro 18668
mp 18594 3715 18669
intro 18670
mp 192 18641 18671
intro 18672
dne 18673
gen 18674
mp 18595 18596 18675
spec 198 1 3715
mp 192 18677 3715
imp 2932 191
imp 2007 1848
imp 18680 89
imp 18681 89
imp 2938 18682
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
imp 2937 18696
imp 18697 89
imp 18679 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
imp 11888 191
= 1033 590
imp 1796 1735
imp 18706 89
imp 18707 89
imp 18705 18708
imp 18709 89
imp 18710 89
all 18711
imp 18712 89
imp 18713 89
all 18714
imp 18715 89
imp 18716 89
all 18717
imp 18718 89
imp 18719 89
all 18720
imp 18721 89
imp 7749 18722
imp 18723 89
imp 18704 18724
imp 18725 89
imp 18726 89
all 18727
spec 18392 1 3715
imp 5786 191
imp 1685 2070
imp 18731 89
imp 18732 89
imp 5792 18733
imp 18734 89
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
all 18739
imp 18740 89
imp 18741 89
all 18742
imp 18743 89
imp 18744 89
all 18745
imp 18746 89
imp 5791 18747
imp 18748 89
imp 18730 18749
imp 18750 89
imp 18751 89
all 18752
imp 18753 89
= 902 369
imp 18755 89
all 18756
imp 18757 89
imp 18758 191
= 736 435
imp 18760 89
all 18761
imp 18762 89
= 1912 761
imp 1503 1951
imp 18765 89
imp 18766 89
imp 18764 18767
imp 18768 89
imp 18769 89
all 18770
imp 18771 89
imp 18772 89
all 18773
imp 18774 89
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
all 18779
imp 18780 89
imp 18763 18781
imp 18782 89
imp 18759 18783
imp 18784 89
imp 18785 89
all 18786
imp 16303 89
all 18788
imp 18789 89
spec 18790 6 3715
imp 5848 191
imp 5890 2219
imp 18793 89
imp 18794 89
imp 5854 18795
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
imp 18800 89
all 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 5853 18809
imp 18810 89
imp 18792 18811
imp 18812 89
imp 18813 89
all 18814
imp 18815 89
imp 5786 216
imp 1538 1692
imp 18818 89
imp 18819 89
imp 1685 18820
imp 18821 89
imp 18822 89
imp 5792 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 18834 89
all 18835
imp 18836 89
imp 5791 18837
imp 18838 89
imp 18817 18839
imp 18840 89
spec 18814 8 3715
= 5844 5
imp 18843 89
all 18844
imp 18845 89
imp 18846 13857
= 8 844
imp 18848 89
all 18849
imp 18850 89
= 892 1043
imp 965 13865
imp 18853 89
imp 18854 89
imp 5890 18855
imp 18856 89
imp 18857 89
imp 18852 18858
imp 18859 89
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
all 18864
imp 18865 89
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18851 18872
imp 18873 89
imp 18847 18874
imp 18875 89
subst 11084 112 168 3715 11260
= 902 112
imp 18878 89
all 18879
imp 18880 89
imp 18881 1461
= 1771 761
imp 1503 1823
imp 18884 89
imp 18885 89
imp 18883 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
imp 18891 89
all 18892
imp 18893 89
imp 18894 89
all 18895
imp 18896 89
imp 18897 89
all 18898
imp 18899 89
imp 7753 18900
imp 18901 89
imp 18882 18902
imp 18903 89
imp 17905 2480
imp 2192 2490
imp 18906 89
imp 18907 89
imp 17907 18908
imp 18909 89
imp 18910 89
all 18911
imp 18912 89
imp 18913 89
all 18914
imp 18915 89
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
all 18920
imp 18921 89
imp 7763 18922
imp 18923 89
imp 18905 18924
imp 18925 89
= 2156 632
imp 18927 89
all 18928
imp 18929 89
imp 18930 191
= 633 583
imp 18932 89
all 18933
imp 18934 89
= 1578 794
imp 2192 1621
imp 18937 89
imp 18938 89
imp 18936 18939
imp 18940 89
imp 18941 89
all 18942
imp 18943 89
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
imp 18935 18953
imp 18954 89
imp 18931 18955
imp 18956 89
= 5844 632
imp 18958 89
all 18959
imp 18960 89
imp 18961 8814
= 633 844
imp 18963 89
all 18964
imp 18965 89
= 1578 1043
imp 1614 8821
imp 18968 89
imp 18969 89
imp 5890 18970
imp 18971 89
imp 18972 89
imp 18967 18973
imp 18974 89
imp 18975 89
all 18976
imp 18977 89
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
imp 18966 18987
imp 18988 89
imp 18962 18989
imp 18990 89
imp 18957 18991
imp 18926 18992
= 1097 435
imp 18994 89
all 18995
imp 18996 89
imp 18997 1461
= 2162 590
imp 18999 89
all 19000
imp 19001 89
= 2167 894
imp 1147 3545
imp 19004 89
imp 19005 89
imp 19003 19006
imp 19007 89
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
all 19012
imp 19013 89
imp 19014 89
all 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 19002 19020
imp 19021 89
imp 18998 19022
imp 19023 89
= 1097 634
imp 19025 89
all 19026
imp 19027 89
imp 19028 191
= 902 590
imp 19030 89
all 19031
imp 19032 89
= 7045 894
imp 1147 7217
imp 19035 89
imp 19036 89
imp 19034 19037
imp 19038 89
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
all 19046
imp 19047 89
imp 19048 89
all 19049
imp 19050 89
imp 19033 19051
imp 19052 89
imp 19029 19053
imp 19054 89
= 5930 634
imp 19056 89
all 19057
imp 19058 89
imp 19059 216
= 902 938
imp 19061 89
all 19062
imp 19063 89
= 7045 1511
imp 7108 1692
imp 19066 89
imp 19067 89
imp 5976 19068
imp 19069 89
imp 19070 89
imp 19065 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
all 19083
imp 19084 89
imp 19064 19085
imp 19086 89
imp 19060 19087
imp 19088 89
imp 19055 19089
imp 19024 19090
all 19091
spec 9051 17 9052
spec 19092 5 19093
spec 18993 1 19094
mp 18904 19095 3715
mp 18785 19096 3715
subst 18876 168 112 18877 19097
mp 18841 18842 19098
intro 19099
mp 18816 3715 19100
intro 19101
gen 19102
mp 18787 18791 19103
intro 19104
dne 19105
mp 18754 3715 19106
intro 19107
gen 19108
mp 18728 18729 19109
intro 19110
dne 19111
mp 18703 3715 19112
intro 19113
gen 19114
mp 196 18678 19115
intro 19116
dne 19117
mp 18538 3715 19118
intro 19119
= 16832 5
imp 19121 89
all 19122
imp 19123 89
imp 19124 1231
= 8 168
imp 19126 89
all 19127
imp 19128 89
= 892 634
imp 8490 286
all 19131
all 19132
= 902 8495
imp 19134 89
all 19135
imp 19136 89
+ 8500 435
= 17 19138
imp 19139 89
all 19140
imp 19141 89
imp 19142 89
imp 19137 19143
imp 19144 89
imp 19145 89
imp 19133 19146
imp 19147 89
imp 19148 89
imp 247 19149
imp 19150 89
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
all 19155
imp 19156 89
imp 19157 1880
imp 19158 89
imp 19159 89
imp 19130 19160
imp 19161 89
imp 19162 89
all 19163
imp 19164 89
imp 19165 89
all 19166
imp 19167 89
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
imp 19129 19174
imp 19175 89
imp 19125 19176
imp 19177 89
spec 18536 51 3715
= 16837 5
imp 19180 89
all 19181
imp 19182 89
imp 19183 1231
= 8 369
imp 19185 89
all 19186
imp 19187 89
= 892 844
imp 18514 1880
imp 19190 89
imp 19191 89
imp 19189 19192
imp 19193 89
imp 19194 89
all 19195
imp 19196 89
imp 19197 89
all 19198
imp 19199 89
imp 19200 89
all 19201
imp 19202 89
imp 19203 89
all 19204
imp 19205 89
imp 19188 19206
imp 19207 89
imp 19184 19208
imp 19209 89
spec 1312 6 3715
subst 19210 0 1 18665 19211
mp 19178 19179 19212
intro 19213
mp 18538 3715 19214
intro 19215
mp 192 19120 19216
intro 19217
dne 19218
gen 19219
intro 19220
gen 19221
mp 18541 18676 19222
mp 2042 18480 19223
intro 19224
imp 11597 89
= 17 112
imp 19227 89
imp 8262 89
imp 19229 11892
imp 706 19230
spec 210 17 3715
spec 19231 112 19232
mp 1770 19233 14172
subst 8071 17 112 3715 8461
mp 11597 3715 19235
intro 19236
mp 19228 19234 19237
+ 632 5
= 19239 435
imp 19240 13943
+ 634 17
= 19242 583
imp 19243 8927
all 19244
+ 844 17
= 19246 590
= 6589 938
imp 19248 89
all 19249
imp 19250 89
imp 19251 216
= 1097 903
imp 19253 89
all 19254
imp 19255 89
= 12717 1476
imp 12742 1692
imp 19258 89
imp 19259 89
imp 6636 19260
imp 19261 89
imp 19262 89
imp 19257 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
imp 19256 19277
imp 19278 89
imp 19252 19279
imp 19280 89
imp 12766 19281
imp 12359 19282
imp 19247 19283
all 19284
all 19285
= 1455 761
imp 9798 1461
imp 9396 1547
imp 19289 89
imp 19290 89
imp 9804 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
all 19303
imp 19304 89
imp 9803 19305
imp 19306 89
imp 19288 19307
imp 19308 89
= 9350 632
imp 19310 89
all 19311
imp 19312 89
imp 19313 191
= 633 794
imp 19315 89
all 19316
imp 19317 89
= 1578 1156
imp 9396 1621
imp 19320 89
imp 19321 89
imp 19319 19322
imp 19323 89
imp 19324 89
all 19325
imp 19326 89
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
all 19334
imp 19335 89
imp 19318 19336
imp 19337 89
imp 19314 19338
imp 19339 89
imp 7002 216
imp 6743 1695
imp 19342 89
imp 19343 89
imp 7008 19344
imp 19345 89
imp 19346 89
all 19347
imp 19348 89
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
all 19353
imp 19354 89
imp 19355 89
all 19356
imp 19357 89
imp 7007 19358
imp 19359 89
imp 19341 19360
imp 19361 89
imp 19340 19362
imp 19309 19363
imp 19287 19364
all 19365
all 19366
all 19367
spec 1723 127 3715
spec 19368 112 19369
spec 19286 1 19370
spec 19245 17 19371
spec 19241 5 19372
mp 1908 19373 3715
mp 2511 19374 3715
mp 2536 19375 3715
mp 13889 3715 19376
intro 19377
gen 19378
mp 1910 19238 19379
intro 19380
dne 19381
mp 2031 3715 19382
intro 19383
= 1 18
= 13 51
= 736 112
imp 19387 89
all 19388
imp 19389 89
imp 19390 1231
= 1771 583
imp 1820 1288
imp 19393 89
imp 19394 89
imp 1070 19395
imp 19396 89
imp 19397 89
imp 19392 19398
imp 19399 89
imp 19400 89
all 19401
imp 19402 89
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
imp 18019 19412
imp 19413 89
imp 19391 19414
imp 19415 89
imp 19390 1461
imp 1070 1823
imp 19418 89
imp 19419 89
imp 19392 19420
imp 19421 89
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
all 19432
imp 19433 89
imp 18019 19434
imp 19435 89
imp 19417 19436
imp 19437 89
= 633 127
imp 19439 89
all 19440
imp 19441 89
imp 19442 2480
= 128 127
imp 19444 89
all 19445
imp 19446 89
= 1467 590
imp 1796 2490
imp 19449 89
imp 19450 89
imp 19448 19451
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 19459 89
all 19460
imp 19461 89
imp 19462 89
all 19463
imp 19464 89
imp 19447 19465
imp 19466 89
imp 19443 19467
imp 19468 89
imp 19442 191
imp 1796 2070
imp 19471 89
imp 19472 89
imp 19448 19473
imp 19474 89
imp 19475 89
all 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 19447 19487
imp 19488 89
imp 19470 19489
imp 19490 89
imp 19491 9710
imp 19469 19492
= 902 435
imp 19494 89
all 19495
imp 19496 89
imp 19497 1461
= 2162 435
imp 19499 89
all 19500
imp 19501 89
= 2167 761
imp 1503 3545
imp 19504 89
imp 19505 89
imp 19503 19506
imp 19507 89
imp 19508 89
all 19509
imp 19510 89
imp 19511 89
all 19512
imp 19513 89
imp 19514 89
all 19515
imp 19516 89
imp 19517 89
all 19518
imp 19519 89
imp 19502 19520
imp 19521 89
imp 19498 19522
imp 19523 89
imp 19497 191
imp 1503 2219
imp 19526 89
imp 19527 89
imp 19503 19528
imp 19529 89
imp 19530 89
all 19531
imp 19532 89
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
all 19537
imp 19538 89
imp 19539 89
all 19540
imp 19541 89
imp 19502 19542
imp 19543 89
imp 19525 19544
imp 19545 89
imp 19546 104
imp 19524 19547
all 19548
= 2156 112
imp 19550 89
all 19551
imp 19552 89
imp 19553 1461
= 113 583
imp 19555 89
all 19556
imp 19557 89
= 1771 794
imp 2192 1823
imp 19560 89
imp 19561 89
imp 19559 19562
imp 19563 89
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
all 19568
imp 19569 89
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
all 19574
imp 19575 89
imp 19558 19576
imp 19577 89
imp 19554 19578
imp 19579 89
imp 19553 191
imp 2192 1848
imp 19582 89
imp 19583 89
imp 19559 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
all 19590
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 19558 19598
imp 19599 89
imp 19581 19600
imp 19601 89
imp 19602 104
imp 19580 19603
all 19604
all 19605
spec 1874 17 3715
spec 19606 17 19607
spec 19549 5 19608
spec 19493 51 19609
subst 6059 112 17 3715 3715
mp 19438 19610 19611
spec 1901 17 3715
mp 19416 19612 19613
subst 4514 5 51 19614 4516
= 302 51
imp 1642 191
imp 1572 19617
spec 16306 168 16307
spec 19618 1 19619
= 7 632
imp 19621 89
all 19622
imp 19623 89
subst 11084 112 17 3715 11260
spec 92 168 3715
subst 19624 17 112 19625 19626
mp 1906 19620 19627
mp 1972 19628 3715
subst 4294 1 0 19629 4314
subst 19616 0 1 19630 3985
subst 19386 51 5 19615 19631
subst 19385 8 51 19632 7718
imp 19624 1231
= 1578 127
imp 1614 1288
imp 19636 89
imp 19637 89
imp 1258 19638
imp 19639 89
imp 19640 89
imp 19635 19641
imp 19642 89
imp 19643 89
all 19644
imp 19645 89
imp 19646 89
all 19647
imp 19648 89
imp 19649 89
all 19650
imp 19651 89
imp 19652 89
all 19653
imp 19654 89
imp 11892 19655
imp 19656 89
imp 19634 19657
imp 19658 89
= 369 193
refl 168
law 19661
subst 19660 17 112 19625 19662
spec 1901 168 3715
subst 19659 168 369 19663 19664
subst 16337 51 8 19633 19665
mp 2031 3715 19666
intro 19667
mp 19226 19384 19668
intro 19669
dne 19670
mp 2031 3715 19671
intro 19672
= 13 0
= 2 0
= 113 369
imp 19676 89
all 19677
imp 19678 89
imp 706 14163
imp 1460 19680
imp 108 13691
imp 16276 19682
all 19683
spec 125 369 3715
spec 19684 17 19685
spec 19681 168 19686
mp 1765 19687 3715
spec 102 17 3715
mp 19679 19688 19689
mp 1906 19620 19690
mp 1972 19691 3715
subst 4294 1 0 19692 4314
add0 0
law 19694
subst 19675 0 1 19693 19695
subst 19674 0 5 16312 19696
subst 19385 8 0 19697 7718
= 1644 5
imp 19699 89
all 19700
imp 19701 89
imp 19702 890
= 8 634
imp 19704 89
all 19705
imp 19706 89
= 892 903
imp 1685 1008
imp 19709 89
imp 19710 89
imp 19708 19711
imp 19712 89
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
all 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
imp 19707 19725
imp 19726 89
imp 19703 19727
imp 19728 89
imp 19702 19729
spec 1031 369 3715
spec 19730 168 19731
mp 1977 19732 16384
subst 16337 0 8 19698 19733
mp 2031 3715 19734
intro 19735
mp 14159 19673 19736
intro 19737
dne 19738
intro 19739
intro 19740
gen 19741
gen 19742
gen 19743
gen 19744
mp 2037 19225 19745
intro 19746
imp 17591 1231
= 25 17
imp 19749 89
all 19750
imp 19751 89
= 1033 435
imp 1094 1288
imp 19754 89
imp 19755 89
imp 930 19756
imp 19757 89
imp 19758 89
imp 19753 19759
imp 19760 89
imp 19761 89
all 19762
imp 19763 89
imp 19764 89
all 19765
imp 19766 89
imp 19767 89
all 19768
imp 19769 89
imp 19770 89
all 19771
imp 19772 89
imp 19752 19773
imp 19774 89
imp 19748 19775
imp 19776 89
* 52 51
= 19778 1
= 16465 5
= 4613 17
= 1283 5
imp 19782 19416
imp 1341 19783
imp 1437 19784
imp 1437 19785
imp 19781 19786
= 4615 112
imp 19442 1231
imp 1538 1288
imp 19790 89
imp 19791 89
imp 1796 19792
imp 19793 89
imp 19794 89
imp 19448 19795
imp 19796 89
imp 19797 89
all 19798
imp 19799 89
imp 19800 89
all 19801
imp 19802 89
imp 19803 89
all 19804
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 19447 19809
imp 19810 89
imp 19789 19811
imp 19812 89
imp 1284 19813
imp 1341 19814
imp 2066 19815
imp 18433 19816
imp 19788 19817
all 19818
= 6068 127
imp 19497 1231
imp 2216 1288
imp 19822 89
imp 19823 89
imp 1503 19824
imp 19825 89
imp 19826 89
imp 19503 19827
imp 19828 89
imp 19829 89
all 19830
imp 19831 89
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
all 19839
imp 19840 89
imp 19502 19841
imp 19842 89
imp 19821 19843
imp 19844 89
imp 1284 19845
imp 1341 19846
imp 965 19847
imp 1258 19848
imp 19820 19849
all 19850
all 19851
= 2156 583
imp 19853 89
all 19854
imp 19855 89
imp 19856 1231
= 1104 583
imp 19858 89
all 19859
imp 19860 89
= 1109 794
imp 1184 1288
imp 19863 89
imp 19864 89
imp 2192 19865
imp 19866 89
imp 19867 89
imp 19862 19868
imp 19869 89
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
all 19880
imp 19881 89
imp 19861 19882
imp 19883 89
imp 19857 19884
imp 19885 89
imp 1284 19886
imp 999 19887
imp 1094 19888
imp 930 19889
imp 19753 19890
all 19891
all 19892
all 19893
= 1097 590
imp 19895 89
all 19896
imp 19897 89
imp 19898 1102
= 9282 590
imp 19900 89
all 19901
imp 19902 89
= 9287 894
imp 9312 1190
imp 19905 89
imp 19906 89
imp 1147 19907
imp 19908 89
imp 19909 89
imp 19904 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
all 19922
imp 19923 89
imp 19903 19924
imp 19925 89
imp 19899 19926
imp 19927 89
imp 1096 19928
imp 999 19929
imp 1820 19930
imp 1070 19931
imp 19392 19932
all 19933
all 19934
all 19935
all 19936
imp 17863 1102
imp 8973 1193
imp 19939 89
imp 19940 89
imp 17869 19941
imp 19942 89
imp 19943 89
all 19944
imp 19945 89
imp 19946 89
all 19947
imp 19948 89
imp 19949 89
all 19950
imp 19951 89
imp 19952 89
all 19953
imp 19954 89
imp 17868 19955
imp 19956 89
imp 19938 19957
imp 19958 89
imp 1096 19959
imp 999 19960
imp 1094 19961
imp 1796 19962
imp 18705 19963
all 19964
all 19965
all 19966
all 19967
all 19968
spec 1225 5 3715
spec 19969 5 19970
spec 19937 51 19971
spec 19894 0 19972
spec 19852 1 19973
spec 19819 1 19974
spec 19787 51 19975
add0 5
law 19977
mp 19780 19976 19978
mp 843 19979 3715
mp 843 19980 3715
mp 301 19981 3715
* 2844 51
= 19983 1
= 19983 52
refl 19778
law 19986
subst 19985 52 1 13261 19987
subst 19984 52 1 13261 19988
mp 19779 19982 19989
mp 19777 3715 19990
intro 19991
gen 19992
mp 887 18353 19993
intro 19994
dne 19995
gen 19996
mp 1902 19747 19997
intro 19998
= 127 112
= 435 127
= 583 435
* 583 193
* 435 193
= 20003 20004
* 590 193
= 20006 20003
= 590 583
imp 20007 20008
* 761 193
= 20010 221
= 761 5
imp 20011 20012
all 20013
spec 229 583 3715
spec 20014 435 20015
spec 20009 1 20016
= 11088 4594
* 590 419
= 20019 1
* 435 69
* 69 435
* 419 583
= 20023 1
* 583 419
= 1 20025
= 20025 1
= 20025 4594
refl 20021
law 20029
subst 20028 69 9872 12634 20030
subst 20027 14288 14274 14452 20031
subst 20026 20021 14274 20032 20030
= 20023 5265
refl 20022
law 20035
subst 20034 69 9872 12634 20036
subst 20024 14538 14274 14582 20037
subst 20024 14274 20021 20033 20038
= 1 20023
imp 9354 6816
imp 9420 6864
imp 20042 89
imp 20043 89
imp 9396 20044
imp 20045 89
imp 20046 89
imp 9362 20047
imp 20048 89
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 20058 89
all 20059
imp 20060 89
imp 9360 20061
imp 20062 89
imp 20041 20063
imp 20064 89
imp 10162 6895
imp 10194 6943
imp 20067 89
imp 20068 89
imp 9503 20069
imp 20070 89
imp 20071 89
imp 10170 20072
imp 20073 89
imp 20074 89
all 20075
imp 20076 89
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
imp 20083 89
all 20084
imp 20085 89
imp 10168 20086
imp 20087 89
imp 20066 20088
imp 20089 89
* 324 583
= 20091 127
imp 14184 20092
imp 15417 20093
imp 15584 20094
imp 15560 20095
imp 20090 20096
imp 10368 7039
imp 10400 7114
imp 20099 89
imp 20100 89
imp 10280 20101
imp 20102 89
imp 20103 89
imp 10376 20104
imp 20105 89
imp 20106 89
all 20107
imp 20108 89
imp 20109 89
all 20110
imp 20111 89
imp 20112 89
all 20113
imp 20114 89
imp 20115 89
all 20116
imp 20117 89
imp 10374 20118
imp 20119 89
imp 20098 20120
imp 20121 89
= 8210 435
imp 14931 20123
imp 1184 20124
imp 15642 20125
imp 15618 20126
imp 20122 20127
all 20128
imp 10607 14943
imp 10639 14980
imp 20131 89
imp 20132 89
imp 10521 20133
imp 20134 89
imp 20135 89
imp 10615 20136
imp 20137 89
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
all 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 10613 20150
imp 20151 89
imp 20130 20152
imp 20153 89
imp 9312 15007
imp 8973 20155
imp 15676 20156
imp 20154 20157
all 20158
all 20159
imp 12416 15019
imp 12448 15091
imp 20162 89
imp 20163 89
imp 10725 20164
imp 20165 89
imp 20166 89
imp 12424 20167
imp 20168 89
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
all 20179
imp 20180 89
imp 12422 20181
imp 20182 89
imp 20161 20183
imp 20184 89
imp 9420 15116
imp 9396 20186
imp 9362 20187
imp 20185 20188
all 20189
all 20190
all 20191
spec 15791 435 15868
spec 20192 127 20193
spec 20160 112 20194
spec 20129 17 20195
spec 20097 5 20196
mp 20065 20197 3715
mp 15509 20198 3715
mp 15417 20199 3715
mp 1796 20200 3715
mp 965 20201 3715
subst 20040 20022 112 20202 20036
subst 11085 20022 20021 20039 20203
subst 16000 112 20021 20204 15878
= 1 14262
subst 20206 14259 15883 16007 16005
= 20019 11088
* 583 69
refl 20209
law 20210
subst 20208 69 9872 12634 20211
subst 20020 16044 15883 16176 20212
subst 20020 15883 14259 20207 20213
subst 20020 14259 20021 20205 20214
subst 20018 69 193 3715 20215
mp 20005 20017 20216
mp 20002 3715 20217
intro 20218
gen 20219
mp 14199 14231 20220
intro 20221
dne 20222
mp 20001 3715 20223
intro 20224
gen 20225
mp 14192 14193 20226
intro 20227
dne 20228
mp 20000 3715 20229
intro 20230
gen 20231
mp 14186 14187 20232
intro 20233
dne 20234
mp 11597 3715 20235
intro 20236
gen 20237
mp 14186 14187 20238
intro 20239
dne 20240
mp 37 3715 20241
intro 20242
gen 20243
mp 1769 14172 20244
intro 20245
dne 20246
mp 104 3715 20247
intro 20248
spec 16272 1 16308
mp 1765 20250 3715
mp 1869 20251 3715
subst 4294 1 0 20252 4314
subst 9710 0 1 20253 16311
mp 104 3715 20254
intro 20255
mp 14159 20249 20256
intro 20257
dne 20258
intro 20259
intro 20260
gen 20261
gen 20262
gen 20263
gen 20264
mp 1875 19999 20265
intro 20266
mp 1732 3715 3715
intro 20268
intro 20269
mp 1755 3715 20270
intro 20271
dne 20272
mp 1731 20273 3715
intro 20274
intro 20275
gen 20276
gen 20277
gen 20278
mp 1761 20267 20279
intro 20280
imp 1368 315
all 20282
imp 1726 20283
all 20284
imp 1341 315
all 20286
ind 1726
spec 1343 1 3715
mp 1341 20289 3715
subst 4294 1 51 20290 4314
spec 306 0 3715
subst 315 51 1 20291 20292
intro 20293
gen 20294
mp 20287 20288 20295
imp 2781 286
all 20297
all 20298
imp 20299 2800
imp 20300 89
imp 20301 89
imp 247 20302
imp 20303 89
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
all 20308
imp 20309 89
= 5 374
imp 20311 89
imp 999 20312
imp 20313 89
imp 20314 89
all 20315
imp 20316 89
imp 20310 20317
spec 1412 5 3715
spec 20318 1 20319
mp 1368 20320 3715
subst 4514 5 1403 3715 4516
= 302 369
imp 20323 89
all 20324
imp 20325 89
= 302 632
imp 20327 89
all 20328
imp 20329 89
= 302 639
imp 20331 89
all 20332
imp 20333 89
imp 315 20334
imp 20330 20335
spec 322 168 3715
spec 20336 1 20337
spec 306 17 3715
mp 20326 20338 20339
imp 999 315
spec 20341 1 3715
mp 1402 20342 3715
mp 315 20340 20343
subst 315 1403 5 20322 20344
intro 20345
mp 1404 3715 3715
intro 20347
intro 20348
mp 1406 3715 20349
intro 20350
dne 20351
mp 1404 20346 20352
intro 20353
mp 1402 3715 3715
intro 20355
intro 20356
mp 1406 3715 20357
intro 20358
dne 20359
mp 1402 20354 20360
intro 20361
mp 1407 20362 3715
mp 311 3715 20363
intro 20364
gen 20365
mp 1409 20321 20366
intro 20367
dne 20368
intro 20369
gen 20370
intro 20371
gen 20372
mp 20285 20296 20373
mp 1727 20281 20374
intro 20375
imp 8613 13857
imp 7108 13865
imp 20378 89
imp 20379 89
imp 5890 20380
imp 20381 89
imp 20382 89
imp 8619 20383
imp 20384 89
imp 20385 89
all 20386
imp 20387 89
imp 20388 89
all 20389
imp 20390 89
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 8618 20397
imp 20398 89
imp 20377 20399
imp 20400 89
= 7671 0
imp 8671 20402
+ 590 583
* 59 20404
= 20405 17
imp 20406 89
imp 999 20407
imp 20408 89
imp 20409 89
imp 7318 20410
imp 20411 89
imp 20412 89
imp 5976 20413
imp 20414 89
imp 20415 89
imp 8677 20416
imp 20417 89
imp 20418 89
all 20419
imp 20420 89
imp 20421 89
all 20422
imp 20423 89
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
all 20428
imp 20429 89
imp 8676 20430
imp 20431 89
imp 20403 20432
imp 20433 89
imp 19251 18601
+ 761 590
* 59 20436
= 20437 17
imp 20438 89
imp 999 20439
imp 20440 89
imp 20441 89
imp 12742 20442
imp 20443 89
imp 20444 89
imp 6636 20445
imp 20446 89
imp 20447 89
imp 19257 20448
imp 20449 89
imp 20450 89
all 20451
imp 20452 89
imp 20453 89
all 20454
imp 20455 89
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
all 20460
imp 20461 89
imp 19256 20462
imp 20463 89
imp 20435 20464
imp 20465 89
* 634 1
* 973 20467
* 20468 892
= 20469 14268
+ 17157 1
= 20471 8495
imp 20472 89
all 20473
imp 20474 89
+ 8500 14265
= 17 20476
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
imp 20475 20481
imp 20482 89
imp 20483 89
imp 19133 20484
imp 20485 89
imp 20486 89
imp 247 20487
imp 20488 89
imp 20489 89
all 20490
imp 20491 89
imp 20492 89
all 20493
imp 20494 89
+ 17183 1
= 20496 1923
imp 20497 89
all 20498
imp 20499 89
+ 1928 14266
= 17 20501
imp 20502 89
all 20503
imp 20504 89
imp 20505 89
imp 20500 20506
imp 20507 89
imp 20508 89
imp 1920 20509
imp 20510 89
imp 20511 89
imp 247 20512
imp 20513 89
imp 20514 89
all 20515
imp 20516 89
imp 20517 89
all 20518
imp 20519 89
+ 844 634
= 20521 938
+ 938 844
= 20523 903
imp 1920 11161
imp 20525 89
imp 20526 89
imp 247 20527
imp 20528 89
imp 20529 89
all 20530
imp 20531 89
imp 20532 89
all 20533
imp 20534 89
* 14268 1
* 20536 1686
= 20537 14265
= 1686 0
imp 14756 20539
+ 794 761
* 59 20541
= 20542 17
imp 20543 89
imp 999 20544
imp 20545 89
imp 20546 89
imp 12826 20547
imp 20548 89
imp 20549 89
imp 6743 20550
imp 20551 89
imp 20552 89
imp 14762 20553
imp 20554 89
imp 20555 89
all 20556
imp 20557 89
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
all 20562
imp 20563 89
imp 20564 89
all 20565
imp 20566 89
imp 14761 20567
imp 20568 89
imp 20540 20569
imp 20570 89
imp 20538 20571
imp 20535 20572
imp 14723 20573
imp 14750 20574
imp 20524 20575
+ 903 938
= 20577 1043
imp 1586 11203
imp 20579 89
imp 20580 89
imp 247 20581
imp 20582 89
imp 20583 89
all 20584
imp 20585 89
imp 20586 89
all 20587
imp 20588 89
= 13860 14266
= 13859 0
imp 14790 20591
+ 894 794
* 59 20593
= 20594 17
imp 20595 89
imp 999 20596
imp 20597 89
imp 20598 89
imp 12919 20599
imp 20600 89
imp 20601 89
imp 7183 20602
imp 20603 89
imp 20604 89
imp 14796 20605
imp 20606 89
imp 20607 89
all 20608
imp 20609 89
imp 20610 89
all 20611
imp 20612 89
imp 20613 89
all 20614
imp 20615 89
imp 20616 89
all 20617
imp 20618 89
imp 14795 20619
imp 20620 89
imp 20592 20621
imp 20622 89
imp 20590 20623
imp 20589 20624
imp 7108 20625
imp 14849 20626
imp 20578 20627
all 20628
+ 1043 903
= 20630 1511
= 736 1660
imp 20632 89
all 20633
imp 20634 89
+ 1665 112
= 17 20636
imp 20637 89
all 20638
imp 20639 89
imp 20640 89
imp 20635 20641
imp 20642 89
imp 20643 89
imp 1657 20644
imp 20645 89
imp 20646 89
imp 247 20647
imp 20648 89
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
= 20404 0
imp 14861 20656
+ 1035 894
* 59 20658
= 20659 17
imp 20660 89
imp 999 20661
imp 20662 89
imp 20663 89
imp 13014 20664
imp 20665 89
imp 20666 89
imp 7387 20667
imp 20668 89
imp 20669 89
imp 14867 20670
imp 20671 89
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 14866 20684
imp 20685 89
imp 20657 20686
imp 20687 89
imp 20406 20688
imp 20655 20689
imp 7318 20690
imp 5976 20691
imp 20631 20692
all 20693
all 20694
= 20436 0
imp 14942 20696
+ 1156 1035
* 59 20698
= 20699 17
imp 20700 89
imp 999 20701
imp 20702 89
imp 20703 89
imp 14974 20704
imp 20705 89
imp 20706 89
imp 7566 20707
imp 20708 89
imp 20709 89
imp 14950 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
imp 20721 89
all 20722
imp 20723 89
imp 14948 20724
imp 20725 89
imp 20697 20726
imp 20727 89
imp 20438 20728
imp 999 20729
imp 12742 20730
imp 6636 20731
imp 19257 20732
all 20733
all 20734
all 20735
imp 15018 1102
imp 15085 1190
imp 20738 89
imp 20739 89
imp 15061 20740
imp 20741 89
imp 20742 89
imp 15026 20743
imp 20744 89
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
all 20752
imp 20753 89
imp 20754 89
all 20755
imp 20756 89
imp 15024 20757
imp 20758 89
imp 20737 20759
imp 20760 89
imp 1096 20761
imp 999 20762
imp 12826 20763
imp 6743 20764
imp 14762 20765
all 20766
all 20767
all 20768
all 20769
= 1033 1120
= 15124 583
imp 20772 89
all 20773
imp 20774 89
imp 20775 1102
= 1104 5855
imp 20777 89
all 20778
imp 20779 89
= 1109 6708
imp 15170 1193
imp 20782 89
imp 20783 89
imp 20781 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
imp 20792 89
all 20793
imp 20794 89
imp 20795 89
all 20796
imp 20797 89
imp 20780 20798
imp 20799 89
imp 20776 20800
imp 20801 89
imp 1096 20802
imp 999 20803
imp 1094 20804
imp 7183 20805
imp 20771 20806
all 20807
all 20808
all 20809
all 20810
all 20811
spec 1225 938 3715
spec 20812 844 20813
spec 20770 892 20814
spec 20736 634 20815
spec 20695 14268 20816
spec 20629 973 20817
spec 20576 20467 20818
= 20523 1
+ 844 435
s 20821
+ 938 583
s 20823
= 20824 193
refl 20822
law 20826
subst 20825 20821 590 3715 20827
+ 435 583
+ 51 20829
+ 51 20830
= 1 20824
= 20824 1
+ 20830 51
+ 583 590
+ 51 20835
+ 20836 51
= 20837 1
+ 20829 51
+ 51 20839
+ 20835 51
+ 51 20841
= 20842 302
= 20841 1
+ 435 13161
+ 583 302
+ 51 1104
= 20846 20847
+ 590 8
+ 5 9282
= 20849 20850
all 20851
spec 34 435 3715
spec 20852 51 20853
spec 20848 583 20854
+ 435 2593
+ 583 3008
= 20857 1104
refl 20856
law 20859
subst 20858 2593 13161 13167 20860
+ 20835 1
+ 583 9282
= 20862 20863
+ 10354 1
= 20865 20849
all 20866
spec 23 435 3715
spec 20867 583 20868
spec 20864 51 20869
subst 20844 20856 20845 20861 20870
subst 20844 20845 20830 20855 20871
refl 20840
law 20873
subst 20843 20839 20830 20872 20874
+ 20836 1
+ 51 20862
= 20876 20877
spec 3930 20829 3931
spec 20878 51 20879
subst 20838 20840 20831 20875 20880
s 20830
= 1 20837
+ 20830 0
s 20884
+ 20836 0
s 20886
= 20887 193
add0 20830
law 20889
refl 20885
law 20891
subst 20888 20884 20830 20890 20892
addS 20830 0
law 20894
subst 20838 20885 20882 20893 20895
refl 20834
law 20897
subst 20883 20834 20882 20896 20898
= 20823 1
+ 13161 435
+ 13254 583
= 20902 1
+ 51 13859
+ 51 20404
= 20905 302
spec 13165 435 13166
refl 20904
law 20908
subst 20906 13859 20829 20907 20909
+ 13254 1
+ 51 9282
= 20911 20912
spec 3930 583 3931
spec 20913 435 20914
subst 20903 20904 20830 20910 20915
= 20823 10870
refl 20821
law 20918
subst 20917 844 13161 13182 20919
subst 20900 20901 20830 20916 20920
subst 20825 20821 20830 20921 20827
subst 20833 20882 20834 20899 20922
subst 20833 20834 20831 20881 20923
subst 20832 20822 20831 20924 20827
+ 13161 10868
+ 13254 13161
= 20927 1
+ 583 10868
+ 51 20929
+ 590 13161
+ 51 20931
= 20932 302
= 20931 1
+ 590 302
= 20935 20912
+ 761 8
+ 5 9356
= 20937 20938
all 20939
spec 34 583 3715
spec 20940 51 20941
spec 20936 435 20942
subst 20934 20904 20830 20910 20943
refl 20930
law 20945
subst 20933 20929 20830 20944 20946
spec 20913 10868 20914
subst 20928 20930 20831 20947 20948
+ 13161 634
+ 13254 844
= 20951 20911
refl 20950
law 20953
subst 20952 634 10868 10888 20954
+ 1 844
= 20523 20956
refl 20521
law 20958
subst 20957 844 13161 13182 20959
subst 20820 20950 20926 20955 20960
subst 20820 20926 20831 20949 20961
subst 20820 20831 20822 20925 20962
subst 20820 20822 938 20828 20963
mp 20522 20819 20964
mp 14723 20965 15502
spec 13615 5 13616
mp 1820 20967 3715
mp 20520 20966 20968
* 1043 112
s 20970
+ 20971 1
= 20972 1923
imp 20973 89
all 20974
imp 20975 89
+ 1928 20970
= 17 20977
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
imp 20976 20982
imp 20983 89
imp 20984 89
imp 1920 20985
imp 20986 89
imp 20987 89
imp 247 20988
imp 20989 89
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
all 20994
imp 20995 89
imp 14931 20996
spec 884 435 3715
spec 20997 1 20998
mp 14184 20999 3715
mp 20495 20969 21000
* 14268 973
* 21002 1686
= 21003 1
* 5 20467
* 21005 127
* 844 21006
* 973 1
* 21008 112
* 634 21009
+ 21007 21010
* 17 973
* 21012 435
* 938 21013
* 14269 127
* 844 21015
+ 21014 21016
= 21017 1
+ 12319 11694
+ 12321 12053
= 21020 13678
= 1 761
= 1 20823
subst 21023 20821 590 3715 20919
refl 590
law 21025
subst 21022 590 20821 21024 21026
= 21020 1
+ 12332 11086
+ 17 21029
+ 17 21030
* 20822 17
* 20824 112
= 1 21033
= 21033 1
* 20831 17
+ 51 20836
* 21037 112
= 21038 1
* 20830 17
+ 11780 21040
* 20836 112
+ 13335 21042
= 21043 1
+ 17 21040
+ 112 21042
= 21046 113
= 21042 1
* 20829 17
+ 11780 21049
* 20835 112
+ 13335 21051
= 21052 1
+ 17 21049
+ 112 21051
= 21055 113
= 21051 1
+ 12668 10929
+ 5572 5715
= 21059 1
+ 12332 10929
+ 14296 5715
+ 14296 1
= 21062 21063
refl 21061
law 21065
subst 21064 10929 11086 11091 21066
= 21059 13344
refl 21058
law 21069
subst 21068 12668 12332 14326 21070
subst 21060 21061 21029 21067 21071
* 20835 1
+ 4594 11088
= 21073 21074
spec 14463 583 14464
spec 21075 17 21076
subst 21057 21058 21029 21072 21077
refl 21054
law 21079
subst 21056 21049 21029 21078 21080
+ 1 21051
= 21052 21082
refl 21050
law 21084
subst 21083 11780 17 13346 21085
subst 21053 21054 21030 21081 21086
* 20836 1
+ 55 21073
= 21088 21089
spec 4057 20829 4058
spec 21090 17 21091
subst 21048 21050 21030 21087 21092
refl 21045
law 21094
subst 21047 21040 21030 21093 21095
+ 1 21042
= 21043 21097
refl 21041
law 21099
subst 21098 11780 17 13346 21100
subst 21044 21045 21031 21096 21101
* 21037 1
+ 55 21088
= 21103 21104
spec 4057 20830 4058
spec 21105 17 21106
subst 21039 21041 21031 21102 21107
= 21033 2749
refl 21032
law 21110
subst 21109 20822 20831 20924 21111
subst 21035 21036 21031 21108 21112
subst 21034 21032 21031 21113 21111
+ 17 12332
+ 13280 21115
+ 112 14296
+ 13282 21117
= 21118 1
+ 11086 21115
+ 17 21120
+ 11173 21117
+ 112 21122
= 21123 113
= 21122 1
+ 11086 12332
+ 17 21126
+ 11173 14296
+ 112 21128
= 21129 113
+ 11173 1
+ 1 11173
= 21131 21132
spec 15 11086 3715
spec 21133 12332 21134
refl 21127
law 21136
subst 21130 21126 21029 21135 21137
+ 11173 113
+ 112 21131
= 21139 21140
* 127 761
+ 21142 8
+ 21142 1
+ 5 21144
= 21143 21145
all 21146
spec 34 11086 3715
spec 21147 17 21148
spec 21141 12332 21149
subst 21125 21127 21030 21138 21150
refl 21121
law 21152
subst 21124 21120 21030 21151 21153
+ 13282 1
= 21155 21140
spec 5533 11086 5534
spec 21156 21115 21157
subst 21119 21121 21031 21154 21158
+ 13280 11694
+ 13282 12053
= 21161 21155
= 12053 1
* 10868 17
* 13161 112
= 21165 1
+ 11780 12668
+ 13335 5572
= 21168 1
+ 17 12668
+ 112 5572
= 21171 113
refl 21170
law 21173
subst 21172 12668 12332 14326 21174
+ 1 5572
= 21168 21176
refl 21167
law 21178
subst 21177 11780 17 13346 21179
subst 21169 21170 21115 21175 21180
* 13161 1
+ 55 4594
= 21182 21183
spec 4057 435 4058
spec 21184 17 21185
subst 21166 21167 21115 21181 21186
= 12053 2749
refl 11694
law 21189
subst 21188 634 10868 10888 21190
subst 21163 21164 21115 21187 21191
refl 21160
law 21193
subst 21162 11694 21115 21192 21194
+ 1 12053
= 21020 21196
refl 21019
law 21198
subst 21197 12319 13280 13361 21199
subst 21028 21160 21116 21195 21200
subst 21028 21116 21031 21159 21201
subst 21028 21031 21032 21114 21202
subst 21021 20821 590 21027 21203
* 938 1
+ 21205 21016
= 21206 21020
= 1 21013
+ 583 634
= 21209 590
imp 9280 1102
imp 8973 19907
imp 21212 89
imp 21213 89
imp 9288 21214
imp 21215 89
imp 21216 89
all 21217
imp 21218 89
imp 21219 89
all 21220
imp 21221 89
imp 21222 89
all 21223
imp 21224 89
imp 21225 89
all 21226
imp 21227 89
imp 9286 21228
imp 21229 89
imp 21211 21230
imp 21231 89
+ 590 844
= 21233 761
* 70 435
= 21235 112
imp 20535 21236
imp 1796 21237
imp 15417 21238
imp 21234 21239
imp 20065 21240
+ 761 938
= 21242 794
= 2482 127
imp 20589 21244
imp 2216 21245
imp 15584 21246
imp 21243 21247
imp 20090 21248
all 21249
+ 794 903
= 21251 894
imp 20655 8211
imp 1184 21253
imp 1147 21254
imp 21252 21255
imp 20122 21256
all 21257
all 21258
imp 999 1186
imp 9312 21260
imp 8973 21261
imp 9288 21262
imp 20154 21263
all 21264
all 21265
all 21266
imp 12416 1102
imp 12448 1190
imp 21269 89
imp 21270 89
imp 10725 21271
imp 21272 89
imp 21273 89
imp 12424 21274
imp 21275 89
imp 21276 89
all 21277
imp 21278 89
imp 21279 89
all 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
all 21286
imp 21287 89
imp 12422 21288
imp 21289 89
imp 21268 21290
imp 21291 89
imp 9420 1443
imp 9396 21293
imp 9362 21294
imp 21292 21295
all 21296
all 21297
all 21298
all 21299
imp 12493 1102
imp 12534 1193
imp 21302 89
imp 21303 89
imp 12499 21304
imp 21305 89
imp 21306 89
all 21307
imp 21308 89
imp 21309 89
all 21310
imp 21311 89
imp 21312 89
all 21313
imp 21314 89
imp 21315 89
all 21316
imp 21317 89
imp 12498 21318
imp 21319 89
imp 21301 21320
imp 21321 89
= 1033 1119
imp 9503 1444
imp 21323 21324
imp 21322 21325
all 21326
all 21327
all 21328
all 21329
all 21330
spec 1453 590 3715
spec 21331 583 21332
spec 21300 127 21333
spec 21267 634 21334
spec 21259 17 21335
spec 21250 5 21336
spec 21241 20467 21337
mp 21232 21338 3715
= 21233 1
subst 21023 20821 20830 20921 20919
= 21233 9282
refl 21209
law 21343
subst 21342 634 10868 10888 21344
subst 21340 20929 20830 20944 21345
subst 21340 20830 20821 21341 21346
subst 21340 20821 590 3715 21347
mp 21210 21339 21348
mp 1796 21349 3715
mp 1820 21350 3715
mp 20495 21351 21000
refl 21006
law 21353
subst 21208 21006 17 21352 21354
* 844 1
+ 12321 21356
= 21357 21020
= 1 21015
= 20821 590
imp 12711 6548
imp 12742 8215
imp 21362 89
imp 21363 89
imp 8973 21364
imp 21365 89
imp 21366 89
imp 12718 21367
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
imp 12716 21381
imp 21382 89
imp 21361 21383
imp 21384 89
imp 12795 1102
imp 12826 1190
imp 21387 89
imp 21388 89
imp 9396 21389
imp 21390 89
imp 21391 89
imp 12802 21392
imp 21393 89
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
all 21398
imp 21399 89
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
imp 12800 21406
imp 21407 89
imp 21386 21408
imp 21409 89
= 20823 761
* 20536 127
= 21412 112
imp 14931 21413
imp 14723 21414
imp 15417 21415
imp 21411 21416
imp 21410 21417
imp 12888 6816
imp 12919 6864
imp 21420 89
imp 21421 89
imp 9503 21422
imp 21423 89
imp 21424 89
imp 12895 21425
imp 21426 89
imp 21427 89
all 21428
imp 21429 89
imp 21430 89
all 21431
imp 21432 89
imp 21433 89
all 21434
imp 21435 89
imp 21436 89
all 21437
imp 21438 89
imp 12893 21439
imp 21440 89
imp 21419 21441
imp 21442 89
+ 903 590
= 21444 794
= 1539 127
imp 13587 21446
imp 7108 21447
imp 15584 21448
imp 21445 21449
imp 21443 21450
all 21451
imp 12983 6895
imp 13014 6943
imp 21454 89
imp 21455 89
imp 10280 21456
imp 21457 89
imp 21458 89
imp 12990 21459
imp 21460 89
imp 21461 89
all 21462
imp 21463 89
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
all 21471
imp 21472 89
imp 12988 21473
imp 21474 89
imp 21453 21475
imp 21476 89
+ 1043 761
= 21478 894
imp 15471 2483
imp 7318 21480
imp 1147 21481
imp 21479 21482
imp 21477 21483
all 21484
all 21485
= 10475 1476
imp 21487 89
all 21488
imp 21489 89
imp 21490 7039
= 10234 1156
imp 21492 89
all 21493
imp 21494 89
= 14949 1111
imp 14974 7114
imp 21497 89
imp 21498 89
imp 10521 21499
imp 21500 89
imp 21501 89
imp 21496 21502
imp 21503 89
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
all 21508
imp 21509 89
imp 21510 89
all 21511
imp 21512 89
imp 21513 89
all 21514
imp 21515 89
imp 21495 21516
imp 21517 89
imp 21491 21518
imp 21519 89
imp 999 8211
imp 12742 21521
imp 8973 21522
imp 12718 21523
imp 21520 21524
all 21525
all 21526
all 21527
= 10680 1157
imp 21529 89
all 21530
imp 21531 89
imp 21532 1102
= 10475 1119
imp 21534 89
all 21535
imp 21536 89
= 15025 6600
imp 10725 20740
imp 21539 89
imp 21540 89
imp 21538 21541
imp 21542 89
imp 21543 89
all 21544
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
imp 21549 89
all 21550
imp 21551 89
imp 21552 89
all 21553
imp 21554 89
imp 21537 21555
imp 21556 89
imp 21533 21557
imp 21558 89
imp 12826 1443
imp 9396 21560
imp 12802 21561
imp 21559 21562
all 21563
all 21564
all 21565
all 21566
spec 21331 844 21332
spec 21567 112 21568
spec 21528 435 21569
spec 21486 17 21570
spec 21452 973 21571
spec 21418 1 21572
mp 21385 21573 3715
mp 21360 21574 3715
mp 1796 21575 3715
mp 20520 21576 20968
mp 14184 21577 3715
refl 21009
law 21579
subst 21359 21009 17 21578 21580
subst 21358 17 21009 21581 21199
subst 21207 17 21006 21355 21582
subst 21018 21019 14268 21204 21583
* 1 2812
* 5 2403
* 1 21586
* 435 583
* 112 21588
* 5 21589
* 1 21590
* 5 14296
* 1 21592
* 1 5406
* 127 435
* 5 21595
* 1 21596
* 127 21588
* 5 21598
* 1 21599
* 5 11293
* 1 21601
+ 21600 21602
+ 21597 21603
+ 21594 21604
+ 21593 21605
+ 21591 21606
+ 21587 21607
+ 21585 21608
= 1 21017
+ 21591 21593
+ 21587 21611
+ 21585 21612
+ 21605 21613
* 17 21588
* 5 21615
* 583 590
* 435 21617
* 17 21618
* 5 21619
+ 21620 14277
+ 21616 21621
+ 14274 21622
* 17 11293
* 5 21624
* 127 21617
* 17 21626
* 5 21627
* 17 4521
* 5 21629
+ 21628 21630
+ 21625 21631
+ 12615 21632
+ 21623 21633
= 21634 1
+ 21593 21604
+ 21591 21636
+ 21587 21637
+ 21585 21638
+ 21594 21639
+ 21630 21622
+ 21628 21641
+ 21625 21642
+ 12615 21643
+ 14274 21644
= 21645 1
+ 21594 21638
+ 21585 21647
+ 14274 21643
+ 12615 21649
+ 12615 1
= 21650 21651
= 21649 1
+ 21594 21637
+ 21587 21654
+ 14274 21642
+ 21625 21656
+ 21625 1
= 21657 21658
= 21656 1
+ 21594 21636
+ 21591 21661
+ 14274 21641
+ 21628 21663
+ 21628 1
= 21664 21665
+ 21630 1
+ 14274 21667
+ 14274 1
+ 21630 21669
= 21668 21670
+ 14297 8
+ 5 14299
= 21672 21673
all 21674
spec 34 21594 3715
spec 21675 21593 21676
spec 21671 21604 21677
refl 21662
law 21679
subst 21666 21661 21606 21678 21680
+ 14274 21665
+ 21628 21669
= 21682 21683
spec 21675 21591 21676
spec 21684 21636 21685
subst 21660 21662 21607 21681 21686
refl 21655
law 21688
subst 21659 21654 21607 21687 21689
+ 14274 21658
+ 21625 21669
= 21691 21692
spec 21675 21587 21676
spec 21693 21637 21694
subst 21653 21655 21608 21690 21695
refl 21648
law 21697
subst 21652 21647 21608 21696 21698
+ 14274 21651
+ 12615 21669
= 21700 21701
spec 21675 21585 21676
spec 21702 21638 21703
subst 21646 21648 21609 21699 21704
+ 21604 21613
+ 21594 21706
+ 21622 21633
+ 14274 21708
= 21709 21669
= 21708 1
+ 21593 21603
+ 21591 21712
+ 21587 21713
+ 21585 21714
+ 21597 21715
+ 21630 21621
+ 21628 21717
+ 21625 21718
+ 12615 21719
+ 21616 21720
= 21721 1
+ 21597 21714
+ 21585 21723
+ 21616 21719
+ 12615 21725
= 21726 21651
= 21725 1
+ 21597 21713
+ 21587 21729
+ 21616 21718
+ 21625 21731
= 21732 21658
= 21731 1
+ 21597 21712
+ 21591 21735
+ 21616 21717
+ 21628 21737
= 21738 21665
+ 21616 21667
+ 21616 1
+ 21630 21741
= 21740 21742
* 112 21617
* 17 21744
+ 21745 8
+ 21745 1
+ 5 21747
= 21746 21748
all 21749
spec 34 21597 3715
spec 21750 21593 21751
spec 21743 21603 21752
refl 21736
law 21754
subst 21739 21735 21636 21753 21755
+ 21616 21665
+ 21628 21741
= 21757 21758
spec 21750 21591 21751
spec 21759 21712 21760
subst 21734 21736 21637 21756 21761
refl 21730
law 21763
subst 21733 21729 21637 21762 21764
+ 21616 21658
+ 21625 21741
= 21766 21767
spec 21750 21587 21751
spec 21768 21713 21769
subst 21728 21730 21638 21765 21770
refl 21724
law 21772
subst 21727 21723 21638 21771 21773
+ 21616 21651
+ 12615 21741
= 21775 21776
spec 21750 21585 21751
spec 21777 21714 21778
subst 21722 21724 21639 21774 21779
+ 21603 21613
+ 21597 21781
+ 21621 21633
+ 21616 21783
= 21784 21741
= 21783 1
+ 21593 21602
+ 21591 21787
+ 21587 21788
+ 21585 21789
+ 21600 21790
+ 21630 14277
+ 21628 21792
+ 21625 21793
+ 12615 21794
+ 21620 21795
= 21796 1
+ 21600 21789
+ 21585 21798
+ 21620 21794
+ 12615 21800
= 21801 21651
= 21800 1
+ 21600 21788
+ 21587 21804
+ 21620 21793
+ 21625 21806
= 21807 21658
= 21806 1
+ 21600 21787
+ 21591 21810
+ 21620 21792
+ 21628 21812
= 21813 21665
+ 21620 21667
+ 21620 1
+ 21630 21816
= 21815 21817
* 590 761
* 583 21819
* 112 21820
* 17 21821
+ 21822 8
+ 21822 1
+ 5 21824
= 21823 21825
all 21826
spec 34 21600 3715
spec 21827 21593 21828
spec 21818 21602 21829
refl 21811
law 21831
subst 21814 21810 21712 21830 21832
+ 21620 21665
+ 21628 21816
= 21834 21835
spec 21827 21591 21828
spec 21836 21787 21837
subst 21809 21811 21713 21833 21838
refl 21805
law 21840
subst 21808 21804 21713 21839 21841
+ 21620 21658
+ 21625 21816
= 21843 21844
spec 21827 21587 21828
spec 21845 21788 21846
subst 21803 21805 21714 21842 21847
refl 21799
law 21849
subst 21802 21798 21714 21848 21850
+ 21620 21651
+ 12615 21816
= 21852 21853
spec 21827 21585 21828
spec 21854 21789 21855
subst 21797 21799 21715 21851 21856
+ 21602 21613
+ 21600 21858
+ 14277 21633
+ 21620 21860
= 21861 21816
= 21860 1
+ 21602 21612
+ 21585 21864
+ 14277 21632
+ 12615 21866
= 21867 21651
= 21866 1
+ 21602 21611
+ 21587 21870
+ 14277 21631
+ 21625 21872
= 21873 21658
= 21872 1
+ 21602 21593
+ 21591 21876
+ 14277 21630
+ 21628 21878
= 21879 21665
+ 14277 1
+ 1 14277
= 21881 21882
spec 15 21602 3715
spec 21883 21593 21884
refl 21877
law 21886
subst 21880 21876 21787 21885 21887
+ 14277 21665
+ 21628 21881
= 21889 21890
* 112 14284
* 17 21892
+ 21893 8
+ 21893 1
+ 5 21895
= 21894 21896
all 21897
spec 34 21602 3715
spec 21898 21591 21899
spec 21891 21593 21900
subst 21875 21877 21788 21888 21901
refl 21871
law 21903
subst 21874 21870 21788 21902 21904
+ 14277 21658
+ 21625 21881
= 21906 21907
spec 21898 21587 21899
spec 21908 21611 21909
subst 21869 21871 21789 21905 21910
refl 21865
law 21912
subst 21868 21864 21789 21911 21913
+ 14277 21651
+ 12615 21881
= 21915 21916
spec 21898 21585 21899
spec 21917 21612 21918
subst 21863 21865 21790 21914 21919
refl 21859
law 21921
subst 21862 21858 21790 21920 21922
+ 21621 1
+ 21620 21881
= 21924 21925
+ 21822 5
+ 21927 1
= 21928 21823
all 21929
spec 23 21600 3715
spec 21930 21602 21931
spec 21926 21613 21932
subst 21786 21859 21791 21923 21933
subst 21786 21791 21715 21857 21934
refl 21782
law 21936
subst 21785 21781 21715 21935 21937
+ 21622 1
+ 21616 21924
= 21939 21940
+ 21745 5
+ 21942 1
= 21943 21746
all 21944
spec 23 21597 3715
spec 21945 21603 21946
spec 21941 21613 21947
subst 21711 21782 21716 21938 21948
subst 21711 21716 21639 21780 21949
refl 21707
law 21951
subst 21710 21706 21639 21950 21952
+ 21623 1
+ 14274 21939
= 21954 21955
+ 14297 5
+ 21957 1
= 21958 21672
all 21959
spec 23 21594 3715
spec 21960 21604 21961
spec 21956 21613 21962
subst 21635 21707 21640 21953 21963
subst 21635 21640 21609 21705 21964
+ 21605 21010
+ 21623 21016
= 21967 21954
= 21016 1
+ 21585 21593
* 10868 21970
+ 12615 21630
* 13161 21972
= 21973 1
+ 21587 21591
+ 21970 21975
+ 21625 21628
+ 21972 21977
= 21978 1
+ 21593 21975
+ 21585 21980
+ 21630 21977
+ 12615 21982
= 21983 21651
= 21982 1
+ 21593 21591
+ 21587 21986
+ 21630 21628
+ 21625 21988
= 21989 21658
+ 1 21630
= 21667 21991
spec 15 21593 3715
spec 21992 21591 21993
refl 21987
law 21995
subst 21990 21986 21611 21994 21996
+ 21630 21658
+ 21625 21667
= 21998 21999
* 435 761
* 112 22001
* 17 22002
+ 22003 8
+ 22003 1
+ 5 22005
= 22004 22006
all 22007
spec 34 21593 3715
spec 22008 21587 22009
spec 22000 21591 22010
subst 21985 21987 21612 21997 22011
refl 21981
law 22013
subst 21984 21980 21612 22012 22014
+ 21972 1
+ 12615 21667
= 22016 22017
* 17 2403
+ 22019 5
+ 22020 1
+ 22019 8
= 22021 22022
all 22023
spec 23 21585 3715
spec 22024 21593 22025
spec 22018 21975 22026
subst 21979 21981 21613 22015 22027
* 51 21970
* 435 21970
+ 22029 22030
* 51 21972
* 583 21972
+ 22032 22033
= 22034 1
+ 21970 22030
+ 21972 22033
= 22037 22016
= 22033 1
* 435 21585
* 435 21593
+ 22040 22041
* 583 12615
* 583 21630
+ 22043 22044
= 22045 1
+ 21587 22041
+ 21625 22044
= 22048 21658
= 22044 1
* 435 21592
* 1 22051
* 583 21629
* 5 22053
= 22054 59
= 22053 1
* 435 14296
* 5 22057
* 583 4521
* 17 22059
= 22060 70
= 22059 1
* 2403 583
* 11293 1
* 127 4594
= 22064 22065
spec 5428 435 5429
spec 22066 583 22067
* 3109 583
* 3156 590
= 22070 5302
spec 14324 112 14325
refl 22069
law 22073
subst 22071 3109 2403 22072 22074
= 1 22070
* 3156 1
* 583 5396
= 22077 22078
spec 14337 112 14338
spec 22079 583 22080
subst 22076 22069 22057 22081 22074
subst 22062 22069 22063 22075 22082
subst 22062 22063 21589 22068 22083
refl 22058
law 22085
subst 22061 22057 21589 22084 22086
* 2339 14296
spec 14348 14296 14349
* 5424 14296
* 10929 4521
* 1 4521
= 22091 22092
refl 22090
law 22094
subst 22093 5424 2339 14355 22095
= 1 22091
spec 14362 14296 14363
subst 22097 22090 22051 22098 22095
subst 22056 22090 22088 22096 22099
subst 22056 22088 22058 22089 22100
subst 22056 22058 21590 22087 22101
refl 22052
law 22103
subst 22055 22051 21590 22102 22104
* 4411 21592
* 2306 1
* 5 4594
= 22107 22108
spec 85 435 5410
spec 22109 21592 22110
* 4575 21592
* 4593 21629
* 1 21629
= 22113 22114
spec 14324 1 14325
refl 22112
law 22117
subst 22115 4575 4411 22116 22118
= 1 22113
spec 14337 1 14338
spec 12681 21592 22121
subst 22120 22112 22041 22122 22118
subst 22050 22112 22106 22119 22123
subst 22050 22106 22052 22111 22124
subst 22050 22052 21591 22105 22125
refl 22047
law 22127
subst 22049 22041 21591 22126 22128
+ 1 22044
= 22045 22130
= 22043 1
* 435 2812
* 1 22133
* 583 4552
* 5 22135
= 22136 59
= 22135 1
* 5 3109
* 17 3156
= 22140 70
refl 22139
law 22142
subst 22141 3109 2403 22072 22143
* 2339 112
spec 14348 112 14349
* 5424 112
* 10929 127
= 22148 4358
refl 22147
law 22150
subst 22149 5424 2339 14355 22151
= 1 22148
spec 14362 112 14363
subst 22153 22147 22133 22154 22151
subst 22138 22147 22145 22152 22155
subst 22138 22145 22139 22146 22156
subst 22138 22139 21586 22144 22157
refl 22134
law 22159
subst 22137 22133 21586 22158 22160
* 4411 2812
spec 22109 2812 22110
* 4575 2812
* 4593 4552
* 1 4552
= 22165 22166
refl 22164
law 22168
subst 22167 4575 4411 22116 22169
= 1 22165
spec 12681 2812 22121
subst 22171 22164 22040 22172 22169
subst 22132 22164 22162 22170 22173
subst 22132 22162 22134 22163 22174
subst 22132 22134 21587 22161 22175
refl 22042
law 22177
subst 22131 22040 21587 22176 22178
subst 22046 22047 21975 22129 22179
* 583 21651
+ 22043 4594
= 22181 22182
spec 14496 21585 14497
spec 22183 21593 22184
subst 22039 22042 21975 22180 22185
refl 22036
law 22187
subst 22038 22030 21975 22186 22188
+ 1 22033
= 22034 22190
= 22032 1
* 51 21585
* 51 21593
+ 22193 22194
* 51 12615
* 51 21630
+ 22196 22197
= 22198 1
+ 21585 22194
+ 12615 22197
= 22201 21651
spec 56 21593 3715
refl 22200
law 22204
subst 22202 22194 21593 22203 22205
+ 1 22197
= 22198 22207
spec 56 21585 3715
refl 22195
law 22210
subst 22208 22193 21585 22209 22211
subst 22199 22200 21970 22206 22212
* 51 21651
+ 22196 55
= 22214 22215
spec 4037 21585 4038
spec 22216 21593 22217
subst 22192 22195 21970 22213 22218
refl 22031
law 22220
subst 22191 22029 21970 22219 22221
subst 22035 22036 21976 22189 22222
spec 21184 21970 21185
subst 21974 22031 21976 22223 22224
subst 21974 21976 21613 22028 22225
* 10868 21009
* 13161 21015
= 22228 21182
= 21015 1
* 1 2306
+ 64 22231
* 22232 112
* 14533 127
= 22234 1
* 64 112
* 22231 112
+ 22236 22237
* 14303 127
+ 12618 22239
= 22240 1
+ 21585 22237
+ 12615 22239
= 22243 21651
= 22239 1
* 2306 112
* 1 22246
* 14302 127
* 5 22248
= 22249 59
= 22248 1
* 5 5572
* 17 5439
= 22253 70
spec 11089 112 11090
refl 22252
law 22256
subst 22254 5572 14296 22255 22257
spec 16094 112 16095
subst 22251 22252 21592 22258 22259
refl 22247
law 22261
subst 22250 22246 21592 22260 22262
* 14303 1
* 5 16092
= 22264 22265
spec 85 2306 5410
spec 22266 112 22267
subst 22245 22247 21593 22263 22268
refl 22242
law 22270
subst 22244 22237 21593 22269 22271
+ 1 22239
= 22240 22273
* 9872 1
* 5 70
= 22275 22276
spec 85 5 5410
spec 22277 112 22278
refl 22238
law 22280
subst 22274 22236 21585 22279 22281
subst 22241 22242 21970 22272 22282
* 14533 1
+ 22275 22264
= 22284 22285
+ 9882 5
* 22287 1
+ 12619 59
= 22288 22289
all 22290
spec 80 64 3715
spec 22291 22231 22292
spec 22286 112 22293
subst 22235 22238 21970 22283 22294
= 21015 4358
= 14269 1
+ 5 2306
* 22298 1
= 14603 1
+ 59 22107
= 14608 1
+ 64 22107
= 14612 9873
= 14607 1
* 5 5265
= 14616 1
* 64 583
spec 22277 583 22278
= 14621 5302
= 70 13194
spec 66 5 3715
spec 22311 1 22312
refl 2482
law 22314
subst 22310 59 64 22313 22315
= 1 14621
spec 12625 1 12626
spec 84 583 22318
subst 22317 2482 22306 22319 22315
subst 22307 2482 22308 22316 22320
subst 22307 22308 22231 22309 22321
= 14632 70
refl 22108
law 22324
subst 22323 4594 5265 13298 22325
spec 16094 1 16095
subst 22305 22108 22306 22326 22327
subst 22305 22306 22231 22322 22328
refl 22303
law 22330
subst 22304 22107 22231 22329 22331
+ 1 14607
= 14608 22333
refl 22301
law 22335
subst 22334 59 64 22313 22336
subst 22302 22303 22232 22332 22337
* 14602 1
+ 70 16092
= 22339 22340
spec 14012 2306 14013
spec 22341 1 22342
subst 22300 22301 22232 22338 22343
= 14269 64
= 14268 1
* 13161 5
= 14658 1
+ 233 4593
= 14661 1
+ 5 4593
= 14664 25
refl 22351
law 22353
subst 22352 4593 2306 16101 22354
+ 1 14375
= 14661 22356
spec 56 5 3715
refl 22349
law 22359
subst 22357 233 5 22358 22360
subst 22350 22351 22298 22355 22361
spec 13353 5 13354
subst 22348 22349 22298 22362 22363
= 14268 13194
refl 973
law 22366
subst 22365 844 13161 13182 22367
subst 22346 22347 22298 22364 22368
refl 21008
law 22370
subst 22345 973 22298 22369 22371
subst 22297 22299 22232 22344 22372
subst 22296 21008 22232 22373 21580
subst 22230 22233 21970 22295 22374
refl 22227
law 22376
subst 22229 21009 21970 22375 22377
* 1 21015
= 21016 22379
refl 21010
law 22381
subst 22380 634 10868 10888 22382
subst 21969 22227 21971 22378 22383
subst 21969 21971 21613 22226 22384
refl 21966
law 22386
subst 21968 21010 21613 22385 22387
+ 1 21016
= 21017 22389
= 21014 1
+ 21594 21597
* 13161 22392
+ 14274 21616
* 13254 22394
= 22395 1
+ 22392 21603
+ 22394 1
+ 14274 21741
= 22398 22399
spec 21960 21597 21961
spec 22400 21603 22401
* 51 22392
* 583 22392
+ 22403 22404
* 51 22394
* 590 22394
+ 22406 22407
= 22408 1
+ 22392 22404
+ 22394 22407
= 22411 22398
= 22407 1
+ 21602 21600
spec 21883 21600 21884
* 583 21594
* 583 21597
+ 22416 22417
* 590 14274
* 590 21616
+ 22419 22420
= 22421 1
+ 21602 22417
+ 14277 22420
= 22424 21881
= 22420 1
* 583 21596
* 1 22427
* 590 21615
* 5 22429
= 22430 59
= 22429 1
* 583 21595
* 5 22433
* 590 21588
* 17 22435
= 22436 70
= 22435 1
* 583 435
* 127 22439
* 590 583
* 435 22441
= 22442 4575
spec 11089 435 11090
refl 22440
law 22445
subst 22443 22439 21588 22444 22446
* 11293 435
* 14275 1
* 435 11088
= 22449 22450
spec 12682 583 12683
spec 22451 435 22452
* 3156 435
* 4814 583
= 22455 5265
spec 11089 127 11090
refl 22454
law 22458
subst 22456 3156 11293 22457 22459
= 1 22455
* 4814 1
* 590 4575
= 22462 22463
spec 16081 127 16082
spec 22464 435 22465
subst 22461 22454 22433 22466 22459
subst 22438 22454 22448 22460 22467
subst 22438 22448 22440 22453 22468
subst 22438 22440 21598 22447 22469
refl 22434
law 22471
subst 22437 22433 21598 22470 22472
* 2306 21595
spec 16094 21595 16095
* 4593 21595
* 14375 21588
* 1 21588
= 22477 22478
refl 22476
law 22480
subst 22479 4593 2306 16101 22481
= 1 22477
spec 16108 21595 16109
subst 22483 22476 22427 22484 22481
subst 22432 22476 22474 22482 22485
subst 22432 22474 22434 22475 22486
subst 22432 22434 21599 22473 22487
refl 22428
law 22489
subst 22431 22427 21599 22488 22490
* 5265 21596
* 2370 1
* 5 11088
= 22493 22494
spec 85 583 5410
spec 22495 21596 22496
* 4594 21596
* 13295 21615
* 1 21615
= 22499 22500
refl 22498
law 22502
subst 22501 4594 5265 13298 22503
= 1 22499
spec 16081 1 16082
spec 14336 21596 22506
subst 22505 22498 22417 22507 22503
subst 22426 22498 22492 22504 22508
subst 22426 22492 22428 22497 22509
subst 22426 22428 21600 22491 22510
refl 22423
law 22512
subst 22425 22417 21600 22511 22513
+ 1 22420
= 22421 22515
= 22419 1
* 583 5406
* 1 22518
* 590 12332
* 5 22520
= 22521 59
= 22520 1
* 5 3156
= 14555 70
refl 22524
law 22526
subst 22525 3156 11293 22457 22527
* 2306 127
spec 16094 127 16095
* 4593 127
* 14375 435
= 22532 4411
refl 22531
law 22534
subst 22533 4593 2306 16101 22535
= 1 22532
spec 16108 127 16109
subst 22537 22531 22518 22538 22535
subst 22523 22531 22529 22536 22539
subst 22523 22529 22524 22530 22540
subst 22523 22524 21601 22528 22541
refl 22519
law 22543
subst 22522 22518 21601 22542 22544
* 5265 5406
spec 22495 5406 22496
* 4594 5406
* 13295 12332
* 1 12332
= 22549 22550
refl 22548
law 22552
subst 22551 4594 5265 13298 22553
= 1 22549
spec 14336 5406 22506
subst 22555 22548 22416 22556 22553
subst 22517 22548 22546 22554 22557
subst 22517 22546 22519 22547 22558
subst 22517 22519 21602 22545 22559
refl 22418
law 22561
subst 22516 22416 21602 22560 22562
subst 22422 22423 22414 22514 22563
* 590 21669
+ 22419 11088
= 22565 22566
* 761 8
+ 10936 14380
= 22568 22569
all 22570
spec 74 583 3715
spec 22571 21594 22572
spec 22567 21597 22573
subst 22413 22418 22414 22564 22574
subst 22413 22414 21603 22415 22575
refl 22410
law 22577
subst 22412 22404 21603 22576 22578
+ 1 22407
= 22408 22580
= 22406 1
* 51 21594
* 51 21597
+ 22583 22584
* 51 14274
* 51 21616
+ 22586 22587
= 22588 1
+ 21594 22584
+ 14274 22587
= 22591 21669
spec 56 21597 3715
refl 22590
law 22594
subst 22592 22584 21597 22593 22595
+ 1 22587
= 22588 22597
spec 56 21594 3715
refl 22585
law 22600
subst 22598 22583 21594 22599 22601
subst 22589 22590 22392 22596 22602
* 51 21669
+ 22586 55
= 22604 22605
spec 4037 21594 4038
spec 22606 21597 22607
subst 22582 22585 22392 22603 22608
refl 22405
law 22610
subst 22581 22403 22392 22609 22611
subst 22409 22410 22397 22579 22612
spec 13353 22392 13354
subst 22396 22405 22397 22613 22614
subst 22396 22397 21605 22402 22615
* 13161 21006
* 13254 21013
= 22618 13351
= 21013 1
* 1 2339
+ 64 22621
* 22622 127
+ 9872 15883
* 22624 435
= 22625 1
* 64 127
* 22621 127
+ 22627 22628
* 15883 435
+ 14538 22630
= 22631 1
+ 21594 22628
+ 14274 22630
= 22634 21669
= 22630 1
* 2339 127
* 1 22637
* 11086 435
* 5 22639
= 22640 59
= 22639 1
* 5 12330
* 17 22439
= 22644 70
spec 14324 127 14325
refl 22643
law 22647
subst 22645 12330 21595 22646 22648
spec 14348 127 14349
subst 22642 22643 21596 22649 22650
refl 22638
law 22652
subst 22641 22637 21596 22651 22653
* 15883 1
* 5 13285
= 22655 22656
spec 85 2339 5410
spec 22657 127 22658
subst 22636 22638 21597 22654 22659
refl 22633
law 22661
subst 22635 22628 21597 22660 22662
+ 1 22630
= 22631 22664
spec 22277 127 22278
refl 22629
law 22667
subst 22665 22627 21594 22666 22668
subst 22632 22633 22392 22663 22669
* 22624 1
+ 22275 22655
= 22671 22672
spec 22291 22621 22292
spec 22673 127 22674
subst 22626 22629 22392 22670 22675
= 21013 4411
= 21012 1
+ 1 4411
* 5 22679
* 17 22298
= 22681 1
* 5 4411
+ 59 22683
* 17 2306
+ 69 22685
= 22686 1
+ 64 22683
+ 9872 22685
= 22689 9873
= 22685 1
* 64 435
spec 22277 435 22278
= 14259 5265
refl 1539
law 22695
subst 22694 59 64 22313 22696
= 1 14259
spec 84 435 22318
subst 22698 1539 22683 22699 22696
subst 22691 1539 22692 22697 22700
subst 22691 22692 22621 22693 22701
refl 22688
law 22703
subst 22690 22683 22621 22702 22704
+ 1 22685
= 22686 22706
refl 22684
law 22708
subst 22707 59 64 22313 22709
subst 22687 22688 22622 22705 22710
spec 13997 1 13998
spec 72 4411 22712
subst 22682 22684 22622 22711 22713
= 21012 70
= 973 1
* 10868 1
= 22347 1
+ 55 4575
= 22349 1
+ 1 4575
= 22351 8
refl 22721
law 22723
subst 22722 4575 4411 22116 22724
+ 1 4593
= 22349 22726
refl 22719
law 22728
subst 22727 55 1 4142 22729
subst 22720 22721 22679 22725 22730
spec 21184 1 21185
subst 22718 22719 22679 22731 22732
= 973 64
refl 20467
law 22735
subst 22734 634 10868 10888 22736
subst 22716 22717 22679 22733 22737
refl 21005
law 22739
subst 22715 20467 22679 22738 22740
subst 22678 22680 22622 22714 22741
subst 22677 21005 22622 22742 21354
subst 22620 22623 22392 22676 22743
refl 22617
law 22745
subst 22619 21006 22392 22744 22746
* 1 21013
= 21014 22748
refl 21007
law 22750
subst 22749 844 13161 13182 22751
subst 22391 22617 22393 22747 22752
subst 22391 22393 21605 22616 22753
refl 21011
law 22755
subst 22390 21007 21605 22754 22756
subst 21018 21966 21614 22388 22757
subst 21018 21614 21609 21965 22758
subst 21610 21011 21609 22759 22756
* 5 21588
* 1 22761
+ 22762 22231
+ 22621 22763
+ 64 22764
+ 112 127
* 22765 22766
* 17 21617
* 5 22768
+ 22769 14303
+ 15883 22770
+ 9872 22771
+ 127 435
* 22772 22773
= 22774 1
+ 21585 21594
+ 22776 21638
+ 12615 14274
+ 22778 21643
= 22779 1
+ 22778 1
= 22781 21701
spec 22024 21594 22025
spec 22782 21638 22783
subst 22780 21648 21609 21699 22784
* 64 22766
* 22764 22766
+ 22786 22787
* 9872 22773
* 22771 22773
+ 22789 22790
= 22791 1
+ 22776 22787
+ 22778 22790
= 22794 22781
= 22790 1
+ 21587 21597
+ 22797 21713
+ 21625 21616
+ 22799 21718
= 22800 1
+ 22799 1
= 22802 21767
* 112 14275
* 17 22804
+ 22805 5
+ 22806 1
+ 22805 8
= 22807 22808
all 22809
spec 23 21587 3715
spec 22810 21597 22811
spec 22803 21713 22812
subst 22801 21730 21638 21765 22813
* 22621 22766
* 22763 22766
+ 22815 22816
* 15883 22773
* 22770 22773
+ 22818 22819
= 22820 1
+ 22797 22816
+ 22799 22819
= 22823 22802
= 22819 1
+ 21591 21600
+ 22826 21787
+ 21628 21620
+ 22828 21792
= 22829 1
+ 22828 1
= 22831 21835
* 435 21819
* 112 22833
* 17 22834
+ 22835 5
+ 22836 1
+ 22835 8
= 22837 22838
all 22839
spec 23 21591 3715
spec 22840 21600 22841
spec 22832 21787 22842
subst 22830 21811 21713 21833 22843
* 22762 22766
* 22231 22766
+ 22845 22846
* 22769 22773
* 14303 22773
+ 22848 22849
= 22850 1
+ 22826 22846
+ 22828 22849
= 22853 22831
= 22849 1
* 22231 127
+ 22237 22856
+ 22239 14539
= 22858 1
+ 21593 22856
+ 21630 14539
= 22861 21667
= 14539 1
* 1 22529
= 14550 59
= 14549 1
subst 22866 22524 21601 22528 22530
refl 22864
law 22868
subst 22865 22529 21601 22867 22869
spec 22266 127 22267
subst 22863 22864 21602 22870 22871
refl 22860
law 22873
subst 22862 22856 21602 22872 22874
+ 1 14539
= 22858 22876
refl 22857
law 22878
subst 22877 22237 21593 22269 22879
subst 22859 22860 21787 22875 22880
* 14303 128
+ 22239 22264
= 22882 22883
* 14305 8
* 14305 5
+ 22886 14571
= 22885 22887
all 22888
spec 74 22231 3715
spec 22889 112 22890
spec 22884 127 22891
subst 22855 22857 21787 22881 22892
refl 22852
law 22894
subst 22854 22846 21787 22893 22895
+ 1 22849
= 22850 22897
= 22848 1
* 22762 112
* 22762 127
+ 22900 22901
* 22769 127
* 22769 435
+ 22903 22904
= 22905 1
+ 21591 22901
+ 21628 22904
= 22908 21665
= 22904 1
* 22761 127
* 1 22911
* 22768 435
* 5 22913
= 22914 59
= 22913 1
* 21588 127
* 5 22917
* 21617 435
* 17 22919
= 22920 70
= 22919 1
* 435 11293
* 583 14275
= 22924 1
* 21595 583
* 21588 1
* 435 4594
= 22927 22928
spec 12682 435 12683
spec 22929 583 22930
* 12330 583
* 22439 590
= 22933 5302
refl 22932
law 22935
subst 22934 12330 21595 22646 22936
= 1 22933
* 22439 1
* 583 4575
= 22939 22940
spec 14337 127 14338
spec 22941 583 22942
subst 22938 22932 22923 22943 22936
subst 22925 22932 22926 22937 22944
subst 22925 22926 21598 22931 22945
* 435 3156
* 583 4814
= 22948 4594
refl 22947
law 22950
subst 22949 3156 11293 22457 22951
* 21617 1
* 583 11088
= 22953 22954
spec 14337 583 14338
spec 22955 127 22956
subst 22922 22947 22923 22952 22957
subst 22922 22923 21598 22946 22958
refl 22918
law 22960
subst 22921 22917 21598 22959 22961
* 22768 1
* 17 22953
= 22963 22964
spec 12625 21588 12626
spec 22965 127 22966
subst 22916 22918 21599 22962 22967
refl 22912
law 22969
subst 22915 22911 21599 22968 22970
* 22769 1
* 5 22963
= 22972 22973
spec 85 22761 5410
spec 22974 127 22975
subst 22910 22912 21600 22971 22976
refl 22907
law 22978
subst 22909 22901 21600 22977 22979
+ 1 22904
= 22905 22981
= 22903 1
* 22761 112
* 1 22984
* 22768 127
* 5 22986
= 22987 59
= 22986 1
* 21588 112
* 5 22990
* 21617 127
* 17 22992
= 22993 70
= 22992 1
* 435 5572
* 583 5439
= 22997 4594
refl 22996
law 22999
subst 22998 5572 14296 22255 23000
spec 22955 112 22956
subst 22995 22996 22057 23001 23002
subst 22995 22057 21589 22084 23003
refl 22991
law 23005
subst 22994 22990 21589 23004 23006
spec 22965 112 22966
subst 22989 22991 21590 23007 23008
refl 22985
law 23010
subst 22988 22984 21590 23009 23011
spec 22974 112 22975
subst 22983 22985 21591 23012 23013
refl 22902
law 23015
subst 22982 22900 21591 23014 23016
subst 22906 22907 22826 22980 23017
* 22769 128
+ 22903 22972
= 23019 23020
* 112 21819
* 17 23022
* 23023 8
* 23023 5
* 23023 1
+ 23025 23026
= 23024 23027
all 23028
spec 74 22762 3715
spec 23029 112 23030
spec 23021 127 23031
subst 22899 22902 22826 23018 23032
refl 22847
law 23034
subst 22898 22845 22826 23033 23035
subst 22851 22852 22827 22896 23036
* 22770 1
+ 22972 22264
= 23038 23039
+ 23023 5
* 23041 1
+ 23026 59
= 23042 23043
all 23044
spec 80 22762 3715
spec 23045 22231 23046
spec 23040 22766 23047
subst 22825 22847 22827 23037 23048
subst 22825 22827 21713 22844 23049
refl 22822
law 23051
subst 22824 22816 21713 23050 23052
+ 1 22819
= 22820 23054
= 22818 1
* 22621 112
+ 23057 22628
* 15883 127
+ 23059 22630
= 23060 1
+ 21587 22628
+ 21625 22630
= 23063 21658
refl 23062
law 23065
subst 23064 22628 21597 22660 23066
= 23060 22664
= 23059 1
* 1 22145
* 11086 127
* 5 23071
= 23072 59
= 23071 1
subst 23074 22139 21586 22144 22146
refl 23070
law 23076
subst 23073 22145 21586 23075 23077
spec 22657 112 22658
subst 23069 23070 21587 23078 23079
refl 23058
law 23081
subst 23068 23057 21587 23080 23082
subst 23061 23062 22797 23067 23083
* 15883 128
+ 23059 22655
= 23085 23086
* 15890 8
* 15890 5
* 15890 1
+ 23089 23090
= 23088 23091
all 23092
spec 74 22621 3715
spec 23093 112 23094
spec 23087 127 23095
subst 23056 23058 22797 23084 23096
refl 22817
law 23098
subst 23055 22815 22797 23097 23099
subst 22821 22822 22798 23053 23100
* 22771 1
+ 22655 23038
= 23102 23103
+ 15890 5
* 23105 1
+ 23090 59
= 23106 23107
all 23108
spec 80 22621 3715
spec 23109 22763 23110
spec 23104 22766 23111
subst 22796 22817 22798 23101 23112
subst 22796 22798 21638 22814 23113
refl 22793
law 23115
subst 22795 22787 21638 23114 23116
+ 1 22790
= 22791 23118
= 22789 1
+ 22236 22627
+ 12618 14538
= 23122 1
+ 21585 22627
+ 12615 14538
= 23125 21651
refl 23124
law 23127
subst 23126 22627 21594 22666 23128
+ 1 14538
= 23122 23130
refl 23121
law 23132
subst 23131 22236 21585 22279 23133
subst 23123 23124 22776 23129 23134
* 9872 128
+ 12618 22275
= 23136 23137
* 9882 8
* 9882 5
+ 23140 12619
= 23139 23141
all 23142
spec 74 64 3715
spec 23143 112 23144
spec 23138 127 23145
subst 23120 23121 22776 23135 23146
refl 22788
law 23148
subst 23119 22786 22776 23147 23149
subst 22792 22793 22777 23117 23150
* 22772 1
+ 22275 23102
= 23152 23153
spec 22291 22764 22292
spec 23154 22766 23155
subst 22775 22788 22777 23151 23156
subst 22775 22777 21609 22785 23157
* 22765 892
* 22772 1686
= 23160 23152
spec 4564 112 4565
refl 23159
law 23163
subst 23161 892 22766 23162 23164
* 1 1686
= 21003 23166
= 21002 1
* 22298 22679
* 14602 22298
= 23170 1
+ 22622 22763
+ 22624 1
+ 15883 1
+ 9872 23174
= 23173 23175
+ 22287 1
+ 9882 8
= 23177 23178
all 23179
spec 23 64 3715
spec 23180 22621 23181
spec 23176 22763 23182
* 2306 22679
+ 22680 23184
* 14302 22298
+ 22681 23186
= 23187 1
+ 22622 23184
+ 22624 23186
= 23190 23173
= 23186 1
+ 22231 22762
+ 14303 1
+ 1 14303
= 23194 23195
spec 15 22231 3715
spec 23196 22762 23197
* 2306 4411
+ 22107 23199
* 14302 2306
+ 14607 23201
= 23202 1
+ 22231 23199
+ 14303 23201
= 23205 23194
= 23201 1
* 5 22478
* 5 21617
* 17 23209
= 23210 1
* 64 21588
spec 22277 21588 22278
* 59 21588
* 69 21617
* 1 21617
= 23215 23216
refl 23214
law 23218
subst 23217 59 64 22313 23219
= 1 23215
spec 84 21588 22318
subst 23221 23214 23208 23222 23219
subst 23211 23214 23212 23220 23223
subst 23211 23212 22762 23213 23224
* 583 4411
* 5 23226
* 590 2306
* 17 23228
= 23229 70
= 23228 1
* 1 22439
* 5 22441
= 23233 59
refl 23232
law 23235
subst 23234 22439 21588 22444 23236
* 5265 435
spec 22495 435 22496
* 4594 435
* 13295 583
= 23241 5265
refl 23240
law 23243
subst 23242 4594 5265 13298 23244
= 1 23241
spec 14336 435 22506
subst 23246 23240 23226 23247 23244
subst 23231 23240 23238 23245 23248
subst 23231 23238 23232 23239 23249
subst 23231 23232 22478 23237 23250
refl 23227
law 23252
subst 23230 23226 22478 23251 23253
spec 16094 4411 16095
subst 23207 23227 23208 23254 23255
subst 23207 23208 22762 23225 23256
refl 23204
law 23258
subst 23206 23199 22762 23257 23259
+ 1 23201
= 23202 23261
refl 23200
law 23263
subst 23262 22107 22231 22329 23264
subst 23203 23204 23193 23260 23265
* 14302 8
+ 14607 16092
= 23267 23268
* 11452 8
* 11452 5
+ 23271 14562
= 23270 23272
all 23273
spec 74 2306 3715
spec 23274 1 23275
spec 23269 4411 23276
subst 23192 23200 23193 23266 23277
subst 23192 23193 22763 23198 23278
refl 23189
law 23280
subst 23191 23184 22763 23279 23281
+ 1 23186
= 23187 23283
refl 23185
law 23285
subst 23284 22680 22622 22714 23286
subst 23188 23189 23172 23282 23287
spec 22341 22679 22342
subst 23171 23185 23172 23288 23289
subst 23171 23172 22765 23183 23290
* 22298 20467
* 14602 973
= 23293 22339
refl 23292
law 23295
subst 23294 20467 22679 22738 23296
* 1 973
= 21002 23298
refl 20468
law 23300
subst 23299 973 22298 22369 23301
subst 23168 23292 23169 23297 23302
subst 23168 23169 22765 23291 23303
refl 20469
law 23305
subst 23167 20468 22765 23304 23306
subst 21004 23159 22767 23165 23307
subst 21004 22767 21609 23158 23308
subst 21004 21609 21011 22760 23309
subst 21004 21011 14268 21584 23310
mp 20470 21001 23311
mp 20466 3715 23312
intro 23313
gen 23314
mp 14186 14187 23315
intro 23316
dne 23317
mp 20434 3715 23318
intro 23319
gen 23320
mp 14186 14187 23321
intro 23322
dne 23323
mp 20401 3715 23324
intro 23325
gen 23326
mp 14186 14187 23327
intro 23328
dne 23329
intro 23330
intro 23331
intro 23332
gen 23333
gen 23334
gen 23335
gen 23336
gen 23337
mp 1724 20376 23338
intro 23339
mp 1211 3715 3715
intro 23341
intro 23342
mp 1213 3715 23343
intro 23344
dne 23345
spec 1106 112 3715
mp 1034 23347 3715
intro 23348
mp 1108 23346 23349
= 20022 112
= 20023 127
* 4703 590
= 23353 435
* 12330 761
= 23355 583
* 22439 794
= 23357 1
= 1 590
= 9350 1122
imp 23360 89
all 23361
imp 23362 89
+ 1127 794
= 17 23364
imp 23365 89
all 23366
imp 23367 89
imp 23368 89
imp 23363 23369
imp 23370 89
imp 23371 89
imp 1118 23372
imp 23373 89
imp 23374 89
imp 247 23375
imp 23376 89
imp 23377 89
all 23378
imp 23379 89
imp 23380 89
all 23381
imp 23382 89
= 9459 8948
imp 23384 89
all 23385
imp 23386 89
+ 8953 894
= 17 23388
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
imp 23387 23393
imp 23394 89
imp 23395 89
imp 8946 23396
imp 23397 89
imp 23398 89
imp 247 23399
imp 23400 89
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
= 736 8948
imp 23408 89
all 23409
imp 23410 89
+ 8953 112
= 17 23412
imp 23413 89
all 23414
imp 23415 89
imp 23416 89
imp 23411 23417
imp 23418 89
imp 23419 89
imp 8946 23420
imp 23421 89
imp 23422 89
imp 247 23423
imp 23424 89
imp 23425 89
all 23426
imp 23427 89
imp 23428 89
all 23429
imp 23430 89
imp 23431 17209
imp 23407 23432
= 736 9371
imp 23434 89
all 23435
imp 23436 89
+ 9376 112
= 17 23438
imp 23439 89
all 23440
imp 23441 89
imp 23442 89
imp 23437 23443
imp 23444 89
imp 23445 89
imp 9369 23446
imp 23447 89
imp 23448 89
imp 247 23449
imp 23450 89
imp 23451 89
all 23452
imp 23453 89
imp 23454 89
all 23455
imp 23456 89
imp 23457 104
imp 10194 23458
all 23459
spec 1441 894 3715
spec 23460 583 23461
spec 23433 17 23462
mp 23383 23463 3715
mp 1147 23464 3715
refl 583
law 23466
subst 23359 583 17 23465 23467
* 4411 794
= 23469 112
= 8929 1159
imp 23471 89
all 23472
imp 23473 89
+ 1164 761
= 17 23475
imp 23476 89
all 23477
imp 23478 89
imp 23479 89
imp 23474 23480
imp 23481 89
imp 23482 89
imp 1155 23483
imp 23484 89
imp 23485 89
imp 247 23486
imp 23487 89
imp 23488 89
all 23489
imp 23490 89
imp 23491 89
all 23492
imp 23493 89
imp 1118 7922
imp 23495 89
imp 23496 89
imp 247 23497
imp 23498 89
imp 23499 89
all 23500
imp 23501 89
imp 23502 89
all 23503
imp 23504 89
imp 23505 12318
imp 23383 23506
imp 23431 104
imp 9420 23508
all 23509
spec 1441 794 3715
spec 23510 435 23511
spec 23507 5 23512
mp 23494 23513 3715
mp 1184 23514 3715
subst 6778 435 5 23515 7669
* 70 794
= 23517 112
= 1097 1513
imp 23519 89
all 23520
imp 23521 89
+ 1518 590
= 17 23523
imp 23524 89
all 23525
imp 23526 89
imp 23527 89
imp 23522 23528
imp 23529 89
imp 23530 89
imp 1510 23531
imp 23532 89
imp 23533 89
imp 247 23534
imp 23535 89
imp 23536 89
all 23537
imp 23538 89
imp 23539 89
all 23540
imp 23541 89
= 8929 1478
imp 23543 89
all 23544
imp 23545 89
+ 1483 761
= 17 23547
imp 23548 89
all 23549
imp 23550 89
imp 23551 89
imp 23546 23552
imp 23553 89
imp 23554 89
imp 1475 23555
imp 23556 89
imp 23557 89
imp 247 23558
imp 23559 89
imp 23560 89
all 23561
imp 23562 89
imp 23563 89
all 23564
imp 23565 89
imp 15471 9913
imp 23566 23567
imp 15428 104
imp 1184 23569
all 23570
spec 1441 590 3715
spec 23571 127 23572
spec 23568 1 23573
mp 23542 23574 3715
= 633 2863
imp 23576 89
all 23577
imp 23578 89
+ 2868 127
= 17 23580
imp 23581 89
all 23582
imp 23583 89
imp 23584 89
imp 23579 23585
imp 23586 89
imp 23587 89
imp 13550 23588
imp 23589 89
imp 23590 89
imp 247 23591
imp 23592 89
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
= 1109 5564
= 6063 14503
= 127 761
imp 23601 23602
= 4563 13
= 435 5
imp 23604 23605
all 23606
spec 46 112 3715
spec 23607 590 23608
spec 23603 794 23609
+ 894 127
= 23611 1
= 1 5604
refl 5564
law 23614
subst 23613 5564 894 3715 23615
subst 23612 894 5564 23616 3715
mp 23600 23610 23617
subst 23599 112 590 23618 3715
mp 13587 23575 23619
subst 7678 127 1 23620 7680
subst 23518 1 127 23621 3715
subst 23470 5 435 23516 23622
subst 23358 17 583 23468 23623
intro 23624
mp 1186 3715 3715
intro 23626
intro 23627
mp 1188 3715 23628
intro 23629
dne 23630
mp 1186 23625 23631
intro 23632
mp 999 3715 3715
intro 23634
intro 23635
mp 1188 3715 23636
intro 23637
dne 23638
mp 999 23633 23639
intro 23640
mp 1189 3715 3715
intro 23642
intro 23643
mp 1191 3715 23644
intro 23645
dne 23646
mp 1189 23641 23647
intro 23648
mp 1184 3715 3715
intro 23650
intro 23651
mp 1191 3715 23652
intro 23653
dne 23654
mp 1184 23649 23655
intro 23656
mp 1192 3715 3715
intro 23658
intro 23659
mp 1194 3715 23660
intro 23661
dne 23662
mp 1192 23657 23663
intro 23664
mp 1147 3715 3715
intro 23666
intro 23667
mp 1194 3715 23668
intro 23669
dne 23670
mp 1147 23665 23671
intro 23672
mp 1195 3715 3715
intro 23674
intro 23675
mp 1197 3715 23676
intro 23677
dne 23678
mp 1195 23673 23679
intro 23680
mp 1110 3715 3715
intro 23682
intro 23683
mp 1197 3715 23684
intro 23685
dne 23686
mp 1110 23681 23687
intro 23688
mp 1198 23689 3715
mp 23356 3715 23690
intro 23691
gen 23692
mp 1200 3715 23693
intro 23694
dne 23695
mp 23354 3715 23696
intro 23697
gen 23698
mp 1203 3715 23699
intro 23700
dne 23701
mp 23352 3715 23702
intro 23703
gen 23704
mp 1206 3715 23705
intro 23706
dne 23707
mp 23351 3715 23708
intro 23709
gen 23710
mp 1209 23350 23711
intro 23712
dne 23713
intro 23714
intro 23715
intro 23716
intro 23717
intro 23718
gen 23719
gen 23720
gen 23721
gen 23722
gen 23723
gen 23724
gen 23725
mp 1454 23340 23726
intro 23727
imp 20299 11506
imp 23729 89
imp 23730 89
imp 247 23731
imp 23732 89
imp 23733 89
all 23734
imp 23735 89
imp 23736 89
all 23737
imp 23738 89
imp 20310 104
imp 23739 23740
all 23741
all 23742
imp 1441 23743
all 23744
imp 1341 104
imp 1282 23746
all 23747
all 23748
ind 1441
spec 1343 5 3715
mp 1282 23751 3715
subst 9710 51 1 20291 23752
intro 23753
intro 23754
gen 23755
gen 23756
mp 23749 23750 23757
= 17 374
imp 23759 89
imp 999 23760
imp 23761 89
imp 23762 89
all 23763
imp 6169 286
all 23765
all 23766
imp 23767 6188
imp 23768 89
imp 23769 89
imp 247 23770
imp 23771 89
imp 23772 89
all 23773
imp 23774 89
imp 23775 89
all 23776
imp 23777 89
= 5 642
imp 23779 89
imp 12207 23780
imp 23781 89
imp 23782 89
all 23783
imp 23784 89
imp 23778 23785
spec 1412 17 3715
spec 23786 5 23787
mp 23739 23788 3715
= 17 642
imp 23790 89
imp 12207 23791
imp 23792 89
imp 23793 89
all 23794
imp 23767 11335
imp 23796 89
imp 23797 89
imp 247 23798
imp 23799 89
imp 23800 89
all 23801
imp 23802 89
imp 23803 89
all 23804
imp 23805 89
imp 9634 6491
imp 23807 89
imp 23808 89
imp 247 23809
imp 23810 89
imp 23811 89
all 23812
imp 23813 89
imp 23814 89
all 23815
imp 23816 89
= 5 20467
imp 23818 89
imp 14184 23819
imp 23820 89
imp 23821 89
all 23822
imp 23823 89
imp 23817 23824
spec 1412 112 3715
spec 23825 5 23826
mp 23806 23827 3715
= 11694 1
mp 23790 3715 3715
intro 23830
intro 23831
mp 23792 3715 23832
intro 23833
dne 23834
subst 8071 17 642 23835 8461
= 11694 20467
imp 14184 9710
imp 930 23838
imp 14931 104
imp 1820 23840
all 23841
spec 23842 5 3715
spec 23839 1 23843
= 112 639
imp 23845 89
imp 965 23846
mp 965 3715 3715
intro 23848
intro 23849
mp 23847 3715 23850
intro 23851
dne 23852
mp 965 23844 23853
mp 12207 3715 3715
intro 23855
intro 23856
mp 23792 3715 23857
intro 23858
dne 23859
mp 12207 23854 23860
refl 639
law 23862
subst 23837 5 1 23861 23863
subst 23829 642 17 23836 23864
mp 23845 3715 3715
intro 23866
intro 23867
mp 23847 3715 23868
intro 23869
dne 23870
subst 11085 639 17 23865 23871
mp 11597 3715 23872
intro 23873
gen 23874
mp 23795 23828 23875
intro 23876
dne 23877
mp 37 3715 23878
intro 23879
gen 23880
mp 23764 23789 23881
intro 23882
dne 23883
intro 23884
intro 23885
gen 23886
gen 23887
intro 23888
gen 23889
mp 23745 23758 23890
mp 1442 23728 23891
intro 23892
imp 23764 89
= 112 642
imp 23895 89
imp 12207 23896
imp 23897 89
imp 23898 89
all 23899
imp 23900 89
= 127 20467
imp 23902 89
imp 14184 23903
imp 23904 89
imp 23905 89
all 23906
imp 23907 89
spec 23906 1 3715
= 583 278
imp 23910 89
all 23911
imp 23912 89
imp 23913 89
imp 276 23914
imp 23915 89
imp 11746 23916
imp 969 23917
all 23918
all 23919
imp 23920 11770
imp 23921 89
imp 23922 89
imp 11739 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
spec 12205 17 3715
= 269 11796
imp 23930 89
all 23931
imp 23932 89
+ 11801 267
= 435 23934
imp 23935 89
all 23936
imp 23937 89
imp 23938 89
imp 23933 23939
imp 23940 89
imp 818 23941
imp 1372 23942
all 23943
all 23944
imp 23945 11709
imp 23946 89
imp 23947 89
imp 11794 23948
imp 23949 89
spec 23926 5 3715
+ 2863 1
= 23952 11835
imp 23953 89
all 23954
imp 23955 89
+ 11840 2471
= 583 23957
imp 23958 89
all 23959
imp 23960 89
imp 23961 89
imp 23956 23962
imp 23963 89
imp 11833 23964
imp 6671 23965
= 269 11852
imp 23967 89
all 23968
imp 23969 89
+ 11857 267
= 590 23971
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
imp 23970 23976
imp 23977 89
imp 599 23978
imp 6472 23979
all 23980
spec 23981 5 3715
spec 23966 1 23982
mp 2781 23983 11901
mp 818 23984 3715
intro 23985
intro 23986
gen 23987
gen 23988
mp 23945 3715 23989
mp 11708 23990 3715
intro 23991
mp 23947 11820 23992
intro 23993
mp 23950 23951 23994
intro 23995
mp 23928 23929 23996
intro 23997
mp 12207 3715 23998
+ 1377 1
= 24000 11919
imp 24001 89
all 24002
imp 24003 89
+ 11924 1376
= 112 24005
imp 24006 89
all 24007
imp 24008 89
imp 24009 89
imp 24004 24010
imp 24011 89
spec 11973 642 12042
mp 11944 24013 3715
+ 974 1
= 24015 11946
imp 24016 89
all 24017
imp 24018 89
+ 11951 973
= 127 24020
imp 24021 89
all 24022
imp 24023 89
imp 24024 89
imp 24019 24025
imp 24026 89
imp 12067 24027
imp 12052 24028
imp 2781 23942
all 24030
spec 24031 127 3715
spec 24029 1 24032
mp 12048 24033 12086
mp 11708 24034 3715
mp 24012 24014 24035
mp 23895 23999 24036
intro 24037
mp 23898 23909 24038
intro 24039
mp 23908 3715 24040
intro 24041
gen 24042
mp 11710 11724 24043
intro 24044
dne 24045
intro 24046
mp 1358 3715 12103
intro 24048
dne 24049
mp 1356 24047 24050
intro 24051
mp 851 3715 3715
intro 24053
intro 24054
mp 1358 3715 24055
intro 24056
dne 24057
mp 851 24052 24058
intro 24059
mp 1359 3715 3715
intro 24061
intro 24062
mp 1361 3715 24063
intro 24064
dne 24065
mp 1359 24060 24066
intro 24067
mp 1361 3715 12127
intro 24069
dne 24070
mp 247 24068 24071
intro 24072
mp 1362 24073 3715
mp 23901 3715 24074
intro 24075
gen 24076
mp 1364 3715 24077
intro 24078
dne 24079
mp 23894 3715 24080
intro 24081
gen 24082
mp 1367 3715 24083
intro 24084
dne 24085
intro 24086
gen 24087
gen 24088
mp 1413 23893 24089
intro 24090
mp 1331 3715 17699
intro 24092
dne 24093
mp 1329 17696 24094
intro 24095
mp 289 3715 3715
intro 24097
intro 24098
mp 1331 3715 24099
intro 24100
dne 24101
mp 289 24096 24102
intro 24103
mp 1332 3715 3715
intro 24105
intro 24106
mp 1334 3715 24107
intro 24108
dne 24109
mp 1332 24104 24110
intro 24111
mp 1334 3715 12127
intro 24113
dne 24114
mp 247 24112 24115
intro 24116
mp 1335 24117 3715
mp 17628 3715 24118
intro 24119
gen 24120
mp 1337 3715 24121
intro 24122
dne 24123
mp 17627 3715 24124
intro 24125
gen 24126
mp 1340 3715 24127
intro 24128
dne 24129
intro 24130
gen 24131
mp 1344 24091 24132
intro 24133
imp 204 89
spec 630 1 3715
spec 629 5 24136
mp 24135 24137 3715
mp 186 3715 24138
intro 24139
dne 24140
intro 24141
gen 24142
gen 24143
mp 1317 24134 24144
intro 24145
* 55 51
= 24147 1
+ 0 5
= 24149 5
+ 0 17
= 24151 17
= 24147 5
imp 17600 1231
imp 1070 1291
imp 24155 89
imp 24156 89
imp 17772 24157
imp 24158 89
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
all 24163
imp 24164 89
imp 24165 89
all 24166
imp 24167 89
imp 24168 89
all 24169
imp 24170 89
imp 17771 24171
imp 24172 89
imp 24154 24173
imp 24174 89
imp 24153 24175
imp 1402 24176
imp 301 24177
imp 1437 24178
imp 24152 24179
= 1233 112
imp 2261 1231
imp 1796 1291
imp 24183 89
imp 24184 89
imp 2267 24185
imp 24186 89
imp 24187 89
all 24188
imp 24189 89
imp 24190 89
all 24191
imp 24192 89
imp 24193 89
all 24194
imp 24195 89
imp 24196 89
all 24197
imp 24198 89
imp 2266 24199
imp 24200 89
imp 24182 24201
imp 24202 89
imp 1284 24203
imp 999 24204
imp 1282 24205
imp 18433 24206
imp 24181 24207
all 24208
+ 0 127
= 24210 127
imp 9666 1231
imp 1503 1291
imp 24213 89
imp 24214 89
imp 9672 24215
imp 24216 89
imp 24217 89
all 24218
imp 24219 89
imp 24220 89
all 24221
imp 24222 89
imp 24223 89
all 24224
imp 24225 89
imp 24226 89
all 24227
imp 24228 89
imp 9671 24229
imp 24230 89
imp 24212 24231
imp 24232 89
imp 1284 24233
imp 12207 24234
imp 1282 24235
imp 1258 24236
imp 24211 24237
all 24238
all 24239
imp 9722 1231
imp 2192 1291
imp 24242 89
imp 24243 89
imp 9728 24244
imp 24245 89
imp 24246 89
all 24247
imp 24248 89
imp 24249 89
all 24250
imp 24251 89
imp 24252 89
all 24253
imp 24254 89
imp 24255 89
all 24256
imp 24257 89
imp 9727 24258
imp 24259 89
imp 24241 24260
imp 24261 89
imp 1284 24262
imp 999 24263
imp 1282 24264
imp 930 24265
imp 17745 24266
all 24267
all 24268
all 24269
imp 17816 1102
imp 1282 1190
imp 24272 89
imp 24273 89
imp 1147 24274
imp 24275 89
imp 24276 89
imp 17822 24277
imp 24278 89
imp 24279 89
all 24280
imp 24281 89
imp 24282 89
all 24283
imp 24284 89
imp 24285 89
all 24286
imp 24287 89
imp 24288 89
all 24289
imp 24290 89
imp 17821 24291
imp 24292 89
imp 24271 24293
imp 24294 89
imp 1096 24295
imp 999 24296
imp 1282 24297
imp 1070 24298
imp 17772 24299
all 24300
all 24301
all 24302
all 24303
spec 19969 0 19970
spec 24304 51 24305
spec 24270 5 24306
spec 24240 1 24307
spec 24209 51 24308
spec 24180 1 24309
spec 3 5 3715
mp 24150 24310 24311
mp 843 24312 3715
mp 301 24313 3715
mp 843 24314 3715
* 233 51
= 24316 1
= 24316 52
refl 24147
law 24319
subst 24318 55 1 4142 24320
subst 24317 52 1 13261 24321
mp 24148 24315 24322
mp 17766 3715 24323
intro 24324
gen 24325
mp 887 18353 24326
intro 24327
dne 24328
gen 24329
mp 1313 24146 24330
intro 24331
spec 181 583 3715
= 8929 5
imp 24334 89
all 24335
imp 24336 89
imp 9905 24337
imp 9280 24338
imp 108 13133
imp 12288 24340
all 24341
spec 125 844 3715
spec 24342 435 24343
spec 24339 583 24344
mp 1101 24345 3715
mp 1108 24346 23349
mp 19898 24333 24347
intro 24348
dne 24349
intro 24350
mp 1103 3715 24351
= 3101 794
imp 14931 8212
imp 24354 89
imp 24355 89
imp 2216 24356
imp 24357 89
imp 24358 89
imp 2192 24359
imp 24360 89
imp 24361 89
imp 24353 24362
imp 24363 89
imp 24364 89
all 24365
imp 24366 89
imp 24367 89
all 24368
imp 24369 89
imp 24370 89
all 24371
imp 24372 89
spec 1208 112 3715
= 5575 761
= 1097 1478
imp 24376 89
all 24377
imp 24378 89
+ 1483 590
= 17 24380
imp 24381 89
all 24382
imp 24383 89
imp 24384 89
imp 24379 24385
imp 24386 89
imp 24387 89
imp 1475 24388
imp 24389 89
imp 24390 89
imp 247 24391
imp 24392 89
imp 24393 89
all 24394
imp 24395 89
imp 24396 89
all 24397
imp 24398 89
imp 21244 89
imp 14184 24400
imp 24401 89
imp 24402 89
imp 1538 24403
imp 24404 89
imp 24405 89
imp 24399 24406
imp 24407 89
imp 24408 89
imp 24375 24409
imp 24410 89
imp 24411 89
all 24412
imp 24413 89
imp 24414 89
all 24415
imp 24416 89
spec 24371 17 3715
imp 21236 89
imp 12207 24419
imp 24420 89
imp 24421 89
imp 1070 24422
imp 24423 89
imp 24424 89
imp 12393 24425
imp 24426 89
imp 24427 89
imp 12702 24428
imp 24429 89
imp 24430 89
all 24431
imp 24432 89
spec 24415 5 3715
spec 24431 1 3715
mp 1034 3715 3715
mp 1070 3715 3715
mp 1096 23634 3715
intro 24438
mp 1617 18322 24439
intro 24440
mp 1734 24437 24441
intro 24442
mp 1737 24436 24443
intro 24444
mp 1740 24435 24445
intro 24446
mp 24433 24434 24447
intro 24448
mp 24417 24418 24449
intro 24450
mp 24373 24374 24451
intro 24452
intro 24453
mp 1211 24352 24454
intro 24455
intro 24456
intro 24457
intro 24458
intro 24459
intro 24460
gen 24461
gen 24462
gen 24463
gen 24464
gen 24465
gen 24466
gen 24467
mp 1226 24332 24468
intro 24469
mp 891 3715 16478
imp 108 11882
imp 1731 24472
spec 11895 1 11896
spec 24473 5 24474
mp 186 24475 3715
mp 204 24476 3715
mp 17591 17592 24477
intro 24478
dne 24479
intro 24480
mp 1026 24471 24481
intro 24482
intro 24483
gen 24484
gen 24485
mp 1032 24470 24486
intro 24487
imp 1368 89
all 24489
imp 24490 89
imp 888 24491
all 24492
imp 1341 89
all 24494
imp 24495 89
ind 888
spec 24494 51 3715
mp 301 24498 3715
intro 24499
mp 24496 24497 24500
imp 20310 89
all 24502
imp 24503 89
spec 24502 58 3715
s 13855
+ 24506 1
= 24507 2786
imp 24508 89
all 24509
imp 24510 89
+ 2791 13855
= 17 24512
imp 24513 89
all 24514
imp 24515 89
imp 24516 89
imp 24511 24517
imp 24518 89
imp 24519 89
imp 20299 24520
imp 24521 89
imp 24522 89
imp 247 24523
imp 24524 89
imp 24525 89
all 24526
imp 24527 89
imp 24528 89
all 24529
imp 24530 89
imp 1402 24531
spec 884 5 3715
spec 24532 1 24533
mp 843 24534 3715
mp 882 24505 24535
intro 24536
mp 24504 3715 24537
intro 24538
gen 24539
mp 887 3715 24540
intro 24541
dne 24542
intro 24543
gen 24544
mp 24493 24501 24545
mp 889 24488 24546
intro 24547
* 634 127
s 24549
+ 24550 1
= 24551 2786
imp 24552 89
all 24553
imp 24554 89
+ 2791 24549
= 17 24556
imp 24557 89
all 24558
imp 24559 89
imp 24560 89
imp 24555 24561
imp 24562 89
imp 24563 89
imp 20299 24564
imp 24565 89
imp 24566 89
imp 247 24567
imp 24568 89
imp 24569 89
all 24570
imp 24571 89
imp 24572 89
all 24573
imp 24574 89
* 844 435
s 24576
+ 24577 1
= 24578 6174
imp 24579 89
all 24580
imp 24581 89
+ 6179 24576
= 17 24583
imp 24584 89
all 24585
imp 24586 89
imp 24587 89
imp 24582 24588
imp 24589 89
imp 24590 89
imp 23767 24591
imp 24592 89
imp 24593 89
imp 247 24594
imp 24595 89
imp 24596 89
all 24597
imp 24598 89
imp 24599 89
all 24600
imp 24601 89
imp 24590 16623
imp 24603 89
imp 24604 89
all 24605
imp 24606 89
imp 24607 89
all 24608
* 369 17
spec 16643 24610 16668
* 938 583
s 24612
+ 24613 1
= 24614 6477
imp 24615 89
all 24616
imp 24617 89
+ 6482 24612
= 17 24619
imp 24620 89
all 24621
imp 24622 89
imp 24623 89
imp 24618 24624
imp 24625 89
imp 24626 89
imp 9634 24627
imp 24628 89
imp 24629 89
imp 247 24630
imp 24631 89
imp 24632 89
all 24633
imp 24634 89
imp 24635 89
all 24636
imp 24637 89
* 903 590
s 24639
+ 24640 1
= 24641 8495
imp 24642 89
all 24643
imp 24644 89
+ 8500 24639
= 17 24646
imp 24647 89
all 24648
imp 24649 89
imp 24650 89
imp 24645 24651
imp 24652 89
imp 24653 89
imp 19133 24654
imp 24655 89
imp 24656 89
imp 247 24657
imp 24658 89
imp 24659 89
all 24660
imp 24661 89
imp 24662 89
all 24663
imp 24664 89
= 435 278
imp 24666 89
all 24667
imp 24668 89
imp 24669 89
imp 276 24670
imp 24671 89
imp 11717 24672
imp 6472 24673
all 24674
all 24675
= 112 24619
imp 24677 89
all 24678
imp 24679 89
imp 24680 89
imp 24618 24681
imp 24682 89
imp 24683 89
imp 24676 24684
imp 24685 89
imp 24686 89
imp 16728 24687
imp 24688 89
imp 24689 89
all 24690
imp 24691 89
spec 24663 5 3715
spec 24690 1 3715
= 269 16818
imp 24695 89
all 24696
imp 24697 89
+ 16823 267
= 583 24699
imp 24700 89
all 24701
imp 24702 89
imp 24703 89
imp 24698 24704
imp 24705 89
spec 16873 58 16877
mp 16836 24707 16886
= 23952 16843
imp 24709 89
all 24710
imp 24711 89
+ 16848 2471
= 590 24713
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
imp 24712 24718
imp 24719 89
imp 16906 24720
imp 16891 24721
= 269 16922
imp 24723 89
all 24724
imp 24725 89
+ 16927 267
= 761 24727
imp 24728 89
all 24729
imp 24730 89
imp 24731 89
imp 24726 24732
imp 24733 89
imp 770 24734
imp 898 24735
all 24736
spec 24737 5 3715
spec 24722 1 24738
mp 969 24739 3715
mp 16618 24740 17100
mp 24706 24708 24741
intro 24742
mp 969 24743 17118
mp 285 3715 24744
intro 24745
* 6 17
s 24747
+ 24748 1
= 24749 17127
imp 24750 89
all 24751
imp 24752 89
+ 17132 24747
= 435 24754
imp 24755 89
all 24756
imp 24757 89
imp 24758 89
imp 24753 24759
imp 24760 89
+ 1045 1
= 24762 17143
imp 24763 89
all 24764
imp 24765 89
+ 17148 1044
= 435 24767
imp 24768 89
all 24769
imp 24770 89
imp 24771 89
imp 24766 24772
imp 24773 89
subst 24774 583 1 17340 3715
subst 24761 590 5 17141 24775
mp 285 3715 24776
intro 24777
mp 16816 24746 24778
intro 24779
dne 24780
intro 24781
intro 24782
gen 24783
gen 24784
mp 23767 3715 24785
mp 24590 24786 3715
intro 24787
mp 24593 16814 24788
intro 24789
mp 24596 24694 24790
intro 24791
mp 24692 24693 24792
intro 24793
intro 24794
mp 24603 3715 17364
intro 24796
dne 24797
mp 16622 24795 24798
intro 24799
mp 24590 3715 3715
intro 24801
intro 24802
mp 24603 3715 24803
intro 24804
dne 24805
mp 24590 24800 24806
intro 24807
mp 24604 24808 3715
mp 24665 3715 24809
intro 24810
gen 24811
mp 24606 3715 24812
intro 24813
dne 24814
mp 24638 3715 24815
intro 24816
gen 24817
mp 24609 24611 24818
intro 24819
dne 24820
intro 24821
mp 833 3715 17394
intro 24823
dne 24824
mp 750 24822 24825
intro 24826
mp 831 3715 3715
intro 24828
intro 24829
mp 833 3715 24830
intro 24831
dne 24832
mp 831 24827 24833
intro 24834
mp 834 3715 3715
intro 24836
intro 24837
mp 836 3715 24838
intro 24839
dne 24840
mp 834 24835 24841
intro 24842
mp 836 3715 12127
intro 24844
dne 24845
mp 247 24843 24846
intro 24847
mp 837 24848 3715
mp 24602 3715 24849
intro 24850
gen 24851
mp 839 3715 24852
intro 24853
dne 24854
mp 24575 3715 24855
intro 24856
gen 24857
mp 842 3715 24858
intro 24859
dne 24860
intro 24861
gen 24862
gen 24863
mp 885 24548 24864
intro 24865
* 369 590
s 24867
= 7 24868
imp 24869 89
all 24870
imp 24871 89
* 1 24868
+ 24873 5
= 761 24874
imp 24875 89
all 24876
imp 24877 89
imp 24878 89
imp 24872 24879
imp 24880 89
imp 24881 89
all 24882
imp 803 89
all 24884
imp 24885 89
= 894 259
imp 24887 89
all 24888
imp 24889 89
imp 24890 89
imp 257 24891
imp 24892 89
imp 24893 89
all 24894
imp 24895 89
all 24896
spec 406 583 3715
spec 24897 435 24898
spec 24886 5 24899
= 169 24868
imp 24901 89
all 24902
imp 24903 89
+ 24873 17
= 761 24905
imp 24906 89
all 24907
imp 24908 89
imp 24909 89
imp 24904 24910
imp 24911 89
* 632 761
s 24913
= 7 24914
imp 24915 89
all 24916
imp 24917 89
* 1 24914
+ 24919 5
= 794 24920
imp 24921 89
all 24922
imp 24923 89
imp 24924 89
imp 24918 24925
imp 24926 89
* 632 583
s 24928
= 169 24929
imp 24930 89
all 24931
imp 24932 89
* 1 24929
+ 24934 17
= 590 24935
imp 24936 89
all 24937
imp 24938 89
imp 24939 89
imp 24933 24940
imp 24941 89
= 7 24929
imp 24943 89
all 24944
imp 24945 89
+ 24934 5
= 590 24947
imp 24948 89
all 24949
imp 24950 89
imp 24951 89
imp 24946 24952
imp 24953 89
imp 24954 104
imp 24942 24955
* 634 590
s 24957
= 169 24958
imp 24959 89
all 24960
imp 24961 89
* 1 24958
+ 24963 17
= 761 24964
imp 24965 89
all 24966
imp 24967 89
imp 24968 89
imp 24962 24969
imp 24970 89
= 7 24958
imp 24972 89
all 24973
imp 24974 89
+ 24963 5
= 761 24976
imp 24977 89
all 24978
imp 24979 89
imp 24980 89
imp 24975 24981
imp 24982 89
imp 24983 104
imp 24971 24984
all 24985
* 369 761
s 24987
= 169 24988
imp 24989 89
all 24990
imp 24991 89
* 1 24988
+ 24993 17
= 794 24994
imp 24995 89
all 24996
imp 24997 89
imp 24998 89
imp 24992 24999
imp 25000 89
= 7 24988
imp 25002 89
all 25003
imp 25004 89
+ 24993 5
= 794 25006
imp 25007 89
all 25008
imp 25009 89
imp 25010 89
imp 25005 25011
imp 25012 89
imp 25013 104
imp 25001 25014
all 25015
all 25016
= 894 533
imp 25018 89
all 25019
imp 25020 89
imp 25021 89
imp 531 25022
imp 25023 89
= 894 688
imp 25025 89
all 25026
imp 25027 89
imp 25028 89
imp 687 25029
imp 25030 89
imp 25031 104
imp 25024 25032
all 25033
all 25034
all 25035
spec 701 435 3715
spec 25036 127 25037
spec 25017 17 25038
spec 24986 1 25039
spec 24956 5 25040
imp 24927 24954
imp 1577 25042
imp 754 16968
all 25044
spec 25045 17 3715
spec 25043 1 25046
mp 1911 25047 3715
mp 24881 25048 3715
mp 11833 25041 25049
mp 12015 25050 3715
subst 24927 1 5 25051 3715
mp 24912 3715 25052
intro 25053
gen 25054
mp 24883 24900 25055
intro 25056
dne 25057
intro 25058
intro 25059
intro 25060
gen 25061
gen 25062
gen 25063
gen 25064
gen 25065
gen 25066
gen 25067
mp 828 24866 25068
intro 25069
imp 434 354
imp 315 25071
all 25072
= 7777 5
imp 25074 89
all 25075
imp 25076 89
imp 25077 89
imp 25073 25078
imp 25079 89
imp 25080 89
imp 315 25081
imp 25082 89
imp 25083 89
all 25084
+ 1771 1
= 25086 5
imp 25087 89
all 25088
imp 25089 89
imp 25090 89
imp 357 25091
imp 25092 89
imp 25093 89
imp 315 25094
imp 25095 89
imp 25096 89
all 25097
imp 25098 89
spec 367 113 3715
spec 25099 5 25100
imp 803 266
imp 1372 25102
all 25103
all 25104
imp 25105 89
imp 1425 25106
imp 25107 89
imp 25108 89
all 25109
imp 25110 89
imp 25111 89
all 25112
imp 25113 89
imp 770 721
imp 754 25115
all 25116
all 25117
imp 25118 89
all 25119
imp 14168 354
imp 315 25121
all 25122
imp 803 721
imp 1372 25124
all 25125
all 25126
imp 25127 89
all 25128
imp 25129 89
imp 9895 25130
imp 25123 25131
imp 315 25132
imp 16967 721
imp 582 25134
all 25135
all 25136
imp 25137 89
all 25138
imp 25139 89
imp 9905 25140
imp 357 25141
imp 315 25142
all 25143
= 1035 592
imp 25145 89
all 25146
imp 25147 89
imp 25148 89
imp 589 25149
imp 25150 89
imp 25151 721
imp 582 25152
all 25153
all 25154
imp 25155 89
all 25156
imp 25157 89
imp 11878 25158
imp 357 25159
imp 315 25160
all 25161
all 25162
spec 734 127 3715
spec 25163 112 25164
spec 25144 17 25165
spec 25133 1 25166
mp 315 25167 3715
mp 25073 25168 3715
= 2162 7776
imp 25170 89
all 25171
imp 25172 89
= 1104 1771
imp 25174 89
all 25175
imp 25176 89
imp 25090 9895
imp 25177 25178
spec 9908 5530 9909
spec 25179 1 25180
= 5530 5530
spec 25171 5 3715
refl 5530
law 25184
mp 25182 25183 25185
intro 25186
mp 25173 25181 25187
mp 25077 25188 3715
mp 9245 25169 25189
imp 16967 266
imp 969 25191
all 25192
all 25193
imp 25194 89
imp 18421 25195
imp 25196 89
imp 25197 89
all 25198
imp 25199 89
imp 25200 89
all 25201
imp 25202 89
= 633 24506
imp 25204 89
all 25205
imp 25206 89
* 1 24506
+ 25208 127
= 5 25209
imp 25210 89
all 25211
imp 25212 89
imp 25213 89
imp 25207 25214
imp 25215 89
= 127 16611
imp 25217 89
all 25218
imp 25219 89
imp 25220 89
imp 16609 25221
imp 25222 89
= 112 16611
imp 25224 89
all 25225
imp 25226 89
imp 25227 89
imp 16609 25228
imp 25229 89
imp 25223 25230
imp 1372 25231
all 25232
all 25233
imp 25234 89
imp 25216 25235
imp 25236 89
imp 25237 89
all 25238
imp 14168 487
imp 315 25240
all 25241
imp 6777 568
imp 315 25243
all 25244
s 14189
= 169 25246
imp 25247 89
all 25248
imp 25249 89
* 1 25246
+ 25251 17
= 5 25252
imp 25253 89
all 25254
imp 25255 89
imp 25256 89
imp 25250 25257
imp 25258 89
= 435 592
imp 25260 89
all 25261
imp 25262 89
imp 25263 89
imp 589 25264
imp 25265 89
imp 25266 606
imp 969 25267
all 25268
all 25269
imp 25270 89
imp 25259 25271
imp 25272 89
imp 25273 89
all 25274
imp 25275 89
imp 350 25276
imp 25245 25277
imp 564 25278
imp 350 439
imp 315 25280
all 25281
= 5 12008
imp 25283 89
all 25284
imp 25285 89
imp 25286 89
imp 12007 25287
imp 25288 89
= 583 763
imp 25290 89
all 25291
imp 25292 89
imp 25293 89
imp 760 25294
imp 25295 89
= 112 763
imp 25297 89
all 25298
imp 25299 89
imp 25300 89
imp 760 25301
imp 25302 89
imp 25296 25303
imp 582 25304
all 25305
all 25306
imp 25307 89
imp 25289 25308
imp 25309 89
imp 25310 89
all 25311
imp 25312 89
imp 434 25313
imp 25282 25314
imp 430 25315
all 25316
spec 622 1 3715
spec 621 5 25318
spec 25317 112 25319
spec 25279 17 25320
mp 311 25321 3715
mp 25242 25322 3715
= 25086 17
imp 25324 89
all 25325
imp 25326 89
= 113 1771
imp 25328 89
all 25329
imp 25330 89
= 128 13911
imp 25332 89
all 25333
imp 25334 89
+ 13911 1
= 25336 5
imp 25337 89
all 25338
imp 25339 89
imp 25340 706
imp 25335 25341
spec 9248 7776 9249
spec 25342 5 25343
+ 17 435
= 25345 7776
spec 25329 435 3715
spec 4607 435 4608
mp 25346 25347 25348
intro 25349
mp 25331 25344 25350
mp 25327 25351 3715
mp 117 25323 25352
imp 16990 266
imp 934 25354
all 25355
all 25356
imp 25357 89
imp 4654 25358
imp 25359 89
imp 25360 89
all 25361
imp 25362 89
imp 25363 89
all 25364
imp 25365 89
spec 25364 1 3715
imp 803 25230
imp 1372 25368
all 25369
all 25370
imp 25371 89
imp 25216 25372
imp 25373 89
spec 25198 17 3715
mp 25216 3715 3715
= 435 16899
imp 25377 89
all 25378
imp 25379 89
imp 25380 89
imp 16897 25381
imp 25382 89
= 127 16899
imp 25384 89
all 25385
imp 25386 89
imp 25387 89
imp 16897 25388
imp 25389 89
imp 25383 25390
imp 9003 25391
= 435 763
imp 25393 89
all 25394
imp 25395 89
imp 25396 89
imp 760 25397
imp 25398 89
imp 25296 25399
imp 934 25400
all 25401
spec 25402 5 3715
spec 25392 1 25403
mp 1372 25404 3715
* 369 794
s 25406
= 7 25407
imp 25408 89
all 25409
imp 25410 89
* 1 25407
+ 25412 5
= 894 25413
imp 25414 89
all 25415
imp 25416 89
imp 25417 89
imp 25411 25418
imp 25419 89
imp 25420 25383
imp 9003 25421
imp 16990 25296
imp 934 25423
all 25424
spec 25425 5 3715
spec 25422 1 25426
mp 1372 25427 3715
mp 803 25428 3715
mp 25223 25405 25429
intro 25430
intro 25431
gen 25432
gen 25433
mp 25371 25376 25434
intro 25435
mp 25374 25375 25436
intro 25437
mp 25200 25367 25438
intro 25439
intro 25440
mp 25234 3715 3715
intro 25442
intro 25443
mp 25236 3715 25444
intro 25445
dne 25446
mp 25234 25441 25447
intro 25448
intro 25376
intro 25450
mp 25236 3715 25451
intro 25452
dne 25453
mp 25216 25449 25454
intro 25455
mp 25237 25456 3715
mp 25366 3715 25457
intro 25458
gen 25459
mp 25239 25353 25460
intro 25461
dne 25462
mp 25203 3715 25463
intro 25464
gen 25465
mp 25120 25190 25466
intro 25467
dne 25468
intro 25469
mp 25077 3715 3715
intro 25471
intro 25472
mp 25079 3715 25473
intro 25474
dne 25475
mp 25077 25470 25476
intro 25477
mp 25073 3715 3715
intro 25479
intro 25480
mp 25079 3715 25481
intro 25482
dne 25483
mp 25073 25478 25484
intro 25485
mp 25080 3715 3715
intro 25487
intro 25488
mp 25082 3715 25489
intro 25490
dne 25491
mp 25080 25486 25492
intro 25493
mp 315 3715 3715
intro 25495
intro 25496
mp 25082 3715 25497
intro 25498
dne 25499
mp 315 25494 25500
intro 25501
mp 25083 25502 3715
mp 25114 3715 25503
intro 25504
gen 25505
mp 25085 25101 25506
intro 25507
dne 25508
gen 25509
gen 25510
gen 25511
gen 25512
mp 787 25070 25513
intro 25514
= 169 127
imp 25516 89
all 25517
imp 25518 89
imp 770 25230
imp 25519 25520
all 25521
all 25522
imp 25523 89
all 25524
imp 25525 89
imp 350 25526
all 25527
spec 25527 5 3715
spec 92 5 3715
mp 19752 25529 25530
intro 25531
= 169 632
imp 25533 89
all 25534
imp 25535 89
imp 25536 25520
all 25537
all 25538
imp 25539 89
all 25540
imp 25541 89
imp 494 25542
imp 25527 25543
all 25544
imp 251 722
all 25546
all 25547
imp 25548 89
all 25549
imp 25550 89
imp 17596 25551
ind 25527
= 0 259
imp 25554 89
all 25555
imp 25556 89
imp 25557 89
imp 257 25558
imp 25559 89
imp 16618 25560
imp 251 25561
all 25562
all 25563
spec 25549 0 3715
mp 25564 25565 17614
intro 25566
intro 25567
mp 25552 25553 25568
mp 350 3715 3715
imp 803 606
imp 9072 25571
all 25572
all 25573
imp 25574 89
all 25575
imp 25576 89
imp 16906 89
all 25578
imp 770 89
all 25580
imp 25581 89
= 794 259
imp 25583 89
all 25584
imp 25585 89
imp 25586 89
imp 257 25587
imp 25588 89
imp 25589 89
all 25590
imp 25591 89
all 25592
spec 406 435 3715
spec 25593 127 25594
spec 25582 5 25595
imp 16967 25303
imp 848 25597
all 25598
all 25599
imp 25600 89
all 25601
imp 25602 89
* 632 435
s 25604
= 169 25605
imp 25606 89
all 25607
imp 25608 89
* 1 25605
+ 25610 17
= 5 25611
imp 25612 89
all 25613
imp 25614 89
imp 25615 89
imp 25609 25616
imp 25617 89
imp 25399 25303
imp 754 25619
all 25620
all 25621
imp 25622 89
imp 25618 25623
imp 25624 89
imp 25625 89
all 25626
= 302 435
imp 25628 89
all 25629
imp 25630 89
= 59 583
imp 25632 89
all 25633
imp 25634 89
imp 14168 25635
imp 315 25636
all 25637
* 634 583
s 25639
= 169 25640
imp 25641 89
all 25642
imp 25643 89
* 1 25640
+ 25645 17
= 5 25646
imp 25647 89
all 25648
imp 25649 89
imp 25650 89
imp 25644 25651
imp 25652 89
= 583 796
imp 25654 89
all 25655
imp 25656 89
imp 25657 89
imp 793 25658
imp 25659 89
= 112 796
imp 25661 89
all 25662
imp 25663 89
imp 25664 89
imp 793 25665
imp 25666 89
imp 25660 25667
imp 1372 25668
all 25669
all 25670
imp 25671 89
imp 25653 25672
imp 25673 89
imp 25674 89
all 25675
imp 25676 89
imp 14168 25677
imp 25638 25678
imp 25631 25679
= 302 583
imp 25681 89
all 25682
imp 25683 89
= 59 590
imp 25685 89
all 25686
imp 25687 89
imp 350 25688
imp 315 25689
all 25690
= 5 24905
imp 25692 89
all 25693
imp 25694 89
imp 25695 89
imp 24904 25696
imp 25697 89
= 590 16960
imp 25699 89
all 25700
imp 25701 89
imp 25702 89
imp 16958 25703
imp 25704 89
= 112 16960
imp 25706 89
all 25707
imp 25708 89
imp 25709 89
imp 16958 25710
imp 25711 89
imp 25705 25712
imp 582 25713
all 25714
all 25715
imp 25716 89
imp 25698 25717
imp 25718 89
imp 25719 89
all 25720
imp 25721 89
imp 6777 25722
imp 25691 25723
imp 25684 25724
all 25725
= 761 592
imp 25727 89
all 25728
imp 25729 89
imp 25730 89
imp 589 25731
imp 25732 89
imp 25733 606
imp 582 25734
all 25735
all 25736
imp 25737 89
imp 578 25738
imp 25739 89
imp 25740 89
all 25741
imp 25742 89
imp 350 25743
imp 571 25744
imp 564 25745
all 25746
all 25747
spec 622 5 3715
spec 25748 112 25749
spec 25726 17 25750
spec 25680 1 25751
mp 430 25752 3715
imp 10935 25635
imp 315 25754
spec 25755 1 3715
mp 315 25756 3715
imp 9245 108
imp 18367 25758
spec 125 1 3715
spec 124 112 25760
spec 25759 435 25761
mp 434 25762 3715
mp 7763 25763 3715
mp 6777 25757 25764
intro 25765
intro 25766
gen 25767
mp 442 25753 25768
= 9282 127
imp 25770 89
all 25771
imp 25772 89
imp 11878 108
imp 9856 25774
spec 124 583 25760
spec 25775 112 25776
* 632 590
s 25778
= 7 25779
imp 25780 89
all 25781
imp 25782 89
* 1 25779
+ 25784 5
= 761 25785
imp 25786 89
all 25787
imp 25788 89
imp 25789 89
imp 25783 25790
imp 25791 89
imp 25792 10968
imp 803 10986
all 25794
= 8 894
imp 25796 89
all 25797
imp 25798 89
imp 24893 25799
all 25800
all 25801
spec 627 583 3715
spec 25802 435 25803
spec 25795 17 25804
spec 25793 1 25805
mp 16906 25806 3715
mp 10935 25777 25807
mp 25773 25808 3715
mp 434 25769 25809
imp 16990 25667
imp 2781 25811
all 25812
all 25813
imp 25814 89
all 25815
imp 25816 89
spec 25815 1 3715
= 5 435
imp 25819 89
= 736 590
imp 25821 89
all 25822
imp 25823 89
= 583 25006
imp 25825 89
all 25826
imp 25827 89
imp 25828 89
imp 25005 25829
imp 25830 89
= 127 25006
imp 25832 89
all 25833
imp 25834 89
imp 25835 89
imp 25005 25836
imp 25837 89
imp 25831 25838
imp 25824 25839
= 435 16960
imp 25841 89
all 25842
imp 25843 89
imp 25844 89
imp 16958 25845
imp 25846 89
imp 25705 25847
imp 969 25848
all 25849
spec 25850 5 3715
spec 25840 1 25851
mp 754 25852 3715
* 369 894
s 25854
= 7 25855
imp 25856 89
all 25857
imp 25858 89
* 1 25855
+ 25860 5
= 1035 25861
imp 25862 89
all 25863
imp 25864 89
imp 25865 89
imp 25859 25866
imp 25867 89
imp 25868 25831
imp 25824 25869
imp 17014 25705
imp 969 25871
all 25872
spec 25873 5 3715
spec 25870 1 25874
mp 754 25875 3715
mp 16967 25876 3715
mp 25399 25853 25877
intro 25878
spec 17106 435 17107
spec 17113 435 17114
mp 848 25881 3715
mp 16281 25880 25882
mp 25820 25883 3715
mp 754 25879 25884
mp 25303 3715 25885
intro 25886
* 6 761
s 25888
= 169 25889
imp 25890 89
all 25891
imp 25892 89
* 1 25889
+ 25894 17
= 127 25895
imp 25896 89
all 25897
imp 25898 89
imp 25899 89
imp 25893 25900
imp 25901 89
subst 4514 5 435 3715 4516
* 844 794
s 25904
= 7 25905
imp 25906 89
all 25907
imp 25908 89
* 1 25905
+ 25910 5
= 894 25911
imp 25912 89
all 25913
imp 25914 89
imp 25915 89
imp 25909 25916
imp 25917 89
* 938 761
s 25919
= 7 25920
imp 25921 89
all 25922
imp 25923 89
* 1 25920
+ 25925 5
= 127 25926
imp 25927 89
all 25928
imp 25929 89
imp 25930 89
imp 25924 25931
imp 25932 89
= 633 25905
imp 25934 89
all 25935
imp 25936 89
+ 25910 127
= 894 25938
imp 25939 89
all 25940
imp 25941 89
imp 25942 89
imp 25937 25943
imp 25944 89
* 938 894
s 25946
= 902 25947
imp 25948 89
all 25949
imp 25950 89
* 1 25947
+ 25952 435
= 1035 25953
imp 25954 89
all 25955
imp 25956 89
imp 25957 89
imp 25951 25958
imp 25959 89
= 7 25947
imp 25961 89
all 25962
imp 25963 89
+ 25952 5
= 1035 25965
imp 25966 89
all 25967
imp 25968 89
imp 25969 89
imp 25964 25970
imp 25971 89
imp 25972 11085
imp 25960 25973
* 903 1035
s 25975
= 169 25976
imp 25977 89
all 25978
imp 25979 89
* 1 25976
+ 25981 17
= 1156 25982
imp 25983 89
all 25984
imp 25985 89
imp 25986 89
imp 25980 25987
imp 25988 89
= 7 25976
imp 25990 89
all 25991
imp 25992 89
+ 25981 5
= 1156 25994
imp 25995 89
all 25996
imp 25997 89
imp 25998 89
imp 25993 25999
imp 26000 89
imp 26001 104
imp 25989 26002
all 26003
* 369 1156
s 26005
= 169 26006
imp 26007 89
all 26008
imp 26009 89
* 1 26006
+ 26011 17
= 1119 26012
imp 26013 89
all 26014
imp 26015 89
imp 26016 89
imp 26010 26017
imp 26018 89
= 7 26006
imp 26020 89
all 26021
imp 26022 89
+ 26011 5
= 1119 26024
imp 26025 89
all 26026
imp 26027 89
imp 26028 89
imp 26023 26029
imp 26030 89
imp 26031 104
imp 26019 26032
all 26033
all 26034
= 1148 533
imp 26036 89
all 26037
imp 26038 89
imp 26039 89
imp 531 26040
imp 26041 89
= 1148 688
imp 26043 89
all 26044
imp 26045 89
imp 26046 89
imp 687 26047
imp 26048 89
imp 26049 104
imp 26042 26050
all 26051
all 26052
all 26053
spec 701 794 3715
spec 26054 761 26055
spec 26035 435 26056
spec 26004 112 26057
spec 25974 1 26058
mp 25945 26059 3715
mp 25918 26060 3715
subst 25933 112 1 26061 3715
intro 26062
* 6 894
s 26064
= 169 26065
imp 26066 89
all 26067
imp 26068 89
* 1 26065
+ 26070 17
= 1035 26071
imp 26072 89
all 26073
imp 26074 89
imp 26075 89
imp 26069 26076
imp 26077 89
subst 6778 435 5 25903 7669
subst 26078 5 435 26079 3715
mp 25918 26063 26080
subst 25902 435 5 25903 26081
mp 25303 3715 26082
intro 26083
mp 25820 25887 26084
intro 26085
dne 26086
intro 26087
intro 26088
gen 26089
gen 26090
mp 25600 25818 26091
intro 26092
intro 26093
mp 25622 3715 3715
intro 26095
intro 26096
mp 25624 3715 26097
intro 26098
dne 26099
mp 25622 26094 26100
intro 26101
mp 25618 3715 3715
intro 26103
intro 26104
mp 25624 3715 26105
intro 26106
dne 26107
mp 25618 26102 26108
intro 26109
mp 25625 26110 3715
mp 25817 3715 26111
intro 26112
gen 26113
mp 25627 25810 26114
intro 26115
dne 26116
mp 25603 3715 26117
intro 26118
gen 26119
mp 25579 25596 26120
intro 26121
dne 26122
mp 25577 3715 26123
intro 26124
gen 26125
mp 25525 25570 26126
intro 26127
dne 26128
intro 26129
= 25 168
imp 26131 89
all 26132
imp 26133 89
imp 186 108
imp 26134 26135
spec 124 193 25760
spec 26136 17 26137
spec 102 1 3715
mp 102 26138 26139
mp 494 26140 3715
mp 350 26130 26141
intro 26142
intro 26143
gen 26144
mp 25545 25569 26145
mp 25528 25532 26146
intro 26147
intro 26148
intro 26149
gen 26150
gen 26151
gen 26152
gen 26153
mp 735 25515 26154
intro 26155
+ 541 5
= 26157 435
imp 26158 89
all 26159
imp 26160 89
imp 26161 89
imp 687 26162
imp 26163 89
+ 541 17
= 26165 435
imp 26166 89
all 26167
imp 26168 89
imp 26169 89
imp 531 26170
imp 26171 89
= 736 25605
imp 26173 89
all 26174
imp 26175 89
* 25605 1
+ 26177 112
= 26178 583
imp 26179 89
all 26180
imp 26181 89
imp 26182 89
imp 26176 26183
imp 26184 89
= 7 25605
imp 26186 89
all 26187
imp 26188 89
+ 26177 5
= 26190 583
imp 26191 89
all 26192
imp 26193 89
imp 26194 89
imp 26189 26195
imp 26196 89
imp 26197 9710
imp 26185 26198
* 25640 1
+ 26200 17
= 26201 590
imp 26202 89
all 26203
imp 26204 89
imp 26205 89
imp 25644 26206
imp 26207 89
= 7 25640
imp 26209 89
all 26210
imp 26211 89
+ 26200 5
= 26213 590
imp 26214 89
all 26215
imp 26216 89
imp 26217 89
imp 26212 26218
imp 26219 89
imp 26220 104
imp 26208 26221
all 26222
= 658 761
imp 26224 89
all 26225
imp 26226 89
imp 26227 89
imp 657 26228
imp 26229 89
= 375 761
imp 26231 89
all 26232
imp 26233 89
imp 26234 89
imp 373 26235
imp 26236 89
imp 26237 104
imp 26230 26238
all 26239
all 26240
spec 677 127 3715
spec 26241 252 26242
spec 26223 5 26243
spec 26199 1 26244
+ 25610 5
= 583 26246
imp 26247 89
all 26248
imp 26249 89
imp 26250 89
imp 26189 26251
imp 26252 89
imp 26253 26197
* 585 1
+ 26255 5
= 26256 590
imp 26257 89
all 26258
imp 26259 89
imp 26260 89
imp 589 26261
imp 26262 89
imp 599 26263
all 26264
= 761 259
imp 26266 89
all 26267
imp 26268 89
imp 26269 89
imp 257 26270
imp 26271 89
= 389 761
imp 26273 89
all 26274
imp 26275 89
imp 26276 89
imp 257 26277
imp 26278 89
imp 26272 26279
all 26280
all 26281
spec 682 127 3715
spec 26282 112 26283
spec 26265 17 26284
spec 26254 5 26285
mp 540 26286 3715
mp 26172 26245 26287
spec 26254 1 26285
mp 695 26289 3715
mp 26164 26288 26290
intro 26291
intro 26292
gen 26293
gen 26294
gen 26295
gen 26296
gen 26297
mp 702 26156 26298
intro 26299
mp 257 3715 3715
intro 26301
intro 26302
mp 265 3715 26303
intro 26304
dne 26305
mp 257 3715 26306
mp 263 3715 3715
intro 26308
intro 26309
mp 265 3715 26310
intro 26311
dne 26312
spec 26167 1 3715
* 499 5
+ 26315 17
= 26316 1
subst 7678 127 259 3715 7680
= 26316 42
= 541 532
spec 66 253 3715
spec 26320 1 26321
refl 389
law 26323
subst 26319 388 258 26322 26324
subst 26317 259 127 26318 26325
mp 390 26314 26326
intro 26327
mp 26169 3715 26328
intro 26329
gen 26330
mp 262 26313 26331
intro 26332
dne 26333
mp 393 26307 26334
intro 26335
intro 26336
gen 26337
gen 26338
gen 26339
gen 26340
mp 683 26300 26341
intro 26342
imp 644 89
all 26344
+ 639 17
= 640 26346
= 6063 4606
imp 26348 20000
spec 23607 17 23608
spec 26349 639 26350
+ 11694 127
= 26352 1
+ 20467 112
+ 11694 112
= 26354 26355
imp 350 9710
imp 121 26357
spec 214 5 3715
spec 26358 1 26359
= 736 634
imp 26361 89
all 26362
imp 26363 89
+ 1376 112
= 26365 583
+ 20467 127
= 26367 583
imp 26368 204
imp 26366 26369
imp 18966 26370
+ 973 127
= 26372 590
+ 21356 435
= 26374 590
imp 26375 204
imp 26373 26376
imp 19064 26377
all 26378
= 2156 903
imp 26380 89
all 26381
imp 26382 89
+ 939 435
= 26384 761
+ 21205 17
= 26386 761
imp 26387 204
imp 26385 26388
imp 26383 26389
all 26390
all 26391
+ 904 112
= 26393 794
* 903 1
+ 26395 17
= 26396 794
imp 26397 204
imp 26394 26398
imp 7007 26399
all 26400
all 26401
all 26402
= 640 894
= 643 894
imp 26405 204
imp 26404 26406
imp 638 26407
all 26408
all 26409
all 26410
all 26411
spec 652 435 3715
spec 26412 127 26413
spec 26403 17 26414
spec 26392 112 26415
spec 26379 1 26416
spec 26371 5 26417
mp 26364 26418 3715
mp 644 26419 3715
mp 641 26420 3715
mp 108 26360 26421
= 26352 583
= 26354 583
imp 26424 350
imp 26423 26425
imp 8618 26426
+ 973 435
= 26428 590
+ 21356 127
= 26430 590
imp 26431 204
imp 26429 26432
imp 8676 26433
all 26434
+ 939 583
= 26436 761
imp 26437 26388
imp 19256 26438
all 26439
all 26440
spec 26403 112 26414
spec 26441 17 26442
spec 26435 5 26443
spec 26427 1 26444
mp 638 26445 3715
mp 641 26446 3715
mp 644 26447 3715
mp 204 26422 26448
subst 4514 5 1 26449 4516
subst 4294 1 5 26450 4314
refl 26346
law 26452
subst 26356 5 1 26451 26453
= 1 26365
refl 643
law 26456
subst 26455 643 435 3715 26457
subst 12318 643 26346 26454 26458
subst 26353 435 26346 26459 3715
mp 26347 26351 26460
mp 11597 3715 26461
intro 26462
gen 26463
mp 26345 3715 26464
intro 26465
dne 26466
mp 37 3715 26467
intro 26468
gen 26469
mp 661 3715 26470
intro 26471
dne 26472
intro 26473
mp 669 3715 3715
intro 26475
intro 26476
mp 671 3715 26477
intro 26478
dne 26479
mp 669 26474 26480
intro 26481
mp 373 3715 3715
intro 26483
intro 26484
mp 671 3715 26485
intro 26486
dne 26487
mp 373 26482 26488
intro 26489
mp 672 26490 3715
intro 26491
mp 662 3715 3715
intro 26493
intro 26494
mp 664 3715 26495
intro 26496
dne 26497
mp 662 26492 26498
intro 26499
mp 657 3715 3715
intro 26501
intro 26502
mp 664 3715 26503
intro 26504
dne 26505
mp 657 26500 26506
intro 26507
mp 665 26508 3715
intro 26509
intro 26510
gen 26511
gen 26512
gen 26513
gen 26514
mp 678 26343 26515
intro 26516
s 26352
+ 26518 1
= 26519 26352
imp 26520 89
all 26521
imp 26522 89
spec 181 640 3715
+ 26365 1
= 26525 26352
imp 26526 89
all 26527
imp 26528 89
= 26519 26365
imp 26530 89
all 26531
imp 26532 89
+ 12053 435
s 26534
+ 26535 1
+ 12319 127
= 26536 26537
imp 26538 89
all 26539
imp 26540 89
+ 26537 1
= 26542 5
imp 26543 89
all 26544
imp 26545 89
= 26536 5
imp 26547 89
all 26548
imp 26549 89
imp 26546 26550
imp 26541 26551
* 938 127
+ 26553 583
s 26554
+ 26555 1
= 26556 17
imp 26557 89
all 26558
imp 26559 89
= 26556 5
imp 26561 89
all 26562
imp 26563 89
imp 108 26564
imp 26560 26565
all 26566
s 640
spec 125 26568 3715
spec 26567 643 26569
spec 26552 640 26570
+ 11694 634
+ 26572 1
= 26573 26365
imp 26574 89
all 26575
imp 26576 89
= 26519 26572
imp 26578 89
all 26579
imp 26580 89
+ 12053 844
= 26536 26582
imp 26583 89
all 26584
imp 26585 89
+ 26582 1
= 26587 5
imp 26588 89
all 26589
imp 26590 89
imp 26591 26550
imp 26586 26592
+ 639 632
spec 26567 26594 26569
spec 26593 643 26595
+ 11694 632
+ 26597 1
= 26598 26572
imp 26599 89
all 26600
imp 26601 89
= 26519 26597
imp 26603 89
all 26604
imp 26605 89
+ 12053 634
= 26536 26607
imp 26608 89
all 26609
imp 26610 89
+ 26607 1
= 26612 5
imp 26613 89
all 26614
imp 26615 89
imp 26616 26550
imp 26611 26617
+ 639 369
spec 26567 26619 26569
spec 26618 26594 26620
= 26568 26619
= 26518 1
imp 26623 26550
spec 110 26568 3715
spec 26624 26619 26625
= 1 26597
addS 639 112
law 26628
refl 26619
law 26630
subst 26627 26619 26568 26629 26631
mp 26622 26626 26632
mp 26606 26621 26633
+ 11694 1
= 26635 11694
imp 26636 89
all 26637
imp 26638 89
+ 12053 1
= 26640 12053
imp 26641 89
all 26642
imp 26643 89
+ 12053 5
= 26612 26645
imp 26646 89
all 26647
imp 26648 89
imp 14163 26649
imp 26644 26650
+ 26553 1
= 26652 26553
imp 26653 89
all 26654
imp 26655 89
+ 26553 17
+ 26657 1
+ 26553 5
= 26658 26659
imp 26660 89
all 26661
imp 26662 89
imp 108 26663
imp 26656 26664
all 26665
+ 17280 1
= 26667 112
imp 26668 89
all 26669
imp 26670 89
+ 17280 17
+ 26672 1
= 26673 135
imp 26674 89
all 26675
imp 26676 89
imp 108 26677
imp 26671 26678
all 26679
all 26680
spec 144 639 3715
spec 26681 639 26682
spec 26666 369 26683
spec 26651 632 26684
spec 92 639 3715
mp 26639 26685 26686
mp 638 26687 3715
mp 26602 26634 26688
mp 26581 26596 26689
+ 1376 1
= 26691 26365
imp 26692 89
all 26693
imp 26694 89
= 26573 1376
imp 26696 89
all 26697
imp 26698 89
= 26587 12319
imp 26700 89
all 26701
imp 26702 89
+ 12319 1
= 26704 5
imp 26705 89
all 26706
imp 26707 89
imp 26708 26591
imp 26703 26709
+ 26553 938
+ 26711 1
= 26712 17
imp 26713 89
all 26714
imp 26715 89
= 26712 5
imp 26717 89
all 26718
imp 26719 89
imp 108 26720
imp 26716 26721
all 26722
spec 125 26594 3715
spec 26723 642 26724
spec 26710 643 26725
* 634 168
+ 26727 1
= 26728 1376
imp 26729 89
all 26730
imp 26731 89
= 26573 26727
imp 26733 89
all 26734
imp 26735 89
* 844 369
= 26587 26737
imp 26738 89
all 26739
imp 26740 89
+ 26737 1
= 26742 5
imp 26743 89
all 26744
imp 26745 89
imp 26746 26591
imp 26741 26747
* 632 6
spec 26723 26749 26724
spec 26748 642 26750
= 26594 26749
= 26572 1
imp 26753 26591
spec 110 26594 3715
spec 26754 26749 26755
= 1 26727
mulS 632 5
law 26758
refl 26749
law 26760
subst 26757 26749 26594 26759 26761
mp 26752 26756 26762
mp 26736 26751 26763
= 26742 973
imp 26765 89
all 26766
imp 26767 89
imp 11882 26768
imp 12052 26769
= 1097 938
imp 26771 89
all 26772
imp 26773 89
+ 14268 1
= 26775 939
imp 26776 89
all 26777
imp 26778 89
imp 108 26779
imp 26774 26780
all 26781
* 903 17
+ 26783 1
= 26784 148
imp 26785 89
all 26786
imp 26787 89
imp 108 26788
imp 8933 26789
all 26790
all 26791
spec 157 632 3715
spec 26792 632 26793
spec 26782 6 26794
spec 26770 1 26795
mp 12048 26796 12086
mp 186 26797 3715
mp 26732 26764 26798
mp 26699 26726 26799
= 643 643
spec 26693 17 3715
mp 26801 26802 26457
intro 26803
mp 26695 26800 26804
mp 26577 26690 26805
mp 26533 26571 26806
= 643 640
= 26365 1
imp 26809 26546
spec 110 643 3715
spec 26810 640 26811
= 1 26352
refl 640
law 26814
subst 26813 640 435 3715 26815
subst 26809 435 640 26816 3715
mp 26808 26812 26817
mp 26529 26807 26818
mp 26523 26524 26819
intro 26820
mp 186 26821 24138
intro 26822
dne 26823
intro 26824
intro 26825
intro 26826
gen 26827
gen 26828
gen 26829
gen 26830
gen 26831
gen 26832
mp 653 26517 26833
intro 26834
imp 4294 89
spec 210 1 3715
spec 209 5 26837
mp 204 26838 16429
subst 4294 1 5 3715 4314
mp 104 9713 26840
mp 108 3715 26841
intro 26842
mp 26836 26839 26843
intro 26844
gen 26845
gen 26846
mp 631 26835 26847
intro 26848
+ 5 258
= 26850 127
spec 18365 258 3715
* 5 499
+ 17 26853
= 26854 1
= 25 42
spec 15 5 3715
spec 26856 258 26857
subst 26855 259 127 26318 26858
mp 26851 26852 26859
intro 26860
mp 18367 3715 26861
intro 26862
gen 26863
mp 262 26313 26864
intro 26865
dne 26866
intro 26867
gen 26868
gen 26869
gen 26870
gen 26871
mp 628 26849 26872
intro 26873
* 6 435
s 26875
* 26876 1
* 25605 17
s 26878
= 26877 26879
imp 26880 89
all 26881
imp 26882 89
imp 6036 26883
all 26884
imp 26885 89
all 26886
imp 204 439
imp 315 26888
all 26889
* 6 583
s 26891
* 26892 1
* 16893 17
s 26894
= 26893 26895
imp 26896 89
all 26897
imp 26898 89
imp 494 26899
all 26900
imp 26901 89
all 26902
imp 26903 89
imp 26890 26904
imp 430 26905
spec 513 17 3715
spec 26906 5 26907
mp 564 26908 3715
mp 571 26909 3715
+ 25610 112
= 5 26911
imp 26912 89
all 26913
imp 26914 89
imp 26915 89
imp 26176 26916
imp 26917 89
imp 770 25303
imp 754 26919
all 26920
all 26921
imp 26922 89
imp 26918 26923
imp 26924 89
imp 26925 89
all 26926
imp 26927 89
s 26315
* 498 435
+ 26930 17
* 26929 26931
+ 435 26932
= 26933 533
imp 26934 89
all 26935
imp 26936 89
imp 26937 89
imp 531 26938
imp 26939 89
* 25640 112
s 26941
* 25639 590
+ 26943 127
* 26942 26944
+ 590 26945
= 26946 592
imp 26947 89
all 26948
imp 26949 89
imp 26950 89
imp 589 26951
imp 26952 89
imp 599 26953
imp 582 26954
all 26955
all 26956
imp 26957 89
imp 26940 26958
imp 26959 89
s 388
* 252 127
+ 26962 5
* 26961 26963
+ 127 26964
spec 26926 26965 3715
= 25 498
imp 26967 89
all 26968
imp 26969 89
imp 121 17112
spec 175 5 3715
spec 26971 252 26972
= 128 498
imp 26974 89
all 26975
imp 26976 89
imp 9245 121
imp 7753 26978
spec 6297 112 6298
spec 26979 252 26980
mp 7749 26981 3715
= 17963 498
imp 26983 89
all 26984
imp 26985 89
= 2162 18000
imp 26987 89
all 26988
imp 26989 89
imp 18009 9245
imp 26990 26991
= 1104 17
imp 26993 89
all 26994
imp 26995 89
imp 108 9895
imp 26996 26997
all 26998
spec 125 112 3715
spec 26999 13335 27000
spec 26992 252 27001
= 112 13335
imp 11085 9245
spec 110 112 3715
spec 27004 13335 27005
= 1 16780
spec 56 112 3715
refl 13335
law 27009
subst 27007 13335 112 27008 27010
mp 27003 27006 27011
mp 17962 27002 27012
= 18001 639
imp 27014 89
all 27015
imp 27016 89
imp 9245 27017
imp 20330 27018
= 302 634
imp 27020 89
all 27021
imp 27022 89
= 18026 1376
imp 27024 89
all 27025
imp 27026 89
imp 108 27027
imp 27023 27028
all 27029
spec 18034 168 18035
spec 27030 112 27031
spec 27019 112 27032
mp 20326 27033 20339
spec 92 112 3715
mp 19447 27034 27035
mp 26986 27013 27036
mp 26977 26982 27037
mp 26970 26973 27038
mp 531 3715 27039
* 1 26963
+ 27041 127
* 27042 253
+ 27043 5
= 26965 27044
spec 26935 27042 3715
s 541
* 27047 26931
+ 435 27048
* 1 26931
+ 27050 435
* 27051 499
+ 27052 17
= 27049 27053
s 26177
* 25604 583
+ 27056 5
* 27055 27057
+ 583 27058
* 1 27057
+ 27060 583
* 27061 25605
+ 27062 5
= 27059 27063
all 27064
s 26200
* 25639 17
+ 27067 5
* 27066 27068
+ 17 27069
* 1 27068
+ 27071 17
* 27072 25640
+ 27073 5
= 27070 27074
all 27075
all 27076
spec 526 252 3715
spec 27077 127 27078
spec 27065 5 27079
spec 27054 1 27080
mp 27045 27046 27081
intro 27082
mp 26937 27040 27083
intro 27084
mp 26940 3715 27085
= 26255 26945
imp 27087 89
all 27088
imp 27089 89
* 24868 1
= 27091 5
imp 27092 89
all 27093
imp 27094 89
= 10593 24905
imp 27096 89
all 27097
imp 27098 89
imp 27099 89
imp 24904 27100
imp 27101 89
imp 27095 27102
imp 24912 27103
+ 27056 112
* 26879 27105
= 169 24914
imp 27107 89
all 27108
imp 27109 89
+ 24919 17
= 794 27111
imp 27112 89
all 27113
imp 27114 89
imp 27115 89
imp 27110 27116
imp 27117 89
* 24914 1
= 27119 5
imp 27120 89
all 27121
imp 27122 89
+ 794 5
= 27124 27111
imp 27125 89
all 27126
imp 27127 89
imp 27128 89
imp 27110 27129
imp 27130 89
imp 27123 27131
imp 27118 27132
all 27133
= 169 25407
imp 27135 89
all 27136
imp 27137 89
+ 25412 17
= 894 27139
imp 27140 89
all 27141
imp 27142 89
imp 27143 89
imp 27138 27144
imp 27145 89
* 25407 1
= 27147 5
imp 27148 89
all 27149
imp 27150 89
+ 894 5
= 27152 27139
imp 27153 89
all 27154
imp 27155 89
imp 27156 89
imp 27138 27157
imp 27158 89
imp 27151 27159
imp 27146 27160
all 27161
all 27162
= 1035 533
imp 27164 89
all 27165
imp 27166 89
imp 27167 89
imp 531 27168
imp 27169 89
+ 1035 5
= 27171 533
imp 27172 89
all 27173
imp 27174 89
imp 27175 89
imp 531 27176
imp 27177 89
imp 545 27178
imp 27170 27179
all 27180
all 27181
all 27182
spec 559 583 3715
spec 27183 435 27184
spec 27163 5 27185
spec 27134 1 27186
spec 27104 27106 27187
mp 599 27188 3715
= 26255 26942
imp 27190 89
all 27191
imp 27192 89
* 844 590
s 27194
* 27195 127
s 27196
= 27091 27197
imp 27198 89
all 27199
imp 27200 89
* 27197 5
= 27091 27202
imp 27203 89
all 27204
imp 27205 89
imp 27201 27206
= 27119 17
imp 27208 89
all 27209
imp 27210 89
= 27119 69
imp 27212 89
all 27213
imp 27214 89
imp 27211 27215
all 27216
spec 335 26876 3715
spec 27217 26879 27218
spec 27207 27105 27219
= 7 583
imp 27221 89
all 27222
imp 27223 89
* 6 590
s 27225
* 27226 1
= 27227 27197
imp 27228 89
all 27229
imp 27230 89
imp 27224 27231
spec 27232 5 3715
mp 582 27233 3715
mp 27193 27220 27234
mp 27090 27189 27235
intro 27236
intro 27237
gen 27238
gen 27239
mp 26957 27086 27240
intro 27241
mp 26960 26966 27242
intro 27243
mp 26928 3715 27244
intro 27245
gen 27246
mp 26887 26910 27247
intro 27248
dne 27249
intro 27250
intro 27251
intro 27252
gen 27253
gen 27254
gen 27255
gen 27256
mp 623 26874 27257
intro 27258
mp 531 3715 3715
intro 27260
intro 27261
mp 539 3715 27262
intro 27263
dne 27264
mp 531 3715 27265
mp 537 3715 3715
intro 27267
intro 27268
mp 539 3715 27269
intro 27270
dne 27271
+ 583 17
= 27273 26911
imp 27274 89
all 27275
imp 27276 89
= 26177 17
imp 27278 89
all 27279
+ 25645 127
= 1467 27281
imp 27282 89
all 27283
imp 27284 89
* 8 25605
+ 27286 112
= 27273 27287
spec 27283 8 3715
* 18 25640
+ 27290 127
= 4606 27291
* 5 25605
+ 27293 112
subst 23359 583 27294 3715 23467
* 17 25640
+ 27296 127
+ 27297 1
= 27298 27291
* 25640 5
= 1 27300
refl 26177
law 27302
subst 27301 26177 17 3715 27303
subst 8071 17 26177 27304 8461
+ 27297 27300
= 27306 1
* 1 21595
+ 2339 112
+ 21596 27309
+ 5 27310
+ 4411 27311
+ 27308 27312
+ 1 27313
= 1 27291
= 27291 1
+ 21596 2339
+ 5 27317
+ 4411 27318
+ 27308 27319
+ 1 27320
+ 27321 112
+ 21615 11086
+ 17 27323
+ 2306 27324
+ 22761 27325
+ 5 27326
+ 27327 127
= 27328 1
+ 27320 112
+ 1 27330
+ 27326 127
+ 5 27332
= 27333 8
= 27332 1
+ 27319 112
+ 27308 27336
+ 27325 127
+ 22761 27338
+ 22761 1
= 27339 27340
= 27338 1
+ 27318 112
+ 4411 27343
+ 27324 127
+ 2306 27345
+ 2306 1
= 27346 27347
= 27345 1
+ 27317 112
+ 5 27350
+ 27323 127
+ 17 27352
= 27353 25
+ 27323 1
+ 11086 1
+ 21615 27356
= 27355 27357
+ 21744 5
+ 27359 1
+ 21744 8
= 27360 27361
all 27362
spec 23 21596 3715
spec 27363 2339 27364
spec 27358 112 27365
refl 27351
law 27367
subst 27354 27350 27310 27366 27368
+ 27324 1
+ 17 27355
= 27370 27371
spec 13969 27317 13970
spec 27372 112 27373
subst 27349 27351 27311 27369 27374
refl 27344
law 27376
subst 27348 27343 27311 27375 27377
+ 27325 1
+ 2306 27370
= 27379 27380
+ 14302 5
+ 27382 1
+ 14302 8
= 27383 27384
all 27385
spec 23 4411 3715
spec 27386 27318 27387
spec 27381 112 27388
subst 27342 27344 27312 27378 27389
refl 27337
law 27391
subst 27341 27336 27312 27390 27392
+ 27326 1
+ 22761 27379
= 27394 27395
+ 22768 5
+ 27397 1
+ 22768 8
= 27398 27399
all 27400
spec 23 27308 3715
spec 27401 27319 27402
spec 27396 112 27403
subst 27335 27337 27313 27393 27404
refl 27331
law 27406
subst 27334 27330 27313 27405 27407
+ 27327 1
+ 5 27394
= 27409 27410
spec 22 27320 13818
spec 27411 112 27412
subst 27329 27331 27314 27408 27413
= 27291 6063
= 27290 1
+ 21595 435
+ 51 27417
* 13 27418
+ 21588 583
+ 51 27420
* 12155 27421
= 27422 1
+ 27308 4411
+ 1 27424
+ 27425 27318
+ 22761 2306
+ 5 27427
+ 27428 27324
= 27429 1
+ 27424 27318
+ 1 27431
+ 27427 27324
+ 5 27433
= 27434 8
+ 27427 1
+ 22761 27347
= 27436 27437
spec 27401 4411 27402
spec 27438 27318 27439
refl 27432
law 27441
subst 27435 27431 27320 27440 27442
+ 27428 1
+ 5 27436
= 27444 27445
spec 22 27424 13818
spec 27446 27318 27447
subst 27430 27432 27321 27443 27448
* 1 27418
* 5 27418
+ 27450 27451
* 5 27421
* 17 27421
+ 27453 27454
= 27455 1
+ 27425 27451
+ 27428 27454
= 27458 27444
= 27454 1
* 5 27417
+ 2844 27461
* 17 27420
+ 13716 27463
= 27464 1
+ 5 27461
+ 17 27463
= 27467 25
+ 21588 1
* 17 27469
+ 21615 70
= 27470 27471
spec 13997 21595 13998
spec 27472 435 27473
refl 27466
law 27475
subst 27468 27461 27317 27474 27476
+ 1 27463
= 27464 27478
refl 27462
law 27480
subst 27479 2844 5 5199 27481
subst 27465 27466 27318 27477 27482
spec 13996 27417 13999
subst 27460 27462 27318 27483 27484
refl 27457
law 27486
subst 27459 27451 27318 27485 27487
+ 1 27454
= 27455 27489
= 27453 1
* 1 27417
+ 52 27492
* 5 27420
+ 2844 27494
= 27495 1
+ 1 27492
+ 5 27494
= 27498 8
* 5 27469
+ 22761 59
= 27500 27501
spec 73 21595 13268
spec 27502 435 27503
refl 27497
law 27505
subst 27499 27492 27424 27504 27506
+ 1 27494
= 27495 27508
refl 27493
law 27510
subst 27509 52 1 13261 27511
subst 27496 27497 27425 27507 27512
spec 13267 27417 13269
subst 27491 27493 27425 27513 27514
refl 27452
law 27516
subst 27490 27450 27425 27515 27517
subst 27456 27457 27426 27488 27518
* 12155 1
+ 59 70
= 27520 27521
spec 79 5 13778
spec 27522 27418 27523
subst 27423 27452 27426 27519 27524
subst 27423 27426 27321 27449 27525
* 13 25605
* 12155 25640
= 27528 27520
= 25640 1
+ 27417 51
+ 27420 51
= 27532 1
+ 21595 10868
+ 21588 302
+ 51 27469
= 27535 27536
+ 21617 8
+ 21617 1
+ 5 27539
= 27538 27540
all 27541
spec 34 21595 3715
spec 27542 51 27543
spec 27537 435 27544
+ 21595 5520
+ 21588 2593
= 27547 27469
refl 27546
law 27549
subst 27548 5520 10868 10873 27550
+ 27420 1
+ 21588 1104
= 27552 27553
+ 21617 5
+ 27555 1
= 27556 27538
all 27557
spec 23 21595 3715
spec 27558 435 27559
spec 27554 51 27560
subst 27533 27546 27534 27551 27561
subst 27533 27534 27418 27545 27562
s 27417
= 1 27532
+ 27417 0
s 27566
+ 27420 0
s 27568
= 27569 193
add0 27417
law 27571
refl 27567
law 27573
subst 27570 27566 27417 27572 27574
addS 27417 0
law 27576
subst 27533 27567 27564 27575 27577
refl 27531
law 27579
subst 27565 27531 27564 27578 27580
= 25640 193
= 25639 1
* 5507 435
* 10868 583
= 27585 1
+ 435 21595
spec 10871 21595 10872
+ 18000 21595
+ 16203 21588
+ 1 21588
= 27590 27591
spec 56 435 3715
refl 27589
law 27594
subst 27592 18000 435 27593 27595
= 22717 22719
spec 4057 127 4058
spec 27597 435 27598
subst 27586 27589 27587 27596 27599
subst 27586 27587 27417 27588 27600
= 25639 5265
= 634 1
= 1 5520
= 5520 1
= 5110 193
add0 127
law 27607
refl 6069
law 27609
subst 27606 6068 127 27608 27610
addS 127 0
law 27612
subst 27605 6069 632 27611 27613
refl 2996
law 27615
subst 27604 2996 632 27614 27616
subst 27603 2996 5507 5523 27617
refl 25604
law 27619
subst 27602 632 5507 27618 27620
subst 27583 27584 27417 27601 27621
refl 25605
law 27623
subst 27582 25604 27417 27622 27624
subst 27530 27564 27531 27581 27625
subst 27530 27531 27418 27563 27626
refl 27527
law 27628
subst 27529 25605 27418 27627 27629
= 27290 25645
spec 26856 1 26857
refl 27286
law 27633
subst 27631 8 13 27632 27634
subst 27416 27527 27419 27630 27635
subst 27416 27419 27321 27526 27636
refl 27287
law 27638
subst 27415 27286 27321 27637 27639
subst 27316 27322 27314 27414 27640
subst 27315 27287 27314 27641 27639
+ 27311 27425
+ 11086 127
+ 21615 27644
+ 17 27645
+ 27646 27428
= 27647 1
+ 4411 27310
+ 27308 27649
+ 1 27650
+ 5 27651
+ 2306 27645
+ 22761 27653
+ 5 27654
+ 17 27655
= 27656 1
+ 5 27650
+ 1 27658
+ 17 27654
+ 5 27660
= 27661 8
= 27660 1
+ 5 27649
+ 27308 27664
+ 17 27653
+ 22761 27666
= 27667 27340
+ 17 27347
+ 2306 25
= 27669 27670
+ 5 113
= 13967 27672
all 27673
spec 34 5 3715
spec 27674 4411 27675
spec 27671 27310 27676
refl 27665
law 27678
subst 27668 27664 27312 27677 27679
+ 17 27340
+ 22761 25
= 27681 27682
spec 27674 27308 27675
spec 27683 27649 27684
subst 27663 27665 27313 27680 27685
refl 27659
law 27687
subst 27662 27658 27313 27686 27688
spec 27674 1 27675
spec 32 27650 27690
subst 27657 27659 27314 27689 27691
+ 27310 27425
+ 5 27693
+ 27645 27428
+ 17 27695
= 27696 25
= 27695 1
+ 4411 27309
+ 27308 27699
+ 1 27700
+ 21596 27701
+ 2306 27644
+ 22761 27703
+ 5 27704
+ 21615 27705
= 27706 1
+ 21596 27700
+ 1 27708
+ 21615 27704
+ 5 27710
= 27711 8
= 27710 1
+ 21596 27699
+ 27308 27714
+ 21615 27703
+ 22761 27716
= 27717 27340
+ 21615 27347
+ 21615 1
+ 2306 27720
= 27719 27721
+ 21744 1
+ 5 27723
= 27361 27724
all 27725
spec 34 21596 3715
spec 27726 4411 27727
spec 27722 27309 27728
refl 27715
law 27730
subst 27718 27714 27649 27729 27731
+ 21615 27340
+ 22761 27720
= 27733 27734
spec 27726 27308 27727
spec 27735 27699 27736
subst 27713 27715 27650 27732 27737
refl 27709
law 27739
subst 27712 27708 27650 27738 27740
+ 21615 8
+ 5 27720
= 27742 27743
spec 27726 1 27727
spec 27744 27700 27745
subst 27707 27709 27651 27741 27746
+ 27309 27425
+ 21596 27748
+ 27644 27428
+ 21615 27750
= 27751 27720
= 27750 1
+ 4411 112
+ 27308 27754
+ 1 27755
+ 2339 27756
+ 2306 127
+ 22761 27758
+ 5 27759
+ 11086 27760
= 27761 1
+ 2339 27755
+ 1 27763
+ 11086 27759
+ 5 27765
= 27766 8
= 27765 1
+ 2339 27754
+ 27308 27769
+ 11086 27758
+ 22761 27771
= 27772 27340
+ 11086 27347
+ 2306 27356
= 27774 27775
+ 11173 8
+ 5 21131
= 27777 27778
all 27779
spec 34 2339 3715
spec 27780 4411 27781
spec 27776 112 27782
refl 27770
law 27784
subst 27773 27769 27699 27783 27785
+ 11086 27340
+ 22761 27356
= 27787 27788
spec 27780 27308 27781
spec 27789 27754 27790
subst 27768 27770 27700 27786 27791
refl 27764
law 27793
subst 27767 27763 27700 27792 27794
+ 11086 8
+ 5 27356
= 27796 27797
spec 27780 1 27781
spec 27798 27755 27799
subst 27762 27764 27701 27795 27800
+ 112 27425
+ 2339 27802
+ 127 27428
+ 11086 27804
= 27805 27356
= 27804 1
+ 112 27424
+ 1 27808
+ 127 27427
+ 5 27810
= 27811 8
= 27810 1
+ 112 4411
+ 27308 27814
+ 127 2306
+ 22761 27816
= 27817 27340
spec 6064 4411 6065
refl 27815
law 27820
subst 27818 27814 27754 27819 27821
+ 127 27340
+ 22761 128
= 27823 27824
+ 435 8
+ 5 2162
= 27826 27827
all 27828
spec 34 112 3715
spec 27829 27308 27830
spec 27825 4411 27831
subst 27813 27815 27755 27822 27832
refl 27809
law 27834
subst 27812 27808 27755 27833 27835
spec 27829 1 27830
spec 5514 27424 27837
subst 27807 27809 27756 27836 27838
refl 27803
law 27840
subst 27806 27802 27756 27839 27841
+ 27644 1
+ 11086 128
= 27843 27844
+ 11173 5
+ 27846 1
= 27847 27777
all 27848
spec 23 2339 3715
spec 27849 112 27850
spec 27845 27425 27851
subst 27753 27803 27757 27842 27852
subst 27753 27757 27701 27801 27853
refl 27749
law 27855
subst 27752 27748 27701 27854 27856
+ 27645 1
+ 21615 27843
= 27858 27859
spec 27363 27309 27364
spec 27860 27425 27861
subst 27698 27749 27702 27857 27862
subst 27698 27702 27651 27747 27863
refl 27694
law 27865
subst 27697 27693 27651 27864 27866
+ 27646 1
+ 17 27858
= 27868 27869
spec 13969 27310 13970
spec 27870 27425 27871
subst 27648 27694 27652 27867 27872
subst 27648 27652 27314 27692 27873
+ 27311 26177
+ 27646 27300
= 27876 27868
= 27300 1
* 27418 1
* 27421 5
= 27880 1
* 27417 1
+ 55 27882
* 27420 5
+ 233 27884
= 27885 1
+ 1 27882
+ 5 27884
= 27888 8
= 27884 1
* 21595 1
+ 27891 4575
* 21588 5
+ 27893 4593
= 27894 1
+ 27308 4575
+ 22761 4593
= 27897 27340
refl 27896
law 27899
subst 27898 4575 4411 22116 27900
= 27894 22726
= 27893 1
* 127 4411
* 435 2306
= 27905 1
* 4358 435
* 2339 1
* 5 4575
= 27908 27909
spec 85 127 5410
spec 27910 435 27911
* 5396 435
* 5424 583
= 27914 5265
spec 4576 1 4577
refl 27913
law 27917
subst 27915 5396 4358 27916 27918
= 1 27914
spec 12682 1 12683
spec 5427 435 27921
subst 27920 27913 27904 27922 27918
subst 27906 27913 27907 27919 27923
subst 27906 27907 27308 27912 27924
* 127 4575
* 435 4593
= 27927 4575
refl 27926
law 27929
subst 27928 4575 4411 22116 27930
spec 22929 1 22930
subst 27903 27926 27904 27931 27932
subst 27903 27904 27308 27925 27933
refl 27892
law 27935
subst 27902 27891 27308 27934 27936
subst 27895 27896 27424 27901 27937
* 27420 1
+ 22927 4594
= 27939 27940
* 27555 1
+ 22953 59
= 27942 27943
all 27944
spec 80 21595 3715
spec 27945 435 27946
spec 27941 1 27947
subst 27890 27892 27424 27938 27948
refl 27887
law 27950
subst 27889 27882 27424 27949 27951
+ 1 27884
= 27885 27953
refl 27883
law 27955
subst 27954 55 1 4142 27956
subst 27886 27887 27425 27952 27957
* 27421 1
+ 55 27939
= 27959 27960
spec 4057 27417 4058
spec 27961 1 27962
subst 27881 27883 27425 27958 27963
= 27300 64
subst 27965 25605 27418 27627 27303
subst 27878 27879 27425 27964 27966
refl 27875
law 27968
subst 27877 26177 27425 27967 27969
+ 1 27300
= 27306 27971
= 27297 1
= 27297 6063
= 27296 1
= 27296 70
refl 27293
law 27977
subst 27976 25605 27418 27627 27978
subst 27975 27451 27318 27485 27979
refl 27294
law 27981
subst 27974 27293 27318 27980 27982
subst 27973 27343 27311 27375 27983
+ 27294 26177
refl 27985
law 27986
subst 27972 27294 27311 27984 27987
subst 27307 27875 27643 27970 27988
subst 27307 27643 27314 27874 27989
subst 27307 27314 27287 27642 27990
subst 27299 26177 17 27305 27991
subst 27292 27294 583 27295 27992
mp 27288 27289 27993
intro 27994
mp 27285 3715 27995
intro 27996
gen 27997
mp 27280 3715 27998
intro 27999
dne 28000
mp 27277 3715 28001
intro 28002
gen 28003
mp 536 27272 28004
intro 28005
dne 28006
mp 550 27266 28007
intro 28008
intro 28009
intro 28010
gen 28011
gen 28012
gen 28013
gen 28014
gen 28015
mp 560 27259 28016
intro 28017
+ 4703 17
* 737 28019
+ 112 28020
= 28021 1
* 1 9882
* 17 3234
* 1 28024
+ 5 13705
+ 28025 28026
+ 28023 28027
+ 21585 28028
+ 64 28029
* 5 28019
+ 28031 112
* 28032 632
+ 28033 17
= 1 28034
= 28034 1
+ 28025 13705
+ 28023 28037
+ 21585 28038
+ 64 28039
+ 28040 5
* 5 4106
* 127 127
* 112 28043
* 5 28044
+ 112 4106
+ 28045 28046
+ 28042 28047
+ 12615 28048
+ 9872 28049
+ 28050 17
= 28051 1
+ 28039 5
+ 64 28053
+ 28049 17
+ 9872 28055
= 28056 9873
= 28055 1
+ 28038 5
+ 21585 28059
+ 28048 17
+ 12615 28061
= 28062 21651
= 28061 1
+ 28037 5
+ 28023 28065
+ 28047 17
+ 28042 28067
+ 28042 1
= 28068 28069
= 28067 1
+ 13705 5
+ 28025 28072
+ 28046 17
+ 28045 28074
+ 28045 1
= 28075 28076
= 28074 1
+ 5 9882
+ 17 28079
+ 112 25
+ 17 113
= 28081 28082
spec 5515 5 5516
spec 28083 9882 28084
+ 17 22287
+ 4106 17
+ 112 28087
= 28088 113
= 10917 13719
spec 15 9882 3715
spec 28090 5 28091
refl 28086
law 28093
subst 28089 22287 28079 28092 28094
+ 28046 1
+ 112 10917
= 28096 28097
spec 5533 9882 5534
spec 28098 5 28099
subst 28078 28086 28080 28095 28100
subst 28078 28080 28026 28085 28101
refl 28073
law 28103
subst 28077 28072 28026 28102 28104
+ 28047 1
+ 28045 28096
= 28106 28107
* 435 435
* 127 28109
* 17 28110
+ 28111 5
+ 28112 1
+ 28111 8
= 28113 28114
all 28115
spec 23 28025 3715
spec 28116 13705 28117
spec 28108 5 28118
subst 28071 28073 28027 28105 28119
refl 28066
law 28121
subst 28070 28065 28027 28120 28122
+ 28048 1
+ 28042 28106
= 28124 28125
* 17 21595
+ 28127 5
+ 28128 1
+ 28127 8
= 28129 28130
all 28131
spec 23 28023 3715
spec 28132 28037 28133
spec 28126 5 28134
subst 28064 28066 28028 28123 28135
refl 28060
law 28137
subst 28063 28059 28028 28136 28138
+ 28049 1
+ 12615 28124
= 28140 28141
spec 22024 28038 22025
spec 28142 5 28143
subst 28058 28060 28029 28139 28144
refl 28054
law 28146
subst 28057 28053 28029 28145 28147
+ 28050 1
+ 9872 28140
= 28149 28150
spec 23180 28039 23181
spec 28151 5 28152
subst 28052 28054 28030 28148 28153
= 28034 42
= 28033 1
+ 28023 17
+ 64 28157
* 28158 4559
+ 28042 112
+ 9872 28160
* 28161 5507
= 28162 1
+ 64 21585
+ 28164 28038
+ 9872 12615
+ 28166 1
+ 9872 21651
= 28167 28168
spec 23180 21585 23181
spec 28169 28038 28170
* 64 4559
* 28157 4559
+ 28172 28173
* 9872 5507
* 28160 5507
+ 28175 28176
= 28177 1
+ 28164 28173
+ 28166 28176
= 28180 28167
= 28176 1
+ 28023 28025
+ 28183 13705
+ 28042 28045
+ 28185 1
+ 28042 28076
= 28186 28187
spec 28132 28025 28133
spec 28188 13705 28189
* 28023 4559
+ 28191 13713
* 28042 5507
+ 28193 13714
= 28194 1
+ 28183 13713
+ 28185 13714
= 28197 28186
refl 28196
law 28199
subst 28198 13713 13705 13730 28200
= 28194 13984
= 28193 1
* 28023 51
* 28023 112
+ 28204 28205
* 28042 51
* 28042 127
+ 28207 28208
= 28209 1
+ 28023 28205
+ 28042 28208
= 28212 28069
= 28208 1
* 9882 112
* 1 28215
* 4106 127
* 5 28217
= 28218 59
* 112 5396
= 14592 28220
spec 12642 112 12643
spec 28221 112 28222
refl 28216
law 28224
subst 28219 28215 28024 28223 28225
* 28042 1
* 5 14592
= 28227 28228
spec 85 9882 5410
spec 28229 112 28230
subst 28214 28216 28025 28226 28231
refl 28211
law 28233
subst 28213 28205 28025 28232 28234
+ 1 28208
= 28209 28236
spec 53 28023 3715
refl 28206
law 28239
subst 28237 28204 28023 28238 28240
subst 28210 28211 28183 28235 28241
* 28042 302
+ 28207 28227
= 28243 28244
* 28127 8
* 28127 5
* 28127 1
+ 28247 28248
= 28246 28249
all 28250
spec 74 28023 3715
spec 28251 51 28252
spec 28245 112 28253
subst 28203 28206 28183 28242 28254
refl 28192
law 28256
subst 28202 28191 28183 28255 28257
subst 28195 28196 28184 28201 28258
* 28160 1
+ 28227 324
= 28260 28261
* 28128 1
+ 28248 59
= 28263 28264
all 28265
spec 80 28023 3715
spec 28266 17 28267
spec 28262 4559 28268
subst 28182 28192 28184 28259 28269
subst 28182 28184 28038 28190 28270
refl 28179
law 28272
subst 28181 28173 28038 28271 28273
+ 1 28176
= 28177 28275
= 28175 1
* 64 51
+ 28278 22236
* 9872 51
+ 28280 12618
= 28281 1
+ 64 22236
+ 9872 12618
= 28284 9873
refl 28283
law 28286
subst 28285 22236 21585 22279 28287
+ 1 12618
= 28281 28289
spec 53 64 3715
refl 28279
law 28292
subst 28290 28278 64 28291 28293
subst 28282 28283 28164 28288 28294
* 9872 302
+ 28280 22275
= 28296 28297
spec 23143 51 23144
spec 28298 112 28299
subst 28277 28279 28164 28295 28300
refl 28174
law 28302
subst 28276 28172 28164 28301 28303
subst 28178 28179 28165 28274 28304
* 28161 1
+ 22275 28260
= 28306 28307
spec 22291 28157 22292
spec 28308 4559 28309
subst 28163 28174 28165 28305 28310
subst 28163 28165 28040 28171 28311
* 28158 369
* 28161 632
= 28314 28306
refl 28313
law 28316
subst 28315 369 4559 6082 28317
= 28033 13890
= 28032 1
+ 64 28023
+ 28321 17
+ 9872 28042
+ 28323 1
+ 9872 28069
= 28324 28325
spec 23180 28023 23181
spec 28326 17 28327
= 28032 4606
= 28031 1
* 1 28079
* 5 25
+ 9872 59
= 28332 28333
spec 73 5 13268
spec 28334 9882 28335
= 28031 59
= 28019 1
= 28019 42
refl 516
law 28340
subst 28339 419 9882 13771 28341
subst 28338 22287 28079 28092 28342
refl 519
law 28344
subst 28337 516 28079 28343 28345
subst 28330 28331 28321 28336 28346
refl 520
law 28348
subst 28329 519 28321 28347 28349
subst 28320 28322 28158 28328 28350
refl 521
law 28352
subst 28319 520 28158 28351 28353
subst 28156 28313 28159 28318 28354
subst 28156 28159 28040 28312 28355
refl 522
law 28357
subst 28155 521 28040 28356 28358
subst 28036 28041 28030 28154 28359
subst 28035 522 28030 28360 28358
+ 28025 28079
+ 28023 28362
+ 21585 28363
+ 64 28364
+ 17 28365
+ 17 4106
+ 28045 28367
+ 28042 28368
+ 12615 28369
+ 9872 28370
+ 112 28371
= 28372 1
+ 17 28364
+ 64 28374
+ 112 28370
+ 9872 28376
= 28377 9873
= 28376 1
+ 17 28363
+ 21585 28380
+ 112 28369
+ 12615 28382
= 28383 21651
= 28382 1
+ 17 28362
+ 28023 28386
+ 112 28368
+ 28042 28388
= 28389 28069
= 28388 1
+ 28025 28080
+ 112 28367
+ 28045 28393
= 28394 28076
refl 28392
law 28396
subst 28395 28080 28026 28085 28397
+ 112 28076
+ 28045 113
= 28399 28400
spec 5515 28025 5516
spec 28401 28079 28402
subst 28391 28392 28027 28398 28403
refl 28387
law 28405
subst 28390 28386 28027 28404 28406
+ 112 28069
+ 28042 113
= 28408 28409
spec 5515 28023 5516
spec 28410 28362 28411
subst 28385 28387 28028 28407 28412
refl 28381
law 28414
subst 28384 28380 28028 28413 28415
+ 112 21651
+ 12615 113
= 28417 28418
spec 5515 21585 5516
spec 28419 28363 28420
subst 28379 28381 28029 28416 28421
refl 28375
law 28423
subst 28378 28374 28029 28422 28424
+ 112 9873
+ 9872 113
= 28426 28427
spec 5515 64 5516
spec 28428 28364 28429
subst 28373 28375 28030 28425 28430
= 28021 113
= 28020 1
+ 1 2749
+ 51 28434
* 28435 28079
+ 5 5406
+ 51 28437
* 28438 28367
= 28439 1
+ 21585 28183
+ 64 28441
+ 28079 28442
+ 12615 28185
+ 9872 28444
+ 28367 28445
= 28446 1
+ 28025 9882
+ 28023 28448
+ 21585 28449
+ 64 28450
+ 5 28451
+ 28045 4106
+ 28042 28453
+ 12615 28454
+ 9872 28455
+ 17 28456
= 28457 1
+ 5 28450
+ 64 28459
+ 17 28455
+ 9872 28461
= 28462 9873
= 28461 1
+ 5 28449
+ 21585 28465
+ 17 28454
+ 12615 28467
= 28468 21651
= 28467 1
+ 5 28448
+ 28023 28471
+ 17 28453
+ 28042 28473
= 28474 28069
+ 17 28076
+ 28045 25
= 28476 28477
spec 27674 28025 27675
spec 28478 9882 28479
refl 28472
law 28481
subst 28475 28471 28362 28480 28482
+ 17 28069
+ 28042 25
= 28484 28485
spec 27674 28023 27675
spec 28486 28448 28487
subst 28470 28472 28363 28483 28488
refl 28466
law 28490
subst 28469 28465 28363 28489 28491
+ 17 21651
+ 12615 25
= 28493 28494
spec 27674 21585 27675
spec 28495 28449 28496
subst 28464 28466 28364 28492 28497
refl 28460
law 28499
subst 28463 28459 28364 28498 28500
+ 17 9873
+ 9872 25
= 28502 28503
spec 27674 64 27675
spec 28504 28450 28505
subst 28458 28460 28365 28501 28506
+ 9882 28442
+ 5 28508
+ 4106 28445
+ 17 28510
= 28511 25
= 28510 1
+ 9882 28441
+ 64 28514
+ 4106 28444
+ 9872 28516
= 28517 9873
= 28516 1
+ 9882 28183
+ 21585 28520
+ 4106 28185
+ 12615 28522
= 28523 21651
= 28522 1
+ 9882 28025
+ 28023 28526
+ 4106 28045
+ 28042 28528
= 28529 28069
spec 28090 28025 28091
refl 28527
law 28532
subst 28530 28526 28448 28531 28533
+ 4106 28069
+ 28042 10917
= 28535 28536
+ 21595 8
+ 21595 1
+ 5 28539
= 28538 28540
all 28541
spec 34 9882 3715
spec 28542 28023 28543
spec 28537 28025 28544
subst 28525 28527 28449 28534 28545
refl 28521
law 28547
subst 28524 28520 28449 28546 28548
+ 4106 21651
+ 12615 10917
= 28550 28551
spec 28542 21585 28543
spec 28552 28183 28553
subst 28519 28521 28450 28549 28554
refl 28515
law 28556
subst 28518 28514 28450 28555 28557
+ 4106 9873
+ 9872 10917
= 28559 28560
spec 28542 64 28543
spec 28561 28441 28562
subst 28513 28515 28451 28558 28563
refl 28509
law 28565
subst 28512 28508 28451 28564 28566
+ 28367 1
+ 17 10917
= 28568 28569
spec 13969 9882 13970
spec 28570 28442 28571
subst 28447 28509 28452 28567 28572
subst 28447 28452 28365 28507 28573
* 51 28079
* 28434 28079
+ 28575 28576
* 51 28367
* 28437 28367
+ 28578 28579
= 28580 1
+ 28079 28576
+ 28367 28579
= 28583 28568
= 28579 1
+ 21585 28025
+ 28321 28586
+ 12615 28045
+ 28323 28588
= 28589 1
+ 28023 28586
+ 64 28591
+ 28042 28588
+ 9872 28593
= 28594 9873
+ 28042 21651
+ 12615 28069
= 28596 28597
+ 28127 1
+ 5 28599
= 28130 28600
all 28601
spec 34 28023 3715
spec 28602 21585 28603
spec 28598 28025 28604
refl 28592
law 28606
subst 28595 28591 28441 28605 28607
spec 28326 28586 28327
subst 28590 28592 28442 28608 28609
* 2749 28079
+ 28331 28611
* 5 28367
* 5406 28367
+ 28613 28614
= 28615 1
+ 28321 28611
+ 28323 28614
= 28618 28324
= 28614 1
* 2749 5
* 2749 9882
+ 28621 28622
* 5406 4106
+ 12661 28624
= 28625 1
+ 21585 28622
+ 12615 28624
= 28628 21651
= 28624 1
* 112 9882
* 1 28631
* 127 4106
* 5 28633
= 28634 59
= 28633 1
* 419 112
* 4703 127
= 28638 4358
refl 28637
law 28640
subst 28639 419 9882 13771 28641
= 1 28638
* 4703 1
* 127 324
= 28644 28645
spec 5428 17 5429
spec 28646 112 28647
subst 28643 28637 28631 28648 28641
subst 28636 28637 28215 28642 28649
subst 28636 28215 28024 28223 28650
refl 28632
law 28652
subst 28635 28631 28024 28651 28653
spec 5409 9882 5411
subst 28630 28632 28025 28654 28655
refl 28627
law 28657
subst 28629 28622 28025 28656 28658
+ 1 28624
= 28625 28660
= 12661 1
* 1 148
= 12655 59
spec 5414 5 5415
refl 28663
law 28666
subst 28664 148 2812 28665 28667
spec 5409 5 5411
subst 28662 28663 21585 28668 28669
refl 28623
law 28671
subst 28661 28621 21585 28670 28672
subst 28626 28627 28586 28659 28673
* 5406 25
+ 12661 5407
= 28675 28676
* 12332 8
* 12332 5
+ 28679 12662
= 28678 28680
all 28681
spec 74 2749 3715
spec 28682 5 28683
spec 28677 9882 28684
subst 28620 28623 28586 28674 28685
refl 28617
law 28687
subst 28619 28611 28586 28686 28688
+ 1 28614
= 28615 28690
refl 28612
law 28692
subst 28691 28331 28321 28336 28693
subst 28616 28617 28587 28689 28694
* 28437 1
+ 59 5407
= 28696 28697
spec 79 2749 13778
spec 28698 28079 28699
subst 28585 28612 28587 28695 28700
subst 28585 28587 28442 28610 28701
refl 28582
law 28703
subst 28584 28576 28442 28702 28704
+ 1 28579
= 28580 28706
= 28578 1
* 51 9882
+ 233 28709
* 51 4106
+ 11780 28711
= 28712 1
+ 5 28709
+ 17 28711
= 28715 25
spec 56 9882 3715
refl 28714
law 28718
subst 28716 28709 9882 28717 28719
+ 1 28711
= 28712 28721
refl 28710
law 28723
subst 28722 233 5 22358 28724
subst 28713 28714 28079 28720 28725
* 51 25
+ 11780 55
= 28727 28728
spec 4037 5 4038
spec 28729 9882 28730
subst 28708 28710 28079 28726 28731
refl 28577
law 28733
subst 28707 28575 28079 28732 28734
subst 28581 28582 28443 28705 28735
* 28438 1
+ 55 28696
= 28737 28738
spec 4057 28434 4058
spec 28739 28079 28740
subst 28440 28577 28443 28736 28741
subst 28440 28443 28365 28574 28742
* 28435 516
* 28438 28019
= 28745 28737
refl 28744
law 28747
subst 28746 516 28079 28343 28748
* 1 28019
= 28020 28750
= 737 1
+ 28434 51
+ 28437 51
= 28754 1
+ 51 2749
+ 1 28756
spec 13806 2749 13808
+ 2749 51
+ 1 28759
+ 5406 51
+ 5 28761
= 28762 8
+ 5406 1
+ 1 5406
= 28764 28765
spec 15 2749 3715
spec 28766 51 28767
refl 28760
law 28769
subst 28763 28759 28756 28768 28770
+ 28437 1
+ 5 28764
= 28772 28773
spec 22 2749 13818
spec 28774 51 28775
subst 28755 28760 28757 28771 28776
subst 28755 28757 28435 28758 28777
s 28434
= 1 28754
+ 28434 0
s 28781
+ 28437 0
s 28783
= 28784 193
add0 28434
law 28786
refl 28782
law 28788
subst 28785 28781 28434 28787 28789
addS 28434 0
law 28791
subst 28755 28782 28779 28790 28792
refl 28753
law 28794
subst 28780 28753 28779 28793 28795
= 737 193
= 639 1
* 4559 1
* 5507 5
= 28800 1
+ 55 324
+ 233 5391
= 28803 1
+ 1 324
+ 5 5391
= 28806 8
refl 28805
law 28808
subst 28807 324 2749 5416 28809
+ 1 5391
= 28803 28811
refl 28802
law 28813
subst 28812 55 1 4142 28814
subst 28804 28805 28434 28810 28815
* 5507 1
+ 55 5396
= 28817 28818
spec 4057 112 4058
spec 28819 1 28820
subst 28801 28802 28434 28816 28821
= 639 64
refl 374
law 28824
subst 28823 369 4559 6082 28825
subst 28798 28799 28434 28822 28826
refl 515
law 28828
subst 28797 374 28434 28827 28829
subst 28752 28779 28753 28796 28830
subst 28752 28753 28435 28778 28831
refl 517
law 28833
subst 28751 515 28435 28832 28834
subst 28433 28744 28436 28749 28835
subst 28433 28436 28365 28743 28836
refl 518
law 28838
subst 28432 517 28365 28837 28839
subst 28022 28366 28030 28431 28840
subst 28022 28030 522 28361 28841
gen 28842
gen 28843
gen 28844
gen 28845
mp 527 28018 28846
intro 28847
imp 494 26883
all 28849
imp 28850 89
all 28851
imp 28852 89
imp 204 28853
all 28854
spec 28854 1 3715
spec 92 1 3715
mp 92 28856 28857
intro 28858
imp 373 26883
all 28860
imp 28861 89
all 28862
imp 28863 89
imp 450 28864
imp 28854 28865
all 28866
imp 1230 505
all 28868
imp 28869 89
all 28870
imp 28871 89
imp 97 28872
ind 28854
* 6 112
s 28875
* 28876 1
* 253 0
s 28878
= 28877 28879
imp 28880 89
all 28881
imp 28882 89
imp 1230 28883
all 28884
spec 28870 0 3715
spec 181 1 3715
imp 97 186
imp 251 28888
all 24473
spec 125 193 3715
spec 28890 0 28891
spec 28889 1 28892
mp 1230 28893 3715
mp 97 28894 18631
mp 180 28887 28895
intro 28896
dne 28897
intro 28898
gen 28899
mp 28885 28886 28900
intro 28901
intro 28902
mp 28873 28874 28903
spec 26136 5 26137
mp 102 28905 26139
mp 450 28906 3715
mp 204 3715 28907
* 25640 17
s 28909
= 26893 28910
imp 28911 89
all 28912
imp 28913 89
imp 19624 28914
all 28915
imp 28916 89
all 28917
imp 28918 89
* 455 5
= 28920 27055
imp 28921 89
all 28922
imp 28923 89
imp 28924 89
all 28925
* 585 5
= 28927 27066
imp 28928 89
all 28929
imp 28930 89
imp 28931 89
all 28932
imp 28933 89
imp 6036 28934
imp 19447 28935
imp 25638 28936
imp 25631 28937
imp 6777 25688
imp 315 28939
all 28940
* 756 5
s 27091
= 28942 28943
imp 28944 89
all 28945
imp 28946 89
imp 28947 89
all 28948
imp 28949 89
imp 450 28950
imp 18367 28951
imp 28941 28952
imp 25684 28953
all 28954
= 302 590
imp 28956 89
all 28957
imp 28958 89
= 59 761
imp 28960 89
all 28961
imp 28962 89
imp 434 28963
imp 315 28964
all 28965
* 789 5
* 24988 1
s 28968
= 28967 28969
imp 28970 89
all 28971
imp 28972 89
imp 28973 89
all 28974
imp 28975 89
imp 450 28976
imp 446 28977
imp 28966 28978
imp 28959 28979
all 28980
all 28981
spec 471 112 3715
spec 28982 17 28983
spec 28955 17 28984
spec 28938 5 28985
mp 430 28986 3715
mp 442 28987 3715
mp 18019 28988 18040
mp 811 28989 3715
= 7 634
imp 28991 89
all 28992
imp 28993 89
* 27195 17
s 28995
= 27227 28996
imp 28997 89
all 28998
imp 28999 89
imp 28994 29000
all 29001
imp 29002 89
all 29003
imp 29004 89
= 7 844
imp 29006 89
all 29007
imp 29008 89
* 25889 1
* 25920 17
s 29011
= 29010 29012
imp 29013 89
all 29014
imp 29015 89
imp 29009 29016
all 29017
imp 29018 89
all 29019
imp 29020 89
* 127 28996
+ 29022 17
* 27195 29023
s 29024
= 27227 29025
imp 29026 89
all 29027
imp 29028 89
imp 28994 29029
all 29030
* 17 27055
+ 29032 1
spec 29019 29033 3715
* 789 1
= 29035 5
imp 29036 89
all 29037
imp 29038 89
s 27300
* 26942 29040
* 112 29040
+ 29042 5
* 25640 29043
s 29044
= 1 29025
* 27195 1
s 29047
* 127 29048
+ 29049 1
* 27195 29050
s 29051
* 27197 29048
= 29052 29053
* 25920 1
s 29055
* 5 29056
+ 29057 1
* 25920 29058
s 29059
* 25920 5
s 29061
* 29062 29056
= 29060 29063
all 29064
spec 482 25640 3715
spec 29065 112 29066
spec 29054 5 29067
refl 29045
law 29069
subst 29046 29045 29041 29068 29070
imp 11084 89
* 27197 28996
= 27227 29073
imp 29074 89
all 29075
imp 29076 89
* 25920 435
s 29078
= 29035 29079
imp 29080 89
all 29081
imp 29082 89
* 29079 5
= 29035 29084
imp 29085 89
all 29086
imp 29087 89
imp 29083 29088
= 27147 17
imp 29090 89
all 29091
imp 29092 89
= 27147 69
imp 29094 89
all 29095
imp 29096 89
imp 29093 29097
all 29098
* 193 583
s 29100
spec 335 29101 3715
spec 29099 26942 29102
spec 29089 29040 29103
= 7 435
imp 29105 89
all 29106
imp 29107 89
= 29010 29079
imp 29109 89
all 29110
imp 29111 89
imp 27224 29112
spec 29113 1 3715
spec 209 127 26837
spec 338 1 3715
spec 337 127 29116
mp 28994 29117 3715
mp 14168 29115 29118
mp 29072 29119 3715
mp 29108 29114 29120
mp 27231 29104 29121
mp 29077 3715 29122
intro 29123
* 25920 112
s 29125
* 29079 29126
= 29010 29127
imp 29128 89
all 29129
imp 29130 89
subst 4294 1 127 3715 4314
* 844 761
s 29133
* 29134 1
= 29135 5
imp 29136 89
all 29137
imp 29138 89
* 29040 26942
= 1 29073
* 27197 1
* 1 27197
= 29142 29143
spec 66 26942 3715
spec 29144 29040 29145
refl 29041
law 29147
subst 29141 29041 29140 29146 29148
* 24958 1
= 29150 28996
imp 29151 89
all 29152
imp 29153 89
= 29135 29126
imp 29155 89
all 29156
imp 29157 89
* 29126 5
= 29135 29159
imp 29160 89
all 29161
imp 29162 89
imp 29158 29163
* 938 794
s 29165
* 29166 1
= 29167 17
imp 29168 89
all 29169
imp 29170 89
= 29167 69
imp 29172 89
all 29173
imp 29174 89
imp 29171 29175
all 29176
spec 335 24929 3715
spec 29177 29040 29178
spec 29164 26942 29179
* 24929 17
= 29181 29040
spec 29152 17 3715
mp 29182 29183 3715
intro 29184
mp 29154 29180 29185
subst 29139 29140 29041 29149 29186
subst 29131 127 1 29132 29187
mp 29077 3715 29188
intro 29189
mp 29072 29124 29190
intro 29191
dne 29192
subst 29039 29041 29045 29071 29193
intro 29194
gen 29195
mp 29031 29034 29196
intro 29197
mp 29021 3715 29198
intro 29199
gen 29200
mp 28923 3715 29201
intro 29202
dne 29203
mp 29005 3715 29204
intro 29205
gen 29206
mp 28926 28990 29207
intro 29208
dne 29209
mp 28919 3715 29210
intro 29211
gen 29212
mp 28852 28908 29213
intro 29214
dne 29215
intro 29216
intro 29217
gen 29218
mp 28867 28904 29219
mp 28855 28859 29220
intro 29221
intro 29222
gen 29223
gen 29224
mp 514 28848 29225
intro 29226
s 148
* 17 29228
+ 29229 5
* 112 29230
s 29231
= 29232 1
* 17 17
* 5 29234
* 1 29235
+ 13194 9872
+ 29236 29237
+ 51 29238
s 419
* 29240 29228
= 1 29241
= 29241 1
+ 51 9872
+ 51 13194
* 29244 29245
+ 51 9882
+ 51 2812
* 29247 29248
= 29249 1
+ 29236 9872
+ 29245 29251
* 5 28024
+ 29253 9882
+ 29248 29254
= 29255 1
+ 13194 29251
+ 51 29257
+ 2812 29254
+ 51 29259
= 29260 302
+ 29253 1
+ 2812 29262
+ 29253 13210
= 29263 29264
+ 4552 8
+ 5 13964
= 29266 29267
all 29268
spec 34 13194 3715
spec 29269 29236 29270
spec 29265 9872 29271
refl 29258
law 29273
subst 29261 29257 29238 29272 29274
+ 29248 1
+ 51 13210
= 29276 29277
spec 3930 13194 3931
spec 29278 29251 29279
subst 29256 29258 29239 29275 29280
* 51 29245
* 9872 29245
+ 29282 29283
* 51 29248
* 9882 29248
+ 29285 29286
= 29287 1
+ 29245 29283
+ 29248 29286
= 29290 29276
= 29286 1
+ 9872 29236
+ 1 9882
= 9887 29294
spec 15 9872 3715
spec 29295 29236 29296
* 9872 13194
+ 28280 29298
* 9882 51
* 9882 2812
+ 29300 29301
= 29302 1
+ 9872 29298
+ 9882 29301
= 29305 9887
= 29301 1
* 1 29234
* 5 29308
* 5 3234
* 17 29310
= 29311 1
* 64 29234
spec 22277 29234 22278
* 59 29234
* 69 3234
* 1 3234
= 29316 29317
refl 29315
law 29319
subst 29318 59 64 22313 29320
= 1 29316
spec 84 29234 22318
subst 29322 29315 29309 29323 29320
subst 29312 29315 29313 29321 29324
subst 29312 29313 29236 29314 29325
* 17 13194
* 5 29327
* 112 2812
* 17 29329
= 29330 70
= 29329 1
* 13194 17
spec 13216 17 13217
* 70 17
* 148 112
= 29336 2749
refl 29335
law 29338
subst 29337 70 13194 13222 29339
= 1 29336
spec 12624 17 13227
subst 29341 29335 29327 29342 29339
subst 29332 29335 29333 29340 29343
subst 29332 29333 29308 29334 29344
refl 29328
law 29346
subst 29331 29327 29308 29345 29347
spec 12621 13194 12627
subst 29307 29328 29309 29348 29349
subst 29307 29309 29236 29326 29350
refl 29304
law 29352
subst 29306 29298 29236 29351 29353
+ 1 29301
= 29302 29355
spec 53 9872 3715
refl 29299
law 29358
subst 29356 28280 9872 29357 29359
subst 29303 29304 29293 29354 29360
* 9882 302
+ 29300 12619
= 29362 29363
* 4106 8
* 4106 5
+ 29366 14592
= 29365 29367
all 29368
spec 74 9872 3715
spec 29369 51 29370
spec 29364 13194 29371
subst 29292 29299 29293 29361 29372
subst 29292 29293 29251 29297 29373
refl 29289
law 29375
subst 29291 29283 29251 29374 29376
+ 1 29286
= 29287 29378
= 29285 1
* 51 13194
+ 4016 29381
* 51 2812
+ 4016 29383
= 29384 1
+ 51 29381
+ 51 29383
= 29387 302
spec 56 13194 3715
refl 29386
law 29390
subst 29388 29381 13194 29389 29391
+ 1 29383
= 29384 29393
refl 29382
law 29395
subst 29394 4016 51 4021 29396
subst 29385 29386 29245 29392 29397
spec 4033 13194 4039
subst 29380 29382 29245 29398 29399
refl 29284
law 29401
subst 29379 29282 29245 29400 29402
subst 29288 29289 29252 29377 29403
* 29247 1
+ 55 12619
= 29405 29406
spec 4057 9872 4058
spec 29407 29245 29408
subst 29250 29284 29252 29404 29409
subst 29250 29252 29239 29281 29410
* 29244 473
* 29247 29228
= 29413 29405
= 29228 1
+ 13194 51
+ 1 2812
= 13210 29417
spec 15 13194 3715
spec 29418 51 29419
s 13194
+ 2812 51
= 1 29422
= 29422 1
+ 13194 0
s 29425
+ 2812 0
s 29427
= 29428 193
add0 13194
law 29430
refl 29426
law 29432
subst 29429 29425 13194 29431 29433
addS 13194 0
law 29435
subst 29424 29426 29421 29434 29436
refl 29416
law 29438
subst 29423 29416 29421 29437 29439
= 29228 193
refl 473
law 29442
subst 29441 70 13194 13222 29443
subst 29415 29421 29416 29440 29444
subst 29415 29416 29245 29420 29445
refl 29412
law 29447
subst 29414 473 29245 29446 29448
* 1 29228
= 29241 29450
= 29240 1
+ 9872 51
spec 29295 51 29296
s 9872
+ 9882 51
= 1 29456
= 29456 1
+ 9872 0
s 29459
+ 9882 0
s 29461
= 29462 193
add0 9872
law 29464
refl 29460
law 29466
subst 29463 29459 9872 29465 29467
addS 9872 0
law 29469
subst 29458 29460 29455 29468 29470
refl 29453
law 29472
subst 29457 29453 29455 29471 29473
= 29240 193
refl 478
law 29476
subst 29475 69 9872 12634 29477
subst 29452 29455 29453 29474 29478
subst 29452 29453 29244 29454 29479
refl 479
law 29481
subst 29451 478 29244 29480 29482
subst 29243 29412 29246 29449 29483
subst 29243 29246 29239 29411 29484
subst 29242 479 29239 29485 29482
+ 29238 51
+ 2812 9882
+ 29253 29488
+ 29489 51
= 29490 1
+ 51 29237
+ 29236 29492
+ 29253 302
+ 51 29262
= 29494 29495
* 17 28044
+ 29497 8
+ 29497 1
+ 5 29499
= 29498 29500
all 29501
spec 34 29236 3715
spec 29502 51 29503
spec 29496 29237 29504
+ 29237 51
+ 29236 29506
+ 29488 51
+ 29253 29508
= 29509 29262
= 29508 1
+ 13194 29244
+ 2812 302
= 29513 29277
spec 29269 51 29270
spec 29514 9872 29515
+ 13194 29453
+ 2812 29456
= 29518 13210
refl 29517
law 29520
subst 29519 29453 29244 29454 29521
+ 29488 1
+ 2812 9887
= 29523 29524
+ 4552 5
+ 29526 1
= 29527 29266
all 29528
spec 23 13194 3715
spec 29529 9872 29530
spec 29525 51 29531
subst 29511 29517 29512 29522 29532
subst 29511 29512 29492 29516 29533
refl 29507
law 29535
subst 29510 29506 29492 29534 29536
+ 29489 1
+ 29253 29523
= 29538 29539
+ 29497 5
+ 29541 1
= 29542 29498
all 29543
spec 23 29236 3715
spec 29544 29237 29545
spec 29540 51 29546
subst 29491 29507 29493 29537 29547
subst 29491 29493 29239 29505 29548
s 29238
= 1 29490
+ 29238 0
s 29552
+ 29489 0
s 29554
= 29555 193
add0 29238
law 29557
refl 29553
law 29559
subst 29556 29552 29238 29558 29560
addS 29238 0
law 29562
subst 29491 29553 29550 29561 29563
refl 29487
law 29565
subst 29551 29487 29550 29564 29566
= 29232 193
= 29231 1
* 1 9872
+ 29570 5
+ 1 29571
* 17 29572
* 5 9882
+ 29574 17
+ 5 29575
* 112 29576
= 29577 1
* 17 29571
+ 70 29579
* 112 29575
+ 148 29581
= 29582 1
+ 13194 29579
+ 2812 29581
= 29585 13210
= 29581 1
* 17 29570
+ 29588 69
* 112 29574
+ 29590 419
= 29591 1
+ 29236 69
+ 29253 419
= 29594 29262
refl 29593
law 29596
subst 29595 69 9872 12634 29597
+ 1 419
= 29591 29599
= 29590 1
* 17 9872
* 1 29602
* 5 28631
= 29604 59
= 28631 1
* 9872 17
spec 12621 17 12627
* 69 17
= 28637 2749
refl 29609
law 29611
subst 29610 69 9872 12634 29612
= 1 28637
spec 12641 17 12644
subst 29614 29609 29602 29615 29612
subst 29606 29609 29607 29613 29616
subst 29606 29607 29235 29608 29617
refl 29603
law 29619
subst 29605 29602 29235 29618 29620
* 13194 9872
spec 13216 9872 13217
* 70 9872
* 148 9882
= 29625 28023
refl 29624
law 29627
subst 29626 70 13194 13222 29628
= 1 29625
spec 12624 9872 13227
subst 29630 29624 29588 29631 29628
subst 29601 29624 29622 29629 29632
subst 29601 29622 29603 29623 29633
subst 29601 29603 29236 29621 29634
refl 29589
law 29636
subst 29600 29588 29236 29635 29637
subst 29592 29593 29251 29598 29638
+ 29574 1
* 112 29640
+ 29590 324
= 29641 29642
spec 13247 29570 13248
spec 29643 5 29644
subst 29587 29589 29251 29639 29645
refl 29584
law 29647
subst 29586 29579 29251 29646 29648
+ 1 29581
= 29582 29650
refl 29580
law 29652
subst 29651 70 13194 13222 29653
subst 29583 29584 29257 29649 29654
spec 13243 29571 13249
subst 29578 29580 29257 29655 29656
subst 29578 29257 29238 29272 29657
= 29231 324
= 29230 1
+ 29571 1
+ 29575 5
= 29662 1
+ 29570 13
+ 29574 8
+ 5 29640
= 29665 29666
* 17 4106
+ 29668 8
+ 29668 1
+ 5 29670
= 29669 29671
all 29672
spec 34 29570 3715
spec 29673 1 29674
spec 29667 5 29675
+ 29570 8
+ 29574 18
= 29678 29640
refl 29677
law 29680
subst 29679 8 13 27632 29681
+ 29575 1
+ 29574 25
= 29683 29684
+ 29668 5
+ 29686 1
= 29687 29669
all 29688
spec 23 29570 3715
spec 29689 5 29690
spec 29685 1 29691
subst 29663 29677 29664 29682 29692
subst 29663 29664 29572 29676 29693
= 29230 13
= 29229 1
* 5 29245
* 17 29248
= 29698 1
+ 5 29570
spec 26856 29570 26857
* 5 13194
+ 2844 29702
* 17 2812
+ 13716 29704
= 29705 1
+ 5 29702
+ 17 29704
= 29708 25
= 29704 1
* 64 17
spec 22277 17 22278
* 59 17
* 69 112
= 29714 2749
refl 29713
law 29716
subst 29715 59 64 22313 29717
= 1 29714
spec 84 17 22318
subst 29719 29713 29702 29720 29717
subst 29710 29713 29711 29718 29721
subst 29710 29711 29570 29712 29722
refl 29707
law 29724
subst 29709 29702 29570 29723 29725
+ 1 29704
= 29705 29727
refl 29703
law 29729
subst 29728 2844 5 5199 29730
subst 29706 29707 29700 29726 29731
spec 13996 13194 13999
subst 29699 29703 29700 29732 29733
subst 29699 29700 29571 29701 29734
= 29229 70
refl 474
law 29737
subst 29736 473 29245 29446 29738
subst 29696 29697 29571 29735 29739
refl 475
law 29741
subst 29695 474 29571 29740 29742
subst 29660 29661 29572 29694 29743
refl 476
law 29745
subst 29659 475 29572 29744 29746
subst 29569 29573 29238 29658 29747
refl 477
law 29749
subst 29568 476 29238 29748 29750
subst 29233 29550 29487 29567 29751
subst 29233 29487 29239 29549 29752
subst 29233 29239 479 29486 29753
gen 29754
gen 29755
gen 29756
mp 483 29227 29757
intro 29758
* 16893 5
* 24929 1
s 29761
= 29760 29762
imp 29763 89
all 29764
imp 29765 89
imp 29766 89
all 29767
imp 29768 89
= 58 435
imp 29770 89
all 29771
spec 25637 193 3715
spec 306 1 3715
mp 306 29773 29774
imp 706 186
imp 25519 29776
spec 28890 17 28891
spec 29777 112 29778
+ 193 5
= 29780 17
spec 492 5 3715
+ 6 17
= 29783 1
+ 51 13
+ 168 5
= 1 29786
= 29786 1
+ 4557 5
= 29789 1
+ 51 18
= 29791 302
refl 3928
law 29793
subst 29792 8 13 27632 29794
+ 4557 1
+ 51 25
= 29796 29797
spec 3930 5 3931
spec 29798 1 29799
subst 29790 3928 29785 29795 29800
= 29786 13
= 168 1
+ 5 51
spec 26856 51 26857
= 1 4605
= 4605 1
s 16465
= 4614 193
refl 29808
law 29810
subst 29809 16465 5 19978 29811
addS 5 0
law 29813
subst 29807 29808 6 29812 29814
refl 29804
law 29816
subst 29806 29804 6 29815 29817
subst 29803 29804 3926 29805 29818
refl 7
law 29820
subst 29802 6 3926 29819 29821
subst 29788 3927 29785 29801 29822
subst 29787 7 29785 29823 29821
+ 302 5
spec 3930 1 3931
spec 3929 5 29826
= 29783 42
= 6 1
spec 14 51 12169
= 1 29804
= 29804 1
s 16457
= 29808 193
refl 29833
law 29835
subst 29834 16457 1 16472 29836
addS 1 0
law 29838
subst 29832 29833 193 29837 29839
refl 17568
law 29841
subst 29831 17568 193 29840 29842
subst 29829 17568 302 29830 29843
refl 29780
law 29845
subst 29828 193 302 29844 29846
subst 29784 29825 29785 29827 29847
subst 29784 29785 7 29824 29848
subst 29784 7 17 3715 29849
mp 29781 29782 29850
intro 29851
mp 494 29779 29852
mp 1770 29853 3715
mp 6036 29775 29854
* 25779 5
s 29150
= 29856 29857
imp 29858 89
all 29859
imp 29860 89
imp 29861 89
all 29862
imp 29863 89
* 16893 1
* 16892 16892
* 16892 29866
s 29867
= 29865 29868
imp 29869 89
all 29870
= 302 16892
imp 29872 89
all 29873
imp 29874 89
spec 417 451 3715
spec 20336 435 20337
mp 20326 29877 20339
mp 25684 29878 3715
mp 29875 29876 29879
* 634 761
s 29881
* 29882 5
s 29135
= 29883 29884
imp 29885 89
all 29886
imp 29887 89
imp 29888 89
all 29889
imp 29890 89
* 632 25778
* 13677 29892
+ 29893 5
* 25779 29894
= 29895 29857
imp 29896 89
all 29897
imp 29898 89
* 369 16892
* 2471 29900
+ 29901 1
spec 29889 29902 3715
* 16893 29902
* 24929 29901
s 29905
= 29904 29906
spec 29897 29901 3715
= 29895 1
* 16893 29901
+ 29910 29865
* 25779 29893
+ 29912 29856
= 29913 1
+ 29910 29868
* 25778 25778
* 25778 29916
s 29917
+ 29912 29918
= 29919 1
* 584 29901
s 29921
+ 29910 29922
* 24867 29893
s 29924
+ 29912 29925
= 29926 1
+ 16893 584
* 29928 29901
s 29929
+ 25779 24867
* 29931 29893
s 29932
* 1 29893
s 29934
= 29933 29935
= 1 24958
= 24958 1
+ 369 168
* 29939 583
s 29940
+ 632 369
* 29942 590
s 29943
= 29944 1
+ 16892 584
s 29946
= 1 29931
+ 25779 1
+ 25778 1
s 29950
= 29949 29951
spec 11 16892 3715
spec 29952 584 29953
refl 29928
law 29955
subst 29948 29928 29947 29954 29956
= 29944 193
* 29942 1
+ 642 374
= 29959 29960
+ 634 5
* 29962 1
+ 20467 59
= 29963 29964
all 29965
spec 80 369 3715
spec 29966 168 29967
spec 29961 583 29968
refl 29941
law 29970
subst 29958 29940 29946 29969 29971
subst 29945 29947 29928 29957 29972
s 5302
= 24958 29974
s 1455
= 1 29942
addS 369 17
law 29978
refl 29939
law 29980
subst 29977 29939 29976 29979 29981
= 634 193
+ 632 112
= 1 29984
refl 1455
law 29986
subst 29985 1455 127 3715 29987
refl 632
law 29989
subst 29983 127 1455 29988 29990
subst 27603 29976 29939 29982 29991
refl 24929
law 29993
subst 29975 632 29939 29992 29994
subst 29938 29941 29928 29973 29995
subst 29937 24929 29928 29996 29994
refl 29930
law 29998
subst 29936 29928 24929 29997 29999
+ 29910 29921
s 30001
+ 29912 29924
s 30003
= 30004 193
= 1 29932
* 29931 1
* 25779 1
* 24867 1
+ 30008 30009
= 30007 30010
+ 29882 5
* 30012 1
* 29882 1
+ 30014 59
= 30013 30015
all 30016
spec 80 16893 3715
spec 30017 584 30018
spec 30011 29901 30019
refl 29929
law 30021
subst 30006 29929 30001 30020 30022
refl 30002
law 30024
subst 30005 30001 29929 30023 30025
addS 29910 29921
law 30027
subst 29927 30002 29930 30026 30028
subst 29927 29930 29906 30000 30029
+ 29912 193
= 29919 30031
= 1 29924
= 29924 1
* 168 2471
* 583 29900
* 30035 30036
* 590 29892
* 1 30038
= 30039 29917
* 369 13677
= 1 30041
= 30041 1
* 369 267
* 632 24610
= 30045 642
refl 30044
law 30047
subst 30046 267 583 3715 30048
+ 29574 2812
+ 9872 30050
+ 5 30051
= 1 30045
= 30045 1
+ 5 9872
* 4559 30055
* 5507 13705
= 30057 1
+ 30055 30050
+ 13705 1
+ 17 9887
= 30060 30061
spec 13969 9872 13970
spec 30062 30050 30063
* 51 30055
* 112 30055
+ 30065 30066
* 51 13705
* 127 13705
+ 30068 30069
= 30070 1
+ 30055 30066
+ 13705 30069
= 30073 30060
= 30069 1
+ 2812 29574
= 13964 13989
spec 15 2812 3715
spec 30077 29574 30078
* 112 9872
+ 148 30080
* 127 9882
+ 146 30082
= 30083 1
+ 2812 30080
+ 4552 30082
= 30086 13964
= 30082 1
* 5 419
* 17 4703
= 30090 70
refl 30089
law 30092
subst 30091 419 9882 13771 30093
* 2812 17
* 4552 1
* 17 5396
= 30096 30097
spec 12625 112 12626
spec 30098 17 30099
* 148 17
* 146 112
= 30102 2749
refl 30101
law 30104
subst 30103 148 2812 28665 30105
= 1 30102
* 146 1
* 127 70
= 30108 30109
spec 5428 5 5429
spec 30110 17 30111
subst 30107 30101 30080 30112 30105
subst 30088 30101 30095 30106 30113
subst 30088 30095 30089 30100 30114
subst 30088 30089 29574 30094 30115
refl 30085
law 30117
subst 30087 30080 29574 30116 30118
+ 1 30082
= 30083 30120
refl 30081
law 30122
subst 30121 148 2812 28665 30123
subst 30084 30085 30076 30119 30124
* 127 25
+ 146 5396
= 30126 30127
spec 8035 5 8036
spec 30128 9872 30129
subst 30075 30081 30076 30125 30130
subst 30075 30076 30050 30079 30131
refl 30072
law 30133
subst 30074 30066 30050 30132 30134
+ 1 30069
= 30070 30136
= 30068 1
* 51 9872
+ 233 30139
+ 11780 28709
= 30141 1
+ 5 30139
+ 17 28709
= 30144 25
spec 56 9872 3715
refl 30143
law 30147
subst 30145 30139 9872 30146 30148
+ 1 28709
= 30141 30150
refl 30140
law 30152
subst 30151 233 5 22358 30153
subst 30142 30143 30055 30149 30154
spec 28729 9872 28730
subst 30138 30140 30055 30155 30156
refl 30067
law 30158
subst 30137 30065 30055 30157 30159
subst 30071 30072 30059 30135 30160
spec 28819 30055 28820
subst 30058 30067 30059 30161 30162
subst 30058 30059 30052 30064 30163
* 4559 267
* 5507 24610
= 30166 28817
= 24610 1
* 4557 5
* 4559 17
= 30170 1
+ 233 69
+ 11780 419
= 30173 1
+ 5 69
+ 17 419
= 30176 25
refl 30175
law 30178
subst 30177 69 9872 12634 30179
= 30173 29599
refl 30172
law 30182
subst 30181 233 5 22358 30183
subst 30174 30175 30055 30180 30184
= 28799 28802
spec 4057 17 4058
spec 30186 5 30187
subst 30171 30172 30055 30185 30188
= 24610 13194
refl 267
law 30191
subst 30190 168 4557 4629 30192
subst 30168 30169 30055 30189 30193
refl 30165
law 30195
subst 30167 267 30055 30194 30196
* 1 24610
= 30045 30198
subst 30199 369 4559 6082 30048
subst 30054 30165 30056 30197 30200
subst 30054 30056 30052 30164 30201
subst 30053 30044 30052 30202 30048
* 4557 13960
* 4559 13962
= 30205 1
+ 9872 29574
+ 13960 30207
+ 9882 29668
+ 13962 30209
= 30210 1
+ 2812 30207
+ 5 30212
+ 4552 30209
+ 17 30214
= 30215 25
= 30214 1
+ 9872 30076
+ 4552 29668
+ 9882 30219
= 30220 9887
refl 30218
law 30222
subst 30221 30076 30050 30079 30223
+ 4552 9887
+ 9882 13964
= 30225 30226
+ 2403 8
+ 2403 1
+ 5 30229
= 30228 30230
all 30231
spec 34 2812 3715
spec 30232 9872 30233
spec 30227 29574 30234
subst 30217 30218 30051 30224 30235
refl 30213
law 30237
subst 30216 30212 30051 30236 30238
spec 13966 30207 13971
subst 30211 30213 30052 30239 30240
* 51 13960
* 17 13960
+ 30242 30243
* 51 13962
* 112 13962
+ 30245 30246
= 30247 1
+ 13960 30243
+ 13962 30246
= 30250 13963
= 30246 1
+ 69 29704
* 112 4552
+ 419 30254
= 30255 1
+ 9872 29704
+ 9882 30254
= 30258 9887
= 30254 1
* 9872 112
spec 12621 112 12627
* 419 127
= 30263 4358
refl 29714
law 30265
subst 30264 69 9872 12634 30266
= 1 30263
spec 12641 112 12644
subst 30268 29714 29704 30269 30266
subst 30260 29714 30261 30267 30270
subst 30260 30261 29574 30262 30271
refl 30257
law 30273
subst 30259 29704 29574 30272 30274
+ 1 30254
= 30255 30276
refl 30253
law 30278
subst 30277 69 9872 12634 30279
subst 30256 30257 30207 30275 30280
* 112 25
+ 419 324
= 30282 30283
spec 13247 5 13248
spec 30284 2812 30285
subst 30252 30253 30207 30281 30286
refl 30249
law 30288
subst 30251 30243 30207 30287 30289
+ 1 30246
= 30247 30291
= 30245 1
+ 233 29383
* 51 4552
+ 11780 30295
= 30296 1
+ 5 29383
+ 17 30295
= 30299 25
spec 56 2812 3715
refl 30298
law 30302
subst 30300 29383 2812 30301 30303
+ 1 30295
= 30296 30305
refl 30294
law 30307
subst 30306 233 5 22358 30308
subst 30297 30298 13960 30304 30309
spec 28729 2812 28730
subst 30293 30294 13960 30310 30311
refl 30244
law 30313
subst 30292 30242 13960 30312 30314
subst 30248 30249 30208 30290 30315
spec 30186 13960 30187
subst 30206 30244 30208 30316 30317
subst 30206 30208 30052 30241 30318
* 4557 2471
* 4559 13677
= 30321 28799
= 13677 1
* 4559 5
* 5507 17
= 30325 1
+ 233 148
+ 11780 146
= 30328 1
+ 5 148
+ 17 146
= 30331 25
refl 30330
law 30333
subst 30332 148 2812 28665 30334
+ 1 146
= 30328 30336
refl 30327
law 30338
subst 30337 233 5 22358 30339
subst 30329 30330 13960 30335 30340
spec 28819 5 28820
subst 30326 30327 13960 30341 30342
= 13677 13194
refl 2471
law 30345
subst 30344 369 4559 6082 30346
subst 30323 30324 13960 30343 30347
refl 30320
law 30349
subst 30322 2471 13960 30348 30350
* 1 13677
= 30041 30352
refl 30035
law 30354
subst 30353 168 4557 4629 30355
subst 30043 30320 30204 30351 30356
subst 30043 30204 30052 30319 30357
subst 30043 30052 30044 30203 30358
subst 30043 30044 16892 30049 30359
subst 30042 30035 16892 30360 30355
* 25778 1
= 30362 29917
= 1 30038
= 30038 1
* 583 369
* 30366 16892
* 590 632
* 30368 25778
* 1 25778
= 30369 30370
spec 11089 369 11090
refl 30367
law 30373
subst 30371 30366 16892 30372 30374
= 1 30369
* 30368 1
* 590 642
= 30377 30378
spec 16081 369 16082
spec 30379 16892 30380
subst 30376 30367 30036 30381 30374
subst 30365 30367 29866 30375 30382
refl 30036
law 30384
subst 30364 30036 29866 30383 30385
refl 29867
law 30387
subst 30363 29866 30036 30386 30388
subst 30040 16892 30035 30361 30389
* 13677 1
* 24867 30391
* 30041 11088
= 30392 30393
* 24913 59
* 639 14380
= 30395 30396
all 30397
* 11694 59
* 1376 70
= 30399 30400
all 30401
all 30402
spec 425 168 3715
spec 30403 583 30404
spec 30398 2471 30405
spec 30394 29900 30406
subst 30034 30037 29867 30390 30407
refl 29921
law 30409
subst 30033 29921 29867 30408 30410
refl 29915
law 30412
subst 30032 29867 29921 30411 30413
subst 29920 29923 29906 30030 30414
+ 29912 1
= 29913 30416
refl 29911
law 30418
subst 30417 29865 29868 3715 30419
subst 29914 29915 29906 30415 30420
+ 29893 1
* 25779 30422
+ 29912 30008
= 30423 30424
* 29882 8
+ 29883 30014
= 30426 30427
all 30428
spec 74 16893 3715
spec 30429 29901 30430
spec 30425 1 30431
subst 29909 29911 29906 30421 30432
mp 29907 29908 30433
intro 30434
mp 29899 29903 30435
intro 30436
mp 29891 3715 30437
intro 30438
gen 30439
mp 29871 29880 30440
intro 30441
dne 30442
mp 29864 3715 30443
intro 30444
gen 30445
mp 29772 29855 30446
intro 30447
dne 30448
mp 29769 3715 30449
intro 30450
gen 30451
mp 449 3715 30452
intro 30453
dne 30454
intro 30455
intro 30456
intro 30457
intro 30458
gen 30459
gen 30460
gen 30461
gen 30462
mp 472 29759 30463
intro 30464
* 4703 69
= 30466 1
* 112 83
* 112 69
* 127 30469
= 30470 1
* 112 22276
* 146 148
= 1 30473
spec 30110 70 30111
refl 421
law 30476
subst 30474 421 30472 30475 30477
= 30470 5396
= 30469 1
* 17 148
= 1 30481
= 30481 1
= 30481 70
refl 22276
law 30485
subst 30484 70 13194 13222 30486
subst 30483 29702 29570 29723 30487
subst 30482 22276 29570 30488 30486
* 17 64
= 30080 1
* 1 69
= 30089 59
refl 30492
law 30494
subst 30493 69 9872 12634 30495
* 13194 5
spec 13216 5 13217
* 70 5
= 30101 13194
refl 30499
law 30501
subst 30500 70 13194 13222 30502
= 1 30101
spec 12624 5 13227
subst 30504 30499 30490 30505 30502
subst 30491 30499 30497 30503 30506
subst 30491 30497 30492 30498 30507
subst 30491 30492 29570 30496 30508
= 30469 324
refl 83
law 30511
subst 30510 59 64 22313 30512
subst 30480 30490 29570 30509 30513
subst 30480 29570 22276 30489 30514
refl 30468
law 30516
subst 30479 83 22276 30515 30517
subst 30471 30472 421 30478 30518
spec 28646 59 28647
subst 30467 30468 421 30519 30520
gen 30521
gen 30522
gen 30523
gen 30524
mp 426 30465 30525
intro 30526
spec 408 1 3715
mp 315 30528 3715
* 17 29234
s 30530
= 1403 30531
imp 30532 89
all 30533
imp 30534 89
s 59
* 6 30536
= 30537 412
spec 30533 30536 3715
s 64
* 193 30540
* 1 1
* 1 30542
s 30543
= 30541 30544
subst 4514 5 193 3715 4516
* 6 5
s 30547
* 17125 30548
= 30549 1
+ 30542 30543
+ 30542 30551
+ 30542 30552
+ 1 30553
+ 1 30554
+ 1 30555
+ 51 30556
+ 51 30557
* 193 193
* 193 30559
s 30560
* 6 6
* 6 30562
s 30563
= 1 30564
= 30564 1
+ 30557 51
+ 410 411
+ 410 30568
+ 410 30569
+ 5 30570
+ 5 30571
+ 5 30572
+ 51 30573
+ 30574 51
= 30575 1
+ 30556 51
+ 51 30577
+ 30573 51
+ 51 30579
= 30580 302
= 30579 1
+ 51 30555
+ 1 30583
spec 13806 30555 13808
+ 30555 51
+ 1 30586
+ 30572 51
+ 5 30588
= 30589 8
= 30588 1
+ 51 30554
+ 1 30592
spec 13806 30554 13808
+ 30554 51
+ 1 30595
+ 30571 51
+ 5 30597
= 30598 8
= 30597 1
+ 51 30553
+ 1 30601
spec 13806 30553 13808
+ 30553 51
+ 1 30604
+ 30570 51
+ 5 30606
= 30607 8
= 30606 1
+ 51 30552
+ 30542 30610
+ 410 302
+ 410 1
+ 51 30613
= 30612 30614
+ 29234 8
+ 29234 1
+ 5 30617
= 30616 30618
all 30619
spec 34 30542 3715
spec 30620 51 30621
spec 30615 30552 30622
+ 30552 51
+ 30542 30624
+ 30569 51
+ 410 30626
= 30627 30613
= 30626 1
+ 51 30551
+ 30542 30630
spec 30615 30551 30622
+ 30551 51
+ 30542 30633
+ 30568 51
+ 410 30635
= 30636 30613
= 30635 1
+ 51 30543
+ 30542 30639
spec 30615 30543 30622
+ 30543 51
+ 30542 30642
+ 411 51
+ 410 30644
= 30645 30613
+ 411 1
+ 1 411
= 30647 30648
spec 15 30543 3715
spec 30649 51 30650
refl 30643
law 30652
subst 30646 30642 30639 30651 30653
+ 30568 1
+ 410 30647
= 30655 30656
+ 29234 5
+ 30658 1
= 30659 30616
all 30660
spec 23 30542 3715
spec 30661 30543 30662
spec 30657 51 30663
subst 30638 30643 30640 30654 30664
subst 30638 30640 30630 30641 30665
refl 30634
law 30667
subst 30637 30633 30630 30666 30668
+ 30569 1
+ 410 30655
= 30670 30671
spec 30661 30551 30662
spec 30672 51 30673
subst 30629 30634 30631 30669 30674
subst 30629 30631 30610 30632 30675
refl 30625
law 30677
subst 30628 30624 30610 30676 30678
+ 30570 1
+ 410 30670
= 30680 30681
spec 30661 30552 30662
spec 30682 51 30683
subst 30609 30625 30611 30679 30684
subst 30609 30611 30601 30623 30685
refl 30605
law 30687
subst 30608 30604 30601 30686 30688
+ 30571 1
+ 5 30680
= 30690 30691
spec 22 30553 13818
spec 30692 51 30693
subst 30600 30605 30602 30689 30694
subst 30600 30602 30592 30603 30695
refl 30596
law 30697
subst 30599 30595 30592 30696 30698
+ 30572 1
+ 5 30690
= 30700 30701
spec 22 30554 13818
spec 30702 51 30703
subst 30591 30596 30593 30699 30704
subst 30591 30593 30583 30594 30705
refl 30587
law 30707
subst 30590 30586 30583 30706 30708
+ 30573 1
+ 5 30700
= 30710 30711
spec 22 30555 13818
spec 30712 51 30713
subst 30582 30587 30584 30709 30714
subst 30582 30584 30557 30585 30715
refl 30578
law 30717
subst 30581 30577 30557 30716 30718
+ 30574 1
+ 51 30710
= 30720 30721
spec 3930 30556 3931
spec 30722 51 30723
subst 30576 30578 30558 30719 30724
s 30557
= 1 30575
+ 30557 0
s 30728
+ 30574 0
s 30730
= 30731 193
add0 30557
law 30733
refl 30729
law 30735
subst 30732 30728 30557 30734 30736
addS 30557 0
law 30738
subst 30576 30729 30726 30737 30739
refl 30567
law 30741
subst 30727 30567 30726 30740 30742
= 30564 193
= 30563 1
+ 1 30542
+ 1 30746
+ 51 30747
* 302 30748
+ 5 410
+ 5 30750
+ 51 30751
* 3926 30752
= 30753 1
+ 1 30552
+ 30748 30755
+ 5 30569
+ 30752 30757
= 30758 1
+ 30747 30755
+ 51 30760
+ 30751 30757
+ 51 30762
= 30763 302
= 30762 1
+ 30746 30755
+ 1 30766
+ 30750 30757
+ 5 30768
= 30769 8
= 30768 1
+ 30542 30755
+ 1 30772
+ 410 30757
+ 5 30774
= 30775 8
+ 410 8
+ 5 30613
= 30777 30778
spec 30620 1 30621
spec 30779 30552 30780
refl 30773
law 30782
subst 30776 30772 30554 30781 30783
+ 30750 1
= 30785 30778
spec 22 30542 13818
spec 30786 30755 30787
subst 30771 30773 30555 30784 30788
refl 30767
law 30790
subst 30770 30766 30555 30789 30791
+ 30751 1
+ 5 30785
= 30793 30794
spec 22 30746 13818
spec 30795 30755 30796
subst 30765 30767 30556 30792 30797
refl 30761
law 30799
subst 30764 30760 30556 30798 30800
+ 30752 1
+ 51 30793
= 30802 30803
spec 3930 30747 3931
spec 30804 30755 30805
subst 30759 30761 30557 30801 30806
* 51 30748
* 1 30748
+ 30808 30809
* 51 30752
* 5 30752
+ 30811 30812
= 30813 1
+ 30748 30809
+ 30752 30812
= 30816 30802
= 30812 1
* 1 30747
+ 52 30819
* 5 30751
+ 2844 30821
= 30822 1
+ 1 30819
+ 5 30821
= 30825 8
= 30821 1
* 1 30746
+ 30542 30828
* 5 30750
+ 410 30830
= 30831 30613
* 5 8
+ 410 59
= 30833 30834
spec 73 1 13268
spec 30835 30542 30836
refl 30829
law 30838
subst 30832 30828 30551 30837 30839
spec 30835 30746 30836
subst 30827 30829 30552 30840 30841
refl 30824
law 30843
subst 30826 30819 30552 30842 30844
+ 1 30821
= 30822 30846
refl 30820
law 30848
subst 30847 52 1 13261 30849
subst 30823 30824 30755 30845 30850
spec 13267 30747 13269
subst 30818 30820 30755 30851 30852
refl 30815
law 30854
subst 30817 30809 30755 30853 30855
+ 1 30812
= 30813 30857
= 30811 1
* 51 30747
+ 4016 30860
* 51 30751
+ 4016 30862
= 30863 1
+ 51 30860
+ 51 30862
= 30866 302
= 30862 1
* 51 30746
+ 55 30869
* 51 30750
+ 233 30871
= 30872 1
+ 1 30869
+ 5 30871
= 30875 8
= 30871 1
* 51 30542
+ 55 30878
* 51 410
+ 233 30880
= 30881 1
+ 1 30878
+ 5 30880
= 30884 8
spec 56 30542 3715
refl 30883
law 30887
subst 30885 30878 30542 30886 30888
+ 1 30880
= 30881 30890
refl 30879
law 30892
subst 30891 55 1 4142 30893
subst 30882 30883 30746 30889 30894
spec 4037 1 4038
spec 4036 30542 30896
subst 30877 30879 30746 30895 30897
refl 30874
law 30899
subst 30876 30869 30746 30898 30900
+ 1 30871
= 30872 30902
refl 30870
law 30904
subst 30903 55 1 4142 30905
subst 30873 30874 30747 30901 30906
spec 4036 30746 30896
subst 30868 30870 30747 30907 30908
refl 30865
law 30910
subst 30867 30860 30747 30909 30911
+ 1 30862
= 30863 30913
refl 30861
law 30915
subst 30914 4016 51 4021 30916
subst 30864 30865 30748 30912 30917
spec 4033 30747 4039
subst 30859 30861 30748 30918 30919
refl 30810
law 30921
subst 30858 30808 30748 30920 30922
subst 30814 30815 30756 30856 30923
spec 4057 1 4058
spec 4056 30748 30925
subst 30754 30810 30756 30924 30926
subst 30754 30756 30557 30807 30927
* 302 30559
* 3926 30562
= 30930 4054
= 30562 1
* 302 302
* 3926 3926
= 30934 1
+ 302 30746
spec 3929 30746 29826
* 1 302
+ 4031 30938
* 51 3926
* 5 3926
+ 30940 30941
= 30942 1
+ 302 30938
+ 3926 30941
= 30945 3927
= 30941 1
+ 52 30542
+ 2844 410
+ 1 410
= 30949 30950
refl 30948
law 30952
subst 30951 52 1 13261 30953
spec 13267 1 13269
subst 30947 30948 30746 30954 30955
refl 30944
law 30957
subst 30946 30938 30746 30956 30958
+ 1 30941
= 30942 30960
= 30940 1
+ 4016 233
= 30963 1
+ 51 55
+ 51 233
= 30966 302
refl 30965
law 30968
subst 30967 55 1 4142 30969
+ 1 233
= 30963 30971
refl 4032
law 30973
subst 30972 4016 51 4021 30974
subst 30964 30965 302 30970 30975
spec 4033 1 4039
subst 30962 4032 302 30976 30977
refl 30939
law 30979
subst 30961 4031 302 30978 30980
subst 30943 30944 30936 30959 30981
spec 4056 302 30925
subst 30935 30939 30936 30982 30983
subst 30935 30936 30748 30937 30984
* 302 193
* 3926 6
= 30987 4054
refl 30986
law 30989
subst 30988 193 302 29844 30990
* 1 6
= 30562 30992
refl 30559
law 30994
subst 30993 193 302 29844 30995
subst 30932 30986 30933 30991 30996
subst 30932 30933 30748 30985 30997
refl 30929
law 30999
subst 30931 30559 30748 30998 31000
* 1 30562
= 30563 31002
refl 30560
law 31004
subst 31003 193 302 29844 31005
subst 30745 30929 30749 31001 31006
subst 30745 30749 30557 30928 31007
refl 30561
law 31009
subst 30744 30560 30557 31008 31010
subst 30566 30726 30567 30743 31011
subst 30566 30567 30558 30725 31012
subst 30565 30561 30558 31013 31010
+ 51 30746
* 3924 31015
+ 51 3926
+ 51 30750
* 31017 31018
= 31019 1
+ 1 30755
+ 51 31021
+ 31015 31022
+ 5 30757
+ 51 31024
+ 31018 31025
= 31026 1
+ 30746 31022
+ 51 31028
+ 30750 31025
+ 51 31030
= 31031 302
= 31030 1
+ 30542 31022
+ 1 31034
+ 410 31025
+ 5 31036
= 31037 8
= 31036 1
+ 30542 31021
+ 51 31040
+ 410 31024
+ 51 31042
= 31043 302
= 31042 1
spec 30779 30755 30780
subst 31045 30773 30555 30784 31046
refl 31041
law 31048
subst 31044 31040 30555 31047 31049
spec 30615 31021 30622
subst 31039 31041 30583 31050 31051
refl 31035
law 31053
subst 31038 31034 30583 31052 31054
spec 30786 31022 30787
subst 31033 31035 30584 31055 31056
subst 31033 30584 30557 30585 31057
refl 31029
law 31059
subst 31032 31028 30557 31058 31060
+ 31018 1
+ 51 30785
= 31062 31063
spec 3930 30746 3931
spec 31064 31022 31065
subst 31027 31029 30558 31061 31066
* 51 31015
* 302 31015
+ 31068 31069
* 51 31018
* 3926 31018
+ 31071 31072
= 31073 1
+ 31015 31069
+ 31018 31072
= 31076 31062
= 31072 1
+ 1 30551
+ 31015 31079
+ 5 30568
+ 31018 31081
= 31082 1
+ 30746 31079
+ 51 31084
+ 30750 31081
+ 51 31086
= 31087 302
= 31086 1
+ 30542 31079
+ 1 31090
+ 410 31081
+ 5 31092
= 31093 8
spec 30779 30551 30780
refl 31091
law 31096
subst 31094 31090 30755 31095 31097
spec 30786 31079 30787
subst 31089 31091 31021 31098 31099
refl 31085
law 31101
subst 31088 31084 31021 31100 31102
spec 31064 31079 31065
subst 31083 31085 31022 31103 31104
* 1 31015
+ 31068 31106
* 5 31018
+ 31071 31108
= 31109 1
+ 31015 31106
+ 31018 31108
= 31112 31062
= 31108 1
+ 52 30828
+ 2844 30830
= 31116 1
+ 1 30828
+ 5 30830
= 31119 8
refl 31118
law 31121
subst 31120 30828 30551 30837 31122
+ 1 30830
= 31116 31124
refl 31115
law 31126
subst 31125 52 1 13261 31127
subst 31117 31118 31079 31123 31128
spec 13267 30746 13269
subst 31114 31115 31079 31129 31130
refl 31111
law 31132
subst 31113 31106 31079 31131 31133
+ 1 31108
= 31109 31135
= 31071 1
+ 4016 30869
+ 4016 30871
= 31139 1
+ 51 30869
+ 51 30871
= 31142 302
refl 31141
law 31144
subst 31143 30869 30746 30898 31145
= 31139 30902
refl 31138
law 31148
subst 31147 4016 51 4021 31149
subst 31140 31141 31015 31146 31150
spec 4033 30746 4039
subst 31137 31138 31015 31151 31152
refl 31107
law 31154
subst 31136 31068 31015 31153 31155
subst 31110 31111 31080 31134 31156
spec 4056 31015 30925
subst 31078 31107 31080 31157 31158
subst 31078 31080 31022 31105 31159
refl 31075
law 31161
subst 31077 31069 31022 31160 31162
+ 1 31072
= 31073 31164
refl 31070
law 31166
subst 31165 31068 31015 31153 31167
subst 31074 31075 31023 31163 31168
* 31017 1
+ 55 4054
= 31170 31171
spec 4057 302 4058
spec 31172 31015 31173
subst 31020 31070 31023 31169 31174
subst 31020 31023 30558 31067 31175
* 193 1
s 31177
* 3924 31178
* 31017 30548
= 31180 31170
= 30548 1
+ 30746 51
+ 30750 51
= 31184 1
+ 51 30542
+ 1 31186
spec 13806 30542 13808
+ 30542 51
+ 1 31189
+ 410 51
+ 5 31191
= 31192 8
= 30613 30950
spec 15 30542 3715
spec 31194 51 31195
refl 31190
law 31197
subst 31193 31189 31186 31196 31198
spec 30786 51 30787
subst 31185 31190 31187 31199 31200
subst 31185 31187 31015 31188 31201
s 30746
= 1 31184
+ 30746 0
s 31205
+ 30750 0
s 31207
= 31208 193
add0 30746
law 31210
refl 31206
law 31212
subst 31209 31205 30746 31211 31213
addS 30746 0
law 31215
subst 31185 31206 31203 31214 31216
refl 31183
law 31218
subst 31204 31183 31203 31217 31219
= 30548 193
= 30547 1
* 302 1
* 3926 5
= 31224 1
+ 55 30542
+ 233 410
= 31227 30950
refl 31226
law 31229
subst 31228 55 1 4142 31230
spec 4056 1 30925
subst 31225 31226 30746 31231 31232
= 30547 64
refl 31177
law 31235
subst 31234 193 302 29844 31236
subst 31222 31223 30746 31233 31237
refl 31178
law 31239
subst 31221 31177 30746 31238 31240
subst 31182 31203 31183 31220 31241
subst 31182 31183 31015 31202 31242
refl 31179
law 31244
subst 31181 31178 31015 31243 31245
* 1 30548
= 30549 31247
s 193
= 17125 1
+ 302 51
+ 3926 51
= 31252 1
+ 51 17568
+ 51 29804
= 31255 302
refl 31254
law 31257
subst 31256 17568 302 29830 31258
spec 3929 51 29826
subst 31253 31254 3924 31259 31260
s 302
= 1 31252
+ 302 0
s 31264
+ 3926 0
s 31266
= 31267 193
add0 302
law 31269
refl 31265
law 31271
subst 31268 31264 302 31270 31272
addS 302 0
law 31274
subst 31253 31265 31262 31273 31275
refl 31251
law 31277
subst 31263 31251 31262 31276 31278
= 17125 193
refl 31249
law 31281
subst 31280 193 302 29844 31282
subst 31250 31262 31251 31279 31283
subst 31250 31251 3924 31261 31284
* 31249 31178
refl 31286
law 31287
subst 31248 31249 3924 31285 31288
subst 30550 31179 31016 31246 31289
subst 30550 31016 30558 31176 31290
subst 30550 30558 30561 31014 31291
subst 30545 193 5 30546 31292
mp 30538 30539 31293
intro 31294
mp 30535 3715 31295
intro 31296
gen 31297
mp 196 30529 31298
intro 31299
dne 31300
intro 31301
gen 31302
mp 418 30527 31303
intro 31304
spec 14206 1 14207
mp 315 31306 3715
mp 14204 31307 18665
intro 31308
mp 192 18677 31309
intro 31310
gen 31311
mp 409 31305 31312
intro 31313
imp 396 89
all 31315
= 26157 17
imp 31317 89
all 31318
imp 31319 89
imp 31320 89
imp 687 31321
imp 31322 89
imp 31323 89
all 31324
imp 31325 89
* 193 5
spec 386 31327 3715
spec 31326 17 31328
imp 695 89
all 31330
imp 31331 89
spec 31330 1 3715
imp 26164 695
* 452 1
+ 31335 5
= 31336 583
imp 31337 89
all 31338
imp 31339 89
imp 31340 89
imp 16609 31341
imp 31342 89
imp 31343 16618
all 31344
= 389 590
imp 31346 89
all 31347
imp 31348 89
imp 31349 89
imp 257 31350
imp 31351 89
= 590 259
imp 31353 89
all 31354
imp 31355 89
imp 31356 89
imp 257 31357
imp 31358 89
imp 31352 31359
all 31360
all 31361
spec 400 112 3715
spec 31362 17 31363
spec 31345 5 31364
spec 31334 1 31365
mp 396 31366 3715
mp 266 31333 31367
intro 31368
mp 31332 3715 31369
intro 31370
gen 31371
mp 31316 31329 31372
intro 31373
dne 31374
gen 31375
gen 31376
gen 31377
mp 407 31314 31378
intro 31379
mp 395 3715 26303
intro 31381
dne 31382
mp 257 3715 31383
mp 393 3715 3715
intro 31385
intro 31386
mp 395 3715 31387
intro 31388
dne 31389
spec 535 1 3715
= 1 26316
subst 31392 389 127 3715 26324
subst 9913 389 259 26325 31393
mp 260 31391 31394
intro 31395
mp 537 3715 31396
intro 31397
gen 31398
mp 392 31390 31399
intro 31400
dne 31401
mp 263 31384 31402
intro 31403
intro 31404
gen 31405
gen 31406
gen 31407
gen 31408
mp 401 31380 31409
intro 31410
= 375 168
imp 31412 89
all 31413
imp 31414 89
imp 31415 89
imp 373 31416
imp 31417 89
imp 31418 89
all 31419
imp 31420 89
imp 385 31421
all 31422
= 7 168
imp 31424 89
all 31425
imp 31426 89
+ 1403 5
= 31428 0
imp 31429 89
all 31430
imp 31431 89
imp 31432 89
imp 31427 31433
imp 31434 89
imp 31435 89
all 31436
imp 31437 89
ind 385
+ 58 0
= 31440 0
imp 31441 89
all 31442
imp 31443 89
imp 31444 89
imp 306 31445
imp 31446 89
spec 31436 0 3715
mp 306 3715 29774
* 193 0
+ 31450 0
= 31451 0
spec 31442 0 3715
* 6 0
+ 31454 0
= 31455 1
mul0 193
law 31457
add0 31450
law 31459
subst 31456 31450 0 31458 31460
mp 31452 31453 31461
intro 31462
mp 31444 31449 31463
intro 31464
mp 31447 31448 31465
intro 31466
mp 31438 31439 31467
+ 642 5
= 31469 369
imp 31470 89
all 31471
imp 31472 89
imp 31473 89
imp 19624 31474
imp 31475 89
imp 31476 89
all 31477
imp 31478 89
mp 379 3715 3715
intro 31480
intro 31481
mp 381 3715 31482
intro 31483
dne 31484
+ 20467 5
= 31486 632
imp 31487 89
all 31488
imp 31489 89
imp 31490 89
imp 28994 31491
imp 31492 89
imp 31493 89
all 31494
imp 31495 89
= 6 369
imp 31497 89
= 16832 632
imp 31499 89
all 31500
imp 31501 89
+ 642 168
= 31503 369
imp 31504 89
all 31505
imp 31506 89
imp 31507 89
imp 31502 31508
imp 31509 89
spec 31494 6 3715
imp 29803 89
imp 31512 19183
imp 11882 31513
spec 210 6 3715
spec 31514 369 31515
mp 25536 31516 3715
mp 31498 31517 3715
mp 31502 3715 31518
+ 374 6
= 31520 168
spec 31505 1 3715
+ 639 168
= 31523 1
s 375
s 26346
= 31526 193
refl 31525
law 31528
subst 31527 375 17 3715 31529
addS 374 5
law 31531
subst 31524 31525 168 31530 31532
mp 31521 31522 31533
intro 31534
mp 31507 31519 31535
intro 31536
mp 31510 31511 31537
intro 31538
mp 31496 3715 31539
intro 31540
+ 642 0
= 31542 369
imp 31543 89
all 31544
imp 31545 89
imp 31546 89
imp 20330 31547
imp 31548 89
spec 31494 0 3715
spec 306 112 3715
mp 20330 3715 31551
* 369 193
+ 31553 0
= 31554 168
spec 31544 193 3715
+ 26749 0
= 31557 1
+ 374 369
= 26594 1
+ 64 1
+ 64 168
= 31561 31562
= 1 168
refl 6
law 31565
subst 31564 6 369 3715 31566
subst 6061 369 6 31567 6084
+ 58 6
refl 31569
law 31570
subst 31563 6 369 31568 31571
subst 31560 31520 168 31533 31572
mulS 369 1
law 31574
add0 31553
law 31576
subst 31558 31553 31559 31575 31577
subst 31558 31559 168 31573 31578
mp 31555 31556 31579
intro 31580
mp 31546 31552 31581
intro 31582
mp 31549 31550 31583
intro 31584
mp 31496 3715 31585
intro 31586
mp 31498 31541 31587
intro 31588
dne 31589
mp 31496 3715 31590
intro 31591
gen 31592
mp 378 31485 31593
intro 31594
dne 31595
intro 31596
mp 381 3715 26485
intro 31598
dne 31599
mp 373 31597 31600
mp 31479 3715 31601
intro 31602
gen 31603
mp 384 3715 31604
intro 31605
dne 31606
intro 31607
gen 31608
mp 31423 31468 31609
gen 31610
mp 387 31411 31611
intro 31612
imp 19188 354
imp 315 31614
all 31615
imp 31616 358
imp 31617 89
imp 31618 89
imp 315 31619
imp 31620 89
imp 31621 89
all 31622
imp 31623 89
imp 366 31624
all 31625
imp 18600 354
imp 315 31627
all 31628
imp 31629 200
imp 31630 89
imp 31631 89
imp 315 31632
imp 31633 89
imp 31634 89
all 31635
imp 31636 89
ind 366
= 59 168
imp 31639 89
all 31640
imp 31641 89
imp 18600 31642
imp 315 31643
all 31644
imp 102 89
imp 31645 31646
imp 31647 89
imp 31648 89
imp 306 31649
imp 31650 89
spec 31635 193 3715
= 302 0
imp 31653 89
all 31654
imp 31655 89
spec 181 0 3715
imp 108 315
imp 311 31658
all 31659
spec 125 51 3715
spec 31660 1 31661
spec 31659 0 31662
mp 315 31663 3715
mp 18600 31664 3715
mp 31656 31657 31665
intro 31666
dne 31667
intro 31668
intro 31669
gen 31670
mp 31645 3715 31671
mp 102 31672 26139
intro 31673
mp 31648 31449 31674
intro 31675
mp 31651 31652 31676
intro 31677
mp 31637 31638 31678
= 8 632
imp 31680 89
all 31681
imp 31682 89
imp 31683 354
imp 315 31684
all 31685
imp 31686 12163
imp 31687 89
imp 31688 89
imp 315 31689
imp 31690 89
imp 31691 89
all 31692
imp 31693 89
* 5 168
= 302 31695
imp 31696 89
all 31697
imp 31698 89
= 59 13652
imp 31700 89
all 31701
imp 31702 89
imp 19188 31703
imp 315 31704
all 31705
= 113 31695
imp 31707 89
all 31708
imp 31709 89
imp 31710 89
imp 31706 31711
imp 31712 89
imp 31713 89
imp 31699 31714
imp 31715 89
spec 31692 30992 3715
= 302 168
imp 31718 89
all 31719
imp 31720 89
spec 321 6 8587
mp 315 31722 3715
spec 306 5 3715
mp 31721 31723 31724
mp 31699 3715 31725
imp 31564 89
= 70 112
imp 31728 89
all 31729
imp 31730 89
= 70 148
imp 31732 89
all 31733
imp 31734 89
imp 31731 31735
spec 335 1 3715
spec 334 5 31737
spec 31736 168 31738
imp 434 487
imp 315 31740
spec 31741 1 3715
mp 315 31742 3715
spec 337 17 29116
spec 209 168 26837
mp 19188 31745 3715
mp 31727 31746 3715
mp 373 31744 31747
mp 350 31743 31748
mp 354 31739 31749
mp 31703 3715 31750
intro 31751
= 64 31695
spec 31701 5 3715
= 13194 13652
subst 4294 1 168 3715 4314
= 374 16314
spec 66 168 3715
spec 31757 5 31758
subst 31755 168 1 31756 31759
mp 31753 31754 31760
intro 31761
mp 31703 3715 31762
intro 31763
mp 31727 31752 31764
intro 31765
dne 31766
intro 31767
intro 31768
gen 31769
mp 31706 3715 31770
= 8 31695
imp 31772 89
all 31773
imp 31774 89
spec 6296 30992 9250
mp 121 31776 3715
spec 345 1 3715
spec 344 6 31778
mp 31721 31779 31724
mp 31775 31777 31780
mp 31710 31771 31781
intro 31782
mp 31713 31726 31783
intro 31784
mp 31716 31717 31785
intro 31786
intro 31787
mp 121 3715 3715
intro 31789
intro 31790
mp 359 3715 31791
intro 31792
dne 31793
mp 121 31788 31794
intro 31795
mp 357 3715 3715
intro 31797
intro 31798
mp 359 3715 31799
intro 31800
dne 31801
mp 357 31796 31802
intro 31803
mp 360 3715 3715
intro 31805
intro 31806
mp 362 3715 31807
intro 31808
dne 31809
mp 360 31804 31810
intro 31811
mp 362 3715 25497
intro 31813
dne 31814
mp 315 31812 31815
intro 31816
mp 363 31817 3715
mp 31694 3715 31818
intro 31819
gen 31820
mp 365 3715 31821
intro 31822
dne 31823
intro 31824
gen 31825
mp 31626 31679 31826
gen 31827
mp 368 31613 31828
intro 31829
+ 13716 1
= 31831 69
imp 31832 89
all 31833
imp 31834 89
= 25 13716
imp 31836 89
all 31837
imp 31838 89
= 113 8012
imp 31840 89
all 31841
imp 31842 89
+ 8012 1
= 31844 5
imp 31845 89
all 31846
imp 31847 89
imp 31848 121
imp 31843 31849
spec 6297 2844 6298
spec 31850 59 31851
= 5 2844
spec 9711 2844 9712
= 1 13716
refl 2844
law 31856
subst 31855 2844 5 5199 31857
mp 31853 31854 31858
mp 31839 31852 31859
= 31844 148
imp 31861 89
all 31862
imp 31863 89
imp 315 31864
imp 18019 31865
= 147 5391
imp 31867 89
all 31868
imp 31869 89
imp 108 31870
imp 19447 31871
all 31872
+ 12668 1
= 31874 148
imp 31875 89
all 31876
imp 31877 89
imp 108 31878
imp 7775 31879
all 31880
all 31881
spec 157 5 3715
spec 31882 5 31883
spec 31873 51 31884
spec 31866 1 31885
mp 19752 31886 25530
mp 315 31887 3715
mp 31835 31860 31888
intro 31889
gen 31890
gen 31891
mp 346 31830 31892
intro 31893
+ 4605 1
= 31895 29804
imp 31896 89
all 31897
imp 31898 89
= 5531 18
imp 31900 89
all 31901
imp 31902 89
imp 31903 6294
all 31904
spec 166 5 3715
spec 31905 1 31906
spec 164 51 31907
= 169 29804
imp 31909 89
all 31910
imp 31911 89
= 31895 168
imp 31913 89
all 31914
imp 31915 89
+ 4610 1
= 31917 369
imp 31918 89
all 31919
imp 31920 89
= 31917 5
imp 31922 89
all 31923
imp 31924 89
imp 11882 31925
imp 31921 31926
+ 2996 1
= 31928 17
imp 31929 89
all 31930
imp 31931 89
= 31928 5
imp 31933 89
all 31934
imp 31935 89
imp 108 31936
imp 31932 31937
all 31938
spec 125 29804 3715
spec 31939 6 31940
spec 31927 17568 31941
= 29804 6
imp 29807 31925
spec 110 29804 3715
spec 31944 6 31945
subst 31564 6 3926 29819 31566
subst 29807 3926 6 31947 29805
mp 31943 31946 31948
mp 31916 31942 31949
= 7 29804
imp 31951 89
all 31952
imp 31953 89
= 736 168
imp 31955 89
all 31956
imp 31957 89
imp 186 11882
imp 31958 31959
spec 11895 193 11896
spec 31960 17568 31961
mp 173 31962 3715
= 193 17568
imp 29829 186
spec 110 193 3715
spec 31965 17568 31966
subst 29831 17568 302 29830 29842
subst 29829 302 17568 31968 29844
mp 31964 31967 31969
mp 31954 31963 31970
mp 31912 31950 31971
mp 31899 31908 31972
intro 31973
gen 31974
gen 31975
mp 339 31894 31976
intro 31977
= 5396 419
imp 31979 89
all 31980
imp 31981 89
* 112 64
= 31983 69
spec 31980 64 3715
= 12652 1
* 324 5
= 12667 13194
refl 31987
law 31989
subst 31988 324 17 3715 31990
= 1 12667
spec 5423 5 5430
subst 31992 31987 31983 31993 31990
subst 31986 31987 69 31991 31994
mp 31984 31985 31995
intro 31996
mp 31982 3715 31997
intro 31998
gen 31999
mp 327 3715 32000
intro 32001
dne 32002
intro 32003
gen 32004
gen 32005
gen 32006
mp 336 31978 32007
intro 32008
+ 4016 1
= 32010 69
imp 32011 89
all 32012
imp 32013 89
= 302 4016
imp 32015 89
all 32016
imp 32017 89
= 32010 5
imp 32019 89
all 32020
imp 32021 89
imp 32022 315
imp 32018 32023
spec 31660 4016 31661
spec 32024 59 32025
= 51 4016
spec 6447 4016 6448
= 1 4016
refl 4016
law 32030
subst 32029 4016 51 4021 32031
mp 32027 32028 32032
mp 32018 32026 32033
= 32010 148
imp 32035 89
all 32036
imp 32037 89
imp 315 32038
imp 564 32039
= 18026 5391
imp 32041 89
all 32042
imp 32043 89
imp 108 32044
imp 430 32045
all 32046
spec 18034 5 18035
spec 32047 51 32048
spec 32040 1 32049
mp 311 32050 3715
mp 315 32051 3715
mp 32014 32034 32052
intro 32053
intro 32054
gen 32055
gen 32056
mp 323 32009 32057
intro 32058
imp 97 306
spec 175 0 3715
spec 32060 1 32061
mp 97 32062 18631
gen 32063
mp 307 32059 32064
intro 32065
= 51 278
imp 32067 89
all 32068
imp 32069 89
imp 32070 89
imp 276 32071
imp 32072 89
imp 17453 32073
imp 251 32074
all 32075
all 32076
imp 32077 17472
imp 32078 89
imp 32079 89
imp 17446 32080
imp 32081 89
imp 32082 89
all 32083
imp 32084 89
spec 299 51 3715
= 269 17514
imp 32087 89
all 32088
imp 32089 89
+ 17519 267
= 51 32091
imp 32092 89
all 32093
imp 32094 89
imp 32095 89
imp 32090 32096
imp 32097 89
imp 17510 32098
imp 251 32099
all 32100
all 32101
imp 32102 17532
imp 32103 89
imp 32104 89
imp 17495 32105
imp 32106 89
spec 32083 51 3715
mp 32102 3715 17614
mp 17495 32109 17586
intro 32110
mp 32104 17587 32111
intro 32112
mp 32107 32108 32113
intro 32114
mp 32085 32086 32115
intro 32116
mp 301 32066 32117
intro 32118
= 221 220
* 112 193
= 220 32121
imp 32122 19227
imp 1770 32123
= 32121 221
= 112 5
imp 32125 32126
imp 6294 32127
all 32128
spec 226 5 3715
spec 32129 17 32130
spec 32124 1 32131
mp 446 32132 12167
* 112 6
= 1 32134
refl 220
law 32136
subst 32135 220 221 3715 32137
mp 32120 32133 32138
subst 4514 5 17 32139 4516
mp 37 3715 32140
intro 32141
= 32121 220
imp 32143 11597
imp 132 32144
* 127 193
= 32146 221
= 127 5
imp 32147 32148
imp 9241 32149
all 32150
spec 226 17 3715
spec 32151 5 32152
spec 32145 1 32153
mp 117 32154 3715
mp 222 32155 3715
mp 37 3715 32156
intro 32157
mp 12152 32142 32158
intro 32159
dne 32160
intro 32161
gen 32162
gen 32163
gen 32164
mp 230 32119 32165
intro 32166
= 30992 0
= 127 128
= 1 6068
refl 4615
law 32171
subst 32170 4615 112 6072 32172
subst 32169 0 1 18665 32173
subst 11085 113 17 3715 32174
intro 32175
= 31561 0
= 9873 0
imp 32178 191
spec 218 64 3715
spec 32179 1 32180
+ 9872 5
= 32182 1
= 1 31695
mulS 1 5
law 32185
refl 30992
law 32187
subst 32184 30992 31561 32186 32188
subst 32183 30992 0 3715 32189
mp 32177 32181 32190
mp 191 32176 32191
intro 32192
+ 32134 30992
+ 32134 0
= 32194 32195
+ 1 31695
= 32197 16457
= 31695 0
imp 32198 32199
+ 1 13652
= 32201 13
= 13652 5
imp 32202 32203
all 32204
spec 46 30992 3715
spec 32205 0 32206
spec 32200 32134 32207
+ 4549 31695
= 32209 1
* 113 6
* 5530 168
= 32212 1
* 17 6
* 112 168
= 32215 1
+ 4549 0
= 1 32217
add0 32134
law 32219
refl 32195
law 32221
subst 32218 32195 32134 32220 32222
= 1 4549
refl 32134
law 32225
subst 32224 32134 32214 3715 32226
subst 32216 32134 32195 32223 32227
= 32212 2472
refl 32211
law 32230
subst 32229 113 17 3715 32231
subst 32213 32214 32195 32228 32232
+ 2812 112
+ 64 32234
+ 1 32235
= 1 32212
* 4606 3926
* 13748 4557
= 32239 1
+ 1 64
+ 32241 32234
+ 30055 1
+ 5 9873
= 32243 32244
spec 22 64 13818
spec 32245 32234 32246
* 1 3926
* 112 3926
+ 32248 32249
* 5 4557
+ 32251 4558
= 32252 1
+ 32241 32249
+ 30055 4558
= 32255 32243
= 4558 1
+ 112 2812
spec 6064 2812 6065
+ 8012 148
= 4568 1
+ 112 148
= 4572 128
refl 32262
law 32264
subst 32263 148 2812 28665 32265
= 4568 30336
refl 32260
law 32268
subst 32267 8012 112 8019 32269
subst 32261 32262 32258 32266 32270
spec 8031 5 8037
subst 32257 32260 32258 32271 32272
subst 32257 32258 32234 32259 32273
refl 32254
law 32275
subst 32256 32249 32234 32274 32276
+ 1 4558
= 32252 32278
= 32251 1
+ 52 64
+ 2844 9872
+ 1 9872
= 32282 32283
refl 32281
law 32285
subst 32284 52 1 13261 32286
spec 13267 5 13269
subst 32280 32281 32241 32287 32288
refl 32250
law 32290
subst 32279 32248 32241 32289 32291
subst 32253 32254 32242 32277 32292
spec 13777 3926 13779
subst 32240 32250 32242 32293 32294
subst 32240 32242 32236 32247 32295
* 4606 6
* 13748 168
= 32298 13775
refl 32297
law 32300
subst 32299 6 3926 29819 32301
subst 32229 113 4606 13842 32231
subst 32213 32297 32238 32302 32303
subst 32213 32238 32236 32296 32304
subst 32237 32211 32236 32305 32231
+ 32234 32241
+ 4553 30055
= 32308 1
+ 64 112
+ 1 32310
+ 2812 32311
+ 9872 127
+ 5 32313
+ 4552 32314
= 32315 1
+ 2812 32310
+ 1 32317
+ 4552 32313
+ 5 32319
= 32320 8
+ 4552 9873
+ 9872 13964
= 32322 32323
spec 30232 64 30233
spec 32324 112 32325
refl 32318
law 32327
subst 32321 32317 32235 32326 32328
spec 30232 1 30233
spec 29268 32310 32330
subst 32316 32318 32236 32329 32331
+ 112 32241
+ 2812 32333
+ 127 30055
+ 4552 32335
= 32336 13964
= 32335 1
+ 112 64
+ 1 32339
+ 127 9872
+ 5 32341
= 32342 8
spec 6064 64 6065
refl 32340
law 32345
subst 32343 32339 32310 32344 32346
spec 5514 64 27837
subst 32338 32340 32311 32347 32348
refl 32334
law 32350
subst 32337 32333 32311 32349 32351
+ 4553 1
+ 4552 128
= 32353 32354
+ 2403 5
+ 32356 1
= 32357 30228
all 32358
spec 23 2812 3715
spec 32359 112 32360
spec 32355 32241 32361
subst 32309 32334 32312 32352 32362
subst 32309 32312 32236 32332 32363
+ 32234 30992
+ 4553 31695
= 32366 32353
= 31695 1
= 31695 59
subst 32369 6 3926 29819 32188
subst 32368 32248 32241 32289 32370
refl 32365
law 32372
subst 32367 30992 32241 32371 32373
= 32209 32197
= 4549 1
= 4549 5396
subst 32377 6 3926 29819 32226
subst 32376 32249 32234 32274 32378
refl 32194
law 32380
subst 32375 32134 32234 32379 32381
subst 32210 32365 32307 32374 32382
subst 32210 32307 32236 32364 32383
subst 32210 32236 32211 32306 32384
subst 32210 32211 32195 32233 32385
mp 32196 32208 32386
mp 32168 32193 32387
mp 11597 3715 32388
intro 32389
gen 32390
mp 116 3715 32391
intro 32392
dne 32393
intro 32394
intro 32395
gen 32396
gen 32397
gen 32398
mp 227 32167 32399
intro 32400
+ 5 193
= 32402 0
= 193 0
imp 32403 32404
imp 217 32405
all 32406
= 16457 0
imp 32408 890
ind 217
mp 32409 32410 16478
= 9 0
nz 8
law 32413
s 18
= 32415 1
+ 17 6
= 1 32417
addS 5 1
law 32419
refl 32402
law 32421
subst 32418 32402 9 32420 32422
subst 32416 32402 0 3715 32423
mp 32412 32414 32424
intro 32425
dne 32426
intro 32427
intro 32428
gen 32429
mp 32407 32411 32430
gen 32431
mp 219 32401 32432
intro 32433
spec 17106 1 17107
mp 108 32435 3715
mp 187 32436 3715
mp 186 24475 32437
mp 204 32438 3715
mp 17591 17592 32439
intro 32440
dne 32441
intro 32442
intro 32443
gen 32444
gen 32445
mp 215 32434 32446
intro 32447
spec 1763 1 3715
= 19239 1
= 1 133
refl 135
law 32452
subst 32451 135 17 3715 32453
subst 8071 17 135 32454 8461
= 19239 128
+ 112 193
+ 127 6
= 1 32458
= 32458 1
+ 127 3926
= 32461 1
+ 51 5530
= 32463 302
refl 5510
law 32465
subst 32464 113 4606 13842 32466
+ 127 302
+ 51 128
= 32468 32469
spec 27829 51 27830
spec 32470 1 32471
subst 32462 5510 13746 32467 32472
= 32458 128
refl 32457
law 32475
subst 32474 193 302 29844 32476
subst 32460 5509 13746 32473 32477
subst 32459 32457 13746 32478 32476
+ 4559 1
+ 5507 5
= 32481 1
+ 5507 1
= 32483 32469
spec 3930 112 3931
spec 32484 1 32485
subst 32482 5510 13746 32467 32486
= 19239 13
refl 736
law 32489
subst 32488 369 4559 6082 32490
subst 32450 32480 13746 32487 32491
subst 32450 13746 32457 32479 32492
subst 32456 193 5 30546 32493
subst 32450 135 17 32455 32494
mp 1728 32449 32495
intro 32496
mp 1765 3715 32497
intro 32498
gen 32499
mp 196 18678 32500
intro 32501
dne 32502
mp 1731 3715 32503
intro 32504
= 112 113
subst 32506 0 1 18665 5231
subst 8262 25 5 3715 32507
mp 37 3715 32508
intro 32509
dne 32510
mp 1731 3715 32511
intro 32512
mp 192 32505 32513
intro 32514
dne 32515
mp 1731 3715 32516
intro 32517
gen 32518
mp 107 3715 32519
intro 32520
dne 32521
intro 32522
intro 32523
gen 32524
gen 32525
mp 211 32448 32526
intro 32527
imp 1314 19129
all 32529
imp 206 32530
all 32531
imp 97 89
imp 32533 18600
all 32534
ind 206
mp 97 3715 18631
intro 32537
dne 32538
intro 32539
gen 32540
mp 32535 32536 32541
spec 175 1 3715
spec 174 17 32543
spec 12164 1 3715
= 633 6
imp 32546 89
all 32547
imp 32548 89
imp 706 32549
spec 175 17 3715
spec 32550 1 32551
mp 121 32552 3715
subst 11892 193 5 30546 32553
mp 1731 3715 32554
intro 32555
mp 358 32545 32556
mp 350 32544 32557
subst 31683 193 5 30546 32558
mp 18489 3715 32559
intro 32560
gen 32561
mp 196 18678 32562
intro 32563
dne 32564
mp 19129 3715 32565
intro 32566
spec 97 6 3715
subst 19188 0 1 18665 32568
mp 19129 3715 32569
intro 32570
mp 192 32567 32571
intro 32572
dne 32573
intro 32574
gen 32575
intro 32576
gen 32577
mp 32532 32542 32578
mp 207 32528 32579
intro 32580
imp 32404 89
= 6 193
imp 32583 89
all 32584
imp 32585 89
imp 32582 32586
imp 198 32587
all 32588
imp 890 89
= 0 193
imp 32591 89
all 32592
imp 32593 89
imp 32590 32594
ind 198
mp 890 3715 16477
intro 32597
dne 32598
intro 32599
mp 32595 32596 32600
= 193 193
spec 32584 1 3715
refl 193
law 32604
mp 32602 32603 32605
intro 32606
intro 32607
intro 32608
gen 32609
mp 32589 32601 32610
mp 199 32581 32611
intro 32612
spec 110 1 3715
spec 109 5 32614
subst 4514 5 1 3715 4516
mp 4294 32615 32616
mp 204 24476 32617
mp 17591 17592 32618
intro 32619
intro 32620
gen 32621
gen 32622
mp 190 32613 32623
intro 32624
nz 1
law 32626
= 32402 16465
+ 1 6
= 32629 16457
= 6 0
imp 32630 32631
+ 1 168
= 32633 13
= 168 5
imp 32634 32635
all 32636
spec 46 193 3715
spec 32637 0 32638
spec 32632 5 32639
= 32417 1
= 1 4613
refl 16465
law 32643
subst 32642 16465 5 19978 32644
subst 29788 5 16465 32645 3715
+ 17 3926
= 32647 1
+ 17 302
= 32649 29797
spec 27674 51 27675
spec 32650 1 32651
subst 32648 3928 29785 29795 32652
= 32417 25
subst 32654 193 302 29844 32422
subst 32641 13805 29785 32653 32655
subst 32641 29785 7 29824 32656
subst 32641 7 16465 32646 32657
mp 32628 32640 32658
mp 32404 32627 32659
mp 89 3715 32660
intro 32661
gen 32662
mp 179 3715 32663
intro 32664
dne 32665
intro 32666
gen 32667
mp 182 32625 32668
intro 32669
spec 31956 1 3715
+ 369 5
= 32672 193
= 1 135
refl 25
law 32675
subst 32674 25 5 3715 32676
subst 4514 5 25 32677 4516
= 32672 1
+ 51 42
s 25
s 135
= 1 32682
= 32682 1
+ 42 51
+ 5 112
+ 32686 51
= 32687 1
+ 1 4557
spec 13806 17 13808
+ 1 4605
+ 5 4610
= 32692 8
refl 32691
law 32694
subst 32693 4605 4557 4609 32695
+ 32686 1
= 32697 27672
spec 22 17 13818
spec 32698 51 32699
subst 32688 32691 32689 32696 32700
subst 32688 32689 32680 32690 32701
s 42
= 1 32687
+ 42 0
s 32705
+ 32686 0
s 32707
= 32708 193
add0 42
law 32710
refl 32706
law 32712
subst 32709 32705 42 32711 32713
addS 42 0
law 32715
subst 32688 32706 32703 32714 32716
refl 32685
law 32718
subst 32704 32685 32703 32717 32719
= 32682 193
spec 4607 1 4608
refl 32681
law 32723
subst 32721 25 42 32722 32724
subst 32684 32703 32685 32720 32725
subst 32684 32685 32680 32702 32726
subst 32683 32681 32680 32727 32724
+ 4559 5
= 32729 1
+ 51 135
= 32731 302
refl 29797
law 32733
subst 32732 25 42 32722 32734
= 32480 5510
spec 3930 17 3931
spec 32736 1 32737
subst 32730 29797 32680 32735 32738
= 32672 13
refl 169
law 32741
subst 32740 168 4557 4629 32742
subst 32679 29796 32680 32739 32743
subst 32679 32680 32681 32728 32744
subst 32673 25 5 32678 32745
mp 170 32671 32746
intro 32747
mp 31958 3715 32748
intro 32749
gen 32750
mp 107 3715 32751
intro 32752
dne 32753
intro 32754
gen 32755
gen 32756
mp 176 32670 32757
intro 32758
spec 130 1 3715
+ 113 5
= 32761 18
= 5531 113
= 5530 112
imp 32763 32764
= 7777 8
= 7776 5
imp 32766 32767
all 32768
spec 40 113 3715
spec 32769 17 32770
spec 32765 5 32771
+ 5530 17
= 32773 1
+ 1 32686
+ 133 5
= 1 32776
= 32776 1
+ 5471 5
= 32779 1
+ 5 4606
spec 32 112 27690
+ 17 5530
= 32783 25
refl 27672
law 32785
subst 32784 113 4606 13842 32786
+ 5471 1
+ 17 128
= 32788 32789
spec 13969 112 13970
spec 32790 1 32791
subst 32780 27672 32781 32787 32792
subst 32780 32781 32775 32782 32793
= 32776 13
spec 6064 5 6065
refl 159
law 32797
subst 32795 135 32686 32796 32798
subst 32778 32697 32775 32794 32799
subst 32777 159 32775 32800 32798
+ 4606 5
+ 13748 17
= 32803 1
+ 1 135
+ 5 133
= 32806 8
refl 32805
law 32808
subst 32807 135 32686 32796 32809
spec 13817 5 13819
subst 32804 32805 32775 32810 32811
= 32773 42
refl 32761
law 32814
subst 32813 113 4606 13842 32815
subst 32774 32802 32775 32812 32816
subst 32774 32775 159 32801 32817
subst 32774 159 18 3715 32818
mp 32762 32772 32819
mp 114 32760 32820
intro 32821
mp 132 3715 32822
intro 32823
gen 32824
mp 162 3715 32825
intro 32826
dne 32827
intro 32828
gen 32829
gen 32830
gen 32831
mp 167 32759 32832
intro 32833
+ 3109 1
= 32835 146
imp 32836 89
all 32837
imp 32838 89
+ 3156 1
= 32840 3109
imp 32841 89
all 32842
imp 32843 89
+ 2812 5396
+ 3109 32845
= 32846 146
spec 32842 32845 3715
+ 4552 64
+ 3156 32849
= 32850 2749
= 1 27273
refl 546
law 32853
subst 32852 546 127 3715 32854
subst 7678 127 546 32855 7680
* 27273 5
+ 4552 32857
+ 3156 32858
* 27273 1
= 32859 32860
subst 13681 113 17 3715 13699
subst 8071 17 113 32862 8461
= 32859 1
+ 2812 2403
+ 4411 32865
+ 64 32866
* 546 113
* 27273 5530
= 1 32869
= 32869 1
+ 5 435
* 32872 4606
+ 17 583
* 32874 13748
= 32875 1
+ 64 2812
+ 4411 2403
+ 32877 32878
+ 9872 4552
+ 2306 11293
+ 32880 32881
= 32882 1
+ 2812 32878
+ 64 32884
+ 4552 32881
+ 9872 32886
= 32887 9873
+ 4552 27347
+ 2306 13964
= 32889 32890
spec 30232 4411 30233
spec 32891 2403 32892
refl 32885
law 32894
subst 32888 32884 32866 32893 32895
+ 32880 1
= 32897 32323
spec 23180 2812 23181
spec 32898 32878 32899
subst 32883 32885 32867 32896 32900
* 5 4606
* 435 4606
+ 32902 32903
* 17 13748
* 583 13748
+ 32905 32906
= 32907 1
+ 32877 32903
+ 32880 32906
= 32910 32897
= 32906 1
+ 4575 3109
+ 4593 3156
= 32914 1
+ 4411 3109
+ 2306 3156
= 32917 27347
refl 32916
law 32919
subst 32918 3109 2403 22072 32920
+ 1 3156
= 32914 32922
refl 32913
law 32924
subst 32923 4575 4411 22116 32925
subst 32915 32916 32878 32921 32926
spec 14496 1 14497
spec 4596 112 32928
subst 32912 32913 32878 32927 32929
refl 32909
law 32931
subst 32911 32903 32878 32930 32932
+ 1 32906
= 32907 32934
= 32905 1
+ 59 2812
+ 69 4552
= 32938 13989
refl 32937
law 32940
subst 32939 59 64 22313 32941
spec 72 112 22712
subst 32936 32937 32877 32942 32943
refl 32904
law 32945
subst 32935 32902 32877 32944 32946
subst 32908 32909 32879 32933 32947
* 32874 1
+ 70 4594
= 32949 32950
spec 14012 435 14013
spec 32951 4606 32952
subst 32876 32904 32879 32948 32953
subst 32876 32879 32867 32901 32954
* 32872 113
* 32874 5530
= 32957 32949
refl 32956
law 32959
subst 32958 113 4606 13842 32960
* 1 5530
= 32869 32962
spec 10871 5 10872
refl 32868
law 32965
subst 32963 546 32872 32964 32966
subst 32871 32956 32873 32961 32967
subst 32871 32873 32867 32955 32968
subst 32870 32868 32867 32969 32966
+ 4411 2812
+ 64 32971
+ 2403 32972
+ 2306 4552
+ 9872 32974
+ 11293 32975
= 32976 1
+ 2403 32971
+ 64 32978
+ 11293 32974
+ 9872 32980
= 32981 9873
= 32980 1
+ 2403 2812
+ 4411 32984
+ 11293 4552
+ 2306 32986
= 32987 27347
+ 11293 1
+ 1 11293
= 32989 32990
spec 15 2403 3715
spec 32991 2812 32992
refl 32985
law 32994
subst 32988 32984 32865 32993 32995
+ 11293 27347
+ 2306 32989
= 32997 32998
+ 14275 8
+ 14275 1
+ 5 33001
= 33000 33002
all 33003
spec 34 2403 3715
spec 33004 4411 33005
spec 32999 2812 33006
subst 32983 32985 32866 32996 33007
refl 32979
law 33009
subst 32982 32978 32866 33008 33010
+ 11293 9873
+ 9872 32989
= 33012 33013
spec 33004 64 33005
spec 33014 32971 33015
subst 32977 32979 32867 33011 33016
* 546 1
+ 2812 33018
+ 2403 33019
+ 11293 32858
= 33021 32989
= 32858 1
+ 64 4411
+ 2812 33024
+ 9872 2306
+ 4552 33026
= 33027 1
+ 2812 4411
+ 64 33029
+ 4552 2306
+ 9872 33031
= 33032 9873
spec 30077 4411 30078
refl 33030
law 33035
subst 33033 33029 32971 33034 33036
spec 32324 4411 32325
subst 33028 33030 32972 33037 33038
= 32858 13964
= 32857 1
* 32872 1
* 32874 5
= 33043 1
+ 59 4575
+ 69 4593
= 33046 1
+ 64 4575
+ 9872 4593
= 33049 9873
refl 33048
law 33051
subst 33050 4575 4411 22116 33052
= 33046 22726
refl 33045
law 33055
subst 33054 59 64 22313 33056
subst 33047 33048 33024 33053 33057
spec 32951 1 32952
subst 33044 33045 33024 33058 33059
= 32857 64
refl 33018
law 33062
subst 33061 546 32872 32964 33063
subst 33041 33042 33024 33060 33064
refl 33019
law 33066
subst 33040 33018 33024 33065 33067
subst 33023 33025 32972 33039 33068
refl 33020
law 33070
subst 33022 33019 32972 33069 33071
+ 1 32858
= 32859 33073
+ 3109 33019
refl 33075
law 33076
subst 33074 3109 2403 22072 33077
subst 32864 33020 32973 33072 33078
subst 32864 32973 32867 33017 33079
subst 32864 32867 32868 32970 33080
subst 32861 113 17 32863 33081
subst 32851 546 127 32856 33082
mp 32847 32848 33083
intro 33084
mp 32844 3715 33085
intro 33086
gen 33087
mp 116 3715 33088
intro 33089
dne 33090
mp 32839 3715 33091
intro 33092
gen 33093
mp 131 3715 33094
intro 33095
dne 33096
intro 33097
intro 33098
gen 33099
gen 33100
gen 33101
gen 33102
mp 158 32834 33103
intro 33104
+ 1033 1
= 33106 133
imp 33107 89
all 33108
imp 33109 89
+ 3112 1
= 33111 1033
imp 33112 89
all 33113
imp 33114 89
+ 1033 8
= 33116 133
spec 33113 8 3715
+ 3112 18
= 33119 4606
+ 27273 1
= 33119 33121
= 33119 1
+ 5 5504
+ 1 33124
+ 546 113
+ 27273 5530
= 1 33127
= 33127 1
+ 32872 4606
+ 32874 13748
= 33131 1
+ 1 5504
+ 5 33133
spec 32 5504 27690
+ 435 4606
+ 5 33136
+ 583 13748
+ 17 33138
= 33139 25
= 33138 1
+ 1 1033
+ 5 3112
= 33143 8
spec 10871 112 10872
refl 33142
law 33146
subst 33144 1033 5504 33145 33147
spec 20852 1 20853
spec 5491 112 33149
subst 33141 33142 33133 33148 33150
refl 33137
law 33152
subst 33140 33136 33133 33151 33153
+ 32874 1
+ 17 1104
= 33155 33156
spec 13969 435 13970
spec 33157 4606 33158
subst 33132 33137 33134 33154 33159
subst 33132 33134 33125 33135 33160
+ 32872 113
+ 32874 5530
= 33163 33155
refl 33162
law 33165
subst 33164 113 4606 13842 33166
+ 1 5530
= 33127 33168
refl 33126
law 33170
subst 33169 546 32872 32964 33171
subst 33129 33162 33130 33167 33172
subst 33129 33130 33125 33161 33173
subst 33128 33126 33125 33174 33171
+ 5504 13
+ 127 583
+ 33177 12155
= 33178 1
+ 1 32872
+ 112 33180
+ 5 32874
+ 127 33182
= 33183 1
+ 112 32872
+ 1 33185
+ 127 32874
+ 5 33187
= 33188 8
+ 127 25
= 33190 32789
spec 27829 5 27830
spec 33191 435 33192
refl 33186
law 33194
subst 33189 33185 33124 33193 33195
spec 5514 32872 27837
subst 33184 33186 33125 33196 33197
+ 435 13
+ 112 33199
+ 583 12155
+ 127 33201
= 33202 128
= 33201 1
+ 1 546
+ 5 27273
= 33206 8
refl 33205
law 33208
subst 33207 546 32872 32964 33209
spec 5491 5 33149
subst 33204 33205 33180 33210 33211
refl 33200
law 33213
subst 33203 33199 33180 33212 33214
+ 33177 1
+ 127 1104
= 33216 33217
+ 546 1
= 33219 27826
all 33220
spec 23 112 3715
spec 33221 435 33222
spec 33218 13 33223
subst 33179 33200 33181 33215 33224
subst 33179 33181 33125 33198 33225
+ 5504 8
+ 33177 18
= 33228 33216
refl 33227
law 33230
subst 33229 8 13 27632 33231
+ 1 18
= 33119 33233
refl 33116
law 33235
subst 33234 1033 5504 33145 33236
subst 33123 33227 33176 33232 33237
subst 33123 33176 33125 33226 33238
subst 33123 33125 33126 33175 33239
subst 33122 113 17 32863 33240
subst 33120 546 127 32856 33241
mp 33117 33118 33242
intro 33243
mp 33115 3715 33244
intro 33245
gen 33246
mp 116 3715 33247
intro 33248
dne 33249
mp 33110 3715 33250
intro 33251
gen 33252
mp 131 3715 33253
intro 33254
dne 33255
intro 33256
intro 33257
gen 33258
gen 33259
gen 33260
gen 33261
mp 145 33105 33262
intro 33263
= 5512 17
spec 7773 8 3715
+ 435 18
= 33267 1
= 33267 13
= 1 7776
subst 33270 5530 112 3715 25185
subst 11084 112 5530 33271 11260
+ 1 13748
+ 7776 5
= 1 33274
= 33274 1
+ 25345 5
= 33277 1
+ 5 6063
spec 32 127 27690
+ 17 546
= 33281 25
spec 4564 1 4565
refl 5513
law 33284
subst 33282 128 6063 33283 33285
+ 25345 1
+ 17 2162
= 33287 33288
spec 13969 127 13970
spec 33289 1 33290
subst 33278 5513 33279 33286 33291
subst 33278 33279 33273 33280 33292
= 33274 13
spec 4564 5 4565
refl 5531
law 33296
subst 33294 5530 13748 33295 33297
subst 33276 13816 33273 33293 33298
subst 33275 5531 33273 33299 33297
+ 127 13
+ 435 12155
= 33302 1
+ 5 7776
= 33304 8
refl 33168
law 33306
subst 33305 5530 13748 33295 33307
spec 5492 1 5493
spec 27828 5 33309
subst 33303 33168 33273 33308 33310
= 33267 2162
refl 5512
law 33313
subst 33312 8 13 27632 33314
subst 33268 33301 33273 33311 33315
subst 33268 33273 5531 33300 33316
subst 33269 5530 112 33272 33317
subst 33268 113 17 32863 33318
mp 33265 33266 33319
intro 33320
mp 7775 3715 33321
intro 33322
gen 33323
mp 116 3715 33324
intro 33325
dne 33326
mp 6294 3715 33327
intro 33328
gen 33329
mp 116 3715 33330
intro 33331
dne 33332
intro 33333
intro 33334
gen 33335
gen 33336
gen 33337
mp 126 33264 33338
intro 33339
spec 106 0 3715
= 4613 1
subst 33342 5 1 3715 19978
mp 16466 33341 33343
intro 33344
intro 33345
gen 33346
gen 33347
mp 111 33340 33348
intro 33349
= 17568 193
spec 100 51 3715
= 1 6
subst 33353 193 302 29844 32605
subst 29832 302 193 33354 29830
mp 33351 33352 33355
intro 33356
gen 33357
mp 103 33350 33358
intro 33359
spec 95 1 3715
spec 3 1 3715
mp 3 33361 33362
intro 33363
gen 33364
mp 98 33360 33365
intro 33366
= 16457 1
spec 90 0 3715
mp 33368 33369 16472
intro 33370
gen 33371
mp 93 33367 33372
intro 33373
* 69 193
* 17 221
= 33375 33376
imp 84 33377
all 33378
* 5 16403
= 1000 33380
ind 84
* 69 0
= 33383 1
* 5 0
= 4330 70
= 1 33385
mul0 1
law 33388
refl 16403
law 33390
subst 33387 16403 0 33389 33391
refl 33385
law 33393
subst 33386 0 16403 33392 33394
= 1 4330
mul0 5
law 33397
subst 33396 33385 0 33398 33394
subst 14204 33385 33380 33395 33399
mul0 59
law 33401
subst 33384 0 33380 33400 33402
mp 33381 33382 33403
* 419 6
= 33405 1
+ 82 69
* 419 5
+ 33408 419
= 33409 1
+ 83 69
+ 30469 419
= 33412 1
+ 59 5
* 17 33414
+ 69 17
* 112 33416
= 33417 324
= 1 32214
mulS 5 1
law 33420
refl 221
law 33422
subst 33419 221 33414 33421 33423
refl 33415
law 33425
subst 33418 33414 221 33424 33426
= 1 33417
+ 69 1
* 112 33429
+ 30469 324
= 33430 33431
spec 13247 59 13248
spec 33432 5 33433
subst 33428 33415 33411 33434 33426
subst 33413 33415 33376 33427 33435
= 33409 29599
refl 33407
law 33438
subst 33437 82 83 3715 33439
subst 33410 33411 33376 33436 33440
mulS 69 1
law 33442
subst 33406 33407 33376 33441 33443
intro 33444
gen 33445
mp 33379 33404 33446
gen 33447
gen 33448
mp 87 33374 33449
intro 33450
* 7671 5
= 33452 1
* 1 18
* 5 7671
= 33455 1
+ 13194 64
+ 2812 9872
= 33458 1
+ 70 64
+ 148 9872
= 33461 13658
spec 66 1 3715
spec 65 5 33463
refl 33460
law 33465
subst 33462 64 59 33464 33466
= 33458 32283
spec 65 17 33463
refl 33457
law 33470
subst 33468 13194 70 33469 33471
subst 33459 33460 77 33467 33472
* 5 113
+ 2812 59
= 33474 33475
spec 73 17 13268
spec 33476 5 33477
subst 33456 33457 77 33473 33478
* 7671 1
* 1 7671
= 33480 33481
spec 66 18 3715
spec 33482 1 33483
subst 33453 33454 77 33479 33484
gen 33485
gen 33486
gen 33487
mp 81 33451 33488
intro 33489
* 17 32402
+ 69 220
= 33491 33492
imp 72 33493
all 33494
* 5 16457
+ 59 33385
= 33496 33497
ind 72
* 17 16465
= 33500 1
= 69 1
+ 59 0
+ 69 0
= 33504 33429
refl 33503
law 33506
subst 33505 0 33385 33399 33507
= 1 33504
add0 59
law 33510
subst 33509 33503 59 33511 33507
subst 33502 33503 33497 33508 33512
= 33500 70
refl 33496
law 33515
subst 33514 16457 1 16472 33516
subst 33501 59 33497 33513 33517
mp 33498 33499 33518
* 112 32417
= 33520 1
* 17 9
* 112 32415
= 33523 1
+ 68 17
* 112 18
+ 33526 112
= 33527 1
+ 71 17
+ 419 148
+ 33530 112
= 33531 1
+ 70 17
+ 69 33533
+ 148 112
+ 419 33535
= 33536 10947
mulS 17 1
law 33538
subst 32135 220 33533 33539 32137
refl 33534
law 33541
subst 33537 33533 220 33540 33542
+ 33530 1
+ 419 13658
= 33544 33545
+ 4703 5
+ 33547 1
+ 4703 8
= 33548 33549
all 33550
spec 23 69 3715
spec 33551 70 33552
spec 33546 17 33553
subst 33532 33534 33492 33543 33554
= 33527 4606
refl 33525
law 33557
subst 33556 68 71 3715 33558
subst 33528 33529 33492 33555 33559
mulS 17 8
law 33561
subst 33524 33525 33492 33560 33562
= 33520 324
refl 33491
law 33565
subst 33564 32402 9 32420 33566
subst 33521 33522 33492 33563 33567
intro 33568
gen 33569
mp 33495 33519 33570
gen 33571
gen 33572
mp 75 33490 33573
intro 33574
= 221 31327
imp 65 33576
all 33577
= 16403 48
ind 65
= 33385 1
subst 33581 0 48 14132 33389
mp 33579 33580 33582
= 32214 1
= 33416 1
+ 64 5
= 1 24747
spec 62 1 3715
spec 61 5 33588
refl 31327
law 33590
subst 33587 31327 33586 33589 33591
= 33416 42
refl 33414
law 33594
subst 33593 59 64 3715 33595
subst 33585 33586 31327 33592 33596
subst 33584 33414 31327 33597 33421
intro 33598
gen 33599
mp 33578 33583 33600
gen 33601
mp 67 33575 33602
intro 33603
* 6 193
+ 221 193
= 33605 33606
imp 61 33607
all 33608
+ 16403 0
= 31450 33610
ind 61
= 31454 1
+ 33385 0
= 1 33614
add0 16403
law 33616
refl 33610
law 33618
subst 33615 33610 16403 33617 33619
subst 14204 16403 33610 33620 33392
subst 33613 0 33610 33621 31458
mp 33611 33612 33622
* 168 6
= 33624 1
+ 267 168
= 33626 1
+ 60 6
+ 69 5
+ 33629 168
= 33630 1
+ 60 5
s 33632
+ 33629 17
s 33634
= 33635 1
+ 33414 1
s 33637
+ 33416 5
s 33639
= 33640 1
+ 33414 193
+ 33416 6
= 33643 32629
refl 33642
law 33645
subst 33644 33414 221 33424 33646
= 1 33643
addS 33414 1
law 33649
subst 33648 33642 33638 33650 33646
subst 33641 33642 33606 33647 33651
= 33635 193
+ 33629 1
+ 33429 5
= 33654 33655
+ 516 1
+ 10947 5
= 33657 33658
all 33659
spec 29 59 3715
spec 33660 1 33661
spec 33656 5 33662
refl 33633
law 33664
subst 33653 33632 33637 33663 33665
subst 33636 33638 33606 33652 33666
addS 60 5
law 33668
subst 33631 33633 33606 33667 33669
= 33626 32633
subst 33671 58 60 3715 31571
subst 33627 33628 33606 33670 33672
mulS 6 1
law 33674
subst 33625 31569 33606 33673 33675
intro 33676
gen 33677
mp 33609 33623 33678
gen 33679
mp 63 33604 33680
intro 33681
* 51 193
= 33683 193
imp 56 33684
all 33685
* 51 0
= 33687 0
ind 56
mul0 51
law 33690
mp 33688 33689 33691
* 51 6
= 33693 1
+ 55 51
+ 233 51
= 33696 1
+ 55 0
s 33698
+ 233 0
s 33700
= 33701 1
s 55
= 234 193
refl 33703
law 33705
subst 33704 55 1 3715 33706
= 33701 193
add0 55
law 33709
refl 33699
law 33711
subst 33708 33698 55 33710 33712
subst 33702 33703 193 33707 33713
addS 55 0
law 33715
subst 33697 33699 193 33714 33716
mulS 51 1
law 33718
subst 33694 33695 193 33717 33719
intro 33720
gen 33721
mp 33686 33692 33722
mp 57 33682 33723
intro 33724
= 2844 1
+ 16403 1
+ 33385 5
= 33728 1
= 33728 13
refl 33727
law 33731
subst 33730 16403 0 33389 33732
subst 33729 2 1 33362 33733
mulS 1 0
law 33735
subst 33726 33727 1 33734 33736
gen 33737
mp 54 33725 33738
intro 33739
* 0 193
= 33741 0
imp 49 33742
all 33743
* 0 0
= 33745 0
ind 49
mul0 0
law 33748
mp 33746 33747 33749
* 0 6
= 33751 1
+ 48 0
+ 14098 0
= 33754 1
add0 48
law 33756
subst 33755 48 0 3715 33757
mulS 0 1
law 33759
subst 33752 33753 0 33758 33760
intro 33761
gen 33762
mp 33744 33750 33763
mp 50 33740 33764
intro 33765
= 113 25
imp 33767 11597
= 128 8
imp 33769 32148
all 33770
spec 40 17 3715
spec 33771 5 33772
spec 33768 1 33773
= 135 1
= 32686 1
subst 33776 13 8 12170 3715
subst 33775 42 8 33777 32722
mp 36 33774 33778
intro 33779
gen 33780
gen 33781
gen 33782
mp 47 33766 33783
intro 33784
+ 17 193
= 33786 32402
imp 33787 37
imp 38 33788
all 33789
= 16465 16457
imp 33791 104
ind 38
subst 33342 16457 1 16472 3715
subst 9710 16465 1 33794 32645
intro 33795
mp 33792 33793 33796
= 32681 9
inj 25 8
law 33799
+ 112 6
= 33801 1
subst 33802 32402 9 32420 3715
= 1 33801
addS 17 1
law 33805
refl 33786
law 33807
subst 33804 33786 32681 33806 33808
subst 32684 33786 9 33803 33809
mp 33798 33800 33810
mp 36 3715 33811
intro 33812
intro 33813
gen 33814
mp 33790 33797 33815
gen 33816
gen 33817
mp 41 33785 33818
intro 33819
+ 112 18
= 33821 1
+ 7671 5
= 33823 1
+ 12155 1
+ 13957 1
= 33826 28082
spec 13969 17 13970
spec 33827 1 33828
= 33823 13
refl 19
law 33831
subst 33830 18 12155 14025 33832
subst 33824 33825 31 33829 33833
= 1 33823
= 7672 28081
spec 5533 5 5534
spec 33836 1 33837
subst 33835 19 20 33838 33832
subst 33822 19 31 33834 33839
gen 33840
gen 33841
gen 33842
mp 35 33820 33843
intro 33844
+ 17 13
+ 135 17
= 1 33847
spec 5533 1 5534
spec 13968 5 33849
refl 26
law 33851
subst 33848 26 33846 33850 33852
= 33821 113
refl 20
law 33855
subst 33854 8 13 27632 33856
subst 33822 33846 26 33853 33857
subst 33824 20 26 33858 33838
gen 33859
gen 33860
gen 33861
mp 30 33845 33862
intro 33863
+ 18 193
+ 17 32402
= 33865 33866
imp 21 33867
all 33868
+ 8 0
+ 5 16457
= 33870 33871
ind 21
+ 18 0
= 33874 1
= 18 25
= 1 16465
refl 16457
law 33878
subst 33877 16457 1 16472 33879
subst 33876 1 16457 33880 7718
add0 8
law 33882
subst 33875 8 33871 33881 33883
mp 33872 33873 33884
+ 7671 6
= 33886 1
s 19
s 33823
= 33889 1
s 20
s 33821
= 33892 1
+ 17 9
+ 112 32415
= 33895 113
refl 33894
law 33897
subst 33896 9 32402 32423 33898
= 1 33895
addS 17 8
law 33901
subst 33900 33894 33891 33902 33898
subst 33893 33894 33866 33899 33903
= 33889 193
refl 33888
law 33906
subst 33905 19 20 3715 33907
subst 33890 33891 33866 33904 33908
addS 18 1
law 33910
subst 33887 33888 33866 33909 33911
intro 33912
gen 33913
mp 33869 33885 33914
gen 33915
gen 33916
mp 24 33864 33917
intro 33918
= 32402 29780
imp 14 33920
all 33921
= 16457 2
ind 14
= 1 24149
refl 2
law 33926
subst 33925 2 1 33362 33927
subst 16466 1 2 33928 16472
mp 33923 33924 33929
s 13
= 1 29783
spec 11 1 3715
spec 10 5 33933
subst 33932 29780 33931 33934 29846
= 32415 193
refl 9
law 33937
subst 33936 8 13 3715 33938
subst 32416 33931 29780 33935 33939
subst 32641 9 29780 33940 32420
intro 33941
gen 33942
mp 33922 33930 33943
gen 33944
mp 16 33919 33945
intro 33946
+ 6 193
s 32402
= 33948 33949
imp 10 33950
all 33951
+ 193 0
= 33953 29833
ind 10
+ 6 0
= 33956 1
subst 32583 1 16457 33880 32605
add0 193
law 33959
subst 33957 193 29833 33958 33960
mp 33954 33955 33961
+ 168 6
= 33963 1
s 7
s 29786
= 33966 1
s 9
s 32415
= 33969 193
refl 33968
law 33971
subst 33970 9 32402 32423 33972
= 33966 193
refl 33965
law 33975
subst 33974 7 9 3715 33976
subst 33967 33968 33949 33973 33977
addS 6 1
law 33979
subst 33964 33965 33949 33978 33980
intro 33981
gen 33982
mp 33952 33962 33983
gen 33984
mp 12 33947 33985
intro 33986
+ 0 193
= 33988 193
imp 3 33989
all 33990
+ 0 0
= 33992 0
ind 3
mp 33993 33994 19695
+ 0 6
= 33996 1
s 2
s 24149
= 33999 193
refl 33998
law 34001
subst 34000 2 1 3715 34002
addS 0 1
law 34004
subst 33997 33998 193 34003 34005
intro 34006
gen 34007
mp 33991 33995 34008
mp 4 33987 34009"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 9
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 3 result14
    (link Peanis.Theory.pa target part14.rest 9 result15
    (link Peanis.Theory.pa target part15.rest 5 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) + n3) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n1) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) + n3) = n0)) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n1) = n4))))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n1 + n3) = n2))))))) :=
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
