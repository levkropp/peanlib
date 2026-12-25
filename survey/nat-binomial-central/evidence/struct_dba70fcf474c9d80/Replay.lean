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
s 4
v n0
+ 5 6
= 7 3
bot
imp 8 9
all 10
imp 11 9
v n1
= 13 0
imp 12 14
+ 3 6
= 16 4
imp 17 9
all 18
imp 19 9
v n6
+ 21 3
* 2 21
= 22 23
+ 2 6
* 1 13
s 26
= 25 27
imp 28 9
all 29
imp 30 9
v n2
* 6 27
+ 33 1
= 32 34
imp 35 9
all 36
imp 37 9
imp 38 9
imp 31 39
imp 40 9
s 32
+ 42 6
v n11
* 2 44
= 43 45
imp 46 9
all 47
imp 48 9
s 13
+ 50 6
* 42 3
s 52
= 51 53
imp 54 9
all 55
imp 56 9
v n4
* 6 53
+ 59 13
= 58 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 57 65
imp 66 9
* 42 13
s 68
+ 69 6
s 42
* 71 3
s 72
= 70 73
imp 74 9
all 75
imp 76 9
* 6 73
+ 78 68
= 58 79
imp 80 9
all 81
imp 82 9
imp 83 9
imp 77 84
imp 85 9
imp 67 86
imp 49 87
all 88
all 89
v n5
s 91
+ 92 6
v n9
* 2 94
s 95
* 96 13
s 97
= 93 98
imp 99 9
all 100
imp 101 9
* 6 98
+ 103 91
= 32 104
imp 105 9
all 106
imp 107 9
imp 108 9
imp 102 109
imp 110 9
imp 111 9
imp 90 112
imp 113 9
imp 114 9
imp 41 115
imp 116 9
imp 117 9
all 118
imp 119 9
imp 120 9
all 121
imp 122 9
= 43 44
imp 124 9
all 125
imp 126 9
imp 127 87
all 128
all 129
s 58
+ 131 6
s 94
* 133 13
s 134
= 132 135
imp 136 9
all 137
imp 138 9
* 6 135
+ 140 58
= 32 141
imp 142 9
all 143
imp 144 9
imp 145 9
imp 139 146
imp 147 9
imp 148 9
imp 130 149
imp 150 9
imp 151 9
imp 41 152
imp 153 9
imp 154 9
all 155
imp 156 9
imp 157 9
all 158
imp 159 9
v n8
= 43 161
imp 162 9
all 163
imp 164 9
imp 165 87
all 166
all 167
s 3
+ 169 6
s 21
* 171 13
s 172
= 170 173
imp 174 9
all 175
imp 176 9
* 6 173
+ 178 3
= 32 179
imp 180 9
all 181
imp 182 9
imp 183 9
imp 177 184
imp 185 9
imp 186 9
imp 168 187
imp 188 9
imp 189 9
imp 41 190
imp 191 9
imp 192 9
all 193
imp 194 9
imp 195 9
all 196
imp 197 9
* 13 6
* 199 91
= 200 32
imp 201 9
imp 198 202
imp 203 9
imp 204 9
imp 160 205
imp 206 9
imp 207 9
imp 123 208
imp 209 9
imp 210 9
imp 24 211
imp 212 9
imp 213 9
all 214
imp 215 9
imp 216 9
all 217
imp 218 9
imp 219 9
all 220
imp 221 9
imp 222 9
all 223
imp 224 9
imp 20 225
imp 226 9
imp 15 227
imp 228 9
v n7
= 43 230
imp 231 9
all 232
imp 233 9
s 2
s 235
* 13 236
s 237
+ 238 6
= 239 73
imp 240 9
all 241
imp 242 9
+ 78 237
= 58 244
imp 245 9
all 246
imp 247 9
imp 248 9
imp 243 249
imp 250 9
imp 67 251
imp 234 252
all 253
all 254
* 92 13
s 256
= 170 257
imp 258 9
all 259
imp 260 9
* 6 257
+ 262 3
= 32 263
imp 264 9
all 265
imp 266 9
imp 267 9
imp 261 268
imp 269 9
imp 270 9
imp 255 271
imp 272 9
imp 273 9
imp 41 274
imp 275 9
imp 276 9
all 277
imp 278 9
imp 279 9
all 280
imp 281 9
+ 32 6
= 283 13
imp 284 9
all 285
imp 286 9
imp 282 287
imp 229 288
all 289
all 290
all 291"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
s 51
+ 238 1
* 51 5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 51
= 17 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
= 169 0
imp 255 89
all 256
imp 257 89
* 168 112
s 259
= 7 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 5
= 127 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
v n5
* 5 274
s 275
+ 276 1
s 168
* 278 112
s 279
= 277 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 275
= 127 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 273 293
imp 258 294
all 295
all 296
imp 254 89
imp 297 298
imp 299 89
imp 300 89
imp 254 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
= 231 6
imp 311 89
all 312
imp 313 89
all 314
= 231 17
imp 316 89
all 317
imp 318 89
= 231 69
imp 320 89
all 321
imp 322 89
imp 235 323
imp 319 324
all 325
all 326
* 112 1
= 328 17
imp 329 89
all 330
imp 331 89
= 328 69
imp 333 89
all 334
imp 335 89
imp 332 336
all 337
all 338
all 339
imp 173 108
all 341
all 342
= 25 69
imp 344 89
all 345
imp 346 89
imp 235 347
all 348
all 349
= 8 112
imp 351 89
all 352
imp 353 89
= 59 17
imp 355 89
all 356
imp 357 89
imp 354 358
imp 235 359
all 360
imp 121 89
imp 361 362
imp 363 89
imp 364 89
imp 235 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
s 112
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 17
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
all 390
* 260 1
+ 392 5
= 393 127
imp 394 89
all 395
imp 396 89
imp 397 89
imp 264 398
imp 399 89
imp 400 273
all 401
all 402
all 403
all 404
imp 273 89
all 406
imp 407 89
all 408
all 409
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 235 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 231 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 274
imp 437 89
all 438
imp 439 89
imp 436 440
imp 235 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 274
s 452
* 453 5
* 373 274
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 235 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 373 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 319 512
all 513
all 514
s 378
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 373
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 274 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 274 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 231 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 354 569
imp 235 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 274
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 354 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 273 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 274
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 274
* 633 1
+ 643 17
= 644 274
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 373
imp 655 89
all 656
imp 657 89
+ 378 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 379 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 377 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 273 400
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 274 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 361 730
imp 235 731
all 732
all 733
all 734
all 735
+ 373 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 273
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 274 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 280
imp 833 89
all 834
imp 835 89
+ 285 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 273 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 254 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 274
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 254 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 168 5
s 909
+ 910 1
= 911 280
imp 912 89
all 913
imp 914 89
+ 285 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 273 923
imp 258 924
all 925
all 926
imp 927 298
imp 928 89
imp 929 89
imp 254 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 755 924
all 939
all 940
imp 941 849
imp 942 89
imp 943 89
imp 254 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 865 924
all 953
all 954
* 633 112
s 956
+ 957 1
= 958 874
imp 959 89
all 960
imp 961 89
+ 879 956
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 970 89
imp 955 971
imp 972 89
imp 973 89
imp 254 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 952 982
all 983
all 984
imp 952 89
all 986
imp 987 89
all 988
= 0 0
imp 186 990
+ 127 112
= 992 274
v n10
= 169 994
imp 995 89
all 996
imp 997 89
imp 998 924
all 999
all 1000
+ 635 1
s 762
* 1003 5
s 1004
= 1002 1005
imp 1006 89
all 1007
imp 1008 89
* 1 1005
+ 1010 274
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1009 1016
imp 1017 89
imp 1018 89
imp 1001 1019
imp 1020 89
imp 1021 89
imp 254 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 169 795
imp 1031 89
all 1032
imp 1033 89
imp 1034 924
all 1035
all 1036
s 591
* 1038 5
s 1039
= 634 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1053 89
imp 1037 1054
imp 1055 89
imp 1056 89
imp 254 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 169 762
imp 1066 89
all 1067
imp 1068 89
imp 1069 924
all 1070
all 1071
* 861 5
s 1073
= 737 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 112
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1087 89
imp 1072 1088
imp 1089 89
imp 1090 89
imp 254 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
* 59 0
= 1100 17
imp 1101 89
imp 1099 1102
imp 1103 89
imp 1104 89
imp 1065 1105
imp 1106 89
imp 1107 89
imp 1030 1108
imp 1109 89
imp 1110 89
imp 993 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 204 1125
imp 1126 89
imp 991 1127
imp 1128 89
imp 186 1129
all 1130
all 1131
+ 274 112
= 1133 584
v n11
= 169 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 924
all 1140
all 1141
s 795
* 1143 5
s 1144
= 1002 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 274
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1142 1159
imp 1160 89
imp 1161 89
imp 254 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
= 634 1005
imp 1171 89
all 1172
imp 1173 89
+ 1010 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1174 1180
imp 1181 89
imp 1182 89
imp 1001 1183
imp 1184 89
imp 1185 89
imp 254 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 127
= 1195 17
+ 1038 1
= 1197 584
imp 1198 89
all 1199
imp 1200 89
= 127 0
imp 1201 1202
+ 584 1
= 1204 591
imp 1205 89
all 1206
imp 1207 89
+ 795 112
= 1209 994
v n15
= 169 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 924
all 1216
all 1217
v n13
s 1219
* 1220 5
s 1221
= 1002 1222
imp 1223 89
all 1224
imp 1225 89
* 1 1222
+ 1227 274
= 17 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 1226 1233
imp 1234 89
imp 1235 89
imp 1218 1236
imp 1237 89
imp 1238 89
imp 254 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
v n14
= 169 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 924
all 1253
all 1254
v n12
s 1256
* 1257 5
s 1258
= 634 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 127
= 17 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 1255 1273
imp 1274 89
imp 1275 89
imp 254 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
* 59 762
= 1285 17
imp 1286 89
imp 1099 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
imp 1292 89
imp 1247 1293
imp 1294 89
imp 1295 89
imp 1210 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1208 1310
imp 1311 89
imp 1203 1312
imp 1313 89
imp 1196 1314
imp 1099 1315
imp 1194 1316
imp 1170 1317
imp 1134 1318
all 1319
all 1320
all 1321
all 1322
all 1323
all 1324
all 1325
= 7 0
imp 1327 89
all 1328
imp 1329 89
= 51 0
imp 1330 1331
+ 0 112
= 1333 127
= 1002 1040
imp 1335 89
all 1336
imp 1337 89
+ 1045 274
= 17 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1338 1344
imp 1345 89
imp 1346 89
imp 1037 1347
imp 1348 89
imp 1349 89
imp 254 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
= 634 241
imp 1359 89
all 1360
imp 1361 89
+ 246 127
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
imp 1370 89
imp 927 1371
imp 1372 89
imp 1373 89
imp 254 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
* 59 51
= 1383 17
imp 1384 89
imp 1099 1385
imp 1386 89
imp 1387 89
imp 1382 1388
imp 1389 89
imp 1390 89
imp 1358 1391
imp 1392 89
imp 1393 89
imp 1334 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 97 1408
imp 1409 89
imp 1332 1410
imp 1411 89
all 1412
imp 186 89
imp 1414 204
all 1415
all 1416
= 737 241
imp 1418 89
all 1419
imp 1420 89
+ 246 112
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 1429 89
imp 927 1430
imp 1431 89
imp 1432 89
imp 254 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
= 1 51
imp 1441 1442
all 1443
= 737 874
imp 1445 89
all 1446
imp 1447 89
+ 879 112
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1448 1454
imp 1455 89
imp 1456 89
imp 955 1457
imp 1458 89
imp 1459 89
imp 254 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
= 169 591
imp 1469 89
all 1470
imp 1471 89
imp 1472 924
all 1473
all 1474
* 635 5
s 1476
= 737 1477
imp 1478 89
all 1479
imp 1480 89
* 1 1477
+ 1482 112
= 17 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1481 1488
imp 1489 89
imp 1490 89
imp 1475 1491
imp 1492 89
imp 1493 89
imp 254 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
* 168 1
= 5 1503
imp 1504 89
imp 1502 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1468 1510
all 1511
all 1512
= 634 1477
imp 1514 89
all 1515
imp 1516 89
+ 1482 127
= 17 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1517 1523
imp 1524 89
imp 1525 89
imp 1475 1526
imp 1527 89
imp 1528 89
imp 254 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1502 104
imp 1537 1538
all 1539
all 1540
all 1541
imp 1099 1196
imp 1194 1543
imp 1170 1544
imp 1134 1545
imp 1314 1546
all 1547
all 1548
all 1549
all 1550
all 1551
all 1552
all 1553
+ 373 17
= 1555 127
= 1002 127
imp 1557 89
all 1558
imp 1559 89
= 5 0
imp 1560 1561
= 128 274
imp 1563 89
all 1564
imp 1565 89
+ 591 112
= 1567 762
= 169 1219
imp 1569 89
all 1570
imp 1571 89
imp 1572 924
all 1573
all 1574
s 1135
* 1576 5
s 1577
= 1002 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 274
= 17 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
imp 1591 89
imp 1575 1592
imp 1593 89
imp 1594 89
imp 254 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
= 169 1256
imp 1604 89
all 1605
imp 1606 89
imp 1607 924
all 1608
all 1609
s 994
* 1611 5
s 1612
= 634 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 127
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 1610 1627
imp 1628 89
imp 1629 89
imp 254 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
* 59 274
= 1639 17
imp 1640 89
imp 1099 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1646 89
imp 1603 1647
imp 1648 89
imp 1649 89
imp 1568 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1566 1664
imp 1665 89
imp 1562 1666
imp 1667 89
= 1002 633
imp 1669 89
all 1670
imp 1671 89
imp 1672 191
= 634 274
imp 1674 89
all 1675
imp 1676 89
+ 1038 112
= 1678 762
= 169 1257
imp 1680 89
all 1681
imp 1682 89
imp 1683 924
all 1684
all 1685
s 1611
* 1687 5
s 1688
= 634 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 127
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1702 89
imp 1686 1703
imp 1704 89
imp 1705 89
imp 254 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1196 89
imp 1099 1715
imp 1716 89
imp 1717 89
imp 1714 1718
imp 1719 89
imp 1720 89
imp 1603 1721
imp 1722 89
imp 1723 89
imp 1679 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1677 1738
imp 1739 89
imp 1673 1740
imp 1741 89
s 635
+ 1743 1
= 1744 633
imp 1745 89
all 1746
imp 1747 89
imp 1748 216
= 1678 1003
= 169 1220
imp 1751 89
all 1752
imp 1753 89
imp 1754 924
all 1755
all 1756
s 1576
* 1758 5
s 1759
= 1002 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 274
= 17 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
imp 1773 89
imp 1757 1774
imp 1775 89
imp 1776 89
imp 254 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 274 127
* 59 1786
= 1787 17
imp 1788 89
imp 1099 1789
imp 1790 89
imp 1791 89
imp 1714 1792
imp 1793 89
imp 1794 89
imp 1785 1795
imp 1796 89
imp 1797 89
imp 1750 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 639 1812
imp 1813 89
imp 1749 1814
imp 1815 89
imp 1742 1816
imp 1668 1817
imp 1556 1818
all 1819
all 1820
all 1821
all 1822
all 1823
imp 952 235
all 1825
all 1826
= 737 17
imp 1828 89
all 1829
imp 1830 89
imp 1831 191
imp 1194 1718
imp 1833 89
imp 1834 89
imp 1170 1835
imp 1836 89
imp 1837 89
imp 1134 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 447 1852
imp 1853 89
imp 1832 1854
imp 1855 89
imp 1856 191
imp 1831 1857
all 1858
all 1859
all 1860
= 634 112
imp 1862 89
all 1863
imp 1864 89
imp 1865 1561
= 113 127
imp 1867 89
all 1868
imp 1869 89
+ 584 112
= 1871 591
= 1002 1613
imp 1873 89
all 1874
imp 1875 89
+ 1618 274
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1610 1885
imp 1886 89
imp 1887 89
imp 254 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 634 1145
imp 1897 89
all 1898
imp 1899 89
+ 1150 127
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1900 1906
imp 1907 89
imp 1908 89
imp 1142 1909
imp 1910 89
imp 1911 89
imp 254 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 1644
imp 1921 89
imp 1922 89
imp 1896 1923
imp 1924 89
imp 1925 89
imp 1872 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1870 1940
imp 1941 89
imp 1866 1942
imp 1943 89
imp 1865 191
imp 1920 1718
imp 1946 89
imp 1947 89
imp 1896 1948
imp 1949 89
imp 1950 89
imp 1872 1951
imp 1952 89
imp 1953 89
all 1954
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
imp 1870 1965
imp 1966 89
imp 1945 1967
imp 1968 89
imp 1969 104
imp 1944 1970
all 1971
all 1972
all 1973
all 1974
imp 180 1331
= 992 127
imp 1065 1388
imp 1978 89
imp 1979 89
imp 1358 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 92 1997
imp 1998 89
imp 1976 1999
imp 2000 89
all 2001
= 634 373
imp 2003 89
all 2004
imp 2005 89
imp 2006 191
= 737 127
imp 2008 89
all 2009
imp 2010 89
+ 861 112
= 2012 591
= 169 1576
imp 2014 89
all 2015
imp 2016 89
imp 2017 924
all 2018
all 2019
s 1143
* 2021 5
s 2022
= 634 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 127
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
imp 2036 89
imp 2020 2037
imp 2038 89
imp 2039 89
imp 254 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 1718
imp 2049 89
imp 2050 89
imp 1896 2051
imp 2052 89
imp 2053 89
imp 2013 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2011 2068
imp 2069 89
imp 2007 2070
imp 2071 89
+ 872 1
= 2073 373
imp 2074 89
all 2075
imp 2076 89
imp 2077 216
= 737 633
imp 2079 89
all 2080
imp 2081 89
= 2012 1038
= 1002 1689
imp 2084 89
all 2085
imp 2086 89
+ 1694 274
= 17 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2094 89
imp 2095 89
imp 1686 2096
imp 2097 89
imp 2098 89
imp 254 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2048 1792
imp 2108 89
imp 2109 89
imp 2107 2110
imp 2111 89
imp 2112 89
imp 2083 2113
imp 2114 89
imp 2115 89
all 2116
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
imp 2082 2127
imp 2128 89
imp 2078 2129
imp 2130 89
imp 2072 2131
imp 1944 2132
all 2133
all 2134
all 2135
all 2136
imp 1856 89
all 2138
imp 2139 89
all 2140
all 2141
= 634 1074
imp 2143 89
all 2144
imp 2145 89
+ 1079 127
= 17 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2153 89
imp 2154 89
imp 1072 2155
imp 2156 89
imp 2157 89
imp 254 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 1560 191
imp 1638 1718
imp 2168 89
imp 2169 89
imp 1603 2170
imp 2171 89
imp 2172 89
imp 1568 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 1566 2187
imp 2188 89
imp 2167 2189
imp 2190 89
= 17 59
imp 2192 89
imp 2191 2193
imp 2194 89
imp 2195 89
imp 2166 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
all 2207
all 2208
imp 1201 191
imp 1284 1718
imp 2211 89
imp 2212 89
imp 1247 2213
imp 2214 89
imp 2215 89
imp 1210 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 1208 2230
imp 2231 89
imp 2210 2232
imp 2233 89
= 127 59
imp 2235 89
imp 2234 2236
imp 2237 89
imp 2238 89
imp 1194 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2191 2192
imp 2166 2248
imp 2247 2249
all 2250
all 2251
all 2252
all 2253
all 2254
+ 861 1
= 2256 274
imp 2257 89
all 2258
imp 2259 89
imp 2260 191
+ 274 1
= 2262 584
imp 2263 89
all 2264
imp 2265 89
+ 762 112
= 2267 795
= 1002 1259
imp 2269 89
all 2270
imp 2271 89
+ 1264 274
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2272 2278
imp 2279 89
imp 2280 89
imp 1255 2281
imp 2282 89
imp 2283 89
imp 254 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
= 634 1578
imp 2293 89
all 2294
imp 2295 89
+ 1583 127
= 17 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2296 2302
imp 2303 89
imp 2304 89
imp 1575 2305
imp 2306 89
imp 2307 89
imp 254 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 1718
imp 2317 89
imp 2318 89
imp 2292 2319
imp 2320 89
imp 2321 89
imp 2268 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2266 2336
imp 2337 89
imp 2261 2338
imp 2339 89
imp 2340 2193
imp 2341 89
imp 2342 89
imp 1065 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 108
imp 1944 2352
all 2353
all 2354
all 2355
all 2356
= 634 0
imp 2358 89
all 2359
imp 2360 89
imp 2361 191
= 2 127
imp 2363 89
all 2364
imp 2365 89
= 1333 591
imp 1382 1718
imp 2368 89
imp 2369 89
imp 1896 2370
imp 2371 89
imp 2372 89
imp 2367 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2366 2387
imp 2388 89
imp 2362 2389
imp 2390 89
imp 2391 2193
imp 2392 89
imp 2393 89
imp 1382 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 1442
all 2403
all 2404
* 5 584
s 2406
+ 2407 1
= 2408 280
imp 2409 89
all 2410
imp 2411 89
+ 285 2406
= 127 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2412 2418
imp 2419 89
imp 273 2420
imp 258 2421
all 2422
all 2423
imp 2424 1430
imp 2425 89
imp 2426 89
imp 254 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 1442
all 2436
all 2437
imp 447 201
imp 117 191
imp 2440 89
imp 2439 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
all 2446
all 2447
imp 2077 191
imp 2107 2051
imp 2450 89
imp 2451 89
imp 2083 2452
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
imp 2082 2466
imp 2467 89
imp 2449 2468
imp 2469 89
* 373 5
* 1 168
= 2471 2472
imp 2470 2473
imp 1944 2474
all 2475
all 2476
all 2477
all 2478
= 17 0
imp 1560 2480
* 59 584
= 2482 17
imp 2483 89
imp 1099 2484
imp 2485 89
imp 2486 89
imp 1638 2487
imp 2488 89
imp 2489 89
imp 1603 2490
imp 2491 89
imp 2492 89
imp 1568 2493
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
imp 1566 2507
imp 2508 89
imp 2481 2509
imp 2510 89
imp 1672 1561
imp 1714 1644
imp 2513 89
imp 2514 89
imp 1603 2515
imp 2516 89
imp 2517 89
imp 1679 2518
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
imp 1677 2532
imp 2533 89
imp 2512 2534
imp 2535 89
imp 1566 1867
= 2262 127
imp 2538 89
all 2539
imp 2540 89
imp 2541 191
imp 2542 89
imp 2537 2543
imp 2544 89
* 5 373
= 2546 70
imp 2545 2547
imp 2536 2548
imp 2511 2549
all 2550
all 2551
all 2552
all 2553
all 2554
+ 994 51
= 169 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 924
all 2561
all 2562
+ 762 51
s 2564
* 2565 5
s 2566
= 634 2567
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
imp 254 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
+ 584 51
= 1197 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 191
+ 2593 1
= 2599 591
imp 2600 89
all 2601
imp 2602 89
+ 795 51
+ 2604 112
= 2605 994
+ 1248 51
= 169 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 924
all 2612
all 2613
+ 1256 51
s 2615
* 2616 5
s 2617
= 634 2618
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
imp 254 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 1718
imp 2644 89
imp 2645 89
imp 1247 2646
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
imp 2667 2236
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
imp 1566 2679
imp 2541 1561
imp 2681 89
imp 2680 2682
imp 2683 89
imp 2234 2193
imp 2685 89
imp 2686 89
imp 1194 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 2192
imp 2684 2696
imp 2678 2697
all 2698
all 2699
all 2700
all 2701
all 2702
imp 2443 354
all 2704
all 2705
all 2706
imp 868 1457
imp 2708 89
imp 2709 89
imp 254 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
* 5 762
s 2719
+ 2720 1
= 2721 280
imp 2722 89
all 2723
imp 2724 89
+ 285 2719
= 127 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2725 2731
imp 2732 89
imp 273 2733
imp 1472 2734
all 2735
all 2736
imp 2737 1491
imp 2738 89
imp 2739 89
imp 254 2740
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
imp 2737 1526
imp 2761 89
imp 2762 89
imp 254 2763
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
= 169 1038
imp 2778 89
all 2779
imp 2780 89
imp 2781 2734
all 2782
all 2783
* 1743 5
s 2785
= 737 2786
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
imp 254 2803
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
imp 2340 2821
imp 2822 89
imp 2823 89
imp 1065 2824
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
imp 1944 2833
all 2839
all 2840
all 2841
all 2842
* 5 51
s 2844
+ 2845 1
= 2846 280
imp 2847 89
all 2848
imp 2849 89
+ 285 2844
= 127 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
imp 273 2858
imp 583 2859
all 2860
all 2861
s 2471
= 239 2863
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
imp 254 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
all 2888
imp 1748 2480
imp 1714 2487
imp 2891 89
imp 2892 89
imp 1785 2893
imp 2894 89
imp 2895 89
imp 1750 2896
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
imp 639 2910
imp 2911 89
imp 2890 2912
imp 2913 89
= 17 8
imp 1742 2915
imp 1668 2916
imp 2914 2917
all 2918
all 2919
all 2920
all 2921
all 2922
imp 860 235
all 2924
all 2925
imp 235 2926
all 2927
= 2073 112
imp 2929 89
all 2930
imp 2931 89
imp 2932 1561
= 113 633
imp 2934 89
all 2935
imp 2936 89
= 1871 1038
imp 2107 1923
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
* 5 238
s 2960
+ 2961 1
= 2962 280
imp 2963 89
all 2964
imp 2965 89
+ 285 2960
= 127 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2966 2972
imp 2973 89
imp 273 2974
imp 1069 2975
all 2976
all 2977
imp 2978 1088
imp 2979 89
imp 2980 89
imp 254 2981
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
s 146
+ 2996 1
= 2997 148
imp 2998 89
all 2999
imp 3000 89
imp 108 3001
imp 319 3002
imp 1865 3003
all 3004
all 3005
all 3006
all 3007
= 70 5
imp 3009 89
all 3010
imp 3011 89
imp 192 108
imp 3012 3013
all 3014
all 3015
* 5 795
s 3017
+ 3018 1
= 3019 280
imp 3020 89
all 3021
imp 3022 89
+ 285 3017
= 127 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3023 3029
imp 3030 89
imp 273 3031
imp 755 3032
all 3033
all 3034
imp 3035 849
imp 3036 89
imp 3037 89
imp 254 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
+ 762 584
= 169 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 3032
all 3052
all 3053
* 274 112
s 3055
+ 3056 1
+ 584 127
s 3058
* 3059 5
s 3060
= 3057 3061
imp 3062 89
all 3063
imp 3064 89
* 1 3061
+ 3066 3055
= 17 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3065 3072
imp 3073 89
imp 3074 89
imp 3054 3075
imp 3076 89
imp 3077 89
imp 254 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3046 3086
all 3087
all 3088
imp 860 3089
all 3090
all 3091
all 3092
imp 1069 3032
all 3094
all 3095
imp 3096 2155
imp 3097 89
imp 3098 89
imp 254 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 1472 3032
all 3108
all 3109
imp 3110 1491
imp 3111 89
imp 3112 89
imp 254 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 3012
imp 3107 3122
imp 132 3123
all 3124
all 3125
all 3126
all 3127
all 3128
= 231 274
imp 3130 89
all 3131
imp 3132 89
imp 3121 108
imp 3107 3134
imp 132 3135
imp 3133 3136
all 3137
all 3138
all 3139
all 3140
all 3141
= 239 274
imp 3143 89
all 3144
imp 3145 89
imp 3121 186
imp 3107 3147
imp 1865 3148
imp 3146 3149
all 3150
all 3151
all 3152
all 3153
all 3154
imp 1944 2990
all 3156
all 3157
all 3158
all 3159
* 762 584
= 169 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 3032
all 3166
all 3167
* 584 127
s 3169
* 3170 5
s 3171
= 737 3172
imp 3173 89
all 3174
imp 3175 89
* 1 3172
+ 3177 112
= 17 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3176 3183
imp 3184 89
imp 3185 89
imp 3168 3186
imp 3187 89
imp 3188 89
imp 254 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 860 3197
all 3198
all 3199
imp 860 3200
all 3201
all 3202
all 3203
= 169 51
imp 3205 89
all 3206
imp 3207 89
imp 3208 294
all 3209
all 3210
* 238 5
s 3212
= 737 3213
imp 3214 89
all 3215
imp 3216 89
* 1 3213
+ 3218 112
= 17 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3217 3224
imp 3225 89
imp 3226 89
imp 3211 3227
imp 3228 89
imp 3229 89
imp 254 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
all 3238
= 169 238
imp 3240 89
all 3241
imp 3242 89
imp 3243 294
all 3244
all 3245
* 112 112
s 3247
+ 3248 1
s 238
* 3250 5
s 3251
= 3249 3252
imp 3253 89
all 3254
imp 3255 89
* 1 3252
+ 3257 3247
= 17 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 3256 3263
imp 3264 89
imp 3265 89
imp 3246 3266
imp 3267 89
imp 3268 89
imp 254 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
all 3277
* 238 591
= 169 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 2975
all 3284
all 3285
* 238 274
s 3287
* 3288 5
s 3289
= 737 3290
imp 3291 89
all 3292
imp 3293 89
* 1 3290
+ 3295 112
= 17 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3294 3301
imp 3302 89
imp 3303 89
imp 3286 3304
imp 3305 89
imp 3306 89
imp 254 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
* 238 112
s 3316
+ 3317 1
= 3318 112
imp 3319 89
all 3320
imp 3321 89
imp 3322 1561
= 113 3316
imp 3324 89
all 3325
imp 3326 89
* 238 584
= 1871 3328
* 238 1135
= 169 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 924
all 3335
all 3336
* 238 795
s 3338
* 3339 5
s 3340
= 1002 3341
imp 3342 89
all 3343
imp 3344 89
* 1 3341
+ 3346 274
= 17 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3345 3352
imp 3353 89
imp 3354 89
imp 3337 3355
imp 3356 89
imp 3357 89
imp 254 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 1923
imp 3367 89
imp 3368 89
imp 3329 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3327 3383
imp 3384 89
imp 3323 3385
imp 3386 89
* 238 127
s 3388
+ 3389 1
= 3390 127
imp 3391 89
all 3392
imp 3393 89
imp 3394 2480
= 128 3388
imp 3396 89
all 3397
imp 3398 89
= 1567 3279
* 238 1256
= 169 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 924
all 3406
all 3407
* 238 994
s 3409
* 3410 5
s 3411
= 1002 3412
imp 3413 89
all 3414
imp 3415 89
* 1 3412
+ 3417 274
= 17 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3416 3423
imp 3424 89
imp 3425 89
imp 3408 3426
imp 3427 89
imp 3428 89
imp 254 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 2490
imp 3438 89
imp 3439 89
imp 3400 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3399 3454
imp 3455 89
imp 3395 3456
imp 3457 89
* 238 762
= 169 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 2975
all 3464
all 3465
s 3328
* 3467 5
s 3468
= 737 3469
imp 3470 89
all 3471
imp 3472 89
* 1 3469
+ 3474 112
= 17 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 3473 3480
imp 3481 89
imp 3482 89
imp 3466 3483
imp 3484 89
imp 3485 89
imp 254 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 121
imp 3458 3495
+ 3288 1
= 3497 274
imp 3498 89
all 3499
imp 3500 89
imp 3501 1561
= 2262 3287
imp 3503 89
all 3504
imp 3505 89
= 2267 3459
* 238 1219
= 169 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 924
all 3513
all 3514
s 3330
* 3516 5
s 3517
= 1002 3518
imp 3519 89
all 3520
imp 3521 89
* 1 3518
+ 3523 274
= 17 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 3522 3529
imp 3530 89
imp 3531 89
imp 3515 3532
imp 3533 89
imp 3534 89
imp 254 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 2316 1644
imp 3544 89
imp 3545 89
imp 3543 3546
imp 3547 89
imp 3548 89
imp 3507 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3506 3563
imp 3564 89
imp 3502 3565
imp 3566 89
= 169 3338
imp 3568 89
all 3569
imp 3570 89
imp 3571 2975
all 3572
all 3573
s 3279
* 3575 5
s 3576
= 737 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 112
= 17 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
imp 3590 89
imp 3574 3591
imp 3592 89
imp 3593 89
imp 254 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 108
imp 3567 3603
all 3604
+ 3467 1
= 3606 112
imp 3607 89
all 3608
imp 3609 89
imp 3610 1561
= 113 3328
imp 3612 89
all 3613
imp 3614 89
= 1871 3338
* 238 1248
= 169 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 924
all 3622
all 3623
s 3401
* 3625 5
s 3626
= 1002 3627
imp 3628 89
all 3629
imp 3630 89
* 1 3627
+ 3632 274
= 17 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3631 3638
imp 3639 89
imp 3640 89
imp 3624 3641
imp 3642 89
imp 3643 89
imp 254 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 1923
imp 3653 89
imp 3654 89
imp 3616 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3615 3669
imp 3670 89
imp 3611 3671
imp 3672 89
= 169 3409
imp 3674 89
all 3675
imp 3676 89
imp 3677 2975
all 3678
all 3679
s 3459
* 3681 5
s 3682
= 737 3683
imp 3684 89
all 3685
imp 3686 89
* 1 3683
+ 3688 112
= 17 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3687 3694
imp 3695 89
imp 3696 89
imp 3680 3697
imp 3698 89
imp 3699 89
imp 254 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 108
imp 3673 3709
all 3710
all 3711
* 238 17
hyp
spec 3159 3713 3714
spec 3712 17 3715
spec 3605 5 3716
spec 3496 1 3717
mp 3387 3718 3714
s 3250
* 5 3720
s 3721
+ 3722 1
= 3723 280
imp 3724 89
all 3725
imp 3726 89
+ 285 3721
= 127 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3727 3733
imp 3734 89
imp 273 3735
imp 1472 3736
all 3737
all 3738
imp 3739 1491
imp 3740 89
imp 3741 89
imp 254 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 1069 3736
all 3751
all 3752
imp 3753 1088
imp 3754 89
imp 3755 89
imp 254 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 3494
imp 755 3736
all 3766
all 3767
imp 3768 849
imp 3769 89
imp 3770 89
imp 254 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
= 169 3328
imp 3780 89
all 3781
imp 3782 89
imp 3783 2975
all 3784
all 3785
* 3389 5
s 3787
= 737 3788
imp 3789 89
all 3790
imp 3791 89
* 1 3788
+ 3793 112
= 17 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3792 3799
imp 3800 89
imp 3801 89
imp 3786 3802
imp 3803 89
imp 3804 89
imp 254 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3779 3813
all 3814
imp 3243 2975
all 3816
all 3817
s 3720
+ 3819 1
= 3820 3252
imp 3821 89
all 3822
imp 3823 89
+ 3257 3720
= 17 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3824 3830
imp 3831 89
imp 3832 89
imp 3818 3833
imp 3834 89
imp 3835 89
imp 254 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
= 737 3252
imp 3845 89
all 3846
imp 3847 89
+ 3257 112
= 17 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3848 3854
imp 3855 89
imp 3856 89
imp 3818 3857
imp 3858 89
imp 3859 89
imp 254 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 860 3813
all 3869
all 3870
imp 3868 3871
imp 755 2975
all 3873
all 3874
imp 3875 849
imp 3876 89
imp 3877 89
imp 254 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3165 2975
all 3887
all 3888
imp 3889 3186
imp 3890 89
imp 3891 89
imp 254 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 860 3900
all 3901
all 3902
imp 3886 3903
all 3904
spec 3203 238 3714
spec 3905 238 3906
spec 3872 3720 3907
* 238 238
= 3909 1
+ 51 51
+ 51 3911
+ 51 3912
= 1 3720
= 3720 1
+ 3912 51
= 3916 1
+ 3911 51
+ 51 3918
= 3919 231
+ 3911 1
+ 51 231
= 3921 3922
+ 51 5
+ 3924 1
+ 51 8
= 3925 3926
all 3927
spec 23 51 3714
spec 3928 51 3929
spec 3923 51 3930
refl 3919
law 3932
subst 3920 3918 3912 3931 3933
+ 3912 1
+ 51 3921
= 3935 3936
spec 3928 3911 3929
spec 3937 51 3938
subst 3917 3919 3913 3934 3939
s 3912
= 1 3916
+ 3912 0
s 3943
= 3944 193
add0 3912
law 3946
refl 3944
law 3948
subst 3945 3943 3912 3947 3949
addS 3912 0
law 3951
subst 3917 3944 3941 3950 3952
refl 3916
law 3954
subst 3942 3916 3941 3953 3955
= 3720 193
= 3250 1
s 3911
= 1 3918
= 3918 1
+ 3911 0
s 3962
= 3963 193
add0 3911
law 3965
refl 3963
law 3967
subst 3964 3962 3911 3966 3968
addS 3911 0
law 3970
subst 3961 3963 3959 3969 3971
refl 3918
law 3973
subst 3960 3918 3959 3972 3974
= 3250 193
= 1 3911
= 3911 1
+ 51 0
s 3979
= 3980 193
add0 51
law 3982
refl 3980
law 3984
subst 3981 3979 51 3983 3985
addS 51 0
law 3987
subst 3978 3980 238 3986 3988
refl 3911
law 3990
subst 3977 3911 238 3989 3991
refl 3250
law 3993
subst 3976 238 3911 3992 3994
subst 3958 3959 3918 3975 3995
subst 3958 3918 3912 3931 3996
refl 3720
law 3998
subst 3957 3250 3912 3997 3999
subst 3915 3941 3916 3956 4000
subst 3915 3916 3913 3940 4001
subst 3914 3720 3913 4002 3999
* 3911 3911
= 4004 1
+ 3911 3911
spec 3923 3911 3930
* 51 3911
+ 4008 4008
= 4009 1
+ 3911 4008
= 4011 3921
= 4008 1
* 51 51
+ 4014 4014
= 4015 1
+ 51 4014
= 4017 231
spec 56 51 3714
refl 4017
law 4020
subst 4018 4014 51 4019 4021
+ 1 4014
= 4015 4023
refl 4015
law 4025
subst 4024 4014 51 4019 4026
subst 4016 4017 3911 4022 4027
* 51 231
+ 4014 55
= 4029 4030
* 51 8
+ 240 55
= 4032 4033
all 4034
spec 74 51 3714
spec 4035 51 4036
spec 4031 51 4037
subst 4013 4015 3911 4028 4038
refl 4011
law 4040
subst 4012 4008 3911 4039 4041
+ 1 4008
= 4009 4043
refl 4009
law 4045
subst 4044 4008 3911 4039 4046
subst 4010 4011 4006 4042 4047
* 3911 1
+ 55 55
= 4049 4050
* 3924 1
+ 55 59
= 4052 4053
all 4054
spec 80 51 3714
spec 4055 51 4056
spec 4051 3911 4057
subst 4005 4009 4006 4048 4058
subst 4005 4006 3913 4007 4059
* 3911 238
= 4061 4049
refl 4061
law 4063
subst 4062 238 3911 3992 4064
* 1 238
= 3909 4066
refl 3909
law 4068
subst 4067 238 3911 3992 4069
subst 3910 4061 4004 4065 4070
subst 3910 4004 3913 4060 4071
subst 3910 3913 3720 4003 4072
spec 3277 238 3714
subst 3868 3909 3720 4073 4074
mp 3844 3908 4075
spec 3815 17 4076
spec 3765 1 4077
mp 3750 4078 3714
mp 3315 3719 4079
intro 4080
intro 4081
gen 4082
gen 4083
gen 4084
intro 4085
imp 3208 2421
all 4087
all 4088
imp 4089 3227
imp 4090 89
imp 4091 89
imp 254 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 3243 2421
all 4101
all 4102
* 112 127
s 4104
+ 4105 1
= 4106 3252
imp 4107 89
all 4108
imp 4109 89
+ 3257 4104
= 17 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4110 4116
imp 4117 89
imp 4118 89
imp 4103 4119
imp 4120 89
imp 4121 89
imp 254 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4100 4130
spec 902 1 3714
spec 901 51 4132
spec 4131 1 4133
spec 3238 1 3714
mp 3238 4134 4135
gen 4136
mp 3278 4086 4137
intro 4138
spec 56 1 3714
= 4106 3213
imp 4141 89
all 4142
imp 4143 89
+ 3218 4104
= 17 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4144 4150
imp 4151 89
imp 4152 89
imp 4089 4153
imp 4154 89
imp 4155 89
imp 254 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 2435 4164
spec 901 0 4132
spec 4165 51 4166
spec 309 1 3714
mp 309 4167 4168
subst 4100 55 1 4140 4169
gen 4170
mp 3239 4139 4171
intro 4172
* 762 861
= 169 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 3032
all 4179
all 4180
* 584 633
s 4182
* 4183 5
s 4184
= 737 4185
imp 4186 89
all 4187
imp 4188 89
* 1 4185
+ 4190 112
= 17 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4189 4196
imp 4197 89
imp 4198 89
imp 4181 4199
imp 4200 89
imp 4201 89
imp 254 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 2718 4210
all 4211
imp 3199 4212
all 4213
* 591 0
= 169 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 2734
all 4220
all 4221
* 274 0
s 4223
* 4224 5
s 4225
= 737 4226
imp 4227 89
all 4228
imp 4229 89
* 1 4226
+ 4231 112
= 17 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4230 4237
imp 4238 89
imp 4239 89
imp 4222 4240
imp 4241 89
imp 4242 89
imp 254 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 2435 4251
all 4252
ind 3199
* 762 0
= 169 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 3032
all 4260
all 4261
* 584 0
s 4263
* 4264 5
s 4265
= 737 4266
imp 4267 89
all 4268
imp 4269 89
* 1 4266
+ 4271 112
= 17 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4270 4277
imp 4278 89
imp 4279 89
imp 4262 4280
imp 4281 89
imp 4282 89
imp 254 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
= 1 5
imp 258 845
all 4293
all 4294
imp 4295 1430
imp 4296 89
imp 4297 89
imp 254 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 1442
spec 2437 5 3714
spec 4307 1 4308
mp 2435 4309 3714
refl 1
law 4311
subst 4292 1 51 4310 4312
imp 583 3032
all 4314
all 4315
imp 4316 2877
imp 4317 89
imp 4318 89
imp 254 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
* 17 0
* 112 0
= 1 4329
mul0 17
law 4331
refl 4328
law 4333
subst 4330 4328 0 4332 4334
spec 309 112 3714
subst 4327 0 4328 4335 4336
subst 4291 51 1 4313 4337
intro 4338
gen 4339
mp 4253 4254 4340
imp 3096 1088
imp 4342 89
imp 4343 89
imp 254 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
* 1 127
= 5 4353
imp 4354 89
imp 4352 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 2811 4360
imp 865 3032
all 4362
all 4363
imp 4364 1457
imp 4365 89
imp 4366 89
imp 254 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
* 5 994
s 4376
+ 4377 1
= 4378 280
imp 4379 89
all 4380
imp 4381 89
+ 285 4376
= 127 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 4382 4388
imp 4389 89
imp 273 4390
imp 1472 4391
all 4392
all 4393
imp 4394 1491
imp 4395 89
imp 4396 89
imp 254 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
* 1 274
= 5 4406
imp 4407 89
imp 4405 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4375 4413
all 4414
spec 2759 17 3714
spec 4415 5 4416
spec 4361 1 4417
mp 2718 4418 3714
* 795 1038
= 169 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 4391
all 4425
all 4426
* 591 635
s 4428
* 4429 5
s 4430
= 634 4431
imp 4432 89
all 4433
imp 4434 89
* 1 4431
+ 4436 127
= 17 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4435 4442
imp 4443 89
imp 4444 89
imp 4427 4445
imp 4446 89
imp 4447 89
imp 254 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
* 994 1003
= 169 4457
imp 4458 89
all 4459
imp 4460 89
* 5 1135
s 4462
+ 4463 1
= 4464 280
imp 4465 89
all 4466
imp 4467 89
+ 285 4462
= 127 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4468 4474
imp 4475 89
imp 273 4476
imp 4461 4477
all 4478
all 4479
s 4174
* 4481 5
s 4482
= 737 4483
imp 4484 89
all 4485
imp 4486 89
* 1 4483
+ 4488 112
= 17 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4487 4494
imp 4495 89
imp 4496 89
imp 4480 4497
imp 4498 89
imp 4499 89
imp 254 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
= 1 17
refl 5
law 4510
subst 4509 5 2749 3714 4511
imp 583 4477
all 4513
all 4514
* 127 591
s 4516
+ 4517 1
= 4518 2863
imp 4519 89
all 4520
imp 4521 89
+ 2868 4516
= 17 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4522 4528
imp 4529 89
imp 4530 89
imp 4515 4531
imp 4532 89
imp 4533 89
imp 254 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
+ 146 127
* 127 168
+ 3055 274
= 4545 1
* 17 127
+ 4547 127
* 274 373
= 1 4549
= 4549 1
+ 51 17
* 127 4552
+ 51 112
* 274 4554
= 4555 1
+ 127 4547
+ 1 274
= 2262 4558
spec 15 127 3714
spec 4559 4547 4560
* 127 51
+ 4562 146
* 274 51
+ 4564 3055
= 4565 1
+ 127 146
+ 274 3055
= 4568 2262
* 274 1
= 4570 4406
spec 66 127 3714
spec 4571 17 4572
refl 4567
law 4574
subst 4569 146 4547 4573 4575
+ 1 3055
= 4565 4577
spec 53 127 3714
refl 4563
law 4580
subst 4578 4562 127 4579 4581
subst 4566 4567 4557 4576 4582
* 274 231
+ 4564 4570
= 4584 4585
* 584 8
* 584 5
* 584 1
+ 4588 4589
= 4587 4590
all 4591
spec 74 127 3714
spec 4592 51 4593
spec 4586 17 4594
subst 4556 4563 4557 4583 4595
subst 4556 4557 4548 4561 4596
= 4549 4570
= 373 1
+ 17 51
+ 1 112
= 113 4601
spec 15 17 3714
spec 4602 51 4603
+ 112 51
= 1 4605
= 4605 1
+ 17 0
s 4608
+ 112 0
s 4610
= 4611 193
add0 17
law 4613
refl 4609
law 4615
subst 4612 4608 17 4614 4616
addS 17 0
law 4618
subst 4607 4609 168 4617 4619
refl 4600
law 4621
subst 4606 4600 168 4620 4622
subst 4599 4600 4552 4604 4623
refl 4544
law 4625
subst 4598 168 4552 4624 4626
subst 4551 4553 4548 4597 4627
subst 4550 4544 4548 4628 4626
= 4545 4558
refl 4543
law 4631
subst 4630 146 4547 4573 4632
subst 4546 4548 4544 4629 4633
imp 1034 4391
all 4635
all 4636
= 2256 1040
imp 4638 89
all 4639
imp 4640 89
+ 1045 584
= 17 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4641 4647
imp 4648 89
imp 4649 89
imp 4637 4650
imp 4651 89
imp 4652 89
imp 254 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 998 4477
all 4662
all 4663
= 737 1005
imp 4665 89
all 4666
imp 4667 89
+ 1010 112
= 17 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4668 4674
imp 4675 89
imp 4676 89
imp 4664 4677
imp 4678 89
imp 4679 89
imp 254 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
* 994 762
+ 4689 994
= 169 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 4477
all 4695
all 4696
* 127 112
s 4698
+ 4699 1
+ 3161 762
s 4701
* 4702 5
s 4703
= 4700 4704
imp 4705 89
all 4706
imp 4707 89
* 1 4704
+ 4709 4698
= 17 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 4708 4715
imp 4716 89
imp 4717 89
imp 4697 4718
imp 4719 89
imp 4720 89
imp 254 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4688 4729
* 5 1256
s 4731
+ 4732 1
= 4733 280
imp 4734 89
all 4735
imp 4736 89
+ 285 4731
= 127 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4737 4743
imp 4744 89
imp 273 4745
imp 755 4746
all 4747
all 4748
imp 4749 849
imp 4750 89
imp 4751 89
imp 254 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
* 1135 795
+ 4761 584
= 169 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 4746
all 4767
all 4768
* 795 591
+ 4770 127
s 4771
* 4772 5
s 4773
= 3057 4774
imp 4775 89
all 4776
imp 4777 89
* 1 4774
+ 4779 3055
= 17 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4778 4785
imp 4786 89
imp 4787 89
imp 4769 4788
imp 4789 89
imp 4790 89
imp 254 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4760 4799
all 4800
= 169 4770
imp 4802 89
all 4803
imp 4804 89
imp 4805 4391
all 4806
all 4807
* 591 274
s 4809
* 4810 5
s 4811
= 737 4812
imp 4813 89
all 4814
imp 4815 89
* 1 4812
+ 4817 112
= 17 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4816 4823
imp 4824 89
imp 4825 89
imp 4808 4826
imp 4827 89
imp 4828 89
imp 254 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
= 169 4689
imp 4838 89
all 4839
imp 4840 89
imp 4841 4477
all 4842
all 4843
s 3161
* 4845 5
s 4846
= 737 4847
imp 4848 89
all 4849
imp 4850 89
* 1 4847
+ 4852 112
= 17 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 4851 4858
imp 4859 89
imp 4860 89
imp 4844 4861
imp 4862 89
imp 4863 89
imp 254 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
* 5 1219
s 4873
+ 4874 1
= 4875 280
imp 4876 89
all 4877
imp 4878 89
+ 285 4873
= 127 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4879 4885
imp 4886 89
imp 273 4887
imp 755 4888
all 4889
all 4890
imp 4891 849
imp 4892 89
imp 4893 89
imp 254 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
* 1256 994
+ 4903 584
= 169 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 4888
all 4909
all 4910
+ 4689 127
s 4912
* 4913 5
s 4914
= 3057 4915
imp 4916 89
all 4917
imp 4918 89
* 1 4915
+ 4920 3055
= 17 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4919 4926
imp 4927 89
imp 4928 89
imp 4911 4929
imp 4930 89
imp 4931 89
imp 254 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4902 4940
all 4941
all 4942
imp 4872 4943
* 5 1248
s 4945
+ 4946 1
= 4947 280
imp 4948 89
all 4949
imp 4950 89
+ 285 4945
= 127 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4951 4957
imp 4958 89
imp 273 4959
imp 755 4960
all 4961
all 4962
imp 4963 849
imp 4964 89
imp 4965 89
imp 254 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 3051 4960
all 4975
all 4976
imp 4977 3075
imp 4978 89
imp 4979 89
imp 254 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4974 4988
all 4989
all 4990
imp 4760 4991
all 4992
spec 3092 274 3714
spec 4993 146 4994
spec 4944 1 4995
imp 4352 4872
spec 4997 1 3714
mp 2748 4998 3714
mp 4837 4996 4999
spec 4801 127 5000
spec 4730 112 5001
mp 4661 5002 3714
subst 4542 4543 4544 4634 5003
subst 4508 2749 5 4512 5004
intro 5005
mp 2750 3714 3714
intro 5007
intro 5008
mp 2752 3714 5009
intro 5010
dne 5011
mp 2750 5006 5012
intro 5013
mp 2748 3714 3714
intro 5015
intro 5016
mp 2752 3714 5017
intro 5018
dne 5019
mp 2748 5014 5020
intro 5021
mp 2753 5022 3714
mp 4456 3714 5023
intro 5024
gen 5025
mp 2755 4419 5026
intro 5027
dne 5028
intro 5029
gen 5030
intro 5031
gen 5032
mp 4214 4341 5033
intro 5034
gen 5035
gen 5036
gen 5037
mp 3204 4173 5038
intro 5039
= 112 0
imp 5041 89
= 127 193
imp 5043 89
all 5044
spec 236 112 3714
= 0 112
imp 5047 89
= 0 1
imp 5049 89
imp 5050 235
imp 97 5051
spec 210 0 3714
spec 5052 112 5053
spec 97 112 3714
mp 2366 5054 5055
refl 0
law 5057
subst 191 0 112 3714 5058
mp 5041 3714 5059
intro 5060
mp 5048 5056 5061
mp 432 5046 5062
imp 3886 89
all 5064
imp 5065 89
spec 907 238 3714
spec 5066 1 5067
= 2262 17
imp 5069 89
all 5070
imp 5071 89
= 2262 5
imp 5073 89
all 5074
imp 5075 89
imp 108 5076
imp 5072 5077
= 1204 17
imp 5079 89
all 5080
imp 5081 89
= 1204 5
imp 5083 89
all 5084
imp 5085 89
imp 108 5086
imp 5082 5087
all 5088
spec 125 112 3714
spec 5089 1 5090
spec 5078 17 5091
+ 278 1
= 5093 274
imp 5094 89
all 5095
imp 5096 89
imp 5097 5041
= 2262 168
imp 5099 89
all 5100
imp 5101 89
= 2267 635
= 169 1611
imp 5104 89
all 5105
imp 5106 89
imp 5107 924
all 5108
all 5109
s 1003
* 5111 5
s 5112
= 1002 5113
imp 5114 89
all 5115
imp 5116 89
* 1 5113
+ 5118 274
= 17 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5117 5124
imp 5125 89
imp 5126 89
imp 5110 5127
imp 5128 89
imp 5129 89
imp 254 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
* 59 591
= 5139 17
imp 5140 89
imp 1099 5141
imp 5142 89
imp 5143 89
imp 2316 5144
imp 5145 89
imp 5146 89
imp 5138 5147
imp 5148 89
imp 5149 89
imp 5103 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5102 5164
imp 5165 89
imp 5098 5166
imp 5167 89
s 373
+ 5169 1
= 5170 584
imp 5171 89
all 5172
imp 5173 89
imp 5174 1202
= 1204 373
imp 5176 89
all 5177
imp 5178 89
= 1209 861
= 1002 2023
imp 5181 89
all 5182
imp 5183 89
+ 2028 274
= 17 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5184 5190
imp 5191 89
imp 5192 89
imp 2020 5193
imp 5194 89
imp 5195 89
imp 254 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 1293
imp 5205 89
imp 5206 89
imp 5180 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5179 5221
imp 5222 89
imp 5175 5223
imp 5224 89
imp 1472 2975
all 5226
all 5227
imp 5228 1491
imp 5229 89
imp 5230 89
imp 254 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 5076
imp 5225 5240
= 2073 591
imp 5242 89
all 5243
imp 5244 89
imp 5245 1561
+ 591 1
= 5247 633
imp 5248 89
all 5249
imp 5250 89
+ 994 112
= 5252 1038
= 634 1222
imp 5254 89
all 5255
imp 5256 89
+ 1227 127
= 17 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
imp 5265 89
imp 1218 5266
imp 5267 89
imp 5268 89
imp 254 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 1644
imp 5278 89
imp 5279 89
imp 2107 5280
imp 5281 89
imp 5282 89
imp 5253 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5251 5297
imp 5298 89
imp 5246 5299
imp 5300 89
imp 5301 2990
all 5302
= 1744 112
imp 5304 89
all 5305
imp 5306 89
imp 5307 1561
= 113 635
imp 5309 89
all 5310
imp 5311 89
= 1871 1003
imp 1785 1923
imp 5314 89
imp 5315 89
imp 5313 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5312 5330
imp 5331 89
imp 5308 5332
imp 5333 89
imp 1034 2975
all 5335
all 5336
= 737 1040
imp 5338 89
all 5339
imp 5340 89
+ 1045 112
= 17 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5341 5347
imp 5348 89
imp 5349 89
imp 5337 5350
imp 5351 89
imp 5352 89
imp 254 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 108
imp 5334 5362
all 5363
all 5364
spec 2994 5 3714
spec 5365 127 5366
spec 5303 112 5367
spec 5241 1 5368
= 7 584
imp 5370 89
all 5371
imp 5372 89
imp 5373 1202
= 1209 127
imp 1358 1293
imp 5376 89
imp 5377 89
imp 5375 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5086 5392
imp 5393 89
imp 5374 5394
imp 5395 89
subst 5396 274 6 3714 3714
mp 5168 5369 5397
mp 3886 5398 3714
mp 707 5092 5399
= 25 168
imp 5401 89
all 5402
imp 5403 89
imp 186 108
imp 5404 5405
spec 125 1 3714
spec 124 193 5407
spec 5406 17 5408
spec 102 1 3714
mp 102 5409 5410
imp 998 2975
all 5412
all 5413
imp 5414 1019
imp 5415 89
imp 5416 89
imp 254 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
= 239 238
imp 5426 89
all 5427
imp 5428 89
= 737 591
imp 5430 89
all 5431
imp 5432 89
imp 5228 1526
imp 5434 89
imp 5435 89
imp 254 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 1139 2975
all 5445
all 5446
= 737 1145
imp 5448 89
all 5449
imp 5450 89
+ 1150 112
= 17 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5451 5457
imp 5458 89
imp 5459 89
imp 5447 5460
imp 5461 89
imp 5462 89
imp 254 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 186
imp 5444 5472
imp 5433 5473
imp 5429 5474
= 634 762
imp 5476 89
all 5477
imp 5478 89
imp 2978 2155
imp 5480 89
imp 5481 89
imp 254 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 1607 2975
all 5491
all 5492
= 737 1613
imp 5494 89
all 5495
imp 5496 89
+ 1618 112
= 17 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5497 5503
imp 5504 89
imp 5505 89
imp 5493 5506
imp 5507 89
imp 5508 89
imp 254 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 186
imp 5490 5518
imp 5479 5519
imp 5429 5520
all 5521
= 1002 112
imp 5523 89
all 5524
imp 5525 89
imp 5337 1054
imp 5527 89
imp 5528 89
imp 254 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5239 186
imp 5537 5538
imp 5526 5539
imp 5429 5540
all 5541
all 5542
imp 5490 5538
imp 1865 5544
imp 5429 5545
all 5546
all 5547
all 5548
spec 3154 238 3714
spec 5549 5 5550
spec 5543 274 5551
spec 5522 1 5552
spec 5475 17 5553
spec 92 238 3714
mp 5429 5554 5555
= 737 5
imp 5557 89
all 5558
imp 5559 89
= 1 584
refl 274
law 5562
subst 5561 274 6 3714 5563
spec 92 6 3714
subst 5560 6 274 5564 5565
mp 755 5556 5566
mp 3886 5567 3714
mp 5425 5568 3714
mp 495 5411 5569
mp 354 5400 5570
mp 132 3714 5571
intro 5572
gen 5573
mp 5065 5068 5574
intro 5575
dne 5576
mp 117 3714 5577
intro 5578
gen 5579
mp 5045 5063 5580
intro 5581
dne 5582
mp 108 3714 5583
intro 5584
imp 2480 89
imp 565 1561
= 113 0
imp 5588 89
all 5589
imp 5590 89
= 1871 0
= 1002 241
imp 5593 89
all 5594
imp 5595 89
+ 246 274
= 17 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5596 5602
imp 5603 89
imp 5604 89
imp 927 5605
imp 5606 89
imp 5607 89
imp 254 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 1923
imp 5617 89
imp 5618 89
imp 5592 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5591 5633
imp 5634 89
imp 5587 5635
imp 5636 89
imp 432 191
= 128 0
imp 5639 89
all 5640
imp 5641 89
= 1567 0
imp 5616 2170
imp 5644 89
imp 5645 89
imp 5643 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5642 5660
imp 5661 89
imp 5638 5662
imp 5663 89
imp 5664 191
imp 432 5665
imp 319 191
= 25 0
imp 5668 89
all 5669
imp 5670 89
= 1133 0
imp 5616 1835
imp 5673 89
imp 5674 89
imp 5672 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5671 5689
imp 5690 89
imp 5667 5691
imp 5692 89
imp 5693 191
imp 319 5694
all 5695
spec 1860 0 3714
spec 5696 17 5697
spec 5666 5 5698
= 0 17
imp 5700 89
= 2 112
imp 5702 89
all 5703
imp 5704 89
spec 5052 17 5053
spec 97 17 3714
mp 5705 5706 5707
subst 191 0 17 3714 5058
mp 2480 3714 5709
intro 5710
mp 5701 5708 5711
mp 565 5699 5712
= 7 127
imp 5714 89
all 5715
imp 5716 89
imp 5717 2480
= 1567 127
imp 1358 2490
imp 5720 89
imp 5721 89
imp 5719 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 707 5736
imp 5737 89
imp 5718 5738
imp 5739 89
subst 5740 112 0 3714 3714
mp 5637 5713 5741
subst 4509 5 0 5742 4511
spec 97 1 3714
subst 204 0 5 5743 5744
mp 108 3714 5745
intro 5746
= 231 0
imp 5748 89
all 5749
imp 5750 89
imp 5751 1331
= 2 0
imp 5753 89
all 5754
imp 5755 89
= 1333 0
imp 5616 1391
imp 5758 89
imp 5759 89
imp 5757 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5756 5774
imp 5775 89
imp 5752 5776
imp 5777 89
imp 5751 1561
imp 1382 1644
imp 5780 89
imp 5781 89
imp 5616 5782
imp 5783 89
imp 5784 89
imp 5757 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5756 5799
imp 5800 89
imp 5779 5801
imp 5802 89
imp 5751 2480
imp 1382 2487
imp 5805 89
imp 5806 89
imp 5616 5807
imp 5808 89
imp 5809 89
imp 5757 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5756 5824
imp 5825 89
imp 5804 5826
imp 5827 89
imp 5751 191
imp 5616 2370
imp 5830 89
imp 5831 89
imp 5757 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5756 5846
imp 5847 89
imp 5829 5848
imp 5849 89
= 17 1
imp 5850 5851
imp 5828 5852
imp 5850 104
imp 5803 5854
all 5855
imp 565 191
imp 5616 1948
imp 5858 89
imp 5859 89
imp 5592 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5591 5874
imp 5875 89
imp 5857 5876
imp 5877 89
imp 5878 104
imp 5637 5879
all 5880
all 5881
spec 1974 0 3714
spec 5882 0 5883
spec 5856 5 5884
spec 5853 51 5885
imp 235 2480
imp 216 89
all 5888
imp 5889 89
= 992 0
imp 1065 2487
imp 5892 89
imp 5893 89
imp 5616 5894
imp 5895 89
imp 5896 89
imp 5891 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5890 5911
imp 5912 89
imp 5887 5913
imp 5914 89
subst 5915 17 0 3714 5741
mp 5803 5886 5916
spec 1412 0 3714
mp 5778 5917 5918
subst 4509 5 51 5919 4511
imp 258 2975
all 5921
all 5922
imp 5923 1430
imp 5924 89
imp 5925 89
imp 254 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 1442
spec 2437 238 3714
spec 5935 1 5936
imp 583 2975
all 5938
all 5939
= 634 2863
imp 5941 89
all 5942
imp 5943 89
+ 2868 127
= 17 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5944 5950
imp 5951 89
imp 5952 89
imp 5940 5953
imp 5954 89
imp 5955 89
imp 254 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
subst 5964 112 0 3714 3714
mp 5934 5937 5965
subst 4292 1 51 5966 4312
spec 92 51 3714
subst 235 51 1 5967 5968
subst 204 51 5 5920 5969
mp 108 3714 5970
intro 5971
mp 5586 5747 5972
intro 5973
dne 5974
mp 108 3714 5975
intro 5976
mp 5042 5585 5977
intro 5978
dne 5979
intro 5980
intro 5981
gen 5982
gen 5983
gen 5984
gen 5985
mp 3160 5040 5986
intro 5987
* 17 274
+ 5989 1
= 5990 5
imp 5991 89
all 5992
imp 5993 89
= 169 5989
imp 5995 89
all 5996
imp 5997 89
* 112 584
= 737 5999
imp 6000 89
all 6001
imp 6002 89
+ 5999 1
= 6004 5
imp 6005 89
all 6006
imp 6007 89
imp 6008 5560
imp 6003 6009
= 634 17
imp 6011 89
all 6012
imp 6013 89
= 634 5
imp 6015 89
all 6016
imp 6017 89
imp 108 6018
imp 6014 6019
all 6020
* 5 127
spec 125 6 3714
spec 6021 6022 6023
spec 6010 1 6024
* 51 17
s 6026
+ 6027 1
= 6028 5989
imp 6029 89
all 6030
imp 6031 89
= 169 6027
imp 6033 89
all 6034
imp 6035 89
* 51 112
s 6037
= 737 6038
imp 6039 89
all 6040
imp 6041 89
+ 6038 1
= 6043 5
imp 6044 89
all 6045
imp 6046 89
imp 6047 5560
imp 6042 6048
spec 6021 241 6023
spec 6049 6022 6050
= 6 241
= 168 1
imp 6053 5560
spec 110 6 3714
spec 6054 241 6055
= 1 6027
= 6027 1
+ 5 51
= 25 42
spec 15 5 3714
spec 6060 51 6061
= 1 4600
= 4600 1
+ 5 0
s 6065
= 4609 193
add0 5
law 6068
refl 6066
law 6070
subst 6067 6065 5 6069 6071
addS 5 0
law 6073
subst 6064 6066 6 6072 6074
refl 6059
law 6076
subst 6063 6059 6 6075 6077
= 6027 193
spec 56 5 3714
refl 241
law 6081
subst 6079 240 5 6080 6082
subst 6058 6 6059 6078 6083
subst 6058 6059 3924 6062 6084
subst 6057 241 3924 6085 6082
subst 6053 6059 3924 6062 6078
subst 6053 3924 241 6086 6087
mp 6052 6056 6088
mp 6036 6051 6089
* 274 17
+ 6091 1
= 6092 5989
imp 6093 89
all 6094
imp 6095 89
= 6028 6091
imp 6097 89
all 6098
imp 6099 89
* 584 112
= 6043 6101
imp 6102 89
all 6103
imp 6104 89
+ 6101 1
= 6106 5
imp 6107 89
all 6108
imp 6109 89
imp 6110 6047
imp 6105 6111
* 51 127
s 6113
+ 6114 1
= 6115 17
imp 6116 89
all 6117
imp 6118 89
= 6115 5
imp 6120 89
all 6121
imp 6122 89
imp 108 6123
imp 6119 6124
all 6125
* 127 5
spec 125 241 3714
spec 6126 6127 6128
spec 6112 6022 6129
= 25 17
imp 6131 89
all 6132
imp 6133 89
= 239 584
imp 6135 89
all 6136
imp 6137 89
= 6043 4588
imp 6139 89
all 6140
imp 6141 89
imp 121 6142
imp 565 6143
imp 6138 6144
= 239 591
imp 6146 89
all 6147
imp 6148 89
* 591 5
= 6028 6150
imp 6151 89
all 6152
imp 6153 89
imp 108 6154
imp 319 6155
imp 6149 6156
all 6157
= 239 112
imp 6159 89
all 6160
imp 6161 89
= 6028 148
imp 6163 89
all 6164
imp 6165 89
imp 108 6166
imp 319 6167
imp 6162 6168
all 6169
all 6170
spec 3007 51 3714
spec 6171 127 6172
spec 6158 5 6173
spec 6145 5 6174
mp 3146 6175 3714
imp 4637 5350
imp 6177 89
imp 6178 89
imp 254 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 235
imp 755 4477
all 6189
all 6190
imp 6191 849
imp 6192 89
imp 6193 89
imp 254 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 235
all 6203
spec 2927 127 3714
= 231 238
imp 6206 89
all 6207
imp 6208 89
= 239 5
imp 6210 89
all 6211
imp 6212 89
imp 6213 235
imp 6209 6214
imp 108 235
imp 319 6216
all 6217
spec 125 51 3714
spec 6218 238 6219
spec 6215 127 6220
spec 102 51 3714
mp 6209 6221 6222
mp 3146 6223 3714
mp 3133 6205 6224
spec 6204 112 6225
spec 6188 5 6226
mp 3107 6227 3714
mp 319 6176 6228
spec 92 5 3714
mp 6134 6229 6230
mp 6100 6130 6231
= 6127 6022
= 6091 1
imp 6234 6110
spec 110 6127 3714
spec 6235 6022 6236
spec 4571 5 4572
mp 6233 6237 6238
mp 6096 6232 6239
mp 6032 6090 6240
mp 5998 6025 6241
= 169 1003
imp 6243 89
all 6244
imp 6245 89
imp 6246 3032
all 6247
all 6248
s 861
* 6250 5
s 6251
= 4518 6252
imp 6253 89
all 6254
imp 6255 89
* 1 6252
+ 6257 4516
= 17 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 6256 6263
imp 6264 89
imp 6265 89
imp 6249 6266
imp 6267 89
imp 6268 89
imp 254 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
= 231 584
imp 6278 89
all 6279
imp 6280 89
= 169 1143
imp 6282 89
all 6283
imp 6284 89
imp 6285 4391
all 6286
all 6287
* 274 762
s 6289
+ 6290 1
s 1038
* 6292 5
s 6293
= 6291 6294
imp 6295 89
all 6296
imp 6297 89
* 1 6294
+ 6299 6289
= 17 6300
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 6298 6305
imp 6306 89
imp 6307 89
imp 6288 6308
imp 6309 89
imp 6310 89
imp 254 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 1069 4391
all 6320
all 6321
imp 6322 1088
imp 6323 89
imp 6324 89
imp 254 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 6008
imp 6319 6334
imp 1560 6335
imp 6281 6336
= 231 591
imp 6338 89
all 6339
imp 6340 89
imp 5107 4477
all 6342
all 6343
= 634 5113
imp 6345 89
all 6346
imp 6347 89
+ 5118 127
= 17 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6348 6354
imp 6355 89
imp 6356 89
imp 6344 6357
imp 6358 89
imp 6359 89
imp 254 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 1034 4477
all 6369
all 6370
imp 6371 5350
imp 6372 89
imp 6373 89
imp 254 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 108
imp 6368 6383
imp 2260 6384
imp 6341 6385
all 6386
= 231 762
imp 6388 89
all 6389
imp 6390 89
= 1197 112
imp 6392 89
all 6393
imp 6394 89
imp 2017 4746
all 6396
all 6397
imp 6398 2037
imp 6399 89
imp 6400 89
imp 254 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 1472 4746
all 6410
all 6411
imp 6412 1491
imp 6413 89
imp 6414 89
imp 254 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 108
imp 6409 6424
imp 6395 6425
imp 6391 6426
all 6427
all 6428
= 231 795
imp 6430 89
all 6431
imp 6432 89
imp 1069 4888
all 6434
all 6435
imp 6436 2155
imp 6437 89
imp 6438 89
imp 254 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 1472 4888
all 6448
all 6449
imp 6450 1491
imp 6451 89
imp 6452 89
imp 254 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 108
imp 6447 6462
imp 132 6463
imp 6433 6464
all 6465
all 6466
all 6467
spec 3141 127 3714
spec 6468 373 6469
spec 6429 17 6470
spec 6387 6022 6471
spec 6337 1 6472
mp 3133 6473 6224
mp 1865 6474 3714
* 112 762
s 6476
+ 6477 1
= 6478 6294
imp 6479 89
all 6480
imp 6481 89
+ 6299 6476
= 17 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6482 6488
imp 6489 89
imp 6490 89
imp 6288 6491
imp 6492 89
imp 6493 89
imp 254 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6187 6502
imp 865 4477
all 6504
all 6505
* 112 795
s 6507
+ 6508 1
= 6509 874
imp 6510 89
all 6511
imp 6512 89
+ 879 6507
= 17 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6513 6519
imp 6520 89
imp 6521 89
imp 6506 6522
imp 6523 89
imp 6524 89
imp 254 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6202 6533
all 6534
spec 902 127 3714
spec 6535 112 6536
spec 6503 5 6537
mp 3107 6538 3714
mp 6277 6475 6539
mp 3121 6540 3714
mp 5994 6242 6541
intro 6542
intro 6543
intro 6544
intro 6545
gen 6546
gen 6547
gen 6548
gen 6549
gen 6550
mp 3155 5988 6551
intro 6552
= 328 5
imp 6554 89
all 6555
imp 6556 89
imp 192 121
imp 6557 6558
spec 3015 5 3714
spec 6559 1 6560
imp 4637 1347
imp 6562 89
imp 6563 89
imp 254 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6333 6557
imp 6572 6573
imp 2541 6574
= 1204 274
imp 6576 89
all 6577
imp 6578 89
imp 4664 1183
imp 6580 89
imp 6581 89
imp 254 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6382 3012
imp 6590 6591
imp 6579 6592
all 6593
= 5247 112
imp 6595 89
all 6596
imp 6597 89
imp 1139 4746
all 6599
all 6600
imp 6601 1909
imp 6602 89
imp 6603 89
imp 254 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6423 3012
imp 6612 6613
imp 6598 6614
all 6615
all 6616
imp 6461 3012
imp 6447 6618
imp 132 6619
all 6620
all 6621
all 6622
spec 3128 127 3714
spec 6623 112 6624
spec 6617 17 6625
spec 6594 5 6626
spec 6575 1 6627
mp 132 6628 3714
mp 3107 6629 3714
mp 3121 6630 3714
mp 3012 6561 6631
imp 235 5050
spec 189 0 3714
spec 6633 1 6634
imp 6333 235
mp 3133 6205 3714
spec 6204 17 6637
spec 6636 1 6638
mp 3121 6639 3714
mp 235 6635 6640
subst 4292 1 0 3714 4312
mp 5049 6641 6642
intro 6643
mp 192 6632 6644
intro 6645
intro 6646
intro 6647
intro 6648
gen 6649
gen 6650
gen 6651
gen 6652
gen 6653
mp 3142 6553 6654
intro 6655
imp 6202 89
all 6657
imp 4760 89
all 6659
imp 6660 89
spec 907 274 3714
spec 6661 1 6662
* 127 1
= 6664 112
imp 6665 89
all 6666
imp 6667 89
= 4570 5
imp 6669 89
all 6670
imp 6671 89
imp 6371 1347
imp 6673 89
imp 6674 89
imp 254 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
s 6101
+ 6684 1
= 6685 1040
imp 6686 89
all 6687
imp 6688 89
+ 1045 6101
= 17 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6689 6695
imp 6696 89
imp 6697 89
imp 6371 6698
imp 6699 89
imp 6700 89
imp 254 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 998 4746
all 6710
all 6711
* 591 127
s 6713
+ 6714 1
= 6715 1005
imp 6716 89
all 6717
imp 6718 89
+ 1010 6713
= 17 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6719 6725
imp 6726 89
imp 6727 89
imp 6712 6728
imp 6729 89
imp 6730 89
imp 254 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6712 4677
imp 6740 89
imp 6741 89
imp 254 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
= 6127 1
imp 6750 6751
imp 6739 6752
imp 1139 4888
all 6754
all 6755
imp 6756 1909
imp 6757 89
imp 6758 89
imp 254 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6756 5460
imp 6768 89
imp 6769 89
imp 254 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 104
imp 6767 6779
all 6780
imp 1472 4960
all 6782
all 6783
imp 6784 1526
imp 6785 89
imp 6786 89
imp 254 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6784 1491
imp 6796 89
imp 6797 89
imp 254 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 104
imp 6795 6807
all 6808
all 6809
spec 2776 584 3714
spec 6810 127 6811
spec 6781 328 6812
spec 6753 17 6813
imp 583 4746
all 6815
all 6816
= 6715 2863
imp 6818 89
all 6819
imp 6820 89
+ 2868 6713
= 17 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6821 6827
imp 6828 89
imp 6829 89
imp 6817 6830
imp 6831 89
imp 6832 89
imp 254 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
+ 1135 591
= 169 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 4746
all 6847
all 6848
* 591 112
s 6850
+ 6851 1
+ 795 274
s 6853
* 6854 5
s 6855
= 6852 6856
imp 6857 89
all 6858
imp 6859 89
* 1 6856
+ 6861 6850
= 17 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6860 6867
imp 6868 89
imp 6869 89
imp 6849 6870
imp 6871 89
imp 6872 89
imp 254 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6423 6881
+ 1256 584
= 169 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 4888
all 6888
all 6889
* 762 112
s 6891
+ 6892 1
+ 994 127
s 6894
* 6895 5
s 6896
= 6893 6897
imp 6898 89
all 6899
imp 6900 89
* 1 6897
+ 6902 6891
= 17 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6901 6908
imp 6909 89
imp 6910 89
imp 6890 6911
imp 6912 89
imp 6913 89
imp 254 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 4902 6922
all 6923
= 2256 1005
imp 6925 89
all 6926
imp 6927 89
+ 1010 584
= 17 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6928 6934
imp 6935 89
imp 6936 89
imp 4664 6937
imp 6938 89
imp 6939 89
imp 254 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6601 5460
imp 6949 89
imp 6950 89
imp 254 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
+ 1219 584
= 169 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 4960
all 6965
all 6966
+ 1135 127
s 6968
* 6969 5
s 6970
= 3057 6971
imp 6972 89
all 6973
imp 6974 89
* 1 6971
+ 6976 3055
= 17 6977
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6975 6982
imp 6983 89
imp 6984 89
imp 6967 6985
imp 6986 89
imp 6987 89
imp 254 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 4974 6996
all 6997
all 6998
imp 6959 6999
* 5 1211
s 7001
+ 7002 1
= 7003 280
imp 7004 89
all 7005
imp 7006 89
+ 285 7001
= 127 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7007 7013
imp 7014 89
imp 273 7015
imp 755 7016
all 7017
all 7018
imp 7019 849
imp 7020 89
imp 7021 89
imp 254 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 3051 7016
all 7031
all 7032
imp 7033 3075
imp 7034 89
imp 7035 89
imp 254 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7030 7044
all 7045
all 7046
imp 4902 7047
all 7048
spec 3092 584 3714
spec 7049 274 7050
spec 7000 112 7051
mp 6948 7052 3714
spec 6924 5 7053
spec 6882 1 7054
mp 6202 7055 3714
subst 6841 547 127 3714 7056
mp 6709 6814 7057
mp 6683 7058 3714
= 328 328
= 6664 6127
imp 7061 89
spec 7062 1 3714
refl 328
law 7064
mp 7060 7063 7065
intro 7066
subst 6672 328 17 7059 7067
mp 6668 3714 7068
intro 7069
gen 7070
mp 6658 6663 7071
intro 7072
dne 7073
mp 332 3714 7074
intro 7075
gen 7076
mp 131 3714 7077
intro 7078
dne 7079
intro 7080
intro 7081
intro 7082
gen 7083
gen 7084
gen 7085
gen 7086
gen 7087
mp 3129 6656 7088
intro 7089
+ 762 861
= 169 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 3032
all 7096
all 7097
+ 584 633
s 7099
* 7100 5
s 7101
= 3057 7102
imp 7103 89
all 7104
imp 7105 89
* 1 7102
+ 7107 3055
= 17 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7106 7113
imp 7114 89
imp 7115 89
imp 7098 7116
imp 7117 89
imp 7118 89
imp 254 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 4375 7127
all 7128
imp 3088 7129
all 7130
imp 258 2734
all 7132
all 7133
imp 7134 1430
imp 7135 89
imp 7136 89
imp 254 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
+ 591 0
= 169 7146
imp 7147 89
all 7148
imp 7149 89
imp 7150 2734
all 7151
all 7152
+ 274 0
s 7154
* 7155 5
s 7156
= 4700 7157
imp 7158 89
all 7159
imp 7160 89
* 1 7157
+ 7162 4698
= 17 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7161 7168
imp 7169 89
imp 7170 89
imp 7153 7171
imp 7172 89
imp 7173 89
imp 254 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7145 7182
all 7183
ind 3088
+ 762 0
= 169 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 3032
all 7191
all 7192
+ 584 0
s 7194
* 7195 5
s 7196
= 737 7197
imp 7198 89
all 7199
imp 7200 89
* 1 7197
+ 7202 112
= 17 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7201 7208
imp 7209 89
imp 7210 89
imp 7193 7211
imp 7212 89
imp 7213 89
imp 254 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
= 1 69
= 70 17
imp 258 3032
all 7225
all 7226
imp 7227 1430
imp 7228 89
imp 7229 89
imp 254 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 1442
spec 2437 112 3714
spec 7239 1 7240
mp 7145 7241 3714
subst 4292 1 51 7242 4312
spec 53 5 3714
subst 7224 51 1 7243 7244
refl 59
law 7246
subst 7223 59 5 7245 7247
= 1002 2863
imp 7249 89
all 7250
imp 7251 89
+ 2868 274
= 17 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7252 7258
imp 7259 89
imp 7260 89
imp 4316 7261
imp 7262 89
imp 7263 89
imp 254 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
= 1 4610
refl 4608
law 7274
subst 7273 4608 17 4614 7275
subst 7272 17 4608 7276 3714
subst 7222 5 59 7248 7277
intro 7278
gen 7279
mp 7184 7185 7280
imp 2781 4391
all 7282
all 7283
imp 7284 2800
imp 7285 89
imp 7286 89
imp 254 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 1069 4477
all 7296
all 7297
imp 7298 1088
imp 7299 89
imp 7300 89
imp 254 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
* 1 584
= 5 7310
imp 7311 89
imp 7309 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7295 7317
imp 6506 1457
imp 7319 89
imp 7320 89
imp 254 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
* 1 591
= 5 7330
imp 7331 89
imp 6423 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7329 7337
all 7338
spec 2759 127 3714
spec 7339 5 7340
spec 7318 1 7341
mp 4375 7342 3714
+ 795 1038
= 169 7344
imp 7345 89
all 7346
imp 7347 89
imp 7348 4391
all 7349
all 7350
+ 3170 1
+ 591 635
s 7353
* 7354 5
s 7355
= 7352 7356
imp 7357 89
all 7358
imp 7359 89
* 1 7356
+ 7361 3169
= 17 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7360 7367
imp 7368 89
imp 7369 89
imp 7351 7370
imp 7371 89
imp 7372 89
imp 254 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
+ 994 1003
= 169 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 4477
all 7387
all 7388
s 7091
* 7390 5
s 7391
= 737 7392
imp 7393 89
all 7394
imp 7395 89
* 1 7392
+ 7397 112
= 17 7398
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 7396 7403
imp 7404 89
imp 7405 89
imp 7389 7406
imp 7407 89
imp 7408 89
imp 254 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
* 328 274
* 6127 584
= 7419 1
* 112 4406
* 127 2406
= 7422 6664
subst 4509 5 4406 3714 4511
refl 7421
law 7425
subst 7423 4406 5 7424 7426
* 1 869
= 1 7422
= 7422 1
* 2749 274
* 6022 1
* 5 6664
= 7432 7433
spec 86 1 3714
spec 85 112 7435
spec 7434 274 7436
= 7419 7310
= 6664 4353
spec 66 112 3714
spec 7439 1 7440
refl 7418
law 7442
subst 7438 328 2749 7441 7443
= 1 7419
* 6127 1
* 127 59
= 7446 7447
* 274 5
* 7449 1
* 274 59
= 7450 7451
all 7452
spec 86 112 3714
spec 7453 1 7454
spec 7448 274 7455
subst 7445 7418 7421 7456 7443
subst 7430 7418 7431 7444 7457
subst 7430 7431 7428 7437 7458
subst 7429 7421 7428 7459 7426
subst 7420 7431 7428 7437 7444
subst 7420 7428 7421 7460 7461
subst 7420 7421 148 7427 7462
* 6713 795
s 7464
+ 7465 1
= 7466 2863
imp 7467 89
all 7468
imp 7469 89
+ 2868 7464
= 17 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7470 7476
imp 7477 89
imp 7478 89
imp 4515 7479
imp 7480 89
imp 7481 89
imp 254 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
s 133
+ 127 168
s 1133
= 7493 1
+ 17 127
+ 51 7495
+ 274 373
= 1 7497
= 7497 1
+ 127 4552
+ 274 4554
= 7501 1
+ 51 133
+ 51 1133
= 7504 231
spec 4559 17 4560
refl 7503
law 7507
subst 7505 133 7495 7506 7508
+ 274 231
+ 51 2262
= 7510 7511
+ 584 8
+ 5 1204
= 7513 7514
all 7515
spec 34 127 3714
spec 7516 51 7517
spec 7512 17 7518
subst 7502 7503 7496 7509 7519
= 7497 2262
refl 7492
law 7522
subst 7521 168 4552 4624 7523
subst 7499 7500 7496 7520 7524
subst 7498 7492 7496 7525 7523
+ 7495 51
+ 112 274
+ 7528 51
= 7529 1
+ 51 127
+ 17 7531
+ 112 231
+ 51 113
= 7533 7534
+ 127 8
+ 5 128
= 7536 7537
all 7538
spec 34 17 3714
spec 7539 51 7540
spec 7535 127 7541
+ 127 51
+ 17 7543
+ 274 51
+ 112 7545
= 7546 113
spec 4559 51 4560
refl 7544
law 7549
subst 7547 7543 7531 7548 7550
+ 7528 1
+ 112 2262
= 7552 7553
+ 127 5
+ 7555 1
= 7556 7536
all 7557
spec 23 17 3714
spec 7558 127 7559
spec 7554 51 7560
subst 7530 7544 7532 7551 7561
subst 7530 7532 7496 7542 7562
s 7495
= 1 7529
+ 7495 0
s 7566
+ 7528 0
s 7568
= 7569 193
add0 7495
law 7571
refl 7567
law 7573
subst 7570 7566 7495 7572 7574
addS 7495 0
law 7576
subst 7530 7567 7564 7575 7577
refl 7527
law 7579
subst 7565 7527 7564 7578 7580
= 7493 193
refl 7491
law 7583
subst 7582 133 7495 7506 7584
subst 7494 7564 7527 7581 7585
subst 7494 7527 7496 7563 7586
subst 7494 7496 7492 7526 7587
+ 795 591
= 169 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 4391
all 7594
all 7595
+ 591 274
s 7597
* 7598 5
s 7599
= 6685 7600
imp 7601 89
all 7602
imp 7603 89
* 1 7600
+ 7605 6101
= 17 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7604 7611
imp 7612 89
imp 7613 89
imp 7596 7614
imp 7615 89
imp 7616 89
imp 254 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
+ 994 762
= 169 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 4477
all 7631
all 7632
s 3047
* 7634 5
s 7635
= 737 7636
imp 7637 89
all 7638
imp 7639 89
* 1 7636
+ 7641 112
= 17 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 7640 7647
imp 7648 89
imp 7649 89
imp 7633 7650
imp 7651 89
imp 7652 89
imp 254 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
s 7626
= 169 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 4477
all 7667
all 7668
s 7634
* 7670 5
s 7671
= 6509 7672
imp 7673 89
all 7674
imp 7675 89
* 1 7672
+ 7677 6507
= 17 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7676 7683
imp 7684 89
imp 7685 89
imp 7669 7686
imp 7687 89
imp 7688 89
imp 254 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7661 7697
imp 865 4746
all 7699
all 7700
* 112 994
s 7702
+ 7703 1
= 7704 874
imp 7705 89
all 7706
imp 7707 89
+ 879 7702
= 17 7709
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 7708 7714
imp 7715 89
imp 7716 89
imp 7701 7717
imp 7718 89
imp 7719 89
imp 254 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 4760 7728
all 7729
spec 902 274 3714
spec 7730 133 7731
spec 7698 328 7732
= 6852 7636
imp 7734 89
all 7735
imp 7736 89
+ 7641 6850
= 17 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7737 7743
imp 7744 89
imp 7745 89
imp 7633 7746
imp 7747 89
imp 7748 89
imp 254 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7309 7757
spec 7758 1 3714
mp 4405 7759 3714
mp 7625 7733 7760
subst 7490 7491 7492 7588 7761
subst 7417 7418 148 7463 7762
intro 7763
mp 4407 3714 3714
intro 7765
intro 7766
mp 4409 3714 7767
intro 7768
dne 7769
mp 4407 7764 7770
intro 7771
mp 4405 3714 3714
intro 7773
intro 7774
mp 4409 3714 7775
intro 7776
dne 7777
mp 4405 7772 7778
intro 7779
mp 4410 7780 3714
mp 7381 3714 7781
intro 7782
gen 7783
mp 4412 7343 7784
intro 7785
dne 7786
intro 7787
gen 7788
intro 7789
gen 7790
mp 7131 7281 7791
intro 7792
gen 7793
gen 7794
gen 7795
mp 3093 7090 7796
intro 7797
+ 148 1
= 7799 17
imp 7800 89
all 7801
imp 7802 89
= 113 148
imp 7804 89
all 7805
imp 7806 89
= 128 146
imp 7808 89
all 7809
imp 7810 89
= 147 5
imp 7812 89
all 7813
imp 7814 89
imp 7815 707
imp 7811 7816
all 5078
spec 125 17 3714
spec 7818 70 7819
spec 7817 5 7820
= 128 6127
imp 7822 89
all 7823
imp 7824 89
imp 235 7825
spec 349 17 3714
spec 7826 1 7827
spec 5052 1 5053
mp 97 7829 5744
subst 191 0 1 3714 5058
mp 191 3714 7831
intro 7832
mp 5050 7830 7833
mp 235 7828 7834
mp 7807 7821 7835
= 148 1
imp 7837 7815
spec 110 70 3714
spec 7838 5 7839
mp 3009 7840 3714
mp 7803 7836 7841
intro 7842
= 148 328
refl 70
law 7845
subst 7844 1 0 3714 7846
subst 7837 4328 0 4332 7847
= 1 148
subst 7849 70 5 3714 7846
subst 5851 70 0 7848 7850
mp 1561 3714 7851
intro 7852
mp 192 7843 7853
mp 117 3714 7854
intro 7855
gen 7856
mp 3011 3714 7857
intro 7858
dne 7859
intro 7860
intro 7861
gen 7862
gen 7863
mp 3016 7798 7864
intro 7865
* 633 17
+ 7867 1
= 7868 148
imp 7869 89
all 7870
imp 7871 89
= 2997 7867
imp 7873 89
all 7874
imp 7875 89
* 635 112
= 3057 7877
imp 7878 89
all 7879
imp 7880 89
+ 7877 1
= 7882 5
imp 7883 89
all 7884
imp 7885 89
= 3057 5
imp 7887 89
all 7888
imp 7889 89
imp 7886 7890
imp 7881 7891
= 7352 17
imp 7893 89
all 7894
imp 7895 89
= 7352 5
imp 7897 89
all 7898
imp 7899 89
imp 108 7900
imp 7896 7901
all 7902
s 148
spec 125 7904 3714
spec 7903 2471 7905
spec 7892 70 7906
+ 146 51
+ 7908 1
= 7909 7867
imp 7910 89
all 7911
imp 7912 89
= 2997 7908
imp 7914 89
all 7915
imp 7916 89
+ 3055 51
= 3057 7918
imp 7919 89
all 7920
imp 7921 89
+ 7918 1
= 7923 5
imp 7924 89
all 7925
imp 7926 89
imp 7927 7890
imp 7922 7928
+ 148 51
spec 7903 7930 7905
spec 7929 2471 7931
= 7904 7930
= 2996 1
imp 7934 7890
spec 110 7904 3714
spec 7935 7930 7936
+ 51 2812
= 1 7908
= 7908 1
+ 2812 51
+ 4547 1
+ 1 4547
= 7942 7943
spec 15 2812 3714
spec 7944 51 7945
+ 1 51
= 7908 7947
spec 7439 5 7440
refl 7930
law 7950
subst 7948 148 2812 7949 7951
subst 7940 7941 7938 7946 7952
subst 7939 7930 7938 7953 7951
s 2812
+ 4547 51
= 1 7956
= 7956 1
+ 2812 0
s 7959
+ 4547 0
s 7961
= 7962 193
add0 2812
law 7964
refl 7960
law 7966
subst 7963 7959 2812 7965 7967
addS 2812 0
law 7969
subst 7958 7960 7955 7968 7970
refl 7941
law 7972
subst 7957 7941 7955 7971 7973
= 2996 193
refl 7904
law 7976
subst 7975 148 2812 7949 7977
subst 7934 7955 7941 7974 7978
subst 7934 7941 7938 7946 7979
subst 7934 7938 7930 7954 7980
mp 7933 7937 7981
mp 7917 7932 7982
+ 146 17
+ 7984 1
= 7985 7867
imp 7986 89
all 7987
imp 7988 89
= 7909 7984
imp 7990 89
all 7991
imp 7992 89
+ 3055 112
= 7923 7994
imp 7995 89
all 7996
imp 7997 89
+ 7994 1
= 7999 5
imp 8000 89
all 8001
imp 8002 89
imp 8003 7927
imp 7998 8004
+ 3169 51
+ 8006 1
= 8007 17
imp 8008 89
all 8009
imp 8010 89
= 8007 5
imp 8012 89
all 8013
imp 8014 89
imp 108 8015
imp 8011 8016
all 8017
+ 148 5
spec 125 7930 3714
spec 8018 8019 8020
spec 8005 2471 8021
= 147 146
imp 8023 89
all 8024
imp 8025 89
+ 3055 1
= 8027 3055
imp 8028 89
all 8029
imp 8030 89
+ 3055 5
= 7923 8032
imp 8033 89
all 8034
imp 8035 89
imp 235 8036
imp 8031 8037
+ 3169 1
= 8039 3169
imp 8040 89
all 8041
imp 8042 89
+ 3169 17
+ 8044 1
+ 3169 5
= 8045 8046
imp 8047 89
all 8048
imp 8049 89
imp 108 8050
imp 8043 8051
all 8052
+ 4809 1
= 8054 112
imp 8055 89
all 8056
imp 8057 89
+ 4809 17
+ 8059 1
= 8060 135
imp 8061 89
all 8062
imp 8063 89
imp 108 8064
imp 8058 8065
all 8066
all 8067
spec 144 148 3714
spec 8068 148 8069
spec 8053 51 8070
spec 8038 5 8071
spec 92 148 3714
mp 8026 8072 8073
mp 319 8074 3714
mp 7993 8022 8075
= 8019 2471
= 7984 1
imp 8078 8003
spec 110 8019 3714
spec 8079 2471 8080
+ 5 2812
= 1 7867
= 7867 1
* 4554 5
* 7531 17
= 8086 1
+ 240 148
+ 6026 146
= 8089 1
+ 5 148
+ 17 146
= 8092 25
refl 8091
law 8094
subst 8093 148 2812 7949 8095
+ 1 146
= 8089 8097
refl 8088
law 8099
subst 8098 240 5 6080 8100
subst 8090 8091 8082 8096 8101
* 7531 1
+ 55 6664
= 8103 8104
spec 4055 112 4056
spec 8105 5 8106
subst 8087 8088 8082 8102 8107
* 1 17
= 7867 8109
= 633 1
+ 1 127
= 128 8112
spec 15 112 3714
spec 8113 51 8114
= 1 7543
= 7543 1
+ 127 0
s 8118
= 8119 193
add0 112
law 8121
refl 4611
law 8123
subst 8120 4610 112 8122 8124
addS 112 0
law 8126
subst 8117 4611 373 8125 8127
refl 4605
law 8129
subst 8116 4605 373 8128 8130
subst 8111 4605 4554 8115 8131
refl 2471
law 8133
subst 8110 373 4554 8132 8134
subst 8084 8085 8082 8108 8135
subst 8083 2471 8082 8136 8134
+ 2812 5
spec 7944 5 7945
= 7984 42
refl 8019
law 8141
subst 8140 148 2812 7949 8142
subst 8078 8138 8082 8139 8143
subst 8078 8082 2471 8137 8144
mp 8077 8081 8145
mp 7989 8076 8146
mp 7913 7983 8147
mp 7876 7907 8148
= 7882 6127
imp 8150 89
all 8151
imp 8152 89
imp 121 8153
imp 1560 8154
* 861 17
+ 8156 1
= 8157 7449
imp 8158 89
all 8159
imp 8160 89
imp 108 8161
imp 2260 8162
all 8163
* 1038 17
+ 8165 1
= 8166 148
imp 8167 89
all 8168
imp 8169 89
imp 108 8170
imp 6395 8171
all 8172
all 8173
spec 157 373 3714
spec 8174 17 8175
spec 8164 5 8176
spec 8155 1 8177
mp 1865 8178 3714
mp 108 8179 3714
mp 7872 8149 8180
intro 8181
intro 8182
intro 8183
gen 8184
gen 8185
gen 8186
gen 8187
mp 3008 7866 8188
intro 8189
s 872
+ 8191 1
= 8192 112
imp 8193 89
all 8194
imp 8195 89
imp 8196 1561
= 113 872
imp 8198 89
all 8199
imp 8200 89
= 1871 6292
s 1257
= 169 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 924
all 8208
all 8209
s 1687
* 8211 5
s 8212
= 1002 8213
imp 8214 89
all 8215
imp 8216 89
* 1 8213
+ 8218 274
= 17 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8217 8224
imp 8225 89
imp 8226 89
imp 8210 8227
imp 8228 89
imp 8229 89
imp 254 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 1923
imp 8239 89
imp 8240 89
imp 8202 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8201 8255
imp 8256 89
imp 8197 8257
imp 8258 89
imp 6246 2975
all 8260
all 8261
= 737 6252
imp 8263 89
all 8264
imp 8265 89
+ 6257 112
= 17 8267
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 8266 8272
imp 8273 89
imp 8274 89
imp 8262 8275
imp 8276 89
imp 8277 89
imp 254 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
imp 8286 108
imp 8259 8287
all 8288
all 8289
all 8290
imp 2994 8291
all 8292
imp 6162 1561
= 113 51
imp 8295 89
all 8296
imp 8297 89
= 1871 51
imp 3208 924
all 8300
all 8301
= 1002 3213
imp 8303 89
all 8304
imp 8305 89
+ 3218 274
= 17 8307
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
imp 8306 8312
imp 8313 89
imp 8314 89
imp 8302 8315
imp 8316 89
imp 8317 89
imp 254 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 1923
imp 8327 89
imp 8328 89
imp 8299 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8298 8343
imp 8344 89
imp 8294 8345
imp 8346 89
imp 5934 108
imp 8347 8348
all 8349
all 8350
all 8351
ind 2994
= 25 51
imp 8354 89
all 8355
imp 8356 89
imp 235 121
imp 8298 8358
= 128 17
imp 8360 89
all 8361
imp 8362 89
imp 108 707
imp 8363 8364
all 8365
spec 125 5 3714
spec 8366 51 8367
spec 8359 1 8368
imp 1472 2859
all 8370
all 8371
= 239 1477
imp 8373 89
all 8374
imp 8375 89
+ 1482 51
= 17 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8376 8382
imp 8383 89
imp 8384 89
imp 8372 8385
imp 8386 89
imp 8387 89
imp 254 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
= 239 127
imp 8397 89
all 8398
imp 8399 89
imp 8400 2480
= 128 51
imp 8402 89
all 8403
imp 8404 89
= 1567 51
imp 8326 2490
imp 8407 89
imp 8408 89
imp 8406 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8405 8423
imp 8424 89
imp 8401 8425
imp 8426 89
imp 1069 2859
all 8428
all 8429
imp 8430 1088
imp 8431 89
imp 8432 89
imp 254 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 8441 121
imp 8427 8442
imp 3146 1561
= 2262 51
imp 8445 89
all 8446
imp 8447 89
= 2267 51
imp 8326 3546
imp 8450 89
imp 8451 89
imp 8449 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 8448 8466
imp 8467 89
imp 8444 8468
imp 8469 89
imp 1034 2859
all 8471
all 8472
imp 8473 5350
imp 8474 89
imp 8475 89
imp 254 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 108
imp 8470 8485
all 8486
imp 8372 1491
imp 8488 89
imp 8489 89
imp 254 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 108
imp 8347 8499
all 8500
all 8501
spec 2842 51 3714
spec 8502 17 8503
spec 8487 5 8504
spec 8443 51 8505
mp 8347 8506 3714
spec 2888 17 3714
mp 8396 8507 8508
mp 8357 8369 8509
= 51 1
imp 8511 235
spec 110 51 3714
spec 8512 1 8513
mp 5934 5937 3714
subst 4292 1 51 8515 4312
mp 8511 8514 8516
mp 235 8510 8517
intro 8518
intro 8519
gen 8520
gen 8521
gen 8522
mp 8352 8353 8523
= 5 4066
imp 8525 89
imp 5361 8526
imp 8527 89
imp 8528 89
all 8529
imp 6285 2975
all 8531
all 8532
= 737 6294
imp 8534 89
all 8535
imp 8536 89
+ 6299 112
= 17 8538
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 8537 8543
imp 8544 89
imp 8545 89
imp 8533 8546
imp 8547 89
imp 8548 89
imp 254 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 5414 4677
imp 8558 89
imp 8559 89
imp 254 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 8526
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 8557 8573
imp 865 2975
all 8575
all 8576
imp 8577 1457
imp 8578 89
imp 8579 89
imp 254 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 5239 8526
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8588 8593
all 8594
spec 2759 238 3714
spec 8595 112 8596
spec 8574 1 8597
mp 8286 8598 3714
spec 198 112 3714
mp 5042 8600 3714
+ 6292 1
= 8602 17
imp 8603 89
all 8604
imp 8605 89
imp 8606 191
= 25 1038
imp 8608 89
all 8609
imp 8610 89
= 1133 1611
s 1211
= 169 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 924
all 8618
all 8619
s 1220
* 8621 5
s 8622
= 1002 8623
imp 8624 89
all 8625
imp 8626 89
* 1 8623
+ 8628 274
= 17 8629
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
imp 8627 8634
imp 8635 89
imp 8636 89
imp 8620 8637
imp 8638 89
imp 8639 89
imp 254 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8648 1835
imp 8649 89
imp 8650 89
imp 8612 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8611 8665
imp 8666 89
imp 8607 8667
imp 8668 89
imp 8669 89
all 8670
+ 5111 1
= 8672 17
imp 8673 89
all 8674
imp 8675 89
imp 8676 191
= 25 1003
imp 8678 89
all 8679
imp 8680 89
= 1133 1576
v n16
s 8683
= 169 8684
imp 8685 89
all 8686
imp 8687 89
imp 8688 924
all 8689
all 8690
s 1248
s 8692
* 8693 5
s 8694
= 1002 8695
imp 8696 89
all 8697
imp 8698 89
* 1 8695
+ 8700 274
= 17 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 8699 8706
imp 8707 89
imp 8708 89
imp 8691 8709
imp 8710 89
imp 8711 89
imp 254 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8720 1835
imp 8721 89
imp 8722 89
imp 8682 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8681 8737
imp 8738 89
imp 8677 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
spec 2141 635 3714
spec 8744 1 8745
= 8672 373
imp 8747 89
all 8748
imp 8749 89
imp 8750 191
= 737 1003
imp 8752 89
all 8753
imp 8754 89
= 2012 1576
imp 8720 2051
imp 8757 89
imp 8758 89
imp 8756 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
imp 8755 8773
imp 8774 89
imp 8751 8775
imp 8776 89
imp 8777 89
all 8778
+ 2021 1
= 8780 17
imp 8781 89
all 8782
imp 8783 89
imp 8784 191
= 25 1143
imp 8786 89
all 8787
imp 8788 89
= 1133 1257
v n17
s 8791
= 169 8792
imp 8793 89
all 8794
imp 8795 89
imp 8796 924
all 8797
all 8798
s 8613
* 8800 5
s 8801
= 1002 8802
imp 8803 89
all 8804
imp 8805 89
* 1 8802
+ 8807 274
= 17 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8806 8813
imp 8814 89
imp 8815 89
imp 8799 8816
imp 8817 89
imp 8818 89
imp 254 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 1835
imp 8828 89
imp 8829 89
imp 8790 8830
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
imp 8841 89
all 8842
imp 8843 89
imp 8789 8844
imp 8845 89
imp 8785 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
spec 2141 861 3714
spec 8851 6 8852
= 8 584
imp 8854 89
all 8855
imp 8856 89
= 8672 112
imp 8858 89
all 8859
imp 8860 89
imp 8861 1561
= 113 1003
imp 8863 89
all 8864
imp 8865 89
= 1871 1576
imp 8720 1923
imp 8868 89
imp 8869 89
imp 8867 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8866 8884
imp 8885 89
imp 8862 8886
imp 8887 89
s 5111
+ 8889 1
= 8890 373
imp 8891 89
all 8892
imp 8893 89
= 274 0
imp 8894 8895
= 737 5111
imp 8897 89
all 8898
imp 8899 89
= 2012 1758
s 8684
= 169 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 924
all 8907
all 8908
s 8693
* 8910 5
s 8911
= 1002 8912
imp 8913 89
all 8914
imp 8915 89
* 1 8912
+ 8917 274
= 17 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8916 8923
imp 8924 89
imp 8925 89
imp 8909 8926
imp 8927 89
imp 8928 89
imp 254 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
* 59 795
= 8938 17
imp 8939 89
imp 1099 8940
imp 8941 89
imp 8942 89
imp 2048 8943
imp 8944 89
imp 8945 89
imp 8937 8946
imp 8947 89
imp 8948 89
imp 8901 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8900 8963
imp 8964 89
imp 8896 8965
imp 8966 89
s 2021
+ 8968 1
= 8969 633
imp 8970 89
all 8971
imp 8972 89
= 584 0
imp 8973 8974
= 634 2021
imp 8976 89
all 8977
imp 8978 89
= 1678 8203
s 8792
= 169 8981
imp 8982 89
all 8983
imp 8984 89
imp 8985 924
all 8986
all 8987
s 8800
* 8989 5
s 8990
= 1002 8991
imp 8992 89
all 8993
imp 8994 89
* 1 8991
+ 8996 274
= 17 8997
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
imp 8995 9002
imp 9003 89
imp 9004 89
imp 8988 9005
imp 9006 89
imp 9007 89
imp 254 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
* 59 994
= 9017 17
imp 9018 89
imp 1099 9019
imp 9020 89
imp 9021 89
imp 1714 9022
imp 9023 89
imp 9024 89
imp 9016 9025
imp 9026 89
imp 9027 89
imp 8980 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 8979 9042
imp 9043 89
imp 8975 9044
imp 9045 89
= 8780 127
imp 9047 89
all 9048
imp 9049 89
imp 9050 2480
= 128 1143
imp 9052 89
all 9053
imp 9054 89
= 1567 1257
imp 8827 2490
imp 9057 89
imp 9058 89
imp 9056 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9055 9073
imp 9074 89
imp 9051 9075
imp 9076 89
= 8780 633
imp 9078 89
all 9079
imp 9080 89
imp 9081 191
= 634 1143
imp 9083 89
all 9084
imp 9085 89
= 1678 1257
imp 8827 1721
imp 9088 89
imp 9089 89
imp 9087 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 9086 9104
imp 9105 89
imp 9082 9106
imp 9107 89
= 584 25
imp 9108 9109
imp 9077 9110
imp 9046 9111
+ 8211 1
= 9113 635
imp 9114 89
all 9115
imp 9116 89
= 591 0
imp 9117 9118
= 1002 1687
imp 9120 89
all 9121
imp 9122 89
+ 1003 112
= 9124 8621
v n18
s 9126
s 9127
= 169 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 924
all 9133
all 9134
s 8902
* 9136 5
s 9137
= 1002 9138
imp 9139 89
all 9140
imp 9141 89
* 1 9138
+ 9143 274
= 17 9144
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 9142 9149
imp 9150 89
imp 9151 89
imp 9135 9152
imp 9153 89
imp 9154 89
imp 254 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
= 634 1760
imp 9164 89
all 9165
imp 9166 89
+ 1765 127
= 17 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9167 9173
imp 9174 89
imp 9175 89
imp 1757 9176
imp 9177 89
imp 9178 89
imp 254 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
* 59 1135
= 9188 17
imp 9189 89
imp 1099 9190
imp 9191 89
imp 9192 89
imp 9187 9193
imp 9194 89
imp 9195 89
imp 9163 9196
imp 9197 89
imp 9198 89
imp 9125 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9123 9213
imp 9214 89
imp 9119 9215
imp 9216 89
+ 1687 1
= 9218 274
imp 9219 89
all 9220
imp 9221 89
imp 9222 1561
= 2262 1611
imp 9224 89
all 9225
imp 9226 89
= 2267 1220
= 169 9127
imp 9229 89
all 9230
imp 9231 89
imp 9232 924
all 9233
all 9234
* 8902 5
s 9236
= 1002 9237
imp 9238 89
all 9239
imp 9240 89
* 1 9237
+ 9242 274
= 17 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9241 9248
imp 9249 89
imp 9250 89
imp 9235 9251
imp 9252 89
imp 9253 89
imp 254 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 3546
imp 9263 89
imp 9264 89
imp 9228 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9227 9279
imp 9280 89
imp 9223 9281
imp 9282 89
= 9218 635
imp 9284 89
all 9285
imp 9286 89
imp 9287 191
= 1002 1611
imp 9289 89
all 9290
imp 9291 89
= 9124 1220
imp 9187 1718
imp 9294 89
imp 9295 89
imp 9262 9296
imp 9297 89
imp 9298 89
imp 9293 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9292 9313
imp 9314 89
imp 9288 9315
imp 9316 89
= 591 8
imp 9317 9318
imp 9283 9319
imp 9217 9320
all 9321
s 1758
+ 9323 1
= 9324 861
imp 9325 89
all 9326
imp 9327 89
imp 9328 2480
= 2256 1758
imp 9330 89
all 9331
imp 9332 89
+ 1143 112
= 9334 8693
v n19
s 9336
s 9337
= 169 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 924
all 9343
all 9344
s 8981
* 9346 5
s 9347
= 1002 9348
imp 9349 89
all 9350
imp 9351 89
* 1 9348
+ 9353 274
= 17 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
imp 9352 9359
imp 9360 89
imp 9361 89
imp 9345 9362
imp 9363 89
imp 9364 89
imp 254 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
= 169 8692
imp 9374 89
all 9375
imp 9376 89
imp 9377 924
all 9378
all 9379
* 8203 5
s 9381
= 634 9382
imp 9383 89
all 9384
imp 9385 89
* 1 9382
+ 9387 127
= 17 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9386 9393
imp 9394 89
imp 9395 89
imp 9380 9396
imp 9397 89
imp 9398 89
imp 254 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 9407 2487
imp 9408 89
imp 9409 89
imp 9373 9410
imp 9411 89
imp 9412 89
imp 9335 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9333 9427
imp 9428 89
imp 9329 9429
imp 9430 89
+ 1758 1
= 9432 584
imp 9433 89
all 9434
imp 9435 89
imp 9436 1561
= 1204 1576
imp 9438 89
all 9439
imp 9440 89
= 1209 8692
= 169 9337
imp 9443 89
all 9444
imp 9445 89
imp 9446 924
all 9447
all 9448
* 8981 5
s 9450
= 1002 9451
imp 9452 89
all 9453
imp 9454 89
* 1 9451
+ 9456 274
= 17 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 9455 9462
imp 9463 89
imp 9464 89
imp 9449 9465
imp 9466 89
imp 9467 89
imp 254 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 1284 1644
imp 9477 89
imp 9478 89
imp 9476 9479
imp 9480 89
imp 9481 89
imp 9442 9482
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
imp 9493 89
all 9494
imp 9495 89
imp 9441 9496
imp 9497 89
imp 9437 9498
imp 9499 89
= 9432 861
imp 9501 89
all 9502
imp 9503 89
imp 9504 191
= 2256 1576
imp 9506 89
all 9507
imp 9508 89
= 9334 8692
imp 9407 1718
imp 9511 89
imp 9512 89
imp 9476 9513
imp 9514 89
imp 9515 89
imp 9510 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9509 9530
imp 9531 89
imp 9505 9532
imp 9533 89
imp 9534 2915
imp 9500 9535
imp 9431 9536
all 9537
all 9538
s 8203
+ 9540 1
= 9541 633
imp 9542 89
all 9543
imp 9544 89
imp 9545 2480
= 634 8203
imp 9547 89
all 9548
imp 9549 89
= 1678 8800
v n20
s 9552
s 9553
= 169 9554
imp 9555 89
all 9556
imp 9557 89
imp 9558 924
all 9559
all 9560
s 9128
* 9562 5
s 9563
= 1002 9564
imp 9565 89
all 9566
imp 9567 89
* 1 9564
+ 9569 274
= 17 9570
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
imp 9568 9575
imp 9576 89
imp 9577 89
imp 9561 9578
imp 9579 89
imp 9580 89
imp 254 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9589 2893
imp 9590 89
imp 9591 89
imp 9551 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9550 9606
imp 9607 89
imp 9546 9608
imp 9609 89
+ 8203 1
= 9611 127
imp 9612 89
all 9613
imp 9614 89
imp 9615 1561
= 128 1257
imp 9617 89
all 9618
imp 9619 89
= 1567 8613
= 169 9553
imp 9622 89
all 9623
imp 9624 89
imp 9625 924
all 9626
all 9627
* 9128 5
s 9629
= 1002 9630
imp 9631 89
all 9632
imp 9633 89
* 1 9630
+ 9635 274
= 17 9636
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 9634 9641
imp 9642 89
imp 9643 89
imp 9628 9644
imp 9645 89
imp 9646 89
imp 254 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 1647
imp 9656 89
imp 9657 89
imp 9621 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9620 9672
imp 9673 89
imp 9616 9674
imp 9675 89
= 9611 633
imp 9677 89
all 9678
imp 9679 89
imp 9680 191
= 634 1257
imp 9682 89
all 9683
imp 9684 89
= 1678 8613
imp 9655 1721
imp 9687 89
imp 9688 89
imp 9686 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9685 9703
imp 9704 89
imp 9681 9705
imp 9706 89
imp 9707 2915
imp 9676 9708
imp 9610 9709
all 9710
all 9711
all 9712
spec 2922 1038 3714
spec 9713 17 9714
spec 9539 274 9715
spec 9322 5 9716
spec 9112 1 9717
= 8969 5
imp 9719 89
all 9720
imp 9721 89
imp 9722 8974
= 8 2021
imp 9724 89
all 9725
imp 9726 89
= 992 8203
imp 1065 9022
imp 9729 89
imp 9730 89
imp 9016 9731
imp 9732 89
imp 9733 89
imp 9728 9734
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
imp 9745 89
all 9746
imp 9747 89
imp 9727 9748
imp 9749 89
imp 9723 9750
imp 9751 89
subst 9752 584 168 3714 3714
mp 8967 9718 9753
mp 8888 9754 3714
mp 8777 9755 3714
subst 5561 274 8 9756 5563
+ 112 17
+ 9758 1
= 9759 5
imp 9760 89
all 9761
imp 9762 89
* 112 238
= 1 274
refl 127
law 9766
subst 9765 127 9764 3714 9767
* 127 238
= 19 9769
imp 9770 89
all 9771
imp 9772 89
= 19 18
imp 9774 89
all 9775
imp 9776 89
= 9759 9758
imp 9778 89
all 9779
imp 9780 89
imp 9763 9763
imp 9781 9782
+ 992 1
= 9784 17
imp 9785 89
all 9786
imp 9787 89
= 9784 5
imp 9789 89
all 9790
imp 9791 89
imp 108 9792
imp 9788 9793
all 9794
spec 125 8 3714
spec 9795 8 9796
spec 9783 9764 9797
= 8 8
= 18 1
imp 9800 9763
spec 110 8 3714
spec 9801 8 9802
refl 8
law 9804
mp 9799 9803 9805
mp 9777 9798 9806
+ 127 127
+ 9808 1
= 9809 9769
imp 9810 89
all 9811
imp 9812 89
= 19 9808
imp 9814 89
all 9815
imp 9816 89
+ 274 274
= 9759 9818
imp 9819 89
all 9820
imp 9821 89
+ 9818 1
= 9823 5
imp 9824 89
all 9825
imp 9826 89
imp 9827 9763
imp 9822 9828
+ 112 112
spec 9795 9830 9796
spec 9829 9764 9831
= 25 127
imp 9833 89
all 9834
imp 9835 89
= 113 274
imp 9837 89
all 9838
imp 9839 89
= 9759 547
imp 9841 89
all 9842
imp 9843 89
imp 108 9844
imp 9840 9845
= 128 584
imp 9847 89
all 9848
imp 9849 89
+ 584 5
= 134 9851
imp 9852 89
all 9853
imp 9854 89
imp 108 9855
imp 9850 9856
all 9857
= 2262 112
imp 9859 89
all 9860
imp 9861 89
+ 274 17
+ 9863 1
= 9864 135
imp 9865 89
all 9866
imp 9867 89
imp 108 9868
imp 9862 9869
all 9870
all 9871
spec 144 5 3714
spec 9872 112 9873
spec 9858 1 9874
spec 9846 112 9875
= 2256 1613
imp 9877 89
all 9878
imp 9879 89
+ 1618 584
= 17 9881
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
imp 9880 9886
imp 9887 89
imp 9888 89
imp 5493 9889
imp 9890 89
imp 9891 89
imp 254 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 1572 2975
all 9901
all 9902
= 737 1578
imp 9904 89
all 9905
imp 9906 89
+ 1583 112
= 17 9908
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
imp 9907 9913
imp 9914 89
imp 9915 89
imp 9903 9916
imp 9917 89
imp 9918 89
imp 254 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9927 121
imp 9077 9928
imp 1252 2975
all 9930
all 9931
= 737 1259
imp 9933 89
all 9934
imp 9935 89
+ 1264 112
= 17 9937
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
imp 9936 9942
imp 9943 89
imp 9944 89
imp 9932 9945
imp 9946 89
imp 9947 89
imp 254 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 108
imp 9283 9957
all 9958
= 9432 112
imp 9960 89
all 9961
imp 9962 89
imp 9963 1561
= 113 1576
imp 9965 89
all 9966
imp 9967 89
= 1871 8692
imp 9476 1923
imp 9970 89
imp 9971 89
imp 9969 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9968 9986
imp 9987 89
imp 9964 9988
imp 9989 89
imp 1215 2975
all 9991
all 9992
= 737 1222
imp 9994 89
all 9995
imp 9996 89
+ 1227 112
= 17 9998
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
imp 9997 10003
imp 10004 89
imp 10005 89
imp 9993 10006
imp 10007 89
imp 10008 89
imp 254 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 108
imp 9990 10018
all 10019
all 10020
spec 10021 17 3714
spec 9959 5 10022
spec 9929 112 10023
mp 8888 10024 3714
mp 9900 10025 3714
mp 9836 9876 10026
imp 9081 1561
imp 8827 2515
imp 10029 89
imp 10030 89
imp 9087 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 9086 10045
imp 10046 89
imp 10028 10047
imp 10048 89
imp 9927 108
imp 10049 10050
imp 9287 1561
imp 9187 1644
imp 10053 89
imp 10054 89
imp 9262 10055
imp 10056 89
imp 10057 89
imp 9293 10058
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
imp 10069 89
all 10070
imp 10071 89
imp 9292 10072
imp 10073 89
imp 10052 10074
imp 10075 89
imp 10076 9957
all 10077
spec 10021 168 3714
spec 10078 1 10079
spec 10051 112 10080
mp 8777 10081 3714
mp 9900 10082 3714
mp 436 10027 10083
mp 9817 9832 10084
= 9830 9764
= 9808 1
imp 10087 9827
spec 110 9830 3714
spec 10088 9764 10089
= 1 9769
= 9769 1
* 112 3911
* 127 3911
= 10094 1
* 112 51
+ 10096 10096
+ 4562 4562
= 10098 1
+ 112 10096
+ 127 4562
= 10101 128
spec 53 112 3714
refl 10100
law 10104
subst 10102 10096 112 10103 10105
+ 1 4562
= 10098 10107
refl 10097
law 10109
subst 10108 10096 112 10103 10110
subst 10099 10100 9830 10106 10111
* 127 231
+ 4562 6664
= 10113 10114
* 274 8
+ 7449 4570
= 10116 10117
all 10118
spec 74 112 3714
spec 10119 51 10120
spec 10115 51 10121
subst 10095 10097 9830 10112 10122
= 9769 6664
refl 9764
law 10125
subst 10124 238 3911 3992 10126
subst 10092 10093 9830 10123 10127
subst 10091 9764 9830 10128 10126
mp 10086 10090 10129
mp 9813 10085 10130
mp 9773 9807 10131
subst 9763 9764 127 9768 10132
subst 8857 8 274 9757 10133
mp 6579 3714 10134
intro 10135
gen 10136
mp 8779 8853 10137
intro 10138
dne 10139
mp 2541 3714 10140
intro 10141
gen 10142
mp 8671 8746 10143
intro 10144
dne 10145
mp 132 3714 10146
intro 10147
gen 10148
mp 5045 8601 10149
intro 10150
dne 10151
mp 117 3714 10152
intro 10153
= 1 112
s 1743
+ 10156 1
= 10157 0
imp 10158 89
all 10159
imp 10160 89
imp 10161 1331
= 2 1743
imp 10163 89
all 10164
imp 10165 89
= 1333 5111
= 169 8621
imp 10168 89
all 10169
imp 10170 89
imp 10171 924
all 10172
all 10173
* 9323 5
s 10175
= 1002 10176
imp 10177 89
all 10178
imp 10179 89
* 1 10176
+ 10181 274
= 17 10182
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 10180 10187
imp 10188 89
imp 10189 89
imp 10174 10190
imp 10191 89
imp 10192 89
imp 254 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 1391
imp 10202 89
imp 10203 89
imp 10167 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10166 10218
imp 10219 89
imp 10162 10220
imp 10221 89
imp 10161 2480
imp 10201 5807
imp 10224 89
imp 10225 89
imp 10167 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10166 10240
imp 10241 89
imp 10223 10242
imp 10243 89
s 6250
+ 10245 1
= 10246 0
imp 10247 89
all 10248
imp 10249 89
imp 10250 5041
= 2 6250
imp 10252 89
all 10253
imp 10254 89
= 1333 2021
= 169 8693
imp 10257 89
all 10258
imp 10259 89
imp 10260 924
all 10261
all 10262
* 9540 5
s 10264
= 1002 10265
imp 10266 89
all 10267
imp 10268 89
* 1 10265
+ 10270 274
= 17 10271
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 10269 10276
imp 10277 89
imp 10278 89
imp 10263 10279
imp 10280 89
imp 10281 89
imp 254 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 1382 5144
imp 10291 89
imp 10292 89
imp 10290 10293
imp 10294 89
imp 10295 89
imp 10256 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 10255 10310
imp 10311 89
imp 10251 10312
imp 10313 89
imp 10250 191
imp 10290 2370
imp 10316 89
imp 10317 89
imp 10256 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10255 10332
imp 10333 89
imp 10315 10334
imp 10335 89
= 112 1
imp 10336 10337
imp 10314 10338
s 6292
+ 10340 1
= 10341 0
imp 10342 89
all 10343
imp 10344 89
imp 10345 1561
= 2 6292
imp 10347 89
all 10348
imp 10349 89
= 1333 1687
= 169 8800
imp 10352 89
all 10353
imp 10354 89
imp 10355 924
all 10356
all 10357
s 8621
* 10359 5
s 10360
= 1002 10361
imp 10362 89
all 10363
imp 10364 89
* 1 10361
+ 10366 274
= 17 10367
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 10365 10372
imp 10373 89
imp 10374 89
imp 10358 10375
imp 10376 89
imp 10377 89
imp 254 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 5782
imp 10387 89
imp 10388 89
imp 10351 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10350 10403
imp 10404 89
imp 10346 10405
imp 10406 89
imp 10345 191
imp 10386 2370
imp 10409 89
imp 10410 89
imp 10351 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10350 10425
imp 10426 89
imp 10408 10427
imp 10428 89
imp 10429 104
imp 10407 10430
all 10431
= 8890 112
imp 10433 89
all 10434
imp 10435 89
imp 10436 1561
= 113 5111
imp 10438 89
all 10439
imp 10440 89
= 1871 1758
imp 8937 1923
imp 10443 89
imp 10444 89
imp 10442 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
imp 10441 10459
imp 10460 89
imp 10437 10461
imp 10462 89
imp 10436 191
imp 8937 1948
imp 10465 89
imp 10466 89
imp 10442 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10441 10481
imp 10482 89
imp 10464 10483
imp 10484 89
imp 10485 104
imp 10463 10486
all 10487
all 10488
spec 1974 872 3714
spec 10489 0 10490
spec 10432 17 10491
spec 10339 51 10492
= 10246 5
imp 10494 89
all 10495
imp 10496 89
imp 10497 5041
= 8 6250
imp 10499 89
all 10500
imp 10501 89
= 992 2021
imp 1065 5144
imp 10504 89
imp 10505 89
imp 10290 10506
imp 10507 89
imp 10508 89
imp 10503 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10502 10523
imp 10524 89
imp 10498 10525
imp 10526 89
subst 10527 112 0 3714 3714
mp 10244 10493 10528
spec 1412 872 3714
mp 10222 10529 10530
refl 17
law 10532
subst 10155 17 51 10531 10533
= 634 6294
imp 10535 89
all 10536
imp 10537 89
+ 6299 127
= 17 10539
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 10538 10544
imp 10545 89
imp 10546 89
imp 8533 10547
imp 10548 89
imp 10549 89
imp 254 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 5107 2975
all 10559
all 10560
= 737 5113
imp 10562 89
all 10563
imp 10564 89
+ 5118 112
= 17 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 10565 10571
imp 10572 89
imp 10573 89
imp 10561 10574
imp 10575 89
imp 10576 89
imp 254 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 10585 235
imp 3886 235
all 10587
spec 2927 238 3714
spec 314 51 3714
mp 6209 10589 10590
spec 10588 633 10591
spec 10586 5 10592
mp 10558 10593 3714
subst 354 51 17 10534 10594
mp 117 3714 10595
intro 10596
mp 5042 10154 10597
intro 10598
dne 10599
intro 10600
mp 8525 3714 3714
intro 10602
intro 10603
mp 8527 3714 10604
intro 10605
dne 10606
mp 8525 10601 10607
intro 10608
mp 5361 3714 3714
intro 10610
intro 10611
mp 8527 3714 10612
intro 10613
dne 10614
mp 5361 10609 10615
intro 10616
mp 8528 10617 3714
mp 117 3714 10618
intro 10619
gen 10620
mp 8530 8599 10621
intro 10622
dne 10623
intro 10624
intro 10625
gen 10626
gen 10627
gen 10628
intro 10629
gen 10630
mp 8293 8524 10631
mp 2995 8190 10632
intro 10633
imp 2718 235
all 10635
imp 2925 10636
all 10637
imp 2435 235
all 10639
ind 2925
subst 235 51 1 4313 5968
intro 10642
gen 10643
mp 10640 10641 10644
subst 4509 5 2749 5012 4511
spec 326 1 3714
spec 325 112 10647
imp 4352 235
spec 10649 1 3714
mp 2748 10650 5020
mp 235 10648 10651
mp 432 10652 3714
subst 235 2749 5 10646 10653
mp 319 3714 10654
intro 10655
gen 10656
mp 2755 4419 10657
intro 10658
dne 10659
intro 10660
gen 10661
intro 10662
gen 10663
mp 10638 10645 10664
intro 10665
gen 10666
mp 2928 10634 10667
intro 10668
+ 6250 1
= 10670 635
imp 10671 89
all 10672
imp 10673 89
imp 10674 5041
= 1002 861
imp 10676 89
all 10677
imp 10678 89
= 9124 1143
= 1002 9382
imp 10681 89
all 10682
imp 10683 89
+ 9387 274
= 17 10685
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
imp 10684 10690
imp 10691 89
imp 10692 89
imp 9380 10693
imp 10694 89
imp 10695 89
imp 254 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 9187 5144
imp 10705 89
imp 10706 89
imp 10704 10707
imp 10708 89
imp 10709 89
imp 10680 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10679 10724
imp 10725 89
imp 10675 10726
imp 10727 89
imp 10674 191
imp 10704 9296
imp 10730 89
imp 10731 89
imp 10680 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10679 10746
imp 10747 89
imp 10729 10748
imp 10749 89
imp 10750 10337
imp 10728 10751
= 8602 861
imp 10753 89
all 10754
imp 10755 89
imp 10756 1561
= 2256 1038
imp 10758 89
all 10759
imp 10760 89
= 9334 1611
imp 9407 1644
imp 10763 89
imp 10764 89
imp 8648 10765
imp 10766 89
imp 10767 89
imp 10762 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10761 10782
imp 10783 89
imp 10757 10784
imp 10785 89
imp 10756 191
imp 8648 9513
imp 10788 89
imp 10789 89
imp 10762 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 10761 10804
imp 10805 89
imp 10787 10806
imp 10807 89
imp 10808 104
imp 10786 10809
all 10810
imp 8861 191
imp 8720 1948
imp 10813 89
imp 10814 89
imp 8867 10815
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
imp 10826 89
all 10827
imp 10828 89
imp 8866 10829
imp 10830 89
imp 10812 10831
imp 10832 89
imp 10833 104
imp 8888 10834
all 10835
all 10836
spec 1974 633 3714
spec 10837 373 10838
spec 10811 17 10839
spec 10752 8 10840
mp 2914 10841 3714
imp 2260 2480
imp 2316 2487
imp 10844 89
imp 10845 89
imp 2292 10846
imp 10847 89
imp 10848 89
imp 2268 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
imp 2266 10863
imp 10864 89
imp 10843 10865
imp 10866 89
= 2256 635
imp 10868 89
all 10869
imp 10870 89
imp 10871 191
= 1002 584
imp 10873 89
all 10874
imp 10875 89
= 9124 795
imp 2292 9296
imp 10878 89
imp 10879 89
imp 10877 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10876 10894
imp 10895 89
imp 10872 10896
imp 10897 89
imp 10674 5668
* 59 3058
= 10900 17
imp 10901 89
imp 1099 10902
imp 10903 89
imp 10904 89
imp 9187 10905
imp 10906 89
imp 10907 89
imp 10704 10908
imp 10909 89
imp 10910 89
imp 10680 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
imp 10679 10925
imp 10926 89
imp 10899 10927
imp 10928 89
imp 10898 10929
imp 10867 10930
imp 1201 1561
imp 1247 9479
imp 10933 89
imp 10934 89
imp 1210 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 1208 10949
imp 10950 89
imp 10932 10951
imp 10952 89
= 1197 861
imp 10954 89
all 10955
imp 10956 89
imp 10957 191
= 2256 591
imp 10959 89
all 10960
imp 10961 89
= 9334 994
imp 1247 9513
imp 10964 89
imp 10965 89
imp 10963 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10962 10980
imp 10981 89
imp 10958 10982
imp 10983 89
imp 10756 216
imp 9407 1792
imp 10986 89
imp 10987 89
imp 8648 10988
imp 10989 89
imp 10990 89
imp 10762 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
imp 10761 11005
imp 11006 89
imp 10985 11007
imp 11008 89
imp 10984 11009
imp 10953 11010
all 11011
+ 1003 1
= 11013 112
imp 11014 89
all 11015
imp 11016 89
imp 11017 1561
= 113 762
imp 11019 89
all 11020
imp 11021 89
= 1871 1135
= 169 8683
imp 11024 89
all 11025
imp 11026 89
imp 11027 924
all 11028
all 11029
* 8692 5
s 11031
= 1002 11032
imp 11033 89
all 11034
imp 11035 89
* 1 11032
+ 11037 274
= 17 11038
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 11036 11043
imp 11044 89
imp 11045 89
imp 11030 11046
imp 11047 89
imp 11048 89
imp 254 11049
imp 11050 89
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 11057 1923
imp 11058 89
imp 11059 89
imp 11023 11060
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
imp 11022 11074
imp 11075 89
imp 11018 11076
imp 11077 89
= 11013 373
imp 11079 89
all 11080
imp 11081 89
imp 11082 191
= 737 762
imp 11084 89
all 11085
imp 11086 89
= 2012 1135
imp 11057 2051
imp 11089 89
imp 11090 89
imp 11088 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11087 11105
imp 11106 89
imp 11083 11107
imp 11108 89
imp 8750 216
imp 8720 2110
imp 11111 89
imp 11112 89
imp 8756 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 8755 11127
imp 11128 89
imp 11110 11129
imp 11130 89
imp 11109 11131
imp 11078 11132
all 11133
all 11134
spec 2136 127 3714
spec 11135 112 11136
spec 11012 5 11137
spec 10931 1 11138
mp 1668 11139 3714
mp 1742 11140 3714
mp 1816 10842 11141
intro 11142
intro 11143
intro 11144
gen 11145
gen 11146
gen 11147
gen 11148
gen 11149
mp 2923 10669 11150
intro 11151
= 169 635
imp 11153 89
all 11154
imp 11155 89
imp 11156 2859
all 11157
all 11158
* 5169 5
s 11160
= 239 11161
imp 11162 89
all 11163
imp 11164 89
* 1 11161
+ 11166 51
= 17 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11165 11172
imp 11173 89
imp 11174 89
imp 11159 11175
imp 11176 89
imp 11177 89
imp 254 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 2888 11186
all 11187
imp 258 2859
all 11189
all 11190
imp 11191 298
imp 11192 89
imp 11193 89
imp 254 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
ind 2888
spec 309 51 3714
mp 11202 11203 11204
imp 865 2859
all 11206
all 11207
imp 11208 1457
imp 11209 89
imp 11210 89
imp 254 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 755 2859
all 11220
all 11221
imp 11222 849
imp 11223 89
imp 11224 89
imp 254 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
s 10096
+ 11234 1
= 11235 874
imp 11236 89
all 11237
imp 11238 89
+ 879 10096
= 17 11240
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
imp 11239 11245
imp 11246 89
imp 11247 89
imp 11208 11248
imp 11249 89
imp 11250 89
imp 254 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 11233 11259
all 11260
spec 902 51 3714
spec 11261 1 11262
spec 11260 51 11263
mp 2888 11264 3714
subst 11219 4014 51 4019 11265
intro 11266
gen 11267
mp 11188 11205 11268
mp 2889 11152 11269
intro 11270
imp 2695 89
all 11272
= 11013 127
imp 11274 89
all 11275
imp 11276 89
imp 11277 191
= 128 762
imp 11279 89
all 11280
imp 11281 89
= 1567 1135
imp 11057 2170
imp 11284 89
imp 11285 89
imp 11283 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 11282 11300
imp 11301 89
imp 11278 11302
imp 11303 89
imp 11304 2193
imp 11305 89
imp 11306 89
imp 2166 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
spec 2208 112 3714
spec 11318 17 11319
spec 7818 1 7819
spec 8365 5 11321
imp 2260 5041
imp 2292 5147
imp 11324 89
imp 11325 89
imp 2268 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 2266 11340
imp 11341 89
imp 11323 11342
imp 11343 89
= 11013 591
imp 11345 89
all 11346
imp 11347 89
imp 11348 191
= 5247 762
imp 11350 89
all 11351
imp 11352 89
= 5252 1135
imp 5277 1718
imp 11355 89
imp 11356 89
imp 11057 11357
imp 11358 89
imp 11359 89
imp 11354 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11353 11374
imp 11375 89
imp 11349 11376
imp 11377 89
imp 11378 2193
imp 11379 89
imp 11380 89
imp 1920 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11389 707
imp 11344 11390
+ 1143 1
= 11392 762
imp 11393 89
all 11394
imp 11395 89
imp 11396 191
+ 762 1
= 11398 795
imp 11399 89
all 11400
imp 11401 89
+ 1135 112
= 11403 1256
= 169 8791
imp 11405 89
all 11406
imp 11407 89
imp 11408 924
all 11409
all 11410
* 8613 5
s 11412
= 1002 11413
imp 11414 89
all 11415
imp 11416 89
* 1 11413
+ 11418 274
= 17 11419
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
imp 11417 11424
imp 11425 89
imp 11426 89
imp 11411 11427
imp 11428 89
imp 11429 89
imp 254 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
= 634 11032
imp 11439 89
all 11440
imp 11441 89
+ 11037 127
= 17 11443
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 11442 11448
imp 11449 89
imp 11450 89
imp 11030 11451
imp 11452 89
imp 11453 89
imp 254 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 1718
imp 11463 89
imp 11464 89
imp 11438 11465
imp 11466 89
imp 11467 89
imp 11404 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11402 11482
imp 11483 89
imp 11397 11484
imp 11485 89
imp 11486 2193
imp 11487 89
imp 11488 89
imp 1638 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 108
imp 10953 11498
all 11499
+ 1611 1
= 11501 274
imp 11502 89
all 11503
imp 11504 89
imp 11505 191
= 2262 994
imp 11507 89
all 11508
imp 11509 89
= 2267 1219
= 169 9126
imp 11512 89
all 11513
imp 11514 89
imp 11515 924
all 11516
all 11517
* 8684 5
s 11519
= 1002 11520
imp 11521 89
all 11522
imp 11523 89
* 1 11520
+ 11525 274
= 17 11526
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
imp 11524 11531
imp 11532 89
imp 11533 89
imp 11518 11534
imp 11535 89
imp 11536 89
imp 254 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 2319
imp 11546 89
imp 11547 89
imp 11511 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 11510 11562
imp 11563 89
imp 11506 11564
imp 11565 89
imp 11566 2193
imp 11567 89
imp 11568 89
imp 1065 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 108
imp 11078 11578
all 11579
all 11580
spec 2356 127 3714
spec 11581 112 11582
spec 11500 17 11583
spec 11391 1 11584
mp 2511 11585 3714
mp 2695 11586 3714
mp 121 11322 11587
imp 11378 2821
imp 11589 89
imp 11590 89
imp 1920 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
imp 6187 108
imp 11599 11600
imp 11486 2821
imp 11602 89
imp 11603 89
imp 1638 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 4688 108
imp 11612 11613
all 11614
imp 11566 2821
imp 11616 89
imp 11617 89
imp 1065 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 11626 6424
all 11627
all 11628
spec 2837 127 3714
spec 11629 112 11630
spec 11615 1 11631
spec 11601 5 11632
mp 2695 11633 3714
mp 3107 11634 3714
mp 204 11588 11635
mp 117 3714 11636
intro 11637
gen 11638
mp 11273 11320 11639
intro 11640
dne 11641
intro 11642
intro 11643
gen 11644
gen 11645
gen 11646
gen 11647
mp 2843 11271 11648
intro 11649
imp 6285 924
all 11651
all 11652
imp 11653 10547
imp 11654 89
imp 11655 89
imp 254 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 10898 2821
imp 11665 89
imp 11666 89
imp 11664 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 2811 108
imp 11675 11676
all 11677
all 11678
imp 2836 11679
all 11680
= 1002 0
imp 11682 89
all 11683
imp 11684 89
imp 11685 191
= 2 274
imp 11687 89
all 11688
imp 11689 89
= 1333 762
imp 1603 2370
imp 11692 89
imp 11693 89
imp 11691 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11690 11708
imp 11709 89
imp 11686 11710
imp 11711 89
imp 11712 2821
imp 11713 89
imp 11714 89
imp 1382 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 4306 108
imp 11723 11724
all 11725
all 11726
ind 2836
imp 5851 121
spec 110 5 3714
spec 11729 1 11730
imp 7145 1442
spec 2437 17 3714
spec 11732 1 11733
mp 4306 11734 3714
subst 4292 1 51 11735 4312
= 2256 0
imp 11737 89
all 11738
imp 11739 89
imp 11740 191
= 2 584
imp 11742 89
all 11743
imp 11744 89
= 1333 795
imp 2292 2370
imp 11747 89
imp 11748 89
imp 11746 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11745 11763
imp 11764 89
imp 11741 11765
imp 11766 89
imp 11767 2193
imp 11768 89
imp 11769 89
imp 1382 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 1442
spec 2404 17 3714
spec 11779 5 11780
mp 11723 11781 3714
subst 5851 51 1 11736 11782
mp 104 11731 11783
intro 11784
intro 11785
gen 11786
gen 11787
mp 11727 11728 11788
imp 4352 89
all 11790
imp 755 4391
all 11792
all 11793
imp 11794 849
imp 11795 89
imp 11796 89
imp 254 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
spec 907 112 3714
spec 11808 17 11809
imp 11389 89
all 11811
= 11392 127
imp 11813 89
all 11814
imp 11815 89
imp 11816 191
= 128 795
imp 11818 89
all 11819
imp 11820 89
= 1567 1256
imp 11438 2170
imp 11823 89
imp 11824 89
imp 11822 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11821 11839
imp 11840 89
imp 11817 11841
imp 11842 89
imp 11843 2193
imp 11844 89
imp 11845 89
imp 2166 11846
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
spec 2208 127 3714
spec 11857 112 11858
imp 1208 2263
= 5247 584
imp 11861 89
all 11862
imp 11863 89
imp 11864 191
imp 11865 89
imp 11860 11866
imp 11867 89
imp 11868 89
all 11869
= 25 762
imp 11871 89
all 11872
imp 11873 89
= 8 591
imp 11874 11875
= 11398 17
imp 11877 89
all 11878
imp 11879 89
imp 11880 191
imp 11881 89
imp 11876 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
spec 2447 274 3714
spec 11887 127 11888
* 5 17
+ 11890 1
= 11891 127
imp 11892 89
all 11893
imp 11894 89
= 2262 11890
imp 11896 89
all 11897
imp 11898 89
* 17 112
= 1204 11900
imp 11901 89
all 11902
imp 11903 89
+ 11900 1
= 11905 5
imp 11906 89
all 11907
imp 11908 89
imp 11909 5086
imp 11904 11910
= 5247 17
imp 11912 89
all 11913
imp 11914 89
= 5247 5
imp 11916 89
all 11917
imp 11918 89
imp 108 11919
imp 11915 11920
all 11921
spec 125 127 3714
spec 11922 64 11923
spec 11911 112 11924
= 127 64
= 274 1
imp 11927 5086
spec 110 127 3714
spec 11928 64 11929
= 169 2615
imp 11931 89
all 11932
imp 11933 89
imp 11934 924
all 11935
all 11936
s 2556
* 11938 5
s 11939
= 634 11940
imp 11941 89
all 11942
imp 11943 89
* 1 11940
+ 11945 127
= 17 11946
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
imp 11944 11951
imp 11952 89
imp 11953 89
imp 11937 11954
imp 11955 89
imp 11956 89
imp 254 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
= 11392 2564
imp 11966 89
all 11967
imp 11968 89
imp 11969 191
+ 2564 1
= 11971 795
imp 11972 89
all 11973
imp 11974 89
+ 1135 51
+ 11976 112
= 11977 1256
+ 8683 51
= 169 11979
imp 11980 89
all 11981
imp 11982 89
imp 11983 924
all 11984
all 11985
s 2607
* 11987 5
s 11988
= 634 11989
imp 11990 89
all 11991
imp 11992 89
* 1 11989
+ 11994 127
= 17 11995
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 11993 12000
imp 12001 89
imp 12002 89
imp 11986 12003
imp 12004 89
imp 12005 89
imp 254 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 12014 1718
imp 12015 89
imp 12016 89
imp 11438 12017
imp 12018 89
imp 12019 89
imp 11978 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 11975 12034
imp 12035 89
imp 11970 12036
imp 12037 89
= 584 59
imp 12039 89
imp 12038 12040
imp 12041 89
imp 12042 89
imp 11965 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
+ 1219 51
= 169 12052
imp 12053 89
all 12054
imp 12055 89
imp 12056 924
all 12057
all 12058
s 11976
* 12060 5
s 12061
= 634 12062
imp 12063 89
all 12064
imp 12065 89
* 1 12062
+ 12067 127
= 17 12068
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
imp 12066 12073
imp 12074 89
imp 12075 89
imp 12059 12076
imp 12077 89
imp 12078 89
imp 254 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
= 11501 2604
imp 12088 89
all 12089
imp 12090 89
imp 12091 191
+ 2604 1
= 12093 994
imp 12094 89
all 12095
imp 12096 89
+ 2615 112
= 12098 1219
+ 8791 51
= 169 12100
imp 12101 89
all 12102
imp 12103 89
imp 12104 924
all 12105
all 12106
+ 1211 51
s 12108
* 12109 5
s 12110
= 634 12111
imp 12112 89
all 12113
imp 12114 89
* 1 12111
+ 12116 127
= 17 12117
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
imp 12115 12122
imp 12123 89
imp 12124 89
imp 12107 12125
imp 12126 89
imp 12127 89
imp 254 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
imp 12136 1718
imp 12137 89
imp 12138 89
imp 11545 12139
imp 12140 89
imp 12141 89
imp 12099 12142
imp 12143 89
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
imp 12097 12156
imp 12157 89
imp 12092 12158
imp 12159 89
= 591 59
imp 12161 89
imp 12160 12162
imp 12163 89
imp 12164 89
imp 12087 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
= 9851 591
imp 11353 12174
= 11398 591
imp 12176 89
all 12177
imp 12178 89
imp 12179 1561
imp 12180 89
imp 12175 12181
imp 12182 89
= 11501 795
imp 12184 89
all 12185
imp 12186 89
imp 12187 191
+ 795 1
= 12189 994
imp 12190 89
all 12191
imp 12192 89
+ 1256 112
= 12194 1219
= 634 11413
imp 12196 89
all 12197
imp 12198 89
+ 11418 127
= 17 12200
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 12199 12205
imp 12206 89
imp 12207 89
imp 11411 12208
imp 12209 89
imp 12210 89
imp 254 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12219 1718
imp 12220 89
imp 12221 89
imp 11545 12222
imp 12223 89
imp 12224 89
imp 12195 12225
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
imp 12236 89
all 12237
imp 12238 89
imp 12193 12239
imp 12240 89
imp 12188 12241
imp 12242 89
imp 12243 2193
imp 12244 89
imp 12245 89
imp 2316 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
= 274 59
imp 12254 12255
imp 12183 12256
imp 12173 12257
+ 1576 1
= 12259 2556
imp 12260 89
all 12261
imp 12262 89
imp 12263 191
+ 2556 1
= 12265 1135
imp 12266 89
all 12267
imp 12268 89
+ 12052 112
= 12270 1248
= 169 9336
imp 12272 89
all 12273
imp 12274 89
imp 12275 924
all 12276
all 12277
* 8792 5
s 12279
= 1002 12280
imp 12281 89
all 12282
imp 12283 89
* 1 12280
+ 12285 274
= 17 12286
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 12284 12291
imp 12292 89
imp 12293 89
imp 12278 12294
imp 12295 89
imp 12296 89
imp 254 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
+ 9126 51
= 169 12306
imp 12307 89
all 12308
imp 12309 89
imp 12310 924
all 12311
all 12312
s 11979
* 12314 5
s 12315
= 634 12316
imp 12317 89
all 12318
imp 12319 89
* 1 12316
+ 12321 127
= 17 12322
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
imp 12320 12327
imp 12328 89
imp 12329 89
imp 12313 12330
imp 12331 89
imp 12332 89
imp 254 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 12341 1718
imp 12342 89
imp 12343 89
imp 12305 12344
imp 12345 89
imp 12346 89
imp 12271 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 12269 12361
imp 12362 89
imp 12264 12363
imp 12364 89
= 762 59
imp 12366 89
imp 12365 12367
imp 12368 89
imp 12369 89
imp 2643 12370
imp 12371 89
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
+ 591 5
= 12379 762
imp 11402 12380
= 12189 762
imp 12382 89
all 12383
imp 12384 89
imp 12385 1561
imp 12386 89
imp 12381 12387
imp 12388 89
= 12259 994
imp 12390 89
all 12391
imp 12392 89
imp 12393 191
+ 994 1
= 12395 1135
imp 12396 89
all 12397
imp 12398 89
+ 1219 112
= 12400 1248
= 634 11520
imp 12402 89
all 12403
imp 12404 89
+ 11525 127
= 17 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 12405 12411
imp 12412 89
imp 12413 89
imp 11518 12414
imp 12415 89
imp 12416 89
imp 254 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 1718
imp 12426 89
imp 12427 89
imp 12305 12428
imp 12429 89
imp 12430 89
imp 12401 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12399 12445
imp 12446 89
imp 12394 12447
imp 12448 89
imp 12449 2193
imp 12450 89
imp 12451 89
imp 1284 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
imp 12460 12039
imp 12389 12461
imp 12378 12462
all 12463
= 169 12108
imp 12465 89
all 12466
imp 12467 89
imp 12468 924
all 12469
all 12470
s 12052
* 12472 5
s 12473
= 634 12474
imp 12475 89
all 12476
imp 12477 89
* 1 12474
+ 12479 127
= 17 12480
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 12478 12485
imp 12486 89
imp 12487 89
imp 12471 12488
imp 12489 89
imp 12490 89
imp 254 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
+ 1257 1
= 12500 11976
imp 12501 89
all 12502
imp 12503 89
imp 12504 191
+ 11976 1
= 12506 1256
imp 12507 89
all 12508
imp 12509 89
+ 2607 112
= 12511 1211
= 169 9552
imp 12513 89
all 12514
imp 12515 89
imp 12516 924
all 12517
all 12518
* 9127 5
s 12520
= 1002 12521
imp 12522 89
all 12523
imp 12524 89
* 1 12521
+ 12526 274
= 17 12527
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
imp 12525 12532
imp 12533 89
imp 12534 89
imp 12519 12535
imp 12536 89
imp 12537 89
imp 254 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
+ 9336 51
= 169 12547
imp 12548 89
all 12549
imp 12550 89
imp 12551 924
all 12552
all 12553
s 12100
* 12555 5
s 12556
= 634 12557
imp 12558 89
all 12559
imp 12560 89
* 1 12557
+ 12562 127
= 17 12563
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 12561 12568
imp 12569 89
imp 12570 89
imp 12554 12571
imp 12572 89
imp 12573 89
imp 254 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 1718
imp 12583 89
imp 12584 89
imp 12546 12585
imp 12586 89
imp 12587 89
imp 12512 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12510 12602
imp 12603 89
imp 12505 12604
imp 12605 89
imp 12606 2236
imp 12607 89
imp 12608 89
imp 12499 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
+ 762 5
= 12618 795
imp 12193 12619
= 12395 795
imp 12621 89
all 12622
imp 12623 89
imp 12624 1561
imp 12625 89
imp 12620 12626
imp 12627 89
= 12500 1135
imp 12629 89
all 12630
imp 12631 89
imp 12632 191
+ 1135 1
= 12634 1256
imp 12635 89
all 12636
imp 12637 89
+ 1248 112
= 12639 1211
= 634 12280
imp 12641 89
all 12642
imp 12643 89
+ 12285 127
= 17 12645
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
imp 12644 12650
imp 12651 89
imp 12652 89
imp 12278 12653
imp 12654 89
imp 12655 89
imp 254 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 1718
imp 12665 89
imp 12666 89
imp 12546 12667
imp 12668 89
imp 12669 89
imp 12640 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12638 12684
imp 12685 89
imp 12633 12686
imp 12687 89
imp 12688 2193
imp 12689 89
imp 12690 89
imp 5277 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
imp 12699 2192
imp 12628 12700
imp 12617 12701
all 12702
all 12703
+ 1220 1
= 12705 2593
imp 12706 89
all 12707
imp 12708 89
imp 12709 191
= 2599 1219
imp 12711 89
all 12712
imp 12713 89
= 2605 8683
v n21
= 169 12716
imp 12717 89
all 12718
imp 12719 89
imp 12720 924
all 12721
all 12722
* 9337 5
s 12724
= 1002 12725
imp 12726 89
all 12727
imp 12728 89
* 1 12725
+ 12730 274
= 17 12731
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
imp 12729 12736
imp 12737 89
imp 12738 89
imp 12723 12739
imp 12740 89
imp 12741 89
imp 254 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12750 2646
imp 12751 89
imp 12752 89
imp 12715 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12714 12767
imp 12768 89
imp 12710 12769
imp 12770 89
imp 12771 2236
imp 12772 89
imp 12773 89
imp 2592 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
= 128 1135
imp 12783 89
all 12784
imp 12785 89
= 135 994
imp 12786 12787
= 12634 127
imp 12789 89
all 12790
imp 12791 89
imp 12792 1561
imp 12793 89
imp 12788 12794
imp 12795 89
= 12705 584
imp 12797 89
all 12798
imp 12799 89
imp 12800 191
= 1204 1219
imp 12802 89
all 12803
imp 12804 89
= 1209 8683
imp 12750 2213
imp 12807 89
imp 12808 89
imp 12806 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12805 12823
imp 12824 89
imp 12801 12825
imp 12826 89
imp 12827 2193
imp 12828 89
imp 12829 89
imp 1194 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12838 2192
imp 12796 12839
imp 12782 12840
all 12841
all 12842
all 12843
spec 2702 584 3714
spec 12844 274 12845
spec 12704 127 12846
spec 12464 1 12847
spec 12258 5 12848
= 11501 112
imp 12850 89
all 12851
imp 12852 89
imp 12853 191
= 113 994
imp 12855 89
all 12856
imp 12857 89
= 1871 1219
imp 11545 1948
imp 12860 89
imp 12861 89
imp 12859 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12858 12876
imp 12877 89
imp 12854 12878
imp 12879 89
imp 12880 12162
imp 12881 89
imp 12882 89
imp 1537 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
= 861 1
+ 51 274
= 1 2593
+ 1 584
= 1204 12895
spec 15 274 3714
spec 12896 51 12897
refl 7545
law 12899
subst 12894 7545 12893 12898 12900
= 2593 1
= 7195 193
add0 274
law 12904
refl 7155
law 12906
subst 12903 7154 274 12905 12907
addS 274 0
law 12909
subst 12902 7155 635 12908 12910
subst 12894 7545 635 12911 12900
subst 12892 7545 12893 12898 12912
subst 12892 12893 7545 12901 12913
subst 12891 635 7545 12914 3714
mp 12051 12849 12915
mp 11868 12916 3714
mp 11612 12917 3714
mp 11926 11930 12918
mp 11899 11925 12919
+ 6850 1
= 12921 127
imp 12922 89
all 12923
imp 12924 89
= 11891 6850
imp 12926 89
all 12927
imp 12928 89
* 762 127
= 11905 12930
imp 12931 89
all 12932
imp 12933 89
+ 12930 1
= 12935 5
imp 12936 89
all 12937
imp 12938 89
imp 12939 11909
imp 12934 12940
+ 4104 1
= 12942 17
imp 12943 89
all 12944
imp 12945 89
= 12942 5
imp 12947 89
all 12948
imp 12949 89
imp 108 12950
imp 12946 12951
all 12952
* 584 17
spec 125 64 3714
spec 12953 12954 12955
spec 12941 112 12956
imp 11875 89
all 12958
imp 12959 89
* 762 5
= 11905 12961
imp 12962 89
all 12963
imp 12964 89
imp 121 12965
imp 11874 12966
= 113 795
imp 12968 89
all 12969
imp 12970 89
+ 421 1
* 795 5
= 12972 12973
imp 12974 89
all 12975
imp 12976 89
imp 108 12977
imp 12971 12978
all 12979
spec 157 1 3714
spec 156 584 12981
spec 12980 5 12982
spec 12967 17 12983
imp 11353 1205
imp 12179 191
imp 12986 89
imp 12985 12987
imp 12988 89
= 8 762
imp 12990 89
all 12991
imp 12992 89
imp 12989 12993
= 25 795
imp 12995 89
all 12996
imp 12997 89
imp 12998 12990
= 12189 17
imp 13000 89
all 13001
imp 13002 89
imp 13003 191
imp 13004 89
imp 12999 13005
imp 13006 89
= 8 795
imp 13008 89
all 13009
imp 13010 89
imp 13007 13011
all 13012
spec 2706 584 3714
spec 13013 274 13014
spec 12994 1 13015
mp 11868 13016 3714
mp 12960 12984 13017
imp 4664 1019
imp 13019 89
imp 13020 89
imp 254 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
imp 12243 2236
imp 13030 89
imp 13031 89
imp 2316 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 6959 121
imp 13040 13041
imp 12449 2821
imp 13043 89
imp 13044 89
imp 1284 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 1607 4888
all 13054
all 13055
imp 13056 5506
imp 13057 89
imp 13058 89
imp 254 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
imp 13067 108
imp 13053 13068
all 13069
spec 13070 5 3714
spec 13042 17 13071
mp 11612 13072 3714
mp 13029 13073 3714
mp 447 13018 13074
mp 12929 12957 13075
= 12954 112
= 6850 1
imp 13078 12939
spec 110 12954 3714
spec 13079 112 13080
= 1 127
= 127 1
* 17 584
= 1 6850
* 591 1
= 13086 7330
spec 66 584 3714
spec 13087 17 13088
refl 12954
law 13090
subst 13085 12954 13084 13089 13091
= 2256 5113
imp 13093 89
all 13094
imp 13095 89
+ 5118 584
= 17 13097
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 13096 13102
imp 13103 89
imp 13104 89
imp 6344 13105
imp 13106 89
imp 13107 89
imp 254 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
= 2256 1145
imp 13117 89
all 13118
imp 13119 89
+ 1150 584
= 17 13121
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
imp 13120 13126
imp 13127 89
imp 13128 89
imp 6601 13129
imp 13130 89
imp 13131 89
imp 254 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
= 737 2023
imp 13141 89
all 13142
imp 13143 89
+ 2028 112
= 17 13145
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13144 13150
imp 13151 89
imp 13152 89
imp 6398 13153
imp 13154 89
imp 13155 89
imp 254 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
* 112 591
= 1 13165
imp 13164 13166
imp 13140 13167
imp 13056 1627
imp 13169 89
imp 13170 89
imp 254 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 1683 4888
all 13180
all 13181
= 737 1689
imp 13183 89
all 13184
imp 13185 89
+ 1694 112
= 17 13187
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 13186 13192
imp 13193 89
imp 13194 89
imp 13182 13195
imp 13196 89
imp 13197 89
imp 254 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
= 1 2719
imp 13206 13207
imp 13179 13208
all 13209
imp 2781 4960
all 13211
all 13212
imp 13213 2800
imp 13214 89
imp 13215 89
imp 254 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
= 1 3017
imp 13224 13225
imp 6795 13226
all 13227
all 13228
spec 2818 584 3714
spec 13229 274 13230
spec 13210 17 13231
spec 13168 112 13232
mp 13029 13233 3714
mp 13116 13234 3714
subst 13083 13084 12954 13092 13235
refl 112
law 13237
subst 13082 112 12954 13236 13238
mp 13077 13081 13239
mp 12925 13076 13240
mp 11895 12920 13241
mp 2541 3714 13242
intro 13243
gen 13244
mp 11870 11889 13245
intro 13246
dne 13247
mp 132 3714 13248
intro 13249
gen 13250
mp 11812 11859 13251
intro 13252
dne 13253
mp 117 3714 13254
intro 13255
gen 13256
mp 11791 11810 13257
intro 13258
dne 13259
intro 13260
intro 13261
gen 13262
gen 13263
intro 13264
gen 13265
mp 11681 11789 13266
gen 13267
mp 2838 11650 13268
intro 13269
* 127 584
s 13271
+ 13272 1
= 13273 2786
imp 13274 89
all 13275
imp 13276 89
+ 2791 13271
= 17 13278
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
imp 13277 13283
imp 13284 89
imp 13285 89
imp 2784 13286
imp 13287 89
imp 13288 89
imp 254 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
= 634 6252
imp 13298 89
all 13299
imp 13300 89
+ 6257 127
= 17 13302
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 13301 13307
imp 13308 89
imp 13309 89
imp 6249 13310
imp 13311 89
imp 13312 89
imp 254 13313
imp 13314 89
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 6249 8275
imp 13322 89
imp 13323 89
imp 254 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 13332 104
imp 13321 13333
imp 6288 10547
imp 13335 89
imp 13336 89
imp 254 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 6288 8546
imp 13346 89
imp 13347 89
imp 254 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
imp 13356 104
imp 13345 13357
all 13358
imp 1472 4477
all 13360
all 13361
imp 13362 1526
imp 13363 89
imp 13364 89
imp 254 13365
imp 13366 89
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
imp 13362 1491
imp 13374 89
imp 13375 89
imp 254 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
imp 13384 104
imp 13373 13385
all 13386
all 13387
spec 2776 112 3714
spec 13388 168 13389
spec 13359 1 13390
spec 13334 2812 13391
mp 2811 13392 3714
s 13165
+ 13394 1
= 13395 6252
imp 13396 89
all 13397
imp 13398 89
+ 6257 13165
= 17 13400
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
imp 13399 13405
imp 13406 89
imp 13407 89
imp 6249 13408
imp 13409 89
imp 13410 89
imp 254 13411
imp 13412 89
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
imp 4352 13419
imp 865 4391
all 13421
all 13422
= 6478 874
imp 13424 89
all 13425
imp 13426 89
+ 879 6476
= 17 13428
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13427 13433
imp 13434 89
imp 13435 89
imp 13423 13436
imp 13437 89
imp 13438 89
imp 254 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 11805 13447
all 13448
spec 902 112 3714
spec 13449 17 13450
spec 13420 5 13451
mp 2771 13452 3714
mp 13297 13393 13453
intro 13454
intro 13455
gen 13456
gen 13457
gen 13458
gen 13459
mp 2819 13270 13460
intro 13461
= 634 2786
imp 13463 89
all 13464
imp 13465 89
+ 2791 127
= 17 13467
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
imp 13466 13472
imp 13473 89
imp 13474 89
imp 2784 13475
imp 13476 89
imp 13477 89
imp 254 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
imp 2811 104
imp 13486 13487
all 13488
all 13489
imp 2775 13490
all 13491
imp 4295 1371
imp 13493 89
imp 13494 89
imp 254 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 4306 104
imp 13503 13504
all 13505
all 13506
ind 2775
spec 11732 5 11733
mp 13503 13509 3714
subst 5851 51 1 11736 13510
intro 13511
intro 13512
gen 13513
gen 13514
mp 13507 13508 13515
= 17 4353
imp 13517 89
imp 4352 13518
imp 13519 89
imp 13520 89
all 13521
imp 6187 4408
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
imp 13332 13527
imp 13423 1457
imp 13529 89
imp 13530 89
imp 254 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
imp 13384 7312
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 13539 13544
all 13545
spec 2759 112 3714
spec 13546 17 13547
spec 13528 5 13548
mp 13486 13549 3714
= 17 4406
imp 13551 89
imp 6187 13552
imp 13553 89
imp 13554 89
all 13555
imp 4688 7312
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 13356 13561
spec 7339 112 7340
spec 13562 5 13563
mp 13321 13564 3714
= 112 17
= 13084 1
mp 13551 3714 3714
intro 13568
intro 13569
mp 13553 3714 13570
intro 13571
dne 13572
subst 10155 17 4406 13573 10533
= 13084 7310
imp 4637 1054
imp 13576 89
imp 13577 89
imp 254 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 4688 5851
imp 13029 13587
imp 6959 104
imp 6612 13589
all 13590
spec 13591 5 3714
spec 13588 1 13592
= 112 275
imp 13594 89
imp 13586 13595
mp 13586 3714 3714
intro 13597
intro 13598
mp 13596 3714 13599
intro 13600
dne 13601
mp 13586 13593 13602
mp 6187 3714 3714
intro 13604
intro 13605
mp 13553 3714 13606
intro 13607
dne 13608
mp 6187 13603 13609
refl 275
law 13611
subst 13575 5 1 13610 13612
subst 13567 4406 17 13574 13613
mp 13594 3714 3714
intro 13615
intro 13616
mp 13596 3714 13617
intro 13618
dne 13619
subst 13083 275 17 13614 13620
mp 13566 3714 13621
intro 13622
gen 13623
mp 13556 13565 13624
intro 13625
dne 13626
mp 37 3714 13627
intro 13628
gen 13629
mp 13522 13550 13630
intro 13631
dne 13632
intro 13633
intro 13634
gen 13635
gen 13636
intro 13637
gen 13638
mp 13492 13516 13639
gen 13640
mp 2777 13462 13641
intro 13642
imp 13522 89
= 112 4406
imp 13645 89
imp 6187 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
* 635 17
s 13652
= 7 13653
imp 13654 89
all 13655
imp 13656 89
* 1 13653
+ 13658 5
= 112 13659
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
imp 13657 13664
imp 13665 89
imp 13666 89
all 13667
= 274 266
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 264 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
all 13678
spec 410 5 3714
spec 13679 1 13680
spec 408 112 13681
= 127 7310
imp 13683 89
imp 4688 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
spec 13687 1 3714
= 127 247
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
imp 245 13695
imp 13696 89
= 584 266
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
imp 264 13702
imp 13703 89
= 584 3024
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
imp 3023 13709
imp 13710 89
imp 13704 13711
imp 1069 13712
all 13713
all 13714
= 169 1074
imp 13716 89
all 13717
imp 13718 89
+ 1079 17
= 127 13720
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
imp 13719 13725
imp 13726 89
imp 13727 89
imp 13715 13728
imp 13729 89
imp 13730 89
imp 13697 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
spec 6185 17 3714
= 239 6027
imp 13738 89
all 13739
imp 13740 89
* 1 6027
+ 13742 51
= 112 13743
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 13741 13748
imp 13749 89
* 278 127
s 13751
= 2721 13752
imp 13753 89
all 13754
imp 13755 89
* 1 13752
+ 13757 2719
= 274 13758
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13756 13763
imp 13764 89
imp 819 13765
imp 1472 13766
all 13767
all 13768
imp 13769 13667
imp 13770 89
imp 13771 89
imp 13750 13772
imp 13773 89
spec 13734 5 3714
mp 13750 3714 3714
= 7 456
imp 13777 89
all 13778
imp 13779 89
* 1 456
+ 13781 5
= 584 13782
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13780 13787
imp 13788 89
* 5169 274
s 13790
= 3019 13791
imp 13792 89
all 13793
imp 13794 89
* 1 13791
+ 13796 3017
= 584 13797
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 13795 13802
imp 13803 89
imp 13789 13804
imp 8755 13805
* 278 584
s 13807
= 4378 13808
imp 13809 89
all 13810
imp 13811 89
* 1 13808
+ 13813 4376
= 591 13814
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
imp 13812 13819
imp 13820 89
imp 600 13821
imp 6285 13822
all 13823
spec 13824 5 3714
spec 13806 1 13825
= 5247 1038
imp 13827 89
all 13828
imp 13829 89
= 11398 5
imp 13831 89
all 13832
imp 13833 89
imp 13834 5560
imp 11087 13835
spec 6021 584 6023
spec 13836 861 13837
mp 1472 13838 3714
spec 102 584 3714
mp 13830 13839 13840
mp 2781 13826 13841
mp 819 13842 3714
intro 13843
intro 13844
gen 13845
gen 13846
mp 13769 3714 13847
mp 13666 13848 3714
intro 13849
mp 13771 13776 13850
intro 13851
mp 13774 13775 13852
intro 13853
mp 13736 13737 13854
intro 13855
mp 6187 3714 13856
* 1743 17
s 13858
= 2408 13859
imp 13860 89
all 13861
imp 13862 89
* 1 13859
+ 13864 2406
= 112 13865
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
imp 13863 13870
imp 13871 89
= 634 13859
imp 13873 89
all 13874
imp 13875 89
+ 13864 127
= 112 13877
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
imp 13876 13882
imp 13883 89
* 6250 112
s 13885
= 1002 13886
imp 13887 89
all 13888
imp 13889 89
* 1 13886
+ 13891 274
= 127 13892
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
imp 13890 13897
imp 13898 89
= 7 13886
imp 13900 89
all 13901
imp 13902 89
+ 13891 5
= 127 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13903 13909
imp 13910 89
imp 13911 13083
imp 13899 13912
* 6292 127
s 13914
= 169 13915
imp 13916 89
all 13917
imp 13918 89
* 1 13915
+ 13920 17
= 274 13921
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
imp 13919 13926
imp 13927 89
= 7 13915
imp 13929 89
all 13930
imp 13931 89
+ 13920 5
= 274 13933
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 13932 13938
imp 13939 89
imp 13940 104
imp 13928 13941
all 13942
= 169 456
imp 13944 89
all 13945
imp 13946 89
+ 13781 17
= 584 13948
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 13947 13953
imp 13954 89
imp 13789 104
imp 13955 13956
all 13957
all 13958
= 591 534
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 532 13964
imp 13965 89
= 591 689
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
imp 688 13971
imp 13972 89
imp 13973 104
imp 13966 13974
all 13975
all 13976
all 13977
spec 702 17 3714
spec 13978 5 13979
spec 13959 633 13980
spec 13943 112 13981
spec 13913 4406 13982
mp 13884 13983 3714
= 1002 635
imp 13985 89
all 13986
imp 13987 89
= 2256 861
imp 13989 89
all 13990
imp 13991 89
* 861 112
s 13993
= 7 13994
imp 13995 89
all 13996
imp 13997 89
* 1 13994
+ 13999 5
= 127 14000
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
imp 13998 14005
imp 14006 89
= 832 13886
imp 14008 89
all 14009
imp 14010 89
+ 13891 830
= 127 14012
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
imp 14011 14017
imp 14018 89
imp 14007 14019
imp 13992 14020
imp 2781 13766
all 14022
spec 14023 127 3714
spec 14021 1 14024
spec 92 633 3714
mp 13988 14025 14026
mp 13666 14027 3714
mp 13872 13984 14028
mp 13645 13857 14029
intro 14030
mp 13648 13690 14031
intro 14032
mp 13689 3714 14033
intro 14034
gen 14035
mp 13668 13682 14036
intro 14037
dne 14038
intro 14039
mp 1456 3714 3714
intro 14041
intro 14042
mp 2708 3714 14043
intro 14044
dne 14045
mp 1456 14040 14046
intro 14047
mp 868 3714 3714
intro 14049
intro 14050
mp 2708 3714 14051
intro 14052
dne 14053
mp 868 14048 14054
intro 14055
mp 2709 3714 3714
intro 14057
intro 14058
mp 2711 3714 14059
intro 14060
dne 14061
mp 2709 14056 14062
intro 14063
mp 254 3714 3714
intro 14065
intro 14066
mp 2711 3714 14067
intro 14068
dne 14069
mp 254 14064 14070
intro 14071
mp 2712 14072 3714
mp 13651 3714 14073
intro 14074
gen 14075
mp 2714 3714 14076
intro 14077
dne 14078
mp 13644 3714 14079
intro 14080
gen 14081
mp 2717 3714 14082
intro 14083
dne 14084
intro 14085
gen 14086
gen 14087
gen 14088
mp 2760 13643 14089
intro 14090
imp 117 89
= 13 17
spec 352 5 3714
+ 5 17
= 14095 1
mp 2439 3714 3714
intro 14097
intro 14098
mp 2442 3714 14099
intro 14100
dne 14101
imp 707 89
imp 14103 436
spec 206 17 3714
spec 14104 5 14105
mp 14092 14106 3714
mp 447 14102 14107
spec 15 1 3714
spec 14 5 14109
subst 14096 8 17 14108 14110
mp 14093 14094 14111
intro 14112
mp 354 3714 14113
intro 14114
mp 2440 3714 3714
intro 14116
intro 14117
mp 2442 3714 14118
intro 14119
dne 14120
mp 117 14121 3714
subst 4292 1 0 14122 4312
subst 436 0 1 14123 5707
mp 354 3714 14124
intro 14125
mp 14092 14115 14126
intro 14127
dne 14128
intro 14129
gen 14130
gen 14131
gen 14132
mp 2707 14091 14133
intro 14134
imp 1037 5350
imp 14136 89
imp 14137 89
imp 254 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
all 14147
spec 988 112 3714
= 112 69
imp 2234 89
all 14151
= 11013 17
imp 14153 89
all 14154
imp 14155 89
imp 14156 191
= 1133 1135
imp 11057 1835
imp 14159 89
imp 14160 89
imp 14158 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
imp 11874 14175
imp 14176 89
imp 14157 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
spec 2141 274 3714
spec 14182 127 14183
= 127 421
+ 591 51
= 11013 14186
imp 14187 89
all 14188
imp 14189 89
imp 14190 191
+ 14186 1
= 14192 762
imp 14193 89
all 14194
imp 14195 89
+ 2556 112
= 14197 1135
imp 12499 1718
imp 14199 89
imp 14200 89
imp 11057 14201
imp 14202 89
imp 14203 89
imp 14198 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14196 14218
imp 14219 89
imp 14191 14220
imp 14221 89
imp 14222 89
all 14223
= 11392 17
imp 14225 89
all 14226
imp 14227 89
imp 14228 191
= 1133 1256
imp 11438 1835
imp 14231 89
imp 14232 89
imp 14230 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
imp 12998 14247
imp 14248 89
imp 14229 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
spec 2141 584 3714
spec 14254 7545 14255
= 274 4698
= 584 1
* 8156 1
* 1038 112
* 14260 5
= 14261 1
* 1 861
* 17 14263
* 5 1038
* 112 14265
= 14266 1
* 17 6022
* 274 127
= 1 14269
* 112 5989
= 4570 14271
imp 11348 1561
imp 11057 5280
imp 14274 89
imp 14275 89
imp 11354 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
imp 11353 14290
imp 14291 89
imp 14273 14292
imp 14293 89
imp 12255 89
imp 12243 14295
imp 14296 89
imp 14297 89
imp 2316 14298
imp 14299 89
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 12449 12040
imp 14307 89
imp 14308 89
imp 1284 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
imp 14314 89
all 14315
imp 14316 89
imp 1610 9889
imp 14318 89
imp 14319 89
imp 254 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
= 127 328
imp 11486 14329
imp 14328 14330
imp 14317 14331
imp 12688 12162
imp 14333 89
imp 14334 89
imp 5277 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 12243 12255
imp 2316 14344
imp 14343 14345
all 14346
= 12705 1256
imp 14348 89
all 14349
imp 14350 89
imp 14351 191
+ 1256 1
= 14353 1219
imp 14354 89
all 14355
imp 14356 89
+ 1211 112
= 14358 8683
= 634 12521
imp 14360 89
all 14361
imp 14362 89
+ 12526 127
= 17 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 14363 14369
imp 14370 89
imp 14371 89
imp 12519 14372
imp 14373 89
imp 14374 89
imp 254 14375
imp 14376 89
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
imp 14383 1718
imp 14384 89
imp 14385 89
imp 12750 14386
imp 14387 89
imp 14388 89
imp 14359 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 14357 14403
imp 14404 89
imp 14352 14405
imp 14406 89
imp 14407 2236
imp 14408 89
imp 14409 89
imp 11462 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 12449 2192
imp 1284 14419
imp 14418 14420
all 14421
all 14422
+ 8692 1
= 14424 584
imp 14425 89
all 14426
imp 14427 89
imp 14428 191
= 1204 1248
imp 14430 89
all 14431
imp 14432 89
= 1209 8791
v n22
= 169 14435
imp 14436 89
all 14437
imp 14438 89
imp 14439 924
all 14440
all 14441
* 9553 5
s 14443
= 1002 14444
imp 14445 89
all 14446
imp 14447 89
* 1 14444
+ 14449 274
= 17 14450
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
imp 14448 14455
imp 14456 89
imp 14457 89
imp 14442 14458
imp 14459 89
imp 14460 89
imp 254 14461
imp 14462 89
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 14469 2213
imp 14470 89
imp 14471 89
imp 14434 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 14433 14486
imp 14487 89
imp 14429 14488
imp 14489 89
imp 14490 2236
imp 14491 89
imp 14492 89
imp 1194 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
= 12500 127
imp 14502 89
all 14503
imp 14504 89
imp 14505 191
= 128 1256
imp 14507 89
all 14508
imp 14509 89
= 1567 1211
imp 12546 2170
imp 14512 89
imp 14513 89
imp 14511 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 14510 14528
imp 14529 89
imp 14506 14530
imp 14531 89
imp 14532 2192
imp 2166 14533
imp 14501 14534
all 14535
all 14536
all 14537
spec 2254 591 3714
spec 14538 584 14539
spec 14423 112 14540
spec 14347 17 14541
spec 14332 5 14542
mp 14306 14543 3714
mp 1170 14544 3714
mp 14294 14545 3714
subst 13082 112 69 14546 13238
* 274 421
= 14548 1
* 5 4547
= 1 14271
= 14271 1
* 11890 127
* 11900 1
* 17 328
= 14554 14555
* 148 1
* 112 59
= 14557 14558
all 14559
spec 86 5 3714
spec 14560 17 14561
spec 14556 127 14562
* 69 127
* 421 274
= 14565 4406
= 328 2749
spec 66 17 3714
spec 14567 5 14568
refl 14564
law 14570
subst 14566 69 11890 14569 14571
= 1 14565
* 421 1
* 112 70
= 14574 14575
all 7448
spec 86 17 3714
spec 14577 5 14578
spec 14576 127 14579
subst 14573 14564 14268 14580 14571
subst 14552 14564 14553 14572 14581
subst 14552 14553 14550 14563 14582
refl 14268
law 14584
subst 14551 14268 14550 14583 14585
* 127 11890
* 274 11900
= 14588 1
* 5 146
* 17 3055
= 14591 70
refl 14590
law 14593
subst 14592 146 4547 4573 14594
* 6022 17
* 5989 1
* 17 4570
= 14597 14598
spec 14560 127 14561
spec 14599 17 14600
* 6127 17
* 6091 112
= 14603 2749
refl 14602
law 14605
subst 14604 6127 6022 6238 14606
= 1 14603
* 6091 1
* 274 70
= 14609 14610
* 4588 1
* 584 59
= 14612 14613
all 14614
spec 86 127 3714
spec 14615 5 14616
spec 14611 17 14617
subst 14608 14602 14587 14618 14606
subst 14589 14602 14596 14607 14619
subst 14589 14596 14590 14601 14620
subst 14589 14590 14550 14595 14621
= 14548 4570
* 127 69
refl 14624
law 14625
subst 14623 69 11890 14569 14626
subst 14549 14587 14550 14622 14627
subst 14549 14550 14268 14586 14628
subst 14272 69 112 14547 14629
refl 4698
law 14631
subst 14270 4698 14268 14630 14632
= 14266 328
= 3058 591
imp 11353 14635
imp 12179 1202
imp 14637 89
imp 14636 14638
imp 14639 89
= 11013 1038
imp 14641 89
all 14642
imp 14643 89
imp 14644 191
= 1197 762
imp 14646 89
all 14647
imp 14648 89
+ 1611 112
= 14650 1135
= 634 8623
imp 14652 89
all 14653
imp 14654 89
+ 8628 127
= 17 14656
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 14655 14661
imp 14662 89
imp 14663 89
imp 8620 14664
imp 14665 89
imp 14666 89
imp 254 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 14675 1718
imp 14676 89
imp 14677 89
imp 11057 14678
imp 14679 89
imp 14680 89
imp 14651 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
all 14693
imp 14694 89
imp 14649 14695
imp 14696 89
imp 14645 14697
imp 14698 89
imp 11396 2480
imp 11462 2487
imp 14701 89
imp 14702 89
imp 11438 14703
imp 14704 89
imp 14705 89
imp 11404 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 11402 14720
imp 14721 89
imp 14700 14722
imp 14723 89
= 11392 1003
imp 14725 89
all 14726
imp 14727 89
imp 14728 1561
= 11013 795
imp 14730 89
all 14731
imp 14732 89
+ 1576 112
= 14734 1256
= 634 8695
imp 14736 89
all 14737
imp 14738 89
+ 8700 127
= 17 14740
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
imp 14739 14745
imp 14746 89
imp 14747 89
imp 8691 14748
imp 14749 89
imp 14750 89
imp 254 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
all 14757
imp 14758 89
imp 14759 1644
imp 14760 89
imp 14761 89
imp 11438 14762
imp 14763 89
imp 14764 89
imp 14735 14765
imp 14766 89
imp 14767 89
all 14768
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
imp 14733 14779
imp 14780 89
imp 14729 14781
imp 14782 89
imp 11402 11350
imp 12385 191
imp 14785 89
imp 14784 14786
imp 14787 89
= 14265 70
imp 14788 14789
imp 14783 14790
imp 14724 14791
imp 12187 5041
imp 12219 5144
imp 14794 89
imp 14795 89
imp 11545 14796
imp 14797 89
imp 14798 89
imp 12195 14799
imp 14800 89
imp 14801 89
all 14802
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
imp 12193 14813
imp 14814 89
imp 14793 14815
imp 14816 89
= 11501 1143
imp 14818 89
all 14819
imp 14820 89
imp 14821 1561
= 11392 994
imp 14823 89
all 14824
imp 14825 89
+ 1257 112
= 14827 1219
= 634 8802
imp 14829 89
all 14830
imp 14831 89
+ 8807 127
= 17 14833
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
imp 14832 14838
imp 14839 89
imp 14840 89
imp 8799 14841
imp 14842 89
imp 14843 89
imp 254 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14852 1644
imp 14853 89
imp 14854 89
imp 11545 14855
imp 14856 89
imp 14857 89
imp 14828 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
all 14870
imp 14871 89
imp 14826 14872
imp 14873 89
imp 14822 14874
imp 14875 89
imp 12193 11399
imp 12624 191
imp 14878 89
imp 14877 14879
imp 14880 89
* 5 1003
= 14882 328
imp 14881 14883
imp 14876 14884
imp 14817 14885
all 14886
imp 12393 2480
imp 12425 2487
imp 14889 89
imp 14890 89
imp 12305 14891
imp 14892 89
imp 14893 89
imp 12401 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 12399 14908
imp 14909 89
imp 14888 14910
imp 14911 89
= 12259 1611
imp 14913 89
all 14914
imp 14915 89
imp 14916 1561
= 11501 1135
imp 14918 89
all 14919
imp 14920 89
+ 1220 112
= 14922 1248
= 634 9237
imp 14924 89
all 14925
imp 14926 89
+ 9242 127
= 17 14928
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 14927 14933
imp 14934 89
imp 14935 89
imp 9235 14936
imp 14937 89
imp 14938 89
imp 254 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 14947 1644
imp 14948 89
imp 14949 89
imp 12305 14950
imp 14951 89
imp 14952 89
imp 14923 14953
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
all 14965
imp 14966 89
imp 14921 14967
imp 14968 89
imp 14917 14969
imp 14970 89
imp 12399 12190
= 12634 994
imp 14973 89
all 14974
imp 14975 89
imp 14976 191
imp 14977 89
imp 14972 14978
imp 14979 89
* 5 1143
= 14981 70
imp 14980 14982
imp 14971 14983
imp 14912 14984
all 14985
all 14986
imp 14505 2480
imp 12546 2490
imp 14989 89
imp 14990 89
imp 14511 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
imp 14510 15005
imp 15006 89
imp 14988 15007
imp 15008 89
= 12500 633
imp 15010 89
all 15011
imp 15012 89
imp 15013 1561
= 634 1256
imp 15015 89
all 15016
imp 15017 89
= 1678 1211
imp 12546 2515
imp 15020 89
imp 15021 89
imp 15019 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 15018 15036
imp 15037 89
imp 15014 15038
imp 15039 89
= 113 1135
imp 14510 15041
= 14353 127
imp 15043 89
all 15044
imp 15045 89
imp 15046 191
imp 15047 89
imp 15042 15048
imp 15049 89
imp 15050 2547
imp 15040 15051
imp 15009 15052
all 15053
all 15054
all 15055
spec 2554 591 3714
spec 15056 584 15057
spec 14987 5 15058
spec 14887 1 15059
spec 14792 127 15060
mp 14294 15061 3714
= 11392 5
imp 15063 89
all 15064
imp 15065 89
imp 15066 1561
= 992 1256
imp 1065 1644
imp 15069 89
imp 15070 89
imp 11438 15071
imp 15072 89
imp 15073 89
imp 15068 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 13011 15088
imp 15089 89
imp 15067 15090
imp 15091 89
= 14186 1
+ 51 584
= 1 1038
= 1038 1
+ 1 591
= 5247 15097
spec 15 584 3714
spec 15098 51 15099
= 1 14186
s 7146
= 15102 193
add0 584
law 15104
refl 7195
law 15106
subst 15103 7194 584 15105 15107
addS 584 0
law 15109
subst 15093 7195 861 15108 15110
refl 2593
law 15112
subst 15101 2593 861 15111 15113
subst 15096 2593 15094 15100 15114
refl 861
law 15116
subst 15095 861 15094 15115 15117
subst 15093 15094 861 15118 15100
subst 15092 2593 861 15119 3714
mp 14699 15062 15120
mp 14640 15121 3714
refl 14264
law 15123
subst 14634 14263 6022 15122 15124
subst 14267 14268 4698 14633 15125
* 1 13084
+ 8109 15127
= 1 14266
+ 1 7310
* 17 15130
+ 5 830
* 112 15132
= 15133 1
* 17 7310
+ 70 15135
* 112 830
+ 148 15137
= 15138 1
+ 8109 15135
+ 2812 15137
+ 2812 1
= 15141 15142
= 15137 1
* 8109 584
* 2812 1
* 5 328
= 15146 15147
spec 85 17 7435
spec 15148 584 15149
* 70 584
* 148 591
= 15152 7330
spec 14567 1 14568
refl 15151
law 15155
subst 15153 70 8109 15154 15156
= 1 15152
spec 14577 1 14578
spec 14559 584 15159
subst 15158 15151 15135 15160 15156
subst 15144 15151 15145 15157 15161
subst 15144 15145 15127 15150 15162
refl 15140
law 15164
subst 15143 15135 15127 15163 15165
+ 1 15137
= 15138 15167
refl 15136
law 15169
subst 15168 70 8109 15154 15170
subst 15139 15140 15128 15166 15171
* 112 8
+ 148 328
= 15173 15174
* 127 8
+ 6127 6664
= 15176 15177
all 15178
spec 74 17 3714
spec 15179 1 15180
spec 15175 7310 15181
subst 15134 15136 15128 15172 15182
= 14265 1
* 1 15094
+ 51 591
* 5 15186
= 15187 1
+ 52 7310
+ 2844 830
+ 1 830
= 15190 15191
spec 53 1 3714
refl 15189
law 15194
subst 15192 52 1 15193 15195
* 5 231
+ 2844 59
= 15197 15198
spec 74 1 3714
spec 73 51 15200
spec 15199 584 15201
subst 15188 15189 15130 15196 15202
= 14265 59
refl 14263
law 15205
subst 15204 861 15094 15115 15206
subst 15184 15185 15130 15203 15207
subst 14634 14263 15130 15208 15124
subst 14267 15131 15128 15183 15209
subst 15129 14264 15128 15210 15124
+ 17 13084
* 15212 1
+ 112 13165
* 15214 5
= 15215 1
* 13084 1
+ 70 15217
* 13165 5
+ 148 15219
= 15220 1
+ 8109 15217
+ 2812 15219
= 15223 15142
= 15219 1
* 17 4589
* 112 6150
= 15227 328
spec 13087 1 13088
refl 15226
law 15230
subst 15228 4589 7310 15229 15231
* 13165 1
* 112 13086
= 15233 15234
spec 14577 584 14578
spec 15235 1 15236
subst 15225 15226 15135 15232 15237
subst 15225 15135 15127 15163 15238
refl 15222
law 15240
subst 15224 15217 15127 15239 15241
+ 1 15219
= 15220 15243
refl 15218
law 15245
subst 15244 70 8109 15154 15246
subst 15221 15222 15128 15242 15247
* 15214 1
+ 328 15233
= 15249 15250
* 7555 1
+ 6664 59
= 15252 15253
all 15254
spec 80 17 3714
spec 15255 13084 15256
spec 15251 1 15257
subst 15216 15218 15128 15248 15258
= 14261 64
= 14260 1
* 15094 17
* 15186 112
= 15263 1
+ 6026 12954
+ 6037 6850
= 15266 1
+ 17 12954
+ 112 6850
= 15269 113
refl 15268
law 15271
subst 15270 12954 13084 13089 15272
+ 1 6850
= 15266 15274
spec 56 17 3714
refl 15265
law 15277
subst 15275 6026 17 15276 15278
subst 15267 15268 15212 15273 15279
* 15186 1
+ 55 13086
= 15281 15282
spec 4055 584 4056
spec 15283 17 15284
subst 15264 15265 15212 15280 15285
= 14260 2749
refl 8156
law 15288
subst 15287 861 15094 15115 15289
subst 15261 15262 15212 15286 15290
refl 14259
law 15292
subst 15260 8156 15212 15291 15293
subst 14262 15213 15128 15259 15294
subst 14262 15128 14264 15211 15295
subst 14262 14264 4698 15126 15296
= 169 11976
imp 15298 89
all 15299
imp 15300 89
imp 15301 924
all 15302
all 15303
* 1143 274
s 15305
+ 15306 1
s 2604
* 15308 5
s 15309
= 15307 15310
imp 15311 89
all 15312
imp 15313 89
* 1 15310
+ 15315 15305
= 17 15316
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
imp 15314 15321
imp 15322 89
imp 15323 89
imp 15304 15324
imp 15325 89
imp 15326 89
imp 254 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
* 1611 584
s 15336
+ 15337 1
= 15338 11940
imp 15339 89
all 15340
imp 15341 89
+ 11945 15336
= 17 15343
imp 15344 89
all 15345
imp 15346 89
imp 15347 89
imp 15342 15348
imp 15349 89
imp 15350 89
imp 11937 15351
imp 15352 89
imp 15353 89
imp 254 15354
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
* 14260 1
= 584 15363
imp 12038 15364
imp 15362 15365
imp 12378 15366
= 795 59
imp 15368 89
imp 12606 15369
imp 15370 89
imp 15371 89
imp 12499 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
imp 12160 12161
imp 12087 15381
imp 15380 15382
all 15383
= 12705 2615
imp 15385 89
all 15386
imp 15387 89
imp 15388 191
+ 2615 1
= 15390 1219
imp 15391 89
all 15392
imp 15393 89
+ 12108 112
= 15395 8683
+ 9552 51
= 169 15397
imp 15398 89
all 15399
imp 15400 89
imp 15401 924
all 15402
all 15403
s 12306
* 15405 5
s 15406
= 634 15407
imp 15408 89
all 15409
imp 15410 89
* 1 15407
+ 15412 127
= 17 15413
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
imp 15411 15418
imp 15419 89
imp 15420 89
imp 15404 15421
imp 15422 89
imp 15423 89
imp 254 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15432 1718
imp 15433 89
imp 15434 89
imp 12750 15435
imp 15436 89
imp 15437 89
imp 15396 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 15394 15452
imp 15453 89
imp 15389 15454
imp 15455 89
imp 15456 2236
imp 15457 89
imp 15458 89
imp 12014 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 12365 2192
imp 2643 15468
imp 15467 15469
all 15470
all 15471
spec 14538 2593 14539
spec 15472 274 15473
spec 15384 8156 15474
spec 15367 1 15475
mp 12173 15476 3714
imp 583 924
all 15478
all 15479
= 15338 2863
imp 15481 89
all 15482
imp 15483 89
+ 2868 15336
= 17 15485
imp 15486 89
all 15487
imp 15488 89
imp 15489 89
imp 15484 15490
imp 15491 89
imp 15492 89
imp 15480 15493
imp 15494 89
imp 15495 89
imp 254 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
subst 15101 2593 15094 15100 15113
subst 15096 15094 2593 15505 15115
imp 1610 5506
imp 15507 89
imp 15508 89
imp 254 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
* 1611 112
s 15518
+ 15519 1
= 15520 1689
imp 15521 89
all 15522
imp 15523 89
+ 1694 15518
= 17 15525
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 15524 15530
imp 15531 89
imp 15532 89
imp 1686 15533
imp 15534 89
imp 15535 89
imp 254 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15517 15544
spec 984 584 3714
spec 15545 17 15546
mp 1170 15547 3714
subst 15504 861 2593 15506 15548
mp 15335 15477 15549
mp 14222 15550 3714
subst 14258 14259 4698 15297 15551
mp 14257 3714 15552
intro 15553
gen 15554
mp 14224 14256 15555
intro 15556
dne 15557
mp 14185 3714 15558
intro 15559
gen 15560
mp 14152 14184 15561
intro 15562
dne 15563
mp 14150 3714 15564
intro 15565
gen 15566
mp 14148 14149 15567
intro 15568
dne 15569
intro 15570
intro 15571
intro 15572
gen 15573
gen 15574
gen 15575
gen 15576
gen 15577
mp 2703 14135 15578
intro 15579
imp 1560 89
* 17 373
+ 2546 15582
+ 70 15582
= 15583 15584
* 17 633
+ 15586 1
= 15587 7799
= 15586 148
imp 15588 15589
* 112 635
+ 15591 1
= 15592 8
= 15591 5
imp 15593 15594
all 15595
spec 40 2546 3714
spec 15596 70 15597
spec 15590 15582 15598
* 112 633
+ 15586 15600
= 15601 1
* 18 373
* 9758 633
= 15604 1
* 193 112
+ 148 15600
= 15606 15607
= 1 7555
mp 2537 3714 3714
intro 15610
intro 15611
mp 2544 3714 15612
intro 15613
dne 15614
= 2256 5
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
imp 15620 8857
spec 1416 127 3714
spec 15621 112 15622
mp 15581 15623 3714
mp 1566 15615 15624
refl 113
law 15626
subst 15609 113 127 15625 15627
subst 9765 127 113 15628 9767
s 7555
* 15630 112
= 15631 1
+ 17 11900
+ 8109 15633
= 1 15607
= 15607 1
+ 8109 15582
+ 2812 15600
= 15638 15142
= 15600 1
* 17 4554
* 112 7531
= 15642 1
* 17 51
+ 15644 11900
+ 10096 4104
+ 1 4104
= 15646 15647
spec 53 17 3714
refl 15645
law 15650
subst 15648 15644 17 15649 15651
* 112 231
+ 10096 328
= 15653 15654
spec 15179 51 15180
spec 15655 112 15656
subst 15643 15645 15633 15652 15657
= 15600 328
refl 15582
law 15660
subst 15659 373 4554 8132 15661
subst 15640 15641 15633 15658 15662
refl 15637
law 15664
subst 15639 15582 15633 15663 15665
+ 1 15600
= 15607 15667
refl 15584
law 15669
subst 15668 70 8109 15154 15670
subst 15636 15637 15634 15666 15671
subst 15635 15584 15634 15672 15670
+ 51 4601
* 15674 17
+ 5 127
+ 51 15676
* 15677 112
= 15678 1
+ 8109 11900
+ 17 15680
+ 112 15142
+ 2812 113
= 15682 15683
spec 7539 8109 7540
spec 15684 11900 15685
* 4601 17
+ 6026 15687
* 15676 112
+ 6037 15689
= 15690 1
+ 17 15687
+ 112 15689
= 15693 113
= 15689 1
+ 8109 421
+ 2812 4698
= 15697 15142
spec 7439 17 7440
refl 15696
law 15700
subst 15698 421 11900 15699 15701
* 15676 1
+ 59 6664
= 15703 15704
spec 80 1 3714
spec 79 112 15706
spec 15705 17 15707
subst 15695 15696 15680 15702 15708
refl 15692
law 15710
subst 15694 15687 15680 15709 15711
+ 1 15689
= 15690 15713
refl 15688
law 15715
subst 15714 6026 17 15276 15716
subst 15691 15692 15681 15712 15717
* 15677 1
+ 55 15703
= 15719 15720
spec 4055 4601 4056
spec 15721 17 15722
subst 15679 15688 15681 15718 15723
subst 15679 15681 15634 15686 15724
= 15631 2749
s 113
= 15630 1
+ 4601 51
+ 15676 51
= 15730 1
+ 1 4554
+ 5 231
= 15733 3926
spec 34 1 3714
spec 33 51 15735
spec 15734 112 15736
+ 1 4605
+ 5 7543
= 15739 8
refl 15738
law 15741
subst 15740 4605 4554 8115 15742
+ 15676 1
= 15744 7537
spec 23 1 3714
spec 22 112 15746
spec 15745 51 15747
subst 15731 15738 15732 15743 15748
subst 15731 15732 15674 15737 15749
s 4601
= 1 15730
+ 4601 0
s 15753
+ 15676 0
s 15755
= 15756 193
add0 4601
law 15758
refl 15754
law 15760
subst 15757 15753 4601 15759 15761
addS 4601 0
law 15763
subst 15731 15754 15751 15762 15764
refl 15729
law 15766
subst 15752 15729 15751 15765 15767
= 15630 193
spec 8113 1 8114
refl 15727
law 15771
subst 15769 113 4601 15770 15772
subst 15728 15751 15729 15768 15773
subst 15728 15729 15674 15750 15774
* 15727 17
refl 15776
law 15777
subst 15726 15727 15674 15775 15778
subst 15632 15675 15634 15725 15779
subst 15632 15634 15584 15673 15780
subst 15608 113 127 15629 15781
= 1 7877
= 18 0
imp 1748 15784
+ 584 274
* 59 15786
= 15787 17
imp 15788 89
imp 1099 15789
imp 15790 89
imp 15791 89
imp 1714 15792
imp 15793 89
imp 15794 89
imp 1785 15795
imp 15796 89
imp 15797 89
imp 1750 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 639 15812
imp 15813 89
imp 15785 15814
imp 15815 89
* 1 633
= 7877 15817
imp 10750 15818
imp 11344 15819
* 1 635
= 1073 15821
imp 10808 15822
imp 10953 15823
all 15824
= 1039 2472
imp 8777 15826
imp 11078 15827
all 15828
all 15829
spec 2478 127 3714
spec 15830 112 15831
spec 15825 17 15832
spec 15820 18 15833
mp 2511 15834 3714
imp 10674 5588
+ 591 127
* 59 15837
= 15838 17
imp 15839 89
imp 1099 15840
imp 15841 89
imp 15842 89
imp 9187 15843
imp 15844 89
imp 15845 89
imp 10704 15846
imp 15847 89
imp 15848 89
imp 10680 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
imp 10679 15863
imp 15864 89
imp 15836 15865
imp 15866 89
imp 10898 15867
imp 11344 15868
spec 11012 17 11137
spec 15869 5 15870
mp 2511 15871 3714
mp 2536 15872 3714
mp 15816 15835 15873
refl 7867
law 15875
subst 15783 7867 15603 15874 15876
subst 15605 7867 15584 15782 15877
+ 2812 15633
+ 5 15879
= 1 15604
* 14095 4554
+ 17 112
* 15883 7531
= 15884 1
+ 8082 15633
+ 17 4547
+ 15887 1
+ 17 7942
= 15888 15889
+ 112 8
= 159 15891
all 15892
spec 23 5 3714
spec 15893 2812 15894
spec 15890 15633 15895
* 5 4554
+ 15897 15641
* 17 7531
+ 15899 15642
= 15900 1
+ 8082 15641
+ 15887 15642
= 15903 15888
refl 15902
law 15905
subst 15904 15641 15633 15658 15906
+ 1 15642
= 15900 15908
= 15899 1
+ 2844 2812
+ 15644 4547
= 15912 7943
refl 15911
law 15914
subst 15913 2844 5 7244 15915
* 17 231
+ 15644 70
= 15917 15918
all 15175
spec 74 5 3714
spec 15920 51 15921
spec 15919 112 15922
subst 15910 15911 8082 15916 15923
refl 15898
law 15925
subst 15909 15897 8082 15924 15926
subst 15901 15902 15886 15907 15927
* 15883 1
+ 70 328
= 15929 15930
* 135 1
+ 328 59
= 15932 15933
all 15934
spec 80 5 3714
spec 15935 17 15936
spec 15931 4554 15937
subst 15885 15898 15886 15928 15938
subst 15885 15886 15880 15896 15939
* 14095 373
* 15883 633
= 15942 15929
refl 15941
law 15944
subst 15943 373 4554 8132 15945
= 15604 15817
spec 4602 5 4603
refl 15603
law 15949
subst 15947 18 14095 15948 15950
subst 15605 15941 15882 15946 15951
subst 15605 15882 15880 15940 15952
subst 15881 15603 15880 15953 15950
+ 8082 15582
+ 15887 15600
= 15956 15888
refl 15955
law 15958
subst 15957 15582 15633 15663 15959
= 15601 15667
= 15586 1
= 15586 70
refl 2546
law 15964
subst 15963 373 4554 8132 15965
subst 15962 15897 8082 15924 15966
refl 15583
law 15968
subst 15961 2546 8082 15967 15969
subst 15602 15955 15886 15960 15970
subst 15602 15886 15880 15896 15971
subst 15602 15880 15603 15954 15972
subst 15602 15603 15584 15878 15973
mp 15585 15599 15974
mp 2547 3714 15975
intro 15976
= 15586 64
imp 2340 191
imp 2260 15979
= 1197 17
imp 15981 89
all 15982
imp 15983 89
imp 15984 191
= 25 591
imp 15986 89
all 15987
imp 15988 89
= 1133 994
imp 1247 1835
imp 15991 89
imp 15992 89
imp 15990 15993
imp 15994 89
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
all 16005
imp 16006 89
imp 15989 16007
imp 16008 89
imp 15985 16009
imp 16010 89
imp 16011 191
imp 15984 16012
all 16013
spec 1860 127 3714
spec 16014 112 16015
spec 15980 17 16016
mp 1560 16017 3714
mp 2511 16018 3714
subst 10155 17 0 16019 10533
* 0 5
= 15817 16021
imp 10898 191
imp 10871 16023
spec 16014 373 16015
spec 16024 5 16025
= 128 633
imp 16027 89
all 16028
imp 16029 89
imp 5076 15619
imp 2260 16031
= 1197 5
imp 16033 89
all 16034
imp 16035 89
imp 108 16036
imp 15984 16037
all 16038
spec 125 633 3714
spec 16039 112 16040
spec 16032 373 16041
mp 1560 16042 3714
spec 102 112 3714
mp 16030 16043 16044
mp 1672 16026 16045
mp 2536 16046 3714
subst 4509 5 0 16047 4511
* 0 633
= 16049 1
= 1 16021
spec 49 1 3714
refl 48
law 16053
subst 16051 48 0 16052 16054
* 0 4554
spec 49 4554 3714
= 16049 48
* 0 373
refl 16059
law 16060
subst 16058 373 4554 8132 16061
subst 16050 16056 0 16057 16062
subst 16050 0 48 16055 16063
subst 16022 0 5 16048 16064
subst 15978 0 17 16020 16065
mp 2547 3714 16066
intro 16067
mp 15581 15977 16068
intro 16069
dne 16070
intro 16071
intro 16072
intro 16073
gen 16074
gen 16075
gen 16076
gen 16077
gen 16078
mp 2555 15580 16079
intro 16080
imp 1865 89
= 1002 5
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
= 8 274
imp 16088 89
all 16089
imp 16090 89
imp 16087 16091
spec 1416 112 3714
spec 16092 17 16093
mp 16082 16094 3714
= 7867 2546
imp 1001 4677
imp 16097 89
imp 16098 89
imp 254 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
all 16108
spec 988 127 3714
= 7877 15586
* 861 127
= 16112 15591
imp 1099 89
all 16114
spec 988 17 3714
* 1038 274
* 127 861
= 16117 16118
= 69 193
imp 16120 89
all 16121
= 59 0
imp 16123 89
spec 198 59 3714
= 0 59
spec 6633 59 6634
= 231 148
imp 16128 89
all 16129
imp 16130 89
imp 235 16131
imp 565 16132
spec 326 5 3714
spec 16133 1 16134
imp 15517 235
spec 1826 584 3714
spec 16136 5 16137
mp 1920 16138 3714
mp 319 16135 16139
imp 14146 235
spec 1826 112 3714
spec 16141 1 16142
mp 1099 16143 3714
mp 235 16140 16144
mp 323 16127 16145
subst 7223 59 0 3714 7247
mp 16126 16146 16147
intro 16148
mp 16124 16125 16149
* 1003 584
* 274 1038
= 16151 16152
* 16151 193
* 16152 193
= 16154 16155
* 1143 591
* 16157 193
* 584 1003
* 16159 193
= 16158 16160
= 16157 16159
imp 16161 16162
* 1611 762
* 16164 193
= 16165 221
= 16164 5
imp 16166 16167
all 16168
spec 229 16151 3714
spec 16169 16152 16170
spec 16163 1 16171
* 16157 1
* 16159 1
= 16173 16174
* 16157 421
= 16176 1
* 69 584
* 1003 16178
* 16152 69
* 421 591
* 1143 16181
= 16182 1
* 1003 112
* 1143 127
= 16185 1
* 8165 5
* 16187 274
* 16184 17
* 16189 584
= 16190 1
* 5 5989
* 274 591
* 17 16193
* 5 16194
+ 16192 16195
* 16159 421
= 1 16197
= 16197 1
+ 274 16193
* 16200 11890
* 584 762
+ 584 16202
* 16203 11900
= 16204 1
* 274 11890
* 16193 11890
+ 16206 16207
* 584 11900
* 16202 11900
+ 16209 16210
= 16211 1
+ 16192 16207
* 17 5999
+ 16214 16210
+ 16214 1
= 16215 16216
= 16210 1
* 17 591
* 5 16219
* 274 16220
* 17 6476
* 584 16222
= 16223 1
* 274 16219
* 5 16225
* 584 6476
* 17 16227
= 16228 70
= 16227 1
* 5989 591
* 5999 1
* 112 4589
= 16232 16233
spec 14577 274 14578
spec 16234 591 16235
* 6091 591
* 6101 762
* 1 762
= 16238 16239
= 4589 7310
spec 66 274 3714
spec 16241 17 16242
refl 16237
law 16244
subst 16240 6091 5989 16243 16245
= 1 16238
* 6101 1
* 584 328
= 16248 16249
* 6150 1
* 591 59
= 16251 16252
all 16253
spec 86 274 3714
spec 16254 17 16255
spec 16250 591 16256
subst 16247 16237 16225 16257 16245
subst 16230 16237 16231 16246 16258
subst 16230 16231 16194 16236 16259
refl 16226
law 16261
subst 16229 16225 16194 16260 16262
* 275 16219
= 15217 15226
spec 14560 274 14561
spec 16265 16219 16266
* 7449 16219
* 12954 6476
* 1 6476
= 16269 16270
spec 16241 5 16242
refl 16268
law 16273
subst 16271 7449 275 16272 16274
= 1 16269
* 12954 1
* 584 70
= 16277 16278
spec 16254 5 16255
spec 16279 16219 16280
subst 16276 16268 16221 16281 16274
subst 16224 16268 16264 16275 16282
subst 16224 16264 16226 16267 16283
subst 16224 16226 16195 16263 16284
* 591 11890
* 274 16286
* 762 11900
* 584 16288
= 16289 4589
= 16288 1
* 591 17
* 5 16292
* 17 6891
= 16294 70
* 762 1
= 16296 16239
spec 66 591 3714
spec 16297 17 16298
refl 16293
law 16300
subst 16295 16292 16219 16299 16301
* 830 17
* 17 762
* 16304 1
* 17 16296
= 16305 16306
spec 14560 591 14561
spec 16307 17 16308
* 6150 17
* 762 17
* 16311 112
= 16312 2749
spec 16297 5 16298
refl 16310
law 16315
subst 16313 6150 830 16314 16316
= 1 16312
* 16311 1
* 762 70
= 16319 16320
* 12973 1
* 795 59
= 16322 16323
all 16324
spec 86 591 3714
spec 16325 5 16326
spec 16321 17 16327
subst 16318 16310 16286 16328 16316
subst 16291 16310 16303 16317 16329
subst 16291 16303 16293 16309 16330
subst 16291 16293 16220 16302 16331
refl 16287
law 16333
subst 16290 16286 16220 16332 16334
* 16202 1
* 584 16296
= 16336 16337
spec 16254 591 16255
spec 16338 11890 16339
subst 16218 16287 16221 16335 16340
subst 16218 16221 16195 16285 16341
refl 16213
law 16343
subst 16217 16207 16195 16342 16344
+ 1 16210
= 16211 16346
= 16209 1
* 5 6091
* 17 6101
= 16350 70
refl 16349
law 16352
subst 16351 6091 5989 16243 16353
* 275 17
spec 16265 17 16266
* 7449 17
* 12954 112
= 16358 2749
refl 16357
law 16360
subst 16359 7449 275 16272 16361
= 1 16358
spec 16279 17 16280
subst 16363 16357 16206 16364 16361
subst 16348 16357 16355 16362 16365
subst 16348 16355 16349 16356 16366
subst 16348 16349 16192 16354 16367
refl 16208
law 16369
subst 16347 16206 16192 16368 16370
subst 16212 16213 16196 16345 16371
* 16203 1
+ 4589 16336
= 16373 16374
* 12379 1
+ 13086 59
= 16376 16377
all 16378
spec 80 274 3714
spec 16379 16193 16380
spec 16375 11890 16381
subst 16205 16208 16196 16372 16382
* 16200 69
* 16203 421
= 16385 16373
refl 16384
law 16387
subst 16386 69 11890 14569 16388
* 1 421
= 16197 16390
= 16159 1
* 274 15186
+ 51 762
* 584 16394
= 16395 1
+ 4564 16193
* 584 51
+ 16398 16202
+ 1 16202
= 16399 16400
spec 53 274 3714
refl 16397
law 16403
subst 16401 4564 274 16402 16404
* 584 231
+ 16398 4589
= 16406 16407
* 591 8
+ 6150 13086
= 16409 16410
all 16411
spec 74 274 3714
spec 16412 51 16413
spec 16408 591 16414
subst 16396 16397 16200 16405 16415
= 16159 4589
= 1003 1
+ 1 762
= 11398 16419
spec 15 591 3714
spec 16420 51 16421
= 1 2564
= 2564 1
s 7186
= 16425 193
add0 591
law 16427
refl 15102
law 16429
subst 16426 7146 591 16428 16430
addS 591 0
law 16432
subst 16424 15102 1038 16431 16433
refl 14186
law 16435
subst 16423 14186 1038 16434 16436
subst 16418 14186 15186 16422 16437
refl 16152
law 16439
subst 16417 1038 15186 16438 16440
subst 16392 16393 16200 16416 16441
refl 16180
law 16443
subst 16391 16152 16200 16442 16444
subst 16199 16384 16201 16389 16445
subst 16199 16201 16196 16383 16446
subst 16198 16180 16196 16447 16444
+ 11890 16220
* 16449 274
+ 11900 16222
* 16451 584
= 16452 1
* 11890 274
* 16220 274
+ 16454 16455
* 11900 584
* 16222 584
+ 16457 16458
= 16459 1
+ 16192 16455
+ 16214 16458
= 16462 16216
= 16458 1
* 16219 274
* 5 16465
* 6476 584
* 17 16467
= 16468 70
= 16467 1
* 17 4809
* 112 3161
= 16472 328
spec 16297 274 16298
refl 16471
law 16475
subst 16473 4809 16193 16474 16476
* 6476 1
* 112 16296
= 16478 16479
spec 14577 591 14578
spec 16480 274 16481
subst 16470 16471 16194 16477 16482
refl 16466
law 16484
subst 16469 16465 16194 16483 16485
* 16222 1
* 17 16478
= 16487 16488
spec 14560 16219 14561
spec 16489 274 16490
subst 16464 16466 16195 16486 16491
refl 16461
law 16493
subst 16463 16455 16195 16492 16494
+ 1 16458
= 16459 16496
spec 14556 274 14562
refl 16456
law 16499
subst 16497 16454 16192 16498 16500
subst 16460 16461 16196 16495 16501
* 16451 1
+ 14554 16487
= 16503 16504
+ 4104 5
* 16506 1
* 4104 1
+ 16508 59
= 16507 16509
all 16510
spec 80 11890 3714
spec 16511 16220 16512
spec 16505 274 16513
subst 16453 16456 16196 16502 16514
= 16190 7310
= 16189 1
+ 17 16219
* 16518 5
+ 112 6476
* 16520 17
= 16521 1
* 16219 5
+ 69 16523
* 6476 17
+ 421 16525
= 16526 1
+ 11890 16523
+ 11900 16525
= 16529 11905
= 16525 1
* 17 830
* 112 16304
= 16533 1
* 11890 591
spec 14556 591 14562
* 69 591
* 421 762
= 16538 16239
refl 16537
law 16540
subst 16539 69 11890 14569 16541
= 1 16538
spec 14576 591 14579
subst 16543 16537 16532 16544 16541
subst 16534 16537 16535 16542 16545
subst 16534 16535 16220 16536 16546
* 17 6150
* 112 16311
= 16549 328
refl 16548
law 16551
subst 16550 6150 830 16314 16552
spec 16480 5 16481
subst 16531 16548 16532 16553 16554
subst 16531 16532 16220 16547 16555
refl 16528
law 16557
subst 16530 16523 16220 16556 16558
+ 1 16525
= 16526 16560
refl 16524
law 16562
subst 16561 69 11890 14569 16563
subst 16527 16528 16449 16559 16564
* 16520 1
+ 328 16478
= 16566 16567
spec 15255 16219 15256
spec 16568 5 16569
subst 16522 16524 16449 16565 16570
= 16189 8109
= 16184 1
* 15186 17
* 16394 112
= 16575 1
+ 6026 16292
+ 6037 6891
= 16578 1
+ 17 16292
+ 112 6891
= 16581 113
refl 16580
law 16583
subst 16582 16292 16219 16299 16584
+ 1 6891
= 16578 16586
refl 16577
law 16588
subst 16587 6026 17 15276 16589
subst 16579 16580 16518 16585 16590
* 16394 1
+ 55 16296
= 16592 16593
spec 4055 591 4056
spec 16594 17 16595
subst 16576 16577 16518 16591 16596
= 16184 2749
refl 8165
law 16599
subst 16598 1038 15186 16438 16600
subst 16573 16574 16518 16597 16601
refl 16187
law 16603
subst 16572 8165 16518 16602 16604
subst 16517 16519 16449 16571 16605
refl 16188
law 16607
subst 16516 16187 16449 16606 16608
subst 16191 16450 16196 16515 16609
subst 16191 16196 16180 16448 16610
= 1 16190
* 1611 274
s 16613
+ 16614 1
= 16615 1689
imp 16616 89
all 16617
imp 16618 89
+ 1694 16613
= 17 16620
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
imp 16619 16625
imp 16626 89
imp 16627 89
imp 1686 16628
imp 16629 89
imp 16630 89
imp 254 16631
imp 16632 89
imp 16633 89
all 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
* 1576 584
s 16640
+ 16641 1
= 16642 1760
imp 16643 89
all 16644
imp 16645 89
+ 1765 16640
= 17 16647
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
imp 16646 16652
imp 16653 89
imp 16654 89
imp 1757 16655
imp 16656 89
imp 16657 89
imp 254 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
+ 1038 127
= 16667 1003
= 8780 1003
imp 16669 89
all 16670
imp 16671 89
imp 16672 8895
= 11013 1143
imp 16674 89
all 16675
imp 16676 89
= 14734 1257
imp 14759 8943
imp 16679 89
imp 16680 89
imp 8827 16681
imp 16682 89
imp 16683 89
imp 16678 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16677 16698
imp 16699 89
imp 16673 16700
imp 16701 89
= 9218 1143
imp 16703 89
all 16704
imp 16705 89
imp 16706 8974
= 11392 1611
imp 16708 89
all 16709
imp 16710 89
= 14827 1220
imp 14852 9022
imp 16713 89
imp 16714 89
imp 9262 16715
imp 16716 89
imp 16717 89
imp 16712 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
imp 16711 16732
imp 16733 89
imp 16707 16734
imp 16735 89
+ 1003 274
= 16737 1143
* 1257 591
s 16739
+ 16740 1
= 16741 9382
imp 16742 89
all 16743
imp 16744 89
+ 9387 16739
= 17 16746
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
imp 16745 16751
imp 16752 89
imp 16753 89
imp 9380 16754
imp 16755 89
imp 16756 89
imp 254 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
all 16763
imp 16764 89
* 16184 1
* 16766 584
= 16767 16185
imp 16107 16768
imp 16666 16769
imp 16765 16770
imp 16738 16771
imp 16736 16772
= 9432 1611
imp 16774 89
all 16775
imp 16776 89
imp 16777 9118
= 11501 1576
imp 16779 89
all 16780
imp 16781 89
= 14922 8692
imp 14947 9193
imp 16784 89
imp 16785 89
imp 9476 16786
imp 16787 89
imp 16788 89
imp 16783 16789
imp 16790 89
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
imp 16782 16803
imp 16804 89
imp 16778 16805
imp 16806 89
+ 1143 584
= 16808 1611
* 1220 762
s 16810
+ 16811 1
= 16812 8623
imp 16813 89
all 16814
imp 16815 89
+ 8628 16810
= 17 16817
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
imp 16816 16822
imp 16823 89
imp 16824 89
imp 8620 16825
imp 16826 89
imp 16827 89
imp 254 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 1142 5460
imp 16837 89
imp 16838 89
imp 254 16839
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
all 16845
imp 16846 89
= 5139 16613
imp 16847 16848
imp 9407 16849
imp 16836 16850
imp 16809 16851
imp 16807 16852
all 16853
= 9611 1576
imp 16855 89
all 16856
imp 16857 89
= 762 0
imp 16858 16859
= 12259 1257
imp 16861 89
all 16862
imp 16863 89
+ 8692 112
= 16865 8613
= 634 9451
imp 16867 89
all 16868
imp 16869 89
+ 9456 127
= 17 16871
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 16870 16876
imp 16877 89
imp 16878 89
imp 9449 16879
imp 16880 89
imp 16881 89
imp 254 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
* 59 1256
= 16891 17
imp 16892 89
imp 1099 16893
imp 16894 89
imp 16895 89
imp 16890 16896
imp 16897 89
imp 16898 89
imp 9655 16899
imp 16900 89
imp 16901 89
imp 16866 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
all 16914
imp 16915 89
imp 16864 16916
imp 16917 89
imp 16860 16918
imp 16919 89
+ 1611 591
= 16921 1576
imp 15517 1286
imp 14675 16923
imp 8720 16924
imp 16922 16925
imp 16920 16926
all 16927
all 16928
+ 8621 1
= 16930 1257
imp 16931 89
all 16932
imp 16933 89
= 795 0
imp 16934 16935
= 12500 1220
imp 16937 89
all 16938
imp 16939 89
+ 8613 112
= 16941 8684
s 12716
= 169 16943
imp 16944 89
all 16945
imp 16946 89
imp 16947 924
all 16948
all 16949
* 9338 5
s 16951
= 1002 16952
imp 16953 89
all 16954
imp 16955 89
* 1 16952
+ 16957 274
= 17 16958
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
imp 16956 16963
imp 16964 89
imp 16965 89
imp 16950 16966
imp 16967 89
imp 16968 89
imp 254 16969
imp 16970 89
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
all 16975
imp 16976 89
= 634 9630
imp 16978 89
all 16979
imp 16980 89
+ 9635 127
= 17 16982
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
imp 16981 16987
imp 16988 89
imp 16989 89
imp 9628 16990
imp 16991 89
imp 16992 89
imp 254 16993
imp 16994 89
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
all 16999
imp 17000 89
* 59 1219
= 17002 17
imp 17003 89
imp 1099 17004
imp 17005 89
imp 17006 89
imp 17001 17007
imp 17008 89
imp 17009 89
imp 16977 17010
imp 17011 89
imp 17012 89
imp 16942 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
imp 16940 17027
imp 17028 89
imp 16936 17029
imp 17030 89
imp 1099 8939
imp 14759 17032
imp 8827 17033
imp 16678 17034
imp 17031 17035
all 17036
all 17037
all 17038
+ 8693 1
= 17040 1220
imp 17041 89
all 17042
imp 17043 89
imp 17044 1202
= 12705 8692
imp 17046 89
all 17047
imp 17048 89
+ 8684 112
= 17050 8792
s 14435
= 169 17052
imp 17053 89
all 17054
imp 17055 89
imp 17056 924
all 17057
all 17058
* 9554 5
s 17060
= 1002 17061
imp 17062 89
all 17063
imp 17064 89
* 1 17061
+ 17066 274
= 17 17067
imp 17068 89
all 17069
imp 17070 89
imp 17071 89
imp 17065 17072
imp 17073 89
imp 17074 89
imp 17059 17075
imp 17076 89
imp 17077 89
imp 254 17078
imp 17079 89
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
= 634 16952
imp 17087 89
all 17088
imp 17089 89
+ 16957 127
= 17 17091
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
imp 17090 17096
imp 17097 89
imp 17098 89
imp 16950 17099
imp 17100 89
imp 17101 89
imp 254 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 17107 89
all 17108
imp 17109 89
imp 17110 1290
imp 17111 89
imp 17112 89
imp 17086 17113
imp 17114 89
imp 17115 89
imp 17051 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
imp 17049 17130
imp 17131 89
imp 17045 17132
imp 17133 89
imp 14852 1543
imp 9262 17135
imp 16712 17136
imp 17134 17137
all 17138
all 17139
all 17140
all 17141
+ 8800 1
= 17143 584
imp 17144 89
all 17145
imp 17146 89
imp 17147 1202
= 1204 8613
imp 17149 89
all 17150
imp 17151 89
= 1209 9127
v n23
s 17154
= 169 17155
imp 17156 89
all 17157
imp 17158 89
imp 17159 924
all 17160
all 17161
s 16943
* 17163 5
s 17164
= 1002 17165
imp 17166 89
all 17167
imp 17168 89
* 1 17165
+ 17170 274
= 17 17171
imp 17172 89
all 17173
imp 17174 89
imp 17175 89
imp 17169 17176
imp 17177 89
imp 17178 89
imp 17162 17179
imp 17180 89
imp 17181 89
imp 254 17182
imp 17183 89
imp 17184 89
all 17185
imp 17186 89
imp 17187 89
all 17188
imp 17189 89
imp 17190 1293
imp 17191 89
imp 17192 89
imp 17153 17193
imp 17194 89
imp 17195 89
all 17196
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
imp 17152 17207
imp 17208 89
imp 17148 17209
imp 17210 89
= 1133 8692
imp 9476 1544
imp 17212 17213
imp 17211 17214
all 17215
all 17216
all 17217
all 17218
all 17219
spec 1553 1003 3714
spec 17220 1038 17221
spec 17142 274 17222
spec 17039 127 17223
spec 16929 16184 17224
spec 16854 8165 17225
spec 16773 5 17226
mp 16702 17227 3714
= 16737 1
s 15837
+ 762 274
s 17231
= 17232 193
refl 17230
law 17234
subst 17233 15837 762 3714 17235
+ 127 591
+ 51 17237
= 1 17232
= 17232 1
+ 17237 51
+ 274 762
+ 17242 51
= 17243 1
+ 127 15186
spec 7512 591 7518
+ 127 14186
+ 274 2564
= 17248 2262
refl 17247
law 17250
subst 17249 14186 15186 16422 17251
+ 17242 1
+ 274 11398
= 17253 17254
+ 9851 1
= 17256 7513
all 17257
spec 23 127 3714
spec 17258 591 17259
spec 17255 51 17260
subst 17244 17247 17245 17252 17261
subst 17244 17245 17238 17246 17262
s 17237
= 1 17243
+ 17237 0
s 17266
+ 17242 0
s 17268
= 17269 193
add0 17237
law 17271
refl 17267
law 17273
subst 17270 17266 17237 17272 17274
addS 17237 0
law 17276
subst 17244 17267 17264 17275 17277
refl 17241
law 17279
subst 17265 17241 17264 17278 17280
spec 16420 127 16421
subst 17233 15837 17237 17282 17235
subst 17240 17264 17241 17281 17283
subst 17240 17241 17238 17263 17284
subst 17239 17230 17238 17285 17235
+ 15186 127
+ 16394 274
= 17288 1
+ 51 15837
+ 51 17231
= 17291 231
refl 17290
law 17293
subst 17292 15837 17237 17282 17294
+ 16394 1
+ 51 11398
= 17296 17297
spec 3928 591 3929
spec 17298 127 17299
subst 17289 17290 17238 17295 17300
= 16737 4558
refl 16667
law 17303
subst 17302 1038 15186 16438 17304
subst 17229 17287 17238 17301 17305
subst 17229 17238 17230 17286 17306
subst 17229 17230 1003 17236 17307
mp 16668 17228 17308
= 2256 1578
imp 17310 89
all 17311
imp 17312 89
+ 1583 584
= 17 17314
imp 17315 89
all 17316
imp 17317 89
imp 17318 89
imp 17313 17319
imp 17320 89
imp 17321 89
imp 1575 17322
imp 17323 89
imp 17324 89
imp 254 17325
imp 17326 89
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
imp 1255 9945
imp 17334 89
imp 17335 89
imp 254 17336
imp 17337 89
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
* 1257 112
s 17345
+ 17346 1
= 17347 9382
imp 17348 89
all 17349
imp 17350 89
+ 9387 17345
= 17 17352
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
imp 17351 17357
imp 17358 89
imp 17359 89
imp 9380 17360
imp 17361 89
imp 17362 89
imp 254 17363
imp 17364 89
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
imp 17344 17371
spec 984 762 3714
spec 17372 112 17373
mp 17333 17374 3714
mp 16666 17309 17375
imp 1575 9916
imp 17377 89
imp 17378 89
imp 254 17379
imp 17380 89
imp 17381 89
all 17382
imp 17383 89
imp 17384 89
all 17385
imp 17386 89
* 1576 112
s 17388
+ 17389 1
= 17390 1760
imp 17391 89
all 17392
imp 17393 89
+ 1765 17388
= 17 17395
imp 17396 89
all 17397
imp 17398 89
imp 17399 89
imp 17394 17400
imp 17401 89
imp 17402 89
imp 1757 17403
imp 17404 89
imp 17405 89
imp 254 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
imp 17387 17414
spec 984 591 3714
spec 17415 17 17416
mp 1896 17417 3714
mp 16639 17376 17418
mp 1065 17419 3714
subst 16612 16188 16184 17420 16608
subst 16186 16188 16180 16611 17421
* 1143 1
= 16182 17423
= 15837 762
imp 11396 8974
imp 11462 9022
imp 17427 89
imp 17428 89
imp 11438 17429
imp 17430 89
imp 17431 89
imp 11404 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
all 17444
imp 17445 89
imp 11402 17446
imp 17447 89
imp 17426 17448
imp 17449 89
imp 12187 9118
imp 12219 9193
imp 17452 89
imp 17453 89
imp 11545 17454
imp 17455 89
imp 17456 89
imp 12195 17457
imp 17458 89
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
imp 12193 17471
imp 17472 89
imp 17451 17473
imp 17474 89
= 17231 795
= 1197 1259
imp 17477 89
all 17478
imp 17479 89
+ 1264 591
= 17 17481
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
imp 17480 17486
imp 17487 89
imp 17488 89
imp 1255 17489
imp 17490 89
imp 17491 89
imp 254 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
* 328 591
= 17501 127
imp 16107 17502
imp 17333 17503
imp 17500 17504
imp 17476 17505
imp 17475 17506
imp 12393 16859
imp 12425 16896
imp 17509 89
imp 17510 89
imp 12305 17511
imp 17512 89
imp 17513 89
imp 12401 17514
imp 17515 89
imp 17516 89
all 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
all 17526
imp 17527 89
imp 12399 17528
imp 17529 89
imp 17508 17530
imp 17531 89
+ 795 584
= 17533 994
= 11013 1222
imp 17535 89
all 17536
imp 17537 89
+ 1227 762
= 17 17539
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 17538 17544
imp 17545 89
imp 17546 89
imp 1218 17547
imp 17548 89
imp 17549 89
imp 254 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
= 1285 274
imp 16847 17559
imp 1284 17560
imp 17558 17561
imp 17534 17562
imp 17532 17563
all 17564
imp 12632 16935
imp 12664 17007
imp 17567 89
imp 17568 89
imp 12546 17569
imp 17570 89
imp 17571 89
imp 12640 17572
imp 17573 89
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
all 17581
imp 17582 89
imp 17583 89
all 17584
imp 17585 89
imp 12638 17586
imp 17587 89
imp 17566 17588
imp 17589 89
+ 994 591
= 17591 1135
imp 15517 8939
imp 5277 17593
imp 11057 17594
imp 17592 17595
imp 17590 17596
all 17597
all 17598
= 994 0
imp 14351 17600
* 59 1248
= 17602 17
imp 17603 89
imp 1099 17604
imp 17605 89
imp 17606 89
imp 14383 17607
imp 17608 89
imp 17609 89
imp 12750 17610
imp 17611 89
imp 17612 89
imp 14359 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
imp 14357 17627
imp 17628 89
imp 17601 17629
imp 17630 89
imp 1099 9018
imp 11462 17632
imp 11438 17633
imp 11404 17634
imp 17631 17635
all 17636
all 17637
all 17638
= 14424 1219
imp 17640 89
all 17641
imp 17642 89
imp 17643 1202
+ 1219 1
= 17645 1248
imp 17646 89
all 17647
imp 17648 89
+ 8683 112
= 17650 8791
= 634 12725
imp 17652 89
all 17653
imp 17654 89
+ 12730 127
= 17 17656
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
imp 17655 17661
imp 17662 89
imp 17663 89
imp 12723 17664
imp 17665 89
imp 17666 89
imp 254 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
imp 17672 89
all 17673
imp 17674 89
imp 17675 1290
imp 17676 89
imp 17677 89
imp 14469 17678
imp 17679 89
imp 17680 89
imp 17651 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
imp 17649 17695
imp 17696 89
imp 17644 17697
imp 17698 89
imp 12219 1543
imp 11545 17700
imp 12195 17701
imp 17699 17702
all 17703
all 17704
all 17705
all 17706
+ 8613 1
= 17708 584
imp 17709 89
all 17710
imp 17711 89
imp 17712 1202
= 1204 1211
imp 17714 89
all 17715
imp 17716 89
= 1209 9126
= 169 17154
imp 17719 89
all 17720
imp 17721 89
imp 17722 924
all 17723
all 17724
* 16943 5
s 17726
= 1002 17727
imp 17728 89
all 17729
imp 17730 89
* 1 17727
+ 17732 274
= 17 17733
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
imp 17731 17738
imp 17739 89
imp 17740 89
imp 17725 17741
imp 17742 89
imp 17743 89
imp 254 17744
imp 17745 89
imp 17746 89
all 17747
imp 17748 89
imp 17749 89
all 17750
imp 17751 89
imp 17752 1293
imp 17753 89
imp 17754 89
imp 17718 17755
imp 17756 89
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
imp 17717 17769
imp 17770 89
imp 17713 17771
imp 17772 89
= 1133 1248
imp 12305 1544
imp 17774 17775
imp 17773 17776
all 17777
all 17778
all 17779
all 17780
all 17781
spec 1553 762 3714
spec 17782 591 17783
spec 17707 584 17784
spec 17639 127 17785
spec 17599 112 17786
spec 17565 17 17787
spec 17507 5 17788
mp 17450 17789 3714
mp 17425 17790 3714
mp 17333 17791 3714
mp 1896 17792 3714
mp 1065 17793 3714
refl 16179
law 17795
subst 17424 16178 112 17794 17796
subst 16183 16184 16180 17422 17797
* 5 13084
* 17 16202
* 5 17800
+ 17799 17801
= 1 16182
* 16394 17799
+ 51 795
* 17 13165
* 17805 17806
= 17807 1
* 51 17799
* 762 17799
+ 17809 17810
* 51 17806
* 795 17806
+ 17812 17813
= 17814 1
+ 17799 17810
+ 17806 17813
+ 17806 1
= 17817 17818
= 17813 1
* 762 13084
* 5 17821
* 795 13165
* 17 17823
= 17824 70
= 17823 1
* 17 3161
* 112 4770
= 17828 328
* 795 1
* 1 795
= 17830 17831
spec 66 762 3714
spec 17832 584 17833
refl 17827
law 17835
subst 17829 3161 16202 17834 17836
* 16304 584
* 6507 1
* 112 17830
= 17839 17840
spec 14577 762 14578
spec 17841 584 17842
* 16311 584
* 795 112
* 17845 591
= 17846 7330
spec 17832 17 17833
refl 17844
law 17849
subst 17847 16311 16304 17848 17850
= 1 17846
* 17845 1
* 795 328
= 17853 17854
* 994 5
* 17856 1
* 994 59
= 17857 17858
all 17859
spec 86 762 3714
spec 17860 17 17861
spec 17855 584 17862
subst 17852 17844 17821 17863 17850
subst 17826 17844 17838 17851 17864
subst 17826 17838 17827 17843 17865
subst 17826 17827 17800 17837 17866
refl 17822
law 17868
subst 17825 17821 17800 17867 17869
* 2719 13084
* 17 795
* 17872 1
* 17 17830
= 17873 17874
spec 14560 762 14561
spec 17875 13084 17876
* 12961 13084
* 795 17
* 17879 13165
* 1 13165
= 17880 17881
spec 17832 5 17833
refl 17878
law 17884
subst 17882 12961 2719 17883 17885
= 1 17880
* 17879 1
* 795 70
= 17888 17889
spec 17860 5 17861
spec 17890 13084 17891
subst 17887 17878 17810 17892 17885
subst 17820 17878 17871 17886 17893
subst 17820 17871 17822 17877 17894
subst 17820 17822 17801 17870 17895
refl 17816
law 17897
subst 17819 17810 17801 17896 17898
+ 1 17813
= 17814 17900
spec 56 17799 3714
refl 17811
law 17903
subst 17901 17809 17799 17902 17904
subst 17815 17816 17802 17899 17905
* 17805 1
+ 55 17830
= 17907 17908
spec 4055 762 4056
spec 17909 17799 17910
subst 17808 17811 17802 17906 17911
* 16394 16178
* 17805 16181
= 17914 17907
= 16181 1
* 11890 584
spec 14556 584 14562
= 16181 7330
refl 16178
law 17920
subst 17919 69 11890 14569 17921
subst 17916 17917 17799 17918 17922
refl 17913
law 17924
subst 17915 16178 17799 17923 17925
* 1 16181
= 16182 17927
= 1143 1
+ 1 795
= 12189 17930
spec 15 762 3714
spec 17931 51 17932
= 1 2604
= 2604 1
+ 795 0
s 17936
= 17937 193
add0 762
law 17939
refl 16425
law 17941
subst 17938 7186 762 17940 17942
addS 762 0
law 17944
subst 17935 16425 1003 17943 17945
refl 2564
law 17947
subst 17934 2564 1003 17946 17948
subst 17929 2564 16394 17933 17949
subst 17928 1003 16394 17950 17796
subst 16183 17913 17804 17926 17951
subst 16183 17804 17802 17912 17952
subst 17803 16179 17802 17953 17796
* 16203 11890
* 591 795
+ 591 17956
* 17957 11900
= 17958 1
* 584 11890
* 16202 11890
+ 17960 17961
* 591 11900
* 17956 11900
+ 17963 17964
= 17965 1
+ 17799 17961
+ 17806 17964
= 17968 17818
= 17964 1
* 5 16304
* 584 17971
* 17 6507
* 591 17973
= 17974 1
* 584 16304
* 5 17976
* 591 6507
* 17 17978
= 17979 70
= 17978 1
* 13084 762
spec 15235 762 15236
* 12954 762
* 6850 795
= 17985 17831
refl 17984
law 17987
subst 17986 12954 13084 13089 17988
= 1 17985
* 6850 1
* 591 328
= 17991 17992
* 12961 1
* 762 59
= 17994 17995
all 17996
spec 86 584 3714
spec 17997 17 17998
spec 17993 762 17999
subst 17990 17984 17976 18000 17988
subst 17981 17984 17982 17989 18001
subst 17981 17982 17800 17983 18002
refl 17977
law 18004
subst 17980 17976 17800 18003 18005
* 2406 16304
* 16219 1
* 17 13086
= 18008 18009
spec 14560 584 14561
spec 18010 16304 18011
* 4588 16304
* 16292 6507
* 1 6507
= 18014 18015
spec 13087 5 13088
refl 18013
law 18018
subst 18016 4588 2406 18017 18019
= 1 18014
* 16292 1
* 591 70
= 18022 18023
spec 17997 5 17998
spec 18024 16304 18025
subst 18021 18013 17972 18026 18019
subst 17975 18013 18007 18020 18027
subst 17975 18007 17977 18012 18028
subst 17975 17977 17801 18006 18029
* 762 11890
* 584 18031
* 795 11900
* 591 18033
= 18034 13086
= 18033 1
* 5 16311
* 17 17845
= 18038 70
refl 18037
law 18040
subst 18039 16311 16304 17848 18041
* 2719 17
spec 17875 17 17876
* 12961 17
* 17879 112
= 18046 2749
refl 18045
law 18048
subst 18047 12961 2719 17883 18049
= 1 18046
spec 17890 17 17891
subst 18051 18045 18031 18052 18049
subst 18036 18045 18043 18050 18053
subst 18036 18043 18037 18044 18054
subst 18036 18037 17971 18042 18055
refl 18032
law 18057
subst 18035 18031 17971 18056 18058
* 17956 1
* 591 17830
= 18060 18061
spec 17997 762 17998
spec 18062 11890 18063
subst 17970 18032 17972 18059 18064
subst 17970 17972 17801 18030 18065
refl 17967
law 18067
subst 17969 17961 17801 18066 18068
+ 1 17964
= 17965 18070
= 17963 1
* 5 12954
* 17 6850
= 18074 70
refl 18073
law 18076
subst 18075 12954 13084 13089 18077
* 2406 17
spec 18010 17 18011
* 4588 17
* 16292 112
= 18082 2749
refl 18081
law 18084
subst 18083 4588 2406 18017 18085
= 1 18082
spec 18024 17 18025
subst 18087 18081 17960 18088 18085
subst 18072 18081 18079 18086 18089
subst 18072 18079 18073 18080 18090
subst 18072 18073 17799 18078 18091
refl 17962
law 18093
subst 18071 17960 17799 18092 18094
subst 17966 17967 17802 18069 18095
* 17957 1
+ 13086 18060
= 18097 18098
* 12618 1
+ 16296 59
= 18100 18101
all 18102
spec 80 584 3714
spec 18103 16202 18104
spec 18099 11890 18105
subst 17959 17962 17802 18096 18106
* 16203 69
* 17957 421
= 18109 18097
refl 18108
law 18111
subst 18110 69 11890 14569 18112
= 16176 16390
= 16157 1
* 16394 584
* 17805 591
= 18117 1
* 51 584
+ 18119 3161
* 51 591
+ 18121 4770
= 18122 1
+ 584 3161
+ 591 4770
= 18125 5247
refl 18124
law 18127
subst 18126 3161 16202 17834 18128
+ 1 4770
= 18122 18130
spec 56 584 3714
refl 18120
law 18133
subst 18131 18119 584 18132 18134
subst 18123 18124 16203 18129 18135
spec 17909 584 17910
subst 18118 18120 16203 18136 18137
= 16157 7330
refl 16151
law 18140
subst 18139 1003 16394 17950 18141
subst 18115 18116 16203 18138 18142
* 16151 69
refl 18144
law 18145
subst 18114 16151 16203 18143 18146
subst 16177 18108 17955 18113 18147
subst 16177 17955 17802 18107 18148
subst 16177 17802 16179 17954 18149
subst 16177 16179 16180 17798 18150
subst 16175 69 193 3714 18151
mp 16156 16172 18152
mp 16153 3714 18153
intro 18154
gen 18155
mp 16122 16150 18156
intro 18157
dne 18158
mp 16119 3714 18159
intro 18160
gen 18161
mp 16115 16116 18162
intro 18163
dne 18164
mp 16113 3714 18165
intro 18166
gen 18167
mp 16109 16110 18168
intro 18169
dne 18170
mp 16111 3714 18171
intro 18172
gen 18173
mp 16109 16110 18174
intro 18175
dne 18176
mp 16096 3714 18177
intro 18178
gen 18179
mp 1869 16095 18180
intro 18181
dne 18182
mp 2473 3714 18183
intro 18184
= 643 2546
imp 2191 191
imp 1560 18187
= 2256 17
imp 18189 89
all 18190
imp 18191 89
imp 18192 191
= 25 584
imp 18194 89
all 18195
imp 18196 89
= 1133 795
imp 2292 1835
imp 18199 89
imp 18200 89
imp 18198 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 18197 18215
imp 18216 89
imp 18193 18217
imp 18218 89
imp 18219 191
imp 18192 18220
all 18221
spec 1860 112 3714
spec 18222 17 18223
spec 18188 5 18224
mp 1865 18225 3714
mp 1944 18226 3714
subst 4509 5 0 18227 4511
* 633 0
* 1 373
= 18229 18230
imp 1748 191
imp 1785 1721
imp 18233 89
imp 18234 89
imp 1750 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
imp 639 18249
imp 18250 89
imp 18232 18251
imp 18252 89
imp 18253 191
imp 1748 18254
= 10670 17
imp 18256 89
all 18257
imp 18258 89
imp 18259 191
= 25 861
imp 18261 89
all 18262
imp 18263 89
= 1133 1143
imp 10704 1835
imp 18266 89
imp 18267 89
imp 18265 18268
imp 18269 89
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
all 18277
imp 18278 89
imp 18279 89
all 18280
imp 18281 89
imp 18264 18282
imp 18283 89
imp 18260 18284
imp 18285 89
imp 18286 191
imp 18259 18287
all 18288
spec 1860 373 3714
spec 18289 168 18290
spec 18255 1 18291
= 1744 6
imp 18293 89
all 18294
imp 18295 89
imp 16086 18296
spec 175 373 3714
spec 18297 17 18298
mp 1865 18299 3714
mp 2077 18292 18300
mp 2470 18301 3714
subst 4292 1 0 18302 4312
= 18229 1
* 0 168
= 1 16059
= 16059 1
* 0 4552
spec 49 4552 3714
= 16059 48
refl 18305
law 18311
subst 18310 168 4552 4624 18312
subst 18307 18308 0 18309 18313
subst 18306 18305 0 18314 18312
* 4554 0
mul0 4554
law 18317
* 1 0
= 18229 18319
* 373 0
refl 18321
law 18322
subst 18320 373 4554 8132 18323
subst 18304 18316 0 18318 18324
subst 18304 0 18305 18315 18325
subst 18231 0 1 18303 18326
subst 18186 0 5 18228 18327
mp 2473 3714 18328
intro 18329
mp 16082 18185 18330
intro 18331
dne 18332
intro 18333
intro 18334
gen 18335
gen 18336
gen 18337
gen 18338
mp 2479 16081 18339
intro 18340
imp 362 354
spec 206 5 3714
spec 18342 1 18343
mp 200 18344 3714
imp 1870 444
imp 132 191
imp 18347 89
imp 18346 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
spec 18351 1 3714
intro 3714
mp 2439 3714 18355
mp 117 3714 3714
intro 18357
dne 18358
intro 18359
mp 2440 18356 18360
intro 18361
mp 2443 18354 18362
intro 18363
mp 18353 3714 18364
intro 18365
gen 18366
mp 203 18345 18367
intro 18368
dne 18369
mp 2446 3714 18370
intro 18371
+ 1 0
= 18373 5
imp 204 18374
imp 108 990
imp 18376 89
imp 18375 18377
imp 18378 89
spec 2444 0 3714
= 6065 1
spec 214 1 3714
spec 213 5 18382
mp 204 18383 3714
mp 108 18384 3714
add0 1
law 18386
subst 18381 1 5 18385 18387
intro 18388
mp 18375 3714 18389
intro 5058
mp 18376 18390 18391
intro 18392
mp 18379 18380 18393
intro 18394
mp 2446 3714 18395
intro 18396
mp 200 18372 18397
intro 18398
dne 18399
gen 18400
gen 18401
mp 2448 18341 18402
intro 18403
= 5 51
= 17 51
= 634 6027
imp 18407 89
all 18408
imp 18409 89
+ 13742 127
= 112 18411
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
imp 18410 18416
imp 18417 89
= 7 6027
imp 18419 89
all 18420
imp 18421 89
+ 13742 5
= 112 18423
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
imp 18422 18428
imp 18429 89
imp 18430 10337
imp 18418 18431
= 169 6038
imp 18433 89
all 18434
imp 18435 89
* 1 6038
+ 18437 17
= 127 18438
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
imp 18436 18443
imp 18444 89
= 7 6038
imp 18446 89
all 18447
imp 18448 89
+ 18437 5
= 127 18450
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
imp 18449 18455
imp 18456 89
imp 18457 104
imp 18445 18458
all 18459
= 584 534
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
imp 532 18465
imp 18466 89
= 584 689
imp 18468 89
all 18469
imp 18470 89
imp 18471 89
imp 688 18472
imp 18473 89
imp 18474 104
imp 18467 18475
all 18476
all 18477
all 18478
spec 702 5 3714
spec 18479 1 18480
spec 700 0 18481
spec 18460 17 18482
spec 18432 51 18483
mp 1429 18484 3714
mp 254 18485 3714
intro 18486
mp 1429 3714 3714
intro 18488
intro 18489
mp 2425 3714 18490
intro 18491
dne 18492
mp 1429 18487 18493
intro 18494
mp 2424 3714 3714
intro 18496
intro 18497
mp 2425 3714 18498
intro 18499
dne 18500
mp 2424 18495 18501
intro 18502
mp 2426 3714 3714
intro 18504
intro 18505
mp 2428 3714 18506
intro 18507
dne 18508
mp 2426 18503 18509
intro 18510
mp 2428 3714 14067
intro 18512
dne 18513
mp 254 18511 18514
intro 18515
mp 2429 18516 3714
mp 18406 3714 18517
intro 18518
gen 18519
mp 2431 3714 18520
intro 18521
dne 18522
mp 18405 3714 18523
intro 18524
gen 18525
mp 2434 3714 18526
intro 18527
dne 18528
intro 18529
gen 18530
gen 18531
mp 2438 18404 18532
intro 18533
imp 258 1331
= 2 17
imp 18536 89
all 18537
imp 18538 89
= 1333 274
imp 1030 1391
imp 18541 89
imp 18542 89
imp 18540 18543
imp 18544 89
imp 18545 89
all 18546
imp 18547 89
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
imp 18539 18557
imp 18558 89
imp 18535 18559
imp 18560 89
= 737 0
imp 18562 89
all 18563
imp 18564 89
imp 18565 191
= 1333 584
imp 1170 2370
imp 18568 89
imp 18569 89
imp 18567 18570
imp 18571 89
imp 18572 89
all 18573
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
imp 5705 18584
imp 18585 89
imp 18566 18586
imp 18587 89
= 5 55
imp 18588 18589
imp 938 18590
imp 11723 18591
imp 11767 2236
imp 18593 89
imp 18594 89
imp 1382 18595
imp 18596 89
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 2391 2192
imp 1382 18604
imp 18603 18605
all 18606
= 1197 0
imp 18608 89
all 18609
imp 18610 89
imp 18611 191
= 2 591
imp 18613 89
all 18614
imp 18615 89
= 1333 994
imp 1247 2370
imp 18618 89
imp 18619 89
imp 18617 18620
imp 18621 89
imp 18622 89
all 18623
imp 18624 89
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
all 18632
imp 18633 89
imp 18616 18634
imp 18635 89
imp 18612 18636
imp 18637 89
imp 18638 2236
imp 18639 89
imp 18640 89
imp 1382 18641
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
imp 18646 89
all 18647
imp 18648 89
imp 11712 2192
imp 1382 18650
imp 18649 18651
all 18652
all 18653
= 11013 584
imp 18655 89
all 18656
imp 18657 89
imp 18658 191
= 1204 762
imp 18660 89
all 18661
imp 18662 89
= 1209 1135
imp 11057 2213
imp 18665 89
imp 18666 89
imp 18664 18667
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
imp 18663 18681
imp 18682 89
imp 18659 18683
imp 18684 89
imp 18685 2236
imp 18686 89
imp 18687 89
imp 1194 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
= 2256 127
imp 18697 89
all 18698
imp 18699 89
imp 18700 191
= 1567 795
imp 2292 2170
imp 18703 89
imp 18704 89
imp 18702 18705
imp 18706 89
imp 18707 89
all 18708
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
imp 9850 18719
imp 18720 89
imp 18701 18721
imp 18722 89
imp 18723 2192
imp 2166 18724
imp 18696 18725
all 18726
all 18727
all 18728
spec 2254 5 3714
spec 18729 0 18730
spec 18654 1 18731
spec 18607 51 18732
spec 18592 51 18733
mp 2402 18734 3714
mp 938 18735 3714
spec 1412 5 3714
mp 18561 18736 18737
subst 104 4014 51 4019 18738
intro 18739
gen 18740
gen 18741
mp 2405 18534 18742
intro 18743
+ 6037 1
= 18745 17
imp 18746 89
all 18747
imp 18748 89
= 113 6037
imp 18750 89
all 18751
imp 18752 89
= 128 6113
imp 18754 89
all 18755
imp 18756 89
+ 6113 1
= 18758 5
imp 18759 89
all 18760
imp 18761 89
imp 18762 707
imp 18757 18763
spec 7818 6026 7819
spec 18764 5 18765
= 17 6026
imp 10337 707
spec 110 17 3714
spec 18768 6026 18769
= 1 6037
refl 6026
law 18772
subst 18771 6026 17 15276 18773
mp 18767 18770 18774
mp 18753 18766 18775
= 15142 17
imp 18777 89
all 18778
imp 18779 89
= 18745 2812
imp 18781 89
all 18782
imp 18783 89
= 18758 4547
imp 18785 89
all 18786
imp 18787 89
= 7942 5
imp 18789 89
all 18790
imp 18791 89
imp 18792 18762
imp 18788 18793
* 51 274
+ 18795 1
= 18796 17
imp 18797 89
all 18798
imp 18799 89
= 18796 5
imp 18801 89
all 18802
imp 18803 89
imp 108 18804
imp 18800 18805
all 18806
spec 125 6026 3714
spec 18807 8109 18808
spec 18794 5 18809
= 113 112
imp 18811 89
all 18812
imp 18813 89
= 18758 69
imp 18815 89
all 18816
imp 18817 89
imp 707 18818
imp 319 18819
+ 6026 1
= 18821 148
imp 18822 89
all 18823
imp 18824 89
imp 108 18825
imp 565 18826
all 18827
all 18828
spec 157 51 3714
spec 18829 1 18830
spec 18828 17 18831
spec 18820 17 18832
mp 235 18833 16144
spec 92 17 3714
mp 18814 18834 18835
mp 18784 18810 18836
= 8109 5
= 2812 1
imp 18839 18792
spec 110 8109 3714
spec 18840 5 18841
imp 2234 2821
imp 18843 89
imp 18844 89
imp 1194 18845
imp 18846 89
imp 18847 89
all 18848
imp 18849 89
imp 18850 89
all 18851
imp 18852 89
imp 11378 2236
imp 18854 89
imp 18855 89
imp 1920 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
all 18862
imp 18863 89
imp 2340 2192
imp 1065 18865
imp 18864 18866
imp 11486 14295
imp 18868 89
imp 18869 89
imp 1638 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
all 18876
imp 18877 89
imp 2234 2820
imp 1194 18879
imp 18878 18880
all 18881
imp 11378 2192
imp 1920 18883
imp 13040 18884
all 18885
all 18886
= 12259 584
imp 18888 89
all 18889
imp 18890 89
imp 18891 191
= 1204 1135
imp 18893 89
all 18894
imp 18895 89
= 1209 1248
imp 12305 2213
imp 18898 89
imp 18899 89
imp 18897 18900
imp 18901 89
imp 18902 89
all 18903
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
imp 18908 89
all 18909
imp 18910 89
imp 18911 89
all 18912
imp 18913 89
imp 18896 18914
imp 18915 89
imp 18892 18916
imp 18917 89
imp 18918 2236
imp 18919 89
imp 18920 89
imp 1194 18921
imp 18922 89
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
all 18927
imp 18928 89
imp 11843 2192
imp 2166 18930
imp 18929 18931
all 18932
all 18933
all 18934
spec 2254 127 3714
spec 18935 112 18936
spec 18887 5 18937
spec 18882 1 18938
spec 18867 17 18939
mp 18853 18940 3714
mp 1099 18941 3714
mp 2511 18942 3714
subst 4509 5 8109 18943 4511
mp 18838 18842 18944
mp 18780 18837 18945
mp 18749 18776 18946
mp 117 3714 18947
intro 18948
gen 18949
mp 16115 16116 18950
intro 18951
dne 18952
intro 18953
intro 18954
gen 18955
gen 18956
gen 18957
gen 18958
mp 2357 18744 18959
intro 18960
= 64 4698
imp 1001 6937
imp 18963 89
imp 18964 89
imp 254 18965
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
imp 18970 89
all 18971
imp 18972 89
imp 16847 5851
imp 1170 18974
imp 15517 104
imp 1638 18976
all 18977
spec 1541 274 3714
spec 18978 5 18979
spec 18975 112 18980
mp 1194 18981 3714
mp 18973 18982 3714
subst 4509 5 112 18983 4511
= 6664 4698
imp 1201 2480
imp 1284 2487
imp 18987 89
imp 18988 89
imp 1247 18989
imp 18990 89
imp 18991 89
imp 1210 18992
imp 18993 89
imp 18994 89
all 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
imp 19003 89
all 19004
imp 19005 89
imp 1208 19006
imp 19007 89
imp 18986 19008
imp 19009 89
imp 11378 104
imp 14294 19011
imp 11396 1561
imp 11462 1644
imp 19014 89
imp 19015 89
imp 11438 19016
imp 19017 89
imp 19018 89
imp 11404 19019
imp 19020 89
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
all 19028
imp 19029 89
imp 19030 89
all 19031
imp 19032 89
imp 11402 19033
imp 19034 89
imp 19013 19035
imp 19036 89
imp 11486 104
imp 19037 19038
all 19039
imp 12853 1561
imp 11545 1923
imp 19042 89
imp 19043 89
imp 12859 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
all 19056
imp 19057 89
imp 12858 19058
imp 19059 89
imp 19041 19060
imp 19061 89
imp 12880 104
imp 19062 19063
all 19064
all 19065
spec 1974 584 3714
spec 19066 274 19067
spec 19040 1 19068
spec 19012 17 19069
mp 2234 19070 3714
mp 19010 19071 3714
subst 4292 1 17 19072 4312
refl 421
law 19074
subst 18985 17 1 19073 19075
subst 18962 112 5 18984 19076
subst 11927 59 421 19077 3714
intro 19078
mp 2235 3714 3714
intro 19080
intro 19081
mp 2237 3714 19082
intro 19083
dne 19084
mp 2235 19079 19085
intro 19086
mp 2234 3714 3714
intro 19088
intro 19089
mp 2237 3714 19090
intro 19091
dne 19092
mp 2234 19087 19093
intro 19094
mp 2238 3714 3714
intro 19096
intro 19097
mp 2240 3714 19098
intro 19099
dne 19100
mp 2238 19095 19101
intro 19102
mp 1194 3714 3714
intro 19104
intro 19105
mp 2240 3714 19106
intro 19107
dne 19108
mp 1194 19103 19109
intro 19110
mp 2241 19111 3714
mp 14185 3714 19112
intro 19113
gen 19114
mp 2243 3714 19115
intro 19116
dne 19117
mp 14150 3714 19118
intro 19119
gen 19120
mp 2246 3714 19121
intro 19122
dne 19123
intro 19124
intro 19125
intro 19126
gen 19127
gen 19128
gen 19129
gen 19130
gen 19131
mp 2255 18961 19132
intro 19133
spec 988 1 3714
imp 2351 89
all 19136
imp 19137 89
imp 1969 89
all 19139
= 1002 17
imp 19141 89
all 19142
imp 19143 89
imp 19144 191
= 25 274
imp 19146 89
all 19147
imp 19148 89
= 1133 762
imp 1603 1835
imp 19151 89
imp 19152 89
imp 19150 19153
imp 19154 89
imp 19155 89
all 19156
imp 19157 89
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
all 19162
imp 19163 89
imp 19164 89
all 19165
imp 19166 89
imp 19149 19167
imp 19168 89
imp 19145 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
spec 2141 17 3714
spec 19174 5 19175
imp 11273 89
= 421 59
imp 19178 89
imp 2340 19179
imp 19180 89
imp 19181 89
imp 1065 19182
imp 19183 89
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
all 19188
imp 19189 89
spec 11272 59 3714
= 1002 1074
imp 19192 89
all 19193
imp 19194 89
+ 1079 274
= 17 19196
imp 19197 89
all 19198
imp 19199 89
imp 19200 89
imp 19195 19201
imp 19202 89
imp 19203 89
imp 1072 19204
imp 19205 89
imp 19206 89
imp 254 19207
imp 19208 89
imp 19209 89
all 19210
imp 19211 89
imp 19212 89
all 19213
imp 19214 89
= 69 70
imp 19216 89
imp 2191 19217
imp 19218 89
imp 19219 89
imp 19215 19220
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
spec 19188 5 3714
= 59 59
imp 19227 89
imp 1969 19228
imp 19229 89
imp 19230 89
imp 1537 19231
imp 19232 89
spec 19223 1 3714
mp 1537 3714 3714
mp 1969 3714 3714
mp 19227 19236 7247
intro 19237
mp 19230 19235 19238
intro 19239
mp 19233 19234 19240
intro 19241
mp 19225 19226 19242
intro 19243
mp 19190 19191 19244
intro 19245
mp 19177 3714 19246
intro 19247
gen 19248
mp 19140 19176 19249
intro 19250
dne 19251
mp 19138 3714 19252
intro 19253
gen 19254
mp 987 19135 19255
intro 19256
dne 19257
gen 19258
gen 19259
mp 2209 19134 19260
intro 19261
= 5170 17
imp 19263 89
all 19264
imp 19265 89
imp 19266 191
= 25 373
imp 19268 89
all 19269
imp 19270 89
= 1133 861
imp 5204 1835
imp 19273 89
imp 19274 89
imp 19272 19275
imp 19276 89
imp 19277 89
all 19278
imp 19279 89
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
imp 19271 19289
imp 19290 89
imp 19267 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
all 19296
imp 2141 19297
all 19298
imp 5693 89
all 19300
imp 19301 89
all 19302
ind 2141
imp 235 990
imp 5616 1108
imp 19306 89
imp 19307 89
imp 5891 19308
imp 19309 89
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
all 19320
imp 19321 89
imp 5890 19322
imp 19323 89
imp 19305 19324
imp 19325 89
spec 19300 0 3714
imp 235 19326
spec 1131 0 3714
spec 19328 1 19329
mp 235 19330 7834
mp 19326 19327 19331
intro 19332
mp 19302 3714 19333
intro 19334
imp 235 1331
imp 5616 1980
imp 19337 89
imp 19338 89
imp 5891 19339
imp 19340 89
imp 19341 89
all 19342
imp 19343 89
imp 19344 89
all 19345
imp 19346 89
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
all 19351
imp 19352 89
imp 5890 19353
imp 19354 89
imp 19336 19355
imp 19356 89
spec 19300 51 3714
subst 19357 0 1 6642 5918
mp 19357 19358 19359
intro 19360
mp 19302 3714 19361
intro 19362
mp 192 19335 19363
intro 19364
dne 19365
gen 19366
mp 19303 19304 19367
spec 198 1 3714
mp 192 19369 3714
imp 2932 191
imp 2107 1948
imp 19372 89
imp 19373 89
imp 2938 19374
imp 19375 89
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
imp 19382 89
all 19383
imp 19384 89
imp 19385 89
all 19386
imp 19387 89
imp 2937 19388
imp 19389 89
imp 19371 19390
imp 19391 89
imp 19392 89
all 19393
imp 19394 89
imp 6014 191
= 1133 591
imp 1896 1835
imp 19398 89
imp 19399 89
imp 19397 19400
imp 19401 89
imp 19402 89
all 19403
imp 19404 89
imp 19405 89
all 19406
imp 19407 89
imp 19408 89
all 19409
imp 19410 89
imp 19411 89
all 19412
imp 19413 89
imp 9836 19414
imp 19415 89
imp 19396 19416
imp 19417 89
imp 19418 89
all 19419
spec 19174 1 3714
= 1744 127
imp 19422 89
all 19423
imp 19424 89
imp 19425 191
= 128 635
imp 19427 89
all 19428
imp 19429 89
= 1567 1003
imp 1785 2170
imp 19432 89
imp 19433 89
imp 19431 19434
imp 19435 89
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
imp 19430 19448
imp 19449 89
imp 19426 19450
imp 19451 89
imp 19452 89
all 19453
imp 19454 89
= 1002 373
imp 19456 89
all 19457
imp 19458 89
imp 19459 191
= 737 274
imp 19461 89
all 19462
imp 19463 89
= 2012 762
imp 1603 2051
imp 19466 89
imp 19467 89
imp 19465 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
all 19480
imp 19481 89
imp 19464 19482
imp 19483 89
imp 19460 19484
imp 19485 89
imp 19486 89
all 19487
imp 18219 89
all 19489
imp 19490 89
spec 19491 6 3714
= 10670 274
imp 19493 89
all 19494
imp 19495 89
imp 19496 191
= 2262 861
imp 19498 89
all 19499
imp 19500 89
= 2267 1143
imp 10704 2319
imp 19503 89
imp 19504 89
imp 19502 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
all 19514
imp 19515 89
imp 19516 89
all 19517
imp 19518 89
imp 19501 19519
imp 19520 89
imp 19497 19521
imp 19522 89
imp 19523 89
all 19524
imp 19525 89
imp 19425 216
imp 1638 1792
imp 19528 89
imp 19529 89
imp 1785 19530
imp 19531 89
imp 19532 89
imp 19431 19533
imp 19534 89
imp 19535 89
all 19536
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
all 19545
imp 19546 89
imp 19430 19547
imp 19548 89
imp 19527 19549
imp 19550 89
spec 19524 8 3714
= 10670 5
imp 19553 89
all 19554
imp 19555 89
imp 19556 15784
= 8 861
imp 19558 89
all 19559
imp 19560 89
= 992 1143
imp 1065 15792
imp 19563 89
imp 19564 89
imp 10704 19565
imp 19566 89
imp 19567 89
imp 19562 19568
imp 19569 89
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
all 19574
imp 19575 89
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 19561 19582
imp 19583 89
imp 19557 19584
imp 19585 89
subst 13082 112 168 3714 13238
imp 5526 1561
= 1871 762
imp 1603 1923
imp 19590 89
imp 19591 89
imp 19589 19592
imp 19593 89
imp 19594 89
all 19595
imp 19596 89
imp 19597 89
all 19598
imp 19599 89
imp 19600 89
all 19601
imp 19602 89
imp 19603 89
all 19604
imp 19605 89
imp 9840 19606
imp 19607 89
imp 19588 19608
imp 19609 89
imp 18700 2480
imp 2292 2490
imp 19612 89
imp 19613 89
imp 18702 19614
imp 19615 89
imp 19616 89
all 19617
imp 19618 89
imp 19619 89
all 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
all 19626
imp 19627 89
imp 9850 19628
imp 19629 89
imp 19611 19630
imp 19631 89
= 2256 633
imp 19633 89
all 19634
imp 19635 89
imp 19636 191
= 634 584
imp 19638 89
all 19639
imp 19640 89
= 1678 795
imp 2292 1721
imp 19643 89
imp 19644 89
imp 19642 19645
imp 19646 89
imp 19647 89
all 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
all 19657
imp 19658 89
imp 19641 19659
imp 19660 89
imp 19637 19661
imp 19662 89
= 10670 633
imp 19664 89
all 19665
imp 19666 89
imp 19667 5668
= 634 861
imp 19669 89
all 19670
imp 19671 89
= 1678 1143
imp 1714 10905
imp 19674 89
imp 19675 89
imp 10704 19676
imp 19677 89
imp 19678 89
imp 19673 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
imp 19690 89
all 19691
imp 19692 89
imp 19672 19693
imp 19694 89
imp 19668 19695
imp 19696 89
imp 19663 19697
imp 19632 19698
= 1197 274
imp 19700 89
all 19701
imp 19702 89
imp 19703 1561
= 2262 591
imp 19705 89
all 19706
imp 19707 89
= 2267 994
imp 1247 3546
imp 19710 89
imp 19711 89
imp 19709 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
imp 19708 19726
imp 19727 89
imp 19704 19728
imp 19729 89
= 1197 635
imp 19731 89
all 19732
imp 19733 89
imp 19734 191
= 1002 591
imp 19736 89
all 19737
imp 19738 89
= 9124 994
imp 1247 9296
imp 19741 89
imp 19742 89
imp 19740 19743
imp 19744 89
imp 19745 89
all 19746
imp 19747 89
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
all 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
imp 19739 19757
imp 19758 89
imp 19735 19759
imp 19760 89
= 8602 635
imp 19762 89
all 19763
imp 19764 89
imp 19765 216
= 1002 1038
imp 19767 89
all 19768
imp 19769 89
= 9124 1611
imp 9187 1792
imp 19772 89
imp 19773 89
imp 8648 19774
imp 19775 89
imp 19776 89
imp 19771 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
imp 19770 19791
imp 19792 89
imp 19766 19793
imp 19794 89
imp 19761 19795
imp 19730 19796
all 19797
spec 11135 17 11136
spec 19798 5 19799
spec 19699 1 19800
mp 19610 19801 3714
mp 19486 19802 3714
subst 19586 168 112 19587 19803
mp 19551 19552 19804
intro 19805
mp 19526 3714 19806
intro 19807
gen 19808
mp 19488 19492 19809
intro 19810
dne 19811
mp 19455 3714 19812
intro 19813
gen 19814
mp 19420 19421 19815
intro 19816
dne 19817
mp 19395 3714 19818
intro 19819
gen 19820
mp 196 19370 19821
intro 19822
dne 19823
mp 19296 3714 19824
intro 19825
= 5093 5
imp 19827 89
all 19828
imp 19829 89
imp 19830 1331
= 8 168
imp 19832 89
all 19833
imp 19834 89
= 992 635
imp 5138 1980
imp 19837 89
imp 19838 89
imp 19836 19839
imp 19840 89
imp 19841 89
all 19842
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
all 19848
imp 19849 89
imp 19850 89
all 19851
imp 19852 89
imp 19835 19853
imp 19854 89
imp 19831 19855
imp 19856 89
spec 19294 51 3714
= 5170 5
imp 19859 89
all 19860
imp 19861 89
imp 19862 1331
= 8 373
imp 19864 89
all 19865
imp 19866 89
= 992 861
imp 5204 1980
imp 19869 89
imp 19870 89
imp 19868 19871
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
imp 19882 89
all 19883
imp 19884 89
imp 19867 19885
imp 19886 89
imp 19863 19887
imp 19888 89
spec 1412 6 3714
subst 19889 0 1 6642 19890
mp 19857 19858 19891
intro 19892
mp 19296 3714 19893
intro 19894
mp 192 19826 19895
intro 19896
dne 19897
gen 19898
intro 19899
gen 19900
mp 19299 19368 19901
mp 2142 19262 19902
intro 19903
imp 13566 89
= 17 112
imp 19906 89
imp 10337 89
imp 19908 6018
imp 707 19909
spec 210 17 3714
spec 19910 112 19911
mp 1870 19912 16095
subst 10155 17 112 3714 10533
mp 13566 3714 19914
intro 19915
mp 19907 19913 19916
+ 633 5
= 19918 274
imp 19919 15869
+ 635 17
= 19921 584
imp 19922 11011
all 19923
+ 861 17
= 19925 591
= 8672 1038
imp 19927 89
all 19928
imp 19929 89
imp 19930 216
= 1197 1003
imp 19932 89
all 19933
imp 19934 89
= 14650 1576
imp 14675 1792
imp 19937 89
imp 19938 89
imp 8720 19939
imp 19940 89
imp 19941 89
imp 19936 19942
imp 19943 89
imp 19944 89
all 19945
imp 19946 89
imp 19947 89
all 19948
imp 19949 89
imp 19950 89
all 19951
imp 19952 89
imp 19953 89
all 19954
imp 19955 89
imp 19935 19956
imp 19957 89
imp 19931 19958
imp 19959 89
imp 14699 19960
imp 14294 19961
imp 19926 19962
all 19963
all 19964
= 1555 762
imp 11816 1561
imp 11438 1647
imp 19968 89
imp 19969 89
imp 11822 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
all 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
imp 11821 19984
imp 19985 89
imp 19967 19986
imp 19987 89
= 11392 633
imp 19989 89
all 19990
imp 19991 89
imp 19992 191
= 634 795
imp 19994 89
all 19995
imp 19996 89
= 1678 1256
imp 11438 1721
imp 19999 89
imp 20000 89
imp 19998 20001
imp 20002 89
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 19997 20015
imp 20016 89
imp 19993 20017
imp 20018 89
imp 9081 216
imp 8827 1795
imp 20021 89
imp 20022 89
imp 9087 20023
imp 20024 89
imp 20025 89
all 20026
imp 20027 89
imp 20028 89
all 20029
imp 20030 89
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
all 20035
imp 20036 89
imp 9086 20037
imp 20038 89
imp 20020 20039
imp 20040 89
imp 20019 20041
imp 19988 20042
imp 19966 20043
all 20044
all 20045
all 20046
spec 1823 127 3714
spec 20047 112 20048
spec 19965 1 20049
spec 19924 17 20050
spec 19920 5 20051
mp 2008 20052 3714
mp 2511 20053 3714
mp 2536 20054 3714
mp 15816 3714 20055
intro 20056
gen 20057
mp 2010 19917 20058
intro 20059
dne 20060
mp 2131 3714 20061
intro 20062
= 1 18
= 13 51
= 737 112
imp 20066 89
all 20067
imp 20068 89
imp 20069 1331
= 1871 584
imp 1920 1388
imp 20072 89
imp 20073 89
imp 1170 20074
imp 20075 89
imp 20076 89
imp 20071 20077
imp 20078 89
imp 20079 89
all 20080
imp 20081 89
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
all 20086
imp 20087 89
imp 20088 89
all 20089
imp 20090 89
imp 18814 20091
imp 20092 89
imp 20070 20093
imp 20094 89
imp 20069 1561
imp 1170 1923
imp 20097 89
imp 20098 89
imp 20071 20099
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
imp 18814 20113
imp 20114 89
imp 20096 20115
imp 20116 89
= 634 127
imp 20118 89
all 20119
imp 20120 89
imp 20121 2480
= 128 127
imp 20123 89
all 20124
imp 20125 89
= 1567 591
imp 1896 2490
imp 20128 89
imp 20129 89
imp 20127 20130
imp 20131 89
imp 20132 89
all 20133
imp 20134 89
imp 20135 89
all 20136
imp 20137 89
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
all 20142
imp 20143 89
imp 20126 20144
imp 20145 89
imp 20122 20146
imp 20147 89
imp 20121 191
imp 1896 2170
imp 20150 89
imp 20151 89
imp 20127 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
all 20158
imp 20159 89
imp 20160 89
all 20161
imp 20162 89
imp 20163 89
all 20164
imp 20165 89
imp 20126 20166
imp 20167 89
imp 20149 20168
imp 20169 89
imp 20170 5851
imp 20148 20171
= 1002 274
imp 20173 89
all 20174
imp 20175 89
imp 20176 1561
= 2262 274
imp 20178 89
all 20179
imp 20180 89
= 2267 762
imp 1603 3546
imp 20183 89
imp 20184 89
imp 20182 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
all 20197
imp 20198 89
imp 20181 20199
imp 20200 89
imp 20177 20201
imp 20202 89
imp 20176 191
imp 1603 2319
imp 20205 89
imp 20206 89
imp 20182 20207
imp 20208 89
imp 20209 89
all 20210
imp 20211 89
imp 20212 89
all 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
all 20219
imp 20220 89
imp 20181 20221
imp 20222 89
imp 20204 20223
imp 20224 89
imp 20225 104
imp 20203 20226
all 20227
= 2256 112
imp 20229 89
all 20230
imp 20231 89
imp 20232 1561
= 113 584
imp 20234 89
all 20235
imp 20236 89
= 1871 795
imp 2292 1923
imp 20239 89
imp 20240 89
imp 20238 20241
imp 20242 89
imp 20243 89
all 20244
imp 20245 89
imp 20246 89
all 20247
imp 20248 89
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
imp 20237 20255
imp 20256 89
imp 20233 20257
imp 20258 89
imp 20232 191
imp 2292 1948
imp 20261 89
imp 20262 89
imp 20238 20263
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
imp 20271 89
all 20272
imp 20273 89
imp 20274 89
all 20275
imp 20276 89
imp 20237 20277
imp 20278 89
imp 20260 20279
imp 20280 89
imp 20281 104
imp 20259 20282
all 20283
all 20284
spec 1974 17 3714
spec 20285 17 20286
spec 20228 5 20287
spec 20172 51 20288
subst 5740 112 17 3714 3714
mp 20117 20289 20290
spec 2001 17 3714
mp 20095 20291 20292
subst 4509 5 51 20293 4511
= 231 51
imp 1742 191
imp 1672 20296
spec 18222 168 18223
spec 20297 1 20298
= 7 633
imp 20300 89
all 20301
imp 20302 89
subst 13082 112 17 3714 13238
spec 92 168 3714
subst 20303 17 112 20304 20305
mp 2006 20299 20306
mp 2072 20307 3714
subst 4292 1 0 20308 4312
subst 20295 0 1 20309 3983
subst 20065 51 5 20294 20310
subst 20064 8 51 20311 9805
imp 20303 1331
= 1678 127
imp 1714 1388
imp 20315 89
imp 20316 89
imp 1358 20317
imp 20318 89
imp 20319 89
imp 20314 20320
imp 20321 89
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
all 20326
imp 20327 89
imp 20328 89
all 20329
imp 20330 89
imp 20331 89
all 20332
imp 20333 89
imp 6018 20334
imp 20335 89
imp 20313 20336
imp 20337 89
= 373 193
refl 168
law 20340
subst 20339 17 112 20304 20341
spec 2001 168 3714
subst 20338 168 373 20342 20343
subst 18253 51 8 20312 20344
mp 2131 3714 20345
intro 20346
mp 19905 20063 20347
intro 20348
dne 20349
mp 2131 3714 20350
intro 20351
= 13 0
= 113 373
imp 20354 89
all 20355
imp 20356 89
imp 707 16086
imp 1560 20358
imp 108 15619
imp 18192 20360
all 20361
spec 125 373 3714
spec 20362 17 20363
spec 20359 168 20364
mp 1865 20365 3714
spec 102 17 3714
mp 20357 20366 20367
mp 2006 20299 20368
mp 2072 20369 3714
subst 4292 1 0 20370 4312
add0 0
law 20372
subst 5753 0 1 20371 20373
subst 20353 0 5 18228 20374
subst 20064 8 0 20375 9805
= 1744 5
imp 20377 89
all 20378
imp 20379 89
imp 20380 990
= 8 635
imp 20382 89
all 20383
imp 20384 89
= 992 1003
imp 1785 1108
imp 20387 89
imp 20388 89
imp 20386 20389
imp 20390 89
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
imp 20400 89
all 20401
imp 20402 89
imp 20385 20403
imp 20404 89
imp 20381 20405
imp 20406 89
imp 20380 20407
spec 1131 373 3714
spec 20408 168 20409
mp 2077 20410 18300
subst 18253 0 8 20376 20411
mp 2131 3714 20412
intro 20413
mp 16082 20352 20414
intro 20415
dne 20416
intro 20417
intro 20418
gen 20419
gen 20420
gen 20421
gen 20422
mp 2137 19904 20423
intro 20424
= 169 17
imp 20426 89
all 20427
imp 20428 89
imp 20429 1331
= 1133 274
imp 1194 1388
imp 20432 89
imp 20433 89
imp 1030 20434
imp 20435 89
imp 20436 89
imp 20431 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
imp 20445 89
all 20446
imp 20447 89
imp 20448 89
all 20449
imp 20450 89
imp 6134 20451
imp 20452 89
imp 20430 20453
imp 20454 89
* 52 51
= 20456 1
= 6065 5
= 4608 17
= 1383 5
imp 20460 20095
imp 1441 20461
imp 1537 20462
imp 1537 20463
imp 20459 20464
= 4610 112
imp 20121 1331
imp 1638 1388
imp 20468 89
imp 20469 89
imp 1896 20470
imp 20471 89
imp 20472 89
imp 20127 20473
imp 20474 89
imp 20475 89
all 20476
imp 20477 89
imp 20478 89
all 20479
imp 20480 89
imp 20481 89
all 20482
imp 20483 89
imp 20484 89
all 20485
imp 20486 89
imp 20126 20487
imp 20488 89
imp 20467 20489
imp 20490 89
imp 1384 20491
imp 1441 20492
imp 2166 20493
imp 19215 20494
imp 20466 20495
all 20496
= 8118 127
imp 20176 1331
imp 2316 1388
imp 20500 89
imp 20501 89
imp 1603 20502
imp 20503 89
imp 20504 89
imp 20182 20505
imp 20506 89
imp 20507 89
all 20508
imp 20509 89
imp 20510 89
all 20511
imp 20512 89
imp 20513 89
all 20514
imp 20515 89
imp 20516 89
all 20517
imp 20518 89
imp 20181 20519
imp 20520 89
imp 20499 20521
imp 20522 89
imp 1384 20523
imp 1441 20524
imp 1065 20525
imp 1358 20526
imp 20498 20527
all 20528
all 20529
= 2256 584
imp 20531 89
all 20532
imp 20533 89
imp 20534 1331
= 1204 584
imp 20536 89
all 20537
imp 20538 89
= 1209 795
imp 1284 1388
imp 20541 89
imp 20542 89
imp 2292 20543
imp 20544 89
imp 20545 89
imp 20540 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
imp 20551 89
all 20552
imp 20553 89
imp 20554 89
all 20555
imp 20556 89
imp 20557 89
all 20558
imp 20559 89
imp 20539 20560
imp 20561 89
imp 20535 20562
imp 20563 89
imp 1384 20564
imp 1099 20565
imp 1194 20566
imp 1030 20567
imp 20431 20568
all 20569
all 20570
all 20571
= 1197 591
imp 20573 89
all 20574
imp 20575 89
imp 20576 1202
= 5247 591
imp 20578 89
all 20579
imp 20580 89
= 5252 994
imp 5277 1290
imp 20583 89
imp 20584 89
imp 1247 20585
imp 20586 89
imp 20587 89
imp 20582 20588
imp 20589 89
imp 20590 89
all 20591
imp 20592 89
imp 20593 89
all 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
all 20600
imp 20601 89
imp 20581 20602
imp 20603 89
imp 20577 20604
imp 20605 89
imp 1196 20606
imp 1099 20607
imp 1920 20608
imp 1170 20609
imp 20071 20610
all 20611
all 20612
all 20613
all 20614
imp 18658 1202
imp 11057 1293
imp 20617 89
imp 20618 89
imp 18664 20619
imp 20620 89
imp 20621 89
all 20622
imp 20623 89
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
all 20628
imp 20629 89
imp 20630 89
all 20631
imp 20632 89
imp 18663 20633
imp 20634 89
imp 20616 20635
imp 20636 89
imp 1196 20637
imp 1099 20638
imp 1194 20639
imp 1896 20640
imp 19397 20641
all 20642
all 20643
all 20644
all 20645
all 20646
spec 1325 5 3714
spec 20647 5 20648
spec 20615 51 20649
spec 20572 0 20650
spec 20530 1 20651
spec 20497 1 20652
spec 20465 51 20653
mp 20458 20654 6069
mp 952 20655 3714
mp 952 20656 3714
mp 938 20657 3714
* 2844 51
= 20659 1
= 20659 52
refl 20456
law 20662
subst 20661 52 1 15193 20663
subst 20660 52 1 15193 20664
mp 20457 20658 20665
mp 20455 3714 20666
intro 20667
gen 20668
mp 987 19135 20669
intro 20670
dne 20671
gen 20672
mp 2002 20425 20673
intro 20674
= 127 112
= 274 127
= 584 274
* 584 193
* 274 193
= 20679 20680
* 591 193
= 20682 20679
= 591 584
imp 20683 20684
* 762 193
= 20686 221
= 762 5
imp 20687 20688
all 20689
spec 229 584 3714
spec 20690 274 20691
spec 20685 1 20692
= 13086 4589
* 591 421
= 20695 1
* 274 69
* 69 274
* 421 584
= 20699 1
* 584 421
= 1 20701
= 20701 1
= 20701 4589
refl 20697
law 20705
subst 20704 69 11890 14569 20706
subst 20703 16206 16192 16368 20707
subst 20702 20697 16192 20708 20706
= 20699 7310
refl 20698
law 20711
subst 20710 69 11890 14569 20712
subst 20700 16454 16192 16498 20713
subst 20700 16192 20697 20709 20714
= 1 20699
imp 11396 8895
imp 11462 8943
imp 20718 89
imp 20719 89
imp 11438 20720
imp 20721 89
imp 20722 89
imp 11404 20723
imp 20724 89
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
all 20735
imp 20736 89
imp 11402 20737
imp 20738 89
imp 20717 20739
imp 20740 89
imp 12187 8974
imp 12219 9022
imp 20743 89
imp 20744 89
imp 11545 20745
imp 20746 89
imp 20747 89
imp 12195 20748
imp 20749 89
imp 20750 89
all 20751
imp 20752 89
imp 20753 89
all 20754
imp 20755 89
imp 20756 89
all 20757
imp 20758 89
imp 20759 89
all 20760
imp 20761 89
imp 12193 20762
imp 20763 89
imp 20742 20764
imp 20765 89
* 328 584
= 20767 127
imp 16107 20768
imp 17333 20769
imp 17500 20770
imp 17476 20771
imp 20766 20772
imp 12393 9118
imp 12425 9193
imp 20775 89
imp 20776 89
imp 12305 20777
imp 20778 89
imp 20779 89
imp 12401 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
all 20789
imp 20790 89
imp 20791 89
all 20792
imp 20793 89
imp 12399 20794
imp 20795 89
imp 20774 20796
imp 20797 89
= 5139 274
imp 16847 20799
imp 1284 20800
imp 17558 20801
imp 17534 20802
imp 20798 20803
all 20804
imp 12632 16859
imp 12664 16896
imp 20807 89
imp 20808 89
imp 12546 20809
imp 20810 89
imp 20811 89
imp 12640 20812
imp 20813 89
imp 20814 89
all 20815
imp 20816 89
imp 20817 89
all 20818
imp 20819 89
imp 20820 89
all 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
imp 12638 20826
imp 20827 89
imp 20806 20828
imp 20829 89
imp 5277 16923
imp 11057 20831
imp 17592 20832
imp 20830 20833
all 20834
all 20835
imp 14351 16935
imp 14383 17007
imp 20838 89
imp 20839 89
imp 12750 20840
imp 20841 89
imp 20842 89
imp 14359 20843
imp 20844 89
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
all 20849
imp 20850 89
imp 20851 89
all 20852
imp 20853 89
imp 20854 89
all 20855
imp 20856 89
imp 14357 20857
imp 20858 89
imp 20837 20859
imp 20860 89
imp 11462 17032
imp 11438 20862
imp 11404 20863
imp 20861 20864
all 20865
all 20866
all 20867
spec 17707 274 17784
spec 20868 127 20869
spec 20836 112 20870
spec 20805 17 20871
spec 20773 5 20872
mp 20741 20873 3714
mp 17425 20874 3714
mp 17333 20875 3714
mp 1896 20876 3714
mp 1065 20877 3714
subst 20716 20698 112 20878 20712
subst 13083 20698 20697 20715 20879
subst 17916 112 20697 20880 17794
= 1 16181
subst 20882 16178 17799 17923 17921
= 20695 13086
* 584 69
refl 20885
law 20886
subst 20884 69 11890 14569 20887
subst 20696 17960 17799 18092 20888
subst 20696 17799 16178 20883 20889
subst 20696 16178 20697 20881 20890
subst 20694 69 193 3714 20891
mp 20681 20693 20892
mp 20678 3714 20893
intro 20894
gen 20895
mp 16122 16150 20896
intro 20897
dne 20898
mp 20677 3714 20899
intro 20900
gen 20901
mp 16115 16116 20902
intro 20903
dne 20904
mp 20676 3714 20905
intro 20906
gen 20907
mp 16109 16110 20908
intro 20909
dne 20910
mp 13566 3714 20911
intro 20912
gen 20913
mp 16109 16110 20914
intro 20915
dne 20916
mp 37 3714 20917
intro 20918
gen 20919
mp 1869 16095 20920
intro 20921
dne 20922
mp 104 3714 20923
intro 20924
spec 18188 1 18224
mp 1865 20926 3714
mp 1969 20927 3714
subst 4292 1 0 20928 4312
subst 5851 0 1 20929 18227
mp 104 3714 20930
intro 20931
mp 16082 20925 20932
intro 20933
dne 20934
intro 20935
intro 20936
gen 20937
gen 20938
gen 20939
gen 20940
mp 1975 20675 20941
intro 20942
mp 1832 3714 3714
intro 20944
intro 20945
mp 1855 3714 20946
intro 20947
dne 20948
mp 1831 20949 3714
intro 20950
intro 20951
gen 20952
gen 20953
gen 20954
mp 1861 20943 20955
intro 20956
imp 1468 235
all 20958
imp 1826 20959
all 20960
imp 1441 235
all 20962
ind 1826
spec 1443 1 3714
mp 1441 20965 3714
subst 4292 1 51 20966 4312
spec 314 0 3714
subst 235 51 1 20967 20968
intro 20969
gen 20970
mp 20963 20964 20971
imp 2781 924
all 20973
all 20974
imp 20975 2800
imp 20976 89
imp 20977 89
imp 254 20978
imp 20979 89
imp 20980 89
all 20981
imp 20982 89
imp 20983 89
all 20984
imp 20985 89
= 5 378
imp 20987 89
imp 1099 20988
imp 20989 89
imp 20990 89
all 20991
imp 20992 89
imp 20986 20993
spec 1512 5 3714
spec 20994 1 20995
mp 1468 20996 3714
subst 4509 5 1503 3714 4511
= 231 373
imp 20999 89
all 21000
imp 21001 89
= 231 633
imp 21003 89
all 21004
imp 21005 89
= 231 640
imp 21007 89
all 21008
imp 21009 89
imp 235 21010
imp 21006 21011
spec 326 168 3714
spec 21012 1 21013
spec 314 17 3714
mp 21002 21014 21015
imp 1099 235
spec 21017 1 3714
mp 1502 21018 3714
mp 235 21016 21019
subst 235 1503 5 20998 21020
intro 21021
mp 1504 3714 3714
intro 21023
intro 21024
mp 1506 3714 21025
intro 21026
dne 21027
mp 1504 21022 21028
intro 21029
mp 1502 3714 3714
intro 21031
intro 21032
mp 1506 3714 21033
intro 21034
dne 21035
mp 1502 21030 21036
intro 21037
mp 1507 21038 3714
mp 319 3714 21039
intro 21040
gen 21041
mp 1509 20997 21042
intro 21043
dne 21044
intro 21045
gen 21046
intro 21047
gen 21048
mp 20961 20972 21049
mp 1827 20957 21050
intro 21051
imp 10674 15784
imp 9187 15792
imp 21054 89
imp 21055 89
imp 10704 21056
imp 21057 89
imp 21058 89
imp 10680 21059
imp 21060 89
imp 21061 89
all 21062
imp 21063 89
imp 21064 89
all 21065
imp 21066 89
imp 21067 89
all 21068
imp 21069 89
imp 21070 89
all 21071
imp 21072 89
imp 10679 21073
imp 21074 89
imp 21053 21075
imp 21076 89
= 9758 0
imp 10756 21078
+ 591 584
* 59 21080
= 21081 17
imp 21082 89
imp 1099 21083
imp 21084 89
imp 21085 89
imp 9407 21086
imp 21087 89
imp 21088 89
imp 8648 21089
imp 21090 89
imp 21091 89
imp 10762 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
all 21098
imp 21099 89
imp 21100 89
all 21101
imp 21102 89
imp 21103 89
all 21104
imp 21105 89
imp 10761 21106
imp 21107 89
imp 21079 21108
imp 21109 89
imp 19930 5891
+ 762 591
* 59 21112
= 21113 17
imp 21114 89
imp 1099 21115
imp 21116 89
imp 21117 89
imp 14675 21118
imp 21119 89
imp 21120 89
imp 8720 21121
imp 21122 89
imp 21123 89
imp 19936 21124
imp 21125 89
imp 21126 89
all 21127
imp 21128 89
imp 21129 89
all 21130
imp 21131 89
imp 21132 89
all 21133
imp 21134 89
imp 21135 89
all 21136
imp 21137 89
imp 19935 21138
imp 21139 89
imp 21111 21140
imp 21141 89
* 635 1
* 1073 21143
* 21144 992
= 21145 8165
s 16184
+ 21147 1
= 21148 5113
imp 21149 89
all 21150
imp 21151 89
+ 5118 16184
= 17 21153
imp 21154 89
all 21155
imp 21156 89
imp 21157 89
imp 21152 21158
imp 21159 89
imp 21160 89
imp 5110 21161
imp 21162 89
imp 21163 89
imp 254 21164
imp 21165 89
imp 21166 89
all 21167
imp 21168 89
imp 21169 89
all 21170
imp 21171 89
s 16185
+ 21173 1
= 21174 2023
imp 21175 89
all 21176
imp 21177 89
+ 2028 16185
= 17 21179
imp 21180 89
all 21181
imp 21182 89
imp 21183 89
imp 21178 21184
imp 21185 89
imp 21186 89
imp 2020 21187
imp 21188 89
imp 21189 89
imp 254 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
imp 21195 89
all 21196
imp 21197 89
+ 861 635
= 21199 1038
+ 1038 861
= 21201 1003
imp 2020 13153
imp 21203 89
imp 21204 89
imp 254 21205
imp 21206 89
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
all 21211
imp 21212 89
* 8165 1
* 21214 1786
= 21215 16184
= 1786 0
imp 16672 21217
+ 795 762
* 59 21219
= 21220 17
imp 21221 89
imp 1099 21222
imp 21223 89
imp 21224 89
imp 14759 21225
imp 21226 89
imp 21227 89
imp 8827 21228
imp 21229 89
imp 21230 89
imp 16678 21231
imp 21232 89
imp 21233 89
all 21234
imp 21235 89
imp 21236 89
all 21237
imp 21238 89
imp 21239 89
all 21240
imp 21241 89
imp 21242 89
all 21243
imp 21244 89
imp 16677 21245
imp 21246 89
imp 21218 21247
imp 21248 89
imp 21216 21249
imp 21213 21250
imp 16639 21251
imp 16666 21252
imp 21202 21253
+ 1003 1038
= 21255 1143
imp 1686 13195
imp 21257 89
imp 21258 89
imp 254 21259
imp 21260 89
imp 21261 89
all 21262
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
= 15787 16185
= 15786 0
imp 16706 21269
+ 994 795
* 59 21271
= 21272 17
imp 21273 89
imp 1099 21274
imp 21275 89
imp 21276 89
imp 14852 21277
imp 21278 89
imp 21279 89
imp 9262 21280
imp 21281 89
imp 21282 89
imp 16712 21283
imp 21284 89
imp 21285 89
all 21286
imp 21287 89
imp 21288 89
all 21289
imp 21290 89
imp 21291 89
all 21292
imp 21293 89
imp 21294 89
all 21295
imp 21296 89
imp 16711 21297
imp 21298 89
imp 21270 21299
imp 21300 89
imp 21268 21301
imp 21267 21302
imp 9187 21303
imp 16765 21304
imp 21256 21305
all 21306
+ 1143 1003
= 21308 1611
= 737 1760
imp 21310 89
all 21311
imp 21312 89
+ 1765 112
= 17 21314
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
imp 21313 21319
imp 21320 89
imp 21321 89
imp 1757 21322
imp 21323 89
imp 21324 89
imp 254 21325
imp 21326 89
imp 21327 89
all 21328
imp 21329 89
imp 21330 89
all 21331
imp 21332 89
= 21080 0
imp 16777 21334
+ 1135 994
* 59 21336
= 21337 17
imp 21338 89
imp 1099 21339
imp 21340 89
imp 21341 89
imp 14947 21342
imp 21343 89
imp 21344 89
imp 9476 21345
imp 21346 89
imp 21347 89
imp 16783 21348
imp 21349 89
imp 21350 89
all 21351
imp 21352 89
imp 21353 89
all 21354
imp 21355 89
imp 21356 89
all 21357
imp 21358 89
imp 21359 89
all 21360
imp 21361 89
imp 16782 21362
imp 21363 89
imp 21335 21364
imp 21365 89
imp 21082 21366
imp 21333 21367
imp 9407 21368
imp 8648 21369
imp 21309 21370
all 21371
all 21372
= 21112 0
imp 16858 21374
+ 1256 1135
* 59 21376
= 21377 17
imp 21378 89
imp 1099 21379
imp 21380 89
imp 21381 89
imp 16890 21382
imp 21383 89
imp 21384 89
imp 9655 21385
imp 21386 89
imp 21387 89
imp 16866 21388
imp 21389 89
imp 21390 89
all 21391
imp 21392 89
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
all 21397
imp 21398 89
imp 21399 89
all 21400
imp 21401 89
imp 16864 21402
imp 21403 89
imp 21375 21404
imp 21405 89
imp 21114 21406
imp 1099 21407
imp 14675 21408
imp 8720 21409
imp 19936 21410
all 21411
all 21412
all 21413
imp 16934 1202
imp 17001 1290
imp 21416 89
imp 21417 89
imp 16977 21418
imp 21419 89
imp 21420 89
imp 16942 21421
imp 21422 89
imp 21423 89
all 21424
imp 21425 89
imp 21426 89
all 21427
imp 21428 89
imp 21429 89
all 21430
imp 21431 89
imp 21432 89
all 21433
imp 21434 89
imp 16940 21435
imp 21436 89
imp 21415 21437
imp 21438 89
imp 1196 21439
imp 1099 21440
imp 14759 21441
imp 8827 21442
imp 16678 21443
all 21444
all 21445
all 21446
all 21447
= 1133 1220
= 17040 584
imp 21450 89
all 21451
imp 21452 89
imp 21453 1202
= 1204 8692
imp 21455 89
all 21456
imp 21457 89
= 1209 8792
imp 17086 1293
imp 21460 89
imp 21461 89
imp 21459 21462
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
imp 21473 89
all 21474
imp 21475 89
imp 21458 21476
imp 21477 89
imp 21454 21478
imp 21479 89
imp 1196 21480
imp 1099 21481
imp 1194 21482
imp 9262 21483
imp 21449 21484
all 21485
all 21486
all 21487
all 21488
all 21489
spec 1325 1038 3714
spec 21490 861 21491
spec 21448 992 21492
spec 21414 635 21493
spec 21373 8165 21494
spec 21307 1073 21495
spec 21254 21143 21496
= 21201 1
+ 861 274
s 21499
+ 1038 584
s 21501
= 21502 193
refl 21500
law 21504
subst 21503 21499 591 3714 21505
+ 274 584
+ 51 21507
+ 51 21508
= 1 21502
= 21502 1
+ 21508 51
+ 584 591
+ 51 21513
+ 21514 51
= 21515 1
+ 21507 51
+ 51 21517
+ 21513 51
+ 51 21519
= 21520 231
= 21519 1
+ 274 15094
+ 584 231
+ 51 1204
= 21524 21525
+ 591 8
+ 5 5247
= 21527 21528
all 21529
spec 34 274 3714
spec 21530 51 21531
spec 21526 584 21532
+ 274 2593
+ 584 14186
= 21535 1204
refl 21534
law 21537
subst 21536 2593 15094 15100 21538
+ 21513 1
+ 584 5247
= 21540 21541
+ 12379 1
= 21543 21527
all 21544
spec 23 274 3714
spec 21545 584 21546
spec 21542 51 21547
subst 21522 21534 21523 21539 21548
subst 21522 21523 21508 21533 21549
refl 21518
law 21551
subst 21521 21517 21508 21550 21552
+ 21514 1
+ 51 21540
= 21554 21555
spec 3928 21507 3929
spec 21556 51 21557
subst 21516 21518 21509 21553 21558
s 21508
= 1 21515
+ 21508 0
s 21562
+ 21514 0
s 21564
= 21565 193
add0 21508
law 21567
refl 21563
law 21569
subst 21566 21562 21508 21568 21570
addS 21508 0
law 21572
subst 21516 21563 21560 21571 21573
refl 21512
law 21575
subst 21561 21512 21560 21574 21576
= 21501 1
+ 15094 274
+ 15186 584
= 21580 1
+ 51 15786
+ 51 21080
= 21583 231
spec 15098 274 15099
refl 21582
law 21586
subst 21584 15786 21507 21585 21587
+ 15186 1
+ 51 5247
= 21589 21590
spec 3928 584 3929
spec 21591 274 21592
subst 21581 21582 21508 21588 21593
= 21501 12895
refl 21499
law 21596
subst 21595 861 15094 15115 21597
subst 21578 21579 21508 21594 21598
subst 21503 21499 21508 21599 21505
subst 21511 21560 21512 21577 21600
subst 21511 21512 21509 21559 21601
subst 21510 21500 21509 21602 21505
+ 15094 12893
+ 15186 15094
= 21605 1
+ 584 12893
+ 51 21607
+ 591 15094
+ 51 21609
= 21610 231
= 21609 1
+ 591 231
= 21613 21590
+ 762 8
+ 5 11398
= 21615 21616
all 21617
spec 34 584 3714
spec 21618 51 21619
spec 21614 274 21620
subst 21612 21582 21508 21588 21621
refl 21608
law 21623
subst 21611 21607 21508 21622 21624
spec 21591 12893 21592
subst 21606 21608 21509 21625 21626
+ 15094 635
+ 15186 861
= 21629 21589
refl 21628
law 21631
subst 21630 635 12893 12913 21632
+ 1 861
= 21201 21634
refl 21199
law 21636
subst 21635 861 15094 15115 21637
subst 21498 21628 21604 21633 21638
subst 21498 21604 21509 21627 21639
subst 21498 21509 21500 21603 21640
subst 21498 21500 1038 21506 21641
mp 21200 21497 21642
mp 16639 21643 17418
spec 15545 5 15546
mp 1920 21645 3714
mp 21198 21644 21646
* 1143 112
s 21648
+ 21649 1
= 21650 2023
imp 21651 89
all 21652
imp 21653 89
+ 2028 21648
= 17 21655
imp 21656 89
all 21657
imp 21658 89
imp 21659 89
imp 21654 21660
imp 21661 89
imp 21662 89
imp 2020 21663
imp 21664 89
imp 21665 89
imp 254 21666
imp 21667 89
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
all 21672
imp 21673 89
imp 16847 21674
spec 984 274 3714
spec 21675 1 21676
mp 16107 21677 3714
mp 21172 21647 21678
* 8165 1073
* 21680 1786
= 21681 1
* 5 21143
* 21683 127
* 861 21684
* 1073 1
* 21686 112
* 635 21687
+ 21685 21688
* 17 1073
* 21690 274
* 1038 21691
* 16187 127
* 861 21693
+ 21692 21694
= 21695 1
+ 8156 13652
+ 14260 13993
= 21698 15606
= 1 762
= 1 21501
subst 21701 21499 591 3714 21597
refl 591
law 21703
subst 21700 591 21499 21702 21704
= 21698 1
+ 5989 13084
+ 17 21707
+ 17 21708
* 21500 17
* 21502 112
= 1 21711
= 21711 1
* 21509 17
+ 51 21514
* 21715 112
= 21716 1
* 21508 17
+ 6026 21718
* 21514 112
+ 6037 21720
= 21721 1
+ 17 21718
+ 112 21720
= 21724 113
= 21720 1
* 21507 17
+ 6026 21727
* 21513 112
+ 6037 21729
= 21730 1
+ 17 21727
+ 112 21729
= 21733 113
= 21729 1
+ 6091 12954
+ 6101 6850
= 21737 1
+ 5989 12954
+ 5999 6850
= 21740 6004
refl 21739
law 21742
subst 21741 12954 13084 13089 21743
= 21737 15274
refl 21736
law 21746
subst 21745 6091 5989 16243 21747
subst 21738 21739 21707 21744 21748
* 21513 1
+ 4589 13086
= 21750 21751
spec 16379 584 16380
spec 21752 17 21753
subst 21735 21736 21707 21749 21754
refl 21732
law 21756
subst 21734 21727 21707 21755 21757
+ 1 21729
= 21730 21759
refl 21728
law 21761
subst 21760 6026 17 15276 21762
subst 21731 21732 21708 21758 21763
* 21514 1
+ 55 21750
= 21765 21766
spec 4055 21507 4056
spec 21767 17 21768
subst 21726 21728 21708 21764 21769
refl 21723
law 21771
subst 21725 21718 21708 21770 21772
+ 1 21720
= 21721 21774
refl 21719
law 21776
subst 21775 6026 17 15276 21777
subst 21722 21723 21709 21773 21778
* 21715 1
+ 55 21765
= 21780 21781
spec 4055 21508 4056
spec 21782 17 21783
subst 21717 21719 21709 21779 21784
= 21711 2749
refl 21710
law 21787
subst 21786 21500 21509 21602 21788
subst 21713 21714 21709 21785 21789
subst 21712 21710 21709 21790 21788
+ 17 5989
+ 15212 21792
+ 112 5999
+ 15214 21794
= 21795 1
+ 13084 21792
+ 17 21797
+ 13165 21794
+ 112 21799
= 21800 113
= 21799 1
+ 13084 5989
+ 17 21803
+ 13165 5999
+ 112 21805
= 21806 113
+ 13165 1
+ 1 13165
= 21808 21809
spec 15 13084 3714
spec 21810 5989 21811
refl 21804
law 21813
subst 21807 21803 21707 21812 21814
+ 13165 113
+ 112 21808
= 21816 21817
* 127 762
+ 21819 8
+ 21819 1
+ 5 21821
= 21820 21822
all 21823
spec 34 13084 3714
spec 21824 17 21825
spec 21818 5989 21826
subst 21802 21804 21708 21815 21827
refl 21798
law 21829
subst 21801 21797 21708 21828 21830
+ 15214 1
= 21832 21817
spec 7558 13084 7559
spec 21833 21792 21834
subst 21796 21798 21709 21831 21835
+ 15212 13652
+ 15214 13993
= 21838 21832
= 13993 1
* 12893 17
* 15094 112
= 21842 1
+ 6026 6091
+ 6037 6101
= 21845 1
+ 17 6091
+ 112 6101
= 21848 113
refl 21847
law 21850
subst 21849 6091 5989 16243 21851
+ 1 6101
= 21845 21853
refl 21844
law 21855
subst 21854 6026 17 15276 21856
subst 21846 21847 21792 21852 21857
* 15094 1
+ 55 4589
= 21859 21860
spec 4055 274 4056
spec 21861 17 21862
subst 21843 21844 21792 21858 21863
= 13993 2749
refl 13652
law 21866
subst 21865 635 12893 12913 21867
subst 21840 21841 21792 21864 21868
refl 21837
law 21870
subst 21839 13652 21792 21869 21871
+ 1 13993
= 21698 21873
refl 21697
law 21875
subst 21874 8156 15212 15291 21876
subst 21706 21837 21793 21872 21877
subst 21706 21793 21709 21836 21878
subst 21706 21709 21710 21791 21879
subst 21699 21499 591 21705 21880
* 1038 1
+ 21882 21694
= 21883 21698
= 1 21691
+ 584 635
= 21886 591
imp 11348 1202
imp 11057 20585
imp 21889 89
imp 21890 89
imp 11354 21891
imp 21892 89
imp 21893 89
all 21894
imp 21895 89
imp 21896 89
all 21897
imp 21898 89
imp 21899 89
all 21900
imp 21901 89
imp 21902 89
all 21903
imp 21904 89
imp 11353 21905
imp 21906 89
imp 21888 21907
imp 21908 89
+ 591 861
= 21910 762
* 70 274
= 21912 112
imp 21213 21913
imp 1896 21914
imp 17333 21915
imp 21911 21916
imp 20741 21917
+ 762 1038
= 21919 795
= 2482 127
imp 21267 21921
imp 2316 21922
imp 17500 21923
imp 21920 21924
imp 20766 21925
all 21926
+ 795 1003
= 21928 994
imp 21333 5140
imp 1284 21930
imp 1247 21931
imp 21929 21932
imp 20798 21933
all 21934
all 21935
imp 1099 1286
imp 5277 21937
imp 11057 21938
imp 11354 21939
imp 20830 21940
all 21941
all 21942
all 21943
imp 14351 1202
imp 14383 1290
imp 21946 89
imp 21947 89
imp 12750 21948
imp 21949 89
imp 21950 89
imp 14359 21951
imp 21952 89
imp 21953 89
all 21954
imp 21955 89
imp 21956 89
all 21957
imp 21958 89
imp 21959 89
all 21960
imp 21961 89
imp 21962 89
all 21963
imp 21964 89
imp 14357 21965
imp 21966 89
imp 21945 21967
imp 21968 89
imp 11462 1543
imp 11438 21970
imp 11404 21971
imp 21969 21972
all 21973
all 21974
all 21975
all 21976
imp 14428 1202
imp 14469 1293
imp 21979 89
imp 21980 89
imp 14434 21981
imp 21982 89
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
all 21990
imp 21991 89
imp 21992 89
all 21993
imp 21994 89
imp 14433 21995
imp 21996 89
imp 21978 21997
imp 21998 89
= 1133 1219
imp 11545 1544
imp 22000 22001
imp 21999 22002
all 22003
all 22004
all 22005
all 22006
all 22007
spec 1553 591 3714
spec 22008 584 22009
spec 21977 127 22010
spec 21944 635 22011
spec 21936 17 22012
spec 21927 5 22013
spec 21918 21143 22014
mp 21909 22015 3714
= 21910 1
subst 21701 21499 21508 21599 21597
= 21910 5247
refl 21886
law 22020
subst 22019 635 12893 12913 22021
subst 22017 21607 21508 21622 22022
subst 22017 21508 21499 22018 22023
subst 22017 21499 591 3714 22024
mp 21887 22016 22025
mp 1896 22026 3714
mp 1920 22027 3714
mp 21172 22028 21678
refl 21684
law 22030
subst 21885 21684 17 22029 22031
* 861 1
+ 14260 22033
= 22034 21698
= 1 21693
= 21499 591
imp 14644 5041
imp 14675 5144
imp 22039 89
imp 22040 89
imp 11057 22041
imp 22042 89
imp 22043 89
imp 14651 22044
imp 22045 89
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
all 22050
imp 22051 89
imp 22052 89
all 22053
imp 22054 89
imp 22055 89
all 22056
imp 22057 89
imp 14649 22058
imp 22059 89
imp 22038 22060
imp 22061 89
imp 14728 1202
imp 14759 1290
imp 22064 89
imp 22065 89
imp 11438 22066
imp 22067 89
imp 22068 89
imp 14735 22069
imp 22070 89
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
all 22075
imp 22076 89
imp 22077 89
all 22078
imp 22079 89
imp 22080 89
all 22081
imp 22082 89
imp 14733 22083
imp 22084 89
imp 22063 22085
imp 22086 89
= 21501 762
* 21214 127
= 22089 112
imp 16847 22090
imp 16639 22091
imp 17333 22092
imp 22088 22093
imp 22087 22094
imp 14821 8895
imp 14852 8943
imp 22097 89
imp 22098 89
imp 11545 22099
imp 22100 89
imp 22101 89
imp 14828 22102
imp 22103 89
imp 22104 89
all 22105
imp 22106 89
imp 22107 89
all 22108
imp 22109 89
imp 22110 89
all 22111
imp 22112 89
imp 22113 89
all 22114
imp 22115 89
imp 14826 22116
imp 22117 89
imp 22096 22118
imp 22119 89
+ 1003 591
= 22121 795
= 1639 127
imp 15517 22123
imp 9187 22124
imp 17500 22125
imp 22122 22126
imp 22120 22127
all 22128
imp 14916 8974
imp 14947 9022
imp 22131 89
imp 22132 89
imp 12305 22133
imp 22134 89
imp 22135 89
imp 14923 22136
imp 22137 89
imp 22138 89
all 22139
imp 22140 89
imp 22141 89
all 22142
imp 22143 89
imp 22144 89
all 22145
imp 22146 89
imp 22147 89
all 22148
imp 22149 89
imp 14921 22150
imp 22151 89
imp 22130 22152
imp 22153 89
+ 1143 762
= 22155 994
imp 17387 2483
imp 9407 22157
imp 1247 22158
imp 22156 22159
imp 22154 22160
all 22161
all 22162
= 12500 1576
imp 22164 89
all 22165
imp 22166 89
imp 22167 9118
= 12259 1256
imp 22169 89
all 22170
imp 22171 89
= 16865 1211
imp 16890 9193
imp 22174 89
imp 22175 89
imp 12546 22176
imp 22177 89
imp 22178 89
imp 22173 22179
imp 22180 89
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
all 22185
imp 22186 89
imp 22187 89
all 22188
imp 22189 89
imp 22190 89
all 22191
imp 22192 89
imp 22172 22193
imp 22194 89
imp 22168 22195
imp 22196 89
imp 1099 5140
imp 14675 22198
imp 11057 22199
imp 14651 22200
imp 22197 22201
all 22202
all 22203
all 22204
= 12705 1257
imp 22206 89
all 22207
imp 22208 89
imp 22209 1202
= 12500 1219
imp 22211 89
all 22212
imp 22213 89
= 16941 8683
imp 12750 21418
imp 22216 89
imp 22217 89
imp 22215 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
all 22227
imp 22228 89
imp 22229 89
all 22230
imp 22231 89
imp 22214 22232
imp 22233 89
imp 22210 22234
imp 22235 89
imp 14759 1543
imp 11438 22237
imp 14735 22238
imp 22236 22239
all 22240
all 22241
all 22242
all 22243
spec 22008 861 22009
spec 22244 112 22245
spec 22205 274 22246
spec 22163 17 22247
spec 22129 1073 22248
spec 22095 1 22249
mp 22062 22250 3714
mp 22037 22251 3714
mp 1896 22252 3714
mp 21198 22253 21646
mp 16107 22254 3714
refl 21687
law 22256
subst 22036 21687 17 22255 22257
subst 22035 17 21687 22258 21876
subst 21884 17 21684 22032 22259
subst 21696 21697 8165 21881 22260
* 1 2812
* 5 869
* 1 22263
* 274 584
* 112 22265
* 5 22266
* 1 22267
* 5 5999
* 1 22269
* 1 6022
* 127 274
* 5 22272
* 1 22273
* 127 22265
* 5 22275
* 1 22276
* 5 13271
* 1 22278
+ 22277 22279
+ 22274 22280
+ 22271 22281
+ 22270 22282
+ 22268 22283
+ 22264 22284
+ 22262 22285
= 1 21695
+ 22268 22270
+ 22264 22288
+ 22262 22289
+ 22282 22290
* 17 22265
* 5 22292
* 584 591
* 274 22294
* 17 22295
* 5 22296
+ 22297 16195
+ 22293 22298
+ 16192 22299
* 17 13271
* 5 22301
* 127 22294
* 17 22303
* 5 22304
* 17 4516
* 5 22306
+ 22305 22307
+ 22302 22308
+ 14550 22309
+ 22300 22310
= 22311 1
+ 22270 22281
+ 22268 22313
+ 22264 22314
+ 22262 22315
+ 22271 22316
+ 22307 22299
+ 22305 22318
+ 22302 22319
+ 14550 22320
+ 16192 22321
= 22322 1
+ 22271 22315
+ 22262 22324
+ 16192 22320
+ 14550 22326
+ 14550 1
= 22327 22328
= 22326 1
+ 22271 22314
+ 22264 22331
+ 16192 22319
+ 22302 22333
+ 22302 1
= 22334 22335
= 22333 1
+ 22271 22313
+ 22268 22338
+ 16192 22318
+ 22305 22340
+ 22305 1
= 22341 22342
+ 22307 1
+ 16192 22344
+ 16192 1
+ 22307 22346
= 22345 22347
+ 16214 8
+ 5 16216
= 22349 22350
all 22351
spec 34 22271 3714
spec 22352 22270 22353
spec 22348 22281 22354
refl 22339
law 22356
subst 22343 22338 22283 22355 22357
+ 16192 22342
+ 22305 22346
= 22359 22360
spec 22352 22268 22353
spec 22361 22313 22362
subst 22337 22339 22284 22358 22363
refl 22332
law 22365
subst 22336 22331 22284 22364 22366
+ 16192 22335
+ 22302 22346
= 22368 22369
spec 22352 22264 22353
spec 22370 22314 22371
subst 22330 22332 22285 22367 22372
refl 22325
law 22374
subst 22329 22324 22285 22373 22375
+ 16192 22328
+ 14550 22346
= 22377 22378
spec 22352 22262 22353
spec 22379 22315 22380
subst 22323 22325 22286 22376 22381
+ 22281 22290
+ 22271 22383
+ 22299 22310
+ 16192 22385
= 22386 22346
= 22385 1
+ 22270 22280
+ 22268 22389
+ 22264 22390
+ 22262 22391
+ 22274 22392
+ 22307 22298
+ 22305 22394
+ 22302 22395
+ 14550 22396
+ 22293 22397
= 22398 1
+ 22274 22391
+ 22262 22400
+ 22293 22396
+ 14550 22402
= 22403 22328
= 22402 1
+ 22274 22390
+ 22264 22406
+ 22293 22395
+ 22302 22408
= 22409 22335
= 22408 1
+ 22274 22389
+ 22268 22412
+ 22293 22394
+ 22305 22414
= 22415 22342
+ 22293 22344
+ 22293 1
+ 22307 22418
= 22417 22419
* 112 22294
* 17 22421
+ 22422 8
+ 22422 1
+ 5 22424
= 22423 22425
all 22426
spec 34 22274 3714
spec 22427 22270 22428
spec 22420 22280 22429
refl 22413
law 22431
subst 22416 22412 22313 22430 22432
+ 22293 22342
+ 22305 22418
= 22434 22435
spec 22427 22268 22428
spec 22436 22389 22437
subst 22411 22413 22314 22433 22438
refl 22407
law 22440
subst 22410 22406 22314 22439 22441
+ 22293 22335
+ 22302 22418
= 22443 22444
spec 22427 22264 22428
spec 22445 22390 22446
subst 22405 22407 22315 22442 22447
refl 22401
law 22449
subst 22404 22400 22315 22448 22450
+ 22293 22328
+ 14550 22418
= 22452 22453
spec 22427 22262 22428
spec 22454 22391 22455
subst 22399 22401 22316 22451 22456
+ 22280 22290
+ 22274 22458
+ 22298 22310
+ 22293 22460
= 22461 22418
= 22460 1
+ 22270 22279
+ 22268 22464
+ 22264 22465
+ 22262 22466
+ 22277 22467
+ 22307 16195
+ 22305 22469
+ 22302 22470
+ 14550 22471
+ 22297 22472
= 22473 1
+ 22277 22466
+ 22262 22475
+ 22297 22471
+ 14550 22477
= 22478 22328
= 22477 1
+ 22277 22465
+ 22264 22481
+ 22297 22470
+ 22302 22483
= 22484 22335
= 22483 1
+ 22277 22464
+ 22268 22487
+ 22297 22469
+ 22305 22489
= 22490 22342
+ 22297 22344
+ 22297 1
+ 22307 22493
= 22492 22494
* 591 762
* 584 22496
* 112 22497
* 17 22498
+ 22499 8
+ 22499 1
+ 5 22501
= 22500 22502
all 22503
spec 34 22277 3714
spec 22504 22270 22505
spec 22495 22279 22506
refl 22488
law 22508
subst 22491 22487 22389 22507 22509
+ 22297 22342
+ 22305 22493
= 22511 22512
spec 22504 22268 22505
spec 22513 22464 22514
subst 22486 22488 22390 22510 22515
refl 22482
law 22517
subst 22485 22481 22390 22516 22518
+ 22297 22335
+ 22302 22493
= 22520 22521
spec 22504 22264 22505
spec 22522 22465 22523
subst 22480 22482 22391 22519 22524
refl 22476
law 22526
subst 22479 22475 22391 22525 22527
+ 22297 22328
+ 14550 22493
= 22529 22530
spec 22504 22262 22505
spec 22531 22466 22532
subst 22474 22476 22392 22528 22533
+ 22279 22290
+ 22277 22535
+ 16195 22310
+ 22297 22537
= 22538 22493
= 22537 1
+ 22279 22289
+ 22262 22541
+ 16195 22309
+ 14550 22543
= 22544 22328
= 22543 1
+ 22279 22288
+ 22264 22547
+ 16195 22308
+ 22302 22549
= 22550 22335
= 22549 1
+ 22279 22270
+ 22268 22553
+ 16195 22307
+ 22305 22555
= 22556 22342
+ 16195 1
+ 1 16195
= 22558 22559
spec 15 22279 3714
spec 22560 22270 22561
refl 22554
law 22563
subst 22557 22553 22464 22562 22564
+ 16195 22342
+ 22305 22558
= 22566 22567
* 112 16202
* 17 22569
+ 22570 8
+ 22570 1
+ 5 22572
= 22571 22573
all 22574
spec 34 22279 3714
spec 22575 22268 22576
spec 22568 22270 22577
subst 22552 22554 22465 22565 22578
refl 22548
law 22580
subst 22551 22547 22465 22579 22581
+ 16195 22335
+ 22302 22558
= 22583 22584
spec 22575 22264 22576
spec 22585 22288 22586
subst 22546 22548 22466 22582 22587
refl 22542
law 22589
subst 22545 22541 22466 22588 22590
+ 16195 22328
+ 14550 22558
= 22592 22593
spec 22575 22262 22576
spec 22594 22289 22595
subst 22540 22542 22467 22591 22596
refl 22536
law 22598
subst 22539 22535 22467 22597 22599
+ 22298 1
+ 22297 22558
= 22601 22602
+ 22499 5
+ 22604 1
= 22605 22500
all 22606
spec 23 22277 3714
spec 22607 22279 22608
spec 22603 22290 22609
subst 22463 22536 22468 22600 22610
subst 22463 22468 22392 22534 22611
refl 22459
law 22613
subst 22462 22458 22392 22612 22614
+ 22299 1
+ 22293 22601
= 22616 22617
+ 22422 5
+ 22619 1
= 22620 22423
all 22621
spec 23 22274 3714
spec 22622 22280 22623
spec 22618 22290 22624
subst 22388 22459 22393 22615 22625
subst 22388 22393 22316 22457 22626
refl 22384
law 22628
subst 22387 22383 22316 22627 22629
+ 22300 1
+ 16192 22616
= 22631 22632
+ 16214 5
+ 22634 1
= 22635 22349
all 22636
spec 23 22271 3714
spec 22637 22281 22638
spec 22633 22290 22639
subst 22312 22384 22317 22630 22640
subst 22312 22317 22286 22382 22641
+ 22282 21688
+ 22300 21694
= 22644 22631
= 21694 1
+ 22262 22270
* 12893 22647
+ 14550 22307
* 15094 22649
= 22650 1
+ 22264 22268
+ 22647 22652
+ 22302 22305
+ 22649 22654
= 22655 1
+ 22270 22652
+ 22262 22657
+ 22307 22654
+ 14550 22659
= 22660 22328
= 22659 1
+ 22270 22268
+ 22264 22663
+ 22307 22305
+ 22302 22665
= 22666 22335
+ 1 22307
= 22344 22668
spec 15 22270 3714
spec 22669 22268 22670
refl 22664
law 22672
subst 22667 22663 22288 22671 22673
+ 22307 22335
+ 22302 22344
= 22675 22676
* 112 6289
* 17 22678
+ 22679 8
+ 22679 1
+ 5 22681
= 22680 22682
all 22683
spec 34 22270 3714
spec 22684 22264 22685
spec 22677 22268 22686
subst 22662 22664 22289 22674 22687
refl 22658
law 22689
subst 22661 22657 22289 22688 22690
+ 22649 1
+ 14550 22344
= 22692 22693
* 17 869
+ 22695 5
+ 22696 1
+ 22695 8
= 22697 22698
all 22699
spec 23 22262 3714
spec 22700 22270 22701
spec 22694 22652 22702
subst 22656 22658 22290 22691 22703
* 51 22647
* 274 22647
+ 22705 22706
* 51 22649
* 584 22649
+ 22708 22709
= 22710 1
+ 22647 22706
+ 22649 22709
= 22713 22692
= 22709 1
* 274 22262
* 274 22270
+ 22716 22717
* 584 14550
* 584 22307
+ 22719 22720
= 22721 1
+ 22264 22717
+ 22302 22720
= 22724 22335
= 22720 1
* 274 22269
* 1 22727
* 584 22306
* 5 22729
= 22730 59
= 22729 1
* 274 5999
* 5 22733
* 584 4516
* 17 22735
= 22736 70
= 22735 1
* 869 584
* 13271 1
* 127 4589
= 22740 22741
spec 7453 274 7454
spec 22742 584 22743
* 3055 584
* 3169 591
= 22746 7330
spec 16241 112 16242
refl 22745
law 22749
subst 22747 3055 869 22748 22750
= 1 22746
* 3169 1
* 584 6664
= 22753 22754
spec 16254 112 16255
spec 22755 584 22756
subst 22752 22745 22733 22757 22750
subst 22738 22745 22739 22751 22758
subst 22738 22739 22266 22744 22759
refl 22734
law 22761
subst 22737 22733 22266 22760 22762
* 275 5999
spec 16265 5999 16266
* 7449 5999
* 12954 4516
* 1 4516
= 22767 22768
refl 22766
law 22770
subst 22769 7449 275 16272 22771
= 1 22767
spec 16279 5999 16280
subst 22773 22766 22727 22774 22771
subst 22732 22766 22764 22772 22775
subst 22732 22764 22734 22765 22776
subst 22732 22734 22267 22763 22777
refl 22728
law 22779
subst 22731 22727 22267 22778 22780
* 4406 22269
* 2406 1
* 5 4589
= 22783 22784
spec 85 274 7435
spec 22785 22269 22786
* 4570 22269
* 4588 22306
* 1 22306
= 22789 22790
spec 16241 1 16242
refl 22788
law 22793
subst 22791 4570 4406 22792 22794
= 1 22789
spec 16254 1 16255
spec 14614 22269 22797
subst 22796 22788 22717 22798 22794
subst 22726 22788 22782 22795 22799
subst 22726 22782 22728 22787 22800
subst 22726 22728 22268 22781 22801
refl 22723
law 22803
subst 22725 22717 22268 22802 22804
+ 1 22720
= 22721 22806
= 22719 1
* 274 2812
* 1 22809
* 584 4547
* 5 22811
= 22812 59
= 22811 1
* 5 3055
* 17 3169
= 22816 70
refl 22815
law 22818
subst 22817 3055 869 22748 22819
* 275 112
spec 16265 112 16266
* 7449 112
* 12954 127
= 22824 4353
refl 22823
law 22826
subst 22825 7449 275 16272 22827
= 1 22824
spec 16279 112 16280
subst 22829 22823 22809 22830 22827
subst 22814 22823 22821 22828 22831
subst 22814 22821 22815 22822 22832
subst 22814 22815 22263 22820 22833
refl 22810
law 22835
subst 22813 22809 22263 22834 22836
* 4406 2812
spec 22785 2812 22786
* 4570 2812
* 4588 4547
* 1 4547
= 22841 22842
refl 22840
law 22844
subst 22843 4570 4406 22792 22845
= 1 22841
spec 14614 2812 22797
subst 22847 22840 22716 22848 22845
subst 22808 22840 22838 22846 22849
subst 22808 22838 22810 22839 22850
subst 22808 22810 22264 22837 22851
refl 22718
law 22853
subst 22807 22716 22264 22852 22854
subst 22722 22723 22652 22805 22855
* 584 22328
+ 22719 4589
= 22857 22858
spec 16412 22262 16413
spec 22859 22270 22860
subst 22715 22718 22652 22856 22861
refl 22712
law 22863
subst 22714 22706 22652 22862 22864
+ 1 22709
= 22710 22866
= 22708 1
* 51 22262
* 51 22270
+ 22869 22870
* 51 14550
* 51 22307
+ 22872 22873
= 22874 1
+ 22262 22870
+ 14550 22873
= 22877 22328
spec 56 22270 3714
refl 22876
law 22880
subst 22878 22870 22270 22879 22881
+ 1 22873
= 22874 22883
spec 56 22262 3714
refl 22871
law 22886
subst 22884 22869 22262 22885 22887
subst 22875 22876 22647 22882 22888
* 51 22328
+ 22872 55
= 22890 22891
spec 4035 22262 4036
spec 22892 22270 22893
subst 22868 22871 22647 22889 22894
refl 22707
law 22896
subst 22867 22705 22647 22895 22897
subst 22711 22712 22653 22865 22898
spec 21861 22647 21862
subst 22651 22707 22653 22899 22900
subst 22651 22653 22290 22704 22901
* 12893 21687
* 15094 21693
= 22904 21859
= 21693 1
* 1 2406
+ 64 22907
* 22908 112
* 16449 127
= 22910 1
* 64 112
* 22907 112
+ 22912 22913
* 16220 127
+ 14553 22915
= 22916 1
+ 22262 22913
+ 14550 22915
= 22919 22328
= 22915 1
* 2406 112
* 1 22922
* 16219 127
* 5 22924
= 22925 59
= 22924 1
* 5 6101
* 17 6713
= 22929 70
spec 13087 112 13088
refl 22928
law 22932
subst 22930 6101 5999 22931 22933
spec 18010 112 18011
subst 22927 22928 22269 22934 22935
refl 22923
law 22937
subst 22926 22922 22269 22936 22938
* 16220 1
* 5 18008
= 22940 22941
spec 85 2406 7435
spec 22942 112 22943
subst 22921 22923 22270 22939 22944
refl 22918
law 22946
subst 22920 22913 22270 22945 22947
+ 1 22915
= 22916 22949
* 11890 1
* 5 70
= 22951 22952
spec 85 5 7435
spec 22953 112 22954
refl 22914
law 22956
subst 22950 22912 22262 22955 22957
subst 22917 22918 22647 22948 22958
* 16449 1
+ 22951 22940
= 22960 22961
+ 11900 5
* 22963 1
+ 14554 59
= 22964 22965
all 22966
spec 80 64 3714
spec 22967 22907 22968
spec 22962 112 22969
subst 22911 22914 22647 22959 22970
= 21693 4353
= 16187 1
+ 5 2406
* 22974 1
= 16519 1
+ 59 22783
= 16524 1
+ 64 22783
= 16528 11891
= 16523 1
* 5 7310
= 16532 1
* 64 584
spec 22953 584 22954
= 16537 7330
= 70 8109
spec 66 5 3714
spec 22987 1 22988
refl 2482
law 22990
subst 22986 59 64 22989 22991
= 1 16537
spec 14560 1 14561
spec 84 584 22994
subst 22993 2482 22982 22995 22991
subst 22983 2482 22984 22992 22996
subst 22983 22984 22907 22985 22997
= 16548 70
refl 22784
law 23000
subst 22999 4589 7310 15229 23001
spec 18010 1 18011
subst 22981 22784 22982 23002 23003
subst 22981 22982 22907 22998 23004
refl 22979
law 23006
subst 22980 22783 22907 23005 23007
+ 1 16523
= 16524 23009
refl 22977
law 23011
subst 23010 59 64 22989 23012
subst 22978 22979 22908 23008 23013
* 16518 1
+ 70 18008
= 23015 23016
spec 15935 2406 15936
spec 23017 1 23018
subst 22976 22977 22908 23014 23019
= 16187 64
= 8165 1
* 15094 5
= 16574 1
+ 240 4588
= 16577 1
+ 5 4588
= 16580 25
refl 23027
law 23029
subst 23028 4588 2406 18017 23030
+ 1 16292
= 16577 23032
refl 23025
law 23034
subst 23033 240 5 6080 23035
subst 23026 23027 22974 23031 23036
spec 15283 5 15284
subst 23024 23025 22974 23037 23038
= 8165 8109
refl 1073
law 23041
subst 23040 861 15094 15115 23042
subst 23022 23023 22974 23039 23043
refl 21686
law 23045
subst 23021 1073 22974 23044 23046
subst 22973 22975 22908 23020 23047
subst 22972 21686 22908 23048 22257
subst 22906 22909 22647 22971 23049
refl 22903
law 23051
subst 22905 21687 22647 23050 23052
* 1 21693
= 21694 23054
refl 21688
law 23056
subst 23055 635 12893 12913 23057
subst 22646 22903 22648 23053 23058
subst 22646 22648 22290 22902 23059
refl 22643
law 23061
subst 22645 21688 22290 23060 23062
+ 1 21694
= 21695 23064
= 21692 1
+ 22271 22274
* 15094 23067
+ 16192 22293
* 15186 23069
= 23070 1
+ 23067 22280
+ 23069 1
+ 16192 22418
= 23073 23074
spec 22637 22274 22638
spec 23075 22280 23076
* 51 23067
* 584 23067
+ 23078 23079
* 51 23069
* 591 23069
+ 23081 23082
= 23083 1
+ 23067 23079
+ 23069 23082
= 23086 23073
= 23082 1
+ 22279 22277
spec 22560 22277 22561
* 584 22271
* 584 22274
+ 23091 23092
* 591 16192
* 591 22293
+ 23094 23095
= 23096 1
+ 22279 23092
+ 16195 23095
= 23099 22558
= 23095 1
* 584 22273
* 1 23102
* 591 22292
* 5 23104
= 23105 59
= 23104 1
* 584 22272
* 5 23108
* 591 22265
* 17 23110
= 23111 70
= 23110 1
* 584 274
* 127 23114
* 591 584
* 274 23116
= 23117 4570
spec 13087 274 13088
refl 23115
law 23120
subst 23118 23114 22265 23119 23121
* 13271 274
* 16193 1
* 274 13086
= 23124 23125
spec 14615 584 14616
spec 23126 274 23127
* 3169 274
* 4809 584
= 23130 7310
spec 13087 127 13088
refl 23129
law 23133
subst 23131 3169 13271 23132 23134
= 1 23130
* 4809 1
* 591 4570
= 23137 23138
spec 17997 127 17998
spec 23139 274 23140
subst 23136 23129 23108 23141 23134
subst 23113 23129 23123 23135 23142
subst 23113 23123 23115 23128 23143
subst 23113 23115 22275 23122 23144
refl 23109
law 23146
subst 23112 23108 22275 23145 23147
* 2406 22272
spec 18010 22272 18011
* 4588 22272
* 16292 22265
* 1 22265
= 23152 23153
refl 23151
law 23155
subst 23154 4588 2406 18017 23156
= 1 23152
spec 18024 22272 18025
subst 23158 23151 23102 23159 23156
subst 23107 23151 23149 23157 23160
subst 23107 23149 23109 23150 23161
subst 23107 23109 22276 23148 23162
refl 23103
law 23164
subst 23106 23102 22276 23163 23165
* 7310 22273
* 830 1
* 5 13086
= 23168 23169
spec 85 584 7435
spec 23170 22273 23171
* 4589 22273
* 6150 22292
* 1 22292
= 23174 23175
refl 23173
law 23177
subst 23176 4589 7310 15229 23178
= 1 23174
spec 17997 1 17998
spec 16253 22273 23181
subst 23180 23173 23092 23182 23178
subst 23101 23173 23167 23179 23183
subst 23101 23167 23103 23172 23184
subst 23101 23103 22277 23166 23185
refl 23098
law 23187
subst 23100 23092 22277 23186 23188
+ 1 23095
= 23096 23190
= 23094 1
* 584 6022
* 1 23193
* 591 5989
* 5 23195
= 23196 59
= 23195 1
* 5 3169
= 16471 70
refl 23199
law 23201
subst 23200 3169 13271 23132 23202
* 2406 127
spec 18010 127 18011
* 4588 127
* 16292 274
= 23207 4406
refl 23206
law 23209
subst 23208 4588 2406 18017 23210
= 1 23207
spec 18024 127 18025
subst 23212 23206 23193 23213 23210
subst 23198 23206 23204 23211 23214
subst 23198 23204 23199 23205 23215
subst 23198 23199 22278 23203 23216
refl 23194
law 23218
subst 23197 23193 22278 23217 23219
* 7310 6022
spec 23170 6022 23171
* 4589 6022
* 6150 5989
* 1 5989
= 23224 23225
refl 23223
law 23227
subst 23226 4589 7310 15229 23228
= 1 23224
spec 16253 6022 23181
subst 23230 23223 23091 23231 23228
subst 23192 23223 23221 23229 23232
subst 23192 23221 23194 23222 23233
subst 23192 23194 22279 23220 23234
refl 23093
law 23236
subst 23191 23091 22279 23235 23237
subst 23097 23098 23089 23189 23238
* 591 22346
+ 23094 13086
= 23240 23241
* 762 8
+ 12961 16296
= 23243 23244
all 23245
spec 74 584 3714
spec 23246 22271 23247
spec 23242 22274 23248
subst 23088 23093 23089 23239 23249
subst 23088 23089 22280 23090 23250
refl 23085
law 23252
subst 23087 23079 22280 23251 23253
+ 1 23082
= 23083 23255
= 23081 1
* 51 22271
* 51 22274
+ 23258 23259
* 51 16192
* 51 22293
+ 23261 23262
= 23263 1
+ 22271 23259
+ 16192 23262
= 23266 22346
spec 56 22274 3714
refl 23265
law 23269
subst 23267 23259 22274 23268 23270
+ 1 23262
= 23263 23272
spec 56 22271 3714
refl 23260
law 23275
subst 23273 23258 22271 23274 23276
subst 23264 23265 23067 23271 23277
* 51 22346
+ 23261 55
= 23279 23280
spec 4035 22271 4036
spec 23281 22274 23282
subst 23257 23260 23067 23278 23283
refl 23080
law 23285
subst 23256 23078 23067 23284 23286
subst 23084 23085 23072 23254 23287
spec 15283 23067 15284
subst 23071 23080 23072 23288 23289
subst 23071 23072 22282 23077 23290
* 15094 21684
* 15186 21691
= 23293 15281
= 21691 1
* 1 275
+ 64 23296
* 23297 127
+ 11890 17799
* 23299 274
= 23300 1
* 64 127
* 23296 127
+ 23302 23303
* 17799 274
+ 16454 23305
= 23306 1
+ 22271 23303
+ 16192 23305
= 23309 22346
= 23305 1
* 275 127
* 1 23312
* 13084 274
* 5 23314
= 23315 59
= 23314 1
* 5 14269
* 17 23114
= 23319 70
spec 16241 127 16242
refl 23318
law 23322
subst 23320 14269 22272 23321 23323
spec 16265 127 16266
subst 23317 23318 22273 23324 23325
refl 23313
law 23327
subst 23316 23312 22273 23326 23328
* 17799 1
* 5 15217
= 23330 23331
spec 85 275 7435
spec 23332 127 23333
subst 23311 23313 22274 23329 23334
refl 23308
law 23336
subst 23310 23303 22274 23335 23337
+ 1 23305
= 23306 23339
spec 22953 127 22954
refl 23304
law 23342
subst 23340 23302 22271 23341 23343
subst 23307 23308 23067 23338 23344
* 23299 1
+ 22951 23330
= 23346 23347
spec 22967 23296 22968
spec 23348 127 23349
subst 23301 23304 23067 23345 23350
= 21691 4406
= 21690 1
+ 1 4406
* 5 23354
* 17 22974
= 23356 1
* 5 4406
+ 59 23358
* 17 2406
+ 69 23360
= 23361 1
+ 64 23358
+ 11890 23360
= 23364 11891
= 23360 1
* 64 274
spec 22953 274 22954
= 16178 7310
refl 1639
law 23370
subst 23369 59 64 22989 23371
= 1 16178
spec 84 274 22994
subst 23373 1639 23358 23374 23371
subst 23366 1639 23367 23372 23375
subst 23366 23367 23296 23368 23376
refl 23363
law 23378
subst 23365 23358 23296 23377 23379
+ 1 23360
= 23361 23381
refl 23359
law 23383
subst 23382 59 64 22989 23384
subst 23362 23363 23297 23380 23385
spec 15920 1 15921
spec 72 4406 23387
subst 23357 23359 23297 23386 23388
= 21690 70
= 1073 1
* 12893 1
= 23023 1
+ 55 4570
= 23025 1
+ 1 4570
= 23027 8
refl 23396
law 23398
subst 23397 4570 4406 22792 23399
+ 1 4588
= 23025 23401
refl 23394
law 23403
subst 23402 55 1 4140 23404
subst 23395 23396 23354 23400 23405
spec 21861 1 21862
subst 23393 23394 23354 23406 23407
= 1073 64
refl 21143
law 23410
subst 23409 635 12893 12913 23411
subst 23391 23392 23354 23408 23412
refl 21683
law 23414
subst 23390 21143 23354 23413 23415
subst 23353 23355 23297 23389 23416
subst 23352 21683 23297 23417 22031
subst 23295 23298 23067 23351 23418
refl 23292
law 23420
subst 23294 21684 23067 23419 23421
* 1 21691
= 21692 23423
refl 21685
law 23425
subst 23424 861 15094 15115 23426
subst 23066 23292 23068 23422 23427
subst 23066 23068 22282 23291 23428
refl 21689
law 23430
subst 23065 21685 22282 23429 23431
subst 21696 22643 22291 23063 23432
subst 21696 22291 22286 22642 23433
subst 22287 21689 22286 23434 23431
* 5 22265
* 1 23436
+ 23437 22907
+ 23296 23438
+ 64 23439
+ 112 127
* 23440 23441
* 17 22294
* 5 23443
+ 23444 16220
+ 17799 23445
+ 11890 23446
+ 127 274
* 23447 23448
= 23449 1
+ 22262 22271
+ 23451 22315
+ 14550 16192
+ 23453 22320
= 23454 1
+ 23453 1
= 23456 22378
spec 22700 22271 22701
spec 23457 22315 23458
subst 23455 22325 22286 22376 23459
* 64 23441
* 23439 23441
+ 23461 23462
* 11890 23448
* 23446 23448
+ 23464 23465
= 23466 1
+ 23451 23462
+ 23453 23465
= 23469 23456
= 23465 1
+ 22264 22274
+ 23472 22390
+ 22302 22293
+ 23474 22395
= 23475 1
+ 23474 1
= 23477 22444
* 112 16193
* 17 23479
+ 23480 5
+ 23481 1
+ 23480 8
= 23482 23483
all 23484
spec 23 22264 3714
spec 23485 22274 23486
spec 23478 22390 23487
subst 23476 22407 22315 22442 23488
* 23296 23441
* 23438 23441
+ 23490 23491
* 17799 23448
* 23445 23448
+ 23493 23494
= 23495 1
+ 23472 23491
+ 23474 23494
= 23498 23477
= 23494 1
+ 22268 22277
+ 23501 22464
+ 22305 22297
+ 23503 22469
= 23504 1
+ 23503 1
= 23506 22512
* 274 22496
* 112 23508
* 17 23509
+ 23510 5
+ 23511 1
+ 23510 8
= 23512 23513
all 23514
spec 23 22268 3714
spec 23515 22277 23516
spec 23507 22464 23517
subst 23505 22488 22390 22510 23518
* 23437 23441
* 22907 23441
+ 23520 23521
* 23444 23448
* 16220 23448
+ 23523 23524
= 23525 1
+ 23501 23521
+ 23503 23524
= 23528 23506
= 23524 1
* 22907 127
+ 22913 23531
+ 22915 16455
= 23533 1
+ 22270 23531
+ 22307 16455
= 23536 22344
= 16455 1
* 1 23204
= 16466 59
= 16465 1
subst 23541 23199 22278 23203 23205
refl 23539
law 23543
subst 23540 23204 22278 23542 23544
spec 22942 127 22943
subst 23538 23539 22279 23545 23546
refl 23535
law 23548
subst 23537 23531 22279 23547 23549
+ 1 16455
= 23533 23551
refl 23532
law 23553
subst 23552 22913 22270 22945 23554
subst 23534 23535 22464 23550 23555
* 16220 128
+ 22915 22940
= 23557 23558
* 16222 8
* 16222 5
+ 23561 16487
= 23560 23562
all 23563
spec 74 22907 3714
spec 23564 112 23565
spec 23559 127 23566
subst 23530 23532 22464 23556 23567
refl 23527
law 23569
subst 23529 23521 22464 23568 23570
+ 1 23524
= 23525 23572
= 23523 1
* 23437 112
* 23437 127
+ 23575 23576
* 23444 127
* 23444 274
+ 23578 23579
= 23580 1
+ 22268 23576
+ 22305 23579
= 23583 22342
= 23579 1
* 23436 127
* 1 23586
* 23443 274
* 5 23588
= 23589 59
= 23588 1
* 22265 127
* 5 23592
* 22294 274
* 17 23594
= 23595 70
= 23594 1
* 274 13271
* 584 16193
= 23599 1
* 22272 584
* 22265 1
* 274 4589
= 23602 23603
spec 14615 274 14616
spec 23604 584 23605
* 14269 584
* 23114 591
= 23608 7330
refl 23607
law 23610
subst 23609 14269 22272 23321 23611
= 1 23608
* 23114 1
* 584 4570
= 23614 23615
spec 16254 127 16255
spec 23616 584 23617
subst 23613 23607 23598 23618 23611
subst 23600 23607 23601 23612 23619
subst 23600 23601 22275 23606 23620
* 274 3169
* 584 4809
= 23623 4589
refl 23622
law 23625
subst 23624 3169 13271 23132 23626
* 22294 1
* 584 13086
= 23628 23629
spec 16254 584 16255
spec 23630 127 23631
subst 23597 23622 23598 23627 23632
subst 23597 23598 22275 23621 23633
refl 23593
law 23635
subst 23596 23592 22275 23634 23636
* 23443 1
* 17 23628
= 23638 23639
spec 14560 22265 14561
spec 23640 127 23641
subst 23591 23593 22276 23637 23642
refl 23587
law 23644
subst 23590 23586 22276 23643 23645
* 23444 1
* 5 23638
= 23647 23648
spec 85 23436 7435
spec 23649 127 23650
subst 23585 23587 22277 23646 23651
refl 23582
law 23653
subst 23584 23576 22277 23652 23654
+ 1 23579
= 23580 23656
= 23578 1
* 23436 112
* 1 23659
* 23443 127
* 5 23661
= 23662 59
= 23661 1
* 22265 112
* 5 23665
* 22294 127
* 17 23667
= 23668 70
= 23667 1
* 274 6101
* 584 6713
= 23672 4589
refl 23671
law 23674
subst 23673 6101 5999 22931 23675
spec 23630 112 23631
subst 23670 23671 22733 23676 23677
subst 23670 22733 22266 22760 23678
refl 23666
law 23680
subst 23669 23665 22266 23679 23681
spec 23640 112 23641
subst 23664 23666 22267 23682 23683
refl 23660
law 23685
subst 23663 23659 22267 23684 23686
spec 23649 112 23650
subst 23658 23660 22268 23687 23688
refl 23577
law 23690
subst 23657 23575 22268 23689 23691
subst 23581 23582 23501 23655 23692
* 23444 128
+ 23578 23647
= 23694 23695
* 112 22496
* 17 23697
* 23698 8
* 23698 5
* 23698 1
+ 23700 23701
= 23699 23702
all 23703
spec 74 23437 3714
spec 23704 112 23705
spec 23696 127 23706
subst 23574 23577 23501 23693 23707
refl 23522
law 23709
subst 23573 23520 23501 23708 23710
subst 23526 23527 23502 23571 23711
* 23445 1
+ 23647 22940
= 23713 23714
+ 23698 5
* 23716 1
+ 23701 59
= 23717 23718
all 23719
spec 80 23437 3714
spec 23720 22907 23721
spec 23715 23441 23722
subst 23500 23522 23502 23712 23723
subst 23500 23502 22390 23519 23724
refl 23497
law 23726
subst 23499 23491 22390 23725 23727
+ 1 23494
= 23495 23729
= 23493 1
* 23296 112
+ 23732 23303
* 17799 127
+ 23734 23305
= 23735 1
+ 22264 23303
+ 22302 23305
= 23738 22335
refl 23737
law 23740
subst 23739 23303 22274 23335 23741
= 23735 23339
= 23734 1
* 1 22821
* 13084 127
* 5 23746
= 23747 59
= 23746 1
subst 23749 22815 22263 22820 22822
refl 23745
law 23751
subst 23748 22821 22263 23750 23752
spec 23332 112 23333
subst 23744 23745 22264 23753 23754
refl 23733
law 23756
subst 23743 23732 22264 23755 23757
subst 23736 23737 23472 23742 23758
* 17799 128
+ 23734 23330
= 23760 23761
* 17806 8
* 17806 5
* 17806 1
+ 23764 23765
= 23763 23766
all 23767
spec 74 23296 3714
spec 23768 112 23769
spec 23762 127 23770
subst 23731 23733 23472 23759 23771
refl 23492
law 23773
subst 23730 23490 23472 23772 23774
subst 23496 23497 23473 23728 23775
* 23446 1
+ 23330 23713
= 23777 23778
+ 17806 5
* 23780 1
+ 23765 59
= 23781 23782
all 23783
spec 80 23296 3714
spec 23784 23438 23785
spec 23779 23441 23786
subst 23471 23492 23473 23776 23787
subst 23471 23473 22315 23489 23788
refl 23468
law 23790
subst 23470 23462 22315 23789 23791
+ 1 23465
= 23466 23793
= 23464 1
+ 22912 23302
+ 14553 16454
= 23797 1
+ 22262 23302
+ 14550 16454
= 23800 22328
refl 23799
law 23802
subst 23801 23302 22271 23341 23803
+ 1 16454
= 23797 23805
refl 23796
law 23807
subst 23806 22912 22262 22955 23808
subst 23798 23799 23451 23804 23809
* 11890 128
+ 14553 22951
= 23811 23812
* 11900 8
* 11900 5
+ 23815 14554
= 23814 23816
all 23817
spec 74 64 3714
spec 23818 112 23819
spec 23813 127 23820
subst 23795 23796 23451 23810 23821
refl 23463
law 23823
subst 23794 23461 23451 23822 23824
subst 23467 23468 23452 23792 23825
* 23447 1
+ 22951 23777
= 23827 23828
spec 22967 23439 22968
spec 23829 23441 23830
subst 23450 23463 23452 23826 23831
subst 23450 23452 22286 23460 23832
* 23440 992
* 23447 1786
= 23835 23827
spec 4559 112 4560
refl 23834
law 23838
subst 23836 992 23441 23837 23839
* 1 1786
= 21681 23841
= 21680 1
* 22974 23354
* 16518 22974
= 23845 1
+ 23297 23438
+ 23299 1
+ 17799 1
+ 11890 23849
= 23848 23850
+ 22963 1
+ 11900 8
= 23852 23853
all 23854
spec 23 64 3714
spec 23855 23296 23856
spec 23851 23438 23857
* 2406 23354
+ 23355 23859
* 16219 22974
+ 23356 23861
= 23862 1
+ 23297 23859
+ 23299 23861
= 23865 23848
= 23861 1
+ 22907 23437
+ 16220 1
+ 1 16220
= 23869 23870
spec 15 22907 3714
spec 23871 23437 23872
* 2406 4406
+ 22783 23874
* 16219 2406
+ 16523 23876
= 23877 1
+ 22907 23874
+ 16220 23876
= 23880 23869
= 23876 1
* 5 23153
* 5 22294
* 17 23884
= 23885 1
* 64 22265
spec 22953 22265 22954
* 59 22265
* 69 22294
* 1 22294
= 23890 23891
refl 23889
law 23893
subst 23892 59 64 22989 23894
= 1 23890
spec 84 22265 22994
subst 23896 23889 23883 23897 23894
subst 23886 23889 23887 23895 23898
subst 23886 23887 23437 23888 23899
* 584 4406
* 5 23901
* 591 2406
* 17 23903
= 23904 70
= 23903 1
* 1 23114
* 5 23116
= 23908 59
refl 23907
law 23910
subst 23909 23114 22265 23119 23911
* 7310 274
spec 23170 274 23171
* 4589 274
* 6150 584
= 23916 7310
refl 23915
law 23918
subst 23917 4589 7310 15229 23919
= 1 23916
spec 16253 274 23181
subst 23921 23915 23901 23922 23919
subst 23906 23915 23913 23920 23923
subst 23906 23913 23907 23914 23924
subst 23906 23907 23153 23912 23925
refl 23902
law 23927
subst 23905 23901 23153 23926 23928
spec 18010 4406 18011
subst 23882 23902 23883 23929 23930
subst 23882 23883 23437 23900 23931
refl 23879
law 23933
subst 23881 23874 23437 23932 23934
+ 1 23876
= 23877 23936
refl 23875
law 23938
subst 23937 22783 22907 23005 23939
subst 23878 23879 23868 23935 23940
* 16219 8
+ 16523 18008
= 23942 23943
* 6476 8
* 6476 5
+ 23946 16478
= 23945 23947
all 23948
spec 74 2406 3714
spec 23949 1 23950
spec 23944 4406 23951
subst 23867 23875 23868 23941 23952
subst 23867 23868 23438 23873 23953
refl 23864
law 23955
subst 23866 23859 23438 23954 23956
+ 1 23861
= 23862 23958
refl 23860
law 23960
subst 23959 23355 23297 23389 23961
subst 23863 23864 23847 23957 23962
spec 23017 23354 23018
subst 23846 23860 23847 23963 23964
subst 23846 23847 23440 23858 23965
* 22974 21143
* 16518 1073
= 23968 23015
refl 23967
law 23970
subst 23969 21143 23354 23413 23971
* 1 1073
= 21680 23973
refl 21144
law 23975
subst 23974 1073 22974 23044 23976
subst 23843 23967 23844 23972 23977
subst 23843 23844 23440 23966 23978
refl 21145
law 23980
subst 23842 21144 23440 23979 23981
subst 21682 23834 23442 23840 23982
subst 21682 23442 22286 23833 23983
subst 21682 22286 21689 23435 23984
subst 21682 21689 8165 22261 23985
mp 21146 21679 23986
mp 21142 3714 23987
intro 23988
gen 23989
mp 16109 16110 23990
intro 23991
dne 23992
mp 21110 3714 23993
intro 23994
gen 23995
mp 16109 16110 23996
intro 23997
dne 23998
mp 21077 3714 23999
intro 24000
gen 24001
mp 16109 16110 24002
intro 24003
dne 24004
intro 24005
intro 24006
intro 24007
gen 24008
gen 24009
gen 24010
gen 24011
gen 24012
mp 1824 21052 24013
intro 24014
mp 1311 3714 3714
intro 24016
intro 24017
mp 1313 3714 24018
intro 24019
dne 24020
spec 1206 112 3714
mp 1134 24022 3714
intro 24023
mp 1208 24021 24024
= 20698 112
= 20699 127
* 4698 591
= 24028 274
* 14269 762
= 24030 584
* 23114 795
= 24032 1
= 1 591
= 11392 1222
imp 24035 89
all 24036
imp 24037 89
+ 1227 795
= 17 24039
imp 24040 89
all 24041
imp 24042 89
imp 24043 89
imp 24038 24044
imp 24045 89
imp 24046 89
imp 1218 24047
imp 24048 89
imp 24049 89
imp 254 24050
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
imp 24055 89
all 24056
imp 24057 89
= 11501 11032
imp 24059 89
all 24060
imp 24061 89
+ 11037 994
= 17 24063
imp 24064 89
all 24065
imp 24066 89
imp 24067 89
imp 24062 24068
imp 24069 89
imp 24070 89
imp 11030 24071
imp 24072 89
imp 24073 89
imp 254 24074
imp 24075 89
imp 24076 89
all 24077
imp 24078 89
imp 24079 89
all 24080
imp 24081 89
= 737 11032
imp 24083 89
all 24084
imp 24085 89
+ 11037 112
= 17 24087
imp 24088 89
all 24089
imp 24090 89
imp 24091 89
imp 24086 24092
imp 24093 89
imp 24094 89
imp 11030 24095
imp 24096 89
imp 24097 89
imp 254 24098
imp 24099 89
imp 24100 89
all 24101
imp 24102 89
imp 24103 89
all 24104
imp 24105 89
= 591 1
imp 24106 24107
imp 24082 24108
= 737 11413
imp 24110 89
all 24111
imp 24112 89
+ 11418 112
= 17 24114
imp 24115 89
all 24116
imp 24117 89
imp 24118 89
imp 24113 24119
imp 24120 89
imp 24121 89
imp 11411 24122
imp 24123 89
imp 24124 89
imp 254 24125
imp 24126 89
imp 24127 89
all 24128
imp 24129 89
imp 24130 89
all 24131
imp 24132 89
imp 24133 104
imp 12219 24134
all 24135
spec 1541 994 3714
spec 24136 584 24137
spec 24109 17 24138
mp 24058 24139 3714
mp 1247 24140 3714
refl 584
law 24142
subst 24034 584 17 24141 24143
* 4406 795
= 24145 112
= 11013 1259
imp 24147 89
all 24148
imp 24149 89
+ 1264 762
= 17 24151
imp 24152 89
all 24153
imp 24154 89
imp 24155 89
imp 24150 24156
imp 24157 89
imp 24158 89
imp 1255 24159
imp 24160 89
imp 24161 89
imp 254 24162
imp 24163 89
imp 24164 89
all 24165
imp 24166 89
imp 24167 89
all 24168
imp 24169 89
imp 1218 10006
imp 24171 89
imp 24172 89
imp 254 24173
imp 24174 89
imp 24175 89
all 24176
imp 24177 89
imp 24178 89
all 24179
imp 24180 89
imp 24181 14258
imp 24058 24182
imp 24106 104
imp 11462 24184
all 24185
spec 1541 795 3714
spec 24186 274 24187
spec 24183 5 24188
mp 24170 24189 3714
mp 1284 24190 3714
subst 5561 274 5 24191 5563
* 70 795
= 24193 112
= 1197 1613
imp 24195 89
all 24196
imp 24197 89
+ 1618 591
= 17 24199
imp 24200 89
all 24201
imp 24202 89
imp 24203 89
imp 24198 24204
imp 24205 89
imp 24206 89
imp 1610 24207
imp 24208 89
imp 24209 89
imp 254 24210
imp 24211 89
imp 24212 89
all 24213
imp 24214 89
imp 24215 89
all 24216
imp 24217 89
= 11013 1578
imp 24219 89
all 24220
imp 24221 89
+ 1583 762
= 17 24223
imp 24224 89
all 24225
imp 24226 89
imp 24227 89
imp 24222 24228
imp 24229 89
imp 24230 89
imp 1575 24231
imp 24232 89
imp 24233 89
imp 254 24234
imp 24235 89
imp 24236 89
all 24237
imp 24238 89
imp 24239 89
all 24240
imp 24241 89
imp 17387 11927
imp 24242 24243
imp 17344 104
imp 1284 24245
all 24246
spec 1541 591 3714
spec 24247 127 24248
spec 24244 1 24249
mp 24218 24250 3714
imp 15480 5953
imp 24252 89
imp 24253 89
imp 254 24254
imp 24255 89
imp 24256 89
all 24257
imp 24258 89
imp 24259 89
all 24260
imp 24261 89
= 1209 7589
= 8112 16419
= 127 762
imp 24264 24265
= 4558 13
= 274 5
imp 24267 24268
all 24269
spec 46 112 3714
spec 24270 591 24271
spec 24266 795 24272
= 6894 1
= 1 7626
refl 7589
law 24276
subst 24275 7589 994 3714 24277
subst 24274 994 7589 24278 3714
mp 24263 24273 24279
subst 24262 112 591 24280 3714
mp 15517 24251 24281
subst 9765 127 1 24282 9767
subst 24194 1 127 24283 3714
subst 24146 5 274 24192 24284
subst 24033 17 584 24144 24285
intro 24286
mp 1286 3714 3714
intro 24288
intro 24289
mp 1288 3714 24290
intro 24291
dne 24292
mp 1286 24287 24293
intro 24294
mp 1099 3714 3714
intro 24296
intro 24297
mp 1288 3714 24298
intro 24299
dne 24300
mp 1099 24295 24301
intro 24302
mp 1289 3714 3714
intro 24304
intro 24305
mp 1291 3714 24306
intro 24307
dne 24308
mp 1289 24303 24309
intro 24310
mp 1284 3714 3714
intro 24312
intro 24313
mp 1291 3714 24314
intro 24315
dne 24316
mp 1284 24311 24317
intro 24318
mp 1292 3714 3714
intro 24320
intro 24321
mp 1294 3714 24322
intro 24323
dne 24324
mp 1292 24319 24325
intro 24326
mp 1247 3714 3714
intro 24328
intro 24329
mp 1294 3714 24330
intro 24331
dne 24332
mp 1247 24327 24333
intro 24334
mp 1295 3714 3714
intro 24336
intro 24337
mp 1297 3714 24338
intro 24339
dne 24340
mp 1295 24335 24341
intro 24342
mp 1210 3714 3714
intro 24344
intro 24345
mp 1297 3714 24346
intro 24347
dne 24348
mp 1210 24343 24349
intro 24350
mp 1298 24351 3714
mp 24031 3714 24352
intro 24353
gen 24354
mp 1300 3714 24355
intro 24356
dne 24357
mp 24029 3714 24358
intro 24359
gen 24360
mp 1303 3714 24361
intro 24362
dne 24363
mp 24027 3714 24364
intro 24365
gen 24366
mp 1306 3714 24367
intro 24368
dne 24369
mp 24026 3714 24370
intro 24371
gen 24372
mp 1309 24025 24373
intro 24374
dne 24375
intro 24376
intro 24377
intro 24378
intro 24379
intro 24380
gen 24381
gen 24382
gen 24383
gen 24384
gen 24385
gen 24386
gen 24387
mp 1554 24015 24388
intro 24389
imp 20975 13475
imp 24391 89
imp 24392 89
imp 254 24393
imp 24394 89
imp 24395 89
all 24396
imp 24397 89
imp 24398 89
all 24399
imp 24400 89
imp 20986 104
imp 24401 24402
all 24403
all 24404
imp 1541 24405
all 24406
imp 1441 104
imp 1382 24408
all 24409
all 24410
ind 1541
spec 1443 5 3714
mp 1382 24413 3714
subst 5851 51 1 20967 24414
intro 24415
intro 24416
gen 24417
gen 24418
mp 24411 24412 24419
= 17 378
imp 24421 89
imp 1099 24422
imp 24423 89
imp 24424 89
all 24425
imp 6246 924
all 24427
all 24428
imp 24429 8275
imp 24430 89
imp 24431 89
imp 254 24432
imp 24433 89
imp 24434 89
all 24435
imp 24436 89
imp 24437 89
all 24438
imp 24439 89
= 5 643
imp 24441 89
imp 14146 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
imp 24440 24447
spec 1512 17 3714
spec 24448 5 24449
mp 24401 24450 3714
= 17 643
imp 24452 89
imp 14146 24453
imp 24454 89
imp 24455 89
all 24456
imp 24429 13310
imp 24458 89
imp 24459 89
imp 254 24460
imp 24461 89
imp 24462 89
all 24463
imp 24464 89
imp 24465 89
all 24466
imp 24467 89
imp 11653 8546
imp 24469 89
imp 24470 89
imp 254 24471
imp 24472 89
imp 24473 89
all 24474
imp 24475 89
imp 24476 89
all 24477
imp 24478 89
= 5 21143
imp 24480 89
imp 16107 24481
imp 24482 89
imp 24483 89
all 24484
imp 24485 89
imp 24479 24486
spec 1512 112 3714
spec 24487 5 24488
mp 24468 24489 3714
= 13652 1
mp 24452 3714 3714
intro 24492
intro 24493
mp 24454 3714 24494
intro 24495
dne 24496
subst 10155 17 643 24497 10533
= 13652 21143
imp 16107 5851
imp 1030 24500
imp 16847 104
imp 1920 24502
all 24503
spec 24504 5 3714
spec 24501 1 24505
= 112 640
imp 24507 89
imp 1065 24508
mp 1065 3714 3714
intro 24510
intro 24511
mp 24509 3714 24512
intro 24513
dne 24514
mp 1065 24506 24515
mp 14146 3714 3714
intro 24517
intro 24518
mp 24454 3714 24519
intro 24520
dne 24521
mp 14146 24516 24522
refl 640
law 24524
subst 24499 5 1 24523 24525
subst 24491 643 17 24498 24526
mp 24507 3714 3714
intro 24528
intro 24529
mp 24509 3714 24530
intro 24531
dne 24532
subst 13083 640 17 24527 24533
mp 13566 3714 24534
intro 24535
gen 24536
mp 24457 24490 24537
intro 24538
dne 24539
mp 37 3714 24540
intro 24541
gen 24542
mp 24426 24451 24543
intro 24544
dne 24545
intro 24546
intro 24547
gen 24548
gen 24549
intro 24550
gen 24551
mp 24407 24420 24552
mp 1542 24390 24553
intro 24554
imp 24426 89
= 112 643
imp 24557 89
imp 14146 24558
imp 24559 89
imp 24560 89
all 24561
imp 24562 89
= 127 21143
imp 24564 89
imp 16107 24565
imp 24566 89
imp 24567 89
all 24568
imp 24569 89
spec 24568 1 3714
= 584 916
imp 24572 89
all 24573
imp 24574 89
imp 24575 89
imp 915 24576
imp 24577 89
imp 13704 24578
imp 1069 24579
all 24580
all 24581
imp 24582 13728
imp 24583 89
imp 24584 89
imp 13697 24585
imp 24586 89
imp 24587 89
all 24588
imp 24589 89
spec 14144 17 3714
= 911 13752
imp 24592 89
all 24593
imp 24594 89
+ 13757 909
= 274 24596
imp 24597 89
all 24598
imp 24599 89
imp 24600 89
imp 24595 24601
imp 24602 89
imp 819 24603
imp 1472 24604
all 24605
all 24606
imp 24607 13667
imp 24608 89
imp 24609 89
imp 13750 24610
imp 24611 89
spec 24588 5 3714
+ 2863 1
= 24614 13791
imp 24615 89
all 24616
imp 24617 89
+ 13796 2471
= 584 24619
imp 24620 89
all 24621
imp 24622 89
imp 24623 89
imp 24618 24624
imp 24625 89
imp 13789 24626
imp 8755 24627
= 911 13808
imp 24629 89
all 24630
imp 24631 89
+ 13813 909
= 591 24633
imp 24634 89
all 24635
imp 24636 89
imp 24637 89
imp 24632 24638
imp 24639 89
imp 600 24640
imp 6285 24641
all 24642
spec 24643 5 3714
spec 24628 1 24644
mp 2781 24645 13841
mp 819 24646 3714
intro 24647
intro 24648
gen 24649
gen 24650
mp 24607 3714 24651
mp 13666 24652 3714
intro 24653
mp 24609 13776 24654
intro 24655
mp 24612 24613 24656
intro 24657
mp 24590 24591 24658
intro 24659
mp 14146 3714 24660
+ 1477 1
= 24662 13859
imp 24663 89
all 24664
imp 24665 89
+ 13864 1476
= 112 24667
imp 24668 89
all 24669
imp 24670 89
imp 24671 89
imp 24666 24672
imp 24673 89
spec 13913 643 13982
mp 13884 24675 3714
+ 1074 1
= 24677 13886
imp 24678 89
all 24679
imp 24680 89
+ 13891 1073
= 127 24682
imp 24683 89
all 24684
imp 24685 89
imp 24686 89
imp 24681 24687
imp 24688 89
imp 14007 24689
imp 13992 24690
imp 2781 24604
all 24692
spec 24693 127 3714
spec 24691 1 24694
mp 13988 24695 14026
mp 13666 24696 3714
mp 24674 24676 24697
mp 24557 24661 24698
intro 24699
mp 24560 24571 24700
intro 24701
mp 24570 3714 24702
intro 24703
gen 24704
mp 13668 13682 24705
intro 24706
dne 24707
intro 24708
mp 1458 3714 14043
intro 24710
dne 24711
mp 1456 24709 24712
intro 24713
mp 955 3714 3714
intro 24715
intro 24716
mp 1458 3714 24717
intro 24718
dne 24719
mp 955 24714 24720
intro 24721
mp 1459 3714 3714
intro 24723
intro 24724
mp 1461 3714 24725
intro 24726
dne 24727
mp 1459 24722 24728
intro 24729
mp 1461 3714 14067
intro 24731
dne 24732
mp 254 24730 24733
intro 24734
mp 1462 24735 3714
mp 24563 3714 24736
intro 24737
gen 24738
mp 1464 3714 24739
intro 24740
dne 24741
mp 24556 3714 24742
intro 24743
gen 24744
mp 1467 3714 24745
intro 24746
dne 24747
intro 24748
gen 24749
gen 24750
mp 1513 24555 24751
intro 24752
mp 1431 3714 18490
intro 24754
dne 24755
mp 1429 18487 24756
intro 24757
mp 927 3714 3714
intro 24759
intro 24760
mp 1431 3714 24761
intro 24762
dne 24763
mp 927 24758 24764
intro 24765
mp 1432 3714 3714
intro 24767
intro 24768
mp 1434 3714 24769
intro 24770
dne 24771
mp 1432 24766 24772
intro 24773
mp 1434 3714 14067
intro 24775
dne 24776
mp 254 24774 24777
intro 24778
mp 1435 24779 3714
mp 18406 3714 24780
intro 24781
gen 24782
mp 1437 3714 24783
intro 24784
dne 24785
mp 18405 3714 24786
intro 24787
gen 24788
mp 1440 3714 24789
intro 24790
dne 24791
intro 24792
gen 24793
mp 1444 24753 24794
intro 24795
imp 204 89
spec 631 1 3714
spec 630 5 24798
mp 24797 24799 3714
mp 186 3714 24800
intro 24801
dne 24802
intro 24803
gen 24804
gen 24805
mp 1417 24796 24806
intro 24807
* 55 51
= 24809 1
+ 0 5
= 24811 5
+ 0 17
= 24813 17
= 24809 5
imp 18565 1331
imp 1170 1391
imp 24817 89
imp 24818 89
imp 18567 24819
imp 24820 89
imp 24821 89
all 24822
imp 24823 89
imp 24824 89
all 24825
imp 24826 89
imp 24827 89
all 24828
imp 24829 89
imp 24830 89
all 24831
imp 24832 89
imp 5705 24833
imp 24834 89
imp 24816 24835
imp 24836 89
imp 24815 24837
imp 1502 24838
imp 938 24839
imp 1537 24840
imp 24814 24841
= 1333 112
imp 2361 1331
imp 1896 1391
imp 24845 89
imp 24846 89
imp 2367 24847
imp 24848 89
imp 24849 89
all 24850
imp 24851 89
imp 24852 89
all 24853
imp 24854 89
imp 24855 89
all 24856
imp 24857 89
imp 24858 89
all 24859
imp 24860 89
imp 2366 24861
imp 24862 89
imp 24844 24863
imp 24864 89
imp 1384 24865
imp 1099 24866
imp 1382 24867
imp 19215 24868
imp 24843 24869
all 24870
+ 0 127
= 24872 127
imp 11685 1331
imp 1603 1391
imp 24875 89
imp 24876 89
imp 11691 24877
imp 24878 89
imp 24879 89
all 24880
imp 24881 89
imp 24882 89
all 24883
imp 24884 89
imp 24885 89
all 24886
imp 24887 89
imp 24888 89
all 24889
imp 24890 89
imp 11690 24891
imp 24892 89
imp 24874 24893
imp 24894 89
imp 1384 24895
imp 14146 24896
imp 1382 24897
imp 1358 24898
imp 24873 24899
all 24900
all 24901
imp 11740 1331
imp 2292 1391
imp 24904 89
imp 24905 89
imp 11746 24906
imp 24907 89
imp 24908 89
all 24909
imp 24910 89
imp 24911 89
all 24912
imp 24913 89
imp 24914 89
all 24915
imp 24916 89
imp 24917 89
all 24918
imp 24919 89
imp 11745 24920
imp 24921 89
imp 24903 24922
imp 24923 89
imp 1384 24924
imp 1099 24925
imp 1382 24926
imp 1030 24927
imp 18540 24928
all 24929
all 24930
all 24931
imp 18611 1202
imp 1382 1290
imp 24934 89
imp 24935 89
imp 1247 24936
imp 24937 89
imp 24938 89
imp 18617 24939
imp 24940 89
imp 24941 89
all 24942
imp 24943 89
imp 24944 89
all 24945
imp 24946 89
imp 24947 89
all 24948
imp 24949 89
imp 24950 89
all 24951
imp 24952 89
imp 18616 24953
imp 24954 89
imp 24933 24955
imp 24956 89
imp 1196 24957
imp 1099 24958
imp 1382 24959
imp 1170 24960
imp 18567 24961
all 24962
all 24963
all 24964
all 24965
spec 20647 0 20648
spec 24966 51 24967
spec 24932 5 24968
spec 24902 1 24969
spec 24871 51 24970
spec 24842 1 24971
spec 3 5 3714
mp 24812 24972 24973
mp 952 24974 3714
mp 938 24975 3714
mp 952 24976 3714
* 240 51
= 24978 1
= 24978 52
refl 24809
law 24981
subst 24980 55 1 4140 24982
subst 24979 52 1 15193 24983
mp 24810 24977 24984
mp 18561 3714 24985
intro 24986
gen 24987
mp 987 19135 24988
intro 24989
dne 24990
gen 24991
mp 1413 24808 24992
intro 24993
spec 181 584 3714
= 11013 5
imp 24996 89
all 24997
imp 24998 89
imp 11919 24999
imp 11348 25000
imp 108 15066
imp 14228 25002
all 25003
spec 125 861 3714
spec 25004 274 25005
spec 25001 584 25006
mp 1201 25007 3714
mp 1208 25008 24024
mp 20576 24995 25009
intro 25010
dne 25011
intro 25012
mp 1203 3714 25013
= 3047 795
imp 16847 5141
imp 25016 89
imp 25017 89
imp 2316 25018
imp 25019 89
imp 25020 89
imp 2292 25021
imp 25022 89
imp 25023 89
imp 25015 25024
imp 25025 89
imp 25026 89
all 25027
imp 25028 89
imp 25029 89
all 25030
imp 25031 89
imp 25032 89
all 25033
imp 25034 89
spec 1308 112 3714
= 7597 762
= 1197 1578
imp 25038 89
all 25039
imp 25040 89
+ 1583 591
= 17 25042
imp 25043 89
all 25044
imp 25045 89
imp 25046 89
imp 25041 25047
imp 25048 89
imp 25049 89
imp 1575 25050
imp 25051 89
imp 25052 89
imp 254 25053
imp 25054 89
imp 25055 89
all 25056
imp 25057 89
imp 25058 89
all 25059
imp 25060 89
imp 21921 89
imp 16107 25062
imp 25063 89
imp 25064 89
imp 1638 25065
imp 25066 89
imp 25067 89
imp 25061 25068
imp 25069 89
imp 25070 89
imp 25037 25071
imp 25072 89
imp 25073 89
all 25074
imp 25075 89
imp 25076 89
all 25077
imp 25078 89
spec 25033 17 3714
imp 21913 89
imp 14146 25081
imp 25082 89
imp 25083 89
imp 1170 25084
imp 25085 89
imp 25086 89
imp 14328 25087
imp 25088 89
imp 25089 89
imp 14635 25090
imp 25091 89
imp 25092 89
all 25093
imp 25094 89
spec 25077 5 3714
spec 25093 1 3714
mp 1134 3714 3714
mp 1170 3714 3714
mp 1196 24296 3714
intro 25100
mp 1717 19104 25101
intro 25102
mp 1834 25099 25103
intro 25104
mp 1837 25098 25105
intro 25106
mp 1840 25097 25107
intro 25108
mp 25095 25096 25109
intro 25110
mp 25079 25080 25111
intro 25112
mp 25035 25036 25113
intro 25114
intro 25115
mp 1311 25014 25116
intro 25117
intro 25118
intro 25119
intro 25120
intro 25121
intro 25122
gen 25123
gen 25124
gen 25125
gen 25126
gen 25127
gen 25128
gen 25129
mp 1326 24994 25130
intro 25131
mp 991 3714 18391
spec 181 5 3714
imp 108 5560
imp 1831 25135
spec 6021 1 6023
spec 25136 5 25137
mp 186 25138 3714
mp 204 25139 3714
mp 20429 25134 25140
intro 25141
dne 25142
intro 25143
mp 1126 25133 25144
intro 25145
intro 25146
gen 25147
gen 25148
mp 1132 25132 25149
intro 25150
imp 1468 89
all 25152
imp 25153 89
imp 988 25154
all 25155
imp 1441 89
all 25157
imp 25158 89
ind 988
spec 25157 51 3714
mp 938 25161 3714
intro 25162
mp 25159 25160 25163
imp 20986 89
all 25165
imp 25166 89
spec 25165 58 3714
s 7877
+ 25169 1
= 25170 2786
imp 25171 89
all 25172
imp 25173 89
+ 2791 7877
= 17 25175
imp 25176 89
all 25177
imp 25178 89
imp 25179 89
imp 25174 25180
imp 25181 89
imp 25182 89
imp 20975 25183
imp 25184 89
imp 25185 89
imp 254 25186
imp 25187 89
imp 25188 89
all 25189
imp 25190 89
imp 25191 89
all 25192
imp 25193 89
imp 1502 25194
spec 984 5 3714
spec 25195 1 25196
mp 952 25197 3714
mp 982 25168 25198
intro 25199
mp 25167 3714 25200
intro 25201
gen 25202
mp 987 3714 25203
intro 25204
dne 25205
intro 25206
gen 25207
mp 25156 25164 25208
mp 989 25151 25209
intro 25210
* 635 127
s 25212
+ 25213 1
= 25214 2786
imp 25215 89
all 25216
imp 25217 89
+ 2791 25212
= 17 25219
imp 25220 89
all 25221
imp 25222 89
imp 25223 89
imp 25218 25224
imp 25225 89
imp 25226 89
imp 20975 25227
imp 25228 89
imp 25229 89
imp 254 25230
imp 25231 89
imp 25232 89
all 25233
imp 25234 89
imp 25235 89
all 25236
imp 25237 89
* 861 274
s 25239
+ 25240 1
= 25241 6252
imp 25242 89
all 25243
imp 25244 89
+ 6257 25239
= 17 25246
imp 25247 89
all 25248
imp 25249 89
imp 25250 89
imp 25245 25251
imp 25252 89
imp 25253 89
imp 24429 25254
imp 25255 89
imp 25256 89
imp 254 25257
imp 25258 89
imp 25259 89
all 25260
imp 25261 89
imp 25262 89
all 25263
imp 25264 89
= 7 453
imp 25266 89
all 25267
imp 25268 89
* 1 453
+ 25270 5
= 584 25271
imp 25272 89
all 25273
imp 25274 89
imp 25275 89
imp 25269 25276
imp 25277 89
imp 25278 273
imp 6246 25279
all 25280
all 25281
imp 25282 89
imp 25253 25283
imp 25284 89
imp 25285 89
all 25286
imp 25287 89
imp 25288 89
all 25289
imp 600 273
imp 6285 25291
all 25292
all 25293
imp 25294 89
imp 8545 25295
imp 25296 89
imp 25297 89
all 25298
imp 25299 89
imp 25300 89
all 25301
imp 25302 89
* 373 17
= 795 764
imp 25305 89
all 25306
imp 25307 89
imp 25308 89
imp 761 25309
imp 25310 89
imp 25311 273
imp 755 25312
all 25313
all 25314
imp 25315 89
imp 751 25316
imp 25317 89
imp 25318 89
all 25319
imp 25320 89
imp 25321 89
all 25322
imp 25323 89
all 25324
all 25325
spec 787 5 3714
spec 25326 1 25327
spec 785 373 25328
spec 25303 25304 25329
* 1038 584
s 25331
+ 25332 1
= 25333 6294
imp 25334 89
all 25335
imp 25336 89
+ 6299 25331
= 17 25338
imp 25339 89
all 25340
imp 25341 89
imp 25342 89
imp 25337 25343
imp 25344 89
imp 25345 89
imp 11653 25346
imp 25347 89
imp 25348 89
imp 254 25349
imp 25350 89
imp 25351 89
all 25352
imp 25353 89
imp 25354 89
all 25355
imp 25356 89
* 1003 591
s 25358
+ 25359 1
= 25360 5113
imp 25361 89
all 25362
imp 25363 89
+ 5118 25358
= 17 25365
imp 25366 89
all 25367
imp 25368 89
imp 25369 89
imp 25364 25370
imp 25371 89
imp 25372 89
imp 5110 25373
imp 25374 89
imp 25375 89
imp 254 25376
imp 25377 89
imp 25378 89
all 25379
imp 25380 89
imp 25381 89
all 25382
imp 25383 89
= 112 247
imp 25385 89
all 25386
imp 25387 89
imp 25388 89
imp 245 25389
imp 25390 89
= 274 916
imp 25392 89
all 25393
imp 25394 89
imp 25395 89
imp 915 25396
imp 25397 89
imp 13675 25398
imp 6285 25399
all 25400
all 25401
= 112 25338
imp 25403 89
all 25404
imp 25405 89
imp 25406 89
imp 25337 25407
imp 25408 89
imp 25409 89
imp 25402 25410
imp 25411 89
imp 25412 89
imp 25391 25413
imp 25414 89
imp 25415 89
all 25416
imp 25417 89
spec 25382 5 3714
spec 25416 1 3714
= 239 6038
imp 25421 89
all 25422
imp 25423 89
+ 18437 51
= 127 25425
imp 25426 89
all 25427
imp 25428 89
imp 25429 89
imp 25424 25430
imp 25431 89
= 231 861
imp 25433 89
all 25434
imp 25435 89
= 231 1038
imp 25437 89
all 25438
imp 25439 89
= 7 6114
imp 25441 89
all 25442
imp 25443 89
* 1 6114
+ 25445 5
= 274 25446
imp 25447 89
all 25448
imp 25449 89
imp 25450 89
imp 25444 25451
imp 25452 89
imp 25453 18430
imp 25440 25454
spec 25281 0 3714
spec 25455 51 25456
spec 314 274 3714
mp 25436 25457 25458
mp 25432 25459 3714
mp 254 3714 25460
= 5 591
imp 25462 89
* 278 274
s 25464
= 911 25465
imp 25466 89
all 25467
imp 25468 89
* 1 25465
+ 25470 909
= 584 25471
imp 25472 89
all 25473
imp 25474 89
imp 25475 89
imp 25469 25476
imp 25477 89
= 5093 1003
imp 25479 89
all 25480
imp 25481 89
= 5170 1143
imp 25483 89
all 25484
imp 25485 89
* 5169 584
s 25487
= 7 25488
imp 25489 89
all 25490
imp 25491 89
* 1 25488
+ 25493 5
= 591 25494
imp 25495 89
all 25496
imp 25497 89
imp 25498 89
imp 25492 25499
imp 25500 89
* 5169 127
s 25502
= 7 25503
imp 25504 89
all 25505
imp 25506 89
* 1 25503
+ 25508 5
= 274 25509
imp 25510 89
all 25511
imp 25512 89
imp 25513 89
imp 25507 25514
imp 25515 89
imp 25501 25516
imp 25486 25517
imp 771 25278
imp 5107 25519
all 25520
spec 25521 6 3714
spec 25518 58 25522
= 5170 6
imp 25524 89
all 25525
imp 25526 89
imp 5560 25527
spec 175 6 3714
spec 25528 591 25529
mp 1069 25530 3714
mp 25482 25523 25531
= 737 795
imp 25533 89
all 25534
imp 25535 89
* 373 584
s 25537
= 7 25538
imp 25539 89
all 25540
imp 25541 89
* 1 25538
+ 25543 5
= 591 25544
imp 25545 89
all 25546
imp 25547 89
imp 25548 89
imp 25542 25549
imp 25550 89
= 24614 25488
imp 25552 89
all 25553
imp 25554 89
+ 25493 2471
= 591 25556
imp 25557 89
all 25558
imp 25559 89
imp 25560 89
imp 25555 25561
imp 25562 89
imp 25551 25563
imp 25536 25564
* 278 591
s 25566
= 911 25567
imp 25568 89
all 25569
imp 25570 89
* 1 25567
+ 25572 909
= 762 25573
imp 25574 89
all 25575
imp 25576 89
imp 25577 89
imp 25571 25578
imp 25579 89
imp 771 25580
imp 998 25581
all 25582
spec 25583 5 3714
spec 25565 1 25584
mp 1069 25585 3714
all 25521
imp 2017 805
all 25588
all 25589
= 737 1143
imp 25591 89
all 25592
imp 25593 89
imp 696 25551
imp 25594 25595
imp 25590 25596
* 168 795
s 25598
= 7 25599
imp 25600 89
all 25601
imp 25602 89
* 1 25599
+ 25604 5
= 994 25605
imp 25606 89
all 25607
imp 25608 89
imp 25609 89
imp 25603 25610
imp 25611 89
imp 25612 771
imp 1683 25613
all 25614
all 25615
imp 25278 771
imp 5107 25617
imp 25616 25618
all 25619
* 168 994
s 25621
= 7 25622
imp 25623 89
all 25624
imp 25625 89
* 1 25622
+ 25627 5
= 1135 25628
imp 25629 89
all 25630
imp 25631 89
imp 25632 89
imp 25626 25633
imp 25634 89
imp 25635 804
imp 583 25636
all 25637
all 25638
imp 600 804
imp 812 25640
imp 25639 25641
all 25642
all 25643
* 168 1135
s 25645
= 7 25646
imp 25647 89
all 25648
imp 25649 89
* 1 25646
+ 25651 5
= 1256 25652
imp 25653 89
all 25654
imp 25655 89
imp 25656 89
imp 25650 25657
imp 25658 89
= 994 593
imp 25660 89
all 25661
imp 25662 89
imp 25663 89
imp 590 25664
imp 25665 89
imp 25659 25666
imp 583 25667
all 25668
all 25669
= 762 715
imp 25671 89
all 25672
imp 25673 89
imp 25674 89
imp 713 25675
imp 25676 89
imp 25677 25612
imp 812 25678
imp 25670 25679
all 25680
all 25681
all 25682
* 168 1256
s 25684
= 7 25685
imp 25686 89
all 25687
imp 25688 89
* 1 25685
+ 25690 5
= 1219 25691
imp 25692 89
all 25693
imp 25694 89
imp 25695 89
imp 25689 25696
imp 25697 89
imp 25698 600
imp 583 25699
all 25700
all 25701
imp 819 25635
imp 812 25703
imp 25702 25704
all 25705
all 25706
all 25707
all 25708
= 1248 797
imp 25710 89
all 25711
imp 25712 89
imp 25713 89
imp 794 25714
imp 25715 89
imp 25716 600
imp 583 25717
all 25718
all 25719
= 1256 593
imp 25721 89
all 25722
imp 25723 89
imp 25724 89
imp 590 25725
imp 25726 89
imp 819 25727
imp 812 25728
imp 25720 25729
all 25730
all 25731
all 25732
all 25733
all 25734
spec 828 274 3714
spec 25735 127 25736
spec 25709 112 25737
spec 25683 17 25738
spec 25644 1038 25739
spec 25620 5 25740
spec 25597 1 25741
mp 25587 25742 3714
mp 6246 25743 3714
mp 273 25744 3714
mp 25278 25586 25745
mp 25478 25532 25746
intro 25747
imp 5851 89
imp 25749 5560
imp 121 25750
spec 210 5 3714
spec 25751 591 25752
= 737 6
imp 25754 89
all 25755
imp 25756 89
imp 25757 121
spec 342 5 3714
spec 25758 591 25759
mp 6246 25760 3714
mp 11874 25753 25761
mp 25463 25762 3714
mp 1069 25748 25763
mp 923 3714 25764
intro 25765
* 6 17
s 25767
+ 25768 1
s 6
* 25770 127
s 25771
= 25769 25772
imp 25773 89
all 25774
imp 25775 89
* 1 25772
+ 25777 25767
= 274 25778
imp 25779 89
all 25780
imp 25781 89
imp 25782 89
imp 25776 25783
imp 25784 89
subst 4509 5 591 3714 4511
+ 1145 1
* 2021 127
s 25788
= 25787 25789
imp 25790 89
all 25791
imp 25792 89
* 1 25789
+ 25794 1144
= 274 25795
imp 25796 89
all 25797
imp 25798 89
imp 25799 89
imp 25793 25800
imp 25801 89
= 7 21147
imp 25803 89
all 25804
imp 25805 89
* 1 21147
+ 25807 5
= 127 25808
imp 25809 89
all 25810
imp 25811 89
imp 25812 89
imp 25806 25813
imp 25814 89
= 1197 21147
imp 25816 89
all 25817
imp 25818 89
+ 25807 591
= 127 25820
imp 25821 89
all 25822
imp 25823 89
imp 25824 89
imp 25819 25825
imp 25826 89
= 11013 21173
imp 25828 89
all 25829
imp 25830 89
* 1 21173
+ 25832 762
= 274 25833
imp 25834 89
all 25835
imp 25836 89
imp 25837 89
imp 25831 25838
imp 25839 89
= 7 21173
imp 25841 89
all 25842
imp 25843 89
+ 25832 5
= 274 25845
imp 25846 89
all 25847
imp 25848 89
imp 25849 89
imp 25844 25850
imp 25851 89
imp 25852 24107
imp 25840 25853
= 169 16614
imp 25855 89
all 25856
imp 25857 89
* 1 16614
+ 25859 17
= 584 25860
imp 25861 89
all 25862
imp 25863 89
imp 25864 89
imp 25858 25865
imp 25866 89
= 7 16614
imp 25868 89
all 25869
imp 25870 89
+ 25859 5
= 584 25872
imp 25873 89
all 25874
imp 25875 89
imp 25876 89
imp 25871 25877
imp 25878 89
imp 25879 104
imp 25867 25880
all 25881
= 169 25538
imp 25883 89
all 25884
imp 25885 89
+ 25543 17
= 591 25887
imp 25888 89
all 25889
imp 25890 89
imp 25891 89
imp 25886 25892
imp 25893 89
imp 25551 104
imp 25894 25895
all 25896
all 25897
= 762 534
imp 25899 89
all 25900
imp 25901 89
imp 25902 89
imp 532 25903
imp 25904 89
= 762 689
imp 25906 89
all 25907
imp 25908 89
imp 25909 89
imp 688 25910
imp 25911 89
imp 25912 104
imp 25905 25913
all 25914
all 25915
all 25916
spec 702 112 3714
spec 25917 17 25918
spec 25898 591 25919
spec 25882 584 25920
spec 25854 1 25921
* 1003 274
s 25923
= 1197 25924
imp 25925 89
all 25926
imp 25927 89
* 1 25924
+ 25929 591
= 584 25930
imp 25931 89
all 25932
imp 25933 89
imp 25934 89
imp 25928 25935
imp 25936 89
= 11013 1003
imp 25938 89
all 25939
imp 25940 89
= 11392 1143
imp 25942 89
all 25943
imp 25944 89
* 1143 584
s 25946
= 7 25947
imp 25948 89
all 25949
imp 25950 89
* 1 25947
+ 25952 5
= 591 25953
imp 25954 89
all 25955
imp 25956 89
imp 25957 89
imp 25951 25958
imp 25959 89
imp 25960 25852
imp 25945 25961
spec 25521 591 3714
spec 25962 584 25963
spec 92 1038 3714
mp 25941 25964 25965
mp 25937 25966 3714
mp 25827 25922 25967
= 169 497
imp 25969 89
all 25970
imp 25971 89
* 1 497
+ 25973 17
= 274 25974
imp 25975 89
all 25976
imp 25977 89
imp 25978 89
imp 25972 25979
imp 25980 89
subst 25981 5 591 3714 3714
mp 25815 25968 25982
subst 25802 584 1 25983 3714
subst 25785 591 5 25786 25984
mp 923 3714 25985
intro 25986
mp 25463 25766 25987
intro 25988
dne 25989
intro 25990
intro 25991
gen 25992
gen 25993
mp 24429 3714 25994
mp 25253 25995 3714
intro 25996
mp 25256 25461 25997
intro 25998
mp 25259 25420 25999
intro 26000
mp 25418 25419 26001
intro 26002
intro 26003
mp 25282 3714 3714
intro 26005
intro 26006
mp 25284 3714 26007
intro 26008
dne 26009
mp 25282 26004 26010
intro 26011
mp 25253 3714 3714
intro 26013
intro 26014
mp 25284 3714 26015
intro 26016
dne 26017
mp 25253 26012 26018
intro 26019
mp 25285 26020 3714
mp 25384 3714 26021
intro 26022
gen 26023
mp 25287 3714 26024
intro 26025
dne 26026
mp 25357 3714 26027
intro 26028
gen 26029
mp 25290 25330 26030
intro 26031
dne 26032
intro 26033
mp 751 3714 3714
intro 26035
intro 26036
mp 942 3714 26037
intro 26038
dne 26039
mp 751 26034 26040
intro 26041
mp 941 3714 3714
intro 26043
intro 26044
mp 942 3714 26045
intro 26046
dne 26047
mp 941 26042 26048
intro 26049
mp 943 3714 3714
intro 26051
intro 26052
mp 945 3714 26053
intro 26054
dne 26055
mp 943 26050 26056
intro 26057
mp 945 3714 14067
intro 26059
dne 26060
mp 254 26058 26061
intro 26062
mp 946 26063 3714
mp 25265 3714 26064
intro 26065
gen 26066
mp 948 3714 26067
intro 26068
dne 26069
mp 25238 3714 26070
intro 26071
gen 26072
mp 951 3714 26073
intro 26074
dne 26075
intro 26076
gen 26077
gen 26078
mp 985 25211 26079
intro 26080
= 51 247
imp 26082 89
all 26083
imp 26084 89
imp 26085 89
imp 245 26086
imp 26087 89
= 51 266
imp 26089 89
all 26090
imp 26091 89
imp 26092 89
imp 264 26093
imp 26094 89
= 51 916
imp 26096 89
all 26097
imp 26098 89
imp 26099 89
imp 915 26100
imp 26101 89
imp 26095 26102
imp 258 26103
all 26104
all 26105
imp 26088 89
imp 26106 26107
imp 26108 89
imp 26109 89
imp 26088 26110
imp 26111 89
imp 26112 89
all 26113
imp 26114 89
spec 936 51 3714
s 4014
= 239 26117
imp 26118 89
all 26119
imp 26120 89
* 1 26117
+ 26122 51
= 51 26123
imp 26124 89
all 26125
imp 26126 89
imp 26127 89
imp 26121 26128
imp 26129 89
* 168 51
s 26131
= 7 26132
imp 26133 89
all 26134
imp 26135 89
* 1 26132
+ 26137 5
= 51 26138
imp 26139 89
all 26140
imp 26141 89
imp 26142 89
imp 26136 26143
imp 26144 89
* 278 51
s 26146
= 911 26147
imp 26148 89
all 26149
imp 26150 89
* 1 26147
+ 26152 909
= 51 26153
imp 26154 89
all 26155
imp 26156 89
imp 26157 89
imp 26151 26158
imp 26159 89
imp 26145 26160
imp 258 26161
all 26162
all 26163
imp 26130 89
imp 26164 26165
imp 26166 89
imp 26167 89
imp 26130 26168
imp 26169 89
spec 26113 51 3714
+ 238 0
= 26172 26117
spec 26119 0 3714
= 26172 1
= 1 26117
= 26117 1
= 26117 193
refl 26117
law 26179
subst 26178 4014 51 4019 26180
subst 26177 238 3911 3992 26181
subst 26176 26117 3911 26182 26180
= 26172 18373
refl 26172
law 26185
subst 26184 238 3911 3992 26186
subst 26175 3962 3911 3966 26187
subst 26175 3911 26117 26183 26188
mp 26173 26174 26189
intro 26190
mp 26121 3714 26191
* 0 26117
+ 26193 51
= 51 26194
spec 26125 0 3714
= 1 26194
= 26194 1
+ 0 51
spec 3 51 3714
= 26194 7947
= 26193 1
* 0 3911
spec 49 3911 3714
= 26193 48
refl 26193
law 26206
subst 26205 26117 3911 26182 26207
subst 26202 26203 0 26204 26208
refl 26194
law 26210
subst 26201 26193 0 26209 26211
subst 26198 26199 51 26200 26212
subst 26197 26194 51 26213 26211
mp 26195 26196 26214
intro 26215
mp 26127 26192 26216
intro 26217
mp 26130 3714 26218
imp 97 5560
imp 18565 26220
spec 6021 0 6023
spec 26221 5 26222
mp 258 26223 3714
spec 97 5 3714
mp 18539 26224 26225
mp 20429 25134 26226
intro 26227
dne 26228
intro 26229
intro 26230
gen 26231
gen 26232
mp 26164 3714 26233
mp 26130 26234 26218
intro 26235
mp 26167 26219 26236
intro 26237
mp 26170 26171 26238
intro 26239
mp 26115 26116 26240
intro 26241
mp 938 26081 26242
intro 26243
imp 2718 89
all 26245
imp 26246 89
imp 906 26247
all 26248
imp 2435 89
all 26250
imp 26251 89
ind 906
spec 26250 51 3714
mp 309 26254 4168
intro 26255
mp 26252 26253 26256
imp 2811 89
all 26258
imp 26259 89
spec 26258 8109 3714
s 5999
+ 26262 1
= 26263 2786
imp 26264 89
all 26265
imp 26266 89
+ 2791 5999
= 17 26268
imp 26269 89
all 26270
imp 26271 89
imp 26272 89
imp 26267 26273
imp 26274 89
imp 26275 89
imp 2784 26276
imp 26277 89
imp 26278 89
imp 254 26279
imp 26280 89
imp 26281 89
all 26282
imp 26283 89
imp 26284 89
all 26285
imp 26286 89
imp 2748 26287
= 13395 874
imp 26289 89
all 26290
imp 26291 89
+ 879 13165
= 17 26293
imp 26294 89
all 26295
imp 26296 89
imp 26297 89
imp 26292 26298
imp 26299 89
imp 26300 89
imp 4364 26301
imp 26302 89
imp 26303 89
imp 254 26304
imp 26305 89
imp 26306 89
all 26307
imp 26308 89
imp 26309 89
all 26310
imp 26311 89
imp 3046 26312
all 26313
spec 902 17 3714
spec 26314 5 26315
spec 26288 1 26316
mp 860 26317 3714
mp 899 26261 26318
intro 26319
mp 26260 3714 26320
intro 26321
gen 26322
mp 905 3714 26323
intro 26324
dne 26325
intro 26326
gen 26327
mp 26249 26257 26328
gen 26329
mp 908 26244 26330
intro 26331
s 16193
+ 26333 1
= 26334 6252
imp 26335 89
all 26336
imp 26337 89
+ 6257 16193
= 17 26339
imp 26340 89
all 26341
imp 26342 89
imp 26343 89
imp 26338 26344
imp 26345 89
imp 26346 89
imp 6249 26347
imp 26348 89
imp 26349 89
imp 254 26350
imp 26351 89
imp 26352 89
all 26353
imp 26354 89
imp 26355 89
all 26356
imp 26357 89
imp 26346 25283
imp 26359 89
imp 26360 89
all 26361
imp 26362 89
imp 26363 89
all 26364
spec 25303 4547 25329
s 16202
+ 26367 1
= 26368 6294
imp 26369 89
all 26370
imp 26371 89
+ 6299 16202
= 17 26373
imp 26374 89
all 26375
imp 26376 89
imp 26377 89
imp 26372 26378
imp 26379 89
imp 26380 89
imp 6288 26381
imp 26382 89
imp 26383 89
imp 254 26384
imp 26385 89
imp 26386 89
all 26387
imp 26388 89
imp 26389 89
all 26390
imp 26391 89
s 17956
+ 26393 1
= 26394 5113
imp 26395 89
all 26396
imp 26397 89
+ 5118 17956
= 17 26399
imp 26400 89
all 26401
imp 26402 89
imp 26403 89
imp 26398 26404
imp 26405 89
imp 26406 89
imp 6344 26407
imp 26408 89
imp 26409 89
imp 254 26410
imp 26411 89
imp 26412 89
all 26413
imp 26414 89
imp 26415 89
all 26416
imp 26417 89
= 274 4383
imp 26419 89
all 26420
imp 26421 89
imp 26422 89
imp 4382 26423
imp 26424 89
imp 13675 26425
imp 6285 26426
all 26427
all 26428
= 112 26373
imp 26430 89
all 26431
imp 26432 89
imp 26433 89
imp 26372 26434
imp 26435 89
imp 26436 89
imp 26429 26437
imp 26438 89
imp 26439 89
imp 25391 26440
imp 26441 89
imp 26442 89
all 26443
imp 26444 89
spec 26416 5 3714
spec 26443 1 3714
= 3019 25465
imp 26448 89
all 26449
imp 26450 89
+ 25470 3017
= 584 26452
imp 26453 89
all 26454
imp 26455 89
imp 26456 89
imp 26451 26457
imp 26458 89
spec 25518 16239 25522
mp 25482 26460 25531
= 4378 25488
imp 26462 89
all 26463
imp 26464 89
+ 25493 4376
= 591 26466
imp 26467 89
all 26468
imp 26469 89
imp 26470 89
imp 26465 26471
imp 26472 89
imp 25551 26473
imp 25536 26474
= 4464 25567
imp 26476 89
all 26477
imp 26478 89
+ 25572 4462
= 762 26480
imp 26481 89
all 26482
imp 26483 89
imp 26484 89
imp 26479 26485
imp 26486 89
imp 771 26487
imp 998 26488
all 26489
spec 26490 5 3714
spec 26475 1 26491
mp 1069 26492 3714
mp 25278 26493 25745
mp 26459 26461 26494
intro 26495
mp 1069 26496 25763
mp 3031 3714 26497
intro 26498
* 17 994
s 26500
+ 26501 1
= 26502 25772
imp 26503 89
all 26504
imp 26505 89
+ 25777 26500
= 274 26507
imp 26508 89
all 26509
imp 26510 89
imp 26511 89
imp 26506 26512
imp 26513 89
= 4378 25789
imp 26515 89
all 26516
imp 26517 89
+ 25794 4376
= 274 26519
imp 26520 89
all 26521
imp 26522 89
imp 26523 89
imp 26518 26524
imp 26525 89
subst 26526 584 1 25983 3714
subst 26514 591 5 25786 26527
mp 3031 3714 26528
intro 26529
mp 25463 26499 26530
intro 26531
dne 26532
intro 26533
intro 26534
gen 26535
gen 26536
mp 6249 3714 26537
mp 26346 26538 3714
intro 26539
mp 26349 25461 26540
intro 26541
mp 26352 26447 26542
intro 26543
mp 26445 26446 26544
intro 26545
intro 26546
mp 26359 3714 26007
intro 26548
dne 26549
mp 25282 26547 26550
intro 26551
mp 26346 3714 3714
intro 26553
intro 26554
mp 26359 3714 26555
intro 26556
dne 26557
mp 26346 26552 26558
intro 26559
mp 26360 26560 3714
mp 26418 3714 26561
intro 26562
gen 26563
mp 26362 3714 26564
intro 26565
dne 26566
mp 26392 3714 26567
intro 26568
gen 26569
mp 26365 26366 26570
intro 26571
dne 26572
intro 26573
mp 850 3714 26037
intro 26575
dne 26576
mp 751 26574 26577
intro 26578
mp 848 3714 3714
intro 26580
intro 26581
mp 850 3714 26582
intro 26583
dne 26584
mp 848 26579 26585
intro 26586
mp 851 3714 3714
intro 26588
intro 26589
mp 853 3714 26590
intro 26591
dne 26592
mp 851 26587 26593
intro 26594
mp 853 3714 14067
intro 26596
dne 26597
mp 254 26595 26598
intro 26599
mp 854 26600 3714
mp 26358 3714 26601
intro 26602
gen 26603
mp 856 3714 26604
intro 26605
dne 26606
mp 13297 3714 26607
intro 26608
gen 26609
mp 859 3714 26610
intro 26611
dne 26612
intro 26613
gen 26614
gen 26615
gen 26616
mp 903 26332 26617
intro 26618
* 373 591
s 26620
= 7 26621
imp 26622 89
all 26623
imp 26624 89
* 1 26621
+ 26626 5
= 762 26627
imp 26628 89
all 26629
imp 26630 89
imp 26631 89
imp 26625 26632
imp 26633 89
imp 26634 89
all 26635
imp 804 89
all 26637
imp 26638 89
= 994 266
imp 26640 89
all 26641
imp 26642 89
imp 26643 89
imp 264 26644
imp 26645 89
imp 26646 89
all 26647
imp 26648 89
all 26649
spec 410 584 3714
spec 26650 274 26651
spec 26639 5 26652
= 169 26621
imp 26654 89
all 26655
imp 26656 89
+ 26626 17
= 762 26658
imp 26659 89
all 26660
imp 26661 89
imp 26662 89
imp 26657 26663
imp 26664 89
* 633 762
s 26666
= 7 26667
imp 26668 89
all 26669
imp 26670 89
* 1 26667
+ 26672 5
= 795 26673
imp 26674 89
all 26675
imp 26676 89
imp 26677 89
imp 26671 26678
imp 26679 89
* 633 584
s 26681
= 169 26682
imp 26683 89
all 26684
imp 26685 89
* 1 26682
+ 26687 17
= 591 26688
imp 26689 89
all 26690
imp 26691 89
imp 26692 89
imp 26686 26693
imp 26694 89
= 7 26682
imp 26696 89
all 26697
imp 26698 89
+ 26687 5
= 591 26700
imp 26701 89
all 26702
imp 26703 89
imp 26704 89
imp 26699 26705
imp 26706 89
imp 26707 104
imp 26695 26708
* 635 591
s 26710
= 169 26711
imp 26712 89
all 26713
imp 26714 89
* 1 26711
+ 26716 17
= 762 26717
imp 26718 89
all 26719
imp 26720 89
imp 26721 89
imp 26715 26722
imp 26723 89
= 7 26711
imp 26725 89
all 26726
imp 26727 89
+ 26716 5
= 762 26729
imp 26730 89
all 26731
imp 26732 89
imp 26733 89
imp 26728 26734
imp 26735 89
imp 26736 104
imp 26724 26737
all 26738
* 373 762
s 26740
= 169 26741
imp 26742 89
all 26743
imp 26744 89
* 1 26741
+ 26746 17
= 795 26747
imp 26748 89
all 26749
imp 26750 89
imp 26751 89
imp 26745 26752
imp 26753 89
= 7 26741
imp 26755 89
all 26756
imp 26757 89
+ 26746 5
= 795 26759
imp 26760 89
all 26761
imp 26762 89
imp 26763 89
imp 26758 26764
imp 26765 89
imp 26766 104
imp 26754 26767
all 26768
all 26769
= 994 534
imp 26771 89
all 26772
imp 26773 89
imp 26774 89
imp 532 26775
imp 26776 89
= 994 689
imp 26778 89
all 26779
imp 26780 89
imp 26781 89
imp 688 26782
imp 26783 89
imp 26784 104
imp 26777 26785
all 26786
all 26787
all 26788
spec 702 274 3714
spec 26789 127 26790
spec 26770 17 26791
spec 26739 1 26792
spec 26709 5 26793
imp 26680 26707
imp 1677 26795
imp 755 25613
all 26797
spec 26798 17 3714
spec 26796 1 26799
mp 2011 26800 3714
mp 26634 26801 3714
mp 13789 26794 26802
mp 13955 26803 3714
subst 26680 1 5 26804 3714
mp 26665 3714 26805
intro 26806
gen 26807
mp 26636 26653 26808
intro 26809
dne 26810
intro 26811
intro 26812
intro 26813
gen 26814
gen 26815
gen 26816
gen 26817
gen 26818
gen 26819
gen 26820
mp 829 26619 26821
intro 26822
imp 436 358
imp 235 26824
all 26825
= 9864 5
imp 26827 89
all 26828
imp 26829 89
imp 26830 89
imp 26826 26831
imp 26832 89
imp 26833 89
imp 235 26834
imp 26835 89
imp 26836 89
all 26837
+ 1871 1
= 26839 5
imp 26840 89
all 26841
imp 26842 89
imp 26843 89
imp 361 26844
imp 26845 89
imp 26846 89
imp 235 26847
imp 26848 89
imp 26849 89
all 26850
imp 26851 89
spec 371 113 3714
spec 26852 5 26853
imp 804 273
imp 1472 26855
all 26856
all 26857
imp 26858 89
imp 1525 26859
imp 26860 89
imp 26861 89
all 26862
imp 26863 89
imp 26864 89
all 26865
imp 26866 89
imp 771 722
imp 755 26868
all 26869
all 26870
imp 26871 89
all 26872
imp 16091 358
imp 235 26874
all 26875
imp 804 722
imp 1472 26877
all 26878
all 26879
imp 26880 89
all 26881
imp 26882 89
imp 5086 26883
imp 26876 26884
imp 235 26885
imp 25612 722
imp 583 26887
all 26888
all 26889
imp 26890 89
all 26891
imp 26892 89
imp 11919 26893
imp 361 26894
imp 235 26895
all 26896
= 1135 593
imp 26898 89
all 26899
imp 26900 89
imp 26901 89
imp 590 26902
imp 26903 89
imp 26904 722
imp 583 26905
all 26906
all 26907
imp 26908 89
all 26909
imp 26910 89
imp 13834 26911
imp 361 26912
imp 235 26913
all 26914
all 26915
spec 735 127 3714
spec 26916 112 26917
spec 26897 17 26918
spec 26886 1 26919
mp 235 26920 3714
mp 26826 26921 3714
= 2262 9863
imp 26923 89
all 26924
imp 26925 89
= 1204 1871
imp 26927 89
all 26928
imp 26929 89
imp 26843 5086
imp 26930 26931
spec 11922 7555 11923
spec 26932 1 26933
= 7555 7555
spec 26924 5 3714
refl 7555
law 26937
mp 26935 26936 26938
intro 26939
mp 26926 26934 26940
mp 26830 26941 3714
mp 5076 26922 26942
imp 25612 273
imp 1069 26944
all 26945
all 26946
imp 26947 89
imp 19203 26948
imp 26949 89
imp 26950 89
all 26951
imp 26952 89
imp 26953 89
all 26954
imp 26955 89
= 634 25169
imp 26957 89
all 26958
imp 26959 89
* 1 25169
+ 26961 127
= 5 26962
imp 26963 89
all 26964
imp 26965 89
imp 26966 89
imp 26960 26967
imp 26968 89
= 127 25271
imp 26970 89
all 26971
imp 26972 89
imp 26973 89
imp 25269 26974
imp 26975 89
= 112 25271
imp 26977 89
all 26978
imp 26979 89
imp 26980 89
imp 25269 26981
imp 26982 89
imp 26976 26983
imp 1472 26984
all 26985
all 26986
imp 26987 89
imp 26969 26988
imp 26989 89
imp 26990 89
all 26991
imp 16091 488
imp 235 26993
all 26994
imp 8857 569
imp 235 26996
all 26997
s 16112
= 169 26999
imp 27000 89
all 27001
imp 27002 89
* 1 26999
+ 27004 17
= 5 27005
imp 27006 89
all 27007
imp 27008 89
imp 27009 89
imp 27003 27010
imp 27011 89
= 274 593
imp 27013 89
all 27014
imp 27015 89
imp 27016 89
imp 590 27017
imp 27018 89
imp 27019 607
imp 1069 27020
all 27021
all 27022
imp 27023 89
imp 27012 27024
imp 27025 89
imp 27026 89
all 27027
imp 27028 89
imp 354 27029
imp 26998 27030
imp 565 27031
imp 354 440
imp 235 27033
all 27034
= 5 13948
imp 27036 89
all 27037
imp 27038 89
imp 27039 89
imp 13947 27040
imp 27041 89
= 584 764
imp 27043 89
all 27044
imp 27045 89
imp 27046 89
imp 761 27047
imp 27048 89
= 112 764
imp 27050 89
all 27051
imp 27052 89
imp 27053 89
imp 761 27054
imp 27055 89
imp 27049 27056
imp 583 27057
all 27058
all 27059
imp 27060 89
imp 27042 27061
imp 27062 89
imp 27063 89
all 27064
imp 27065 89
imp 436 27066
imp 27035 27067
imp 432 27068
all 27069
spec 623 1 3714
spec 622 5 27071
spec 27070 112 27072
spec 27032 17 27073
mp 319 27074 3714
mp 26995 27075 3714
= 26839 17
imp 27077 89
all 27078
imp 27079 89
= 113 1871
imp 27081 89
all 27082
imp 27083 89
= 128 15837
imp 27085 89
all 27086
imp 27087 89
+ 15837 1
= 27089 5
imp 27090 89
all 27091
imp 27092 89
imp 27093 707
imp 27088 27094
spec 7818 9863 7819
spec 27095 5 27096
+ 17 274
= 27098 9863
spec 27082 274 3714
spec 4602 274 4603
mp 27099 27100 27101
intro 27102
mp 27084 27097 27103
mp 27080 27104 3714
mp 117 27076 27105
imp 25635 273
imp 1034 27107
all 27108
all 27109
imp 27110 89
imp 4649 27111
imp 27112 89
imp 27113 89
all 27114
imp 27115 89
imp 27116 89
all 27117
imp 27118 89
spec 27117 1 3714
imp 804 26983
imp 1472 27121
all 27122
all 27123
imp 27124 89
imp 26969 27125
imp 27126 89
spec 26951 17 3714
mp 26969 3714 3714
= 274 25544
imp 27130 89
all 27131
imp 27132 89
imp 27133 89
imp 25542 27134
imp 27135 89
= 127 25544
imp 27137 89
all 27138
imp 27139 89
imp 27140 89
imp 25542 27141
imp 27142 89
imp 27136 27143
imp 11087 27144
= 274 764
imp 27146 89
all 27147
imp 27148 89
imp 27149 89
imp 761 27150
imp 27151 89
imp 27049 27152
imp 1034 27153
all 27154
spec 27155 5 3714
spec 27145 1 27156
mp 1472 27157 3714
* 373 795
s 27159
= 7 27160
imp 27161 89
all 27162
imp 27163 89
* 1 27160
+ 27165 5
= 994 27166
imp 27167 89
all 27168
imp 27169 89
imp 27170 89
imp 27164 27171
imp 27172 89
imp 27173 27136
imp 11087 27174
imp 25635 27049
imp 1034 27176
all 27177
spec 27178 5 3714
spec 27175 1 27179
mp 1472 27180 3714
mp 804 27181 3714
mp 26976 27158 27182
intro 27183
intro 27184
gen 27185
gen 27186
mp 27124 27129 27187
intro 27188
mp 27127 27128 27189
intro 27190
mp 26953 27120 27191
intro 27192
intro 27193
mp 26987 3714 3714
intro 27195
intro 27196
mp 26989 3714 27197
intro 27198
dne 27199
mp 26987 27194 27200
intro 27201
intro 27129
intro 27203
mp 26989 3714 27204
intro 27205
dne 27206
mp 26969 27202 27207
intro 27208
mp 26990 27209 3714
mp 27119 3714 27210
intro 27211
gen 27212
mp 26992 27106 27213
intro 27214
dne 27215
mp 26956 3714 27216
intro 27217
gen 27218
mp 26873 26943 27219
intro 27220
dne 27221
intro 27222
mp 26830 3714 3714
intro 27224
intro 27225
mp 26832 3714 27226
intro 27227
dne 27228
mp 26830 27223 27229
intro 27230
mp 26826 3714 3714
intro 27232
intro 27233
mp 26832 3714 27234
intro 27235
dne 27236
mp 26826 27231 27237
intro 27238
mp 26833 3714 3714
intro 27240
intro 27241
mp 26835 3714 27242
intro 27243
dne 27244
mp 26833 27239 27245
intro 27246
mp 235 3714 3714
intro 27248
intro 27249
mp 26835 3714 27250
intro 27251
dne 27252
mp 235 27247 27253
intro 27254
mp 26836 27255 3714
mp 26867 3714 27256
intro 27257
gen 27258
mp 26838 26854 27259
intro 27260
dne 27261
gen 27262
gen 27263
gen 27264
gen 27265
mp 788 26823 27266
intro 27267
= 169 127
imp 27269 89
all 27270
imp 27271 89
imp 771 26983
imp 27272 27273
all 27274
all 27275
imp 27276 89
all 27277
imp 27278 89
imp 354 27279
all 27280
spec 27280 5 3714
mp 6134 27282 6230
intro 27283
= 169 633
imp 27285 89
all 27286
imp 27287 89
imp 27288 27273
all 27289
all 27290
imp 27291 89
all 27292
imp 27293 89
imp 495 27294
imp 27280 27295
all 27296
imp 258 723
all 27298
all 27299
imp 27300 89
all 27301
imp 27302 89
imp 18539 27303
ind 27280
= 0 266
imp 27306 89
all 27307
imp 27308 89
imp 27309 89
imp 264 27310
imp 27311 89
imp 25278 27312
imp 258 27313
all 27314
all 27315
spec 27301 0 3714
mp 27316 27317 26233
intro 27318
intro 27319
mp 27304 27305 27320
mp 354 3714 3714
imp 804 607
imp 11156 27323
all 27324
all 27325
imp 27326 89
all 27327
imp 27328 89
imp 25551 89
all 27330
imp 771 89
all 27332
imp 27333 89
= 795 266
imp 27335 89
all 27336
imp 27337 89
imp 27338 89
imp 264 27339
imp 27340 89
imp 27341 89
all 27342
imp 27343 89
all 27344
spec 410 274 3714
spec 27345 127 27346
spec 27334 5 27347
imp 25612 27056
imp 865 27349
all 27350
all 27351
imp 27352 89
all 27353
imp 27354 89
* 633 274
s 27356
= 169 27357
imp 27358 89
all 27359
imp 27360 89
* 1 27357
+ 27362 17
= 5 27363
imp 27364 89
all 27365
imp 27366 89
imp 27367 89
imp 27361 27368
imp 27369 89
imp 27152 27056
imp 755 27371
all 27372
all 27373
imp 27374 89
imp 27370 27375
imp 27376 89
imp 27377 89
all 27378
= 59 584
imp 27380 89
all 27381
imp 27382 89
imp 16091 27383
imp 235 27384
all 27385
* 635 584
s 27387
= 169 27388
imp 27389 89
all 27390
imp 27391 89
* 1 27388
+ 27393 17
= 5 27394
imp 27395 89
all 27396
imp 27397 89
imp 27398 89
imp 27392 27399
imp 27400 89
= 584 797
imp 27402 89
all 27403
imp 27404 89
imp 27405 89
imp 794 27406
imp 27407 89
= 112 797
imp 27409 89
all 27410
imp 27411 89
imp 27412 89
imp 794 27413
imp 27414 89
imp 27408 27415
imp 1472 27416
all 27417
all 27418
imp 27419 89
imp 27401 27420
imp 27421 89
imp 27422 89
all 27423
imp 27424 89
imp 16091 27425
imp 27386 27426
imp 3133 27427
= 59 591
imp 27429 89
all 27430
imp 27431 89
imp 354 27432
imp 235 27433
all 27434
= 5 26658
imp 27436 89
all 27437
imp 27438 89
imp 27439 89
imp 26657 27440
imp 27441 89
= 591 25605
imp 27443 89
all 27444
imp 27445 89
imp 27446 89
imp 25603 27447
imp 27448 89
= 112 25605
imp 27450 89
all 27451
imp 27452 89
imp 27453 89
imp 25603 27454
imp 27455 89
imp 27449 27456
imp 583 27457
all 27458
all 27459
imp 27460 89
imp 27442 27461
imp 27462 89
imp 27463 89
all 27464
imp 27465 89
imp 8857 27466
imp 27435 27467
imp 6281 27468
all 27469
= 762 593
imp 27471 89
all 27472
imp 27473 89
imp 27474 89
imp 590 27475
imp 27476 89
imp 27477 607
imp 583 27478
all 27479
all 27480
imp 27481 89
imp 579 27482
imp 27483 89
imp 27484 89
all 27485
imp 27486 89
imp 354 27487
imp 572 27488
imp 565 27489
all 27490
all 27491
spec 623 5 3714
spec 27492 112 27493
spec 27470 17 27494
spec 27428 1 27495
mp 432 27496 3714
imp 12960 27383
imp 235 27498
spec 27499 1 3714
mp 235 27500 3714
imp 5076 108
imp 19149 27502
spec 124 112 5407
spec 27503 274 27504
mp 436 27505 3714
mp 9850 27506 3714
mp 8857 27501 27507
intro 27508
intro 27509
gen 27510
mp 443 27497 27511
= 5247 127
imp 27513 89
all 27514
imp 27515 89
imp 13834 108
imp 11874 27517
spec 124 584 5407
spec 27518 112 27519
* 633 591
s 27521
= 7 27522
imp 27523 89
all 27524
imp 27525 89
* 1 27522
+ 27527 5
= 762 27528
imp 27529 89
all 27530
imp 27531 89
imp 27532 89
imp 27526 27533
imp 27534 89
imp 27535 12993
imp 804 13011
all 27537
= 8 994
imp 27539 89
all 27540
imp 27541 89
imp 26646 27542
all 27543
all 27544
spec 628 584 3714
spec 27545 274 27546
spec 27538 17 27547
spec 27536 1 27548
mp 25551 27549 3714
mp 12960 27520 27550
mp 27516 27551 3714
mp 436 27512 27552
imp 25635 27415
imp 2781 27554
all 27555
all 27556
imp 27557 89
all 27558
imp 27559 89
spec 27558 1 3714
= 5 274
imp 27562 89
= 584 26759
imp 27564 89
all 27565
imp 27566 89
imp 27567 89
imp 26758 27568
imp 27569 89
= 127 26759
imp 27571 89
all 27572
imp 27573 89
imp 27574 89
imp 26758 27575
imp 27576 89
imp 27570 27577
imp 5433 27578
= 274 25605
imp 27580 89
all 27581
imp 27582 89
imp 27583 89
imp 25603 27584
imp 27585 89
imp 27449 27586
imp 1069 27587
all 27588
spec 27589 5 3714
spec 27579 1 27590
mp 755 27591 3714
* 373 994
s 27593
= 7 27594
imp 27595 89
all 27596
imp 27597 89
* 1 27594
+ 27599 5
= 1135 27600
imp 27601 89
all 27602
imp 27603 89
imp 27604 89
imp 27598 27605
imp 27606 89
imp 27607 27570
imp 5433 27608
imp 25659 27449
imp 1069 27610
all 27611
spec 27612 5 3714
spec 27609 1 27613
mp 755 27614 3714
mp 25612 27615 3714
mp 27152 27592 27616
intro 27617
spec 25751 274 25752
spec 25758 274 25759
mp 865 27620 3714
mp 18197 27619 27621
mp 27563 27622 3714
mp 755 27618 27623
mp 27056 3714 27624
intro 27625
* 6 762
s 27627
= 169 27628
imp 27629 89
all 27630
imp 27631 89
* 1 27628
+ 27633 17
= 127 27634
imp 27635 89
all 27636
imp 27637 89
imp 27638 89
imp 27632 27639
imp 27640 89
subst 4509 5 274 3714 4511
* 861 795
s 27643
= 7 27644
imp 27645 89
all 27646
imp 27647 89
* 1 27644
+ 27649 5
= 994 27650
imp 27651 89
all 27652
imp 27653 89
imp 27654 89
imp 27648 27655
imp 27656 89
* 1038 762
s 27658
= 7 27659
imp 27660 89
all 27661
imp 27662 89
* 1 27659
+ 27664 5
= 127 27665
imp 27666 89
all 27667
imp 27668 89
imp 27669 89
imp 27663 27670
imp 27671 89
= 634 27644
imp 27673 89
all 27674
imp 27675 89
+ 27649 127
= 994 27677
imp 27678 89
all 27679
imp 27680 89
imp 27681 89
imp 27676 27682
imp 27683 89
* 1038 994
s 27685
= 1002 27686
imp 27687 89
all 27688
imp 27689 89
* 1 27686
+ 27691 274
= 1135 27692
imp 27693 89
all 27694
imp 27695 89
imp 27696 89
imp 27690 27697
imp 27698 89
= 7 27686
imp 27700 89
all 27701
imp 27702 89
+ 27691 5
= 1135 27704
imp 27705 89
all 27706
imp 27707 89
imp 27708 89
imp 27703 27709
imp 27710 89
imp 27711 13083
imp 27699 27712
* 1003 1135
s 27714
= 169 27715
imp 27716 89
all 27717
imp 27718 89
* 1 27715
+ 27720 17
= 1256 27721
imp 27722 89
all 27723
imp 27724 89
imp 27725 89
imp 27719 27726
imp 27727 89
= 7 27715
imp 27729 89
all 27730
imp 27731 89
+ 27720 5
= 1256 27733
imp 27734 89
all 27735
imp 27736 89
imp 27737 89
imp 27732 27738
imp 27739 89
imp 27740 104
imp 27728 27741
all 27742
* 373 1256
s 27744
= 169 27745
imp 27746 89
all 27747
imp 27748 89
* 1 27745
+ 27750 17
= 1219 27751
imp 27752 89
all 27753
imp 27754 89
imp 27755 89
imp 27749 27756
imp 27757 89
= 7 27745
imp 27759 89
all 27760
imp 27761 89
+ 27750 5
= 1219 27763
imp 27764 89
all 27765
imp 27766 89
imp 27767 89
imp 27762 27768
imp 27769 89
imp 27770 104
imp 27758 27771
all 27772
all 27773
= 1248 534
imp 27775 89
all 27776
imp 27777 89
imp 27778 89
imp 532 27779
imp 27780 89
= 1248 689
imp 27782 89
all 27783
imp 27784 89
imp 27785 89
imp 688 27786
imp 27787 89
imp 27788 104
imp 27781 27789
all 27790
all 27791
all 27792
spec 702 795 3714
spec 27793 762 27794
spec 27774 274 27795
spec 27743 112 27796
spec 27713 1 27797
mp 27684 27798 3714
mp 27657 27799 3714
subst 27672 112 1 27800 3714
intro 27801
* 6 994
s 27803
= 169 27804
imp 27805 89
all 27806
imp 27807 89
* 1 27804
+ 27809 17
= 1135 27810
imp 27811 89
all 27812
imp 27813 89
imp 27814 89
imp 27808 27815
imp 27816 89
subst 5561 274 5 27642 5563
subst 27817 5 274 27818 3714
mp 27657 27802 27819
subst 27641 274 5 27642 27820
mp 27056 3714 27821
intro 27822
mp 27563 27626 27823
intro 27824
dne 27825
intro 27826
intro 27827
gen 27828
gen 27829
mp 27352 27561 27830
intro 27831
intro 27832
mp 27374 3714 3714
intro 27834
intro 27835
mp 27376 3714 27836
intro 27837
dne 27838
mp 27374 27833 27839
intro 27840
mp 27370 3714 3714
intro 27842
intro 27843
mp 27376 3714 27844
intro 27845
dne 27846
mp 27370 27841 27847
intro 27848
mp 27377 27849 3714
mp 27560 3714 27850
intro 27851
gen 27852
mp 27379 27553 27853
intro 27854
dne 27855
mp 27355 3714 27856
intro 27857
gen 27858
mp 27331 27348 27859
intro 27860
dne 27861
mp 27329 3714 27862
intro 27863
gen 27864
mp 27278 27322 27865
intro 27866
dne 27867
intro 27868
mp 495 5411 3714
mp 354 27869 27870
intro 27871
intro 27872
gen 27873
mp 27297 27321 27874
mp 27281 27284 27875
intro 27876
intro 27877
intro 27878
gen 27879
gen 27880
gen 27881
gen 27882
mp 736 27268 27883
intro 27884
+ 542 5
= 27886 274
imp 27887 89
all 27888
imp 27889 89
imp 27890 89
imp 688 27891
imp 27892 89
+ 542 17
= 27894 274
imp 27895 89
all 27896
imp 27897 89
imp 27898 89
imp 532 27899
imp 27900 89
= 737 27357
imp 27902 89
all 27903
imp 27904 89
* 27357 1
+ 27906 112
= 27907 584
imp 27908 89
all 27909
imp 27910 89
imp 27911 89
imp 27905 27912
imp 27913 89
= 7 27357
imp 27915 89
all 27916
imp 27917 89
+ 27906 5
= 27919 584
imp 27920 89
all 27921
imp 27922 89
imp 27923 89
imp 27918 27924
imp 27925 89
imp 27926 5851
imp 27914 27927
* 27388 1
+ 27929 17
= 27930 591
imp 27931 89
all 27932
imp 27933 89
imp 27934 89
imp 27392 27935
imp 27936 89
= 7 27388
imp 27938 89
all 27939
imp 27940 89
+ 27929 5
= 27942 591
imp 27943 89
all 27944
imp 27945 89
imp 27946 89
imp 27941 27947
imp 27948 89
imp 27949 104
imp 27937 27950
all 27951
= 659 762
imp 27953 89
all 27954
imp 27955 89
imp 27956 89
imp 658 27957
imp 27958 89
= 379 762
imp 27960 89
all 27961
imp 27962 89
imp 27963 89
imp 377 27964
imp 27965 89
imp 27966 104
imp 27959 27967
all 27968
all 27969
spec 678 127 3714
spec 27970 259 27971
spec 27952 5 27972
spec 27928 1 27973
+ 27362 5
= 584 27975
imp 27976 89
all 27977
imp 27978 89
imp 27979 89
imp 27918 27980
imp 27981 89
imp 27982 27926
* 586 1
+ 27984 5
= 27985 591
imp 27986 89
all 27987
imp 27988 89
imp 27989 89
imp 590 27990
imp 27991 89
imp 600 27992
all 27993
= 762 266
imp 27995 89
all 27996
imp 27997 89
imp 27998 89
imp 264 27999
imp 28000 89
= 393 762
imp 28002 89
all 28003
imp 28004 89
imp 28005 89
imp 264 28006
imp 28007 89
imp 28001 28008
all 28009
all 28010
spec 683 127 3714
spec 28011 112 28012
spec 27994 17 28013
spec 27983 5 28014
mp 541 28015 3714
mp 27901 27974 28016
spec 27983 1 28014
mp 696 28018 3714
mp 27893 28017 28019
intro 28020
intro 28021
gen 28022
gen 28023
gen 28024
gen 28025
gen 28026
mp 703 27885 28027
intro 28028
mp 264 3714 3714
intro 28030
intro 28031
mp 272 3714 28032
intro 28033
dne 28034
mp 264 3714 28035
mp 270 3714 3714
intro 28037
intro 28038
mp 272 3714 28039
intro 28040
dne 28041
spec 27896 1 3714
* 500 5
+ 28044 17
= 28045 1
subst 9765 127 266 3714 9767
= 28045 42
= 542 533
spec 66 260 3714
spec 28049 1 28050
refl 393
law 28052
subst 28048 392 265 28051 28053
subst 28046 266 127 28047 28054
mp 394 28043 28055
intro 28056
mp 27898 3714 28057
intro 28058
gen 28059
mp 269 28042 28060
intro 28061
dne 28062
mp 397 28036 28063
intro 28064
intro 28065
gen 28066
gen 28067
gen 28068
gen 28069
mp 684 28029 28070
intro 28071
imp 645 89
all 28073
+ 640 17
= 641 28075
= 8112 4601
imp 28077 20676
spec 24270 17 24271
spec 28078 640 28079
+ 13652 127
= 28081 1
+ 21143 112
+ 13652 112
= 28083 28084
imp 354 5851
imp 121 28086
spec 214 5 3714
spec 28087 1 28088
= 737 635
imp 28090 89
all 28091
imp 28092 89
+ 1476 112
= 28094 584
+ 21143 127
= 28096 584
imp 28097 204
imp 28095 28098
imp 19672 28099
+ 1073 127
= 28101 591
+ 22033 274
= 28103 591
imp 28104 204
imp 28102 28105
imp 19770 28106
all 28107
= 2256 1003
imp 28109 89
all 28110
imp 28111 89
+ 1039 274
= 28113 762
+ 21882 17
= 28115 762
imp 28116 204
imp 28114 28117
imp 28112 28118
all 28119
all 28120
+ 1004 112
= 28122 795
* 1003 1
+ 28124 17
= 28125 795
imp 28126 204
imp 28123 28127
imp 9086 28128
all 28129
all 28130
all 28131
= 641 994
= 644 994
imp 28134 204
imp 28133 28135
imp 639 28136
all 28137
all 28138
all 28139
all 28140
spec 653 274 3714
spec 28141 127 28142
spec 28132 17 28143
spec 28121 112 28144
spec 28108 1 28145
spec 28100 5 28146
mp 28093 28147 3714
mp 645 28148 3714
mp 642 28149 3714
mp 108 28089 28150
= 28081 584
= 28083 584
imp 28153 354
imp 28152 28154
imp 10679 28155
+ 1073 274
= 28157 591
+ 22033 127
= 28159 591
imp 28160 204
imp 28158 28161
imp 10761 28162
all 28163
+ 1039 584
= 28165 762
imp 28166 28117
imp 19935 28167
all 28168
all 28169
spec 28132 112 28143
spec 28170 17 28171
spec 28164 5 28172
spec 28156 1 28173
mp 639 28174 3714
mp 642 28175 3714
mp 645 28176 3714
mp 204 28151 28177
subst 4509 5 1 28178 4511
subst 4292 1 5 28179 4312
refl 28075
law 28181
subst 28085 5 1 28180 28182
= 1 28094
refl 644
law 28185
subst 28184 644 274 3714 28186
subst 14258 644 28075 28183 28187
subst 28082 274 28075 28188 3714
mp 28076 28080 28189
mp 13566 3714 28190
intro 28191
gen 28192
mp 28074 3714 28193
intro 28194
dne 28195
mp 37 3714 28196
intro 28197
gen 28198
mp 662 3714 28199
intro 28200
dne 28201
intro 28202
mp 670 3714 3714
intro 28204
intro 28205
mp 672 3714 28206
intro 28207
dne 28208
mp 670 28203 28209
intro 28210
mp 377 3714 3714
intro 28212
intro 28213
mp 672 3714 28214
intro 28215
dne 28216
mp 377 28211 28217
intro 28218
mp 673 28219 3714
intro 28220
mp 663 3714 3714
intro 28222
intro 28223
mp 665 3714 28224
intro 28225
dne 28226
mp 663 28221 28227
intro 28228
mp 658 3714 3714
intro 28230
intro 28231
mp 665 3714 28232
intro 28233
dne 28234
mp 658 28229 28235
intro 28236
mp 666 28237 3714
intro 28238
intro 28239
gen 28240
gen 28241
gen 28242
gen 28243
mp 679 28072 28244
intro 28245
s 28081
+ 28247 1
= 28248 28081
imp 28249 89
all 28250
imp 28251 89
spec 181 641 3714
+ 28094 1
= 28254 28081
imp 28255 89
all 28256
imp 28257 89
= 28248 28094
imp 28259 89
all 28260
imp 28261 89
+ 13993 274
s 28263
+ 28264 1
+ 8156 127
= 28265 28266
imp 28267 89
all 28268
imp 28269 89
+ 28266 1
= 28271 5
imp 28272 89
all 28273
imp 28274 89
= 28265 5
imp 28276 89
all 28277
imp 28278 89
imp 28275 28279
imp 28270 28280
* 1038 127
+ 28282 584
s 28283
+ 28284 1
= 28285 17
imp 28286 89
all 28287
imp 28288 89
= 28285 5
imp 28290 89
all 28291
imp 28292 89
imp 108 28293
imp 28289 28294
all 28295
s 641
spec 125 28297 3714
spec 28296 644 28298
spec 28281 641 28299
+ 13652 635
+ 28301 1
= 28302 28094
imp 28303 89
all 28304
imp 28305 89
= 28248 28301
imp 28307 89
all 28308
imp 28309 89
+ 13993 861
= 28265 28311
imp 28312 89
all 28313
imp 28314 89
+ 28311 1
= 28316 5
imp 28317 89
all 28318
imp 28319 89
imp 28320 28279
imp 28315 28321
+ 640 633
spec 28296 28323 28298
spec 28322 644 28324
+ 13652 633
+ 28326 1
= 28327 28301
imp 28328 89
all 28329
imp 28330 89
= 28248 28326
imp 28332 89
all 28333
imp 28334 89
+ 13993 635
= 28265 28336
imp 28337 89
all 28338
imp 28339 89
+ 28336 1
= 28341 5
imp 28342 89
all 28343
imp 28344 89
imp 28345 28279
imp 28340 28346
+ 640 373
spec 28296 28348 28298
spec 28347 28323 28349
= 28297 28348
= 28247 1
imp 28352 28279
spec 110 28297 3714
spec 28353 28348 28354
= 1 28326
addS 640 112
law 28357
refl 28348
law 28359
subst 28356 28348 28297 28358 28360
mp 28351 28355 28361
mp 28335 28350 28362
+ 13652 1
= 28364 13652
imp 28365 89
all 28366
imp 28367 89
+ 13993 1
= 28369 13993
imp 28370 89
all 28371
imp 28372 89
+ 13993 5
= 28341 28374
imp 28375 89
all 28376
imp 28377 89
imp 16086 28378
imp 28373 28379
+ 28282 1
= 28381 28282
imp 28382 89
all 28383
imp 28384 89
+ 28282 17
+ 28386 1
+ 28282 5
= 28387 28388
imp 28389 89
all 28390
imp 28391 89
imp 108 28392
imp 28385 28393
all 28394
+ 25923 1
= 28396 112
imp 28397 89
all 28398
imp 28399 89
+ 25923 17
+ 28401 1
= 28402 135
imp 28403 89
all 28404
imp 28405 89
imp 108 28406
imp 28400 28407
all 28408
all 28409
spec 144 640 3714
spec 28410 640 28411
spec 28395 373 28412
spec 28380 633 28413
spec 92 640 3714
mp 28368 28414 28415
mp 639 28416 3714
mp 28331 28363 28417
mp 28310 28325 28418
+ 1476 1
= 28420 28094
imp 28421 89
all 28422
imp 28423 89
= 28302 1476
imp 28425 89
all 28426
imp 28427 89
= 28316 8156
imp 28429 89
all 28430
imp 28431 89
= 8157 5
imp 28433 89
all 28434
imp 28435 89
imp 28436 28320
imp 28432 28437
+ 28282 1038
+ 28439 1
= 28440 17
imp 28441 89
all 28442
imp 28443 89
= 28440 5
imp 28445 89
all 28446
imp 28447 89
imp 108 28448
imp 28444 28449
all 28450
spec 125 28323 3714
spec 28451 643 28452
spec 28438 644 28453
* 635 168
+ 28455 1
= 28456 1476
imp 28457 89
all 28458
imp 28459 89
= 28302 28455
imp 28461 89
all 28462
imp 28463 89
* 861 373
= 28316 28465
imp 28466 89
all 28467
imp 28468 89
+ 28465 1
= 28470 5
imp 28471 89
all 28472
imp 28473 89
imp 28474 28320
imp 28469 28475
* 633 6
spec 28451 28477 28452
spec 28476 643 28478
= 28323 28477
= 28301 1
imp 28481 28320
spec 110 28323 3714
spec 28482 28477 28483
= 1 28455
mulS 633 5
law 28486
refl 28477
law 28488
subst 28485 28477 28323 28487 28489
mp 28480 28484 28490
mp 28464 28479 28491
= 28470 1073
imp 28493 89
all 28494
imp 28495 89
imp 5560 28496
imp 13992 28497
= 1197 1038
imp 28499 89
all 28500
imp 28501 89
= 8166 1039
imp 28503 89
all 28504
imp 28505 89
imp 108 28506
imp 28502 28507
all 28508
* 1003 17
+ 28510 1
= 28511 148
imp 28512 89
all 28513
imp 28514 89
imp 108 28515
imp 11017 28516
all 28517
all 28518
spec 157 633 3714
spec 28519 633 28520
spec 28509 6 28521
spec 28498 1 28522
mp 13988 28523 14026
mp 186 28524 3714
mp 28460 28492 28525
mp 28428 28454 28526
= 644 644
spec 28422 17 3714
mp 28528 28529 28186
intro 28530
mp 28424 28527 28531
mp 28306 28419 28532
mp 28262 28300 28533
= 644 641
= 28094 1
imp 28536 28275
spec 110 644 3714
spec 28537 641 28538
= 1 28081
refl 641
law 28541
subst 28540 641 274 3714 28542
subst 28536 274 641 28543 3714
mp 28535 28539 28544
mp 28258 28534 28545
mp 28252 28253 28546
intro 28547
mp 186 28548 24800
intro 28549
dne 28550
intro 28551
intro 28552
intro 28553
gen 28554
gen 28555
gen 28556
gen 28557
gen 28558
gen 28559
mp 654 28246 28560
intro 28561
imp 4292 89
spec 210 1 3714
spec 209 5 28564
mp 204 28565 18345
subst 4292 1 5 3714 4312
mp 104 11731 28567
mp 108 3714 28568
intro 28569
mp 28563 28566 28570
intro 28571
gen 28572
gen 28573
mp 632 28562 28574
intro 28575
+ 5 265
= 28577 127
spec 19147 265 3714
* 5 500
+ 17 28580
= 28581 1
spec 6060 265 6061
subst 28582 266 127 28047 28583
mp 28578 28579 28584
intro 28585
mp 19149 3714 28586
intro 28587
gen 28588
mp 269 28042 28589
intro 28590
dne 28591
intro 28592
gen 28593
gen 28594
gen 28595
gen 28596
mp 629 28576 28597
intro 28598
* 6 274
s 28600
* 28601 1
* 27357 17
s 28603
= 28602 28604
imp 28605 89
all 28606
imp 28607 89
imp 5717 28608
all 28609
imp 28610 89
all 28611
imp 204 440
imp 235 28613
all 28614
* 6 584
s 28616
* 28617 1
* 25538 17
s 28619
= 28618 28620
imp 28621 89
all 28622
imp 28623 89
imp 495 28624
all 28625
imp 28626 89
all 28627
imp 28628 89
imp 28615 28629
imp 432 28630
spec 514 17 3714
spec 28631 5 28632
mp 565 28633 3714
mp 572 28634 3714
+ 27362 112
= 5 28636
imp 28637 89
all 28638
imp 28639 89
imp 28640 89
imp 27905 28641
imp 28642 89
imp 771 27056
imp 755 28644
all 28645
all 28646
imp 28647 89
imp 28643 28648
imp 28649 89
imp 28650 89
all 28651
imp 28652 89
s 28044
* 499 274
+ 28655 17
* 28654 28656
+ 274 28657
= 28658 534
imp 28659 89
all 28660
imp 28661 89
imp 28662 89
imp 532 28663
imp 28664 89
* 27388 112
s 28666
* 27387 591
+ 28668 127
* 28667 28669
+ 591 28670
= 28671 593
imp 28672 89
all 28673
imp 28674 89
imp 28675 89
imp 590 28676
imp 28677 89
imp 600 28678
imp 583 28679
all 28680
all 28681
imp 28682 89
imp 28665 28683
imp 28684 89
s 392
* 259 127
+ 28687 5
* 28686 28688
+ 127 28689
spec 28651 28690 3714
= 25 499
imp 28692 89
all 28693
imp 28694 89
imp 121 25757
spec 175 5 3714
spec 28696 259 28697
= 128 499
imp 28699 89
all 28700
imp 28701 89
imp 5076 121
imp 9840 28703
spec 8366 112 8367
spec 28704 259 28705
mp 9836 28706 3714
= 18758 499
imp 28708 89
all 28709
imp 28710 89
= 2262 18795
imp 28712 89
all 28713
imp 28714 89
imp 18804 5076
imp 28715 28716
spec 5089 6037 5090
spec 28717 259 28718
= 112 6037
imp 13083 5076
spec 110 112 3714
spec 28721 6037 28722
= 1 6113
spec 56 112 3714
refl 6037
law 28726
subst 28724 6037 112 28725 28727
mp 28720 28723 28728
mp 18757 28719 28729
= 18796 640
imp 28731 89
all 28732
imp 28733 89
imp 5076 28734
imp 21006 28735
= 231 635
imp 28737 89
all 28738
imp 28739 89
= 18821 1476
imp 28741 89
all 28742
imp 28743 89
imp 108 28744
imp 28740 28745
all 28746
spec 18829 168 18830
spec 28747 112 28748
spec 28736 112 28749
mp 21002 28750 21015
spec 92 112 3714
mp 20126 28751 28752
mp 28711 28730 28753
mp 28702 28707 28754
mp 28695 28698 28755
mp 532 3714 28756
* 1 28688
+ 28758 127
* 28759 260
+ 28760 5
= 28690 28761
spec 28660 28759 3714
s 542
* 28764 28656
+ 274 28765
* 1 28656
+ 28767 274
* 28768 500
+ 28769 17
= 28766 28770
s 27906
* 27356 584
+ 28773 5
* 28772 28774
+ 584 28775
* 1 28774
+ 28777 584
* 28778 27357
+ 28779 5
= 28776 28780
all 28781
s 27929
* 27387 17
+ 28784 5
* 28783 28785
+ 17 28786
* 1 28785
+ 28788 17
* 28789 27388
+ 28790 5
= 28787 28791
all 28792
all 28793
spec 527 259 3714
spec 28794 127 28795
spec 28782 5 28796
spec 28771 1 28797
mp 28762 28763 28798
intro 28799
mp 28662 28757 28800
intro 28801
mp 28665 3714 28802
= 27984 28670
imp 28804 89
all 28805
imp 28806 89
* 26621 1
= 28808 5
imp 28809 89
all 28810
imp 28811 89
= 12618 26658
imp 28813 89
all 28814
imp 28815 89
imp 28816 89
imp 26657 28817
imp 28818 89
imp 28812 28819
imp 26665 28820
+ 28773 112
* 28604 28822
= 169 26667
imp 28824 89
all 28825
imp 28826 89
+ 26672 17
= 795 28828
imp 28829 89
all 28830
imp 28831 89
imp 28832 89
imp 28827 28833
imp 28834 89
* 26667 1
= 28836 5
imp 28837 89
all 28838
imp 28839 89
+ 795 5
= 28841 28828
imp 28842 89
all 28843
imp 28844 89
imp 28845 89
imp 28827 28846
imp 28847 89
imp 28840 28848
imp 28835 28849
all 28850
= 169 27160
imp 28852 89
all 28853
imp 28854 89
+ 27165 17
= 994 28856
imp 28857 89
all 28858
imp 28859 89
imp 28860 89
imp 28855 28861
imp 28862 89
* 27160 1
= 28864 5
imp 28865 89
all 28866
imp 28867 89
+ 994 5
= 28869 28856
imp 28870 89
all 28871
imp 28872 89
imp 28873 89
imp 28855 28874
imp 28875 89
imp 28868 28876
imp 28863 28877
all 28878
all 28879
= 1135 534
imp 28881 89
all 28882
imp 28883 89
imp 28884 89
imp 532 28885
imp 28886 89
+ 1135 5
= 28888 534
imp 28889 89
all 28890
imp 28891 89
imp 28892 89
imp 532 28893
imp 28894 89
imp 546 28895
imp 28887 28896
all 28897
all 28898
all 28899
spec 560 584 3714
spec 28900 274 28901
spec 28880 5 28902
spec 28851 1 28903
spec 28821 28823 28904
mp 600 28905 3714
= 27984 28667
imp 28907 89
all 28908
imp 28909 89
* 861 591
s 28911
* 28912 127
s 28913
= 28808 28914
imp 28915 89
all 28916
imp 28917 89
* 28914 5
= 28808 28919
imp 28920 89
all 28921
imp 28922 89
imp 28918 28923
= 28836 17
imp 28925 89
all 28926
imp 28927 89
= 28836 69
imp 28929 89
all 28930
imp 28931 89
imp 28928 28932
all 28933
spec 339 28601 3714
spec 28934 28604 28935
spec 28924 28822 28936
* 6 591
s 28938
* 28939 1
= 28940 28914
imp 28941 89
all 28942
imp 28943 89
imp 5373 28944
spec 28945 5 3714
mp 583 28946 3714
mp 28910 28937 28947
mp 28807 28906 28948
intro 28949
intro 28950
gen 28951
gen 28952
mp 28682 28803 28953
intro 28954
mp 28685 28691 28955
intro 28956
mp 28653 3714 28957
intro 28958
gen 28959
mp 28612 28635 28960
intro 28961
dne 28962
intro 28963
intro 28964
intro 28965
gen 28966
gen 28967
gen 28968
gen 28969
mp 624 28599 28970
intro 28971
mp 532 3714 3714
intro 28973
intro 28974
mp 540 3714 28975
intro 28976
dne 28977
mp 532 3714 28978
mp 538 3714 3714
intro 28980
intro 28981
mp 540 3714 28982
intro 28983
dne 28984
+ 584 17
= 28986 28636
imp 28987 89
all 28988
imp 28989 89
= 27906 17
imp 28991 89
all 28992
+ 27393 127
= 1567 28994
imp 28995 89
all 28996
imp 28997 89
* 8 27357
+ 28999 112
= 28986 29000
spec 28996 8 3714
* 18 27388
+ 29003 127
= 4601 29004
* 5 27357
+ 29006 112
subst 24034 584 29007 3714 24143
* 17 27388
+ 29009 127
+ 29010 1
= 29011 29004
* 27388 5
= 1 29013
refl 27906
law 29015
subst 29014 27906 17 3714 29016
subst 10155 17 27906 29017 10533
+ 29010 29013
= 29019 1
* 1 22272
+ 275 112
+ 22273 29022
+ 5 29023
+ 4406 29024
+ 29021 29025
+ 1 29026
= 1 29004
= 29004 1
+ 22273 275
+ 5 29030
+ 4406 29031
+ 29021 29032
+ 1 29033
+ 29034 112
+ 22292 13084
+ 17 29036
+ 2406 29037
+ 23436 29038
+ 5 29039
+ 29040 127
= 29041 1
+ 29033 112
+ 1 29043
+ 29039 127
+ 5 29045
= 29046 8
= 29045 1
+ 29032 112
+ 29021 29049
+ 29038 127
+ 23436 29051
+ 23436 1
= 29052 29053
= 29051 1
+ 29031 112
+ 4406 29056
+ 29037 127
+ 2406 29058
+ 2406 1
= 29059 29060
= 29058 1
+ 29030 112
+ 5 29063
+ 29036 127
+ 17 29065
= 29066 25
+ 29036 1
+ 13084 1
+ 22292 29069
= 29068 29070
+ 22421 5
+ 29072 1
+ 22421 8
= 29073 29074
all 29075
spec 23 22273 3714
spec 29076 275 29077
spec 29071 112 29078
refl 29064
law 29080
subst 29067 29063 29023 29079 29081
+ 29037 1
+ 17 29068
= 29083 29084
spec 15893 29030 15894
spec 29085 112 29086
subst 29062 29064 29024 29082 29087
refl 29057
law 29089
subst 29061 29056 29024 29088 29090
+ 29038 1
+ 2406 29083
= 29092 29093
+ 16219 5
+ 29095 1
+ 16219 8
= 29096 29097
all 29098
spec 23 4406 3714
spec 29099 29031 29100
spec 29094 112 29101
subst 29055 29057 29025 29091 29102
refl 29050
law 29104
subst 29054 29049 29025 29103 29105
+ 29039 1
+ 23436 29092
= 29107 29108
+ 23443 5
+ 29110 1
+ 23443 8
= 29111 29112
all 29113
spec 23 29021 3714
spec 29114 29032 29115
spec 29109 112 29116
subst 29048 29050 29026 29106 29117
refl 29044
law 29119
subst 29047 29043 29026 29118 29120
+ 29040 1
+ 5 29107
= 29122 29123
spec 22 29033 15746
spec 29124 112 29125
subst 29042 29044 29027 29121 29126
= 29004 8112
= 29003 1
+ 22272 274
+ 51 29130
* 13 29131
+ 22265 584
+ 51 29133
* 14095 29134
= 29135 1
+ 29021 4406
+ 1 29137
+ 29138 29031
+ 23436 2406
+ 5 29140
+ 29141 29037
= 29142 1
+ 29137 29031
+ 1 29144
+ 29140 29037
+ 5 29146
= 29147 8
+ 29140 1
+ 23436 29060
= 29149 29150
spec 29114 4406 29115
spec 29151 29031 29152
refl 29145
law 29154
subst 29148 29144 29033 29153 29155
+ 29141 1
+ 5 29149
= 29157 29158
spec 22 29137 15746
spec 29159 29031 29160
subst 29143 29145 29034 29156 29161
* 1 29131
* 5 29131
+ 29163 29164
* 5 29134
* 17 29134
+ 29166 29167
= 29168 1
+ 29138 29164
+ 29141 29167
= 29171 29157
= 29167 1
* 5 29130
+ 2844 29174
* 17 29133
+ 15644 29176
= 29177 1
+ 5 29174
+ 17 29176
= 29180 25
+ 22265 1
* 17 29182
+ 22292 70
= 29183 29184
spec 15920 22272 15921
spec 29185 274 29186
refl 29179
law 29188
subst 29181 29174 29030 29187 29189
+ 1 29176
= 29177 29191
refl 29175
law 29193
subst 29192 2844 5 7244 29194
subst 29178 29179 29031 29190 29195
spec 15919 29130 15922
subst 29173 29175 29031 29196 29197
refl 29170
law 29199
subst 29172 29164 29031 29198 29200
+ 1 29167
= 29168 29202
= 29166 1
* 1 29130
+ 52 29205
* 5 29133
+ 2844 29207
= 29208 1
+ 1 29205
+ 5 29207
= 29211 8
* 5 29182
+ 23436 59
= 29213 29214
spec 73 22272 15200
spec 29215 274 29216
refl 29210
law 29218
subst 29212 29205 29137 29217 29219
+ 1 29207
= 29208 29221
refl 29206
law 29223
subst 29222 52 1 15193 29224
subst 29209 29210 29138 29220 29225
spec 15199 29130 15201
subst 29204 29206 29138 29226 29227
refl 29165
law 29229
subst 29203 29163 29138 29228 29230
subst 29169 29170 29139 29201 29231
* 14095 1
+ 59 70
= 29233 29234
spec 79 5 15706
spec 29235 29131 29236
subst 29136 29165 29139 29232 29237
subst 29136 29139 29034 29162 29238
* 13 27357
* 14095 27388
= 29241 29233
= 27388 1
+ 29130 51
+ 29133 51
= 29245 1
+ 22272 12893
+ 22265 231
+ 51 29182
= 29248 29249
+ 22294 8
+ 22294 1
+ 5 29252
= 29251 29253
all 29254
spec 34 22272 3714
spec 29255 51 29256
spec 29250 274 29257
+ 22272 7545
+ 22265 2593
= 29260 29182
refl 29259
law 29262
subst 29261 7545 12893 12898 29263
+ 29133 1
+ 22265 1204
= 29265 29266
+ 22294 5
+ 29268 1
= 29269 29251
all 29270
spec 23 22272 3714
spec 29271 274 29272
spec 29267 51 29273
subst 29246 29259 29247 29264 29274
subst 29246 29247 29131 29258 29275
s 29130
= 1 29245
+ 29130 0
s 29279
+ 29133 0
s 29281
= 29282 193
add0 29130
law 29284
refl 29280
law 29286
subst 29283 29279 29130 29285 29287
addS 29130 0
law 29289
subst 29246 29280 29277 29288 29290
refl 29244
law 29292
subst 29278 29244 29277 29291 29293
= 27388 193
= 27387 1
* 7531 274
* 12893 584
= 29298 1
+ 274 22272
spec 12896 22272 12897
+ 18795 22272
+ 18119 22265
+ 1 22265
= 29303 29304
spec 56 274 3714
refl 29302
law 29307
subst 29305 18795 274 29306 29308
= 23392 23394
spec 4055 127 4056
spec 29310 274 29311
subst 29299 29302 29300 29309 29312
subst 29299 29300 29130 29301 29313
= 27387 7310
= 635 1
= 1 7545
= 7545 1
= 7155 193
add0 127
law 29320
refl 8119
law 29322
subst 29319 8118 127 29321 29323
addS 127 0
law 29325
subst 29318 8119 633 29324 29326
refl 7543
law 29328
subst 29317 7543 633 29327 29329
subst 29316 7543 7531 7548 29330
refl 27356
law 29332
subst 29315 633 7531 29331 29333
subst 29296 29297 29130 29314 29334
refl 27357
law 29336
subst 29295 27356 29130 29335 29337
subst 29243 29277 29244 29294 29338
subst 29243 29244 29131 29276 29339
refl 29240
law 29341
subst 29242 27357 29131 29340 29342
= 29003 27393
spec 6060 1 6061
refl 28999
law 29346
subst 29344 8 13 29345 29347
subst 29129 29240 29132 29343 29348
subst 29129 29132 29034 29239 29349
refl 29000
law 29351
subst 29128 28999 29034 29350 29352
subst 29029 29035 29027 29127 29353
subst 29028 29000 29027 29354 29352
+ 29024 29138
+ 13084 127
+ 22292 29357
+ 17 29358
+ 29359 29141
= 29360 1
+ 4406 29023
+ 29021 29362
+ 1 29363
+ 5 29364
+ 2406 29358
+ 23436 29366
+ 5 29367
+ 17 29368
= 29369 1
+ 5 29363
+ 1 29371
+ 17 29367
+ 5 29373
= 29374 8
= 29373 1
+ 5 29362
+ 29021 29377
+ 17 29366
+ 23436 29379
= 29380 29053
+ 17 29060
+ 2406 25
= 29382 29383
+ 5 113
= 15891 29385
all 29386
spec 34 5 3714
spec 29387 4406 29388
spec 29384 29023 29389
refl 29378
law 29391
subst 29381 29377 29025 29390 29392
+ 17 29053
+ 23436 25
= 29394 29395
spec 29387 29021 29388
spec 29396 29362 29397
subst 29376 29378 29026 29393 29398
refl 29372
law 29400
subst 29375 29371 29026 29399 29401
spec 29387 1 29388
spec 32 29363 29403
subst 29370 29372 29027 29402 29404
+ 29023 29138
+ 5 29406
+ 29358 29141
+ 17 29408
= 29409 25
= 29408 1
+ 4406 29022
+ 29021 29412
+ 1 29413
+ 22273 29414
+ 2406 29357
+ 23436 29416
+ 5 29417
+ 22292 29418
= 29419 1
+ 22273 29413
+ 1 29421
+ 22292 29417
+ 5 29423
= 29424 8
= 29423 1
+ 22273 29412
+ 29021 29427
+ 22292 29416
+ 23436 29429
= 29430 29053
+ 22292 29060
+ 22292 1
+ 2406 29433
= 29432 29434
+ 22421 1
+ 5 29436
= 29074 29437
all 29438
spec 34 22273 3714
spec 29439 4406 29440
spec 29435 29022 29441
refl 29428
law 29443
subst 29431 29427 29362 29442 29444
+ 22292 29053
+ 23436 29433
= 29446 29447
spec 29439 29021 29440
spec 29448 29412 29449
subst 29426 29428 29363 29445 29450
refl 29422
law 29452
subst 29425 29421 29363 29451 29453
+ 22292 8
+ 5 29433
= 29455 29456
spec 29439 1 29440
spec 29457 29413 29458
subst 29420 29422 29364 29454 29459
+ 29022 29138
+ 22273 29461
+ 29357 29141
+ 22292 29463
= 29464 29433
= 29463 1
+ 4406 112
+ 29021 29467
+ 1 29468
+ 275 29469
+ 2406 127
+ 23436 29471
+ 5 29472
+ 13084 29473
= 29474 1
+ 275 29468
+ 1 29476
+ 13084 29472
+ 5 29478
= 29479 8
= 29478 1
+ 275 29467
+ 29021 29482
+ 13084 29471
+ 23436 29484
= 29485 29053
+ 13084 29060
+ 2406 29069
= 29487 29488
+ 13165 8
+ 5 21808
= 29490 29491
all 29492
spec 34 275 3714
spec 29493 4406 29494
spec 29489 112 29495
refl 29483
law 29497
subst 29486 29482 29412 29496 29498
+ 13084 29053
+ 23436 29069
= 29500 29501
spec 29493 29021 29494
spec 29502 29467 29503
subst 29481 29483 29413 29499 29504
refl 29477
law 29506
subst 29480 29476 29413 29505 29507
+ 13084 8
+ 5 29069
= 29509 29510
spec 29493 1 29494
spec 29511 29468 29512
subst 29475 29477 29414 29508 29513
+ 112 29138
+ 275 29515
+ 127 29141
+ 13084 29517
= 29518 29069
= 29517 1
+ 112 29137
+ 1 29521
+ 127 29140
+ 5 29523
= 29524 8
= 29523 1
+ 112 4406
+ 29021 29527
+ 127 2406
+ 23436 29529
= 29530 29053
spec 8113 4406 8114
refl 29528
law 29533
subst 29531 29527 29467 29532 29534
+ 127 29053
+ 23436 128
= 29536 29537
+ 274 8
+ 5 2262
= 29539 29540
all 29541
spec 34 112 3714
spec 29542 29021 29543
spec 29538 4406 29544
subst 29526 29528 29468 29535 29545
refl 29522
law 29547
subst 29525 29521 29468 29546 29548
spec 29542 1 29543
spec 7538 29137 29550
subst 29520 29522 29469 29549 29551
refl 29516
law 29553
subst 29519 29515 29469 29552 29554
+ 29357 1
+ 13084 128
= 29556 29557
+ 13165 5
+ 29559 1
= 29560 29490
all 29561
spec 23 275 3714
spec 29562 112 29563
spec 29558 29138 29564
subst 29466 29516 29470 29555 29565
subst 29466 29470 29414 29514 29566
refl 29462
law 29568
subst 29465 29461 29414 29567 29569
+ 29358 1
+ 22292 29556
= 29571 29572
spec 29076 29022 29077
spec 29573 29138 29574
subst 29411 29462 29415 29570 29575
subst 29411 29415 29364 29460 29576
refl 29407
law 29578
subst 29410 29406 29364 29577 29579
+ 29359 1
+ 17 29571
= 29581 29582
spec 15893 29023 15894
spec 29583 29138 29584
subst 29361 29407 29365 29580 29585
subst 29361 29365 29027 29405 29586
+ 29024 27906
+ 29359 29013
= 29589 29581
= 29013 1
* 29131 1
* 29134 5
= 29593 1
* 29130 1
+ 55 29595
* 29133 5
+ 240 29597
= 29598 1
+ 1 29595
+ 5 29597
= 29601 8
= 29597 1
* 22272 1
+ 29604 4570
* 22265 5
+ 29606 4588
= 29607 1
+ 29021 4570
+ 23436 4588
= 29610 29053
refl 29609
law 29612
subst 29611 4570 4406 22792 29613
= 29607 23401
= 29606 1
* 127 4406
* 274 2406
= 29618 1
* 4353 274
* 275 1
* 5 4570
= 29621 29622
spec 85 127 7435
spec 29623 274 29624
* 6664 274
* 7449 584
= 29627 7310
spec 4571 1 4572
refl 29626
law 29630
subst 29628 6664 4353 29629 29631
= 1 29627
spec 14615 1 14616
spec 7452 274 29634
subst 29633 29626 29617 29635 29631
subst 29619 29626 29620 29632 29636
subst 29619 29620 29021 29625 29637
* 127 4570
* 274 4588
= 29640 4570
refl 29639
law 29642
subst 29641 4570 4406 22792 29643
spec 23604 1 23605
subst 29616 29639 29617 29644 29645
subst 29616 29617 29021 29638 29646
refl 29605
law 29648
subst 29615 29604 29021 29647 29649
subst 29608 29609 29137 29614 29650
* 29133 1
+ 23602 4589
= 29652 29653
* 29268 1
+ 23628 59
= 29655 29656
all 29657
spec 80 22272 3714
spec 29658 274 29659
spec 29654 1 29660
subst 29603 29605 29137 29651 29661
refl 29600
law 29663
subst 29602 29595 29137 29662 29664
+ 1 29597
= 29598 29666
refl 29596
law 29668
subst 29667 55 1 4140 29669
subst 29599 29600 29138 29665 29670
* 29134 1
+ 55 29652
= 29672 29673
spec 4055 29130 4056
spec 29674 1 29675
subst 29594 29596 29138 29671 29676
= 29013 64
subst 29678 27357 29131 29340 29016
subst 29591 29592 29138 29677 29679
refl 29588
law 29681
subst 29590 27906 29138 29680 29682
+ 1 29013
= 29019 29684
= 29010 1
= 29010 8112
= 29009 1
= 29009 70
refl 29006
law 29690
subst 29689 27357 29131 29340 29691
subst 29688 29164 29031 29198 29692
refl 29007
law 29694
subst 29687 29006 29031 29693 29695
subst 29686 29056 29024 29088 29696
+ 29007 27906
refl 29698
law 29699
subst 29685 29007 29024 29697 29700
subst 29020 29588 29356 29683 29701
subst 29020 29356 29027 29587 29702
subst 29020 29027 29000 29355 29703
subst 29012 27906 17 29018 29704
subst 29005 29007 584 29008 29705
mp 29001 29002 29706
intro 29707
mp 28998 3714 29708
intro 29709
gen 29710
mp 28993 3714 29711
intro 29712
dne 29713
mp 28990 3714 29714
intro 29715
gen 29716
mp 537 28985 29717
intro 29718
dne 29719
mp 551 28979 29720
intro 29721
intro 29722
intro 29723
gen 29724
gen 29725
gen 29726
gen 29727
gen 29728
mp 561 28972 29729
intro 29730
+ 4698 17
* 738 29732
+ 112 29733
= 29734 1
* 1 11900
* 17 3247
* 1 29737
+ 5 15633
+ 29738 29739
+ 29736 29740
+ 22262 29741
+ 64 29742
* 5 29732
+ 29744 112
* 29745 633
+ 29746 17
= 1 29747
= 29747 1
+ 29738 15633
+ 29736 29750
+ 22262 29751
+ 64 29752
+ 29753 5
* 5 4104
* 127 127
* 112 29756
* 5 29757
+ 112 4104
+ 29758 29759
+ 29755 29760
+ 14550 29761
+ 11890 29762
+ 29763 17
= 29764 1
+ 29752 5
+ 64 29766
+ 29762 17
+ 11890 29768
= 29769 11891
= 29768 1
+ 29751 5
+ 22262 29772
+ 29761 17
+ 14550 29774
= 29775 22328
= 29774 1
+ 29750 5
+ 29736 29778
+ 29760 17
+ 29755 29780
+ 29755 1
= 29781 29782
= 29780 1
+ 15633 5
+ 29738 29785
+ 29759 17
+ 29758 29787
+ 29758 1
= 29788 29789
= 29787 1
+ 5 11900
+ 17 29792
+ 112 25
+ 17 113
= 29794 29795
spec 7539 5 7540
spec 29796 11900 29797
+ 17 22963
+ 4104 17
+ 112 29800
= 29801 113
= 12942 15647
spec 15 11900 3714
spec 29803 5 29804
refl 29799
law 29806
subst 29802 22963 29792 29805 29807
+ 29759 1
+ 112 12942
= 29809 29810
spec 7558 11900 7559
spec 29811 5 29812
subst 29791 29799 29793 29808 29813
subst 29791 29793 29739 29798 29814
refl 29786
law 29816
subst 29790 29785 29739 29815 29817
+ 29760 1
+ 29758 29809
= 29819 29820
* 274 274
* 127 29822
* 17 29823
+ 29824 5
+ 29825 1
+ 29824 8
= 29826 29827
all 29828
spec 23 29738 3714
spec 29829 15633 29830
spec 29821 5 29831
subst 29784 29786 29740 29818 29832
refl 29779
law 29834
subst 29783 29778 29740 29833 29835
+ 29761 1
+ 29755 29819
= 29837 29838
* 17 22272
+ 29840 5
+ 29841 1
+ 29840 8
= 29842 29843
all 29844
spec 23 29736 3714
spec 29845 29750 29846
spec 29839 5 29847
subst 29777 29779 29741 29836 29848
refl 29773
law 29850
subst 29776 29772 29741 29849 29851
+ 29762 1
+ 14550 29837
= 29853 29854
spec 22700 29751 22701
spec 29855 5 29856
subst 29771 29773 29742 29852 29857
refl 29767
law 29859
subst 29770 29766 29742 29858 29860
+ 29763 1
+ 11890 29853
= 29862 29863
spec 23855 29752 23856
spec 29864 5 29865
subst 29765 29767 29743 29861 29866
= 29747 42
= 29746 1
+ 29736 17
+ 64 29870
* 29871 4554
+ 29755 112
+ 11890 29873
* 29874 7531
= 29875 1
+ 64 22262
+ 29877 29751
+ 11890 14550
+ 29879 1
+ 11890 22328
= 29880 29881
spec 23855 22262 23856
spec 29882 29751 29883
* 64 4554
* 29870 4554
+ 29885 29886
* 11890 7531
* 29873 7531
+ 29888 29889
= 29890 1
+ 29877 29886
+ 29879 29889
= 29893 29880
= 29889 1
+ 29736 29738
+ 29896 15633
+ 29755 29758
+ 29898 1
+ 29755 29789
= 29899 29900
spec 29845 29738 29846
spec 29901 15633 29902
* 29736 4554
+ 29904 15641
* 29755 7531
+ 29906 15642
= 29907 1
+ 29896 15641
+ 29898 15642
= 29910 29899
refl 29909
law 29912
subst 29911 15641 15633 15658 29913
= 29907 15908
= 29906 1
* 29736 51
* 29736 112
+ 29917 29918
* 29755 51
* 29755 127
+ 29920 29921
= 29922 1
+ 29736 29918
+ 29755 29921
= 29925 29782
= 29921 1
* 11900 112
* 1 29928
* 4104 127
* 5 29930
= 29931 59
* 112 6664
= 16508 29933
spec 14577 112 14578
spec 29934 112 29935
refl 29929
law 29937
subst 29932 29928 29737 29936 29938
* 29755 1
* 5 16508
= 29940 29941
spec 85 11900 7435
spec 29942 112 29943
subst 29927 29929 29738 29939 29944
refl 29924
law 29946
subst 29926 29918 29738 29945 29947
+ 1 29921
= 29922 29949
spec 53 29736 3714
refl 29919
law 29952
subst 29950 29917 29736 29951 29953
subst 29923 29924 29896 29948 29954
* 29755 231
+ 29920 29940
= 29956 29957
* 29840 8
* 29840 5
* 29840 1
+ 29960 29961
= 29959 29962
all 29963
spec 74 29736 3714
spec 29964 51 29965
spec 29958 112 29966
subst 29916 29919 29896 29955 29967
refl 29905
law 29969
subst 29915 29904 29896 29968 29970
subst 29908 29909 29897 29914 29971
* 29873 1
+ 29940 328
= 29973 29974
* 29841 1
+ 29961 59
= 29976 29977
all 29978
spec 80 29736 3714
spec 29979 17 29980
spec 29975 4554 29981
subst 29895 29905 29897 29972 29982
subst 29895 29897 29751 29903 29983
refl 29892
law 29985
subst 29894 29886 29751 29984 29986
+ 1 29889
= 29890 29988
= 29888 1
* 64 51
+ 29991 22912
* 11890 51
+ 29993 14553
= 29994 1
+ 64 22912
+ 11890 14553
= 29997 11891
refl 29996
law 29999
subst 29998 22912 22262 22955 30000
+ 1 14553
= 29994 30002
spec 53 64 3714
refl 29992
law 30005
subst 30003 29991 64 30004 30006
subst 29995 29996 29877 30001 30007
* 11890 231
+ 29993 22951
= 30009 30010
spec 23818 51 23819
spec 30011 112 30012
subst 29990 29992 29877 30008 30013
refl 29887
law 30015
subst 29989 29885 29877 30014 30016
subst 29891 29892 29878 29987 30017
* 29874 1
+ 22951 29973
= 30019 30020
spec 22967 29870 22968
spec 30021 4554 30022
subst 29876 29887 29878 30018 30023
subst 29876 29878 29753 29884 30024
* 29871 373
* 29874 633
= 30027 30019
refl 30026
law 30029
subst 30028 373 4554 8132 30030
= 29746 15817
= 29745 1
+ 64 29736
+ 30034 17
+ 11890 29755
+ 30036 1
+ 11890 29782
= 30037 30038
spec 23855 29736 23856
spec 30039 17 30040
= 29745 4601
= 29744 1
* 1 29792
* 5 25
+ 11890 59
= 30045 30046
spec 73 5 15200
spec 30047 11900 30048
= 29744 59
= 29732 1
= 29732 42
refl 517
law 30053
subst 30052 421 11900 15699 30054
subst 30051 22963 29792 29805 30055
refl 520
law 30057
subst 30050 517 29792 30056 30058
subst 30043 30044 30034 30049 30059
refl 521
law 30061
subst 30042 520 30034 30060 30062
subst 30033 30035 29871 30041 30063
refl 522
law 30065
subst 30032 521 29871 30064 30066
subst 29869 30026 29872 30031 30067
subst 29869 29872 29753 30025 30068
refl 523
law 30070
subst 29868 522 29753 30069 30071
subst 29749 29754 29743 29867 30072
subst 29748 523 29743 30073 30071
+ 29738 29792
+ 29736 30075
+ 22262 30076
+ 64 30077
+ 17 30078
+ 17 4104
+ 29758 30080
+ 29755 30081
+ 14550 30082
+ 11890 30083
+ 112 30084
= 30085 1
+ 17 30077
+ 64 30087
+ 112 30083
+ 11890 30089
= 30090 11891
= 30089 1
+ 17 30076
+ 22262 30093
+ 112 30082
+ 14550 30095
= 30096 22328
= 30095 1
+ 17 30075
+ 29736 30099
+ 112 30081
+ 29755 30101
= 30102 29782
= 30101 1
+ 29738 29793
+ 112 30080
+ 29758 30106
= 30107 29789
refl 30105
law 30109
subst 30108 29793 29739 29798 30110
+ 112 29789
+ 29758 113
= 30112 30113
spec 7539 29738 7540
spec 30114 29792 30115
subst 30104 30105 29740 30111 30116
refl 30100
law 30118
subst 30103 30099 29740 30117 30119
+ 112 29782
+ 29755 113
= 30121 30122
spec 7539 29736 7540
spec 30123 30075 30124
subst 30098 30100 29741 30120 30125
refl 30094
law 30127
subst 30097 30093 29741 30126 30128
+ 112 22328
+ 14550 113
= 30130 30131
spec 7539 22262 7540
spec 30132 30076 30133
subst 30092 30094 29742 30129 30134
refl 30088
law 30136
subst 30091 30087 29742 30135 30137
+ 112 11891
+ 11890 113
= 30139 30140
spec 7539 64 7540
spec 30141 30077 30142
subst 30086 30088 29743 30138 30143
= 29734 113
= 29733 1
+ 1 2749
+ 51 30147
* 30148 29792
+ 5 6022
+ 51 30150
* 30151 30080
= 30152 1
+ 22262 29896
+ 64 30154
+ 29792 30155
+ 14550 29898
+ 11890 30157
+ 30080 30158
= 30159 1
+ 29738 11900
+ 29736 30161
+ 22262 30162
+ 64 30163
+ 5 30164
+ 29758 4104
+ 29755 30166
+ 14550 30167
+ 11890 30168
+ 17 30169
= 30170 1
+ 5 30163
+ 64 30172
+ 17 30168
+ 11890 30174
= 30175 11891
= 30174 1
+ 5 30162
+ 22262 30178
+ 17 30167
+ 14550 30180
= 30181 22328
= 30180 1
+ 5 30161
+ 29736 30184
+ 17 30166
+ 29755 30186
= 30187 29782
+ 17 29789
+ 29758 25
= 30189 30190
spec 29387 29738 29388
spec 30191 11900 30192
refl 30185
law 30194
subst 30188 30184 30075 30193 30195
+ 17 29782
+ 29755 25
= 30197 30198
spec 29387 29736 29388
spec 30199 30161 30200
subst 30183 30185 30076 30196 30201
refl 30179
law 30203
subst 30182 30178 30076 30202 30204
+ 17 22328
+ 14550 25
= 30206 30207
spec 29387 22262 29388
spec 30208 30162 30209
subst 30177 30179 30077 30205 30210
refl 30173
law 30212
subst 30176 30172 30077 30211 30213
+ 17 11891
+ 11890 25
= 30215 30216
spec 29387 64 29388
spec 30217 30163 30218
subst 30171 30173 30078 30214 30219
+ 11900 30155
+ 5 30221
+ 4104 30158
+ 17 30223
= 30224 25
= 30223 1
+ 11900 30154
+ 64 30227
+ 4104 30157
+ 11890 30229
= 30230 11891
= 30229 1
+ 11900 29896
+ 22262 30233
+ 4104 29898
+ 14550 30235
= 30236 22328
= 30235 1
+ 11900 29738
+ 29736 30239
+ 4104 29758
+ 29755 30241
= 30242 29782
spec 29803 29738 29804
refl 30240
law 30245
subst 30243 30239 30161 30244 30246
+ 4104 29782
+ 29755 12942
= 30248 30249
+ 22272 8
+ 22272 1
+ 5 30252
= 30251 30253
all 30254
spec 34 11900 3714
spec 30255 29736 30256
spec 30250 29738 30257
subst 30238 30240 30162 30247 30258
refl 30234
law 30260
subst 30237 30233 30162 30259 30261
+ 4104 22328
+ 14550 12942
= 30263 30264
spec 30255 22262 30256
spec 30265 29896 30266
subst 30232 30234 30163 30262 30267
refl 30228
law 30269
subst 30231 30227 30163 30268 30270
+ 4104 11891
+ 11890 12942
= 30272 30273
spec 30255 64 30256
spec 30274 30154 30275
subst 30226 30228 30164 30271 30276
refl 30222
law 30278
subst 30225 30221 30164 30277 30279
+ 30080 1
+ 17 12942
= 30281 30282
spec 15893 11900 15894
spec 30283 30155 30284
subst 30160 30222 30165 30280 30285
subst 30160 30165 30078 30220 30286
* 51 29792
* 30147 29792
+ 30288 30289
* 51 30080
* 30150 30080
+ 30291 30292
= 30293 1
+ 29792 30289
+ 30080 30292
= 30296 30281
= 30292 1
+ 22262 29738
+ 30034 30299
+ 14550 29758
+ 30036 30301
= 30302 1
+ 29736 30299
+ 64 30304
+ 29755 30301
+ 11890 30306
= 30307 11891
+ 29755 22328
+ 14550 29782
= 30309 30310
+ 29840 1
+ 5 30312
= 29843 30313
all 30314
spec 34 29736 3714
spec 30315 22262 30316
spec 30311 29738 30317
refl 30305
law 30319
subst 30308 30304 30154 30318 30320
spec 30039 30299 30040
subst 30303 30305 30155 30321 30322
* 2749 29792
+ 30044 30324
* 5 30080
* 6022 30080
+ 30326 30327
= 30328 1
+ 30034 30324
+ 30036 30327
= 30331 30037
= 30327 1
* 2749 5
* 2749 11900
+ 30334 30335
* 6022 4104
+ 14596 30337
= 30338 1
+ 22262 30335
+ 14550 30337
= 30341 22328
= 30337 1
* 112 11900
* 1 30344
* 127 4104
* 5 30346
= 30347 59
= 30346 1
* 421 112
* 4698 127
= 30351 4353
refl 30350
law 30353
subst 30352 421 11900 15699 30354
= 1 30351
* 4698 1
* 127 328
= 30357 30358
spec 7453 17 7454
spec 30359 112 30360
subst 30356 30350 30344 30361 30354
subst 30349 30350 29928 30355 30362
subst 30349 29928 29737 29936 30363
refl 30345
law 30365
subst 30348 30344 29737 30364 30366
spec 7434 11900 7436
subst 30343 30345 29738 30367 30368
refl 30340
law 30370
subst 30342 30335 29738 30369 30371
+ 1 30337
= 30338 30373
= 14596 1
* 1 148
= 14590 59
refl 30376
law 30378
subst 30377 148 2812 7949 30379
spec 7434 5 7436
subst 30375 30376 22262 30380 30381
refl 30336
law 30383
subst 30374 30334 22262 30382 30384
subst 30339 30340 30299 30372 30385
* 6022 25
+ 14596 7432
= 30387 30388
* 5989 8
* 5989 5
+ 30391 14597
= 30390 30392
all 30393
spec 74 2749 3714
spec 30394 5 30395
spec 30389 11900 30396
subst 30333 30336 30299 30386 30397
refl 30330
law 30399
subst 30332 30324 30299 30398 30400
+ 1 30327
= 30328 30402
refl 30325
law 30404
subst 30403 30044 30034 30049 30405
subst 30329 30330 30300 30401 30406
* 30150 1
+ 59 7432
= 30408 30409
spec 79 2749 15706
spec 30410 29792 30411
subst 30298 30325 30300 30407 30412
subst 30298 30300 30155 30323 30413
refl 30295
law 30415
subst 30297 30289 30155 30414 30416
+ 1 30292
= 30293 30418
= 30291 1
* 51 11900
+ 240 30421
* 51 4104
+ 6026 30423
= 30424 1
+ 5 30421
+ 17 30423
= 30427 25
spec 56 11900 3714
refl 30426
law 30430
subst 30428 30421 11900 30429 30431
+ 1 30423
= 30424 30433
refl 30422
law 30435
subst 30434 240 5 6080 30436
subst 30425 30426 29792 30432 30437
* 51 25
+ 6026 55
= 30439 30440
spec 4035 5 4036
spec 30441 11900 30442
subst 30420 30422 29792 30438 30443
refl 30290
law 30445
subst 30419 30288 29792 30444 30446
subst 30294 30295 30156 30417 30447
* 30151 1
+ 55 30408
= 30449 30450
spec 4055 30147 4056
spec 30451 29792 30452
subst 30153 30290 30156 30448 30453
subst 30153 30156 30078 30287 30454
* 30148 517
* 30151 29732
= 30457 30449
refl 30456
law 30459
subst 30458 517 29792 30056 30460
* 1 29732
= 29733 30462
= 738 1
+ 30147 51
+ 30150 51
= 30466 1
+ 51 2749
+ 1 30468
spec 15734 2749 15736
+ 2749 51
+ 1 30471
+ 6022 51
+ 5 30473
= 30474 8
+ 6022 1
+ 1 6022
= 30476 30477
spec 15 2749 3714
spec 30478 51 30479
refl 30472
law 30481
subst 30475 30471 30468 30480 30482
+ 30150 1
+ 5 30476
= 30484 30485
spec 22 2749 15746
spec 30486 51 30487
subst 30467 30472 30469 30483 30488
subst 30467 30469 30148 30470 30489
s 30147
= 1 30466
+ 30147 0
s 30493
+ 30150 0
s 30495
= 30496 193
add0 30147
law 30498
refl 30494
law 30500
subst 30497 30493 30147 30499 30501
addS 30147 0
law 30503
subst 30467 30494 30491 30502 30504
refl 30465
law 30506
subst 30492 30465 30491 30505 30507
= 738 193
= 640 1
* 4554 1
* 7531 5
= 30512 1
+ 55 328
+ 240 6127
= 30515 1
+ 1 328
+ 5 6127
= 30518 8
refl 30517
law 30520
subst 30519 328 2749 7441 30521
+ 1 6127
= 30515 30523
refl 30514
law 30525
subst 30524 55 1 4140 30526
subst 30516 30517 30147 30522 30527
spec 8105 1 8106
subst 30513 30514 30147 30528 30529
= 640 64
refl 378
law 30532
subst 30531 373 4554 8132 30533
subst 30510 30511 30147 30530 30534
refl 516
law 30536
subst 30509 378 30147 30535 30537
subst 30464 30491 30465 30508 30538
subst 30464 30465 30148 30490 30539
refl 518
law 30541
subst 30463 516 30148 30540 30542
subst 30146 30456 30149 30461 30543
subst 30146 30149 30078 30455 30544
refl 519
law 30546
subst 30145 518 30078 30545 30547
subst 29735 30079 29743 30144 30548
subst 29735 29743 523 30074 30549
gen 30550
gen 30551
gen 30552
gen 30553
mp 528 29731 30554
intro 30555
imp 495 28608
all 30557
imp 30558 89
all 30559
imp 30560 89
imp 204 30561
all 30562
spec 30562 1 3714
spec 92 1 3714
mp 92 30564 30565
intro 30566
imp 377 28608
all 30568
imp 30569 89
all 30570
imp 30571 89
imp 451 30572
imp 30562 30573
all 30574
imp 1330 506
all 30576
imp 30577 89
all 30578
imp 30579 89
imp 97 30580
ind 30562
* 6 112
s 30583
* 30584 1
* 260 0
s 30586
= 30585 30587
imp 30588 89
all 30589
imp 30590 89
imp 1330 30591
all 30592
spec 30578 0 3714
spec 181 1 3714
imp 97 186
imp 258 30596
all 25136
spec 125 193 3714
spec 30598 0 30599
spec 30597 1 30600
mp 1330 30601 3714
mp 97 30602 5744
mp 180 30595 30603
intro 30604
dne 30605
intro 30606
gen 30607
mp 30593 30594 30608
intro 30609
intro 30610
mp 30581 30582 30611
spec 5406 5 5408
mp 102 30613 5410
mp 451 30614 3714
mp 204 3714 30615
* 27388 17
s 30617
= 28618 30618
imp 30619 89
all 30620
imp 30621 89
imp 20303 30622
all 30623
imp 30624 89
all 30625
imp 30626 89
* 456 5
= 30628 28772
imp 30629 89
all 30630
imp 30631 89
imp 30632 89
all 30633
* 586 5
= 30635 28783
imp 30636 89
all 30637
imp 30638 89
imp 30639 89
all 30640
imp 30641 89
imp 5717 30642
imp 20126 30643
imp 27386 30644
imp 3133 30645
imp 8857 27432
imp 235 30647
all 30648
* 757 5
s 28808
= 30650 30651
imp 30652 89
all 30653
imp 30654 89
imp 30655 89
all 30656
imp 30657 89
imp 451 30658
imp 19149 30659
imp 30649 30660
imp 6281 30661
all 30662
= 59 762
imp 30664 89
all 30665
imp 30666 89
imp 436 30667
imp 235 30668
all 30669
* 790 5
* 26741 1
s 30672
= 30671 30673
imp 30674 89
all 30675
imp 30676 89
imp 30677 89
all 30678
imp 30679 89
imp 451 30680
imp 447 30681
imp 30670 30682
imp 6341 30683
all 30684
all 30685
spec 472 112 3714
spec 30686 17 30687
spec 30663 17 30688
spec 30646 5 30689
mp 432 30690 3714
mp 443 30691 3714
mp 18814 30692 18835
mp 812 30693 3714
= 7 635
imp 30695 89
all 30696
imp 30697 89
* 28912 17
s 30699
= 28940 30700
imp 30701 89
all 30702
imp 30703 89
imp 30698 30704
all 30705
imp 30706 89
all 30707
imp 30708 89
= 7 861
imp 30710 89
all 30711
imp 30712 89
* 27628 1
* 27659 17
s 30715
= 30714 30716
imp 30717 89
all 30718
imp 30719 89
imp 30713 30720
all 30721
imp 30722 89
all 30723
imp 30724 89
* 127 30700
+ 30726 17
* 28912 30727
s 30728
= 28940 30729
imp 30730 89
all 30731
imp 30732 89
imp 30698 30733
all 30734
* 17 28772
+ 30736 1
spec 30723 30737 3714
* 790 1
= 30739 5
imp 30740 89
all 30741
imp 30742 89
s 29013
* 28667 30744
* 112 30744
+ 30746 5
* 27388 30747
s 30748
= 1 30729
* 28912 1
s 30751
* 127 30752
+ 30753 1
* 28912 30754
s 30755
* 28914 30752
= 30756 30757
* 27659 1
s 30759
* 5 30760
+ 30761 1
* 27659 30762
s 30763
* 27659 5
s 30765
* 30766 30760
= 30764 30767
all 30768
spec 483 27388 3714
spec 30769 112 30770
spec 30758 5 30771
refl 30749
law 30773
subst 30750 30749 30745 30772 30774
imp 13082 89
* 28914 30700
= 28940 30777
imp 30778 89
all 30779
imp 30780 89
* 27659 274
s 30782
= 30739 30783
imp 30784 89
all 30785
imp 30786 89
* 30783 5
= 30739 30788
imp 30789 89
all 30790
imp 30791 89
imp 30787 30792
= 28864 17
imp 30794 89
all 30795
imp 30796 89
= 28864 69
imp 30798 89
all 30799
imp 30800 89
imp 30797 30801
all 30802
* 193 584
s 30804
spec 339 30805 3714
spec 30803 28667 30806
spec 30793 30744 30807
= 7 274
imp 30809 89
all 30810
imp 30811 89
= 30714 30783
imp 30813 89
all 30814
imp 30815 89
imp 5373 30816
spec 30817 1 3714
spec 209 127 28564
spec 342 1 3714
spec 341 127 30820
mp 30698 30821 3714
mp 16091 30819 30822
mp 30776 30823 3714
mp 30812 30818 30824
mp 28944 30808 30825
mp 30781 3714 30826
intro 30827
* 27659 112
s 30829
* 30783 30830
= 30714 30831
imp 30832 89
all 30833
imp 30834 89
subst 4292 1 127 3714 4312
* 861 762
s 30837
* 30838 1
= 30839 5
imp 30840 89
all 30841
imp 30842 89
* 30744 28667
= 1 30777
* 28914 1
* 1 28914
= 30846 30847
spec 66 28667 3714
spec 30848 30744 30849
refl 30745
law 30851
subst 30845 30745 30844 30850 30852
* 26711 1
= 30854 30700
imp 30855 89
all 30856
imp 30857 89
= 30839 30830
imp 30859 89
all 30860
imp 30861 89
* 30830 5
= 30839 30863
imp 30864 89
all 30865
imp 30866 89
imp 30862 30867
* 1038 795
s 30869
* 30870 1
= 30871 17
imp 30872 89
all 30873
imp 30874 89
= 30871 69
imp 30876 89
all 30877
imp 30878 89
imp 30875 30879
all 30880
spec 339 26682 3714
spec 30881 30744 30882
spec 30868 28667 30883
* 26682 17
= 30885 30744
spec 30856 17 3714
mp 30886 30887 3714
intro 30888
mp 30858 30884 30889
subst 30843 30844 30745 30853 30890
subst 30835 127 1 30836 30891
mp 30781 3714 30892
intro 30893
mp 30776 30828 30894
intro 30895
dne 30896
subst 30743 30745 30749 30775 30897
intro 30898
gen 30899
mp 30735 30738 30900
intro 30901
mp 30725 3714 30902
intro 30903
gen 30904
mp 30631 3714 30905
intro 30906
dne 30907
mp 30709 3714 30908
intro 30909
gen 30910
mp 30634 30694 30911
intro 30912
dne 30913
mp 30627 3714 30914
intro 30915
gen 30916
mp 30560 30616 30917
intro 30918
dne 30919
intro 30920
intro 30921
gen 30922
mp 30575 30612 30923
mp 30563 30567 30924
intro 30925
intro 30926
gen 30927
gen 30928
mp 515 30556 30929
intro 30930
* 17 7904
+ 30932 5
* 112 30933
s 30934
= 30935 1
* 17 17
* 5 30937
* 1 30938
+ 8109 11890
+ 30939 30940
+ 51 30941
s 421
* 30943 7904
= 1 30944
= 30944 1
+ 51 11890
+ 51 8109
* 30947 30948
+ 51 11900
* 30950 7938
= 30951 1
+ 30939 11890
+ 30948 30953
* 5 29737
+ 30955 11900
+ 7938 30956
= 30957 1
+ 8109 30953
+ 51 30959
+ 2812 30956
+ 51 30961
= 30962 231
+ 30955 1
+ 2812 30964
+ 30955 15142
= 30965 30966
+ 4547 8
+ 5 7942
= 30968 30969
all 30970
spec 34 8109 3714
spec 30971 30939 30972
spec 30967 11890 30973
refl 30960
law 30975
subst 30963 30959 30941 30974 30976
+ 7938 1
+ 51 15142
= 30978 30979
spec 3928 8109 3929
spec 30980 30953 30981
subst 30958 30960 30942 30977 30982
* 51 30948
* 11890 30948
+ 30984 30985
* 51 7938
* 11900 7938
+ 30987 30988
= 30989 1
+ 30948 30985
+ 7938 30988
= 30992 30978
= 30988 1
+ 11890 30939
+ 1 11900
= 11905 30996
spec 15 11890 3714
spec 30997 30939 30998
* 11890 8109
+ 29993 31000
* 11900 51
* 11900 2812
+ 31002 31003
= 31004 1
+ 11890 31000
+ 11900 31003
= 31007 11905
= 31003 1
* 1 30937
* 5 31010
* 5 3247
* 17 31012
= 31013 1
* 64 30937
spec 22953 30937 22954
* 59 30937
* 69 3247
* 1 3247
= 31018 31019
refl 31017
law 31021
subst 31020 59 64 22989 31022
= 1 31018
spec 84 30937 22994
subst 31024 31017 31011 31025 31022
subst 31014 31017 31015 31023 31026
subst 31014 31015 30939 31016 31027
* 17 8109
* 5 31029
* 112 2812
* 17 31031
= 31032 70
= 31031 1
* 8109 17
spec 15148 17 15149
* 70 17
* 148 112
= 31038 2749
refl 31037
law 31040
subst 31039 70 8109 15154 31041
= 1 31038
spec 14559 17 15159
subst 31043 31037 31029 31044 31041
subst 31034 31037 31035 31042 31045
subst 31034 31035 31010 31036 31046
refl 31030
law 31048
subst 31033 31029 31010 31047 31049
spec 14556 8109 14562
subst 31009 31030 31011 31050 31051
subst 31009 31011 30939 31028 31052
refl 31006
law 31054
subst 31008 31000 30939 31053 31055
+ 1 31003
= 31004 31057
spec 53 11890 3714
refl 31001
law 31060
subst 31058 29993 11890 31059 31061
subst 31005 31006 30995 31056 31062
* 11900 231
+ 31002 14554
= 31064 31065
* 4104 8
* 4104 5
+ 31068 16508
= 31067 31069
all 31070
spec 74 11890 3714
spec 31071 51 31072
spec 31066 8109 31073
subst 30994 31001 30995 31063 31074
subst 30994 30995 30953 30999 31075
refl 30991
law 31077
subst 30993 30985 30953 31076 31078
+ 1 30988
= 30989 31080
= 30987 1
* 51 8109
+ 4014 31083
* 51 2812
+ 4014 31085
= 31086 1
+ 51 31083
+ 51 31085
= 31089 231
spec 56 8109 3714
refl 31088
law 31092
subst 31090 31083 8109 31091 31093
+ 1 31085
= 31086 31095
refl 31084
law 31097
subst 31096 4014 51 4019 31098
subst 31087 31088 30948 31094 31099
spec 4031 8109 4037
subst 31082 31084 30948 31100 31101
refl 30986
law 31103
subst 31081 30984 30948 31102 31104
subst 30990 30991 30954 31079 31105
* 30950 1
+ 55 14554
= 31107 31108
spec 4055 11890 4056
spec 31109 30948 31110
subst 30952 30986 30954 31106 31111
subst 30952 30954 30942 30983 31112
* 30947 474
* 30950 7904
= 31115 31107
= 7904 1
+ 8109 51
+ 1 2812
= 15142 31119
spec 15 8109 3714
spec 31120 51 31121
s 8109
= 1 7941
= 7941 1
+ 8109 0
s 31126
= 7960 193
add0 8109
law 31129
refl 31127
law 31131
subst 31128 31126 8109 31130 31132
addS 8109 0
law 31134
subst 31125 31127 31123 31133 31135
refl 31118
law 31137
subst 31124 31118 31123 31136 31138
= 7904 193
refl 474
law 31141
subst 31140 70 8109 15154 31142
subst 31117 31123 31118 31139 31143
subst 31117 31118 30948 31122 31144
refl 31114
law 31146
subst 31116 474 30948 31145 31147
* 1 7904
= 30944 31149
= 30943 1
+ 11890 51
spec 30997 51 30998
s 11890
+ 11900 51
= 1 31155
= 31155 1
+ 11890 0
s 31158
+ 11900 0
s 31160
= 31161 193
add0 11890
law 31163
refl 31159
law 31165
subst 31162 31158 11890 31164 31166
addS 11890 0
law 31168
subst 31157 31159 31154 31167 31169
refl 31152
law 31171
subst 31156 31152 31154 31170 31172
= 30943 193
refl 479
law 31175
subst 31174 69 11890 14569 31176
subst 31151 31154 31152 31173 31177
subst 31151 31152 30947 31153 31178
refl 480
law 31180
subst 31150 479 30947 31179 31181
subst 30946 31114 30949 31148 31182
subst 30946 30949 30942 31113 31183
subst 30945 480 30942 31184 31181
+ 30941 51
+ 2812 11900
+ 30955 31187
+ 31188 51
= 31189 1
+ 51 30940
+ 30939 31191
+ 30955 231
+ 51 30964
= 31193 31194
* 17 29757
+ 31196 8
+ 31196 1
+ 5 31198
= 31197 31199
all 31200
spec 34 30939 3714
spec 31201 51 31202
spec 31195 30940 31203
+ 30940 51
+ 30939 31205
+ 31187 51
+ 30955 31207
= 31208 30964
= 31207 1
+ 8109 30947
+ 2812 231
= 31212 30979
spec 30971 51 30972
spec 31213 11890 31214
+ 8109 31152
+ 2812 31155
= 31217 15142
refl 31216
law 31219
subst 31218 31152 30947 31153 31220
+ 31187 1
+ 2812 11905
= 31222 31223
+ 4547 5
+ 31225 1
= 31226 30968
all 31227
spec 23 8109 3714
spec 31228 11890 31229
spec 31224 51 31230
subst 31210 31216 31211 31221 31231
subst 31210 31211 31191 31215 31232
refl 31206
law 31234
subst 31209 31205 31191 31233 31235
+ 31188 1
+ 30955 31222
= 31237 31238
+ 31196 5
+ 31240 1
= 31241 31197
all 31242
spec 23 30939 3714
spec 31243 30940 31244
spec 31239 51 31245
subst 31190 31206 31192 31236 31246
subst 31190 31192 30942 31204 31247
s 30941
= 1 31189
+ 30941 0
s 31251
+ 31188 0
s 31253
= 31254 193
add0 30941
law 31256
refl 31252
law 31258
subst 31255 31251 30941 31257 31259
addS 30941 0
law 31261
subst 31190 31252 31249 31260 31262
refl 31186
law 31264
subst 31250 31186 31249 31263 31265
= 30935 193
= 30934 1
* 1 11890
+ 31269 5
+ 1 31270
* 17 31271
* 5 11900
+ 31273 17
+ 5 31274
* 112 31275
= 31276 1
* 17 31270
+ 70 31278
* 112 31274
+ 148 31280
= 31281 1
+ 8109 31278
+ 2812 31280
= 31284 15142
= 31280 1
* 17 31269
+ 31287 69
* 112 31273
+ 31289 421
= 31290 1
+ 30939 69
+ 30955 421
= 31293 30964
refl 31292
law 31295
subst 31294 69 11890 14569 31296
+ 1 421
= 31290 31298
= 31289 1
* 17 11890
* 1 31301
* 5 30344
= 31303 59
= 30344 1
* 11890 17
spec 14556 17 14562
* 69 17
= 30350 2749
refl 31308
law 31310
subst 31309 69 11890 14569 31311
= 1 30350
spec 14576 17 14579
subst 31313 31308 31301 31314 31311
subst 31305 31308 31306 31312 31315
subst 31305 31306 30938 31307 31316
refl 31302
law 31318
subst 31304 31301 30938 31317 31319
* 8109 11890
spec 15148 11890 15149
* 70 11890
* 148 11900
= 31324 29736
refl 31323
law 31326
subst 31325 70 8109 15154 31327
= 1 31324
spec 14559 11890 15159
subst 31329 31323 31287 31330 31327
subst 31300 31323 31321 31328 31331
subst 31300 31321 31302 31322 31332
subst 31300 31302 30939 31320 31333
refl 31288
law 31335
subst 31299 31287 30939 31334 31336
subst 31291 31292 30953 31297 31337
+ 31273 1
* 112 31339
+ 31289 328
= 31340 31341
spec 15179 31269 15180
spec 31342 5 31343
subst 31286 31288 30953 31338 31344
refl 31283
law 31346
subst 31285 31278 30953 31345 31347
+ 1 31280
= 31281 31349
refl 31279
law 31351
subst 31350 70 8109 15154 31352
subst 31282 31283 30959 31348 31353
spec 15175 31270 15181
subst 31277 31279 30959 31354 31355
subst 31277 30959 30941 30974 31356
= 30934 328
= 30933 1
+ 31270 1
+ 31274 5
= 31361 1
+ 31269 13
+ 31273 8
+ 5 31339
= 31364 31365
* 17 4104
+ 31367 8
+ 31367 1
+ 5 31369
= 31368 31370
all 31371
spec 34 31269 3714
spec 31372 1 31373
spec 31366 5 31374
+ 31269 8
+ 31273 18
= 31377 31339
refl 31376
law 31379
subst 31378 8 13 29345 31380
+ 31274 1
+ 31273 25
= 31382 31383
+ 31367 5
+ 31385 1
= 31386 31368
all 31387
spec 23 31269 3714
spec 31388 5 31389
spec 31384 1 31390
subst 31362 31376 31363 31381 31391
subst 31362 31363 31271 31375 31392
= 30933 13
= 30932 1
* 5 30948
* 17 7938
= 31397 1
+ 5 31269
spec 6060 31269 6061
* 5 8109
+ 2844 31401
* 17 2812
+ 15644 31403
= 31404 1
+ 5 31401
+ 17 31403
= 31407 25
= 31403 1
* 64 17
spec 22953 17 22954
* 59 17
* 69 112
= 31413 2749
refl 31412
law 31415
subst 31414 59 64 22989 31416
= 1 31413
spec 84 17 22994
subst 31418 31412 31401 31419 31416
subst 31409 31412 31410 31417 31420
subst 31409 31410 31269 31411 31421
refl 31406
law 31423
subst 31408 31401 31269 31422 31424
+ 1 31403
= 31404 31426
refl 31402
law 31428
subst 31427 2844 5 7244 31429
subst 31405 31406 31399 31425 31430
spec 15919 8109 15922
subst 31398 31402 31399 31431 31432
subst 31398 31399 31270 31400 31433
= 30932 70
refl 475
law 31436
subst 31435 474 30948 31145 31437
subst 31395 31396 31270 31434 31438
refl 476
law 31440
subst 31394 475 31270 31439 31441
subst 31359 31360 31271 31393 31442
refl 477
law 31444
subst 31358 476 31271 31443 31445
subst 31268 31272 30941 31357 31446
refl 478
law 31448
subst 31267 477 30941 31447 31449
subst 30936 31249 31186 31266 31450
subst 30936 31186 30942 31248 31451
subst 30936 30942 480 31185 31452
gen 31453
gen 31454
gen 31455
mp 484 30931 31456
intro 31457
* 25538 5
* 26682 1
s 31460
= 31459 31461
imp 31462 89
all 31463
imp 31464 89
imp 31465 89
all 31466
imp 31467 89
= 58 274
imp 31469 89
all 31470
spec 27385 193 3714
spec 314 1 3714
mp 314 31472 31473
imp 707 186
imp 27272 31475
spec 30598 17 30599
spec 31476 112 31477
+ 193 5
= 31479 17
spec 493 5 3714
+ 6 17
= 31482 1
+ 51 13
+ 168 5
= 1 31485
= 31485 1
+ 4552 5
= 31488 1
+ 51 18
= 31490 231
refl 3926
law 31492
subst 31491 8 13 29345 31493
+ 4552 1
+ 51 25
= 31495 31496
spec 3928 5 3929
spec 31497 1 31498
subst 31489 3926 31484 31494 31499
= 31485 13
refl 7
law 31502
subst 31501 6 3924 6087 31503
subst 31487 3925 31484 31500 31504
subst 31486 7 31484 31505 31503
+ 231 5
spec 3928 1 3929
spec 3927 5 31508
= 31482 42
= 6 1
spec 14 51 14109
= 1 6059
= 6059 1
s 18373
= 6066 193
refl 31515
law 31517
subst 31516 18373 1 18387 31518
addS 1 0
law 31520
subst 31514 31515 193 31519 31521
refl 7947
law 31523
subst 31513 7947 193 31522 31524
subst 31511 7947 231 31512 31525
refl 31479
law 31527
subst 31510 193 231 31526 31528
subst 31483 31507 31484 31509 31529
subst 31483 31484 7 31506 31530
subst 31483 7 17 3714 31531
mp 31480 31481 31532
intro 31533
mp 495 31478 31534
mp 1870 31535 3714
mp 5717 31474 31536
* 27522 5
s 30854
= 31538 31539
imp 31540 89
all 31541
imp 31542 89
imp 31543 89
all 31544
imp 31545 89
* 25538 1
* 25537 25537
* 25537 31548
s 31549
= 31547 31550
imp 31551 89
all 31552
= 231 25537
imp 31554 89
all 31555
imp 31556 89
spec 419 452 3714
spec 21012 274 21013
mp 21002 31559 21015
mp 6281 31560 3714
mp 31557 31558 31561
* 635 762
s 31563
* 31564 5
s 30839
= 31565 31566
imp 31567 89
all 31568
imp 31569 89
imp 31570 89
all 31571
imp 31572 89
* 633 27521
* 7867 31574
+ 31575 5
* 27522 31576
= 31577 31539
imp 31578 89
all 31579
imp 31580 89
* 373 25537
* 2471 31582
+ 31583 1
spec 31571 31584 3714
* 25538 31584
* 26682 31583
s 31587
= 31586 31588
spec 31579 31583 3714
= 31577 1
* 25538 31583
+ 31592 31547
* 27522 31575
+ 31594 31538
= 31595 1
+ 31592 31550
* 27521 27521
* 27521 31598
s 31599
+ 31594 31600
= 31601 1
* 585 31583
s 31603
+ 31592 31604
* 26620 31575
s 31606
+ 31594 31607
= 31608 1
+ 25538 585
* 31610 31583
s 31611
+ 27522 26620
* 31613 31575
s 31614
* 1 31575
s 31616
= 31615 31617
= 1 26711
= 26711 1
+ 373 168
* 31621 584
s 31622
+ 633 373
* 31624 591
s 31625
= 31626 1
+ 25537 585
s 31628
= 1 31613
+ 27522 1
+ 27521 1
s 31632
= 31631 31633
spec 11 25537 3714
spec 31634 585 31635
refl 31610
law 31637
subst 31630 31610 31629 31636 31638
= 31626 193
* 31624 1
+ 643 378
= 31641 31642
+ 635 5
* 31644 1
+ 21143 59
= 31645 31646
all 31647
spec 80 373 3714
spec 31648 168 31649
spec 31643 584 31650
refl 31623
law 31652
subst 31640 31622 31628 31651 31653
subst 31627 31629 31610 31639 31654
s 7330
= 26711 31656
s 1555
= 1 31624
addS 373 17
law 31660
refl 31621
law 31662
subst 31659 31621 31658 31661 31663
= 635 193
+ 633 112
= 1 31666
refl 1555
law 31668
subst 31667 1555 127 3714 31669
refl 633
law 31671
subst 31665 127 1555 31670 31672
subst 29316 31658 31621 31664 31673
refl 26682
law 31675
subst 31657 633 31621 31674 31676
subst 31620 31623 31610 31655 31677
subst 31619 26682 31610 31678 31676
refl 31612
law 31680
subst 31618 31610 26682 31679 31681
+ 31592 31603
s 31683
+ 31594 31606
s 31685
= 31686 193
= 1 31614
* 31613 1
* 27522 1
* 26620 1
+ 31690 31691
= 31689 31692
+ 31564 5
* 31694 1
* 31564 1
+ 31696 59
= 31695 31697
all 31698
spec 80 25538 3714
spec 31699 585 31700
spec 31693 31583 31701
refl 31611
law 31703
subst 31688 31611 31683 31702 31704
refl 31684
law 31706
subst 31687 31683 31611 31705 31707
addS 31592 31603
law 31709
subst 31609 31684 31612 31708 31710
subst 31609 31612 31588 31682 31711
+ 31594 193
= 31601 31713
= 1 31606
= 31606 1
* 168 2471
* 584 31582
* 31717 31718
* 591 31574
* 1 31720
= 31721 31599
* 373 7867
= 1 31723
= 31723 1
* 373 909
* 633 25304
= 31727 643
refl 31726
law 31729
subst 31728 909 584 3714 31730
+ 31273 2812
+ 11890 31732
+ 5 31733
= 1 31727
= 31727 1
+ 5 11890
* 4554 31737
* 7531 15633
= 31739 1
+ 31737 31732
+ 15633 1
+ 17 11905
= 31742 31743
spec 15893 11890 15894
spec 31744 31732 31745
* 51 31737
* 112 31737
+ 31747 31748
* 51 15633
* 127 15633
+ 31750 31751
= 31752 1
+ 31737 31748
+ 15633 31751
= 31755 31742
= 31751 1
+ 2812 31273
spec 7944 31273 7945
* 112 11890
+ 148 31760
* 127 11900
+ 146 31762
= 31763 1
+ 2812 31760
+ 4547 31762
= 31766 7942
= 31762 1
* 5 421
* 17 4698
= 31770 70
refl 31769
law 31772
subst 31771 421 11900 15699 31773
* 2812 17
* 4547 1
* 17 6664
= 31776 31777
spec 14560 112 14561
spec 31778 17 31779
* 148 17
* 146 112
= 31782 2749
refl 31781
law 31784
subst 31783 148 2812 7949 31785
= 1 31782
* 146 1
* 127 70
= 31788 31789
spec 7453 5 7454
spec 31790 17 31791
subst 31787 31781 31760 31792 31785
subst 31768 31781 31775 31786 31793
subst 31768 31775 31769 31780 31794
subst 31768 31769 31273 31774 31795
refl 31765
law 31797
subst 31767 31760 31273 31796 31798
+ 1 31762
= 31763 31800
refl 31761
law 31802
subst 31801 148 2812 7949 31803
subst 31764 31765 31758 31799 31804
* 127 25
+ 146 6664
= 31806 31807
spec 10119 5 10120
spec 31808 11890 31809
subst 31757 31761 31758 31805 31810
subst 31757 31758 31732 31759 31811
refl 31754
law 31813
subst 31756 31748 31732 31812 31814
+ 1 31751
= 31752 31816
= 31750 1
* 51 11890
+ 240 31819
+ 6026 30421
= 31821 1
+ 5 31819
+ 17 30421
= 31824 25
spec 56 11890 3714
refl 31823
law 31827
subst 31825 31819 11890 31826 31828
+ 1 30421
= 31821 31830
refl 31820
law 31832
subst 31831 240 5 6080 31833
subst 31822 31823 31737 31829 31834
spec 30441 11890 30442
subst 31818 31820 31737 31835 31836
refl 31749
law 31838
subst 31817 31747 31737 31837 31839
subst 31753 31754 31741 31815 31840
spec 8105 31737 8106
subst 31740 31749 31741 31841 31842
subst 31740 31741 31734 31746 31843
* 4554 909
* 7531 25304
= 31846 8103
= 25304 1
* 4552 5
* 4554 17
= 31850 1
+ 240 69
+ 6026 421
= 31853 1
+ 5 69
+ 17 421
= 31856 25
refl 31855
law 31858
subst 31857 69 11890 14569 31859
= 31853 31298
refl 31852
law 31862
subst 31861 240 5 6080 31863
subst 31854 31855 31737 31860 31864
= 30511 30514
spec 4055 17 4056
spec 31866 5 31867
subst 31851 31852 31737 31865 31868
= 25304 8109
refl 909
law 31871
subst 31870 168 4552 4624 31872
subst 31848 31849 31737 31869 31873
refl 31845
law 31875
subst 31847 909 31737 31874 31876
* 1 25304
= 31727 31878
subst 31879 373 4554 8132 31730
subst 31736 31845 31738 31877 31880
subst 31736 31738 31734 31844 31881
subst 31735 31726 31734 31882 31730
* 4552 8082
* 4554 15887
= 31885 1
+ 11890 31273
+ 8082 31887
+ 11900 31367
+ 15887 31889
= 31890 1
+ 2812 31887
+ 5 31892
+ 4547 31889
+ 17 31894
= 31895 25
= 31894 1
+ 11890 31758
+ 4547 31367
+ 11900 31899
= 31900 11905
refl 31898
law 31902
subst 31901 31758 31732 31759 31903
+ 4547 11905
+ 11900 7942
= 31905 31906
+ 869 8
+ 869 1
+ 5 31909
= 31908 31910
all 31911
spec 34 2812 3714
spec 31912 11890 31913
spec 31907 31273 31914
subst 31897 31898 31733 31904 31915
refl 31893
law 31917
subst 31896 31892 31733 31916 31918
spec 15890 31887 15895
subst 31891 31893 31734 31919 31920
* 51 8082
* 17 8082
+ 31922 31923
* 51 15887
* 112 15887
+ 31925 31926
= 31927 1
+ 8082 31923
+ 15887 31926
= 31930 15888
= 31926 1
+ 69 31403
* 112 4547
+ 421 31934
= 31935 1
+ 11890 31403
+ 11900 31934
= 31938 11905
= 31934 1
* 11890 112
spec 14556 112 14562
* 421 127
= 31943 4353
refl 31413
law 31945
subst 31944 69 11890 14569 31946
= 1 31943
spec 14576 112 14579
subst 31948 31413 31403 31949 31946
subst 31940 31413 31941 31947 31950
subst 31940 31941 31273 31942 31951
refl 31937
law 31953
subst 31939 31403 31273 31952 31954
+ 1 31934
= 31935 31956
refl 31933
law 31958
subst 31957 69 11890 14569 31959
subst 31936 31937 31887 31955 31960
* 112 25
+ 421 328
= 31962 31963
spec 15179 5 15180
spec 31964 2812 31965
subst 31932 31933 31887 31961 31966
refl 31929
law 31968
subst 31931 31923 31887 31967 31969
+ 1 31926
= 31927 31971
= 31925 1
+ 240 31085
* 51 4547
+ 6026 31975
= 31976 1
+ 5 31085
+ 17 31975
= 31979 25
spec 56 2812 3714
refl 31978
law 31982
subst 31980 31085 2812 31981 31983
+ 1 31975
= 31976 31985
refl 31974
law 31987
subst 31986 240 5 6080 31988
subst 31977 31978 8082 31984 31989
spec 30441 2812 30442
subst 31973 31974 8082 31990 31991
refl 31924
law 31993
subst 31972 31922 8082 31992 31994
subst 31928 31929 31888 31970 31995
spec 31866 8082 31867
subst 31886 31924 31888 31996 31997
subst 31886 31888 31734 31921 31998
* 4552 2471
* 4554 7867
= 32001 30511
refl 32000
law 32003
subst 32002 2471 8082 8136 32004
* 1 7867
= 31723 32006
refl 31717
law 32008
subst 32007 168 4552 4624 32009
subst 31725 32000 31884 32005 32010
subst 31725 31884 31734 31999 32011
subst 31725 31734 31726 31883 32012
subst 31725 31726 25537 31731 32013
subst 31724 31717 25537 32014 32009
* 27521 1
= 32016 31599
= 1 31720
= 31720 1
* 584 373
* 32020 25537
* 591 633
* 32022 27521
* 1 27521
= 32023 32024
spec 13087 373 13088
refl 32021
law 32027
subst 32025 32020 25537 32026 32028
= 1 32023
* 32022 1
* 591 643
= 32031 32032
spec 17997 373 17998
spec 32033 25537 32034
subst 32030 32021 31718 32035 32028
subst 32019 32021 31548 32029 32036
refl 31718
law 32038
subst 32018 31718 31548 32037 32039
refl 31549
law 32041
subst 32017 31548 31718 32040 32042
subst 31722 25537 31717 32015 32043
* 7867 1
* 26620 32045
* 31723 13086
= 32046 32047
* 26666 59
* 640 16296
= 32049 32050
all 32051
* 13652 59
* 1476 70
= 32053 32054
all 32055
all 32056
spec 427 168 3714
spec 32057 584 32058
spec 32052 2471 32059
spec 32048 31582 32060
subst 31716 31719 31549 32044 32061
refl 31603
law 32063
subst 31715 31603 31549 32062 32064
refl 31597
law 32066
subst 31714 31549 31603 32065 32067
subst 31602 31605 31588 31712 32068
+ 31594 1
= 31595 32070
refl 31593
law 32072
subst 32071 31547 31550 3714 32073
subst 31596 31597 31588 32069 32074
+ 31575 1
* 27522 32076
+ 31594 31690
= 32077 32078
* 31564 8
+ 31565 31696
= 32080 32081
all 32082
spec 74 25538 3714
spec 32083 31583 32084
spec 32079 1 32085
subst 31591 31593 31588 32075 32086
mp 31589 31590 32087
intro 32088
mp 31581 31585 32089
intro 32090
mp 31573 3714 32091
intro 32092
gen 32093
mp 31553 31562 32094
intro 32095
dne 32096
mp 31546 3714 32097
intro 32098
gen 32099
mp 31471 31537 32100
intro 32101
dne 32102
mp 31468 3714 32103
intro 32104
gen 32105
mp 450 3714 32106
intro 32107
dne 32108
intro 32109
intro 32110
intro 32111
intro 32112
gen 32113
gen 32114
gen 32115
gen 32116
mp 473 31458 32117
intro 32118
* 4698 69
= 32120 1
* 112 83
* 112 69
* 127 32123
= 32124 1
* 112 22952
* 146 148
= 1 32127
spec 31790 70 31791
refl 423
law 32130
subst 32128 423 32126 32129 32131
= 32124 6664
= 32123 1
* 17 148
= 1 32135
= 32135 1
= 32135 70
refl 22952
law 32139
subst 32138 70 8109 15154 32140
subst 32137 31401 31269 31422 32141
subst 32136 22952 31269 32142 32140
* 17 64
= 31760 1
* 1 69
= 31769 59
refl 32146
law 32148
subst 32147 69 11890 14569 32149
* 8109 5
spec 15148 5 15149
* 70 5
= 31781 8109
refl 32153
law 32155
subst 32154 70 8109 15154 32156
= 1 31781
spec 14559 5 15159
subst 32158 32153 32144 32159 32156
subst 32145 32153 32151 32157 32160
subst 32145 32151 32146 32152 32161
subst 32145 32146 31269 32150 32162
= 32123 328
refl 83
law 32165
subst 32164 59 64 22989 32166
subst 32134 32144 31269 32163 32167
subst 32134 31269 22952 32143 32168
refl 32122
law 32170
subst 32133 83 22952 32169 32171
subst 32125 32126 423 32132 32172
spec 30359 59 30360
subst 32121 32122 423 32173 32174
gen 32175
gen 32176
gen 32177
gen 32178
mp 428 32119 32179
intro 32180
spec 236 1 3714
mp 235 32182 3714
* 17 30937
s 32184
= 1503 32185
imp 32186 89
all 32187
imp 32188 89
s 59
* 6 32190
= 32191 414
spec 32187 32190 3714
s 64
* 193 32194
* 1 1
* 1 32196
s 32197
= 32195 32198
subst 4509 5 193 3714 4511
* 6 5
s 32201
* 25770 32202
= 32203 1
+ 32196 32197
+ 32196 32205
+ 32196 32206
+ 1 32207
+ 1 32208
+ 1 32209
+ 51 32210
+ 51 32211
* 193 193
* 193 32213
s 32214
* 6 6
* 6 32216
s 32217
= 1 32218
= 32218 1
+ 32211 51
+ 412 413
+ 412 32222
+ 412 32223
+ 5 32224
+ 5 32225
+ 5 32226
+ 51 32227
+ 32228 51
= 32229 1
+ 32210 51
+ 51 32231
+ 32227 51
+ 51 32233
= 32234 231
= 32233 1
+ 51 32209
+ 1 32237
spec 15734 32209 15736
+ 32209 51
+ 1 32240
+ 32226 51
+ 5 32242
= 32243 8
= 32242 1
+ 51 32208
+ 1 32246
spec 15734 32208 15736
+ 32208 51
+ 1 32249
+ 32225 51
+ 5 32251
= 32252 8
= 32251 1
+ 51 32207
+ 1 32255
spec 15734 32207 15736
+ 32207 51
+ 1 32258
+ 32224 51
+ 5 32260
= 32261 8
= 32260 1
+ 51 32206
+ 32196 32264
+ 412 231
+ 412 1
+ 51 32267
= 32266 32268
+ 30937 8
+ 30937 1
+ 5 32271
= 32270 32272
all 32273
spec 34 32196 3714
spec 32274 51 32275
spec 32269 32206 32276
+ 32206 51
+ 32196 32278
+ 32223 51
+ 412 32280
= 32281 32267
= 32280 1
+ 51 32205
+ 32196 32284
spec 32269 32205 32276
+ 32205 51
+ 32196 32287
+ 32222 51
+ 412 32289
= 32290 32267
= 32289 1
+ 51 32197
+ 32196 32293
spec 32269 32197 32276
+ 32197 51
+ 32196 32296
+ 413 51
+ 412 32298
= 32299 32267
+ 413 1
+ 1 413
= 32301 32302
spec 15 32197 3714
spec 32303 51 32304
refl 32297
law 32306
subst 32300 32296 32293 32305 32307
+ 32222 1
+ 412 32301
= 32309 32310
+ 30937 5
+ 32312 1
= 32313 32270
all 32314
spec 23 32196 3714
spec 32315 32197 32316
spec 32311 51 32317
subst 32292 32297 32294 32308 32318
subst 32292 32294 32284 32295 32319
refl 32288
law 32321
subst 32291 32287 32284 32320 32322
+ 32223 1
+ 412 32309
= 32324 32325
spec 32315 32205 32316
spec 32326 51 32327
subst 32283 32288 32285 32323 32328
subst 32283 32285 32264 32286 32329
refl 32279
law 32331
subst 32282 32278 32264 32330 32332
+ 32224 1
+ 412 32324
= 32334 32335
spec 32315 32206 32316
spec 32336 51 32337
subst 32263 32279 32265 32333 32338
subst 32263 32265 32255 32277 32339
refl 32259
law 32341
subst 32262 32258 32255 32340 32342
+ 32225 1
+ 5 32334
= 32344 32345
spec 22 32207 15746
spec 32346 51 32347
subst 32254 32259 32256 32343 32348
subst 32254 32256 32246 32257 32349
refl 32250
law 32351
subst 32253 32249 32246 32350 32352
+ 32226 1
+ 5 32344
= 32354 32355
spec 22 32208 15746
spec 32356 51 32357
subst 32245 32250 32247 32353 32358
subst 32245 32247 32237 32248 32359
refl 32241
law 32361
subst 32244 32240 32237 32360 32362
+ 32227 1
+ 5 32354
= 32364 32365
spec 22 32209 15746
spec 32366 51 32367
subst 32236 32241 32238 32363 32368
subst 32236 32238 32211 32239 32369
refl 32232
law 32371
subst 32235 32231 32211 32370 32372
+ 32228 1
+ 51 32364
= 32374 32375
spec 3928 32210 3929
spec 32376 51 32377
subst 32230 32232 32212 32373 32378
s 32211
= 1 32229
+ 32211 0
s 32382
+ 32228 0
s 32384
= 32385 193
add0 32211
law 32387
refl 32383
law 32389
subst 32386 32382 32211 32388 32390
addS 32211 0
law 32392
subst 32230 32383 32380 32391 32393
refl 32221
law 32395
subst 32381 32221 32380 32394 32396
= 32218 193
= 32217 1
+ 1 32196
+ 1 32400
+ 51 32401
* 231 32402
+ 5 412
+ 5 32404
+ 51 32405
* 3924 32406
= 32407 1
+ 1 32206
+ 32402 32409
+ 5 32223
+ 32406 32411
= 32412 1
+ 32401 32409
+ 51 32414
+ 32405 32411
+ 51 32416
= 32417 231
= 32416 1
+ 32400 32409
+ 1 32420
+ 32404 32411
+ 5 32422
= 32423 8
= 32422 1
+ 32196 32409
+ 1 32426
+ 412 32411
+ 5 32428
= 32429 8
+ 412 8
+ 5 32267
= 32431 32432
spec 32274 1 32275
spec 32433 32206 32434
refl 32427
law 32436
subst 32430 32426 32208 32435 32437
+ 32404 1
= 32439 32432
spec 22 32196 15746
spec 32440 32409 32441
subst 32425 32427 32209 32438 32442
refl 32421
law 32444
subst 32424 32420 32209 32443 32445
+ 32405 1
+ 5 32439
= 32447 32448
spec 22 32400 15746
spec 32449 32409 32450
subst 32419 32421 32210 32446 32451
refl 32415
law 32453
subst 32418 32414 32210 32452 32454
+ 32406 1
+ 51 32447
= 32456 32457
spec 3928 32401 3929
spec 32458 32409 32459
subst 32413 32415 32211 32455 32460
* 51 32402
* 1 32402
+ 32462 32463
* 51 32406
* 5 32406
+ 32465 32466
= 32467 1
+ 32402 32463
+ 32406 32466
= 32470 32456
= 32466 1
* 1 32401
+ 52 32473
* 5 32405
+ 2844 32475
= 32476 1
+ 1 32473
+ 5 32475
= 32479 8
= 32475 1
* 1 32400
+ 32196 32482
* 5 32404
+ 412 32484
= 32485 32267
* 5 8
+ 412 59
= 32487 32488
spec 73 1 15200
spec 32489 32196 32490
refl 32483
law 32492
subst 32486 32482 32205 32491 32493
spec 32489 32400 32490
subst 32481 32483 32206 32494 32495
refl 32478
law 32497
subst 32480 32473 32206 32496 32498
+ 1 32475
= 32476 32500
refl 32474
law 32502
subst 32501 52 1 15193 32503
subst 32477 32478 32409 32499 32504
spec 15199 32401 15201
subst 32472 32474 32409 32505 32506
refl 32469
law 32508
subst 32471 32463 32409 32507 32509
+ 1 32466
= 32467 32511
= 32465 1
* 51 32401
+ 4014 32514
* 51 32405
+ 4014 32516
= 32517 1
+ 51 32514
+ 51 32516
= 32520 231
= 32516 1
* 51 32400
+ 55 32523
* 51 32404
+ 240 32525
= 32526 1
+ 1 32523
+ 5 32525
= 32529 8
= 32525 1
* 51 32196
+ 55 32532
* 51 412
+ 240 32534
= 32535 1
+ 1 32532
+ 5 32534
= 32538 8
spec 56 32196 3714
refl 32537
law 32541
subst 32539 32532 32196 32540 32542
+ 1 32534
= 32535 32544
refl 32533
law 32546
subst 32545 55 1 4140 32547
subst 32536 32537 32400 32543 32548
spec 4035 1 4036
spec 4034 32196 32550
subst 32531 32533 32400 32549 32551
refl 32528
law 32553
subst 32530 32523 32400 32552 32554
+ 1 32525
= 32526 32556
refl 32524
law 32558
subst 32557 55 1 4140 32559
subst 32527 32528 32401 32555 32560
spec 4034 32400 32550
subst 32522 32524 32401 32561 32562
refl 32519
law 32564
subst 32521 32514 32401 32563 32565
+ 1 32516
= 32517 32567
refl 32515
law 32569
subst 32568 4014 51 4019 32570
subst 32518 32519 32402 32566 32571
spec 4031 32401 4037
subst 32513 32515 32402 32572 32573
refl 32464
law 32575
subst 32512 32462 32402 32574 32576
subst 32468 32469 32410 32510 32577
spec 4055 1 4056
spec 4054 32402 32579
subst 32408 32464 32410 32578 32580
subst 32408 32410 32211 32461 32581
* 231 32213
* 3924 32216
= 32584 4052
= 32216 1
* 231 231
* 3924 3924
= 32588 1
+ 231 32400
spec 3927 32400 31508
* 1 231
+ 4029 32592
* 51 3924
* 5 3924
+ 32594 32595
= 32596 1
+ 231 32592
+ 3924 32595
= 32599 3925
= 32595 1
+ 52 32196
+ 2844 412
+ 1 412
= 32603 32604
refl 32602
law 32606
subst 32605 52 1 15193 32607
spec 15199 1 15201
subst 32601 32602 32400 32608 32609
refl 32598
law 32611
subst 32600 32592 32400 32610 32612
+ 1 32595
= 32596 32614
= 32594 1
+ 4014 240
= 32617 1
+ 51 55
+ 51 240
= 32620 231
refl 32619
law 32622
subst 32621 55 1 4140 32623
+ 1 240
= 32617 32625
refl 4030
law 32627
subst 32626 4014 51 4019 32628
subst 32618 32619 231 32624 32629
spec 4031 1 4037
subst 32616 4030 231 32630 32631
refl 32593
law 32633
subst 32615 4029 231 32632 32634
subst 32597 32598 32590 32613 32635
spec 4054 231 32579
subst 32589 32593 32590 32636 32637
subst 32589 32590 32402 32591 32638
* 231 193
* 3924 6
= 32641 4052
refl 32640
law 32643
subst 32642 193 231 31526 32644
* 1 6
= 32216 32646
refl 32213
law 32648
subst 32647 193 231 31526 32649
subst 32586 32640 32587 32645 32650
subst 32586 32587 32402 32639 32651
refl 32583
law 32653
subst 32585 32213 32402 32652 32654
* 1 32216
= 32217 32656
refl 32214
law 32658
subst 32657 193 231 31526 32659
subst 32399 32583 32403 32655 32660
subst 32399 32403 32211 32582 32661
refl 32215
law 32663
subst 32398 32214 32211 32662 32664
subst 32220 32380 32221 32397 32665
subst 32220 32221 32212 32379 32666
subst 32219 32215 32212 32667 32664
+ 51 32400
* 3922 32669
+ 51 3924
+ 51 32404
* 32671 32672
= 32673 1
+ 1 32409
+ 51 32675
+ 32669 32676
+ 5 32411
+ 51 32678
+ 32672 32679
= 32680 1
+ 32400 32676
+ 51 32682
+ 32404 32679
+ 51 32684
= 32685 231
= 32684 1
+ 32196 32676
+ 1 32688
+ 412 32679
+ 5 32690
= 32691 8
= 32690 1
+ 32196 32675
+ 51 32694
+ 412 32678
+ 51 32696
= 32697 231
= 32696 1
spec 32433 32409 32434
subst 32699 32427 32209 32438 32700
refl 32695
law 32702
subst 32698 32694 32209 32701 32703
spec 32269 32675 32276
subst 32693 32695 32237 32704 32705
refl 32689
law 32707
subst 32692 32688 32237 32706 32708
spec 32440 32676 32441
subst 32687 32689 32238 32709 32710
subst 32687 32238 32211 32239 32711
refl 32683
law 32713
subst 32686 32682 32211 32712 32714
+ 32672 1
+ 51 32439
= 32716 32717
spec 3928 32400 3929
spec 32718 32676 32719
subst 32681 32683 32212 32715 32720
* 51 32669
* 231 32669
+ 32722 32723
* 51 32672
* 3924 32672
+ 32725 32726
= 32727 1
+ 32669 32723
+ 32672 32726
= 32730 32716
= 32726 1
+ 1 32205
+ 32669 32733
+ 5 32222
+ 32672 32735
= 32736 1
+ 32400 32733
+ 51 32738
+ 32404 32735
+ 51 32740
= 32741 231
= 32740 1
+ 32196 32733
+ 1 32744
+ 412 32735
+ 5 32746
= 32747 8
spec 32433 32205 32434
refl 32745
law 32750
subst 32748 32744 32409 32749 32751
spec 32440 32733 32441
subst 32743 32745 32675 32752 32753
refl 32739
law 32755
subst 32742 32738 32675 32754 32756
spec 32718 32733 32719
subst 32737 32739 32676 32757 32758
* 1 32669
+ 32722 32760
* 5 32672
+ 32725 32762
= 32763 1
+ 32669 32760
+ 32672 32762
= 32766 32716
= 32762 1
+ 52 32482
+ 2844 32484
= 32770 1
+ 1 32482
+ 5 32484
= 32773 8
refl 32772
law 32775
subst 32774 32482 32205 32491 32776
+ 1 32484
= 32770 32778
refl 32769
law 32780
subst 32779 52 1 15193 32781
subst 32771 32772 32733 32777 32782
spec 15199 32400 15201
subst 32768 32769 32733 32783 32784
refl 32765
law 32786
subst 32767 32760 32733 32785 32787
+ 1 32762
= 32763 32789
= 32725 1
+ 4014 32523
+ 4014 32525
= 32793 1
+ 51 32523
+ 51 32525
= 32796 231
refl 32795
law 32798
subst 32797 32523 32400 32552 32799
= 32793 32556
refl 32792
law 32802
subst 32801 4014 51 4019 32803
subst 32794 32795 32669 32800 32804
spec 4031 32400 4037
subst 32791 32792 32669 32805 32806
refl 32761
law 32808
subst 32790 32722 32669 32807 32809
subst 32764 32765 32734 32788 32810
spec 4054 32669 32579
subst 32732 32761 32734 32811 32812
subst 32732 32734 32676 32759 32813
refl 32729
law 32815
subst 32731 32723 32676 32814 32816
+ 1 32726
= 32727 32818
refl 32724
law 32820
subst 32819 32722 32669 32807 32821
subst 32728 32729 32677 32817 32822
* 32671 1
+ 55 4052
= 32824 32825
spec 4055 231 4056
spec 32826 32669 32827
subst 32674 32724 32677 32823 32828
subst 32674 32677 32212 32721 32829
* 193 1
s 32831
* 3922 32832
* 32671 32202
= 32834 32824
= 32202 1
+ 32400 51
+ 32404 51
= 32838 1
+ 51 32196
+ 1 32840
spec 15734 32196 15736
+ 32196 51
+ 1 32843
+ 412 51
+ 5 32845
= 32846 8
= 32267 32604
spec 15 32196 3714
spec 32848 51 32849
refl 32844
law 32851
subst 32847 32843 32840 32850 32852
spec 32440 51 32441
subst 32839 32844 32841 32853 32854
subst 32839 32841 32669 32842 32855
s 32400
= 1 32838
+ 32400 0
s 32859
+ 32404 0
s 32861
= 32862 193
add0 32400
law 32864
refl 32860
law 32866
subst 32863 32859 32400 32865 32867
addS 32400 0
law 32869
subst 32839 32860 32857 32868 32870
refl 32837
law 32872
subst 32858 32837 32857 32871 32873
= 32202 193
= 32201 1
* 231 1
* 3924 5
= 32878 1
+ 55 32196
+ 240 412
= 32881 32604
refl 32880
law 32883
subst 32882 55 1 4140 32884
spec 4054 1 32579
subst 32879 32880 32400 32885 32886
= 32201 64
refl 32831
law 32889
subst 32888 193 231 31526 32890
subst 32876 32877 32400 32887 32891
refl 32832
law 32893
subst 32875 32831 32400 32892 32894
subst 32836 32857 32837 32874 32895
subst 32836 32837 32669 32856 32896
refl 32833
law 32898
subst 32835 32832 32669 32897 32899
* 1 32202
= 32203 32901
s 193
= 25770 1
+ 231 51
+ 3924 51
= 32906 1
+ 51 7947
+ 51 6059
= 32909 231
refl 32908
law 32911
subst 32910 7947 231 31512 32912
spec 3927 51 31508
subst 32907 32908 3922 32913 32914
s 231
= 1 32906
+ 231 0
s 32918
+ 3924 0
s 32920
= 32921 193
add0 231
law 32923
refl 32919
law 32925
subst 32922 32918 231 32924 32926
addS 231 0
law 32928
subst 32907 32919 32916 32927 32929
refl 32905
law 32931
subst 32917 32905 32916 32930 32932
= 25770 193
refl 32903
law 32935
subst 32934 193 231 31526 32936
subst 32904 32916 32905 32933 32937
subst 32904 32905 3922 32915 32938
* 32903 32832
refl 32940
law 32941
subst 32902 32903 3922 32939 32942
subst 32204 32833 32670 32900 32943
subst 32204 32670 32212 32830 32944
subst 32204 32212 32215 32668 32945
subst 32199 193 5 32200 32946
mp 32192 32193 32947
intro 32948
mp 32189 3714 32949
intro 32950
gen 32951
mp 196 32183 32952
intro 32953
dne 32954
intro 32955
gen 32956
mp 420 32181 32957
intro 32958
imp 400 89
all 32960
= 27886 17
imp 32962 89
all 32963
imp 32964 89
imp 32965 89
imp 688 32966
imp 32967 89
imp 32968 89
all 32969
imp 32970 89
* 193 5
spec 390 32972 3714
spec 32971 17 32973
imp 696 89
all 32975
imp 32976 89
spec 32975 1 3714
imp 27893 696
* 453 1
+ 32980 5
= 32981 584
imp 32982 89
all 32983
imp 32984 89
imp 32985 89
imp 25269 32986
imp 32987 89
imp 32988 25278
all 32989
= 393 591
imp 32991 89
all 32992
imp 32993 89
imp 32994 89
imp 264 32995
imp 32996 89
= 591 266
imp 32998 89
all 32999
imp 33000 89
imp 33001 89
imp 264 33002
imp 33003 89
imp 32997 33004
all 33005
all 33006
spec 404 112 3714
spec 33007 17 33008
spec 32990 5 33009
spec 32979 1 33010
mp 400 33011 3714
mp 273 32978 33012
intro 33013
mp 32977 3714 33014
intro 33015
gen 33016
mp 32961 32974 33017
intro 33018
dne 33019
gen 33020
gen 33021
gen 33022
mp 411 32959 33023
intro 33024
mp 399 3714 28032
intro 33026
dne 33027
mp 264 3714 33028
mp 397 3714 3714
intro 33030
intro 33031
mp 399 3714 33032
intro 33033
dne 33034
spec 536 1 3714
= 1 28045
subst 33037 393 127 3714 28053
subst 11927 393 266 28054 33038
mp 267 33036 33039
intro 33040
mp 538 3714 33041
intro 33042
gen 33043
mp 396 33035 33044
intro 33045
dne 33046
mp 270 33029 33047
intro 33048
intro 33049
gen 33050
gen 33051
gen 33052
gen 33053
mp 405 33025 33054
intro 33055
= 379 168
imp 33057 89
all 33058
imp 33059 89
imp 33060 89
imp 377 33061
imp 33062 89
imp 33063 89
all 33064
imp 33065 89
imp 389 33066
all 33067
= 7 168
imp 33069 89
all 33070
imp 33071 89
+ 1503 5
= 33073 0
imp 33074 89
all 33075
imp 33076 89
imp 33077 89
imp 33072 33078
imp 33079 89
imp 33080 89
all 33081
imp 33082 89
ind 389
+ 58 0
= 33085 0
imp 33086 89
all 33087
imp 33088 89
imp 33089 89
imp 314 33090
imp 33091 89
spec 33081 0 3714
mp 314 3714 31473
* 193 0
+ 33095 0
= 33096 0
spec 33087 0 3714
* 6 0
+ 33099 0
= 33100 1
mul0 193
law 33102
add0 33095
law 33104
subst 33101 33095 0 33103 33105
mp 33097 33098 33106
intro 33107
mp 33089 33094 33108
intro 33109
mp 33092 33093 33110
intro 33111
mp 33083 33084 33112
+ 643 5
= 33114 373
imp 33115 89
all 33116
imp 33117 89
imp 33118 89
imp 20303 33119
imp 33120 89
imp 33121 89
all 33122
imp 33123 89
mp 383 3714 3714
intro 33125
intro 33126
mp 385 3714 33127
intro 33128
dne 33129
+ 21143 5
= 33131 633
imp 33132 89
all 33133
imp 33134 89
imp 33135 89
imp 30698 33136
imp 33137 89
imp 33138 89
all 33139
imp 33140 89
= 6 373
imp 33142 89
= 5093 633
imp 33144 89
all 33145
imp 33146 89
+ 643 168
= 33148 373
imp 33149 89
all 33150
imp 33151 89
imp 33152 89
imp 33147 33153
imp 33154 89
spec 33139 6 3714
imp 6053 89
imp 33157 19862
imp 5560 33158
spec 210 6 3714
spec 33159 373 33160
mp 27288 33161 3714
mp 33143 33162 3714
mp 33147 3714 33163
+ 378 6
= 33165 168
spec 33150 1 3714
+ 640 168
= 33168 1
s 379
s 28075
= 33171 193
refl 33170
law 33173
subst 33172 379 17 3714 33174
addS 378 5
law 33176
subst 33169 33170 168 33175 33177
mp 33166 33167 33178
intro 33179
mp 33152 33164 33180
intro 33181
mp 33155 33156 33182
intro 33183
mp 33141 3714 33184
intro 33185
+ 643 0
= 33187 373
imp 33188 89
all 33189
imp 33190 89
imp 33191 89
imp 21006 33192
imp 33193 89
spec 33139 0 3714
spec 314 112 3714
mp 21006 3714 33196
* 373 193
+ 33198 0
= 33199 168
spec 33189 193 3714
+ 28477 0
= 33202 1
+ 378 373
= 28323 1
+ 64 1
+ 64 168
= 33206 33207
= 1 633
= 1 168
refl 6
law 33211
subst 33210 6 373 3714 33212
refl 373
law 33214
subst 33209 373 6 33213 33215
+ 58 6
refl 33217
law 33218
subst 33208 6 373 33216 33219
subst 33205 33165 168 33178 33220
mulS 373 1
law 33222
add0 33198
law 33224
subst 33203 33198 33204 33223 33225
subst 33203 33204 168 33221 33226
mp 33200 33201 33227
intro 33228
mp 33191 33197 33229
intro 33230
mp 33194 33195 33231
intro 33232
mp 33141 3714 33233
intro 33234
mp 33143 33186 33235
intro 33236
dne 33237
mp 33141 3714 33238
intro 33239
gen 33240
mp 382 33130 33241
intro 33242
dne 33243
intro 33244
mp 385 3714 28214
intro 33246
dne 33247
mp 377 33245 33248
mp 33124 3714 33249
intro 33250
gen 33251
mp 388 3714 33252
intro 33253
dne 33254
intro 33255
gen 33256
mp 33068 33113 33257
gen 33258
mp 391 33056 33259
intro 33260
imp 19867 358
imp 235 33262
all 33263
imp 33264 362
imp 33265 89
imp 33266 89
imp 235 33267
imp 33268 89
imp 33269 89
all 33270
imp 33271 89
imp 370 33272
all 33273
imp 5890 358
imp 235 33275
all 33276
imp 33277 200
imp 33278 89
imp 33279 89
imp 235 33280
imp 33281 89
imp 33282 89
all 33283
imp 33284 89
ind 370
= 59 168
imp 33287 89
all 33288
imp 33289 89
imp 5890 33290
imp 235 33291
all 33292
imp 102 89
imp 33293 33294
imp 33295 89
imp 33296 89
imp 314 33297
imp 33298 89
spec 33283 193 3714
spec 181 0 3714
spec 6218 1 6219
spec 6217 0 33302
mp 235 33303 3714
mp 5890 33304 3714
mp 5751 33301 33305
intro 33306
dne 33307
intro 33308
intro 33309
gen 33310
mp 33293 3714 33311
mp 102 33312 5410
intro 33313
mp 33296 33094 33314
intro 33315
mp 33299 33300 33316
intro 33317
mp 33285 33286 33318
= 8 633
imp 33320 89
all 33321
imp 33322 89
imp 33323 358
imp 235 33324
all 33325
imp 33326 14103
imp 33327 89
imp 33328 89
imp 235 33329
imp 33330 89
imp 33331 89
all 33332
imp 33333 89
* 5 168
= 231 33335
imp 33336 89
all 33337
imp 33338 89
= 59 15582
imp 33340 89
all 33341
imp 33342 89
imp 19867 33343
imp 235 33344
all 33345
= 113 33335
imp 33347 89
all 33348
imp 33349 89
imp 33350 89
imp 33346 33351
imp 33352 89
imp 33353 89
imp 33339 33354
imp 33355 89
spec 33332 32646 3714
= 231 168
imp 33358 89
all 33359
imp 33360 89
spec 325 6 10647
mp 235 33362 3714
spec 314 5 3714
mp 33361 33363 33364
mp 33339 3714 33365
imp 33210 89
= 70 112
imp 33368 89
all 33369
imp 33370 89
= 70 148
imp 33372 89
all 33373
imp 33374 89
imp 33371 33375
spec 339 1 3714
spec 338 5 33377
spec 33376 168 33378
imp 436 488
imp 235 33380
spec 33381 1 3714
mp 235 33382 3714
spec 341 17 30820
spec 209 168 28564
mp 19867 33385 3714
mp 33367 33386 3714
mp 377 33384 33387
mp 354 33383 33388
mp 358 33379 33389
mp 33343 3714 33390
intro 33391
= 64 33335
spec 33341 5 3714
= 8109 15582
subst 4292 1 168 3714 4312
= 378 18230
spec 66 168 3714
spec 33397 5 33398
subst 33395 168 1 33396 33399
mp 33393 33394 33400
intro 33401
mp 33343 3714 33402
intro 33403
mp 33367 33392 33404
intro 33405
dne 33406
intro 33407
intro 33408
gen 33409
mp 33346 3714 33410
= 8 33335
imp 33412 89
all 33413
imp 33414 89
spec 8365 32646 11321
mp 121 33416 3714
spec 349 1 3714
spec 348 6 33418
mp 33361 33419 33364
mp 33415 33417 33420
mp 33350 33411 33421
intro 33422
mp 33353 33366 33423
intro 33424
mp 33356 33357 33425
intro 33426
intro 33427
mp 121 3714 3714
intro 33429
intro 33430
mp 363 3714 33431
intro 33432
dne 33433
mp 121 33428 33434
intro 33435
mp 361 3714 3714
intro 33437
intro 33438
mp 363 3714 33439
intro 33440
dne 33441
mp 361 33436 33442
intro 33443
mp 364 3714 3714
intro 33445
intro 33446
mp 366 3714 33447
intro 33448
dne 33449
mp 364 33444 33450
intro 33451
mp 366 3714 27250
intro 33453
dne 33454
mp 235 33452 33455
intro 33456
mp 367 33457 3714
mp 33334 3714 33458
intro 33459
gen 33460
mp 369 3714 33461
intro 33462
dne 33463
intro 33464
gen 33465
mp 33274 33319 33466
gen 33467
mp 372 33261 33468
intro 33469
+ 15644 1
= 33471 69
imp 33472 89
all 33473
imp 33474 89
= 25 15644
imp 33476 89
all 33477
imp 33478 89
= 113 10096
imp 33480 89
all 33481
imp 33482 89
+ 10096 1
= 33484 5
imp 33485 89
all 33486
imp 33487 89
imp 33488 121
imp 33483 33489
spec 8366 2844 8367
spec 33490 59 33491
= 5 2844
spec 11729 2844 11730
= 1 15644
refl 2844
law 33496
subst 33495 2844 5 7244 33497
mp 33493 33494 33498
mp 33479 33492 33499
= 33484 148
imp 33501 89
all 33502
imp 33503 89
imp 235 33504
imp 18814 33505
= 147 6127
imp 33507 89
all 33508
imp 33509 89
imp 108 33510
imp 20126 33511
all 33512
= 6092 148
imp 33514 89
all 33515
imp 33516 89
imp 108 33517
imp 9862 33518
all 33519
all 33520
spec 157 5 3714
spec 33521 5 33522
spec 33513 51 33523
spec 33506 1 33524
mp 6134 33525 6230
mp 235 33526 3714
mp 33475 33500 33527
intro 33528
gen 33529
gen 33530
mp 350 33470 33531
intro 33532
+ 4600 1
= 33534 6059
imp 33535 89
all 33536
imp 33537 89
= 7556 18
imp 33539 89
all 33540
imp 33541 89
imp 33542 8363
all 33543
spec 166 5 3714
spec 33544 1 33545
spec 164 51 33546
= 169 6059
imp 33548 89
all 33549
imp 33550 89
= 33534 168
imp 33552 89
all 33553
imp 33554 89
+ 4605 1
= 33556 373
imp 33557 89
all 33558
imp 33559 89
= 33556 5
imp 33561 89
all 33562
imp 33563 89
imp 5560 33564
imp 33560 33565
+ 7543 1
= 33567 17
imp 33568 89
all 33569
imp 33570 89
= 33567 5
imp 33572 89
all 33573
imp 33574 89
imp 108 33575
imp 33571 33576
all 33577
spec 125 6059 3714
spec 33578 6 33579
spec 33566 7947 33580
= 6059 6
imp 6064 33564
spec 110 6059 3714
spec 33583 6 33584
subst 33210 6 3924 6087 33212
subst 6064 3924 6 33586 6062
mp 33582 33585 33587
mp 33555 33581 33588
= 7 6059
imp 33590 89
all 33591
imp 33592 89
= 737 168
imp 33594 89
all 33595
imp 33596 89
imp 186 5560
imp 33597 33598
spec 6021 193 6023
spec 33599 7947 33600
mp 173 33601 3714
= 193 7947
imp 31511 186
spec 110 193 3714
spec 33604 7947 33605
subst 31513 7947 231 31512 31524
subst 31511 231 7947 33607 31526
mp 33603 33606 33608
mp 33593 33602 33609
mp 33551 33589 33610
mp 33538 33547 33611
intro 33612
gen 33613
gen 33614
mp 343 33533 33615
intro 33616
= 6664 421
imp 33618 89
all 33619
imp 33620 89
* 112 64
= 33622 69
spec 33619 64 3714
= 14587 1
* 328 5
= 14602 8109
refl 33626
law 33628
subst 33627 328 17 3714 33629
= 1 14602
spec 7448 5 7455
subst 33631 33626 33622 33632 33629
subst 33625 33626 69 33630 33633
mp 33623 33624 33634
intro 33635
mp 33621 3714 33636
intro 33637
gen 33638
mp 331 3714 33639
intro 33640
dne 33641
intro 33642
gen 33643
gen 33644
gen 33645
mp 340 33617 33646
intro 33647
+ 4014 1
= 33649 69
imp 33650 89
all 33651
imp 33652 89
= 231 4014
imp 33654 89
all 33655
imp 33656 89
= 33649 5
imp 33658 89
all 33659
imp 33660 89
imp 33661 235
imp 33657 33662
spec 6218 4014 6219
spec 33663 59 33664
= 51 4014
spec 8512 4014 8513
= 1 4014
refl 4014
law 33669
subst 33668 4014 51 4019 33670
mp 33666 33667 33671
mp 33657 33665 33672
= 33649 148
imp 33674 89
all 33675
imp 33676 89
imp 235 33677
imp 565 33678
= 18821 6127
imp 33680 89
all 33681
imp 33682 89
imp 108 33683
imp 432 33684
all 33685
spec 18829 5 18830
spec 33686 51 33687
spec 33679 1 33688
mp 319 33689 3714
mp 235 33690 3714
mp 33653 33673 33691
intro 33692
intro 33693
gen 33694
gen 33695
mp 327 33648 33696
intro 33697
imp 97 314
spec 175 0 3714
spec 33699 1 33700
mp 97 33701 5744
gen 33702
mp 315 33698 33703
intro 33704
s 6022
+ 33706 1
= 33707 280
imp 33708 89
all 33709
imp 33710 89
+ 285 6022
= 51 33712
imp 33713 89
all 33714
imp 33715 89
imp 33716 89
imp 33711 33717
imp 33718 89
imp 26095 33719
imp 258 33720
all 33721
all 33722
imp 33723 26107
imp 33724 89
imp 33725 89
imp 26088 33726
imp 33727 89
imp 33728 89
all 33729
imp 33730 89
spec 307 51 3714
+ 7955 1
= 33733 26147
imp 33734 89
all 33735
imp 33736 89
+ 26152 2812
= 51 33738
imp 33739 89
all 33740
imp 33741 89
imp 33742 89
imp 33737 33743
imp 33744 89
imp 26145 33745
imp 258 33746
all 33747
all 33748
imp 33749 26165
imp 33750 89
imp 33751 89
imp 26130 33752
imp 33753 89
spec 33729 51 3714
mp 33749 3714 26233
mp 26130 33756 26218
intro 33757
mp 33751 26219 33758
intro 33759
mp 33754 33755 33760
intro 33761
mp 33731 33732 33762
intro 33763
gen 33764
mp 310 33705 33765
intro 33766
mp 235 6635 3714
mp 5049 33768 6642
intro 33769
mp 192 19369 33770
intro 33771
gen 33772
mp 237 33767 33773
intro 33774
= 221 220
* 112 193
= 220 33777
imp 33778 19906
imp 1870 33779
= 33777 221
= 112 5
imp 33781 33782
imp 8363 33783
all 33784
spec 226 5 3714
spec 33785 17 33786
spec 33780 1 33787
mp 447 33788 14107
* 112 6
= 1 33790
refl 220
law 33792
subst 33791 220 221 3714 33793
mp 33776 33789 33794
subst 4509 5 17 33795 4511
mp 37 3714 33796
intro 33797
= 33777 220
imp 33799 13566
imp 132 33800
* 127 193
= 33802 221
= 127 5
imp 33803 33804
imp 5072 33805
all 33806
spec 226 17 3714
spec 33807 5 33808
spec 33801 1 33809
mp 117 33810 3714
mp 222 33811 3714
mp 37 3714 33812
intro 33813
mp 14092 33798 33814
intro 33815
dne 33816
intro 33817
gen 33818
gen 33819
gen 33820
mp 230 33775 33821
intro 33822
= 32646 0
= 127 128
= 1 8118
refl 4610
law 33827
subst 33826 4610 112 8122 33828
subst 33825 0 1 6642 33829
subst 13083 113 17 3714 33830
intro 33831
= 33206 0
= 11891 0
imp 33834 191
spec 218 64 3714
spec 33835 1 33836
+ 11890 5
= 33838 1
= 1 33335
mulS 1 5
law 33841
refl 32646
law 33843
subst 33840 32646 33206 33842 33844
subst 33839 32646 0 3714 33845
mp 33833 33837 33846
mp 191 33832 33847
intro 33848
+ 33790 32646
+ 33790 0
= 33850 33851
+ 1 33335
= 33853 18373
= 33335 0
imp 33854 33855
+ 1 15582
= 33857 13
= 15582 5
imp 33858 33859
all 33860
spec 46 32646 3714
spec 33861 0 33862
spec 33856 33790 33863
+ 4544 33335
= 33865 1
* 113 6
* 7555 168
= 33868 1
* 17 6
* 112 168
= 33871 1
+ 4544 0
= 1 33873
add0 33790
law 33875
refl 33851
law 33877
subst 33874 33851 33790 33876 33878
= 1 4544
refl 33790
law 33881
subst 33880 33790 33870 3714 33882
subst 33872 33790 33851 33879 33883
= 33868 2472
refl 33867
law 33886
subst 33885 113 17 3714 33887
subst 33869 33870 33851 33884 33888
+ 2812 112
+ 64 33890
+ 1 33891
= 1 33868
* 4601 3924
* 15676 4552
= 33895 1
+ 1 64
+ 33897 33890
+ 31737 1
+ 5 11891
= 33899 33900
spec 22 64 15746
spec 33901 33890 33902
* 1 3924
* 112 3924
+ 33904 33905
* 5 4552
+ 33907 4553
= 33908 1
+ 33897 33905
+ 31737 4553
= 33911 33899
= 4553 1
+ 112 2812
spec 8113 2812 8114
+ 10096 148
= 4563 1
+ 112 148
= 4567 128
refl 33918
law 33920
subst 33919 148 2812 7949 33921
= 4563 8097
refl 33916
law 33924
subst 33923 10096 112 10103 33925
subst 33917 33918 33914 33922 33926
spec 10115 5 10121
subst 33913 33916 33914 33927 33928
subst 33913 33914 33890 33915 33929
refl 33910
law 33931
subst 33912 33905 33890 33930 33932
+ 1 4553
= 33908 33934
= 33907 1
+ 52 64
+ 2844 11890
+ 1 11890
= 33938 33939
refl 33937
law 33941
subst 33940 52 1 15193 33942
spec 15199 5 15201
subst 33936 33937 33897 33943 33944
refl 33906
law 33946
subst 33935 33904 33897 33945 33947
subst 33909 33910 33898 33933 33948
spec 15705 3924 15707
subst 33896 33906 33898 33949 33950
subst 33896 33898 33892 33903 33951
* 4601 6
* 15676 168
= 33954 15703
refl 33953
law 33956
subst 33955 6 3924 6087 33957
subst 33885 113 4601 15770 33887
subst 33869 33953 33894 33958 33959
subst 33869 33894 33892 33952 33960
subst 33893 33867 33892 33961 33887
+ 33890 33897
+ 4548 31737
= 33964 1
+ 64 112
+ 1 33966
+ 2812 33967
+ 11890 127
+ 5 33969
+ 4547 33970
= 33971 1
+ 2812 33966
+ 1 33973
+ 4547 33969
+ 5 33975
= 33976 8
+ 4547 11891
+ 11890 7942
= 33978 33979
spec 31912 64 31913
spec 33980 112 33981
refl 33974
law 33983
subst 33977 33973 33891 33982 33984
spec 31912 1 31913
spec 30970 33966 33986
subst 33972 33974 33892 33985 33987
+ 112 33897
+ 2812 33989
+ 127 31737
+ 4547 33991
= 33992 7942
= 33991 1
+ 112 64
+ 1 33995
+ 127 11890
+ 5 33997
= 33998 8
spec 8113 64 8114
refl 33996
law 34001
subst 33999 33995 33966 34000 34002
spec 7538 64 29550
subst 33994 33996 33967 34003 34004
refl 33990
law 34006
subst 33993 33989 33967 34005 34007
+ 4548 1
+ 4547 128
= 34009 34010
+ 869 5
+ 34012 1
= 34013 31908
all 34014
spec 23 2812 3714
spec 34015 112 34016
spec 34011 33897 34017
subst 33965 33990 33968 34008 34018
subst 33965 33968 33892 33988 34019
+ 33890 32646
+ 4548 33335
= 34022 34009
= 33335 1
= 33335 59
subst 34025 6 3924 6087 33844
subst 34024 33904 33897 33945 34026
refl 34021
law 34028
subst 34023 32646 33897 34027 34029
= 33865 33853
= 4544 1
= 4544 6664
subst 34033 6 3924 6087 33882
subst 34032 33905 33890 33930 34034
refl 33850
law 34036
subst 34031 33790 33890 34035 34037
subst 33866 34021 33963 34030 34038
subst 33866 33963 33892 34020 34039
subst 33866 33892 33867 33962 34040
subst 33866 33867 33851 33889 34041
mp 33852 33864 34042
mp 33824 33849 34043
mp 13566 3714 34044
intro 34045
gen 34046
mp 116 3714 34047
intro 34048
dne 34049
intro 34050
intro 34051
gen 34052
gen 34053
gen 34054
mp 227 33823 34055
intro 34056
+ 5 193
= 34058 0
= 193 0
imp 34059 34060
imp 217 34061
all 34062
= 18373 0
imp 34064 990
ind 217
mp 34065 34066 18391
= 9 0
nz 8
law 34069
s 18
= 34071 1
+ 17 6
= 1 34073
addS 5 1
law 34075
refl 34058
law 34077
subst 34074 34058 9 34076 34078
subst 34072 34058 0 3714 34079
mp 34068 34070 34080
intro 34081
dne 34082
intro 34083
intro 34084
gen 34085
mp 34063 34067 34086
gen 34087
mp 219 34057 34088
intro 34089
spec 25751 1 25752
mp 108 34091 3714
mp 187 34092 3714
mp 186 25138 34093
mp 204 34094 3714
mp 20429 25134 34095
intro 34096
dne 34097
intro 34098
intro 34099
gen 34100
gen 34101
mp 215 34090 34102
intro 34103
spec 1863 1 3714
= 19918 1
= 1 133
refl 135
law 34108
subst 34107 135 17 3714 34109
subst 10155 17 135 34110 10533
= 19918 128
+ 112 193
+ 127 6
= 1 34114
= 34114 1
+ 127 3924
= 34117 1
+ 51 7555
= 34119 231
refl 7534
law 34121
subst 34120 113 4601 15770 34122
+ 127 231
+ 51 128
= 34124 34125
spec 29542 51 29543
spec 34126 1 34127
subst 34118 7534 15674 34123 34128
= 34114 128
refl 34113
law 34131
subst 34130 193 231 31526 34132
subst 34116 7533 15674 34129 34133
subst 34115 34113 15674 34134 34132
+ 4554 1
+ 7531 5
= 34137 1
+ 7531 1
= 34139 34125
spec 3928 112 3929
spec 34140 1 34141
subst 34138 7534 15674 34123 34142
= 19918 13
refl 737
law 34145
subst 34144 373 4554 8132 34146
subst 34106 34136 15674 34143 34147
subst 34106 15674 34113 34135 34148
subst 34112 193 5 32200 34149
subst 34106 135 17 34111 34150
mp 1828 34105 34151
intro 34152
mp 1865 3714 34153
intro 34154
gen 34155
mp 196 19370 34156
intro 34157
dne 34158
mp 1831 3714 34159
intro 34160
= 112 113
subst 34162 0 1 6642 7276
subst 10337 25 5 3714 34163
mp 37 3714 34164
intro 34165
dne 34166
mp 1831 3714 34167
intro 34168
mp 192 34161 34169
intro 34170
dne 34171
mp 1831 3714 34172
intro 34173
gen 34174
mp 107 3714 34175
intro 34176
dne 34177
intro 34178
intro 34179
gen 34180
gen 34181
mp 211 34104 34182
intro 34183
imp 1414 19835
all 34185
imp 206 34186
all 34187
imp 97 89
imp 34189 5890
all 34190
ind 206
mp 97 3714 5744
intro 34193
dne 34194
intro 34195
gen 34196
mp 34191 34192 34197
spec 175 1 3714
spec 174 17 34199
spec 14104 1 3714
= 634 6
imp 34202 89
all 34203
imp 34204 89
imp 707 34205
spec 175 17 3714
spec 34206 1 34207
mp 121 34208 3714
subst 6018 193 5 32200 34209
mp 1831 3714 34210
intro 34211
mp 362 34201 34212
mp 354 34200 34213
subst 33323 193 5 32200 34214
mp 19271 3714 34215
intro 34216
gen 34217
mp 196 19370 34218
intro 34219
dne 34220
mp 19835 3714 34221
intro 34222
spec 97 6 3714
subst 19867 0 1 6642 34224
mp 19835 3714 34225
intro 34226
mp 192 34223 34227
intro 34228
dne 34229
intro 34230
gen 34231
intro 34232
gen 34233
mp 34188 34198 34234
mp 207 34184 34235
intro 34236
imp 34060 89
= 6 193
imp 34239 89
all 34240
imp 34241 89
imp 34238 34242
imp 198 34243
all 34244
imp 990 89
= 0 193
imp 34247 89
all 34248
imp 34249 89
imp 34246 34250
ind 198
mp 990 3714 5058
intro 34253
dne 34254
intro 34255
mp 34251 34252 34256
= 193 193
spec 34240 1 3714
refl 193
law 34260
mp 34258 34259 34261
intro 34262
intro 34263
intro 34264
gen 34265
mp 34245 34257 34266
mp 199 34237 34267
intro 34268
spec 110 1 3714
spec 109 5 34270
subst 4509 5 1 3714 4511
mp 4292 34271 34272
mp 204 25139 34273
mp 20429 25134 34274
intro 34275
intro 34276
gen 34277
gen 34278
mp 190 34269 34279
intro 34280
nz 1
law 34282
= 34058 6065
+ 1 6
= 34285 18373
= 6 0
imp 34286 34287
+ 1 168
= 34289 13
= 168 5
imp 34290 34291
all 34292
spec 46 193 3714
spec 34293 0 34294
spec 34288 5 34295
= 34073 1
= 1 4608
refl 6065
law 34299
subst 34298 6065 5 6069 34300
subst 31487 5 6065 34301 3714
+ 17 3924
= 34303 1
+ 17 231
= 34305 31496
spec 29387 51 29388
spec 34306 1 34307
subst 34304 3926 31484 31494 34308
= 34073 25
subst 34310 193 231 31526 34078
subst 34297 15733 31484 34309 34311
subst 34297 31484 7 31506 34312
subst 34297 7 6065 34302 34313
mp 34284 34296 34314
mp 34060 34283 34315
mp 89 3714 34316
intro 34317
gen 34318
mp 179 3714 34319
intro 34320
dne 34321
intro 34322
gen 34323
mp 182 34281 34324
intro 34325
spec 33595 1 3714
+ 373 5
= 34328 193
= 1 135
refl 25
law 34331
subst 34330 25 5 3714 34332
subst 4509 5 25 34333 4511
= 34328 1
+ 51 42
s 25
s 135
= 1 34338
= 34338 1
+ 42 51
+ 5 112
+ 34342 51
= 34343 1
+ 1 4552
spec 15734 17 15736
+ 1 4600
+ 5 4605
= 34348 8
refl 34347
law 34350
subst 34349 4600 4552 4604 34351
+ 34342 1
= 34353 29385
spec 22 17 15746
spec 34354 51 34355
subst 34344 34347 34345 34352 34356
subst 34344 34345 34336 34346 34357
s 42
= 1 34343
+ 42 0
s 34361
+ 34342 0
s 34363
= 34364 193
add0 42
law 34366
refl 34362
law 34368
subst 34365 34361 42 34367 34369
addS 42 0
law 34371
subst 34344 34362 34359 34370 34372
refl 34341
law 34374
subst 34360 34341 34359 34373 34375
= 34338 193
spec 4602 1 4603
refl 34337
law 34379
subst 34377 25 42 34378 34380
subst 34340 34359 34341 34376 34381
subst 34340 34341 34336 34358 34382
subst 34339 34337 34336 34383 34380
+ 4554 5
= 34385 1
+ 51 135
= 34387 231
refl 31496
law 34389
subst 34388 25 42 34378 34390
= 34136 7534
spec 3928 17 3929
spec 34392 1 34393
subst 34386 31496 34336 34391 34394
= 34328 13
refl 169
law 34397
subst 34396 168 4552 4624 34398
subst 34335 31495 34336 34395 34399
subst 34335 34336 34337 34384 34400
subst 34329 25 5 34334 34401
mp 170 34327 34402
intro 34403
mp 33597 3714 34404
intro 34405
gen 34406
mp 107 3714 34407
intro 34408
dne 34409
intro 34410
gen 34411
gen 34412
mp 176 34326 34413
intro 34414
spec 130 1 3714
+ 113 5
= 34417 18
= 7556 113
= 7555 112
imp 34419 34420
= 9864 8
= 9863 5
imp 34422 34423
all 34424
spec 40 113 3714
spec 34425 17 34426
spec 34421 5 34427
+ 7555 17
= 34429 1
+ 1 34342
+ 133 5
= 1 34432
= 34432 1
+ 7495 5
= 34435 1
+ 5 4601
spec 32 112 29403
+ 17 7555
= 34439 25
refl 29385
law 34441
subst 34440 113 4601 15770 34442
+ 7495 1
+ 17 128
= 34444 34445
spec 15893 112 15894
spec 34446 1 34447
subst 34436 29385 34437 34443 34448
subst 34436 34437 34431 34438 34449
= 34432 13
spec 8113 5 8114
refl 159
law 34453
subst 34451 135 34342 34452 34454
subst 34434 34353 34431 34450 34455
subst 34433 159 34431 34456 34454
+ 4601 5
+ 15676 17
= 34459 1
+ 1 135
+ 5 133
= 34462 8
refl 34461
law 34464
subst 34463 135 34342 34452 34465
spec 15745 5 15747
subst 34460 34461 34431 34466 34467
= 34429 42
refl 34417
law 34470
subst 34469 113 4601 15770 34471
subst 34430 34458 34431 34468 34472
subst 34430 34431 159 34457 34473
subst 34430 159 18 3714 34474
mp 34418 34428 34475
mp 114 34416 34476
intro 34477
mp 132 3714 34478
intro 34479
gen 34480
mp 162 3714 34481
intro 34482
dne 34483
intro 34484
gen 34485
gen 34486
gen 34487
mp 167 34415 34488
intro 34489
= 8027 146
imp 34491 89
all 34492
imp 34493 89
= 8039 3055
imp 34495 89
all 34496
imp 34497 89
+ 2812 6664
+ 3055 34499
= 34500 146
spec 34496 34499 3714
+ 4547 64
+ 3169 34503
= 34504 2749
= 1 28986
refl 547
law 34507
subst 34506 547 127 3714 34508
subst 9765 127 547 34509 9767
* 28986 5
+ 4547 34511
+ 3169 34512
* 28986 1
= 34513 34514
subst 15609 113 17 3714 15627
subst 10155 17 113 34516 10533
= 34513 1
+ 2812 869
+ 4406 34519
+ 64 34520
* 547 113
* 28986 7555
= 1 34523
= 34523 1
+ 5 274
* 34526 4601
+ 17 584
* 34528 15676
= 34529 1
+ 64 2812
+ 4406 869
+ 34531 34532
+ 11890 4547
+ 2406 13271
+ 34534 34535
= 34536 1
+ 2812 34532
+ 64 34538
+ 4547 34535
+ 11890 34540
= 34541 11891
+ 4547 29060
+ 2406 7942
= 34543 34544
spec 31912 4406 31913
spec 34545 869 34546
refl 34539
law 34548
subst 34542 34538 34520 34547 34549
+ 34534 1
= 34551 33979
spec 23855 2812 23856
spec 34552 34532 34553
subst 34537 34539 34521 34550 34554
* 5 4601
* 274 4601
+ 34556 34557
* 17 15676
* 584 15676
+ 34559 34560
= 34561 1
+ 34531 34557
+ 34534 34560
= 34564 34551
= 34560 1
+ 4570 3055
+ 4588 3169
= 34568 1
+ 4406 3055
+ 2406 3169
= 34571 29060
refl 34570
law 34573
subst 34572 3055 869 22748 34574
+ 1 3169
= 34568 34576
refl 34567
law 34578
subst 34577 4570 4406 22792 34579
subst 34569 34570 34532 34575 34580
spec 16412 1 16413
spec 4591 112 34582
subst 34566 34567 34532 34581 34583
refl 34563
law 34585
subst 34565 34557 34532 34584 34586
+ 1 34560
= 34561 34588
= 34559 1
+ 59 2812
+ 69 4547
= 34592 7943
refl 34591
law 34594
subst 34593 59 64 22989 34595
spec 72 112 23387
subst 34590 34591 34531 34596 34597
refl 34558
law 34599
subst 34589 34556 34531 34598 34600
subst 34562 34563 34533 34587 34601
* 34528 1
+ 70 4589
= 34603 34604
spec 15935 274 15936
spec 34605 4601 34606
subst 34530 34558 34533 34602 34607
subst 34530 34533 34521 34555 34608
* 34526 113
* 34528 7555
= 34611 34603
refl 34610
law 34613
subst 34612 113 4601 15770 34614
* 1 7555
= 34523 34616
spec 12896 5 12897
refl 34522
law 34619
subst 34617 547 34526 34618 34620
subst 34525 34610 34527 34615 34621
subst 34525 34527 34521 34609 34622
subst 34524 34522 34521 34623 34620
+ 4406 2812
+ 64 34625
+ 869 34626
+ 2406 4547
+ 11890 34628
+ 13271 34629
= 34630 1
+ 869 34625
+ 64 34632
+ 13271 34628
+ 11890 34634
= 34635 11891
= 34634 1
+ 869 2812
+ 4406 34638
+ 13271 4547
+ 2406 34640
= 34641 29060
+ 13271 1
+ 1 13271
= 34643 34644
spec 15 869 3714
spec 34645 2812 34646
refl 34639
law 34648
subst 34642 34638 34519 34647 34649
+ 13271 29060
+ 2406 34643
= 34651 34652
+ 16193 8
+ 16193 1
+ 5 34655
= 34654 34656
all 34657
spec 34 869 3714
spec 34658 4406 34659
spec 34653 2812 34660
subst 34637 34639 34520 34650 34661
refl 34633
law 34663
subst 34636 34632 34520 34662 34664
+ 13271 11891
+ 11890 34643
= 34666 34667
spec 34658 64 34659
spec 34668 34625 34669
subst 34631 34633 34521 34665 34670
* 547 1
+ 2812 34672
+ 869 34673
+ 13271 34512
= 34675 34643
= 34512 1
+ 64 4406
+ 2812 34678
+ 11890 2406
+ 4547 34680
= 34681 1
+ 2812 4406
+ 64 34683
+ 4547 2406
+ 11890 34685
= 34686 11891
spec 7944 4406 7945
refl 34684
law 34689
subst 34687 34683 34625 34688 34690
spec 33980 4406 33981
subst 34682 34684 34626 34691 34692
= 34512 7942
= 34511 1
* 34526 1
* 34528 5
= 34697 1
+ 59 4570
+ 69 4588
= 34700 1
+ 64 4570
+ 11890 4588
= 34703 11891
refl 34702
law 34705
subst 34704 4570 4406 22792 34706
= 34700 23401
refl 34699
law 34709
subst 34708 59 64 22989 34710
subst 34701 34702 34678 34707 34711
spec 34605 1 34606
subst 34698 34699 34678 34712 34713
= 34511 64
refl 34672
law 34716
subst 34715 547 34526 34618 34717
subst 34695 34696 34678 34714 34718
refl 34673
law 34720
subst 34694 34672 34678 34719 34721
subst 34677 34679 34626 34693 34722
refl 34674
law 34724
subst 34676 34673 34626 34723 34725
+ 1 34512
= 34513 34727
+ 3055 34673
refl 34729
law 34730
subst 34728 3055 869 22748 34731
subst 34518 34674 34627 34726 34732
subst 34518 34627 34521 34671 34733
subst 34518 34521 34522 34624 34734
subst 34515 113 17 34517 34735
subst 34505 547 127 34510 34736
mp 34501 34502 34737
intro 34738
mp 34498 3714 34739
intro 34740
gen 34741
mp 116 3714 34742
intro 34743
dne 34744
mp 34494 3714 34745
intro 34746
gen 34747
mp 131 3714 34748
intro 34749
dne 34750
intro 34751
intro 34752
gen 34753
gen 34754
gen 34755
gen 34756
mp 158 34490 34757
intro 34758
+ 1133 1
= 34760 133
imp 34761 89
all 34762
imp 34763 89
+ 3058 1
= 34765 1133
imp 34766 89
all 34767
imp 34768 89
+ 1133 8
= 34770 133
spec 34767 8 3714
+ 3058 18
= 34773 4601
+ 28986 1
= 34773 34775
= 34773 1
+ 5 7528
+ 1 34778
+ 547 113
+ 28986 7555
= 1 34781
= 34781 1
+ 34526 4601
+ 34528 15676
= 34785 1
+ 1 7528
+ 5 34787
spec 32 7528 29403
+ 274 4601
+ 5 34790
+ 584 15676
+ 17 34792
= 34793 25
= 34792 1
+ 1 1133
+ 5 3058
= 34797 8
spec 12896 112 12897
refl 34796
law 34800
subst 34798 1133 7528 34799 34801
spec 21530 1 21531
spec 7515 112 34803
subst 34795 34796 34787 34802 34804
refl 34791
law 34806
subst 34794 34790 34787 34805 34807
+ 34528 1
+ 17 1204
= 34809 34810
spec 15893 274 15894
spec 34811 4601 34812
subst 34786 34791 34788 34808 34813
subst 34786 34788 34779 34789 34814
+ 34526 113
+ 34528 7555
= 34817 34809
refl 34816
law 34819
subst 34818 113 4601 15770 34820
+ 1 7555
= 34781 34822
refl 34780
law 34824
subst 34823 547 34526 34618 34825
subst 34783 34816 34784 34821 34826
subst 34783 34784 34779 34815 34827
subst 34782 34780 34779 34828 34825
+ 7528 13
+ 127 584
+ 34831 14095
= 34832 1
+ 1 34526
+ 112 34834
+ 5 34528
+ 127 34836
= 34837 1
+ 112 34526
+ 1 34839
+ 127 34528
+ 5 34841
= 34842 8
+ 127 25
= 34844 34445
spec 29542 5 29543
spec 34845 274 34846
refl 34840
law 34848
subst 34843 34839 34778 34847 34849
spec 7538 34526 29550
subst 34838 34840 34779 34850 34851
+ 274 13
+ 112 34853
+ 584 14095
+ 127 34855
= 34856 128
= 34855 1
+ 1 547
+ 5 28986
= 34860 8
refl 34859
law 34862
subst 34861 547 34526 34618 34863
spec 7515 5 34803
subst 34858 34859 34834 34864 34865
refl 34854
law 34867
subst 34857 34853 34834 34866 34868
+ 34831 1
+ 127 1204
= 34870 34871
+ 547 1
= 34873 29539
all 34874
spec 23 112 3714
spec 34875 274 34876
spec 34872 13 34877
subst 34833 34854 34835 34869 34878
subst 34833 34835 34779 34852 34879
+ 7528 8
+ 34831 18
= 34882 34870
refl 34881
law 34884
subst 34883 8 13 29345 34885
+ 1 18
= 34773 34887
refl 34770
law 34889
subst 34888 1133 7528 34799 34890
subst 34777 34881 34830 34886 34891
subst 34777 34830 34779 34880 34892
subst 34777 34779 34780 34829 34893
subst 34776 113 17 34517 34894
subst 34774 547 127 34510 34895
mp 34771 34772 34896
intro 34897
mp 34769 3714 34898
intro 34899
gen 34900
mp 116 3714 34901
intro 34902
dne 34903
mp 34764 3714 34904
intro 34905
gen 34906
mp 131 3714 34907
intro 34908
dne 34909
intro 34910
intro 34911
gen 34912
gen 34913
gen 34914
gen 34915
mp 145 34759 34916
intro 34917
= 7536 17
spec 9860 8 3714
+ 274 18
= 34921 1
= 34921 13
= 1 9863
subst 34924 7555 112 3714 26938
subst 13082 112 7555 34925 13238
+ 1 15676
+ 9863 5
= 1 34928
= 34928 1
+ 27098 5
= 34931 1
+ 5 8112
spec 32 127 29403
+ 17 547
= 34935 25
spec 4559 1 4560
refl 7537
law 34938
subst 34936 128 8112 34937 34939
+ 27098 1
+ 17 2262
= 34941 34942
spec 15893 127 15894
spec 34943 1 34944
subst 34932 7537 34933 34940 34945
subst 34932 34933 34927 34934 34946
= 34928 13
spec 4559 5 4560
refl 7556
law 34950
subst 34948 7555 15676 34949 34951
subst 34930 15744 34927 34947 34952
subst 34929 7556 34927 34953 34951
+ 127 13
+ 274 14095
= 34956 1
+ 5 9863
= 34958 8
refl 34822
law 34960
subst 34959 7555 15676 34949 34961
spec 7516 1 7517
spec 29541 5 34963
subst 34957 34822 34927 34962 34964
= 34921 2262
refl 7536
law 34967
subst 34966 8 13 29345 34968
subst 34922 34955 34927 34965 34969
subst 34922 34927 7556 34954 34970
subst 34923 7555 112 34926 34971
subst 34922 113 17 34517 34972
mp 34919 34920 34973
intro 34974
mp 9862 3714 34975
intro 34976
gen 34977
mp 116 3714 34978
intro 34979
dne 34980
mp 8363 3714 34981
intro 34982
gen 34983
mp 116 3714 34984
intro 34985
dne 34986
intro 34987
intro 34988
gen 34989
gen 34990
gen 34991
mp 126 34918 34992
intro 34993
spec 106 0 3714
= 4608 1
subst 34996 5 1 3714 6069
mp 18381 34995 34997
intro 34998
intro 34999
gen 35000
gen 35001
mp 111 34994 35002
intro 35003
= 7947 193
spec 100 51 3714
= 1 6
subst 35007 193 231 31526 34261
subst 31514 231 193 35008 31512
mp 35005 35006 35009
intro 35010
gen 35011
mp 103 35004 35012
intro 35013
spec 95 1 3714
spec 3 1 3714
mp 3 35015 35016
intro 35017
gen 35018
mp 98 35014 35019
intro 35020
= 18373 1
spec 90 0 3714
mp 35022 35023 18387
intro 35024
gen 35025
mp 93 35021 35026
intro 35027
* 69 193
* 17 221
= 35029 35030
imp 84 35031
all 35032
* 5 18319
= 1100 35034
ind 84
* 69 0
= 35037 1
* 5 0
= 4328 70
= 1 35039
mul0 1
law 35042
refl 18319
law 35044
subst 35041 18319 0 35043 35045
refl 35039
law 35047
subst 35040 0 18319 35046 35048
= 1 4328
mul0 5
law 35051
subst 35050 35039 0 35052 35048
subst 5049 35039 35034 35049 35053
mul0 59
law 35055
subst 35038 0 35034 35054 35056
mp 35035 35036 35057
* 421 6
= 35059 1
+ 82 69
* 421 5
+ 35062 421
= 35063 1
+ 83 69
+ 32123 421
= 35066 1
+ 59 5
* 17 35068
+ 69 17
* 112 35070
= 35071 328
= 1 33870
mulS 5 1
law 35074
refl 221
law 35076
subst 35073 221 35068 35075 35077
refl 35069
law 35079
subst 35072 35068 221 35078 35080
= 1 35071
+ 69 1
* 112 35083
+ 32123 328
= 35084 35085
spec 15179 59 15180
spec 35086 5 35087
subst 35082 35069 35065 35088 35080
subst 35067 35069 35030 35081 35089
= 35063 31298
refl 35061
law 35092
subst 35091 82 83 3714 35093
subst 35064 35065 35030 35090 35094
mulS 69 1
law 35096
subst 35060 35061 35030 35095 35097
intro 35098
gen 35099
mp 35033 35058 35100
gen 35101
gen 35102
mp 87 35028 35103
intro 35104
* 9758 5
= 35106 1
* 1 18
* 5 9758
= 35109 1
+ 8109 64
+ 2812 11890
= 35112 1
+ 70 64
+ 148 11890
= 35115 7799
spec 66 1 3714
spec 65 5 35117
refl 35114
law 35119
subst 35116 64 59 35118 35120
= 35112 33939
spec 65 17 35117
refl 35111
law 35124
subst 35122 8109 70 35123 35125
subst 35113 35114 77 35121 35126
* 5 113
+ 2812 59
= 35128 35129
spec 73 17 15200
spec 35130 5 35131
subst 35110 35111 77 35127 35132
* 9758 1
* 1 9758
= 35134 35135
spec 66 18 3714
spec 35136 1 35137
subst 35107 35108 77 35133 35138
gen 35139
gen 35140
gen 35141
mp 81 35105 35142
intro 35143
* 17 34058
+ 69 220
= 35145 35146
imp 72 35147
all 35148
* 5 18373
+ 59 35039
= 35150 35151
ind 72
* 17 6065
= 35154 1
= 69 1
+ 59 0
+ 69 0
= 35158 35083
refl 35157
law 35160
subst 35159 0 35039 35053 35161
= 1 35158
add0 59
law 35164
subst 35163 35157 59 35165 35161
subst 35156 35157 35151 35162 35166
= 35154 70
refl 35150
law 35169
subst 35168 18373 1 18387 35170
subst 35155 59 35151 35167 35171
mp 35152 35153 35172
* 112 34073
= 35174 1
* 17 9
* 112 34071
= 35177 1
+ 68 17
* 112 18
+ 35180 112
= 35181 1
+ 71 17
+ 421 148
+ 35184 112
= 35185 1
+ 70 17
+ 69 35187
+ 148 112
+ 421 35189
= 35190 12972
mulS 17 1
law 35192
subst 33791 220 35187 35193 33793
refl 35188
law 35195
subst 35191 35187 220 35194 35196
+ 35184 1
+ 421 7799
= 35198 35199
+ 4698 5
+ 35201 1
+ 4698 8
= 35202 35203
all 35204
spec 23 69 3714
spec 35205 70 35206
spec 35200 17 35207
subst 35186 35188 35146 35197 35208
= 35181 4601
refl 35179
law 35211
subst 35210 68 71 3714 35212
subst 35182 35183 35146 35209 35213
mulS 17 8
law 35215
subst 35178 35179 35146 35214 35216
= 35174 328
refl 35145
law 35219
subst 35218 34058 9 34076 35220
subst 35175 35176 35146 35217 35221
intro 35222
gen 35223
mp 35149 35173 35224
gen 35225
gen 35226
mp 75 35144 35227
intro 35228
= 221 32972
imp 65 35230
all 35231
= 18319 48
ind 65
= 35039 1
subst 35235 0 48 16055 35043
mp 35233 35234 35236
= 33870 1
= 35070 1
+ 64 5
= 1 25767
spec 62 1 3714
spec 61 5 35242
refl 32972
law 35244
subst 35241 32972 35240 35243 35245
= 35070 42
refl 35068
law 35248
subst 35247 59 64 3714 35249
subst 35239 35240 32972 35246 35250
subst 35238 35068 32972 35251 35075
intro 35252
gen 35253
mp 35232 35237 35254
gen 35255
mp 67 35229 35256
intro 35257
* 6 193
+ 221 193
= 35259 35260
imp 61 35261
all 35262
+ 18319 0
= 33095 35264
ind 61
= 33099 1
+ 35039 0
= 1 35268
add0 18319
law 35270
refl 35264
law 35272
subst 35269 35264 18319 35271 35273
subst 5049 18319 35264 35274 35046
subst 35267 0 35264 35275 33103
mp 35265 35266 35276
* 168 6
= 35278 1
+ 909 168
= 35280 1
+ 60 6
+ 69 5
+ 35283 168
= 35284 1
+ 60 5
s 35286
+ 35283 17
s 35288
= 35289 1
+ 35068 1
s 35291
+ 35070 5
s 35293
= 35294 1
+ 35068 193
+ 35070 6
= 35297 34285
refl 35296
law 35299
subst 35298 35068 221 35078 35300
= 1 35297
addS 35068 1
law 35303
subst 35302 35296 35292 35304 35300
subst 35295 35296 35260 35301 35305
= 35289 193
+ 35283 1
+ 35083 5
= 35308 35309
+ 517 1
+ 12972 5
= 35311 35312
all 35313
spec 29 59 3714
spec 35314 1 35315
spec 35310 5 35316
refl 35287
law 35318
subst 35307 35286 35291 35317 35319
subst 35290 35292 35260 35306 35320
addS 60 5
law 35322
subst 35285 35287 35260 35321 35323
= 35280 34289
subst 35325 58 60 3714 33219
subst 35281 35282 35260 35324 35326
mulS 6 1
law 35328
subst 35279 33217 35260 35327 35329
intro 35330
gen 35331
mp 35263 35277 35332
gen 35333
mp 63 35258 35334
intro 35335
* 51 193
= 35337 193
imp 56 35338
all 35339
* 51 0
= 35341 0
ind 56
mul0 51
law 35344
mp 35342 35343 35345
* 51 6
= 35347 1
+ 55 51
+ 240 51
= 35350 1
+ 55 0
s 35352
+ 240 0
s 35354
= 35355 1
s 55
= 241 193
refl 35357
law 35359
subst 35358 55 1 3714 35360
= 35355 193
add0 55
law 35363
refl 35353
law 35365
subst 35362 35352 55 35364 35366
subst 35356 35357 193 35361 35367
addS 55 0
law 35369
subst 35351 35353 193 35368 35370
mulS 51 1
law 35372
subst 35348 35349 193 35371 35373
intro 35374
gen 35375
mp 35340 35346 35376
mp 57 35336 35377
intro 35378
= 2844 1
+ 18319 1
+ 35039 5
= 35382 1
= 35382 13
refl 35381
law 35385
subst 35384 18319 0 35043 35386
subst 35383 2 1 35016 35387
mulS 1 0
law 35389
subst 35380 35381 1 35388 35390
gen 35391
mp 54 35379 35392
intro 35393
* 0 193
= 35395 0
imp 49 35396
all 35397
* 0 0
= 35399 0
ind 49
mul0 0
law 35402
mp 35400 35401 35403
* 0 6
= 35405 1
+ 48 0
+ 16021 0
= 35408 1
add0 48
law 35410
subst 35409 48 0 3714 35411
mulS 0 1
law 35413
subst 35406 35407 0 35412 35414
intro 35415
gen 35416
mp 35398 35404 35417
mp 50 35394 35418
intro 35419
= 113 25
imp 35421 13566
= 128 8
imp 35423 33804
all 35424
spec 40 17 3714
spec 35425 5 35426
spec 35422 1 35427
= 135 1
= 34342 1
subst 35430 13 8 14110 3714
subst 35429 42 8 35431 34378
mp 36 35428 35432
intro 35433
gen 35434
gen 35435
gen 35436
mp 47 35420 35437
intro 35438
+ 17 193
= 35440 34058
imp 35441 37
imp 38 35442
all 35443
= 6065 18373
imp 35445 104
ind 38
subst 34996 18373 1 18387 3714
subst 5851 6065 1 35448 34301
intro 35449
mp 35446 35447 35450
= 34337 9
inj 25 8
law 35453
+ 112 6
= 35455 1
subst 35456 34058 9 34076 3714
= 1 35455
addS 17 1
law 35459
refl 35440
law 35461
subst 35458 35440 34337 35460 35462
subst 34340 35440 9 35457 35463
mp 35452 35454 35464
mp 36 3714 35465
intro 35466
intro 35467
gen 35468
mp 35444 35451 35469
gen 35470
gen 35471
mp 41 35439 35472
intro 35473
+ 112 18
= 35475 1
+ 9758 5
= 35477 1
+ 14095 1
+ 15883 1
= 35480 29795
spec 15893 17 15894
spec 35481 1 35482
= 35477 13
refl 19
law 35485
subst 35484 18 14095 15948 35486
subst 35478 35479 31 35483 35487
= 1 35477
= 9759 29794
spec 7558 5 7559
spec 35490 1 35491
subst 35489 19 20 35492 35486
subst 35476 19 31 35488 35493
gen 35494
gen 35495
gen 35496
mp 35 35474 35497
intro 35498
+ 17 13
+ 135 17
= 1 35501
spec 7558 1 7559
spec 15892 5 35503
refl 26
law 35505
subst 35502 26 35500 35504 35506
= 35475 113
refl 20
law 35509
subst 35508 8 13 29345 35510
subst 35476 35500 26 35507 35511
subst 35478 20 26 35512 35492
gen 35513
gen 35514
gen 35515
mp 30 35499 35516
intro 35517
+ 18 193
+ 17 34058
= 35519 35520
imp 21 35521
all 35522
+ 8 0
+ 5 18373
= 35524 35525
ind 21
+ 18 0
= 35528 1
= 18 25
= 1 6065
refl 18373
law 35532
subst 35531 18373 1 18387 35533
subst 35530 1 18373 35534 9805
add0 8
law 35536
subst 35529 8 35525 35535 35537
mp 35526 35527 35538
+ 9758 6
= 35540 1
s 19
s 35477
= 35543 1
s 20
s 35475
= 35546 1
+ 17 9
+ 112 34071
= 35549 113
refl 35548
law 35551
subst 35550 9 34058 34079 35552
= 1 35549
addS 17 8
law 35555
subst 35554 35548 35545 35556 35552
subst 35547 35548 35520 35553 35557
= 35543 193
refl 35542
law 35560
subst 35559 19 20 3714 35561
subst 35544 35545 35520 35558 35562
addS 18 1
law 35564
subst 35541 35542 35520 35563 35565
intro 35566
gen 35567
mp 35523 35539 35568
gen 35569
gen 35570
mp 24 35518 35571
intro 35572
= 34058 31479
imp 14 35574
all 35575
= 18373 2
ind 14
= 1 24811
refl 2
law 35580
subst 35579 2 1 35016 35581
subst 18381 1 2 35582 18387
mp 35577 35578 35583
s 13
= 1 31482
spec 11 1 3714
spec 10 5 35587
subst 35586 31479 35585 35588 31528
= 34071 193
refl 9
law 35591
subst 35590 8 13 3714 35592
subst 34072 35585 31479 35589 35593
subst 34297 9 31479 35594 34076
intro 35595
gen 35596
mp 35576 35584 35597
gen 35598
mp 16 35573 35599
intro 35600
+ 6 193
s 34058
= 35602 35603
imp 10 35604
all 35605
+ 193 0
= 35607 31515
ind 10
+ 6 0
= 35610 1
subst 34239 1 18373 35534 34261
add0 193
law 35613
subst 35611 193 31515 35612 35614
mp 35608 35609 35615
+ 168 6
= 35617 1
s 7
s 31485
= 35620 1
s 9
s 34071
= 35623 193
refl 35622
law 35625
subst 35624 9 34058 34079 35626
= 35620 193
refl 35619
law 35629
subst 35628 7 9 3714 35630
subst 35621 35622 35603 35627 35631
addS 6 1
law 35633
subst 35618 35619 35603 35632 35634
intro 35635
gen 35636
mp 35606 35616 35637
gen 35638
mp 12 35601 35639
intro 35640
+ 0 193
= 35642 193
imp 3 35643
all 35644
+ 0 0
= 35646 0
ind 3
mp 35647 35648 20373
+ 0 6
= 35650 1
s 2
s 24811
= 35653 193
refl 35652
law 35655
subst 35654 2 1 3714 35656
addS 0 1
law 35658
subst 35651 35652 193 35657 35659
intro 35660
gen 35661
mp 35645 35649 35662
mp 4 35641 35663"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 9
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 7
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 3
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 3 result14
    (link Peanis.Theory.pa target part14.rest 9 result15
    (link Peanis.Theory.pa target part15.rest 7 result16
    (link Peanis.Theory.pa target part16.rest 3 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n1) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0)) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n1) = n4))))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n1 + n3) = n2))))))) :=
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
