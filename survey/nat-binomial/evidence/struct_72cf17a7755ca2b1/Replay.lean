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
  peanis_table% "v n4
z
s 1
+ 0 2
s 3
v n0
+ 4 5
v n3
= 6 7
bot
imp 8 9
all 10
imp 11 9
v n1
= 13 1
imp 12 14
+ 7 5
= 16 3
imp 17 9
all 18
imp 19 9
v n6
+ 21 7
v n7
+ 23 2
= 22 24
s 2
+ 26 5
* 2 13
s 28
= 27 29
imp 30 9
all 31
imp 32 9
v n2
* 5 29
+ 35 2
= 34 36
imp 37 9
all 38
imp 39 9
imp 40 9
imp 33 41
imp 42 9
s 34
+ 44 5
v n12
+ 46 2
= 45 47
imp 48 9
all 49
imp 50 9
s 13
+ 52 5
* 44 7
s 54
= 53 55
imp 56 9
all 57
imp 58 9
* 5 55
+ 60 13
= 0 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
* 44 13
s 69
+ 70 5
s 44
* 72 7
s 73
= 71 74
imp 75 9
all 76
imp 77 9
* 5 74
+ 79 69
= 0 80
imp 81 9
all 82
imp 83 9
imp 84 9
imp 78 85
imp 86 9
imp 68 87
imp 51 88
all 89
all 90
v n5
s 92
+ 93 5
v n10
+ 95 2
s 96
* 97 13
s 98
= 94 99
imp 100 9
all 101
imp 102 9
* 5 99
+ 104 92
= 34 105
imp 106 9
all 107
imp 108 9
imp 109 9
imp 103 110
imp 111 9
imp 112 9
imp 91 113
imp 114 9
imp 115 9
imp 43 116
imp 117 9
imp 118 9
all 119
imp 120 9
imp 121 9
all 122
imp 123 9
v n11
= 45 125
imp 126 9
all 127
imp 128 9
imp 129 88
all 130
all 131
s 0
+ 133 5
v n9
s 135
* 136 13
s 137
= 134 138
imp 139 9
all 140
imp 141 9
* 5 138
+ 143 0
= 34 144
imp 145 9
all 146
imp 147 9
imp 148 9
imp 142 149
imp 150 9
imp 151 9
imp 132 152
imp 153 9
imp 154 9
imp 43 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 160 9
all 161
imp 162 9
v n8
= 45 164
imp 165 9
all 166
imp 167 9
imp 168 88
all 169
all 170
s 7
+ 172 5
s 21
* 174 13
s 175
= 173 176
imp 177 9
all 178
imp 179 9
* 5 176
+ 181 7
= 34 182
imp 183 9
all 184
imp 185 9
imp 186 9
imp 180 187
imp 188 9
imp 189 9
imp 171 190
imp 191 9
imp 192 9
imp 43 193
imp 194 9
imp 195 9
all 196
imp 197 9
imp 198 9
all 199
imp 200 9
* 13 5
* 202 92
= 203 34
imp 204 9
imp 201 205
imp 206 9
imp 207 9
imp 163 208
imp 209 9
imp 210 9
imp 124 211
imp 212 9
imp 213 9
imp 25 214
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
imp 225 9
all 226
imp 227 9
imp 20 228
imp 229 9
imp 15 230
imp 231 9
* 13 26
s 233
+ 234 5
= 235 74
imp 236 9
all 237
imp 238 9
+ 79 233
= 0 240
imp 241 9
all 242
imp 243 9
imp 244 9
imp 239 245
imp 246 9
imp 68 247
imp 168 248
all 249
all 250
imp 251 190
imp 252 9
imp 253 9
imp 43 254
imp 255 9
imp 256 9
all 257
imp 258 9
imp 259 9
all 260
imp 261 9
+ 34 5
= 263 13
imp 264 9
all 265
imp 266 9
imp 262 267
imp 232 268
all 269
all 270
all 271
all 272"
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
= 1644 127
imp 2996 89
all 2997
imp 2998 89
imp 2999 2480
= 128 634
imp 3001 89
all 3002
imp 3003 89
= 1467 903
imp 1685 2490
imp 3006 89
imp 3007 89
imp 3005 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3004 3022
imp 3023 89
imp 3000 3024
imp 3025 89
imp 934 2975
all 3027
all 3028
= 736 940
imp 3030 89
all 3031
imp 3032 89
+ 945 112
= 17 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3033 3039
imp 3040 89
imp 3041 89
imp 3029 3042
imp 3043 89
imp 3044 89
imp 247 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 121
imp 3026 3054
s 844
+ 3056 1
= 3057 435
imp 3058 89
all 3059
imp 3060 89
imp 3061 1461
= 2162 844
imp 3063 89
all 3064
imp 3065 89
= 2167 1043
s 1148
= 169 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 286
all 3073
all 3074
s 1157
* 3076 5
s 3077
= 902 3078
imp 3079 89
all 3080
imp 3081 89
* 1 3078
+ 3083 435
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3082 3089
imp 3090 89
imp 3091 89
imp 3075 3092
imp 3093 89
imp 3094 89
imp 247 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 2216 1544
imp 3104 89
imp 3105 89
imp 3103 3106
imp 3107 89
imp 3108 89
imp 3067 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3066 3123
imp 3124 89
imp 3062 3125
imp 3126 89
imp 898 2975
all 3128
all 3129
= 736 905
imp 3131 89
all 3132
imp 3133 89
+ 910 112
= 17 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3134 3140
imp 3141 89
imp 3142 89
imp 3130 3143
imp 3144 89
imp 3145 89
imp 247 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 108
imp 3127 3155
all 3156
s 938
+ 3158 1
= 3159 112
imp 3160 89
all 3161
imp 3162 89
imp 3163 1461
= 113 938
imp 3165 89
all 3166
imp 3167 89
= 1771 1511
s 1111
= 169 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 286
all 3175
all 3176
s 1120
* 3178 5
s 3179
= 902 3180
imp 3181 89
all 3182
imp 3183 89
* 1 3180
+ 3185 435
= 17 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3184 3191
imp 3192 89
imp 3193 89
imp 3177 3194
imp 3195 89
imp 3196 89
imp 247 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 1823
imp 3206 89
imp 3207 89
imp 3169 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3168 3222
imp 3223 89
imp 3164 3224
imp 3225 89
imp 1039 2975
all 3227
all 3228
= 736 1045
imp 3230 89
all 3231
imp 3232 89
+ 1050 112
= 17 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3233 3239
imp 3240 89
imp 3241 89
imp 3229 3242
imp 3243 89
imp 3244 89
imp 247 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 108
imp 3226 3254
all 3255
all 3256
hyp
spec 2994 112 3258
spec 3257 17 3259
spec 3157 5 3260
spec 3055 1 3261
= 7 127
imp 3263 89
all 3264
imp 3265 89
imp 3266 2480
= 1467 127
imp 1258 2490
imp 3269 89
imp 3270 89
imp 3268 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 706 3285
imp 3286 89
imp 3267 3287
imp 3288 89
+ 112 51
+ 127 51
= 3291 1
+ 51 112
= 1 632
= 632 1
+ 1 127
= 128 3296
spec 15 112 3258
spec 3297 51 3298
= 1 3291
+ 112 0
s 3301
+ 127 0
s 3303
= 3304 193
add0 112
law 3306
refl 3302
law 3308
subst 3305 3301 112 3307 3309
addS 112 0
law 3311
subst 3292 3302 369 3310 3312
refl 3290
law 3314
subst 3300 3290 369 3313 3315
subst 3295 3290 3293 3299 3316
refl 369
law 3318
subst 3294 369 3293 3317 3319
subst 3292 3293 369 3320 3299
subst 3289 3290 369 3321 3258
mp 2959 3262 3322
mp 2989 3323 3258
intro 3324
intro 3325
gen 3326
gen 3327
gen 3328
gen 3329
intro 3330
s 855
+ 3332 1
= 3333 112
imp 3334 89
all 3335
imp 3336 89
imp 3337 1461
= 113 855
imp 3339 89
all 3340
imp 3341 89
= 1771 3158
= 169 3076
imp 3344 89
all 3345
imp 3346 89
imp 3347 286
all 3348
all 3349
s 1587
* 3351 5
s 3352
= 902 3353
imp 3354 89
all 3355
imp 3356 89
* 1 3353
+ 3358 435
= 17 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3357 3364
imp 3365 89
imp 3366 89
imp 3350 3367
imp 3368 89
imp 3369 89
imp 247 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 1823
imp 3379 89
imp 3380 89
imp 3343 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3342 3395
imp 3396 89
imp 3338 3397
imp 3398 89
= 169 903
imp 3400 89
all 3401
imp 3402 89
imp 3403 2975
all 3404
all 3405
* 3056 5
s 3407
= 736 3408
imp 3409 89
all 3410
imp 3411 89
* 1 3408
+ 3413 112
= 17 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3412 3419
imp 3420 89
imp 3421 89
imp 3406 3422
imp 3423 89
imp 3424 89
imp 247 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 108
imp 3399 3434
all 3435
all 3436
all 3437
imp 2994 3438
all 3439
= 232 112
imp 3441 89
all 3442
imp 3443 89
imp 3444 1461
= 113 51
imp 3446 89
all 3447
imp 3448 89
= 1771 51
= 169 51
imp 3451 89
all 3452
imp 3453 89
imp 3454 286
all 3455
all 3456
* 231 5
s 3458
= 902 3459
imp 3460 89
all 3461
imp 3462 89
* 1 3459
+ 3464 435
= 17 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3463 3470
imp 3471 89
imp 3472 89
imp 3457 3473
imp 3474 89
imp 3475 89
imp 247 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 1823
imp 3485 89
imp 3486 89
imp 3450 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3449 3501
imp 3502 89
imp 3445 3503
imp 3504 89
imp 251 2975
all 3506
all 3507
imp 3508 1330
imp 3509 89
imp 3510 89
imp 247 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 108
imp 3505 3520
all 3521
all 3522
all 3523
ind 2994
= 25 51
imp 3526 89
all 3527
imp 3528 89
imp 315 121
imp 3449 3530
= 128 17
imp 3532 89
all 3533
imp 3534 89
imp 108 706
imp 3535 3536
all 3537
spec 125 5 3258
spec 3538 51 3539
spec 3531 1 3540
imp 1372 2859
all 3542
all 3543
= 232 1377
imp 3545 89
all 3546
imp 3547 89
+ 1382 51
= 17 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3548 3554
imp 3555 89
imp 3556 89
imp 3544 3557
imp 3558 89
imp 3559 89
imp 247 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
= 232 127
imp 3569 89
all 3570
imp 3571 89
imp 3572 2480
= 128 51
imp 3574 89
all 3575
imp 3576 89
= 1467 51
imp 3484 2490
imp 3579 89
imp 3580 89
imp 3578 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3577 3595
imp 3596 89
imp 3573 3597
imp 3598 89
imp 969 2859
all 3600
all 3601
imp 3602 988
imp 3603 89
imp 3604 89
imp 247 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 121
imp 3599 3614
= 232 435
imp 3616 89
all 3617
imp 3618 89
imp 3619 1461
= 2162 51
imp 3621 89
all 3622
imp 3623 89
= 2167 51
imp 3484 3106
imp 3626 89
imp 3627 89
imp 3625 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3624 3642
imp 3643 89
imp 3620 3644
imp 3645 89
imp 934 2859
all 3647
all 3648
imp 3649 3042
imp 3650 89
imp 3651 89
imp 247 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 108
imp 3646 3661
all 3662
imp 3544 1391
imp 3664 89
imp 3665 89
imp 247 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 108
imp 3505 3675
all 3676
all 3677
spec 2842 51 3258
spec 3678 17 3679
spec 3663 5 3680
spec 3615 51 3681
mp 3505 3682 3258
spec 2888 17 3258
mp 3568 3683 3684
mp 3529 3541 3685
= 51 1
imp 3687 315
spec 110 51 3258
spec 3688 1 3689
= 1 5
imp 3519 1342
spec 2337 231 3258
spec 3692 1 3693
mp 3519 3694 3258
refl 1
law 3696
subst 3691 1 51 3695 3697
mp 3687 3690 3698
mp 315 3686 3699
intro 3700
intro 3701
gen 3702
gen 3703
gen 3704
mp 3524 3525 3705
* 1 231
= 5 3707
imp 3708 89
imp 3053 3709
imp 3710 89
imp 3711 89
all 3712
= 169 1043
imp 3714 89
all 3715
imp 3716 89
imp 3717 2975
all 3718
all 3719
* 3158 5
s 3721
= 736 3722
imp 3723 89
all 3724
imp 3725 89
* 1 3722
+ 3727 112
= 17 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3726 3733
imp 3734 89
imp 3735 89
imp 3720 3736
imp 3737 89
imp 3738 89
imp 247 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3154 3709
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3747 3752
imp 848 2975
all 3754
all 3755
imp 3756 1357
imp 3757 89
imp 3758 89
imp 247 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 1372 2975
all 3768
all 3769
imp 3770 1391
imp 3771 89
imp 3772 89
imp 247 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 3709
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3767 3786
all 3787
spec 2759 231 3258
spec 3788 112 3789
spec 3753 1 3790
mp 3433 3791 3258
= 112 0
imp 3793 89
= 127 193
imp 3795 89
all 3796
spec 198 112 3258
mp 3794 3798 3258
= 3159 17
imp 3800 89
all 3801
imp 3802 89
imp 3803 191
= 25 938
imp 3805 89
all 3806
imp 3807 89
= 1033 1511
imp 3205 1735
imp 3810 89
imp 3811 89
imp 3809 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3808 3826
imp 3827 89
imp 3804 3828
imp 3829 89
imp 3830 89
all 3831
s 903
+ 3833 1
= 3834 17
imp 3835 89
all 3836
imp 3837 89
imp 3838 191
= 25 903
imp 3840 89
all 3841
imp 3842 89
= 1033 1476
v n16
s 3845
= 169 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 286
all 3851
all 3852
s 3068
* 3854 5
s 3855
= 902 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 435
= 17 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
imp 3869 89
imp 3853 3870
imp 3871 89
imp 3872 89
imp 247 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 1735
imp 3882 89
imp 3883 89
imp 3844 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3843 3898
imp 3899 89
imp 3839 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
spec 2041 634 3258
spec 3905 1 3906
= 3834 369
imp 3908 89
all 3909
imp 3910 89
imp 3911 191
= 736 903
imp 3913 89
all 3914
imp 3915 89
= 1912 1476
imp 3881 1951
imp 3918 89
imp 3919 89
imp 3917 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3916 3934
imp 3935 89
imp 3912 3936
imp 3937 89
imp 3938 89
all 3939
+ 1921 1
= 3941 17
imp 3942 89
all 3943
imp 3944 89
imp 3945 191
= 25 1043
imp 3947 89
all 3948
imp 3949 89
= 1033 1157
v n17
s 3952
= 169 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 286
all 3958
all 3959
s 3170
* 3961 5
s 3962
= 902 3963
imp 3964 89
all 3965
imp 3966 89
* 1 3963
+ 3968 435
= 17 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3967 3974
imp 3975 89
imp 3976 89
imp 3960 3977
imp 3978 89
imp 3979 89
imp 247 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 1735
imp 3989 89
imp 3990 89
imp 3951 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 3950 4005
imp 4006 89
imp 3946 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
spec 2041 844 3258
spec 4012 6 4013
= 1104 435
imp 4015 89
all 4016
imp 4017 89
= 8 583
imp 4019 89
all 4020
imp 4021 89
= 1 583
= 3834 112
imp 4024 89
all 4025
imp 4026 89
imp 4027 1461
= 113 903
imp 4029 89
all 4030
imp 4031 89
= 1771 1476
imp 3881 1823
imp 4034 89
imp 4035 89
imp 4033 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4032 4050
imp 4051 89
imp 4028 4052
imp 4053 89
s 3833
+ 4055 1
= 4056 369
imp 4057 89
all 4058
imp 4059 89
= 435 0
imp 4060 4061
= 736 3833
imp 4063 89
all 4064
imp 4065 89
= 1912 1658
s 3846
= 169 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 286
all 4073
all 4074
s 3854
* 4076 5
s 4077
= 902 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 435
= 17 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
imp 4091 89
imp 4075 4092
imp 4093 89
imp 4094 89
imp 247 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
* 59 794
= 4104 17
imp 4105 89
imp 999 4106
imp 4107 89
imp 4108 89
imp 1948 4109
imp 4110 89
imp 4111 89
imp 4103 4112
imp 4113 89
imp 4114 89
imp 4067 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4066 4129
imp 4130 89
imp 4062 4131
imp 4132 89
s 1921
+ 4134 1
= 4135 632
imp 4136 89
all 4137
imp 4138 89
= 583 0
imp 4139 4140
= 633 1921
imp 4142 89
all 4143
imp 4144 89
= 1578 3076
s 3953
= 169 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 286
all 4152
all 4153
s 3961
* 4155 5
s 4156
= 902 4157
imp 4158 89
all 4159
imp 4160 89
* 1 4157
+ 4162 435
= 17 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4161 4168
imp 4169 89
imp 4170 89
imp 4154 4171
imp 4172 89
imp 4173 89
imp 247 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
* 59 894
= 4183 17
imp 4184 89
imp 999 4185
imp 4186 89
imp 4187 89
imp 1614 4188
imp 4189 89
imp 4190 89
imp 4182 4191
imp 4192 89
imp 4193 89
imp 4146 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4145 4208
imp 4209 89
imp 4141 4210
imp 4211 89
= 3941 127
imp 4213 89
all 4214
imp 4215 89
imp 4216 2480
= 128 1043
imp 4218 89
all 4219
imp 4220 89
= 1467 1157
imp 3988 2490
imp 4223 89
imp 4224 89
imp 4222 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4221 4239
imp 4240 89
imp 4217 4241
imp 4242 89
= 3941 632
imp 4244 89
all 4245
imp 4246 89
imp 4247 191
= 633 1043
imp 4249 89
all 4250
imp 4251 89
= 1578 1157
imp 3988 1621
imp 4254 89
imp 4255 89
imp 4253 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4252 4270
imp 4271 89
imp 4248 4272
imp 4273 89
= 583 25
imp 4274 4275
imp 4243 4276
imp 4212 4277
+ 3351 1
= 4279 634
imp 4280 89
all 4281
imp 4282 89
= 590 0
imp 4283 4284
= 902 1587
imp 4286 89
all 4287
imp 4288 89
+ 903 112
= 4290 3178
v n18
s 4292
s 4293
= 169 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 286
all 4299
all 4300
s 4068
* 4302 5
s 4303
= 902 4304
imp 4305 89
all 4306
imp 4307 89
* 1 4304
+ 4309 435
= 17 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4308 4315
imp 4316 89
imp 4317 89
imp 4301 4318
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
= 633 1660
imp 4330 89
all 4331
imp 4332 89
+ 1665 127
= 17 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4333 4339
imp 4340 89
imp 4341 89
imp 1657 4342
imp 4343 89
imp 4344 89
imp 247 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
* 59 1035
= 4354 17
imp 4355 89
imp 999 4356
imp 4357 89
imp 4358 89
imp 4353 4359
imp 4360 89
imp 4361 89
imp 4329 4362
imp 4363 89
imp 4364 89
imp 4291 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4289 4379
imp 4380 89
imp 4285 4381
imp 4382 89
+ 1587 1
= 4384 435
imp 4385 89
all 4386
imp 4387 89
imp 4388 1461
= 2162 1511
imp 4390 89
all 4391
imp 4392 89
= 2167 1120
= 169 4293
imp 4395 89
all 4396
imp 4397 89
imp 4398 286
all 4399
all 4400
* 4068 5
s 4402
= 902 4403
imp 4404 89
all 4405
imp 4406 89
* 1 4403
+ 4408 435
= 17 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 4407 4414
imp 4415 89
imp 4416 89
imp 4401 4417
imp 4418 89
imp 4419 89
imp 247 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 3106
imp 4429 89
imp 4430 89
imp 4394 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4393 4445
imp 4446 89
imp 4389 4447
imp 4448 89
= 4384 634
imp 4450 89
all 4451
imp 4452 89
imp 4453 191
= 902 1511
imp 4455 89
all 4456
imp 4457 89
= 4290 1120
imp 4353 1618
imp 4460 89
imp 4461 89
imp 4428 4462
imp 4463 89
imp 4464 89
imp 4459 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4458 4479
imp 4480 89
imp 4454 4481
imp 4482 89
= 590 8
imp 4483 4484
imp 4449 4485
imp 4383 4486
all 4487
s 1658
+ 4489 1
= 4490 844
imp 4491 89
all 4492
imp 4493 89
imp 4494 2480
= 2156 1658
imp 4496 89
all 4497
imp 4498 89
+ 1043 112
= 4500 3854
v n19
s 4502
s 4503
= 169 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 286
all 4509
all 4510
s 4147
* 4512 5
s 4513
= 902 4514
imp 4515 89
all 4516
imp 4517 89
* 1 4514
+ 4519 435
= 17 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4518 4525
imp 4526 89
imp 4527 89
imp 4511 4528
imp 4529 89
imp 4530 89
imp 247 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
= 633 3078
imp 4540 89
all 4541
imp 4542 89
+ 3083 127
= 17 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4543 4549
imp 4550 89
imp 4551 89
imp 3075 4552
imp 4553 89
imp 4554 89
imp 247 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 2487
imp 4564 89
imp 4565 89
imp 4539 4566
imp 4567 89
imp 4568 89
imp 4501 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4499 4583
imp 4584 89
imp 4495 4585
imp 4586 89
+ 1658 1
= 4588 583
imp 4589 89
all 4590
imp 4591 89
imp 4592 1461
= 1104 1476
imp 4594 89
all 4595
imp 4596 89
= 1109 3068
= 169 4503
imp 4599 89
all 4600
imp 4601 89
imp 4602 286
all 4603
all 4604
* 4147 5
s 4606
= 902 4607
imp 4608 89
all 4609
imp 4610 89
* 1 4607
+ 4612 435
= 17 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
imp 4620 89
imp 4605 4621
imp 4622 89
imp 4623 89
imp 247 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 1184 1544
imp 4633 89
imp 4634 89
imp 4632 4635
imp 4636 89
imp 4637 89
imp 4598 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4597 4652
imp 4653 89
imp 4593 4654
imp 4655 89
= 4588 844
imp 4657 89
all 4658
imp 4659 89
imp 4660 191
= 2156 1476
imp 4662 89
all 4663
imp 4664 89
= 4500 3068
imp 4563 1618
imp 4667 89
imp 4668 89
imp 4632 4669
imp 4670 89
imp 4671 89
imp 4666 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4665 4686
imp 4687 89
imp 4661 4688
imp 4689 89
imp 4690 2915
imp 4656 4691
imp 4587 4692
all 4693
all 4694
s 3076
+ 4696 1
= 4697 632
imp 4698 89
all 4699
imp 4700 89
imp 4701 2480
= 633 3076
imp 4703 89
all 4704
imp 4705 89
= 1578 3961
v n20
s 4708
s 4709
= 169 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 286
all 4715
all 4716
s 4294
* 4718 5
s 4719
= 902 4720
imp 4721 89
all 4722
imp 4723 89
* 1 4720
+ 4725 435
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4724 4731
imp 4732 89
imp 4733 89
imp 4717 4734
imp 4735 89
imp 4736 89
imp 247 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 2893
imp 4746 89
imp 4747 89
imp 4707 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4706 4762
imp 4763 89
imp 4702 4764
imp 4765 89
+ 3076 1
= 4767 127
imp 4768 89
all 4769
imp 4770 89
imp 4771 1461
= 128 1157
imp 4773 89
all 4774
imp 4775 89
= 1467 3170
= 169 4709
imp 4778 89
all 4779
imp 4780 89
imp 4781 286
all 4782
all 4783
* 4294 5
s 4785
= 902 4786
imp 4787 89
all 4788
imp 4789 89
* 1 4786
+ 4791 435
= 17 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4790 4797
imp 4798 89
imp 4799 89
imp 4784 4800
imp 4801 89
imp 4802 89
imp 247 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 1547
imp 4812 89
imp 4813 89
imp 4777 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4776 4828
imp 4829 89
imp 4772 4830
imp 4831 89
= 4767 632
imp 4833 89
all 4834
imp 4835 89
imp 4836 191
= 633 1157
imp 4838 89
all 4839
imp 4840 89
= 1578 3170
imp 4811 1621
imp 4843 89
imp 4844 89
imp 4842 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4841 4859
imp 4860 89
imp 4837 4861
imp 4862 89
imp 4863 2915
imp 4832 4864
imp 4766 4865
all 4866
all 4867
all 4868
spec 2922 938 3258
spec 4869 17 4870
spec 4695 435 4871
spec 4488 5 4872
spec 4278 1 4873
= 4135 5
imp 4875 89
all 4876
imp 4877 89
imp 4878 4140
= 8 1921
imp 4880 89
all 4881
imp 4882 89
= 892 3076
imp 965 4188
imp 4885 89
imp 4886 89
imp 4182 4887
imp 4888 89
imp 4889 89
imp 4884 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4883 4904
imp 4905 89
imp 4879 4906
imp 4907 89
subst 4908 583 168 3258 3258
mp 4133 4874 4909
mp 4054 4910 3258
mp 3938 4911 3258
refl 435
law 4913
subst 4023 435 8 4912 4914
+ 112 17
+ 4916 1
= 4917 5
imp 4918 89
all 4919
imp 4920 89
* 112 231
= 1 435
refl 127
law 4924
subst 4923 127 4922 3258 4925
* 127 231
= 19 4927
imp 4928 89
all 4929
imp 4930 89
= 19 18
imp 4932 89
all 4933
imp 4934 89
= 4917 4916
imp 4936 89
all 4937
imp 4938 89
imp 4921 4921
imp 4939 4940
+ 892 1
= 4942 17
imp 4943 89
all 4944
imp 4945 89
= 4942 5
imp 4947 89
all 4948
imp 4949 89
imp 108 4950
imp 4946 4951
all 4952
spec 125 8 3258
spec 4953 8 4954
spec 4941 4922 4955
= 8 8
= 18 1
imp 4958 4921
spec 110 8 3258
spec 4959 8 4960
refl 8
law 4962
mp 4957 4961 4963
mp 4935 4956 4964
+ 127 127
+ 4966 1
= 4967 4927
imp 4968 89
all 4969
imp 4970 89
= 19 4966
imp 4972 89
all 4973
imp 4974 89
+ 435 435
= 4917 4976
imp 4977 89
all 4978
imp 4979 89
+ 4976 1
= 4981 5
imp 4982 89
all 4983
imp 4984 89
imp 4985 4921
imp 4980 4986
+ 112 112
spec 4953 4988 4954
spec 4987 4922 4989
= 25 127
imp 4991 89
all 4992
imp 4993 89
= 113 435
imp 4995 89
all 4996
imp 4997 89
= 4917 546
imp 4999 89
all 5000
imp 5001 89
imp 108 5002
imp 4998 5003
= 128 583
imp 5005 89
all 5006
imp 5007 89
+ 583 5
= 134 5009
imp 5010 89
all 5011
imp 5012 89
imp 108 5013
imp 5008 5014
all 5015
= 2162 112
imp 5017 89
all 5018
imp 5019 89
+ 435 17
+ 5021 1
= 5022 135
imp 5023 89
all 5024
imp 5025 89
imp 108 5026
imp 5020 5027
all 5028
all 5029
spec 144 5 3258
spec 5030 112 5031
spec 5016 1 5032
spec 5004 112 5033
imp 1507 2975
all 5035
all 5036
= 2156 1513
imp 5038 89
all 5039
imp 5040 89
+ 1518 583
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
imp 5037 5050
imp 5051 89
imp 5052 89
imp 247 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 1472 2975
all 5062
all 5063
= 736 1478
imp 5065 89
all 5066
imp 5067 89
+ 1483 112
= 17 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5068 5074
imp 5075 89
imp 5076 89
imp 5064 5077
imp 5078 89
imp 5079 89
imp 247 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 121
imp 4243 5089
imp 1152 2975
all 5091
all 5092
= 736 1159
imp 5094 89
all 5095
imp 5096 89
+ 1164 112
= 17 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5097 5103
imp 5104 89
imp 5105 89
imp 5093 5106
imp 5107 89
imp 5108 89
imp 247 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 108
imp 4449 5118
all 5119
= 4588 112
imp 5121 89
all 5122
imp 5123 89
imp 5124 1461
= 113 1476
imp 5126 89
all 5127
imp 5128 89
= 1771 3068
imp 4632 1823
imp 5131 89
imp 5132 89
imp 5130 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5129 5147
imp 5148 89
imp 5125 5149
imp 5150 89
imp 1115 2975
all 5152
all 5153
= 736 1122
imp 5155 89
all 5156
imp 5157 89
+ 1127 112
= 17 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5158 5164
imp 5165 89
imp 5166 89
imp 5154 5167
imp 5168 89
imp 5169 89
imp 247 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 108
imp 5151 5179
all 5180
all 5181
spec 5182 17 3258
spec 5120 5 5183
spec 5090 112 5184
mp 4054 5185 3258
mp 5061 5186 3258
mp 4994 5034 5187
imp 4247 1461
imp 3988 2515
imp 5190 89
imp 5191 89
imp 4253 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 4252 5206
imp 5207 89
imp 5189 5208
imp 5209 89
imp 5088 108
imp 5210 5211
imp 4453 1461
imp 4353 1544
imp 5214 89
imp 5215 89
imp 4428 5216
imp 5217 89
imp 5218 89
imp 4459 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 4458 5233
imp 5234 89
imp 5213 5235
imp 5236 89
imp 5237 5118
all 5238
spec 5182 168 3258
spec 5239 1 5240
spec 5212 112 5241
mp 3938 5242 3258
mp 5061 5243 3258
mp 434 5188 5244
mp 4975 4990 5245
= 4988 4922
= 4966 1
imp 5248 4985
spec 110 4988 3258
spec 5249 4922 5250
= 1 4927
= 4927 1
+ 51 51
* 112 5254
* 127 5254
= 5256 1
* 112 51
+ 5258 5258
* 127 51
+ 5260 5260
= 5261 1
+ 112 5258
+ 127 5260
= 5264 128
spec 53 112 3258
refl 5263
law 5267
subst 5265 5258 112 5266 5268
+ 1 5260
= 5261 5270
refl 5259
law 5272
subst 5271 5258 112 5266 5273
subst 5262 5263 4988 5269 5274
* 127 302
* 127 1
+ 5260 5277
= 5276 5278
* 435 8
* 435 5
* 435 1
+ 5281 5282
= 5280 5283
all 5284
spec 74 112 3258
spec 5285 51 5286
spec 5279 51 5287
subst 5257 5259 4988 5275 5288
= 4927 5277
= 1 5254
= 5254 1
+ 51 0
s 5293
= 5294 193
add0 51
law 5296
refl 5294
law 5298
subst 5295 5293 51 5297 5299
addS 51 0
law 5301
subst 5292 5294 231 5300 5302
refl 5254
law 5304
subst 5291 5254 231 5303 5305
refl 4922
law 5307
subst 5290 231 5254 5306 5308
subst 5253 5255 4988 5289 5309
subst 5252 4922 4988 5310 5308
mp 5247 5251 5311
mp 4971 5246 5312
mp 4931 4965 5313
subst 4921 4922 127 4926 5314
subst 4022 8 435 4915 5315
mp 4018 3258 5316
intro 5317
gen 5318
mp 3940 4014 5319
intro 5320
dne 5321
mp 2541 3258 5322
intro 5323
gen 5324
mp 3832 3907 5325
intro 5326
dne 5327
mp 132 3258 5328
intro 5329
gen 5330
mp 3797 3799 5331
intro 5332
dne 5333
mp 117 3258 5334
intro 5335
= 1 112
s 1643
+ 5338 1
= 5339 0
imp 5340 89
all 5341
imp 5342 89
imp 5343 1231
= 2 1643
imp 5345 89
all 5346
imp 5347 89
= 1233 3833
= 169 3178
imp 5350 89
all 5351
imp 5352 89
imp 5353 286
all 5354
all 5355
* 4489 5
s 5357
= 902 5358
imp 5359 89
all 5360
imp 5361 89
* 1 5358
+ 5363 435
= 17 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5362 5369
imp 5370 89
imp 5371 89
imp 5356 5372
imp 5373 89
imp 5374 89
imp 247 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 1291
imp 5384 89
imp 5385 89
imp 5349 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5348 5400
imp 5401 89
imp 5344 5402
imp 5403 89
imp 5343 2480
imp 1282 2487
imp 5406 89
imp 5407 89
imp 5383 5408
imp 5409 89
imp 5410 89
imp 5349 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5348 5425
imp 5426 89
imp 5405 5427
imp 5428 89
s 3056
+ 5430 1
= 5431 0
imp 5432 89
all 5433
imp 5434 89
imp 5435 3793
= 2 3056
imp 5437 89
all 5438
imp 5439 89
= 1233 1921
= 169 3854
imp 5442 89
all 5443
imp 5444 89
imp 5445 286
all 5446
all 5447
* 4696 5
s 5449
= 902 5450
imp 5451 89
all 5452
imp 5453 89
* 1 5450
+ 5455 435
= 17 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5454 5461
imp 5462 89
imp 5463 89
imp 5448 5464
imp 5465 89
imp 5466 89
imp 247 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
* 59 590
= 5476 17
imp 5477 89
imp 999 5478
imp 5479 89
imp 5480 89
imp 1282 5481
imp 5482 89
imp 5483 89
imp 5475 5484
imp 5485 89
imp 5486 89
imp 5441 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5440 5501
imp 5502 89
imp 5436 5503
imp 5504 89
imp 5435 191
imp 5475 2270
imp 5507 89
imp 5508 89
imp 5441 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5440 5523
imp 5524 89
imp 5506 5525
imp 5526 89
= 112 1
imp 5527 5528
imp 5505 5529
s 3158
+ 5531 1
= 5532 0
imp 5533 89
all 5534
imp 5535 89
imp 5536 1461
= 2 3158
imp 5538 89
all 5539
imp 5540 89
= 1233 1587
= 169 3961
imp 5543 89
all 5544
imp 5545 89
imp 5546 286
all 5547
all 5548
s 3178
* 5550 5
s 5551
= 902 5552
imp 5553 89
all 5554
imp 5555 89
* 1 5552
+ 5557 435
= 17 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5556 5563
imp 5564 89
imp 5565 89
imp 5549 5566
imp 5567 89
imp 5568 89
imp 247 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 1282 1544
imp 5578 89
imp 5579 89
imp 5577 5580
imp 5581 89
imp 5582 89
imp 5542 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5541 5597
imp 5598 89
imp 5537 5599
imp 5600 89
imp 5536 191
imp 5577 2270
imp 5603 89
imp 5604 89
imp 5542 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5541 5619
imp 5620 89
imp 5602 5621
imp 5622 89
imp 5623 104
imp 5601 5624
all 5625
= 4056 112
imp 5627 89
all 5628
imp 5629 89
imp 5630 1461
= 113 3833
imp 5632 89
all 5633
imp 5634 89
= 1771 1658
imp 4103 1823
imp 5637 89
imp 5638 89
imp 5636 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5635 5653
imp 5654 89
imp 5631 5655
imp 5656 89
imp 5630 191
imp 4103 1848
imp 5659 89
imp 5660 89
imp 5636 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5635 5675
imp 5676 89
imp 5658 5677
imp 5678 89
imp 5679 104
imp 5657 5680
all 5681
all 5682
spec 1874 855 3258
spec 5683 0 5684
spec 5626 17 5685
spec 5530 51 5686
= 5431 5
imp 5688 89
all 5689
imp 5690 89
imp 5691 3793
= 8 3056
imp 5693 89
all 5694
imp 5695 89
= 892 1921
imp 965 5481
imp 5698 89
imp 5699 89
imp 5475 5700
imp 5701 89
imp 5702 89
imp 5697 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5696 5717
imp 5718 89
imp 5692 5719
imp 5720 89
subst 5721 112 0 3258 3258
mp 5429 5687 5722
spec 1312 855 3258
mp 5404 5723 5724
refl 17
law 5726
subst 5337 17 51 5725 5727
= 633 3722
imp 5729 89
all 5730
imp 5731 89
+ 3727 127
= 17 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5732 5738
imp 5739 89
imp 5740 89
imp 3720 5741
imp 5742 89
imp 5743 89
imp 247 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
= 169 1511
imp 5753 89
all 5754
imp 5755 89
imp 5756 2975
all 5757
all 5758
* 3833 5
s 5760
= 736 5761
imp 5762 89
all 5763
imp 5764 89
* 1 5761
+ 5766 112
= 17 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5765 5772
imp 5773 89
imp 5774 89
imp 5759 5775
imp 5776 89
imp 5777 89
imp 247 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 315
imp 754 2975
all 5788
all 5789
imp 5790 832
imp 5791 89
imp 5792 89
imp 247 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 315
all 5802
= 302 231
imp 5804 89
all 5805
imp 5806 89
spec 2927 231 3258
spec 306 51 3258
mp 5807 5808 5809
spec 5803 632 5810
spec 5787 5 5811
mp 5752 5812 3258
subst 350 51 17 5728 5813
mp 117 3258 5814
intro 5815
mp 3794 5336 5816
intro 5817
dne 5818
intro 5819
mp 3708 3258 3258
intro 5821
intro 5822
mp 3710 3258 5823
intro 5824
dne 5825
mp 3708 5820 5826
intro 5827
mp 3053 3258 3258
intro 5829
intro 5830
mp 3710 3258 5831
intro 5832
dne 5833
mp 3053 5828 5834
intro 5835
mp 3711 5836 3258
mp 117 3258 5837
intro 5838
gen 5839
mp 3713 3792 5840
intro 5841
dne 5842
intro 5843
intro 5844
gen 5845
gen 5846
gen 5847
intro 5848
gen 5849
mp 3440 3706 5850
mp 2995 3331 5851
intro 5852
imp 2718 315
all 5854
imp 2925 5855
all 5856
imp 2335 315
all 5858
ind 2925
imp 251 2385
all 5861
all 5862
imp 5863 1330
imp 5864 89
imp 5865 89
imp 247 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 1342
spec 2337 5 3258
spec 5875 1 5876
mp 2335 5877 3258
subst 3691 1 51 5878 3697
spec 92 51 3258
subst 315 51 1 5879 5880
intro 5881
gen 5882
mp 5859 5860 5883
* 5 794
s 5885
+ 5886 1
= 5887 272
imp 5888 89
all 5889
imp 5890 89
+ 277 5885
= 127 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5891 5897
imp 5898 89
imp 266 5899
imp 969 5900
all 5901
all 5902
imp 5903 988
imp 5904 89
imp 5905 89
imp 247 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
* 1 127
= 5 5915
imp 5916 89
imp 5914 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 2811 5922
imp 848 5900
all 5924
all 5925
imp 5926 1357
imp 5927 89
imp 5928 89
imp 247 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
* 5 894
s 5938
+ 5939 1
= 5940 272
imp 5941 89
all 5942
imp 5943 89
+ 277 5938
= 127 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5944 5950
imp 5951 89
imp 266 5952
imp 1372 5953
all 5954
all 5955
imp 5956 1391
imp 5957 89
imp 5958 89
imp 247 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
* 1 435
= 5 5968
imp 5969 89
imp 5967 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5937 5975
all 5976
spec 2759 17 3258
spec 5977 5 5978
spec 5923 1 5979
mp 2718 5980 3258
= 1 17
mp 2750 3258 3258
intro 5983
intro 5984
mp 2752 3258 5985
intro 5986
dne 5987
refl 5
law 5989
subst 5982 5 2749 5988 5990
spec 322 1 3258
spec 321 112 5992
imp 5914 315
spec 5994 1 3258
mp 2748 3258 3258
intro 5996
intro 5997
mp 2752 3258 5998
intro 5999
dne 6000
mp 2748 5995 6001
mp 315 5993 6002
mp 430 6003 3258
subst 315 2749 5 5991 6004
mp 311 3258 6005
intro 6006
gen 6007
mp 2755 5981 6008
intro 6009
dne 6010
intro 6011
gen 6012
intro 6013
gen 6014
mp 5857 5884 6015
intro 6016
gen 6017
mp 2928 5853 6018
intro 6019
= 3057 634
imp 6021 89
all 6022
imp 6023 89
imp 6024 3793
= 902 844
imp 6026 89
all 6027
imp 6028 89
= 4290 1043
imp 4353 5481
imp 6031 89
imp 6032 89
imp 3103 6033
imp 6034 89
imp 6035 89
imp 6030 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6029 6050
imp 6051 89
imp 6025 6052
imp 6053 89
imp 6024 191
imp 3103 4462
imp 6056 89
imp 6057 89
imp 6030 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6029 6072
imp 6073 89
imp 6055 6074
imp 6075 89
imp 6076 5528
imp 6054 6077
= 3159 844
imp 6079 89
all 6080
imp 6081 89
imp 6082 1461
= 2156 938
imp 6084 89
all 6085
imp 6086 89
= 4500 1511
imp 4563 1544
imp 6089 89
imp 6090 89
imp 3205 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6087 6108
imp 6109 89
imp 6083 6110
imp 6111 89
imp 6082 191
imp 3205 4669
imp 6114 89
imp 6115 89
imp 6088 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6087 6130
imp 6131 89
imp 6113 6132
imp 6133 89
imp 6134 104
imp 6112 6135
all 6136
imp 4027 191
imp 3881 1848
imp 6139 89
imp 6140 89
imp 4033 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 4032 6155
imp 6156 89
imp 6138 6157
imp 6158 89
imp 6159 104
imp 4054 6160
all 6161
all 6162
spec 1874 632 3258
spec 6163 369 6164
spec 6137 17 6165
spec 6078 8 6166
mp 2914 6167 3258
imp 2160 2480
imp 2216 2487
imp 6170 89
imp 6171 89
imp 2192 6172
imp 6173 89
imp 6174 89
imp 2168 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 2166 6189
imp 6190 89
imp 6169 6191
imp 6192 89
= 2156 634
imp 6194 89
all 6195
imp 6196 89
imp 6197 191
= 902 583
imp 6199 89
all 6200
imp 6201 89
= 4290 794
imp 2192 4462
imp 6204 89
imp 6205 89
imp 6203 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6202 6220
imp 6221 89
imp 6198 6222
imp 6223 89
= 25 0
imp 6024 6225
+ 583 127
* 59 6227
= 6228 17
imp 6229 89
imp 999 6230
imp 6231 89
imp 6232 89
imp 4353 6233
imp 6234 89
imp 6235 89
imp 3103 6236
imp 6237 89
imp 6238 89
imp 6030 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6029 6253
imp 6254 89
imp 6226 6255
imp 6256 89
imp 6224 6257
imp 6193 6258
imp 1101 1461
imp 1147 4635
imp 6261 89
imp 6262 89
imp 1110 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 1108 6277
imp 6278 89
imp 6260 6279
imp 6280 89
= 1097 844
imp 6282 89
all 6283
imp 6284 89
imp 6285 191
= 2156 590
imp 6287 89
all 6288
imp 6289 89
= 4500 894
imp 1147 4669
imp 6292 89
imp 6293 89
imp 6291 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6290 6308
imp 6309 89
imp 6286 6310
imp 6311 89
imp 6082 216
imp 4563 1692
imp 6314 89
imp 6315 89
imp 3205 6316
imp 6317 89
imp 6318 89
imp 6088 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6087 6333
imp 6334 89
imp 6313 6335
imp 6336 89
imp 6312 6337
imp 6281 6338
all 6339
+ 903 1
= 6341 112
imp 6342 89
all 6343
imp 6344 89
imp 6345 1461
= 113 761
imp 6347 89
all 6348
imp 6349 89
= 1771 1035
= 169 3845
imp 6352 89
all 6353
imp 6354 89
imp 6355 286
all 6356
all 6357
* 3068 5
s 6359
= 902 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 435
= 17 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
imp 6373 89
imp 6358 6374
imp 6375 89
imp 6376 89
imp 247 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 1823
imp 6386 89
imp 6387 89
imp 6351 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6350 6402
imp 6403 89
imp 6346 6404
imp 6405 89
= 6341 369
imp 6407 89
all 6408
imp 6409 89
imp 6410 191
= 736 761
imp 6412 89
all 6413
imp 6414 89
= 1912 1035
imp 6385 1951
imp 6417 89
imp 6418 89
imp 6416 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6415 6433
imp 6434 89
imp 6411 6435
imp 6436 89
imp 3911 216
imp 3881 2010
imp 6439 89
imp 6440 89
imp 3917 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 3916 6455
imp 6456 89
imp 6438 6457
imp 6458 89
imp 6437 6459
imp 6406 6460
all 6461
all 6462
spec 2036 127 3258
spec 6463 112 6464
spec 6340 5 6465
spec 6259 1 6466
mp 1568 6467 3258
mp 1642 6468 3258
mp 1716 6168 6469
intro 6470
intro 6471
intro 6472
gen 6473
gen 6474
gen 6475
gen 6476
gen 6477
mp 2923 6020 6478
intro 6479
= 169 634
imp 6481 89
all 6482
imp 6483 89
imp 6484 2859
all 6485
all 6486
s 369
* 6488 5
s 6489
= 232 6490
imp 6491 89
all 6492
imp 6493 89
* 1 6490
+ 6495 51
= 17 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 6494 6501
imp 6502 89
imp 6503 89
imp 6487 6504
imp 6505 89
imp 6506 89
imp 247 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 2888 6515
all 6516
imp 251 2859
all 6518
all 6519
imp 6520 290
imp 6521 89
imp 6522 89
imp 247 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
ind 2888
spec 2368 51 3258
mp 6531 6532 6533
imp 848 2859
all 6535
all 6536
imp 6537 1357
imp 6538 89
imp 6539 89
imp 247 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
* 51 51
spec 56 51 3258
imp 754 2859
all 6551
all 6552
imp 6553 832
imp 6554 89
imp 6555 89
imp 247 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
s 5258
+ 6565 1
= 6566 857
imp 6567 89
all 6568
imp 6569 89
+ 862 5258
= 17 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6570 6576
imp 6577 89
imp 6578 89
imp 6537 6579
imp 6580 89
imp 6581 89
imp 247 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6564 6590
all 6591
spec 2432 51 3258
spec 6592 1 6593
spec 6591 51 6594
mp 2888 6595 3258
subst 6548 6549 51 6550 6596
intro 6597
gen 6598
mp 6517 6534 6599
mp 2889 6480 6600
intro 6601
imp 2695 89
all 6603
= 6341 127
imp 6605 89
all 6606
imp 6607 89
imp 6608 191
= 128 761
imp 6610 89
all 6611
imp 6612 89
= 1467 1035
imp 6385 2070
imp 6615 89
imp 6616 89
imp 6614 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6613 6631
imp 6632 89
imp 6609 6633
imp 6634 89
imp 6635 2093
imp 6636 89
imp 6637 89
imp 2066 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
spec 2108 112 3258
spec 6649 17 6650
= 2162 17
imp 6652 89
all 6653
imp 6654 89
= 2162 5
imp 6656 89
all 6657
imp 6658 89
imp 108 6659
imp 6655 6660
all 6661
spec 125 17 3258
spec 6662 1 6663
spec 3537 5 6664
imp 2160 3793
imp 2216 5481
imp 6667 89
imp 6668 89
imp 2192 6669
imp 6670 89
imp 6671 89
imp 2168 6672
imp 6673 89
imp 6674 89
all 6675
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
imp 2166 6686
imp 6687 89
imp 6666 6688
imp 6689 89
= 6341 590
imp 6691 89
all 6692
imp 6693 89
imp 6694 191
+ 590 1
= 6696 761
imp 6697 89
all 6698
imp 6699 89
+ 894 112
= 6701 1035
= 633 1122
imp 6703 89
all 6704
imp 6705 89
+ 1127 127
= 17 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6706 6712
imp 6713 89
imp 6714 89
imp 1118 6715
imp 6716 89
imp 6717 89
imp 247 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 1618
imp 6727 89
imp 6728 89
imp 6385 6729
imp 6730 89
imp 6731 89
imp 6702 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6700 6746
imp 6747 89
imp 6695 6748
imp 6749 89
imp 6750 2093
imp 6751 89
imp 6752 89
imp 1820 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 706
imp 6690 6762
+ 1043 1
= 6764 761
imp 6765 89
all 6766
imp 6767 89
imp 6768 191
+ 761 1
= 6770 794
imp 6771 89
all 6772
imp 6773 89
+ 1035 112
= 6775 1156
= 169 3952
imp 6777 89
all 6778
imp 6779 89
imp 6780 286
all 6781
all 6782
* 3170 5
s 6784
= 902 6785
imp 6786 89
all 6787
imp 6788 89
* 1 6785
+ 6790 435
= 17 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6789 6796
imp 6797 89
imp 6798 89
imp 6783 6799
imp 6800 89
imp 6801 89
imp 247 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
= 633 6360
imp 6811 89
all 6812
imp 6813 89
+ 6365 127
= 17 6815
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 6814 6820
imp 6821 89
imp 6822 89
imp 6358 6823
imp 6824 89
imp 6825 89
imp 247 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 1618
imp 6835 89
imp 6836 89
imp 6810 6837
imp 6838 89
imp 6839 89
imp 6776 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6774 6854
imp 6855 89
imp 6769 6856
imp 6857 89
imp 6858 2093
imp 6859 89
imp 6860 89
imp 1538 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 108
imp 6281 6870
all 6871
+ 1511 1
= 6873 435
imp 6874 89
all 6875
imp 6876 89
imp 6877 191
= 2162 894
imp 6879 89
all 6880
imp 6881 89
= 2167 1119
= 169 4292
imp 6884 89
all 6885
imp 6886 89
imp 6887 286
all 6888
all 6889
* 3846 5
s 6891
= 902 6892
imp 6893 89
all 6894
imp 6895 89
* 1 6892
+ 6897 435
= 17 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 6896 6903
imp 6904 89
imp 6905 89
imp 6890 6906
imp 6907 89
imp 6908 89
imp 247 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 2219
imp 6918 89
imp 6919 89
imp 6883 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6882 6934
imp 6935 89
imp 6878 6936
imp 6937 89
imp 6938 2093
imp 6939 89
imp 6940 89
imp 965 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 108
imp 6406 6950
all 6951
all 6952
spec 2256 127 3258
spec 6953 112 6954
spec 6872 17 6955
spec 6763 1 6956
mp 2511 6957 3258
mp 2695 6958 3258
mp 121 6665 6959
imp 5903 2055
imp 6961 89
imp 6962 89
imp 247 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6750 2821
imp 6972 89
imp 6973 89
imp 1820 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 934 5953
all 6983
all 6984
imp 6985 3042
imp 6986 89
imp 6987 89
imp 247 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 108
imp 6982 6997
imp 6858 2821
imp 6999 89
imp 7000 89
imp 1538 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
* 5 1035
s 7010
+ 7011 1
= 7012 272
imp 7013 89
all 7014
imp 7015 89
+ 277 7010
= 127 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7016 7022
imp 7023 89
imp 266 7024
imp 898 7025
all 7026
all 7027
imp 7028 3143
imp 7029 89
imp 7030 89
imp 247 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 108
imp 7009 7040
all 7041
imp 6938 2821
imp 7043 89
imp 7044 89
imp 965 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
* 5 1156
s 7054
+ 7055 1
= 7056 272
imp 7057 89
all 7058
imp 7059 89
+ 277 7054
= 127 7061
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 7060 7066
imp 7067 89
imp 266 7068
imp 1372 7069
all 7070
all 7071
imp 7072 1391
imp 7073 89
imp 7074 89
imp 247 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 108
imp 7053 7084
all 7085
all 7086
spec 2837 127 3258
spec 7087 112 7088
spec 7042 1 7089
spec 6998 5 7090
mp 2695 7091 3258
mp 6971 7092 3258
mp 204 6960 7093
mp 117 3258 7094
intro 7095
gen 7096
mp 6604 6651 7097
intro 7098
dne 7099
intro 7100
intro 7101
gen 7102
gen 7103
gen 7104
gen 7105
mp 2843 6602 7106
intro 7107
imp 3717 286
all 7109
all 7110
imp 7111 5741
imp 7112 89
imp 7113 89
imp 247 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 6224 2821
imp 7123 89
imp 7124 89
imp 7122 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 2811 108
imp 7133 7134
all 7135
all 7136
imp 2836 7137
all 7138
= 902 0
imp 7140 89
all 7141
imp 7142 89
imp 7143 191
= 2 435
imp 7145 89
all 7146
imp 7147 89
= 1233 761
imp 1503 2270
imp 7150 89
imp 7151 89
imp 7149 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7148 7166
imp 7167 89
imp 7144 7168
imp 7169 89
imp 7170 2821
imp 7171 89
imp 7172 89
imp 1282 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 5874 108
imp 7181 7182
all 7183
all 7184
ind 2836
= 17 1
imp 7187 121
spec 110 5 3258
spec 7188 1 7189
imp 251 2734
all 7191
all 7192
imp 7193 1330
imp 7194 89
imp 7195 89
imp 247 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 1342
spec 2337 17 3258
spec 7205 1 7206
mp 5874 7207 3258
subst 3691 1 51 7208 3697
= 2156 0
imp 7210 89
all 7211
imp 7212 89
imp 7213 191
= 2 583
imp 7215 89
all 7216
imp 7217 89
= 1233 794
imp 2192 2270
imp 7220 89
imp 7221 89
imp 7219 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7218 7236
imp 7237 89
imp 7214 7238
imp 7239 89
imp 7240 2093
imp 7241 89
imp 7242 89
imp 1282 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7251 1342
spec 2304 17 3258
spec 7252 5 7253
mp 7181 7254 3258
subst 7187 51 1 7209 7255
mp 104 7190 7256
intro 7257
intro 7258
gen 7259
gen 7260
mp 7185 7186 7261
imp 5914 89
all 7263
imp 754 5953
all 7265
all 7266
imp 7267 832
imp 7268 89
imp 7269 89
imp 247 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
spec 2437 112 3258
spec 7281 17 7282
imp 6761 89
all 7284
= 6764 127
imp 7286 89
all 7287
imp 7288 89
imp 7289 191
= 128 794
imp 7291 89
all 7292
imp 7293 89
= 1467 1156
imp 6810 2070
imp 7296 89
imp 7297 89
imp 7295 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7294 7312
imp 7313 89
imp 7290 7314
imp 7315 89
imp 7316 2093
imp 7317 89
imp 7318 89
imp 2066 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
spec 2108 127 3258
spec 7330 112 7331
imp 1108 2163
= 6696 583
imp 7334 89
all 7335
imp 7336 89
imp 7337 191
imp 7338 89
imp 7333 7339
imp 7340 89
imp 7341 89
all 7342
= 25 761
imp 7344 89
all 7345
imp 7346 89
= 8 590
imp 7347 7348
= 6770 17
imp 7350 89
all 7351
imp 7352 89
imp 7353 191
imp 7354 89
imp 7349 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
spec 2447 435 3258
spec 7360 127 7361
* 5 17
+ 7363 1
= 7364 127
imp 7365 89
all 7366
imp 7367 89
= 2162 7363
imp 7369 89
all 7370
imp 7371 89
* 17 112
= 1104 7373
imp 7374 89
all 7375
imp 7376 89
+ 7373 1
= 7378 5
imp 7379 89
all 7380
imp 7381 89
= 1104 5
imp 7383 89
all 7384
imp 7385 89
imp 7382 7386
imp 7377 7387
= 6696 17
imp 7389 89
all 7390
imp 7391 89
= 6696 5
imp 7393 89
all 7394
imp 7395 89
imp 108 7396
imp 7392 7397
all 7398
spec 125 127 3258
spec 7399 64 7400
spec 7388 112 7401
= 127 64
= 435 1
imp 7404 7386
spec 110 127 3258
spec 7405 64 7406
= 169 2615
imp 7408 89
all 7409
imp 7410 89
imp 7411 286
all 7412
all 7413
s 2556
* 7415 5
s 7416
= 633 7417
imp 7418 89
all 7419
imp 7420 89
* 1 7417
+ 7422 127
= 17 7423
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
imp 7421 7428
imp 7429 89
imp 7430 89
imp 7414 7431
imp 7432 89
imp 7433 89
imp 247 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
= 6764 2564
imp 7443 89
all 7444
imp 7445 89
imp 7446 191
+ 2564 1
= 7448 794
imp 7449 89
all 7450
imp 7451 89
+ 1035 51
+ 7453 112
= 7454 1156
+ 3845 51
= 169 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 286
all 7461
all 7462
s 2607
* 7464 5
s 7465
= 633 7466
imp 7467 89
all 7468
imp 7469 89
* 1 7466
+ 7471 127
= 17 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7470 7477
imp 7478 89
imp 7479 89
imp 7463 7480
imp 7481 89
imp 7482 89
imp 247 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 1618
imp 7492 89
imp 7493 89
imp 6810 7494
imp 7495 89
imp 7496 89
imp 7455 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7452 7511
imp 7512 89
imp 7447 7513
imp 7514 89
= 583 59
imp 7516 89
imp 7515 7517
imp 7518 89
imp 7519 89
imp 7442 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
+ 1119 51
= 169 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 286
all 7534
all 7535
s 7453
* 7537 5
s 7538
= 633 7539
imp 7540 89
all 7541
imp 7542 89
* 1 7539
+ 7544 127
= 17 7545
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 7543 7550
imp 7551 89
imp 7552 89
imp 7536 7553
imp 7554 89
imp 7555 89
imp 247 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
= 6873 2604
imp 7565 89
all 7566
imp 7567 89
imp 7568 191
+ 2604 1
= 7570 894
imp 7571 89
all 7572
imp 7573 89
+ 2615 112
= 7575 1119
+ 3952 51
= 169 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 286
all 7582
all 7583
+ 1111 51
s 7585
* 7586 5
s 7587
= 633 7588
imp 7589 89
all 7590
imp 7591 89
* 1 7588
+ 7593 127
= 17 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7592 7599
imp 7600 89
imp 7601 89
imp 7584 7602
imp 7603 89
imp 7604 89
imp 247 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 1618
imp 7614 89
imp 7615 89
imp 6917 7616
imp 7617 89
imp 7618 89
imp 7576 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7574 7633
imp 7634 89
imp 7569 7635
imp 7636 89
= 590 59
imp 7638 89
imp 7637 7639
imp 7640 89
imp 7641 89
imp 7564 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
= 5009 590
imp 6700 7651
= 6770 590
imp 7653 89
all 7654
imp 7655 89
imp 7656 1461
imp 7657 89
imp 7652 7658
imp 7659 89
= 6873 794
imp 7661 89
all 7662
imp 7663 89
imp 7664 191
+ 794 1
= 7666 894
imp 7667 89
all 7668
imp 7669 89
+ 1156 112
= 7671 1119
= 633 6785
imp 7673 89
all 7674
imp 7675 89
+ 6790 127
= 17 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7676 7682
imp 7683 89
imp 7684 89
imp 6783 7685
imp 7686 89
imp 7687 89
imp 247 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 1618
imp 7697 89
imp 7698 89
imp 6917 7699
imp 7700 89
imp 7701 89
imp 7672 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7670 7716
imp 7717 89
imp 7665 7718
imp 7719 89
imp 7720 2093
imp 7721 89
imp 7722 89
imp 2216 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
= 435 59
imp 7731 7732
imp 7660 7733
imp 7650 7734
+ 1476 1
= 7736 2556
imp 7737 89
all 7738
imp 7739 89
imp 7740 191
+ 2556 1
= 7742 1035
imp 7743 89
all 7744
imp 7745 89
+ 7529 112
= 7747 1148
= 169 4502
imp 7749 89
all 7750
imp 7751 89
imp 7752 286
all 7753
all 7754
* 3953 5
s 7756
= 902 7757
imp 7758 89
all 7759
imp 7760 89
* 1 7757
+ 7762 435
= 17 7763
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 7761 7768
imp 7769 89
imp 7770 89
imp 7755 7771
imp 7772 89
imp 7773 89
imp 247 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
+ 4292 51
= 169 7783
imp 7784 89
all 7785
imp 7786 89
imp 7787 286
all 7788
all 7789
s 7456
* 7791 5
s 7792
= 633 7793
imp 7794 89
all 7795
imp 7796 89
* 1 7793
+ 7798 127
= 17 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 7797 7804
imp 7805 89
imp 7806 89
imp 7790 7807
imp 7808 89
imp 7809 89
imp 247 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 1618
imp 7819 89
imp 7820 89
imp 7782 7821
imp 7822 89
imp 7823 89
imp 7748 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7746 7838
imp 7839 89
imp 7741 7840
imp 7841 89
= 761 59
imp 7843 89
imp 7842 7844
imp 7845 89
imp 7846 89
imp 2643 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
+ 590 5
= 7856 761
imp 6774 7857
= 7666 761
imp 7859 89
all 7860
imp 7861 89
imp 7862 1461
imp 7863 89
imp 7858 7864
imp 7865 89
= 7736 894
imp 7867 89
all 7868
imp 7869 89
imp 7870 191
+ 894 1
= 7872 1035
imp 7873 89
all 7874
imp 7875 89
+ 1119 112
= 7877 1148
= 633 6892
imp 7879 89
all 7880
imp 7881 89
+ 6897 127
= 17 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 7882 7888
imp 7889 89
imp 7890 89
imp 6890 7891
imp 7892 89
imp 7893 89
imp 247 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7902 1618
imp 7903 89
imp 7904 89
imp 7782 7905
imp 7906 89
imp 7907 89
imp 7878 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7876 7922
imp 7923 89
imp 7871 7924
imp 7925 89
imp 7926 2093
imp 7927 89
imp 7928 89
imp 1184 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 7516
imp 7866 7938
imp 7855 7939
all 7940
= 169 7585
imp 7942 89
all 7943
imp 7944 89
imp 7945 286
all 7946
all 7947
s 7529
* 7949 5
s 7950
= 633 7951
imp 7952 89
all 7953
imp 7954 89
* 1 7951
+ 7956 127
= 17 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7955 7962
imp 7963 89
imp 7964 89
imp 7948 7965
imp 7966 89
imp 7967 89
imp 247 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
+ 1157 1
= 7977 7453
imp 7978 89
all 7979
imp 7980 89
imp 7981 191
+ 7453 1
= 7983 1156
imp 7984 89
all 7985
imp 7986 89
+ 2607 112
= 7988 1111
= 169 4708
imp 7990 89
all 7991
imp 7992 89
imp 7993 286
all 7994
all 7995
* 4293 5
s 7997
= 902 7998
imp 7999 89
all 8000
imp 8001 89
* 1 7998
+ 8003 435
= 17 8004
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 8002 8009
imp 8010 89
imp 8011 89
imp 7996 8012
imp 8013 89
imp 8014 89
imp 247 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
+ 4502 51
= 169 8024
imp 8025 89
all 8026
imp 8027 89
imp 8028 286
all 8029
all 8030
s 7577
* 8032 5
s 8033
= 633 8034
imp 8035 89
all 8036
imp 8037 89
* 1 8034
+ 8039 127
= 17 8040
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 8038 8045
imp 8046 89
imp 8047 89
imp 8031 8048
imp 8049 89
imp 8050 89
imp 247 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8059 1618
imp 8060 89
imp 8061 89
imp 8023 8062
imp 8063 89
imp 8064 89
imp 7989 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 7987 8079
imp 8080 89
imp 7982 8081
imp 8082 89
imp 8083 2136
imp 8084 89
imp 8085 89
imp 7976 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
+ 761 5
= 8095 794
imp 7670 8096
= 7872 794
imp 8098 89
all 8099
imp 8100 89
imp 8101 1461
imp 8102 89
imp 8097 8103
imp 8104 89
= 7977 1035
imp 8106 89
all 8107
imp 8108 89
imp 8109 191
+ 1035 1
= 8111 1156
imp 8112 89
all 8113
imp 8114 89
+ 1148 112
= 8116 1111
= 633 7757
imp 8118 89
all 8119
imp 8120 89
+ 7762 127
= 17 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 8121 8127
imp 8128 89
imp 8129 89
imp 7755 8130
imp 8131 89
imp 8132 89
imp 247 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 1618
imp 8142 89
imp 8143 89
imp 8023 8144
imp 8145 89
imp 8146 89
imp 8117 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8115 8161
imp 8162 89
imp 8110 8163
imp 8164 89
imp 8165 2093
imp 8166 89
imp 8167 89
imp 6726 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 2092
imp 8105 8177
imp 8094 8178
all 8179
all 8180
+ 1120 1
= 8182 2593
imp 8183 89
all 8184
imp 8185 89
imp 8186 191
= 2599 1119
imp 8188 89
all 8189
imp 8190 89
= 2605 3845
v n21
= 169 8193
imp 8194 89
all 8195
imp 8196 89
imp 8197 286
all 8198
all 8199
* 4503 5
s 8201
= 902 8202
imp 8203 89
all 8204
imp 8205 89
* 1 8202
+ 8207 435
= 17 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8206 8213
imp 8214 89
imp 8215 89
imp 8200 8216
imp 8217 89
imp 8218 89
imp 247 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 2646
imp 8228 89
imp 8229 89
imp 8192 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8191 8244
imp 8245 89
imp 8187 8246
imp 8247 89
imp 8248 2136
imp 8249 89
imp 8250 89
imp 2592 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
= 128 1035
imp 8260 89
all 8261
imp 8262 89
= 135 894
imp 8263 8264
= 8111 127
imp 8266 89
all 8267
imp 8268 89
imp 8269 1461
imp 8270 89
imp 8265 8271
imp 8272 89
= 8182 583
imp 8274 89
all 8275
imp 8276 89
imp 8277 191
= 1104 1119
imp 8279 89
all 8280
imp 8281 89
= 1109 3845
imp 8227 2113
imp 8284 89
imp 8285 89
imp 8283 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8282 8300
imp 8301 89
imp 8278 8302
imp 8303 89
imp 8304 2093
imp 8305 89
imp 8306 89
imp 1094 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8315 2092
imp 8273 8316
imp 8259 8317
all 8318
all 8319
all 8320
spec 2702 583 3258
spec 8321 435 8322
spec 8181 127 8323
spec 7941 1 8324
spec 7735 5 8325
= 6873 112
imp 8327 89
all 8328
imp 8329 89
imp 8330 191
= 113 894
imp 8332 89
all 8333
imp 8334 89
= 1771 1119
imp 6917 1848
imp 8337 89
imp 8338 89
imp 8336 8339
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
imp 8335 8353
imp 8354 89
imp 8331 8355
imp 8356 89
imp 8357 7639
imp 8358 89
imp 8359 89
imp 1437 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
+ 435 51
= 844 1
+ 51 435
= 1 2593
+ 1 583
= 1104 8373
spec 15 435 3258
spec 8374 51 8375
refl 8369
law 8377
subst 8372 8369 8371 8376 8378
= 2593 1
+ 435 0
s 8381
+ 583 0
s 8383
= 8384 193
add0 435
law 8386
refl 8382
law 8388
subst 8385 8381 435 8387 8389
addS 435 0
law 8391
subst 8380 8382 634 8390 8392
subst 8372 8369 634 8393 8378
subst 8370 8369 8371 8376 8394
subst 8370 8371 8369 8379 8395
subst 8368 634 8369 8396 3258
mp 7528 8326 8397
mp 7341 8398 3258
mp 7009 8399 3258
mp 7403 7407 8400
mp 7372 7402 8401
* 590 112
+ 8403 1
= 8404 127
imp 8405 89
all 8406
imp 8407 89
= 7364 8403
imp 8409 89
all 8410
imp 8411 89
* 761 127
= 7378 8413
imp 8414 89
all 8415
imp 8416 89
+ 8413 1
= 8418 5
imp 8419 89
all 8420
imp 8421 89
imp 8422 7382
imp 8417 8423
* 112 127
+ 8425 1
= 8426 17
imp 8427 89
all 8428
imp 8429 89
= 8426 5
imp 8431 89
all 8432
imp 8433 89
imp 108 8434
imp 8430 8435
all 8436
* 583 17
spec 125 64 3258
spec 8437 8438 8439
spec 8424 112 8440
imp 7348 89
all 8442
imp 8443 89
* 761 5
= 7378 8445
imp 8446 89
all 8447
imp 8448 89
imp 121 8449
imp 7347 8450
= 113 794
imp 8452 89
all 8453
imp 8454 89
+ 419 1
* 794 5
= 8456 8457
imp 8458 89
all 8459
imp 8460 89
imp 108 8461
imp 8455 8462
all 8463
spec 157 1 3258
spec 156 583 8465
spec 8464 5 8466
spec 8451 17 8467
imp 6700 1105
imp 7656 191
imp 8470 89
imp 8469 8471
imp 8472 89
= 8 761
imp 8474 89
all 8475
imp 8476 89
imp 8473 8477
= 25 794
imp 8479 89
all 8480
imp 8481 89
imp 8482 8474
= 7666 17
imp 8484 89
all 8485
imp 8486 89
imp 8487 191
imp 8488 89
imp 8483 8489
imp 8490 89
= 8 794
imp 8492 89
all 8493
imp 8494 89
imp 8491 8495
all 8496
spec 2706 583 3258
spec 8497 435 8498
spec 8478 1 8499
mp 7341 8500 3258
mp 8444 8468 8501
imp 7028 919
imp 8503 89
imp 8504 89
imp 247 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 7720 2136
imp 8514 89
imp 8515 89
imp 2216 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 1039 7069
all 8525
all 8526
imp 8527 3242
imp 8528 89
imp 8529 89
imp 247 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 121
imp 8524 8539
imp 7926 2821
imp 8541 89
imp 8542 89
imp 1184 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
* 5 1119
s 8552
+ 8553 1
= 8554 272
imp 8555 89
all 8556
imp 8557 89
+ 277 8552
= 127 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8558 8564
imp 8565 89
imp 266 8566
imp 1507 8567
all 8568
all 8569
= 736 1513
imp 8571 89
all 8572
imp 8573 89
+ 1518 112
= 17 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8574 8580
imp 8581 89
imp 8582 89
imp 8570 8583
imp 8584 89
imp 8585 89
imp 247 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 108
imp 8551 8595
all 8596
spec 8597 5 3258
spec 8540 17 8598
mp 7009 8599 3258
mp 8513 8600 3258
mp 446 8502 8601
mp 8412 8441 8602
= 8438 112
= 8403 1
imp 8605 8422
spec 110 8438 3258
spec 8606 112 8607
= 1 127
= 127 1
* 17 583
= 1 8403
* 590 1
* 1 590
= 8613 8614
spec 66 583 3258
spec 8615 17 8616
refl 8438
law 8618
subst 8612 8438 8611 8617 8619
imp 5756 7025
all 8621
all 8622
= 2156 5761
imp 8624 89
all 8625
imp 8626 89
+ 5766 583
= 17 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 8627 8633
imp 8634 89
imp 8635 89
imp 8623 8636
imp 8637 89
imp 8638 89
imp 247 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
= 2156 1045
imp 8648 89
all 8649
imp 8650 89
+ 1050 583
= 17 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8651 8657
imp 8658 89
imp 8659 89
imp 8527 8660
imp 8661 89
imp 8662 89
imp 247 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 1917 7069
all 8672
all 8673
= 736 1923
imp 8675 89
all 8676
imp 8677 89
+ 1928 112
= 17 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8678 8684
imp 8685 89
imp 8686 89
imp 8674 8687
imp 8688 89
imp 8689 89
imp 247 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
* 112 590
= 1 8699
imp 8698 8700
imp 8671 8701
imp 8570 1527
imp 8703 89
imp 8704 89
imp 247 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 1583 8567
all 8714
all 8715
= 736 1589
imp 8717 89
all 8718
imp 8719 89
+ 1594 112
= 17 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 8720 8726
imp 8727 89
imp 8728 89
imp 8716 8729
imp 8730 89
imp 8731 89
imp 247 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
= 1 2719
imp 8740 8741
imp 8713 8742
all 8743
* 5 1148
s 8745
+ 8746 1
= 8747 272
imp 8748 89
all 8749
imp 8750 89
+ 277 8745
= 127 8752
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 8751 8757
imp 8758 89
imp 266 8759
imp 1372 8760
all 8761
all 8762
imp 8763 1426
imp 8764 89
imp 8765 89
imp 247 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 2781 8760
all 8775
all 8776
imp 8777 2800
imp 8778 89
imp 8779 89
imp 247 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
= 1 5885
imp 8788 8789
imp 8774 8790
all 8791
all 8792
spec 2818 583 3258
spec 8793 435 8794
spec 8744 17 8795
spec 8702 112 8796
mp 8513 8797 3258
mp 8647 8798 3258
subst 8610 8611 8438 8620 8799
refl 112
law 8801
subst 8609 112 8438 8800 8802
mp 8604 8608 8803
mp 8408 8603 8804
mp 7368 8402 8805
mp 2541 3258 8806
intro 8807
gen 8808
mp 7343 7362 8809
intro 8810
dne 8811
mp 132 3258 8812
intro 8813
gen 8814
mp 7285 7332 8815
intro 8816
dne 8817
mp 117 3258 8818
intro 8819
gen 8820
mp 7264 7283 8821
intro 8822
dne 8823
intro 8824
intro 8825
gen 8826
gen 8827
intro 8828
gen 8829
mp 7139 7262 8830
gen 8831
mp 2838 7108 8832
intro 8833
* 127 583
s 8835
+ 8836 1
= 8837 2786
imp 8838 89
all 8839
imp 8840 89
+ 2791 8835
= 17 8842
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 8841 8847
imp 8848 89
imp 8849 89
imp 2784 8850
imp 8851 89
imp 8852 89
imp 247 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 3403 5900
all 8862
all 8863
= 633 3408
imp 8865 89
all 8866
imp 8867 89
+ 3413 127
= 17 8869
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 8868 8874
imp 8875 89
imp 8876 89
imp 8864 8877
imp 8878 89
imp 8879 89
imp 247 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8864 3422
imp 8889 89
imp 8890 89
imp 247 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 8899 104
imp 8888 8900
imp 3717 5953
all 8902
all 8903
imp 8904 5741
imp 8905 89
imp 8906 89
imp 247 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8904 3736
imp 8916 89
imp 8917 89
imp 247 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 104
imp 8915 8927
all 8928
imp 1372 7025
all 8930
all 8931
imp 8932 1426
imp 8933 89
imp 8934 89
imp 247 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8932 1391
imp 8944 89
imp 8945 89
imp 247 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 104
imp 8943 8955
all 8956
all 8957
spec 2776 112 3258
spec 8958 168 8959
spec 8929 1 8960
spec 8901 2812 8961
mp 2811 8962 3258
s 8699
+ 8964 1
= 8965 3408
imp 8966 89
all 8967
imp 8968 89
+ 3413 8699
= 17 8970
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
imp 8969 8975
imp 8976 89
imp 8977 89
imp 8864 8978
imp 8979 89
imp 8980 89
imp 247 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 5914 8989
imp 848 5953
all 8991
all 8992
* 112 761
s 8994
+ 8995 1
= 8996 857
imp 8997 89
all 8998
imp 8999 89
+ 862 8994
= 17 9001
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 9000 9006
imp 9007 89
imp 9008 89
imp 8993 9009
imp 9010 89
imp 9011 89
imp 247 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 7278 9020
all 9021
spec 2432 112 3258
spec 9022 17 9023
spec 8990 5 9024
mp 2771 9025 3258
mp 8861 8963 9026
intro 9027
intro 9028
gen 9029
gen 9030
gen 9031
gen 9032
mp 2819 8834 9033
intro 9034
= 633 2786
imp 9036 89
all 9037
imp 9038 89
+ 2791 127
= 17 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9039 9045
imp 9046 89
imp 9047 89
imp 2784 9048
imp 9049 89
imp 9050 89
imp 247 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 2811 104
imp 9059 9060
all 9061
all 9062
imp 2775 9063
all 9064
imp 5863 1271
imp 9066 89
imp 9067 89
imp 247 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 5874 104
imp 9076 9077
all 9078
all 9079
ind 2775
spec 7205 5 7206
mp 9076 9082 3258
subst 7187 51 1 7209 9083
intro 9084
intro 9085
gen 9086
gen 9087
mp 9080 9081 9088
= 17 5915
imp 9090 89
imp 5914 9091
imp 9092 89
imp 9093 89
all 9094
imp 6996 5970
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 8899 9100
imp 8993 1357
imp 9102 89
imp 9103 89
imp 247 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
* 1 583
= 5 9113
imp 9114 89
imp 8954 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9112 9120
all 9121
spec 2759 112 3258
spec 9122 17 9123
spec 9101 5 9124
mp 9059 9125 3258
= 17 5968
imp 9127 89
imp 6996 9128
imp 9129 89
imp 9130 89
all 9131
imp 7039 9115
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 8926 9137
imp 848 7025
all 9139
all 9140
imp 9141 1357
imp 9142 89
imp 9143 89
imp 247 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
= 5 8614
imp 9153 89
imp 7083 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 9152 9159
all 9160
spec 2759 127 3258
spec 9161 112 9162
spec 9138 5 9163
mp 8888 9164 3258
= 112 17
= 8611 1
mp 9127 3258 3258
intro 9168
intro 9169
mp 9129 3258 9170
intro 9171
dne 9172
subst 5337 17 5968 9173 5727
= 8611 9113
imp 6985 954
imp 9176 89
imp 9177 89
imp 247 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 7039 7187
imp 8513 9187
imp 8527 1809
imp 9189 89
imp 9190 89
imp 247 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 8538 104
imp 9199 9200
all 9201
spec 9202 5 3258
spec 9188 1 9203
= 112 2339
imp 9205 89
imp 9186 9206
mp 9186 3258 3258
intro 9208
intro 9209
mp 9207 3258 9210
intro 9211
dne 9212
mp 9186 9204 9213
mp 6996 3258 3258
intro 9215
intro 9216
mp 9129 3258 9217
intro 9218
dne 9219
mp 6996 9214 9220
refl 2339
law 9222
subst 9175 5 1 9221 9223
subst 9167 5968 17 9174 9224
mp 9205 3258 3258
intro 9226
intro 9227
mp 9207 3258 9228
intro 9229
dne 9230
subst 8610 2339 17 9225 9231
mp 9166 3258 9232
intro 9233
gen 9234
mp 9132 9165 9235
intro 9236
dne 9237
mp 37 3258 9238
intro 9239
gen 9240
mp 9095 9126 9241
intro 9242
dne 9243
intro 9244
intro 9245
gen 9246
gen 9247
intro 9248
gen 9249
mp 9065 9089 9250
gen 9251
mp 2777 9035 9252
intro 9253
imp 9095 89
= 112 5968
imp 9256 89
imp 6996 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
* 634 17
s 9263
= 7 9264
imp 9265 89
all 9266
imp 9267 89
* 1 9264
+ 9269 5
= 112 9270
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
imp 9268 9275
imp 9276 89
imp 9277 89
all 9278
= 435 259
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 257 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
all 9289
spec 406 5 3258
spec 9290 1 9291
spec 404 112 9292
= 127 9113
imp 9294 89
imp 7039 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
spec 9298 1 3258
= 127 240
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 238 9306
imp 9307 89
= 583 259
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 257 9313
imp 9314 89
= 583 5892
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
imp 5891 9320
imp 9321 89
imp 9315 9322
imp 969 9323
all 9324
all 9325
= 169 974
imp 9327 89
all 9328
imp 9329 89
+ 979 17
= 127 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 9330 9336
imp 9337 89
imp 9338 89
imp 9326 9339
imp 9340 89
imp 9341 89
imp 9308 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
spec 6994 17 3258
* 51 17
s 9349
= 232 9350
imp 9351 89
all 9352
imp 9353 89
* 1 9350
+ 9355 51
= 112 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 9354 9361
imp 9362 89
* 270 127
s 9364
= 2721 9365
imp 9366 89
all 9367
imp 9368 89
* 1 9365
+ 9370 2719
= 435 9371
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 9369 9376
imp 9377 89
imp 818 9378
imp 1372 9379
all 9380
all 9381
imp 9382 9278
imp 9383 89
imp 9384 89
imp 9363 9385
imp 9386 89
spec 9345 5 3258
mp 9363 3258 3258
= 7 455
imp 9390 89
all 9391
imp 9392 89
* 1 455
+ 9394 5
= 583 9395
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 9393 9400
imp 9401 89
* 6488 435
s 9403
= 5887 9404
imp 9405 89
all 9406
imp 9407 89
* 1 9404
+ 9409 5885
= 583 9410
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 9408 9415
imp 9416 89
imp 9402 9417
imp 3916 9418
* 270 583
s 9420
= 5940 9421
imp 9422 89
all 9423
imp 9424 89
* 1 9421
+ 9426 5938
= 590 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 9425 9432
imp 9433 89
imp 599 9434
imp 3717 9435
all 9436
spec 9437 5 3258
spec 9419 1 9438
= 6696 938
imp 9440 89
all 9441
imp 9442 89
= 6770 5
imp 9444 89
all 9445
imp 9446 89
= 736 5
imp 9448 89
all 9449
imp 9450 89
imp 9447 9451
imp 6415 9452
= 633 17
imp 9454 89
all 9455
imp 9456 89
= 633 5
imp 9458 89
all 9459
imp 9460 89
imp 108 9461
imp 9457 9462
all 9463
spec 125 6 3258
spec 9464 583 9465
spec 9453 844 9466
mp 1372 9467 3258
spec 102 583 3258
mp 9443 9468 9469
mp 2781 9439 9470
mp 818 9471 3258
intro 9472
intro 9473
gen 9474
gen 9475
mp 9382 3258 9476
mp 9277 9477 3258
intro 9478
mp 9384 9389 9479
intro 9480
mp 9387 9388 9481
intro 9482
mp 9347 9348 9483
intro 9484
mp 6996 3258 9485
* 1643 17
s 9487
= 2308 9488
imp 9489 89
all 9490
imp 9491 89
* 1 9488
+ 9493 2306
= 112 9494
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
imp 9492 9499
imp 9500 89
= 633 9488
imp 9502 89
all 9503
imp 9504 89
+ 9493 127
= 112 9506
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 9505 9511
imp 9512 89
* 3056 112
s 9514
= 902 9515
imp 9516 89
all 9517
imp 9518 89
* 1 9515
+ 9520 435
= 127 9521
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
imp 9519 9526
imp 9527 89
= 7 9515
imp 9529 89
all 9530
imp 9531 89
+ 9520 5
= 127 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9532 9538
imp 9539 89
imp 9540 8610
imp 9528 9541
* 3158 127
s 9543
= 169 9544
imp 9545 89
all 9546
imp 9547 89
* 1 9544
+ 9549 17
= 435 9550
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 9548 9555
imp 9556 89
= 7 9544
imp 9558 89
all 9559
imp 9560 89
+ 9549 5
= 435 9562
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 9561 9567
imp 9568 89
imp 9569 104
imp 9557 9570
all 9571
= 169 455
imp 9573 89
all 9574
imp 9575 89
+ 9394 17
= 583 9577
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
imp 9576 9582
imp 9583 89
imp 9402 104
imp 9584 9585
all 9586
all 9587
= 590 533
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 531 9593
imp 9594 89
= 590 688
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
imp 687 9600
imp 9601 89
imp 9602 104
imp 9595 9603
all 9604
all 9605
all 9606
spec 701 17 3258
spec 9607 5 9608
spec 9588 632 9609
spec 9572 112 9610
spec 9542 5968 9611
mp 9513 9612 3258
= 902 634
imp 9614 89
all 9615
imp 9616 89
= 2156 844
imp 9618 89
all 9619
imp 9620 89
* 844 112
s 9622
= 7 9623
imp 9624 89
all 9625
imp 9626 89
* 1 9623
+ 9628 5
= 127 9629
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 9627 9634
imp 9635 89
= 2372 9515
imp 9637 89
all 9638
imp 9639 89
+ 9520 2370
= 127 9641
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 9640 9646
imp 9647 89
imp 9636 9648
imp 9621 9649
imp 2781 9379
all 9651
spec 9652 127 3258
spec 9650 1 9653
spec 92 632 3258
mp 9617 9654 9655
mp 9277 9656 3258
mp 9501 9613 9657
mp 9256 9486 9658
intro 9659
mp 9259 9301 9660
intro 9661
mp 9300 3258 9662
intro 9663
gen 9664
mp 9279 9293 9665
intro 9666
dne 9667
intro 9668
mp 1356 3258 3258
intro 9670
intro 9671
mp 2708 3258 9672
intro 9673
dne 9674
mp 1356 9669 9675
intro 9676
mp 2402 3258 3258
intro 9678
intro 9679
mp 2708 3258 9680
intro 9681
dne 9682
mp 2402 9677 9683
intro 9684
mp 2709 3258 3258
intro 9686
intro 9687
mp 2711 3258 9688
intro 9689
dne 9690
mp 2709 9685 9691
intro 9692
mp 247 3258 3258
intro 9694
intro 9695
mp 2711 3258 9696
intro 9697
dne 9698
mp 247 9693 9699
intro 9700
mp 2712 9701 3258
mp 9262 3258 9702
intro 9703
gen 9704
mp 2714 3258 9705
intro 9706
dne 9707
mp 9255 3258 9708
intro 9709
gen 9710
mp 2717 3258 9711
intro 9712
dne 9713
intro 9714
gen 9715
gen 9716
gen 9717
mp 2760 9254 9718
intro 9719
imp 117 89
= 13 17
spec 348 5 3258
+ 5 17
= 9724 1
mp 2439 3258 3258
intro 9726
intro 9727
mp 2442 3258 9728
intro 9729
dne 9730
imp 706 89
imp 9732 434
spec 206 17 3258
spec 9733 5 9734
mp 9721 9735 3258
mp 446 9731 9736
spec 15 1 3258
spec 14 5 9738
subst 9725 8 17 9737 9739
mp 9722 9723 9740
intro 9741
mp 350 3258 9742
intro 9743
mp 2440 3258 3258
intro 9745
intro 9746
mp 2442 3258 9747
intro 9748
dne 9749
mp 117 9750 3258
subst 3691 1 0 9751 3697
spec 97 17 3258
subst 434 0 1 9752 9753
mp 350 3258 9754
intro 9755
mp 9721 9744 9756
intro 9757
dne 9758
intro 9759
gen 9760
gen 9761
gen 9762
mp 2707 9720 9763
intro 9764
imp 937 3042
imp 9766 89
imp 9767 89
imp 247 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
spec 888 112 3258
= 112 69
imp 2134 89
all 9781
= 6341 17
imp 9783 89
all 9784
imp 9785 89
imp 9786 191
= 1033 1035
imp 6385 1735
imp 9789 89
imp 9790 89
imp 9788 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 7347 9805
imp 9806 89
imp 9787 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
spec 2041 435 3258
spec 9812 127 9813
= 127 419
+ 590 51
= 6341 9816
imp 9817 89
all 9818
imp 9819 89
imp 9820 191
+ 9816 1
= 9822 761
imp 9823 89
all 9824
imp 9825 89
+ 2556 112
= 9827 1035
imp 7976 1618
imp 9829 89
imp 9830 89
imp 6385 9831
imp 9832 89
imp 9833 89
imp 9828 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9826 9848
imp 9849 89
imp 9821 9850
imp 9851 89
imp 9852 89
all 9853
= 6764 17
imp 9855 89
all 9856
imp 9857 89
imp 9858 191
= 1033 1156
imp 6810 1735
imp 9861 89
imp 9862 89
imp 9860 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 8482 9877
imp 9878 89
imp 9859 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
spec 2041 583 3258
spec 9884 8369 9885
* 127 112
= 435 9887
= 583 1
* 844 17
* 9890 1
* 938 112
* 9892 5
= 9893 1
* 1 844
* 17 9895
* 5 938
* 112 9897
= 9898 1
* 5 127
* 17 9900
* 435 127
= 1 9902
* 17 435
* 112 9904
= 5282 9905
imp 6694 1461
imp 6726 1544
imp 9908 89
imp 9909 89
imp 6385 9910
imp 9911 89
imp 9912 89
imp 6702 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 6700 9927
imp 9928 89
imp 9907 9929
imp 9930 89
imp 7732 89
imp 7720 9932
imp 9933 89
imp 9934 89
imp 2216 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 7926 7517
imp 9944 89
imp 9945 89
imp 1184 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 1510 5050
imp 9955 89
imp 9956 89
imp 247 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
= 127 324
imp 6858 9966
imp 9965 9967
imp 9954 9968
imp 8165 7639
imp 9970 89
imp 9971 89
imp 6726 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 7720 7732
imp 2216 9981
imp 9980 9982
all 9983
= 8182 1156
imp 9985 89
all 9986
imp 9987 89
imp 9988 191
+ 1156 1
= 9990 1119
imp 9991 89
all 9992
imp 9993 89
+ 1111 112
= 9995 3845
= 633 7998
imp 9997 89
all 9998
imp 9999 89
+ 8003 127
= 17 10001
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
imp 10000 10006
imp 10007 89
imp 10008 89
imp 7996 10009
imp 10010 89
imp 10011 89
imp 247 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 1618
imp 10021 89
imp 10022 89
imp 8227 10023
imp 10024 89
imp 10025 89
imp 9996 10026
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
imp 10037 89
all 10038
imp 10039 89
imp 9994 10040
imp 10041 89
imp 9989 10042
imp 10043 89
imp 10044 2136
imp 10045 89
imp 10046 89
imp 6834 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 7926 2092
imp 1184 10056
imp 10055 10057
all 10058
all 10059
+ 3068 1
= 10061 583
imp 10062 89
all 10063
imp 10064 89
imp 10065 191
= 1104 1148
imp 10067 89
all 10068
imp 10069 89
= 1109 3952
v n22
= 169 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 286
all 10077
all 10078
* 4709 5
s 10080
= 902 10081
imp 10082 89
all 10083
imp 10084 89
* 1 10081
+ 10086 435
= 17 10087
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 10085 10092
imp 10093 89
imp 10094 89
imp 10079 10095
imp 10096 89
imp 10097 89
imp 247 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 2113
imp 10107 89
imp 10108 89
imp 10071 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10070 10123
imp 10124 89
imp 10066 10125
imp 10126 89
imp 10127 2136
imp 10128 89
imp 10129 89
imp 1094 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
= 7977 127
imp 10139 89
all 10140
imp 10141 89
imp 10142 191
= 128 1156
imp 10144 89
all 10145
imp 10146 89
= 1467 1111
imp 8023 2070
imp 10149 89
imp 10150 89
imp 10148 10151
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
imp 10162 89
all 10163
imp 10164 89
imp 10147 10165
imp 10166 89
imp 10143 10167
imp 10168 89
imp 10169 2092
imp 2066 10170
imp 10138 10171
all 10172
all 10173
all 10174
spec 2154 590 3258
spec 10175 583 10176
spec 10060 112 10177
spec 9984 17 10178
spec 9969 5 10179
mp 9943 10180 3258
mp 1070 10181 3258
mp 9931 10182 3258
subst 8609 112 69 10183 8802
* 435 419
= 10185 1
* 17 127
* 5 10187
= 1 9905
= 9905 1
* 7363 127
* 7373 1
* 17 324
= 10192 10193
* 148 1
* 112 59
= 10195 10196
all 10197
spec 86 5 3258
spec 10198 17 10199
spec 10194 127 10200
* 69 127
* 419 435
= 10203 5968
= 324 2749
spec 66 17 3258
spec 10205 5 10206
refl 10202
law 10208
subst 10204 69 7363 10207 10209
= 1 10203
* 419 1
* 112 70
= 10212 10213
* 127 5
* 10215 1
* 127 59
= 10216 10217
all 10218
spec 86 17 3258
spec 10219 5 10220
spec 10214 127 10221
subst 10211 10202 9901 10222 10209
subst 10190 10202 10191 10210 10223
subst 10190 10191 10188 10201 10224
refl 9901
law 10226
subst 10189 9901 10188 10225 10227
* 127 7363
* 435 7373
= 10230 1
* 5 146
* 435 112
* 17 10233
= 10234 70
= 5282 5968
spec 66 127 3258
spec 10236 17 10237
refl 10232
law 10239
subst 10235 146 10187 10238 10240
* 9900 17
* 9904 1
* 17 5282
= 10243 10244
spec 10198 127 10199
spec 10245 17 10246
* 10215 17
* 435 17
* 10249 112
= 10250 2749
spec 10236 5 10237
refl 10248
law 10253
subst 10251 10215 9900 10252 10254
= 1 10250
* 10249 1
* 435 70
= 10257 10258
* 583 5
* 10260 1
* 583 59
= 10261 10262
all 10263
spec 86 127 3258
spec 10264 5 10265
spec 10259 17 10266
subst 10256 10248 10229 10267 10254
subst 10231 10248 10242 10255 10268
subst 10231 10242 10232 10247 10269
subst 10231 10232 10188 10241 10270
= 10185 5282
* 127 69
refl 10273
law 10274
subst 10272 69 7363 10207 10275
subst 10186 10229 10188 10271 10276
subst 10186 10188 9901 10228 10277
subst 9906 69 112 10184 10278
refl 9887
law 10280
subst 9903 9887 9901 10279 10281
= 9898 324
= 6227 590
imp 6700 10284
imp 7656 1102
imp 10286 89
imp 10285 10287
imp 10288 89
= 6341 938
imp 10290 89
all 10291
imp 10292 89
imp 10293 191
= 1097 761
imp 10295 89
all 10296
imp 10297 89
+ 1511 112
= 10299 1035
= 633 3180
imp 10301 89
all 10302
imp 10303 89
+ 3185 127
= 17 10305
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 10304 10310
imp 10311 89
imp 10312 89
imp 3177 10313
imp 10314 89
imp 10315 89
imp 247 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 1618
imp 10325 89
imp 10326 89
imp 6385 10327
imp 10328 89
imp 10329 89
imp 10300 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10298 10344
imp 10345 89
imp 10294 10346
imp 10347 89
imp 6768 2480
imp 6834 2487
imp 10350 89
imp 10351 89
imp 6810 10352
imp 10353 89
imp 10354 89
imp 6776 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 6774 10369
imp 10370 89
imp 10349 10371
imp 10372 89
= 6764 903
imp 10374 89
all 10375
imp 10376 89
imp 10377 1461
= 6341 794
imp 10379 89
all 10380
imp 10381 89
+ 1476 112
= 10383 1156
= 633 3856
imp 10385 89
all 10386
imp 10387 89
+ 3861 127
= 17 10389
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 10388 10394
imp 10395 89
imp 10396 89
imp 3853 10397
imp 10398 89
imp 10399 89
imp 247 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 1544
imp 10409 89
imp 10410 89
imp 6810 10411
imp 10412 89
imp 10413 89
imp 10384 10414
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
imp 10425 89
all 10426
imp 10427 89
imp 10382 10428
imp 10429 89
imp 10378 10430
imp 10431 89
imp 6774 6697
imp 7862 191
imp 10434 89
imp 10433 10435
imp 10436 89
= 9897 70
imp 10437 10438
imp 10432 10439
imp 10373 10440
imp 7664 3793
imp 7696 5481
imp 10443 89
imp 10444 89
imp 6917 10445
imp 10446 89
imp 10447 89
imp 7672 10448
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
imp 10459 89
all 10460
imp 10461 89
imp 7670 10462
imp 10463 89
imp 10442 10464
imp 10465 89
= 6873 1043
imp 10467 89
all 10468
imp 10469 89
imp 10470 1461
= 6764 894
imp 10472 89
all 10473
imp 10474 89
+ 1157 112
= 10476 1119
= 633 3963
imp 10478 89
all 10479
imp 10480 89
+ 3968 127
= 17 10482
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 10481 10487
imp 10488 89
imp 10489 89
imp 3960 10490
imp 10491 89
imp 10492 89
imp 247 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10501 1544
imp 10502 89
imp 10503 89
imp 6917 10504
imp 10505 89
imp 10506 89
imp 10477 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10475 10521
imp 10522 89
imp 10471 10523
imp 10524 89
imp 7670 6771
imp 8101 191
imp 10527 89
imp 10526 10528
imp 10529 89
* 5 903
= 10531 324
imp 10530 10532
imp 10525 10533
imp 10466 10534
all 10535
imp 7870 2480
imp 7902 2487
imp 10538 89
imp 10539 89
imp 7782 10540
imp 10541 89
imp 10542 89
imp 7878 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 7876 10557
imp 10558 89
imp 10537 10559
imp 10560 89
= 7736 1511
imp 10562 89
all 10563
imp 10564 89
imp 10565 1461
= 6873 1035
imp 10567 89
all 10568
imp 10569 89
+ 1120 112
= 10571 1148
= 633 4403
imp 10573 89
all 10574
imp 10575 89
+ 4408 127
= 17 10577
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 10576 10582
imp 10583 89
imp 10584 89
imp 4401 10585
imp 10586 89
imp 10587 89
imp 247 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10596 1544
imp 10597 89
imp 10598 89
imp 7782 10599
imp 10600 89
imp 10601 89
imp 10572 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10570 10616
imp 10617 89
imp 10566 10618
imp 10619 89
imp 7876 7667
= 8111 894
imp 10622 89
all 10623
imp 10624 89
imp 10625 191
imp 10626 89
imp 10621 10627
imp 10628 89
* 5 1043
= 10630 70
imp 10629 10631
imp 10620 10632
imp 10561 10633
all 10634
all 10635
imp 10142 2480
imp 8023 2490
imp 10638 89
imp 10639 89
imp 10148 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 10147 10654
imp 10655 89
imp 10637 10656
imp 10657 89
= 7977 632
imp 10659 89
all 10660
imp 10661 89
imp 10662 1461
= 633 1156
imp 10664 89
all 10665
imp 10666 89
= 1578 1111
imp 8023 2515
imp 10669 89
imp 10670 89
imp 10668 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10667 10685
imp 10686 89
imp 10663 10687
imp 10688 89
= 113 1035
imp 10147 10690
= 9990 127
imp 10692 89
all 10693
imp 10694 89
imp 10695 191
imp 10696 89
imp 10691 10697
imp 10698 89
imp 10699 2547
imp 10689 10700
imp 10658 10701
all 10702
all 10703
all 10704
spec 2554 590 3258
spec 10705 583 10706
spec 10636 5 10707
spec 10536 1 10708
spec 10441 127 10709
mp 9931 10710 3258
= 6764 5
imp 10712 89
all 10713
imp 10714 89
imp 10715 1461
= 892 1156
imp 965 1544
imp 10718 89
imp 10719 89
imp 6810 10720
imp 10721 89
imp 10722 89
imp 10717 10723
imp 10724 89
imp 10725 89
all 10726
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
imp 8495 10737
imp 10738 89
imp 10716 10739
imp 10740 89
= 9816 1
+ 51 583
= 1 938
= 938 1
+ 1 590
= 6696 10746
spec 15 583 3258
spec 10747 51 10748
= 1 9816
+ 590 0
s 10751
= 10752 193
add0 583
law 10754
refl 8384
law 10756
subst 10753 8383 583 10755 10757
addS 583 0
law 10759
subst 10742 8384 844 10758 10760
refl 2593
law 10762
subst 10750 2593 844 10761 10763
subst 10745 2593 10743 10749 10764
refl 844
law 10766
subst 10744 844 10743 10765 10767
subst 10742 10743 844 10768 10749
subst 10741 2593 844 10769 3258
mp 10348 10711 10770
mp 10289 10771 3258
refl 9896
law 10773
subst 10283 9895 9900 10772 10774
subst 9899 9901 9887 10282 10775
* 1 17
* 1 8611
+ 10777 10778
= 1 9898
+ 1 9113
* 17 10781
+ 5 2370
* 112 10783
= 10784 1
* 17 9113
+ 70 10786
* 112 2370
+ 148 10788
= 10789 1
+ 10777 10786
+ 2812 10788
+ 2812 1
= 10792 10793
= 10788 1
* 10777 583
* 2812 1
* 5 324
= 10797 10798
spec 86 1 3258
spec 85 17 10800
spec 10799 583 10801
* 70 583
* 148 590
= 10804 8614
spec 10205 1 10206
refl 10803
law 10807
subst 10805 70 10777 10806 10808
= 1 10804
spec 10219 1 10220
spec 10197 583 10811
subst 10810 10803 10786 10812 10808
subst 10795 10803 10796 10809 10813
subst 10795 10796 10778 10802 10814
refl 10791
law 10816
subst 10794 10786 10778 10815 10817
+ 1 10788
= 10789 10819
refl 10787
law 10821
subst 10820 70 10777 10806 10822
subst 10790 10791 10779 10818 10823
* 112 8
+ 148 324
= 10825 10826
* 127 8
+ 10215 5277
= 10828 10829
all 10830
spec 74 17 3258
spec 10831 1 10832
spec 10827 9113 10833
subst 10785 10787 10779 10824 10834
= 9897 1
* 1 10743
+ 51 590
* 5 10838
= 10839 1
+ 52 9113
+ 2844 2370
+ 1 2370
= 10842 10843
spec 53 1 3258
refl 10841
law 10846
subst 10844 52 1 10845 10847
* 5 302
+ 2844 59
= 10849 10850
spec 74 1 3258
spec 73 51 10852
spec 10851 583 10853
subst 10840 10841 10781 10848 10854
= 9897 59
refl 9895
law 10857
subst 10856 844 10743 10765 10858
subst 10836 10837 10781 10855 10859
subst 10283 9895 10781 10860 10774
subst 9899 10782 10779 10835 10861
subst 10780 9896 10779 10862 10774
+ 17 8611
* 10864 1
+ 112 8699
* 10866 5
= 10867 1
* 8611 1
+ 70 10869
* 8699 5
+ 148 10871
= 10872 1
+ 10777 10869
+ 2812 10871
= 10875 10793
= 10871 1
* 583 1
* 17 10878
* 590 5
* 112 10880
= 10881 324
spec 8615 1 8616
refl 10879
law 10884
subst 10882 10878 9113 10883 10885
* 8699 1
* 112 8613
= 10887 10888
spec 10219 583 10220
spec 10889 1 10890
subst 10877 10879 10786 10886 10891
subst 10877 10786 10778 10815 10892
refl 10874
law 10894
subst 10876 10869 10778 10893 10895
+ 1 10871
= 10872 10897
refl 10870
law 10899
subst 10898 70 10777 10806 10900
subst 10873 10874 10779 10896 10901
* 10866 1
+ 324 10887
= 10903 10904
+ 127 5
* 10906 1
+ 5277 59
= 10907 10908
all 10909
spec 80 17 3258
spec 10910 8611 10911
spec 10905 1 10912
subst 10868 10870 10779 10902 10913
= 9893 64
= 9892 1
* 10743 17
* 10838 112
= 10918 1
+ 9349 8438
* 51 112
+ 10921 8403
= 10922 1
+ 17 8438
+ 112 8403
= 10925 113
refl 10924
law 10927
subst 10926 8438 8611 8617 10928
+ 1 8403
= 10922 10930
spec 56 17 3258
refl 10920
law 10933
subst 10931 9349 17 10932 10934
subst 10923 10924 10864 10929 10935
* 10838 1
+ 55 8613
= 10937 10938
+ 51 5
* 10940 1
+ 55 59
= 10941 10942
all 10943
spec 80 51 3258
spec 10944 583 10945
spec 10939 17 10946
subst 10919 10920 10864 10936 10947
= 9892 2749
refl 9890
law 10950
subst 10949 844 10743 10765 10951
subst 10916 10917 10864 10948 10952
refl 9891
law 10954
subst 10915 9890 10864 10953 10955
subst 9894 10865 10779 10914 10956
subst 9894 10779 9896 10863 10957
subst 9894 9896 9887 10776 10958
= 169 7453
imp 10960 89
all 10961
imp 10962 89
imp 10963 286
all 10964
all 10965
* 1043 435
s 10967
+ 10968 1
s 2604
* 10970 5
s 10971
= 10969 10972
imp 10973 89
all 10974
imp 10975 89
* 1 10972
+ 10977 10967
= 17 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10976 10983
imp 10984 89
imp 10985 89
imp 10966 10986
imp 10987 89
imp 10988 89
imp 247 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
* 1511 583
s 10998
+ 10999 1
= 11000 7417
imp 11001 89
all 11002
imp 11003 89
+ 7422 10998
= 17 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 11004 11010
imp 11011 89
imp 11012 89
imp 7414 11013
imp 11014 89
imp 11015 89
imp 247 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
* 9892 1
= 583 11025
imp 7515 11026
imp 11024 11027
imp 7855 11028
= 794 59
imp 11030 89
imp 8083 11031
imp 11032 89
imp 11033 89
imp 7976 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 7637 7638
imp 7564 11043
imp 11042 11044
all 11045
= 8182 2615
imp 11047 89
all 11048
imp 11049 89
imp 11050 191
+ 2615 1
= 11052 1119
imp 11053 89
all 11054
imp 11055 89
+ 7585 112
= 11057 3845
+ 4708 51
= 169 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 286
all 11064
all 11065
s 7783
* 11067 5
s 11068
= 633 11069
imp 11070 89
all 11071
imp 11072 89
* 1 11069
+ 11074 127
= 17 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 11073 11080
imp 11081 89
imp 11082 89
imp 11066 11083
imp 11084 89
imp 11085 89
imp 247 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
imp 11094 1618
imp 11095 89
imp 11096 89
imp 8227 11097
imp 11098 89
imp 11099 89
imp 11058 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11056 11114
imp 11115 89
imp 11051 11116
imp 11117 89
imp 11118 2136
imp 11119 89
imp 11120 89
imp 7491 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 7842 2092
imp 2643 11130
imp 11129 11131
all 11132
all 11133
spec 10175 2593 10176
spec 11134 435 11135
spec 11046 9890 11136
spec 11029 1 11137
mp 7650 11138 3258
imp 582 286
all 11140
all 11141
= 11000 2863
imp 11143 89
all 11144
imp 11145 89
+ 2868 10998
= 17 11147
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 11146 11152
imp 11153 89
imp 11154 89
imp 11142 11155
imp 11156 89
imp 11157 89
imp 247 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
subst 10750 2593 10743 10749 10763
subst 10745 10743 2593 11167 10765
imp 1510 8583
imp 11169 89
imp 11170 89
imp 247 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
* 1511 112
s 11180
+ 11181 1
= 11182 1589
imp 11183 89
all 11184
imp 11185 89
+ 1594 11180
= 17 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11186 11192
imp 11193 89
imp 11194 89
imp 1586 11195
imp 11196 89
imp 11197 89
imp 247 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11179 11206
spec 884 583 3258
spec 11207 17 11208
mp 1070 11209 3258
subst 11166 844 2593 11168 11210
mp 10997 11139 11211
mp 9852 11212 3258
subst 9889 9891 9887 10959 11213
mp 9888 3258 11214
intro 11215
gen 11216
mp 9854 9886 11217
intro 11218
dne 11219
mp 9815 3258 11220
intro 11221
gen 11222
mp 9782 9814 11223
intro 11224
dne 11225
mp 9780 3258 11226
intro 11227
gen 11228
mp 9778 9779 11229
intro 11230
dne 11231
intro 11232
intro 11233
intro 11234
gen 11235
gen 11236
gen 11237
gen 11238
gen 11239
mp 2703 9765 11240
intro 11241
imp 1460 89
* 17 369
+ 2546 11244
+ 70 11244
= 11245 11246
* 17 632
+ 11248 1
+ 148 1
= 11249 11250
= 11248 148
imp 11251 11252
* 112 634
+ 11254 1
= 11255 8
= 11254 5
imp 11256 11257
all 11258
spec 40 2546 3258
spec 11259 70 11260
spec 11253 11244 11261
* 112 632
+ 11248 11263
= 11264 1
* 18 369
* 4916 632
= 11267 1
* 632 17
* 193 112
+ 148 11263
= 11270 11271
= 1 10906
mp 2537 3258 3258
intro 11274
intro 11275
mp 2544 3258 11276
intro 11277
dne 11278
= 2156 5
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
imp 11284 4022
spec 1316 127 3258
spec 11285 112 11286
mp 11243 11287 3258
mp 1466 11279 11288
refl 113
law 11290
subst 11273 113 127 11289 11291
subst 4923 127 113 11292 4925
s 10906
* 11294 112
= 11295 1
+ 17 7373
+ 10777 11297
= 1 11271
= 11271 1
+ 10777 11244
+ 2812 11263
= 11302 10793
= 11263 1
* 17 3293
+ 51 127
* 112 11306
= 11307 1
* 17 51
+ 11309 7373
+ 5258 8425
+ 1 8425
= 11311 11312
spec 53 17 3258
refl 11310
law 11315
subst 11313 11309 17 11314 11316
* 112 302
+ 5258 324
= 11318 11319
spec 10831 51 10832
spec 11320 112 11321
subst 11308 11310 11297 11317 11322
= 11263 324
refl 11244
law 11325
subst 11324 369 3293 3317 11326
subst 11304 11305 11297 11323 11327
refl 11301
law 11329
subst 11303 11244 11297 11328 11330
+ 1 11263
= 11271 11332
refl 11246
law 11334
subst 11333 70 10777 10806 11335
subst 11300 11301 11298 11331 11336
subst 11299 11246 11298 11337 11335
+ 1 112
+ 51 11339
* 11340 17
+ 5 127
+ 51 11342
* 11343 112
= 11344 1
+ 10777 7373
+ 17 11346
+ 112 10793
+ 2812 113
= 11348 11349
+ 127 8
+ 5 128
= 11351 11352
all 11353
spec 34 17 3258
spec 11354 10777 11355
spec 11350 7373 11356
* 11339 17
+ 9349 11358
* 11342 112
+ 10921 11360
= 11361 1
+ 17 11358
+ 112 11360
= 11364 113
= 11360 1
+ 10777 419
+ 2812 9887
= 11368 10793
= 5277 5915
spec 66 112 3258
spec 11370 17 11371
refl 11367
law 11373
subst 11369 419 7373 11372 11374
* 11342 1
+ 59 5277
= 11376 11377
spec 80 1 3258
spec 79 112 11379
spec 11378 17 11380
subst 11366 11367 11346 11375 11381
refl 11363
law 11383
subst 11365 11358 11346 11382 11384
+ 1 11360
= 11361 11386
refl 11359
law 11388
subst 11387 9349 17 10932 11389
subst 11362 11363 11347 11385 11390
* 11343 1
+ 55 11376
= 11392 11393
spec 10944 11339 10945
spec 11394 17 11395
subst 11345 11359 11347 11391 11396
subst 11345 11347 11298 11357 11397
= 11295 2749
s 113
= 11294 1
+ 11339 51
+ 11342 51
= 11403 1
+ 1 3293
+ 5 302
+ 51 8
= 11406 11407
spec 34 1 3258
spec 33 51 11409
spec 11408 112 11410
+ 1 3290
+ 5 3291
= 11413 8
refl 11412
law 11415
subst 11414 3290 3293 3299 11416
+ 11342 1
= 11418 11352
spec 23 1 3258
spec 22 112 11420
spec 11419 51 11421
subst 11404 11412 11405 11417 11422
subst 11404 11405 11340 11411 11423
s 11339
= 1 11403
+ 11339 0
s 11427
+ 11342 0
s 11429
= 11430 193
add0 11339
law 11432
refl 11428
law 11434
subst 11431 11427 11339 11433 11435
addS 11339 0
law 11437
subst 11404 11428 11425 11436 11438
refl 11402
law 11440
subst 11426 11402 11425 11439 11441
= 11294 193
spec 3297 1 3298
refl 11400
law 11445
subst 11443 113 11339 11444 11446
subst 11401 11425 11402 11442 11447
subst 11401 11402 11340 11424 11448
* 11400 17
refl 11450
law 11451
subst 11399 11400 11340 11449 11452
subst 11296 11341 11298 11398 11453
subst 11296 11298 11246 11338 11454
subst 11272 113 127 11293 11455
* 634 112
= 1 11457
= 18 0
imp 1648 11459
+ 583 435
* 59 11461
= 11462 17
imp 11463 89
imp 999 11464
imp 11465 89
imp 11466 89
imp 1614 11467
imp 11468 89
imp 11469 89
imp 1685 11470
imp 11471 89
imp 11472 89
imp 1650 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
imp 638 11487
imp 11488 89
imp 11460 11489
imp 11490 89
* 1 632
= 11457 11492
imp 6076 11493
imp 6690 11494
* 1 634
= 973 11496
imp 6134 11497
imp 6281 11498
all 11499
= 939 2472
imp 3938 11501
imp 6406 11502
all 11503
all 11504
spec 2478 127 3258
spec 11505 112 11506
spec 11500 17 11507
spec 11495 18 11508
mp 2511 11509 3258
= 113 0
imp 6024 11511
+ 590 127
* 59 11513
= 11514 17
imp 11515 89
imp 999 11516
imp 11517 89
imp 11518 89
imp 4353 11519
imp 11520 89
imp 11521 89
imp 3103 11522
imp 11523 89
imp 11524 89
imp 6030 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 6029 11539
imp 11540 89
imp 11512 11541
imp 11542 89
imp 6224 11543
imp 6690 11544
spec 6340 17 6465
spec 11545 5 11546
mp 2511 11547 3258
mp 2536 11548 3258
mp 11491 11510 11549
refl 11269
law 11551
subst 11458 11269 11266 11550 11552
subst 11268 11269 11246 11456 11553
+ 2812 11297
+ 5 11555
= 1 11267
* 9724 3293
+ 17 112
* 11559 11306
= 11560 1
+ 5 2812
+ 11562 11297
+ 17 10187
+ 11564 1
+ 10187 1
+ 17 11566
= 11565 11567
+ 112 8
= 159 11569
all 11570
spec 23 5 3258
spec 11571 2812 11572
spec 11568 11297 11573
* 5 3293
+ 11575 11305
* 17 11306
+ 11577 11307
= 11578 1
+ 11562 11305
+ 11564 11307
= 11581 11565
refl 11580
law 11583
subst 11582 11305 11297 11323 11584
+ 1 11307
= 11578 11586
= 11577 1
+ 2844 2812
+ 11309 10187
+ 1 10187
= 11590 11591
spec 53 5 3258
refl 11589
law 11594
subst 11592 2844 5 11593 11595
* 17 302
+ 11309 70
= 11597 11598
all 10827
spec 74 5 3258
spec 11600 51 11601
spec 11599 112 11602
subst 11588 11589 11562 11596 11603
refl 11576
law 11605
subst 11587 11575 11562 11604 11606
subst 11579 11580 11563 11585 11607
* 11559 1
+ 70 324
= 11609 11610
* 135 1
+ 324 59
= 11612 11613
all 11614
spec 80 5 3258
spec 11615 17 11616
spec 11611 3293 11617
subst 11561 11576 11563 11608 11618
subst 11561 11563 11556 11574 11619
* 9724 369
* 11559 632
= 11622 11609
refl 11621
law 11624
subst 11623 369 3293 3317 11625
= 11267 11492
= 113 11339
spec 15 17 3258
spec 11628 5 11629
refl 11266
law 11631
subst 11627 18 9724 11630 11632
subst 11268 11621 11558 11626 11633
subst 11268 11558 11556 11620 11634
subst 11557 11266 11556 11635 11632
+ 11562 11244
+ 11564 11263
= 11638 11565
refl 11637
law 11640
subst 11639 11244 11297 11328 11641
= 11264 11332
= 11248 1
= 11248 70
refl 2546
law 11646
subst 11645 369 3293 3317 11647
subst 11644 11575 11562 11604 11648
refl 11245
law 11650
subst 11643 2546 11562 11649 11651
subst 11265 11637 11563 11642 11652
subst 11265 11563 11556 11574 11653
subst 11265 11556 11266 11636 11654
subst 11265 11266 11246 11554 11655
mp 11247 11262 11656
mp 2547 3258 11657
intro 11658
= 11248 64
imp 2240 191
imp 2160 11661
= 1097 17
imp 11663 89
all 11664
imp 11665 89
imp 11666 191
= 25 590
imp 11668 89
all 11669
imp 11670 89
= 1033 894
imp 1147 1735
imp 11673 89
imp 11674 89
imp 11672 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11671 11689
imp 11690 89
imp 11667 11691
imp 11692 89
imp 11693 191
imp 11666 11694
all 11695
spec 1760 127 3258
spec 11696 112 11697
spec 11662 17 11698
mp 1460 11699 3258
mp 2511 11700 3258
subst 5337 17 0 11701 5727
* 0 5
= 11492 11703
imp 6224 191
imp 6197 11705
spec 11696 369 11697
spec 11706 5 11707
= 128 632
imp 11709 89
all 11710
imp 11711 89
imp 6659 11283
imp 2160 11713
= 1097 5
imp 11715 89
all 11716
imp 11717 89
imp 108 11718
imp 11666 11719
all 11720
spec 125 632 3258
spec 11721 112 11722
spec 11714 369 11723
mp 1460 11724 3258
spec 102 112 3258
mp 11712 11725 11726
mp 1572 11708 11727
mp 2536 11728 3258
subst 5982 5 0 11729 5990
* 0 632
= 11731 1
= 1 11703
spec 49 1 3258
refl 48
law 11735
subst 11733 48 0 11734 11736
* 0 3293
spec 49 3293 3258
= 11731 48
* 0 369
refl 11741
law 11742
subst 11740 369 3293 3317 11743
subst 11732 11738 0 11739 11744
subst 11732 0 48 11737 11745
subst 11704 0 5 11730 11746
subst 11660 0 17 11702 11747
mp 2547 3258 11748
intro 11749
mp 11243 11659 11750
intro 11751
dne 11752
intro 11753
intro 11754
intro 11755
gen 11756
gen 11757
gen 11758
gen 11759
gen 11760
mp 2555 11242 11761
intro 11762
imp 1765 89
= 902 5
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
= 8 435
imp 11770 89
all 11771
imp 11772 89
imp 11769 11773
spec 1316 112 3258
spec 11774 17 11775
mp 11764 11776 3258
= 11269 2546
imp 901 3143
imp 11779 89
imp 11780 89
imp 247 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
all 11790
spec 888 127 3258
= 11457 11248
* 844 127
= 11794 11254
imp 999 89
all 11796
spec 888 17 3258
* 938 435
* 127 844
= 11799 11800
= 69 193
imp 11802 89
all 11803
= 59 0
imp 11805 89
spec 198 59 3258
= 0 59
= 0 1
imp 11809 89
imp 315 11810
spec 189 0 3258
spec 11811 59 11812
= 302 148
imp 11814 89
all 11815
imp 11816 89
imp 315 11817
imp 564 11818
spec 322 5 3258
spec 11819 1 11820
imp 11179 315
spec 1726 583 3258
spec 11822 5 11823
mp 1820 11824 3258
mp 311 11821 11825
imp 9776 315
spec 1726 112 3258
spec 11827 1 11828
mp 999 11829 3258
mp 315 11826 11830
mp 319 11813 11831
= 1 69
refl 59
law 11834
subst 11833 59 0 3258 11835
mp 11808 11832 11836
intro 11837
mp 11806 11807 11838
* 903 583
* 435 938
= 11840 11841
* 11840 193
* 11841 193
= 11843 11844
* 1043 590
* 11846 193
* 583 903
* 11848 193
= 11847 11849
= 11846 11848
imp 11850 11851
* 1511 761
* 11853 193
= 11854 221
= 11853 5
imp 11855 11856
all 11857
spec 229 11840 3258
spec 11858 11841 11859
spec 11852 1 11860
* 11846 1
* 11848 1
= 11862 11863
* 11846 419
= 11865 1
* 69 583
* 903 11867
* 11841 69
* 419 590
* 1043 11870
= 11871 1
* 903 112
* 1043 127
= 11874 1
* 938 17
* 11876 5
* 11877 435
* 11873 17
* 11879 583
= 11880 1
* 5 9904
* 435 590
* 17 11883
* 5 11884
+ 11882 11885
* 11848 419
= 1 11887
= 11887 1
+ 435 11883
* 11890 7363
* 583 761
+ 583 11892
* 11893 7373
= 11894 1
* 435 7363
* 11883 7363
+ 11896 11897
* 583 7373
* 11892 7373
+ 11899 11900
= 11901 1
+ 11882 11897
* 112 583
* 17 11904
+ 11905 11900
+ 11905 1
= 11906 11907
= 11900 1
* 17 590
* 5 11910
* 435 11911
* 17 8994
* 583 11913
= 11914 1
* 435 11910
* 5 11916
* 583 8994
* 17 11918
= 11919 70
= 11918 1
* 9904 590
* 11904 1
* 112 10878
= 11923 11924
spec 10219 435 10220
spec 11925 590 11926
* 10249 590
* 583 112
* 11929 761
* 1 761
= 11930 11931
= 10878 9113
spec 66 435 3258
spec 11933 17 11934
refl 11928
law 11936
subst 11932 10249 9904 11935 11937
= 1 11930
* 11929 1
* 583 324
= 11940 11941
* 10880 1
* 590 59
= 11943 11944
all 11945
spec 86 435 3258
spec 11946 17 11947
spec 11942 590 11948
subst 11939 11928 11916 11949 11937
subst 11921 11928 11922 11938 11950
subst 11921 11922 11884 11927 11951
refl 11917
law 11953
subst 11920 11916 11884 11952 11954
* 2339 11910
= 10869 10879
spec 10198 435 10199
spec 11957 11910 11958
* 5281 11910
* 8438 8994
* 1 8994
= 11961 11962
spec 11933 5 11934
refl 11960
law 11965
subst 11963 5281 2339 11964 11966
= 1 11961
* 8438 1
* 583 70
= 11969 11970
spec 11946 5 11947
spec 11971 11910 11972
subst 11968 11960 11912 11973 11966
subst 11915 11960 11956 11967 11974
subst 11915 11956 11917 11959 11975
subst 11915 11917 11885 11955 11976
* 590 7363
* 435 11978
* 761 7373
* 583 11980
= 11981 10878
= 11980 1
* 590 17
* 5 11984
* 761 112
* 17 11986
= 11987 70
* 761 1
= 11989 11931
spec 66 590 3258
spec 11990 17 11991
refl 11985
law 11993
subst 11988 11984 11910 11992 11994
* 2370 17
* 17 761
* 11997 1
* 17 11989
= 11998 11999
spec 10198 590 10199
spec 12000 17 12001
* 10880 17
* 761 17
* 12004 112
= 12005 2749
spec 11990 5 11991
refl 12003
law 12008
subst 12006 10880 2370 12007 12009
= 1 12005
* 12004 1
* 761 70
= 12012 12013
* 8457 1
* 794 59
= 12015 12016
all 12017
spec 86 590 3258
spec 12018 5 12019
spec 12014 17 12020
subst 12011 12003 11978 12021 12009
subst 11983 12003 11996 12010 12022
subst 11983 11996 11985 12002 12023
subst 11983 11985 11911 11995 12024
refl 11979
law 12026
subst 11982 11978 11911 12025 12027
* 11892 1
* 583 11989
= 12029 12030
spec 11946 590 11947
spec 12031 7363 12032
subst 11909 11979 11912 12028 12033
subst 11909 11912 11885 11977 12034
refl 11903
law 12036
subst 11908 11897 11885 12035 12037
+ 1 11900
= 11901 12039
= 11899 1
* 5 10249
* 17 11929
= 12043 70
refl 12042
law 12045
subst 12044 10249 9904 11935 12046
* 2339 17
spec 11957 17 11958
* 5281 17
* 8438 112
= 12051 2749
refl 12050
law 12053
subst 12052 5281 2339 11964 12054
= 1 12051
spec 11971 17 11972
subst 12056 12050 11896 12057 12054
subst 12041 12050 12048 12055 12058
subst 12041 12048 12042 12049 12059
subst 12041 12042 11882 12047 12060
refl 11898
law 12062
subst 12040 11896 11882 12061 12063
subst 11902 11903 11886 12038 12064
* 11893 1
+ 10878 12029
= 12066 12067
* 7856 1
+ 8613 59
= 12069 12070
all 12071
spec 80 435 3258
spec 12072 11883 12073
spec 12068 7363 12074
subst 11895 11898 11886 12065 12075
* 11890 69
* 11893 419
= 12078 12066
refl 12077
law 12080
subst 12079 69 7363 10207 12081
* 1 419
= 11887 12083
= 11848 1
* 435 10838
+ 51 761
* 583 12087
= 12088 1
* 435 51
+ 12090 11883
* 583 51
+ 12092 11892
+ 1 11892
= 12093 12094
spec 53 435 3258
refl 12091
law 12097
subst 12095 12090 435 12096 12098
* 583 302
+ 12092 10878
= 12100 12101
* 590 8
+ 10880 8613
= 12103 12104
all 12105
spec 74 435 3258
spec 12106 51 12107
spec 12102 590 12108
subst 12089 12091 11890 12099 12109
= 11848 10878
= 903 1
+ 1 761
= 6770 12113
spec 15 590 3258
spec 12114 51 12115
= 1 2564
= 2564 1
+ 761 0
s 12119
= 12120 193
add0 590
law 12122
refl 10752
law 12124
subst 12121 10751 590 12123 12125
addS 590 0
law 12127
subst 12118 10752 938 12126 12128
refl 9816
law 12130
subst 12117 9816 938 12129 12131
subst 12112 9816 10838 12116 12132
refl 11841
law 12134
subst 12111 938 10838 12133 12135
subst 12085 12086 11890 12110 12136
refl 11869
law 12138
subst 12084 11841 11890 12137 12139
subst 11889 12077 11891 12082 12140
subst 11889 11891 11886 12076 12141
subst 11888 11869 11886 12142 12139
+ 7363 11911
* 12144 435
+ 7373 11913
* 12146 583
= 12147 1
* 7363 435
* 11911 435
+ 12149 12150
* 7373 583
* 11913 583
+ 12152 12153
= 12154 1
+ 11882 12150
+ 11905 12153
= 12157 11907
= 12153 1
* 11910 435
* 5 12160
* 8994 583
* 17 12162
= 12163 70
= 12162 1
* 590 435
* 17 12166
* 761 583
* 112 12168
= 12169 324
spec 11990 435 11991
refl 12167
law 12172
subst 12170 12166 11883 12171 12173
* 8994 1
* 112 11989
= 12175 12176
spec 10219 590 10220
spec 12177 435 12178
subst 12165 12167 11884 12174 12179
refl 12161
law 12181
subst 12164 12160 11884 12180 12182
* 11913 1
* 17 12175
= 12184 12185
spec 10198 11910 10199
spec 12186 435 12187
subst 12159 12161 11885 12183 12188
refl 12156
law 12190
subst 12158 12150 11885 12189 12191
+ 1 12153
= 12154 12193
spec 10194 435 10200
refl 12151
law 12196
subst 12194 12149 11882 12195 12197
subst 12155 12156 11886 12192 12198
* 12146 1
+ 10192 12184
= 12200 12201
+ 8425 5
* 12203 1
* 8425 1
+ 12205 59
= 12204 12206
all 12207
spec 80 7363 3258
spec 12208 11911 12209
spec 12202 435 12210
subst 12148 12151 11886 12199 12211
= 11880 9113
= 11879 1
+ 17 11910
* 12215 5
+ 112 8994
* 12217 17
= 12218 1
* 11910 5
+ 69 12220
* 8994 17
+ 419 12222
= 12223 1
+ 7363 12220
+ 7373 12222
= 12226 7378
= 12222 1
* 17 2370
* 112 11997
= 12230 1
* 7363 590
spec 10194 590 10200
* 69 590
* 419 761
= 12235 11931
refl 12234
law 12237
subst 12236 69 7363 10207 12238
= 1 12235
spec 10214 590 10221
subst 12240 12234 12229 12241 12238
subst 12231 12234 12232 12239 12242
subst 12231 12232 11911 12233 12243
* 17 10880
* 112 12004
= 12246 324
refl 12245
law 12248
subst 12247 10880 2370 12007 12249
spec 12177 5 12178
subst 12228 12245 12229 12250 12251
subst 12228 12229 11911 12244 12252
refl 12225
law 12254
subst 12227 12220 11911 12253 12255
+ 1 12222
= 12223 12257
refl 12221
law 12259
subst 12258 69 7363 10207 12260
subst 12224 12225 12144 12256 12261
* 12217 1
+ 324 12175
= 12263 12264
spec 10910 11910 10911
spec 12265 5 12266
subst 12219 12221 12144 12262 12267
= 11879 10777
= 11873 1
* 10838 17
* 12087 112
= 12272 1
+ 9349 11984
+ 10921 11986
= 12275 1
+ 17 11984
+ 112 11986
= 12278 113
refl 12277
law 12280
subst 12279 11984 11910 11992 12281
+ 1 11986
= 12275 12283
refl 12274
law 12285
subst 12284 9349 17 10932 12286
subst 12276 12277 12215 12282 12287
* 12087 1
+ 55 11989
= 12289 12290
spec 10944 590 10945
spec 12291 17 12292
subst 12273 12274 12215 12288 12293
= 11873 2749
refl 11876
law 12296
subst 12295 938 10838 12133 12297
subst 12270 12271 12215 12294 12298
refl 11877
law 12300
subst 12269 11876 12215 12299 12301
subst 12214 12216 12144 12268 12302
refl 11878
law 12304
subst 12213 11877 12144 12303 12305
subst 11881 12145 11886 12212 12306
subst 11881 11886 11869 12143 12307
= 1 11880
* 1511 435
s 12310
+ 12311 1
= 12312 1589
imp 12313 89
all 12314
imp 12315 89
+ 1594 12310
= 17 12317
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 12316 12322
imp 12323 89
imp 12324 89
imp 1586 12325
imp 12326 89
imp 12327 89
imp 247 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
* 1476 583
s 12337
+ 12338 1
= 12339 1660
imp 12340 89
all 12341
imp 12342 89
+ 1665 12337
= 17 12344
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
imp 12343 12349
imp 12350 89
imp 12351 89
imp 1657 12352
imp 12353 89
imp 12354 89
imp 247 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
+ 938 127
= 12364 903
= 3941 903
imp 12366 89
all 12367
imp 12368 89
imp 12369 4061
= 6341 1043
imp 12371 89
all 12372
imp 12373 89
= 10383 1157
imp 10408 4109
imp 12376 89
imp 12377 89
imp 3988 12378
imp 12379 89
imp 12380 89
imp 12375 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12374 12395
imp 12396 89
imp 12370 12397
imp 12398 89
= 4384 1043
imp 12400 89
all 12401
imp 12402 89
imp 12403 4140
= 6764 1511
imp 12405 89
all 12406
imp 12407 89
= 10476 1120
imp 10501 4188
imp 12410 89
imp 12411 89
imp 4428 12412
imp 12413 89
imp 12414 89
imp 12409 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12408 12429
imp 12430 89
imp 12404 12431
imp 12432 89
+ 903 435
= 12434 1043
* 1157 590
s 12436
+ 12437 1
= 12438 3078
imp 12439 89
all 12440
imp 12441 89
+ 3083 12436
= 17 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 12442 12448
imp 12449 89
imp 12450 89
imp 3075 12451
imp 12452 89
imp 12453 89
imp 247 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
* 11873 1
* 12463 583
= 12464 11874
imp 11789 12465
imp 12363 12466
imp 12462 12467
imp 12435 12468
imp 12433 12469
= 4588 1511
imp 12471 89
all 12472
imp 12473 89
imp 12474 4284
= 6873 1476
imp 12476 89
all 12477
imp 12478 89
= 10571 3068
imp 10596 4359
imp 12481 89
imp 12482 89
imp 4632 12483
imp 12484 89
imp 12485 89
imp 12480 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 12479 12500
imp 12501 89
imp 12475 12502
imp 12503 89
+ 1043 583
= 12505 1511
* 1120 761
s 12507
+ 12508 1
= 12509 3180
imp 12510 89
all 12511
imp 12512 89
+ 3185 12507
= 17 12514
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
imp 12513 12519
imp 12520 89
imp 12521 89
imp 3177 12522
imp 12523 89
imp 12524 89
imp 247 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 1042 3242
imp 12534 89
imp 12535 89
imp 247 12536
imp 12537 89
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
all 12542
imp 12543 89
= 5476 12310
imp 12544 12545
imp 4563 12546
imp 12533 12547
imp 12506 12548
imp 12504 12549
all 12550
= 4767 1476
imp 12552 89
all 12553
imp 12554 89
= 761 0
imp 12555 12556
= 7736 1157
imp 12558 89
all 12559
imp 12560 89
+ 3068 112
= 12562 3170
= 633 4607
imp 12564 89
all 12565
imp 12566 89
+ 4612 127
= 17 12568
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
imp 12567 12573
imp 12574 89
imp 12575 89
imp 4605 12576
imp 12577 89
imp 12578 89
imp 247 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
* 59 1156
= 12588 17
imp 12589 89
imp 999 12590
imp 12591 89
imp 12592 89
imp 12587 12593
imp 12594 89
imp 12595 89
imp 4811 12596
imp 12597 89
imp 12598 89
imp 12563 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
imp 12561 12613
imp 12614 89
imp 12557 12615
imp 12616 89
+ 1511 590
= 12618 1476
imp 11179 1186
imp 10324 12620
imp 3881 12621
imp 12619 12622
imp 12617 12623
all 12624
all 12625
+ 3178 1
= 12627 1157
imp 12628 89
all 12629
imp 12630 89
= 794 0
imp 12631 12632
= 7977 1120
imp 12634 89
all 12635
imp 12636 89
+ 3170 112
= 12638 3846
s 8193
= 169 12640
imp 12641 89
all 12642
imp 12643 89
imp 12644 286
all 12645
all 12646
* 4504 5
s 12648
= 902 12649
imp 12650 89
all 12651
imp 12652 89
* 1 12649
+ 12654 435
= 17 12655
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
imp 12653 12660
imp 12661 89
imp 12662 89
imp 12647 12663
imp 12664 89
imp 12665 89
imp 247 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
= 633 4786
imp 12675 89
all 12676
imp 12677 89
+ 4791 127
= 17 12679
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 12678 12684
imp 12685 89
imp 12686 89
imp 4784 12687
imp 12688 89
imp 12689 89
imp 247 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
* 59 1119
= 12699 17
imp 12700 89
imp 999 12701
imp 12702 89
imp 12703 89
imp 12698 12704
imp 12705 89
imp 12706 89
imp 12674 12707
imp 12708 89
imp 12709 89
imp 12639 12710
imp 12711 89
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12637 12724
imp 12725 89
imp 12633 12726
imp 12727 89
imp 999 4105
imp 10408 12729
imp 3988 12730
imp 12375 12731
imp 12728 12732
all 12733
all 12734
all 12735
+ 3854 1
= 12737 1120
imp 12738 89
all 12739
imp 12740 89
imp 12741 1102
= 8182 3068
imp 12743 89
all 12744
imp 12745 89
+ 3846 112
= 12747 3953
s 10072
= 169 12749
imp 12750 89
all 12751
imp 12752 89
imp 12753 286
all 12754
all 12755
* 4710 5
s 12757
= 902 12758
imp 12759 89
all 12760
imp 12761 89
* 1 12758
+ 12763 435
= 17 12764
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
imp 12762 12769
imp 12770 89
imp 12771 89
imp 12756 12772
imp 12773 89
imp 12774 89
imp 247 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
= 633 12649
imp 12784 89
all 12785
imp 12786 89
+ 12654 127
= 17 12788
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
imp 12787 12793
imp 12794 89
imp 12795 89
imp 12647 12796
imp 12797 89
imp 12798 89
imp 247 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12807 1190
imp 12808 89
imp 12809 89
imp 12783 12810
imp 12811 89
imp 12812 89
imp 12748 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 12824 89
all 12825
imp 12826 89
imp 12746 12827
imp 12828 89
imp 12742 12829
imp 12830 89
imp 10501 1443
imp 4428 12832
imp 12409 12833
imp 12831 12834
all 12835
all 12836
all 12837
all 12838
+ 3961 1
= 12840 583
imp 12841 89
all 12842
imp 12843 89
imp 12844 1102
= 1104 3170
imp 12846 89
all 12847
imp 12848 89
= 1109 4293
v n23
s 12851
= 169 12852
imp 12853 89
all 12854
imp 12855 89
imp 12856 286
all 12857
all 12858
s 12640
* 12860 5
s 12861
= 902 12862
imp 12863 89
all 12864
imp 12865 89
* 1 12862
+ 12867 435
= 17 12868
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
imp 12866 12873
imp 12874 89
imp 12875 89
imp 12859 12876
imp 12877 89
imp 12878 89
imp 247 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 12887 1193
imp 12888 89
imp 12889 89
imp 12850 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12849 12904
imp 12905 89
imp 12845 12906
imp 12907 89
= 1033 3068
imp 4632 1444
imp 12909 12910
imp 12908 12911
all 12912
all 12913
all 12914
all 12915
all 12916
spec 1453 903 3258
spec 12917 938 12918
spec 12839 435 12919
spec 12736 127 12920
spec 12626 11873 12921
spec 12551 11876 12922
spec 12470 5 12923
mp 12399 12924 3258
= 12434 1
s 11513
+ 761 435
s 12928
= 12929 193
refl 12927
law 12931
subst 12930 11513 761 3258 12932
+ 127 590
+ 51 12934
= 1 12929
= 12929 1
+ 12934 51
+ 435 761
+ 12939 51
= 12940 1
+ 127 10838
+ 435 302
+ 51 2162
= 12943 12944
+ 583 8
+ 5 1104
= 12946 12947
all 12948
spec 34 127 3258
spec 12949 51 12950
spec 12945 590 12951
+ 127 9816
+ 435 2564
= 12954 2162
refl 12953
law 12956
subst 12955 9816 10838 12116 12957
+ 12939 1
+ 435 6770
= 12959 12960
+ 5009 1
= 12962 12946
all 12963
spec 23 127 3258
spec 12964 590 12965
spec 12961 51 12966
subst 12941 12953 12942 12958 12967
subst 12941 12942 12935 12952 12968
s 12934
= 1 12940
+ 12934 0
s 12972
+ 12939 0
s 12974
= 12975 193
add0 12934
law 12977
refl 12973
law 12979
subst 12976 12972 12934 12978 12980
addS 12934 0
law 12982
subst 12941 12973 12970 12981 12983
refl 12938
law 12985
subst 12971 12938 12970 12984 12986
spec 12114 127 12115
subst 12930 11513 12934 12988 12932
subst 12937 12970 12938 12987 12989
subst 12937 12938 12935 12969 12990
subst 12936 12927 12935 12991 12932
+ 10838 127
+ 12087 435
= 12994 1
+ 51 11513
+ 51 12928
= 12997 302
refl 12996
law 12999
subst 12998 11513 12934 12988 13000
+ 12087 1
+ 51 6770
= 13002 13003
+ 10940 1
= 13005 11407
all 13006
spec 23 51 3258
spec 13007 590 13008
spec 13004 127 13009
subst 12995 12996 12935 13001 13010
+ 1 435
= 12434 13012
refl 12364
law 13014
subst 13013 938 10838 12133 13015
subst 12926 12993 12935 13011 13016
subst 12926 12935 12927 12992 13017
subst 12926 12927 903 12933 13018
mp 12365 12925 13019
= 2156 1478
imp 13021 89
all 13022
imp 13023 89
+ 1483 583
= 17 13025
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
imp 13024 13030
imp 13031 89
imp 13032 89
imp 1475 13033
imp 13034 89
imp 13035 89
imp 247 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 1155 5106
imp 13045 89
imp 13046 89
imp 247 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
* 1157 112
s 13056
+ 13057 1
= 13058 3078
imp 13059 89
all 13060
imp 13061 89
+ 3083 13056
= 17 13063
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 13062 13068
imp 13069 89
imp 13070 89
imp 3075 13071
imp 13072 89
imp 13073 89
imp 247 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 13055 13082
spec 884 761 3258
spec 13083 112 13084
mp 13044 13085 3258
mp 12363 13020 13086
imp 1475 5077
imp 13088 89
imp 13089 89
imp 247 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
* 1476 112
s 13099
+ 13100 1
= 13101 1660
imp 13102 89
all 13103
imp 13104 89
+ 1665 13099
= 17 13106
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
imp 13105 13111
imp 13112 89
imp 13113 89
imp 1657 13114
imp 13115 89
imp 13116 89
imp 247 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13098 13125
spec 884 590 3258
spec 13126 17 13127
mp 1796 13128 3258
mp 12336 13087 13129
mp 965 13130 3258
subst 12309 11878 11873 13131 12305
subst 11875 11878 11869 12308 13132
* 1043 1
= 11871 13134
= 11513 761
imp 6768 4140
imp 6834 4188
imp 13138 89
imp 13139 89
imp 6810 13140
imp 13141 89
imp 13142 89
imp 6776 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
imp 6774 13157
imp 13158 89
imp 13137 13159
imp 13160 89
imp 7664 4284
imp 7696 4359
imp 13163 89
imp 13164 89
imp 6917 13165
imp 13166 89
imp 13167 89
imp 7672 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
imp 7670 13182
imp 13183 89
imp 13162 13184
imp 13185 89
= 12928 794
= 1097 1159
imp 13188 89
all 13189
imp 13190 89
+ 1164 590
= 17 13192
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
imp 13191 13197
imp 13198 89
imp 13199 89
imp 1155 13200
imp 13201 89
imp 13202 89
imp 247 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
* 324 590
= 13212 127
imp 11789 13213
imp 13044 13214
imp 13211 13215
imp 13187 13216
imp 13186 13217
imp 7870 12556
imp 7902 12593
imp 13220 89
imp 13221 89
imp 7782 13222
imp 13223 89
imp 13224 89
imp 7878 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 7876 13239
imp 13240 89
imp 13219 13241
imp 13242 89
+ 794 583
= 13244 894
= 6341 1122
imp 13246 89
all 13247
imp 13248 89
+ 1127 761
= 17 13250
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
imp 13249 13255
imp 13256 89
imp 13257 89
imp 1118 13258
imp 13259 89
imp 13260 89
imp 247 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
= 1185 435
imp 12544 13270
imp 1184 13271
imp 13269 13272
imp 13245 13273
imp 13243 13274
all 13275
imp 8109 12632
imp 8141 12704
imp 13278 89
imp 13279 89
imp 8023 13280
imp 13281 89
imp 13282 89
imp 8117 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 8115 13297
imp 13298 89
imp 13277 13299
imp 13300 89
+ 894 590
= 13302 1035
imp 11179 4105
imp 6726 13304
imp 6385 13305
imp 13303 13306
imp 13301 13307
all 13308
all 13309
= 894 0
imp 9988 13311
* 59 1148
= 13313 17
imp 13314 89
imp 999 13315
imp 13316 89
imp 13317 89
imp 10020 13318
imp 13319 89
imp 13320 89
imp 8227 13321
imp 13322 89
imp 13323 89
imp 9996 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
all 13336
imp 13337 89
imp 9994 13338
imp 13339 89
imp 13312 13340
imp 13341 89
imp 999 4184
imp 6834 13343
imp 6810 13344
imp 6776 13345
imp 13342 13346
all 13347
all 13348
all 13349
= 10061 1119
imp 13351 89
all 13352
imp 13353 89
imp 13354 1102
+ 1119 1
= 13356 1148
imp 13357 89
all 13358
imp 13359 89
+ 3845 112
= 13361 3952
= 633 8202
imp 13363 89
all 13364
imp 13365 89
+ 8207 127
= 17 13367
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
imp 13366 13372
imp 13373 89
imp 13374 89
imp 8200 13375
imp 13376 89
imp 13377 89
imp 247 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
imp 13386 1190
imp 13387 89
imp 13388 89
imp 10106 13389
imp 13390 89
imp 13391 89
imp 13362 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 13360 13406
imp 13407 89
imp 13355 13408
imp 13409 89
imp 7696 1443
imp 6917 13411
imp 7672 13412
imp 13410 13413
all 13414
all 13415
all 13416
all 13417
+ 3170 1
= 13419 583
imp 13420 89
all 13421
imp 13422 89
imp 13423 1102
= 1104 1111
imp 13425 89
all 13426
imp 13427 89
= 1109 4292
= 169 12851
imp 13430 89
all 13431
imp 13432 89
imp 13433 286
all 13434
all 13435
* 12640 5
s 13437
= 902 13438
imp 13439 89
all 13440
imp 13441 89
* 1 13438
+ 13443 435
= 17 13444
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
imp 13442 13449
imp 13450 89
imp 13451 89
imp 13436 13452
imp 13453 89
imp 13454 89
imp 247 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
imp 13463 1193
imp 13464 89
imp 13465 89
imp 13429 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13428 13480
imp 13481 89
imp 13424 13482
imp 13483 89
= 1033 1148
imp 7782 1444
imp 13485 13486
imp 13484 13487
all 13488
all 13489
all 13490
all 13491
all 13492
spec 1453 761 3258
spec 13493 590 13494
spec 13418 583 13495
spec 13350 127 13496
spec 13310 112 13497
spec 13276 17 13498
spec 13218 5 13499
mp 13161 13500 3258
mp 13136 13501 3258
mp 13044 13502 3258
mp 1796 13503 3258
mp 965 13504 3258
refl 11868
law 13506
subst 13135 11867 112 13505 13507
subst 11872 11873 11869 13133 13508
* 5 8611
* 17 11892
* 5 13511
+ 13510 13512
= 1 11871
* 12087 13510
+ 51 794
* 17 8699
* 13516 13517
= 13518 1
* 51 13510
* 761 13510
+ 13520 13521
* 51 13517
* 794 13517
+ 13523 13524
= 13525 1
+ 13510 13521
+ 13517 13524
+ 13517 1
= 13528 13529
= 13524 1
* 761 8611
* 5 13532
* 794 8699
* 17 13534
= 13535 70
= 13534 1
* 17 12168
* 794 590
* 112 13539
= 13540 324
* 794 1
* 1 794
= 13542 13543
spec 66 761 3258
spec 13544 583 13545
refl 13538
law 13547
subst 13541 12168 11892 13546 13548
* 11997 583
* 112 794
* 13551 1
* 112 13542
= 13552 13553
spec 10219 761 10220
spec 13554 583 13555
* 12004 583
* 794 112
* 13558 590
= 13559 8614
spec 13544 17 13545
refl 13557
law 13562
subst 13560 12004 11997 13561 13563
= 1 13559
* 13558 1
* 794 324
= 13566 13567
* 894 5
* 13569 1
* 894 59
= 13570 13571
all 13572
spec 86 761 3258
spec 13573 17 13574
spec 13568 583 13575
subst 13565 13557 13532 13576 13563
subst 13537 13557 13550 13564 13577
subst 13537 13550 13538 13556 13578
subst 13537 13538 13511 13549 13579
refl 13533
law 13581
subst 13536 13532 13511 13580 13582
* 2719 8611
* 17 794
* 13585 1
* 17 13542
= 13586 13587
spec 10198 761 10199
spec 13588 8611 13589
* 8445 8611
* 794 17
* 13592 8699
* 1 8699
= 13593 13594
spec 13544 5 13545
refl 13591
law 13597
subst 13595 8445 2719 13596 13598
= 1 13593
* 13592 1
* 794 70
= 13601 13602
spec 13573 5 13574
spec 13603 8611 13604
subst 13600 13591 13521 13605 13598
subst 13531 13591 13584 13599 13606
subst 13531 13584 13533 13590 13607
subst 13531 13533 13512 13583 13608
refl 13527
law 13610
subst 13530 13521 13512 13609 13611
+ 1 13524
= 13525 13613
spec 56 13510 3258
refl 13522
law 13616
subst 13614 13520 13510 13615 13617
subst 13526 13527 13513 13612 13618
* 13516 1
+ 55 13542
= 13620 13621
spec 10944 761 10945
spec 13622 13510 13623
subst 13519 13522 13513 13619 13624
* 12087 11867
* 13516 11870
= 13627 13620
= 11870 1
* 7363 583
spec 10194 583 10200
= 11870 8614
refl 11867
law 13633
subst 13632 69 7363 10207 13634
subst 13629 13630 13510 13631 13635
refl 13626
law 13637
subst 13628 11867 13510 13636 13638
* 1 11870
= 11871 13640
= 1043 1
+ 1 794
= 7666 13643
spec 15 761 3258
spec 13644 51 13645
= 1 2604
= 2604 1
+ 794 0
s 13649
= 13650 193
add0 761
law 13652
refl 12120
law 13654
subst 13651 12119 761 13653 13655
addS 761 0
law 13657
subst 13648 12120 903 13656 13658
refl 2564
law 13660
subst 13647 2564 903 13659 13661
subst 13642 2564 12087 13646 13662
subst 13641 903 12087 13663 13507
subst 11872 13626 13515 13639 13664
subst 11872 13515 13513 13625 13665
subst 13514 11868 13513 13666 13507
* 11893 7363
* 590 794
+ 590 13669
* 13670 7373
= 13671 1
* 583 7363
* 11892 7363
+ 13673 13674
* 590 7373
* 13669 7373
+ 13676 13677
= 13678 1
+ 13510 13674
+ 13517 13677
= 13681 13529
= 13677 1
* 5 11997
* 583 13684
* 17 13551
* 590 13686
= 13687 1
* 583 11997
* 5 13689
* 590 13551
* 17 13691
= 13692 70
= 13691 1
* 8611 761
spec 10889 761 10890
* 8438 761
* 8403 794
= 13698 13543
refl 13697
law 13700
subst 13699 8438 8611 8617 13701
= 1 13698
* 8403 1
* 590 324
= 13704 13705
* 8445 1
* 761 59
= 13707 13708
all 13709
spec 86 583 3258
spec 13710 17 13711
spec 13706 761 13712
subst 13703 13697 13689 13713 13701
subst 13694 13697 13695 13702 13714
subst 13694 13695 13511 13696 13715
refl 13690
law 13717
subst 13693 13689 13511 13716 13718
* 2306 11997
* 11910 1
* 17 8613
= 13721 13722
spec 10198 583 10199
spec 13723 11997 13724
* 10260 11997
* 11984 13551
* 1 13551
= 13727 13728
spec 8615 5 8616
refl 13726
law 13731
subst 13729 10260 2306 13730 13732
= 1 13727
* 11984 1
* 590 70
= 13735 13736
spec 13710 5 13711
spec 13737 11997 13738
subst 13734 13726 13685 13739 13732
subst 13688 13726 13720 13733 13740
subst 13688 13720 13690 13725 13741
subst 13688 13690 13512 13719 13742
* 761 7363
* 583 13744
* 794 7373
* 590 13746
= 13747 8613
= 13746 1
* 5 12004
* 17 13558
= 13751 70
refl 13750
law 13753
subst 13752 12004 11997 13561 13754
* 2719 17
spec 13588 17 13589
* 8445 17
* 13592 112
= 13759 2749
refl 13758
law 13761
subst 13760 8445 2719 13596 13762
= 1 13759
spec 13603 17 13604
subst 13764 13758 13744 13765 13762
subst 13749 13758 13756 13763 13766
subst 13749 13756 13750 13757 13767
subst 13749 13750 13684 13755 13768
refl 13745
law 13770
subst 13748 13744 13684 13769 13771
* 13669 1
* 590 13542
= 13773 13774
spec 13710 761 13711
spec 13775 7363 13776
subst 13683 13745 13685 13772 13777
subst 13683 13685 13512 13743 13778
refl 13680
law 13780
subst 13682 13674 13512 13779 13781
+ 1 13677
= 13678 13783
= 13676 1
* 5 8438
* 17 8403
= 13787 70
refl 13786
law 13789
subst 13788 8438 8611 8617 13790
* 2306 17
spec 13723 17 13724
* 10260 17
* 11984 112
= 13795 2749
refl 13794
law 13797
subst 13796 10260 2306 13730 13798
= 1 13795
spec 13737 17 13738
subst 13800 13794 13673 13801 13798
subst 13785 13794 13792 13799 13802
subst 13785 13792 13786 13793 13803
subst 13785 13786 13510 13791 13804
refl 13675
law 13806
subst 13784 13673 13510 13805 13807
subst 13679 13680 13513 13782 13808
* 13670 1
+ 8613 13773
= 13810 13811
* 8095 1
+ 11989 59
= 13813 13814
all 13815
spec 80 583 3258
spec 13816 11892 13817
spec 13812 7363 13818
subst 13672 13675 13513 13809 13819
* 11893 69
* 13670 419
= 13822 13810
refl 13821
law 13824
subst 13823 69 7363 10207 13825
= 11865 12083
= 11846 1
* 12087 583
* 13516 590
= 13830 1
* 51 583
+ 13832 12168
* 51 590
+ 13834 13539
= 13835 1
+ 583 12168
+ 590 13539
= 13838 6696
refl 13837
law 13840
subst 13839 12168 11892 13546 13841
+ 1 13539
= 13835 13843
spec 56 583 3258
refl 13833
law 13846
subst 13844 13832 583 13845 13847
subst 13836 13837 11893 13842 13848
spec 13622 583 13623
subst 13831 13833 11893 13849 13850
= 11846 8614
refl 11840
law 13853
subst 13852 903 12087 13663 13854
subst 13828 13829 11893 13851 13855
* 11840 69
refl 13857
law 13858
subst 13827 11840 11893 13856 13859
subst 11866 13821 13668 13826 13860
subst 11866 13668 13513 13820 13861
subst 11866 13513 11868 13667 13862
subst 11866 11868 11869 13509 13863
subst 11864 69 193 3258 13864
mp 11845 11861 13865
mp 11842 3258 13866
intro 13867
gen 13868
mp 11804 11839 13869
intro 13870
dne 13871
mp 11801 3258 13872
intro 13873
gen 13874
mp 11797 11798 13875
intro 13876
dne 13877
mp 11795 3258 13878
intro 13879
gen 13880
mp 11791 11792 13881
intro 13882
dne 13883
mp 11793 3258 13884
intro 13885
gen 13886
mp 11791 11792 13887
intro 13888
dne 13889
mp 11778 3258 13890
intro 13891
gen 13892
mp 1769 11777 13893
intro 13894
dne 13895
mp 2473 3258 13896
intro 13897
= 642 2546
imp 2091 191
imp 1460 13900
= 2156 17
imp 13902 89
all 13903
imp 13904 89
imp 13905 191
= 25 583
imp 13907 89
all 13908
imp 13909 89
= 1033 794
imp 2192 1735
imp 13912 89
imp 13913 89
imp 13911 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 13910 13928
imp 13929 89
imp 13906 13930
imp 13931 89
imp 13932 191
imp 13905 13933
all 13934
spec 1760 112 3258
spec 13935 17 13936
spec 13901 5 13937
mp 1765 13938 3258
mp 1844 13939 3258
subst 5982 5 0 13940 5990
* 632 0
* 1 369
= 13942 13943
imp 1648 191
imp 1685 1621
imp 13946 89
imp 13947 89
imp 1650 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
all 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 638 13962
imp 13963 89
imp 13945 13964
imp 13965 89
imp 13966 191
imp 1648 13967
= 3057 17
imp 13969 89
all 13970
imp 13971 89
imp 13972 191
= 25 844
imp 13974 89
all 13975
imp 13976 89
= 1033 1043
imp 3103 1735
imp 13979 89
imp 13980 89
imp 13978 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13977 13995
imp 13996 89
imp 13973 13997
imp 13998 89
imp 13999 191
imp 13972 14000
all 14001
spec 1760 369 3258
spec 14002 168 14003
spec 13968 1 14004
= 1644 6
imp 14006 89
all 14007
imp 14008 89
imp 11768 14009
spec 175 369 3258
spec 14010 17 14011
mp 1765 14012 3258
mp 1977 14005 14013
mp 2470 14014 3258
subst 3691 1 0 14015 3697
= 13942 1
* 0 168
= 1 11741
= 11741 1
+ 51 17
* 0 14021
spec 49 14021 3258
= 11741 48
= 369 1
+ 17 51
spec 11628 51 11629
= 1 3290
= 3290 1
+ 17 0
s 14030
= 3302 193
add0 17
law 14033
refl 14031
law 14035
subst 14032 14030 17 14034 14036
addS 17 0
law 14038
subst 14029 14031 168 14037 14039
refl 14026
law 14041
subst 14028 14026 168 14040 14042
subst 14025 14026 14021 14027 14043
refl 14018
law 14045
subst 14024 168 14021 14044 14046
subst 14020 14022 0 14023 14047
subst 14019 14018 0 14048 14046
* 3293 0
mul0 3293
law 14051
* 1 0
= 13942 14053
* 369 0
refl 14055
law 14056
subst 14054 369 3293 3317 14057
subst 14017 14050 0 14052 14058
subst 14017 0 14018 14049 14059
subst 13944 0 1 14016 14060
subst 13899 0 5 13941 14061
mp 2473 3258 14062
intro 14063
mp 11764 13898 14064
intro 14065
dne 14066
intro 14067
intro 14068
gen 14069
gen 14070
gen 14071
gen 14072
mp 2479 11763 14073
intro 14074
imp 358 350
spec 206 5 3258
spec 14076 1 14077
mp 200 14078 3258
imp 1770 443
imp 132 191
imp 14081 89
imp 14080 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
spec 14085 1 3258
intro 3258
mp 2439 3258 14089
mp 117 3258 3258
intro 14091
dne 14092
intro 14093
mp 2440 14090 14094
intro 14095
mp 2443 14088 14096
intro 14097
mp 14087 3258 14098
intro 14099
gen 14100
mp 203 14079 14101
intro 14102
dne 14103
mp 2446 3258 14104
intro 14105
+ 1 0
= 14107 5
imp 204 14108
imp 108 890
imp 14110 89
imp 14109 14111
imp 14112 89
spec 2444 0 3258
+ 5 0
= 14115 1
spec 214 1 3258
spec 213 5 14117
mp 204 14118 3258
mp 108 14119 3258
add0 1
law 14121
subst 14116 1 5 14120 14122
intro 14123
mp 14109 3258 14124
refl 0
law 14126
intro 14127
mp 14110 14125 14128
intro 14129
mp 14113 14114 14130
intro 14131
mp 2446 3258 14132
intro 14133
mp 200 14106 14134
intro 14135
dne 14136
gen 14137
gen 14138
mp 2448 14075 14139
intro 14140
imp 2718 89
all 14142
imp 14143 89
imp 2436 14144
all 14145
imp 2335 89
all 14147
imp 14148 89
ind 2436
spec 14147 51 3258
spec 2368 1 3258
mp 2368 14151 14152
intro 14153
mp 14149 14150 14154
imp 2811 89
all 14156
imp 14157 89
spec 14156 10777 3258
s 11904
+ 14160 1
= 14161 2786
imp 14162 89
all 14163
imp 14164 89
+ 2791 11904
= 17 14166
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
imp 14165 14171
imp 14172 89
imp 14173 89
imp 2784 14174
imp 14175 89
imp 14176 89
imp 247 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 2748 14185
imp 754 5900
all 14187
all 14188
imp 14189 832
imp 14190 89
imp 14191 89
imp 247 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
= 8965 857
imp 14201 89
all 14202
imp 14203 89
+ 862 8699
= 17 14205
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
imp 14204 14210
imp 14211 89
imp 14212 89
imp 5926 14213
imp 14214 89
imp 14215 89
imp 247 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14200 14224
all 14225
spec 2432 17 3258
spec 14226 5 14227
spec 14186 1 14228
mp 2399 14229 3258
mp 2429 14159 14230
intro 14231
mp 14158 3258 14232
intro 14233
gen 14234
mp 2435 3258 14235
intro 14236
dne 14237
intro 14238
gen 14239
mp 14146 14155 14240
gen 14241
mp 2438 14141 14242
intro 14243
s 11883
+ 14245 1
= 14246 3408
imp 14247 89
all 14248
imp 14249 89
+ 3413 11883
= 17 14251
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
imp 14250 14256
imp 14257 89
imp 14258 89
imp 8864 14259
imp 14260 89
imp 14261 89
imp 247 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
all 14268
imp 14269 89
= 7 452
imp 14271 89
all 14272
imp 14273 89
* 1 452
+ 14275 5
= 583 14276
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
imp 14274 14281
imp 14282 89
imp 14283 266
imp 3403 14284
all 14285
all 14286
imp 14287 89
imp 14258 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
all 14294
imp 599 266
imp 3717 14296
all 14297
all 14298
imp 14299 89
imp 3735 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
= 794 763
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
imp 760 14313
imp 14314 89
imp 14315 266
imp 754 14316
all 14317
all 14318
imp 14319 89
imp 750 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
all 14328
all 14329
spec 786 5 3258
spec 14330 1 14331
spec 784 369 14332
spec 14308 10187 14333
s 11892
+ 14335 1
= 14336 3722
imp 14337 89
all 14338
imp 14339 89
+ 3727 11892
= 17 14341
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 14340 14346
imp 14347 89
imp 14348 89
imp 8904 14349
imp 14350 89
imp 14351 89
imp 247 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
s 13669
+ 14361 1
= 14362 5761
imp 14363 89
all 14364
imp 14365 89
+ 5766 13669
= 17 14367
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
imp 14366 14372
imp 14373 89
imp 14374 89
imp 8623 14375
imp 14376 89
imp 14377 89
imp 247 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
all 14384
imp 14385 89
= 112 240
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
imp 238 14391
imp 14392 89
= 435 5945
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
imp 5944 14398
imp 14399 89
imp 9286 14400
imp 3717 14401
all 14402
all 14403
= 112 14341
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 14340 14409
imp 14410 89
imp 14411 89
imp 14404 14412
imp 14413 89
imp 14414 89
imp 14393 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
spec 14384 5 3258
spec 14418 1 3258
s 10921
= 232 14423
imp 14424 89
all 14425
imp 14426 89
* 1 14423
+ 14428 51
= 127 14429
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
imp 14427 14434
imp 14435 89
= 302 844
imp 14437 89
all 14438
imp 14439 89
= 302 938
imp 14441 89
all 14442
imp 14443 89
* 51 127
s 14445
= 7 14446
imp 14447 89
all 14448
imp 14449 89
* 1 14446
+ 14451 5
= 435 14452
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
imp 14450 14457
imp 14458 89
= 7 9350
imp 14460 89
all 14461
imp 14462 89
+ 9355 5
= 112 14464
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
imp 14463 14469
imp 14470 89
imp 14459 14471
imp 14444 14472
spec 14286 0 3258
spec 14473 51 14474
spec 306 435 3258
mp 14440 14475 14476
mp 14436 14477 3258
mp 247 3258 14478
= 5 590
imp 14480 89
* 270 435
s 14482
= 5887 14483
imp 14484 89
all 14485
imp 14486 89
* 1 14483
+ 14488 5885
= 583 14489
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 14487 14494
imp 14495 89
+ 270 1
= 14497 903
imp 14498 89
all 14499
imp 14500 89
+ 6488 1
= 14502 1043
imp 14503 89
all 14504
imp 14505 89
* 6488 583
s 14507
= 7 14508
imp 14509 89
all 14510
imp 14511 89
* 1 14508
+ 14513 5
= 590 14514
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
imp 14512 14519
imp 14520 89
* 6488 127
s 14522
= 7 14523
imp 14524 89
all 14525
imp 14526 89
* 1 14523
+ 14528 5
= 435 14529
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
imp 14527 14534
imp 14535 89
imp 14521 14536
imp 14506 14537
imp 770 14283
imp 5756 14539
all 14540
spec 14541 6 3258
spec 14538 11931 14542
= 14502 6
imp 14544 89
all 14545
imp 14546 89
imp 9451 14547
spec 175 6 3258
spec 14548 590 14549
mp 969 14550 3258
mp 14501 14543 14551
= 736 794
imp 14553 89
all 14554
imp 14555 89
* 369 583
s 14557
= 7 14558
imp 14559 89
all 14560
imp 14561 89
* 1 14558
+ 14563 5
= 590 14564
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
imp 14562 14569
imp 14570 89
= 5940 14508
imp 14572 89
all 14573
imp 14574 89
+ 14513 5938
= 590 14576
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
imp 14575 14581
imp 14582 89
imp 14571 14583
imp 14556 14584
* 270 590
s 14586
= 7012 14587
imp 14588 89
all 14589
imp 14590 89
* 1 14587
+ 14592 7010
= 761 14593
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
imp 14591 14598
imp 14599 89
imp 770 14600
imp 898 14601
all 14602
spec 14603 5 3258
spec 14585 1 14604
mp 969 14605 3258
all 14541
imp 1917 804
all 14608
all 14609
= 736 1043
imp 14611 89
all 14612
imp 14613 89
imp 695 14571
imp 14614 14615
imp 14610 14616
* 168 794
s 14618
= 7 14619
imp 14620 89
all 14621
imp 14622 89
* 1 14619
+ 14624 5
= 894 14625
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
imp 14623 14630
imp 14631 89
imp 14632 770
imp 1583 14633
all 14634
all 14635
imp 14283 770
imp 5756 14637
imp 14636 14638
all 14639
* 168 894
s 14641
= 7 14642
imp 14643 89
all 14644
imp 14645 89
* 1 14642
+ 14647 5
= 1035 14648
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
imp 14646 14653
imp 14654 89
imp 14655 803
imp 582 14656
all 14657
all 14658
imp 599 803
imp 811 14660
imp 14659 14661
all 14662
all 14663
* 168 1035
s 14665
= 7 14666
imp 14667 89
all 14668
imp 14669 89
* 1 14666
+ 14671 5
= 1156 14672
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 14670 14677
imp 14678 89
= 894 592
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 589 14684
imp 14685 89
imp 14679 14686
imp 582 14687
all 14688
all 14689
= 761 714
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
imp 712 14695
imp 14696 89
imp 14697 14632
imp 811 14698
imp 14690 14699
all 14700
all 14701
all 14702
* 168 1156
s 14704
= 7 14705
imp 14706 89
all 14707
imp 14708 89
* 1 14705
+ 14710 5
= 1119 14711
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
imp 14709 14716
imp 14717 89
imp 14718 599
imp 582 14719
all 14720
all 14721
imp 818 14655
imp 811 14723
imp 14722 14724
all 14725
all 14726
all 14727
all 14728
= 1148 796
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
imp 793 14734
imp 14735 89
imp 14736 599
imp 582 14737
all 14738
all 14739
= 1156 592
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
imp 589 14745
imp 14746 89
imp 818 14747
imp 811 14748
imp 14740 14749
all 14750
all 14751
all 14752
all 14753
all 14754
spec 827 435 3258
spec 14755 127 14756
spec 14729 112 14757
spec 14703 17 14758
spec 14664 938 14759
spec 14640 5 14760
spec 14617 1 14761
mp 14607 14762 3258
mp 3403 14763 3258
mp 266 14764 3258
mp 14283 14606 14765
mp 14496 14552 14766
intro 14767
imp 7187 89
imp 14769 9451
imp 121 14770
spec 210 5 3258
spec 14771 590 14772
= 736 6
imp 14774 89
all 14775
imp 14776 89
imp 14777 121
spec 338 5 3258
spec 14778 590 14779
mp 3403 14780 3258
mp 7347 14773 14781
mp 14481 14782 3258
mp 969 14768 14783
mp 5899 3258 14784
intro 14785
* 17 894
s 14787
+ 14788 1
s 6
* 14790 127
s 14791
= 14789 14792
imp 14793 89
all 14794
imp 14795 89
* 1 14792
+ 14797 14787
= 435 14798
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
imp 14796 14803
imp 14804 89
subst 5982 5 590 3258 5990
* 1921 127
s 14807
= 5940 14808
imp 14809 89
all 14810
imp 14811 89
* 1 14808
+ 14813 5938
= 435 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 14812 14819
imp 14820 89
s 11873
= 7 14822
imp 14823 89
all 14824
imp 14825 89
* 1 14822
+ 14827 5
= 127 14828
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
imp 14826 14833
imp 14834 89
= 1097 14822
imp 14836 89
all 14837
imp 14838 89
+ 14827 590
= 127 14840
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
imp 14839 14845
imp 14846 89
s 11874
= 6341 14848
imp 14849 89
all 14850
imp 14851 89
* 1 14848
+ 14853 761
= 435 14854
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 14852 14859
imp 14860 89
= 7 14848
imp 14862 89
all 14863
imp 14864 89
+ 14853 5
= 435 14866
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
imp 14865 14871
imp 14872 89
= 590 1
imp 14873 14874
imp 14861 14875
= 169 12311
imp 14877 89
all 14878
imp 14879 89
* 1 12311
+ 14881 17
= 583 14882
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 14880 14887
imp 14888 89
= 7 12311
imp 14890 89
all 14891
imp 14892 89
+ 14881 5
= 583 14894
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
imp 14893 14899
imp 14900 89
imp 14901 104
imp 14889 14902
all 14903
= 169 14558
imp 14905 89
all 14906
imp 14907 89
+ 14563 17
= 590 14909
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
imp 14908 14914
imp 14915 89
imp 14571 104
imp 14916 14917
all 14918
all 14919
= 761 533
imp 14921 89
all 14922
imp 14923 89
imp 14924 89
imp 531 14925
imp 14926 89
= 761 688
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 687 14932
imp 14933 89
imp 14934 104
imp 14927 14935
all 14936
all 14937
all 14938
spec 701 112 3258
spec 14939 17 14940
spec 14920 590 14941
spec 14904 583 14942
spec 14876 1 14943
* 903 435
s 14945
= 1097 14946
imp 14947 89
all 14948
imp 14949 89
* 1 14946
+ 14951 590
= 583 14952
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
imp 14950 14957
imp 14958 89
= 6341 903
imp 14960 89
all 14961
imp 14962 89
= 6764 1043
imp 14964 89
all 14965
imp 14966 89
* 1043 583
s 14968
= 7 14969
imp 14970 89
all 14971
imp 14972 89
* 1 14969
+ 14974 5
= 590 14975
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
imp 14973 14980
imp 14981 89
imp 14982 14873
imp 14967 14983
spec 14541 590 3258
spec 14984 583 14985
spec 92 938 3258
mp 14963 14986 14987
mp 14959 14988 3258
mp 14847 14944 14989
= 169 496
imp 14991 89
all 14992
imp 14993 89
* 1 496
+ 14995 17
= 435 14996
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
imp 14994 15001
imp 15002 89
subst 15003 5 590 3258 3258
mp 14835 14990 15004
subst 14821 583 1 15005 3258
subst 14805 590 5 14806 15006
mp 5899 3258 15007
intro 15008
mp 14481 14786 15009
intro 15010
dne 15011
intro 15012
intro 15013
gen 15014
gen 15015
mp 8864 3258 15016
mp 14258 15017 3258
intro 15018
mp 14261 14479 15019
intro 15020
mp 14264 14422 15021
intro 15022
mp 14420 14421 15023
intro 15024
intro 15025
mp 14287 3258 3258
intro 15027
intro 15028
mp 14289 3258 15029
intro 15030
dne 15031
mp 14287 15026 15032
intro 15033
mp 14258 3258 3258
intro 15035
intro 15036
mp 14289 3258 15037
intro 15038
dne 15039
mp 14258 15034 15040
intro 15041
mp 14290 15042 3258
mp 14386 3258 15043
intro 15044
gen 15045
mp 14292 3258 15046
intro 15047
dne 15048
mp 14360 3258 15049
intro 15050
gen 15051
mp 14295 14334 15052
intro 15053
dne 15054
intro 15055
mp 750 3258 3258
intro 15057
intro 15058
mp 2389 3258 15059
intro 15060
dne 15061
mp 750 15056 15062
intro 15063
mp 2388 3258 3258
intro 15065
intro 15066
mp 2389 3258 15067
intro 15068
dne 15069
mp 2388 15064 15070
intro 15071
mp 2390 3258 3258
intro 15073
intro 15074
mp 2392 3258 15075
intro 15076
dne 15077
mp 2390 15072 15078
intro 15079
mp 2392 3258 9696
intro 15081
dne 15082
mp 247 15080 15083
intro 15084
mp 2393 15085 3258
mp 14270 3258 15086
intro 15087
gen 15088
mp 2395 3258 15089
intro 15090
dne 15091
mp 8861 3258 15092
intro 15093
gen 15094
mp 2398 3258 15095
intro 15096
dne 15097
intro 15098
gen 15099
gen 15100
gen 15101
mp 2433 14244 15102
intro 15103
= 51 240
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 238 15109
imp 15110 89
= 51 259
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 257 15116
imp 15117 89
s 9900
+ 15119 1
= 15120 272
imp 15121 89
all 15122
imp 15123 89
+ 277 9900
= 51 15125
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
imp 15124 15130
imp 15131 89
imp 15118 15132
imp 251 15133
all 15134
all 15135
imp 15111 89
imp 15136 15137
imp 15138 89
imp 15139 89
imp 15111 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
spec 2366 51 3258
s 6549
= 232 15147
imp 15148 89
all 15149
imp 15150 89
* 1 15147
+ 15152 51
= 51 15153
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 15151 15158
imp 15159 89
* 168 51
s 15161
= 7 15162
imp 15163 89
all 15164
imp 15165 89
* 1 15162
+ 15167 5
= 51 15168
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
imp 15166 15173
imp 15174 89
s 2812
+ 15176 1
* 270 51
s 15178
= 15177 15179
imp 15180 89
all 15181
imp 15182 89
* 1 15179
+ 15184 2812
= 51 15185
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
imp 15183 15190
imp 15191 89
imp 15175 15192
imp 251 15193
all 15194
all 15195
imp 15160 89
imp 15196 15197
imp 15198 89
imp 15199 89
imp 15160 15200
imp 15201 89
spec 15143 51 3258
+ 231 0
= 15204 15147
spec 15149 0 3258
= 15204 1
= 1 15147
= 15147 1
= 15147 193
refl 15147
law 15211
subst 15210 6549 51 6550 15212
subst 15209 231 5254 5306 15213
subst 15208 15147 5254 15214 15212
+ 5254 0
add0 5254
law 15217
= 15204 14107
refl 15204
law 15220
subst 15219 231 5254 5306 15221
subst 15207 15216 5254 15218 15222
subst 15207 5254 15147 15215 15223
mp 15205 15206 15224
intro 15225
mp 15151 3258 15226
* 0 15147
+ 15228 51
= 51 15229
spec 15155 0 3258
= 1 15229
= 15229 1
+ 0 51
spec 3 51 3258
+ 1 51
= 15229 15236
= 15228 1
* 0 5254
spec 49 5254 3258
= 15228 48
refl 15228
law 15242
subst 15241 15147 5254 15214 15243
subst 15238 15239 0 15240 15244
refl 15229
law 15246
subst 15237 15228 0 15245 15247
subst 15233 15234 51 15235 15248
subst 15232 15229 51 15249 15247
mp 15230 15231 15250
intro 15251
mp 15157 15227 15252
intro 15253
mp 15160 3258 15254
= 169 17
imp 15256 89
all 15257
imp 15258 89
spec 181 5 3258
= 2 17
imp 15261 89
all 15262
imp 15263 89
= 736 0
imp 15265 89
all 15266
imp 15267 89
imp 97 9451
imp 15268 15269
spec 9464 0 9465
spec 15270 5 15271
mp 251 15272 3258
spec 97 5 3258
mp 15264 15273 15274
mp 15259 15260 15275
intro 15276
dne 15277
intro 15278
intro 15279
gen 15280
gen 15281
mp 15196 3258 15282
mp 15160 15283 15254
intro 15284
mp 15199 15255 15285
intro 15286
mp 15202 15203 15287
intro 15288
mp 15145 15146 15289
intro 15290
gen 15291
mp 2369 15104 15292
intro 15293
= 5 51
= 17 51
= 633 9350
imp 15297 89
all 15298
imp 15299 89
+ 9355 127
= 112 15301
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
imp 15300 15306
imp 15307 89
imp 14471 5528
imp 15308 15309
= 169 14423
imp 15311 89
all 15312
imp 15313 89
+ 14428 17
= 127 15315
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 15314 15320
imp 15321 89
= 7 14423
imp 15323 89
all 15324
imp 15325 89
+ 14428 5
= 127 15327
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
imp 15326 15332
imp 15333 89
imp 15334 104
imp 15322 15335
all 15336
= 583 533
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 531 15342
imp 15343 89
= 583 688
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
imp 687 15349
imp 15350 89
imp 15351 104
imp 15344 15352
all 15353
all 15354
all 15355
spec 701 5 3258
spec 15356 1 15357
spec 699 0 15358
spec 15337 17 15359
spec 15310 51 15360
mp 1329 15361 3258
mp 247 15362 3258
intro 15363
mp 1329 3258 3258
intro 15365
intro 15366
mp 2325 3258 15367
intro 15368
dne 15369
mp 1329 15364 15370
intro 15371
mp 2324 3258 3258
intro 15373
intro 15374
mp 2325 3258 15375
intro 15376
dne 15377
mp 2324 15372 15378
intro 15379
mp 2326 3258 3258
intro 15381
intro 15382
mp 2328 3258 15383
intro 15384
dne 15385
mp 2326 15380 15386
intro 15387
mp 2328 3258 9696
intro 15389
dne 15390
mp 247 15388 15391
intro 15392
mp 2329 15393 3258
mp 15296 3258 15394
intro 15395
gen 15396
mp 2331 3258 15397
intro 15398
dne 15399
mp 15295 3258 15400
intro 15401
gen 15402
mp 2334 3258 15403
intro 15404
dne 15405
intro 15406
gen 15407
gen 15408
mp 2338 15294 15409
intro 15410
imp 251 1231
= 1233 435
imp 930 1291
imp 15414 89
imp 15415 89
imp 15413 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
all 15428
imp 15429 89
imp 15264 15430
imp 15431 89
imp 15412 15432
imp 15433 89
imp 15268 191
= 2 112
imp 15436 89
all 15437
imp 15438 89
= 1233 583
imp 1070 2270
imp 15441 89
imp 15442 89
imp 15440 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
imp 15439 15457
imp 15458 89
imp 15435 15459
imp 15460 89
= 5 55
imp 15461 15462
imp 301 15463
imp 7181 15464
imp 7240 2136
imp 15466 89
imp 15467 89
imp 1282 15468
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
imp 2291 2092
imp 1282 15477
imp 15476 15478
all 15479
= 1097 0
imp 15481 89
all 15482
imp 15483 89
imp 15484 191
= 2 590
imp 15486 89
all 15487
imp 15488 89
= 1233 894
imp 1147 2270
imp 15491 89
imp 15492 89
imp 15490 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
imp 15489 15507
imp 15508 89
imp 15485 15509
imp 15510 89
imp 15511 2136
imp 15512 89
imp 15513 89
imp 1282 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 7170 2092
imp 1282 15523
imp 15522 15524
all 15525
all 15526
= 6341 583
imp 15528 89
all 15529
imp 15530 89
imp 15531 191
= 1104 761
imp 15533 89
all 15534
imp 15535 89
= 1109 1035
imp 6385 2113
imp 15538 89
imp 15539 89
imp 15537 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
imp 15536 15554
imp 15555 89
imp 15532 15556
imp 15557 89
imp 15558 2136
imp 15559 89
imp 15560 89
imp 1094 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
= 2156 127
imp 15570 89
all 15571
imp 15572 89
imp 15573 191
= 1467 794
imp 2192 2070
imp 15576 89
imp 15577 89
imp 15575 15578
imp 15579 89
imp 15580 89
all 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
imp 5008 15592
imp 15593 89
imp 15574 15594
imp 15595 89
imp 15596 2092
imp 2066 15597
imp 15569 15598
all 15599
all 15600
all 15601
spec 2154 5 3258
spec 15602 0 15603
spec 15527 1 15604
spec 15480 51 15605
spec 15465 51 15606
mp 2302 15607 3258
mp 301 15608 3258
spec 1312 5 3258
mp 15434 15609 15610
subst 104 6549 51 6550 15611
intro 15612
gen 15613
gen 15614
mp 2305 15411 15615
intro 15616
+ 10921 1
= 15618 17
imp 15619 89
all 15620
imp 15621 89
= 113 10921
imp 15623 89
all 15624
imp 15625 89
= 128 14445
imp 15627 89
all 15628
imp 15629 89
+ 14445 1
= 15631 5
imp 15632 89
all 15633
imp 15634 89
imp 15635 706
imp 15630 15636
spec 6662 9349 6663
spec 15637 5 15638
= 17 9349
imp 5528 706
spec 110 17 3258
spec 15641 9349 15642
= 1 10921
refl 9349
law 15645
subst 15644 9349 17 10932 15646
mp 15640 15643 15647
mp 15626 15639 15648
= 10793 17
imp 15650 89
all 15651
imp 15652 89
= 15618 2812
imp 15654 89
all 15655
imp 15656 89
= 15631 10187
imp 15658 89
all 15659
imp 15660 89
= 11566 5
imp 15662 89
all 15663
imp 15664 89
imp 15665 15635
imp 15661 15666
* 51 435
+ 15668 1
= 15669 17
imp 15670 89
all 15671
imp 15672 89
= 15669 5
imp 15674 89
all 15675
imp 15676 89
imp 108 15677
imp 15673 15678
all 15679
spec 125 9349 3258
spec 15680 10777 15681
spec 15667 5 15682
= 113 112
imp 15684 89
all 15685
imp 15686 89
= 15631 69
imp 15688 89
all 15689
imp 15690 89
imp 706 15691
imp 311 15692
+ 9349 1
= 15694 148
imp 15695 89
all 15696
imp 15697 89
imp 108 15698
imp 564 15699
all 15700
all 15701
spec 157 51 3258
spec 15702 1 15703
spec 15701 17 15704
spec 15693 17 15705
mp 315 15706 11830
spec 92 17 3258
mp 15687 15707 15708
mp 15657 15683 15709
= 10777 5
= 2812 1
imp 15712 15665
spec 110 10777 3258
spec 15713 5 15714
imp 2134 2821
imp 15716 89
imp 15717 89
imp 1094 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 6750 2136
imp 15727 89
imp 15728 89
imp 1820 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
all 15735
imp 15736 89
imp 2240 2092
imp 965 15738
imp 15737 15739
imp 6858 9932
imp 15741 89
imp 15742 89
imp 1538 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 2134 2820
imp 1094 15752
imp 15751 15753
all 15754
imp 6750 2092
imp 1820 15756
imp 8524 15757
all 15758
all 15759
= 7736 583
imp 15761 89
all 15762
imp 15763 89
imp 15764 191
= 1104 1035
imp 15766 89
all 15767
imp 15768 89
= 1109 1148
imp 7782 2113
imp 15771 89
imp 15772 89
imp 15770 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
all 15785
imp 15786 89
imp 15769 15787
imp 15788 89
imp 15765 15789
imp 15790 89
imp 15791 2136
imp 15792 89
imp 15793 89
imp 1094 15794
imp 15795 89
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
all 15800
imp 15801 89
imp 7316 2092
imp 2066 15803
imp 15802 15804
all 15805
all 15806
all 15807
spec 2154 127 3258
spec 15808 112 15809
spec 15760 5 15810
spec 15755 1 15811
spec 15740 17 15812
mp 15726 15813 3258
mp 999 15814 3258
mp 2511 15815 3258
subst 5982 5 10777 15816 5990
mp 15711 15715 15817
mp 15653 15710 15818
mp 15622 15649 15819
mp 117 3258 15820
intro 15821
gen 15822
mp 11797 11798 15823
intro 15824
dne 15825
intro 15826
intro 15827
gen 15828
gen 15829
gen 15830
gen 15831
mp 2257 15617 15832
intro 15833
= 64 9887
= 2156 905
imp 15836 89
all 15837
imp 15838 89
+ 910 583
= 17 15840
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
imp 15839 15845
imp 15846 89
imp 15847 89
imp 901 15848
imp 15849 89
imp 15850 89
imp 247 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 15856 89
all 15857
imp 15858 89
imp 12544 7187
imp 1070 15860
imp 11179 104
imp 1538 15862
all 15863
spec 1441 435 3258
spec 15864 5 15865
spec 15861 112 15866
mp 1094 15867 3258
mp 15859 15868 3258
subst 5982 5 112 15869 5990
= 5277 9887
imp 1101 2480
imp 1184 2487
imp 15873 89
imp 15874 89
imp 1147 15875
imp 15876 89
imp 15877 89
imp 1110 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
all 15890
imp 15891 89
imp 1108 15892
imp 15893 89
imp 15872 15894
imp 15895 89
imp 6750 104
imp 9931 15897
imp 6768 1461
imp 6834 1544
imp 15900 89
imp 15901 89
imp 6810 15902
imp 15903 89
imp 15904 89
imp 6776 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
all 15917
imp 15918 89
imp 6774 15919
imp 15920 89
imp 15899 15921
imp 15922 89
imp 6858 104
imp 15923 15924
all 15925
imp 8330 1461
imp 6917 1823
imp 15928 89
imp 15929 89
imp 8336 15930
imp 15931 89
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
all 15936
imp 15937 89
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
imp 8335 15944
imp 15945 89
imp 15927 15946
imp 15947 89
imp 8357 104
imp 15948 15949
all 15950
all 15951
spec 1874 583 3258
spec 15952 435 15953
spec 15926 1 15954
spec 15898 17 15955
mp 2134 15956 3258
mp 15896 15957 3258
subst 3691 1 17 15958 3697
refl 419
law 15960
subst 15871 17 1 15959 15961
subst 15835 112 5 15870 15962
subst 7404 59 419 15963 3258
intro 15964
mp 2135 3258 3258
intro 15966
intro 15967
mp 2137 3258 15968
intro 15969
dne 15970
mp 2135 15965 15971
intro 15972
mp 2134 3258 3258
intro 15974
intro 15975
mp 2137 3258 15976
intro 15977
dne 15978
mp 2134 15973 15979
intro 15980
mp 2138 3258 3258
intro 15982
intro 15983
mp 2140 3258 15984
intro 15985
dne 15986
mp 2138 15981 15987
intro 15988
mp 1094 3258 3258
intro 15990
intro 15991
mp 2140 3258 15992
intro 15993
dne 15994
mp 1094 15989 15995
intro 15996
mp 2141 15997 3258
mp 9815 3258 15998
intro 15999
gen 16000
mp 2143 3258 16001
intro 16002
dne 16003
mp 9780 3258 16004
intro 16005
gen 16006
mp 2146 3258 16007
intro 16008
dne 16009
intro 16010
intro 16011
intro 16012
gen 16013
gen 16014
gen 16015
gen 16016
gen 16017
mp 2155 15834 16018
intro 16019
spec 888 1 3258
imp 2251 89
all 16022
imp 16023 89
imp 1869 89
all 16025
= 902 17
imp 16027 89
all 16028
imp 16029 89
imp 16030 191
= 25 435
imp 16032 89
all 16033
imp 16034 89
= 1033 761
imp 1503 1735
imp 16037 89
imp 16038 89
imp 16036 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
imp 16035 16053
imp 16054 89
imp 16031 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
spec 2041 17 3258
spec 16060 5 16061
imp 6604 89
= 419 59
imp 16064 89
imp 2240 16065
imp 16066 89
imp 16067 89
imp 965 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
spec 6603 59 3258
= 902 974
imp 16078 89
all 16079
imp 16080 89
+ 979 435
= 17 16082
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
imp 16081 16087
imp 16088 89
imp 16089 89
imp 972 16090
imp 16091 89
imp 16092 89
imp 247 16093
imp 16094 89
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
all 16099
imp 16100 89
= 69 70
imp 16102 89
imp 2091 16103
imp 16104 89
imp 16105 89
imp 16101 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
spec 16074 5 3258
= 59 59
imp 16113 89
imp 1869 16114
imp 16115 89
imp 16116 89
imp 1437 16117
imp 16118 89
spec 16109 1 3258
mp 1437 3258 3258
mp 1869 3258 3258
mp 16113 16122 11835
intro 16123
mp 16116 16121 16124
intro 16125
mp 16119 16120 16126
intro 16127
mp 16111 16112 16128
intro 16129
mp 16076 16077 16130
intro 16131
mp 16063 3258 16132
intro 16133
gen 16134
mp 16026 16062 16135
intro 16136
dne 16137
mp 16024 3258 16138
intro 16139
gen 16140
mp 887 16021 16141
intro 16142
dne 16143
gen 16144
gen 16145
mp 2109 16020 16146
intro 16147
= 14502 17
imp 16149 89
all 16150
imp 16151 89
imp 16152 191
= 25 369
imp 16154 89
all 16155
imp 16156 89
= 1033 844
= 902 1923
imp 16159 89
all 16160
imp 16161 89
+ 1928 435
= 17 16163
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
imp 16162 16168
imp 16169 89
imp 16170 89
imp 1920 16171
imp 16172 89
imp 16173 89
imp 247 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
all 16180
imp 16181 89
imp 16182 1735
imp 16183 89
imp 16184 89
imp 16158 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
all 16194
imp 16195 89
imp 16196 89
all 16197
imp 16198 89
imp 16157 16199
imp 16200 89
imp 16153 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
all 16206
imp 2041 16207
all 16208
imp 311 191
imp 6225 89
all 16211
imp 16212 89
= 1033 0
= 902 234
imp 16215 89
all 16216
imp 16217 89
+ 239 435
= 17 16219
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
imp 16218 16224
imp 16225 89
imp 16226 89
imp 289 16227
imp 16228 89
imp 16229 89
imp 247 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 16238 1735
imp 16239 89
imp 16240 89
imp 16214 16241
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
imp 16213 16255
imp 16256 89
imp 16210 16257
imp 16258 89
imp 16259 89
all 16260
imp 16261 89
all 16262
ind 2041
imp 315 890
imp 216 89
all 16266
imp 16267 89
= 892 0
imp 16238 1008
imp 16270 89
imp 16271 89
imp 16269 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
imp 16268 16286
imp 16287 89
imp 16265 16288
imp 16289 89
spec 16260 0 3258
imp 315 16290
spec 1031 0 3258
spec 16292 1 16293
imp 11810 315
imp 97 16295
spec 210 0 3258
spec 16296 1 16297
spec 97 1 3258
mp 97 16298 16299
subst 191 0 1 3258 14127
mp 191 3258 16301
intro 16302
mp 11810 16300 16303
mp 315 16294 16304
mp 16290 16291 16305
intro 16306
mp 16262 3258 16307
intro 16308
imp 315 1231
imp 16238 1880
imp 16311 89
imp 16312 89
imp 16269 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
imp 16268 16327
imp 16328 89
imp 16310 16329
imp 16330 89
spec 16260 51 3258
subst 3691 1 0 3258 3697
spec 1312 0 3258
subst 16331 0 1 16333 16334
mp 16331 16332 16335
intro 16336
mp 16262 3258 16337
intro 16338
mp 192 16309 16339
intro 16340
dne 16341
gen 16342
mp 16263 16264 16343
spec 198 1 3258
mp 192 16345 3258
imp 2932 191
imp 2007 1848
imp 16348 89
imp 16349 89
imp 2938 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
imp 16361 89
all 16362
imp 16363 89
imp 2937 16364
imp 16365 89
imp 16347 16366
imp 16367 89
imp 16368 89
all 16369
imp 16370 89
imp 9457 191
= 1033 590
imp 1796 1735
imp 16374 89
imp 16375 89
imp 16373 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 4994 16390
imp 16391 89
imp 16372 16392
imp 16393 89
imp 16394 89
all 16395
spec 16060 1 3258
imp 2999 191
imp 1685 2070
imp 16399 89
imp 16400 89
imp 3005 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
all 16413
imp 16414 89
imp 3004 16415
imp 16416 89
imp 16398 16417
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
= 902 369
imp 16423 89
all 16424
imp 16425 89
imp 16426 191
= 736 435
imp 16428 89
all 16429
imp 16430 89
= 1912 761
imp 1503 1951
imp 16433 89
imp 16434 89
imp 16432 16435
imp 16436 89
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
all 16441
imp 16442 89
imp 16443 89
all 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
imp 16431 16449
imp 16450 89
imp 16427 16451
imp 16452 89
imp 16453 89
all 16454
imp 13932 89
all 16456
imp 16457 89
spec 16458 6 3258
imp 3061 191
imp 3103 2219
imp 16461 89
imp 16462 89
imp 3067 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 3066 16477
imp 16478 89
imp 16460 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
imp 2999 216
imp 1538 1692
imp 16486 89
imp 16487 89
imp 1685 16488
imp 16489 89
imp 16490 89
imp 3005 16491
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
imp 3004 16505
imp 16506 89
imp 16485 16507
imp 16508 89
spec 16482 8 3258
= 3057 5
imp 16511 89
all 16512
imp 16513 89
imp 16514 11459
= 8 844
imp 16516 89
all 16517
imp 16518 89
= 892 1043
imp 965 11467
imp 16521 89
imp 16522 89
imp 3103 16523
imp 16524 89
imp 16525 89
imp 16520 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
imp 16519 16540
imp 16541 89
imp 16515 16542
imp 16543 89
subst 8609 112 168 3258 8802
= 902 112
imp 16546 89
all 16547
imp 16548 89
imp 16549 1461
= 1771 761
imp 1503 1823
imp 16552 89
imp 16553 89
imp 16551 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
imp 4998 16568
imp 16569 89
imp 16550 16570
imp 16571 89
imp 15573 2480
imp 2192 2490
imp 16574 89
imp 16575 89
imp 15575 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
imp 5008 16590
imp 16591 89
imp 16573 16592
imp 16593 89
= 2156 632
imp 16595 89
all 16596
imp 16597 89
imp 16598 191
= 633 583
imp 16600 89
all 16601
imp 16602 89
= 1578 794
imp 2192 1621
imp 16605 89
imp 16606 89
imp 16604 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 16603 16621
imp 16622 89
imp 16599 16623
imp 16624 89
= 3057 632
imp 16626 89
all 16627
imp 16628 89
imp 16629 6225
= 633 844
imp 16631 89
all 16632
imp 16633 89
= 1578 1043
imp 1614 6233
imp 16636 89
imp 16637 89
imp 3103 16638
imp 16639 89
imp 16640 89
imp 16635 16641
imp 16642 89
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
imp 16634 16655
imp 16656 89
imp 16630 16657
imp 16658 89
imp 16625 16659
imp 16594 16660
= 1097 435
imp 16662 89
all 16663
imp 16664 89
imp 16665 1461
= 2162 590
imp 16667 89
all 16668
imp 16669 89
= 2167 894
imp 1147 3106
imp 16672 89
imp 16673 89
imp 16671 16674
imp 16675 89
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
imp 16685 89
all 16686
imp 16687 89
imp 16670 16688
imp 16689 89
imp 16666 16690
imp 16691 89
= 1097 634
imp 16693 89
all 16694
imp 16695 89
imp 16696 191
= 902 590
imp 16698 89
all 16699
imp 16700 89
= 4290 894
imp 1147 4462
imp 16703 89
imp 16704 89
imp 16702 16705
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
all 16717
imp 16718 89
imp 16701 16719
imp 16720 89
imp 16697 16721
imp 16722 89
= 3159 634
imp 16724 89
all 16725
imp 16726 89
imp 16727 216
= 902 938
imp 16729 89
all 16730
imp 16731 89
= 4290 1511
imp 4353 1692
imp 16734 89
imp 16735 89
imp 3205 16736
imp 16737 89
imp 16738 89
imp 16733 16739
imp 16740 89
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 16732 16753
imp 16754 89
imp 16728 16755
imp 16756 89
imp 16723 16757
imp 16692 16758
all 16759
spec 6463 17 6464
spec 16760 5 16761
spec 16661 1 16762
mp 16572 16763 3258
mp 16453 16764 3258
subst 16544 168 112 16545 16765
mp 16509 16510 16766
intro 16767
mp 16484 3258 16768
intro 16769
gen 16770
mp 16455 16459 16771
intro 16772
dne 16773
mp 16422 3258 16774
intro 16775
gen 16776
mp 16396 16397 16777
intro 16778
dne 16779
mp 16371 3258 16780
intro 16781
gen 16782
mp 196 16346 16783
intro 16784
dne 16785
mp 16206 3258 16786
intro 16787
= 14497 5
imp 16789 89
all 16790
imp 16791 89
imp 16792 1231
= 8 168
imp 16794 89
all 16795
imp 16796 89
= 892 634
imp 5756 286
all 16799
all 16800
= 902 5761
imp 16802 89
all 16803
imp 16804 89
+ 5766 435
= 17 16806
imp 16807 89
all 16808
imp 16809 89
imp 16810 89
imp 16805 16811
imp 16812 89
imp 16813 89
imp 16801 16814
imp 16815 89
imp 16816 89
imp 247 16817
imp 16818 89
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
imp 16825 1880
imp 16826 89
imp 16827 89
imp 16798 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
imp 16797 16842
imp 16843 89
imp 16793 16844
imp 16845 89
spec 16204 51 3258
= 14502 5
imp 16848 89
all 16849
imp 16850 89
imp 16851 1231
= 8 369
imp 16853 89
all 16854
imp 16855 89
= 892 844
imp 16182 1880
imp 16858 89
imp 16859 89
imp 16857 16860
imp 16861 89
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
imp 16856 16874
imp 16875 89
imp 16852 16876
imp 16877 89
spec 1312 6 3258
subst 16878 0 1 16333 16879
mp 16846 16847 16880
intro 16881
mp 16206 3258 16882
intro 16883
mp 192 16788 16884
intro 16885
dne 16886
gen 16887
intro 16888
gen 16889
mp 16209 16344 16890
mp 2042 16148 16891
intro 16892
imp 9166 89
= 17 112
imp 16895 89
imp 5528 89
imp 16897 9461
imp 706 16898
spec 210 17 3258
spec 16899 112 16900
mp 1770 16901 11777
subst 5337 17 112 3258 5727
mp 9166 3258 16903
intro 16904
mp 16896 16902 16905
+ 632 5
= 16907 435
imp 16908 11545
+ 634 17
= 16910 583
imp 16911 6339
all 16912
+ 844 17
= 16914 590
= 3834 938
imp 16916 89
all 16917
imp 16918 89
imp 16919 216
= 1097 903
imp 16921 89
all 16922
imp 16923 89
= 10299 1476
imp 10324 1692
imp 16926 89
imp 16927 89
imp 3881 16928
imp 16929 89
imp 16930 89
imp 16925 16931
imp 16932 89
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
imp 16924 16945
imp 16946 89
imp 16920 16947
imp 16948 89
imp 10348 16949
imp 9931 16950
imp 16915 16951
all 16952
all 16953
= 1455 761
imp 7289 1461
imp 6810 1547
imp 16957 89
imp 16958 89
imp 7295 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
all 16965
imp 16966 89
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
imp 7294 16973
imp 16974 89
imp 16956 16975
imp 16976 89
= 6764 632
imp 16978 89
all 16979
imp 16980 89
imp 16981 191
= 633 794
imp 16983 89
all 16984
imp 16985 89
= 1578 1156
imp 6810 1621
imp 16988 89
imp 16989 89
imp 16987 16990
imp 16991 89
imp 16992 89
all 16993
imp 16994 89
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
all 17002
imp 17003 89
imp 16986 17004
imp 17005 89
imp 16982 17006
imp 17007 89
imp 4247 216
imp 3988 1695
imp 17010 89
imp 17011 89
imp 4253 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 4252 17026
imp 17027 89
imp 17009 17028
imp 17029 89
imp 17008 17030
imp 16977 17031
imp 16955 17032
all 17033
all 17034
all 17035
spec 1723 127 3258
spec 17036 112 17037
spec 16954 1 17038
spec 16913 17 17039
spec 16909 5 17040
mp 1908 17041 3258
mp 2511 17042 3258
mp 2536 17043 3258
mp 11491 3258 17044
intro 17045
gen 17046
mp 1910 16906 17047
intro 17048
dne 17049
mp 2031 3258 17050
intro 17051
= 1 18
= 13 51
= 736 112
imp 17055 89
all 17056
imp 17057 89
imp 17058 1231
= 1771 583
imp 1820 1288
imp 17061 89
imp 17062 89
imp 1070 17063
imp 17064 89
imp 17065 89
imp 17060 17066
imp 17067 89
imp 17068 89
all 17069
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
all 17075
imp 17076 89
imp 17077 89
all 17078
imp 17079 89
imp 15687 17080
imp 17081 89
imp 17059 17082
imp 17083 89
imp 17058 1461
imp 1070 1823
imp 17086 89
imp 17087 89
imp 17060 17088
imp 17089 89
imp 17090 89
all 17091
imp 17092 89
imp 17093 89
all 17094
imp 17095 89
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 15687 17102
imp 17103 89
imp 17085 17104
imp 17105 89
= 633 127
imp 17107 89
all 17108
imp 17109 89
imp 17110 2480
= 128 127
imp 17112 89
all 17113
imp 17114 89
= 1467 590
imp 1796 2490
imp 17117 89
imp 17118 89
imp 17116 17119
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
imp 17130 89
all 17131
imp 17132 89
imp 17115 17133
imp 17134 89
imp 17111 17135
imp 17136 89
imp 17110 191
imp 1796 2070
imp 17139 89
imp 17140 89
imp 17116 17141
imp 17142 89
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
all 17147
imp 17148 89
imp 17149 89
all 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
imp 17115 17155
imp 17156 89
imp 17138 17157
imp 17158 89
imp 17159 7187
imp 17137 17160
= 902 435
imp 17162 89
all 17163
imp 17164 89
imp 17165 1461
= 2162 435
imp 17167 89
all 17168
imp 17169 89
= 2167 761
imp 1503 3106
imp 17172 89
imp 17173 89
imp 17171 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 17170 17188
imp 17189 89
imp 17166 17190
imp 17191 89
imp 17165 191
imp 1503 2219
imp 17194 89
imp 17195 89
imp 17171 17196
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
imp 17170 17210
imp 17211 89
imp 17193 17212
imp 17213 89
imp 17214 104
imp 17192 17215
all 17216
= 2156 112
imp 17218 89
all 17219
imp 17220 89
imp 17221 1461
= 113 583
imp 17223 89
all 17224
imp 17225 89
= 1771 794
imp 2192 1823
imp 17228 89
imp 17229 89
imp 17227 17230
imp 17231 89
imp 17232 89
all 17233
imp 17234 89
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 17226 17244
imp 17245 89
imp 17222 17246
imp 17247 89
imp 17221 191
imp 2192 1848
imp 17250 89
imp 17251 89
imp 17227 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
imp 17263 89
all 17264
imp 17265 89
imp 17226 17266
imp 17267 89
imp 17249 17268
imp 17269 89
imp 17270 104
imp 17248 17271
all 17272
all 17273
spec 1874 17 3258
spec 17274 17 17275
spec 17217 5 17276
spec 17161 51 17277
subst 3289 112 17 3258 3258
mp 17106 17278 17279
spec 1901 17 3258
mp 17084 17280 17281
subst 5982 5 51 17282 5990
= 302 51
imp 1642 191
imp 1572 17285
spec 13935 168 13936
spec 17286 1 17287
= 7 632
imp 17289 89
all 17290
imp 17291 89
subst 8609 112 17 3258 8802
spec 92 168 3258
subst 17292 17 112 17293 17294
mp 1906 17288 17295
mp 1972 17296 3258
subst 3691 1 0 17297 3697
subst 17284 0 1 17298 5297
subst 17054 51 5 17283 17299
subst 17053 8 51 17300 4963
imp 17292 1231
= 1578 127
imp 1614 1288
imp 17304 89
imp 17305 89
imp 1258 17306
imp 17307 89
imp 17308 89
imp 17303 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
all 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
imp 9461 17323
imp 17324 89
imp 17302 17325
imp 17326 89
= 369 193
refl 168
law 17329
subst 17328 17 112 17293 17330
spec 1901 168 3258
subst 17327 168 369 17331 17332
subst 13966 51 8 17301 17333
mp 2031 3258 17334
intro 17335
mp 16894 17052 17336
intro 17337
dne 17338
mp 2031 3258 17339
intro 17340
= 13 0
= 2 0
= 113 369
imp 17344 89
all 17345
imp 17346 89
imp 706 11768
imp 1460 17348
imp 108 11283
imp 13905 17350
all 17351
spec 125 369 3258
spec 17352 17 17353
spec 17349 168 17354
mp 1765 17355 3258
spec 102 17 3258
mp 17347 17356 17357
mp 1906 17288 17358
mp 1972 17359 3258
subst 3691 1 0 17360 3697
add0 0
law 17362
subst 17343 0 1 17361 17363
subst 17342 0 5 13941 17364
subst 17053 8 0 17365 4963
= 1644 5
imp 17367 89
all 17368
imp 17369 89
imp 17370 890
= 8 634
imp 17372 89
all 17373
imp 17374 89
= 892 903
imp 1685 1008
imp 17377 89
imp 17378 89
imp 17376 17379
imp 17380 89
imp 17381 89
all 17382
imp 17383 89
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
all 17391
imp 17392 89
imp 17375 17393
imp 17394 89
imp 17371 17395
imp 17396 89
imp 17370 17397
spec 1031 369 3258
spec 17398 168 17399
mp 1977 17400 14013
subst 13966 0 8 17366 17401
mp 2031 3258 17402
intro 17403
mp 11764 17341 17404
intro 17405
dne 17406
intro 17407
intro 17408
gen 17409
gen 17410
gen 17411
gen 17412
mp 2037 16893 17413
intro 17414
imp 15259 1231
= 25 17
imp 17417 89
all 17418
imp 17419 89
= 1033 435
imp 1094 1288
imp 17422 89
imp 17423 89
imp 930 17424
imp 17425 89
imp 17426 89
imp 17421 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
all 17439
imp 17440 89
imp 17420 17441
imp 17442 89
imp 17416 17443
imp 17444 89
* 52 51
= 17446 1
= 14115 5
= 14030 17
= 1283 5
imp 17450 17084
imp 1341 17451
imp 1437 17452
imp 1437 17453
imp 17449 17454
= 3301 112
imp 17110 1231
imp 1538 1288
imp 17458 89
imp 17459 89
imp 1796 17460
imp 17461 89
imp 17462 89
imp 17116 17463
imp 17464 89
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
all 17475
imp 17476 89
imp 17115 17477
imp 17478 89
imp 17457 17479
imp 17480 89
imp 1284 17481
imp 1341 17482
imp 2066 17483
imp 16101 17484
imp 17456 17485
all 17486
= 3303 127
imp 17165 1231
imp 2216 1288
imp 17490 89
imp 17491 89
imp 1503 17492
imp 17493 89
imp 17494 89
imp 17171 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
imp 17170 17509
imp 17510 89
imp 17489 17511
imp 17512 89
imp 1284 17513
imp 1341 17514
imp 965 17515
imp 1258 17516
imp 17488 17517
all 17518
all 17519
= 2156 583
imp 17521 89
all 17522
imp 17523 89
imp 17524 1231
= 1104 583
imp 17526 89
all 17527
imp 17528 89
= 1109 794
imp 1184 1288
imp 17531 89
imp 17532 89
imp 2192 17533
imp 17534 89
imp 17535 89
imp 17530 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
all 17545
imp 17546 89
imp 17547 89
all 17548
imp 17549 89
imp 17529 17550
imp 17551 89
imp 17525 17552
imp 17553 89
imp 1284 17554
imp 999 17555
imp 1094 17556
imp 930 17557
imp 17421 17558
all 17559
all 17560
all 17561
= 1097 590
imp 17563 89
all 17564
imp 17565 89
imp 17566 1102
= 6696 590
imp 17568 89
all 17569
imp 17570 89
= 6701 894
imp 6726 1190
imp 17573 89
imp 17574 89
imp 1147 17575
imp 17576 89
imp 17577 89
imp 17572 17578
imp 17579 89
imp 17580 89
all 17581
imp 17582 89
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
all 17590
imp 17591 89
imp 17571 17592
imp 17593 89
imp 17567 17594
imp 17595 89
imp 1096 17596
imp 999 17597
imp 1820 17598
imp 1070 17599
imp 17060 17600
all 17601
all 17602
all 17603
all 17604
imp 15531 1102
imp 6385 1193
imp 17607 89
imp 17608 89
imp 15537 17609
imp 17610 89
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
all 17618
imp 17619 89
imp 17620 89
all 17621
imp 17622 89
imp 15536 17623
imp 17624 89
imp 17606 17625
imp 17626 89
imp 1096 17627
imp 999 17628
imp 1094 17629
imp 1796 17630
imp 16373 17631
all 17632
all 17633
all 17634
all 17635
all 17636
spec 1225 5 3258
spec 17637 5 17638
spec 17605 51 17639
spec 17562 0 17640
spec 17520 1 17641
spec 17487 1 17642
spec 17455 51 17643
add0 5
law 17645
mp 17448 17644 17646
mp 843 17647 3258
mp 843 17648 3258
mp 301 17649 3258
* 2844 51
= 17651 1
= 17651 52
refl 17446
law 17654
subst 17653 52 1 10845 17655
subst 17652 52 1 10845 17656
mp 17447 17650 17657
mp 17445 3258 17658
intro 17659
gen 17660
mp 887 16021 17661
intro 17662
dne 17663
gen 17664
mp 1902 17415 17665
intro 17666
= 127 112
= 435 127
= 583 435
* 583 193
* 435 193
= 17671 17672
* 590 193
= 17674 17671
= 590 583
imp 17675 17676
* 761 193
= 17678 221
= 761 5
imp 17679 17680
all 17681
spec 229 583 3258
spec 17682 435 17683
spec 17677 1 17684
= 8613 10878
* 590 419
= 17687 1
* 435 69
* 69 435
* 419 583
= 17691 1
* 583 419
= 1 17693
= 17693 1
= 17693 10878
refl 17689
law 17697
subst 17696 69 7363 10207 17698
subst 17695 11896 11882 12061 17699
subst 17694 17689 11882 17700 17698
= 17691 9113
refl 17690
law 17703
subst 17702 69 7363 10207 17704
subst 17692 12149 11882 12195 17705
subst 17692 11882 17689 17701 17706
= 1 17691
imp 6768 4061
imp 6834 4109
imp 17710 89
imp 17711 89
imp 6810 17712
imp 17713 89
imp 17714 89
imp 6776 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
all 17724
imp 17725 89
imp 17726 89
all 17727
imp 17728 89
imp 6774 17729
imp 17730 89
imp 17709 17731
imp 17732 89
imp 7664 4140
imp 7696 4188
imp 17735 89
imp 17736 89
imp 6917 17737
imp 17738 89
imp 17739 89
imp 7672 17740
imp 17741 89
imp 17742 89
all 17743
imp 17744 89
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
imp 7670 17754
imp 17755 89
imp 17734 17756
imp 17757 89
* 324 583
= 17759 127
imp 11789 17760
imp 13044 17761
imp 13211 17762
imp 13187 17763
imp 17758 17764
imp 7870 4284
imp 7902 4359
imp 17767 89
imp 17768 89
imp 7782 17769
imp 17770 89
imp 17771 89
imp 7878 17772
imp 17773 89
imp 17774 89
all 17775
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
imp 7876 17786
imp 17787 89
imp 17766 17788
imp 17789 89
= 5476 435
imp 12544 17791
imp 1184 17792
imp 13269 17793
imp 13245 17794
imp 17790 17795
all 17796
imp 8109 12556
imp 8141 12593
imp 17799 89
imp 17800 89
imp 8023 17801
imp 17802 89
imp 17803 89
imp 8117 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
all 17813
imp 17814 89
imp 17815 89
all 17816
imp 17817 89
imp 8115 17818
imp 17819 89
imp 17798 17820
imp 17821 89
imp 6726 12620
imp 6385 17823
imp 13303 17824
imp 17822 17825
all 17826
all 17827
imp 9988 12632
imp 10020 12704
imp 17830 89
imp 17831 89
imp 8227 17832
imp 17833 89
imp 17834 89
imp 9996 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
all 17844
imp 17845 89
imp 17846 89
all 17847
imp 17848 89
imp 9994 17849
imp 17850 89
imp 17829 17851
imp 17852 89
imp 6834 12729
imp 6810 17854
imp 6776 17855
imp 17853 17856
all 17857
all 17858
all 17859
spec 13418 435 13495
spec 17860 127 17861
spec 17828 112 17862
spec 17797 17 17863
spec 17765 5 17864
mp 17733 17865 3258
mp 13136 17866 3258
mp 13044 17867 3258
mp 1796 17868 3258
mp 965 17869 3258
subst 17708 17690 112 17870 17704
subst 8610 17690 17689 17707 17871
subst 13629 112 17689 17872 13505
= 1 11870
subst 17874 11867 13510 13636 13634
= 17687 8613
* 583 69
refl 17877
law 17878
subst 17876 69 7363 10207 17879
subst 17688 13673 13510 13805 17880
subst 17688 13510 11867 17875 17881
subst 17688 11867 17689 17873 17882
subst 17686 69 193 3258 17883
mp 17673 17685 17884
mp 17670 3258 17885
intro 17886
gen 17887
mp 11804 11839 17888
intro 17889
dne 17890
mp 17669 3258 17891
intro 17892
gen 17893
mp 11797 11798 17894
intro 17895
dne 17896
mp 17668 3258 17897
intro 17898
gen 17899
mp 11791 11792 17900
intro 17901
dne 17902
mp 9166 3258 17903
intro 17904
gen 17905
mp 11791 11792 17906
intro 17907
dne 17908
mp 37 3258 17909
intro 17910
gen 17911
mp 1769 11777 17912
intro 17913
dne 17914
mp 104 3258 17915
intro 17916
spec 13901 1 13937
mp 1765 17918 3258
mp 1869 17919 3258
subst 3691 1 0 17920 3697
subst 7187 0 1 17921 13940
mp 104 3258 17922
intro 17923
mp 11764 17917 17924
intro 17925
dne 17926
intro 17927
intro 17928
gen 17929
gen 17930
gen 17931
gen 17932
mp 1875 17667 17933
intro 17934
mp 1732 3258 3258
intro 17936
intro 17937
mp 1755 3258 17938
intro 17939
dne 17940
mp 1731 17941 3258
intro 17942
intro 17943
gen 17944
gen 17945
gen 17946
mp 1761 17935 17947
intro 17948
imp 1368 315
all 17950
imp 1726 17951
all 17952
imp 1341 315
all 17954
ind 1726
spec 1343 1 3258
mp 1341 17957 3258
subst 3691 1 51 17958 3697
spec 306 0 3258
subst 315 51 1 17959 17960
intro 17961
gen 17962
mp 17955 17956 17963
imp 2781 286
all 17965
all 17966
imp 17967 2800
imp 17968 89
imp 17969 89
imp 247 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
= 5 374
imp 17979 89
imp 999 17980
imp 17981 89
imp 17982 89
all 17983
imp 17984 89
imp 17978 17985
spec 1412 5 3258
spec 17986 1 17987
mp 1368 17988 3258
subst 5982 5 1403 3258 5990
= 302 369
imp 17991 89
all 17992
imp 17993 89
= 302 632
imp 17995 89
all 17996
imp 17997 89
= 302 639
imp 17999 89
all 18000
imp 18001 89
imp 315 18002
imp 17998 18003
spec 322 168 3258
spec 18004 1 18005
spec 306 17 3258
mp 17994 18006 18007
imp 999 315
spec 18009 1 3258
mp 1402 18010 3258
mp 315 18008 18011
subst 315 1403 5 17990 18012
intro 18013
mp 1404 3258 3258
intro 18015
intro 18016
mp 1406 3258 18017
intro 18018
dne 18019
mp 1404 18014 18020
intro 18021
mp 1402 3258 3258
intro 18023
intro 18024
mp 1406 3258 18025
intro 18026
dne 18027
mp 1402 18022 18028
intro 18029
mp 1407 18030 3258
mp 311 3258 18031
intro 18032
gen 18033
mp 1409 17989 18034
intro 18035
dne 18036
intro 18037
gen 18038
intro 18039
gen 18040
mp 17953 17964 18041
mp 1727 17949 18042
intro 18043
imp 6024 11459
imp 4353 11467
imp 18046 89
imp 18047 89
imp 3103 18048
imp 18049 89
imp 18050 89
imp 6030 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
all 18063
imp 18064 89
imp 6029 18065
imp 18066 89
imp 18045 18067
imp 18068 89
= 4916 0
imp 6082 18070
+ 590 583
* 59 18072
= 18073 17
imp 18074 89
imp 999 18075
imp 18076 89
imp 18077 89
imp 4563 18078
imp 18079 89
imp 18080 89
imp 3205 18081
imp 18082 89
imp 18083 89
imp 6088 18084
imp 18085 89
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 6087 18098
imp 18099 89
imp 18071 18100
imp 18101 89
imp 16919 16269
+ 761 590
* 59 18104
= 18105 17
imp 18106 89
imp 999 18107
imp 18108 89
imp 18109 89
imp 10324 18110
imp 18111 89
imp 18112 89
imp 3881 18113
imp 18114 89
imp 18115 89
imp 16925 18116
imp 18117 89
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 16924 18130
imp 18131 89
imp 18103 18132
imp 18133 89
* 634 1
* 973 18135
* 18136 892
= 18137 11876
+ 14822 1
= 18139 5761
imp 18140 89
all 18141
imp 18142 89
+ 5766 11873
= 17 18144
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
imp 18143 18149
imp 18150 89
imp 18151 89
imp 16801 18152
imp 18153 89
imp 18154 89
imp 247 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
imp 18160 89
all 18161
imp 18162 89
+ 14848 1
= 18164 1923
imp 18165 89
all 18166
imp 18167 89
+ 1928 11874
= 17 18169
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
imp 18168 18174
imp 18175 89
imp 18176 89
imp 1920 18177
imp 18178 89
imp 18179 89
imp 247 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
+ 844 634
= 18189 938
+ 938 844
= 18191 903
imp 1920 8687
imp 18193 89
imp 18194 89
imp 247 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
imp 18200 89
all 18201
imp 18202 89
* 11876 1
* 18204 1686
= 18205 11873
= 1686 0
imp 12369 18207
+ 794 761
* 59 18209
= 18210 17
imp 18211 89
imp 999 18212
imp 18213 89
imp 18214 89
imp 10408 18215
imp 18216 89
imp 18217 89
imp 3988 18218
imp 18219 89
imp 18220 89
imp 12375 18221
imp 18222 89
imp 18223 89
all 18224
imp 18225 89
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
all 18233
imp 18234 89
imp 12374 18235
imp 18236 89
imp 18208 18237
imp 18238 89
imp 18206 18239
imp 18203 18240
imp 12336 18241
imp 12363 18242
imp 18192 18243
+ 903 938
= 18245 1043
imp 1586 8729
imp 18247 89
imp 18248 89
imp 247 18249
imp 18250 89
imp 18251 89
all 18252
imp 18253 89
imp 18254 89
all 18255
imp 18256 89
= 11462 11874
= 11461 0
imp 12403 18259
+ 894 794
* 59 18261
= 18262 17
imp 18263 89
imp 999 18264
imp 18265 89
imp 18266 89
imp 10501 18267
imp 18268 89
imp 18269 89
imp 4428 18270
imp 18271 89
imp 18272 89
imp 12409 18273
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
all 18279
imp 18280 89
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
all 18285
imp 18286 89
imp 12408 18287
imp 18288 89
imp 18260 18289
imp 18290 89
imp 18258 18291
imp 18257 18292
imp 4353 18293
imp 12462 18294
imp 18246 18295
all 18296
+ 1043 903
= 18298 1511
= 736 1660
imp 18300 89
all 18301
imp 18302 89
+ 1665 112
= 17 18304
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
imp 18303 18309
imp 18310 89
imp 18311 89
imp 1657 18312
imp 18313 89
imp 18314 89
imp 247 18315
imp 18316 89
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
all 18321
imp 18322 89
= 18072 0
imp 12474 18324
+ 1035 894
* 59 18326
= 18327 17
imp 18328 89
imp 999 18329
imp 18330 89
imp 18331 89
imp 10596 18332
imp 18333 89
imp 18334 89
imp 4632 18335
imp 18336 89
imp 18337 89
imp 12480 18338
imp 18339 89
imp 18340 89
all 18341
imp 18342 89
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
all 18350
imp 18351 89
imp 12479 18352
imp 18353 89
imp 18325 18354
imp 18355 89
imp 18074 18356
imp 18323 18357
imp 4563 18358
imp 3205 18359
imp 18299 18360
all 18361
all 18362
= 18104 0
imp 12555 18364
+ 1156 1035
* 59 18366
= 18367 17
imp 18368 89
imp 999 18369
imp 18370 89
imp 18371 89
imp 12587 18372
imp 18373 89
imp 18374 89
imp 4811 18375
imp 18376 89
imp 18377 89
imp 12563 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
all 18390
imp 18391 89
imp 12561 18392
imp 18393 89
imp 18365 18394
imp 18395 89
imp 18106 18396
imp 999 18397
imp 10324 18398
imp 3881 18399
imp 16925 18400
all 18401
all 18402
all 18403
imp 12631 1102
imp 12698 1190
imp 18406 89
imp 18407 89
imp 12674 18408
imp 18409 89
imp 18410 89
imp 12639 18411
imp 18412 89
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 12637 18425
imp 18426 89
imp 18405 18427
imp 18428 89
imp 1096 18429
imp 999 18430
imp 10408 18431
imp 3988 18432
imp 12375 18433
all 18434
all 18435
all 18436
all 18437
= 1033 1120
= 12737 583
imp 18440 89
all 18441
imp 18442 89
imp 18443 1102
= 1104 3068
imp 18445 89
all 18446
imp 18447 89
= 1109 3953
imp 12783 1193
imp 18450 89
imp 18451 89
imp 18449 18452
imp 18453 89
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
all 18458
imp 18459 89
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
all 18464
imp 18465 89
imp 18448 18466
imp 18467 89
imp 18444 18468
imp 18469 89
imp 1096 18470
imp 999 18471
imp 1094 18472
imp 4428 18473
imp 18439 18474
all 18475
all 18476
all 18477
all 18478
all 18479
spec 1225 938 3258
spec 18480 844 18481
spec 18438 892 18482
spec 18404 634 18483
spec 18363 11876 18484
spec 18297 973 18485
spec 18244 18135 18486
= 18191 1
+ 844 435
s 18489
+ 938 583
s 18491
= 18492 193
refl 18490
law 18494
subst 18493 18489 590 3258 18495
+ 435 583
+ 51 18497
+ 51 18498
= 1 18492
= 18492 1
+ 18498 51
+ 583 590
+ 51 18503
+ 18504 51
= 18505 1
+ 18497 51
+ 51 18507
+ 18503 51
+ 51 18509
= 18510 302
= 18509 1
+ 435 10743
+ 583 302
+ 51 1104
= 18514 18515
+ 590 8
+ 5 6696
= 18517 18518
all 18519
spec 34 435 3258
spec 18520 51 18521
spec 18516 583 18522
+ 435 2593
+ 583 9816
= 18525 1104
refl 18524
law 18527
subst 18526 2593 10743 10749 18528
+ 18503 1
+ 583 6696
= 18530 18531
+ 7856 1
= 18533 18517
all 18534
spec 23 435 3258
spec 18535 583 18536
spec 18532 51 18537
subst 18512 18524 18513 18529 18538
subst 18512 18513 18498 18523 18539
refl 18508
law 18541
subst 18511 18507 18498 18540 18542
+ 18504 1
+ 51 18530
= 18544 18545
spec 13007 18497 13008
spec 18546 51 18547
subst 18506 18508 18499 18543 18548
s 18498
= 1 18505
+ 18498 0
s 18552
+ 18504 0
s 18554
= 18555 193
add0 18498
law 18557
refl 18553
law 18559
subst 18556 18552 18498 18558 18560
addS 18498 0
law 18562
subst 18506 18553 18550 18561 18563
refl 18502
law 18565
subst 18551 18502 18550 18564 18566
= 18491 1
+ 10743 435
+ 10838 583
= 18570 1
+ 51 11461
+ 51 18072
= 18573 302
spec 10747 435 10748
refl 18572
law 18576
subst 18574 11461 18497 18575 18577
+ 10838 1
+ 51 6696
= 18579 18580
spec 13007 583 13008
spec 18581 435 18582
subst 18571 18572 18498 18578 18583
= 18491 8373
refl 18489
law 18586
subst 18585 844 10743 10765 18587
subst 18568 18569 18498 18584 18588
subst 18493 18489 18498 18589 18495
subst 18501 18550 18502 18567 18590
subst 18501 18502 18499 18549 18591
subst 18500 18490 18499 18592 18495
+ 10743 8371
+ 10838 10743
= 18595 1
+ 583 8371
+ 51 18597
+ 590 10743
+ 51 18599
= 18600 302
= 18599 1
+ 590 302
= 18603 18580
+ 761 8
+ 5 6770
= 18605 18606
all 18607
spec 34 583 3258
spec 18608 51 18609
spec 18604 435 18610
subst 18602 18572 18498 18578 18611
refl 18598
law 18613
subst 18601 18597 18498 18612 18614
spec 18581 8371 18582
subst 18596 18598 18499 18615 18616
+ 10743 634
+ 10838 844
= 18619 18579
refl 18618
law 18621
subst 18620 634 8371 8395 18622
+ 1 844
= 18191 18624
refl 18189
law 18626
subst 18625 844 10743 10765 18627
subst 18488 18618 18594 18623 18628
subst 18488 18594 18499 18617 18629
subst 18488 18499 18490 18593 18630
subst 18488 18490 938 18496 18631
mp 18190 18487 18632
mp 12336 18633 13129
spec 11207 5 11208
mp 1820 18635 3258
mp 18188 18634 18636
* 1043 112
s 18638
+ 18639 1
= 18640 1923
imp 18641 89
all 18642
imp 18643 89
+ 1928 18638
= 17 18645
imp 18646 89
all 18647
imp 18648 89
imp 18649 89
imp 18644 18650
imp 18651 89
imp 18652 89
imp 1920 18653
imp 18654 89
imp 18655 89
imp 247 18656
imp 18657 89
imp 18658 89
all 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
imp 12544 18664
spec 884 435 3258
spec 18665 1 18666
mp 11789 18667 3258
mp 18163 18637 18668
* 11876 973
* 18670 1686
= 18671 1
* 5 18135
* 18673 127
* 844 18674
* 973 1
* 18676 112
* 634 18677
+ 18675 18678
* 17 973
* 18680 435
* 938 18681
* 11877 127
* 844 18683
+ 18682 18684
= 18685 1
+ 9890 9263
+ 9892 9622
= 18688 11270
= 1 761
= 1 18491
subst 18691 18489 590 3258 18587
refl 590
law 18693
subst 18690 590 18489 18692 18694
= 18688 1
+ 9904 8611
+ 17 18697
+ 17 18698
* 18490 17
* 18492 112
= 1 18701
= 18701 1
* 18499 17
+ 51 18504
* 18705 112
= 18706 1
* 18498 17
+ 9349 18708
* 18504 112
+ 10921 18710
= 18711 1
+ 17 18708
+ 112 18710
= 18714 113
= 18710 1
* 18497 17
+ 9349 18717
* 18503 112
+ 10921 18719
= 18720 1
+ 17 18717
+ 112 18719
= 18723 113
= 18719 1
+ 10249 8438
+ 11929 8403
= 18727 1
+ 9904 8438
+ 11904 8403
+ 11904 1
= 18730 18731
refl 18729
law 18733
subst 18732 8438 8611 8617 18734
= 18727 10930
refl 18726
law 18737
subst 18736 10249 9904 11935 18738
subst 18728 18729 18697 18735 18739
* 18503 1
+ 10878 8613
= 18741 18742
spec 12072 583 12073
spec 18743 17 18744
subst 18725 18726 18697 18740 18745
refl 18722
law 18747
subst 18724 18717 18697 18746 18748
+ 1 18719
= 18720 18750
refl 18718
law 18752
subst 18751 9349 17 10932 18753
subst 18721 18722 18698 18749 18754
* 18504 1
+ 55 18741
= 18756 18757
spec 10944 18497 10945
spec 18758 17 18759
subst 18716 18718 18698 18755 18760
refl 18713
law 18762
subst 18715 18708 18698 18761 18763
+ 1 18710
= 18711 18765
refl 18709
law 18767
subst 18766 9349 17 10932 18768
subst 18712 18713 18699 18764 18769
* 18705 1
+ 55 18756
= 18771 18772
spec 10944 18498 10945
spec 18773 17 18774
subst 18707 18709 18699 18770 18775
= 18701 2749
refl 18700
law 18778
subst 18777 18490 18499 18592 18779
subst 18703 18704 18699 18776 18780
subst 18702 18700 18699 18781 18779
+ 17 9904
+ 10864 18783
+ 112 11904
+ 10866 18785
= 18786 1
+ 8611 18783
+ 17 18788
+ 8699 18785
+ 112 18790
= 18791 113
= 18790 1
+ 8611 9904
+ 17 18794
+ 8699 11904
+ 112 18796
= 18797 113
+ 8699 1
+ 1 8699
= 18799 18800
spec 15 8611 3258
spec 18801 9904 18802
refl 18795
law 18804
subst 18798 18794 18697 18803 18805
+ 8699 113
+ 112 18799
= 18807 18808
* 127 761
+ 18810 8
+ 18810 1
+ 5 18812
= 18811 18813
all 18814
spec 34 8611 3258
spec 18815 17 18816
spec 18809 9904 18817
subst 18793 18795 18698 18806 18818
refl 18789
law 18820
subst 18792 18788 18698 18819 18821
+ 10866 1
= 18823 18808
+ 10906 1
= 18825 11351
all 18826
spec 23 17 3258
spec 18827 8611 18828
spec 18824 18783 18829
subst 18787 18789 18699 18822 18830
+ 10864 9263
+ 10866 9622
= 18833 18823
= 9622 1
* 8371 17
* 10743 112
= 18837 1
+ 9349 10249
+ 10921 11929
= 18840 1
+ 17 10249
+ 112 11929
= 18843 113
refl 18842
law 18845
subst 18844 10249 9904 11935 18846
+ 1 11929
= 18840 18848
refl 18839
law 18850
subst 18849 9349 17 10932 18851
subst 18841 18842 18783 18847 18852
* 10743 1
+ 55 10878
= 18854 18855
spec 10944 435 10945
spec 18856 17 18857
subst 18838 18839 18783 18853 18858
= 9622 2749
refl 9263
law 18861
subst 18860 634 8371 8395 18862
subst 18835 18836 18783 18859 18863
refl 18832
law 18865
subst 18834 9263 18783 18864 18866
+ 1 9622
= 18688 18868
refl 18687
law 18870
subst 18869 9890 10864 10953 18871
subst 18696 18832 18784 18867 18872
subst 18696 18784 18699 18831 18873
subst 18696 18699 18700 18782 18874
subst 18689 18489 590 18695 18875
* 938 1
+ 18877 18684
= 18878 18688
= 1 18681
+ 583 634
= 18881 590
imp 6694 1102
imp 6385 17575
imp 18884 89
imp 18885 89
imp 6702 18886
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
imp 6700 18900
imp 18901 89
imp 18883 18902
imp 18903 89
+ 590 844
= 18905 761
* 70 435
= 18907 112
imp 18203 18908
imp 1796 18909
imp 13044 18910
imp 18906 18911
imp 17733 18912
+ 761 938
= 18914 794
= 2482 127
imp 18257 18916
imp 2216 18917
imp 13211 18918
imp 18915 18919
imp 17758 18920
all 18921
+ 794 903
= 18923 894
imp 18323 5477
imp 1184 18925
imp 1147 18926
imp 18924 18927
imp 17790 18928
all 18929
all 18930
imp 999 1186
imp 6726 18932
imp 6385 18933
imp 6702 18934
imp 17822 18935
all 18936
all 18937
all 18938
imp 9988 1102
imp 10020 1190
imp 18941 89
imp 18942 89
imp 8227 18943
imp 18944 89
imp 18945 89
imp 9996 18946
imp 18947 89
imp 18948 89
all 18949
imp 18950 89
imp 18951 89
all 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 9994 18960
imp 18961 89
imp 18940 18962
imp 18963 89
imp 6834 1443
imp 6810 18965
imp 6776 18966
imp 18964 18967
all 18968
all 18969
all 18970
all 18971
imp 10065 1102
imp 10106 1193
imp 18974 89
imp 18975 89
imp 10071 18976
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
imp 18987 89
all 18988
imp 18989 89
imp 10070 18990
imp 18991 89
imp 18973 18992
imp 18993 89
= 1033 1119
imp 6917 1444
imp 18995 18996
imp 18994 18997
all 18998
all 18999
all 19000
all 19001
all 19002
spec 1453 590 3258
spec 19003 583 19004
spec 18972 127 19005
spec 18939 634 19006
spec 18931 17 19007
spec 18922 5 19008
spec 18913 18135 19009
mp 18904 19010 3258
= 18905 1
subst 18691 18489 18498 18589 18587
= 18905 6696
refl 18881
law 19015
subst 19014 634 8371 8395 19016
subst 19012 18597 18498 18612 19017
subst 19012 18498 18489 19013 19018
subst 19012 18489 590 3258 19019
mp 18882 19011 19020
mp 1796 19021 3258
mp 1820 19022 3258
mp 18163 19023 18668
refl 18674
law 19025
subst 18880 18674 17 19024 19026
* 844 1
+ 9892 19028
= 19029 18688
= 1 18683
= 18489 590
imp 10293 3793
imp 10324 5481
imp 19034 89
imp 19035 89
imp 6385 19036
imp 19037 89
imp 19038 89
imp 10300 19039
imp 19040 89
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
all 19045
imp 19046 89
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
all 19051
imp 19052 89
imp 10298 19053
imp 19054 89
imp 19033 19055
imp 19056 89
imp 10377 1102
imp 10408 1190
imp 19059 89
imp 19060 89
imp 6810 19061
imp 19062 89
imp 19063 89
imp 10384 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
all 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
imp 10382 19078
imp 19079 89
imp 19058 19080
imp 19081 89
= 18491 761
* 18204 127
= 19084 112
imp 12544 19085
imp 12336 19086
imp 13044 19087
imp 19083 19088
imp 19082 19089
imp 10470 4061
imp 10501 4109
imp 19092 89
imp 19093 89
imp 6917 19094
imp 19095 89
imp 19096 89
imp 10477 19097
imp 19098 89
imp 19099 89
all 19100
imp 19101 89
imp 19102 89
all 19103
imp 19104 89
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
all 19109
imp 19110 89
imp 10475 19111
imp 19112 89
imp 19091 19113
imp 19114 89
+ 903 590
= 19116 794
= 1539 127
imp 11179 19118
imp 4353 19119
imp 13211 19120
imp 19117 19121
imp 19115 19122
all 19123
imp 10565 4140
imp 10596 4188
imp 19126 89
imp 19127 89
imp 7782 19128
imp 19129 89
imp 19130 89
imp 10572 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 19139 89
all 19140
imp 19141 89
imp 19142 89
all 19143
imp 19144 89
imp 10570 19145
imp 19146 89
imp 19125 19147
imp 19148 89
+ 1043 761
= 19150 894
imp 13098 2483
imp 4563 19152
imp 1147 19153
imp 19151 19154
imp 19149 19155
all 19156
all 19157
= 7977 1476
imp 19159 89
all 19160
imp 19161 89
imp 19162 4284
= 7736 1156
imp 19164 89
all 19165
imp 19166 89
= 12562 1111
imp 12587 4359
imp 19169 89
imp 19170 89
imp 8023 19171
imp 19172 89
imp 19173 89
imp 19168 19174
imp 19175 89
imp 19176 89
all 19177
imp 19178 89
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
all 19186
imp 19187 89
imp 19167 19188
imp 19189 89
imp 19163 19190
imp 19191 89
imp 999 5477
imp 10324 19193
imp 6385 19194
imp 10300 19195
imp 19192 19196
all 19197
all 19198
all 19199
= 8182 1157
imp 19201 89
all 19202
imp 19203 89
imp 19204 1102
= 7977 1119
imp 19206 89
all 19207
imp 19208 89
= 12638 3845
imp 8227 18408
imp 19211 89
imp 19212 89
imp 19210 19213
imp 19214 89
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
imp 19209 19227
imp 19228 89
imp 19205 19229
imp 19230 89
imp 10408 1443
imp 6810 19232
imp 10384 19233
imp 19231 19234
all 19235
all 19236
all 19237
all 19238
spec 19003 844 19004
spec 19239 112 19240
spec 19200 435 19241
spec 19158 17 19242
spec 19124 973 19243
spec 19090 1 19244
mp 19057 19245 3258
mp 19032 19246 3258
mp 1796 19247 3258
mp 18188 19248 18636
mp 11789 19249 3258
refl 18677
law 19251
subst 19031 18677 17 19250 19252
subst 19030 17 18677 19253 18871
subst 18879 17 18674 19027 19254
subst 18686 18687 11876 18876 19255
* 1 2812
* 5 2403
* 1 19258
* 435 583
* 112 19260
* 5 19261
* 1 19262
* 5 11904
* 1 19264
* 1 9900
* 127 435
* 5 19267
* 1 19268
* 127 19260
* 5 19270
* 1 19271
* 5 8835
* 1 19273
+ 19272 19274
+ 19269 19275
+ 19266 19276
+ 19265 19277
+ 19263 19278
+ 19259 19279
+ 19257 19280
= 1 18685
+ 19263 19265
+ 19259 19283
+ 19257 19284
+ 19277 19285
* 17 19260
* 5 19287
* 583 590
* 435 19289
* 17 19290
* 5 19291
+ 19292 11885
+ 19288 19293
+ 11882 19294
* 17 8835
* 5 19296
* 127 19289
* 17 19298
* 5 19299
* 127 590
* 17 19301
* 5 19302
+ 19300 19303
+ 19297 19304
+ 10188 19305
+ 19295 19306
= 19307 1
+ 19265 19276
+ 19263 19309
+ 19259 19310
+ 19257 19311
+ 19266 19312
+ 19303 19294
+ 19300 19314
+ 19297 19315
+ 10188 19316
+ 11882 19317
= 19318 1
+ 19266 19311
+ 19257 19320
+ 11882 19316
+ 10188 19322
+ 10188 1
= 19323 19324
= 19322 1
+ 19266 19310
+ 19259 19327
+ 11882 19315
+ 19297 19329
+ 19297 1
= 19330 19331
= 19329 1
+ 19266 19309
+ 19263 19334
+ 11882 19314
+ 19300 19336
+ 19300 1
= 19337 19338
+ 19303 1
+ 11882 19340
+ 11882 1
+ 19303 19342
= 19341 19343
+ 11905 8
+ 5 11907
= 19345 19346
all 19347
spec 34 19266 3258
spec 19348 19265 19349
spec 19344 19276 19350
refl 19335
law 19352
subst 19339 19334 19278 19351 19353
+ 11882 19338
+ 19300 19342
= 19355 19356
spec 19348 19263 19349
spec 19357 19309 19358
subst 19333 19335 19279 19354 19359
refl 19328
law 19361
subst 19332 19327 19279 19360 19362
+ 11882 19331
+ 19297 19342
= 19364 19365
spec 19348 19259 19349
spec 19366 19310 19367
subst 19326 19328 19280 19363 19368
refl 19321
law 19370
subst 19325 19320 19280 19369 19371
+ 11882 19324
+ 10188 19342
= 19373 19374
spec 19348 19257 19349
spec 19375 19311 19376
subst 19319 19321 19281 19372 19377
+ 19276 19285
+ 19266 19379
+ 19294 19306
+ 11882 19381
= 19382 19342
= 19381 1
+ 19265 19275
+ 19263 19385
+ 19259 19386
+ 19257 19387
+ 19269 19388
+ 19303 19293
+ 19300 19390
+ 19297 19391
+ 10188 19392
+ 19288 19393
= 19394 1
+ 19269 19387
+ 19257 19396
+ 19288 19392
+ 10188 19398
= 19399 19324
= 19398 1
+ 19269 19386
+ 19259 19402
+ 19288 19391
+ 19297 19404
= 19405 19331
= 19404 1
+ 19269 19385
+ 19263 19408
+ 19288 19390
+ 19300 19410
= 19411 19338
+ 19288 19340
+ 19288 1
+ 19303 19414
= 19413 19415
* 112 19289
* 17 19417
+ 19418 8
+ 19418 1
+ 5 19420
= 19419 19421
all 19422
spec 34 19269 3258
spec 19423 19265 19424
spec 19416 19275 19425
refl 19409
law 19427
subst 19412 19408 19309 19426 19428
+ 19288 19338
+ 19300 19414
= 19430 19431
spec 19423 19263 19424
spec 19432 19385 19433
subst 19407 19409 19310 19429 19434
refl 19403
law 19436
subst 19406 19402 19310 19435 19437
+ 19288 19331
+ 19297 19414
= 19439 19440
spec 19423 19259 19424
spec 19441 19386 19442
subst 19401 19403 19311 19438 19443
refl 19397
law 19445
subst 19400 19396 19311 19444 19446
+ 19288 19324
+ 10188 19414
= 19448 19449
spec 19423 19257 19424
spec 19450 19387 19451
subst 19395 19397 19312 19447 19452
+ 19275 19285
+ 19269 19454
+ 19293 19306
+ 19288 19456
= 19457 19414
= 19456 1
+ 19265 19274
+ 19263 19460
+ 19259 19461
+ 19257 19462
+ 19272 19463
+ 19303 11885
+ 19300 19465
+ 19297 19466
+ 10188 19467
+ 19292 19468
= 19469 1
+ 19272 19462
+ 19257 19471
+ 19292 19467
+ 10188 19473
= 19474 19324
= 19473 1
+ 19272 19461
+ 19259 19477
+ 19292 19466
+ 19297 19479
= 19480 19331
= 19479 1
+ 19272 19460
+ 19263 19483
+ 19292 19465
+ 19300 19485
= 19486 19338
+ 19292 19340
+ 19292 1
+ 19303 19489
= 19488 19490
* 590 761
* 583 19492
* 112 19493
* 17 19494
+ 19495 8
+ 19495 1
+ 5 19497
= 19496 19498
all 19499
spec 34 19272 3258
spec 19500 19265 19501
spec 19491 19274 19502
refl 19484
law 19504
subst 19487 19483 19385 19503 19505
+ 19292 19338
+ 19300 19489
= 19507 19508
spec 19500 19263 19501
spec 19509 19460 19510
subst 19482 19484 19386 19506 19511
refl 19478
law 19513
subst 19481 19477 19386 19512 19514
+ 19292 19331
+ 19297 19489
= 19516 19517
spec 19500 19259 19501
spec 19518 19461 19519
subst 19476 19478 19387 19515 19520
refl 19472
law 19522
subst 19475 19471 19387 19521 19523
+ 19292 19324
+ 10188 19489
= 19525 19526
spec 19500 19257 19501
spec 19527 19462 19528
subst 19470 19472 19388 19524 19529
+ 19274 19285
+ 19272 19531
+ 11885 19306
+ 19292 19533
= 19534 19489
= 19533 1
+ 19274 19284
+ 19257 19537
+ 11885 19305
+ 10188 19539
= 19540 19324
= 19539 1
+ 19274 19283
+ 19259 19543
+ 11885 19304
+ 19297 19545
= 19546 19331
= 19545 1
+ 19274 19265
+ 19263 19549
+ 11885 19303
+ 19300 19551
= 19552 19338
+ 11885 1
+ 1 11885
= 19554 19555
spec 15 19274 3258
spec 19556 19265 19557
refl 19550
law 19559
subst 19553 19549 19460 19558 19560
+ 11885 19338
+ 19300 19554
= 19562 19563
* 112 11892
* 17 19565
+ 19566 8
+ 19566 1
+ 5 19568
= 19567 19569
all 19570
spec 34 19274 3258
spec 19571 19263 19572
spec 19564 19265 19573
subst 19548 19550 19461 19561 19574
refl 19544
law 19576
subst 19547 19543 19461 19575 19577
+ 11885 19331
+ 19297 19554
= 19579 19580
spec 19571 19259 19572
spec 19581 19283 19582
subst 19542 19544 19462 19578 19583
refl 19538
law 19585
subst 19541 19537 19462 19584 19586
+ 11885 19324
+ 10188 19554
= 19588 19589
spec 19571 19257 19572
spec 19590 19284 19591
subst 19536 19538 19463 19587 19592
refl 19532
law 19594
subst 19535 19531 19463 19593 19595
+ 19293 1
+ 19292 19554
= 19597 19598
+ 19495 5
+ 19600 1
= 19601 19496
all 19602
spec 23 19272 3258
spec 19603 19274 19604
spec 19599 19285 19605
subst 19459 19532 19464 19596 19606
subst 19459 19464 19388 19530 19607
refl 19455
law 19609
subst 19458 19454 19388 19608 19610
+ 19294 1
+ 19288 19597
= 19612 19613
+ 19418 5
+ 19615 1
= 19616 19419
all 19617
spec 23 19269 3258
spec 19618 19275 19619
spec 19614 19285 19620
subst 19384 19455 19389 19611 19621
subst 19384 19389 19312 19453 19622
refl 19380
law 19624
subst 19383 19379 19312 19623 19625
+ 19295 1
+ 11882 19612
= 19627 19628
+ 11905 5
+ 19630 1
= 19631 19345
all 19632
spec 23 19266 3258
spec 19633 19276 19634
spec 19629 19285 19635
subst 19308 19380 19313 19626 19636
subst 19308 19313 19281 19378 19637
+ 19277 18678
+ 19295 18684
= 19640 19627
= 18684 1
+ 19257 19265
* 8371 19643
+ 10188 19303
* 10743 19645
= 19646 1
+ 19259 19263
+ 19643 19648
+ 19297 19300
+ 19645 19650
= 19651 1
+ 19265 19648
+ 19257 19653
+ 19303 19650
+ 10188 19655
= 19656 19324
= 19655 1
+ 19265 19263
+ 19259 19659
+ 19303 19300
+ 19297 19661
= 19662 19331
+ 1 19303
= 19340 19664
spec 15 19265 3258
spec 19665 19263 19666
refl 19660
law 19668
subst 19663 19659 19283 19667 19669
+ 19303 19331
+ 19297 19340
= 19671 19672
* 435 761
* 112 19674
* 17 19675
+ 19676 8
+ 19676 1
+ 5 19678
= 19677 19679
all 19680
spec 34 19265 3258
spec 19681 19259 19682
spec 19673 19263 19683
subst 19658 19660 19284 19670 19684
refl 19654
law 19686
subst 19657 19653 19284 19685 19687
+ 19645 1
+ 10188 19340
= 19689 19690
* 17 2403
+ 19692 5
+ 19693 1
+ 19692 8
= 19694 19695
all 19696
spec 23 19257 3258
spec 19697 19265 19698
spec 19691 19648 19699
subst 19652 19654 19285 19688 19700
* 51 19643
* 435 19643
+ 19702 19703
* 51 19645
* 583 19645
+ 19705 19706
= 19707 1
+ 19643 19703
+ 19645 19706
= 19710 19689
= 19706 1
* 435 19257
* 435 19265
+ 19713 19714
* 583 10188
* 583 19303
+ 19716 19717
= 19718 1
+ 19259 19714
+ 19297 19717
= 19721 19331
= 19717 1
* 435 19264
* 1 19724
* 583 19302
* 5 19726
= 19727 59
= 19726 1
* 435 11904
* 5 19730
* 583 19301
* 17 19732
= 19733 70
= 19732 1
* 2403 583
* 8835 1
* 127 10878
= 19737 19738
* 5281 1
* 435 59
= 19740 19741
all 19742
spec 86 112 3258
spec 19743 435 19744
spec 19739 583 19745
* 10233 583
* 583 127
* 19748 590
= 19749 8614
spec 11933 112 11934
refl 19747
law 19752
subst 19750 10233 2403 19751 19753
= 1 19749
* 19748 1
* 583 5277
= 19756 19757
spec 11946 112 11947
spec 19758 583 19759
subst 19755 19747 19730 19760 19753
subst 19735 19747 19736 19754 19761
subst 19735 19736 19261 19746 19762
refl 19731
law 19764
subst 19734 19730 19261 19763 19765
* 2339 11904
spec 11957 11904 11958
* 5281 11904
* 8438 19301
* 1 19301
= 19770 19771
refl 19769
law 19773
subst 19772 5281 2339 11964 19774
= 1 19770
spec 11971 11904 11972
subst 19776 19769 19724 19777 19774
subst 19729 19769 19767 19775 19778
subst 19729 19767 19731 19768 19779
subst 19729 19731 19262 19766 19780
refl 19725
law 19782
subst 19728 19724 19262 19781 19783
* 5968 19264
* 2306 1
* 5 10878
= 19786 19787
spec 85 435 10800
spec 19788 19264 19789
* 5282 19264
* 10260 19302
* 1 19302
= 19792 19793
spec 11933 1 11934
refl 19791
law 19796
subst 19794 5282 5968 19795 19797
= 1 19792
spec 11946 1 11947
spec 10263 19264 19800
subst 19799 19791 19714 19801 19797
subst 19723 19791 19785 19798 19802
subst 19723 19785 19725 19790 19803
subst 19723 19725 19263 19784 19804
refl 19720
law 19806
subst 19722 19714 19263 19805 19807
+ 1 19717
= 19718 19809
= 19716 1
* 435 2812
* 1 19812
* 583 10187
* 5 19814
= 19815 59
= 19814 1
* 5 10233
* 17 19748
= 19819 70
refl 19818
law 19821
subst 19820 10233 2403 19751 19822
* 2339 112
spec 11957 112 11958
* 5281 112
* 8438 127
= 19827 5915
refl 19826
law 19829
subst 19828 5281 2339 11964 19830
= 1 19827
spec 11971 112 11972
subst 19832 19826 19812 19833 19830
subst 19817 19826 19824 19831 19834
subst 19817 19824 19818 19825 19835
subst 19817 19818 19258 19823 19836
refl 19813
law 19838
subst 19816 19812 19258 19837 19839
* 5968 2812
spec 19788 2812 19789
* 5282 2812
* 10260 10187
* 1 10187
= 19844 19845
refl 19843
law 19847
subst 19846 5282 5968 19795 19848
= 1 19844
spec 10263 2812 19800
subst 19850 19843 19713 19851 19848
subst 19811 19843 19841 19849 19852
subst 19811 19841 19813 19842 19853
subst 19811 19813 19259 19840 19854
refl 19715
law 19856
subst 19810 19713 19259 19855 19857
subst 19719 19720 19648 19808 19858
* 583 19324
+ 19716 10878
= 19860 19861
spec 12106 19257 12107
spec 19862 19265 19863
subst 19712 19715 19648 19859 19864
refl 19709
law 19866
subst 19711 19703 19648 19865 19867
+ 1 19706
= 19707 19869
= 19705 1
* 51 19257
* 51 19265
+ 19872 19873
* 51 10188
* 51 19303
+ 19875 19876
= 19877 1
+ 19257 19873
+ 10188 19876
= 19880 19324
spec 56 19265 3258
refl 19879
law 19883
subst 19881 19873 19265 19882 19884
+ 1 19876
= 19877 19886
spec 56 19257 3258
refl 19874
law 19889
subst 19887 19872 19257 19888 19890
subst 19878 19879 19643 19885 19891
* 51 19324
+ 19875 55
= 19893 19894
* 51 8
+ 233 55
= 19896 19897
all 19898
spec 74 51 3258
spec 19899 19257 19900
spec 19895 19265 19901
subst 19871 19874 19643 19892 19902
refl 19704
law 19904
subst 19870 19702 19643 19903 19905
subst 19708 19709 19649 19868 19906
spec 18856 19643 18857
subst 19647 19704 19649 19907 19908
subst 19647 19649 19285 19701 19909
* 8371 18677
* 10743 18683
= 19912 18854
= 18683 1
* 1 2306
+ 64 19915
* 19916 112
* 12144 127
= 19918 1
* 64 112
* 19915 112
+ 19920 19921
* 11911 127
+ 10191 19923
= 19924 1
+ 19257 19921
+ 10188 19923
= 19927 19324
= 19923 1
* 2306 112
* 1 19930
* 11910 127
* 5 19932
= 19933 59
= 19932 1
* 5 11929
* 590 127
* 17 19937
= 19938 70
spec 8615 112 8616
refl 19936
law 19941
subst 19939 11929 11904 19940 19942
spec 13723 112 13724
subst 19935 19936 19264 19943 19944
refl 19931
law 19946
subst 19934 19930 19264 19945 19947
* 11911 1
* 5 13721
= 19949 19950
spec 85 2306 10800
spec 19951 112 19952
subst 19929 19931 19265 19948 19953
refl 19926
law 19955
subst 19928 19921 19265 19954 19956
+ 1 19923
= 19924 19958
* 7363 1
* 5 70
= 19960 19961
spec 85 5 10800
spec 19962 112 19963
refl 19922
law 19965
subst 19959 19920 19257 19964 19966
subst 19925 19926 19643 19957 19967
* 12144 1
+ 19960 19949
= 19969 19970
+ 7373 5
* 19972 1
+ 10192 59
= 19973 19974
all 19975
spec 80 64 3258
spec 19976 19915 19977
spec 19971 112 19978
subst 19919 19922 19643 19968 19979
= 18683 5915
= 11877 1
+ 5 2306
* 19983 1
= 12216 1
+ 59 19786
= 12221 1
+ 64 19786
= 12225 7364
= 12220 1
* 5 9113
= 12229 1
* 64 583
spec 19962 583 19963
= 12234 8614
= 70 10777
spec 66 5 3258
spec 19996 1 19997
refl 2482
law 19999
subst 19995 59 64 19998 20000
= 1 12234
spec 10198 1 10199
spec 84 583 20003
subst 20002 2482 19991 20004 20000
subst 19992 2482 19993 20001 20005
subst 19992 19993 19915 19994 20006
= 12245 70
refl 19787
law 20009
subst 20008 10878 9113 10883 20010
spec 13723 1 13724
subst 19990 19787 19991 20011 20012
subst 19990 19991 19915 20007 20013
refl 19988
law 20015
subst 19989 19786 19915 20014 20016
+ 1 12220
= 12221 20018
refl 19986
law 20020
subst 20019 59 64 19998 20021
subst 19987 19988 19916 20017 20022
* 12215 1
+ 70 13721
= 20024 20025
spec 11615 2306 11616
spec 20026 1 20027
subst 19985 19986 19916 20023 20028
= 11877 64
= 11876 1
* 10743 5
= 12271 1
+ 233 10260
= 12274 1
+ 5 10260
= 12277 25
refl 20036
law 20038
subst 20037 10260 2306 13730 20039
+ 1 11984
= 12274 20041
spec 56 5 3258
refl 20034
law 20044
subst 20042 233 5 20043 20045
subst 20035 20036 19983 20040 20046
spec 10939 5 10946
subst 20033 20034 19983 20047 20048
= 11876 10777
refl 973
law 20051
subst 20050 844 10743 10765 20052
subst 20031 20032 19983 20049 20053
refl 18676
law 20055
subst 20030 973 19983 20054 20056
subst 19982 19984 19916 20029 20057
subst 19981 18676 19916 20058 19252
subst 19914 19917 19643 19980 20059
refl 19911
law 20061
subst 19913 18677 19643 20060 20062
* 1 18683
= 18684 20064
refl 18678
law 20066
subst 20065 634 8371 8395 20067
subst 19642 19911 19644 20063 20068
subst 19642 19644 19285 19910 20069
refl 19639
law 20071
subst 19641 18678 19285 20070 20072
+ 1 18684
= 18685 20074
= 18682 1
+ 19266 19269
* 10743 20077
+ 11882 19288
* 10838 20079
= 20080 1
+ 20077 19275
+ 20079 1
+ 11882 19414
= 20083 20084
spec 19633 19269 19634
spec 20085 19275 20086
* 51 20077
* 583 20077
+ 20088 20089
* 51 20079
* 590 20079
+ 20091 20092
= 20093 1
+ 20077 20089
+ 20079 20092
= 20096 20083
= 20092 1
+ 19274 19272
spec 19556 19272 19557
* 583 19266
* 583 19269
+ 20101 20102
* 590 11882
* 590 19288
+ 20104 20105
= 20106 1
+ 19274 20102
+ 11885 20105
= 20109 19554
= 20105 1
* 583 19268
* 1 20112
* 590 19287
* 5 20114
= 20115 59
= 20114 1
* 583 19267
* 5 20118
* 590 19260
* 17 20120
= 20121 70
= 20120 1
* 583 435
* 127 20124
* 590 583
* 435 20126
= 20127 5282
spec 8615 435 8616
refl 20125
law 20130
subst 20128 20124 19260 20129 20131
* 8835 435
* 11883 1
* 435 8613
= 20134 20135
spec 10264 583 10265
spec 20136 435 20137
* 19748 435
* 12166 583
= 20140 9113
spec 8615 127 8616
refl 20139
law 20143
subst 20141 19748 8835 20142 20144
= 1 20140
* 12166 1
* 590 5282
= 20147 20148
spec 13710 127 13711
spec 20149 435 20150
subst 20146 20139 20118 20151 20144
subst 20123 20139 20133 20145 20152
subst 20123 20133 20125 20138 20153
subst 20123 20125 19270 20132 20154
refl 20119
law 20156
subst 20122 20118 19270 20155 20157
* 2306 19267
spec 13723 19267 13724
* 10260 19267
* 11984 19260
* 1 19260
= 20162 20163
refl 20161
law 20165
subst 20164 10260 2306 13730 20166
= 1 20162
spec 13737 19267 13738
subst 20168 20161 20112 20169 20166
subst 20117 20161 20159 20167 20170
subst 20117 20159 20119 20160 20171
subst 20117 20119 19271 20158 20172
refl 20113
law 20174
subst 20116 20112 19271 20173 20175
* 9113 19268
* 2370 1
* 5 8613
= 20178 20179
spec 85 583 10800
spec 20180 19268 20181
* 10878 19268
* 10880 19287
* 1 19287
= 20184 20185
refl 20183
law 20187
subst 20186 10878 9113 10883 20188
= 1 20184
spec 13710 1 13711
spec 11945 19268 20191
subst 20190 20183 20102 20192 20188
subst 20111 20183 20177 20189 20193
subst 20111 20177 20113 20182 20194
subst 20111 20113 19272 20176 20195
refl 20108
law 20197
subst 20110 20102 19272 20196 20198
+ 1 20105
= 20106 20200
= 20104 1
* 583 9900
* 1 20203
* 590 9904
* 5 20205
= 20206 59
= 20205 1
* 5 19748
= 12167 70
refl 20209
law 20211
subst 20210 19748 8835 20142 20212
* 2306 127
spec 13723 127 13724
* 10260 127
* 11984 435
= 20217 5968
refl 20216
law 20219
subst 20218 10260 2306 13730 20220
= 1 20217
spec 13737 127 13738
subst 20222 20216 20203 20223 20220
subst 20208 20216 20214 20221 20224
subst 20208 20214 20209 20215 20225
subst 20208 20209 19273 20213 20226
refl 20204
law 20228
subst 20207 20203 19273 20227 20229
* 9113 9900
spec 20180 9900 20181
* 10878 9900
* 10880 9904
* 1 9904
= 20234 20235
refl 20233
law 20237
subst 20236 10878 9113 10883 20238
= 1 20234
spec 11945 9900 20191
subst 20240 20233 20101 20241 20238
subst 20202 20233 20231 20239 20242
subst 20202 20231 20204 20232 20243
subst 20202 20204 19274 20230 20244
refl 20103
law 20246
subst 20201 20101 19274 20245 20247
subst 20107 20108 20099 20199 20248
* 590 19342
+ 20104 8613
= 20250 20251
* 761 8
+ 8445 11989
= 20253 20254
all 20255
spec 74 583 3258
spec 20256 19266 20257
spec 20252 19269 20258
subst 20098 20103 20099 20249 20259
subst 20098 20099 19275 20100 20260
refl 20095
law 20262
subst 20097 20089 19275 20261 20263
+ 1 20092
= 20093 20265
= 20091 1
* 51 19266
* 51 19269
+ 20268 20269
* 51 11882
* 51 19288
+ 20271 20272
= 20273 1
+ 19266 20269
+ 11882 20272
= 20276 19342
spec 56 19269 3258
refl 20275
law 20279
subst 20277 20269 19269 20278 20280
+ 1 20272
= 20273 20282
spec 56 19266 3258
refl 20270
law 20285
subst 20283 20268 19266 20284 20286
subst 20274 20275 20077 20281 20287
* 51 19342
+ 20271 55
= 20289 20290
spec 19899 19266 19900
spec 20291 19269 20292
subst 20267 20270 20077 20288 20293
refl 20090
law 20295
subst 20266 20088 20077 20294 20296
subst 20094 20095 20082 20264 20297
spec 10939 20077 10946
subst 20081 20090 20082 20298 20299
subst 20081 20082 19277 20087 20300
* 10743 18674
* 10838 18681
= 20303 10937
= 18681 1
* 1 2339
+ 64 20306
* 20307 127
+ 7363 13510
* 20309 435
= 20310 1
* 64 127
* 20306 127
+ 20312 20313
* 13510 435
+ 12149 20315
= 20316 1
+ 19266 20313
+ 11882 20315
= 20319 19342
= 20315 1
* 2339 127
* 1 20322
* 8611 435
* 5 20324
= 20325 59
= 20324 1
* 5 9902
* 17 20124
= 20329 70
spec 11933 127 11934
refl 20328
law 20332
subst 20330 9902 19267 20331 20333
spec 11957 127 11958
subst 20327 20328 19268 20334 20335
refl 20323
law 20337
subst 20326 20322 19268 20336 20338
* 13510 1
* 5 10869
= 20340 20341
spec 85 2339 10800
spec 20342 127 20343
subst 20321 20323 19269 20339 20344
refl 20318
law 20346
subst 20320 20313 19269 20345 20347
+ 1 20315
= 20316 20349
spec 19962 127 19963
refl 20314
law 20352
subst 20350 20312 19266 20351 20353
subst 20317 20318 20077 20348 20354
* 20309 1
+ 19960 20340
= 20356 20357
spec 19976 20306 19977
spec 20358 127 20359
subst 20311 20314 20077 20355 20360
= 18681 5968
= 18680 1
+ 1 5968
* 5 20364
* 17 19983
= 20366 1
* 5 5968
+ 59 20368
* 17 2306
+ 69 20370
= 20371 1
+ 64 20368
+ 7363 20370
= 20374 7364
= 20370 1
* 64 435
spec 19962 435 19963
= 11867 9113
refl 1539
law 20380
subst 20379 59 64 19998 20381
= 1 11867
spec 84 435 20003
subst 20383 1539 20368 20384 20381
subst 20376 1539 20377 20382 20385
subst 20376 20377 20306 20378 20386
refl 20373
law 20388
subst 20375 20368 20306 20387 20389
+ 1 20370
= 20371 20391
refl 20369
law 20393
subst 20392 59 64 19998 20394
subst 20372 20373 20307 20390 20395
spec 11600 1 11601
spec 72 5968 20397
subst 20367 20369 20307 20396 20398
= 18680 70
= 973 1
* 8371 1
= 20032 1
+ 55 5282
= 20034 1
+ 1 5282
= 20036 8
refl 20406
law 20408
subst 20407 5282 5968 19795 20409
+ 1 10260
= 20034 20411
spec 56 1 3258
refl 20404
law 20414
subst 20412 55 1 20413 20415
subst 20405 20406 20364 20410 20416
spec 18856 1 18857
subst 20403 20404 20364 20417 20418
= 973 64
refl 18135
law 20421
subst 20420 634 8371 8395 20422
subst 20401 20402 20364 20419 20423
refl 18673
law 20425
subst 20400 18135 20364 20424 20426
subst 20363 20365 20307 20399 20427
subst 20362 18673 20307 20428 19026
subst 20305 20308 20077 20361 20429
refl 20302
law 20431
subst 20304 18674 20077 20430 20432
* 1 18681
= 18682 20434
refl 18675
law 20436
subst 20435 844 10743 10765 20437
subst 20076 20302 20078 20433 20438
subst 20076 20078 19277 20301 20439
refl 18679
law 20441
subst 20075 18675 19277 20440 20442
subst 18686 19639 19286 20073 20443
subst 18686 19286 19281 19638 20444
subst 19282 18679 19281 20445 20442
* 5 19260
* 1 20447
+ 20448 19915
+ 20306 20449
+ 64 20450
+ 112 127
* 20451 20452
* 17 19289
* 5 20454
+ 20455 11911
+ 13510 20456
+ 7363 20457
+ 127 435
* 20458 20459
= 20460 1
+ 19257 19266
+ 20462 19311
+ 10188 11882
+ 20464 19316
= 20465 1
+ 20464 1
= 20467 19374
spec 19697 19266 19698
spec 20468 19311 20469
subst 20466 19321 19281 19372 20470
* 64 20452
* 20450 20452
+ 20472 20473
* 7363 20459
* 20457 20459
+ 20475 20476
= 20477 1
+ 20462 20473
+ 20464 20476
= 20480 20467
= 20476 1
+ 19259 19269
+ 20483 19386
+ 19297 19288
+ 20485 19391
= 20486 1
+ 20485 1
= 20488 19440
* 112 11883
* 17 20490
+ 20491 5
+ 20492 1
+ 20491 8
= 20493 20494
all 20495
spec 23 19259 3258
spec 20496 19269 20497
spec 20489 19386 20498
subst 20487 19403 19311 19438 20499
* 20306 20452
* 20449 20452
+ 20501 20502
* 13510 20459
* 20456 20459
+ 20504 20505
= 20506 1
+ 20483 20502
+ 20485 20505
= 20509 20488
= 20505 1
+ 19263 19272
+ 20512 19460
+ 19300 19292
+ 20514 19465
= 20515 1
+ 20514 1
= 20517 19508
* 435 19492
* 112 20519
* 17 20520
+ 20521 5
+ 20522 1
+ 20521 8
= 20523 20524
all 20525
spec 23 19263 3258
spec 20526 19272 20527
spec 20518 19460 20528
subst 20516 19484 19386 19506 20529
* 20448 20452
* 19915 20452
+ 20531 20532
* 20455 20459
* 11911 20459
+ 20534 20535
= 20536 1
+ 20512 20532
+ 20514 20535
= 20539 20517
= 20535 1
* 19915 127
+ 19921 20542
+ 19923 12150
= 20544 1
+ 19265 20542
+ 19303 12150
= 20547 19340
= 12150 1
* 1 20214
= 12161 59
= 12160 1
subst 20552 20209 19273 20213 20215
refl 20550
law 20554
subst 20551 20214 19273 20553 20555
spec 19951 127 19952
subst 20549 20550 19274 20556 20557
refl 20546
law 20559
subst 20548 20542 19274 20558 20560
+ 1 12150
= 20544 20562
refl 20543
law 20564
subst 20563 19921 19265 19954 20565
subst 20545 20546 19460 20561 20566
* 11911 128
+ 19923 19949
= 20568 20569
* 11913 8
* 11913 5
+ 20572 12184
= 20571 20573
all 20574
spec 74 19915 3258
spec 20575 112 20576
spec 20570 127 20577
subst 20541 20543 19460 20567 20578
refl 20538
law 20580
subst 20540 20532 19460 20579 20581
+ 1 20535
= 20536 20583
= 20534 1
* 20448 112
* 20448 127
+ 20586 20587
* 20455 127
* 20455 435
+ 20589 20590
= 20591 1
+ 19263 20587
+ 19300 20590
= 20594 19338
= 20590 1
* 20447 127
* 1 20597
* 20454 435
* 5 20599
= 20600 59
= 20599 1
* 19260 127
* 5 20603
* 19289 435
* 17 20605
= 20606 70
= 20605 1
* 435 8835
* 583 11883
= 20610 1
* 19267 583
* 19260 1
* 435 10878
= 20613 20614
spec 10264 435 10265
spec 20615 583 20616
* 9902 583
* 20124 590
= 20619 8614
refl 20618
law 20621
subst 20620 9902 19267 20331 20622
= 1 20619
* 20124 1
* 583 5282
= 20625 20626
spec 11946 127 11947
spec 20627 583 20628
subst 20624 20618 20609 20629 20622
subst 20611 20618 20612 20623 20630
subst 20611 20612 19270 20617 20631
* 435 19748
* 583 12166
= 20634 10878
refl 20633
law 20636
subst 20635 19748 8835 20142 20637
* 19289 1
* 583 8613
= 20639 20640
spec 11946 583 11947
spec 20641 127 20642
subst 20608 20633 20609 20638 20643
subst 20608 20609 19270 20632 20644
refl 20604
law 20646
subst 20607 20603 19270 20645 20647
* 20454 1
* 17 20639
= 20649 20650
spec 10198 19260 10199
spec 20651 127 20652
subst 20602 20604 19271 20648 20653
refl 20598
law 20655
subst 20601 20597 19271 20654 20656
* 20455 1
* 5 20649
= 20658 20659
spec 85 20447 10800
spec 20660 127 20661
subst 20596 20598 19272 20657 20662
refl 20593
law 20664
subst 20595 20587 19272 20663 20665
+ 1 20590
= 20591 20667
= 20589 1
* 20447 112
* 1 20670
* 20454 127
* 5 20672
= 20673 59
= 20672 1
* 19260 112
* 5 20676
* 19289 127
* 17 20678
= 20679 70
= 20678 1
* 435 11929
* 583 19937
= 20683 10878
refl 20682
law 20685
subst 20684 11929 11904 19940 20686
spec 20641 112 20642
subst 20681 20682 19730 20687 20688
subst 20681 19730 19261 19763 20689
refl 20677
law 20691
subst 20680 20676 19261 20690 20692
spec 20651 112 20652
subst 20675 20677 19262 20693 20694
refl 20671
law 20696
subst 20674 20670 19262 20695 20697
spec 20660 112 20661
subst 20669 20671 19263 20698 20699
refl 20588
law 20701
subst 20668 20586 19263 20700 20702
subst 20592 20593 20512 20666 20703
* 20455 128
+ 20589 20658
= 20705 20706
* 112 19492
* 17 20708
* 20709 8
* 20709 5
* 20709 1
+ 20711 20712
= 20710 20713
all 20714
spec 74 20448 3258
spec 20715 112 20716
spec 20707 127 20717
subst 20585 20588 20512 20704 20718
refl 20533
law 20720
subst 20584 20531 20512 20719 20721
subst 20537 20538 20513 20582 20722
* 20456 1
+ 20658 19949
= 20724 20725
+ 20709 5
* 20727 1
+ 20712 59
= 20728 20729
all 20730
spec 80 20448 3258
spec 20731 19915 20732
spec 20726 20452 20733
subst 20511 20533 20513 20723 20734
subst 20511 20513 19386 20530 20735
refl 20508
law 20737
subst 20510 20502 19386 20736 20738
+ 1 20505
= 20506 20740
= 20504 1
* 20306 112
+ 20743 20313
* 13510 127
+ 20745 20315
= 20746 1
+ 19259 20313
+ 19297 20315
= 20749 19331
refl 20748
law 20751
subst 20750 20313 19269 20345 20752
= 20746 20349
= 20745 1
* 1 19824
* 8611 127
* 5 20757
= 20758 59
= 20757 1
subst 20760 19818 19258 19823 19825
refl 20756
law 20762
subst 20759 19824 19258 20761 20763
spec 20342 112 20343
subst 20755 20756 19259 20764 20765
refl 20744
law 20767
subst 20754 20743 19259 20766 20768
subst 20747 20748 20483 20753 20769
* 13510 128
+ 20745 20340
= 20771 20772
* 13517 8
* 13517 5
* 13517 1
+ 20775 20776
= 20774 20777
all 20778
spec 74 20306 3258
spec 20779 112 20780
spec 20773 127 20781
subst 20742 20744 20483 20770 20782
refl 20503
law 20784
subst 20741 20501 20483 20783 20785
subst 20507 20508 20484 20739 20786
* 20457 1
+ 20340 20724
= 20788 20789
+ 13517 5
* 20791 1
+ 20776 59
= 20792 20793
all 20794
spec 80 20306 3258
spec 20795 20449 20796
spec 20790 20452 20797
subst 20482 20503 20484 20787 20798
subst 20482 20484 19311 20500 20799
refl 20479
law 20801
subst 20481 20473 19311 20800 20802
+ 1 20476
= 20477 20804
= 20475 1
+ 19920 20312
+ 10191 12149
= 20808 1
+ 19257 20312
+ 10188 12149
= 20811 19324
refl 20810
law 20813
subst 20812 20312 19266 20351 20814
+ 1 12149
= 20808 20816
refl 20807
law 20818
subst 20817 19920 19257 19964 20819
subst 20809 20810 20462 20815 20820
* 7363 128
+ 10191 19960
= 20822 20823
* 7373 8
* 7373 5
+ 20826 10192
= 20825 20827
all 20828
spec 74 64 3258
spec 20829 112 20830
spec 20824 127 20831
subst 20806 20807 20462 20821 20832
refl 20474
law 20834
subst 20805 20472 20462 20833 20835
subst 20478 20479 20463 20803 20836
* 20458 1
+ 19960 20788
= 20838 20839
spec 19976 20450 19977
spec 20840 20452 20841
subst 20461 20474 20463 20837 20842
subst 20461 20463 19281 20471 20843
* 20451 892
* 20458 1686
= 20846 20838
= 2162 13012
spec 15 127 3258
spec 20848 112 20849
refl 20845
law 20851
subst 20847 892 20452 20850 20852
* 1 1686
= 18671 20854
= 18670 1
* 19983 20364
* 12215 19983
= 20858 1
+ 20307 20449
+ 20309 1
+ 13510 1
+ 7363 20862
= 20861 20863
+ 19972 1
+ 7373 8
= 20865 20866
all 20867
spec 23 64 3258
spec 20868 20306 20869
spec 20864 20449 20870
* 2306 20364
+ 20365 20872
* 11910 19983
+ 20366 20874
= 20875 1
+ 20307 20872
+ 20309 20874
= 20878 20861
= 20874 1
+ 19915 20448
+ 11911 1
+ 1 11911
= 20882 20883
spec 15 19915 3258
spec 20884 20448 20885
* 2306 5968
+ 19786 20887
* 11910 2306
+ 12220 20889
= 20890 1
+ 19915 20887
+ 11911 20889
= 20893 20882
= 20889 1
* 5 20163
* 5 19289
* 17 20897
= 20898 1
* 64 19260
spec 19962 19260 19963
* 59 19260
* 69 19289
* 1 19289
= 20903 20904
refl 20902
law 20906
subst 20905 59 64 19998 20907
= 1 20903
spec 84 19260 20003
subst 20909 20902 20896 20910 20907
subst 20899 20902 20900 20908 20911
subst 20899 20900 20448 20901 20912
* 583 5968
* 5 20914
* 590 2306
* 17 20916
= 20917 70
= 20916 1
* 1 20124
* 5 20126
= 20921 59
refl 20920
law 20923
subst 20922 20124 19260 20129 20924
* 9113 435
spec 20180 435 20181
* 10878 435
* 10880 583
= 20929 9113
refl 20928
law 20931
subst 20930 10878 9113 10883 20932
= 1 20929
spec 11945 435 20191
subst 20934 20928 20914 20935 20932
subst 20919 20928 20926 20933 20936
subst 20919 20926 20920 20927 20937
subst 20919 20920 20163 20925 20938
refl 20915
law 20940
subst 20918 20914 20163 20939 20941
spec 13723 5968 13724
subst 20895 20915 20896 20942 20943
subst 20895 20896 20448 20913 20944
refl 20892
law 20946
subst 20894 20887 20448 20945 20947
+ 1 20889
= 20890 20949
refl 20888
law 20951
subst 20950 19786 19915 20014 20952
subst 20891 20892 20881 20948 20953
* 11910 8
+ 12220 13721
= 20955 20956
* 8994 8
* 8994 5
+ 20959 12175
= 20958 20960
all 20961
spec 74 2306 3258
spec 20962 1 20963
spec 20957 5968 20964
subst 20880 20888 20881 20954 20965
subst 20880 20881 20449 20886 20966
refl 20877
law 20968
subst 20879 20872 20449 20967 20969
+ 1 20874
= 20875 20971
refl 20873
law 20973
subst 20972 20365 20307 20399 20974
subst 20876 20877 20860 20970 20975
spec 20026 20364 20027
subst 20859 20873 20860 20976 20977
subst 20859 20860 20451 20871 20978
* 19983 18135
* 12215 973
= 20981 20024
refl 20980
law 20983
subst 20982 18135 20364 20424 20984
* 1 973
= 18670 20986
refl 18136
law 20988
subst 20987 973 19983 20054 20989
subst 20856 20980 20857 20985 20990
subst 20856 20857 20451 20979 20991
refl 18137
law 20993
subst 20855 18136 20451 20992 20994
subst 18672 20845 20453 20853 20995
subst 18672 20453 19281 20844 20996
subst 18672 19281 18679 20446 20997
subst 18672 18679 11876 19256 20998
mp 18138 18669 20999
mp 18134 3258 21000
intro 21001
gen 21002
mp 11791 11792 21003
intro 21004
dne 21005
mp 18102 3258 21006
intro 21007
gen 21008
mp 11791 11792 21009
intro 21010
dne 21011
mp 18069 3258 21012
intro 21013
gen 21014
mp 11791 11792 21015
intro 21016
dne 21017
intro 21018
intro 21019
intro 21020
gen 21021
gen 21022
gen 21023
gen 21024
gen 21025
mp 1724 18044 21026
intro 21027
mp 1211 3258 3258
intro 21029
intro 21030
mp 1213 3258 21031
intro 21032
dne 21033
spec 1106 112 3258
mp 1034 21035 3258
intro 21036
mp 1108 21034 21037
= 17690 112
= 17691 127
* 9887 590
= 21041 435
* 9902 761
= 21043 583
* 20124 794
= 21045 1
= 1 590
= 6764 1122
imp 21048 89
all 21049
imp 21050 89
+ 1127 794
= 17 21052
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
imp 21051 21057
imp 21058 89
imp 21059 89
imp 1118 21060
imp 21061 89
imp 21062 89
imp 247 21063
imp 21064 89
imp 21065 89
all 21066
imp 21067 89
imp 21068 89
all 21069
imp 21070 89
= 6873 6360
imp 21072 89
all 21073
imp 21074 89
+ 6365 894
= 17 21076
imp 21077 89
all 21078
imp 21079 89
imp 21080 89
imp 21075 21081
imp 21082 89
imp 21083 89
imp 6358 21084
imp 21085 89
imp 21086 89
imp 247 21087
imp 21088 89
imp 21089 89
all 21090
imp 21091 89
imp 21092 89
all 21093
imp 21094 89
= 736 6360
imp 21096 89
all 21097
imp 21098 89
+ 6365 112
= 17 21100
imp 21101 89
all 21102
imp 21103 89
imp 21104 89
imp 21099 21105
imp 21106 89
imp 21107 89
imp 6358 21108
imp 21109 89
imp 21110 89
imp 247 21111
imp 21112 89
imp 21113 89
all 21114
imp 21115 89
imp 21116 89
all 21117
imp 21118 89
imp 21119 14874
imp 21095 21120
= 736 6785
imp 21122 89
all 21123
imp 21124 89
+ 6790 112
= 17 21126
imp 21127 89
all 21128
imp 21129 89
imp 21130 89
imp 21125 21131
imp 21132 89
imp 21133 89
imp 6783 21134
imp 21135 89
imp 21136 89
imp 247 21137
imp 21138 89
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
imp 21145 104
imp 7696 21146
all 21147
spec 1441 894 3258
spec 21148 583 21149
spec 21121 17 21150
mp 21071 21151 3258
mp 1147 21152 3258
refl 583
law 21154
subst 21047 583 17 21153 21155
* 5968 794
= 21157 112
= 6341 1159
imp 21159 89
all 21160
imp 21161 89
+ 1164 761
= 17 21163
imp 21164 89
all 21165
imp 21166 89
imp 21167 89
imp 21162 21168
imp 21169 89
imp 21170 89
imp 1155 21171
imp 21172 89
imp 21173 89
imp 247 21174
imp 21175 89
imp 21176 89
all 21177
imp 21178 89
imp 21179 89
all 21180
imp 21181 89
imp 1118 5167
imp 21183 89
imp 21184 89
imp 247 21185
imp 21186 89
imp 21187 89
all 21188
imp 21189 89
imp 21190 89
all 21191
imp 21192 89
imp 21193 9889
imp 21071 21194
imp 21119 104
imp 6834 21196
all 21197
spec 1441 794 3258
spec 21198 435 21199
spec 21195 5 21200
mp 21182 21201 3258
mp 1184 21202 3258
subst 4023 435 5 21203 4914
* 70 794
= 21205 112
= 1097 1513
imp 21207 89
all 21208
imp 21209 89
+ 1518 590
= 17 21211
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
imp 21210 21216
imp 21217 89
imp 21218 89
imp 1510 21219
imp 21220 89
imp 21221 89
imp 247 21222
imp 21223 89
imp 21224 89
all 21225
imp 21226 89
imp 21227 89
all 21228
imp 21229 89
= 6341 1478
imp 21231 89
all 21232
imp 21233 89
+ 1483 761
= 17 21235
imp 21236 89
all 21237
imp 21238 89
imp 21239 89
imp 21234 21240
imp 21241 89
imp 21242 89
imp 1475 21243
imp 21244 89
imp 21245 89
imp 247 21246
imp 21247 89
imp 21248 89
all 21249
imp 21250 89
imp 21251 89
all 21252
imp 21253 89
imp 13098 7404
imp 21254 21255
imp 13055 104
imp 1184 21257
all 21258
spec 1441 590 3258
spec 21259 127 21260
spec 21256 1 21261
mp 21230 21262 3258
= 633 2863
imp 21264 89
all 21265
imp 21266 89
+ 2868 127
= 17 21268
imp 21269 89
all 21270
imp 21271 89
imp 21272 89
imp 21267 21273
imp 21274 89
imp 21275 89
imp 11142 21276
imp 21277 89
imp 21278 89
imp 247 21279
imp 21280 89
imp 21281 89
all 21282
imp 21283 89
imp 21284 89
all 21285
imp 21286 89
+ 794 590
= 1109 21288
= 3296 12113
= 127 761
imp 21290 21291
= 13012 13
= 435 5
imp 21293 21294
all 21295
spec 46 112 3258
spec 21296 590 21297
spec 21292 794 21298
+ 894 127
= 21300 1
+ 894 761
= 1 21302
refl 21288
law 21304
subst 21303 21288 894 3258 21305
subst 21301 894 21288 21306 3258
mp 21289 21299 21307
subst 21287 112 590 21308 3258
mp 11179 21263 21309
subst 4923 127 1 21310 4925
subst 21206 1 127 21311 3258
subst 21158 5 435 21204 21312
subst 21046 17 583 21156 21313
intro 21314
mp 1186 3258 3258
intro 21316
intro 21317
mp 1188 3258 21318
intro 21319
dne 21320
mp 1186 21315 21321
intro 21322
mp 999 3258 3258
intro 21324
intro 21325
mp 1188 3258 21326
intro 21327
dne 21328
mp 999 21323 21329
intro 21330
mp 1189 3258 3258
intro 21332
intro 21333
mp 1191 3258 21334
intro 21335
dne 21336
mp 1189 21331 21337
intro 21338
mp 1184 3258 3258
intro 21340
intro 21341
mp 1191 3258 21342
intro 21343
dne 21344
mp 1184 21339 21345
intro 21346
mp 1192 3258 3258
intro 21348
intro 21349
mp 1194 3258 21350
intro 21351
dne 21352
mp 1192 21347 21353
intro 21354
mp 1147 3258 3258
intro 21356
intro 21357
mp 1194 3258 21358
intro 21359
dne 21360
mp 1147 21355 21361
intro 21362
mp 1195 3258 3258
intro 21364
intro 21365
mp 1197 3258 21366
intro 21367
dne 21368
mp 1195 21363 21369
intro 21370
mp 1110 3258 3258
intro 21372
intro 21373
mp 1197 3258 21374
intro 21375
dne 21376
mp 1110 21371 21377
intro 21378
mp 1198 21379 3258
mp 21044 3258 21380
intro 21381
gen 21382
mp 1200 3258 21383
intro 21384
dne 21385
mp 21042 3258 21386
intro 21387
gen 21388
mp 1203 3258 21389
intro 21390
dne 21391
mp 21040 3258 21392
intro 21393
gen 21394
mp 1206 3258 21395
intro 21396
dne 21397
mp 21039 3258 21398
intro 21399
gen 21400
mp 1209 21038 21401
intro 21402
dne 21403
intro 21404
intro 21405
intro 21406
intro 21407
intro 21408
gen 21409
gen 21410
gen 21411
gen 21412
gen 21413
gen 21414
gen 21415
mp 1454 21028 21416
intro 21417
imp 17967 9048
imp 21419 89
imp 21420 89
imp 247 21421
imp 21422 89
imp 21423 89
all 21424
imp 21425 89
imp 21426 89
all 21427
imp 21428 89
imp 17978 104
imp 21429 21430
all 21431
all 21432
imp 1441 21433
all 21434
imp 1341 104
imp 1282 21436
all 21437
all 21438
ind 1441
spec 1343 5 3258
mp 1282 21441 3258
subst 7187 51 1 17959 21442
intro 21443
intro 21444
gen 21445
gen 21446
mp 21439 21440 21447
= 17 374
imp 21449 89
imp 999 21450
imp 21451 89
imp 21452 89
all 21453
imp 3403 286
all 21455
all 21456
imp 21457 3422
imp 21458 89
imp 21459 89
imp 247 21460
imp 21461 89
imp 21462 89
all 21463
imp 21464 89
imp 21465 89
all 21466
imp 21467 89
= 5 642
imp 21469 89
imp 9776 21470
imp 21471 89
imp 21472 89
all 21473
imp 21474 89
imp 21468 21475
spec 1412 17 3258
spec 21476 5 21477
mp 21429 21478 3258
= 17 642
imp 21480 89
imp 9776 21481
imp 21482 89
imp 21483 89
all 21484
imp 21457 8877
imp 21486 89
imp 21487 89
imp 247 21488
imp 21489 89
imp 21490 89
all 21491
imp 21492 89
imp 21493 89
all 21494
imp 21495 89
imp 7111 3736
imp 21497 89
imp 21498 89
imp 247 21499
imp 21500 89
imp 21501 89
all 21502
imp 21503 89
imp 21504 89
all 21505
imp 21506 89
= 5 18135
imp 21508 89
imp 11789 21509
imp 21510 89
imp 21511 89
all 21512
imp 21513 89
imp 21507 21514
spec 1412 112 3258
spec 21515 5 21516
mp 21496 21517 3258
= 9263 1
mp 21480 3258 3258
intro 21520
intro 21521
mp 21482 3258 21522
intro 21523
dne 21524
subst 5337 17 642 21525 5727
= 9263 18135
imp 11789 7187
imp 930 21528
imp 12544 104
imp 1820 21530
all 21531
spec 21532 5 3258
spec 21529 1 21533
= 112 639
imp 21535 89
imp 965 21536
mp 965 3258 3258
intro 21538
intro 21539
mp 21537 3258 21540
intro 21541
dne 21542
mp 965 21534 21543
mp 9776 3258 3258
intro 21545
intro 21546
mp 21482 3258 21547
intro 21548
dne 21549
mp 9776 21544 21550
refl 639
law 21552
subst 21527 5 1 21551 21553
subst 21519 642 17 21526 21554
mp 21535 3258 3258
intro 21556
intro 21557
mp 21537 3258 21558
intro 21559
dne 21560
subst 8610 639 17 21555 21561
mp 9166 3258 21562
intro 21563
gen 21564
mp 21485 21518 21565
intro 21566
dne 21567
mp 37 3258 21568
intro 21569
gen 21570
mp 21454 21479 21571
intro 21572
dne 21573
intro 21574
intro 21575
gen 21576
gen 21577
intro 21578
gen 21579
mp 21435 21448 21580
mp 1442 21418 21581
intro 21582
imp 21454 89
= 112 642
imp 21585 89
imp 9776 21586
imp 21587 89
imp 21588 89
all 21589
imp 21590 89
= 127 18135
imp 21592 89
imp 11789 21593
imp 21594 89
imp 21595 89
all 21596
imp 21597 89
spec 21596 1 3258
= 583 278
imp 21600 89
all 21601
imp 21602 89
imp 21603 89
imp 276 21604
imp 21605 89
imp 9315 21606
imp 969 21607
all 21608
all 21609
imp 21610 9339
imp 21611 89
imp 21612 89
imp 9308 21613
imp 21614 89
imp 21615 89
all 21616
imp 21617 89
spec 9774 17 3258
= 269 9365
imp 21620 89
all 21621
imp 21622 89
+ 9370 267
= 435 21624
imp 21625 89
all 21626
imp 21627 89
imp 21628 89
imp 21623 21629
imp 21630 89
imp 818 21631
imp 1372 21632
all 21633
all 21634
imp 21635 9278
imp 21636 89
imp 21637 89
imp 9363 21638
imp 21639 89
spec 21616 5 3258
+ 2863 1
= 21642 9404
imp 21643 89
all 21644
imp 21645 89
+ 9409 2471
= 583 21647
imp 21648 89
all 21649
imp 21650 89
imp 21651 89
imp 21646 21652
imp 21653 89
imp 9402 21654
imp 3916 21655
= 269 9421
imp 21657 89
all 21658
imp 21659 89
+ 9426 267
= 590 21661
imp 21662 89
all 21663
imp 21664 89
imp 21665 89
imp 21660 21666
imp 21667 89
imp 599 21668
imp 3717 21669
all 21670
spec 21671 5 3258
spec 21656 1 21672
mp 2781 21673 9470
mp 818 21674 3258
intro 21675
intro 21676
gen 21677
gen 21678
mp 21635 3258 21679
mp 9277 21680 3258
intro 21681
mp 21637 9389 21682
intro 21683
mp 21640 21641 21684
intro 21685
mp 21618 21619 21686
intro 21687
mp 9776 3258 21688
+ 1377 1
= 21690 9488
imp 21691 89
all 21692
imp 21693 89
+ 9493 1376
= 112 21695
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
imp 21694 21700
imp 21701 89
spec 9542 642 9611
mp 9513 21703 3258
+ 974 1
= 21705 9515
imp 21706 89
all 21707
imp 21708 89
+ 9520 973
= 127 21710
imp 21711 89
all 21712
imp 21713 89
imp 21714 89
imp 21709 21715
imp 21716 89
imp 9636 21717
imp 9621 21718
imp 2781 21632
all 21720
spec 21721 127 3258
spec 21719 1 21722
mp 9617 21723 9655
mp 9277 21724 3258
mp 21702 21704 21725
mp 21585 21689 21726
intro 21727
mp 21588 21599 21728
intro 21729
mp 21598 3258 21730
intro 21731
gen 21732
mp 9279 9293 21733
intro 21734
dne 21735
intro 21736
mp 1358 3258 9672
intro 21738
dne 21739
mp 1356 21737 21740
intro 21741
mp 851 3258 3258
intro 21743
intro 21744
mp 1358 3258 21745
intro 21746
dne 21747
mp 851 21742 21748
intro 21749
mp 1359 3258 3258
intro 21751
intro 21752
mp 1361 3258 21753
intro 21754
dne 21755
mp 1359 21750 21756
intro 21757
mp 1361 3258 9696
intro 21759
dne 21760
mp 247 21758 21761
intro 21762
mp 1362 21763 3258
mp 21591 3258 21764
intro 21765
gen 21766
mp 1364 3258 21767
intro 21768
dne 21769
mp 21584 3258 21770
intro 21771
gen 21772
mp 1367 3258 21773
intro 21774
dne 21775
intro 21776
gen 21777
gen 21778
mp 1413 21583 21779
intro 21780
mp 1331 3258 15367
intro 21782
dne 21783
mp 1329 15364 21784
intro 21785
mp 289 3258 3258
intro 21787
intro 21788
mp 1331 3258 21789
intro 21790
dne 21791
mp 289 21786 21792
intro 21793
mp 1332 3258 3258
intro 21795
intro 21796
mp 1334 3258 21797
intro 21798
dne 21799
mp 1332 21794 21800
intro 21801
mp 1334 3258 9696
intro 21803
dne 21804
mp 247 21802 21805
intro 21806
mp 1335 21807 3258
mp 15296 3258 21808
intro 21809
gen 21810
mp 1337 3258 21811
intro 21812
dne 21813
mp 15295 3258 21814
intro 21815
gen 21816
mp 1340 3258 21817
intro 21818
dne 21819
intro 21820
gen 21821
mp 1344 21781 21822
intro 21823
imp 204 89
spec 630 1 3258
spec 629 5 21826
mp 21825 21827 3258
mp 186 3258 21828
intro 21829
dne 21830
intro 21831
gen 21832
gen 21833
mp 1317 21824 21834
intro 21835
* 55 51
= 21837 1
+ 0 5
= 21839 5
+ 0 17
= 21841 17
= 21837 5
imp 15268 1231
imp 1070 1291
imp 21845 89
imp 21846 89
imp 15440 21847
imp 21848 89
imp 21849 89
all 21850
imp 21851 89
imp 21852 89
all 21853
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
all 21859
imp 21860 89
imp 15439 21861
imp 21862 89
imp 21844 21863
imp 21864 89
imp 21843 21865
imp 1402 21866
imp 301 21867
imp 1437 21868
imp 21842 21869
= 1233 112
imp 2261 1231
imp 1796 1291
imp 21873 89
imp 21874 89
imp 2267 21875
imp 21876 89
imp 21877 89
all 21878
imp 21879 89
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
all 21884
imp 21885 89
imp 21886 89
all 21887
imp 21888 89
imp 2266 21889
imp 21890 89
imp 21872 21891
imp 21892 89
imp 1284 21893
imp 999 21894
imp 1282 21895
imp 16101 21896
imp 21871 21897
all 21898
+ 0 127
= 21900 127
imp 7143 1231
imp 1503 1291
imp 21903 89
imp 21904 89
imp 7149 21905
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
imp 21910 89
all 21911
imp 21912 89
imp 21913 89
all 21914
imp 21915 89
imp 21916 89
all 21917
imp 21918 89
imp 7148 21919
imp 21920 89
imp 21902 21921
imp 21922 89
imp 1284 21923
imp 9776 21924
imp 1282 21925
imp 1258 21926
imp 21901 21927
all 21928
all 21929
imp 7213 1231
imp 2192 1291
imp 21932 89
imp 21933 89
imp 7219 21934
imp 21935 89
imp 21936 89
all 21937
imp 21938 89
imp 21939 89
all 21940
imp 21941 89
imp 21942 89
all 21943
imp 21944 89
imp 21945 89
all 21946
imp 21947 89
imp 7218 21948
imp 21949 89
imp 21931 21950
imp 21951 89
imp 1284 21952
imp 999 21953
imp 1282 21954
imp 930 21955
imp 15413 21956
all 21957
all 21958
all 21959
imp 15484 1102
imp 1282 1190
imp 21962 89
imp 21963 89
imp 1147 21964
imp 21965 89
imp 21966 89
imp 15490 21967
imp 21968 89
imp 21969 89
all 21970
imp 21971 89
imp 21972 89
all 21973
imp 21974 89
imp 21975 89
all 21976
imp 21977 89
imp 21978 89
all 21979
imp 21980 89
imp 15489 21981
imp 21982 89
imp 21961 21983
imp 21984 89
imp 1096 21985
imp 999 21986
imp 1282 21987
imp 1070 21988
imp 15440 21989
all 21990
all 21991
all 21992
all 21993
spec 17637 0 17638
spec 21994 51 21995
spec 21960 5 21996
spec 21930 1 21997
spec 21899 51 21998
spec 21870 1 21999
spec 3 5 3258
mp 21840 22000 22001
mp 843 22002 3258
mp 301 22003 3258
mp 843 22004 3258
* 233 51
= 22006 1
= 22006 52
refl 21837
law 22009
subst 22008 55 1 20413 22010
subst 22007 52 1 10845 22011
mp 21838 22005 22012
mp 15434 3258 22013
intro 22014
gen 22015
mp 887 16021 22016
intro 22017
dne 22018
gen 22019
mp 1313 21836 22020
intro 22021
spec 181 583 3258
= 6341 5
imp 22024 89
all 22025
imp 22026 89
imp 7396 22027
imp 6694 22028
imp 108 10715
imp 9858 22030
all 22031
spec 125 844 3258
spec 22032 435 22033
spec 22029 583 22034
mp 1101 22035 3258
mp 1108 22036 21037
mp 17566 22023 22037
intro 22038
dne 22039
intro 22040
mp 1103 3258 22041
+ 761 583
= 22043 794
imp 12544 5478
imp 22045 89
imp 22046 89
imp 2216 22047
imp 22048 89
imp 22049 89
imp 2192 22050
imp 22051 89
imp 22052 89
imp 22044 22053
imp 22054 89
imp 22055 89
all 22056
imp 22057 89
imp 22058 89
all 22059
imp 22060 89
imp 22061 89
all 22062
imp 22063 89
spec 1208 112 3258
+ 590 435
= 22066 761
= 1097 1478
imp 22068 89
all 22069
imp 22070 89
+ 1483 590
= 17 22072
imp 22073 89
all 22074
imp 22075 89
imp 22076 89
imp 22071 22077
imp 22078 89
imp 22079 89
imp 1475 22080
imp 22081 89
imp 22082 89
imp 247 22083
imp 22084 89
imp 22085 89
all 22086
imp 22087 89
imp 22088 89
all 22089
imp 22090 89
imp 18916 89
imp 11789 22092
imp 22093 89
imp 22094 89
imp 1538 22095
imp 22096 89
imp 22097 89
imp 22091 22098
imp 22099 89
imp 22100 89
imp 22067 22101
imp 22102 89
imp 22103 89
all 22104
imp 22105 89
imp 22106 89
all 22107
imp 22108 89
spec 22062 17 3258
imp 18908 89
imp 9776 22111
imp 22112 89
imp 22113 89
imp 1070 22114
imp 22115 89
imp 22116 89
imp 9965 22117
imp 22118 89
imp 22119 89
imp 10284 22120
imp 22121 89
imp 22122 89
all 22123
imp 22124 89
spec 22107 5 3258
spec 22123 1 3258
mp 1034 3258 3258
mp 1070 3258 3258
mp 1096 21324 3258
intro 22130
mp 1617 15990 22131
intro 22132
mp 1734 22129 22133
intro 22134
mp 1737 22128 22135
intro 22136
mp 1740 22127 22137
intro 22138
mp 22125 22126 22139
intro 22140
mp 22109 22110 22141
intro 22142
mp 22064 22065 22143
intro 22144
intro 22145
mp 1211 22042 22146
intro 22147
intro 22148
intro 22149
intro 22150
intro 22151
intro 22152
gen 22153
gen 22154
gen 22155
gen 22156
gen 22157
gen 22158
gen 22159
mp 1226 22022 22160
intro 22161
mp 891 3258 14128
imp 108 9451
imp 1731 22164
spec 9464 1 9465
spec 22165 5 22166
mp 186 22167 3258
mp 204 22168 3258
mp 15259 15260 22169
intro 22170
dne 22171
intro 22172
mp 1026 22163 22173
intro 22174
intro 22175
gen 22176
gen 22177
mp 1032 22162 22178
intro 22179
imp 1368 89
all 22181
imp 22182 89
imp 888 22183
all 22184
imp 1341 89
all 22186
imp 22187 89
ind 888
spec 22186 51 3258
mp 301 22190 3258
intro 22191
mp 22188 22189 22192
imp 17978 89
all 22194
imp 22195 89
spec 22194 58 3258
s 11457
+ 22198 1
= 22199 2786
imp 22200 89
all 22201
imp 22202 89
+ 2791 11457
= 17 22204
imp 22205 89
all 22206
imp 22207 89
imp 22208 89
imp 22203 22209
imp 22210 89
imp 22211 89
imp 17967 22212
imp 22213 89
imp 22214 89
imp 247 22215
imp 22216 89
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
imp 1402 22223
spec 884 5 3258
spec 22224 1 22225
mp 843 22226 3258
mp 882 22197 22227
intro 22228
mp 22196 3258 22229
intro 22230
gen 22231
mp 887 3258 22232
intro 22233
dne 22234
intro 22235
gen 22236
mp 22185 22193 22237
mp 889 22180 22238
intro 22239
* 634 127
s 22241
+ 22242 1
= 22243 2786
imp 22244 89
all 22245
imp 22246 89
+ 2791 22241
= 17 22248
imp 22249 89
all 22250
imp 22251 89
imp 22252 89
imp 22247 22253
imp 22254 89
imp 22255 89
imp 17967 22256
imp 22257 89
imp 22258 89
imp 247 22259
imp 22260 89
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
all 22265
imp 22266 89
* 844 435
s 22268
+ 22269 1
= 22270 3408
imp 22271 89
all 22272
imp 22273 89
+ 3413 22268
= 17 22275
imp 22276 89
all 22277
imp 22278 89
imp 22279 89
imp 22274 22280
imp 22281 89
imp 22282 89
imp 21457 22283
imp 22284 89
imp 22285 89
imp 247 22286
imp 22287 89
imp 22288 89
all 22289
imp 22290 89
imp 22291 89
all 22292
imp 22293 89
imp 22282 14288
imp 22295 89
imp 22296 89
all 22297
imp 22298 89
imp 22299 89
all 22300
* 369 17
spec 14308 22302 14333
* 938 583
s 22304
+ 22305 1
= 22306 3722
imp 22307 89
all 22308
imp 22309 89
+ 3727 22304
= 17 22311
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
imp 22310 22316
imp 22317 89
imp 22318 89
imp 7111 22319
imp 22320 89
imp 22321 89
imp 247 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
* 903 590
s 22331
+ 22332 1
= 22333 5761
imp 22334 89
all 22335
imp 22336 89
+ 5766 22331
= 17 22338
imp 22339 89
all 22340
imp 22341 89
imp 22342 89
imp 22337 22343
imp 22344 89
imp 22345 89
imp 16801 22346
imp 22347 89
imp 22348 89
imp 247 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
imp 22354 89
all 22355
imp 22356 89
= 435 278
imp 22358 89
all 22359
imp 22360 89
imp 22361 89
imp 276 22362
imp 22363 89
imp 9286 22364
imp 3717 22365
all 22366
all 22367
= 112 22311
imp 22369 89
all 22370
imp 22371 89
imp 22372 89
imp 22310 22373
imp 22374 89
imp 22375 89
imp 22368 22376
imp 22377 89
imp 22378 89
imp 14393 22379
imp 22380 89
imp 22381 89
all 22382
imp 22383 89
spec 22355 5 3258
spec 22382 1 3258
= 269 14483
imp 22387 89
all 22388
imp 22389 89
+ 14488 267
= 583 22391
imp 22392 89
all 22393
imp 22394 89
imp 22395 89
imp 22390 22396
imp 22397 89
spec 14538 58 14542
mp 14501 22399 14551
= 21642 14508
imp 22401 89
all 22402
imp 22403 89
+ 14513 2471
= 590 22405
imp 22406 89
all 22407
imp 22408 89
imp 22409 89
imp 22404 22410
imp 22411 89
imp 14571 22412
imp 14556 22413
= 269 14587
imp 22415 89
all 22416
imp 22417 89
+ 14592 267
= 761 22419
imp 22420 89
all 22421
imp 22422 89
imp 22423 89
imp 22418 22424
imp 22425 89
imp 770 22426
imp 898 22427
all 22428
spec 22429 5 3258
spec 22414 1 22430
mp 969 22431 3258
mp 14283 22432 14765
mp 22398 22400 22433
intro 22434
mp 969 22435 14783
mp 285 3258 22436
intro 22437
* 6 17
s 22439
+ 22440 1
= 22441 14792
imp 22442 89
all 22443
imp 22444 89
+ 14797 22439
= 435 22446
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
imp 22445 22451
imp 22452 89
+ 1045 1
= 22454 14808
imp 22455 89
all 22456
imp 22457 89
+ 14813 1044
= 435 22459
imp 22460 89
all 22461
imp 22462 89
imp 22463 89
imp 22458 22464
imp 22465 89
subst 22466 583 1 15005 3258
subst 22453 590 5 14806 22467
mp 285 3258 22468
intro 22469
mp 14481 22438 22470
intro 22471
dne 22472
intro 22473
intro 22474
gen 22475
gen 22476
mp 21457 3258 22477
mp 22282 22478 3258
intro 22479
mp 22285 14479 22480
intro 22481
mp 22288 22386 22482
intro 22483
mp 22384 22385 22484
intro 22485
intro 22486
mp 22295 3258 15029
intro 22488
dne 22489
mp 14287 22487 22490
intro 22491
mp 22282 3258 3258
intro 22493
intro 22494
mp 22295 3258 22495
intro 22496
dne 22497
mp 22282 22492 22498
intro 22499
mp 22296 22500 3258
mp 22357 3258 22501
intro 22502
gen 22503
mp 22298 3258 22504
intro 22505
dne 22506
mp 22330 3258 22507
intro 22508
gen 22509
mp 22301 22303 22510
intro 22511
dne 22512
intro 22513
mp 833 3258 15059
intro 22515
dne 22516
mp 750 22514 22517
intro 22518
mp 831 3258 3258
intro 22520
intro 22521
mp 833 3258 22522
intro 22523
dne 22524
mp 831 22519 22525
intro 22526
mp 834 3258 3258
intro 22528
intro 22529
mp 836 3258 22530
intro 22531
dne 22532
mp 834 22527 22533
intro 22534
mp 836 3258 9696
intro 22536
dne 22537
mp 247 22535 22538
intro 22539
mp 837 22540 3258
mp 22294 3258 22541
intro 22542
gen 22543
mp 839 3258 22544
intro 22545
dne 22546
mp 22267 3258 22547
intro 22548
gen 22549
mp 842 3258 22550
intro 22551
dne 22552
intro 22553
gen 22554
gen 22555
mp 885 22240 22556
intro 22557
* 369 590
s 22559
= 7 22560
imp 22561 89
all 22562
imp 22563 89
* 1 22560
+ 22565 5
= 761 22566
imp 22567 89
all 22568
imp 22569 89
imp 22570 89
imp 22564 22571
imp 22572 89
imp 22573 89
all 22574
imp 803 89
all 22576
imp 22577 89
= 894 259
imp 22579 89
all 22580
imp 22581 89
imp 22582 89
imp 257 22583
imp 22584 89
imp 22585 89
all 22586
imp 22587 89
all 22588
spec 406 583 3258
spec 22589 435 22590
spec 22578 5 22591
= 169 22560
imp 22593 89
all 22594
imp 22595 89
+ 22565 17
= 761 22597
imp 22598 89
all 22599
imp 22600 89
imp 22601 89
imp 22596 22602
imp 22603 89
* 632 761
s 22605
= 7 22606
imp 22607 89
all 22608
imp 22609 89
* 1 22606
+ 22611 5
= 794 22612
imp 22613 89
all 22614
imp 22615 89
imp 22616 89
imp 22610 22617
imp 22618 89
* 632 583
s 22620
= 169 22621
imp 22622 89
all 22623
imp 22624 89
* 1 22621
+ 22626 17
= 590 22627
imp 22628 89
all 22629
imp 22630 89
imp 22631 89
imp 22625 22632
imp 22633 89
= 7 22621
imp 22635 89
all 22636
imp 22637 89
+ 22626 5
= 590 22639
imp 22640 89
all 22641
imp 22642 89
imp 22643 89
imp 22638 22644
imp 22645 89
imp 22646 104
imp 22634 22647
* 634 590
s 22649
= 169 22650
imp 22651 89
all 22652
imp 22653 89
* 1 22650
+ 22655 17
= 761 22656
imp 22657 89
all 22658
imp 22659 89
imp 22660 89
imp 22654 22661
imp 22662 89
= 7 22650
imp 22664 89
all 22665
imp 22666 89
+ 22655 5
= 761 22668
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
imp 22667 22673
imp 22674 89
imp 22675 104
imp 22663 22676
all 22677
* 369 761
s 22679
= 169 22680
imp 22681 89
all 22682
imp 22683 89
* 1 22680
+ 22685 17
= 794 22686
imp 22687 89
all 22688
imp 22689 89
imp 22690 89
imp 22684 22691
imp 22692 89
= 7 22680
imp 22694 89
all 22695
imp 22696 89
+ 22685 5
= 794 22698
imp 22699 89
all 22700
imp 22701 89
imp 22702 89
imp 22697 22703
imp 22704 89
imp 22705 104
imp 22693 22706
all 22707
all 22708
= 894 533
imp 22710 89
all 22711
imp 22712 89
imp 22713 89
imp 531 22714
imp 22715 89
= 894 688
imp 22717 89
all 22718
imp 22719 89
imp 22720 89
imp 687 22721
imp 22722 89
imp 22723 104
imp 22716 22724
all 22725
all 22726
all 22727
spec 701 435 3258
spec 22728 127 22729
spec 22709 17 22730
spec 22678 1 22731
spec 22648 5 22732
imp 22619 22646
imp 1577 22734
imp 754 14633
all 22736
spec 22737 17 3258
spec 22735 1 22738
mp 1911 22739 3258
mp 22573 22740 3258
mp 9402 22733 22741
mp 9584 22742 3258
subst 22619 1 5 22743 3258
mp 22604 3258 22744
intro 22745
gen 22746
mp 22575 22592 22747
intro 22748
dne 22749
intro 22750
intro 22751
intro 22752
gen 22753
gen 22754
gen 22755
gen 22756
gen 22757
gen 22758
gen 22759
mp 828 22558 22760
intro 22761
imp 434 354
imp 315 22763
all 22764
= 5022 5
imp 22766 89
all 22767
imp 22768 89
imp 22769 89
imp 22765 22770
imp 22771 89
imp 22772 89
imp 315 22773
imp 22774 89
imp 22775 89
all 22776
+ 1771 1
= 22778 5
imp 22779 89
all 22780
imp 22781 89
imp 22782 89
imp 357 22783
imp 22784 89
imp 22785 89
imp 315 22786
imp 22787 89
imp 22788 89
all 22789
imp 22790 89
spec 367 113 3258
spec 22791 5 22792
imp 803 266
imp 1372 22794
all 22795
all 22796
imp 22797 89
imp 1425 22798
imp 22799 89
imp 22800 89
all 22801
imp 22802 89
imp 22803 89
all 22804
imp 22805 89
imp 770 721
imp 754 22807
all 22808
all 22809
imp 22810 89
all 22811
imp 11773 354
imp 315 22813
all 22814
imp 803 721
imp 1372 22816
all 22817
all 22818
imp 22819 89
all 22820
imp 22821 89
imp 7386 22822
imp 22815 22823
imp 315 22824
imp 14632 721
imp 582 22826
all 22827
all 22828
imp 22829 89
all 22830
imp 22831 89
imp 7396 22832
imp 357 22833
imp 315 22834
all 22835
= 1035 592
imp 22837 89
all 22838
imp 22839 89
imp 22840 89
imp 589 22841
imp 22842 89
imp 22843 721
imp 582 22844
all 22845
all 22846
imp 22847 89
all 22848
imp 22849 89
imp 9447 22850
imp 357 22851
imp 315 22852
all 22853
all 22854
spec 734 127 3258
spec 22855 112 22856
spec 22836 17 22857
spec 22825 1 22858
mp 315 22859 3258
mp 22765 22860 3258
= 2162 5021
imp 22862 89
all 22863
imp 22864 89
= 1104 1771
imp 22866 89
all 22867
imp 22868 89
imp 22782 7386
imp 22869 22870
spec 7399 10906 7400
spec 22871 1 22872
= 10906 10906
spec 22863 5 3258
refl 10906
law 22876
mp 22874 22875 22877
intro 22878
mp 22865 22873 22879
mp 22769 22880 3258
mp 6659 22861 22881
imp 14632 266
imp 969 22883
all 22884
all 22885
imp 22886 89
imp 16089 22887
imp 22888 89
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
all 22893
imp 22894 89
= 633 22198
imp 22896 89
all 22897
imp 22898 89
* 1 22198
+ 22900 127
= 5 22901
imp 22902 89
all 22903
imp 22904 89
imp 22905 89
imp 22899 22906
imp 22907 89
= 127 14276
imp 22909 89
all 22910
imp 22911 89
imp 22912 89
imp 14274 22913
imp 22914 89
= 112 14276
imp 22916 89
all 22917
imp 22918 89
imp 22919 89
imp 14274 22920
imp 22921 89
imp 22915 22922
imp 1372 22923
all 22924
all 22925
imp 22926 89
imp 22908 22927
imp 22928 89
imp 22929 89
all 22930
imp 11773 487
imp 315 22932
all 22933
imp 4022 568
imp 315 22935
all 22936
s 11794
= 169 22938
imp 22939 89
all 22940
imp 22941 89
* 1 22938
+ 22943 17
= 5 22944
imp 22945 89
all 22946
imp 22947 89
imp 22948 89
imp 22942 22949
imp 22950 89
= 435 592
imp 22952 89
all 22953
imp 22954 89
imp 22955 89
imp 589 22956
imp 22957 89
imp 22958 606
imp 969 22959
all 22960
all 22961
imp 22962 89
imp 22951 22963
imp 22964 89
imp 22965 89
all 22966
imp 22967 89
imp 350 22968
imp 22937 22969
imp 564 22970
imp 350 439
imp 315 22972
all 22973
= 5 9577
imp 22975 89
all 22976
imp 22977 89
imp 22978 89
imp 9576 22979
imp 22980 89
= 583 763
imp 22982 89
all 22983
imp 22984 89
imp 22985 89
imp 760 22986
imp 22987 89
= 112 763
imp 22989 89
all 22990
imp 22991 89
imp 22992 89
imp 760 22993
imp 22994 89
imp 22988 22995
imp 582 22996
all 22997
all 22998
imp 22999 89
imp 22981 23000
imp 23001 89
imp 23002 89
all 23003
imp 23004 89
imp 434 23005
imp 22974 23006
imp 430 23007
all 23008
spec 622 1 3258
spec 621 5 23010
spec 23009 112 23011
spec 22971 17 23012
mp 311 23013 3258
mp 22934 23014 3258
= 22778 17
imp 23016 89
all 23017
imp 23018 89
= 113 1771
imp 23020 89
all 23021
imp 23022 89
= 128 11513
imp 23024 89
all 23025
imp 23026 89
+ 11513 1
= 23028 5
imp 23029 89
all 23030
imp 23031 89
imp 23032 706
imp 23027 23033
spec 6662 5021 6663
spec 23034 5 23035
+ 17 435
= 23037 5021
spec 23021 435 3258
spec 11628 435 11629
mp 23038 23039 23040
intro 23041
mp 23023 23036 23042
mp 23019 23043 3258
mp 117 23015 23044
= 2156 940
imp 23046 89
all 23047
imp 23048 89
+ 945 583
= 17 23050
imp 23051 89
all 23052
imp 23053 89
imp 23054 89
imp 23049 23055
imp 23056 89
imp 14655 266
imp 934 23058
all 23059
all 23060
imp 23061 89
imp 23057 23062
imp 23063 89
imp 23064 89
all 23065
imp 23066 89
imp 23067 89
all 23068
imp 23069 89
spec 23068 1 3258
imp 803 22922
imp 1372 23072
all 23073
all 23074
imp 23075 89
imp 22908 23076
imp 23077 89
spec 22890 17 3258
mp 22908 3258 3258
= 435 14564
imp 23081 89
all 23082
imp 23083 89
imp 23084 89
imp 14562 23085
imp 23086 89
= 127 14564
imp 23088 89
all 23089
imp 23090 89
imp 23091 89
imp 14562 23092
imp 23093 89
imp 23087 23094
imp 6415 23095
= 435 763
imp 23097 89
all 23098
imp 23099 89
imp 23100 89
imp 760 23101
imp 23102 89
imp 22988 23103
imp 934 23104
all 23105
spec 23106 5 3258
spec 23096 1 23107
mp 1372 23108 3258
* 369 794
s 23110
= 7 23111
imp 23112 89
all 23113
imp 23114 89
* 1 23111
+ 23116 5
= 894 23117
imp 23118 89
all 23119
imp 23120 89
imp 23121 89
imp 23115 23122
imp 23123 89
imp 23124 23087
imp 6415 23125
imp 14655 22988
imp 934 23127
all 23128
spec 23129 5 3258
spec 23126 1 23130
mp 1372 23131 3258
mp 803 23132 3258
mp 22915 23109 23133
intro 23134
intro 23135
gen 23136
gen 23137
mp 23075 23080 23138
intro 23139
mp 23078 23079 23140
intro 23141
mp 22892 23071 23142
intro 23143
intro 23144
mp 22926 3258 3258
intro 23146
intro 23147
mp 22928 3258 23148
intro 23149
dne 23150
mp 22926 23145 23151
intro 23152
intro 23080
intro 23154
mp 22928 3258 23155
intro 23156
dne 23157
mp 22908 23153 23158
intro 23159
mp 22929 23160 3258
mp 23070 3258 23161
intro 23162
gen 23163
mp 22931 23045 23164
intro 23165
dne 23166
mp 22895 3258 23167
intro 23168
gen 23169
mp 22812 22882 23170
intro 23171
dne 23172
intro 23173
mp 22769 3258 3258
intro 23175
intro 23176
mp 22771 3258 23177
intro 23178
dne 23179
mp 22769 23174 23180
intro 23181
mp 22765 3258 3258
intro 23183
intro 23184
mp 22771 3258 23185
intro 23186
dne 23187
mp 22765 23182 23188
intro 23189
mp 22772 3258 3258
intro 23191
intro 23192
mp 22774 3258 23193
intro 23194
dne 23195
mp 22772 23190 23196
intro 23197
mp 315 3258 3258
intro 23199
intro 23200
mp 22774 3258 23201
intro 23202
dne 23203
mp 315 23198 23204
intro 23205
mp 22775 23206 3258
mp 22806 3258 23207
intro 23208
gen 23209
mp 22777 22793 23210
intro 23211
dne 23212
gen 23213
gen 23214
gen 23215
gen 23216
mp 787 22762 23217
intro 23218
= 169 127
imp 23220 89
all 23221
imp 23222 89
imp 770 22922
imp 23223 23224
all 23225
all 23226
imp 23227 89
all 23228
imp 23229 89
imp 350 23230
all 23231
spec 23231 5 3258
spec 92 5 3258
mp 17420 23233 23234
intro 23235
= 169 632
imp 23237 89
all 23238
imp 23239 89
imp 23240 23224
all 23241
all 23242
imp 23243 89
all 23244
imp 23245 89
imp 494 23246
imp 23231 23247
all 23248
imp 251 722
all 23250
all 23251
imp 23252 89
all 23253
imp 23254 89
imp 15264 23255
ind 23231
= 0 259
imp 23258 89
all 23259
imp 23260 89
imp 23261 89
imp 257 23262
imp 23263 89
imp 14283 23264
imp 251 23265
all 23266
all 23267
spec 23253 0 3258
mp 23268 23269 15282
intro 23270
intro 23271
mp 23256 23257 23272
mp 350 3258 3258
imp 803 606
imp 6484 23275
all 23276
all 23277
imp 23278 89
all 23279
imp 23280 89
imp 14571 89
all 23282
imp 770 89
all 23284
imp 23285 89
= 794 259
imp 23287 89
all 23288
imp 23289 89
imp 23290 89
imp 257 23291
imp 23292 89
imp 23293 89
all 23294
imp 23295 89
all 23296
spec 406 435 3258
spec 23297 127 23298
spec 23286 5 23299
imp 14632 22995
imp 848 23301
all 23302
all 23303
imp 23304 89
all 23305
imp 23306 89
* 632 435
s 23308
= 169 23309
imp 23310 89
all 23311
imp 23312 89
* 1 23309
+ 23314 17
= 5 23315
imp 23316 89
all 23317
imp 23318 89
imp 23319 89
imp 23313 23320
imp 23321 89
imp 23103 22995
imp 754 23323
all 23324
all 23325
imp 23326 89
imp 23322 23327
imp 23328 89
imp 23329 89
all 23330
= 302 435
imp 23332 89
all 23333
imp 23334 89
= 59 583
imp 23336 89
all 23337
imp 23338 89
imp 11773 23339
imp 315 23340
all 23341
* 634 583
s 23343
= 169 23344
imp 23345 89
all 23346
imp 23347 89
* 1 23344
+ 23349 17
= 5 23350
imp 23351 89
all 23352
imp 23353 89
imp 23354 89
imp 23348 23355
imp 23356 89
= 583 796
imp 23358 89
all 23359
imp 23360 89
imp 23361 89
imp 793 23362
imp 23363 89
= 112 796
imp 23365 89
all 23366
imp 23367 89
imp 23368 89
imp 793 23369
imp 23370 89
imp 23364 23371
imp 1372 23372
all 23373
all 23374
imp 23375 89
imp 23357 23376
imp 23377 89
imp 23378 89
all 23379
imp 23380 89
imp 11773 23381
imp 23342 23382
imp 23335 23383
= 302 583
imp 23385 89
all 23386
imp 23387 89
= 59 590
imp 23389 89
all 23390
imp 23391 89
imp 350 23392
imp 315 23393
all 23394
= 5 22597
imp 23396 89
all 23397
imp 23398 89
imp 23399 89
imp 22596 23400
imp 23401 89
= 590 14625
imp 23403 89
all 23404
imp 23405 89
imp 23406 89
imp 14623 23407
imp 23408 89
= 112 14625
imp 23410 89
all 23411
imp 23412 89
imp 23413 89
imp 14623 23414
imp 23415 89
imp 23409 23416
imp 582 23417
all 23418
all 23419
imp 23420 89
imp 23402 23421
imp 23422 89
imp 23423 89
all 23424
imp 23425 89
imp 4022 23426
imp 23395 23427
imp 23388 23428
all 23429
= 761 592
imp 23431 89
all 23432
imp 23433 89
imp 23434 89
imp 589 23435
imp 23436 89
imp 23437 606
imp 582 23438
all 23439
all 23440
imp 23441 89
imp 578 23442
imp 23443 89
imp 23444 89
all 23445
imp 23446 89
imp 350 23447
imp 571 23448
imp 564 23449
all 23450
all 23451
spec 622 5 3258
spec 23452 112 23453
spec 23430 17 23454
spec 23384 1 23455
mp 430 23456 3258
imp 8444 23339
imp 315 23458
spec 23459 1 3258
mp 315 23460 3258
imp 6659 108
imp 16035 23462
spec 125 1 3258
spec 124 112 23464
spec 23463 435 23465
mp 434 23466 3258
mp 5008 23467 3258
mp 4022 23461 23468
intro 23469
intro 23470
gen 23471
mp 442 23457 23472
= 6696 127
imp 23474 89
all 23475
imp 23476 89
imp 9447 108
imp 7347 23478
spec 124 583 23464
spec 23479 112 23480
* 632 590
s 23482
= 7 23483
imp 23484 89
all 23485
imp 23486 89
* 1 23483
+ 23488 5
= 761 23489
imp 23490 89
all 23491
imp 23492 89
imp 23493 89
imp 23487 23494
imp 23495 89
imp 23496 8477
imp 803 8495
all 23498
= 8 894
imp 23500 89
all 23501
imp 23502 89
imp 22585 23503
all 23504
all 23505
spec 627 583 3258
spec 23506 435 23507
spec 23499 17 23508
spec 23497 1 23509
mp 14571 23510 3258
mp 8444 23481 23511
mp 23477 23512 3258
mp 434 23473 23513
imp 14655 23371
imp 2781 23515
all 23516
all 23517
imp 23518 89
all 23519
imp 23520 89
spec 23519 1 3258
= 5 435
imp 23523 89
= 736 590
imp 23525 89
all 23526
imp 23527 89
= 583 22698
imp 23529 89
all 23530
imp 23531 89
imp 23532 89
imp 22697 23533
imp 23534 89
= 127 22698
imp 23536 89
all 23537
imp 23538 89
imp 23539 89
imp 22697 23540
imp 23541 89
imp 23535 23542
imp 23528 23543
= 435 14625
imp 23545 89
all 23546
imp 23547 89
imp 23548 89
imp 14623 23549
imp 23550 89
imp 23409 23551
imp 969 23552
all 23553
spec 23554 5 3258
spec 23544 1 23555
mp 754 23556 3258
* 369 894
s 23558
= 7 23559
imp 23560 89
all 23561
imp 23562 89
* 1 23559
+ 23564 5
= 1035 23565
imp 23566 89
all 23567
imp 23568 89
imp 23569 89
imp 23563 23570
imp 23571 89
imp 23572 23535
imp 23528 23573
imp 14679 23409
imp 969 23575
all 23576
spec 23577 5 3258
spec 23574 1 23578
mp 754 23579 3258
mp 14632 23580 3258
mp 23103 23557 23581
intro 23582
spec 14771 435 14772
spec 14778 435 14779
mp 848 23585 3258
mp 13910 23584 23586
mp 23524 23587 3258
mp 754 23583 23588
mp 22995 3258 23589
intro 23590
* 6 761
s 23592
= 169 23593
imp 23594 89
all 23595
imp 23596 89
* 1 23593
+ 23598 17
= 127 23599
imp 23600 89
all 23601
imp 23602 89
imp 23603 89
imp 23597 23604
imp 23605 89
subst 5982 5 435 3258 5990
* 844 794
s 23608
= 7 23609
imp 23610 89
all 23611
imp 23612 89
* 1 23609
+ 23614 5
= 894 23615
imp 23616 89
all 23617
imp 23618 89
imp 23619 89
imp 23613 23620
imp 23621 89
* 938 761
s 23623
= 7 23624
imp 23625 89
all 23626
imp 23627 89
* 1 23624
+ 23629 5
= 127 23630
imp 23631 89
all 23632
imp 23633 89
imp 23634 89
imp 23628 23635
imp 23636 89
= 633 23609
imp 23638 89
all 23639
imp 23640 89
+ 23614 127
= 894 23642
imp 23643 89
all 23644
imp 23645 89
imp 23646 89
imp 23641 23647
imp 23648 89
* 938 894
s 23650
= 902 23651
imp 23652 89
all 23653
imp 23654 89
* 1 23651
+ 23656 435
= 1035 23657
imp 23658 89
all 23659
imp 23660 89
imp 23661 89
imp 23655 23662
imp 23663 89
= 7 23651
imp 23665 89
all 23666
imp 23667 89
+ 23656 5
= 1035 23669
imp 23670 89
all 23671
imp 23672 89
imp 23673 89
imp 23668 23674
imp 23675 89
imp 23676 8610
imp 23664 23677
* 903 1035
s 23679
= 169 23680
imp 23681 89
all 23682
imp 23683 89
* 1 23680
+ 23685 17
= 1156 23686
imp 23687 89
all 23688
imp 23689 89
imp 23690 89
imp 23684 23691
imp 23692 89
= 7 23680
imp 23694 89
all 23695
imp 23696 89
+ 23685 5
= 1156 23698
imp 23699 89
all 23700
imp 23701 89
imp 23702 89
imp 23697 23703
imp 23704 89
imp 23705 104
imp 23693 23706
all 23707
* 369 1156
s 23709
= 169 23710
imp 23711 89
all 23712
imp 23713 89
* 1 23710
+ 23715 17
= 1119 23716
imp 23717 89
all 23718
imp 23719 89
imp 23720 89
imp 23714 23721
imp 23722 89
= 7 23710
imp 23724 89
all 23725
imp 23726 89
+ 23715 5
= 1119 23728
imp 23729 89
all 23730
imp 23731 89
imp 23732 89
imp 23727 23733
imp 23734 89
imp 23735 104
imp 23723 23736
all 23737
all 23738
= 1148 533
imp 23740 89
all 23741
imp 23742 89
imp 23743 89
imp 531 23744
imp 23745 89
= 1148 688
imp 23747 89
all 23748
imp 23749 89
imp 23750 89
imp 687 23751
imp 23752 89
imp 23753 104
imp 23746 23754
all 23755
all 23756
all 23757
spec 701 794 3258
spec 23758 761 23759
spec 23739 435 23760
spec 23708 112 23761
spec 23678 1 23762
mp 23649 23763 3258
mp 23622 23764 3258
subst 23637 112 1 23765 3258
intro 23766
* 6 894
s 23768
= 169 23769
imp 23770 89
all 23771
imp 23772 89
* 1 23769
+ 23774 17
= 1035 23775
imp 23776 89
all 23777
imp 23778 89
imp 23779 89
imp 23773 23780
imp 23781 89
subst 4023 435 5 23607 4914
subst 23782 5 435 23783 3258
mp 23622 23767 23784
subst 23606 435 5 23607 23785
mp 22995 3258 23786
intro 23787
mp 23524 23591 23788
intro 23789
dne 23790
intro 23791
intro 23792
gen 23793
gen 23794
mp 23304 23522 23795
intro 23796
intro 23797
mp 23326 3258 3258
intro 23799
intro 23800
mp 23328 3258 23801
intro 23802
dne 23803
mp 23326 23798 23804
intro 23805
mp 23322 3258 3258
intro 23807
intro 23808
mp 23328 3258 23809
intro 23810
dne 23811
mp 23322 23806 23812
intro 23813
mp 23329 23814 3258
mp 23521 3258 23815
intro 23816
gen 23817
mp 23331 23514 23818
intro 23819
dne 23820
mp 23307 3258 23821
intro 23822
gen 23823
mp 23283 23300 23824
intro 23825
dne 23826
mp 23281 3258 23827
intro 23828
gen 23829
mp 23229 23274 23830
intro 23831
dne 23832
intro 23833
= 25 168
imp 23835 89
all 23836
imp 23837 89
imp 186 108
imp 23838 23839
spec 124 193 23464
spec 23840 17 23841
spec 102 1 3258
mp 102 23842 23843
mp 494 23844 3258
mp 350 23834 23845
intro 23846
intro 23847
gen 23848
mp 23249 23273 23849
mp 23232 23236 23850
intro 23851
intro 23852
intro 23853
gen 23854
gen 23855
gen 23856
gen 23857
mp 735 23219 23858
intro 23859
+ 541 5
= 23861 435
imp 23862 89
all 23863
imp 23864 89
imp 23865 89
imp 687 23866
imp 23867 89
+ 541 17
= 23869 435
imp 23870 89
all 23871
imp 23872 89
imp 23873 89
imp 531 23874
imp 23875 89
= 736 23309
imp 23877 89
all 23878
imp 23879 89
* 23309 1
+ 23881 112
= 23882 583
imp 23883 89
all 23884
imp 23885 89
imp 23886 89
imp 23880 23887
imp 23888 89
= 7 23309
imp 23890 89
all 23891
imp 23892 89
+ 23881 5
= 23894 583
imp 23895 89
all 23896
imp 23897 89
imp 23898 89
imp 23893 23899
imp 23900 89
imp 23901 7187
imp 23889 23902
* 23344 1
+ 23904 17
= 23905 590
imp 23906 89
all 23907
imp 23908 89
imp 23909 89
imp 23348 23910
imp 23911 89
= 7 23344
imp 23913 89
all 23914
imp 23915 89
+ 23904 5
= 23917 590
imp 23918 89
all 23919
imp 23920 89
imp 23921 89
imp 23916 23922
imp 23923 89
imp 23924 104
imp 23912 23925
all 23926
= 658 761
imp 23928 89
all 23929
imp 23930 89
imp 23931 89
imp 657 23932
imp 23933 89
= 375 761
imp 23935 89
all 23936
imp 23937 89
imp 23938 89
imp 373 23939
imp 23940 89
imp 23941 104
imp 23934 23942
all 23943
all 23944
spec 677 127 3258
spec 23945 252 23946
spec 23927 5 23947
spec 23903 1 23948
+ 23314 5
= 583 23950
imp 23951 89
all 23952
imp 23953 89
imp 23954 89
imp 23893 23955
imp 23956 89
imp 23957 23901
* 585 1
+ 23959 5
= 23960 590
imp 23961 89
all 23962
imp 23963 89
imp 23964 89
imp 589 23965
imp 23966 89
imp 599 23967
all 23968
= 761 259
imp 23970 89
all 23971
imp 23972 89
imp 23973 89
imp 257 23974
imp 23975 89
= 389 761
imp 23977 89
all 23978
imp 23979 89
imp 23980 89
imp 257 23981
imp 23982 89
imp 23976 23983
all 23984
all 23985
spec 682 127 3258
spec 23986 112 23987
spec 23969 17 23988
spec 23958 5 23989
mp 540 23990 3258
mp 23876 23949 23991
spec 23958 1 23989
mp 695 23993 3258
mp 23868 23992 23994
intro 23995
intro 23996
gen 23997
gen 23998
gen 23999
gen 24000
gen 24001
mp 702 23860 24002
intro 24003
mp 257 3258 3258
intro 24005
intro 24006
mp 265 3258 24007
intro 24008
dne 24009
mp 257 3258 24010
mp 263 3258 3258
intro 24012
intro 24013
mp 265 3258 24014
intro 24015
dne 24016
spec 23871 1 3258
* 499 5
+ 24019 17
= 24020 1
subst 4923 127 259 3258 4925
= 24020 42
= 541 532
spec 66 253 3258
spec 24024 1 24025
refl 389
law 24027
subst 24023 388 258 24026 24028
subst 24021 259 127 24022 24029
mp 390 24018 24030
intro 24031
mp 23873 3258 24032
intro 24033
gen 24034
mp 262 24017 24035
intro 24036
dne 24037
mp 393 24011 24038
intro 24039
intro 24040
gen 24041
gen 24042
gen 24043
gen 24044
mp 683 24004 24045
intro 24046
imp 644 89
all 24048
+ 639 17
= 640 24050
= 3296 11339
imp 24052 17668
spec 21296 17 21297
spec 24053 639 24054
+ 9263 127
= 24056 1
+ 18135 112
+ 9263 112
= 24058 24059
imp 350 7187
imp 121 24061
spec 214 5 3258
spec 24062 1 24063
= 736 634
imp 24065 89
all 24066
imp 24067 89
+ 1376 112
= 24069 583
+ 18135 127
= 24071 583
imp 24072 204
imp 24070 24073
imp 16634 24074
+ 973 127
= 24076 590
+ 19028 435
= 24078 590
imp 24079 204
imp 24077 24080
imp 16732 24081
all 24082
= 2156 903
imp 24084 89
all 24085
imp 24086 89
+ 939 435
= 24088 761
+ 18877 17
= 24090 761
imp 24091 204
imp 24089 24092
imp 24087 24093
all 24094
all 24095
+ 904 112
= 24097 794
* 903 1
+ 24099 17
= 24100 794
imp 24101 204
imp 24098 24102
imp 4252 24103
all 24104
all 24105
all 24106
= 640 894
= 643 894
imp 24109 204
imp 24108 24110
imp 638 24111
all 24112
all 24113
all 24114
all 24115
spec 652 435 3258
spec 24116 127 24117
spec 24107 17 24118
spec 24096 112 24119
spec 24083 1 24120
spec 24075 5 24121
mp 24068 24122 3258
mp 644 24123 3258
mp 641 24124 3258
mp 108 24064 24125
= 24056 583
= 24058 583
imp 24128 350
imp 24127 24129
imp 6029 24130
+ 973 435
= 24132 590
+ 19028 127
= 24134 590
imp 24135 204
imp 24133 24136
imp 6087 24137
all 24138
+ 939 583
= 24140 761
imp 24141 24092
imp 16924 24142
all 24143
all 24144
spec 24107 112 24118
spec 24145 17 24146
spec 24139 5 24147
spec 24131 1 24148
mp 638 24149 3258
mp 641 24150 3258
mp 644 24151 3258
mp 204 24126 24152
subst 5982 5 1 24153 5990
subst 3691 1 5 24154 3697
refl 24050
law 24156
subst 24060 5 1 24155 24157
= 1 24069
refl 643
law 24160
subst 24159 643 435 3258 24161
subst 9889 643 24050 24158 24162
subst 24057 435 24050 24163 3258
mp 24051 24055 24164
mp 9166 3258 24165
intro 24166
gen 24167
mp 24049 3258 24168
intro 24169
dne 24170
mp 37 3258 24171
intro 24172
gen 24173
mp 661 3258 24174
intro 24175
dne 24176
intro 24177
mp 669 3258 3258
intro 24179
intro 24180
mp 671 3258 24181
intro 24182
dne 24183
mp 669 24178 24184
intro 24185
mp 373 3258 3258
intro 24187
intro 24188
mp 671 3258 24189
intro 24190
dne 24191
mp 373 24186 24192
intro 24193
mp 672 24194 3258
intro 24195
mp 662 3258 3258
intro 24197
intro 24198
mp 664 3258 24199
intro 24200
dne 24201
mp 662 24196 24202
intro 24203
mp 657 3258 3258
intro 24205
intro 24206
mp 664 3258 24207
intro 24208
dne 24209
mp 657 24204 24210
intro 24211
mp 665 24212 3258
intro 24213
intro 24214
gen 24215
gen 24216
gen 24217
gen 24218
mp 678 24047 24219
intro 24220
s 24056
+ 24222 1
= 24223 24056
imp 24224 89
all 24225
imp 24226 89
spec 181 640 3258
+ 24069 1
= 24229 24056
imp 24230 89
all 24231
imp 24232 89
= 24223 24069
imp 24234 89
all 24235
imp 24236 89
+ 9622 435
s 24238
+ 24239 1
+ 9890 127
= 24240 24241
imp 24242 89
all 24243
imp 24244 89
+ 24241 1
= 24246 5
imp 24247 89
all 24248
imp 24249 89
= 24240 5
imp 24251 89
all 24252
imp 24253 89
imp 24250 24254
imp 24245 24255
* 938 127
+ 24257 583
s 24258
+ 24259 1
= 24260 17
imp 24261 89
all 24262
imp 24263 89
= 24260 5
imp 24265 89
all 24266
imp 24267 89
imp 108 24268
imp 24264 24269
all 24270
s 640
spec 125 24272 3258
spec 24271 643 24273
spec 24256 640 24274
+ 9263 634
+ 24276 1
= 24277 24069
imp 24278 89
all 24279
imp 24280 89
= 24223 24276
imp 24282 89
all 24283
imp 24284 89
+ 9622 844
= 24240 24286
imp 24287 89
all 24288
imp 24289 89
+ 24286 1
= 24291 5
imp 24292 89
all 24293
imp 24294 89
imp 24295 24254
imp 24290 24296
+ 639 632
spec 24271 24298 24273
spec 24297 643 24299
+ 9263 632
+ 24301 1
= 24302 24276
imp 24303 89
all 24304
imp 24305 89
= 24223 24301
imp 24307 89
all 24308
imp 24309 89
+ 9622 634
= 24240 24311
imp 24312 89
all 24313
imp 24314 89
+ 24311 1
= 24316 5
imp 24317 89
all 24318
imp 24319 89
imp 24320 24254
imp 24315 24321
+ 639 369
spec 24271 24323 24273
spec 24322 24298 24324
= 24272 24323
= 24222 1
imp 24327 24254
spec 110 24272 3258
spec 24328 24323 24329
= 1 24301
addS 639 112
law 24332
refl 24323
law 24334
subst 24331 24323 24272 24333 24335
mp 24326 24330 24336
mp 24310 24325 24337
+ 9263 1
= 24339 9263
imp 24340 89
all 24341
imp 24342 89
+ 9622 1
= 24344 9622
imp 24345 89
all 24346
imp 24347 89
+ 9622 5
= 24316 24349
imp 24350 89
all 24351
imp 24352 89
imp 11768 24353
imp 24348 24354
+ 24257 1
= 24356 24257
imp 24357 89
all 24358
imp 24359 89
+ 24257 17
+ 24361 1
+ 24257 5
= 24362 24363
imp 24364 89
all 24365
imp 24366 89
imp 108 24367
imp 24360 24368
all 24369
+ 14945 1
= 24371 112
imp 24372 89
all 24373
imp 24374 89
+ 14945 17
+ 24376 1
= 24377 135
imp 24378 89
all 24379
imp 24380 89
imp 108 24381
imp 24375 24382
all 24383
all 24384
spec 144 639 3258
spec 24385 639 24386
spec 24370 369 24387
spec 24355 632 24388
spec 92 639 3258
mp 24343 24389 24390
mp 638 24391 3258
mp 24306 24338 24392
mp 24285 24300 24393
+ 1376 1
= 24395 24069
imp 24396 89
all 24397
imp 24398 89
= 24277 1376
imp 24400 89
all 24401
imp 24402 89
= 24291 9890
imp 24404 89
all 24405
imp 24406 89
+ 9890 1
= 24408 5
imp 24409 89
all 24410
imp 24411 89
imp 24412 24295
imp 24407 24413
+ 24257 938
+ 24415 1
= 24416 17
imp 24417 89
all 24418
imp 24419 89
= 24416 5
imp 24421 89
all 24422
imp 24423 89
imp 108 24424
imp 24420 24425
all 24426
spec 125 24298 3258
spec 24427 642 24428
spec 24414 643 24429
* 634 168
+ 24431 1
= 24432 1376
imp 24433 89
all 24434
imp 24435 89
= 24277 24431
imp 24437 89
all 24438
imp 24439 89
* 844 369
= 24291 24441
imp 24442 89
all 24443
imp 24444 89
+ 24441 1
= 24446 5
imp 24447 89
all 24448
imp 24449 89
imp 24450 24295
imp 24445 24451
* 632 6
spec 24427 24453 24428
spec 24452 642 24454
= 24298 24453
= 24276 1
imp 24457 24295
spec 110 24298 3258
spec 24458 24453 24459
= 1 24431
mulS 632 5
law 24462
refl 24453
law 24464
subst 24461 24453 24298 24463 24465
mp 24456 24460 24466
mp 24440 24455 24467
= 24446 973
imp 24469 89
all 24470
imp 24471 89
imp 9451 24472
imp 9621 24473
= 1097 938
imp 24475 89
all 24476
imp 24477 89
+ 11876 1
= 24479 939
imp 24480 89
all 24481
imp 24482 89
imp 108 24483
imp 24478 24484
all 24485
* 903 17
+ 24487 1
= 24488 148
imp 24489 89
all 24490
imp 24491 89
imp 108 24492
imp 6345 24493
all 24494
all 24495
spec 157 632 3258
spec 24496 632 24497
spec 24486 6 24498
spec 24474 1 24499
mp 9617 24500 9655
mp 186 24501 3258
mp 24436 24468 24502
mp 24403 24430 24503
= 643 643
spec 24397 17 3258
mp 24505 24506 24161
intro 24507
mp 24399 24504 24508
mp 24281 24394 24509
mp 24237 24275 24510
= 643 640
= 24069 1
imp 24513 24250
spec 110 643 3258
spec 24514 640 24515
= 1 24056
refl 640
law 24518
subst 24517 640 435 3258 24519
subst 24513 435 640 24520 3258
mp 24512 24516 24521
mp 24233 24511 24522
mp 24227 24228 24523
intro 24524
mp 186 24525 21828
intro 24526
dne 24527
intro 24528
intro 24529
intro 24530
gen 24531
gen 24532
gen 24533
gen 24534
gen 24535
gen 24536
mp 653 24221 24537
intro 24538
imp 3691 89
spec 210 1 3258
spec 209 5 24541
mp 204 24542 14079
subst 3691 1 5 3258 3697
mp 104 7190 24544
mp 108 3258 24545
intro 24546
mp 24540 24543 24547
intro 24548
gen 24549
gen 24550
mp 631 24539 24551
intro 24552
+ 5 258
= 24554 127
spec 16033 258 3258
* 5 499
+ 17 24557
= 24558 1
= 25 42
spec 15 5 3258
spec 24560 258 24561
subst 24559 259 127 24022 24562
mp 24555 24556 24563
intro 24564
mp 16035 3258 24565
intro 24566
gen 24567
mp 262 24017 24568
intro 24569
dne 24570
intro 24571
gen 24572
gen 24573
gen 24574
gen 24575
mp 628 24553 24576
intro 24577
* 6 435
s 24579
* 24580 1
* 23309 17
s 24582
= 24581 24583
imp 24584 89
all 24585
imp 24586 89
imp 3266 24587
all 24588
imp 24589 89
all 24590
imp 204 439
imp 315 24592
all 24593
* 6 583
s 24595
* 24596 1
* 14558 17
s 24598
= 24597 24599
imp 24600 89
all 24601
imp 24602 89
imp 494 24603
all 24604
imp 24605 89
all 24606
imp 24607 89
imp 24594 24608
imp 430 24609
spec 513 17 3258
spec 24610 5 24611
mp 564 24612 3258
mp 571 24613 3258
+ 23314 112
= 5 24615
imp 24616 89
all 24617
imp 24618 89
imp 24619 89
imp 23880 24620
imp 24621 89
imp 770 22995
imp 754 24623
all 24624
all 24625
imp 24626 89
imp 24622 24627
imp 24628 89
imp 24629 89
all 24630
imp 24631 89
s 24019
* 498 435
+ 24634 17
* 24633 24635
+ 435 24636
= 24637 533
imp 24638 89
all 24639
imp 24640 89
imp 24641 89
imp 531 24642
imp 24643 89
* 23344 112
s 24645
* 23343 590
+ 24647 127
* 24646 24648
+ 590 24649
= 24650 592
imp 24651 89
all 24652
imp 24653 89
imp 24654 89
imp 589 24655
imp 24656 89
imp 599 24657
imp 582 24658
all 24659
all 24660
imp 24661 89
imp 24644 24662
imp 24663 89
s 388
* 252 127
+ 24666 5
* 24665 24667
+ 127 24668
spec 24630 24669 3258
= 25 498
imp 24671 89
all 24672
imp 24673 89
imp 121 14777
spec 175 5 3258
spec 24675 252 24676
= 128 498
imp 24678 89
all 24679
imp 24680 89
imp 6659 121
imp 4998 24682
spec 3538 112 3539
spec 24683 252 24684
mp 4994 24685 3258
= 15631 498
imp 24687 89
all 24688
imp 24689 89
= 2162 15668
imp 24691 89
all 24692
imp 24693 89
imp 15677 6659
imp 24694 24695
= 1104 17
imp 24697 89
all 24698
imp 24699 89
imp 108 7386
imp 24700 24701
all 24702
spec 125 112 3258
spec 24703 10921 24704
spec 24696 252 24705
= 112 10921
imp 8610 6659
spec 110 112 3258
spec 24708 10921 24709
= 1 14445
spec 56 112 3258
refl 10921
law 24713
subst 24711 10921 112 24712 24714
mp 24707 24710 24715
mp 15630 24706 24716
= 15669 639
imp 24718 89
all 24719
imp 24720 89
imp 6659 24721
imp 17998 24722
= 302 634
imp 24724 89
all 24725
imp 24726 89
= 15694 1376
imp 24728 89
all 24729
imp 24730 89
imp 108 24731
imp 24727 24732
all 24733
spec 15702 168 15703
spec 24734 112 24735
spec 24723 112 24736
mp 17994 24737 18007
spec 92 112 3258
mp 17115 24738 24739
mp 24690 24717 24740
mp 24681 24686 24741
mp 24674 24677 24742
mp 531 3258 24743
* 1 24667
+ 24745 127
* 24746 253
+ 24747 5
= 24669 24748
spec 24639 24746 3258
s 541
* 24751 24635
+ 435 24752
* 1 24635
+ 24754 435
* 24755 499
+ 24756 17
= 24753 24757
s 23881
* 23308 583
+ 24760 5
* 24759 24761
+ 583 24762
* 1 24761
+ 24764 583
* 24765 23309
+ 24766 5
= 24763 24767
all 24768
s 23904
* 23343 17
+ 24771 5
* 24770 24772
+ 17 24773
* 1 24772
+ 24775 17
* 24776 23344
+ 24777 5
= 24774 24778
all 24779
all 24780
spec 526 252 3258
spec 24781 127 24782
spec 24769 5 24783
spec 24758 1 24784
mp 24749 24750 24785
intro 24786
mp 24641 24744 24787
intro 24788
mp 24644 3258 24789
= 23959 24649
imp 24791 89
all 24792
imp 24793 89
* 22560 1
= 24795 5
imp 24796 89
all 24797
imp 24798 89
= 8095 22597
imp 24800 89
all 24801
imp 24802 89
imp 24803 89
imp 22596 24804
imp 24805 89
imp 24799 24806
imp 22604 24807
+ 24760 112
* 24583 24809
= 169 22606
imp 24811 89
all 24812
imp 24813 89
+ 22611 17
= 794 24815
imp 24816 89
all 24817
imp 24818 89
imp 24819 89
imp 24814 24820
imp 24821 89
* 22606 1
= 24823 5
imp 24824 89
all 24825
imp 24826 89
+ 794 5
= 24828 24815
imp 24829 89
all 24830
imp 24831 89
imp 24832 89
imp 24814 24833
imp 24834 89
imp 24827 24835
imp 24822 24836
all 24837
= 169 23111
imp 24839 89
all 24840
imp 24841 89
+ 23116 17
= 894 24843
imp 24844 89
all 24845
imp 24846 89
imp 24847 89
imp 24842 24848
imp 24849 89
* 23111 1
= 24851 5
imp 24852 89
all 24853
imp 24854 89
+ 894 5
= 24856 24843
imp 24857 89
all 24858
imp 24859 89
imp 24860 89
imp 24842 24861
imp 24862 89
imp 24855 24863
imp 24850 24864
all 24865
all 24866
= 1035 533
imp 24868 89
all 24869
imp 24870 89
imp 24871 89
imp 531 24872
imp 24873 89
+ 1035 5
= 24875 533
imp 24876 89
all 24877
imp 24878 89
imp 24879 89
imp 531 24880
imp 24881 89
imp 545 24882
imp 24874 24883
all 24884
all 24885
all 24886
spec 559 583 3258
spec 24887 435 24888
spec 24867 5 24889
spec 24838 1 24890
spec 24808 24810 24891
mp 599 24892 3258
= 23959 24646
imp 24894 89
all 24895
imp 24896 89
* 844 590
s 24898
* 24899 127
s 24900
= 24795 24901
imp 24902 89
all 24903
imp 24904 89
* 24901 5
= 24795 24906
imp 24907 89
all 24908
imp 24909 89
imp 24905 24910
= 24823 17
imp 24912 89
all 24913
imp 24914 89
= 24823 69
imp 24916 89
all 24917
imp 24918 89
imp 24915 24919
all 24920
spec 335 24580 3258
spec 24921 24583 24922
spec 24911 24809 24923
= 7 583
imp 24925 89
all 24926
imp 24927 89
* 6 590
s 24929
* 24930 1
= 24931 24901
imp 24932 89
all 24933
imp 24934 89
imp 24928 24935
spec 24936 5 3258
mp 582 24937 3258
mp 24897 24924 24938
mp 24794 24893 24939
intro 24940
intro 24941
gen 24942
gen 24943
mp 24661 24790 24944
intro 24945
mp 24664 24670 24946
intro 24947
mp 24632 3258 24948
intro 24949
gen 24950
mp 24591 24614 24951
intro 24952
dne 24953
intro 24954
intro 24955
intro 24956
gen 24957
gen 24958
gen 24959
gen 24960
mp 623 24578 24961
intro 24962
mp 531 3258 3258
intro 24964
intro 24965
mp 539 3258 24966
intro 24967
dne 24968
mp 531 3258 24969
mp 537 3258 3258
intro 24971
intro 24972
mp 539 3258 24973
intro 24974
dne 24975
+ 583 17
= 24977 24615
imp 24978 89
all 24979
imp 24980 89
= 23881 17
imp 24982 89
all 24983
+ 23349 127
= 1467 24985
imp 24986 89
all 24987
imp 24988 89
* 8 23309
+ 24990 112
= 24977 24991
spec 24987 8 3258
* 18 23344
+ 24994 127
= 11339 24995
* 5 23309
+ 24997 112
subst 21047 583 24998 3258 21155
* 17 23344
+ 25000 127
+ 25001 1
= 25002 24995
* 23344 5
= 1 25004
refl 23881
law 25006
subst 25005 23881 17 3258 25007
subst 5337 17 23881 25008 5727
+ 25001 25004
= 25010 1
* 1 19267
+ 2339 112
+ 19268 25013
+ 5 25014
+ 5968 25015
+ 25012 25016
+ 1 25017
= 1 24995
= 24995 1
+ 19268 2339
+ 5 25021
+ 5968 25022
+ 25012 25023
+ 1 25024
+ 25025 112
+ 19287 8611
+ 17 25027
+ 2306 25028
+ 20447 25029
+ 5 25030
+ 25031 127
= 25032 1
+ 25024 112
+ 1 25034
+ 25030 127
+ 5 25036
= 25037 8
= 25036 1
+ 25023 112
+ 25012 25040
+ 25029 127
+ 20447 25042
+ 20447 1
= 25043 25044
= 25042 1
+ 25022 112
+ 5968 25047
+ 25028 127
+ 2306 25049
+ 2306 1
= 25050 25051
= 25049 1
+ 25021 112
+ 5 25054
+ 25027 127
+ 17 25056
= 25057 25
+ 25027 1
+ 8611 1
+ 19287 25060
= 25059 25061
+ 19417 5
+ 25063 1
+ 19417 8
= 25064 25065
all 25066
spec 23 19268 3258
spec 25067 2339 25068
spec 25062 112 25069
refl 25055
law 25071
subst 25058 25054 25014 25070 25072
+ 25028 1
+ 17 25059
= 25074 25075
spec 11571 25021 11572
spec 25076 112 25077
subst 25053 25055 25015 25073 25078
refl 25048
law 25080
subst 25052 25047 25015 25079 25081
+ 25029 1
+ 2306 25074
= 25083 25084
+ 11910 5
+ 25086 1
+ 11910 8
= 25087 25088
all 25089
spec 23 5968 3258
spec 25090 25022 25091
spec 25085 112 25092
subst 25046 25048 25016 25082 25093
refl 25041
law 25095
subst 25045 25040 25016 25094 25096
+ 25030 1
+ 20447 25083
= 25098 25099
+ 20454 5
+ 25101 1
+ 20454 8
= 25102 25103
all 25104
spec 23 25012 3258
spec 25105 25023 25106
spec 25100 112 25107
subst 25039 25041 25017 25097 25108
refl 25035
law 25110
subst 25038 25034 25017 25109 25111
+ 25031 1
+ 5 25098
= 25113 25114
spec 22 25024 11420
spec 25115 112 25116
subst 25033 25035 25018 25112 25117
= 24995 3296
= 24994 1
+ 19267 435
+ 51 25121
* 13 25122
+ 19260 583
+ 51 25124
* 9724 25125
= 25126 1
+ 25012 5968
+ 1 25128
+ 25129 25022
+ 20447 2306
+ 5 25131
+ 25132 25028
= 25133 1
+ 25128 25022
+ 1 25135
+ 25131 25028
+ 5 25137
= 25138 8
+ 25131 1
+ 20447 25051
= 25140 25141
spec 25105 5968 25106
spec 25142 25022 25143
refl 25136
law 25145
subst 25139 25135 25024 25144 25146
+ 25132 1
+ 5 25140
= 25148 25149
spec 22 25128 11420
spec 25150 25022 25151
subst 25134 25136 25025 25147 25152
* 1 25122
* 5 25122
+ 25154 25155
* 5 25125
* 17 25125
+ 25157 25158
= 25159 1
+ 25129 25155
+ 25132 25158
= 25162 25148
= 25158 1
* 5 25121
+ 2844 25165
* 17 25124
+ 11309 25167
= 25168 1
+ 5 25165
+ 17 25167
= 25171 25
+ 19260 1
* 17 25173
+ 19287 70
= 25174 25175
spec 11600 19267 11601
spec 25176 435 25177
refl 25170
law 25179
subst 25172 25165 25021 25178 25180
+ 1 25167
= 25168 25182
refl 25166
law 25184
subst 25183 2844 5 11593 25185
subst 25169 25170 25022 25181 25186
spec 11599 25121 11602
subst 25164 25166 25022 25187 25188
refl 25161
law 25190
subst 25163 25155 25022 25189 25191
+ 1 25158
= 25159 25193
= 25157 1
* 1 25121
+ 52 25196
* 5 25124
+ 2844 25198
= 25199 1
+ 1 25196
+ 5 25198
= 25202 8
* 5 25173
+ 20447 59
= 25204 25205
spec 73 19267 10852
spec 25206 435 25207
refl 25201
law 25209
subst 25203 25196 25128 25208 25210
+ 1 25198
= 25199 25212
refl 25197
law 25214
subst 25213 52 1 10845 25215
subst 25200 25201 25129 25211 25216
spec 10851 25121 10853
subst 25195 25197 25129 25217 25218
refl 25156
law 25220
subst 25194 25154 25129 25219 25221
subst 25160 25161 25130 25192 25222
* 9724 1
+ 59 70
= 25224 25225
spec 79 5 11379
spec 25226 25122 25227
subst 25127 25156 25130 25223 25228
subst 25127 25130 25025 25153 25229
* 13 23309
* 9724 23344
= 25232 25224
= 23344 1
+ 25121 51
+ 25124 51
= 25236 1
+ 19267 8371
+ 19260 302
+ 51 25173
= 25239 25240
+ 19289 8
+ 19289 1
+ 5 25243
= 25242 25244
all 25245
spec 34 19267 3258
spec 25246 51 25247
spec 25241 435 25248
+ 19267 8369
+ 19260 2593
= 25251 25173
refl 25250
law 25253
subst 25252 8369 8371 8376 25254
+ 25124 1
+ 19260 1104
= 25256 25257
+ 19289 5
+ 25259 1
= 25260 25242
all 25261
spec 23 19267 3258
spec 25262 435 25263
spec 25258 51 25264
subst 25237 25250 25238 25255 25265
subst 25237 25238 25122 25249 25266
s 25121
= 1 25236
+ 25121 0
s 25270
+ 25124 0
s 25272
= 25273 193
add0 25121
law 25275
refl 25271
law 25277
subst 25274 25270 25121 25276 25278
addS 25121 0
law 25280
subst 25237 25271 25268 25279 25281
refl 25235
law 25283
subst 25269 25235 25268 25282 25284
= 23344 193
= 23343 1
* 11306 435
* 8371 583
= 25289 1
+ 435 19267
spec 8374 19267 8375
+ 15668 19267
+ 13832 19260
+ 1 19260
= 25294 25295
spec 56 435 3258
refl 25293
law 25298
subst 25296 15668 435 25297 25299
= 20402 20404
spec 10944 127 10945
spec 25301 435 25302
subst 25290 25293 25291 25300 25303
subst 25290 25291 25121 25292 25304
= 23343 9113
= 634 1
spec 20848 51 20849
= 1 8369
= 8369 1
= 8382 193
add0 127
law 25312
refl 3304
law 25314
subst 25311 3303 127 25313 25315
addS 127 0
law 25317
subst 25310 3304 632 25316 25318
refl 3291
law 25320
subst 25309 3291 632 25319 25321
subst 25307 3291 11306 25308 25322
refl 23308
law 25324
subst 25306 632 11306 25323 25325
subst 25287 25288 25121 25305 25326
refl 23309
law 25328
subst 25286 23308 25121 25327 25329
subst 25234 25268 25235 25285 25330
subst 25234 25235 25122 25267 25331
refl 25231
law 25333
subst 25233 23309 25122 25332 25334
= 24994 23349
spec 24560 1 24561
refl 24990
law 25338
subst 25336 8 13 25337 25339
subst 25120 25231 25123 25335 25340
subst 25120 25123 25025 25230 25341
refl 24991
law 25343
subst 25119 24990 25025 25342 25344
subst 25020 25026 25018 25118 25345
subst 25019 24991 25018 25346 25344
+ 25015 25129
+ 8611 127
+ 19287 25349
+ 17 25350
+ 25351 25132
= 25352 1
+ 5968 25014
+ 25012 25354
+ 1 25355
+ 5 25356
+ 2306 25350
+ 20447 25358
+ 5 25359
+ 17 25360
= 25361 1
+ 5 25355
+ 1 25363
+ 17 25359
+ 5 25365
= 25366 8
= 25365 1
+ 5 25354
+ 25012 25369
+ 17 25358
+ 20447 25371
= 25372 25044
+ 17 25051
+ 2306 25
= 25374 25375
+ 5 113
= 11569 25377
all 25378
spec 34 5 3258
spec 25379 5968 25380
spec 25376 25014 25381
refl 25370
law 25383
subst 25373 25369 25016 25382 25384
+ 17 25044
+ 20447 25
= 25386 25387
spec 25379 25012 25380
spec 25388 25354 25389
subst 25368 25370 25017 25385 25390
refl 25364
law 25392
subst 25367 25363 25017 25391 25393
spec 25379 1 25380
spec 32 25355 25395
subst 25362 25364 25018 25394 25396
+ 25014 25129
+ 5 25398
+ 25350 25132
+ 17 25400
= 25401 25
= 25400 1
+ 5968 25013
+ 25012 25404
+ 1 25405
+ 19268 25406
+ 2306 25349
+ 20447 25408
+ 5 25409
+ 19287 25410
= 25411 1
+ 19268 25405
+ 1 25413
+ 19287 25409
+ 5 25415
= 25416 8
= 25415 1
+ 19268 25404
+ 25012 25419
+ 19287 25408
+ 20447 25421
= 25422 25044
+ 19287 25051
+ 19287 1
+ 2306 25425
= 25424 25426
+ 19417 1
+ 5 25428
= 25065 25429
all 25430
spec 34 19268 3258
spec 25431 5968 25432
spec 25427 25013 25433
refl 25420
law 25435
subst 25423 25419 25354 25434 25436
+ 19287 25044
+ 20447 25425
= 25438 25439
spec 25431 25012 25432
spec 25440 25404 25441
subst 25418 25420 25355 25437 25442
refl 25414
law 25444
subst 25417 25413 25355 25443 25445
+ 19287 8
+ 5 25425
= 25447 25448
spec 25431 1 25432
spec 25449 25405 25450
subst 25412 25414 25356 25446 25451
+ 25013 25129
+ 19268 25453
+ 25349 25132
+ 19287 25455
= 25456 25425
= 25455 1
+ 5968 112
+ 25012 25459
+ 1 25460
+ 2339 25461
+ 2306 127
+ 20447 25463
+ 5 25464
+ 8611 25465
= 25466 1
+ 2339 25460
+ 1 25468
+ 8611 25464
+ 5 25470
= 25471 8
= 25470 1
+ 2339 25459
+ 25012 25474
+ 8611 25463
+ 20447 25476
= 25477 25044
+ 8611 25051
+ 2306 25060
= 25479 25480
+ 8699 8
+ 5 18799
= 25482 25483
all 25484
spec 34 2339 3258
spec 25485 5968 25486
spec 25481 112 25487
refl 25475
law 25489
subst 25478 25474 25404 25488 25490
+ 8611 25044
+ 20447 25060
= 25492 25493
spec 25485 25012 25486
spec 25494 25459 25495
subst 25473 25475 25405 25491 25496
refl 25469
law 25498
subst 25472 25468 25405 25497 25499
+ 8611 8
+ 5 25060
= 25501 25502
spec 25485 1 25486
spec 25503 25460 25504
subst 25467 25469 25406 25500 25505
+ 112 25129
+ 2339 25507
+ 127 25132
+ 8611 25509
= 25510 25060
= 25509 1
+ 112 25128
+ 1 25513
+ 127 25131
+ 5 25515
= 25516 8
= 25515 1
+ 112 5968
+ 25012 25519
+ 127 2306
+ 20447 25521
= 25522 25044
spec 3297 5968 3298
refl 25520
law 25525
subst 25523 25519 25459 25524 25526
+ 127 25044
+ 20447 128
= 25528 25529
+ 435 8
+ 5 2162
= 25531 25532
all 25533
spec 34 112 3258
spec 25534 25012 25535
spec 25530 5968 25536
subst 25518 25520 25460 25527 25537
refl 25514
law 25539
subst 25517 25513 25460 25538 25540
spec 25534 1 25535
spec 11353 25128 25542
subst 25512 25514 25461 25541 25543
refl 25508
law 25545
subst 25511 25507 25461 25544 25546
+ 25349 1
+ 8611 128
= 25548 25549
+ 8699 5
+ 25551 1
= 25552 25482
all 25553
spec 23 2339 3258
spec 25554 112 25555
spec 25550 25129 25556
subst 25458 25508 25462 25547 25557
subst 25458 25462 25406 25506 25558
refl 25454
law 25560
subst 25457 25453 25406 25559 25561
+ 25350 1
+ 19287 25548
= 25563 25564
spec 25067 25013 25068
spec 25565 25129 25566
subst 25403 25454 25407 25562 25567
subst 25403 25407 25356 25452 25568
refl 25399
law 25570
subst 25402 25398 25356 25569 25571
+ 25351 1
+ 17 25563
= 25573 25574
spec 11571 25014 11572
spec 25575 25129 25576
subst 25353 25399 25357 25572 25577
subst 25353 25357 25018 25397 25578
+ 25015 23881
+ 25351 25004
= 25581 25573
= 25004 1
* 25122 1
* 25125 5
= 25585 1
* 25121 1
+ 55 25587
* 25124 5
+ 233 25589
= 25590 1
+ 1 25587
+ 5 25589
= 25593 8
= 25589 1
* 19267 1
+ 25596 5282
* 19260 5
+ 25598 10260
= 25599 1
+ 25012 5282
+ 20447 10260
= 25602 25044
refl 25601
law 25604
subst 25603 5282 5968 19795 25605
= 25599 20411
= 25598 1
* 127 5968
* 435 2306
= 25610 1
* 5915 435
* 2339 1
* 5 5282
= 25613 25614
spec 85 127 10800
spec 25615 435 25616
* 5277 435
* 5281 583
= 25619 9113
spec 10236 1 10237
refl 25618
law 25622
subst 25620 5277 5915 25621 25623
= 1 25619
spec 10264 1 10265
spec 19742 435 25626
subst 25625 25618 25609 25627 25623
subst 25611 25618 25612 25624 25628
subst 25611 25612 25012 25617 25629
* 127 5282
* 435 10260
= 25632 5282
refl 25631
law 25634
subst 25633 5282 5968 19795 25635
spec 20615 1 20616
subst 25608 25631 25609 25636 25637
subst 25608 25609 25012 25630 25638
refl 25597
law 25640
subst 25607 25596 25012 25639 25641
subst 25600 25601 25128 25606 25642
* 25124 1
+ 20613 10878
= 25644 25645
* 25259 1
+ 20639 59
= 25647 25648
all 25649
spec 80 19267 3258
spec 25650 435 25651
spec 25646 1 25652
subst 25595 25597 25128 25643 25653
refl 25592
law 25655
subst 25594 25587 25128 25654 25656
+ 1 25589
= 25590 25658
refl 25588
law 25660
subst 25659 55 1 20413 25661
subst 25591 25592 25129 25657 25662
* 25125 1
+ 55 25644
= 25664 25665
spec 10944 25121 10945
spec 25666 1 25667
subst 25586 25588 25129 25663 25668
= 25004 64
subst 25670 23309 25122 25332 25007
subst 25583 25584 25129 25669 25671
refl 25580
law 25673
subst 25582 23881 25129 25672 25674
+ 1 25004
= 25010 25676
= 25001 1
= 25001 3296
= 25000 1
= 25000 70
refl 24997
law 25682
subst 25681 23309 25122 25332 25683
subst 25680 25155 25022 25189 25684
refl 24998
law 25686
subst 25679 24997 25022 25685 25687
subst 25678 25047 25015 25079 25688
+ 24998 23881
refl 25690
law 25691
subst 25677 24998 25015 25689 25692
subst 25011 25580 25348 25675 25693
subst 25011 25348 25018 25579 25694
subst 25011 25018 24991 25347 25695
subst 25003 23881 17 25009 25696
subst 24996 24998 583 24999 25697
mp 24992 24993 25698
intro 25699
mp 24989 3258 25700
intro 25701
gen 25702
mp 24984 3258 25703
intro 25704
dne 25705
mp 24981 3258 25706
intro 25707
gen 25708
mp 536 24976 25709
intro 25710
dne 25711
mp 550 24970 25712
intro 25713
intro 25714
intro 25715
gen 25716
gen 25717
gen 25718
gen 25719
gen 25720
mp 560 24963 25721
intro 25722
+ 9887 17
* 737 25724
+ 112 25725
= 25726 1
* 1 7373
* 112 112
* 17 25729
* 1 25730
+ 5 11297
+ 25731 25732
+ 25728 25733
+ 19257 25734
+ 64 25735
* 5 25724
+ 25737 112
* 25738 632
+ 25739 17
= 1 25740
= 25740 1
+ 25731 11297
+ 25728 25743
+ 19257 25744
+ 64 25745
+ 25746 5
* 5 8425
* 127 127
* 112 25749
* 5 25750
+ 112 8425
+ 25751 25752
+ 25748 25753
+ 10188 25754
+ 7363 25755
+ 25756 17
= 25757 1
+ 25745 5
+ 64 25759
+ 25755 17
+ 7363 25761
= 25762 7364
= 25761 1
+ 25744 5
+ 19257 25765
+ 25754 17
+ 10188 25767
= 25768 19324
= 25767 1
+ 25743 5
+ 25728 25771
+ 25753 17
+ 25748 25773
+ 25748 1
= 25774 25775
= 25773 1
+ 11297 5
+ 25731 25778
+ 25752 17
+ 25751 25780
+ 25751 1
= 25781 25782
= 25780 1
+ 5 7373
+ 17 25785
+ 112 25
+ 17 113
= 25787 25788
spec 11354 5 11355
spec 25789 7373 25790
+ 17 19972
+ 8425 17
+ 112 25793
= 25794 113
= 8426 11312
spec 15 7373 3258
spec 25796 5 25797
refl 25792
law 25799
subst 25795 19972 25785 25798 25800
+ 25752 1
+ 112 8426
= 25802 25803
spec 18827 7373 18828
spec 25804 5 25805
subst 25784 25792 25786 25801 25806
subst 25784 25786 25732 25791 25807
refl 25779
law 25809
subst 25783 25778 25732 25808 25810
+ 25753 1
+ 25751 25802
= 25812 25813
* 435 435
* 127 25815
* 17 25816
+ 25817 5
+ 25818 1
+ 25817 8
= 25819 25820
all 25821
spec 23 25731 3258
spec 25822 11297 25823
spec 25814 5 25824
subst 25777 25779 25733 25811 25825
refl 25772
law 25827
subst 25776 25771 25733 25826 25828
+ 25754 1
+ 25748 25812
= 25830 25831
* 17 19267
+ 25833 5
+ 25834 1
+ 25833 8
= 25835 25836
all 25837
spec 23 25728 3258
spec 25838 25743 25839
spec 25832 5 25840
subst 25770 25772 25734 25829 25841
refl 25766
law 25843
subst 25769 25765 25734 25842 25844
+ 25755 1
+ 10188 25830
= 25846 25847
spec 19697 25744 19698
spec 25848 5 25849
subst 25764 25766 25735 25845 25850
refl 25760
law 25852
subst 25763 25759 25735 25851 25853
+ 25756 1
+ 7363 25846
= 25855 25856
spec 20868 25745 20869
spec 25857 5 25858
subst 25758 25760 25736 25854 25859
= 25740 42
= 25739 1
+ 25728 17
+ 64 25863
* 25864 3293
+ 25748 112
+ 7363 25866
* 25867 11306
= 25868 1
+ 64 19257
+ 25870 25744
+ 7363 10188
+ 25872 1
+ 7363 19324
= 25873 25874
spec 20868 19257 20869
spec 25875 25744 25876
* 64 3293
* 25863 3293
+ 25878 25879
* 7363 11306
* 25866 11306
+ 25881 25882
= 25883 1
+ 25870 25879
+ 25872 25882
= 25886 25873
= 25882 1
+ 25728 25731
+ 25889 11297
+ 25748 25751
+ 25891 1
+ 25748 25782
= 25892 25893
spec 25838 25731 25839
spec 25894 11297 25895
* 25728 3293
+ 25897 11305
* 25748 11306
+ 25899 11307
= 25900 1
+ 25889 11305
+ 25891 11307
= 25903 25892
refl 25902
law 25905
subst 25904 11305 11297 11323 25906
= 25900 11586
= 25899 1
* 25728 51
* 25728 112
+ 25910 25911
* 25748 51
* 25748 127
+ 25913 25914
= 25915 1
+ 25728 25911
+ 25748 25914
= 25918 25775
= 25914 1
* 7373 112
* 1 25921
* 8425 127
* 5 25923
= 25924 59
* 112 5277
= 12205 25926
spec 10219 112 10220
spec 25927 112 25928
refl 25922
law 25930
subst 25925 25921 25730 25929 25931
* 25748 1
* 5 12205
= 25933 25934
spec 85 7373 10800
spec 25935 112 25936
subst 25920 25922 25731 25932 25937
refl 25917
law 25939
subst 25919 25911 25731 25938 25940
+ 1 25914
= 25915 25942
spec 53 25728 3258
refl 25912
law 25945
subst 25943 25910 25728 25944 25946
subst 25916 25917 25889 25941 25947
* 25748 302
+ 25913 25933
= 25949 25950
* 25833 8
* 25833 5
* 25833 1
+ 25953 25954
= 25952 25955
all 25956
spec 74 25728 3258
spec 25957 51 25958
spec 25951 112 25959
subst 25909 25912 25889 25948 25960
refl 25898
law 25962
subst 25908 25897 25889 25961 25963
subst 25901 25902 25890 25907 25964
* 25866 1
+ 25933 324
= 25966 25967
* 25834 1
+ 25954 59
= 25969 25970
all 25971
spec 80 25728 3258
spec 25972 17 25973
spec 25968 3293 25974
subst 25888 25898 25890 25965 25975
subst 25888 25890 25744 25896 25976
refl 25885
law 25978
subst 25887 25879 25744 25977 25979
+ 1 25882
= 25883 25981
= 25881 1
* 64 51
+ 25984 19920
* 7363 51
+ 25986 10191
= 25987 1
+ 64 19920
+ 7363 10191
= 25990 7364
refl 25989
law 25992
subst 25991 19920 19257 19964 25993
+ 1 10191
= 25987 25995
spec 53 64 3258
refl 25985
law 25998
subst 25996 25984 64 25997 25999
subst 25988 25989 25870 25994 26000
* 7363 302
+ 25986 19960
= 26002 26003
spec 20829 51 20830
spec 26004 112 26005
subst 25983 25985 25870 26001 26006
refl 25880
law 26008
subst 25982 25878 25870 26007 26009
subst 25884 25885 25871 25980 26010
* 25867 1
+ 19960 25966
= 26012 26013
spec 19976 25863 19977
spec 26014 3293 26015
subst 25869 25880 25871 26011 26016
subst 25869 25871 25746 25877 26017
* 25864 369
* 25867 632
= 26020 26012
refl 26019
law 26022
subst 26021 369 3293 3317 26023
= 25739 11492
= 25738 1
+ 64 25728
+ 26027 17
+ 7363 25748
+ 26029 1
+ 7363 25775
= 26030 26031
spec 20868 25728 20869
spec 26032 17 26033
= 25738 11339
= 25737 1
* 1 25785
* 5 25
+ 7363 59
= 26038 26039
spec 73 5 10852
spec 26040 7373 26041
= 25737 59
= 25724 1
= 25724 42
refl 516
law 26046
subst 26045 419 7373 11372 26047
subst 26044 19972 25785 25798 26048
refl 519
law 26050
subst 26043 516 25785 26049 26051
subst 26036 26037 26027 26042 26052
refl 520
law 26054
subst 26035 519 26027 26053 26055
subst 26026 26028 25864 26034 26056
refl 521
law 26058
subst 26025 520 25864 26057 26059
subst 25862 26019 25865 26024 26060
subst 25862 25865 25746 26018 26061
refl 522
law 26063
subst 25861 521 25746 26062 26064
subst 25742 25747 25736 25860 26065
subst 25741 522 25736 26066 26064
+ 25731 25785
+ 25728 26068
+ 19257 26069
+ 64 26070
+ 17 26071
+ 17 8425
+ 25751 26073
+ 25748 26074
+ 10188 26075
+ 7363 26076
+ 112 26077
= 26078 1
+ 17 26070
+ 64 26080
+ 112 26076
+ 7363 26082
= 26083 7364
= 26082 1
+ 17 26069
+ 19257 26086
+ 112 26075
+ 10188 26088
= 26089 19324
= 26088 1
+ 17 26068
+ 25728 26092
+ 112 26074
+ 25748 26094
= 26095 25775
= 26094 1
+ 25731 25786
+ 112 26073
+ 25751 26099
= 26100 25782
refl 26098
law 26102
subst 26101 25786 25732 25791 26103
+ 112 25782
+ 25751 113
= 26105 26106
spec 11354 25731 11355
spec 26107 25785 26108
subst 26097 26098 25733 26104 26109
refl 26093
law 26111
subst 26096 26092 25733 26110 26112
+ 112 25775
+ 25748 113
= 26114 26115
spec 11354 25728 11355
spec 26116 26068 26117
subst 26091 26093 25734 26113 26118
refl 26087
law 26120
subst 26090 26086 25734 26119 26121
+ 112 19324
+ 10188 113
= 26123 26124
spec 11354 19257 11355
spec 26125 26069 26126
subst 26085 26087 25735 26122 26127
refl 26081
law 26129
subst 26084 26080 25735 26128 26130
+ 112 7364
+ 7363 113
= 26132 26133
spec 11354 64 11355
spec 26134 26070 26135
subst 26079 26081 25736 26131 26136
= 25726 113
= 25725 1
+ 1 2749
+ 51 26140
* 26141 25785
+ 5 9900
+ 51 26143
* 26144 26073
= 26145 1
+ 19257 25889
+ 64 26147
+ 25785 26148
+ 10188 25891
+ 7363 26150
+ 26073 26151
= 26152 1
+ 25731 7373
+ 25728 26154
+ 19257 26155
+ 64 26156
+ 5 26157
+ 25751 8425
+ 25748 26159
+ 10188 26160
+ 7363 26161
+ 17 26162
= 26163 1
+ 5 26156
+ 64 26165
+ 17 26161
+ 7363 26167
= 26168 7364
= 26167 1
+ 5 26155
+ 19257 26171
+ 17 26160
+ 10188 26173
= 26174 19324
= 26173 1
+ 5 26154
+ 25728 26177
+ 17 26159
+ 25748 26179
= 26180 25775
+ 17 25782
+ 25751 25
= 26182 26183
spec 25379 25731 25380
spec 26184 7373 26185
refl 26178
law 26187
subst 26181 26177 26068 26186 26188
+ 17 25775
+ 25748 25
= 26190 26191
spec 25379 25728 25380
spec 26192 26154 26193
subst 26176 26178 26069 26189 26194
refl 26172
law 26196
subst 26175 26171 26069 26195 26197
+ 17 19324
+ 10188 25
= 26199 26200
spec 25379 19257 25380
spec 26201 26155 26202
subst 26170 26172 26070 26198 26203
refl 26166
law 26205
subst 26169 26165 26070 26204 26206
+ 17 7364
+ 7363 25
= 26208 26209
spec 25379 64 25380
spec 26210 26156 26211
subst 26164 26166 26071 26207 26212
+ 7373 26148
+ 5 26214
+ 8425 26151
+ 17 26216
= 26217 25
= 26216 1
+ 7373 26147
+ 64 26220
+ 8425 26150
+ 7363 26222
= 26223 7364
= 26222 1
+ 7373 25889
+ 19257 26226
+ 8425 25891
+ 10188 26228
= 26229 19324
= 26228 1
+ 7373 25731
+ 25728 26232
+ 8425 25751
+ 25748 26234
= 26235 25775
spec 25796 25731 25797
refl 26233
law 26238
subst 26236 26232 26154 26237 26239
+ 8425 25775
+ 25748 8426
= 26241 26242
+ 19267 8
+ 19267 1
+ 5 26245
= 26244 26246
all 26247
spec 34 7373 3258
spec 26248 25728 26249
spec 26243 25731 26250
subst 26231 26233 26155 26240 26251
refl 26227
law 26253
subst 26230 26226 26155 26252 26254
+ 8425 19324
+ 10188 8426
= 26256 26257
spec 26248 19257 26249
spec 26258 25889 26259
subst 26225 26227 26156 26255 26260
refl 26221
law 26262
subst 26224 26220 26156 26261 26263
+ 8425 7364
+ 7363 8426
= 26265 26266
spec 26248 64 26249
spec 26267 26147 26268
subst 26219 26221 26157 26264 26269
refl 26215
law 26271
subst 26218 26214 26157 26270 26272
+ 26073 1
+ 17 8426
= 26274 26275
spec 11571 7373 11572
spec 26276 26148 26277
subst 26153 26215 26158 26273 26278
subst 26153 26158 26071 26213 26279
* 51 25785
* 26140 25785
+ 26281 26282
* 51 26073
* 26143 26073
+ 26284 26285
= 26286 1
+ 25785 26282
+ 26073 26285
= 26289 26274
= 26285 1
+ 19257 25731
+ 26027 26292
+ 10188 25751
+ 26029 26294
= 26295 1
+ 25728 26292
+ 64 26297
+ 25748 26294
+ 7363 26299
= 26300 7364
+ 25748 19324
+ 10188 25775
= 26302 26303
+ 25833 1
+ 5 26305
= 25836 26306
all 26307
spec 34 25728 3258
spec 26308 19257 26309
spec 26304 25731 26310
refl 26298
law 26312
subst 26301 26297 26147 26311 26313
spec 26032 26292 26033
subst 26296 26298 26148 26314 26315
* 2749 25785
+ 26037 26317
* 5 26073
* 9900 26073
+ 26319 26320
= 26321 1
+ 26027 26317
+ 26029 26320
= 26324 26030
= 26320 1
* 2749 5
* 2749 7373
+ 26327 26328
* 9900 8425
+ 10242 26330
= 26331 1
+ 19257 26328
+ 10188 26330
= 26334 19324
= 26330 1
* 112 7373
* 1 26337
* 127 8425
* 5 26339
= 26340 59
= 26339 1
* 419 112
* 9887 127
= 26344 5915
refl 26343
law 26346
subst 26345 419 7373 11372 26347
= 1 26344
* 9887 1
* 127 324
= 26350 26351
spec 19743 17 19744
spec 26352 112 26353
subst 26349 26343 26337 26354 26347
subst 26342 26343 25921 26348 26355
subst 26342 25921 25730 25929 26356
refl 26338
law 26358
subst 26341 26337 25730 26357 26359
* 9900 1
* 5 5277
= 26361 26362
spec 85 112 10800
spec 26363 7373 26364
subst 26336 26338 25731 26360 26365
refl 26333
law 26367
subst 26335 26328 25731 26366 26368
+ 1 26330
= 26331 26370
= 10242 1
* 1 148
= 10232 59
spec 11370 5 11371
refl 26373
law 26376
subst 26374 148 2812 26375 26377
spec 26363 5 26364
subst 26372 26373 19257 26378 26379
refl 26329
law 26381
subst 26371 26327 19257 26380 26382
subst 26332 26333 26292 26369 26383
* 9900 25
+ 10242 26361
= 26385 26386
* 9904 8
* 9904 5
+ 26389 10243
= 26388 26390
all 26391
spec 74 2749 3258
spec 26392 5 26393
spec 26387 7373 26394
subst 26326 26329 26292 26384 26395
refl 26323
law 26397
subst 26325 26317 26292 26396 26398
+ 1 26320
= 26321 26400
refl 26318
law 26402
subst 26401 26037 26027 26042 26403
subst 26322 26323 26293 26399 26404
* 26143 1
+ 59 26361
= 26406 26407
spec 79 2749 11379
spec 26408 25785 26409
subst 26291 26318 26293 26405 26410
subst 26291 26293 26148 26316 26411
refl 26288
law 26413
subst 26290 26282 26148 26412 26414
+ 1 26285
= 26286 26416
= 26284 1
* 51 7373
+ 233 26419
* 51 8425
+ 9349 26421
= 26422 1
+ 5 26419
+ 17 26421
= 26425 25
spec 56 7373 3258
refl 26424
law 26428
subst 26426 26419 7373 26427 26429
+ 1 26421
= 26422 26431
refl 26420
law 26433
subst 26432 233 5 20043 26434
subst 26423 26424 25785 26430 26435
* 51 25
+ 9349 55
= 26437 26438
spec 19899 5 19900
spec 26439 7373 26440
subst 26418 26420 25785 26436 26441
refl 26283
law 26443
subst 26417 26281 25785 26442 26444
subst 26287 26288 26149 26415 26445
* 26144 1
+ 55 26406
= 26447 26448
spec 10944 26140 10945
spec 26449 25785 26450
subst 26146 26283 26149 26446 26451
subst 26146 26149 26071 26280 26452
* 26141 516
* 26144 25724
= 26455 26447
refl 26454
law 26457
subst 26456 516 25785 26049 26458
* 1 25724
= 25725 26460
= 737 1
+ 26140 51
+ 26143 51
= 26464 1
+ 51 2749
+ 1 26466
spec 11408 2749 11410
+ 2749 51
+ 1 26469
+ 9900 51
+ 5 26471
= 26472 8
+ 9900 1
+ 1 9900
= 26474 26475
spec 15 2749 3258
spec 26476 51 26477
refl 26470
law 26479
subst 26473 26469 26466 26478 26480
+ 26143 1
+ 5 26474
= 26482 26483
spec 22 2749 11420
spec 26484 51 26485
subst 26465 26470 26467 26481 26486
subst 26465 26467 26141 26468 26487
s 26140
= 1 26464
+ 26140 0
s 26491
+ 26143 0
s 26493
= 26494 193
add0 26140
law 26496
refl 26492
law 26498
subst 26495 26491 26140 26497 26499
addS 26140 0
law 26501
subst 26465 26492 26489 26500 26502
refl 26463
law 26504
subst 26490 26463 26489 26503 26505
= 737 193
= 639 1
* 3293 1
* 11306 5
= 26510 1
+ 55 324
+ 233 10215
= 26513 1
+ 1 324
+ 5 10215
= 26516 8
spec 11370 1 11371
refl 26515
law 26519
subst 26517 324 2749 26518 26520
+ 1 10215
= 26513 26522
refl 26512
law 26524
subst 26523 55 1 20413 26525
subst 26514 26515 26140 26521 26526
* 11306 1
+ 55 5277
= 26528 26529
spec 10944 112 10945
spec 26530 1 26531
subst 26511 26512 26140 26527 26532
= 639 64
refl 374
law 26535
subst 26534 369 3293 3317 26536
subst 26508 26509 26140 26533 26537
refl 515
law 26539
subst 26507 374 26140 26538 26540
subst 26462 26489 26463 26506 26541
subst 26462 26463 26141 26488 26542
refl 517
law 26544
subst 26461 515 26141 26543 26545
subst 26139 26454 26142 26459 26546
subst 26139 26142 26071 26453 26547
refl 518
law 26549
subst 26138 517 26071 26548 26550
subst 25727 26072 25736 26137 26551
subst 25727 25736 522 26067 26552
gen 26553
gen 26554
gen 26555
gen 26556
mp 527 25723 26557
intro 26558
imp 494 24587
all 26560
imp 26561 89
all 26562
imp 26563 89
imp 204 26564
all 26565
spec 26565 1 3258
spec 92 1 3258
mp 92 26567 26568
intro 26569
imp 373 24587
all 26571
imp 26572 89
all 26573
imp 26574 89
imp 450 26575
imp 26565 26576
all 26577
imp 1230 505
all 26579
imp 26580 89
all 26581
imp 26582 89
imp 97 26583
ind 26565
* 6 112
s 26586
* 26587 1
* 253 0
s 26589
= 26588 26590
imp 26591 89
all 26592
imp 26593 89
imp 1230 26594
all 26595
spec 26581 0 3258
spec 181 1 3258
imp 97 186
imp 251 26599
all 22165
spec 125 193 3258
spec 26601 0 26602
spec 26600 1 26603
mp 1230 26604 3258
mp 97 26605 16299
mp 180 26598 26606
intro 26607
dne 26608
intro 26609
gen 26610
mp 26596 26597 26611
intro 26612
intro 26613
mp 26584 26585 26614
spec 23840 5 23841
mp 102 26616 23843
mp 450 26617 3258
mp 204 3258 26618
* 23344 17
s 26620
= 24597 26621
imp 26622 89
all 26623
imp 26624 89
imp 17292 26625
all 26626
imp 26627 89
all 26628
imp 26629 89
* 455 5
= 26631 24759
imp 26632 89
all 26633
imp 26634 89
imp 26635 89
all 26636
* 585 5
= 26638 24770
imp 26639 89
all 26640
imp 26641 89
imp 26642 89
all 26643
imp 26644 89
imp 3266 26645
imp 17115 26646
imp 23342 26647
imp 23335 26648
imp 4022 23392
imp 315 26650
all 26651
* 756 5
s 24795
= 26653 26654
imp 26655 89
all 26656
imp 26657 89
imp 26658 89
all 26659
imp 26660 89
imp 450 26661
imp 16035 26662
imp 26652 26663
imp 23388 26664
all 26665
= 302 590
imp 26667 89
all 26668
imp 26669 89
= 59 761
imp 26671 89
all 26672
imp 26673 89
imp 434 26674
imp 315 26675
all 26676
* 789 5
* 22680 1
s 26679
= 26678 26680
imp 26681 89
all 26682
imp 26683 89
imp 26684 89
all 26685
imp 26686 89
imp 450 26687
imp 446 26688
imp 26677 26689
imp 26670 26690
all 26691
all 26692
spec 471 112 3258
spec 26693 17 26694
spec 26666 17 26695
spec 26649 5 26696
mp 430 26697 3258
mp 442 26698 3258
mp 15687 26699 15708
mp 811 26700 3258
= 7 634
imp 26702 89
all 26703
imp 26704 89
* 24899 17
s 26706
= 24931 26707
imp 26708 89
all 26709
imp 26710 89
imp 26705 26711
all 26712
imp 26713 89
all 26714
imp 26715 89
= 7 844
imp 26717 89
all 26718
imp 26719 89
* 23593 1
* 23624 17
s 26722
= 26721 26723
imp 26724 89
all 26725
imp 26726 89
imp 26720 26727
all 26728
imp 26729 89
all 26730
imp 26731 89
* 127 26707
+ 26733 17
* 24899 26734
s 26735
= 24931 26736
imp 26737 89
all 26738
imp 26739 89
imp 26705 26740
all 26741
* 17 24759
+ 26743 1
spec 26730 26744 3258
* 789 1
= 26746 5
imp 26747 89
all 26748
imp 26749 89
s 25004
* 24646 26751
* 112 26751
+ 26753 5
* 23344 26754
s 26755
= 1 26736
* 24899 1
s 26758
* 127 26759
+ 26760 1
* 24899 26761
s 26762
* 24901 26759
= 26763 26764
* 23624 1
s 26766
* 5 26767
+ 26768 1
* 23624 26769
s 26770
* 23624 5
s 26772
* 26773 26767
= 26771 26774
all 26775
spec 482 23344 3258
spec 26776 112 26777
spec 26765 5 26778
refl 26756
law 26780
subst 26757 26756 26752 26779 26781
imp 8609 89
* 24901 26707
= 24931 26784
imp 26785 89
all 26786
imp 26787 89
* 23624 435
s 26789
= 26746 26790
imp 26791 89
all 26792
imp 26793 89
* 26790 5
= 26746 26795
imp 26796 89
all 26797
imp 26798 89
imp 26794 26799
= 24851 17
imp 26801 89
all 26802
imp 26803 89
= 24851 69
imp 26805 89
all 26806
imp 26807 89
imp 26804 26808
all 26809
* 193 583
s 26811
spec 335 26812 3258
spec 26810 24646 26813
spec 26800 26751 26814
= 7 435
imp 26816 89
all 26817
imp 26818 89
= 26721 26790
imp 26820 89
all 26821
imp 26822 89
imp 24928 26823
spec 26824 1 3258
spec 209 127 24541
spec 338 1 3258
spec 337 127 26827
mp 26705 26828 3258
mp 11773 26826 26829
mp 26783 26830 3258
mp 26819 26825 26831
mp 24935 26815 26832
mp 26788 3258 26833
intro 26834
* 23624 112
s 26836
* 26790 26837
= 26721 26838
imp 26839 89
all 26840
imp 26841 89
subst 3691 1 127 3258 3697
* 844 761
s 26844
* 26845 1
= 26846 5
imp 26847 89
all 26848
imp 26849 89
* 26751 24646
= 1 26784
* 24901 1
* 1 24901
= 26853 26854
spec 66 24646 3258
spec 26855 26751 26856
refl 26752
law 26858
subst 26852 26752 26851 26857 26859
* 22650 1
= 26861 26707
imp 26862 89
all 26863
imp 26864 89
= 26846 26837
imp 26866 89
all 26867
imp 26868 89
* 26837 5
= 26846 26870
imp 26871 89
all 26872
imp 26873 89
imp 26869 26874
* 938 794
s 26876
* 26877 1
= 26878 17
imp 26879 89
all 26880
imp 26881 89
= 26878 69
imp 26883 89
all 26884
imp 26885 89
imp 26882 26886
all 26887
spec 335 22621 3258
spec 26888 26751 26889
spec 26875 24646 26890
* 22621 17
= 26892 26751
spec 26863 17 3258
mp 26893 26894 3258
intro 26895
mp 26865 26891 26896
subst 26850 26851 26752 26860 26897
subst 26842 127 1 26843 26898
mp 26788 3258 26899
intro 26900
mp 26783 26835 26901
intro 26902
dne 26903
subst 26750 26752 26756 26782 26904
intro 26905
gen 26906
mp 26742 26745 26907
intro 26908
mp 26732 3258 26909
intro 26910
gen 26911
mp 26634 3258 26912
intro 26913
dne 26914
mp 26716 3258 26915
intro 26916
gen 26917
mp 26637 26701 26918
intro 26919
dne 26920
mp 26630 3258 26921
intro 26922
gen 26923
mp 26563 26619 26924
intro 26925
dne 26926
intro 26927
intro 26928
gen 26929
mp 26578 26615 26930
mp 26566 26570 26931
intro 26932
intro 26933
gen 26934
gen 26935
mp 514 26559 26936
intro 26937
s 148
* 17 26939
+ 26940 5
* 112 26941
s 26942
= 26943 1
* 17 17
* 5 26945
* 1 26946
+ 10777 7363
+ 26947 26948
+ 51 26949
s 419
* 26951 26939
= 1 26952
= 26952 1
+ 51 7363
+ 51 10777
* 26955 26956
+ 51 7373
+ 51 2812
* 26958 26959
= 26960 1
+ 26947 7363
+ 26956 26962
* 5 25730
+ 26964 7373
+ 26959 26965
= 26966 1
+ 10777 26962
+ 51 26968
+ 2812 26965
+ 51 26970
= 26971 302
+ 26964 1
+ 2812 26973
+ 26964 10793
= 26974 26975
+ 10187 8
+ 5 11566
= 26977 26978
all 26979
spec 34 10777 3258
spec 26980 26947 26981
spec 26976 7363 26982
refl 26969
law 26984
subst 26972 26968 26949 26983 26985
+ 26959 1
+ 51 10793
= 26987 26988
spec 13007 10777 13008
spec 26989 26962 26990
subst 26967 26969 26950 26986 26991
* 51 26956
* 7363 26956
+ 26993 26994
* 51 26959
* 7373 26959
+ 26996 26997
= 26998 1
+ 26956 26994
+ 26959 26997
= 27001 26987
= 26997 1
+ 7363 26947
+ 1 7373
= 7378 27005
spec 15 7363 3258
spec 27006 26947 27007
* 7363 10777
+ 25986 27009
* 7373 51
* 7373 2812
+ 27011 27012
= 27013 1
+ 7363 27009
+ 7373 27012
= 27016 7378
= 27012 1
* 1 26945
* 5 27019
* 5 25729
* 17 27021
= 27022 1
* 64 26945
spec 19962 26945 19963
* 59 26945
* 69 25729
* 1 25729
= 27027 27028
refl 27026
law 27030
subst 27029 59 64 19998 27031
= 1 27027
spec 84 26945 20003
subst 27033 27026 27020 27034 27031
subst 27023 27026 27024 27032 27035
subst 27023 27024 26947 27025 27036
* 17 10777
* 5 27038
* 112 2812
* 17 27040
= 27041 70
= 27040 1
* 10777 17
spec 10799 17 10801
* 70 17
* 148 112
= 27047 2749
refl 27046
law 27049
subst 27048 70 10777 10806 27050
= 1 27047
spec 10197 17 10811
subst 27052 27046 27038 27053 27050
subst 27043 27046 27044 27051 27054
subst 27043 27044 27019 27045 27055
refl 27039
law 27057
subst 27042 27038 27019 27056 27058
spec 10194 10777 10200
subst 27018 27039 27020 27059 27060
subst 27018 27020 26947 27037 27061
refl 27015
law 27063
subst 27017 27009 26947 27062 27064
+ 1 27012
= 27013 27066
spec 53 7363 3258
refl 27010
law 27069
subst 27067 25986 7363 27068 27070
subst 27014 27015 27004 27065 27071
* 7373 302
+ 27011 10192
= 27073 27074
* 8425 8
* 8425 5
+ 27077 12205
= 27076 27078
all 27079
spec 74 7363 3258
spec 27080 51 27081
spec 27075 10777 27082
subst 27003 27010 27004 27072 27083
subst 27003 27004 26962 27008 27084
refl 27000
law 27086
subst 27002 26994 26962 27085 27087
+ 1 26997
= 26998 27089
= 26996 1
* 51 10777
+ 6549 27092
* 51 2812
+ 6549 27094
= 27095 1
+ 51 27092
+ 51 27094
= 27098 302
spec 56 10777 3258
refl 27097
law 27101
subst 27099 27092 10777 27100 27102
+ 1 27094
= 27095 27104
refl 27093
law 27106
subst 27105 6549 51 6550 27107
subst 27096 27097 26956 27103 27108
* 51 302
+ 6549 55
= 27110 27111
spec 19899 51 19900
spec 27112 10777 27113
subst 27091 27093 26956 27109 27114
refl 26995
law 27116
subst 27090 26993 26956 27115 27117
subst 26999 27000 26963 27088 27118
* 26958 1
+ 55 10192
= 27120 27121
spec 10944 7363 10945
spec 27122 26956 27123
subst 26961 26995 26963 27119 27124
subst 26961 26963 26950 26992 27125
* 26955 473
* 26958 26939
= 27128 27120
= 26939 1
+ 10777 51
+ 1 2812
= 10793 27132
spec 15 10777 3258
spec 27133 51 27134
s 10777
+ 2812 51
= 1 27137
= 27137 1
+ 10777 0
s 27140
+ 2812 0
s 27142
= 27143 193
add0 10777
law 27145
refl 27141
law 27147
subst 27144 27140 10777 27146 27148
addS 10777 0
law 27150
subst 27139 27141 27136 27149 27151
refl 27131
law 27153
subst 27138 27131 27136 27152 27154
= 26939 193
refl 473
law 27157
subst 27156 70 10777 10806 27158
subst 27130 27136 27131 27155 27159
subst 27130 27131 26956 27135 27160
refl 27127
law 27162
subst 27129 473 26956 27161 27163
* 1 26939
= 26952 27165
= 26951 1
+ 7363 51
spec 27006 51 27007
s 7363
+ 7373 51
= 1 27171
= 27171 1
+ 7363 0
s 27174
+ 7373 0
s 27176
= 27177 193
add0 7363
law 27179
refl 27175
law 27181
subst 27178 27174 7363 27180 27182
addS 7363 0
law 27184
subst 27173 27175 27170 27183 27185
refl 27168
law 27187
subst 27172 27168 27170 27186 27188
= 26951 193
refl 478
law 27191
subst 27190 69 7363 10207 27192
subst 27167 27170 27168 27189 27193
subst 27167 27168 26955 27169 27194
refl 479
law 27196
subst 27166 478 26955 27195 27197
subst 26954 27127 26957 27164 27198
subst 26954 26957 26950 27126 27199
subst 26953 479 26950 27200 27197
+ 26949 51
+ 2812 7373
+ 26964 27203
+ 27204 51
= 27205 1
+ 51 26948
+ 26947 27207
+ 26964 302
+ 51 26973
= 27209 27210
* 17 25750
+ 27212 8
+ 27212 1
+ 5 27214
= 27213 27215
all 27216
spec 34 26947 3258
spec 27217 51 27218
spec 27211 26948 27219
+ 26948 51
+ 26947 27221
+ 27203 51
+ 26964 27223
= 27224 26973
= 27223 1
+ 10777 26955
+ 2812 302
= 27228 26988
spec 26980 51 26981
spec 27229 7363 27230
+ 10777 27168
+ 2812 27171
= 27233 10793
refl 27232
law 27235
subst 27234 27168 26955 27169 27236
+ 27203 1
+ 2812 7378
= 27238 27239
+ 10187 5
+ 27241 1
= 27242 26977
all 27243
spec 23 10777 3258
spec 27244 7363 27245
spec 27240 51 27246
subst 27226 27232 27227 27237 27247
subst 27226 27227 27207 27231 27248
refl 27222
law 27250
subst 27225 27221 27207 27249 27251
+ 27204 1
+ 26964 27238
= 27253 27254
+ 27212 5
+ 27256 1
= 27257 27213
all 27258
spec 23 26947 3258
spec 27259 26948 27260
spec 27255 51 27261
subst 27206 27222 27208 27252 27262
subst 27206 27208 26950 27220 27263
s 26949
= 1 27205
+ 26949 0
s 27267
+ 27204 0
s 27269
= 27270 193
add0 26949
law 27272
refl 27268
law 27274
subst 27271 27267 26949 27273 27275
addS 26949 0
law 27277
subst 27206 27268 27265 27276 27278
refl 27202
law 27280
subst 27266 27202 27265 27279 27281
= 26943 193
= 26942 1
* 1 7363
+ 27285 5
+ 1 27286
* 17 27287
* 5 7373
+ 27289 17
+ 5 27290
* 112 27291
= 27292 1
* 17 27286
+ 70 27294
* 112 27290
+ 148 27296
= 27297 1
+ 10777 27294
+ 2812 27296
= 27300 10793
= 27296 1
* 17 27285
+ 27303 69
* 112 27289
+ 27305 419
= 27306 1
+ 26947 69
+ 26964 419
= 27309 26973
refl 27308
law 27311
subst 27310 69 7363 10207 27312
+ 1 419
= 27306 27314
= 27305 1
* 17 7363
* 1 27317
* 5 26337
= 27319 59
= 26337 1
* 7363 17
spec 10194 17 10200
* 69 17
= 26343 2749
refl 27324
law 27326
subst 27325 69 7363 10207 27327
= 1 26343
spec 10214 17 10221
subst 27329 27324 27317 27330 27327
subst 27321 27324 27322 27328 27331
subst 27321 27322 26946 27323 27332
refl 27318
law 27334
subst 27320 27317 26946 27333 27335
* 10777 7363
spec 10799 7363 10801
* 70 7363
* 148 7373
= 27340 25728
refl 27339
law 27342
subst 27341 70 10777 10806 27343
= 1 27340
spec 10197 7363 10811
subst 27345 27339 27303 27346 27343
subst 27316 27339 27337 27344 27347
subst 27316 27337 27318 27338 27348
subst 27316 27318 26947 27336 27349
refl 27304
law 27351
subst 27315 27303 26947 27350 27352
subst 27307 27308 26962 27313 27353
+ 27289 1
* 112 27355
+ 27305 324
= 27356 27357
spec 10831 27285 10832
spec 27358 5 27359
subst 27302 27304 26962 27354 27360
refl 27299
law 27362
subst 27301 27294 26962 27361 27363
+ 1 27296
= 27297 27365
refl 27295
law 27367
subst 27366 70 10777 10806 27368
subst 27298 27299 26968 27364 27369
spec 10827 27286 10833
subst 27293 27295 26968 27370 27371
subst 27293 26968 26949 26983 27372
= 26942 324
= 26941 1
+ 27286 1
+ 27290 5
= 27377 1
+ 27285 13
+ 27289 8
+ 5 27355
= 27380 27381
* 17 8425
+ 27383 8
+ 27383 1
+ 5 27385
= 27384 27386
all 27387
spec 34 27285 3258
spec 27388 1 27389
spec 27382 5 27390
+ 27285 8
+ 27289 18
= 27393 27355
refl 27392
law 27395
subst 27394 8 13 25337 27396
+ 27290 1
+ 27289 25
= 27398 27399
+ 27383 5
+ 27401 1
= 27402 27384
all 27403
spec 23 27285 3258
spec 27404 5 27405
spec 27400 1 27406
subst 27378 27392 27379 27397 27407
subst 27378 27379 27287 27391 27408
= 26941 13
= 26940 1
* 5 26956
* 17 26959
= 27413 1
+ 5 27285
spec 24560 27285 24561
* 5 10777
+ 2844 27417
* 17 2812
+ 11309 27419
= 27420 1
+ 5 27417
+ 17 27419
= 27423 25
= 27419 1
* 64 17
spec 19962 17 19963
* 59 17
* 69 112
= 27429 2749
refl 27428
law 27431
subst 27430 59 64 19998 27432
= 1 27429
spec 84 17 20003
subst 27434 27428 27417 27435 27432
subst 27425 27428 27426 27433 27436
subst 27425 27426 27285 27427 27437
refl 27422
law 27439
subst 27424 27417 27285 27438 27440
+ 1 27419
= 27420 27442
refl 27418
law 27444
subst 27443 2844 5 11593 27445
subst 27421 27422 27415 27441 27446
spec 11599 10777 11602
subst 27414 27418 27415 27447 27448
subst 27414 27415 27286 27416 27449
= 26940 70
refl 474
law 27452
subst 27451 473 26956 27161 27453
subst 27411 27412 27286 27450 27454
refl 475
law 27456
subst 27410 474 27286 27455 27457
subst 27375 27376 27287 27409 27458
refl 476
law 27460
subst 27374 475 27287 27459 27461
subst 27284 27288 26949 27373 27462
refl 477
law 27464
subst 27283 476 26949 27463 27465
subst 26944 27265 27202 27282 27466
subst 26944 27202 26950 27264 27467
subst 26944 26950 479 27201 27468
gen 27469
gen 27470
gen 27471
mp 483 26938 27472
intro 27473
* 14558 5
* 22621 1
s 27476
= 27475 27477
imp 27478 89
all 27479
imp 27480 89
imp 27481 89
all 27482
imp 27483 89
= 58 435
imp 27485 89
all 27486
spec 23341 193 3258
spec 306 1 3258
mp 306 27488 27489
imp 706 186
imp 23223 27491
spec 26601 17 26602
spec 27492 112 27493
+ 193 5
= 27495 17
spec 492 5 3258
+ 6 17
= 27498 1
+ 51 13
+ 168 5
= 1 27501
= 27501 1
+ 14021 5
= 27504 1
+ 51 18
= 27506 302
refl 11407
law 27508
subst 27507 8 13 25337 27509
+ 14021 1
+ 51 25
= 27511 27512
spec 13007 5 13008
spec 27513 1 27514
subst 27505 11407 27500 27510 27515
= 27501 13
= 168 1
+ 5 51
spec 24560 51 24561
= 1 14026
= 14026 1
s 14115
= 14031 193
refl 27523
law 27525
subst 27524 14115 5 17646 27526
addS 5 0
law 27528
subst 27522 27523 6 27527 27529
refl 27519
law 27531
subst 27521 27519 6 27530 27532
subst 27518 27519 10940 27520 27533
refl 7
law 27535
subst 27517 6 10940 27534 27536
subst 27503 13005 27500 27516 27537
subst 27502 7 27500 27538 27536
+ 302 5
spec 13007 1 13008
spec 13006 5 27541
= 27498 42
= 6 1
spec 14 51 9738
= 1 27519
= 27519 1
s 14107
= 27523 193
refl 27548
law 27550
subst 27549 14107 1 14122 27551
addS 1 0
law 27553
subst 27547 27548 193 27552 27554
refl 15236
law 27556
subst 27546 15236 193 27555 27557
subst 27544 15236 302 27545 27558
refl 27495
law 27560
subst 27543 193 302 27559 27561
subst 27499 27540 27500 27542 27562
subst 27499 27500 7 27539 27563
subst 27499 7 17 3258 27564
mp 27496 27497 27565
intro 27566
mp 494 27494 27567
mp 1770 27568 3258
mp 3266 27490 27569
* 23483 5
s 26861
= 27571 27572
imp 27573 89
all 27574
imp 27575 89
imp 27576 89
all 27577
imp 27578 89
* 14558 1
* 14557 14557
* 14557 27581
s 27582
= 27580 27583
imp 27584 89
all 27585
= 302 14557
imp 27587 89
all 27588
imp 27589 89
spec 417 451 3258
spec 18004 435 18005
mp 17994 27592 18007
mp 23388 27593 3258
mp 27590 27591 27594
* 634 761
s 27596
* 27597 5
s 26846
= 27598 27599
imp 27600 89
all 27601
imp 27602 89
imp 27603 89
all 27604
imp 27605 89
* 632 23482
* 11269 27607
+ 27608 5
* 23483 27609
= 27610 27572
imp 27611 89
all 27612
imp 27613 89
* 369 14557
* 2471 27615
+ 27616 1
spec 27604 27617 3258
* 14558 27617
* 22621 27616
s 27620
= 27619 27621
spec 27612 27616 3258
= 27610 1
* 14558 27616
+ 27625 27580
* 23483 27608
+ 27627 27571
= 27628 1
+ 27625 27583
* 23482 23482
* 23482 27631
s 27632
+ 27627 27633
= 27634 1
* 584 27616
s 27636
+ 27625 27637
* 22559 27608
s 27639
+ 27627 27640
= 27641 1
+ 14558 584
* 27643 27616
s 27644
+ 23483 22559
* 27646 27608
s 27647
* 1 27608
s 27649
= 27648 27650
= 1 22650
= 22650 1
+ 369 168
* 27654 583
s 27655
+ 632 369
* 27657 590
s 27658
= 27659 1
+ 14557 584
s 27661
= 1 27646
+ 23483 1
+ 23482 1
s 27665
= 27664 27666
spec 11 14557 3258
spec 27667 584 27668
refl 27643
law 27670
subst 27663 27643 27662 27669 27671
= 27659 193
* 27657 1
+ 642 374
= 27674 27675
+ 634 5
* 27677 1
+ 18135 59
= 27678 27679
all 27680
spec 80 369 3258
spec 27681 168 27682
spec 27676 583 27683
refl 27656
law 27685
subst 27673 27655 27661 27684 27686
subst 27660 27662 27643 27672 27687
s 8614
= 22650 27689
s 1455
= 1 27657
addS 369 17
law 27693
refl 27654
law 27695
subst 27692 27654 27691 27694 27696
= 634 193
+ 632 112
= 1 27699
refl 1455
law 27701
subst 27700 1455 127 3258 27702
refl 632
law 27704
subst 27698 127 1455 27703 27705
subst 25307 27691 27654 27697 27706
refl 22621
law 27708
subst 27690 632 27654 27707 27709
subst 27653 27656 27643 27688 27710
subst 27652 22621 27643 27711 27709
refl 27645
law 27713
subst 27651 27643 22621 27712 27714
+ 27625 27636
s 27716
+ 27627 27639
s 27718
= 27719 193
= 1 27647
* 27646 1
* 23483 1
* 22559 1
+ 27723 27724
= 27722 27725
+ 27597 5
* 27727 1
* 27597 1
+ 27729 59
= 27728 27730
all 27731
spec 80 14558 3258
spec 27732 584 27733
spec 27726 27616 27734
refl 27644
law 27736
subst 27721 27644 27716 27735 27737
refl 27717
law 27739
subst 27720 27716 27644 27738 27740
addS 27625 27636
law 27742
subst 27642 27717 27645 27741 27743
subst 27642 27645 27621 27715 27744
+ 27627 193
= 27634 27746
= 1 27639
= 27639 1
* 168 2471
* 583 27615
* 27750 27751
* 590 27607
* 1 27753
= 27754 27632
* 369 11269
= 1 27756
= 27756 1
* 369 267
* 632 22302
= 27760 642
refl 27759
law 27762
subst 27761 267 583 3258 27763
+ 27289 2812
+ 7363 27765
+ 5 27766
= 1 27760
= 27760 1
+ 5 7363
* 3293 27770
* 11306 11297
= 27772 1
+ 27770 27765
+ 11297 1
+ 17 7378
= 27775 27776
spec 11571 7363 11572
spec 27777 27765 27778
* 51 27770
* 112 27770
+ 27780 27781
* 51 11297
* 127 11297
+ 27783 27784
= 27785 1
+ 27770 27781
+ 11297 27784
= 27788 27775
= 27784 1
+ 2812 27289
= 11566 11591
spec 15 2812 3258
spec 27792 27289 27793
* 112 7363
+ 148 27795
* 127 7373
+ 146 27797
= 27798 1
+ 2812 27795
+ 10187 27797
= 27801 11566
= 27797 1
* 5 419
* 17 9887
= 27805 70
refl 27804
law 27807
subst 27806 419 7373 11372 27808
* 2812 17
* 10187 1
* 17 5277
= 27811 27812
spec 10198 112 10199
spec 27813 17 27814
* 148 17
* 146 112
= 27817 2749
refl 27816
law 27819
subst 27818 148 2812 26375 27820
= 1 27817
* 146 1
* 127 70
= 27823 27824
spec 19743 5 19744
spec 27825 17 27826
subst 27822 27816 27795 27827 27820
subst 27803 27816 27810 27821 27828
subst 27803 27810 27804 27815 27829
subst 27803 27804 27289 27809 27830
refl 27800
law 27832
subst 27802 27795 27289 27831 27833
+ 1 27797
= 27798 27835
refl 27796
law 27837
subst 27836 148 2812 26375 27838
subst 27799 27800 27791 27834 27839
* 127 25
+ 146 5277
= 27841 27842
spec 5285 5 5286
spec 27843 7363 27844
subst 27790 27796 27791 27840 27845
subst 27790 27791 27765 27794 27846
refl 27787
law 27848
subst 27789 27781 27765 27847 27849
+ 1 27784
= 27785 27851
= 27783 1
* 51 7363
+ 233 27854
+ 9349 26419
= 27856 1
+ 5 27854
+ 17 26419
= 27859 25
spec 56 7363 3258
refl 27858
law 27862
subst 27860 27854 7363 27861 27863
+ 1 26419
= 27856 27865
refl 27855
law 27867
subst 27866 233 5 20043 27868
subst 27857 27858 27770 27864 27869
spec 26439 7363 26440
subst 27853 27855 27770 27870 27871
refl 27782
law 27873
subst 27852 27780 27770 27872 27874
subst 27786 27787 27774 27850 27875
spec 26530 27770 26531
subst 27773 27782 27774 27876 27877
subst 27773 27774 27767 27779 27878
* 3293 267
* 11306 22302
= 27881 26528
= 22302 1
* 14021 5
* 3293 17
= 27885 1
+ 233 69
+ 9349 419
= 27888 1
+ 5 69
+ 17 419
= 27891 25
refl 27890
law 27893
subst 27892 69 7363 10207 27894
= 27888 27314
refl 27887
law 27897
subst 27896 233 5 20043 27898
subst 27889 27890 27770 27895 27899
= 26509 26512
spec 10944 17 10945
spec 27901 5 27902
subst 27886 27887 27770 27900 27903
= 22302 10777
refl 267
law 27906
subst 27905 168 14021 14044 27907
subst 27883 27884 27770 27904 27908
refl 27880
law 27910
subst 27882 267 27770 27909 27911
* 1 22302
= 27760 27913
subst 27914 369 3293 3317 27763
subst 27769 27880 27771 27912 27915
subst 27769 27771 27767 27879 27916
subst 27768 27759 27767 27917 27763
* 14021 11562
* 3293 11564
= 27920 1
+ 7363 27289
+ 11562 27922
+ 7373 27383
+ 11564 27924
= 27925 1
+ 2812 27922
+ 5 27927
+ 10187 27924
+ 17 27929
= 27930 25
= 27929 1
+ 7363 27791
+ 10187 27383
+ 7373 27934
= 27935 7378
refl 27933
law 27937
subst 27936 27791 27765 27794 27938
+ 10187 7378
+ 7373 11566
= 27940 27941
+ 2403 8
+ 2403 1
+ 5 27944
= 27943 27945
all 27946
spec 34 2812 3258
spec 27947 7363 27948
spec 27942 27289 27949
subst 27932 27933 27766 27939 27950
refl 27928
law 27952
subst 27931 27927 27766 27951 27953
spec 11568 27922 11573
subst 27926 27928 27767 27954 27955
* 51 11562
* 17 11562
+ 27957 27958
* 51 11564
* 112 11564
+ 27960 27961
= 27962 1
+ 11562 27958
+ 11564 27961
= 27965 11565
= 27961 1
+ 69 27419
* 112 10187
+ 419 27969
= 27970 1
+ 7363 27419
+ 7373 27969
= 27973 7378
= 27969 1
* 7363 112
spec 10194 112 10200
* 419 127
= 27978 5915
refl 27429
law 27980
subst 27979 69 7363 10207 27981
= 1 27978
spec 10214 112 10221
subst 27983 27429 27419 27984 27981
subst 27975 27429 27976 27982 27985
subst 27975 27976 27289 27977 27986
refl 27972
law 27988
subst 27974 27419 27289 27987 27989
+ 1 27969
= 27970 27991
refl 27968
law 27993
subst 27992 69 7363 10207 27994
subst 27971 27972 27922 27990 27995
* 112 25
+ 419 324
= 27997 27998
spec 10831 5 10832
spec 27999 2812 28000
subst 27967 27968 27922 27996 28001
refl 27964
law 28003
subst 27966 27958 27922 28002 28004
+ 1 27961
= 27962 28006
= 27960 1
+ 233 27094
* 51 10187
+ 9349 28010
= 28011 1
+ 5 27094
+ 17 28010
= 28014 25
spec 56 2812 3258
refl 28013
law 28017
subst 28015 27094 2812 28016 28018
+ 1 28010
= 28011 28020
refl 28009
law 28022
subst 28021 233 5 20043 28023
subst 28012 28013 11562 28019 28024
spec 26439 2812 26440
subst 28008 28009 11562 28025 28026
refl 27959
law 28028
subst 28007 27957 11562 28027 28029
subst 27963 27964 27923 28005 28030
spec 27901 11562 27902
subst 27921 27959 27923 28031 28032
subst 27921 27923 27767 27956 28033
* 14021 2471
* 3293 11269
= 28036 26509
= 11269 1
* 3293 5
* 11306 17
= 28040 1
+ 233 148
+ 9349 146
= 28043 1
+ 5 148
+ 17 146
= 28046 25
refl 28045
law 28048
subst 28047 148 2812 26375 28049
+ 1 146
= 28043 28051
refl 28042
law 28053
subst 28052 233 5 20043 28054
subst 28044 28045 11562 28050 28055
spec 26530 5 26531
subst 28041 28042 11562 28056 28057
= 11269 10777
refl 2471
law 28060
subst 28059 369 3293 3317 28061
subst 28038 28039 11562 28058 28062
refl 28035
law 28064
subst 28037 2471 11562 28063 28065
* 1 11269
= 27756 28067
refl 27750
law 28069
subst 28068 168 14021 14044 28070
subst 27758 28035 27919 28066 28071
subst 27758 27919 27767 28034 28072
subst 27758 27767 27759 27918 28073
subst 27758 27759 14557 27764 28074
subst 27757 27750 14557 28075 28070
* 23482 1
= 28077 27632
= 1 27753
= 27753 1
* 583 369
* 28081 14557
* 590 632
* 28083 23482
* 1 23482
= 28084 28085
spec 8615 369 8616
refl 28082
law 28088
subst 28086 28081 14557 28087 28089
= 1 28084
* 28083 1
* 590 642
= 28092 28093
spec 13710 369 13711
spec 28094 14557 28095
subst 28091 28082 27751 28096 28089
subst 28080 28082 27581 28090 28097
refl 27751
law 28099
subst 28079 27751 27581 28098 28100
refl 27582
law 28102
subst 28078 27581 27751 28101 28103
subst 27755 14557 27750 28076 28104
* 11269 1
* 22559 28106
* 27756 8613
= 28107 28108
* 22605 59
* 639 11989
= 28110 28111
all 28112
* 9263 59
* 1376 70
= 28114 28115
all 28116
all 28117
spec 425 168 3258
spec 28118 583 28119
spec 28113 2471 28120
spec 28109 27615 28121
subst 27749 27752 27582 28105 28122
refl 27636
law 28124
subst 27748 27636 27582 28123 28125
refl 27630
law 28127
subst 27747 27582 27636 28126 28128
subst 27635 27638 27621 27745 28129
+ 27627 1
= 27628 28131
refl 27626
law 28133
subst 28132 27580 27583 3258 28134
subst 27629 27630 27621 28130 28135
+ 27608 1
* 23483 28137
+ 27627 27723
= 28138 28139
* 27597 8
+ 27598 27729
= 28141 28142
all 28143
spec 74 14558 3258
spec 28144 27616 28145
spec 28140 1 28146
subst 27624 27626 27621 28136 28147
mp 27622 27623 28148
intro 28149
mp 27614 27618 28150
intro 28151
mp 27606 3258 28152
intro 28153
gen 28154
mp 27586 27595 28155
intro 28156
dne 28157
mp 27579 3258 28158
intro 28159
gen 28160
mp 27487 27570 28161
intro 28162
dne 28163
mp 27484 3258 28164
intro 28165
gen 28166
mp 449 3258 28167
intro 28168
dne 28169
intro 28170
intro 28171
intro 28172
intro 28173
gen 28174
gen 28175
gen 28176
gen 28177
mp 472 27474 28178
intro 28179
* 9887 69
= 28181 1
* 112 83
* 112 69
* 127 28184
= 28185 1
* 112 19961
* 146 148
= 1 28188
spec 27825 70 27826
refl 421
law 28191
subst 28189 421 28187 28190 28192
= 28185 5277
= 28184 1
* 17 148
= 1 28196
= 28196 1
= 28196 70
refl 19961
law 28200
subst 28199 70 10777 10806 28201
subst 28198 27417 27285 27438 28202
subst 28197 19961 27285 28203 28201
* 17 64
= 27795 1
* 1 69
= 27804 59
refl 28207
law 28209
subst 28208 69 7363 10207 28210
* 10777 5
spec 10799 5 10801
* 70 5
= 27816 10777
refl 28214
law 28216
subst 28215 70 10777 10806 28217
= 1 27816
spec 10197 5 10811
subst 28219 28214 28205 28220 28217
subst 28206 28214 28212 28218 28221
subst 28206 28212 28207 28213 28222
subst 28206 28207 27285 28211 28223
= 28184 324
refl 83
law 28226
subst 28225 59 64 19998 28227
subst 28195 28205 27285 28224 28228
subst 28195 27285 19961 28204 28229
refl 28183
law 28231
subst 28194 83 19961 28230 28232
subst 28186 28187 421 28193 28233
spec 26352 59 26353
subst 28182 28183 421 28234 28235
gen 28236
gen 28237
gen 28238
gen 28239
mp 426 28180 28240
intro 28241
spec 408 1 3258
mp 315 28243 3258
* 17 26945
s 28245
= 1403 28246
imp 28247 89
all 28248
imp 28249 89
s 59
* 6 28251
= 28252 412
spec 28248 28251 3258
s 64
* 193 28255
* 1 1
* 1 28257
s 28258
= 28256 28259
subst 5982 5 193 3258 5990
* 6 5
s 28262
* 14790 28263
= 28264 1
+ 28257 28258
+ 28257 28266
+ 28257 28267
+ 1 28268
+ 1 28269
+ 1 28270
+ 51 28271
+ 51 28272
* 193 193
* 193 28274
s 28275
* 6 6
* 6 28277
s 28278
= 1 28279
= 28279 1
+ 28272 51
+ 410 411
+ 410 28283
+ 410 28284
+ 5 28285
+ 5 28286
+ 5 28287
+ 51 28288
+ 28289 51
= 28290 1
+ 28271 51
+ 51 28292
+ 28288 51
+ 51 28294
= 28295 302
= 28294 1
+ 51 28270
+ 1 28298
spec 11408 28270 11410
+ 28270 51
+ 1 28301
+ 28287 51
+ 5 28303
= 28304 8
= 28303 1
+ 51 28269
+ 1 28307
spec 11408 28269 11410
+ 28269 51
+ 1 28310
+ 28286 51
+ 5 28312
= 28313 8
= 28312 1
+ 51 28268
+ 1 28316
spec 11408 28268 11410
+ 28268 51
+ 1 28319
+ 28285 51
+ 5 28321
= 28322 8
= 28321 1
+ 51 28267
+ 28257 28325
+ 410 302
+ 410 1
+ 51 28328
= 28327 28329
+ 26945 8
+ 26945 1
+ 5 28332
= 28331 28333
all 28334
spec 34 28257 3258
spec 28335 51 28336
spec 28330 28267 28337
+ 28267 51
+ 28257 28339
+ 28284 51
+ 410 28341
= 28342 28328
= 28341 1
+ 51 28266
+ 28257 28345
spec 28330 28266 28337
+ 28266 51
+ 28257 28348
+ 28283 51
+ 410 28350
= 28351 28328
= 28350 1
+ 51 28258
+ 28257 28354
spec 28330 28258 28337
+ 28258 51
+ 28257 28357
+ 411 51
+ 410 28359
= 28360 28328
+ 411 1
+ 1 411
= 28362 28363
spec 15 28258 3258
spec 28364 51 28365
refl 28358
law 28367
subst 28361 28357 28354 28366 28368
+ 28283 1
+ 410 28362
= 28370 28371
+ 26945 5
+ 28373 1
= 28374 28331
all 28375
spec 23 28257 3258
spec 28376 28258 28377
spec 28372 51 28378
subst 28353 28358 28355 28369 28379
subst 28353 28355 28345 28356 28380
refl 28349
law 28382
subst 28352 28348 28345 28381 28383
+ 28284 1
+ 410 28370
= 28385 28386
spec 28376 28266 28377
spec 28387 51 28388
subst 28344 28349 28346 28384 28389
subst 28344 28346 28325 28347 28390
refl 28340
law 28392
subst 28343 28339 28325 28391 28393
+ 28285 1
+ 410 28385
= 28395 28396
spec 28376 28267 28377
spec 28397 51 28398
subst 28324 28340 28326 28394 28399
subst 28324 28326 28316 28338 28400
refl 28320
law 28402
subst 28323 28319 28316 28401 28403
+ 28286 1
+ 5 28395
= 28405 28406
spec 22 28268 11420
spec 28407 51 28408
subst 28315 28320 28317 28404 28409
subst 28315 28317 28307 28318 28410
refl 28311
law 28412
subst 28314 28310 28307 28411 28413
+ 28287 1
+ 5 28405
= 28415 28416
spec 22 28269 11420
spec 28417 51 28418
subst 28306 28311 28308 28414 28419
subst 28306 28308 28298 28309 28420
refl 28302
law 28422
subst 28305 28301 28298 28421 28423
+ 28288 1
+ 5 28415
= 28425 28426
spec 22 28270 11420
spec 28427 51 28428
subst 28297 28302 28299 28424 28429
subst 28297 28299 28272 28300 28430
refl 28293
law 28432
subst 28296 28292 28272 28431 28433
+ 28289 1
+ 51 28425
= 28435 28436
spec 13007 28271 13008
spec 28437 51 28438
subst 28291 28293 28273 28434 28439
s 28272
= 1 28290
+ 28272 0
s 28443
+ 28289 0
s 28445
= 28446 193
add0 28272
law 28448
refl 28444
law 28450
subst 28447 28443 28272 28449 28451
addS 28272 0
law 28453
subst 28291 28444 28441 28452 28454
refl 28282
law 28456
subst 28442 28282 28441 28455 28457
= 28279 193
= 28278 1
+ 1 28257
+ 1 28461
+ 51 28462
* 302 28463
+ 5 410
+ 5 28465
+ 51 28466
* 10940 28467
= 28468 1
+ 1 28267
+ 28463 28470
+ 5 28284
+ 28467 28472
= 28473 1
+ 28462 28470
+ 51 28475
+ 28466 28472
+ 51 28477
= 28478 302
= 28477 1
+ 28461 28470
+ 1 28481
+ 28465 28472
+ 5 28483
= 28484 8
= 28483 1
+ 28257 28470
+ 1 28487
+ 410 28472
+ 5 28489
= 28490 8
+ 410 8
+ 5 28328
= 28492 28493
spec 28335 1 28336
spec 28494 28267 28495
refl 28488
law 28497
subst 28491 28487 28269 28496 28498
+ 28465 1
= 28500 28493
spec 22 28257 11420
spec 28501 28470 28502
subst 28486 28488 28270 28499 28503
refl 28482
law 28505
subst 28485 28481 28270 28504 28506
+ 28466 1
+ 5 28500
= 28508 28509
spec 22 28461 11420
spec 28510 28470 28511
subst 28480 28482 28271 28507 28512
refl 28476
law 28514
subst 28479 28475 28271 28513 28515
+ 28467 1
+ 51 28508
= 28517 28518
spec 13007 28462 13008
spec 28519 28470 28520
subst 28474 28476 28272 28516 28521
* 51 28463
* 1 28463
+ 28523 28524
* 51 28467
* 5 28467
+ 28526 28527
= 28528 1
+ 28463 28524
+ 28467 28527
= 28531 28517
= 28527 1
* 1 28462
+ 52 28534
* 5 28466
+ 2844 28536
= 28537 1
+ 1 28534
+ 5 28536
= 28540 8
= 28536 1
* 1 28461
+ 28257 28543
* 5 28465
+ 410 28545
= 28546 28328
* 5 8
+ 410 59
= 28548 28549
spec 73 1 10852
spec 28550 28257 28551
refl 28544
law 28553
subst 28547 28543 28266 28552 28554
spec 28550 28461 28551
subst 28542 28544 28267 28555 28556
refl 28539
law 28558
subst 28541 28534 28267 28557 28559
+ 1 28536
= 28537 28561
refl 28535
law 28563
subst 28562 52 1 10845 28564
subst 28538 28539 28470 28560 28565
spec 10851 28462 10853
subst 28533 28535 28470 28566 28567
refl 28530
law 28569
subst 28532 28524 28470 28568 28570
+ 1 28527
= 28528 28572
= 28526 1
* 51 28462
+ 6549 28575
* 51 28466
+ 6549 28577
= 28578 1
+ 51 28575
+ 51 28577
= 28581 302
= 28577 1
* 51 28461
+ 55 28584
* 51 28465
+ 233 28586
= 28587 1
+ 1 28584
+ 5 28586
= 28590 8
= 28586 1
* 51 28257
+ 55 28593
* 51 410
+ 233 28595
= 28596 1
+ 1 28593
+ 5 28595
= 28599 8
spec 56 28257 3258
refl 28598
law 28602
subst 28600 28593 28257 28601 28603
+ 1 28595
= 28596 28605
refl 28594
law 28607
subst 28606 55 1 20413 28608
subst 28597 28598 28461 28604 28609
spec 19899 1 19900
spec 19898 28257 28611
subst 28592 28594 28461 28610 28612
refl 28589
law 28614
subst 28591 28584 28461 28613 28615
+ 1 28586
= 28587 28617
refl 28585
law 28619
subst 28618 55 1 20413 28620
subst 28588 28589 28462 28616 28621
spec 19898 28461 28611
subst 28583 28585 28462 28622 28623
refl 28580
law 28625
subst 28582 28575 28462 28624 28626
+ 1 28577
= 28578 28628
refl 28576
law 28630
subst 28629 6549 51 6550 28631
subst 28579 28580 28463 28627 28632
spec 27112 28462 27113
subst 28574 28576 28463 28633 28634
refl 28525
law 28636
subst 28573 28523 28463 28635 28637
subst 28529 28530 28471 28571 28638
spec 10944 1 10945
spec 10943 28463 28640
subst 28469 28525 28471 28639 28641
subst 28469 28471 28272 28522 28642
* 302 28274
* 10940 28277
= 28645 10941
= 28277 1
* 302 302
* 10940 10940
= 28649 1
+ 302 28461
spec 13006 28461 27541
* 1 302
+ 27110 28653
* 51 10940
* 5 10940
+ 28655 28656
= 28657 1
+ 302 28653
+ 10940 28656
= 28660 13005
= 28656 1
+ 52 28257
+ 2844 410
+ 1 410
= 28664 28665
refl 28663
law 28667
subst 28666 52 1 10845 28668
spec 10851 1 10853
subst 28662 28663 28461 28669 28670
refl 28659
law 28672
subst 28661 28653 28461 28671 28673
+ 1 28656
= 28657 28675
= 28655 1
+ 6549 233
= 28678 1
+ 51 55
+ 51 233
= 28681 302
refl 28680
law 28683
subst 28682 55 1 20413 28684
+ 1 233
= 28678 28686
refl 27111
law 28688
subst 28687 6549 51 6550 28689
subst 28679 28680 302 28685 28690
spec 27112 1 27113
subst 28677 27111 302 28691 28692
refl 28654
law 28694
subst 28676 27110 302 28693 28695
subst 28658 28659 28651 28674 28696
spec 10943 302 28640
subst 28650 28654 28651 28697 28698
subst 28650 28651 28463 28652 28699
* 302 193
* 10940 6
= 28702 10941
refl 28701
law 28704
subst 28703 193 302 27559 28705
* 1 6
= 28277 28707
refl 28274
law 28709
subst 28708 193 302 27559 28710
subst 28647 28701 28648 28706 28711
subst 28647 28648 28463 28700 28712
refl 28644
law 28714
subst 28646 28274 28463 28713 28715
* 1 28277
= 28278 28717
refl 28275
law 28719
subst 28718 193 302 27559 28720
subst 28460 28644 28464 28716 28721
subst 28460 28464 28272 28643 28722
refl 28276
law 28724
subst 28459 28275 28272 28723 28725
subst 28281 28441 28282 28458 28726
subst 28281 28282 28273 28440 28727
subst 28280 28276 28273 28728 28725
+ 51 302
+ 51 28461
* 28730 28731
+ 51 10940
+ 51 28465
* 28733 28734
= 28735 1
+ 1 28470
+ 51 28737
+ 28731 28738
+ 5 28472
+ 51 28740
+ 28734 28741
= 28742 1
+ 28461 28738
+ 51 28744
+ 28465 28741
+ 51 28746
= 28747 302
= 28746 1
+ 28257 28738
+ 1 28750
+ 410 28741
+ 5 28752
= 28753 8
= 28752 1
+ 28257 28737
+ 51 28756
+ 410 28740
+ 51 28758
= 28759 302
= 28758 1
spec 28494 28470 28495
subst 28761 28488 28270 28499 28762
refl 28757
law 28764
subst 28760 28756 28270 28763 28765
spec 28330 28737 28337
subst 28755 28757 28298 28766 28767
refl 28751
law 28769
subst 28754 28750 28298 28768 28770
spec 28501 28738 28502
subst 28749 28751 28299 28771 28772
subst 28749 28299 28272 28300 28773
refl 28745
law 28775
subst 28748 28744 28272 28774 28776
+ 28734 1
+ 51 28500
= 28778 28779
spec 13007 28461 13008
spec 28780 28738 28781
subst 28743 28745 28273 28777 28782
* 51 28731
* 302 28731
+ 28784 28785
* 51 28734
* 10940 28734
+ 28787 28788
= 28789 1
+ 28731 28785
+ 28734 28788
= 28792 28778
= 28788 1
+ 1 28266
+ 28731 28795
+ 5 28283
+ 28734 28797
= 28798 1
+ 28461 28795
+ 51 28800
+ 28465 28797
+ 51 28802
= 28803 302
= 28802 1
+ 28257 28795
+ 1 28806
+ 410 28797
+ 5 28808
= 28809 8
spec 28494 28266 28495
refl 28807
law 28812
subst 28810 28806 28470 28811 28813
spec 28501 28795 28502
subst 28805 28807 28737 28814 28815
refl 28801
law 28817
subst 28804 28800 28737 28816 28818
spec 28780 28795 28781
subst 28799 28801 28738 28819 28820
* 1 28731
+ 28784 28822
* 5 28734
+ 28787 28824
= 28825 1
+ 28731 28822
+ 28734 28824
= 28828 28778
= 28824 1
+ 52 28543
+ 2844 28545
= 28832 1
+ 1 28543
+ 5 28545
= 28835 8
refl 28834
law 28837
subst 28836 28543 28266 28552 28838
+ 1 28545
= 28832 28840
refl 28831
law 28842
subst 28841 52 1 10845 28843
subst 28833 28834 28795 28839 28844
spec 10851 28461 10853
subst 28830 28831 28795 28845 28846
refl 28827
law 28848
subst 28829 28822 28795 28847 28849
+ 1 28824
= 28825 28851
= 28787 1
+ 6549 28584
+ 6549 28586
= 28855 1
+ 51 28584
+ 51 28586
= 28858 302
refl 28857
law 28860
subst 28859 28584 28461 28613 28861
= 28855 28617
refl 28854
law 28864
subst 28863 6549 51 6550 28865
subst 28856 28857 28731 28862 28866
spec 27112 28461 27113
subst 28853 28854 28731 28867 28868
refl 28823
law 28870
subst 28852 28784 28731 28869 28871
subst 28826 28827 28796 28850 28872
spec 10943 28731 28640
subst 28794 28823 28796 28873 28874
subst 28794 28796 28738 28821 28875
refl 28791
law 28877
subst 28793 28785 28738 28876 28878
+ 1 28788
= 28789 28880
refl 28786
law 28882
subst 28881 28784 28731 28869 28883
subst 28790 28791 28739 28879 28884
* 28733 1
+ 55 10941
= 28886 28887
spec 10944 302 10945
spec 28888 28731 28889
subst 28736 28786 28739 28885 28890
subst 28736 28739 28273 28783 28891
* 193 1
s 28893
* 28730 28894
* 28733 28263
= 28896 28886
= 28263 1
+ 28461 51
+ 28465 51
= 28900 1
+ 51 28257
+ 1 28902
spec 11408 28257 11410
+ 28257 51
+ 1 28905
+ 410 51
+ 5 28907
= 28908 8
= 28328 28665
spec 15 28257 3258
spec 28910 51 28911
refl 28906
law 28913
subst 28909 28905 28902 28912 28914
spec 28501 51 28502
subst 28901 28906 28903 28915 28916
subst 28901 28903 28731 28904 28917
s 28461
= 1 28900
+ 28461 0
s 28921
+ 28465 0
s 28923
= 28924 193
add0 28461
law 28926
refl 28922
law 28928
subst 28925 28921 28461 28927 28929
addS 28461 0
law 28931
subst 28901 28922 28919 28930 28932
refl 28899
law 28934
subst 28920 28899 28919 28933 28935
= 28263 193
= 28262 1
* 302 1
* 10940 5
= 28940 1
+ 55 28257
+ 233 410
= 28943 28665
refl 28942
law 28945
subst 28944 55 1 20413 28946
spec 10943 1 28640
subst 28941 28942 28461 28947 28948
= 28262 64
refl 28893
law 28951
subst 28950 193 302 27559 28952
subst 28938 28939 28461 28949 28953
refl 28894
law 28955
subst 28937 28893 28461 28954 28956
subst 28898 28919 28899 28936 28957
subst 28898 28899 28731 28918 28958
refl 28895
law 28960
subst 28897 28894 28731 28959 28961
* 1 28263
= 28264 28963
s 193
= 14790 1
+ 302 51
+ 10940 51
= 28968 1
+ 51 15236
+ 51 27519
= 28971 302
refl 28970
law 28973
subst 28972 15236 302 27545 28974
spec 13006 51 27541
subst 28969 28970 28730 28975 28976
s 302
= 1 28968
+ 302 0
s 28980
+ 10940 0
s 28982
= 28983 193
add0 302
law 28985
refl 28981
law 28987
subst 28984 28980 302 28986 28988
addS 302 0
law 28990
subst 28969 28981 28978 28989 28991
refl 28967
law 28993
subst 28979 28967 28978 28992 28994
= 14790 193
refl 28965
law 28997
subst 28996 193 302 27559 28998
subst 28966 28978 28967 28995 28999
subst 28966 28967 28730 28977 29000
* 28965 28894
refl 29002
law 29003
subst 28964 28965 28730 29001 29004
subst 28265 28895 28732 28962 29005
subst 28265 28732 28273 28892 29006
subst 28265 28273 28276 28729 29007
subst 28260 193 5 28261 29008
mp 28253 28254 29009
intro 29010
mp 28250 3258 29011
intro 29012
gen 29013
mp 196 28244 29014
intro 29015
dne 29016
intro 29017
gen 29018
mp 418 28242 29019
intro 29020
spec 11811 1 11812
mp 315 29022 3258
mp 11809 29023 16333
intro 29024
mp 192 16345 29025
intro 29026
gen 29027
mp 409 29021 29028
intro 29029
imp 396 89
all 29031
= 23861 17
imp 29033 89
all 29034
imp 29035 89
imp 29036 89
imp 687 29037
imp 29038 89
imp 29039 89
all 29040
imp 29041 89
* 193 5
spec 386 29043 3258
spec 29042 17 29044
imp 695 89
all 29046
imp 29047 89
spec 29046 1 3258
imp 23868 695
* 452 1
+ 29051 5
= 29052 583
imp 29053 89
all 29054
imp 29055 89
imp 29056 89
imp 14274 29057
imp 29058 89
imp 29059 14283
all 29060
= 389 590
imp 29062 89
all 29063
imp 29064 89
imp 29065 89
imp 257 29066
imp 29067 89
= 590 259
imp 29069 89
all 29070
imp 29071 89
imp 29072 89
imp 257 29073
imp 29074 89
imp 29068 29075
all 29076
all 29077
spec 400 112 3258
spec 29078 17 29079
spec 29061 5 29080
spec 29050 1 29081
mp 396 29082 3258
mp 266 29049 29083
intro 29084
mp 29048 3258 29085
intro 29086
gen 29087
mp 29032 29045 29088
intro 29089
dne 29090
gen 29091
gen 29092
gen 29093
mp 407 29030 29094
intro 29095
mp 395 3258 24007
intro 29097
dne 29098
mp 257 3258 29099
mp 393 3258 3258
intro 29101
intro 29102
mp 395 3258 29103
intro 29104
dne 29105
spec 535 1 3258
= 1 24020
subst 29108 389 127 3258 24028
subst 7404 389 259 24029 29109
mp 260 29107 29110
intro 29111
mp 537 3258 29112
intro 29113
gen 29114
mp 392 29106 29115
intro 29116
dne 29117
mp 263 29100 29118
intro 29119
intro 29120
gen 29121
gen 29122
gen 29123
gen 29124
mp 401 29096 29125
intro 29126
= 375 168
imp 29128 89
all 29129
imp 29130 89
imp 29131 89
imp 373 29132
imp 29133 89
imp 29134 89
all 29135
imp 29136 89
imp 385 29137
all 29138
= 7 168
imp 29140 89
all 29141
imp 29142 89
+ 1403 5
= 29144 0
imp 29145 89
all 29146
imp 29147 89
imp 29148 89
imp 29143 29149
imp 29150 89
imp 29151 89
all 29152
imp 29153 89
ind 385
+ 58 0
= 29156 0
imp 29157 89
all 29158
imp 29159 89
imp 29160 89
imp 306 29161
imp 29162 89
spec 29152 0 3258
mp 306 3258 27489
* 193 0
+ 29166 0
= 29167 0
spec 29158 0 3258
* 6 0
+ 29170 0
= 29171 1
mul0 193
law 29173
add0 29166
law 29175
subst 29172 29166 0 29174 29176
mp 29168 29169 29177
intro 29178
mp 29160 29165 29179
intro 29180
mp 29163 29164 29181
intro 29182
mp 29154 29155 29183
+ 642 5
= 29185 369
imp 29186 89
all 29187
imp 29188 89
imp 29189 89
imp 17292 29190
imp 29191 89
imp 29192 89
all 29193
imp 29194 89
mp 379 3258 3258
intro 29196
intro 29197
mp 381 3258 29198
intro 29199
dne 29200
+ 18135 5
= 29202 632
imp 29203 89
all 29204
imp 29205 89
imp 29206 89
imp 26705 29207
imp 29208 89
imp 29209 89
all 29210
imp 29211 89
= 6 369
imp 29213 89
= 14497 632
imp 29215 89
all 29216
imp 29217 89
+ 642 168
= 29219 369
imp 29220 89
all 29221
imp 29222 89
imp 29223 89
imp 29218 29224
imp 29225 89
spec 29210 6 3258
imp 27518 89
imp 29228 16851
imp 9451 29229
spec 210 6 3258
spec 29230 369 29231
mp 23240 29232 3258
mp 29214 29233 3258
mp 29218 3258 29234
+ 374 6
= 29236 168
spec 29221 1 3258
+ 639 168
= 29239 1
s 375
s 24050
= 29242 193
refl 29241
law 29244
subst 29243 375 17 3258 29245
addS 374 5
law 29247
subst 29240 29241 168 29246 29248
mp 29237 29238 29249
intro 29250
mp 29223 29235 29251
intro 29252
mp 29226 29227 29253
intro 29254
mp 29212 3258 29255
intro 29256
+ 642 0
= 29258 369
imp 29259 89
all 29260
imp 29261 89
imp 29262 89
imp 17998 29263
imp 29264 89
spec 29210 0 3258
spec 306 112 3258
mp 17998 3258 29267
* 369 193
+ 29269 0
= 29270 168
spec 29260 193 3258
+ 24453 0
= 29273 1
+ 374 369
= 24298 1
+ 64 1
+ 64 168
= 29277 29278
= 1 168
refl 6
law 29281
subst 29280 6 369 3258 29282
subst 3294 369 6 29283 3319
+ 58 6
refl 29285
law 29286
subst 29279 6 369 29284 29287
subst 29276 29236 168 29249 29288
mulS 369 1
law 29290
add0 29269
law 29292
subst 29274 29269 29275 29291 29293
subst 29274 29275 168 29289 29294
mp 29271 29272 29295
intro 29296
mp 29262 29268 29297
intro 29298
mp 29265 29266 29299
intro 29300
mp 29212 3258 29301
intro 29302
mp 29214 29257 29303
intro 29304
dne 29305
mp 29212 3258 29306
intro 29307
gen 29308
mp 378 29201 29309
intro 29310
dne 29311
intro 29312
mp 381 3258 24189
intro 29314
dne 29315
mp 373 29313 29316
mp 29195 3258 29317
intro 29318
gen 29319
mp 384 3258 29320
intro 29321
dne 29322
intro 29323
gen 29324
mp 29139 29184 29325
gen 29326
mp 387 29127 29327
intro 29328
imp 16856 354
imp 315 29330
all 29331
imp 29332 358
imp 29333 89
imp 29334 89
imp 315 29335
imp 29336 89
imp 29337 89
all 29338
imp 29339 89
imp 366 29340
all 29341
imp 16268 354
imp 315 29343
all 29344
imp 29345 200
imp 29346 89
imp 29347 89
imp 315 29348
imp 29349 89
imp 29350 89
all 29351
imp 29352 89
ind 366
= 59 168
imp 29355 89
all 29356
imp 29357 89
imp 16268 29358
imp 315 29359
all 29360
imp 102 89
imp 29361 29362
imp 29363 89
imp 29364 89
imp 306 29365
imp 29366 89
spec 29351 193 3258
= 302 0
imp 29369 89
all 29370
imp 29371 89
spec 181 0 3258
imp 108 315
imp 311 29374
all 29375
spec 125 51 3258
spec 29376 1 29377
spec 29375 0 29378
mp 315 29379 3258
mp 16268 29380 3258
mp 29372 29373 29381
intro 29382
dne 29383
intro 29384
intro 29385
gen 29386
mp 29361 3258 29387
mp 102 29388 23843
intro 29389
mp 29364 29165 29390
intro 29391
mp 29367 29368 29392
intro 29393
mp 29353 29354 29394
= 8 632
imp 29396 89
all 29397
imp 29398 89
imp 29399 354
imp 315 29400
all 29401
imp 29402 9732
imp 29403 89
imp 29404 89
imp 315 29405
imp 29406 89
imp 29407 89
all 29408
imp 29409 89
* 5 168
= 302 29411
imp 29412 89
all 29413
imp 29414 89
= 59 11244
imp 29416 89
all 29417
imp 29418 89
imp 16856 29419
imp 315 29420
all 29421
= 113 29411
imp 29423 89
all 29424
imp 29425 89
imp 29426 89
imp 29422 29427
imp 29428 89
imp 29429 89
imp 29415 29430
imp 29431 89
spec 29408 28707 3258
= 302 168
imp 29434 89
all 29435
imp 29436 89
spec 321 6 5992
mp 315 29438 3258
spec 306 5 3258
mp 29437 29439 29440
mp 29415 3258 29441
imp 29280 89
= 70 112
imp 29444 89
all 29445
imp 29446 89
= 70 148
imp 29448 89
all 29449
imp 29450 89
imp 29447 29451
spec 335 1 3258
spec 334 5 29453
spec 29452 168 29454
imp 434 487
imp 315 29456
spec 29457 1 3258
mp 315 29458 3258
spec 337 17 26827
spec 209 168 24541
mp 16856 29461 3258
mp 29443 29462 3258
mp 373 29460 29463
mp 350 29459 29464
mp 354 29455 29465
mp 29419 3258 29466
intro 29467
= 64 29411
spec 29417 5 3258
= 10777 11244
subst 3691 1 168 3258 3697
= 374 13943
spec 66 168 3258
spec 29473 5 29474
subst 29471 168 1 29472 29475
mp 29469 29470 29476
intro 29477
mp 29419 3258 29478
intro 29479
mp 29443 29468 29480
intro 29481
dne 29482
intro 29483
intro 29484
gen 29485
mp 29422 3258 29486
= 8 29411
imp 29488 89
all 29489
imp 29490 89
spec 3537 28707 6664
mp 121 29492 3258
spec 345 1 3258
spec 344 6 29494
mp 29437 29495 29440
mp 29491 29493 29496
mp 29426 29487 29497
intro 29498
mp 29429 29442 29499
intro 29500
mp 29432 29433 29501
intro 29502
intro 29503
mp 121 3258 3258
intro 29505
intro 29506
mp 359 3258 29507
intro 29508
dne 29509
mp 121 29504 29510
intro 29511
mp 357 3258 3258
intro 29513
intro 29514
mp 359 3258 29515
intro 29516
dne 29517
mp 357 29512 29518
intro 29519
mp 360 3258 3258
intro 29521
intro 29522
mp 362 3258 29523
intro 29524
dne 29525
mp 360 29520 29526
intro 29527
mp 362 3258 23201
intro 29529
dne 29530
mp 315 29528 29531
intro 29532
mp 363 29533 3258
mp 29410 3258 29534
intro 29535
gen 29536
mp 365 3258 29537
intro 29538
dne 29539
intro 29540
gen 29541
mp 29342 29395 29542
gen 29543
mp 368 29329 29544
intro 29545
+ 11309 1
= 29547 69
imp 29548 89
all 29549
imp 29550 89
= 25 11309
imp 29552 89
all 29553
imp 29554 89
= 113 5258
imp 29556 89
all 29557
imp 29558 89
+ 5258 1
= 29560 5
imp 29561 89
all 29562
imp 29563 89
imp 29564 121
imp 29559 29565
spec 3538 2844 3539
spec 29566 59 29567
= 5 2844
spec 7188 2844 7189
= 1 11309
refl 2844
law 29572
subst 29571 2844 5 11593 29573
mp 29569 29570 29574
mp 29555 29568 29575
= 29560 148
imp 29577 89
all 29578
imp 29579 89
imp 315 29580
imp 15687 29581
= 147 10215
imp 29583 89
all 29584
imp 29585 89
imp 108 29586
imp 17115 29587
all 29588
+ 10249 1
= 29590 148
imp 29591 89
all 29592
imp 29593 89
imp 108 29594
imp 5020 29595
all 29596
all 29597
spec 157 5 3258
spec 29598 5 29599
spec 29589 51 29600
spec 29582 1 29601
mp 17420 29602 23234
mp 315 29603 3258
mp 29551 29576 29604
intro 29605
gen 29606
gen 29607
mp 346 29546 29608
intro 29609
+ 14026 1
= 29611 27519
imp 29612 89
all 29613
imp 29614 89
= 18825 18
imp 29616 89
all 29617
imp 29618 89
imp 29619 3535
all 29620
spec 166 5 3258
spec 29621 1 29622
spec 164 51 29623
= 169 27519
imp 29625 89
all 29626
imp 29627 89
= 29611 168
imp 29629 89
all 29630
imp 29631 89
+ 3290 1
= 29633 369
imp 29634 89
all 29635
imp 29636 89
= 29633 5
imp 29638 89
all 29639
imp 29640 89
imp 9451 29641
imp 29637 29642
+ 3291 1
= 29644 17
imp 29645 89
all 29646
imp 29647 89
= 29644 5
imp 29649 89
all 29650
imp 29651 89
imp 108 29652
imp 29648 29653
all 29654
spec 125 27519 3258
spec 29655 6 29656
spec 29643 15236 29657
= 27519 6
imp 27522 29641
spec 110 27519 3258
spec 29660 6 29661
subst 29280 6 10940 27534 29282
subst 27522 10940 6 29663 27520
mp 29659 29662 29664
mp 29632 29658 29665
= 7 27519
imp 29667 89
all 29668
imp 29669 89
= 736 168
imp 29671 89
all 29672
imp 29673 89
imp 186 9451
imp 29674 29675
spec 9464 193 9465
spec 29676 15236 29677
mp 173 29678 3258
= 193 15236
imp 27544 186
spec 110 193 3258
spec 29681 15236 29682
subst 27546 15236 302 27545 27557
subst 27544 302 15236 29684 27559
mp 29680 29683 29685
mp 29670 29679 29686
mp 29628 29666 29687
mp 29615 29624 29688
intro 29689
gen 29690
gen 29691
mp 339 29610 29692
intro 29693
= 5277 419
imp 29695 89
all 29696
imp 29697 89
* 112 64
= 29699 69
spec 29696 64 3258
= 10229 1
* 324 5
= 10248 10777
refl 29703
law 29705
subst 29704 324 17 3258 29706
= 1 10248
spec 19743 1 19744
spec 10218 5 29709
subst 29708 29703 29699 29710 29706
subst 29702 29703 69 29707 29711
mp 29700 29701 29712
intro 29713
mp 29698 3258 29714
intro 29715
gen 29716
mp 327 3258 29717
intro 29718
dne 29719
intro 29720
gen 29721
gen 29722
gen 29723
mp 336 29694 29724
intro 29725
+ 6549 1
= 29727 69
imp 29728 89
all 29729
imp 29730 89
= 302 6549
imp 29732 89
all 29733
imp 29734 89
= 29727 5
imp 29736 89
all 29737
imp 29738 89
imp 29739 315
imp 29735 29740
spec 29376 6549 29377
spec 29741 59 29742
= 51 6549
spec 3688 6549 3689
= 1 6549
refl 6549
law 29747
subst 29746 6549 51 6550 29748
mp 29744 29745 29749
mp 29735 29743 29750
= 29727 148
imp 29752 89
all 29753
imp 29754 89
imp 315 29755
imp 564 29756
= 15694 10215
imp 29758 89
all 29759
imp 29760 89
imp 108 29761
imp 430 29762
all 29763
spec 15702 5 15703
spec 29764 51 29765
spec 29757 1 29766
mp 311 29767 3258
mp 315 29768 3258
mp 29731 29751 29769
intro 29770
intro 29771
gen 29772
gen 29773
mp 323 29726 29774
intro 29775
imp 97 306
spec 175 0 3258
spec 29777 1 29778
mp 97 29779 16299
gen 29780
mp 307 29776 29781
intro 29782
= 51 278
imp 29784 89
all 29785
imp 29786 89
imp 29787 89
imp 276 29788
imp 29789 89
imp 15118 29790
imp 251 29791
all 29792
all 29793
imp 29794 15137
imp 29795 89
imp 29796 89
imp 15111 29797
imp 29798 89
imp 29799 89
all 29800
imp 29801 89
spec 299 51 3258
= 269 15179
imp 29804 89
all 29805
imp 29806 89
+ 15184 267
= 51 29808
imp 29809 89
all 29810
imp 29811 89
imp 29812 89
imp 29807 29813
imp 29814 89
imp 15175 29815
imp 251 29816
all 29817
all 29818
imp 29819 15197
imp 29820 89
imp 29821 89
imp 15160 29822
imp 29823 89
spec 29800 51 3258
mp 29819 3258 15282
mp 15160 29826 15254
intro 29827
mp 29821 15255 29828
intro 29829
mp 29824 29825 29830
intro 29831
mp 29802 29803 29832
intro 29833
mp 301 29783 29834
intro 29835
= 221 220
* 112 193
= 220 29838
imp 29839 16895
imp 1770 29840
= 29838 221
= 112 5
imp 29842 29843
imp 3535 29844
all 29845
spec 226 5 3258
spec 29846 17 29847
spec 29841 1 29848
mp 446 29849 9736
* 112 6
= 1 29851
refl 220
law 29853
subst 29852 220 221 3258 29854
mp 29837 29850 29855
subst 5982 5 17 29856 5990
mp 37 3258 29857
intro 29858
= 29838 220
imp 29860 9166
imp 132 29861
* 127 193
= 29863 221
= 127 5
imp 29864 29865
imp 6655 29866
all 29867
spec 226 17 3258
spec 29868 5 29869
spec 29862 1 29870
mp 117 29871 3258
mp 222 29872 3258
mp 37 3258 29873
intro 29874
mp 9721 29859 29875
intro 29876
dne 29877
intro 29878
gen 29879
gen 29880
gen 29881
mp 230 29836 29882
intro 29883
= 28707 0
= 127 128
= 1 3303
refl 3301
law 29888
subst 29887 3301 112 3307 29889
subst 29886 0 1 16333 29890
subst 8610 113 17 3258 29891
intro 29892
= 29277 0
= 7364 0
imp 29895 191
spec 218 64 3258
spec 29896 1 29897
+ 7363 5
= 29899 1
= 1 29411
mulS 1 5
law 29902
refl 28707
law 29904
subst 29901 28707 29277 29903 29905
subst 29900 28707 0 3258 29906
mp 29894 29898 29907
mp 191 29893 29908
intro 29909
+ 29851 28707
+ 29851 0
= 29911 29912
+ 1 29411
= 29914 14107
= 29411 0
imp 29915 29916
+ 1 11244
= 29918 13
= 11244 5
imp 29919 29920
all 29921
spec 46 28707 3258
spec 29922 0 29923
spec 29917 29851 29924
* 127 168
+ 29926 29411
= 29927 1
* 113 6
* 10906 168
= 29930 1
* 17 6
* 112 168
= 29933 1
+ 29926 0
= 1 29935
add0 29851
law 29937
refl 29912
law 29939
subst 29936 29912 29851 29938 29940
= 1 29926
refl 29851
law 29943
subst 29942 29851 29932 3258 29944
subst 29934 29851 29912 29941 29945
= 29930 2472
refl 29929
law 29948
subst 29947 113 17 3258 29949
subst 29931 29932 29912 29946 29950
+ 2812 112
+ 64 29952
+ 1 29953
= 1 29930
* 11339 10940
* 11342 14021
= 29957 1
+ 1 64
+ 29959 29952
+ 27770 1
+ 5 7364
= 29961 29962
spec 22 64 11420
spec 29963 29952 29964
* 1 10940
* 112 10940
+ 29966 29967
* 5 14021
* 127 14021
+ 29969 29970
= 29971 1
+ 29959 29967
+ 27770 29970
= 29974 29961
= 29970 1
+ 112 2812
spec 3297 2812 3298
+ 5258 148
+ 5260 146
= 29980 1
+ 112 148
+ 127 146
= 29983 128
refl 29982
law 29985
subst 29984 148 2812 26375 29986
= 29980 28051
refl 29979
law 29989
subst 29988 5258 112 5266 29990
subst 29981 29982 29977 29987 29991
spec 5279 5 5287
subst 29976 29979 29977 29992 29993
subst 29976 29977 29952 29978 29994
refl 29973
law 29996
subst 29975 29967 29952 29995 29997
+ 1 29970
= 29971 29999
= 29969 1
+ 52 64
+ 2844 7363
+ 1 7363
= 30003 30004
refl 30002
law 30006
subst 30005 52 1 10845 30007
spec 10851 5 10853
subst 30001 30002 29959 30008 30009
refl 29968
law 30011
subst 30000 29966 29959 30010 30012
subst 29972 29973 29960 29998 30013
spec 11378 10940 11380
subst 29958 29968 29960 30014 30015
subst 29958 29960 29954 29965 30016
* 11339 6
* 11342 168
= 30019 11376
refl 30018
law 30021
subst 30020 6 10940 27534 30022
subst 29947 113 11339 11444 29949
subst 29931 30018 29956 30023 30024
subst 29931 29956 29954 30017 30025
subst 29955 29929 29954 30026 29949
+ 29952 29959
+ 10187 127
+ 30029 27770
= 30030 1
+ 64 112
+ 1 30032
+ 2812 30033
+ 7363 127
+ 5 30035
+ 10187 30036
= 30037 1
+ 2812 30032
+ 1 30039
+ 10187 30035
+ 5 30041
= 30042 8
+ 10187 7364
+ 7363 11566
= 30044 30045
spec 27947 64 27948
spec 30046 112 30047
refl 30040
law 30049
subst 30043 30039 29953 30048 30050
spec 27947 1 27948
spec 26979 30032 30052
subst 30038 30040 29954 30051 30053
+ 112 29959
+ 2812 30055
+ 127 27770
+ 10187 30057
= 30058 11566
= 30057 1
+ 112 64
+ 1 30061
+ 127 7363
+ 5 30063
= 30064 8
spec 3297 64 3298
refl 30062
law 30067
subst 30065 30061 30032 30066 30068
spec 11353 64 25542
subst 30060 30062 30033 30069 30070
refl 30056
law 30072
subst 30059 30055 30033 30071 30073
+ 30029 1
+ 10187 128
= 30075 30076
+ 2403 5
+ 30078 1
= 30079 27943
all 30080
spec 23 2812 3258
spec 30081 112 30082
spec 30077 29959 30083
subst 30031 30056 30034 30074 30084
subst 30031 30034 29954 30054 30085
+ 29952 28707
+ 30029 29411
= 30088 30075
= 29411 1
= 29411 59
subst 30091 6 10940 27534 29905
subst 30090 29966 29959 30010 30092
refl 30087
law 30094
subst 30089 28707 29959 30093 30095
= 29927 29914
= 29926 1
= 29926 5277
subst 30099 6 10940 27534 29944
subst 30098 29967 29952 29995 30100
refl 29911
law 30102
subst 30097 29851 29952 30101 30103
subst 29928 30087 30028 30096 30104
subst 29928 30028 29954 30086 30105
subst 29928 29954 29929 30027 30106
subst 29928 29929 29912 29951 30107
mp 29913 29925 30108
mp 29885 29910 30109
mp 9166 3258 30110
intro 30111
gen 30112
mp 116 3258 30113
intro 30114
dne 30115
intro 30116
intro 30117
gen 30118
gen 30119
gen 30120
mp 227 29884 30121
intro 30122
+ 5 193
= 30124 0
= 193 0
imp 30125 30126
imp 217 30127
all 30128
= 14107 0
imp 30130 890
ind 217
mp 30131 30132 14128
= 9 0
nz 8
law 30135
s 18
= 30137 1
+ 17 6
= 1 30139
addS 5 1
law 30141
refl 30124
law 30143
subst 30140 30124 9 30142 30144
subst 30138 30124 0 3258 30145
mp 30134 30136 30146
intro 30147
dne 30148
intro 30149
intro 30150
gen 30151
mp 30129 30133 30152
gen 30153
mp 219 30123 30154
intro 30155
spec 14771 1 14772
mp 108 30157 3258
mp 187 30158 3258
mp 186 22167 30159
mp 204 30160 3258
mp 15259 15260 30161
intro 30162
dne 30163
intro 30164
intro 30165
gen 30166
gen 30167
mp 215 30156 30168
intro 30169
spec 1763 1 3258
= 16907 1
= 1 133
refl 135
law 30174
subst 30173 135 17 3258 30175
subst 5337 17 135 30176 5727
= 16907 128
+ 112 193
+ 127 6
= 1 30180
= 30180 1
+ 112 302
+ 127 10940
= 30184 1
+ 51 113
+ 51 10906
= 30187 302
refl 30186
law 30189
subst 30188 113 11339 11444 30190
+ 127 302
+ 51 128
= 30192 30193
spec 25534 51 25535
spec 30194 1 30195
subst 30185 30186 11340 30191 30196
= 30180 128
refl 30179
law 30199
subst 30198 193 302 27559 30200
subst 30182 30183 11340 30197 30201
subst 30181 30179 11340 30202 30200
+ 3293 1
+ 11306 5
= 30205 1
+ 11306 1
= 30207 30193
spec 13007 112 13008
spec 30208 1 30209
subst 30206 30186 11340 30191 30210
= 16907 13
refl 736
law 30213
subst 30212 369 3293 3317 30214
subst 30172 30204 11340 30211 30215
subst 30172 11340 30179 30203 30216
subst 30178 193 5 28261 30217
subst 30172 135 17 30177 30218
mp 1728 30171 30219
intro 30220
mp 1765 3258 30221
intro 30222
gen 30223
mp 196 16346 30224
intro 30225
dne 30226
mp 1731 3258 30227
intro 30228
= 112 113
= 1 3301
refl 14030
law 30232
subst 30231 14030 17 14034 30233
subst 30230 0 1 16333 30234
subst 5528 25 5 3258 30235
mp 37 3258 30236
intro 30237
dne 30238
mp 1731 3258 30239
intro 30240
mp 192 30229 30241
intro 30242
dne 30243
mp 1731 3258 30244
intro 30245
gen 30246
mp 107 3258 30247
intro 30248
dne 30249
intro 30250
intro 30251
gen 30252
gen 30253
mp 211 30170 30254
intro 30255
imp 1314 16797
all 30257
imp 206 30258
all 30259
imp 97 89
imp 30261 16268
all 30262
ind 206
mp 97 3258 16299
intro 30265
dne 30266
intro 30267
gen 30268
mp 30263 30264 30269
spec 175 1 3258
spec 174 17 30271
spec 9733 1 3258
= 633 6
imp 30274 89
all 30275
imp 30276 89
imp 706 30277
spec 175 17 3258
spec 30278 1 30279
mp 121 30280 3258
subst 9461 193 5 28261 30281
mp 1731 3258 30282
intro 30283
mp 358 30273 30284
mp 350 30272 30285
subst 29399 193 5 28261 30286
mp 16157 3258 30287
intro 30288
gen 30289
mp 196 16346 30290
intro 30291
dne 30292
mp 16797 3258 30293
intro 30294
spec 97 6 3258
subst 16856 0 1 16333 30296
mp 16797 3258 30297
intro 30298
mp 192 30295 30299
intro 30300
dne 30301
intro 30302
gen 30303
intro 30304
gen 30305
mp 30260 30270 30306
mp 207 30256 30307
intro 30308
imp 30126 89
= 6 193
imp 30311 89
all 30312
imp 30313 89
imp 30310 30314
imp 198 30315
all 30316
imp 890 89
= 0 193
imp 30319 89
all 30320
imp 30321 89
imp 30318 30322
ind 198
mp 890 3258 14127
intro 30325
dne 30326
intro 30327
mp 30323 30324 30328
= 193 193
spec 30312 1 3258
refl 193
law 30332
mp 30330 30331 30333
intro 30334
intro 30335
intro 30336
gen 30337
mp 30317 30329 30338
mp 199 30309 30339
intro 30340
spec 110 1 3258
spec 109 5 30342
subst 5982 5 1 3258 5990
mp 3691 30343 30344
mp 204 22168 30345
mp 15259 15260 30346
intro 30347
intro 30348
gen 30349
gen 30350
mp 190 30341 30351
intro 30352
nz 1
law 30354
= 30124 14115
+ 1 6
= 30357 14107
= 6 0
imp 30358 30359
+ 1 168
= 30361 13
= 168 5
imp 30362 30363
all 30364
spec 46 193 3258
spec 30365 0 30366
spec 30360 5 30367
= 30139 1
= 1 14030
refl 14115
law 30371
subst 30370 14115 5 17646 30372
subst 27503 5 14115 30373 3258
+ 17 10940
= 30375 1
+ 17 302
= 30377 27512
spec 25379 51 25380
spec 30378 1 30379
subst 30376 11407 27500 27510 30380
= 30139 25
subst 30382 193 302 27559 30144
subst 30369 11406 27500 30381 30383
subst 30369 27500 7 27539 30384
subst 30369 7 14115 30374 30385
mp 30356 30368 30386
mp 30126 30355 30387
mp 89 3258 30388
intro 30389
gen 30390
mp 179 3258 30391
intro 30392
dne 30393
intro 30394
gen 30395
mp 182 30353 30396
intro 30397
spec 29672 1 3258
+ 369 5
= 30400 193
= 1 135
refl 25
law 30403
subst 30402 25 5 3258 30404
subst 5982 5 25 30405 5990
= 30400 1
+ 51 42
s 25
s 135
= 1 30410
= 30410 1
+ 42 51
+ 5 112
+ 30414 51
= 30415 1
+ 1 14021
spec 11408 17 11410
+ 1 14026
+ 5 3290
= 30420 8
refl 30419
law 30422
subst 30421 14026 14021 14027 30423
+ 30414 1
= 30425 25377
spec 22 17 11420
spec 30426 51 30427
subst 30416 30419 30417 30424 30428
subst 30416 30417 30408 30418 30429
s 42
= 1 30415
+ 42 0
s 30433
+ 30414 0
s 30435
= 30436 193
add0 42
law 30438
refl 30434
law 30440
subst 30437 30433 42 30439 30441
addS 42 0
law 30443
subst 30416 30434 30431 30442 30444
refl 30413
law 30446
subst 30432 30413 30431 30445 30447
= 30410 193
spec 11628 1 11629
refl 30409
law 30451
subst 30449 25 42 30450 30452
subst 30412 30431 30413 30448 30453
subst 30412 30413 30408 30430 30454
subst 30411 30409 30408 30455 30452
+ 3293 5
= 30457 1
+ 51 135
= 30459 302
refl 27512
law 30461
subst 30460 25 42 30450 30462
= 30204 30186
spec 13007 17 13008
spec 30464 1 30465
subst 30458 27512 30408 30463 30466
= 30400 13
refl 169
law 30469
subst 30468 168 14021 14044 30470
subst 30407 27511 30408 30467 30471
subst 30407 30408 30409 30456 30472
subst 30401 25 5 30406 30473
mp 170 30399 30474
intro 30475
mp 29674 3258 30476
intro 30477
gen 30478
mp 107 3258 30479
intro 30480
dne 30481
intro 30482
gen 30483
gen 30484
mp 176 30398 30485
intro 30486
spec 130 1 3258
+ 113 5
= 30489 18
= 18825 113
= 10906 112
imp 30491 30492
= 5022 8
= 5021 5
imp 30494 30495
all 30496
spec 40 113 3258
spec 30497 17 30498
spec 30493 5 30499
+ 10906 17
= 30501 1
+ 1 30414
+ 133 5
= 1 30504
= 30504 1
+ 17 127
+ 30507 5
= 30508 1
+ 5 11339
spec 32 112 25395
+ 17 10906
= 30512 25
refl 25377
law 30514
subst 30513 113 11339 11444 30515
+ 30507 1
+ 17 128
= 30517 30518
spec 11571 112 11572
spec 30519 1 30520
subst 30509 25377 30510 30516 30521
subst 30509 30510 30503 30511 30522
= 30504 13
spec 3297 5 3298
refl 159
law 30526
subst 30524 135 30414 30525 30527
subst 30506 30425 30503 30523 30528
subst 30505 159 30503 30529 30527
+ 11339 5
+ 11342 17
= 30532 1
+ 1 135
+ 5 133
= 30535 8
refl 30534
law 30537
subst 30536 135 30414 30525 30538
spec 11419 5 11421
subst 30533 30534 30503 30539 30540
= 30501 42
refl 30489
law 30543
subst 30542 113 11339 11444 30544
subst 30502 30531 30503 30541 30545
subst 30502 30503 159 30530 30546
subst 30502 159 18 3258 30547
mp 30490 30500 30548
mp 114 30488 30549
intro 30550
mp 132 3258 30551
intro 30552
gen 30553
mp 162 3258 30554
intro 30555
dne 30556
intro 30557
gen 30558
gen 30559
gen 30560
mp 167 30487 30561
intro 30562
+ 10233 1
= 30564 146
imp 30565 89
all 30566
imp 30567 89
+ 19748 1
= 30569 10233
imp 30570 89
all 30571
imp 30572 89
+ 2812 5277
+ 10233 30574
= 30575 146
spec 30571 30574 3258
+ 10187 64
+ 19748 30578
= 30579 2749
= 1 24977
refl 546
law 30582
subst 30581 546 127 3258 30583
subst 4923 127 546 30584 4925
* 24977 5
+ 10187 30586
+ 19748 30587
* 24977 1
= 30588 30589
subst 11273 113 17 3258 11291
subst 5337 17 113 30591 5727
= 30588 1
+ 2812 2403
+ 5968 30594
+ 64 30595
* 546 113
* 24977 10906
= 1 30598
= 30598 1
+ 5 435
* 30601 11339
+ 17 583
* 30603 11342
= 30604 1
+ 64 2812
+ 5968 2403
+ 30606 30607
+ 7363 10187
+ 2306 8835
+ 30609 30610
= 30611 1
+ 2812 30607
+ 64 30613
+ 10187 30610
+ 7363 30615
= 30616 7364
+ 10187 25051
+ 2306 11566
= 30618 30619
spec 27947 5968 27948
spec 30620 2403 30621
refl 30614
law 30623
subst 30617 30613 30595 30622 30624
+ 30609 1
= 30626 30045
spec 20868 2812 20869
spec 30627 30607 30628
subst 30612 30614 30596 30625 30629
* 5 11339
* 435 11339
+ 30631 30632
* 17 11342
* 583 11342
+ 30634 30635
= 30636 1
+ 30606 30632
+ 30609 30635
= 30639 30626
= 30635 1
+ 5282 10233
+ 10260 19748
= 30643 1
+ 5968 10233
+ 2306 19748
= 30646 25051
refl 30645
law 30648
subst 30647 10233 2403 19751 30649
+ 1 19748
= 30643 30651
refl 30642
law 30653
subst 30652 5282 5968 19795 30654
subst 30644 30645 30607 30650 30655
* 583 8
+ 10260 10878
= 30657 30658
spec 12106 1 12107
spec 30659 112 30660
subst 30641 30642 30607 30656 30661
refl 30638
law 30663
subst 30640 30632 30607 30662 30664
+ 1 30635
= 30636 30666
= 30634 1
+ 59 2812
+ 69 10187
= 30670 11591
refl 30669
law 30672
subst 30671 59 64 19998 30673
spec 72 112 20397
subst 30668 30669 30606 30674 30675
refl 30633
law 30677
subst 30667 30631 30606 30676 30678
subst 30637 30638 30608 30665 30679
* 30603 1
+ 70 10878
= 30681 30682
spec 11615 435 11616
spec 30683 11339 30684
subst 30605 30633 30608 30680 30685
subst 30605 30608 30596 30630 30686
* 30601 113
* 30603 10906
= 30689 30681
refl 30688
law 30691
subst 30690 113 11339 11444 30692
* 1 10906
= 30598 30694
spec 8374 5 8375
refl 30597
law 30697
subst 30695 546 30601 30696 30698
subst 30600 30688 30602 30693 30699
subst 30600 30602 30596 30687 30700
subst 30599 30597 30596 30701 30698
+ 5968 2812
+ 64 30703
+ 2403 30704
+ 2306 10187
+ 7363 30706
+ 8835 30707
= 30708 1
+ 2403 30703
+ 64 30710
+ 8835 30706
+ 7363 30712
= 30713 7364
= 30712 1
+ 2403 2812
+ 5968 30716
+ 8835 10187
+ 2306 30718
= 30719 25051
+ 8835 1
+ 1 8835
= 30721 30722
spec 15 2403 3258
spec 30723 2812 30724
refl 30717
law 30726
subst 30720 30716 30594 30725 30727
+ 8835 25051
+ 2306 30721
= 30729 30730
+ 11883 8
+ 11883 1
+ 5 30733
= 30732 30734
all 30735
spec 34 2403 3258
spec 30736 5968 30737
spec 30731 2812 30738
subst 30715 30717 30595 30728 30739
refl 30711
law 30741
subst 30714 30710 30595 30740 30742
+ 8835 7364
+ 7363 30721
= 30744 30745
spec 30736 64 30737
spec 30746 30703 30747
subst 30709 30711 30596 30743 30748
* 546 1
+ 2812 30750
+ 2403 30751
+ 8835 30587
= 30753 30721
= 30587 1
+ 64 5968
+ 2812 30756
+ 7363 2306
+ 10187 30758
= 30759 1
+ 2812 5968
+ 64 30761
+ 10187 2306
+ 7363 30763
= 30764 7364
spec 27792 5968 27793
refl 30762
law 30767
subst 30765 30761 30703 30766 30768
spec 30046 5968 30047
subst 30760 30762 30704 30769 30770
= 30587 11566
= 30586 1
* 30601 1
* 30603 5
= 30775 1
+ 59 5282
+ 69 10260
= 30778 1
+ 64 5282
+ 7363 10260
= 30781 7364
refl 30780
law 30783
subst 30782 5282 5968 19795 30784
= 30778 20411
refl 30777
law 30787
subst 30786 59 64 19998 30788
subst 30779 30780 30756 30785 30789
spec 30683 1 30684
subst 30776 30777 30756 30790 30791
= 30586 64
refl 30750
law 30794
subst 30793 546 30601 30696 30795
subst 30773 30774 30756 30792 30796
refl 30751
law 30798
subst 30772 30750 30756 30797 30799
subst 30755 30757 30704 30771 30800
refl 30752
law 30802
subst 30754 30751 30704 30801 30803
+ 1 30587
= 30588 30805
+ 10233 30751
refl 30807
law 30808
subst 30806 10233 2403 19751 30809
subst 30593 30752 30705 30804 30810
subst 30593 30705 30596 30749 30811
subst 30593 30596 30597 30702 30812
subst 30590 113 17 30592 30813
subst 30580 546 127 30585 30814
mp 30576 30577 30815
intro 30816
mp 30573 3258 30817
intro 30818
gen 30819
mp 116 3258 30820
intro 30821
dne 30822
mp 30568 3258 30823
intro 30824
gen 30825
mp 131 3258 30826
intro 30827
dne 30828
intro 30829
intro 30830
gen 30831
gen 30832
gen 30833
gen 30834
mp 158 30563 30835
intro 30836
+ 1033 1
= 30838 133
imp 30839 89
all 30840
imp 30841 89
+ 6227 1
= 30843 1033
imp 30844 89
all 30845
imp 30846 89
+ 1033 8
= 30848 133
spec 30845 8 3258
+ 6227 18
= 30851 11339
+ 24977 1
= 30851 30853
= 30851 1
+ 112 435
+ 5 30856
+ 1 30857
+ 546 113
+ 24977 10906
= 1 30860
= 30860 1
+ 30601 11339
+ 30603 11342
= 30864 1
+ 1 30856
+ 5 30866
spec 32 30856 25395
+ 435 11339
+ 5 30869
+ 583 11342
+ 17 30871
= 30872 25
= 30871 1
+ 1 1033
+ 5 6227
= 30876 8
spec 8374 112 8375
refl 30875
law 30879
subst 30877 1033 30856 30878 30880
spec 18520 1 18521
spec 12948 112 30882
subst 30874 30875 30866 30881 30883
refl 30870
law 30885
subst 30873 30869 30866 30884 30886
+ 30603 1
+ 17 1104
= 30888 30889
spec 11571 435 11572
spec 30890 11339 30891
subst 30865 30870 30867 30887 30892
subst 30865 30867 30858 30868 30893
+ 30601 113
+ 30603 10906
= 30896 30888
refl 30895
law 30898
subst 30897 113 11339 11444 30899
+ 1 10906
= 30860 30901
refl 30859
law 30903
subst 30902 546 30601 30696 30904
subst 30862 30895 30863 30900 30905
subst 30862 30863 30858 30894 30906
subst 30861 30859 30858 30907 30904
+ 30856 13
+ 127 583
+ 30910 9724
= 30911 1
+ 1 30601
+ 112 30913
+ 5 30603
+ 127 30915
= 30916 1
+ 112 30601
+ 1 30918
+ 127 30603
+ 5 30920
= 30921 8
+ 127 25
= 30923 30518
spec 25534 5 25535
spec 30924 435 30925
refl 30919
law 30927
subst 30922 30918 30857 30926 30928
spec 11353 30601 25542
subst 30917 30919 30858 30929 30930
+ 435 13
+ 112 30932
+ 583 9724
+ 127 30934
= 30935 128
= 30934 1
+ 1 546
+ 5 24977
= 30939 8
refl 30938
law 30941
subst 30940 546 30601 30696 30942
spec 12948 5 30882
subst 30937 30938 30913 30943 30944
refl 30933
law 30946
subst 30936 30932 30913 30945 30947
+ 30910 1
+ 127 1104
= 30949 30950
+ 546 1
= 30952 25531
all 30953
spec 23 112 3258
spec 30954 435 30955
spec 30951 13 30956
subst 30912 30933 30914 30948 30957
subst 30912 30914 30858 30931 30958
+ 30856 8
+ 30910 18
= 30961 30949
refl 30960
law 30963
subst 30962 8 13 25337 30964
+ 1 18
= 30851 30966
refl 30848
law 30968
subst 30967 1033 30856 30878 30969
subst 30855 30960 30909 30965 30970
subst 30855 30909 30858 30959 30971
subst 30855 30858 30859 30908 30972
subst 30854 113 17 30592 30973
subst 30852 546 127 30585 30974
mp 30849 30850 30975
intro 30976
mp 30847 3258 30977
intro 30978
gen 30979
mp 116 3258 30980
intro 30981
dne 30982
mp 30842 3258 30983
intro 30984
gen 30985
mp 131 3258 30986
intro 30987
dne 30988
intro 30989
intro 30990
gen 30991
gen 30992
gen 30993
gen 30994
mp 145 30837 30995
intro 30996
= 11351 17
spec 5018 8 3258
+ 435 18
= 31000 1
= 31000 13
= 1 5021
subst 31003 10906 112 3258 22877
subst 8609 112 10906 31004 8802
+ 1 11342
+ 5021 5
= 1 31007
= 31007 1
+ 23037 5
= 31010 1
+ 5 3296
spec 32 127 25395
+ 17 546
= 31014 25
spec 20848 1 20849
refl 11352
law 31017
subst 31015 128 3296 31016 31018
+ 23037 1
+ 17 2162
= 31020 31021
spec 11571 127 11572
spec 31022 1 31023
subst 31011 11352 31012 31019 31024
subst 31011 31012 31006 31013 31025
= 31007 13
spec 20848 5 20849
refl 18825
law 31029
subst 31027 10906 11342 31028 31030
subst 31009 11418 31006 31026 31031
subst 31008 18825 31006 31032 31030
+ 127 13
+ 435 9724
= 31035 1
+ 5 5021
= 31037 8
refl 30901
law 31039
subst 31038 10906 11342 31028 31040
spec 12949 1 12950
spec 25533 5 31042
subst 31036 30901 31006 31041 31043
= 31000 2162
refl 11351
law 31046
subst 31045 8 13 25337 31047
subst 31001 31034 31006 31044 31048
subst 31001 31006 18825 31033 31049
subst 31002 10906 112 31005 31050
subst 31001 113 17 30592 31051
mp 30998 30999 31052
intro 31053
mp 5020 3258 31054
intro 31055
gen 31056
mp 116 3258 31057
intro 31058
dne 31059
mp 3535 3258 31060
intro 31061
gen 31062
mp 116 3258 31063
intro 31064
dne 31065
intro 31066
intro 31067
gen 31068
gen 31069
gen 31070
mp 126 30997 31071
intro 31072
spec 106 0 3258
= 14030 1
subst 31075 5 1 3258 17646
mp 14116 31074 31076
intro 31077
intro 31078
gen 31079
gen 31080
mp 111 31073 31081
intro 31082
= 15236 193
spec 100 51 3258
= 1 6
subst 31086 193 302 27559 30333
subst 27547 302 193 31087 27545
mp 31084 31085 31088
intro 31089
gen 31090
mp 103 31083 31091
intro 31092
spec 95 1 3258
spec 3 1 3258
mp 3 31094 31095
intro 31096
gen 31097
mp 98 31093 31098
intro 31099
= 14107 1
spec 90 0 3258
mp 31101 31102 14122
intro 31103
gen 31104
mp 93 31100 31105
intro 31106
* 69 193
* 17 221
= 31108 31109
imp 84 31110
all 31111
* 5 14053
= 1000 31113
ind 84
* 69 0
= 31116 1
* 5 0
* 17 0
= 31119 70
= 1 31118
mul0 1
law 31122
refl 14053
law 31124
subst 31121 14053 0 31123 31125
refl 31118
law 31127
subst 31120 0 14053 31126 31128
= 1 31119
mul0 5
law 31131
subst 31130 31118 0 31132 31128
subst 11809 31118 31113 31129 31133
mul0 59
law 31135
subst 31117 0 31113 31134 31136
mp 31114 31115 31137
* 419 6
= 31139 1
+ 82 69
* 419 5
+ 31142 419
= 31143 1
+ 83 69
+ 28184 419
= 31146 1
+ 59 5
* 17 31148
+ 69 17
* 112 31150
= 31151 324
= 1 29932
mulS 5 1
law 31154
refl 221
law 31156
subst 31153 221 31148 31155 31157
refl 31149
law 31159
subst 31152 31148 221 31158 31160
= 1 31151
+ 69 1
* 112 31163
+ 28184 324
= 31164 31165
spec 10831 59 10832
spec 31166 5 31167
subst 31162 31149 31145 31168 31160
subst 31147 31149 31109 31161 31169
= 31143 27314
refl 31141
law 31172
subst 31171 82 83 3258 31173
subst 31144 31145 31109 31170 31174
mulS 69 1
law 31176
subst 31140 31141 31109 31175 31177
intro 31178
gen 31179
mp 31112 31138 31180
gen 31181
gen 31182
mp 87 31107 31183
intro 31184
* 4916 5
= 31186 1
* 1 18
* 5 4916
= 31189 1
+ 10777 64
+ 2812 7363
= 31192 1
+ 70 64
+ 148 7363
= 31195 11250
spec 66 1 3258
spec 65 5 31197
refl 31194
law 31199
subst 31196 64 59 31198 31200
= 31192 30004
spec 65 17 31197
refl 31191
law 31204
subst 31202 10777 70 31203 31205
subst 31193 31194 77 31201 31206
* 5 113
+ 2812 59
= 31208 31209
spec 73 17 10852
spec 31210 5 31211
subst 31190 31191 77 31207 31212
* 4916 1
* 1 4916
= 31214 31215
spec 66 18 3258
spec 31216 1 31217
subst 31187 31188 77 31213 31218
gen 31219
gen 31220
gen 31221
mp 81 31185 31222
intro 31223
* 17 30124
+ 69 220
= 31225 31226
imp 72 31227
all 31228
* 5 14107
+ 59 31118
= 31230 31231
ind 72
* 17 14115
= 31234 1
= 69 1
+ 59 0
+ 69 0
= 31238 31163
refl 31237
law 31240
subst 31239 0 31118 31133 31241
= 1 31238
add0 59
law 31244
subst 31243 31237 59 31245 31241
subst 31236 31237 31231 31242 31246
= 31234 70
refl 31230
law 31249
subst 31248 14107 1 14122 31250
subst 31235 59 31231 31247 31251
mp 31232 31233 31252
* 112 30139
= 31254 1
* 17 9
* 112 30137
= 31257 1
+ 68 17
* 112 18
+ 31260 112
= 31261 1
+ 71 17
+ 419 148
+ 31264 112
= 31265 1
+ 70 17
+ 69 31267
+ 148 112
+ 419 31269
= 31270 8456
mulS 17 1
law 31272
subst 29852 220 31267 31273 29854
refl 31268
law 31275
subst 31271 31267 220 31274 31276
+ 31264 1
+ 419 11250
= 31278 31279
+ 9887 5
+ 31281 1
+ 9887 8
= 31282 31283
all 31284
spec 23 69 3258
spec 31285 70 31286
spec 31280 17 31287
subst 31266 31268 31226 31277 31288
= 31261 11339
refl 31259
law 31291
subst 31290 68 71 3258 31292
subst 31262 31263 31226 31289 31293
mulS 17 8
law 31295
subst 31258 31259 31226 31294 31296
= 31254 324
refl 31225
law 31299
subst 31298 30124 9 30142 31300
subst 31255 31256 31226 31297 31301
intro 31302
gen 31303
mp 31229 31253 31304
gen 31305
gen 31306
mp 75 31224 31307
intro 31308
= 221 29043
imp 65 31310
all 31311
= 14053 48
ind 65
= 31118 1
subst 31315 0 48 11737 31123
mp 31313 31314 31316
= 29932 1
= 31150 1
+ 64 5
= 1 22439
spec 62 1 3258
spec 61 5 31322
refl 29043
law 31324
subst 31321 29043 31320 31323 31325
= 31150 42
refl 31148
law 31328
subst 31327 59 64 3258 31329
subst 31319 31320 29043 31326 31330
subst 31318 31148 29043 31331 31155
intro 31332
gen 31333
mp 31312 31317 31334
gen 31335
mp 67 31309 31336
intro 31337
* 6 193
+ 221 193
= 31339 31340
imp 61 31341
all 31342
+ 14053 0
= 29166 31344
ind 61
= 29170 1
+ 31118 0
= 1 31348
add0 14053
law 31350
refl 31344
law 31352
subst 31349 31344 14053 31351 31353
subst 11809 14053 31344 31354 31126
subst 31347 0 31344 31355 29174
mp 31345 31346 31356
* 168 6
= 31358 1
+ 267 168
= 31360 1
+ 60 6
+ 69 5
+ 31363 168
= 31364 1
+ 60 5
s 31366
+ 31363 17
s 31368
= 31369 1
+ 31148 1
s 31371
+ 31150 5
s 31373
= 31374 1
+ 31148 193
+ 31150 6
= 31377 30357
refl 31376
law 31379
subst 31378 31148 221 31158 31380
= 1 31377
addS 31148 1
law 31383
subst 31382 31376 31372 31384 31380
subst 31375 31376 31340 31381 31385
= 31369 193
+ 31363 1
+ 31163 5
= 31388 31389
+ 516 1
+ 8456 5
= 31391 31392
all 31393
spec 29 59 3258
spec 31394 1 31395
spec 31390 5 31396
refl 31367
law 31398
subst 31387 31366 31371 31397 31399
subst 31370 31372 31340 31386 31400
addS 60 5
law 31402
subst 31365 31367 31340 31401 31403
= 31360 30361
subst 31405 58 60 3258 29287
subst 31361 31362 31340 31404 31406
mulS 6 1
law 31408
subst 31359 29285 31340 31407 31409
intro 31410
gen 31411
mp 31343 31357 31412
gen 31413
mp 63 31338 31414
intro 31415
* 51 193
= 31417 193
imp 56 31418
all 31419
* 51 0
= 31421 0
ind 56
mul0 51
law 31424
mp 31422 31423 31425
* 51 6
= 31427 1
+ 55 51
+ 233 51
= 31430 1
+ 55 0
s 31432
+ 233 0
s 31434
= 31435 1
s 55
= 234 193
refl 31437
law 31439
subst 31438 55 1 3258 31440
= 31435 193
add0 55
law 31443
refl 31433
law 31445
subst 31442 31432 55 31444 31446
subst 31436 31437 193 31441 31447
addS 55 0
law 31449
subst 31431 31433 193 31448 31450
mulS 51 1
law 31452
subst 31428 31429 193 31451 31453
intro 31454
gen 31455
mp 31420 31426 31456
mp 57 31416 31457
intro 31458
= 2844 1
+ 14053 1
+ 31118 5
= 31462 1
= 31462 13
refl 31461
law 31465
subst 31464 14053 0 31123 31466
subst 31463 2 1 31095 31467
mulS 1 0
law 31469
subst 31460 31461 1 31468 31470
gen 31471
mp 54 31459 31472
intro 31473
* 0 193
= 31475 0
imp 49 31476
all 31477
* 0 0
= 31479 0
ind 49
mul0 0
law 31482
mp 31480 31481 31483
* 0 6
= 31485 1
+ 48 0
+ 11703 0
= 31488 1
add0 48
law 31490
subst 31489 48 0 3258 31491
mulS 0 1
law 31493
subst 31486 31487 0 31492 31494
intro 31495
gen 31496
mp 31478 31484 31497
mp 50 31474 31498
intro 31499
= 113 25
imp 31501 9166
= 128 8
imp 31503 29865
all 31504
spec 40 17 3258
spec 31505 5 31506
spec 31502 1 31507
= 135 1
= 30414 1
subst 31510 13 8 9739 3258
subst 31509 42 8 31511 30450
mp 36 31508 31512
intro 31513
gen 31514
gen 31515
gen 31516
mp 47 31500 31517
intro 31518
+ 17 193
= 31520 30124
imp 31521 37
imp 38 31522
all 31523
= 14115 14107
imp 31525 104
ind 38
subst 31075 14107 1 14122 3258
subst 7187 14115 1 31528 30373
intro 31529
mp 31526 31527 31530
= 30409 9
inj 25 8
law 31533
+ 112 6
= 31535 1
subst 31536 30124 9 30142 3258
= 1 31535
addS 17 1
law 31539
refl 31520
law 31541
subst 31538 31520 30409 31540 31542
subst 30412 31520 9 31537 31543
mp 31532 31534 31544
mp 36 3258 31545
intro 31546
intro 31547
gen 31548
mp 31524 31531 31549
gen 31550
gen 31551
mp 41 31519 31552
intro 31553
+ 112 18
= 31555 1
+ 4916 5
= 31557 1
+ 9724 1
+ 11559 1
= 31560 25788
spec 11571 17 11572
spec 31561 1 31562
= 31557 13
refl 19
law 31565
subst 31564 18 9724 11630 31566
subst 31558 31559 31 31563 31567
= 1 31557
= 4917 25787
spec 18827 5 18828
spec 31570 1 31571
subst 31569 19 20 31572 31566
subst 31556 19 31 31568 31573
gen 31574
gen 31575
gen 31576
mp 35 31554 31577
intro 31578
+ 17 13
+ 135 17
= 1 31581
spec 18827 1 18828
spec 11570 5 31583
refl 26
law 31585
subst 31582 26 31580 31584 31586
= 31555 113
refl 20
law 31589
subst 31588 8 13 25337 31590
subst 31556 31580 26 31587 31591
subst 31558 20 26 31592 31572
gen 31593
gen 31594
gen 31595
mp 30 31579 31596
intro 31597
+ 18 193
+ 17 30124
= 31599 31600
imp 21 31601
all 31602
+ 8 0
+ 5 14107
= 31604 31605
ind 21
+ 18 0
= 31608 1
= 18 25
= 1 14115
refl 14107
law 31612
subst 31611 14107 1 14122 31613
subst 31610 1 14107 31614 4963
add0 8
law 31616
subst 31609 8 31605 31615 31617
mp 31606 31607 31618
+ 4916 6
= 31620 1
s 19
s 31557
= 31623 1
s 20
s 31555
= 31626 1
+ 17 9
+ 112 30137
= 31629 113
refl 31628
law 31631
subst 31630 9 30124 30145 31632
= 1 31629
addS 17 8
law 31635
subst 31634 31628 31625 31636 31632
subst 31627 31628 31600 31633 31637
= 31623 193
refl 31622
law 31640
subst 31639 19 20 3258 31641
subst 31624 31625 31600 31638 31642
addS 18 1
law 31644
subst 31621 31622 31600 31643 31645
intro 31646
gen 31647
mp 31603 31619 31648
gen 31649
gen 31650
mp 24 31598 31651
intro 31652
= 30124 27495
imp 14 31654
all 31655
= 14107 2
ind 14
= 1 21839
refl 2
law 31660
subst 31659 2 1 31095 31661
subst 14116 1 2 31662 14122
mp 31657 31658 31663
s 13
= 1 27498
spec 11 1 3258
spec 10 5 31667
subst 31666 27495 31665 31668 27561
= 30137 193
refl 9
law 31671
subst 31670 8 13 3258 31672
subst 30138 31665 27495 31669 31673
subst 30369 9 27495 31674 30142
intro 31675
gen 31676
mp 31656 31664 31677
gen 31678
mp 16 31653 31679
intro 31680
+ 6 193
s 30124
= 31682 31683
imp 10 31684
all 31685
+ 193 0
= 31687 27548
ind 10
+ 6 0
= 31690 1
subst 30311 1 14107 31614 30333
add0 193
law 31693
subst 31691 193 27548 31692 31694
mp 31688 31689 31695
+ 168 6
= 31697 1
s 7
s 27501
= 31700 1
s 9
s 30137
= 31703 193
refl 31702
law 31705
subst 31704 9 30124 30145 31706
= 31700 193
refl 31699
law 31709
subst 31708 7 9 3258 31710
subst 31701 31702 31683 31707 31711
addS 6 1
law 31713
subst 31698 31699 31683 31712 31714
intro 31715
gen 31716
mp 31686 31696 31717
gen 31718
mp 12 31681 31719
intro 31720
+ 0 193
= 31722 193
imp 3 31723
all 31724
+ 0 0
= 31726 0
ind 3
mp 31727 31728 17363
+ 0 6
= 31730 1
s 2
s 21839
= 31733 193
refl 31732
law 31735
subst 31734 2 1 3258 31736
addS 0 1
law 31738
subst 31731 31732 193 31737 31739
intro 31740
gen 31741
mp 31725 31729 31742
mp 4 31721 31743"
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
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part14.rest 9 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (n0 + (Nat.succ 0))) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = (n0 + (Nat.succ 0))) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (n0 + (Nat.succ 0))) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (n0 + (Nat.succ 0)))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = (n0 + (Nat.succ 0))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + (Nat.succ 0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) :=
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
