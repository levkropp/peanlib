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
= 85 0
imp 86 10
all 87
imp 88 10
* 6 2
= 90 4
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 0
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
* 0 2
* 14 6
= 104 105
imp 106 10
all 107
imp 108 10
= 104 14
imp 110 10
all 111
imp 112 10
imp 113 10
= 104 6
imp 115 10
all 116
imp 117 10
imp 114 118
imp 109 119
imp 119 109
imp 121 10
imp 120 122
imp 123 10
imp 103 124
all 125
all 126
all 127
= 85 14
imp 129 10
all 130
imp 131 10
+ 83 2
= 133 14
imp 134 10
all 135
imp 136 10
= 25 4
imp 138 10
all 139
imp 140 10
+ 5 2
= 142 14
imp 143 10
all 144
imp 145 10
= 2 82
imp 146 147
+ 14 2
= 149 4
imp 150 10
all 151
imp 152 10
v n5
+ 154 0
= 155 33
* 83 6
s 157
= 85 158
imp 159 10
all 160
imp 161 10
* 2 158
+ 163 83
= 14 164
imp 165 10
all 166
imp 167 10
imp 168 10
imp 162 169
imp 170 10
v n12
= 25 172
imp 173 10
all 174
imp 175 10
* 24 6
s 177
+ 178 2
s 24
* 180 0
s 181
= 179 182
imp 183 10
all 184
imp 185 10
* 2 182
+ 187 177
= 4 188
imp 189 10
all 190
imp 191 10
imp 192 10
imp 186 193
imp 194 10
imp 64 195
imp 176 196
all 197
all 198
s 154
+ 200 2
v n10
s 202
* 203 6
s 204
= 201 205
imp 206 10
all 207
imp 208 10
* 2 205
+ 210 154
= 14 211
imp 212 10
all 213
imp 214 10
imp 215 10
imp 209 216
imp 217 10
imp 218 10
imp 199 219
imp 220 10
imp 221 10
imp 171 222
imp 223 10
imp 224 10
all 225
imp 226 10
imp 227 10
all 228
imp 229 10
= 25 202
imp 231 10
all 232
imp 233 10
imp 234 196
all 235
all 236
s 40
* 238 6
s 239
= 142 240
imp 241 10
all 242
imp 243 10
* 2 240
+ 245 4
= 14 246
imp 247 10
all 248
imp 249 10
imp 250 10
imp 244 251
imp 252 10
imp 253 10
imp 237 254
imp 255 10
imp 256 10
imp 171 257
imp 258 10
imp 259 10
all 260
imp 261 10
imp 262 10
all 263
imp 264 10
= 25 40
imp 266 10
all 267
imp 268 10
imp 269 196
all 270
all 271
s 26
* 273 6
s 274
= 3 275
imp 276 10
all 277
imp 278 10
* 2 275
+ 280 0
= 14 281
imp 282 10
all 283
imp 284 10
imp 285 10
imp 279 286
imp 287 10
imp 288 10
imp 272 289
imp 290 10
imp 291 10
imp 171 292
imp 293 10
imp 294 10
all 295
imp 296 10
imp 297 10
all 298
imp 299 10
* 90 4
= 301 14
imp 302 10
imp 300 303
imp 304 10
imp 305 10
imp 265 306
imp 307 10
imp 308 10
imp 230 309
imp 310 10
imp 311 10
imp 156 312
imp 313 10
imp 314 10
all 315
imp 316 10
imp 317 10
all 318
imp 319 10
imp 320 10
all 321
imp 322 10
imp 323 10
all 324
imp 325 10
imp 153 326
imp 327 10
imp 148 328
imp 329 10
imp 330 118
imp 141 331
imp 137 332
all 333
all 334
= 25 154
imp 336 10
all 337
imp 338 10
= 201 14
imp 340 10
all 341
imp 342 10
imp 343 147
= 149 154
imp 345 10
all 346
imp 347 10
= 155 40
v n13
= 25 350
imp 351 10
all 352
imp 353 10
imp 354 196
all 355
all 356
v n11
s 358
* 359 6
s 360
= 201 361
imp 362 10
all 363
imp 364 10
* 2 361
+ 366 154
= 14 367
imp 368 10
all 369
imp 370 10
imp 371 10
imp 365 372
imp 373 10
imp 374 10
imp 357 375
imp 376 10
imp 377 10
imp 171 378
imp 379 10
imp 380 10
all 381
imp 382 10
imp 383 10
all 384
imp 385 10
imp 386 309
imp 387 10
imp 388 10
imp 349 389
imp 390 10
imp 391 10
all 392
imp 393 10
imp 394 10
all 395
imp 396 10
imp 397 10
all 398
imp 399 10
imp 400 10
all 401
imp 402 10
imp 348 403
imp 404 10
imp 344 405
imp 406 10
imp 407 118
imp 339 408
imp 137 409
all 410
all 411
= 90 14
imp 413 10
all 414
imp 415 10
imp 412 416
all 417
imp 418 10
imp 335 419
imp 420 10
= 90 0
imp 422 10
all 423
imp 424 10
= 2 14
imp 96 426
imp 425 427
all 428
imp 429 10
imp 132 430
imp 431 10
= 133 6
imp 433 10
all 434
imp 435 10
* 6 26
s 437
+ 438 2
= 439 182
imp 440 10
all 441
imp 442 10
+ 187 437
= 4 444
imp 445 10
all 446
imp 447 10
imp 448 10
imp 443 449
imp 450 10
imp 64 451
imp 339 452
all 453
all 454
+ 273 2
* 1 6
s 457
= 456 458
imp 459 10
all 460
imp 461 10
* 2 458
+ 463 26
= 14 464
imp 465 10
all 466
imp 467 10
imp 468 10
imp 462 469
imp 470 10
imp 471 10
imp 455 472
imp 473 10
imp 474 10
imp 171 475
imp 476 10
imp 477 10
all 478
imp 479 10
imp 480 10
all 481
imp 482 10
imp 483 10
imp 436 484
imp 485 10
imp 486 10
imp 432 487
imp 488 10
imp 489 10
all 490
imp 491 10
imp 492 10
all 493
imp 494 10
imp 495 10
imp 496 95
imp 421 497
imp 132 498
all 499
all 500
imp 501 10
imp 128 502
imp 503 10
imp 504 10
imp 81 505
imp 506 10"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
imp 231 89
all 747
imp 748 89
imp 749 206
all 750
imp 298 298
imp 102 752
all 753
imp 754 89
imp 92 755
imp 756 89
imp 757 89
imp 102 758
imp 759 89
all 760
+ 69 1
= 762 127
imp 763 89
imp 453 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
imp 259 772
all 773
all 774
= 17 0
= 1 127
imp 776 777
+ 268 5
= 779 142
imp 780 89
all 781
imp 782 89
imp 783 89
imp 453 784
imp 785 89
imp 523 786
imp 787 89
imp 778 788
imp 789 89
imp 766 790
all 791
all 792
all 793
all 794
= 5 0
= 1 17
imp 796 797
+ 70 5
= 799 127
imp 800 89
all 801
imp 802 89
imp 803 89
imp 409 804
imp 805 89
imp 255 806
imp 807 89
imp 798 808
imp 809 89
imp 810 89
all 811
imp 812 89
all 813
all 814
imp 446 298
imp 527 816
all 817
imp 818 89
imp 298 819
imp 820 89
imp 821 89
imp 446 822
imp 823 89
imp 527 298
imp 446 825
all 826
imp 827 89
imp 446 828
imp 829 89
imp 830 89
imp 298 831
imp 832 89
imp 824 833
all 834
all 835
all 836
= 268 18
imp 838 89
all 839
imp 840 89
= 268 5
imp 842 89
all 843
imp 844 89
imp 841 845
imp 272 846
all 847
all 848
all 849
imp 841 272
imp 845 851
all 852
all 853
all 854
+ 17 163
+ 0 268
= 856 857
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
imp 863 89
= 70 5
imp 865 89
all 866
imp 867 89
imp 864 868
all 869
all 870
* 394 5
+ 142 872
* 394 1
+ 127 874
= 873 875
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
+ 127 872
+ 17 874
= 883 884
imp 885 89
all 886
imp 887 89
imp 888 89
all 889
imp 890 89
= 873 884
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 891 898
imp 882 899
all 900
all 901
all 902
all 903
* 142 5
+ 127 905
* 142 1
+ 17 907
= 906 908
imp 909 89
all 910
imp 911 89
imp 912 89
all 913
imp 914 89
+ 17 905
+ 127 907
= 916 917
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 915 924
all 925
all 926
all 927
= 907 127
imp 929 89
all 930
imp 931 89
imp 915 891
imp 932 933
all 934
all 935
all 936
all 937
imp 868 864
all 939
all 940
imp 398 298
imp 527 942
all 943
imp 944 89
imp 527 945
imp 946 89
imp 947 89
imp 446 948
imp 949 89
imp 446 942
all 951
imp 952 89
imp 527 953
imp 954 89
imp 955 89
imp 298 956
imp 957 89
imp 950 958
imp 882 959
all 960
all 961
all 962
all 963
imp 776 796
= 7 142
imp 966 89
all 967
imp 968 89
+ 378 1
= 970 142
imp 971 89
imp 969 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 523 977
imp 978 89
imp 965 979
imp 980 89
imp 766 981
all 982
all 983
all 984
all 985
imp 796 206
imp 255 769
imp 988 89
imp 987 989
imp 990 89
imp 991 89
all 992
imp 993 89
all 994
all 995
= 695 394
imp 997 89
all 998
imp 999 89
* 142 127
+ 1001 17
= 1002 394
imp 1003 89
imp 1000 1004
imp 1005 89
= 7 394
imp 1007 89
all 1008
imp 1009 89
+ 905 1
= 1011 394
imp 1012 89
imp 1010 1013
imp 1014 89
= 127 5
= 17 1
imp 1017 89
imp 1016 1018
imp 1019 89
imp 1015 1020
imp 1006 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
imp 790 766
imp 981 1029
imp 523 1030
all 1031
all 1032
all 1033
all 1034
imp 790 763
imp 981 1036
all 1037
all 1038
all 1039
all 1040
+ 142 268
= 856 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 810 1049
all 1050
all 1051
all 1052
= 127 0
= 5 17
imp 1054 1055
= 184 142
imp 1057 89
all 1058
imp 1059 89
+ 907 17
= 1061 127
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 389 1068
imp 1069 89
imp 1056 1070
imp 1071 89
imp 398 825
all 1073
imp 1074 89
imp 446 1075
imp 1076 89
imp 1077 89
imp 527 1078
imp 1079 89
imp 958 1080
imp 1072 1081
all 1082
all 1083
all 1084
all 1085
imp 824 89
all 1087
imp 1088 89
imp 405 1089
all 1090
all 1091
all 1092
all 1089
all 1094
imp 868 845
imp 272 1096
all 1097
all 1098
all 1099
* 378 1
= 1101 163
imp 1102 89
all 1103
imp 1104 89
imp 868 1105
all 1106
all 1107
all 1108
imp 776 89
imp 1105 868
imp 1110 1111
all 1112
all 1113
all 1114
= 268 394
imp 1116 89
all 1117
imp 1118 89
= 268 142
imp 1120 89
all 1121
imp 1122 89
= 59 542
imp 1124 89
all 1125
imp 1126 89
imp 398 527
imp 1127 1128
all 1129
imp 1130 89
imp 1123 1131
imp 1132 89
imp 1133 89
imp 1119 1134
imp 1135 89
* 17 394
= 59 1137
imp 1138 89
all 1139
imp 1140 89
* 17 142
= 59 1142
imp 1143 89
all 1144
imp 1145 89
* 17 127
= 59 1147
imp 1148 89
all 1149
imp 1150 89
imp 1146 1151
imp 1141 1152
imp 1136 1153
all 1154
all 1155
all 1156
all 1157
all 1158
imp 119 868
all 1160
all 1161
= 1 51
imp 298 1163
imp 446 1164
all 1165
= 55 17
imp 1167 89
all 1168
imp 1169 89
= 59 51
imp 1171 89
all 1172
imp 1173 89
imp 298 1174
imp 446 1175
all 1176
imp 1177 89
imp 97 1178
imp 1179 89
imp 1180 89
imp 1170 1181
imp 1182 89
imp 1166 1183
all 1184
all 1185
imp 446 1163
imp 298 1187
all 1188
= 59 378
imp 1190 89
all 1191
imp 1192 89
imp 1193 446
imp 446 1193
imp 1195 89
imp 1194 1196
imp 1197 89
imp 1189 1198
all 1199
all 1200
all 1201
imp 527 1163
imp 298 1203
all 1204
imp 1193 298
imp 298 1193
imp 1207 89
imp 1206 1208
imp 1209 89
imp 1205 1210
all 1211
all 1212
all 1213
s 51
+ 1215 1
= 1216 127
imp 1217 89
all 1218
imp 1219 89
imp 1163 89
imp 1221 777
imp 527 1222
all 1223
imp 1224 89
imp 1220 1225
imp 1226 89
imp 272 89
imp 1228 845
imp 276 1229
imp 1229 276
imp 1231 89
imp 1230 1232
imp 1233 89
imp 1227 1234
all 1235
all 1236
all 1237
= 1216 5
imp 1239 89
all 1240
imp 1241 89
= 1 5
imp 1221 1243
imp 298 1244
all 1245
imp 1246 89
imp 1242 1247
imp 1248 89
imp 1249 89
imp 1243 89
imp 1251 89
imp 1221 1252
imp 1253 89
imp 1254 89
imp 298 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1250 1260
imp 1242 1261
all 1262
= 48 5
imp 1264 89
all 1265
imp 1266 89
imp 1267 206
all 1268
imp 796 89
imp 207 1270
imp 868 1271
all 1272
all 1273
imp 207 123
imp 868 1275
all 1276
all 1277
imp 409 89
imp 1242 1279
imp 1280 89
imp 1281 89
imp 298 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1250 1287
imp 1242 1288
all 1289
* 0 0
+ 1291 1
= 1292 0
imp 1293 89
all 1294
imp 1295 89
* 51 51
= 246 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 1296 1302
imp 1303 89
imp 201 89
imp 1305 219
all 1306
all 1307
s 369
+ 1309 1
* 6 6
= 1310 1311
imp 1312 89
all 1313
imp 1314 89
all 1315
+ 369 1
= 1317 369
imp 1318 89
all 1319
imp 1320 89
imp 1315 89
imp 1321 1322
imp 1323 89
all 1324
= 1317 17
imp 1326 89
all 1327
imp 1328 89
= 184 1311
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1329 1334
imp 1335 89
= 1317 313
imp 1337 89
all 1338
imp 1339 89
s 313
+ 1341 1
= 1342 1311
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1340 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1336 1352
all 1353
all 1354
imp 1336 89
all 1356
imp 1357 89
all 1358
= 5 51
imp 1360 89
imp 202 1250
imp 1361 1362
imp 868 1363
all 1364
all 1365
= 1216 17
imp 1367 89
all 1368
imp 1369 89
imp 201 1250
imp 1370 1371
imp 868 1372
all 1373
all 1374
= 592 127
imp 1376 89
all 1377
imp 1378 89
s 161
+ 1380 1
= 1381 163
imp 1382 89
all 1383
imp 1384 89
imp 123 1385
imp 255 1386
imp 1379 1387
all 1388
all 1389
all 1390
all 1391
= 7 369
imp 1393 89
all 1394
imp 1395 89
imp 1242 1396
all 1397
imp 1336 409
imp 1370 1399
all 1400
all 1401
all 1399
imp 1242 1403
all 1404
* 17 17
+ 1406 1
= 1407 127
imp 1408 89
all 1409
imp 1410 89
= 1317 127
imp 1412 89
all 1413
imp 1414 89
= 695 1311
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1415 1420
imp 1421 89
imp 1422 123
imp 1411 1423
all 1424
all 1425
all 1426
all 1423
imp 298 89
imp 1428 1429
imp 1242 1430
all 1431
imp 1432 89
imp 1242 1433
imp 1434 89
imp 1249 1435
imp 1435 1249
imp 1437 89
imp 1436 1438
imp 1439 89
all 1440
imp 446 89
imp 219 1442
imp 1242 1443
all 1444
imp 1221 797
imp 446 1446
all 1447
imp 1448 89
imp 1370 1449
imp 1450 89
imp 1445 1451
imp 1333 1452
imp 1370 1453
all 1454
all 1455
= 1216 1215
imp 1457 89
all 1458
imp 1459 89
= 59 1215
imp 1461 89
all 1462
imp 1463 89
= 1 1215
imp 1221 1465
imp 1464 1466
all 1467
imp 1468 89
imp 1460 1469
imp 1470 89
imp 1249 1429
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1221 1476
all 1477
* 51 5
s 1479
= 1216 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 51
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1484 1491
imp 1492 89
= 184 0
imp 1494 89
all 1495
imp 1496 89
* 5 394
s 1498
+ 1499 1
s 183
* 1501 127
s 1502
= 1500 1503
imp 1504 89
all 1505
imp 1506 89
* 1 1503
+ 1508 1498
= 142 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1507 1514
imp 1515 89
imp 355 1516
imp 1497 1517
all 1518
all 1519
imp 1493 89
imp 1520 1521
imp 1522 89
imp 1523 89
imp 1493 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
all 1532
* 183 720
s 1534
= 7 1535
imp 1536 89
all 1537
imp 1538 89
v n9
* 1 1535
+ 1541 5
= 1540 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1539 1547
imp 1548 89
imp 1549 558
imp 541 1550
all 1551
all 1552
= 184 127
imp 1554 89
all 1555
imp 1556 89
= 394 673
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 671 1562
imp 1563 89
imp 1564 558
imp 1557 1565
imp 1553 1566
all 1567
all 1568
all 1569
all 1570
all 1571
all 1572
all 1573
* 5 549
s 1575
+ 1576 1
= 1577 1503
imp 1578 89
all 1579
imp 1580 89
+ 1508 1575
= 142 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
imp 355 1589
imp 713 1590
all 1591
all 1592
imp 709 89
imp 1593 1594
imp 1595 89
imp 1596 89
imp 1493 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
s 542
= 184 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 1590
all 1611
all 1612
* 127 394
s 1614
+ 1615 1
s 591
* 1617 5
s 1618
= 1616 1619
imp 1620 89
all 1621
imp 1622 89
* 1 1619
+ 1624 1614
= 17 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1623 1630
imp 1631 89
imp 1632 89
imp 1613 1633
imp 1634 89
imp 1635 89
imp 1493 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1605 1644
all 1645
all 1646
all 1647
= 143 51
imp 1649 89
all 1650
imp 1651 89
imp 1652 796
= 184 549
imp 1654 89
all 1655
imp 1656 89
* 5 1540
s 1658
+ 1659 1
= 1660 1503
imp 1661 89
all 1662
imp 1663 89
+ 1508 1658
= 142 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1664 1670
imp 1671 89
imp 355 1672
imp 1657 1673
all 1674
all 1675
* 593 5
s 1677
= 695 1678
imp 1679 89
all 1680
imp 1681 89
* 1 1678
+ 1683 127
= 17 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1682 1689
imp 1690 89
imp 1691 89
imp 1676 1692
imp 1693 89
imp 1694 89
imp 1493 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
= 64 127
imp 1704 89
imp 1703 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
= 1216 142
imp 1711 89
all 1712
imp 1713 89
= 907 5
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1110 1719
imp 1714 1720
imp 1721 89
imp 1710 1722
imp 1723 89
imp 1724 89
imp 965 1725
imp 1726 89
imp 1727 89
imp 1653 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
all 1736
all 1737
imp 1605 89
all 1739
imp 1740 89
all 1741
all 1742
= 0 0
imp 201 1744
+ 142 127
= 1746 394
v n10
= 184 1748
imp 1749 89
all 1750
imp 1751 89
* 183 5
s 1753
+ 1754 1
= 1755 1503
imp 1756 89
all 1757
imp 1758 89
+ 1508 1753
= 142 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1759 1765
imp 1766 89
imp 355 1767
imp 1752 1768
all 1769
all 1770
+ 593 1
s 720
* 1773 5
s 1774
= 1772 1775
imp 1776 89
all 1777
imp 1778 89
* 1 1775
+ 1780 394
= 17 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1779 1786
imp 1787 89
imp 1788 89
imp 1771 1789
imp 1790 89
imp 1791 89
imp 1493 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
= 184 1540
imp 1801 89
all 1802
imp 1803 89
imp 1804 1768
all 1805
all 1806
s 549
* 1808 5
s 1809
= 592 1810
imp 1811 89
all 1812
imp 1813 89
* 1 1810
+ 1815 142
= 17 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1814 1821
imp 1822 89
imp 1823 89
imp 1807 1824
imp 1825 89
imp 1826 89
imp 1493 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
= 184 720
imp 1836 89
all 1837
imp 1838 89
imp 1839 1768
all 1840
all 1841
* 1606 5
s 1843
= 695 1844
imp 1845 89
all 1846
imp 1847 89
* 1 1844
+ 1849 127
= 17 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1848 1855
imp 1856 89
imp 1857 89
imp 1842 1858
imp 1859 89
imp 1860 89
imp 1493 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
* 59 0
= 1870 17
imp 1871 89
imp 1869 1872
imp 1873 89
imp 1874 89
imp 1835 1875
imp 1876 89
imp 1877 89
imp 1800 1878
imp 1879 89
imp 1880 89
imp 1747 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 219 1895
imp 1896 89
imp 1745 1897
imp 1898 89
imp 201 1899
all 1900
all 1901
imp 1497 1768
all 1903
all 1904
imp 1905 1521
imp 1906 89
imp 1907 89
imp 1493 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 713 1768
all 1917
all 1918
imp 1919 1594
imp 1920 89
imp 1921 89
imp 1493 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1610 1768
all 1931
all 1932
* 591 127
s 1934
+ 1935 1
= 1936 1619
imp 1937 89
all 1938
imp 1939 89
+ 1624 1934
= 17 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1940 1946
imp 1947 89
imp 1948 89
imp 1933 1949
imp 1950 89
imp 1951 89
imp 1493 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1930 1960
all 1961
all 1962
imp 1930 89
all 1964
imp 1965 89
all 1966
+ 394 127
= 1968 542
v n11
= 184 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 1768
all 1975
all 1976
s 1540
* 1978 5
s 1979
= 1772 1980
imp 1981 89
all 1982
imp 1983 89
* 1 1980
+ 1985 394
= 17 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1984 1991
imp 1992 89
imp 1993 89
imp 1977 1994
imp 1995 89
imp 1996 89
imp 1493 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
= 592 1775
imp 2006 89
all 2007
imp 2008 89
+ 1780 142
= 17 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2009 2015
imp 2016 89
imp 2017 89
imp 1771 2018
imp 2019 89
imp 2020 89
imp 1493 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
* 59 142
= 2030 17
+ 1808 1
= 2032 542
imp 2033 89
all 2034
imp 2035 89
= 142 0
imp 2036 2037
+ 542 1
= 2039 549
imp 2040 89
all 2041
imp 2042 89
+ 1540 127
= 2044 1748
v n15
= 184 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 1768
all 2051
all 2052
v n13
s 2054
* 2055 5
s 2056
= 1772 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 394
= 17 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
imp 2070 89
imp 2053 2071
imp 2072 89
imp 2073 89
imp 1493 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
v n14
= 184 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 1768
all 2088
all 2089
v n12
s 2091
* 2092 5
s 2093
= 592 2094
imp 2095 89
all 2096
imp 2097 89
* 1 2094
+ 2099 142
= 17 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2098 2105
imp 2106 89
imp 2107 89
imp 2090 2108
imp 2109 89
imp 2110 89
imp 1493 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
* 59 720
= 2120 17
imp 2121 89
imp 1869 2122
imp 2123 89
imp 2124 89
imp 2119 2125
imp 2126 89
imp 2127 89
imp 2082 2128
imp 2129 89
imp 2130 89
imp 2045 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2043 2145
imp 2146 89
imp 2038 2147
imp 2148 89
imp 2031 2149
imp 1869 2150
imp 2029 2151
imp 2005 2152
imp 1969 2153
all 2154
all 2155
all 2156
all 2157
all 2158
all 2159
all 2160
= 7 0
imp 2162 89
all 2163
imp 2164 89
= 51 0
imp 2165 2166
+ 0 127
= 2168 142
= 1772 1810
imp 2170 89
all 2171
imp 2172 89
+ 1815 394
= 17 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2173 2179
imp 2180 89
imp 2181 89
imp 1807 2182
imp 2183 89
imp 2184 89
imp 1493 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
= 592 1480
imp 2194 89
all 2195
imp 2196 89
+ 1485 142
= 17 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2197 2203
imp 2204 89
imp 2205 89
imp 1905 2206
imp 2207 89
imp 2208 89
imp 1493 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
* 59 51
= 2218 17
imp 2219 89
imp 1869 2220
imp 2221 89
imp 2222 89
imp 2217 2223
imp 2224 89
imp 2225 89
imp 2193 2226
imp 2227 89
imp 2228 89
imp 2169 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 112 2243
imp 2244 89
imp 2167 2245
imp 2246 89
all 2247
= 695 1480
imp 2249 89
all 2250
imp 2251 89
+ 1485 127
= 17 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2252 2258
imp 2259 89
imp 2260 89
imp 1905 2261
imp 2262 89
imp 2263 89
imp 1493 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 1163
all 2273
= 695 1619
imp 2275 89
all 2276
imp 2277 89
+ 1624 127
= 17 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2278 2284
imp 2285 89
imp 2286 89
imp 1933 2287
imp 2288 89
imp 2289 89
imp 1493 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 1657 1768
all 2299
all 2300
imp 2301 1692
imp 2302 89
imp 2303 89
imp 1493 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
* 183 1
= 5 2313
imp 2314 89
imp 2312 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2298 2320
all 2321
all 2322
= 592 1678
imp 2324 89
all 2325
imp 2326 89
+ 1683 142
= 17 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2327 2333
imp 2334 89
imp 2335 89
imp 2301 2336
imp 2337 89
imp 2338 89
imp 1493 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2312 119
imp 2347 2348
all 2349
all 2350
all 2351
imp 1869 2031
imp 2029 2353
imp 2005 2354
imp 1969 2355
imp 2149 2356
all 2357
all 2358
all 2359
all 2360
all 2361
all 2362
all 2363
+ 313 17
= 2365 142
= 1772 142
imp 2367 89
all 2368
imp 2369 89
imp 2370 796
= 143 394
imp 2372 89
all 2373
imp 2374 89
+ 549 127
= 2376 720
= 184 2054
imp 2378 89
all 2379
imp 2380 89
imp 2381 1768
all 2382
all 2383
s 1970
* 2385 5
s 2386
= 1772 2387
imp 2388 89
all 2389
imp 2390 89
* 1 2387
+ 2392 394
= 17 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2391 2398
imp 2399 89
imp 2400 89
imp 2384 2401
imp 2402 89
imp 2403 89
imp 1493 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
= 184 2091
imp 2413 89
all 2414
imp 2415 89
imp 2416 1768
all 2417
all 2418
s 1748
* 2420 5
s 2421
= 592 2422
imp 2423 89
all 2424
imp 2425 89
* 1 2422
+ 2427 142
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
imp 2435 89
imp 2419 2436
imp 2437 89
imp 2438 89
imp 1493 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
* 59 394
= 2448 17
imp 2449 89
imp 1869 2450
imp 2451 89
imp 2452 89
imp 2447 2453
imp 2454 89
imp 2455 89
imp 2412 2456
imp 2457 89
imp 2458 89
imp 2377 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2375 2473
imp 2474 89
imp 2371 2475
imp 2476 89
= 1772 591
imp 2478 89
all 2479
imp 2480 89
imp 2481 206
= 592 394
imp 2483 89
all 2484
imp 2485 89
+ 1808 127
= 2487 720
= 184 2092
imp 2489 89
all 2490
imp 2491 89
imp 2492 1768
all 2493
all 2494
s 2420
* 2496 5
s 2497
= 592 2498
imp 2499 89
all 2500
imp 2501 89
* 1 2498
+ 2503 142
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2502 2509
imp 2510 89
imp 2511 89
imp 2495 2512
imp 2513 89
imp 2514 89
imp 1493 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2031 89
imp 1869 2524
imp 2525 89
imp 2526 89
imp 2523 2527
imp 2528 89
imp 2529 89
imp 2412 2530
imp 2531 89
imp 2532 89
imp 2488 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2486 2547
imp 2548 89
imp 2482 2549
imp 2550 89
s 593
+ 2552 1
= 2553 591
imp 2554 89
all 2555
imp 2556 89
imp 2557 231
= 2487 1773
= 184 2055
imp 2560 89
all 2561
imp 2562 89
imp 2563 1768
all 2564
all 2565
s 2385
* 2567 5
s 2568
= 1772 2569
imp 2570 89
all 2571
imp 2572 89
* 1 2569
+ 2574 394
= 17 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2573 2580
imp 2581 89
imp 2582 89
imp 2566 2583
imp 2584 89
imp 2585 89
imp 1493 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
+ 394 142
* 59 2595
= 2596 17
imp 2597 89
imp 1869 2598
imp 2599 89
imp 2600 89
imp 2523 2601
imp 2602 89
imp 2603 89
imp 2594 2604
imp 2605 89
imp 2606 89
imp 2559 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 597 2621
imp 2622 89
imp 2558 2623
imp 2624 89
imp 2551 2625
imp 2477 2626
imp 2366 2627
all 2628
all 2629
all 2630
all 2631
all 2632
imp 1930 259
all 2634
all 2635
= 695 17
imp 2637 89
all 2638
imp 2639 89
imp 2640 206
imp 2029 2527
imp 2642 89
imp 2643 89
imp 2005 2644
imp 2645 89
imp 2646 89
imp 1969 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 405 2661
imp 2662 89
imp 2641 2663
imp 2664 89
imp 2665 206
imp 2640 2666
all 2667
all 2668
all 2669
imp 1379 796
= 128 142
imp 2672 89
all 2673
imp 2674 89
+ 542 127
= 2676 549
= 1772 2422
imp 2678 89
all 2679
imp 2680 89
+ 2427 394
= 17 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2681 2687
imp 2688 89
imp 2689 89
imp 2419 2690
imp 2691 89
imp 2692 89
imp 1493 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
= 592 1980
imp 2702 89
all 2703
imp 2704 89
+ 1985 142
= 17 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2705 2711
imp 2712 89
imp 2713 89
imp 1977 2714
imp 2715 89
imp 2716 89
imp 1493 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 2453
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
imp 2671 2747
imp 2748 89
imp 1379 206
imp 2725 2527
imp 2751 89
imp 2752 89
imp 2701 2753
imp 2754 89
imp 2755 89
imp 2677 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2675 2770
imp 2771 89
imp 2750 2772
imp 2773 89
imp 2774 119
imp 2749 2775
all 2776
all 2777
all 2778
all 2779
imp 195 2166
= 1746 142
imp 1835 2223
imp 2783 89
imp 2784 89
imp 2193 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 107 2802
imp 2803 89
imp 2781 2804
imp 2805 89
all 2806
= 592 313
imp 2808 89
all 2809
imp 2810 89
imp 2811 206
= 695 142
imp 2813 89
all 2814
imp 2815 89
+ 1606 127
= 2817 549
= 184 2385
imp 2819 89
all 2820
imp 2821 89
imp 2822 1768
all 2823
all 2824
s 1978
* 2826 5
s 2827
= 592 2828
imp 2829 89
all 2830
imp 2831 89
* 1 2828
+ 2833 142
= 17 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2832 2839
imp 2840 89
imp 2841 89
imp 2825 2842
imp 2843 89
imp 2844 89
imp 1493 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 2527
imp 2854 89
imp 2855 89
imp 2701 2856
imp 2857 89
imp 2858 89
imp 2818 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2816 2873
imp 2874 89
imp 2812 2875
imp 2876 89
+ 1617 1
= 2878 313
imp 2879 89
all 2880
imp 2881 89
imp 2882 231
= 695 591
imp 2884 89
all 2885
imp 2886 89
= 2817 1808
= 1772 2498
imp 2889 89
all 2890
imp 2891 89
+ 2503 394
= 17 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2892 2898
imp 2899 89
imp 2900 89
imp 2495 2901
imp 2902 89
imp 2903 89
imp 1493 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2853 2601
imp 2913 89
imp 2914 89
imp 2912 2915
imp 2916 89
imp 2917 89
imp 2888 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2887 2932
imp 2933 89
imp 2883 2934
imp 2935 89
imp 2877 2936
imp 2749 2937
all 2938
all 2939
all 2940
all 2941
imp 2665 89
all 2943
imp 2944 89
all 2945
all 2946
imp 1730 1721
all 2948
all 2949
all 2950
all 2951
= 7 51
imp 2953 89
all 2954
imp 2955 89
imp 2956 206
+ 51 127
= 2958 142
= 184 51
imp 2960 89
all 2961
imp 2962 89
imp 2963 1768
all 2964
all 2965
* 1215 5
s 2967
= 592 2968
imp 2969 89
all 2970
imp 2971 89
* 1 2968
+ 2973 142
= 17 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
imp 2981 89
imp 2966 2982
imp 2983 89
imp 2984 89
imp 1493 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 2527
imp 2994 89
imp 2995 89
imp 2193 2996
imp 2997 89
imp 2998 89
imp 2959 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 259 3013
imp 3014 89
imp 2957 3015
imp 3016 89
all 3017
imp 2963 206
= 2958 394
imp 1800 2996
imp 3021 89
imp 3022 89
imp 3020 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 255 3037
imp 3038 89
imp 3019 3039
imp 3040 89
imp 3041 1243
all 3042
all 3043
* 5 542
s 3045
+ 3046 1
= 3047 1503
imp 3048 89
all 3049
imp 3050 89
+ 1508 3045
= 142 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3051 3057
imp 3058 89
imp 355 3059
imp 1497 3060
all 3061
all 3062
imp 3063 2261
imp 3064 89
imp 3065 89
imp 1493 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 1163
all 3075
all 3076
+ 17 268
= 856 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
all 3085
all 3086
+ 1606 1
= 3088 549
imp 3089 89
all 3090
imp 3091 89
= 592 549
imp 3093 89
all 3094
imp 3095 89
* 549 0
+ 3097 542
s 3098
+ 3099 1
* 549 394
+ 3101 142
= 3100 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 776
+ 3102 1
= 3108 3098
imp 3109 89
all 3110
imp 3111 89
* 1748 720
+ 3113 549
+ 3114 127
* 1748 0
+ 3116 1540
= 3115 3117
* 2046 0
+ 3119 2083
= 184 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 1768
all 3125
all 3126
* 2054 0
+ 3128 2091
s 3129
* 3130 5
s 3131
= 1772 3132
imp 3133 89
all 3134
imp 3135 89
* 1 3132
+ 3137 394
= 17 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3136 3143
imp 3144 89
imp 3145 89
imp 3127 3146
imp 3147 89
imp 3148 89
imp 1493 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
* 2046 2054
+ 3158 2091
= 184 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 1768
all 3164
all 3165
* 2054 1970
+ 3167 1748
s 3168
* 3169 5
s 3170
= 592 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 142
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
imp 3184 89
imp 3166 3185
imp 3186 89
imp 3187 89
imp 1493 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
* 59 542
= 3197 17
imp 3198 89
imp 1869 3199
imp 3200 89
imp 3201 89
imp 3196 3202
imp 3203 89
imp 3204 89
imp 3157 3205
imp 3206 89
imp 3207 89
imp 3118 3208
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
imp 3112 3222
imp 3223 89
imp 3107 3224
imp 3225 89
= 3088 142
imp 3227 89
all 3228
imp 3229 89
imp 3230 796
= 143 542
imp 3232 89
all 3233
imp 3234 89
= 2376 1540
= 1772 2094
imp 3237 89
all 3238
imp 3239 89
+ 2099 394
= 17 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 3240 3246
imp 3247 89
imp 3248 89
imp 2090 3249
imp 3250 89
imp 3251 89
imp 1493 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 2456
imp 3261 89
imp 3262 89
imp 3236 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3235 3277
imp 3278 89
imp 3231 3279
imp 3280 89
= 246 394
imp 3282 89
all 3283
imp 3284 89
imp 3285 206
+ 394 1
= 3287 0
imp 3288 89
all 3289
imp 3290 89
+ 720 127
= 3292 0
= 1772 1480
imp 3294 89
all 3295
imp 3296 89
+ 1485 394
= 17 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3297 3303
imp 3304 89
imp 3305 89
imp 1905 3306
imp 3307 89
imp 3308 89
imp 1493 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
= 592 2387
imp 3318 89
all 3319
imp 3320 89
+ 2392 142
= 17 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3321 3327
imp 3328 89
imp 3329 89
imp 2384 3330
imp 3331 89
imp 3332 89
imp 1493 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 2527
imp 3342 89
imp 3343 89
imp 3317 3344
imp 3345 89
imp 3346 89
imp 3293 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3291 3361
imp 3362 89
imp 3286 3363
imp 3364 89
* 720 5
+ 142 3366
* 720 1
+ 378 3368
= 3367 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3365 3376
imp 3281 3377
imp 3226 3378
imp 3096 3379
imp 3092 3380
all 3381
all 3382
all 3383
all 3384
all 3385
all 3386
all 3387
imp 2557 776
imp 2523 3202
imp 3390 89
imp 3391 89
imp 2594 3392
imp 3393 89
imp 3394 89
imp 2559 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 597 3409
imp 3410 89
imp 3389 3411
imp 3412 89
= 17 8
imp 2551 3414
imp 2477 3415
imp 3413 3416
all 3417
all 3418
all 3419
all 3420
all 3421
+ 148 872
+ 127 17
+ 3424 874
= 3423 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 882 3432
all 3433
all 3434
all 3435
all 3436
+ 17 142
+ 3438 872
+ 17 127
+ 3440 874
= 3439 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 882 3448
all 3449
all 3450
all 3451
all 3452
* 542 5
+ 394 3454
* 542 1
+ 142 3456
= 3455 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
+ 127 3454
+ 17 3456
= 3465 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
+ 1968 3454
+ 148 3456
= 3474 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3473 3482
imp 3464 3483
all 3484
all 3485
all 3486
all 3487
all 3488
+ 161 872
+ 378 874
= 3490 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 882 3498
all 3499
all 3500
all 3501
all 3502
imp 405 216
imp 132 206
imp 3505 89
imp 3504 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
all 3511
all 3512
imp 298 119
imp 868 3514
all 3515
all 3516
imp 1174 1163
all 3518
imp 1174 89
imp 1249 3520
all 3521
imp 845 132
imp 1930 3523
all 3524
all 3525
imp 1249 3526
all 3527
imp 1930 868
imp 255 3529
all 3530
all 3531
+ 720 542
= 184 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 1768
all 3538
all 3539
+ 542 142
s 3541
* 3542 5
s 3543
= 695 3544
imp 3545 89
all 3546
imp 3547 89
* 1 3544
+ 3549 127
= 17 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3548 3555
imp 3556 89
imp 3557 89
imp 3540 3558
imp 3559 89
imp 3560 89
imp 1493 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 845
all 3570
all 3571
imp 1930 3572
all 3573
all 3574
= 592 1844
imp 3576 89
all 3577
imp 3578 89
+ 1849 142
= 17 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3579 3585
imp 3586 89
imp 3587 89
imp 1842 3588
imp 3589 89
imp 3590 89
imp 1493 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 2312 868
imp 3599 3600
all 3601
all 3602
imp 123 3603
all 3604
all 3605
imp 1930 845
all 3607
imp 123 3608
imp 255 3609
all 3610
all 3611
= 1216 394
imp 3613 89
all 3614
imp 3615 89
= 1 394
imp 1221 3617
imp 1127 3618
all 3619
imp 3620 89
imp 3616 3621
imp 3622 89
= 3287 17
imp 3624 89
all 3625
imp 3626 89
= 3424 5
imp 1060 206
= 143 17
imp 3630 89
all 3631
imp 3632 89
= 2376 394
imp 2447 2527
imp 3635 89
imp 3636 89
imp 1800 3637
imp 3638 89
imp 3639 89
imp 3634 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3633 3654
imp 3655 89
imp 3629 3656
imp 3657 89
= 874 5
imp 3659 89
all 3660
imp 3661 89
imp 3658 3662
imp 3628 3663
imp 3627 3664
imp 1000 3665
imp 2486 3666
imp 3623 3667
all 3668
all 3669
all 3670
all 3671
all 3672
imp 132 120
imp 405 206
imp 3675 89
imp 3674 3676
imp 3677 89
imp 3678 969
all 3679
imp 1557 206
= 2676 394
imp 1800 2753
imp 3683 89
imp 3684 89
imp 3682 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 132 3699
imp 3700 89
imp 3681 3701
imp 3702 89
imp 3703 1718
all 3704
imp 136 3705
imp 3680 3706
imp 1557 3707
imp 1227 3708
all 3709
all 3710
all 3711
imp 2665 845
all 3713
imp 409 3714
imp 207 3715
imp 1451 3716
all 3717
all 3718
= 1216 549
imp 3720 89
all 3721
imp 3722 89
= 59 720
imp 3724 89
all 3725
imp 3726 89
= 1 549
imp 1221 3728
imp 3727 3729
all 3730
imp 3731 89
imp 3723 3732
imp 3733 89
= 3088 2054
imp 3735 89
all 3736
imp 3737 89
= 592 2054
imp 3739 89
all 3740
imp 3741 89
* 2054 2091
+ 3743 542
s 3744
+ 3745 1
* 2054 394
+ 3747 142
= 3746 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 776
+ 3748 1
= 3754 3744
imp 3755 89
all 3756
imp 3757 89
v n16
* 3759 720
+ 3760 549
+ 3761 127
* 3759 2046
+ 3763 1540
= 3762 3764
v n21
v n20
* 3766 3767
+ 3768 2083
= 184 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 1768
all 3774
all 3775
v n19
v n18
* 3777 3778
+ 3779 2091
s 3780
* 3781 5
s 3782
= 1772 3783
imp 3784 89
all 3785
imp 3786 89
* 1 3783
+ 3788 394
= 17 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3787 3794
imp 3795 89
imp 3796 89
imp 3776 3797
imp 3798 89
imp 3799 89
imp 1493 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
* 3766 2054
+ 3809 2091
= 184 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 1768
all 3815
all 3816
* 3777 1970
+ 3818 1748
s 3819
* 3820 5
s 3821
= 592 3822
imp 3823 89
all 3824
imp 3825 89
* 1 3822
+ 3827 142
= 17 3828
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 3826 3833
imp 3834 89
imp 3835 89
imp 3817 3836
imp 3837 89
imp 3838 89
imp 1493 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 3202
imp 3848 89
imp 3849 89
imp 3808 3850
imp 3851 89
imp 3852 89
imp 3765 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3758 3867
imp 3868 89
imp 3753 3869
imp 3870 89
+ 2092 1
= 3872 394
imp 3873 89
all 3874
imp 3875 89
imp 3876 206
= 3287 2091
imp 3878 89
all 3879
imp 3880 89
= 3292 2046
= 184 3767
imp 3883 89
all 3884
imp 3885 89
imp 3886 1768
all 3887
all 3888
s 3778
* 3890 5
s 3891
= 1772 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 394
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
imp 3905 89
imp 3889 3906
imp 3907 89
imp 3908 89
imp 1493 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 3344
imp 3918 89
imp 3919 89
imp 3882 3920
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
imp 3881 3934
imp 3935 89
imp 3877 3936
imp 3937 89
* 2083 5
+ 142 3939
* 2083 1
+ 378 3941
= 3940 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3938 3949
imp 3281 3950
imp 3871 3951
imp 3742 3952
imp 3738 3953
all 3954
all 3955
all 3956
all 3957
all 3958
all 3959
= 246 549
imp 3961 89
all 3962
imp 3963 89
= 2878 549
imp 3965 89
all 3966
imp 3967 89
* 549 1606
+ 3969 0
s 3970
+ 3971 1
+ 3101 591
= 3972 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 776
+ 3973 1
= 3979 3970
imp 3980 89
all 3981
imp 3982 89
+ 3113 1808
+ 3984 127
* 1748 1978
+ 3986 0
= 3985 3987
s 2083
* 2046 3989
+ 3990 0
= 184 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 1768
all 3996
all 3997
* 2054 2092
+ 3999 0
s 4000
* 4001 5
s 4002
= 1772 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 394
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
imp 4016 89
imp 3998 4017
imp 4018 89
imp 4019 89
imp 1493 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
+ 3158 2092
= 184 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 1768
all 4034
all 4035
+ 3167 2420
s 4037
* 4038 5
s 4039
= 592 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 142
= 17 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
imp 4053 89
imp 4036 4054
imp 4055 89
imp 4056 89
imp 1493 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 3202
imp 4066 89
imp 4067 89
imp 4028 4068
imp 4069 89
imp 4070 89
imp 3988 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 3983 4085
imp 4086 89
imp 3978 4087
imp 4088 89
= 246 591
imp 4090 89
all 4091
imp 4092 89
imp 4093 796
= 592 0
imp 4095 89
all 4096
imp 4097 89
= 2487 0
imp 2523 2453
imp 4100 89
imp 4101 89
imp 3317 4102
imp 4103 89
imp 4104 89
imp 4099 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4098 4119
imp 4120 89
imp 4094 4121
imp 4122 89
s 1606
+ 4124 1
= 4125 394
imp 4126 89
all 4127
imp 4128 89
imp 4129 206
= 3287 1606
imp 4131 89
all 4132
imp 4133 89
= 3292 1978
= 184 3989
imp 4136 89
all 4137
imp 4138 89
imp 4139 1768
all 4140
all 4141
s 2092
* 4143 5
s 4144
= 1772 4145
imp 4146 89
all 4147
imp 4148 89
* 1 4145
+ 4150 394
= 17 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4149 4156
imp 4157 89
imp 4158 89
imp 4142 4159
imp 4160 89
imp 4161 89
imp 1493 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 3344
imp 4171 89
imp 4172 89
imp 4135 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4134 4187
imp 4188 89
imp 4130 4189
imp 4190 89
imp 4191 3376
imp 4123 4192
imp 4089 4193
imp 3968 4194
imp 3964 4195
imp 3960 4196
imp 3734 4197
all 4198
all 4199
all 4200
all 4201
all 4202
all 4203
all 4204
= 720 2595
* 549 542
+ 378 59
= 4207 4208
* 1970 5
+ 549 4210
* 394 142
* 1970 1
+ 4212 4213
= 4211 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
+ 542 4210
+ 378 4213
= 4222 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
+ 1748 4210
* 1540 720
+ 4232 4213
= 4231 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4230 4240
imp 4221 4241
imp 4209 4242
imp 4206 4243
all 4244
all 4245
all 4246
all 4247
all 4248
all 4249
all 4250
all 4251
all 4252
all 4253
= 1216 542
imp 4255 89
all 4256
imp 4257 89
= 59 549
imp 4259 89
all 4260
imp 4261 89
= 1 542
imp 1221 4263
imp 4262 4264
all 4265
imp 4266 89
imp 4258 4267
imp 4268 89
= 3088 2091
imp 4270 89
all 4271
imp 4272 89
= 592 2091
imp 4274 89
all 4275
imp 4276 89
* 2091 1970
+ 4278 542
s 4279
+ 4280 1
* 2091 394
+ 4282 142
= 4281 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 776
+ 4283 1
= 4289 4279
imp 4290 89
all 4291
imp 4292 89
* 2046 720
+ 4294 549
+ 4295 127
* 2046 2083
+ 4297 1540
= 4296 4298
* 3767 3777
+ 4300 2083
= 184 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 1768
all 4306
all 4307
v n17
* 3778 4309
+ 4310 2091
s 4311
* 4312 5
s 4313
= 1772 4314
imp 4315 89
all 4316
imp 4317 89
* 1 4314
+ 4319 394
= 17 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4318 4325
imp 4326 89
imp 4327 89
imp 4308 4328
imp 4329 89
imp 4330 89
imp 1493 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
* 3767 2054
+ 4340 2091
= 184 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 1768
all 4346
all 4347
* 3778 1970
+ 4349 1748
s 4350
* 4351 5
s 4352
= 592 4353
imp 4354 89
all 4355
imp 4356 89
* 1 4353
+ 4358 142
= 17 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4357 4364
imp 4365 89
imp 4366 89
imp 4348 4367
imp 4368 89
imp 4369 89
imp 1493 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 3202
imp 4379 89
imp 4380 89
imp 4339 4381
imp 4382 89
imp 4383 89
imp 4299 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4293 4398
imp 4399 89
imp 4288 4400
imp 4401 89
+ 2385 1
= 4403 394
imp 4404 89
all 4405
imp 4406 89
imp 4407 206
= 3287 1970
imp 4409 89
all 4410
imp 4411 89
= 3292 2083
= 184 3777
imp 4414 89
all 4415
imp 4416 89
imp 4417 1768
all 4418
all 4419
s 4309
* 4421 5
s 4422
= 1772 4423
imp 4424 89
all 4425
imp 4426 89
* 1 4423
+ 4428 394
= 17 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4427 4434
imp 4435 89
imp 4436 89
imp 4420 4437
imp 4438 89
imp 4439 89
imp 1493 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 3344
imp 4449 89
imp 4450 89
imp 4413 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4412 4465
imp 4466 89
imp 4408 4467
imp 4468 89
* 2054 5
+ 142 4470
* 2054 1
+ 378 4472
= 4471 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4469 4480
imp 3281 4481
imp 4402 4482
imp 4277 4483
imp 4273 4484
all 4485
all 4486
all 4487
all 4488
all 4489
all 4490
= 246 542
imp 4492 89
all 4493
imp 4494 89
* 542 593
+ 4496 0
s 4497
+ 4498 1
* 542 591
+ 4500 0
= 4499 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 776
+ 4501 1
= 4507 4497
imp 4508 89
all 4509
imp 4510 89
* 1540 1808
+ 4512 0
+ 4513 127
* 1540 1773
+ 4515 0
= 4514 4516
* 2083 2055
+ 4518 0
= 184 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 1768
all 4524
all 4525
* 2091 2385
+ 4527 0
s 4528
* 4529 5
s 4530
= 1772 4531
imp 4532 89
all 4533
imp 4534 89
* 1 4531
+ 4536 394
= 17 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 4535 4542
imp 4543 89
imp 4544 89
imp 4526 4545
imp 4546 89
imp 4547 89
imp 1493 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
* 2083 2092
+ 4557 0
= 184 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 1768
all 4563
all 4564
* 2091 2420
+ 4566 0
s 4567
* 4568 5
s 4569
= 592 4570
imp 4571 89
all 4572
imp 4573 89
* 1 4570
+ 4575 142
= 17 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4574 4581
imp 4582 89
imp 4583 89
imp 4565 4584
imp 4585 89
imp 4586 89
imp 1493 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 3202
imp 4596 89
imp 4597 89
imp 4556 4598
imp 4599 89
imp 4600 89
imp 4517 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4511 4615
imp 4616 89
imp 4506 4617
imp 4618 89
= 246 0
imp 4620 89
all 4621
imp 4622 89
imp 4623 796
= 2 0
imp 4625 89
all 4626
imp 4627 89
= 2168 0
imp 2217 2453
imp 4630 89
imp 4631 89
imp 3317 4632
imp 4633 89
imp 4634 89
imp 4629 4635
imp 4636 89
imp 4637 89
all 4638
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
imp 4628 4649
imp 4650 89
imp 4624 4651
imp 4652 89
imp 2557 206
imp 2594 2530
imp 4655 89
imp 4656 89
imp 2559 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 597 4671
imp 4672 89
imp 4654 4673
imp 4674 89
* 549 5
+ 142 4676
* 549 1
+ 378 4678
= 4677 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4675 4686
imp 4653 4687
imp 4619 4688
imp 4495 4689
imp 4495 4690
imp 4491 4691
imp 4269 4692
all 4693
all 4694
all 4695
all 4696
all 4697
all 4698
* 542 394
+ 4700 142
s 4701
+ 4702 1
* 542 0
+ 4704 0
= 4703 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 776
+ 4705 1
= 4711 4701
imp 4712 89
all 4713
imp 4714 89
* 1540 0
+ 4716 0
+ 4717 127
+ 4232 549
= 4718 4719
* 2083 2054
+ 4721 2091
= 184 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 1768
all 4727
all 4728
+ 4278 1748
s 4730
* 4731 5
s 4732
= 1772 4733
imp 4734 89
all 4735
imp 4736 89
* 1 4733
+ 4738 394
= 17 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4737 4744
imp 4745 89
imp 4746 89
imp 4729 4747
imp 4748 89
imp 4749 89
imp 1493 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
* 2083 0
+ 4759 0
= 184 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 1768
all 4765
all 4766
* 2091 0
+ 4768 0
s 4769
* 4770 5
s 4771
= 592 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 142
= 17 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
imp 4785 89
imp 4767 4786
imp 4787 89
imp 4788 89
imp 1493 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 3202
imp 4798 89
imp 4799 89
imp 4758 4800
imp 4801 89
imp 4802 89
imp 4720 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4715 4817
imp 4818 89
imp 4710 4819
imp 4820 89
imp 4098 796
= 2 142
imp 4823 89
all 4824
imp 4825 89
= 2168 549
imp 2701 4632
imp 4828 89
imp 4829 89
imp 4827 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4826 4844
imp 4845 89
imp 4822 4846
imp 4847 89
= 1772 0
imp 4849 89
all 4850
imp 4851 89
imp 4852 206
= 2 394
imp 4854 89
all 4855
imp 4856 89
= 2168 720
imp 2217 2527
imp 4859 89
imp 4860 89
imp 2412 4861
imp 4862 89
imp 4863 89
imp 4858 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4857 4878
imp 4879 89
imp 4853 4880
imp 4881 89
imp 4882 4686
imp 4848 4883
imp 4821 4884
all 4885
all 4886
all 4887
all 4888
all 4889
all 4890
= 3088 720
imp 4892 89
all 4893
imp 4894 89
= 592 720
imp 4896 89
all 4897
imp 4898 89
* 720 549
+ 4900 542
s 4901
+ 4902 1
* 720 394
+ 4904 142
= 4903 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 776
+ 4905 1
= 4911 4901
imp 4912 89
all 4913
imp 4914 89
* 1970 720
+ 4916 549
+ 4917 127
* 1970 1748
+ 4919 1540
= 4918 4920
+ 3763 2083
= 184 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 1768
all 4927
all 4928
s 4722
* 4930 5
s 4931
= 1772 4932
imp 4933 89
all 4934
imp 4935 89
* 1 4932
+ 4937 394
= 17 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4936 4943
imp 4944 89
imp 4945 89
imp 4929 4946
imp 4947 89
imp 4948 89
imp 1493 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
* 3759 2054
+ 4958 2091
= 184 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 1768
all 4964
all 4965
* 2083 1970
+ 4967 1748
s 4968
* 4969 5
s 4970
= 592 4971
imp 4972 89
all 4973
imp 4974 89
* 1 4971
+ 4976 142
= 17 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4975 4982
imp 4983 89
imp 4984 89
imp 4966 4985
imp 4986 89
imp 4987 89
imp 1493 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 3202
imp 4997 89
imp 4998 89
imp 4957 4999
imp 5000 89
imp 5001 89
imp 4921 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 4915 5016
imp 5017 89
imp 4910 5018
imp 5019 89
= 2032 394
imp 5021 89
all 5022
imp 5023 89
imp 5024 206
= 3287 549
imp 5026 89
all 5027
imp 5028 89
= 3292 1748
imp 2082 3344
imp 5031 89
imp 5032 89
imp 5030 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5029 5047
imp 5048 89
imp 5025 5049
imp 5050 89
* 1540 5
+ 142 5052
* 1540 1
+ 378 5054
= 5053 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5051 5062
imp 3281 5063
imp 5020 5064
imp 4899 5065
imp 4895 5066
all 5067
all 5068
all 5069
all 5070
all 5071
all 5072
= 3972 3102
imp 5074 89
all 5075
imp 5076 89
imp 5077 776
= 3108 3970
imp 5079 89
all 5080
imp 5081 89
= 3115 3987
imp 4028 3205
imp 5084 89
imp 5085 89
imp 5083 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5082 5100
imp 5101 89
imp 5078 5102
imp 5103 89
imp 389 796
= 143 0
imp 5106 89
all 5107
imp 5108 89
= 2376 0
imp 3317 2456
imp 5111 89
imp 5112 89
imp 5110 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5109 5127
imp 5128 89
imp 5105 5129
imp 5130 89
imp 5131 4192
imp 5104 5132
imp 3096 5133
imp 3964 5134
all 5135
all 5136
all 5137
all 5138
all 5139
imp 5073 5140
imp 1451 5141
all 5142
all 5143
= 4403 2054
imp 5145 89
all 5146
imp 5147 89
+ 3743 1970
s 5149
+ 5150 1
= 5151 3748
imp 5152 89
all 5153
imp 5154 89
imp 5155 776
= 3754 5149
imp 5157 89
all 5158
imp 5159 89
= 3762 4922
+ 3768 3777
= 184 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 1768
all 5167
all 5168
+ 3779 4309
s 5170
* 5171 5
s 5172
= 1772 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 394
= 17 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
imp 5186 89
imp 5169 5187
imp 5188 89
imp 5189 89
imp 1493 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 3850
imp 5199 89
imp 5200 89
imp 5161 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5160 5215
imp 5216 89
imp 5156 5217
imp 5218 89
= 4403 142
imp 5220 89
all 5221
imp 5222 89
imp 5223 796
= 143 1970
imp 5225 89
all 5226
imp 5227 89
= 2376 2083
imp 4448 2456
imp 5230 89
imp 5231 89
imp 5229 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5228 5246
imp 5247 89
imp 5224 5248
imp 5249 89
imp 5250 3950
imp 5219 5251
imp 3742 5252
imp 5148 5253
all 5254
all 5255
all 5256
all 5257
all 5258
= 4125 720
imp 5260 89
all 5261
imp 5262 89
= 2878 720
imp 5264 89
all 5265
imp 5266 89
+ 4900 1606
s 5268
+ 5269 1
+ 4904 591
= 5270 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 776
+ 5271 1
= 5277 5268
imp 5278 89
all 5279
imp 5280 89
+ 4916 1808
+ 5282 127
+ 4919 1978
= 5283 5284
+ 3763 3989
= 184 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 1768
all 5291
all 5292
+ 4721 2092
s 5294
* 5295 5
s 5296
= 1772 5297
imp 5298 89
all 5299
imp 5300 89
* 1 5297
+ 5302 394
= 17 5303
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 5301 5308
imp 5309 89
imp 5310 89
imp 5293 5311
imp 5312 89
imp 5313 89
imp 1493 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
+ 4958 2092
= 184 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 1768
all 5328
all 5329
+ 4967 2420
s 5331
* 5332 5
s 5333
= 592 5334
imp 5335 89
all 5336
imp 5337 89
* 1 5334
+ 5339 142
= 17 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 5338 5345
imp 5346 89
imp 5347 89
imp 5330 5348
imp 5349 89
imp 5350 89
imp 1493 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 3202
imp 5360 89
imp 5361 89
imp 5322 5362
imp 5363 89
imp 5364 89
imp 5285 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5281 5379
imp 5380 89
imp 5276 5381
imp 5382 89
= 4125 591
imp 5384 89
all 5385
imp 5386 89
imp 5387 796
= 592 1606
imp 5389 89
all 5390
imp 5391 89
= 2487 1978
imp 4170 4102
imp 5394 89
imp 5395 89
imp 5393 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5392 5410
imp 5411 89
imp 5388 5412
imp 5413 89
imp 5414 5063
imp 5383 5415
imp 5267 5416
imp 5263 5417
imp 5259 5418
all 5419
all 5420
all 5421
all 5422
all 5423
all 5424
all 5425
all 5426
+ 2420 1
= 5428 2091
imp 5429 89
all 5430
imp 5431 89
+ 4731 1
= 5433 4283
imp 5434 89
all 5435
imp 5436 89
imp 5437 776
= 4289 4730
imp 5439 89
all 5440
imp 5441 89
+ 4297 2054
= 4296 5443
+ 4300 3778
= 184 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 1768
all 5450
all 5451
+ 4310 3759
s 5453
* 5454 5
s 5455
= 1772 5456
imp 5457 89
all 5458
imp 5459 89
* 1 5456
+ 5461 394
= 17 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5460 5467
imp 5468 89
imp 5469 89
imp 5452 5470
imp 5471 89
imp 5472 89
imp 1493 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 4381
imp 5482 89
imp 5483 89
imp 5444 5484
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
imp 5495 89
all 5496
imp 5497 89
imp 5442 5498
imp 5499 89
imp 5438 5500
imp 5501 89
= 5428 142
imp 5503 89
all 5504
imp 5505 89
imp 5506 796
= 143 1748
imp 5508 89
all 5509
imp 5510 89
= 2376 2054
= 184 3778
imp 5513 89
all 5514
imp 5515 89
imp 5516 1768
all 5517
all 5518
s 3759
* 5520 5
s 5521
= 1772 5522
imp 5523 89
all 5524
imp 5525 89
* 1 5522
+ 5527 394
= 17 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5526 5533
imp 5534 89
imp 5535 89
imp 5519 5536
imp 5537 89
imp 5538 89
imp 1493 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 2456
imp 5548 89
imp 5549 89
imp 5512 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5511 5564
imp 5565 89
imp 5507 5566
imp 5567 89
imp 5568 4481
imp 5502 5569
imp 4277 5570
imp 5432 5571
all 5572
all 5573
all 5574
all 5575
all 5576
= 2553 549
imp 5578 89
all 5579
imp 5580 89
+ 4207 593
s 5582
+ 5583 1
* 549 591
+ 5585 0
= 5584 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 776
+ 5586 1
= 5592 5582
imp 5593 89
all 5594
imp 5595 89
* 1748 1808
+ 5597 0
+ 5598 127
* 1748 1540
+ 5600 1773
= 5599 5601
+ 4297 2055
= 184 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 1768
all 5608
all 5609
+ 3743 2385
s 5611
* 5612 5
s 5613
= 1772 5614
imp 5615 89
all 5616
imp 5617 89
* 1 5614
+ 5619 394
= 17 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5618 5625
imp 5626 89
imp 5627 89
imp 5610 5628
imp 5629 89
imp 5630 89
imp 1493 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
* 2046 2092
+ 5640 0
= 184 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 1768
all 5646
all 5647
* 2054 2420
+ 5649 0
s 5650
* 5651 5
s 5652
= 592 5653
imp 5654 89
all 5655
imp 5656 89
* 1 5653
+ 5658 142
= 17 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5657 5664
imp 5665 89
imp 5666 89
imp 5648 5667
imp 5668 89
imp 5669 89
imp 1493 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 3202
imp 5679 89
imp 5680 89
imp 5639 5681
imp 5682 89
imp 5683 89
imp 5602 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5596 5698
imp 5699 89
imp 5591 5700
imp 5701 89
= 2553 0
imp 5703 89
all 5704
imp 5705 89
imp 5706 796
= 2 593
imp 5708 89
all 5709
imp 5710 89
= 2168 1773
imp 2594 4632
imp 5713 89
imp 5714 89
imp 5712 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5711 5729
imp 5730 89
imp 5707 5731
imp 5732 89
= 3088 591
imp 5734 89
all 5735
imp 5736 89
imp 5737 206
= 592 542
imp 5739 89
all 5740
imp 5741 89
= 2487 1540
imp 3260 2530
imp 5744 89
imp 5745 89
imp 5743 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5742 5760
imp 5761 89
imp 5738 5762
imp 5763 89
imp 5764 3376
imp 5733 5765
imp 5702 5766
imp 3964 5767
imp 5581 5768
imp 5577 5769
imp 3734 5770
all 5771
all 5772
all 5773
all 5774
all 5775
all 5776
all 5777
= 5270 4905
imp 5779 89
all 5780
imp 5781 89
imp 5782 776
= 4911 5268
imp 5784 89
all 5785
imp 5786 89
= 4918 5284
imp 5322 4999
imp 5789 89
imp 5790 89
imp 5788 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5787 5805
imp 5806 89
imp 5783 5807
imp 5808 89
= 4125 142
imp 5810 89
all 5811
imp 5812 89
imp 5813 796
= 143 1606
imp 5815 89
all 5816
imp 5817 89
= 2376 1978
imp 4170 2456
imp 5820 89
imp 5821 89
imp 5819 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5818 5836
imp 5837 89
imp 5814 5838
imp 5839 89
imp 5840 5063
imp 5809 5841
imp 4899 5842
imp 5263 5843
all 5844
all 5845
all 5846
all 5847
all 5848
imp 5072 5849
imp 1227 5850
all 5851
all 5852
all 5853
all 5073
imp 1249 5855
all 5856
imp 1249 259
all 5858
s 4212
+ 5860 1
* 394 127
= 5861 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 796
+ 5862 1
= 5868 4212
imp 5869 89
all 5870
imp 5871 89
* 720 542
+ 5873 127
= 5874 4900
= 184 3743
imp 5876 89
all 5877
imp 5878 89
imp 5879 1768
all 5880
all 5881
s 4919
* 5883 5
s 5884
= 1772 5885
imp 5886 89
all 5887
imp 5888 89
* 1 5885
+ 5890 394
= 17 5891
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 5889 5896
imp 5897 89
imp 5898 89
imp 5882 5899
imp 5900 89
imp 5901 89
imp 1493 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
= 184 3167
imp 5911 89
all 5912
imp 5913 89
imp 5914 1768
all 5915
all 5916
* 1970 1540
s 5918
* 5919 5
s 5920
= 592 5921
imp 5922 89
all 5923
imp 5924 89
* 1 5921
+ 5926 142
= 17 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5925 5932
imp 5933 89
imp 5934 89
imp 5917 5935
imp 5936 89
imp 5937 89
imp 1493 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 2453
imp 5947 89
imp 5948 89
imp 5910 5949
imp 5950 89
imp 5951 89
imp 5875 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5872 5966
imp 5967 89
imp 5867 5968
imp 5969 89
imp 2774 3473
imp 5970 5971
imp 3623 5972
all 5973
all 5974
all 5975
all 5976
all 5977
imp 1613 2287
imp 5979 89
imp 5980 89
imp 1493 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
* 5 720
s 5990
+ 5991 1
= 5992 1503
imp 5993 89
all 5994
imp 5995 89
+ 1508 5990
= 142 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5996 6002
imp 6003 89
imp 355 6004
imp 1657 6005
all 6006
all 6007
imp 6008 1692
imp 6009 89
imp 6010 89
imp 1493 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
* 1 127
= 5 6020
imp 6021 89
imp 6019 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 5989 6027
all 6028
all 6029
all 6030
imp 6008 2336
imp 6032 89
imp 6033 89
imp 1493 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6019 119
imp 6042 6043
all 6044
all 6045
all 6046
all 6047
= 184 1808
imp 6049 89
all 6050
imp 6051 89
imp 6052 6005
all 6053
all 6054
* 2552 5
s 6056
= 695 6057
imp 6058 89
all 6059
imp 6060 89
* 1 6057
+ 6062 127
= 17 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6061 6068
imp 6069 89
imp 6070 89
imp 6055 6071
imp 6072 89
imp 6073 89
imp 1493 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
* 5 127
= 1 6083
imp 6082 6084
imp 6042 6085
all 6086
all 6087
all 6088
all 6089
* 5 1970
s 6091
+ 6092 1
= 6093 1503
imp 6094 89
all 6095
imp 6096 89
+ 1508 6091
= 142 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6097 6103
imp 6104 89
imp 355 6105
imp 1839 6106
all 6107
all 6108
= 1772 1844
imp 6110 89
all 6111
imp 6112 89
+ 1849 394
= 17 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6113 6119
imp 6120 89
imp 6121 89
imp 6109 6122
imp 6123 89
imp 6124 89
imp 1493 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
* 127 542
s 6134
+ 6135 1
= 6136 1614
imp 6137 89
all 6138
imp 6139 89
imp 6140 796
+ 1614 1
= 6142 6134
imp 6143 89
all 6144
imp 6145 89
* 542 720
+ 6147 127
* 542 1540
= 6148 6149
* 1970 2083
= 184 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 1768
all 6156
all 6157
* 1540 2091
s 6159
* 6160 5
s 6161
= 1772 6162
imp 6163 89
all 6164
imp 6165 89
* 1 6162
+ 6167 394
= 17 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
imp 6175 89
imp 6158 6176
imp 6177 89
imp 6178 89
imp 1493 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
* 1970 2054
= 184 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 1768
all 6193
all 6194
* 1540 1970
s 6196
* 6197 5
s 6198
= 592 6199
imp 6200 89
all 6201
imp 6202 89
* 1 6199
+ 6204 142
= 17 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6203 6210
imp 6211 89
imp 6212 89
imp 6195 6213
imp 6214 89
imp 6215 89
imp 1493 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 2453
imp 6225 89
imp 6226 89
imp 6187 6227
imp 6228 89
imp 6229 89
imp 6150 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6146 6244
imp 6245 89
imp 6141 6246
imp 6247 89
= 3088 394
imp 6249 89
all 6250
imp 6251 89
imp 6252 206
= 3287 542
imp 6254 89
all 6255
imp 6256 89
= 3292 1540
imp 3260 3344
imp 6259 89
imp 6260 89
imp 6258 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6257 6275
imp 6276 89
imp 6253 6277
imp 6278 89
+ 127 3366
+ 17 3368
= 6280 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6279 6288
imp 6248 6289
imp 6133 6290
all 6291
all 6292
all 6293
all 6294
imp 1227 6295
all 6296
all 6297
all 6298
= 3287 51
imp 6300 89
all 6301
imp 6302 89
imp 6303 776
imp 1054 776
* 5 1748
s 6306
+ 6307 1
= 6308 1503
imp 6309 89
all 6310
imp 6311 89
+ 1508 6306
= 142 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6312 6318
imp 6319 89
imp 355 6320
imp 1839 6321
all 6322
all 6323
imp 6324 1858
imp 6325 89
imp 6326 89
imp 1493 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
* 1 17
= 6336 142
imp 6337 89
imp 6335 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 1054 89
= 874 17
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6344 6349
imp 3616 6350
imp 6351 89
imp 6343 6352
imp 6353 89
imp 6354 89
imp 6305 6355
imp 6356 89
imp 6357 89
imp 6304 6358
imp 6359 89
imp 1703 1704
imp 6360 6361
all 6362
all 6363
all 6364
all 6365
all 6366
imp 1605 259
all 6368
all 6369
imp 259 6370
all 6371
= 1 142
imp 1221 6373
imp 398 6374
all 6375
imp 6376 89
imp 1714 6377
imp 6378 89
= 64 142
imp 6380 89
imp 6335 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 3662 89
imp 6344 6387
imp 3616 6388
imp 6389 89
imp 6386 6390
imp 6391 89
imp 6392 89
imp 6305 6393
imp 6394 89
imp 6395 89
imp 6304 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 713 6005
all 6402
all 6403
imp 6404 1594
imp 6405 89
imp 6406 89
imp 1493 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
= 1772 17
imp 6416 89
all 6417
imp 6418 89
imp 6419 206
= 25 394
imp 6421 89
all 6422
imp 6423 89
= 1968 720
imp 2412 2644
imp 6426 89
imp 6427 89
imp 6425 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6424 6442
imp 6443 89
imp 6420 6444
imp 6445 89
= 3456 5
imp 6447 89
all 6448
imp 6449 89
imp 6446 6450
imp 541 6451
imp 255 6452
all 6453
all 6454
imp 6455 1017
imp 6415 6456
imp 6401 6457
imp 523 6458
imp 6379 6459
all 6460
all 6461
all 6462
all 6463
= 592 17
imp 6465 89
all 6466
imp 6467 89
imp 6468 206
= 25 142
imp 6470 89
all 6471
imp 6472 89
= 1968 549
imp 2701 2644
imp 6475 89
imp 6476 89
imp 6474 6477
imp 6478 89
imp 6479 89
all 6480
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
imp 6473 6491
imp 6492 89
imp 6469 6493
imp 6494 89
imp 6495 845
imp 1060 6496
imp 255 6497
all 6498
all 6499
imp 6446 845
imp 541 6501
imp 255 6502
all 6503
all 6504
imp 6505 298
all 6506
imp 6507 89
imp 6500 6508
imp 6509 89
imp 541 3060
all 6511
all 6512
* 313 5
s 6514
= 3088 6515
imp 6516 89
all 6517
imp 6518 89
* 1 6515
+ 6520 542
= 17 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6519 6526
imp 6527 89
imp 6528 89
imp 6513 6529
imp 6530 89
imp 6531 89
imp 1493 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 259 6541
imp 6542 89
imp 6543 89
imp 1451 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6553 1163
imp 6510 6554
imp 1370 6555
all 6556
all 6557
imp 6558 89
imp 1238 6559
imp 6560 89
hyp
mp 746 6562 6562
mp 1238 6562 6562
mp 6558 6564 6562
intro 6565
mp 6561 6563 6566
intro 6567
intro 6568
spec 1477 1 6562
mp 1221 6570 6562
= 2032 6515
imp 6572 89
all 6573
imp 6574 89
+ 6520 549
= 17 6576
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
imp 6575 6581
imp 6582 89
imp 6583 89
imp 6513 6584
imp 6585 89
imp 6586 89
imp 1493 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 259 6596
imp 6597 89
imp 6598 89
imp 1451 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
= 128 51
imp 6608 89
all 6609
imp 6610 89
imp 6611 796
imp 2037 796
= 64 394
imp 6614 89
imp 6019 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 2037 89
imp 845 89
imp 6621 6622
imp 1220 6623
imp 6624 89
imp 6620 6625
imp 6626 89
imp 6627 89
imp 6613 6628
imp 6629 89
imp 6630 89
imp 6612 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
spec 1737 1 6562
spec 1736 17 6639
+ 1773 1
= 6641 6515
imp 6642 89
all 6643
imp 6644 89
+ 6520 720
= 17 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6645 6651
imp 6652 89
imp 6653 89
imp 6513 6654
imp 6655 89
imp 6656 89
imp 1493 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 259 6666
imp 6667 89
imp 6668 89
imp 1451 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6415 89
all 6678
imp 6679 89
spec 1742 5 6562
spec 6680 1 6681
+ 1978 1
= 6683 6515
imp 6684 89
all 6685
imp 6686 89
+ 6520 1540
= 17 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6687 6693
imp 6694 89
imp 6695 89
imp 6513 6696
imp 6697 89
imp 6698 89
imp 1493 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 259 6708
imp 6709 89
imp 6710 89
imp 1451 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 541 6005
all 6720
all 6721
imp 6722 6654
imp 6723 89
imp 6724 89
imp 1493 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 259 6734
imp 6735 89
imp 6736 89
imp 6379 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
spec 6717 17 6562
= 2032 696
imp 6744 89
all 6745
imp 6746 89
+ 701 549
= 17 6748
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 6747 6753
imp 6754 89
imp 6755 89
imp 1593 6756
imp 6757 89
imp 6758 89
imp 1493 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 255 6768
imp 6769 89
imp 6770 89
imp 1227 6771
imp 6772 89
spec 6740 5 6562
mp 1227 6562 6562
= 0 5
imp 6776 89
= 2 17
imp 6778 89
all 6779
imp 6780 89
= 0 1
imp 6782 89
imp 6783 259
imp 112 6784
spec 225 0 6562
spec 6785 5 6786
spec 112 5 6562
mp 6781 6787 6788
= 1216 51
imp 6790 89
all 6791
imp 6792 89
spec 196 51 6562
= 2039 5
imp 6795 89
all 6796
imp 6797 89
imp 6798 1242
imp 4258 6799
imp 123 1242
imp 1370 6801
all 6802
spec 140 1215 6562
spec 6803 142 6804
spec 6800 51 6805
mp 3616 6806 6562
= 142 51
= 394 1
imp 6809 6798
spec 125 142 6562
spec 6810 51 6811
imp 1497 1590
all 6813
all 6814
imp 6815 2261
imp 6816 89
imp 6817 89
imp 1493 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 1497 6005
all 6827
all 6828
imp 6829 2261
imp 6830 89
imp 6831 89
imp 1493 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 1163
spec 3076 17 6562
spec 6841 1 6842
= 592 6515
imp 6844 89
all 6845
imp 6846 89
+ 6520 142
= 17 6848
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 6847 6853
imp 6854 89
imp 6855 89
imp 6722 6856
imp 6857 89
imp 6858 89
imp 1493 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
subst 6867 5 0 6562 6562
mp 6826 6843 6868
= 2032 17
imp 6870 89
all 6871
imp 6872 89
imp 6873 206
= 25 549
imp 6875 89
all 6876
imp 6877 89
= 1968 1748
imp 2082 2644
imp 6880 89
imp 6881 89
imp 6879 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6878 6896
imp 6897 89
imp 6874 6898
imp 6899 89
imp 6900 3662
imp 1657 6901
imp 255 6902
all 6903
all 6904
imp 1652 776
= 394 0
imp 6907 776
imp 1839 1673
all 6909
all 6910
imp 6911 1858
imp 6912 89
imp 6913 89
imp 1493 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
= 64 542
imp 6923 89
imp 6922 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6907 89
imp 6930 1719
imp 1714 6931
imp 6932 89
imp 6929 6933
imp 6934 89
imp 6935 89
imp 6908 6936
imp 6937 89
imp 6938 89
imp 6906 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6303 1054
= 542 0
imp 6946 1054
imp 1804 6321
all 6948
all 6949
= 695 1810
imp 6951 89
all 6952
imp 6953 89
+ 1815 127
= 17 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6954 6960
imp 6961 89
imp 6962 89
imp 6950 6963
imp 6964 89
imp 6965 89
imp 1493 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
= 64 549
imp 6975 89
imp 6974 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6946 89
imp 6982 6387
imp 3616 6983
imp 6984 89
imp 6981 6985
imp 6986 89
imp 6987 89
imp 6947 6988
imp 6989 89
imp 6990 89
imp 6945 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
= 6641 17
imp 6997 89
all 6998
imp 6999 89
imp 7000 206
= 25 720
imp 7002 89
all 7003
imp 7004 89
= 1968 1970
= 184 3759
imp 7007 89
all 7008
imp 7009 89
imp 7010 1768
all 7011
all 7012
* 3989 5
s 7014
= 1772 7015
imp 7016 89
all 7017
imp 7018 89
* 1 7015
+ 7020 394
= 17 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 7019 7026
imp 7027 89
imp 7028 89
imp 7013 7029
imp 7030 89
imp 7031 89
imp 1493 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 2644
imp 7041 89
imp 7042 89
imp 7006 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7005 7057
imp 7058 89
imp 7001 7059
imp 7060 89
imp 7061 6450
imp 1839 7062
imp 255 7063
all 7064
all 7065
imp 7066 6809
imp 6019 7067
imp 6996 7068
imp 4495 7069
imp 6379 7070
= 2039 51
imp 7072 89
all 7073
imp 7074 89
imp 7075 776
= 549 0
imp 7077 776
imp 6109 1858
imp 7079 89
imp 7080 89
imp 1493 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
= 64 720
imp 7090 89
imp 7089 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7077 89
imp 6450 89
imp 7097 7098
imp 4258 7099
imp 7100 89
imp 7096 7101
imp 7102 89
imp 7103 89
imp 7078 7104
imp 7105 89
imp 7106 89
imp 7076 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 713 1673
all 7113
all 7114
imp 7115 1594
imp 7116 89
imp 7117 89
imp 1493 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
= 6683 17
imp 7127 89
all 7128
imp 7129 89
imp 7130 206
= 25 1540
imp 7132 89
all 7133
imp 7134 89
= 1968 2091
= 184 4309
imp 7137 89
all 7138
imp 7139 89
imp 7140 1768
all 7141
all 7142
s 2046
* 7144 5
s 7145
= 1772 7146
imp 7147 89
all 7148
imp 7149 89
* 1 7146
+ 7151 394
= 17 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 7150 7157
imp 7158 89
imp 7159 89
imp 7143 7160
imp 7161 89
imp 7162 89
imp 1493 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 2644
imp 7172 89
imp 7173 89
imp 7136 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7135 7188
imp 7189 89
imp 7131 7190
imp 7191 89
= 4678 5
imp 7193 89
all 7194
imp 7195 89
imp 7192 7196
imp 1804 7197
imp 255 7198
all 7199
all 7200
= 542 1
imp 7201 7202
imp 7126 7203
imp 7112 7204
imp 3964 7205
imp 3623 7206
all 7207
+ 549 1
= 7209 51
imp 7210 89
all 7211
imp 7212 89
imp 7213 776
* 5 2091
s 7215
+ 7216 1
= 7217 1503
imp 7218 89
all 7219
imp 7220 89
+ 1508 7215
= 142 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 7221 7227
imp 7228 89
imp 355 7229
imp 1839 7230
all 7231
all 7232
imp 7233 1858
imp 7234 89
imp 7235 89
imp 1493 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 6381
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7196 89
imp 6344 7250
imp 3723 7251
imp 7252 89
imp 7249 7253
imp 7254 89
imp 7255 89
imp 6305 7256
imp 7257 89
imp 7258 89
imp 7214 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 713 6321
all 7265
all 7266
imp 7267 1594
imp 7268 89
imp 7269 89
imp 1493 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
= 3368 5
imp 7279 89
all 7280
imp 7281 89
imp 6446 7282
imp 541 7283
imp 255 7284
all 7285
all 7286
imp 7287 1017
imp 7278 7288
imp 7264 7289
imp 523 7290
imp 4269 7291
all 7292
all 7293
spec 6463 17 6562
spec 7294 142 7295
spec 7208 5 7296
spec 7071 1 7297
mp 1227 7298 6562
= 246 1215
imp 7300 89
all 7301
imp 7302 89
imp 1242 259
imp 7303 7304
imp 123 259
imp 255 7306
all 7307
spec 140 51 6562
spec 7308 1215 7309
spec 7305 142 7310
= 2 51
imp 7312 89
all 7313
imp 7314 89
imp 112 250
spec 190 0 6562
spec 7316 51 7317
spec 112 51 6562
mp 7315 7318 7319
mp 7303 7311 7320
mp 3616 7321 6562
mp 3285 7299 7322
mp 6944 7323 6562
mp 1605 7324 6562
= 874 542
imp 7326 89
all 7327
imp 7328 89
= 3456 549
imp 7330 89
all 7331
imp 7332 89
imp 7196 6450
imp 7333 7334
= 4678 17
imp 7336 89
all 7337
imp 7338 89
imp 868 7196
imp 7339 7340
all 7341
spec 1099 142 6562
spec 7342 394 7343
spec 7335 1 7344
mp 7329 7345 6562
= 695 720
imp 7347 89
all 7348
imp 7349 89
= 6641 127
imp 7351 89
all 7352
imp 7353 89
imp 7354 206
= 128 720
imp 7356 89
all 7357
imp 7358 89
= 2676 1970
imp 7040 2753
imp 7361 89
imp 7362 89
imp 7360 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7359 7377
imp 7378 89
imp 7355 7379
imp 7380 89
imp 7381 7196
imp 7350 7382
imp 523 7383
imp 7192 7282
imp 1804 7385
imp 255 7386
all 7387
all 7388
= 5428 17
imp 7390 89
all 7391
imp 7392 89
imp 7393 206
= 25 1748
imp 7395 89
all 7396
imp 7397 89
= 1968 2054
imp 5547 2644
imp 7400 89
imp 7401 89
imp 7399 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7398 7416
imp 7417 89
imp 7394 7418
imp 7419 89
imp 7420 845
imp 1752 7421
imp 255 7422
all 7423
all 7424
imp 7425 4262
all 7426
imp 7427 89
imp 7389 7428
mp 7389 6562 6562
intro 7430
intro 7431
mp 7429 6562 7432
intro 7433
dne 7434
spec 7388 5 7435
spec 7384 1 7436
mp 255 7437 6562
mp 1657 7438 6562
mp 6900 7439 6562
mp 6450 7346 7440
intro 7441
intro 7442
intro 7443
gen 7444
gen 7445
mp 6905 7325 7446
subst 6809 1 51 6869 7447
mp 6808 6812 7448
mp 6303 6807 7449
mp 6793 6794 7450
intro 7451
refl 0
law 7453
subst 206 0 5 6562 7454
mp 796 7452 7455
intro 7456
mp 6777 6789 7457
mp 255 6562 7458
refl 142
law 7460
subst 3617 142 1 7447 7461
subst 6019 1 142 7462 6562
mp 6767 7459 7463
intro 7464
mp 6770 6775 7465
intro 7466
mp 6773 6774 7467
intro 7468
mp 6742 6743 7469
intro 7470
mp 6719 6562 7471
intro 7472
gen 7473
mp 1740 6682 7474
intro 7475
dne 7476
mp 6677 6562 7477
intro 7478
gen 7479
mp 6638 6640 7480
intro 7481
dne 7482
mp 6607 6562 7483
intro 7484
mp 298 6562 6562
intro 7486
intro 7487
mp 1472 6562 7488
intro 7489
dne 7490
mp 298 7485 7491
intro 7492
mp 1249 6562 6562
intro 7494
intro 7495
mp 1472 6562 7496
intro 7497
dne 7498
mp 1249 7493 7499
intro 7500
mp 1473 7501 6562
mp 89 6562 7502
intro 7503
gen 7504
mp 1475 6571 7505
intro 7506
dne 7507
intro 7508
dne 7509
intro 7510
intro 7511
intro 7512
gen 7513
gen 7514
mp 6558 6569 7515
intro 7516
= 1772 127
imp 7518 89
all 7519
imp 7520 89
imp 7521 206
= 128 394
imp 7523 89
all 7524
imp 7525 89
= 2676 720
imp 2412 2753
imp 7528 89
imp 7529 89
imp 7527 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7526 7544
imp 7545 89
imp 7522 7546
imp 7547 89
imp 7548 89
all 7549
= 3088 17
imp 7551 89
all 7552
imp 7553 89
imp 7554 206
= 25 542
imp 7556 89
all 7557
imp 7558 89
= 1968 1540
imp 3260 2644
imp 7561 89
imp 7562 89
imp 7560 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7559 7577
imp 7578 89
imp 7555 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
spec 2946 127 6562
spec 7584 5 7585
= 695 51
imp 7587 89
all 7588
imp 7589 89
imp 7590 206
= 2958 542
imp 2005 2996
imp 7593 89
imp 7594 89
imp 7592 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 523 7609
imp 7610 89
imp 7591 7611
imp 7612 89
imp 7613 89
all 7614
imp 6495 89
all 7616
imp 7617 89
spec 2946 5 6562
spec 7618 51 7619
= 4678 127
imp 7621 89
all 7622
imp 7623 89
imp 7213 2037
imp 6907 2037
imp 1752 7230
all 7627
all 7628
= 695 1775
imp 7630 89
all 7631
imp 7632 89
+ 1780 127
= 17 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7633 7639
imp 7640 89
imp 7641 89
imp 7629 7642
imp 7643 89
imp 7644 89
imp 1493 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
= 6020 542
imp 7654 89
imp 7653 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7624 89
imp 6930 7661
imp 3723 7662
imp 7663 89
imp 7660 7664
imp 7665 89
imp 7666 89
imp 7626 7667
imp 7668 89
imp 7669 89
imp 7625 7670
imp 7671 89
+ 720 1
= 7673 51
imp 7674 89
all 7675
imp 7676 89
imp 7677 6907
imp 6946 6907
* 5 2054
s 7680
+ 7681 1
= 7682 1503
imp 7683 89
all 7684
imp 7685 89
+ 1508 7680
= 142 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7686 7692
imp 7693 89
imp 355 7694
imp 1974 7695
all 7696
all 7697
= 695 1980
imp 7699 89
all 7700
imp 7701 89
+ 1985 127
= 17 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7702 7708
imp 7709 89
imp 7710 89
imp 7698 7711
imp 7712 89
imp 7713 89
imp 1493 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 6976
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
= 1216 720
imp 7728 89
all 7729
imp 7730 89
imp 7282 89
imp 6982 7732
imp 7731 7733
imp 7734 89
imp 7727 7735
imp 7736 89
imp 7737 89
imp 7679 7738
imp 7739 89
imp 7740 89
imp 7678 7741
imp 7742 89
imp 7743 7734
+ 1540 1
= 7745 51
imp 7746 89
all 7747
imp 7748 89
imp 7749 796
imp 7077 796
* 5 2083
s 7752
+ 7753 1
= 7754 1503
imp 7755 89
all 7756
imp 7757 89
+ 1508 7752
= 142 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7758 7764
imp 7765 89
imp 355 7766
imp 1657 7767
all 7768
all 7769
imp 7770 1692
imp 7771 89
imp 7772 89
imp 1493 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 7091
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
= 1216 1540
imp 7787 89
all 7788
imp 7789 89
= 5054 5
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7097 7795
imp 7790 7796
imp 7797 89
imp 7786 7798
imp 7799 89
imp 7800 89
imp 7751 7801
imp 7802 89
imp 7803 89
imp 7750 7804
imp 7805 89
imp 7806 7797
all 7807
+ 1748 1
= 7809 51
imp 7810 89
all 7811
imp 7812 89
imp 7813 796
* 5 2046
s 7815
+ 7816 1
= 7817 1503
imp 7818 89
all 7819
imp 7820 89
+ 1508 7815
= 142 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 7821 7827
imp 7828 89
imp 355 7829
imp 1657 7830
all 7831
all 7832
imp 7833 1692
imp 7834 89
imp 7835 89
imp 1493 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 1705
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
= 1216 1748
imp 7850 89
all 7851
imp 7852 89
* 1748 1
= 7854 5
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 1110 7859
imp 7853 7860
imp 7861 89
imp 7849 7862
imp 7863 89
imp 7864 89
imp 965 7865
imp 7866 89
imp 7867 89
imp 7814 7868
imp 7869 89
imp 7870 7861
all 7871
all 7872
spec 2951 542 6562
spec 7873 394 7874
spec 7808 142 7875
spec 7744 17 7876
mp 7672 7877 6562
mp 3723 6562 6562
intro 7879
intro 7880
mp 3733 6562 7881
intro 7882
dne 7883
mp 3723 7878 7884
= 0 394
imp 259 6783
spec 204 0 6562
spec 7887 394 7888
mp 4495 7889 6562
refl 394
law 7891
subst 4263 394 0 6562 7892
mp 7886 7890 7893
intro 7894
mp 6930 7885 7895
= 592 51
imp 7897 89
all 7898
imp 7899 89
imp 7900 206
= 2958 549
imp 2701 2996
imp 7903 89
imp 7904 89
imp 7902 7905
imp 7906 89
imp 7907 89
all 7908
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
imp 389 7919
imp 7920 89
imp 7901 7921
imp 7922 89
imp 7923 777
spec 3043 17 6562
spec 7924 1 7925
mp 7613 7926 6562
+ 17 3366
+ 0 3368
= 7928 7929
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
+ 17 5052
+ 0 5054
= 7937 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 7282
spec 870 542 6562
spec 7946 1 7947
= 6280 7929
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
+ 127 3368
= 7928 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
+ 127 5052
+ 142 5054
= 7964 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
+ 17 5054
= 5053 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
= 7964 7973
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7980 7987
imp 7972 7988
* 1748 5
+ 142 7990
+ 127 7854
= 7991 7992
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
+ 127 7990
+ 17 7854
= 8000 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
= 7991 8001
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8008 8015
imp 7999 8016
all 8017
+ 142 4210
+ 127 4213
= 8019 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
+ 127 4210
+ 17 4213
= 8028 8029
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
= 8019 8029
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8036 8043
imp 8027 8044
all 8045
all 8046
spec 903 542 6562
spec 8047 1 8048
spec 8018 5 8049
spec 7989 0 8050
= 7937 7965
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 7980 8058
+ 17 7990
= 8060 7992
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8008 8067
all 8068
spec 927 542 6562
spec 8069 5 8070
spec 8059 1 8071
s 1001
+ 8073 1
* 142 51
= 8074 8075
imp 8076 89
all 8077
imp 8078 89
imp 8079 796
+ 8075 1
= 8081 1001
imp 8082 89
all 8083
imp 8084 89
* 549 51
+ 8086 127
= 8087 4207
= 184 4278
imp 8089 89
all 8090
imp 8091 89
imp 8092 1768
all 8093
all 8094
s 5600
* 8096 5
s 8097
= 1772 8098
imp 8099 89
all 8100
imp 8101 89
* 1 8098
+ 8103 394
= 17 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8102 8109
imp 8110 89
imp 8111 89
imp 8095 8112
imp 8113 89
imp 8114 89
imp 1493 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
* 2091 51
= 184 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 1768
all 8129
all 8130
* 1748 51
s 8132
* 8133 5
s 8134
= 592 8135
imp 8136 89
all 8137
imp 8138 89
* 1 8135
+ 8140 142
= 17 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8139 8146
imp 8147 89
imp 8148 89
imp 8131 8149
imp 8150 89
imp 8151 89
imp 1493 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 2453
imp 8161 89
imp 8162 89
imp 8123 8163
imp 8164 89
imp 8165 89
imp 8088 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8085 8180
imp 8181 89
imp 8080 8182
imp 8183 89
imp 1804 6106
all 8185
all 8186
= 3088 1810
imp 8188 89
all 8189
imp 8190 89
+ 1815 542
= 17 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8191 8197
imp 8198 89
imp 8199 89
imp 8187 8200
imp 8201 89
imp 8202 89
imp 1493 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
= 2032 1775
imp 8212 89
all 8213
imp 8214 89
+ 1780 549
= 17 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 8215 8221
imp 8222 89
imp 8223 89
imp 7629 8224
imp 8225 89
imp 8226 89
imp 1493 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
* 394 51
= 5861 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 776
+ 8236 1
= 8242 4212
imp 8243 89
all 8244
imp 8245 89
* 720 51
+ 8247 127
= 8248 4900
* 2054 51
= 184 8250
imp 8251 89
all 8252
imp 8253 89
imp 8254 1768
all 8255
all 8256
* 1970 51
s 8258
* 8259 5
s 8260
= 592 8261
imp 8262 89
all 8263
imp 8264 89
* 1 8261
+ 8266 142
= 17 8267
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 8265 8272
imp 8273 89
imp 8274 89
imp 8257 8275
imp 8276 89
imp 8277 89
imp 1493 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
imp 8286 3202
imp 8287 89
imp 8288 89
imp 5910 8289
imp 8290 89
imp 8291 89
imp 8249 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8246 8306
imp 8307 89
imp 8241 8308
imp 8309 89
imp 7923 7980
imp 8310 8311
imp 8235 8312
= 6641 1980
imp 8314 89
all 8315
imp 8316 89
+ 1985 720
= 17 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8317 8323
imp 8324 89
imp 8325 89
imp 7698 8326
imp 8327 89
imp 8328 89
imp 1493 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
s 4700
+ 8338 1
* 542 51
= 8339 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 796
+ 8340 1
= 8346 4700
imp 8347 89
all 8348
imp 8349 89
* 1540 51
+ 8351 127
= 8352 4232
= 184 4721
imp 8354 89
all 8355
imp 8356 89
imp 8357 1768
all 8358
all 8359
s 4278
* 8361 5
s 8362
= 1772 8363
imp 8364 89
all 8365
imp 8366 89
* 1 8363
+ 8368 394
= 17 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 8367 8374
imp 8375 89
imp 8376 89
imp 8360 8377
imp 8378 89
imp 8379 89
imp 1493 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
* 2083 51
= 184 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 1768
all 8394
all 8395
s 8124
* 8397 5
s 8398
= 592 8399
imp 8400 89
all 8401
imp 8402 89
* 1 8399
+ 8404 142
= 17 8405
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 8403 8410
imp 8411 89
imp 8412 89
imp 8396 8413
imp 8414 89
imp 8415 89
imp 1493 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 2453
imp 8425 89
imp 8426 89
imp 8388 8427
imp 8428 89
imp 8429 89
imp 8353 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 8350 8444
imp 8445 89
imp 8345 8446
imp 8447 89
= 1772 51
imp 8449 89
all 8450
imp 8451 89
imp 8452 206
= 2958 720
imp 2412 2996
imp 8455 89
imp 8456 89
imp 8454 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 3285 8471
imp 8472 89
imp 8453 8473
imp 8474 89
imp 8475 8008
imp 8448 8476
imp 8337 8477
all 8478
imp 2416 7767
all 8480
all 8481
imp 8482 2690
imp 8483 89
imp 8484 89
imp 1493 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
* 127 51
= 6136 8494
imp 8495 89
all 8496
imp 8497 89
imp 8498 796
+ 8494 1
= 8500 6134
imp 8501 89
all 8502
imp 8503 89
+ 8340 127
= 8505 6149
= 184 8258
imp 8507 89
all 8508
imp 8509 89
imp 8510 1768
all 8511
all 8512
s 8351
* 8514 5
s 8515
= 592 8516
imp 8517 89
all 8518
imp 8519 89
* 1 8516
+ 8521 142
= 17 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 8520 8527
imp 8528 89
imp 8529 89
imp 8513 8530
imp 8531 89
imp 8532 89
imp 1493 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 2453
imp 8542 89
imp 8543 89
imp 6187 8544
imp 8545 89
imp 8546 89
imp 8506 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8504 8561
imp 8562 89
imp 8499 8563
imp 8564 89
= 3088 51
imp 8566 89
all 8567
imp 8568 89
imp 8569 206
= 2958 1540
imp 3260 2996
imp 8572 89
imp 8573 89
imp 8571 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 4495 8588
imp 8589 89
imp 8570 8590
imp 8591 89
imp 8592 8036
imp 8565 8593
imp 8493 8594
all 8595
all 8596
imp 1839 7830
all 8598
all 8599
imp 8600 6122
imp 8601 89
imp 8602 89
imp 1493 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
* 127 549
s 8612
+ 8613 1
= 8614 8494
imp 8615 89
all 8616
imp 8617 89
imp 8618 796
= 8500 8612
imp 8620 89
all 8621
imp 8622 89
* 542 1748
= 8505 8624
* 1970 2046
= 184 8626
imp 8627 89
all 8628
imp 8629 89
imp 8630 1768
all 8631
all 8632
* 1540 2054
s 8634
* 8635 5
s 8636
= 1772 8637
imp 8638 89
all 8639
imp 8640 89
* 1 8637
+ 8642 394
= 17 8643
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 8641 8648
imp 8649 89
imp 8650 89
imp 8633 8651
imp 8652 89
imp 8653 89
imp 1493 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 8662 8544
imp 8663 89
imp 8664 89
imp 8625 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8623 8679
imp 8680 89
imp 8619 8681
imp 8682 89
= 2032 51
imp 8684 89
all 8685
imp 8686 89
imp 8687 206
= 2958 1748
imp 2082 2996
imp 8690 89
imp 8691 89
imp 8689 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 3964 8706
imp 8707 89
imp 8688 8708
imp 8709 89
* 2091 5
+ 127 8711
* 2091 1
+ 17 8713
= 8712 8714
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 8710 8721
imp 8683 8722
imp 8611 8723
all 8724
all 8725
all 8726
= 59 1540
imp 8728 89
all 8729
imp 8730 89
= 1 720
imp 1221 8732
imp 8731 8733
all 8734
imp 8735 89
imp 7731 8736
imp 8737 89
* 5 3759
s 8739
+ 8740 1
= 8741 1503
imp 8742 89
all 8743
imp 8744 89
+ 1508 8739
= 142 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8745 8751
imp 8752 89
imp 355 8753
imp 1839 8754
all 8755
all 8756
imp 8757 6122
imp 8758 89
imp 8759 89
imp 1493 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
* 127 720
s 8769
+ 8770 1
= 8771 1614
imp 8772 89
all 8773
imp 8774 89
imp 8775 796
= 6142 8769
imp 8777 89
all 8778
imp 8779 89
* 542 1970
= 6148 8781
* 1970 3759
= 184 8783
imp 8784 89
all 8785
imp 8786 89
imp 8787 1768
all 8788
all 8789
* 1540 2083
s 8791
* 8792 5
s 8793
= 1772 8794
imp 8795 89
all 8796
imp 8797 89
* 1 8794
+ 8799 394
= 17 8800
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 8798 8805
imp 8806 89
imp 8807 89
imp 8790 8808
imp 8809 89
imp 8810 89
imp 1493 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8819 6227
imp 8820 89
imp 8821 89
imp 8782 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8780 8836
imp 8837 89
imp 8776 8838
imp 8839 89
= 6641 394
imp 8841 89
all 8842
imp 8843 89
imp 8844 206
= 3287 720
imp 8846 89
all 8847
imp 8848 89
= 3292 1970
imp 7040 3344
imp 8851 89
imp 8852 89
imp 8850 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8849 8867
imp 8868 89
imp 8845 8869
imp 8870 89
+ 127 4470
+ 17 4472
= 8872 8873
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 8871 8880
imp 8840 8881
imp 8768 8882
all 8883
all 8884
all 8885
all 8886
imp 8738 8887
= 59 1748
imp 8889 89
all 8890
imp 8891 89
= 1 1540
imp 1221 8893
imp 8892 8894
all 8895
imp 8896 89
imp 7790 8897
imp 8898 89
* 5 4309
s 8900
+ 8901 1
= 8902 1503
imp 8903 89
all 8904
imp 8905 89
+ 1508 8900
= 142 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8906 8912
imp 8913 89
imp 355 8914
imp 1839 8915
all 8916
all 8917
imp 8918 6122
imp 8919 89
imp 8920 89
imp 1493 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
+ 127 3939
+ 17 3941
= 8930 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 6279 8938
imp 6248 8939
imp 8929 8940
all 8941
all 8942
all 8943
all 8944
imp 8899 8945
all 8946
spec 6298 542 6562
spec 8947 17 8948
spec 8888 51 8949
mp 3734 8950 6562
spec 8727 142 8951
spec 8597 127 8952
spec 8479 5 8953
spec 8313 1 8954
mp 8211 8955 6562
= 7 8236
imp 8957 89
all 8958
imp 8959 89
imp 8960 776
= 8242 5
imp 8962 89
all 8963
imp 8964 89
= 8248 142
imp 2193 8289
imp 8967 89
imp 8968 89
imp 8966 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8965 8983
imp 8984 89
imp 8961 8985
imp 8986 89
= 1 1001
* 1 142
= 8989 549
imp 8990 89
imp 7722 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
= 3368 142
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 6982 9001
imp 7731 9002
imp 9003 89
imp 8996 9004
imp 9005 89
imp 9006 89
imp 7679 9007
imp 9008 89
imp 9009 89
imp 7678 9010
imp 9011 89
imp 7653 7654
imp 9012 9013
imp 7749 6946
imp 7077 6946
= 695 2422
imp 9017 89
all 9018
imp 9019 89
+ 2427 127
= 17 9021
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
imp 9020 9026
imp 9027 89
imp 9028 89
imp 8482 9029
imp 9030 89
imp 9031 89
imp 1493 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
= 6336 720
imp 9041 89
imp 9040 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
= 5054 17
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 7097 9052
imp 7790 9053
imp 9054 89
imp 9047 9055
imp 9056 89
imp 9057 89
imp 9016 9058
imp 9059 89
imp 9060 89
imp 9015 9061
imp 9062 89
imp 7722 6975
imp 9063 9064
all 9065
imp 7813 776
= 720 0
imp 9068 776
imp 8600 1858
imp 9070 89
imp 9071 89
imp 1493 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
= 6336 1540
imp 9081 89
imp 9080 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9068 89
= 7854 17
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 9088 9093
imp 7853 9094
imp 9095 89
imp 9087 9096
imp 9097 89
imp 9098 89
imp 9069 9099
imp 9100 89
imp 9101 89
imp 9067 9102
imp 9103 89
imp 7781 7090
imp 9104 9105
all 9106
all 9107
+ 1970 1
= 9109 51
imp 9110 89
all 9111
imp 9112 89
imp 9113 776
imp 8757 1858
imp 9115 89
imp 9116 89
imp 1493 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 9125 6338
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
= 1216 1970
imp 9131 89
all 9132
imp 9133 89
= 4213 17
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 6344 9139
imp 9134 9140
imp 9141 89
imp 9130 9142
imp 9143 89
imp 9144 89
imp 6305 9145
imp 9146 89
imp 9147 89
imp 9114 9148
imp 9149 89
imp 7844 1704
imp 9150 9151
all 9152
all 9153
all 9154
spec 6366 542 6562
spec 9155 394 9156
spec 9108 142 9157
spec 9066 17 9158
spec 9014 127 9159
mp 7672 9160 6562
mp 8211 9161 6562
refl 378
law 9163
subst 8988 378 394 9162 9164
= 2032 5
imp 9166 89
all 9167
imp 9168 89
imp 9169 776
= 8 549
imp 9171 89
all 9172
imp 9173 89
= 1746 1748
imp 1835 3202
imp 9176 89
imp 9177 89
imp 2082 9178
imp 9179 89
imp 9180 89
imp 9175 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
all 9193
imp 9194 89
imp 9174 9195
imp 9196 89
imp 9170 9197
imp 9198 89
= 1 8075
spec 53 127 6562
refl 8494
law 9202
subst 9200 8494 127 9201 9203
subst 9199 127 8494 9204 6562
subst 8987 394 378 9165 9205
mp 8184 8956 9206
mp 7613 9207 6562
mp 6288 8072 9208
mp 7963 8051 9209
imp 7282 7945
spec 940 542 6562
spec 9211 5 9212
= 1772 549
imp 9214 89
all 9215
imp 9216 89
imp 5051 7282
imp 9217 9218
imp 3285 9219
imp 7061 7794
imp 1839 9221
imp 255 9222
all 9223
spec 9224 127 6562
spec 9220 5 9225
imp 7653 259
imp 713 7695
all 9228
all 9229
imp 9230 1594
imp 9231 89
imp 9232 89
imp 1493 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 259
all 9242
spec 6371 542 6562
spec 7305 542 7310
spec 117 51 6562
mp 7303 9245 9246
mp 3723 9247 7884
mp 3964 9244 9248
spec 9243 142 9249
spec 9227 127 9250
mp 8211 9251 6562
mp 389 9226 9252
* 51 142
s 9254
+ 9255 1
= 9256 542
imp 9257 89
all 9258
imp 9259 89
= 592 9255
imp 9261 89
all 9262
imp 9263 89
* 51 394
s 9265
= 1772 9266
imp 9267 89
all 9268
imp 9269 89
+ 9266 1
= 9271 5
imp 9272 89
all 9273
imp 9274 89
= 1772 5
imp 9276 89
all 9277
imp 9278 89
imp 9275 9279
imp 9270 9280
= 3088 5
imp 9282 89
all 9283
imp 9284 89
imp 123 9285
imp 7554 9286
all 9287
* 51 127
s 9289
spec 140 313 6562
spec 9288 9290 9291
spec 9281 394 9292
= 313 9290
= 591 1
imp 9295 9279
spec 125 313 6562
spec 9296 9290 9297
= 1 9255
= 9255 1
+ 127 51
+ 1 142
= 143 9302
spec 15 127 6562
spec 9303 51 9304
+ 142 51
= 1 9306
= 9306 1
+ 127 0
s 9309
+ 142 0
s 9311
= 9312 208
add0 127
law 9314
refl 9310
law 9316
subst 9313 9309 127 9315 9317
addS 127 0
law 9319
subst 9308 9310 313 9318 9320
refl 9301
law 9322
subst 9307 9301 313 9321 9323
= 9255 208
spec 56 127 6562
refl 9290
law 9327
subst 9325 9289 127 9326 9328
subst 9300 313 9301 9324 9329
subst 9300 9301 2958 9305 9330
subst 9299 9290 2958 9331 9328
subst 9295 9301 2958 9305 9324
subst 9295 2958 9290 9332 9333
mp 9294 9298 9334
mp 9264 9293 9335
* 127 142
+ 9337 1
= 9338 542
imp 9339 89
all 9340
imp 9341 89
= 9256 9337
imp 9343 89
all 9344
imp 9345 89
* 142 394
= 9271 9347
imp 9348 89
all 9349
imp 9350 89
+ 9347 1
= 9352 5
imp 9353 89
all 9354
imp 9355 89
imp 9356 9275
imp 9351 9357
* 51 542
s 9359
+ 9360 1
= 9361 17
imp 9362 89
all 9363
imp 9364 89
= 9361 5
imp 9366 89
all 9367
imp 9368 89
imp 123 9369
imp 9365 9370
all 9371
spec 140 9290 6562
spec 9372 1147 9373
spec 9358 394 9374
= 143 142
imp 9376 89
all 9377
imp 9378 89
= 3287 5
imp 9380 89
all 9381
imp 9382 89
= 9271 905
imp 9384 89
all 9385
imp 9386 89
imp 9383 9387
imp 3285 9388
imp 1714 9389
* 51 17
s 9391
+ 9392 1
= 9393 872
imp 9394 89
all 9395
imp 9396 89
imp 123 9397
imp 255 9398
imp 3616 9399
all 9400
= 9393 163
imp 9402 89
all 9403
imp 9404 89
imp 123 9405
imp 255 9406
imp 1220 9407
all 9408
all 9409
spec 1391 51 6562
spec 9410 17 9411
spec 9401 127 9412
spec 9390 127 9413
= 51 17
imp 9415 89
= 51 1
imp 9417 89
imp 9418 1242
imp 259 9419
spec 225 51 6562
spec 9420 17 9421
= 0 17
imp 9423 89
= 2 127
imp 9425 89
all 9426
imp 9427 89
spec 6785 17 6786
spec 112 17 6562
mp 9428 9429 9430
= 907 0
refl 17
law 9433
subst 777 17 0 6562 9434
mul0 127
law 9436
subst 9432 0 17 9435 9437
subst 7202 378 0 9438 9165
mp 6907 7895 9439
intro 9440
subst 206 0 17 6562 7454
mp 776 9441 9442
intro 9443
mp 9424 9431 9444
mp 523 9422 9445
= 17 51
refl 51
law 9448
subst 1163 51 17 6562 9449
mp 9447 6562 9450
intro 9451
mp 9416 9446 9452
mp 1220 9414 9453
mp 389 9454 9252
spec 107 127 6562
mp 9379 9455 9456
mp 9346 9375 9457
= 1147 394
= 9337 1
imp 9460 9356
spec 125 1147 6562
spec 9461 394 9462
= 907 8989
spec 66 127 6562
spec 9464 17 9465
subst 8988 378 1147 9466 9164
subst 9460 378 394 9162 9467
mp 9459 9463 9468
mp 9342 9458 9469
mp 9260 9336 9470
mp 5742 9253 9471
mp 3281 9472 6562
mp 7339 9213 9473
mp 7955 9210 9474
mp 7936 7948 9475
subst 7282 1 17 7927 9476
mp 7624 7896 9477
mp 89 6562 9478
intro 9479
gen 9480
mp 7615 7620 9481
intro 9482
dne 9483
mp 89 6562 9484
intro 9485
gen 9486
mp 7550 7586 9487
intro 9488
dne 9489
intro 9490
dne 9491
mp 1016 6562 9492
intro 9493
= 142 1
= 70 17
refl 1
law 9497
subst 1243 1 51 6562 9498
spec 53 5 6562
subst 9496 51 1 9499 9500
= 1 69
imp 1676 2336
imp 9503 89
imp 9504 89
imp 1493 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 7075 1054
imp 2037 1054
imp 8187 6963
imp 9516 89
imp 9517 89
imp 1493 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
= 6336 394
imp 9527 89
imp 9526 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
= 3456 17
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 6621 9538
imp 4258 9539
imp 9540 89
imp 9533 9541
imp 9542 89
imp 9543 89
imp 9515 9544
imp 9545 89
imp 9546 89
imp 9514 9547
imp 9548 89
imp 6335 6380
imp 9549 9550
= 6336 542
imp 9552 89
imp 7653 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 7339 89
imp 6930 9559
imp 3723 9560
imp 9561 89
imp 9558 9562
imp 9563 89
imp 9564 89
imp 7626 9565
imp 9566 89
imp 9567 89
imp 7625 9568
imp 9569 89
imp 9526 6614
imp 9570 9571
all 9572
imp 7677 776
imp 6946 776
imp 1839 7695
all 9576
all 9577
imp 9578 1858
imp 9579 89
imp 9580 89
imp 1493 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
= 6336 549
imp 9590 89
imp 9589 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
= 3368 17
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 6982 9601
imp 7731 9602
imp 9603 89
imp 9596 9604
imp 9605 89
imp 9606 89
imp 9575 9607
imp 9608 89
imp 9609 89
imp 9574 9610
imp 9611 89
imp 1657 7230
all 9613
all 9614
imp 9615 1692
imp 9616 89
imp 9617 89
imp 1493 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 6923
imp 9612 9627
all 9628
all 9629
imp 7749 776
imp 1839 7767
all 9632
all 9633
imp 9634 1858
imp 9635 89
imp 9636 89
imp 1493 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 6338
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 6344 9052
imp 7790 9651
imp 9652 89
imp 9650 9653
imp 9654 89
imp 9655 89
imp 6305 9656
imp 9657 89
imp 9658 89
imp 9631 9659
imp 9660 89
imp 1657 7695
all 9662
all 9663
imp 9664 1692
imp 9665 89
imp 9666 89
imp 1493 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 1704
imp 9661 9676
all 9677
all 9678
all 9679
spec 6366 142 6562
spec 9680 127 9681
spec 9630 17 9682
spec 9573 1 9683
spec 9551 5 9684
mp 6398 9685 6562
mp 9513 9686 6562
refl 59
law 9688
subst 9502 59 127 9687 9689
subst 9495 59 5 9501 9690
mp 1016 6562 9691
intro 9692
mp 1221 9494 9693
intro 9694
dne 9695
mp 1016 6562 9696
intro 9697
gen 9698
mp 6400 6562 9699
intro 9700
dne 9701
intro 9702
intro 9703
intro 9704
intro 9705
intro 9706
gen 9707
gen 9708
gen 9709
gen 9710
mp 6464 7517 9711
intro 9712
imp 5989 259
all 9714
imp 6369 9715
all 9716
imp 3074 259
all 9718
ind 6369
imp 6826 1163
spec 3076 5 6562
spec 9721 1 9722
mp 3074 9723 6562
subst 1243 1 51 9724 9498
spec 107 51 6562
subst 259 51 1 9725 9726
intro 9727
gen 9728
mp 9719 9720 9729
= 5 8989
imp 9731 89
imp 6922 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 6082 9737
imp 1610 1673
all 9739
all 9740
imp 9741 2287
imp 9742 89
imp 9743 89
imp 1493 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 1657 6321
all 9753
all 9754
imp 9755 1692
imp 9756 89
imp 9757 89
imp 1493 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
* 1 394
= 5 9767
imp 9768 89
imp 9766 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9752 9774
all 9775
spec 6030 17 6562
spec 9776 5 9777
spec 9738 1 9778
mp 5989 9779 6562
mp 6021 6562 6562
intro 9781
intro 9782
mp 6023 6562 9783
intro 9784
dne 9785
refl 5
law 9787
subst 797 5 6020 9786 9788
spec 266 1 6562
spec 265 127 9790
imp 6922 259
spec 9792 1 6562
mp 6019 6562 6562
intro 9794
intro 9795
mp 6023 6562 9796
intro 9797
dne 9798
mp 6019 9793 9799
mp 259 9791 9800
mp 389 9801 6562
subst 259 6020 5 9789 9802
mp 255 6562 9803
intro 9804
gen 9805
mp 6026 9780 9806
intro 9807
dne 9808
intro 9809
gen 9810
intro 9811
gen 9812
mp 9717 9730 9813
intro 9814
gen 9815
mp 6372 9713 9816
intro 9817
* 5 17
= 9819 142
= 6020 394
imp 6324 3588
imp 9822 89
imp 9823 89
imp 1493 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 8187 1824
imp 9833 89
imp 9834 89
imp 1493 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9526 119
imp 9843 9844
imp 7629 2018
imp 9846 89
imp 9847 89
imp 1493 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 7653 119
imp 9856 9857
all 9858
imp 9664 2336
imp 9860 89
imp 9861 89
imp 1493 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9675 119
imp 9870 9871
all 9872
all 9873
spec 6047 394 6562
spec 9874 127 9875
spec 9859 1 9876
spec 9845 5 9877
mp 6335 9878 6562
mp 9832 9879 6562
subst 9821 1 5 9880 6562
intro 9881
mp 6337 6562 6562
intro 9883
intro 9884
mp 6339 6562 9885
intro 9886
dne 9887
mp 6337 9882 9888
intro 9889
mp 6335 6562 6562
intro 9891
intro 9892
mp 6339 6562 9893
intro 9894
dne 9895
mp 6335 9890 9896
intro 9897
mp 6340 9898 6562
mp 9820 6562 9899
intro 9900
gen 9901
mp 6342 6562 9902
intro 9903
dne 9904
intro 9905
mp 6351 6562 6562
intro 9907
intro 9908
mp 6353 6562 9909
intro 9910
dne 9911
mp 6351 9906 9912
intro 9913
mp 6343 6562 6562
intro 9915
intro 9916
mp 6353 6562 9917
intro 9918
dne 9919
mp 6343 9914 9920
intro 9921
mp 6354 6562 6562
intro 9923
intro 9924
mp 6356 6562 9925
intro 9926
dne 9927
mp 6354 9922 9928
intro 9929
mp 6305 6562 6562
intro 9931
intro 9932
mp 6356 6562 9933
intro 9934
dne 9935
mp 6305 9930 9936
intro 9937
mp 6357 6562 6562
intro 9939
intro 9940
mp 6359 6562 9941
intro 9942
dne 9943
mp 6357 9938 9944
intro 9945
mp 6304 6562 6562
intro 9947
intro 9948
mp 6359 6562 9949
intro 9950
dne 9951
mp 6304 9946 9952
intro 9953
mp 6360 9954 6562
intro 9955
intro 9956
gen 9957
gen 9958
gen 9959
gen 9960
gen 9961
mp 6367 9818 9962
intro 9963
= 184 1773
imp 9965 89
all 9966
imp 9967 89
imp 9968 6106
all 9969
all 9970
* 4124 5
s 9972
= 1772 9973
imp 9974 89
all 9975
imp 9976 89
* 1 9973
+ 9978 394
= 17 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9977 9984
imp 9985 89
imp 9986 89
imp 9971 9987
imp 9988 89
imp 9989 89
imp 1493 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 6290
all 9999
all 10000
all 10001
imp 6294 10002
all 10003
imp 1497 6321
all 10005
all 10006
imp 10007 3306
imp 10008 89
imp 10009 89
imp 1493 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
= 1616 9337
imp 10019 89
all 10020
imp 10021 89
imp 10022 796
= 9338 1614
imp 10024 89
all 10025
imp 10026 89
* 542 549
+ 10028 127
= 10029 6147
= 1772 6199
imp 10031 89
all 10032
imp 10033 89
+ 6204 394
= 17 10035
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
imp 10034 10040
imp 10041 89
imp 10042 89
imp 6195 10043
imp 10044 89
imp 10045 89
imp 1493 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
* 1970 2091
= 184 10055
imp 10056 89
all 10057
imp 10058 89
imp 10059 1768
all 10060
all 10061
* 1540 1748
s 10063
* 10064 5
s 10065
= 592 10066
imp 10067 89
all 10068
imp 10069 89
* 1 10066
+ 10071 142
= 17 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10070 10077
imp 10078 89
imp 10079 89
imp 10062 10080
imp 10081 89
imp 10082 89
imp 1493 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 2453
imp 10092 89
imp 10093 89
imp 10054 10094
imp 10095 89
imp 10096 89
imp 10030 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 10027 10111
imp 10112 89
imp 10023 10113
imp 10114 89
imp 2370 206
imp 2412 3637
imp 10117 89
imp 10118 89
imp 2377 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 2375 10133
imp 10134 89
imp 10116 10135
imp 10136 89
+ 127 4676
+ 17 4678
= 10138 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 10137 10146
imp 10115 10147
imp 10018 10148
all 10149
all 10150
all 10151
ind 6294
= 3367 6281
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 6252 776
imp 3341 3202
imp 10162 89
imp 10163 89
imp 3260 10164
imp 10165 89
imp 10166 89
imp 6258 10167
imp 10168 89
imp 10169 89
all 10170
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
imp 6257 10181
imp 10182 89
imp 10161 10183
imp 10184 89
imp 6279 1017
imp 10185 10186
imp 2036 796
imp 2119 2453
imp 10189 89
imp 10190 89
imp 2082 10191
imp 10192 89
imp 10193 89
imp 2045 10194
imp 10195 89
imp 10196 89
all 10197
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
imp 2043 10208
imp 10209 89
imp 10188 10210
imp 10211 89
imp 2036 206
imp 2119 2527
imp 10214 89
imp 10215 89
imp 2082 10216
imp 10217 89
imp 10218 89
imp 2045 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 2043 10233
imp 10234 89
imp 10213 10235
imp 10236 89
imp 10237 119
imp 10212 10238
all 10239
imp 7354 796
imp 7040 2728
imp 10242 89
imp 10243 89
imp 7360 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 7359 10258
imp 10259 89
imp 10241 10260
imp 10261 89
imp 7381 119
imp 10262 10263
all 10264
all 10265
spec 2779 142 6562
spec 10266 127 10267
spec 10240 5 10268
spec 10187 1 10269
imp 9285 776
= 8 542
imp 10272 89
all 10273
imp 10274 89
= 1746 1540
imp 3260 9178
imp 10277 89
imp 10278 89
imp 10276 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10275 10293
imp 10294 89
imp 10271 10295
imp 10296 89
= 9337 8989
imp 1497 6106
all 10299
all 10300
imp 10301 2261
imp 10302 89
imp 10303 89
imp 1493 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 10312 1163
spec 3076 394 6562
spec 10313 17 10314
mp 10018 10315 6562
refl 1147
law 10317
subst 10298 17 51 10316 10318
subst 9460 9289 127 9326 10319
= 7 9347
imp 10321 89
all 10322
imp 10323 89
imp 10324 776
* 549 720
+ 10326 127
= 10327 142
* 2091 2054
= 184 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 1768
all 10334
all 10335
* 1748 1970
s 10337
* 10338 5
s 10339
= 592 10340
imp 10341 89
all 10342
imp 10343 89
* 1 10340
+ 10345 142
= 17 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
imp 10344 10351
imp 10352 89
imp 10353 89
imp 10336 10354
imp 10355 89
imp 10356 89
imp 1493 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 3202
imp 10366 89
imp 10367 89
imp 2193 10368
imp 10369 89
imp 10370 89
imp 10328 10371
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
imp 10382 89
all 10383
imp 10384 89
imp 9356 10385
imp 10386 89
imp 10325 10387
imp 10388 89
= 1614 1
spec 56 142 6562
= 1614 9767
refl 1142
law 10393
subst 10392 17 51 10316 10394
subst 10390 9254 142 10391 10395
subst 10389 1142 142 10396 6562
subst 10297 1147 127 10320 10397
mp 2477 10270 10398
mp 10137 10399 6562
= 7928 6281
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
spec 3086 394 6562
spec 10407 5 10408
subst 10160 5 1 10400 10409
intro 10410
intro 10411
intro 10412
gen 10413
gen 10414
gen 10415
mp 10152 10153 10416
imp 1804 7230
all 10418
all 10419
imp 10420 6963
imp 10421 89
imp 10422 89
imp 1493 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
all 10432
imp 9241 89
all 10434
imp 10435 89
spec 1742 542 6562
spec 10436 127 10437
+ 127 5054
= 5053 10439
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
* 17 720
s 10447
+ 10448 1
* 17 549
= 10449 10450
imp 10451 89
all 10452
imp 10453 89
imp 10454 206
+ 10450 1
= 10456 10447
imp 10457 89
all 10458
imp 10459 89
* 394 1748
+ 10461 127
* 394 1970
= 10462 10463
* 1748 3759
= 184 10465
imp 10466 89
all 10467
imp 10468 89
imp 10469 1768
all 10470
all 10471
* 720 2083
s 10473
* 10474 5
s 10475
= 1772 10476
imp 10477 89
all 10478
imp 10479 89
* 1 10476
+ 10481 394
= 17 10482
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 10480 10487
imp 10488 89
imp 10489 89
imp 10472 10490
imp 10491 89
imp 10492 89
imp 1493 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
* 1748 2046
= 184 10502
imp 10503 89
all 10504
imp 10505 89
imp 10506 1768
all 10507
all 10508
* 720 2054
s 10510
* 10511 5
s 10512
= 592 10513
imp 10514 89
all 10515
imp 10516 89
* 1 10513
+ 10518 142
= 17 10519
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 10517 10524
imp 10525 89
imp 10526 89
imp 10509 10527
imp 10528 89
imp 10529 89
imp 1493 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 2527
imp 10539 89
imp 10540 89
imp 10501 10541
imp 10542 89
imp 10543 89
imp 10464 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10460 10558
imp 10559 89
imp 10455 10560
imp 10561 89
imp 10562 89
all 10563
* 127 1540
s 10565
+ 10566 1
= 10567 17
imp 10568 89
all 10569
imp 10570 89
imp 10571 206
= 25 10565
imp 10573 89
all 10574
imp 10575 89
* 542 2091
= 1968 10577
* 1970 4309
= 184 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 1768
all 10584
all 10585
* 1540 2046
s 10587
* 10588 5
s 10589
= 1772 10590
imp 10591 89
all 10592
imp 10593 89
* 1 10590
+ 10595 394
= 17 10596
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 10594 10601
imp 10602 89
imp 10603 89
imp 10586 10604
imp 10605 89
imp 10606 89
imp 1493 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10615 2644
imp 10616 89
imp 10617 89
imp 10578 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 10576 10632
imp 10633 89
imp 10572 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
* 1 542
spec 2946 10640 6562
spec 10639 9767 10641
+ 394 7990
+ 142 7854
= 10643 10644
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
= 8060 10644
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
= 10643 8001
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
= 4222 8020
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
= 4222 8029
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 8036 10679
imp 10672 10680
+ 549 8711
+ 127 8713
= 10682 10683
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
= 10682 8714
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 8721 10697
imp 10690 10698
all 10699
+ 127 4472
= 4471 10701
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
= 4471 8873
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 8880 10715
imp 10708 10716
all 10717
all 10718
spec 903 720 6562
spec 10719 127 10720
spec 10700 1 10721
spec 10681 17 10722
* 1540 10447
s 10724
+ 10725 1
* 1540 10450
= 10726 10727
imp 10728 89
all 10729
imp 10730 89
imp 10731 1054
+ 10727 1
= 10733 10724
imp 10734 89
all 10735
imp 10736 89
* 2091 10461
+ 10738 127
* 2091 10463
= 10739 10740
* 4309 10465
= 184 10742
imp 10743 89
all 10744
imp 10745 89
imp 10746 1768
all 10747
all 10748
* 2046 10473
s 10750
* 10751 5
s 10752
= 1772 10753
imp 10754 89
all 10755
imp 10756 89
* 1 10753
+ 10758 394
= 17 10759
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
imp 10757 10764
imp 10765 89
imp 10766 89
imp 10749 10767
imp 10768 89
imp 10769 89
imp 1493 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
* 4309 10502
= 184 10779
imp 10780 89
all 10781
imp 10782 89
imp 10783 1768
all 10784
all 10785
* 2046 10510
s 10787
* 10788 5
s 10789
= 592 10790
imp 10791 89
all 10792
imp 10793 89
* 1 10790
+ 10795 142
= 17 10796
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 10794 10801
imp 10802 89
imp 10803 89
imp 10786 10804
imp 10805 89
imp 10806 89
imp 1493 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
* 59 549
= 10816 17
imp 10817 89
imp 1869 10818
imp 10819 89
imp 10820 89
imp 10815 10821
imp 10822 89
imp 10823 89
imp 10778 10824
imp 10825 89
imp 10826 89
imp 10741 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10737 10841
imp 10842 89
imp 10732 10843
imp 10844 89
= 59 1970
imp 10846 89
all 10847
imp 10848 89
= 1 1748
imp 1221 10850
imp 10849 10851
all 10852
imp 10853 89
imp 7853 10854
imp 10855 89
* 1748 10565
s 10857
+ 10858 1
* 1748 8769
= 10859 10860
imp 10861 89
all 10862
imp 10863 89
imp 10864 2037
+ 10860 1
= 10866 10857
imp 10867 89
all 10868
imp 10869 89
* 2054 8781
+ 10871 127
* 2054 10577
= 10872 10873
* 3778 10579
= 184 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 1768
all 10880
all 10881
* 3759 10587
s 10883
* 10884 5
s 10885
= 1772 10886
imp 10887 89
all 10888
imp 10889 89
* 1 10886
+ 10891 394
= 17 10892
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
imp 10890 10897
imp 10898 89
imp 10899 89
imp 10882 10900
imp 10901 89
imp 10902 89
imp 1493 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
* 3778 8783
= 184 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 1768
all 10917
all 10918
* 3759 8791
s 10920
* 10921 5
s 10922
= 592 10923
imp 10924 89
all 10925
imp 10926 89
* 1 10923
+ 10928 142
= 17 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10927 10934
imp 10935 89
imp 10936 89
imp 10919 10937
imp 10938 89
imp 10939 89
imp 1493 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 10948 2125
imp 10949 89
imp 10950 89
imp 10911 10951
imp 10952 89
imp 10953 89
imp 10874 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10870 10968
imp 10969 89
imp 10865 10970
imp 10971 89
= 10567 8769
imp 10973 89
all 10974
imp 10975 89
imp 10976 206
+ 8769 1
= 10978 10565
imp 10979 89
all 10980
imp 10981 89
+ 8781 127
= 10983 10577
= 592 8794
imp 10985 89
all 10986
imp 10987 89
+ 8799 142
= 17 10989
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 10988 10994
imp 10995 89
imp 10996 89
imp 8790 10997
imp 10998 89
imp 10999 89
imp 1493 11000
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 11008 2527
imp 11009 89
imp 11010 89
imp 10615 11011
imp 11012 89
imp 11013 89
imp 10984 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 10982 11028
imp 11029 89
imp 10977 11030
imp 11031 89
imp 11032 10679
imp 10972 11033
imp 10856 11034
= 59 2091
imp 11036 89
all 11037
imp 11038 89
= 1 1970
imp 1221 11040
imp 11039 11041
all 11042
imp 11043 89
imp 9134 11044
imp 11045 89
* 142 1748
* 1970 11047
s 11048
+ 11049 1
* 142 1540
* 1970 11051
= 11050 11052
imp 11053 89
all 11054
imp 11055 89
imp 11056 796
+ 11052 1
= 11058 11048
imp 11059 89
all 11060
imp 11061 89
* 549 2091
* 2083 11063
+ 11064 127
* 549 2054
* 2083 11066
= 11065 11067
* 2091 3778
* 3777 11069
= 184 11070
imp 11071 89
all 11072
imp 11073 89
imp 11074 1768
all 11075
all 11076
s 10742
* 11078 5
s 11079
= 1772 11080
imp 11081 89
all 11082
imp 11083 89
* 1 11080
+ 11085 394
= 17 11086
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
imp 11084 11091
imp 11092 89
imp 11093 89
imp 11077 11094
imp 11095 89
imp 11096 89
imp 1493 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
* 2091 4309
* 3777 11106
= 184 11107
imp 11108 89
all 11109
imp 11110 89
imp 11111 1768
all 11112
all 11113
s 10779
* 11115 5
s 11116
= 592 11117
imp 11118 89
all 11119
imp 11120 89
* 1 11117
+ 11122 142
= 17 11123
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 11121 11128
imp 11129 89
imp 11130 89
imp 11114 11131
imp 11132 89
imp 11133 89
imp 1493 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 2453
imp 11143 89
imp 11144 89
imp 11105 11145
imp 11146 89
imp 11147 89
imp 11068 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11062 11162
imp 11163 89
imp 11057 11164
imp 11165 89
s 11047
+ 11167 1
= 11168 11051
imp 11169 89
all 11170
imp 11171 89
imp 11172 206
+ 11051 1
= 11174 11047
imp 11175 89
all 11176
imp 11177 89
+ 11063 127
= 11179 11066
= 184 11069
imp 11181 89
all 11182
imp 11183 89
imp 11184 1768
all 11185
all 11186
s 10465
* 11188 5
s 11189
= 1772 11190
imp 11191 89
all 11192
imp 11193 89
* 1 11190
+ 11195 394
= 17 11196
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 11194 11201
imp 11202 89
imp 11203 89
imp 11187 11204
imp 11205 89
imp 11206 89
imp 1493 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
= 184 11106
imp 11216 89
all 11217
imp 11218 89
imp 11219 1768
all 11220
all 11221
s 10502
* 11223 5
s 11224
= 592 11225
imp 11226 89
all 11227
imp 11228 89
* 1 11225
+ 11230 142
= 17 11231
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 11229 11236
imp 11237 89
imp 11238 89
imp 11222 11239
imp 11240 89
imp 11241 89
imp 1493 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11250 2527
imp 11251 89
imp 11252 89
imp 11215 11253
imp 11254 89
imp 11255 89
imp 11180 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11178 11270
imp 11271 89
imp 11173 11272
imp 11273 89
imp 11274 8721
imp 11166 11275
imp 11046 11276
all 11277
= 1216 2091
imp 11279 89
all 11280
imp 11281 89
= 59 2054
imp 11283 89
all 11284
imp 11285 89
= 1 2091
imp 1221 11287
imp 11286 11288
all 11289
imp 11290 89
imp 11282 11291
imp 11292 89
s 10740
+ 11294 1
* 2091 127
= 11295 11296
imp 11297 89
all 11298
imp 11299 89
imp 11300 796
+ 11296 1
= 11302 10740
imp 11303 89
all 11304
imp 11305 89
* 2046 542
+ 11307 127
= 11308 10750
* 2054 3777
* 3767 11310
= 184 11311
imp 11312 89
all 11313
imp 11314 89
imp 11315 1768
all 11316
all 11317
s 10875
* 11319 5
s 11320
= 1772 11321
imp 11322 89
all 11323
imp 11324 89
* 1 11321
+ 11326 394
= 17 11327
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 11325 11332
imp 11333 89
imp 11334 89
imp 11318 11335
imp 11336 89
imp 11337 89
imp 1493 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
* 3767 1970
= 184 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 1768
all 11352
all 11353
* 3778 1540
s 11355
* 11356 5
s 11357
= 592 11358
imp 11359 89
all 11360
imp 11361 89
* 1 11358
+ 11363 142
= 17 11364
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
imp 11362 11369
imp 11370 89
imp 11371 89
imp 11354 11372
imp 11373 89
imp 11374 89
imp 1493 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 2453
imp 11384 89
imp 11385 89
imp 11346 11386
imp 11387 89
imp 11388 89
imp 11309 11389
imp 11390 89
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
imp 11306 11403
imp 11404 89
imp 11301 11405
imp 11406 89
s 10463
+ 11408 1
= 11409 127
imp 11410 89
all 11411
imp 11412 89
imp 11413 206
= 128 10463
imp 11415 89
all 11416
imp 11417 89
= 2676 10473
= 184 11310
imp 11420 89
all 11421
imp 11422 89
imp 11423 1768
all 11424
all 11425
s 10579
* 11427 5
s 11428
= 1772 11429
imp 11430 89
all 11431
imp 11432 89
* 1 11429
+ 11434 394
= 17 11435
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
imp 11433 11440
imp 11441 89
imp 11442 89
imp 11426 11443
imp 11444 89
imp 11445 89
imp 1493 11446
imp 11447 89
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 2753
imp 11455 89
imp 11456 89
imp 11419 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11418 11471
imp 11472 89
imp 11414 11473
imp 11474 89
imp 11475 8880
imp 11407 11476
imp 11293 11477
all 11478
all 11479
= 1216 2054
imp 11481 89
all 11482
imp 11483 89
= 59 2083
imp 11485 89
all 11486
imp 11487 89
= 1 2054
imp 1221 11489
imp 11488 11490
all 11491
imp 11492 89
imp 11484 11493
imp 11494 89
* 2054 142
s 11496
+ 11497 1
* 2054 127
= 11498 11499
imp 11500 89
all 11501
imp 11502 89
imp 11503 796
+ 11499 1
= 11505 11496
imp 11506 89
all 11507
imp 11508 89
* 3759 542
+ 11510 127
* 3759 549
= 11511 11512
* 3766 2091
= 184 11514
imp 11515 89
all 11516
imp 11517 89
imp 11518 1768
all 11519
all 11520
* 3777 1748
s 11522
* 11523 5
s 11524
= 1772 11525
imp 11526 89
all 11527
imp 11528 89
* 1 11525
+ 11530 394
= 17 11531
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
imp 11529 11536
imp 11537 89
imp 11538 89
imp 11521 11539
imp 11540 89
imp 11541 89
imp 1493 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
* 3766 1970
= 184 11551
imp 11552 89
all 11553
imp 11554 89
imp 11555 1768
all 11556
all 11557
* 3777 1540
s 11559
* 11560 5
s 11561
= 592 11562
imp 11563 89
all 11564
imp 11565 89
* 1 11562
+ 11567 142
= 17 11568
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 11566 11573
imp 11574 89
imp 11575 89
imp 11558 11576
imp 11577 89
imp 11578 89
imp 1493 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 2453
imp 11588 89
imp 11589 89
imp 11550 11590
imp 11591 89
imp 11592 89
imp 11513 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11509 11607
imp 11608 89
imp 11504 11609
imp 11610 89
imp 2774 8938
imp 11611 11612
imp 11495 11613
all 11614
all 11615
all 11616
spec 5977 720 6562
spec 11617 1575 11618
spec 11480 3045 11619
spec 11278 127 11620
spec 11035 1 11621
mp 8899 11622 6562
= 10859 5
imp 11624 89
all 11625
imp 11626 89
imp 11627 2037
= 8 10857
imp 11629 89
all 11630
imp 11631 89
= 1746 10873
imp 1835 2125
imp 11634 89
imp 11635 89
imp 10911 11636
imp 11637 89
imp 11638 89
imp 11633 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11632 11653
imp 11654 89
imp 11628 11655
imp 11656 89
* 142 542
* 720 3045
* 394 549
= 11660 1
* 5990 542
* 17 1540
* 11663 549
= 11664 1
* 5 6147
= 1 10727
= 10727 1
* 5 5873
* 1540 549
* 17 11670
= 11671 70
* 1 1540
= 5054 11673
spec 66 720 6562
spec 11674 542 11675
refl 11669
law 11677
subst 11672 5873 6147 11676 11678
* 11663 1
* 17 5054
= 11680 11681
* 163 1
* 127 59
= 11683 11684
all 11685
spec 86 5 6562
spec 11686 720 11687
spec 11682 542 11688
* 3366 542
* 1540 17
* 11691 549
* 1 549
= 11692 11693
spec 11674 5 11675
refl 11690
law 11696
subst 11694 3366 5990 11695 11697
= 1 11692
* 11691 1
* 1540 70
= 11700 11701
* 7990 1
* 1748 59
= 11703 11704
all 11705
spec 86 720 6562
spec 11706 5 11707
spec 11702 542 11708
subst 11699 11690 11659 11709 11697
subst 11668 11690 11662 11698 11710
subst 11668 11662 11669 11689 11711
subst 11668 11669 11666 11679 11712
refl 11659
law 11714
subst 11667 11659 11666 11713 11715
subst 11665 11669 11666 11679 11689
subst 11665 11666 11659 11716 11717
= 11660 11693
= 184 2420
imp 11720 89
all 11721
imp 11722 89
imp 11723 7695
all 11724
all 11725
s 1773
* 11727 5
s 11728
= 2032 11729
imp 11730 89
all 11731
imp 11732 89
* 1 11729
+ 11734 549
= 17 11735
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
imp 11733 11740
imp 11741 89
imp 11742 89
imp 11726 11743
imp 11744 89
imp 11745 89
imp 1493 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 1752 7695
all 11755
all 11756
imp 11757 2018
imp 11758 89
imp 11759 89
imp 1493 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 1974 7767
all 11769
all 11770
imp 11771 1994
imp 11772 89
imp 11773 89
imp 1493 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 2822 7767
all 11783
all 11784
= 695 2828
imp 11786 89
all 11787
imp 11788 89
+ 2833 127
= 17 11790
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
imp 11789 11795
imp 11796 89
imp 11797 89
imp 11785 11798
imp 11799 89
imp 11800 89
imp 1493 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
= 1 11663
imp 11809 11810
imp 11782 11811
imp 2416 7830
all 11813
all 11814
imp 11815 2436
imp 11816 89
imp 11817 89
imp 1493 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 2492 7830
all 11827
all 11828
= 695 2498
imp 11830 89
all 11831
imp 11832 89
+ 2503 127
= 17 11834
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
imp 11833 11839
imp 11840 89
imp 11841 89
imp 11829 11842
imp 11843 89
imp 11844 89
imp 1493 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
= 1 6306
imp 11853 11854
imp 11826 11855
all 11856
imp 1657 8754
all 11858
all 11859
imp 11860 2336
imp 11861 89
imp 11862 89
imp 1493 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 6052 8754
all 11872
all 11873
imp 11874 6071
imp 11875 89
imp 11876 89
imp 1493 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
= 1 6091
imp 11885 11886
imp 11871 11887
all 11888
all 11889
spec 6089 720 6562
spec 11890 394 11891
spec 11857 5 11892
spec 11812 142 11893
mp 11768 11894 6562
mp 11754 11895 6562
refl 11658
law 11897
subst 11719 142 5990 11896 11898
subst 11661 11662 11659 11718 11899
= 7 6147
imp 11901 89
all 11902
imp 11903 89
imp 11904 2037
+ 6147 1
= 11906 5
imp 11907 89
all 11908
imp 11909 89
+ 6196 127
= 11911 142
* 2083 3759
= 184 11913
imp 11914 89
all 11915
imp 11916 89
imp 11917 1768
all 11918
all 11919
* 2091 2083
s 11921
* 11922 5
s 11923
= 592 11924
imp 11925 89
all 11926
imp 11927 89
* 1 11924
+ 11929 142
= 17 11930
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 11928 11935
imp 11936 89
imp 11937 89
imp 11920 11938
imp 11939 89
imp 11940 89
imp 1493 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 11949 2125
imp 11950 89
imp 11951 89
imp 2193 11952
imp 11953 89
imp 11954 89
imp 11912 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11910 11969
imp 11970 89
imp 11905 11971
imp 11972 89
* 142 549
* 720 1575
* 394 720
= 11976 1
* 5990 549
* 11663 720
= 11979 1
* 5 10326
= 1 10724
= 10724 1
* 5 4900
* 17 4232
= 11985 70
spec 11674 549 11675
refl 11984
law 11988
subst 11986 4900 10326 11987 11989
spec 11682 549 11688
* 3366 549
* 11691 720
* 1 720
= 11993 11994
refl 11992
law 11996
subst 11995 3366 5990 11695 11997
= 1 11993
spec 11702 549 11708
subst 11999 11992 11975 12000 11997
subst 11983 11992 11978 11998 12001
subst 11983 11978 11984 11991 12002
subst 11983 11984 11981 11990 12003
refl 11975
law 12005
subst 11982 11975 11981 12004 12006
subst 11980 11984 11981 11990 11991
subst 11980 11981 11975 12007 12008
= 11976 11994
refl 11974
law 12011
subst 12010 142 5990 11896 12012
subst 11977 11978 11975 12009 12013
subst 11973 11974 11975 12014 6562
subst 11657 11658 11659 11900 12015
mp 10845 11623 12016
mp 10562 12017 6562
mp 10665 10723 12018
= 6641 549
imp 12020 89
all 12021
imp 12022 89
imp 12023 776
= 7209 720
imp 12025 89
all 12026
imp 12027 89
+ 1748 127
= 12029 1970
= 592 2057
imp 12031 89
all 12032
imp 12033 89
+ 2062 142
= 17 12035
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
imp 12034 12040
imp 12041 89
imp 12042 89
imp 2053 12043
imp 12044 89
imp 12045 89
imp 1493 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 12054 3202
imp 12055 89
imp 12056 89
imp 7040 12057
imp 12058 89
imp 12059 89
imp 12030 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
imp 12028 12074
imp 12075 89
imp 12024 12076
imp 12077 89
imp 10976 796
imp 11008 2453
imp 12080 89
imp 12081 89
imp 10615 12082
imp 12083 89
imp 12084 89
imp 10984 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
imp 10982 12099
imp 12100 89
imp 12079 12101
imp 12102 89
= 6683 720
imp 12104 89
all 12105
imp 12106 89
imp 12107 206
= 7673 1540
imp 12109 89
all 12110
imp 12111 89
+ 1970 127
= 12113 2091
= 592 7015
imp 12115 89
all 12116
imp 12117 89
+ 7020 142
= 17 12119
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
imp 12118 12124
imp 12125 89
imp 12126 89
imp 7013 12127
imp 12128 89
imp 12129 89
imp 1493 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 12138 2527
imp 12139 89
imp 12140 89
imp 7171 12141
imp 12142 89
imp 12143 89
imp 12114 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12112 12158
imp 12159 89
imp 12108 12160
imp 12161 89
imp 12162 8036
imp 12103 12163
imp 11782 12164
= 3088 2422
imp 12166 89
all 12167
imp 12168 89
+ 2427 542
= 17 12170
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 12169 12175
imp 12176 89
imp 12177 89
imp 11815 12178
imp 12179 89
imp 12180 89
imp 1493 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
imp 11172 796
imp 11250 2453
imp 12191 89
imp 12192 89
imp 11215 12193
imp 12194 89
imp 12195 89
imp 11180 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
imp 11178 12210
imp 12211 89
imp 12190 12212
imp 12213 89
= 5428 1540
imp 12215 89
all 12216
imp 12217 89
imp 12218 206
= 7745 1748
imp 12220 89
all 12221
imp 12222 89
+ 2091 127
= 12224 2054
= 592 7146
imp 12226 89
all 12227
imp 12228 89
+ 7151 142
= 17 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12229 12235
imp 12236 89
imp 12237 89
imp 7143 12238
imp 12239 89
imp 12240 89
imp 1493 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12249 2527
imp 12250 89
imp 12251 89
imp 5547 12252
imp 12253 89
imp 12254 89
imp 12225 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
imp 12223 12269
imp 12270 89
imp 12219 12271
imp 12272 89
imp 12273 8721
imp 12214 12274
imp 12189 12275
all 12276
imp 2381 8754
all 12278
all 12279
imp 12280 2401
imp 12281 89
imp 12282 89
imp 1493 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
* 127 1970
s 12292
+ 12293 1
* 127 1748
= 12294 12295
imp 12296 89
all 12297
imp 12298 89
imp 12299 796
+ 12295 1
= 12301 12292
imp 12302 89
all 12303
imp 12304 89
* 542 2054
+ 12306 127
* 542 2083
= 12307 12308
* 1970 3777
= 184 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 1768
all 12315
all 12316
* 1540 4309
s 12318
* 12319 5
s 12320
= 1772 12321
imp 12322 89
all 12323
imp 12324 89
* 1 12321
+ 12326 394
= 17 12327
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
imp 12325 12332
imp 12333 89
imp 12334 89
imp 12317 12335
imp 12336 89
imp 12337 89
imp 1493 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
* 1970 3778
= 184 12347
imp 12348 89
all 12349
imp 12350 89
imp 12351 1768
all 12352
all 12353
* 1540 3759
s 12355
* 12356 5
s 12357
= 592 12358
imp 12359 89
all 12360
imp 12361 89
* 1 12358
+ 12363 142
= 17 12364
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
imp 12362 12369
imp 12370 89
imp 12371 89
imp 12354 12372
imp 12373 89
imp 12374 89
imp 1493 12375
imp 12376 89
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 2453
imp 12384 89
imp 12385 89
imp 12346 12386
imp 12387 89
imp 12388 89
imp 12309 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12305 12403
imp 12404 89
imp 12300 12405
imp 12406 89
= 4403 1748
imp 12408 89
all 12409
imp 12410 89
imp 12411 206
= 7809 1970
imp 12413 89
all 12414
imp 12415 89
+ 2054 127
= 12417 2083
= 592 5522
imp 12419 89
all 12420
imp 12421 89
+ 5527 142
= 17 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12422 12428
imp 12429 89
imp 12430 89
imp 5519 12431
imp 12432 89
imp 12433 89
imp 1493 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 2527
imp 12443 89
imp 12444 89
imp 4448 12445
imp 12446 89
imp 12447 89
imp 12418 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12416 12462
imp 12463 89
imp 12412 12464
imp 12465 89
imp 12466 8880
imp 12407 12467
imp 12291 12468
all 12469
all 12470
spec 12471 5 6562
spec 12277 1 12472
spec 12165 17 12473
mp 11768 12474 6562
mp 10562 12475 6562
mp 12078 12476 6562
mp 10658 12019 12477
mp 10651 6562 12478
intro 12479
gen 12480
mp 10564 10642 12481
intro 12482
dne 12483
mp 10446 6562 12484
intro 12485
gen 12486
mp 10433 10438 12487
intro 12488
dne 12489
intro 12490
intro 12491
intro 12492
gen 12493
gen 12494
gen 12495
intro 12496
gen 12497
mp 10004 10417 12498
intro 12499
gen 12500
gen 12501
gen 12502
mp 6299 9964 12503
intro 12504
s 11658
+ 12506 1
= 12507 6057
imp 12508 89
all 12509
imp 12510 89
+ 6062 11658
= 17 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 12511 12517
imp 12518 89
imp 12519 89
imp 6055 12520
imp 12521 89
imp 12522 89
imp 1493 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 9968 1673
all 12532
all 12533
= 592 9973
imp 12535 89
all 12536
imp 12537 89
+ 9978 142
= 17 12539
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 12538 12544
imp 12545 89
imp 12546 89
imp 12534 12547
imp 12548 89
imp 12549 89
imp 1493 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
= 695 9973
imp 12559 89
all 12560
imp 12561 89
+ 9978 127
= 17 12563
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 12562 12568
imp 12569 89
imp 12570 89
imp 12534 12571
imp 12572 89
imp 12573 89
imp 1493 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 119
imp 12558 12583
= 184 1978
imp 12585 89
all 12586
imp 12587 89
imp 12588 6321
all 12589
all 12590
s 1808
* 12592 5
s 12593
= 592 12594
imp 12595 89
all 12596
imp 12597 89
* 1 12594
+ 12599 142
= 17 12600
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
imp 12598 12605
imp 12606 89
imp 12607 89
imp 12591 12608
imp 12609 89
imp 12610 89
imp 1493 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
= 695 12594
imp 12620 89
all 12621
imp 12622 89
+ 12599 127
= 17 12624
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
imp 12623 12629
imp 12630 89
imp 12631 89
imp 12591 12632
imp 12633 89
imp 12634 89
imp 1493 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 12643 119
imp 12619 12644
all 12645
imp 1657 6106
all 12647
all 12648
imp 12649 2336
imp 12650 89
imp 12651 89
imp 1493 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
imp 12649 1692
imp 12661 89
imp 12662 89
imp 1493 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12671 119
imp 12660 12672
all 12673
all 12674
spec 6047 127 6562
spec 12675 183 12676
spec 12646 1 12677
spec 12584 6083 12678
mp 6082 12679 6562
= 8614 9973
imp 12681 89
all 12682
imp 12683 89
+ 9978 8612
= 17 12685
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
imp 12684 12690
imp 12691 89
imp 12692 89
imp 12534 12693
imp 12694 89
imp 12695 89
imp 1493 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
imp 6922 12704
imp 1610 6321
all 12706
all 12707
= 8771 1619
imp 12709 89
all 12710
imp 12711 89
+ 1624 8769
= 17 12713
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
imp 12712 12718
imp 12719 89
imp 12720 89
imp 12708 12721
imp 12722 89
imp 12723 89
imp 1493 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 7278 12732
all 12733
spec 1647 127 6562
spec 12734 17 12735
spec 12705 5 12736
mp 6042 12737 6562
mp 12531 12680 12738
intro 12739
intro 12740
gen 12741
gen 12742
gen 12743
gen 12744
mp 6090 12505 12745
intro 12746
= 592 6057
imp 12748 89
all 12749
imp 12750 89
+ 6062 142
= 17 12752
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 12751 12757
imp 12758 89
imp 12759 89
imp 6055 12760
imp 12761 89
imp 12762 89
imp 1493 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 6082 119
imp 12771 12772
all 12773
all 12774
imp 6046 12775
all 12776
imp 6815 2206
imp 12778 89
imp 12779 89
imp 1493 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 6826 119
imp 12788 12789
all 12790
all 12791
ind 6046
mp 6826 6843 6562
subst 1243 1 51 12794 9498
spec 6841 5 6842
mp 12788 12796 6562
subst 1017 51 1 12795 12797
intro 12798
intro 12799
gen 12800
gen 12801
mp 12792 12793 12802
= 17 8989
imp 12804 89
imp 6922 12805
imp 12806 89
imp 12807 89
all 12808
imp 6974 9769
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
imp 12582 12814
imp 12708 2287
imp 12816 89
imp 12817 89
imp 1493 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
= 5 10640
imp 12827 89
imp 12671 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
imp 12826 12833
all 12834
spec 6030 127 6562
spec 12835 17 12836
spec 12815 5 12837
mp 12771 12838 6562
= 17 9767
imp 12840 89
imp 6974 12841
imp 12842 89
imp 12843 89
all 12844
imp 1752 6106
all 12846
all 12847
imp 12848 7642
imp 12849 89
imp 12850 89
imp 1493 12851
imp 12852 89
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 12859 12828
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
imp 12643 12864
imp 1610 6106
all 12866
all 12867
imp 12868 2287
imp 12869 89
imp 12870 89
imp 1493 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
= 5 11693
imp 12880 89
imp 9626 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
imp 12879 12886
all 12887
spec 6030 142 6562
spec 12888 127 12889
spec 12865 5 12890
mp 12558 12891 6562
= 127 17
* 17 542
= 12894 1
mp 12840 6562 6562
intro 12896
intro 12897
mp 12842 6562 12898
intro 12899
dne 12900
subst 777 17 9767 12901 9434
= 12894 10640
imp 6950 1824
imp 12904 89
imp 12905 89
imp 1493 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12848 1789
imp 12915 89
imp 12916 89
imp 1493 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 12859 1017
imp 12925 12926
imp 1974 7230
all 12928
all 12929
imp 12930 2714
imp 12931 89
imp 12932 89
imp 1493 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12930 7711
imp 12942 89
imp 12943 89
imp 1493 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 119
imp 12941 12953
all 12954
spec 12955 5 6562
spec 12927 1 12956
= 127 1498
imp 12958 89
imp 12914 12959
mp 12914 6562 6562
intro 12961
intro 12962
mp 12960 6562 12963
intro 12964
dne 12965
mp 12914 12957 12966
mp 6974 6562 6562
intro 12968
intro 12969
mp 12842 6562 12970
intro 12971
dne 12972
mp 6974 12967 12973
refl 1498
law 12975
subst 12903 5 1 12974 12976
subst 12895 9767 17 12902 12977
mp 12958 6562 6562
intro 12979
intro 12980
mp 12960 6562 12981
intro 12982
dne 12983
subst 9495 1498 17 12978 12984
mp 12893 6562 12985
intro 12986
gen 12987
mp 12845 12892 12988
intro 12989
dne 12990
mp 37 6562 12991
intro 12992
gen 12993
mp 12809 12839 12994
intro 12995
dne 12996
intro 12997
intro 12998
gen 12999
gen 13000
intro 13001
gen 13002
mp 12777 12803 13003
gen 13004
mp 6048 12747 13005
intro 13006
imp 12809 89
= 127 9767
imp 13009 89
imp 6974 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
* 593 17
s 13016
= 7 13017
imp 13018 89
all 13019
imp 13020 89
* 1 13017
+ 13022 5
= 127 13023
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
imp 13021 13028
imp 13029 89
imp 13030 89
all 13031
= 394 348
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 337 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
all 13042
spec 365 5 6562
spec 13043 1 13044
spec 363 127 13045
= 142 10640
imp 13047 89
imp 12859 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
spec 13051 1 6562
= 142 1486
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 1484 13059
imp 13060 89
= 542 348
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
imp 337 13066
imp 13067 89
= 542 1665
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
imp 1664 13073
imp 13074 89
imp 13068 13075
imp 1839 13076
all 13077
all 13078
= 184 1844
imp 13080 89
all 13081
imp 13082 89
+ 1849 17
= 142 13084
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
imp 13083 13089
imp 13090 89
imp 13091 89
imp 13079 13092
imp 13093 89
imp 13094 89
imp 13061 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
spec 6972 17 6562
= 1216 9392
imp 13102 89
all 13103
imp 13104 89
* 1 9392
+ 13106 51
= 127 13107
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
imp 13105 13112
imp 13113 89
* 1501 142
s 13115
= 5992 13116
imp 13117 89
all 13118
imp 13119 89
* 1 13116
+ 13121 5990
= 394 13122
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
imp 13120 13127
imp 13128 89
imp 1564 13129
imp 1657 13130
all 13131
all 13132
imp 13133 13031
imp 13134 89
imp 13135 89
imp 13114 13136
imp 13137 89
spec 13098 5 6562
mp 13114 6562 6562
= 695 1773
imp 13141 89
all 13142
imp 13143 89
= 7 414
imp 13145 89
all 13146
imp 13147 89
* 1 414
+ 13149 5
= 542 13150
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 13148 13155
imp 13156 89
* 1341 394
s 13158
= 1660 13159
imp 13160 89
all 13161
imp 13162 89
* 1 13159
+ 13164 1658
= 542 13165
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
imp 13163 13170
imp 13171 89
imp 13157 13172
imp 13144 13173
* 1501 542
s 13175
= 6308 13176
imp 13177 89
all 13178
imp 13179 89
* 1 13176
+ 13181 6306
= 549 13182
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 13180 13187
imp 13188 89
imp 558 13189
imp 12588 13190
all 13191
spec 13192 5 6562
spec 13174 1 13193
= 7209 1808
imp 13195 89
all 13196
imp 13197 89
= 7673 5
imp 13199 89
all 13200
imp 13201 89
= 695 5
imp 13203 89
all 13204
imp 13205 89
imp 13202 13206
imp 7350 13207
= 592 5
imp 13209 89
all 13210
imp 13211 89
imp 123 13212
imp 6468 13213
all 13214
spec 140 6 6562
spec 13215 542 13216
spec 13208 1606 13217
mp 1657 13218 6562
spec 117 542 6562
mp 13198 13219 13220
mp 6052 13194 13221
mp 1564 13222 6562
intro 13223
intro 13224
gen 13225
gen 13226
mp 13133 6562 13227
mp 13030 13228 6562
intro 13229
mp 13135 13140 13230
intro 13231
mp 13138 13139 13232
intro 13233
mp 13100 13101 13234
intro 13235
mp 6974 6562 13236
* 2552 17
s 13238
= 3047 13239
imp 13240 89
all 13241
imp 13242 89
* 1 13239
+ 13244 3045
= 127 13245
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 13243 13250
imp 13251 89
= 592 13239
imp 13253 89
all 13254
imp 13255 89
+ 13244 142
= 127 13257
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
imp 13256 13262
imp 13263 89
* 4124 127
s 13265
= 1772 13266
imp 13267 89
all 13268
imp 13269 89
* 1 13266
+ 13271 394
= 142 13272
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
imp 13270 13277
imp 13278 89
= 7 13266
imp 13280 89
all 13281
imp 13282 89
+ 13271 5
= 142 13284
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
imp 13283 13289
imp 13290 89
imp 13291 9495
imp 13279 13292
* 12592 142
s 13294
= 184 13295
imp 13296 89
all 13297
imp 13298 89
* 1 13295
+ 13300 17
= 394 13301
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
imp 13299 13306
imp 13307 89
= 7 13295
imp 13309 89
all 13310
imp 13311 89
+ 13300 5
= 394 13313
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
imp 13312 13318
imp 13319 89
imp 13320 119
imp 13308 13321
all 13322
= 184 414
imp 13324 89
all 13325
imp 13326 89
+ 13149 17
= 542 13328
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 13327 13333
imp 13334 89
imp 13157 119
imp 13335 13336
all 13337
all 13338
= 549 492
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 490 13344
imp 13345 89
= 549 647
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
imp 646 13351
imp 13352 89
imp 13353 119
imp 13346 13354
all 13355
all 13356
all 13357
spec 660 17 6562
spec 13358 5 13359
spec 13339 591 13360
spec 13323 127 13361
spec 13293 9767 13362
mp 13264 13363 6562
= 1772 593
imp 13365 89
all 13366
imp 13367 89
= 3088 1606
imp 13369 89
all 13370
imp 13371 89
* 1606 127
s 13373
= 7 13374
imp 13375 89
all 13376
imp 13377 89
* 1 13374
+ 13379 5
= 142 13380
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 13378 13385
imp 13386 89
= 1577 13266
imp 13388 89
all 13389
imp 13390 89
+ 13271 1575
= 142 13392
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
imp 13391 13397
imp 13398 89
imp 13387 13399
imp 13372 13400
imp 6052 13130
all 13402
spec 13403 142 6562
spec 13401 1 13404
spec 107 591 6562
mp 13368 13405 13406
mp 13030 13407 6562
mp 13252 13364 13408
mp 13009 13237 13409
intro 13410
mp 13012 13054 13411
intro 13412
mp 13053 6562 13413
intro 13414
gen 13415
mp 13032 13046 13416
intro 13417
dne 13418
intro 13419
mp 2286 6562 6562
intro 13421
intro 13422
mp 5979 6562 13423
intro 13424
dne 13425
mp 2286 13420 13426
intro 13427
mp 1613 6562 6562
intro 13429
intro 13430
mp 5979 6562 13431
intro 13432
dne 13433
mp 1613 13428 13434
intro 13435
mp 5980 6562 6562
intro 13437
intro 13438
mp 5982 6562 13439
intro 13440
dne 13441
mp 5980 13436 13442
intro 13443
mp 1493 6562 6562
intro 13445
intro 13446
mp 5982 6562 13447
intro 13448
dne 13449
mp 1493 13444 13450
intro 13451
mp 5983 13452 6562
mp 13015 6562 13453
intro 13454
gen 13455
mp 5985 6562 13456
intro 13457
dne 13458
mp 13008 6562 13459
intro 13460
gen 13461
mp 5988 6562 13462
intro 13463
dne 13464
intro 13465
gen 13466
gen 13467
gen 13468
mp 6031 13007 13469
intro 13470
= 4677 10139
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
spec 56 1 6562
imp 4623 2166
imp 3317 2226
imp 13481 89
imp 13482 89
imp 4629 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 4628 13497
imp 13498 89
imp 13480 13499
imp 13500 89
+ 4212 0
s 13502
+ 13503 1
+ 5862 0
= 13504 13505
imp 13506 89
all 13507
imp 13508 89
imp 13509 796
+ 13505 1
= 13511 13502
imp 13512 89
all 13513
imp 13514 89
+ 5873 0
+ 13516 127
+ 4900 0
= 13517 13518
+ 3743 0
= 184 13520
imp 13521 89
all 13522
imp 13523 89
imp 13524 1768
all 13525
all 13526
+ 4919 0
s 13528
* 13529 5
s 13530
= 1772 13531
imp 13532 89
all 13533
imp 13534 89
* 1 13531
+ 13536 394
= 17 13537
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
imp 13535 13542
imp 13543 89
imp 13544 89
imp 13527 13545
imp 13546 89
imp 13547 89
imp 1493 13548
imp 13549 89
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
+ 3167 0
= 184 13557
imp 13558 89
all 13559
imp 13560 89
imp 13561 1768
all 13562
all 13563
+ 5918 0
s 13565
* 13566 5
s 13567
= 592 13568
imp 13569 89
all 13570
imp 13571 89
* 1 13568
+ 13573 142
= 17 13574
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
imp 13572 13579
imp 13580 89
imp 13581 89
imp 13564 13582
imp 13583 89
imp 13584 89
imp 1493 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
imp 13593 2453
imp 13594 89
imp 13595 89
imp 13556 13596
imp 13597 89
imp 13598 89
imp 13519 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
imp 13515 13613
imp 13614 89
imp 13510 13615
imp 13616 89
+ 4700 0
s 13618
+ 13619 1
* 542 142
+ 13621 0
= 13620 13622
imp 13623 89
all 13624
imp 13625 89
imp 13626 776
+ 13622 1
= 13628 13618
imp 13629 89
all 13630
imp 13631 89
+ 11670 0
+ 13633 127
+ 4232 0
= 13634 13635
+ 4721 0
= 184 13637
imp 13638 89
all 13639
imp 13640 89
imp 13641 1768
all 13642
all 13643
+ 4278 0
s 13645
* 13646 5
s 13647
= 1772 13648
imp 13649 89
all 13650
imp 13651 89
* 1 13648
+ 13653 394
= 17 13654
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
imp 13652 13659
imp 13660 89
imp 13661 89
imp 13644 13662
imp 13663 89
imp 13664 89
imp 1493 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
* 2083 2091
+ 13674 0
= 184 13675
imp 13676 89
all 13677
imp 13678 89
imp 13679 1768
all 13680
all 13681
* 2091 1748
+ 13683 0
s 13684
* 13685 5
s 13686
= 592 13687
imp 13688 89
all 13689
imp 13690 89
* 1 13687
+ 13692 142
= 17 13693
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 13691 13698
imp 13699 89
imp 13700 89
imp 13682 13701
imp 13702 89
imp 13703 89
imp 1493 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13712 3202
imp 13713 89
imp 13714 89
imp 13673 13715
imp 13716 89
imp 13717 89
imp 13636 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 13632 13732
imp 13733 89
imp 13627 13734
imp 13735 89
+ 9391 4678
= 4677 13737
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
all 13742
imp 13743 89
imp 10137 13744
imp 13501 13745
imp 13736 13746
imp 4495 13747
imp 4495 13748
+ 4207 0
s 13750
+ 13751 1
+ 3101 0
= 13752 13753
imp 13754 89
all 13755
imp 13756 89
imp 13757 1054
+ 13753 1
= 13759 13750
imp 13760 89
all 13761
imp 13762 89
+ 3113 0
+ 13764 127
+ 5600 0
= 13765 13766
+ 4297 0
= 184 13768
imp 13769 89
all 13770
imp 13771 89
imp 13772 1768
all 13773
all 13774
s 13520
* 13776 5
s 13777
= 1772 13778
imp 13779 89
all 13780
imp 13781 89
* 1 13778
+ 13783 394
= 17 13784
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 13782 13789
imp 13790 89
imp 13791 89
imp 13775 13792
imp 13793 89
imp 13794 89
imp 1493 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
+ 3158 0
= 184 13804
imp 13805 89
all 13806
imp 13807 89
imp 13808 1768
all 13809
all 13810
s 13557
* 13812 5
s 13813
= 592 13814
imp 13815 89
all 13816
imp 13817 89
* 1 13814
+ 13819 142
= 17 13820
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
imp 13818 13825
imp 13826 89
imp 13827 89
imp 13811 13828
imp 13829 89
imp 13830 89
imp 1493 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 13839 10821
imp 13840 89
imp 13841 89
imp 13803 13842
imp 13843 89
imp 13844 89
imp 13767 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13763 13859
imp 13860 89
imp 13758 13861
imp 13862 89
+ 394 3366
= 13864 3369
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
all 13869
imp 13870 89
imp 6279 13871
imp 4653 13872
imp 13863 13873
imp 3964 13874
imp 3964 13875
all 13876
= 246 720
imp 13878 89
all 13879
imp 13880 89
s 13518
+ 13882 1
= 13883 13516
imp 13884 89
all 13885
imp 13886 89
imp 13887 776
+ 13516 1
= 13889 13518
imp 13890 89
all 13891
imp 13892 89
+ 13565 127
= 13894 13528
+ 3763 0
= 184 13896
imp 13897 89
all 13898
imp 13899 89
imp 13900 1768
all 13901
all 13902
s 13637
* 13904 5
s 13905
= 1772 13906
imp 13907 89
all 13908
imp 13909 89
* 1 13906
+ 13911 394
= 17 13912
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
imp 13910 13917
imp 13918 89
imp 13919 89
imp 13903 13920
imp 13921 89
imp 13922 89
imp 1493 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
* 3759 2083
+ 13932 0
= 184 13933
imp 13934 89
all 13935
imp 13936 89
imp 13937 1768
all 13938
all 13939
s 13675
* 13941 5
s 13942
= 592 13943
imp 13944 89
all 13945
imp 13946 89
* 1 13943
+ 13948 142
= 17 13949
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
imp 13947 13954
imp 13955 89
imp 13956 89
imp 13940 13957
imp 13958 89
imp 13959 89
imp 1493 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 13968 3202
imp 13969 89
imp 13970 89
imp 13931 13971
imp 13972 89
imp 13973 89
imp 13895 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 13893 13988
imp 13989 89
imp 13888 13990
imp 13991 89
imp 10237 5062
imp 4653 13993
imp 13992 13994
imp 13881 13995
imp 13881 13996
all 13997
all 13998
= 246 1540
imp 14000 89
all 14001
imp 14002 89
= 592 1540
imp 14004 89
all 14005
imp 14006 89
s 13635
+ 14008 1
+ 11670 142
= 14009 14010
imp 14011 89
all 14012
imp 14013 89
imp 14014 776
+ 14010 1
= 14016 13635
imp 14017 89
all 14018
imp 14019 89
+ 13683 549
+ 14021 127
= 14022 13645
* 4309 3759
+ 14024 0
= 184 14025
imp 14026 89
all 14027
imp 14028 89
imp 14029 1768
all 14030
all 14031
s 13768
* 14033 5
s 14034
= 1772 14035
imp 14036 89
all 14037
imp 14038 89
* 1 14035
+ 14040 394
= 17 14041
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 14039 14046
imp 14047 89
imp 14048 89
imp 14032 14049
imp 14050 89
imp 14051 89
imp 1493 14052
imp 14053 89
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
all 14058
imp 14059 89
* 4309 2046
+ 14061 2091
= 184 14062
imp 14063 89
all 14064
imp 14065 89
imp 14066 1768
all 14067
all 14068
+ 3158 1748
s 14070
* 14071 5
s 14072
= 592 14073
imp 14074 89
all 14075
imp 14076 89
* 1 14073
+ 14078 142
= 17 14079
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
imp 14077 14084
imp 14085 89
imp 14086 89
imp 14069 14087
imp 14088 89
imp 14089 89
imp 1493 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
imp 14098 3202
imp 14099 89
imp 14100 89
imp 14060 14101
imp 14102 89
imp 14103 89
imp 14023 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
imp 14020 14118
imp 14119 89
imp 14015 14120
imp 14121 89
imp 12023 206
imp 12054 2527
imp 14124 89
imp 14125 89
imp 7040 14126
imp 14127 89
imp 14128 89
imp 12030 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
imp 12028 14143
imp 14144 89
imp 14123 14145
imp 14146 89
+ 378 7854
= 7991 14148
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
imp 14147 14155
imp 5131 14156
imp 14122 14157
imp 14007 14158
imp 14003 14159
all 14160
all 14161
all 14162
= 246 1748
imp 14164 89
all 14165
imp 14166 89
= 592 1748
imp 14168 89
all 14169
imp 14170 89
s 13766
+ 14172 1
* 1748 394
+ 14174 142
= 14173 14175
imp 14176 89
all 14177
imp 14178 89
imp 14179 776
+ 14175 1
= 14181 13766
imp 14182 89
all 14183
imp 14184 89
* 2054 720
+ 14186 549
+ 14187 127
= 14188 13520
+ 4310 0
= 184 14190
imp 14191 89
all 14192
imp 14193 89
imp 14194 1768
all 14195
all 14196
s 13896
* 14198 5
s 14199
= 1772 14200
imp 14201 89
all 14202
imp 14203 89
* 1 14200
+ 14205 394
= 17 14206
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 14204 14211
imp 14212 89
imp 14213 89
imp 14197 14214
imp 14215 89
imp 14216 89
imp 1493 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
* 3778 2054
+ 14226 2091
= 184 14227
imp 14228 89
all 14229
imp 14230 89
imp 14231 1768
all 14232
all 14233
* 3759 1970
+ 14235 1748
s 14236
* 14237 5
s 14238
= 592 14239
imp 14240 89
all 14241
imp 14242 89
* 1 14239
+ 14244 142
= 17 14245
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 14243 14250
imp 14251 89
imp 14252 89
imp 14234 14253
imp 14254 89
imp 14255 89
imp 1493 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 14264 3202
imp 14265 89
imp 14266 89
imp 14225 14267
imp 14268 89
imp 14269 89
imp 14189 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 14185 14284
imp 14285 89
imp 14180 14286
imp 14287 89
= 6683 394
imp 14289 89
all 14290
imp 14291 89
imp 14292 206
= 3287 1540
imp 14294 89
all 14295
imp 14296 89
= 3292 2091
imp 7171 3344
imp 14299 89
imp 14300 89
imp 14298 14301
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 14297 14315
imp 14316 89
imp 14293 14317
imp 14318 89
= 8019 4223
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
all 14324
imp 14325 89
imp 14319 14326
imp 5131 14327
imp 14288 14328
imp 14171 14329
imp 14167 14330
all 14331
all 14332
all 14333
all 14334
= 3088 1970
imp 14336 89
all 14337
imp 14338 89
= 592 1970
imp 14340 89
all 14341
imp 14342 89
+ 4919 542
s 14344
+ 14345 1
* 1970 394
+ 14347 142
= 14346 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 776
+ 14348 1
= 14354 14344
imp 14355 89
all 14356
imp 14357 89
* 2083 720
+ 14359 549
+ 14360 127
+ 4721 1540
= 14361 14362
+ 3779 2083
= 184 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 1768
all 14369
all 14370
+ 14024 2091
s 14372
* 14373 5
s 14374
= 1772 14375
imp 14376 89
all 14377
imp 14378 89
* 1 14375
+ 14380 394
= 17 14381
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 14379 14386
imp 14387 89
imp 14388 89
imp 14371 14389
imp 14390 89
imp 14391 89
imp 1493 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
* 3777 2054
+ 14401 2091
= 184 14402
imp 14403 89
all 14404
imp 14405 89
imp 14406 1768
all 14407
all 14408
* 4309 1970
+ 14410 1748
s 14411
* 14412 5
s 14413
= 592 14414
imp 14415 89
all 14416
imp 14417 89
* 1 14414
+ 14419 142
= 17 14420
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 14418 14425
imp 14426 89
imp 14427 89
imp 14409 14428
imp 14429 89
imp 14430 89
imp 1493 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14439 3202
imp 14440 89
imp 14441 89
imp 14400 14442
imp 14443 89
imp 14444 89
imp 14363 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 14358 14459
imp 14460 89
imp 14353 14461
imp 14462 89
= 5428 394
imp 14464 89
all 14465
imp 14466 89
imp 14467 206
= 3287 1748
imp 14469 89
all 14470
imp 14471 89
= 3292 2054
imp 5547 3344
imp 14474 89
imp 14475 89
imp 14473 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 14472 14490
imp 14491 89
imp 14468 14492
imp 14493 89
+ 142 8711
+ 378 8713
= 14495 14496
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
imp 14494 14503
imp 3281 14504
imp 14463 14505
imp 14343 14506
imp 14339 14507
all 14508
all 14509
all 14510
all 14511
all 14512
* 2091 549
+ 14514 542
s 14515
+ 14516 1
= 14517 4283
imp 14518 89
all 14519
imp 14520 89
imp 14521 776
= 4289 14515
imp 14523 89
all 14524
imp 14525 89
* 2046 1748
+ 14527 1540
= 4296 14528
* 3767 2046
+ 14530 2083
= 184 14531
imp 14532 89
all 14533
imp 14534 89
imp 14535 1768
all 14536
all 14537
s 14227
* 14539 5
s 14540
= 1772 14541
imp 14542 89
all 14543
imp 14544 89
* 1 14541
+ 14546 394
= 17 14547
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
imp 14545 14552
imp 14553 89
imp 14554 89
imp 14538 14555
imp 14556 89
imp 14557 89
imp 1493 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 14566 4381
imp 14567 89
imp 14568 89
imp 14529 14569
imp 14570 89
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
all 14581
imp 14582 89
imp 14526 14583
imp 14584 89
imp 14522 14585
imp 14586 89
imp 5051 4480
imp 3281 14588
imp 14587 14589
imp 4277 14590
imp 4273 14591
all 14592
all 14593
all 14594
all 14595
all 14596
all 14597
spec 5856 142 6562
mp 3623 14599 6562
spec 14598 127 14600
spec 14513 0 14601
spec 14335 17 14602
spec 14163 0 14603
spec 13999 5 14604
spec 13877 51 14605
spec 13749 1 14606
spec 5858 142 6562
mp 3623 14608 6562
mp 3285 14607 14609
mp 3285 14610 14609
= 13620 5
imp 14612 89
all 14613
imp 14614 89
imp 14615 776
= 8 13618
imp 14617 89
all 14618
imp 14619 89
= 1746 13635
imp 13673 9178
imp 14622 89
imp 14623 89
imp 14621 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14620 14638
imp 14639 89
imp 14616 14640
imp 14641 89
+ 161 0
= 5862 1
= 1 13505
= 13505 1
+ 1142 0
add0 1142
law 14648
+ 1 0
= 13505 14650
= 874 9767
spec 66 142 6562
spec 14652 17 14653
refl 14643
law 14655
subst 14651 161 1142 14654 14656
subst 14646 14647 1142 14649 14657
subst 14645 14643 1142 14658 14656
subst 14644 1142 14643 14659 14654
= 7 13621
imp 14661 89
all 14662
imp 14663 89
imp 14664 776
+ 13621 1
= 14666 5
imp 14667 89
all 14668
imp 14669 89
+ 11670 127
= 14671 142
= 184 13674
imp 14673 89
all 14674
imp 14675 89
imp 14676 1768
all 14677
all 14678
s 13683
* 14680 5
s 14681
= 592 14682
imp 14683 89
all 14684
imp 14685 89
* 1 14682
+ 14687 142
= 17 14688
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
imp 14686 14693
imp 14694 89
imp 14695 89
imp 14679 14696
imp 14697 89
imp 14698 89
imp 1493 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
imp 14707 3202
imp 14708 89
imp 14709 89
imp 2193 14710
imp 14711 89
imp 14712 89
imp 14672 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 14670 14727
imp 14728 89
imp 14665 14729
imp 14730 89
+ 1001 0
= 4212 1
= 1 13502
= 13502 1
+ 9337 0
add0 9337
law 14737
= 13502 14650
spec 14652 127 14653
refl 14732
law 14741
subst 14739 1001 9337 14740 14742
subst 14735 14736 9337 14738 14743
subst 14734 14732 9337 14744 14742
subst 14733 9337 14732 14745 14740
subst 14731 1001 14732 14746 6562
subst 14642 161 14643 14660 14747
mp 13617 14611 14748
spec 2247 0 6562
mp 13501 14749 14750
mp 2774 14751 6562
subst 13478 55 1 13479 14752
intro 14753
intro 14754
intro 14755
gen 14756
gen 14757
gen 14758
gen 14759
gen 14760
mp 5978 13471 14761
intro 14762
spec 7305 1 7310
mp 7303 14764 9246
mp 1242 6562 6562
intro 14766
intro 14767
mp 1248 6562 14768
intro 14769
dne 14770
mp 1242 14765 14771
intro 14772
gen 14773
mp 5859 14763 14774
intro 14775
* 720 1808
+ 14777 542
s 14778
+ 14779 1
= 14780 4905
imp 14781 89
all 14782
imp 14783 89
imp 14784 776
= 4911 14778
imp 14786 89
all 14787
imp 14788 89
* 1970 2420
+ 14790 1540
= 4918 14791
* 3759 7144
+ 14793 2083
= 184 14794
imp 14795 89
all 14796
imp 14797 89
imp 14798 1768
all 14799
all 14800
+ 4518 2091
s 14802
* 14803 5
s 14804
= 1772 14805
imp 14806 89
all 14807
imp 14808 89
* 1 14805
+ 14810 394
= 17 14811
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
imp 14809 14816
imp 14817 89
imp 14818 89
imp 14801 14819
imp 14820 89
imp 14821 89
imp 1493 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 14830 4999
imp 14831 89
imp 14832 89
imp 14792 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
imp 14789 14847
imp 14848 89
imp 14785 14849
imp 14850 89
+ 12592 1
= 14852 394
imp 14853 89
all 14854
imp 14855 89
imp 14856 206
= 3287 1808
imp 14858 89
all 14859
imp 14860 89
= 3292 2420
= 184 7144
imp 14863 89
all 14864
imp 14865 89
imp 14866 1768
all 14867
all 14868
s 2055
* 14870 5
s 14871
= 1772 14872
imp 14873 89
all 14874
imp 14875 89
* 1 14872
+ 14877 394
= 17 14878
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
imp 14876 14883
imp 14884 89
imp 14885 89
imp 14869 14886
imp 14887 89
imp 14888 89
imp 1493 14889
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 14897 3344
imp 14898 89
imp 14899 89
imp 14862 14900
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
imp 14861 14914
imp 14915 89
imp 14857 14916
imp 14917 89
imp 14918 5062
imp 3281 14919
imp 14851 14920
imp 4899 14921
imp 4895 14922
all 14923
all 14924
all 14925
all 14926
all 14927
all 14928
imp 5073 14929
all 14930
ind 5073
= 2032 720
imp 14933 89
all 14934
imp 14935 89
= 1772 720
imp 14937 89
all 14938
imp 14939 89
* 720 0
+ 14941 549
s 14942
+ 14943 1
+ 5873 394
= 14944 14945
imp 14946 89
all 14947
imp 14948 89
imp 14949 1054
+ 14945 1
= 14951 14942
imp 14952 89
all 14953
imp 14954 89
+ 5918 720
+ 14956 127
* 1970 0
+ 14958 1748
= 14957 14959
* 3759 0
+ 14961 2046
= 184 14962
imp 14963 89
all 14964
imp 14965 89
imp 14966 1768
all 14967
all 14968
+ 4759 2054
s 14970
* 14971 5
s 14972
= 1772 14973
imp 14974 89
all 14975
imp 14976 89
* 1 14973
+ 14978 394
= 17 14979
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
imp 14977 14984
imp 14985 89
imp 14986 89
imp 14969 14987
imp 14988 89
imp 14989 89
imp 1493 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
+ 13932 2054
= 184 14999
imp 15000 89
all 15001
imp 15002 89
imp 15003 1768
all 15004
all 15005
+ 13674 1970
s 15007
* 15008 5
s 15009
= 592 15010
imp 15011 89
all 15012
imp 15013 89
* 1 15010
+ 15015 142
= 17 15016
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 15014 15021
imp 15022 89
imp 15023 89
imp 15006 15024
imp 15025 89
imp 15026 89
imp 1493 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
imp 15035 10821
imp 15036 89
imp 15037 89
imp 14998 15038
imp 15039 89
imp 15040 89
imp 14960 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 14955 15055
imp 15056 89
imp 14950 15057
imp 15058 89
imp 5024 776
imp 2082 10164
imp 15061 89
imp 15062 89
imp 5030 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 5029 15077
imp 15078 89
imp 15060 15079
imp 15080 89
imp 4495 206
= 2039 0
imp 15083 89
all 15084
imp 15085 89
= 2044 0
imp 3317 10216
imp 15088 89
imp 15089 89
imp 15087 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15086 15104
imp 15105 89
imp 15082 15106
imp 15107 89
+ 394 5052
+ 161 5054
= 15109 15110
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
imp 15108 15117
imp 15081 15118
imp 15059 15119
imp 14940 15120
imp 14936 15121
= 6641 1540
imp 15123 89
all 15124
imp 15125 89
= 3088 1540
imp 15127 89
all 15128
imp 15129 89
+ 4716 720
s 15131
+ 15132 1
+ 11670 542
= 15133 15134
imp 15135 89
all 15136
imp 15137 89
imp 15138 2037
+ 15134 1
= 15140 15131
imp 15141 89
all 15142
imp 15143 89
+ 13683 1540
+ 15145 127
+ 4768 1970
= 15146 15147
* 4309 0
+ 15149 3759
= 184 15150
imp 15151 89
all 15152
imp 15153 89
imp 15154 1768
all 15155
all 15156
s 3120
* 15158 5
s 15159
= 1772 15160
imp 15161 89
all 15162
imp 15163 89
* 1 15160
+ 15165 394
= 17 15166
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
imp 15164 15171
imp 15172 89
imp 15173 89
imp 15157 15174
imp 15175 89
imp 15176 89
imp 1493 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 15182 89
all 15183
imp 15184 89
+ 14061 2083
= 184 15186
imp 15187 89
all 15188
imp 15189 89
imp 15190 1768
all 15191
all 15192
s 3159
* 15194 5
s 15195
= 592 15196
imp 15197 89
all 15198
imp 15199 89
* 1 15196
+ 15201 142
= 17 15202
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 15200 15207
imp 15208 89
imp 15209 89
imp 15193 15210
imp 15211 89
imp 15212 89
imp 1493 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 15221 2125
imp 15222 89
imp 15223 89
imp 15185 15224
imp 15225 89
imp 15226 89
imp 15148 15227
imp 15228 89
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15144 15241
imp 15242 89
imp 15139 15243
imp 15244 89
= 6641 542
imp 15246 89
all 15247
imp 15248 89
imp 15249 796
= 2039 720
imp 15251 89
all 15252
imp 15253 89
= 2044 1970
imp 7040 10191
imp 15256 89
imp 15257 89
imp 15255 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
imp 15254 15272
imp 15273 89
imp 15250 15274
imp 15275 89
imp 3964 206
= 7209 0
imp 15278 89
all 15279
imp 15280 89
= 12029 0
imp 3317 14126
imp 15283 89
imp 15284 89
imp 15282 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 15281 15299
imp 15300 89
imp 15277 15301
imp 15302 89
+ 542 7990
= 15304 14148
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 15303 15311
imp 15276 15312
imp 15245 15313
imp 15130 15314
imp 15126 15315
all 15316
= 6683 1748
imp 15318 89
all 15319
imp 15320 89
= 2032 1748
imp 15322 89
all 15323
imp 15324 89
s 3117
+ 15326 1
= 15327 3114
imp 15328 89
all 15329
imp 15330 89
imp 15331 776
+ 3114 1
= 15333 3117
imp 15334 89
all 15335
imp 15336 89
+ 3168 127
= 15338 3129
* 3778 0
+ 15340 4309
= 184 15341
imp 15342 89
all 15343
imp 15344 89
imp 15345 1768
all 15346
all 15347
s 14962
* 15349 5
s 15350
= 1772 15351
imp 15352 89
all 15353
imp 15354 89
* 1 15351
+ 15356 394
= 17 15357
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
imp 15355 15362
imp 15363 89
imp 15364 89
imp 15348 15365
imp 15366 89
imp 15367 89
imp 1493 15368
imp 15369 89
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
* 3778 3759
+ 15377 2046
= 184 15378
imp 15379 89
all 15380
imp 15381 89
imp 15382 1768
all 15383
all 15384
s 14999
* 15386 5
s 15387
= 592 15388
imp 15389 89
all 15390
imp 15391 89
* 1 15388
+ 15393 142
= 17 15394
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
imp 15392 15399
imp 15400 89
imp 15401 89
imp 15385 15402
imp 15403 89
imp 15404 89
imp 1493 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
imp 15413 3202
imp 15414 89
imp 15415 89
imp 15376 15416
imp 15417 89
imp 15418 89
imp 15339 15419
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
imp 15430 89
all 15431
imp 15432 89
imp 15337 15433
imp 15434 89
imp 15332 15435
imp 15436 89
= 6683 549
imp 15438 89
all 15439
imp 15440 89
imp 15441 796
= 7209 1540
imp 15443 89
all 15444
imp 15445 89
= 12029 2091
imp 12054 2453
imp 15448 89
imp 15449 89
imp 7171 15450
imp 15451 89
imp 15452 89
imp 15447 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 15446 15467
imp 15468 89
imp 15442 15469
imp 15470 89
imp 13881 206
= 7673 0
imp 15473 89
all 15474
imp 15475 89
= 12113 0
imp 3317 12141
imp 15478 89
imp 15479 89
imp 15477 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 15476 15494
imp 15495 89
imp 15472 15496
imp 15497 89
imp 15498 14326
imp 15471 15499
imp 15437 15500
imp 15325 15501
imp 15321 15502
all 15503
all 15504
= 5428 1970
imp 15506 89
all 15507
imp 15508 89
s 14959
+ 15510 1
+ 5918 142
= 15511 15512
imp 15513 89
all 15514
imp 15515 89
imp 15516 776
+ 15512 1
= 15518 14959
imp 15519 89
all 15520
imp 15521 89
+ 13674 549
+ 15523 127
= 15524 14970
* 3777 0
+ 15526 3778
= 184 15527
imp 15528 89
all 15529
imp 15530 89
imp 15531 1768
all 15532
all 15533
s 15150
* 15535 5
s 15536
= 1772 15537
imp 15538 89
all 15539
imp 15540 89
* 1 15537
+ 15542 394
= 17 15543
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
imp 15541 15548
imp 15549 89
imp 15550 89
imp 15534 15551
imp 15552 89
imp 15553 89
imp 1493 15554
imp 15555 89
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
* 3777 4309
+ 15563 2091
= 184 15564
imp 15565 89
all 15566
imp 15567 89
imp 15568 1768
all 15569
all 15570
+ 14061 1748
s 15572
* 15573 5
s 15574
= 592 15575
imp 15576 89
all 15577
imp 15578 89
* 1 15575
+ 15580 142
= 17 15581
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
imp 15579 15586
imp 15587 89
imp 15588 89
imp 15571 15589
imp 15590 89
imp 15591 89
imp 1493 15592
imp 15593 89
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
all 15598
imp 15599 89
imp 15600 3202
imp 15601 89
imp 15602 89
imp 15562 15603
imp 15604 89
imp 15605 89
imp 15525 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
all 15618
imp 15619 89
imp 15522 15620
imp 15621 89
imp 15517 15622
imp 15623 89
imp 14003 206
= 7745 0
imp 15626 89
all 15627
imp 15628 89
= 12224 0
imp 3317 12252
imp 15631 89
imp 15632 89
imp 15630 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
imp 15629 15647
imp 15648 89
imp 15625 15649
imp 15650 89
imp 15651 14503
imp 5568 15652
imp 15624 15653
imp 14343 15654
imp 15509 15655
all 15656
all 15657
all 15658
= 4403 2091
imp 15660 89
all 15661
imp 15662 89
s 15147
+ 15664 1
= 15665 4283
imp 15666 89
all 15667
imp 15668 89
imp 15669 776
= 4289 15147
imp 15671 89
all 15672
imp 15673 89
= 4296 3120
* 3767 0
+ 15676 3777
= 184 15677
imp 15678 89
all 15679
imp 15680 89
imp 15681 1768
all 15682
all 15683
s 15341
* 15685 5
s 15686
= 1772 15687
imp 15688 89
all 15689
imp 15690 89
* 1 15687
+ 15692 394
= 17 15693
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
imp 15691 15698
imp 15699 89
imp 15700 89
imp 15684 15701
imp 15702 89
imp 15703 89
imp 1493 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 15712 4381
imp 15713 89
imp 15714 89
imp 15675 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
imp 15674 15729
imp 15730 89
imp 15670 15731
imp 15732 89
imp 3365 4480
imp 5250 15734
imp 15733 15735
imp 4277 15736
imp 15663 15737
all 15738
all 15739
all 15740
all 15741
+ 3128 542
s 15743
+ 15744 1
= 15745 3748
imp 15746 89
all 15747
imp 15748 89
imp 15749 776
= 3754 15743
imp 15751 89
all 15752
imp 15753 89
+ 14961 1540
= 3762 15755
* 3766 0
+ 15757 2083
= 184 15758
imp 15759 89
all 15760
imp 15761 89
imp 15762 1768
all 15763
all 15764
+ 15526 2091
s 15766
* 15767 5
s 15768
= 1772 15769
imp 15770 89
all 15771
imp 15772 89
* 1 15769
+ 15774 394
= 17 15775
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
imp 15773 15780
imp 15781 89
imp 15782 89
imp 15765 15783
imp 15784 89
imp 15785 89
imp 1493 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
imp 15794 3850
imp 15795 89
imp 15796 89
imp 15756 15797
imp 15798 89
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
imp 15754 15811
imp 15812 89
imp 15750 15813
imp 15814 89
imp 3365 3949
imp 3281 15816
imp 15815 15817
imp 3742 15818
imp 3738 15819
all 15820
all 15821
all 15822
all 15823
all 15824
spec 3387 542 6562
spec 15825 394 15826
spec 15742 142 15827
spec 15659 127 15828
spec 15505 17 15829
spec 15317 5 15830
spec 15122 1 15831
mp 3092 15832 6562
mp 3096 15833 6562
mp 3226 15834 6562
mp 3281 15835 6562
mp 3365 15836 6562
intro 15837
intro 15838
intro 15839
intro 15840
intro 15841
gen 15842
gen 15843
gen 15844
gen 15845
gen 15846
gen 15847
mp 3387 14932 15848
+ 14777 1606
s 15850
+ 15851 1
= 15852 4905
imp 15853 89
all 15854
imp 15855 89
imp 15856 776
= 4911 15850
imp 15858 89
all 15859
imp 15860 89
+ 14790 1978
= 4918 15862
+ 14793 3989
= 184 15864
imp 15865 89
all 15866
imp 15867 89
imp 15868 1768
all 15869
all 15870
+ 4518 2092
s 15872
* 15873 5
s 15874
= 1772 15875
imp 15876 89
all 15877
imp 15878 89
* 1 15875
+ 15880 394
= 17 15881
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 15879 15886
imp 15887 89
imp 15888 89
imp 15871 15889
imp 15890 89
imp 15891 89
imp 1493 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
imp 15900 4999
imp 15901 89
imp 15902 89
imp 15863 15903
imp 15904 89
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 15861 15917
imp 15918 89
imp 15857 15919
imp 15920 89
imp 5840 14919
imp 15921 15922
imp 4899 15923
imp 5263 15924
all 15925
all 15926
all 15927
all 15928
all 15929
imp 14928 15930
all 15931
ind 14928
s 15134
+ 15934 1
* 1540 394
+ 15936 142
= 15935 15937
imp 15938 89
all 15939
imp 15940 89
imp 15941 776
+ 15937 1
= 15943 15134
imp 15944 89
all 15945
imp 15946 89
* 2091 720
+ 15948 549
+ 15949 127
= 15950 15145
= 1772 15196
imp 15952 89
all 15953
imp 15954 89
+ 15201 394
= 17 15956
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
imp 15955 15961
imp 15962 89
imp 15963 89
imp 15193 15964
imp 15965 89
imp 15966 89
imp 1493 15967
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
imp 15972 89
all 15973
imp 15974 89
* 4309 2054
+ 15976 2091
= 184 15977
imp 15978 89
all 15979
imp 15980 89
imp 15981 1768
all 15982
all 15983
* 2046 1970
+ 15985 1748
s 15986
* 15987 5
s 15988
= 592 15989
imp 15990 89
all 15991
imp 15992 89
* 1 15989
+ 15994 142
= 17 15995
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 15993 16000
imp 16001 89
imp 16002 89
imp 15984 16003
imp 16004 89
imp 16005 89
imp 1493 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 16014 3202
imp 16015 89
imp 16016 89
imp 15975 16017
imp 16018 89
imp 16019 89
imp 15951 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 15947 16034
imp 16035 89
imp 15942 16036
imp 16037 89
imp 5051 14155
imp 3281 16039
imp 16038 16040
imp 14007 16041
imp 15130 16042
all 16043
all 16044
all 16045
all 16046
all 16047
all 16048
* 720 1606
+ 16050 0
s 16051
+ 16052 1
= 16053 4905
imp 16054 89
all 16055
imp 16056 89
imp 16057 776
= 4911 16051
imp 16059 89
all 16060
imp 16061 89
* 1970 1978
+ 16063 0
= 4918 16064
* 3759 3989
+ 16066 0
= 184 16067
imp 16068 89
all 16069
imp 16070 89
imp 16071 1768
all 16072
all 16073
s 4558
* 16075 5
s 16076
= 1772 16077
imp 16078 89
all 16079
imp 16080 89
* 1 16077
+ 16082 394
= 17 16083
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
imp 16081 16088
imp 16089 89
imp 16090 89
imp 16074 16091
imp 16092 89
imp 16093 89
imp 1493 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16102 4999
imp 16103 89
imp 16104 89
imp 16065 16105
imp 16106 89
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 16062 16119
imp 16120 89
imp 16058 16121
imp 16122 89
imp 4191 5062
imp 5131 16124
imp 16123 16125
imp 4899 16126
imp 13881 16127
all 16128
all 16129
all 16130
all 16131
all 16132
imp 16049 16133
imp 1227 16134
spec 5143 5 6562
spec 16135 1 16136
mp 1451 16137 6562
mp 5073 16138 6562
mp 5140 15933 16139
+ 4515 542
s 16141
+ 16142 1
= 16143 15937
imp 16144 89
all 16145
imp 16146 89
imp 16147 776
= 15943 16141
imp 16149 89
all 16150
imp 16151 89
+ 4527 1540
= 15950 16153
* 4309 5520
+ 16155 2083
= 184 16156
imp 16157 89
all 16158
imp 16159 89
imp 16160 1768
all 16161
all 16162
+ 3990 2091
s 16164
* 16165 5
s 16166
= 1772 16167
imp 16168 89
all 16169
imp 16170 89
* 1 16167
+ 16172 394
= 17 16173
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
imp 16171 16178
imp 16179 89
imp 16180 89
imp 16163 16181
imp 16182 89
imp 16183 89
imp 1493 16184
imp 16185 89
imp 16186 89
all 16187
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
imp 16192 16017
imp 16193 89
imp 16194 89
imp 16154 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
all 16207
imp 16208 89
imp 16152 16209
imp 16210 89
imp 16148 16211
imp 16212 89
+ 11727 1
= 16214 394
imp 16215 89
all 16216
imp 16217 89
imp 16218 206
= 3287 1773
imp 16220 89
all 16221
imp 16222 89
= 3292 2385
= 184 5520
imp 16225 89
all 16226
imp 16227 89
imp 16228 1768
all 16229
all 16230
s 3989
* 16232 5
s 16233
= 1772 16234
imp 16235 89
all 16236
imp 16237 89
* 1 16234
+ 16239 394
= 17 16240
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
imp 16238 16245
imp 16246 89
imp 16247 89
imp 16231 16248
imp 16249 89
imp 16250 89
imp 1493 16251
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
all 16257
imp 16258 89
imp 16259 3344
imp 16260 89
imp 16261 89
imp 16224 16262
imp 16263 89
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
imp 16223 16276
imp 16277 89
imp 16219 16278
imp 16279 89
imp 16280 14155
imp 3281 16281
imp 16213 16282
imp 14007 16283
imp 15130 16284
all 16285
all 16286
all 16287
all 16288
all 16289
= 4125 1540
imp 16291 89
all 16292
imp 16293 89
+ 4515 1606
s 16295
+ 16296 1
= 16297 15937
imp 16298 89
all 16299
imp 16300 89
imp 16301 776
= 15943 16295
imp 16303 89
all 16304
imp 16305 89
+ 4527 1978
= 15950 16307
+ 16155 3989
= 184 16309
imp 16310 89
all 16311
imp 16312 89
imp 16313 1768
all 16314
all 16315
+ 3990 2092
s 16317
* 16318 5
s 16319
= 1772 16320
imp 16321 89
all 16322
imp 16323 89
* 1 16320
+ 16325 394
= 17 16326
imp 16327 89
all 16328
imp 16329 89
imp 16330 89
imp 16324 16331
imp 16332 89
imp 16333 89
imp 16316 16334
imp 16335 89
imp 16336 89
imp 1493 16337
imp 16338 89
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
imp 16345 16017
imp 16346 89
imp 16347 89
imp 16308 16348
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
all 16357
imp 16358 89
imp 16359 89
all 16360
imp 16361 89
imp 16306 16362
imp 16363 89
imp 16302 16364
imp 16365 89
imp 5840 16281
imp 16366 16367
imp 14007 16368
imp 16294 16369
all 16370
all 16371
all 16372
all 16373
all 16374
imp 16290 16375
imp 6379 16376
= 3088 1748
imp 16378 89
all 16379
imp 16380 89
* 1748 549
+ 16382 542
s 16383
+ 16384 1
= 16385 14175
imp 16386 89
all 16387
imp 16388 89
imp 16389 776
= 14181 16383
imp 16391 89
all 16392
imp 16393 89
* 2054 1748
+ 16395 1540
= 14188 16396
* 3778 2046
+ 16398 2083
= 184 16399
imp 16400 89
all 16401
imp 16402 89
imp 16403 1768
all 16404
all 16405
s 4959
* 16407 5
s 16408
= 1772 16409
imp 16410 89
all 16411
imp 16412 89
* 1 16409
+ 16414 394
= 17 16415
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 16413 16420
imp 16421 89
imp 16422 89
imp 16406 16423
imp 16424 89
imp 16425 89
imp 1493 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 16434 14267
imp 16435 89
imp 16436 89
imp 16397 16437
imp 16438 89
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
imp 16394 16451
imp 16452 89
imp 16390 16453
imp 16454 89
imp 5051 14326
imp 3281 16456
imp 16455 16457
imp 14171 16458
imp 16381 16459
all 16460
all 16461
all 16462
all 16463
all 16464
= 4125 1748
imp 16466 89
all 16467
imp 16468 89
+ 16382 1606
s 16470
+ 16471 1
= 16472 14175
imp 16473 89
all 16474
imp 16475 89
imp 16476 776
= 14181 16470
imp 16478 89
all 16479
imp 16480 89
+ 16395 1978
= 14188 16482
+ 16398 3989
= 184 16484
imp 16485 89
all 16486
imp 16487 89
imp 16488 1768
all 16489
all 16490
s 5323
* 16492 5
s 16493
= 1772 16494
imp 16495 89
all 16496
imp 16497 89
* 1 16494
+ 16499 394
= 17 16500
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
imp 16498 16505
imp 16506 89
imp 16507 89
imp 16491 16508
imp 16509 89
imp 16510 89
imp 1493 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 16519 14267
imp 16520 89
imp 16521 89
imp 16483 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
imp 16481 16536
imp 16537 89
imp 16477 16538
imp 16539 89
imp 5840 16456
imp 16540 16541
imp 14171 16542
imp 16469 16543
all 16544
all 16545
all 16546
all 16547
all 16548
imp 16465 16549
imp 3623 16550
all 16551
spec 5853 17 6562
spec 16552 6 16553
spec 16377 1 16554
mp 1227 16555 6562
mp 14928 16556 6562
intro 16557
gen 16558
mp 15932 16140 16559
intro 16560
gen 16561
mp 14931 15849 16562
intro 16563
gen 16564
mp 5857 14776 16565
intro 16566
= 142 208
imp 16568 89
all 16569
spec 213 127 6562
mp 6344 16571 6562
+ 1001 7854
= 10643 16573
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
= 14852 6
imp 16581 89
all 16582
imp 16583 89
imp 16584 776
= 7 1808
imp 16586 89
all 16587
imp 16588 89
+ 591 127
= 16590 2420
imp 12588 1768
all 16592
all 16593
imp 16594 12608
imp 16595 89
imp 16596 89
imp 1493 16597
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
all 16603
imp 16604 89
imp 16605 3202
imp 16606 89
imp 16607 89
imp 14897 16608
imp 16609 89
imp 16610 89
imp 16591 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
all 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
all 16623
imp 16624 89
imp 16589 16625
imp 16626 89
imp 16585 16627
imp 16628 89
+ 4232 1808
s 16630
+ 16631 1
* 1540 542
+ 16633 6
= 16632 16634
imp 16635 89
all 16636
imp 16637 89
imp 16638 1054
+ 16634 1
= 16640 16630
imp 16641 89
all 16642
imp 16643 89
* 2091 1540
+ 16645 591
+ 16646 127
+ 4278 2420
= 16647 16648
+ 14024 7144
= 184 16650
imp 16651 89
all 16652
imp 16653 89
imp 16654 1768
all 16655
all 16656
s 5603
* 16658 5
s 16659
= 1772 16660
imp 16661 89
all 16662
imp 16663 89
* 1 16660
+ 16665 394
= 17 16666
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 16664 16671
imp 16672 89
imp 16673 89
imp 16657 16674
imp 16675 89
imp 16676 89
imp 1493 16677
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
* 4309 2083
+ 16686 1978
= 184 16687
imp 16688 89
all 16689
imp 16690 89
imp 16691 1768
all 16692
all 16693
* 2046 2091
+ 16695 1808
s 16696
* 16697 5
s 16698
= 592 16699
imp 16700 89
all 16701
imp 16702 89
* 1 16699
+ 16704 142
= 17 16705
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
imp 16703 16710
imp 16711 89
imp 16712 89
imp 16694 16713
imp 16714 89
imp 16715 89
imp 1493 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
imp 16724 10821
imp 16725 89
imp 16726 89
imp 16685 16727
imp 16728 89
imp 16729 89
imp 16649 16730
imp 16731 89
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
all 16739
imp 16740 89
imp 16741 89
all 16742
imp 16743 89
imp 16644 16744
imp 16745 89
imp 16639 16746
imp 16747 89
s 6
+ 16749 1
= 16750 1540
imp 16751 89
all 16752
imp 16753 89
= 14852 1540
imp 16755 89
all 16756
imp 16757 89
= 3872 2083
imp 16759 89
all 16760
imp 16761 89
= 592 2083
imp 16763 89
all 16764
imp 16765 89
+ 4930 1
* 2083 394
+ 16768 142
= 16767 16769
imp 16770 89
all 16771
imp 16772 89
imp 16773 776
+ 16769 1
= 16775 4722
imp 16776 89
all 16777
imp 16778 89
* 4309 720
+ 16780 549
+ 16781 127
+ 14024 2046
= 16782 16783
v n22
* 16785 3766
+ 16786 3767
= 184 16787
imp 16788 89
all 16789
imp 16790 89
imp 16791 1768
all 16792
all 16793
s 5445
* 16795 5
s 16796
= 1772 16797
imp 16798 89
all 16799
imp 16800 89
* 1 16797
+ 16802 394
= 17 16803
imp 16804 89
all 16805
imp 16806 89
imp 16807 89
imp 16801 16808
imp 16809 89
imp 16810 89
imp 16794 16811
imp 16812 89
imp 16813 89
imp 1493 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
all 16820
imp 16821 89
* 16785 2054
+ 16823 2091
= 184 16824
imp 16825 89
all 16826
imp 16827 89
imp 16828 1768
all 16829
all 16830
+ 11347 1748
s 16832
* 16833 5
s 16834
= 592 16835
imp 16836 89
all 16837
imp 16838 89
* 1 16835
+ 16840 142
= 17 16841
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
imp 16839 16846
imp 16847 89
imp 16848 89
imp 16831 16849
imp 16850 89
imp 16851 89
imp 1493 16852
imp 16853 89
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
all 16858
imp 16859 89
imp 16860 3202
imp 16861 89
imp 16862 89
imp 16822 16863
imp 16864 89
imp 16865 89
imp 16784 16866
imp 16867 89
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 16779 16880
imp 16881 89
imp 16774 16882
imp 16883 89
= 3872 142
imp 16885 89
all 16886
imp 16887 89
imp 16888 796
= 143 2091
imp 16890 89
all 16891
imp 16892 89
= 2376 2046
imp 3917 2456
imp 16895 89
imp 16896 89
imp 16894 16897
imp 16898 89
imp 16899 89
all 16900
imp 16901 89
imp 16902 89
all 16903
imp 16904 89
imp 16905 89
all 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 16893 16911
imp 16912 89
imp 16889 16913
imp 16914 89
+ 2055 1
= 16916 394
imp 16917 89
all 16918
imp 16919 89
imp 16920 206
= 3287 2054
imp 16922 89
all 16923
imp 16924 89
= 3292 3759
= 184 3766
imp 16927 89
all 16928
imp 16929 89
imp 16930 1768
all 16931
all 16932
s 3777
* 16934 5
s 16935
= 1772 16936
imp 16937 89
all 16938
imp 16939 89
* 1 16936
+ 16941 394
= 17 16942
imp 16943 89
all 16944
imp 16945 89
imp 16946 89
imp 16940 16947
imp 16948 89
imp 16949 89
imp 16933 16950
imp 16951 89
imp 16952 89
imp 1493 16953
imp 16954 89
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
imp 16961 3344
imp 16962 89
imp 16963 89
imp 16926 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
imp 16925 16978
imp 16979 89
imp 16921 16980
imp 16981 89
* 2046 5
+ 142 16983
* 2046 1
+ 378 16985
= 16984 16986
imp 16987 89
all 16988
imp 16989 89
imp 16990 89
all 16991
imp 16992 89
imp 16982 16993
imp 16915 16994
imp 16884 16995
imp 16766 16996
imp 16762 16997
all 16998
all 16999
all 17000
all 17001
all 17002
= 16916 2046
imp 17004 89
all 17005
imp 17006 89
= 592 2046
imp 17008 89
all 17009
imp 17010 89
s 5443
+ 17012 1
* 2046 394
+ 17014 142
= 17013 17015
imp 17016 89
all 17017
imp 17018 89
imp 17019 776
+ 17015 1
= 17021 5443
imp 17022 89
all 17023
imp 17024 89
* 3778 720
+ 17026 549
+ 17027 127
= 17028 5453
v n23
* 17030 16785
+ 17031 3766
= 184 17032
imp 17033 89
all 17034
imp 17035 89
imp 17036 1768
all 17037
all 17038
s 5162
* 17040 5
s 17041
= 1772 17042
imp 17043 89
all 17044
imp 17045 89
* 1 17042
+ 17047 394
= 17 17048
imp 17049 89
all 17050
imp 17051 89
imp 17052 89
imp 17046 17053
imp 17054 89
imp 17055 89
imp 17039 17056
imp 17057 89
imp 17058 89
imp 1493 17059
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
* 17030 2054
+ 17068 2091
= 184 17069
imp 17070 89
all 17071
imp 17072 89
imp 17073 1768
all 17074
all 17075
+ 11551 1748
s 17077
* 17078 5
s 17079
= 592 17080
imp 17081 89
all 17082
imp 17083 89
* 1 17080
+ 17085 142
= 17 17086
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 17084 17091
imp 17092 89
imp 17093 89
imp 17076 17094
imp 17095 89
imp 17096 89
imp 1493 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 17105 3202
imp 17106 89
imp 17107 89
imp 17067 17108
imp 17109 89
imp 17110 89
imp 17029 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
imp 17025 17125
imp 17126 89
imp 17020 17127
imp 17128 89
= 16916 142
imp 17130 89
all 17131
imp 17132 89
imp 17133 796
= 143 2054
imp 17135 89
all 17136
imp 17137 89
= 2376 3759
imp 16961 2456
imp 17140 89
imp 17141 89
imp 17139 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
all 17154
imp 17155 89
imp 17138 17156
imp 17157 89
imp 17134 17158
imp 17159 89
+ 3989 1
= 17161 394
imp 17162 89
all 17163
imp 17164 89
imp 17165 206
= 3287 2083
imp 17167 89
all 17168
imp 17169 89
= 3292 4309
= 184 16785
imp 17172 89
all 17173
imp 17174 89
imp 17175 1768
all 17176
all 17177
s 3767
* 17179 5
s 17180
= 1772 17181
imp 17182 89
all 17183
imp 17184 89
* 1 17181
+ 17186 394
= 17 17187
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
imp 17185 17192
imp 17193 89
imp 17194 89
imp 17178 17195
imp 17196 89
imp 17197 89
imp 1493 17198
imp 17199 89
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
all 17204
imp 17205 89
imp 17206 3344
imp 17207 89
imp 17208 89
imp 17171 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
all 17221
imp 17222 89
imp 17170 17223
imp 17224 89
imp 17166 17225
imp 17226 89
* 3759 5
+ 142 17228
* 3759 1
+ 378 17230
= 17229 17231
imp 17232 89
all 17233
imp 17234 89
imp 17235 89
all 17236
imp 17237 89
imp 17227 17238
imp 17160 17239
imp 17129 17240
imp 17011 17241
imp 17007 17242
all 17243
all 17244
all 17245
all 17246
all 17247
= 16214 1748
imp 17249 89
all 17250
imp 17251 89
+ 1501 1
= 17253 1748
imp 17254 89
all 17255
imp 17256 89
s 5601
+ 17258 1
+ 16382 183
= 17259 17260
imp 17261 89
all 17262
imp 17263 89
imp 17264 2037
+ 17260 1
= 17266 5601
imp 17267 89
all 17268
imp 17269 89
+ 16395 593
+ 17271 127
= 17272 5611
+ 4310 5520
= 184 17274
imp 17275 89
all 17276
imp 17277 89
imp 17278 1768
all 17279
all 17280
s 5286
* 17282 5
s 17283
= 1772 17284
imp 17285 89
all 17286
imp 17287 89
* 1 17284
+ 17289 394
= 17 17290
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
imp 17288 17295
imp 17296 89
imp 17297 89
imp 17281 17298
imp 17299 89
imp 17300 89
imp 1493 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
+ 16398 2420
= 184 17310
imp 17311 89
all 17312
imp 17313 89
imp 17314 1768
all 17315
all 17316
+ 4958 1773
s 17318
* 17319 5
s 17320
= 592 17321
imp 17322 89
all 17323
imp 17324 89
* 1 17321
+ 17326 142
= 17 17327
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
imp 17325 17332
imp 17333 89
imp 17334 89
imp 17317 17335
imp 17336 89
imp 17337 89
imp 1493 17338
imp 17339 89
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
imp 17346 2125
imp 17347 89
imp 17348 89
imp 17309 17349
imp 17350 89
imp 17351 89
imp 17273 17352
imp 17353 89
imp 17354 89
all 17355
imp 17356 89
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
imp 17363 89
all 17364
imp 17365 89
imp 17270 17366
imp 17367 89
imp 17265 17368
imp 17369 89
= 16214 183
imp 17371 89
all 17372
imp 17373 89
imp 17374 1054
+ 593 127
= 17376 2385
imp 11723 1768
all 17378
all 17379
= 592 11729
imp 17381 89
all 17382
imp 17383 89
+ 11734 142
= 17 17385
imp 17386 89
all 17387
imp 17388 89
imp 17389 89
imp 17384 17390
imp 17391 89
imp 17392 89
imp 17380 17393
imp 17394 89
imp 17395 89
imp 1493 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
imp 17404 10821
imp 17405 89
imp 17406 89
imp 16259 17407
imp 17408 89
imp 17409 89
imp 17377 17410
imp 17411 89
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
all 17422
imp 17423 89
imp 9968 17424
imp 17425 89
imp 17375 17426
imp 17427 89
imp 15441 206
imp 7171 14126
imp 17430 89
imp 17431 89
imp 15447 17432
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
imp 15446 17446
imp 17447 89
imp 17429 17448
imp 17449 89
* 394 17
+ 17451 4213
= 4222 17452
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
all 17457
imp 17458 89
imp 17450 17459
imp 17428 17460
imp 17370 17461
imp 17257 17462
imp 17252 17463
imp 17248 17464
= 17161 3759
imp 17466 89
all 17467
imp 17468 89
= 592 3759
imp 17470 89
all 17471
imp 17472 89
s 4922
+ 17474 1
* 3759 394
+ 17476 142
= 17475 17477
imp 17478 89
all 17479
imp 17480 89
imp 17481 776
+ 17477 1
= 17483 4922
imp 17484 89
all 17485
imp 17486 89
* 3777 720
+ 17488 549
+ 17489 127
= 17490 5170
v n24
* 17492 17030
+ 17493 16785
= 184 17494
imp 17495 89
all 17496
imp 17497 89
imp 17498 1768
all 17499
all 17500
s 16787
* 17502 5
s 17503
= 1772 17504
imp 17505 89
all 17506
imp 17507 89
* 1 17504
+ 17509 394
= 17 17510
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
imp 17508 17515
imp 17516 89
imp 17517 89
imp 17501 17518
imp 17519 89
imp 17520 89
imp 1493 17521
imp 17522 89
imp 17523 89
all 17524
imp 17525 89
imp 17526 89
all 17527
imp 17528 89
* 17492 2054
+ 17530 2091
= 184 17531
imp 17532 89
all 17533
imp 17534 89
imp 17535 1768
all 17536
all 17537
* 16785 1970
+ 17539 1748
s 17540
* 17541 5
s 17542
= 592 17543
imp 17544 89
all 17545
imp 17546 89
* 1 17543
+ 17548 142
= 17 17549
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
imp 17547 17554
imp 17555 89
imp 17556 89
imp 17538 17557
imp 17558 89
imp 17559 89
imp 1493 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 17568 3202
imp 17569 89
imp 17570 89
imp 17529 17571
imp 17572 89
imp 17573 89
imp 17491 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 17585 89
all 17586
imp 17587 89
imp 17487 17588
imp 17589 89
imp 17482 17590
imp 17591 89
= 17161 142
imp 17593 89
all 17594
imp 17595 89
imp 17596 796
= 143 2083
imp 17598 89
all 17599
imp 17600 89
= 2376 4309
imp 17206 2456
imp 17603 89
imp 17604 89
imp 17602 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
imp 17601 17619
imp 17620 89
imp 17597 17621
imp 17622 89
+ 7144 1
= 17624 394
imp 17625 89
all 17626
imp 17627 89
imp 17628 206
= 3287 2046
imp 17630 89
all 17631
imp 17632 89
= 3292 3778
= 184 17030
imp 17635 89
all 17636
imp 17637 89
imp 17638 1768
all 17639
all 17640
s 3766
* 17642 5
s 17643
= 1772 17644
imp 17645 89
all 17646
imp 17647 89
* 1 17644
+ 17649 394
= 17 17650
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
imp 17648 17655
imp 17656 89
imp 17657 89
imp 17641 17658
imp 17659 89
imp 17660 89
imp 1493 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 17669 3344
imp 17670 89
imp 17671 89
imp 17634 17672
imp 17673 89
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17633 17686
imp 17687 89
imp 17629 17688
imp 17689 89
* 4309 5
+ 142 17691
* 4309 1
+ 378 17693
= 17692 17694
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
all 17699
imp 17700 89
imp 17690 17701
imp 17623 17702
imp 17592 17703
imp 17473 17704
imp 17469 17705
all 17706
all 17707
all 17708
all 17709
all 17710
+ 2826 1
= 17712 1970
imp 17713 89
all 17714
imp 17715 89
= 1342 1970
imp 17717 89
all 17718
imp 17719 89
s 5284
+ 17721 1
+ 4916 313
= 17722 17723
imp 17724 89
all 17725
imp 17726 89
imp 17727 6907
+ 17723 1
= 17729 5284
imp 17730 89
all 17731
imp 17732 89
+ 4967 1606
+ 17734 127
= 17735 5294
+ 3779 4421
= 184 17737
imp 17738 89
all 17739
imp 17740 89
imp 17741 1768
all 17742
all 17743
s 16650
* 17745 5
s 17746
= 1772 17747
imp 17748 89
all 17749
imp 17750 89
* 1 17747
+ 17752 394
= 17 17753
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
imp 17751 17758
imp 17759 89
imp 17760 89
imp 17744 17761
imp 17762 89
imp 17763 89
imp 1493 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
all 17770
imp 17771 89
* 3777 3759
+ 17773 2385
= 184 17774
imp 17775 89
all 17776
imp 17777 89
imp 17778 1768
all 17779
all 17780
s 16687
* 17782 5
s 17783
= 592 17784
imp 17785 89
all 17786
imp 17787 89
* 1 17784
+ 17789 142
= 17 17790
imp 17791 89
all 17792
imp 17793 89
imp 17794 89
imp 17788 17795
imp 17796 89
imp 17797 89
imp 17781 17798
imp 17799 89
imp 17800 89
imp 1493 17801
imp 17802 89
imp 17803 89
all 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
* 59 1540
= 17810 17
imp 17811 89
imp 1869 17812
imp 17813 89
imp 17814 89
imp 17809 17815
imp 17816 89
imp 17817 89
imp 17772 17818
imp 17819 89
imp 17820 89
imp 17736 17821
imp 17822 89
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
all 17830
imp 17831 89
imp 17832 89
all 17833
imp 17834 89
imp 17733 17835
imp 17836 89
imp 17728 17837
imp 17838 89
= 17712 313
imp 17840 89
all 17841
imp 17842 89
imp 17843 796
= 695 1978
imp 17845 89
all 17846
imp 17847 89
= 2817 2092
= 184 4421
imp 17850 89
all 17851
imp 17852 89
imp 17853 1768
all 17854
all 17855
s 7144
* 17857 5
s 17858
= 1772 17859
imp 17860 89
all 17861
imp 17862 89
* 1 17859
+ 17864 394
= 17 17865
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
imp 17863 17870
imp 17871 89
imp 17872 89
imp 17856 17873
imp 17874 89
imp 17875 89
imp 1493 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 2853 2453
imp 17885 89
imp 17886 89
imp 17884 17887
imp 17888 89
imp 17889 89
imp 17849 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17848 17904
imp 17905 89
imp 17844 17906
imp 17907 89
= 5428 720
imp 17909 89
all 17910
imp 17911 89
imp 17912 206
= 7673 1748
imp 17914 89
all 17915
imp 17916 89
= 12113 2054
imp 5547 12141
imp 17919 89
imp 17920 89
imp 17918 17921
imp 17922 89
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
imp 17932 89
all 17933
imp 17934 89
imp 17917 17935
imp 17936 89
imp 17913 17937
imp 17938 89
= 10682 14496
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
imp 17939 17946
imp 17908 17947
imp 17839 17948
imp 17720 17949
imp 17716 17950
imp 17711 17951
all 17952
= 17624 4309
imp 17954 89
all 17955
imp 17956 89
= 592 4309
imp 17958 89
all 17959
imp 17960 89
s 16783
+ 17962 1
* 4309 394
+ 17964 142
= 17963 17965
imp 17966 89
all 17967
imp 17968 89
imp 17969 776
+ 17965 1
= 17971 16783
imp 17972 89
all 17973
imp 17974 89
* 3767 720
+ 17976 549
+ 17977 127
= 17978 5445
v n25
* 17980 17492
+ 17981 17030
= 184 17982
imp 17983 89
all 17984
imp 17985 89
imp 17986 1768
all 17987
all 17988
s 17032
* 17990 5
s 17991
= 1772 17992
imp 17993 89
all 17994
imp 17995 89
* 1 17992
+ 17997 394
= 17 17998
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
imp 17996 18003
imp 18004 89
imp 18005 89
imp 17989 18006
imp 18007 89
imp 18008 89
imp 1493 18009
imp 18010 89
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
all 18015
imp 18016 89
* 17980 2054
+ 18018 2091
= 184 18019
imp 18020 89
all 18021
imp 18022 89
imp 18023 1768
all 18024
all 18025
* 17030 1970
+ 18027 1748
s 18028
* 18029 5
s 18030
= 592 18031
imp 18032 89
all 18033
imp 18034 89
* 1 18031
+ 18036 142
= 17 18037
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
imp 18035 18042
imp 18043 89
imp 18044 89
imp 18026 18045
imp 18046 89
imp 18047 89
imp 1493 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 18056 3202
imp 18057 89
imp 18058 89
imp 18017 18059
imp 18060 89
imp 18061 89
imp 17979 18062
imp 18063 89
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
imp 17975 18076
imp 18077 89
imp 17970 18078
imp 18079 89
= 17624 142
imp 18081 89
all 18082
imp 18083 89
imp 18084 796
= 143 2046
imp 18086 89
all 18087
imp 18088 89
= 2376 3778
imp 17669 2456
imp 18091 89
imp 18092 89
imp 18090 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 18104 89
all 18105
imp 18106 89
imp 18089 18107
imp 18108 89
imp 18085 18109
imp 18110 89
+ 5520 1
= 18112 394
imp 18113 89
all 18114
imp 18115 89
imp 18116 206
= 3287 3759
imp 18118 89
all 18119
imp 18120 89
= 3292 3777
= 184 17492
imp 18123 89
all 18124
imp 18125 89
imp 18126 1768
all 18127
all 18128
s 16785
* 18130 5
s 18131
= 1772 18132
imp 18133 89
all 18134
imp 18135 89
* 1 18132
+ 18137 394
= 17 18138
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
imp 18136 18143
imp 18144 89
imp 18145 89
imp 18129 18146
imp 18147 89
imp 18148 89
imp 1493 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
imp 18157 3344
imp 18158 89
imp 18159 89
imp 18122 18160
imp 18161 89
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
all 18166
imp 18167 89
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
all 18172
imp 18173 89
imp 18121 18174
imp 18175 89
imp 18117 18176
imp 18177 89
* 3778 5
+ 142 18179
* 3778 1
+ 378 18181
= 18180 18182
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
all 18187
imp 18188 89
imp 18178 18189
imp 18111 18190
imp 18080 18191
imp 17961 18192
imp 17957 18193
all 18194
all 18195
all 18196
all 18197
all 18198
+ 2496 1
= 18200 2091
imp 18201 89
all 18202
imp 18203 89
= 2878 2091
imp 18205 89
all 18206
imp 18207 89
s 16648
+ 18209 1
= 18210 16646
imp 18211 89
all 18212
imp 18213 89
imp 18214 776
+ 16646 1
= 18216 16648
imp 18217 89
all 18218
imp 18219 89
+ 16696 127
= 18221 5603
+ 4300 3890
= 184 18223
imp 18224 89
all 18225
imp 18226 89
imp 18227 1768
all 18228
all 18229
s 17274
* 18231 5
s 18232
= 1772 18233
imp 18234 89
all 18235
imp 18236 89
* 1 18233
+ 18238 394
= 17 18239
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
imp 18237 18244
imp 18245 89
imp 18246 89
imp 18230 18247
imp 18248 89
imp 18249 89
imp 1493 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
* 3767 4309
+ 18259 2092
= 184 18260
imp 18261 89
all 18262
imp 18263 89
imp 18264 1768
all 18265
all 18266
s 17310
* 18268 5
s 18269
= 592 18270
imp 18271 89
all 18272
imp 18273 89
* 1 18270
+ 18275 142
= 17 18276
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
imp 18274 18281
imp 18282 89
imp 18283 89
imp 18267 18284
imp 18285 89
imp 18286 89
imp 1493 18287
imp 18288 89
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
imp 18295 3202
imp 18296 89
imp 18297 89
imp 18258 18298
imp 18299 89
imp 18300 89
imp 18222 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
all 18313
imp 18314 89
imp 18220 18315
imp 18316 89
imp 18215 18317
imp 18318 89
= 18200 591
imp 18320 89
all 18321
imp 18322 89
imp 18323 796
= 592 2420
imp 18325 89
all 18326
imp 18327 89
= 2487 2055
= 184 3890
imp 18330 89
all 18331
imp 18332 89
imp 18333 1768
all 18334
all 18335
s 5520
* 18337 5
s 18338
= 1772 18339
imp 18340 89
all 18341
imp 18342 89
* 1 18339
+ 18344 394
= 17 18345
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
imp 18343 18350
imp 18351 89
imp 18352 89
imp 18336 18353
imp 18354 89
imp 18355 89
imp 1493 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
imp 18364 4102
imp 18365 89
imp 18366 89
imp 18329 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
all 18379
imp 18380 89
imp 18328 18381
imp 18382 89
imp 18324 18383
imp 18384 89
= 4403 1540
imp 18386 89
all 18387
imp 18388 89
imp 18389 206
= 7745 1970
imp 18391 89
all 18392
imp 18393 89
= 12224 2083
imp 4448 12252
imp 18396 89
imp 18397 89
imp 18395 18398
imp 18399 89
imp 18400 89
all 18401
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
imp 18409 89
all 18410
imp 18411 89
imp 18394 18412
imp 18413 89
imp 18390 18414
imp 18415 89
imp 18416 4480
imp 18385 18417
imp 18319 18418
imp 18208 18419
imp 18204 18420
imp 18199 18421
all 18422
all 18423
= 18112 3778
imp 18425 89
all 18426
imp 18427 89
= 592 3778
imp 18429 89
all 18430
imp 18431 89
+ 5454 1
* 3778 394
+ 18434 142
= 18433 18435
imp 18436 89
all 18437
imp 18438 89
imp 18439 776
+ 18435 1
= 18441 5453
imp 18442 89
all 18443
imp 18444 89
* 3766 720
+ 18446 549
+ 18447 127
= 18448 5162
v n26
* 18450 17980
+ 18451 17492
= 184 18452
imp 18453 89
all 18454
imp 18455 89
imp 18456 1768
all 18457
all 18458
s 17494
* 18460 5
s 18461
= 1772 18462
imp 18463 89
all 18464
imp 18465 89
* 1 18462
+ 18467 394
= 17 18468
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
imp 18466 18473
imp 18474 89
imp 18475 89
imp 18459 18476
imp 18477 89
imp 18478 89
imp 1493 18479
imp 18480 89
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
all 18485
imp 18486 89
* 18450 2054
+ 18488 2091
= 184 18489
imp 18490 89
all 18491
imp 18492 89
imp 18493 1768
all 18494
all 18495
* 17492 1970
+ 18497 1748
s 18498
* 18499 5
s 18500
= 592 18501
imp 18502 89
all 18503
imp 18504 89
* 1 18501
+ 18506 142
= 17 18507
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
imp 18505 18512
imp 18513 89
imp 18514 89
imp 18496 18515
imp 18516 89
imp 18517 89
imp 1493 18518
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
all 18524
imp 18525 89
imp 18526 3202
imp 18527 89
imp 18528 89
imp 18487 18529
imp 18530 89
imp 18531 89
imp 18449 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
all 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
imp 18445 18546
imp 18547 89
imp 18440 18548
imp 18549 89
= 18112 142
imp 18551 89
all 18552
imp 18553 89
imp 18554 796
= 143 3759
imp 18556 89
all 18557
imp 18558 89
= 2376 3777
imp 18157 2456
imp 18561 89
imp 18562 89
imp 18560 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
imp 18559 18577
imp 18578 89
imp 18555 18579
imp 18580 89
+ 4421 1
= 18582 394
imp 18583 89
all 18584
imp 18585 89
imp 18586 206
= 3287 4309
imp 18588 89
all 18589
imp 18590 89
= 3292 3767
= 184 17980
imp 18593 89
all 18594
imp 18595 89
imp 18596 1768
all 18597
all 18598
s 17030
* 18600 5
s 18601
= 1772 18602
imp 18603 89
all 18604
imp 18605 89
* 1 18602
+ 18607 394
= 17 18608
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
imp 18606 18613
imp 18614 89
imp 18615 89
imp 18599 18616
imp 18617 89
imp 18618 89
imp 1493 18619
imp 18620 89
imp 18621 89
all 18622
imp 18623 89
imp 18624 89
all 18625
imp 18626 89
imp 18627 3344
imp 18628 89
imp 18629 89
imp 18592 18630
imp 18631 89
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 18591 18644
imp 18645 89
imp 18587 18646
imp 18647 89
* 3777 5
+ 142 18649
* 3777 1
+ 378 18651
= 18650 18652
imp 18653 89
all 18654
imp 18655 89
imp 18656 89
all 18657
imp 18658 89
imp 18648 18659
imp 18581 18660
imp 18550 18661
imp 18432 18662
imp 18428 18663
all 18664
all 18665
all 18666
all 18667
all 18668
+ 2567 1
= 18670 2054
imp 18671 89
all 18672
imp 18673 89
= 2878 2054
imp 18675 89
all 18676
imp 18677 89
+ 5612 1
+ 16395 591
= 18679 18680
imp 18681 89
all 18682
imp 18683 89
imp 18684 776
+ 18680 1
= 18686 5611
imp 18687 89
all 18688
imp 18689 89
+ 4958 1808
+ 18691 127
= 18692 5286
+ 3768 16934
= 184 18694
imp 18695 89
all 18696
imp 18697 89
imp 18698 1768
all 18699
all 18700
s 17737
* 18702 5
s 18703
= 1772 18704
imp 18705 89
all 18706
imp 18707 89
* 1 18704
+ 18709 394
= 17 18710
imp 18711 89
all 18712
imp 18713 89
imp 18714 89
imp 18708 18715
imp 18716 89
imp 18717 89
imp 18701 18718
imp 18719 89
imp 18720 89
imp 1493 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
* 3766 3778
+ 18730 2092
= 184 18731
imp 18732 89
all 18733
imp 18734 89
imp 18735 1768
all 18736
all 18737
+ 17773 2420
s 18739
* 18740 5
s 18741
= 592 18742
imp 18743 89
all 18744
imp 18745 89
* 1 18742
+ 18747 142
= 17 18748
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
imp 18746 18753
imp 18754 89
imp 18755 89
imp 18738 18756
imp 18757 89
imp 18758 89
imp 1493 18759
imp 18760 89
imp 18761 89
all 18762
imp 18763 89
imp 18764 89
all 18765
imp 18766 89
imp 18767 3202
imp 18768 89
imp 18769 89
imp 18729 18770
imp 18771 89
imp 18772 89
imp 18693 18773
imp 18774 89
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
all 18779
imp 18780 89
imp 18781 89
all 18782
imp 18783 89
imp 18784 89
all 18785
imp 18786 89
imp 18690 18787
imp 18788 89
imp 18685 18789
imp 18790 89
= 18670 591
imp 18792 89
all 18793
imp 18794 89
imp 18795 796
= 592 2385
imp 18797 89
all 18798
imp 18799 89
= 2487 3989
= 184 16934
imp 18802 89
all 18803
imp 18804 89
imp 18805 1768
all 18806
all 18807
s 4421
* 18809 5
s 18810
= 1772 18811
imp 18812 89
all 18813
imp 18814 89
* 1 18811
+ 18816 394
= 17 18817
imp 18818 89
all 18819
imp 18820 89
imp 18821 89
imp 18815 18822
imp 18823 89
imp 18824 89
imp 18808 18825
imp 18826 89
imp 18827 89
imp 1493 18828
imp 18829 89
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 18836 4102
imp 18837 89
imp 18838 89
imp 18801 18839
imp 18840 89
imp 18841 89
all 18842
imp 18843 89
imp 18844 89
all 18845
imp 18846 89
imp 18847 89
all 18848
imp 18849 89
imp 18850 89
all 18851
imp 18852 89
imp 18800 18853
imp 18854 89
imp 18796 18855
imp 18856 89
= 3872 1748
imp 18858 89
all 18859
imp 18860 89
imp 18861 206
= 7809 2091
imp 18863 89
all 18864
imp 18865 89
= 12417 2046
imp 3917 12445
imp 18868 89
imp 18869 89
imp 18867 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
all 18882
imp 18883 89
imp 18866 18884
imp 18885 89
imp 18862 18886
imp 18887 89
imp 18888 3949
imp 18857 18889
imp 18791 18890
imp 18678 18891
imp 18674 18892
imp 18669 18893
all 18894
all 18895
all 18896
= 18582 3777
imp 18898 89
all 18899
imp 18900 89
= 592 3777
imp 18902 89
all 18903
imp 18904 89
+ 5171 1
* 3777 394
+ 18907 142
= 18906 18908
imp 18909 89
all 18910
imp 18911 89
imp 18912 776
+ 18908 1
= 18914 5170
imp 18915 89
all 18916
imp 18917 89
* 16785 720
+ 18919 549
+ 18920 127
= 18921 16787
v n27
* 18923 18450
+ 18924 17980
= 184 18925
imp 18926 89
all 18927
imp 18928 89
imp 18929 1768
all 18930
all 18931
s 17982
* 18933 5
s 18934
= 1772 18935
imp 18936 89
all 18937
imp 18938 89
* 1 18935
+ 18940 394
= 17 18941
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
imp 18939 18946
imp 18947 89
imp 18948 89
imp 18932 18949
imp 18950 89
imp 18951 89
imp 1493 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
* 18923 2054
+ 18961 2091
= 184 18962
imp 18963 89
all 18964
imp 18965 89
imp 18966 1768
all 18967
all 18968
* 17980 1970
+ 18970 1748
s 18971
* 18972 5
s 18973
= 592 18974
imp 18975 89
all 18976
imp 18977 89
* 1 18974
+ 18979 142
= 17 18980
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
imp 18978 18985
imp 18986 89
imp 18987 89
imp 18969 18988
imp 18989 89
imp 18990 89
imp 1493 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 18999 3202
imp 19000 89
imp 19001 89
imp 18960 19002
imp 19003 89
imp 19004 89
imp 18922 19005
imp 19006 89
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
imp 19013 89
all 19014
imp 19015 89
imp 19016 89
all 19017
imp 19018 89
imp 18918 19019
imp 19020 89
imp 18913 19021
imp 19022 89
= 18582 142
imp 19024 89
all 19025
imp 19026 89
imp 19027 796
= 143 4309
imp 19029 89
all 19030
imp 19031 89
= 2376 3767
imp 18627 2456
imp 19034 89
imp 19035 89
imp 19033 19036
imp 19037 89
imp 19038 89
all 19039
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
imp 19032 19050
imp 19051 89
imp 19028 19052
imp 19053 89
+ 3890 1
= 19055 394
imp 19056 89
all 19057
imp 19058 89
imp 19059 206
= 3287 3778
imp 19061 89
all 19062
imp 19063 89
= 3292 3766
= 184 18450
imp 19066 89
all 19067
imp 19068 89
imp 19069 1768
all 19070
all 19071
s 17492
* 19073 5
s 19074
= 1772 19075
imp 19076 89
all 19077
imp 19078 89
* 1 19075
+ 19080 394
= 17 19081
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
imp 19079 19086
imp 19087 89
imp 19088 89
imp 19072 19089
imp 19090 89
imp 19091 89
imp 1493 19092
imp 19093 89
imp 19094 89
all 19095
imp 19096 89
imp 19097 89
all 19098
imp 19099 89
imp 19100 3344
imp 19101 89
imp 19102 89
imp 19065 19103
imp 19104 89
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
all 19109
imp 19110 89
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
imp 19064 19117
imp 19118 89
imp 19060 19119
imp 19120 89
* 3767 5
+ 142 19122
* 3767 1
+ 378 19124
= 19123 19125
imp 19126 89
all 19127
imp 19128 89
imp 19129 89
all 19130
imp 19131 89
imp 19121 19132
imp 19054 19133
imp 19023 19134
imp 18905 19135
imp 18901 19136
all 19137
all 19138
all 19139
all 19140
all 19141
+ 4143 1
= 19143 2083
imp 19144 89
all 19145
imp 19146 89
= 2878 2083
imp 19148 89
all 19149
imp 19150 89
+ 5295 1
+ 16768 591
= 19152 19153
imp 19154 89
all 19155
imp 19156 89
imp 19157 776
+ 19153 1
= 19159 5294
imp 19160 89
all 19161
imp 19162 89
+ 16780 1808
+ 19164 127
= 19165 16650
+ 16786 17179
= 184 19167
imp 19168 89
all 19169
imp 19170 89
imp 19171 1768
all 19172
all 19173
s 18223
* 19175 5
s 19176
= 1772 19177
imp 19178 89
all 19179
imp 19180 89
* 1 19177
+ 19182 394
= 17 19183
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
imp 19181 19188
imp 19189 89
imp 19190 89
imp 19174 19191
imp 19192 89
imp 19193 89
imp 1493 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
all 19200
imp 19201 89
+ 16823 2092
= 184 19203
imp 19204 89
all 19205
imp 19206 89
imp 19207 1768
all 19208
all 19209
+ 11347 2420
s 19211
* 19212 5
s 19213
= 592 19214
imp 19215 89
all 19216
imp 19217 89
* 1 19214
+ 19219 142
= 17 19220
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
imp 19218 19225
imp 19226 89
imp 19227 89
imp 19210 19228
imp 19229 89
imp 19230 89
imp 1493 19231
imp 19232 89
imp 19233 89
all 19234
imp 19235 89
imp 19236 89
all 19237
imp 19238 89
imp 19239 3202
imp 19240 89
imp 19241 89
imp 19202 19242
imp 19243 89
imp 19244 89
imp 19166 19245
imp 19246 89
imp 19247 89
all 19248
imp 19249 89
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
all 19254
imp 19255 89
imp 19256 89
all 19257
imp 19258 89
imp 19163 19259
imp 19260 89
imp 19158 19261
imp 19262 89
= 19143 591
imp 19264 89
all 19265
imp 19266 89
imp 19267 796
= 592 2092
imp 19269 89
all 19270
imp 19271 89
= 2487 7144
= 184 17179
imp 19274 89
all 19275
imp 19276 89
imp 19277 1768
all 19278
all 19279
s 3890
* 19281 5
s 19282
= 1772 19283
imp 19284 89
all 19285
imp 19286 89
* 1 19283
+ 19288 394
= 17 19289
imp 19290 89
all 19291
imp 19292 89
imp 19293 89
imp 19287 19294
imp 19295 89
imp 19296 89
imp 19280 19297
imp 19298 89
imp 19299 89
imp 1493 19300
imp 19301 89
imp 19302 89
all 19303
imp 19304 89
imp 19305 89
all 19306
imp 19307 89
imp 19308 4102
imp 19309 89
imp 19310 89
imp 19273 19311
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
imp 19322 89
all 19323
imp 19324 89
imp 19272 19325
imp 19326 89
imp 19268 19327
imp 19328 89
imp 19329 16994
imp 19263 19330
imp 19151 19331
imp 19147 19332
imp 19142 19333
all 19334
all 19335
all 19336
all 19337
= 4403 3767
imp 19339 89
all 19340
imp 19341 89
= 592 3767
imp 19343 89
all 19344
imp 19345 89
+ 4300 1970
s 19347
+ 19348 1
* 3767 394
+ 19350 142
= 19349 19351
imp 19352 89
all 19353
imp 19354 89
imp 19355 776
+ 19351 1
= 19357 19347
imp 19358 89
all 19359
imp 19360 89
* 17030 720
+ 19362 549
+ 19363 127
+ 17031 2083
= 19364 19365
v n28
* 19367 18923
+ 19368 3777
= 184 19369
imp 19370 89
all 19371
imp 19372 89
imp 19373 1768
all 19374
all 19375
+ 18451 4309
s 19377
* 19378 5
s 19379
= 1772 19380
imp 19381 89
all 19382
imp 19383 89
* 1 19380
+ 19385 394
= 17 19386
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
imp 19384 19391
imp 19392 89
imp 19393 89
imp 19376 19394
imp 19395 89
imp 19396 89
imp 1493 19397
imp 19398 89
imp 19399 89
all 19400
imp 19401 89
imp 19402 89
all 19403
imp 19404 89
* 19367 2054
+ 19406 2091
= 184 19407
imp 19408 89
all 19409
imp 19410 89
imp 19411 1768
all 19412
all 19413
* 18450 1970
+ 19415 1748
s 19416
* 19417 5
s 19418
= 592 19419
imp 19420 89
all 19421
imp 19422 89
* 1 19419
+ 19424 142
= 17 19425
imp 19426 89
all 19427
imp 19428 89
imp 19429 89
imp 19423 19430
imp 19431 89
imp 19432 89
imp 19414 19433
imp 19434 89
imp 19435 89
imp 1493 19436
imp 19437 89
imp 19438 89
all 19439
imp 19440 89
imp 19441 89
all 19442
imp 19443 89
imp 19444 3202
imp 19445 89
imp 19446 89
imp 19405 19447
imp 19448 89
imp 19449 89
imp 19366 19450
imp 19451 89
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
imp 19361 19464
imp 19465 89
imp 19356 19466
imp 19467 89
+ 16934 1
= 19469 394
imp 19470 89
all 19471
imp 19472 89
imp 19473 206
= 3287 3777
imp 19475 89
all 19476
imp 19477 89
= 3292 16785
= 184 18923
imp 19480 89
all 19481
imp 19482 89
imp 19483 1768
all 19484
all 19485
s 17980
* 19487 5
s 19488
= 1772 19489
imp 19490 89
all 19491
imp 19492 89
* 1 19489
+ 19494 394
= 17 19495
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
imp 19493 19500
imp 19501 89
imp 19502 89
imp 19486 19503
imp 19504 89
imp 19505 89
imp 1493 19506
imp 19507 89
imp 19508 89
all 19509
imp 19510 89
imp 19511 89
all 19512
imp 19513 89
imp 19514 3344
imp 19515 89
imp 19516 89
imp 19479 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
all 19523
imp 19524 89
imp 19525 89
all 19526
imp 19527 89
imp 19528 89
all 19529
imp 19530 89
imp 19478 19531
imp 19532 89
imp 19474 19533
imp 19534 89
* 3766 5
+ 142 19536
* 3766 1
+ 378 19538
= 19537 19539
imp 19540 89
all 19541
imp 19542 89
imp 19543 89
all 19544
imp 19545 89
imp 19535 19546
imp 5250 19547
imp 19468 19548
imp 19346 19549
imp 19342 19550
all 19551
all 19552
all 19553
all 19554
all 19555
= 4125 2046
imp 19557 89
all 19558
imp 19559 89
= 2878 2046
imp 19561 89
all 19562
imp 19563 89
+ 4297 1606
s 19565
+ 19566 1
+ 17014 591
= 19567 19568
imp 19569 89
all 19570
imp 19571 89
imp 19572 776
+ 19568 1
= 19574 19565
imp 19575 89
all 19576
imp 19577 89
+ 17026 1808
+ 19579 127
+ 4310 1978
= 19580 19581
+ 17031 3989
= 184 19583
imp 19584 89
all 19585
imp 19586 89
imp 19587 1768
all 19588
all 19589
+ 3768 2092
s 19591
* 19592 5
s 19593
= 1772 19594
imp 19595 89
all 19596
imp 19597 89
* 1 19594
+ 19599 394
= 17 19600
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
imp 19598 19605
imp 19606 89
imp 19607 89
imp 19590 19608
imp 19609 89
imp 19610 89
imp 1493 19611
imp 19612 89
imp 19613 89
all 19614
imp 19615 89
imp 19616 89
all 19617
imp 19618 89
+ 17068 2092
= 184 19620
imp 19621 89
all 19622
imp 19623 89
imp 19624 1768
all 19625
all 19626
+ 11551 2420
s 19628
* 19629 5
s 19630
= 592 19631
imp 19632 89
all 19633
imp 19634 89
* 1 19631
+ 19636 142
= 17 19637
imp 19638 89
all 19639
imp 19640 89
imp 19641 89
imp 19635 19642
imp 19643 89
imp 19644 89
imp 19627 19645
imp 19646 89
imp 19647 89
imp 1493 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
all 19654
imp 19655 89
imp 19656 3202
imp 19657 89
imp 19658 89
imp 19619 19659
imp 19660 89
imp 19661 89
imp 19582 19662
imp 19663 89
imp 19664 89
all 19665
imp 19666 89
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
imp 19578 19676
imp 19677 89
imp 19573 19678
imp 19679 89
imp 5414 17239
imp 19680 19681
imp 19564 19682
imp 19560 19683
imp 19556 19684
all 19685
all 19686
all 19687
all 19688
all 19689
= 4403 3766
imp 19691 89
all 19692
imp 19693 89
= 592 3766
imp 19695 89
all 19696
imp 19697 89
+ 11514 1970
s 19699
+ 19700 1
* 3766 394
+ 19702 142
= 19701 19703
imp 19704 89
all 19705
imp 19706 89
imp 19707 776
+ 19703 1
= 19709 19699
imp 19710 89
all 19711
imp 19712 89
* 17492 720
+ 19714 549
+ 19715 127
* 17492 2046
+ 19717 2083
= 19716 19718
v n29
* 19720 3767
+ 19721 3777
= 184 19722
imp 19723 89
all 19724
imp 19725 89
imp 19726 1768
all 19727
all 19728
* 18923 3778
+ 19730 4309
s 19731
* 19732 5
s 19733
= 1772 19734
imp 19735 89
all 19736
imp 19737 89
* 1 19734
+ 19739 394
= 17 19740
imp 19741 89
all 19742
imp 19743 89
imp 19744 89
imp 19738 19745
imp 19746 89
imp 19747 89
imp 19729 19748
imp 19749 89
imp 19750 89
imp 1493 19751
imp 19752 89
imp 19753 89
all 19754
imp 19755 89
imp 19756 89
all 19757
imp 19758 89
* 19720 2054
+ 19760 2091
= 184 19761
imp 19762 89
all 19763
imp 19764 89
imp 19765 1768
all 19766
all 19767
* 18923 1970
+ 19769 1748
s 19770
* 19771 5
s 19772
= 592 19773
imp 19774 89
all 19775
imp 19776 89
* 1 19773
+ 19778 142
= 17 19779
imp 19780 89
all 19781
imp 19782 89
imp 19783 89
imp 19777 19784
imp 19785 89
imp 19786 89
imp 19768 19787
imp 19788 89
imp 19789 89
imp 1493 19790
imp 19791 89
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
all 19796
imp 19797 89
imp 19798 3202
imp 19799 89
imp 19800 89
imp 19759 19801
imp 19802 89
imp 19803 89
imp 19719 19804
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
imp 19713 19818
imp 19819 89
imp 19708 19820
imp 19821 89
* 16785 5
+ 142 19823
* 16785 1
+ 378 19825
= 19824 19826
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 3938 19833
imp 5250 19834
imp 19822 19835
imp 19698 19836
imp 19694 19837
all 19838
all 19839
all 19840
all 19841
all 19842
= 4125 3759
imp 19844 89
all 19845
imp 19846 89
= 2878 3759
imp 19848 89
all 19849
imp 19850 89
+ 11512 1606
s 19852
+ 19853 1
+ 17476 591
= 19854 19855
imp 19856 89
all 19857
imp 19858 89
imp 19859 776
+ 19855 1
= 19861 19852
imp 19862 89
all 19863
imp 19864 89
+ 17488 1808
+ 19866 127
+ 11522 1978
= 19867 19868
+ 19717 3989
= 184 19870
imp 19871 89
all 19872
imp 19873 89
imp 19874 1768
all 19875
all 19876
s 19203
* 19878 5
s 19879
= 1772 19880
imp 19881 89
all 19882
imp 19883 89
* 1 19880
+ 19885 394
= 17 19886
imp 19887 89
all 19888
imp 19889 89
imp 19890 89
imp 19884 19891
imp 19892 89
imp 19893 89
imp 19877 19894
imp 19895 89
imp 19896 89
imp 1493 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
all 19903
imp 19904 89
+ 17530 2092
= 184 19906
imp 19907 89
all 19908
imp 19909 89
imp 19910 1768
all 19911
all 19912
+ 17539 2420
s 19914
* 19915 5
s 19916
= 592 19917
imp 19918 89
all 19919
imp 19920 89
* 1 19917
+ 19922 142
= 17 19923
imp 19924 89
all 19925
imp 19926 89
imp 19927 89
imp 19921 19928
imp 19929 89
imp 19930 89
imp 19913 19931
imp 19932 89
imp 19933 89
imp 1493 19934
imp 19935 89
imp 19936 89
all 19937
imp 19938 89
imp 19939 89
all 19940
imp 19941 89
imp 19942 3202
imp 19943 89
imp 19944 89
imp 19905 19945
imp 19946 89
imp 19947 89
imp 19869 19948
imp 19949 89
imp 19950 89
all 19951
imp 19952 89
imp 19953 89
all 19954
imp 19955 89
imp 19956 89
all 19957
imp 19958 89
imp 19959 89
all 19960
imp 19961 89
imp 19865 19962
imp 19963 89
imp 19860 19964
imp 19965 89
imp 5051 17701
imp 5414 19967
imp 19966 19968
imp 19851 19969
imp 19847 19970
imp 19843 19971
all 19972
all 19973
all 19974
all 19975
all 19976
all 19977
spec 5426 720 6562
spec 19978 549 19979
spec 19690 542 19980
spec 19338 394 19981
spec 18897 1 19982
spec 18424 127 19983
spec 17953 17 19984
spec 17465 5 19985
mp 17003 19986 6562
mp 16758 19987 6562
= 7 1748
imp 19989 89
all 19990
imp 19991 89
subst 19992 142 208 6562 6562
mp 16754 19988 19993
= 17259 5
imp 19995 89
all 19996
imp 19997 89
imp 19998 2037
= 8 5601
imp 20000 89
all 20001
imp 20002 89
= 1746 5611
imp 17309 11636
imp 20005 89
imp 20006 89
imp 20004 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
all 20019
imp 20020 89
imp 20003 20021
imp 20022 89
imp 19999 20023
imp 20024 89
+ 4904 208
+ 16633 394
+ 16633 1
= 20027 20028
refl 4905
law 20030
subst 20029 142 208 6562 20031
= 7 16383
imp 20033 89
all 20034
imp 20035 89
imp 20036 2037
+ 16383 1
= 20038 5
imp 20039 89
all 20040
imp 20041 89
+ 16396 127
= 20043 142
= 592 16409
imp 20045 89
all 20046
imp 20047 89
+ 16414 142
= 17 20049
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
imp 20048 20054
imp 20055 89
imp 20056 89
imp 16406 20057
imp 20058 89
imp 20059 89
imp 1493 20060
imp 20061 89
imp 20062 89
all 20063
imp 20064 89
imp 20065 89
all 20066
imp 20067 89
imp 20068 2125
imp 20069 89
imp 20070 89
imp 2193 20071
imp 20072 89
imp 20073 89
imp 20044 20074
imp 20075 89
imp 20076 89
all 20077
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
imp 20042 20088
imp 20089 89
imp 20037 20090
imp 20091 89
refl 5268
law 20093
subst 20092 5268 5268 20094 6562
subst 20025 4905 20026 20032 20095
mp 16748 19994 20096
= 16214 5
imp 20098 89
all 20099
imp 20100 89
imp 20101 1054
= 8 1773
imp 20103 89
all 20104
imp 20105 89
= 1746 2385
imp 1835 10821
imp 20108 89
imp 20109 89
imp 16259 20110
imp 20111 89
imp 20112 89
imp 20107 20113
imp 20114 89
imp 20115 89
all 20116
imp 20117 89
imp 20118 89
all 20119
imp 20120 89
imp 20121 89
all 20122
imp 20123 89
imp 20124 89
all 20125
imp 20126 89
imp 20106 20127
imp 20128 89
imp 20102 20129
imp 20130 89
= 7 542
imp 20132 89
all 20133
imp 20134 89
imp 20135 1054
= 2044 142
imp 2119 10821
imp 20138 89
imp 20139 89
imp 2193 20140
imp 20141 89
imp 20142 89
imp 20137 20143
imp 20144 89
imp 20145 89
all 20146
imp 20147 89
imp 20148 89
all 20149
imp 20150 89
imp 20151 89
all 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
imp 6798 20157
imp 20158 89
imp 20136 20159
imp 20160 89
refl 1606
law 20162
subst 20161 1606 1606 20163 6562
subst 20131 142 208 6562 20164
mp 16629 20097 20165
mp 15276 20166 6562
mp 16580 6562 20167
intro 20168
gen 20169
mp 16570 16572 20170
intro 20171
dne 20172
mp 5062 6562 20173
intro 20174
= 394 208
imp 20176 89
all 20177
spec 213 142 6562
mp 6621 20179 6562
= 6641 6
imp 20181 89
all 20182
imp 20183 89
imp 20184 796
= 7 720
imp 20186 89
all 20187
imp 20188 89
= 16590 1970
imp 16605 2453
imp 20191 89
imp 20192 89
imp 7040 20193
imp 20194 89
imp 20195 89
imp 20190 20196
imp 20197 89
imp 20198 89
all 20199
imp 20200 89
imp 20201 89
all 20202
imp 20203 89
imp 20204 89
all 20205
imp 20206 89
imp 20207 89
all 20208
imp 20209 89
imp 20189 20210
imp 20211 89
imp 20185 20212
imp 20213 89
= 14852 0
imp 20215 89
all 20216
imp 20217 89
imp 20218 776
= 2 1808
imp 20220 89
all 20221
imp 20222 89
= 2168 2420
imp 2217 3202
imp 20225 89
imp 20226 89
imp 14897 20227
imp 20228 89
imp 20229 89
imp 20224 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
all 20242
imp 20243 89
imp 20223 20244
imp 20245 89
imp 20219 20246
imp 20247 89
* 1540 6
+ 20249 0
= 16632 20250
imp 20251 89
all 20252
imp 20253 89
imp 20254 1054
+ 20250 1
= 20256 16630
imp 20257 89
all 20258
imp 20259 89
* 2091 591
+ 20261 0
+ 20262 127
= 20263 16648
* 4309 1978
+ 20265 0
= 184 20266
imp 20267 89
all 20268
imp 20269 89
imp 20270 1768
all 20271
all 20272
* 2046 1808
+ 20274 0
s 20275
* 20276 5
s 20277
= 592 20278
imp 20279 89
all 20280
imp 20281 89
* 1 20278
+ 20283 142
= 17 20284
imp 20285 89
all 20286
imp 20287 89
imp 20288 89
imp 20282 20289
imp 20290 89
imp 20291 89
imp 20273 20292
imp 20293 89
imp 20294 89
imp 1493 20295
imp 20296 89
imp 20297 89
all 20298
imp 20299 89
imp 20300 89
all 20301
imp 20302 89
imp 20303 10821
imp 20304 89
imp 20305 89
imp 16685 20306
imp 20307 89
imp 20308 89
imp 20264 20309
imp 20310 89
imp 20311 89
all 20312
imp 20313 89
imp 20314 89
all 20315
imp 20316 89
imp 20317 89
all 20318
imp 20319 89
imp 20320 89
all 20321
imp 20322 89
imp 20260 20323
imp 20324 89
imp 20255 20325
imp 20326 89
* 1748 183
+ 20328 0
= 17259 20329
imp 20330 89
all 20331
imp 20332 89
imp 20333 2037
+ 20329 1
= 20335 5601
imp 20336 89
all 20337
imp 20338 89
* 2054 593
+ 20340 0
+ 20341 127
= 20342 5611
* 3778 2420
+ 20344 0
= 184 20345
imp 20346 89
all 20347
imp 20348 89
imp 20349 1768
all 20350
all 20351
* 3759 1773
+ 20353 0
s 20354
* 20355 5
s 20356
= 592 20357
imp 20358 89
all 20359
imp 20360 89
* 1 20357
+ 20362 142
= 17 20363
imp 20364 89
all 20365
imp 20366 89
imp 20367 89
imp 20361 20368
imp 20369 89
imp 20370 89
imp 20352 20371
imp 20372 89
imp 20373 89
imp 1493 20374
imp 20375 89
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
all 20380
imp 20381 89
imp 20382 2125
imp 20383 89
imp 20384 89
imp 17309 20385
imp 20386 89
imp 20387 89
imp 20343 20388
imp 20389 89
imp 20390 89
all 20391
imp 20392 89
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
all 20400
imp 20401 89
imp 20339 20402
imp 20403 89
imp 20334 20404
imp 20405 89
= 16214 0
imp 20407 89
all 20408
imp 20409 89
imp 20410 1054
= 2 1773
imp 20412 89
all 20413
imp 20414 89
= 2168 2385
imp 2217 10821
imp 20417 89
imp 20418 89
imp 16259 20419
imp 20420 89
imp 20421 89
imp 20416 20422
imp 20423 89
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
all 20428
imp 20429 89
imp 20430 89
all 20431
imp 20432 89
imp 20433 89
all 20434
imp 20435 89
imp 20415 20436
imp 20437 89
imp 20411 20438
imp 20439 89
= 6683 183
imp 20441 89
all 20442
imp 20443 89
imp 20444 206
= 17376 2091
imp 17404 2527
imp 20447 89
imp 20448 89
imp 7171 20449
imp 20450 89
imp 20451 89
imp 20446 20452
imp 20453 89
imp 20454 89
all 20455
imp 20456 89
imp 20457 89
all 20458
imp 20459 89
imp 20460 89
all 20461
imp 20462 89
imp 20463 89
all 20464
imp 20465 89
imp 1804 20466
imp 20467 89
imp 20445 20468
imp 20469 89
imp 20470 17459
imp 20440 20471
imp 20406 20472
imp 14167 20473
imp 17252 20474
imp 17248 20475
imp 10856 20476
= 246 1970
imp 20478 89
all 20479
imp 20480 89
* 1970 313
+ 20482 0
= 17722 20483
imp 20484 89
all 20485
imp 20486 89
imp 20487 6907
+ 20483 1
= 20489 5284
imp 20490 89
all 20491
imp 20492 89
* 2083 1606
+ 20494 0
+ 20495 127
= 20496 5294
* 3777 2385
+ 20498 0
= 184 20499
imp 20500 89
all 20501
imp 20502 89
imp 20503 1768
all 20504
all 20505
s 20266
* 20507 5
s 20508
= 592 20509
imp 20510 89
all 20511
imp 20512 89
* 1 20509
+ 20514 142
= 17 20515
imp 20516 89
all 20517
imp 20518 89
imp 20519 89
imp 20513 20520
imp 20521 89
imp 20522 89
imp 20506 20523
imp 20524 89
imp 20525 89
imp 1493 20526
imp 20527 89
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 20534 17815
imp 20535 89
imp 20536 89
imp 17772 20537
imp 20538 89
imp 20539 89
imp 20497 20540
imp 20541 89
imp 20542 89
all 20543
imp 20544 89
imp 20545 89
all 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
imp 20551 89
all 20552
imp 20553 89
imp 20493 20554
imp 20555 89
imp 20488 20556
imp 20557 89
= 17712 0
imp 20559 89
all 20560
imp 20561 89
imp 20562 796
= 2 1978
imp 20564 89
all 20565
imp 20566 89
= 2168 2092
imp 17884 4632
imp 20569 89
imp 20570 89
imp 20568 20571
imp 20572 89
imp 20573 89
all 20574
imp 20575 89
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
all 20580
imp 20581 89
imp 20582 89
all 20583
imp 20584 89
imp 20567 20585
imp 20586 89
imp 20563 20587
imp 20588 89
= 5428 313
imp 20590 89
all 20591
imp 20592 89
imp 20593 206
= 695 1748
imp 20595 89
all 20596
imp 20597 89
= 2817 2054
imp 5547 2856
imp 20600 89
imp 20601 89
imp 20599 20602
imp 20603 89
imp 20604 89
all 20605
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
imp 20598 20616
imp 20617 89
imp 20594 20618
imp 20619 89
imp 20620 17946
imp 20589 20621
imp 20558 20622
imp 20481 20623
imp 17716 20624
imp 17711 20625
imp 11046 20626
all 20627
= 246 2091
imp 20629 89
all 20630
imp 20631 89
= 18210 20262
imp 20633 89
all 20634
imp 20635 89
imp 20636 776
+ 20262 1
= 20638 16648
imp 20639 89
all 20640
imp 20641 89
+ 20275 127
= 20643 5603
* 3767 2092
+ 20645 0
= 184 20646
imp 20647 89
all 20648
imp 20649 89
imp 20650 1768
all 20651
all 20652
s 20345
* 20654 5
s 20655
= 592 20656
imp 20657 89
all 20658
imp 20659 89
* 1 20656
+ 20661 142
= 17 20662
imp 20663 89
all 20664
imp 20665 89
imp 20666 89
imp 20660 20667
imp 20668 89
imp 20669 89
imp 20653 20670
imp 20671 89
imp 20672 89
imp 1493 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20681 3202
imp 20682 89
imp 20683 89
imp 18258 20684
imp 20685 89
imp 20686 89
imp 20644 20687
imp 20688 89
imp 20689 89
all 20690
imp 20691 89
imp 20692 89
all 20693
imp 20694 89
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
all 20699
imp 20700 89
imp 20642 20701
imp 20702 89
imp 20637 20703
imp 20704 89
= 18200 0
imp 20706 89
all 20707
imp 20708 89
imp 20709 796
= 2 2420
imp 20711 89
all 20712
imp 20713 89
= 2168 2055
imp 18364 4632
imp 20716 89
imp 20717 89
imp 20715 20718
imp 20719 89
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
all 20727
imp 20728 89
imp 20729 89
all 20730
imp 20731 89
imp 20714 20732
imp 20733 89
imp 20710 20734
imp 20735 89
= 4403 591
imp 20737 89
all 20738
imp 20739 89
imp 20740 206
= 2487 2083
imp 4448 2530
imp 20743 89
imp 20744 89
imp 20742 20745
imp 20746 89
imp 20747 89
all 20748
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
imp 14343 20759
imp 20760 89
imp 20741 20761
imp 20762 89
imp 20763 4480
imp 20736 20764
imp 20705 20765
imp 20632 20766
imp 18204 20767
imp 18199 20768
imp 11293 20769
all 20770
all 20771
= 246 2054
imp 20773 89
all 20774
imp 20775 89
* 2054 591
+ 20777 0
= 18679 20778
imp 20779 89
all 20780
imp 20781 89
imp 20782 776
+ 20778 1
= 20784 5611
imp 20785 89
all 20786
imp 20787 89
* 3759 1808
+ 20789 0
+ 20790 127
= 20791 5286
* 3766 2092
+ 20793 0
= 184 20794
imp 20795 89
all 20796
imp 20797 89
imp 20798 1768
all 20799
all 20800
* 3777 2420
+ 20802 0
s 20803
* 20804 5
s 20805
= 592 20806
imp 20807 89
all 20808
imp 20809 89
* 1 20806
+ 20811 142
= 17 20812
imp 20813 89
all 20814
imp 20815 89
imp 20816 89
imp 20810 20817
imp 20818 89
imp 20819 89
imp 20801 20820
imp 20821 89
imp 20822 89
imp 1493 20823
imp 20824 89
imp 20825 89
all 20826
imp 20827 89
imp 20828 89
all 20829
imp 20830 89
imp 20831 3202
imp 20832 89
imp 20833 89
imp 18729 20834
imp 20835 89
imp 20836 89
imp 20792 20837
imp 20838 89
imp 20839 89
all 20840
imp 20841 89
imp 20842 89
all 20843
imp 20844 89
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
all 20849
imp 20850 89
imp 20788 20851
imp 20852 89
imp 20783 20853
imp 20854 89
= 18670 0
imp 20856 89
all 20857
imp 20858 89
imp 20859 796
= 2 2385
imp 20861 89
all 20862
imp 20863 89
= 2168 3989
imp 18836 4632
imp 20866 89
imp 20867 89
imp 20865 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
imp 20873 89
all 20874
imp 20875 89
imp 20876 89
all 20877
imp 20878 89
imp 20879 89
all 20880
imp 20881 89
imp 20864 20882
imp 20883 89
imp 20860 20884
imp 20885 89
= 3872 591
imp 20887 89
all 20888
imp 20889 89
imp 20890 206
= 2487 2046
imp 3917 2530
imp 20893 89
imp 20894 89
imp 20892 20895
imp 20896 89
imp 20897 89
all 20898
imp 20899 89
imp 20900 89
all 20901
imp 20902 89
imp 20903 89
all 20904
imp 20905 89
imp 20906 89
all 20907
imp 20908 89
imp 4277 20909
imp 20910 89
imp 20891 20911
imp 20912 89
imp 20913 3949
imp 20886 20914
imp 20855 20915
imp 20776 20916
imp 18674 20917
imp 18669 20918
imp 11495 20919
all 20920
all 20921
all 20922
= 1216 2083
imp 20924 89
all 20925
imp 20926 89
= 59 2046
imp 20928 89
all 20929
imp 20930 89
= 1 2083
imp 1221 20932
imp 20931 20933
all 20934
imp 20935 89
imp 20927 20936
imp 20937 89
= 5428 3777
imp 20939 89
all 20940
imp 20941 89
+ 3779 1748
s 20943
+ 20944 1
= 20945 18908
imp 20946 89
all 20947
imp 20948 89
imp 20949 776
= 18914 20943
imp 20951 89
all 20952
imp 20953 89
+ 16786 2054
= 18921 20955
+ 18924 3778
= 184 20957
imp 20958 89
all 20959
imp 20960 89
imp 20961 1768
all 20962
all 20963
+ 17981 3759
s 20965
* 20966 5
s 20967
= 1772 20968
imp 20969 89
all 20970
imp 20971 89
* 1 20968
+ 20973 394
= 17 20974
imp 20975 89
all 20976
imp 20977 89
imp 20978 89
imp 20972 20979
imp 20980 89
imp 20981 89
imp 20964 20982
imp 20983 89
imp 20984 89
imp 1493 20985
imp 20986 89
imp 20987 89
all 20988
imp 20989 89
imp 20990 89
all 20991
imp 20992 89
imp 20993 19002
imp 20994 89
imp 20995 89
imp 20956 20996
imp 20997 89
imp 20998 89
all 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
imp 21007 89
all 21008
imp 21009 89
imp 20954 21010
imp 21011 89
imp 20950 21012
imp 21013 89
imp 5568 19133
imp 21014 21015
imp 18905 21016
imp 20942 21017
all 21018
all 21019
all 21020
all 21021
all 21022
= 2553 2083
imp 21024 89
all 21025
imp 21026 89
= 246 2083
imp 21028 89
all 21029
imp 21030 89
+ 4721 593
s 21032
+ 21033 1
* 2083 591
+ 21035 0
= 21034 21036
imp 21037 89
all 21038
imp 21039 89
imp 21040 776
+ 21036 1
= 21042 21032
imp 21043 89
all 21044
imp 21045 89
* 4309 1808
+ 21047 0
+ 21048 127
+ 14024 1773
= 21049 21050
+ 16786 2055
= 184 21052
imp 21053 89
all 21054
imp 21055 89
imp 21056 1768
all 21057
all 21058
+ 4300 2385
s 21060
* 21061 5
s 21062
= 1772 21063
imp 21064 89
all 21065
imp 21066 89
* 1 21063
+ 21068 394
= 17 21069
imp 21070 89
all 21071
imp 21072 89
imp 21073 89
imp 21067 21074
imp 21075 89
imp 21076 89
imp 21059 21077
imp 21078 89
imp 21079 89
imp 1493 21080
imp 21081 89
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
all 21086
imp 21087 89
* 16785 2092
+ 21089 0
= 184 21090
imp 21091 89
all 21092
imp 21093 89
imp 21094 1768
all 21095
all 21096
* 3767 2420
+ 21098 0
s 21099
* 21100 5
s 21101
= 592 21102
imp 21103 89
all 21104
imp 21105 89
* 1 21102
+ 21107 142
= 17 21108
imp 21109 89
all 21110
imp 21111 89
imp 21112 89
imp 21106 21113
imp 21114 89
imp 21115 89
imp 21097 21116
imp 21117 89
imp 21118 89
imp 1493 21119
imp 21120 89
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
all 21125
imp 21126 89
imp 21127 3202
imp 21128 89
imp 21129 89
imp 21088 21130
imp 21131 89
imp 21132 89
imp 21051 21133
imp 21134 89
imp 21135 89
all 21136
imp 21137 89
imp 21138 89
all 21139
imp 21140 89
imp 21141 89
all 21142
imp 21143 89
imp 21144 89
all 21145
imp 21146 89
imp 21046 21147
imp 21148 89
imp 21041 21149
imp 21150 89
= 16916 591
imp 21152 89
all 21153
imp 21154 89
imp 21155 206
= 2487 3759
imp 16961 2530
imp 21158 89
imp 21159 89
imp 21157 21160
imp 21161 89
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
all 21166
imp 21167 89
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
all 21172
imp 21173 89
imp 3742 21174
imp 21175 89
imp 21156 21176
imp 21177 89
imp 21178 16993
imp 5733 21179
imp 21151 21180
imp 21031 21181
imp 21027 21182
imp 21023 21183
imp 20938 21184
all 21185
all 21186
all 21187
all 21188
= 1216 2046
imp 21190 89
all 21191
imp 21192 89
= 59 3759
imp 21194 89
all 21195
imp 21196 89
= 1 2046
imp 1221 21198
imp 21197 21199
all 21200
imp 21201 89
imp 21193 21202
imp 21203 89
= 5428 3767
imp 21205 89
all 21206
imp 21207 89
+ 16833 1
= 21209 19351
imp 21210 89
all 21211
imp 21212 89
imp 21213 776
= 19357 16832
imp 21215 89
all 21216
imp 21217 89
* 17030 2083
+ 21219 2054
= 19364 21220
* 19367 3777
+ 21222 3778
= 184 21223
imp 21224 89
all 21225
imp 21226 89
imp 21227 1768
all 21228
all 21229
* 18450 4309
+ 21231 3759
s 21232
* 21233 5
s 21234
= 1772 21235
imp 21236 89
all 21237
imp 21238 89
* 1 21235
+ 21240 394
= 17 21241
imp 21242 89
all 21243
imp 21244 89
imp 21245 89
imp 21239 21246
imp 21247 89
imp 21248 89
imp 21230 21249
imp 21250 89
imp 21251 89
imp 1493 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
imp 21260 19447
imp 21261 89
imp 21262 89
imp 21221 21263
imp 21264 89
imp 21265 89
all 21266
imp 21267 89
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
all 21272
imp 21273 89
imp 21274 89
all 21275
imp 21276 89
imp 21218 21277
imp 21278 89
imp 21214 21279
imp 21280 89
imp 4469 19546
imp 5568 21282
imp 21281 21283
imp 19346 21284
imp 21208 21285
all 21286
all 21287
all 21288
all 21289
all 21290
= 2553 2046
imp 21292 89
all 21293
imp 21294 89
= 246 2046
imp 21296 89
all 21297
imp 21298 89
+ 11307 593
s 21300
+ 21301 1
* 2046 591
+ 21303 0
= 21302 21304
imp 21305 89
all 21306
imp 21307 89
imp 21308 776
+ 21304 1
= 21310 21300
imp 21311 89
all 21312
imp 21313 89
* 3778 1808
+ 21315 0
+ 21316 127
+ 11355 1773
= 21317 21318
+ 21219 2055
= 184 21320
imp 21321 89
all 21322
imp 21323 89
imp 21324 1768
all 21325
all 21326
+ 11514 2385
s 21328
* 21329 5
s 21330
= 1772 21331
imp 21332 89
all 21333
imp 21334 89
* 1 21331
+ 21336 394
= 17 21337
imp 21338 89
all 21339
imp 21340 89
imp 21341 89
imp 21335 21342
imp 21343 89
imp 21344 89
imp 21327 21345
imp 21346 89
imp 21347 89
imp 1493 21348
imp 21349 89
imp 21350 89
all 21351
imp 21352 89
imp 21353 89
all 21354
imp 21355 89
* 17030 2092
+ 21357 0
= 184 21358
imp 21359 89
all 21360
imp 21361 89
imp 21362 1768
all 21363
all 21364
* 3766 2420
+ 21366 0
s 21367
* 21368 5
s 21369
= 592 21370
imp 21371 89
all 21372
imp 21373 89
* 1 21370
+ 21375 142
= 17 21376
imp 21377 89
all 21378
imp 21379 89
imp 21380 89
imp 21374 21381
imp 21382 89
imp 21383 89
imp 21365 21384
imp 21385 89
imp 21386 89
imp 1493 21387
imp 21388 89
imp 21389 89
all 21390
imp 21391 89
imp 21392 89
all 21393
imp 21394 89
imp 21395 3202
imp 21396 89
imp 21397 89
imp 21356 21398
imp 21399 89
imp 21400 89
imp 21319 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
imp 21406 89
all 21407
imp 21408 89
imp 21409 89
all 21410
imp 21411 89
imp 21412 89
all 21413
imp 21414 89
imp 21314 21415
imp 21416 89
imp 21309 21417
imp 21418 89
imp 5764 17238
imp 5733 21420
imp 21419 21421
imp 21299 21422
imp 21295 21423
imp 21291 21424
imp 21204 21425
all 21426
all 21427
all 21428
all 21429
all 21430
spec 5777 720 6562
spec 21431 549 21432
spec 21189 542 21433
spec 20923 1 21434
spec 20772 127 21435
spec 20628 17 21436
spec 20477 5 21437
mp 8899 21438 6562
mp 17003 21439 6562
mp 16758 21440 6562
subst 19992 142 0 6562 6562
mp 14003 21441 21442
* 720 208
+ 21444 0
= 20027 1
+ 21444 142
+ 20249 394
+ 20249 1
= 21448 21449
refl 21447
law 21451
subst 21450 142 0 6562 21452
+ 5054 394
= 20027 21454
subst 21455 394 208 6562 20031
subst 21446 21447 21445 21453 21456
subst 20025 4905 21445 21457 20095
mp 20327 21443 21458
subst 20131 142 0 6562 20164
mp 20248 21459 21460
= 6683 5
imp 21462 89
all 21463
imp 21464 89
imp 21465 776
= 8 1540
imp 21467 89
all 21468
imp 21469 89
= 1746 2091
imp 7171 9178
imp 21472 89
imp 21473 89
imp 21471 21474
imp 21475 89
imp 21476 89
all 21477
imp 21478 89
imp 21479 89
all 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
all 21486
imp 21487 89
imp 21470 21488
imp 21489 89
imp 21466 21490
imp 21491 89
= 7 549
imp 21493 89
all 21494
imp 21495 89
imp 21496 776
= 7209 5
imp 21498 89
all 21499
imp 21500 89
= 12029 142
imp 2193 12057
imp 21503 89
imp 21504 89
imp 21502 21505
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
imp 21516 89
all 21517
imp 21518 89
imp 21501 21519
imp 21520 89
imp 21497 21521
imp 21522 89
refl 549
law 21524
subst 21523 549 549 21525 6562
subst 21492 394 208 6562 21526
mp 20214 21461 21527
mp 16580 6562 21528
intro 21529
gen 21530
mp 20178 20180 21531
intro 21532
dne 21533
mp 5062 6562 21534
intro 21535
= 2032 0
imp 21537 89
all 21538
imp 21539 89
imp 21540 206
= 2 549
imp 21542 89
all 21543
imp 21544 89
= 2168 1748
imp 2082 4861
imp 21547 89
imp 21548 89
imp 21546 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
all 21555
imp 21556 89
imp 21557 89
all 21558
imp 21559 89
imp 21560 89
all 21561
imp 21562 89
imp 21545 21563
imp 21564 89
imp 21541 21565
imp 21566 89
= 4125 0
imp 21568 89
all 21569
imp 21570 89
imp 21571 796
= 2 1606
imp 21573 89
all 21574
imp 21575 89
= 2168 1978
imp 4170 4632
imp 21578 89
imp 21579 89
imp 21577 21580
imp 21581 89
imp 21582 89
all 21583
imp 21584 89
imp 21585 89
all 21586
imp 21587 89
imp 21588 89
all 21589
imp 21590 89
imp 21591 89
all 21592
imp 21593 89
imp 21576 21594
imp 21595 89
imp 21572 21596
imp 21597 89
+ 14941 0
= 5270 21599
imp 21600 89
all 21601
imp 21602 89
imp 21603 776
+ 21599 1
= 21605 5268
imp 21606 89
all 21607
imp 21608 89
+ 14958 0
+ 21610 127
= 21611 5284
+ 14961 0
= 184 21613
imp 21614 89
all 21615
imp 21616 89
imp 21617 1768
all 21618
all 21619
s 4760
* 21621 5
s 21622
= 592 21623
imp 21624 89
all 21625
imp 21626 89
* 1 21623
+ 21628 142
= 17 21629
imp 21630 89
all 21631
imp 21632 89
imp 21633 89
imp 21627 21634
imp 21635 89
imp 21636 89
imp 21620 21637
imp 21638 89
imp 21639 89
imp 1493 21640
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
all 21646
imp 21647 89
imp 21648 3202
imp 21649 89
imp 21650 89
imp 5322 21651
imp 21652 89
imp 21653 89
imp 21612 21654
imp 21655 89
imp 21656 89
all 21657
imp 21658 89
imp 21659 89
all 21660
imp 21661 89
imp 21662 89
all 21663
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
imp 21609 21668
imp 21669 89
imp 21604 21670
imp 21671 89
= 16632 4717
imp 21673 89
all 21674
imp 21675 89
imp 21676 1054
+ 4717 1
= 21678 16630
imp 21679 89
all 21680
imp 21681 89
+ 4769 127
= 21683 16648
+ 15149 0
= 184 21685
imp 21686 89
all 21687
imp 21688 89
imp 21689 1768
all 21690
all 21691
+ 3119 0
s 21693
* 21694 5
s 21695
= 592 21696
imp 21697 89
all 21698
imp 21699 89
* 1 21696
+ 21701 142
= 17 21702
imp 21703 89
all 21704
imp 21705 89
imp 21706 89
imp 21700 21707
imp 21708 89
imp 21709 89
imp 21692 21710
imp 21711 89
imp 21712 89
imp 1493 21713
imp 21714 89
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
imp 21721 10821
imp 21722 89
imp 21723 89
imp 16685 21724
imp 21725 89
imp 21726 89
imp 21684 21727
imp 21728 89
imp 21729 89
all 21730
imp 21731 89
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
all 21736
imp 21737 89
imp 21738 89
all 21739
imp 21740 89
imp 21682 21741
imp 21742 89
imp 21677 21743
imp 21744 89
= 6641 0
imp 21746 89
all 21747
imp 21748 89
imp 21749 206
= 2 720
imp 21751 89
all 21752
imp 21753 89
= 2168 1970
imp 7040 4861
imp 21756 89
imp 21757 89
imp 21755 21758
imp 21759 89
imp 21760 89
all 21761
imp 21762 89
imp 21763 89
all 21764
imp 21765 89
imp 21766 89
all 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
imp 21754 21772
imp 21773 89
imp 21750 21774
imp 21775 89
+ 161 7854
= 10643 21777
imp 21778 89
all 21779
imp 21780 89
imp 21781 89
all 21782
imp 21783 89
imp 21776 21784
imp 20248 21785
imp 21745 21786
+ 3116 0
= 17259 21788
imp 21789 89
all 21790
imp 21791 89
imp 21792 2037
+ 21788 1
= 21794 5601
imp 21795 89
all 21796
imp 21797 89
+ 3128 0
+ 21799 127
= 21800 5611
+ 15340 0
= 184 21802
imp 21803 89
all 21804
imp 21805 89
imp 21806 1768
all 21807
all 21808
s 21613
* 21810 5
s 21811
= 592 21812
imp 21813 89
all 21814
imp 21815 89
* 1 21812
+ 21817 142
= 17 21818
imp 21819 89
all 21820
imp 21821 89
imp 21822 89
imp 21816 21823
imp 21824 89
imp 21825 89
imp 21809 21826
imp 21827 89
imp 21828 89
imp 1493 21829
imp 21830 89
imp 21831 89
all 21832
imp 21833 89
imp 21834 89
all 21835
imp 21836 89
imp 21837 2125
imp 21838 89
imp 21839 89
imp 17309 21840
imp 21841 89
imp 21842 89
imp 21801 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
imp 21848 89
all 21849
imp 21850 89
imp 21851 89
all 21852
imp 21853 89
imp 21854 89
all 21855
imp 21856 89
imp 21798 21857
imp 21858 89
imp 21793 21859
imp 21860 89
imp 20410 796
imp 16259 4632
imp 21863 89
imp 21864 89
imp 20416 21865
imp 21866 89
imp 21867 89
all 21868
imp 21869 89
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
all 21874
imp 21875 89
imp 21876 89
all 21877
imp 21878 89
imp 20415 21879
imp 21880 89
imp 21862 21881
imp 21882 89
= 6683 0
imp 21884 89
all 21885
imp 21886 89
imp 21887 206
= 2 1540
imp 21889 89
all 21890
imp 21891 89
= 2168 2091
imp 7171 4861
imp 21894 89
imp 21895 89
imp 21893 21896
imp 21897 89
imp 21898 89
all 21899
imp 21900 89
imp 21901 89
all 21902
imp 21903 89
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
imp 21892 21910
imp 21911 89
imp 21888 21912
imp 21913 89
imp 21914 4230
imp 21883 21915
imp 21861 21916
all 21917
= 17722 21610
imp 21919 89
all 21920
imp 21921 89
imp 21922 776
+ 21610 1
= 21924 5284
imp 21925 89
all 21926
imp 21927 89
+ 4760 127
= 21929 5294
+ 15526 0
= 184 21931
imp 21932 89
all 21933
imp 21934 89
imp 21935 1768
all 21936
all 21937
s 21685
* 21939 5
s 21940
= 592 21941
imp 21942 89
all 21943
imp 21944 89
* 1 21941
+ 21946 142
= 17 21947
imp 21948 89
all 21949
imp 21950 89
imp 21951 89
imp 21945 21952
imp 21953 89
imp 21954 89
imp 21938 21955
imp 21956 89
imp 21957 89
imp 1493 21958
imp 21959 89
imp 21960 89
all 21961
imp 21962 89
imp 21963 89
all 21964
imp 21965 89
imp 21966 3202
imp 21967 89
imp 21968 89
imp 17772 21969
imp 21970 89
imp 21971 89
imp 21930 21972
imp 21973 89
imp 21974 89
all 21975
imp 21976 89
imp 21977 89
all 21978
imp 21979 89
imp 21980 89
all 21981
imp 21982 89
imp 21983 89
all 21984
imp 21985 89
imp 21928 21986
imp 21987 89
imp 21923 21988
imp 21989 89
= 5428 0
imp 21991 89
all 21992
imp 21993 89
imp 21994 206
= 2 1748
imp 21996 89
all 21997
imp 21998 89
= 2168 2054
imp 5547 4861
imp 22001 89
imp 22002 89
imp 22000 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
imp 22008 89
all 22009
imp 22010 89
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
all 22015
imp 22016 89
imp 21999 22017
imp 22018 89
imp 21995 22019
imp 22020 89
imp 22021 14503
imp 20589 22022
imp 21990 22023
all 22024
all 22025
+ 4278 142
s 22027
+ 22028 1
= 22029 4769
imp 22030 89
all 22031
imp 22032 89
imp 22033 776
+ 4769 1
= 22035 22027
imp 22036 89
all 22037
imp 22038 89
+ 21693 127
+ 4297 549
= 22040 22041
+ 4300 2091
= 184 22043
imp 22044 89
all 22045
imp 22046 89
imp 22047 1768
all 22048
all 22049
+ 4310 1748
s 22051
* 22052 5
s 22053
= 1772 22054
imp 22055 89
all 22056
imp 22057 89
* 1 22054
+ 22059 394
= 17 22060
imp 22061 89
all 22062
imp 22063 89
imp 22064 89
imp 22058 22065
imp 22066 89
imp 22067 89
imp 22050 22068
imp 22069 89
imp 22070 89
imp 1493 22071
imp 22072 89
imp 22073 89
all 22074
imp 22075 89
imp 22076 89
all 22077
imp 22078 89
+ 15676 0
= 184 22080
imp 22081 89
all 22082
imp 22083 89
imp 22084 1768
all 22085
all 22086
s 21802
* 22088 5
s 22089
= 592 22090
imp 22091 89
all 22092
imp 22093 89
* 1 22090
+ 22095 142
= 17 22096
imp 22097 89
all 22098
imp 22099 89
imp 22100 89
imp 22094 22101
imp 22102 89
imp 22103 89
imp 22087 22104
imp 22105 89
imp 22106 89
imp 1493 22107
imp 22108 89
imp 22109 89
all 22110
imp 22111 89
imp 22112 89
all 22113
imp 22114 89
imp 22115 3202
imp 22116 89
imp 22117 89
imp 22079 22118
imp 22119 89
imp 22120 89
imp 22042 22121
imp 22122 89
imp 22123 89
all 22124
imp 22125 89
imp 22126 89
all 22127
imp 22128 89
imp 22129 89
all 22130
imp 22131 89
imp 22132 89
all 22133
imp 22134 89
imp 22039 22135
imp 22136 89
imp 22034 22137
imp 22138 89
= 4403 0
imp 22140 89
all 22141
imp 22142 89
imp 22143 206
= 2 1970
imp 22145 89
all 22146
imp 22147 89
= 2168 2083
imp 4448 4861
imp 22150 89
imp 22151 89
imp 22149 22152
imp 22153 89
imp 22154 89
all 22155
imp 22156 89
imp 22157 89
all 22158
imp 22159 89
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
all 22164
imp 22165 89
imp 22148 22166
imp 22167 89
imp 22144 22168
imp 22169 89
imp 22170 4480
imp 4848 22171
imp 22139 22172
all 22173
all 22174
all 22175
s 3748
+ 22177 1
= 22178 21799
imp 22179 89
all 22180
imp 22181 89
imp 22182 776
+ 21799 1
= 22184 3748
imp 22185 89
all 22186
imp 22187 89
+ 21613 127
= 22189 3761
= 1772 3822
imp 22191 89
all 22192
imp 22193 89
+ 3827 394
= 17 22195
imp 22196 89
all 22197
imp 22198 89
imp 22199 89
imp 22194 22200
imp 22201 89
imp 22202 89
imp 3817 22203
imp 22204 89
imp 22205 89
imp 1493 22206
imp 22207 89
imp 22208 89
all 22209
imp 22210 89
imp 22211 89
all 22212
imp 22213 89
+ 15757 0
= 184 22215
imp 22216 89
all 22217
imp 22218 89
imp 22219 1768
all 22220
all 22221
s 21931
* 22223 5
s 22224
= 592 22225
imp 22226 89
all 22227
imp 22228 89
* 1 22225
+ 22230 142
= 17 22231
imp 22232 89
all 22233
imp 22234 89
imp 22235 89
imp 22229 22236
imp 22237 89
imp 22238 89
imp 22222 22239
imp 22240 89
imp 22241 89
imp 1493 22242
imp 22243 89
imp 22244 89
all 22245
imp 22246 89
imp 22247 89
all 22248
imp 22249 89
imp 22250 3202
imp 22251 89
imp 22252 89
imp 22214 22253
imp 22254 89
imp 22255 89
imp 22190 22256
imp 22257 89
imp 22258 89
all 22259
imp 22260 89
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
all 22265
imp 22266 89
imp 22267 89
all 22268
imp 22269 89
imp 22188 22270
imp 22271 89
imp 22183 22272
imp 22273 89
imp 4882 3949
imp 4848 22275
imp 22274 22276
all 22277
all 22278
all 22279
all 22280
spec 4890 549 6562
spec 22281 542 22282
spec 22176 593 22283
spec 22026 17 22284
spec 21918 5 22285
spec 21787 1 22286
= 16632 5
imp 22288 89
all 22289
imp 22290 89
imp 22291 1054
= 8 16630
imp 22293 89
all 22294
imp 22295 89
= 1746 16648
imp 16685 20110
imp 22298 89
imp 22299 89
imp 22297 22300
imp 22301 89
imp 22302 89
all 22303
imp 22304 89
imp 22305 89
all 22306
imp 22307 89
imp 22308 89
all 22309
imp 22310 89
imp 22311 89
all 22312
imp 22313 89
imp 22296 22314
imp 22315 89
imp 22292 22316
imp 22317 89
* 549 142
+ 22319 127
+ 3097 0
= 4905 1
+ 3097 127
+ 14941 142
+ 14941 1
= 22324 22325
refl 22323
law 22327
subst 22326 127 0 6562 22328
+ 3368 142
= 4905 22330
refl 22320
law 22332
subst 22331 142 0 6562 22333
subst 22322 22323 22321 22329 22334
= 7 20027
imp 22336 89
all 22337
imp 22338 89
imp 22339 1054
+ 20027 1
= 22341 5
imp 22342 89
all 22343
imp 22344 89
+ 16645 720
+ 22346 127
= 22347 142
+ 16686 2054
= 184 22349
imp 22350 89
all 22351
imp 22352 89
imp 22353 1768
all 22354
all 22355
+ 16695 1970
s 22357
* 22358 5
s 22359
= 592 22360
imp 22361 89
all 22362
imp 22363 89
* 1 22360
+ 22365 142
= 17 22366
imp 22367 89
all 22368
imp 22369 89
imp 22370 89
imp 22364 22371
imp 22372 89
imp 22373 89
imp 22356 22374
imp 22375 89
imp 22376 89
imp 1493 22377
imp 22378 89
imp 22379 89
all 22380
imp 22381 89
imp 22382 89
all 22383
imp 22384 89
imp 22385 10821
imp 22386 89
imp 22387 89
imp 2193 22388
imp 22389 89
imp 22390 89
imp 22348 22391
imp 22392 89
imp 22393 89
all 22394
imp 22395 89
imp 22396 89
all 22397
imp 22398 89
imp 22399 89
all 22400
imp 22401 89
imp 22402 89
all 22403
imp 22404 89
imp 22345 22405
imp 22406 89
imp 22340 22407
imp 22408 89
refl 5582
law 22410
subst 22409 5582 5582 22411 6562
subst 22318 22320 22321 22335 22412
mp 21672 22287 22413
= 14852 5
imp 22415 89
all 22416
imp 22417 89
imp 22418 776
= 8 1808
imp 22420 89
all 22421
imp 22422 89
= 1746 2420
imp 14897 9178
imp 22425 89
imp 22426 89
imp 22424 22427
imp 22428 89
imp 22429 89
all 22430
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
imp 22438 89
all 22439
imp 22440 89
imp 22423 22441
imp 22442 89
imp 22419 22443
imp 22444 89
imp 1010 776
= 3292 142
imp 2193 10164
imp 22448 89
imp 22449 89
imp 22447 22450
imp 22451 89
imp 22452 89
all 22453
imp 22454 89
imp 22455 89
all 22456
imp 22457 89
imp 22458 89
all 22459
imp 22460 89
imp 22461 89
all 22462
imp 22463 89
imp 9383 22464
imp 22465 89
imp 22446 22466
imp 22467 89
refl 593
law 22469
subst 22468 593 593 22470 6562
subst 22445 127 0 6562 22471
mp 21598 22414 22472
= 6641 5
imp 22474 89
all 22475
imp 22476 89
imp 22477 796
= 8 720
imp 22479 89
all 22480
imp 22481 89
= 1746 1970
imp 1835 2453
imp 22484 89
imp 22485 89
imp 7040 22486
imp 22487 89
imp 22488 89
imp 22483 22489
imp 22490 89
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
all 22495
imp 22496 89
imp 22497 89
all 22498
imp 22499 89
imp 22500 89
all 22501
imp 22502 89
imp 22482 22503
imp 22504 89
imp 22478 22505
imp 22506 89
imp 20135 796
imp 2193 10191
imp 22509 89
imp 22510 89
imp 20137 22511
imp 22512 89
imp 22513 89
all 22514
imp 22515 89
imp 22516 89
all 22517
imp 22518 89
imp 22519 89
all 22520
imp 22521 89
imp 22522 89
all 22523
imp 22524 89
imp 6798 22525
imp 22526 89
imp 22508 22527
imp 22528 89
refl 542
law 22530
subst 22529 542 542 22531 6562
subst 22507 142 0 6562 22532
mp 21567 22473 22533
mp 5062 6562 22534
intro 22535
mp 6621 21536 22536
intro 22537
dne 22538
mp 5062 6562 22539
intro 22540
mp 6344 20175 22541
intro 22542
dne 22543
intro 22544
intro 22545
intro 22546
intro 22547
intro 22548
gen 22549
gen 22550
gen 22551
gen 22552
gen 22553
intro 22554
intro 22555
gen 22556
gen 22557
gen 22558
mp 5854 16567 22559
intro 22560
= 549 208
imp 22562 89
all 22563
spec 213 542 6562
= 0 542
spec 7887 542 7888
mp 3964 22567 9248
subst 3728 542 0 6562 22531
mp 22566 22568 22569
intro 22570
mp 6982 22565 22571
+ 1001 5054
= 15109 22573
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
all 22578
imp 22579 89
s 4719
+ 22581 1
+ 16633 17
= 22582 22583
imp 22584 89
all 22585
imp 22586 89
imp 22587 206
+ 22583 1
= 22589 4719
imp 22590 89
all 22591
imp 22592 89
+ 16645 394
+ 22594 127
= 22595 4730
= 184 16783
imp 22597 89
all 22598
imp 22599 89
imp 22600 1768
all 22601
all 22602
* 17012 5
s 22604
= 1772 22605
imp 22606 89
all 22607
imp 22608 89
* 1 22605
+ 22610 394
= 17 22611
imp 22612 89
all 22613
imp 22614 89
imp 22615 89
imp 22609 22616
imp 22617 89
imp 22618 89
imp 22603 22619
imp 22620 89
imp 22621 89
imp 1493 22622
imp 22623 89
imp 22624 89
all 22625
imp 22626 89
imp 22627 89
all 22628
imp 22629 89
+ 16686 1748
= 184 22631
imp 22632 89
all 22633
imp 22634 89
imp 22635 1768
all 22636
all 22637
+ 16695 720
s 22639
* 22640 5
s 22641
= 592 22642
imp 22643 89
all 22644
imp 22645 89
* 1 22642
+ 22647 142
= 17 22648
imp 22649 89
all 22650
imp 22651 89
imp 22652 89
imp 22646 22653
imp 22654 89
imp 22655 89
imp 22638 22656
imp 22657 89
imp 22658 89
imp 1493 22659
imp 22660 89
imp 22661 89
all 22662
imp 22663 89
imp 22664 89
all 22665
imp 22666 89
imp 22667 2527
imp 22668 89
imp 22669 89
imp 22630 22670
imp 22671 89
imp 22672 89
imp 22596 22673
imp 22674 89
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
all 22679
imp 22680 89
imp 22681 89
all 22682
imp 22683 89
imp 22684 89
all 22685
imp 22686 89
imp 22593 22687
imp 22688 89
imp 22588 22689
imp 22690 89
imp 22691 89
all 22692
+ 5600 720
s 22694
+ 22695 1
= 22696 17
imp 22697 89
all 22698
imp 22699 89
imp 22700 206
= 25 22694
imp 22702 89
all 22703
imp 22704 89
= 1968 5149
= 184 5453
imp 22707 89
all 22708
imp 22709 89
imp 22710 1768
all 22711
all 22712
* 17474 5
s 22714
= 1772 22715
imp 22716 89
all 22717
imp 22718 89
* 1 22715
+ 22720 394
= 17 22721
imp 22722 89
all 22723
imp 22724 89
imp 22725 89
imp 22719 22726
imp 22727 89
imp 22728 89
imp 22713 22729
imp 22730 89
imp 22731 89
imp 1493 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
imp 22740 2644
imp 22741 89
imp 22742 89
imp 22706 22743
imp 22744 89
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 22754 89
all 22755
imp 22756 89
imp 22705 22757
imp 22758 89
imp 22701 22759
imp 22760 89
imp 22761 89
all 22762
imp 22763 89
+ 22319 1
+ 4207 394
spec 2946 22766 6562
spec 22764 22765 22767
+ 4212 7854
= 15304 22769
imp 22770 89
all 22771
imp 22772 89
imp 22773 89
all 22774
imp 22775 89
= 22696 5598
imp 22777 89
all 22778
imp 22779 89
imp 22780 206
+ 5598 1
= 22782 22694
imp 22783 89
all 22784
imp 22785 89
+ 5650 127
= 22787 5149
* 3778 7144
+ 22789 0
= 184 22790
imp 22791 89
all 22792
imp 22793 89
imp 22794 1768
all 22795
all 22796
* 3759 2055
+ 22798 0
s 22799
* 22800 5
s 22801
= 592 22802
imp 22803 89
all 22804
imp 22805 89
* 1 22802
+ 22807 142
= 17 22808
imp 22809 89
all 22810
imp 22811 89
imp 22812 89
imp 22806 22813
imp 22814 89
imp 22815 89
imp 22797 22816
imp 22817 89
imp 22818 89
imp 1493 22819
imp 22820 89
imp 22821 89
all 22822
imp 22823 89
imp 22824 89
all 22825
imp 22826 89
imp 22827 2527
imp 22828 89
imp 22829 89
imp 22740 22830
imp 22831 89
imp 22832 89
imp 22788 22833
imp 22834 89
imp 22835 89
all 22836
imp 22837 89
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
all 22842
imp 22843 89
imp 22844 89
all 22845
imp 22846 89
imp 22786 22847
imp 22848 89
imp 22781 22849
imp 22850 89
imp 22851 89
all 22852
s 4920
+ 22854 1
= 22855 17
imp 22856 89
all 22857
imp 22858 89
imp 22859 206
= 25 4920
imp 22861 89
all 22862
imp 22863 89
= 1968 4722
= 184 5170
imp 22866 89
all 22867
imp 22868 89
imp 22869 1768
all 22870
all 22871
* 17962 5
s 22873
= 1772 22874
imp 22875 89
all 22876
imp 22877 89
* 1 22874
+ 22879 394
= 17 22880
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
imp 22878 22885
imp 22886 89
imp 22887 89
imp 22872 22888
imp 22889 89
imp 22890 89
imp 1493 22891
imp 22892 89
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
imp 22899 2644
imp 22900 89
imp 22901 89
imp 22865 22902
imp 22903 89
imp 22904 89
all 22905
imp 22906 89
imp 22907 89
all 22908
imp 22909 89
imp 22910 89
all 22911
imp 22912 89
imp 22913 89
all 22914
imp 22915 89
imp 22864 22916
imp 22917 89
imp 22860 22918
imp 22919 89
imp 22920 89
all 22921
imp 22922 89
* 720 593
+ 22924 0
spec 2946 4901 6562
spec 22923 22925 22926
+ 4700 4213
= 4211 22928
imp 22929 89
all 22930
imp 22931 89
imp 22932 89
all 22933
imp 22934 89
= 6683 142
imp 22936 89
all 22937
imp 22938 89
imp 22939 206
= 143 1540
imp 22941 89
all 22942
imp 22943 89
= 2376 2091
imp 7171 3637
imp 22946 89
imp 22947 89
imp 22945 22948
imp 22949 89
imp 22950 89
all 22951
imp 22952 89
imp 22953 89
all 22954
imp 22955 89
imp 22956 89
all 22957
imp 22958 89
imp 22959 89
all 22960
imp 22961 89
imp 22944 22962
imp 22963 89
imp 22940 22964
imp 22965 89
imp 22966 89
all 22967
imp 7420 89
all 22969
imp 22970 89
spec 2946 549 6562
spec 22971 17 22972
+ 720 8711
+ 4207 8713
= 22974 22975
imp 22976 89
all 22977
imp 22978 89
imp 22979 89
all 22980
imp 22981 89
imp 22021 89
all 22983
= 4403 17
imp 22985 89
all 22986
imp 22987 89
imp 22988 206
= 25 1970
imp 22990 89
all 22991
imp 22992 89
= 1968 2083
imp 4448 2644
imp 22995 89
imp 22996 89
imp 22994 22997
imp 22998 89
imp 22999 89
all 23000
imp 23001 89
imp 23002 89
all 23003
imp 23004 89
imp 23005 89
all 23006
imp 23007 89
imp 23008 89
all 23009
imp 23010 89
imp 22993 23011
imp 23012 89
imp 22989 23013
imp 23014 89
imp 23015 89
all 23016
imp 23017 89
spec 2946 720 6562
spec 23018 0 23019
+ 1540 4470
+ 4900 4472
= 23021 23022
imp 23023 89
all 23024
imp 23025 89
imp 23026 89
all 23027
imp 23028 89
imp 18888 89
all 23030
= 16916 17
imp 23032 89
all 23033
imp 23034 89
imp 23035 206
= 25 2054
imp 23037 89
all 23038
imp 23039 89
= 1968 3759
imp 16961 2644
imp 23042 89
imp 23043 89
imp 23041 23044
imp 23045 89
imp 23046 89
all 23047
imp 23048 89
imp 23049 89
all 23050
imp 23051 89
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
all 23056
imp 23057 89
imp 23040 23058
imp 23059 89
imp 23036 23060
imp 23061 89
imp 23062 89
all 23063
imp 23064 89
spec 2946 1748 6562
spec 23065 720 23066
+ 1748 3939
+ 4232 3941
= 23068 23069
imp 23070 89
all 23071
imp 23072 89
imp 23073 89
all 23074
imp 23075 89
+ 394 3939
+ 8769 3941
= 23077 23078
imp 23079 89
all 23080
imp 23081 89
imp 23082 89
all 23083
imp 23084 89
+ 542 3939
+ 161 3941
= 23086 23087
imp 23088 89
all 23089
imp 23090 89
imp 23091 89
all 23092
imp 23093 89
+ 70 3045
= 4207 23095
= 720 1746
= 1540 2595
+ 163 70
= 4900 23099
+ 549 16983
+ 5862 16985
= 23101 23102
imp 23103 89
all 23104
imp 23105 89
imp 23106 89
all 23107
imp 23108 89
+ 542 16983
+ 161 16985
= 23110 23111
imp 23112 89
all 23113
imp 23114 89
imp 23115 89
all 23116
imp 23117 89
+ 1970 16983
+ 5600 16985
= 23119 23120
imp 23121 89
all 23122
imp 23123 89
imp 23124 89
all 23125
imp 23126 89
imp 23118 23127
imp 23109 23128
imp 23100 23129
imp 23098 23130
+ 542 394
= 1748 23132
+ 161 59
= 4232 23134
+ 720 17228
+ 13621 17230
= 23136 23137
imp 23138 89
all 23139
imp 23140 89
imp 23141 89
all 23142
imp 23143 89
+ 549 17228
= 23145 17231
imp 23146 89
all 23147
imp 23148 89
imp 23149 89
all 23150
imp 23151 89
+ 2091 17228
+ 4919 17230
= 23153 23154
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
all 23159
imp 23160 89
imp 23152 23161
imp 23144 23162
imp 23135 23163
imp 23133 23164
all 23165
+ 549 542
= 1970 23167
+ 17451 59
= 5600 23169
+ 1540 17691
+ 22319 17693
= 23171 23172
imp 23173 89
all 23174
imp 23175 89
imp 23176 89
all 23177
imp 23178 89
+ 720 17691
= 23180 17694
imp 23181 89
all 23182
imp 23183 89
imp 23184 89
all 23185
imp 23186 89
+ 2054 17691
+ 4278 17693
= 23188 23189
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
all 23194
imp 23195 89
imp 23187 23196
imp 23179 23197
imp 23170 23198
imp 23168 23199
all 23200
all 23201
+ 720 549
= 2091 23203
= 4919 4208
+ 1748 18179
+ 4212 18181
= 23206 23207
imp 23208 89
all 23209
imp 23210 89
imp 23211 89
all 23212
imp 23213 89
+ 1540 18179
= 23215 18182
imp 23216 89
all 23217
imp 23218 89
imp 23219 89
all 23220
imp 23221 89
+ 2083 18179
+ 3743 18181
= 23223 23224
imp 23225 89
all 23226
imp 23227 89
imp 23228 89
all 23229
imp 23230 89
imp 23222 23231
imp 23214 23232
imp 23205 23233
imp 23204 23234
all 23235
all 23236
all 23237
+ 1540 142
= 2054 23239
= 4278 4208
+ 1970 18649
+ 4212 18651
= 23242 23243
imp 23244 89
all 23245
imp 23246 89
imp 23247 89
all 23248
imp 23249 89
+ 542 18649
= 23251 18652
imp 23252 89
all 23253
imp 23254 89
imp 23255 89
all 23256
imp 23257 89
+ 2046 18649
+ 4721 18651
= 23259 23260
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
imp 23258 23267
imp 23250 23268
imp 23241 23269
imp 23240 23270
all 23271
all 23272
all 23273
all 23274
= 2083 2595
= 3743 4208
+ 549 19122
+ 4212 19124
= 23278 23279
imp 23280 89
all 23281
imp 23282 89
imp 23283 89
all 23284
imp 23285 89
+ 542 19122
= 23287 19125
imp 23288 89
all 23289
imp 23290 89
imp 23291 89
all 23292
imp 23293 89
+ 3759 19122
+ 4297 19124
= 23295 23296
imp 23297 89
all 23298
imp 23299 89
imp 23300 89
all 23301
imp 23302 89
imp 23294 23303
imp 23286 23304
imp 23277 23305
imp 23276 23306
all 23307
all 23308
all 23309
all 23310
all 23311
= 2046 2595
* 2083 542
= 23314 4208
+ 549 19536
+ 4212 19538
= 23316 23317
imp 23318 89
all 23319
imp 23320 89
imp 23321 89
all 23322
imp 23323 89
+ 542 19536
= 23325 19539
imp 23326 89
all 23327
imp 23328 89
imp 23329 89
all 23330
imp 23331 89
+ 4309 19536
+ 3760 19538
= 23333 23334
imp 23335 89
all 23336
imp 23337 89
imp 23338 89
all 23339
imp 23340 89
imp 23332 23341
imp 23324 23342
imp 23315 23343
imp 23313 23344
all 23345
all 23346
all 23347
all 23348
all 23349
all 23350
= 3759 2595
+ 549 19823
+ 4212 19825
= 23353 23354
imp 23355 89
all 23356
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
+ 542 19823
= 23362 19826
imp 23363 89
all 23364
imp 23365 89
imp 23366 89
all 23367
imp 23368 89
+ 3778 19823
+ 4232 19825
= 23370 23371
imp 23372 89
all 23373
imp 23374 89
imp 23375 89
all 23376
imp 23377 89
imp 23369 23378
imp 23361 23379
imp 4209 23380
imp 23352 23381
all 23382
all 23383
all 23384
all 23385
all 23386
all 23387
all 23388
* 17030 5
+ 549 23390
* 17030 1
+ 4212 23392
= 23391 23393
imp 23394 89
all 23395
imp 23396 89
imp 23397 89
all 23398
imp 23399 89
+ 542 23390
+ 378 23392
= 23401 23402
imp 23403 89
all 23404
imp 23405 89
imp 23406 89
all 23407
imp 23408 89
+ 1748 23390
+ 4232 23392
= 23410 23411
imp 23412 89
all 23413
imp 23414 89
imp 23415 89
all 23416
imp 23417 89
imp 23409 23418
imp 23400 23419
imp 4209 23420
imp 4206 23421
all 23422
all 23423
all 23424
all 23425
all 23426
all 23427
all 23428
all 23429
spec 4253 2091 6562
spec 23430 720 23431
spec 23389 549 23432
spec 23351 542 23433
spec 23312 142 23434
spec 23275 127 23435
spec 23238 17 23436
spec 23202 1 23437
spec 23166 5 23438
spec 23131 542 23439
+ 16395 542
s 23441
= 5151 23442
imp 23443 89
all 23444
imp 23445 89
imp 23446 1054
+ 23442 1
= 23448 5149
imp 23449 89
all 23450
imp 23451 89
+ 4958 1540
s 23453
+ 23454 127
= 23455 4922
+ 18730 2083
s 23457
= 184 23458
imp 23459 89
all 23460
imp 23461 89
imp 23462 1768
all 23463
all 23464
+ 17773 2091
s 23466
s 23467
* 23468 5
s 23469
= 592 23470
imp 23471 89
all 23472
imp 23473 89
* 1 23470
+ 23475 142
= 17 23476
imp 23477 89
all 23478
imp 23479 89
imp 23480 89
imp 23474 23481
imp 23482 89
imp 23483 89
imp 23465 23484
imp 23485 89
imp 23486 89
imp 1493 23487
imp 23488 89
imp 23489 89
all 23490
imp 23491 89
imp 23492 89
all 23493
imp 23494 89
imp 23495 10821
imp 23496 89
imp 23497 89
imp 5198 23498
imp 23499 89
imp 23500 89
imp 23456 23501
imp 23502 89
imp 23503 89
all 23504
imp 23505 89
imp 23506 89
all 23507
imp 23508 89
imp 23509 89
all 23510
imp 23511 89
imp 23512 89
all 23513
imp 23514 89
imp 23452 23515
imp 23516 89
imp 23447 23517
imp 23518 89
= 5151 23441
imp 23520 89
all 23521
imp 23522 89
imp 23523 2037
+ 23441 1
= 23525 5149
imp 23526 89
all 23527
imp 23528 89
+ 23453 127
= 23530 4922
= 184 23457
imp 23532 89
all 23533
imp 23534 89
imp 23535 1768
all 23536
all 23537
* 23467 5
s 23539
= 592 23540
imp 23541 89
all 23542
imp 23543 89
* 1 23540
+ 23545 142
= 17 23546
imp 23547 89
all 23548
imp 23549 89
imp 23550 89
imp 23544 23551
imp 23552 89
imp 23553 89
imp 23538 23554
imp 23555 89
imp 23556 89
imp 1493 23557
imp 23558 89
imp 23559 89
all 23560
imp 23561 89
imp 23562 89
all 23563
imp 23564 89
imp 23565 2125
imp 23566 89
imp 23567 89
imp 5198 23568
imp 23569 89
imp 23570 89
imp 23531 23571
imp 23572 89
imp 23573 89
all 23574
imp 23575 89
imp 23576 89
all 23577
imp 23578 89
imp 23579 89
all 23580
imp 23581 89
imp 23582 89
all 23583
imp 23584 89
imp 23529 23585
imp 23586 89
imp 23524 23587
imp 23588 89
s 5150
+ 23590 1
= 23591 23442
imp 23592 89
all 23593
imp 23594 89
imp 23595 9068
= 23448 5150
imp 23597 89
all 23598
imp 23599 89
= 23455 17474
= 184 17040
imp 23602 89
all 23603
imp 23604 89
imp 23605 1768
all 23606
all 23607
s 5171
* 23609 5
s 23610
= 1772 23611
imp 23612 89
all 23613
imp 23614 89
* 1 23611
+ 23616 394
= 17 23617
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
imp 23615 23622
imp 23623 89
imp 23624 89
imp 23608 23625
imp 23626 89
imp 23627 89
imp 1493 23628
imp 23629 89
imp 23630 89
all 23631
imp 23632 89
imp 23633 89
all 23634
imp 23635 89
* 59 2091
= 23637 17
imp 23638 89
imp 1869 23639
imp 23640 89
imp 23641 89
imp 23495 23642
imp 23643 89
imp 23644 89
imp 23636 23645
imp 23646 89
imp 23647 89
imp 23601 23648
imp 23649 89
imp 23650 89
all 23651
imp 23652 89
imp 23653 89
all 23654
imp 23655 89
imp 23656 89
all 23657
imp 23658 89
imp 23659 89
all 23660
imp 23661 89
imp 23600 23662
imp 23663 89
imp 23596 23664
imp 23665 89
s 4930
+ 23667 1
+ 4967 549
s 23669
= 23668 23670
imp 23671 89
all 23672
imp 23673 89
= 1540 0
imp 23674 23675
+ 23670 1
= 23677 4930
imp 23678 89
all 23679
imp 23680 89
s 22631
+ 23682 127
= 23683 17962
= 184 17502
imp 23685 89
all 23686
imp 23687 89
imp 23688 1768
all 23689
all 23690
s 16795
* 23692 5
s 23693
= 1772 23694
imp 23695 89
all 23696
imp 23697 89
* 1 23694
+ 23699 394
= 17 23700
imp 23701 89
all 23702
imp 23703 89
imp 23704 89
imp 23698 23705
imp 23706 89
imp 23707 89
imp 23691 23708
imp 23709 89
imp 23710 89
imp 1493 23711
imp 23712 89
imp 23713 89
all 23714
imp 23715 89
imp 23716 89
all 23717
imp 23718 89
* 16785 3777
+ 23720 2046
s 23721
= 184 23722
imp 23723 89
all 23724
imp 23725 89
imp 23726 1768
all 23727
all 23728
+ 18259 2054
s 23730
s 23731
* 23732 5
s 23733
= 592 23734
imp 23735 89
all 23736
imp 23737 89
* 1 23734
+ 23739 142
= 17 23740
imp 23741 89
all 23742
imp 23743 89
imp 23744 89
imp 23738 23745
imp 23746 89
imp 23747 89
imp 23729 23748
imp 23749 89
imp 23750 89
imp 1493 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
all 23757
imp 23758 89
* 59 2054
= 23760 17
imp 23761 89
imp 1869 23762
imp 23763 89
imp 23764 89
imp 23759 23765
imp 23766 89
imp 23767 89
imp 23719 23768
imp 23769 89
imp 23770 89
imp 23684 23771
imp 23772 89
imp 23773 89
all 23774
imp 23775 89
imp 23776 89
all 23777
imp 23778 89
imp 23779 89
all 23780
imp 23781 89
imp 23782 89
all 23783
imp 23784 89
imp 23681 23785
imp 23786 89
imp 23676 23787
imp 23788 89
= 16767 23669
imp 23790 89
all 23791
imp 23792 89
imp 23793 6907
+ 23669 1
= 23795 4722
imp 23796 89
all 23797
imp 23798 89
+ 22631 127
= 23800 16783
= 184 23721
imp 23802 89
all 23803
imp 23804 89
imp 23805 1768
all 23806
all 23807
* 23731 5
s 23809
= 592 23810
imp 23811 89
all 23812
imp 23813 89
* 1 23810
+ 23815 142
= 17 23816
imp 23817 89
all 23818
imp 23819 89
imp 23820 89
imp 23814 23821
imp 23822 89
imp 23823 89
imp 23808 23824
imp 23825 89
imp 23826 89
imp 1493 23827
imp 23828 89
imp 23829 89
all 23830
imp 23831 89
imp 23832 89
all 23833
imp 23834 89
imp 23835 17815
imp 23836 89
imp 23837 89
imp 16822 23838
imp 23839 89
imp 23840 89
imp 23801 23841
imp 23842 89
imp 23843 89
all 23844
imp 23845 89
imp 23846 89
all 23847
imp 23848 89
imp 23849 89
all 23850
imp 23851 89
imp 23852 89
all 23853
imp 23854 89
imp 23799 23855
imp 23856 89
imp 23794 23857
imp 23858 89
= 16767 23670
imp 23860 89
all 23861
imp 23862 89
imp 23863 206
= 23677 4722
imp 23865 89
all 23866
imp 23867 89
= 23683 16783
imp 23759 2527
imp 23870 89
imp 23871 89
imp 16822 23872
imp 23873 89
imp 23874 89
imp 23869 23875
imp 23876 89
imp 23877 89
all 23878
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
imp 23883 89
all 23884
imp 23885 89
imp 23886 89
all 23887
imp 23888 89
imp 23868 23889
imp 23890 89
imp 23864 23891
imp 23892 89
= 1540 3287
imp 23893 23894
imp 23859 23895
imp 23789 23896
s 17012
+ 23898 1
= 23899 22640
imp 23900 89
all 23901
imp 23902 89
= 1748 0
imp 23903 23904
+ 22640 1
= 23906 17012
imp 23907 89
all 23908
imp 23909 89
+ 16398 1970
s 23911
+ 23912 127
= 23913 5454
= 184 17990
imp 23915 89
all 23916
imp 23917 89
imp 23918 1768
all 23919
all 23920
s 17040
* 23922 5
s 23923
= 1772 23924
imp 23925 89
all 23926
imp 23927 89
* 1 23924
+ 23929 394
= 17 23930
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
imp 23928 23935
imp 23936 89
imp 23937 89
imp 23921 23938
imp 23939 89
imp 23940 89
imp 1493 23941
imp 23942 89
imp 23943 89
all 23944
imp 23945 89
imp 23946 89
all 23947
imp 23948 89
* 17030 3767
+ 23950 3759
s 23951
= 184 23952
imp 23953 89
all 23954
imp 23955 89
imp 23956 1768
all 23957
all 23958
s 23458
* 23960 5
s 23961
= 592 23962
imp 23963 89
all 23964
imp 23965 89
* 1 23962
+ 23967 142
= 17 23968
imp 23969 89
all 23970
imp 23971 89
imp 23972 89
imp 23966 23973
imp 23974 89
imp 23975 89
imp 23959 23976
imp 23977 89
imp 23978 89
imp 1493 23979
imp 23980 89
imp 23981 89
all 23982
imp 23983 89
imp 23984 89
all 23985
imp 23986 89
* 59 2083
= 23988 17
imp 23989 89
imp 1869 23990
imp 23991 89
imp 23992 89
imp 23987 23993
imp 23994 89
imp 23995 89
imp 23949 23996
imp 23997 89
imp 23998 89
imp 23914 23999
imp 24000 89
imp 24001 89
all 24002
imp 24003 89
imp 24004 89
all 24005
imp 24006 89
imp 24007 89
all 24008
imp 24009 89
imp 24010 89
all 24011
imp 24012 89
imp 23910 24013
imp 24014 89
imp 23905 24015
imp 24016 89
= 17013 22639
imp 24018 89
all 24019
imp 24020 89
imp 24021 796
+ 22639 1
= 24023 5443
imp 24024 89
all 24025
imp 24026 89
+ 23911 127
= 24028 5453
= 184 23951
imp 24030 89
all 24031
imp 24032 89
imp 24033 1768
all 24034
all 24035
* 23458 5
s 24037
= 592 24038
imp 24039 89
all 24040
imp 24041 89
* 1 24038
+ 24043 142
= 17 24044
imp 24045 89
all 24046
imp 24047 89
imp 24048 89
imp 24042 24049
imp 24050 89
imp 24051 89
imp 24036 24052
imp 24053 89
imp 24054 89
imp 1493 24055
imp 24056 89
imp 24057 89
all 24058
imp 24059 89
imp 24060 89
all 24061
imp 24062 89
imp 24063 2453
imp 24064 89
imp 24065 89
imp 17067 24066
imp 24067 89
imp 24068 89
imp 24029 24069
imp 24070 89
imp 24071 89
all 24072
imp 24073 89
imp 24074 89
all 24075
imp 24076 89
imp 24077 89
all 24078
imp 24079 89
imp 24080 89
all 24081
imp 24082 89
imp 24027 24083
imp 24084 89
imp 24022 24085
imp 24086 89
= 17013 22640
imp 24088 89
all 24089
imp 24090 89
imp 24091 206
= 23906 5443
imp 24093 89
all 24094
imp 24095 89
= 23913 5453
imp 23987 2527
imp 24098 89
imp 24099 89
imp 17067 24100
imp 24101 89
imp 24102 89
imp 24097 24103
imp 24104 89
imp 24105 89
all 24106
imp 24107 89
imp 24108 89
all 24109
imp 24110 89
imp 24111 89
all 24112
imp 24113 89
imp 24114 89
all 24115
imp 24116 89
imp 24096 24117
imp 24118 89
imp 24092 24119
imp 24120 89
= 1748 8
imp 24121 24122
imp 24087 24123
imp 24017 24124
all 24125
s 17474
+ 24127 1
= 24128 23454
imp 24129 89
all 24130
imp 24131 89
imp 24132 776
+ 23454 1
= 24134 17474
imp 24135 89
all 24136
imp 24137 89
+ 23467 127
= 24139 5171
= 184 18460
imp 24141 89
all 24142
imp 24143 89
imp 24144 1768
all 24145
all 24146
s 17502
* 24148 5
s 24149
= 1772 24150
imp 24151 89
all 24152
imp 24153 89
* 1 24150
+ 24155 394
= 17 24156
imp 24157 89
all 24158
imp 24159 89
imp 24160 89
imp 24154 24161
imp 24162 89
imp 24163 89
imp 24147 24164
imp 24165 89
imp 24166 89
imp 1493 24167
imp 24168 89
imp 24169 89
all 24170
imp 24171 89
imp 24172 89
all 24173
imp 24174 89
* 17492 3766
+ 24176 4309
s 24177
= 184 24178
imp 24179 89
all 24180
imp 24181 89
imp 24182 1768
all 24183
all 24184
s 23722
* 24186 5
s 24187
= 592 24188
imp 24189 89
all 24190
imp 24191 89
* 1 24188
+ 24193 142
= 17 24194
imp 24195 89
all 24196
imp 24197 89
imp 24198 89
imp 24192 24199
imp 24200 89
imp 24201 89
imp 24185 24202
imp 24203 89
imp 24204 89
imp 1493 24205
imp 24206 89
imp 24207 89
all 24208
imp 24209 89
imp 24210 89
all 24211
imp 24212 89
imp 24213 3202
imp 24214 89
imp 24215 89
imp 24175 24216
imp 24217 89
imp 24218 89
imp 24140 24219
imp 24220 89
imp 24221 89
all 24222
imp 24223 89
imp 24224 89
all 24225
imp 24226 89
imp 24227 89
all 24228
imp 24229 89
imp 24230 89
all 24231
imp 24232 89
imp 24138 24233
imp 24234 89
imp 24133 24235
imp 24236 89
= 17475 23453
imp 24238 89
all 24239
imp 24240 89
imp 24241 796
+ 23453 1
= 24243 4922
imp 24244 89
all 24245
imp 24246 89
+ 23466 127
= 24248 5170
= 184 24177
imp 24250 89
all 24251
imp 24252 89
imp 24253 1768
all 24254
all 24255
* 23722 5
s 24257
= 592 24258
imp 24259 89
all 24260
imp 24261 89
* 1 24258
+ 24263 142
= 17 24264
imp 24265 89
all 24266
imp 24267 89
imp 24268 89
imp 24262 24269
imp 24270 89
imp 24271 89
imp 24256 24272
imp 24273 89
imp 24274 89
imp 1493 24275
imp 24276 89
imp 24277 89
all 24278
imp 24279 89
imp 24280 89
all 24281
imp 24282 89
imp 24283 2453
imp 24284 89
imp 24285 89
imp 17529 24286
imp 24287 89
imp 24288 89
imp 24249 24289
imp 24290 89
imp 24291 89
all 24292
imp 24293 89
imp 24294 89
all 24295
imp 24296 89
imp 24297 89
all 24298
imp 24299 89
imp 24300 89
all 24301
imp 24302 89
imp 24247 24303
imp 24304 89
imp 24242 24305
imp 24306 89
= 17475 23454
imp 24308 89
all 24309
imp 24310 89
imp 24311 206
= 24134 4922
imp 24313 89
all 24314
imp 24315 89
= 24139 5170
imp 24213 2527
imp 24318 89
imp 24319 89
imp 17529 24320
imp 24321 89
imp 24322 89
imp 24317 24323
imp 24324 89
imp 24325 89
all 24326
imp 24327 89
imp 24328 89
all 24329
imp 24330 89
imp 24331 89
all 24332
imp 24333 89
imp 24334 89
all 24335
imp 24336 89
imp 24316 24337
imp 24338 89
imp 24312 24339
imp 24340 89
imp 24341 3414
imp 24307 24342
imp 24237 24343
all 24344
all 24345
s 17962
+ 24347 1
= 24348 591
imp 24349 89
all 24350
imp 24351 89
imp 24352 776
= 592 17962
imp 24354 89
all 24355
imp 24356 89
= 2487 16795
= 184 18933
imp 24359 89
all 24360
imp 24361 89
imp 24362 1768
all 24363
all 24364
s 17990
* 24366 5
s 24367
= 1772 24368
imp 24369 89
all 24370
imp 24371 89
* 1 24368
+ 24373 394
= 17 24374
imp 24375 89
all 24376
imp 24377 89
imp 24378 89
imp 24372 24379
imp 24380 89
imp 24381 89
imp 24365 24382
imp 24383 89
imp 24384 89
imp 1493 24385
imp 24386 89
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
all 24391
imp 24392 89
imp 24393 3392
imp 24394 89
imp 24395 89
imp 24358 24396
imp 24397 89
imp 24398 89
all 24399
imp 24400 89
imp 24401 89
all 24402
imp 24403 89
imp 24404 89
all 24405
imp 24406 89
imp 24407 89
all 24408
imp 24409 89
imp 24357 24410
imp 24411 89
imp 24353 24412
imp 24413 89
= 17963 142
imp 24415 89
all 24416
imp 24417 89
imp 24418 796
= 143 16783
imp 24420 89
all 24421
imp 24422 89
= 2376 5445
imp 18017 2456
imp 24425 89
imp 24426 89
imp 24424 24427
imp 24428 89
imp 24429 89
all 24430
imp 24431 89
imp 24432 89
all 24433
imp 24434 89
imp 24435 89
all 24436
imp 24437 89
imp 24438 89
all 24439
imp 24440 89
imp 24423 24441
imp 24442 89
imp 24419 24443
imp 24444 89
= 17963 591
imp 24446 89
all 24447
imp 24448 89
imp 24449 206
= 592 16783
imp 24451 89
all 24452
imp 24453 89
= 2487 5445
imp 18017 2530
imp 24456 89
imp 24457 89
imp 24455 24458
imp 24459 89
imp 24460 89
all 24461
imp 24462 89
imp 24463 89
all 24464
imp 24465 89
imp 24466 89
all 24467
imp 24468 89
imp 24469 89
all 24470
imp 24471 89
imp 24454 24472
imp 24473 89
imp 24450 24474
imp 24475 89
imp 24476 3414
imp 24445 24477
imp 24414 24478
all 24479
all 24480
all 24481
spec 3421 4730 6562
spec 24482 22594 24483
spec 24346 720 24484
spec 24126 142 24485
spec 23897 127 24486
= 23668 5
imp 24488 89
all 24489
imp 24490 89
imp 24491 23675
= 8 4930
imp 24493 89
all 24494
imp 24495 89
= 1746 17962
imp 1835 23765
imp 24498 89
imp 24499 89
imp 23719 24500
imp 24501 89
imp 24502 89
imp 24497 24503
imp 24504 89
imp 24505 89
all 24506
imp 24507 89
imp 24508 89
all 24509
imp 24510 89
imp 24511 89
all 24512
imp 24513 89
imp 24514 89
all 24515
imp 24516 89
imp 24496 24517
imp 24518 89
imp 24492 24519
imp 24520 89
* 2091 1978
+ 24522 0
s 22594
= 5650 1
+ 16645 2091
+ 16395 2054
= 24527 1
+ 16645 593
+ 16395 1606
= 24530 1
+ 394 6159
+ 51 24532
= 1 23442
= 23442 1
+ 24532 51
* 1748 2054
+ 542 24537
+ 24538 51
= 24539 1
+ 51 6159
+ 394 24541
+ 542 246
+ 51 2039
= 24543 24544
+ 549 8
+ 5 7209
= 24546 24547
all 24548
spec 34 394 6562
spec 24549 51 24550
spec 24545 6159 24551
+ 6159 51
+ 394 24553
+ 24537 51
+ 542 24555
= 24556 2039
+ 24537 1
+ 1 24537
= 24558 24559
spec 15 6159 6562
spec 24560 51 24561
refl 24554
law 24563
subst 24557 24553 24541 24562 24564
+ 24538 1
+ 542 24558
= 24566 24567
+ 549 5
+ 24569 1
= 24570 24546
all 24571
spec 23 394 6562
spec 24572 6159 24573
spec 24568 51 24574
subst 24540 24554 24542 24565 24575
subst 24540 24542 24533 24552 24576
s 24532
= 1 24539
+ 24532 0
s 24580
+ 24538 0
s 24582
= 24583 208
add0 24532
law 24585
refl 24581
law 24587
subst 24584 24580 24532 24586 24588
addS 24532 0
law 24590
subst 24540 24581 24578 24589 24591
refl 24536
law 24593
subst 24579 24536 24578 24592 24594
= 23442 208
= 23441 1
+ 6159 394
spec 24560 394 24561
+ 1 542
= 23441 24600
* 1 2054
= 4472 24602
spec 66 2091 6562
spec 24603 1540 24604
refl 22594
law 24606
subst 24601 16645 6159 24605 24607
subst 24597 24598 24532 24599 24608
refl 24524
law 24610
subst 24596 22594 24532 24609 24611
subst 24535 24578 24536 24595 24612
subst 24535 24536 24533 24577 24613
subst 24534 24524 24533 24614 24611
+ 51 394
+ 6159 24616
+ 51 542
+ 24537 24618
= 24619 1
+ 51 24598
+ 24537 542
+ 51 24622
= 24623 246
refl 24621
law 24625
subst 24624 24598 24532 24599 24626
+ 24537 246
+ 51 24558
= 24628 24629
+ 6151 8
+ 6151 1
+ 5 24632
= 24631 24633
all 24634
spec 34 6159 6562
spec 24635 51 24636
spec 24630 394 24637
subst 24620 24621 24533 24627 24638
+ 6159 593
+ 24537 1606
= 24641 24558
= 1606 1
+ 394 51
= 2039 24600
spec 15 394 6562
spec 24645 51 24646
+ 542 51
= 1 24648
= 24648 1
+ 394 0
s 24651
+ 542 0
s 24653
= 24654 208
add0 394
law 24656
refl 24652
law 24658
subst 24655 24651 394 24657 24659
addS 394 0
law 24661
subst 24650 24652 593 24660 24662
refl 24644
law 24664
subst 24649 24644 593 24663 24665
subst 24643 24644 24616 24647 24666
refl 24640
law 24668
subst 24642 593 24616 24667 24669
+ 1 1606
= 24530 24671
refl 24529
law 24673
subst 24672 16645 6159 24605 24674
subst 24531 24640 24617 24670 24675
subst 24531 24617 24533 24639 24676
subst 24531 24533 24524 24615 24677
+ 16395 1
= 24527 24679
refl 24526
law 24681
subst 24680 2091 593 6562 24682
subst 24528 24529 24524 24678 24683
+ 6159 2091
= 1 24527
+ 1 2054
= 24527 24687
subst 24688 16645 6159 24605 24682
subst 24686 24526 24685 24689 24682
+ 24685 0
add0 24685
law 24692
= 5650 14650
= 5649 1
+ 51 1540
* 2091 24696
+ 51 1748
* 2054 24698
= 24699 1
+ 2091 6159
+ 2054 1
= 24702 24687
spec 15 2091 6562
spec 24703 6159 24704
+ 8124 16645
+ 8250 16395
= 24707 1
+ 2091 16645
+ 2054 16395
= 24710 24702
refl 24709
law 24712
subst 24711 16645 6159 24605 24713
+ 1 16395
= 24707 24715
spec 53 2091 6562
refl 24706
law 24718
subst 24716 8124 2091 24717 24719
subst 24708 24709 24701 24714 24720
* 2054 246
+ 8250 4472
= 24722 24723
* 2083 8
+ 3939 3941
= 24725 24726
all 24727
spec 74 2091 6562
spec 24728 51 24729
spec 24724 1540 24730
subst 24700 24706 24701 24721 24731
subst 24700 24701 24685 24705 24732
= 5649 4472
= 2420 1
+ 1540 51
+ 1 1748
= 7809 24737
spec 15 1540 6562
spec 24738 51 24739
+ 1748 51
= 1 24741
= 24741 1
+ 1540 0
s 24744
+ 1748 0
s 24746
= 24747 208
add0 1540
law 24749
refl 24745
law 24751
subst 24748 24744 1540 24750 24752
addS 1540 0
law 24754
subst 24743 24745 1978 24753 24755
refl 24736
law 24757
subst 24742 24736 1978 24756 24758
subst 24735 24736 24696 24740 24759
refl 24522
law 24761
subst 24734 1978 24696 24760 24762
subst 24695 24697 24685 24733 24763
refl 24523
law 24765
subst 24694 24522 24685 24764 24766
subst 24525 24691 24685 24693 24767
subst 24525 24685 24526 24690 24768
subst 24525 24526 24524 24684 24769
* 2083 2385
+ 24771 0
= 7 24772
imp 24773 89
all 24774
imp 24775 89
imp 24776 23675
+ 24772 1
= 24778 5
imp 24779 89
all 24780
imp 24781 89
* 4309 3989
+ 24783 0
+ 24784 127
= 24785 142
* 16785 16934
+ 24787 0
= 184 24788
imp 24789 89
all 24790
imp 24791 89
imp 24792 1768
all 24793
all 24794
* 3767 4421
+ 24796 0
s 24797
* 24798 5
s 24799
= 592 24800
imp 24801 89
all 24802
imp 24803 89
* 1 24800
+ 24805 142
= 17 24806
imp 24807 89
all 24808
imp 24809 89
imp 24810 89
imp 24804 24811
imp 24812 89
imp 24813 89
imp 24795 24814
imp 24815 89
imp 24816 89
imp 1493 24817
imp 24818 89
imp 24819 89
all 24820
imp 24821 89
imp 24822 89
all 24823
imp 24824 89
imp 24825 23765
imp 24826 89
imp 24827 89
imp 2193 24828
imp 24829 89
imp 24830 89
imp 24786 24831
imp 24832 89
imp 24833 89
all 24834
imp 24835 89
imp 24836 89
all 24837
imp 24838 89
imp 24839 89
all 24840
imp 24841 89
imp 24842 89
all 24843
imp 24844 89
imp 24782 24845
imp 24846 89
imp 24777 24847
imp 24848 89
= 5611 1
+ 1748 10055
+ 51 24851
= 1 5150
= 5150 1
+ 24851 51
+ 1970 10329
+ 24856 51
= 24857 1
+ 51 10055
+ 1748 24859
+ 1970 246
+ 51 9109
= 24861 24862
+ 2091 8
+ 2091 1
+ 5 24865
= 24864 24866
all 24867
spec 34 1748 6562
spec 24868 51 24869
spec 24863 10055 24870
+ 10055 51
+ 1748 24872
+ 10329 51
+ 1970 24874
= 24875 9109
+ 10329 1
+ 1 10329
= 24877 24878
spec 15 10055 6562
spec 24879 51 24880
refl 24873
law 24882
subst 24876 24872 24859 24881 24883
+ 24856 1
+ 1970 24877
= 24885 24886
+ 2091 5
+ 24888 1
= 24889 24864
all 24890
spec 23 1748 6562
spec 24891 10055 24892
spec 24887 51 24893
subst 24858 24873 24860 24884 24894
subst 24858 24860 24852 24871 24895
s 24851
= 1 24857
+ 24851 0
s 24899
+ 24856 0
s 24901
= 24902 208
add0 24851
law 24904
refl 24900
law 24906
subst 24903 24899 24851 24905 24907
addS 24851 0
law 24909
subst 24858 24900 24897 24908 24910
refl 24855
law 24912
subst 24898 24855 24897 24911 24913
= 5150 208
= 5149 1
+ 10055 1748
spec 24879 1748 24880
+ 1 1970
= 5149 24919
spec 24603 1970 24604
refl 4730
law 24922
subst 24920 4278 10055 24921 24923
subst 24916 24917 24851 24918 24924
refl 4731
law 24926
subst 24915 4730 24851 24925 24927
subst 24854 24897 24855 24914 24928
subst 24854 24855 24852 24896 24929
subst 24853 4731 24852 24930 24927
+ 10055 24698
+ 51 1970
+ 10329 24933
= 24934 1
+ 51 24917
+ 10329 1970
+ 51 24937
= 24938 246
refl 24936
law 24940
subst 24939 24917 24851 24918 24941
+ 10329 246
+ 51 24877
= 24943 24944
* 2054 2083
+ 24946 8
+ 24946 1
+ 5 24948
= 24947 24949
all 24950
spec 34 10055 6562
spec 24951 51 24952
spec 24945 1748 24953
subst 24935 24936 24852 24942 24954
+ 10055 2420
+ 10329 2385
= 24957 24877
= 2385 1
= 9109 24919
spec 15 1748 6562
spec 24960 51 24961
+ 1970 51
= 1 24963
= 24963 1
+ 1970 0
s 24966
= 24967 208
add0 1748
law 24969
refl 24747
law 24971
subst 24968 24746 1748 24970 24972
addS 1748 0
law 24974
subst 24965 24747 2420 24973 24975
refl 24741
law 24977
subst 24964 24741 2420 24976 24978
subst 24959 24741 24698 24962 24979
refl 24956
law 24981
subst 24958 2420 24698 24980 24982
+ 1 2385
= 5611 24984
refl 16648
law 24986
subst 24985 4278 10055 24921 24987
subst 24850 24956 24932 24983 24988
subst 24850 24932 24852 24955 24989
subst 24850 24852 4731 24931 24990
subst 24849 16648 4731 24991 6562
subst 24521 24523 24524 24770 24992
mp 23666 24487 24993
mp 23589 24994 6562
= 16767 5
imp 24996 89
all 24997
imp 24998 89
imp 24999 2037
= 8 4722
imp 25001 89
all 25002
imp 25003 89
= 1746 16783
imp 16822 11636
imp 25006 89
imp 25007 89
imp 25005 25008
imp 25009 89
imp 25010 89
all 25011
imp 25012 89
imp 25013 89
all 25014
imp 25015 89
imp 25016 89
all 25017
imp 25018 89
imp 25019 89
all 25020
imp 25021 89
imp 25004 25022
imp 25023 89
imp 25000 25024
imp 25025 89
imp 24776 2037
imp 24825 2125
imp 25028 89
imp 25029 89
imp 2193 25030
imp 25031 89
imp 25032 89
imp 24786 25033
imp 25034 89
imp 25035 89
all 25036
imp 25037 89
imp 25038 89
all 25039
imp 25040 89
imp 25041 89
all 25042
imp 25043 89
imp 25044 89
all 25045
imp 25046 89
imp 24782 25047
imp 25048 89
imp 25027 25049
imp 25050 89
subst 25051 4730 4730 24923 6562
subst 25026 24523 24524 24770 25052
mp 23519 24995 25053
mp 23097 23440 25054
= 4900 1
* 51 549
= 25057 1
= 549 1
+ 48 9359
* 0 5
+ 25061 25057
= 25062 1
+ 70 9359
+ 163 25057
+ 163 11693
= 25065 25066
imp 22143 2166
imp 4448 2226
imp 25069 89
imp 25070 89
imp 22149 25071
imp 25072 89
imp 25073 89
all 25074
imp 25075 89
imp 25076 89
all 25077
imp 25078 89
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
all 25083
imp 25084 89
imp 22148 25085
imp 25086 89
imp 25068 25087
imp 25088 89
imp 22143 796
imp 4448 4632
imp 25091 89
imp 25092 89
imp 22149 25093
imp 25094 89
imp 25095 89
all 25096
imp 25097 89
imp 25098 89
all 25099
imp 25100 89
imp 25101 89
all 25102
imp 25103 89
imp 25104 89
all 25105
imp 25106 89
imp 22148 25107
imp 25108 89
imp 25090 25109
imp 25110 89
= 3872 0
imp 25112 89
all 25113
imp 25114 89
imp 25115 776
= 2 2091
imp 25117 89
all 25118
imp 25119 89
= 2168 2046
imp 3917 20227
imp 25122 89
imp 25123 89
imp 25121 25124
imp 25125 89
imp 25126 89
all 25127
imp 25128 89
imp 25129 89
all 25130
imp 25131 89
imp 25132 89
all 25133
imp 25134 89
imp 25135 89
all 25136
imp 25137 89
imp 25120 25138
imp 25139 89
imp 25116 25140
imp 25141 89
imp 25115 206
imp 3917 4861
imp 25144 89
imp 25145 89
imp 25121 25146
imp 25147 89
imp 25148 89
all 25149
imp 25150 89
imp 25151 89
all 25152
imp 25153 89
imp 25154 89
all 25155
imp 25156 89
imp 25157 89
all 25158
imp 25159 89
imp 25120 25160
imp 25161 89
imp 25143 25162
imp 25163 89
imp 25164 1017
imp 25142 25165
= 16916 0
imp 25167 89
all 25168
imp 25169 89
imp 25170 796
= 2 2054
imp 25172 89
all 25173
imp 25174 89
= 2168 3759
imp 16961 4632
imp 25177 89
imp 25178 89
imp 25176 25179
imp 25180 89
imp 25181 89
all 25182
imp 25183 89
imp 25184 89
all 25185
imp 25186 89
imp 25187 89
all 25188
imp 25189 89
imp 25190 89
all 25191
imp 25192 89
imp 25175 25193
imp 25194 89
imp 25171 25195
imp 25196 89
imp 25170 206
imp 16961 4861
imp 25199 89
imp 25200 89
imp 25176 25201
imp 25202 89
imp 25203 89
all 25204
imp 25205 89
imp 25206 89
all 25207
imp 25208 89
imp 25209 89
all 25210
imp 25211 89
imp 25212 89
all 25213
imp 25214 89
imp 25175 25215
imp 25216 89
imp 25198 25217
imp 25218 89
imp 25219 119
imp 25197 25220
all 25221
= 17161 127
imp 25223 89
all 25224
imp 25225 89
imp 25226 796
= 128 2083
imp 25228 89
all 25229
imp 25230 89
= 2676 4309
imp 17206 2728
imp 25233 89
imp 25234 89
imp 25232 25235
imp 25236 89
imp 25237 89
all 25238
imp 25239 89
imp 25240 89
all 25241
imp 25242 89
imp 25243 89
all 25244
imp 25245 89
imp 25246 89
all 25247
imp 25248 89
imp 25231 25249
imp 25250 89
imp 25227 25251
imp 25252 89
imp 25226 206
imp 17206 2753
imp 25255 89
imp 25256 89
imp 25232 25257
imp 25258 89
imp 25259 89
all 25260
imp 25261 89
imp 25262 89
all 25263
imp 25264 89
imp 25265 89
all 25266
imp 25267 89
imp 25268 89
all 25269
imp 25270 89
imp 25231 25271
imp 25272 89
imp 25254 25273
imp 25274 89
imp 25275 119
imp 25253 25276
all 25277
all 25278
spec 2779 1748 6562
spec 25279 0 25280
spec 25222 5 25281
spec 25166 51 25282
mp 25111 25283 6562
spec 2247 1748 6562
mp 25089 25284 25285
subst 797 5 51 25286 9788
refl 25064
law 25288
subst 25067 51 5 25287 25289
+ 64 25057
= 25062 25291
= 4403 542
imp 25293 89
all 25294
imp 25295 89
imp 25296 776
= 2039 1970
imp 25298 89
all 25299
imp 25300 89
= 2044 2083
imp 2119 3202
imp 25303 89
imp 25304 89
imp 4448 25305
imp 25306 89
imp 25307 89
imp 25302 25308
imp 25309 89
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
all 25314
imp 25315 89
imp 25316 89
all 25317
imp 25318 89
imp 25319 89
all 25320
imp 25321 89
imp 25301 25322
imp 25323 89
imp 25297 25324
imp 25325 89
= 3872 549
imp 25327 89
all 25328
imp 25329 89
imp 25330 206
= 7209 2091
imp 25332 89
all 25333
imp 25334 89
= 12029 2046
imp 3917 14126
imp 25337 89
imp 25338 89
imp 25336 25339
imp 25340 89
imp 25341 89
all 25342
imp 25343 89
imp 25344 89
all 25345
imp 25346 89
imp 25347 89
all 25348
imp 25349 89
imp 25350 89
all 25351
imp 25352 89
imp 25335 25353
imp 25354 89
imp 25331 25355
imp 25356 89
imp 25357 206
imp 25330 25358
imp 23062 206
imp 23035 25360
all 25361
spec 2669 1748 6562
spec 25362 394 25363
spec 25359 17 25364
= 18670 1606
imp 25366 89
all 25367
imp 25368 89
= 19143 6
imp 25370 89
all 25371
imp 25372 89
= 3872 5
imp 25374 89
all 25375
imp 25376 89
imp 25373 25377
spec 282 2420 6562
spec 25378 394 25379
= 19143 5
imp 25381 89
all 25382
imp 25383 89
subst 25384 2091 593 6562 6562
mp 25369 25380 25385
mp 25296 25365 25386
mp 25326 25387 6562
subst 777 17 0 25388 9434
refl 25060
law 25390
subst 25292 0 17 25389 25391
subst 25063 25064 23095 25290 25392
= 1 25062
+ 0 542
spec 3 542 6562
+ 0 9359
+ 0 25057
= 25398 2
spec 56 542 6562
refl 25397
law 25401
subst 25399 9359 542 25400 25402
+ 1 25057
= 25062 25404
spec 49 1 6562
subst 25405 48 0 25406 25391
subst 25063 25397 25395 25403 25407
subst 25063 25395 542 25396 25408
subst 25394 25060 542 25409 25391
subst 25059 25060 23095 25393 25410
subst 25058 542 23095 25411 25400
= 4900 11693
imp 20859 2166
imp 18836 2226
imp 25415 89
imp 25416 89
imp 20865 25417
imp 25418 89
imp 25419 89
all 25420
imp 25421 89
imp 25422 89
all 25423
imp 25424 89
imp 25425 89
all 25426
imp 25427 89
imp 25428 89
all 25429
imp 25430 89
imp 20864 25431
imp 25432 89
imp 25414 25433
imp 25434 89
imp 20859 7077
* 59 1970
= 25437 17
imp 25438 89
imp 1869 25439
imp 25440 89
imp 25441 89
imp 2217 25442
imp 25443 89
imp 25444 89
imp 18836 25445
imp 25446 89
imp 25447 89
imp 20865 25448
imp 25449 89
imp 25450 89
all 25451
imp 25452 89
imp 25453 89
all 25454
imp 25455 89
imp 25456 89
all 25457
imp 25458 89
imp 25459 89
all 25460
imp 25461 89
imp 20864 25462
imp 25463 89
imp 25436 25464
imp 25465 89
= 19143 0
imp 25467 89
all 25468
imp 25469 89
imp 25470 9068
= 2 2092
imp 25472 89
all 25473
imp 25474 89
= 2168 7144
imp 2217 23642
imp 25477 89
imp 25478 89
imp 19308 25479
imp 25480 89
imp 25481 89
imp 25476 25482
imp 25483 89
imp 25484 89
all 25485
imp 25486 89
imp 25487 89
all 25488
imp 25489 89
imp 25490 89
all 25491
imp 25492 89
imp 25493 89
all 25494
imp 25495 89
imp 25475 25496
imp 25497 89
imp 25471 25498
imp 25499 89
imp 25470 206
imp 19308 4861
imp 25502 89
imp 25503 89
imp 25476 25504
imp 25505 89
imp 25506 89
all 25507
imp 25508 89
imp 25509 89
all 25510
imp 25511 89
imp 25512 89
all 25513
imp 25514 89
imp 25515 89
all 25516
imp 25517 89
imp 25475 25518
imp 25519 89
imp 25501 25520
imp 25521 89
= 720 1
imp 25522 25523
imp 25500 25524
+ 14870 1
= 25526 0
imp 25527 89
all 25528
imp 25529 89
imp 25530 796
= 2 2055
imp 25532 89
all 25533
imp 25534 89
= 2168 5520
= 184 17642
imp 25537 89
all 25538
imp 25539 89
imp 25540 1768
all 25541
all 25542
s 16934
* 25544 5
s 25545
= 1772 25546
imp 25547 89
all 25548
imp 25549 89
* 1 25546
+ 25551 394
= 17 25552
imp 25553 89
all 25554
imp 25555 89
imp 25556 89
imp 25550 25557
imp 25558 89
imp 25559 89
imp 25543 25560
imp 25561 89
imp 25562 89
imp 1493 25563
imp 25564 89
imp 25565 89
all 25566
imp 25567 89
imp 25568 89
all 25569
imp 25570 89
imp 25571 4632
imp 25572 89
imp 25573 89
imp 25536 25574
imp 25575 89
imp 25576 89
all 25577
imp 25578 89
imp 25579 89
all 25580
imp 25581 89
imp 25582 89
all 25583
imp 25584 89
imp 25585 89
all 25586
imp 25587 89
imp 25535 25588
imp 25589 89
imp 25531 25590
imp 25591 89
imp 25530 206
imp 25571 4861
imp 25594 89
imp 25595 89
imp 25536 25596
imp 25597 89
imp 25598 89
all 25599
imp 25600 89
imp 25601 89
all 25602
imp 25603 89
imp 25604 89
all 25605
imp 25606 89
imp 25607 89
all 25608
imp 25609 89
imp 25535 25610
imp 25611 89
imp 25593 25612
imp 25613 89
imp 25614 119
imp 25592 25615
all 25616
+ 16232 1
= 25618 127
imp 25619 89
all 25620
imp 25621 89
imp 25622 796
= 128 3989
imp 25624 89
all 25625
imp 25626 89
= 2676 4421
= 184 18130
imp 25629 89
all 25630
imp 25631 89
imp 25632 1768
all 25633
all 25634
s 17179
* 25636 5
s 25637
= 1772 25638
imp 25639 89
all 25640
imp 25641 89
* 1 25638
+ 25643 394
= 17 25644
imp 25645 89
all 25646
imp 25647 89
imp 25648 89
imp 25642 25649
imp 25650 89
imp 25651 89
imp 25635 25652
imp 25653 89
imp 25654 89
imp 1493 25655
imp 25656 89
imp 25657 89
all 25658
imp 25659 89
imp 25660 89
all 25661
imp 25662 89
imp 25663 2728
imp 25664 89
imp 25665 89
imp 25628 25666
imp 25667 89
imp 25668 89
all 25669
imp 25670 89
imp 25671 89
all 25672
imp 25673 89
imp 25674 89
all 25675
imp 25676 89
imp 25677 89
all 25678
imp 25679 89
imp 25627 25680
imp 25681 89
imp 25623 25682
imp 25683 89
imp 25622 206
imp 25663 2753
imp 25686 89
imp 25687 89
imp 25628 25688
imp 25689 89
imp 25690 89
all 25691
imp 25692 89
imp 25693 89
all 25694
imp 25695 89
imp 25696 89
all 25697
imp 25698 89
imp 25699 89
all 25700
imp 25701 89
imp 25627 25702
imp 25703 89
imp 25685 25704
imp 25705 89
imp 25706 119
imp 25684 25707
all 25708
all 25709
spec 2779 2420 6562
spec 25710 0 25711
spec 25617 549 25712
spec 25525 51 25713
mp 25466 25714 6562
spec 2247 2420 6562
mp 25435 25715 25716
refl 4207
law 25718
subst 25413 549 51 25717 25719
subst 25056 9359 23095 25412 25720
mp 23096 25055 25721
= 2032 2083
imp 25723 89
all 25724
imp 25725 89
imp 25330 1054
imp 12054 10821
imp 25728 89
imp 25729 89
imp 3917 25730
imp 25731 89
imp 25732 89
imp 25336 25733
imp 25734 89
imp 25735 89
all 25736
imp 25737 89
imp 25738 89
all 25739
imp 25740 89
imp 25741 89
all 25742
imp 25743 89
imp 25744 89
all 25745
imp 25746 89
imp 25335 25747
imp 25748 89
imp 25727 25749
imp 25750 89
= 16916 1970
imp 25752 89
all 25753
imp 25754 89
imp 25755 206
= 9109 2054
imp 25757 89
all 25758
imp 25759 89
+ 2083 127
= 25761 3759
= 592 4423
imp 25763 89
all 25764
imp 25765 89
+ 4428 142
= 17 25767
imp 25768 89
all 25769
imp 25770 89
imp 25771 89
imp 25766 25772
imp 25773 89
imp 25774 89
imp 4420 25775
imp 25776 89
imp 25777 89
imp 1493 25778
imp 25779 89
imp 25780 89
all 25781
imp 25782 89
imp 25783 89
all 25784
imp 25785 89
imp 25786 2527
imp 25787 89
imp 25788 89
imp 16961 25789
imp 25790 89
imp 25791 89
imp 25762 25792
imp 25793 89
imp 25794 89
all 25795
imp 25796 89
imp 25797 89
all 25798
imp 25799 89
imp 25800 89
all 25801
imp 25802 89
imp 25803 89
all 25804
imp 25805 89
imp 25760 25806
imp 25807 89
imp 25756 25808
imp 25809 89
+ 17451 16985
= 23101 25811
imp 25812 89
all 25813
imp 25814 89
imp 25815 89
all 25816
imp 25817 89
imp 25810 25818
imp 25751 25819
imp 23859 25820
imp 25726 25821
imp 16762 25822
= 6641 2046
imp 25824 89
all 25825
imp 25826 89
imp 24021 6946
* 59 1748
= 25829 17
imp 25830 89
imp 1869 25831
imp 25832 89
imp 25833 89
imp 24063 25834
imp 25835 89
imp 25836 89
imp 17067 25837
imp 25838 89
imp 25839 89
imp 24029 25840
imp 25841 89
imp 25842 89
all 25843
imp 25844 89
imp 25845 89
all 25846
imp 25847 89
imp 25848 89
all 25849
imp 25850 89
imp 25851 89
all 25852
imp 25853 89
imp 24027 25854
imp 25855 89
imp 25828 25856
imp 25857 89
= 16916 720
imp 25859 89
all 25860
imp 25861 89
imp 25862 796
= 7673 2054
imp 25864 89
all 25865
imp 25866 89
= 12113 3759
imp 12138 2453
imp 25869 89
imp 25870 89
imp 16961 25871
imp 25872 89
imp 25873 89
imp 25868 25874
imp 25875 89
imp 25876 89
all 25877
imp 25878 89
imp 25879 89
all 25880
imp 25881 89
imp 25882 89
all 25883
imp 25884 89
imp 25885 89
all 25886
imp 25887 89
imp 25867 25888
imp 25889 89
imp 25863 25890
imp 25891 89
= 17161 2091
imp 25893 89
all 25894
imp 25895 89
imp 25896 206
= 24865 2083
imp 25898 89
all 25899
imp 25900 89
+ 2046 127
= 25902 4309
= 592 3892
imp 25904 89
all 25905
imp 25906 89
+ 3897 142
= 17 25908
imp 25909 89
all 25910
imp 25911 89
imp 25912 89
imp 25907 25913
imp 25914 89
imp 25915 89
imp 3889 25916
imp 25917 89
imp 25918 89
imp 1493 25919
imp 25920 89
imp 25921 89
all 25922
imp 25923 89
imp 25924 89
all 25925
imp 25926 89
imp 25927 2527
imp 25928 89
imp 25929 89
imp 17206 25930
imp 25931 89
imp 25932 89
imp 25903 25933
imp 25934 89
imp 25935 89
all 25936
imp 25937 89
imp 25938 89
all 25939
imp 25940 89
imp 25941 89
all 25942
imp 25943 89
imp 25944 89
all 25945
imp 25946 89
imp 25901 25947
imp 25948 89
imp 25897 25949
imp 25950 89
= 23136 17231
imp 25952 89
all 25953
imp 25954 89
imp 25955 89
all 25956
imp 25957 89
imp 25951 25958
imp 25892 25959
imp 25858 25960
imp 25827 25961
imp 17007 25962
all 25963
= 6683 3759
imp 25965 89
all 25966
imp 25967 89
imp 24241 776
imp 24283 3202
imp 25970 89
imp 25971 89
imp 17529 25972
imp 25973 89
imp 25974 89
imp 24249 25975
imp 25976 89
imp 25977 89
all 25978
imp 25979 89
imp 25980 89
all 25981
imp 25982 89
imp 25983 89
all 25984
imp 25985 89
imp 25986 89
all 25987
imp 25988 89
imp 24247 25989
imp 25990 89
imp 25969 25991
imp 25992 89
= 17161 1540
imp 25994 89
all 25995
imp 25996 89
imp 25997 796
= 7745 2083
imp 25999 89
all 26000
imp 26001 89
= 12224 4309
imp 12249 2453
imp 26004 89
imp 26005 89
imp 17206 26006
imp 26007 89
imp 26008 89
imp 26003 26009
imp 26010 89
imp 26011 89
all 26012
imp 26013 89
imp 26014 89
all 26015
imp 26016 89
imp 26017 89
all 26018
imp 26019 89
imp 26020 89
all 26021
imp 26022 89
imp 26002 26023
imp 26024 89
imp 25998 26025
imp 26026 89
= 17624 2054
imp 26028 89
all 26029
imp 26030 89
imp 26031 206
= 24702 2046
imp 26033 89
all 26034
imp 26035 89
+ 3759 127
= 26037 3778
= 592 16936
imp 26039 89
all 26040
imp 26041 89
+ 16941 142
= 17 26043
imp 26044 89
all 26045
imp 26046 89
imp 26047 89
imp 26042 26048
imp 26049 89
imp 26050 89
imp 16933 26051
imp 26052 89
imp 26053 89
imp 1493 26054
imp 26055 89
imp 26056 89
all 26057
imp 26058 89
imp 26059 89
all 26060
imp 26061 89
imp 26062 2527
imp 26063 89
imp 26064 89
imp 17669 26065
imp 26066 89
imp 26067 89
imp 26038 26068
imp 26069 89
imp 26070 89
all 26071
imp 26072 89
imp 26073 89
all 26074
imp 26075 89
imp 26076 89
all 26077
imp 26078 89
imp 26079 89
all 26080
imp 26081 89
imp 26036 26082
imp 26083 89
imp 26032 26084
imp 26085 89
imp 26086 17701
imp 26027 26087
imp 25993 26088
imp 25968 26089
imp 17469 26090
all 26091
all 26092
+ 16686 142
= 17963 26094
imp 26095 89
all 26096
imp 26097 89
imp 26098 776
+ 26094 1
= 26100 16783
imp 26101 89
all 26102
imp 26103 89
+ 18259 549
+ 26105 127
= 26106 5445
* 17980 16785
+ 26108 2091
= 184 26109
imp 26110 89
all 26111
imp 26112 89
imp 26113 1768
all 26114
all 26115
+ 23950 1748
s 26117
* 26118 5
s 26119
= 592 26120
imp 26121 89
all 26122
imp 26123 89
* 1 26120
+ 26125 142
= 17 26126
imp 26127 89
all 26128
imp 26129 89
imp 26130 89
imp 26124 26131
imp 26132 89
imp 26133 89
imp 26116 26134
imp 26135 89
imp 26136 89
imp 1493 26137
imp 26138 89
imp 26139 89
all 26140
imp 26141 89
imp 26142 89
all 26143
imp 26144 89
imp 26145 3202
imp 26146 89
imp 26147 89
imp 18017 26148
imp 26149 89
imp 26150 89
imp 26107 26151
imp 26152 89
imp 26153 89
all 26154
imp 26155 89
imp 26156 89
all 26157
imp 26158 89
imp 26159 89
all 26160
imp 26161 89
imp 26162 89
all 26163
imp 26164 89
imp 26104 26165
imp 26166 89
imp 26099 26167
imp 26168 89
= 18112 2083
imp 26170 89
all 26171
imp 26172 89
imp 26173 206
+ 2083 1
= 26175 3759
imp 26176 89
all 26177
imp 26178 89
+ 4309 127
= 26180 3777
= 592 17181
imp 26182 89
all 26183
imp 26184 89
+ 17186 142
= 17 26186
imp 26187 89
all 26188
imp 26189 89
imp 26190 89
imp 26185 26191
imp 26192 89
imp 26193 89
imp 17178 26194
imp 26195 89
imp 26196 89
imp 1493 26197
imp 26198 89
imp 26199 89
all 26200
imp 26201 89
imp 26202 89
all 26203
imp 26204 89
imp 26205 2527
imp 26206 89
imp 26207 89
imp 18157 26208
imp 26209 89
imp 26210 89
imp 26181 26211
imp 26212 89
imp 26213 89
all 26214
imp 26215 89
imp 26216 89
all 26217
imp 26218 89
imp 26219 89
all 26220
imp 26221 89
imp 26222 89
all 26223
imp 26224 89
imp 26179 26225
imp 26226 89
imp 26174 26227
imp 26228 89
imp 26229 18189
imp 18111 26230
imp 26169 26231
imp 17961 26232
imp 17957 26233
all 26234
all 26235
all 26236
spec 18668 1540 6562
spec 26237 394 26238
spec 26093 142 26239
spec 25964 17 26240
spec 25823 1 26241
= 4403 2567
imp 26243 89
all 26244
imp 26245 89
= 3872 4143
imp 26247 89
all 26248
imp 26249 89
imp 25384 25377
imp 26250 26251
= 16916 5
imp 26253 89
all 26254
imp 26255 89
imp 123 26256
imp 23035 26257
all 26258
spec 140 2420 6562
spec 26259 2496 26260
spec 26252 2091 26261
spec 117 2420 6562
mp 26246 26262 26263
mp 18674 26264 6562
mp 5148 26242 26265
refl 2091
law 26267
subst 11489 2091 593 6562 26268
spec 107 593 6562
subst 9169 593 2091 26269 26270
mp 3738 26266 26271
mp 23589 26272 6562
mp 25326 26273 6562
mp 18888 26274 6562
mp 23094 25722 26275
= 3872 2420
imp 26277 89
all 26278
imp 26279 89
imp 26280 6946
+ 2055 127
= 26282 2046
= 592 18339
imp 26284 89
all 26285
imp 26286 89
+ 18344 142
= 17 26288
imp 26289 89
all 26290
imp 26291 89
imp 26292 89
imp 26287 26293
imp 26294 89
imp 26295 89
imp 18336 26296
imp 26297 89
imp 26298 89
imp 1493 26299
imp 26300 89
imp 26301 89
all 26302
imp 26303 89
imp 26304 89
all 26305
imp 26306 89
imp 26307 25834
imp 26308 89
imp 26309 89
imp 3917 26310
imp 26311 89
imp 26312 89
imp 26283 26313
imp 26314 89
imp 26315 89
all 26316
imp 26317 89
imp 26318 89
all 26319
imp 26320 89
imp 26321 89
all 26322
imp 26323 89
imp 26324 89
all 26325
imp 26326 89
imp 5432 26327
imp 26328 89
imp 26281 26329
imp 26330 89
= 5151 5650
imp 26332 89
all 26333
imp 26334 89
imp 26335 1054
+ 5650 1
= 26337 5149
imp 26338 89
all 26339
imp 26340 89
+ 22799 127
= 26342 4922
* 3766 3890
+ 26344 0
= 184 26345
imp 26346 89
all 26347
imp 26348 89
imp 26349 1768
all 26350
all 26351
* 3777 5520
+ 26353 0
s 26354
* 26355 5
s 26356
= 592 26357
imp 26358 89
all 26359
imp 26360 89
* 1 26357
+ 26362 142
= 17 26363
imp 26364 89
all 26365
imp 26366 89
imp 26367 89
imp 26361 26368
imp 26369 89
imp 26370 89
imp 26352 26371
imp 26372 89
imp 26373 89
imp 1493 26374
imp 26375 89
imp 26376 89
all 26377
imp 26378 89
imp 26379 89
all 26380
imp 26381 89
imp 26382 10821
imp 26383 89
imp 26384 89
imp 5198 26385
imp 26386 89
imp 26387 89
imp 26343 26388
imp 26389 89
imp 26390 89
all 26391
imp 26392 89
imp 26393 89
all 26394
imp 26395 89
imp 26396 89
all 26397
imp 26398 89
imp 26399 89
all 26400
imp 26401 89
imp 26341 26402
imp 26403 89
imp 26336 26404
imp 26405 89
= 16767 24772
imp 26407 89
all 26408
imp 26409 89
imp 26410 2037
= 24778 4722
imp 26412 89
all 26413
imp 26414 89
= 24785 16783
imp 16822 25030
imp 26417 89
imp 26418 89
imp 26416 26419
imp 26420 89
imp 26421 89
all 26422
imp 26423 89
imp 26424 89
all 26425
imp 26426 89
imp 26427 89
all 26428
imp 26429 89
imp 26430 89
all 26431
imp 26432 89
imp 26415 26433
imp 26434 89
imp 26411 26435
imp 26436 89
= 16916 2385
imp 26438 89
all 26439
imp 26440 89
imp 26441 206
+ 3989 127
= 26443 3759
= 592 18811
imp 26445 89
all 26446
imp 26447 89
+ 18816 142
= 17 26449
imp 26450 89
all 26451
imp 26452 89
imp 26453 89
imp 26448 26454
imp 26455 89
imp 26456 89
imp 18808 26457
imp 26458 89
imp 26459 89
imp 1493 26460
imp 26461 89
imp 26462 89
all 26463
imp 26464 89
imp 26465 89
all 26466
imp 26467 89
imp 26468 2527
imp 26469 89
imp 26470 89
imp 16961 26471
imp 26472 89
imp 26473 89
imp 26444 26474
imp 26475 89
imp 26476 89
all 26477
imp 26478 89
imp 26479 89
all 26480
imp 26481 89
imp 26482 89
all 26483
imp 26484 89
imp 26485 89
all 26486
imp 26487 89
imp 5148 26488
imp 26489 89
imp 26442 26490
imp 26491 89
imp 26492 23118
imp 25142 26493
imp 26437 26494
imp 21031 26495
imp 16762 26496
= 17013 5641
imp 26498 89
all 26499
imp 26500 89
imp 26501 6907
+ 5641 1
= 26503 5443
imp 26504 89
all 26505
imp 26506 89
+ 22790 127
= 26508 5453
* 17030 17179
+ 26510 0
= 184 26511
imp 26512 89
all 26513
imp 26514 89
imp 26515 1768
all 26516
all 26517
s 26345
* 26519 5
s 26520
= 592 26521
imp 26522 89
all 26523
imp 26524 89
* 1 26521
+ 26526 142
= 17 26527
imp 26528 89
all 26529
imp 26530 89
imp 26531 89
imp 26525 26532
imp 26533 89
imp 26534 89
imp 26518 26535
imp 26536 89
imp 26537 89
imp 1493 26538
imp 26539 89
imp 26540 89
all 26541
imp 26542 89
imp 26543 89
all 26544
imp 26545 89
imp 26546 17815
imp 26547 89
imp 26548 89
imp 17067 26549
imp 26550 89
imp 26551 89
imp 26509 26552
imp 26553 89
imp 26554 89
all 26555
imp 26556 89
imp 26557 89
all 26558
imp 26559 89
imp 26560 89
all 26561
imp 26562 89
imp 26563 89
all 26564
imp 26565 89
imp 26507 26566
imp 26567 89
imp 26502 26568
imp 26569 89
= 17161 2092
imp 26571 89
all 26572
imp 26573 89
imp 26574 206
+ 7144 127
= 26576 4309
= 592 19283
imp 26578 89
all 26579
imp 26580 89
+ 19288 142
= 17 26582
imp 26583 89
all 26584
imp 26585 89
imp 26586 89
imp 26581 26587
imp 26588 89
imp 26589 89
imp 19280 26590
imp 26591 89
imp 26592 89
imp 1493 26593
imp 26594 89
imp 26595 89
all 26596
imp 26597 89
imp 26598 89
all 26599
imp 26600 89
imp 26601 2527
imp 26602 89
imp 26603 89
imp 17206 26604
imp 26605 89
imp 26606 89
imp 26577 26607
imp 26608 89
imp 26609 89
all 26610
imp 26611 89
imp 26612 89
all 26613
imp 26614 89
imp 26615 89
all 26616
imp 26617 89
imp 26618 89
all 26619
imp 26620 89
imp 16762 26621
imp 26622 89
imp 26575 26623
imp 26624 89
imp 26625 23152
imp 25197 26626
imp 26570 26627
imp 21299 26628
imp 17007 26629
all 26630
= 246 3759
imp 26632 89
all 26633
imp 26634 89
= 17475 22799
imp 26636 89
all 26637
imp 26638 89
imp 26639 776
+ 22799 1
= 26641 4922
imp 26642 89
all 26643
imp 26644 89
+ 26354 127
= 26646 5170
* 17492 17642
+ 26648 0
= 184 26649
imp 26650 89
all 26651
imp 26652 89
imp 26653 1768
all 26654
all 26655
s 24788
* 26657 5
s 26658
= 592 26659
imp 26660 89
all 26661
imp 26662 89
* 1 26659
+ 26664 142
= 17 26665
imp 26666 89
all 26667
imp 26668 89
imp 26669 89
imp 26663 26670
imp 26671 89
imp 26672 89
imp 26656 26673
imp 26674 89
imp 26675 89
imp 1493 26676
imp 26677 89
imp 26678 89
all 26679
imp 26680 89
imp 26681 89
all 26682
imp 26683 89
imp 26684 3202
imp 26685 89
imp 26686 89
imp 17529 26687
imp 26688 89
imp 26689 89
imp 26647 26690
imp 26691 89
imp 26692 89
all 26693
imp 26694 89
imp 26695 89
all 26696
imp 26697 89
imp 26698 89
all 26699
imp 26700 89
imp 26701 89
all 26702
imp 26703 89
imp 26645 26704
imp 26705 89
imp 26640 26706
imp 26707 89
= 17161 0
imp 26709 89
all 26710
imp 26711 89
imp 26712 796
= 2 2083
imp 26714 89
all 26715
imp 26716 89
= 2168 4309
imp 17206 4632
imp 26719 89
imp 26720 89
imp 26718 26721
imp 26722 89
imp 26723 89
all 26724
imp 26725 89
imp 26726 89
all 26727
imp 26728 89
imp 26729 89
all 26730
imp 26731 89
imp 26732 89
all 26733
imp 26734 89
imp 26717 26735
imp 26736 89
imp 26713 26737
imp 26738 89
= 17624 2055
imp 26740 89
all 26741
imp 26742 89
imp 26743 206
+ 5520 127
= 26745 3778
= 592 25546
imp 26747 89
all 26748
imp 26749 89
+ 25551 142
= 17 26751
imp 26752 89
all 26753
imp 26754 89
imp 26755 89
imp 26750 26756
imp 26757 89
imp 26758 89
imp 25543 26759
imp 26760 89
imp 26761 89
imp 1493 26762
imp 26763 89
imp 26764 89
all 26765
imp 26766 89
imp 26767 89
all 26768
imp 26769 89
imp 26770 2527
imp 26771 89
imp 26772 89
imp 17669 26773
imp 26774 89
imp 26775 89
imp 26746 26776
imp 26777 89
imp 26778 89
all 26779
imp 26780 89
imp 26781 89
all 26782
imp 26783 89
imp 26784 89
all 26785
imp 26786 89
imp 26787 89
all 26788
imp 26789 89
imp 17007 26790
imp 26791 89
imp 26744 26792
imp 26793 89
imp 26794 17701
imp 26739 26795
imp 26708 26796
imp 26635 26797
imp 17469 26798
all 26799
all 26800
+ 24783 142
= 17963 26802
imp 26803 89
all 26804
imp 26805 89
imp 26806 776
+ 26802 1
= 26808 16783
imp 26809 89
all 26810
imp 26811 89
+ 24796 549
+ 26813 127
= 26814 5445
* 17980 18130
+ 26816 2091
= 184 26817
imp 26818 89
all 26819
imp 26820 89
imp 26821 1768
all 26822
all 26823
+ 26510 1748
s 26825
* 26826 5
s 26827
= 592 26828
imp 26829 89
all 26830
imp 26831 89
* 1 26828
+ 26833 142
= 17 26834
imp 26835 89
all 26836
imp 26837 89
imp 26838 89
imp 26832 26839
imp 26840 89
imp 26841 89
imp 26824 26842
imp 26843 89
imp 26844 89
imp 1493 26845
imp 26846 89
imp 26847 89
all 26848
imp 26849 89
imp 26850 89
all 26851
imp 26852 89
imp 26853 3202
imp 26854 89
imp 26855 89
imp 18017 26856
imp 26857 89
imp 26858 89
imp 26815 26859
imp 26860 89
imp 26861 89
all 26862
imp 26863 89
imp 26864 89
all 26865
imp 26866 89
imp 26867 89
all 26868
imp 26869 89
imp 26870 89
all 26871
imp 26872 89
imp 26812 26873
imp 26874 89
imp 26807 26875
imp 26876 89
= 18112 3989
imp 26878 89
all 26879
imp 26880 89
imp 26881 206
+ 4421 127
= 26883 3777
= 592 25638
imp 26885 89
all 26886
imp 26887 89
+ 25643 142
= 17 26889
imp 26890 89
all 26891
imp 26892 89
imp 26893 89
imp 26888 26894
imp 26895 89
imp 26896 89
imp 25635 26897
imp 26898 89
imp 26899 89
imp 1493 26900
imp 26901 89
imp 26902 89
all 26903
imp 26904 89
imp 26905 89
all 26906
imp 26907 89
imp 26908 2527
imp 26909 89
imp 26910 89
imp 18157 26911
imp 26912 89
imp 26913 89
imp 26884 26914
imp 26915 89
imp 26916 89
all 26917
imp 26918 89
imp 26919 89
all 26920
imp 26921 89
imp 26922 89
all 26923
imp 26924 89
imp 26925 89
all 26926
imp 26927 89
imp 17469 26928
imp 26929 89
imp 26882 26930
imp 26931 89
imp 26932 18189
imp 18111 26933
imp 26877 26934
imp 17961 26935
imp 17957 26936
all 26937
all 26938
all 26939
spec 18668 1978 6562
spec 26940 0 26941
spec 26801 127 26942
spec 26631 5 26943
spec 26497 542 26944
mp 5148 26945 26265
mp 20776 26946 6562
mp 26406 26947 6562
mp 25111 26948 6562
mp 26331 26949 6562
mp 23085 26276 26950
mp 23076 6562 26951
intro 26952
gen 26953
mp 23031 23067 26954
intro 26955
dne 26956
mp 23029 6562 26957
intro 26958
gen 26959
mp 22984 23020 26960
intro 26961
dne 26962
mp 22982 6562 26963
intro 26964
gen 26965
mp 22968 22973 26966
intro 26967
dne 26968
mp 22935 6562 26969
intro 26970
gen 26971
mp 22853 22927 26972
intro 26973
dne 26974
mp 22776 6562 26975
intro 26976
gen 26977
mp 22693 22768 26978
intro 26979
dne 26980
mp 22580 6562 26981
intro 26982
gen 26983
mp 22564 22572 26984
intro 26985
dne 26986
intro 26987
intro 26988
intro 26989
intro 26990
intro 26991
intro 26992
intro 26993
gen 26994
gen 26995
gen 26996
gen 26997
gen 26998
gen 26999
gen 27000
mp 5778 22561 27001
intro 27002
= 22582 20027
imp 27004 89
all 27005
imp 27006 89
imp 27007 206
= 22341 4719
imp 27009 89
all 27010
imp 27011 89
= 22347 4730
imp 22385 2527
imp 27014 89
imp 27015 89
imp 22630 27016
imp 27017 89
imp 27018 89
imp 27013 27019
imp 27020 89
imp 27021 89
all 27022
imp 27023 89
imp 27024 89
all 27025
imp 27026 89
imp 27027 89
all 27028
imp 27029 89
imp 27030 89
all 27031
imp 27032 89
imp 27012 27033
imp 27034 89
imp 27008 27035
imp 27036 89
imp 27037 89
all 27038
spec 22764 22320 22767
= 22696 16470
imp 27041 89
all 27042
imp 27043 89
imp 27044 206
+ 16470 1
= 27046 22694
imp 27047 89
all 27048
imp 27049 89
+ 16482 127
= 27051 5149
= 592 16494
imp 27053 89
all 27054
imp 27055 89
+ 16499 142
= 17 27057
imp 27058 89
all 27059
imp 27060 89
imp 27061 89
imp 27056 27062
imp 27063 89
imp 27064 89
imp 16491 27065
imp 27066 89
imp 27067 89
imp 1493 27068
imp 27069 89
imp 27070 89
all 27071
imp 27072 89
imp 27073 89
all 27074
imp 27075 89
imp 27076 2527
imp 27077 89
imp 27078 89
imp 22740 27079
imp 27080 89
imp 27081 89
imp 27052 27082
imp 27083 89
imp 27084 89
all 27085
imp 27086 89
imp 27087 89
all 27088
imp 27089 89
imp 27090 89
all 27091
imp 27092 89
imp 27093 89
all 27094
imp 27095 89
imp 27050 27096
imp 27097 89
imp 27045 27098
imp 27099 89
imp 27100 89
all 27101
spec 22923 5271 22926
= 4222 4214
imp 27104 89
all 27105
imp 27106 89
imp 27107 89
all 27108
imp 27109 89
imp 17450 89
all 27111
spec 22971 394 22972
+ 4700 8713
= 10682 27114
imp 27115 89
all 27116
imp 27117 89
imp 27118 89
all 27119
imp 27120 89
= 5428 1773
imp 27122 89
all 27123
imp 27124 89
imp 27125 206
= 6641 1748
imp 27127 89
all 27128
imp 27129 89
+ 2385 127
= 27131 2054
= 592 16234
imp 27133 89
all 27134
imp 27135 89
+ 16239 142
= 17 27137
imp 27138 89
all 27139
imp 27140 89
imp 27141 89
imp 27136 27142
imp 27143 89
imp 27144 89
imp 16231 27145
imp 27146 89
imp 27147 89
imp 1493 27148
imp 27149 89
imp 27150 89
all 27151
imp 27152 89
imp 27153 89
all 27154
imp 27155 89
imp 27156 2527
imp 27157 89
imp 27158 89
imp 5547 27159
imp 27160 89
imp 27161 89
imp 27132 27162
imp 27163 89
imp 27164 89
all 27165
imp 27166 89
imp 27167 89
all 27168
imp 27169 89
imp 27170 89
all 27171
imp 27172 89
imp 27173 89
all 27174
imp 27175 89
imp 27130 27176
imp 27177 89
imp 27126 27178
imp 27179 89
imp 27180 89
all 27181
spec 23018 1606 23019
+ 720 4470
+ 4207 4472
= 27184 27185
imp 27186 89
all 27187
imp 27188 89
imp 27189 89
all 27190
imp 27191 89
+ 12894 4472
= 4471 27193
imp 27194 89
all 27195
imp 27196 89
imp 27197 89
all 27198
imp 27199 89
+ 394 4470
+ 6134 4472
= 27201 27202
imp 27203 89
all 27204
imp 27205 89
imp 27206 89
all 27207
imp 27208 89
* 5 142
+ 27210 8989
= 4212 27211
= 542 3424
= 549 1746
+ 1137 59
= 4700 27215
+ 11974 3941
= 23086 27217
imp 27218 89
all 27219
imp 27220 89
imp 27221 89
all 27222
imp 27223 89
= 23077 3942
imp 27225 89
all 27226
imp 27227 89
imp 27228 89
all 27229
imp 27230 89
+ 1540 3939
+ 4900 3941
= 27232 27233
imp 27234 89
all 27235
imp 27236 89
imp 27237 89
all 27238
imp 27239 89
imp 27231 27240
imp 27224 27241
imp 27216 27242
imp 27214 27243
+ 6134 59
= 4207 27245
+ 11976 16985
= 23101 27247
imp 27248 89
all 27249
imp 27250 89
imp 27251 89
all 27252
imp 27253 89
= 23110 16986
imp 27255 89
all 27256
imp 27257 89
imp 27258 89
all 27259
imp 27260 89
+ 1748 16983
+ 4232 16985
= 27262 27263
imp 27264 89
all 27265
imp 27266 89
imp 27267 89
all 27268
imp 27269 89
imp 27261 27270
imp 27254 27271
imp 27246 27272
imp 4206 27273
all 27274
= 1540 23132
= 4900 23134
+ 1970 17228
+ 5600 17230
= 27278 27279
imp 27280 89
all 27281
imp 27282 89
imp 27283 89
all 27284
imp 27285 89
imp 23152 27286
imp 23144 27287
imp 27277 27288
imp 27276 27289
all 27290
all 27291
= 1748 23167
= 4232 4208
+ 4212 17693
= 23171 27295
imp 27296 89
all 27297
imp 27298 89
imp 27299 89
all 27300
imp 27301 89
+ 2091 17691
+ 4919 17693
= 27303 27304
imp 27305 89
all 27306
imp 27307 89
imp 27308 89
all 27309
imp 27310 89
imp 23187 27311
imp 27302 27312
imp 27294 27313
imp 27293 27314
all 27315
all 27316
all 27317
+ 720 142
= 1970 27319
= 5600 4208
+ 542 18179
= 27322 18182
imp 27323 89
all 27324
imp 27325 89
imp 27326 89
all 27327
imp 27328 89
+ 2054 18179
+ 4278 18181
= 27330 27331
imp 27332 89
all 27333
imp 27334 89
imp 27335 89
all 27336
imp 27337 89
imp 27329 27338
imp 23214 27339
imp 27321 27340
imp 27320 27341
all 27342
all 27343
all 27344
all 27345
= 2091 2595
+ 549 18649
= 27348 23243
imp 27349 89
all 27350
imp 27351 89
imp 27352 89
all 27353
imp 27354 89
+ 2083 18649
+ 3743 18651
= 27356 27357
imp 27358 89
all 27359
imp 27360 89
imp 27361 89
all 27362
imp 27363 89
imp 23258 27364
imp 27355 27365
imp 23205 27366
imp 27347 27367
all 27368
all 27369
all 27370
all 27371
all 27372
= 2054 2595
* 2091 542
= 27375 4208
+ 2046 19122
+ 14359 19124
= 27377 27378
imp 27379 89
all 27380
imp 27381 89
imp 27382 89
all 27383
imp 27384 89
imp 23294 27385
imp 23286 27386
imp 27376 27387
imp 27374 27388
all 27389
all 27390
all 27391
all 27392
all 27393
all 27394
+ 3759 19536
+ 4232 19538
= 27396 27397
imp 27398 89
all 27399
imp 27400 89
imp 27401 89
all 27402
imp 27403 89
imp 23332 27404
imp 23324 27405
imp 4209 27406
imp 23276 27407
all 27408
all 27409
all 27410
all 27411
all 27412
all 27413
all 27414
+ 1748 19823
= 27416 23371
imp 27417 89
all 27418
imp 27419 89
imp 27420 89
all 27421
imp 27422 89
imp 23369 27423
imp 23361 27424
imp 4209 27425
imp 4206 27426
all 27427
all 27428
all 27429
all 27430
all 27431
all 27432
all 27433
all 27434
spec 4253 1970 6562
spec 27435 542 27436
spec 27415 394 27437
spec 27395 142 27438
spec 27373 127 27439
spec 27346 17 27440
spec 27318 5 27441
spec 27292 142 27442
spec 27275 1 27443
spec 27244 142 27444
s 22346
= 5433 27446
imp 27447 89
all 27448
imp 27449 89
imp 27450 776
+ 27446 1
= 27452 4730
imp 27453 89
all 27454
imp 27455 89
+ 22358 127
= 27457 5443
+ 18259 3759
s 27459
= 184 27460
imp 27461 89
all 27462
imp 27463 89
imp 27464 1768
all 27465
all 27466
s 16399
s 27468
* 27469 5
s 27470
= 592 27471
imp 27472 89
all 27473
imp 27474 89
* 1 27471
+ 27476 142
= 17 27477
imp 27478 89
all 27479
imp 27480 89
imp 27481 89
imp 27475 27482
imp 27483 89
imp 27484 89
imp 27467 27485
imp 27486 89
imp 27487 89
imp 1493 27488
imp 27489 89
imp 27490 89
all 27491
imp 27492 89
imp 27493 89
all 27494
imp 27495 89
imp 27496 3202
imp 27497 89
imp 27498 89
imp 5481 27499
imp 27500 89
imp 27501 89
imp 27458 27502
imp 27503 89
imp 27504 89
all 27505
imp 27506 89
imp 27507 89
all 27508
imp 27509 89
imp 27510 89
all 27511
imp 27512 89
imp 27513 89
all 27514
imp 27515 89
imp 27456 27516
imp 27517 89
imp 27451 27518
imp 27519 89
= 5433 22346
imp 27521 89
all 27522
imp 27523 89
imp 27524 1054
+ 22346 1
= 27526 4730
imp 27527 89
all 27528
imp 27529 89
+ 22357 127
= 27531 5443
= 184 27459
imp 27533 89
all 27534
imp 27535 89
imp 27536 1768
all 27537
all 27538
* 27468 5
s 27540
= 592 27541
imp 27542 89
all 27543
imp 27544 89
* 1 27541
+ 27546 142
= 17 27547
imp 27548 89
all 27549
imp 27550 89
imp 27551 89
imp 27545 27552
imp 27553 89
imp 27554 89
imp 27539 27555
imp 27556 89
imp 27557 89
imp 1493 27558
imp 27559 89
imp 27560 89
all 27561
imp 27562 89
imp 27563 89
all 27564
imp 27565 89
imp 27566 10821
imp 27567 89
imp 27568 89
imp 5481 27569
imp 27570 89
imp 27571 89
imp 27532 27572
imp 27573 89
imp 27574 89
all 27575
imp 27576 89
imp 27577 89
all 27578
imp 27579 89
imp 27580 89
all 27581
imp 27582 89
imp 27583 89
all 27584
imp 27585 89
imp 27530 27586
imp 27587 89
imp 27525 27588
imp 27589 89
s 4731
+ 27591 1
= 27592 27446
imp 27593 89
all 27594
imp 27595 89
imp 27596 6946
= 27452 4731
imp 27598 89
all 27599
imp 27600 89
= 27457 17012
= 184 16795
imp 27603 89
all 27604
imp 27605 89
imp 27606 1768
all 27607
all 27608
s 5454
* 27610 5
s 27611
= 1772 27612
imp 27613 89
all 27614
imp 27615 89
* 1 27612
+ 27617 394
= 17 27618
imp 27619 89
all 27620
imp 27621 89
imp 27622 89
imp 27616 27623
imp 27624 89
imp 27625 89
imp 27609 27626
imp 27627 89
imp 27628 89
imp 1493 27629
imp 27630 89
imp 27631 89
all 27632
imp 27633 89
imp 27634 89
all 27635
imp 27636 89
imp 27496 25834
imp 27638 89
imp 27639 89
imp 27637 27640
imp 27641 89
imp 27642 89
imp 27602 27643
imp 27644 89
imp 27645 89
all 27646
imp 27647 89
imp 27648 89
all 27649
imp 27650 89
imp 27651 89
all 27652
imp 27653 89
imp 27654 89
all 27655
imp 27656 89
imp 27601 27657
imp 27658 89
imp 27597 27659
imp 27660 89
s 16396
= 23591 27662
imp 27663 89
all 27664
imp 27665 89
imp 27666 7077
+ 27662 1
= 27668 5150
imp 27669 89
all 27670
imp 27671 89
+ 16407 127
= 27673 17474
+ 18730 4309
s 27675
= 184 27676
imp 27677 89
all 27678
imp 27679 89
imp 27680 1768
all 27681
all 27682
+ 17773 2046
s 27684
s 27685
* 27686 5
s 27687
= 592 27688
imp 27689 89
all 27690
imp 27691 89
* 1 27688
+ 27693 142
= 17 27694
imp 27695 89
all 27696
imp 27697 89
imp 27698 89
imp 27692 27699
imp 27700 89
imp 27701 89
imp 27683 27702
imp 27703 89
imp 27704 89
imp 1493 27705
imp 27706 89
imp 27707 89
all 27708
imp 27709 89
imp 27710 89
all 27711
imp 27712 89
imp 27713 25442
imp 27714 89
imp 27715 89
imp 23636 27716
imp 27717 89
imp 27718 89
imp 27674 27719
imp 27720 89
imp 27721 89
all 27722
imp 27723 89
imp 27724 89
all 27725
imp 27726 89
imp 27727 89
all 27728
imp 27729 89
imp 27730 89
all 27731
imp 27732 89
imp 27672 27733
imp 27734 89
imp 27667 27735
imp 27736 89
= 5151 16396
imp 27738 89
all 27739
imp 27740 89
imp 27741 2037
+ 16396 1
= 27743 5149
imp 27744 89
all 27745
imp 27746 89
+ 4959 127
= 27748 4922
= 184 27675
imp 27750 89
all 27751
imp 27752 89
imp 27753 1768
all 27754
all 27755
* 27685 5
s 27757
= 592 27758
imp 27759 89
all 27760
imp 27761 89
* 1 27758
+ 27763 142
= 17 27764
imp 27765 89
all 27766
imp 27767 89
imp 27768 89
imp 27762 27769
imp 27770 89
imp 27771 89
imp 27756 27772
imp 27773 89
imp 27774 89
imp 1493 27775
imp 27776 89
imp 27777 89
all 27778
imp 27779 89
imp 27780 89
all 27781
imp 27782 89
imp 27783 2125
imp 27784 89
imp 27785 89
imp 5198 27786
imp 27787 89
imp 27788 89
imp 27749 27789
imp 27790 89
imp 27791 89
all 27792
imp 27793 89
imp 27794 89
all 27795
imp 27796 89
imp 27797 89
all 27798
imp 27799 89
imp 27800 89
all 27801
imp 27802 89
imp 27747 27803
imp 27804 89
imp 27742 27805
imp 27806 89
= 5151 27662
imp 27808 89
all 27809
imp 27810 89
imp 27811 206
= 27668 5149
imp 27813 89
all 27814
imp 27815 89
= 27673 4922
imp 27713 2527
imp 27818 89
imp 27819 89
imp 5198 27820
imp 27821 89
imp 27822 89
imp 27817 27823
imp 27824 89
imp 27825 89
all 27826
imp 27827 89
imp 27828 89
all 27829
imp 27830 89
imp 27831 89
all 27832
imp 27833 89
imp 27834 89
all 27835
imp 27836 89
imp 27816 27837
imp 27838 89
imp 27812 27839
imp 27840 89
= 549 143
imp 27841 27842
imp 27807 27843
imp 27737 27844
= 23668 4969
imp 27846 89
all 27847
imp 27848 89
imp 27849 9068
+ 4969 1
= 27851 4930
imp 27852 89
all 27853
imp 27854 89
s 22349
+ 27856 127
= 27857 17962
+ 23720 3778
s 27859
= 184 27860
imp 27861 89
all 27862
imp 27863 89
imp 27864 1768
all 27865
all 27866
s 27460
* 27868 5
s 27869
= 592 27870
imp 27871 89
all 27872
imp 27873 89
* 1 27870
+ 27875 142
= 17 27876
imp 27877 89
all 27878
imp 27879 89
imp 27880 89
imp 27874 27881
imp 27882 89
imp 27883 89
imp 27867 27884
imp 27885 89
imp 27886 89
imp 1493 27887
imp 27888 89
imp 27889 89
all 27890
imp 27891 89
imp 27892 89
all 27893
imp 27894 89
imp 27895 23642
imp 27896 89
imp 27897 89
imp 23719 27898
imp 27899 89
imp 27900 89
imp 27858 27901
imp 27902 89
imp 27903 89
all 27904
imp 27905 89
imp 27906 89
all 27907
imp 27908 89
imp 27909 89
all 27910
imp 27911 89
imp 27912 89
all 27913
imp 27914 89
imp 27855 27915
imp 27916 89
imp 27850 27917
imp 27918 89
= 16767 4968
imp 27920 89
all 27921
imp 27922 89
imp 27923 796
+ 4968 1
= 27925 4722
imp 27926 89
all 27927
imp 27928 89
+ 22349 127
= 27930 16783
= 184 27859
imp 27932 89
all 27933
imp 27934 89
imp 27935 1768
all 27936
all 27937
* 27460 5
s 27939
= 592 27940
imp 27941 89
all 27942
imp 27943 89
* 1 27940
+ 27945 142
= 17 27946
imp 27947 89
all 27948
imp 27949 89
imp 27950 89
imp 27944 27951
imp 27952 89
imp 27953 89
imp 27938 27954
imp 27955 89
imp 27956 89
imp 1493 27957
imp 27958 89
imp 27959 89
all 27960
imp 27961 89
imp 27962 89
all 27963
imp 27964 89
imp 27965 2453
imp 27966 89
imp 27967 89
imp 16822 27968
imp 27969 89
imp 27970 89
imp 27931 27971
imp 27972 89
imp 27973 89
all 27974
imp 27975 89
imp 27976 89
all 27977
imp 27978 89
imp 27979 89
all 27980
imp 27981 89
imp 27982 89
all 27983
imp 27984 89
imp 27929 27985
imp 27986 89
imp 27924 27987
imp 27988 89
= 16767 4969
imp 27990 89
all 27991
imp 27992 89
imp 27993 206
= 27851 4722
imp 27995 89
all 27996
imp 27997 89
= 27857 16783
imp 27895 2527
imp 28000 89
imp 28001 89
imp 16822 28002
imp 28003 89
imp 28004 89
imp 27999 28005
imp 28006 89
imp 28007 89
all 28008
imp 28009 89
imp 28010 89
all 28011
imp 28012 89
imp 28013 89
all 28014
imp 28015 89
imp 28016 89
all 28017
imp 28018 89
imp 27998 28019
imp 28020 89
imp 27994 28021
imp 28022 89
= 720 8
imp 28023 28024
imp 27989 28025
imp 27919 28026
all 28027
= 23899 22358
imp 28029 89
all 28030
imp 28031 89
imp 28032 776
+ 22358 1
= 28034 17012
imp 28035 89
all 28036
imp 28037 89
+ 27468 127
= 28039 5454
+ 23950 3777
s 28041
= 184 28042
imp 28043 89
all 28044
imp 28045 89
imp 28046 1768
all 28047
all 28048
s 27676
* 28050 5
s 28051
= 592 28052
imp 28053 89
all 28054
imp 28055 89
* 1 28052
+ 28057 142
= 17 28058
imp 28059 89
all 28060
imp 28061 89
imp 28062 89
imp 28056 28063
imp 28064 89
imp 28065 89
imp 28049 28066
imp 28067 89
imp 28068 89
imp 1493 28069
imp 28070 89
imp 28071 89
all 28072
imp 28073 89
imp 28074 89
all 28075
imp 28076 89
imp 28077 3202
imp 28078 89
imp 28079 89
imp 23949 28080
imp 28081 89
imp 28082 89
imp 28040 28083
imp 28084 89
imp 28085 89
all 28086
imp 28087 89
imp 28088 89
all 28089
imp 28090 89
imp 28091 89
all 28092
imp 28093 89
imp 28094 89
all 28095
imp 28096 89
imp 28038 28097
imp 28098 89
imp 28033 28099
imp 28100 89
= 17013 22357
imp 28102 89
all 28103
imp 28104 89
imp 28105 796
+ 22357 1
= 28107 5443
imp 28108 89
all 28109
imp 28110 89
+ 16399 127
= 28112 5453
= 184 28041
imp 28114 89
all 28115
imp 28116 89
imp 28117 1768
all 28118
all 28119
* 27676 5
s 28121
= 592 28122
imp 28123 89
all 28124
imp 28125 89
* 1 28122
+ 28127 142
= 17 28128
imp 28129 89
all 28130
imp 28131 89
imp 28132 89
imp 28126 28133
imp 28134 89
imp 28135 89
imp 28120 28136
imp 28137 89
imp 28138 89
imp 1493 28139
imp 28140 89
imp 28141 89
all 28142
imp 28143 89
imp 28144 89
all 28145
imp 28146 89
imp 28147 2453
imp 28148 89
imp 28149 89
imp 17067 28150
imp 28151 89
imp 28152 89
imp 28113 28153
imp 28154 89
imp 28155 89
all 28156
imp 28157 89
imp 28158 89
all 28159
imp 28160 89
imp 28161 89
all 28162
imp 28163 89
imp 28164 89
all 28165
imp 28166 89
imp 28111 28167
imp 28168 89
imp 28106 28169
imp 28170 89
= 17013 22358
imp 28172 89
all 28173
imp 28174 89
imp 28175 206
= 28034 5443
imp 28177 89
all 28178
imp 28179 89
= 28039 5453
imp 28077 2527
imp 28182 89
imp 28183 89
imp 17067 28184
imp 28185 89
imp 28186 89
imp 28181 28187
imp 28188 89
imp 28189 89
all 28190
imp 28191 89
imp 28192 89
all 28193
imp 28194 89
imp 28195 89
all 28196
imp 28197 89
imp 28198 89
all 28199
imp 28200 89
imp 28180 28201
imp 28202 89
imp 28176 28203
imp 28204 89
imp 28205 3414
imp 28171 28206
imp 28101 28207
all 28208
all 28209
= 24128 591
imp 28211 89
all 28212
imp 28213 89
imp 28214 776
= 592 17474
imp 28216 89
all 28217
imp 28218 89
= 2487 5171
imp 24175 3392
imp 28221 89
imp 28222 89
imp 28220 28223
imp 28224 89
imp 28225 89
all 28226
imp 28227 89
imp 28228 89
all 28229
imp 28230 89
imp 28231 89
all 28232
imp 28233 89
imp 28234 89
all 28235
imp 28236 89
imp 28219 28237
imp 28238 89
imp 28215 28239
imp 28240 89
= 17475 142
imp 28242 89
all 28243
imp 28244 89
imp 28245 796
= 143 4922
imp 28247 89
all 28248
imp 28249 89
= 2376 5170
imp 17529 2456
imp 28252 89
imp 28253 89
imp 28251 28254
imp 28255 89
imp 28256 89
all 28257
imp 28258 89
imp 28259 89
all 28260
imp 28261 89
imp 28262 89
all 28263
imp 28264 89
imp 28265 89
all 28266
imp 28267 89
imp 28250 28268
imp 28269 89
imp 28246 28270
imp 28271 89
= 17475 591
imp 28273 89
all 28274
imp 28275 89
imp 28276 206
= 592 4922
imp 28278 89
all 28279
imp 28280 89
= 2487 5170
imp 17529 2530
imp 28283 89
imp 28284 89
imp 28282 28285
imp 28286 89
imp 28287 89
all 28288
imp 28289 89
imp 28290 89
all 28291
imp 28292 89
imp 28293 89
all 28294
imp 28295 89
imp 28296 89
all 28297
imp 28298 89
imp 28281 28299
imp 28300 89
imp 28277 28301
imp 28302 89
imp 28303 3414
imp 28272 28304
imp 28241 28305
all 28306
all 28307
all 28308
spec 3421 4920 6562
spec 28309 4917 28310
spec 28210 542 28311
spec 28028 127 28312
spec 27845 17 28313
= 23591 5
imp 28315 89
all 28316
imp 28317 89
imp 28318 7077
= 8 5150
imp 28320 89
all 28321
imp 28322 89
= 1746 17474
imp 1835 25442
imp 28325 89
imp 28326 89
imp 23636 28327
imp 28328 89
imp 28329 89
imp 28324 28330
imp 28331 89
imp 28332 89
all 28333
imp 28334 89
imp 28335 89
all 28336
imp 28337 89
imp 28338 89
all 28339
imp 28340 89
imp 28341 89
all 28342
imp 28343 89
imp 28323 28344
imp 28345 89
imp 28319 28346
imp 28347 89
s 4917
+ 16645 1773
= 28350 1
* 720 1970
+ 549 28352
+ 51 28353
= 1 27446
= 27446 1
+ 28353 51
+ 720 6159
+ 28358 51
= 28359 1
+ 51 28352
+ 549 28361
+ 720 246
+ 51 7673
= 28363 28364
+ 1540 8
+ 5 7745
= 28366 28367
all 28368
spec 34 549 6562
spec 28369 51 28370
spec 28365 28352 28371
+ 28352 51
+ 549 28373
+ 720 24553
= 28375 7673
+ 6159 1
+ 1 6159
= 28377 28378
spec 15 28352 6562
spec 28379 51 28380
refl 28374
law 28382
subst 28376 28373 28361 28381 28383
+ 28358 1
+ 720 28377
= 28385 28386
+ 1540 5
+ 28388 1
= 28389 28366
all 28390
spec 23 549 6562
spec 28391 28352 28392
spec 28387 51 28393
subst 28360 28374 28362 28384 28394
subst 28360 28362 28354 28372 28395
s 28353
= 1 28359
+ 28353 0
s 28399
+ 28358 0
s 28401
= 28402 208
add0 28353
law 28404
refl 28400
law 28406
subst 28403 28399 28353 28405 28407
addS 28353 0
law 28409
subst 28360 28400 28397 28408 28410
refl 28357
law 28412
subst 28398 28357 28397 28411 28413
= 27446 208
= 22346 1
+ 28352 549
spec 28379 549 28380
+ 1 720
= 22346 28419
* 1 2091
= 8713 28421
spec 66 1970 6562
spec 28422 720 28423
refl 4917
law 28425
subst 28420 4916 28352 28424 28426
subst 28416 28417 28353 28418 28427
refl 28349
law 28429
subst 28415 4917 28353 28428 28430
subst 28356 28397 28357 28414 28431
subst 28356 28357 28354 28396 28432
subst 28355 28349 28354 28433 28430
+ 51 549
+ 28352 28435
+ 51 720
+ 6159 28437
= 28438 1
+ 51 28417
+ 6159 720
+ 51 28441
= 28442 246
refl 28440
law 28444
subst 28443 28417 28353 28418 28445
+ 6159 246
+ 51 28377
= 28447 28448
+ 24537 8
+ 5 24558
= 28450 28451
all 28452
spec 34 28352 6562
spec 28453 51 28454
spec 28449 549 28455
subst 28439 28440 28354 28446 28456
+ 28352 1808
+ 6159 1773
= 28459 28377
= 1773 1
+ 549 51
= 7673 28419
spec 15 549 6562
spec 28463 51 28464
+ 720 51
= 1 28466
= 28466 1
+ 549 0
s 28469
+ 720 0
s 28471
= 28472 208
add0 549
law 28474
refl 28470
law 28476
subst 28473 28469 549 28475 28477
addS 549 0
law 28479
subst 28468 28470 1808 28478 28480
refl 28462
law 28482
subst 28467 28462 1808 28481 28483
subst 28461 28462 28435 28465 28484
refl 28458
law 28486
subst 28460 1808 28435 28485 28487
+ 1 1773
= 28350 28489
refl 5282
law 28491
subst 28490 4916 28352 28424 28492
subst 28351 28458 28436 28488 28493
subst 28351 28436 28354 28457 28494
subst 28351 28354 28349 28434 28495
= 7 16482
imp 28497 89
all 28498
imp 28499 89
imp 28500 7077
+ 16482 1
= 28502 5
imp 28503 89
all 28504
imp 28505 89
+ 5323 127
= 28507 142
+ 18730 4421
= 184 28509
imp 28510 89
all 28511
imp 28512 89
imp 28513 1768
all 28514
all 28515
+ 17773 7144
s 28517
* 28518 5
s 28519
= 592 28520
imp 28521 89
all 28522
imp 28523 89
* 1 28520
+ 28525 142
= 17 28526
imp 28527 89
all 28528
imp 28529 89
imp 28530 89
imp 28524 28531
imp 28532 89
imp 28533 89
imp 28516 28534
imp 28535 89
imp 28536 89
imp 1493 28537
imp 28538 89
imp 28539 89
all 28540
imp 28541 89
imp 28542 89
all 28543
imp 28544 89
imp 28545 25442
imp 28546 89
imp 28547 89
imp 2193 28548
imp 28549 89
imp 28550 89
imp 28508 28551
imp 28552 89
imp 28553 89
all 28554
imp 28555 89
imp 28556 89
all 28557
imp 28558 89
imp 28559 89
all 28560
imp 28561 89
imp 28562 89
all 28563
imp 28564 89
imp 28506 28565
imp 28566 89
imp 28501 28567
imp 28568 89
= 16648 1
+ 1540 10337
+ 51 28571
= 1 4731
= 4731 1
+ 28571 51
= 24855 1
+ 51 10337
+ 1540 28577
+ 1748 246
+ 51 7809
= 28579 28580
+ 1970 8
+ 5 9109
= 28582 28583
all 28584
spec 34 1540 6562
spec 28585 51 28586
spec 28581 10337 28587
+ 10337 51
+ 1540 28589
= 24873 7809
+ 10055 1
+ 1 10055
= 28592 28593
spec 15 10337 6562
spec 28594 51 28595
refl 28590
law 28597
subst 28591 28589 28577 28596 28598
+ 24851 1
+ 1748 28592
= 28600 28601
+ 1970 5
+ 28603 1
= 28604 28582
all 28605
spec 23 1540 6562
spec 28606 10337 28607
spec 28602 51 28608
subst 28576 28590 28578 28599 28609
subst 28576 28578 28572 28588 28610
s 28571
= 1 24855
+ 28571 0
s 28614
= 24900 208
add0 28571
law 28617
refl 28615
law 28619
subst 28616 28614 28571 28618 28620
addS 28571 0
law 28622
subst 28576 28615 28612 28621 28623
refl 28575
law 28625
subst 28613 28575 28612 28624 28626
= 4731 208
= 4730 1
+ 10337 1540
spec 28594 1540 28595
= 4730 24737
spec 28422 1748 28423
refl 4920
law 28634
subst 28632 4919 10337 28633 28635
subst 28629 28630 28571 28631 28636
refl 22854
law 28638
subst 28628 4920 28571 28637 28639
subst 28574 28612 28575 28627 28640
subst 28574 28575 28572 28611 28641
subst 28573 22854 28572 28642 28639
+ 10337 24696
= 24932 1
+ 51 28630
= 24936 246
refl 28646
law 28648
subst 28647 28630 28571 28631 28649
+ 10055 246
+ 51 28592
= 28651 28652
+ 10329 8
+ 5 24877
= 28654 28655
all 28656
spec 34 10337 6562
spec 28657 51 28658
spec 28653 1540 28659
subst 28645 28646 28572 28650 28660
+ 10337 1978
= 24956 28592
refl 28662
law 28664
subst 28663 1978 24696 24760 28665
+ 1 2420
= 16648 28667
refl 5284
law 28669
subst 28668 4919 10337 28633 28670
subst 28570 28662 28644 28666 28671
subst 28570 28644 28572 28661 28672
subst 28570 28572 22854 28643 28673
subst 28569 5284 22854 28674 6562
subst 28348 5282 28349 28496 28675
mp 27661 28314 28676
mp 27590 28677 6562
= 5151 5
imp 28679 89
all 28680
imp 28681 89
imp 28682 1054
= 8 5149
imp 28684 89
all 28685
imp 28686 89
= 1746 4922
imp 5198 20110
imp 28689 89
imp 28690 89
imp 28688 28691
imp 28692 89
imp 28693 89
all 28694
imp 28695 89
imp 28696 89
all 28697
imp 28698 89
imp 28699 89
all 28700
imp 28701 89
imp 28702 89
all 28703
imp 28704 89
imp 28687 28705
imp 28706 89
imp 28683 28707
imp 28708 89
imp 28500 1054
imp 28545 10821
imp 28711 89
imp 28712 89
imp 2193 28713
imp 28714 89
imp 28715 89
imp 28508 28716
imp 28717 89
imp 28718 89
all 28719
imp 28720 89
imp 28721 89
all 28722
imp 28723 89
imp 28724 89
all 28725
imp 28726 89
imp 28727 89
all 28728
imp 28729 89
imp 28506 28730
imp 28731 89
imp 28710 28732
imp 28733 89
subst 28734 4920 4920 28635 6562
subst 28709 5282 28349 28496 28735
mp 27520 28678 28736
mp 27213 27445 28737
= 4700 1
* 8 142
* 18 394
= 28741 1
+ 8989 27210
+ 1137 1498
= 1 28744
+ 1137 1
+ 1 1137
= 28746 28747
spec 15 27210 6562
spec 28748 8989 28749
refl 27211
law 28751
subst 28745 27211 28743 28750 28752
* 13 142
+ 5 17
* 28755 1
+ 59 70
= 28756 28757
spec 80 1 6562
spec 79 5 28759
spec 28758 142 28760
= 28741 9767
= 25 42
spec 15 5 6562
spec 28763 1 28764
refl 28740
law 28766
subst 28762 8 13 28765 28767
subst 28742 28754 28743 28761 28768
subst 28742 28743 27211 28753 28769
= 4700 9767
imp 17912 796
imp 5547 25871
imp 28773 89
imp 28774 89
imp 17918 28775
imp 28776 89
imp 28777 89
all 28778
imp 28779 89
imp 28780 89
all 28781
imp 28782 89
imp 28783 89
all 28784
imp 28785 89
imp 28786 89
all 28787
imp 28788 89
imp 17917 28789
imp 28790 89
imp 28772 28791
imp 28792 89
= 18200 1773
imp 28794 89
all 28795
imp 28796 89
imp 28797 6907
= 6641 2420
imp 28799 89
all 28800
imp 28801 89
= 27131 2055
imp 27156 17815
imp 28804 89
imp 28805 89
imp 18364 28806
imp 28807 89
imp 28808 89
imp 28803 28809
imp 28810 89
imp 28811 89
all 28812
imp 28813 89
imp 28814 89
all 28815
imp 28816 89
imp 28817 89
all 28818
imp 28819 89
imp 28820 89
all 28821
imp 28822 89
imp 28802 28823
imp 28824 89
imp 28798 28825
imp 28826 89
= 18670 1978
imp 28828 89
all 28829
imp 28830 89
imp 28831 6946
= 6683 2385
imp 28833 89
all 28834
imp 28835 89
+ 2092 127
= 28837 3989
= 592 17859
imp 28839 89
all 28840
imp 28841 89
+ 17864 142
= 17 28843
imp 28844 89
all 28845
imp 28846 89
imp 28847 89
imp 28842 28848
imp 28849 89
imp 28850 89
imp 17856 28851
imp 28852 89
imp 28853 89
imp 1493 28854
imp 28855 89
imp 28856 89
all 28857
imp 28858 89
imp 28859 89
all 28860
imp 28861 89
imp 28862 25834
imp 28863 89
imp 28864 89
imp 18836 28865
imp 28866 89
imp 28867 89
imp 28838 28868
imp 28869 89
imp 28870 89
all 28871
imp 28872 89
imp 28873 89
all 28874
imp 28875 89
imp 28876 89
all 28877
imp 28878 89
imp 28879 89
all 28880
imp 28881 89
imp 28836 28882
imp 28883 89
imp 28832 28884
imp 28885 89
imp 18389 776
imp 12249 3202
imp 28888 89
imp 28889 89
imp 4448 28890
imp 28891 89
imp 28892 89
imp 18395 28893
imp 28894 89
imp 28895 89
all 28896
imp 28897 89
imp 28898 89
all 28899
imp 28900 89
imp 28901 89
all 28902
imp 28903 89
imp 28904 89
all 28905
imp 28906 89
imp 18394 28907
imp 28908 89
imp 28887 28909
imp 28910 89
= 4403 1978
imp 28912 89
all 28913
imp 28914 89
imp 28915 206
= 6683 1970
imp 28917 89
all 28918
imp 28919 89
= 28837 2083
imp 28862 2527
imp 28922 89
imp 28923 89
imp 4448 28924
imp 28925 89
imp 28926 89
imp 28921 28927
imp 28928 89
imp 28929 89
all 28930
imp 28931 89
imp 28932 89
all 28933
imp 28934 89
imp 28935 89
all 28936
imp 28937 89
imp 28938 89
all 28939
imp 28940 89
imp 28920 28941
imp 28942 89
imp 28916 28943
imp 28944 89
= 542 25
imp 28945 28946
imp 28911 28947
imp 28886 28948
= 19143 2420
imp 28950 89
all 28951
imp 28952 89
imp 28953 7077
= 5428 2092
imp 28955 89
all 28956
imp 28957 89
= 26282 7144
imp 26307 25442
imp 28960 89
imp 28961 89
imp 19308 28962
imp 28963 89
imp 28964 89
imp 28959 28965
imp 28966 89
imp 28967 89
all 28968
imp 28969 89
imp 28970 89
all 28971
imp 28972 89
imp 28973 89
all 28974
imp 28975 89
imp 28976 89
all 28977
imp 28978 89
imp 28958 28979
imp 28980 89
imp 28954 28981
imp 28982 89
imp 18861 796
imp 12442 2453
imp 28985 89
imp 28986 89
imp 3917 28987
imp 28988 89
imp 28989 89
imp 18867 28990
imp 28991 89
imp 28992 89
all 28993
imp 28994 89
imp 28995 89
all 28996
imp 28997 89
imp 28998 89
all 28999
imp 29000 89
imp 29001 89
all 29002
imp 29003 89
imp 18866 29004
imp 29005 89
imp 28984 29006
imp 29007 89
imp 26280 206
imp 26307 2527
imp 29010 89
imp 29011 89
imp 3917 29012
imp 29013 89
imp 29014 89
imp 26283 29015
imp 29016 89
imp 29017 89
all 29018
imp 29019 89
imp 29020 89
all 29021
imp 29022 89
imp 29023 89
all 29024
imp 29025 89
imp 29026 89
all 29027
imp 29028 89
imp 5432 29029
imp 29030 89
imp 29009 29031
imp 29032 89
= 549 8
imp 29033 29034
imp 29008 29035
imp 28983 29036
all 29037
= 25526 2385
imp 29039 89
all 29040
imp 29041 89
imp 29042 776
= 4403 2055
imp 29044 89
all 29045
imp 29046 89
= 26443 5520
imp 26468 3202
imp 29049 89
imp 29050 89
imp 25571 29051
imp 29052 89
imp 29053 89
imp 29048 29054
imp 29055 89
imp 29056 89
all 29057
imp 29058 89
imp 29059 89
all 29060
imp 29061 89
imp 29062 89
all 29063
imp 29064 89
imp 29065 89
all 29066
imp 29067 89
imp 29047 29068
imp 29069 89
imp 29043 29070
imp 29071 89
imp 25755 796
imp 25786 2453
imp 29074 89
imp 29075 89
imp 16961 29076
imp 29077 89
imp 29078 89
imp 25762 29079
imp 29080 89
imp 29081 89
all 29082
imp 29083 89
imp 29084 89
all 29085
imp 29086 89
imp 29087 89
all 29088
imp 29089 89
imp 29090 89
all 29091
imp 29092 89
imp 25760 29093
imp 29094 89
imp 29073 29095
imp 29096 89
imp 26492 3414
imp 29097 29098
imp 29072 29099
all 29100
all 29101
= 25618 591
imp 29103 89
all 29104
imp 29105 89
imp 29106 776
= 592 3989
imp 29108 89
all 29109
imp 29110 89
= 2487 4421
imp 25663 3392
imp 29113 89
imp 29114 89
imp 29112 29115
imp 29116 89
imp 29117 89
all 29118
imp 29119 89
imp 29120 89
all 29121
imp 29122 89
imp 29123 89
all 29124
imp 29125 89
imp 29126 89
all 29127
imp 29128 89
imp 29111 29129
imp 29130 89
imp 29107 29131
imp 29132 89
= 17161 591
imp 29134 89
all 29135
imp 29136 89
imp 29137 206
= 2487 4309
imp 17206 2530
imp 29140 89
imp 29141 89
imp 29139 29142
imp 29143 89
imp 29144 89
all 29145
imp 29146 89
imp 29147 89
all 29148
imp 29149 89
imp 29150 89
all 29151
imp 29152 89
imp 29153 89
all 29154
imp 29155 89
imp 16766 29156
imp 29157 89
imp 29138 29158
imp 29159 89
imp 29160 3414
imp 17623 29161
imp 29133 29162
all 29163
all 29164
all 29165
spec 3421 1540 6562
spec 29166 549 29167
spec 29102 394 29168
spec 29038 5 29169
spec 28949 1 29170
mp 28827 29171 6562
mp 28793 29172 6562
mp 27180 29173 6562
refl 4212
law 29175
subst 28771 394 8 29174 29176
subst 28739 28740 27211 28770 29177
mp 27212 28738 29178
imp 18389 2037
imp 12249 2125
imp 29181 89
imp 29182 89
imp 4448 29183
imp 29184 89
imp 29185 89
imp 18395 29186
imp 29187 89
imp 29188 89
all 29189
imp 29190 89
imp 29191 89
all 29192
imp 29193 89
imp 29194 89
all 29195
imp 29196 89
imp 29197 89
all 29198
imp 29199 89
imp 18394 29200
imp 29201 89
imp 29180 29202
imp 29203 89
= 6641 2091
imp 29205 89
all 29206
imp 29207 89
= 6683 2054
imp 29209 89
all 29210
imp 29211 89
imp 18888 23094
imp 28911 29213
imp 27807 29214
imp 29212 29215
imp 5148 29216
= 5428 2083
imp 29218 89
all 29219
imp 29220 89
imp 27923 6907
imp 27965 17815
imp 29223 89
imp 29224 89
imp 16822 29225
imp 29226 89
imp 29227 89
imp 27931 29228
imp 29229 89
imp 29230 89
all 29231
imp 29232 89
imp 29233 89
all 29234
imp 29235 89
imp 29236 89
all 29237
imp 29238 89
imp 29239 89
all 29240
imp 29241 89
imp 27929 29242
imp 29243 89
imp 29222 29244
imp 29245 89
= 23101 16986
imp 29247 89
all 29248
imp 29249 89
imp 29250 89
all 29251
imp 29252 89
imp 25810 29253
imp 29008 29254
imp 29246 29255
imp 29221 29256
imp 16762 29257
all 29258
= 4403 2046
imp 29260 89
all 29261
imp 29262 89
imp 28105 776
imp 28147 3202
imp 29265 89
imp 29266 89
imp 17067 29267
imp 29268 89
imp 29269 89
imp 28113 29270
imp 29271 89
imp 29272 89
all 29273
imp 29274 89
imp 29275 89
all 29276
imp 29277 89
imp 29278 89
all 29279
imp 29280 89
imp 29281 89
all 29282
imp 29283 89
imp 28111 29284
imp 29285 89
imp 29264 29286
imp 29287 89
imp 25951 17238
imp 29097 29289
imp 29288 29290
imp 29263 29291
imp 17007 29292
all 29293
all 29294
+ 4958 142
= 17475 29296
imp 29297 89
all 29298
imp 29299 89
imp 29300 776
+ 29296 1
= 29302 4922
imp 29303 89
all 29304
imp 29305 89
+ 17773 549
+ 29307 127
= 29308 5170
+ 24176 2091
= 184 29310
imp 29311 89
all 29312
imp 29313 89
imp 29314 1768
all 29315
all 29316
+ 23720 1748
s 29318
* 29319 5
s 29320
= 592 29321
imp 29322 89
all 29323
imp 29324 89
* 1 29321
+ 29326 142
= 17 29327
imp 29328 89
all 29329
imp 29330 89
imp 29331 89
imp 29325 29332
imp 29333 89
imp 29334 89
imp 29317 29335
imp 29336 89
imp 29337 89
imp 1493 29338
imp 29339 89
imp 29340 89
all 29341
imp 29342 89
imp 29343 89
all 29344
imp 29345 89
imp 29346 3202
imp 29347 89
imp 29348 89
imp 17529 29349
imp 29350 89
imp 29351 89
imp 29309 29352
imp 29353 89
imp 29354 89
all 29355
imp 29356 89
imp 29357 89
all 29358
imp 29359 89
imp 29360 89
all 29361
imp 29362 89
imp 29363 89
all 29364
imp 29365 89
imp 29306 29366
imp 29367 89
imp 29301 29368
imp 29369 89
imp 17623 26087
imp 29370 29371
imp 17473 29372
imp 17469 29373
all 29374
all 29375
all 29376
spec 18198 720 6562
spec 29377 549 29378
spec 29295 127 29379
spec 29259 5 29380
spec 29217 142 29381
= 5428 2496
imp 29383 89
all 29384
imp 29385 89
= 18670 5
imp 29387 89
all 29388
imp 29389 89
= 4403 5
imp 29391 89
all 29392
imp 29393 89
imp 29390 29394
imp 26246 29395
= 3872 17
imp 29397 89
all 29398
imp 29399 89
imp 123 25377
imp 29400 29401
all 29402
spec 140 1978 6562
spec 29403 2826 29404
spec 29396 1970 29405
spec 117 1978 6562
mp 29386 29406 29407
mp 18204 29408 6562
mp 5432 29382 29409
= 16214 2091
imp 29411 89
all 29412
imp 29413 89
= 6641 11727
imp 29415 89
all 29416
imp 29417 89
= 6683 2826
imp 29419 89
all 29420
imp 29421 89
= 17712 5
imp 29423 89
all 29424
imp 29425 89
imp 29426 21465
imp 29422 29427
= 5428 5
imp 29429 89
all 29430
imp 29431 89
imp 123 29432
imp 7393 29433
all 29434
spec 140 1808 6562
spec 29435 12592 29436
spec 29428 1970 29437
spec 117 1808 6562
mp 29418 29438 29439
mp 29414 29440 6562
mp 29208 29410 29441
mp 27590 29442 6562
mp 28793 29443 6562
mp 29204 29444 6562
mp 27209 29179 29445
= 5433 28350
imp 29447 89
all 29448
imp 29449 89
imp 29450 776
+ 28350 1
= 29452 4730
imp 29453 89
all 29454
imp 29455 89
+ 16695 2385
+ 29457 127
= 29458 5443
+ 18259 5520
= 184 29460
imp 29461 89
all 29462
imp 29463 89
imp 29464 1768
all 29465
all 29466
s 16484
* 29468 5
s 29469
= 592 29470
imp 29471 89
all 29472
imp 29473 89
* 1 29470
+ 29475 142
= 17 29476
imp 29477 89
all 29478
imp 29479 89
imp 29480 89
imp 29474 29481
imp 29482 89
imp 29483 89
imp 29467 29484
imp 29485 89
imp 29486 89
imp 1493 29487
imp 29488 89
imp 29489 89
all 29490
imp 29491 89
imp 29492 89
all 29493
imp 29494 89
imp 29495 3202
imp 29496 89
imp 29497 89
imp 5481 29498
imp 29499 89
imp 29500 89
imp 29459 29501
imp 29502 89
imp 29503 89
all 29504
imp 29505 89
imp 29506 89
all 29507
imp 29508 89
imp 29509 89
all 29510
imp 29511 89
imp 29512 89
all 29513
imp 29514 89
imp 29456 29515
imp 29516 89
imp 29451 29517
imp 29518 89
= 17712 2054
imp 29520 89
all 29521
imp 29522 89
= 5151 16482
imp 29524 89
all 29525
imp 29526 89
imp 29527 1054
= 28502 5149
imp 29529 89
all 29530
imp 29531 89
= 28507 4922
imp 5198 28713
imp 29534 89
imp 29535 89
imp 29533 29536
imp 29537 89
imp 29538 89
all 29539
imp 29540 89
imp 29541 89
all 29542
imp 29543 89
imp 29544 89
all 29545
imp 29546 89
imp 29547 89
all 29548
imp 29549 89
imp 29532 29550
imp 29551 89
imp 29528 29552
imp 29553 89
imp 28915 796
imp 28862 2453
imp 29556 89
imp 29557 89
imp 4448 29558
imp 29559 89
imp 29560 89
imp 28921 29561
imp 29562 89
imp 29563 89
all 29564
imp 29565 89
imp 29566 89
all 29567
imp 29568 89
imp 29569 89
all 29570
imp 29571 89
imp 29572 89
all 29573
imp 29574 89
imp 28920 29575
imp 29576 89
imp 29555 29577
imp 29578 89
imp 18888 27231
imp 29579 29580
imp 29554 29581
imp 29523 29582
imp 5148 29583
= 18200 2083
imp 29585 89
all 29586
imp 29587 89
= 16767 5331
imp 29589 89
all 29590
imp 29591 89
imp 29592 2037
+ 5331 1
= 29594 4722
imp 29595 89
all 29596
imp 29597 89
+ 16686 2055
+ 29599 127
= 29600 16783
+ 23720 3890
= 184 29602
imp 29603 89
all 29604
imp 29605 89
imp 29606 1768
all 29607
all 29608
s 29460
* 29610 5
s 29611
= 592 29612
imp 29613 89
all 29614
imp 29615 89
* 1 29612
+ 29617 142
= 17 29618
imp 29619 89
all 29620
imp 29621 89
imp 29622 89
imp 29616 29623
imp 29624 89
imp 29625 89
imp 29609 29626
imp 29627 89
imp 29628 89
imp 1493 29629
imp 29630 89
imp 29631 89
all 29632
imp 29633 89
imp 29634 89
all 29635
imp 29636 89
imp 29637 2125
imp 29638 89
imp 29639 89
imp 16822 29640
imp 29641 89
imp 29642 89
imp 29601 29643
imp 29644 89
imp 29645 89
all 29646
imp 29647 89
imp 29648 89
all 29649
imp 29650 89
imp 29651 89
all 29652
imp 29653 89
imp 29654 89
all 29655
imp 29656 89
imp 29598 29657
imp 29658 89
imp 29593 29659
imp 29660 89
imp 26280 796
imp 26307 2453
imp 29663 89
imp 29664 89
imp 3917 29665
imp 29666 89
imp 29667 89
imp 26283 29668
imp 29669 89
imp 29670 89
all 29671
imp 29672 89
imp 29673 89
all 29674
imp 29675 89
imp 29676 89
all 29677
imp 29678 89
imp 29679 89
all 29680
imp 29681 89
imp 5432 29682
imp 29683 89
imp 29662 29684
imp 29685 89
imp 25810 27261
imp 29686 29687
imp 29661 29688
imp 29588 29689
imp 16762 29690
all 29691
= 18670 2046
imp 29693 89
all 29694
imp 29695 89
= 17013 29457
imp 29697 89
all 29698
imp 29699 89
imp 29700 776
+ 29457 1
= 29702 5443
imp 29703 89
all 29704
imp 29705 89
+ 16484 127
= 29707 5453
+ 23950 16934
= 184 29709
imp 29710 89
all 29711
imp 29712 89
imp 29713 1768
all 29714
all 29715
s 28509
* 29717 5
s 29718
= 592 29719
imp 29720 89
all 29721
imp 29722 89
* 1 29719
+ 29724 142
= 17 29725
imp 29726 89
all 29727
imp 29728 89
imp 29729 89
imp 29723 29730
imp 29731 89
imp 29732 89
imp 29716 29733
imp 29734 89
imp 29735 89
imp 1493 29736
imp 29737 89
imp 29738 89
all 29739
imp 29740 89
imp 29741 89
all 29742
imp 29743 89
imp 29744 3202
imp 29745 89
imp 29746 89
imp 17067 29747
imp 29748 89
imp 29749 89
imp 29708 29750
imp 29751 89
imp 29752 89
all 29753
imp 29754 89
imp 29755 89
all 29756
imp 29757 89
imp 29758 89
all 29759
imp 29760 89
imp 29761 89
all 29762
imp 29763 89
imp 29706 29764
imp 29765 89
imp 29701 29766
imp 29767 89
imp 26441 796
imp 26468 2453
imp 29770 89
imp 29771 89
imp 16961 29772
imp 29773 89
imp 29774 89
imp 26444 29775
imp 29776 89
imp 29777 89
all 29778
imp 29779 89
imp 29780 89
all 29781
imp 29782 89
imp 29783 89
all 29784
imp 29785 89
imp 29786 89
all 29787
imp 29788 89
imp 5148 29789
imp 29790 89
imp 29769 29791
imp 29792 89
imp 29793 29289
imp 29768 29794
imp 29696 29795
imp 17007 29796
all 29797
all 29798
spec 29377 1808 29378
spec 29799 17 29800
spec 29692 1 29801
spec 29584 142 29802
mp 5432 29803 29409
mp 29414 29804 6562
mp 29519 29805 6562
mp 27180 29806 6562
mp 29204 29807 6562
mp 27200 29446 29808
mp 27192 6562 29809
intro 29810
gen 29811
mp 27182 27183 29812
intro 29813
dne 29814
mp 27121 6562 29815
intro 29816
gen 29817
mp 27112 27113 29818
intro 29819
dne 29820
mp 27110 6562 29821
intro 29822
gen 29823
mp 27102 27103 29824
intro 29825
dne 29826
mp 16580 6562 29827
intro 29828
gen 29829
mp 27039 27040 29830
intro 29831
dne 29832
intro 29833
intro 29834
intro 29835
intro 29836
intro 29837
intro 29838
gen 29839
gen 29840
gen 29841
gen 29842
gen 29843
gen 29844
gen 29845
gen 29846
mp 5427 27003 29847
intro 29848
= 14852 542
imp 29850 89
all 29851
imp 29852 89
imp 29853 796
= 2039 1808
imp 29855 89
all 29856
imp 29857 89
= 2044 2420
imp 14897 10191
imp 29860 89
imp 29861 89
imp 29859 29862
imp 29863 89
imp 29864 89
all 29865
imp 29866 89
imp 29867 89
all 29868
imp 29869 89
imp 29870 89
all 29871
imp 29872 89
imp 29873 89
all 29874
imp 29875 89
imp 29858 29876
imp 29877 89
imp 29854 29878
imp 29879 89
imp 250 776
= 16590 0
imp 3317 16608
imp 29883 89
imp 29884 89
imp 29882 29885
imp 29886 89
imp 29887 89
all 29888
imp 29889 89
imp 29890 89
all 29891
imp 29892 89
imp 29893 89
all 29894
imp 29895 89
imp 29896 89
all 29897
imp 29898 89
imp 2165 29899
imp 29900 89
imp 29881 29901
imp 29902 89
+ 14777 0
s 29904
+ 29905 1
+ 5873 6
= 29906 29907
imp 29908 89
all 29909
imp 29910 89
imp 29911 1054
+ 29907 1
= 29913 29904
imp 29914 89
all 29915
imp 29916 89
+ 5918 591
+ 29918 127
+ 14790 0
= 29919 29920
+ 14793 0
= 184 29922
imp 29923 89
all 29924
imp 29925 89
imp 29926 1768
all 29927
all 29928
s 4519
* 29930 5
s 29931
= 1772 29932
imp 29933 89
all 29934
imp 29935 89
* 1 29932
+ 29937 394
= 17 29938
imp 29939 89
all 29940
imp 29941 89
imp 29942 89
imp 29936 29943
imp 29944 89
imp 29945 89
imp 29929 29946
imp 29947 89
imp 29948 89
imp 1493 29949
imp 29950 89
imp 29951 89
all 29952
imp 29953 89
imp 29954 89
all 29955
imp 29956 89
+ 13932 1978
= 184 29958
imp 29959 89
all 29960
imp 29961 89
imp 29962 1768
all 29963
all 29964
+ 13674 1808
s 29966
* 29967 5
s 29968
= 592 29969
imp 29970 89
all 29971
imp 29972 89
* 1 29969
+ 29974 142
= 17 29975
imp 29976 89
all 29977
imp 29978 89
imp 29979 89
imp 29973 29980
imp 29981 89
imp 29982 89
imp 29965 29983
imp 29984 89
imp 29985 89
imp 1493 29986
imp 29987 89
imp 29988 89
all 29989
imp 29990 89
imp 29991 89
all 29992
imp 29993 89
imp 29994 10821
imp 29995 89
imp 29996 89
imp 29957 29997
imp 29998 89
imp 29999 89
imp 29921 30000
imp 30001 89
imp 30002 89
all 30003
imp 30004 89
imp 30005 89
all 30006
imp 30007 89
imp 30008 89
all 30009
imp 30010 89
imp 30011 89
all 30012
imp 30013 89
imp 29917 30014
imp 30015 89
imp 29912 30016
imp 30017 89
= 16750 720
imp 30019 89
all 30020
imp 30021 89
= 3088 2083
imp 30023 89
all 30024
imp 30025 89
+ 4721 542
s 30027
+ 30028 1
= 30029 16769
imp 30030 89
all 30031
imp 30032 89
imp 30033 776
= 16775 30027
imp 30035 89
all 30036
imp 30037 89
+ 14024 1540
= 16782 30039
+ 16786 2083
= 184 30041
imp 30042 89
all 30043
imp 30044 89
imp 30045 1768
all 30046
all 30047
s 22043
* 30049 5
s 30050
= 1772 30051
imp 30052 89
all 30053
imp 30054 89
* 1 30051
+ 30056 394
= 17 30057
imp 30058 89
all 30059
imp 30060 89
imp 30061 89
imp 30055 30062
imp 30063 89
imp 30064 89
imp 30048 30065
imp 30066 89
imp 30067 89
imp 1493 30068
imp 30069 89
imp 30070 89
all 30071
imp 30072 89
imp 30073 89
all 30074
imp 30075 89
imp 30076 16863
imp 30077 89
imp 30078 89
imp 30040 30079
imp 30080 89
imp 30081 89
all 30082
imp 30083 89
imp 30084 89
all 30085
imp 30086 89
imp 30087 89
all 30088
imp 30089 89
imp 30090 89
all 30091
imp 30092 89
imp 30038 30093
imp 30094 89
imp 30034 30095
imp 30096 89
imp 3281 16994
imp 30097 30098
imp 16766 30099
imp 30026 30100
all 30101
all 30102
all 30103
all 30104
all 30105
all 30106
= 3088 2046
imp 30108 89
all 30109
imp 30110 89
+ 4297 542
s 30112
+ 30113 1
= 30114 17015
imp 30115 89
all 30116
imp 30117 89
imp 30118 776
= 17021 30112
imp 30120 89
all 30121
imp 30122 89
+ 4310 1540
= 17028 30124
= 184 19365
imp 30126 89
all 30127
imp 30128 89
imp 30129 1768
all 30130
all 30131
+ 3768 2091
s 30133
* 30134 5
s 30135
= 1772 30136
imp 30137 89
all 30138
imp 30139 89
* 1 30136
+ 30141 394
= 17 30142
imp 30143 89
all 30144
imp 30145 89
imp 30146 89
imp 30140 30147
imp 30148 89
imp 30149 89
imp 30132 30150
imp 30151 89
imp 30152 89
imp 1493 30153
imp 30154 89
imp 30155 89
all 30156
imp 30157 89
imp 30158 89
all 30159
imp 30160 89
imp 30161 17108
imp 30162 89
imp 30163 89
imp 30125 30164
imp 30165 89
imp 30166 89
all 30167
imp 30168 89
imp 30169 89
all 30170
imp 30171 89
imp 30172 89
all 30173
imp 30174 89
imp 30175 89
all 30176
imp 30177 89
imp 30123 30178
imp 30179 89
imp 30119 30180
imp 30181 89
imp 3281 17239
imp 30182 30183
imp 17011 30184
imp 30111 30185
all 30186
all 30187
all 30188
all 30189
all 30190
all 30191
= 17253 1540
imp 30193 89
all 30194
imp 30195 89
s 4516
+ 30197 1
+ 11670 183
= 30198 30199
imp 30200 89
all 30201
imp 30202 89
imp 30203 2037
+ 30199 1
= 30205 4516
imp 30206 89
all 30207
imp 30208 89
+ 13683 593
+ 30210 127
= 30211 4528
+ 16155 0
= 184 30213
imp 30214 89
all 30215
imp 30216 89
imp 30217 1768
all 30218
all 30219
s 3991
* 30221 5
s 30222
= 1772 30223
imp 30224 89
all 30225
imp 30226 89
* 1 30223
+ 30228 394
= 17 30229
imp 30230 89
all 30231
imp 30232 89
imp 30233 89
imp 30227 30234
imp 30235 89
imp 30236 89
imp 30220 30237
imp 30238 89
imp 30239 89
imp 1493 30240
imp 30241 89
imp 30242 89
all 30243
imp 30244 89
imp 30245 89
all 30246
imp 30247 89
+ 14061 2420
= 184 30249
imp 30250 89
all 30251
imp 30252 89
imp 30253 1768
all 30254
all 30255
+ 3158 1773
s 30257
* 30258 5
s 30259
= 592 30260
imp 30261 89
all 30262
imp 30263 89
* 1 30260
+ 30265 142
= 17 30266
imp 30267 89
all 30268
imp 30269 89
imp 30270 89
imp 30264 30271
imp 30272 89
imp 30273 89
imp 30256 30274
imp 30275 89
imp 30276 89
imp 1493 30277
imp 30278 89
imp 30279 89
all 30280
imp 30281 89
imp 30282 89
all 30283
imp 30284 89
imp 30285 2125
imp 30286 89
imp 30287 89
imp 30248 30288
imp 30289 89
imp 30290 89
imp 30212 30291
imp 30292 89
imp 30293 89
all 30294
imp 30295 89
imp 30296 89
all 30297
imp 30298 89
imp 30299 89
all 30300
imp 30301 89
imp 30302 89
all 30303
imp 30304 89
imp 30209 30305
imp 30306 89
imp 30204 30307
imp 30308 89
= 246 183
imp 30310 89
all 30311
imp 30312 89
imp 30313 1054
= 17376 0
imp 3317 17407
imp 30316 89
imp 30317 89
imp 30315 30318
imp 30319 89
imp 30320 89
all 30321
imp 30322 89
imp 30323 89
all 30324
imp 30325 89
imp 30326 89
all 30327
imp 30328 89
imp 30329 89
all 30330
imp 30331 89
imp 1497 30332
imp 30333 89
imp 30314 30334
imp 30335 89
= 16214 549
imp 30337 89
all 30338
imp 30339 89
imp 30340 206
= 7209 1773
imp 30342 89
all 30343
imp 30344 89
= 12029 2385
imp 16259 14126
imp 30347 89
imp 30348 89
imp 30346 30349
imp 30350 89
imp 30351 89
all 30352
imp 30353 89
imp 30354 89
all 30355
imp 30356 89
imp 30357 89
all 30358
imp 30359 89
imp 30360 89
all 30361
imp 30362 89
imp 30345 30363
imp 30364 89
imp 30341 30365
imp 30366 89
+ 17451 7854
= 15304 30368
imp 30369 89
all 30370
imp 30371 89
imp 30372 89
all 30373
imp 30374 89
imp 30367 30375
imp 30336 30376
imp 30309 30377
imp 30196 30378
imp 14003 30379
imp 30192 30380
imp 8899 30381
= 3088 3759
imp 30383 89
all 30384
imp 30385 89
+ 3763 542
s 30387
+ 30388 1
= 30389 17477
imp 30390 89
all 30391
imp 30392 89
imp 30393 776
= 17483 30387
imp 30395 89
all 30396
imp 30397 89
+ 3779 1540
= 17490 30399
+ 17493 2083
= 184 30401
imp 30402 89
all 30403
imp 30404 89
imp 30405 1768
all 30406
all 30407
+ 16786 2091
s 30409
* 30410 5
s 30411
= 1772 30412
imp 30413 89
all 30414
imp 30415 89
* 1 30412
+ 30417 394
= 17 30418
imp 30419 89
all 30420
imp 30421 89
imp 30422 89
imp 30416 30423
imp 30424 89
imp 30425 89
imp 30408 30426
imp 30427 89
imp 30428 89
imp 1493 30429
imp 30430 89
imp 30431 89
all 30432
imp 30433 89
imp 30434 89
all 30435
imp 30436 89
imp 30437 17571
imp 30438 89
imp 30439 89
imp 30400 30440
imp 30441 89
imp 30442 89
all 30443
imp 30444 89
imp 30445 89
all 30446
imp 30447 89
imp 30448 89
all 30449
imp 30450 89
imp 30451 89
all 30452
imp 30453 89
imp 30398 30454
imp 30455 89
imp 30394 30456
imp 30457 89
imp 3281 17702
imp 30458 30459
imp 17473 30460
imp 30386 30461
all 30462
all 30463
all 30464
all 30465
all 30466
all 30467
= 1342 1748
imp 30469 89
all 30470
imp 30471 89
s 3987
+ 30473 1
+ 3113 313
= 30474 30475
imp 30476 89
all 30477
imp 30478 89
imp 30479 6907
+ 30475 1
= 30481 3987
imp 30482 89
all 30483
imp 30484 89
+ 3167 1606
+ 30486 127
= 30487 4000
* 3778 4421
+ 30489 0
= 184 30490
imp 30491 89
all 30492
imp 30493 89
imp 30494 1768
all 30495
all 30496
s 29922
* 30498 5
s 30499
= 1772 30500
imp 30501 89
all 30502
imp 30503 89
* 1 30500
+ 30505 394
= 17 30506
imp 30507 89
all 30508
imp 30509 89
imp 30510 89
imp 30504 30511
imp 30512 89
imp 30513 89
imp 30497 30514
imp 30515 89
imp 30516 89
imp 1493 30517
imp 30518 89
imp 30519 89
all 30520
imp 30521 89
imp 30522 89
all 30523
imp 30524 89
+ 15377 2385
= 184 30526
imp 30527 89
all 30528
imp 30529 89
imp 30530 1768
all 30531
all 30532
s 29958
* 30534 5
s 30535
= 592 30536
imp 30537 89
all 30538
imp 30539 89
* 1 30536
+ 30541 142
= 17 30542
imp 30543 89
all 30544
imp 30545 89
imp 30546 89
imp 30540 30547
imp 30548 89
imp 30549 89
imp 30533 30550
imp 30551 89
imp 30552 89
imp 1493 30553
imp 30554 89
imp 30555 89
all 30556
imp 30557 89
imp 30558 89
all 30559
imp 30560 89
imp 30561 17815
imp 30562 89
imp 30563 89
imp 30525 30564
imp 30565 89
imp 30566 89
imp 30488 30567
imp 30568 89
imp 30569 89
all 30570
imp 30571 89
imp 30572 89
all 30573
imp 30574 89
imp 30575 89
all 30576
imp 30577 89
imp 30578 89
all 30579
imp 30580 89
imp 30485 30581
imp 30582 89
imp 30480 30583
imp 30584 89
= 246 313
imp 30586 89
all 30587
imp 30588 89
imp 30589 796
= 695 0
imp 30591 89
all 30592
imp 30593 89
= 2817 0
imp 3317 17887
imp 30596 89
imp 30597 89
imp 30595 30598
imp 30599 89
imp 30600 89
all 30601
imp 30602 89
imp 30603 89
all 30604
imp 30605 89
imp 30606 89
all 30607
imp 30608 89
imp 30609 89
all 30610
imp 30611 89
imp 30594 30612
imp 30613 89
imp 30590 30614
imp 30615 89
= 17712 720
imp 30617 89
all 30618
imp 30619 89
imp 30620 206
= 7673 1978
imp 30622 89
all 30623
imp 30624 89
= 12113 2092
imp 17884 12141
imp 30627 89
imp 30628 89
imp 30626 30629
imp 30630 89
imp 30631 89
all 30632
imp 30633 89
imp 30634 89
all 30635
imp 30636 89
imp 30637 89
all 30638
imp 30639 89
imp 30640 89
all 30641
imp 30642 89
imp 30625 30643
imp 30644 89
imp 30621 30645
imp 30646 89
= 4211 4223
imp 30648 89
all 30649
imp 30650 89
imp 30651 89
all 30652
imp 30653 89
imp 30647 30654
imp 30616 30655
imp 30585 30656
imp 30472 30657
imp 14167 30658
imp 30468 30659
imp 10856 30660
all 30661
= 3088 4309
imp 30663 89
all 30664
imp 30665 89
+ 14024 542
s 30667
+ 30668 1
= 30669 17965
imp 30670 89
all 30671
imp 30672 89
imp 30673 776
= 17971 30667
imp 30675 89
all 30676
imp 30677 89
+ 4300 1540
= 17978 30679
+ 17981 2083
= 184 30681
imp 30682 89
all 30683
imp 30684 89
imp 30685 1768
all 30686
all 30687
+ 17031 2091
s 30689
* 30690 5
s 30691
= 1772 30692
imp 30693 89
all 30694
imp 30695 89
* 1 30692
+ 30697 394
= 17 30698
imp 30699 89
all 30700
imp 30701 89
imp 30702 89
imp 30696 30703
imp 30704 89
imp 30705 89
imp 30688 30706
imp 30707 89
imp 30708 89
imp 1493 30709
imp 30710 89
imp 30711 89
all 30712
imp 30713 89
imp 30714 89
all 30715
imp 30716 89
imp 30717 18059
imp 30718 89
imp 30719 89
imp 30680 30720
imp 30721 89
imp 30722 89
all 30723
imp 30724 89
imp 30725 89
all 30726
imp 30727 89
imp 30728 89
all 30729
imp 30730 89
imp 30731 89
all 30732
imp 30733 89
imp 30678 30734
imp 30735 89
imp 30674 30736
imp 30737 89
imp 3281 18190
imp 30738 30739
imp 17961 30740
imp 30666 30741
all 30742
all 30743
all 30744
all 30745
all 30746
all 30747
= 2878 1970
imp 30749 89
all 30750
imp 30751 89
s 29920
+ 30753 1
= 30754 29918
imp 30755 89
all 30756
imp 30757 89
imp 30758 776
+ 29918 1
= 30760 29920
imp 30761 89
all 30762
imp 30763 89
+ 29966 127
= 30765 4519
* 3777 3890
+ 30767 0
= 184 30768
imp 30769 89
all 30770
imp 30771 89
imp 30772 1768
all 30773
all 30774
s 30213
* 30776 5
s 30777
= 1772 30778
imp 30779 89
all 30780
imp 30781 89
* 1 30778
+ 30783 394
= 17 30784
imp 30785 89
all 30786
imp 30787 89
imp 30788 89
imp 30782 30789
imp 30790 89
imp 30791 89
imp 30775 30792
imp 30793 89
imp 30794 89
imp 1493 30795
imp 30796 89
imp 30797 89
all 30798
imp 30799 89
imp 30800 89
all 30801
imp 30802 89
+ 15563 2092
= 184 30804
imp 30805 89
all 30806
imp 30807 89
imp 30808 1768
all 30809
all 30810
s 30249
* 30812 5
s 30813
= 592 30814
imp 30815 89
all 30816
imp 30817 89
* 1 30814
+ 30819 142
= 17 30820
imp 30821 89
all 30822
imp 30823 89
imp 30824 89
imp 30818 30825
imp 30826 89
imp 30827 89
imp 30811 30828
imp 30829 89
imp 30830 89
imp 1493 30831
imp 30832 89
imp 30833 89
all 30834
imp 30835 89
imp 30836 89
all 30837
imp 30838 89
imp 30839 3202
imp 30840 89
imp 30841 89
imp 30803 30842
imp 30843 89
imp 30844 89
imp 30766 30845
imp 30846 89
imp 30847 89
all 30848
imp 30849 89
imp 30850 89
all 30851
imp 30852 89
imp 30853 89
all 30854
imp 30855 89
imp 30856 89
all 30857
imp 30858 89
imp 30764 30859
imp 30860 89
imp 30759 30861
imp 30862 89
= 18200 1540
imp 30864 89
all 30865
imp 30866 89
imp 30867 206
= 7745 2420
imp 30869 89
all 30870
imp 30871 89
= 12224 2055
imp 18364 12252
imp 30874 89
imp 30875 89
imp 30873 30876
imp 30877 89
imp 30878 89
all 30879
imp 30880 89
imp 30881 89
all 30882
imp 30883 89
imp 30884 89
all 30885
imp 30886 89
imp 30887 89
all 30888
imp 30889 89
imp 30872 30890
imp 30891 89
imp 30868 30892
imp 30893 89
imp 30894 14503
imp 4123 30895
imp 30863 30896
imp 30752 30897
imp 20481 30898
imp 30748 30899
imp 11046 30900
all 30901
all 30902
= 3088 3778
imp 30904 89
all 30905
imp 30906 89
+ 4310 542
s 30908
+ 30909 1
= 30910 18435
imp 30911 89
all 30912
imp 30913 89
imp 30914 776
= 18441 30908
imp 30916 89
all 30917
imp 30918 89
+ 3768 1540
= 18448 30920
+ 18451 2083
= 184 30922
imp 30923 89
all 30924
imp 30925 89
imp 30926 1768
all 30927
all 30928
+ 17493 2091
s 30930
* 30931 5
s 30932
= 1772 30933
imp 30934 89
all 30935
imp 30936 89
* 1 30933
+ 30938 394
= 17 30939
imp 30940 89
all 30941
imp 30942 89
imp 30943 89
imp 30937 30944
imp 30945 89
imp 30946 89
imp 30929 30947
imp 30948 89
imp 30949 89
imp 1493 30950
imp 30951 89
imp 30952 89
all 30953
imp 30954 89
imp 30955 89
all 30956
imp 30957 89
imp 30958 18529
imp 30959 89
imp 30960 89
imp 30921 30961
imp 30962 89
imp 30963 89
all 30964
imp 30965 89
imp 30966 89
all 30967
imp 30968 89
imp 30969 89
all 30970
imp 30971 89
imp 30972 89
all 30973
imp 30974 89
imp 30919 30975
imp 30976 89
imp 30915 30977
imp 30978 89
imp 3281 18660
imp 30979 30980
imp 18432 30981
imp 30907 30982
all 30983
all 30984
all 30985
all 30986
all 30987
all 30988
+ 4529 1
+ 13683 591
= 30990 30991
imp 30992 89
all 30993
imp 30994 89
imp 30995 776
+ 30991 1
= 30997 4528
imp 30998 89
all 30999
imp 31000 89
+ 3158 1808
+ 31002 127
= 31003 3991
* 3767 16934
+ 31005 0
= 184 31006
imp 31007 89
all 31008
imp 31009 89
imp 31010 1768
all 31011
all 31012
s 30490
* 31014 5
s 31015
= 1772 31016
imp 31017 89
all 31018
imp 31019 89
* 1 31016
+ 31021 394
= 17 31022
imp 31023 89
all 31024
imp 31025 89
imp 31026 89
imp 31020 31027
imp 31028 89
imp 31029 89
imp 31013 31030
imp 31031 89
imp 31032 89
imp 1493 31033
imp 31034 89
imp 31035 89
all 31036
imp 31037 89
imp 31038 89
all 31039
imp 31040 89
* 3767 3778
+ 31042 2092
= 184 31043
imp 31044 89
all 31045
imp 31046 89
imp 31047 1768
all 31048
all 31049
+ 15377 2420
s 31051
* 31052 5
s 31053
= 592 31054
imp 31055 89
all 31056
imp 31057 89
* 1 31054
+ 31059 142
= 17 31060
imp 31061 89
all 31062
imp 31063 89
imp 31064 89
imp 31058 31065
imp 31066 89
imp 31067 89
imp 31050 31068
imp 31069 89
imp 31070 89
imp 1493 31071
imp 31072 89
imp 31073 89
all 31074
imp 31075 89
imp 31076 89
all 31077
imp 31078 89
imp 31079 3202
imp 31080 89
imp 31081 89
imp 31041 31082
imp 31083 89
imp 31084 89
imp 31004 31085
imp 31086 89
imp 31087 89
all 31088
imp 31089 89
imp 31090 89
all 31091
imp 31092 89
imp 31093 89
all 31094
imp 31095 89
imp 31096 89
all 31097
imp 31098 89
imp 31001 31099
imp 31100 89
imp 30996 31101
imp 31102 89
= 18670 1748
imp 31104 89
all 31105
imp 31106 89
imp 31107 206
= 7809 2385
imp 31109 89
all 31110
imp 31111 89
= 12417 3989
imp 18836 12445
imp 31114 89
imp 31115 89
imp 31113 31116
imp 31117 89
imp 31118 89
all 31119
imp 31120 89
imp 31121 89
all 31122
imp 31123 89
imp 31124 89
all 31125
imp 31126 89
imp 31127 89
all 31128
imp 31129 89
imp 31112 31130
imp 31131 89
imp 31108 31132
imp 31133 89
imp 31134 4480
imp 4123 31135
imp 31103 31136
imp 18208 31137
imp 20632 31138
imp 30989 31139
imp 11293 31140
all 31141
all 31142
all 31143
= 3088 3777
imp 31145 89
all 31146
imp 31147 89
+ 3779 542
s 31149
+ 31150 1
= 31151 18908
imp 31152 89
all 31153
imp 31154 89
imp 31155 776
= 18914 31149
imp 31157 89
all 31158
imp 31159 89
+ 16786 1540
= 18921 31161
+ 18924 2083
= 184 31163
imp 31164 89
all 31165
imp 31166 89
imp 31167 1768
all 31168
all 31169
+ 17981 2091
s 31171
* 31172 5
s 31173
= 1772 31174
imp 31175 89
all 31176
imp 31177 89
* 1 31174
+ 31179 394
= 17 31180
imp 31181 89
all 31182
imp 31183 89
imp 31184 89
imp 31178 31185
imp 31186 89
imp 31187 89
imp 31170 31188
imp 31189 89
imp 31190 89
imp 1493 31191
imp 31192 89
imp 31193 89
all 31194
imp 31195 89
imp 31196 89
all 31197
imp 31198 89
imp 31199 19002
imp 31200 89
imp 31201 89
imp 31162 31202
imp 31203 89
imp 31204 89
all 31205
imp 31206 89
imp 31207 89
all 31208
imp 31209 89
imp 31210 89
all 31211
imp 31212 89
imp 31213 89
all 31214
imp 31215 89
imp 31160 31216
imp 31217 89
imp 31156 31218
imp 31219 89
imp 3281 19133
imp 31220 31221
imp 18905 31222
imp 31148 31223
all 31224
all 31225
all 31226
all 31227
all 31228
all 31229
+ 4001 1
+ 3747 591
= 31231 31232
imp 31233 89
all 31234
imp 31235 89
imp 31236 776
+ 31232 1
= 31238 4000
imp 31239 89
all 31240
imp 31241 89
+ 3760 1808
+ 31243 127
= 31244 29922
* 3766 17179
+ 31246 0
= 184 31247
imp 31248 89
all 31249
imp 31250 89
imp 31251 1768
all 31252
all 31253
s 30768
* 31255 5
s 31256
= 1772 31257
imp 31258 89
all 31259
imp 31260 89
* 1 31257
+ 31262 394
= 17 31263
imp 31264 89
all 31265
imp 31266 89
imp 31267 89
imp 31261 31268
imp 31269 89
imp 31270 89
imp 31254 31271
imp 31272 89
imp 31273 89
imp 1493 31274
imp 31275 89
imp 31276 89
all 31277
imp 31278 89
imp 31279 89
all 31280
imp 31281 89
+ 3809 2092
= 184 31283
imp 31284 89
all 31285
imp 31286 89
imp 31287 1768
all 31288
all 31289
+ 3818 2420
s 31291
* 31292 5
s 31293
= 592 31294
imp 31295 89
all 31296
imp 31297 89
* 1 31294
+ 31299 142
= 17 31300
imp 31301 89
all 31302
imp 31303 89
imp 31304 89
imp 31298 31305
imp 31306 89
imp 31307 89
imp 31290 31308
imp 31309 89
imp 31310 89
imp 1493 31311
imp 31312 89
imp 31313 89
all 31314
imp 31315 89
imp 31316 89
all 31317
imp 31318 89
imp 31319 3202
imp 31320 89
imp 31321 89
imp 31282 31322
imp 31323 89
imp 31324 89
imp 31245 31325
imp 31326 89
imp 31327 89
all 31328
imp 31329 89
imp 31330 89
all 31331
imp 31332 89
imp 31333 89
all 31334
imp 31335 89
imp 31336 89
all 31337
imp 31338 89
imp 31242 31339
imp 31340 89
imp 31237 31341
imp 31342 89
= 19143 394
imp 31344 89
all 31345
imp 31346 89
imp 31347 206
= 3287 2092
imp 31349 89
all 31350
imp 31351 89
= 3292 7144
imp 19308 3344
imp 31354 89
imp 31355 89
imp 31353 31356
imp 31357 89
imp 31358 89
all 31359
imp 31360 89
imp 31361 89
all 31362
imp 31363 89
imp 31364 89
all 31365
imp 31366 89
imp 31367 89
all 31368
imp 31369 89
imp 31352 31370
imp 31371 89
imp 31348 31372
imp 31373 89
imp 31374 3949
imp 4123 31375
imp 31343 31376
imp 18678 31377
imp 20776 31378
imp 31230 31379
imp 11495 31380
all 31381
all 31382
all 31383
all 31384
= 3088 3767
imp 31386 89
all 31387
imp 31388 89
* 3767 2091
+ 31390 542
s 31391
+ 31392 1
= 31393 19351
imp 31394 89
all 31395
imp 31396 89
imp 31397 776
= 19357 31391
imp 31399 89
all 31400
imp 31401 89
* 17030 2046
+ 31403 1540
= 19364 31404
* 19367 3767
+ 31406 2083
= 184 31407
imp 31408 89
all 31409
imp 31410 89
imp 31411 1768
all 31412
all 31413
* 18450 3778
+ 31415 2091
s 31416
* 31417 5
s 31418
= 1772 31419
imp 31420 89
all 31421
imp 31422 89
* 1 31419
+ 31424 394
= 17 31425
imp 31426 89
all 31427
imp 31428 89
imp 31429 89
imp 31423 31430
imp 31431 89
imp 31432 89
imp 31414 31433
imp 31434 89
imp 31435 89
imp 1493 31436
imp 31437 89
imp 31438 89
all 31439
imp 31440 89
imp 31441 89
all 31442
imp 31443 89
imp 31444 19447
imp 31445 89
imp 31446 89
imp 31405 31447
imp 31448 89
imp 31449 89
all 31450
imp 31451 89
imp 31452 89
all 31453
imp 31454 89
imp 31455 89
all 31456
imp 31457 89
imp 31458 89
all 31459
imp 31460 89
imp 31402 31461
imp 31462 89
imp 31398 31463
imp 31464 89
imp 3938 19546
imp 3281 31466
imp 31465 31467
imp 19346 31468
imp 31389 31469
all 31470
all 31471
all 31472
all 31473
all 31474
all 31475
s 20495
+ 31477 1
= 31478 19153
imp 31479 89
all 31480
imp 31481 89
imp 31482 776
= 19159 20495
imp 31484 89
all 31485
imp 31486 89
= 19165 20266
* 16785 3989
+ 31489 0
= 184 31490
imp 31491 89
all 31492
imp 31493 89
imp 31494 1768
all 31495
all 31496
s 20646
* 31498 5
s 31499
= 1772 31500
imp 31501 89
all 31502
imp 31503 89
* 1 31500
+ 31505 394
= 17 31506
imp 31507 89
all 31508
imp 31509 89
imp 31510 89
imp 31504 31511
imp 31512 89
imp 31513 89
imp 31497 31514
imp 31515 89
imp 31516 89
imp 1493 31517
imp 31518 89
imp 31519 89
all 31520
imp 31521 89
imp 31522 89
all 31523
imp 31524 89
imp 31525 19242
imp 31526 89
imp 31527 89
imp 31488 31528
imp 31529 89
imp 31530 89
all 31531
imp 31532 89
imp 31533 89
all 31534
imp 31535 89
imp 31536 89
all 31537
imp 31538 89
imp 31539 89
all 31540
imp 31541 89
imp 31487 31542
imp 31543 89
imp 31483 31544
imp 31545 89
imp 4191 16993
imp 4123 31547
imp 31546 31548
imp 19151 31549
imp 21031 31550
imp 31476 31551
imp 20938 31552
all 31553
all 31554
all 31555
all 31556
all 31557
spec 4204 549 6562
spec 31558 542 31559
spec 31385 394 31560
spec 31144 1 31561
spec 30903 127 31562
spec 30662 17 31563
spec 30382 5 31564
mp 8738 31565 6562
mp 30107 31566 6562
mp 13881 31567 6562
= 7 1540
imp 31569 89
all 31570
imp 31571 89
subst 31572 142 208 6562 6562
mp 30022 31568 31573
= 30198 5
imp 31575 89
all 31576
imp 31577 89
imp 31578 2037
= 8 4516
imp 31580 89
all 31581
imp 31582 89
= 1746 4528
imp 30248 11636
imp 31585 89
imp 31586 89
imp 31584 31587
imp 31588 89
imp 31589 89
all 31590
imp 31591 89
imp 31592 89
all 31593
imp 31594 89
imp 31595 89
all 31596
imp 31597 89
imp 31598 89
all 31599
imp 31600 89
imp 31583 31601
imp 31602 89
imp 31579 31603
imp 31604 89
+ 3101 208
+ 5873 1
= 14945 31607
refl 3102
law 31609
subst 31608 142 208 6562 31610
= 7 15134
imp 31612 89
all 31613
imp 31614 89
imp 31615 2037
= 15140 5
imp 31617 89
all 31618
imp 31619 89
= 15146 142
imp 2193 15224
imp 31622 89
imp 31623 89
imp 31621 31624
imp 31625 89
imp 31626 89
all 31627
imp 31628 89
imp 31629 89
all 31630
imp 31631 89
imp 31632 89
all 31633
imp 31634 89
imp 31635 89
all 31636
imp 31637 89
imp 31620 31638
imp 31639 89
imp 31616 31640
imp 31641 89
refl 3970
law 31643
subst 31642 3970 3970 31644 6562
subst 31605 3102 31606 31611 31645
mp 30018 31574 31646
imp 259 1054
= 1746 0
imp 3317 20110
imp 31650 89
imp 31651 89
imp 31649 31652
imp 31653 89
imp 31654 89
all 31655
imp 31656 89
imp 31657 89
all 31658
imp 31659 89
imp 31660 89
all 31661
imp 31662 89
imp 31663 89
all 31664
imp 31665 89
imp 749 31666
imp 31667 89
imp 31648 31668
imp 31669 89
subst 20161 0 0 7454 6562
subst 31670 142 208 6562 31671
mp 29903 31647 31672
mp 29880 31673 6562
mp 22580 6562 31674
intro 31675
gen 31676
mp 16570 16572 31677
intro 31678
dne 31679
mp 3376 6562 31680
intro 31681
imp 16584 796
imp 14897 20193
imp 31684 89
imp 31685 89
imp 16591 31686
imp 31687 89
imp 31688 89
all 31689
imp 31690 89
imp 31691 89
all 31692
imp 31693 89
imp 31694 89
all 31695
imp 31696 89
imp 31697 89
all 31698
imp 31699 89
imp 16589 31700
imp 31701 89
imp 31683 31702
imp 31703 89
imp 4623 776
imp 3317 20227
imp 31706 89
imp 31707 89
imp 4629 31708
imp 31709 89
imp 31710 89
all 31711
imp 31712 89
imp 31713 89
all 31714
imp 31715 89
imp 31716 89
all 31717
imp 31718 89
imp 31719 89
all 31720
imp 31721 89
imp 4628 31722
imp 31723 89
imp 31705 31724
imp 31725 89
* 720 6
+ 31727 0
= 29906 31728
imp 31729 89
all 31730
imp 31731 89
imp 31732 1054
+ 31728 1
= 31734 29904
imp 31735 89
all 31736
imp 31737 89
* 1970 591
+ 31739 0
+ 31740 127
= 31741 29920
* 3759 1978
+ 31743 0
= 184 31744
imp 31745 89
all 31746
imp 31747 89
imp 31748 1768
all 31749
all 31750
* 2083 1808
+ 31752 0
s 31753
* 31754 5
s 31755
= 592 31756
imp 31757 89
all 31758
imp 31759 89
* 1 31756
+ 31761 142
= 17 31762
imp 31763 89
all 31764
imp 31765 89
imp 31766 89
imp 31760 31767
imp 31768 89
imp 31769 89
imp 31751 31770
imp 31771 89
imp 31772 89
imp 1493 31773
imp 31774 89
imp 31775 89
all 31776
imp 31777 89
imp 31778 89
all 31779
imp 31780 89
imp 31781 10821
imp 31782 89
imp 31783 89
imp 29957 31784
imp 31785 89
imp 31786 89
imp 31742 31787
imp 31788 89
imp 31789 89
all 31790
imp 31791 89
imp 31792 89
all 31793
imp 31794 89
imp 31795 89
all 31796
imp 31797 89
imp 31798 89
all 31799
imp 31800 89
imp 31738 31801
imp 31802 89
imp 31733 31803
imp 31804 89
* 1540 183
+ 31806 0
= 30198 31807
imp 31808 89
all 31809
imp 31810 89
imp 31811 2037
+ 31807 1
= 31813 4516
imp 31814 89
all 31815
imp 31816 89
* 2091 593
+ 31818 0
+ 31819 127
= 31820 4528
* 4309 2420
+ 31822 0
= 184 31823
imp 31824 89
all 31825
imp 31826 89
imp 31827 1768
all 31828
all 31829
* 2046 1773
+ 31831 0
s 31832
* 31833 5
s 31834
= 592 31835
imp 31836 89
all 31837
imp 31838 89
* 1 31835
+ 31840 142
= 17 31841
imp 31842 89
all 31843
imp 31844 89
imp 31845 89
imp 31839 31846
imp 31847 89
imp 31848 89
imp 31830 31849
imp 31850 89
imp 31851 89
imp 1493 31852
imp 31853 89
imp 31854 89
all 31855
imp 31856 89
imp 31857 89
all 31858
imp 31859 89
imp 31860 2125
imp 31861 89
imp 31862 89
imp 30248 31863
imp 31864 89
imp 31865 89
imp 31821 31866
imp 31867 89
imp 31868 89
all 31869
imp 31870 89
imp 31871 89
all 31872
imp 31873 89
imp 31874 89
all 31875
imp 31876 89
imp 31877 89
all 31878
imp 31879 89
imp 31817 31880
imp 31881 89
imp 31812 31882
imp 31883 89
imp 4623 1054
imp 3317 20419
imp 31886 89
imp 31887 89
imp 4629 31888
imp 31889 89
imp 31890 89
all 31891
imp 31892 89
imp 31893 89
all 31894
imp 31895 89
imp 31896 89
all 31897
imp 31898 89
imp 31899 89
all 31900
imp 31901 89
imp 4628 31902
imp 31903 89
imp 31885 31904
imp 31905 89
imp 17374 206
imp 16259 20449
imp 31908 89
imp 31909 89
imp 17377 31910
imp 31911 89
imp 31912 89
all 31913
imp 31914 89
imp 31915 89
all 31916
imp 31917 89
imp 31918 89
all 31919
imp 31920 89
imp 31921 89
all 31922
imp 31923 89
imp 9968 31924
imp 31925 89
imp 31907 31926
imp 31927 89
imp 31928 30375
imp 31906 31929
imp 31884 31930
imp 14003 31931
imp 14003 31932
imp 30192 31933
imp 8899 31934
* 1748 313
+ 31936 0
= 30474 31937
imp 31938 89
all 31939
imp 31940 89
imp 31941 6907
+ 31937 1
= 31943 3987
imp 31944 89
all 31945
imp 31946 89
* 2054 1606
+ 31948 0
+ 31949 127
= 31950 4000
* 3778 2385
+ 31952 0
= 184 31953
imp 31954 89
all 31955
imp 31956 89
imp 31957 1768
all 31958
all 31959
s 31744
* 31961 5
s 31962
= 592 31963
imp 31964 89
all 31965
imp 31966 89
* 1 31963
+ 31968 142
= 17 31969
imp 31970 89
all 31971
imp 31972 89
imp 31973 89
imp 31967 31974
imp 31975 89
imp 31976 89
imp 31960 31977
imp 31978 89
imp 31979 89
imp 1493 31980
imp 31981 89
imp 31982 89
all 31983
imp 31984 89
imp 31985 89
all 31986
imp 31987 89
imp 31988 17815
imp 31989 89
imp 31990 89
imp 30525 31991
imp 31992 89
imp 31993 89
imp 31951 31994
imp 31995 89
imp 31996 89
all 31997
imp 31998 89
imp 31999 89
all 32000
imp 32001 89
imp 32002 89
all 32003
imp 32004 89
imp 32005 89
all 32006
imp 32007 89
imp 31947 32008
imp 32009 89
imp 31942 32010
imp 32011 89
imp 17843 206
imp 17884 2856
imp 32014 89
imp 32015 89
imp 17849 32016
imp 32017 89
imp 32018 89
all 32019
imp 32020 89
imp 32021 89
all 32022
imp 32023 89
imp 32024 89
all 32025
imp 32026 89
imp 32027 89
all 32028
imp 32029 89
imp 17848 32030
imp 32031 89
imp 32013 32032
imp 32033 89
imp 32034 30654
imp 4653 32035
imp 32012 32036
imp 14167 32037
imp 14167 32038
imp 30468 32039
imp 10856 32040
all 32041
= 30754 31740
imp 32043 89
all 32044
imp 32045 89
imp 32046 776
+ 31740 1
= 32048 29920
imp 32049 89
all 32050
imp 32051 89
+ 31753 127
= 32053 4519
* 3777 2092
+ 32055 0
= 184 32056
imp 32057 89
all 32058
imp 32059 89
imp 32060 1768
all 32061
all 32062
s 31823
* 32064 5
s 32065
= 592 32066
imp 32067 89
all 32068
imp 32069 89
* 1 32066
+ 32071 142
= 17 32072
imp 32073 89
all 32074
imp 32075 89
imp 32076 89
imp 32070 32077
imp 32078 89
imp 32079 89
imp 32063 32080
imp 32081 89
imp 32082 89
imp 1493 32083
imp 32084 89
imp 32085 89
all 32086
imp 32087 89
imp 32088 89
all 32089
imp 32090 89
imp 32091 3202
imp 32092 89
imp 32093 89
imp 30803 32094
imp 32095 89
imp 32096 89
imp 32054 32097
imp 32098 89
imp 32099 89
all 32100
imp 32101 89
imp 32102 89
all 32103
imp 32104 89
imp 32105 89
all 32106
imp 32107 89
imp 32108 89
all 32109
imp 32110 89
imp 32052 32111
imp 32112 89
imp 32047 32113
imp 32114 89
imp 18323 206
imp 18364 2530
imp 32117 89
imp 32118 89
imp 18329 32119
imp 32120 89
imp 32121 89
all 32122
imp 32123 89
imp 32124 89
all 32125
imp 32126 89
imp 32127 89
all 32128
imp 32129 89
imp 32130 89
all 32131
imp 32132 89
imp 18328 32133
imp 32134 89
imp 32116 32135
imp 32136 89
imp 32137 14503
imp 4653 32138
imp 32115 32139
imp 20481 32140
imp 20481 32141
imp 30748 32142
imp 11046 32143
all 32144
all 32145
= 30990 20262
imp 32147 89
all 32148
imp 32149 89
imp 32150 776
= 20638 4528
imp 32152 89
all 32153
imp 32154 89
= 20643 3991
imp 31041 20684
imp 32157 89
imp 32158 89
imp 32156 32159
imp 32160 89
imp 32161 89
all 32162
imp 32163 89
imp 32164 89
all 32165
imp 32166 89
imp 32167 89
all 32168
imp 32169 89
imp 32170 89
all 32171
imp 32172 89
imp 32155 32173
imp 32174 89
imp 32151 32175
imp 32176 89
imp 18795 206
imp 18836 2530
imp 32179 89
imp 32180 89
imp 18801 32181
imp 32182 89
imp 32183 89
all 32184
imp 32185 89
imp 32186 89
all 32187
imp 32188 89
imp 32189 89
all 32190
imp 32191 89
imp 32192 89
all 32193
imp 32194 89
imp 18800 32195
imp 32196 89
imp 32178 32197
imp 32198 89
imp 32199 4480
imp 4653 32200
imp 32177 32201
imp 20632 32202
imp 20632 32203
imp 30989 32204
imp 11293 32205
all 32206
all 32207
all 32208
+ 3818 542
s 32210
+ 32211 1
= 32212 18908
imp 32213 89
all 32214
imp 32215 89
imp 32216 776
= 18914 32210
imp 32218 89
all 32219
imp 32220 89
* 16785 2083
+ 32222 1540
= 18921 32223
* 18923 3777
+ 32225 2083
= 184 32226
imp 32227 89
all 32228
imp 32229 89
imp 32230 1768
all 32231
all 32232
* 17980 4309
+ 32234 2091
s 32235
* 32236 5
s 32237
= 1772 32238
imp 32239 89
all 32240
imp 32241 89
* 1 32238
+ 32243 394
= 17 32244
imp 32245 89
all 32246
imp 32247 89
imp 32248 89
imp 32242 32249
imp 32250 89
imp 32251 89
imp 32233 32252
imp 32253 89
imp 32254 89
imp 1493 32255
imp 32256 89
imp 32257 89
all 32258
imp 32259 89
imp 32260 89
all 32261
imp 32262 89
imp 32263 19002
imp 32264 89
imp 32265 89
imp 32224 32266
imp 32267 89
imp 32268 89
all 32269
imp 32270 89
imp 32271 89
all 32272
imp 32273 89
imp 32274 89
all 32275
imp 32276 89
imp 32277 89
all 32278
imp 32279 89
imp 32221 32280
imp 32281 89
imp 32217 32282
imp 32283 89
imp 4469 19132
imp 3281 32285
imp 32284 32286
imp 18905 32287
imp 31148 32288
all 32289
all 32290
all 32291
all 32292
all 32293
all 32294
s 20341
+ 32296 1
= 32297 20778
imp 32298 89
all 32299
imp 32300 89
imp 32301 776
= 20784 20341
imp 32303 89
all 32304
imp 32305 89
= 20791 20354
* 3766 2055
+ 32308 0
= 184 32309
imp 32310 89
all 32311
imp 32312 89
imp 32313 1768
all 32314
all 32315
s 20499
* 32317 5
s 32318
= 1772 32319
imp 32320 89
all 32321
imp 32322 89
* 1 32319
+ 32324 394
= 17 32325
imp 32326 89
all 32327
imp 32328 89
imp 32329 89
imp 32323 32330
imp 32331 89
imp 32332 89
imp 32316 32333
imp 32334 89
imp 32335 89
imp 1493 32336
imp 32337 89
imp 32338 89
all 32339
imp 32340 89
imp 32341 89
all 32342
imp 32343 89
imp 32344 20834
imp 32345 89
imp 32346 89
imp 32307 32347
imp 32348 89
imp 32349 89
all 32350
imp 32351 89
imp 32352 89
all 32353
imp 32354 89
imp 32355 89
all 32356
imp 32357 89
imp 32358 89
all 32359
imp 32360 89
imp 32306 32361
imp 32362 89
imp 32302 32363
imp 32364 89
imp 4675 3949
imp 4653 32366
imp 32365 32367
imp 20776 32368
imp 20776 32369
imp 32295 32370
imp 11495 32371
all 32372
all 32373
all 32374
all 32375
spec 4698 549 6562
spec 32376 542 32377
spec 32209 1 32378
spec 32146 127 32379
spec 32042 17 32380
spec 31935 5 32381
mp 8738 32382 6562
mp 30107 32383 6562
mp 13881 32384 6562
subst 31572 142 0 6562 6562
mp 13881 32385 32386
* 549 208
+ 32388 0
= 14945 1
+ 32388 142
+ 31727 394
+ 31727 1
= 32392 32393
refl 32391
law 32395
subst 32394 142 0 6562 32396
+ 3368 394
= 14945 32398
subst 32399 394 208 6562 31610
subst 32390 32391 32389 32397 32400
subst 31605 3102 32389 32401 31645
mp 31805 32387 32402
subst 31670 142 0 6562 31671
mp 31726 32403 32404
imp 20101 776
imp 16259 9178
imp 32407 89
imp 32408 89
imp 20107 32409
imp 32410 89
imp 32411 89
all 32412
imp 32413 89
imp 32414 89
all 32415
imp 32416 89
imp 32417 89
all 32418
imp 32419 89
imp 32420 89
all 32421
imp 32422 89
imp 20106 32423
imp 32424 89
imp 32406 32425
imp 32426 89
subst 21523 1606 1606 20163 6562
subst 32427 394 208 6562 32428
mp 31704 32405 32429
mp 22580 6562 32430
intro 32431
gen 32432
mp 20178 20180 32433
intro 32434
dne 32435
mp 3376 6562 32436
intro 32437
imp 21571 206
imp 4170 4861
imp 32440 89
imp 32441 89
imp 21577 32442
imp 32443 89
imp 32444 89
all 32445
imp 32446 89
imp 32447 89
all 32448
imp 32449 89
imp 32450 89
all 32451
imp 32452 89
imp 32453 89
all 32454
imp 32455 89
imp 21576 32456
imp 32457 89
imp 32439 32458
imp 32459 89
= 3972 22321
imp 32461 89
all 32462
imp 32463 89
imp 32464 776
+ 22321 1
= 32466 3970
imp 32467 89
all 32468
imp 32469 89
+ 21788 127
= 32471 3987
= 184 21693
imp 32473 89
all 32474
imp 32475 89
imp 32476 1768
all 32477
all 32478
s 21799
* 32480 5
s 32481
= 592 32482
imp 32483 89
all 32484
imp 32485 89
* 1 32482
+ 32487 142
= 17 32488
imp 32489 89
all 32490
imp 32491 89
imp 32492 89
imp 32486 32493
imp 32494 89
imp 32495 89
imp 32479 32496
imp 32497 89
imp 32498 89
imp 1493 32499
imp 32500 89
imp 32501 89
all 32502
imp 32503 89
imp 32504 89
all 32505
imp 32506 89
imp 32507 3202
imp 32508 89
imp 32509 89
imp 4028 32510
imp 32511 89
imp 32512 89
imp 32472 32513
imp 32514 89
imp 32515 89
all 32516
imp 32517 89
imp 32518 89
all 32519
imp 32520 89
imp 32521 89
all 32522
imp 32523 89
imp 32524 89
all 32525
imp 32526 89
imp 32470 32527
imp 32528 89
imp 32465 32529
imp 32530 89
= 29906 21599
imp 32532 89
all 32533
imp 32534 89
imp 32535 1054
= 21605 29904
imp 32537 89
all 32538
imp 32539 89
= 21611 29920
imp 21648 10821
imp 32542 89
imp 32543 89
imp 29957 32544
imp 32545 89
imp 32546 89
imp 32541 32547
imp 32548 89
imp 32549 89
all 32550
imp 32551 89
imp 32552 89
all 32553
imp 32554 89
imp 32555 89
all 32556
imp 32557 89
imp 32558 89
all 32559
imp 32560 89
imp 32540 32561
imp 32562 89
imp 32536 32563
imp 32564 89
imp 20218 206
imp 14897 4861
imp 32567 89
imp 32568 89
imp 20224 32569
imp 32570 89
imp 32571 89
all 32572
imp 32573 89
imp 32574 89
all 32575
imp 32576 89
imp 32577 89
all 32578
imp 32579 89
imp 32580 89
all 32581
imp 32582 89
imp 20223 32583
imp 32584 89
imp 32566 32585
imp 32586 89
imp 32587 15117
imp 31726 32588
imp 32565 32589
= 30198 4717
imp 32591 89
all 32592
imp 32593 89
imp 32594 2037
= 21678 4516
imp 32596 89
all 32597
imp 32598 89
= 21683 4528
imp 21721 2125
imp 32601 89
imp 32602 89
imp 30248 32603
imp 32604 89
imp 32605 89
imp 32600 32606
imp 32607 89
imp 32608 89
all 32609
imp 32610 89
imp 32611 89
all 32612
imp 32613 89
imp 32614 89
all 32615
imp 32616 89
imp 32617 89
all 32618
imp 32619 89
imp 32599 32620
imp 32621 89
imp 32595 32622
imp 32623 89
imp 20410 206
imp 16259 4861
imp 32626 89
imp 32627 89
imp 20416 32628
imp 32629 89
imp 32630 89
all 32631
imp 32632 89
imp 32633 89
all 32634
imp 32635 89
imp 32636 89
all 32637
imp 32638 89
imp 32639 89
all 32640
imp 32641 89
imp 20415 32642
imp 32643 89
imp 32625 32644
imp 32645 89
imp 32646 15311
imp 4653 32647
imp 32624 32648
all 32649
= 30474 21788
imp 32651 89
all 32652
imp 32653 89
imp 32654 776
= 21794 3987
imp 32656 89
all 32657
imp 32658 89
= 21800 4000
imp 21837 3202
imp 32661 89
imp 32662 89
imp 30525 32663
imp 32664 89
imp 32665 89
imp 32660 32666
imp 32667 89
imp 32668 89
all 32669
imp 32670 89
imp 32671 89
all 32672
imp 32673 89
imp 32674 89
all 32675
imp 32676 89
imp 32677 89
all 32678
imp 32679 89
imp 32659 32680
imp 32681 89
imp 32655 32682
imp 32683 89
imp 20562 206
imp 17884 4861
imp 32686 89
imp 32687 89
imp 20568 32688
imp 32689 89
imp 32690 89
all 32691
imp 32692 89
imp 32693 89
all 32694
imp 32695 89
imp 32696 89
all 32697
imp 32698 89
imp 32699 89
all 32700
imp 32701 89
imp 20567 32702
imp 32703 89
imp 32685 32704
imp 32705 89
imp 32706 14326
imp 4653 32707
imp 32684 32708
all 32709
all 32710
+ 14790 142
s 32712
+ 32713 1
= 32714 21610
imp 32715 89
all 32716
imp 32717 89
imp 32718 776
= 21924 32712
imp 32720 89
all 32721
imp 32722 89
+ 4518 549
= 21929 32724
+ 30767 2091
= 184 32726
imp 32727 89
all 32728
imp 32729 89
imp 32730 1768
all 32731
all 32732
+ 16155 1748
s 32734
* 32735 5
s 32736
= 1772 32737
imp 32738 89
all 32739
imp 32740 89
* 1 32737
+ 32742 394
= 17 32743
imp 32744 89
all 32745
imp 32746 89
imp 32747 89
imp 32741 32748
imp 32749 89
imp 32750 89
imp 32733 32751
imp 32752 89
imp 32753 89
imp 1493 32754
imp 32755 89
imp 32756 89
all 32757
imp 32758 89
imp 32759 89
all 32760
imp 32761 89
imp 32762 21969
imp 32763 89
imp 32764 89
imp 32725 32765
imp 32766 89
imp 32767 89
all 32768
imp 32769 89
imp 32770 89
all 32771
imp 32772 89
imp 32773 89
all 32774
imp 32775 89
imp 32776 89
all 32777
imp 32778 89
imp 32723 32779
imp 32780 89
imp 32719 32781
imp 32782 89
imp 20709 206
imp 18364 4861
imp 32785 89
imp 32786 89
imp 20715 32787
imp 32788 89
imp 32789 89
all 32790
imp 32791 89
imp 32792 89
all 32793
imp 32794 89
imp 32795 89
all 32796
imp 32797 89
imp 32798 89
all 32799
imp 32800 89
imp 20714 32801
imp 32802 89
imp 32784 32803
imp 32804 89
imp 32805 14503
imp 4848 32806
imp 32783 32807
all 32808
all 32809
all 32810
s 4283
+ 32812 1
= 32813 4769
imp 32814 89
all 32815
imp 32816 89
imp 32817 776
= 22035 4283
imp 32819 89
all 32820
imp 32821 89
= 22040 4295
= 1772 4353
imp 32824 89
all 32825
imp 32826 89
+ 4358 394
= 17 32828
imp 32829 89
all 32830
imp 32831 89
imp 32832 89
imp 32827 32833
imp 32834 89
imp 32835 89
imp 4348 32836
imp 32837 89
imp 32838 89
imp 1493 32839
imp 32840 89
imp 32841 89
all 32842
imp 32843 89
imp 32844 89
all 32845
imp 32846 89
imp 32847 22118
imp 32848 89
imp 32849 89
imp 32823 32850
imp 32851 89
imp 32852 89
all 32853
imp 32854 89
imp 32855 89
all 32856
imp 32857 89
imp 32858 89
all 32859
imp 32860 89
imp 32861 89
all 32862
imp 32863 89
imp 32822 32864
imp 32865 89
imp 32818 32866
imp 32867 89
imp 4882 4480
imp 4848 32869
imp 32868 32870
all 32871
all 32872
all 32873
all 32874
spec 4890 542 6562
spec 32875 593 32876
spec 32811 0 32877
spec 32711 17 32878
spec 32650 5 32879
spec 32590 1 32880
= 29906 5
imp 32882 89
all 32883
imp 32884 89
imp 32885 1054
= 8 29904
imp 32887 89
all 32888
imp 32889 89
= 1746 29920
imp 29957 20110
imp 32892 89
imp 32893 89
imp 32891 32894
imp 32895 89
imp 32896 89
all 32897
imp 32898 89
imp 32899 89
all 32900
imp 32901 89
imp 32902 89
all 32903
imp 32904 89
imp 32905 89
all 32906
imp 32907 89
imp 32890 32908
imp 32909 89
imp 32886 32910
imp 32911 89
+ 13621 127
= 3102 1
+ 4704 127
+ 3097 142
+ 3097 1
= 32916 32917
refl 32915
law 32919
subst 32918 127 0 6562 32920
+ 4678 142
= 3102 32922
refl 32913
law 32924
subst 32923 142 0 6562 32925
subst 32914 32915 4705 32921 32926
= 7 14945
imp 32928 89
all 32929
imp 32930 89
imp 32931 1054
= 14951 5
imp 32933 89
all 32934
imp 32935 89
= 14957 142
imp 2193 15038
imp 32938 89
imp 32939 89
imp 32937 32940
imp 32941 89
imp 32942 89
all 32943
imp 32944 89
imp 32945 89
all 32946
imp 32947 89
imp 32948 89
all 32949
imp 32950 89
imp 32951 89
all 32952
imp 32953 89
imp 32936 32954
imp 32955 89
imp 32932 32956
imp 32957 89
refl 4497
law 32959
subst 32958 4497 4497 32960 6562
subst 32912 32913 4705 32927 32961
mp 32531 32881 32962
imp 259 776
imp 3317 9178
imp 32965 89
imp 32966 89
imp 31649 32967
imp 32968 89
imp 32969 89
all 32970
imp 32971 89
imp 32972 89
all 32973
imp 32974 89
imp 32975 89
all 32976
imp 32977 89
imp 32978 89
all 32979
imp 32980 89
imp 749 32981
imp 32982 89
imp 32964 32983
imp 32984 89
subst 22468 0 0 7454 6562
subst 32985 127 0 6562 32986
mp 4653 32963 32987
imp 22418 796
imp 14897 22486
imp 32990 89
imp 32991 89
imp 22424 32992
imp 32993 89
imp 32994 89
all 32995
imp 32996 89
imp 32997 89
all 32998
imp 32999 89
imp 33000 89
all 33001
imp 33002 89
imp 33003 89
all 33004
imp 33005 89
imp 22423 33006
imp 33007 89
imp 32989 33008
imp 33009 89
subst 22529 593 593 22470 6562
subst 33010 142 0 6562 33011
mp 32460 32988 33012
mp 3376 6562 33013
intro 33014
mp 6621 32438 33015
intro 33016
dne 33017
mp 3376 6562 33018
intro 33019
mp 6344 31682 33020
intro 33021
dne 33022
intro 33023
intro 33024
intro 33025
intro 33026
intro 33027
gen 33028
gen 33029
gen 33030
gen 33031
gen 33032
intro 33033
intro 33034
gen 33035
gen 33036
mp 5144 29849 33037
intro 33038
= 13864 6281
imp 33040 89
all 33041
imp 33042 89
imp 33043 89
all 33044
imp 33045 89
= 127 1
= 1297 1
* 5 51
* 17 51
= 33050 70
imp 4852 2166
imp 2412 2226
imp 33053 89
imp 33054 89
imp 4858 33055
imp 33056 89
imp 33057 89
all 33058
imp 33059 89
imp 33060 89
all 33061
imp 33062 89
imp 33063 89
all 33064
imp 33065 89
imp 33066 89
all 33067
imp 33068 89
imp 4857 33069
imp 33070 89
imp 33052 33071
imp 33072 89
= 3088 0
imp 33074 89
all 33075
imp 33076 89
imp 33077 796
= 2 542
imp 33079 89
all 33080
imp 33081 89
= 2168 1540
imp 3260 4632
imp 33084 89
imp 33085 89
imp 33083 33086
imp 33087 89
imp 33088 89
all 33089
imp 33090 89
imp 33091 89
all 33092
imp 33093 89
imp 33094 89
all 33095
imp 33096 89
imp 33097 89
all 33098
imp 33099 89
imp 33082 33100
imp 33101 89
imp 33078 33102
imp 33103 89
imp 33077 206
imp 3260 4861
imp 33106 89
imp 33107 89
imp 33083 33108
imp 33109 89
imp 33110 89
all 33111
imp 33112 89
imp 33113 89
all 33114
imp 33115 89
imp 33116 89
all 33117
imp 33118 89
imp 33119 89
all 33120
imp 33121 89
imp 33082 33122
imp 33123 89
imp 33105 33124
imp 33125 89
imp 33126 119
imp 33104 33127
imp 21540 796
imp 2082 4632
imp 33130 89
imp 33131 89
imp 21546 33132
imp 33133 89
imp 33134 89
all 33135
imp 33136 89
imp 33137 89
all 33138
imp 33139 89
imp 33140 89
all 33141
imp 33142 89
imp 33143 89
all 33144
imp 33145 89
imp 21545 33146
imp 33147 89
imp 33129 33148
imp 33149 89
imp 21567 119
imp 33150 33151
all 33152
spec 10266 0 10267
spec 33153 1 33154
spec 33128 51 33155
mp 4882 33156 6562
spec 2247 142 6562
mp 33073 33157 33158
subst 1243 1 51 33159 9498
refl 33049
law 33161
subst 33051 51 1 33160 33162
= 1297 52
imp 4098 2166
imp 2701 2226
imp 33166 89
imp 33167 89
imp 4827 33168
imp 33169 89
imp 33170 89
all 33171
imp 33172 89
imp 33173 89
all 33174
imp 33175 89
imp 33176 89
all 33177
imp 33178 89
imp 33179 89
all 33180
imp 33181 89
imp 4826 33182
imp 33183 89
imp 33165 33184
imp 33185 89
imp 4852 776
imp 2412 20227
imp 33188 89
imp 33189 89
imp 4858 33190
imp 33191 89
imp 33192 89
all 33193
imp 33194 89
imp 33195 89
all 33196
imp 33197 89
imp 33198 89
all 33199
imp 33200 89
imp 33201 89
all 33202
imp 33203 89
imp 4857 33204
imp 33205 89
imp 33187 33206
imp 33207 89
imp 4882 1017
imp 33208 33209
all 33128
= 2032 127
imp 33212 89
all 33213
imp 33214 89
imp 33215 796
= 128 549
imp 33217 89
all 33218
imp 33219 89
= 2676 1748
imp 2082 2728
imp 33222 89
imp 33223 89
imp 33221 33224
imp 33225 89
imp 33226 89
all 33227
imp 33228 89
imp 33229 89
all 33230
imp 33231 89
imp 33232 89
all 33233
imp 33234 89
imp 33235 89
all 33236
imp 33237 89
imp 33220 33238
imp 33239 89
imp 33216 33240
imp 33241 89
imp 33215 206
imp 2082 2753
imp 33244 89
imp 33245 89
imp 33221 33246
imp 33247 89
imp 33248 89
all 33249
imp 33250 89
imp 33251 89
all 33252
imp 33253 89
imp 33254 89
all 33255
imp 33256 89
imp 33257 89
all 33258
imp 33259 89
imp 33220 33260
imp 33261 89
imp 33243 33262
imp 33263 89
imp 33264 119
imp 33242 33265
all 33266
all 33267
spec 2779 127 6562
spec 33268 0 33269
spec 33211 5 33270
spec 33210 51 33271
mp 4848 33272 6562
spec 2247 127 6562
mp 33186 33273 33274
subst 797 5 51 33275 9788
refl 1297
law 33277
subst 33164 51 5 33276 33278
subst 33048 33049 59 33163 33279
= 1 1297
spec 56 51 6562
subst 33281 1297 51 33282 33278
subst 9417 1297 59 33280 33283
= 4703 0
imp 33285 89
all 33286
imp 33287 89
imp 33288 2166
= 2 4701
imp 33290 89
all 33291
imp 33292 89
= 2168 4719
imp 4758 2226
imp 33295 89
imp 33296 89
imp 33294 33297
imp 33298 89
imp 33299 89
all 33300
imp 33301 89
imp 33302 89
all 33303
imp 33304 89
imp 33305 89
all 33306
imp 33307 89
imp 33308 89
all 33309
imp 33310 89
imp 33293 33311
imp 33312 89
imp 33289 33313
imp 33314 89
imp 33288 776
imp 4758 20227
imp 33317 89
imp 33318 89
imp 33294 33319
imp 33320 89
imp 33321 89
all 33322
imp 33323 89
imp 33324 89
all 33325
imp 33326 89
imp 33327 89
all 33328
imp 33329 89
imp 33330 89
all 33331
imp 33332 89
imp 33293 33333
imp 33334 89
imp 33316 33335
imp 33336 89
s 22766
+ 33338 1
= 33339 0
imp 33340 89
all 33341
imp 33342 89
imp 33343 1054
= 2 22766
imp 33345 89
all 33346
imp 33347 89
= 2168 22694
= 184 5443
imp 33350 89
all 33351
imp 33352 89
imp 33353 1768
all 33354
all 33355
* 5150 5
s 33357
= 1772 33358
imp 33359 89
all 33360
imp 33361 89
* 1 33358
+ 33363 394
= 17 33364
imp 33365 89
all 33366
imp 33367 89
imp 33368 89
imp 33362 33369
imp 33370 89
imp 33371 89
imp 33356 33372
imp 33373 89
imp 33374 89
imp 1493 33375
imp 33376 89
imp 33377 89
all 33378
imp 33379 89
imp 33380 89
all 33381
imp 33382 89
imp 33383 20419
imp 33384 89
imp 33385 89
imp 33349 33386
imp 33387 89
imp 33388 89
all 33389
imp 33390 89
imp 33391 89
all 33392
imp 33393 89
imp 33394 89
all 33395
imp 33396 89
imp 33397 89
all 33398
imp 33399 89
imp 33348 33400
imp 33401 89
imp 33344 33402
imp 33403 89
imp 33343 206
imp 33383 4861
imp 33406 89
imp 33407 89
imp 33349 33408
imp 33409 89
imp 33410 89
all 33411
imp 33412 89
imp 33413 89
all 33414
imp 33415 89
imp 33416 89
all 33417
imp 33418 89
imp 33419 89
all 33420
imp 33421 89
imp 33348 33422
imp 33423 89
imp 33405 33424
imp 33425 89
imp 33426 33047
imp 33404 33427
= 4903 0
imp 33429 89
all 33430
imp 33431 89
imp 33432 796
= 2 4901
imp 33434 89
all 33435
imp 33436 89
= 2168 4920
imp 4957 4632
imp 33439 89
imp 33440 89
imp 33438 33441
imp 33442 89
imp 33443 89
all 33444
imp 33445 89
imp 33446 89
all 33447
imp 33448 89
imp 33449 89
all 33450
imp 33451 89
imp 33452 89
all 33453
imp 33454 89
imp 33437 33455
imp 33456 89
imp 33433 33457
imp 33458 89
imp 33432 206
imp 4957 4861
imp 33461 89
imp 33462 89
imp 33438 33463
imp 33464 89
imp 33465 89
all 33466
imp 33467 89
imp 33468 89
all 33469
imp 33470 89
imp 33471 89
all 33472
imp 33473 89
imp 33474 89
all 33475
imp 33476 89
imp 33437 33477
imp 33478 89
imp 33460 33479
imp 33480 89
imp 33481 119
imp 33459 33482
all 33483
= 22582 127
imp 33485 89
all 33486
imp 33487 89
imp 33488 796
= 128 4719
imp 33490 89
all 33491
imp 33492 89
= 2676 4730
imp 22630 2728
imp 33495 89
imp 33496 89
imp 33494 33497
imp 33498 89
imp 33499 89
all 33500
imp 33501 89
imp 33502 89
all 33503
imp 33504 89
imp 33505 89
all 33506
imp 33507 89
imp 33508 89
all 33509
imp 33510 89
imp 33493 33511
imp 33512 89
imp 33489 33513
imp 33514 89
imp 33488 206
imp 22630 2753
imp 33517 89
imp 33518 89
imp 33494 33519
imp 33520 89
imp 33521 89
all 33522
imp 33523 89
imp 33524 89
all 33525
imp 33526 89
imp 33527 89
all 33528
imp 33529 89
imp 33530 89
all 33531
imp 33532 89
imp 33493 33533
imp 33534 89
imp 33516 33535
imp 33536 89
imp 33537 119
imp 33515 33538
all 33539
all 33540
+ 4212 127
spec 2779 33542 6562
spec 33541 0 33543
spec 33484 17 33544
spec 33428 51 33545
= 33339 5
imp 33547 89
all 33548
imp 33549 89
imp 33550 1054
= 8 22766
imp 33552 89
all 33553
imp 33554 89
= 1746 22694
imp 33383 20110
imp 33557 89
imp 33558 89
imp 33556 33559
imp 33560 89
imp 33561 89
all 33562
imp 33563 89
imp 33564 89
all 33565
imp 33566 89
imp 33567 89
all 33568
imp 33569 89
imp 33570 89
all 33571
imp 33572 89
imp 33555 33573
imp 33574 89
imp 33551 33575
imp 33576 89
* 394 0
+ 33578 0
= 4705 1
+ 0 0
add0 0
law 33582
= 4705 14650
mul0 394
law 33585
refl 33579
law 33587
subst 33584 33578 0 33586 33588
subst 33580 33581 0 33583 33589
= 7 22321
imp 33591 89
all 33592
imp 33593 89
imp 33594 1054
= 32466 5
imp 33596 89
all 33597
imp 33598 89
= 32471 142
imp 32507 10821
imp 33601 89
imp 33602 89
imp 2193 33603
imp 33604 89
imp 33605 89
imp 33600 33606
imp 33607 89
imp 33608 89
all 33609
imp 33610 89
imp 33611 89
all 33612
imp 33613 89
imp 33614 89
all 33615
imp 33616 89
imp 33617 89
all 33618
imp 33619 89
imp 33599 33620
imp 33621 89
imp 33595 33622
imp 33623 89
refl 33542
law 33625
subst 33624 33542 33542 33626 6562
subst 33577 33579 0 33590 33627
mp 33337 33546 33628
spec 2247 33542 6562
mp 33315 33629 33630
subst 33047 51 59 33284 33631
spec 10407 17 10408
subst 33046 17 59 33632 33633
intro 33634
intro 33635
intro 33636
gen 33637
gen 33638
gen 33639
gen 33640
gen 33641
gen 33642
mp 4891 33039 33643
intro 33644
= 542 208
imp 33646 89
all 33647
spec 213 394 6562
spec 7305 394 7310
mp 7303 33650 9246
mp 4258 6562 6562
intro 33652
intro 33653
mp 4268 6562 33654
intro 33655
dne 33656
mp 4258 33651 33657
mp 4495 7889 33658
mp 7886 33659 7893
intro 33660
mp 6930 33649 33661
+ 1001 3368
= 13864 33663
imp 33664 89
all 33665
imp 33666 89
imp 33667 89
all 33668
imp 33669 89
+ 4900 17
s 33671
+ 33672 1
+ 5873 17
= 33673 33674
imp 33675 89
all 33676
imp 33677 89
imp 33678 206
+ 33674 1
= 33680 33671
imp 33681 89
all 33682
imp 33683 89
+ 5918 394
+ 33685 127
+ 4919 394
= 33686 33687
+ 3763 1748
= 184 33689
imp 33690 89
all 33691
imp 33692 89
imp 33693 1768
all 33694
all 33695
+ 4721 720
s 33697
* 33698 5
s 33699
= 1772 33700
imp 33701 89
all 33702
imp 33703 89
* 1 33700
+ 33705 394
= 17 33706
imp 33707 89
all 33708
imp 33709 89
imp 33710 89
imp 33704 33711
imp 33712 89
imp 33713 89
imp 33696 33714
imp 33715 89
imp 33716 89
imp 1493 33717
imp 33718 89
imp 33719 89
all 33720
imp 33721 89
imp 33722 89
all 33723
imp 33724 89
+ 13932 1748
= 184 33726
imp 33727 89
all 33728
imp 33729 89
imp 33730 1768
all 33731
all 33732
+ 13674 720
s 33734
* 33735 5
s 33736
= 592 33737
imp 33738 89
all 33739
imp 33740 89
* 1 33737
+ 33742 142
= 17 33743
imp 33744 89
all 33745
imp 33746 89
imp 33747 89
imp 33741 33748
imp 33749 89
imp 33750 89
imp 33733 33751
imp 33752 89
imp 33753 89
imp 1493 33754
imp 33755 89
imp 33756 89
all 33757
imp 33758 89
imp 33759 89
all 33760
imp 33761 89
imp 33762 2527
imp 33763 89
imp 33764 89
imp 33725 33765
imp 33766 89
imp 33767 89
imp 33688 33768
imp 33769 89
imp 33770 89
all 33771
imp 33772 89
imp 33773 89
all 33774
imp 33775 89
imp 33776 89
all 33777
imp 33778 89
imp 33779 89
all 33780
imp 33781 89
imp 33684 33782
imp 33783 89
imp 33679 33784
imp 33785 89
imp 33786 89
all 33787
+ 4232 127
s 33789
+ 33790 1
= 33791 17
imp 33792 89
all 33793
imp 33794 89
imp 33795 206
= 25 33789
imp 33797 89
all 33798
imp 33799 89
= 1968 4279
+ 14024 1970
= 184 33802
imp 33803 89
all 33804
imp 33805 89
imp 33806 1768
all 33807
all 33808
s 4298
* 33810 5
s 33811
= 1772 33812
imp 33813 89
all 33814
imp 33815 89
* 1 33812
+ 33817 394
= 17 33818
imp 33819 89
all 33820
imp 33821 89
imp 33822 89
imp 33816 33823
imp 33824 89
imp 33825 89
imp 33809 33826
imp 33827 89
imp 33828 89
imp 1493 33829
imp 33830 89
imp 33831 89
all 33832
imp 33833 89
imp 33834 89
all 33835
imp 33836 89
imp 33837 2644
imp 33838 89
imp 33839 89
imp 33801 33840
imp 33841 89
imp 33842 89
all 33843
imp 33844 89
imp 33845 89
all 33846
imp 33847 89
imp 33848 89
all 33849
imp 33850 89
imp 33851 89
all 33852
imp 33853 89
imp 33800 33854
imp 33855 89
imp 33796 33856
imp 33857 89
imp 33858 89
all 33859
imp 33860 89
+ 4700 1
spec 2946 33862 6562
spec 33861 14666 33863
+ 542 5052
+ 4212 5054
= 33865 33866
imp 33867 89
all 33868
imp 33869 89
imp 33870 89
all 33871
imp 33872 89
= 33791 4513
imp 33874 89
all 33875
imp 33876 89
imp 33877 206
+ 4513 1
= 33879 33789
imp 33880 89
all 33881
imp 33882 89
+ 4567 127
= 33884 4279
* 4309 7144
+ 33886 0
= 184 33887
imp 33888 89
all 33889
imp 33890 89
imp 33891 1768
all 33892
all 33893
* 2046 2055
+ 33895 0
s 33896
* 33897 5
s 33898
= 592 33899
imp 33900 89
all 33901
imp 33902 89
* 1 33899
+ 33904 142
= 17 33905
imp 33906 89
all 33907
imp 33908 89
imp 33909 89
imp 33903 33910
imp 33911 89
imp 33912 89
imp 33894 33913
imp 33914 89
imp 33915 89
imp 1493 33916
imp 33917 89
imp 33918 89
all 33919
imp 33920 89
imp 33921 89
all 33922
imp 33923 89
imp 33924 2527
imp 33925 89
imp 33926 89
imp 33837 33927
imp 33928 89
imp 33929 89
imp 33885 33930
imp 33931 89
imp 33932 89
all 33933
imp 33934 89
imp 33935 89
all 33936
imp 33937 89
imp 33938 89
all 33939
imp 33940 89
imp 33941 89
all 33942
imp 33943 89
imp 33883 33944
imp 33945 89
imp 33878 33946
imp 33947 89
imp 33948 89
all 33949
+ 5600 142
s 33951
+ 33952 1
= 33953 17
imp 33954 89
all 33955
imp 33956 89
imp 33957 206
= 25 33951
imp 33959 89
all 33960
imp 33961 89
+ 3743 549
= 1968 33963
= 184 4311
imp 33965 89
all 33966
imp 33967 89
imp 33968 1768
all 33969
all 33970
s 33689
* 33972 5
s 33973
= 1772 33974
imp 33975 89
all 33976
imp 33977 89
* 1 33974
+ 33979 394
= 17 33980
imp 33981 89
all 33982
imp 33983 89
imp 33984 89
imp 33978 33985
imp 33986 89
imp 33987 89
imp 33971 33988
imp 33989 89
imp 33990 89
imp 1493 33991
imp 33992 89
imp 33993 89
all 33994
imp 33995 89
imp 33996 89
all 33997
imp 33998 89
imp 33999 2644
imp 34000 89
imp 34001 89
imp 33964 34002
imp 34003 89
imp 34004 89
all 34005
imp 34006 89
imp 34007 89
all 34008
imp 34009 89
imp 34010 89
all 34011
imp 34012 89
imp 34013 89
all 34014
imp 34015 89
imp 33962 34016
imp 34017 89
imp 33958 34018
imp 34019 89
imp 34020 89
all 34021
imp 34022 89
* 549 593
+ 34024 0
+ 4207 5
spec 2946 34026 6562
spec 34023 34025 34027
+ 549 7990
+ 4700 7854
= 34029 34030
imp 34031 89
all 34032
imp 34033 89
imp 34034 89
all 34035
imp 34036 89
= 592 142
imp 34038 89
all 34039
imp 34040 89
imp 34041 206
= 2376 549
imp 2701 3637
imp 34044 89
imp 34045 89
imp 34043 34046
imp 34047 89
imp 34048 89
all 34049
imp 34050 89
imp 34051 89
all 34052
imp 34053 89
imp 34054 89
all 34055
imp 34056 89
imp 34057 89
all 34058
imp 34059 89
imp 9379 34060
imp 34061 89
imp 34042 34062
imp 34063 89
imp 34064 89
all 34065
imp 6446 89
all 34067
imp 34068 89
spec 2946 17 6562
spec 34069 17 34070
+ 720 4210
+ 4207 4213
= 34072 34073
imp 34074 89
all 34075
imp 34076 89
imp 34077 89
all 34078
imp 34079 89
imp 4882 89
all 34081
spec 7584 0 7585
+ 1540 8711
+ 4900 8713
= 34084 34085
imp 34086 89
all 34087
imp 34088 89
imp 34089 89
all 34090
imp 34091 89
imp 12466 89
all 34093
imp 29400 206
= 25 2091
imp 34096 89
all 34097
imp 34098 89
= 1968 2046
imp 3917 2644
imp 34101 89
imp 34102 89
imp 34100 34103
imp 34104 89
imp 34105 89
all 34106
imp 34107 89
imp 34108 89
all 34109
imp 34110 89
imp 34111 89
all 34112
imp 34113 89
imp 34114 89
all 34115
imp 34116 89
imp 34099 34117
imp 34118 89
imp 34095 34119
imp 34120 89
imp 34121 89
all 34122
imp 34123 89
spec 2946 1540 6562
spec 34124 720 34125
+ 1748 4470
+ 4232 4472
= 34127 34128
imp 34129 89
all 34130
imp 34131 89
imp 34132 89
all 34133
imp 34134 89
= 3872 2385
imp 34136 89
all 34137
imp 34138 89
imp 34139 206
= 26443 2046
imp 3917 26471
imp 34142 89
imp 34143 89
imp 34141 34144
imp 34145 89
imp 34146 89
all 34147
imp 34148 89
imp 34149 89
all 34150
imp 34151 89
imp 34152 89
all 34153
imp 34154 89
imp 34155 89
all 34156
imp 34157 89
imp 15663 34158
imp 34159 89
imp 34140 34160
imp 34161 89
imp 34162 89
all 34163
spec 23065 1978 23066
+ 1970 3939
+ 5600 3941
= 34166 34167
imp 34168 89
all 34169
imp 34170 89
imp 34171 89
all 34172
imp 34173 89
+ 549 3939
+ 5862 3941
= 34175 34176
imp 34177 89
all 34178
imp 34179 89
imp 34180 89
all 34181
imp 34182 89
+ 161 268
= 4232 34184
+ 720 16983
+ 13621 16985
= 34186 34187
imp 34188 89
all 34189
imp 34190 89
imp 34191 89
all 34192
imp 34193 89
+ 2091 16983
+ 4919 16985
= 34195 34196
imp 34197 89
all 34198
imp 34199 89
imp 34200 89
all 34201
imp 34202 89
imp 25818 34203
imp 34194 34204
imp 34185 34205
imp 23133 34206
+ 5862 59
= 5600 34208
+ 1540 17228
+ 3101 17230
= 34210 34211
imp 34212 89
all 34213
imp 34214 89
imp 34215 89
all 34216
imp 34217 89
+ 2054 17228
+ 4278 17230
= 34219 34220
imp 34221 89
all 34222
imp 34223 89
imp 34224 89
all 34225
imp 34226 89
imp 25958 34227
imp 34218 34228
imp 34209 34229
imp 23168 34230
all 34231
* 542 17
+ 34233 59
= 4919 34234
+ 1748 17691
* 720 142
+ 34237 17693
= 34236 34238
imp 34239 89
all 34240
imp 34241 89
imp 34242 89
all 34243
imp 34244 89
= 23171 17694
imp 34246 89
all 34247
imp 34248 89
imp 34249 89
all 34250
imp 34251 89
+ 2083 17691
+ 3743 17693
= 34253 34254
imp 34255 89
all 34256
imp 34257 89
imp 34258 89
all 34259
imp 34260 89
imp 34252 34261
imp 34245 34262
imp 34235 34263
imp 23204 34264
all 34265
all 34266
+ 1540 720
= 2054 34268
+ 1970 18179
= 34270 23207
imp 34271 89
all 34272
imp 34273 89
imp 34274 89
all 34275
imp 34276 89
= 23206 18182
imp 34278 89
all 34279
imp 34280 89
imp 34281 89
all 34282
imp 34283 89
+ 2046 18179
+ 4721 18181
= 34285 34286
imp 34287 89
all 34288
imp 34289 89
imp 34290 89
all 34291
imp 34292 89
imp 34284 34293
imp 34277 34294
imp 23241 34295
imp 34269 34296
all 34297
all 34298
all 34299
+ 1748 142
= 2083 34301
+ 2091 18649
= 34303 23243
imp 34304 89
all 34305
imp 34306 89
imp 34307 89
all 34308
imp 34309 89
+ 3759 18649
+ 4297 18651
= 34311 34312
imp 34313 89
all 34314
imp 34315 89
imp 34316 89
all 34317
imp 34318 89
imp 23258 34319
imp 34310 34320
imp 23277 34321
imp 34302 34322
all 34323
all 34324
all 34325
all 34326
= 4721 4208
+ 4309 19122
+ 3763 19124
= 34329 34330
imp 34331 89
all 34332
imp 34333 89
imp 34334 89
all 34335
imp 34336 89
imp 23294 34337
imp 23286 34338
imp 34328 34339
imp 23313 34340
all 34341
all 34342
all 34343
all 34344
all 34345
= 11307 4208
+ 3778 19536
+ 16780 19538
= 34348 34349
imp 34350 89
all 34351
imp 34352 89
imp 34353 89
all 34354
imp 34355 89
imp 23332 34356
imp 23324 34357
imp 34347 34358
imp 23352 34359
all 34360
all 34361
all 34362
all 34363
all 34364
all 34365
= 4309 2595
+ 3777 19823
= 34368 23371
imp 34369 89
all 34370
imp 34371 89
imp 34372 89
all 34373
imp 34374 89
imp 23369 34375
imp 23361 34376
imp 4209 34377
imp 34367 34378
all 34379
all 34380
all 34381
all 34382
all 34383
all 34384
all 34385
spec 23430 1540 23431
spec 34386 720 34387
spec 34366 549 34388
spec 34346 394 34389
spec 34327 142 34390
spec 34300 127 34391
spec 34267 5 34392
spec 34232 17 34393
spec 34207 1 34394
s 33963
+ 34396 1
+ 3167 549
s 34398
= 34397 34399
imp 34400 89
all 34401
imp 34402 89
imp 34403 2037
+ 34399 1
= 34405 33963
imp 34406 89
all 34407
imp 34408 89
s 33726
+ 34410 127
= 34411 33689
+ 3768 2046
= 184 34413
imp 34414 89
all 34415
imp 34416 89
imp 34417 1768
all 34418
all 34419
+ 3779 2054
s 34421
* 34422 5
s 34423
= 1772 34424
imp 34425 89
all 34426
imp 34427 89
* 1 34424
+ 34429 394
= 17 34430
imp 34431 89
all 34432
imp 34433 89
imp 34434 89
imp 34428 34435
imp 34436 89
imp 34437 89
imp 34420 34438
imp 34439 89
imp 34440 89
imp 1493 34441
imp 34442 89
imp 34443 89
all 34444
imp 34445 89
imp 34446 89
all 34447
imp 34448 89
* 3766 3777
+ 34450 2046
s 34451
= 184 34452
imp 34453 89
all 34454
imp 34455 89
imp 34456 1768
all 34457
all 34458
+ 15563 2054
s 34460
s 34461
* 34462 5
s 34463
= 592 34464
imp 34465 89
all 34466
imp 34467 89
* 1 34464
+ 34469 142
= 17 34470
imp 34471 89
all 34472
imp 34473 89
imp 34474 89
imp 34468 34475
imp 34476 89
imp 34477 89
imp 34459 34478
imp 34479 89
imp 34480 89
imp 1493 34481
imp 34482 89
imp 34483 89
all 34484
imp 34485 89
imp 34486 89
all 34487
imp 34488 89
imp 34489 2125
imp 34490 89
imp 34491 89
imp 34449 34492
imp 34493 89
imp 34494 89
imp 34412 34495
imp 34496 89
imp 34497 89
all 34498
imp 34499 89
imp 34500 89
all 34501
imp 34502 89
imp 34503 89
all 34504
imp 34505 89
imp 34506 89
all 34507
imp 34508 89
imp 34409 34509
imp 34510 89
imp 34404 34511
imp 34512 89
= 34397 34398
imp 34514 89
all 34515
imp 34516 89
imp 34517 6907
+ 34398 1
= 34519 33963
imp 34520 89
all 34521
imp 34522 89
+ 33726 127
= 34524 33689
= 184 34451
imp 34526 89
all 34527
imp 34528 89
imp 34529 1768
all 34530
all 34531
* 34461 5
s 34533
= 592 34534
imp 34535 89
all 34536
imp 34537 89
* 1 34534
+ 34539 142
= 17 34540
imp 34541 89
all 34542
imp 34543 89
imp 34544 89
imp 34538 34545
imp 34546 89
imp 34547 89
imp 34532 34548
imp 34549 89
imp 34550 89
imp 1493 34551
imp 34552 89
imp 34553 89
all 34554
imp 34555 89
imp 34556 89
all 34557
imp 34558 89
imp 34559 17815
imp 34560 89
imp 34561 89
imp 34449 34562
imp 34563 89
imp 34564 89
imp 34525 34565
imp 34566 89
imp 34567 89
all 34568
imp 34569 89
imp 34570 89
all 34571
imp 34572 89
imp 34573 89
all 34574
imp 34575 89
imp 34576 89
all 34577
imp 34578 89
imp 34523 34579
imp 34580 89
imp 34518 34581
imp 34582 89
s 34396
+ 34584 1
= 34585 34399
imp 34586 89
all 34587
imp 34588 89
imp 34589 23675
= 34405 34396
imp 34591 89
all 34592
imp 34593 89
= 34411 33972
s 34413
= 184 34596
imp 34597 89
all 34598
imp 34599 89
imp 34600 1768
all 34601
all 34602
s 34422
* 34604 5
s 34605
= 1772 34606
imp 34607 89
all 34608
imp 34609 89
* 1 34606
+ 34611 394
= 17 34612
imp 34613 89
all 34614
imp 34615 89
imp 34616 89
imp 34610 34617
imp 34618 89
imp 34619 89
imp 34603 34620
imp 34621 89
imp 34622 89
imp 1493 34623
imp 34624 89
imp 34625 89
all 34626
imp 34627 89
imp 34628 89
all 34629
imp 34630 89
imp 34489 23765
imp 34632 89
imp 34633 89
imp 34631 34634
imp 34635 89
imp 34636 89
imp 34595 34637
imp 34638 89
imp 34639 89
all 34640
imp 34641 89
imp 34642 89
all 34643
imp 34644 89
imp 34645 89
all 34646
imp 34647 89
imp 34648 89
all 34649
imp 34650 89
imp 34594 34651
imp 34652 89
imp 34590 34653
imp 34654 89
s 33698
+ 34656 1
= 34657 33735
imp 34658 89
all 34659
imp 34660 89
imp 34661 23904
+ 33735 1
= 34663 33698
imp 34664 89
all 34665
imp 34666 89
+ 14061 1970
s 34668
+ 34669 127
s 33802
= 34670 34671
+ 16786 3759
s 34673
= 184 34674
imp 34675 89
all 34676
imp 34677 89
imp 34678 1768
all 34679
all 34680
s 4301
s 34682
* 34683 5
s 34684
= 1772 34685
imp 34686 89
all 34687
imp 34688 89
* 1 34685
+ 34690 394
= 17 34691
imp 34692 89
all 34693
imp 34694 89
imp 34695 89
imp 34689 34696
imp 34697 89
imp 34698 89
imp 34681 34699
imp 34700 89
imp 34701 89
imp 1493 34702
imp 34703 89
imp 34704 89
all 34705
imp 34706 89
imp 34707 89
all 34708
imp 34709 89
* 16785 3767
+ 34711 3759
s 34712
= 184 34713
imp 34714 89
all 34715
imp 34716 89
imp 34717 1768
all 34718
all 34719
+ 31042 2083
s 34721
s 34722
* 34723 5
s 34724
= 592 34725
imp 34726 89
all 34727
imp 34728 89
* 1 34725
+ 34730 142
= 17 34731
imp 34732 89
all 34733
imp 34734 89
imp 34735 89
imp 34729 34736
imp 34737 89
imp 34738 89
imp 34720 34739
imp 34740 89
imp 34741 89
imp 1493 34742
imp 34743 89
imp 34744 89
all 34745
imp 34746 89
imp 34747 89
all 34748
imp 34749 89
imp 34750 23993
imp 34751 89
imp 34752 89
imp 34710 34753
imp 34754 89
imp 34755 89
imp 34672 34756
imp 34757 89
imp 34758 89
all 34759
imp 34760 89
imp 34761 89
all 34762
imp 34763 89
imp 34764 89
all 34765
imp 34766 89
imp 34767 89
all 34768
imp 34769 89
imp 34667 34770
imp 34771 89
imp 34662 34772
imp 34773 89
+ 33698 1
= 34775 33734
imp 34776 89
all 34777
imp 34778 89
imp 34779 6946
+ 33734 1
= 34781 33697
imp 34782 89
all 34783
imp 34784 89
+ 34668 127
= 34786 33802
= 184 34673
imp 34788 89
all 34789
imp 34790 89
imp 34791 1768
all 34792
all 34793
* 34682 5
s 34795
= 1772 34796
imp 34797 89
all 34798
imp 34799 89
* 1 34796
+ 34801 394
= 17 34802
imp 34803 89
all 34804
imp 34805 89
imp 34806 89
imp 34800 34807
imp 34808 89
imp 34809 89
imp 34794 34810
imp 34811 89
imp 34812 89
imp 1493 34813
imp 34814 89
imp 34815 89
all 34816
imp 34817 89
imp 34818 89
all 34819
imp 34820 89
= 184 34712
imp 34822 89
all 34823
imp 34824 89
imp 34825 1768
all 34826
all 34827
* 34722 5
s 34829
= 592 34830
imp 34831 89
all 34832
imp 34833 89
* 1 34830
+ 34835 142
= 17 34836
imp 34837 89
all 34838
imp 34839 89
imp 34840 89
imp 34834 34841
imp 34842 89
imp 34843 89
imp 34828 34844
imp 34845 89
imp 34846 89
imp 1493 34847
imp 34848 89
imp 34849 89
all 34850
imp 34851 89
imp 34852 89
all 34853
imp 34854 89
imp 34855 25834
imp 34856 89
imp 34857 89
imp 34821 34858
imp 34859 89
imp 34860 89
imp 34787 34861
imp 34862 89
imp 34863 89
all 34864
imp 34865 89
imp 34866 89
all 34867
imp 34868 89
imp 34869 89
all 34870
imp 34871 89
imp 34872 89
all 34873
imp 34874 89
imp 34785 34875
imp 34876 89
imp 34780 34877
imp 34878 89
= 34775 33735
imp 34880 89
all 34881
imp 34882 89
imp 34883 206
= 34663 33697
imp 34885 89
all 34886
imp 34887 89
= 34670 33802
imp 34750 2527
imp 34890 89
imp 34891 89
imp 34821 34892
imp 34893 89
imp 34894 89
imp 34889 34895
imp 34896 89
imp 34897 89
all 34898
imp 34899 89
imp 34900 89
all 34901
imp 34902 89
imp 34903 89
all 34904
imp 34905 89
imp 34906 89
all 34907
imp 34908 89
imp 34888 34909
imp 34910 89
imp 34884 34911
imp 34912 89
= 1748 2039
imp 34913 34914
imp 34879 34915
imp 34774 34916
s 33810
+ 34918 1
+ 3158 1540
s 34920
= 34919 34921
imp 34922 89
all 34923
imp 34924 89
= 1970 0
imp 34925 34926
+ 34921 1
= 34928 33810
imp 34929 89
all 34930
imp 34931 89
+ 15377 2091
s 34933
+ 34934 127
= 34935 4312
+ 17031 4309
s 34937
= 184 34938
imp 34939 89
all 34940
imp 34941 89
imp 34942 1768
all 34943
all 34944
s 34596
* 34946 5
s 34947
= 1772 34948
imp 34949 89
all 34950
imp 34951 89
* 1 34948
+ 34953 394
= 17 34954
imp 34955 89
all 34956
imp 34957 89
imp 34958 89
imp 34952 34959
imp 34960 89
imp 34961 89
imp 34945 34962
imp 34963 89
imp 34964 89
imp 1493 34965
imp 34966 89
imp 34967 89
all 34968
imp 34969 89
imp 34970 89
all 34971
imp 34972 89
* 17030 3766
+ 34974 4309
s 34975
= 184 34976
imp 34977 89
all 34978
imp 34979 89
imp 34980 1768
all 34981
all 34982
s 34452
* 34984 5
s 34985
= 592 34986
imp 34987 89
all 34988
imp 34989 89
* 1 34986
+ 34991 142
= 17 34992
imp 34993 89
all 34994
imp 34995 89
imp 34996 89
imp 34990 34997
imp 34998 89
imp 34999 89
imp 34983 35000
imp 35001 89
imp 35002 89
imp 1493 35003
imp 35004 89
imp 35005 89
all 35006
imp 35007 89
imp 35008 89
all 35009
imp 35010 89
* 59 2046
= 35012 17
imp 35013 89
imp 1869 35014
imp 35015 89
imp 35016 89
imp 35011 35017
imp 35018 89
imp 35019 89
imp 34973 35020
imp 35021 89
imp 35022 89
imp 34936 35023
imp 35024 89
imp 35025 89
all 35026
imp 35027 89
imp 35028 89
all 35029
imp 35030 89
imp 35031 89
all 35032
imp 35033 89
imp 35034 89
all 35035
imp 35036 89
imp 34932 35037
imp 35038 89
imp 34927 35039
imp 35040 89
+ 33810 1
= 35042 34920
imp 35043 89
all 35044
imp 35045 89
imp 35046 796
+ 34920 1
= 35048 4298
imp 35049 89
all 35050
imp 35051 89
+ 34933 127
= 35053 4311
= 184 34937
imp 35055 89
all 35056
imp 35057 89
imp 35058 1768
all 35059
all 35060
* 34596 5
s 35062
= 1772 35063
imp 35064 89
all 35065
imp 35066 89
* 1 35063
+ 35068 394
= 17 35069
imp 35070 89
all 35071
imp 35072 89
imp 35073 89
imp 35067 35074
imp 35075 89
imp 35076 89
imp 35061 35077
imp 35078 89
imp 35079 89
imp 1493 35080
imp 35081 89
imp 35082 89
all 35083
imp 35084 89
imp 35085 89
all 35086
imp 35087 89
= 184 34975
imp 35089 89
all 35090
imp 35091 89
imp 35092 1768
all 35093
all 35094
* 34452 5
s 35096
= 592 35097
imp 35098 89
all 35099
imp 35100 89
* 1 35097
+ 35102 142
= 17 35103
imp 35104 89
all 35105
imp 35106 89
imp 35107 89
imp 35101 35108
imp 35109 89
imp 35110 89
imp 35095 35111
imp 35112 89
imp 35113 89
imp 1493 35114
imp 35115 89
imp 35116 89
all 35117
imp 35118 89
imp 35119 89
all 35120
imp 35121 89
imp 35122 2453
imp 35123 89
imp 35124 89
imp 35088 35125
imp 35126 89
imp 35127 89
imp 35054 35128
imp 35129 89
imp 35130 89
all 35131
imp 35132 89
imp 35133 89
all 35134
imp 35135 89
imp 35136 89
all 35137
imp 35138 89
imp 35139 89
all 35140
imp 35141 89
imp 35052 35142
imp 35143 89
imp 35047 35144
imp 35145 89
= 35042 34921
imp 35147 89
all 35148
imp 35149 89
imp 35150 206
= 34928 4298
imp 35152 89
all 35153
imp 35154 89
= 34935 4311
imp 35011 2527
imp 35157 89
imp 35158 89
imp 35088 35159
imp 35160 89
imp 35161 89
imp 35156 35162
imp 35163 89
imp 35164 89
all 35165
imp 35166 89
imp 35167 89
all 35168
imp 35169 89
imp 35170 89
all 35171
imp 35172 89
imp 35173 89
all 35174
imp 35175 89
imp 35155 35176
imp 35177 89
imp 35151 35178
imp 35179 89
= 1970 8
imp 35180 35181
imp 35146 35182
imp 35041 35183
all 35184
s 33972
+ 35186 1
= 35187 34410
imp 35188 89
all 35189
imp 35190 89
imp 35191 776
+ 34410 1
= 35193 33972
imp 35194 89
all 35195
imp 35196 89
+ 34461 127
= 35198 34422
+ 17493 3778
s 35200
= 184 35201
imp 35202 89
all 35203
imp 35204 89
imp 35205 1768
all 35206
all 35207
s 34674
* 35209 5
s 35210
= 1772 35211
imp 35212 89
all 35213
imp 35214 89
* 1 35211
+ 35216 394
= 17 35217
imp 35218 89
all 35219
imp 35220 89
imp 35221 89
imp 35215 35222
imp 35223 89
imp 35224 89
imp 35208 35225
imp 35226 89
imp 35227 89
imp 1493 35228
imp 35229 89
imp 35230 89
all 35231
imp 35232 89
imp 35233 89
all 35234
imp 35235 89
* 17492 16785
+ 35237 3778
s 35238
= 184 35239
imp 35240 89
all 35241
imp 35242 89
imp 35243 1768
all 35244
all 35245
s 34713
* 35247 5
s 35248
= 592 35249
imp 35250 89
all 35251
imp 35252 89
* 1 35249
+ 35254 142
= 17 35255
imp 35256 89
all 35257
imp 35258 89
imp 35259 89
imp 35253 35260
imp 35261 89
imp 35262 89
imp 35246 35263
imp 35264 89
imp 35265 89
imp 1493 35266
imp 35267 89
imp 35268 89
all 35269
imp 35270 89
imp 35271 89
all 35272
imp 35273 89
imp 35274 3202
imp 35275 89
imp 35276 89
imp 35236 35277
imp 35278 89
imp 35279 89
imp 35199 35280
imp 35281 89
imp 35282 89
all 35283
imp 35284 89
imp 35285 89
all 35286
imp 35287 89
imp 35288 89
all 35289
imp 35290 89
imp 35291 89
all 35292
imp 35293 89
imp 35197 35294
imp 35295 89
imp 35192 35296
imp 35297 89
+ 33972 1
= 35299 33726
imp 35300 89
all 35301
imp 35302 89
imp 35303 796
+ 33726 1
= 35305 33689
imp 35306 89
all 35307
imp 35308 89
+ 34460 127
= 35310 34421
= 184 35200
imp 35312 89
all 35313
imp 35314 89
imp 35315 1768
all 35316
all 35317
* 34674 5
s 35319
= 1772 35320
imp 35321 89
all 35322
imp 35323 89
* 1 35320
+ 35325 394
= 17 35326
imp 35327 89
all 35328
imp 35329 89
imp 35330 89
imp 35324 35331
imp 35332 89
imp 35333 89
imp 35318 35334
imp 35335 89
imp 35336 89
imp 1493 35337
imp 35338 89
imp 35339 89
all 35340
imp 35341 89
imp 35342 89
all 35343
imp 35344 89
= 184 35238
imp 35346 89
all 35347
imp 35348 89
imp 35349 1768
all 35350
all 35351
* 34713 5
s 35353
= 592 35354
imp 35355 89
all 35356
imp 35357 89
* 1 35354
+ 35359 142
= 17 35360
imp 35361 89
all 35362
imp 35363 89
imp 35364 89
imp 35358 35365
imp 35366 89
imp 35367 89
imp 35352 35368
imp 35369 89
imp 35370 89
imp 1493 35371
imp 35372 89
imp 35373 89
all 35374
imp 35375 89
imp 35376 89
all 35377
imp 35378 89
imp 35379 2453
imp 35380 89
imp 35381 89
imp 35345 35382
imp 35383 89
imp 35384 89
imp 35311 35385
imp 35386 89
imp 35387 89
all 35388
imp 35389 89
imp 35390 89
all 35391
imp 35392 89
imp 35393 89
all 35394
imp 35395 89
imp 35396 89
all 35397
imp 35398 89
imp 35309 35399
imp 35400 89
imp 35304 35401
imp 35402 89
= 35299 34410
imp 35404 89
all 35405
imp 35406 89
imp 35407 206
= 35193 33689
imp 35409 89
all 35410
imp 35411 89
= 35198 34421
imp 35274 2527
imp 35414 89
imp 35415 89
imp 35345 35416
imp 35417 89
imp 35418 89
imp 35413 35419
imp 35420 89
imp 35421 89
all 35422
imp 35423 89
imp 35424 89
all 35425
imp 35426 89
imp 35427 89
all 35428
imp 35429 89
imp 35430 89
all 35431
imp 35432 89
imp 35412 35433
imp 35434 89
imp 35408 35435
imp 35436 89
imp 35437 3414
imp 35403 35438
imp 35298 35439
all 35440
all 35441
s 34671
+ 35443 1
= 35444 591
imp 35445 89
all 35446
imp 35447 89
imp 35448 776
= 592 34671
imp 35450 89
all 35451
imp 35452 89
= 2487 34682
+ 17981 3777
s 35455
= 184 35456
imp 35457 89
all 35458
imp 35459 89
imp 35460 1768
all 35461
all 35462
s 34938
* 35464 5
s 35465
= 1772 35466
imp 35467 89
all 35468
imp 35469 89
* 1 35466
+ 35471 394
= 17 35472
imp 35473 89
all 35474
imp 35475 89
imp 35476 89
imp 35470 35477
imp 35478 89
imp 35479 89
imp 35463 35480
imp 35481 89
imp 35482 89
imp 1493 35483
imp 35484 89
imp 35485 89
all 35486
imp 35487 89
imp 35488 89
all 35489
imp 35490 89
imp 35491 3392
imp 35492 89
imp 35493 89
imp 35454 35494
imp 35495 89
imp 35496 89
all 35497
imp 35498 89
imp 35499 89
all 35500
imp 35501 89
imp 35502 89
all 35503
imp 35504 89
imp 35505 89
all 35506
imp 35507 89
imp 35453 35508
imp 35509 89
imp 35449 35510
imp 35511 89
+ 34671 1
= 35513 142
imp 35514 89
all 35515
imp 35516 89
imp 35517 796
= 143 33802
imp 35519 89
all 35520
imp 35521 89
= 2376 4301
= 184 35455
imp 35524 89
all 35525
imp 35526 89
imp 35527 1768
all 35528
all 35529
* 34938 5
s 35531
= 1772 35532
imp 35533 89
all 35534
imp 35535 89
* 1 35532
+ 35537 394
= 17 35538
imp 35539 89
all 35540
imp 35541 89
imp 35542 89
imp 35536 35543
imp 35544 89
imp 35545 89
imp 35530 35546
imp 35547 89
imp 35548 89
imp 1493 35549
imp 35550 89
imp 35551 89
all 35552
imp 35553 89
imp 35554 89
all 35555
imp 35556 89
imp 35557 2456
imp 35558 89
imp 35559 89
imp 35523 35560
imp 35561 89
imp 35562 89
all 35563
imp 35564 89
imp 35565 89
all 35566
imp 35567 89
imp 35568 89
all 35569
imp 35570 89
imp 35571 89
all 35572
imp 35573 89
imp 35522 35574
imp 35575 89
imp 35518 35576
imp 35577 89
= 35513 591
imp 35579 89
all 35580
imp 35581 89
imp 35582 206
= 592 33802
imp 35584 89
all 35585
imp 35586 89
= 2487 4301
imp 35557 2530
imp 35589 89
imp 35590 89
imp 35588 35591
imp 35592 89
imp 35593 89
all 35594
imp 35595 89
imp 35596 89
all 35597
imp 35598 89
imp 35599 89
all 35600
imp 35601 89
imp 35602 89
all 35603
imp 35604 89
imp 35587 35605
imp 35606 89
imp 35583 35607
imp 35608 89
imp 35609 3414
imp 35578 35610
imp 35512 35611
all 35612
all 35613
all 35614
+ 13683 542
spec 3421 4279 6562
spec 35615 35616 35617
spec 35442 1540 35618
spec 35185 394 35619
spec 34917 142 35620
= 34657 5
imp 35622 89
all 35623
imp 35624 89
imp 35625 23904
= 8 33698
imp 35627 89
all 35628
imp 35629 89
= 1746 34671
imp 1835 23993
imp 35632 89
imp 35633 89
imp 34710 35634
imp 35635 89
imp 35636 89
imp 35631 35637
imp 35638 89
imp 35639 89
all 35640
imp 35641 89
imp 35642 89
all 35643
imp 35644 89
imp 35645 89
all 35646
imp 35647 89
imp 35648 89
all 35649
imp 35650 89
imp 35630 35651
imp 35652 89
imp 35626 35653
imp 35654 89
s 35616
* 2054 2385
+ 35657 0
= 35658 1
+ 13683 2091
+ 3167 2054
= 35661 1
+ 13683 1606
+ 3167 1808
= 35664 1
* 1748 2091
+ 542 35666
+ 51 35667
= 1 34399
= 34399 1
+ 35667 51
+ 549 6188
+ 35672 51
= 35673 1
+ 51 35666
+ 542 35675
+ 549 246
+ 51 7209
= 35677 35678
+ 720 8
+ 5 7673
= 35680 35681
all 35682
spec 34 542 6562
spec 35683 51 35684
spec 35679 35666 35685
+ 35666 51
+ 542 35687
+ 6188 51
+ 549 35689
= 35690 7209
+ 6188 1
+ 1 6188
= 35692 35693
spec 15 35666 6562
spec 35694 51 35695
refl 35688
law 35697
subst 35691 35687 35675 35696 35698
+ 35672 1
+ 549 35692
= 35700 35701
+ 720 5
+ 35703 1
= 35704 35680
all 35705
spec 23 542 6562
spec 35706 35666 35707
spec 35702 51 35708
subst 35674 35688 35676 35699 35709
subst 35674 35676 35668 35686 35710
s 35667
= 1 35673
+ 35667 0
s 35714
+ 35672 0
s 35716
= 35717 208
add0 35667
law 35719
refl 35715
law 35721
subst 35718 35714 35667 35720 35722
addS 35667 0
law 35724
subst 35674 35715 35712 35723 35725
refl 35671
law 35727
subst 35713 35671 35712 35726 35728
= 34399 208
= 34398 1
+ 35666 542
spec 35694 542 35695
+ 1 549
= 34398 35734
spec 24603 1748 24604
refl 35616
law 35737
subst 35735 13683 35666 35736 35738
subst 35731 35732 35667 35733 35739
refl 35656
law 35741
subst 35730 35616 35667 35740 35742
subst 35670 35712 35671 35729 35743
subst 35670 35671 35668 35711 35744
subst 35669 35656 35668 35745 35742
+ 35666 24618
+ 6188 28435
= 35748 1
+ 51 35732
+ 6188 549
+ 51 35751
= 35752 246
refl 35750
law 35754
subst 35753 35732 35667 35733 35755
+ 6188 246
+ 51 35692
= 35757 35758
+ 11921 8
+ 11921 1
+ 5 35761
= 35760 35762
all 35763
spec 34 35666 6562
spec 35764 51 35765
spec 35759 542 35766
subst 35749 35750 35668 35756 35767
+ 35666 1606
+ 6188 1808
= 35770 35692
= 1808 1
= 7209 35734
spec 15 542 6562
spec 35773 51 35774
= 1 28462
= 28462 1
= 28470 208
add0 542
law 35779
refl 24654
law 35781
subst 35778 24653 542 35780 35782
addS 542 0
law 35784
subst 35777 24654 1606 35783 35785
refl 24648
law 35787
subst 35776 24648 1606 35786 35788
subst 35772 24648 24618 35775 35789
refl 35769
law 35791
subst 35771 1606 24618 35790 35792
+ 1 1808
= 35664 35794
refl 35663
law 35796
subst 35795 13683 35666 35736 35797
subst 35665 35769 35747 35793 35798
subst 35665 35747 35668 35768 35799
subst 35665 35668 35656 35746 35800
+ 3167 1
= 35661 35802
refl 35660
law 35804
subst 35803 2091 1606 6562 35805
subst 35662 35663 35656 35801 35806
+ 35666 2091
= 1 35661
= 35661 24687
subst 35810 13683 35666 35736 35805
subst 35809 35660 35808 35811 35805
+ 35808 0
add0 35808
law 35814
= 35658 14650
= 35657 1
* 2091 24698
* 2054 24933
= 35819 1
+ 2091 35666
spec 24703 35666 24704
+ 8124 13683
+ 8250 3167
= 35824 1
+ 2091 13683
+ 2054 3167
= 35827 24702
refl 35826
law 35829
subst 35828 13683 35666 35736 35830
+ 1 3167
= 35824 35832
refl 35823
law 35834
subst 35833 8124 2091 24717 35835
subst 35825 35826 35821 35831 35836
spec 24724 1748 24730
subst 35820 35823 35821 35837 35838
subst 35820 35821 35808 35822 35839
= 35657 4472
refl 4566
law 35842
subst 35841 2420 24698 24980 35843
subst 35817 35818 35808 35840 35844
refl 4567
law 35846
subst 35816 4566 35808 35845 35847
subst 35659 35813 35808 35815 35848
subst 35659 35808 35660 35812 35849
subst 35659 35660 35656 35807 35850
= 7 4558
imp 35852 89
all 35853
imp 35854 89
imp 35855 23904
+ 4558 1
= 35857 5
imp 35858 89
all 35859
imp 35860 89
+ 33887 127
= 35862 142
* 16785 17179
+ 35864 0
= 184 35865
imp 35866 89
all 35867
imp 35868 89
imp 35869 1768
all 35870
all 35871
* 3767 3890
+ 35873 0
s 35874
* 35875 5
s 35876
= 592 35877
imp 35878 89
all 35879
imp 35880 89
* 1 35877
+ 35882 142
= 17 35883
imp 35884 89
all 35885
imp 35886 89
imp 35887 89
imp 35881 35888
imp 35889 89
imp 35890 89
imp 35872 35891
imp 35892 89
imp 35893 89
imp 1493 35894
imp 35895 89
imp 35896 89
all 35897
imp 35898 89
imp 35899 89
all 35900
imp 35901 89
imp 35902 23993
imp 35903 89
imp 35904 89
imp 2193 35905
imp 35906 89
imp 35907 89
imp 35863 35908
imp 35909 89
imp 35910 89
all 35911
imp 35912 89
imp 35913 89
all 35914
imp 35915 89
imp 35916 89
all 35917
imp 35918 89
imp 35919 89
all 35920
imp 35921 89
imp 35861 35922
imp 35923 89
imp 35856 35924
imp 35925 89
= 4000 1
+ 4278 2091
+ 3743 2054
= 35929 1
+ 4278 1606
+ 3743 1808
= 35932 1
+ 542 10055
+ 51 35934
= 1 34396
= 34396 1
+ 35934 51
+ 549 10329
+ 35939 51
= 35940 1
+ 542 24859
spec 35679 10055 35685
+ 542 24872
+ 549 24874
= 35945 7209
refl 35944
law 35947
subst 35946 24872 24859 24881 35948
+ 35939 1
+ 549 24877
= 35950 35951
spec 35706 10055 35707
spec 35952 51 35953
subst 35941 35944 35942 35949 35954
subst 35941 35942 35935 35943 35955
s 35934
= 1 35940
+ 35934 0
s 35959
+ 35939 0
s 35961
= 35962 208
add0 35934
law 35964
refl 35960
law 35966
subst 35963 35959 35934 35965 35967
addS 35934 0
law 35969
subst 35941 35960 35957 35968 35970
refl 35938
law 35972
subst 35958 35938 35957 35971 35973
= 34396 208
= 33963 1
+ 10055 542
spec 24879 542 24880
= 33963 35734
refl 4279
law 35980
subst 35979 4278 10055 24921 35981
subst 35976 35977 35934 35978 35982
refl 4280
law 35984
subst 35975 4279 35934 35983 35985
subst 35937 35957 35938 35974 35986
subst 35937 35938 35935 35956 35987
subst 35936 4280 35935 35988 35985
+ 10055 24618
+ 10329 28435
= 35991 1
+ 51 35977
+ 10329 549
+ 51 35994
= 35995 246
refl 35993
law 35997
subst 35996 35977 35934 35978 35998
spec 24945 542 24953
subst 35992 35993 35935 35999 36000
+ 10055 1606
+ 10329 1808
= 36003 24877
refl 36002
law 36005
subst 36004 1606 24618 35790 36006
= 35932 35794
refl 35931
law 36009
subst 36008 4278 10055 24921 36010
subst 35933 36002 35990 36007 36011
subst 35933 35990 35935 36001 36012
subst 35933 35935 4280 35989 36013
+ 3743 1
= 35929 36015
refl 35928
law 36017
subst 36016 2091 1606 6562 36018
subst 35930 35931 4280 36014 36019
+ 10055 2091
= 1 35929
= 35929 24687
subst 36023 4278 10055 24921 36018
subst 36022 35928 36021 36024 36018
+ 36021 0
add0 36021
law 36027
= 4000 14650
= 3999 1
* 2091 24933
+ 51 2091
* 2054 36032
= 36033 1
+ 2091 10055
spec 24703 10055 24704
+ 8124 4278
+ 8250 3743
= 36038 1
+ 2091 4278
+ 2054 3743
= 36041 24702
refl 36040
law 36043
subst 36042 4278 10055 24921 36044
+ 1 3743
= 36038 36046
refl 36037
law 36048
subst 36047 8124 2091 24717 36049
subst 36039 36040 36035 36045 36050
spec 24724 1970 24730
subst 36034 36037 36035 36051 36052
subst 36034 36035 36021 36036 36053
= 3999 4472
= 2092 1
+ 1 2091
= 24865 36057
spec 15 1970 6562
spec 36058 51 36059
+ 2091 51
= 1 36061
= 36061 1
+ 2091 0
s 36064
= 36065 208
add0 1970
law 36067
refl 24967
law 36069
subst 36066 24966 1970 36068 36070
addS 1970 0
law 36072
subst 36063 24967 2385 36071 36073
refl 24963
law 36075
subst 36062 24963 2385 36074 36076
subst 36056 24963 24933 36060 36077
refl 4527
law 36079
subst 36055 2385 24933 36078 36080
subst 36030 36031 36021 36054 36081
refl 4528
law 36083
subst 36029 4527 36021 36082 36084
subst 35927 36026 36021 36028 36085
subst 35927 36021 35928 36025 36086
subst 35927 35928 4280 36020 36087
subst 35926 4528 4280 36088 6562
subst 35655 4567 35656 35851 36089
mp 34655 35621 36090
mp 34583 36091 6562
= 34775 5
imp 36093 89
all 36094
imp 36095 89
imp 36096 6907
= 8 33697
imp 36098 89
all 36099
imp 36100 89
= 1746 33802
imp 1835 17815
imp 36103 89
imp 36104 89
imp 34821 36105
imp 36106 89
imp 36107 89
imp 36102 36108
imp 36109 89
imp 36110 89
all 36111
imp 36112 89
imp 36113 89
all 36114
imp 36115 89
imp 36116 89
all 36117
imp 36118 89
imp 36119 89
all 36120
imp 36121 89
imp 36101 36122
imp 36123 89
imp 36097 36124
imp 36125 89
imp 35855 6907
imp 35902 17815
imp 36128 89
imp 36129 89
imp 2193 36130
imp 36131 89
imp 36132 89
imp 35863 36133
imp 36134 89
imp 36135 89
all 36136
imp 36137 89
imp 36138 89
all 36139
imp 36140 89
imp 36141 89
all 36142
imp 36143 89
imp 36144 89
all 36145
imp 36146 89
imp 35861 36147
imp 36148 89
imp 36127 36149
imp 36150 89
subst 36151 4279 4279 35981 6562
subst 36126 4567 35656 35851 36152
mp 34513 36092 36153
mp 23098 34395 36154
= 4232 1
* 51 720
= 36157 1
= 18 1
+ 1479 55
+ 9391 1479
= 36161 1
+ 163 55
+ 161 1479
+ 161 64
= 36164 36165
imp 21540 2166
imp 2082 2226
imp 36168 89
imp 36169 89
imp 21546 36170
imp 36171 89
imp 36172 89
all 36173
imp 36174 89
imp 36175 89
all 36176
imp 36177 89
imp 36178 89
all 36179
imp 36180 89
imp 36181 89
all 36182
imp 36183 89
imp 21545 36184
imp 36185 89
imp 36167 36186
imp 36187 89
imp 21540 776
imp 2082 20227
imp 36190 89
imp 36191 89
imp 21546 36192
imp 36193 89
imp 36194 89
all 36195
imp 36196 89
imp 36197 89
all 36198
imp 36199 89
imp 36200 89
all 36201
imp 36202 89
imp 36203 89
all 36204
imp 36205 89
imp 21545 36206
imp 36207 89
imp 36189 36208
imp 36209 89
imp 21749 1054
imp 7040 20419
imp 36212 89
imp 36213 89
imp 21755 36214
imp 36215 89
imp 36216 89
all 36217
imp 36218 89
imp 36219 89
all 36220
imp 36221 89
imp 36222 89
all 36223
imp 36224 89
imp 36225 89
all 36226
imp 36227 89
imp 21754 36228
imp 36229 89
imp 36211 36230
imp 36231 89
imp 21776 33047
imp 36232 36233
imp 21887 796
imp 7171 4632
imp 36236 89
imp 36237 89
imp 21893 36238
imp 36239 89
imp 36240 89
all 36241
imp 36242 89
imp 36243 89
all 36244
imp 36245 89
imp 36246 89
all 36247
imp 36248 89
imp 36249 89
all 36250
imp 36251 89
imp 21892 36252
imp 36253 89
imp 36235 36254
imp 36255 89
imp 21914 119
imp 36256 36257
all 36258
= 5428 127
imp 36260 89
all 36261
imp 36262 89
imp 36263 796
= 128 1748
imp 36265 89
all 36266
imp 36267 89
= 2676 2054
imp 5547 2728
imp 36270 89
imp 36271 89
imp 36269 36272
imp 36273 89
imp 36274 89
all 36275
imp 36276 89
imp 36277 89
all 36278
imp 36279 89
imp 36280 89
all 36281
imp 36282 89
imp 36283 89
all 36284
imp 36285 89
imp 36268 36286
imp 36287 89
imp 36264 36288
imp 36289 89
imp 36263 206
imp 5547 2753
imp 36292 89
imp 36293 89
imp 36269 36294
imp 36295 89
imp 36296 89
all 36297
imp 36298 89
imp 36299 89
all 36300
imp 36301 89
imp 36302 89
all 36303
imp 36304 89
imp 36305 89
all 36306
imp 36307 89
imp 36268 36308
imp 36309 89
imp 36291 36310
imp 36311 89
imp 36312 119
imp 36290 36313
all 36314
all 36315
spec 2779 542 6562
spec 36316 0 36317
spec 36259 17 36318
spec 36234 51 36319
mp 36210 36320 6562
spec 2247 542 6562
mp 36188 36321 36322
subst 777 17 51 36323 9434
refl 36163
law 36325
subst 36166 51 17 36324 36326
+ 6336 1479
= 36161 36328
= 2032 549
imp 36330 89
all 36331
imp 36332 89
imp 36333 2166
= 7209 549
imp 36335 89
all 36336
imp 36337 89
= 12029 1748
imp 12054 2223
imp 36340 89
imp 36341 89
imp 2082 36342
imp 36343 89
imp 36344 89
imp 36339 36345
imp 36346 89
imp 36347 89
all 36348
imp 36349 89
imp 36350 89
all 36351
imp 36352 89
imp 36353 89
all 36354
imp 36355 89
imp 36356 89
all 36357
imp 36358 89
imp 36338 36359
imp 36360 89
imp 36334 36361
imp 36362 89
imp 36333 1054
imp 2082 25730
imp 36365 89
imp 36366 89
imp 36339 36367
imp 36368 89
imp 36369 89
all 36370
imp 36371 89
imp 36372 89
all 36373
imp 36374 89
imp 36375 89
all 36376
imp 36377 89
imp 36378 89
all 36379
imp 36380 89
imp 36338 36381
imp 36382 89
imp 36364 36383
imp 36384 89
= 6641 720
imp 36386 89
all 36387
imp 36388 89
imp 36389 2037
= 7673 720
imp 36391 89
all 36392
imp 36393 89
= 12113 1970
imp 12138 2125
imp 36396 89
imp 36397 89
imp 7040 36398
imp 36399 89
imp 36400 89
imp 36395 36401
imp 36402 89
imp 36403 89
all 36404
imp 36405 89
imp 36406 89
all 36407
imp 36408 89
imp 36409 89
all 36410
imp 36411 89
imp 36412 89
all 36413
imp 36414 89
imp 36394 36415
imp 36416 89
imp 36390 36417
imp 36418 89
imp 36389 206
imp 7040 12141
imp 36421 89
imp 36422 89
imp 36395 36423
imp 36424 89
imp 36425 89
all 36426
imp 36427 89
imp 36428 89
all 36429
imp 36430 89
imp 36431 89
all 36432
imp 36433 89
imp 36434 89
all 36435
imp 36436 89
imp 36394 36437
imp 36438 89
imp 36420 36439
imp 36440 89
imp 36441 9495
imp 36419 36442
= 6683 1540
imp 36444 89
all 36445
imp 36446 89
imp 36447 796
= 7745 1540
imp 36449 89
all 36450
imp 36451 89
= 12224 2091
imp 7171 26006
imp 36454 89
imp 36455 89
imp 36453 36456
imp 36457 89
imp 36458 89
all 36459
imp 36460 89
imp 36461 89
all 36462
imp 36463 89
imp 36464 89
all 36465
imp 36466 89
imp 36467 89
all 36468
imp 36469 89
imp 36452 36470
imp 36471 89
imp 36448 36472
imp 36473 89
imp 36447 206
imp 7171 12252
imp 36476 89
imp 36477 89
imp 36453 36478
imp 36479 89
imp 36480 89
all 36481
imp 36482 89
imp 36483 89
all 36484
imp 36485 89
imp 36486 89
all 36487
imp 36488 89
imp 36489 89
all 36490
imp 36491 89
imp 36452 36492
imp 36493 89
imp 36475 36494
imp 36495 89
imp 36496 119
imp 36474 36497
all 36498
spec 36316 542 36317
spec 36499 127 36500
spec 36443 51 36501
mp 36385 36502 6562
spec 2806 542 6562
mp 36363 36503 36504
refl 127
law 36506
subst 6373 127 51 36505 36507
refl 36160
law 36509
subst 36329 51 127 36508 36510
subst 36162 36163 23099 36327 36511
= 1 36161
+ 5 55
+ 17 1479
= 36515 25
refl 36514
law 36517
subst 36516 55 1 13479 36518
+ 1 1479
= 36161 36520
spec 56 5 6562
subst 36521 1479 5 36522 36510
subst 36162 36514 8 36519 36523
subst 36162 8 13 28765 36524
subst 36513 36160 13 36525 36510
subst 36159 13 36160 36526 28765
subst 36159 36160 23099 36512 36527
= 3872 1970
imp 36529 89
all 36530
imp 36531 89
imp 36532 796
= 9109 2091
imp 36534 89
all 36535
imp 36536 89
= 25761 2046
imp 3917 29076
imp 36539 89
imp 36540 89
imp 36538 36541
imp 36542 89
imp 36543 89
all 36544
imp 36545 89
imp 36546 89
all 36547
imp 36548 89
imp 36549 89
all 36550
imp 36551 89
imp 36552 89
all 36553
imp 36554 89
imp 36537 36555
imp 36556 89
imp 36533 36557
imp 36558 89
= 19143 2385
imp 36560 89
all 36561
imp 36562 89
imp 36563 7077
= 4403 2092
imp 36565 89
all 36566
imp 36567 89
= 26443 7144
imp 26468 25442
imp 36570 89
imp 36571 89
imp 19308 36572
imp 36573 89
imp 36574 89
imp 36569 36575
imp 36576 89
imp 36577 89
all 36578
imp 36579 89
imp 36580 89
all 36581
imp 36582 89
imp 36583 89
all 36584
imp 36585 89
imp 36586 89
all 36587
imp 36588 89
imp 36568 36589
imp 36590 89
imp 36564 36591
imp 36592 89
= 25526 2092
imp 36594 89
all 36595
imp 36596 89
imp 36597 9068
= 3872 2055
imp 36599 89
all 36600
imp 36601 89
= 26576 5520
imp 26601 23642
imp 36604 89
imp 36605 89
imp 25571 36606
imp 36607 89
imp 36608 89
imp 36603 36609
imp 36610 89
imp 36611 89
all 36612
imp 36613 89
imp 36614 89
all 36615
imp 36616 89
imp 36617 89
all 36618
imp 36619 89
imp 36620 89
all 36621
imp 36622 89
imp 36602 36623
imp 36624 89
imp 36598 36625
imp 36626 89
= 16916 2091
imp 36628 89
all 36629
imp 36630 89
imp 36631 776
= 24865 2054
imp 36633 89
all 36634
imp 36635 89
= 25902 3759
imp 25927 3202
imp 36638 89
imp 36639 89
imp 16961 36640
imp 36641 89
imp 36642 89
imp 36637 36643
imp 36644 89
imp 36645 89
all 36646
imp 36647 89
imp 36648 89
all 36649
imp 36650 89
imp 36651 89
all 36652
imp 36653 89
imp 36654 89
all 36655
imp 36656 89
imp 36636 36657
imp 36658 89
imp 36632 36659
imp 36660 89
= 16916 2092
imp 36662 89
all 36663
imp 36664 89
imp 36665 206
= 3872 2054
imp 36667 89
all 36668
imp 36669 89
= 26576 3759
imp 16961 26604
imp 36672 89
imp 36673 89
imp 36671 36674
imp 36675 89
imp 36676 89
all 36677
imp 36678 89
imp 36679 89
all 36680
imp 36681 89
imp 36682 89
all 36683
imp 36684 89
imp 36685 89
all 36686
imp 36687 89
imp 36670 36688
imp 36689 89
imp 36666 36690
imp 36691 89
= 720 25
imp 36692 36693
imp 36661 36694
imp 36627 36695
= 25618 2055
imp 36697 89
all 36698
imp 36699 89
imp 36700 23675
= 16916 3989
imp 36702 89
all 36703
imp 36704 89
= 26745 4421
imp 26770 23765
imp 36707 89
imp 36708 89
imp 25663 36709
imp 36710 89
imp 36711 89
imp 36706 36712
imp 36713 89
imp 36714 89
all 36715
imp 36716 89
imp 36717 89
all 36718
imp 36719 89
imp 36720 89
all 36721
imp 36722 89
imp 36723 89
all 36724
imp 36725 89
imp 36705 36726
imp 36727 89
imp 36701 36728
imp 36729 89
= 17161 2054
imp 36731 89
all 36732
imp 36733 89
imp 36734 796
= 24702 2083
imp 36736 89
all 36737
imp 36738 89
= 26037 4309
imp 26062 2453
imp 36741 89
imp 36742 89
imp 17206 36743
imp 36744 89
imp 36745 89
imp 36740 36746
imp 36747 89
imp 36748 89
all 36749
imp 36750 89
imp 36751 89
all 36752
imp 36753 89
imp 36754 89
all 36755
imp 36756 89
imp 36757 89
all 36758
imp 36759 89
imp 36739 36760
imp 36761 89
imp 36735 36762
imp 36763 89
= 17161 2055
imp 36765 89
all 36766
imp 36767 89
imp 36768 206
= 16916 2083
imp 36770 89
all 36771
imp 36772 89
= 26745 4309
imp 17206 26773
imp 36775 89
imp 36776 89
imp 36774 36777
imp 36778 89
imp 36779 89
all 36780
imp 36781 89
imp 36782 89
all 36783
imp 36784 89
imp 36785 89
all 36786
imp 36787 89
imp 36788 89
all 36789
imp 36790 89
imp 36773 36791
imp 36792 89
imp 36769 36793
imp 36794 89
= 1540 8
imp 36795 36796
imp 36764 36797
imp 36730 36798
all 36799
+ 17857 1
= 36801 3989
imp 36802 89
all 36803
imp 36804 89
imp 36805 776
= 17161 7144
imp 36807 89
all 36808
imp 36809 89
= 26883 3890
= 184 18600
imp 36812 89
all 36813
imp 36814 89
imp 36815 1768
all 36816
all 36817
s 17642
* 36819 5
s 36820
= 1772 36821
imp 36822 89
all 36823
imp 36824 89
* 1 36821
+ 36826 394
= 17 36827
imp 36828 89
all 36829
imp 36830 89
imp 36831 89
imp 36825 36832
imp 36833 89
imp 36834 89
imp 36818 36835
imp 36836 89
imp 36837 89
imp 1493 36838
imp 36839 89
imp 36840 89
all 36841
imp 36842 89
imp 36843 89
all 36844
imp 36845 89
imp 26908 3202
imp 36847 89
imp 36848 89
imp 36846 36849
imp 36850 89
imp 36851 89
imp 36811 36852
imp 36853 89
imp 36854 89
all 36855
imp 36856 89
imp 36857 89
all 36858
imp 36859 89
imp 36860 89
all 36861
imp 36862 89
imp 36863 89
all 36864
imp 36865 89
imp 36810 36866
imp 36867 89
imp 36806 36868
imp 36869 89
= 17624 2083
imp 36871 89
all 36872
imp 36873 89
imp 36874 796
= 26175 2046
imp 36876 89
all 36877
imp 36878 89
= 26180 3778
imp 26205 2453
imp 36881 89
imp 36882 89
imp 17669 36883
imp 36884 89
imp 36885 89
imp 36880 36886
imp 36887 89
imp 36888 89
all 36889
imp 36890 89
imp 36891 89
all 36892
imp 36893 89
imp 36894 89
all 36895
imp 36896 89
imp 36897 89
all 36898
imp 36899 89
imp 36879 36900
imp 36901 89
imp 36875 36902
imp 36903 89
= 17624 3989
imp 36905 89
all 36906
imp 36907 89
imp 36908 206
= 17161 2046
imp 36910 89
all 36911
imp 36912 89
= 26883 3778
imp 17669 26911
imp 36915 89
imp 36916 89
imp 36914 36917
imp 36918 89
imp 36919 89
all 36920
imp 36921 89
imp 36922 89
all 36923
imp 36924 89
imp 36925 89
all 36926
imp 36927 89
imp 36928 89
all 36929
imp 36930 89
imp 36913 36931
imp 36932 89
imp 36909 36933
imp 36934 89
imp 36935 3414
imp 36904 36936
imp 36870 36937
all 36938
all 36939
+ 18337 1
= 36941 591
imp 36942 89
all 36943
imp 36944 89
imp 36945 776
= 592 5520
imp 36947 89
all 36948
imp 36949 89
= 2487 16934
= 184 19073
imp 36952 89
all 36953
imp 36954 89
imp 36955 1768
all 36956
all 36957
s 18130
* 36959 5
s 36960
= 1772 36961
imp 36962 89
all 36963
imp 36964 89
* 1 36961
+ 36966 394
= 17 36967
imp 36968 89
all 36969
imp 36970 89
imp 36971 89
imp 36965 36972
imp 36973 89
imp 36974 89
imp 36958 36975
imp 36976 89
imp 36977 89
imp 1493 36978
imp 36979 89
imp 36980 89
all 36981
imp 36982 89
imp 36983 89
all 36984
imp 36985 89
imp 36986 3392
imp 36987 89
imp 36988 89
imp 36951 36989
imp 36990 89
imp 36991 89
all 36992
imp 36993 89
imp 36994 89
all 36995
imp 36996 89
imp 36997 89
all 36998
imp 36999 89
imp 37000 89
all 37001
imp 37002 89
imp 36950 37003
imp 37004 89
imp 36946 37005
imp 37006 89
= 18112 591
imp 37008 89
all 37009
imp 37010 89
imp 37011 206
= 2487 3777
imp 18157 2530
imp 37014 89
imp 37015 89
imp 37013 37016
imp 37017 89
imp 37018 89
all 37019
imp 37020 89
imp 37021 89
all 37022
imp 37023 89
imp 37024 89
all 37025
imp 37026 89
imp 37027 89
all 37028
imp 37029 89
imp 17473 37030
imp 37031 89
imp 37012 37032
imp 37033 89
imp 37034 3414
imp 18581 37035
imp 37007 37036
all 37037
all 37038
all 37039
spec 3421 1970 6562
spec 37040 1748 37041
spec 36940 549 37042
spec 36800 5 37043
spec 36696 1 37044
mp 36593 37045 6562
mp 36559 37046 6562
mp 34162 37047 6562
subst 25523 8 23099 36528 37048
spec 56 549 6562
subst 36158 549 23099 37049 37050
= 4232 11994
imp 4623 9068
imp 3317 25479
imp 37054 89
imp 37055 89
imp 4629 37056
imp 37057 89
imp 37058 89
all 37059
imp 37060 89
imp 37061 89
all 37062
imp 37063 89
imp 37064 89
all 37065
imp 37066 89
imp 37067 89
all 37068
imp 37069 89
imp 4628 37070
imp 37071 89
imp 37053 37072
imp 37073 89
imp 4623 23675
imp 2217 23765
imp 37076 89
imp 37077 89
imp 3317 37078
imp 37079 89
imp 37080 89
imp 4629 37081
imp 37082 89
imp 37083 89
all 37084
imp 37085 89
imp 37086 89
all 37087
imp 37088 89
imp 37089 89
all 37090
imp 37091 89
imp 37092 89
all 37093
imp 37094 89
imp 4628 37095
imp 37096 89
imp 37075 37097
imp 37098 89
imp 4623 206
imp 3317 4861
imp 37101 89
imp 37102 89
imp 4629 37103
imp 37104 89
imp 37105 89
all 37106
imp 37107 89
imp 37108 89
all 37109
imp 37110 89
imp 37111 89
all 37112
imp 37113 89
imp 37114 89
all 37115
imp 37116 89
imp 4628 37117
imp 37118 89
imp 37100 37119
imp 37120 89
= 1540 1
imp 37121 37122
imp 37099 37123
imp 37121 119
imp 4653 37125
all 37126
imp 523 796
= 128 0
imp 37129 89
all 37130
imp 37131 89
= 2676 0
imp 3317 2728
imp 37134 89
imp 37135 89
imp 37133 37136
imp 37137 89
imp 37138 89
all 37139
imp 37140 89
imp 37141 89
all 37142
imp 37143 89
imp 37144 89
all 37145
imp 37146 89
imp 37147 89
all 37148
imp 37149 89
imp 37132 37150
imp 37151 89
imp 37128 37152
imp 37153 89
imp 523 206
imp 3317 2753
imp 37156 89
imp 37157 89
imp 37133 37158
imp 37159 89
imp 37160 89
all 37161
imp 37162 89
imp 37163 89
all 37164
imp 37165 89
imp 37166 89
all 37167
imp 37168 89
imp 37169 89
all 37170
imp 37171 89
imp 37132 37172
imp 37173 89
imp 37155 37174
imp 37175 89
imp 37176 119
imp 37154 37177
all 37178
all 37179
spec 2779 0 6562
spec 37180 0 37181
spec 37127 720 37182
spec 37124 51 37183
mp 37074 37184 6562
mp 13501 37185 14750
refl 4900
law 37187
subst 37052 720 51 37186 37188
subst 36156 25057 23099 37051 37189
mp 23100 36155 37190
= 2032 2054
imp 37192 89
all 37193
imp 37194 89
= 6641 2083
imp 37196 89
all 37197
imp 37198 89
imp 36631 206
imp 16961 25930
imp 37201 89
imp 37202 89
imp 36637 37203
imp 37204 89
imp 37205 89
all 37206
imp 37207 89
imp 37208 89
all 37209
imp 37210 89
imp 37211 89
all 37212
imp 37213 89
imp 37214 89
all 37215
imp 37216 89
imp 36636 37217
imp 37218 89
imp 37200 37219
imp 37220 89
+ 34233 16985
= 34186 37222
imp 37223 89
all 37224
imp 37225 89
imp 37226 89
all 37227
imp 37228 89
imp 37221 37229
imp 36419 37230
imp 34879 37231
imp 37199 37232
imp 37199 37233
= 6683 2046
imp 37235 89
all 37236
imp 37237 89
imp 35046 7077
imp 35122 25442
imp 37240 89
imp 37241 89
imp 35088 37242
imp 37243 89
imp 37244 89
imp 35054 37245
imp 37246 89
imp 37247 89
all 37248
imp 37249 89
imp 37250 89
all 37251
imp 37252 89
imp 37253 89
all 37254
imp 37255 89
imp 37256 89
all 37257
imp 37258 89
imp 35052 37259
imp 37260 89
imp 37239 37261
imp 37262 89
imp 36734 206
imp 17206 26065
imp 37265 89
imp 37266 89
imp 36740 37267
imp 37268 89
imp 37269 89
all 37270
imp 37271 89
imp 37272 89
all 37273
imp 37274 89
imp 37275 89
all 37276
imp 37277 89
imp 37278 89
all 37279
imp 37280 89
imp 36739 37281
imp 37282 89
imp 37264 37283
imp 37284 89
= 34210 17231
imp 37286 89
all 37287
imp 37288 89
imp 37289 89
all 37290
imp 37291 89
imp 37285 37292
imp 36474 37293
imp 37263 37294
imp 37238 37295
imp 37238 37296
all 37297
= 5428 3759
imp 37299 89
all 37300
imp 37301 89
imp 35303 776
imp 35379 3202
imp 37304 89
imp 37305 89
imp 35345 37306
imp 37307 89
imp 37308 89
imp 35311 37309
imp 37310 89
imp 37311 89
all 37312
imp 37313 89
imp 37314 89
all 37315
imp 37316 89
imp 37317 89
all 37318
imp 37319 89
imp 37320 89
all 37321
imp 37322 89
imp 35309 37323
imp 37324 89
imp 37303 37325
imp 37326 89
= 5428 1748
imp 37328 89
all 37329
imp 37330 89
imp 37331 796
= 7809 1748
imp 37333 89
all 37334
imp 37335 89
= 12417 2054
imp 5547 28987
imp 37338 89
imp 37339 89
imp 37337 37340
imp 37341 89
imp 37342 89
all 37343
imp 37344 89
imp 37345 89
all 37346
imp 37347 89
imp 37348 89
all 37349
imp 37350 89
imp 37351 89
all 37352
imp 37353 89
imp 37336 37354
imp 37355 89
imp 37332 37356
imp 37357 89
imp 36874 206
imp 17669 26208
imp 37360 89
imp 37361 89
imp 36880 37362
imp 37363 89
imp 37364 89
all 37365
imp 37366 89
imp 37367 89
all 37368
imp 37369 89
imp 37370 89
all 37371
imp 37372 89
imp 37373 89
all 37374
imp 37375 89
imp 36879 37376
imp 37377 89
imp 37359 37378
imp 37379 89
imp 37380 17701
imp 37358 37381
imp 37327 37382
imp 37302 37383
imp 37302 37384
all 37385
all 37386
= 4403 4309
imp 37388 89
all 37389
imp 37390 89
+ 14061 142
= 35513 37392
imp 37393 89
all 37394
imp 37395 89
imp 37396 776
+ 37392 1
= 37398 33802
imp 37399 89
all 37400
imp 37401 89
+ 31042 549
+ 37403 127
= 37404 4301
* 17980 17030
+ 37406 2091
= 184 37407
imp 37408 89
all 37409
imp 37410 89
imp 37411 1768
all 37412
all 37413
+ 34974 1748
s 37415
* 37416 5
s 37417
= 592 37418
imp 37419 89
all 37420
imp 37421 89
* 1 37418
+ 37423 142
= 17 37424
imp 37425 89
all 37426
imp 37427 89
imp 37428 89
imp 37422 37429
imp 37430 89
imp 37431 89
imp 37414 37432
imp 37433 89
imp 37434 89
imp 1493 37435
imp 37436 89
imp 37437 89
all 37438
imp 37439 89
imp 37440 89
all 37441
imp 37442 89
imp 37443 3202
imp 37444 89
imp 37445 89
imp 35557 37446
imp 37447 89
imp 37448 89
imp 37405 37449
imp 37450 89
imp 37451 89
all 37452
imp 37453 89
imp 37454 89
all 37455
imp 37456 89
imp 37457 89
all 37458
imp 37459 89
imp 37460 89
all 37461
imp 37462 89
imp 37402 37463
imp 37464 89
imp 37397 37465
imp 37466 89
= 18112 2046
imp 37468 89
all 37469
imp 37470 89
imp 37471 206
+ 2046 1
= 37473 3759
imp 37474 89
all 37475
imp 37476 89
+ 3778 127
= 37478 3777
= 592 17644
imp 37480 89
all 37481
imp 37482 89
+ 17649 142
= 17 37484
imp 37485 89
all 37486
imp 37487 89
imp 37488 89
imp 37483 37489
imp 37490 89
imp 37491 89
imp 17641 37492
imp 37493 89
imp 37494 89
imp 1493 37495
imp 37496 89
imp 37497 89
all 37498
imp 37499 89
imp 37500 89
all 37501
imp 37502 89
imp 37503 2527
imp 37504 89
imp 37505 89
imp 18157 37506
imp 37507 89
imp 37508 89
imp 37479 37509
imp 37510 89
imp 37511 89
all 37512
imp 37513 89
imp 37514 89
all 37515
imp 37516 89
imp 37517 89
all 37518
imp 37519 89
imp 37520 89
all 37521
imp 37522 89
imp 37477 37523
imp 37524 89
imp 37472 37525
imp 37526 89
imp 37527 18189
imp 5250 37528
imp 37467 37529
imp 17961 37530
imp 37391 37531
all 37532
all 37533
all 37534
= 3872 3778
imp 37536 89
all 37537
imp 37538 89
+ 4312 1
= 37540 18435
imp 37541 89
all 37542
imp 37543 89
imp 37544 776
= 18441 4311
imp 37546 89
all 37547
imp 37548 89
= 18448 34413
+ 18451 3767
= 184 37551
imp 37552 89
all 37553
imp 37554 89
imp 37555 1768
all 37556
all 37557
* 35201 5
s 37559
= 1772 37560
imp 37561 89
all 37562
imp 37563 89
* 1 37560
+ 37565 394
= 17 37566
imp 37567 89
all 37568
imp 37569 89
imp 37570 89
imp 37564 37571
imp 37572 89
imp 37573 89
imp 37558 37574
imp 37575 89
imp 37576 89
imp 1493 37577
imp 37578 89
imp 37579 89
all 37580
imp 37581 89
imp 37582 89
all 37583
imp 37584 89
imp 37585 18529
imp 37586 89
imp 37587 89
imp 37550 37588
imp 37589 89
imp 37590 89
all 37591
imp 37592 89
imp 37593 89
all 37594
imp 37595 89
imp 37596 89
all 37597
imp 37598 89
imp 37599 89
all 37600
imp 37601 89
imp 37549 37602
imp 37603 89
imp 37545 37604
imp 37605 89
imp 16915 18660
imp 37606 37607
imp 18432 37608
imp 37539 37609
all 37610
all 37611
all 37612
all 37613
spec 31229 542 6562
spec 37614 1748 37615
spec 37535 542 37616
spec 37387 394 37617
spec 37298 127 37618
spec 37234 5 37619
subst 11489 2091 1606 6562 26268
spec 107 1606 6562
subst 22477 1606 2091 37621 37622
mp 37195 37620 37623
mp 37195 37624 37623
mp 34583 37625 6562
mp 36385 37626 6562
mp 36559 37627 6562
mp 34183 37191 37628
= 34397 35658
imp 37630 89
all 37631
imp 37632 89
imp 37633 2037
+ 35658 1
= 37635 33963
imp 37636 89
all 37637
imp 37638 89
+ 16067 127
= 37640 33689
* 3766 16934
+ 37642 0
= 184 37643
imp 37644 89
all 37645
imp 37646 89
imp 37647 1768
all 37648
all 37649
* 3777 4421
+ 37651 0
s 37652
* 37653 5
s 37654
= 592 37655
imp 37656 89
all 37657
imp 37658 89
* 1 37655
+ 37660 142
= 17 37661
imp 37662 89
all 37663
imp 37664 89
imp 37665 89
imp 37659 37666
imp 37667 89
imp 37668 89
imp 37650 37669
imp 37670 89
imp 37671 89
imp 1493 37672
imp 37673 89
imp 37674 89
all 37675
imp 37676 89
imp 37677 89
all 37678
imp 37679 89
imp 37680 2125
imp 37681 89
imp 37682 89
imp 34449 37683
imp 37684 89
imp 37685 89
imp 37641 37686
imp 37687 89
imp 37688 89
all 37689
imp 37690 89
imp 37691 89
all 37692
imp 37693 89
imp 37694 89
all 37695
imp 37696 89
imp 37697 89
all 37698
imp 37699 89
imp 37639 37700
imp 37701 89
imp 37634 37702
imp 37703 89
= 34775 4558
imp 37705 89
all 37706
imp 37707 89
imp 37708 6907
= 35857 33697
imp 37710 89
all 37711
imp 37712 89
= 35862 33802
imp 34821 36130
imp 37715 89
imp 37716 89
imp 37714 37717
imp 37718 89
imp 37719 89
all 37720
imp 37721 89
imp 37722 89
all 37723
imp 37724 89
imp 37725 89
all 37726
imp 37727 89
imp 37728 89
all 37729
imp 37730 89
imp 37713 37731
imp 37732 89
imp 37709 37733
imp 37734 89
imp 36692 25818
imp 36232 37736
imp 37735 37737
imp 21031 37738
imp 37199 37739
= 35042 33896
imp 37741 89
all 37742
imp 37743 89
imp 37744 6946
+ 33896 1
= 37746 4298
imp 37747 89
all 37748
imp 37749 89
* 3778 5520
+ 37751 0
+ 37752 127
= 37753 4311
* 17030 17642
+ 37755 0
= 184 37756
imp 37757 89
all 37758
imp 37759 89
imp 37760 1768
all 37761
all 37762
s 37643
* 37764 5
s 37765
= 592 37766
imp 37767 89
all 37768
imp 37769 89
* 1 37766
+ 37771 142
= 17 37772
imp 37773 89
all 37774
imp 37775 89
imp 37776 89
imp 37770 37777
imp 37778 89
imp 37779 89
imp 37763 37780
imp 37781 89
imp 37782 89
imp 1493 37783
imp 37784 89
imp 37785 89
all 37786
imp 37787 89
imp 37788 89
all 37789
imp 37790 89
imp 37791 25834
imp 37792 89
imp 37793 89
imp 35088 37794
imp 37795 89
imp 37796 89
imp 37754 37797
imp 37798 89
imp 37799 89
all 37800
imp 37801 89
imp 37802 89
all 37803
imp 37804 89
imp 37805 89
all 37806
imp 37807 89
imp 37808 89
all 37809
imp 37810 89
imp 37750 37811
imp 37812 89
imp 37745 37813
imp 37814 89
imp 36795 25958
imp 36256 37816
imp 37815 37817
imp 21299 37818
imp 37238 37819
all 37820
= 35299 16067
imp 37822 89
all 37823
imp 37824 89
imp 37825 776
+ 16067 1
= 37827 33689
imp 37828 89
all 37829
imp 37830 89
+ 37652 127
= 37832 34421
* 17492 18130
+ 37834 0
= 184 37835
imp 37836 89
all 37837
imp 37838 89
imp 37839 1768
all 37840
all 37841
s 35865
* 37843 5
s 37844
= 592 37845
imp 37846 89
all 37847
imp 37848 89
* 1 37845
+ 37850 142
= 17 37851
imp 37852 89
all 37853
imp 37854 89
imp 37855 89
imp 37849 37856
imp 37857 89
imp 37858 89
imp 37842 37859
imp 37860 89
imp 37861 89
imp 1493 37862
imp 37863 89
imp 37864 89
all 37865
imp 37866 89
imp 37867 89
all 37868
imp 37869 89
imp 37870 3202
imp 37871 89
imp 37872 89
imp 35345 37873
imp 37874 89
imp 37875 89
imp 37833 37876
imp 37877 89
imp 37878 89
all 37879
imp 37880 89
imp 37881 89
all 37882
imp 37883 89
imp 37884 89
all 37885
imp 37886 89
imp 37887 89
all 37888
imp 37889 89
imp 37831 37890
imp 37891 89
imp 37826 37892
imp 37893 89
imp 21994 796
imp 5547 4632
imp 37896 89
imp 37897 89
imp 22000 37898
imp 37899 89
imp 37900 89
all 37901
imp 37902 89
imp 37903 89
all 37904
imp 37905 89
imp 37906 89
all 37907
imp 37908 89
imp 37909 89
all 37910
imp 37911 89
imp 21999 37912
imp 37913 89
imp 37895 37914
imp 37915 89
imp 36935 17701
imp 37916 37917
imp 37894 37918
imp 26635 37919
imp 37302 37920
all 37921
all 37922
+ 33886 142
= 35513 37924
imp 37925 89
all 37926
imp 37927 89
imp 37928 776
+ 37924 1
= 37930 33802
imp 37931 89
all 37932
imp 37933 89
+ 35873 549
+ 37935 127
= 37936 4301
* 17980 18600
+ 37938 2091
= 184 37939
imp 37940 89
all 37941
imp 37942 89
imp 37943 1768
all 37944
all 37945
+ 37755 1748
s 37947
* 37948 5
s 37949
= 592 37950
imp 37951 89
all 37952
imp 37953 89
* 1 37950
+ 37955 142
= 17 37956
imp 37957 89
all 37958
imp 37959 89
imp 37960 89
imp 37954 37961
imp 37962 89
imp 37963 89
imp 37946 37964
imp 37965 89
imp 37966 89
imp 1493 37967
imp 37968 89
imp 37969 89
all 37970
imp 37971 89
imp 37972 89
all 37973
imp 37974 89
imp 37975 3202
imp 37976 89
imp 37977 89
imp 35557 37978
imp 37979 89
imp 37980 89
imp 37937 37981
imp 37982 89
imp 37983 89
all 37984
imp 37985 89
imp 37986 89
all 37987
imp 37988 89
imp 37989 89
all 37990
imp 37991 89
imp 37992 89
all 37993
imp 37994 89
imp 37934 37995
imp 37996 89
imp 37929 37997
imp 37998 89
= 18112 7144
imp 38000 89
all 38001
imp 38002 89
imp 38003 206
= 17624 3759
imp 38005 89
all 38006
imp 38007 89
+ 3890 127
= 38009 3777
= 592 36821
imp 38011 89
all 38012
imp 38013 89
+ 36826 142
= 17 38015
imp 38016 89
all 38017
imp 38018 89
imp 38019 89
imp 38014 38020
imp 38021 89
imp 38022 89
imp 36818 38023
imp 38024 89
imp 38025 89
imp 1493 38026
imp 38027 89
imp 38028 89
all 38029
imp 38030 89
imp 38031 89
all 38032
imp 38033 89
imp 38034 2527
imp 38035 89
imp 38036 89
imp 18157 38037
imp 38038 89
imp 38039 89
imp 38010 38040
imp 38041 89
imp 38042 89
all 38043
imp 38044 89
imp 38045 89
all 38046
imp 38047 89
imp 38048 89
all 38049
imp 38050 89
imp 38051 89
all 38052
imp 38053 89
imp 38008 38054
imp 38055 89
imp 38004 38056
imp 38057 89
imp 38058 18189
imp 5250 38059
imp 37999 38060
imp 17961 38061
imp 37391 38062
all 38063
all 38064
all 38065
spec 37614 2420 37615
spec 38066 0 38067
spec 37923 142 38068
spec 37821 17 38069
spec 37740 1 38070
mp 37195 38071 37623
mp 20776 38072 6562
mp 37704 38073 6562
mp 36210 38074 6562
mp 34162 38075 6562
mp 23094 37629 38076
mp 34174 6562 38077
intro 38078
gen 38079
mp 34164 34165 38080
intro 38081
dne 38082
mp 34135 6562 38083
intro 38084
gen 38085
mp 34094 34126 38086
intro 38087
dne 38088
mp 34092 6562 38089
intro 38090
gen 38091
mp 34082 34083 38092
intro 38093
dne 38094
mp 34080 6562 38095
intro 38096
gen 38097
mp 34066 34071 38098
intro 38099
dne 38100
mp 34037 6562 38101
intro 38102
gen 38103
mp 33950 34028 38104
intro 38105
dne 38106
mp 33873 6562 38107
intro 38108
gen 38109
mp 33788 33864 38110
intro 38111
dne 38112
mp 33670 6562 38113
intro 38114
gen 38115
mp 33648 33662 38116
intro 38117
dne 38118
intro 38119
intro 38120
intro 38121
intro 38122
intro 38123
intro 38124
intro 38125
gen 38126
gen 38127
gen 38128
gen 38129
gen 38130
gen 38131
mp 4699 33645 38132
intro 38133
+ 1970 8711
= 38135 8714
imp 38136 89
all 38137
imp 38138 89
imp 38139 89
all 38140
imp 38141 89
= 1 4900
subst 38143 4207 4208 6562 25719
+ 17 8711
+ 4700 1001
+ 38146 8713
= 38145 38147
imp 38148 89
all 38149
imp 38150 89
imp 38151 89
all 38152
imp 38153 89
refl 720
law 38155
subst 8893 720 2595 6562 38156
= 22974 27114
imp 38158 89
all 38159
imp 38160 89
imp 38161 89
all 38162
imp 38163 89
+ 23203 8711
+ 4700 17
+ 38166 8713
= 38165 38167
imp 38168 89
all 38169
imp 38170 89
imp 38171 89
all 38172
imp 38173 89
imp 10697 38174
imp 38164 38175
= 23021 27185
imp 38177 89
all 38178
imp 38179 89
imp 38180 89
all 38181
imp 38182 89
+ 2044 4470
+ 4207 17
+ 38185 4472
= 38184 38186
imp 38187 89
all 38188
imp 38189 89
imp 38190 89
all 38191
imp 38192 89
imp 8880 38193
imp 38183 38194
all 38195
+ 142 3941
= 23068 38197
imp 38198 89
all 38199
imp 38200 89
imp 38201 89
all 38202
imp 38203 89
+ 12029 3939
+ 148 3941
= 38205 38206
imp 38207 89
all 38208
imp 38209 89
imp 38210 89
all 38211
imp 38212 89
imp 8938 38213
imp 38204 38214
all 38215
all 38216
+ 394 16983
+ 142 16985
= 38218 38219
imp 38220 89
all 38221
imp 38222 89
imp 38223 89
all 38224
imp 38225 89
+ 127 16983
+ 17 16985
= 38227 38228
imp 38229 89
all 38230
imp 38231 89
imp 38232 89
all 38233
imp 38234 89
+ 1968 16983
+ 148 16985
= 38236 38237
imp 38238 89
all 38239
imp 38240 89
imp 38241 89
all 38242
imp 38243 89
imp 38235 38244
imp 38226 38245
all 38246
all 38247
all 38248
spec 3488 1540 6562
spec 38249 394 38250
spec 38217 378 38251
spec 38196 142 38252
spec 38176 59 38253
mp 4221 38254 6562
mp 4230 38255 6562
subst 38154 2595 720 38157 38256
subst 38142 4208 4207 38144 38257
intro 38258
intro 38259
intro 38260
intro 38261
gen 38262
gen 38263
gen 38264
gen 38265
gen 38266
gen 38267
gen 38268
gen 38269
gen 38270
gen 38271
mp 4254 38134 38272
intro 38273
+ 4232 17
s 38275
+ 38276 1
= 38277 15134
imp 38278 89
all 38279
imp 38280 89
imp 38281 206
= 15140 38275
imp 38283 89
all 38284
imp 38285 89
+ 4278 394
= 15146 38287
+ 14024 1748
= 184 38289
imp 38290 89
all 38291
imp 38292 89
imp 38293 1768
all 38294
all 38295
+ 4297 720
s 38297
* 38298 5
s 38299
= 1772 38300
imp 38301 89
all 38302
imp 38303 89
* 1 38300
+ 38305 394
= 17 38306
imp 38307 89
all 38308
imp 38309 89
imp 38310 89
imp 38304 38311
imp 38312 89
imp 38313 89
imp 38296 38314
imp 38315 89
imp 38316 89
imp 1493 38317
imp 38318 89
imp 38319 89
all 38320
imp 38321 89
imp 38322 89
all 38323
imp 38324 89
imp 15221 2527
imp 38326 89
imp 38327 89
imp 38325 38328
imp 38329 89
imp 38330 89
imp 38288 38331
imp 38332 89
imp 38333 89
all 38334
imp 38335 89
imp 38336 89
all 38337
imp 38338 89
imp 38339 89
all 38340
imp 38341 89
imp 38342 89
all 38343
imp 38344 89
imp 38286 38345
imp 38346 89
imp 38282 38347
imp 38348 89
imp 38349 89
all 38350
+ 5600 127
s 38352
+ 38353 1
= 38354 17
imp 38355 89
all 38356
imp 38357 89
imp 38358 206
= 25 38352
imp 38360 89
all 38361
imp 38362 89
= 1968 3744
+ 4310 1970
= 184 38365
imp 38366 89
all 38367
imp 38368 89
imp 38369 1768
all 38370
all 38371
s 3764
* 38373 5
s 38374
= 1772 38375
imp 38376 89
all 38377
imp 38378 89
* 1 38375
+ 38380 394
= 17 38381
imp 38382 89
all 38383
imp 38384 89
imp 38385 89
imp 38379 38386
imp 38387 89
imp 38388 89
imp 38372 38389
imp 38390 89
imp 38391 89
imp 1493 38392
imp 38393 89
imp 38394 89
all 38395
imp 38396 89
imp 38397 89
all 38398
imp 38399 89
imp 38400 2644
imp 38401 89
imp 38402 89
imp 38364 38403
imp 38404 89
imp 38405 89
all 38406
imp 38407 89
imp 38408 89
all 38409
imp 38410 89
imp 38411 89
all 38412
imp 38413 89
imp 38414 89
all 38415
imp 38416 89
imp 38363 38417
imp 38418 89
imp 38359 38419
imp 38420 89
imp 38421 89
all 38422
imp 38423 89
+ 4207 1
spec 2946 38425 6562
spec 38424 3102 38426
= 38354 3984
imp 38428 89
all 38429
imp 38430 89
imp 38431 206
+ 3984 1
= 38433 38352
imp 38434 89
all 38435
imp 38436 89
+ 4037 127
= 38438 3744
+ 15377 7144
= 184 38440
imp 38441 89
all 38442
imp 38443 89
imp 38444 1768
all 38445
all 38446
+ 13932 2055
s 38448
* 38449 5
s 38450
= 592 38451
imp 38452 89
all 38453
imp 38454 89
* 1 38451
+ 38456 142
= 17 38457
imp 38458 89
all 38459
imp 38460 89
imp 38461 89
imp 38455 38462
imp 38463 89
imp 38464 89
imp 38447 38465
imp 38466 89
imp 38467 89
imp 1493 38468
imp 38469 89
imp 38470 89
all 38471
imp 38472 89
imp 38473 89
all 38474
imp 38475 89
imp 38476 2527
imp 38477 89
imp 38478 89
imp 38400 38479
imp 38480 89
imp 38481 89
imp 38439 38482
imp 38483 89
imp 38484 89
all 38485
imp 38486 89
imp 38487 89
all 38488
imp 38489 89
imp 38490 89
all 38491
imp 38492 89
imp 38493 89
all 38494
imp 38495 89
imp 38437 38496
imp 38497 89
imp 38432 38498
imp 38499 89
imp 38500 89
all 38501
+ 4919 142
s 38503
+ 38504 1
= 38505 17
imp 38506 89
all 38507
imp 38508 89
imp 38509 206
= 25 38503
imp 38511 89
all 38512
imp 38513 89
+ 4721 549
= 1968 38515
= 184 3780
imp 38517 89
all 38518
imp 38519 89
imp 38520 1768
all 38521
all 38522
s 38289
* 38524 5
s 38525
= 1772 38526
imp 38527 89
all 38528
imp 38529 89
* 1 38526
+ 38531 394
= 17 38532
imp 38533 89
all 38534
imp 38535 89
imp 38536 89
imp 38530 38537
imp 38538 89
imp 38539 89
imp 38523 38540
imp 38541 89
imp 38542 89
imp 1493 38543
imp 38544 89
imp 38545 89
all 38546
imp 38547 89
imp 38548 89
all 38549
imp 38550 89
imp 38551 2644
imp 38552 89
imp 38553 89
imp 38516 38554
imp 38555 89
imp 38556 89
all 38557
imp 38558 89
imp 38559 89
all 38560
imp 38561 89
imp 38562 89
all 38563
imp 38564 89
imp 38565 89
all 38566
imp 38567 89
imp 38514 38568
imp 38569 89
imp 38510 38570
imp 38571 89
imp 38572 89
all 38573
imp 38574 89
+ 5873 593
+ 4900 5
spec 2946 38577 6562
spec 38575 38576 38578
imp 4899 206
= 7673 142
imp 38581 89
all 38582
imp 38583 89
= 12113 549
imp 2701 12141
imp 38586 89
imp 38587 89
imp 38585 38588
imp 38589 89
imp 38590 89
all 38591
imp 38592 89
imp 38593 89
all 38594
imp 38595 89
imp 38596 89
all 38597
imp 38598 89
imp 38599 89
all 38600
imp 38601 89
imp 38584 38602
imp 38603 89
imp 38580 38604
imp 38605 89
imp 38606 89
all 38607
spec 34069 542 34070
= 1772 1978
imp 38610 89
all 38611
imp 38612 89
imp 38613 206
= 28837 720
imp 2412 28924
imp 38616 89
imp 38617 89
imp 38615 38618
imp 38619 89
imp 38620 89
all 38621
imp 38622 89
imp 38623 89
all 38624
imp 38625 89
imp 38626 89
all 38627
imp 38628 89
imp 38629 89
all 38630
imp 38631 89
imp 14292 38632
imp 38633 89
imp 38614 38634
imp 38635 89
imp 38636 89
all 38637
spec 7584 1808 7585
imp 36532 206
imp 3917 25789
imp 38641 89
imp 38642 89
imp 36538 38643
imp 38644 89
imp 38645 89
all 38646
imp 38647 89
imp 38648 89
all 38649
imp 38650 89
imp 38651 89
all 38652
imp 38653 89
imp 38654 89
all 38655
imp 38656 89
imp 36537 38657
imp 38658 89
imp 38640 38659
imp 38660 89
imp 38661 89
all 38662
spec 23065 1540 23066
= 17161 2385
imp 38665 89
all 38666
imp 38667 89
imp 38668 206
= 4403 2083
imp 38670 89
all 38671
imp 38672 89
= 26443 4309
imp 17206 26471
imp 38675 89
imp 38676 89
imp 38674 38677
imp 38678 89
imp 38679 89
all 38680
imp 38681 89
imp 38682 89
all 38683
imp 38684 89
imp 38685 89
all 38686
imp 38687 89
imp 38688 89
all 38689
imp 38690 89
imp 38673 38691
imp 38692 89
imp 38669 38693
imp 38694 89
imp 38695 89
all 38696
= 17624 17
imp 38698 89
all 38699
imp 38700 89
imp 38701 206
= 25 2046
imp 38703 89
all 38704
imp 38705 89
= 1968 3778
imp 17669 2644
imp 38708 89
imp 38709 89
imp 38707 38710
imp 38711 89
imp 38712 89
all 38713
imp 38714 89
imp 38715 89
all 38716
imp 38717 89
imp 38718 89
all 38719
imp 38720 89
imp 38721 89
all 38722
imp 38723 89
imp 38706 38724
imp 38725 89
imp 38702 38726
imp 38727 89
imp 38728 89
all 38729
imp 38730 89
spec 2946 2091 6562
spec 38731 1978 38732
+ 5862 1001
+ 38734 16983
= 38735 23120
imp 38736 89
all 38737
imp 38738 89
imp 38739 89
all 38740
imp 38741 89
+ 38734 16985
= 23119 38743
imp 38744 89
all 38745
imp 38746 89
imp 38747 89
all 38748
imp 38749 89
+ 13621 4212
+ 38751 17230
= 23153 38752
imp 38753 89
all 38754
imp 38755 89
imp 38756 89
all 38757
imp 38758 89
+ 38751 17228
+ 17 17230
= 38760 38761
imp 38762 89
all 38763
imp 38764 89
imp 38765 89
all 38766
imp 38767 89
= 23153 38761
imp 38769 89
all 38770
imp 38771 89
imp 38772 89
all 38773
imp 38774 89
imp 38768 38775
imp 38759 38776
+ 127 17693
= 23188 38778
imp 38779 89
all 38780
imp 38781 89
imp 38782 89
all 38783
imp 38784 89
+ 127 17691
+ 17 17693
= 38786 38787
imp 38788 89
all 38789
imp 38790 89
imp 38791 89
all 38792
imp 38793 89
= 23188 38787
imp 38795 89
all 38796
imp 38797 89
imp 38798 89
all 38799
imp 38800 89
imp 38794 38801
imp 38785 38802
all 38803
+ 163 69
+ 127 18181
= 18180 38806
imp 38807 89
all 38808
imp 38809 89
imp 38810 89
all 38811
imp 38812 89
+ 127 18179
+ 17 18181
= 38814 38815
imp 38816 89
all 38817
imp 38818 89
imp 38819 89
all 38820
imp 38821 89
= 18180 38815
imp 38823 89
all 38824
imp 38825 89
imp 38826 89
all 38827
imp 38828 89
imp 38822 38829
imp 38813 38830
all 38831
all 38832
spec 903 2054 6562
spec 38833 1540 38834
spec 38804 38805 38835
spec 38777 4900 38836
refl 38805
law 38838
+ 17 17228
= 38840 38752
imp 38841 89
all 38842
imp 38843 89
imp 38844 89
all 38845
imp 38846 89
s 38515
+ 38848 1
= 38849 15008
imp 38850 89
all 38851
imp 38852 89
imp 38853 2037
+ 15008 1
= 38855 38515
imp 38856 89
all 38857
imp 38858 89
s 15186
+ 38860 127
= 38861 38289
+ 16786 2046
= 184 38863
imp 38864 89
all 38865
imp 38866 89
imp 38867 1768
all 38868
all 38869
+ 4300 2054
s 38871
* 38872 5
s 38873
= 1772 38874
imp 38875 89
all 38876
imp 38877 89
* 1 38874
+ 38879 394
= 17 38880
imp 38881 89
all 38882
imp 38883 89
imp 38884 89
imp 38878 38885
imp 38886 89
imp 38887 89
imp 38870 38888
imp 38889 89
imp 38890 89
imp 1493 38891
imp 38892 89
imp 38893 89
all 38894
imp 38895 89
imp 38896 89
all 38897
imp 38898 89
+ 34711 3777
s 38900
= 184 38901
imp 38902 89
all 38903
imp 38904 89
imp 38905 1768
all 38906
all 38907
+ 31042 4309
s 38909
s 38910
* 38911 5
s 38912
= 592 38913
imp 38914 89
all 38915
imp 38916 89
* 1 38913
+ 38918 142
= 17 38919
imp 38920 89
all 38921
imp 38922 89
imp 38923 89
imp 38917 38924
imp 38925 89
imp 38926 89
imp 38908 38927
imp 38928 89
imp 38929 89
imp 1493 38930
imp 38931 89
imp 38932 89
all 38933
imp 38934 89
imp 38935 89
all 38936
imp 38937 89
imp 38938 2125
imp 38939 89
imp 38940 89
imp 38899 38941
imp 38942 89
imp 38943 89
imp 38862 38944
imp 38945 89
imp 38946 89
all 38947
imp 38948 89
imp 38949 89
all 38950
imp 38951 89
imp 38952 89
all 38953
imp 38954 89
imp 38955 89
all 38956
imp 38957 89
imp 38859 38958
imp 38959 89
imp 38854 38960
imp 38961 89
= 38849 15007
imp 38963 89
all 38964
imp 38965 89
imp 38966 6907
+ 15007 1
= 38968 38515
imp 38969 89
all 38970
imp 38971 89
+ 15186 127
= 38973 38289
= 184 38900
imp 38975 89
all 38976
imp 38977 89
imp 38978 1768
all 38979
all 38980
* 38910 5
s 38982
= 592 38983
imp 38984 89
all 38985
imp 38986 89
* 1 38983
+ 38988 142
= 17 38989
imp 38990 89
all 38991
imp 38992 89
imp 38993 89
imp 38987 38994
imp 38995 89
imp 38996 89
imp 38981 38997
imp 38998 89
imp 38999 89
imp 1493 39000
imp 39001 89
imp 39002 89
all 39003
imp 39004 89
imp 39005 89
all 39006
imp 39007 89
imp 39008 17815
imp 39009 89
imp 39010 89
imp 38899 39011
imp 39012 89
imp 39013 89
imp 38974 39014
imp 39015 89
imp 39016 89
all 39017
imp 39018 89
imp 39019 89
all 39020
imp 39021 89
imp 39022 89
all 39023
imp 39024 89
imp 39025 89
all 39026
imp 39027 89
imp 38972 39028
imp 39029 89
imp 38967 39030
imp 39031 89
s 38848
+ 39033 1
= 39034 15008
imp 39035 89
all 39036
imp 39037 89
imp 39038 23675
= 38855 38848
imp 39040 89
all 39041
imp 39042 89
= 38861 38524
s 38863
= 184 39045
imp 39046 89
all 39047
imp 39048 89
imp 39049 1768
all 39050
all 39051
s 38872
* 39053 5
s 39054
= 1772 39055
imp 39056 89
all 39057
imp 39058 89
* 1 39055
+ 39060 394
= 17 39061
imp 39062 89
all 39063
imp 39064 89
imp 39065 89
imp 39059 39066
imp 39067 89
imp 39068 89
imp 39052 39069
imp 39070 89
imp 39071 89
imp 1493 39072
imp 39073 89
imp 39074 89
all 39075
imp 39076 89
imp 39077 89
all 39078
imp 39079 89
imp 38938 23765
imp 39081 89
imp 39082 89
imp 39080 39083
imp 39084 89
imp 39085 89
imp 39044 39086
imp 39087 89
imp 39088 89
all 39089
imp 39090 89
imp 39091 89
all 39092
imp 39093 89
imp 39094 89
all 39095
imp 39096 89
imp 39097 89
all 39098
imp 39099 89
imp 39043 39100
imp 39101 89
imp 39039 39102
imp 39103 89
s 38298
+ 39105 1
= 39106 15194
imp 39107 89
all 39108
imp 39109 89
imp 39110 23904
+ 15194 1
= 39112 38298
imp 39113 89
all 39114
imp 39115 89
s 15378
+ 39117 127
s 38365
= 39118 39119
+ 17031 3759
s 39121
= 184 39122
imp 39123 89
all 39124
imp 39125 89
imp 39126 1768
all 39127
all 39128
s 3769
s 39130
* 39131 5
s 39132
= 1772 39133
imp 39134 89
all 39135
imp 39136 89
* 1 39133
+ 39138 394
= 17 39139
imp 39140 89
all 39141
imp 39142 89
imp 39143 89
imp 39137 39144
imp 39145 89
imp 39146 89
imp 39129 39147
imp 39148 89
imp 39149 89
imp 1493 39150
imp 39151 89
imp 39152 89
all 39153
imp 39154 89
imp 39155 89
all 39156
imp 39157 89
+ 34974 3767
s 39159
= 184 39160
imp 39161 89
all 39162
imp 39163 89
imp 39164 1768
all 39165
all 39166
+ 34450 3778
s 39168
s 39169
* 39170 5
s 39171
= 592 39172
imp 39173 89
all 39174
imp 39175 89
* 1 39172
+ 39177 142
= 17 39178
imp 39179 89
all 39180
imp 39181 89
imp 39182 89
imp 39176 39183
imp 39184 89
imp 39185 89
imp 39167 39186
imp 39187 89
imp 39188 89
imp 1493 39189
imp 39190 89
imp 39191 89
all 39192
imp 39193 89
imp 39194 89
all 39195
imp 39196 89
imp 39197 23993
imp 39198 89
imp 39199 89
imp 39158 39200
imp 39201 89
imp 39202 89
imp 39120 39203
imp 39204 89
imp 39205 89
all 39206
imp 39207 89
imp 39208 89
all 39209
imp 39210 89
imp 39211 89
all 39212
imp 39213 89
imp 39214 89
all 39215
imp 39216 89
imp 39116 39217
imp 39218 89
imp 39111 39219
imp 39220 89
+ 38298 1
= 39222 3159
imp 39223 89
all 39224
imp 39225 89
imp 39226 6946
+ 3159 1
= 39228 38297
imp 39229 89
all 39230
imp 39231 89
+ 15378 127
= 39233 38365
= 184 39121
imp 39235 89
all 39236
imp 39237 89
imp 39238 1768
all 39239
all 39240
* 39130 5
s 39242
= 1772 39243
imp 39244 89
all 39245
imp 39246 89
* 1 39243
+ 39248 394
= 17 39249
imp 39250 89
all 39251
imp 39252 89
imp 39253 89
imp 39247 39254
imp 39255 89
imp 39256 89
imp 39241 39257
imp 39258 89
imp 39259 89
imp 1493 39260
imp 39261 89
imp 39262 89
all 39263
imp 39264 89
imp 39265 89
all 39266
imp 39267 89
= 184 39159
imp 39269 89
all 39270
imp 39271 89
imp 39272 1768
all 39273
all 39274
* 39169 5
s 39276
= 592 39277
imp 39278 89
all 39279
imp 39280 89
* 1 39277
+ 39282 142
= 17 39283
imp 39284 89
all 39285
imp 39286 89
imp 39287 89
imp 39281 39288
imp 39289 89
imp 39290 89
imp 39275 39291
imp 39292 89
imp 39293 89
imp 1493 39294
imp 39295 89
imp 39296 89
all 39297
imp 39298 89
imp 39299 89
all 39300
imp 39301 89
imp 39302 25834
imp 39303 89
imp 39304 89
imp 39268 39305
imp 39306 89
imp 39307 89
imp 39234 39308
imp 39309 89
imp 39310 89
all 39311
imp 39312 89
imp 39313 89
all 39314
imp 39315 89
imp 39316 89
all 39317
imp 39318 89
imp 39319 89
all 39320
imp 39321 89
imp 39232 39322
imp 39323 89
imp 39227 39324
imp 39325 89
= 39222 15194
imp 39327 89
all 39328
imp 39329 89
imp 39330 206
= 39112 38297
imp 39332 89
all 39333
imp 39334 89
= 39118 38365
imp 39197 2527
imp 39337 89
imp 39338 89
imp 39268 39339
imp 39340 89
imp 39341 89
imp 39336 39342
imp 39343 89
imp 39344 89
all 39345
imp 39346 89
imp 39347 89
all 39348
imp 39349 89
imp 39350 89
all 39351
imp 39352 89
imp 39353 89
all 39354
imp 39355 89
imp 39335 39356
imp 39357 89
imp 39331 39358
imp 39359 89
imp 39360 34914
imp 39326 39361
imp 39221 39362
s 38373
+ 39364 1
= 39365 15386
imp 39366 89
all 39367
imp 39368 89
imp 39369 34926
+ 15386 1
= 39371 38373
imp 39372 89
all 39373
imp 39374 89
+ 15563 3759
s 39376
+ 39377 127
= 39378 3781
+ 17493 4309
s 39380
= 184 39381
imp 39382 89
all 39383
imp 39384 89
imp 39385 1768
all 39386
all 39387
s 39045
* 39389 5
s 39390
= 1772 39391
imp 39392 89
all 39393
imp 39394 89
* 1 39391
+ 39396 394
= 17 39397
imp 39398 89
all 39399
imp 39400 89
imp 39401 89
imp 39395 39402
imp 39403 89
imp 39404 89
imp 39388 39405
imp 39406 89
imp 39407 89
imp 1493 39408
imp 39409 89
imp 39410 89
all 39411
imp 39412 89
imp 39413 89
all 39414
imp 39415 89
+ 35237 3766
s 39417
= 184 39418
imp 39419 89
all 39420
imp 39421 89
imp 39422 1768
all 39423
all 39424
s 38901
* 39426 5
s 39427
= 592 39428
imp 39429 89
all 39430
imp 39431 89
* 1 39428
+ 39433 142
= 17 39434
imp 39435 89
all 39436
imp 39437 89
imp 39438 89
imp 39432 39439
imp 39440 89
imp 39441 89
imp 39425 39442
imp 39443 89
imp 39444 89
imp 1493 39445
imp 39446 89
imp 39447 89
all 39448
imp 39449 89
imp 39450 89
all 39451
imp 39452 89
imp 39453 35017
imp 39454 89
imp 39455 89
imp 39416 39456
imp 39457 89
imp 39458 89
imp 39379 39459
imp 39460 89
imp 39461 89
all 39462
imp 39463 89
imp 39464 89
all 39465
imp 39466 89
imp 39467 89
all 39468
imp 39469 89
imp 39470 89
all 39471
imp 39472 89
imp 39375 39473
imp 39474 89
imp 39370 39475
imp 39476 89
+ 38373 1
= 39478 14999
imp 39479 89
all 39480
imp 39481 89
imp 39482 796
+ 14999 1
= 39484 3764
imp 39485 89
all 39486
imp 39487 89
+ 39376 127
= 39489 3780
= 184 39380
imp 39491 89
all 39492
imp 39493 89
imp 39494 1768
all 39495
all 39496
* 39045 5
s 39498
= 1772 39499
imp 39500 89
all 39501
imp 39502 89
* 1 39499
+ 39504 394
= 17 39505
imp 39506 89
all 39507
imp 39508 89
imp 39509 89
imp 39503 39510
imp 39511 89
imp 39512 89
imp 39497 39513
imp 39514 89
imp 39515 89
imp 1493 39516
imp 39517 89
imp 39518 89
all 39519
imp 39520 89
imp 39521 89
all 39522
imp 39523 89
= 184 39417
imp 39525 89
all 39526
imp 39527 89
imp 39528 1768
all 39529
all 39530
* 38901 5
s 39532
= 592 39533
imp 39534 89
all 39535
imp 39536 89
* 1 39533
+ 39538 142
= 17 39539
imp 39540 89
all 39541
imp 39542 89
imp 39543 89
imp 39537 39544
imp 39545 89
imp 39546 89
imp 39531 39547
imp 39548 89
imp 39549 89
imp 1493 39550
imp 39551 89
imp 39552 89
all 39553
imp 39554 89
imp 39555 89
all 39556
imp 39557 89
imp 39558 2453
imp 39559 89
imp 39560 89
imp 39524 39561
imp 39562 89
imp 39563 89
imp 39490 39564
imp 39565 89
imp 39566 89
all 39567
imp 39568 89
imp 39569 89
all 39570
imp 39571 89
imp 39572 89
all 39573
imp 39574 89
imp 39575 89
all 39576
imp 39577 89
imp 39488 39578
imp 39579 89
imp 39483 39580
imp 39581 89
= 39478 15386
imp 39583 89
all 39584
imp 39585 89
imp 39586 206
= 39371 3764
imp 39588 89
all 39589
imp 39590 89
= 39378 3780
imp 39453 2527
imp 39593 89
imp 39594 89
imp 39524 39595
imp 39596 89
imp 39597 89
imp 39592 39598
imp 39599 89
imp 39600 89
all 39601
imp 39602 89
imp 39603 89
all 39604
imp 39605 89
imp 39606 89
all 39607
imp 39608 89
imp 39609 89
all 39610
imp 39611 89
imp 39591 39612
imp 39613 89
imp 39587 39614
imp 39615 89
imp 39616 35181
imp 39582 39617
imp 39477 39618
all 39619
s 38524
+ 39621 1
= 39622 38860
imp 39623 89
all 39624
imp 39625 89
imp 39626 776
+ 38860 1
= 39628 38524
imp 39629 89
all 39630
imp 39631 89
+ 38910 127
= 39633 38872
+ 17981 3778
s 39635
= 184 39636
imp 39637 89
all 39638
imp 39639 89
imp 39640 1768
all 39641
all 39642
s 39122
* 39644 5
s 39645
= 1772 39646
imp 39647 89
all 39648
imp 39649 89
* 1 39646
+ 39651 394
= 17 39652
imp 39653 89
all 39654
imp 39655 89
imp 39656 89
imp 39650 39657
imp 39658 89
imp 39659 89
imp 39643 39660
imp 39661 89
imp 39662 89
imp 1493 39663
imp 39664 89
imp 39665 89
all 39666
imp 39667 89
imp 39668 89
all 39669
imp 39670 89
+ 37406 16785
s 39672
= 184 39673
imp 39674 89
all 39675
imp 39676 89
imp 39677 1768
all 39678
all 39679
s 39160
* 39681 5
s 39682
= 592 39683
imp 39684 89
all 39685
imp 39686 89
* 1 39683
+ 39688 142
= 17 39689
imp 39690 89
all 39691
imp 39692 89
imp 39693 89
imp 39687 39694
imp 39695 89
imp 39696 89
imp 39680 39697
imp 39698 89
imp 39699 89
imp 1493 39700
imp 39701 89
imp 39702 89
all 39703
imp 39704 89
imp 39705 89
all 39706
imp 39707 89
imp 39708 3202
imp 39709 89
imp 39710 89
imp 39671 39711
imp 39712 89
imp 39713 89
imp 39634 39714
imp 39715 89
imp 39716 89
all 39717
imp 39718 89
imp 39719 89
all 39720
imp 39721 89
imp 39722 89
all 39723
imp 39724 89
imp 39725 89
all 39726
imp 39727 89
imp 39632 39728
imp 39729 89
imp 39627 39730
imp 39731 89
+ 38524 1
= 39733 15186
imp 39734 89
all 39735
imp 39736 89
imp 39737 796
+ 15186 1
= 39739 38289
imp 39740 89
all 39741
imp 39742 89
+ 38909 127
= 39744 38871
= 184 39635
imp 39746 89
all 39747
imp 39748 89
imp 39749 1768
all 39750
all 39751
* 39122 5
s 39753
= 1772 39754
imp 39755 89
all 39756
imp 39757 89
* 1 39754
+ 39759 394
= 17 39760
imp 39761 89
all 39762
imp 39763 89
imp 39764 89
imp 39758 39765
imp 39766 89
imp 39767 89
imp 39752 39768
imp 39769 89
imp 39770 89
imp 1493 39771
imp 39772 89
imp 39773 89
all 39774
imp 39775 89
imp 39776 89
all 39777
imp 39778 89
= 184 39672
imp 39780 89
all 39781
imp 39782 89
imp 39783 1768
all 39784
all 39785
* 39160 5
s 39787
= 592 39788
imp 39789 89
all 39790
imp 39791 89
* 1 39788
+ 39793 142
= 17 39794
imp 39795 89
all 39796
imp 39797 89
imp 39798 89
imp 39792 39799
imp 39800 89
imp 39801 89
imp 39786 39802
imp 39803 89
imp 39804 89
imp 1493 39805
imp 39806 89
imp 39807 89
all 39808
imp 39809 89
imp 39810 89
all 39811
imp 39812 89
imp 39813 2453
imp 39814 89
imp 39815 89
imp 39779 39816
imp 39817 89
imp 39818 89
imp 39745 39819
imp 39820 89
imp 39821 89
all 39822
imp 39823 89
imp 39824 89
all 39825
imp 39826 89
imp 39827 89
all 39828
imp 39829 89
imp 39830 89
all 39831
imp 39832 89
imp 39743 39833
imp 39834 89
imp 39738 39835
imp 39836 89
= 39733 38860
imp 39838 89
all 39839
imp 39840 89
imp 39841 206
= 39628 38289
imp 39843 89
all 39844
imp 39845 89
= 39633 38871
imp 39708 2527
imp 39848 89
imp 39849 89
imp 39779 39850
imp 39851 89
imp 39852 89
imp 39847 39853
imp 39854 89
imp 39855 89
all 39856
imp 39857 89
imp 39858 89
all 39859
imp 39860 89
imp 39861 89
all 39862
imp 39863 89
imp 39864 89
all 39865
imp 39866 89
imp 39846 39867
imp 39868 89
imp 39842 39869
imp 39870 89
imp 39871 3414
imp 39837 39872
imp 39732 39873
all 39874
all 39875
s 39119
+ 39877 1
= 39878 591
imp 39879 89
all 39880
imp 39881 89
imp 39882 776
= 592 39119
imp 39884 89
all 39885
imp 39886 89
= 2487 39130
+ 18451 3777
s 39889
= 184 39890
imp 39891 89
all 39892
imp 39893 89
imp 39894 1768
all 39895
all 39896
s 39381
* 39898 5
s 39899
= 1772 39900
imp 39901 89
all 39902
imp 39903 89
* 1 39900
+ 39905 394
= 17 39906
imp 39907 89
all 39908
imp 39909 89
imp 39910 89
imp 39904 39911
imp 39912 89
imp 39913 89
imp 39897 39914
imp 39915 89
imp 39916 89
imp 1493 39917
imp 39918 89
imp 39919 89
all 39920
imp 39921 89
imp 39922 89
all 39923
imp 39924 89
imp 39925 3392
imp 39926 89
imp 39927 89
imp 39888 39928
imp 39929 89
imp 39930 89
all 39931
imp 39932 89
imp 39933 89
all 39934
imp 39935 89
imp 39936 89
all 39937
imp 39938 89
imp 39939 89
all 39940
imp 39941 89
imp 39887 39942
imp 39943 89
imp 39883 39944
imp 39945 89
+ 39119 1
= 39947 142
imp 39948 89
all 39949
imp 39950 89
imp 39951 796
= 143 38365
imp 39953 89
all 39954
imp 39955 89
= 2376 3769
= 184 39889
imp 39958 89
all 39959
imp 39960 89
imp 39961 1768
all 39962
all 39963
* 39381 5
s 39965
= 1772 39966
imp 39967 89
all 39968
imp 39969 89
* 1 39966
+ 39971 394
= 17 39972
imp 39973 89
all 39974
imp 39975 89
imp 39976 89
imp 39970 39977
imp 39978 89
imp 39979 89
imp 39964 39980
imp 39981 89
imp 39982 89
imp 1493 39983
imp 39984 89
imp 39985 89
all 39986
imp 39987 89
imp 39988 89
all 39989
imp 39990 89
imp 39991 2456
imp 39992 89
imp 39993 89
imp 39957 39994
imp 39995 89
imp 39996 89
all 39997
imp 39998 89
imp 39999 89
all 40000
imp 40001 89
imp 40002 89
all 40003
imp 40004 89
imp 40005 89
all 40006
imp 40007 89
imp 39956 40008
imp 40009 89
imp 39952 40010
imp 40011 89
= 39947 591
imp 40013 89
all 40014
imp 40015 89
imp 40016 206
= 592 38365
imp 40018 89
all 40019
imp 40020 89
= 2487 3769
imp 39991 2530
imp 40023 89
imp 40024 89
imp 40022 40025
imp 40026 89
imp 40027 89
all 40028
imp 40029 89
imp 40030 89
all 40031
imp 40032 89
imp 40033 89
all 40034
imp 40035 89
imp 40036 89
all 40037
imp 40038 89
imp 40021 40039
imp 40040 89
imp 40017 40041
imp 40042 89
imp 40043 3414
imp 40012 40044
imp 39946 40045
all 40046
all 40047
all 40048
spec 3421 3744 6562
spec 40049 3168 40050
spec 39876 1540 40051
spec 39620 394 40052
spec 39363 142 40053
= 39106 5
imp 40055 89
all 40056
imp 40057 89
imp 40058 23904
= 8 38298
imp 40060 89
all 40061
imp 40062 89
= 1746 39119
imp 39158 35634
imp 40065 89
imp 40066 89
imp 40064 40067
imp 40068 89
imp 40069 89
all 40070
imp 40071 89
imp 40072 89
all 40073
imp 40074 89
imp 40075 89
all 40076
imp 40077 89
imp 40078 89
all 40079
imp 40080 89
imp 40063 40081
imp 40082 89
imp 40059 40083
imp 40084 89
+ 13674 2385
= 40086 1
+ 1748 6188
+ 51 40088
= 1 15008
= 15008 1
+ 40088 51
+ 1970 11921
+ 40093 51
= 40094 1
+ 51 6188
+ 1748 40096
spec 24863 6188 24870
+ 1748 35689
+ 11921 51
+ 1970 40100
= 40101 9109
+ 1 11921
= 35761 40103
spec 15 6188 6562
spec 40104 51 40105
refl 40099
law 40107
subst 40102 35689 40096 40106 40108
+ 40093 1
+ 1970 35761
= 40110 40111
spec 24891 6188 24892
spec 40112 51 40113
subst 40095 40099 40097 40109 40114
subst 40095 40097 40089 40098 40115
s 40088
= 1 40094
+ 40088 0
s 40119
+ 40093 0
s 40121
= 40122 208
add0 40088
law 40124
refl 40120
law 40126
subst 40123 40119 40088 40125 40127
addS 40088 0
law 40129
subst 40095 40120 40117 40128 40130
refl 40092
law 40132
subst 40118 40092 40117 40131 40133
= 15008 208
= 15007 1
+ 6188 1748
spec 40104 1748 40105
= 15007 24919
* 1 2083
= 3941 40140
spec 66 2054 6562
spec 40141 1970 40142
refl 3168
law 40144
subst 40139 3167 6188 40143 40145
subst 40136 40137 40088 40138 40146
refl 3169
law 40148
subst 40135 3168 40088 40147 40149
subst 40091 40117 40092 40134 40150
subst 40091 40092 40089 40116 40151
subst 40090 3169 40089 40152 40149
+ 6188 24698
+ 11921 24933
= 40155 1
+ 51 40137
+ 11921 1970
+ 51 40158
= 40159 246
refl 40157
law 40161
subst 40160 40137 40088 40138 40162
+ 11921 246
+ 51 35761
= 40164 40165
* 2054 2046
+ 40167 8
+ 40167 1
+ 5 40169
= 40168 40170
all 40171
spec 34 6188 6562
spec 40172 51 40173
spec 40166 1748 40174
subst 40156 40157 40089 40163 40175
+ 6188 2420
+ 11921 2385
= 40178 35761
refl 40177
law 40180
subst 40179 2420 24698 24980 40181
= 40086 24984
refl 4037
law 40184
subst 40183 3167 6188 40143 40185
subst 40087 40177 40154 40182 40186
subst 40087 40154 40089 40176 40187
subst 40087 40089 3169 40153 40188
= 7 4029
imp 40190 89
all 40191
imp 40192 89
imp 40193 23904
+ 4029 1
= 40195 5
imp 40196 89
all 40197
imp 40198 89
+ 38440 127
= 40200 142
+ 34974 17179
= 184 40202
imp 40203 89
all 40204
imp 40205 89
imp 40206 1768
all 40207
all 40208
+ 34450 3890
s 40210
* 40211 5
s 40212
= 592 40213
imp 40214 89
all 40215
imp 40216 89
* 1 40213
+ 40218 142
= 17 40219
imp 40220 89
all 40221
imp 40222 89
imp 40223 89
imp 40217 40224
imp 40225 89
imp 40226 89
imp 40209 40227
imp 40228 89
imp 40229 89
imp 1493 40230
imp 40231 89
imp 40232 89
all 40233
imp 40234 89
imp 40235 89
all 40236
imp 40237 89
imp 40238 23993
imp 40239 89
imp 40240 89
imp 2193 40241
imp 40242 89
imp 40243 89
imp 40201 40244
imp 40245 89
imp 40246 89
all 40247
imp 40248 89
imp 40249 89
all 40250
imp 40251 89
imp 40252 89
all 40253
imp 40254 89
imp 40255 89
all 40256
imp 40257 89
imp 40199 40258
imp 40259 89
imp 40194 40260
imp 40261 89
= 4519 1
+ 4721 2083
= 40264 1
+ 3743 1606
+ 4721 1808
= 40267 1
+ 542 10329
+ 51 40269
= 1 38848
= 38848 1
+ 40269 51
+ 549 24946
+ 40274 51
= 40275 1
+ 51 10329
+ 542 40277
spec 35679 10329 35685
+ 542 24874
+ 24946 51
+ 549 40281
= 40282 7209
+ 1 24946
= 24948 40284
spec 15 10329 6562
spec 40285 51 40286
refl 40280
law 40288
subst 40283 24874 40277 40287 40289
+ 40274 1
+ 549 24948
= 40291 40292
spec 35706 10329 35707
spec 40293 51 40294
subst 40276 40280 40278 40290 40295
subst 40276 40278 40270 40279 40296
s 40269
= 1 40275
+ 40269 0
s 40300
+ 40274 0
s 40302
= 40303 208
add0 40269
law 40305
refl 40301
law 40307
subst 40304 40300 40269 40306 40308
addS 40269 0
law 40310
subst 40276 40301 40298 40309 40311
refl 40273
law 40313
subst 40299 40273 40298 40312 40314
= 38848 208
= 38515 1
+ 10329 542
spec 40285 542 40286
= 38515 35734
spec 40141 2091 40142
refl 3744
law 40322
subst 40320 3743 10329 40321 40323
subst 40317 40318 40269 40319 40324
refl 3745
law 40326
subst 40316 3744 40269 40325 40327
subst 40272 40298 40273 40315 40328
subst 40272 40273 40270 40297 40329
subst 40271 3745 40270 40330 40327
+ 10329 24618
+ 24946 28435
= 40333 1
+ 51 40318
+ 24946 549
+ 51 40336
= 40337 246
refl 40335
law 40339
subst 40338 40318 40269 40319 40340
+ 24946 246
+ 51 24948
= 40342 40343
* 2083 2046
+ 40345 8
+ 40345 1
+ 5 40347
= 40346 40348
all 40349
spec 34 10329 6562
spec 40350 51 40351
spec 40344 542 40352
subst 40334 40335 40270 40341 40353
+ 10329 1606
+ 24946 1808
= 40356 24948
refl 40355
law 40358
subst 40357 1606 24618 35790 40359
= 40267 35794
refl 40266
law 40362
subst 40361 3743 10329 40321 40363
subst 40268 40355 40332 40360 40364
subst 40268 40332 40270 40354 40365
subst 40268 40270 3745 40331 40366
+ 4721 1
= 40264 40368
refl 35929
law 40370
subst 40369 2054 1606 6562 40371
subst 40265 40266 3745 40367 40372
+ 10329 2054
= 1 40264
+ 1 2083
= 40264 40376
subst 40377 3743 10329 40321 40371
subst 40375 35929 40374 40378 40371
+ 40374 0
add0 40374
law 40381
= 4519 14650
= 4518 1
+ 51 2054
* 2083 40385
= 40386 1
+ 2054 10329
= 26175 40376
spec 15 2054 6562
spec 40389 10329 40390
+ 8389 4721
= 40392 1
+ 2083 4721
= 40394 26175
refl 36041
law 40396
subst 40395 3743 10329 40321 40397
+ 1 4721
= 40392 40399
spec 53 2054 6562
refl 36038
law 40402
subst 40400 8250 2054 40401 40403
subst 40393 36041 40388 40398 40404
* 2083 246
+ 8389 3941
= 40406 40407
* 2046 8
+ 16983 16985
= 40409 40410
all 40411
spec 74 2054 6562
spec 40412 51 40413
spec 40408 2091 40414
subst 40387 36038 40388 40405 40415
subst 40387 40388 40374 40391 40416
= 4518 3941
= 2055 1
spec 24703 51 24704
+ 2054 51
= 1 40421
= 40421 1
+ 2054 0
s 40424
= 40425 208
add0 2091
law 40427
refl 36065
law 40429
subst 40426 36064 2091 40428 40430
addS 2091 0
law 40432
subst 40423 36065 2092 40431 40433
refl 36061
law 40435
subst 40422 36061 2092 40434 40436
subst 40419 36061 36032 40420 40437
refl 3999
law 40439
subst 40418 2092 36032 40438 40440
subst 40384 36033 40374 40417 40441
refl 4000
law 40443
subst 40383 3999 40374 40442 40444
subst 40263 40380 40374 40382 40445
subst 40263 40374 35929 40379 40446
subst 40263 35929 3745 40373 40447
subst 40262 4000 3745 40448 6562
subst 40085 4037 3169 40189 40449
mp 39104 40054 40450
mp 39032 40451 6562
= 39222 5
imp 40453 89
all 40454
imp 40455 89
imp 40456 6907
= 8 38297
imp 40458 89
all 40459
imp 40460 89
= 1746 38365
imp 39268 36105
imp 40463 89
imp 40464 89
imp 40462 40465
imp 40466 89
imp 40467 89
all 40468
imp 40469 89
imp 40470 89
all 40471
imp 40472 89
imp 40473 89
all 40474
imp 40475 89
imp 40476 89
all 40477
imp 40478 89
imp 40461 40479
imp 40480 89
imp 40457 40481
imp 40482 89
imp 40193 6907
imp 40238 17815
imp 40485 89
imp 40486 89
imp 2193 40487
imp 40488 89
imp 40489 89
imp 40201 40490
imp 40491 89
imp 40492 89
all 40493
imp 40494 89
imp 40495 89
all 40496
imp 40497 89
imp 40498 89
all 40499
imp 40500 89
imp 40501 89
all 40502
imp 40503 89
imp 40199 40504
imp 40505 89
imp 40484 40506
imp 40507 89
subst 40508 3744 3744 40323 6562
subst 40483 4037 3169 40189 40509
mp 38962 40452 40510
refl 1540
law 40512
subst 10850 1540 2595 40511 40513
+ 1001 16985
= 23110 40515
imp 40516 89
all 40517
imp 40518 89
imp 40519 89
all 40520
imp 40521 89
= 23145 38761
imp 40523 89
all 40524
imp 40525 89
imp 40526 89
all 40527
imp 40528 89
+ 23203 17228
+ 13621 17
+ 40531 17230
= 40530 40532
imp 40533 89
all 40534
imp 40535 89
imp 40536 89
all 40537
imp 40538 89
imp 40529 40539
imp 23144 40540
+ 3101 17693
= 23171 40542
imp 40543 89
all 40544
imp 40545 89
imp 40546 89
all 40547
imp 40548 89
+ 2044 17691
+ 3101 17
+ 40551 17693
= 40550 40552
imp 40553 89
all 40554
imp 40555 89
imp 40556 89
all 40557
imp 40558 89
imp 38794 40559
imp 40549 40560
all 40561
+ 142 18181
= 23206 40563
imp 40564 89
all 40565
imp 40566 89
imp 40567 89
all 40568
imp 40569 89
+ 12029 18179
+ 148 18181
= 40571 40572
imp 40573 89
all 40574
imp 40575 89
imp 40576 89
all 40577
imp 40578 89
imp 38822 40579
imp 40570 40580
all 40581
all 40582
+ 394 18649
+ 142 18651
= 40584 40585
imp 40586 89
all 40587
imp 40588 89
imp 40589 89
all 40590
imp 40591 89
+ 127 18649
+ 17 18651
= 40593 40594
imp 40595 89
all 40596
imp 40597 89
imp 40598 89
all 40599
imp 40600 89
+ 1968 18649
+ 148 18651
= 40602 40603
imp 40604 89
all 40605
imp 40606 89
imp 40607 89
all 40608
imp 40609 89
imp 40601 40610
imp 40592 40611
all 40612
all 40613
all 40614
spec 3488 2054 6562
spec 40615 394 40616
spec 40583 163 40617
spec 40562 142 40618
spec 40541 69 40619
imp 36631 796
imp 25927 2453
imp 40622 89
imp 40623 89
imp 16961 40624
imp 40625 89
imp 40626 89
imp 36637 40627
imp 40628 89
imp 40629 89
all 40630
imp 40631 89
imp 40632 89
all 40633
imp 40634 89
imp 40635 89
all 40636
imp 40637 89
imp 40638 89
all 40639
imp 40640 89
imp 36636 40641
imp 40642 89
imp 40621 40643
imp 40644 89
= 2032 1970
imp 40646 89
all 40647
imp 40648 89
imp 40649 1054
= 9109 549
imp 40651 89
all 40652
imp 40653 89
= 25761 1748
imp 25786 10821
imp 40656 89
imp 40657 89
imp 2082 40658
imp 40659 89
imp 40660 89
imp 40655 40661
imp 40662 89
imp 40663 89
all 40664
imp 40665 89
imp 40666 89
all 40667
imp 40668 89
imp 40669 89
all 40670
imp 40671 89
imp 40672 89
all 40673
imp 40674 89
imp 40654 40675
imp 40676 89
imp 40650 40677
imp 40678 89
= 3872 2046
imp 40680 89
all 40681
imp 40682 89
imp 29208 2037
= 24865 720
imp 40685 89
all 40686
imp 40687 89
= 25902 1970
imp 25927 2125
imp 40690 89
imp 40691 89
imp 7040 40692
imp 40693 89
imp 40694 89
imp 40689 40695
imp 40696 89
imp 40697 89
all 40698
imp 40699 89
imp 40700 89
all 40701
imp 40702 89
imp 40703 89
all 40704
imp 40705 89
imp 40706 89
all 40707
imp 40708 89
imp 40688 40709
imp 40710 89
imp 40684 40711
imp 40712 89
+ 34233 17230
= 23136 40714
imp 40715 89
all 40716
imp 40717 89
imp 40718 89
all 40719
imp 40720 89
imp 37285 40721
imp 40713 40722
imp 39326 40723
imp 40683 40724
imp 25827 40725
= 16916 3759
imp 40727 89
all 40728
imp 40729 89
imp 39482 7077
imp 39558 25442
imp 40732 89
imp 40733 89
imp 39524 40734
imp 40735 89
imp 40736 89
imp 39490 40737
imp 40738 89
imp 40739 89
all 40740
imp 40741 89
imp 40742 89
all 40743
imp 40744 89
imp 40745 89
all 40746
imp 40747 89
imp 40748 89
all 40749
imp 40750 89
imp 39488 40751
imp 40752 89
imp 40731 40753
imp 40754 89
imp 29212 796
= 24702 1540
imp 40757 89
all 40758
imp 40759 89
= 26037 2091
imp 7171 36743
imp 40762 89
imp 40763 89
imp 40761 40764
imp 40765 89
imp 40766 89
all 40767
imp 40768 89
imp 40769 89
all 40770
imp 40771 89
imp 40772 89
all 40773
imp 40774 89
imp 40775 89
all 40776
imp 40777 89
imp 40760 40778
imp 40779 89
imp 40756 40780
imp 40781 89
imp 37380 34252
imp 40782 40783
imp 40755 40784
imp 40730 40785
imp 25968 40786
all 40787
= 5428 4309
imp 40789 89
all 40790
imp 40791 89
= 17161 4309
imp 40793 89
all 40794
imp 40795 89
imp 39737 776
imp 39813 3202
imp 40798 89
imp 40799 89
imp 39779 40800
imp 40801 89
imp 40802 89
imp 39745 40803
imp 40804 89
imp 40805 89
all 40806
imp 40807 89
imp 40808 89
all 40809
imp 40810 89
imp 40811 89
all 40812
imp 40813 89
imp 40814 89
all 40815
imp 40816 89
imp 39743 40817
imp 40818 89
imp 40797 40819
imp 40820 89
imp 29221 796
= 26175 1748
imp 40823 89
all 40824
imp 40825 89
= 26180 2054
imp 5547 36883
imp 40828 89
imp 40829 89
imp 40827 40830
imp 40831 89
imp 40832 89
all 40833
imp 40834 89
imp 40835 89
all 40836
imp 40837 89
imp 40838 89
all 40839
imp 40840 89
imp 40841 89
all 40842
imp 40843 89
imp 40826 40844
imp 40845 89
imp 40822 40846
imp 40847 89
imp 40848 37528
imp 40821 40849
imp 40796 40850
imp 40792 40851
all 40852
all 40853
= 4403 3778
imp 40855 89
all 40856
imp 40857 89
+ 15377 142
= 39947 40859
imp 40860 89
all 40861
imp 40862 89
imp 40863 776
+ 40859 1
= 40865 38365
imp 40866 89
all 40867
imp 40868 89
+ 34450 549
+ 40870 127
= 40871 3769
* 18450 17492
+ 40873 2091
= 184 40874
imp 40875 89
all 40876
imp 40877 89
imp 40878 1768
all 40879
all 40880
+ 35237 1748
s 40882
* 40883 5
s 40884
= 592 40885
imp 40886 89
all 40887
imp 40888 89
* 1 40885
+ 40890 142
= 17 40891
imp 40892 89
all 40893
imp 40894 89
imp 40895 89
imp 40889 40896
imp 40897 89
imp 40898 89
imp 40881 40899
imp 40900 89
imp 40901 89
imp 1493 40902
imp 40903 89
imp 40904 89
all 40905
imp 40906 89
imp 40907 89
all 40908
imp 40909 89
imp 40910 3202
imp 40911 89
imp 40912 89
imp 39991 40913
imp 40914 89
imp 40915 89
imp 40872 40916
imp 40917 89
imp 40918 89
all 40919
imp 40920 89
imp 40921 89
all 40922
imp 40923 89
imp 40924 89
all 40925
imp 40926 89
imp 40927 89
all 40928
imp 40929 89
imp 40869 40930
imp 40931 89
imp 40864 40932
imp 40933 89
= 18582 3759
imp 40935 89
all 40936
imp 40937 89
imp 40938 206
+ 3759 1
= 40940 4309
imp 40941 89
all 40942
imp 40943 89
+ 3777 127
= 40945 3767
= 592 18132
imp 40947 89
all 40948
imp 40949 89
+ 18137 142
= 17 40951
imp 40952 89
all 40953
imp 40954 89
imp 40955 89
imp 40950 40956
imp 40957 89
imp 40958 89
imp 18129 40959
imp 40960 89
imp 40961 89
imp 1493 40962
imp 40963 89
imp 40964 89
all 40965
imp 40966 89
imp 40967 89
all 40968
imp 40969 89
imp 40970 2527
imp 40971 89
imp 40972 89
imp 18627 40973
imp 40974 89
imp 40975 89
imp 40946 40976
imp 40977 89
imp 40978 89
all 40979
imp 40980 89
imp 40981 89
all 40982
imp 40983 89
imp 40984 89
all 40985
imp 40986 89
imp 40987 89
all 40988
imp 40989 89
imp 40944 40990
imp 40991 89
imp 40939 40992
imp 40993 89
imp 40994 18659
imp 5250 40995
imp 40934 40996
imp 18432 40997
imp 40858 40998
all 40999
all 41000
all 41001
= 3872 3777
imp 41003 89
all 41004
imp 41005 89
+ 3781 1
= 41007 18908
imp 41008 89
all 41009
imp 41010 89
imp 41011 776
= 18914 3780
imp 41013 89
all 41014
imp 41015 89
= 18921 38863
+ 18924 3767
= 184 41018
imp 41019 89
all 41020
imp 41021 89
imp 41022 1768
all 41023
all 41024
* 39636 5
s 41026
= 1772 41027
imp 41028 89
all 41029
imp 41030 89
* 1 41027
+ 41032 394
= 17 41033
imp 41034 89
all 41035
imp 41036 89
imp 41037 89
imp 41031 41038
imp 41039 89
imp 41040 89
imp 41025 41041
imp 41042 89
imp 41043 89
imp 1493 41044
imp 41045 89
imp 41046 89
all 41047
imp 41048 89
imp 41049 89
all 41050
imp 41051 89
imp 41052 19002
imp 41053 89
imp 41054 89
imp 41017 41055
imp 41056 89
imp 41057 89
all 41058
imp 41059 89
imp 41060 89
all 41061
imp 41062 89
imp 41063 89
all 41064
imp 41065 89
imp 41066 89
all 41067
imp 41068 89
imp 41016 41069
imp 41070 89
imp 41012 41071
imp 41072 89
imp 16915 19133
imp 41073 41074
imp 18905 41075
imp 41006 41076
all 41077
all 41078
all 41079
all 41080
+ 4300 542
s 41082
+ 41083 1
= 41084 19351
imp 41085 89
all 41086
imp 41087 89
imp 41088 776
= 19357 41082
imp 41090 89
all 41091
imp 41092 89
+ 17031 1540
= 19364 41094
+ 19368 2083
= 184 41096
imp 41097 89
all 41098
imp 41099 89
imp 41100 1768
all 41101
all 41102
+ 18451 2091
s 41104
* 41105 5
s 41106
= 1772 41107
imp 41108 89
all 41109
imp 41110 89
* 1 41107
+ 41112 394
= 17 41113
imp 41114 89
all 41115
imp 41116 89
imp 41117 89
imp 41111 41118
imp 41119 89
imp 41120 89
imp 41103 41121
imp 41122 89
imp 41123 89
imp 1493 41124
imp 41125 89
imp 41126 89
all 41127
imp 41128 89
imp 41129 89
all 41130
imp 41131 89
imp 41132 19447
imp 41133 89
imp 41134 89
imp 41095 41135
imp 41136 89
imp 41137 89
all 41138
imp 41139 89
imp 41140 89
all 41141
imp 41142 89
imp 41143 89
all 41144
imp 41145 89
imp 41146 89
all 41147
imp 41148 89
imp 41093 41149
imp 41150 89
imp 41089 41151
imp 41152 89
imp 3281 19547
imp 41153 41154
imp 19346 41155
imp 31389 41156
all 41157
all 41158
all 41159
all 41160
all 41161
spec 41162 542 6562
spec 41081 1970 41163
spec 41002 1748 41164
spec 40854 394 41165
spec 40788 127 41166
spec 40726 5 41167
refl 2054
law 41169
subst 20932 2054 1606 6562 41170
subst 22477 1606 2054 41171 37622
mp 25726 41168 41172
= 18670 2083
imp 41174 89
all 41175
imp 41176 89
spec 26252 2054 26261
mp 26246 41178 26263
mp 41177 41179 6562
mp 38673 41173 41180
mp 39032 41181 6562
mp 40679 41182 6562
mp 40645 41183 6562
mp 23109 40620 41184
= 2032 2385
imp 41186 89
all 41187
imp 41188 89
imp 41189 776
= 4403 549
imp 41191 89
all 41192
imp 41193 89
= 26443 1748
imp 2082 29051
imp 41196 89
imp 41197 89
imp 41195 41198
imp 41199 89
imp 41200 89
all 41201
imp 41202 89
imp 41203 89
all 41204
imp 41205 89
imp 41206 89
all 41207
imp 41208 89
imp 41209 89
all 41210
imp 41211 89
imp 41194 41212
imp 41213 89
imp 41190 41214
imp 41215 89
= 38849 40086
imp 41217 89
all 41218
imp 41219 89
imp 41220 2037
+ 40086 1
= 41222 38515
imp 41223 89
all 41224
imp 41225 89
+ 14061 3989
+ 41227 127
= 41228 38289
+ 34711 16934
= 184 41230
imp 41231 89
all 41232
imp 41233 89
imp 41234 1768
all 41235
all 41236
+ 31042 4421
s 41238
* 41239 5
s 41240
= 592 41241
imp 41242 89
all 41243
imp 41244 89
* 1 41241
+ 41246 142
= 17 41247
imp 41248 89
all 41249
imp 41250 89
imp 41251 89
imp 41245 41252
imp 41253 89
imp 41254 89
imp 41237 41255
imp 41256 89
imp 41257 89
imp 1493 41258
imp 41259 89
imp 41260 89
all 41261
imp 41262 89
imp 41263 89
all 41264
imp 41265 89
imp 41266 2125
imp 41267 89
imp 41268 89
imp 38899 41269
imp 41270 89
imp 41271 89
imp 41229 41272
imp 41273 89
imp 41274 89
all 41275
imp 41276 89
imp 41277 89
all 41278
imp 41279 89
imp 41280 89
all 41281
imp 41282 89
imp 41283 89
all 41284
imp 41285 89
imp 41226 41286
imp 41287 89
imp 41221 41288
imp 41289 89
= 19143 2046
imp 41291 89
all 41292
imp 41293 89
= 39222 4029
imp 41295 89
all 41296
imp 41297 89
imp 41298 6907
= 40195 38297
imp 41300 89
all 41301
imp 41302 89
= 40200 38365
imp 39268 40487
imp 41305 89
imp 41306 89
imp 41304 41307
imp 41308 89
imp 41309 89
all 41310
imp 41311 89
imp 41312 89
all 41313
imp 41314 89
imp 41315 89
all 41316
imp 41317 89
imp 41318 89
all 41319
imp 41320 89
imp 41303 41321
imp 41322 89
imp 41299 41323
imp 41324 89
= 6641 2092
imp 41326 89
all 41327
imp 41328 89
imp 41329 1054
= 3872 720
imp 41331 89
all 41332
imp 41333 89
= 26576 1970
imp 26601 10821
imp 41336 89
imp 41337 89
imp 7040 41338
imp 41339 89
imp 41340 89
imp 41335 41341
imp 41342 89
imp 41343 89
all 41344
imp 41345 89
imp 41346 89
all 41347
imp 41348 89
imp 41349 89
all 41350
imp 41351 89
imp 41352 89
all 41353
imp 41354 89
imp 41334 41355
imp 41356 89
imp 41330 41357
imp 41358 89
+ 17451 17230
= 23145 41360
imp 41361 89
all 41362
imp 41363 89
imp 41364 89
all 41365
imp 41366 89
imp 37285 41367
imp 41359 41368
imp 41325 41369
imp 41294 41370
imp 25827 41371
= 25526 3759
imp 41373 89
all 41374
imp 41375 89
= 39478 38448
imp 41377 89
all 41378
imp 41379 89
imp 41380 6946
+ 38448 1
= 41382 3764
imp 41383 89
all 41384
imp 41385 89
+ 15563 5520
+ 41387 127
= 41388 3780
+ 35237 17642
= 184 41390
imp 41391 89
all 41392
imp 41393 89
imp 41394 1768
all 41395
all 41396
s 41230
* 41398 5
s 41399
= 592 41400
imp 41401 89
all 41402
imp 41403 89
* 1 41400
+ 41405 142
= 17 41406
imp 41407 89
all 41408
imp 41409 89
imp 41410 89
imp 41404 41411
imp 41412 89
imp 41413 89
imp 41397 41414
imp 41415 89
imp 41416 89
imp 1493 41417
imp 41418 89
imp 41419 89
all 41420
imp 41421 89
imp 41422 89
all 41423
imp 41424 89
imp 41425 25834
imp 41426 89
imp 41427 89
imp 39524 41428
imp 41429 89
imp 41430 89
imp 41389 41431
imp 41432 89
imp 41433 89
all 41434
imp 41435 89
imp 41436 89
all 41437
imp 41438 89
imp 41439 89
all 41440
imp 41441 89
imp 41442 89
all 41443
imp 41444 89
imp 41386 41445
imp 41446 89
imp 41381 41447
imp 41448 89
= 6683 2055
imp 41450 89
all 41451
imp 41452 89
imp 41453 796
= 16916 1540
imp 41455 89
all 41456
imp 41457 89
= 26745 2091
imp 26770 2453
imp 41460 89
imp 41461 89
imp 7171 41462
imp 41463 89
imp 41464 89
imp 41459 41465
imp 41466 89
imp 41467 89
all 41468
imp 41469 89
imp 41470 89
all 41471
imp 41472 89
imp 41473 89
all 41474
imp 41475 89
imp 41476 89
all 41477
imp 41478 89
imp 41458 41479
imp 41480 89
imp 41454 41481
imp 41482 89
imp 37380 23187
imp 41483 41484
imp 41449 41485
imp 41376 41486
imp 25968 41487
all 41488
= 25618 4309
imp 41490 89
all 41491
imp 41492 89
= 39733 41227
imp 41494 89
all 41495
imp 41496 89
imp 41497 776
+ 41227 1
= 41499 38289
imp 41500 89
all 41501
imp 41502 89
+ 41238 127
= 41504 38871
+ 37406 18130
= 184 41506
imp 41507 89
all 41508
imp 41509 89
imp 41510 1768
all 41511
all 41512
s 40202
* 41514 5
s 41515
= 592 41516
imp 41517 89
all 41518
imp 41519 89
* 1 41516
+ 41521 142
= 17 41522
imp 41523 89
all 41524
imp 41525 89
imp 41526 89
imp 41520 41527
imp 41528 89
imp 41529 89
imp 41513 41530
imp 41531 89
imp 41532 89
imp 1493 41533
imp 41534 89
imp 41535 89
all 41536
imp 41537 89
imp 41538 89
all 41539
imp 41540 89
imp 41541 3202
imp 41542 89
imp 41543 89
imp 39779 41544
imp 41545 89
imp 41546 89
imp 41505 41547
imp 41548 89
imp 41549 89
all 41550
imp 41551 89
imp 41552 89
all 41553
imp 41554 89
imp 41555 89
all 41556
imp 41557 89
imp 41558 89
all 41559
imp 41560 89
imp 41503 41561
imp 41562 89
imp 41498 41563
imp 41564 89
= 5428 3989
imp 41566 89
all 41567
imp 41568 89
imp 41569 796
= 17161 1748
imp 41571 89
all 41572
imp 41573 89
= 26883 2054
imp 26908 2453
imp 41576 89
imp 41577 89
imp 5547 41578
imp 41579 89
imp 41580 89
imp 41575 41581
imp 41582 89
imp 41583 89
all 41584
imp 41585 89
imp 41586 89
all 41587
imp 41588 89
imp 41589 89
all 41590
imp 41591 89
imp 41592 89
all 41593
imp 41594 89
imp 41574 41595
imp 41596 89
imp 41570 41597
imp 41598 89
imp 41599 37528
imp 41565 41600
imp 41493 41601
imp 40792 41602
all 41603
all 41604
spec 41002 2420 41164
spec 41605 142 41606
spec 41489 17 41607
spec 41372 5 41608
mp 25726 41609 41172
mp 41177 41610 6562
mp 41290 41611 6562
mp 41216 41612 6562
mp 40645 41613 6562
mp 40522 41185 41614
subst 38847 2595 1540 40514 41615
subst 38775 38805 38805 38839 41616
mp 38750 38837 41617
* 0 17
= 41619 1
* 0 549
* 0 720
= 41622 11994
= 246 2385
imp 41624 89
all 41625
imp 41626 89
imp 41627 9068
= 26443 0
imp 26468 23642
imp 41630 89
imp 41631 89
imp 3317 41632
imp 41633 89
imp 41634 89
imp 41629 41635
imp 41636 89
imp 41637 89
all 41638
imp 41639 89
imp 41640 89
all 41641
imp 41642 89
imp 41643 89
all 41644
imp 41645 89
imp 41646 89
all 41647
imp 41648 89
imp 22143 41649
imp 41650 89
imp 41628 41651
imp 41652 89
= 246 2092
imp 41654 89
all 41655
imp 41656 89
imp 41657 206
= 26576 0
imp 3317 26604
imp 41660 89
imp 41661 89
imp 41659 41662
imp 41663 89
imp 41664 89
all 41665
imp 41666 89
imp 41667 89
all 41668
imp 41669 89
imp 41670 89
all 41671
imp 41672 89
imp 41673 89
all 41674
imp 41675 89
imp 25115 41676
imp 41677 89
imp 41658 41678
imp 41679 89
imp 41680 206
imp 41657 41681
imp 255 206
= 25 0
imp 41684 89
all 41685
imp 41686 89
= 1968 0
imp 3317 2644
imp 41689 89
imp 41690 89
imp 41688 41691
imp 41692 89
imp 41693 89
all 41694
imp 41695 89
imp 41696 89
all 41697
imp 41698 89
imp 41699 89
all 41700
imp 41701 89
imp 41702 89
all 41703
imp 41704 89
imp 41687 41705
imp 41706 89
imp 41683 41707
imp 41708 89
imp 41709 206
imp 255 41710
all 41711
spec 2669 0 6562
spec 41712 2420 41713
spec 41682 720 41714
spec 250 1748 6562
mp 41627 41715 41716
mp 41653 41717 6562
subst 8893 720 0 41718 38156
refl 41621
law 41720
subst 41623 0 720 41719 41721
= 1 41622
spec 49 549 6562
subst 41723 41621 0 41724 41721
spec 49 5 6562
subst 41620 0 41621 41725 41726
subst 41620 41621 4900 41722 41727
* 0 142
+ 41729 17230
= 38840 41730
imp 41731 89
all 41732
imp 41733 89
imp 41734 89
all 41735
imp 41736 89
= 9819 1
* 3424 5
* 1746 17
= 41740 1
+ 9819 6083
+ 161 378
= 1 41743
= 41743 1
+ 6083 9819
+ 1142 1
+ 1 1142
= 41747 41748
spec 15 6083 6562
spec 41749 9819 41750
+ 6083 69
+ 1142 378
= 41753 41747
= 268 6020
spec 66 17 6562
spec 41755 5 41756
refl 41752
law 41758
subst 41754 69 9819 41757 41759
+ 1 378
= 41743 41761
spec 9464 5 9465
subst 41762 163 6083 41763 38839
subst 41745 41752 41746 41760 41764
subst 41745 41746 41742 41751 41765
subst 41744 38805 41742 41766 38839
* 3440 5
+ 127 142
* 41769 17
= 41770 1
+ 69 163
+ 378 161
= 41773 1
+ 9819 163
+ 1147 161
+ 1147 1
= 41776 41777
refl 41775
law 41779
subst 41778 163 6083 41763 41780
+ 1 161
= 41773 41782
refl 41772
law 41784
subst 41783 69 9819 41757 41785
subst 41774 41775 41742 41781 41786
* 41769 1
+ 268 907
= 41788 41789
+ 142 5
* 41791 1
+ 907 59
= 41792 41793
all 41794
spec 80 17 6562
spec 41795 127 41796
spec 41790 5 41797
subst 41771 41772 41742 41787 41798
= 41740 6336
spec 9303 17 9304
refl 41739
law 41802
subst 41800 3424 3440 41801 41803
subst 41741 41768 41742 41799 41804
subst 41741 41742 38805 41767 41805
= 9819 6336
= 14852 2385
imp 41808 89
all 41809
imp 41810 89
imp 41811 206
= 4403 1808
imp 41813 89
all 41814
imp 41815 89
= 26443 2420
imp 14897 26471
imp 41818 89
imp 41819 89
imp 41817 41820
imp 41821 89
imp 41822 89
all 41823
imp 41824 89
imp 41825 89
all 41826
imp 41827 89
imp 41828 89
all 41829
imp 41830 89
imp 41831 89
all 41832
imp 41833 89
imp 41816 41834
imp 41835 89
imp 41812 41836
imp 41837 89
= 16214 2092
imp 41839 89
all 41840
imp 41841 89
imp 41842 796
= 3872 1773
imp 41844 89
all 41845
imp 41846 89
= 26576 2385
imp 26601 2453
imp 41849 89
imp 41850 89
imp 16259 41851
imp 41852 89
imp 41853 89
imp 41848 41854
imp 41855 89
imp 41856 89
all 41857
imp 41858 89
imp 41859 89
all 41860
imp 41861 89
imp 41862 89
all 41863
imp 41864 89
imp 41865 89
all 41866
imp 41867 89
imp 41847 41868
imp 41869 89
imp 41843 41870
imp 41871 89
imp 41329 206
imp 7040 26604
imp 41874 89
imp 41875 89
imp 41335 41876
imp 41877 89
imp 41878 89
all 41879
imp 41880 89
imp 41881 89
all 41882
imp 41883 89
imp 41884 89
all 41885
imp 41886 89
imp 41887 89
all 41888
imp 41889 89
imp 41334 41890
imp 41891 89
imp 41873 41892
imp 41893 89
= 5 143
imp 41894 41895
imp 40713 41896
imp 41872 41897
= 17712 2055
imp 41899 89
all 41900
imp 41901 89
imp 41902 776
= 16916 1978
imp 41904 89
all 41905
imp 41906 89
= 26745 2092
imp 26770 3202
imp 41909 89
imp 41910 89
imp 17884 41911
imp 41912 89
imp 41913 89
imp 41908 41914
imp 41915 89
imp 41916 89
all 41917
imp 41918 89
imp 41919 89
all 41920
imp 41921 89
imp 41922 89
all 41923
imp 41924 89
imp 41925 89
all 41926
imp 41927 89
imp 41907 41928
imp 41929 89
imp 41903 41930
imp 41931 89
imp 41453 206
imp 7171 26773
imp 41934 89
imp 41935 89
imp 41459 41936
imp 41937 89
imp 41938 89
all 41939
imp 41940 89
imp 41941 89
all 41942
imp 41943 89
imp 41944 89
all 41945
imp 41946 89
imp 41947 89
all 41948
imp 41949 89
imp 41458 41950
imp 41951 89
imp 41933 41952
imp 41953 89
imp 41954 3414
imp 40782 41955
imp 41932 41956
all 41957
= 18200 3989
imp 41959 89
all 41960
imp 41961 89
imp 41962 776
= 17161 2420
imp 41964 89
all 41965
imp 41966 89
= 26883 2055
imp 18364 36849
imp 41969 89
imp 41970 89
imp 41968 41971
imp 41972 89
imp 41973 89
all 41974
imp 41975 89
imp 41976 89
all 41977
imp 41978 89
imp 41979 89
all 41980
imp 41981 89
imp 41982 89
all 41983
imp 41984 89
imp 41967 41985
imp 41986 89
imp 41963 41987
imp 41988 89
imp 41569 206
imp 5547 26911
imp 41991 89
imp 41992 89
imp 41575 41993
imp 41994 89
imp 41995 89
all 41996
imp 41997 89
imp 41998 89
all 41999
imp 42000 89
imp 42001 89
all 42002
imp 42003 89
imp 42004 89
all 42005
imp 42006 89
imp 41574 42007
imp 42008 89
imp 41990 42009
imp 42010 89
imp 42011 3414
imp 40848 42012
imp 41989 42013
all 42014
all 42015
imp 18795 776
imp 18836 3392
imp 42018 89
imp 42019 89
imp 18801 42020
imp 42021 89
imp 42022 89
all 42023
imp 42024 89
imp 42025 89
all 42026
imp 42027 89
imp 42028 89
all 42029
imp 42030 89
imp 42031 89
all 42032
imp 42033 89
imp 18800 42034
imp 42035 89
imp 42017 42036
imp 42037 89
imp 20763 3414
imp 5250 42039
imp 42038 42040
all 42041
all 42042
all 42043
spec 3421 542 6562
spec 42044 1748 42045
spec 42016 1 42046
spec 41958 127 42047
spec 41898 17 42048
imp 20101 796
imp 16259 22486
imp 42051 89
imp 42052 89
imp 20107 42053
imp 42054 89
imp 42055 89
all 42056
imp 42057 89
imp 42058 89
all 42059
imp 42060 89
imp 42061 89
all 42062
imp 42063 89
imp 42064 89
all 42065
imp 42066 89
imp 20106 42067
imp 42068 89
imp 42050 42069
imp 42070 89
refl 2420
law 42072
= 7 2092
imp 42074 89
all 42075
imp 42076 89
imp 42077 796
= 26576 142
imp 2193 41851
imp 42080 89
imp 42081 89
imp 42079 42082
imp 42083 89
imp 42084 89
all 42085
imp 42086 89
imp 42087 89
all 42088
imp 42089 89
imp 42090 89
all 42091
imp 42092 89
imp 42093 89
all 42094
imp 42095 89
imp 25377 42096
imp 42097 89
imp 42078 42098
imp 42099 89
subst 42100 2054 1606 6562 6562
subst 42071 2420 2420 42073 42101
mp 41838 42049 42102
mp 40679 42103 6562
mp 41216 42104 6562
refl 64
law 42106
subst 41807 1 3424 42105 42107
subst 41738 41739 38805 41806 42108
+ 17 16983
+ 0 16985
= 42110 42111
imp 42112 89
all 42113
imp 42114 89
imp 42115 89
all 42116
imp 42117 89
+ 127 17228
+ 0 17230
= 42119 42120
imp 42121 89
all 42122
imp 42123 89
imp 42124 89
all 42125
imp 42126 89
+ 378 17228
+ 41619 17230
= 42128 42129
imp 42130 89
all 42131
imp 42132 89
imp 42133 89
all 42134
imp 42135 89
imp 42127 42136
= 17692 38778
imp 42138 89
all 42139
imp 42140 89
imp 42141 89
all 42142
imp 42143 89
+ 161 17691
= 42145 17694
imp 42146 89
all 42147
imp 42148 89
imp 42149 89
all 42150
imp 42151 89
imp 42144 42152
all 42153
+ 161 18179
= 42155 18182
imp 42156 89
all 42157
imp 42158 89
imp 42159 89
all 42160
imp 42161 89
imp 38813 42162
all 42163
all 42164
spec 3502 2054 6562
spec 42165 1 42166
spec 42154 0 42167
spec 42137 5 42168
= 3941 5
imp 42170 89
all 42171
imp 42172 89
= 16985 5
imp 42174 89
all 42175
imp 42176 89
= 38840 42120
imp 42178 89
all 42179
imp 42180 89
imp 42181 89
all 42182
imp 42183 89
imp 42177 42184
spec 940 2054 6562
spec 42185 1 42186
= 17624 2092
imp 42188 89
all 42189
imp 42190 89
imp 42191 206
= 26576 3778
imp 17669 26604
imp 42194 89
imp 42195 89
imp 42193 42196
imp 42197 89
imp 42198 89
all 42199
imp 42200 89
imp 42201 89
all 42202
imp 42203 89
imp 42204 89
all 42205
imp 42206 89
imp 42207 89
all 42208
imp 42209 89
imp 40683 42210
imp 42211 89
imp 42192 42212
imp 42213 89
imp 42214 42177
= 2420 0
imp 42216 89
= 7 2046
imp 42218 89
all 42219
imp 42220 89
= 18112 17
imp 42222 89
all 42223
imp 42224 89
imp 42225 206
= 25 3759
imp 42227 89
all 42228
imp 42229 89
= 1968 3777
imp 18157 2644
imp 42232 89
imp 42233 89
imp 42231 42234
imp 42235 89
imp 42236 89
all 42237
imp 42238 89
imp 42239 89
all 42240
imp 42241 89
imp 42242 89
all 42243
imp 42244 89
imp 42245 89
all 42246
imp 42247 89
imp 42230 42248
imp 42249 89
imp 42226 42250
imp 42251 89
= 17230 5
imp 42253 89
all 42254
imp 42255 89
imp 42252 42256
all 42257
imp 42221 42258
imp 207 42259
imp 21204 42260
spec 3718 2054 6562
spec 42261 2420 42262
mp 20938 42263 6562
= 0 2420
spec 7887 2420 7888
mp 41627 42266 41716
= 1 2385
subst 42268 2420 0 6562 42073
mp 42265 42267 42269
intro 42270
mp 42217 42264 42271
mp 41177 42272 6562
spec 42215 1 42273
mp 38695 42274 6562
mp 42173 42187 42275
mp 42118 42169 42276
subst 41737 64 38805 42109 42277
subst 38768 25061 4900 41728 42278
mp 38742 41618 42279
mp 23127 6562 42280
intro 42281
gen 42282
mp 38697 38733 42283
intro 42284
dne 42285
mp 23076 6562 42286
intro 42287
gen 42288
mp 38663 38664 42289
intro 42290
dne 42291
mp 23029 6562 42292
intro 42293
gen 42294
mp 38638 38639 42295
intro 42296
dne 42297
mp 22982 6562 42298
intro 42299
gen 42300
mp 38608 38609 42301
intro 42302
dne 42303
mp 22935 6562 42304
intro 42305
gen 42306
mp 38502 38579 42307
intro 42308
dne 42309
mp 22776 6562 42310
intro 42311
gen 42312
mp 38351 38427 42313
intro 42314
dne 42315
mp 22580 6562 42316
intro 42317
gen 42318
mp 22564 22572 42319
intro 42320
dne 42321
intro 42322
intro 42323
intro 42324
intro 42325
intro 42326
intro 42327
intro 42328
gen 42329
gen 42330
gen 42331
gen 42332
gen 42333
gen 42334
gen 42335
mp 4205 38274 42336
intro 42337
= 25 17
imp 42339 89
all 42340
imp 42341 89
imp 3508 453
all 42343
imp 3678 1010
all 42345
imp 3703 3662
all 42347
imp 665 42348
imp 42346 42349
imp 1060 42350
imp 6379 42351
all 42352
spec 3711 5 6562
spec 42353 1 42354
spec 3709 5 42355
mp 1451 42356 6562
mp 409 42357 6562
+ 51 5
+ 42359 1
= 42360 127
imp 42361 89
all 42362
imp 42363 89
= 7 42359
imp 42365 89
all 42366
imp 42367 89
+ 51 17
= 184 42369
imp 42370 89
all 42371
imp 42372 89
+ 42369 1
= 42374 5
imp 42375 89
all 42376
imp 42377 89
imp 42378 201
imp 42373 42379
imp 123 13206
imp 2640 42381
all 42382
spec 140 208 6562
spec 42383 246 42384
spec 42380 17 42385
= 208 246
= 6 1
imp 42388 201
spec 125 208 6562
spec 42389 246 42390
+ 1 51
spec 15 1 6562
spec 14 51 42393
+ 5 51
= 1 42395
= 42395 1
s 14650
+ 5 0
s 42399
= 42400 208
add0 1
law 42402
refl 42398
law 42404
subst 42401 14650 1 42403 42405
addS 1 0
law 42407
subst 42397 42398 208 42406 42408
refl 42392
law 42410
subst 42396 42392 208 42409 42411
subst 42388 42392 246 42394 42412
mp 42387 42391 42413
mp 42368 42386 42414
= 19 127
imp 42416 89
all 42417
imp 42418 89
= 42360 18
imp 42420 89
all 42421
imp 42422 89
= 42374 3424
imp 42424 89
all 42425
imp 42426 89
+ 3424 1
= 42428 5
imp 42429 89
all 42430
imp 42431 89
imp 42432 42378
imp 42427 42433
+ 2958 1
= 42435 17
imp 42436 89
all 42437
imp 42438 89
= 42435 5
imp 42440 89
all 42441
imp 42442 89
imp 123 42443
imp 42439 42444
all 42445
spec 140 246 6562
spec 42446 8 42447
spec 42434 17 42448
= 42374 150
imp 42450 89
all 42451
imp 42452 89
imp 123 42453
imp 523 42454
= 42374 41791
imp 42456 89
all 42457
imp 42458 89
imp 123 42459
imp 389 42460
all 42461
all 42455
all 42463
spec 159 51 6562
spec 42464 5 42465
spec 42462 1 42466
spec 42455 1 42467
mp 796 6562 7455
intro 42469
mp 6777 6789 42470
mp 255 42468 42471
spec 107 1 6562
mp 107 42472 42473
mp 42423 42449 42474
imp 36159 42432
spec 125 8 6562
spec 42476 17 42477
mp 3504 6562 6562
intro 42479
intro 42480
mp 3507 6562 42481
intro 42482
dne 42483
= 25 183
imp 42485 89
all 42486
imp 42487 89
= 128 313
imp 42489 89
all 42490
imp 42491 89
imp 13206 136
imp 42492 42493
imp 123 665
imp 3633 42495
all 42496
spec 140 5 6562
spec 42497 6 42498
spec 42494 17 42499
spec 117 5 6562
mp 42488 42500 42501
mp 1557 42502 6562
mp 405 42484 42503
mp 216 42478 42504
mp 42419 42475 42505
mp 42364 42415 42506
intro 42507
gen 42508
mp 42344 42358 42509
spec 107 5 6562
mp 42342 42510 42511
intro 42512
intro 42513
intro 42514
gen 42515
gen 42516
mp 3719 42338 42517
intro 42518
imp 147 129
imp 2675 206
imp 42521 89
imp 42520 42522
imp 42523 89
imp 42524 89
all 42525
imp 6473 291
imp 3633 206
imp 42528 89
imp 42527 42529
imp 42530 89
imp 42531 89
all 42532
imp 42533 89
spec 3512 5 6562
spec 42534 17 42535
imp 2816 796
= 2376 542
imp 2005 2456
imp 42539 89
imp 42540 89
imp 42538 42541
imp 42542 89
imp 42543 89
all 42544
imp 42545 89
imp 42546 89
all 42547
imp 42548 89
imp 42549 89
all 42550
imp 42551 89
imp 42552 89
all 42553
imp 42554 89
imp 147 42555
imp 42556 89
imp 42537 42557
imp 42558 89
= 3287 127
imp 42560 89
all 42561
imp 42562 89
= 1772 542
imp 42564 89
all 42565
imp 42566 89
= 2039 142
imp 42568 89
all 42569
imp 42570 89
= 41791 127
imp 2486 206
= 3287 142
imp 42574 89
all 42575
imp 42576 89
= 3292 549
imp 2701 3344
imp 42579 89
imp 42580 89
imp 42578 42581
imp 42582 89
imp 42583 89
all 42584
imp 42585 89
imp 42586 89
all 42587
imp 42588 89
imp 42589 89
all 42590
imp 42591 89
imp 42592 89
all 42593
imp 42594 89
imp 42577 42595
imp 42596 89
imp 42573 42597
imp 42598 89
imp 42599 6450
imp 42572 42600
imp 42571 42601
imp 713 42602
imp 42567 42603
imp 4269 42604
= 695 549
imp 42606 89
all 42607
imp 42608 89
= 7209 17
imp 42610 89
all 42611
imp 42612 89
+ 394 17
= 42614 5
imp 713 206
= 2039 17
imp 42617 89
all 42618
imp 42619 89
= 2044 394
imp 1800 10216
imp 42622 89
imp 42623 89
imp 42621 42624
imp 42625 89
imp 42626 89
all 42627
imp 42628 89
imp 42629 89
all 42630
imp 42631 89
imp 42632 89
all 42633
imp 42634 89
imp 42635 89
all 42636
imp 42637 89
imp 42620 42638
imp 42639 89
imp 42616 42640
imp 42641 89
imp 42642 7196
imp 42615 42643
imp 42613 42644
imp 42609 42645
imp 3092 42646
imp 3734 42647
all 42648
= 7673 17
imp 42650 89
all 42651
imp 42652 89
+ 542 17
= 42654 5
imp 1657 206
= 12029 394
imp 1800 14126
imp 42658 89
imp 42659 89
imp 42657 42660
imp 42661 89
imp 42662 89
all 42663
imp 42664 89
imp 42665 89
all 42666
imp 42667 89
imp 42668 89
all 42669
imp 42670 89
imp 42671 89
all 42672
imp 42673 89
imp 42613 42674
imp 42675 89
imp 42656 42676
imp 42677 89
imp 42678 7282
imp 42655 42679
imp 42653 42680
imp 7350 42681
imp 14936 42682
imp 8738 42683
all 42684
all 42685
= 695 1540
imp 42687 89
all 42688
imp 42689 89
= 7745 17
imp 42691 89
all 42692
imp 42693 89
imp 3658 7794
imp 3628 42695
imp 42694 42696
imp 42690 42697
imp 14007 42698
imp 8899 42699
all 42700
all 42701
all 42702
spec 3672 142 6562
spec 42703 127 42704
spec 42686 1 42705
spec 42649 17 42706
spec 42605 5 42707
mp 3623 42708 6562
mp 2486 42709 6562
imp 42577 144
imp 2375 206
imp 42712 89
imp 42711 42713
imp 42714 89
imp 42715 20135
spec 42716 1 6562
mp 42524 42717 6562
mp 1010 42710 42718
mp 42563 42719 6562
mp 42520 6562 6562
intro 42721
intro 42722
mp 42523 6562 42723
intro 42724
dne 42725
= 143 591
imp 42727 89
all 42728
imp 42729 89
= 3287 593
imp 42731 89
all 42732
imp 42733 89
imp 9279 9383
imp 42734 42735
imp 123 6798
imp 42620 42737
all 42738
spec 140 127 6562
spec 42739 313 42740
spec 42736 17 42741
spec 117 127 6562
mp 42730 42742 42743
imp 6798 9279
imp 42567 42745
spec 9288 142 9291
spec 42746 17 42747
mp 2486 42748 6562
mp 42563 42749 6562
mp 1379 42744 42750
mp 147 42726 42751
mp 129 42720 42752
mp 42559 42753 6562
mp 6348 6562 42754
intro 42755
gen 42756
mp 42526 42536 42757
intro 42758
dne 42759
intro 42760
gen 42761
intro 42762
intro 42763
intro 42764
intro 42765
gen 42766
gen 42767
gen 42768
mp 3712 42519 42769
intro 42770
imp 2312 89
all 42772
spec 1966 5 6562
imp 1771 7642
imp 42775 89
imp 42776 89
imp 1493 42777
imp 42778 89
imp 42779 89
all 42780
imp 42781 89
imp 42782 89
all 42783
imp 42784 89
imp 42785 89
all 42786
spec 1966 142 6562
= 3368 905
imp 42789 89
all 42790
imp 42791 89
imp 42792 9000
imp 9000 42792
imp 42794 89
imp 42793 42795
imp 8731 1164
all 42797
= 59 17451
imp 42799 89
all 42800
imp 42801 89
imp 42802 398
imp 398 42802
imp 42804 89
imp 42803 42805
imp 42806 89
imp 1189 42807
= 59 34233
imp 42809 89
all 42810
imp 42811 89
imp 42812 1127
imp 1127 42812
imp 42814 89
imp 42813 42815
imp 42816 89
imp 1189 42817
all 42818
spec 1201 127 6562
spec 42819 1 42820
spec 42808 549 42821
spec 196 542 6562
= 7745 549
imp 42824 89
all 42825
imp 42826 89
= 2032 1540
imp 42828 89
all 42829
imp 42830 89
= 7809 5
imp 42832 89
all 42833
imp 42834 89
imp 42835 22477
imp 27130 42836
imp 123 21465
imp 7130 42838
all 42839
spec 140 1606 6562
spec 42840 720 42841
spec 42837 542 42842
mp 42831 42843 6562
imp 2419 9029
imp 42845 89
imp 42846 89
imp 1493 42847
imp 42848 89
imp 42849 89
all 42850
imp 42851 89
imp 42852 89
all 42853
imp 42854 89
= 7809 720
imp 42856 89
all 42857
imp 42858 89
imp 7858 42859
imp 42855 42860
= 4213 5
imp 42862 89
all 42863
imp 42864 89
= 9109 17
imp 42866 89
all 42867
imp 42868 89
imp 42865 42869
imp 1930 42870
all 42871
spec 3527 720 6562
mp 8899 42873 6562
spec 42872 542 42874
spec 42861 5 42875
mp 2725 42876 6562
mp 9051 42877 6562
mp 42827 42844 42878
mp 36333 42823 42879
intro 42880
mp 8896 6562 6562
intro 42882
intro 42883
mp 8898 6562 42884
intro 42885
dne 42886
spec 8895 1 42887
mp 8731 42888 6562
mp 1221 42889 6562
subst 446 1 720 42890 6562
mp 9051 42881 42891
intro 42892
dne 42893
intro 42894
intro 42895
gen 42896
mp 42798 42822 42897
mp 42793 6562 6562
intro 42899
intro 42900
mp 42796 42898 42901
intro 42902
dne 42903
* 905 17
= 3368 42905
imp 42906 89
all 42907
imp 42908 89
imp 42909 42792
imp 42792 42909
imp 42911 89
imp 42910 42912
imp 8731 1187
all 42914
* 17451 127
= 59 42916
imp 42917 89
all 42918
imp 42919 89
imp 42920 42802
imp 42802 42920
imp 42922 89
imp 42921 42923
imp 42924 89
imp 1205 42925
* 542 127
* 42927 17
= 59 42928
imp 42929 89
all 42930
imp 42931 89
= 59 42927
imp 42933 89
all 42934
imp 42935 89
imp 42932 42936
imp 42936 42932
imp 42938 89
imp 42937 42939
imp 42940 89
imp 1189 42941
all 42942
spec 1201 268 6562
spec 42943 5 42944
spec 42926 549 42945
= 5054 127
imp 42947 89
all 42948
imp 42949 89
spec 196 549 6562
= 7745 720
imp 42952 89
all 42953
imp 42954 89
imp 42835 21465
imp 15321 42956
spec 29435 720 29436
spec 42957 549 42958
mp 15126 42959 6562
= 695 2387
imp 42961 89
all 42962
imp 42963 89
+ 2392 127
= 17 42965
imp 42966 89
all 42967
imp 42968 89
imp 42969 89
imp 42964 42970
imp 42971 89
imp 42972 89
imp 2384 42973
imp 42974 89
imp 42975 89
imp 1493 42976
imp 42977 89
imp 42978 89
all 42979
imp 42980 89
imp 42981 89
all 42982
imp 42983 89
= 7809 1540
imp 42985 89
all 42986
imp 42987 89
imp 7858 42988
imp 42984 42989
spec 42872 549 42874
spec 42990 17 42991
mp 2701 42992 6562
mp 42950 42993 6562
mp 42955 42960 42994
mp 36389 42951 42995
intro 42996
subst 527 1 720 42890 6562
mp 42950 42997 42998
intro 42999
dne 43000
intro 43001
intro 43002
gen 43003
mp 42915 42946 43004
mp 42910 6562 6562
intro 43006
intro 43007
mp 42913 43005 43008
intro 43009
dne 43010
* 59 127
* 268 5
* 69 142
= 43014 1
* 1 6083
= 1 42905
= 42905 1
* 6020 5
* 27210 17
= 43020 1
* 1 163
* 5 161
= 43023 59
refl 43022
law 43025
subst 43024 163 6083 41763 43026
* 27210 1
* 5 907
= 43028 43029
spec 86 1 6562
spec 85 127 43031
spec 43030 5 43032
subst 43021 43022 43016 43027 43033
= 42905 6336
spec 9464 1 9465
refl 43013
law 43037
subst 43035 268 6020 43036 43038
subst 43018 43019 43016 43034 43039
subst 43017 43013 43016 43040 43038
* 64 127
* 9819 1
* 5 70
= 43043 43044
spec 85 5 43031
spec 43045 127 43046
= 43014 8989
= 70 6336
spec 66 5 6562
spec 43049 1 43050
refl 43012
law 43052
subst 43048 59 64 43051 43053
subst 43015 43042 43016 43047 43054
subst 43015 43016 43013 43041 43055
= 1 43014
= 23132 142
imp 9217 1054
= 7209 394
imp 43060 89
all 43061
imp 43062 89
= 12029 720
imp 2412 25730
imp 43065 89
imp 43066 89
imp 43064 43067
imp 43068 89
imp 43069 89
all 43070
imp 43071 89
imp 43072 89
all 43073
imp 43074 89
imp 43075 89
all 43076
imp 43077 89
imp 43078 89
all 43079
imp 43080 89
imp 43063 43081
imp 43082 89
imp 43059 43083
imp 43084 89
imp 4895 2037
= 7673 542
imp 43087 89
all 43088
imp 43089 89
= 12113 1540
imp 3260 36398
imp 43092 89
imp 43093 89
imp 43091 43094
imp 43095 89
imp 43096 89
all 43097
imp 43098 89
imp 43099 89
all 43100
imp 43101 89
imp 43102 89
all 43103
imp 43104 89
imp 43105 89
all 43106
imp 43107 89
imp 43090 43108
imp 43109 89
imp 43086 43110
imp 43111 89
= 23167 394
= 3088 1775
imp 43114 89
all 43115
imp 43116 89
+ 1780 542
= 17 43118
imp 43119 89
all 43120
imp 43121 89
imp 43122 89
imp 43117 43123
imp 43124 89
imp 43125 89
imp 1771 43126
imp 43127 89
imp 43128 89
imp 1493 43129
imp 43130 89
imp 43131 89
all 43132
imp 43133 89
imp 43134 89
all 43135
imp 43136 89
imp 1977 7711
imp 43138 89
imp 43139 89
imp 1493 43140
imp 43141 89
imp 43142 89
all 43143
imp 43144 89
imp 43145 89
all 43146
imp 43147 89
* 70 142
= 43149 127
imp 43148 43150
imp 2701 43151
imp 43137 43152
imp 43113 43153
imp 43112 43154
imp 42831 6907
= 12224 1748
imp 12249 17815
imp 43158 89
imp 43159 89
imp 2082 43160
imp 43161 89
imp 43162 89
imp 43157 43163
imp 43164 89
imp 43165 89
all 43166
imp 43167 89
imp 43168 89
all 43169
imp 43170 89
imp 43171 89
all 43172
imp 43173 89
imp 43174 89
all 43175
imp 43176 89
imp 42827 43177
imp 43178 89
imp 43156 43179
imp 43180 89
= 23203 542
= 2032 1980
imp 43183 89
all 43184
imp 43185 89
+ 1985 549
= 17 43187
imp 43188 89
all 43189
imp 43190 89
imp 43191 89
imp 43186 43192
imp 43193 89
imp 43194 89
imp 1977 43195
imp 43196 89
imp 43197 89
imp 1493 43198
imp 43199 89
imp 43200 89
all 43201
imp 43202 89
imp 43203 89
all 43204
imp 43205 89
= 2448 142
imp 42855 43207
imp 3341 43208
imp 43206 43209
imp 43182 43210
imp 43181 43211
all 43212
imp 27130 6946
= 12417 1970
imp 12442 25834
imp 43216 89
imp 43217 89
imp 7040 43218
imp 43219 89
imp 43220 89
imp 43215 43221
imp 43222 89
imp 43223 89
all 43224
imp 43225 89
imp 43226 89
all 43227
imp 43228 89
imp 43229 89
all 43230
imp 43231 89
imp 43232 89
all 43233
imp 43234 89
imp 42859 43235
imp 43236 89
imp 43214 43237
imp 43238 89
= 34268 549
imp 42984 3198
imp 2119 43241
imp 2701 43242
imp 43240 43243
imp 43239 43244
all 43245
all 43246
imp 28920 7077
= 9109 1540
imp 43249 89
all 43250
imp 43251 89
= 25761 2091
imp 25786 25442
imp 43254 89
imp 43255 89
imp 7171 43256
imp 43257 89
imp 43258 89
imp 43253 43259
imp 43260 89
imp 43261 89
all 43262
imp 43263 89
imp 43264 89
all 43265
imp 43266 89
imp 43267 89
all 43268
imp 43269 89
imp 43270 89
all 43271
imp 43272 89
imp 43252 43273
imp 43274 89
imp 43248 43275
imp 43276 89
imp 1869 10817
imp 12054 43278
imp 2412 43279
imp 43064 43280
imp 43277 43281
all 43282
all 43283
all 43284
imp 5432 2037
= 24865 1748
imp 43287 89
all 43288
imp 43289 89
= 25902 2054
imp 5547 40692
imp 43292 89
imp 43293 89
imp 43291 43294
imp 43295 89
imp 43296 89
all 43297
imp 43298 89
imp 43299 89
all 43300
imp 43301 89
imp 43302 89
all 43303
imp 43304 89
imp 43305 89
all 43306
imp 43307 89
imp 43290 43308
imp 43309 89
imp 43286 43310
imp 43311 89
imp 12138 2353
imp 3260 43313
imp 43091 43314
imp 43312 43315
all 43316
all 43317
all 43318
all 43319
imp 25296 2037
imp 4448 2128
imp 43322 89
imp 43323 89
imp 25302 43324
imp 43325 89
imp 43326 89
all 43327
imp 43328 89
imp 43329 89
all 43330
imp 43331 89
imp 43332 89
all 43333
imp 43334 89
imp 43335 89
all 43336
imp 43337 89
imp 25301 43338
imp 43339 89
imp 43321 43340
imp 43341 89
imp 2082 2354
imp 6879 43343
imp 43342 43344
all 43345
all 43346
all 43347
all 43348
all 43349
spec 2363 142 6562
spec 43350 542 43351
spec 43320 127 43352
spec 43285 394 43353
spec 43247 17 43354
spec 43213 5 43355
spec 43155 1 43356
mp 43085 43357 6562
mp 43058 43358 6562
mp 2193 43359 6562
mp 2725 43360 6562
mp 42785 43361 6562
subst 43057 43012 17 43362 43053
imp 42785 7794
= 7673 394
imp 43365 89
all 43366
imp 43367 89
= 7745 5
imp 43369 89
all 43370
imp 43371 89
imp 1930 7858
all 43373
imp 43372 43374
imp 14003 43375
spec 3611 549 6562
spec 43376 142 43377
spec 7305 549 7310
mp 7303 43379 9246
mp 7731 6562 6562
intro 43381
intro 43382
mp 8737 6562 43383
intro 43384
dne 43385
mp 7731 43380 43386
mp 13881 43378 43387
mp 43368 43388 6562
spec 43364 17 43389
mp 2193 43390 6562
subst 7794 17 43012 43363 43391
subst 7794 43012 43013 43056 43392
mp 42909 43011 43393
mp 42792 42904 43394
mp 9000 6562 43395
intro 43396
gen 43397
mp 42787 42788 43398
intro 43399
dne 43400
mp 7624 6562 43401
intro 43402
gen 43403
mp 42787 42788 43404
intro 43405
dne 43406
mp 9537 6562 43407
intro 43408
gen 43409
mp 42773 42774 43410
intro 43411
dne 43412
intro 43413
intro 43414
intro 43415
intro 43416
intro 43417
intro 43418
gen 43419
gen 43420
gen 43421
gen 43422
gen 43423
mp 3673 42771 43424
intro 43425
imp 1869 89
all 43427
spec 1966 17 6562
= 907 17
imp 43430 89
all 43431
imp 43432 89
imp 868 3662
imp 6348 43434
imp 868 6450
imp 9537 43436
all 43437
spec 1099 127 6562
spec 43438 1 43439
spec 43435 5 43440
imp 1807 6963
imp 43442 89
imp 43443 89
imp 1493 43444
imp 43445 89
imp 43446 89
all 43447
imp 43448 89
imp 43449 89
all 43450
imp 43451 89
imp 43452 3662
imp 3285 43453
spec 3531 127 6562
spec 43454 1 43455
mp 389 43456 6562
mp 1869 43457 6562
mp 1718 43441 43458
imp 1869 868
imp 1835 43460
imp 43452 868
imp 2029 43462
all 43463
imp 2725 3600
all 43465
all 43466
imp 9383 43467
spec 3605 127 6562
spec 43468 17 43469
mp 147 43470 6562
spec 43464 1 43471
spec 43461 5 43472
mp 1869 43473 6562
mp 2347 43474 6562
mp 298 43459 43475
mp 43433 6562 43476
intro 43477
gen 43478
mp 43428 43429 43479
intro 43480
dne 43481
intro 43482
gen 43483
intro 43484
intro 43485
gen 43486
gen 43487
mp 3612 43426 43488
intro 43489
+ 1540 394
= 184 43491
imp 43492 89
all 43493
imp 43494 89
imp 43495 1768
all 43496
all 43497
s 2376
* 43499 5
s 43500
= 592 43501
imp 43502 89
all 43503
imp 43504 89
* 1 43501
+ 43506 142
= 17 43507
imp 43508 89
all 43509
imp 43510 89
imp 43511 89
imp 43505 43512
imp 43513 89
imp 43514 89
imp 43498 43515
imp 43516 89
imp 43517 89
imp 1493 43518
imp 43519 89
imp 43520 89
all 43521
imp 43522 89
imp 43523 89
all 43524
imp 43525 89
+ 1748 542
= 184 43527
imp 43528 89
all 43529
imp 43530 89
imp 43531 1768
all 43532
all 43533
s 27319
* 43535 5
s 43536
= 695 43537
imp 43538 89
all 43539
imp 43540 89
* 1 43537
+ 43542 127
= 17 43543
imp 43544 89
all 43545
imp 43546 89
imp 43547 89
imp 43541 43548
imp 43549 89
imp 43550 89
imp 43534 43551
imp 43552 89
imp 43553 89
imp 1493 43554
imp 43555 89
imp 43556 89
all 43557
imp 43558 89
imp 43559 89
all 43560
imp 43561 89
imp 43562 1718
+ 1970 542
= 184 43564
imp 43565 89
all 43566
imp 43567 89
imp 43568 1768
all 43569
all 43570
s 23239
* 43572 5
s 43573
= 695 43574
imp 43575 89
all 43576
imp 43577 89
* 1 43574
+ 43579 127
= 17 43580
imp 43581 89
all 43582
imp 43583 89
imp 43584 89
imp 43578 43585
imp 43586 89
imp 43587 89
imp 43571 43588
imp 43589 89
imp 43590 89
imp 1493 43591
imp 43592 89
imp 43593 89
all 43594
imp 43595 89
imp 43596 89
all 43597
imp 43598 89
imp 43599 3662
all 43600
+ 2091 542
= 184 43602
imp 43603 89
all 43604
imp 43605 89
imp 43606 1768
all 43607
all 43608
s 34301
* 43610 5
s 43611
= 695 43612
imp 43613 89
all 43614
imp 43615 89
* 1 43612
+ 43617 127
= 17 43618
imp 43619 89
all 43620
imp 43621 89
imp 43622 89
imp 43616 43623
imp 43624 89
imp 43625 89
imp 43609 43626
imp 43627 89
imp 43628 89
imp 1493 43629
imp 43630 89
imp 43631 89
all 43632
imp 43633 89
imp 43634 89
all 43635
imp 43636 89
imp 43637 845
all 43638
all 43639
imp 42785 43640
spec 3574 142 6562
spec 43641 17 43642
mp 2193 43643 6562
spec 43601 1 43644
spec 43563 5 43645
imp 541 1768
all 43647
all 43648
= 1772 6515
imp 43650 89
all 43651
imp 43652 89
+ 6520 394
= 17 43654
imp 43655 89
all 43656
imp 43657 89
imp 43658 89
imp 43653 43659
imp 43660 89
imp 43661 89
imp 43649 43662
imp 43663 89
imp 43664 89
imp 1493 43665
imp 43666 89
imp 43667 89
all 43668
imp 43669 89
imp 43670 89
all 43671
imp 43672 89
= 1 505
refl 143
law 43675
subst 43674 143 127 6562 43676
subst 43673 127 143 43677 6562
mp 43526 43646 43678
mp 272 6562 43679
intro 43680
gen 43681
mp 146 6562 43682
intro 43683
dne 43684
intro 43685
intro 43686
gen 43687
gen 43688
intro 43689
gen 43690
gen 43691
mp 3606 43490 43692
intro 43693
+ 720 1606
= 184 43695
imp 43696 89
all 43697
imp 43698 89
imp 43699 1768
all 43700
all 43701
+ 542 591
s 43703
* 43704 5
s 43705
= 695 43706
imp 43707 89
all 43708
imp 43709 89
* 1 43706
+ 43711 127
= 17 43712
imp 43713 89
all 43714
imp 43715 89
imp 43716 89
imp 43710 43717
imp 43718 89
imp 43719 89
imp 43702 43720
imp 43721 89
imp 43722 89
imp 1493 43723
imp 43724 89
imp 43725 89
all 43726
imp 43727 89
imp 43728 89
all 43729
imp 43730 89
imp 43731 845
all 43732
imp 3571 43733
all 43734
= 184 28469
imp 43736 89
all 43737
imp 43738 89
imp 43739 1768
all 43740
all 43741
* 24652 5
s 43743
= 695 43744
imp 43745 89
all 43746
imp 43747 89
* 1 43744
+ 43749 127
= 17 43750
imp 43751 89
all 43752
imp 43753 89
imp 43754 89
imp 43748 43755
imp 43756 89
imp 43757 89
imp 43742 43758
imp 43759 89
imp 43760 89
imp 1493 43761
imp 43762 89
imp 43763 89
all 43764
imp 43765 89
imp 43766 89
all 43767
imp 43768 89
imp 43769 868
all 43770
ind 3571
imp 1017 845
spec 1161 5 6562
spec 43773 1 43774
imp 1842 6122
imp 43776 89
imp 43777 89
imp 1493 43778
imp 43779 89
imp 43780 89
all 43781
imp 43782 89
imp 43783 89
all 43784
imp 43785 89
imp 1869 1017
imp 43786 43787
imp 43452 119
imp 1835 43789
all 43790
spec 2351 17 6562
spec 43791 5 43792
spec 43788 1 43793
mp 2347 43794 6562
imp 43649 6856
imp 43796 89
imp 43797 89
imp 1493 43798
imp 43799 89
imp 43800 89
all 43801
imp 43802 89
imp 43803 89
all 43804
imp 43805 89
+ 17 0
add0 17
law 43808
subst 43806 43807 17 43809 6562
mp 2312 43795 43810
mp 119 43775 43811
intro 43812
gen 43813
mp 43771 43772 43814
+ 1540 549
= 184 43816
imp 43817 89
all 43818
imp 43819 89
imp 43820 1768
all 43821
all 43822
+ 549 394
s 43824
* 43825 5
s 43826
= 695 43827
imp 43828 89
all 43829
imp 43830 89
* 1 43827
+ 43832 127
= 17 43833
imp 43834 89
all 43835
imp 43836 89
imp 43837 89
imp 43831 43838
imp 43839 89
imp 43840 89
imp 43823 43841
imp 43842 89
imp 43843 89
imp 1493 43844
imp 43845 89
imp 43846 89
all 43847
imp 43848 89
imp 43849 89
all 43850
imp 43851 89
s 148
* 43853 1
= 5 43854
imp 43855 89
imp 43852 43856
imp 43857 89
imp 43858 89
all 43859
s 3533
= 184 43861
imp 43862 89
all 43863
imp 43864 89
imp 43865 1768
all 43866
all 43867
s 3542
* 43869 5
s 43870
= 695 43871
imp 43872 89
all 43873
imp 43874 89
* 1 43871
+ 43876 127
= 17 43877
imp 43878 89
all 43879
imp 43880 89
imp 43881 89
imp 43875 43882
imp 43883 89
imp 43884 89
imp 43868 43885
imp 43886 89
imp 43887 89
imp 1493 43888
imp 43889 89
imp 43890 89
all 43891
imp 43892 89
imp 43893 89
all 43894
imp 43895 89
s 43816
= 184 43897
imp 43898 89
all 43899
imp 43900 89
imp 43901 1768
all 43902
all 43903
s 43825
* 43905 5
s 43906
= 695 43907
imp 43908 89
all 43909
imp 43910 89
* 1 43907
+ 43912 127
= 17 43913
imp 43914 89
all 43915
imp 43916 89
imp 43917 89
imp 43911 43918
imp 43919 89
imp 43920 89
imp 43904 43921
imp 43922 89
imp 43923 89
imp 1493 43924
imp 43925 89
imp 43926 89
all 43927
imp 43928 89
imp 43929 89
all 43930
imp 43931 89
+ 1748 720
= 184 43933
imp 43934 89
all 43935
imp 43936 89
imp 43937 1768
all 43938
all 43939
* 43861 5
s 43941
= 695 43942
imp 43943 89
all 43944
imp 43945 89
* 1 43942
+ 43947 127
= 17 43948
imp 43949 89
all 43950
imp 43951 89
imp 43952 89
imp 43946 43953
imp 43954 89
imp 43955 89
imp 43940 43956
imp 43957 89
imp 43958 89
imp 1493 43959
imp 43960 89
imp 43961 89
all 43962
imp 43963 89
imp 43964 89
all 43965
imp 43966 89
s 1968
* 43968 1
= 5 43969
imp 43970 89
imp 43967 43971
imp 43972 89
imp 43973 89
all 43974
imp 43975 89
imp 43932 43976
spec 2322 150 6562
spec 43977 1 43978
+ 127 6
s 150
+ 142 183
= 43982 1
+ 5 127
+ 51 43984
= 1 43853
= 43853 1
+ 43984 51
+ 3438 51
= 43989 1
+ 5 2958
+ 17 246
+ 51 25
= 43992 43993
+ 127 8
+ 5 128
= 43995 43996
all 43997
spec 34 5 6562
spec 43998 51 43999
spec 43994 127 44000
+ 5 9301
+ 17 9306
= 44003 25
refl 44002
law 44005
subst 44004 9301 2958 9305 44006
+ 3438 1
+ 17 143
= 44008 44009
= 174 43995
all 44011
spec 23 5 6562
spec 44012 127 44013
spec 44010 51 44014
subst 43990 44002 43991 44007 44015
subst 43990 43991 43985 44001 44016
s 43984
= 1 43989
+ 43984 0
s 44020
+ 3438 0
s 44022
= 44023 208
add0 43984
law 44025
refl 44021
law 44027
subst 44024 44020 43984 44026 44028
addS 43984 0
law 44030
subst 43990 44021 44018 44029 44031
refl 43988
law 44033
subst 44019 43988 44018 44032 44034
= 43853 208
spec 9303 5 9304
refl 43981
law 44038
subst 44036 150 43984 44037 44039
subst 43987 44018 43988 44035 44040
subst 43987 43988 43985 44017 44041
subst 43986 43981 43985 44042 44039
+ 127 42359
+ 142 42369
= 44045 1
+ 51 150
+ 51 148
= 44048 246
refl 44047
law 44050
subst 44049 150 43984 44037 44051
+ 142 246
+ 51 143
= 44053 44054
+ 394 8
+ 5 3287
= 44056 44057
all 44058
spec 34 127 6562
spec 44059 51 44060
spec 44055 5 44061
subst 44046 44047 43985 44052 44062
= 43982 143
= 183 1
spec 28763 51 28764
+ 17 51
= 1 44067
= 44067 1
s 43807
= 44070 208
add0 5
law 44072
refl 42400
law 44074
subst 44071 42399 5 44073 44075
addS 5 0
law 44077
subst 44069 42400 6 44076 44078
refl 42395
law 44080
subst 44068 42395 6 44079 44081
subst 44065 42395 42359 44066 44082
refl 43980
law 44084
subst 44064 6 42359 44083 44085
subst 43983 44044 43985 44063 44086
subst 43983 43985 43981 44043 44087
subst 43806 43980 43981 44088 6562
mp 43896 43979 44089
subst 797 5 43854 6562 9788
* 1 43853
* 5 43968
= 44093 1
+ 6336 8989
+ 1 44095
* 43968 5
= 1 44097
= 44097 1
+ 51 3438
* 44100 1
+ 127 394
+ 51 44102
* 44103 5
= 44104 1
* 3438 1
+ 55 44106
* 44102 5
+ 1479 44108
= 44109 1
+ 1 44106
+ 5 44108
= 44112 8
= 44108 1
+ 70 907
+ 163 872
= 44116 1
+ 6336 907
+ 6083 872
+ 6083 1
= 44119 44120
spec 14652 1 14653
refl 44118
law 44123
subst 44121 907 8989 44122 44124
+ 1 872
= 44116 44126
spec 41755 1 41756
refl 44115
law 44129
subst 44127 70 6336 44128 44130
subst 44117 44118 44095 44125 44131
* 44102 1
+ 268 874
= 44133 44134
spec 41795 142 41796
spec 44135 1 44136
subst 44114 44115 44095 44132 44137
refl 44111
law 44139
subst 44113 44106 44095 44138 44140
+ 1 44108
= 44109 44142
refl 44107
law 44144
subst 44143 55 1 13479 44145
subst 44110 44111 44096 44141 44146
* 44103 1
+ 55 44133
= 44148 44149
* 42359 1
+ 55 59
= 44151 44152
all 44153
spec 80 51 6562
spec 44154 3438 44155
spec 44150 1 44156
subst 44105 44107 44096 44147 44157
= 44097 64
= 43968 1
+ 44102 51
= 44161 1
+ 51 142
+ 17 44163
+ 127 246
+ 51 128
= 44165 44166
+ 142 8
+ 5 143
= 44168 44169
all 44170
spec 34 17 6562
spec 44171 51 44172
spec 44167 142 44173
+ 127 24644
= 44175 128
+ 1 394
= 3287 44177
spec 15 142 6562
spec 44178 51 44179
refl 44003
law 44181
subst 44176 9306 44163 44180 44182
+ 44102 1
+ 127 3287
= 44184 44185
+ 41791 1
= 44187 44168
all 44188
spec 23 17 6562
spec 44189 142 44190
spec 44186 51 44191
subst 44162 44003 44164 44183 44192
subst 44162 44164 44100 44174 44193
s 3438
= 1 44161
+ 44102 0
s 44197
= 44198 208
add0 3438
law 44200
refl 44023
law 44202
subst 44199 44022 3438 44201 44203
addS 3438 0
law 44205
subst 44162 44023 44195 44204 44206
refl 43989
law 44208
subst 44196 43989 44195 44207 44209
= 43968 208
spec 44178 17 44179
refl 43853
law 44213
subst 44211 148 3438 44212 44214
subst 44160 44195 43989 44210 44215
subst 44160 43989 44100 44194 44216
refl 43854
law 44218
subst 44159 43853 44100 44217 44219
subst 44099 44101 44096 44158 44220
subst 44098 43854 44096 44221 44219
* 1 44100
* 5 44103
= 44224 1
* 1 3438
+ 52 44226
* 5 44102
+ 33049 44228
= 44229 1
+ 1 44226
+ 5 44228
= 44232 8
* 5 128
+ 6083 59
= 44234 44235
spec 74 1 6562
spec 73 17 44237
spec 44236 142 44238
refl 44231
law 44240
subst 44233 44226 44095 44239 44241
+ 1 44228
= 44229 44243
spec 53 1 6562
refl 44227
law 44246
subst 44244 52 1 44245 44247
subst 44230 44231 44096 44242 44248
* 5 246
+ 33049 59
= 44250 44251
spec 73 51 44237
spec 44252 3438 44253
subst 44225 44227 44096 44249 44254
= 44093 59
refl 44092
law 44257
subst 44256 43853 44100 44217 44258
subst 44094 44223 44096 44255 44259
subst 44094 44096 43854 44222 44260
= 874 69
imp 44262 89
all 44263
imp 44264 89
imp 6348 44265
= 3456 69
imp 44267 89
all 44268
imp 44269 89
imp 9537 44270
all 44271
spec 279 127 6562
spec 44272 1 44273
spec 44266 43853 44274
imp 43967 3662
spec 44276 1 6562
mp 43852 44277 6562
mp 1718 44275 44278
subst 3662 44092 43854 44261 44279
subst 3662 43854 5 44091 44280
intro 44281
mp 43855 6562 6562
intro 44283
intro 44284
mp 43857 6562 44285
intro 44286
dne 44287
mp 43855 44282 44288
intro 44289
mp 43852 6562 6562
intro 44291
intro 44292
mp 43857 6562 44293
intro 44294
dne 44295
mp 43852 44290 44296
intro 44297
mp 43858 44298 6562
mp 43433 6562 44299
intro 44300
gen 44301
mp 43860 44090 44302
intro 44303
dne 44304
intro 44305
gen 44306
intro 44307
gen 44308
mp 43735 43815 44309
intro 44310
gen 44311
gen 44312
mp 3575 43694 44313
intro 44314
= 17 208
imp 44316 89
all 44317
spec 367 5 6562
mp 255 44319 6562
= 17 58
imp 44321 89
imp 1930 44322
imp 44323 89
imp 44324 89
all 44325
= 184 593
imp 44327 89
all 44328
imp 44329 89
imp 44330 1768
all 44331
all 44332
* 1341 5
s 44334
= 592 44335
imp 44336 89
all 44337
imp 44338 89
* 1 44335
+ 44340 142
= 17 44341
imp 44342 89
all 44343
imp 44344 89
imp 44345 89
imp 44339 44346
imp 44347 89
imp 44348 89
imp 44333 44349
imp 44350 89
imp 44351 89
imp 1493 44352
imp 44353 89
imp 44354 89
all 44355
imp 44356 89
imp 44357 89
all 44358
imp 44359 89
spec 2322 1 6562
spec 2321 5 44361
subst 43673 17 208 6562 6562
mp 44360 44362 44363
spec 930 1 6562
= 905 1
subst 777 17 58 6562 9434
= 905 64
refl 268
law 44369
subst 44368 127 6 6562 44370
subst 44366 58 17 44367 44371
mp 269 44365 44372
intro 44373
intro 44374
mp 44321 6562 6562
intro 44376
intro 44377
mp 44323 6562 44378
intro 44379
dne 44380
mp 44321 44375 44381
intro 44382
mp 1930 6562 6562
intro 44384
intro 44385
mp 44323 6562 44386
intro 44387
dne 44388
mp 1930 44383 44389
intro 44390
mp 44324 44391 6562
mp 932 6562 44392
intro 44393
gen 44394
mp 44326 44364 44395
intro 44396
dne 44397
mp 272 6562 44398
intro 44399
gen 44400
mp 44318 44320 44401
intro 44402
dne 44403
intro 44404
intro 44405
gen 44406
gen 44407
mp 3532 44315 44408
intro 44409
= 128 183
imp 44411 89
all 44412
imp 44413 89
imp 845 44414
imp 2298 44415
all 44416
imp 3525 44417
all 44418
imp 868 41687
imp 2272 44420
all 44421
ind 3525
= 70 51
imp 44424 89
all 44425
imp 44426 89
spec 3521 5 6562
mp 1451 44428 6562
spec 2273 1 6562
mp 2272 44430 6562
subst 845 1 51 44431 6562
mp 44427 44429 44432
intro 44433
dne 44434
intro 44435
intro 44436
gen 44437
mp 44422 44423 44438
imp 6052 1768
all 44440
all 44441
imp 44442 6071
imp 44443 89
imp 44444 89
imp 1493 44445
imp 44446 89
imp 44447 89
all 44448
imp 44449 89
imp 44450 89
all 44451
imp 44452 89
= 5 318
imp 44454 89
imp 1869 44455
imp 44456 89
imp 44457 89
all 44458
imp 44459 89
imp 44453 44460
spec 2322 5 6562
spec 44461 1 44462
mp 2298 44463 6562
= 143 313
imp 44465 89
all 44466
imp 44467 89
= 907 313
imp 44469 89
all 44470
imp 44471 89
imp 44472 89
imp 665 9383
imp 42577 44474
spec 42739 17 42740
spec 44475 183 44476
imp 3662 42577
imp 1869 44478
spec 44479 1 6562
mp 2312 44480 6562
= 907 6514
imp 44482 89
all 44483
imp 44484 89
imp 44485 1718
imp 1718 44485
imp 44487 89
imp 44486 44488
= 59 591
imp 44490 89
all 44491
imp 44492 89
imp 44493 1163
imp 398 44494
all 44495
= 59 593
imp 44497 89
all 44498
imp 44499 89
imp 44500 1163
imp 298 44501
all 44502
* 591 17
= 59 44504
imp 44505 89
all 44506
imp 44507 89
imp 44508 298
imp 298 44508
imp 44510 89
imp 44509 44511
imp 44512 89
imp 44503 44513
= 59 1606
imp 44515 89
all 44516
imp 44517 89
imp 44518 1163
imp 298 44519
all 44520
= 59 13016
imp 44522 89
all 44523
imp 44524 89
imp 44525 298
imp 298 44525
imp 44527 89
imp 44526 44528
imp 44529 89
imp 44521 44530
all 44531
spec 1213 183 6562
spec 44532 1 44533
spec 44514 127 44534
= 874 591
imp 44536 89
all 44537
imp 44538 89
mp 3620 6562 6562
intro 44540
intro 44541
mp 3622 6562 44542
intro 44543
dne 44544
spec 3619 1 44545
mp 398 44546 6562
mp 1221 44547 6562
subst 44500 1 142 44548 6562
mp 44539 6562 44549
intro 44550
dne 44551
intro 44552
intro 44553
gen 44554
mp 44496 44535 44555
mp 44486 6562 6562
intro 44557
intro 44558
mp 44489 44556 44559
intro 44560
dne 44561
subst 3662 5 2313 6562 6562
mp 44485 44562 44563
mp 1718 44481 44564
mp 147 44477 44565
spec 117 17 6562
mp 42492 44566 44567
mp 44468 6562 44568
intro 44569
= 183 0
imp 44571 89
imp 207 9383
imp 3662 44573
spec 1277 127 6562
spec 44574 183 44575
mp 44472 44576 6562
nz 17
law 44578
mp 44572 44577 44579
mp 44468 6562 44580
intro 44581
mp 44473 44570 44582
intro 44583
dne 44584
intro 44585
mp 2314 6562 6562
intro 44587
intro 44588
mp 2316 6562 44589
intro 44590
dne 44591
mp 2314 44586 44592
intro 44593
mp 2312 6562 6562
intro 44595
intro 44596
mp 2316 6562 44597
intro 44598
dne 44599
mp 2312 44594 44600
intro 44601
mp 2317 44602 6562
mp 44468 6562 44603
intro 44604
gen 44605
mp 2319 44464 44606
intro 44607
dne 44608
intro 44609
intro 44610
gen 44611
intro 44612
gen 44613
mp 44419 44439 44614
intro 44615
gen 44616
mp 3528 44410 44617
intro 44618
imp 1242 9418
spec 204 51 6562
spec 44620 1 44621
mp 1242 44622 14771
mp 9417 44623 9499
intro 44624
spec 3518 1 6562
mp 1174 44626 6562
mp 1163 44625 44627
intro 44628
intro 44629
gen 44630
mp 3522 44619 44631
intro 44632
spec 3516 1 6562
spec 3515 51 44634
mp 1174 44635 6562
spec 97 1 6562
mp 97 44636 44637
intro 44638
gen 44639
mp 3519 44633 44640
intro 44641
imp 294 1017
imp 136 44643
spec 229 5 6562
spec 44644 1 44645
imp 207 136
imp 845 44647
spec 1277 5 6562
spec 44648 1 44649
mp 868 44650 6562
mp 207 44651 6562
mp 123 44646 44652
spec 1277 1 6562
spec 1276 5 44654
mp 298 44655 6562
mp 1270 44656 6562
mp 219 44653 44657
mp 119 6562 44658
intro 44659
subst 797 5 0 6562 9788
subst 119 0 5 44661 6562
intro 44662
= 48 17
imp 44664 89
all 44665
imp 44666 89
spec 1268 5 6562
subst 446 1 0 6562 6562
mp 44667 44668 44669
mp 796 44663 44670
subst 1243 1 5 44671 9498
mp 119 6562 44672
intro 44673
mp 207 44660 44674
intro 44675
dne 44676
mp 119 6562 44677
intro 44678
subst 1243 1 0 6562 9498
subst 1017 0 1 44680 6562
intro 44681
spec 1268 1 6562
subst 298 5 0 6562 6562
mp 1267 44683 44684
mp 206 44682 44685
mp 119 6562 44686
intro 44687
mp 1270 44679 44688
intro 44689
dne 44690
intro 44691
intro 44692
gen 44693
gen 44694
mp 3517 44642 44695
intro 44696
imp 302 294
spec 221 5 6562
spec 44698 1 44699
mp 215 44700 6562
imp 2675 402
imp 147 206
imp 44703 89
imp 44702 44704
imp 44705 89
imp 44706 89
all 44707
imp 44708 89
spec 44707 1 6562
intro 6562
mp 3504 6562 44711
mp 132 6562 6562
intro 44713
dne 44714
intro 44715
mp 3505 44712 44716
intro 44717
mp 3508 44710 44718
intro 44719
mp 44709 6562 44720
intro 44721
gen 44722
mp 218 44701 44723
intro 44724
dne 44725
mp 3511 6562 44726
intro 44727
= 14650 5
imp 219 44729
imp 123 1744
imp 44731 89
imp 44730 44732
imp 44733 89
spec 3509 0 6562
= 42399 1
spec 229 1 6562
spec 228 5 44737
mp 219 44738 6562
mp 123 44739 6562
subst 44736 1 5 44740 42403
intro 44741
mp 44730 6562 44742
intro 7454
mp 44731 44743 44744
intro 44745
mp 44734 44735 44746
intro 44747
mp 3511 6562 44748
intro 44749
mp 215 44728 44750
intro 44751
dne 44752
gen 44753
gen 44754
mp 3513 44697 44755
intro 44756
+ 5862 3454
+ 1001 3456
= 44758 44759
imp 44760 89
all 44761
imp 44762 89
imp 44763 89
all 44764
imp 44765 89
+ 13621 4676
+ 4212 4678
= 44767 44768
imp 44769 89
all 44770
imp 44771 89
imp 44772 89
all 44773
imp 44774 89
* 542 378
+ 5862 44776
= 44777 44759
imp 44778 89
all 44779
imp 44780 89
spec 44773 69 6562
* 394 69
+ 161 44783
* 394 70
+ 378 44785
= 44784 44786
spec 44779 70 6562
= 44777 1
* 873 17
+ 394 34233
* 44791 127
= 44792 1
* 875 17
+ 142 3454
* 44795 127
= 44796 1
* 1 1137
+ 44798 1147
* 542 163
+ 1001 44800
= 1 44801
= 44801 1
+ 1147 44798
+ 1 9337
= 9338 44805
spec 15 1147 6562
spec 44806 44798 44807
+ 1147 44785
+ 9337 44800
= 44810 9338
= 44800 1
* 394 6336
* 542 6083
= 44814 1
* 1 17451
* 5 42927
= 44817 59
= 3456 10640
spec 66 394 6562
spec 44819 17 44820
refl 44816
law 44822
subst 44818 17451 1137 44821 44823
* 9767 17
* 3045 1
* 5 3456
= 44826 44827
spec 85 394 43031
spec 44828 17 44829
* 874 17
* 3454 127
= 44832 6020
spec 44819 1 44820
refl 44831
law 44835
subst 44833 874 9767 44834 44836
= 1 44832
* 3454 1
* 542 59
= 44839 44840
* 4676 1
* 549 59
= 44842 44843
all 44844
spec 86 394 6562
spec 44845 1 44846
spec 44841 17 44847
subst 44838 44831 44813 44848 44836
subst 44815 44831 44825 44837 44849
subst 44815 44825 44816 44830 44850
subst 44815 44816 44798 44824 44851
= 44800 3456
refl 44785
law 44854
subst 44853 70 6336 44128 44855
subst 44812 44813 44798 44852 44856
refl 44809
law 44858
subst 44811 44785 44798 44857 44859
+ 1 44800
= 44801 44861
refl 44786
law 44863
subst 44862 378 1147 9466 44864
subst 44803 44809 44804 44860 44865
subst 44803 44804 44799 44808 44866
subst 44802 44786 44799 44867 44864
+ 9767 127
* 44869 17
+ 3045 142
* 44871 127
= 44872 1
+ 44825 378
* 3045 127
+ 44875 1001
= 44876 1
+ 44798 378
* 5 6134
+ 44879 1001
+ 44879 1
= 44880 44881
refl 44878
law 44883
subst 44882 378 1147 9466 44884
+ 1 1001
= 44876 44886
= 44875 1
subst 44888 44816 44798 44824 44830
refl 44874
law 44890
subst 44887 44825 44798 44889 44891
subst 44877 44878 44799 44885 44892
* 44871 1
+ 44826 907
= 44894 44895
+ 10450 5
* 44897 1
* 10450 1
+ 44899 59
= 44898 44900
all 44901
spec 80 9767 6562
spec 44902 127 44903
spec 44896 17 44904
subst 44873 44874 44799 44893 44905
= 44796 6020
= 44795 1
+ 127 9767
spec 9303 9767 9304
= 44795 143
refl 875
law 44912
subst 44911 874 9767 44834 44913
subst 44908 44909 44869 44910 44914
refl 44794
law 44916
subst 44907 875 44869 44915 44917
subst 44797 44870 44799 44906 44918
subst 44797 44799 44786 44868 44919
= 44792 6020
refl 44790
law 44922
subst 44921 873 875 6562 44923
subst 44793 44794 44786 44920 44924
* 5 1137
+ 44926 1142
= 1 44792
+ 1498 142
* 44929 17
+ 12894 394
* 44931 127
= 44932 1
* 1498 17
+ 44934 161
* 12894 127
+ 44936 5862
= 44937 1
+ 44926 161
* 17 6134
+ 44940 5862
+ 44940 1
= 44941 44942
refl 44939
law 44944
subst 44943 161 1142 14654 44945
+ 1 5862
= 44937 44947
= 44936 1
* 5 17451
* 17 42927
= 44951 70
refl 44950
law 44953
subst 44952 17451 1137 44821 44954
* 12894 1
* 17 3456
= 44956 44957
spec 11686 394 11687
spec 44958 17 44959
subst 44949 44950 44926 44955 44960
refl 44935
law 44962
subst 44948 44934 44926 44961 44963
subst 44938 44939 44927 44946 44964
* 44931 1
+ 44956 874
= 44966 44967
+ 8612 5
* 44969 1
* 8612 1
+ 44971 59
= 44970 44972
all 44973
spec 80 1498 6562
spec 44974 142 44975
spec 44968 17 44976
subst 44933 44935 44927 44965 44977
= 44791 1
+ 142 1498
spec 44178 1498 44179
= 44791 3287
spec 44819 5 44820
refl 873
law 44984
subst 44982 872 1498 44983 44985
subst 44979 44980 44929 44981 44986
subst 44921 873 44929 44987 44923
subst 44793 44930 44927 44978 44988
subst 44928 44790 44927 44989 44923
+ 1142 44926
+ 1 1614
= 6142 44992
spec 15 1142 6562
spec 44993 44926 44994
+ 1142 44783
+ 1614 44776
= 44997 6142
= 44776 1
* 394 9819
* 542 1147
= 45001 1
* 872 17
* 34233 127
= 45004 6020
refl 45003
law 45006
subst 45005 872 1498 44983 45007
= 1 45004
* 34233 1
* 542 70
= 45010 45011
spec 44845 5 44846
spec 45012 17 45013
subst 45009 45003 45000 45014 45007
subst 45002 45003 44934 45008 45015
subst 45002 44934 44950 44960 45016
subst 45002 44950 44926 44955 45017
= 44776 3456
refl 44783
law 45020
subst 45019 69 9819 41757 45021
subst 44999 45000 44926 45018 45022
refl 44996
law 45024
subst 44998 44783 44926 45023 45025
+ 1 44776
= 44777 45027
refl 44784
law 45029
subst 45028 161 1142 14654 45030
subst 44789 44996 44991 45026 45031
subst 44789 44991 44927 44995 45032
subst 44789 44927 44790 44990 45033
subst 44789 44790 44786 44925 45034
mp 44787 44788 45035
intro 45036
mp 44781 44782 45037
intro 45038
mp 44775 6562 45039
intro 45040
gen 45041
mp 878 6562 45042
intro 45043
dne 45044
mp 44766 6562 45045
intro 45046
gen 45047
mp 881 6562 45048
intro 45049
dne 45050
intro 45051
gen 45052
gen 45053
gen 45054
gen 45055
mp 3503 44757 45056
intro 45057
+ 1746 3454
= 45059 3475
imp 45060 89
all 45061
imp 45062 89
imp 45063 89
all 45064
imp 45065 89
+ 1746 3456
= 3474 45067
imp 45068 89
all 45069
imp 45070 89
imp 45071 89
all 45072
imp 45073 89
+ 3541 4676
+ 2595 4678
= 45075 45076
imp 45077 89
all 45078
imp 45079 89
imp 45080 89
all 45081
imp 45082 89
+ 2595 4676
= 45084 10139
imp 45085 89
all 45086
imp 45087 89
imp 45088 89
all 45089
imp 45090 89
= 45075 10139
imp 45092 89
all 45093
imp 45094 89
imp 45095 89
all 45096
imp 45097 89
imp 45091 45098
imp 45083 45099
+ 43824 3366
= 45101 7956
imp 45102 89
all 45103
imp 45104 89
imp 45105 89
all 45106
imp 45107 89
= 45101 6281
imp 45109 89
all 45110
imp 45111 89
imp 45112 89
all 45113
imp 45114 89
imp 6288 45115
imp 45108 45116
all 45117
imp 7987 7980
imp 10446 45119
all 45120
all 45121
spec 903 142 6562
spec 45122 150 45123
spec 45118 18 45124
spec 45100 25 45125
+ 542 4676
+ 394 4678
= 45127 45128
imp 45129 89
all 45130
imp 45131 89
imp 45132 89
all 45133
imp 45134 89
+ 42654 4676
+ 42614 4678
= 45136 45137
imp 45138 89
all 45139
imp 45140 89
imp 45141 89
all 45142
imp 45143 89
imp 45135 45144
+ 549 3366
= 45146 7956
imp 45147 89
all 45148
imp 45149 89
imp 45150 89
all 45151
imp 45152 89
+ 549 17
+ 45154 3366
+ 3424 3368
= 45155 45156
imp 45157 89
all 45158
imp 45159 89
imp 45160 89
all 45161
imp 45162 89
imp 45153 45163
all 45164
+ 148 5052
+ 3424 5054
= 45166 45167
imp 45168 89
all 45169
imp 45170 89
imp 45171 89
all 45172
imp 45173 89
imp 10446 45174
all 45175
all 45176
spec 3436 142 6562
spec 45177 127 45178
spec 45165 17 45179
spec 45145 5 45180
mp 3464 45181 6562
mp 45074 45126 45182
+ 127 4678
= 4677 45184
imp 45185 89
all 45186
imp 45187 89
imp 45188 89
all 45189
imp 45190 89
+ 3438 4676
+ 3440 4678
= 45192 45193
imp 45194 89
all 45195
imp 45196 89
imp 45197 89
all 45198
imp 45199 89
imp 45191 45200
= 13864 7956
imp 45202 89
all 45203
imp 45204 89
imp 45205 89
all 45206
imp 45207 89
+ 17 394
+ 45209 3366
+ 3440 3368
= 45210 45211
imp 45212 89
all 45213
imp 45214 89
imp 45215 89
all 45216
imp 45217 89
imp 45208 45218
all 45219
+ 3438 5052
+ 3440 5054
= 45221 45222
imp 45223 89
all 45224
imp 45225 89
imp 45226 89
all 45227
imp 45228 89
imp 10446 45229
all 45230
all 45231
spec 3452 142 6562
spec 45232 5 45233
spec 45220 1 45234
spec 45201 17 45235
mp 3473 45236 6562
mp 45066 45183 45237
intro 45238
intro 45239
gen 45240
gen 45241
gen 45242
gen 45243
gen 45244
mp 3489 45058 45245
intro 45246
+ 44102 3454
+ 41769 3456
= 45248 45249
imp 45250 89
all 45251
imp 45252 89
imp 45253 89
all 45254
imp 45255 89
+ 142 542
+ 45257 4676
+ 142 394
+ 45259 4678
= 45258 45260
imp 45261 89
all 45262
imp 45263 89
imp 45264 89
all 45265
imp 45266 89
+ 44102 34233
= 45268 45249
imp 45269 89
all 45270
imp 45271 89
spec 45265 5 6562
spec 45270 1 6562
= 45268 1
+ 17 873
+ 127 44791
= 45277 1
+ 17 875
+ 127 44795
= 45280 1
+ 9767 3440
+ 41769 3454
= 1 45283
= 45283 1
+ 3440 9767
+ 41769 3045
= 45287 1
+ 17 44869
+ 3045 1
+ 127 45290
+ 3045 128
= 45291 45292
spec 44171 9767 44172
spec 45293 127 45294
+ 17 44909
+ 142 3045
+ 127 45297
= 45298 128
refl 45296
law 45300
subst 45299 44909 44869 44910 45301
+ 41769 1
+ 127 143
= 45303 45304
spec 44189 127 44190
spec 45305 9767 45306
subst 45288 45296 45289 45302 45307
subst 45288 45289 45282 45295 45308
= 45283 45303
refl 3441
law 45311
subst 45310 874 9767 44834 45312
subst 45285 45286 45282 45309 45313
subst 45284 3441 45282 45314 45312
= 45280 128
refl 45279
law 45317
subst 45316 875 44869 44915 45318
subst 45281 45289 45282 45295 45319
subst 45281 45282 3441 45315 45320
= 45277 128
refl 45276
law 45323
subst 45322 873 875 6562 45324
subst 45278 45279 3441 45321 45325
+ 1498 3438
= 1 45277
+ 17 44929
+ 12894 1
+ 127 45330
+ 12894 128
= 45331 45332
spec 44171 1498 44172
spec 45333 142 45334
subst 45322 873 44929 44987 45324
subst 45278 45329 45327 45335 45336
subst 45328 45276 45327 45337 45324
+ 3438 1498
+ 44102 12894
= 45340 1
+ 17 44980
+ 394 12894
+ 127 45343
= 45344 128
refl 45342
law 45346
subst 45345 44980 44929 44981 45347
spec 44186 1498 44191
subst 45341 45342 45329 45348 45349
subst 45341 45329 45327 45335 45350
= 45268 44184
refl 3439
law 45353
subst 45352 872 1498 44983 45354
subst 45275 45339 45327 45351 45355
subst 45275 45327 45276 45338 45356
subst 45275 45276 3441 45326 45357
mp 3442 45274 45358
intro 45359
mp 45272 45273 45360
intro 45361
mp 45267 6562 45362
intro 45363
gen 45364
mp 878 6562 45365
intro 45366
dne 45367
mp 45256 6562 45368
intro 45369
gen 45370
mp 881 6562 45371
intro 45372
dne 45373
intro 45374
gen 45375
gen 45376
gen 45377
gen 45378
mp 3453 45247 45379
intro 45380
+ 1968 34233
= 45382 45067
imp 45383 89
all 45384
imp 45385 89
spec 45081 5 6562
spec 45384 1 6562
= 45382 1
+ 873 17
+ 44791 127
= 45391 1
+ 875 17
+ 44795 127
= 45394 1
= 1 45059
= 45059 1
+ 1 3454
= 45059 45398
refl 3425
law 45400
subst 45399 3424 3440 41801 45401
subst 45397 3441 45286 45313 45402
subst 45397 45286 45282 45309 45403
subst 45396 3425 45282 45404 45401
+ 44869 17
+ 44871 127
= 45407 1
+ 9767 3424
+ 3045 1746
= 45410 45290
refl 45409
law 45412
subst 45411 3424 3440 41801 45413
+ 44871 1
+ 3045 143
= 45415 45416
+ 44897 1
+ 10450 8
= 45418 45419
all 45420
spec 23 9767 6562
spec 45421 127 45422
spec 45417 17 45423
subst 45408 45409 45282 45414 45424
+ 1 127
= 45394 45426
refl 45393
law 45428
subst 45427 875 44869 44915 45429
subst 45395 45406 45282 45425 45430
subst 45395 45282 3425 45405 45431
= 45391 45426
refl 45390
law 45434
subst 45433 873 875 6562 45435
subst 45392 45393 3425 45432 45436
= 1 45391
+ 44929 17
+ 44931 127
= 45440 1
+ 1498 148
+ 12894 1968
= 45443 45330
refl 45442
law 45445
subst 45444 148 3438 44212 45446
+ 44931 1
+ 12894 3287
= 45448 45449
+ 44969 1
+ 8612 8
= 45451 45452
all 45453
spec 23 1498 6562
spec 45454 142 45455
spec 45450 17 45456
subst 45441 45442 45327 45447 45457
subst 45433 873 44929 44987 45435
subst 45392 45439 45327 45458 45459
subst 45438 45390 45327 45460 45435
+ 1 34233
= 45382 45462
refl 3423
law 45464
subst 45463 148 3438 44212 45465
subst 45389 3439 45339 45355 45466
subst 45389 45339 45327 45351 45467
subst 45389 45327 45390 45461 45468
subst 45389 45390 3425 45437 45469
mp 3426 45388 45470
intro 45471
mp 45386 45387 45472
intro 45473
mp 45083 6562 45474
intro 45475
gen 45476
mp 878 6562 45477
intro 45478
dne 45479
mp 45074 6562 45480
intro 45481
gen 45482
mp 881 6562 45483
intro 45484
dne 45485
intro 45486
gen 45487
gen 45488
gen 45489
gen 45490
mp 3437 45381 45491
intro 45492
= 4125 593
imp 45494 89
all 45495
imp 45496 89
imp 45497 1054
= 1772 1606
imp 45499 89
all 45500
imp 45501 89
+ 1773 127
= 45503 1978
= 592 2569
imp 45505 89
all 45506
imp 45507 89
+ 2574 142
= 17 45509
imp 45510 89
all 45511
imp 45512 89
imp 45513 89
imp 45508 45514
imp 45515 89
imp 45516 89
imp 2566 45517
imp 45518 89
imp 45519 89
imp 1493 45520
imp 45521 89
imp 45522 89
all 45523
imp 45524 89
imp 45525 89
all 45526
imp 45527 89
imp 45528 10821
imp 45529 89
imp 45530 89
imp 4170 45531
imp 45532 89
imp 45533 89
imp 45504 45534
imp 45535 89
imp 45536 89
all 45537
imp 45538 89
imp 45539 89
all 45540
imp 45541 89
imp 45542 89
all 45543
imp 45544 89
imp 45545 89
all 45546
imp 45547 89
imp 45502 45548
imp 45549 89
imp 45498 45550
imp 45551 89
imp 45497 206
imp 45528 2527
imp 45554 89
imp 45555 89
imp 4170 45556
imp 45557 89
imp 45558 89
imp 45504 45559
imp 45560 89
imp 45561 89
all 45562
imp 45563 89
imp 45564 89
all 45565
imp 45566 89
imp 45567 89
all 45568
imp 45569 89
imp 45570 89
all 45571
imp 45572 89
imp 45502 45573
imp 45574 89
imp 45553 45575
imp 45576 89
imp 45577 33047
imp 45552 45578
= 14852 1606
imp 45580 89
all 45581
imp 45582 89
imp 45583 796
= 3088 1808
imp 45585 89
all 45586
imp 45587 89
+ 1978 127
= 45589 2420
= 592 4145
imp 45591 89
all 45592
imp 45593 89
+ 4150 142
= 17 45595
imp 45596 89
all 45597
imp 45598 89
imp 45599 89
imp 45594 45600
imp 45601 89
imp 45602 89
imp 4142 45603
imp 45604 89
imp 45605 89
imp 1493 45606
imp 45607 89
imp 45608 89
all 45609
imp 45610 89
imp 45611 89
all 45612
imp 45613 89
imp 45614 2453
imp 45615 89
imp 45616 89
imp 14897 45617
imp 45618 89
imp 45619 89
imp 45590 45620
imp 45621 89
imp 45622 89
all 45623
imp 45624 89
imp 45625 89
all 45626
imp 45627 89
imp 45628 89
all 45629
imp 45630 89
imp 45631 89
all 45632
imp 45633 89
imp 45588 45634
imp 45635 89
imp 45584 45636
imp 45637 89
imp 45583 206
imp 45614 2527
imp 45640 89
imp 45641 89
imp 14897 45642
imp 45643 89
imp 45644 89
imp 45590 45645
imp 45646 89
imp 45647 89
all 45648
imp 45649 89
imp 45650 89
all 45651
imp 45652 89
imp 45653 89
all 45654
imp 45655 89
imp 45656 89
all 45657
imp 45658 89
imp 45588 45659
imp 45660 89
imp 45639 45661
imp 45662 89
imp 45663 119
imp 45638 45664
all 45665
= 16214 127
imp 45667 89
all 45668
imp 45669 89
imp 45670 796
= 128 1773
imp 45672 89
all 45673
imp 45674 89
= 2676 2385
imp 16259 2728
imp 45677 89
imp 45678 89
imp 45676 45679
imp 45680 89
imp 45681 89
all 45682
imp 45683 89
imp 45684 89
all 45685
imp 45686 89
imp 45687 89
all 45688
imp 45689 89
imp 45690 89
all 45691
imp 45692 89
imp 45675 45693
imp 45694 89
imp 45671 45695
imp 45696 89
imp 45670 206
imp 16259 2753
imp 45699 89
imp 45700 89
imp 45676 45701
imp 45702 89
imp 45703 89
all 45704
imp 45705 89
imp 45706 89
all 45707
imp 45708 89
imp 45709 89
all 45710
imp 45711 89
imp 45712 89
all 45713
imp 45714 89
imp 45675 45715
imp 45716 89
imp 45698 45717
imp 45718 89
imp 45719 119
imp 45697 45720
all 45721
all 45722
spec 2779 591 6562
spec 45723 313 45724
spec 45666 17 45725
spec 45579 8 45726
mp 3413 45727 6562
= 3088 593
imp 45729 89
all 45730
imp 45731 89
imp 45732 206
= 45503 1540
imp 3260 45556
imp 45735 89
imp 45736 89
imp 45734 45737
imp 45738 89
imp 45739 89
all 45740
imp 45741 89
imp 45742 89
all 45743
imp 45744 89
imp 45745 89
all 45746
imp 45747 89
imp 45748 89
all 45749
imp 45750 89
imp 42567 45751
imp 45752 89
imp 45733 45753
imp 45754 89
imp 45497 41684
* 59 3541
= 45757 17
imp 45758 89
imp 1869 45759
imp 45760 89
imp 45761 89
imp 45528 45762
imp 45763 89
imp 45764 89
imp 4170 45765
imp 45766 89
imp 45767 89
imp 45504 45768
imp 45769 89
imp 45770 89
all 45771
imp 45772 89
imp 45773 89
all 45774
imp 45775 89
imp 45776 89
all 45777
imp 45778 89
imp 45779 89
all 45780
imp 45781 89
imp 45502 45782
imp 45783 89
imp 45756 45784
imp 45785 89
imp 45755 45786
imp 10185 45787
= 2032 1606
imp 45789 89
all 45790
imp 45791 89
imp 45792 206
= 45589 1748
imp 2082 45642
imp 45795 89
imp 45796 89
imp 45794 45797
imp 45798 89
imp 45799 89
all 45800
imp 45801 89
imp 45802 89
all 45803
imp 45804 89
imp 45805 89
all 45806
imp 45807 89
imp 45808 89
all 45809
imp 45810 89
imp 3092 45811
imp 45812 89
imp 45793 45813
imp 45814 89
imp 45583 231
imp 45614 2601
imp 45817 89
imp 45818 89
imp 14897 45819
imp 45820 89
imp 45821 89
imp 45590 45822
imp 45823 89
imp 45824 89
all 45825
imp 45826 89
imp 45827 89
all 45828
imp 45829 89
imp 45830 89
all 45831
imp 45832 89
imp 45833 89
all 45834
imp 45835 89
imp 45588 45836
imp 45837 89
imp 45816 45838
imp 45839 89
imp 45815 45840
imp 10212 45841
all 45842
= 6641 313
imp 45844 89
all 45845
imp 45846 89
imp 45847 206
= 2817 1970
imp 7040 2856
imp 45850 89
imp 45851 89
imp 45849 45852
imp 45853 89
imp 45854 89
all 45855
imp 45856 89
imp 45857 89
all 45858
imp 45859 89
imp 45860 89
all 45861
imp 45862 89
imp 45863 89
all 45864
imp 45865 89
imp 7350 45866
imp 45867 89
imp 45848 45868
imp 45869 89
= 16214 313
imp 45871 89
all 45872
imp 45873 89
imp 45874 231
= 2817 2385
imp 16259 2915
imp 45877 89
imp 45878 89
imp 45876 45879
imp 45880 89
imp 45881 89
all 45882
imp 45883 89
imp 45884 89
all 45885
imp 45886 89
imp 45887 89
all 45888
imp 45889 89
imp 45890 89
all 45891
imp 45892 89
imp 13144 45893
imp 45894 89
imp 45875 45895
imp 45896 89
imp 45870 45897
imp 10262 45898
all 45899
all 45900
spec 2941 142 6562
spec 45901 127 45902
spec 45843 5 45903
spec 45788 1 45904
mp 2477 45905 6562
mp 2551 45906 6562
mp 2625 45728 45907
intro 45908
intro 45909
intro 45910
gen 45911
gen 45912
gen 45913
gen 45914
gen 45915
mp 3422 45493 45916
intro 45917
= 15109 7973
imp 45919 89
all 45920
imp 45921 89
imp 45922 89
all 45923
imp 45924 89
* 5 0
* 17 0
= 45927 70
imp 15108 206
imp 4495 45929
spec 41712 142 41713
spec 45930 1 45931
= 0 142
imp 45933 89
spec 6785 142 6786
spec 112 142 6562
mp 4857 45935 45936
subst 206 0 142 6562 7454
mp 2037 6562 45938
intro 45939
mp 45934 45937 45940
mp 3285 45932 45941
mp 3365 45942 6562
subst 1243 1 0 45943 9498
refl 45926
law 45945
subst 45928 0 1 45944 45946
= 1 45927
mul0 5
law 45949
subst 45948 45926 0 45950 45946
subst 6782 45926 59 45947 45951
imp 14949 206
imp 15035 2527
imp 45954 89
imp 45955 89
imp 14998 45956
imp 45957 89
imp 45958 89
imp 14960 45959
imp 45960 89
imp 45961 89
all 45962
imp 45963 89
imp 45964 89
all 45965
imp 45966 89
imp 45967 89
all 45968
imp 45969 89
imp 45970 89
all 45971
imp 45972 89
imp 14955 45973
imp 45974 89
imp 45953 45975
imp 45976 89
imp 45977 206
imp 14949 45978
= 15133 17
imp 45980 89
all 45981
imp 45982 89
imp 45983 206
= 25 15131
imp 45985 89
all 45986
imp 45987 89
= 1968 15147
imp 15185 2644
imp 45990 89
imp 45991 89
imp 45989 45992
imp 45993 89
imp 45994 89
all 45995
imp 45996 89
imp 45997 89
all 45998
imp 45999 89
imp 46000 89
all 46001
imp 46002 89
imp 46003 89
all 46004
imp 46005 89
imp 45988 46006
imp 46007 89
imp 45984 46008
imp 46009 89
imp 46010 206
imp 45983 46011
all 46012
+ 4704 394
spec 2669 46014 6562
spec 46013 32913 46015
spec 45979 17 46016
= 3088 3102
imp 46018 89
all 46019
imp 46020 89
= 3100 1606
imp 46022 89
all 46023
imp 46024 89
= 14944 1808
imp 46026 89
all 46027
imp 46028 89
= 14944 5
imp 46030 89
all 46031
imp 46032 89
imp 9169 46033
imp 46029 46034
= 15133 5
imp 46036 89
all 46037
imp 46038 89
imp 123 46039
imp 45983 46040
all 46041
s 46014
spec 140 46043 6562
spec 46042 593 46044
spec 46035 32913 46045
= 46043 593
= 3099 1
imp 46048 46033
spec 125 46043 6562
spec 46049 593 46050
= 1 1606
subst 46052 593 24616 24667 22470
= 3099 208
= 3098 1
+ 0 394
spec 3 394 6562
= 3098 24600
mul0 542
law 46059
refl 46014
law 46061
subst 46058 4704 0 46060 46062
subst 46055 46056 394 46057 46063
refl 46043
law 46065
subst 46054 46014 394 46064 46066
subst 46048 593 24644 24666 46067
subst 46048 24644 24616 24647 46068
subst 46048 24616 593 46053 46069
mp 46047 46051 46070
mp 46025 46046 46071
= 3108 3102
imp 46073 89
all 46074
imp 46075 89
= 2032 14945
imp 46077 89
all 46078
imp 46079 89
imp 32936 9169
imp 46080 46081
imp 123 22477
imp 7000 46083
all 46084
spec 140 593 6562
spec 46085 32913 46086
spec 46082 32913 46087
= 7209 3102
imp 46089 89
all 46090
imp 46091 89
imp 13202 9169
imp 14936 46093
spec 46085 542 46086
spec 46094 32913 46095
mp 3092 46096 6562
+ 8086 0
+ 46098 1
= 46099 3102
imp 46100 89
all 46101
imp 46102 89
= 7209 46098
imp 46104 89
all 46105
imp 46106 89
+ 8247 0
= 7673 46108
imp 46109 89
all 46110
imp 46111 89
+ 46108 1
= 46113 5
imp 46114 89
all 46115
imp 46116 89
imp 46117 13202
imp 46112 46118
imp 123 43372
imp 42694 46120
all 46121
+ 8340 0
spec 140 542 6562
spec 46122 46123 46124
spec 46119 32913 46125
= 542 46123
imp 25059 13202
spec 125 542 6562
spec 46128 46123 46129
= 1 46098
= 46098 1
= 46098 14650
spec 53 542 6562
refl 46123
law 46135
subst 46133 8340 542 46134 46136
subst 46132 24653 542 35780 46137
subst 46131 46123 542 46138 46136
mp 46127 46130 46139
mp 46107 46126 46140
= 46113 14945
imp 46142 89
all 46143
imp 46144 89
imp 32936 46117
imp 46145 46146
+ 8351 0
+ 46148 1
= 46149 17
imp 46150 89
all 46151
imp 46152 89
= 46149 5
imp 46154 89
all 46155
imp 46156 89
imp 123 46157
imp 46153 46158
all 46159
spec 140 46123 6562
spec 46160 32913 46161
spec 46147 32913 46162
+ 8086 1
= 46164 3101
imp 46165 89
all 46166
imp 46167 89
+ 8247 1
= 46169 5873
imp 46170 89
all 46171
imp 46172 89
+ 5873 5
= 46113 46174
imp 46175 89
all 46176
imp 46177 89
imp 112 46178
imp 46173 46179
+ 8351 1
= 46181 11670
imp 46182 89
all 46183
imp 46184 89
+ 8351 17
+ 46186 1
+ 11670 5
= 46187 46188
imp 46189 89
all 46190
imp 46191 89
imp 123 46192
imp 46185 46193
all 46194
+ 8132 1
= 46196 127
imp 46197 89
all 46198
imp 46199 89
+ 8132 17
+ 46201 1
= 46202 150
imp 46203 89
all 46204
imp 46205 89
imp 123 46206
imp 46200 46207
all 46208
all 46209
spec 159 8340 6562
spec 46210 13621 46211
spec 46195 0 46212
spec 46180 127 46213
= 46169 3366
imp 46215 89
all 46216
imp 46217 89
imp 259 46218
imp 36394 46219
+ 11691 1
= 46221 5052
imp 46222 89
all 46223
imp 46224 89
imp 123 46225
imp 36452 46226
all 46227
= 7809 127
imp 46229 89
all 46230
imp 46231 89
* 1748 17
+ 46233 1
= 46234 163
imp 46235 89
all 46236
imp 46237 89
imp 123 46238
imp 46232 46239
all 46240
all 46241
spec 172 542 6562
spec 46242 542 46243
spec 46228 51 46244
spec 46220 142 46245
spec 107 542 6562
mp 36338 46246 46247
mp 3285 46248 45941
mp 46168 46214 46249
spec 112 127 6562
mp 4826 46250 46251
mp 46103 46163 46252
= 32913 32913
imp 32914 32936
spec 125 32913 6562
spec 46255 32913 46256
mp 46254 46257 32925
mp 46076 46253 46258
mp 46103 46141 46259
mp 46092 46097 46260
mp 46021 46088 46261
mp 46076 46262 46258
mp 46021 46072 46263
mp 3106 46017 46264
mp 3226 46265 6562
subst 33047 0 59 45952 46266
= 7937 7973
imp 46268 89
all 46269
imp 46270 89
imp 46271 89
all 46272
imp 46273 89
spec 3086 542 6562
spec 46274 17 46275
subst 45925 17 59 46267 46276
mp 3376 6562 46277
intro 46278
spec 37127 1 37182
spec 37126 51 46280
imp 259 796
imp 3317 22486
imp 46283 89
imp 46284 89
imp 31649 46285
imp 46286 89
imp 46287 89
all 46288
imp 46289 89
imp 46290 89
all 46291
imp 46292 89
imp 46293 89
all 46294
imp 46295 89
imp 46296 89
all 46297
imp 46298 89
imp 749 46299
imp 46300 89
imp 46282 46301
imp 46302 89
subst 22529 0 0 7454 6562
subst 46303 142 0 6562 46304
mp 37121 46281 46305
mp 13501 46306 14750
subst 1243 1 51 46307 9498
subst 33051 51 1 46308 33162
= 1 33050
subst 46310 33049 5 9500 33162
subst 1017 33049 59 46309 46311
imp 3230 776
imp 2447 3202
imp 46314 89
imp 46315 89
imp 3260 46316
imp 46317 89
imp 46318 89
imp 3236 46319
imp 46320 89
imp 46321 89
all 46322
imp 46323 89
imp 46324 89
all 46325
imp 46326 89
imp 46327 89
all 46328
imp 46329 89
imp 46330 89
all 46331
imp 46332 89
imp 3235 46333
imp 46334 89
imp 46313 46335
imp 46336 89
imp 5024 1054
imp 3341 10821
imp 46339 89
imp 46340 89
imp 2082 46341
imp 46342 89
imp 46343 89
imp 5030 46344
imp 46345 89
imp 46346 89
all 46347
imp 46348 89
imp 46349 89
all 46350
imp 46351 89
imp 46352 89
all 46353
imp 46354 89
imp 46355 89
all 46356
imp 46357 89
imp 5029 46358
imp 46359 89
imp 46338 46360
imp 46361 89
imp 5051 33047
imp 46362 46363
imp 15249 206
imp 7040 10216
imp 46366 89
imp 46367 89
imp 15255 46368
imp 46369 89
imp 46370 89
all 46371
imp 46372 89
imp 46373 89
all 46374
imp 46375 89
imp 46376 89
all 46377
imp 46378 89
imp 46379 89
all 46380
imp 46381 89
imp 15254 46382
imp 46383 89
imp 46365 46384
imp 46385 89
imp 46386 119
imp 15276 46387
all 46388
= 6683 127
imp 46390 89
all 46391
imp 46392 89
imp 46393 796
= 128 1540
imp 46395 89
all 46396
imp 46397 89
= 2676 2091
imp 7171 2728
imp 46400 89
imp 46401 89
imp 46399 46402
imp 46403 89
imp 46404 89
all 46405
imp 46406 89
imp 46407 89
all 46408
imp 46409 89
imp 46410 89
all 46411
imp 46412 89
imp 46413 89
all 46414
imp 46415 89
imp 46398 46416
imp 46417 89
imp 46394 46418
imp 46419 89
imp 46393 206
imp 7171 2753
imp 46422 89
imp 46423 89
imp 46399 46424
imp 46425 89
imp 46426 89
all 46427
imp 46428 89
imp 46429 89
all 46430
imp 46431 89
imp 46432 89
all 46433
imp 46434 89
imp 46435 89
all 46436
imp 46437 89
imp 46398 46438
imp 46439 89
imp 46421 46440
imp 46441 89
imp 46442 119
imp 46420 46443
all 46444
all 46445
spec 2779 394 6562
spec 46446 127 46447
spec 46389 17 46448
spec 46364 5 46449
imp 9169 1054
imp 2082 20110
imp 46452 89
imp 46453 89
imp 9175 46454
imp 46455 89
imp 46456 89
all 46457
imp 46458 89
imp 46459 89
all 46460
imp 46461 89
imp 46462 89
all 46463
imp 46464 89
imp 46465 89
all 46466
imp 46467 89
imp 9174 46468
imp 46469 89
imp 46451 46470
imp 46471 89
= 32916 1
spec 3 127 6562
= 32916 9302
subst 46475 4704 0 46060 32920
subst 46473 2168 127 46474 46476
subst 32914 32915 127 46477 32926
subst 32958 46014 394 46064 6562
subst 46472 32913 127 46478 46479
mp 46337 46450 46480
mp 3281 46481 6562
subst 33047 5 59 46312 46482
subst 45925 17 59 46483 46276
mp 3376 6562 46484
intro 46485
mp 6621 46279 46486
intro 46487
dne 46488
intro 46489
intro 46490
intro 46491
intro 46492
intro 46493
gen 46494
gen 46495
gen 46496
gen 46497
gen 46498
gen 46499
gen 46500
mp 3388 45918 46501
intro 46502
+ 5 45927
+ 5 70
= 46504 46505
imp 46506 89
all 46507
imp 46508 89
spec 3083 0 6562
+ 1 45926
= 46511 46511
spec 46507 0 6562
refl 46511
law 46514
mp 46512 46513 46515
intro 46516
mp 46509 46510 46517
intro 46518
gen 46519
gen 46520
mp 3087 46503 46521
intro 46522
= 592 9392
imp 46524 89
all 46525
imp 46526 89
+ 13106 142
= 127 46528
imp 46529 89
all 46530
imp 46531 89
imp 46532 89
imp 46527 46533
imp 46534 89
= 7 9392
imp 46536 89
all 46537
imp 46538 89
+ 13106 5
= 127 46540
imp 46541 89
all 46542
imp 46543 89
imp 46544 89
imp 46539 46545
imp 46546 89
imp 46547 33047
imp 46535 46548
= 184 9290
imp 46550 89
all 46551
imp 46552 89
* 1 9290
+ 46554 17
= 142 46555
imp 46556 89
all 46557
imp 46558 89
imp 46559 89
imp 46553 46560
imp 46561 89
= 7 9290
imp 46563 89
all 46564
imp 46565 89
+ 46554 5
= 142 46567
imp 46568 89
all 46569
imp 46570 89
imp 46571 89
imp 46566 46572
imp 46573 89
imp 46574 119
imp 46562 46575
all 46576
= 542 492
imp 46578 89
all 46579
imp 46580 89
imp 46581 89
imp 490 46582
imp 46583 89
= 542 647
imp 46585 89
all 46586
imp 46587 89
imp 46588 89
imp 646 46589
imp 46590 89
imp 46591 119
imp 46584 46592
all 46593
all 46594
all 46595
spec 660 5 6562
spec 46596 1 46597
spec 658 0 46598
spec 46577 17 46599
spec 46549 51 46600
mp 2260 46601 6562
mp 1493 46602 6562
intro 46603
mp 2260 6562 6562
intro 46605
intro 46606
mp 3064 6562 46607
intro 46608
dne 46609
mp 2260 46604 46610
intro 46611
mp 3063 6562 6562
intro 46613
intro 46614
mp 3064 6562 46615
intro 46616
dne 46617
mp 3063 46612 46618
intro 46619
mp 3065 6562 6562
intro 46621
intro 46622
mp 3067 6562 46623
intro 46624
dne 46625
mp 3065 46620 46626
intro 46627
mp 3067 6562 13447
intro 46629
dne 46630
mp 1493 46628 46631
intro 46632
mp 3068 46633 6562
mp 9447 6562 46634
intro 46635
gen 46636
mp 3070 6562 46637
intro 46638
dne 46639
mp 1360 6562 46640
intro 46641
gen 46642
mp 3073 6562 46643
intro 46644
dne 46645
intro 46646
gen 46647
gen 46648
mp 3077 46523 46649
intro 46650
imp 2963 796
imp 2993 2453
imp 46653 89
imp 46654 89
imp 1800 46655
imp 46656 89
imp 46657 89
imp 3020 46658
imp 46659 89
imp 46660 89
all 46661
imp 46662 89
imp 46663 89
all 46664
imp 46665 89
imp 46666 89
all 46667
imp 46668 89
imp 46669 89
all 46670
imp 46671 89
imp 255 46672
imp 46673 89
imp 46652 46674
imp 46675 89
imp 7590 796
imp 2005 46655
imp 46678 89
imp 46679 89
imp 7592 46680
imp 46681 89
imp 46682 89
all 46683
imp 46684 89
imp 46685 89
all 46686
imp 46687 89
imp 46688 89
all 46689
imp 46690 89
imp 46691 89
all 46692
imp 46693 89
imp 523 46694
imp 46695 89
imp 46677 46696
imp 46697 89
imp 7613 119
imp 46698 46699
imp 7900 796
imp 2701 46655
imp 46702 89
imp 46703 89
imp 7902 46704
imp 46705 89
imp 46706 89
all 46707
imp 46708 89
imp 46709 89
all 46710
imp 46711 89
imp 46712 89
all 46713
imp 46714 89
imp 46715 89
all 46716
imp 46717 89
imp 389 46718
imp 46719 89
imp 46701 46720
imp 46721 89
imp 7923 119
imp 46722 46723
all 46724
imp 7521 796
imp 2412 2728
imp 46727 89
imp 46728 89
imp 7527 46729
imp 46730 89
imp 46731 89
all 46732
imp 46733 89
imp 46734 89
all 46735
imp 46736 89
imp 46737 89
all 46738
imp 46739 89
imp 46740 89
all 46741
imp 46742 89
imp 7526 46743
imp 46744 89
imp 46726 46745
imp 46746 89
imp 7548 119
imp 46747 46748
all 46749
all 46750
spec 2779 5 6562
spec 46751 51 46752
spec 46725 1 46753
spec 46700 5 46754
mp 3041 46755 6562
spec 3017 5 6562
mp 46676 46756 46757
intro 46758
gen 46759
gen 46760
mp 3044 46651 46761
intro 46762
= 16750 51
imp 46764 89
all 46765
imp 46766 89
= 208 0
imp 46767 46768
= 2958 591
= 1772 12594
imp 46771 89
all 46772
imp 46773 89
+ 12599 394
= 17 46775
imp 46776 89
all 46777
imp 46778 89
imp 46779 89
imp 46774 46780
imp 46781 89
imp 46782 89
imp 16594 46783
imp 46784 89
imp 46785 89
imp 1493 46786
imp 46787 89
imp 46788 89
all 46789
imp 46790 89
imp 46791 89
all 46792
imp 46793 89
* 59 591
= 46795 17
imp 46796 89
imp 1869 46797
imp 46798 89
imp 46799 89
imp 2993 46800
imp 46801 89
imp 46802 89
imp 46794 46803
imp 46804 89
imp 46805 89
imp 46770 46806
imp 46807 89
imp 46808 89
all 46809
imp 46810 89
imp 46811 89
all 46812
imp 46813 89
imp 46814 89
all 46815
imp 46816 89
imp 46817 89
all 46818
imp 46819 89
imp 250 46820
imp 46821 89
imp 46769 46822
imp 46823 89
imp 3017 46824
all 46825
= 246 51
imp 46827 89
all 46828
imp 46829 89
imp 46830 1744
= 2958 0
imp 2993 1875
imp 46833 89
imp 46834 89
imp 3317 46835
imp 46836 89
imp 46837 89
imp 46832 46838
imp 46839 89
imp 46840 89
all 46841
imp 46842 89
imp 46843 89
all 46844
imp 46845 89
imp 46846 89
all 46847
imp 46848 89
imp 46849 89
all 46850
imp 46851 89
imp 4623 46852
imp 46853 89
imp 46831 46854
imp 46855 89
ind 3017
imp 259 1744
imp 3317 1878
imp 46859 89
imp 46860 89
imp 31649 46861
imp 46862 89
imp 46863 89
all 46864
imp 46865 89
imp 46866 89
all 46867
imp 46868 89
imp 46869 89
all 46870
imp 46871 89
imp 46872 89
all 46873
imp 46874 89
imp 749 46875
imp 46876 89
imp 46858 46877
imp 46878 89
imp 259 46879
spec 1901 0 6562
spec 46880 51 46881
mp 46830 46882 9726
mp 46856 46857 46883
= 17253 51
imp 46885 89
all 46886
imp 46887 89
imp 46888 206
= 2958 593
= 1772 11729
imp 46891 89
all 46892
imp 46893 89
+ 11734 394
= 17 46895
imp 46896 89
all 46897
imp 46898 89
imp 46899 89
imp 46894 46900
imp 46901 89
imp 46902 89
imp 17380 46903
imp 46904 89
imp 46905 89
imp 1493 46906
imp 46907 89
imp 46908 89
all 46909
imp 46910 89
imp 46911 89
all 46912
imp 46913 89
imp 46914 2996
imp 46915 89
imp 46916 89
imp 46890 46917
imp 46918 89
imp 46919 89
all 46920
imp 46921 89
imp 46922 89
all 46923
imp 46924 89
imp 46925 89
all 46926
imp 46927 89
imp 46928 89
all 46929
imp 46930 89
imp 30313 46931
imp 46932 89
imp 46889 46933
imp 46934 89
= 1 6
refl 208
law 46937
subst 46936 208 246 42413 46938
imp 1497 2166
= 2168 394
imp 1800 2226
imp 46942 89
imp 46943 89
imp 46941 46944
imp 46945 89
imp 46946 89
all 46947
imp 46948 89
imp 46949 89
all 46950
imp 46951 89
imp 46952 89
all 46953
imp 46954 89
imp 46955 89
all 46956
imp 46957 89
imp 6781 46958
imp 46959 89
imp 46940 46960
imp 46961 89
imp 46888 4620
* 59 44163
= 46964 17
imp 46965 89
imp 1869 46966
imp 46967 89
imp 46968 89
imp 2993 46969
imp 46970 89
imp 46971 89
imp 46914 46972
imp 46973 89
imp 46974 89
imp 46890 46975
imp 46976 89
imp 46977 89
all 46978
imp 46979 89
imp 46980 89
all 46981
imp 46982 89
imp 46983 89
all 46984
imp 46985 89
imp 46986 89
all 46987
imp 46988 89
imp 30313 46989
imp 46990 89
imp 46963 46991
imp 46992 89
imp 3041 46993
imp 46962 46994
imp 30594 796
= 2168 542
imp 2005 4632
imp 46998 89
imp 46999 89
imp 46997 47000
imp 47001 89
imp 47002 89
all 47003
imp 47004 89
imp 47005 89
all 47006
imp 47007 89
imp 47008 89
all 47009
imp 47010 89
imp 47011 89
all 47012
imp 47013 89
imp 9428 47014
imp 47015 89
imp 46996 47016
imp 47017 89
= 1342 51
imp 47019 89
all 47020
imp 47021 89
imp 47022 231
= 2958 1606
= 1772 2828
imp 47025 89
all 47026
imp 47027 89
+ 2833 394
= 17 47029
imp 47030 89
all 47031
imp 47032 89
imp 47033 89
imp 47028 47034
imp 47035 89
imp 47036 89
imp 2825 47037
imp 47038 89
imp 47039 89
imp 1493 47040
imp 47041 89
imp 47042 89
all 47043
imp 47044 89
imp 47045 89
all 47046
imp 47047 89
imp 2993 2601
imp 47049 89
imp 47050 89
imp 47048 47051
imp 47052 89
imp 47053 89
imp 47024 47054
imp 47055 89
imp 47056 89
all 47057
imp 47058 89
imp 47059 89
all 47060
imp 47061 89
imp 47062 89
all 47063
imp 47064 89
imp 47065 89
all 47066
imp 47067 89
imp 30589 47068
imp 47069 89
imp 47023 47070
imp 47071 89
imp 7613 47072
imp 47018 47073
all 47074
spec 2941 1 6562
spec 2940 0 47076
spec 47075 51 47077
spec 46995 1 47078
spec 2247 1 6562
mp 2247 47079 47080
mp 3017 47081 6562
subst 46935 246 208 46939 47082
intro 47083
gen 47084
mp 46826 46884 47085
mp 3018 46763 47086
intro 47087
mp 1714 6562 6562
mp 1110 47089 6562
intro 47090
mp 1721 6562 6562
intro 47092
intro 47093
mp 1723 6562 47094
intro 47095
dne 47096
mp 1721 47091 47097
intro 47098
mp 1710 6562 6562
intro 47100
intro 47101
mp 1723 6562 47102
intro 47103
dne 47104
mp 1710 47099 47105
intro 47106
mp 1724 6562 6562
intro 47108
intro 47109
mp 1726 6562 47110
intro 47111
dne 47112
mp 1724 47107 47113
intro 47114
mp 965 6562 6562
intro 47116
intro 47117
mp 1726 6562 47118
intro 47119
dne 47120
mp 965 47115 47121
intro 47122
mp 1727 6562 6562
intro 47124
intro 47125
mp 1729 6562 47126
intro 47127
dne 47128
mp 1727 47123 47129
intro 47130
mp 1653 6562 6562
intro 47132
intro 47133
mp 1729 6562 47134
intro 47135
dne 47136
mp 1653 47131 47137
intro 47138
mp 1730 47139 6562
intro 47140
intro 47141
intro 47142
gen 47143
gen 47144
gen 47145
gen 47146
mp 2952 47088 47147
intro 47148
= 1342 17
imp 47150 89
all 47151
imp 47152 89
imp 47153 206
= 25 313
imp 47155 89
all 47156
imp 47157 89
= 1968 1606
imp 47048 2644
imp 47160 89
imp 47161 89
imp 47159 47162
imp 47163 89
imp 47164 89
all 47165
imp 47166 89
imp 47167 89
all 47168
imp 47169 89
imp 47170 89
all 47171
imp 47172 89
imp 47173 89
all 47174
imp 47175 89
imp 47158 47176
imp 47177 89
imp 47154 47178
imp 47179 89
imp 47180 89
all 47181
imp 47182 89
all 47183
imp 2946 47184
all 47185
imp 41709 89
all 47187
imp 47188 89
all 47189
ind 2946
spec 47187 0 6562
spec 46880 1 46881
spec 6785 1 6786
spec 112 1 6562
mp 112 47194 47195
subst 206 0 1 6562 7454
mp 206 6562 47197
intro 47198
mp 6783 47196 47199
mp 259 47193 47200
mp 46879 47192 47201
intro 47202
mp 47189 6562 47203
intro 47204
imp 259 2166
imp 3317 2785
imp 47207 89
imp 47208 89
imp 31649 47209
imp 47210 89
imp 47211 89
all 47212
imp 47213 89
imp 47214 89
all 47215
imp 47216 89
imp 47217 89
all 47218
imp 47219 89
imp 47220 89
all 47221
imp 47222 89
imp 749 47223
imp 47224 89
imp 47206 47225
imp 47226 89
spec 47187 51 6562
subst 47227 0 1 44680 14750
mp 47227 47228 47229
intro 47230
mp 47189 6562 47231
intro 47232
mp 207 47205 47233
intro 47234
dne 47235
gen 47236
mp 47190 47191 47237
spec 213 1 6562
mp 207 47239 6562
= 2878 127
imp 47241 89
all 47242
imp 47243 89
imp 47244 206
= 128 591
imp 47246 89
all 47247
imp 47248 89
= 2676 1808
imp 2912 2753
imp 47251 89
imp 47252 89
imp 47250 47253
imp 47254 89
imp 47255 89
all 47256
imp 47257 89
imp 47258 89
all 47259
imp 47260 89
imp 47261 89
all 47262
imp 47263 89
imp 47264 89
all 47265
imp 47266 89
imp 47249 47267
imp 47268 89
imp 47245 47269
imp 47270 89
imp 47271 89
all 47272
imp 47273 89
spec 34069 1 6562
= 2553 142
imp 47276 89
all 47277
imp 47278 89
imp 47279 206
= 143 593
imp 47281 89
all 47282
imp 47283 89
= 2376 1773
imp 2594 3637
imp 47286 89
imp 47287 89
imp 47285 47288
imp 47289 89
imp 47290 89
all 47291
imp 47292 89
imp 47293 89
all 47294
imp 47295 89
imp 47296 89
all 47297
imp 47298 89
imp 47299 89
all 47300
imp 47301 89
imp 47284 47302
imp 47303 89
imp 47280 47304
imp 47305 89
imp 47306 89
all 47307
imp 47308 89
= 1772 313
imp 47310 89
all 47311
imp 47312 89
imp 47313 206
= 2817 720
imp 2412 2856
imp 47316 89
imp 47317 89
imp 47315 47318
imp 47319 89
imp 47320 89
all 47321
imp 47322 89
imp 47323 89
all 47324
imp 47325 89
imp 47326 89
all 47327
imp 47328 89
imp 47329 89
all 47330
imp 47331 89
imp 1000 47332
imp 47333 89
imp 47314 47334
imp 47335 89
imp 47336 89
all 47337
spec 7584 6 6562
imp 4191 89
all 47340
imp 47341 89
imp 47279 231
imp 2447 2601
imp 47344 89
imp 47345 89
imp 2594 47346
imp 47347 89
imp 47348 89
imp 47285 47349
imp 47350 89
imp 47351 89
all 47352
imp 47353 89
imp 47354 89
all 47355
imp 47356 89
imp 47357 89
all 47358
imp 47359 89
imp 47360 89
all 47361
imp 47362 89
imp 47284 47363
imp 47364 89
imp 47343 47365
imp 47366 89
spec 47340 8 6562
= 4125 5
imp 47369 89
all 47370
imp 47371 89
= 18 0
imp 47372 47373
= 8 1606
imp 47375 89
all 47376
imp 47377 89
= 1746 1978
* 59 23132
= 47380 17
imp 47381 89
imp 1869 47382
imp 47383 89
imp 47384 89
imp 1835 47385
imp 47386 89
imp 47387 89
imp 4170 47388
imp 47389 89
imp 47390 89
imp 47379 47391
imp 47392 89
imp 47393 89
all 47394
imp 47395 89
imp 47396 89
all 47397
imp 47398 89
imp 47399 89
all 47400
imp 47401 89
imp 47402 89
all 47403
imp 47404 89
imp 47378 47405
imp 47406 89
imp 47374 47407
imp 47408 89
subst 6373 127 183 6562 36507
imp 5387 41684
imp 2523 45762
imp 47412 89
imp 47413 89
imp 4170 47414
imp 47415 89
imp 47416 89
imp 5393 47417
imp 47418 89
imp 47419 89
all 47420
imp 47421 89
imp 47422 89
all 47423
imp 47424 89
imp 47425 89
all 47426
imp 47427 89
imp 47428 89
all 47429
imp 47430 89
imp 5392 47431
imp 47432 89
imp 47411 47433
imp 47434 89
imp 5764 47435
imp 46337 47436
imp 5024 796
imp 3341 2453
imp 47439 89
imp 47440 89
imp 2082 47441
imp 47442 89
imp 47443 89
imp 5030 47444
imp 47445 89
imp 47446 89
all 47447
imp 47448 89
imp 47449 89
all 47450
imp 47451 89
imp 47452 89
all 47453
imp 47454 89
imp 47455 89
all 47456
imp 47457 89
imp 5029 47458
imp 47459 89
imp 47438 47460
imp 47461 89
= 2032 593
imp 47463 89
all 47464
imp 47465 89
imp 47466 206
= 45503 1748
imp 2082 45556
imp 47469 89
imp 47470 89
imp 47468 47471
imp 47472 89
imp 47473 89
all 47474
imp 47475 89
imp 47476 89
all 47477
imp 47478 89
imp 47479 89
all 47480
imp 47481 89
imp 47482 89
all 47483
imp 47484 89
imp 9217 47485
imp 47486 89
imp 47467 47487
imp 47488 89
= 14852 593
imp 47490 89
all 47491
imp 47492 89
imp 47493 231
= 1772 1808
imp 47495 89
all 47496
imp 47497 89
= 45503 2420
imp 45528 2601
imp 47500 89
imp 47501 89
imp 14897 47502
imp 47503 89
imp 47504 89
imp 47499 47505
imp 47506 89
imp 47507 89
all 47508
imp 47509 89
imp 47510 89
all 47511
imp 47512 89
imp 47513 89
all 47514
imp 47515 89
imp 47516 89
all 47517
imp 47518 89
imp 47498 47519
imp 47520 89
imp 47494 47521
imp 47522 89
imp 47489 47523
imp 47462 47524
all 47525
spec 45901 17 45902
spec 47526 5 47527
spec 47437 1 47528
mp 46747 47529 6562
mp 47336 47530 6562
subst 47409 183 127 47410 47531
mp 47367 47368 47532
intro 47533
mp 47342 6562 47534
intro 47535
gen 47536
mp 47338 47339 47537
intro 47538
dne 47539
mp 47309 6562 47540
intro 47541
gen 47542
mp 7617 47275 47543
intro 47544
dne 47545
mp 47274 6562 47546
intro 47547
gen 47548
mp 211 47240 47549
intro 47550
dne 47551
mp 47183 6562 47552
intro 47553
= 17253 5
imp 47555 89
all 47556
imp 47557 89
imp 47558 2166
= 8 183
imp 47560 89
all 47561
imp 47562 89
= 1746 593
imp 46914 2785
imp 47565 89
imp 47566 89
imp 47564 47567
imp 47568 89
imp 47569 89
all 47570
imp 47571 89
imp 47572 89
all 47573
imp 47574 89
imp 47575 89
all 47576
imp 47577 89
imp 47578 89
all 47579
imp 47580 89
imp 47563 47581
imp 47582 89
imp 47559 47583
imp 47584 89
spec 47181 51 6562
= 1342 5
imp 47587 89
all 47588
imp 47589 89
imp 47590 2166
= 8 313
imp 47592 89
all 47593
imp 47594 89
= 1746 1606
imp 47048 2785
imp 47597 89
imp 47598 89
imp 47596 47599
imp 47600 89
imp 47601 89
all 47602
imp 47603 89
imp 47604 89
all 47605
imp 47606 89
imp 47607 89
all 47608
imp 47609 89
imp 47610 89
all 47611
imp 47612 89
imp 47595 47613
imp 47614 89
imp 47591 47615
imp 47616 89
spec 2247 6 6562
subst 47617 0 1 44680 47618
mp 47585 47586 47619
intro 47620
mp 47183 6562 47621
intro 47622
mp 207 47554 47623
intro 47624
dne 47625
gen 47626
intro 47627
gen 47628
mp 47186 47238 47629
mp 2947 47149 47630
intro 47631
imp 1379 89
imp 12893 89
= 17 127
imp 47635 89
imp 33047 89
imp 47637 13212
imp 665 47638
spec 225 17 6562
spec 47639 127 47640
imp 9279 89
= 8 394
imp 47643 89
all 47644
imp 47645 89
imp 47642 47646
spec 1307 127 6562
spec 47647 17 47648
mp 47633 47649 6562
mp 2675 47641 47650
subst 777 17 127 6562 9434
mp 12893 6562 47652
intro 47653
mp 47636 47651 47654
imp 2557 47373
imp 2523 47385
imp 47657 89
imp 47658 89
imp 2594 47659
imp 47660 89
imp 47661 89
imp 2559 47662
imp 47663 89
imp 47664 89
all 47665
imp 47666 89
imp 47667 89
all 47668
imp 47669 89
imp 47670 89
all 47671
imp 47672 89
imp 47673 89
all 47674
imp 47675 89
imp 597 47676
imp 47677 89
imp 47656 47678
imp 47679 89
imp 2481 796
imp 2412 4102
imp 47682 89
imp 47683 89
imp 2488 47684
imp 47685 89
imp 47686 89
all 47687
imp 47688 89
imp 47689 89
all 47690
imp 47691 89
imp 47692 89
all 47693
imp 47694 89
imp 47695 89
all 47696
imp 47697 89
imp 2486 47698
imp 47699 89
imp 47681 47700
imp 47701 89
imp 2370 776
imp 2412 46316
imp 47704 89
imp 47705 89
imp 2377 47706
imp 47707 89
imp 47708 89
all 47709
imp 47710 89
imp 47711 89
all 47712
imp 47713 89
imp 47714 89
all 47715
imp 47716 89
imp 47717 89
all 47718
imp 47719 89
imp 2375 47720
imp 47721 89
imp 47703 47722
imp 47723 89
+ 591 5
= 47725 394
imp 6252 1054
imp 3260 46341
imp 47728 89
imp 47729 89
imp 6258 47730
imp 47731 89
imp 47732 89
all 47733
imp 47734 89
imp 47735 89
all 47736
imp 47737 89
imp 47738 89
all 47739
imp 47740 89
imp 47741 89
all 47742
imp 47743 89
imp 6257 47744
imp 47745 89
imp 47727 47746
imp 47747 89
imp 45497 37129
+ 549 142
* 59 47750
= 47751 17
imp 47752 89
imp 1869 47753
imp 47754 89
imp 47755 89
imp 45528 47756
imp 47757 89
imp 47758 89
imp 4170 47759
imp 47760 89
imp 47761 89
imp 45504 47762
imp 47763 89
imp 47764 89
all 47765
imp 47766 89
imp 47767 89
all 47768
imp 47769 89
imp 47770 89
all 47771
imp 47772 89
imp 47773 89
all 47774
imp 47775 89
imp 45502 47776
imp 47777 89
imp 47749 47778
imp 47779 89
imp 45755 47780
imp 47748 47781
imp 47726 47782
+ 593 17
= 47784 542
imp 47785 45842
all 47786
+ 1606 17
= 47788 549
imp 12023 796
imp 7040 15450
imp 47791 89
imp 47792 89
imp 12030 47793
imp 47794 89
imp 47795 89
all 47796
imp 47797 89
imp 47798 89
all 47799
imp 47800 89
imp 47801 89
all 47802
imp 47803 89
imp 47804 89
all 47805
imp 47806 89
imp 12028 47807
imp 47808 89
imp 47790 47809
imp 47810 89
= 6641 1808
imp 47812 89
all 47813
imp 47814 89
imp 47815 206
+ 2420 127
= 47817 1970
= 592 14872
imp 47819 89
all 47820
imp 47821 89
+ 14877 142
= 17 47823
imp 47824 89
all 47825
imp 47826 89
imp 47827 89
imp 47822 47828
imp 47829 89
imp 47830 89
imp 14869 47831
imp 47832 89
imp 47833 89
imp 1493 47834
imp 47835 89
imp 47836 89
all 47837
imp 47838 89
imp 47839 89
all 47840
imp 47841 89
imp 47842 2527
imp 47843 89
imp 47844 89
imp 7040 47845
imp 47846 89
imp 47847 89
imp 47818 47848
imp 47849 89
imp 47850 89
all 47851
imp 47852 89
imp 47853 89
all 47854
imp 47855 89
imp 47856 89
all 47857
imp 47858 89
imp 47859 89
all 47860
imp 47861 89
imp 14936 47862
imp 47863 89
imp 47816 47864
imp 47865 89
= 16214 1808
imp 47867 89
all 47868
imp 47869 89
imp 47870 231
= 2032 1773
imp 47872 89
all 47873
imp 47874 89
= 47817 2385
imp 47842 2601
imp 47877 89
imp 47878 89
imp 16259 47879
imp 47880 89
imp 47881 89
imp 47876 47882
imp 47883 89
imp 47884 89
all 47885
imp 47886 89
imp 47887 89
all 47888
imp 47889 89
imp 47890 89
all 47891
imp 47892 89
imp 47893 89
all 47894
imp 47895 89
imp 47875 47896
imp 47897 89
imp 47871 47898
imp 47899 89
imp 47866 47900
imp 47811 47901
imp 47789 47902
all 47903
all 47904
= 2365 720
imp 22939 796
imp 7171 2456
imp 47908 89
imp 47909 89
imp 22945 47910
imp 47911 89
imp 47912 89
all 47913
imp 47914 89
imp 47915 89
all 47916
imp 47917 89
imp 47918 89
all 47919
imp 47920 89
imp 47921 89
all 47922
imp 47923 89
imp 22944 47924
imp 47925 89
imp 47907 47926
imp 47927 89
= 6683 591
imp 47929 89
all 47930
imp 47931 89
imp 47932 206
= 2487 2091
imp 7171 2530
imp 47935 89
imp 47936 89
imp 47934 47937
imp 47938 89
imp 47939 89
all 47940
imp 47941 89
imp 47942 89
all 47943
imp 47944 89
imp 47945 89
all 47946
imp 47947 89
imp 47948 89
all 47949
imp 47950 89
imp 14007 47951
imp 47952 89
imp 47933 47953
imp 47954 89
= 17712 591
imp 47956 89
all 47957
imp 47958 89
imp 47959 231
= 592 1978
imp 47961 89
all 47962
imp 47963 89
= 2487 2092
imp 17884 2604
imp 47966 89
imp 47967 89
imp 47965 47968
imp 47969 89
imp 47970 89
all 47971
imp 47972 89
imp 47973 89
all 47974
imp 47975 89
imp 47976 89
all 47977
imp 47978 89
imp 47979 89
all 47980
imp 47981 89
imp 47964 47982
imp 47983 89
imp 47960 47984
imp 47985 89
imp 47955 47986
imp 47928 47987
imp 47906 47988
all 47989
all 47990
all 47991
spec 2632 142 6562
spec 47992 127 47993
spec 47905 1 47994
spec 47787 17 47995
spec 47783 5 47996
mp 2813 47997 6562
mp 47724 47998 6562
mp 47702 47999 6562
mp 47680 6562 48000
intro 48001
gen 48002
mp 2815 47655 48003
intro 48004
dne 48005
mp 2936 6562 48006
intro 48007
= 1 18
= 13 51
= 695 127
imp 48011 89
all 48012
imp 48013 89
imp 48014 2166
= 128 127
imp 48016 89
all 48017
imp 48018 89
= 2676 542
imp 2725 2223
imp 48021 89
imp 48022 89
imp 2005 48023
imp 48024 89
imp 48025 89
imp 48020 48026
imp 48027 89
imp 48028 89
all 48029
imp 48030 89
imp 48031 89
all 48032
imp 48033 89
imp 48034 89
all 48035
imp 48036 89
imp 48037 89
all 48038
imp 48039 89
imp 48019 48040
imp 48041 89
imp 48015 48042
imp 48043 89
imp 48014 796
imp 2005 2728
imp 48046 89
imp 48047 89
imp 48020 48048
imp 48049 89
imp 48050 89
all 48051
imp 48052 89
imp 48053 89
all 48054
imp 48055 89
imp 48056 89
all 48057
imp 48058 89
imp 48059 89
all 48060
imp 48061 89
imp 48019 48062
imp 48063 89
imp 48045 48064
imp 48065 89
imp 34041 776
imp 2701 46316
imp 48068 89
imp 48069 89
imp 34043 48070
imp 48071 89
imp 48072 89
all 48073
imp 48074 89
imp 48075 89
all 48076
imp 48077 89
imp 48078 89
all 48079
imp 48080 89
imp 48081 89
all 48082
imp 48083 89
imp 9379 48084
imp 48085 89
imp 48067 48086
imp 48087 89
imp 34064 1017
imp 48088 48089
= 1772 394
imp 48091 89
all 48092
imp 48093 89
imp 48094 796
= 3287 394
imp 48096 89
all 48097
imp 48098 89
= 3292 720
imp 2412 47441
imp 48101 89
imp 48102 89
imp 48100 48103
imp 48104 89
imp 48105 89
all 48106
imp 48107 89
imp 48108 89
all 48109
imp 48110 89
imp 48111 89
all 48112
imp 48113 89
imp 48114 89
all 48115
imp 48116 89
imp 48099 48117
imp 48118 89
imp 48095 48119
imp 48120 89
imp 48094 206
imp 2412 3344
imp 48123 89
imp 48124 89
imp 48100 48125
imp 48126 89
imp 48127 89
all 48128
imp 48129 89
imp 48130 89
all 48131
imp 48132 89
imp 48133 89
all 48134
imp 48135 89
imp 48136 89
all 48137
imp 48138 89
imp 48099 48139
imp 48140 89
imp 48122 48141
imp 48142 89
imp 48143 119
imp 48121 48144
all 48145
= 3088 127
imp 48147 89
all 48148
imp 48149 89
imp 48150 796
= 128 542
imp 48152 89
all 48153
imp 48154 89
= 2676 1540
imp 3260 2728
imp 48157 89
imp 48158 89
imp 48156 48159
imp 48160 89
imp 48161 89
all 48162
imp 48163 89
imp 48164 89
all 48165
imp 48166 89
imp 48167 89
all 48168
imp 48169 89
imp 48170 89
all 48171
imp 48172 89
imp 48155 48173
imp 48174 89
imp 48151 48175
imp 48176 89
imp 48150 206
imp 3260 2753
imp 48179 89
imp 48180 89
imp 48156 48181
imp 48182 89
imp 48183 89
all 48184
imp 48185 89
imp 48186 89
all 48187
imp 48188 89
imp 48189 89
all 48190
imp 48191 89
imp 48192 89
all 48193
imp 48194 89
imp 48155 48195
imp 48196 89
imp 48178 48197
imp 48198 89
imp 48199 119
imp 48177 48200
all 48201
all 48202
spec 2779 17 6562
spec 48203 17 48204
spec 48146 5 48205
spec 48090 51 48206
imp 969 776
= 2376 142
imp 2193 46316
imp 48210 89
imp 48211 89
imp 48209 48212
imp 48213 89
imp 48214 89
all 48215
imp 48216 89
imp 48217 89
all 48218
imp 48219 89
imp 48220 89
all 48221
imp 48222 89
imp 48223 89
all 48224
imp 48225 89
imp 665 48226
imp 48227 89
imp 48208 48228
imp 48229 89
subst 48230 127 17 6562 6562
mp 48066 48207 48231
spec 2806 17 6562
mp 48044 48232 48233
subst 797 5 51 48234 9788
imp 2551 206
imp 2481 48236
imp 7581 206
imp 7554 48238
all 48239
spec 2669 127 6562
spec 48240 183 48241
spec 48237 1 48242
= 7 591
imp 48244 89
all 48245
imp 48246 89
subst 6373 127 17 6562 36507
spec 107 183 6562
subst 48247 17 127 48248 48249
mp 2811 48243 48250
mp 2877 48251 6562
subst 1243 1 0 48252 9498
add0 51
law 48254
subst 46827 0 1 48253 48255
subst 48010 51 5 48235 48256
refl 8
law 48258
subst 48009 8 51 48257 48259
imp 48247 2166
= 2487 142
imp 2523 2223
imp 48263 89
imp 48264 89
imp 2193 48265
imp 48266 89
imp 48267 89
imp 48262 48268
imp 48269 89
imp 48270 89
all 48271
imp 48272 89
imp 48273 89
all 48274
imp 48275 89
imp 48276 89
all 48277
imp 48278 89
imp 48279 89
all 48280
imp 48281 89
imp 13212 48282
imp 48283 89
imp 48261 48284
imp 48285 89
= 313 208
refl 183
law 48288
subst 48287 17 127 48248 48289
spec 2806 183 6562
subst 48286 183 313 48290 48291
subst 4675 51 8 48260 48292
mp 2936 6562 48293
intro 48294
mp 47634 48008 48295
intro 48296
dne 48297
mp 2936 6562 48298
intro 48299
= 13 0
imp 10137 206
imp 2370 48302
spec 48240 17 48241
spec 48303 5 48304
mp 1379 48305 6562
mp 2749 48306 6562
subst 797 5 0 48307 9788
imp 665 9279
imp 2370 48309
spec 9288 17 9291
spec 48310 183 48311
mp 1379 48312 6562
mp 42492 48313 44567
mp 2811 48243 48314
mp 2877 48315 6562
subst 1243 1 0 48316 9498
subst 4625 0 1 48317 33583
subst 48301 0 5 48308 48318
subst 48009 8 0 48319 48259
= 2553 5
imp 48321 89
all 48322
imp 48323 89
imp 48324 1744
= 8 593
imp 48326 89
all 48327
imp 48328 89
= 1746 1773
imp 2594 1878
imp 48331 89
imp 48332 89
imp 48330 48333
imp 48334 89
imp 48335 89
all 48336
imp 48337 89
imp 48338 89
all 48339
imp 48340 89
imp 48341 89
all 48342
imp 48343 89
imp 48344 89
all 48345
imp 48346 89
imp 48329 48347
imp 48348 89
imp 48325 48349
imp 48350 89
imp 48324 48351
spec 1901 313 6562
spec 48352 183 48353
= 2553 6
imp 48355 89
all 48356
imp 48357 89
imp 9279 48358
spec 190 313 6562
spec 48359 17 48360
mp 1379 48361 6562
mp 2882 48354 48362
subst 4675 0 8 48320 48363
mp 2936 6562 48364
intro 48365
mp 47633 48300 48366
intro 48367
dne 48368
intro 48369
intro 48370
gen 48371
gen 48372
gen 48373
gen 48374
mp 2942 47632 48375
intro 48376
spec 1966 1 6562
= 184 17
imp 48379 89
all 48380
imp 48381 89
imp 48382 2166
= 1968 394
imp 2029 2223
imp 48385 89
imp 48386 89
imp 1800 48387
imp 48388 89
imp 48389 89
imp 48384 48390
imp 48391 89
imp 48392 89
all 48393
imp 48394 89
imp 48395 89
all 48396
imp 48397 89
imp 48398 89
all 48399
imp 48400 89
imp 48401 89
all 48402
imp 48403 89
imp 42342 48404
imp 48405 89
imp 48383 48406
imp 48407 89
* 52 51
= 48409 1
= 42399 5
= 43807 17
= 2218 5
imp 48413 48044
imp 2272 48414
imp 2347 48415
imp 2347 48416
imp 48412 48417
= 9309 127
imp 34041 2166
imp 2447 2223
imp 48421 89
imp 48422 89
imp 2701 48423
imp 48424 89
imp 48425 89
imp 34043 48426
imp 48427 89
imp 48428 89
all 48429
imp 48430 89
imp 48431 89
all 48432
imp 48433 89
imp 48434 89
all 48435
imp 48436 89
imp 48437 89
all 48438
imp 48439 89
imp 9379 48440
imp 48441 89
imp 48420 48442
imp 48443 89
imp 2219 48444
imp 2272 48445
imp 3599 48446
imp 43786 48447
imp 48419 48448
all 48449
= 9311 142
imp 48094 2166
imp 3341 2223
imp 48453 89
imp 48454 89
imp 2412 48455
imp 48456 89
imp 48457 89
imp 48100 48458
imp 48459 89
imp 48460 89
all 48461
imp 48462 89
imp 48463 89
all 48464
imp 48465 89
imp 48466 89
all 48467
imp 48468 89
imp 48469 89
all 48470
imp 48471 89
imp 48099 48472
imp 48473 89
imp 48452 48474
imp 48475 89
imp 2219 48476
imp 2272 48477
imp 1835 48478
imp 2193 48479
imp 48451 48480
all 48481
all 48482
= 3088 542
imp 48484 89
all 48485
imp 48486 89
imp 48487 2166
= 2039 542
imp 48489 89
all 48490
imp 48491 89
= 2044 1540
imp 2119 2223
imp 48494 89
imp 48495 89
imp 3260 48496
imp 48497 89
imp 48498 89
imp 48493 48499
imp 48500 89
imp 48501 89
all 48502
imp 48503 89
imp 48504 89
all 48505
imp 48506 89
imp 48507 89
all 48508
imp 48509 89
imp 48510 89
all 48511
imp 48512 89
imp 48492 48513
imp 48514 89
imp 48488 48515
imp 48516 89
imp 2219 48517
imp 1869 48518
imp 2029 48519
imp 1800 48520
imp 48384 48521
all 48522
all 48523
all 48524
imp 36333 2037
imp 12054 2125
imp 48527 89
imp 48528 89
imp 2082 48529
imp 48530 89
imp 48531 89
imp 36339 48532
imp 48533 89
imp 48534 89
all 48535
imp 48536 89
imp 48537 89
all 48538
imp 48539 89
imp 48540 89
all 48541
imp 48542 89
imp 48543 89
all 48544
imp 48545 89
imp 36338 48546
imp 48547 89
imp 48526 48548
imp 48549 89
imp 2031 48550
imp 1869 48551
imp 2725 48552
imp 2005 48553
imp 48020 48554
all 48555
all 48556
all 48557
all 48558
imp 15249 2037
imp 7040 2128
imp 48561 89
imp 48562 89
imp 15255 48563
imp 48564 89
imp 48565 89
all 48566
imp 48567 89
imp 48568 89
all 48569
imp 48570 89
imp 48571 89
all 48572
imp 48573 89
imp 48574 89
all 48575
imp 48576 89
imp 15254 48577
imp 48578 89
imp 48560 48579
imp 48580 89
imp 2031 48581
imp 1869 48582
imp 2029 48583
imp 2701 48584
imp 6474 48585
all 48586
all 48587
all 48588
all 48589
all 48590
spec 2160 5 6562
spec 48591 5 48592
spec 48559 51 48593
spec 48525 0 48594
spec 48483 1 48595
spec 48450 1 48596
spec 48418 51 48597
mp 48411 48598 44073
mp 1930 48599 6562
mp 1930 48600 6562
mp 1916 48601 6562
* 33049 51
= 48603 1
= 48603 52
refl 48409
law 48606
subst 48605 52 1 44245 48607
subst 48604 52 1 44245 48608
mp 48410 48602 48609
mp 48408 6562 48610
intro 48611
gen 48612
mp 1965 48378 48613
intro 48614
dne 48615
gen 48616
mp 2807 48377 48617
intro 48618
= 142 127
= 394 142
= 69 208
imp 48622 89
all 48623
spec 213 59 6562
= 0 59
spec 7887 59 7888
= 246 163
imp 48628 89
all 48629
imp 48630 89
imp 259 48631
imp 523 48632
spec 266 5 6562
spec 48633 1 48634
imp 42855 259
spec 2635 542 6562
spec 48636 5 48637
mp 2725 48638 6562
mp 255 48635 48639
imp 43452 259
spec 2635 127 6562
spec 48641 1 48642
mp 1869 48643 6562
mp 259 48640 48644
mp 263 48627 48645
subst 9502 59 0 6562 9689
mp 48626 48646 48647
intro 48648
mp 100 48625 48649
= 542 394
* 542 208
* 394 208
= 48652 48653
= 32388 48652
= 549 542
imp 48655 48656
= 21444 236
= 720 5
imp 48658 48659
all 48660
spec 244 542 6562
spec 48661 394 48662
spec 48657 1 48663
= 4678 3456
* 549 378
= 48666 1
* 69 542
* 378 549
= 48669 1
* 69 394
* 378 542
= 48672 1
= 1 44776
subst 48674 44783 44926 45023 45021
* 9819 394
* 1147 1
* 17 268
= 48677 48678
spec 11686 17 11687
spec 48679 394 48680
= 48672 10640
refl 48671
law 48683
subst 48682 69 9819 41757 48684
subst 48673 48676 44926 48681 48685
subst 48673 44926 44783 48675 48686
= 1 48672
= 3088 2387
imp 48689 89
all 48690
imp 48691 89
+ 2392 542
= 17 48693
imp 48694 89
all 48695
imp 48696 89
imp 48697 89
imp 48692 48698
imp 48699 89
imp 48700 89
imp 2384 48701
imp 48702 89
imp 48703 89
imp 1493 48704
imp 48705 89
imp 48706 89
all 48707
imp 48708 89
imp 48709 89
all 48710
imp 48711 89
= 47750 720
imp 12107 6907
imp 12138 17815
imp 48715 89
imp 48716 89
imp 7171 48717
imp 48718 89
imp 48719 89
imp 12114 48720
imp 48721 89
imp 48722 89
all 48723
imp 48724 89
imp 48725 89
all 48726
imp 48727 89
imp 48728 89
all 48729
imp 48730 89
imp 48731 89
all 48732
imp 48733 89
imp 12112 48734
imp 48735 89
imp 48714 48736
imp 48737 89
imp 12218 6946
imp 12249 25834
imp 48740 89
imp 48741 89
imp 5547 48742
imp 48743 89
imp 48744 89
imp 12225 48745
imp 48746 89
imp 48747 89
all 48748
imp 48749 89
imp 48750 89
all 48751
imp 48752 89
imp 48753 89
all 48754
imp 48755 89
imp 48756 89
all 48757
imp 48758 89
imp 12223 48759
imp 48760 89
imp 48739 48761
imp 48762 89
+ 720 394
= 48764 1540
= 2032 2094
imp 48766 89
all 48767
imp 48768 89
+ 2099 549
= 17 48770
imp 48771 89
all 48772
imp 48773 89
imp 48774 89
imp 48769 48775
imp 48776 89
imp 48777 89
imp 2090 48778
imp 48779 89
imp 48780 89
imp 1493 48781
imp 48782 89
imp 48783 89
all 48784
imp 48785 89
imp 48786 89
all 48787
imp 48788 89
* 268 542
= 48790 142
imp 42785 48791
imp 48712 48792
imp 48789 48793
imp 48765 48794
imp 48763 48795
imp 12411 7077
imp 12442 25442
imp 48798 89
imp 48799 89
imp 4448 48800
imp 48801 89
imp 48802 89
imp 12418 48803
imp 48804 89
imp 48805 89
all 48806
imp 48807 89
imp 48808 89
all 48809
imp 48810 89
imp 48811 89
all 48812
imp 48813 89
imp 48814 89
all 48815
imp 48816 89
imp 12416 48817
imp 48818 89
imp 48797 48819
imp 48820 89
+ 1540 542
= 48822 1748
= 6641 2057
imp 48824 89
all 48825
imp 48826 89
+ 2062 720
= 17 48828
imp 48829 89
all 48830
imp 48831 89
imp 48832 89
imp 48827 48833
imp 48834 89
imp 48835 89
imp 2053 48836
imp 48837 89
imp 48838 89
imp 1493 48839
imp 48840 89
imp 48841 89
all 48842
imp 48843 89
imp 48844 89
all 48845
imp 48846 89
= 10816 394
imp 43148 48848
imp 2119 48849
imp 48847 48850
imp 48823 48851
imp 48821 48852
all 48853
imp 36532 9068
imp 25786 23642
imp 48856 89
imp 48857 89
imp 3917 48858
imp 48859 89
imp 48860 89
imp 36538 48861
imp 48862 89
imp 48863 89
all 48864
imp 48865 89
imp 48866 89
all 48867
imp 48868 89
imp 48869 89
all 48870
imp 48871 89
imp 48872 89
all 48873
imp 48874 89
imp 36537 48875
imp 48876 89
imp 48855 48877
imp 48878 89
+ 1748 549
= 48880 1970
imp 42855 2121
imp 12054 48882
imp 7040 48883
imp 48881 48884
imp 48879 48885
all 48886
all 48887
imp 36631 23675
imp 25927 23765
imp 48890 89
imp 48891 89
imp 16961 48892
imp 48893 89
imp 48894 89
imp 36637 48895
imp 48896 89
imp 48897 89
all 48898
imp 48899 89
imp 48900 89
all 48901
imp 48902 89
imp 48903 89
all 48904
imp 48905 89
imp 48906 89
all 48907
imp 48908 89
imp 36636 48909
imp 48910 89
imp 48889 48911
imp 48912 89
imp 1869 17811
imp 12138 48914
imp 7171 48915
imp 12114 48916
imp 48913 48917
all 48918
all 48919
all 48920
imp 36734 2037
imp 26062 2125
imp 48923 89
imp 48924 89
imp 17206 48925
imp 48926 89
imp 48927 89
imp 36740 48928
imp 48929 89
imp 48930 89
all 48931
imp 48932 89
imp 48933 89
all 48934
imp 48935 89
imp 48936 89
all 48937
imp 48938 89
imp 48939 89
all 48940
imp 48941 89
imp 36739 48942
imp 48943 89
imp 48922 48944
imp 48945 89
imp 12249 2353
imp 5547 48947
imp 12225 48948
imp 48946 48949
all 48950
all 48951
all 48952
all 48953
= 17624 542
imp 48955 89
all 48956
imp 48957 89
imp 48958 2037
= 2039 2046
imp 48960 89
all 48961
imp 48962 89
= 2044 3778
imp 17669 2128
imp 48965 89
imp 48966 89
imp 48964 48967
imp 48968 89
imp 48969 89
all 48970
imp 48971 89
imp 48972 89
all 48973
imp 48974 89
imp 48975 89
all 48976
imp 48977 89
imp 48978 89
all 48979
imp 48980 89
imp 48963 48981
imp 48982 89
imp 48959 48983
imp 48984 89
imp 4448 2354
imp 22994 48986
imp 48985 48987
all 48988
all 48989
all 48990
all 48991
all 48992
spec 2363 720 6562
spec 48993 549 48994
spec 48954 394 48995
spec 48921 142 48996
spec 48888 127 48997
spec 48854 17 48998
spec 48796 5 48999
mp 48738 49000 6562
mp 48713 49001 6562
mp 48712 49002 6562
mp 2701 49003 6562
mp 1835 49004 6562
subst 48688 48671 127 49005 48684
subst 9495 48671 44783 48687 49006
imp 12107 6946
imp 12138 25834
imp 49009 89
imp 49010 89
imp 7171 49011
imp 49012 89
imp 49013 89
imp 12114 49014
imp 49015 89
imp 49016 89
all 49017
imp 49018 89
imp 49019 89
all 49020
imp 49021 89
imp 49022 89
all 49023
imp 49024 89
imp 49025 89
all 49026
imp 49027 89
imp 12112 49028
imp 49029 89
imp 49008 49030
imp 49031 89
imp 12218 7077
imp 12249 25442
imp 49034 89
imp 49035 89
imp 5547 49036
imp 49037 89
imp 49038 89
imp 12225 49039
imp 49040 89
imp 49041 89
all 49042
imp 49043 89
imp 49044 89
all 49045
imp 49046 89
imp 49047 89
all 49048
imp 49049 89
imp 49050 89
all 49051
imp 49052 89
imp 12223 49053
imp 49054 89
imp 49033 49055
imp 49056 89
* 268 549
= 49058 142
imp 42785 49059
imp 48712 49060
imp 48789 49061
imp 48765 49062
imp 49057 49063
imp 12411 9068
imp 12442 23642
imp 49066 89
imp 49067 89
imp 4448 49068
imp 49069 89
imp 49070 89
imp 12418 49071
imp 49072 89
imp 49073 89
all 49074
imp 49075 89
imp 49076 89
all 49077
imp 49078 89
imp 49079 89
all 49080
imp 49081 89
imp 49082 89
all 49083
imp 49084 89
imp 12416 49085
imp 49086 89
imp 49065 49087
imp 49088 89
= 2120 394
imp 43148 49090
imp 2119 49091
imp 48847 49092
imp 48823 49093
imp 49089 49094
all 49095
imp 36532 23675
imp 25786 23765
imp 49098 89
imp 49099 89
imp 3917 49100
imp 49101 89
imp 49102 89
imp 36538 49103
imp 49104 89
imp 49105 89
all 49106
imp 49107 89
imp 49108 89
all 49109
imp 49110 89
imp 49111 89
all 49112
imp 49113 89
imp 49114 89
all 49115
imp 49116 89
imp 36537 49117
imp 49118 89
imp 49097 49119
imp 49120 89
imp 42855 17811
imp 12054 49122
imp 7040 49123
imp 48881 49124
imp 49121 49125
all 49126
all 49127
imp 36631 23904
imp 25927 23993
imp 49130 89
imp 49131 89
imp 16961 49132
imp 49133 89
imp 49134 89
imp 36637 49135
imp 49136 89
imp 49137 89
all 49138
imp 49139 89
imp 49140 89
all 49141
imp 49142 89
imp 49143 89
all 49144
imp 49145 89
imp 49146 89
all 49147
imp 49148 89
imp 36636 49149
imp 49150 89
imp 49129 49151
imp 49152 89
imp 1869 25830
imp 12138 49154
imp 7171 49155
imp 12114 49156
imp 49153 49157
all 49158
all 49159
all 49160
spec 48954 542 48995
spec 49161 142 49162
spec 49128 127 49163
spec 49096 17 49164
spec 49064 5 49165
mp 49032 49166 6562
mp 48713 49167 6562
mp 48712 49168 6562
mp 2701 49169 6562
mp 1835 49170 6562
subst 48670 127 44783 49007 49171
* 5 12894
= 1 48669
* 9819 542
spec 48679 542 48680
= 48669 11693
refl 48668
law 49178
subst 49177 69 9819 41757 49179
subst 48670 49175 49173 49176 49180
subst 49174 48668 49173 49181 49179
* 542 9819
* 549 1147
= 49184 1
* 5 34233
* 549 127
* 17 49187
= 49188 70
= 4678 11693
spec 66 542 6562
spec 49190 17 49191
refl 49186
law 49193
subst 49189 34233 12894 49192 49194
* 3045 17
* 17 4678
= 44899 49197
spec 11686 542 11687
spec 49198 17 49199
* 3454 17
* 549 17
* 49202 127
= 49203 6020
spec 49190 5 49191
refl 49201
law 49206
subst 49204 3454 3045 49205 49207
= 1 49203
* 49202 1
* 549 70
= 49210 49211
* 3366 1
* 720 59
= 49213 49214
all 49215
spec 86 542 6562
spec 49216 5 49217
spec 49212 17 49218
subst 49209 49201 49183 49219 49207
subst 49185 49201 49196 49208 49220
subst 49185 49196 49186 49200 49221
subst 49185 49186 49173 49195 49222
= 48666 4678
* 542 69
refl 49225
law 49226
subst 49224 69 9819 41757 49227
subst 48667 49183 49173 49223 49228
subst 48667 49173 48668 49182 49229
subst 48667 48668 44783 49172 49230
subst 48665 69 208 6562 49231
mp 48654 48664 49232
mp 48651 6562 49233
intro 49234
gen 49235
mp 48624 48650 49236
intro 49237
dne 49238
mp 48621 6562 49239
intro 49240
gen 49241
mp 43428 43429 49242
intro 49243
dne 49244
mp 48620 6562 49245
intro 49246
gen 49247
mp 42787 42788 49248
intro 49249
dne 49250
mp 12893 6562 49251
intro 49252
gen 49253
mp 42787 42788 49254
intro 49255
dne 49256
mp 37 6562 49257
intro 49258
gen 49259
mp 2674 47650 49260
intro 49261
dne 49262
mp 119 6562 49263
intro 49264
spec 48303 1 48304
mp 1379 49266 6562
mp 2774 49267 6562
subst 1243 1 0 49268 9498
subst 1017 0 1 49269 48307
mp 119 6562 49270
intro 49271
mp 47633 49265 49272
intro 49273
dne 49274
intro 49275
intro 49276
gen 49277
gen 49278
gen 49279
gen 49280
mp 2780 48619 49281
intro 49282
mp 2641 6562 6562
intro 49284
intro 49285
mp 2664 6562 49286
intro 49287
dne 49288
mp 2640 49289 6562
intro 49290
intro 49291
gen 49292
gen 49293
gen 49294
mp 2670 49283 49295
intro 49296
imp 2298 259
all 49298
imp 2635 49299
all 49300
imp 2272 259
all 49302
ind 2635
subst 1243 1 51 44431 9498
spec 250 0 6562
subst 259 51 1 49305 49306
intro 49307
gen 49308
mp 49303 49304 49309
subst 797 5 2313 6562 9788
= 246 598
imp 49312 89
all 49313
imp 49314 89
imp 259 49315
imp 4093 49316
spec 266 183 6562
spec 49317 1 49318
spec 250 17 6562
mp 30589 49319 49320
imp 1869 259
spec 49322 1 6562
mp 2312 49323 6562
mp 259 49321 49324
subst 259 2313 5 49311 49325
intro 49326
mp 2314 49327 44592
intro 49328
mp 2312 49329 44600
intro 49330
mp 2317 49331 6562
mp 255 6562 49332
intro 49333
gen 49334
mp 2319 44464 49335
intro 49336
dne 49337
intro 49338
gen 49339
intro 49340
gen 49341
mp 49301 49310 49342
mp 2636 49297 49343
intro 49344
imp 45497 47373
imp 45528 47385
imp 49347 89
imp 49348 89
imp 4170 49349
imp 49350 89
imp 49351 89
imp 45504 49352
imp 49353 89
imp 49354 89
all 49355
imp 49356 89
imp 49357 89
all 49358
imp 49359 89
imp 49360 89
all 49361
imp 49362 89
imp 49363 89
all 49364
imp 49365 89
imp 45502 49366
imp 49367 89
imp 49346 49368
imp 49369 89
= 3424 0
imp 45583 49371
* 59 23167
= 49373 17
imp 49374 89
imp 1869 49375
imp 49376 89
imp 49377 89
imp 45614 49378
imp 49379 89
imp 49380 89
imp 14897 49381
imp 49382 89
imp 49383 89
imp 45590 49384
imp 49385 89
imp 49386 89
all 49387
imp 49388 89
imp 49389 89
all 49390
imp 49391 89
imp 49392 89
all 49393
imp 49394 89
imp 49395 89
all 49396
imp 49397 89
imp 45588 49398
imp 49399 89
imp 49372 49400
imp 49401 89
imp 47870 31649
* 59 23203
= 49404 17
imp 49405 89
imp 1869 49406
imp 49407 89
imp 49408 89
imp 47842 49409
imp 49410 89
imp 49411 89
imp 16259 49412
imp 49413 89
imp 49414 89
imp 47876 49415
imp 49416 89
imp 49417 89
all 49418
imp 49419 89
imp 49420 89
all 49421
imp 49422 89
imp 49423 89
all 49424
imp 49425 89
imp 49426 89
all 49427
imp 49428 89
imp 47875 49429
imp 49430 89
imp 49403 49431
imp 49432 89
* 593 1
* 1843 49434
* 49435 1746
* 1808 17
= 49436 49437
* 1773 127
s 49439
+ 49440 1
= 49441 11729
imp 49442 89
all 49443
imp 49444 89
+ 11734 49439
= 17 49446
imp 49447 89
all 49448
imp 49449 89
imp 49450 89
imp 49445 49451
imp 49452 89
imp 49453 89
imp 17380 49454
imp 49455 89
imp 49456 89
imp 1493 49457
imp 49458 89
imp 49459 89
all 49460
imp 49461 89
imp 49462 89
all 49463
imp 49464 89
* 1978 142
s 49466
+ 49467 1
= 49468 2828
imp 49469 89
all 49470
imp 49471 89
+ 2833 49466
= 17 49473
imp 49474 89
all 49475
imp 49476 89
imp 49477 89
imp 49472 49478
imp 49479 89
imp 49480 89
imp 2825 49481
imp 49482 89
imp 49483 89
imp 1493 49484
imp 49485 89
imp 49486 89
all 49487
imp 49488 89
imp 49489 89
all 49490
imp 49491 89
* 2420 394
s 49493
+ 49494 1
= 49495 2498
imp 49496 89
all 49497
imp 49498 89
+ 2503 49493
= 17 49500
imp 49501 89
all 49502
imp 49503 89
imp 49504 89
imp 49499 49505
imp 49506 89
imp 49507 89
imp 2495 49508
imp 49509 89
imp 49510 89
imp 1493 49511
imp 49512 89
imp 49513 89
all 49514
imp 49515 89
imp 49516 89
all 49517
imp 49518 89
+ 1606 593
= 49520 1808
+ 1808 1606
= 49522 1773
* 2385 542
s 49524
+ 49525 1
= 49526 2569
imp 49527 89
all 49528
imp 49529 89
+ 2574 49524
= 17 49531
imp 49532 89
all 49533
imp 49534 89
imp 49535 89
imp 49530 49536
imp 49537 89
imp 49538 89
imp 2566 49539
imp 49540 89
imp 49541 89
imp 1493 49542
imp 49543 89
imp 49544 89
all 49545
imp 49546 89
imp 49547 89
all 49548
imp 49549 89
imp 2825 11798
imp 49551 89
imp 49552 89
imp 1493 49553
imp 49554 89
imp 49555 89
all 49556
imp 49557 89
imp 49558 89
all 49559
imp 49560 89
* 49437 1
* 49562 2595
= 49563 49439
= 17712 1773
imp 49565 89
all 49566
imp 49567 89
= 2595 0
imp 49568 49569
= 6641 1978
imp 49571 89
all 49572
imp 49573 89
= 27131 2092
* 59 34268
= 49576 17
imp 49577 89
imp 1869 49578
imp 49579 89
imp 49580 89
imp 27156 49581
imp 49582 89
imp 49583 89
imp 17884 49584
imp 49585 89
imp 49586 89
imp 49575 49587
imp 49588 89
imp 49589 89
all 49590
imp 49591 89
imp 49592 89
all 49593
imp 49594 89
imp 49595 89
all 49596
imp 49597 89
imp 49598 89
all 49599
imp 49600 89
imp 49574 49601
imp 49602 89
imp 49570 49603
imp 49604 89
imp 49564 49605
imp 49561 49606
imp 49519 49607
imp 49550 49608
imp 49523 49609
+ 1773 1808
= 49611 1978
* 2092 549
s 49613
+ 49614 1
= 49615 4145
imp 49616 89
all 49617
imp 49618 89
+ 4150 49613
= 17 49620
imp 49621 89
all 49622
imp 49623 89
imp 49624 89
imp 49619 49625
imp 49626 89
imp 49627 89
imp 4142 49628
imp 49629 89
imp 49630 89
imp 1493 49631
imp 49632 89
imp 49633 89
all 49634
imp 49635 89
imp 49636 89
all 49637
imp 49638 89
imp 2495 11842
imp 49640 89
imp 49641 89
imp 1493 49642
imp 49643 89
imp 49644 89
all 49645
imp 49646 89
imp 49647 89
all 49648
imp 49649 89
= 47380 49466
= 18200 1978
imp 49652 89
all 49653
imp 49654 89
= 23132 0
imp 49655 49656
= 6683 2420
imp 49658 89
all 49659
imp 49660 89
= 28837 2055
+ 1748 1540
* 59 49663
= 49664 17
imp 49665 89
imp 1869 49666
imp 49667 89
imp 49668 89
imp 28862 49669
imp 49670 89
imp 49671 89
imp 18364 49672
imp 49673 89
imp 49674 89
imp 49662 49675
imp 49676 89
imp 49677 89
all 49678
imp 49679 89
imp 49680 89
all 49681
imp 49682 89
imp 49683 89
all 49684
imp 49685 89
imp 49686 89
all 49687
imp 49688 89
imp 49661 49689
imp 49690 89
imp 49657 49691
imp 49692 89
imp 49651 49693
imp 49650 49694
imp 45528 49695
imp 49639 49696
imp 49612 49697
all 49698
+ 1978 1773
= 49700 2420
= 695 2569
imp 49702 89
all 49703
imp 49704 89
+ 2574 127
= 17 49706
imp 49707 89
all 49708
imp 49709 89
imp 49710 89
imp 49705 49711
imp 49712 89
imp 49713 89
imp 2566 49714
imp 49715 89
imp 49716 89
imp 1493 49717
imp 49718 89
imp 49719 89
all 49720
imp 49721 89
imp 49722 89
all 49723
imp 49724 89
= 18670 2420
imp 49726 89
all 49727
imp 49728 89
= 23167 0
imp 49729 49730
= 5428 2385
imp 49732 89
all 49733
imp 49734 89
= 26282 3989
+ 1970 1748
* 59 49737
= 49738 17
imp 49739 89
imp 1869 49740
imp 49741 89
imp 49742 89
imp 26307 49743
imp 49744 89
imp 49745 89
imp 18836 49746
imp 49747 89
imp 49748 89
imp 49736 49749
imp 49750 89
imp 49751 89
all 49752
imp 49753 89
imp 49754 89
all 49755
imp 49756 89
imp 49757 89
all 49758
imp 49759 89
imp 49760 89
all 49761
imp 49762 89
imp 49735 49763
imp 49764 89
imp 49731 49765
imp 49766 89
imp 49374 49767
imp 49725 49768
imp 45614 49769
imp 14897 49770
imp 49701 49771
all 49772
all 49773
= 23203 0
imp 36563 49775
+ 2091 1970
* 59 49777
= 49778 17
imp 49779 89
imp 1869 49780
imp 49781 89
imp 49782 89
imp 26468 49783
imp 49784 89
imp 49785 89
imp 19308 49786
imp 49787 89
imp 49788 89
imp 36569 49789
imp 49790 89
imp 49791 89
all 49792
imp 49793 89
imp 49794 89
all 49795
imp 49796 89
imp 49797 89
all 49798
imp 49799 89
imp 49800 89
all 49801
imp 49802 89
imp 36568 49803
imp 49804 89
imp 49776 49805
imp 49806 89
imp 49405 49807
imp 1869 49808
imp 47842 49809
imp 16259 49810
imp 47876 49811
all 49812
all 49813
all 49814
imp 36597 2037
imp 26601 2125
imp 49817 89
imp 49818 89
imp 25571 49819
imp 49820 89
imp 49821 89
imp 36603 49822
imp 49823 89
imp 49824 89
all 49825
imp 49826 89
imp 49827 89
all 49828
imp 49829 89
imp 49830 89
all 49831
imp 49832 89
imp 49833 89
all 49834
imp 49835 89
imp 36602 49836
imp 49837 89
imp 49816 49838
imp 49839 89
imp 2031 49840
imp 1869 49841
imp 27156 49842
imp 17884 49843
imp 49575 49844
all 49845
all 49846
all 49847
all 49848
= 1968 2055
= 25618 542
imp 49851 89
all 49852
imp 49853 89
imp 49854 2037
= 2039 3989
imp 49856 89
all 49857
imp 49858 89
= 2044 4421
imp 25663 2128
imp 49861 89
imp 49862 89
imp 49860 49863
imp 49864 89
imp 49865 89
all 49866
imp 49867 89
imp 49868 89
all 49869
imp 49870 89
imp 49871 89
all 49872
imp 49873 89
imp 49874 89
all 49875
imp 49876 89
imp 49859 49877
imp 49878 89
imp 49855 49879
imp 49880 89
imp 2031 49881
imp 1869 49882
imp 2029 49883
imp 18364 49884
imp 49850 49885
all 49886
all 49887
all 49888
all 49889
all 49890
spec 2160 1808 6562
spec 49891 1606 49892
spec 49849 1746 49893
spec 49815 593 49894
spec 49774 49437 49895
spec 49699 1843 49896
spec 49610 49434 49897
= 49522 1
+ 1606 394
s 49900
+ 1808 542
s 49902
= 49903 208
refl 49901
law 49905
subst 49904 49900 549 6562 49906
+ 394 542
+ 51 49908
+ 51 49909
= 1 49903
= 49903 1
+ 49909 51
+ 542 549
+ 51 49914
+ 49915 51
= 49916 1
+ 49908 51
+ 51 49918
+ 49914 51
+ 51 49920
= 49921 246
= 49920 1
+ 394 24618
spec 24545 542 24551
+ 394 24648
+ 542 28462
= 49927 2039
refl 49926
law 49929
subst 49928 24648 24618 35775 49930
+ 49914 1
+ 542 7209
= 49932 49933
spec 24572 542 24573
spec 49934 51 49935
subst 49923 49926 49924 49931 49936
subst 49923 49924 49909 49925 49937
refl 49919
law 49939
subst 49922 49918 49909 49938 49940
+ 49915 1
+ 51 49932
= 49942 49943
+ 51 8
= 42360 49945
all 49946
spec 23 51 6562
spec 49947 49908 49948
spec 49944 51 49949
subst 49917 49919 49910 49941 49950
s 49909
= 1 49916
+ 49909 0
s 49954
+ 49915 0
s 49956
= 49957 208
add0 49909
law 49959
refl 49955
law 49961
subst 49958 49954 49909 49960 49962
addS 49909 0
law 49964
subst 49917 49955 49952 49963 49965
refl 49913
law 49967
subst 49953 49913 49952 49966 49968
= 49902 1
+ 24618 394
+ 28435 542
= 49972 1
+ 51 23132
+ 51 23167
= 49975 246
spec 35773 394 35774
refl 49974
law 49978
subst 49976 23132 49908 49977 49979
+ 28435 1
= 49981 35678
spec 49947 542 49948
spec 49982 394 49983
subst 49973 49974 49909 49980 49984
= 49902 24600
refl 49900
law 49987
subst 49986 1606 24618 35790 49988
subst 49970 49971 49909 49985 49989
subst 49904 49900 49909 49990 49906
subst 49912 49952 49913 49969 49991
subst 49912 49913 49910 49951 49992
subst 49911 49901 49910 49993 49906
+ 24618 24616
+ 28435 24618
= 49996 1
+ 542 24616
+ 51 49998
+ 549 24618
+ 51 50000
= 50001 246
= 50000 1
spec 35679 394 35685
subst 50003 49974 49909 49980 50004
refl 49999
law 50006
subst 50002 49998 49909 50005 50007
spec 49982 24616 49983
subst 49997 49999 49910 50008 50009
+ 24618 593
+ 28435 1606
= 50012 49981
refl 50011
law 50014
subst 50013 593 24616 24667 50015
= 49522 24671
refl 49520
law 50018
subst 50017 1606 24618 35790 50019
subst 49899 50011 49995 50016 50020
subst 49899 49995 49910 50010 50021
subst 49899 49910 49901 49994 50022
subst 49899 49901 1808 49907 50023
mp 49521 49898 50024
* 2385 127
s 50026
+ 50027 1
= 50028 2569
imp 50029 89
all 50030
imp 50031 89
+ 2574 50026
= 17 50033
imp 50034 89
all 50035
imp 50036 89
imp 50037 89
imp 50032 50038
imp 50039 89
imp 50040 89
imp 2566 50041
imp 50042 89
imp 50043 89
imp 1493 50044
imp 50045 89
imp 50046 89
all 50047
imp 50048 89
imp 50049 89
all 50050
imp 50051 89
imp 42984 50052
spec 1962 549 6562
spec 50053 17 50054
mp 2701 50055 6562
mp 49519 50025 50056
* 2420 127
s 50058
+ 50059 1
= 50060 2498
imp 50061 89
all 50062
imp 50063 89
+ 2503 50058
= 17 50065
imp 50066 89
all 50067
imp 50068 89
imp 50069 89
imp 50064 50070
imp 50071 89
imp 50072 89
imp 2495 50073
imp 50074 89
imp 50075 89
imp 1493 50076
imp 50077 89
imp 50078 89
all 50079
imp 50080 89
imp 50081 89
all 50082
imp 50083 89
imp 42855 50084
spec 1962 542 6562
spec 50085 5 50086
mp 2725 50087 6562
mp 49492 50057 50088
* 1978 127
s 50090
+ 50091 1
= 50092 2828
imp 50093 89
all 50094
imp 50095 89
+ 2833 50090
= 17 50097
imp 50098 89
all 50099
imp 50100 89
imp 50101 89
imp 50096 50102
imp 50103 89
imp 50104 89
imp 2825 50105
imp 50106 89
imp 50107 89
imp 1493 50108
imp 50109 89
imp 50110 89
all 50111
imp 50112 89
imp 50113 89
all 50114
imp 50115 89
imp 43148 50116
spec 1962 394 6562
spec 50117 1 50118
mp 42785 50119 6562
mp 49465 50089 50120
* 49437 1843
* 50122 2595
= 50123 1
* 5 49434
* 50125 142
* 1606 50126
* 1843 1
* 50128 127
* 593 50129
+ 50127 50130
* 17 1843
* 50132 394
* 1808 50133
* 49437 5
* 50135 142
* 1606 50136
+ 50134 50137
= 50138 1
* 1606 17
+ 50140 13016
* 1808 127
+ 50142 13373
* 208 127
= 50143 50144
= 1 49902
subst 50146 49900 549 6562 49988
subst 8732 549 49900 50147 21525
= 50143 1
+ 1137 12894
+ 17 50150
+ 17 50151
* 49901 17
* 49903 127
= 1 50154
= 50154 1
* 49910 17
+ 51 49915
* 50158 127
= 50159 1
* 49909 17
+ 9391 50161
* 49915 127
+ 9289 50163
= 50164 1
+ 17 50161
+ 127 50163
= 50167 128
= 50163 1
* 49908 17
+ 9391 50170
* 49914 127
+ 9289 50172
= 50173 1
+ 17 50170
+ 127 50172
= 50176 128
= 50172 1
+ 17451 34233
+ 42927 49187
= 50180 1
+ 1137 34233
+ 6134 49187
+ 6134 1
= 50183 50184
refl 50182
law 50186
subst 50185 34233 12894 49192 50187
+ 1 49187
= 50180 50189
refl 50179
law 50191
subst 50190 17451 1137 44821 50192
subst 50181 50182 50150 50188 50193
* 49914 1
+ 3456 4678
= 50195 50196
* 24569 1
+ 4678 59
= 50198 50199
all 50200
spec 80 394 6562
spec 50201 542 50202
spec 50197 17 50203
subst 50178 50179 50150 50194 50204
refl 50175
law 50206
subst 50177 50170 50150 50205 50207
+ 1 50172
= 50173 50209
spec 56 17 6562
refl 50171
law 50212
subst 50210 9391 17 50211 50213
subst 50174 50175 50151 50208 50214
* 49915 1
+ 55 50195
= 50216 50217
spec 44154 49908 44155
spec 50218 17 50219
subst 50169 50171 50151 50215 50220
refl 50166
law 50222
subst 50168 50161 50151 50221 50223
+ 1 50163
= 50164 50225
refl 50162
law 50227
subst 50226 9391 17 50211 50228
subst 50165 50166 50152 50224 50229
* 50158 1
+ 55 50216
= 50231 50232
spec 44154 49909 44155
spec 50233 17 50234
subst 50160 50162 50152 50230 50235
= 50154 6020
refl 50153
law 50238
subst 50237 49901 49910 49993 50239
subst 50156 50157 50152 50236 50240
subst 50155 50153 50152 50241 50239
+ 17 12894
+ 17 1137
+ 50243 50244
+ 127 8612
+ 127 6134
+ 50246 50247
= 50248 1
+ 12894 50244
+ 17 50250
+ 8612 50247
+ 127 50252
= 50253 128
= 50252 1
+ 12894 1137
+ 17 50256
+ 8612 6134
+ 127 50258
= 50259 128
+ 8612 1
+ 1 8612
= 50261 50262
spec 15 12894 6562
spec 50263 1137 50264
refl 50257
law 50266
subst 50260 50256 50150 50265 50267
+ 8612 128
+ 127 50261
= 50269 50270
* 142 720
+ 50272 8
+ 50272 1
+ 5 50274
= 50273 50275
all 50276
spec 34 12894 6562
spec 50277 17 50278
spec 50271 1137 50279
subst 50255 50257 50151 50268 50280
refl 50251
law 50282
subst 50254 50250 50151 50281 50283
+ 50246 1
= 50285 50270
spec 44189 12894 44190
spec 50286 50244 50287
subst 50249 50251 50152 50284 50288
+ 50243 13016
+ 50246 13373
= 50291 50285
= 13373 1
* 24616 17
* 24618 127
= 50295 1
+ 9391 17451
+ 9289 42927
= 50298 1
+ 17 17451
+ 127 42927
= 50301 128
refl 50300
law 50303
subst 50302 17451 1137 44821 50304
+ 1 42927
= 50298 50306
refl 50297
law 50308
subst 50307 9391 17 50211 50309
subst 50299 50300 50244 50305 50310
* 24618 1
+ 55 3456
= 50312 50313
spec 44154 394 44155
spec 50314 17 50315
subst 50296 50297 50244 50311 50316
= 13373 6020
refl 13016
law 50319
subst 50318 593 24616 24667 50320
subst 50293 50294 50244 50317 50321
refl 50290
law 50323
subst 50292 13016 50244 50322 50324
+ 1 13373
= 50143 50326
= 50142 1
* 24618 17
* 28435 127
= 50330 1
+ 9391 34233
+ 9289 49187
= 50333 1
+ 17 34233
+ 127 49187
= 50336 128
refl 50335
law 50338
subst 50337 34233 12894 49192 50339
= 50333 50189
refl 50332
law 50342
subst 50341 9391 17 50211 50343
subst 50334 50335 50243 50340 50344
* 28435 1
+ 55 4678
= 50346 50347
spec 44154 542 44155
spec 50348 17 50349
subst 50331 50332 50243 50345 50350
= 50142 6020
refl 50140
law 50353
subst 50352 1606 24618 35790 50354
subst 50328 50329 50243 50351 50355
refl 50141
law 50357
subst 50327 50140 50243 50356 50358
subst 50149 50290 50245 50325 50359
subst 50149 50245 50152 50289 50360
subst 50149 50152 50153 50242 50361
subst 50145 49900 549 50148 50362
* 1808 1
+ 50364 50137
= 50365 50143
= 1 50133
+ 542 593
= 50368 549
imp 12023 2037
imp 7040 48529
imp 50371 89
imp 50372 89
imp 12030 50373
imp 50374 89
imp 50375 89
all 50376
imp 50377 89
imp 50378 89
all 50379
imp 50380 89
imp 50381 89
all 50382
imp 50383 89
imp 50384 89
all 50385
imp 50386 89
imp 12028 50387
imp 50388 89
imp 50370 50389
imp 50390 89
+ 549 1606
= 50392 720
* 70 394
= 50394 127
imp 49561 50395
imp 2701 50396
imp 48712 50397
imp 50393 50398
imp 48738 50399
+ 720 1808
= 50401 1540
= 3197 142
imp 49650 50403
imp 3341 50404
imp 48789 50405
imp 50402 50406
imp 48763 50407
all 50408
+ 1540 1773
= 50410 1748
imp 49725 10817
imp 2119 50412
imp 2082 50413
imp 50411 50414
imp 48821 50415
all 50416
all 50417
imp 1869 2121
imp 12054 50419
imp 7040 50420
imp 12030 50421
imp 48879 50422
all 50423
all 50424
all 50425
imp 36631 2037
imp 16961 40692
imp 50428 89
imp 50429 89
imp 36637 50430
imp 50431 89
imp 50432 89
all 50433
imp 50434 89
imp 50435 89
all 50436
imp 50437 89
imp 50438 89
all 50439
imp 50440 89
imp 50441 89
all 50442
imp 50443 89
imp 36636 50444
imp 50445 89
imp 50427 50446
imp 50447 89
imp 7171 43313
imp 12114 50449
imp 50448 50450
all 50451
all 50452
all 50453
all 50454
= 17161 542
imp 50456 89
all 50457
imp 50458 89
imp 50459 2037
= 2039 2083
imp 50461 89
all 50462
imp 50463 89
= 2044 4309
imp 17206 2128
imp 50466 89
imp 50467 89
imp 50465 50468
imp 50469 89
imp 50470 89
all 50471
imp 50472 89
imp 50473 89
all 50474
imp 50475 89
imp 50476 89
all 50477
imp 50478 89
imp 50479 89
all 50480
imp 50481 89
imp 50464 50482
imp 50483 89
imp 50460 50484
imp 50485 89
imp 5547 2354
imp 7399 50487
imp 50486 50488
all 50489
all 50490
all 50491
all 50492
all 50493
spec 2363 549 6562
spec 50494 542 50495
spec 50455 142 50496
spec 50426 593 50497
spec 50418 17 50498
spec 50409 5 50499
spec 50400 49434 50500
mp 50391 50501 6562
= 50392 1
subst 50146 49900 49909 49990 49988
= 50392 7209
refl 50368
law 50506
subst 50505 593 24616 24667 50507
subst 50503 49998 49909 50005 50508
subst 50503 49909 49900 50504 50509
subst 50503 49900 549 6562 50510
mp 50369 50502 50511
mp 2701 50512 6562
mp 2725 50513 6562
mp 49465 50514 50120
refl 50126
law 50516
subst 50367 50126 17 50515 50517
* 1606 1
+ 50142 50519
= 50520 50143
= 1 50136
= 49900 549
imp 47815 1054
imp 47842 10821
imp 50525 89
imp 50526 89
imp 7040 50527
imp 50528 89
imp 50529 89
imp 47818 50530
imp 50531 89
imp 50532 89
all 50533
imp 50534 89
imp 50535 89
all 50536
imp 50537 89
imp 50538 89
all 50539
imp 50540 89
imp 50541 89
all 50542
imp 50543 89
imp 14936 50544
imp 50545 89
imp 50524 50546
imp 50547 89
= 6683 1773
imp 50549 89
all 50550
imp 50551 89
imp 50552 2037
= 27131 2091
imp 27156 2125
imp 50555 89
imp 50556 89
imp 7171 50557
imp 50558 89
imp 50559 89
imp 50554 50560
imp 50561 89
imp 50562 89
all 50563
imp 50564 89
imp 50565 89
all 50566
imp 50567 89
imp 50568 89
all 50569
imp 50570 89
imp 50571 89
all 50572
imp 50573 89
imp 15126 50574
imp 50575 89
imp 50553 50576
imp 50577 89
= 49902 720
* 49562 142
= 50580 127
imp 43148 50581
imp 49519 50582
imp 48712 50583
imp 50579 50584
imp 50578 50585
= 5428 1978
imp 50587 89
all 50588
imp 50589 89
imp 50590 6907
= 28837 2054
imp 28862 17815
imp 50593 89
imp 50594 89
imp 5547 50595
imp 50596 89
imp 50597 89
imp 50592 50598
imp 50599 89
imp 50600 89
all 50601
imp 50602 89
imp 50603 89
all 50604
imp 50605 89
imp 50606 89
all 50607
imp 50608 89
imp 50609 89
all 50610
imp 50611 89
imp 15321 50612
imp 50613 89
imp 50591 50614
imp 50615 89
+ 1773 549
= 50617 1540
imp 45528 43208
imp 48789 50619
imp 50618 50620
imp 50616 50621
all 50622
= 4403 2420
imp 50624 89
all 50625
imp 50626 89
imp 50627 6946
= 26282 2083
imp 4448 26310
imp 50630 89
imp 50631 89
imp 50629 50632
imp 50633 89
imp 50634 89
all 50635
imp 50636 89
imp 50637 89
all 50638
imp 50639 89
imp 50640 89
all 50641
imp 50642 89
imp 50643 89
all 50644
imp 50645 89
imp 15509 50646
imp 50647 89
imp 50628 50648
imp 50649 89
+ 1978 720
= 50651 1748
imp 45614 43241
imp 2082 50653
imp 50652 50654
imp 50650 50655
all 50656
all 50657
imp 34139 7077
imp 3917 36572
imp 50660 89
imp 50661 89
imp 34141 50662
imp 50663 89
imp 50664 89
all 50665
imp 50666 89
imp 50667 89
all 50668
imp 50669 89
imp 50670 89
all 50671
imp 50672 89
imp 50673 89
all 50674
imp 50675 89
imp 15663 50676
imp 50677 89
imp 50659 50678
imp 50679 89
imp 47842 43278
imp 7040 50681
imp 47818 50682
imp 50680 50683
all 50684
all 50685
all 50686
imp 36665 2037
imp 16961 49819
imp 50689 89
imp 50690 89
imp 36671 50691
imp 50692 89
imp 50693 89
all 50694
imp 50695 89
imp 50696 89
all 50697
imp 50698 89
imp 50699 89
all 50700
imp 50701 89
imp 50702 89
all 50703
imp 50704 89
imp 36670 50705
imp 50706 89
imp 50688 50707
imp 50708 89
imp 27156 2353
imp 7171 50710
imp 50554 50711
imp 50709 50712
all 50713
all 50714
all 50715
all 50716
spec 50494 1606 50495
spec 50717 127 50718
spec 50687 394 50719
spec 50658 17 50720
spec 50623 1843 50721
spec 50586 1 50722
mp 50548 50723 6562
mp 50523 50724 6562
mp 2701 50725 6562
mp 49492 50726 50088
mp 42785 50727 6562
refl 50129
law 50729
subst 50522 50129 17 50728 50730
subst 50521 17 50129 50731 50358
subst 50366 17 50126 50518 50732
subst 50139 50141 49437 50363 50733
* 5 1614
* 1 50735
* 394 542
* 127 50737
* 5 50738
* 1 50739
* 1 44879
* 1 27210
* 5 9347
* 1 50743
* 142 50737
* 5 50745
* 1 50746
* 5 11658
* 1 50748
+ 50747 50749
+ 50744 50750
+ 50742 50751
+ 50741 50752
+ 50740 50753
+ 50736 50754
+ 43016 50755
= 1 50138
+ 50740 50741
+ 50736 50758
+ 43016 50759
+ 50752 50760
* 17 50737
* 5 50762
* 394 10028
* 17 50764
* 5 50765
* 17 11660
* 5 50767
+ 50766 50768
+ 50763 50769
+ 44926 50770
* 5 1142
* 17 11658
* 5 50773
* 142 10028
* 17 50775
* 5 50776
* 17 11974
* 5 50778
+ 50777 50779
+ 50774 50780
+ 50772 50781
+ 50771 50782
= 50783 1
+ 50741 50751
+ 50740 50785
+ 50736 50786
+ 43016 50787
+ 50742 50788
+ 50779 50770
+ 50777 50790
+ 50774 50791
+ 50772 50792
+ 44926 50793
= 50794 1
+ 50742 50787
+ 43016 50796
+ 44926 50792
+ 50772 50798
+ 50772 1
= 50799 50800
= 50798 1
+ 50742 50786
+ 50736 50803
+ 44926 50791
+ 50774 50805
+ 50774 1
= 50806 50807
= 50805 1
+ 50742 50785
+ 50740 50810
+ 44926 50790
+ 50777 50812
+ 50777 1
= 50813 50814
+ 50779 1
+ 44926 50816
+ 44926 1
+ 50779 50818
= 50817 50819
+ 44940 8
+ 5 44942
= 50821 50822
all 50823
spec 34 50742 6562
spec 50824 50741 50825
spec 50820 50751 50826
refl 50811
law 50828
subst 50815 50810 50753 50827 50829
+ 44926 50814
+ 50777 50818
= 50831 50832
spec 50824 50740 50825
spec 50833 50785 50834
subst 50809 50811 50754 50830 50835
refl 50804
law 50837
subst 50808 50803 50754 50836 50838
+ 44926 50807
+ 50774 50818
= 50840 50841
spec 50824 50736 50825
spec 50842 50786 50843
subst 50802 50804 50755 50839 50844
refl 50797
law 50846
subst 50801 50796 50755 50845 50847
+ 44926 50800
+ 50772 50818
= 50849 50850
spec 50824 43016 50825
spec 50851 50787 50852
subst 50795 50797 50756 50848 50853
+ 50751 50760
+ 50742 50855
+ 50770 50782
+ 44926 50857
= 50858 50818
= 50857 1
+ 50741 50750
+ 50740 50861
+ 50736 50862
+ 43016 50863
+ 50744 50864
+ 50779 50769
+ 50777 50866
+ 50774 50867
+ 50772 50868
+ 50763 50869
= 50870 1
+ 50744 50863
+ 43016 50872
+ 50763 50868
+ 50772 50874
= 50875 50800
= 50874 1
+ 50744 50862
+ 50736 50878
+ 50763 50867
+ 50774 50880
= 50881 50807
= 50880 1
+ 50744 50861
+ 50740 50884
+ 50763 50866
+ 50777 50886
= 50887 50814
+ 50763 50816
+ 50763 1
+ 50779 50890
= 50889 50891
* 127 10028
* 17 50893
+ 50894 8
+ 50894 1
+ 5 50896
= 50895 50897
all 50898
spec 34 50744 6562
spec 50899 50741 50900
spec 50892 50750 50901
refl 50885
law 50903
subst 50888 50884 50785 50902 50904
+ 50763 50814
+ 50777 50890
= 50906 50907
spec 50899 50740 50900
spec 50908 50861 50909
subst 50883 50885 50786 50905 50910
refl 50879
law 50912
subst 50882 50878 50786 50911 50913
+ 50763 50807
+ 50774 50890
= 50915 50916
spec 50899 50736 50900
spec 50917 50862 50918
subst 50877 50879 50787 50914 50919
refl 50873
law 50921
subst 50876 50872 50787 50920 50922
+ 50763 50800
+ 50772 50890
= 50924 50925
spec 50899 43016 50900
spec 50926 50863 50927
subst 50871 50873 50788 50923 50928
+ 50750 50760
+ 50744 50930
+ 50769 50782
+ 50763 50932
= 50933 50890
= 50932 1
+ 50741 50749
+ 50740 50936
+ 50736 50937
+ 43016 50938
+ 50747 50939
+ 50779 50768
+ 50777 50941
+ 50774 50942
+ 50772 50943
+ 50766 50944
= 50945 1
+ 50747 50938
+ 43016 50947
+ 50766 50943
+ 50772 50949
= 50950 50800
= 50949 1
+ 50747 50937
+ 50736 50953
+ 50766 50942
+ 50774 50955
= 50956 50807
= 50955 1
+ 50747 50936
+ 50740 50959
+ 50766 50941
+ 50777 50961
= 50962 50814
+ 50766 50816
+ 50766 1
+ 50779 50965
= 50964 50966
* 542 10326
* 127 50968
* 17 50969
+ 50970 8
+ 50970 1
+ 5 50972
= 50971 50973
all 50974
spec 34 50747 6562
spec 50975 50741 50976
spec 50967 50749 50977
refl 50960
law 50979
subst 50963 50959 50861 50978 50980
+ 50766 50814
+ 50777 50965
= 50982 50983
spec 50975 50740 50976
spec 50984 50936 50985
subst 50958 50960 50862 50981 50986
refl 50954
law 50988
subst 50957 50953 50862 50987 50989
+ 50766 50807
+ 50774 50965
= 50991 50992
spec 50975 50736 50976
spec 50993 50937 50994
subst 50952 50954 50863 50990 50995
refl 50948
law 50997
subst 50951 50947 50863 50996 50998
+ 50766 50800
+ 50772 50965
= 51000 51001
spec 50975 43016 50976
spec 51002 50938 51003
subst 50946 50948 50864 50999 51004
+ 50749 50760
+ 50747 51006
+ 50768 50782
+ 50766 51008
= 51009 50965
= 51008 1
+ 50749 50759
+ 43016 51012
+ 50768 50781
+ 50772 51014
= 51015 50800
= 51014 1
+ 50749 50758
+ 50736 51018
+ 50768 50780
+ 50774 51020
= 51021 50807
= 51020 1
+ 50749 50741
+ 50740 51024
+ 50768 50779
+ 50777 51026
= 51027 50814
+ 50768 1
+ 1 50768
= 51029 51030
spec 15 50749 6562
spec 51031 50741 51032
refl 51025
law 51034
subst 51028 51024 50936 51033 51035
+ 50768 50814
+ 50777 51029
= 51037 51038
* 127 6147
* 17 51040
+ 51041 8
+ 51041 1
+ 5 51043
= 51042 51044
all 51045
spec 34 50749 6562
spec 51046 50740 51047
spec 51039 50741 51048
subst 51023 51025 50937 51036 51049
refl 51019
law 51051
subst 51022 51018 50937 51050 51052
+ 50768 50807
+ 50774 51029
= 51054 51055
spec 51046 50736 51047
spec 51056 50758 51057
subst 51017 51019 50938 51053 51058
refl 51013
law 51060
subst 51016 51012 50938 51059 51061
+ 50768 50800
+ 50772 51029
= 51063 51064
spec 51046 43016 51047
spec 51065 50759 51066
subst 51011 51013 50939 51062 51067
refl 51007
law 51069
subst 51010 51006 50939 51068 51070
+ 50769 1
+ 50766 51029
= 51072 51073
+ 50970 5
+ 51075 1
= 51076 50971
all 51077
spec 23 50747 6562
spec 51078 50749 51079
spec 51074 50760 51080
subst 50935 51007 50940 51071 51081
subst 50935 50940 50864 51005 51082
refl 50931
law 51084
subst 50934 50930 50864 51083 51085
+ 50770 1
+ 50763 51072
= 51087 51088
+ 50894 5
+ 51090 1
= 51091 50895
all 51092
spec 23 50744 6562
spec 51093 50750 51094
spec 51089 50760 51095
subst 50860 50931 50865 51086 51096
subst 50860 50865 50788 50929 51097
refl 50856
law 51099
subst 50859 50855 50788 51098 51100
+ 50771 1
+ 44926 51087
= 51102 51103
+ 44940 5
+ 51105 1
= 51106 50821
all 51107
spec 23 50742 6562
spec 51108 50751 51109
spec 51104 50760 51110
subst 50784 50856 50789 51101 51111
subst 50784 50789 50756 50854 51112
+ 50752 50130
+ 50771 50137
= 51115 51102
= 50137 1
+ 43016 50741
* 24616 51118
+ 50772 50779
* 24618 51120
= 51121 1
+ 50736 50740
+ 51118 51123
+ 50774 50777
+ 51120 51125
= 51126 1
+ 50741 51123
+ 43016 51128
+ 50779 51125
+ 50772 51130
= 51131 50800
= 51130 1
+ 50741 50740
+ 50736 51134
+ 50779 50777
+ 50774 51136
= 51137 50807
+ 1 50779
= 50816 51139
spec 15 50741 6562
spec 51140 50740 51141
refl 51135
law 51143
subst 51138 51134 50758 51142 51144
+ 50779 50807
+ 50774 50816
= 51146 51147
* 127 11976
* 17 51149
+ 51150 8
+ 51150 1
+ 5 51152
= 51151 51153
all 51154
spec 34 50741 6562
spec 51155 50736 51156
spec 51148 50740 51157
subst 51133 51135 50759 51145 51158
refl 51129
law 51160
subst 51132 51128 50759 51159 51161
+ 51120 1
+ 50772 50816
= 51163 51164
* 17 1614
+ 51166 5
+ 51167 1
+ 51166 8
= 51168 51169
all 51170
spec 23 43016 6562
spec 51171 50741 51172
spec 51165 51123 51173
subst 51127 51129 50760 51162 51174
* 51 51118
* 394 51118
+ 51176 51177
* 51 51120
* 542 51120
+ 51179 51180
= 51181 1
+ 51118 51177
+ 51120 51180
= 51184 51163
= 51180 1
* 394 43016
* 394 50741
+ 51187 51188
* 542 50772
* 542 50779
+ 51190 51191
= 51192 1
+ 50736 51188
+ 50774 51191
= 51195 50807
= 51191 1
* 394 44879
* 1 51198
* 542 50778
* 5 51200
= 51201 59
= 51200 1
* 394 6134
* 5 51204
* 542 11974
* 17 51206
= 51207 70
= 51206 1
* 1614 542
* 11658 1
* 142 3456
= 51211 51212
* 872 1
* 394 59
= 51214 51215
all 51216
spec 86 127 6562
spec 51217 394 51218
spec 51213 542 51219
* 5862 542
* 13621 549
= 51222 11693
spec 44819 127 44820
refl 51221
law 51225
subst 51223 5862 1614 51224 51226
= 1 51222
* 13621 1
* 542 907
= 51229 51230
spec 44845 127 44846
spec 51231 542 51232
subst 51228 51221 51204 51233 51226
subst 51209 51221 51210 51227 51234
subst 51209 51210 50738 51220 51235
refl 51205
law 51237
subst 51208 51204 50738 51236 51238
* 1498 6134
spec 44958 6134 44959
* 872 6134
* 34233 11974
* 1 11974
= 51243 51244
refl 51242
law 51246
subst 51245 872 1498 44983 51247
= 1 51243
spec 45012 6134 45013
subst 51249 51242 51198 51250 51247
subst 51203 51242 51240 51248 51251
subst 51203 51240 51205 51241 51252
subst 51203 51205 50739 51239 51253
refl 51199
law 51255
subst 51202 51198 50739 51254 51256
* 9767 44879
spec 44828 44879 44829
* 874 44879
* 3454 50778
* 1 50778
= 51261 51262
refl 51260
law 51264
subst 51263 874 9767 44834 51265
= 1 51261
spec 44841 44879 44847
subst 51267 51260 51188 51268 51265
subst 51197 51260 51258 51266 51269
subst 51197 51258 51199 51259 51270
subst 51197 51199 50740 51257 51271
refl 51194
law 51273
subst 51196 51188 50740 51272 51274
+ 1 51191
= 51192 51276
= 51190 1
* 394 6083
* 1 51279
* 542 1142
* 5 51281
= 51282 59
= 51281 1
* 5 5862
* 17 13621
= 51286 70
refl 51285
law 51288
subst 51287 5862 1614 51224 51289
* 1498 127
spec 44958 127 44959
* 872 127
* 34233 142
= 51294 8989
refl 51293
law 51296
subst 51295 872 1498 44983 51297
= 1 51294
spec 45012 127 45013
subst 51299 51293 51279 51300 51297
subst 51284 51293 51291 51298 51301
subst 51284 51291 51285 51292 51302
subst 51284 51285 50735 51290 51303
refl 51280
law 51305
subst 51283 51279 50735 51304 51306
* 9767 6083
spec 44828 6083 44829
* 874 6083
* 3454 1142
* 1 1142
= 51311 51312
refl 51310
law 51314
subst 51313 874 9767 44834 51315
= 1 51311
spec 44841 6083 44847
subst 51317 51310 51187 51318 51315
subst 51278 51310 51308 51316 51319
subst 51278 51308 51280 51309 51320
subst 51278 51280 50736 51307 51321
refl 51189
law 51323
subst 51277 51187 50736 51322 51324
subst 51193 51194 51123 51275 51325
* 542 50800
+ 51190 3456
= 51327 51328
* 549 8
+ 4676 4678
= 51330 51331
all 51332
spec 74 394 6562
spec 51333 43016 51334
spec 51329 50741 51335
subst 51186 51189 51123 51326 51336
refl 51183
law 51338
subst 51185 51177 51123 51337 51339
+ 1 51180
= 51181 51341
= 51179 1
* 51 43016
* 51 50741
+ 51344 51345
* 51 50772
* 51 50779
+ 51347 51348
= 51349 1
+ 43016 51345
+ 50772 51348
= 51352 50800
spec 56 50741 6562
refl 51351
law 51355
subst 51353 51345 50741 51354 51356
+ 1 51348
= 51349 51358
spec 56 43016 6562
refl 51346
law 51361
subst 51359 51344 43016 51360 51362
subst 51350 51351 51118 51357 51363
* 51 50800
+ 51347 55
= 51365 51366
* 51 8
= 51368 36160
all 51369
spec 74 51 6562
spec 51370 43016 51371
spec 51367 50741 51372
subst 51343 51346 51118 51364 51373
refl 51178
law 51375
subst 51342 51176 51118 51374 51376
subst 51182 51183 51124 51340 51377
spec 50314 51118 50315
subst 51122 51178 51124 51378 51379
subst 51122 51124 50760 51175 51380
* 24616 50129
* 24618 50136
= 51383 50312
= 50136 1
* 1 3045
+ 64 51386
* 51387 127
* 5 10450
+ 9819 51389
* 51390 142
= 51391 1
* 51386 127
+ 43042 51393
* 9819 142
* 51389 142
+ 51395 51396
= 51397 1
+ 43016 51393
+ 50772 51396
= 51400 50800
= 51396 1
* 1 44875
* 10450 142
* 5 51404
= 51405 59
= 51404 1
* 17 22319
= 51408 70
spec 49190 127 49191
refl 44817
law 51411
subst 51409 42927 6134 51410 51412
spec 49198 127 49199
subst 51407 44817 44879 51413 51414
refl 51403
law 51416
subst 51406 44875 44879 51415 51417
* 51389 1
* 5 44899
= 51419 51420
spec 85 3045 43031
spec 51421 127 51422
subst 51402 51403 50741 51418 51423
refl 51399
law 51425
subst 51401 51393 50741 51424 51426
+ 1 51396
= 51397 51428
refl 51394
law 51430
subst 51429 43042 43016 43047 51431
subst 51398 51399 51118 51427 51432
* 51390 1
+ 43043 51419
= 51434 51435
+ 1147 5
* 51437 1
+ 48677 59
= 51438 51439
all 51440
spec 80 64 6562
spec 51441 51386 51442
spec 51436 127 51443
subst 51392 51394 51118 51433 51444
= 50136 8989
= 50135 1
+ 5 3045
* 51448 1
+ 17 10450
* 51450 5
= 51451 1
+ 59 44826
* 10450 5
+ 69 51454
= 51455 1
+ 64 44826
+ 9819 51454
+ 9819 1
= 51458 51459
= 51454 1
* 5 10640
* 17 1575
= 51463 1
* 64 542
spec 43045 542 43046
* 69 549
= 51467 11693
refl 3197
law 51469
subst 51468 59 64 43051 51470
= 1 51467
spec 11686 1 11687
spec 84 542 51473
subst 51472 3197 51462 51474 51470
subst 51464 3197 51465 51471 51475
subst 51464 51465 51386 51466 51476
* 17 4676
= 51478 70
spec 49190 1 49191
refl 44827
law 51481
subst 51479 3456 10640 51480 51482
spec 49198 1 49199
subst 51461 44827 51462 51483 51484
subst 51461 51462 51386 51477 51485
refl 51457
law 51487
subst 51460 44826 51386 51486 51488
+ 1 51454
= 51455 51490
refl 51453
law 51492
subst 51491 59 64 43051 51493
subst 51456 51457 51387 51489 51494
* 51450 1
+ 70 44899
= 51496 51497
* 150 1
+ 268 59
= 51499 51500
all 51501
spec 80 5 6562
spec 51502 3045 51503
spec 51498 1 51504
subst 51452 51453 51387 51495 51505
= 50135 64
= 49437 1
* 24618 5
* 28435 17
= 51510 1
+ 1479 3454
+ 9391 49202
= 51513 1
+ 5 3454
+ 17 49202
= 51516 25
refl 51515
law 51518
subst 51517 3454 3045 49205 51519
+ 1 49202
= 51513 51521
refl 51512
law 51523
subst 51522 1479 5 36522 51524
subst 51514 51515 51448 51520 51525
spec 50348 5 50349
subst 51511 51512 51448 51526 51527
= 49437 6336
refl 1843
law 51530
subst 51529 1606 24618 35790 51531
subst 51508 51509 51448 51528 51532
refl 50128
law 51534
subst 51507 1843 51448 51533 51535
subst 51447 51449 51387 51506 51536
subst 51446 50128 51387 51537 50730
subst 51385 51388 51118 51445 51538
refl 51382
law 51540
subst 51384 50129 51118 51539 51541
* 1 50136
= 50137 51543
refl 50130
law 51545
subst 51544 593 24616 24667 51546
subst 51117 51382 51119 51542 51547
subst 51117 51119 50760 51381 51548
refl 51114
law 51550
subst 51116 50130 50760 51549 51551
+ 1 50137
= 50138 51553
= 50134 1
+ 50742 50744
* 24618 51556
+ 44926 50763
* 28435 51558
= 51559 1
+ 51556 50750
+ 51558 1
+ 44926 50890
= 51562 51563
spec 51108 50744 51109
spec 51564 50750 51565
* 51 51556
* 542 51556
+ 51567 51568
* 51 51558
* 549 51558
+ 51570 51571
= 51572 1
+ 51556 51568
+ 51558 51571
= 51575 51562
= 51571 1
+ 50749 50747
spec 51031 50747 51032
* 542 50742
* 542 50744
+ 51580 51581
* 549 44926
* 549 50763
+ 51583 51584
= 51585 1
+ 50749 51581
+ 50768 51584
= 51588 51029
= 51584 1
* 542 50743
* 1 51591
* 549 50762
* 5 51593
= 51594 59
= 51593 1
* 542 9347
* 5 51597
* 549 50737
* 17 51599
= 51600 70
= 51599 1
* 142 4700
* 394 4207
= 51604 874
spec 49190 394 49191
refl 51603
law 51607
subst 51605 4700 50737 51606 51608
* 11658 394
* 11660 1
* 394 4678
= 51611 51612
all 44841
spec 86 142 6562
spec 51614 542 51615
spec 51613 394 51616
* 13621 394
* 3101 542
= 51619 10640
spec 49190 142 49191
refl 51618
law 51622
subst 51620 13621 11658 51621 51623
= 1 51619
* 3101 1
* 549 874
= 51626 51627
spec 49216 142 49217
spec 51628 394 51629
subst 51625 51618 51597 51630 51623
subst 51602 51618 51610 51624 51631
subst 51602 51610 51603 51617 51632
subst 51602 51603 50745 51609 51633
refl 51598
law 51635
subst 51601 51597 50745 51634 51636
* 3045 9347
spec 49198 9347 49199
* 3454 9347
* 49202 50737
* 1 50737
= 51641 51642
refl 51640
law 51644
subst 51643 3454 3045 49205 51645
= 1 51641
spec 49212 9347 49218
subst 51647 51640 51591 51648 51645
subst 51596 51640 51638 51646 51649
subst 51596 51638 51598 51639 51650
subst 51596 51598 50746 51637 51651
refl 51592
law 51653
subst 51595 51591 50746 51652 51654
* 10640 50743
* 1575 1
* 5 4678
= 51657 51658
spec 85 542 43031
spec 51659 50743 51660
* 3456 50743
* 4676 50762
* 1 50762
= 51663 51664
refl 51662
law 51666
subst 51665 3456 10640 51480 51667
= 1 51663
spec 49216 1 49217
spec 44844 50743 51670
subst 51669 51662 51581 51671 51667
subst 51590 51662 51656 51668 51672
subst 51590 51656 51592 51661 51673
subst 51590 51592 50747 51655 51674
refl 51587
law 51676
subst 51589 51581 50747 51675 51677
+ 1 51584
= 51585 51679
= 51583 1
* 542 27210
* 1 51682
* 549 1137
* 5 51684
= 51685 59
= 51684 1
* 5 13621
* 17 3101
= 51689 70
refl 51688
law 51691
subst 51690 13621 11658 51621 51692
* 3045 142
spec 49198 142 49199
* 3454 142
* 49202 394
= 51697 9767
refl 51696
law 51699
subst 51698 3454 3045 49205 51700
= 1 51697
spec 49212 142 49218
subst 51702 51696 51682 51703 51700
subst 51687 51696 51694 51701 51704
subst 51687 51694 51688 51695 51705
subst 51687 51688 50748 51693 51706
refl 51683
law 51708
subst 51686 51682 50748 51707 51709
* 10640 27210
spec 51659 27210 51660
* 3456 27210
* 4676 1137
= 51714 44798
refl 51713
law 51716
subst 51715 3456 10640 51480 51717
= 1 51714
spec 44844 27210 51670
subst 51719 51713 51580 51720 51717
subst 51681 51713 51711 51718 51721
subst 51681 51711 51683 51712 51722
subst 51681 51683 50749 51710 51723
refl 51582
law 51725
subst 51680 51580 50749 51724 51726
subst 51586 51587 51578 51678 51727
* 549 50818
+ 51583 4678
= 51729 51730
* 720 8
+ 3366 3368
= 51732 51733
all 51734
spec 74 542 6562
spec 51735 50742 51736
spec 51731 50744 51737
subst 51577 51582 51578 51728 51738
subst 51577 51578 50750 51579 51739
refl 51574
law 51741
subst 51576 51568 50750 51740 51742
+ 1 51571
= 51572 51744
= 51570 1
* 51 50742
* 51 50744
+ 51747 51748
* 51 44926
* 51 50763
+ 51750 51751
= 51752 1
+ 50742 51748
+ 44926 51751
= 51755 50818
spec 56 50744 6562
refl 51754
law 51758
subst 51756 51748 50744 51757 51759
+ 1 51751
= 51752 51761
spec 56 50742 6562
refl 51749
law 51764
subst 51762 51747 50742 51763 51765
subst 51753 51754 51556 51760 51766
* 51 50818
+ 51750 55
= 51768 51769
spec 51370 50742 51371
spec 51770 50744 51771
subst 51746 51749 51556 51767 51772
refl 51569
law 51774
subst 51745 51567 51556 51773 51775
subst 51573 51574 51561 51743 51776
spec 50348 51556 50349
subst 51560 51569 51561 51777 51778
subst 51560 51561 50752 51566 51779
* 24618 50126
* 28435 50133
= 51782 50346
= 50133 1
* 1 1498
+ 64 51785
* 51786 142
+ 9819 49173
* 51788 394
= 51789 1
* 64 142
* 51785 142
+ 51791 51792
* 49173 394
+ 48676 51794
= 51795 1
+ 50742 51792
+ 44926 51794
= 51798 50818
= 51794 1
* 1498 142
* 1 51801
* 12894 394
* 5 51803
= 51804 59
= 51803 1
* 5 4212
* 17 4700
= 51808 70
spec 44819 142 44820
refl 51807
law 51811
subst 51809 4212 9347 51810 51812
spec 44958 142 44959
subst 51806 51807 50743 51813 51814
refl 51802
law 51816
subst 51805 51801 50743 51815 51817
* 49173 1
* 5 44956
= 51819 51820
spec 85 1498 43031
spec 51821 142 51822
subst 51800 51802 50744 51818 51823
refl 51797
law 51825
subst 51799 51792 50744 51824 51826
+ 1 51794
= 51795 51828
spec 43045 142 43046
refl 51793
law 51831
subst 51829 51791 50742 51830 51832
subst 51796 51797 51556 51827 51833
* 51788 1
+ 43043 51819
= 51835 51836
spec 51441 51785 51442
spec 51837 142 51838
subst 51790 51793 51556 51834 51839
= 50133 9767
= 50132 1
+ 1 9767
* 5 51843
* 17 51448
= 51845 1
* 5 9767
+ 59 51847
* 17 3045
+ 69 51849
= 51850 1
+ 64 51847
+ 9819 51849
= 51853 51459
= 51849 1
* 64 394
spec 43045 394 43046
= 48668 10640
refl 2448
law 51859
subst 51858 59 64 43051 51860
= 1 48668
spec 84 394 51473
subst 51862 2448 51847 51863 51860
subst 51855 2448 51856 51861 51864
subst 51855 51856 51785 51857 51865
refl 51852
law 51867
subst 51854 51847 51785 51866 51868
+ 1 51849
= 51850 51870
refl 51848
law 51872
subst 51871 59 64 43051 51873
subst 51851 51852 51786 51869 51874
* 127 8
+ 163 268
= 51876 51877
all 51878
spec 74 5 6562
spec 51879 1 51880
spec 72 9767 51881
subst 51846 51848 51786 51875 51882
= 50132 70
= 1843 1
* 24616 1
= 51509 1
+ 55 874
= 51512 1
+ 1 874
= 51515 8
refl 51890
law 51892
subst 51891 874 9767 44834 51893
= 51512 45398
refl 51888
law 51896
subst 51895 55 1 13479 51897
subst 51889 51890 51843 51894 51898
spec 50314 1 50315
subst 51887 51888 51843 51899 51900
= 1843 64
refl 49434
law 51903
subst 51902 593 24616 24667 51904
subst 51885 51886 51843 51901 51905
refl 50125
law 51907
subst 51884 49434 51843 51906 51908
subst 51842 51844 51786 51883 51909
subst 51841 50125 51786 51910 50517
subst 51784 51787 51556 51840 51911
refl 51781
law 51913
subst 51783 50126 51556 51912 51914
* 1 50133
= 50134 51916
refl 50127
law 51918
subst 51917 1606 24618 35790 51919
subst 51555 51781 51557 51915 51920
subst 51555 51557 50752 51780 51921
refl 50131
law 51923
subst 51554 50127 50752 51922 51924
subst 50139 51114 50761 51552 51925
subst 50139 50761 50756 51113 51926
subst 50757 50131 50756 51927 51924
* 5 50737
* 1 51929
+ 51930 51386
+ 51785 51931
+ 64 51932
* 51933 41769
* 17 10028
* 5 51935
+ 51936 51389
+ 49173 51937
+ 9819 51938
* 51939 45259
= 51940 1
+ 43016 50742
+ 51942 50787
+ 50772 44926
+ 51944 50792
= 51945 1
+ 51944 1
= 51947 50850
spec 51171 50742 51172
spec 51948 50787 51949
subst 51946 50797 50756 50848 51950
* 64 41769
* 51932 41769
+ 51952 51953
* 9819 45259
* 51938 45259
+ 51955 51956
= 51957 1
+ 51942 51953
+ 51944 51956
= 51960 51947
= 51956 1
+ 50736 50744
+ 51963 50862
+ 50774 50763
+ 51965 50867
= 51966 1
+ 51965 1
= 51968 50916
* 127 11660
* 17 51970
+ 51971 5
+ 51972 1
+ 51971 8
= 51973 51974
all 51975
spec 23 50736 6562
spec 51976 50744 51977
spec 51969 50862 51978
subst 51967 50879 50787 50914 51979
* 51785 41769
* 51931 41769
+ 51981 51982
* 49173 45259
* 51937 45259
+ 51984 51985
= 51986 1
+ 51963 51982
+ 51965 51985
= 51989 51968
= 51985 1
+ 50740 50747
+ 51992 50936
+ 50777 50766
+ 51994 50941
= 51995 1
+ 51994 1
= 51997 50983
* 394 10326
* 127 51999
* 17 52000
+ 52001 5
+ 52002 1
+ 52001 8
= 52003 52004
all 52005
spec 23 50740 6562
spec 52006 50747 52007
spec 51998 50936 52008
subst 51996 50960 50862 50981 52009
* 51930 41769
* 51386 41769
+ 52011 52012
* 51936 45259
* 51389 45259
+ 52014 52015
= 52016 1
+ 51992 52012
+ 51994 52015
= 52019 51997
= 52015 1
* 51386 142
+ 51393 52022
* 51389 394
+ 51396 52024
= 52025 1
+ 50741 52022
+ 50779 52024
= 52028 50816
= 52024 1
* 1 51694
* 10450 394
* 5 52032
= 52033 59
= 52032 1
subst 52035 51688 50748 51693 51695
refl 52031
law 52037
subst 52034 51694 50748 52036 52038
spec 51421 142 51422
subst 52030 52031 50749 52039 52040
refl 52027
law 52042
subst 52029 52022 50749 52041 52043
+ 1 52024
= 52025 52045
refl 52023
law 52047
subst 52046 51393 50741 51424 52048
subst 52026 52027 50936 52044 52049
* 51389 143
+ 51396 51419
= 52051 52052
* 17 8769
* 52054 8
* 52054 5
* 52054 1
+ 52056 52057
= 52055 52058
all 52059
spec 74 51386 6562
spec 52060 127 52061
spec 52053 142 52062
subst 52021 52023 50936 52050 52063
refl 52018
law 52065
subst 52020 52012 50936 52064 52066
+ 1 52015
= 52016 52068
= 52014 1
* 51930 127
* 51930 142
+ 52071 52072
* 51936 142
* 51936 394
+ 52074 52075
= 52076 1
+ 50740 52072
+ 50777 52075
= 52079 50814
= 52075 1
* 51929 142
* 1 52082
* 51935 394
* 5 52084
= 52085 59
= 52084 1
* 50737 142
* 5 52088
* 10028 394
* 17 52090
= 52091 70
= 52090 1
* 394 11658
* 542 11660
= 52095 1
* 9347 542
* 50737 1
* 394 3456
= 52098 52099
spec 51614 394 51615
spec 52100 542 52101
* 4212 542
* 4700 549
= 52104 11693
refl 52103
law 52106
subst 52105 4212 9347 51810 52107
= 1 52104
* 4700 1
* 542 874
= 52110 52111
spec 44845 142 44846
spec 52112 542 52113
subst 52109 52103 52094 52114 52107
subst 52096 52103 52097 52108 52115
subst 52096 52097 50745 52102 52116
* 394 13621
* 542 3101
= 52119 3456
refl 52118
law 52121
subst 52120 13621 11658 51621 52122
* 10028 1
* 542 4678
= 52124 52125
spec 44845 542 44846
spec 52126 142 52127
subst 52093 52118 52094 52123 52128
subst 52093 52094 50745 52117 52129
refl 52089
law 52131
subst 52092 52088 50745 52130 52132
* 51935 1
* 17 52124
= 52134 52135
spec 11686 50737 11687
spec 52136 142 52137
subst 52087 52089 50746 52133 52138
refl 52083
law 52140
subst 52086 52082 50746 52139 52141
* 51936 1
* 5 52134
= 52143 52144
spec 85 51929 43031
spec 52145 142 52146
subst 52081 52083 50747 52142 52147
refl 52078
law 52149
subst 52080 52072 50747 52148 52150
+ 1 52075
= 52076 52152
= 52074 1
* 51929 127
* 1 52155
* 51935 142
* 5 52157
= 52158 59
= 52157 1
* 50737 127
* 5 52161
* 10028 142
* 17 52163
= 52164 70
= 52163 1
* 394 42927
* 542 22319
= 52168 3456
refl 52167
law 52170
subst 52169 42927 6134 51410 52171
spec 52126 127 52127
subst 52166 52167 51204 52172 52173
subst 52166 51204 50738 51236 52174
refl 52162
law 52176
subst 52165 52161 50738 52175 52177
spec 52136 127 52137
subst 52160 52162 50739 52178 52179
refl 52156
law 52181
subst 52159 52155 50739 52180 52182
spec 52145 127 52146
subst 52154 52156 50740 52183 52184
refl 52073
law 52186
subst 52153 52071 50740 52185 52187
subst 52077 52078 51992 52151 52188
* 51936 143
+ 52074 52143
= 52190 52191
* 127 10326
* 17 52193
* 52194 8
* 52194 5
* 52194 1
+ 52196 52197
= 52195 52198
all 52199
spec 74 51930 6562
spec 52200 127 52201
spec 52192 142 52202
subst 52070 52073 51992 52189 52203
refl 52013
law 52205
subst 52069 52011 51992 52204 52206
subst 52017 52018 51993 52067 52207
* 51937 1
+ 52143 51419
= 52209 52210
+ 52194 5
* 52212 1
+ 52197 59
= 52213 52214
all 52215
spec 80 51930 6562
spec 52216 51386 52217
spec 52211 41769 52218
subst 51991 52013 51993 52208 52219
subst 51991 51993 50862 52010 52220
refl 51988
law 52222
subst 51990 51982 50862 52221 52223
+ 1 51985
= 51986 52225
= 51984 1
* 51785 127
+ 52228 51792
* 49173 142
+ 52230 51794
= 52231 1
+ 50736 51792
+ 50774 51794
= 52234 50807
refl 52233
law 52236
subst 52235 51792 50744 51824 52237
= 52231 51828
= 52230 1
* 1 51291
* 12894 142
* 5 52242
= 52243 59
= 52242 1
subst 52245 51285 50735 51290 51292
refl 52241
law 52247
subst 52244 51291 50735 52246 52248
spec 51821 127 51822
subst 52240 52241 50736 52249 52250
refl 52229
law 52252
subst 52239 52228 50736 52251 52253
subst 52232 52233 51963 52238 52254
* 49173 143
+ 52230 51819
= 52256 52257
* 17 8612
* 52259 8
* 52259 5
* 52259 1
+ 52261 52262
= 52260 52263
all 52264
spec 74 51785 6562
spec 52265 127 52266
spec 52258 142 52267
subst 52227 52229 51963 52255 52268
refl 51983
law 52270
subst 52226 51981 51963 52269 52271
subst 51987 51988 51964 52224 52272
* 51938 1
+ 51819 52209
= 52274 52275
+ 52259 5
* 52277 1
+ 52262 59
= 52278 52279
all 52280
spec 80 51785 6562
spec 52281 51931 52282
spec 52276 41769 52283
subst 51962 51983 51964 52273 52284
subst 51962 51964 50787 51980 52285
refl 51959
law 52287
subst 51961 51953 50787 52286 52288
+ 1 51956
= 51957 52290
= 51955 1
+ 43042 51791
+ 51395 48676
= 52294 1
+ 43016 51791
+ 50772 48676
= 52297 50800
refl 52296
law 52299
subst 52298 51791 50742 51830 52300
+ 1 48676
= 52294 52302
refl 52293
law 52304
subst 52303 43042 43016 43047 52305
subst 52295 52296 51942 52301 52306
* 9819 143
+ 51395 43043
= 52308 52309
* 1147 8
* 1147 5
+ 52312 48677
= 52311 52313
all 52314
spec 74 64 6562
spec 52315 127 52316
spec 52310 142 52317
subst 52292 52293 51942 52307 52318
refl 51954
law 52320
subst 52291 51952 51942 52319 52321
subst 51958 51959 51943 52289 52322
* 51939 1
+ 43043 52274
= 52324 52325
spec 51441 51932 51442
spec 52326 41769 52327
subst 51941 51954 51943 52323 52328
subst 51941 51943 50756 51951 52329
* 51933 1746
* 51939 2595
= 52332 52324
spec 44178 127 44179
refl 52331
law 52335
subst 52333 1746 41769 52334 52336
* 1 2595
= 50123 52338
= 50122 1
* 51448 51843
* 51450 51448
= 52342 1
+ 51786 51931
+ 51788 1
+ 49173 1
+ 9819 52346
= 52345 52347
+ 51437 1
+ 1147 8
= 52349 52350
all 52351
spec 23 64 6562
spec 52352 51785 52353
spec 52348 51931 52354
* 3045 51843
+ 51844 52356
* 10450 51448
+ 51845 52358
= 52359 1
+ 51786 52356
+ 51788 52358
= 52362 52345
= 52358 1
+ 51386 51930
+ 51389 1
+ 1 51389
= 52366 52367
spec 15 51386 6562
spec 52368 51930 52369
* 3045 9767
+ 44826 52371
* 10450 3045
+ 51454 52373
= 52374 1
+ 51386 52371
+ 51389 52373
= 52377 52366
= 52373 1
* 5 51642
* 5 10028
* 17 52381
= 52382 1
* 64 50737
spec 43045 50737 43046
* 59 50737
* 69 10028
* 1 10028
= 52387 52388
refl 52386
law 52390
subst 52389 59 64 43051 52391
= 1 52387
spec 84 50737 51473
subst 52393 52386 52380 52394 52391
subst 52383 52386 52384 52392 52395
subst 52383 52384 51930 52385 52396
* 542 9767
* 5 52398
* 549 3045
* 17 52400
= 52401 70
= 52400 1
* 1 4700
* 5 4207
= 52405 59
refl 52404
law 52407
subst 52406 4700 50737 51606 52408
* 10640 394
spec 51659 394 51660
* 3456 394
* 4676 542
= 52413 10640
refl 52412
law 52415
subst 52414 3456 10640 51480 52416
= 1 52413
spec 44844 394 51670
subst 52418 52412 52398 52419 52416
subst 52403 52412 52410 52417 52420
subst 52403 52410 52404 52411 52421
subst 52403 52404 51642 52409 52422
refl 52399
law 52424
subst 52402 52398 51642 52423 52425
spec 49198 9767 49199
subst 52379 52399 52380 52426 52427
subst 52379 52380 51930 52397 52428
refl 52376
law 52430
subst 52378 52371 51930 52429 52431
+ 1 52373
= 52374 52433
refl 52372
law 52435
subst 52434 44826 51386 51486 52436
subst 52375 52376 52365 52432 52437
* 10450 8
+ 51454 44899
= 52439 52440
* 8769 8
* 8769 5
* 8769 1
+ 52443 52444
= 52442 52445
all 52446
spec 74 3045 6562
spec 52447 1 52448
spec 52441 9767 52449
subst 52364 52372 52365 52438 52450
subst 52364 52365 51931 52370 52451
refl 52361
law 52453
subst 52363 52356 51931 52452 52454
+ 1 52358
= 52359 52456
refl 52357
law 52458
subst 52457 51844 51786 51883 52459
subst 52360 52361 52344 52455 52460
spec 51498 51843 51504
subst 52343 52357 52344 52461 52462
subst 52343 52344 51933 52355 52463
* 51448 49434
* 51450 1843
= 52466 51496
refl 52465
law 52468
subst 52467 49434 51843 51906 52469
* 1 1843
= 50122 52471
refl 49435
law 52473
subst 52472 1843 51448 51533 52474
subst 52340 52465 52341 52470 52475
subst 52340 52341 51933 52464 52476
refl 49436
law 52478
subst 52339 49435 51933 52477 52479
subst 50124 52331 51934 52337 52480
subst 50124 51934 50756 52330 52481
subst 50124 50756 50131 51928 52482
subst 50124 50131 49437 50734 52483
mp 49438 50121 52484
mp 49433 6562 52485
intro 52486
gen 52487
mp 42787 42788 52488
intro 52489
dne 52490
mp 49402 6562 52491
intro 52492
gen 52493
mp 42787 42788 52494
intro 52495
dne 52496
mp 49370 6562 52497
intro 52498
gen 52499
mp 42787 42788 52500
intro 52501
dne 52502
intro 52503
intro 52504
intro 52505
gen 52506
gen 52507
gen 52508
gen 52509
gen 52510
mp 2633 49345 52511
intro 52512
mp 2146 6562 6562
intro 52514
intro 52515
mp 2148 6562 52516
intro 52517
dne 52518
spec 2041 127 6562
mp 1969 52520 6562
intro 52521
mp 2043 52519 52522
= 48671 127
= 48672 142
* 1001 549
= 52526 394
* 4212 720
= 52528 542
* 4700 1540
= 52530 1
= 6683 2057
imp 52532 89
all 52533
imp 52534 89
+ 2062 1540
= 17 52536
imp 52537 89
all 52538
imp 52539 89
imp 52540 89
imp 52535 52541
imp 52542 89
imp 52543 89
imp 2053 52544
imp 52545 89
imp 52546 89
imp 1493 52547
imp 52548 89
imp 52549 89
all 52550
imp 52551 89
imp 52552 89
all 52553
imp 52554 89
= 5428 7015
imp 52556 89
all 52557
imp 52558 89
+ 7020 1748
= 17 52560
imp 52561 89
all 52562
imp 52563 89
imp 52564 89
imp 52559 52565
imp 52566 89
imp 52567 89
imp 7013 52568
imp 52569 89
imp 52570 89
imp 1493 52571
imp 52572 89
imp 52573 89
all 52574
imp 52575 89
imp 52576 89
all 52577
imp 52578 89
= 695 7015
imp 52580 89
all 52581
imp 52582 89
+ 7020 127
= 17 52584
imp 52585 89
all 52586
imp 52587 89
imp 52588 89
imp 52583 52589
imp 52590 89
imp 52591 89
imp 7013 52592
imp 52593 89
imp 52594 89
imp 1493 52595
imp 52596 89
imp 52597 89
all 52598
imp 52599 89
imp 52600 89
all 52601
imp 52602 89
imp 52603 25059
imp 52579 52604
= 695 7146
imp 52606 89
all 52607
imp 52608 89
+ 7151 127
= 17 52610
imp 52611 89
all 52612
imp 52613 89
imp 52614 89
imp 52609 52615
imp 52616 89
imp 52617 89
imp 7143 52618
imp 52619 89
imp 52620 89
imp 1493 52621
imp 52622 89
imp 52623 89
all 52624
imp 52625 89
imp 52626 89
all 52627
imp 52628 89
imp 52629 119
imp 12249 52630
all 52631
spec 2351 1748 6562
spec 52632 542 52633
spec 52605 17 52634
mp 52555 52635 6562
mp 2082 52636 6562
subst 3728 542 17 52637 22531
* 9767 1540
= 52639 127
= 6641 2094
imp 52641 89
all 52642
imp 52643 89
+ 2099 720
= 17 52645
imp 52646 89
all 52647
imp 52648 89
imp 52649 89
imp 52644 52650
imp 52651 89
imp 52652 89
imp 2090 52653
imp 52654 89
imp 52655 89
imp 1493 52656
imp 52657 89
imp 52658 89
all 52659
imp 52660 89
imp 52661 89
all 52662
imp 52663 89
= 695 2057
imp 52665 89
all 52666
imp 52667 89
+ 2062 127
= 17 52669
imp 52670 89
all 52671
imp 52672 89
imp 52673 89
imp 52668 52674
imp 52675 89
imp 52676 89
imp 2053 52677
imp 52678 89
imp 52679 89
imp 1493 52680
imp 52681 89
imp 52682 89
all 52683
imp 52684 89
imp 52685 89
all 52686
imp 52687 89
imp 52688 7202
imp 52555 52689
imp 52603 119
imp 12138 52691
all 52692
spec 2351 1540 6562
spec 52693 394 52694
spec 52690 5 52695
mp 52664 52696 6562
mp 2119 52697 6562
subst 4263 394 5 52698 7892
* 70 1540
= 52700 127
= 2032 2422
imp 52702 89
all 52703
imp 52704 89
+ 2427 549
= 17 52706
imp 52707 89
all 52708
imp 52709 89
imp 52710 89
imp 52705 52711
imp 52712 89
imp 52713 89
imp 2419 52714
imp 52715 89
imp 52716 89
imp 1493 52717
imp 52718 89
imp 52719 89
all 52720
imp 52721 89
imp 52722 89
all 52723
imp 52724 89
= 6641 2387
imp 52726 89
all 52727
imp 52728 89
+ 2392 720
= 17 52730
imp 52731 89
all 52732
imp 52733 89
imp 52734 89
imp 52729 52735
imp 52736 89
imp 52737 89
imp 2384 52738
imp 52739 89
imp 52740 89
imp 1493 52741
imp 52742 89
imp 52743 89
all 52744
imp 52745 89
imp 52746 89
all 52747
imp 52748 89
imp 42984 6809
imp 52749 52750
= 695 2094
imp 52752 89
all 52753
imp 52754 89
+ 2099 127
= 17 52756
imp 52757 89
all 52758
imp 52759 89
imp 52760 89
imp 52755 52761
imp 52762 89
imp 52763 89
imp 2090 52764
imp 52765 89
imp 52766 89
imp 1493 52767
imp 52768 89
imp 52769 89
all 52770
imp 52771 89
imp 52772 89
all 52773
imp 52774 89
imp 52775 119
imp 2119 52776
all 52777
spec 2351 549 6562
spec 52778 142 52779
spec 52751 1 52780
mp 52725 52781 6562
= 2044 43816
= 9302 28419
= 142 720
imp 52784 52785
= 44177 13
= 394 5
imp 52787 52788
all 52789
spec 46 127 6562
spec 52790 549 52791
spec 52786 1540 52792
= 34301 1
= 1 43933
refl 43816
law 52796
subst 52795 43816 1748 6562 52797
subst 52794 1748 43816 52798 6562
mp 52783 52793 52799
subst 43806 127 549 52800 6562
mp 42855 52782 52801
subst 3617 142 1 52802 7461
subst 52701 1 142 52803 6562
subst 52640 5 394 52699 52804
subst 52531 17 542 52638 52805
intro 52806
mp 2121 6562 6562
intro 52808
intro 52809
mp 2123 6562 52810
intro 52811
dne 52812
mp 2121 52807 52813
intro 52814
mp 1869 6562 6562
intro 52816
intro 52817
mp 2123 6562 52818
intro 52819
dne 52820
mp 1869 52815 52821
intro 52822
mp 2124 6562 6562
intro 52824
intro 52825
mp 2126 6562 52826
intro 52827
dne 52828
mp 2124 52823 52829
intro 52830
mp 2119 6562 6562
intro 52832
intro 52833
mp 2126 6562 52834
intro 52835
dne 52836
mp 2119 52831 52837
intro 52838
mp 2127 6562 6562
intro 52840
intro 52841
mp 2129 6562 52842
intro 52843
dne 52844
mp 2127 52839 52845
intro 52846
mp 2082 6562 6562
intro 52848
intro 52849
mp 2129 6562 52850
intro 52851
dne 52852
mp 2082 52847 52853
intro 52854
mp 2130 6562 6562
intro 52856
intro 52857
mp 2132 6562 52858
intro 52859
dne 52860
mp 2130 52855 52861
intro 52862
mp 2045 6562 6562
intro 52864
intro 52865
mp 2132 6562 52866
intro 52867
dne 52868
mp 2045 52863 52869
intro 52870
mp 2133 52871 6562
mp 52529 6562 52872
intro 52873
gen 52874
mp 2135 6562 52875
intro 52876
dne 52877
mp 52527 6562 52878
intro 52879
gen 52880
mp 2138 6562 52881
intro 52882
dne 52883
mp 52525 6562 52884
intro 52885
gen 52886
mp 2141 6562 52887
intro 52888
dne 52889
mp 52524 6562 52890
intro 52891
gen 52892
mp 2144 52523 52893
intro 52894
dne 52895
intro 52896
intro 52897
intro 52898
intro 52899
intro 52900
gen 52901
gen 52902
gen 52903
gen 52904
gen 52905
gen 52906
gen 52907
mp 2364 52513 52908
intro 52909
imp 44442 12760
imp 52911 89
imp 52912 89
imp 1493 52913
imp 52914 89
imp 52915 89
all 52916
imp 52917 89
imp 52918 89
all 52919
imp 52920 89
imp 44453 119
imp 52921 52922
all 52923
all 52924
imp 2351 52925
all 52926
imp 2272 119
imp 2217 52928
all 52929
all 52930
ind 2351
spec 2273 5 6562
mp 2217 52933 6562
subst 1017 51 1 49305 52934
intro 52935
intro 52936
gen 52937
gen 52938
mp 52931 52932 52939
= 17 318
imp 52941 89
imp 1869 52942
imp 52943 89
imp 52944 89
all 52945
imp 9968 1768
all 52947
all 52948
imp 52949 12571
imp 52950 89
imp 52951 89
imp 1493 52952
imp 52953 89
imp 52954 89
all 52955
imp 52956 89
imp 52957 89
all 52958
imp 52959 89
= 5 601
imp 52961 89
imp 43452 52962
imp 52963 89
imp 52964 89
all 52965
imp 52966 89
imp 52960 52967
spec 2322 17 6562
spec 52968 5 52969
mp 52921 52970 6562
= 17 601
imp 52972 89
imp 43452 52973
imp 52974 89
imp 52975 89
all 52976
imp 52949 12547
imp 52978 89
imp 52979 89
imp 1493 52980
imp 52981 89
imp 52982 89
all 52983
imp 52984 89
imp 52985 89
all 52986
imp 52987 89
imp 16594 12632
imp 52989 89
imp 52990 89
imp 1493 52991
imp 52992 89
imp 52993 89
all 52994
imp 52995 89
imp 52996 89
all 52997
imp 52998 89
= 5 49434
imp 53000 89
imp 42785 53001
imp 53002 89
imp 53003 89
all 53004
imp 53005 89
imp 52999 53006
spec 2322 127 6562
spec 53007 5 53008
mp 52988 53009 6562
= 13016 1
mp 52972 6562 6562
intro 53012
intro 53013
mp 52974 6562 53014
intro 53015
dne 53016
subst 777 17 601 53017 9434
= 13016 49434
imp 42785 1017
imp 1800 53020
imp 43148 119
imp 2725 53022
all 53023
spec 53024 5 6562
spec 53021 1 53025
= 127 598
imp 53027 89
imp 1835 53028
mp 1835 6562 6562
intro 53030
intro 53031
mp 53029 6562 53032
intro 53033
dne 53034
mp 1835 53026 53035
mp 43452 6562 6562
intro 53037
intro 53038
mp 52974 6562 53039
intro 53040
dne 53041
mp 43452 53036 53042
refl 598
law 53044
subst 53019 5 1 53043 53045
subst 53011 601 17 53018 53046
mp 53027 6562 6562
intro 53048
intro 53049
mp 53029 6562 53050
intro 53051
dne 53052
subst 9495 598 17 53047 53053
mp 12893 6562 53054
intro 53055
gen 53056
mp 52977 53010 53057
intro 53058
dne 53059
mp 37 6562 53060
intro 53061
gen 53062
mp 52946 52971 53063
intro 53064
dne 53065
intro 53066
intro 53067
gen 53068
gen 53069
intro 53070
gen 53071
mp 52927 52940 53072
mp 2352 52910 53073
intro 53074
imp 52946 89
= 127 601
imp 53077 89
imp 43452 53078
imp 53079 89
imp 53080 89
all 53081
imp 53082 89
= 142 49434
imp 53084 89
imp 42785 53085
imp 53086 89
imp 53087 89
all 53088
imp 53089 89
spec 53088 1 6562
= 542 1760
imp 53092 89
all 53093
imp 53094 89
imp 53095 89
imp 1759 53096
imp 53097 89
imp 13068 53098
imp 1839 53099
all 53100
all 53101
imp 53102 13092
imp 53103 89
imp 53104 89
imp 13061 53105
imp 53106 89
imp 53107 89
all 53108
imp 53109 89
spec 43450 17 6562
= 1755 13116
imp 53112 89
all 53113
imp 53114 89
+ 13121 1753
= 394 53116
imp 53117 89
all 53118
imp 53119 89
imp 53120 89
imp 53115 53121
imp 53122 89
imp 1564 53123
imp 1657 53124
all 53125
all 53126
imp 53127 13031
imp 53128 89
imp 53129 89
imp 13114 53130
imp 53131 89
spec 53108 5 6562
+ 6515 1
= 53134 13159
imp 53135 89
all 53136
imp 53137 89
+ 13164 6514
= 542 53139
imp 53140 89
all 53141
imp 53142 89
imp 53143 89
imp 53138 53144
imp 53145 89
imp 13157 53146
imp 13144 53147
= 1755 13176
imp 53149 89
all 53150
imp 53151 89
+ 13181 1753
= 549 53153
imp 53154 89
all 53155
imp 53156 89
imp 53157 89
imp 53152 53158
imp 53159 89
imp 558 53160
imp 12588 53161
all 53162
spec 53163 5 6562
spec 53148 1 53164
mp 6052 53165 13221
mp 1564 53166 6562
intro 53167
intro 53168
gen 53169
gen 53170
mp 53127 6562 53171
mp 13030 53172 6562
intro 53173
mp 53129 13140 53174
intro 53175
mp 53132 53133 53176
intro 53177
mp 53110 53111 53178
intro 53179
mp 43452 6562 53180
+ 1678 1
= 53182 13239
imp 53183 89
all 53184
imp 53185 89
+ 13244 1677
= 127 53187
imp 53188 89
all 53189
imp 53190 89
imp 53191 89
imp 53186 53192
imp 53193 89
spec 13293 601 13362
mp 13264 53195 6562
+ 1844 1
= 53197 13266
imp 53198 89
all 53199
imp 53200 89
+ 13271 1843
= 142 53202
imp 53203 89
all 53204
imp 53205 89
imp 53206 89
imp 53201 53207
imp 53208 89
imp 13387 53209
imp 13372 53210
imp 6052 53124
all 53212
spec 53213 142 6562
spec 53211 1 53214
mp 13368 53215 13406
mp 13030 53216 6562
mp 53194 53196 53217
mp 53077 53181 53218
intro 53219
mp 53080 53091 53220
intro 53221
mp 53090 6562 53222
intro 53223
gen 53224
mp 13032 13046 53225
intro 53226
dne 53227
intro 53228
mp 2288 6562 13423
intro 53230
dne 53231
mp 2286 53229 53232
intro 53233
mp 1933 6562 6562
intro 53235
intro 53236
mp 2288 6562 53237
intro 53238
dne 53239
mp 1933 53234 53240
intro 53241
mp 2289 6562 6562
intro 53243
intro 53244
mp 2291 6562 53245
intro 53246
dne 53247
mp 2289 53242 53248
intro 53249
mp 2291 6562 13447
intro 53251
dne 53252
mp 1493 53250 53253
intro 53254
mp 2292 53255 6562
mp 53083 6562 53256
intro 53257
gen 53258
mp 2294 6562 53259
intro 53260
dne 53261
mp 53076 6562 53262
intro 53263
gen 53264
mp 2297 6562 53265
intro 53266
dne 53267
intro 53268
gen 53269
gen 53270
mp 2323 53075 53271
intro 53272
mp 2262 6562 46607
intro 53274
dne 53275
mp 2260 46604 53276
intro 53277
mp 1905 6562 6562
intro 53279
intro 53280
mp 2262 6562 53281
intro 53282
dne 53283
mp 1905 53278 53284
intro 53285
mp 2263 6562 6562
intro 53287
intro 53288
mp 2265 6562 53289
intro 53290
dne 53291
mp 2263 53286 53292
intro 53293
mp 2265 6562 13447
intro 53295
dne 53296
mp 1493 53294 53297
intro 53298
mp 2266 53299 6562
mp 9447 6562 53300
intro 53301
gen 53302
mp 2268 6562 53303
intro 53304
dne 53305
mp 1360 6562 53306
intro 53307
gen 53308
mp 2271 6562 53309
intro 53310
dne 53311
intro 53312
gen 53313
mp 2274 53273 53314
intro 53315
* 55 51
= 53317 1
+ 0 5
= 53319 5
+ 0 17
= 53321 17
= 53317 5
imp 30594 2166
imp 2005 2226
imp 53325 89
imp 53326 89
imp 46997 53327
imp 53328 89
imp 53329 89
all 53330
imp 53331 89
imp 53332 89
all 53333
imp 53334 89
imp 53335 89
all 53336
imp 53337 89
imp 53338 89
all 53339
imp 53340 89
imp 9428 53341
imp 53342 89
imp 53324 53343
imp 53344 89
imp 53323 53345
imp 2312 53346
imp 1916 53347
imp 2347 53348
imp 53322 53349
= 2168 127
imp 2219 33186
imp 1869 53352
imp 2217 53353
imp 43786 53354
imp 53351 53355
all 53356
+ 0 142
= 53358 142
imp 2219 33073
imp 43452 53360
imp 2217 53361
imp 2193 53362
imp 53359 53363
all 53364
all 53365
imp 33077 2166
imp 3260 2226
imp 53368 89
imp 53369 89
imp 33083 53370
imp 53371 89
imp 53372 89
all 53373
imp 53374 89
imp 53375 89
all 53376
imp 53377 89
imp 53378 89
all 53379
imp 53380 89
imp 53381 89
all 53382
imp 53383 89
imp 33082 53384
imp 53385 89
imp 53367 53386
imp 53387 89
imp 2219 53388
imp 1869 53389
imp 2217 53390
imp 1800 53391
imp 46941 53392
all 53393
all 53394
all 53395
imp 21540 2037
imp 2217 2125
imp 53398 89
imp 53399 89
imp 2082 53400
imp 53401 89
imp 53402 89
imp 21546 53403
imp 53404 89
imp 53405 89
all 53406
imp 53407 89
imp 53408 89
all 53409
imp 53410 89
imp 53411 89
all 53412
imp 53413 89
imp 53414 89
all 53415
imp 53416 89
imp 21545 53417
imp 53418 89
imp 53397 53419
imp 53420 89
imp 2031 53421
imp 1869 53422
imp 2217 53423
imp 2005 53424
imp 46997 53425
all 53426
all 53427
all 53428
all 53429
spec 48591 0 48592
spec 53430 51 53431
spec 53396 5 53432
spec 53366 1 53433
spec 53357 51 53434
spec 53350 1 53435
spec 3 5 6562
mp 53320 53436 53437
mp 1930 53438 6562
mp 1916 53439 6562
mp 1930 53440 6562
* 1479 51
= 53442 1
= 53442 52
refl 53317
law 53445
subst 53444 55 1 13479 53446
subst 53443 52 1 44245 53447
mp 53318 53441 53448
mp 46962 6562 53449
intro 53450
gen 53451
mp 1965 48378 53452
intro 53453
dne 53454
gen 53455
mp 2248 53316 53456
intro 53457
imp 21501 22477
imp 12023 53459
spec 42840 394 42841
spec 53460 542 53461
mp 2036 53462 6562
mp 2043 53463 52522
mp 36333 42823 53464
intro 53465
dne 53466
intro 53467
mp 2038 6562 53468
= 3533 1540
imp 43148 10818
imp 53471 89
imp 53472 89
imp 3341 53473
imp 53474 89
imp 53475 89
imp 3260 53476
imp 53477 89
imp 53478 89
imp 53470 53479
imp 53480 89
imp 53481 89
all 53482
imp 53483 89
imp 53484 89
all 53485
imp 53486 89
imp 53487 89
all 53488
imp 53489 89
spec 2143 127 6562
= 43824 720
= 2032 2387
imp 53493 89
all 53494
imp 53495 89
+ 2392 549
= 17 53497
imp 53498 89
all 53499
imp 53500 89
imp 53501 89
imp 53496 53502
imp 53503 89
imp 53504 89
imp 2384 53505
imp 53506 89
imp 53507 89
imp 1493 53508
imp 53509 89
imp 53510 89
all 53511
imp 53512 89
imp 53513 89
all 53514
imp 53515 89
imp 50403 89
imp 42785 53517
imp 53518 89
imp 53519 89
imp 2447 53520
imp 53521 89
imp 53522 89
imp 53516 53523
imp 53524 89
imp 53525 89
imp 53492 53526
imp 53527 89
imp 53528 89
all 53529
imp 53530 89
imp 53531 89
all 53532
imp 53533 89
spec 53488 17 6562
= 3541 549
imp 2419 12178
imp 53537 89
imp 53538 89
imp 1493 53539
imp 53540 89
imp 53541 89
all 53542
imp 53543 89
imp 53544 89
all 53545
imp 53546 89
imp 50395 89
imp 43452 53548
imp 53549 89
imp 53550 89
imp 2005 53551
imp 53552 89
imp 53553 89
imp 53547 53554
imp 53555 89
imp 53556 89
imp 53536 53557
imp 53558 89
imp 53559 89
all 53560
imp 53561 89
spec 53532 5 6562
spec 53560 1 6562
mp 1969 6562 6562
mp 2005 6562 6562
mp 2029 6562 6562
mp 2031 52816 6562
intro 53568
mp 2526 53567 53569
intro 53570
mp 2643 53566 53571
intro 53572
mp 2646 53565 53573
intro 53574
mp 2649 53564 53575
intro 53576
mp 53562 53563 53577
intro 53578
mp 53534 53535 53579
intro 53580
mp 53490 53491 53581
intro 53582
intro 53583
mp 2146 53469 53584
intro 53585
intro 53586
intro 53587
intro 53588
intro 53589
intro 53590
gen 53591
gen 53592
gen 53593
gen 53594
gen 53595
gen 53596
gen 53597
mp 2161 53458 53598
intro 53599
imp 2298 89
all 53601
imp 53602 89
imp 1966 53603
all 53604
imp 2272 89
all 53606
imp 53607 89
ind 1966
spec 53606 51 6562
mp 1916 53610 6562
intro 53611
mp 53608 53609 53612
imp 44453 89
all 53614
imp 53615 89
spec 53614 58 6562
* 593 127
s 53618
+ 53619 1
= 53620 6057
imp 53621 89
all 53622
imp 53623 89
+ 6062 53618
= 17 53625
imp 53626 89
all 53627
imp 53628 89
imp 53629 89
imp 53624 53630
imp 53631 89
imp 53632 89
imp 44442 53633
imp 53634 89
imp 53635 89
imp 1493 53636
imp 53637 89
imp 53638 89
all 53639
imp 53640 89
imp 53641 89
all 53642
imp 53643 89
imp 2312 53644
spec 1962 5 6562
spec 53645 1 53646
mp 1930 53647 6562
mp 1960 53617 53648
intro 53649
mp 53616 6562 53650
intro 53651
gen 53652
mp 1965 6562 53653
intro 53654
dne 53655
intro 53656
gen 53657
mp 53605 53613 53658
mp 1967 53600 53659
intro 53660
* 593 142
s 53662
+ 53663 1
= 53664 6057
imp 53665 89
all 53666
imp 53667 89
+ 6062 53662
= 17 53669
imp 53670 89
all 53671
imp 53672 89
imp 53673 89
imp 53668 53674
imp 53675 89
imp 53676 89
imp 44442 53677
imp 53678 89
imp 53679 89
imp 1493 53680
imp 53681 89
imp 53682 89
all 53683
imp 53684 89
imp 53685 89
all 53686
imp 53687 89
* 1606 394
s 53689
+ 53690 1
= 53691 9973
imp 53692 89
all 53693
imp 53694 89
+ 9978 53689
= 17 53696
imp 53697 89
all 53698
imp 53699 89
imp 53700 89
imp 53695 53701
imp 53702 89
imp 53703 89
imp 52949 53704
imp 53705 89
imp 53706 89
imp 1493 53707
imp 53708 89
imp 53709 89
all 53710
imp 53711 89
imp 53712 89
all 53713
imp 53714 89
= 7 411
imp 53716 89
all 53717
imp 53718 89
* 1 411
+ 53720 5
= 542 53721
imp 53722 89
all 53723
imp 53724 89
imp 53725 89
imp 53719 53726
imp 53727 89
imp 53728 355
imp 9968 53729
all 53730
all 53731
imp 53732 89
imp 53703 53733
imp 53734 89
imp 53735 89
all 53736
imp 53737 89
imp 53738 89
all 53739
imp 558 355
imp 12588 53741
all 53742
all 53743
imp 53744 89
imp 12631 53745
imp 53746 89
imp 53747 89
all 53748
imp 53749 89
imp 53750 89
all 53751
imp 53752 89
* 313 17
= 1540 722
imp 53755 89
all 53756
imp 53757 89
imp 53758 89
imp 719 53759
imp 53760 89
imp 53761 355
imp 713 53762
all 53763
all 53764
imp 53765 89
imp 709 53766
imp 53767 89
imp 53768 89
all 53769
imp 53770 89
imp 53771 89
all 53772
imp 53773 89
all 53774
all 53775
spec 745 5 6562
spec 53776 1 53777
spec 743 313 53778
spec 53753 53754 53779
* 1808 542
s 53781
+ 53782 1
= 53783 12594
imp 53784 89
all 53785
imp 53786 89
+ 12599 53781
= 17 53788
imp 53789 89
all 53790
imp 53791 89
imp 53792 89
imp 53787 53793
imp 53794 89
imp 53795 89
imp 16594 53796
imp 53797 89
imp 53798 89
imp 1493 53799
imp 53800 89
imp 53801 89
all 53802
imp 53803 89
imp 53804 89
all 53805
imp 53806 89
* 1773 549
s 53808
+ 53809 1
= 53810 11729
imp 53811 89
all 53812
imp 53813 89
+ 11734 53808
= 17 53815
imp 53816 89
all 53817
imp 53818 89
imp 53819 89
imp 53814 53820
imp 53821 89
imp 53822 89
imp 17380 53823
imp 53824 89
imp 53825 89
imp 1493 53826
imp 53827 89
imp 53828 89
all 53829
imp 53830 89
imp 53831 89
all 53832
imp 53833 89
= 127 1486
imp 53835 89
all 53836
imp 53837 89
imp 53838 89
imp 1484 53839
imp 53840 89
= 394 1760
imp 53842 89
all 53843
imp 53844 89
imp 53845 89
imp 1759 53846
imp 53847 89
imp 13039 53848
imp 12588 53849
all 53850
all 53851
= 127 53788
imp 53853 89
all 53854
imp 53855 89
imp 53856 89
imp 53787 53857
imp 53858 89
imp 53859 89
imp 53852 53860
imp 53861 89
imp 53862 89
imp 53841 53863
imp 53864 89
imp 53865 89
all 53866
imp 53867 89
spec 53832 5 6562
spec 53866 1 6562
= 1216 9290
imp 53871 89
all 53872
imp 53873 89
+ 46554 51
= 142 53875
imp 53876 89
all 53877
imp 53878 89
imp 53879 89
imp 53874 53880
imp 53881 89
= 246 1606
imp 53883 89
all 53884
imp 53885 89
= 246 1808
imp 53887 89
all 53888
imp 53889 89
= 7 9255
imp 53891 89
all 53892
imp 53893 89
* 1 9255
+ 53895 5
= 394 53896
imp 53897 89
all 53898
imp 53899 89
imp 53900 89
imp 53894 53901
imp 53902 89
imp 53903 46547
imp 53890 53904
spec 53731 0 6562
spec 53905 51 53906
spec 250 394 6562
mp 53886 53907 53908
mp 53882 53909 6562
mp 1493 6562 53910
= 5 549
imp 53912 89
* 1501 394
s 53914
= 1755 53915
imp 53916 89
all 53917
imp 53918 89
* 1 53915
+ 53920 1753
= 542 53921
imp 53922 89
all 53923
imp 53924 89
imp 53925 89
imp 53919 53926
imp 53927 89
= 17253 1773
imp 53929 89
all 53930
imp 53931 89
= 1342 1978
imp 53933 89
all 53934
imp 53935 89
* 1341 542
s 53937
= 7 53938
imp 53939 89
all 53940
imp 53941 89
* 1 53938
+ 53943 5
= 549 53944
imp 53945 89
all 53946
imp 53947 89
imp 53948 89
imp 53942 53949
imp 53950 89
* 1341 142
s 53952
= 7 53953
imp 53954 89
all 53955
imp 53956 89
* 1 53953
+ 53958 5
= 394 53959
imp 53960 89
all 53961
imp 53962 89
imp 53963 89
imp 53957 53964
imp 53965 89
imp 53951 53966
imp 53936 53967
imp 729 53728
imp 11723 53969
all 53970
spec 53971 6 6562
spec 53968 58 53972
= 1342 6
imp 53974 89
all 53975
imp 53976 89
imp 13206 53977
spec 190 6 6562
spec 53978 549 53979
mp 1839 53980 6562
mp 53932 53973 53981
* 313 542
s 53983
= 7 53984
imp 53985 89
all 53986
imp 53987 89
* 1 53984
+ 53989 5
= 549 53990
imp 53991 89
all 53992
imp 53993 89
imp 53994 89
imp 53988 53995
imp 53996 89
= 53134 53938
imp 53998 89
all 53999
imp 54000 89
+ 53943 6514
= 549 54002
imp 54003 89
all 54004
imp 54005 89
imp 54006 89
imp 54001 54007
imp 54008 89
imp 53997 54009
imp 42690 54010
* 1501 549
s 54012
= 1755 54013
imp 54014 89
all 54015
imp 54016 89
* 1 54013
+ 54018 1753
= 720 54019
imp 54020 89
all 54021
imp 54022 89
imp 54023 89
imp 54017 54024
imp 54025 89
imp 729 54026
imp 1752 54027
all 54028
spec 54029 5 6562
spec 54011 1 54030
mp 1839 54031 6562
all 53971
imp 2822 1550
all 54034
all 54035
imp 654 53997
imp 17848 54037
imp 54036 54038
* 183 1540
s 54040
= 7 54041
imp 54042 89
all 54043
imp 54044 89
* 1 54041
+ 54046 5
= 1748 54047
imp 54048 89
all 54049
imp 54050 89
imp 54051 89
imp 54045 54052
imp 54053 89
imp 54054 729
imp 2492 54055
all 54056
all 54057
imp 53728 729
imp 11723 54059
imp 54058 54060
all 54061
* 183 1748
s 54063
= 7 54064
imp 54065 89
all 54066
imp 54067 89
* 1 54064
+ 54069 5
= 1970 54070
imp 54071 89
all 54072
imp 54073 89
imp 54074 89
imp 54068 54075
imp 54076 89
imp 54077 1549
imp 541 54078
all 54079
all 54080
imp 558 1549
imp 1557 54082
imp 54081 54083
all 54084
all 54085
* 183 1970
s 54087
= 7 54088
imp 54089 89
all 54090
imp 54091 89
* 1 54088
+ 54093 5
= 2091 54094
imp 54095 89
all 54096
imp 54097 89
imp 54098 89
imp 54092 54099
imp 54100 89
= 1748 551
imp 54102 89
all 54103
imp 54104 89
imp 54105 89
imp 548 54106
imp 54107 89
imp 54101 54108
imp 541 54109
all 54110
all 54111
= 720 673
imp 54113 89
all 54114
imp 54115 89
imp 54116 89
imp 671 54117
imp 54118 89
imp 54119 54054
imp 1557 54120
imp 54112 54121
all 54122
all 54123
all 54124
* 183 2091
s 54126
= 7 54127
imp 54128 89
all 54129
imp 54130 89
* 1 54127
+ 54132 5
= 2054 54133
imp 54134 89
all 54135
imp 54136 89
imp 54137 89
imp 54131 54138
imp 54139 89
imp 54140 558
imp 541 54141
all 54142
all 54143
imp 1564 54077
imp 1557 54145
imp 54144 54146
all 54147
all 54148
all 54149
all 54150
= 2083 1542
imp 54152 89
all 54153
imp 54154 89
imp 54155 89
imp 1539 54156
imp 54157 89
imp 54158 558
imp 541 54159
all 54160
all 54161
= 2091 551
imp 54163 89
all 54164
imp 54165 89
imp 54166 89
imp 548 54167
imp 54168 89
imp 1564 54169
imp 1557 54170
imp 54162 54171
all 54172
all 54173
all 54174
all 54175
all 54176
spec 1573 394 6562
spec 54177 142 54178
spec 54151 127 54179
spec 54125 17 54180
spec 54086 1808 54181
spec 54062 5 54182
spec 54039 1 54183
mp 54033 54184 6562
mp 9968 54185 6562
mp 355 54186 6562
mp 53728 54032 54187
mp 53928 53982 54188
intro 54189
imp 1018 13206
imp 136 54191
spec 225 5 6562
spec 54192 549 54193
= 695 6
imp 54195 89
all 54196
imp 54197 89
imp 54198 136
spec 282 5 6562
spec 54199 549 54200
mp 9968 54201 6562
mp 7005 54194 54202
mp 53913 54203 6562
mp 1839 54190 54204
mp 1767 6562 54205
intro 54206
* 6 17
s 54208
+ 54209 1
* 16749 142
s 54211
= 54210 54212
imp 54213 89
all 54214
imp 54215 89
* 1 54212
+ 54217 54208
= 394 54218
imp 54219 89
all 54220
imp 54221 89
imp 54222 89
imp 54216 54223
imp 54224 89
subst 797 5 549 6562 9788
+ 1980 1
* 2826 142
s 54228
= 54227 54229
imp 54230 89
all 54231
imp 54232 89
* 1 54229
+ 54234 1979
= 394 54235
imp 54236 89
all 54237
imp 54238 89
imp 54239 89
imp 54233 54240
imp 54241 89
= 7 49440
imp 54243 89
all 54244
imp 54245 89
* 1 49440
+ 54247 5
= 142 54248
imp 54249 89
all 54250
imp 54251 89
imp 54252 89
imp 54246 54253
imp 54254 89
= 2032 49440
imp 54256 89
all 54257
imp 54258 89
+ 54247 549
= 142 54260
imp 54261 89
all 54262
imp 54263 89
imp 54264 89
imp 54259 54265
imp 54266 89
= 6641 49467
imp 54268 89
all 54269
imp 54270 89
* 1 49467
+ 54272 720
= 394 54273
imp 54274 89
all 54275
imp 54276 89
imp 54277 89
imp 54271 54278
imp 54279 89
= 7 49467
imp 54281 89
all 54282
imp 54283 89
+ 54272 5
= 394 54285
imp 54286 89
all 54287
imp 54288 89
imp 54289 89
imp 54284 54290
imp 54291 89
imp 54292 25059
imp 54280 54293
= 184 49494
imp 54295 89
all 54296
imp 54297 89
* 1 49494
+ 54299 17
= 542 54300
imp 54301 89
all 54302
imp 54303 89
imp 54304 89
imp 54298 54305
imp 54306 89
= 7 49494
imp 54308 89
all 54309
imp 54310 89
+ 54299 5
= 542 54312
imp 54313 89
all 54314
imp 54315 89
imp 54316 89
imp 54311 54317
imp 54318 89
imp 54319 119
imp 54307 54320
all 54321
= 184 53984
imp 54323 89
all 54324
imp 54325 89
+ 53989 17
= 549 54327
imp 54328 89
all 54329
imp 54330 89
imp 54331 89
imp 54326 54332
imp 54333 89
imp 53997 119
imp 54334 54335
all 54336
all 54337
= 720 492
imp 54339 89
all 54340
imp 54341 89
imp 54342 89
imp 490 54343
imp 54344 89
= 720 647
imp 54346 89
all 54347
imp 54348 89
imp 54349 89
imp 646 54350
imp 54351 89
imp 54352 119
imp 54345 54353
all 54354
all 54355
all 54356
spec 660 127 6562
spec 54357 17 54358
spec 54338 549 54359
spec 54322 542 54360
spec 54294 1 54361
* 1773 394
s 54363
= 2032 54364
imp 54365 89
all 54366
imp 54367 89
* 1 54364
+ 54369 549
= 542 54370
imp 54371 89
all 54372
imp 54373 89
imp 54374 89
imp 54368 54375
imp 54376 89
= 6641 1773
imp 54378 89
all 54379
imp 54380 89
= 6683 1978
imp 54382 89
all 54383
imp 54384 89
* 1978 542
s 54386
= 7 54387
imp 54388 89
all 54389
imp 54390 89
* 1 54387
+ 54392 5
= 549 54393
imp 54394 89
all 54395
imp 54396 89
imp 54397 89
imp 54391 54398
imp 54399 89
imp 54400 54292
imp 54385 54401
spec 53971 549 6562
spec 54402 542 54403
spec 107 1808 6562
mp 54381 54404 54405
mp 54377 54406 6562
mp 54267 54362 54407
= 184 455
imp 54409 89
all 54410
imp 54411 89
* 1 455
+ 54413 17
= 394 54414
imp 54415 89
all 54416
imp 54417 89
imp 54418 89
imp 54412 54419
imp 54420 89
subst 54421 5 549 6562 6562
mp 54255 54408 54422
subst 54242 542 1 54423 6562
subst 54225 549 5 54226 54424
mp 1767 6562 54425
intro 54426
mp 53913 54207 54427
intro 54428
dne 54429
intro 54430
intro 54431
gen 54432
gen 54433
mp 52949 6562 54434
mp 53703 54435 6562
intro 54436
mp 53706 53911 54437
intro 54438
mp 53709 53870 54439
intro 54440
mp 53868 53869 54441
intro 54442
intro 54443
mp 53732 6562 6562
intro 54445
intro 54446
mp 53734 6562 54447
intro 54448
dne 54449
mp 53732 54444 54450
intro 54451
mp 53703 6562 6562
intro 54453
intro 54454
mp 53734 6562 54455
intro 54456
dne 54457
mp 53703 54452 54458
intro 54459
mp 53735 54460 6562
mp 53834 6562 54461
intro 54462
gen 54463
mp 53737 6562 54464
intro 54465
dne 54466
mp 53807 6562 54467
intro 54468
gen 54469
mp 53740 53780 54470
intro 54471
dne 54472
intro 54473
mp 709 6562 6562
intro 54475
intro 54476
mp 1920 6562 54477
intro 54478
dne 54479
mp 709 54474 54480
intro 54481
mp 1919 6562 6562
intro 54483
intro 54484
mp 1920 6562 54485
intro 54486
dne 54487
mp 1919 54482 54488
intro 54489
mp 1921 6562 6562
intro 54491
intro 54492
mp 1923 6562 54493
intro 54494
dne 54495
mp 1921 54490 54496
intro 54497
mp 1923 6562 13447
intro 54499
dne 54500
mp 1493 54498 54501
intro 54502
mp 1924 54503 6562
mp 53715 6562 54504
intro 54505
gen 54506
mp 1926 6562 54507
intro 54508
dne 54509
mp 53688 6562 54510
intro 54511
gen 54512
mp 1929 6562 54513
intro 54514
dne 54515
intro 54516
gen 54517
gen 54518
mp 1963 53661 54519
intro 54520
= 51 1486
imp 54522 89
all 54523
imp 54524 89
imp 54525 89
imp 1484 54526
imp 54527 89
= 51 348
imp 54529 89
all 54530
imp 54531 89
imp 54532 89
imp 337 54533
imp 54534 89
= 51 1760
imp 54536 89
all 54537
imp 54538 89
imp 54539 89
imp 1759 54540
imp 54541 89
imp 54535 54542
imp 1497 54543
all 54544
all 54545
imp 54528 89
imp 54546 54547
imp 54548 89
imp 54549 89
imp 54528 54550
imp 54551 89
imp 54552 89
all 54553
imp 54554 89
spec 1914 51 6562
s 1297
= 1216 54557
imp 54558 89
all 54559
imp 54560 89
* 1 54557
+ 54562 51
= 51 54563
imp 54564 89
all 54565
imp 54566 89
imp 54567 89
imp 54561 54568
imp 54569 89
* 183 51
s 54571
= 7 54572
imp 54573 89
all 54574
imp 54575 89
* 1 54572
+ 54577 5
= 51 54578
imp 54579 89
all 54580
imp 54581 89
imp 54582 89
imp 54576 54583
imp 54584 89
* 1501 51
s 54586
= 1755 54587
imp 54588 89
all 54589
imp 54590 89
* 1 54587
+ 54592 1753
= 51 54593
imp 54594 89
all 54595
imp 54596 89
imp 54597 89
imp 54591 54598
imp 54599 89
imp 54585 54600
imp 1497 54601
all 54602
all 54603
imp 54570 89
imp 54604 54605
imp 54606 89
imp 54607 89
imp 54570 54608
imp 54609 89
spec 54553 51 6562
+ 1215 0
= 54612 54557
spec 54559 0 6562
= 54612 1
+ 51 51
= 1 54557
= 54557 1
= 1 54616
= 54616 1
+ 51 0
s 54621
= 54622 208
refl 54622
law 54624
subst 54623 54621 51 48255 54625
addS 51 0
law 54627
subst 54620 54622 1215 54626 54628
refl 54616
law 54630
subst 54619 54616 1215 54629 54631
= 54557 208
refl 54557
law 54634
subst 54633 1297 51 33282 54635
subst 54618 1215 54616 54632 54636
subst 54617 54557 54616 54637 54635
+ 54616 0
add0 54616
law 54640
= 54612 14650
refl 54612
law 54643
subst 54642 1215 54616 54632 54644
subst 54615 54639 54616 54641 54645
subst 54615 54616 54557 54638 54646
mp 54613 54614 54647
intro 54648
mp 54561 6562 54649
* 0 54557
+ 54651 51
= 51 54652
spec 54565 0 6562
= 1 54652
= 54652 1
+ 0 51
spec 3 51 6562
= 54652 42392
= 54651 1
* 0 54616
spec 49 54616 6562
= 54651 48
refl 54651
law 54664
subst 54663 54557 54616 54637 54665
subst 54660 54661 0 54662 54666
refl 54652
law 54668
subst 54659 54651 0 54667 54669
subst 54656 54657 51 54658 54670
subst 54655 54652 51 54671 54669
mp 54653 54654 54672
intro 54673
mp 54567 54650 54674
intro 54675
mp 54570 6562 54676
spec 196 5 6562
imp 112 13206
imp 30594 54679
spec 13215 0 13216
spec 54680 5 54681
mp 1497 54682 6562
mp 6781 54683 6788
mp 48382 54678 54684
intro 54685
dne 54686
intro 54687
intro 54688
gen 54689
gen 54690
mp 54604 6562 54691
mp 54570 54692 54676
intro 54693
mp 54607 54677 54694
intro 54695
mp 54610 54611 54696
intro 54697
mp 54555 54556 54698
intro 54699
mp 1916 54521 54700
intro 54701
mp 1745 6562 44744
spec 13215 1 13216
spec 42382 5 54704
mp 201 54705 6562
mp 219 54706 6562
mp 48382 54678 54707
intro 54708
dne 54709
intro 54710
mp 1896 54703 54711
intro 54712
intro 54713
gen 54714
gen 54715
mp 1902 54702 54716
intro 54717
imp 5989 89
all 54719
imp 54720 89
imp 1741 54721
all 54722
imp 3074 89
all 54724
imp 54725 89
ind 1741
spec 54724 51 6562
spec 1532 1 6562
mp 1532 54728 54729
intro 54730
mp 54726 54727 54731
imp 6082 89
all 54733
imp 54734 89
spec 54733 6336 6562
= 6136 6057
imp 54737 89
all 54738
imp 54739 89
+ 6062 6134
= 17 54741
imp 54742 89
all 54743
imp 54744 89
imp 54745 89
imp 54740 54746
imp 54747 89
imp 54748 89
imp 6055 54749
imp 54750 89
imp 54751 89
imp 1493 54752
imp 54753 89
imp 54754 89
all 54755
imp 54756 89
imp 54757 89
all 54758
imp 54759 89
imp 6019 54760
= 8614 1619
imp 54762 89
all 54763
imp 54764 89
+ 1624 8612
= 17 54766
imp 54767 89
all 54768
imp 54769 89
imp 54770 89
imp 54765 54771
imp 54772 89
imp 54773 89
imp 9741 54774
imp 54775 89
imp 54776 89
imp 1493 54777
imp 54778 89
imp 54779 89
all 54780
imp 54781 89
imp 54782 89
all 54783
imp 54784 89
imp 7126 54785
all 54786
spec 1647 17 6562
spec 54787 5 54788
spec 54761 1 54789
mp 1605 54790 6562
mp 1644 54736 54791
intro 54792
mp 54735 6562 54793
intro 54794
gen 54795
mp 1740 6562 54796
intro 54797
dne 54798
intro 54799
gen 54800
mp 54723 54732 54801
gen 54802
mp 1743 54718 54803
intro 54804
imp 6303 796
imp 9766 1705
imp 54807 89
imp 54808 89
all 54809
imp 54810 89
imp 1110 6387
imp 3616 54812
imp 54813 89
imp 54811 54814
imp 54815 89
imp 54816 89
imp 965 54817
imp 54818 89
imp 54819 89
imp 54806 54820
imp 54821 89
imp 54822 89
all 54823
imp 54824 89
imp 54825 89
all 54826
imp 54827 89
spec 1737 5 6562
spec 54828 1 54829
imp 1054 796
imp 9766 6381
imp 54832 89
imp 54833 89
all 54834
imp 54835 89
imp 54836 6390
imp 54837 89
imp 54838 89
imp 54831 54839
imp 54840 89
imp 54841 89
imp 54806 54842
imp 54843 89
imp 54844 89
all 54845
imp 54846 89
imp 54847 89
all 54848
imp 54849 89
imp 7075 796
imp 12671 6615
imp 54852 89
imp 54853 89
all 54854
imp 54855 89
imp 6621 7098
imp 4258 54857
imp 54858 89
imp 54856 54859
imp 54860 89
imp 54861 89
imp 6613 54862
imp 54863 89
imp 54864 89
imp 54851 54865
imp 54866 89
imp 54867 89
all 54868
imp 54869 89
imp 54870 89
all 54871
imp 54872 89
spec 54871 5 6562
spec 6399 1 6562
mp 1730 54875 6562
intro 54876
mp 6401 54874 54877
intro 54878
mp 54873 6562 54879
intro 54880
gen 54881
mp 1732 6562 54882
intro 54883
dne 54884
mp 54850 6562 54885
intro 54886
gen 54887
mp 1735 54830 54888
intro 54889
dne 54890
gen 54891
gen 54892
mp 1738 54805 54893
intro 54894
imp 409 54828
all 54896
all 54897
= 7 6
imp 54899 89
all 54900
imp 54901 89
= 7 183
imp 54903 89
all 54904
imp 54905 89
imp 54906 54828
imp 12671 1705
imp 54908 89
imp 54909 89
all 54910
imp 54911 89
imp 1110 7098
imp 4258 54913
imp 54914 89
imp 54912 54915
imp 54916 89
imp 54917 89
imp 965 54918
imp 54919 89
imp 54920 89
imp 54851 54921
imp 54922 89
imp 54923 89
all 54924
imp 54925 89
imp 54926 89
all 54927
imp 54928 89
imp 409 54929
all 54930
spec 54931 208 6562
spec 54907 1 54932
spec 107 208 6562
mp 54902 54933 54934
gen 54935
intro 54936
all 54907
imp 54897 54938
all 54939
imp 2165 1736
all 54941
ind 54897
spec 196 1 6562
imp 112 201
imp 1497 54945
spec 42383 0 42384
spec 54946 1 54947
mp 2165 54948 6562
mp 112 54949 47195
mp 195 54944 54950
intro 54951
dne 54952
intro 54953
gen 54954
mp 54942 54943 54955
imp 6611 89
imp 1652 1744
imp 796 1744
imp 1497 1673
all 54960
all 54961
imp 54962 2261
imp 54963 89
imp 54964 89
imp 1493 54965
imp 54966 89
imp 54967 89
all 54968
imp 54969 89
imp 54970 89
all 54971
imp 54972 89
= 64 17
imp 54974 89
imp 54973 54975
imp 54976 89
imp 54977 89
all 54978
imp 54979 89
imp 1270 1719
imp 1714 54981
imp 54982 89
imp 54980 54983
imp 54984 89
imp 54985 89
imp 54959 54986
imp 54987 89
imp 54988 89
imp 54958 54989
imp 54990 89
imp 54991 89
all 54992
imp 54993 89
spec 54826 0 6562
imp 6611 1744
imp 206 1744
= 64 5
imp 54998 89
imp 6840 54999
imp 55000 89
imp 55001 89
all 55002
imp 55003 89
imp 207 6622
imp 1220 55005
imp 55006 89
imp 55004 55007
imp 55008 89
imp 55009 89
imp 54997 55010
imp 55011 89
imp 55012 89
imp 54996 55013
imp 55014 89
spec 54992 1 6562
mp 54996 6562 44744
mp 54997 6562 44744
imp 6815 1521
imp 55019 89
imp 55020 89
imp 1493 55021
imp 55022 89
imp 55023 89
all 55024
imp 55025 89
imp 55026 89
all 55027
imp 55028 89
imp 56 89
imp 55029 55030
imp 55031 89
spec 55002 51 6562
spec 1532 17 6562
mp 55029 6562 55034
mp 56 55035 13479
intro 55036
mp 55032 55033 55037
intro 55038
mp 55004 6562 55039
intro 44711
mp 55006 55040 55041
intro 55042
mp 55009 55018 55043
intro 55044
mp 55012 55017 55045
intro 55046
mp 55015 55016 55047
intro 55048
mp 54994 54995 55049
intro 55050
mp 54828 6562 55051
intro 55052
imp 12671 6381
imp 55054 89
imp 55055 89
all 55056
imp 55057 89
imp 6344 7098
imp 4258 55059
imp 55060 89
imp 55058 55061
imp 55062 89
imp 55063 89
imp 54831 55064
imp 55065 89
imp 55066 89
imp 54851 55067
imp 55068 89
imp 55069 89
all 55070
imp 55071 89
imp 55072 89
all 55073
imp 55074 89
imp 7213 796
imp 9626 1705
imp 55077 89
imp 55078 89
all 55079
imp 55080 89
imp 1110 7250
imp 3723 55082
imp 55083 89
imp 55081 55084
imp 55085 89
imp 55086 89
imp 965 55087
imp 55088 89
imp 55089 89
imp 55076 55090
imp 55091 89
imp 55092 89
all 55093
imp 55094 89
imp 55095 89
all 55096
imp 55097 89
imp 453 55098
spec 55099 1 6562
+ 1480 1
= 55101 17
imp 55102 89
all 55103
imp 55104 89
= 7 1480
imp 55106 89
all 55107
imp 55108 89
= 184 9392
imp 55110 89
all 55111
imp 55112 89
= 9393 5
imp 55114 89
all 55115
imp 55116 89
imp 55117 201
imp 55113 55118
s 55
spec 42383 55120 42384
spec 55119 5 55121
= 208 55120
spec 42389 55120 42390
= 1 1480
= 1480 1
= 1480 208
refl 55120
law 55128
subst 55127 55 1 13479 55129
subst 55126 208 42392 42412 55130
subst 55126 42392 246 42394 55131
subst 55125 55120 246 55132 55129
subst 42388 246 55120 55133 42413
mp 55123 55124 55134
mp 55109 55122 55135
= 1011 17
imp 55137 89
all 55138
imp 55139 89
= 55101 905
imp 55141 89
all 55142
imp 55143 89
= 9393 17451
imp 55145 89
all 55146
imp 55147 89
+ 17451 1
= 55149 5
imp 55150 89
all 55151
imp 55152 89
imp 55153 55117
imp 55148 55154
+ 9290 1
= 55156 17
imp 55157 89
all 55158
imp 55159 89
= 55156 5
imp 55161 89
all 55162
imp 55163 89
imp 123 55164
imp 55160 55165
all 55166
spec 140 55120 6562
spec 55167 268 55168
spec 55155 5 55169
= 9393 3454
imp 55171 89
all 55172
imp 55173 89
imp 123 55174
imp 255 55175
imp 4258 55176
all 55177
spec 9410 127 9411
spec 55178 1 55179
spec 9400 1 55180
imp 1652 89
imp 9383 89
imp 55183 1010
spec 589 127 6562
spec 55184 51 55185
mp 55182 55186 6562
mp 1714 55181 55187
subst 9432 0 1 44680 9437
= 1 905
subst 55190 268 5 6562 44370
subst 1017 268 0 55189 55191
mp 796 6562 55192
intro 55193
mp 206 55194 47197
intro 55195
mp 6783 47196 55196
mp 259 55188 55197
mp 107 55198 42473
mp 55144 55170 55199
imp 44366 55153
spec 125 268 6562
spec 55201 5 55202
mp 842 55203 6562
mp 55140 55200 55204
mp 55105 55136 55205
mp 409 55100 55206
imp 9626 6615
imp 55208 89
imp 55209 89
all 55210
imp 55211 89
imp 6621 7250
imp 3723 55213
imp 55214 89
imp 55212 55215
imp 55216 89
imp 55217 89
imp 6613 55218
imp 55219 89
imp 55220 89
imp 55076 55221
imp 55222 89
imp 55223 89
all 55224
imp 55225 89
imp 55226 89
all 55227
imp 55228 89
imp 7677 796
imp 6907 796
imp 9675 6924
imp 55232 89
imp 55233 89
all 55234
imp 55235 89
imp 6930 7732
imp 7731 55237
imp 55238 89
imp 55236 55239
imp 55240 89
imp 55241 89
imp 55231 55242
imp 55243 89
imp 55244 89
imp 55230 55245
imp 55246 89
imp 55247 89
all 55248
imp 55249 89
imp 55250 89
all 55251
imp 55252 89
imp 6946 796
imp 7781 6976
imp 55255 89
imp 55256 89
all 55257
imp 55258 89
imp 6982 7795
imp 7790 55260
imp 55261 89
imp 55259 55262
imp 55263 89
imp 55264 89
imp 55254 55265
imp 55266 89
imp 55267 89
imp 7750 55268
imp 55269 89
imp 55270 89
all 55271
imp 55272 89
imp 55273 89
all 55274
imp 55275 89
= 313 0
imp 7677 55277
imp 6907 55277
imp 12588 7695
all 55280
all 55281
imp 55282 12632
imp 55283 89
imp 55284 89
imp 1493 55285
imp 55286 89
imp 55287 89
all 55288
imp 55289 89
imp 55290 89
all 55291
imp 55292 89
imp 55293 6924
imp 55294 89
imp 55295 89
all 55296
imp 55297 89
imp 55298 55239
imp 55299 89
imp 55300 89
imp 55279 55301
imp 55302 89
imp 55303 89
imp 55278 55304
imp 55305 89
imp 55306 89
all 55307
imp 55308 89
spec 55274 183 6562
imp 7213 44571
imp 2037 44571
imp 9968 7230
all 55313
all 55314
imp 55315 12571
imp 55316 89
imp 55317 89
imp 1493 55318
imp 55319 89
imp 55320 89
all 55321
imp 55322 89
imp 55323 89
all 55324
imp 55325 89
imp 55326 9528
imp 55327 89
imp 55328 89
all 55329
imp 55330 89
imp 6621 9559
imp 3723 55332
imp 55333 89
imp 55331 55334
imp 55335 89
imp 55336 89
imp 55312 55337
imp 55338 89
imp 55339 89
imp 55311 55340
imp 55341 89
spec 55307 5 6562
mp 7213 6562 6562
intro 55344
dne 55345
intro 55346
mp 55311 6562 55347
mp 2037 6562 6562
intro 55349
dne 55350
intro 55351
mp 55312 6562 55352
imp 6052 6106
all 55354
all 55355
= 10567 6057
imp 55357 89
all 55358
imp 55359 89
+ 6062 10565
= 17 55361
imp 55362 89
all 55363
imp 55364 89
imp 55365 89
imp 55360 55366
imp 55367 89
imp 55368 89
imp 55356 55369
imp 55370 89
imp 55371 89
imp 1493 55372
imp 55373 89
imp 55374 89
all 55375
imp 55376 89
imp 55377 89
all 55378
imp 55379 89
* 10640 5
= 55381 142
imp 55382 89
imp 55380 55383
imp 55384 89
spec 55329 10640 6562
s 12295
+ 55387 1
= 55388 9973
imp 55389 89
all 55390
imp 55391 89
+ 9978 12295
= 17 55393
imp 55394 89
all 55395
imp 55396 89
imp 55397 89
imp 55392 55398
imp 55399 89
imp 55400 89
imp 55315 55401
imp 55402 89
imp 55403 89
imp 1493 55404
imp 55405 89
imp 55406 89
all 55407
imp 55408 89
imp 55409 89
all 55410
imp 55411 89
imp 7244 55412
imp 1610 7695
all 55414
all 55415
= 12294 1619
imp 55417 89
all 55418
imp 55419 89
+ 1624 12292
= 17 55421
imp 55422 89
all 55423
imp 55424 89
imp 55425 89
imp 55420 55426
imp 55427 89
imp 55428 89
imp 55416 55429
imp 55430 89
imp 55431 89
imp 1493 55432
imp 55433 89
imp 55434 89
all 55435
imp 55436 89
imp 55437 89
all 55438
imp 55439 89
imp 9241 55440
all 55441
spec 1647 542 6562
spec 55442 17 55443
spec 55413 1 55444
mp 12671 55445 6562
mp 55380 6562 55446
* 1575 17
= 55448 1
* 542 64
* 549 9819
= 55451 1
= 55451 4678
refl 55450
law 55454
subst 55453 64 127 6562 55455
subst 55452 42927 142 6562 55456
= 1 55451
* 1 3454
* 5 49202
= 55460 59
refl 55459
law 55462
subst 55461 3454 3045 49205 55463
spec 51659 5 51660
* 3456 5
* 4676 17
= 55467 6336
refl 55466
law 55469
subst 55468 3456 10640 51480 55470
= 1 55467
spec 44844 5 51670
subst 55472 55466 55450 55473 55470
subst 55452 55466 55381 55471 55474
subst 55452 55381 55459 55465 55475
subst 55452 55459 51386 55464 55476
subst 55458 55450 51386 55477 55455
subst 55449 55459 51386 55464 55465
subst 55449 51386 55450 55478 55479
subst 55449 55450 142 55457 55480
mp 55382 55447 55481
intro 55482
mp 55385 55386 55483
intro 55484
mp 55331 6562 55485
= 4678 0
subst 6373 127 0 6562 36507
subst 55487 0 127 55488 46060
= 1 22319
refl 42927
law 55491
subst 55490 42927 142 6562 55492
subst 6809 42927 0 55489 55493
mp 2037 6562 55494
intro 55495
mp 6344 7879 55496
intro 55497
intro 55498
mp 55333 55486 55499
intro 55500
mp 55336 55353 55501
intro 55502
mp 55339 55348 55503
intro 55504
mp 55342 55343 55505
intro 55506
mp 55309 55310 55507
intro 55508
intro 55509
mp 1704 6562 6562
intro 55511
intro 55512
mp 54908 6562 55513
intro 55514
dne 55515
mp 1704 55510 55516
intro 55517
mp 12671 6562 6562
intro 55519
intro 55520
mp 54908 6562 55521
intro 55522
dne 55523
mp 12671 55518 55524
intro 55525
mp 54909 55526 6562
mp 55276 6562 55527
intro 55528
gen 55529
mp 54911 6562 55530
intro 55531
dne 55532
intro 55533
mp 54914 6562 6562
intro 55535
intro 55536
mp 54916 6562 55537
intro 55538
dne 55539
mp 54914 55534 55540
intro 55541
mp 54912 6562 6562
intro 55543
intro 55544
mp 54916 6562 55545
intro 55546
dne 55547
mp 54912 55542 55548
intro 55549
mp 54917 6562 6562
intro 55551
intro 55552
mp 54919 6562 55553
intro 55554
dne 55555
mp 54917 55550 55556
intro 55557
mp 54919 6562 47118
intro 55559
dne 55560
mp 965 55558 55561
intro 55562
mp 54920 6562 6562
intro 55564
intro 55565
mp 54922 6562 55566
intro 55567
dne 55568
mp 54920 55563 55569
intro 55570
mp 54851 6562 6562
intro 55572
intro 55573
mp 54922 6562 55574
intro 55575
dne 55576
mp 54851 55571 55577
intro 55578
mp 54923 55579 6562
mp 55253 6562 55580
intro 55581
gen 55582
mp 54925 6562 55583
intro 55584
dne 55585
mp 55229 6562 55586
intro 55587
gen 55588
mp 54928 55207 55589
intro 55590
dne 55591
mp 55075 6562 55592
intro 55593
gen 55594
mp 844 6562 55595
intro 55596
dne 55597
mp 54828 6562 55598
intro 55599
mp 6622 55053 55600
intro 55601
dne 55602
mp 54828 6562 55603
intro 55604
mp 206 6562 6562
intro 55606
dne 55607
intro 55608
intro 55609
mp 55006 55040 55610
intro 55611
mp 55009 55018 55612
intro 55613
mp 55012 55017 55614
intro 55615
mp 55015 55016 55616
intro 55617
mp 54994 54995 55618
intro 55619
mp 54828 6562 55620
intro 55621
mp 207 55605 55622
intro 55623
dne 55624
mp 54828 6562 55625
intro 55626
imp 665 1242
imp 1714 55628
spec 6803 17 6804
spec 55629 51 55630
mp 1220 55631 6562
mp 6611 55632 6562
mp 6793 6794 55633
intro 55634
dne 55635
intro 55636
intro 55637
mp 55006 55040 55638
intro 55639
mp 55009 55018 55640
intro 55641
mp 55012 55017 55642
intro 55643
mp 55015 55016 55644
intro 55645
mp 54994 54995 55646
intro 55647
mp 54828 6562 55648
intro 55649
mp 54957 55627 55650
intro 55651
dne 55652
intro 55653
imp 969 55098
spec 55655 1 6562
imp 136 201
imp 1557 55657
spec 42383 5 42384
spec 55658 17 55659
mp 409 55660 6562
spec 54199 17 54200
mp 616 55662 6562
mp 405 55661 55663
mp 453 55656 55664
intro 55665
gen 55666
mp 54931 55654 55667
intro 55668
gen 55669
intro 55670
gen 55671
mp 54940 54956 55672
mp 54898 54937 55673
gen 55674
mp 1738 54895 55675
intro 55676
s 11660
+ 55678 1
= 55679 9973
imp 55680 89
all 55681
imp 55682 89
+ 9978 11660
= 17 55684
imp 55685 89
all 55686
imp 55687 89
imp 55688 89
imp 55683 55689
imp 55690 89
imp 55691 89
imp 12534 55692
imp 55693 89
imp 55694 89
imp 1493 55695
imp 55696 89
imp 55697 89
all 55698
imp 55699 89
imp 55700 89
all 55701
imp 55702 89
imp 55691 53733
imp 55704 89
imp 55705 89
all 55706
imp 55707 89
imp 55708 89
all 55709
spec 53753 1142 53779
s 6147
+ 55712 1
= 55713 12594
imp 55714 89
all 55715
imp 55716 89
+ 12599 6147
= 17 55718
imp 55719 89
all 55720
imp 55721 89
imp 55722 89
imp 55717 55723
imp 55724 89
imp 55725 89
imp 12591 55726
imp 55727 89
imp 55728 89
imp 1493 55729
imp 55730 89
imp 55731 89
all 55732
imp 55733 89
imp 55734 89
all 55735
imp 55736 89
imp 11723 6106
all 55738
all 55739
* 549 1540
s 55741
+ 55742 1
= 55743 11729
imp 55744 89
all 55745
imp 55746 89
+ 11734 55741
= 17 55748
imp 55749 89
all 55750
imp 55751 89
imp 55752 89
imp 55747 55753
imp 55754 89
imp 55755 89
imp 55740 55756
imp 55757 89
imp 55758 89
imp 1493 55759
imp 55760 89
imp 55761 89
all 55762
imp 55763 89
imp 55764 89
all 55765
imp 55766 89
= 394 6313
imp 55768 89
all 55769
imp 55770 89
imp 55771 89
imp 6312 55772
imp 55773 89
imp 13039 55774
imp 12588 55775
all 55776
all 55777
= 127 55718
imp 55779 89
all 55780
imp 55781 89
imp 55782 89
imp 55717 55783
imp 55784 89
imp 55785 89
imp 55778 55786
imp 55787 89
imp 55788 89
imp 53841 55789
imp 55790 89
imp 55791 89
all 55792
imp 55793 89
spec 55765 5 6562
spec 55792 1 6562
= 1660 53915
imp 55797 89
all 55798
imp 55799 89
+ 53920 1658
= 542 55801
imp 55802 89
all 55803
imp 55804 89
imp 55805 89
imp 55800 55806
imp 55807 89
spec 53968 11994 53972
mp 53932 55809 53981
= 6308 53938
imp 55811 89
all 55812
imp 55813 89
+ 53943 6306
= 549 55815
imp 55816 89
all 55817
imp 55818 89
imp 55819 89
imp 55814 55820
imp 55821 89
imp 53997 55822
imp 42690 55823
= 6093 54013
imp 55825 89
all 55826
imp 55827 89
+ 54018 6091
= 720 55829
imp 55830 89
all 55831
imp 55832 89
imp 55833 89
imp 55828 55834
imp 55835 89
imp 729 55836
imp 1752 55837
all 55838
spec 55839 5 6562
spec 55824 1 55840
mp 1839 55841 6562
mp 53728 55842 54187
mp 55808 55810 55843
intro 55844
mp 1839 55845 54204
mp 1672 6562 55846
intro 55847
* 17 1748
s 55849
+ 55850 1
= 55851 54212
imp 55852 89
all 55853
imp 55854 89
+ 54217 55849
= 394 55856
imp 55857 89
all 55858
imp 55859 89
imp 55860 89
imp 55855 55861
imp 55862 89
= 6308 54229
imp 55864 89
all 55865
imp 55866 89
+ 54234 6306
= 394 55868
imp 55869 89
all 55870
imp 55871 89
imp 55872 89
imp 55867 55873
imp 55874 89
subst 55875 542 1 54423 6562
subst 55863 549 5 54226 55876
mp 1672 6562 55877
intro 55878
mp 53913 55848 55879
intro 55880
dne 55881
intro 55882
intro 55883
gen 55884
gen 55885
mp 12534 6562 55886
mp 55691 55887 6562
intro 55888
mp 55694 53911 55889
intro 55890
mp 55697 55796 55891
intro 55892
mp 55794 55795 55893
intro 55894
intro 55895
mp 55704 6562 54447
intro 55897
dne 55898
mp 53732 55896 55899
intro 55900
mp 55691 6562 6562
intro 55902
intro 55903
mp 55704 6562 55904
intro 55905
dne 55906
mp 55691 55901 55907
intro 55908
mp 55705 55909 6562
mp 55767 6562 55910
intro 55911
gen 55912
mp 55707 6562 55913
intro 55914
dne 55915
mp 55737 6562 55916
intro 55917
gen 55918
mp 55710 55711 55919
intro 55920
dne 55921
intro 55922
mp 1595 6562 54477
intro 55924
dne 55925
mp 709 55923 55926
intro 55927
mp 1593 6562 6562
intro 55929
intro 55930
mp 1595 6562 55931
intro 55932
dne 55933
mp 1593 55928 55934
intro 55935
mp 1596 6562 6562
intro 55937
intro 55938
mp 1598 6562 55939
intro 55940
dne 55941
mp 1596 55936 55942
intro 55943
mp 1598 6562 13447
intro 55945
dne 55946
mp 1493 55944 55947
intro 55948
mp 1599 55949 6562
mp 55703 6562 55950
intro 55951
gen 55952
mp 1601 6562 55953
intro 55954
dne 55955
mp 12531 6562 55956
intro 55957
gen 55958
mp 1604 6562 55959
intro 55960
dne 55961
intro 55962
gen 55963
gen 55964
gen 55965
mp 1648 55677 55966
intro 55967
* 313 549
s 55969
= 7 55970
imp 55971 89
all 55972
imp 55973 89
* 1 55970
+ 55975 5
= 720 55976
imp 55977 89
all 55978
imp 55979 89
imp 55980 89
imp 55974 55981
imp 55982 89
imp 55983 89
all 55984
imp 1549 89
all 55986
imp 55987 89
= 1748 348
imp 55989 89
all 55990
imp 55991 89
imp 55992 89
imp 337 55993
imp 55994 89
imp 55995 89
all 55996
imp 55997 89
all 55998
spec 365 542 6562
spec 55999 394 56000
spec 55988 5 56001
= 184 55970
imp 56003 89
all 56004
imp 56005 89
+ 55975 17
= 720 56007
imp 56008 89
all 56009
imp 56010 89
imp 56011 89
imp 56006 56012
imp 56013 89
* 591 720
s 56015
= 7 56016
imp 56017 89
all 56018
imp 56019 89
* 1 56016
+ 56021 5
= 1540 56022
imp 56023 89
all 56024
imp 56025 89
imp 56026 89
imp 56020 56027
imp 56028 89
* 591 542
s 56030
= 184 56031
imp 56032 89
all 56033
imp 56034 89
* 1 56031
+ 56036 17
= 549 56037
imp 56038 89
all 56039
imp 56040 89
imp 56041 89
imp 56035 56042
imp 56043 89
= 7 56031
imp 56045 89
all 56046
imp 56047 89
+ 56036 5
= 549 56049
imp 56050 89
all 56051
imp 56052 89
imp 56053 89
imp 56048 56054
imp 56055 89
imp 56056 119
imp 56044 56057
* 593 549
s 56059
= 184 56060
imp 56061 89
all 56062
imp 56063 89
* 1 56060
+ 56065 17
= 720 56066
imp 56067 89
all 56068
imp 56069 89
imp 56070 89
imp 56064 56071
imp 56072 89
= 7 56060
imp 56074 89
all 56075
imp 56076 89
+ 56065 5
= 720 56078
imp 56079 89
all 56080
imp 56081 89
imp 56082 89
imp 56077 56083
imp 56084 89
imp 56085 119
imp 56073 56086
all 56087
* 313 720
s 56089
= 184 56090
imp 56091 89
all 56092
imp 56093 89
* 1 56090
+ 56095 17
= 1540 56096
imp 56097 89
all 56098
imp 56099 89
imp 56100 89
imp 56094 56101
imp 56102 89
= 7 56090
imp 56104 89
all 56105
imp 56106 89
+ 56095 5
= 1540 56108
imp 56109 89
all 56110
imp 56111 89
imp 56112 89
imp 56107 56113
imp 56114 89
imp 56115 119
imp 56103 56116
all 56117
all 56118
= 1748 492
imp 56120 89
all 56121
imp 56122 89
imp 56123 89
imp 490 56124
imp 56125 89
= 1748 647
imp 56127 89
all 56128
imp 56129 89
imp 56130 89
imp 646 56131
imp 56132 89
imp 56133 119
imp 56126 56134
all 56135
all 56136
all 56137
spec 660 394 6562
spec 56138 142 56139
spec 56119 17 56140
spec 56088 1 56141
spec 56058 5 56142
imp 56029 56056
imp 2486 56144
imp 713 54055
all 56146
spec 56147 17 6562
spec 56145 1 56148
mp 2816 56149 6562
mp 55983 56150 6562
mp 13157 56143 56151
mp 13335 56152 6562
subst 56029 1 5 56153 6562
mp 56014 6562 56154
intro 56155
gen 56156
mp 55985 56002 56157
intro 56158
dne 56159
intro 56160
intro 56161
intro 56162
gen 56163
gen 56164
gen 56165
gen 56166
gen 56167
gen 56168
gen 56169
mp 1574 55968 56170
intro 56171
s 27210
+ 56173 1
= 56174 1503
imp 56175 89
all 56176
imp 56177 89
+ 1508 27210
= 51 56179
imp 56180 89
all 56181
imp 56182 89
imp 56183 89
imp 56178 56184
imp 56185 89
imp 54535 56186
imp 1497 56187
all 56188
all 56189
imp 56190 54547
imp 56191 89
imp 56192 89
imp 54528 56193
imp 56194 89
imp 56195 89
all 56196
imp 56197 89
spec 1530 51 6562
s 6083
+ 56200 1
= 56201 54587
imp 56202 89
all 56203
imp 56204 89
+ 54592 6083
= 51 56206
imp 56207 89
all 56208
imp 56209 89
imp 56210 89
imp 56205 56211
imp 56212 89
imp 54585 56213
imp 1497 56214
all 56215
all 56216
imp 56217 54605
imp 56218 89
imp 56219 89
imp 54570 56220
imp 56221 89
spec 56196 51 6562
mp 56217 6562 54691
mp 54570 56224 54676
intro 56225
mp 56219 54677 56226
intro 56227
mp 56222 56223 56228
intro 56229
mp 56198 56199 56230
intro 56231
gen 56232
mp 1533 56172 56233
intro 56234
imp 409 1477
all 56236
all 56237
imp 54906 1477
spec 56237 208 6562
spec 56239 1 56240
mp 54902 56241 54934
gen 56242
intro 56243
all 56239
imp 56237 56245
all 56246
imp 2165 1477
all 56248
ind 56237
mp 56249 56250 54955
spec 1289 1 6562
spec 9420 1 9421
mp 259 56253 47200
subst 1163 51 1 6562 9449
mp 1163 6562 56255
intro 56256
mp 9418 56254 56257
mp 1242 56252 56258
mp 1250 56259 6562
imp 1249 1442
imp 56261 89
imp 56262 89
all 56263
imp 56264 89
imp 453 1477
spec 56266 1 6562
mp 409 56267 6562
mp 1242 44622 6562
mp 9417 56269 9499
intro 56270
mp 1221 56268 56271
imp 527 89
imp 1249 56273
imp 56274 89
imp 56275 89
all 56276
imp 56277 89
spec 56276 1 6562
= 70 127
imp 56280 89
all 56281
imp 56282 89
imp 845 868
imp 56283 56284
spec 1099 1 6562
spec 1098 5 56286
spec 56285 17 56287
mp 298 56288 6562
mp 56283 56289 6562
mp 446 7494 56290
intro 56291
mp 56262 56279 56292
intro 56293
intro 56294
mp 298 56295 7491
intro 56296
mp 1249 56297 7499
intro 56298
mp 1473 56299 6562
mp 56278 6562 56300
intro 56301
gen 56302
mp 1475 56272 56303
intro 56304
dne 56305
intro 56306
mp 409 6562 6562
intro 56308
intro 56309
mp 1280 6562 56310
intro 56311
dne 56312
mp 409 56307 56313
intro 56314
mp 1280 6562 14768
intro 56316
dne 56317
mp 1242 56315 56318
intro 56319
mp 1281 6562 6562
intro 56321
intro 56322
mp 1283 6562 56323
intro 56324
dne 56325
mp 1281 56320 56326
intro 56327
mp 1283 6562 7488
intro 56329
dne 56330
mp 298 56328 56331
intro 56332
mp 1284 56333 6562
mp 56265 6562 56334
intro 56335
gen 56336
mp 1286 56260 56337
intro 56338
dne 56339
mp 1476 6562 56340
intro 56341
imp 92 89
imp 1249 56343
imp 56344 89
spec 1474 1 6562
spec 92 1 6562
mp 92 7494 56347
intro 56348
mp 56345 56346 56349
intro 56350
mp 1476 6562 56351
intro 56352
mp 1250 56342 56353
intro 56354
dne 56355
mp 1476 6562 56356
intro 56357
* 1215 1
= 56359 5
imp 56360 89
all 56361
imp 56362 89
imp 56363 89
imp 1471 56364
imp 56365 89
spec 1474 1215 6562
mp 1471 6562 6562
spec 102 1215 6562
subst 56363 0 1 44680 56369
mp 56363 56368 56370
intro 56371
mp 56366 56367 56372
intro 56373
mp 1476 6562 56374
intro 56375
mp 207 56358 56376
intro 56377
dne 56378
intro 56379
intro 56380
imp 969 1477
spec 56382 1 6562
mp 453 56383 55664
intro 56384
gen 56385
mp 56237 56381 56386
intro 56387
gen 56388
intro 56389
gen 56390
mp 56247 56251 56391
mp 56238 56244 56392
mp 1478 56235 56393
intro 56394
= 8 51
imp 56396 89
all 56397
imp 56398 89
imp 1464 89
imp 56399 56400
imp 1242 56401
all 56402
s 1215
+ 56404 1
* 1215 1215
= 56405 56406
imp 56407 89
all 56408
imp 56409 89
= 56405 1311
imp 56411 89
all 56412
imp 56413 89
imp 219 56400
imp 1242 56415
all 56416
imp 56417 1471
imp 56414 56418
imp 1460 56419
spec 1455 1215 6562
spec 56420 51 56421
= 54612 1215
spec 1458 0 6562
refl 1215
law 56425
subst 1465 1215 54616 54632 56426
subst 54615 54616 1215 56427 54646
mp 56423 56424 56428
intro 56429
mp 1460 56422 56430
+ 56404 51
= 56432 56406
spec 56408 51 6562
= 56432 1
+ 51 54616
+ 51 56436
= 1 56406
= 56406 1
* 54616 54616
= 56440 1
+ 54616 54616
+ 54616 1
+ 51 246
= 56443 56444
spec 49947 51 49948
spec 56445 54616 56446
* 51 54616
+ 56448 56448
= 56449 1
+ 54616 56448
= 56451 56443
= 56448 1
+ 1297 1297
= 56454 1
+ 51 1297
= 56456 246
refl 56456
law 56458
subst 56457 1297 51 33282 56459
+ 1 1297
= 56454 56461
refl 56454
law 56463
subst 56462 1297 51 33282 56464
subst 56455 56456 54616 56460 56465
* 51 246
+ 1297 55
= 56467 56468
spec 51370 51 51371
spec 56469 51 56470
subst 56453 56454 54616 56466 56471
refl 56451
law 56473
subst 56452 56448 54616 56472 56474
+ 1 56448
= 56449 56476
refl 56449
law 56478
subst 56477 56448 54616 56472 56479
subst 56450 56451 56442 56475 56480
* 54616 1
+ 55 55
= 56482 56483
spec 44154 51 44155
spec 56484 54616 56485
subst 56441 56449 56442 56481 56486
subst 56441 56442 56437 56447 56487
* 54616 1215
= 56489 56482
refl 56489
law 56491
subst 56490 1215 54616 54632 56492
* 1 1215
= 56406 56494
refl 56406
law 56496
subst 56495 1215 54616 54632 56497
subst 56439 56489 56440 56493 56498
subst 56439 56440 56437 56488 56499
subst 56438 56406 56437 56500 56497
+ 56436 51
= 56502 1
+ 54616 51
+ 51 56504
= 56505 246
spec 56445 51 56446
refl 56505
law 56508
subst 56506 56504 56436 56507 56509
+ 56436 1
+ 51 56443
= 56511 56512
spec 49947 54616 49948
spec 56513 51 56514
subst 56503 56505 56437 56510 56515
= 56432 42392
= 56404 1
s 54616
= 1 56504
= 56504 1
s 54639
= 56522 208
refl 56522
law 56524
subst 56523 54639 54616 54641 56525
addS 54616 0
law 56527
subst 56521 56522 56519 56526 56528
refl 56504
law 56530
subst 56520 56504 56519 56529 56531
= 56404 208
refl 56404
law 56534
subst 56533 1215 54616 54632 56535
subst 56518 56519 56504 56532 56536
subst 56518 56504 56436 56507 56537
refl 56432
law 56539
subst 56517 56404 56436 56538 56540
subst 56435 56502 56437 56516 56541
subst 56435 56437 56406 56501 56542
mp 56433 56434 56543
intro 56544
mp 56410 56431 56545
spec 6803 1 6804
spec 6802 51 56547
mp 1242 56548 6562
mp 56399 56549 6562
mp 6793 6794 56550
intro 56551
intro 56552
intro 56553
gen 56554
mp 56403 56546 56555
mp 1471 56395 56556
intro 56557
= 1317 142
imp 56559 89
all 56560
imp 56561 89
= 592 1311
imp 56563 89
all 56564
imp 56565 89
imp 56566 89
imp 56562 56567
imp 56568 89
imp 56569 123
all 56570
imp 56571 1442
imp 1242 56572
all 56573
imp 56574 89
imp 1370 56575
imp 56576 89
imp 1451 56577
imp 56577 1451
imp 56579 89
imp 56578 56580
spec 1440 5 6562
mp 56579 6562 6562
intro 56583
intro 56584
mp 56581 56582 56585
intro 56586
dne 56587
mp 1370 6562 6562
imp 294 56273
imp 1242 56590
spec 56591 1 6562
mp 1242 56592 6562
imp 13206 89
imp 56594 294
spec 1307 5 6562
spec 56595 1 56596
imp 56569 89
all 56598
spec 1358 17 6562
spec 196 127 6562
* 313 313
+ 56602 1
= 56603 142
imp 56604 89
all 56605
imp 56606 89
= 592 56602
imp 56608 89
all 56609
imp 56610 89
* 591 591
= 1772 56612
imp 56613 89
all 56614
imp 56615 89
+ 56612 1
= 56617 5
imp 56618 89
all 56619
imp 56620 89
imp 56621 9279
imp 56616 56622
* 183 183
spec 9288 56624 9291
spec 56623 127 56625
mp 56611 56626 6562
= 56603 369
imp 56628 89
all 56629
imp 56630 89
= 56617 1406
imp 56632 89
all 56633
imp 56634 89
= 1407 5
imp 56636 89
all 56637
imp 56638 89
imp 56639 56621
imp 56635 56640
* 593 593
+ 56642 1
= 56643 17
imp 56644 89
all 56645
imp 56646 89
= 56643 5
imp 56648 89
all 56649
imp 56650 89
imp 123 56651
imp 56647 56652
all 56653
* 1 1
spec 140 56624 6562
spec 56654 56655 56656
spec 56641 127 56657
= 56617 69
imp 56659 89
all 56660
imp 56661 89
imp 13212 56662
imp 6468 56663
+ 13016 1
= 56665 163
imp 56666 89
all 56667
imp 56668 89
imp 123 56669
imp 7521 56670
all 56671
+ 50140 1
= 56673 163
imp 56674 89
all 56675
imp 56676 89
imp 123 56677
imp 48150 56678
all 56679
all 56680
spec 172 183 6562
spec 56681 1 56682
spec 56672 183 56683
spec 56664 1 56684
imp 136 13212
imp 1379 56686
imp 123 9279
imp 6419 56688
all 56689
spec 140 183 6562
spec 56690 5 56691
spec 56687 1 56692
mp 2640 56693 6562
= 1317 394
imp 56695 89
all 56696
imp 56697 89
= 1772 1311
imp 56699 89
all 56700
imp 56701 89
imp 56702 89
imp 56698 56703
imp 56704 89
imp 56705 136
spec 56706 1 6562
mp 56569 56707 6562
mp 123 56694 56708
mp 13206 56685 56709
mp 13206 56710 56709
mp 56631 56658 56711
mp 56562 6562 6562
intro 56713
intro 56714
mp 56568 6562 56715
intro 56716
dne 56717
mp 56562 56712 56718
mp 56607 56627 56719
mp 34041 56601 56720
mp 89 6562 56721
intro 56722
gen 56723
mp 56599 56600 56724
intro 56725
dne 56726
intro 56727
mp 1305 56597 56728
mp 219 56593 56729
mp 446 56730 6562
intro 56731
intro 56732
intro 56733
gen 56734
mp 56574 56589 56735
intro 56736
mp 56577 56588 56737
intro 56738
intro 56739
intro 56740
gen 56741
gen 56742
mp 1456 56558 56743
intro 56744
mp 1242 6562 14771
imp 1422 89
all 56747
spec 1358 5 6562
imp 13206 1250
imp 1220 56750
imp 845 56751
spec 1374 5 6562
spec 56752 17 56753
mp 56283 56754 6562
mp 1370 56755 6562
= 695 183
imp 56757 89
all 56758
imp 56759 89
imp 201 13206
imp 56760 56761
spec 13215 208 13216
spec 56762 17 56763
imp 136 54198
spec 190 5 6562
spec 56765 1 56766
imp 56569 136
spec 56768 1 6562
mp 1422 56769 6562
mp 123 56767 56770
mp 188 56764 56771
imp 56569 969
spec 1404 17 6562
mp 1220 6562 6562
intro 56775
intro 56776
mp 1226 6562 56777
intro 56778
dne 56779
mp 1220 56774 56780
spec 56773 1 56781
mp 1422 56782 6562
mp 453 56772 56783
mp 1557 56756 56784
mp 1227 56785 6562
mp 89 6562 56786
intro 56787
gen 56788
mp 56748 56749 56789
intro 56790
dne 56791
intro 56792
intro 56793
intro 56794
gen 56795
mp 1432 56746 56796
intro 56797
intro 56798
mp 1436 6562 56799
mp 1242 56252 6562
mp 1250 56801 6562
imp 56705 123
all 56803
imp 56804 56273
imp 1242 56805
spec 56806 1 6562
spec 1273 1 6562
spec 1272 17 56808
spec 444 5 6562
subst 9502 59 64 43051 9689
subst 41738 59 17 6562 56811
mp 54974 56810 56812
intro 56813
mp 446 56809 56814
spec 7887 17 7888
spec 7305 17 7310
mp 7303 56817 9246
mp 1220 56818 6562
mp 523 56816 56819
mp 9423 56820 9435
intro 56821
mp 1110 56815 56822
mp 206 56823 47197
intro 56824
mp 6783 47196 56825
mp 259 56253 56826
imp 13206 1018
spec 204 5 6562
spec 56828 17 56829
mp 1557 56830 6562
subst 9502 59 5 9501 9689
subst 1017 59 17 6562 56832
mp 1055 56831 56833
intro 56834
mp 1163 56835 56255
intro 56836
mp 9418 56827 56837
mp 1242 56807 56838
= 1407 142
imp 56840 89
all 56841
imp 56842 89
* 127 127
+ 56844 1
= 56845 394
imp 56846 89
all 56847
imp 56848 89
imp 56849 56706
= 1407 542
imp 56851 89
all 56852
imp 56853 89
= 1317 542
imp 56855 89
all 56856
imp 56857 89
= 3088 1311
imp 56859 89
all 56860
imp 56861 89
imp 56862 89
imp 56858 56863
imp 56864 89
imp 56865 123
imp 56854 56866
all 56867
spec 1426 127 6562
spec 56868 5 56869
spec 56850 1 56870
all 972
imp 56872 89
= 1407 378
imp 56874 89
all 56875
imp 56876 89
= 56845 1001
imp 56878 89
all 56879
imp 56880 89
+ 1001 1
= 56882 5
imp 56883 89
all 56884
imp 56885 89
= 56845 5
imp 56887 89
all 56888
imp 56889 89
imp 56886 56890
imp 56881 56891
* 142 142
+ 56893 1
= 56894 17
imp 56895 89
all 56896
imp 56897 89
= 56894 5
imp 56899 89
all 56900
imp 56901 89
imp 123 56902
imp 56898 56903
all 56904
spec 140 369 6562
spec 56905 69 56906
spec 56892 127 56907
= 56845 905
imp 56909 89
all 56910
imp 56911 89
imp 136 56912
imp 2675 56913
= 162 872
imp 56915 89
all 56916
imp 56917 89
imp 123 56918
imp 2375 56919
all 56920
= 55149 163
imp 56922 89
all 56923
imp 56924 89
imp 123 56925
imp 42563 56926
all 56927
all 56928
spec 172 5 6562
spec 56929 17 56930
spec 56921 5 56931
spec 56914 5 56932
imp 132 89
imp 665 89
imp 56935 393
spec 221 17 6562
spec 56936 5 56937
mp 56934 56938 6562
mp 405 56933 56939
mp 42342 56940 42511
mp 56877 56908 56941
= 69 127
= 378 1
imp 56944 56886
spec 125 69 6562
spec 56945 127 56946
mp 56943 56947 6562
mp 56873 56942 56948
mp 56843 56871 56949
mp 56569 56950 6562
intro 56951
gen 56952
mp 56571 56839 56953
mp 446 56954 56814
mp 89 6562 56955
intro 56956
all 56768
spec 56806 5 6562
mp 1370 56959 6562
= 56845 142
imp 56961 89
all 56962
imp 56963 89
= 56894 394
imp 56965 89
all 56966
imp 56967 89
imp 56705 665
imp 56968 56969
spec 56868 17 56869
spec 56970 1 56971
= 56845 378
imp 56973 89
all 56974
imp 56975 89
= 56894 1001
imp 56977 89
all 56978
imp 56979 89
imp 56886 56902
imp 56980 56981
* 394 394
+ 56983 1
= 56984 17
imp 56985 89
all 56986
imp 56987 89
= 56984 5
imp 56989 89
all 56990
imp 56991 89
imp 123 56992
imp 56988 56993
all 56994
spec 140 1406 6562
spec 56995 69 56996
spec 56982 127 56997
= 56894 905
imp 56999 89
all 57000
imp 57001 89
imp 665 57002
imp 9379 57003
= 55149 872
imp 57005 89
all 57006
imp 57007 89
imp 123 57008
imp 48099 57009
all 57010
= 2039 127
imp 57012 89
all 57013
imp 57014 89
+ 34233 1
= 57016 163
imp 57017 89
all 57018
imp 57019 89
imp 123 57020
imp 57015 57021
all 57022
all 57023
spec 172 17 6562
spec 57024 17 57025
spec 57011 17 57026
spec 57004 5 57027
spec 107 17 6562
mp 48019 57028 57029
mp 132 57030 6562
mp 56976 56998 57031
mp 56873 57032 56948
mp 56964 56972 57033
mp 56569 57034 6562
intro 57035
gen 57036
mp 56958 56960 57037
mp 56283 57038 6562
mp 89 6562 57039
intro 57040
mp 215 56957 57041
intro 57042
dne 57043
mp 89 6562 57044
intro 57045
gen 57046
mp 297 6562 57047
intro 57048
dne 57049
intro 57050
mp 409 57051 56313
intro 57052
mp 1242 57053 56318
intro 57054
mp 1281 57055 56326
intro 57056
mp 298 57057 56331
intro 57058
mp 1284 57059 6562
mp 89 6562 57060
intro 57061
gen 57062
mp 1286 56802 57063
intro 57064
dne 57065
intro 57066
dne 57067
intro 57068
mp 1432 6562 6562
intro 57070
intro 57071
mp 1434 6562 57072
intro 57073
dne 57074
mp 1432 57069 57075
intro 57076
mp 1434 6562 14768
intro 57078
dne 57079
mp 1242 57077 57080
intro 57081
mp 1435 57082 6562
intro 57083
mp 1437 56800 57084
intro 57085
gen 57086
mp 1441 56745 57087
intro 57088
spec 1307 1 6562
spec 1306 5 57090
spec 196 17 6562
+ 1311 1
= 57093 127
imp 57094 89
all 57095
imp 57096 89
= 592 56624
imp 57098 89
all 57099
imp 57100 89
+ 56624 1
= 57102 5
imp 57103 89
all 57104
imp 57105 89
imp 57106 13212
imp 57101 57107
* 208 208
spec 56690 57109 56691
spec 57108 17 57110
mp 1419 6562 6562
intro 57112
intro 57113
mp 1421 6562 57114
intro 57115
dne 57116
mp 1419 57111 57117
= 57093 1406
imp 57119 89
all 57120
imp 57121 89
= 57102 56844
imp 57123 89
all 57124
imp 57125 89
imp 56890 57106
imp 57126 57127
= 56603 17
imp 57129 89
all 57130
imp 57131 89
= 56603 5
imp 57133 89
all 57134
imp 57135 89
imp 123 57136
imp 57132 57137
all 57138
spec 140 57109 6562
spec 57139 369 57140
spec 57128 17 57141
= 57102 163
imp 57143 89
all 57144
imp 57145 89
imp 201 57146
imp 1557 57147
+ 53754 1
= 57149 905
imp 57150 89
all 57151
imp 57152 89
imp 123 57153
imp 2816 57154
all 57155
+ 44504 1
= 57157 163
imp 57158 89
all 57159
imp 57160 89
imp 123 57161
imp 1379 57162
all 57163
all 57164
spec 172 208 6562
spec 57165 5 57166
spec 57156 208 57167
spec 57148 5 57168
mp 409 57169 6562
mp 409 57170 6562
mp 57122 57142 57171
mp 1411 57172 6562
mp 57097 57118 57173
mp 48014 57092 57174
intro 57175
mp 1279 57091 57176
intro 57177
intro 57178
gen 57179
gen 57180
gen 57181
mp 1427 57089 57182
intro 57183
imp 1422 453
imp 1220 57185
spec 1401 5 6562
spec 57186 1 57187
mp 1370 57188 6562
mp 1336 57189 6562
intro 57190
gen 57191
intro 57192
gen 57193
mp 1405 57184 57194
intro 57195
imp 302 453
spec 589 5 6562
spec 57197 1 57198
= 1407 17
imp 57200 89
all 57201
imp 57202 89
= 184 1406
imp 57204 89
all 57205
imp 57206 89
= 695 56844
imp 57208 89
all 57209
imp 57210 89
imp 56890 13206
imp 57211 57212
spec 13215 369 13216
spec 57213 5 57214
spec 1397 5 6562
mp 1370 57216 6562
mp 57207 57215 57217
= 1407 369
imp 57219 89
all 57220
imp 57221 89
= 56845 1406
imp 57223 89
all 57224
imp 57225 89
imp 56639 56890
imp 57226 57227
spec 56905 56655 56906
spec 57228 5 57229
= 56845 69
imp 57231 89
all 57232
imp 57233 89
imp 136 57234
imp 132 57235
spec 56929 1 56930
spec 170 5 57237
spec 57236 1 57238
mp 123 57239 6562
mp 123 57240 6562
mp 57222 57230 57241
mp 1329 6562 6562
intro 57243
intro 57244
mp 1335 6562 57245
intro 57246
dne 57247
mp 1329 57242 57248
mp 57203 57218 57249
mp 48382 54678 57250
intro 57251
mp 215 57199 57252
intro 57253
intro 57254
gen 57255
gen 57256
mp 1402 57196 57257
intro 57258
= 55101 369
imp 57260 89
all 57261
imp 57262 89
spec 55119 56655 55121
mp 55109 57264 55135
= 9393 1406
imp 57266 89
all 57267
imp 57268 89
imp 56639 55117
imp 57269 57270
spec 55167 56655 55168
spec 57271 56655 57272
= 9393 69
imp 57274 89
all 57275
imp 57276 89
imp 123 57277
imp 255 57278
imp 1370 57279
spec 9410 1 9411
spec 9409 1 57281
spec 57280 1 57282
mp 1242 57283 6562
mp 1242 14765 6562
mp 259 57284 57285
mp 107 57286 42473
mp 57263 57273 57287
= 56655 56655
= 369 1
imp 57290 56639
spec 125 56655 6562
spec 57291 56655 57292
refl 56655
law 57294
mp 57289 57293 57295
mp 1321 57288 57296
mp 57263 57265 57297
intro 57298
gen 57299
mp 1398 57259 57300
intro 57301
= 1381 44504
imp 57303 89
all 57304
imp 57305 89
s 5862
+ 57307 1
= 57308 53618
imp 57309 89
all 57310
imp 57311 89
+ 53618 1
= 57313 5
imp 57314 89
all 57315
imp 57316 89
= 57308 5
imp 57318 89
all 57319
imp 57320 89
imp 57317 57321
imp 57312 57322
s 13621
+ 57324 1
= 57325 17
imp 57326 89
all 57327
imp 57328 89
= 57325 5
imp 57330 89
all 57331
imp 57332 89
imp 123 57333
imp 57329 57334
all 57335
s 163
spec 140 57337 6562
spec 57336 6514 57338
spec 57323 70 57339
+ 161 51
+ 57341 1
= 57342 44504
imp 57343 89
all 57344
imp 57345 89
= 1381 57341
imp 57347 89
all 57348
imp 57349 89
+ 5862 51
= 57308 57351
imp 57352 89
all 57353
imp 57354 89
+ 57351 1
= 57356 5
imp 57357 89
all 57358
imp 57359 89
imp 57360 57321
imp 57355 57361
+ 163 51
spec 57336 57363 57338
spec 57362 6514 57364
= 57337 57363
= 1380 1
imp 57367 57321
spec 125 57337 6562
spec 57368 57363 57369
+ 51 6083
= 1 57341
= 57341 1
+ 6083 51
spec 41749 51 41750
= 57341 42392
refl 57363
law 57377
subst 57376 163 6083 41763 57378
subst 57373 57374 57371 57375 57379
subst 57372 57363 57371 57380 57378
+ 1142 51
= 1 57382
= 57382 1
+ 6083 0
s 57385
s 14647
= 57387 208
add0 6083
law 57389
refl 57386
law 57391
subst 57388 57385 6083 57390 57392
addS 6083 0
law 57394
subst 57384 57386 56200 57393 57395
refl 57374
law 57397
subst 57383 57374 56200 57396 57398
= 1380 208
refl 57337
law 57401
subst 57400 163 6083 41763 57402
subst 57367 56200 57374 57399 57403
subst 57367 57374 57371 57375 57404
subst 57367 57371 57363 57381 57405
mp 57366 57370 57406
mp 57350 57365 57407
+ 161 17
+ 57409 1
= 57410 44504
imp 57411 89
all 57412
imp 57413 89
= 57342 57409
imp 57415 89
all 57416
imp 57417 89
+ 5862 127
= 57356 57419
imp 57420 89
all 57421
imp 57422 89
+ 57419 1
= 57424 5
imp 57425 89
all 57426
imp 57427 89
imp 57428 57360
imp 57423 57429
+ 13621 51
+ 57431 1
= 57432 17
imp 57433 89
all 57434
imp 57435 89
= 57432 5
imp 57437 89
all 57438
imp 57439 89
imp 123 57440
imp 57436 57441
all 57442
+ 163 5
spec 140 57363 6562
spec 57443 57444 57445
spec 57430 6514 57446
= 162 161
imp 57448 89
all 57449
imp 57450 89
= 5868 5862
imp 57452 89
all 57453
imp 57454 89
+ 5862 5
= 57356 57456
imp 57457 89
all 57458
imp 57459 89
imp 259 57460
imp 57455 57461
= 14666 13621
imp 57463 89
all 57464
imp 57465 89
+ 40531 1
+ 13621 5
= 57467 57468
imp 57469 89
all 57470
imp 57471 89
imp 123 57472
imp 57466 57473
all 57474
+ 3101 1
= 57476 127
imp 57477 89
all 57478
imp 57479 89
+ 40551 1
= 57481 150
imp 57482 89
all 57483
imp 57484 89
imp 123 57485
imp 57480 57486
all 57487
all 57488
spec 159 163 6562
spec 57489 163 57490
spec 57475 51 57491
spec 57462 5 57492
spec 107 163 6562
mp 57451 57493 57494
mp 255 57495 6562
mp 57418 57447 57496
= 57444 6514
= 57409 1
imp 57499 57428
spec 125 57444 6562
spec 57500 6514 57501
+ 5 6083
= 1 44504
= 44504 1
* 2958 5
* 44163 17
= 57507 1
+ 1479 163
+ 9391 161
= 57510 1
+ 5 163
+ 17 161
= 57513 25
refl 57512
law 57515
subst 57514 163 6083 41763 57516
= 57510 41782
refl 57509
law 57519
subst 57518 1479 5 36522 57520
subst 57511 57512 57503 57517 57521
* 44163 1
+ 55 907
= 57523 57524
spec 44154 127 44155
spec 57525 5 57526
subst 57508 57509 57503 57522 57527
= 44504 6336
refl 6514
law 57530
subst 57529 313 2958 9333 57531
subst 57505 57506 57503 57528 57532
subst 57504 6514 57503 57533 57531
+ 6083 5
spec 41749 5 41750
= 57409 42
refl 57444
law 57538
subst 57537 163 6083 41763 57539
subst 57499 57535 57503 57536 57540
subst 57499 57503 6514 57534 57541
mp 57498 57502 57542
mp 57414 57497 57543
mp 57346 57408 57544
mp 57306 57340 57545
= 57313 905
imp 57547 89
all 57548
imp 57549 89
imp 136 57550
imp 2370 57551
= 56673 872
imp 57553 89
all 57554
imp 57555 89
imp 123 57556
imp 6252 57557
all 57558
+ 49437 1
= 57560 163
imp 57561 89
all 57562
imp 57563 89
imp 123 57564
imp 33215 57565
all 57566
all 57567
spec 172 313 6562
spec 57568 17 57569
spec 57559 5 57570
spec 57552 1 57571
mp 1379 57572 6562
mp 123 57573 6562
mp 57161 57546 57574
intro 57575
intro 57576
intro 57577
gen 57578
gen 57579
gen 57580
gen 57581
mp 1392 57302 57582
intro 57583
imp 9447 89
imp 1018 1250
imp 57585 57586
imp 845 57587
spec 1365 5 6562
spec 57588 1 57589
mp 868 57590 6562
= 51 5
spec 44620 5 44621
mp 1370 57593 6562
subst 797 5 51 6562 9788
mp 57592 57594 57595
intro 57596
mp 1361 57591 57597
spec 56828 1 56829
mp 201 57599 6562
mp 202 57598 57600
intro 57601
intro 57602
intro 57603
gen 57604
gen 57605
mp 1375 57584 57606
intro 57607
mp 1246 6562 6562
intro 57609
intro 57610
mp 1248 6562 57611
intro 57612
dne 57613
spec 1245 5 57614
mp 868 57615 6562
mp 1361 57616 6562
mp 119 6562 57617
intro 57618
intro 57619
intro 57620
intro 57621
gen 57622
gen 57623
mp 1366 57608 57624
intro 57625
= 1317 183
imp 57627 89
all 57628
imp 57629 89
= 17253 1311
imp 57631 89
all 57632
imp 57633 89
imp 57634 89
imp 57630 57635
imp 57636 89
imp 57637 89
all 57638
imp 57639 89
imp 1358 57640
all 57641
= 1317 0
imp 57643 89
all 57644
imp 57645 89
= 246 1311
imp 57647 89
all 57648
imp 57649 89
imp 57650 89
imp 57646 57651
imp 57652 89
imp 57653 89
all 57654
imp 57655 89
ind 1358
spec 57654 0 6562
mp 1304 57658 6562
intro 57659
mp 57656 57657 57660
= 1317 591
imp 57662 89
all 57663
imp 57664 89
= 2878 1311
imp 57666 89
all 57667
imp 57668 89
imp 57669 89
imp 57665 57670
imp 57671 89
imp 57672 89
all 57673
imp 57674 89
imp 1422 57675
spec 1354 5 6562
spec 57676 1 57677
mp 1336 57678 6562
mp 1352 6562 57679
intro 57680
gen 57681
mp 1357 6562 57682
intro 57683
dne 57684
intro 57685
gen 57686
mp 57642 57661 57687
mp 1359 57626 57688
intro 57689
= 57093 183
imp 57691 89
all 57692
imp 57693 89
* 16749 16749
= 17253 57695
imp 57696 89
all 57697
imp 57698 89
imp 57699 89
imp 57694 57700
imp 57701 89
spec 1350 208 6562
* 1501 1501
= 7 57704
imp 57705 89
all 57706
imp 57707 89
imp 57708 89
imp 57106 57709
imp 57710 89
= 8 56624
imp 57712 89
all 57713
imp 57714 89
= 1311 1
imp 57715 57716
imp 57106 57717
spec 229 57109 6562
spec 57718 6 57719
imp 47590 89
imp 57721 47595
spec 1307 6 6562
spec 57722 57109 57723
mp 57635 57724 6562
mp 57694 57720 57725
mp 1333 6562 6562
intro 57727
intro 57728
mp 1335 6562 57729
intro 57730
dne 57731
mp 1333 57726 57732
spec 1324 208 6562
subst 57711 57109 6 57733 57734
mp 57702 57703 57735
intro 57736
mp 1352 6562 57737
intro 57738
spec 1350 1 6562
imp 136 56639
imp 1411 57741
= 56845 17
imp 57743 89
all 57744
imp 57745 89
imp 123 56890
imp 57746 57747
all 57748
spec 140 56655 6562
spec 57749 5 57750
spec 57742 6 57751
mp 1329 57752 57248
mp 42488 57753 42501
mp 57630 6562 57754
mp 57634 57755 6562
intro 57756
mp 57637 57740 57757
intro 57758
mp 1352 6562 57759
intro 57760
mp 57635 57739 57761
intro 57762
dne 57763
intro 57764
gen 57765
gen 57766
mp 1355 57690 57767
intro 57768
spec 107 56655 6562
mp 1321 6562 57770
spec 1315 1 6562
mp 1315 57771 57772
intro 57773
gen 57774
mp 1325 57769 57775
intro 57776
s 56655
+ 1 1
+ 57778 57779
= 57780 57109
spec 1313 57779 6562
+ 5 5
+ 1309 57783
= 57784 1
+ 1 56655
+ 1 57786
+ 51 57787
= 1 1311
* 246 246
* 42359 42359
= 57791 1
+ 246 57786
spec 49947 1 49948
spec 49946 57786 57794
* 1 246
+ 56467 57796
* 51 42359
* 5 42359
+ 57798 57799
= 57800 1
+ 246 57796
+ 42359 57799
= 57803 42360
= 57799 1
+ 52 56655
+ 33049 369
+ 1 369
= 57807 57808
refl 57806
law 57810
subst 57809 52 1 44245 57811
spec 44252 1 44253
subst 57805 57806 57786 57812 57813
refl 57802
law 57815
subst 57804 57796 57786 57814 57816
+ 1 57799
= 57800 57818
= 57798 1
+ 1297 1479
= 57821 1
+ 51 55
+ 51 1479
= 57824 246
refl 57823
law 57826
subst 57825 55 1 13479 57827
= 57821 36520
refl 56468
law 57830
subst 57829 1297 51 33282 57831
subst 57822 57823 246 57828 57832
spec 56469 1 56470
subst 57820 56468 246 57833 57834
refl 57797
law 57836
subst 57819 56467 246 57835 57837
subst 57801 57802 57793 57817 57838
spec 44154 1 44155
spec 44153 246 57840
subst 57792 57797 57793 57839 57841
subst 57792 57793 57788 57795 57842
* 246 208
* 42359 6
= 57845 44151
refl 57844
law 57847
subst 57846 208 246 42413 57848
* 1 6
= 1311 57850
refl 57109
law 57852
subst 57851 208 246 42413 57853
subst 57716 57844 57790 57849 57854
subst 57716 57790 57788 57843 57855
subst 57789 57109 57788 57856 57853
+ 51 56655
+ 57858 57779
+ 51 369
+ 57860 57783
= 57861 1
+ 56655 57779
+ 51 57863
+ 369 57783
+ 51 57865
= 57866 246
= 57865 1
+ 56655 1
+ 1 57869
+ 369 5
+ 5 57871
= 57872 8
= 1317 57808
spec 15 56655 6562
spec 57874 1 57875
refl 57870
law 57877
subst 57873 57869 57786 57876 57878
+ 369 8
+ 5 1317
= 57880 57881
+ 1406 8
+ 5 1407
= 57883 57884
all 57885
spec 34 56655 6562
spec 57886 1 57887
spec 57882 1 57888
subst 57868 57870 57787 57879 57889
refl 57864
law 57891
subst 57867 57863 57787 57890 57892
+ 57860 1
+ 51 1317
= 57894 57895
spec 49947 56655 49948
spec 57896 57779 57897
subst 57862 57864 57788 57893 57898
+ 1 57783
= 57784 57900
= 1309 1
+ 56655 51
spec 57874 51 57875
+ 369 51
= 1 57905
= 57905 1
+ 56655 0
s 57908
+ 369 0
s 57910
= 57911 208
add0 56655
law 57913
refl 57909
law 57915
subst 57912 57908 56655 57914 57916
addS 56655 0
law 57918
subst 57907 57909 57778 57917 57919
refl 57903
law 57921
subst 57906 57903 57778 57920 57922
subst 57902 57903 57858 57904 57923
refl 57780
law 57925
subst 57901 57778 57858 57924 57926
subst 57785 57859 57788 57899 57927
subst 57785 57788 57109 57857 57928
mp 57781 57782 57929
intro 57930
gen 57931
mp 1316 57777 57932
intro 57933
imp 219 89
spec 589 1 6562
spec 588 5 57936
mp 57935 57937 6562
mp 201 6562 57938
intro 57939
dne 57940
intro 57941
gen 57942
gen 57943
mp 1308 57934 57944
intro 57945
+ 1291 0
= 57947 0
spec 1294 0 6562
= 57947 1
= 57947 14650
mul0 0
law 57952
refl 57947
law 57954
subst 57951 1291 0 57953 57955
subst 57950 33581 0 33583 57956
mp 57948 57949 57957
intro 57958
mp 1296 6562 57959
= 54621 1297
spec 1299 0 6562
= 54621 1
subst 57963 51 1297 33283 48255
mp 57961 57962 57964
intro 57965
mp 1301 57960 57966
intro 57967
mp 1304 57946 57968
intro 57969
spec 1262 1 6562
mp 1242 57971 6562
mp 1250 57972 6562
imp 453 89
imp 1242 57974
imp 57975 89
imp 57976 89
imp 446 57977
imp 57978 89
imp 57979 89
all 57980
imp 57981 89
spec 57980 1 6562
spec 1272 5 56808
mp 298 57984 6562
spec 7887 5 7888
spec 7305 5 7310
mp 7303 57987 9246
mp 1370 57988 6562
mp 255 57986 57989
mp 6776 57990 44661
intro 57991
mp 1270 57985 57992
mp 206 57993 47197
intro 57994
mp 6783 47196 57995
mp 259 56253 57996
mp 9418 57997 56257
mp 1242 6562 57998
spec 225 1 6562
spec 224 5 58000
mp 1270 44656 57992
mp 219 58001 58002
mp 1251 58003 6562
mp 409 57999 58004
intro 58005
mp 1281 7486 58006
intro 58007
mp 1284 57983 58008
intro 58009
intro 58010
mp 1251 6562 6562
intro 58012
intro 58013
mp 1253 6562 58014
intro 58015
dne 58016
mp 1251 58011 58017
intro 58018
mp 1221 6562 6562
intro 58020
intro 58021
mp 1253 6562 58022
intro 58023
dne 58024
mp 1221 58019 58025
intro 58026
mp 1254 6562 6562
intro 58028
intro 58029
mp 1256 6562 58030
intro 58031
dne 58032
mp 1254 58027 58033
intro 58034
mp 1256 6562 7488
intro 58036
dne 58037
mp 298 58035 58038
intro 58039
mp 1257 58040 6562
mp 57982 6562 58041
intro 58042
gen 58043
mp 1259 57973 58044
intro 58045
dne 58046
intro 58047
intro 58048
gen 58049
mp 1290 57970 58050
intro 58051
+ 163 1
= 58053 17
imp 58054 89
all 58055
imp 58056 89
= 128 163
imp 58058 89
all 58059
imp 58060 89
= 143 161
imp 58062 89
all 58063
imp 58064 89
= 162 5
imp 58066 89
all 58067
imp 58068 89
imp 58069 665
imp 58065 58070
imp 123 9383
imp 3627 58072
all 58073
spec 140 17 6562
spec 58074 70 58075
spec 58071 5 58076
= 143 905
imp 58078 89
all 58079
imp 58080 89
imp 259 58081
spec 289 17 6562
spec 58082 1 58083
mp 259 58084 47200
mp 58061 58077 58085
= 163 1
imp 58087 58069
spec 125 70 6562
spec 58088 5 58089
mp 865 58090 6562
mp 58057 58086 58091
intro 58092
mul0 17
law 58094
= 163 268
refl 70
law 58097
subst 58096 1 0 6562 58098
subst 58087 45927 0 58095 58099
= 1 163
subst 58101 70 5 6562 58098
subst 1017 70 0 58100 58102
mp 796 6562 58103
intro 58104
mp 207 58093 58105
mp 132 6562 58106
intro 58107
gen 58108
mp 867 6562 58109
intro 58110
dne 58111
intro 58112
intro 58113
gen 58114
gen 58115
mp 1278 58052 58116
intro 58117
mp 206 6562 44685
intro 58119
intro 58120
intro 58121
gen 58122
gen 58123
mp 1274 58118 58124
intro 58125
= 1 25061
refl 48
law 58128
subst 58127 48 5 6562 58129
subst 1017 48 0 25406 58130
mp 796 6562 58131
intro 58132
gen 58133
mp 1266 6562 58134
intro 58135
dne 58136
intro 58137
gen 58138
mp 1269 58126 58139
intro 58140
imp 797 89
imp 58142 89
imp 1221 58143
imp 58144 89
imp 58145 89
imp 446 58146
imp 58147 89
imp 58148 89
all 58149
imp 58150 89
spec 58149 1 6562
mp 1251 58020 6562
intro 58153
mp 1254 7486 58154
intro 58155
mp 1257 58152 58156
intro 58157
mp 58151 6562 58158
intro 58159
dne 58160
intro 58161
intro 58162
gen 58163
mp 1246 14766 58164
intro 58165
mp 1249 6562 58166
intro 58167
dne 58168
intro 58169
intro 58170
gen 58171
mp 1263 58141 58172
intro 58173
imp 276 845
imp 845 276
imp 58176 89
imp 58175 58177
imp 527 1187
all 58179
imp 398 1163
imp 298 58181
all 58182
= 59 161
imp 58184 89
all 58185
imp 58186 89
imp 58187 298
imp 298 58187
imp 58189 89
imp 58188 58190
imp 58191 89
imp 58183 58192
all 58193
spec 1213 5 6562
spec 58194 1 58195
spec 1211 17 58196
mp 6376 6562 6562
intro 58198
intro 58199
mp 6378 6562 58200
intro 58201
dne 58202
spec 6375 1 58203
mp 527 58204 6562
mp 1221 58205 6562
subst 527 1 127 58206 6562
mp 932 6562 58207
intro 58208
dne 58209
intro 58210
intro 58211
gen 58212
mp 58180 58197 58213
mp 58175 6562 6562
intro 58215
intro 58216
mp 58178 58214 58217
intro 58218
dne 58219
mp 276 58220 6562
intro 58221
intro 58222
mp 1230 6562 58223
= 907 69
imp 58225 89
all 58226
imp 58227 89
imp 43433 58228
all 44266
spec 279 17 6562
spec 58230 1 58231
spec 58229 5 58232
mp 1228 6562 6562
mp 845 58233 58234
subst 1718 64 59 56811 58235
mp 276 6562 58236
intro 58237
= 907 163
imp 58239 89
all 58240
imp 58241 89
imp 932 58242
spec 58230 5 58231
spec 58243 1 58244
mp 272 58245 6562
mp 276 6562 58246
intro 58247
mp 1228 58238 58248
intro 58249
dne 58250
intro 58251
mp 1231 58224 58252
intro 58253
intro 58254
gen 58255
gen 58256
gen 58257
mp 1238 58174 58258
intro 58259
imp 1151 298
imp 298 1151
imp 58262 89
imp 58261 58263
= 59 9337
imp 58265 89
all 58266
imp 58267 89
imp 58268 446
imp 446 58268
imp 58270 89
imp 58269 58271
imp 58272 89
imp 58183 58273
imp 58187 527
imp 527 58187
imp 58276 89
imp 58275 58277
imp 58278 89
imp 1189 58279
all 58280
spec 1201 5 6562
spec 58281 17 58282
spec 58274 1 58283
mp 1205 58284 6562
mp 58261 6562 6562
intro 58286
intro 58287
mp 58264 58285 58288
intro 58289
dne 58290
subst 868 69 9819 41757 6562
mp 1151 58291 58292
intro 58293
mp 1206 6562 58294
= 1 378
refl 69
law 58297
subst 58296 69 9819 41757 58298
= 70 163
imp 58300 89
all 58301
imp 58302 89
imp 56283 58303
spec 279 1 6562
spec 278 5 58305
spec 58304 17 58306
mp 298 58307 6562
subst 868 9819 69 58299 58308
intro 58309
mp 1207 58295 58310
intro 58311
intro 58312
gen 58313
gen 58314
gen 58315
mp 1214 58260 58316
intro 58317
spec 53 17 6562
= 59 163
imp 58320 89
all 58321
imp 58322 89
imp 446 1174
imp 298 58324
all 58325
imp 58326 89
imp 1170 58327
imp 58328 89
imp 58329 89
imp 97 58330
imp 58331 89
= 55 127
imp 58333 89
all 58334
imp 58335 89
imp 527 1174
imp 446 58337
all 58338
imp 58339 89
imp 58336 58340
imp 58341 89
imp 58342 89
imp 1170 58343
imp 58344 89
= 59 1001
imp 58346 89
all 58347
imp 58348 89
= 59 8075
imp 58350 89
all 58351
imp 58352 89
imp 58349 58353
imp 58187 58354
imp 58345 58355
= 55 142
imp 58357 89
all 58358
imp 58359 89
imp 398 1174
imp 527 58361
all 58362
imp 58363 89
imp 58360 58364
imp 58365 89
imp 58366 89
imp 58336 58367
imp 58368 89
= 59 33050
imp 58370 89
all 58371
imp 58372 89
imp 1146 58373
imp 1151 58374
imp 58369 58375
all 58376
imp 1127 527
imp 398 58378
all 58379
imp 58380 89
imp 1119 58381
imp 58382 89
imp 58383 89
imp 1123 58384
imp 58385 89
imp 1141 1151
imp 1146 58387
imp 58386 58388
all 58389
all 58390
spec 1158 1 6562
spec 1157 5 58392
spec 58391 51 58393
spec 58377 17 58394
spec 58356 1 58395
spec 1185 1 6562
spec 1184 5 58397
mp 1189 58398 6562
mp 58332 58396 58399
= 6336 70
spec 58321 17 6562
subst 58101 70 6336 44128 58098
mp 58401 58402 58403
intro 58404
mp 58323 58400 58405
mp 1193 58406 6562
subst 868 33050 17 58319 58407
intro 58408
mp 1194 6562 58409
= 70 142
imp 58411 89
all 58412
imp 58413 89
= 70 905
imp 58415 89
all 58416
imp 58417 89
imp 58414 58418
spec 278 17 58305
spec 58419 5 58420
mp 446 58421 6562
intro 58422
mp 1195 58410 58423
intro 58424
intro 58425
gen 58426
gen 58427
gen 58428
mp 1202 58318 58429
intro 58430
spec 97 5 6562
mp 1170 6562 58432
mp 97 6562 44637
spec 1161 1 6562
spec 1160 51 58435
spec 58179 1 6562
mp 446 58437 6562
mp 298 58438 6562
mp 1163 58436 58439
intro 58440
intro 58441
gen 58442
mp 1177 58434 58443
intro 58444
mp 1180 58433 58445
intro 58446
intro 58447
gen 58448
gen 58449
mp 1186 58431 58450
intro 58451
spec 92 5 6562
subst 845 5 1 6562 58453
intro 58454
gen 58455
gen 58456
mp 1162 58452 58457
intro 58458
= 59 6134
imp 58460 89
all 58461
imp 58462 89
= 59 1614
imp 58464 89
all 58465
imp 58466 89
= 59 11974
imp 58468 89
all 58469
imp 58470 89
= 59 11658
imp 58472 89
all 58473
imp 58474 89
imp 58475 298
imp 58471 58476
all 58477
imp 58478 89
imp 58467 58479
imp 58480 89
imp 58481 89
imp 58463 58482
imp 58483 89
imp 58484 89
all 58485
= 59 11976
imp 58487 89
all 58488
imp 58489 89
imp 58490 816
all 58491
imp 58492 89
imp 298 58493
imp 58494 89
imp 58495 89
imp 58471 58496
imp 58497 89
imp 58498 89
all 58499
imp 58500 89
spec 1094 27210 6562
spec 58501 6083 58502
= 70 9337
imp 58504 89
all 58505
imp 58506 89
= 268 1614
imp 58508 89
all 58509
imp 58510 89
= 268 6134
imp 58512 89
all 58513
imp 58514 89
mp 58481 6562 6562
intro 58516
intro 58517
mp 58483 6562 58518
intro 58519
dne 58520
mp 58478 6562 6562
intro 58522
intro 58523
mp 58480 58521 58524
intro 58525
dne 58526
spec 58477 17 58527
= 1137 1137
spec 58513 394 6562
refl 1137
law 58531
mp 58529 58530 58532
intro 58533
mp 58515 58528 58534
= 1142 1142
spec 58509 142 6562
mp 58536 58537 10394
intro 58538
mp 58511 58535 58539
= 268 9347
imp 58541 89
all 58542
imp 58543 89
= 70 9347
imp 58545 89
all 58546
imp 58547 89
imp 845 1718
imp 932 58549
all 43435
spec 1099 17 6562
spec 58551 5 58552
spec 58550 9337 58553
= 268 11658
imp 58555 89
all 58556
imp 58557 89
= 268 11974
imp 58559 89
all 58560
imp 58561 89
= 59 11660
imp 58563 89
all 58564
imp 58565 89
imp 58566 446
imp 58490 58567
= 70 11658
imp 58569 89
all 58570
imp 58571 89
all 58568
imp 58573 89
imp 58572 58574
= 70 11974
imp 58576 89
all 58577
imp 58578 89
imp 58575 89
imp 58580 89
imp 58579 58581
mp 58580 6562 6562
intro 58583
intro 58584
mp 58582 6562 58585
intro 58586
dne 58587
mp 58573 6562 6562
intro 58589
intro 58590
mp 58575 58588 58591
intro 58592
dne 58593
spec 58568 17 58594
mp 58562 58595 6562
mp 58558 58596 6562
mp 272 58554 58597
= 59 50737
imp 58599 89
all 58600
imp 58601 89
* 17451 1
= 58603 872
imp 58604 89
all 58605
imp 58606 89
imp 868 58607
= 45010 3454
imp 58609 89
all 58610
imp 58611 89
imp 868 58612
all 58613
spec 1108 127 6562
spec 58614 1 58615
spec 58608 142 58616
imp 4262 1127
imp 3727 58618
all 58619
imp 58620 89
imp 7329 58621
= 874 549
imp 58623 89
all 58624
imp 58625 89
imp 58622 89
imp 58627 89
imp 58626 58628
mp 58627 6562 6562
intro 58630
intro 58631
mp 58629 6562 58632
intro 58633
dne 58634
mp 58620 6562 6562
intro 58636
intro 58637
mp 58622 58635 58638
intro 58639
dne 58640
spec 58619 1 58641
* 905 1
= 58643 11974
imp 58644 89
all 58645
imp 58646 89
imp 58607 868
imp 6621 58648
imp 58612 868
imp 6930 58650
all 58651
spec 1114 127 6562
spec 58652 1 58653
spec 58649 542 58654
mp 6344 58655 6562
mp 58579 6562 6562
intro 58657
intro 58658
mp 58582 6562 58659
intro 58660
dne 58661
subst 58490 5 268 55191 58662
mp 58647 58656 58663
mp 4262 58642 58664
= 58643 11658
imp 58666 89
all 58667
imp 58668 89
spec 58649 394 58654
mp 6344 58670 6562
mp 58572 6562 6562
intro 58672
intro 58673
mp 58575 58588 58674
intro 58675
dne 58676
subst 58566 5 268 55191 58677
mp 58669 58671 58678
mp 1127 58665 58679
mp 398 58617 58680
subst 58602 268 5 6562 58681
mp 58548 58598 58682
mp 58544 6562 58683
intro 58684
gen 58685
mp 844 58540 58686
intro 58687
dne 58688
mp 58507 6562 58689
intro 58690
gen 58691
mp 58486 58503 58692
intro 58693
dne 58694
mp 1151 6562 58695
intro 58696
= 1 1147
= 6020 0
spec 49 17 6562
subst 58699 0 5 44661 58700
refl 9819
law 58702
subst 58698 9819 0 58701 58703
spec 102 1 6562
subst 868 0 9819 58704 58705
mp 1151 6562 58706
intro 58707
mp 1270 58697 58708
intro 58709
dne 58710
intro 58711
intro 58712
intro 58713
gen 58714
gen 58715
gen 58716
gen 58717
gen 58718
mp 1159 58459 58719
intro 58720
spec 270 1 6562
= 163 17
* 163 208
= 58724 235
* 161 208
* 127 208
= 58726 58727
= 161 127
imp 58728 58729
* 5862 208
= 58731 236
= 5862 5
imp 58732 58733
all 58734
spec 244 163 6562
spec 58735 17 58736
spec 58730 1 58737
* 161 1
= 58739 268
* 161 394
= 58741 1
* 1001 5
* 4212 17
= 58744 1
subst 58745 161 1142 14654 6562
* 5 9337
= 1 58744
* 9337 5
* 9347 17
= 58750 1
* 127 27210
* 142 1137
= 58753 1
* 6083 142
* 1142 1
* 17 907
= 58756 58757
spec 11686 127 11687
spec 58758 142 58759
* 163 142
= 58741 9767
refl 58761
law 58763
subst 58762 163 6083 41763 58764
= 1 58741
* 142 70
= 58739 58767
spec 51217 5 51218
spec 58768 142 58769
subst 58766 58761 58752 58770 58764
subst 58754 58761 58755 58765 58771
subst 58754 58755 58747 58760 58772
* 127 905
* 142 17451
= 58775 907
spec 14652 5 14653
refl 58774
law 58778
subst 58776 905 27210 58777 58779
* 9347 1
* 142 874
= 58781 58782
spec 51217 142 51218
spec 58783 5 58784
subst 58751 58774 58752 58780 58785
subst 58751 58752 58747 58773 58786
= 58744 6336
refl 58743
law 58789
subst 58788 1001 9337 14740 58790
subst 58745 58749 58747 58787 58791
subst 58748 58743 58747 58792 58790
subst 58742 58755 58747 58760 58765
subst 58742 58747 58743 58793 58794
subst 58742 58743 1142 58746 58795
subst 58740 142 208 6562 58796
mp 58725 58738 58797
mp 58723 6562 58798
intro 58799
gen 58800
mp 16570 16572 58801
intro 58802
dne 58803
mp 865 58722 58804
intro 58805
mp 272 6562 58806
intro 58807
gen 58808
mp 1104 6562 58809
intro 58810
dne 58811
intro 58812
intro 58813
gen 58814
gen 58815
gen 58816
mp 1115 58721 58817
intro 58818
* 1001 1
= 58820 161
imp 58821 89
all 58822
imp 58823 89
spec 58822 1 6562
= 58743 1
* 127 70
* 142 163
= 58828 907
refl 58827
law 58830
subst 58829 70 5 6562 58831
* 1 1147
= 1 58828
= 58828 1
* 127 6336
* 142 6083
= 58837 1
* 1 378
* 5 1001
= 58840 59
refl 58839
law 58842
subst 58841 378 1147 9466 58843
* 6020 17
spec 43030 17 43032
* 268 17
* 905 127
= 58848 6020
refl 58847
law 58850
subst 58849 268 6020 43036 58851
= 1 58848
* 142 59
= 58643 58854
spec 51217 1 51218
spec 58855 17 58856
subst 58853 58847 58836 58857 58851
subst 58838 58847 58845 58852 58858
subst 58838 58845 58839 58846 58859
subst 58838 58839 58833 58844 58860
subst 58829 70 6336 44128 58831
subst 58835 58836 58833 58861 58862
subst 58834 58827 58833 58863 58831
= 58749 1
* 17 6020
= 58752 1
* 6336 127
* 6083 1
* 5 268
= 58869 58870
spec 85 17 43031
spec 58871 127 58872
* 70 127
= 58761 8989
refl 58874
law 58876
subst 58875 70 6336 44128 58877
= 1 58761
all 58855
spec 86 17 6562
spec 58880 1 58881
spec 11685 127 58882
subst 58879 58874 58866 58883 58877
subst 58867 58874 58868 58878 58884
subst 58867 58868 58833 58873 58885
= 58774 268
refl 48678
law 58888
subst 58887 268 6020 43036 58889
* 9337 1
* 127 907
= 58891 58892
spec 58880 127 58881
spec 58893 1 58894
subst 58865 48678 58866 58890 58895
subst 58865 58866 58833 58886 58896
= 58743 64
refl 1101
law 58899
subst 58898 378 1147 9466 58900
subst 58826 48677 58833 58897 58901
subst 58826 58833 58827 58864 58902
subst 58826 58827 163 58832 58903
mp 1102 58825 58904
intro 58905
mp 58824 6562 58906
intro 58907
gen 58908
mp 867 6562 58909
intro 58910
dne 58911
intro 58912
gen 58913
gen 58914
gen 58915
mp 1109 58819 58916
intro 58917
= 874 127
imp 58919 89
all 58920
imp 58921 89
= 58854 17
spec 58920 59 6562
= 44783 1
* 17451 5
= 58926 1
= 58926 64
refl 58643
law 58929
subst 58928 905 127 6562 58930
subst 58927 268 17 6562 58931
= 1 58926
= 58603 44785
spec 51614 5 51615
spec 58934 1 58935
subst 58933 58643 58854 58936 58930
subst 58925 58643 17 58932 58937
mp 58923 58924 58938
intro 58939
mp 58922 6562 58940
intro 58941
gen 58942
mp 271 6562 58943
intro 58944
dne 58945
mp 43433 6562 58946
intro 58947
gen 58948
mp 271 6562 58949
intro 58950
dne 58951
intro 58952
intro 58953
gen 58954
gen 58955
gen 58956
mp 1100 58918 58957
intro 58958
imp 398 816
all 58960
imp 58961 89
imp 298 58962
imp 58963 89
imp 58964 89
imp 527 58965
imp 58966 89
imp 58967 89
all 58968
imp 58969 89
imp 48019 58970
imp 6473 1089
all 58972
spec 1092 5 6562
spec 58973 5 58974
spec 58971 1 58975
mp 42342 58976 42511
gen 58977
gen 58978
mp 1095 58959 58979
intro 58980
imp 47158 1089
all 58982
all 58983
imp 1092 58984
all 58985
imp 41687 1089
all 58987
all 58988
ind 1092
imp 446 752
all 58991
imp 58992 89
imp 92 58993
imp 58994 89
imp 58995 89
imp 298 58996
imp 58997 89
spec 1087 1 6562
imp 9496 89
all 59000
imp 59001 89
imp 446 446
imp 298 59003
all 59004
imp 59005 89
imp 59002 59006
imp 59007 89
imp 59008 89
imp 868 59009
imp 59010 89
spec 750 5 6562
mp 41687 59012 6562
subst 797 5 0 59013 9788
spec 760 1 6562
subst 59011 0 5 59014 59015
mp 58998 58999 59016
intro 59017
intro 59018
gen 59019
gen 59020
mp 58989 58990 59021
imp 776 1243
= 779 17
imp 59024 89
all 59025
imp 59026 89
imp 59027 89
imp 453 59028
imp 59029 89
imp 523 59030
imp 59031 89
imp 59023 59032
imp 59033 89
imp 59034 89
all 59035
spec 814 1 6562
spec 813 5 59037
imp 1080 89
all 59039
imp 59040 89
imp 958 89
all 59042
imp 6424 1089
imp 7559 1089
all 59045
spec 59046 1 6562
spec 59044 17 59047
spec 282 1 6562
spec 281 127 59049
imp 665 201
imp 1060 59051
spec 42383 17 42384
spec 59052 313 59053
mp 59031 6562 6562
intro 59055
intro 59056
mp 59033 6562 59057
intro 59058
dne 59059
mp 776 6562 9442
intro 59061
mp 9424 9431 59062
mp 523 59060 59063
mp 453 6562 6562
intro 59065
intro 59066
mp 59029 59064 59067
intro 59068
dne 59069
mp 453 59054 59070
mp 47249 59071 6562
mp 48247 59050 59072
mp 393 59048 59073
imp 1127 942
all 59075
imp 59076 89
imp 527 59077
imp 59078 89
imp 59079 89
imp 398 59080
imp 59081 89
imp 59082 89
all 59083
imp 59084 89
spec 59083 1 6562
imp 2037 47635
+ 874 127
= 59088 142
imp 59089 89
all 59090
imp 59091 89
imp 59092 89
imp 1000 59093
imp 59094 89
imp 3285 59095
imp 59096 89
imp 59087 59097
imp 59098 89
imp 1127 298
imp 527 59100
all 59101
imp 59102 89
imp 398 59103
imp 59104 89
imp 59105 89
imp 446 59106
imp 59107 89
imp 59108 59082
imp 59099 59109
= 5 142
imp 6907 59111
+ 3456 17
= 59113 394
imp 59114 89
all 59115
imp 59116 89
imp 59117 89
imp 713 59118
imp 59119 89
imp 4495 59120
imp 59121 89
imp 59112 59122
imp 59123 89
imp 4262 298
imp 446 59125
all 59126
imp 59127 89
imp 1127 59128
imp 59129 89
imp 59130 89
imp 298 59131
imp 59132 89
imp 4262 59100
all 59134
imp 59135 89
imp 398 59136
imp 59137 89
imp 59138 89
imp 1127 59139
imp 59140 89
imp 59133 59141
imp 59124 59142
all 59143
imp 6946 1055
+ 4678 17
= 59146 127
imp 59147 89
all 59148
imp 59149 89
imp 59150 89
imp 1657 59151
imp 59152 89
imp 3964 59153
imp 59154 89
imp 59145 59155
imp 59156 89
imp 3727 298
imp 446 59158
all 59159
imp 59160 89
imp 4262 59161
imp 59162 89
imp 59163 89
imp 298 59164
imp 59165 89
imp 3727 825
all 59167
imp 59168 89
imp 446 59169
imp 59170 89
imp 59171 89
imp 4262 59172
imp 59173 89
imp 59166 59174
imp 59157 59175
all 59176
all 59177
spec 1085 127 6562
spec 59178 17 59179
spec 59144 5 59180
spec 59110 1 59181
mp 1072 59182 6562
mp 958 59183 6562
mp 1080 59086 59184
intro 59185
mp 59085 6562 59186
intro 59187
gen 59188
mp 59043 59074 59189
intro 59190
dne 59191
mp 59041 6562 59192
intro 59193
gen 59194
mp 59036 59038 59195
intro 59196
dne 59197
mp 1089 6562 59198
intro 59199
subst 59011 0 5 44661 59015
mp 58998 58999 59201
intro 59202
mp 1089 6562 59203
intro 59204
mp 1270 59200 59205
intro 59206
dne 59207
intro 59208
gen 59209
gen 59210
intro 59211
gen 59212
mp 58986 59022 59213
mp 1093 58981 59214
intro 59215
imp 398 59100
all 59217
imp 59218 89
imp 398 59219
imp 59220 89
imp 59221 89
imp 527 59222
imp 59223 89
imp 59224 59082
imp 1127 816
all 59226
imp 59227 89
imp 298 59228
imp 59229 89
imp 59230 89
imp 398 59231
imp 59232 89
imp 446 59100
all 59234
imp 59235 89
imp 398 59236
imp 59237 89
imp 59238 89
imp 298 59239
imp 59240 89
imp 59233 59241
all 59242
spec 836 17 6562
spec 59243 127 59244
spec 59225 1 59245
+ 142 874
= 883 59247
imp 59248 89
all 59249
imp 59250 89
imp 59251 89
all 59252
imp 59253 89
+ 394 3456
= 44795 59255
imp 59256 89
all 59257
imp 59258 89
imp 59259 89
all 59260
imp 59261 89
imp 59108 59224
imp 59262 59263
+ 394 4676
= 59265 45184
imp 59266 89
all 59267
imp 59268 89
imp 59269 89
all 59270
imp 59271 89
imp 398 59125
all 59273
imp 59274 89
imp 1127 59275
imp 59276 89
imp 59277 89
imp 527 59278
imp 59279 89
imp 59280 59133
imp 59272 59281
all 59282
= 3367 7956
imp 59284 89
all 59285
imp 59286 89
imp 59287 89
all 59288
imp 59289 89
imp 527 59158
all 59291
imp 59292 89
imp 4262 59293
imp 59294 89
imp 59295 89
imp 446 59296
imp 59297 89
imp 59298 59166
imp 59290 59299
all 59300
all 59301
spec 963 127 6562
spec 59302 5 59303
spec 59283 17 59304
spec 59264 1 59305
imp 2037 777
+ 874 5
= 59308 142
imp 59309 89
all 59310
imp 59311 89
imp 59312 89
imp 1010 59313
imp 59314 89
imp 3285 59315
imp 59316 89
imp 59307 59317
imp 59318 89
+ 17 3454
= 59320 59255
imp 59321 89
all 59322
imp 59323 89
imp 59324 89
all 59325
imp 59326 89
imp 59319 59327
imp 796 6373
= 799 394
imp 59330 89
all 59331
imp 59332 89
imp 59333 89
imp 409 59334
imp 59335 89
imp 255 59336
imp 59337 89
imp 59329 59338
imp 59339 89
+ 542 268
= 856 59341
imp 59342 89
all 59343
imp 59344 89
imp 59345 89
all 59346
imp 59347 89
imp 59340 59348
all 59349
spec 1052 17 6562
spec 59350 127 59351
spec 59328 5 59352
mp 1072 59353 6562
mp 59254 59306 59354
mp 958 59355 6562
mp 950 59246 59356
intro 59357
intro 59358
gen 59359
gen 59360
gen 59361
gen 59362
mp 1086 59216 59363
intro 59364
imp 776 206
= 58053 142
imp 59367 89
imp 969 59368
imp 59369 89
imp 59370 89
all 59371
imp 59372 89
imp 523 59373
imp 59374 89
imp 59366 59375
imp 59376 89
imp 59377 89
all 59378
= 762 394
imp 59380 89
imp 453 59381
imp 59382 89
imp 59383 89
all 59384
imp 59385 89
imp 255 59386
imp 59387 89
imp 987 59388
imp 59389 89
imp 59390 89
all 59391
imp 59392 89
spec 995 17 6562
spec 59393 5 59394
+ 394 907
= 906 59396
imp 59397 89
all 59398
imp 59399 89
imp 59400 89
all 59401
imp 59402 89
spec 59401 1 6562
+ 127 45927
= 46505 59405
spec 1044 0 6562
= 856 1
+ 163 17
= 59409 1
* 127 0
+ 142 59411
= 1 59412
= 59412 1
= 59412 143
refl 59405
law 59416
subst 59415 45927 0 58095 59417
subst 59414 9309 127 9315 59418
subst 59413 59405 127 59419 59417
= 5 127
imp 776 59421
+ 268 17
= 59423 142
imp 59424 89
all 59425
imp 59426 89
imp 59427 89
imp 1557 59428
imp 59429 89
imp 523 59430
imp 59431 89
imp 59422 59432
imp 59433 89
= 162 394
imp 59435 89
imp 1010 59436
imp 59437 89
imp 59438 89
all 59439
imp 59440 89
imp 389 59441
imp 59442 89
imp 54831 59443
imp 59444 89
imp 1054 6373
+ 907 5
= 59447 394
imp 59448 89
all 59449
imp 59450 89
imp 59451 89
imp 969 59452
imp 59453 89
imp 389 59454
imp 59455 89
imp 59446 59456
imp 59457 89
imp 59458 59367
imp 59445 59459
= 55149 542
imp 59461 89
imp 20135 59462
imp 59463 89
imp 59464 89
all 59465
imp 59466 89
imp 3285 59467
imp 59468 89
imp 6613 59469
imp 59470 89
imp 2037 3617
= 59308 542
imp 59473 89
all 59474
imp 59475 89
imp 59476 89
imp 1010 59477
imp 59478 89
imp 3285 59479
imp 59480 89
imp 59472 59481
imp 59482 89
imp 59483 1012
imp 59471 59484
all 59485
= 970 549
imp 59487 89
imp 969 59488
imp 59489 89
imp 59490 89
all 59491
imp 59492 89
imp 523 59493
imp 59494 89
imp 965 59495
imp 59496 89
imp 776 4263
= 779 549
imp 59499 89
all 59500
imp 59501 89
imp 59502 89
imp 453 59503
imp 59504 89
imp 523 59505
imp 59506 89
imp 59498 59507
imp 59508 89
= 762 542
imp 59509 59510
imp 59497 59511
all 59512
all 59513
spec 1040 127 6562
spec 59514 17 59515
spec 59486 1 59516
spec 59460 5 59517
mp 59377 59518 6562
mp 59434 59519 6562
subst 59410 127 59405 59420 59520
+ 6336 5
= 1 59409
= 59409 42
refl 799
law 59525
subst 59524 70 6336 44128 59526
subst 59523 799 59522 59527 59526
+ 5 6336
spec 28763 6336 28764
= 856 25
refl 46505
law 59532
subst 59531 70 6336 44128 59533
subst 59408 59529 59522 59530 59534
subst 59408 59522 799 59528 59535
subst 59408 799 59405 59521 59536
mp 59406 59407 59537
intro 59538
mp 1046 59404 59539
intro 59540
mp 59403 6562 59541
intro 59542
gen 59543
mp 59379 59395 59544
intro 59545
dne 59546
intro 59547
gen 59548
gen 59549
gen 59550
mp 1053 59365 59551
intro 59552
= 56882 394
imp 59554 89
imp 1010 59555
imp 59556 89
imp 59557 89
all 59558
imp 59559 89
imp 389 59560
imp 59561 89
imp 6305 59562
imp 59563 89
imp 59458 974
imp 59564 59565
imp 389 59566
imp 59483 1015
imp 59471 59568
imp 3285 59569
all 59570
imp 59510 89
imp 453 59572
imp 59573 89
imp 59509 59574
imp 59497 59575
imp 523 59576
all 59577
all 59578
spec 1034 127 6562
spec 59579 17 59580
spec 59571 5 59581
spec 59567 1 59582
mp 523 59583 59063
mp 981 59584 6562
mp 790 59585 6562
mp 763 6562 6562
intro 59587
intro 59588
mp 765 59586 59589
intro 59590
dne 59591
mp 763 6562 59592
intro 59593
= 475 1
mp 778 6562 6562
intro 59596
intro 59597
mp 789 6562 59598
intro 59599
dne 59600
mp 776 59601 6562
spec 3 1 6562
= 475 13
= 378 6336
subst 59605 17 0 6562 58298
subst 56944 25061 0 41726 59606
refl 762
law 59608
subst 59604 69 0 59607 59609
subst 59595 2 1 59603 59610
subst 59595 1 127 59602 59611
mp 763 6562 59612
intro 59613
mp 1110 59594 59614
intro 59615
dne 59616
intro 59617
intro 59618
gen 59619
gen 59620
gen 59621
gen 59622
mp 1041 59553 59623
intro 59624
mp 978 6562 6562
intro 59626
intro 59627
mp 980 6562 59628
intro 59629
dne 59630
mp 523 59631 6562
= 475 142
imp 59633 89
imp 1060 59634
imp 59635 89
= 1061 394
imp 59637 89
all 59638
imp 59639 89
imp 59640 89
imp 1060 59641
imp 59642 89
imp 1000 59638
imp 59644 89
+ 4212 1
= 59646 542
imp 59647 89
imp 20135 59648
imp 59649 89
imp 1055 89
imp 33047 59651
+ 1001 5
= 59653 394
imp 59654 89
imp 541 59655
imp 59656 89
= 695 542
imp 59658 89
all 59659
imp 59660 89
+ 4212 17
= 59662 542
imp 59663 89
imp 59661 59664
imp 59665 89
+ 872 1
= 59667 542
imp 59668 89
imp 20135 59669
imp 59670 89
= 142 5
imp 59672 1018
imp 59673 89
imp 59671 59674
imp 59666 59675
+ 4700 127
= 59677 549
imp 59678 89
imp 3096 59679
imp 59680 89
+ 3454 1
= 59682 549
imp 59683 89
imp 21496 59684
imp 59685 89
imp 52788 47637
imp 59687 89
imp 59686 59688
imp 59681 59689
all 59690
= 38185 720
imp 59692 89
imp 7350 59693
imp 59694 89
+ 4676 1
= 59696 720
imp 59697 89
imp 20189 59698
imp 59699 89
= 542 5
imp 59701 1018
imp 59702 89
imp 59700 59703
imp 59695 59704
all 59705
all 59706
* 720 127
+ 59708 17
= 59709 1540
imp 59710 89
imp 42690 59711
imp 59712 89
+ 3366 1
= 59714 1540
imp 59715 89
imp 31572 59716
imp 59717 89
imp 59718 1020
imp 59713 59719
all 59720
all 59721
all 59722
= 1002 1748
imp 59724 89
imp 1000 59725
imp 59726 89
= 1011 1748
imp 59728 89
imp 1010 59729
imp 59730 89
imp 59731 1020
imp 59727 59732
all 59733
all 59734
all 59735
all 59736
spec 1027 394 6562
spec 59737 142 59738
spec 59723 127 59739
spec 59707 5 59740
spec 59691 1 59741
spec 59676 17 59742
mp 59657 59743 6562
mp 59645 59744 6562
mp 1055 6562 6562
intro 59746
intro 59747
mp 59652 59745 59748
intro 59749
dne 59750
subst 59650 5 17 59751 6562
intro 59752
mp 1000 6562 6562
mp 59637 59754 6562
intro 59755
mp 59645 59753 59756
mp 1006 6562 59757
intro 59758
gen 59759
mp 59639 6562 59760
intro 59761
dne 59762
intro 59763
mp 59640 6562 6562
intro 59765
intro 59766
mp 59642 6562 59767
intro 59768
dne 59769
mp 59640 59764 59770
intro 59771
mp 1060 6562 6562
intro 59773
intro 59774
mp 59642 6562 59775
intro 59776
dne 59777
mp 1060 59772 59778
intro 59779
imp 1054 59111
imp 389 59643
imp 59782 89
imp 59781 59783
mp 59782 6562 6562
intro 59785
intro 59786
mp 59784 6562 59787
intro 59788
dne 59789
mp 389 59790 6562
mp 59643 59780 59791
intro 59792
mp 971 6562 6562
intro 59794
intro 59795
mp 973 6562 59796
intro 59797
dne 59798
mp 971 59793 59799
intro 59800
mp 969 6562 6562
intro 59802
intro 59803
mp 973 6562 59804
intro 59805
dne 59806
mp 969 59801 59807
intro 59808
mp 974 59809 6562
mp 59636 6562 59810
intro 59811
gen 59812
mp 976 59632 59813
intro 59814
dne 59815
intro 59816
intro 59817
intro 59818
gen 59819
gen 59820
gen 59821
gen 59822
mp 1035 59625 59823
intro 59824
spec 367 142 6562
imp 13212 259
imp 4093 59827
spec 7308 183 7309
spec 59828 142 59829
spec 7316 17 7317
mp 9428 59831 9430
mp 30589 59830 59832
intro 59754
intro 59834
mp 1005 6562 59835
intro 59836
dne 59837
mp 1000 59833 59838
mp 3285 59826 59839
= 142 17
imp 1016 89
imp 59841 59842
imp 59843 89
= 592 6
imp 59845 89
all 59846
imp 59847 89
* 208 142
+ 59849 127
= 59850 542
imp 59851 89
imp 59848 59852
imp 59853 89
* 208 17
+ 59855 5
= 59856 542
imp 59857 89
imp 188 59858
imp 59859 89
imp 10275 6809
imp 6798 59861
spec 229 142 6562
spec 59862 17 59863
* 6 127
+ 59865 17
= 59866 549
+ 58 142
= 59868 549
imp 59869 393
imp 59867 59870
imp 56760 59871
+ 1753 127
= 59873 720
+ 2313 394
= 59875 720
imp 59876 219
imp 59874 59877
imp 2811 59878
all 59879
+ 6514 142
= 59881 1540
= 617 1540
imp 59883 219
imp 59882 59884
imp 2481 59885
all 59886
all 59887
= 599 1748
= 602 1748
imp 59890 219
imp 59889 59891
imp 597 59892
all 59893
all 59894
all 59895
= 599 1970
= 602 1970
imp 59898 219
imp 59897 59899
imp 597 59900
all 59901
all 59902
all 59903
all 59904
spec 611 542 6562
spec 59905 1 59906
spec 59896 5 59907
spec 59888 127 59908
spec 59880 17 59909
spec 59872 142 59910
mp 188 59911 6562
mp 59857 59912 6562
mp 59851 59913 6562
mp 42563 59864 59914
= 1772 183
imp 59916 89
all 59917
imp 59918 89
* 6 394
+ 59920 142
= 59921 549
+ 58 17
= 59923 549
imp 59924 10275
imp 59922 59925
imp 59919 59926
= 3088 313
imp 59928 89
all 59929
imp 59930 89
+ 1753 394
= 59932 720
+ 2313 127
= 59934 720
imp 59935 219
imp 59933 59936
imp 59931 59937
all 59938
= 2032 591
imp 59940 89
all 59941
imp 59942 89
+ 6514 542
= 59944 1540
imp 59945 59884
imp 59943 59946
all 59947
all 59948
spec 59896 127 59907
spec 59949 5 59950
spec 59939 142 59951
spec 59927 17 59952
mp 59848 59953 6562
mp 59851 59954 6562
mp 59857 59955 6562
mp 7526 59915 59956
mp 59841 6562 59957
+ 59849 5
= 59850 59959
= 9302 42
imp 59961 59841
spec 52790 5 52791
spec 59962 59849 59963
= 59921 1
= 59866 59923
subst 3617 142 17 59957 7461
refl 59856
law 59968
subst 59966 17 142 59967 59969
= 1 59866
subst 59971 59856 542 6562 59969
subst 25059 59856 59959 59970 59972
subst 59965 542 59959 59973 6562
mp 59960 59964 59974
mp 1016 59958 59975
intro 59976
intro 59977
mp 59857 6562 6562
intro 59979
intro 59980
mp 59859 6562 59981
intro 59982
dne 59983
mp 59857 59978 59984
intro 59985
mp 188 6562 6562
intro 59987
intro 59988
mp 59859 6562 59989
intro 59990
dne 59991
mp 188 59986 59992
intro 59993
+ 6020 17
= 59995 549
imp 59996 89
imp 13206 59997
imp 59998 89
subst 59999 394 208 6562 6562
mp 59860 59994 60000
intro 60001
mp 59851 6562 6562
intro 60003
intro 60004
mp 59853 6562 60005
intro 60006
dne 60007
mp 59851 60002 60008
intro 60009
mp 59848 6562 6562
intro 60011
intro 60012
mp 59853 6562 60013
intro 60014
dne 60015
mp 59848 60010 60016
intro 60017
+ 9767 142
= 60019 549
imp 60020 89
imp 9279 60021
imp 60022 89
subst 60023 394 208 6562 6562
mp 59854 60018 60024
mp 59844 6562 60025
intro 60026
gen 60027
mp 20178 59840 60028
intro 60029
dne 60030
intro 60031
intro 60032
gen 60033
gen 60034
gen 60035
gen 60036
gen 60037
gen 60038
mp 1028 59825 60039
intro 60040
= 762 142
imp 60042 89
imp 453 60043
imp 60044 89
imp 60045 89
all 60046
imp 60047 89
imp 60048 89
all 60049
imp 60050 89
imp 259 60051
spec 774 5 6562
spec 60052 1 60053
mp 259 60054 47200
imp 59379 89
imp 1054 206
imp 1015 89
all 60058
imp 60059 89
imp 389 60060
imp 60061 89
imp 60057 60062
imp 60063 89
imp 60064 89
all 60065
imp 60066 89
spec 60065 5 6562
imp 974 59564
imp 1015 59471
all 60070
imp 59574 59497
all 60072
all 60073
spec 985 127 6562
spec 60074 17 60075
spec 60071 5 60076
spec 60069 1 60077
mp 766 60078 6562
mp 981 60068 60079
intro 60080
mp 60067 6562 60081
intro 60082
gen 60083
mp 768 6562 60084
intro 60085
dne 60086
mp 60056 6562 60087
intro 60088
gen 60089
mp 771 60055 60090
intro 60091
dne 60092
mp 994 6562 60093
intro 60094
+ 45926 1
= 60096 17
imp 60097 89
imp 409 60098
imp 60099 89
imp 60100 89
all 60101
imp 60102 89
imp 259 60103
imp 60104 89
imp 54997 60105
imp 60106 89
spec 992 0 6562
spec 7887 1 7888
mp 259 60109 6562
mp 6782 60110 44680
intro 60111
dne 60112
intro 60113
mp 60104 55018 60114
intro 60115
mp 60107 60108 60116
intro 60117
mp 994 6562 60118
intro 60119
mp 207 60095 60120
intro 60121
dne 60122
gen 60123
gen 60124
mp 996 60041 60125
intro 60126
imp 201 259
imp 30313 60128
spec 7308 208 7309
spec 60129 17 60130
spec 7316 1 7317
mp 112 60132 47195
mp 250 60131 60133
mp 765 6562 59067
intro 60135
dne 60136
mp 453 60134 60137
mp 523 56816 60138
mp 9423 60139 9435
intro 60140
dne 60141
intro 60142
mp 965 6562 60143
spec 975 1 6562
mp 766 60145 6562
intro 60146
intro 60147
mp 978 60144 60148
intro 60149
intro 60150
gen 60151
gen 60152
gen 60153
gen 60154
mp 986 60127 60155
intro 60156
+ 127 69
+ 0 70
= 60158 60159
imp 60160 89
all 60161
imp 60162 89
imp 60163 89
all 60164
imp 60165 89
spec 870 1 6562
spec 869 5 60167
+ 142 69
= 60169 60159
imp 60170 89
all 60171
imp 60172 89
imp 60173 89
all 60174
imp 60175 89
+ 142 70
= 60158 60177
imp 60178 89
all 60179
imp 60180 89
imp 60181 89
all 60182
imp 60183 89
+ 142 163
+ 394 268
= 60185 60186
imp 60187 89
all 60188
imp 60189 89
imp 60190 89
all 60191
imp 60192 89
+ 394 163
= 60194 3078
imp 60195 89
all 60196
imp 60197 89
imp 60198 89
all 60199
imp 60200 89
= 60185 3078
imp 60202 89
all 60203
imp 60204 89
imp 60205 89
all 60206
imp 60207 89
imp 60201 60208
imp 60193 60209
+ 394 905
= 60211 917
imp 60212 89
all 60213
imp 60214 89
imp 60215 89
all 60216
imp 60217 89
= 60211 908
imp 60219 89
all 60220
imp 60221 89
imp 60222 89
all 60223
imp 60224 89
imp 915 60225
imp 60218 60226
all 60227
spec 903 1 6562
spec 902 5 60229
spec 60228 17 60230
spec 60210 0 60231
+ 127 70
= 60169 60233
imp 60234 89
all 60235
imp 60236 89
imp 60237 89
all 60238
imp 60239 89
= 856 60186
imp 60241 89
all 60242
imp 60243 89
imp 60244 89
all 60245
imp 60246 89
imp 60201 60247
spec 927 1 6562
spec 926 17 60249
spec 60248 5 60250
= 70 394
imp 60252 89
all 60253
imp 60254 89
= 3455 3466
imp 60256 89
all 60257
imp 60258 89
imp 60259 89
all 60260
imp 60261 89
imp 60262 60201
imp 60255 60263
= 268 542
imp 60265 89
all 60266
imp 60267 89
imp 10146 915
imp 60268 60269
all 60270
spec 937 1 6562
spec 936 127 60272
spec 60271 17 60273
spec 60264 5 60274
mp 947 6562 6562
intro 60276
intro 60277
mp 949 6562 60278
intro 60279
dne 60280
mp 527 6562 6562
intro 60282
intro 60283
mp 946 60281 60284
intro 60285
dne 60286
mp 527 60275 60287
mp 882 60288 6562
mp 60240 60251 60289
mp 60184 60232 60290
spec 940 1 6562
spec 939 17 60292
mp 446 6562 6562
intro 60294
intro 60295
mp 949 6562 60296
intro 60297
dne 60298
mp 446 60293 60299
mp 60176 60291 60300
mp 60166 60168 60301
mp 298 6562 60302
mp 527 6562 60287
imp 1127 446
imp 398 60305
all 60306
imp 60307 89
imp 60255 60308
imp 60309 89
imp 60310 89
imp 58414 60311
mp 60310 6562 6562
intro 60313
intro 60314
mp 60312 6562 60315
intro 60316
dne 60317
mp 60307 6562 6562
intro 60319
intro 60320
mp 60309 60318 60321
intro 60322
dne 60323
spec 60306 1 60324
+ 394 69
= 60326 60159
imp 60327 89
all 60328
imp 60329 89
imp 60330 89
all 60331
imp 60332 89
spec 869 127 60167
= 60326 60177
imp 60335 89
all 60336
imp 60337 89
imp 60338 89
all 60339
imp 60340 89
+ 542 163
= 60342 60186
imp 60343 89
all 60344
imp 60345 89
imp 60346 89
all 60347
imp 60348 89
= 60342 3078
imp 60350 89
all 60351
imp 60352 89
imp 60353 89
all 60354
imp 60355 89
imp 60201 60356
imp 60349 60357
+ 549 905
= 60359 917
imp 60360 89
all 60361
imp 60362 89
imp 60363 89
all 60364
imp 60365 89
= 60359 908
imp 60367 89
all 60368
imp 60369 89
imp 60370 89
all 60371
imp 60372 89
imp 915 60373
imp 60366 60374
all 60375
spec 902 127 60229
spec 60376 17 60377
spec 60358 0 60378
+ 394 70
= 60169 60380
imp 60381 89
all 60382
imp 60383 89
imp 60384 89
all 60385
imp 60386 89
spec 60248 127 60250
= 70 542
imp 60389 89
all 60390
imp 60391 89
= 59265 10139
imp 60393 89
all 60394
imp 60395 89
imp 60396 89
all 60397
imp 60398 89
imp 60399 60201
imp 60392 60400
= 268 549
imp 60402 89
all 60403
imp 60404 89
imp 6288 915
imp 60405 60406
all 60407
spec 936 142 60272
spec 60408 17 60409
spec 60401 127 60410
mp 398 60411 6562
= 45127 10139
imp 60413 89
all 60414
imp 60415 89
imp 60416 89
all 60417
imp 60418 89
+ 17 4676
+ 542 4678
= 60420 60421
imp 60422 89
all 60423
imp 60424 89
imp 60425 89
all 60426
imp 60427 89
imp 60419 60428
imp 6288 7963
all 60430
spec 927 142 6562
spec 60431 127 60432
spec 60429 17 60433
mp 3464 60434 6562
mp 59262 60412 60435
mp 60387 60388 60436
mp 60341 60379 60437
mp 446 60293 6562
mp 60176 60438 60439
mp 60333 60334 60440
mp 527 60325 60441
mp 398 60442 6562
intro 60443
intro 60444
gen 60445
mp 952 60304 60446
intro 60447
mp 955 60303 60448
intro 60449
intro 60450
intro 60451
gen 60452
gen 60453
gen 60454
gen 60455
mp 964 60157 60456
intro 60457
+ 0 907
= 906 60459
imp 60460 89
all 60461
imp 60462 89
imp 60463 89
all 60464
imp 60465 89
+ 17 59411
= 60467 857
imp 60468 89
all 60469
imp 60470 89
spec 60464 0 6562
= 46504 60159
spec 60469 1 6562
= 60467 1
+ 0 163
= 1 60476
= 60476 1
+ 0 6336
spec 3 6336 6562
= 60476 2
refl 60159
law 60482
subst 60481 70 6336 44128 60483
subst 60478 60479 6336 60480 60484
subst 60477 60159 6336 60485 60483
subst 58087 6336 60159 60486 44128
subst 1017 70 60159 60487 58102
= 60467 25
refl 46504
law 60490
subst 60489 45927 0 58095 60491
subst 60475 42399 5 44073 60492
subst 60475 5 60159 60488 60493
mp 60473 60474 60494
intro 60495
mp 60471 60472 60496
intro 60497
mp 60466 6562 60498
intro 60499
gen 60500
mp 867 6562 60501
intro 60502
dne 60503
intro 60504
gen 60505
gen 60506
mp 941 60458 60507
intro 60508
+ 127 3456
= 44795 60510
imp 60511 89
all 60512
imp 60513 89
imp 60514 89
all 60515
imp 60516 89
+ 142 4678
= 59265 60518
imp 60519 89
all 60520
imp 60521 89
imp 60522 89
all 60523
imp 60524 89
+ 542 3366
+ 394 3368
= 60526 60527
imp 60528 89
all 60529
imp 60530 89
imp 60531 89
all 60532
imp 60533 89
+ 394 48666
= 60535 60518
imp 60536 89
all 60537
imp 60538 89
spec 60532 69 6562
+ 142 49225
+ 127 45011
= 60541 60542
spec 60537 70 6562
= 60535 1
* 34233 5
+ 142 60546
* 49187 17
+ 394 60548
= 60549 1
+ 127 45010
* 49187 5
+ 142 60552
= 60553 1
* 1 12894
+ 60555 127
* 549 163
+ 142 60557
= 1 60558
= 60558 1
+ 127 60555
spec 9303 60555 9304
= 60558 143
= 60557 1
* 542 6336
* 549 6083
= 60566 1
* 1 34233
* 5 49187
= 60569 59
refl 60568
law 60571
subst 60570 34233 12894 49192 60572
* 10640 17
spec 51659 17 51660
* 3456 17
* 4676 127
= 60577 6020
refl 60576
law 60579
subst 60578 3456 10640 51480 60580
= 1 60577
spec 44844 17 51670
subst 60582 60576 60565 60583 60580
subst 60567 60576 60574 60581 60584
subst 60567 60574 60568 60575 60585
subst 60567 60568 60555 60573 60586
= 60557 4678
refl 45011
law 60589
subst 60588 70 6336 44128 60590
subst 60564 60565 60555 60587 60591
refl 60542
law 60593
subst 60563 45011 60555 60592 60594
subst 60560 60561 60556 60562 60595
subst 60559 60542 60556 60596 60594
= 60553 143
= 60552 1
* 8612 5
= 60600 1
* 17 10640
* 127 1575
= 60603 1
* 6336 542
spec 58871 542 58872
* 70 542
* 163 549
= 60608 11693
refl 60607
law 60610
subst 60609 70 6336 44128 60611
= 1 60608
spec 11685 542 58882
subst 60613 60607 60602 60614 60611
subst 60604 60607 60605 60612 60615
subst 60604 60605 60555 60606 60616
* 127 4676
= 60618 268
refl 44957
law 60620
subst 60619 3456 10640 51480 60621
* 127 4678
= 44971 60623
spec 58880 542 58881
spec 60624 1 60625
subst 60601 44957 60602 60622 60626
subst 60601 60602 60555 60617 60627
= 60552 64
refl 45010
law 60630
subst 60629 34233 12894 49192 60631
subst 60599 44956 60555 60628 60632
refl 60551
law 60634
subst 60598 45010 60555 60633 60635
subst 60554 60561 60556 60562 60636
subst 60554 60556 60542 60597 60637
+ 142 64
= 44795 60639
= 1 49187
refl 34233
law 60642
subst 60641 34233 394 6562 60643
subst 60640 394 34233 60644 44913
subst 44908 60551 60542 60638 60645
subst 44979 875 60542 60646 6562
+ 394 6336
= 60549 60648
refl 60547
law 60650
subst 60649 34233 394 6562 60651
subst 60550 873 60542 60647 60652
+ 49173 142
= 1 60549
+ 142 49173
spec 44178 49173 44179
= 60549 3287
= 60548 1
* 12894 5
* 8612 17
= 60661 1
* 127 10450
= 60663 1
= 1101 58827
spec 58880 5 58881
spec 60665 542 60666
subst 49174 48668 51849 60667 49179
subst 60664 48668 49175 49180 60668
subst 60664 49175 49173 49176 60669
* 17 3454
* 127 49202
= 60672 268
refl 60671
law 60674
subst 60673 3454 3045 49205 60675
spec 60624 5 60625
subst 60662 60671 51849 60676 60677
subst 60662 51849 49173 60670 60678
= 60548 6336
refl 60546
law 60681
subst 60680 34233 12894 49192 60682
subst 60659 60660 49173 60679 60683
subst 60658 60546 49173 60684 60651
subst 60550 60656 60654 60657 60685
subst 60655 60547 60654 60686 60651
= 60535 3287
refl 60541
law 60689
subst 60688 49225 49173 49229 60690
subst 60545 60656 60654 60657 60691
subst 60545 60654 60547 60687 60692
subst 60545 60547 60542 60653 60693
mp 60543 60544 60694
intro 60695
mp 60539 60540 60696
intro 60697
mp 60534 6562 60698
intro 60699
gen 60700
mp 878 6562 60701
intro 60702
dne 60703
mp 60525 6562 60704
intro 60705
gen 60706
mp 881 6562 60707
intro 60708
dne 60709
mp 60517 6562 60710
intro 60711
gen 60712
mp 931 6562 60713
intro 60714
dne 60715
intro 60716
intro 60717
gen 60718
gen 60719
gen 60720
gen 60721
mp 938 60509 60722
intro 60723
spec 59260 1 6562
= 908 906
spec 59249 5 6562
+ 142 17451
= 1 60728
refl 906
law 60730
subst 60729 906 908 6562 60731
mp 60726 60727 60732
intro 60733
mp 59251 60725 60734
intro 60735
mp 59262 6562 60736
intro 60737
gen 60738
mp 911 6562 60739
intro 60740
dne 60741
mp 59254 6562 60742
intro 60743
gen 60744
mp 914 6562 60745
intro 60746
dne 60747
intro 60748
gen 60749
gen 60750
gen 60751
mp 928 60724 60752
intro 60753
= 3455 60510
imp 60755 89
all 60756
imp 60757 89
imp 60758 89
all 60759
imp 60760 89
= 45127 60518
imp 60762 89
all 60763
imp 60764 89
imp 60765 89
all 60766
imp 60767 89
= 45146 60527
imp 60769 89
all 60770
imp 60771 89
imp 60772 89
all 60773
imp 60774 89
+ 720 5052
+ 542 5054
= 60776 60777
imp 60778 89
all 60779
imp 60780 89
imp 60781 89
all 60782
imp 60783 89
* 720 148
+ 549 60785
= 60786 60527
imp 60787 89
all 60788
imp 60789 89
spec 60782 150 6562
* 549 150
+ 542 60792
* 549 25
+ 142 60794
= 60793 60795
spec 60788 25 6562
= 60786 1
+ 542 49187
+ 60799 4676
+ 549 34237
* 720 17
+ 60801 60802
= 60803 1
+ 394 49202
+ 60805 4676
+ 542 59708
+ 60807 60802
= 60808 1
+ 59265 49202
+ 542 60802
+ 60811 59708
= 60812 1
+ 60518 49202
+ 13864 59708
= 60815 1
+ 10450 142
+ 11693 60817
* 720 150
+ 394 60819
= 1 60820
= 60820 1
+ 11693 10450
+ 142 60823
+ 5990 8769
+ 394 60825
= 60826 1
+ 142 10450
+ 11693 60828
+ 394 8769
+ 5990 60830
+ 5990 1
= 60831 60832
spec 44178 10450 44179
refl 60829
law 60835
subst 60833 60828 60817 60834 60836
+ 394 60832
+ 5990 3287
= 60838 60839
+ 542 8
+ 5 2039
= 60841 60842
all 60843
spec 34 142 6562
spec 60844 11693 60845
spec 60840 10450 60846
subst 60827 60829 60818 60837 60847
= 60820 3287
= 60819 1
* 549 42
* 720 43984
= 60852 1
+ 4678 49202
+ 3366 59708
= 60855 1
+ 11693 49202
+ 5990 59708
= 60858 60832
= 3368 11994
spec 66 549 6562
spec 60860 17 60861
refl 60857
law 60863
subst 60859 49202 10450 60862 60864
+ 1 59708
= 60855 60866
spec 60860 1 60861
refl 60854
law 60869
subst 60867 4678 11693 60868 60870
subst 60856 60857 60823 60865 60871
* 1540 8
+ 5052 5054
= 60873 60874
all 60875
spec 74 549 6562
spec 60876 1 60877
spec 51734 17 60878
subst 60853 60854 60823 60872 60879
= 60819 3368
= 128 45426
spec 15 17 6562
spec 60882 1 60883
refl 60794
law 60885
subst 60881 25 42 60884 60886
subst 60850 60851 60823 60880 60887
refl 60795
law 60889
subst 60849 60794 60823 60888 60890
subst 60822 60824 60818 60848 60891
subst 60821 60795 60818 60892 60890
+ 11693 142
+ 60894 10450
+ 5990 394
+ 60896 8769
= 60897 1
+ 60896 1
= 60899 60839
+ 11663 5
+ 60901 1
+ 11663 8
= 60902 60903
all 60904
spec 23 11693 6562
spec 60905 142 60906
spec 60900 10450 60907
subst 60898 60829 60818 60837 60908
+ 60894 49202
+ 60896 59708
= 60911 60899
refl 60910
law 60913
subst 60912 49202 10450 60862 60914
= 60815 60866
= 13864 1
+ 142 11693
spec 44178 11693 44179
= 13864 3287
refl 60518
law 60921
subst 60920 4678 11693 60868 60922
subst 60917 60918 60894 60919 60923
refl 60814
law 60925
subst 60916 60518 60894 60924 60926
subst 60816 60910 60895 60915 60927
subst 60816 60895 60818 60909 60928
subst 60816 60818 60795 60893 60929
= 60812 60866
refl 60810
law 60932
subst 60931 59265 60518 6562 60933
subst 60813 60814 60795 60930 60934
+ 10450 394
+ 1575 60936
= 1 60812
+ 1575 394
+ 60939 10450
+ 10447 542
+ 60941 8769
= 60942 1
+ 394 10450
+ 1575 60944
+ 542 8769
+ 10447 60946
+ 10447 1
= 60947 60948
spec 24645 10450 24646
refl 60945
law 60951
subst 60949 60944 60936 60950 60952
+ 60941 1
+ 10447 2039
= 60954 60955
+ 10565 5
+ 60957 1
+ 10565 8
= 60958 60959
all 60960
spec 23 1575 6562
spec 60961 394 60962
spec 60956 10450 60963
subst 60943 60945 60937 60953 60964
+ 60939 49202
+ 60941 59708
= 60967 60954
refl 60966
law 60969
subst 60968 49202 10450 60862 60970
= 60811 1
+ 394 1575
spec 24645 1575 24646
= 60811 2039
spec 60860 5 60861
refl 59265
law 60977
subst 60975 4676 1575 60976 60978
subst 60972 60973 60939 60974 60979
subst 60931 59265 60939 60980 60933
subst 60813 60966 60940 60971 60981
subst 60813 60940 60937 60965 60982
subst 60938 60810 60937 60983 60933
+ 60936 1575
+ 8769 542
+ 60986 10447
= 60987 1
+ 10450 60939
+ 8769 60948
+ 10447 10978
= 60990 60991
+ 11051 8
+ 5 11174
= 60993 60994
all 60995
spec 34 10450 6562
spec 60996 1575 60997
spec 60992 394 60998
+ 10450 60973
+ 542 10447
+ 8769 61001
= 61002 10978
refl 61000
law 61004
subst 61003 60973 60939 60974 61005
+ 60986 1
+ 8769 2039
= 61007 61008
+ 11051 5
+ 61010 1
= 61011 60993
all 61012
spec 23 10450 6562
spec 61013 394 61014
spec 61009 1575 61015
subst 60988 61000 60989 61006 61016
subst 60988 60989 60937 60999 61017
+ 60936 4676
+ 60986 60802
= 61020 61007
refl 61019
law 61022
subst 61021 4676 1575 60976 61023
+ 1 60802
= 60808 61025
= 60807 1
= 60807 2039
refl 60805
law 61029
subst 61028 49202 10450 60862 61030
subst 61027 60944 60936 60950 61031
refl 60806
law 61033
subst 61026 60805 60936 61032 61034
subst 60809 61019 60985 61024 61035
subst 60809 60985 60937 61018 61036
subst 60809 60937 60810 60984 61037
subst 60809 60810 60795 60935 61038
= 60803 61025
refl 60800
law 61041
subst 61040 60799 60805 6562 61042
subst 60804 60806 60795 61039 61043
+ 8612 542
+ 1575 61045
= 1 60803
+ 61045 1575
+ 50272 549
+ 61049 10447
= 61050 1
+ 1575 542
+ 8612 61052
+ 50272 60948
+ 10447 50274
= 61054 61055
* 394 1540
+ 61057 8
+ 61057 1
+ 5 61059
= 61058 61060
all 61061
spec 34 8612 6562
spec 61062 1575 61063
spec 61056 542 61064
+ 542 1575
+ 8612 61066
+ 549 10447
+ 50272 61068
= 61069 50274
spec 35773 1575 35774
refl 61067
law 61072
subst 61070 61066 61052 61071 61073
+ 61049 1
+ 50272 7209
= 61075 61076
+ 61057 5
+ 61078 1
= 61079 61058
all 61080
spec 23 8612 6562
spec 61081 542 61082
spec 61077 1575 61083
subst 61051 61067 61053 61074 61084
subst 61051 61053 61046 61065 61085
+ 61045 4676
+ 61049 60802
= 61088 61075
refl 61087
law 61090
subst 61089 4676 1575 60976 61091
= 60801 1
+ 542 8612
spec 35773 8612 35774
= 60801 7209
spec 60860 127 60861
refl 60799
law 61098
subst 61096 49187 8612 61097 61099
subst 61093 61094 61045 61095 61100
subst 61040 60799 61045 61101 61042
subst 60804 61087 61048 61092 61102
subst 60804 61048 61046 61086 61103
subst 61047 60800 61046 61104 61042
+ 1575 8612
+ 542 61106
+ 10447 50272
+ 549 61108
= 61109 1
+ 1575 61094
+ 549 50272
+ 10447 61112
= 61113 60948
refl 61111
law 61115
subst 61114 61094 61045 61095 61116
+ 549 60948
+ 10447 7209
= 61118 61119
spec 35683 1575 35684
spec 61120 8612 61121
subst 61110 61111 61046 61117 61122
= 60786 7209
= 60785 1
* 549 43984
* 720 3438
= 61127 1
+ 4676 49187
+ 60802 34237
= 61130 1
+ 1575 49187
+ 10447 34237
= 61133 60948
refl 61132
law 61135
subst 61134 49187 8612 61097 61136
+ 1 34237
= 61130 61138
refl 61129
law 61140
subst 61139 4676 1575 60976 61141
subst 61131 61132 61106 61137 61142
* 720 25
+ 60802 3368
= 61144 61145
spec 60876 5 60877
spec 61146 127 61147
subst 61128 61129 61106 61143 61148
= 60785 3368
refl 60792
law 61151
subst 61150 150 43984 44037 61152
subst 61125 61126 61106 61149 61153
refl 60793
law 61155
subst 61124 60792 61106 61154 61156
subst 60798 61107 61046 61123 61157
subst 60798 61046 60800 61105 61158
subst 60798 60800 60795 61044 61159
mp 60796 60797 61160
intro 61161
mp 60790 60791 61162
intro 61163
mp 60784 6562 61164
intro 61165
gen 61166
mp 60521 6562 61167
intro 61168
dne 61169
mp 60775 6562 61170
intro 61171
gen 61172
mp 60524 6562 61173
intro 61174
dne 61175
mp 60768 6562 61176
intro 61177
gen 61178
mp 878 6562 61179
intro 61180
dne 61181
mp 60761 6562 61182
intro 61183
gen 61184
mp 881 6562 61185
intro 61186
dne 61187
intro 61188
intro 61189
gen 61190
gen 61191
gen 61192
gen 61193
mp 904 60754 61194
intro 61195
+ 127 161
= 907 61197
imp 61198 89
all 61199
imp 61200 89
= 907 161
imp 61202 89
all 61203
imp 61204 89
= 874 41791
imp 61206 89
all 61207
imp 61208 89
= 874 142
imp 61210 89
all 61211
imp 61212 89
imp 61209 61213
imp 3662 61214
= 3456 18
imp 61216 89
all 61217
imp 61218 89
imp 61219 9537
imp 6450 61220
all 61221
spec 854 127 6562
spec 61222 17 61223
spec 61215 163 61224
= 163 163
spec 61203 5 6562
refl 163
law 61228
mp 61226 61227 61229
intro 61230
mp 61205 61225 61231
= 268 856
spec 61199 1 6562
= 1 61197
refl 856
law 61236
subst 61235 856 857 6562 61237
+ 0 905
= 1 61239
= 61239 1
+ 0 6020
spec 3 6020 6562
= 61239 2
refl 857
law 61245
subst 61244 268 6020 43036 61246
subst 61241 61242 6020 61243 61247
subst 61240 857 6020 61248 61246
subst 44366 6020 857 61249 43036
subst 44366 857 856 61238 61250
mp 61233 61234 61251
intro 61252
mp 61201 61232 61253
mp 932 6562 61254
intro 61255
gen 61256
mp 860 6562 61257
intro 61258
dne 61259
mp 272 6562 61260
intro 61261
gen 61262
mp 863 6562 61263
intro 61264
dne 61265
intro 61266
gen 61267
gen 61268
mp 871 61196 61269
intro 61270
= 268 28755
imp 61272 89
all 61273
imp 61274 89
= 907 18
imp 61276 89
all 61277
imp 61278 89
imp 61279 1718
imp 43433 61280
= 874 18
imp 61282 89
all 61283
imp 61284 89
imp 61285 3662
imp 6348 61286
all 61287
spec 849 17 6562
spec 61288 1 61289
spec 61281 5 61290
mp 845 61291 6562
subst 1718 8 13 28765 6562
mp 61275 61292 61293
intro 61294
intro 61295
gen 61296
gen 61297
gen 61298
mp 855 61271 61299
intro 61300
= 907 3424
imp 61302 89
all 61303
+ 1746 1
= 61305 142
imp 61306 89
all 61307
imp 61308 89
spec 102 142 6562
subst 6450 0 17 9435 61310
intro 61311
spec 750 17 6562
= 45303 53358
imp 61314 89
all 61315
imp 61316 89
= 44187 53319
imp 61318 89
all 61319
imp 61320 89
imp 61321 5109
+ 505 1
= 61323 18
imp 61324 89
all 61325
imp 61326 89
imp 61327 3627
all 61328
spec 181 17 6562
spec 61329 0 61330
spec 61322 127 61331
= 61305 53358
imp 61333 89
all 61334
imp 61335 89
= 45303 1746
imp 61337 89
all 61338
imp 61339 89
+ 45259 1
= 61341 2595
imp 61342 89
all 61343
imp 61344 89
+ 2595 1
= 61346 5
imp 61347 89
all 61348
imp 61349 89
= 61341 5
imp 61351 89
all 61352
imp 61353 89
imp 61350 61354
imp 61345 61355
+ 49908 1
= 61357 17
imp 61358 89
all 61359
imp 61360 89
= 61357 5
imp 61362 89
all 61363
imp 61364 89
imp 123 61365
imp 61361 61366
all 61367
spec 140 3440 6562
spec 61368 3424 61369
spec 61356 2168 61370
= 3440 3424
= 41769 1
imp 61373 61354
spec 125 3440 6562
spec 61374 3424 61375
= 1 1746
refl 3424
law 61378
subst 61377 3424 3440 41801 61379
mp 61372 61376 61380
mp 61340 61371 61381
= 143 53358
imp 61383 89
all 61384
imp 61385 89
= 61346 394
imp 61387 89
all 61388
imp 61389 89
imp 9383 61350
imp 61390 61391
+ 23132 1
= 61393 17
imp 61394 89
all 61395
imp 61396 89
= 61393 5
imp 61398 89
all 61399
imp 61400 89
imp 123 61401
imp 61397 61402
all 61403
spec 140 3424 6562
spec 61404 127 61405
spec 61392 2168 61406
mp 61309 61407 6562
= 127 2168
imp 9495 9383
spec 125 127 6562
spec 61410 2168 61411
= 1 53358
refl 2168
law 61414
subst 61413 2168 127 46474 61415
mp 61409 61412 61416
mp 61386 61408 61417
mp 61336 61382 61418
mp 61317 61332 61419
mp 37132 61313 61420
mp 776 61312 61421
intro 61422
= 59667 142
imp 61424 89
all 61425
imp 61426 89
= 61305 872
imp 61428 89
all 61429
imp 61430 89
= 61346 34233
imp 61432 89
all 61433
imp 61434 89
= 57016 5
imp 61436 89
all 61437
imp 61438 89
imp 61439 61350
imp 61435 61440
spec 61404 907 61405
spec 61441 127 61442
= 3424 907
= 1746 1
imp 61445 61350
spec 125 3424 6562
spec 61446 907 61447
= 1 872
refl 907
law 61450
subst 61449 907 3424 6562 61451
mp 61444 61448 61452
mp 61431 61443 61453
= 55149 142
imp 61455 89
all 61456
imp 61457 89
= 59667 17451
imp 61459 89
all 61460
imp 61461 89
= 57016 42927
imp 61463 89
all 61464
imp 61465 89
+ 42927 1
= 61467 5
imp 61468 89
all 61469
imp 61470 89
imp 61471 61439
imp 61466 61472
+ 49187 1
= 61474 17
imp 61475 89
all 61476
imp 61477 89
= 61474 5
imp 61479 89
all 61480
imp 61481 89
imp 123 61482
imp 61478 61483
all 61484
spec 140 907 6562
spec 61485 905 61486
spec 61473 127 61487
= 57016 3454
imp 61489 89
all 61490
imp 61491 89
imp 123 61492
imp 48492 61493
+ 49202 1
= 61495 4676
imp 61496 89
all 61497
imp 61498 89
imp 123 61499
imp 36338 61500
all 61501
= 7673 127
imp 61503 89
all 61504
imp 61505 89
+ 60802 1
= 61507 163
imp 61508 89
all 61509
imp 61510 89
imp 123 61511
imp 61506 61512
all 61513
all 61514
spec 172 142 6562
spec 61515 142 61516
spec 61502 1 61517
spec 61494 5 61518
spec 107 142 6562
mp 48099 61519 61520
mp 219 61521 44701
mp 61462 61488 61522
= 905 127
= 17451 1
imp 61525 61471
spec 125 905 6562
spec 61526 127 61527
mp 61524 61528 6562
mp 61458 61523 61529
mp 61427 61454 61530
mp 61309 61423 61531
mp 58922 6562 61532
intro 61533
= 3456 142
imp 61535 89
all 61536
imp 61537 89
spec 61536 1 6562
= 59247 1746
= 45398 9302
= 3454 142
imp 61541 61542
= 51521 13
= 49202 5
imp 61544 61545
all 61546
spec 46 874 6562
spec 61547 127 61548
spec 61543 142 61549
= 3455 1
+ 17451 874
+ 42927 3454
= 61553 1
* 394 25
* 542 150
= 61556 1
= 61556 3456
refl 61555
law 61559
subst 61558 25 5 6562 61560
subst 61557 872 1746 6562 61561
= 1 61556
* 542 128
+ 42927 3456
= 61564 61565
spec 51333 17 51334
spec 61566 1 61567
subst 61563 61555 61552 61568 61560
subst 61554 61555 1746 61562 61569
= 3455 45398
= 1 42927
refl 17451
law 61573
subst 61572 17451 142 6562 61574
refl 59247
law 61576
subst 61571 142 17451 61575 61577
subst 61551 61552 1746 61570 61578
mp 61540 61550 61579
mp 58919 61539 61580
intro 61581
mp 61538 6562 61582
intro 61583
gen 61584
mp 122 6562 61585
intro 61586
dne 61587
mp 58922 6562 61588
intro 61589
mp 215 61534 61590
intro 61591
dne 61592
mp 58922 6562 61593
intro 61594
gen 61595
mp 61304 6562 61596
intro 61597
dne 61598
mp 43433 6562 61599
intro 61600
gen 61601
mp 271 6562 61602
intro 61603
dne 61604
intro 61605
intro 61606
gen 61607
gen 61608
gen 61609
mp 850 61301 61610
intro 61611
mp 821 6562 6562
intro 61613
intro 61614
mp 823 6562 61615
intro 61616
dne 61617
mp 820 61618 7488
intro 61619
dne 61620
mp 298 6562 61621
mp 823 6562 60296
intro 61623
dne 61624
mp 446 6562 61625
imp 527 446
imp 398 61627
all 61628
imp 61629 89
imp 56283 61630
imp 61631 89
imp 61632 89
imp 58414 61633
mp 61632 6562 6562
intro 61635
intro 61636
mp 61634 6562 61637
intro 61638
dne 61639
mp 61629 6562 6562
intro 61641
intro 61642
mp 61631 61640 61643
intro 61644
dne 61645
spec 61628 1 61646
mp 527 61647 6562
mp 446 61648 6562
intro 61649
intro 61650
gen 61651
mp 827 61626 61652
intro 61653
mp 830 61622 61654
intro 61655
intro 61656
gen 61657
gen 61658
gen 61659
mp 837 61612 61660
intro 61661
imp 790 89
all 61663
imp 61664 89
imp 59458 89
all 61666
imp 61667 89
spec 61666 1 6562
imp 974 59458
imp 1015 59483
all 61671
imp 59574 59509
all 61673
all 61674
spec 794 127 6562
spec 61675 17 61676
spec 61672 5 61677
spec 61670 1 61678
mp 766 61679 6562
mp 790 61669 61680
intro 61681
mp 61668 6562 61682
intro 61683
gen 61684
mp 768 6562 61685
intro 61686
dne 61687
mp 61665 6562 61688
intro 61689
gen 61690
mp 771 60055 61691
intro 61692
dne 61693
mp 813 6562 61694
intro 61695
= 5 5
imp 206 61697
+ 59 17
= 61699 17
imp 61700 89
all 61701
imp 61702 89
imp 61703 89
imp 201 61704
imp 61705 89
imp 259 61706
imp 61707 89
imp 61698 61708
imp 61709 89
spec 811 5 6562
intro 9788
mp 61698 6562 61712
mp 61707 61713 60114
intro 61714
mp 61710 61711 61715
intro 61716
mp 813 6562 61717
intro 61718
mp 207 61696 61719
intro 61720
dne 61721
gen 61722
gen 61723
mp 815 61662 61724
intro 61725
mp 778 6562 60143
mp 453 6562 60137
spec 781 5 6562
mp 765 6562 59589
intro 61730
dne 61731
mp 763 61729 61732
intro 61733
mp 783 61728 61734
intro 61735
intro 61736
mp 787 61727 61737
intro 61738
intro 61739
gen 61740
gen 61741
gen 61742
gen 61743
mp 795 61726 61744
intro 61745
spec 367 1 6562
mp 259 61747 6562
imp 59373 89
all 61749
imp 61750 89
imp 59386 89
all 61752
imp 61753 89
subst 797 5 208 6562 9788
+ 2313 5
= 61756 142
imp 61757 89
all 61758
imp 61759 89
imp 61760 89
imp 54906 61761
imp 61762 89
imp 61763 89
all 61764
spec 330 1 6562
spec 329 17 61766
+ 6514 1
= 61768 394
imp 61769 89
imp 48247 61770
imp 61771 89
imp 61772 89
all 61773
imp 61774 89
imp 61775 89
all 61776
imp 61777 89
= 7 593
imp 61779 89
all 61780
imp 61781 89
+ 598 1
= 61783 542
imp 61784 89
imp 61782 61785
imp 61786 89
imp 61787 89
all 61788
imp 61789 89
imp 61790 89
all 61791
imp 61792 89
spec 61791 1 6562
imp 616 61758
imp 61795 89
spec 61773 5 6562
mp 616 6562 6562
mp 61757 61798 6562
intro 61799
mp 61796 61797 61800
intro 61801
mp 61775 61794 61802
intro 61803
mp 61793 6562 61804
intro 61805
gen 61806
mp 61759 6562 61807
intro 61808
dne 61809
intro 61810
mp 61760 6562 6562
intro 61812
intro 61813
mp 61762 6562 61814
intro 61815
dne 61816
mp 61760 61811 61817
intro 61818
mp 54906 6562 6562
intro 61820
intro 61821
mp 61762 6562 61822
intro 61823
dne 61824
mp 54906 61819 61825
intro 61826
mp 61763 61827 6562
mp 61778 6562 61828
intro 61829
gen 61830
mp 61765 61767 61831
intro 61832
dne 61833
subst 61754 208 5 61755 61834
mp 61751 6562 61835
intro 61836
gen 61837
mp 211 61748 61838
intro 61839
dne 61840
intro 61841
gen 61842
gen 61843
mp 775 61746 61844
intro 61845
mp 102 6562 58705
mp 92 6562 56347
gen 55041
mp 754 61848 61849
intro 61850
mp 757 61847 61851
intro 61852
gen 61853
mp 761 61846 61854
intro 61855
spec 228 0 44737
mp 749 61857 6562
mp 112 61858 47195
intro 61859
gen 61860
mp 751 61856 61861
intro 61862
imp 393 298
imp 259 61864
all 61865
+ 42614 1
= 61867 5
imp 61868 89
all 61869
imp 61870 89
imp 61871 89
imp 61866 61872
imp 61873 89
imp 61874 89
imp 259 61875
imp 61876 89
imp 61877 89
all 61878
+ 2676 1
= 61880 5
imp 61881 89
all 61882
imp 61883 89
imp 61884 89
imp 301 61885
imp 61886 89
imp 61887 89
imp 259 61888
imp 61889 89
imp 61890 89
all 61891
imp 61892 89
spec 311 128 6562
spec 61893 5 61894
imp 1549 355
imp 1657 61896
all 61897
all 61898
imp 61899 89
imp 2335 61900
imp 61901 89
imp 61902 89
all 61903
imp 61904 89
imp 61905 89
all 61906
imp 61907 89
imp 729 680
imp 713 61909
all 61910
all 61911
imp 61912 89
all 61913
imp 47646 298
imp 259 61915
all 61916
imp 1549 680
imp 1657 61918
all 61919
all 61920
imp 61921 89
all 61922
imp 61923 89
imp 6798 61924
imp 61917 61925
imp 259 61926
imp 54054 680
imp 541 61928
all 61929
all 61930
imp 61931 89
all 61932
imp 61933 89
imp 21501 61934
imp 301 61935
imp 259 61936
all 61937
= 1970 551
imp 61939 89
all 61940
imp 61941 89
imp 61942 89
imp 548 61943
imp 61944 89
imp 61945 680
imp 541 61946
all 61947
all 61948
imp 61949 89
all 61950
imp 61951 89
imp 13202 61952
imp 301 61953
imp 259 61954
all 61955
all 61956
spec 693 142 6562
spec 61957 127 61958
spec 61938 17 61959
spec 61927 1 61960
mp 259 61961 6562
mp 61866 61962 6562
= 3287 42614
imp 61964 89
all 61965
imp 61966 89
= 2039 2676
imp 61968 89
all 61969
imp 61970 89
imp 61884 6798
imp 61971 61972
imp 123 21501
imp 42613 61974
all 61975
spec 140 142 6562
spec 61976 41791 61977
spec 61973 1 61978
= 41791 41791
spec 61965 5 6562
refl 41791
law 61982
mp 61980 61981 61983
intro 61984
mp 61967 61979 61985
mp 61871 61986 6562
mp 9383 61963 61987
imp 54054 355
imp 1839 61989
all 61990
all 61991
imp 61992 89
imp 6121 61993
imp 61994 89
imp 61995 89
all 61996
imp 61997 89
imp 61998 89
all 61999
imp 62000 89
= 592 53619
imp 62002 89
all 62003
imp 62004 89
* 1 53619
+ 62006 142
= 5 62007
imp 62008 89
all 62009
imp 62010 89
imp 62011 89
imp 62005 62012
imp 62013 89
= 142 53721
imp 62015 89
all 62016
imp 62017 89
imp 62018 89
imp 53719 62019
imp 62020 89
= 127 53721
imp 62022 89
all 62023
imp 62024 89
imp 62025 89
imp 53719 62026
imp 62027 89
imp 62021 62028
imp 1657 62029
all 62030
all 62031
imp 62032 89
imp 62014 62033
imp 62034 89
imp 62035 89
all 62036
imp 47646 446
imp 259 62038
all 62039
imp 10275 527
imp 259 62041
all 62042
* 1606 142
s 62044
= 184 62045
imp 62046 89
all 62047
imp 62048 89
* 1 62045
+ 62050 17
= 5 62051
imp 62052 89
all 62053
imp 62054 89
imp 62055 89
imp 62049 62056
imp 62057 89
= 394 551
imp 62059 89
all 62060
imp 62061 89
imp 62062 89
imp 548 62063
imp 62064 89
imp 62065 565
imp 1839 62066
all 62067
all 62068
imp 62069 89
imp 62058 62070
imp 62071 89
imp 62072 89
all 62073
imp 62074 89
imp 294 62075
imp 62043 62076
imp 523 62077
imp 294 398
imp 259 62079
all 62080
= 5 13328
imp 62082 89
all 62083
imp 62084 89
imp 62085 89
imp 13327 62086
imp 62087 89
= 542 722
imp 62089 89
all 62090
imp 62091 89
imp 62092 89
imp 719 62093
imp 62094 89
= 127 722
imp 62096 89
all 62097
imp 62098 89
imp 62099 89
imp 719 62100
imp 62101 89
imp 62095 62102
imp 541 62103
all 62104
all 62105
imp 62106 89
imp 62088 62107
imp 62108 89
imp 62109 89
all 62110
imp 62111 89
imp 393 62112
imp 62081 62113
imp 389 62114
all 62115
spec 581 1 6562
spec 580 5 62117
spec 62116 127 62118
spec 62078 17 62119
mp 255 62120 6562
mp 62040 62121 6562
= 61880 17
imp 62123 89
all 62124
imp 62125 89
= 128 2676
imp 62127 89
all 62128
imp 62129 89
= 143 47750
imp 62131 89
all 62132
imp 62133 89
+ 47750 1
= 62135 5
imp 62136 89
all 62137
imp 62138 89
imp 62139 665
imp 62134 62140
spec 58074 42614 58075
spec 62141 5 62142
= 45209 42614
spec 62128 394 6562
spec 60882 394 60883
mp 62144 62145 62146
intro 62147
mp 62130 62143 62148
mp 62126 62149 6562
mp 132 62122 62150
imp 54077 355
imp 1804 62152
all 62153
all 62154
imp 62155 89
imp 8199 62156
imp 62157 89
imp 62158 89
all 62159
imp 62160 89
imp 62161 89
all 62162
imp 62163 89
spec 62162 1 6562
imp 1549 62028
imp 1657 62166
all 62167
all 62168
imp 62169 89
imp 62014 62170
imp 62171 89
spec 61996 17 6562
mp 62014 6562 6562
= 394 53990
imp 62175 89
all 62176
imp 62177 89
imp 62178 89
imp 53988 62179
imp 62180 89
= 142 53990
imp 62182 89
all 62183
imp 62184 89
imp 62185 89
imp 53988 62186
imp 62187 89
imp 62181 62188
imp 7350 62189
= 394 722
imp 62191 89
all 62192
imp 62193 89
imp 62194 89
imp 719 62195
imp 62196 89
imp 62095 62197
imp 1804 62198
all 62199
spec 62200 5 6562
spec 62190 1 62201
mp 1657 62202 6562
* 313 1540
s 62204
= 7 62205
imp 62206 89
all 62207
imp 62208 89
* 1 62205
+ 62210 5
= 1748 62211
imp 62212 89
all 62213
imp 62214 89
imp 62215 89
imp 62209 62216
imp 62217 89
imp 62218 62181
imp 7350 62219
imp 54077 62095
imp 1804 62221
all 62222
spec 62223 5 6562
spec 62220 1 62224
mp 1657 62225 6562
mp 1549 62226 6562
mp 62021 62203 62227
intro 62228
intro 62229
gen 62230
gen 62231
mp 62169 62174 62232
intro 62233
mp 62172 62173 62234
intro 62235
mp 61998 62165 62236
intro 62237
intro 62238
mp 62032 6562 6562
intro 62240
intro 62241
mp 62034 6562 62242
intro 62243
dne 62244
mp 62032 62239 62245
intro 62246
intro 62174
intro 62248
mp 62034 6562 62249
intro 62250
dne 62251
mp 62014 62247 62252
intro 62253
mp 62035 62254 6562
mp 62164 6562 62255
intro 62256
gen 62257
mp 62037 62151 62258
intro 62259
dne 62260
mp 62001 6562 62261
intro 62262
gen 62263
mp 61914 61988 62264
intro 62265
dne 62266
intro 62267
mp 61871 6562 6562
intro 62269
intro 62270
mp 61873 6562 62271
intro 62272
dne 62273
mp 61871 62268 62274
intro 62275
mp 61866 6562 6562
intro 62277
intro 62278
mp 61873 6562 62279
intro 62280
dne 62281
mp 61866 62276 62282
intro 62283
mp 61874 6562 6562
intro 62285
intro 62286
mp 61876 6562 62287
intro 62288
dne 62289
mp 61874 62284 62290
intro 62291
mp 259 6562 6562
intro 62293
intro 62294
mp 61876 6562 62295
intro 62296
dne 62297
mp 259 62292 62298
intro 62299
mp 61877 62300 6562
mp 61908 6562 62301
intro 62302
gen 62303
mp 61879 61895 62304
intro 62305
dne 62306
gen 62307
gen 62308
gen 62309
gen 62310
mp 746 61863 62311
intro 62312
imp 729 62028
imp 1060 62314
all 62315
all 62316
imp 62317 89
all 62318
imp 62319 89
imp 294 62320
all 62321
spec 62321 5 6562
mp 42342 62323 42511
intro 62324
= 184 591
imp 62326 89
all 62327
imp 62328 89
imp 62329 62314
all 62330
all 62331
imp 62332 89
all 62333
imp 62334 89
imp 453 62335
imp 62321 62336
all 62337
imp 1497 681
all 62339
all 62340
imp 62341 89
all 62342
imp 62343 89
imp 6781 62344
ind 62321
= 0 348
imp 62347 89
all 62348
imp 62349 89
imp 62350 89
imp 337 62351
imp 62352 89
imp 53728 62353
imp 1497 62354
all 62355
all 62356
spec 62342 0 6562
mp 62357 62358 54691
intro 62359
intro 62360
mp 62345 62346 62361
mp 294 6562 6562
imp 1549 565
imp 44330 62364
all 62365
all 62366
imp 62367 89
all 62368
imp 62369 89
imp 53997 89
all 62371
imp 729 89
all 62373
imp 62374 89
= 1540 348
imp 62376 89
all 62377
imp 62378 89
imp 62379 89
imp 337 62380
imp 62381 89
imp 62382 89
all 62383
imp 62384 89
all 62385
spec 365 394 6562
spec 62386 142 62387
spec 62375 5 62388
imp 54054 62102
imp 1610 62390
all 62391
all 62392
imp 62393 89
all 62394
imp 62395 89
* 591 394
s 62397
= 184 62398
imp 62399 89
all 62400
imp 62401 89
* 1 62398
+ 62403 17
= 5 62404
imp 62405 89
all 62406
imp 62407 89
imp 62408 89
imp 62402 62409
imp 62410 89
imp 62197 62102
imp 713 62412
all 62413
all 62414
imp 62415 89
imp 62411 62416
imp 62417 89
imp 62418 89
all 62419
imp 47646 1127
imp 259 62421
all 62422
* 593 542
s 62424
= 184 62425
imp 62426 89
all 62427
imp 62428 89
* 1 62425
+ 62430 17
= 5 62431
imp 62432 89
all 62433
imp 62434 89
imp 62435 89
imp 62429 62436
imp 62437 89
= 542 1542
imp 62439 89
all 62440
imp 62441 89
imp 62442 89
imp 1539 62443
imp 62444 89
= 127 1542
imp 62446 89
all 62447
imp 62448 89
imp 62449 89
imp 1539 62450
imp 62451 89
imp 62445 62452
imp 1657 62453
all 62454
all 62455
imp 62456 89
imp 62438 62457
imp 62458 89
imp 62459 89
all 62460
imp 62461 89
imp 47646 62462
imp 62423 62463
imp 3285 62464
imp 294 4262
imp 259 62466
all 62467
= 5 56007
imp 62469 89
all 62470
imp 62471 89
imp 62472 89
imp 56006 62473
imp 62474 89
= 549 54047
imp 62476 89
all 62477
imp 62478 89
imp 62479 89
imp 54045 62480
imp 62481 89
= 127 54047
imp 62483 89
all 62484
imp 62485 89
imp 62486 89
imp 54045 62487
imp 62488 89
imp 62482 62489
imp 541 62490
all 62491
all 62492
imp 62493 89
imp 62475 62494
imp 62495 89
imp 62496 89
all 62497
imp 62498 89
imp 10275 62499
imp 62468 62500
imp 4495 62501
all 62502
= 720 551
imp 62504 89
all 62505
imp 62506 89
imp 62507 89
imp 548 62508
imp 62509 89
imp 62510 565
imp 541 62511
all 62512
all 62513
imp 62514 89
imp 537 62515
imp 62516 89
imp 62517 89
all 62518
imp 62519 89
imp 294 62520
imp 530 62521
imp 523 62522
all 62523
all 62524
spec 581 5 6562
spec 62525 127 62526
spec 62503 17 62527
spec 62465 1 62528
mp 389 62529 6562
imp 9174 1127
imp 259 62531
spec 62532 1 6562
mp 259 62533 6562
imp 9383 123
imp 6424 62535
spec 140 1 6562
spec 139 127 62537
spec 62536 394 62538
mp 393 62539 6562
mp 3235 62540 6562
mp 10275 62534 62541
intro 62542
intro 62543
gen 62544
mp 401 62530 62545
= 7209 142
imp 62547 89
all 62548
imp 62549 89
imp 13202 123
imp 7005 62551
spec 139 542 62537
spec 62552 127 62553
* 591 549
s 62555
= 7 62556
imp 62557 89
all 62558
imp 62559 89
* 1 62556
+ 62561 5
= 720 62562
imp 62563 89
all 62564
imp 62565 89
imp 62566 89
imp 62560 62567
imp 62568 89
imp 62569 22482
imp 1549 21470
all 62571
= 8 1748
imp 62573 89
all 62574
imp 62575 89
imp 55995 62576
all 62577
all 62578
spec 586 542 6562
spec 62579 394 62580
spec 62572 17 62581
spec 62570 1 62582
mp 53997 62583 6562
mp 9174 62554 62584
mp 62550 62585 6562
mp 393 62546 62586
imp 54077 62452
imp 6052 62588
all 62589
all 62590
imp 62591 89
all 62592
imp 62593 89
spec 62592 1 6562
= 5 394
imp 62596 89
= 542 56108
imp 62598 89
all 62599
imp 62600 89
imp 62601 89
imp 56107 62602
imp 62603 89
= 142 56108
imp 62605 89
all 62606
imp 62607 89
imp 62608 89
imp 56107 62609
imp 62610 89
imp 62604 62611
imp 42609 62612
= 394 54047
imp 62614 89
all 62615
imp 62616 89
imp 62617 89
imp 54045 62618
imp 62619 89
imp 62482 62620
imp 1839 62621
all 62622
spec 62623 5 6562
spec 62613 1 62624
mp 713 62625 6562
* 313 1748
s 62627
= 7 62628
imp 62629 89
all 62630
imp 62631 89
* 1 62628
+ 62633 5
= 1970 62634
imp 62635 89
all 62636
imp 62637 89
imp 62638 89
imp 62632 62639
imp 62640 89
imp 62641 62604
imp 42609 62642
imp 54101 62482
imp 1839 62644
all 62645
spec 62646 5 6562
spec 62643 1 62647
mp 713 62648 6562
mp 54054 62649 6562
mp 62197 62626 62650
intro 62651
spec 54192 394 54193
spec 54199 394 54200
mp 1610 62654 6562
mp 7559 62653 62655
mp 62597 62656 6562
mp 713 62652 62657
mp 62102 6562 62658
intro 62659
* 6 720
s 62661
= 184 62662
imp 62663 89
all 62664
imp 62665 89
* 1 62662
+ 62667 17
= 142 62668
imp 62669 89
all 62670
imp 62671 89
imp 62672 89
imp 62666 62673
imp 62674 89
subst 797 5 394 6562 9788
* 1606 1540
s 62677
= 7 62678
imp 62679 89
all 62680
imp 62681 89
* 1 62678
+ 62683 5
= 1748 62684
imp 62685 89
all 62686
imp 62687 89
imp 62688 89
imp 62682 62689
imp 62690 89
* 1808 720
s 62692
= 7 62693
imp 62694 89
all 62695
imp 62696 89
* 1 62693
+ 62698 5
= 142 62699
imp 62700 89
all 62701
imp 62702 89
imp 62703 89
imp 62697 62704
imp 62705 89
= 592 62678
imp 62707 89
all 62708
imp 62709 89
+ 62683 142
= 1748 62711
imp 62712 89
all 62713
imp 62714 89
imp 62715 89
imp 62710 62716
imp 62717 89
* 1808 1748
s 62719
= 1772 62720
imp 62721 89
all 62722
imp 62723 89
* 1 62720
+ 62725 394
= 1970 62726
imp 62727 89
all 62728
imp 62729 89
imp 62730 89
imp 62724 62731
imp 62732 89
= 7 62720
imp 62734 89
all 62735
imp 62736 89
+ 62725 5
= 1970 62738
imp 62739 89
all 62740
imp 62741 89
imp 62742 89
imp 62737 62743
imp 62744 89
imp 62745 9495
imp 62733 62746
* 1773 1970
s 62748
= 184 62749
imp 62750 89
all 62751
imp 62752 89
* 1 62749
+ 62754 17
= 2091 62755
imp 62756 89
all 62757
imp 62758 89
imp 62759 89
imp 62753 62760
imp 62761 89
= 7 62749
imp 62763 89
all 62764
imp 62765 89
+ 62754 5
= 2091 62767
imp 62768 89
all 62769
imp 62770 89
imp 62771 89
imp 62766 62772
imp 62773 89
imp 62774 119
imp 62762 62775
all 62776
* 313 2091
s 62778
= 184 62779
imp 62780 89
all 62781
imp 62782 89
* 1 62779
+ 62784 17
= 2054 62785
imp 62786 89
all 62787
imp 62788 89
imp 62789 89
imp 62783 62790
imp 62791 89
= 7 62779
imp 62793 89
all 62794
imp 62795 89
+ 62784 5
= 2054 62797
imp 62798 89
all 62799
imp 62800 89
imp 62801 89
imp 62796 62802
imp 62803 89
imp 62804 119
imp 62792 62805
all 62806
all 62807
= 2083 492
imp 62809 89
all 62810
imp 62811 89
imp 62812 89
imp 490 62813
imp 62814 89
= 2083 647
imp 62816 89
all 62817
imp 62818 89
imp 62819 89
imp 646 62820
imp 62821 89
imp 62822 119
imp 62815 62823
all 62824
all 62825
all 62826
spec 660 1540 6562
spec 62827 720 62828
spec 62808 394 62829
spec 62777 127 62830
spec 62747 1 62831
mp 62718 62832 6562
mp 62691 62833 6562
subst 62706 127 1 62834 6562
intro 62835
* 6 1748
s 62837
= 184 62838
imp 62839 89
all 62840
imp 62841 89
* 1 62838
+ 62843 17
= 1970 62844
imp 62845 89
all 62846
imp 62847 89
imp 62848 89
imp 62842 62849
imp 62850 89
subst 4263 394 5 62676 7892
subst 62851 5 394 62852 6562
mp 62691 62836 62853
subst 62675 394 5 62676 62854
mp 62102 6562 62855
intro 62856
mp 62597 62660 62857
intro 62858
dne 62859
intro 62860
intro 62861
gen 62862
gen 62863
mp 62393 62595 62864
intro 62865
intro 62866
mp 62415 6562 6562
intro 62868
intro 62869
mp 62417 6562 62870
intro 62871
dne 62872
mp 62415 62867 62873
intro 62874
mp 62411 6562 6562
intro 62876
intro 62877
mp 62417 6562 62878
intro 62879
dne 62880
mp 62411 62875 62881
intro 62882
mp 62418 62883 6562
mp 62594 6562 62884
intro 62885
gen 62886
mp 62420 62587 62887
intro 62888
dne 62889
mp 62396 6562 62890
intro 62891
gen 62892
mp 62372 62389 62893
intro 62894
dne 62895
mp 62370 6562 62896
intro 62897
gen 62898
mp 62319 62363 62899
intro 62900
dne 62901
intro 62902
imp 201 123
imp 42488 62904
spec 139 208 62537
spec 62905 17 62906
spec 117 1 6562
mp 117 62907 62908
mp 453 62909 6562
mp 294 62903 62910
intro 62911
intro 62912
gen 62913
mp 62338 62362 62914
mp 62322 62325 62915
intro 62916
intro 62917
intro 62918
gen 62919
gen 62920
gen 62921
gen 62922
mp 694 62313 62923
intro 62924
+ 500 5
= 62926 394
imp 62927 89
all 62928
imp 62929 89
imp 62930 89
imp 646 62931
imp 62932 89
+ 500 17
= 62934 394
imp 62935 89
all 62936
imp 62937 89
imp 62938 89
imp 490 62939
imp 62940 89
= 695 62398
imp 62942 89
all 62943
imp 62944 89
* 62398 1
+ 62946 127
= 62947 542
imp 62948 89
all 62949
imp 62950 89
imp 62951 89
imp 62945 62952
imp 62953 89
= 7 62398
imp 62955 89
all 62956
imp 62957 89
+ 62946 5
= 62959 542
imp 62960 89
all 62961
imp 62962 89
imp 62963 89
imp 62958 62964
imp 62965 89
imp 62966 1017
imp 62954 62967
* 62425 1
+ 62969 17
= 62970 549
imp 62971 89
all 62972
imp 62973 89
imp 62974 89
imp 62429 62975
imp 62976 89
= 7 62425
imp 62978 89
all 62979
imp 62980 89
+ 62969 5
= 62982 549
imp 62983 89
all 62984
imp 62985 89
imp 62986 89
imp 62981 62987
imp 62988 89
imp 62989 119
imp 62977 62990
all 62991
= 617 720
imp 62993 89
all 62994
imp 62995 89
imp 62996 89
imp 616 62997
imp 62998 89
= 319 720
imp 63000 89
all 63001
imp 63002 89
imp 63003 89
imp 317 63004
imp 63005 89
imp 63006 119
imp 62999 63007
all 63008
all 63009
spec 636 142 6562
spec 63010 332 63011
spec 62992 5 63012
spec 62968 1 63013
+ 62403 5
= 542 63015
imp 63016 89
all 63017
imp 63018 89
imp 63019 89
imp 62958 63020
imp 63021 89
imp 63022 62966
* 544 1
+ 63024 5
= 63025 549
imp 63026 89
all 63027
imp 63028 89
imp 63029 89
imp 548 63030
imp 63031 89
imp 558 63032
all 63033
= 720 348
imp 63035 89
all 63036
imp 63037 89
imp 63038 89
imp 337 63039
imp 63040 89
= 339 720
imp 63042 89
all 63043
imp 63044 89
imp 63045 89
imp 337 63046
imp 63047 89
imp 63041 63048
all 63049
all 63050
spec 641 142 6562
spec 63051 127 63052
spec 63034 17 63053
spec 63023 5 63054
mp 499 63055 6562
mp 62941 63014 63056
spec 63023 1 63054
mp 654 63058 6562
mp 62933 63057 63059
intro 63060
intro 63061
gen 63062
gen 63063
gen 63064
gen 63065
gen 63066
mp 661 62925 63067
intro 63068
mp 337 6562 6562
intro 63070
intro 63071
mp 354 6562 63072
intro 63073
dne 63074
mp 337 6562 63075
mp 352 6562 6562
intro 63077
intro 63078
mp 354 6562 63079
intro 63080
dne 63081
spec 62936 1 6562
* 458 5
+ 63084 17
= 63085 1
subst 3617 142 348 6562 7461
= 63085 42
= 500 491
spec 66 333 6562
spec 63089 1 63090
refl 339
law 63092
subst 63088 338 347 63091 63093
subst 63086 348 142 63087 63094
mp 340 63083 63095
intro 63096
mp 62938 6562 63097
intro 63098
gen 63099
mp 351 63082 63100
intro 63101
dne 63102
mp 343 63076 63103
intro 63104
intro 63105
gen 63106
gen 63107
gen 63108
gen 63109
mp 642 63069 63110
intro 63111
imp 603 89
all 63113
+ 598 17
= 599 63115
= 9302 45426
imp 63117 48620
spec 52790 17 52791
spec 63118 598 63119
+ 13016 142
= 63121 1
+ 49434 127
+ 13016 127
= 63123 63124
= 695 593
imp 63126 89
all 63127
imp 63128 89
+ 1677 127
= 63130 542
+ 49434 142
= 63132 542
imp 63133 219
imp 63131 63134
imp 5392 63135
+ 1843 142
= 63137 549
+ 50519 394
= 63139 549
imp 63140 219
imp 63138 63141
imp 47498 63142
all 63143
= 3088 1773
imp 63145 89
all 63146
imp 63147 89
+ 1809 394
= 63149 720
+ 50364 17
= 63151 720
imp 63152 219
imp 63150 63153
imp 63148 63154
all 63155
all 63156
+ 1774 127
= 63158 1540
* 1773 1
+ 63160 17
= 63161 1540
imp 63162 219
imp 63159 63163
imp 47964 63164
all 63165
all 63166
all 63167
all 59896
spec 611 394 6562
spec 63169 142 63170
spec 63168 17 63171
spec 63157 127 63172
spec 63144 1 63173
spec 63136 5 63174
mp 63129 63175 6562
mp 603 63176 6562
mp 600 63177 6562
mp 123 44646 63178
= 63121 542
= 63123 542
imp 63181 294
imp 63180 63182
imp 45502 63183
+ 1843 394
= 63185 549
+ 50519 142
= 63187 549
imp 63188 219
imp 63186 63189
imp 45588 63190
all 63191
+ 1809 542
= 63193 720
imp 63194 63153
imp 47875 63195
all 63196
all 63197
spec 63168 127 63171
spec 63198 17 63199
spec 63192 5 63200
spec 63184 1 63201
mp 597 63202 6562
mp 600 63203 6562
mp 603 63204 6562
mp 219 63179 63205
subst 797 5 1 63206 9788
subst 1243 1 5 63207 9498
refl 63115
law 63209
subst 63125 5 1 63208 63210
= 1 63130
refl 602
law 63213
subst 63212 602 394 6562 63214
subst 7202 602 63115 63211 63215
subst 63122 394 63115 63216 6562
mp 63116 63120 63217
mp 12893 6562 63218
intro 63219
gen 63220
mp 63114 6562 63221
intro 63222
dne 63223
mp 37 6562 63224
intro 63225
gen 63226
mp 620 6562 63227
intro 63228
dne 63229
intro 63230
mp 628 6562 6562
intro 63232
intro 63233
mp 630 6562 63234
intro 63235
dne 63236
mp 628 63231 63237
intro 63238
mp 317 6562 6562
intro 63240
intro 63241
mp 630 6562 63242
intro 63243
dne 63244
mp 317 63239 63245
intro 63246
mp 631 63247 6562
intro 63248
mp 621 6562 6562
intro 63250
intro 63251
mp 623 6562 63252
intro 63253
dne 63254
mp 621 63249 63255
intro 63256
intro 61798
intro 63258
mp 623 6562 63259
intro 63260
dne 63261
mp 616 63257 63262
intro 63263
mp 624 63264 6562
intro 63265
intro 63266
gen 63267
gen 63268
gen 63269
gen 63270
mp 637 63112 63271
intro 63272
s 63121
+ 63274 1
= 63275 63121
imp 63276 89
all 63277
imp 63278 89
spec 196 599 6562
+ 63130 1
= 63281 63121
imp 63282 89
all 63283
imp 63284 89
= 63275 63130
imp 63286 89
all 63287
imp 63288 89
+ 13373 394
s 63290
+ 63291 1
+ 50140 142
= 63292 63293
imp 63294 89
all 63295
imp 63296 89
+ 63293 1
= 63298 5
imp 63299 89
all 63300
imp 63301 89
= 63292 5
imp 63303 89
all 63304
imp 63305 89
imp 63302 63306
imp 63297 63307
* 1808 142
+ 63309 542
s 63310
+ 63311 1
= 63312 17
imp 63313 89
all 63314
imp 63315 89
= 63312 5
imp 63317 89
all 63318
imp 63319 89
imp 123 63320
imp 63316 63321
all 63322
s 599
spec 140 63324 6562
spec 63323 602 63325
spec 63308 599 63326
+ 13016 593
+ 63328 1
= 63329 63130
imp 63330 89
all 63331
imp 63332 89
= 63275 63328
imp 63334 89
all 63335
imp 63336 89
+ 13373 1606
= 63292 63338
imp 63339 89
all 63340
imp 63341 89
+ 63338 1
= 63343 5
imp 63344 89
all 63345
imp 63346 89
imp 63347 63306
imp 63342 63348
+ 598 591
spec 63323 63350 63325
spec 63349 602 63351
+ 13016 591
+ 63353 1
= 63354 63328
imp 63355 89
all 63356
imp 63357 89
= 63275 63353
imp 63359 89
all 63360
imp 63361 89
+ 13373 593
= 63292 63363
imp 63364 89
all 63365
imp 63366 89
+ 63363 1
= 63368 5
imp 63369 89
all 63370
imp 63371 89
imp 63372 63306
imp 63367 63373
+ 598 313
spec 63323 63375 63325
spec 63374 63350 63376
= 63324 63375
= 63274 1
imp 63379 63306
spec 125 63324 6562
spec 63380 63375 63381
= 1 63353
addS 598 127
law 63384
refl 63375
law 63386
subst 63383 63375 63324 63385 63387
mp 63378 63382 63388
mp 63362 63377 63389
= 56665 13016
imp 63391 89
all 63392
imp 63393 89
+ 13373 1
= 63395 13373
imp 63396 89
all 63397
imp 63398 89
+ 13373 5
= 63368 63400
imp 63401 89
all 63402
imp 63403 89
imp 9279 63404
imp 63399 63405
+ 63309 1
= 63407 63309
imp 63408 89
all 63409
imp 63410 89
+ 63309 17
+ 63412 1
+ 63309 5
= 63413 63414
imp 63415 89
all 63416
imp 63417 89
imp 123 63418
imp 63411 63419
all 63420
+ 54363 1
= 63422 127
imp 63423 89
all 63424
imp 63425 89
+ 54363 17
+ 63427 1
= 63428 150
imp 63429 89
all 63430
imp 63431 89
imp 123 63432
imp 63426 63433
all 63434
all 63435
spec 159 598 6562
spec 63436 598 63437
spec 63421 313 63438
spec 63406 591 63439
spec 107 598 6562
mp 63394 63440 63441
mp 597 63442 6562
mp 63358 63390 63443
mp 63337 63352 63444
+ 1677 1
= 63446 63130
imp 63447 89
all 63448
imp 63449 89
= 63329 1677
imp 63451 89
all 63452
imp 63453 89
= 63343 50140
imp 63455 89
all 63456
imp 63457 89
= 56673 5
imp 63459 89
all 63460
imp 63461 89
imp 63462 63347
imp 63458 63463
+ 63309 1808
+ 63465 1
= 63466 17
imp 63467 89
all 63468
imp 63469 89
= 63466 5
imp 63471 89
all 63472
imp 63473 89
imp 123 63474
imp 63470 63475
all 63476
spec 140 63350 6562
spec 63477 601 63478
spec 63464 602 63479
* 593 183
+ 63481 1
= 63482 1677
imp 63483 89
all 63484
imp 63485 89
= 63329 63481
imp 63487 89
all 63488
imp 63489 89
* 1606 313
= 63343 63491
imp 63492 89
all 63493
imp 63494 89
+ 63491 1
= 63496 5
imp 63497 89
all 63498
imp 63499 89
imp 63500 63347
imp 63495 63501
* 591 6
spec 63477 63503 63478
spec 63502 601 63504
= 63350 63503
= 63328 1
imp 63507 63347
spec 125 63350 6562
spec 63508 63503 63509
= 1 63481
mulS 591 5
law 63512
refl 63503
law 63514
subst 63511 63503 63350 63513 63515
mp 63506 63510 63516
mp 63490 63505 63517
= 63496 1843
imp 63519 89
all 63520
imp 63521 89
imp 13206 63522
imp 13372 63523
= 2032 1808
imp 63525 89
all 63526
imp 63527 89
= 57560 1809
imp 63529 89
all 63530
imp 63531 89
imp 123 63532
imp 63528 63533
all 63534
* 1773 17
+ 63536 1
= 63537 163
imp 63538 89
all 63539
imp 63540 89
imp 123 63541
imp 7354 63542
all 63543
all 63544
spec 172 591 6562
spec 63545 591 63546
spec 63535 6 63547
spec 63524 1 63548
mp 13368 63549 13406
mp 201 63550 6562
mp 63486 63518 63551
mp 63454 63480 63552
= 602 602
spec 63448 17 6562
mp 63554 63555 63214
intro 63556
mp 63450 63553 63557
mp 63333 63445 63558
mp 63289 63327 63559
= 602 599
= 63130 1
imp 63562 63302
spec 125 602 6562
spec 63563 599 63564
= 1 63121
refl 599
law 63567
subst 63566 599 394 6562 63568
subst 63562 394 599 63569 6562
mp 63561 63565 63570
mp 63285 63560 63571
mp 63279 63280 63572
intro 63573
mp 201 63574 57938
intro 63575
dne 63576
intro 63577
intro 63578
intro 63579
gen 63580
gen 63581
gen 63582
gen 63583
gen 63584
gen 63585
mp 612 63273 63586
intro 63587
mp 219 58001 44701
imp 1017 136
spec 125 5 6562
spec 63590 1 63591
subst 1243 1 5 6562 9498
mp 119 63592 63593
mp 123 6562 63594
intro 63595
mp 1251 63589 63596
intro 63597
gen 63598
gen 63599
mp 590 63588 63600
intro 63601
+ 5 347
= 63603 142
spec 6422 347 6562
* 5 458
+ 17 63606
= 63607 1
spec 28763 347 28764
subst 63608 348 142 63087 63609
mp 63604 63605 63610
intro 63611
mp 6424 6562 63612
intro 63613
gen 63614
mp 351 63082 63615
intro 63616
dne 63617
intro 63618
gen 63619
gen 63620
gen 63621
gen 63622
mp 587 63602 63623
intro 63624
s 59920
* 63626 1
* 62398 17
s 63628
= 63627 63629
imp 63630 89
all 63631
imp 63632 89
imp 969 63633
all 63634
imp 63635 89
all 63636
imp 219 398
imp 259 63638
all 63639
* 6 542
s 63641
* 63642 1
* 53984 17
s 63644
= 63643 63645
imp 63646 89
all 63647
imp 63648 89
imp 453 63649
all 63650
imp 63651 89
all 63652
imp 63653 89
imp 63640 63654
imp 389 63655
spec 472 17 6562
spec 63656 5 63657
mp 523 63658 6562
mp 530 63659 6562
+ 62403 127
= 5 63661
imp 63662 89
all 63663
imp 63664 89
imp 63665 89
imp 62945 63666
imp 63667 89
imp 729 62102
imp 713 63669
all 63670
all 63671
imp 63672 89
imp 63668 63673
imp 63674 89
imp 63675 89
all 63676
imp 63677 89
s 63084
* 457 394
+ 63680 17
* 63679 63681
+ 394 63682
= 63683 492
imp 63684 89
all 63685
imp 63686 89
imp 63687 89
imp 490 63688
imp 63689 89
* 62425 127
s 63691
* 62424 549
+ 63693 142
* 63692 63694
+ 549 63695
= 63696 551
imp 63697 89
all 63698
imp 63699 89
imp 63700 89
imp 548 63701
imp 63702 89
imp 558 63703
imp 541 63704
all 63705
all 63706
imp 63707 89
imp 63690 63708
imp 63709 89
s 338
* 332 142
+ 63712 5
* 63711 63713
+ 142 63714
spec 63676 63715 6562
= 25 457
imp 63717 89
all 63718
imp 63719 89
spec 56765 332 56766
= 143 457
imp 63722 89
all 63723
imp 63724 89
imp 9383 136
imp 7526 63726
spec 42497 127 42498
spec 63727 332 63728
mp 6473 63729 6562
+ 9254 1
= 63731 457
imp 63732 89
all 63733
imp 63734 89
= 143 9254
imp 63736 89
all 63737
imp 63738 89
= 3287 9265
imp 63740 89
all 63741
imp 63742 89
+ 9265 1
= 63744 5
imp 63745 89
all 63746
imp 63747 89
imp 63748 9383
imp 63743 63749
spec 42739 9289 42740
spec 63750 332 63751
= 127 9289
spec 61410 9289 61411
= 1 9254
refl 9289
law 63756
subst 63755 9289 127 9326 63757
mp 63753 63754 63758
mp 63739 63752 63759
= 63744 598
imp 63761 89
all 63762
imp 63763 89
imp 9383 63764
imp 4093 63765
= 246 593
imp 63767 89
all 63768
imp 63769 89
+ 9391 1
= 63771 1677
imp 63772 89
all 63773
imp 63774 89
imp 123 63775
imp 63770 63776
all 63777
= 63771 163
imp 63779 89
all 63780
imp 63781 89
imp 123 63782
imp 523 63783
all 63784
all 63785
spec 172 51 6562
spec 63786 183 63787
spec 63778 127 63788
spec 63766 127 63789
mp 30589 63790 49320
mp 9379 63791 9456
mp 63735 63760 63792
mp 63725 63730 63793
mp 63720 63721 63794
mp 490 6562 63795
* 1 63713
+ 63797 142
* 63798 333
+ 63799 5
= 63715 63800
spec 63685 63798 6562
s 500
* 63803 63681
+ 394 63804
* 1 63681
+ 63806 394
* 63807 458
+ 63808 17
= 63805 63809
s 62946
* 62397 542
+ 63812 5
* 63811 63813
+ 542 63814
* 1 63813
+ 63816 542
* 63817 62398
+ 63818 5
= 63815 63819
all 63820
s 62969
* 62424 17
+ 63823 5
* 63822 63824
+ 17 63825
* 1 63824
+ 63827 17
* 63828 62425
+ 63829 5
= 63826 63830
all 63831
all 63832
spec 485 332 6562
spec 63833 142 63834
spec 63821 5 63835
spec 63810 1 63836
mp 63801 63802 63837
intro 63838
mp 63687 63796 63839
intro 63840
mp 63690 6562 63841
= 63024 63695
imp 63843 89
all 63844
imp 63845 89
* 55970 1
= 63847 5
imp 63848 89
all 63849
imp 63850 89
= 35703 56007
imp 63852 89
all 63853
imp 63854 89
imp 63855 89
imp 56006 63856
imp 63857 89
imp 63851 63858
imp 56014 63859
+ 63812 127
* 63629 63861
= 184 56016
imp 63863 89
all 63864
imp 63865 89
+ 56021 17
= 1540 63867
imp 63868 89
all 63869
imp 63870 89
imp 63871 89
imp 63866 63872
imp 63873 89
* 56016 1
= 63875 5
imp 63876 89
all 63877
imp 63878 89
= 28388 63867
imp 63880 89
all 63881
imp 63882 89
imp 63883 89
imp 63866 63884
imp 63885 89
imp 63879 63886
imp 63874 63887
all 63888
= 184 62205
imp 63890 89
all 63891
imp 63892 89
+ 62210 17
= 1748 63894
imp 63895 89
all 63896
imp 63897 89
imp 63898 89
imp 63893 63899
imp 63900 89
* 62205 1
= 63902 5
imp 63903 89
all 63904
imp 63905 89
+ 1748 5
= 63907 63894
imp 63908 89
all 63909
imp 63910 89
imp 63911 89
imp 63893 63912
imp 63913 89
imp 63906 63914
imp 63901 63915
all 63916
all 63917
= 1970 492
imp 63919 89
all 63920
imp 63921 89
imp 63922 89
imp 490 63923
imp 63924 89
= 28603 492
imp 63926 89
all 63927
imp 63928 89
imp 63929 89
imp 490 63930
imp 63931 89
imp 504 63932
imp 63925 63933
all 63934
all 63935
all 63936
spec 518 542 6562
spec 63937 394 63938
spec 63918 5 63939
spec 63889 1 63940
spec 63860 63862 63941
mp 558 63942 6562
= 63024 63692
imp 63944 89
all 63945
imp 63946 89
* 1606 549
s 63948
* 63949 142
s 63950
= 63847 63951
imp 63952 89
all 63953
imp 63954 89
* 63951 5
= 63847 63956
imp 63957 89
all 63958
imp 63959 89
imp 63955 63960
= 63875 17
imp 63962 89
all 63963
imp 63964 89
= 63875 69
imp 63966 89
all 63967
imp 63968 89
imp 63965 63969
all 63970
spec 279 63626 6562
spec 63971 63629 63972
spec 63961 63861 63973
* 6 549
s 63975
* 63976 1
= 63977 63951
imp 63978 89
all 63979
imp 63980 89
imp 20135 63981
spec 63982 5 6562
mp 541 63983 6562
mp 63947 63974 63984
mp 63846 63943 63985
intro 63986
intro 63987
gen 63988
gen 63989
mp 63707 63842 63990
intro 63991
mp 63710 63716 63992
intro 63993
mp 63678 6562 63994
intro 63995
gen 63996
mp 63637 63660 63997
intro 63998
dne 63999
intro 64000
intro 64001
intro 64002
gen 64003
gen 64004
gen 64005
gen 64006
mp 582 63625 64007
intro 64008
mp 490 6562 6562
intro 64010
intro 64011
mp 498 6562 64012
intro 64013
dne 64014
mp 490 6562 64015
mp 496 6562 6562
intro 64017
intro 64018
mp 498 6562 64019
intro 64020
dne 64021
= 42654 63661
imp 64023 89
all 64024
imp 64025 89
= 62946 17
imp 64027 89
all 64028
+ 62430 142
= 2376 64030
imp 64031 89
all 64032
imp 64033 89
* 8 62398
+ 64035 127
= 42654 64036
spec 64032 8 6562
* 18 62425
+ 64039 142
= 45426 64040
* 5 62398
+ 64042 127
subst 3728 542 64043 6562 22531
* 17 62425
+ 64045 142
+ 64046 1
= 64047 64040
* 62425 5
= 1 64049
refl 62946
law 64051
subst 64050 62946 17 6562 64052
subst 777 17 62946 64053 9434
+ 64046 64049
= 64055 1
* 1 9347
+ 1498 127
+ 50743 64058
+ 5 64059
+ 9767 64060
+ 64057 64061
+ 1 64062
= 1 64040
= 64040 1
+ 50743 1498
+ 5 64066
+ 9767 64067
+ 64057 64068
+ 1 64069
+ 64070 127
+ 50762 12894
+ 17 64072
+ 3045 64073
+ 51929 64074
+ 5 64075
+ 64076 142
= 64077 1
+ 64069 127
+ 1 64079
+ 64075 142
+ 5 64081
= 64082 8
= 64081 1
+ 64068 127
+ 64057 64085
+ 64074 142
+ 51929 64087
+ 51929 1
= 64088 64089
= 64087 1
+ 64067 127
+ 9767 64092
+ 64073 142
+ 3045 64094
= 64095 45290
= 64094 1
+ 64066 127
+ 5 64098
+ 64072 142
+ 17 64100
= 64101 25
+ 64072 1
+ 50762 45330
= 64103 64104
+ 50893 5
+ 64106 1
+ 50893 8
= 64107 64108
all 64109
spec 23 50743 6562
spec 64110 1498 64111
spec 64105 127 64112
refl 64099
law 64114
subst 64102 64098 64059 64113 64115
+ 64073 1
+ 17 64103
= 64117 64118
spec 44012 64066 44013
spec 64119 127 64120
subst 64097 64099 64060 64116 64121
refl 64093
law 64123
subst 64096 64092 64060 64122 64124
+ 64074 1
+ 3045 64117
= 64126 64127
spec 45421 64067 45422
spec 64128 127 64129
subst 64091 64093 64061 64125 64130
refl 64086
law 64132
subst 64090 64085 64061 64131 64133
+ 64075 1
+ 51929 64126
= 64135 64136
+ 51935 5
+ 64138 1
+ 51935 8
= 64139 64140
all 64141
spec 23 64057 6562
spec 64142 64068 64143
spec 64137 127 64144
subst 64084 64086 64062 64134 64145
refl 64080
law 64147
subst 64083 64079 64062 64146 64148
+ 64076 1
+ 5 64135
= 64150 64151
spec 23 1 6562
spec 22 64069 64153
spec 64152 127 64154
subst 64078 64080 64063 64149 64155
= 64040 9302
= 64039 1
+ 9347 394
+ 51 64159
* 13 64160
+ 50737 542
+ 51 64162
* 28755 64163
= 64164 1
+ 64057 9767
+ 1 64166
+ 64167 64067
+ 51929 3045
+ 5 64169
+ 64170 64073
= 64171 1
+ 64166 64067
+ 1 64173
+ 64169 64073
+ 5 64175
= 64176 8
+ 64169 1
+ 51929 45290
= 64178 64179
spec 64142 9767 64143
spec 64180 64067 64181
refl 64174
law 64183
subst 64177 64173 64069 64182 64184
+ 64170 1
+ 5 64178
= 64186 64187
spec 22 64166 64153
spec 64188 64067 64189
subst 64172 64174 64070 64185 64190
* 1 64160
* 5 64160
+ 64192 64193
* 5 64163
* 17 64163
+ 64195 64196
= 64197 1
+ 64167 64193
+ 64170 64196
= 64200 64186
= 64196 1
* 5 64159
+ 33049 64203
* 17 64162
+ 33050 64205
= 64206 1
+ 5 64203
+ 17 64205
= 64209 25
+ 50737 1
* 17 64211
+ 50762 70
= 64212 64213
spec 51879 9347 51880
spec 64214 394 64215
refl 64208
law 64217
subst 64210 64203 64066 64216 64218
+ 1 64205
= 64206 64220
refl 64204
law 64222
subst 64221 33049 5 9500 64223
subst 64207 64208 64067 64219 64224
* 17 246
+ 33050 70
= 64226 64227
spec 51879 51 51880
spec 64228 64159 64229
subst 64202 64204 64067 64225 64230
refl 64199
law 64232
subst 64201 64193 64067 64231 64233
+ 1 64196
= 64197 64235
= 64195 1
* 1 64159
+ 52 64238
* 5 64162
+ 33049 64240
= 64241 1
+ 1 64238
+ 5 64240
= 64244 8
* 5 64211
+ 51929 59
= 64246 64247
spec 73 9347 44237
spec 64248 394 64249
refl 64243
law 64251
subst 64245 64238 64166 64250 64252
+ 1 64240
= 64241 64254
refl 64239
law 64256
subst 64255 52 1 44245 64257
subst 64242 64243 64167 64253 64258
spec 44252 64159 44253
subst 64237 64239 64167 64259 64260
refl 64194
law 64262
subst 64236 64192 64167 64261 64263
subst 64198 64199 64168 64234 64264
spec 28758 64160 28760
subst 64165 64194 64168 64265 64266
subst 64165 64168 64070 64191 64267
* 13 62398
* 28755 62425
= 64270 28756
= 62425 1
+ 64159 51
+ 64162 51
= 64274 1
+ 9347 24616
+ 50737 246
+ 51 64211
= 64277 64278
+ 10028 8
+ 10028 1
+ 5 64281
= 64280 64282
all 64283
spec 34 9347 6562
spec 64284 51 64285
spec 64279 394 64286
+ 9347 24644
+ 50737 24648
= 64289 64211
refl 64288
law 64291
subst 64290 24644 24616 24647 64292
+ 64162 1
+ 50737 2039
= 64294 64295
+ 10028 5
+ 64297 1
= 64298 64280
all 64299
spec 23 9347 6562
spec 64300 394 64301
spec 64296 51 64302
subst 64275 64288 64276 64293 64303
subst 64275 64276 64160 64287 64304
s 64159
= 1 64274
+ 64159 0
s 64308
+ 64162 0
s 64310
= 64311 208
add0 64159
law 64313
refl 64309
law 64315
subst 64312 64308 64159 64314 64316
addS 64159 0
law 64318
subst 64275 64309 64306 64317 64319
refl 64273
law 64321
subst 64307 64273 64306 64320 64322
= 62425 208
= 62424 1
* 44163 394
* 24616 542
= 64327 1
+ 394 9347
spec 24645 9347 24646
+ 9265 9347
+ 9359 50737
+ 1 50737
= 64332 64333
spec 56 394 6562
refl 64331
law 64336
subst 64334 9265 394 64335 64337
= 51886 51888
spec 44154 142 44155
spec 64339 394 64340
subst 64328 64331 64329 64338 64341
subst 64328 64329 64159 64330 64342
= 62424 10640
= 593 1
= 1 24644
= 24644 1
= 24652 208
add0 142
law 64349
refl 9312
law 64351
subst 64348 9311 142 64350 64352
addS 142 0
law 64354
subst 64347 9312 591 64353 64355
refl 9306
law 64357
subst 64346 9306 591 64356 64358
subst 64345 9306 44163 44180 64359
refl 62397
law 64361
subst 64344 591 44163 64360 64362
subst 64325 64326 64159 64343 64363
refl 62398
law 64365
subst 64324 62397 64159 64364 64366
subst 64272 64306 64273 64323 64367
subst 64272 64273 64160 64305 64368
refl 64269
law 64370
subst 64271 62398 64160 64369 64371
= 64039 62430
refl 64035
law 64374
subst 64373 8 13 28765 64375
subst 64158 64269 64161 64372 64376
subst 64158 64161 64070 64268 64377
refl 64036
law 64379
subst 64157 64035 64070 64378 64380
subst 64065 64071 64063 64156 64381
subst 64064 64036 64063 64382 64380
+ 64060 64167
+ 12894 142
+ 50762 64385
+ 17 64386
+ 64387 64170
= 64388 1
+ 9767 64059
+ 64057 64390
+ 1 64391
+ 5 64392
+ 3045 64386
+ 51929 64394
+ 5 64395
+ 17 64396
= 64397 1
+ 5 64391
+ 1 64399
+ 17 64395
+ 5 64401
= 64402 8
= 64401 1
+ 5 64390
+ 64057 64405
+ 17 64394
+ 51929 64407
= 64408 64089
+ 17 45290
+ 3045 25
= 64410 64411
spec 43998 9767 43999
spec 64412 64059 64413
refl 64406
law 64415
subst 64409 64405 64061 64414 64416
+ 17 64089
+ 51929 25
= 64418 64419
spec 43998 64057 43999
spec 64420 64390 64421
subst 64404 64406 64062 64417 64422
refl 64400
law 64424
subst 64403 64399 64062 64423 64425
spec 43998 1 43999
spec 32 64391 64427
subst 64398 64400 64063 64426 64428
+ 64059 64167
+ 5 64430
+ 64386 64170
+ 17 64432
= 64433 25
= 64432 1
+ 9767 64058
+ 64057 64436
+ 1 64437
+ 50743 64438
+ 3045 64385
+ 51929 64440
+ 5 64441
+ 50762 64442
= 64443 1
+ 50743 64437
+ 1 64445
+ 50762 64441
+ 5 64447
= 64448 8
= 64447 1
+ 50743 64436
+ 64057 64451
+ 50762 64440
+ 51929 64453
= 64454 64089
+ 50762 45290
+ 50762 1
+ 3045 64457
= 64456 64458
+ 50893 1
+ 5 64460
= 64108 64461
all 64462
spec 34 50743 6562
spec 64463 9767 64464
spec 64459 64058 64465
refl 64452
law 64467
subst 64455 64451 64390 64466 64468
+ 50762 64089
+ 51929 64457
= 64470 64471
spec 64463 64057 64464
spec 64472 64436 64473
subst 64450 64452 64391 64469 64474
refl 64446
law 64476
subst 64449 64445 64391 64475 64477
+ 50762 8
+ 5 64457
= 64479 64480
spec 64463 1 64464
spec 64481 64437 64482
subst 64444 64446 64392 64478 64483
+ 64058 64167
+ 50743 64485
+ 64385 64170
+ 50762 64487
= 64488 64457
= 64487 1
+ 64057 44869
+ 1 64491
+ 1498 64492
+ 51929 44871
+ 5 64494
+ 12894 64495
= 64496 1
+ 1498 64491
+ 1 64498
+ 12894 64494
+ 5 64500
= 64501 8
= 64500 1
+ 1498 44869
+ 64057 64504
+ 12894 44871
+ 51929 64506
= 64507 64089
+ 12894 45290
+ 3045 45330
= 64509 64510
+ 5 50261
= 45452 64512
all 64513
spec 34 1498 6562
spec 64514 9767 64515
spec 64511 127 64516
refl 64505
law 64518
subst 64508 64504 64436 64517 64519
+ 12894 64089
+ 51929 45330
= 64521 64522
spec 64514 64057 64515
spec 64523 44869 64524
subst 64503 64505 64437 64520 64525
refl 64499
law 64527
subst 64502 64498 64437 64526 64528
+ 12894 8
+ 5 45330
= 64530 64531
spec 64514 1 64515
spec 64532 64491 64533
subst 64497 64499 64438 64529 64534
+ 127 64167
+ 1498 64536
+ 142 64170
+ 12894 64538
= 64539 45330
= 64538 1
+ 127 64166
+ 1 64542
+ 142 64169
+ 5 64544
= 64545 8
= 64544 1
+ 64057 44909
+ 51929 45297
= 64549 64089
refl 64548
law 64551
subst 64550 44909 44869 44910 64552
+ 142 64089
+ 51929 143
= 64554 64555
spec 44059 64057 44060
spec 64556 9767 64557
subst 64547 64548 64491 64553 64558
refl 64543
law 64560
subst 64546 64542 64491 64559 64561
spec 44059 1 44060
spec 44170 64166 64563
subst 64541 64543 64492 64562 64564
refl 64537
law 64566
subst 64540 64536 64492 64565 64567
+ 64385 1
+ 12894 143
= 64569 64570
spec 45454 127 45455
spec 64571 64167 64572
subst 64490 64537 64493 64568 64573
subst 64490 64493 64438 64535 64574
refl 64486
law 64576
subst 64489 64485 64438 64575 64577
+ 64386 1
+ 50762 64569
= 64579 64580
spec 64110 64058 64111
spec 64581 64167 64582
subst 64435 64486 64439 64578 64583
subst 64435 64439 64392 64484 64584
refl 64431
law 64586
subst 64434 64430 64392 64585 64587
+ 64387 1
+ 17 64579
= 64589 64590
spec 44012 64059 44013
spec 64591 64167 64592
subst 64389 64431 64393 64588 64593
subst 64389 64393 64063 64429 64594
+ 64060 62946
+ 64387 64049
= 64597 64589
= 64049 1
* 64160 1
* 64163 5
= 64601 1
* 64159 1
+ 55 64603
* 64162 5
+ 1479 64605
= 64606 1
+ 1 64603
+ 5 64605
= 64609 8
= 64605 1
+ 58781 874
* 50737 5
+ 64613 3454
= 64614 1
+ 64057 874
+ 51929 3454
= 64617 64089
refl 64616
law 64619
subst 64618 874 9767 44834 64620
= 64614 45398
= 64613 1
* 142 9767
* 394 3045
= 64625 1
* 8989 394
* 1498 1
* 5 874
= 64628 64629
spec 85 142 43031
spec 64630 394 64631
* 907 394
* 872 542
= 64634 10640
refl 64633
law 64636
subst 64635 907 8989 44122 64637
= 1 64634
spec 51614 1 51615
spec 51216 394 64640
subst 64639 64633 64624 64641 64637
subst 64626 64633 64627 64638 64642
subst 64626 64627 64057 64632 64643
* 394 3454
= 64645 874
refl 58782
law 64647
subst 64646 874 9767 44834 64648
spec 52100 1 52101
subst 64623 58782 64624 64649 64650
subst 64623 64624 64057 64644 64651
refl 64612
law 64653
subst 64622 58781 64057 64652 64654
subst 64615 64616 64166 64621 64655
* 64162 1
+ 52098 3456
= 64657 64658
* 64297 1
+ 52124 59
= 64660 64661
all 64662
spec 80 9347 6562
spec 64663 394 64664
spec 64659 1 64665
subst 64611 64612 64166 64656 64666
refl 64608
law 64668
subst 64610 64603 64166 64667 64669
+ 1 64605
= 64606 64671
refl 64604
law 64673
subst 64672 55 1 13479 64674
subst 64607 64608 64167 64670 64675
* 64163 1
+ 55 64657
= 64677 64678
spec 44154 64159 44155
spec 64679 1 64680
subst 64602 64604 64167 64676 64681
= 64049 64
subst 64683 62398 64160 64369 64052
subst 64599 64600 64167 64682 64684
refl 64596
law 64686
subst 64598 62946 64167 64685 64687
+ 1 64049
= 64055 64689
= 64046 1
= 64046 9302
= 64045 1
= 64045 70
refl 64042
law 64695
subst 64694 62398 64160 64369 64696
subst 64693 64193 64067 64231 64697
refl 64043
law 64699
subst 64692 64042 64067 64698 64700
subst 64691 64092 64060 64122 64701
+ 64043 62946
refl 64703
law 64704
subst 64690 64043 64060 64702 64705
subst 64056 64596 64384 64688 64706
subst 64056 64384 64063 64595 64707
subst 64056 64063 64036 64383 64708
subst 64048 62946 17 64054 64709
subst 64041 64043 542 64044 64710
mp 64037 64038 64711
intro 64712
mp 64034 6562 64713
intro 64714
gen 64715
mp 64029 6562 64716
intro 64717
dne 64718
mp 64026 6562 64719
intro 64720
gen 64721
mp 495 64022 64722
intro 64723
dne 64724
mp 509 64016 64725
intro 64726
intro 64727
intro 64728
gen 64729
gen 64730
gen 64731
gen 64732
gen 64733
mp 519 64009 64734
intro 64735
* 696 1002
+ 127 64737
= 64738 1
* 17 56844
* 1 64740
+ 17 1147
+ 5 64742
+ 64741 64743
+ 58833 64744
+ 43016 64745
+ 64 64746
* 5 1002
+ 64748 127
* 64749 591
+ 64750 17
= 1 64751
= 64751 1
+ 64741 64742
+ 58833 64754
+ 43016 64755
+ 64 64756
+ 64757 5
* 127 56893
* 5 64759
+ 127 9337
+ 64760 64761
+ 58747 64762
+ 50772 64763
+ 9819 64764
+ 64765 17
= 64766 1
+ 64756 5
+ 64 64768
+ 64764 17
+ 9819 64770
= 64771 51459
= 64770 1
+ 64755 5
+ 43016 64774
+ 64763 17
+ 50772 64776
= 64777 50800
= 64776 1
+ 64754 5
+ 58833 64780
+ 64762 17
+ 58747 64782
+ 58747 1
= 64783 64784
= 64782 1
+ 64742 5
+ 64741 64787
+ 64761 17
+ 64760 64789
+ 64760 1
= 64790 64791
= 64789 1
+ 5 1147
+ 17 64794
+ 127 25
+ 17 128
= 64796 64797
spec 44171 5 44172
spec 64798 1147 64799
+ 17 51437
+ 9337 17
+ 127 64802
= 64803 128
spec 44806 5 44807
refl 64801
law 64806
subst 64804 51437 64794 64805 64807
+ 64761 1
+ 127 9338
= 64809 64810
spec 44189 1147 44190
spec 64811 5 64812
subst 64793 64801 64795 64808 64813
subst 64793 64795 64743 64800 64814
refl 64788
law 64816
subst 64792 64787 64743 64815 64817
+ 64762 1
+ 64760 64809
= 64819 64820
* 142 56983
* 17 64822
+ 64823 5
+ 64824 1
+ 64823 8
= 64825 64826
all 64827
spec 23 64741 6562
spec 64828 64742 64829
spec 64821 5 64830
subst 64786 64788 64744 64818 64831
refl 64781
law 64833
subst 64785 64780 64744 64832 64834
+ 64763 1
+ 58747 64819
= 64836 64837
* 17 9347
+ 64839 5
+ 64840 1
+ 64839 8
= 64841 64842
all 64843
spec 23 58833 6562
spec 64844 64754 64845
spec 64838 5 64846
subst 64779 64781 64745 64835 64847
refl 64775
law 64849
subst 64778 64774 64745 64848 64850
+ 64764 1
+ 50772 64836
= 64852 64853
spec 51171 64755 51172
spec 64854 5 64855
subst 64773 64775 64746 64851 64856
refl 64769
law 64858
subst 64772 64768 64746 64857 64859
+ 64765 1
+ 9819 64852
= 64861 64862
spec 52352 64756 52353
spec 64863 5 64864
subst 64767 64769 64747 64860 64865
= 64751 42
= 64750 1
+ 58833 17
+ 64 64869
* 64870 2958
+ 58747 127
+ 9819 64872
* 64873 44163
= 64874 1
+ 64 43016
+ 64876 64755
+ 9819 50772
+ 64878 1
+ 9819 50800
= 64879 64880
spec 52352 43016 52353
spec 64881 64755 64882
* 64 2958
* 64869 2958
+ 64884 64885
* 9819 44163
* 64872 44163
+ 64887 64888
= 64889 1
+ 64876 64885
+ 64878 64888
= 64892 64879
= 64888 1
+ 58833 64741
+ 64895 64742
+ 58747 64760
+ 64897 1
+ 58747 64791
= 64898 64899
spec 64844 64741 64845
spec 64900 64742 64901
* 58833 2958
* 17 2958
+ 64903 64904
* 58747 44163
* 127 44163
+ 64906 64907
= 64908 1
+ 64895 64904
+ 64897 64907
= 64911 64898
= 64907 1
+ 33050 1147
+ 8494 9337
= 64915 44805
refl 64914
law 64917
subst 64916 33050 17 58319 64918
* 127 246
+ 8494 268
= 64920 64921
* 142 8
+ 905 907
= 64923 64924
all 64925
spec 74 17 6562
spec 64926 51 64927
spec 64922 127 64928
subst 64913 64914 64742 64919 64929
refl 64910
law 64931
subst 64912 64904 64742 64930 64932
+ 1 64907
= 64908 64934
= 64906 1
* 58833 51
* 58833 127
+ 64937 64938
* 58747 51
* 58747 142
+ 64940 64941
= 64942 1
+ 58833 64938
+ 58747 64941
= 64945 64784
= 64941 1
* 1147 127
* 1 64948
* 9337 142
* 5 64950
= 64951 59
spec 58893 127 58894
refl 64949
law 64954
subst 64952 64948 64740 64953 64955
* 58747 1
* 5 58891
= 64957 64958
spec 85 1147 43031
spec 64959 127 64960
subst 64947 64949 64741 64956 64961
refl 64944
law 64963
subst 64946 64938 64741 64962 64964
+ 1 64941
= 64942 64966
spec 53 58833 6562
refl 64939
law 64969
subst 64967 64937 58833 64968 64970
subst 64943 64944 64895 64965 64971
* 58747 246
+ 64940 64957
= 64973 64974
* 64839 8
* 64839 5
* 64839 1
+ 64977 64978
= 64976 64979
all 64980
spec 74 58833 6562
spec 64981 51 64982
spec 64975 127 64983
subst 64936 64939 64895 64972 64984
refl 64905
law 64986
subst 64935 64903 64895 64985 64987
subst 64909 64910 64896 64933 64988
* 64872 1
+ 64957 268
= 64990 64991
* 64840 1
+ 64978 59
= 64993 64994
all 64995
spec 80 58833 6562
spec 64996 17 64997
spec 64992 2958 64998
subst 64894 64905 64896 64989 64999
subst 64894 64896 64755 64902 65000
refl 64891
law 65002
subst 64893 64885 64755 65001 65003
+ 1 64888
= 64889 65005
= 64887 1
* 64 51
+ 65008 43042
* 9819 51
+ 65010 51395
= 65011 1
+ 64 43042
+ 9819 51395
= 65014 51459
refl 65013
law 65016
subst 65015 43042 43016 43047 65017
+ 1 51395
= 65011 65019
spec 53 64 6562
refl 65009
law 65022
subst 65020 65008 64 65021 65023
subst 65012 65013 64876 65018 65024
* 9819 246
+ 65010 43043
= 65026 65027
spec 52315 51 52316
spec 65028 127 65029
subst 65007 65009 64876 65025 65030
refl 64886
law 65032
subst 65006 64884 64876 65031 65033
subst 64890 64891 64877 65004 65034
* 64873 1
+ 43043 64990
= 65036 65037
spec 51441 64869 51442
spec 65038 2958 65039
subst 64875 64886 64877 65035 65040
subst 64875 64877 64757 64883 65041
* 64870 313
* 64873 591
= 65044 65036
refl 65043
law 65046
subst 65045 313 2958 9333 65047
* 1 591
= 64750 65049
= 64749 1
+ 64 58833
+ 65052 17
+ 9819 58747
+ 65054 1
+ 9819 64784
= 65055 65056
spec 52352 58833 52353
spec 65057 17 65058
= 64749 45426
= 64748 1
* 1 64794
* 5 25
+ 9819 59
= 65063 65064
spec 73 5 44237
spec 65065 1147 65066
= 64748 59
= 1002 1
= 1002 42
refl 475
law 65071
subst 65070 378 1147 9466 65072
subst 65069 51437 64794 64805 65073
refl 478
law 65075
subst 65068 475 64794 65074 65076
subst 65061 65062 65052 65067 65077
refl 479
law 65079
subst 65060 478 65052 65078 65080
subst 65051 65053 64870 65059 65081
refl 480
law 65083
subst 65050 479 64870 65082 65084
subst 64868 65043 64871 65048 65085
subst 64868 64871 64757 65042 65086
refl 481
law 65088
subst 64867 480 64757 65087 65089
subst 64753 64758 64747 64866 65090
subst 64752 481 64747 65091 65089
+ 64741 64794
+ 58833 65093
+ 43016 65094
+ 64 65095
+ 17 65096
+ 17 9337
+ 64760 65098
+ 58747 65099
+ 50772 65100
+ 9819 65101
+ 127 65102
= 65103 1
+ 17 65095
+ 64 65105
+ 127 65101
+ 9819 65107
= 65108 51459
= 65107 1
+ 17 65094
+ 43016 65111
+ 127 65100
+ 50772 65113
= 65114 50800
= 65113 1
+ 17 65093
+ 58833 65117
+ 127 65099
+ 58747 65119
= 65120 64784
= 65119 1
+ 64741 64795
+ 127 65098
+ 64760 65124
= 65125 64791
refl 65123
law 65127
subst 65126 64795 64743 64800 65128
+ 127 64791
+ 64760 128
= 65130 65131
spec 44171 64741 44172
spec 65132 64794 65133
subst 65122 65123 64744 65129 65134
refl 65118
law 65136
subst 65121 65117 64744 65135 65137
+ 127 64784
+ 58747 128
= 65139 65140
spec 44171 58833 44172
spec 65141 65093 65142
subst 65116 65118 64745 65138 65143
refl 65112
law 65145
subst 65115 65111 64745 65144 65146
+ 127 50800
+ 50772 128
= 65148 65149
spec 44171 43016 44172
spec 65150 65094 65151
subst 65110 65112 64746 65147 65152
refl 65106
law 65154
subst 65109 65105 64746 65153 65155
+ 127 51459
+ 9819 128
= 65157 65158
spec 44171 64 44172
spec 65159 65095 65160
subst 65104 65106 64747 65156 65161
= 64738 128
= 64737 1
+ 1 6020
+ 51 65165
* 65166 64794
+ 5 27210
+ 51 65168
* 65169 65098
= 65170 1
+ 43016 64895
+ 64 65172
+ 64794 65173
+ 50772 64897
+ 9819 65175
+ 65098 65176
= 65177 1
+ 64741 1147
+ 58833 65179
+ 43016 65180
+ 64 65181
+ 5 65182
+ 64760 9337
+ 58747 65184
+ 50772 65185
+ 9819 65186
+ 17 65187
= 65188 1
+ 5 65181
+ 64 65190
+ 17 65186
+ 9819 65192
= 65193 51459
= 65192 1
+ 5 65180
+ 43016 65196
+ 17 65185
+ 50772 65198
= 65199 50800
= 65198 1
+ 5 65179
+ 58833 65202
+ 17 65184
+ 58747 65204
= 65205 64784
+ 17 64791
+ 64760 25
= 65207 65208
spec 43998 64741 43999
spec 65209 1147 65210
refl 65203
law 65212
subst 65206 65202 65093 65211 65213
+ 17 64784
+ 58747 25
= 65215 65216
spec 43998 58833 43999
spec 65217 65179 65218
subst 65201 65203 65094 65214 65219
refl 65197
law 65221
subst 65200 65196 65094 65220 65222
+ 17 50800
+ 50772 25
= 65224 65225
spec 43998 43016 43999
spec 65226 65180 65227
subst 65195 65197 65095 65223 65228
refl 65191
law 65230
subst 65194 65190 65095 65229 65231
+ 17 51459
+ 9819 25
= 65233 65234
spec 43998 64 43999
spec 65235 65181 65236
subst 65189 65191 65096 65232 65237
+ 1147 65173
+ 5 65239
+ 9337 65176
+ 17 65241
= 65242 25
= 65241 1
+ 1147 65172
+ 64 65245
+ 9337 65175
+ 9819 65247
= 65248 51459
= 65247 1
+ 1147 64895
+ 43016 65251
+ 9337 64897
+ 50772 65253
= 65254 50800
= 65253 1
+ 1147 64741
+ 58833 65257
+ 9337 64760
+ 58747 65259
= 65260 64784
spec 44806 64741 44807
refl 65258
law 65263
subst 65261 65257 65179 65262 65264
+ 9337 64784
+ 58747 9338
= 65266 65267
+ 9347 8
+ 5 9352
= 65269 65270
all 65271
spec 34 1147 6562
spec 65272 58833 65273
spec 65268 64741 65274
subst 65256 65258 65180 65265 65275
refl 65252
law 65277
subst 65255 65251 65180 65276 65278
+ 9337 50800
+ 50772 9338
= 65280 65281
spec 65272 43016 65273
spec 65282 64895 65283
subst 65250 65252 65181 65279 65284
refl 65246
law 65286
subst 65249 65245 65181 65285 65287
+ 9337 51459
+ 9819 9338
= 65289 65290
spec 65272 64 65273
spec 65291 65172 65292
subst 65244 65246 65182 65288 65293
refl 65240
law 65295
subst 65243 65239 65182 65294 65296
+ 65098 1
+ 17 9338
= 65298 65299
spec 44012 1147 44013
spec 65300 65173 65301
subst 65178 65240 65183 65297 65302
subst 65178 65183 65096 65238 65303
* 51 64794
* 65165 64794
+ 65305 65306
* 51 65098
* 65168 65098
+ 65308 65309
= 65310 1
+ 64794 65306
+ 65098 65309
= 65313 65298
= 65309 1
+ 43016 64741
+ 65052 65316
+ 50772 64760
+ 65054 65318
= 65319 1
+ 58833 65316
+ 64 65321
+ 58747 65318
+ 9819 65323
= 65324 51459
+ 58747 50800
+ 50772 64784
= 65326 65327
+ 64839 1
+ 5 65329
= 64842 65330
all 65331
spec 34 58833 6562
spec 65332 43016 65333
spec 65328 64741 65334
refl 65322
law 65336
subst 65325 65321 65172 65335 65337
spec 65057 65316 65058
subst 65320 65322 65173 65338 65339
* 6020 64794
+ 65062 65341
* 5 65098
* 27210 65098
+ 65343 65344
= 65345 1
+ 65052 65341
+ 65054 65344
= 65348 65055
= 65344 1
* 6020 1147
+ 43019 65351
* 27210 9337
+ 43020 65353
= 65354 1
+ 43016 65351
+ 50772 65353
= 65357 50800
= 65353 1
* 127 1147
* 1 65360
* 142 9337
* 5 65362
= 65363 59
= 65362 1
* 378 127
* 1001 142
= 65367 8989
refl 65366
law 65369
subst 65368 378 1147 9466 65370
= 1 65367
* 142 268
= 58820 65373
spec 51217 17 51218
spec 65374 127 65375
subst 65372 65366 65360 65376 65370
subst 65365 65366 64948 65371 65377
subst 65365 64948 64740 64953 65378
refl 65361
law 65380
subst 65364 65360 64740 65379 65381
spec 43030 1147 43032
subst 65359 65361 64741 65382 65383
refl 65356
law 65385
subst 65358 65351 64741 65384 65386
+ 1 65353
= 65354 65388
refl 65352
law 65390
subst 65389 43019 43016 43034 65391
subst 65355 65356 65316 65387 65392
* 27210 25
+ 43020 43028
= 65394 65395
* 1137 8
* 1137 5
* 1137 1
+ 65398 65399
= 65397 65400
all 65401
spec 74 6020 6562
spec 65402 5 65403
spec 65396 1147 65404
subst 65350 65352 65316 65393 65405
refl 65347
law 65407
subst 65349 65341 65316 65406 65408
+ 1 65344
= 65345 65410
refl 65342
law 65412
subst 65411 65062 65052 65067 65413
subst 65346 65347 65317 65409 65414
* 65168 1
+ 59 43028
= 65416 65417
spec 79 6020 28759
spec 65418 64794 65419
subst 65315 65342 65317 65415 65420
subst 65315 65317 65173 65340 65421
refl 65312
law 65423
subst 65314 65306 65173 65422 65424
+ 1 65309
= 65310 65426
= 65308 1
* 51 1147
+ 1479 65429
* 51 9337
+ 9391 65431
= 65432 1
+ 5 65429
+ 17 65431
= 65435 25
spec 56 1147 6562
refl 65434
law 65438
subst 65436 65429 1147 65437 65439
+ 1 65431
= 65432 65441
refl 65430
law 65443
subst 65442 1479 5 36522 65444
subst 65433 65434 64794 65440 65445
* 51 25
+ 9391 55
= 65447 65448
spec 51370 5 51371
spec 65449 1147 65450
subst 65428 65430 64794 65446 65451
refl 65307
law 65453
subst 65427 65305 64794 65452 65454
subst 65311 65312 65174 65425 65455
* 65169 1
+ 55 65416
= 65457 65458
spec 44154 65165 44155
spec 65459 64794 65460
subst 65171 65307 65174 65456 65461
subst 65171 65174 65096 65304 65462
* 65166 475
* 65169 1002
= 65465 65457
refl 65464
law 65467
subst 65466 475 64794 65074 65468
* 1 1002
= 64737 65470
= 696 1
+ 65165 51
+ 65168 51
= 65474 1
+ 51 6020
+ 1 65476
+ 5 246
= 65478 49945
spec 34 1 6562
spec 33 51 65480
spec 65479 6020 65481
+ 6020 51
+ 1 65483
+ 27210 51
+ 5 65485
= 65486 8
+ 27210 1
+ 1 27210
= 65488 65489
spec 15 6020 6562
spec 65490 51 65491
refl 65484
law 65493
subst 65487 65483 65476 65492 65494
+ 65168 1
+ 5 65488
= 65496 65497
spec 22 6020 64153
spec 65498 51 65499
subst 65475 65484 65477 65495 65500
subst 65475 65477 65166 65482 65501
s 65165
= 1 65474
+ 65165 0
s 65505
+ 65168 0
s 65507
= 65508 208
add0 65165
law 65510
refl 65506
law 65512
subst 65509 65505 65165 65511 65513
addS 65165 0
law 65515
subst 65475 65506 65503 65514 65516
refl 65473
law 65518
subst 65504 65473 65503 65517 65519
= 696 208
= 598 1
* 2958 1
* 44163 5
= 65524 1
+ 55 268
+ 1479 905
= 65527 1
+ 1 268
+ 5 905
= 65530 8
refl 65529
law 65532
subst 65531 268 6020 43036 65533
+ 1 905
= 65527 65535
refl 65526
law 65537
subst 65536 55 1 13479 65538
subst 65528 65529 65165 65534 65539
spec 57525 1 57526
subst 65525 65526 65165 65540 65541
= 598 64
refl 318
law 65544
subst 65543 313 2958 9333 65545
subst 65522 65523 65165 65542 65546
refl 474
law 65548
subst 65521 318 65165 65547 65549
subst 65472 65503 65473 65520 65550
subst 65472 65473 65166 65502 65551
refl 476
law 65553
subst 65471 474 65166 65552 65554
subst 65164 65464 65167 65469 65555
subst 65164 65167 65096 65463 65556
refl 477
law 65558
subst 65163 476 65096 65557 65559
subst 64739 65097 64747 65162 65560
subst 64739 64747 481 65092 65561
gen 65562
gen 65563
gen 65564
gen 65565
mp 486 64736 65566
intro 65567
imp 453 63633
all 65569
imp 65570 89
all 65571
imp 65572 89
imp 219 65573
all 65574
spec 65574 1 6562
mp 107 65576 42473
intro 65577
imp 317 63633
all 65579
imp 65580 89
all 65581
imp 65582 89
imp 409 65583
imp 65574 65584
all 65585
imp 2165 464
all 65587
imp 65588 89
all 65589
imp 65590 89
imp 112 65591
ind 65574
s 59865
* 65594 1
* 333 0
s 65596
= 65595 65597
imp 65598 89
all 65599
imp 65600 89
imp 2165 65601
all 65602
spec 65589 0 6562
mp 65603 65604 54955
intro 65605
intro 65606
mp 65592 65593 65607
spec 62905 5 62906
mp 117 65609 62908
mp 409 65610 6562
mp 219 6562 65611
* 62425 17
s 65613
= 63643 65614
imp 65615 89
all 65616
imp 65617 89
imp 48247 65618
all 65619
imp 65620 89
all 65621
imp 65622 89
* 414 5
= 65624 63811
imp 65625 89
all 65626
imp 65627 89
imp 65628 89
all 65629
* 544 5
= 65631 63822
imp 65632 89
all 65633
imp 65634 89
imp 65635 89
all 65636
imp 65637 89
imp 969 65638
imp 9379 65639
imp 62423 65640
imp 3285 65641
imp 10275 4262
imp 259 65643
all 65644
* 715 5
s 63847
= 65646 65647
imp 65648 89
all 65649
imp 65650 89
imp 65651 89
all 65652
imp 65653 89
imp 409 65654
imp 6424 65655
imp 65645 65656
imp 4495 65657
all 65658
imp 393 3727
imp 259 65660
all 65661
* 1535 5
* 56090 1
s 65664
= 65663 65665
imp 65666 89
all 65667
imp 65668 89
imp 65669 89
all 65670
imp 65671 89
imp 409 65672
imp 405 65673
imp 65662 65674
imp 3964 65675
all 65676
all 65677
spec 430 127 6562
spec 65678 17 65679
spec 65659 17 65680
spec 65642 5 65681
mp 389 65682 6562
mp 401 65683 6562
mp 48019 65684 57029
mp 1557 65685 6562
* 63949 17
s 65687
= 63977 65688
imp 65689 89
all 65690
imp 65691 89
imp 61782 65692
all 65693
imp 65694 89
all 65695
imp 65696 89
= 7 1606
imp 65698 89
all 65699
imp 65700 89
* 62662 1
* 62693 17
s 65703
= 65702 65704
imp 65705 89
all 65706
imp 65707 89
imp 65701 65708
all 65709
imp 65710 89
all 65711
imp 65712 89
* 142 65688
+ 65714 17
* 63949 65715
s 65716
= 63977 65717
imp 65718 89
all 65719
imp 65720 89
imp 61782 65721
all 65722
* 17 63811
+ 65724 1
spec 65711 65725 6562
* 1535 1
= 65727 5
imp 65728 89
all 65729
imp 65730 89
s 64049
* 63692 65732
* 127 65732
+ 65734 5
* 62425 65735
s 65736
= 1 65717
* 63949 1
s 65739
* 142 65740
+ 65741 1
* 63949 65742
s 65743
* 63951 65740
= 65744 65745
* 62693 1
s 65747
* 5 65748
+ 65749 1
* 62693 65750
s 65751
* 62693 5
s 65753
* 65754 65748
= 65752 65755
all 65756
spec 441 62425 6562
spec 65757 127 65758
spec 65746 5 65759
refl 65737
law 65761
subst 65738 65737 65733 65760 65762
imp 6373 89
* 63951 65688
= 63977 65765
imp 65766 89
all 65767
imp 65768 89
* 62693 394
s 65770
= 65727 65771
imp 65772 89
all 65773
imp 65774 89
* 65771 5
= 65727 65776
imp 65777 89
all 65778
imp 65779 89
imp 65775 65780
= 63902 17
imp 65782 89
all 65783
imp 65784 89
= 63902 69
imp 65786 89
all 65787
imp 65788 89
imp 65785 65789
all 65790
* 208 542
s 65792
spec 279 65793 6562
spec 65791 63692 65794
spec 65781 65732 65795
= 65702 65771
imp 65797 89
all 65798
imp 65799 89
imp 20135 65800
spec 65801 1 6562
spec 224 142 58000
spec 281 142 59049
mp 61782 65804 6562
mp 47646 65803 65805
mp 65764 65806 6562
mp 1010 65802 65807
mp 63981 65796 65808
mp 65769 6562 65809
intro 65810
* 62693 127
s 65812
* 65771 65813
= 65702 65814
imp 65815 89
all 65816
imp 65817 89
subst 1243 1 142 6562 9498
* 1606 720
s 65820
* 65821 1
= 65822 5
imp 65823 89
all 65824
imp 65825 89
* 65732 63692
= 1 65765
* 63951 1
* 1 63951
= 65829 65830
spec 66 63692 6562
spec 65831 65732 65832
refl 65733
law 65834
subst 65828 65733 65827 65833 65835
* 56060 1
= 65837 65688
imp 65838 89
all 65839
imp 65840 89
= 65822 65813
imp 65842 89
all 65843
imp 65844 89
* 65813 5
= 65822 65846
imp 65847 89
all 65848
imp 65849 89
imp 65845 65850
* 1808 1540
s 65852
* 65853 1
= 65854 17
imp 65855 89
all 65856
imp 65857 89
= 65854 69
imp 65859 89
all 65860
imp 65861 89
imp 65858 65862
all 65863
spec 279 56031 6562
spec 65864 65732 65865
spec 65851 63692 65866
* 56031 17
= 65868 65732
spec 65839 17 6562
mp 65869 65870 6562
intro 65871
mp 65841 65867 65872
subst 65826 65827 65733 65836 65873
subst 65818 142 1 65819 65874
mp 65769 6562 65875
intro 65876
mp 65764 65811 65877
intro 65878
dne 65879
subst 65731 65733 65737 65763 65880
intro 65881
gen 65882
mp 65723 65726 65883
intro 65884
mp 65713 6562 65885
intro 65886
gen 65887
mp 65627 6562 65888
intro 65889
dne 65890
mp 65697 6562 65891
intro 65892
gen 65893
mp 65630 65686 65894
intro 65895
dne 65896
mp 65623 6562 65897
intro 65898
gen 65899
mp 65572 65612 65900
intro 65901
dne 65902
intro 65903
intro 65904
gen 65905
mp 65586 65608 65906
mp 65575 65578 65907
intro 65908
intro 65909
gen 65910
gen 65911
mp 473 65568 65912
intro 65913
* 17 57337
+ 65915 5
* 127 65916
s 65917
= 65918 1
* 5 1406
* 1 65920
+ 6336 9819
+ 65921 65922
+ 51 65923
s 378
* 65925 57337
= 1 65926
= 65926 1
+ 51 9819
+ 51 6336
* 65929 65930
+ 51 1147
* 65932 57371
= 65933 1
+ 65921 9819
+ 65930 65935
* 5 64740
+ 65937 1147
+ 57371 65938
= 65939 1
+ 6336 65935
+ 51 65941
+ 6083 65938
+ 51 65943
= 65944 246
+ 65937 1
+ 6083 65946
+ 65937 44120
= 65947 65948
+ 1142 8
+ 5 41747
= 65950 65951
all 65952
spec 34 6336 6562
spec 65953 65921 65954
spec 65949 9819 65955
refl 65942
law 65957
subst 65945 65941 65923 65956 65958
+ 57371 1
+ 51 44120
= 65960 65961
spec 49947 6336 49948
spec 65962 65935 65963
subst 65940 65942 65924 65959 65964
* 51 65930
* 9819 65930
+ 65966 65967
* 51 57371
* 1147 57371
+ 65969 65970
= 65971 1
+ 65930 65967
+ 57371 65970
= 65974 65960
= 65970 1
+ 9819 65921
+ 1 1147
= 41777 65978
spec 15 9819 6562
spec 65979 65921 65980
* 9819 6336
+ 65010 65982
* 1147 51
* 1147 6083
+ 65984 65985
= 65986 1
+ 9819 65982
+ 1147 65985
= 65989 41777
= 65985 1
* 1 1406
* 5 65992
* 5 56844
* 17 65994
= 65995 1
* 64 1406
spec 43045 1406 43046
* 59 1406
* 69 56844
* 1 56844
= 66000 66001
refl 65999
law 66003
subst 66002 59 64 43051 66004
= 1 66000
spec 84 1406 51473
subst 66006 65999 65993 66007 66004
subst 65996 65999 65997 66005 66008
subst 65996 65997 65921 65998 66009
* 17 6336
* 5 66011
* 127 6083
* 17 66013
= 66014 70
= 66013 1
* 6336 17
spec 58871 17 58872
* 70 17
* 163 127
= 66020 6020
refl 66019
law 66022
subst 66021 70 6336 44128 66023
= 1 66020
spec 11685 17 58882
subst 66025 66019 66011 66026 66023
subst 66016 66019 66017 66024 66027
subst 66016 66017 65992 66018 66028
refl 66012
law 66030
subst 66015 66011 65992 66029 66031
spec 48679 6336 48680
subst 65991 66012 65993 66032 66033
subst 65991 65993 65921 66010 66034
refl 65988
law 66036
subst 65990 65982 65921 66035 66037
+ 1 65985
= 65986 66039
spec 53 9819 6562
refl 65983
law 66042
subst 66040 65010 9819 66041 66043
subst 65987 65988 65977 66038 66044
* 1147 246
+ 65984 48677
= 66046 66047
* 9337 8
+ 58749 58891
= 66049 66050
all 66051
spec 74 9819 6562
spec 66052 51 66053
spec 66048 6336 66054
subst 65976 65983 65977 66045 66055
subst 65976 65977 65935 65981 66056
refl 65973
law 66058
subst 65975 65967 65935 66057 66059
+ 1 65970
= 65971 66061
= 65969 1
* 51 6336
+ 1297 66064
* 51 6083
+ 1297 66066
= 66067 1
+ 51 66064
+ 51 66066
= 66070 246
spec 56 6336 6562
refl 66069
law 66073
subst 66071 66064 6336 66072 66074
+ 1 66066
= 66067 66076
refl 66065
law 66078
subst 66077 1297 51 33282 66079
subst 66068 66069 65930 66075 66080
spec 56469 6336 56470
subst 66063 66065 65930 66081 66082
refl 65968
law 66084
subst 66062 65966 65930 66083 66085
subst 65972 65973 65936 66060 66086
* 65932 1
+ 55 48677
= 66088 66089
spec 44154 9819 44155
spec 66090 65930 66091
subst 65934 65968 65936 66087 66092
subst 65934 65936 65924 65965 66093
* 65929 432
* 65932 57337
= 66096 66088
= 57337 1
+ 6336 51
+ 1 6083
= 44120 66100
spec 15 6336 6562
spec 66101 51 66102
s 6336
= 1 57374
= 57374 1
+ 6336 0
s 66107
= 57386 208
add0 6336
law 66110
refl 66108
law 66112
subst 66109 66107 6336 66111 66113
addS 6336 0
law 66115
subst 66106 66108 66104 66114 66116
refl 66099
law 66118
subst 66105 66099 66104 66117 66119
= 57337 208
refl 432
law 66122
subst 66121 70 6336 44128 66123
subst 66098 66104 66099 66120 66124
subst 66098 66099 65930 66103 66125
refl 66095
law 66127
subst 66097 432 65930 66126 66128
* 1 57337
= 65926 66130
= 65925 1
+ 9819 51
spec 65979 51 65980
s 9819
+ 1147 51
= 1 66136
= 66136 1
+ 9819 0
s 66139
+ 1147 0
s 66141
= 66142 208
add0 9819
law 66144
refl 66140
law 66146
subst 66143 66139 9819 66145 66147
addS 9819 0
law 66149
subst 66138 66140 66135 66148 66150
refl 66133
law 66152
subst 66137 66133 66135 66151 66153
= 65925 208
refl 437
law 66156
subst 66155 69 9819 41757 66157
subst 66132 66135 66133 66154 66158
subst 66132 66133 65929 66134 66159
refl 438
law 66161
subst 66131 437 65929 66160 66162
subst 65928 66095 65931 66129 66163
subst 65928 65931 65924 66094 66164
subst 65927 438 65924 66165 66162
+ 65923 51
+ 6083 1147
+ 65937 66168
+ 66169 51
= 66170 1
+ 51 65922
+ 65921 66172
+ 65937 246
+ 51 65946
= 66174 66175
* 17 64759
+ 66177 8
+ 66177 1
+ 5 66179
= 66178 66180
all 66181
spec 34 65921 6562
spec 66182 51 66183
spec 66176 65922 66184
+ 65922 51
+ 65921 66186
+ 66168 51
+ 65937 66188
= 66189 65946
= 66188 1
+ 6336 65929
+ 6083 246
= 66193 65961
spec 65953 51 65954
spec 66194 9819 66195
+ 6336 66133
+ 6083 66136
= 66198 44120
refl 66197
law 66200
subst 66199 66133 65929 66134 66201
+ 66168 1
+ 6083 41777
= 66203 66204
+ 1142 5
+ 66206 1
= 66207 65950
all 66208
spec 23 6336 6562
spec 66209 9819 66210
spec 66205 51 66211
subst 66191 66197 66192 66202 66212
subst 66191 66192 66172 66196 66213
refl 66187
law 66215
subst 66190 66186 66172 66214 66216
+ 66169 1
+ 65937 66203
= 66218 66219
+ 66177 5
+ 66221 1
= 66222 66178
all 66223
spec 23 65921 6562
spec 66224 65922 66225
spec 66220 51 66226
subst 66171 66187 66173 66217 66227
subst 66171 66173 65924 66185 66228
s 65923
= 1 66170
+ 65923 0
s 66232
+ 66169 0
s 66234
= 66235 208
add0 65923
law 66237
refl 66233
law 66239
subst 66236 66232 65923 66238 66240
addS 65923 0
law 66242
subst 66171 66233 66230 66241 66243
refl 66167
law 66245
subst 66231 66167 66230 66244 66246
= 65918 208
= 65917 1
* 1 9819
+ 66250 5
+ 1 66251
* 17 66252
* 5 1147
+ 66254 17
+ 5 66255
* 127 66256
= 66257 1
* 17 66251
+ 70 66259
* 127 66255
+ 163 66261
= 66262 1
+ 6336 66259
+ 6083 66261
= 66265 44120
= 66261 1
* 17 66250
+ 66268 69
* 127 66254
+ 66270 378
= 66271 1
+ 65921 69
+ 65937 378
= 66274 65946
refl 66273
law 66276
subst 66275 69 9819 41757 66277
= 66271 41761
= 66270 1
* 17 9819
* 1 66281
* 5 65360
= 66283 59
= 65360 1
* 9819 17
spec 48679 17 48680
* 69 17
= 65366 6020
refl 66288
law 66290
subst 66289 69 9819 41757 66291
= 1 65366
spec 60665 17 60666
subst 66293 66288 66281 66294 66291
subst 66285 66288 66286 66292 66295
subst 66285 66286 65920 66287 66296
refl 66282
law 66298
subst 66284 66281 65920 66297 66299
* 6336 9819
spec 58871 9819 58872
* 70 9819
* 163 1147
= 66304 58833
refl 66303
law 66306
subst 66305 70 6336 44128 66307
= 1 66304
spec 11685 9819 58882
subst 66309 66303 66268 66310 66307
subst 66280 66303 66301 66308 66311
subst 66280 66301 66282 66302 66312
subst 66280 66282 65921 66300 66313
refl 66269
law 66315
subst 66279 66268 65921 66314 66316
subst 66272 66273 65935 66278 66317
+ 66254 1
* 127 66319
+ 66270 268
= 66320 66321
spec 64926 66250 64927
spec 66322 5 66323
subst 66267 66269 65935 66318 66324
refl 66264
law 66326
subst 66266 66259 65935 66325 66327
+ 1 66261
= 66262 66329
refl 66260
law 66331
subst 66330 70 6336 44128 66332
subst 66263 66264 65941 66328 66333
spec 64926 1 64927
spec 51878 66251 66335
subst 66258 66260 65941 66334 66336
subst 66258 65941 65923 65956 66337
= 65917 268
= 65916 1
+ 66251 1
+ 66255 5
= 66342 1
+ 66250 13
+ 66254 8
+ 5 66319
= 66345 66346
* 17 9337
+ 66348 8
+ 66348 1
+ 5 66350
= 66349 66351
all 66352
spec 34 66250 6562
spec 66353 1 66354
spec 66347 5 66355
+ 66250 8
+ 66254 18
= 66358 66319
refl 66357
law 66360
subst 66359 8 13 28765 66361
+ 66255 1
+ 66254 25
= 66363 66364
+ 66348 5
+ 66366 1
= 66367 66349
all 66368
spec 23 66250 6562
spec 66369 5 66370
spec 66365 1 66371
subst 66343 66357 66344 66362 66372
subst 66343 66344 66252 66356 66373
= 65916 13
= 65915 1
* 5 65930
* 17 57371
= 66378 1
+ 5 66250
spec 28763 66250 28764
* 5 6336
+ 33049 66382
* 17 6083
+ 33050 66384
= 66385 1
+ 5 66382
+ 17 66384
= 66388 25
= 66384 1
* 64 17
spec 43045 17 43046
* 59 17
* 69 127
= 66394 6020
refl 66393
law 66396
subst 66395 59 64 43051 66397
= 1 66394
spec 84 17 51473
subst 66399 66393 66382 66400 66397
subst 66390 66393 66391 66398 66401
subst 66390 66391 66250 66392 66402
refl 66387
law 66404
subst 66389 66382 66250 66403 66405
+ 1 66384
= 66385 66407
refl 66383
law 66409
subst 66408 33049 5 9500 66410
subst 66386 66387 66380 66406 66411
spec 64228 6336 64229
subst 66379 66383 66380 66412 66413
subst 66379 66380 66251 66381 66414
= 65915 70
refl 433
law 66417
subst 66416 432 65930 66126 66418
subst 66376 66377 66251 66415 66419
refl 434
law 66421
subst 66375 433 66251 66420 66422
subst 66340 66341 66252 66374 66423
refl 435
law 66425
subst 66339 434 66252 66424 66426
subst 66249 66253 65923 66338 66427
refl 436
law 66429
subst 66248 435 65923 66428 66430
subst 65919 66230 66167 66247 66431
subst 65919 66167 65924 66229 66432
subst 65919 65924 438 66166 66433
gen 66434
gen 66435
gen 66436
mp 442 65914 66437
intro 66438
* 53984 5
* 56031 1
s 66441
= 66440 66442
imp 66443 89
all 66444
imp 66445 89
imp 66446 89
all 66447
imp 66448 89
= 58 394
imp 66450 89
all 66451
spec 62422 208 6562
spec 250 1 6562
mp 250 66453 66454
spec 59052 127 59053
+ 208 5
= 66457 17
spec 451 5 6562
+ 6 17
= 66460 1
+ 51 13
+ 183 5
= 1 66463
= 66463 1
+ 42369 5
= 66466 1
+ 51 18
= 66468 246
refl 49945
law 66470
subst 66469 8 13 28765 66471
= 42374 43993
spec 49947 5 49948
spec 66473 1 66474
subst 66467 49945 66462 66472 66475
= 66463 13
refl 7
law 66478
subst 66477 6 42359 44083 66479
subst 66465 42360 66462 66476 66480
subst 66464 7 66462 66481 66479
+ 246 5
spec 49946 5 57794
= 66460 42
refl 66457
law 66486
subst 66485 208 246 42413 66487
subst 66461 66483 66462 66484 66488
subst 66461 66462 7 66482 66489
subst 66461 7 17 6562 66490
mp 66458 66459 66491
intro 66492
mp 453 66456 66493
mp 2675 66494 6562
mp 969 66455 66495
* 62556 5
s 65837
= 66497 66498
imp 66499 89
all 66500
imp 66501 89
imp 66502 89
all 66503
imp 66504 89
* 53984 1
* 53983 53983
* 53983 66507
s 66508
= 66506 66509
imp 66510 89
all 66511
= 246 53983
imp 66513 89
all 66514
imp 66515 89
spec 376 410 6562
spec 49317 394 49318
mp 30589 66518 49320
mp 4495 66519 6562
mp 66516 66517 66520
* 593 720
s 66522
* 66523 5
s 65822
= 66524 66525
imp 66526 89
all 66527
imp 66528 89
imp 66529 89
all 66530
imp 66531 89
* 591 62555
* 44504 66533
+ 66534 5
* 62556 66535
= 66536 66498
imp 66537 89
all 66538
imp 66539 89
* 313 53983
* 6514 66541
+ 66542 1
spec 66530 66543 6562
* 53984 66543
* 56031 66542
s 66546
= 66545 66547
spec 66538 66542 6562
= 66536 1
* 53984 66542
+ 66551 66506
* 62556 66534
+ 66553 66497
= 66554 1
+ 66551 66509
* 62555 62555
* 62555 66557
s 66558
+ 66553 66559
= 66560 1
* 543 66542
s 66562
+ 66551 66563
* 55969 66534
s 66565
+ 66553 66566
= 66567 1
+ 53984 543
* 66569 66542
s 66570
+ 62556 55969
* 66572 66534
s 66573
* 1 66534
s 66575
= 66574 66576
= 1 56060
= 56060 1
+ 313 183
* 66580 542
s 66581
+ 591 313
* 66583 549
s 66584
= 66585 1
+ 53983 543
s 66587
= 1 66572
+ 62556 1
+ 62555 1
s 66591
= 66590 66592
spec 11 53983 6562
spec 66593 543 66594
refl 66569
law 66596
subst 66589 66569 66588 66595 66597
= 66585 208
* 66583 1
+ 601 318
= 66600 66601
+ 593 5
* 66603 1
+ 49434 59
= 66604 66605
all 66606
spec 80 313 6562
spec 66607 183 66608
spec 66602 542 66609
refl 66582
law 66611
subst 66599 66581 66587 66610 66612
subst 66586 66588 66569 66598 66613
s 11693
= 56060 66615
s 2365
= 1 66583
addS 313 17
law 66619
refl 66580
law 66621
subst 66618 66580 66617 66620 66622
= 593 208
= 1 16590
refl 2365
law 66626
subst 66625 2365 142 6562 66627
refl 591
law 66629
subst 66624 142 2365 66628 66630
subst 64345 66617 66580 66623 66631
refl 56031
law 66633
subst 66616 591 66580 66632 66634
subst 66579 66582 66569 66614 66635
subst 66578 56031 66569 66636 66634
refl 66571
law 66638
subst 66577 66569 56031 66637 66639
+ 66551 66562
s 66641
+ 66553 66565
s 66643
= 66644 208
= 1 66573
* 66572 1
* 62556 1
* 55969 1
+ 66648 66649
= 66647 66650
+ 66523 5
* 66652 1
* 66523 1
+ 66654 59
= 66653 66655
all 66656
spec 80 53984 6562
spec 66657 543 66658
spec 66651 66542 66659
refl 66570
law 66661
subst 66646 66570 66641 66660 66662
refl 66642
law 66664
subst 66645 66641 66570 66663 66665
addS 66551 66562
law 66667
subst 66568 66642 66571 66666 66668
subst 66568 66571 66547 66640 66669
+ 66553 208
= 66560 66671
= 1 66565
= 66565 1
* 183 6514
* 542 66541
* 66675 66676
* 549 66533
* 1 66678
= 66679 66558
* 313 44504
= 1 66681
= 66681 1
* 313 1753
* 591 53754
= 66685 601
refl 66684
law 66687
subst 66686 1753 542 6562 66688
+ 66254 6083
+ 9819 66690
+ 5 66691
= 1 66685
= 66685 1
+ 5 9819
* 2958 66695
* 44163 64742
= 66697 1
+ 66695 66690
+ 64742 1
+ 17 41777
= 66700 66701
spec 44012 9819 44013
spec 66702 66690 66703
* 51 66695
* 127 66695
+ 66705 66706
* 51 64742
* 142 64742
+ 66708 66709
= 66710 1
+ 66695 66706
+ 64742 66709
= 66713 66700
= 66709 1
+ 6083 66254
spec 41749 66254 41750
* 127 9819
+ 163 66718
* 142 1147
+ 161 66720
= 66721 1
+ 6083 66718
+ 1142 66720
= 66724 41747
= 66720 1
* 5 378
* 17 1001
= 66728 70
refl 66727
law 66730
subst 66729 378 1147 9466 66731
* 6083 17
spec 58758 17 58759
* 163 17
* 161 127
= 66736 6020
refl 66735
law 66738
subst 66737 163 6083 41763 66739
= 1 66736
spec 58768 17 58769
subst 66741 66735 66718 66742 66739
subst 66726 66735 66733 66740 66743
subst 66726 66733 66727 66734 66744
subst 66726 66727 66254 66732 66745
refl 66723
law 66747
subst 66725 66718 66254 66746 66748
+ 1 66720
= 66721 66750
refl 66719
law 66752
subst 66751 163 6083 41763 66753
subst 66722 66723 66716 66749 66754
* 142 25
+ 161 907
= 66756 66757
* 394 8
+ 872 874
= 66759 66760
all 66761
spec 74 127 6562
spec 66762 5 66763
spec 66758 9819 66764
subst 66715 66719 66716 66755 66765
subst 66715 66716 66690 66717 66766
refl 66712
law 66768
subst 66714 66706 66690 66767 66769
+ 1 66709
= 66710 66771
= 66708 1
* 51 9819
+ 1479 66774
+ 9391 65429
= 66776 1
+ 5 66774
+ 17 65429
= 66779 25
spec 56 9819 6562
refl 66778
law 66782
subst 66780 66774 9819 66781 66783
+ 1 65429
= 66776 66785
refl 66775
law 66787
subst 66786 1479 5 36522 66788
subst 66777 66778 66695 66784 66789
spec 65449 9819 65450
subst 66773 66775 66695 66790 66791
refl 66707
law 66793
subst 66772 66705 66695 66792 66794
subst 66711 66712 66699 66770 66795
spec 57525 66695 57526
subst 66698 66707 66699 66796 66797
subst 66698 66699 66692 66704 66798
* 2958 1753
* 44163 53754
= 66801 57523
= 53754 1
* 42369 5
* 2958 17
= 66805 1
+ 1479 69
+ 9391 378
= 66808 1
+ 5 69
+ 17 378
= 66811 25
refl 66810
law 66813
subst 66812 69 9819 41757 66814
= 66808 41761
refl 66807
law 66817
subst 66816 1479 5 36522 66818
subst 66809 66810 66695 66815 66819
= 65523 65526
spec 44154 17 44155
spec 66821 5 66822
subst 66806 66807 66695 66820 66823
= 53754 6336
= 313 1
spec 60882 51 60883
= 1 9301
= 9301 1
= 9310 208
refl 44070
law 66831
subst 66830 43807 17 43809 66832
addS 17 0
law 66834
subst 66829 44070 183 66833 66835
refl 44067
law 66837
subst 66828 44067 183 66836 66838
subst 66826 44067 42369 66827 66839
refl 1753
law 66841
subst 66825 183 42369 66840 66842
subst 66803 66804 66695 66824 66843
refl 66800
law 66845
subst 66802 1753 66695 66844 66846
* 1 53754
= 66685 66848
subst 66849 313 2958 9333 66688
subst 66694 66800 66696 66847 66850
subst 66694 66696 66692 66799 66851
subst 66693 66684 66692 66852 66688
* 42369 57503
+ 17 1142
* 2958 66855
= 66856 1
+ 9819 66254
+ 57503 66858
+ 1147 66348
+ 66855 66860
= 66861 1
+ 6083 66858
+ 5 66863
+ 1142 66860
+ 17 66865
= 66866 25
= 66865 1
+ 9819 66716
+ 1142 66348
+ 1147 66870
= 66871 41777
refl 66869
law 66873
subst 66872 66716 66690 66717 66874
+ 1142 41777
+ 1147 41747
= 66876 66877
+ 1614 8
+ 5 6142
= 66879 66880
all 66881
spec 34 6083 6562
spec 66882 9819 66883
spec 66878 66254 66884
subst 66868 66869 66691 66875 66885
refl 66864
law 66887
subst 66867 66863 66691 66886 66888
+ 66855 1
+ 17 41747
= 66890 66891
spec 44012 6083 44013
spec 66892 66858 66893
subst 66862 66864 66692 66889 66894
* 51 57503
* 17 57503
+ 66896 66897
* 51 66855
* 127 66855
+ 66899 66900
= 66901 1
+ 57503 66897
+ 66855 66900
= 66904 66890
= 66900 1
+ 69 66384
* 127 1142
+ 378 66908
= 66909 1
+ 9819 66384
+ 1147 66908
= 66912 41777
= 66908 1
* 9819 127
spec 48679 127 48680
* 378 142
= 66917 8989
refl 66394
law 66919
subst 66918 69 9819 41757 66920
= 1 66917
spec 60665 127 60666
subst 66922 66394 66384 66923 66920
subst 66914 66394 66915 66921 66924
subst 66914 66915 66254 66916 66925
refl 66911
law 66927
subst 66913 66384 66254 66926 66928
+ 1 66908
= 66909 66930
refl 66907
law 66932
subst 66931 69 9819 41757 66933
subst 66910 66911 66858 66929 66934
* 127 25
+ 378 268
= 66936 66937
spec 64926 5 64927
spec 66938 6083 66939
subst 66906 66907 66858 66935 66940
refl 66903
law 66942
subst 66905 66897 66858 66941 66943
+ 1 66900
= 66901 66945
= 66899 1
+ 1479 66066
* 51 1142
+ 9391 66949
= 66950 1
+ 5 66066
+ 17 66949
= 66953 25
spec 56 6083 6562
refl 66952
law 66956
subst 66954 66066 6083 66955 66957
+ 1 66949
= 66950 66959
refl 66948
law 66961
subst 66960 1479 5 36522 66962
subst 66951 66952 57503 66958 66963
spec 65449 6083 65450
subst 66947 66948 57503 66964 66965
refl 66898
law 66967
subst 66946 66896 57503 66966 66968
subst 66902 66903 66859 66944 66969
spec 66821 57503 66822
subst 66857 66898 66859 66970 66971
subst 66857 66859 66692 66895 66972
* 42369 6514
* 2958 44504
= 66975 65523
refl 66974
law 66977
subst 66976 6514 57503 57533 66978
* 1 44504
= 66681 66980
refl 66675
law 66982
subst 66981 183 42369 66840 66983
subst 66683 66974 66854 66979 66984
subst 66683 66854 66692 66973 66985
subst 66683 66692 66684 66853 66986
subst 66683 66684 53983 66689 66987
subst 66682 66675 53983 66988 66983
* 62555 1
= 66990 66558
= 1 66678
= 66678 1
* 542 313
* 66994 53983
* 5585 62555
* 1 62555
= 66996 66997
spec 49190 313 49191
refl 66995
law 67000
subst 66998 66994 53983 66999 67001
= 1 66996
* 5585 1
* 549 601
= 67004 67005
spec 49216 313 49217
spec 67006 53983 67007
subst 67003 66995 66676 67008 67001
subst 66993 66995 66507 67002 67009
refl 66676
law 67011
subst 66992 66676 66507 67010 67012
refl 66508
law 67014
subst 66991 66507 66676 67013 67015
subst 66680 53983 66675 66989 67016
* 44504 1
* 55969 67018
* 66681 4678
= 67019 67020
* 56015 59
* 598 3368
= 67022 67023
all 67024
* 13016 59
* 1677 70
= 67026 67027
all 67028
all 67029
spec 384 183 6562
spec 67030 542 67031
spec 67025 6514 67032
spec 67021 66541 67033
subst 66674 66677 66508 67017 67034
refl 66562
law 67036
subst 66673 66562 66508 67035 67037
refl 66556
law 67039
subst 66672 66508 66562 67038 67040
subst 66561 66564 66547 66670 67041
+ 66553 1
= 66554 67043
refl 66552
law 67045
subst 67044 66506 66509 6562 67046
subst 66555 66556 66547 67042 67047
+ 66534 1
* 62556 67049
+ 66553 66648
= 67050 67051
* 66523 8
+ 66524 66654
= 67053 67054
all 67055
spec 74 53984 6562
spec 67056 66542 67057
spec 67052 1 67058
subst 66550 66552 66547 67048 67059
mp 66548 66549 67060
intro 67061
mp 66540 66544 67062
intro 67063
mp 66532 6562 67064
intro 67065
gen 67066
mp 66512 66521 67067
intro 67068
dne 67069
mp 66505 6562 67070
intro 67071
gen 67072
mp 66452 66496 67073
intro 67074
dne 67075
mp 66449 6562 67076
intro 67077
gen 67078
mp 408 6562 67079
intro 67080
dne 67081
intro 67082
intro 67083
intro 67084
intro 67085
gen 67086
gen 67087
gen 67088
gen 67089
mp 431 66439 67090
intro 67091
* 1001 69
= 67093 1
* 127 83
* 127 69
* 142 67096
= 67097 1
* 127 43044
* 161 163
= 1 67100
spec 58768 70 58769
refl 380
law 67103
subst 67101 380 67099 67102 67104
= 67097 907
= 67096 1
* 17 163
= 1 67108
= 67108 1
= 67108 70
refl 43044
law 67112
subst 67111 70 6336 44128 67113
subst 67110 66382 66250 66403 67114
subst 67109 43044 66250 67115 67113
* 17 64
= 66718 1
* 1 69
= 66727 59
refl 67119
law 67121
subst 67120 69 9819 41757 67122
* 6336 5
spec 58871 5 58872
* 70 5
= 66735 6336
refl 67126
law 67128
subst 67127 70 6336 44128 67129
= 1 66735
spec 11685 5 58882
subst 67131 67126 67117 67132 67129
subst 67118 67126 67124 67130 67133
subst 67118 67124 67119 67125 67134
subst 67118 67119 66250 67123 67135
= 67096 268
refl 83
law 67138
subst 67137 59 64 43051 67139
subst 67107 67117 66250 67136 67140
subst 67107 66250 43044 67116 67141
refl 67095
law 67143
subst 67106 83 43044 67142 67144
subst 67098 67099 380 67105 67145
spec 65374 59 65375
subst 67094 67095 380 67146 67147
gen 67148
gen 67149
gen 67150
gen 67151
mp 385 67092 67152
intro 67153
* 17 1406
s 67155
= 2313 67156
imp 67157 89
all 67158
imp 67159 89
s 59
* 6 67161
= 67162 371
spec 67158 67161 6562
s 64
* 208 67165
* 1 56655
s 67167
= 67166 67168
* 6 5
s 67170
* 16749 67171
= 67172 1
+ 56655 67167
+ 56655 67174
+ 56655 67175
+ 1 67176
+ 1 67177
+ 1 67178
+ 51 67179
+ 51 67180
* 208 57109
s 67182
* 6 1311
s 67184
= 1 67185
= 67185 1
+ 67180 51
+ 369 370
+ 369 67189
+ 369 67190
+ 5 67191
+ 5 67192
+ 5 67193
+ 51 67194
+ 67195 51
= 67196 1
+ 67179 51
+ 51 67198
+ 67194 51
+ 51 67200
= 67201 246
= 67200 1
+ 51 67178
+ 1 67204
spec 65479 67178 65481
+ 67178 51
+ 1 67207
+ 67193 51
+ 5 67209
= 67210 8
= 67209 1
+ 51 67177
+ 1 67213
spec 65479 67177 65481
+ 67177 51
+ 1 67216
+ 67192 51
+ 5 67218
= 67219 8
= 67218 1
+ 51 67176
+ 1 67222
spec 65479 67176 65481
+ 67176 51
+ 1 67225
+ 67191 51
+ 5 67227
= 67228 8
= 67227 1
+ 51 67175
+ 56655 67231
+ 369 246
= 67233 57895
spec 57886 51 57887
spec 67234 67175 67235
+ 67175 51
+ 56655 67237
+ 67190 51
+ 369 67239
= 67240 1317
= 67239 1
+ 51 67174
+ 56655 67243
spec 67234 67174 67235
+ 67174 51
+ 56655 67246
+ 67189 51
+ 369 67248
= 67249 1317
= 67248 1
+ 51 67167
+ 56655 67252
spec 67234 67167 67235
+ 67167 51
+ 56655 67255
+ 370 51
+ 369 67257
= 67258 1317
+ 370 1
+ 1 370
= 67260 67261
spec 15 67167 6562
spec 67262 51 67263
refl 67256
law 67265
subst 67259 67255 67252 67264 67266
+ 67189 1
+ 369 67260
= 67268 67269
+ 1406 5
+ 67271 1
= 67272 57883
all 67273
spec 23 56655 6562
spec 67274 67167 67275
spec 67270 51 67276
subst 67251 67256 67253 67267 67277
subst 67251 67253 67243 67254 67278
refl 67247
law 67280
subst 67250 67246 67243 67279 67281
+ 67190 1
+ 369 67268
= 67283 67284
spec 67274 67174 67275
spec 67285 51 67286
subst 67242 67247 67244 67282 67287
subst 67242 67244 67231 67245 67288
refl 67238
law 67290
subst 67241 67237 67231 67289 67291
+ 67191 1
+ 369 67283
= 67293 67294
spec 67274 67175 67275
spec 67295 51 67296
subst 67230 67238 67232 67292 67297
subst 67230 67232 67222 67236 67298
refl 67226
law 67300
subst 67229 67225 67222 67299 67301
+ 67192 1
+ 5 67293
= 67303 67304
spec 22 67176 64153
spec 67305 51 67306
subst 67221 67226 67223 67302 67307
subst 67221 67223 67213 67224 67308
refl 67217
law 67310
subst 67220 67216 67213 67309 67311
+ 67193 1
+ 5 67303
= 67313 67314
spec 22 67177 64153
spec 67315 51 67316
subst 67212 67217 67214 67312 67317
subst 67212 67214 67204 67215 67318
refl 67208
law 67320
subst 67211 67207 67204 67319 67321
+ 67194 1
+ 5 67313
= 67323 67324
spec 22 67178 64153
spec 67325 51 67326
subst 67203 67208 67205 67322 67327
subst 67203 67205 67180 67206 67328
refl 67199
law 67330
subst 67202 67198 67180 67329 67331
+ 67195 1
+ 51 67323
= 67333 67334
spec 49947 67179 49948
spec 67335 51 67336
subst 67197 67199 67181 67332 67337
s 67180
= 1 67196
+ 67180 0
s 67341
+ 67195 0
s 67343
= 67344 208
add0 67180
law 67346
refl 67342
law 67348
subst 67345 67341 67180 67347 67349
addS 67180 0
law 67351
subst 67197 67342 67339 67350 67352
refl 67188
law 67354
subst 67340 67188 67339 67353 67355
= 67185 208
= 67184 1
* 246 57788
+ 5 369
+ 5 67360
+ 51 67361
* 42359 67362
= 67363 1
+ 1 67175
+ 57788 67365
+ 5 67190
+ 67362 67367
= 67368 1
+ 57787 67365
+ 51 67370
+ 67361 67367
+ 51 67372
= 67373 246
= 67372 1
+ 57786 67365
+ 1 67376
+ 67360 67367
+ 5 67378
= 67379 8
= 67378 1
+ 56655 67365
+ 1 67382
+ 369 67367
+ 5 67384
= 67385 8
spec 57882 67175 57888
refl 67383
law 67388
subst 67386 67382 67177 67387 67389
+ 67360 1
= 67391 57881
spec 22 56655 64153
spec 67392 67365 67393
subst 67381 67383 67178 67390 67394
refl 67377
law 67396
subst 67380 67376 67178 67395 67397
+ 67361 1
+ 5 67391
= 67399 67400
spec 22 57786 64153
spec 67401 67365 67402
subst 67375 67377 67179 67398 67403
refl 67371
law 67405
subst 67374 67370 67179 67404 67406
+ 67362 1
+ 51 67399
= 67408 67409
spec 49947 57787 49948
spec 67410 67365 67411
subst 67369 67371 67180 67407 67412
* 51 57788
* 1 57788
+ 67414 67415
* 51 67362
* 5 67362
+ 67417 67418
= 67419 1
+ 57788 67415
+ 67362 67418
= 67422 67408
= 67418 1
* 1 57787
+ 52 67425
* 5 67361
+ 33049 67427
= 67428 1
+ 1 67425
+ 5 67427
= 67431 8
= 67427 1
* 1 57786
+ 56655 67434
* 5 67360
+ 369 67436
= 67437 1317
* 5 8
+ 369 59
= 67439 67440
spec 73 1 44237
spec 67441 56655 67442
refl 67435
law 67444
subst 67438 67434 67174 67443 67445
spec 67441 57786 67442
subst 67433 67435 67175 67446 67447
refl 67430
law 67449
subst 67432 67425 67175 67448 67450
+ 1 67427
= 67428 67452
refl 67426
law 67454
subst 67453 52 1 44245 67455
subst 67429 67430 67365 67451 67456
spec 44252 57787 44253
subst 67424 67426 67365 67457 67458
refl 67421
law 67460
subst 67423 67415 67365 67459 67461
+ 1 67418
= 67419 67463
= 67417 1
* 51 57787
+ 1297 67466
* 51 67361
+ 1297 67468
= 67469 1
+ 51 67466
+ 51 67468
= 67472 246
= 67468 1
* 51 57786
+ 55 67475
* 51 67360
+ 1479 67477
= 67478 1
+ 1 67475
+ 5 67477
= 67481 8
= 67477 1
* 51 56655
+ 55 67484
* 51 369
+ 1479 67486
= 67487 1
+ 1 67484
+ 5 67486
= 67490 8
spec 56 56655 6562
refl 67489
law 67493
subst 67491 67484 56655 67492 67494
+ 1 67486
= 67487 67496
refl 67485
law 67498
subst 67497 55 1 13479 67499
subst 67488 67489 57786 67495 67500
spec 51370 1 51371
spec 51369 56655 67502
subst 67483 67485 57786 67501 67503
refl 67480
law 67505
subst 67482 67475 57786 67504 67506
+ 1 67477
= 67478 67508
refl 67476
law 67510
subst 67509 55 1 13479 67511
subst 67479 67480 57787 67507 67512
spec 51369 57786 67502
subst 67474 67476 57787 67513 67514
refl 67471
law 67516
subst 67473 67466 57787 67515 67517
+ 1 67468
= 67469 67519
refl 67467
law 67521
subst 67520 1297 51 33282 67522
subst 67470 67471 57788 67518 67523
spec 56469 57787 56470
subst 67465 67467 57788 67524 67525
refl 67416
law 67527
subst 67464 67414 57788 67526 67528
subst 67420 67421 67366 67462 67529
spec 44153 57788 57840
subst 67364 67416 67366 67530 67531
subst 67364 67366 67180 67413 67532
* 246 57109
* 42359 1311
= 67535 44151
refl 67534
law 67537
subst 67536 57109 57788 57856 67538
* 1 1311
= 67184 67540
refl 67182
law 67542
subst 67541 208 246 42413 67543
subst 67358 67534 67359 67539 67544
subst 67358 67359 67180 67533 67545
refl 67183
law 67547
subst 67357 67182 67180 67546 67548
subst 67187 67339 67188 67356 67549
subst 67187 67188 67181 67338 67550
subst 67186 67183 67181 67551 67548
+ 51 57786
* 56444 67553
+ 51 42359
+ 51 67360
* 67555 67556
= 67557 1
+ 1 67365
+ 51 67559
+ 67553 67560
+ 5 67367
+ 51 67562
+ 67556 67563
= 67564 1
+ 57786 67560
+ 51 67566
+ 67360 67563
+ 51 67568
= 67569 246
= 67568 1
+ 56655 67560
+ 1 67572
+ 369 67563
+ 5 67574
= 67575 8
= 67574 1
+ 56655 67559
+ 51 67578
+ 369 67562
+ 51 67580
= 67581 246
= 67580 1
spec 57882 67365 57888
subst 67583 67383 67178 67390 67584
refl 67579
law 67586
subst 67582 67578 67178 67585 67587
spec 67234 67559 67235
subst 67577 67579 67204 67588 67589
refl 67573
law 67591
subst 67576 67572 67204 67590 67592
spec 67392 67560 67393
subst 67571 67573 67205 67593 67594
subst 67571 67205 67180 67206 67595
refl 67567
law 67597
subst 67570 67566 67180 67596 67598
+ 67556 1
+ 51 67391
= 67600 67601
spec 49947 57786 49948
spec 67602 67560 67603
subst 67565 67567 67181 67599 67604
* 51 67553
* 246 67553
+ 67606 67607
* 51 67556
* 42359 67556
+ 67609 67610
= 67611 1
+ 67553 67607
+ 67556 67610
= 67614 67600
= 67610 1
+ 1 67174
+ 67553 67617
+ 5 67189
+ 67556 67619
= 67620 1
+ 57786 67617
+ 51 67622
+ 67360 67619
+ 51 67624
= 67625 246
= 67624 1
+ 56655 67617
+ 1 67628
+ 369 67619
+ 5 67630
= 67631 8
spec 57882 67174 57888
refl 67629
law 67634
subst 67632 67628 67365 67633 67635
spec 67392 67617 67393
subst 67627 67629 67559 67636 67637
refl 67623
law 67639
subst 67626 67622 67559 67638 67640
spec 67602 67617 67603
subst 67621 67623 67560 67641 67642
* 1 67553
+ 67606 67644
* 5 67556
+ 67609 67646
= 67647 1
+ 67553 67644
+ 67556 67646
= 67650 67600
= 67646 1
+ 52 67434
+ 33049 67436
= 67654 1
+ 1 67434
+ 5 67436
= 67657 8
refl 67656
law 67659
subst 67658 67434 67174 67443 67660
+ 1 67436
= 67654 67662
refl 67653
law 67664
subst 67663 52 1 44245 67665
subst 67655 67656 67617 67661 67666
spec 44252 57786 44253
subst 67652 67653 67617 67667 67668
refl 67649
law 67670
subst 67651 67644 67617 67669 67671
+ 1 67646
= 67647 67673
= 67609 1
+ 1297 67475
+ 1297 67477
= 67677 1
+ 51 67475
+ 51 67477
= 67680 246
refl 67679
law 67682
subst 67681 67475 57786 67504 67683
= 67677 67508
refl 67676
law 67686
subst 67685 1297 51 33282 67687
subst 67678 67679 67553 67684 67688
spec 56469 57786 56470
subst 67675 67676 67553 67689 67690
refl 67645
law 67692
subst 67674 67606 67553 67691 67693
subst 67648 67649 67618 67672 67694
spec 44153 67553 57840
subst 67616 67645 67618 67695 67696
subst 67616 67618 67560 67643 67697
refl 67613
law 67699
subst 67615 67607 67560 67698 67700
+ 1 67610
= 67611 67702
refl 67608
law 67704
subst 67703 67606 67553 67691 67705
subst 67612 67613 67561 67701 67706
* 67555 1
+ 55 44151
= 67708 67709
spec 44154 246 44155
spec 67710 67553 67711
subst 67558 67608 67561 67707 67712
subst 67558 67561 67181 67605 67713
* 208 1
s 67715
* 56444 67716
* 67555 67171
= 67718 67708
= 67171 1
+ 57786 51
+ 67360 51
= 67722 1
+ 1 57858
spec 65479 56655 65481
+ 1 57903
+ 5 57905
= 67727 8
refl 67726
law 67729
subst 67728 57903 57858 57904 67730
spec 67392 51 67393
subst 67723 67726 67724 67731 67732
subst 67723 67724 67553 67725 67733
s 57786
= 1 67722
+ 57786 0
s 67737
+ 67360 0
s 67739
= 67740 208
add0 57786
law 67742
refl 67738
law 67744
subst 67741 67737 57786 67743 67745
addS 57786 0
law 67747
subst 67723 67738 67735 67746 67748
refl 67721
law 67750
subst 67736 67721 67735 67749 67751
= 67171 208
= 67170 1
* 246 1
* 42359 5
= 67756 1
+ 55 56655
+ 1479 369
= 67759 57808
refl 67758
law 67761
subst 67760 55 1 13479 67762
spec 44153 1 57840
subst 67757 67758 57786 67763 67764
= 67170 64
refl 67715
law 67767
subst 67766 208 246 42413 67768
subst 67754 67755 57786 67765 67769
refl 67716
law 67771
subst 67753 67715 57786 67770 67772
subst 67720 67735 67721 67752 67773
subst 67720 67721 67553 67734 67774
refl 67717
law 67776
subst 67719 67716 67553 67775 67777
* 1 67171
= 67172 67779
s 208
= 16749 1
+ 246 51
+ 42359 51
= 67784 1
+ 51 42392
+ 51 42395
= 67787 246
refl 67786
law 67789
subst 67788 42392 246 42394 67790
spec 49946 51 57794
subst 67785 67786 56444 67791 67792
s 246
= 1 67784
+ 246 0
s 67796
+ 42359 0
s 67798
= 67799 208
add0 246
law 67801
refl 67797
law 67803
subst 67800 67796 246 67802 67804
addS 246 0
law 67806
subst 67785 67797 67794 67805 67807
refl 67783
law 67809
subst 67795 67783 67794 67808 67810
= 16749 208
refl 67781
law 67813
subst 67812 208 246 42413 67814
subst 67782 67794 67783 67811 67815
subst 67782 67783 56444 67793 67816
* 67781 67716
refl 67818
law 67819
subst 67780 67781 56444 67817 67820
subst 67173 67717 67554 67778 67821
subst 67173 67554 67181 67714 67822
subst 67173 67181 67183 67552 67823
subst 67169 208 5 61755 67824
mp 67163 67164 67825
intro 67826
mp 67160 6562 67827
intro 67828
gen 67829
mp 211 61748 67830
intro 67831
dne 67832
intro 67833
gen 67834
mp 377 67154 67835
intro 67836
mp 207 47239 60112
intro 67838
gen 67839
mp 368 67837 67840
intro 67841
imp 346 89
all 67843
= 62926 17
imp 67845 89
all 67846
imp 67847 89
imp 67848 89
imp 646 67849
imp 67850 89
imp 67851 89
all 67852
imp 67853 89
* 208 5
spec 330 67855 6562
spec 67854 17 67856
imp 654 89
all 67858
imp 67859 89
spec 67858 1 6562
imp 62933 654
* 411 1
+ 67863 5
= 67864 542
imp 67865 89
all 67866
imp 67867 89
imp 67868 89
imp 53719 67869
imp 67870 89
imp 67871 53728
all 67872
= 339 549
imp 67874 89
all 67875
imp 67876 89
imp 67877 89
imp 337 67878
imp 67879 89
= 549 348
imp 67881 89
all 67882
imp 67883 89
imp 67884 89
imp 337 67885
imp 67886 89
imp 67880 67887
all 67888
all 67889
spec 359 127 6562
spec 67890 17 67891
spec 67873 5 67892
spec 67862 1 67893
mp 346 67894 6562
mp 355 67861 67895
intro 67896
mp 67860 6562 67897
intro 67898
gen 67899
mp 67844 67857 67900
intro 67901
dne 67902
gen 67903
gen 67904
gen 67905
mp 366 67842 67906
intro 67907
mp 345 6562 63072
intro 67909
dne 67910
mp 337 6562 67911
mp 343 6562 6562
intro 67913
intro 67914
mp 345 6562 67915
intro 67916
dne 67917
spec 494 1 6562
= 1 63085
subst 67920 339 142 6562 63093
subst 6809 339 348 63094 67921
mp 349 67919 67922
intro 67923
mp 496 6562 67924
intro 67925
gen 67926
mp 342 67918 67927
intro 67928
dne 67929
mp 352 67912 67930
intro 67931
intro 67932
gen 67933
gen 67934
gen 67935
gen 67936
mp 360 67908 67937
intro 67938
= 319 183
imp 67940 89
all 67941
imp 67942 89
imp 67943 89
imp 317 67944
imp 67945 89
imp 67946 89
all 67947
imp 67948 89
imp 329 67949
all 67950
= 61756 0
imp 67952 89
all 67953
imp 67954 89
imp 67955 89
imp 54906 67956
imp 67957 89
imp 67958 89
all 67959
imp 67960 89
ind 329
+ 58 0
= 67963 0
imp 67964 89
all 67965
imp 67966 89
imp 67967 89
imp 250 67968
imp 67969 89
spec 67959 0 6562
mp 250 6562 66454
* 208 0
+ 67973 0
= 67974 0
spec 67965 0 6562
* 6 0
+ 67977 0
= 67978 1
mul0 208
law 67980
add0 67973
law 67982
subst 67979 67973 0 67981 67983
mp 67975 67976 67984
intro 67985
mp 67967 67972 67986
intro 67987
mp 67970 67971 67988
intro 67989
mp 67961 67962 67990
+ 601 5
= 67992 313
imp 67993 89
all 67994
imp 67995 89
imp 67996 89
imp 48247 67997
imp 67998 89
imp 67999 89
all 68000
imp 68001 89
mp 323 6562 6562
intro 68003
intro 68004
mp 325 6562 68005
intro 68006
dne 68007
+ 49434 5
= 68009 591
imp 68010 89
all 68011
imp 68012 89
imp 68013 89
imp 61782 68014
imp 68015 89
imp 68016 89
all 68017
imp 68018 89
= 6 313
imp 68020 89
= 17253 591
imp 68022 89
all 68023
imp 68024 89
+ 601 183
= 68026 313
imp 68027 89
all 68028
imp 68029 89
imp 68030 89
imp 68025 68031
imp 68032 89
spec 68017 6 6562
imp 44065 89
imp 68035 47590
imp 13206 68036
spec 225 6 6562
spec 68037 313 68038
mp 62329 68039 6562
mp 68021 68040 6562
mp 68025 6562 68041
+ 318 6
= 68043 183
spec 68028 1 6562
+ 598 183
= 68046 1
s 319
s 63115
= 68049 208
refl 68048
law 68051
subst 68050 319 17 6562 68052
addS 318 5
law 68054
subst 68047 68048 183 68053 68055
mp 68044 68045 68056
intro 68057
mp 68030 68042 68058
intro 68059
mp 68033 68034 68060
intro 68061
mp 68019 6562 68062
intro 68063
+ 601 0
= 68065 313
imp 68066 89
all 68067
imp 68068 89
imp 68069 89
imp 4093 68070
imp 68071 89
spec 68017 0 6562
spec 250 127 6562
mp 4093 6562 68074
* 313 208
+ 68076 0
= 68077 183
spec 68067 208 6562
+ 63503 0
= 68080 1
+ 318 313
= 63350 1
+ 64 1
+ 64 183
= 68084 68085
= 1 591
= 1 183
refl 6
law 68089
subst 68088 6 313 6562 68090
refl 313
law 68092
subst 68087 313 6 68091 68093
+ 58 6
refl 68095
law 68096
subst 68086 6 313 68094 68097
subst 68083 68043 183 68056 68098
mulS 313 1
law 68100
add0 68076
law 68102
subst 68081 68076 68082 68101 68103
subst 68081 68082 183 68099 68104
mp 68078 68079 68105
intro 68106
mp 68069 68075 68107
intro 68108
mp 68072 68073 68109
intro 68110
mp 68019 6562 68111
intro 68112
mp 68021 68064 68113
intro 68114
dne 68115
mp 68019 6562 68116
intro 68117
gen 68118
mp 322 68008 68119
intro 68120
dne 68121
intro 68122
mp 325 6562 63242
intro 68124
dne 68125
mp 317 68123 68126
mp 68002 6562 68127
intro 68128
gen 68129
mp 328 6562 68130
intro 68131
dne 68132
intro 68133
gen 68134
mp 67951 67991 68135
gen 68136
mp 331 67939 68137
intro 68138
imp 47595 298
imp 259 68140
all 68141
imp 68142 302
imp 68143 89
imp 68144 89
imp 259 68145
imp 68146 89
imp 68147 89
all 68148
imp 68149 89
imp 310 68150
all 68151
imp 749 298
imp 259 68153
all 68154
imp 68155 215
imp 68156 89
imp 68157 89
imp 259 68158
imp 68159 89
imp 68160 89
all 68161
imp 68162 89
ind 310
= 59 183
imp 68165 89
all 68166
imp 68167 89
imp 749 68168
imp 259 68169
all 68170
imp 117 89
imp 68171 68172
imp 68173 89
imp 68174 89
imp 250 68175
imp 68176 89
spec 68161 208 6562
spec 196 0 6562
spec 7308 1 7309
spec 7307 0 68180
mp 259 68181 6562
mp 749 68182 6562
mp 4623 68179 68183
intro 68184
dne 68185
intro 68186
intro 68187
gen 68188
mp 68171 6562 68189
mp 117 68190 62908
intro 68191
mp 68174 67972 68192
intro 68193
mp 68177 68178 68194
intro 68195
mp 68163 68164 68196
= 8 591
imp 68198 89
all 68199
imp 68200 89
imp 68201 298
imp 259 68202
all 68203
imp 68204 56935
imp 68205 89
imp 68206 89
imp 259 68207
imp 68208 89
imp 68209 89
all 68210
imp 68211 89
* 5 183
= 246 68213
imp 68214 89
all 68215
imp 68216 89
* 17 313
= 59 68218
imp 68219 89
all 68220
imp 68221 89
imp 47595 68222
imp 259 68223
all 68224
= 128 68213
imp 68226 89
all 68227
imp 68228 89
imp 68229 89
imp 68225 68230
imp 68231 89
imp 68232 89
imp 68217 68233
imp 68234 89
spec 68210 57850 6562
spec 265 6 9790
mp 259 68237 6562
spec 250 5 6562
mp 30313 68238 68239
mp 68217 6562 68240
imp 68088 89
spec 58304 183 58306
imp 393 446
imp 259 68244
spec 68245 1 6562
mp 259 68246 6562
spec 281 17 59049
spec 224 183 58000
mp 47595 68249 6562
mp 68242 68250 6562
mp 317 68248 68251
mp 294 68247 68252
mp 298 68243 68253
mp 68222 6562 68254
intro 68255
= 64 68213
spec 68220 5 6562
= 6336 68218
subst 1243 1 183 6562 9498
* 1 313
= 318 68261
spec 66 183 6562
spec 68262 5 68263
subst 68259 183 1 68260 68264
mp 68257 68258 68265
intro 68266
mp 68222 6562 68267
intro 68268
mp 68242 68256 68269
intro 68270
dne 68271
intro 68272
intro 68273
gen 68274
mp 68225 6562 68275
= 8 68213
imp 68277 89
all 68278
imp 68279 89
spec 58074 1 58075
spec 42496 57850 68281
mp 136 68282 6562
spec 289 1 6562
spec 288 6 68284
mp 30313 68285 68239
mp 68280 68283 68286
mp 68229 68276 68287
intro 68288
mp 68232 68241 68289
intro 68290
mp 68235 68236 68291
intro 68292
intro 68293
mp 136 6562 6562
intro 68295
intro 68296
mp 303 6562 68297
intro 68298
dne 68299
mp 136 68294 68300
intro 68301
mp 301 6562 6562
intro 68303
intro 68304
mp 303 6562 68305
intro 68306
dne 68307
mp 301 68302 68308
intro 68309
mp 304 6562 6562
intro 68311
intro 68312
mp 306 6562 68313
intro 68314
dne 68315
mp 304 68310 68316
intro 68317
mp 306 6562 62295
intro 68319
dne 68320
mp 259 68318 68321
intro 68322
mp 307 68323 6562
mp 68212 6562 68324
intro 68325
gen 68326
mp 309 6562 68327
intro 68328
dne 68329
intro 68330
gen 68331
mp 68152 68197 68332
gen 68333
mp 312 68139 68334
intro 68335
+ 33050 1
= 68337 69
imp 68338 89
all 68339
imp 68340 89
= 25 33050
imp 68342 89
all 68343
imp 68344 89
= 128 8494
imp 68346 89
all 68347
imp 68348 89
= 8500 5
imp 68350 89
all 68351
imp 68352 89
imp 68353 136
imp 68349 68354
spec 42497 33049 42498
spec 68355 59 68356
= 5 33049
spec 63590 33049 63591
mp 68358 68359 46311
mp 68345 68357 68360
= 8500 163
imp 68362 89
all 68363
imp 68364 89
imp 259 68365
imp 48019 68366
= 162 905
imp 68368 89
all 68369
imp 68370 89
imp 123 68371
imp 9379 68372
all 68373
spec 56929 5 56930
spec 68374 51 68375
spec 68367 1 68376
mp 42342 68377 42511
mp 259 68378 6562
mp 68341 68361 68379
intro 68380
gen 68381
gen 68382
mp 290 68336 68383
intro 68384
+ 44067 1
= 68386 42395
imp 68387 89
all 68388
imp 68389 89
= 44187 18
imp 68391 89
all 68392
imp 68393 89
imp 68394 3633
all 68395
spec 181 5 6562
spec 68396 1 68397
spec 179 51 68398
= 184 42395
imp 68400 89
all 68401
imp 68402 89
= 68386 183
imp 68404 89
all 68405
imp 68406 89
+ 9301 1
= 68408 313
imp 68409 89
all 68410
imp 68411 89
= 68408 5
imp 68413 89
all 68414
imp 68415 89
imp 13206 68416
imp 68412 68417
+ 9306 1
= 68419 17
imp 68420 89
all 68421
imp 68422 89
= 68419 5
imp 68424 89
all 68425
imp 68426 89
imp 123 68427
imp 68423 68428
all 68429
spec 140 42395 6562
spec 68430 6 68431
spec 68418 42392 68432
= 42395 6
imp 44069 68416
spec 125 42395 6562
spec 68435 6 68436
subst 68088 6 42359 44083 68090
subst 44069 42359 6 68438 44066
mp 68434 68437 68439
mp 68407 68433 68440
= 7 42395
imp 68442 89
all 68443
imp 68444 89
spec 56762 42392 56763
mp 188 68446 6562
= 208 42392
spec 42389 42392 42390
subst 42396 42392 246 42394 42411
subst 42388 246 42392 68450 42413
mp 68448 68449 68451
mp 68445 68447 68452
mp 68403 68441 68453
mp 68390 68399 68454
intro 68455
gen 68456
gen 68457
mp 283 68385 68458
intro 68459
= 907 378
imp 68461 89
all 68462
imp 68463 89
* 127 64
= 68465 69
spec 68462 64 6562
* 142 9819
= 68468 1
subst 43035 268 17 6562 43038
spec 58855 5 58856
subst 43017 43013 68465 68471 43038
subst 68469 43013 69 68470 68472
mp 68466 68467 68473
intro 68474
mp 68464 6562 68475
intro 68476
gen 68477
mp 271 6562 68478
intro 68479
dne 68480
intro 68481
gen 68482
gen 68483
gen 68484
mp 280 68460 68485
intro 68486
+ 1297 1
= 68488 69
imp 68489 89
all 68490
imp 68491 89
= 68488 5
imp 68493 89
all 68494
imp 68495 89
imp 68496 259
imp 1301 68497
spec 7308 1297 7309
spec 68498 59 68499
= 51 1297
imp 9417 259
spec 125 51 6562
spec 68502 1297 68503
mp 68501 68504 33283
mp 1301 68500 68505
= 68488 163
imp 68507 89
all 68508
imp 68509 89
imp 259 68510
imp 523 68511
= 63771 905
imp 68513 89
all 68514
imp 68515 89
imp 123 68516
imp 389 68517
all 68518
spec 63786 5 63787
spec 68519 51 68520
spec 68512 1 68521
mp 255 68522 6562
mp 259 68523 6562
mp 68492 68506 68524
intro 68525
intro 68526
gen 68527
gen 68528
mp 267 68487 68529
intro 68530
gen 60133
mp 251 68531 68532
intro 68533
= 236 235
= 235 58727
imp 68536 47635
imp 2675 68537
= 58727 236
imp 68539 1016
imp 3633 68540
all 68541
spec 241 5 6562
spec 68542 17 68543
spec 68538 1 68544
mp 405 68545 56939
* 127 6
= 1 68547
refl 235
law 68549
subst 68548 235 236 6562 68550
mp 68535 68546 68551
subst 797 5 17 68552 9788
mp 37 6562 68553
intro 68554
= 58727 235
imp 68556 12893
imp 147 68557
* 142 208
= 68559 236
imp 68560 59672
imp 3627 68561
all 68562
spec 241 17 6562
spec 68563 5 68564
spec 68558 1 68565
mp 132 68566 6562
mp 237 68567 6562
mp 37 6562 68568
intro 68569
mp 56934 68555 68570
intro 68571
dne 68572
intro 68573
gen 68574
gen 68575
gen 68576
mp 245 68534 68577
intro 68578
= 57850 0
= 142 143
= 1 9311
refl 9309
law 68583
subst 68582 9309 127 9315 68584
subst 68581 0 1 44680 68585
subst 9495 128 17 6562 68586
intro 68587
= 68084 0
= 51459 0
imp 68590 206
spec 233 64 6562
spec 68591 1 68592
+ 9819 5
= 68594 1
= 1 68213
mulS 1 5
law 68597
refl 57850
law 68599
subst 68596 57850 68084 68598 68600
subst 68595 57850 0 6562 68601
mp 68589 68593 68602
mp 206 68588 68603
intro 68604
+ 68547 57850
+ 68547 0
= 68606 68607
+ 1 68213
= 68609 14650
= 68213 0
imp 68610 68611
+ 1 68218
= 68613 13
= 68218 5
imp 68614 68615
all 68616
spec 46 57850 6562
spec 68617 0 68618
spec 68612 68547 68619
* 142 183
+ 68621 68213
= 68622 1
* 128 6
* 41791 183
= 68625 1
* 17 6
* 127 183
= 68628 1
+ 68621 0
= 1 68630
add0 68547
law 68632
refl 68607
law 68634
subst 68631 68607 68547 68633 68635
= 1 68621
refl 68547
law 68638
subst 68637 68547 68627 6562 68639
subst 68629 68547 68607 68636 68640
* 1 183
= 68625 68642
refl 68624
law 68644
subst 68643 128 17 6562 68645
subst 68626 68627 68607 68641 68646
+ 6083 127
+ 64 68648
+ 1 68649
= 1 68625
* 45426 42359
+ 5 142
* 68653 42369
= 68654 1
+ 1 64
+ 68656 68648
+ 66695 1
+ 5 51459
= 68658 68659
spec 22 64 64153
spec 68660 68648 68661
* 1 42359
* 127 42359
+ 68663 68664
* 5 42369
* 142 42369
+ 68666 68667
= 68668 1
+ 68656 68664
+ 66695 68667
= 68671 68658
= 68667 1
+ 127 6083
spec 9303 6083 9304
+ 8494 163
+ 8075 161
= 68677 1
+ 127 163
+ 142 161
= 68680 143
refl 68679
law 68682
subst 68681 163 6083 41763 68683
= 68677 41782
refl 68676
law 68686
subst 68685 8494 127 9201 68687
subst 68678 68679 68674 68684 68688
* 142 246
+ 8075 907
= 68690 68691
spec 66762 51 66763
spec 68692 5 68693
subst 68673 68676 68674 68689 68694
subst 68673 68674 68648 68675 68695
refl 68670
law 68697
subst 68672 68664 68648 68696 68698
+ 1 68667
= 68668 68700
= 68666 1
+ 52 64
+ 33049 9819
+ 1 9819
= 68704 68705
refl 68703
law 68707
subst 68706 52 1 44245 68708
spec 44252 5 44253
subst 68702 68703 68656 68709 68710
refl 68665
law 68712
subst 68701 68663 68656 68711 68713
subst 68669 68670 68657 68699 68714
* 68653 1
+ 59 907
= 68716 68717
spec 79 127 28759
spec 68718 42359 68719
subst 68655 68665 68657 68715 68720
subst 68655 68657 68650 68662 68721
* 45426 6
* 68653 183
= 68724 68716
refl 68723
law 68726
subst 68725 6 42359 44083 68727
spec 9303 1 9304
subst 68643 128 45426 68729 68645
subst 68626 68723 68652 68728 68730
subst 68626 68652 68650 68722 68731
subst 68651 68624 68650 68732 68645
+ 68648 68656
+ 1142 142
+ 68735 66695
= 68736 1
+ 64 127
+ 1 68738
+ 6083 68739
+ 9819 142
+ 5 68741
+ 1142 68742
= 68743 1
+ 6083 68738
+ 1 68745
+ 1142 68741
+ 5 68747
= 68748 8
+ 1142 51459
+ 9819 41747
= 68750 68751
spec 66882 64 66883
spec 68752 127 68753
refl 68746
law 68755
subst 68749 68745 68649 68754 68756
spec 66882 1 66883
spec 65952 68738 68758
subst 68744 68746 68650 68757 68759
+ 127 68656
+ 6083 68761
+ 142 66695
+ 1142 68763
= 68764 41747
= 68763 1
+ 127 64
+ 1 68767
+ 142 9819
+ 5 68769
= 68770 8
spec 9303 64 9304
refl 68768
law 68773
subst 68771 68767 68738 68772 68774
spec 44170 64 64563
subst 68766 68768 68739 68775 68776
refl 68762
law 68778
subst 68765 68761 68739 68777 68779
+ 68735 1
+ 1142 143
= 68781 68782
+ 1614 5
+ 68784 1
= 68785 66879
all 68786
spec 23 6083 6562
spec 68787 127 68788
spec 68783 68656 68789
subst 68737 68762 68740 68780 68790
subst 68737 68740 68650 68760 68791
+ 68648 57850
+ 68735 68213
= 68794 68781
= 68213 1
= 68213 59
subst 68797 6 42359 44083 68600
subst 68796 68663 68656 68711 68798
refl 68793
law 68800
subst 68795 57850 68656 68799 68801
= 68622 68609
= 68621 1
= 68621 907
subst 68805 6 42359 44083 68639
subst 68804 68664 68648 68696 68806
refl 68606
law 68808
subst 68803 68547 68648 68807 68809
subst 68623 68793 68734 68802 68810
subst 68623 68734 68650 68792 68811
subst 68623 68650 68624 68733 68812
subst 68623 68624 68607 68647 68813
mp 68608 68620 68814
mp 68580 68605 68815
mp 12893 6562 68816
intro 68817
gen 68818
mp 131 6562 68819
intro 68820
dne 68821
intro 68822
intro 68823
gen 68824
gen 68825
gen 68826
mp 242 68579 68827
intro 68828
+ 5 208
= 68830 0
imp 68831 46768
imp 232 68832
all 68833
= 14650 0
imp 68835 1744
ind 232
mp 68836 68837 44744
= 9 0
nz 8
law 68840
s 18
= 68842 1
+ 17 6
= 1 68844
addS 5 1
law 68846
refl 68830
law 68848
subst 68845 68830 9 68847 68849
subst 68843 68830 0 6562 68850
mp 68839 68841 68851
intro 68852
dne 68853
intro 68854
intro 68855
gen 68856
mp 68834 68838 68857
gen 68858
mp 234 68829 68859
intro 68860
spec 54192 1 54193
mp 123 68862 6562
mp 202 68863 6562
mp 201 54705 68864
mp 219 68865 6562
mp 48382 54678 68866
intro 68867
dne 68868
intro 68869
intro 68870
gen 68871
gen 68872
mp 230 68861 68873
intro 68874
spec 1377 1 6562
= 47725 1
= 1 148
refl 150
law 68879
subst 68878 150 17 6562 68880
subst 777 17 150 68881 9434
= 47725 143
+ 51 45426
+ 127 208
+ 142 6
= 1 68886
= 68886 1
+ 142 42359
= 68889 1
+ 51 41791
= 68891 246
refl 44166
law 68893
subst 68892 128 45426 68729 68894
spec 44055 1 44061
subst 68890 44166 68884 68895 68896
= 68886 143
refl 68885
law 68899
subst 68898 208 246 42413 68900
subst 68888 44165 68884 68897 68901
subst 68887 68885 68884 68902 68900
+ 44163 5
= 68904 1
+ 44163 1
= 68906 44054
spec 49947 127 49948
spec 68907 1 68908
subst 68905 44166 68884 68895 68909
= 47725 13
refl 695
law 68912
subst 68911 313 2958 9333 68913
subst 68877 42435 68884 68910 68914
subst 68877 68884 68885 68903 68915
subst 68883 208 5 61755 68916
subst 68877 150 17 68882 68917
mp 2637 68876 68918
intro 68919
mp 1379 6562 68920
intro 68921
gen 68922
mp 211 47240 68923
intro 68924
dne 68925
mp 2640 6562 68926
intro 68927
= 127 128
= 1 9309
refl 43807
law 68931
subst 68930 43807 17 43809 68932
subst 68929 0 1 44680 68933
subst 33047 25 5 6562 68934
mp 37 6562 68935
intro 68936
dne 68937
mp 2640 6562 68938
intro 68939
mp 207 68928 68940
intro 68941
dne 68942
mp 2640 6562 68943
intro 68944
gen 68945
mp 122 6562 68946
intro 68947
dne 68948
intro 68949
intro 68950
gen 68951
gen 68952
mp 226 68875 68953
intro 68954
imp 1305 47563
all 68956
imp 221 68957
all 68958
imp 112 89
imp 68960 749
all 68961
ind 221
mp 112 6562 47195
intro 68964
dne 68965
intro 68966
gen 68967
mp 68962 68963 68968
spec 190 1 6562
spec 189 17 68970
spec 56936 1 6562
imp 665 59848
spec 190 17 6562
spec 68973 1 68974
mp 136 68975 6562
subst 13212 208 5 61755 68976
mp 2640 6562 68977
intro 68978
mp 302 68972 68979
mp 294 68971 68980
subst 68201 208 5 61755 68981
mp 47158 6562 68982
intro 68983
gen 68984
mp 211 47240 68985
intro 68986
dne 68987
mp 47563 6562 68988
intro 68989
spec 112 6 6562
subst 47595 0 1 44680 68991
mp 47563 6562 68992
intro 68993
mp 207 68990 68994
intro 68995
dne 68996
intro 68997
gen 68998
intro 68999
gen 69000
mp 68959 68969 69001
mp 222 68955 69002
intro 69003
imp 46768 89
= 6 208
imp 69006 89
all 69007
imp 69008 89
imp 69005 69009
imp 213 69010
all 69011
imp 1744 89
= 0 208
imp 69014 89
all 69015
imp 69016 89
imp 69013 69017
ind 213
mp 1744 6562 7454
intro 69020
dne 69021
intro 69022
mp 69018 69019 69023
= 208 208
spec 69007 1 6562
mp 69025 69026 46938
intro 69027
intro 69028
intro 69029
gen 69030
mp 69012 69024 69031
mp 214 69004 69032
intro 69033
spec 125 1 6562
spec 124 5 69035
subst 797 5 1 6562 9788
mp 1243 69036 69037
mp 219 54706 69038
mp 48382 54678 69039
intro 69040
intro 69041
gen 69042
gen 69043
mp 205 69034 69044
intro 69045
nz 1
law 69047
= 68830 42399
+ 1 6
= 69050 14650
= 6 0
imp 69051 69052
+ 1 183
= 69054 13
= 183 5
imp 69055 69056
all 69057
spec 46 208 6562
spec 69058 0 69059
spec 69053 5 69060
= 68844 1
= 1 43807
refl 42399
law 69064
subst 69063 42399 5 44073 69065
subst 66465 5 42399 69066 6562
+ 17 42359
= 69068 1
spec 43994 1 44000
subst 69069 49945 66462 66472 69070
= 68844 25
subst 69072 208 246 42413 68849
subst 69062 65478 66462 69071 69073
subst 69062 66462 7 66482 69074
subst 69062 7 42399 69067 69075
mp 69049 69061 69076
mp 46768 69048 69077
mp 89 6562 69078
intro 69079
gen 69080
mp 194 6562 69081
intro 69082
dne 69083
intro 69084
gen 69085
mp 197 69046 69086
intro 69087
spec 56758 1 6562
+ 313 5
= 69090 208
= 1 150
refl 25
law 69093
subst 69092 25 5 6562 69094
subst 797 5 25 69095 9788
= 69090 1
+ 51 42
s 25
= 1 43981
= 43981 1
+ 42 51
= 43988 1
+ 1 42369
spec 65479 17 65481
+ 1 44067
= 44002 8
refl 69106
law 69108
subst 69107 44067 42369 66827 69109
+ 43984 1
= 69111 43996
spec 22 17 64153
spec 69112 51 69113
subst 69103 69106 69104 69110 69114
subst 69103 69104 69098 69105 69115
s 42
= 1 43988
+ 42 0
s 69119
= 44021 208
add0 42
law 69122
refl 69120
law 69124
subst 69121 69119 42 69123 69125
addS 42 0
law 69127
subst 69103 69120 69117 69126 69128
refl 69102
law 69130
subst 69118 69102 69117 69129 69131
= 43981 208
refl 69099
law 69134
subst 69133 25 42 60884 69135
subst 69101 69117 69102 69132 69136
subst 69101 69102 69098 69116 69137
subst 69100 69099 69098 69138 69135
+ 2958 5
= 69140 1
= 44047 246
refl 43993
law 69143
subst 69142 25 42 60884 69144
= 42435 44166
spec 49947 17 49948
spec 69146 1 69147
subst 69141 43993 69098 69145 69148
= 69090 13
refl 184
law 69151
subst 69150 183 42369 66840 69152
subst 69097 42374 69098 69149 69153
subst 69097 69098 69099 69139 69154
subst 69091 25 5 69096 69155
mp 185 69089 69156
intro 69157
mp 56760 6562 69158
intro 69159
gen 69160
mp 122 6562 69161
intro 69162
dne 69163
intro 69164
gen 69165
gen 69166
mp 191 69088 69167
intro 69168
spec 145 1 6562
+ 128 5
= 69171 18
= 44187 128
imp 69173 42572
= 61867 8
imp 69175 42615
all 69176
spec 40 128 6562
spec 69177 17 69178
spec 69174 5 69179
+ 41791 17
= 69181 1
+ 1 43984
+ 148 5
= 1 69184
= 69184 1
+ 3438 5
= 69187 1
+ 5 45426
spec 32 127 64427
+ 17 41791
= 69191 25
refl 43996
law 69193
subst 69192 128 45426 68729 69194
spec 44010 1 44014
subst 69188 43996 69189 69195 69196
subst 69188 69189 69183 69190 69197
= 69184 13
refl 174
law 69200
subst 69199 150 43984 44037 69201
subst 69186 69111 69183 69198 69202
subst 69185 174 69183 69203 69201
+ 45426 5
+ 68653 17
= 69206 1
+ 1 150
+ 5 148
= 69209 8
refl 69208
law 69211
subst 69210 150 43984 44037 69212
+ 68653 1
= 69214 44169
spec 22 127 64153
spec 69215 5 69216
subst 69207 69208 69183 69213 69217
= 69181 42
refl 69171
law 69220
subst 69219 128 45426 68729 69221
subst 69182 69205 69183 69218 69222
subst 69182 69183 174 69204 69223
subst 69182 174 18 6562 69224
mp 69172 69180 69225
mp 129 69170 69226
intro 69227
mp 147 6562 69228
intro 69229
gen 69230
mp 177 6562 69231
intro 69232
dne 69233
intro 69234
gen 69235
gen 69236
gen 69237
mp 182 69169 69238
intro 69239
= 5868 161
imp 69241 89
all 69242
imp 69243 89
= 14666 5862
imp 69245 89
all 69246
imp 69247 89
+ 6083 907
+ 5862 69249
= 69250 161
spec 69246 69249 6562
+ 1142 64
+ 13621 69253
= 69254 6020
= 1 42654
refl 505
law 69257
subst 69256 505 142 6562 69258
subst 3617 142 505 69259 7461
* 42654 5
+ 1142 69261
+ 13621 69262
* 42654 1
= 69263 69264
= 1 41791
refl 128
law 69267
subst 69266 128 17 6562 69268
subst 777 17 128 69269 9434
= 69263 1
+ 6083 1614
+ 9767 69272
+ 64 69273
* 505 128
* 42654 41791
= 1 69276
= 69276 1
+ 5 394
* 69279 45426
+ 17 542
* 69281 68653
= 69282 1
+ 64 6083
+ 9767 1614
+ 69284 69285
+ 9819 1142
+ 3045 11658
+ 69287 69288
= 69289 1
+ 6083 69285
+ 64 69291
+ 1142 69288
+ 9819 69293
= 69294 51459
+ 1142 45290
+ 3045 41747
= 69296 69297
spec 66882 9767 66883
spec 69298 1614 69299
refl 69292
law 69301
subst 69295 69291 69273 69300 69302
+ 69287 1
= 69304 68751
spec 52352 6083 52353
spec 69305 69285 69306
subst 69290 69292 69274 69303 69307
* 5 45426
* 394 45426
+ 69309 69310
* 17 68653
* 542 68653
+ 69312 69313
= 69314 1
+ 69284 69310
+ 69287 69313
= 69317 69304
= 69313 1
+ 874 5862
+ 3454 13621
= 69321 1
+ 9767 5862
+ 3045 13621
= 69324 45290
refl 69323
law 69326
subst 69325 5862 1614 51224 69327
+ 1 13621
= 69321 69329
refl 69320
law 69331
subst 69330 874 9767 44834 69332
subst 69322 69323 69285 69328 69333
* 542 8
+ 3454 3456
= 69335 69336
spec 51333 1 51334
spec 69337 127 69338
subst 69319 69320 69285 69334 69339
refl 69316
law 69341
subst 69318 69310 69285 69340 69342
+ 1 69313
= 69314 69344
= 69312 1
+ 59 6083
+ 69 1142
= 69348 41748
refl 69347
law 69350
subst 69349 59 64 43051 69351
spec 72 127 51881
subst 69346 69347 69284 69352 69353
refl 69311
law 69355
subst 69345 69309 69284 69354 69356
subst 69315 69316 69286 69343 69357
* 69281 1
+ 70 3456
= 69359 69360
spec 51502 394 51503
spec 69361 45426 69362
subst 69283 69311 69286 69358 69363
subst 69283 69286 69274 69308 69364
* 69279 128
* 69281 41791
= 69367 69359
refl 69366
law 69369
subst 69368 128 45426 68729 69370
* 1 41791
= 69276 69372
spec 24645 5 24646
refl 69275
law 69375
subst 69373 505 69279 69374 69376
subst 69278 69366 69280 69371 69377
subst 69278 69280 69274 69365 69378
subst 69277 69275 69274 69379 69376
+ 9767 6083
+ 64 69381
+ 1614 69382
+ 3045 1142
+ 9819 69384
+ 11658 69385
= 69386 1
+ 1614 69381
+ 64 69388
+ 11658 69384
+ 9819 69390
= 69391 51459
= 69390 1
+ 1614 6083
+ 9767 69394
+ 11658 1142
+ 3045 69396
= 69397 45290
+ 11658 1
+ 1 11658
= 69399 69400
spec 15 1614 6562
spec 69401 6083 69402
refl 69395
law 69404
subst 69398 69394 69272 69403 69405
+ 11658 45290
+ 3045 69399
= 69407 69408
+ 11660 8
+ 11660 1
+ 5 69411
= 69410 69412
all 69413
spec 34 1614 6562
spec 69414 9767 69415
spec 69409 6083 69416
subst 69393 69395 69273 69406 69417
refl 69389
law 69419
subst 69392 69388 69273 69418 69420
+ 11658 51459
+ 9819 69399
= 69422 69423
spec 69414 64 69415
spec 69424 69381 69425
subst 69387 69389 69274 69421 69426
* 505 1
+ 6083 69428
+ 1614 69429
+ 11658 69262
= 69431 69399
= 69262 1
+ 64 9767
+ 6083 69434
+ 9819 3045
+ 1142 69436
= 69437 1
+ 6083 9767
+ 64 69439
+ 1142 3045
+ 9819 69441
= 69442 51459
spec 41749 9767 41750
refl 69440
law 69445
subst 69443 69439 69381 69444 69446
spec 68752 9767 68753
subst 69438 69440 69382 69447 69448
= 69262 41747
= 69261 1
* 69279 1
* 69281 5
= 69453 1
+ 59 874
+ 69 3454
= 69456 1
+ 64 874
+ 9819 3454
= 69459 51459
refl 69458
law 69461
subst 69460 874 9767 44834 69462
= 69456 45398
refl 69455
law 69465
subst 69464 59 64 43051 69466
subst 69457 69458 69434 69463 69467
spec 69361 1 69362
subst 69454 69455 69434 69468 69469
= 69261 64
refl 69428
law 69472
subst 69471 505 69279 69374 69473
subst 69451 69452 69434 69470 69474
refl 69429
law 69476
subst 69450 69428 69434 69475 69477
subst 69433 69435 69382 69449 69478
refl 69430
law 69480
subst 69432 69429 69382 69479 69481
+ 1 69262
= 69263 69483
+ 5862 69429
refl 69485
law 69486
subst 69484 5862 1614 51224 69487
subst 69271 69430 69383 69482 69488
subst 69271 69383 69274 69427 69489
subst 69271 69274 69275 69380 69490
subst 69265 128 17 69270 69491
subst 69255 505 142 69260 69492
mp 69251 69252 69493
intro 69494
mp 69248 6562 69495
intro 69496
gen 69497
mp 131 6562 69498
intro 69499
dne 69500
mp 69244 6562 69501
intro 69502
gen 69503
mp 146 6562 69504
intro 69505
dne 69506
intro 69507
intro 69508
gen 69509
gen 69510
gen 69511
gen 69512
mp 173 69240 69513
intro 69514
+ 1968 1
= 69516 148
imp 69517 89
all 69518
imp 69519 89
+ 3541 1
= 69521 1968
imp 69522 89
all 69523
imp 69524 89
+ 1968 8
= 69526 148
spec 69523 8 6562
+ 3541 18
= 69529 45426
+ 42654 1
= 69529 69531
= 69529 1
+ 5 44102
+ 1 69534
+ 505 128
+ 42654 41791
= 1 69537
= 69537 1
+ 69279 45426
+ 69281 68653
= 69541 1
+ 1 44102
+ 5 69543
spec 32 44102 64427
+ 394 45426
+ 5 69546
+ 542 68653
+ 17 69548
= 69549 25
= 69548 1
+ 1 1968
+ 5 3541
= 69553 8
spec 24645 127 24646
refl 69552
law 69556
subst 69554 1968 44102 69555 69557
spec 24549 1 24550
spec 60843 127 69559
subst 69551 69552 69543 69558 69560
refl 69547
law 69562
subst 69550 69546 69543 69561 69563
+ 69281 1
+ 17 2039
= 69565 69566
spec 44012 394 44013
spec 69567 45426 69568
subst 69542 69547 69544 69564 69569
subst 69542 69544 69535 69545 69570
+ 69279 128
+ 69281 41791
= 69573 69565
refl 69572
law 69575
subst 69574 128 45426 68729 69576
+ 1 41791
= 69537 69578
refl 69536
law 69580
subst 69579 505 69279 69374 69581
subst 69539 69572 69540 69577 69582
subst 69539 69540 69535 69571 69583
subst 69538 69536 69535 69584 69581
+ 44102 13
+ 45257 28755
= 69587 1
+ 1 69279
+ 127 69589
+ 5 69281
+ 142 69591
= 69592 1
+ 127 69279
+ 1 69594
+ 142 69281
+ 5 69596
= 69597 8
+ 142 25
= 69599 44009
spec 44059 5 44060
spec 69600 394 69601
refl 69595
law 69603
subst 69598 69594 69534 69602 69604
spec 44170 69279 64563
subst 69593 69595 69535 69605 69606
+ 394 13
+ 127 69608
+ 542 28755
+ 142 69610
= 69611 143
= 69610 1
+ 1 505
+ 5 42654
= 69615 8
refl 69614
law 69617
subst 69616 505 69279 69374 69618
spec 60843 5 69559
subst 69613 69614 69589 69619 69620
refl 69609
law 69622
subst 69612 69608 69589 69621 69623
+ 45257 1
+ 142 2039
= 69625 69626
= 61323 44056
all 69628
spec 23 127 6562
spec 69629 394 69630
spec 69627 13 69631
subst 69588 69609 69590 69624 69632
subst 69588 69590 69535 69607 69633
+ 44102 8
+ 45257 18
= 69636 69625
refl 69635
law 69638
subst 69637 8 13 28765 69639
+ 1 18
= 69529 69641
refl 69526
law 69643
subst 69642 1968 44102 69555 69644
subst 69533 69635 69586 69640 69645
subst 69533 69586 69535 69634 69646
subst 69533 69535 69536 69585 69647
subst 69532 128 17 69270 69648
subst 69530 505 142 69260 69649
mp 69527 69528 69650
intro 69651
mp 69525 6562 69652
intro 69653
gen 69654
mp 131 6562 69655
intro 69656
dne 69657
mp 69520 6562 69658
intro 69659
gen 69660
mp 146 6562 69661
intro 69662
dne 69663
intro 69664
intro 69665
gen 69666
gen 69667
gen 69668
gen 69669
mp 160 69515 69670
intro 69671
= 44168 17
spec 42561 8 6562
+ 394 18
= 69675 1
= 69675 13
= 1 42614
subst 69678 41791 127 6562 61983
subst 6373 127 41791 69679 36507
+ 1 68653
+ 42614 5
= 1 69682
= 69682 1
+ 45209 5
= 69685 1
+ 5 9302
spec 32 142 64427
+ 17 505
= 69689 25
spec 44178 1 44179
refl 44169
law 69692
subst 69690 143 9302 69691 69693
+ 45209 1
+ 17 3287
= 69695 69696
spec 44012 142 44013
spec 69697 1 69698
subst 69686 44169 69687 69694 69699
subst 69686 69687 69681 69688 69700
= 69682 13
spec 44178 5 44179
refl 44187
law 69704
subst 69702 41791 68653 69703 69705
subst 69684 69214 69681 69701 69706
subst 69683 44187 69681 69707 69705
+ 142 13
+ 394 28755
= 69710 1
+ 5 42614
= 69712 8
refl 69578
law 69714
subst 69713 41791 68653 69703 69715
spec 60844 1 60845
spec 44058 5 69717
subst 69711 69578 69681 69716 69718
= 69675 3287
refl 44168
law 69721
subst 69720 8 13 28765 69722
subst 69676 69709 69681 69719 69723
subst 69676 69681 44187 69708 69724
subst 69677 41791 127 69680 69725
subst 69676 128 17 69270 69726
mp 69673 69674 69727
intro 69728
mp 42563 6562 69729
intro 69730
gen 69731
mp 131 6562 69732
intro 69733
dne 69734
mp 3633 6562 69735
intro 69736
gen 69737
mp 131 6562 69738
intro 69739
dne 69740
intro 69741
intro 69742
gen 69743
gen 69744
gen 69745
mp 141 69672 69746
intro 69747
spec 121 0 6562
= 43807 1
subst 69750 5 1 6562 44073
mp 44736 69749 69751
intro 69752
intro 69753
gen 69754
gen 69755
mp 126 69748 69756
intro 69757
= 42392 208
spec 115 51 6562
subst 42397 246 208 46939 42394
mp 69759 69760 69761
intro 69762
gen 69763
mp 118 69758 69764
intro 69765
spec 110 1 6562
mp 3 69767 59603
intro 69768
gen 69769
mp 113 69766 69770
intro 69771
= 14650 1
spec 105 0 6562
mp 69773 69774 42403
intro 69775
gen 69776
mp 108 69772 69777
intro 69778
* 1 0
= 69780 0
spec 100 0 6562
mul0 1
law 69783
mp 69781 69782 69784
intro 69785
gen 69786
mp 103 69779 69787
intro 69788
spec 95 1 6562
mp 56 69790 13479
intro 69791
gen 69792
mp 98 69789 69793
intro 69794
spec 90 51 6562
mp 53 69796 44245
intro 69797
gen 69798
mp 93 69795 69799
intro 69800
* 69 208
* 17 236
= 69802 69803
imp 84 69804
all 69805
* 5 69780
= 1870 69807
ind 84
* 69 0
= 69810 1
= 1 45926
refl 69780
law 69813
subst 69812 69780 0 69784 69814
subst 45928 0 69780 69815 45946
subst 6782 45926 69807 69816 45951
mul0 59
law 69818
subst 69811 0 69807 69817 69819
mp 69808 69809 69820
* 378 6
= 69822 1
+ 82 69
* 378 5
+ 69825 378
= 69826 1
+ 83 69
+ 67096 378
= 69829 1
+ 59 5
* 17 69831
+ 69 17
* 127 69833
= 69834 268
= 1 68627
mulS 5 1
law 69837
refl 236
law 69839
subst 69836 236 69831 69838 69840
refl 69832
law 69842
subst 69835 69831 236 69841 69843
= 1 69834
* 127 762
+ 67096 268
= 69846 69847
spec 64926 59 64927
spec 69848 5 69849
subst 69845 69832 69828 69850 69843
subst 69830 69832 69803 69844 69851
= 69826 41761
refl 69824
law 69854
subst 69853 82 83 6562 69855
subst 69827 69828 69803 69852 69856
mulS 69 1
law 69858
subst 69823 69824 69803 69857 69859
intro 69860
gen 69861
mp 69806 69821 69862
gen 69863
gen 69864
mp 87 69801 69865
intro 69866
= 41739 1
* 1 18
* 5 3424
= 69870 1
+ 6336 64
= 41746 1
+ 70 64
+ 163 9819
= 69875 58053
spec 66 1 6562
spec 65 5 69877
refl 69874
law 69879
subst 69876 64 59 69878 69880
= 41746 68705
spec 65 17 69877
refl 69872
law 69884
subst 69882 6336 70 69883 69885
subst 69873 69874 77 69881 69886
spec 44236 5 44238
subst 69871 69872 77 69887 69888
* 3424 1
* 1 3424
= 69890 69891
spec 66 18 6562
spec 69892 1 69893
subst 69868 69869 77 69889 69894
gen 69895
gen 69896
gen 69897
mp 81 69867 69898
intro 69899
* 17 68830
+ 69 235
= 69901 69902
imp 72 69903
all 69904
* 5 14650
+ 59 45926
= 69906 69907
ind 72
* 17 42399
= 69910 1
= 69 1
+ 59 0
+ 69 0
= 69914 762
refl 69913
law 69916
subst 69915 0 45926 45951 69917
= 1 69914
add0 59
law 69920
subst 69919 69913 59 69921 69917
subst 69912 69913 69907 69918 69922
= 69910 70
refl 69906
law 69925
subst 69924 14650 1 42403 69926
subst 69911 59 69907 69923 69927
mp 69908 69909 69928
* 127 68844
= 69930 1
* 17 9
* 127 68842
= 69933 1
+ 68 17
* 127 18
+ 69936 127
= 69937 1
+ 71 17
+ 378 163
+ 69940 127
= 69941 1
+ 70 17
+ 69 69943
+ 163 127
+ 378 69945
= 69946 970
mulS 17 1
law 69948
subst 68548 235 69943 69949 68550
refl 69944
law 69951
subst 69947 69943 235 69950 69952
+ 69940 1
+ 378 58053
= 69954 69955
+ 59653 1
+ 1001 8
= 69957 69958
all 69959
spec 23 69 6562
spec 69960 70 69961
spec 69956 17 69962
subst 69942 69944 69902 69953 69963
= 69937 45426
refl 69935
law 69966
subst 69965 68 71 6562 69967
subst 69938 69939 69902 69964 69968
mulS 17 8
law 69970
subst 69934 69935 69902 69969 69971
= 69930 268
refl 69901
law 69974
subst 69973 68830 9 68847 69975
subst 69931 69932 69902 69972 69976
intro 69977
gen 69978
mp 69905 69929 69979
gen 69980
gen 69981
mp 75 69900 69982
intro 69983
= 236 67855
imp 65 69985
all 69986
= 69780 48
ind 65
= 45926 1
subst 58127 48 0 25406 58129
subst 69990 0 48 69991 69784
mp 69988 69989 69992
= 68627 1
= 69833 1
+ 64 5
= 1 54208
spec 62 1 6562
spec 61 5 69998
refl 67855
law 70000
subst 69997 67855 69996 69999 70001
= 69833 42
refl 69831
law 70004
subst 70003 59 64 6562 70005
subst 69995 69996 67855 70002 70006
subst 69994 69831 67855 70007 69838
intro 70008
gen 70009
mp 69987 69993 70010
gen 70011
mp 67 69984 70012
intro 70013
* 6 208
+ 236 208
= 70015 70016
imp 61 70017
all 70018
+ 69780 0
= 67973 70020
ind 61
= 67977 1
+ 45926 0
= 1 70024
add0 69780
law 70026
refl 70020
law 70028
subst 70025 70020 69780 70027 70029
subst 6782 69780 70020 70030 69815
subst 70023 0 70020 70031 67981
mp 70021 70022 70032
* 183 6
= 70034 1
+ 1753 183
= 70036 1
+ 60 6
+ 69 5
+ 70039 183
= 70040 1
+ 60 5
s 70042
+ 70039 17
s 70044
= 70045 1
+ 69831 1
s 70047
+ 69833 5
s 70049
= 70050 1
+ 69831 208
+ 69833 6
= 70053 69050
refl 70052
law 70055
subst 70054 69831 236 69841 70056
= 1 70053
addS 69831 1
law 70059
subst 70058 70052 70048 70060 70056
subst 70051 70052 70016 70057 70061
= 70045 208
+ 70039 1
+ 762 5
= 70064 70065
+ 475 1
+ 970 5
= 70067 70068
all 70069
spec 29 59 6562
spec 70070 1 70071
spec 70066 5 70072
refl 70043
law 70074
subst 70063 70042 70047 70073 70075
subst 70046 70048 70016 70062 70076
addS 60 5
law 70078
subst 70041 70043 70016 70077 70079
= 70036 69054
subst 70081 58 60 6562 68097
subst 70037 70038 70016 70080 70082
mulS 6 1
law 70084
subst 70035 68095 70016 70083 70085
intro 70086
gen 70087
mp 70019 70033 70088
gen 70089
mp 63 70014 70090
intro 70091
* 51 208
= 70093 208
imp 56 70094
all 70095
* 51 0
= 70097 0
ind 56
mul0 51
law 70100
mp 70098 70099 70101
* 51 6
= 70103 1
+ 55 51
+ 1479 51
= 70106 1
+ 55 0
s 70108
+ 1479 0
s 70110
= 70111 1
subst 55127 55 1 6562 55129
= 70111 208
add0 55
law 70115
refl 70109
law 70117
subst 70114 70108 55 70116 70118
subst 70112 55120 208 70113 70119
addS 55 0
law 70121
subst 70107 70109 208 70120 70122
mulS 51 1
law 70124
subst 70104 70105 208 70123 70125
intro 70126
gen 70127
mp 70096 70102 70128
mp 57 70092 70129
intro 70130
= 33049 1
+ 69780 1
+ 45926 5
= 70134 1
= 70134 13
refl 70133
law 70137
subst 70136 69780 0 69784 70138
subst 70135 2 1 59603 70139
mulS 1 0
law 70141
subst 70132 70133 1 70140 70142
gen 70143
mp 54 70131 70144
intro 70145
* 0 208
= 70147 0
imp 49 70148
all 70149
= 1291 0
ind 49
mp 70151 70152 57953
* 0 6
= 70154 1
+ 48 0
+ 25061 0
= 70157 1
add0 48
law 70159
subst 70158 48 0 6562 70160
mulS 0 1
law 70162
subst 70155 70156 0 70161 70163
intro 70164
gen 70165
mp 70150 70153 70166
mp 50 70146 70167
intro 70168
= 128 25
imp 70170 12893
= 143 8
imp 70172 59672
all 70173
spec 40 17 6562
spec 70174 5 70175
spec 70171 1 70176
= 150 1
= 43984 1
spec 14 5 42393
subst 70179 13 8 70180 6562
subst 70178 42 8 70181 60884
mp 36 70177 70182
intro 70183
gen 70184
gen 70185
gen 70186
mp 47 70169 70187
intro 70188
+ 17 208
= 70190 68830
imp 70191 37
imp 38 70192
all 70193
= 42399 14650
imp 70195 119
ind 38
subst 69750 14650 1 42403 6562
subst 1017 42399 1 70198 69066
intro 70199
mp 70196 70197 70200
= 69099 9
inj 25 8
law 70203
= 43980 1
subst 70205 68830 9 68847 6562
= 1 43980
addS 17 1
law 70208
refl 70190
law 70210
subst 70207 70190 69099 70209 70211
subst 69101 70190 9 70206 70212
mp 70202 70204 70213
mp 36 6562 70214
intro 70215
intro 70216
gen 70217
mp 70194 70201 70218
gen 70219
gen 70220
mp 41 70189 70221
intro 70222
+ 127 18
= 70224 1
+ 3424 5
= 70226 1
+ 28755 1
+ 3440 1
= 70229 64797
spec 44012 17 44013
spec 70230 1 70231
= 70226 13
spec 60882 5 60883
refl 19
law 70235
subst 70233 18 28755 70234 70236
subst 70227 70228 31 70232 70237
= 1 70226
= 42428 64796
spec 44189 5 44190
spec 70240 1 70241
subst 70239 19 20 70242 70236
subst 70225 19 31 70238 70243
gen 70244
gen 70245
gen 70246
mp 35 70223 70247
intro 70248
+ 17 13
+ 150 17
= 1 70251
spec 44189 1 44190
spec 44011 5 70253
refl 26
law 70255
subst 70252 26 70250 70254 70256
= 70224 128
refl 20
law 70259
subst 70258 8 13 28765 70260
subst 70225 70250 26 70257 70261
subst 70227 20 26 70262 70242
gen 70263
gen 70264
gen 70265
mp 30 70249 70266
intro 70267
+ 18 208
+ 17 68830
= 70269 70270
imp 21 70271
all 70272
+ 8 0
+ 5 14650
= 70274 70275
ind 21
+ 18 0
= 70278 1
= 18 25
= 1 42399
refl 14650
law 70282
subst 70281 14650 1 42403 70283
subst 70280 1 14650 70284 48259
add0 8
law 70286
subst 70279 8 70275 70285 70287
mp 70276 70277 70288
+ 3424 6
= 70290 1
s 19
s 70226
= 70293 1
s 20
s 70224
= 70296 1
+ 17 9
+ 127 68842
= 70299 128
refl 70298
law 70301
subst 70300 9 68830 68850 70302
= 1 70299
addS 17 8
law 70305
subst 70304 70298 70295 70306 70302
subst 70297 70298 70270 70303 70307
= 70293 208
refl 70292
law 70310
subst 70309 19 20 6562 70311
subst 70294 70295 70270 70308 70312
addS 18 1
law 70314
subst 70291 70292 70270 70313 70315
intro 70316
gen 70317
mp 70273 70289 70318
gen 70319
gen 70320
mp 24 70268 70321
intro 70322
= 68830 66457
imp 14 70324
all 70325
= 14650 2
ind 14
= 1 53319
refl 2
law 70330
subst 70329 2 1 59603 70331
subst 44736 1 2 70332 42403
mp 70327 70328 70333
s 13
= 1 66460
spec 11 1 6562
spec 10 5 70337
subst 70336 66457 70335 70338 66487
= 68842 208
refl 9
law 70341
subst 70340 8 13 6562 70342
subst 68843 70335 66457 70339 70343
subst 69062 9 66457 70344 68847
intro 70345
gen 70346
mp 70326 70334 70347
gen 70348
mp 16 70323 70349
intro 70350
+ 6 208
s 68830
= 70352 70353
imp 10 70354
all 70355
+ 208 0
= 70357 42398
ind 10
+ 6 0
= 70360 1
subst 69006 1 14650 70284 46938
add0 208
law 70363
subst 70361 208 42398 70362 70364
mp 70358 70359 70365
+ 183 6
= 70367 1
s 7
s 66463
= 70370 1
s 9
s 68842
= 70373 208
refl 70372
law 70375
subst 70374 9 68830 68850 70376
= 70370 208
refl 70369
law 70379
subst 70378 7 9 6562 70380
subst 70371 70372 70353 70377 70381
addS 6 1
law 70383
subst 70368 70369 70353 70382 70384
intro 70385
gen 70386
mp 70356 70366 70387
gen 70388
mp 12 70351 70389
intro 70390
+ 0 208
= 70392 208
imp 3 70393
all 70394
= 33581 0
ind 3
mp 70396 70397 33583
+ 0 6
= 70399 1
s 2
s 53319
= 70402 208
refl 70401
law 70404
subst 70403 2 1 6562 70405
addS 0 1
law 70407
subst 70400 70401 208 70406 70408
intro 70409
gen 70410
mp 70395 70398 70411
mp 4 70391 70412"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 17
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 4
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 9
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 9
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 7
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 8
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 5
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 2
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 2
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 2
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 4
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 7
theorem result26 : part26.passed := by decide +kernel
noncomputable def part27 := take Peanis.Theory.pa part26.rest 2
theorem result27 : part27.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part27.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 9 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 11 result10
    (link Peanis.Theory.pa target part10.rest 17 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 4 result13
    (link Peanis.Theory.pa target part13.rest 3 result14
    (link Peanis.Theory.pa target part14.rest 9 result15
    (link Peanis.Theory.pa target part15.rest 2 result16
    (link Peanis.Theory.pa target part16.rest 1 result17
    (link Peanis.Theory.pa target part17.rest 9 result18
    (link Peanis.Theory.pa target part18.rest 7 result19
    (link Peanis.Theory.pa target part19.rest 8 result20
    (link Peanis.Theory.pa target part20.rest 5 result21
    (link Peanis.Theory.pa target part21.rest 2 result22
    (link Peanis.Theory.pa target part22.rest 2 result23
    (link Peanis.Theory.pa target part23.rest 2 result24
    (link Peanis.Theory.pa target part24.rest 4 result25
    (link Peanis.Theory.pa target part25.rest 7 result26
    (link Peanis.Theory.pa target part26.rest 2 result27 bodyOk))))))))))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))) → ((((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → ((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False)) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n2 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n2 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False)))))) → ((∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n3) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n3 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n3 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False)))))) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False))) → False)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n1 = (Nat.succ 0))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2)))) ∧ ((((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2))) → (∃ n3 : Nat, ((n0 * n3) = (n1 * n2))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n2 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (∃ n4 : Nat, ((n1 * n4) = n3))))))) ∧ (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n3)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n3 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n3 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (∃ n5 : Nat, ((n2 * n5) = n4))))))) → (∃ n3 : Nat, ((n2 * n3) = n1))))) → (((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2))))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n0) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n0)))))))))))) → False) → (n1 = (Nat.succ 0))))))))) :=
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
