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
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
= 1 9
imp 10 5
s 9
s 12
+ 13 1
v n7
= 14 15
imp 16 5
all 17
imp 18 5
* 0 1
v n8
= 20 21
imp 22 5
all 23
imp 24 5
= 1 12
imp 26 5
= 1 15
imp 27 28
imp 25 29
all 30
imp 31 5
imp 19 32
imp 33 5
+ 21 1
= 35 12
imp 36 5
all 37
imp 38 5
v n4
= 40 9
imp 39 41
v n6
= 43 9
imp 44 41
* 12 0
s 46
= 14 47
imp 48 5
all 49
imp 50 5
* 1 47
+ 52 12
= 3 53
imp 54 5
all 55
imp 56 5
imp 57 5
imp 51 58
imp 59 5
s 3
+ 61 1
v n10
= 62 63
imp 64 5
all 65
imp 66 5
s 0
+ 68 1
v n3
* 61 70
s 71
= 69 72
imp 73 5
all 74
imp 75 5
* 1 72
+ 77 0
= 40 78
imp 79 5
all 80
imp 81 5
imp 82 5
imp 76 83
imp 84 5
v n13
* 0 86
s 87
+ 88 1
s 61
* 90 70
s 91
= 89 92
imp 93 5
all 94
imp 95 5
* 1 92
+ 97 87
= 40 98
imp 99 5
all 100
imp 101 5
imp 102 5
imp 96 103
imp 104 5
imp 85 105
imp 67 106
all 107
all 108
s 70
+ 110 1
s 21
* 112 0
s 113
= 111 114
imp 115 5
all 116
imp 117 5
* 1 114
+ 119 70
= 3 120
imp 121 5
all 122
imp 123 5
imp 124 5
imp 118 125
imp 126 5
imp 127 5
imp 109 128
imp 129 5
imp 130 5
imp 60 131
imp 132 5
imp 133 5
all 134
imp 135 5
imp 136 5
all 137
imp 138 5
* 1 0
= 140 15
imp 141 5
imp 139 142
imp 143 5
imp 144 5
all 145
imp 146 5
= 14 21
imp 148 5
all 149
imp 150 5
imp 44 5
* 21 1
= 153 0
imp 154 5
all 155
imp 156 5
imp 157 5
imp 152 158
imp 151 159
imp 160 5
imp 147 161
imp 162 5
imp 163 5
imp 45 164
imp 165 5
imp 166 5
imp 42 167
imp 168 5
imp 169 5
all 170
imp 171 5
imp 34 172
imp 34 5
= 70 9
imp 174 175
imp 176 5
imp 173 177
imp 178 5
s 43
+ 180 1
v n5
= 181 182
imp 183 5
all 184
imp 185 5
= 3 9
imp 186 187
+ 182 1
= 189 43
imp 190 5
all 191
imp 192 5
+ 21 70
v n9
= 194 195
v n14
= 62 197
imp 198 5
all 199
imp 200 5
* 61 0
s 202
+ 203 1
= 204 92
imp 205 5
all 206
imp 207 5
+ 97 202
= 40 209
imp 210 5
all 211
imp 212 5
imp 213 5
imp 208 214
imp 215 5
imp 85 216
imp 201 217
all 218
all 219
s 182
+ 221 1
v n12
s 223
* 224 0
s 225
= 222 226
imp 227 5
all 228
imp 229 5
* 1 226
+ 231 182
= 3 232
imp 233 5
all 234
imp 235 5
imp 236 5
imp 230 237
imp 238 5
imp 239 5
imp 220 240
imp 241 5
imp 242 5
imp 60 243
imp 244 5
imp 245 5
all 246
imp 247 5
imp 248 5
all 249
imp 250 5
= 62 86
imp 252 5
all 253
imp 254 5
imp 255 217
all 256
all 257
s 40
+ 259 1
v n11
s 261
* 262 0
s 263
= 260 264
imp 265 5
all 266
imp 267 5
* 1 264
+ 269 40
= 3 270
imp 271 5
all 272
imp 273 5
imp 274 5
imp 268 275
imp 276 5
imp 277 5
imp 258 278
imp 279 5
imp 280 5
imp 60 281
imp 282 5
imp 283 5
all 284
imp 285 5
imp 286 5
all 287
imp 288 5
= 62 21
imp 290 5
all 291
imp 292 5
imp 293 217
all 294
all 295
* 180 0
s 297
= 111 298
imp 299 5
all 300
imp 301 5
* 1 298
+ 303 70
= 3 304
imp 305 5
all 306
imp 307 5
imp 308 5
imp 302 309
imp 310 5
imp 311 5
imp 296 312
imp 313 5
imp 314 5
imp 60 315
imp 316 5
imp 317 5
all 318
imp 319 5
imp 320 5
all 321
imp 322 5
* 20 43
= 324 3
imp 325 5
imp 323 326
imp 327 5
imp 328 5
imp 289 329
imp 330 5
imp 331 5
imp 251 332
imp 333 5
imp 334 5
imp 196 335
imp 336 5
imp 337 5
all 338
imp 339 5
imp 340 5
all 341
imp 342 5
imp 343 5
all 344
imp 345 5
imp 346 5
all 347
imp 348 5
imp 193 349
imp 350 5
imp 188 351
imp 352 5
imp 39 187
imp 175 187
imp 293 106
all 356
all 357
imp 358 312
imp 359 5
imp 360 5
imp 60 361
imp 362 5
imp 363 5
all 364
imp 365 5
imp 366 5
all 367
imp 368 5
= 140 40
imp 370 5
imp 369 371
imp 372 5
imp 373 5
all 374
imp 375 5
imp 175 5
imp 377 158
imp 151 378
imp 379 5
imp 376 380
imp 381 5
imp 382 5
imp 355 383
imp 384 5
imp 385 5
imp 354 386
imp 387 5
imp 388 5
all 389
imp 390 5
imp 34 391
= 0 9
imp 174 393
imp 394 5
imp 392 395
imp 396 5
imp 39 393
= 182 9
imp 399 393
= 62 15
imp 401 5
all 402
imp 403 5
imp 404 106
all 405
all 406
* 221 0
s 408
= 111 409
imp 410 5
all 411
imp 412 5
* 1 409
+ 414 70
= 3 415
imp 416 5
all 417
imp 418 5
imp 419 5
imp 413 420
imp 421 5
imp 422 5
imp 407 423
imp 424 5
imp 425 5
imp 60 426
imp 427 5
imp 428 5
all 429
imp 430 5
imp 431 5
all 432
imp 433 5
= 140 43
imp 435 5
imp 434 436
imp 437 5
imp 438 5
all 439
imp 440 5
imp 399 5
imp 442 158
imp 151 443
imp 444 5
imp 441 445
imp 446 5
imp 447 5
imp 400 448
imp 449 5
imp 450 5
imp 398 451
imp 452 5
imp 453 5
all 454
imp 455 5
imp 34 456
imp 174 10
imp 458 5
imp 457 459
imp 460 5
+ 40 1
+ 3 0
= 462 463
imp 464 5
all 465
imp 466 5
imp 461 467
imp 397 468
imp 353 469
imp 179 470
all 471
all 472
all 473
all 474
imp 11 475
imp 8 476
all 477
all 478
all 479"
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
= 0 0
imp 201 246
+ 142 127
v n5
= 248 249
s 51
+ 251 1
* 51 5
s 253
= 252 254
imp 255 89
all 256
imp 257 89
* 1 254
+ 259 51
= 17 260
imp 261 89
all 262
imp 263 89
imp 264 89
imp 258 265
imp 266 89
v n10
= 184 268
imp 269 89
all 270
imp 271 89
* 183 127
s 273
= 7 274
imp 275 89
all 276
imp 277 89
* 1 274
+ 279 5
= 142 280
imp 281 89
all 282
imp 283 89
imp 284 89
imp 278 285
imp 286 89
* 183 5
s 288
+ 289 1
s 183
* 291 127
s 292
= 290 293
imp 294 89
all 295
imp 296 89
* 1 293
+ 298 288
= 142 299
imp 300 89
all 301
imp 302 89
imp 303 89
imp 297 304
imp 305 89
imp 287 306
imp 272 307
all 308
all 309
s 249
+ 311 1
v n8
s 313
* 314 5
s 315
= 312 316
imp 317 89
all 318
imp 319 89
* 1 316
+ 321 249
= 17 322
imp 323 89
all 324
imp 325 89
imp 326 89
imp 320 327
imp 328 89
imp 329 89
imp 310 330
imp 331 89
imp 332 89
imp 267 333
imp 334 89
imp 335 89
all 336
imp 337 89
imp 338 89
all 339
imp 340 89
v n9
= 184 342
imp 343 89
all 344
imp 345 89
imp 346 307
all 347
all 348
s 142
+ 350 1
v n7
s 352
* 353 5
s 354
= 351 355
imp 356 89
all 357
imp 358 89
* 1 355
+ 360 142
= 17 361
imp 362 89
all 363
imp 364 89
imp 365 89
imp 359 366
imp 367 89
imp 368 89
imp 349 369
imp 370 89
imp 371 89
imp 267 372
imp 373 89
imp 374 89
all 375
imp 376 89
imp 377 89
all 378
imp 379 89
= 184 313
imp 381 89
all 382
imp 383 89
imp 384 307
all 385
all 386
s 127
+ 388 1
v n6
s 390
* 391 5
s 392
= 389 393
imp 394 89
all 395
imp 396 89
* 1 393
+ 398 127
= 17 399
imp 400 89
all 401
imp 402 89
imp 403 89
imp 397 404
imp 405 89
imp 406 89
imp 387 407
imp 408 89
imp 409 89
imp 267 410
imp 411 89
imp 412 89
all 413
imp 414 89
imp 415 89
all 416
imp 417 89
* 59 0
= 419 17
imp 420 89
imp 418 421
imp 422 89
imp 423 89
imp 380 424
imp 425 89
imp 426 89
imp 341 427
imp 428 89
imp 429 89
imp 250 430
imp 431 89
imp 432 89
all 433
imp 434 89
imp 435 89
all 436
imp 437 89
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 219 444
imp 445 89
imp 247 446
imp 447 89
imp 201 448
all 449
all 450
= 184 0
imp 452 89
all 453
imp 454 89
imp 455 307
all 456
all 457
imp 267 89
imp 458 459
imp 460 89
imp 461 89
imp 267 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
+ 51 1
= 471 6
imp 472 89
all 473
imp 474 89
all 475
= 471 17
imp 477 89
all 478
imp 479 89
= 471 5
imp 481 89
all 482
imp 483 89
= 471 69
imp 485 89
all 486
imp 487 89
imp 484 488
imp 480 489
all 490
all 491
* 127 1
= 493 17
imp 494 89
all 495
imp 496 89
= 493 69
imp 498 89
all 499
imp 500 89
imp 497 501
all 502
all 503
all 504
imp 188 123
all 506
all 507
= 25 69
imp 509 89
all 510
imp 511 89
imp 484 512
all 513
all 514
= 8 127
imp 516 89
all 517
imp 518 89
= 59 17
imp 520 89
all 521
imp 522 89
imp 519 523
imp 484 524
all 525
imp 136 89
imp 526 527
imp 528 89
imp 529 89
imp 484 530
imp 531 89
imp 532 89
all 533
imp 534 89
all 535
all 536
= 7 388
imp 538 89
all 539
imp 540 89
* 388 1
+ 542 5
= 543 17
imp 544 89
all 545
imp 546 89
imp 547 89
imp 541 548
imp 549 89
imp 550 89
all 551
imp 552 89
all 553
all 554
* 274 1
+ 556 5
= 557 142
imp 558 89
all 559
imp 560 89
imp 561 89
imp 278 562
imp 563 89
imp 564 287
all 565
all 566
all 567
all 568
imp 287 89
all 570
imp 571 89
all 572
all 573
all 574
imp 484 212
all 576
* 5 5
* 5 578
s 579
= 58 580
imp 581 89
all 582
imp 583 89
imp 484 584
all 585
* 127 17
* 587 59
* 163 70
= 588 589
all 590
all 591
all 592
all 593
= 471 142
imp 595 89
all 596
imp 597 89
= 8 142
imp 599 89
all 600
imp 601 89
= 59 249
imp 603 89
all 604
imp 605 89
imp 602 606
imp 484 607
all 608
= 25 127
imp 610 89
all 611
imp 612 89
= 7 17
imp 614 89
all 615
imp 616 89
* 183 249
s 618
* 619 5
* 388 249
s 621
* 622 1
s 623
= 620 624
imp 625 89
all 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 617 631
imp 613 632
imp 609 633
imp 598 634
all 635
all 636
all 637
all 638
s 70
* 5 640
+ 641 1
* 17 642
s 643
s 69
* 645 640
= 644 646
all 647
all 648
all 649
= 59 127
imp 651 89
all 652
imp 653 89
imp 219 654
imp 484 655
all 656
= 7 127
imp 658 89
all 659
imp 660 89
* 6 142
s 662
* 663 1
* 388 142
s 665
* 666 17
s 667
= 664 668
imp 669 89
all 670
imp 671 89
imp 661 672
all 673
imp 674 89
all 675
imp 676 89
imp 657 677
imp 480 678
all 679
all 680
s 542
+ 587 5
* 682 683
+ 17 684
* 1 683
+ 686 17
* 687 388
+ 688 5
= 685 689
all 690
all 691
all 692
all 693
= 184 666
imp 695 89
all 696
imp 697 89
* 1 666
+ 699 17
= 249 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
* 666 1
= 708 5
imp 709 89
all 710
imp 711 89
+ 249 5
= 713 700
imp 714 89
all 715
imp 716 89
imp 717 89
imp 698 718
imp 719 89
imp 712 720
imp 707 721
all 722
all 723
all 724
all 725
all 726
= 471 127
imp 728 89
all 729
imp 730 89
= 59 142
imp 732 89
all 733
imp 734 89
imp 519 735
imp 484 736
all 737
= 5 700
imp 739 89
all 740
imp 741 89
imp 742 89
imp 698 743
imp 744 89
= 184 249
imp 746 89
all 747
imp 748 89
* 183 390
s 750
= 7 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 5
= 352 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
= 127 757
imp 765 89
all 766
imp 767 89
imp 768 89
imp 755 769
imp 770 89
imp 764 771
imp 749 772
all 773
all 774
imp 775 89
imp 745 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 519 781
imp 738 782
imp 731 783
all 784
all 785
all 786
all 787
imp 287 602
all 789
all 790
all 791
all 792
imp 215 617
all 794
all 795
= 351 311
imp 797 89
all 798
imp 799 89
* 350 5
+ 801 127
= 802 249
* 350 1
+ 804 17
= 805 249
imp 806 219
imp 803 807
imp 800 808
all 809
all 810
all 811
all 812
all 813
all 814
= 184 388
imp 816 89
all 817
imp 818 89
+ 542 17
= 820 142
imp 821 89
all 822
imp 823 89
imp 824 89
imp 819 825
imp 826 89
= 543 142
imp 828 89
all 829
imp 830 89
imp 831 89
imp 541 832
imp 833 89
imp 834 119
imp 827 835
all 836
all 837
all 838
all 839
imp 287 564
all 841
all 842
all 843
all 844
= 7 666
imp 846 89
all 847
imp 848 89
+ 699 5
= 249 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 849 855
imp 856 89
imp 857 119
imp 707 858
all 859
all 860
all 861
all 862
all 863
= 143 5
imp 865 89
all 866
imp 867 89
* 183 142
s 869
= 7 870
imp 871 89
all 872
imp 873 89
* 1 870
+ 875 5
= 127 876
imp 877 89
all 878
imp 879 89
imp 880 89
imp 874 881
imp 882 89
imp 764 883
imp 749 884
all 885
all 886
imp 887 89
all 888
imp 889 89
imp 868 890
imp 526 891
imp 484 892
all 893
all 894
all 895
all 896
s 801
= 389 898
imp 899 89
all 900
imp 901 89
* 1 898
+ 903 127
= 17 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 902 909
imp 910 89
= 184 390
imp 912 89
all 913
imp 914 89
* 183 352
s 916
= 7 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 5
= 313 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
imp 930 287
imp 915 931
all 932
all 933
imp 934 89
imp 911 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 940 89
all 941
imp 942 89
all 943
all 944
all 945
all 946
* 183 313
s 948
= 7 949
imp 950 89
all 951
imp 952 89
* 1 949
+ 954 5
= 342 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 953 960
imp 961 89
imp 962 764
imp 749 963
all 964
all 965
= 184 127
imp 967 89
all 968
imp 969 89
= 249 876
imp 971 89
all 972
imp 973 89
imp 974 89
imp 874 975
imp 976 89
imp 977 764
imp 970 978
imp 966 979
all 980
all 981
all 982
all 983
all 984
all 985
all 986
imp 915 307
all 988
all 989
imp 911 89
imp 990 991
imp 992 89
imp 993 89
imp 267 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
= 184 391
imp 1003 89
all 1004
imp 1005 89
imp 1006 307
all 1007
all 1008
* 350 127
s 1010
+ 1011 1
s 350
* 1013 5
s 1014
= 1012 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 1010
= 17 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
imp 1028 89
imp 1009 1029
imp 1030 89
imp 1031 89
imp 267 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1002 1040
all 1041
all 1042
imp 1002 89
all 1044
imp 1045 89
all 1046
+ 249 127
= 1048 390
v n11
= 184 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 307
all 1055
all 1056
s 342
* 1058 5
s 1059
= 312 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 249
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1057 1074
imp 1075 89
imp 1076 89
imp 267 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
= 351 316
imp 1086 89
all 1087
imp 1088 89
+ 321 142
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1089 1095
imp 1096 89
imp 1097 89
imp 310 1098
imp 1099 89
imp 1100 89
imp 267 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
* 59 142
= 1110 17
+ 353 1
= 1112 390
imp 1113 89
all 1114
imp 1115 89
= 142 0
imp 1116 1117
+ 390 1
= 1119 352
imp 1120 89
all 1121
imp 1122 89
+ 342 127
= 1124 268
v n15
= 184 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 307
all 1131
all 1132
v n13
s 1134
* 1135 5
s 1136
= 312 1137
imp 1138 89
all 1139
imp 1140 89
* 1 1137
+ 1142 249
= 17 1143
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 1141 1148
imp 1149 89
imp 1150 89
imp 1133 1151
imp 1152 89
imp 1153 89
imp 267 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
v n14
= 184 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 307
all 1168
all 1169
v n12
s 1171
* 1172 5
s 1173
= 351 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 142
= 17 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
imp 1187 89
imp 1170 1188
imp 1189 89
imp 1190 89
imp 267 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
* 59 313
= 1200 17
imp 1201 89
imp 418 1202
imp 1203 89
imp 1204 89
imp 1199 1205
imp 1206 89
imp 1207 89
imp 1162 1208
imp 1209 89
imp 1210 89
imp 1125 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1123 1225
imp 1226 89
imp 1118 1227
imp 1228 89
imp 1111 1229
imp 418 1230
imp 1109 1231
imp 1085 1232
imp 1049 1233
all 1234
all 1235
all 1236
all 1237
all 1238
all 1239
all 1240
= 7 0
imp 1242 89
all 1243
imp 1244 89
= 51 0
imp 1245 1246
+ 0 127
= 1248 142
= 312 355
imp 1250 89
all 1251
imp 1252 89
+ 360 249
= 17 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1253 1259
imp 1260 89
imp 1261 89
imp 349 1262
imp 1263 89
imp 1264 89
imp 267 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
= 351 254
imp 1274 89
all 1275
imp 1276 89
+ 259 142
= 17 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1277 1283
imp 1284 89
imp 1285 89
imp 458 1286
imp 1287 89
imp 1288 89
imp 267 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
* 59 51
= 1298 17
imp 1299 89
imp 418 1300
imp 1301 89
imp 1302 89
imp 1297 1303
imp 1304 89
imp 1305 89
imp 1273 1306
imp 1307 89
imp 1308 89
imp 1249 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 112 1323
imp 1324 89
imp 1247 1325
imp 1326 89
all 1327
imp 201 89
imp 1329 219
all 1330
all 1331
= 389 254
imp 1333 89
all 1334
imp 1335 89
+ 259 127
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1336 1342
imp 1343 89
imp 1344 89
imp 458 1345
imp 1346 89
imp 1347 89
imp 267 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
= 1 51
imp 1356 1357
all 1358
= 389 1015
imp 1360 89
all 1361
imp 1362 89
+ 1020 127
= 17 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1363 1369
imp 1370 89
imp 1371 89
imp 1009 1372
imp 1373 89
imp 1374 89
imp 267 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
= 184 352
imp 1384 89
all 1385
imp 1386 89
imp 1387 307
all 1388
all 1389
* 311 5
s 1391
= 389 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 127
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
imp 1405 89
imp 1390 1406
imp 1407 89
imp 1408 89
imp 267 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
* 183 1
= 5 1418
imp 1419 89
imp 1417 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1383 1425
all 1426
all 1427
= 351 1392
imp 1429 89
all 1430
imp 1431 89
+ 1397 142
= 17 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1432 1438
imp 1439 89
imp 1440 89
imp 1390 1441
imp 1442 89
imp 1443 89
imp 267 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1417 119
imp 1452 1453
all 1454
all 1455
all 1456
imp 418 1111
imp 1109 1458
imp 1085 1459
imp 1049 1460
imp 1229 1461
all 1462
all 1463
all 1464
all 1465
all 1466
all 1467
all 1468
+ 388 17
= 1470 142
= 312 142
imp 1472 89
all 1473
imp 1474 89
= 5 0
imp 1475 1476
= 143 249
imp 1478 89
all 1479
imp 1480 89
+ 352 127
= 1482 313
= 184 1134
imp 1484 89
all 1485
imp 1486 89
imp 1487 307
all 1488
all 1489
s 1050
* 1491 5
s 1492
= 312 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 249
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
imp 1490 1507
imp 1508 89
imp 1509 89
imp 267 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
= 184 1171
imp 1519 89
all 1520
imp 1521 89
imp 1522 307
all 1523
all 1524
s 268
* 1526 5
s 1527
= 351 1528
imp 1529 89
all 1530
imp 1531 89
* 1 1528
+ 1533 142
= 17 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1532 1539
imp 1540 89
imp 1541 89
imp 1525 1542
imp 1543 89
imp 1544 89
imp 267 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
* 59 249
= 1554 17
imp 1555 89
imp 418 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1560 89
imp 1561 89
imp 1518 1562
imp 1563 89
imp 1564 89
imp 1483 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1481 1579
imp 1580 89
imp 1477 1581
imp 1582 89
= 312 350
imp 1584 89
all 1585
imp 1586 89
imp 1587 206
= 351 249
imp 1589 89
all 1590
imp 1591 89
+ 353 127
= 1593 313
= 184 1172
imp 1595 89
all 1596
imp 1597 89
imp 1598 307
all 1599
all 1600
s 1526
* 1602 5
s 1603
= 351 1604
imp 1605 89
all 1606
imp 1607 89
* 1 1604
+ 1609 142
= 17 1610
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 1608 1615
imp 1616 89
imp 1617 89
imp 1601 1618
imp 1619 89
imp 1620 89
imp 267 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1111 89
imp 418 1630
imp 1631 89
imp 1632 89
imp 1629 1633
imp 1634 89
imp 1635 89
imp 1518 1636
imp 1637 89
imp 1638 89
imp 1594 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1592 1653
imp 1654 89
imp 1588 1655
imp 1656 89
s 311
+ 1658 1
= 1659 350
imp 1660 89
all 1661
imp 1662 89
imp 1663 231
= 1593 314
= 184 1135
imp 1666 89
all 1667
imp 1668 89
imp 1669 307
all 1670
all 1671
s 1491
* 1673 5
s 1674
= 312 1675
imp 1676 89
all 1677
imp 1678 89
* 1 1675
+ 1680 249
= 17 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1679 1686
imp 1687 89
imp 1688 89
imp 1672 1689
imp 1690 89
imp 1691 89
imp 267 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
+ 249 142
* 59 1701
= 1702 17
imp 1703 89
imp 418 1704
imp 1705 89
imp 1706 89
imp 1629 1707
imp 1708 89
imp 1709 89
imp 1700 1710
imp 1711 89
imp 1712 89
imp 1665 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 800 1727
imp 1728 89
imp 1664 1729
imp 1730 89
imp 1657 1731
imp 1583 1732
imp 1471 1733
all 1734
all 1735
all 1736
all 1737
all 1738
imp 1002 484
all 1740
all 1741
= 389 17
imp 1743 89
all 1744
imp 1745 89
imp 1746 206
imp 1109 1633
imp 1748 89
imp 1749 89
imp 1085 1750
imp 1751 89
imp 1752 89
imp 1049 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 613 1767
imp 1768 89
imp 1747 1769
imp 1770 89
imp 1771 206
imp 1746 1772
all 1773
all 1774
all 1775
= 351 127
imp 1777 89
all 1778
imp 1779 89
imp 1780 1476
= 128 142
imp 1782 89
all 1783
imp 1784 89
+ 390 127
= 1786 352
= 312 1528
imp 1788 89
all 1789
imp 1790 89
+ 1533 249
= 17 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
imp 1799 89
imp 1525 1800
imp 1801 89
imp 1802 89
imp 267 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
= 351 1060
imp 1812 89
all 1813
imp 1814 89
+ 1065 142
= 17 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1815 1821
imp 1822 89
imp 1823 89
imp 1057 1824
imp 1825 89
imp 1826 89
imp 267 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 1559
imp 1836 89
imp 1837 89
imp 1811 1838
imp 1839 89
imp 1840 89
imp 1787 1841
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
imp 1852 89
all 1853
imp 1854 89
imp 1785 1855
imp 1856 89
imp 1781 1857
imp 1858 89
imp 1780 206
imp 1835 1633
imp 1861 89
imp 1862 89
imp 1811 1863
imp 1864 89
imp 1865 89
imp 1787 1866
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
imp 1877 89
all 1878
imp 1879 89
imp 1785 1880
imp 1881 89
imp 1860 1882
imp 1883 89
imp 1884 119
imp 1859 1885
all 1886
all 1887
all 1888
all 1889
imp 195 1246
= 248 142
imp 380 1303
imp 1893 89
imp 1894 89
imp 1273 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 107 1912
imp 1913 89
imp 1891 1914
imp 1915 89
all 1916
= 351 388
imp 1918 89
all 1919
imp 1920 89
imp 1921 206
= 389 142
imp 1923 89
all 1924
imp 1925 89
+ 391 127
= 1927 352
= 184 1491
imp 1929 89
all 1930
imp 1931 89
imp 1932 307
all 1933
all 1934
s 1058
* 1936 5
s 1937
= 351 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 142
= 17 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
imp 1951 89
imp 1935 1952
imp 1953 89
imp 1954 89
imp 267 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 1633
imp 1964 89
imp 1965 89
imp 1811 1966
imp 1967 89
imp 1968 89
imp 1928 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1926 1983
imp 1984 89
imp 1922 1985
imp 1986 89
+ 1013 1
= 1988 388
imp 1989 89
all 1990
imp 1991 89
imp 1992 231
= 389 350
imp 1994 89
all 1995
imp 1996 89
= 1927 353
= 312 1604
imp 1999 89
all 2000
imp 2001 89
+ 1609 249
= 17 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
imp 2010 89
imp 1601 2011
imp 2012 89
imp 2013 89
imp 267 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 1963 1707
imp 2023 89
imp 2024 89
imp 2022 2025
imp 2026 89
imp 2027 89
imp 1998 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 1997 2042
imp 2043 89
imp 1993 2044
imp 2045 89
imp 1987 2046
imp 1859 2047
all 2048
all 2049
all 2050
all 2051
imp 1771 89
all 2053
imp 2054 89
all 2055
all 2056
* 5 249
s 2058
+ 2059 1
= 2060 293
imp 2061 89
all 2062
imp 2063 89
+ 298 2058
= 142 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2064 2070
imp 2071 89
imp 287 2072
imp 455 2073
all 2074
all 2075
imp 2076 459
imp 2077 89
imp 2078 89
imp 267 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
all 2087
s 161
+ 2089 1
= 2090 163
imp 2091 89
all 2092
imp 2093 89
imp 123 2094
imp 480 2095
imp 1780 2096
all 2097
all 2098
all 2099
all 2100
* 5 352
s 2102
+ 2103 1
= 2104 293
imp 2105 89
all 2106
imp 2107 89
+ 298 2102
= 142 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2108 2114
imp 2115 89
imp 287 2116
imp 915 2117
all 2118
all 2119
imp 2120 991
imp 2121 89
imp 2122 89
imp 267 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 1006 2117
all 2132
all 2133
* 127 249
s 2135
+ 2136 1
= 2137 1015
imp 2138 89
all 2139
imp 2140 89
+ 1020 2135
= 17 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2141 2147
imp 2148 89
imp 2149 89
imp 2134 2150
imp 2151 89
imp 2152 89
imp 267 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2131 2161
all 2162
all 2163
all 2164
= 143 51
imp 2166 89
all 2167
imp 2168 89
imp 2169 1476
= 17 0
imp 2171 1476
* 5 342
s 2173
+ 2174 1
= 2175 293
imp 2176 89
all 2177
imp 2178 89
+ 298 2173
= 142 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2179 2185
imp 2186 89
imp 287 2187
imp 1387 2188
all 2189
all 2190
imp 2191 1406
imp 2192 89
imp 2193 89
imp 267 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
= 64 127
imp 2203 89
imp 2202 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
= 252 142
imp 2210 89
all 2211
imp 2212 89
imp 2171 89
* 142 1
= 2215 5
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2214 2220
imp 2213 2221
imp 2222 89
imp 2209 2223
imp 2224 89
imp 2225 89
imp 2172 2226
imp 2227 89
imp 2228 89
imp 2170 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
all 2237
all 2238
= 252 17
imp 2240 89
all 2241
imp 2242 89
imp 1357 89
= 1 17
imp 2244 2245
imp 654 2246
all 2247
imp 2248 89
imp 2243 2249
imp 2250 89
= 128 51
imp 2252 89
all 2253
imp 2254 89
imp 2255 1476
= 127 0
imp 2257 1476
* 5 313
s 2259
+ 2260 1
= 2261 293
imp 2262 89
all 2263
imp 2264 89
+ 298 2259
= 142 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 2265 2271
imp 2272 89
imp 287 2273
imp 1387 2274
all 2275
all 2276
imp 2277 1406
imp 2278 89
imp 2279 89
imp 267 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
= 64 142
imp 2289 89
imp 2288 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
= 252 127
imp 2296 89
all 2297
imp 2298 89
imp 2257 89
= 493 5
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2300 2305
imp 2299 2306
imp 2307 89
imp 2295 2308
imp 2309 89
imp 2310 89
imp 2258 2311
imp 2312 89
imp 2313 89
imp 2256 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2251 2319
imp 2251 89
imp 2321 206
imp 2322 89
imp 2320 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
all 2328
all 2329
imp 2131 89
all 2331
imp 2332 89
all 2333
all 2334
= 70 5
imp 2336 89
all 2337
imp 2338 89
imp 2339 2304
imp 497 2340
all 2341
all 2342
all 2343
* 5 390
s 2345
+ 2346 1
= 2347 293
imp 2348 89
all 2349
imp 2350 89
+ 298 2345
= 142 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2351 2357
imp 2358 89
imp 287 2359
imp 455 2360
all 2361
all 2362
imp 2363 1345
imp 2364 89
imp 2365 89
imp 267 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 1357
all 2375
all 2376
imp 2134 1372
imp 2378 89
imp 2379 89
imp 267 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
* 1 127
= 5 2389
imp 2390 89
imp 2288 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2388 2396
all 2397
all 2398
all 2399
imp 2277 1441
imp 2401 89
imp 2402 89
imp 267 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2288 119
imp 2411 2412
all 2413
all 2414
all 2415
all 2416
imp 915 2188
all 2418
all 2419
imp 2420 991
imp 2421 89
imp 2422 89
imp 267 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
+ 313 390
= 184 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 2188
all 2437
all 2438
* 249 127
s 2440
+ 2441 1
+ 390 142
s 2443
* 2444 5
s 2445
= 2442 2446
imp 2447 89
all 2448
imp 2449 89
* 1 2446
+ 2451 2440
= 17 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 2450 2457
imp 2458 89
imp 2459 89
imp 2439 2460
imp 2461 89
imp 2462 89
imp 267 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2431 2471
all 2472
all 2473
imp 2131 2474
all 2475
all 2476
all 2477
imp 384 2188
all 2479
all 2480
= 351 393
imp 2482 89
all 2483
imp 2484 89
+ 398 142
= 17 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2485 2491
imp 2492 89
imp 2493 89
imp 2481 2494
imp 2495 89
imp 2496 89
imp 267 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2202 2339
imp 2505 2506
imp 147 2507
all 2508
all 2509
all 2510
all 2511
all 2512
* 587 1
= 2514 163
imp 2515 89
all 2516
imp 2517 89
imp 2518 2339
imp 2214 2519
all 2520
all 2521
all 2522
= 252 249
imp 2524 89
all 2525
imp 2526 89
* 5 268
s 2528
+ 2529 1
= 2530 293
imp 2531 89
all 2532
imp 2533 89
+ 298 2528
= 142 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2534 2540
imp 2541 89
imp 287 2542
imp 1387 2543
all 2544
all 2545
imp 2546 1406
imp 2547 89
imp 2548 89
imp 267 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 2203
all 2558
* 249 1
= 2560 5
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 346 2543
all 2566
all 2567
= 389 355
imp 2569 89
all 2570
imp 2571 89
+ 360 127
= 17 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2572 2578
imp 2579 89
imp 2580 89
imp 2568 2581
imp 2582 89
imp 2583 89
imp 267 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 735
all 2593
= 143 17
imp 2595 89
all 2596
imp 2597 89
imp 2594 2598
imp 2598 2594
imp 2600 89
imp 2599 2601
imp 2602 89
imp 2565 2603
imp 2559 2604
imp 2214 2605
imp 2527 2606
all 2607
all 2608
all 2609
all 2610
all 2611
+ 249 1
= 2613 51
imp 2614 89
all 2615
imp 2616 89
imp 2617 2171
imp 2257 2171
imp 384 2543
all 2620
all 2621
imp 2622 407
imp 2623 89
imp 2624 89
imp 267 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
* 1 17
= 2634 142
imp 2635 89
imp 2633 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
= 2560 17
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2300 2646
imp 2527 2647
imp 2648 89
imp 2641 2649
imp 2650 89
imp 2651 89
imp 2619 2652
imp 2653 89
imp 2654 89
imp 2618 2655
imp 2656 89
imp 2202 2203
imp 2657 2658
all 2659
all 2660
all 2661
all 2662
all 2663
all 2658
imp 2231 2665
all 2666
all 2667
all 2668
all 2669
imp 2231 2222
all 2671
all 2672
all 2673
all 2674
imp 2202 735
all 2676
imp 2231 2677
all 2678
all 2679
all 2680
all 2681
imp 246 1476
= 64 0
imp 2684 89
imp 2288 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 246 89
imp 2691 2305
imp 2299 2692
imp 2693 89
imp 2690 2694
imp 2695 89
imp 2696 89
imp 2683 2697
imp 2698 89
imp 2699 89
imp 2256 2700
imp 2701 89
imp 2702 1476
all 2703
all 2704
all 2705
imp 2231 2170
all 2707
all 2708
all 2709
all 2710
= 1119 51
imp 2712 89
all 2713
imp 2714 89
imp 2715 2257
imp 1117 2257
* 5 1050
s 2718
+ 2719 1
= 2720 293
imp 2721 89
all 2722
imp 2723 89
+ 298 2718
= 142 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2724 2730
imp 2731 89
imp 287 2732
imp 346 2733
all 2734
all 2735
imp 2736 2581
imp 2737 89
imp 2738 89
imp 267 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
= 2389 249
imp 2748 89
imp 2747 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
= 252 390
imp 2755 89
all 2756
imp 2757 89
imp 1117 89
* 390 1
= 2760 127
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2759 2765
imp 2758 2766
imp 2767 89
imp 2754 2768
imp 2769 89
imp 2770 89
imp 2717 2771
imp 2772 89
imp 2773 89
imp 2716 2774
imp 2775 89
imp 2715 1476
imp 1117 1476
imp 1387 2733
all 2779
all 2780
imp 2781 1406
imp 2782 89
imp 2783 89
imp 267 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
= 64 249
imp 2793 89
imp 2792 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
= 2760 5
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2759 2804
imp 2758 2805
imp 2806 89
imp 2799 2807
imp 2808 89
imp 2809 89
imp 2778 2810
imp 2811 89
imp 2812 89
imp 2777 2813
imp 2814 89
= 127 5
imp 2815 2816
imp 2776 2817
all 2818
all 2819
all 2820
all 2821
all 2822
all 2823
imp 2815 89
all 2825
imp 2826 89
imp 2827 2245
all 2828
imp 2231 2829
all 2830
all 2831
all 2832
all 2833
imp 231 89
all 2835
imp 2836 89
imp 2837 206
all 2838
imp 523 523
imp 102 2840
all 2841
imp 2842 89
imp 92 2843
imp 2844 89
imp 2845 89
imp 102 2846
imp 2847 89
all 2848
+ 69 1
= 2850 127
imp 2851 89
imp 661 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 484 2860
all 2861
all 2862
= 1 127
imp 2171 2864
+ 493 5
= 2866 142
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 661 2871
imp 2872 89
imp 731 2873
imp 2874 89
imp 2865 2875
imp 2876 89
imp 2854 2877
all 2878
all 2879
all 2880
all 2881
imp 1476 2245
+ 70 5
= 2884 127
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 617 2889
imp 2890 89
imp 480 2891
imp 2892 89
imp 2883 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
all 2898
all 2899
imp 654 523
imp 735 2901
all 2902
imp 2903 89
imp 523 2904
imp 2905 89
imp 2906 89
imp 654 2907
imp 2908 89
imp 735 523
imp 654 2910
all 2911
imp 2912 89
imp 654 2913
imp 2914 89
imp 2915 89
imp 523 2916
imp 2917 89
imp 2909 2918
all 2919
all 2920
all 2921
= 493 18
imp 2923 89
all 2924
imp 2925 89
imp 2926 2304
imp 497 2927
all 2928
all 2929
all 2930
imp 2926 497
imp 2304 2932
all 2933
all 2934
all 2935
+ 17 163
+ 0 493
= 2937 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 2339
all 2946
all 2947
* 249 5
+ 142 2949
+ 127 2560
= 2950 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
+ 127 2949
+ 17 2560
= 2959 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
= 2950 2960
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2967 2974
imp 2958 2975
all 2976
all 2977
all 2978
all 2979
* 142 5
+ 127 2981
+ 17 2215
= 2982 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
+ 17 2981
+ 127 2215
= 2991 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2990 2999
all 3000
all 3001
all 3002
= 2215 127
imp 3004 89
all 3005
imp 3006 89
imp 2990 2967
imp 3007 3008
all 3009
all 3010
all 3011
all 3012
imp 2339 2945
all 3014
all 3015
imp 606 523
imp 735 3017
all 3018
imp 3019 89
imp 735 3020
imp 3021 89
imp 3022 89
imp 654 3023
imp 3024 89
imp 654 3017
all 3026
imp 3027 89
imp 735 3028
imp 3029 89
imp 3030 89
imp 523 3031
imp 3032 89
imp 3025 3033
imp 2958 3034
all 3035
all 3036
all 3037
all 3038
= 7 142
imp 3040 89
all 3041
imp 3042 89
+ 587 1
= 3044 142
imp 3045 89
imp 3043 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 731 3051
imp 3052 89
imp 2172 3053
imp 3054 89
imp 2854 3055
all 3056
all 3057
all 3058
all 3059
imp 1476 206
imp 480 2857
imp 3062 89
imp 3061 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
all 3068
all 3069
= 389 249
imp 3071 89
all 3072
imp 3073 89
* 142 127
+ 3075 17
= 3076 249
imp 3077 89
imp 3074 3078
imp 3079 89
= 7 249
imp 3081 89
all 3082
imp 3083 89
+ 2981 1
= 3085 249
imp 3086 89
imp 3084 3087
imp 3088 89
= 17 1
imp 3090 89
imp 2816 3091
imp 3092 89
imp 3089 3093
imp 3080 3094
all 3095
all 3096
all 3097
all 3098
all 3099
all 3100
imp 2877 2854
imp 3055 3102
imp 731 3103
all 3104
all 3105
all 3106
all 3107
imp 2877 2851
imp 3055 3109
all 3110
all 3111
all 3112
all 3113
+ 142 493
= 2937 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 2895 3122
all 3123
all 3124
all 3125
= 5 17
imp 2257 3127
= 184 142
imp 3129 89
all 3130
imp 3131 89
+ 2215 17
= 3133 127
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3132 3138
imp 3139 89
imp 598 3140
imp 3141 89
imp 3128 3142
imp 3143 89
imp 606 2910
all 3145
imp 3146 89
imp 654 3147
imp 3148 89
imp 3149 89
imp 735 3150
imp 3151 89
imp 3033 3152
imp 3144 3153
all 3154
all 3155
all 3156
all 3157
imp 2909 89
all 3159
imp 3160 89
imp 613 3161
all 3162
all 3163
all 3164
all 3161
all 3166
imp 2339 2518
all 3168
all 3169
all 3170
= 493 249
imp 3172 89
all 3173
imp 3174 89
= 493 142
imp 3176 89
all 3177
imp 3178 89
= 59 390
imp 3180 89
all 3181
imp 3182 89
imp 606 735
imp 3183 3184
all 3185
imp 3186 89
imp 3179 3187
imp 3188 89
imp 3189 89
imp 3175 3190
imp 3191 89
* 17 249
= 59 3193
imp 3194 89
all 3195
imp 3196 89
* 17 142
= 59 3198
imp 3199 89
all 3200
imp 3201 89
* 17 127
= 59 3203
imp 3204 89
all 3205
imp 3206 89
imp 3202 3207
imp 3197 3208
imp 3192 3209
all 3210
all 3211
all 3212
all 3213
all 3214
imp 119 2339
all 3216
all 3217
imp 523 1357
imp 654 3219
all 3220
= 55 17
imp 3222 89
all 3223
imp 3224 89
= 59 51
imp 3226 89
all 3227
imp 3228 89
imp 523 3229
imp 654 3230
all 3231
imp 3232 89
imp 97 3233
imp 3234 89
imp 3235 89
imp 3225 3236
imp 3237 89
imp 3221 3238
all 3239
all 3240
imp 654 1357
imp 523 3242
all 3243
= 59 587
imp 3245 89
all 3246
imp 3247 89
imp 3248 654
imp 654 3248
imp 3250 89
imp 3249 3251
imp 3252 89
imp 3244 3253
all 3254
all 3255
all 3256
imp 735 1357
imp 523 3258
all 3259
imp 3248 523
imp 523 3248
imp 3262 89
imp 3261 3263
imp 3264 89
imp 3260 3265
all 3266
all 3267
all 3268
imp 2244 2864
imp 735 3270
all 3271
imp 3272 89
imp 2299 3273
imp 3274 89
imp 497 89
imp 501 89
imp 2305 3277
imp 3276 3278
imp 3275 3279
all 3280
all 3281
all 3282
= 252 352
imp 3284 89
all 3285
imp 3286 89
= 59 313
imp 3288 89
all 3289
imp 3290 89
= 1 352
imp 2244 3292
imp 3291 3293
all 3294
imp 3295 89
imp 3287 3296
imp 3297 89
= 249 0
imp 3299 89
+ 352 1
= 3301 51
imp 3302 89
all 3303
imp 3304 89
imp 3305 2257
imp 3299 2257
* 5 1171
s 3308
+ 3309 1
= 3310 293
imp 3311 89
all 3312
imp 3313 89
+ 298 3308
= 142 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3321 89
imp 287 3322
imp 346 3323
all 3324
all 3325
imp 3326 2581
imp 3327 89
imp 3328 89
imp 267 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
= 2634 390
imp 3338 89
imp 3337 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
* 352 1
= 3345 17
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3300 3350
imp 3287 3351
imp 3352 89
imp 3344 3353
imp 3354 89
imp 3355 89
imp 3307 3356
imp 3357 89
imp 3358 89
imp 3306 3359
imp 3360 89
imp 3305 2171
imp 1117 2171
imp 384 3323
all 3364
all 3365
imp 3366 407
imp 3367 89
imp 3368 89
imp 267 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 2794
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
= 3345 5
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 2759 3387
imp 3287 3388
imp 3389 89
imp 3382 3390
imp 3391 89
imp 3392 89
imp 3363 3393
imp 3394 89
imp 3395 89
imp 3362 3396
imp 3397 89
+ 127 17
= 3399 0
imp 3305 3400
* 249 142
= 3402 0
imp 3403 3400
+ 342 313
= 184 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 3323
all 3410
all 3411
+ 352 390
s 3413
* 3414 5
s 3415
= 389 3416
imp 3417 89
all 3418
imp 3419 89
* 1 3416
+ 3421 127
= 17 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3420 3427
imp 3428 89
imp 3429 89
imp 3412 3430
imp 3431 89
imp 3432 89
imp 267 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
* 1 69
* 390 249
= 3442 3443
imp 3444 89
imp 3441 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3403 89
= 3345 69
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3451 3456
imp 3287 3457
imp 3458 89
imp 3450 3459
imp 3460 89
imp 3461 89
imp 3404 3462
imp 3463 89
imp 3464 89
imp 3401 3465
imp 3466 89
imp 3398 3467
imp 3361 3468
imp 2759 3469
imp 3300 3470
imp 3298 3471
all 3472
all 3473
all 3474
all 3475
all 3476
all 3477
all 3478
imp 1476 89
imp 3403 2257
= 64 3443
imp 3482 89
imp 3337 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3451 3387
imp 3287 3489
imp 3490 89
imp 3488 3491
imp 3492 89
imp 3493 89
imp 3481 3494
imp 3495 89
imp 3496 89
imp 3306 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3299 2171
= 64 390
imp 3504 89
imp 3377 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3300 3387
imp 3287 3511
imp 3512 89
imp 3510 3513
imp 3514 89
imp 3515 89
imp 3503 3516
imp 3517 89
imp 3518 89
imp 3362 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3305 1476
imp 1387 3323
all 3526
all 3527
imp 3528 1406
imp 3529 89
imp 3530 89
imp 267 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 2794
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 3390
imp 3545 89
imp 3546 89
imp 2778 3547
imp 3548 89
imp 3549 89
imp 3525 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
= 17 8
imp 3555 3556
imp 3524 3557
imp 3502 3558
all 3559
all 3560
all 3561
imp 207 3562
imp 3480 3563
imp 3275 3564
all 3565
all 3566
all 3567
= 59 352
imp 3569 89
all 3570
imp 3571 89
= 1 390
imp 2244 3573
imp 3572 3574
all 3575
imp 3576 89
imp 2758 3577
imp 3578 89
imp 3579 3502
imp 3579 89
imp 3581 2171
imp 3582 89
imp 3580 3583
imp 3584 89
imp 3579 3524
imp 3581 1476
imp 3587 89
imp 3586 3588
imp 3589 89
imp 3579 3555
imp 3581 206
imp 3592 89
imp 3591 3593
imp 3594 89
imp 3595 3556
imp 3590 3596
imp 3585 3597
all 3598
all 3599
all 3600
imp 207 3601
imp 3480 3602
all 3603
all 3604
all 3605
imp 1771 484
imp 613 3607
all 3608
all 3609
all 3610
imp 1992 206
imp 2022 1966
imp 3613 89
imp 3614 89
imp 1998 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 1997 3629
imp 3630 89
imp 3612 3631
imp 3632 89
* 388 5
* 1 183
= 3634 3635
imp 3633 3636
imp 1859 3637
all 3638
all 3639
all 3640
all 3641
= 390 208
imp 3643 89
all 3644
hyp
spec 213 249 3646
= 0 249
= 471 390
imp 3649 89
all 3650
imp 3651 89
= 0 1
imp 3653 89
imp 484 3654
spec 204 0 3646
spec 3655 249 3656
= 2613 390
imp 3658 89
all 3659
imp 3660 89
= 471 249
imp 3662 89
all 3663
imp 3664 89
= 1119 5
imp 3666 89
all 3667
imp 3668 89
imp 3669 484
imp 3652 3670
imp 123 484
imp 480 3672
all 3673
spec 140 51 3646
spec 3674 142 3675
spec 3671 249 3676
= 0 142
imp 3678 89
= 2 249
imp 3680 89
all 3681
imp 3682 89
imp 3654 484
imp 112 3684
spec 225 0 3646
spec 3685 142 3686
spec 112 142 3646
mp 3683 3687 3688
refl 0
law 3690
subst 206 0 142 3646 3691
mp 1117 3646 3692
intro 3693
mp 3679 3689 3694
mp 3665 3677 3695
mp 3661 3696 3646
mp 3652 3657 3697
refl 249
law 3699
subst 3573 249 0 3646 3700
mp 3648 3698 3701
intro 3702
mp 3300 3647 3703
= 2613 3399
imp 3705 89
all 3706
imp 3707 89
mp 3300 3647 3646
= 1119 248
imp 3710 89
all 3711
imp 3712 89
= 351 17
imp 3714 89
all 3715
imp 3716 89
imp 3717 206
= 25 142
imp 3719 89
all 3720
imp 3721 89
= 1048 352
imp 1811 1750
imp 3724 89
imp 3725 89
imp 3723 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3722 3740
imp 3741 89
imp 3718 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
spec 2056 5 3646
spec 3747 1 3748
= 3301 1701
imp 3750 89
all 3751
imp 3752 89
= 252 1050
imp 3754 89
all 3755
imp 3756 89
= 59 1171
imp 3758 89
all 3759
imp 3760 89
= 1 1050
imp 2244 3762
imp 3761 3763
all 3764
imp 3765 89
imp 3757 3766
imp 3767 89
+ 1171 1
= 3769 51
imp 3770 89
all 3771
imp 3772 89
imp 3773 1476
v n17
* 5 3775
s 3776
+ 3777 1
= 3778 293
imp 3779 89
all 3780
imp 3781 89
+ 298 3776
= 142 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3782 3788
imp 3789 89
imp 287 3790
imp 1387 3791
all 3792
all 3793
imp 3794 1406
imp 3795 89
imp 3796 89
imp 267 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 2204
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
= 252 1171
imp 3811 89
all 3812
imp 3813 89
* 1171 1
= 3815 5
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 2214 3820
imp 3814 3821
imp 3822 89
imp 3810 3823
imp 3824 89
imp 3825 89
imp 2172 3826
imp 3827 89
imp 3828 89
imp 3774 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3768 3834
imp 3768 89
imp 3836 206
imp 3837 89
imp 3835 3838
imp 3839 89
imp 3840 89
all 3841
spec 2329 1 3646
spec 2328 342 3843
+ 313 1
+ 390 249
= 3845 3846
imp 3847 89
all 3848
imp 3849 89
= 59 1134
imp 3851 89
all 3852
imp 3853 89
= 1 1171
imp 2244 3855
imp 3854 3856
all 3857
imp 3858 89
imp 3814 3859
imp 3860 89
+ 1134 1
= 3862 51
imp 3863 89
all 3864
imp 3865 89
imp 3866 1476
* 1050 127
= 3868 0
imp 3869 1476
v n18
* 5 3871
s 3872
+ 3873 1
= 3874 293
imp 3875 89
all 3876
imp 3877 89
+ 298 3872
= 142 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3878 3884
imp 3885 89
imp 287 3886
imp 1387 3887
all 3888
all 3889
imp 3890 1406
imp 3891 89
imp 3892 89
imp 267 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
* 1171 142
= 64 3902
imp 3903 89
imp 3901 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
= 252 1134
imp 3910 89
all 3911
imp 3912 89
imp 3869 89
* 1134 1
= 3915 5
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3914 3920
imp 3913 3921
imp 3922 89
imp 3909 3923
imp 3924 89
imp 3925 89
imp 3870 3926
imp 3927 89
imp 3928 89
imp 3867 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3861 3934
imp 3861 89
imp 3936 206
imp 3937 89
imp 3935 3938
imp 3939 89
imp 3940 89
all 3941
= 3902 0
imp 3943 1476
* 1134 249
= 64 3945
imp 3946 89
imp 2288 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3943 89
imp 3953 2305
imp 2299 3954
imp 3955 89
imp 3952 3956
imp 3957 89
imp 3958 89
imp 3944 3959
imp 3960 89
imp 3961 89
imp 2256 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 2251 3967
imp 3968 2323
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
* 342 5
spec 2329 3974 3646
spec 3973 268 3975
+ 342 1
= 3977 3413
imp 3978 89
all 3979
imp 3980 89
+ 268 1
= 3982 5
imp 3983 89
all 3984
imp 3985 89
+ 313 5
+ 342 17
= 3988 1
= 390 0
imp 3866 3990
= 268 0
imp 3992 3990
imp 1522 3887
all 3994
all 3995
= 389 1528
imp 3997 89
all 3998
imp 3999 89
+ 1533 127
= 17 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 4000 4006
imp 4007 89
imp 4008 89
imp 3996 4009
imp 4010 89
imp 4011 89
imp 267 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
= 64 1050
imp 4021 89
imp 4020 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 3992 89
imp 4028 3920
imp 3913 4029
imp 4030 89
imp 4027 4031
imp 4032 89
imp 4033 89
imp 3993 4034
imp 4035 89
imp 4036 89
imp 3991 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 3861 4042
imp 3936 3299
imp 4044 89
imp 4043 4045
imp 4046 89
= 352 0
imp 3866 4048
= 313 0
imp 4050 4048
imp 1487 3887
all 4052
all 4053
= 389 1493
imp 4055 89
all 4056
imp 4057 89
+ 1498 127
= 17 4059
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 4058 4064
imp 4065 89
imp 4066 89
imp 4054 4067
imp 4068 89
imp 4069 89
imp 267 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
= 64 342
imp 4079 89
imp 4078 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4050 89
imp 4086 3920
imp 3913 4087
imp 4088 89
imp 4085 4089
imp 4090 89
imp 4091 89
imp 4051 4092
imp 4093 89
imp 4094 89
imp 4049 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 3861 4100
imp 3936 3990
imp 4102 89
imp 4101 4103
imp 4104 89
* 313 268
= 4106 0
imp 4107 1476
* 342 1050
= 64 4109
imp 4110 89
imp 3901 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4107 89
imp 4117 3920
imp 3913 4118
imp 4119 89
imp 4116 4120
imp 4121 89
imp 4122 89
imp 4108 4123
imp 4124 89
imp 4125 89
imp 3867 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 3861 4131
imp 4132 3938
imp 4133 89
= 59 1163
imp 4135 89
all 4136
imp 4137 89
= 1 1134
imp 2244 4139
imp 4138 4140
all 4141
imp 4142 89
imp 3913 4143
imp 4144 89
+ 1163 1
= 4146 51
imp 4147 89
all 4148
imp 4149 89
imp 4150 2171
= 4109 0
imp 4152 2171
v n19
* 5 4154
s 4155
+ 4156 1
= 4157 293
imp 4158 89
all 4159
imp 4160 89
+ 298 4155
= 142 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4161 4167
imp 4168 89
imp 287 4169
imp 384 4170
all 4171
all 4172
imp 4173 407
imp 4174 89
imp 4175 89
imp 267 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
* 268 1171
= 64 4185
imp 4186 89
imp 4184 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
= 252 1163
imp 4193 89
all 4194
imp 4195 89
imp 4152 89
* 1163 1
= 4198 5
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4197 4203
imp 4196 4204
imp 4205 89
imp 4192 4206
imp 4207 89
imp 4208 89
imp 4153 4209
imp 4210 89
imp 4211 89
imp 4151 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4145 4217
imp 4145 89
imp 4219 1476
imp 4220 89
imp 4218 4221
imp 4222 89
imp 4150 4050
= 342 0
imp 4225 4050
imp 1167 4170
all 4227
all 4228
= 389 1174
imp 4230 89
all 4231
imp 4232 89
+ 1179 127
= 17 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4233 4239
imp 4240 89
imp 4241 89
imp 4229 4242
imp 4243 89
imp 4244 89
imp 267 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
= 64 268
imp 4254 89
imp 4253 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4225 89
imp 4261 4203
imp 4196 4262
imp 4263 89
imp 4260 4264
imp 4265 89
imp 4266 89
imp 4226 4267
imp 4268 89
imp 4269 89
imp 4224 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4145 4275
imp 4219 4048
imp 4277 89
imp 4276 4278
imp 4279 89
imp 4150 1476
= 1050 0
imp 4282 1476
imp 1387 4170
all 4284
all 4285
imp 4286 1406
imp 4287 89
imp 4288 89
imp 267 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
= 64 1171
imp 4298 89
imp 4297 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4282 89
imp 4305 4203
imp 4196 4306
imp 4307 89
imp 4304 4308
imp 4309 89
imp 4310 89
imp 4283 4311
imp 4312 89
imp 4313 89
imp 4281 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4145 4319
imp 4219 206
imp 4321 89
imp 4320 4322
imp 4323 89
= 5 3301
imp 4324 4325
imp 4280 4326
imp 4223 4327
= 59 1126
imp 4329 89
all 4330
imp 4331 89
= 1 1163
imp 2244 4333
imp 4332 4334
all 4335
imp 4336 89
imp 4196 4337
imp 4338 89
+ 1126 1
= 4340 51
imp 4341 89
all 4342
imp 4343 89
imp 4344 2257
= 4185 0
imp 4346 2257
v n20
* 5 4348
s 4349
+ 4350 1
= 4351 293
imp 4352 89
all 4353
imp 4354 89
+ 298 4349
= 142 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4355 4361
imp 4362 89
imp 287 4363
imp 346 4364
all 4365
all 4366
imp 4367 2581
imp 4368 89
imp 4369 89
imp 267 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
* 1050 1134
= 64 4379
imp 4380 89
imp 4378 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
= 252 1126
imp 4387 89
all 4388
imp 4389 89
imp 4346 89
* 1126 1
= 4392 5
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 4391 4397
imp 4390 4398
imp 4399 89
imp 4386 4400
imp 4401 89
imp 4402 89
imp 4347 4403
imp 4404 89
imp 4405 89
imp 4345 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4339 4411
imp 4339 89
imp 4413 2171
imp 4414 89
imp 4412 4415
imp 4416 89
imp 4344 2171
imp 3992 2171
imp 384 4364
all 4420
all 4421
imp 4422 407
imp 4423 89
imp 4424 89
imp 267 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 4022
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4028 4397
imp 4390 4439
imp 4440 89
imp 4438 4441
imp 4442 89
imp 4443 89
imp 4419 4444
imp 4445 89
imp 4446 89
imp 4418 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4339 4452
imp 4413 1476
imp 4454 89
imp 4453 4455
imp 4456 89
imp 4344 1476
= 1171 0
imp 4459 1476
imp 1387 4364
all 4461
all 4462
imp 4463 1406
imp 4464 89
imp 4465 89
imp 267 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
= 64 1134
imp 4475 89
imp 4474 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4459 89
imp 4482 4397
imp 4390 4483
imp 4484 89
imp 4481 4485
imp 4486 89
imp 4487 89
imp 4460 4488
imp 4489 89
imp 4490 89
imp 4458 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4339 4496
imp 4413 206
imp 4498 89
imp 4497 4499
imp 4500 89
imp 4501 3556
imp 4457 4502
imp 4417 4503
all 4504
v n16
= 59 4506
imp 4507 89
all 4508
imp 4509 89
= 1 1126
imp 2244 4511
imp 4510 4512
all 4513
imp 4514 89
imp 4390 4515
imp 4516 89
+ 4506 1
= 4518 51
imp 4519 89
all 4520
imp 4521 89
imp 4522 2257
= 4379 0
imp 4524 2257
v n21
* 5 4526
s 4527
+ 4528 1
= 4529 293
imp 4530 89
all 4531
imp 4532 89
+ 298 4527
= 142 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4533 4539
imp 4540 89
imp 287 4541
imp 346 4542
all 4543
all 4544
imp 4545 2581
imp 4546 89
imp 4547 89
imp 267 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
* 1171 1163
= 64 4557
imp 4558 89
imp 4556 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
= 252 4506
imp 4565 89
all 4566
imp 4567 89
imp 4524 89
* 4506 1
= 4570 5
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4568 4576
imp 4577 89
imp 4564 4578
imp 4579 89
imp 4580 89
imp 4525 4581
imp 4582 89
imp 4583 89
imp 4523 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4517 4589
imp 4517 89
imp 4591 2171
imp 4592 89
imp 4590 4593
imp 4594 89
imp 4522 2171
imp 4282 2171
imp 384 4542
all 4598
all 4599
imp 4600 407
imp 4601 89
imp 4602 89
imp 267 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 4299
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4305 4575
imp 4568 4617
imp 4618 89
imp 4616 4619
imp 4620 89
imp 4621 89
imp 4597 4622
imp 4623 89
imp 4624 89
imp 4596 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4517 4630
imp 4591 1476
imp 4632 89
imp 4631 4633
imp 4634 89
imp 4522 1476
= 1134 0
imp 4637 1476
imp 1387 4542
all 4639
all 4640
imp 4641 1406
imp 4642 89
imp 4643 89
imp 267 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
= 64 1163
imp 4653 89
imp 4652 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4637 89
imp 4660 4575
imp 4568 4661
imp 4662 89
imp 4659 4663
imp 4664 89
imp 4665 89
imp 4638 4666
imp 4667 89
imp 4668 89
imp 4636 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4517 4674
imp 4591 206
imp 4676 89
imp 4675 4677
imp 4678 89
imp 4679 3556
imp 4635 4680
imp 4595 4681
all 4682
all 4683
imp 4048 89
= 59 3775
imp 4686 89
all 4687
imp 4688 89
= 1 4506
imp 2244 4690
imp 4689 4691
all 4692
imp 4693 89
imp 4568 4694
imp 4695 89
+ 3775 1
= 4697 51
imp 4698 89
all 4699
imp 4700 89
imp 4701 2257
imp 3943 2257
v n22
* 5 4704
s 4705
+ 4706 1
= 4707 293
imp 4708 89
all 4709
imp 4710 89
+ 298 4705
= 142 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
imp 287 4719
imp 346 4720
all 4721
all 4722
imp 4723 2581
imp 4724 89
imp 4725 89
imp 267 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 3947
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
= 252 3775
imp 4740 89
all 4741
imp 4742 89
* 3775 1
= 4744 5
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 3953 4749
imp 4743 4750
imp 4751 89
imp 4739 4752
imp 4753 89
imp 4754 89
imp 4703 4755
imp 4756 89
imp 4757 89
imp 4702 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4696 4763
imp 4696 89
imp 4765 2171
imp 4766 89
imp 4764 4767
imp 4768 89
imp 4701 2171
imp 4459 2171
imp 384 4720
all 4772
all 4773
imp 4774 407
imp 4775 89
imp 4776 89
imp 267 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 4476
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4482 4749
imp 4743 4791
imp 4792 89
imp 4790 4793
imp 4794 89
imp 4795 89
imp 4771 4796
imp 4797 89
imp 4798 89
imp 4770 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4696 4804
imp 4765 1476
imp 4806 89
imp 4805 4807
imp 4808 89
imp 4701 1476
imp 1387 4720
all 4811
all 4812
imp 4813 1406
imp 4814 89
imp 4815 89
imp 267 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 2794
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 2759 4749
imp 4743 4830
imp 4831 89
imp 4829 4832
imp 4833 89
imp 4834 89
imp 2778 4835
imp 4836 89
imp 4837 89
imp 4810 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4696 4843
imp 4765 206
imp 4845 89
imp 4844 4846
imp 4847 89
imp 4848 3556
imp 4809 4849
imp 4769 4850
all 4851
all 4852
all 4853
imp 207 4854
imp 4086 4855
= 59 3871
imp 4857 89
all 4858
imp 4859 89
= 1 3775
imp 2244 4861
imp 4860 4862
all 4863
imp 4864 89
imp 4743 4865
imp 4866 89
+ 3871 1
= 4868 51
imp 4869 89
all 4870
imp 4871 89
imp 4872 2257
v n23
* 5 4874
s 4875
+ 4876 1
= 4877 293
imp 4878 89
all 4879
imp 4880 89
+ 298 4875
= 142 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4881 4887
imp 4888 89
imp 287 4889
imp 346 4890
all 4891
all 4892
imp 4893 2581
imp 4894 89
imp 4895 89
imp 267 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 3483
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
= 252 3871
imp 4910 89
all 4911
imp 4912 89
* 3871 1
= 4914 5
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 3451 4919
imp 4913 4920
imp 4921 89
imp 4909 4922
imp 4923 89
imp 4924 89
imp 3481 4925
imp 4926 89
imp 4927 89
imp 4873 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4867 4933
imp 4867 89
imp 4935 2171
imp 4936 89
imp 4934 4937
imp 4938 89
imp 4872 2171
imp 384 4890
all 4941
all 4942
imp 4943 407
imp 4944 89
imp 4945 89
imp 267 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 3505
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 3300 4919
imp 4913 4960
imp 4961 89
imp 4959 4962
imp 4963 89
imp 4964 89
imp 3503 4965
imp 4966 89
imp 4967 89
imp 4940 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4867 4973
imp 4935 1476
imp 4975 89
imp 4974 4976
imp 4977 89
imp 4872 1476
imp 1387 4890
all 4980
all 4981
imp 4982 1406
imp 4983 89
imp 4984 89
imp 267 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 2794
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 2759 4919
imp 4913 4999
imp 5000 89
imp 4998 5001
imp 5002 89
imp 5003 89
imp 2778 5004
imp 5005 89
imp 5006 89
imp 4979 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 4867 5012
imp 4935 206
imp 5014 89
imp 5013 5015
imp 5016 89
imp 5017 3556
imp 4978 5018
imp 4939 5019
all 5020
all 5021
all 5022
imp 207 5023
imp 3480 5024
all 5025
spec 3605 1050 3646
spec 5026 352 5027
spec 4856 342 5028
= 0 352
= 471 313
imp 5031 89
all 5032
imp 5033 89
spec 3655 352 3656
+ 1491 1
= 5036 268
imp 5037 89
all 5038
imp 5039 89
imp 5040 4048
= 3982 1050
imp 5042 89
all 5043
imp 5044 89
+ 1134 127
= 5046 1163
= 184 4154
imp 5048 89
all 5049
imp 5050 89
imp 5051 307
all 5052
all 5053
s 3775
* 5055 5
s 5056
= 312 5057
imp 5058 89
all 5059
imp 5060 89
* 1 5057
+ 5062 249
= 17 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5061 5068
imp 5069 89
imp 5070 89
imp 5054 5071
imp 5072 89
imp 5073 89
imp 267 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
= 184 3871
imp 5083 89
all 5084
imp 5085 89
imp 5086 307
all 5087
all 5088
s 4506
* 5090 5
s 5091
= 351 5092
imp 5093 89
all 5094
imp 5095 89
* 1 5092
+ 5097 142
= 17 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5096 5103
imp 5104 89
imp 5105 89
imp 5089 5106
imp 5107 89
imp 5108 89
imp 267 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
* 59 1050
= 5118 17
imp 5119 89
imp 418 5120
imp 5121 89
imp 5122 89
imp 5117 5123
imp 5124 89
imp 5125 89
imp 5082 5126
imp 5127 89
imp 5128 89
imp 5047 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5045 5143
imp 5144 89
imp 5041 5145
imp 5146 89
+ 1050 1
= 5148 1171
imp 5149 89
all 5150
imp 5151 89
+ 1172 1
= 5153 1050
imp 5154 89
all 5155
imp 5156 89
imp 5157 206
+ 1163 127
= 5159 1126
= 184 4348
imp 5161 89
all 5162
imp 5163 89
imp 5164 307
all 5165
all 5166
s 3871
* 5168 5
s 5169
= 312 5170
imp 5171 89
all 5172
imp 5173 89
* 1 5170
+ 5175 249
= 17 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5174 5181
imp 5182 89
imp 5183 89
imp 5167 5184
imp 5185 89
imp 5186 89
imp 267 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
= 351 5057
imp 5196 89
all 5197
imp 5198 89
+ 5062 142
= 17 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5207 89
imp 5054 5208
imp 5209 89
imp 5210 89
imp 267 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 1633
imp 5220 89
imp 5221 89
imp 5195 5222
imp 5223 89
imp 5224 89
imp 5160 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5152 5239
imp 5240 89
imp 5158 5241
imp 5242 89
imp 5243 484
imp 5152 5244
= 25 1134
imp 5246 89
all 5247
imp 5248 89
+ 1135 1
= 5250 17
imp 5251 89
all 5252
imp 5253 89
imp 5254 206
= 1048 4506
= 184 4526
imp 5257 89
all 5258
imp 5259 89
imp 5260 307
all 5261
all 5262
s 4154
* 5264 5
s 5265
= 312 5266
imp 5267 89
all 5268
imp 5269 89
* 1 5266
+ 5271 249
= 17 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5270 5277
imp 5278 89
imp 5279 89
imp 5263 5280
imp 5281 89
imp 5282 89
imp 267 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 1750
imp 5292 89
imp 5293 89
imp 5256 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5249 5308
imp 5309 89
imp 5255 5310
imp 5311 89
imp 5312 484
imp 5249 5313
all 5314
spec 3610 268 3646
spec 5315 342 5316
spec 5245 352 5317
mp 5045 5318 3646
mp 5147 5319 3646
mp 5034 5035 5320
= 1 313
refl 352
law 5323
subst 5322 352 0 3646 5324
mp 5030 5321 5325
intro 5326
mp 4685 5029 5327
mp 4261 5328 3646
spec 4684 1 5329
spec 4505 390 5330
spec 4328 249 5331
imp 1476 2171
= 64 17
imp 5334 89
imp 4184 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 3480 4203
imp 4196 5341
imp 5342 89
imp 5340 5343
imp 5344 89
imp 5345 89
imp 5333 5346
imp 5347 89
imp 5348 89
imp 4151 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 4145 5354
imp 5355 4221
imp 5356 89
* 268 17
* 352 342
= 3868 1
* 350 17
* 311 127
= 5362 1
* 352 388
* 313 350
* 313 1
= 5365 5366
= 1 268
refl 342
law 5369
subst 5368 342 388 3646 5370
refl 5364
law 5372
subst 5367 388 342 5371 5373
imp 1663 4048
imp 1629 5123
imp 5376 89
imp 5377 89
imp 1700 5378
imp 5379 89
imp 5380 89
imp 1665 5381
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
imp 5392 89
all 5393
imp 5394 89
imp 800 5395
imp 5396 89
imp 5375 5397
imp 5398 89
imp 1475 2171
* 59 390
= 5401 17
imp 5402 89
imp 418 5403
imp 5404 89
imp 5405 89
imp 1553 5406
imp 5407 89
imp 5408 89
imp 1518 5409
imp 5410 89
imp 5411 89
imp 1483 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 1481 5426
imp 5427 89
imp 5400 5428
imp 5429 89
+ 391 1
= 5431 249
imp 5432 89
all 5433
imp 5434 89
imp 5435 2257
+ 313 127
= 5437 342
= 312 1174
imp 5439 89
all 5440
imp 5441 89
+ 1179 249
= 17 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5442 5448
imp 5449 89
imp 5450 89
imp 1170 5451
imp 5452 89
imp 5453 89
imp 267 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
= 351 1493
imp 5463 89
all 5464
imp 5465 89
+ 1498 142
= 17 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5466 5472
imp 5473 89
imp 5474 89
imp 1490 5475
imp 5476 89
imp 5477 89
imp 267 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
* 59 352
= 5487 17
imp 5488 89
imp 418 5489
imp 5490 89
imp 5491 89
imp 5486 5492
imp 5493 89
imp 5494 89
imp 5462 5495
imp 5496 89
imp 5497 89
imp 5438 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 3661 5512
imp 5513 89
imp 5436 5514
imp 5515 89
s 391
+ 5517 1
= 5518 311
imp 5519 89
all 5520
imp 5521 89
imp 5522 206
= 312 391
imp 5524 89
all 5525
imp 5526 89
+ 314 127
= 5528 1058
s 1163
= 184 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 307
all 5535
all 5536
s 1172
* 5538 5
s 5539
= 312 5540
imp 5541 89
all 5542
imp 5543 89
* 1 5540
+ 5545 249
= 17 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 5544 5551
imp 5552 89
imp 5553 89
imp 5537 5554
imp 5555 89
imp 5556 89
imp 267 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
= 351 1675
imp 5566 89
all 5567
imp 5568 89
+ 1680 142
= 17 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5569 5575
imp 5576 89
imp 5577 89
imp 1672 5578
imp 5579 89
imp 5580 89
imp 267 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 1633
imp 5590 89
imp 5591 89
imp 5565 5592
imp 5593 89
imp 5594 89
imp 5529 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5527 5609
imp 5610 89
imp 5523 5611
imp 5612 89
* 1 350
= 5362 5614
imp 5613 5615
imp 5516 5616
imp 1116 1476
imp 1199 1559
imp 5619 89
imp 5620 89
imp 1162 5621
imp 5622 89
imp 5623 89
imp 1125 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 1123 5638
imp 5639 89
imp 5618 5640
imp 5641 89
s 353
+ 5643 1
= 5644 391
imp 5645 89
all 5646
imp 5647 89
imp 5648 206
= 5431 353
imp 5650 89
all 5651
imp 5652 89
+ 1058 127
= 5654 1526
s 1126
= 184 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 307
all 5661
all 5662
s 1135
* 5664 5
s 5665
= 312 5666
imp 5667 89
all 5668
imp 5669 89
* 1 5666
+ 5671 249
= 17 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5670 5677
imp 5678 89
imp 5679 89
imp 5663 5680
imp 5681 89
imp 5682 89
imp 267 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
= 351 5540
imp 5692 89
all 5693
imp 5694 89
+ 5545 142
= 17 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5695 5701
imp 5702 89
imp 5703 89
imp 5537 5704
imp 5705 89
imp 5706 89
imp 267 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 1633
imp 5716 89
imp 5717 89
imp 5691 5718
imp 5719 89
imp 5720 89
imp 5655 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5653 5735
imp 5736 89
imp 5649 5737
imp 5738 89
* 1 311
= 392 5740
imp 5739 5741
imp 5642 5742
all 5743
+ 314 1
= 5745 127
imp 5746 89
all 5747
imp 5748 89
imp 5749 1476
= 128 313
imp 5751 89
all 5752
imp 5753 89
= 1786 1050
= 184 4506
imp 5756 89
all 5757
imp 5758 89
imp 5759 307
all 5760
all 5761
* 5530 5
s 5763
= 312 5764
imp 5765 89
all 5766
imp 5767 89
* 1 5764
+ 5769 249
= 17 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5768 5775
imp 5776 89
imp 5777 89
imp 5762 5778
imp 5779 89
imp 5780 89
imp 267 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 1838
imp 5790 89
imp 5791 89
imp 5755 5792
imp 5793 89
imp 5794 89
all 5795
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
imp 5754 5806
imp 5807 89
imp 5750 5808
imp 5809 89
s 314
+ 5811 1
= 5812 388
imp 5813 89
all 5814
imp 5815 89
imp 5816 206
= 389 314
imp 5818 89
all 5819
imp 5820 89
= 1927 1491
= 184 5090
imp 5823 89
all 5824
imp 5825 89
imp 5826 307
all 5827
all 5828
s 5530
* 5830 5
s 5831
= 312 5832
imp 5833 89
all 5834
imp 5835 89
* 1 5832
+ 5837 249
= 17 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5836 5843
imp 5844 89
imp 5845 89
imp 5829 5846
imp 5847 89
imp 5848 89
imp 267 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 1966
imp 5858 89
imp 5859 89
imp 5822 5860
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
imp 5821 5874
imp 5875 89
imp 5817 5876
imp 5877 89
= 354 3635
imp 5878 5879
imp 5810 5880
all 5881
all 5882
spec 3641 142 3646
spec 5883 127 5884
spec 5744 17 5885
spec 5617 352 5886
mp 5430 5887 3646
= 7 311
imp 5889 89
all 5890
imp 5891 89
imp 5892 4050
= 312 5
imp 5894 89
all 5895
imp 5896 89
= 5528 142
* 59 1171
= 5899 17
imp 5900 89
imp 418 5901
imp 5902 89
imp 5903 89
imp 5589 5904
imp 5905 89
imp 5906 89
imp 1273 5907
imp 5908 89
imp 5909 89
imp 5898 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5897 5924
imp 5925 89
imp 5893 5926
imp 5927 89
= 5153 5
imp 5929 89
all 5930
imp 5931 89
imp 5932 4050
= 8 1171
imp 5934 89
all 5935
imp 5936 89
= 248 1126
imp 380 5904
imp 5939 89
imp 5940 89
imp 5195 5941
imp 5942 89
imp 5943 89
imp 5938 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5937 5958
imp 5959 89
imp 5933 5960
imp 5961 89
subst 5962 342 388 3646 3646
subst 5928 268 350 3646 5963
mp 5399 5888 5964
subst 5363 5364 5359 5374 5965
= 3868 2389
refl 5358
law 5968
subst 5967 268 350 3646 5969
subst 5360 5361 5359 5966 5970
subst 5357 5358 5359 5971 3646
mp 4134 5332 5972
mp 4105 5973 3646
mp 4047 5974 3646
= 1 5
imp 3866 2171
imp 384 3887
all 5978
all 5979
imp 5980 407
imp 5981 89
imp 5982 89
imp 267 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 2290
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 2300 3920
imp 3913 5997
imp 5998 89
imp 5996 5999
imp 6000 89
imp 6001 89
imp 2619 6002
imp 6003 89
imp 6004 89
imp 5977 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 3861 6010
imp 3936 1476
imp 6012 89
imp 6011 6013
imp 6014 89
imp 3866 4225
imp 4282 4225
imp 1130 3887
all 6018
all 6019
= 389 1137
imp 6021 89
all 6022
imp 6023 89
+ 1142 127
= 17 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6024 6030
imp 6031 89
imp 6032 89
imp 6020 6033
imp 6034 89
imp 6035 89
imp 267 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 4299
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 4305 3920
imp 3913 6050
imp 6051 89
imp 6049 6052
imp 6053 89
imp 6054 89
imp 6017 6055
imp 6056 89
imp 6057 89
imp 6016 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 3861 6063
imp 3936 4050
imp 6065 89
imp 6064 6066
imp 6067 89
imp 3943 2171
imp 4184 3947
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 3953 4203
imp 4196 6075
imp 6076 89
imp 6074 6077
imp 6078 89
imp 6079 89
imp 6069 6080
imp 6081 89
imp 6082 89
imp 4151 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 4145 6088
imp 6089 4221
imp 6090 89
imp 4150 3992
imp 4459 3992
imp 5759 4170
all 6094
all 6095
= 389 5764
imp 6097 89
all 6098
imp 6099 89
+ 5769 127
= 17 6101
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 6100 6106
imp 6107 89
imp 6108 89
imp 6096 6109
imp 6110 89
imp 6111 89
imp 267 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 4476
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 4482 4203
imp 4196 6126
imp 6127 89
imp 6125 6128
imp 6129 89
imp 6130 89
imp 6093 6131
imp 6132 89
imp 6133 89
imp 6092 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 4145 6139
imp 4219 4225
imp 6141 89
imp 6140 6142
imp 6143 89
imp 4297 2794
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 2759 4203
imp 4196 6150
imp 6151 89
imp 6149 6152
imp 6153 89
imp 6154 89
imp 2778 6155
imp 6156 89
imp 6157 89
imp 4281 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 4145 6163
imp 6164 4322
imp 6165 89
= 5 3977
imp 6166 6167
imp 6144 6168
imp 6091 6169
= 3945 0
imp 6171 2257
* 1163 390
= 64 6173
imp 6174 89
imp 4378 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6171 89
imp 6181 4397
imp 4390 6182
imp 6183 89
imp 6180 6184
imp 6185 89
imp 6186 89
imp 6172 6187
imp 6188 89
imp 6189 89
imp 4345 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 4339 6195
imp 6196 4415
imp 6197 89
imp 4637 2171
imp 4433 4654
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 4660 4397
imp 4390 6205
imp 6206 89
imp 6204 6207
imp 6208 89
imp 6209 89
imp 6199 6210
imp 6211 89
imp 6212 89
imp 4418 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 4339 6218
imp 6219 4455
imp 6220 89
imp 3299 1476
imp 4474 3505
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 3300 4397
imp 4390 6228
imp 6229 89
imp 6227 6230
imp 6231 89
imp 6232 89
imp 6222 6233
imp 6234 89
imp 6235 89
imp 4458 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 4339 6241
imp 6242 4499
imp 6243 89
imp 6244 3556
imp 6221 6245
imp 6198 6246
all 6247
= 6173 0
imp 6249 2257
* 1126 352
= 64 6251
imp 6252 89
imp 4556 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6249 89
imp 6259 4575
imp 4568 6260
imp 6261 89
imp 6258 6262
imp 6263 89
imp 6264 89
imp 6250 6265
imp 6266 89
imp 6267 89
imp 4523 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 4517 6273
imp 6274 4593
imp 6275 89
= 1163 0
imp 6277 2171
= 64 1126
imp 6279 89
imp 4611 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6277 89
imp 6286 4575
imp 4568 6287
imp 6288 89
imp 6285 6289
imp 6290 89
imp 6291 89
imp 6278 6292
imp 6293 89
imp 6294 89
imp 4596 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 4517 6300
imp 6301 4633
imp 6302 89
imp 3990 1476
= 64 352
imp 6305 89
imp 4652 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 3990 89
imp 6312 4575
imp 4568 6313
imp 6314 89
imp 6311 6315
imp 6316 89
imp 6317 89
imp 6304 6318
imp 6319 89
imp 6320 89
imp 4636 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 4517 6326
imp 6327 4677
imp 6328 89
imp 6329 3556
imp 6303 6330
imp 6276 6331
all 6332
all 6333
* 1126 142
= 6335 0
imp 6336 2257
* 4506 249
= 64 6338
imp 6339 89
imp 4734 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6336 89
imp 6346 4749
imp 4743 6347
imp 6348 89
imp 6345 6349
imp 6350 89
imp 6351 89
imp 6337 6352
imp 6353 89
imp 6354 89
imp 4702 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 4696 6360
imp 6361 4767
imp 6362 89
= 1126 0
imp 6364 2171
= 64 4506
imp 6366 89
imp 4785 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6364 89
imp 6373 4749
imp 4743 6374
imp 6375 89
imp 6372 6376
imp 6377 89
imp 6378 89
imp 6365 6379
imp 6380 89
imp 6381 89
imp 4770 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 4696 6387
imp 6388 4807
imp 6389 89
imp 6390 4849
imp 6363 6391
all 6392
all 6393
all 6394
imp 207 6395
imp 4305 6396
spec 5026 268 5027
spec 6397 17 6398
= 0 268
= 471 1050
imp 6401 89
all 6402
imp 6403 89
spec 3655 268 3656
= 471 268
imp 6406 89
all 6407
imp 6408 89
= 5148 5
imp 6410 89
all 6411
imp 6412 89
imp 6413 484
imp 6404 6414
spec 3674 342 3675
spec 6415 268 6416
= 0 342
imp 6418 89
= 2 268
imp 6420 89
all 6421
imp 6422 89
spec 3685 342 3686
spec 112 342 3646
mp 6423 6424 6425
subst 206 0 342 3646 3691
mp 4225 3646 6427
intro 6428
mp 6419 6426 6429
mp 6409 6417 6430
mp 5045 6431 3646
mp 6404 6405 6432
refl 268
law 6434
subst 3762 268 0 3646 6435
mp 6400 6433 6436
intro 6437
mp 4028 6399 6438
= 0 17
spec 3655 17 3656
imp 5435 206
imp 5486 1633
imp 6443 89
imp 6444 89
imp 5462 6445
imp 6446 89
imp 6447 89
imp 5438 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 3661 6462
imp 6463 89
imp 6442 6464
imp 6465 89
imp 6466 484
imp 3661 6467
= 25 352
imp 6469 89
all 6470
imp 6471 89
= 1112 17
imp 6473 89
all 6474
imp 6475 89
imp 6476 206
= 1048 268
imp 1162 1750
imp 6479 89
imp 6480 89
imp 6478 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6472 6495
imp 6496 89
imp 6477 6497
imp 6498 89
imp 6499 484
imp 6472 6500
all 6501
spec 3610 142 3646
spec 6502 127 6503
spec 6468 17 6504
= 312 6
imp 6506 89
all 6507
imp 6508 89
= 2613 5
imp 6510 89
all 6511
imp 6512 89
imp 6509 6513
spec 507 127 3646
spec 6514 142 6515
subst 5937 342 388 3646 3646
subst 5897 268 350 3646 6517
mp 800 6516 6518
mp 1481 6505 6519
mp 5430 6520 3646
mp 731 6441 6521
refl 17
law 6523
subst 2864 17 0 3646 6524
mp 6440 6522 6525
intro 6526
mp 2214 6439 6527
spec 6334 1 6528
spec 6248 313 6529
spec 6170 5 6530
mp 3940 6531 3646
mp 6068 6532 3646
mp 6015 6533 3646
refl 1
law 6535
subst 5976 1 3987 6534 6536
subst 3989 1 3846 5975 6537
+ 342 0
+ 6539 1
= 6540 3988
imp 6541 89
all 6542
imp 6543 89
= 3977 6539
imp 6545 89
all 6546
imp 6547 89
+ 268 0
= 3982 6549
imp 6550 89
all 6551
imp 6552 89
+ 6549 1
= 6554 5
imp 6555 89
all 6556
imp 6557 89
imp 6558 3986
imp 6553 6559
= 5148 17
imp 6561 89
all 6562
imp 6563 89
imp 123 6413
imp 6564 6565
all 6566
+ 313 0
spec 140 313 3646
spec 6567 6568 6569
spec 6560 3987 6570
= 313 6568
= 342 1
imp 6573 3986
spec 125 313 3646
spec 6574 6568 6575
= 1 6539
add0 313
law 6578
refl 6568
law 6580
subst 6577 6568 313 6579 6581
mp 6572 6576 6582
mp 6548 6571 6583
+ 3988 1
= 6585 3988
imp 6586 89
all 6587
imp 6588 89
+ 268 127
= 6554 6590
imp 6591 89
all 6592
imp 6593 89
+ 6590 1
= 6595 5
imp 6596 89
all 6597
imp 6598 89
imp 6599 6558
imp 6594 6600
+ 1050 0
+ 6602 1
= 6603 17
imp 6604 89
all 6605
imp 6606 89
= 6603 5
imp 6608 89
all 6609
imp 6610 89
imp 123 6611
imp 6607 6612
all 6613
spec 140 6568 3646
spec 6614 3987 6615
spec 6601 3987 6616
= 2 17
imp 6618 89
all 6619
imp 6620 89
= 3977 342
imp 6622 89
all 6623
imp 6624 89
= 3982 268
imp 6626 89
all 6627
imp 6628 89
+ 268 5
= 6554 6630
imp 6631 89
all 6632
imp 6633 89
imp 112 6634
imp 6629 6635
= 5148 1050
imp 6637 89
all 6638
imp 6639 89
+ 1050 17
+ 6641 1
+ 1050 5
= 6642 6643
imp 6644 89
all 6645
imp 6646 89
imp 123 6647
imp 6640 6648
all 6649
= 3769 127
imp 6651 89
all 6652
imp 6653 89
+ 1171 17
+ 6655 1
= 6656 150
imp 6657 89
all 6658
imp 6659 89
imp 123 6660
imp 6654 6661
all 6662
all 6663
spec 159 313 3646
spec 6664 313 6665
spec 6650 0 6666
spec 6636 5 6667
spec 107 313 3646
mp 6625 6668 6669
spec 112 5 3646
mp 6621 6670 6671
mp 6544 6617 6672
= 3987 3987
imp 3989 6599
spec 125 3987 3646
spec 6675 3987 6676
refl 3987
law 6678
mp 6674 6677 6679
mp 6589 6673 6680
mp 6544 6584 6681
subst 3986 3987 3846 6538 6682
mp 3981 3646 6683
intro 6684
gen 6685
mp 3942 3976 6686
intro 6687
dne 6688
mp 3850 3646 6689
intro 6690
gen 6691
mp 3842 3844 6692
intro 6693
dne 6694
mp 3753 3646 6695
intro 6696
gen 6697
mp 2054 3749 6698
intro 6699
dne 6700
mp 3713 3646 6701
intro 6702
gen 6703
mp 3645 3709 6704
intro 6705
dne 6706
mp 3708 3646 6707
intro 6708
gen 6709
mp 3645 3704 6710
intro 6711
dne 6712
intro 6713
intro 6714
intro 6715
intro 6716
gen 6717
gen 6718
gen 6719
gen 6720
intro 6721
intro 6722
gen 6723
gen 6724
gen 6725
intro 6726
imp 1780 89
imp 5897 89
= 8 249
imp 6730 89
all 6731
imp 6732 89
imp 6729 6733
spec 1331 127 3646
spec 6734 17 6735
mp 6728 6736 3646
* 5 388
= 5361 6738
= 389 316
imp 6740 89
all 6741
imp 6742 89
+ 321 127
= 17 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6743 6749
imp 6750 89
imp 6751 89
imp 310 6752
imp 6753 89
imp 6754 89
imp 267 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
spec 1046 142 3646
* 17 350
= 5362 6767
* 391 142
* 127 311
= 6769 6770
imp 418 89
all 6772
spec 1046 17 3646
* 353 249
* 142 391
= 6775 6776
= 69 208
imp 6778 89
all 6779
spec 213 59 3646
= 0 59
spec 3655 59 3656
= 471 163
imp 6784 89
all 6785
imp 6786 89
imp 484 6787
imp 731 6788
spec 491 5 3646
spec 6789 1 6790
imp 1525 4009
imp 6792 89
imp 6793 89
imp 267 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 484
spec 1741 390 3646
spec 6803 5 6804
mp 1835 6805 3646
mp 480 6791 6806
imp 349 2581
imp 6808 89
imp 6809 89
imp 267 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 484
spec 1741 127 3646
spec 6819 1 6820
mp 418 6821 3646
mp 484 6807 6822
mp 488 6783 6823
= 1 69
refl 59
law 6826
subst 6825 59 0 3646 6827
mp 6782 6824 6828
intro 6829
mp 100 6781 6830
* 314 390
* 249 353
= 6832 6833
* 6832 208
* 6833 208
= 6835 6836
* 1058 352
* 6838 208
* 390 314
* 6840 208
= 6839 6841
= 6838 6840
imp 6842 6843
* 1526 313
* 6845 208
= 6846 236
= 6845 5
imp 6847 6848
all 6849
spec 244 6832 3646
spec 6850 6833 6851
spec 6844 1 6852
* 6838 1
* 6840 1
= 6854 6855
* 6838 587
= 6857 1
* 69 390
* 314 6859
* 6833 69
* 587 352
* 1058 6862
= 6863 1
* 314 127
* 1058 142
= 6866 1
* 353 17
* 6868 5
* 6869 249
* 6865 17
* 6871 390
= 6872 1
* 5 3193
* 249 352
* 17 6875
* 5 6876
+ 6874 6877
* 6840 587
= 1 6879
= 6879 1
+ 249 6875
* 5 17
* 6882 6883
* 390 313
+ 390 6885
* 6886 3203
= 6887 1
* 249 6883
* 6875 6883
+ 6889 6890
* 390 3203
* 6885 3203
+ 6892 6893
= 6894 1
+ 6874 6890
* 127 390
* 17 6897
+ 6898 6893
+ 6898 1
= 6899 6900
= 6893 1
* 17 352
* 5 6903
* 249 6904
* 127 313
* 17 6906
* 390 6907
= 6908 1
* 249 6903
* 5 6910
* 390 6906
* 17 6912
= 6913 70
= 6912 1
* 3193 352
* 6897 1
* 127 2760
= 6917 6918
* 2981 1
* 142 59
= 6920 6921
all 6922
spec 86 17 3646
spec 6923 249 6924
spec 6919 352 6925
* 249 17
* 6927 352
* 390 127
* 6929 313
* 1 313
= 6930 6931
* 1 390
= 2760 6933
spec 66 249 3646
spec 6934 17 6935
refl 6928
law 6937
subst 6932 6927 3193 6936 6938
= 1 6930
* 6929 1
* 390 493
= 6941 6942
* 352 5
* 6944 1
* 352 59
= 6945 6946
all 6947
spec 86 249 3646
spec 6948 17 6949
spec 6943 352 6950
subst 6940 6928 6910 6951 6938
subst 6915 6928 6916 6939 6952
subst 6915 6916 6876 6926 6953
refl 6911
law 6955
subst 6914 6910 6876 6954 6956
* 2058 6903
* 17 390
* 6959 1
* 17 2760
= 6960 6961
* 163 1
* 127 59
= 6963 6964
all 6965
spec 86 5 3646
spec 6966 249 6967
spec 6962 6903 6968
* 2949 6903
* 390 17
* 6971 6906
* 1 6906
= 6972 6973
spec 6934 5 6935
refl 6970
law 6976
subst 6974 2949 2058 6975 6977
= 1 6972
* 6971 1
* 390 70
= 6980 6981
spec 6948 5 6949
spec 6982 6903 6983
subst 6979 6970 6905 6984 6977
subst 6909 6970 6958 6978 6985
subst 6909 6958 6911 6969 6986
subst 6909 6911 6877 6957 6987
* 352 6883
* 249 6989
* 313 3203
* 390 6991
= 6992 2760
= 6991 1
* 352 17
* 5 6995
* 313 127
* 17 6997
= 6998 70
= 5366 6931
spec 66 352 3646
spec 7000 17 7001
refl 6996
law 7003
subst 6999 6995 6903 7002 7004
* 2102 17
* 17 313
* 7007 1
* 17 5366
= 7008 7009
spec 6966 352 6967
spec 7010 17 7011
* 6944 17
* 313 17
* 7014 127
= 7015 2389
spec 7000 5 7001
refl 7013
law 7018
subst 7016 6944 2102 7017 7019
= 1 7015
* 7014 1
* 313 70
= 7022 7023
* 3974 1
* 342 59
= 7025 7026
all 7027
spec 86 352 3646
spec 7028 5 7029
spec 7024 17 7030
subst 7021 7013 6989 7031 7019
subst 6994 7013 7006 7020 7032
subst 6994 7006 6996 7012 7033
subst 6994 6996 6904 7005 7034
refl 6990
law 7036
subst 6993 6989 6904 7035 7037
* 6885 1
* 390 5366
= 7039 7040
spec 6948 352 6949
spec 7041 6883 7042
subst 6902 6990 6905 7038 7043
subst 6902 6905 6877 6988 7044
refl 6896
law 7046
subst 6901 6890 6877 7045 7047
+ 1 6893
= 6894 7049
= 6892 1
* 5 6927
* 17 6929
= 7053 70
refl 7052
law 7055
subst 7054 6927 3193 6936 7056
* 2058 17
spec 6962 17 6968
* 2949 17
* 6971 127
= 7061 2389
refl 7060
law 7063
subst 7062 2949 2058 6975 7064
= 1 7061
spec 6982 17 6983
subst 7066 7060 6889 7067 7064
subst 7051 7060 7058 7065 7068
subst 7051 7058 7052 7059 7069
subst 7051 7052 6874 7057 7070
refl 6891
law 7072
subst 7050 6889 6874 7071 7073
subst 6895 6896 6878 7048 7074
* 6886 1
+ 2760 7039
= 7076 7077
+ 352 5
* 7079 1
+ 3345 59
= 7080 7081
all 7082
spec 80 249 3646
spec 7083 6875 7084
spec 7078 6883 7085
subst 6888 6891 6878 7075 7086
* 6882 69
* 6886 587
= 7089 7076
= 493 2389
spec 66 17 3646
spec 7091 5 7092
refl 7088
law 7094
subst 7090 69 6883 7093 7095
* 1 587
= 6879 7097
= 6840 1
+ 51 352
* 249 7100
+ 51 313
* 390 7102
= 7103 1
* 249 51
+ 7105 6875
* 390 51
+ 7107 6885
+ 1 6885
= 7108 7109
spec 53 249 3646
refl 7106
law 7112
subst 7110 7105 249 7111 7113
* 390 471
+ 7107 2760
= 7115 7116
* 352 8
+ 6944 3345
= 7118 7119
all 7120
spec 74 249 3646
spec 7121 51 7122
spec 7117 352 7123
subst 7104 7106 6882 7114 7124
= 6840 2760
= 314 1
+ 352 51
+ 1 313
= 3845 7129
spec 15 352 3646
spec 7130 51 7131
+ 313 51
= 1 7133
= 7133 1
+ 352 0
s 7136
s 6568
= 7138 208
add0 352
law 7140
refl 7137
law 7142
subst 7139 7136 352 7141 7143
addS 352 0
law 7145
subst 7135 7137 353 7144 7146
refl 7128
law 7148
subst 7134 7128 353 7147 7149
subst 7127 7128 7100 7132 7150
refl 6833
law 7152
subst 7126 353 7100 7151 7153
subst 7099 7101 6882 7125 7154
refl 6861
law 7156
subst 7098 6833 6882 7155 7157
subst 6881 7088 6884 7096 7158
subst 6881 6884 6878 7087 7159
subst 6880 6861 6878 7160 7157
+ 6883 6904
* 7162 249
+ 3203 6907
* 7164 390
= 7165 1
* 6883 249
* 6904 249
+ 7167 7168
* 3203 390
* 6907 390
+ 7170 7171
= 7172 1
+ 6874 7168
+ 6898 7171
= 7175 6900
= 7171 1
* 6903 249
* 5 7178
* 6906 390
* 17 7180
= 7181 70
= 7180 1
* 352 249
* 17 7184
* 313 390
* 127 7186
= 7187 493
spec 7000 249 7001
refl 7185
law 7190
subst 7188 7184 6875 7189 7191
* 6906 1
* 127 5366
= 7193 7194
spec 6923 352 6924
spec 7195 249 7196
subst 7183 7185 6876 7192 7197
refl 7179
law 7199
subst 7182 7178 6876 7198 7200
* 6907 1
* 17 7193
= 7202 7203
spec 6966 6903 6967
spec 7204 249 7205
subst 7177 7179 6877 7201 7206
refl 7174
law 7208
subst 7176 7168 6877 7207 7209
+ 1 7171
= 7172 7211
* 3203 1
* 17 493
= 7213 7214
spec 6966 17 6967
spec 7215 249 7216
refl 7169
law 7218
subst 7212 7167 6874 7217 7219
subst 7173 7174 6878 7210 7220
* 7164 1
+ 7213 7202
= 7222 7223
* 127 142
+ 7225 5
* 7226 1
* 7225 1
+ 7228 59
= 7227 7229
all 7230
spec 80 6883 3646
spec 7231 6904 7232
spec 7224 249 7233
subst 7166 7169 6878 7221 7234
= 6872 6933
= 6871 1
+ 17 6903
* 7238 5
+ 127 6906
* 7240 17
= 7241 1
* 6903 5
+ 69 7243
* 6906 17
+ 587 7245
= 7246 1
+ 6883 7243
+ 3203 7245
+ 3203 1
= 7249 7250
= 7245 1
* 17 2102
* 127 7007
= 7254 1
* 6883 352
spec 7215 352 7216
* 69 352
* 587 313
= 7259 6931
refl 7258
law 7261
subst 7260 69 6883 7093 7262
= 1 7259
* 127 70
= 2514 7265
spec 6923 5 6924
spec 7266 352 7267
subst 7264 7258 7253 7268 7262
subst 7255 7258 7256 7263 7269
subst 7255 7256 6904 7257 7270
* 17 6944
* 127 7014
= 7273 493
refl 7272
law 7275
subst 7274 6944 2102 7017 7276
spec 7195 5 7196
subst 7252 7272 7253 7277 7278
subst 7252 7253 6904 7271 7279
refl 7248
law 7281
subst 7251 7243 6904 7280 7282
+ 1 7245
= 7246 7284
refl 7244
law 7286
subst 7285 69 6883 7093 7287
subst 7247 7248 7162 7283 7288
* 7240 1
+ 493 7193
= 7290 7291
+ 142 5
* 7293 1
+ 2215 59
= 7294 7295
all 7296
spec 80 17 3646
spec 7297 6903 7298
spec 7292 5 7299
subst 7242 7244 7162 7289 7300
= 6871 2634
= 6865 1
* 7100 17
* 7102 127
= 7305 1
* 51 17
+ 7307 6995
* 51 127
+ 7309 6997
= 7310 1
+ 17 6995
+ 127 6997
= 7313 128
refl 7312
law 7315
subst 7314 6995 6903 7002 7316
+ 1 6997
= 7310 7318
spec 56 17 3646
refl 7308
law 7321
subst 7319 7307 17 7320 7322
subst 7311 7312 7238 7317 7323
* 7102 1
+ 55 5366
= 7325 7326
+ 51 5
* 7328 1
+ 55 59
= 7329 7330
all 7331
spec 80 51 3646
spec 7332 352 7333
spec 7327 17 7334
subst 7306 7308 7238 7324 7335
= 6865 2389
refl 6868
law 7338
subst 7337 353 7100 7151 7339
subst 7303 7304 7238 7336 7340
refl 6869
law 7342
subst 7302 6868 7238 7341 7343
subst 7237 7239 7162 7301 7344
refl 6870
law 7346
subst 7236 6869 7162 7345 7347
subst 6873 7163 6878 7235 7348
subst 6873 6878 6861 7161 7349
= 1 6872
* 1526 249
s 7352
+ 7353 1
= 7354 1604
imp 7355 89
all 7356
imp 7357 89
+ 1609 7352
= 17 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 7358 7364
imp 7365 89
imp 7366 89
imp 1601 7367
imp 7368 89
imp 7369 89
imp 267 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
* 1491 390
s 7379
+ 7380 1
= 7381 1675
imp 7382 89
all 7383
imp 7384 89
+ 1680 7379
= 17 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7385 7391
imp 7392 89
imp 7393 89
imp 1672 7394
imp 7395 89
imp 7396 89
imp 267 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
+ 353 142
= 7406 314
+ 1936 1
= 7408 314
imp 7409 89
all 7410
imp 7411 89
imp 7412 3299
= 5745 1058
imp 7414 89
all 7415
imp 7416 89
+ 1491 127
= 7418 1172
= 184 5055
imp 7420 89
all 7421
imp 7422 89
imp 7423 307
all 7424
all 7425
s 5656
* 7427 5
s 7428
= 312 7429
imp 7430 89
all 7431
imp 7432 89
* 1 7429
+ 7434 249
= 17 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7433 7440
imp 7441 89
imp 7442 89
imp 7426 7443
imp 7444 89
imp 7445 89
imp 267 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
= 351 5832
imp 7455 89
all 7456
imp 7457 89
+ 5837 142
= 17 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7458 7464
imp 7465 89
imp 7466 89
imp 5829 7467
imp 7468 89
imp 7469 89
imp 267 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
* 59 342
= 7479 17
imp 7480 89
imp 418 7481
imp 7482 89
imp 7483 89
imp 7478 7484
imp 7485 89
imp 7486 89
imp 7454 7487
imp 7488 89
imp 7489 89
imp 7419 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7417 7504
imp 7505 89
imp 7413 7506
imp 7507 89
+ 1602 1
= 7509 1058
imp 7510 89
all 7511
imp 7512 89
imp 7513 3990
+ 1058 1
= 7515 1526
imp 7516 89
all 7517
imp 7518 89
+ 1172 127
= 7520 1135
= 184 5168
imp 7522 89
all 7523
imp 7524 89
imp 7525 307
all 7526
all 7527
s 5090
* 7529 5
s 7530
= 312 7531
imp 7532 89
all 7533
imp 7534 89
* 1 7531
+ 7536 249
= 17 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7535 7542
imp 7543 89
imp 7544 89
imp 7528 7545
imp 7546 89
imp 7547 89
imp 267 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
= 351 7429
imp 7557 89
all 7558
imp 7559 89
+ 7434 142
= 17 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7560 7566
imp 7567 89
imp 7568 89
imp 7426 7569
imp 7570 89
imp 7571 89
imp 267 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
* 59 268
= 7581 17
imp 7582 89
imp 418 7583
imp 7584 89
imp 7585 89
imp 7580 7586
imp 7587 89
imp 7588 89
imp 7556 7589
imp 7590 89
imp 7591 89
imp 7521 7592
imp 7593 89
imp 7594 89
all 7595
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
imp 7519 7606
imp 7607 89
imp 7514 7608
imp 7609 89
+ 314 249
= 7611 1058
* 1172 352
s 7613
+ 7614 1
= 7615 5540
imp 7616 89
all 7617
imp 7618 89
+ 5545 7613
= 17 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 7619 7625
imp 7626 89
imp 7627 89
imp 5537 7628
imp 7629 89
imp 7630 89
imp 267 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
* 6865 1
* 7640 390
= 7641 6866
imp 6763 7642
imp 7405 7643
imp 7639 7644
imp 7612 7645
imp 7610 7646
+ 1673 1
= 7648 1526
imp 7649 89
all 7650
imp 7651 89
imp 7652 4048
+ 1526 1
= 7654 1491
imp 7655 89
all 7656
imp 7657 89
+ 1135 127
= 7659 5530
= 184 5264
imp 7661 89
all 7662
imp 7663 89
imp 7664 307
all 7665
all 7666
s 5055
* 7668 5
s 7669
= 312 7670
imp 7671 89
all 7672
imp 7673 89
* 1 7670
+ 7675 249
= 17 7676
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 7674 7681
imp 7682 89
imp 7683 89
imp 7667 7684
imp 7685 89
imp 7686 89
imp 267 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
= 351 7531
imp 7696 89
all 7697
imp 7698 89
+ 7536 142
= 17 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7699 7705
imp 7706 89
imp 7707 89
imp 7528 7708
imp 7709 89
imp 7710 89
imp 267 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 5123
imp 7720 89
imp 7721 89
imp 7695 7722
imp 7723 89
imp 7724 89
imp 7660 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7658 7739
imp 7740 89
imp 7653 7741
imp 7742 89
+ 1058 390
= 7744 1526
* 1135 313
s 7746
+ 7747 1
= 7748 5666
imp 7749 89
all 7750
imp 7751 89
+ 5671 7746
= 17 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 7752 7758
imp 7759 89
imp 7760 89
imp 5663 7761
imp 7762 89
imp 7763 89
imp 267 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
= 389 1060
imp 7773 89
all 7774
imp 7775 89
+ 1065 127
= 17 7777
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 7776 7782
imp 7783 89
imp 7784 89
imp 1057 7785
imp 7786 89
imp 7787 89
imp 267 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
= 5487 7352
imp 7796 7797
imp 5715 7798
imp 7772 7799
imp 7745 7800
imp 7743 7801
all 7802
+ 5538 1
= 7804 1491
imp 7805 89
all 7806
imp 7807 89
imp 7808 4050
= 5036 1172
imp 7810 89
all 7811
imp 7812 89
+ 5530 127
= 7814 5656
s 4348
= 184 7816
imp 7817 89
all 7818
imp 7819 89
imp 7820 307
all 7821
all 7822
s 5168
* 7824 5
s 7825
= 312 7826
imp 7827 89
all 7828
imp 7829 89
* 1 7826
+ 7831 249
= 17 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 7830 7837
imp 7838 89
imp 7839 89
imp 7823 7840
imp 7841 89
imp 7842 89
imp 267 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
= 351 7670
imp 7852 89
all 7853
imp 7854 89
+ 7675 142
= 17 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7855 7861
imp 7862 89
imp 7863 89
imp 7667 7864
imp 7865 89
imp 7866 89
imp 267 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 5904
imp 7876 89
imp 7877 89
imp 7851 7878
imp 7879 89
imp 7880 89
imp 7815 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7813 7895
imp 7896 89
imp 7809 7897
imp 7898 89
+ 1526 352
= 7900 1491
= 351 5666
imp 7902 89
all 7903
imp 7904 89
+ 5671 142
= 17 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7905 7911
imp 7912 89
imp 7913 89
imp 5663 7914
imp 7915 89
imp 7916 89
imp 267 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 6802 1201
imp 7925 7926
imp 5857 7927
imp 7901 7928
imp 7899 7929
all 7930
all 7931
+ 5664 1
= 7933 1172
imp 7934 89
all 7935
imp 7936 89
imp 7937 4225
= 5153 1135
imp 7939 89
all 7940
imp 7941 89
+ 5656 127
= 7943 5090
s 4526
= 184 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 307
all 7950
all 7951
s 5264
* 7953 5
s 7954
= 312 7955
imp 7956 89
all 7957
imp 7958 89
* 1 7955
+ 7960 249
= 17 7961
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 7959 7966
imp 7967 89
imp 7968 89
imp 7952 7969
imp 7970 89
imp 7971 89
imp 267 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
= 351 7826
imp 7981 89
all 7982
imp 7983 89
+ 7831 142
= 17 7985
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 7984 7990
imp 7991 89
imp 7992 89
imp 7823 7993
imp 7994 89
imp 7995 89
imp 267 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
* 59 1134
= 8005 17
imp 8006 89
imp 418 8007
imp 8008 89
imp 8009 89
imp 8004 8010
imp 8011 89
imp 8012 89
imp 7980 8013
imp 8014 89
imp 8015 89
imp 7944 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 7942 8030
imp 8031 89
imp 7938 8032
imp 8033 89
imp 418 7480
imp 7478 8035
imp 7454 8036
imp 7419 8037
imp 8034 8038
all 8039
all 8040
all 8041
+ 5830 1
= 8043 1135
imp 8044 89
all 8045
imp 8046 89
imp 8047 1117
= 5250 5530
imp 8049 89
all 8050
imp 8051 89
+ 5090 127
= 8053 5055
s 4704
= 184 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 307
all 8060
all 8061
s 7816
* 8063 5
s 8064
= 312 8065
imp 8066 89
all 8067
imp 8068 89
* 1 8065
+ 8070 249
= 17 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 8069 8076
imp 8077 89
imp 8078 89
imp 8062 8079
imp 8080 89
imp 8081 89
imp 267 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
= 351 7955
imp 8091 89
all 8092
imp 8093 89
+ 7960 142
= 17 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8094 8100
imp 8101 89
imp 8102 89
imp 7952 8103
imp 8104 89
imp 8105 89
imp 267 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 1205
imp 8115 89
imp 8116 89
imp 8090 8117
imp 8118 89
imp 8119 89
imp 8054 8120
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
imp 8052 8134
imp 8135 89
imp 8048 8136
imp 8137 89
imp 7580 1458
imp 7556 8139
imp 7521 8140
imp 8138 8141
all 8142
all 8143
all 8144
all 8145
+ 7427 1
= 8147 390
imp 8148 89
all 8149
imp 8150 89
imp 8151 1117
= 1119 5656
imp 8153 89
all 8154
imp 8155 89
= 1124 5168
s 4874
= 184 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 307
all 8163
all 8164
s 7945
* 8166 5
s 8167
= 312 8168
imp 8169 89
all 8170
imp 8171 89
* 1 8168
+ 8173 249
= 17 8174
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
imp 8172 8179
imp 8180 89
imp 8181 89
imp 8165 8182
imp 8183 89
imp 8184 89
imp 267 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 1208
imp 8194 89
imp 8195 89
imp 8157 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8156 8210
imp 8211 89
imp 8152 8212
imp 8213 89
= 1048 5530
imp 7695 1459
imp 8215 8216
imp 8214 8217
all 8218
all 8219
all 8220
all 8221
all 8222
spec 1468 314 3646
spec 8223 353 8224
spec 8146 249 8225
spec 8042 142 8226
spec 7932 6865 8227
spec 7803 6868 8228
spec 7647 5 8229
mp 7508 8230 3646
= 7611 1
+ 352 142
s 8233
+ 313 249
s 8235
= 8236 208
refl 8234
law 8238
subst 8237 8233 313 3646 8239
+ 142 352
+ 51 8241
= 1 8236
= 8236 1
+ 8241 51
+ 249 313
+ 8246 51
= 8247 1
+ 142 7100
+ 249 471
+ 51 2613
= 8250 8251
+ 390 8
+ 5 1119
= 8253 8254
all 8255
spec 34 142 3646
spec 8256 51 8257
spec 8252 352 8258
+ 142 7128
+ 249 7133
= 8261 2613
refl 8260
law 8263
subst 8262 7128 7100 7132 8264
+ 8246 1
+ 249 3845
= 8266 8267
+ 390 5
+ 8269 1
= 8270 8253
all 8271
spec 23 142 3646
spec 8272 352 8273
spec 8268 51 8274
subst 8248 8260 8249 8265 8275
subst 8248 8249 8242 8259 8276
s 8241
= 1 8247
+ 8241 0
s 8280
+ 8246 0
s 8282
= 8283 208
add0 8241
law 8285
refl 8281
law 8287
subst 8284 8280 8241 8286 8288
addS 8241 0
law 8290
subst 8248 8281 8278 8289 8291
refl 8245
law 8293
subst 8279 8245 8278 8292 8294
spec 7130 142 7131
subst 8237 8233 8241 8296 8239
subst 8244 8278 8245 8295 8297
subst 8244 8245 8242 8277 8298
subst 8243 8234 8242 8299 8239
+ 7100 142
+ 7102 249
= 8302 1
+ 51 8233
+ 51 8235
= 8305 471
refl 8304
law 8307
subst 8306 8233 8241 8296 8308
+ 7102 1
+ 51 3845
= 8310 8311
+ 7328 1
+ 51 8
= 8313 8314
all 8315
spec 23 51 3646
spec 8316 352 8317
spec 8312 142 8318
subst 8303 8304 8242 8309 8319
+ 1 249
= 7611 8321
refl 7406
law 8323
subst 8322 353 7100 7151 8324
subst 8232 8301 8242 8320 8325
subst 8232 8242 8234 8300 8326
subst 8232 8234 314 8240 8327
mp 7407 8231 8328
= 5431 1493
imp 8330 89
all 8331
imp 8332 89
+ 1498 390
= 17 8334
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8333 8339
imp 8340 89
imp 8341 89
imp 1490 8342
imp 8343 89
imp 8344 89
imp 267 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 1170 4242
imp 8354 89
imp 8355 89
imp 267 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
* 1172 127
s 8365
+ 8366 1
= 8367 5540
imp 8368 89
all 8369
imp 8370 89
+ 5545 8365
= 17 8372
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 8371 8377
imp 8378 89
imp 8379 89
imp 5537 8380
imp 8381 89
imp 8382 89
imp 267 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8364 8391
spec 1042 313 3646
spec 8392 127 8393
mp 8353 8394 3646
mp 7405 8329 8395
imp 1490 4067
imp 8397 89
imp 8398 89
imp 267 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
* 1491 127
s 8408
+ 8409 1
= 8410 1675
imp 8411 89
all 8412
imp 8413 89
+ 1680 8408
= 17 8415
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 8414 8420
imp 8421 89
imp 8422 89
imp 1672 8423
imp 8424 89
imp 8425 89
imp 267 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8407 8434
spec 1042 352 3646
spec 8435 17 8436
mp 1811 8437 3646
mp 7378 8396 8438
mp 380 8439 3646
subst 7351 6870 6865 8440 7347
subst 6867 6870 6861 7350 8441
* 1058 1
= 6863 8443
= 8233 313
= 7515 313
imp 8446 89
all 8447
imp 8448 89
imp 8449 3990
= 3845 342
imp 8451 89
all 8452
imp 8453 89
+ 1050 127
= 8455 1171
= 184 3775
imp 8457 89
all 8458
imp 8459 89
imp 8460 307
all 8461
all 8462
* 5656 5
s 8464
= 312 8465
imp 8466 89
all 8467
imp 8468 89
* 1 8465
+ 8470 249
= 17 8471
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
imp 8469 8476
imp 8477 89
imp 8478 89
imp 8463 8479
imp 8480 89
imp 8481 89
imp 267 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
= 351 5764
imp 8491 89
all 8492
imp 8493 89
+ 5769 142
= 17 8495
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
imp 8494 8500
imp 8501 89
imp 8502 89
imp 5762 8503
imp 8504 89
imp 8505 89
imp 267 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 7586
imp 8515 89
imp 8516 89
imp 8490 8517
imp 8518 89
imp 8519 89
imp 8456 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8454 8534
imp 8535 89
imp 8450 8536
imp 8537 89
= 7654 342
imp 8539 89
all 8540
imp 8541 89
imp 8542 4048
= 3977 268
imp 8544 89
all 8545
imp 8546 89
+ 1171 127
= 8548 1134
= 312 5092
imp 8550 89
all 8551
imp 8552 89
+ 5097 249
= 17 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8553 8559
imp 8560 89
imp 8561 89
imp 5089 8562
imp 8563 89
imp 8564 89
imp 267 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
= 351 8465
imp 8574 89
all 8575
imp 8576 89
+ 8470 142
= 17 8578
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8577 8583
imp 8584 89
imp 8585 89
imp 8463 8586
imp 8587 89
imp 8588 89
imp 267 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 5123
imp 8598 89
imp 8599 89
imp 8573 8600
imp 8601 89
imp 8602 89
imp 8549 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8547 8617
imp 8618 89
imp 8543 8619
imp 8620 89
= 8235 342
= 1112 1174
imp 8623 89
all 8624
imp 8625 89
+ 1179 352
= 17 8627
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 8626 8632
imp 8633 89
imp 8634 89
imp 1170 8635
imp 8636 89
imp 8637 89
imp 267 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
* 493 352
= 8647 142
imp 6763 8648
imp 8353 8649
imp 8646 8650
imp 8622 8651
imp 8621 8652
imp 5040 4050
imp 5117 5904
imp 8655 89
imp 8656 89
imp 5082 8657
imp 8658 89
imp 8659 89
imp 5047 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 5045 8674
imp 8675 89
imp 8654 8676
imp 8677 89
+ 342 390
= 8679 268
= 5745 1137
imp 8681 89
all 8682
imp 8683 89
+ 1142 313
= 17 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8684 8690
imp 8691 89
imp 8692 89
imp 1133 8693
imp 8694 89
imp 8695 89
imp 267 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
= 1200 249
imp 7796 8705
imp 1199 8706
imp 8704 8707
imp 8680 8708
imp 8678 8709
all 8710
imp 5157 4225
imp 5219 8010
imp 8713 89
imp 8714 89
imp 5195 8715
imp 8716 89
imp 8717 89
imp 5160 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 5152 8732
imp 8733 89
imp 8712 8734
imp 8735 89
+ 268 352
= 8737 1050
= 351 1137
imp 8739 89
all 8740
imp 8741 89
+ 1142 142
= 17 8743
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 8742 8748
imp 8749 89
imp 8750 89
imp 1133 8751
imp 8752 89
imp 8753 89
imp 267 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 6802 7480
imp 8762 8763
imp 5789 8764
imp 8738 8765
imp 8736 8766
all 8767
all 8768
= 5250 1171
imp 8770 89
all 8771
imp 8772 89
imp 8773 3992
= 3769 1134
imp 8775 89
all 8776
imp 8777 89
+ 1126 127
= 8779 4506
= 351 5170
imp 8781 89
all 8782
imp 8783 89
+ 5175 142
= 17 8785
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 8784 8790
imp 8791 89
imp 8792 89
imp 5167 8793
imp 8794 89
imp 8795 89
imp 267 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
* 59 1163
= 8805 17
imp 8806 89
imp 418 8807
imp 8808 89
imp 8809 89
imp 8804 8810
imp 8811 89
imp 8812 89
imp 5291 8813
imp 8814 89
imp 8815 89
imp 8780 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8778 8830
imp 8831 89
imp 8774 8832
imp 8833 89
imp 418 7582
imp 8514 8835
imp 8490 8836
imp 8456 8837
imp 8834 8838
all 8839
all 8840
all 8841
+ 5530 1
= 8843 1134
imp 8844 89
all 8845
imp 8846 89
imp 8847 1117
= 3862 1163
imp 8849 89
all 8850
imp 8851 89
+ 4506 127
= 8853 3775
= 184 4704
imp 8855 89
all 8856
imp 8857 89
imp 8858 307
all 8859
all 8860
* 7816 5
s 8862
= 312 8863
imp 8864 89
all 8865
imp 8866 89
* 1 8863
+ 8868 249
= 17 8869
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 8867 8874
imp 8875 89
imp 8876 89
imp 8861 8877
imp 8878 89
imp 8879 89
imp 267 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
= 351 5266
imp 8889 89
all 8890
imp 8891 89
+ 5271 142
= 17 8893
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 8892 8898
imp 8899 89
imp 8900 89
imp 5263 8901
imp 8902 89
imp 8903 89
imp 267 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 1205
imp 8913 89
imp 8914 89
imp 8888 8915
imp 8916 89
imp 8917 89
imp 8854 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 8852 8932
imp 8933 89
imp 8848 8934
imp 8935 89
imp 8597 1458
imp 8573 8937
imp 8549 8938
imp 8936 8939
all 8940
all 8941
all 8942
all 8943
+ 5656 1
= 8945 390
imp 8946 89
all 8947
imp 8948 89
imp 8949 1117
= 1119 1126
imp 8951 89
all 8952
imp 8953 89
= 1124 3871
= 184 4874
imp 8956 89
all 8957
imp 8958 89
imp 8959 307
all 8960
all 8961
* 7945 5
s 8963
= 312 8964
imp 8965 89
all 8966
imp 8967 89
* 1 8964
+ 8969 249
= 17 8970
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
imp 8968 8975
imp 8976 89
imp 8977 89
imp 8962 8978
imp 8979 89
imp 8980 89
imp 267 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 8989 1208
imp 8990 89
imp 8991 89
imp 8955 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 8954 9006
imp 9007 89
imp 8950 9008
imp 9009 89
= 1048 1163
imp 5082 1459
imp 9011 9012
imp 9010 9013
all 9014
all 9015
all 9016
all 9017
all 9018
spec 1468 313 3646
spec 9019 352 9020
spec 8944 390 9021
spec 8842 142 9022
spec 8769 127 9023
spec 8711 17 9024
spec 8653 5 9025
mp 8538 9026 3646
mp 8445 9027 3646
mp 8353 9028 3646
mp 1811 9029 3646
mp 380 9030 3646
refl 6860
law 9032
subst 8444 6859 127 9031 9033
subst 6864 6865 6861 8442 9034
* 5 6959
* 17 6885
* 5 9037
+ 9036 9038
= 1 6863
* 7102 9036
+ 51 342
* 127 352
* 17 9043
* 9042 9044
= 9045 1
* 51 9036
* 313 9036
+ 9047 9048
* 51 9044
* 342 9044
+ 9050 9051
= 9052 1
+ 9036 9048
+ 9044 9051
+ 9044 1
= 9055 9056
= 9051 1
* 313 6959
* 5 9059
* 342 9043
* 17 9061
= 9062 70
= 9061 1
* 17 7186
* 342 352
* 127 9066
= 9067 493
* 342 1
* 1 342
= 9069 9070
spec 66 313 3646
spec 9071 390 9072
refl 9065
law 9074
subst 9068 7186 6885 9073 9075
* 7007 390
* 127 342
* 9078 1
* 127 9069
= 9079 9080
spec 6923 313 6924
spec 9081 390 9082
* 7014 390
* 342 127
* 9085 352
* 1 352
= 9086 9087
spec 9071 17 9072
refl 9084
law 9090
subst 9088 7014 7007 9089 9091
= 1 9086
* 9085 1
* 342 493
= 9094 9095
* 268 5
* 9097 1
* 268 59
= 9098 9099
all 9100
spec 86 313 3646
spec 9101 17 9102
spec 9096 390 9103
subst 9093 9084 9059 9104 9091
subst 9064 9084 9077 9092 9105
subst 9064 9077 9065 9083 9106
subst 9064 9065 9037 9076 9107
refl 9060
law 9109
subst 9063 9059 9037 9108 9110
* 2259 6959
* 17 342
* 9113 1
* 17 9069
= 9114 9115
spec 6966 313 6967
spec 9116 6959 9117
* 313 5
* 9119 6959
* 342 17
* 9121 9043
* 1 9043
= 9122 9123
spec 9071 5 9072
refl 9120
law 9126
subst 9124 9119 2259 9125 9127
= 1 9122
* 9121 1
* 342 70
= 9130 9131
spec 9101 5 9102
spec 9132 6959 9133
subst 9129 9120 9048 9134 9127
subst 9058 9120 9112 9128 9135
subst 9058 9112 9060 9118 9136
subst 9058 9060 9038 9111 9137
refl 9054
law 9139
subst 9057 9048 9038 9138 9140
+ 1 9051
= 9052 9142
spec 56 9036 3646
refl 9049
law 9145
subst 9143 9047 9036 9144 9146
subst 9053 9054 9039 9141 9147
* 9042 1
+ 55 9069
= 9149 9150
spec 7332 313 7333
spec 9151 9036 9152
subst 9046 9049 9039 9148 9153
* 7102 6859
* 9042 6862
= 9156 9149
= 6862 1
* 6883 390
spec 7215 390 7216
= 6862 9087
refl 6859
law 9162
subst 9161 69 6883 7093 9163
subst 9158 9159 9036 9160 9164
refl 9155
law 9166
subst 9157 6859 9036 9165 9167
* 1 6862
= 6863 9169
= 1058 1
+ 1 342
= 3977 9172
spec 15 313 3646
spec 9173 51 9174
+ 342 51
= 1 9176
= 9176 1
s 6539
= 9179 208
refl 7138
law 9181
subst 9180 6568 313 6579 9182
addS 313 0
law 9184
subst 9178 7138 314 9183 9185
refl 7133
law 9187
subst 9177 7133 314 9186 9188
subst 9171 7133 7102 9175 9189
subst 9170 314 7102 9190 9033
subst 6864 9155 9041 9168 9191
subst 6864 9041 9039 9154 9192
subst 9040 6860 9039 9193 9033
* 6886 6883
+ 352 5359
* 9196 3203
= 9197 1
* 390 6883
* 6885 6883
+ 9199 9200
* 352 3203
* 5359 3203
+ 9202 9203
= 9204 1
+ 9036 9200
+ 9044 9203
= 9207 9056
= 9203 1
* 5 7007
* 390 9210
* 17 9078
* 352 9212
= 9213 1
* 390 7007
* 5 9215
* 352 9078
* 17 9217
= 9218 70
= 9217 1
* 6959 313
* 9043 1
* 127 3345
= 9222 9223
spec 6923 390 6924
spec 9224 313 9225
* 6971 313
* 352 127
* 9228 342
= 9229 9070
= 3345 9087
spec 66 390 3646
spec 9231 17 9232
refl 9227
law 9234
subst 9230 6971 6959 9233 9235
= 1 9229
* 9228 1
* 352 493
= 9238 9239
* 9119 1
* 313 59
= 9241 9242
all 9243
spec 86 390 3646
spec 9244 17 9245
spec 9240 313 9246
subst 9237 9227 9215 9247 9235
subst 9220 9227 9221 9236 9248
subst 9220 9221 9037 9226 9249
refl 9216
law 9251
subst 9219 9215 9037 9250 9252
* 2345 7007
* 6903 1
* 17 3345
= 9255 9256
spec 6966 390 6967
spec 9257 7007 9258
* 390 5
* 9260 7007
* 6995 9078
* 1 9078
= 9262 9263
spec 9231 5 9232
refl 9261
law 9266
subst 9264 9260 2345 9265 9267
= 1 9262
* 6995 1
* 352 70
= 9270 9271
spec 9244 5 9245
spec 9272 7007 9273
subst 9269 9261 9211 9274 9267
subst 9214 9261 9254 9268 9275
subst 9214 9254 9216 9259 9276
subst 9214 9216 9038 9253 9277
* 313 6883
* 390 9279
* 342 3203
* 352 9281
= 9282 3345
= 9281 1
* 5 7014
* 17 9085
= 9286 70
refl 9285
law 9288
subst 9287 7014 7007 9089 9289
* 2259 17
spec 9116 17 9117
* 9119 17
* 9121 127
= 9294 2389
refl 9293
law 9296
subst 9295 9119 2259 9125 9297
= 1 9294
spec 9132 17 9133
subst 9299 9293 9279 9300 9297
subst 9284 9293 9291 9298 9301
subst 9284 9291 9285 9292 9302
subst 9284 9285 9210 9290 9303
refl 9280
law 9305
subst 9283 9279 9210 9304 9306
* 5359 1
* 352 9069
= 9308 9309
spec 9244 313 9245
spec 9310 6883 9311
subst 9209 9280 9211 9307 9312
subst 9209 9211 9038 9278 9313
refl 9206
law 9315
subst 9208 9200 9038 9314 9316
+ 1 9203
= 9204 9318
= 9202 1
* 5 6971
* 17 9228
= 9322 70
refl 9321
law 9324
subst 9323 6971 6959 9233 9325
* 2345 17
spec 9257 17 9258
* 9260 17
* 6995 127
= 9330 2389
refl 9329
law 9332
subst 9331 9260 2345 9265 9333
= 1 9330
spec 9272 17 9273
subst 9335 9329 9199 9336 9333
subst 9320 9329 9327 9334 9337
subst 9320 9327 9321 9328 9338
subst 9320 9321 9036 9326 9339
refl 9201
law 9341
subst 9319 9199 9036 9340 9342
subst 9205 9206 9039 9317 9343
* 9196 1
+ 3345 9308
= 9345 9346
* 3987 1
+ 5366 59
= 9348 9349
all 9350
spec 80 390 3646
spec 9351 6885 9352
spec 9347 6883 9353
subst 9198 9201 9039 9344 9354
* 6886 69
* 9196 587
= 9357 9345
refl 9356
law 9359
subst 9358 69 6883 7093 9360
= 6857 7097
= 6838 1
* 7102 390
* 9042 352
= 9365 1
* 51 390
+ 9367 7186
* 51 352
+ 9369 9066
= 9370 1
+ 390 7186
+ 352 9066
= 9373 3301
refl 9372
law 9375
subst 9374 7186 6885 9073 9376
+ 1 9066
= 9370 9378
spec 56 390 3646
refl 9368
law 9381
subst 9379 9367 390 9380 9382
subst 9371 9372 6886 9377 9383
spec 9151 390 9152
subst 9366 9368 6886 9384 9385
= 6838 9087
refl 6832
law 9388
subst 9387 314 7102 9190 9389
subst 9363 9364 6886 9386 9390
* 6832 69
refl 9392
law 9393
subst 9362 6832 6886 9391 9394
subst 6858 9356 9195 9361 9395
subst 6858 9195 9039 9355 9396
subst 6858 9039 6860 9194 9397
subst 6858 6860 6861 9035 9398
subst 6856 69 208 3646 9399
mp 6837 6853 9400
mp 6834 3646 9401
intro 9402
gen 9403
mp 6780 6831 9404
intro 9405
dne 9406
mp 6777 3646 9407
intro 9408
gen 9409
mp 6773 6774 9410
intro 9411
dne 9412
mp 6771 3646 9413
intro 9414
gen 9415
mp 6765 6766 9416
intro 9417
dne 9418
mp 6768 3646 9419
intro 9420
gen 9421
mp 6765 6766 9422
intro 9423
dne 9424
mp 6739 3646 9425
intro 9426
gen 9427
mp 1784 6737 9428
intro 9429
dne 9430
mp 3636 3646 9431
intro 9432
= 804 6738
imp 1475 206
imp 1553 1633
imp 9436 89
imp 9437 89
imp 1518 9438
imp 9439 89
imp 9440 89
imp 1483 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 1481 9455
imp 9456 89
imp 9435 9457
imp 9458 89
imp 9459 206
imp 1475 9460
= 5431 17
imp 9462 89
all 9463
imp 9464 89
imp 9465 206
= 25 390
imp 9467 89
all 9468
imp 9469 89
= 1048 342
imp 5462 1750
imp 9472 89
imp 9473 89
imp 9471 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9470 9488
imp 9489 89
imp 9466 9490
imp 9491 89
imp 9492 206
imp 9465 9493
all 9494
spec 1775 127 3646
spec 9495 17 9496
spec 9461 5 9497
mp 1780 9498 3646
mp 1859 9499 3646
refl 5
law 9501
subst 2245 5 0 9500 9502
* 350 0
* 1 388
= 9504 9505
imp 1663 206
imp 1700 1636
imp 9508 89
imp 9509 89
imp 1665 9510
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
imp 9521 89
all 9522
imp 9523 89
imp 800 9524
imp 9525 89
imp 9507 9526
imp 9527 89
imp 9528 206
imp 1663 9529
= 5518 17
imp 9531 89
all 9532
imp 9533 89
imp 9534 206
= 25 391
imp 9536 89
all 9537
imp 9538 89
= 1048 1058
imp 5565 1750
imp 9541 89
imp 9542 89
imp 9540 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9539 9557
imp 9558 89
imp 9535 9559
imp 9560 89
imp 9561 206
imp 9534 9562
all 9563
spec 1775 388 3646
spec 9564 183 9565
spec 9530 1 9566
= 1659 6
imp 9568 89
all 9569
imp 9570 89
imp 5897 9571
spec 190 388 3646
spec 9572 17 9573
mp 1780 9574 3646
mp 1992 9567 9575
mp 3633 9576 3646
subst 5976 1 0 9577 6536
= 9504 1
* 0 183
* 0 388
= 1 9581
= 9581 1
+ 51 17
* 0 9584
spec 49 9584 3646
= 9581 48
= 388 1
+ 17 51
+ 1 127
= 128 9590
spec 15 17 3646
spec 9591 51 9592
+ 127 51
= 1 9594
= 9594 1
+ 17 0
s 9597
+ 127 0
s 9599
= 9600 208
add0 17
law 9602
refl 9598
law 9604
subst 9601 9597 17 9603 9605
addS 17 0
law 9607
subst 9596 9598 183 9606 9608
refl 9589
law 9610
subst 9595 9589 183 9609 9611
subst 9588 9589 9584 9593 9612
refl 9580
law 9614
subst 9587 183 9584 9613 9615
subst 9583 9585 0 9586 9616
subst 9582 9580 0 9617 9615
+ 51 127
* 9619 0
mul0 9619
law 9621
* 1 0
= 9504 9623
= 350 1
+ 1 142
= 143 9626
spec 15 127 3646
spec 9627 51 9628
+ 142 51
= 1 9630
= 9630 1
+ 142 0
s 9633
= 9634 208
add0 127
law 9636
refl 9600
law 9638
subst 9635 9599 127 9637 9639
addS 127 0
law 9641
subst 9632 9600 388 9640 9642
refl 9594
law 9644
subst 9631 9594 388 9643 9645
subst 9625 9594 9619 9629 9646
* 388 0
refl 9648
law 9649
subst 9624 388 9619 9647 9650
subst 9579 9620 0 9622 9651
subst 9579 0 9580 9618 9652
subst 9506 0 1 9578 9653
subst 9434 0 5 9503 9654
mp 3636 3646 9655
intro 9656
mp 6728 9433 9657
intro 9658
dne 9659
intro 9660
intro 9661
gen 9662
gen 9663
gen 9664
gen 9665
mp 3642 6727 9666
intro 9667
imp 6818 89
all 9669
spec 1046 127 3646
spec 6803 17 6804
mp 1085 9672 3646
mp 731 6441 9673
mp 6440 9674 6525
intro 9675
= 127 1
= 82 0
= 1 249
refl 142
law 9680
subst 9679 142 0 3646 9681
* 69 0
= 9683 1
* 64 0
mul0 64
law 9686
= 9683 9623
= 70 2634
spec 66 5 3646
spec 9689 1 9690
refl 419
law 9692
subst 9688 59 64 9691 9693
subst 9684 9685 0 9687 9694
subst 9678 0 142 9682 9695
* 69 249
= 1 9697
= 5745 352
imp 9699 89
all 9700
imp 9701 89
imp 9702 3299
= 3301 313
imp 9704 89
all 9705
imp 9706 89
= 6590 1050
imp 8762 7484
imp 9709 89
imp 9710 89
imp 5789 9711
imp 9712 89
imp 9713 89
imp 9708 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9707 9728
imp 9729 89
imp 9703 9730
imp 9731 89
= 2443 352
= 5431 1528
imp 9734 89
all 9735
imp 9736 89
+ 1533 390
= 17 9738
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 9737 9743
imp 9744 89
imp 9745 89
imp 1525 9746
imp 9747 89
imp 9748 89
imp 267 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
* 70 249
= 9758 127
imp 6818 9759
imp 1085 9760
imp 9757 9761
imp 9733 9762
imp 9732 9763
+ 352 249
= 9765 313
= 1112 1493
imp 9767 89
all 9768
imp 9769 89
+ 1498 352
= 17 9771
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
imp 9770 9776
imp 9777 89
imp 9778 89
imp 1490 9779
imp 9780 89
imp 9781 89
imp 267 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
= 5401 142
imp 6763 9791
imp 1553 9792
imp 9790 9793
imp 9766 9794
imp 8538 9795
all 9796
= 2432 342
imp 7796 5488
imp 5486 9799
imp 5462 9800
imp 9798 9801
imp 8621 9802
all 9803
all 9804
imp 418 1201
imp 1199 9806
imp 1162 9807
imp 1125 9808
imp 8678 9809
all 9810
all 9811
all 9812
imp 5157 1117
imp 5219 1205
imp 9815 89
imp 9816 89
imp 5195 9817
imp 9818 89
imp 9819 89
imp 5160 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 5152 9834
imp 9835 89
imp 9814 9836
imp 9837 89
imp 8762 1458
imp 5789 9839
imp 9708 9840
imp 9838 9841
all 9842
all 9843
all 9844
all 9845
= 5250 390
imp 9847 89
all 9848
imp 9849 89
imp 9850 1117
= 1119 1134
imp 9852 89
all 9853
imp 9854 89
= 1124 4506
imp 5291 1208
imp 9857 89
imp 9858 89
imp 9856 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9855 9873
imp 9874 89
imp 9851 9875
imp 9876 89
= 1048 1171
imp 8490 1459
imp 9878 9879
imp 9877 9880
all 9881
all 9882
all 9883
all 9884
all 9885
spec 1468 390 3646
spec 9886 249 9887
spec 9846 142 9888
spec 9813 127 9889
spec 9805 17 9890
spec 9797 5 9891
spec 9764 1 9892
mp 1229 9893 3646
mp 1049 9894 3646
mp 1085 9895 3646
mp 1109 9896 3646
mp 418 9897 3646
refl 1110
law 9899
subst 9698 1110 17 9898 9900
subst 9677 1110 0 9696 9901
mp 2171 9676 9902
intro 9903
mp 1117 9904 3692
intro 9905
mp 3679 3689 9906
mp 3665 3646 9907
intro 9908
gen 9909
mp 6773 6774 9910
intro 9911
dne 9912
mp 598 3646 9913
intro 9914
gen 9915
mp 9670 9671 9916
intro 9917
dne 9918
mp 731 3646 9919
intro 9920
gen 9921
mp 9670 9671 9922
intro 9923
dne 9924
mp 480 3646 9925
intro 9926
gen 9927
mp 612 3646 9928
intro 9929
dne 9930
intro 9931
intro 9932
gen 9933
gen 9934
gen 9935
mp 3611 9668 9936
intro 9937
= 1 18
= 13 0
mp 3587 3646 3646
intro 9941
intro 9942
mp 3589 3646 9943
intro 9944
dne 9945
mp 3581 9946 3646
subst 2245 5 0 9947 9502
= 2 0
mp 3592 3646 3646
intro 9950
intro 9951
mp 3594 3646 9952
intro 9953
dne 9954
mp 3581 9955 3646
subst 5976 1 0 9956 6536
add0 0
law 9958
subst 9949 0 1 9957 9959
subst 9940 0 5 9948 9960
refl 8
law 9962
subst 9939 8 0 9961 9963
mp 3582 3646 3646
intro 9965
intro 9966
mp 3584 3646 9967
intro 9968
dne 9969
mp 3581 9970 3646
subst 9677 0 8 9964 9971
mp 3556 3646 9972
intro 9973
= 3845 51
imp 9975 89
all 9976
imp 9977 89
imp 9978 1117
= 3443 0
imp 9980 1117
* 5 1134
s 9982
+ 9983 1
= 9984 293
imp 9985 89
all 9986
imp 9987 89
+ 298 9982
= 142 9989
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 9988 9994
imp 9995 89
imp 287 9996
imp 272 9997
all 9998
all 9999
imp 10000 6752
imp 10001 89
imp 10002 89
imp 267 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
* 352 390
= 64 10012
imp 10013 89
imp 10011 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
= 252 313
imp 10020 89
all 10021
imp 10022 89
imp 9980 89
= 5366 5
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 10024 10029
imp 10023 10030
imp 10031 89
imp 10019 10032
imp 10033 89
imp 10034 89
imp 9981 10035
imp 10036 89
imp 10037 89
imp 9979 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 9978 2257
imp 3990 2257
imp 346 9997
all 10046
all 10047
imp 10048 2581
imp 10049 89
imp 10050 89
imp 267 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 6306
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 6312 10029
imp 10023 10065
imp 10066 89
imp 10064 10067
imp 10068 89
imp 10069 89
imp 10045 10070
imp 10071 89
imp 10072 89
imp 10044 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 9978 1476
imp 1387 9997
all 10080
all 10081
imp 10082 1406
imp 10083 89
imp 10084 89
imp 267 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10093 3505
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 3300 10029
imp 10023 10099
imp 10100 89
imp 10098 10101
imp 10102 89
imp 10103 89
imp 6222 10104
imp 10105 89
imp 10106 89
imp 10079 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
= 127 25
imp 10112 10113
imp 10078 10114
imp 10043 10115
= 3977 51
imp 10117 89
all 10118
imp 10119 89
imp 10120 3299
= 10012 0
imp 10122 3299
* 5 1163
s 10124
+ 10125 1
= 10126 293
imp 10127 89
all 10128
imp 10129 89
+ 298 10124
= 142 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10130 10136
imp 10137 89
imp 287 10138
imp 1054 10139
all 10140
all 10141
imp 10142 7785
imp 10143 89
imp 10144 89
imp 267 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
* 313 352
= 64 10154
imp 10155 89
imp 10153 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
= 252 342
imp 10162 89
all 10163
imp 10164 89
imp 10122 89
= 9069 5
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 10166 10171
imp 10165 10172
imp 10173 89
imp 10161 10174
imp 10175 89
imp 10176 89
imp 10123 10177
imp 10178 89
imp 10179 89
imp 10121 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 10120 2171
imp 4048 2171
imp 384 10139
all 10188
all 10189
imp 10190 407
imp 10191 89
imp 10192 89
imp 267 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
= 64 313
imp 10202 89
imp 10201 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 4685 10171
imp 10165 10209
imp 10210 89
imp 10208 10211
imp 10212 89
imp 10213 89
imp 10187 10214
imp 10215 89
imp 10216 89
imp 10186 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10120 1476
imp 1387 10139
all 10224
all 10225
imp 10226 1406
imp 10227 89
imp 10228 89
imp 267 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 6306
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 6312 10171
imp 10165 10243
imp 10244 89
imp 10242 10245
imp 10246 89
imp 10247 89
imp 6304 10248
imp 10249 89
imp 10250 89
imp 10223 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
= 142 8
imp 10256 10257
imp 10222 10258
imp 10185 10259
all 10260
= 3982 51
imp 10262 89
all 10263
imp 10264 89
imp 10265 2257
= 10154 0
imp 10267 2257
* 5 1126
s 10269
+ 10270 1
= 10271 293
imp 10272 89
all 10273
imp 10274 89
+ 298 10269
= 142 10276
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 10275 10281
imp 10282 89
imp 287 10283
imp 346 10284
all 10285
all 10286
imp 10287 2581
imp 10288 89
imp 10289 89
imp 267 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
* 342 313
= 64 10299
imp 10300 89
imp 10298 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
= 252 268
imp 10307 89
all 10308
imp 10309 89
imp 10267 89
* 268 1
= 10312 5
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 10311 10317
imp 10310 10318
imp 10319 89
imp 10306 10320
imp 10321 89
imp 10322 89
imp 10268 10323
imp 10324 89
imp 10325 89
imp 10266 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10265 2171
imp 4050 2171
imp 384 10284
all 10334
all 10335
imp 10336 407
imp 10337 89
imp 10338 89
imp 267 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10347 4080
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 4086 10317
imp 10310 10353
imp 10354 89
imp 10352 10355
imp 10356 89
imp 10357 89
imp 10333 10358
imp 10359 89
imp 10360 89
imp 10332 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10265 1476
imp 4048 1476
imp 1387 10284
all 10369
all 10370
imp 10371 1406
imp 10372 89
imp 10373 89
imp 267 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 10203
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 4685 10317
imp 10310 10388
imp 10389 89
imp 10387 10390
imp 10391 89
imp 10392 89
imp 10368 10393
imp 10394 89
imp 10395 89
imp 10367 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10401 3556
imp 10366 10402
imp 10331 10403
all 10404
all 10405
= 5148 51
imp 10407 89
all 10408
imp 10409 89
imp 10410 2257
* 342 142
= 10412 0
imp 10413 2257
* 5 4506
s 10415
+ 10416 1
= 10417 293
imp 10418 89
all 10419
imp 10420 89
+ 298 10415
= 142 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 10421 10427
imp 10428 89
imp 287 10429
imp 346 10430
all 10431
all 10432
imp 10433 2581
imp 10434 89
imp 10435 89
imp 267 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
* 268 249
= 64 10445
imp 10446 89
imp 10444 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10413 89
* 1050 1
= 10454 5
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
imp 10453 10459
imp 3757 10460
imp 10461 89
imp 10452 10462
imp 10463 89
imp 10464 89
imp 10414 10465
imp 10466 89
imp 10467 89
imp 10411 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10410 2171
imp 4225 2171
imp 384 10430
all 10476
all 10477
imp 10478 407
imp 10479 89
imp 10480 89
imp 267 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 10489 4255
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 4261 10459
imp 3757 10495
imp 10496 89
imp 10494 10497
imp 10498 89
imp 10499 89
imp 10475 10500
imp 10501 89
imp 10502 89
imp 10474 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10410 1476
imp 1387 10430
all 10510
all 10511
imp 10512 1406
imp 10513 89
imp 10514 89
imp 267 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10523 2794
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 2759 10459
imp 3757 10529
imp 10530 89
imp 10528 10531
imp 10532 89
imp 10533 89
imp 2778 10534
imp 10535 89
imp 10536 89
imp 10509 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10542 3556
imp 10508 10543
imp 10473 10544
all 10545
all 10546
all 10547
imp 207 10548
imp 3300 10549
imp 3298 10550
= 59 342
imp 10552 89
all 10553
imp 10554 89
imp 2244 5322
imp 10555 10556
all 10557
imp 10558 89
imp 10023 10559
imp 10560 89
imp 3773 2257
imp 346 3791
all 10563
all 10564
imp 10565 2581
imp 10566 89
imp 10567 89
imp 267 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10576 3483
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 3451 3820
imp 3814 10582
imp 10583 89
imp 10581 10584
imp 10585 89
imp 10586 89
imp 3481 10587
imp 10588 89
imp 10589 89
imp 10562 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 3773 2171
imp 384 3791
all 10597
all 10598
imp 10599 407
imp 10600 89
imp 10601 89
imp 267 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 3505
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 3300 3820
imp 3814 10616
imp 10617 89
imp 10615 10618
imp 10619 89
imp 10620 89
imp 3503 10621
imp 10622 89
imp 10623 89
imp 10596 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 3805 2794
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 2759 3820
imp 3814 10635
imp 10636 89
imp 10634 10637
imp 10638 89
imp 10639 89
imp 2778 10640
imp 10641 89
imp 10642 89
imp 3774 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 3556
imp 10629 10649
imp 10595 10650
all 10651
all 10652
all 10653
imp 207 10654
imp 3480 10655
imp 10561 10656
all 10657
spec 3567 249 3646
spec 10658 142 10659
spec 10551 127 10660
mp 3579 10661 3646
mp 2759 10662 3646
mp 2300 10663 3646
spec 10406 17 10664
spec 10261 5 10665
spec 10116 1 10666
mp 3580 3646 3646
intro 10668
intro 10669
mp 3584 3646 10670
intro 10671
dne 10672
mp 3579 10673 3646
mp 3502 10667 10674
mp 3586 3646 3646
intro 10676
intro 10677
mp 3589 3646 10678
intro 10679
dne 10680
mp 3579 10681 3646
mp 3524 10675 10682
mp 3591 3646 3646
intro 10684
intro 10685
mp 3594 3646 10686
intro 10687
dne 10688
mp 3579 10689 3646
mp 3555 10683 10690
mp 3556 3646 10691
intro 10692
mp 3581 9974 10693
intro 10694
dne 10695
intro 10696
intro 10697
intro 10698
gen 10699
gen 10700
gen 10701
intro 10702
intro 10703
gen 10704
gen 10705
gen 10706
mp 3606 9938 10707
intro 10708
= 127 18
imp 9978 2171
imp 384 9997
all 10712
all 10713
imp 10714 407
imp 10715 89
imp 10716 89
imp 267 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
imp 10725 3505
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
imp 10730 10101
imp 10731 89
imp 10732 89
imp 3503 10733
imp 10734 89
imp 10735 89
imp 10711 10736
imp 10737 89
imp 10738 89
all 10739
= 142 3399
imp 10267 1476
imp 10382 10301
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 10320
imp 10748 89
imp 10749 89
imp 10742 10750
imp 10751 89
imp 10752 89
imp 10367 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
= 1 248
imp 10758 10759
imp 9978 3400
imp 9980 3400
imp 3409 9997
all 10763
all 10764
imp 10765 3430
imp 10766 89
imp 10767 89
imp 267 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
= 3442 10012
imp 10777 89
imp 10776 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
= 5366 69
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 10024 10788
imp 10023 10789
imp 10790 89
imp 10783 10791
imp 10792 89
imp 10793 89
imp 10762 10794
imp 10795 89
imp 10796 89
imp 10761 10797
imp 10798 89
= 248 0
imp 10120 10800
imp 10122 10800
+ 268 342
= 184 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 10139
all 10808
all 10809
+ 313 352
s 10811
* 10812 5
s 10813
= 389 10814
imp 10815 89
all 10816
imp 10817 89
* 1 10814
+ 10819 127
= 17 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10818 10825
imp 10826 89
imp 10827 89
imp 10810 10828
imp 10829 89
imp 10830 89
imp 267 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 10839 10156
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 10174
imp 10845 89
imp 10846 89
imp 10802 10847
imp 10848 89
imp 10849 89
imp 10801 10850
imp 10851 89
= 10299 0
imp 10853 1476
* 268 342
= 64 10855
imp 10856 89
imp 10523 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10853 89
imp 10863 10459
imp 3757 10864
imp 10865 89
imp 10862 10866
imp 10867 89
imp 10868 89
imp 10854 10869
imp 10870 89
imp 10871 89
imp 10509 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
= 1 1701
imp 10877 10878
all 10879
imp 10852 10880
= 10855 0
imp 10882 1476
* 1050 268
= 64 10884
imp 10885 89
imp 3805 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10882 89
imp 10892 3820
imp 3814 10893
imp 10894 89
imp 10891 10895
imp 10896 89
imp 10897 89
imp 10883 10898
imp 10899 89
imp 10900 89
imp 3774 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
imp 10906 2245
all 10907
imp 10755 10908
all 10909
imp 10523 2204
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 2214 10459
imp 3757 10916
imp 10917 89
imp 10915 10918
imp 10919 89
imp 10920 89
imp 2172 10921
imp 10922 89
imp 10923 89
imp 10509 10924
imp 10925 89
imp 3901 2794
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 2759 3920
imp 3913 10932
imp 10933 89
imp 10931 10934
imp 10935 89
imp 10936 89
imp 2778 10937
imp 10938 89
imp 10939 89
imp 3867 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 2245
all 10946
imp 10926 10947
all 10948
all 10949
spec 2833 352 3646
spec 10950 3443 10951
spec 10910 3399 10952
spec 10881 59 10953
= 2634 352
imp 10955 89
imp 10059 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
= 5366 17
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 6312 10966
imp 10023 10967
imp 10968 89
imp 10961 10969
imp 10970 89
imp 10971 89
imp 10045 10972
imp 10973 89
imp 10974 89
imp 10044 10975
imp 10976 89
= 59 268
imp 10978 89
all 10979
imp 10980 89
= 1 342
imp 2244 10982
imp 10981 10983
all 10984
imp 10985 89
imp 10165 10986
imp 10987 89
imp 10120 1117
imp 4048 1117
imp 272 10139
all 10991
all 10992
imp 10993 6752
imp 10994 89
imp 10995 89
imp 267 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
= 2389 313
imp 11005 89
imp 11004 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
= 9069 127
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
imp 4685 11016
imp 10165 11017
imp 11018 89
imp 11011 11019
imp 11020 89
imp 11021 89
imp 10990 11022
imp 11023 89
imp 11024 89
imp 10989 11025
imp 11026 89
imp 10120 2257
imp 346 10139
all 11029
all 11030
imp 11031 2581
imp 11032 89
imp 11033 89
imp 267 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 11042 6306
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11047 10245
imp 11048 89
imp 11049 89
imp 10045 11050
imp 11051 89
imp 11052 89
imp 11028 11053
imp 11054 89
* 1 163
= 11056 10154
imp 11057 89
imp 10839 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
= 9069 163
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 10166 11068
imp 10165 11069
imp 11070 89
imp 11063 11071
imp 11072 89
imp 11073 89
imp 10802 11074
imp 11075 89
imp 11076 89
imp 10801 11077
imp 11078 89
imp 11055 11079
imp 11027 11080
imp 6312 11081
imp 4685 11082
imp 10988 11083
= 59 1050
imp 11085 89
all 11086
imp 11087 89
imp 2244 5368
imp 11088 11089
all 11090
imp 11091 89
imp 10310 11092
imp 11093 89
imp 10265 3299
imp 4050 3299
imp 1054 10284
all 11097
all 11098
imp 11099 7785
imp 11100 89
imp 11101 89
imp 267 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
= 2634 342
imp 11111 89
imp 11110 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
= 10312 17
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 4086 11122
imp 10310 11123
imp 11124 89
imp 11117 11125
imp 11126 89
imp 11127 89
imp 11096 11128
imp 11129 89
imp 11130 89
imp 11095 11131
imp 11132 89
imp 10265 1117
imp 272 10284
all 11135
all 11136
imp 11137 6752
imp 11138 89
imp 11139 89
imp 267 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11148 10203
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 10390
imp 11154 89
imp 11155 89
imp 10990 11156
imp 11157 89
imp 11158 89
imp 11134 11159
imp 11160 89
= 1701 0
imp 10265 11162
imp 10267 11162
+ 1050 268
= 184 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 10284
all 11170
all 11171
s 3405
* 11173 5
s 11174
= 389 11175
imp 11176 89
all 11177
imp 11178 89
* 1 11175
+ 11180 127
= 17 11181
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
imp 11179 11186
imp 11187 89
imp 11188 89
imp 11172 11189
imp 11190 89
imp 11191 89
imp 267 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
= 3442 10299
imp 11201 89
imp 11200 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
= 10312 69
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
imp 10311 11212
imp 10310 11213
imp 11214 89
imp 11207 11215
imp 11216 89
imp 11217 89
imp 11164 11218
imp 11219 89
imp 11220 89
imp 11163 11221
imp 11222 89
imp 11161 11223
imp 11133 11224
imp 4685 11225
imp 4086 11226
imp 11094 11227
all 11228
imp 10410 3990
imp 4225 3990
imp 1522 10430
all 11232
all 11233
imp 11234 4009
imp 11235 89
imp 11236 89
imp 267 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
= 2634 268
imp 11246 89
imp 11245 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
= 10454 17
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
imp 4261 11257
imp 3757 11258
imp 11259 89
imp 11252 11260
imp 11261 89
imp 11262 89
imp 11231 11263
imp 11264 89
imp 11265 89
imp 11230 11266
imp 11267 89
imp 10489 4080
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 4086 10459
imp 3757 11274
imp 11275 89
imp 11273 11276
imp 11277 89
imp 11278 89
imp 10333 11279
imp 11280 89
imp 11281 89
imp 10474 11282
imp 11283 89
+ 390 17
= 11285 0
imp 10410 11286
imp 10853 11286
+ 1171 313
= 184 11289
imp 11290 89
all 11291
imp 11292 89
imp 11293 10430
all 11294
all 11295
+ 268 390
s 11297
* 11298 5
s 11299
= 389 11300
imp 11301 89
all 11302
imp 11303 89
* 1 11300
+ 11305 127
= 17 11306
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
imp 11304 11311
imp 11312 89
imp 11313 89
imp 11296 11314
imp 11315 89
imp 11316 89
imp 267 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
= 3442 10855
imp 11326 89
imp 11325 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
= 10454 69
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
imp 10863 11337
imp 3757 11338
imp 11339 89
imp 11332 11340
imp 11341 89
imp 11342 89
imp 11288 11343
imp 11344 89
imp 11345 89
imp 11287 11346
imp 11347 89
imp 11284 11348
imp 11268 11349
imp 4086 11350
imp 4261 11351
imp 3768 11352
all 11353
all 11354
imp 3992 2257
= 2634 1050
imp 11357 89
imp 10576 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
= 3815 17
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 4028 11368
imp 3814 11369
imp 11370 89
imp 11363 11371
imp 11372 89
imp 11373 89
imp 11356 11374
imp 11375 89
imp 11376 89
imp 10562 11377
imp 11378 89
imp 10610 4255
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 4261 3820
imp 3814 11385
imp 11386 89
imp 11384 11387
imp 11388 89
imp 11389 89
imp 10475 11390
imp 11391 89
imp 11392 89
imp 10596 11393
imp 11394 89
imp 3773 3400
imp 10882 3400
imp 3409 3791
all 11398
all 11399
imp 11400 3430
imp 11401 89
imp 11402 89
imp 267 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
= 3442 10884
imp 11412 89
imp 11411 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
= 3815 69
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 10892 11423
imp 3814 11424
imp 11425 89
imp 11418 11426
imp 11427 89
imp 11428 89
imp 11397 11429
imp 11430 89
imp 11431 89
imp 11396 11432
imp 11433 89
imp 11395 11434
imp 11379 11435
imp 4261 11436
imp 4028 11437
imp 3861 11438
all 11439
all 11440
all 11441
imp 3866 2257
imp 4282 2257
imp 346 3887
all 11445
all 11446
imp 11447 2581
imp 11448 89
imp 11449 89
imp 267 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
= 2634 1171
imp 11459 89
imp 11458 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
= 3915 17
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 4305 11470
imp 3913 11471
imp 11472 89
imp 11465 11473
imp 11474 89
imp 11475 89
imp 11444 11476
imp 11477 89
imp 11478 89
imp 11443 11479
imp 11480 89
imp 5991 2794
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11486 10934
imp 11487 89
imp 11488 89
imp 3363 11489
imp 11490 89
imp 11491 89
imp 5977 11492
imp 11493 89
imp 3866 3400
* 1050 142
= 11496 0
imp 11497 3400
imp 3409 3887
all 11499
all 11500
imp 11501 3430
imp 11502 89
imp 11503 89
imp 267 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
* 1171 249
= 3442 11513
imp 11514 89
imp 11512 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11497 89
= 3915 69
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 11521 11526
imp 3913 11527
imp 11528 89
imp 11520 11529
imp 11530 89
imp 11531 89
imp 11498 11532
imp 11533 89
imp 11534 89
imp 11495 11535
imp 11536 89
imp 11494 11537
imp 11481 11538
imp 2759 11539
imp 4305 11540
imp 4145 11541
all 11542
all 11543
all 11544
all 11545
imp 4150 2257
imp 346 4170
all 11548
all 11549
imp 11550 2581
imp 11551 89
imp 11552 89
imp 267 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 3339
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
= 4198 17
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
imp 3300 11571
imp 4196 11572
imp 11573 89
imp 11566 11574
imp 11575 89
imp 11576 89
imp 3307 11577
imp 11578 89
imp 11579 89
imp 11547 11580
imp 11581 89
imp 4184 2794
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 6152
imp 11588 89
imp 11589 89
imp 3363 11590
imp 11591 89
imp 11592 89
imp 4151 11593
imp 11594 89
imp 4150 3400
imp 3409 4170
all 11597
all 11598
imp 11599 3430
imp 11600 89
imp 11601 89
imp 267 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 3445
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
= 4198 69
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 3451 11620
imp 4196 11621
imp 11622 89
imp 11615 11623
imp 11624 89
imp 11625 89
imp 3404 11626
imp 11627 89
imp 11628 89
imp 11596 11629
imp 11630 89
imp 11595 11631
imp 11582 11632
imp 2759 11633
imp 3300 11634
imp 4339 11635
all 11636
all 11637
all 11638
all 11639
all 11640
spec 3478 352 3646
spec 11641 390 11642
spec 11546 249 11643
spec 11442 127 11644
spec 11355 17 11645
spec 11229 5 11646
spec 11084 1 11647
mp 10561 11648 3646
mp 6312 11649 3646
mp 3300 11650 3646
mp 10977 11651 3646
mp 10738 11652 3646
mp 10799 10954 11653
spec 10760 142 11654
mp 10185 11655 3646
mp 10741 3646 11656
intro 11657
gen 11658
mp 10740 3646 11659
intro 11660
dne 11661
mp 10710 3646 11662
intro 11663
gen 11664
mp 3523 3646 11665
intro 11666
dne 11667
intro 11668
intro 11669
intro 11670
gen 11671
gen 11672
gen 11673
intro 11674
intro 11675
intro 11676
gen 11677
gen 11678
gen 11679
mp 3568 10709 11680
intro 11681
imp 9978 10800
imp 9980 10800
imp 10807 9997
all 11685
all 11686
imp 11687 10828
imp 11688 89
imp 11689 89
imp 267 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
= 7097 10012
imp 11699 89
imp 11698 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
= 5366 587
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
imp 10024 11710
imp 10023 11711
imp 11712 89
imp 11705 11713
imp 11714 89
imp 11715 89
imp 11684 11716
imp 11717 89
imp 11718 89
imp 11683 11719
imp 11720 89
imp 10059 3339
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 3300 10966
imp 10023 11727
imp 11728 89
imp 11726 11729
imp 11730 89
imp 11731 89
imp 3307 11732
imp 11733 89
imp 11734 89
imp 10044 11735
imp 11736 89
imp 10120 11162
imp 10122 11162
imp 11169 10139
all 11740
all 11741
imp 11742 11189
imp 11743 89
imp 11744 89
imp 267 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
* 1 3075
= 11754 10154
imp 11755 89
imp 11753 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
= 9069 3075
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
imp 10166 11766
imp 10165 11767
imp 11768 89
imp 11761 11769
imp 11770 89
imp 11771 89
imp 11739 11772
imp 11773 89
imp 11774 89
imp 11738 11775
imp 11776 89
= 252 51
imp 11778 89
all 11779
imp 11780 89
spec 196 51 3646
= 252 5
imp 11783 89
all 11784
imp 11785 89
imp 3986 11786
imp 10310 11787
imp 123 11786
imp 2243 11789
all 11790
spec 140 251 3646
spec 11791 313 11792
spec 11788 51 11793
mp 10165 3646 3646
intro 11795
intro 11796
mp 10987 3646 11797
intro 11798
dne 11799
mp 10165 11794 11800
mp 10120 11801 3646
mp 11781 11782 11802
intro 11803
dne 11804
intro 11805
mp 11738 3646 11806
= 0 10012
= 471 10154
imp 11809 89
all 11810
imp 11811 89
spec 3655 10012 3656
= 471 352
imp 11814 89
all 11815
imp 11816 89
= 471 342
imp 11818 89
all 11819
imp 11820 89
= 471 3974
imp 11822 89
all 11823
imp 11824 89
imp 484 11825
imp 11821 11826
spec 491 352 3646
spec 11827 390 11828
imp 5030 89
= 2 313
imp 11831 89
all 11832
imp 11833 89
spec 3685 352 3686
spec 112 352 3646
mp 11834 11835 11836
subst 206 0 352 3646 3691
mp 4048 3646 11838
intro 11839
mp 11830 11837 11840
mp 5034 11829 11841
= 0 390
imp 11843 89
= 2 352
imp 11845 89
all 11846
imp 11847 89
spec 3685 390 3686
spec 112 390 3646
mp 11848 11849 11850
subst 206 0 390 3646 3691
mp 3990 3646 11852
intro 11853
mp 11844 11851 11854
mp 11817 11842 11855
mp 11812 11813 11856
= 1 10154
refl 10012
law 11859
subst 11858 10012 0 3646 11860
mp 11808 11857 11861
intro 11862
mp 10122 11863 3646
intro 11864
dne 11865
intro 11866
mp 11739 3646 11867
s 3075
+ 11869 1
= 11870 10814
imp 11871 89
all 11872
imp 11873 89
+ 10819 3075
= 17 11875
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
imp 11874 11880
imp 11881 89
imp 11882 89
imp 11687 11883
imp 11884 89
imp 11885 89
imp 267 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
* 59 587
= 11895 10012
imp 11896 89
imp 11894 11897
imp 11898 89
spec 11759 59 3646
= 2442 11175
imp 11901 89
all 11902
imp 11903 89
+ 11180 2440
= 17 11905
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 11904 11910
imp 11911 89
imp 11912 89
imp 11742 11913
imp 11914 89
imp 11915 89
imp 267 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 11004 11924
imp 915 10284
all 11926
all 11927
imp 11928 991
imp 11929 89
imp 11930 89
imp 267 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
+ 1171 390
= 184 11940
imp 11941 89
all 11942
imp 11943 89
imp 11944 10284
all 11945
all 11946
s 6929
+ 11948 1
+ 268 142
s 11950
* 11951 5
s 11952
= 11949 11953
imp 11954 89
all 11955
imp 11956 89
* 1 11953
+ 11958 6929
= 17 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
imp 11957 11964
imp 11965 89
imp 11966 89
imp 11947 11967
imp 11968 89
imp 11969 89
imp 267 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
imp 11939 11978
all 11979
imp 10000 1098
imp 11981 89
imp 11982 89
imp 267 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 915 10430
all 11992
all 11993
imp 11994 991
imp 11995 89
imp 11996 89
imp 267 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
+ 1134 390
= 184 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 10430
all 12011
all 12012
+ 1050 142
s 12014
* 12015 5
s 12016
= 2442 12017
imp 12018 89
all 12019
imp 12020 89
* 1 12017
+ 12022 2440
= 17 12023
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
imp 12021 12028
imp 12029 89
imp 12030 89
imp 12013 12031
imp 12032 89
imp 12033 89
imp 267 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12005 12042
all 12043
all 12044
imp 10153 12045
imp 915 3791
all 12047
all 12048
imp 12049 991
imp 12050 89
imp 12051 89
imp 267 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 2436 3791
all 12061
all 12062
imp 12063 2460
imp 12064 89
imp 12065 89
imp 267 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
imp 12060 12074
all 12075
all 12076
imp 11939 12077
all 12078
spec 2477 313 3646
spec 12079 249 12080
spec 12046 5 12081
mp 11991 12082 3646
spec 11980 142 12083
spec 11925 1 12084
mp 10059 12085 3646
mp 11894 3646 12086
* 69 3075
= 12088 1
* 5 127
* 12090 2634
* 3198 12090
= 12092 1
* 352 2634
* 313 12090
= 12095 5366
refl 12094
law 12097
subst 12096 2634 390 3646 12098
* 1 12090
= 12092 12100
refl 12091
law 12102
subst 12101 12090 352 3646 12103
subst 12093 12094 10012 12099 12104
* 5 3203
* 1 12106
= 1 12092
* 1 3203
* 5 12109
* 5 7225
* 17 12111
= 12112 1
* 64 3203
* 6883 1
* 5 70
= 12115 12116
spec 86 1 3646
spec 85 5 12118
spec 12117 3203 12119
* 59 3203
* 69 7225
* 1 7225
= 12122 12123
refl 12121
law 12125
subst 12124 59 64 9691 12126
= 1 12122
spec 6966 1 6967
spec 84 3203 12129
subst 12128 12121 12110 12130 12126
subst 12113 12121 12114 12127 12131
subst 12113 12114 12107 12120 12132
* 127 2634
* 5 12134
* 142 12090
* 17 12136
= 12137 70
= 12136 1
* 5 3075
= 12140 59
* 1 142
= 2215 12142
spec 66 127 3646
spec 12143 17 12144
refl 7097
law 12146
subst 12141 587 3203 12145 12147
* 2389 17
* 5 142
* 12150 1
* 5 2215
= 12151 12152
spec 85 127 12118
spec 12153 17 12154
* 493 17
* 2981 127
= 12157 2389
spec 12143 1 12144
refl 12156
law 12160
subst 12158 493 2389 12159 12161
= 1 12157
* 2949 1
* 249 59
= 12164 12165
all 12166
spec 86 127 3646
spec 12167 1 12168
spec 6922 17 12169
subst 12163 12156 12134 12170 12161
subst 12139 12156 12149 12162 12171
subst 12139 12149 7097 12155 12172
subst 12139 7097 12109 12148 12173
refl 12135
law 12175
subst 12138 12134 12109 12174 12176
* 3198 1
* 17 2215
= 12178 12179
spec 6966 127 6967
spec 12180 2634 12181
subst 12093 12135 12110 12177 12182
subst 12093 12110 12107 12133 12183
subst 12108 12091 12107 12184 12103
* 64 587
* 6883 3075
= 12187 12115
refl 12186
law 12189
subst 12188 587 3203 12145 12190
= 12088 11754
refl 11895
law 12193
subst 12192 59 64 9691 12194
subst 12089 12186 12114 12191 12195
subst 12089 12114 12107 12120 12196
subst 12089 12107 12091 12185 12197
subst 12089 12091 10012 12105 12198
mp 11896 12087 12199
intro 12200
mp 11899 11900 12201
intro 12202
mp 11761 3646 12203
= 9069 142
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
= 10312 249
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
= 10312 2949
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
imp 10317 12219
imp 12214 12220
imp 11094 12221
imp 10459 11337
imp 11257 12223
imp 3768 12224
all 12225
spec 3282 313 3646
spec 12226 127 12227
spec 12222 17 12228
mp 10988 12229 3646
imp 4048 3299
= 12142 313
imp 12232 89
imp 10153 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 4685 12209
imp 10165 12239
imp 12240 89
imp 12238 12241
imp 12242 89
imp 12243 89
imp 12231 12244
imp 12245 89
imp 12246 89
imp 10121 12247
imp 12248 89
imp 10265 3990
imp 4050 3990
imp 1522 10284
all 12252
all 12253
imp 12254 4009
imp 12255 89
imp 12256 89
imp 267 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 12265 4080
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 12270 10355
imp 12271 89
imp 12272 89
imp 12251 12273
imp 12274 89
imp 12275 89
imp 12250 12276
imp 12277 89
imp 12278 10354
imp 4225 1476
imp 10523 4255
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 12285 10497
imp 12286 89
imp 12287 89
imp 12280 12288
imp 12289 89
imp 12290 89
imp 10509 12291
imp 12292 89
imp 12293 10496
all 12294
imp 3831 3822
all 12296
all 12297
spec 2674 313 3646
spec 12298 352 12299
spec 12295 249 12300
spec 12279 127 12301
mp 12249 12302 3646
mp 10165 12303 11800
mp 4685 12304 3646
mp 12209 12230 12305
imp 3990 1117
= 2389 352
imp 12308 89
imp 11004 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 6312 11016
imp 10165 12315
imp 12316 89
imp 12314 12317
imp 12318 89
imp 12319 89
imp 12307 12320
imp 12321 89
imp 12322 89
imp 10989 12323
imp 12324 89
imp 11110 10203
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 12330 10390
imp 12331 89
imp 12332 89
imp 12231 12333
imp 12334 89
imp 12335 89
imp 11095 12336
imp 12337 89
imp 12338 10389
imp 4050 1476
imp 10523 4080
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
imp 12345 11276
imp 12346 89
imp 12347 89
imp 12340 12348
imp 12349 89
imp 12350 89
imp 10509 12351
imp 12352 89
imp 12353 11275
all 12354
spec 12298 390 12299
spec 12355 142 12356
spec 12339 17 12357
mp 12325 12358 3646
mp 10165 12359 11800
mp 6312 12360 3646
mp 11016 12306 12361
intro 12362
intro 12363
mp 11768 12204 12364
intro 12365
mp 11771 11868 12366
intro 12367
mp 11774 11807 12368
intro 12369
intro 12370
mp 3338 3646 3646
intro 12372
intro 12373
mp 11722 3646 12374
intro 12375
dne 12376
mp 3338 12371 12377
intro 12378
mp 10059 3646 3646
intro 12380
intro 12381
mp 11722 3646 12382
intro 12383
dne 12384
mp 10059 12379 12385
intro 12386
mp 11723 12387 3646
mp 11777 3646 12388
intro 12389
gen 12390
mp 11725 3646 12391
intro 12392
dne 12393
intro 12394
mp 11728 3646 3646
intro 12396
intro 12397
mp 11730 3646 12398
intro 12399
dne 12400
mp 11728 12395 12401
intro 12402
mp 11726 3646 3646
intro 12404
intro 12405
mp 11730 3646 12406
intro 12407
dne 12408
mp 11726 12403 12409
intro 12410
mp 11731 3646 3646
intro 12412
intro 12413
mp 11733 3646 12414
intro 12415
dne 12416
mp 11731 12411 12417
intro 12418
mp 3307 3646 3646
intro 12420
intro 12421
mp 11733 3646 12422
intro 12423
dne 12424
mp 3307 12419 12425
intro 12426
mp 11734 3646 3646
intro 12428
intro 12429
mp 11736 3646 12430
intro 12431
dne 12432
mp 11734 12427 12433
intro 12434
mp 10044 3646 3646
intro 12436
intro 12437
mp 11736 3646 12438
intro 12439
dne 12440
mp 10044 12435 12441
intro 12442
mp 11737 12443 3646
intro 12444
mp 3340 3646 12374
intro 12446
dne 12447
mp 3338 12445 12448
intro 12449
mp 3337 3646 3646
intro 12451
intro 12452
mp 3340 3646 12453
intro 12454
dne 12455
mp 3337 12450 12456
intro 12457
mp 3341 12458 3646
mp 11721 3646 12459
intro 12460
gen 12461
mp 3343 3646 12462
intro 12463
dne 12464
intro 12465
mp 3352 3646 3646
intro 12467
intro 12468
mp 3354 3646 12469
intro 12470
dne 12471
mp 3352 12466 12472
intro 12473
mp 3344 3646 3646
intro 12475
intro 12476
mp 3354 3646 12477
intro 12478
dne 12479
mp 3344 12474 12480
intro 12481
mp 3355 3646 3646
intro 12483
intro 12484
mp 3357 3646 12485
intro 12486
dne 12487
mp 3355 12482 12488
intro 12489
mp 3357 3646 12422
intro 12491
dne 12492
mp 3307 12490 12493
intro 12494
mp 3358 3646 3646
intro 12496
intro 12497
mp 3360 3646 12498
intro 12499
dne 12500
mp 3358 12495 12501
intro 12502
mp 3306 3646 3646
intro 12504
intro 12505
mp 3360 3646 12506
intro 12507
dne 12508
mp 3306 12503 12509
intro 12510
mp 3361 12511 3646
intro 12512
intro 12513
intro 12514
intro 12515
intro 12516
gen 12517
gen 12518
gen 12519
gen 12520
gen 12521
gen 12522
gen 12523
mp 3479 11682 12524
intro 12525
imp 501 2304
imp 2304 501
imp 12528 89
imp 12527 12529
imp 735 3242
all 12531
imp 606 1357
imp 523 12533
all 12534
= 59 161
imp 12536 89
all 12537
imp 12538 89
imp 12539 523
imp 523 12539
imp 12541 89
imp 12540 12542
imp 12543 89
imp 12535 12544
all 12545
spec 3268 5 3646
spec 12546 1 12547
spec 3266 17 12548
= 1 142
imp 2244 12550
imp 606 12551
all 12552
imp 12553 89
imp 2213 12554
mp 12553 3646 3646
intro 12556
intro 12557
mp 12555 3646 12558
intro 12559
dne 12560
spec 12552 1 12561
mp 735 12562 3646
mp 2244 12563 3646
subst 735 1 127 12564 3646
mp 3007 3646 12565
intro 12566
dne 12567
intro 12568
intro 12569
gen 12570
mp 12532 12549 12571
mp 12527 3646 3646
intro 12573
intro 12574
mp 12530 12572 12575
intro 12576
dne 12577
mp 501 12578 3646
mp 2304 3646 12579
intro 12580
intro 12581
intro 12582
intro 12583
gen 12584
gen 12585
gen 12586
mp 3283 12526 12587
intro 12588
imp 3207 523
imp 523 3207
imp 12591 89
imp 12590 12592
= 59 7225
imp 12594 89
all 12595
imp 12596 89
imp 12597 654
imp 654 12597
imp 12599 89
imp 12598 12600
imp 12601 89
imp 12535 12602
imp 12539 735
imp 735 12539
imp 12605 89
imp 12604 12606
imp 12607 89
imp 3244 12608
all 12609
spec 3256 5 3646
spec 12610 17 12611
spec 12603 1 12612
mp 3260 12613 3646
mp 12590 3646 3646
intro 12615
intro 12616
mp 12593 12614 12617
intro 12618
dne 12619
subst 2339 69 6883 7093 3646
mp 3207 12620 12621
intro 12622
mp 3261 3646 12623
= 1 587
refl 69
law 12626
subst 12625 69 6883 7093 12627
= 70 127
imp 12629 89
all 12630
imp 12631 89
= 70 163
imp 12633 89
all 12634
imp 12635 89
imp 12632 12636
spec 504 1 3646
spec 503 5 12638
spec 12637 17 12639
mp 523 12640 3646
subst 2339 6883 69 12628 12641
intro 12642
mp 3262 12624 12643
intro 12644
intro 12645
gen 12646
gen 12647
gen 12648
mp 3269 12589 12649
intro 12650
* 17 51
spec 53 17 3646
= 59 163
imp 12654 89
all 12655
imp 12656 89
imp 654 3229
imp 523 12658
all 12659
imp 12660 89
imp 3225 12661
imp 12662 89
imp 12663 89
imp 97 12664
imp 12665 89
= 55 127
imp 12667 89
all 12668
imp 12669 89
imp 735 3229
imp 654 12671
all 12672
imp 12673 89
imp 12670 12674
imp 12675 89
imp 12676 89
imp 3225 12677
imp 12678 89
= 59 3075
imp 12680 89
all 12681
imp 12682 89
* 142 51
= 59 12684
imp 12685 89
all 12686
imp 12687 89
imp 12683 12688
imp 12539 12689
imp 12679 12690
= 55 142
imp 12692 89
all 12693
imp 12694 89
imp 606 3229
imp 735 12696
all 12697
imp 12698 89
imp 12695 12699
imp 12700 89
imp 12701 89
imp 12670 12702
imp 12703 89
= 59 12652
imp 12705 89
all 12706
imp 12707 89
imp 3202 12708
imp 3207 12709
imp 12704 12710
all 12711
imp 3183 735
imp 606 12713
all 12714
imp 12715 89
imp 3175 12716
imp 12717 89
imp 12718 89
imp 3179 12719
imp 12720 89
imp 3197 3207
imp 3202 12722
imp 12721 12723
all 12724
all 12725
spec 3214 1 3646
spec 3213 5 12727
spec 12726 51 12728
spec 12712 17 12729
spec 12691 1 12730
spec 3240 1 3646
spec 3239 5 12732
mp 3244 12733 3646
mp 12666 12731 12734
= 2634 70
spec 12655 17 3646
= 1 163
spec 7091 1 7092
refl 70
law 12740
subst 12738 70 2634 12739 12741
mp 12736 12737 12742
intro 12743
mp 12657 12735 12744
mp 3248 12745 3646
subst 2339 12652 17 12653 12746
intro 12747
mp 3249 3646 12748
= 70 142
imp 12750 89
all 12751
imp 12752 89
= 70 2981
imp 12754 89
all 12755
imp 12756 89
imp 12753 12757
spec 503 17 12638
spec 12758 5 12759
mp 654 12760 3646
intro 12761
mp 3250 12749 12762
intro 12763
intro 12764
gen 12765
gen 12766
gen 12767
mp 3257 12651 12768
intro 12769
spec 97 5 3646
mp 3225 3646 12771
spec 97 1 3646
mp 97 3646 12773
spec 3217 1 3646
spec 3216 51 12775
spec 12531 1 3646
mp 654 12777 3646
mp 523 12778 3646
mp 1357 12776 12779
intro 12780
intro 12781
gen 12782
mp 3232 12774 12783
intro 12784
mp 3235 12772 12785
intro 12786
intro 12787
gen 12788
gen 12789
mp 3241 12770 12790
intro 12791
spec 92 5 3646
subst 2304 5 1 3646 12793
intro 12794
gen 12795
gen 12796
mp 3218 12792 12797
intro 12798
= 59 6897
imp 12800 89
all 12801
imp 12802 89
= 59 2135
imp 12804 89
all 12805
imp 12806 89
* 142 352
= 59 12808
imp 12809 89
all 12810
imp 12811 89
* 142 390
= 59 12813
imp 12814 89
all 12815
imp 12816 89
imp 12817 523
imp 12812 12818
all 12819
imp 12820 89
imp 12807 12821
imp 12822 89
imp 12823 89
imp 12803 12824
imp 12825 89
imp 12826 89
all 12827
* 249 313
= 59 12829
imp 12830 89
all 12831
imp 12832 89
imp 12833 2901
all 12834
imp 12835 89
imp 523 12836
imp 12837 89
imp 12838 89
imp 12812 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
spec 3166 12150 3646
spec 12844 12090 12845
= 70 7225
imp 12847 89
all 12848
imp 12849 89
= 493 2135
imp 12851 89
all 12852
imp 12853 89
= 493 6897
imp 12855 89
all 12856
imp 12857 89
mp 12823 3646 3646
intro 12859
intro 12860
mp 12825 3646 12861
intro 12862
dne 12863
mp 12820 3646 3646
intro 12865
intro 12866
mp 12822 12864 12867
intro 12868
dne 12869
spec 12819 17 12870
= 3193 3193
spec 12856 249 3646
refl 3193
law 12874
mp 12872 12873 12875
intro 12876
mp 12858 12871 12877
= 3198 3198
spec 12852 142 3646
refl 3198
law 12881
mp 12879 12880 12882
intro 12883
mp 12854 12878 12884
* 142 249
= 493 12886
imp 12887 89
all 12888
imp 12889 89
= 70 12886
imp 12891 89
all 12892
imp 12893 89
imp 2304 2219
imp 3007 12895
imp 2339 2564
imp 2645 12897
all 12898
spec 2343 17 3646
spec 12899 5 12900
spec 12896 7225 12901
= 493 12813
imp 12903 89
all 12904
imp 12905 89
= 493 12808
imp 12907 89
all 12908
imp 12909 89
= 59 6875
imp 12911 89
all 12912
imp 12913 89
imp 12914 654
imp 12833 12915
= 70 12813
imp 12917 89
all 12918
imp 12919 89
all 12916
imp 12921 89
imp 12920 12922
= 70 12808
imp 12924 89
all 12925
imp 12926 89
imp 12923 89
imp 12928 89
imp 12927 12929
mp 12928 3646 3646
intro 12931
intro 12932
mp 12930 3646 12933
intro 12934
dne 12935
mp 12921 3646 3646
intro 12937
intro 12938
mp 12923 12936 12939
intro 12940
dne 12941
spec 12916 17 12942
mp 12910 12943 3646
mp 12906 12944 3646
mp 497 12902 12945
* 249 390
= 59 12947
imp 12948 89
all 12949
imp 12950 89
* 6927 1
= 12952 2949
imp 12953 89
all 12954
imp 12955 89
imp 2339 12956
= 6980 9260
imp 12958 89
all 12959
imp 12960 89
imp 2339 12961
all 12962
spec 3170 127 3646
spec 12963 1 12964
spec 12957 142 12965
imp 3572 3183
imp 3291 12967
= 2560 390
imp 12969 89
all 12970
imp 12971 89
all 12968
imp 12973 89
imp 12972 12974
= 2560 352
imp 12976 89
all 12977
imp 12978 89
imp 12975 89
imp 12980 89
imp 12979 12981
mp 12980 3646 3646
intro 12983
intro 12984
mp 12982 3646 12985
intro 12986
dne 12987
mp 12973 3646 3646
intro 12989
intro 12990
mp 12975 12988 12991
intro 12992
dne 12993
spec 12968 1 12994
= 6920 12808
imp 12996 89
all 12997
imp 12998 89
imp 12956 2339
imp 2759 13000
imp 12961 2339
imp 3300 13002
all 13003
spec 2522 127 3646
spec 13004 1 13005
spec 13001 390 13006
mp 2300 13007 3646
= 1 2981
refl 493
law 13010
subst 13009 493 5 3646 13011
mp 12927 3646 3646
intro 13013
intro 13014
mp 12930 3646 13015
intro 13016
dne 13017
subst 12833 5 493 13012 13018
mp 12999 13008 13019
mp 3572 12995 13020
= 6920 12813
imp 13022 89
all 13023
imp 13024 89
spec 13001 249 13006
mp 2300 13026 3646
mp 12920 3646 3646
intro 13028
intro 13029
mp 12923 12936 13030
intro 13031
dne 13032
subst 12914 5 493 13012 13033
mp 13025 13027 13034
mp 3183 13021 13035
mp 606 12966 13036
subst 12951 493 5 3646 13037
mp 12894 12946 13038
mp 12890 3646 13039
intro 13040
gen 13041
mp 2303 12885 13042
intro 13043
dne 13044
mp 12850 3646 13045
intro 13046
gen 13047
mp 12828 12846 13048
intro 13049
dne 13050
mp 3207 3646 13051
intro 13052
= 1 3203
= 2389 0
subst 2245 5 0 3646 9502
spec 49 17 3646
subst 13055 0 5 13056 13057
refl 6883
law 13059
subst 13054 6883 0 13058 13060
spec 102 1 3646
subst 2339 0 6883 13061 13062
mp 3207 3646 13063
intro 13064
mp 3480 13053 13065
intro 13066
dne 13067
intro 13068
intro 13069
intro 13070
gen 13071
gen 13072
gen 13073
gen 13074
gen 13075
mp 3215 12799 13076
intro 13077
* 3075 1
= 13079 161
imp 13080 89
all 13081
imp 13082 89
spec 13081 1 3646
* 3075 5
= 13085 1
* 142 163
= 13087 2215
refl 7265
law 13089
subst 13088 70 5 3646 13090
= 1 13087
= 13087 1
subst 13088 70 2634 12739 13090
subst 13093 12134 12109 12174 13094
subst 13092 7265 12109 13095 13090
* 7225 5
= 13097 1
* 17 2389
* 127 12150
= 13100 1
* 2634 127
* 12090 1
* 5 493
= 13103 13104
spec 85 17 12118
spec 13105 127 13106
* 70 127
* 163 142
= 13109 12142
refl 13108
law 13111
subst 13110 70 2634 12739 13112
= 1 13109
spec 6923 1 6924
spec 6965 127 13115
subst 13114 13108 13099 13116 13112
subst 13101 13108 13102 13113 13117
subst 13101 13102 12109 13107 13118
* 127 2981
= 13120 493
refl 7214
law 13122
subst 13121 493 2389 12159 13123
* 127 2215
= 7228 13125
spec 6923 127 6924
spec 13126 1 13127
subst 13098 7214 13099 13124 13128
subst 13098 13099 12109 13119 13129
= 13085 64
refl 2514
law 13132
subst 13131 587 3203 12145 13133
subst 13086 7213 12109 13130 13134
subst 13086 12109 7265 13096 13135
subst 13086 7265 163 13091 13136
mp 2515 13084 13137
intro 13138
mp 13083 3646 13139
intro 13140
gen 13141
mp 2338 3646 13142
intro 13143
dne 13144
intro 13145
gen 13146
gen 13147
gen 13148
mp 3171 13078 13149
intro 13150
= 25 17
imp 13152 89
all 13153
imp 13154 89
= 128 127
imp 13156 89
all 13157
imp 13158 89
imp 606 2901
all 13160
imp 13161 89
imp 523 13162
imp 13163 89
imp 13164 89
imp 735 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 13159 13170
imp 3722 3161
all 13172
spec 3164 5 3646
spec 13173 5 13174
spec 13171 1 13175
spec 107 5 3646
mp 13155 13176 13177
gen 13178
gen 13179
mp 3167 13151 13180
intro 13181
= 25 388
imp 13183 89
all 13184
imp 13185 89
imp 13186 3161
all 13187
all 13188
imp 3164 13189
all 13190
= 25 0
imp 13192 89
all 13193
imp 13194 89
imp 13195 3161
all 13196
all 13197
ind 3164
imp 654 2840
all 13200
imp 13201 89
imp 92 13202
imp 13203 89
imp 13204 89
imp 523 13205
imp 13206 89
spec 3159 1 3646
= 70 17
imp 13209 89
all 13210
imp 13211 89
imp 654 654
imp 523 13213
all 13214
imp 13215 89
imp 13212 13216
imp 13217 89
imp 13218 89
imp 2339 13219
imp 13220 89
spec 2838 5 3646
mp 13195 13222 3646
subst 2245 5 0 13223 9502
spec 2848 1 3646
subst 13221 0 5 13224 13225
mp 13207 13208 13226
intro 13227
intro 13228
gen 13229
gen 13230
mp 13198 13199 13231
imp 2171 5976
= 2866 17
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 661 13238
imp 13239 89
imp 731 13240
imp 13241 89
imp 13233 13242
imp 13243 89
imp 13244 89
all 13245
spec 2899 1 3646
spec 2898 5 13247
imp 3152 89
all 13249
imp 13250 89
imp 3033 89
all 13252
= 25 249
imp 13254 89
all 13255
imp 13256 89
imp 13257 3161
imp 9470 3161
all 13259
spec 13260 1 3646
spec 13258 17 13261
= 7 350
imp 13263 89
all 13264
imp 13265 89
spec 507 1 3646
spec 506 127 13267
= 128 350
imp 13269 89
all 13270
imp 13271 89
imp 868 201
imp 3132 13273
= 389 5
imp 13275 89
all 13276
imp 13277 89
imp 123 13278
imp 1746 13279
all 13280
spec 140 208 3646
spec 13281 17 13282
spec 13274 388 13283
mp 13241 3646 3646
intro 13285
intro 13286
mp 13243 3646 13287
intro 13288
dne 13289
imp 6440 89
= 2 127
imp 13292 89
all 13293
imp 13294 89
spec 3685 17 3686
spec 112 17 3646
mp 13295 13296 13297
subst 206 0 17 3646 3691
mp 2171 3646 13299
intro 13300
mp 13291 13298 13301
mp 731 13290 13302
mp 661 3646 3646
intro 13304
intro 13305
mp 13239 13303 13306
intro 13307
dne 13308
mp 661 13284 13309
mp 13272 13310 3646
mp 13266 13268 13311
mp 602 13262 13312
imp 3183 3017
all 13314
imp 13315 89
imp 735 13316
imp 13317 89
imp 13318 89
imp 606 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
spec 13322 1 3646
= 17 127
imp 1117 13326
+ 2560 127
= 13328 142
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 3074 13333
imp 13334 89
imp 3665 13335
imp 13336 89
imp 13327 13337
imp 13338 89
imp 3183 523
imp 735 13340
all 13341
imp 13342 89
imp 606 13343
imp 13344 89
imp 13345 89
imp 654 13346
imp 13347 89
imp 13348 13321
imp 13339 13349
= 5 142
imp 3299 13351
+ 2760 17
= 13353 249
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
imp 915 13358
imp 13359 89
imp 3652 13360
imp 13361 89
imp 13352 13362
imp 13363 89
imp 3572 523
imp 654 13365
all 13366
imp 13367 89
imp 3183 13368
imp 13369 89
imp 13370 89
imp 523 13371
imp 13372 89
imp 3572 13340
all 13374
imp 13375 89
imp 606 13376
imp 13377 89
imp 13378 89
imp 3183 13379
imp 13380 89
imp 13373 13381
imp 13364 13382
all 13383
imp 3990 3127
+ 3345 17
= 13386 127
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
imp 1387 13391
imp 13392 89
imp 11817 13393
imp 13394 89
imp 13385 13395
imp 13396 89
imp 3291 523
imp 654 13398
all 13399
imp 13400 89
imp 3572 13401
imp 13402 89
imp 13403 89
imp 523 13404
imp 13405 89
imp 3291 2910
all 13407
imp 13408 89
imp 654 13409
imp 13410 89
imp 13411 89
imp 3572 13412
imp 13413 89
imp 13406 13414
imp 13397 13415
all 13416
all 13417
spec 3157 127 3646
spec 13418 17 13419
spec 13384 5 13420
spec 13350 1 13421
mp 3144 13422 3646
mp 3033 13423 3646
mp 3152 13325 13424
intro 13425
mp 13324 3646 13426
intro 13427
gen 13428
mp 13253 13313 13429
intro 13430
dne 13431
mp 13251 3646 13432
intro 13433
gen 13434
mp 13246 13248 13435
intro 13436
dne 13437
mp 3161 3646 13438
intro 13439
subst 13221 0 5 13056 13225
mp 13207 13208 13441
intro 13442
mp 3161 3646 13443
intro 13444
mp 3480 13440 13445
intro 13446
dne 13447
intro 13448
gen 13449
gen 13450
intro 13451
gen 13452
mp 13191 13232 13453
mp 3165 13182 13454
intro 13455
imp 606 13340
all 13457
imp 13458 89
imp 606 13459
imp 13460 89
imp 13461 89
imp 735 13462
imp 13463 89
imp 13464 13321
imp 3183 2901
all 13466
imp 13467 89
imp 523 13468
imp 13469 89
imp 13470 89
imp 606 13471
imp 13472 89
imp 654 13340
all 13474
imp 13475 89
imp 606 13476
imp 13477 89
imp 13478 89
imp 523 13479
imp 13480 89
imp 13473 13481
all 13482
spec 2921 17 3646
spec 13483 127 13484
spec 13465 1 13485
+ 142 2560
= 2959 13487
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
+ 142 9260
+ 249 2760
= 13495 13496
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13348 13464
imp 13503 13504
+ 249 6944
+ 127 3345
= 13506 13507
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 606 13365
all 13515
imp 13516 89
imp 3183 13517
imp 13518 89
imp 13519 89
imp 735 13520
imp 13521 89
imp 13522 13373
imp 13514 13523
all 13524
+ 142 9119
+ 127 5366
= 13526 13527
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 735 13398
all 13535
imp 13536 89
imp 3572 13537
imp 13538 89
imp 13539 89
imp 654 13540
imp 13541 89
imp 13542 13406
imp 13534 13543
all 13544
all 13545
spec 3038 127 3646
spec 13546 5 13547
spec 13525 17 13548
spec 13505 1 13549
imp 1117 2864
+ 2560 5
= 13552 142
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
imp 3084 13557
imp 13558 89
imp 3665 13559
imp 13560 89
imp 13551 13561
imp 13562 89
+ 17 9260
= 13564 13496
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13563 13571
imp 1476 12550
= 2884 249
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
imp 617 13578
imp 13579 89
imp 480 13580
imp 13581 89
imp 13573 13582
imp 13583 89
+ 390 493
= 2937 13585
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 13584 13592
all 13593
spec 3125 17 3646
spec 13594 127 13595
spec 13572 5 13596
mp 3144 13597 3646
mp 13494 13550 13598
mp 3033 13599 3646
mp 3025 13486 13600
intro 13601
intro 13602
gen 13603
gen 13604
gen 13605
gen 13606
mp 3158 13456 13607
intro 13608
imp 2171 206
+ 163 1
= 13611 142
imp 13612 89
imp 3043 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 731 13618
imp 13619 89
imp 13610 13620
imp 13621 89
imp 13622 89
all 13623
= 2850 249
imp 13625 89
imp 661 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 480 13631
imp 13632 89
imp 3061 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
spec 3069 17 3646
spec 13638 5 13639
+ 249 2215
= 2982 13641
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
spec 13646 1 3646
+ 5 70
* 17 0
+ 127 13651
= 13650 13652
spec 3117 0 3646
= 2937 1
+ 163 17
= 13656 1
* 127 0
+ 142 13658
= 1 13659
= 13659 1
= 13659 143
mul0 17
law 13663
refl 13652
law 13665
subst 13662 13651 0 13664 13666
subst 13661 9599 127 9637 13667
subst 13660 13652 127 13668 13666
= 5 127
imp 2171 13670
+ 493 17
= 13672 142
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 970 13677
imp 13678 89
imp 731 13679
imp 13680 89
imp 13671 13681
imp 13682 89
= 162 249
imp 13684 89
imp 3084 13685
imp 13686 89
imp 13687 89
all 13688
imp 13689 89
imp 598 13690
imp 13691 89
imp 2258 13692
imp 13693 89
imp 2257 12550
+ 2215 5
= 13696 249
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 3043 13701
imp 13702 89
imp 598 13703
imp 13704 89
imp 13695 13705
imp 13706 89
imp 13707 13612
imp 13694 13708
= 7 390
imp 13710 89
all 13711
imp 13712 89
+ 6927 1
= 13714 390
imp 13715 89
imp 13713 13716
imp 13717 89
imp 13718 89
all 13719
imp 13720 89
imp 3665 13721
imp 13722 89
imp 2778 13723
imp 13724 89
imp 1117 9679
= 13552 390
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
imp 3084 13731
imp 13732 89
imp 3665 13733
imp 13734 89
imp 13726 13735
imp 13736 89
imp 13737 3086
imp 13725 13738
all 13739
= 3044 352
imp 13741 89
imp 3043 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
imp 731 13747
imp 13748 89
imp 2172 13749
imp 13750 89
imp 2171 3573
= 2866 352
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
imp 661 13757
imp 13758 89
imp 731 13759
imp 13760 89
imp 13752 13761
imp 13762 89
= 2850 390
imp 13763 13764
imp 13751 13765
all 13766
all 13767
spec 3113 127 3646
spec 13768 17 13769
spec 13740 1 13770
spec 13709 5 13771
mp 13622 13772 3646
mp 13683 13773 3646
subst 13657 127 13652 13669 13774
+ 2634 5
= 1 13656
= 13656 42
refl 2884
law 13779
subst 13778 70 2634 12739 13780
subst 13777 2884 13776 13781 13780
+ 5 2634
= 25 42
spec 15 5 3646
spec 13784 2634 13785
= 2937 25
refl 13650
law 13788
subst 13787 70 2634 12739 13789
subst 13655 13783 13776 13786 13790
subst 13655 13776 2884 13782 13791
subst 13655 2884 13652 13775 13792
mp 13653 13654 13793
intro 13794
mp 3119 13649 13795
intro 13796
mp 13648 3646 13797
intro 13798
gen 13799
mp 13624 13640 13800
intro 13801
dne 13802
intro 13803
gen 13804
gen 13805
gen 13806
mp 3126 13609 13807
intro 13808
+ 3075 1
= 13810 249
imp 13811 89
imp 3084 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
imp 598 13817
imp 13818 89
imp 2619 13819
imp 13820 89
imp 13707 3048
imp 13821 13822
imp 598 13823
imp 13737 3089
imp 13725 13825
imp 3665 13826
all 13827
imp 13764 89
imp 661 13829
imp 13830 89
imp 13763 13831
imp 13751 13832
imp 731 13833
all 13834
all 13835
spec 3107 127 3646
spec 13836 17 13837
spec 13828 5 13838
spec 13824 1 13839
mp 731 13840 13302
mp 3055 13841 3646
mp 2877 13842 3646
mp 2851 3646 3646
intro 13844
intro 13845
mp 2853 13843 13846
intro 13847
dne 13848
mp 2851 3646 13849
intro 13850
= 683 1
mp 2865 3646 3646
intro 13853
intro 13854
mp 2876 3646 13855
intro 13856
dne 13857
mp 2171 13858 3646
spec 3 1 3646
= 683 13
= 587 1
* 0 5
spec 49 5 3646
= 587 2634
subst 13865 17 0 3646 12627
subst 13862 13863 0 13864 13866
refl 2850
law 13868
subst 13861 69 0 13867 13869
subst 13852 2 1 13860 13870
subst 13852 1 127 13859 13871
mp 2851 3646 13872
intro 13873
mp 2214 13851 13874
intro 13875
dne 13876
intro 13877
intro 13878
gen 13879
gen 13880
gen 13881
gen 13882
mp 3114 13809 13883
intro 13884
mp 3052 3646 3646
intro 13886
intro 13887
mp 3054 3646 13888
intro 13889
dne 13890
mp 731 13891 3646
= 683 142
imp 13893 89
imp 3132 13894
imp 13895 89
= 3133 249
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
imp 3132 13901
imp 13902 89
imp 3074 13898
imp 13904 89
+ 3402 1
= 13906 390
imp 13907 89
imp 13713 13908
imp 13909 89
imp 3127 89
imp 9677 13911
+ 3075 5
= 13913 249
imp 13914 89
imp 749 13915
imp 13916 89
= 389 390
imp 13918 89
all 13919
imp 13920 89
+ 3402 17
= 13922 390
imp 13923 89
imp 13921 13924
imp 13925 89
+ 2949 1
= 13927 390
imp 13928 89
imp 13713 13929
imp 13930 89
= 142 5
imp 13932 3091
imp 13933 89
imp 13931 13934
imp 13926 13935
= 351 352
imp 13937 89
all 13938
imp 13939 89
+ 3443 127
= 13941 352
imp 13942 89
imp 13940 13943
imp 13944 89
= 7 352
imp 13946 89
all 13947
imp 13948 89
+ 9260 1
= 13950 352
imp 13951 89
imp 13949 13952
imp 13953 89
= 249 5
imp 9677 89
imp 13955 13956
imp 13957 89
imp 13954 13958
imp 13945 13959
all 13960
= 389 313
imp 13962 89
all 13963
imp 13964 89
+ 10012 17
= 13966 313
imp 13967 89
imp 13965 13968
imp 13969 89
= 7 313
imp 13971 89
all 13972
imp 13973 89
+ 6944 1
= 13975 313
imp 13976 89
imp 13974 13977
imp 13978 89
= 390 5
imp 13980 3091
imp 13981 89
imp 13979 13982
imp 13970 13983
all 13984
all 13985
= 389 342
imp 13987 89
all 13988
imp 13989 89
+ 6997 17
= 13991 342
imp 13992 89
imp 13990 13993
imp 13994 89
= 7 342
imp 13996 89
all 13997
imp 13998 89
+ 9119 1
= 14000 342
imp 14001 89
imp 13999 14002
imp 14003 89
imp 14004 3093
imp 13995 14005
all 14006
all 14007
all 14008
= 3076 268
imp 14010 89
imp 3074 14011
imp 14012 89
= 3085 268
imp 14014 89
imp 3084 14015
imp 14016 89
imp 14017 3093
imp 14013 14018
all 14019
all 14020
all 14021
all 14022
spec 3100 249 3646
spec 14023 142 14024
spec 14009 127 14025
spec 13986 5 14026
spec 13961 1 14027
spec 13936 17 14028
mp 13917 14029 3646
mp 13905 14030 3646
mp 3127 3646 3646
intro 14032
intro 14033
mp 13912 14031 14034
intro 14035
dne 14036
subst 13910 5 17 14037 3646
intro 14038
mp 3074 3646 3646
mp 13897 14040 3646
intro 14041
mp 13905 14039 14042
mp 3080 3646 14043
intro 14044
gen 14045
mp 13899 3646 14046
intro 14047
dne 14048
intro 14049
mp 13900 3646 3646
intro 14051
intro 14052
mp 13902 3646 14053
intro 14054
dne 14055
mp 13900 14050 14056
intro 14057
mp 3132 3646 3646
intro 14059
intro 14060
mp 13902 3646 14061
intro 14062
dne 14063
mp 3132 14058 14064
intro 14065
imp 2257 13351
imp 598 13903
imp 14068 89
imp 14067 14069
mp 14068 3646 3646
intro 14071
intro 14072
mp 14070 3646 14073
intro 14074
dne 14075
mp 598 14076 3646
mp 13903 14066 14077
intro 14078
mp 3045 3646 3646
intro 14080
intro 14081
mp 3047 3646 14082
intro 14083
dne 14084
mp 3045 14079 14085
intro 14086
mp 3043 3646 3646
intro 14088
intro 14089
mp 3047 3646 14090
intro 14091
dne 14092
mp 3043 14087 14093
intro 14094
mp 3048 14095 3646
mp 13896 3646 14096
intro 14097
gen 14098
mp 3050 13892 14099
intro 14100
dne 14101
intro 14102
intro 14103
intro 14104
gen 14105
gen 14106
gen 14107
gen 14108
mp 3108 13885 14109
intro 14110
= 249 208
imp 14112 89
all 14113
spec 576 142 3646
= 471 388
imp 14116 89
all 14117
imp 14118 89
= 471 350
imp 14120 89
all 14121
imp 14122 89
= 351 5
imp 14124 89
all 14125
imp 14126 89
imp 14127 484
imp 14123 14128
spec 3674 183 3675
spec 14129 142 14130
imp 112 475
spec 190 0 3646
spec 14132 17 14133
mp 13295 14134 13297
mp 14119 14131 14135
intro 14040
intro 14137
mp 3079 3646 14138
intro 14139
dne 14140
mp 3074 14136 14141
mp 3665 14115 14142
= 142 17
imp 2816 89
imp 14144 14145
imp 14146 89
= 351 6
imp 14148 89
all 14149
imp 14150 89
* 208 142
+ 14152 127
= 14153 390
imp 14154 89
imp 14151 14155
imp 14156 89
* 208 17
+ 14158 5
= 14159 390
imp 14160 89
imp 188 14161
imp 14162 89
= 128 249
imp 14164 89
all 14165
imp 14166 89
= 2613 127
imp 14168 89
all 14169
imp 14170 89
= 8 390
imp 14172 89
all 14173
imp 14174 89
= 249 1
imp 14175 14176
imp 3669 14177
spec 229 142 3646
spec 14178 17 14179
= 389 183
imp 14181 89
all 14182
imp 14183 89
* 6 127
+ 14185 17
= 14186 352
+ 58 142
= 14188 352
imp 14189 602
imp 14187 14190
imp 14184 14191
+ 288 127
= 14193 313
+ 1418 249
= 14195 313
imp 14196 219
imp 14194 14197
imp 1921 14198
all 14199
+ 3634 142
= 14201 342
= 820 342
imp 14203 219
imp 14202 14204
imp 1587 14205
all 14206
all 14207
= 802 268
= 805 268
imp 14210 219
imp 14209 14211
imp 800 14212
all 14213
all 14214
all 14215
= 802 1050
= 805 1050
imp 14218 219
imp 14217 14219
imp 800 14220
all 14221
all 14222
all 14223
all 14224
spec 814 390 3646
spec 14225 1 14226
spec 14216 5 14227
spec 14208 127 14228
spec 14200 17 14229
spec 14192 142 14230
mp 188 14231 3646
mp 14160 14232 3646
mp 14154 14233 3646
mp 14171 14180 14234
= 312 183
imp 14236 89
all 14237
imp 14238 89
* 6 249
+ 14240 142
= 14241 352
+ 58 17
= 14243 352
imp 14244 14175
imp 14242 14245
imp 14239 14246
= 5431 388
imp 14248 89
all 14249
imp 14250 89
+ 288 249
= 14252 313
+ 1418 127
= 14254 313
imp 14255 219
imp 14253 14256
imp 14251 14257
all 14258
= 1112 350
imp 14260 89
all 14261
imp 14262 89
+ 3634 390
= 14264 342
imp 14265 14204
imp 14263 14266
all 14267
all 14268
spec 14216 127 14227
spec 14269 5 14270
spec 14259 142 14271
spec 14247 17 14272
mp 14151 14273 3646
mp 14154 14274 3646
mp 14160 14275 3646
mp 14167 14235 14276
mp 14144 3646 14277
+ 14152 5
= 14153 14279
= 9626 42
imp 14281 14144
= 8321 13
imp 14283 13955
all 14284
spec 46 127 3646
spec 14285 5 14286
spec 14282 14152 14287
= 14241 1
= 352 1
= 14186 14243
subst 9679 142 17 14277 9681
refl 14159
law 14293
subst 14291 17 142 14292 14294
= 1 14186
subst 14296 14159 390 3646 14294
subst 14290 14159 14279 14295 14297
subst 14289 390 14279 14298 3646
mp 14280 14288 14299
mp 2816 14278 14300
intro 14301
intro 14302
mp 14160 3646 3646
intro 14304
intro 14305
mp 14162 3646 14306
intro 14307
dne 14308
mp 14160 14303 14309
intro 14310
mp 188 3646 3646
intro 14312
intro 14313
mp 14162 3646 14314
intro 14315
dne 14316
mp 188 14311 14317
intro 14318
+ 2389 17
= 14320 352
imp 14321 89
imp 13278 14322
imp 14323 89
subst 14324 249 208 3646 3646
mp 14163 14319 14325
intro 14326
mp 14154 3646 3646
intro 14328
intro 14329
mp 14156 3646 14330
intro 14331
dne 14332
mp 14154 14327 14333
intro 14334
mp 14151 3646 3646
intro 14336
intro 14337
mp 14156 3646 14338
intro 14339
dne 14340
mp 14151 14335 14341
intro 14342
* 1 249
+ 14344 142
= 14345 352
imp 14346 89
imp 5897 14347
imp 14348 89
subst 14349 249 208 3646 3646
mp 14157 14343 14350
mp 14147 3646 14351
intro 14352
gen 14353
mp 14114 14143 14354
intro 14355
dne 14356
intro 14357
intro 14358
gen 14359
gen 14360
gen 14361
gen 14362
gen 14363
gen 14364
mp 3101 14111 14365
intro 14366
= 2850 142
imp 14368 89
imp 661 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 484 14377
spec 2862 5 3646
spec 14378 1 14379
spec 3685 1 3686
spec 112 1 3646
mp 112 14381 14382
subst 206 0 1 3646 3691
mp 206 3646 14384
intro 14385
mp 3654 14383 14386
mp 484 14380 14387
imp 13624 89
imp 2257 206
imp 3089 89
all 14391
imp 14392 89
imp 598 14393
imp 14394 89
imp 14390 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
spec 14398 5 3646
imp 3048 13821
imp 3089 13725
all 14403
imp 13831 13751
all 14405
all 14406
spec 3059 127 3646
spec 14407 17 14408
spec 14404 5 14409
spec 14402 1 14410
mp 2854 14411 3646
mp 3055 14401 14412
intro 14413
mp 14400 3646 14414
intro 14415
gen 14416
mp 2856 3646 14417
intro 14418
dne 14419
mp 14389 3646 14420
intro 14421
gen 14422
mp 2859 14388 14423
intro 14424
dne 14425
mp 3068 3646 14426
intro 14427
imp 206 246
* 5 0
+ 14430 1
= 14431 17
imp 14432 89
imp 617 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
imp 484 14438
imp 14439 89
imp 14429 14440
imp 14441 89
spec 3066 0 3646
intro 3691
mp 14429 3646 14444
spec 3655 1 3656
mp 484 14446 3646
subst 5976 1 0 3646 6536
mp 3653 14447 14448
intro 14449
dne 14450
intro 14451
mp 14439 14445 14452
intro 14453
mp 14442 14443 14454
intro 14455
mp 3068 3646 14456
intro 14457
mp 207 14428 14458
intro 14459
dne 14460
gen 14461
gen 14462
mp 3070 14367 14463
intro 14464
= 471 183
imp 14466 89
all 14467
imp 14468 89
imp 201 484
imp 14469 14470
spec 3674 208 3675
spec 14471 17 14472
spec 14132 1 14133
mp 112 14474 14382
mp 475 14473 14475
mp 2853 3646 13306
intro 14477
dne 14478
mp 661 14476 14479
mp 731 6441 14480
mp 6440 14481 6525
intro 14482
dne 14483
intro 14484
mp 2172 3646 14485
spec 3049 1 3646
mp 2854 14487 3646
intro 14488
intro 14489
mp 3052 14486 14490
intro 14491
intro 14492
gen 14493
gen 14494
gen 14495
gen 14496
mp 3060 14465 14497
intro 14498
+ 127 69
+ 0 70
= 14500 14501
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
spec 2947 1 3646
spec 2946 5 14509
+ 142 69
= 14511 14501
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
+ 142 70
= 14500 14519
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
+ 142 163
+ 249 493
= 14527 14528
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
+ 249 163
+ 17 493
= 14536 14537
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
= 14527 14537
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 14544 14551
imp 14535 14552
+ 249 2981
= 14554 2992
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
= 14554 2983
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 2990 14568
imp 14561 14569
all 14570
spec 2979 1 3646
spec 2978 5 14572
spec 14571 17 14573
spec 14553 0 14574
+ 127 70
= 14511 14576
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
all 14581
imp 14582 89
= 2937 14528
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14544 14590
spec 3002 1 3646
spec 3001 17 14592
spec 14591 5 14593
= 70 249
imp 14595 89
all 14596
imp 14597 89
+ 249 9260
+ 17 2760
= 14599 14600
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
imp 14607 14544
imp 14598 14608
= 493 390
imp 14610 89
all 14611
imp 14612 89
+ 127 6944
+ 17 3345
= 14614 14615
imp 14616 89
all 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 14622 2990
imp 14613 14623
all 14624
spec 3012 1 3646
spec 3011 127 14626
spec 14625 17 14627
spec 14609 5 14628
mp 3022 3646 3646
intro 14630
intro 14631
mp 3024 3646 14632
intro 14633
dne 14634
mp 735 3646 3646
intro 14636
intro 14637
mp 3021 14635 14638
intro 14639
dne 14640
mp 735 14629 14641
mp 2958 14642 3646
mp 14583 14594 14643
mp 14526 14575 14644
spec 3015 1 3646
spec 3014 17 14646
mp 654 3646 3646
intro 14648
intro 14649
mp 3024 3646 14650
intro 14651
dne 14652
mp 654 14647 14653
mp 14518 14645 14654
mp 14508 14510 14655
mp 523 3646 14656
mp 735 3646 14641
imp 3183 654
imp 606 14659
all 14660
imp 14661 89
imp 14598 14662
imp 14663 89
imp 14664 89
imp 12753 14665
mp 14664 3646 3646
intro 14667
intro 14668
mp 14666 3646 14669
intro 14670
dne 14671
mp 14661 3646 3646
intro 14673
intro 14674
mp 14663 14672 14675
intro 14676
dne 14677
spec 14660 1 14678
+ 249 69
= 14680 14501
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
spec 2946 127 14509
= 14680 14519
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
all 14693
imp 14694 89
+ 390 163
= 14696 14528
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
all 14701
imp 14702 89
= 14696 14537
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 14544 14710
imp 14703 14711
+ 352 2981
= 14713 2992
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
= 14713 2983
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 2990 14727
imp 14720 14728
all 14729
spec 2978 127 14572
spec 14730 17 14731
spec 14712 0 14732
+ 249 70
= 14511 14734
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
spec 14591 127 14593
= 70 390
imp 14743 89
all 14744
imp 14745 89
= 13506 14615
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
imp 14753 14544
imp 14746 14754
= 493 352
imp 14756 89
all 14757
imp 14758 89
+ 127 9119
+ 17 5366
= 14760 14761
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 2990
imp 14759 14769
all 14770
spec 3011 142 14626
spec 14771 17 14772
spec 14755 127 14773
mp 606 14774 3646
+ 142 2760
= 14599 14776
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
+ 390 6944
= 14784 14615
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
+ 17 6944
+ 390 3345
= 14792 14793
imp 14794 89
all 14795
imp 14796 89
imp 14797 89
all 14798
imp 14799 89
imp 14791 14800
+ 17 9119
= 14802 13527
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 14768 14809
all 14810
spec 3002 142 3646
spec 14811 127 14812
spec 14801 17 14813
mp 14783 14814 3646
mp 13503 14775 14815
mp 14741 14742 14816
mp 14695 14733 14817
mp 654 14647 3646
mp 14518 14818 14819
mp 14687 14688 14820
mp 735 14679 14821
mp 606 14822 3646
intro 14823
intro 14824
gen 14825
mp 3027 14658 14826
intro 14827
mp 3030 14657 14828
intro 14829
intro 14830
intro 14831
gen 14832
gen 14833
gen 14834
gen 14835
mp 3039 14499 14836
intro 14837
+ 0 2215
= 2982 14839
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
+ 17 13658
= 14847 2938
imp 14848 89
all 14849
imp 14850 89
spec 14844 0 3646
+ 5 13651
= 14853 14501
spec 14849 1 3646
= 14847 1
= 163 1
+ 0 163
= 1 14858
= 14858 1
+ 0 2634
spec 3 2634 3646
= 14858 2
refl 14501
law 14864
subst 14863 70 2634 12739 14865
subst 14860 14861 2634 14862 14866
subst 14859 14501 2634 14867 14865
subst 14857 2634 14501 14868 12739
subst 12738 70 5 3646 12741
subst 3090 70 14501 14869 14870
+ 5 0
add0 5
law 14873
= 14847 25
refl 14853
law 14876
subst 14875 13651 0 13664 14877
subst 14856 14872 5 14874 14878
subst 14856 5 14501 14871 14879
mp 14854 14855 14880
intro 14881
mp 14851 14852 14882
intro 14883
mp 14846 3646 14884
intro 14885
gen 14886
mp 2338 3646 14887
intro 14888
dne 14889
intro 14890
gen 14891
gen 14892
mp 3016 14838 14893
intro 14894
+ 127 2760
= 13495 14896
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
+ 142 3345
= 13506 14904
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
+ 390 9119
+ 249 5366
= 14912 14913
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
* 352 587
+ 249 14921
= 14922 14904
imp 14923 89
all 14924
imp 14925 89
spec 14918 69 3646
* 390 69
+ 142 14928
+ 127 6981
= 14929 14930
spec 14924 70 3646
= 14922 1
* 6971 5
+ 142 14934
* 9228 17
+ 249 14936
= 14937 1
+ 249 6971
= 14939 1
= 13495 1
+ 127 6980
* 9228 5
+ 142 14943
= 14944 1
* 1 6959
+ 14946 127
* 352 163
+ 142 14948
= 1 14949
= 14949 1
+ 127 14946
spec 9627 14946 9628
= 14949 143
= 14948 1
* 390 2634
* 352 12090
= 14957 1
* 1 6971
* 5 9228
= 14960 59
refl 14959
law 14962
subst 14961 6971 6959 9233 14963
* 6933 17
* 2102 1
* 5 3345
= 14966 14967
spec 85 390 12118
spec 14968 17 14969
* 2760 17
* 6944 127
= 14972 2389
spec 9231 1 9232
refl 14971
law 14975
subst 14973 2760 6933 14974 14976
= 1 14972
spec 9244 1 9245
spec 6947 17 14979
subst 14978 14971 14956 14980 14976
subst 14958 14971 14965 14977 14981
subst 14958 14965 14959 14970 14982
subst 14958 14959 14946 14964 14983
= 14948 3345
refl 6981
law 14986
subst 14985 70 2634 12739 14987
subst 14955 14956 14946 14984 14988
refl 14930
law 14990
subst 14954 6981 14946 14989 14991
subst 14951 14952 14947 14953 14992
subst 14950 14930 14947 14993 14991
= 14944 143
= 14943 1
* 9043 5
= 14997 1
* 17 6933
* 127 2102
= 15000 1
* 2634 390
spec 13105 390 13106
* 70 390
* 163 352
= 15005 9087
refl 15004
law 15007
subst 15006 70 2634 12739 15008
= 1 15005
spec 6965 390 13115
subst 15010 15004 14999 15011 15008
subst 15001 15004 15002 15009 15012
subst 15001 15002 14946 15003 15013
* 127 6944
= 15015 493
refl 6961
law 15017
subst 15016 2760 6933 14974 15018
spec 9224 1 9225
subst 14998 6961 14999 15019 15020
subst 14998 14999 14946 15014 15021
= 14943 64
refl 6980
law 15024
subst 15023 6971 6959 9233 15025
subst 14996 6960 14946 15022 15026
refl 14942
law 15028
subst 14995 6980 14946 15027 15029
subst 14945 14952 14947 14953 15030
subst 14945 14947 14930 14994 15031
+ 142 64
= 13495 15033
= 1 9228
refl 6971
law 15036
subst 15035 6971 249 3646 15037
refl 2951
law 15039
subst 15034 249 6971 15038 15040
subst 14941 14942 14930 15032 15041
subst 14940 2951 14930 15042 3646
+ 249 2634
= 14937 15044
refl 14935
law 15046
subst 15045 6971 249 3646 15047
subst 14938 2950 14930 15043 15048
+ 9036 142
= 1 14937
+ 142 9036
= 2613 8321
spec 15 142 3646
spec 15053 9036 15054
= 14937 2613
= 14936 1
* 6959 5
* 9043 17
= 15059 1
* 17 2345
* 127 6903
= 15062 1
= 1 6862
spec 7266 390 7267
subst 15064 6859 15061 15065 9163
subst 15063 6859 9159 9164 15066
subst 15063 9159 9036 9160 15067
* 17 9260
* 127 6995
= 15070 493
refl 15069
law 15072
subst 15071 9260 2345 9265 15073
spec 9224 5 9225
subst 15060 15069 15061 15074 15075
subst 15060 15061 9036 15068 15076
= 14936 2634
refl 14934
law 15079
subst 15078 6971 6959 9233 15080
subst 15057 15058 9036 15077 15081
subst 15056 14934 9036 15082 15047
subst 14938 15052 15050 15055 15083
subst 15051 14935 15050 15084 15047
= 14922 2613
= 14921 1
= 14921 3345
refl 14928
law 15089
subst 15088 69 6883 7093 15090
subst 15087 9199 9036 9340 15091
refl 14929
law 15093
subst 15086 14928 9036 15092 15094
subst 14933 15052 15050 15055 15095
subst 14933 15050 14935 15085 15096
subst 14933 14935 14930 15049 15097
mp 14931 14932 15098
intro 15099
mp 14926 14927 15100
intro 15101
mp 14920 3646 15102
intro 15103
gen 15104
mp 2954 3646 15105
intro 15106
dne 15107
mp 14911 3646 15108
intro 15109
gen 15110
mp 2957 3646 15111
intro 15112
dne 15113
mp 14903 3646 15114
intro 15115
gen 15116
mp 3006 3646 15117
intro 15118
dne 15119
intro 15120
intro 15121
gen 15122
gen 15123
gen 15124
gen 15125
mp 3013 14895 15126
intro 15127
spec 13501 1 3646
= 2983 2982
spec 13489 5 3646
+ 142 6927
= 1 15132
refl 2982
law 15134
subst 15133 2982 2983 3646 15135
mp 15130 15131 15136
intro 15137
mp 13491 15129 15138
intro 15139
mp 13503 3646 15140
intro 15141
gen 15142
mp 2986 3646 15143
intro 15144
dne 15145
mp 13494 3646 15146
intro 15147
gen 15148
mp 2989 3646 15149
intro 15150
dne 15151
intro 15152
gen 15153
gen 15154
gen 15155
mp 3003 15128 15156
intro 15157
= 14599 14896
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
= 14784 14904
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
+ 352 9119
= 15173 14913
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
+ 313 3974
+ 390 9069
= 15181 15182
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
* 313 148
+ 352 15190
= 15191 14913
imp 15192 89
all 15193
imp 15194 89
spec 15187 150 3646
* 352 150
+ 390 15197
* 352 25
+ 142 15199
= 15198 15200
spec 15193 25 3646
= 15191 1
+ 390 9228
+ 15204 6944
* 313 142
+ 352 15206
+ 15207 7014
= 15208 1
+ 249 6995
+ 15210 6944
+ 390 6997
+ 15212 7014
= 15213 1
+ 13506 6995
+ 390 7014
+ 15216 6997
= 15217 1
+ 14904 6995
+ 249 9119
+ 15220 6997
= 15221 1
+ 6903 142
+ 9087 15223
* 313 150
+ 249 15225
= 1 15226
= 15226 1
+ 9087 6903
+ 142 15229
+ 2259 6906
+ 249 15231
= 15232 1
+ 142 6903
+ 9087 15234
+ 249 6906
+ 2259 15236
+ 2259 1
= 15237 15238
spec 15053 6903 15054
refl 15235
law 15241
subst 15239 15234 15223 15240 15242
+ 249 15238
+ 2259 2613
= 15244 15245
spec 8256 9087 8257
spec 15246 6903 15247
subst 15233 15235 15224 15243 15248
= 15226 2613
= 15225 1
* 352 42
+ 5 127
* 313 15253
= 15254 1
+ 3345 6995
+ 9119 6997
= 15257 1
+ 9087 6995
+ 2259 6997
= 15260 15238
refl 15259
law 15262
subst 15261 6995 6903 7002 15263
= 15257 7318
spec 7000 1 7001
refl 15256
law 15267
subst 15265 3345 9087 15266 15268
subst 15258 15259 15229 15264 15269
* 313 8
+ 9119 5366
= 15271 15272
* 342 8
+ 3974 9069
= 15274 15275
all 15276
spec 74 352 3646
spec 15277 1 15278
spec 15273 17 15279
subst 15255 15256 15229 15270 15280
= 15225 5366
spec 9591 1 9592
refl 15199
law 15284
subst 15282 25 42 15283 15285
subst 15251 15252 15229 15281 15286
refl 15200
law 15288
subst 15250 15199 15229 15287 15289
subst 15228 15230 15224 15249 15290
subst 15227 15200 15224 15291 15289
+ 9087 142
+ 15293 6903
+ 2259 249
+ 15295 6906
= 15296 1
+ 15295 1
= 15298 15245
+ 9113 5
+ 15300 1
+ 9113 8
= 15301 15302
all 15303
spec 23 9087 3646
spec 15304 142 15305
spec 15299 6903 15306
subst 15297 15235 15224 15243 15307
+ 15293 6995
+ 15295 6997
= 15310 15298
refl 15309
law 15312
subst 15311 6995 6903 7002 15313
= 15221 7318
= 15220 1
+ 142 9087
spec 15053 9087 15054
= 15220 2613
refl 14904
law 15320
subst 15319 3345 9087 15266 15321
subst 15316 15317 15293 15318 15322
refl 15219
law 15324
subst 15315 14904 15293 15323 15325
subst 15222 15309 15294 15314 15326
subst 15222 15294 15224 15308 15327
subst 15222 15224 15200 15292 15328
= 15217 7318
refl 15215
law 15331
subst 15330 13506 14904 3646 15332
subst 15218 15219 15200 15329 15333
+ 6903 249
+ 2102 15335
= 1 15217
+ 2102 249
+ 15338 6903
+ 7007 390
+ 15340 6906
= 15341 1
+ 249 6903
+ 2102 15343
+ 390 6906
+ 7007 15345
+ 7007 1
= 15346 15347
+ 1 390
= 1119 15349
spec 15 249 3646
spec 15350 6903 15351
refl 15344
law 15353
subst 15348 15343 15335 15352 15354
+ 15340 1
+ 7007 1119
= 15356 15357
+ 9078 5
+ 15359 1
+ 9078 8
= 15360 15361
all 15362
spec 23 2102 3646
spec 15363 249 15364
spec 15358 6903 15365
subst 15342 15344 15336 15355 15366
+ 15338 6995
+ 15340 6997
= 15369 15356
refl 15368
law 15371
subst 15370 6995 6903 7002 15372
= 15216 1
+ 249 2102
spec 15350 2102 15351
= 15216 1119
refl 13506
law 15378
subst 15377 6944 2102 7017 15379
subst 15374 15375 15338 15376 15380
subst 15330 13506 15338 15381 15332
subst 15218 15368 15339 15373 15382
subst 15218 15339 15336 15367 15383
subst 15337 15215 15336 15384 15332
+ 15335 2102
+ 6906 390
+ 15387 7007
= 15388 1
+ 6903 15338
+ 6906 15347
+ 6906 1
+ 7007 15392
= 15391 15393
* 142 342
+ 15395 8
+ 15395 1
+ 5 15397
= 15396 15398
all 15399
spec 34 6903 3646
spec 15400 2102 15401
spec 15394 249 15402
+ 6903 15375
+ 390 7007
+ 6906 15405
= 15406 15392
refl 15404
law 15408
subst 15407 15375 15338 15376 15409
+ 15387 1
+ 6906 1119
= 15411 15412
+ 15395 5
+ 15414 1
= 15415 15396
all 15416
spec 23 6903 3646
spec 15417 249 15418
spec 15413 2102 15419
subst 15389 15404 15390 15410 15420
subst 15389 15390 15336 15403 15421
+ 15335 6944
+ 15387 7014
= 15424 15411
refl 15423
law 15426
subst 15425 6944 2102 7017 15427
+ 1 7014
= 15213 15429
= 15212 1
= 15212 1119
refl 15210
law 15433
subst 15432 6995 6903 7002 15434
subst 15431 15343 15335 15352 15435
refl 15211
law 15437
subst 15430 15210 15335 15436 15438
subst 15214 15423 15386 15428 15439
subst 15214 15386 15336 15422 15440
subst 15214 15336 15215 15385 15441
subst 15214 15215 15200 15334 15442
= 15208 15429
refl 15205
law 15445
subst 15444 15204 15210 3646 15446
subst 15209 15211 15200 15443 15447
+ 9043 390
+ 2102 15449
= 1 15208
+ 15449 2102
* 142 313
+ 15453 352
+ 15454 7007
= 15455 1
+ 2102 390
+ 9043 15457
+ 15453 15347
+ 15453 1
+ 7007 15460
= 15459 15461
* 249 342
+ 15463 8
+ 15463 1
+ 5 15465
= 15464 15466
all 15467
spec 34 9043 3646
spec 15468 2102 15469
spec 15462 390 15470
+ 390 2102
+ 9043 15472
+ 352 7007
+ 15453 15474
= 15475 15460
+ 1 352
= 3301 15477
spec 15 390 3646
spec 15478 2102 15479
refl 15473
law 15481
subst 15476 15472 15457 15480 15482
+ 15454 1
+ 15453 3301
= 15484 15485
+ 15463 5
+ 15487 1
= 15488 15464
all 15489
spec 23 9043 3646
spec 15490 390 15491
spec 15486 2102 15492
subst 15456 15473 15458 15483 15493
subst 15456 15458 15450 15471 15494
+ 15449 6944
+ 15454 7014
= 15497 15484
refl 15496
law 15499
subst 15498 6944 2102 7017 15500
= 15207 1
+ 390 9043
spec 15478 9043 15479
= 15207 3301
spec 7000 127 7001
refl 15204
law 15507
subst 15505 9228 9043 15506 15508
subst 15502 15503 15449 15504 15509
subst 15444 15204 15449 15510 15446
subst 15209 15496 15452 15501 15511
subst 15209 15452 15450 15495 15512
subst 15451 15205 15450 15513 15446
+ 2102 9043
+ 390 15515
+ 7007 15453
+ 352 15517
= 15518 1
+ 2102 15503
+ 352 15453
+ 7007 15521
= 15522 15347
refl 15520
law 15524
subst 15523 15503 15449 15504 15525
+ 352 15347
+ 7007 3301
= 15527 15528
+ 313 8
+ 5 3845
= 15530 15531
all 15532
spec 34 390 3646
spec 15533 2102 15534
spec 15529 9043 15535
subst 15519 15520 15450 15526 15536
= 15191 3301
= 15190 1
* 352 15253
+ 17 142
* 313 15541
= 15542 1
+ 6944 9228
+ 7014 15206
= 15545 1
+ 2102 9228
+ 7007 15206
= 15548 15347
refl 15547
law 15550
subst 15549 9228 9043 15506 15551
+ 1 15206
= 15545 15553
refl 15544
law 15555
subst 15554 6944 2102 7017 15556
subst 15546 15547 15515 15552 15557
* 313 25
+ 7014 5366
= 15559 15560
spec 15277 5 15278
spec 15561 127 15562
subst 15543 15544 15515 15558 15563
= 15190 5366
spec 9627 5 9628
refl 15197
law 15567
subst 15565 150 15253 15566 15568
subst 15539 15540 15515 15564 15569
refl 15198
law 15571
subst 15538 15197 15515 15570 15572
subst 15203 15516 15450 15537 15573
subst 15203 15450 15205 15514 15574
subst 15203 15205 15200 15448 15575
mp 15201 15202 15576
intro 15577
mp 15195 15196 15578
intro 15579
mp 15189 3646 15580
intro 15581
gen 15582
mp 14907 3646 15583
intro 15584
dne 15585
mp 15180 3646 15586
intro 15587
gen 15588
mp 14910 3646 15589
intro 15590
dne 15591
mp 15172 3646 15592
intro 15593
gen 15594
mp 2954 3646 15595
intro 15596
dne 15597
mp 15165 3646 15598
intro 15599
gen 15600
mp 2957 3646 15601
intro 15602
dne 15603
intro 15604
intro 15605
gen 15606
gen 15607
gen 15608
gen 15609
mp 2980 15158 15610
intro 15611
+ 127 161
= 2215 15613
imp 15614 89
all 15615
imp 15616 89
= 2215 161
imp 15618 89
all 15619
imp 15620 89
= 2560 7293
imp 15622 89
all 15623
imp 15624 89
= 2560 142
imp 15626 89
all 15627
imp 15628 89
imp 15625 15629
imp 2564 15630
= 2760 18
imp 15632 89
all 15633
imp 15634 89
= 2760 17
imp 15636 89
all 15637
imp 15638 89
imp 15635 15639
imp 2803 15640
all 15641
spec 2935 127 3646
spec 15642 17 15643
spec 15631 163 15644
= 163 163
spec 15619 5 3646
refl 163
law 15648
mp 15646 15647 15649
intro 15650
mp 15621 15645 15651
= 493 2937
spec 15615 1 3646
= 2981 1
= 1 15613
refl 2937
law 15657
subst 15656 2937 2938 3646 15658
+ 0 2981
= 1 15660
= 15660 1
+ 0 2389
spec 3 2389 3646
= 15660 2
refl 2938
law 15666
subst 15665 493 2389 12159 15667
subst 15662 15663 2389 15664 15668
subst 15661 2938 2389 15669 15667
subst 15655 2389 2938 15670 12159
subst 15655 2938 2937 15659 15671
mp 15653 15654 15672
intro 15673
mp 15617 15652 15674
mp 3007 3646 15675
intro 15676
gen 15677
mp 2941 3646 15678
intro 15679
dne 15680
mp 497 3646 15681
intro 15682
gen 15683
mp 2944 3646 15684
intro 15685
dne 15686
intro 15687
gen 15688
gen 15689
mp 2948 15612 15690
intro 15691
+ 5 17
= 493 15693
imp 15694 89
all 15695
imp 15696 89
= 2215 17
imp 15698 89
all 15699
imp 15700 89
= 2215 18
imp 15702 89
all 15703
imp 15704 89
imp 15705 2219
imp 15701 15706
= 2560 18
imp 15708 89
all 15709
imp 15710 89
imp 15711 2564
imp 2645 15712
all 15713
spec 2930 17 3646
spec 15714 1 15715
spec 15707 5 15716
mp 2304 15717 3646
spec 13784 1 13785
subst 2219 8 13 15719 3646
mp 15697 15718 15720
intro 15721
intro 15722
gen 15723
gen 15724
gen 15725
mp 2936 15692 15726
intro 15727
= 2215 3399
imp 15729 89
all 15730
= 2560 127
imp 15732 89
all 15733
imp 15734 89
+ 248 1
= 15736 142
imp 15737 89
all 15738
imp 15739 89
spec 102 142 3646
subst 2803 0 17 6525 15741
intro 15742
= 128 0
imp 15744 89
all 15745
imp 15746 89
spec 2838 17 3646
+ 127 142
+ 15749 1
+ 0 142
= 15750 15751
imp 15752 89
all 15753
imp 15754 89
+ 7293 1
+ 0 5
= 15756 15757
imp 15758 89
all 15759
imp 15760 89
= 143 0
imp 15762 89
all 15763
imp 15764 89
imp 15761 15765
+ 713 1
= 15767 18
imp 15768 89
all 15769
imp 15770 89
= 2613 17
imp 15772 89
all 15773
imp 15774 89
imp 15771 15775
all 15776
spec 181 17 3646
spec 15777 0 15778
spec 15766 127 15779
= 15736 15751
imp 15781 89
all 15782
imp 15783 89
= 15750 248
imp 15785 89
all 15786
imp 15787 89
+ 142 249
+ 15789 1
= 15790 1701
imp 15791 89
all 15792
imp 15793 89
+ 1701 1
= 15795 5
imp 15796 89
all 15797
imp 15798 89
= 15790 5
imp 15800 89
all 15801
imp 15802 89
imp 15799 15803
imp 15794 15804
+ 249 390
+ 15806 1
= 15807 17
imp 15808 89
all 15809
imp 15810 89
= 15807 5
imp 15812 89
all 15813
imp 15814 89
imp 123 15815
imp 15811 15816
all 15817
+ 17 127
spec 140 15819 3646
spec 15818 3399 15820
spec 15805 1248 15821
= 15819 3399
= 15749 1
imp 15824 15803
spec 125 15819 3646
spec 15825 3399 15826
spec 9627 17 9628
refl 3399
law 15829
subst 10759 3399 15819 15828 15830
mp 15823 15827 15831
mp 15788 15822 15832
= 143 15751
imp 15834 89
all 15835
imp 15836 89
= 15795 249
imp 15838 89
all 15839
imp 15840 89
imp 6513 15799
imp 15841 15842
+ 3846 1
= 15844 17
imp 15845 89
all 15846
imp 15847 89
= 15844 5
imp 15849 89
all 15850
imp 15851 89
imp 123 15852
imp 15848 15853
all 15854
spec 140 3399 3646
spec 15855 127 15856
spec 15843 1248 15857
mp 15740 15858 3646
= 127 1248
= 142 1
imp 15861 6513
spec 125 127 3646
spec 15862 1248 15863
= 1 15751
spec 3 127 3646
refl 1248
law 15867
subst 15865 1248 127 15866 15868
mp 15860 15864 15869
mp 15837 15859 15870
mp 15784 15833 15871
mp 15755 15780 15872
mp 15747 15748 15873
mp 2171 15743 15874
intro 15875
= 13927 142
imp 15877 89
all 15878
imp 15879 89
= 15736 2949
imp 15881 89
all 15882
imp 15883 89
= 15795 6971
imp 15885 89
all 15886
imp 15887 89
+ 6971 1
= 15889 5
imp 15890 89
all 15891
imp 15892 89
imp 15893 15799
imp 15888 15894
spec 15855 2215 15856
spec 15895 127 15896
= 3399 2215
= 248 1
imp 15899 15799
spec 125 3399 3646
spec 15900 2215 15901
= 1 2949
refl 2215
law 15904
subst 15903 2215 3399 3646 15905
mp 15898 15902 15906
mp 15884 15897 15907
= 13714 142
imp 15909 89
all 15910
imp 15911 89
= 13927 6927
imp 15913 89
all 15914
imp 15915 89
= 15889 6929
imp 15917 89
all 15918
imp 15919 89
+ 6929 1
= 15921 5
imp 15922 89
all 15923
imp 15924 89
imp 15925 15893
imp 15920 15926
+ 9228 1
= 15928 17
imp 15929 89
all 15930
imp 15931 89
= 15928 5
imp 15933 89
all 15934
imp 15935 89
imp 123 15936
imp 15932 15937
all 15938
spec 140 2215 3646
spec 15939 2981 15940
spec 15927 127 15941
= 2613 249
imp 15943 89
all 15944
imp 15945 89
= 1119 390
imp 15947 89
all 15948
imp 15949 89
= 15889 9260
imp 15951 89
all 15952
imp 15953 89
imp 123 15954
imp 15950 15955
= 3301 352
imp 15957 89
all 15958
imp 15959 89
+ 6995 1
= 15961 6944
imp 15962 89
all 15963
imp 15964 89
imp 123 15965
imp 15960 15966
all 15967
= 3845 127
imp 15969 89
all 15970
imp 15971 89
+ 7014 1
= 15973 163
imp 15974 89
all 15975
imp 15976 89
imp 123 15977
imp 15972 15978
all 15979
all 15980
spec 172 142 3646
spec 15981 142 15982
spec 15968 1 15983
spec 15956 5 15984
spec 107 142 3646
mp 15946 15985 15986
imp 527 519
spec 221 5 3646
spec 15988 1 15989
mp 215 15990 3646
mp 219 15987 15991
mp 15916 15942 15992
= 2981 127
= 6927 1
imp 15995 15925
spec 125 2981 3646
spec 15996 127 15997
mp 15994 15998 3646
mp 15912 15993 15999
mp 15880 15908 16000
mp 15740 15876 16001
mp 15735 3646 16002
intro 16003
= 2760 142
imp 16005 89
all 16006
imp 16007 89
spec 16006 1 3646
= 13487 248
+ 1 9260
= 16011 9626
= 9260 142
imp 16012 16013
+ 1 6995
= 16015 13
= 6995 5
imp 16016 16017
all 16018
spec 46 2560 3646
spec 16019 127 16020
spec 16014 142 16021
= 14599 1
+ 6927 2560
+ 6929 9260
= 16025 1
* 249 25
* 390 150
= 16028 1
= 16028 2760
refl 16027
law 16031
subst 16030 25 5 3646 16032
subst 16029 2949 248 3646 16033
= 1 16028
* 390 128
+ 6929 2760
= 16036 16037
spec 7121 17 7122
spec 16038 1 16039
subst 16035 16027 16024 16040 16032
subst 16026 16027 248 16034 16041
= 14599 16011
= 1 6929
refl 6927
law 16045
subst 16044 6927 142 3646 16046
refl 13487
law 16048
subst 16043 142 6927 16047 16049
subst 16023 16024 248 16042 16050
mp 16010 16022 16051
mp 15732 16009 16052
intro 16053
mp 16008 3646 16054
intro 16055
gen 16056
mp 122 3646 16057
intro 16058
dne 16059
mp 15735 3646 16060
intro 16061
mp 215 16004 16062
intro 16063
dne 16064
mp 15735 3646 16065
intro 16066
gen 16067
mp 15731 3646 16068
intro 16069
dne 16070
mp 15701 3646 16071
intro 16072
gen 16073
mp 496 3646 16074
intro 16075
dne 16076
intro 16077
intro 16078
gen 16079
gen 16080
gen 16081
mp 2931 15728 16082
intro 16083
mp 2906 3646 3646
intro 16085
intro 16086
mp 2908 3646 16087
intro 16088
dne 16089
mp 523 3646 3646
intro 16091
intro 16092
mp 2905 16090 16093
intro 16094
dne 16095
mp 523 3646 16096
mp 2908 3646 14650
intro 16098
dne 16099
mp 654 3646 16100
imp 735 654
imp 606 16102
all 16103
imp 16104 89
imp 12632 16105
imp 16106 89
imp 16107 89
imp 12753 16108
mp 16107 3646 3646
intro 16110
intro 16111
mp 16109 3646 16112
intro 16113
dne 16114
mp 16104 3646 3646
intro 16116
intro 16117
mp 16106 16115 16118
intro 16119
dne 16120
spec 16103 1 16121
mp 735 16122 3646
mp 654 16123 3646
intro 16124
intro 16125
gen 16126
mp 2912 16101 16127
intro 16128
mp 2915 16097 16129
intro 16130
intro 16131
gen 16132
gen 16133
gen 16134
mp 2922 16084 16135
intro 16136
imp 2877 89
all 16138
imp 16139 89
imp 13707 89
all 16141
imp 16142 89
spec 16141 1 3646
imp 3048 13707
imp 3089 13737
all 16146
imp 13831 13763
all 16148
all 16149
spec 2881 127 3646
spec 16150 17 16151
spec 16147 5 16152
spec 16145 1 16153
mp 2854 16154 3646
mp 2877 16144 16155
intro 16156
mp 16143 3646 16157
intro 16158
gen 16159
mp 2856 3646 16160
intro 16161
dne 16162
mp 16140 3646 16163
intro 16164
gen 16165
mp 2859 14388 16166
intro 16167
dne 16168
mp 2898 3646 16169
intro 16170
= 5 5
imp 206 16172
+ 59 17
= 16174 17
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
imp 201 16179
imp 16180 89
imp 484 16181
imp 16182 89
imp 16173 16183
imp 16184 89
spec 2896 5 3646
intro 9502
mp 16173 3646 16187
mp 16182 16188 14452
intro 16189
mp 16185 16186 16190
intro 16191
mp 2898 3646 16192
intro 16193
mp 207 16171 16194
intro 16195
dne 16196
gen 16197
gen 16198
mp 2900 16137 16199
intro 16200
mp 2865 3646 14485
mp 661 3646 14479
spec 2868 5 3646
mp 2853 3646 13846
intro 16205
dne 16206
mp 2851 16204 16207
intro 16208
mp 2870 16203 16209
intro 16210
intro 16211
mp 2874 16202 16212
intro 16213
intro 16214
gen 16215
gen 16216
gen 16217
gen 16218
mp 2882 16201 16219
intro 16220
spec 576 1 3646
mp 484 16222 3646
imp 13618 89
all 16224
imp 16225 89
imp 13631 89
all 16227
imp 16228 89
subst 2245 5 208 3646 9502
= 7 183
imp 16231 89
all 16232
imp 16233 89
+ 1418 5
= 16235 142
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
imp 16234 16240
imp 16241 89
imp 16242 89
all 16243
spec 554 1 3646
spec 553 17 16245
+ 3634 1
= 16247 249
imp 16248 89
imp 13266 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
+ 801 1
= 16258 390
imp 16259 89
imp 5892 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
spec 16266 1 3646
imp 819 16237
imp 16270 89
spec 16252 5 3646
mp 819 3646 3646
mp 16236 16273 3646
intro 16274
mp 16271 16272 16275
intro 16276
mp 16254 16269 16277
intro 16278
mp 16268 3646 16279
intro 16280
gen 16281
mp 16238 3646 16282
intro 16283
dne 16284
intro 16285
mp 16239 3646 3646
intro 16287
intro 16288
mp 16241 3646 16289
intro 16290
dne 16291
mp 16239 16286 16292
intro 16293
mp 16234 3646 3646
intro 16295
intro 16296
mp 16241 3646 16297
intro 16298
dne 16299
mp 16234 16294 16300
intro 16301
mp 16242 16302 3646
mp 16257 3646 16303
intro 16304
gen 16305
mp 16244 16246 16306
intro 16307
dne 16308
subst 16229 208 5 16230 16309
mp 16226 3646 16310
intro 16311
gen 16312
mp 211 16223 16313
intro 16314
dne 16315
intro 16316
gen 16317
gen 16318
mp 2863 16221 16319
intro 16320
mp 102 3646 13062
spec 92 1 3646
mp 92 3646 16323
intro 3646
intro 16325
gen 16326
mp 2842 16324 16327
intro 16328
mp 2845 16322 16329
intro 16330
gen 16331
mp 2849 16321 16332
intro 16333
spec 229 1 3646
spec 228 0 16335
mp 2837 16336 3646
mp 112 16337 14382
intro 16338
gen 16339
mp 2839 16334 16340
intro 16341
imp 3377 3339
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 3353
imp 16348 89
imp 16349 89
imp 3503 16350
imp 16351 89
imp 16352 89
imp 3362 16353
imp 16354 89
imp 3305 1117
imp 3299 1117
imp 272 3323
all 16358
all 16359
imp 16360 6752
imp 16361 89
imp 16362 89
imp 267 16363
imp 16364 89
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
all 16369
imp 16370 89
imp 16371 3505
imp 16372 89
imp 16373 89
all 16374
imp 16375 89
imp 16376 3513
imp 16377 89
imp 16378 89
imp 16357 16379
imp 16380 89
imp 16381 89
imp 16356 16382
imp 16383 89
= 17 142
imp 16384 16385
imp 16355 16386
imp 10059 12309
imp 16388 89
imp 16389 89
all 16390
imp 16391 89
= 5366 127
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
imp 6312 16397
imp 10023 16398
imp 16399 89
imp 16392 16400
imp 16401 89
imp 16402 89
imp 10045 16403
imp 16404 89
imp 16405 89
imp 10044 16406
imp 16407 89
imp 10093 6306
imp 16409 89
imp 16410 89
all 16411
imp 16412 89
imp 16413 10067
imp 16414 89
imp 16415 89
imp 6304 16416
imp 16417 89
imp 16418 89
imp 10079 16419
imp 16420 89
imp 16421 2816
imp 16408 16422
all 16423
imp 10237 10203
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 16429 10211
imp 16430 89
imp 16431 89
imp 10368 16432
imp 16433 89
imp 16434 89
imp 10223 16435
imp 16436 89
imp 16437 13932
imp 11027 16438
all 16439
all 16440
imp 4050 2257
= 2389 342
imp 16443 89
imp 10298 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
= 10312 127
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
imp 4086 16454
imp 10310 16455
imp 16456 89
imp 16449 16457
imp 16458 89
imp 16459 89
imp 16442 16460
imp 16461 89
imp 16462 89
imp 10266 16463
imp 16464 89
imp 10382 4080
imp 16466 89
imp 16467 89
all 16468
imp 16469 89
imp 16470 10355
imp 16471 89
imp 16472 89
imp 12340 16473
imp 16474 89
imp 16475 89
imp 10367 16476
imp 16477 89
imp 16478 2816
imp 16465 16479
all 16480
all 16481
all 16482
imp 10444 2749
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
= 10454 127
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
imp 2759 16493
imp 3757 16494
imp 16495 89
imp 16488 16496
imp 16497 89
imp 16498 89
imp 2717 16499
imp 16500 89
imp 16501 89
imp 10411 16502
imp 16503 89
imp 10539 2816
imp 16504 16505
all 16506
all 16507
all 16508
all 16509
spec 2823 249 3646
spec 16510 142 16511
spec 16483 5 16512
spec 16441 1 16513
spec 16424 127 16514
spec 16387 17 16515
mp 2815 16516 3646
mp 2776 16517 3646
mp 13670 3646 16518
intro 16519
gen 16520
mp 2826 3646 16521
intro 16522
dne 16523
intro 16524
gen 16525
intro 16526
gen 16527
gen 16528
gen 16529
gen 16530
mp 2834 16342 16531
intro 16532
imp 2715 89
imp 6733 15861
imp 6513 16535
spec 229 127 3646
spec 16536 5 16537
imp 2747 3183
all 16539
imp 16540 2598
imp 2598 16540
imp 16542 89
imp 16541 16543
imp 2792 2793
all 16545
imp 3377 3504
all 16547
imp 16371 3572
all 16549
imp 16550 14171
imp 14171 16550
imp 16552 89
imp 16551 16553
imp 16554 89
imp 3387 16555
imp 16548 16556
imp 3300 16557
imp 3287 16558
imp 10093 6305
all 16560
imp 1054 9997
all 16562
all 16563
imp 16564 7785
imp 16565 89
imp 16566 89
imp 267 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16575 3291
all 16576
= 1119 17
imp 16578 89
all 16579
imp 16580 89
imp 16577 16581
imp 16581 16577
imp 16583 89
imp 16582 16584
imp 16585 89
imp 10029 16586
imp 16561 16587
imp 6312 16588
imp 10023 16589
all 16590
imp 10237 2203
all 16592
imp 1522 10139
all 16594
all 16595
imp 16596 4009
imp 16597 89
imp 16598 89
imp 267 16599
imp 16600 89
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
all 16605
imp 16606 89
imp 16607 735
all 16608
= 3301 17
imp 16610 89
all 16611
imp 16612 89
imp 16609 16613
imp 16613 16609
imp 16615 89
imp 16614 16616
imp 16617 89
imp 10171 16618
imp 16593 16619
imp 2214 16620
imp 10165 16621
all 16622
all 16623
imp 10382 2203
all 16625
imp 10298 735
all 16627
imp 16628 2598
imp 2598 16628
imp 16630 89
imp 16629 16631
imp 16632 89
imp 10317 16633
imp 16626 16634
imp 2214 16635
imp 10310 16636
all 16637
all 16638
all 16639
spec 2611 249 3646
spec 16640 127 16641
spec 16624 142 16642
spec 16591 5 16643
spec 16559 1 16644
= 3301 5
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
imp 16650 13949
spec 795 249 3646
spec 16651 51 16652
mp 16534 16653 3646
mp 2758 16645 16654
mp 2759 16655 3646
imp 3521 16548
imp 16421 16561
all 16658
imp 10237 2204
imp 16660 89
imp 16661 89
all 16662
imp 16663 89
imp 2214 10171
imp 10165 16665
imp 16666 89
imp 16664 16667
imp 16668 89
imp 16669 89
imp 2172 16670
imp 16671 89
imp 16672 89
imp 10223 16673
imp 16674 89
imp 16675 16593
all 16676
all 16677
spec 2669 249 3646
spec 16678 142 16679
spec 16659 5 16680
spec 16657 1 16681
mp 2815 16682 3646
mp 16546 16656 16683
imp 3521 3512
imp 16421 10066
all 16686
imp 16675 16666
all 16688
all 16689
spec 2674 249 3646
spec 16690 142 16691
spec 16687 5 16692
spec 16685 1 16693
mp 2815 16694 3646
mp 2758 16695 16654
mp 2759 16696 3646
mp 2804 16684 16697
mp 16541 3646 3646
intro 16699
intro 16700
mp 16544 16698 16701
intro 16702
dne 16703
imp 16384 16550
imp 10093 3291
all 16706
imp 16421 16707
all 16708
imp 10237 735
all 16710
imp 16675 16711
all 16712
all 16713
spec 2681 249 3646
spec 16714 142 16715
spec 16709 127 16716
spec 16705 17 16717
mp 2776 16718 3646
mp 16540 16704 16719
mp 2598 16538 16720
imp 2792 3183
all 16722
imp 16723 3722
imp 3722 16723
imp 16725 89
imp 16724 16726
imp 2747 2748
all 16728
imp 16371 3504
all 16730
imp 3377 3572
all 16732
imp 16733 14167
imp 14167 16733
imp 16735 89
imp 16734 16736
imp 16737 89
imp 3387 16738
imp 16731 16739
imp 3300 16740
imp 3287 16741
imp 10059 3291
all 16743
imp 16744 2598
imp 2598 16744
imp 16746 89
imp 16745 16747
imp 16748 89
imp 10029 16749
imp 16561 16750
imp 6312 16751
imp 10023 16752
all 16753
imp 11004 735
all 16755
imp 16756 15775
imp 15775 16756
imp 16758 89
imp 16757 16759
imp 16760 89
imp 10171 16761
imp 16593 16762
imp 2214 16763
imp 10165 16764
all 16765
all 16766
spec 16640 5 16641
spec 16767 142 16768
spec 16754 127 16769
spec 16742 17 16770
mp 2758 16771 16654
mp 2759 16772 3646
imp 16384 16731
spec 16659 127 16680
spec 16774 17 16775
mp 2776 16776 3646
mp 16729 16773 16777
imp 16384 3512
spec 16687 127 16692
spec 16779 17 16780
mp 2776 16781 3646
mp 2758 16782 16654
mp 2759 16783 3646
mp 2765 16778 16784
mp 16724 3646 3646
intro 16786
intro 16787
mp 16727 16785 16788
intro 16789
dne 16790
imp 3521 16733
spec 16709 5 16716
spec 16792 1 16793
mp 2815 16794 3646
mp 16723 16791 16795
mp 3722 16721 16796
mp 2816 3646 16797
intro 16798
imp 2792 2685
imp 16800 89
imp 16801 89
all 16802
imp 16803 89
imp 2691 2804
imp 2758 16805
imp 16806 89
imp 16804 16807
imp 16808 89
imp 16809 89
imp 2683 16810
imp 16811 89
imp 16812 89
imp 2777 16813
imp 16814 89
imp 246 2171
imp 3377 2685
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
imp 2691 3387
imp 3287 16822
imp 16823 89
imp 16821 16824
imp 16825 89
imp 16826 89
imp 16816 16827
imp 16828 89
imp 16829 89
imp 3362 16830
imp 16831 89
imp 16832 2171
imp 10093 2685
imp 16834 89
imp 16835 89
all 16836
imp 16837 89
imp 2691 10029
imp 10023 16839
imp 16840 89
imp 16838 16841
imp 16842 89
imp 16843 89
imp 2683 16844
imp 16845 89
imp 16846 89
imp 10079 16847
imp 16848 89
imp 16849 1476
all 16850
spec 2705 249 3646
spec 16851 5 16852
spec 16833 1 16853
imp 206 2171
= 2634 5
imp 16856 89
imp 3377 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 207 3350
imp 3287 16863
imp 16864 89
imp 16862 16865
imp 16866 89
imp 16867 89
imp 16855 16868
imp 16869 89
imp 16870 89
imp 3362 16871
imp 16872 89
subst 16873 142 0 3646 3646
mp 16815 16854 16874
subst 2245 5 0 16875 9502
imp 246 2257
imp 13055 89
imp 2747 16878
imp 16879 89
imp 16880 89
all 16881
imp 16882 89
imp 2691 2765
imp 2758 16884
imp 16885 89
imp 16883 16886
imp 16887 89
imp 16888 89
imp 16877 16889
imp 16890 89
imp 16891 89
imp 2716 16892
imp 16893 89
imp 246 1117
imp 16371 2685
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 16900 16824
imp 16901 89
imp 16902 89
imp 16895 16903
imp 16904 89
imp 16905 89
imp 16356 16906
imp 16907 89
imp 16908 1117
spec 16851 127 16852
spec 16909 17 16910
imp 206 1117
= 12142 5
imp 16913 89
imp 16371 16914
imp 16915 89
imp 16916 89
all 16917
imp 16918 89
= 3345 142
imp 16920 89
all 16921
imp 16922 89
imp 16923 89
imp 207 16924
imp 3287 16925
imp 16926 89
imp 16919 16927
imp 16928 89
imp 16929 89
imp 16912 16930
imp 16931 89
imp 16932 89
imp 16356 16933
imp 16934 89
subst 16935 142 0 3646 3646
mp 16894 16911 16936
subst 15861 0 5 16876 16937
mp 2816 3646 16938
intro 16939
mp 2759 16799 16940
intro 16941
dne 16942
mp 2816 3646 16943
intro 16944
imp 3521 3362
imp 16421 10079
all 16947
imp 16675 10223
all 16949
all 16950
spec 2710 249 3646
spec 16951 142 16952
spec 16948 5 16953
spec 16946 1 16954
mp 2815 16955 3646
mp 2715 16956 3646
subst 2245 5 0 16957 9502
imp 16384 16356
spec 16948 127 16953
spec 16959 17 16960
mp 2776 16961 3646
mp 2715 16962 3646
subst 15861 0 5 16958 16963
mp 2816 3646 16964
intro 16965
mp 16534 16945 16966
intro 16967
dne 16968
intro 16969
intro 16970
gen 16971
gen 16972
gen 16973
gen 16974
gen 16975
gen 16976
mp 2824 16533 16977
intro 16978
mp 2169 3646 3646
intro 16980
mp 2222 3646 3646
intro 16982
intro 16983
mp 2224 3646 16984
intro 16985
dne 16986
mp 2222 16981 16987
intro 16988
mp 2209 3646 3646
intro 16990
intro 16991
mp 2224 3646 16992
intro 16993
dne 16994
mp 2209 16989 16995
intro 16996
mp 2225 3646 3646
intro 16998
intro 16999
mp 2227 3646 17000
intro 17001
dne 17002
mp 2225 16997 17003
intro 17004
mp 2172 3646 3646
intro 17006
intro 17007
mp 2227 3646 17008
intro 17009
dne 17010
mp 2172 17005 17011
intro 17012
mp 2228 3646 3646
intro 17014
intro 17015
mp 2230 3646 17016
intro 17017
dne 17018
mp 2228 17013 17019
intro 17020
mp 2170 3646 3646
intro 17022
intro 17023
mp 2230 3646 17024
intro 17025
dne 17026
mp 2170 17021 17027
intro 17028
mp 2231 17029 3646
intro 17030
intro 17031
gen 17032
gen 17033
gen 17034
gen 17035
mp 2711 16979 17036
intro 17037
mp 246 3646 3691
intro 17039
mp 2693 3646 3646
intro 17041
intro 17042
mp 2695 3646 17043
intro 17044
dne 17045
mp 2693 17040 17046
intro 17047
mp 2690 3646 3646
intro 17049
intro 17050
mp 2695 3646 17051
intro 17052
dne 17053
mp 2690 17048 17054
intro 17055
mp 2696 3646 3646
intro 17057
intro 17058
mp 2698 3646 17059
intro 17060
dne 17061
mp 2696 17056 17062
intro 17063
mp 2683 3646 3646
intro 17065
intro 17066
mp 2698 3646 17067
intro 17068
dne 17069
mp 2683 17064 17070
intro 17071
mp 2699 3646 3646
intro 17073
intro 17074
mp 2701 3646 17075
intro 17076
dne 17077
mp 2699 17072 17078
intro 17079
mp 2256 3646 3646
intro 17081
intro 17082
mp 2701 3646 17083
intro 17084
dne 17085
mp 2256 17080 17086
intro 17087
mp 2702 17088 3646
intro 17089
gen 17090
gen 17091
gen 17092
mp 2706 17038 17093
intro 17094
spec 733 5 3646
imp 2633 2635
imp 2776 17097
imp 16371 3339
imp 17099 89
imp 17100 89
all 17101
imp 17102 89
imp 17103 3353
imp 17104 89
imp 17105 89
imp 16357 17106
imp 17107 89
imp 17108 89
imp 16356 17109
imp 17110 89
imp 2747 2793
imp 17111 17112
all 17113
imp 3990 2171
imp 10725 10956
imp 17116 89
imp 17117 89
all 17118
imp 17119 89
imp 17120 10969
imp 17121 89
imp 17122 89
imp 17115 17123
imp 17124 89
imp 17125 89
imp 10711 17126
imp 17127 89
imp 3539 3504
imp 17128 17129
all 17130
all 17131
imp 10201 2636
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
= 9069 17
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
imp 2300 17142
imp 10165 17143
imp 17144 89
imp 17137 17145
imp 17146 89
imp 17147 89
imp 2619 17148
imp 17149 89
imp 17150 89
imp 10186 17151
imp 17152 89
imp 10093 2203
imp 17153 17154
all 17155
all 17156
all 17157
spec 2663 142 3646
spec 17158 127 17159
spec 17132 17 17160
spec 17114 5 17161
spec 17098 1 17162
mp 2657 17163 3646
mp 2202 17164 3646
mp 2203 17096 17165
intro 17166
intro 17167
gen 17168
intro 17169
gen 17170
gen 17171
gen 17172
gen 17173
mp 2682 17095 17174
intro 17175
mp 2213 3646 3646
mp 2214 17177 3646
intro 17178
mp 2222 17179 16987
intro 17180
mp 2209 17181 16995
intro 17182
mp 2225 17183 17003
intro 17184
mp 2172 17185 17011
intro 17186
mp 2228 17187 17019
intro 17188
mp 2170 17189 17027
intro 17190
mp 2231 17191 3646
intro 17192
intro 17193
intro 17194
gen 17195
gen 17196
gen 17197
gen 17198
mp 2675 17176 17199
intro 17200
intro 17165
gen 17202
intro 17203
gen 17204
gen 17205
gen 17206
gen 17207
mp 2670 17201 17208
intro 17209
= 6883 142
imp 2622 2494
imp 17212 89
imp 17213 89
imp 267 17214
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 2736 369
imp 17223 89
imp 17224 89
imp 267 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
imp 2747 119
imp 17233 17234
imp 16360 1098
imp 17236 89
imp 17237 89
imp 267 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 16371 119
imp 17246 17247
all 17248
imp 10082 1441
imp 17250 89
imp 17251 89
imp 267 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 10093 119
imp 17260 17261
all 17262
all 17263
spec 2416 249 3646
spec 17264 127 17265
spec 17249 1 17266
spec 17235 5 17267
mp 2633 17268 3646
mp 17222 17269 3646
subst 2748 1 5 17270 3646
intro 17271
mp 2635 3646 3646
intro 17273
intro 17274
mp 2637 3646 17275
intro 17276
dne 17277
mp 2635 17272 17278
intro 17279
mp 2633 3646 3646
intro 17281
intro 17282
mp 2637 3646 17283
intro 17284
dne 17285
mp 2633 17280 17286
intro 17287
mp 2638 17288 3646
mp 17211 3646 17289
intro 17290
gen 17291
mp 2640 3646 17292
intro 17293
dne 17294
intro 17295
mp 2648 3646 3646
intro 17297
intro 17298
mp 2650 3646 17299
intro 17300
dne 17301
mp 2648 17296 17302
intro 17303
mp 2641 3646 3646
intro 17305
intro 17306
mp 2650 3646 17307
intro 17308
dne 17309
mp 2641 17304 17310
intro 17311
mp 2651 3646 3646
intro 17313
intro 17314
mp 2653 3646 17315
intro 17316
dne 17317
mp 2651 17312 17318
intro 17319
mp 2619 3646 3646
intro 17321
intro 17322
mp 2653 3646 17323
intro 17324
dne 17325
mp 2619 17320 17326
intro 17327
mp 2654 3646 3646
intro 17329
intro 17330
mp 2656 3646 17331
intro 17332
dne 17333
mp 2654 17328 17334
intro 17335
mp 2618 3646 3646
intro 17337
intro 17338
mp 2656 3646 17339
intro 17340
dne 17341
mp 2618 17336 17342
intro 17343
mp 2657 17344 3646
intro 17345
intro 17346
gen 17347
gen 17348
gen 17349
gen 17350
gen 17351
mp 2664 17210 17352
intro 17353
imp 2557 89
all 17355
imp 915 2733
all 17357
all 17358
imp 17359 991
imp 17360 89
imp 17361 89
imp 267 17362
imp 17363 89
imp 17364 89
all 17365
imp 17366 89
imp 17367 89
all 17368
imp 17369 89
imp 17370 89
all 17371
imp 17372 89
spec 2334 142 3646
spec 17373 5 17374
imp 272 2733
all 17376
all 17377
imp 17378 6752
imp 17379 89
imp 17380 89
imp 267 17381
imp 17382 89
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
imp 17389 89
all 17390
imp 915 3323
all 17392
all 17393
imp 17394 991
imp 17395 89
imp 17396 89
imp 267 17397
imp 17398 89
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
all 17406
imp 17407 89
spec 2334 249 3646
spec 17408 142 17409
= 9255 249
imp 17411 89
all 17412
imp 17413 89
= 3345 127
imp 17415 89
all 17416
imp 17417 89
= 9255 3203
imp 17419 89
all 17420
imp 17421 89
= 7193 163
imp 17423 89
all 17424
imp 17425 89
imp 17426 10028
imp 2214 17427
* 161 1
= 17429 2981
imp 17430 89
all 17431
imp 17432 89
imp 17433 2339
imp 2300 17434
all 17435
spec 2522 5 3646
spec 17436 390 17437
spec 17428 17 17438
subst 13054 6883 142 3646 13060
subst 14176 6883 0 13058 17440
mp 1117 3646 17441
intro 17442
mp 3480 17439 17443
= 7193 5
imp 17445 89
all 17446
imp 17447 89
subst 17448 142 6883 17440 3646
mp 17422 17444 17449
mp 17418 3646 17450
intro 17451
= 9255 5
imp 17453 89
all 17454
imp 17455 89
= 7193 17
imp 17457 89
all 17458
imp 17459 89
imp 2339 17448
imp 17460 17461
* 15395 1
= 17463 17
imp 17464 89
all 17465
imp 17466 89
= 17463 5
imp 17468 89
all 17469
imp 17470 89
imp 2339 17471
imp 17467 17472
all 17473
spec 2343 2345 3646
spec 17474 1 17475
spec 17462 142 17476
= 184 314
imp 17478 89
all 17479
imp 17480 89
imp 17481 2733
all 17482
all 17483
s 15395
+ 17485 1
* 5517 5
s 17487
= 17486 17488
imp 17489 89
all 17490
imp 17491 89
* 1 17488
+ 17493 15395
= 17 17494
imp 17495 89
all 17496
imp 17497 89
imp 17498 89
imp 17492 17499
imp 17500 89
imp 17501 89
imp 17484 17502
imp 17503 89
imp 17504 89
imp 267 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
= 351 390
imp 17514 89
all 17515
imp 17516 89
= 312 352
imp 17518 89
all 17519
imp 17520 89
= 184 1058
imp 17522 89
all 17523
imp 17524 89
imp 17525 3323
all 17526
all 17527
* 249 268
s 17529
+ 17530 1
* 5643 5
s 17532
= 17531 17533
imp 17534 89
all 17535
imp 17536 89
* 1 17533
+ 17538 17529
= 17 17539
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 17537 17544
imp 17545 89
imp 17546 89
imp 17528 17547
imp 17548 89
imp 17549 89
imp 267 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
imp 1054 3323
all 17559
all 17560
imp 17561 7785
imp 17562 89
imp 17563 89
imp 267 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
imp 17572 17448
imp 17558 17573
imp 17521 17574
= 5431 313
imp 17576 89
all 17577
imp 17578 89
= 184 1526
imp 17580 89
all 17581
imp 17582 89
imp 17583 9997
all 17584
all 17585
* 5811 5
s 17587
= 351 17588
imp 17589 89
all 17590
imp 17591 89
* 1 17588
+ 17593 142
= 17 17594
imp 17595 89
all 17596
imp 17597 89
imp 17598 89
imp 17592 17599
imp 17600 89
imp 17601 89
imp 17586 17602
imp 17603 89
imp 17604 89
imp 267 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 1522 9997
all 17614
all 17615
imp 17616 4009
imp 17617 89
imp 17618 89
imp 267 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
imp 17627 2339
imp 17613 17628
imp 17579 17629
all 17630
= 1112 127
imp 17632 89
all 17633
imp 17634 89
imp 1932 10139
all 17636
all 17637
imp 17638 1952
imp 17639 89
imp 17640 89
imp 267 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
all 17647
imp 17648 89
imp 10237 2339
imp 17649 17650
imp 17635 17651
all 17652
all 17653
imp 10336 2494
imp 17655 89
imp 17656 89
imp 267 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
all 17663
imp 17664 89
imp 10382 2339
imp 17665 17666
imp 147 17667
all 17668
all 17669
all 17670
spec 2512 390 3646
spec 17671 388 17672
spec 17654 249 17673
spec 17631 2345 17674
spec 17575 1 17675
= 1119 142
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
spec 16651 127 16652
mp 17681 17682 3646
mp 17517 17676 17683
imp 384 2733
all 17685
all 17686
imp 17687 2494
imp 17688 89
imp 17689 89
imp 267 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
all 17696
imp 17697 89
* 127 268
s 17699
+ 17700 1
= 17701 17533
imp 17702 89
all 17703
imp 17704 89
+ 17538 17699
= 17 17706
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 17705 17711
imp 17712 89
imp 17713 89
imp 17528 17714
imp 17715 89
imp 17716 89
imp 267 17717
imp 17718 89
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 3337 17725
imp 915 9997
all 17727
all 17728
imp 17729 991
imp 17730 89
imp 17731 89
imp 267 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 1006 9997
all 17741
all 17742
* 127 1050
s 17744
+ 17745 1
= 17746 1015
imp 17747 89
all 17748
imp 17749 89
+ 1020 17744
= 17 17751
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
imp 17750 17756
imp 17757 89
imp 17758 89
imp 17743 17759
imp 17760 89
imp 17761 89
imp 267 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
imp 17767 89
all 17768
imp 17769 89
imp 17740 17770
all 17771
spec 2164 390 3646
spec 17772 127 17773
spec 17726 5 17774
mp 17698 17775 3646
mp 17513 17684 17776
mp 17389 17777 3646
mp 17456 17477 17778
imp 17572 3183
spec 17780 1 3646
mp 17389 17781 3646
mp 606 17779 17782
mp 17414 17452 17783
intro 17784
imp 3337 2748
spec 17786 5 3646
mp 17698 17787 3646
mp 17211 17785 17788
mp 89 3646 17789
intro 17790
gen 17791
mp 17391 17410 17792
intro 17793
dne 17794
mp 89 3646 17795
intro 17796
gen 17797
mp 17356 17375 17798
intro 17799
dne 17800
intro 17801
dne 17802
intro 17803
mp 2599 3646 17804
imp 17687 407
imp 17806 89
imp 17807 89
imp 267 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
all 17817
spec 17408 17 17409
imp 2339 2219
imp 15701 17820
all 17821
spec 2343 5 3646
spec 17822 1 17823
spec 2341 142 17824
imp 17378 1098
imp 17826 89
imp 17827 89
imp 267 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
= 3301 249
imp 17837 89
all 17838
imp 17839 89
imp 17561 1074
imp 17841 89
imp 17842 89
imp 267 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 3337 2304
imp 17851 17852
imp 17840 17853
= 3845 390
imp 17855 89
all 17856
imp 17857 89
imp 17616 1542
imp 17859 89
imp 17860 89
imp 267 17861
imp 17862 89
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 10011 2339
imp 17869 17870
imp 17858 17871
all 17872
= 3977 127
imp 17874 89
all 17875
imp 17876 89
imp 1487 10139
all 17878
all 17879
imp 17880 5475
imp 17881 89
imp 17882 89
imp 267 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
all 17889
imp 17890 89
imp 17891 17650
imp 17877 17892
all 17893
all 17894
spec 17671 249 17672
spec 17895 127 17896
spec 17873 5 17897
spec 17854 1 17898
mp 17680 17899 3646
mp 17836 17900 3646
mp 17816 17901 3646
mp 2339 17825 17902
spec 604 17 3646
spec 17786 1 3646
mp 17816 17905 3646
mp 2635 17904 17906
intro 17907
mp 606 17903 17908
mp 14598 3646 17909
intro 17910
gen 17911
mp 17818 17819 17912
intro 17913
dne 17914
intro 17915
gen 17916
intro 17917
mp 2600 17805 17918
intro 17919
intro 17920
intro 17921
intro 17922
intro 17923
gen 17924
gen 17925
gen 17926
gen 17927
gen 17928
mp 2612 17354 17929
intro 17930
spec 495 1 3646
= 142 208
imp 17933 89
all 17934
spec 213 127 3646
mp 2300 17936 3646
= 163 17
* 163 208
= 17939 235
* 161 208
* 127 208
= 17941 17942
= 161 127
imp 17943 17944
* 2440 208
= 17946 236
= 2440 5
imp 17947 17948
all 17949
spec 244 163 3646
spec 17950 17 17951
spec 17945 1 17952
= 17429 493
* 161 249
= 17955 1
* 3402 17
= 17957 1
= 2560 14344
spec 66 142 3646
spec 17959 17 17960
subst 17958 161 3198 17961 3646
= 1 17957
* 12886 17
= 17964 1
* 142 3193
= 17966 1
* 12090 142
spec 12180 142 12181
= 17955 14344
spec 12143 5 12144
refl 13109
law 17972
subst 17970 163 12090 17971 17973
= 1 17955
* 142 70
= 17429 17976
spec 12167 5 12168
spec 17977 142 17978
subst 17975 13109 13100 17979 17973
subst 17967 13109 17968 17974 17980
subst 17967 17968 12111 17969 17981
* 142 6927
= 17983 2215
spec 17959 5 17960
refl 13120
law 17986
subst 17984 2981 12150 17985 17987
* 12886 1
* 142 2560
= 17989 17990
spec 12167 142 12168
spec 17991 5 17992
subst 17965 13120 13100 17988 17993
subst 17965 13100 12111 17982 17994
= 17957 2634
spec 17959 127 17960
refl 13085
law 17998
subst 17996 3075 7225 17997 17999
subst 17958 13097 12111 17995 18000
subst 17963 13085 12111 18001 17999
subst 17956 17968 12111 17969 17974
subst 17956 12111 13085 18002 18003
subst 17956 13085 3198 17962 18004
subst 17954 142 208 3646 18005
mp 17940 17953 18006
mp 17938 3646 18007
intro 18008
gen 18009
mp 17935 17937 18010
intro 18011
dne 18012
mp 2336 17932 18013
intro 18014
mp 497 3646 18015
intro 18016
gen 18017
mp 2517 3646 18018
intro 18019
dne 18020
intro 18021
intro 18022
gen 18023
gen 18024
gen 18025
mp 2523 17931 18026
intro 18027
spec 17408 1 17409
imp 2736 1262
imp 18030 89
imp 18031 89
imp 267 18032
imp 18033 89
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
all 18038
imp 18039 89
= 11949 355
imp 18041 89
all 18042
imp 18043 89
+ 360 6929
= 17 18045
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
imp 18044 18050
imp 18051 89
imp 18052 89
imp 2736 18053
imp 18054 89
imp 18055 89
imp 267 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
all 18062
imp 18063 89
* 352 142
s 18065
+ 18066 1
= 18067 316
imp 18068 89
all 18069
imp 18070 89
+ 321 18065
= 17 18072
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
imp 18071 18077
imp 18078 89
imp 18079 89
imp 16360 18080
imp 18081 89
imp 18082 89
imp 267 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
all 18089
imp 18090 89
imp 16371 15655
imp 18091 18092
imp 16564 1824
imp 18094 89
imp 18095 89
imp 267 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 16575 119
imp 18104 18105
all 18106
imp 10226 1441
imp 18108 89
imp 18109 89
imp 267 18110
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
all 18116
imp 18117 89
imp 10237 119
imp 18118 18119
all 18120
all 18121
spec 2416 390 3646
spec 18122 142 18123
spec 18107 493 18124
spec 18093 17 18125
imp 749 3323
all 18127
all 18128
s 3634
= 18067 18130
imp 18131 89
all 18132
imp 18133 89
* 1 18130
+ 18135 18065
= 17 18136
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
imp 18134 18141
imp 18142 89
imp 18143 89
imp 18129 18144
imp 18145 89
imp 18146 89
imp 267 18147
imp 18148 89
imp 18149 89
all 18150
imp 18151 89
imp 18152 89
all 18153
imp 18154 89
+ 1050 352
= 184 18156
imp 18157 89
all 18158
imp 18159 89
imp 18160 3323
all 18161
all 18162
s 9228
+ 18164 1
+ 342 249
s 18166
* 18167 5
s 18168
= 18165 18169
imp 18170 89
all 18171
imp 18172 89
* 1 18169
+ 18174 9228
= 17 18175
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
imp 18173 18180
imp 18181 89
imp 18182 89
imp 18163 18183
imp 18184 89
imp 18185 89
imp 267 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
all 18192
imp 18193 89
imp 3539 18194
imp 11944 9997
all 18196
all 18197
s 6997
+ 18199 1
= 18200 11953
imp 18201 89
all 18202
imp 18203 89
+ 11958 6997
= 17 18205
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
imp 18204 18210
imp 18211 89
imp 18212 89
imp 18198 18213
imp 18214 89
imp 18215 89
imp 267 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
all 18222
imp 18223 89
imp 17740 18224
all 18225
= 5431 316
imp 18227 89
all 18228
imp 18229 89
+ 321 390
= 17 18231
imp 18232 89
all 18233
imp 18234 89
imp 18235 89
imp 18230 18236
imp 18237 89
imp 18238 89
imp 17378 18239
imp 18240 89
imp 18241 89
imp 267 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
all 18248
imp 18249 89
imp 915 10139
all 18251
all 18252
imp 18253 991
imp 18254 89
imp 18255 89
imp 267 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
imp 12010 10139
all 18265
all 18266
imp 18267 12031
imp 18268 89
imp 18269 89
imp 267 18270
imp 18271 89
imp 18272 89
all 18273
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
imp 18264 18278
all 18279
all 18280
imp 17572 18281
imp 2436 10284
all 18283
all 18284
imp 18285 2460
imp 18286 89
imp 18287 89
imp 267 18288
imp 18289 89
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
all 18294
imp 18295 89
imp 11939 18296
all 18297
all 18298
imp 17740 18299
all 18300
spec 2477 390 3646
spec 18301 249 18302
spec 18282 127 18303
mp 18250 18304 3646
spec 18226 5 18305
spec 18195 1 18306
mp 17370 18307 3646
subst 18155 713 142 3646 18308
mp 18064 18126 18309
mp 18040 18310 3646
= 493 493
= 2215 2981
imp 18313 89
spec 18314 1 3646
mp 18312 18315 13011
intro 18316
subst 2564 493 17 18311 18317
mp 3007 3646 18318
intro 18319
gen 18320
mp 17372 18029 18321
intro 18322
dne 18323
mp 497 3646 18324
intro 18325
gen 18326
mp 146 3646 18327
intro 18328
dne 18329
intro 18330
intro 18331
intro 18332
gen 18333
gen 18334
gen 18335
gen 18336
gen 18337
mp 2513 18028 18338
intro 18339
imp 1006 2188
all 18341
all 18342
imp 18343 1372
imp 18344 89
imp 18345 89
imp 267 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
+ 313 391
= 184 18355
imp 18356 89
all 18357
imp 18358 89
imp 18359 2188
all 18360
all 18361
+ 390 350
s 18363
* 18364 5
s 18365
= 2442 18366
imp 18367 89
all 18368
imp 18369 89
* 1 18366
+ 18371 2440
= 17 18372
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
imp 18370 18377
imp 18378 89
imp 18379 89
imp 18362 18380
imp 18381 89
imp 18382 89
imp 267 18383
imp 18384 89
imp 18385 89
all 18386
imp 18387 89
imp 18388 89
all 18389
imp 18390 89
imp 18354 18391
all 18392
imp 2473 18393
all 18394
imp 455 2274
all 18396
all 18397
imp 18398 1345
imp 18399 89
imp 18400 89
imp 267 18401
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
= 184 7136
imp 18410 89
all 18411
imp 18412 89
imp 18413 2274
all 18414
all 18415
+ 249 0
s 18417
* 18418 5
s 18419
= 11870 18420
imp 18421 89
all 18422
imp 18423 89
* 1 18420
+ 18425 3075
= 17 18426
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
imp 18424 18431
imp 18432 89
imp 18433 89
imp 18416 18434
imp 18435 89
imp 18436 89
imp 267 18437
imp 18438 89
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 18409 18445
all 18446
ind 2473
= 184 6568
imp 18449 89
all 18450
imp 18451 89
imp 18452 2188
all 18453
all 18454
+ 390 0
s 18456
* 18457 5
s 18458
= 389 18459
imp 18460 89
all 18461
imp 18462 89
* 1 18459
+ 18464 127
= 17 18465
imp 18466 89
all 18467
imp 18468 89
imp 18469 89
imp 18463 18470
imp 18471 89
imp 18472 89
imp 18455 18473
imp 18474 89
imp 18475 89
imp 267 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
all 18482
imp 18483 89
imp 455 2188
all 18485
all 18486
imp 18487 1345
imp 18488 89
imp 18489 89
imp 267 18490
imp 18491 89
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
imp 18498 1357
spec 2376 127 3646
spec 18499 1 18500
mp 18409 18501 3646
subst 5976 1 51 18502 6536
spec 53 5 3646
subst 13209 51 1 18503 18504
subst 6825 59 5 18505 6827
imp 749 2188
all 18507
all 18508
= 312 18130
imp 18510 89
all 18511
imp 18512 89
+ 18135 249
= 17 18514
imp 18515 89
all 18516
imp 18517 89
imp 18518 89
imp 18513 18519
imp 18520 89
imp 18521 89
imp 18509 18522
imp 18523 89
imp 18524 89
imp 267 18525
imp 18526 89
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
= 1 9599
refl 9597
law 18535
subst 18534 9597 17 9603 18536
subst 18533 17 9597 18537 3646
subst 18484 5 59 18506 18538
intro 18539
gen 18540
mp 18447 18448 18541
= 5 14344
imp 18543 89
imp 2557 18544
imp 18545 89
imp 18546 89
all 18547
= 184 353
imp 18549 89
all 18550
imp 18551 89
imp 18552 2543
all 18553
all 18554
* 1658 5
s 18556
= 389 18557
imp 18558 89
all 18559
imp 18560 89
* 1 18557
+ 18562 127
= 17 18563
imp 18564 89
all 18565
imp 18566 89
imp 18567 89
imp 18561 18568
imp 18569 89
imp 18570 89
imp 18555 18571
imp 18572 89
imp 18573 89
imp 267 18574
imp 18575 89
imp 18576 89
all 18577
imp 18578 89
imp 18579 89
all 18580
imp 18581 89
= 5 6933
imp 18583 89
imp 17816 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 18582 18589
imp 1006 2733
all 18591
all 18592
imp 18593 1372
imp 18594 89
imp 18595 89
imp 267 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 18601 89
all 18602
imp 18603 89
= 5 9087
imp 18605 89
imp 3539 18606
imp 18607 89
imp 18608 89
all 18609
imp 18610 89
imp 18604 18611
all 18612
spec 2399 142 3646
spec 18613 5 18614
spec 18590 1 18615
mp 18354 18616 3646
+ 342 353
= 184 18618
imp 18619 89
all 18620
imp 18621 89
imp 18622 2543
all 18623
all 18624
* 390 142
s 18626
+ 18627 1
+ 352 311
s 18629
* 18630 5
s 18631
= 18628 18632
imp 18633 89
all 18634
imp 18635 89
* 1 18632
+ 18637 18626
= 17 18638
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
imp 18636 18643
imp 18644 89
imp 18645 89
imp 18625 18646
imp 18647 89
imp 18648 89
imp 267 18649
imp 18650 89
imp 18651 89
all 18652
imp 18653 89
imp 18654 89
all 18655
imp 18656 89
+ 268 314
= 184 18658
imp 18659 89
all 18660
imp 18661 89
imp 18662 2733
all 18663
all 18664
s 18355
* 18666 5
s 18667
= 389 18668
imp 18669 89
all 18670
imp 18671 89
* 1 18668
+ 18673 127
= 17 18674
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
imp 18672 18679
imp 18680 89
imp 18681 89
imp 18665 18682
imp 18683 89
imp 18684 89
imp 267 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
* 493 249
* 2981 390
= 18695 1
* 127 14344
* 142 2345
= 18698 2215
subst 2245 5 14344 3646 9502
refl 18697
law 18701
subst 18699 14344 5 18700 18702
* 1 2135
= 1 18698
= 18698 1
* 2389 249
spec 12153 249 12154
= 18695 6933
refl 18694
law 18710
subst 18709 493 2389 12159 18711
= 1 18695
spec 6922 249 12169
subst 18713 18694 18697 18714 18711
subst 18706 18694 18707 18712 18715
subst 18706 18707 18704 18708 18716
subst 18705 18697 18704 18717 18702
subst 18696 18707 18704 18708 18712
subst 18696 18704 18697 18718 18719
subst 18696 18697 163 18703 18720
imp 749 2733
all 18722
all 18723
* 18065 342
s 18725
+ 18726 1
= 18727 18130
imp 18728 89
all 18729
imp 18730 89
+ 18135 18725
= 17 18732
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
imp 18731 18737
imp 18738 89
imp 18739 89
imp 18724 18740
imp 18741 89
imp 18742 89
imp 267 18743
imp 18744 89
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
all 18749
imp 18750 89
s 148
+ 142 183
s 1048
= 18754 1
+ 51 15541
+ 249 388
= 1 18757
= 18757 1
+ 142 9584
+ 249 9619
= 18761 1
+ 51 148
+ 51 1048
= 18764 471
spec 15053 17 15054
refl 18763
law 18767
subst 18765 148 15541 18766 18768
spec 8252 17 8258
subst 18762 18763 18756 18769 18770
= 18757 2613
refl 18753
law 18773
subst 18772 183 9584 9613 18774
subst 18759 18760 18756 18771 18775
subst 18758 18753 18756 18776 18774
+ 15541 51
+ 127 249
+ 18779 51
= 18780 1
+ 51 142
+ 17 18782
+ 127 471
+ 51 128
= 18784 18785
+ 142 8
+ 5 143
= 18787 18788
all 18789
spec 34 17 3646
spec 18790 51 18791
spec 18786 142 18792
+ 17 9630
+ 249 51
+ 127 18795
= 18796 128
spec 15053 51 15054
refl 18794
law 18799
subst 18797 9630 18782 18798 18800
+ 18779 1
+ 127 2613
= 18802 18803
= 15756 18787
all 18805
spec 23 17 3646
spec 18806 142 18807
spec 18804 51 18808
subst 18781 18794 18783 18801 18809
subst 18781 18783 18756 18793 18810
s 15541
= 1 18780
+ 15541 0
s 18814
+ 18779 0
s 18816
= 18817 208
add0 15541
law 18819
refl 18815
law 18821
subst 18818 18814 15541 18820 18822
addS 15541 0
law 18824
subst 18781 18815 18812 18823 18825
refl 18778
law 18827
subst 18813 18778 18812 18826 18828
= 18754 208
refl 18752
law 18831
subst 18830 148 15541 18766 18832
subst 18755 18812 18778 18829 18833
subst 18755 18778 18756 18811 18834
subst 18755 18756 18753 18777 18835
+ 342 352
= 184 18837
imp 18838 89
all 18839
imp 18840 89
imp 18841 2543
all 18842
all 18843
s 9765
* 18845 5
s 18846
= 11949 18847
imp 18848 89
all 18849
imp 18850 89
* 1 18847
+ 18852 6929
= 17 18853
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
imp 18851 18858
imp 18859 89
imp 18860 89
imp 18844 18861
imp 18862 89
imp 18863 89
imp 267 18864
imp 18865 89
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
+ 268 313
= 184 18873
imp 18874 89
all 18875
imp 18876 89
imp 18877 2733
all 18878
all 18879
s 2432
* 18881 5
s 18882
= 389 18883
imp 18884 89
all 18885
imp 18886 89
* 1 18883
+ 18888 127
= 17 18889
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
imp 18887 18894
imp 18895 89
imp 18896 89
imp 18880 18897
imp 18898 89
imp 18899 89
imp 267 18900
imp 18901 89
imp 18902 89
all 18903
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
s 18873
= 184 18909
imp 18910 89
all 18911
imp 18912 89
imp 18913 2733
all 18914
all 18915
s 9078
+ 18917 1
s 18881
* 18919 5
s 18920
= 18918 18921
imp 18922 89
all 18923
imp 18924 89
* 1 18921
+ 18926 9078
= 17 18927
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
imp 18925 18932
imp 18933 89
imp 18934 89
imp 18916 18935
imp 18936 89
imp 18937 89
imp 267 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18908 18946
imp 1006 3323
all 18948
all 18949
= 17701 1015
imp 18951 89
all 18952
imp 18953 89
+ 1020 17699
= 17 18955
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
imp 18954 18960
imp 18961 89
imp 18962 89
imp 18950 18963
imp 18964 89
imp 18965 89
imp 267 18966
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
all 18972
imp 18973 89
imp 17405 18974
all 18975
spec 2164 249 3646
spec 18976 148 18977
spec 18947 493 18978
= 18165 18883
imp 18980 89
all 18981
imp 18982 89
+ 18888 9228
= 17 18984
imp 18985 89
all 18986
imp 18987 89
imp 18988 89
imp 18983 18989
imp 18990 89
imp 18991 89
imp 18880 18992
imp 18993 89
imp 18994 89
imp 267 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
imp 17816 19003
spec 19004 1 3646
mp 2557 19005 3646
mp 18872 18979 19006
subst 18751 18752 18753 18836 19007
subst 18693 18694 163 18721 19008
intro 19009
mp 18543 3646 3646
intro 19011
intro 19012
mp 18545 3646 19013
intro 19014
dne 19015
mp 18543 19010 19016
intro 19017
mp 2557 3646 3646
intro 19019
intro 19020
mp 18545 3646 19021
intro 19022
dne 19023
mp 2557 19018 19024
intro 19025
mp 18546 19026 3646
mp 18657 3646 19027
intro 19028
gen 19029
mp 18548 18617 19030
intro 19031
dne 19032
intro 19033
gen 19034
intro 19035
gen 19036
mp 18395 18542 19037
intro 19038
gen 19039
gen 19040
gen 19041
mp 2478 18340 19042
intro 19043
imp 18552 2274
all 19045
all 19046
= 351 18557
imp 19048 89
all 19049
imp 19050 89
+ 18562 142
= 17 19052
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
imp 19051 19057
imp 19058 89
imp 19059 89
imp 19047 19060
imp 19061 89
imp 19062 89
imp 267 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
imp 19068 89
all 19069
imp 19070 89
imp 19047 18571
imp 19072 89
imp 19073 89
imp 267 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
imp 19082 119
imp 19071 19083
all 19084
all 19085
imp 2415 19086
all 19087
imp 455 2117
all 19089
all 19090
imp 19091 1286
imp 19092 89
imp 19093 89
imp 267 19094
imp 19095 89
imp 19096 89
all 19097
imp 19098 89
imp 19099 89
all 19100
imp 19101 89
imp 19091 1345
imp 19103 89
imp 19104 89
imp 267 19105
imp 19106 89
imp 19107 89
all 19108
imp 19109 89
imp 19110 89
all 19111
imp 19112 89
imp 19113 119
imp 19102 19114
all 19115
all 19116
ind 2415
imp 18409 1357
spec 2376 17 3646
spec 19119 1 19120
mp 19113 19121 3646
subst 5976 1 51 19122 6536
spec 19119 5 19120
mp 19102 19124 3646
subst 3090 51 1 19123 19125
intro 19126
intro 19127
gen 19128
gen 19129
mp 19117 19118 19130
imp 2481 407
imp 19132 89
imp 19133 89
imp 267 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 19139 89
all 19140
imp 19141 89
= 17 12142
imp 19143 89
imp 19142 19144
imp 19145 89
imp 19146 89
all 19147
imp 17481 2188
all 19149
all 19150
= 389 17488
imp 19152 89
all 19153
imp 19154 89
+ 17493 127
= 17 19156
imp 19157 89
all 19158
imp 19159 89
imp 19160 89
imp 19155 19161
imp 19162 89
imp 19163 89
imp 19151 19164
imp 19165 89
imp 19166 89
imp 267 19167
imp 19168 89
imp 19169 89
all 19170
imp 19171 89
imp 19172 89
all 19173
imp 19174 89
imp 2592 18544
imp 19176 89
imp 19177 89
all 19178
imp 19179 89
imp 19175 19180
imp 1006 2543
all 19182
all 19183
imp 19184 1372
imp 19185 89
imp 19186 89
imp 267 19187
imp 19188 89
imp 19189 89
all 19190
imp 19191 89
imp 19192 89
all 19193
imp 19194 89
imp 2792 18584
imp 19196 89
imp 19197 89
all 19198
imp 19199 89
imp 19195 19200
all 19201
spec 2399 127 3646
spec 19202 17 19203
spec 19181 5 19204
mp 19071 19205 3646
= 17 14344
imp 19207 89
imp 2592 19208
imp 19209 89
imp 19210 89
all 19211
= 351 17488
imp 19213 89
all 19214
imp 19215 89
+ 17493 142
= 17 19217
imp 19218 89
all 19219
imp 19220 89
imp 19221 89
imp 19216 19222
imp 19223 89
imp 19224 89
imp 19151 19225
imp 19226 89
imp 19227 89
imp 267 19228
imp 19229 89
imp 19230 89
all 19231
imp 19232 89
imp 19233 89
all 19234
imp 19235 89
imp 17525 2543
all 19237
all 19238
= 389 17533
imp 19240 89
all 19241
imp 19242 89
+ 17538 127
= 17 19244
imp 19245 89
all 19246
imp 19247 89
imp 19248 89
imp 19243 19249
imp 19250 89
imp 19251 89
imp 19239 19252
imp 19253 89
imp 19254 89
imp 267 19255
imp 19256 89
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
all 19261
imp 19262 89
imp 17389 18584
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 19263 19268
spec 18613 127 18614
spec 19269 5 19270
mp 19236 19271 3646
= 127 17
= 6959 1
mp 19207 3646 3646
intro 19275
intro 19276
mp 19209 3646 19277
intro 19278
dne 19279
subst 2864 17 14344 19280 6524
= 6959 6933
imp 2568 369
imp 19283 89
imp 19284 89
imp 267 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
imp 17378 330
imp 19294 89
imp 19295 89
imp 267 19296
imp 19297 89
imp 19298 89
all 19299
imp 19300 89
imp 19301 89
all 19302
imp 19303 89
imp 17389 3090
imp 19304 19305
imp 17561 1824
imp 19307 89
imp 19308 89
imp 267 19309
imp 19310 89
imp 19311 89
all 19312
imp 19313 89
imp 19314 89
all 19315
imp 19316 89
imp 17572 119
imp 19317 19318
all 19319
spec 19320 5 3646
spec 19306 1 19321
= 127 2058
imp 19323 89
imp 19293 19324
mp 19293 3646 3646
intro 19326
intro 19327
mp 19325 3646 19328
intro 19329
dne 19330
mp 19293 19322 19331
mp 2592 3646 3646
intro 19333
intro 19334
mp 19209 3646 19335
intro 19336
dne 19337
mp 2592 19332 19338
refl 2058
law 19340
subst 19282 5 1 19339 19341
subst 19274 14344 17 19281 19342
mp 19323 3646 3646
intro 19344
intro 19345
mp 19325 3646 19346
intro 19347
dne 19348
subst 15861 2058 17 19343 19349
mp 19273 3646 19350
intro 19351
gen 19352
mp 19212 19272 19353
intro 19354
dne 19355
mp 37 3646 19356
intro 19357
gen 19358
mp 19148 19206 19359
intro 19360
dne 19361
intro 19362
intro 19363
gen 19364
gen 19365
intro 19366
gen 19367
mp 19088 19131 19368
gen 19369
mp 2417 19044 19370
intro 19371
imp 19148 89
= 127 14344
imp 19374 89
imp 2592 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
* 311 17
s 19381
= 7 19382
imp 19383 89
all 19384
imp 19385 89
* 1 19382
+ 19387 5
= 127 19388
imp 19389 89
all 19390
imp 19391 89
imp 19392 89
imp 19386 19393
imp 19394 89
imp 19395 89
all 19396
= 249 280
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
imp 278 19402
imp 19403 89
imp 19404 89
all 19405
imp 19406 89
all 19407
spec 574 5 3646
spec 19408 1 19409
spec 572 127 19410
= 142 6933
imp 19412 89
imp 17389 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
spec 19416 1 3646
= 142 260
imp 19420 89
all 19421
imp 19422 89
imp 19423 89
imp 258 19424
imp 19425 89
= 390 280
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
imp 278 19431
imp 19432 89
= 390 2180
imp 19434 89
all 19435
imp 19436 89
imp 19437 89
imp 2179 19438
imp 19439 89
imp 19433 19440
imp 384 19441
all 19442
all 19443
= 184 393
imp 19445 89
all 19446
imp 19447 89
+ 398 17
= 142 19449
imp 19450 89
all 19451
imp 19452 89
imp 19453 89
imp 19448 19454
imp 19455 89
imp 19456 89
imp 19444 19457
imp 19458 89
imp 19459 89
imp 19426 19460
imp 19461 89
imp 19462 89
all 19463
imp 19464 89
spec 2590 17 3646
s 7307
= 252 19467
imp 19468 89
all 19469
imp 19470 89
* 1 19467
+ 19472 51
= 127 19473
imp 19474 89
all 19475
imp 19476 89
imp 19477 89
imp 19471 19478
imp 19479 89
* 291 142
s 19481
= 2261 19482
imp 19483 89
all 19484
imp 19485 89
* 1 19482
+ 19487 2259
= 249 19488
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
imp 19486 19493
imp 19494 89
imp 977 19495
imp 1387 19496
all 19497
all 19498
imp 19499 19396
imp 19500 89
imp 19501 89
imp 19480 19502
imp 19503 89
spec 19463 5 3646
mp 19480 3646 3646
= 7 622
imp 19507 89
all 19508
imp 19509 89
* 1 622
+ 19511 5
= 390 19512
imp 19513 89
all 19514
imp 19515 89
imp 19516 89
imp 19510 19517
imp 19518 89
s 388
* 19520 249
s 19521
= 2175 19522
imp 19523 89
all 19524
imp 19525 89
* 1 19522
+ 19527 2173
= 390 19528
imp 19529 89
all 19530
imp 19531 89
imp 19532 89
imp 19526 19533
imp 19534 89
imp 19519 19535
imp 5821 19536
* 291 390
s 19538
= 2530 19539
imp 19540 89
all 19541
imp 19542 89
* 1 19539
+ 19544 2528
= 352 19545
imp 19546 89
all 19547
imp 19548 89
imp 19549 89
imp 19543 19550
imp 19551 89
imp 764 19552
imp 17525 19553
all 19554
spec 19555 5 3646
spec 19537 1 19556
= 3301 353
imp 19558 89
all 19559
imp 19560 89
= 3845 5
imp 19562 89
all 19563
imp 19564 89
imp 19565 13278
imp 13965 19566
imp 123 14127
imp 3717 19568
all 19569
spec 140 6 3646
spec 19570 390 19571
spec 19567 391 19572
mp 1387 19573 3646
spec 117 390 3646
mp 19561 19574 19575
mp 18552 19557 19576
mp 977 19577 3646
intro 19578
intro 19579
gen 19580
gen 19581
mp 19499 3646 19582
mp 19395 19583 3646
intro 19584
mp 19501 19506 19585
intro 19586
mp 19504 19505 19587
intro 19588
mp 19465 19466 19589
intro 19590
mp 2592 3646 19591
* 1658 17
s 19593
= 2347 19594
imp 19595 89
all 19596
imp 19597 89
* 1 19594
+ 19599 2345
= 127 19600
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
imp 19598 19605
imp 19606 89
= 351 19594
imp 19608 89
all 19609
imp 19610 89
+ 19599 142
= 127 19612
imp 19613 89
all 19614
imp 19615 89
imp 19616 89
imp 19611 19617
imp 19618 89
* 5517 127
s 19620
= 312 19621
imp 19622 89
all 19623
imp 19624 89
* 1 19621
+ 19626 249
= 142 19627
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
imp 19625 19632
imp 19633 89
= 7 19621
imp 19635 89
all 19636
imp 19637 89
+ 19626 5
= 142 19639
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
imp 19638 19644
imp 19645 89
imp 19646 15861
imp 19634 19647
* 5643 142
s 19649
= 184 19650
imp 19651 89
all 19652
imp 19653 89
* 1 19650
+ 19655 17
= 249 19656
imp 19657 89
all 19658
imp 19659 89
imp 19660 89
imp 19654 19661
imp 19662 89
= 7 19650
imp 19664 89
all 19665
imp 19666 89
+ 19655 5
= 249 19668
imp 19669 89
all 19670
imp 19671 89
imp 19672 89
imp 19667 19673
imp 19674 89
imp 19675 119
imp 19663 19676
all 19677
= 184 622
imp 19679 89
all 19680
imp 19681 89
+ 19511 17
= 390 19683
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
imp 19682 19688
imp 19689 89
imp 19519 119
imp 19690 19691
all 19692
all 19693
= 352 700
imp 19695 89
all 19696
imp 19697 89
imp 19698 89
imp 698 19699
imp 19700 89
= 352 850
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 849 19706
imp 19707 89
imp 19708 119
imp 19701 19709
all 19710
all 19711
all 19712
spec 863 17 3646
spec 19713 5 19714
spec 19694 350 19715
spec 19678 127 19716
spec 19648 14344 19717
mp 19619 19718 3646
= 312 311
imp 19720 89
all 19721
imp 19722 89
= 5431 391
imp 19724 89
all 19725
imp 19726 89
* 391 127
s 19728
= 7 19729
imp 19730 89
all 19731
imp 19732 89
* 1 19729
+ 19734 5
= 142 19735
imp 19736 89
all 19737
imp 19738 89
imp 19739 89
imp 19733 19740
imp 19741 89
= 2104 19621
imp 19743 89
all 19744
imp 19745 89
+ 19626 2102
= 142 19747
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 19746 19752
imp 19753 89
imp 19742 19754
imp 19727 19755
imp 18552 19496
all 19757
spec 19758 142 3646
spec 19756 1 19759
spec 107 350 3646
mp 19723 19760 19761
mp 19395 19762 3646
mp 19607 19719 19763
mp 19374 19592 19764
intro 19765
mp 19377 19419 19766
intro 19767
mp 19418 3646 19768
intro 19769
gen 19770
mp 19397 19411 19771
intro 19772
dne 19773
intro 19774
mp 1371 3646 3646
intro 19776
intro 19777
mp 2378 3646 19778
intro 19779
dne 19780
mp 1371 19775 19781
intro 19782
mp 2134 3646 3646
intro 19784
intro 19785
mp 2378 3646 19786
intro 19787
dne 19788
mp 2134 19783 19789
intro 19790
mp 2379 3646 3646
intro 19792
intro 19793
mp 2381 3646 19794
intro 19795
dne 19796
mp 2379 19791 19797
intro 19798
mp 267 3646 3646
intro 19800
intro 19801
mp 2381 3646 19802
intro 19803
dne 19804
mp 267 19799 19805
intro 19806
mp 2382 19807 3646
mp 19380 3646 19808
intro 19809
gen 19810
mp 2384 3646 19811
intro 19812
dne 19813
mp 19373 3646 19814
intro 19815
gen 19816
mp 2387 3646 19817
intro 19818
dne 19819
intro 19820
gen 19821
gen 19822
gen 19823
mp 2400 19372 19824
intro 19825
= 5 51
= 17 51
= 351 19467
imp 19829 89
all 19830
imp 19831 89
+ 19472 142
= 127 19833
imp 19834 89
all 19835
imp 19836 89
imp 19837 89
imp 19832 19838
imp 19839 89
= 7 19467
imp 19841 89
all 19842
imp 19843 89
+ 19472 5
= 127 19845
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
imp 19844 19850
imp 19851 89
imp 19852 9677
imp 19840 19853
s 7309
= 184 19855
imp 19856 89
all 19857
imp 19858 89
* 1 19855
+ 19860 17
= 142 19861
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
imp 19859 19866
imp 19867 89
= 7 19855
imp 19869 89
all 19870
imp 19871 89
+ 19860 5
= 142 19873
imp 19874 89
all 19875
imp 19876 89
imp 19877 89
imp 19872 19878
imp 19879 89
imp 19880 119
imp 19868 19881
all 19882
= 390 700
imp 19884 89
all 19885
imp 19886 89
imp 19887 89
imp 698 19888
imp 19889 89
= 390 850
imp 19891 89
all 19892
imp 19893 89
imp 19894 89
imp 849 19895
imp 19896 89
imp 19897 119
imp 19890 19898
all 19899
all 19900
all 19901
spec 863 5 3646
spec 19902 1 19903
spec 861 0 19904
spec 19883 17 19905
spec 19854 51 19906
mp 1344 19907 3646
mp 267 19908 3646
intro 19909
mp 1344 3646 3646
intro 19911
intro 19912
mp 2364 3646 19913
intro 19914
dne 19915
mp 1344 19910 19916
intro 19917
mp 2363 3646 3646
intro 19919
intro 19920
mp 2364 3646 19921
intro 19922
dne 19923
mp 2363 19918 19924
intro 19925
mp 2365 3646 3646
intro 19927
intro 19928
mp 2367 3646 19929
intro 19930
dne 19931
mp 2365 19926 19932
intro 19933
mp 2367 3646 19802
intro 19935
dne 19936
mp 267 19934 19937
intro 19938
mp 2368 19939 3646
mp 19828 3646 19940
intro 19941
gen 19942
mp 2370 3646 19943
intro 19944
dne 19945
mp 19827 3646 19946
intro 19947
gen 19948
mp 2373 3646 19949
intro 19950
dne 19951
intro 19952
gen 19953
gen 19954
mp 2377 19826 19955
intro 19956
= 6921 17
spec 15733 59 3646
* 249 69
= 19960 1
* 6927 5
= 19962 1
= 19962 64
refl 6920
law 19965
subst 19964 2981 127 3646 19966
subst 19963 493 17 3646 19967
= 1 19962
* 249 70
= 12952 19970
* 9260 1
* 390 59
= 19972 19973
all 19974
spec 86 142 3646
spec 19975 5 19976
spec 19971 1 19977
subst 19969 6920 6921 19978 19966
subst 19961 6920 17 19968 19979
mp 19958 19959 19980
intro 19981
mp 15735 3646 19982
intro 19983
gen 19984
mp 496 3646 19985
intro 19986
dne 19987
mp 15701 3646 19988
intro 19989
gen 19990
mp 496 3646 19991
intro 19992
dne 19993
intro 19994
intro 19995
gen 19996
gen 19997
gen 19998
mp 2344 19957 19999
intro 20000
imp 2388 89
all 20002
imp 20003 89
imp 2333 20004
all 20005
imp 2374 89
all 20007
imp 20008 89
ind 2333
spec 20007 51 3646
spec 2087 1 3646
mp 2087 20011 20012
intro 20013
mp 20009 20010 20014
imp 19082 89
all 20016
imp 20017 89
spec 20016 2634 3646
s 6897
+ 20020 1
= 20021 18557
imp 20022 89
all 20023
imp 20024 89
+ 18562 6897
= 17 20026
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
imp 20025 20031
imp 20032 89
imp 20033 89
imp 19047 20034
imp 20035 89
imp 20036 89
imp 267 20037
imp 20038 89
imp 20039 89
all 20040
imp 20041 89
imp 20042 89
all 20043
imp 20044 89
imp 2288 20045
s 9043
+ 20047 1
= 20048 1015
imp 20049 89
all 20050
imp 20051 89
+ 1020 9043
= 17 20053
imp 20054 89
all 20055
imp 20056 89
imp 20057 89
imp 20052 20058
imp 20059 89
imp 20060 89
imp 18343 20061
imp 20062 89
imp 20063 89
imp 267 20064
imp 20065 89
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
all 20070
imp 20071 89
imp 2431 20072
all 20073
spec 2164 17 3646
spec 20074 5 20075
spec 20046 1 20076
mp 2131 20077 3646
mp 2161 20019 20078
intro 20079
mp 20018 3646 20080
intro 20081
gen 20082
mp 2332 3646 20083
intro 20084
dne 20085
intro 20086
gen 20087
mp 20006 20015 20088
gen 20089
mp 2335 20001 20090
intro 20091
imp 2244 5976
imp 523 20093
all 20094
imp 20095 89
imp 11786 20096
imp 20097 89
imp 20098 89
= 25 51
imp 20100 89
all 20101
imp 20102 89
imp 20103 246
imp 2171 246
imp 19113 2204
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
imp 2339 89
imp 2214 20111
imp 2243 20112
imp 20113 89
imp 20110 20114
imp 20115 89
imp 20116 89
imp 20105 20117
imp 20118 89
imp 20119 89
imp 20104 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
imp 20098 20125
imp 20099 246
imp 20127 89
imp 20126 20128
imp 20129 89
spec 2326 0 3646
mp 20098 3646 3646
intro 20132
dne 20133
intro 20134
mp 20126 3646 20135
mp 20127 20136 14444
intro 20137
mp 20130 20131 20138
intro 20139
mp 2328 3646 20140
intro 20141
imp 2319 89
all 20143
spec 2238 1 3646
spec 2237 5 20145
imp 2202 2794
imp 20147 89
imp 20148 89
all 20149
imp 20150 89
imp 2759 2220
imp 2213 20152
imp 20153 89
imp 20151 20154
imp 20155 89
imp 20156 89
imp 2778 20157
imp 20158 89
imp 20159 89
imp 2170 20160
imp 20161 89
imp 20162 89
all 20163
imp 20164 89
imp 3275 20165
imp 3275 89
imp 20167 206
imp 20168 89
imp 20166 20169
imp 20170 89
imp 20171 89
all 20172
imp 20173 89
spec 20172 1 3646
mp 2320 3646 16325
mp 2251 3646 3646
intro 20177
dne 20178
intro 20179
mp 2322 20176 20180
intro 20181
mp 2325 20175 20182
intro 20183
mp 20174 3646 20184
intro 20185
gen 20186
mp 20144 20146 20187
intro 20188
dne 20189
mp 2328 3646 20190
intro 20191
mp 20099 20142 20192
intro 20193
dne 20194
gen 20195
gen 20196
mp 2330 20092 20197
intro 20198
imp 2617 1476
imp 2557 2204
imp 20201 89
imp 20202 89
all 20203
imp 20204 89
imp 2214 2565
imp 2527 20206
imp 20207 89
imp 20205 20208
imp 20209 89
imp 20210 89
imp 2172 20211
imp 20212 89
imp 20213 89
imp 20200 20214
imp 20215 89
imp 20216 89
all 20217
imp 20218 89
imp 20219 89
all 20220
imp 20221 89
spec 2238 5 3646
spec 20222 1 20223
imp 2557 2290
imp 20225 89
imp 20226 89
all 20227
imp 20228 89
imp 2300 2565
imp 2527 20230
imp 20231 89
imp 20229 20232
imp 20233 89
imp 20234 89
imp 2258 20235
imp 20236 89
imp 20237 89
imp 20200 20238
imp 20239 89
imp 20240 89
all 20241
imp 20242 89
imp 20243 89
all 20244
imp 20245 89
imp 2827 89
all 20247
imp 20248 89
imp 2633 2290
imp 20250 89
imp 20251 89
all 20252
imp 20253 89
imp 20254 20232
imp 20255 89
imp 20256 89
imp 2619 20257
imp 20258 89
imp 20259 89
imp 2618 20260
imp 20261 89
imp 20262 89
all 20263
imp 20264 89
spec 20247 5 3646
spec 20263 1 3646
mp 2231 20267 3646
intro 20268
mp 20265 20266 20269
intro 20270
mp 20249 3646 20271
intro 20272
gen 20273
mp 2233 3646 20274
intro 20275
dne 20276
mp 20246 3646 20277
intro 20278
gen 20279
mp 2236 20224 20280
intro 20281
dne 20282
gen 20283
gen 20284
mp 2239 20199 20285
intro 20286
imp 617 20222
all 20288
all 20289
= 7 6
imp 20291 89
all 20292
imp 20293 89
imp 16234 20222
imp 2792 2204
imp 20296 89
imp 20297 89
all 20298
imp 20299 89
imp 2214 2804
imp 2758 20301
imp 20302 89
imp 20300 20303
imp 20304 89
imp 20305 89
imp 2172 20306
imp 20307 89
imp 20308 89
imp 2777 20309
imp 20310 89
imp 20311 89
all 20312
imp 20313 89
imp 20314 89
all 20315
imp 20316 89
imp 617 20317
all 20318
spec 20319 208 3646
spec 20295 1 20320
spec 107 208 3646
mp 20294 20321 20322
gen 20323
intro 20324
all 20295
imp 20289 20326
all 20327
imp 1245 2237
all 20329
ind 20289
spec 196 1 3646
imp 112 201
imp 455 20333
spec 13281 0 13282
spec 20334 1 20335
mp 1245 20336 3646
mp 112 20337 14382
mp 195 20332 20338
intro 20339
dne 20340
intro 20341
gen 20342
mp 20330 20331 20343
imp 2255 89
imp 2169 246
imp 1476 246
imp 18498 5335
imp 20348 89
imp 20349 89
all 20350
imp 20351 89
imp 3480 2220
imp 2213 20353
imp 20354 89
imp 20352 20355
imp 20356 89
imp 20357 89
imp 20347 20358
imp 20359 89
imp 20360 89
imp 20346 20361
imp 20362 89
imp 20363 89
all 20364
imp 20365 89
spec 20220 0 3646
imp 2255 246
= 64 5
imp 20369 89
imp 18409 20370
imp 20371 89
imp 20372 89
all 20373
imp 20374 89
imp 207 2305
imp 2299 20376
imp 20377 89
imp 20375 20378
imp 20379 89
imp 20380 89
imp 14429 20381
imp 20382 89
imp 20383 89
imp 20368 20384
imp 20385 89
spec 20364 1 3646
mp 20368 3646 14444
imp 19091 459
imp 20389 89
imp 20390 89
imp 267 20391
imp 20392 89
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
all 20397
imp 20398 89
imp 56 89
imp 20399 20400
imp 20401 89
spec 20373 51 3646
spec 2087 17 3646
mp 20399 3646 20404
spec 56 1 3646
mp 56 20405 20406
intro 20407
mp 20402 20403 20408
intro 20409
mp 20375 3646 20410
mp 20377 20411 16326
intro 20412
mp 20380 14445 20413
intro 20414
mp 20383 20388 20415
intro 20416
mp 20386 20387 20417
intro 20418
mp 20366 20367 20419
intro 20420
mp 20222 3646 20421
intro 20422
imp 2792 2290
imp 20424 89
imp 20425 89
all 20426
imp 20427 89
imp 2300 2804
imp 2758 20429
imp 20430 89
imp 20428 20431
imp 20432 89
imp 20433 89
imp 2258 20434
imp 20435 89
imp 20436 89
imp 2777 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
imp 3539 2204
imp 20446 89
imp 20447 89
all 20448
imp 20449 89
imp 2214 3387
imp 3287 20451
imp 20452 89
imp 20450 20453
imp 20454 89
imp 20455 89
imp 2172 20456
imp 20457 89
imp 20458 89
imp 3525 20459
imp 20460 89
imp 20461 89
all 20462
imp 20463 89
imp 20464 89
all 20465
imp 20466 89
imp 661 20467
spec 20468 1 3646
+ 254 1
= 20470 17
imp 20471 89
all 20472
imp 20473 89
= 7 254
imp 20475 89
all 20476
imp 20477 89
= 184 19467
imp 20479 89
all 20480
imp 20481 89
+ 19467 1
= 20483 5
imp 20484 89
all 20485
imp 20486 89
imp 20487 201
imp 20482 20488
s 55
spec 13281 20490 13282
spec 20489 5 20491
= 208 20490
= 6 1
imp 20494 201
spec 125 208 3646
spec 20495 20490 20496
= 1 254
= 254 1
+ 1 51
spec 15 1 3646
spec 14 51 20501
+ 5 51
= 1 20503
= 20503 1
+ 1 0
s 20506
s 14872
= 20508 208
add0 1
law 20510
refl 20507
law 20512
subst 20509 20506 1 20511 20513
addS 1 0
law 20515
subst 20505 20507 208 20514 20516
refl 20500
law 20518
subst 20504 20500 208 20517 20519
= 254 208
refl 20490
law 20522
subst 20521 55 1 20406 20523
subst 20499 208 20500 20520 20524
subst 20499 20500 471 20502 20525
subst 20498 20490 471 20526 20523
subst 20494 20500 471 20502 20520
subst 20494 471 20490 20527 20528
mp 20493 20497 20529
mp 20478 20492 20530
= 3085 17
imp 20532 89
all 20533
imp 20534 89
= 20470 2981
imp 20536 89
all 20537
imp 20538 89
= 20483 6927
imp 20540 89
all 20541
imp 20542 89
= 13714 5
imp 20544 89
all 20545
imp 20546 89
imp 20547 20487
imp 20543 20548
+ 19855 1
= 20550 17
imp 20551 89
all 20552
imp 20553 89
= 20550 5
imp 20555 89
all 20556
imp 20557 89
imp 123 20558
imp 20554 20559
all 20560
spec 140 20490 3646
spec 20561 493 20562
spec 20549 5 20563
= 20483 2949
imp 20565 89
all 20566
imp 20567 89
imp 123 20568
imp 480 20569
imp 2527 20570
= 20483 9260
imp 20572 89
all 20573
imp 20574 89
imp 123 20575
imp 480 20576
imp 2758 20577
all 20578
= 20483 163
imp 20580 89
all 20581
imp 20582 89
imp 123 20583
imp 480 20584
imp 2299 20585
all 20586
all 20587
spec 2100 51 3646
spec 20588 127 20589
spec 20579 1 20590
spec 20571 1 20591
imp 2169 89
imp 6513 89
imp 20594 3084
spec 795 127 3646
spec 20595 51 20596
mp 20593 20597 3646
mp 2213 20592 20598
= 2215 0
mul0 127
law 20601
subst 20600 0 1 14448 20602
subst 3090 493 0 20603 13012
mp 1476 3646 20604
intro 20605
mp 206 20606 14384
intro 20607
mp 3654 14383 20608
mp 484 20599 20609
spec 107 1 3646
mp 107 20610 20611
mp 20539 20564 20612
imp 15655 20547
spec 125 493 3646
spec 20614 5 20615
mp 2301 20616 3646
mp 20535 20613 20617
mp 20474 20531 20618
mp 617 20469 20619
imp 3555 89
all 20621
imp 20622 89
imp 10112 89
all 20624
imp 20625 89
imp 10256 89
all 20627
imp 20628 89
= 388 0
imp 9978 20630
imp 3299 20630
imp 17525 9997
all 20633
all 20634
imp 20635 19252
imp 20636 89
imp 20637 89
imp 267 20638
imp 20639 89
imp 20640 89
all 20641
imp 20642 89
imp 20643 89
all 20644
imp 20645 89
imp 20646 3505
imp 20647 89
imp 20648 89
all 20649
imp 20650 89
imp 20651 10101
imp 20652 89
imp 20653 89
imp 20632 20654
imp 20655 89
imp 20656 89
imp 20631 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
spec 20627 183 3646
= 183 0
imp 3305 20664
imp 1117 20664
imp 17481 3323
all 20667
all 20668
imp 20669 19164
imp 20670 89
imp 20671 89
imp 267 20672
imp 20673 89
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
all 20678
imp 20679 89
= 2634 249
imp 20681 89
imp 20680 20682
imp 20683 89
imp 20684 89
all 20685
imp 20686 89
imp 2759 3350
imp 3287 20688
imp 20689 89
imp 20687 20690
imp 20691 89
imp 20692 89
imp 20666 20693
imp 20694 89
imp 20695 89
imp 20665 20696
imp 20697 89
spec 20660 5 3646
mp 3305 3646 3646
intro 20700
dne 20701
intro 20702
mp 20665 3646 20703
mp 1117 3646 3646
intro 20705
dne 20706
intro 20707
mp 20666 3646 20708
imp 18552 2733
all 20710
all 20711
= 18918 18557
imp 20713 89
all 20714
imp 20715 89
+ 18562 9078
= 17 20717
imp 20718 89
all 20719
imp 20720 89
imp 20721 89
imp 20716 20722
imp 20723 89
imp 20724 89
imp 20712 20725
imp 20726 89
imp 20727 89
imp 267 20728
imp 20729 89
imp 20730 89
all 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
* 6933 5
= 20737 142
imp 20738 89
imp 20736 20739
imp 20740 89
spec 20685 6933 3646
= 17701 17488
imp 20743 89
all 20744
imp 20745 89
+ 17493 17699
= 17 20747
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
imp 20746 20752
imp 20753 89
imp 20754 89
imp 20669 20755
imp 20756 89
imp 20757 89
imp 267 20758
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
all 20764
imp 20765 89
imp 3377 20766
spec 17772 17 17773
spec 20767 1 20768
mp 2792 20769 3646
mp 20736 3646 20770
= 7006 1
* 390 64
= 6989 1
= 6989 3345
refl 20773
law 20776
subst 20775 64 127 3646 20777
subst 20774 6929 142 3646 20778
* 1 2345
= 1 6989
* 1 9260
= 6996 59
refl 20782
law 20784
subst 20783 9260 2345 9265 20785
spec 14968 5 14969
* 2760 5
= 7013 2634
refl 20788
law 20790
subst 20789 2760 6933 14974 20791
= 1 7013
spec 6947 5 14979
subst 20793 20788 20773 20794 20791
subst 20774 20788 20737 20792 20795
subst 20774 20737 20782 20787 20796
subst 20774 20782 20780 20786 20797
subst 20781 20773 20780 20798 20777
subst 20772 20782 20780 20786 20787
subst 20772 20780 20773 20799 20800
subst 20772 20773 142 20779 20801
mp 20738 20771 20802
intro 20803
mp 20741 20742 20804
intro 20805
mp 20687 3646 20806
mp 3287 3646 3646
= 3345 0
refl 127
law 20810
subst 12550 127 0 3646 20811
mul0 390
law 20813
subst 20809 0 127 20812 20814
= 1 18065
refl 6929
law 20817
subst 20816 6929 142 3646 20818
subst 14176 6929 0 20815 20819
mp 1117 3646 20820
intro 20821
mp 2300 20808 20822
intro 20823
intro 20824
mp 20689 20807 20825
intro 20826
mp 20692 20709 20827
intro 20828
mp 20695 20704 20829
intro 20830
mp 20698 20699 20831
intro 20832
mp 20662 20663 20833
intro 20834
intro 20835
mp 2203 3646 3646
intro 20837
intro 20838
mp 20296 3646 20839
intro 20840
dne 20841
mp 2203 20836 20842
intro 20843
mp 2792 3646 3646
intro 20845
intro 20846
mp 20296 3646 20847
intro 20848
dne 20849
mp 2792 20844 20850
intro 20851
mp 20297 20852 3646
mp 20629 3646 20853
intro 20854
gen 20855
mp 20299 3646 20856
intro 20857
dne 20858
intro 20859
mp 20302 3646 3646
intro 20861
intro 20862
mp 20304 3646 20863
intro 20864
dne 20865
mp 20302 20860 20866
intro 20867
mp 20300 3646 3646
intro 20869
intro 20870
mp 20304 3646 20871
intro 20872
dne 20873
mp 20300 20868 20874
intro 20875
mp 20305 3646 3646
intro 20877
intro 20878
mp 20307 3646 20879
intro 20880
dne 20881
mp 20305 20876 20882
intro 20883
mp 20307 3646 17008
intro 20885
dne 20886
mp 2172 20884 20887
intro 20888
mp 20308 3646 3646
intro 20890
intro 20891
mp 20310 3646 20892
intro 20893
dne 20894
mp 20308 20889 20895
intro 20896
mp 2777 3646 3646
intro 20898
intro 20899
mp 20310 3646 20900
intro 20901
dne 20902
mp 2777 20897 20903
intro 20904
mp 20311 20905 3646
mp 20626 3646 20906
intro 20907
gen 20908
mp 20313 3646 20909
intro 20910
dne 20911
mp 20623 3646 20912
intro 20913
gen 20914
mp 20316 20620 20915
intro 20916
dne 20917
mp 20445 3646 20918
intro 20919
gen 20920
mp 2303 3646 20921
intro 20922
dne 20923
mp 20222 3646 20924
intro 20925
mp 2305 20423 20926
intro 20927
dne 20928
mp 20222 3646 20929
intro 20930
mp 206 3646 3646
intro 20932
dne 20933
intro 20934
intro 20935
mp 20377 20411 20936
intro 20937
mp 20380 14445 20938
intro 20939
mp 20383 20388 20940
intro 20941
mp 20386 20387 20942
intro 20943
mp 20366 20367 20944
intro 20945
mp 20222 3646 20946
intro 20947
mp 207 20931 20948
intro 20949
dne 20950
mp 20222 3646 20951
intro 20952
imp 868 11786
imp 2213 20954
spec 11791 17 11792
spec 20955 51 20956
mp 2299 20957 3646
mp 2255 20958 3646
mp 11781 11782 20959
intro 20960
dne 20961
intro 20962
intro 20963
mp 20377 20411 20964
intro 20965
mp 20380 14445 20966
intro 20967
mp 20383 20388 20968
intro 20969
mp 20386 20387 20970
intro 20971
mp 20366 20367 20972
intro 20973
mp 20222 3646 20974
intro 20975
mp 20345 20953 20976
intro 20977
dne 20978
intro 20979
imp 3043 20467
spec 20981 1 3646
imp 136 201
imp 970 20983
spec 13281 5 13282
spec 20984 17 20985
mp 617 20986 3646
= 389 6
imp 20988 89
all 20989
imp 20990 89
imp 20991 136
spec 507 5 3646
spec 20992 17 20993
mp 819 20994 3646
mp 613 20987 20995
mp 661 20982 20996
intro 20997
gen 20998
mp 20319 20980 20999
intro 21000
gen 21001
intro 21002
gen 21003
mp 20328 20344 21004
mp 20290 20325 21005
gen 21006
mp 2239 20287 21007
intro 21008
s 12813
+ 21010 1
= 21011 18557
imp 21012 89
all 21013
imp 21014 89
+ 18562 12813
= 17 21016
imp 21017 89
all 21018
imp 21019 89
imp 21020 89
imp 21015 21021
imp 21022 89
imp 21023 89
imp 19047 21024
imp 21025 89
imp 21026 89
imp 267 21027
imp 21028 89
imp 21029 89
all 21030
imp 21031 89
imp 21032 89
all 21033
imp 21034 89
s 6875
+ 21036 1
= 21037 17488
imp 21038 89
all 21039
imp 21040 89
+ 17493 6875
= 17 21042
imp 21043 89
all 21044
imp 21045 89
imp 21046 89
imp 21041 21047
imp 21048 89
imp 21049 89
imp 19151 21050
imp 21051 89
imp 21052 89
imp 267 21053
imp 21054 89
imp 21055 89
all 21056
imp 21057 89
imp 21058 89
all 21059
imp 21060 89
= 7 619
imp 21062 89
all 21063
imp 21064 89
* 1 619
+ 21066 5
= 390 21067
imp 21068 89
all 21069
imp 21070 89
imp 21071 89
imp 21065 21072
imp 21073 89
imp 21074 287
imp 17481 21075
all 21076
all 21077
imp 21078 89
imp 21049 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
imp 21084 89
all 21085
imp 764 287
imp 17525 21087
all 21088
all 21089
imp 21090 89
imp 19251 21091
imp 21092 89
imp 21093 89
all 21094
imp 21095 89
imp 21096 89
all 21097
imp 21098 89
= 342 923
imp 21100 89
all 21101
imp 21102 89
imp 21103 89
imp 921 21104
imp 21105 89
imp 21106 287
imp 915 21107
all 21108
all 21109
imp 21110 89
imp 911 21111
imp 21112 89
imp 21113 89
all 21114
imp 21115 89
imp 21116 89
all 21117
imp 21118 89
all 21119
all 21120
spec 946 5 3646
spec 21121 1 21122
spec 944 388 21123
spec 21099 3198 21124
s 6885
+ 21126 1
= 21127 17533
imp 21128 89
all 21129
imp 21130 89
+ 17538 6885
= 17 21132
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
imp 21131 21137
imp 21138 89
imp 21139 89
imp 19239 21140
imp 21141 89
imp 21142 89
imp 267 21143
imp 21144 89
imp 21145 89
all 21146
imp 21147 89
imp 21148 89
all 21149
imp 21150 89
imp 17583 2733
all 21152
all 21153
s 5359
+ 21155 1
= 21156 17588
imp 21157 89
all 21158
imp 21159 89
+ 17593 5359
= 17 21161
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
imp 21160 21166
imp 21167 89
imp 21168 89
imp 21154 21169
imp 21170 89
imp 21171 89
imp 267 21172
imp 21173 89
imp 21174 89
all 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
= 127 260
imp 21181 89
all 21182
imp 21183 89
imp 21184 89
imp 258 21185
imp 21186 89
= 249 2535
imp 21188 89
all 21189
imp 21190 89
imp 21191 89
imp 2534 21192
imp 21193 89
imp 19404 21194
imp 17525 21195
all 21196
all 21197
= 127 21132
imp 21199 89
all 21200
imp 21201 89
imp 21202 89
imp 21131 21203
imp 21204 89
imp 21205 89
imp 21198 21206
imp 21207 89
imp 21208 89
imp 21187 21209
imp 21210 89
imp 21211 89
all 21212
imp 21213 89
spec 21178 5 3646
spec 21212 1 3646
= 252 19855
imp 21217 89
all 21218
imp 21219 89
+ 19860 51
= 142 21221
imp 21222 89
all 21223
imp 21224 89
imp 21225 89
imp 21220 21226
imp 21227 89
= 471 391
imp 21229 89
all 21230
imp 21231 89
= 471 353
imp 21233 89
all 21234
imp 21235 89
* 51 142
s 21237
= 7 21238
imp 21239 89
all 21240
imp 21241 89
* 1 21238
+ 21243 5
= 249 21244
imp 21245 89
all 21246
imp 21247 89
imp 21248 89
imp 21242 21249
imp 21250 89
imp 21251 19852
imp 21236 21252
spec 21077 0 3646
spec 21253 51 21254
spec 475 249 3646
mp 21232 21255 21256
mp 21228 21257 3646
mp 267 3646 21258
= 5 352
imp 21260 89
* 291 249
s 21262
= 2175 21263
imp 21264 89
all 21265
imp 21266 89
* 1 21263
+ 21268 2173
= 390 21269
imp 21270 89
all 21271
imp 21272 89
imp 21273 89
imp 21267 21274
imp 21275 89
+ 291 1
= 21277 314
imp 21278 89
all 21279
imp 21280 89
+ 19520 1
= 21282 1058
imp 21283 89
all 21284
imp 21285 89
* 19520 390
s 21287
= 7 21288
imp 21289 89
all 21290
imp 21291 89
* 1 21288
+ 21293 5
= 352 21294
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
imp 21292 21299
imp 21300 89
* 19520 142
s 21302
= 7 21303
imp 21304 89
all 21305
imp 21306 89
* 1 21303
+ 21308 5
= 249 21309
imp 21310 89
all 21311
imp 21312 89
imp 21313 89
imp 21307 21314
imp 21315 89
imp 21301 21316
imp 21286 21317
imp 930 21074
imp 17583 21319
all 21320
spec 21321 6 3646
spec 21318 6931 21322
= 21282 6
imp 21324 89
all 21325
imp 21326 89
imp 13278 21327
spec 190 6 3646
spec 21328 352 21329
mp 384 21330 3646
mp 21281 21323 21331
* 388 390
s 21333
= 7 21334
imp 21335 89
all 21336
imp 21337 89
* 1 21334
+ 21339 5
= 352 21340
imp 21341 89
all 21342
imp 21343 89
imp 21344 89
imp 21338 21345
imp 21346 89
= 2530 21288
imp 21348 89
all 21349
imp 21350 89
+ 21293 2528
= 352 21352
imp 21353 89
all 21354
imp 21355 89
imp 21356 89
imp 21351 21357
imp 21358 89
imp 21347 21359
imp 13990 21360
* 291 352
s 21362
= 2720 21363
imp 21364 89
all 21365
imp 21366 89
* 1 21363
+ 21368 2718
= 313 21369
imp 21370 89
all 21371
imp 21372 89
imp 21373 89
imp 21367 21374
imp 21375 89
imp 930 21376
imp 272 21377
all 21378
spec 21379 5 3646
spec 21361 1 21380
mp 384 21381 3646
all 21321
imp 1932 963
all 21384
all 21385
= 389 1058
imp 21387 89
all 21388
imp 21389 89
imp 857 21347
imp 21390 21391
imp 21386 21392
* 183 342
s 21394
= 7 21395
imp 21396 89
all 21397
imp 21398 89
* 1 21395
+ 21400 5
= 268 21401
imp 21402 89
all 21403
imp 21404 89
imp 21405 89
imp 21399 21406
imp 21407 89
imp 21408 930
imp 1598 21409
all 21410
all 21411
imp 21074 930
imp 17583 21413
imp 21412 21414
all 21415
* 183 268
s 21417
= 7 21418
imp 21419 89
all 21420
imp 21421 89
* 1 21418
+ 21423 5
= 1050 21424
imp 21425 89
all 21426
imp 21427 89
imp 21428 89
imp 21422 21429
imp 21430 89
imp 21431 962
imp 749 21432
all 21433
all 21434
imp 764 962
imp 970 21436
imp 21435 21437
all 21438
all 21439
* 183 1050
s 21441
= 7 21442
imp 21443 89
all 21444
imp 21445 89
* 1 21442
+ 21447 5
= 1171 21448
imp 21449 89
all 21450
imp 21451 89
imp 21452 89
imp 21446 21453
imp 21454 89
= 268 757
imp 21456 89
all 21457
imp 21458 89
imp 21459 89
imp 755 21460
imp 21461 89
imp 21455 21462
imp 749 21463
all 21464
all 21465
= 313 876
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
imp 874 21471
imp 21472 89
imp 21473 21408
imp 970 21474
imp 21466 21475
all 21476
all 21477
all 21478
* 183 1171
s 21480
= 7 21481
imp 21482 89
all 21483
imp 21484 89
* 1 21481
+ 21486 5
= 1134 21487
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
imp 21485 21492
imp 21493 89
imp 21494 764
imp 749 21495
all 21496
all 21497
imp 977 21431
imp 970 21499
imp 21498 21500
all 21501
all 21502
all 21503
all 21504
= 1163 955
imp 21506 89
all 21507
imp 21508 89
imp 21509 89
imp 953 21510
imp 21511 89
imp 21512 764
imp 749 21513
all 21514
all 21515
= 1171 757
imp 21517 89
all 21518
imp 21519 89
imp 21520 89
imp 755 21521
imp 21522 89
imp 977 21523
imp 970 21524
imp 21516 21525
all 21526
all 21527
all 21528
all 21529
all 21530
spec 986 249 3646
spec 21531 142 21532
spec 21505 127 21533
spec 21479 17 21534
spec 21440 353 21535
spec 21416 5 21536
spec 21393 1 21537
mp 21383 21538 3646
mp 17481 21539 3646
mp 287 21540 3646
mp 21074 21382 21541
mp 21276 21332 21542
intro 21543
= 25 313
imp 21545 89
all 21546
imp 21547 89
imp 3091 13278
imp 136 21549
spec 225 5 3646
spec 21550 352 21551
spec 20992 352 20993
mp 17481 21553 3646
mp 21548 21552 21554
mp 21261 21555 3646
mp 384 21544 21556
mp 2187 3646 21557
intro 21558
* 17 268
s 21560
+ 21561 1
s 6
* 21563 142
s 21564
= 21562 21565
imp 21566 89
all 21567
imp 21568 89
* 1 21565
+ 21570 21560
= 249 21571
imp 21572 89
all 21573
imp 21574 89
imp 21575 89
imp 21569 21576
imp 21577 89
subst 2245 5 352 3646 9502
* 1936 142
s 21580
= 2530 21581
imp 21582 89
all 21583
imp 21584 89
* 1 21581
+ 21586 2528
= 249 21587
imp 21588 89
all 21589
imp 21590 89
imp 21591 89
imp 21585 21592
imp 21593 89
s 6865
= 7 21595
imp 21596 89
all 21597
imp 21598 89
* 1 21595
+ 21600 5
= 142 21601
imp 21602 89
all 21603
imp 21604 89
imp 21605 89
imp 21599 21606
imp 21607 89
= 1112 21595
imp 21609 89
all 21610
imp 21611 89
+ 21600 352
= 142 21613
imp 21614 89
all 21615
imp 21616 89
imp 21617 89
imp 21612 21618
imp 21619 89
s 6866
= 5745 21621
imp 21622 89
all 21623
imp 21624 89
* 1 21621
+ 21626 313
= 249 21627
imp 21628 89
all 21629
imp 21630 89
imp 21631 89
imp 21625 21632
imp 21633 89
= 7 21621
imp 21635 89
all 21636
imp 21637 89
+ 21626 5
= 249 21639
imp 21640 89
all 21641
imp 21642 89
imp 21643 89
imp 21638 21644
imp 21645 89
imp 21646 14290
imp 21634 21647
= 184 7353
imp 21649 89
all 21650
imp 21651 89
* 1 7353
+ 21653 17
= 390 21654
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
imp 21652 21659
imp 21660 89
= 7 7353
imp 21662 89
all 21663
imp 21664 89
+ 21653 5
= 390 21666
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
imp 21665 21671
imp 21672 89
imp 21673 119
imp 21661 21674
all 21675
= 184 21334
imp 21677 89
all 21678
imp 21679 89
+ 21339 17
= 352 21681
imp 21682 89
all 21683
imp 21684 89
imp 21685 89
imp 21680 21686
imp 21687 89
imp 21347 119
imp 21688 21689
all 21690
all 21691
= 313 700
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
imp 698 21697
imp 21698 89
= 313 850
imp 21700 89
all 21701
imp 21702 89
imp 21703 89
imp 849 21704
imp 21705 89
imp 21706 119
imp 21699 21707
all 21708
all 21709
all 21710
spec 863 127 3646
spec 21711 17 21712
spec 21692 352 21713
spec 21676 390 21714
spec 21648 1 21715
* 314 249
s 21717
= 1112 21718
imp 21719 89
all 21720
imp 21721 89
* 1 21718
+ 21723 352
= 390 21724
imp 21725 89
all 21726
imp 21727 89
imp 21728 89
imp 21722 21729
imp 21730 89
= 5745 314
imp 21732 89
all 21733
imp 21734 89
= 7515 1058
imp 21736 89
all 21737
imp 21738 89
* 1058 390
s 21740
= 7 21741
imp 21742 89
all 21743
imp 21744 89
* 1 21741
+ 21746 5
= 352 21747
imp 21748 89
all 21749
imp 21750 89
imp 21751 89
imp 21745 21752
imp 21753 89
imp 21754 21646
imp 21739 21755
spec 21321 352 3646
spec 21756 390 21757
spec 107 353 3646
mp 21735 21758 21759
mp 21731 21760 3646
mp 21620 21716 21761
= 184 663
imp 21763 89
all 21764
imp 21765 89
* 1 663
+ 21767 17
= 249 21768
imp 21769 89
all 21770
imp 21771 89
imp 21772 89
imp 21766 21773
imp 21774 89
subst 21775 5 352 3646 3646
mp 21608 21762 21776
subst 21594 390 1 21777 3646
subst 21578 352 5 21579 21778
mp 2187 3646 21779
intro 21780
mp 21261 21559 21781
intro 21782
dne 21783
intro 21784
intro 21785
gen 21786
gen 21787
mp 19151 3646 21788
mp 21049 21789 3646
intro 21790
mp 21052 21259 21791
intro 21792
mp 21055 21216 21793
intro 21794
mp 21214 21215 21795
intro 21796
intro 21797
mp 21078 3646 3646
intro 21799
intro 21800
mp 21080 3646 21801
intro 21802
dne 21803
mp 21078 21798 21804
intro 21805
mp 21049 3646 3646
intro 21807
intro 21808
mp 21080 3646 21809
intro 21810
dne 21811
mp 21049 21806 21812
intro 21813
mp 21081 21814 3646
mp 21180 3646 21815
intro 21816
gen 21817
mp 21083 3646 21818
intro 21819
dne 21820
mp 21151 3646 21821
intro 21822
gen 21823
mp 21086 21125 21824
intro 21825
dne 21826
intro 21827
mp 911 3646 3646
intro 21829
intro 21830
mp 2121 3646 21831
intro 21832
dne 21833
mp 911 21828 21834
intro 21835
mp 2120 3646 3646
intro 21837
intro 21838
mp 2121 3646 21839
intro 21840
dne 21841
mp 2120 21836 21842
intro 21843
mp 2122 3646 3646
intro 21845
intro 21846
mp 2124 3646 21847
intro 21848
dne 21849
mp 2122 21844 21850
intro 21851
mp 2124 3646 19802
intro 21853
dne 21854
mp 267 21852 21855
intro 21856
mp 2125 21857 3646
mp 21061 3646 21858
intro 21859
gen 21860
mp 2127 3646 21861
intro 21862
dne 21863
mp 21035 3646 21864
intro 21865
gen 21866
mp 2130 3646 21867
intro 21868
dne 21869
intro 21870
gen 21871
gen 21872
gen 21873
mp 2165 21009 21874
intro 21875
+ 5361 1
= 21877 163
imp 21878 89
all 21879
imp 21880 89
= 2090 5361
imp 21882 89
all 21883
imp 21884 89
= 2442 5362
imp 21886 89
all 21887
imp 21888 89
+ 5362 1
= 21890 5
imp 21891 89
all 21892
imp 21893 89
= 2442 5
imp 21895 89
all 21896
imp 21897 89
imp 21894 21898
imp 21889 21899
= 18628 17
imp 21901 89
all 21902
imp 21903 89
= 18628 5
imp 21905 89
all 21906
imp 21907 89
imp 123 21908
imp 21904 21909
all 21910
s 163
spec 140 21912 3646
spec 21911 3634 21913
spec 21900 70 21914
+ 161 51
+ 21916 1
= 21917 5361
imp 21918 89
all 21919
imp 21920 89
= 2090 21916
imp 21922 89
all 21923
imp 21924 89
+ 2440 51
= 2442 21926
imp 21927 89
all 21928
imp 21929 89
+ 21926 1
= 21931 5
imp 21932 89
all 21933
imp 21934 89
imp 21935 21898
imp 21930 21936
+ 163 51
spec 21911 21938 21913
spec 21937 3634 21939
= 21912 21938
= 2089 1
imp 21942 21898
spec 125 21912 3646
spec 21943 21938 21944
+ 51 12090
= 1 21916
= 21916 1
+ 12090 51
+ 3198 1
+ 1 3198
= 21950 21951
spec 15 12090 3646
spec 21952 51 21953
= 21916 20500
refl 21938
law 21956
subst 21955 163 12090 17971 21957
subst 21948 21949 21946 21954 21958
subst 21947 21938 21946 21959 21957
s 12090
+ 3198 51
= 1 21962
= 21962 1
+ 12090 0
s 21965
+ 3198 0
s 21967
= 21968 208
add0 12090
law 21970
refl 21966
law 21972
subst 21969 21965 12090 21971 21973
addS 12090 0
law 21975
subst 21964 21966 21961 21974 21976
refl 21949
law 21978
subst 21963 21949 21961 21977 21979
= 2089 208
refl 21912
law 21982
subst 21981 163 12090 17971 21983
subst 21942 21961 21949 21980 21984
subst 21942 21949 21946 21954 21985
subst 21942 21946 21938 21960 21986
mp 21941 21945 21987
mp 21925 21940 21988
+ 161 17
+ 21990 1
= 21991 5361
imp 21992 89
all 21993
imp 21994 89
= 21917 21990
imp 21996 89
all 21997
imp 21998 89
+ 2440 127
= 21931 22000
imp 22001 89
all 22002
imp 22003 89
+ 22000 1
= 22005 5
imp 22006 89
all 22007
imp 22008 89
imp 22009 21935
imp 22004 22010
+ 18626 51
+ 22012 1
= 22013 17
imp 22014 89
all 22015
imp 22016 89
= 22013 5
imp 22018 89
all 22019
imp 22020 89
imp 123 22021
imp 22017 22022
all 22023
+ 163 5
spec 140 21938 3646
spec 22024 22025 22026
spec 22011 3634 22027
= 162 161
imp 22029 89
all 22030
imp 22031 89
+ 2440 1
= 22033 2440
imp 22034 89
all 22035
imp 22036 89
+ 2440 5
= 21931 22038
imp 22039 89
all 22040
imp 22041 89
imp 484 22042
imp 22037 22043
+ 18626 1
= 22045 18626
imp 22046 89
all 22047
imp 22048 89
+ 18626 17
+ 22050 1
+ 18626 5
= 22051 22052
imp 22053 89
all 22054
imp 22055 89
imp 123 22056
imp 22049 22057
all 22058
+ 7184 1
= 22060 127
imp 22061 89
all 22062
imp 22063 89
+ 7184 17
+ 22065 1
= 22066 150
imp 22067 89
all 22068
imp 22069 89
imp 123 22070
imp 22064 22071
all 22072
all 22073
spec 159 163 3646
spec 22074 163 22075
spec 22059 51 22076
spec 22044 5 22077
spec 107 163 3646
mp 22032 22078 22079
mp 480 22080 3646
mp 21999 22028 22081
= 22025 3634
= 21990 1
imp 22084 22009
spec 125 22025 3646
spec 22085 3634 22086
+ 5 12090
= 1 5361
= 5361 1
* 9619 5
* 18782 17
= 22092 1
+ 253 163
+ 7307 161
= 22095 1
+ 5 163
+ 17 161
= 22098 25
refl 22097
law 22100
subst 22099 163 12090 17971 22101
+ 1 161
= 22095 22103
spec 56 5 3646
refl 22094
law 22106
subst 22104 253 5 22105 22107
subst 22096 22097 22088 22102 22108
* 18782 1
+ 55 2215
= 22110 22111
spec 7332 127 7333
spec 22112 5 22113
subst 22093 22094 22088 22109 22114
= 5361 2634
refl 3634
law 22117
subst 22116 388 9619 9647 22118
subst 22090 22091 22088 22115 22119
subst 22089 3634 22088 22120 22118
+ 12090 5
spec 21952 5 21953
= 21990 42
refl 22025
law 22125
subst 22124 163 12090 17971 22126
subst 22084 22122 22088 22123 22127
subst 22084 22088 3634 22121 22128
mp 22083 22087 22129
mp 21995 22082 22130
mp 21921 21989 22131
mp 21885 21915 22132
= 21890 2981
imp 22134 89
all 22135
imp 22136 89
imp 136 22137
imp 1475 22138
* 391 17
+ 22140 1
= 22141 2949
imp 22142 89
all 22143
imp 22144 89
imp 123 22145
imp 5435 22146
all 22147
+ 6868 1
= 22149 163
imp 22150 89
all 22151
imp 22152 89
imp 123 22153
imp 17635 22154
all 22155
all 22156
spec 172 388 3646
spec 22157 17 22158
spec 22148 5 22159
spec 22139 1 22160
mp 1780 22161 3646
mp 123 22162 3646
mp 21881 22133 22163
intro 22164
intro 22165
intro 22166
gen 22167
gen 22168
gen 22169
gen 22170
mp 2101 21876 22171
intro 22172
= 51 260
imp 22174 89
all 22175
imp 22176 89
imp 22177 89
imp 258 22178
imp 22179 89
= 51 280
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
imp 278 22185
imp 22186 89
s 12150
+ 22188 1
= 22189 293
imp 22190 89
all 22191
imp 22192 89
+ 298 12150
= 51 22194
imp 22195 89
all 22196
imp 22197 89
imp 22198 89
imp 22193 22199
imp 22200 89
imp 22187 22201
imp 455 22202
all 22203
all 22204
imp 22180 89
imp 22205 22206
imp 22207 89
imp 22208 89
imp 22180 22209
imp 22210 89
imp 22211 89
all 22212
imp 22213 89
spec 2085 51 3646
* 51 51
s 22216
= 252 22217
imp 22218 89
all 22219
imp 22220 89
* 1 22217
+ 22222 51
= 51 22223
imp 22224 89
all 22225
imp 22226 89
imp 22227 89
imp 22221 22228
imp 22229 89
* 183 51
s 22231
= 7 22232
imp 22233 89
all 22234
imp 22235 89
* 1 22232
+ 22237 5
= 51 22238
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
imp 22236 22243
imp 22244 89
+ 21961 1
* 291 51
s 22247
= 22246 22248
imp 22249 89
all 22250
imp 22251 89
* 1 22248
+ 22253 12090
= 51 22254
imp 22255 89
all 22256
imp 22257 89
imp 22258 89
imp 22252 22259
imp 22260 89
imp 22245 22261
imp 455 22262
all 22263
all 22264
imp 22230 89
imp 22265 22266
imp 22267 89
imp 22268 89
imp 22230 22269
imp 22270 89
spec 22212 51 3646
+ 251 0
= 22273 22217
spec 22219 0 3646
= 22273 1
+ 51 51
= 1 22217
= 22217 1
= 1 22277
= 22277 1
+ 51 0
s 22282
= 22283 208
add0 51
law 22285
refl 22283
law 22287
subst 22284 22282 51 22286 22288
addS 51 0
law 22290
subst 22281 22283 251 22289 22291
refl 22277
law 22293
subst 22280 22277 251 22292 22294
= 22217 208
spec 56 51 3646
refl 22217
law 22298
subst 22296 22216 51 22297 22299
subst 22279 251 22277 22295 22300
subst 22278 22217 22277 22301 22299
+ 22277 0
add0 22277
law 22304
= 22273 20506
refl 22273
law 22307
subst 22306 251 22277 22295 22308
subst 22276 22303 22277 22305 22309
subst 22276 22277 22217 22302 22310
mp 22274 22275 22311
intro 22312
mp 22221 3646 22313
* 0 22217
+ 22315 51
= 51 22316
spec 22225 0 3646
= 1 22316
= 22316 1
+ 0 51
spec 3 51 3646
= 22316 20500
= 22315 1
* 0 22277
spec 49 22277 3646
= 22315 48
refl 22315
law 22328
subst 22327 22217 22277 22301 22329
subst 22324 22325 0 22326 22330
refl 22316
law 22332
subst 22323 22315 0 22331 22333
subst 22320 22321 51 22322 22334
subst 22319 22316 51 22335 22333
mp 22317 22318 22336
intro 22337
mp 22227 22314 22338
intro 22339
mp 22230 3646 22340
= 184 17
imp 22342 89
all 22343
imp 22344 89
spec 196 5 3646
= 389 0
imp 22347 89
all 22348
imp 22349 89
imp 112 13278
imp 22350 22351
spec 19570 0 19571
spec 22352 5 22353
mp 455 22354 3646
mp 6621 22355 6671
mp 22345 22346 22356
intro 22357
dne 22358
intro 22359
intro 22360
gen 22361
gen 22362
mp 22265 3646 22363
mp 22230 22364 22340
intro 22365
mp 22268 22341 22366
intro 22367
mp 22271 22272 22368
intro 22369
mp 22214 22215 22370
intro 22371
gen 22372
mp 2088 22173 22373
intro 22374
= 21282 17
imp 22376 89
all 22377
imp 22378 89
imp 22379 206
= 1048 391
= 312 1938
imp 22382 89
all 22383
imp 22384 89
+ 1943 249
= 17 22386
imp 22387 89
all 22388
imp 22389 89
imp 22390 89
imp 22385 22391
imp 22392 89
imp 22393 89
imp 1935 22394
imp 22395 89
imp 22396 89
imp 267 22397
imp 22398 89
imp 22399 89
all 22400
imp 22401 89
imp 22402 89
all 22403
imp 22404 89
imp 22405 1750
imp 22406 89
imp 22407 89
imp 22381 22408
imp 22409 89
imp 22410 89
all 22411
imp 22412 89
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
imp 22419 89
all 22420
imp 22421 89
imp 13186 22422
imp 22423 89
imp 22380 22424
imp 22425 89
imp 22426 89
all 22427
imp 22428 89
all 22429
imp 2056 22430
all 22431
imp 480 206
= 1048 0
= 312 254
imp 22435 89
all 22436
imp 22437 89
+ 259 249
= 17 22439
imp 22440 89
all 22441
imp 22442 89
imp 22443 89
imp 22438 22444
imp 22445 89
imp 22446 89
imp 458 22447
imp 22448 89
imp 22449 89
imp 267 22450
imp 22451 89
imp 22452 89
all 22453
imp 22454 89
imp 22455 89
all 22456
imp 22457 89
imp 22458 1750
imp 22459 89
imp 22460 89
imp 22434 22461
imp 22462 89
imp 22463 89
all 22464
imp 22465 89
imp 22466 89
all 22467
imp 22468 89
imp 22469 89
all 22470
imp 22471 89
imp 22472 89
all 22473
imp 22474 89
imp 13195 22475
imp 22476 89
imp 22433 22477
imp 22478 89
imp 22479 89
all 22480
imp 22481 89
all 22482
ind 2056
imp 484 246
imp 22458 427
imp 22486 89
imp 22487 89
imp 10800 22488
imp 22489 89
imp 22490 89
all 22491
imp 22492 89
imp 22493 89
all 22494
imp 22495 89
imp 22496 89
all 22497
imp 22498 89
imp 22499 89
all 22500
imp 22501 89
imp 2837 22502
imp 22503 89
imp 22485 22504
imp 22505 89
spec 22480 0 3646
imp 484 22506
spec 450 0 3646
spec 22508 1 22509
mp 484 22510 14387
mp 22506 22507 22511
intro 22512
mp 22482 3646 22513
intro 22514
imp 484 1246
imp 22458 1895
imp 22517 89
imp 22518 89
imp 10800 22519
imp 22520 89
imp 22521 89
all 22522
imp 22523 89
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
all 22528
imp 22529 89
imp 22530 89
all 22531
imp 22532 89
imp 2837 22533
imp 22534 89
imp 22516 22535
imp 22536 89
spec 22480 51 3646
spec 1327 0 3646
subst 22537 0 1 14448 22539
mp 22537 22538 22540
intro 22541
mp 22482 3646 22542
intro 22543
mp 207 22515 22544
intro 22545
dne 22546
gen 22547
mp 22483 22484 22548
spec 213 1 3646
mp 207 22550 3646
= 1988 127
imp 22552 89
all 22553
imp 22554 89
imp 22555 206
= 1786 353
imp 2022 1863
imp 22558 89
imp 22559 89
imp 22557 22560
imp 22561 89
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
all 22566
imp 22567 89
imp 22568 89
all 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
imp 13272 22574
imp 22575 89
imp 22556 22576
imp 22577 89
imp 22578 89
all 22579
imp 22580 89
= 312 17
imp 22582 89
all 22583
imp 22584 89
imp 22585 206
= 1048 313
imp 1518 1750
imp 22588 89
imp 22589 89
imp 22587 22590
imp 22591 89
imp 22592 89
all 22593
imp 22594 89
imp 22595 89
all 22596
imp 22597 89
imp 22598 89
all 22599
imp 22600 89
imp 22601 89
all 22602
imp 22603 89
imp 13257 22604
imp 22605 89
imp 22586 22606
imp 22607 89
imp 22608 89
all 22609
imp 22610 89
spec 22611 1 3646
= 1659 142
imp 22613 89
all 22614
imp 22615 89
imp 22616 206
= 143 311
imp 22618 89
all 22619
imp 22620 89
= 1482 314
imp 1700 9438
imp 22623 89
imp 22624 89
imp 22622 22625
imp 22626 89
imp 22627 89
all 22628
imp 22629 89
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
imp 22636 89
all 22637
imp 22638 89
imp 22621 22639
imp 22640 89
imp 22617 22641
imp 22642 89
imp 22643 89
all 22644
imp 22645 89
= 312 388
imp 22647 89
all 22648
imp 22649 89
imp 22650 206
= 1927 313
imp 1518 1966
imp 22653 89
imp 22654 89
imp 22652 22655
imp 22656 89
imp 22657 89
all 22658
imp 22659 89
imp 22660 89
all 22661
imp 22662 89
imp 22663 89
all 22664
imp 22665 89
imp 22666 89
all 22667
imp 22668 89
imp 3074 22669
imp 22670 89
imp 22651 22671
imp 22672 89
imp 22673 89
all 22674
imp 9492 89
all 22676
imp 22677 89
spec 22678 6 3646
= 5518 249
imp 22680 89
all 22681
imp 22682 89
imp 22683 206
= 2613 391
imp 22685 89
all 22686
imp 22687 89
= 5437 1058
imp 5565 6445
imp 22690 89
imp 22691 89
imp 22689 22692
imp 22693 89
imp 22694 89
all 22695
imp 22696 89
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
all 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
imp 22688 22706
imp 22707 89
imp 22684 22708
imp 22709 89
imp 22710 89
all 22711
imp 22712 89
imp 22616 231
imp 1553 1707
imp 22715 89
imp 22716 89
imp 1700 22717
imp 22718 89
imp 22719 89
imp 22622 22720
imp 22721 89
imp 22722 89
all 22723
imp 22724 89
imp 22725 89
all 22726
imp 22727 89
imp 22728 89
all 22729
imp 22730 89
imp 22731 89
all 22732
imp 22733 89
imp 22621 22734
imp 22735 89
imp 22714 22736
imp 22737 89
spec 22711 8 3646
= 5518 5
imp 22740 89
all 22741
imp 22742 89
= 18 0
imp 22743 22744
= 8 391
imp 22746 89
all 22747
imp 22748 89
= 248 1058
* 59 3846
= 22751 17
imp 22752 89
imp 418 22753
imp 22754 89
imp 22755 89
imp 380 22756
imp 22757 89
imp 22758 89
imp 5565 22759
imp 22760 89
imp 22761 89
imp 22750 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
imp 22767 89
all 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
imp 22773 89
all 22774
imp 22775 89
imp 22749 22776
imp 22777 89
imp 22745 22778
imp 22779 89
subst 12550 127 183 3646 20811
= 312 127
imp 22782 89
all 22783
imp 22784 89
imp 22785 1476
= 1786 313
imp 1518 1838
imp 22788 89
imp 22789 89
imp 22787 22790
imp 22791 89
imp 22792 89
all 22793
imp 22794 89
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
all 22799
imp 22800 89
imp 22801 89
all 22802
imp 22803 89
imp 14167 22804
imp 22805 89
imp 22786 22806
imp 22807 89
= 5431 142
imp 22809 89
all 22810
imp 22811 89
imp 22812 2171
= 143 390
imp 22814 89
all 22815
imp 22816 89
= 1482 342
imp 5462 5409
imp 22819 89
imp 22820 89
imp 22818 22821
imp 22822 89
imp 22823 89
all 22824
imp 22825 89
imp 22826 89
all 22827
imp 22828 89
imp 22829 89
all 22830
imp 22831 89
imp 22832 89
all 22833
imp 22834 89
imp 22817 22835
imp 22836 89
imp 22813 22837
imp 22838 89
= 5431 350
imp 22840 89
all 22841
imp 22842 89
imp 22843 206
= 1593 342
imp 5462 1636
imp 22846 89
imp 22847 89
imp 22845 22848
imp 22849 89
imp 22850 89
all 22851
imp 22852 89
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
all 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
imp 17517 22862
imp 22863 89
imp 22844 22864
imp 22865 89
= 5518 350
imp 22867 89
all 22868
imp 22869 89
imp 22870 13192
= 351 391
imp 22872 89
all 22873
imp 22874 89
= 1593 1058
* 59 2443
= 22877 17
imp 22878 89
imp 418 22879
imp 22880 89
imp 22881 89
imp 1629 22882
imp 22883 89
imp 22884 89
imp 5565 22885
imp 22886 89
imp 22887 89
imp 22876 22888
imp 22889 89
imp 22890 89
all 22891
imp 22892 89
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
imp 22899 89
all 22900
imp 22901 89
imp 22875 22902
imp 22903 89
imp 22871 22904
imp 22905 89
imp 22866 22906
imp 22839 22907
= 1112 249
imp 22909 89
all 22910
imp 22911 89
imp 22912 1476
= 2613 352
imp 22914 89
all 22915
imp 22916 89
= 5437 268
imp 5486 1559
imp 22919 89
imp 22920 89
imp 1162 22921
imp 22922 89
imp 22923 89
imp 22918 22924
imp 22925 89
imp 22926 89
all 22927
imp 22928 89
imp 22929 89
all 22930
imp 22931 89
imp 22932 89
all 22933
imp 22934 89
imp 22935 89
all 22936
imp 22937 89
imp 22917 22938
imp 22939 89
imp 22913 22940
imp 22941 89
= 1112 311
imp 22943 89
all 22944
imp 22945 89
imp 22946 206
= 5528 268
imp 1162 5592
imp 22949 89
imp 22950 89
imp 22948 22951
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
imp 22962 89
all 22963
imp 22964 89
imp 17521 22965
imp 22966 89
imp 22947 22967
imp 22968 89
= 5644 311
imp 22970 89
all 22971
imp 22972 89
imp 22973 231
= 312 353
imp 22975 89
all 22976
imp 22977 89
= 5528 1526
imp 5589 1707
imp 22980 89
imp 22981 89
imp 5691 22982
imp 22983 89
imp 22984 89
imp 22979 22985
imp 22986 89
imp 22987 89
all 22988
imp 22989 89
imp 22990 89
all 22991
imp 22992 89
imp 22993 89
all 22994
imp 22995 89
imp 22996 89
all 22997
imp 22998 89
imp 22978 22999
imp 23000 89
imp 22974 23001
imp 23002 89
imp 22969 23003
imp 22942 23004
all 23005
= 5745 388
imp 23007 89
all 23008
imp 23009 89
imp 23010 206
= 1927 1050
imp 5789 1966
imp 23013 89
imp 23014 89
imp 23012 23015
imp 23016 89
imp 23017 89
all 23018
imp 23019 89
imp 23020 89
all 23021
imp 23022 89
imp 23023 89
all 23024
imp 23025 89
imp 23026 89
all 23027
imp 23028 89
imp 13965 23029
imp 23030 89
imp 23011 23031
imp 23032 89
imp 5816 231
imp 5857 2025
imp 23035 89
imp 23036 89
imp 5822 23037
imp 23038 89
imp 23039 89
all 23040
imp 23041 89
imp 23042 89
all 23043
imp 23044 89
imp 23045 89
all 23046
imp 23047 89
imp 23048 89
all 23049
imp 23050 89
imp 5821 23051
imp 23052 89
imp 23034 23053
imp 23054 89
imp 23033 23055
imp 5810 23056
all 23057
all 23058
spec 2051 142 3646
spec 23059 17 23060
spec 23006 5 23061
spec 22908 1 23062
mp 22808 23063 3646
mp 22673 23064 3646
subst 22780 183 127 22781 23065
mp 22738 22739 23066
intro 23067
mp 22713 3646 23068
intro 23069
gen 23070
mp 22675 22679 23071
intro 23072
dne 23073
mp 22646 3646 23074
intro 23075
gen 23076
mp 3746 22612 23077
intro 23078
dne 23079
mp 22581 3646 23080
intro 23081
gen 23082
mp 211 22551 23083
intro 23084
dne 23085
mp 22429 3646 23086
intro 23087
= 21277 5
imp 23089 89
all 23090
imp 23091 89
imp 23092 1246
= 8 183
imp 23094 89
all 23095
imp 23096 89
= 248 311
imp 17583 307
all 23099
all 23100
= 312 17588
imp 23102 89
all 23103
imp 23104 89
+ 17593 249
= 17 23106
imp 23107 89
all 23108
imp 23109 89
imp 23110 89
imp 23105 23111
imp 23112 89
imp 23113 89
imp 23101 23114
imp 23115 89
imp 23116 89
imp 267 23117
imp 23118 89
imp 23119 89
all 23120
imp 23121 89
imp 23122 89
all 23123
imp 23124 89
imp 23125 1895
imp 23126 89
imp 23127 89
imp 23098 23128
imp 23129 89
imp 23130 89
all 23131
imp 23132 89
imp 23133 89
all 23134
imp 23135 89
imp 23136 89
all 23137
imp 23138 89
imp 23139 89
all 23140
imp 23141 89
imp 23097 23142
imp 23143 89
imp 23093 23144
imp 23145 89
spec 22427 51 3646
= 21282 5
imp 23148 89
all 23149
imp 23150 89
imp 23151 1246
= 8 388
imp 23153 89
all 23154
imp 23155 89
= 248 391
imp 22405 1895
imp 23158 89
imp 23159 89
imp 23157 23160
imp 23161 89
imp 23162 89
all 23163
imp 23164 89
imp 23165 89
all 23166
imp 23167 89
imp 23168 89
all 23169
imp 23170 89
imp 23171 89
all 23172
imp 23173 89
imp 23156 23174
imp 23175 89
imp 23152 23176
imp 23177 89
spec 1327 6 3646
subst 23178 0 1 14448 23179
mp 23146 23147 23180
intro 23181
mp 22429 3646 23182
intro 23183
mp 207 23088 23184
intro 23185
dne 23186
gen 23187
intro 23188
gen 23189
mp 22432 22549 23190
mp 2057 22375 23191
intro 23192
imp 19273 89
imp 13326 89
imp 13956 14127
imp 868 23196
spec 225 17 3646
spec 23197 127 23198
mp 1785 23199 6737
subst 2864 17 127 3646 6524
mp 19273 3646 23201
intro 23202
mp 23195 23200 23203
imp 1663 22744
imp 1629 22756
imp 23206 89
imp 23207 89
imp 1700 23208
imp 23209 89
imp 23210 89
imp 1665 23211
imp 23212 89
imp 23213 89
all 23214
imp 23215 89
imp 23216 89
all 23217
imp 23218 89
imp 23219 89
all 23220
imp 23221 89
imp 23222 89
all 23223
imp 23224 89
imp 800 23225
imp 23226 89
imp 23205 23227
imp 23228 89
imp 1587 1476
imp 1629 1559
imp 23231 89
imp 23232 89
imp 1518 23233
imp 23234 89
imp 23235 89
imp 1594 23236
imp 23237 89
imp 23238 89
all 23239
imp 23240 89
imp 23241 89
all 23242
imp 23243 89
imp 23244 89
all 23245
imp 23246 89
imp 23247 89
all 23248
imp 23249 89
imp 1592 23250
imp 23251 89
imp 23230 23252
imp 23253 89
+ 350 5
= 23255 249
= 5431 311
imp 23257 89
all 23258
imp 23259 89
imp 23260 206
= 312 390
imp 23262 89
all 23263
imp 23264 89
= 5528 342
imp 5462 5592
imp 23267 89
imp 23268 89
imp 23266 23269
imp 23270 89
imp 23271 89
all 23272
imp 23273 89
imp 23274 89
all 23275
imp 23276 89
imp 23277 89
all 23278
imp 23279 89
imp 23280 89
all 23281
imp 23282 89
imp 23265 23283
imp 23284 89
imp 23261 23285
imp 23286 89
imp 5522 15744
* 59 8233
= 23289 17
imp 23290 89
imp 418 23291
imp 23292 89
imp 23293 89
imp 5589 23294
imp 23295 89
imp 23296 89
imp 5565 23297
imp 23298 89
imp 23299 89
imp 5529 23300
imp 23301 89
imp 23302 89
all 23303
imp 23304 89
imp 23305 89
all 23306
imp 23307 89
imp 23308 89
all 23309
imp 23310 89
imp 23311 89
all 23312
imp 23313 89
imp 5527 23314
imp 23315 89
imp 23288 23316
imp 23317 89
imp 23287 23318
imp 5516 23319
imp 23256 23320
+ 311 17
= 23322 390
= 1112 391
imp 23324 89
all 23325
imp 23326 89
imp 23327 206
= 5431 352
imp 23329 89
all 23330
imp 23331 89
= 5654 268
imp 1162 5718
imp 23334 89
imp 23335 89
imp 23333 23336
imp 23337 89
imp 23338 89
all 23339
imp 23340 89
imp 23341 89
all 23342
imp 23343 89
imp 23344 89
all 23345
imp 23346 89
imp 23347 89
all 23348
imp 23349 89
imp 23332 23350
imp 23351 89
imp 23328 23352
imp 23353 89
imp 5648 231
imp 5715 1707
imp 23356 89
imp 23357 89
imp 5691 23358
imp 23359 89
imp 23360 89
imp 5655 23361
imp 23362 89
imp 23363 89
all 23364
imp 23365 89
imp 23366 89
all 23367
imp 23368 89
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
all 23373
imp 23374 89
imp 5653 23375
imp 23376 89
imp 23355 23377
imp 23378 89
imp 23354 23379
imp 5642 23380
imp 23323 23381
all 23382
+ 391 17
= 23384 352
imp 9702 1476
imp 8762 1559
imp 23387 89
imp 23388 89
imp 5789 23389
imp 23390 89
imp 23391 89
imp 9708 23392
imp 23393 89
imp 23394 89
all 23395
imp 23396 89
imp 23397 89
all 23398
imp 23399 89
imp 23400 89
all 23401
imp 23402 89
imp 23403 89
all 23404
imp 23405 89
imp 9707 23406
imp 23407 89
imp 23386 23408
imp 23409 89
= 5745 353
imp 23411 89
all 23412
imp 23413 89
imp 23414 206
= 1112 313
imp 23416 89
all 23417
imp 23418 89
+ 1526 127
= 23420 1050
imp 7925 1633
imp 23422 89
imp 23423 89
imp 5789 23424
imp 23425 89
imp 23426 89
imp 23421 23427
imp 23428 89
imp 23429 89
all 23430
imp 23431 89
imp 23432 89
all 23433
imp 23434 89
imp 23435 89
all 23436
imp 23437 89
imp 23438 89
all 23439
imp 23440 89
imp 23419 23441
imp 23442 89
imp 23415 23443
imp 23444 89
= 5812 353
imp 23446 89
all 23447
imp 23448 89
imp 23449 231
= 1112 314
imp 23451 89
all 23452
imp 23453 89
= 23420 1491
imp 7925 1707
imp 23456 89
imp 23457 89
imp 5857 23458
imp 23459 89
imp 23460 89
imp 23455 23461
imp 23462 89
imp 23463 89
all 23464
imp 23465 89
imp 23466 89
all 23467
imp 23468 89
imp 23469 89
all 23470
imp 23471 89
imp 23472 89
all 23473
imp 23474 89
imp 23454 23475
imp 23476 89
imp 23450 23477
imp 23478 89
imp 23445 23479
imp 23410 23480
imp 23385 23481
all 23482
all 23483
= 1470 313
= 7515 142
imp 23486 89
all 23487
imp 23488 89
imp 23489 1476
= 143 342
imp 23491 89
all 23492
imp 23493 89
= 1482 1171
imp 8490 1562
imp 23496 89
imp 23497 89
imp 23495 23498
imp 23499 89
imp 23500 89
all 23501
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
imp 23494 23512
imp 23513 89
imp 23490 23514
imp 23515 89
= 7515 350
imp 23517 89
all 23518
imp 23519 89
imp 23520 206
= 351 342
imp 23522 89
all 23523
imp 23524 89
= 1593 1171
imp 8490 1636
imp 23527 89
imp 23528 89
imp 23526 23529
imp 23530 89
imp 23531 89
all 23532
imp 23533 89
imp 23534 89
all 23535
imp 23536 89
imp 23537 89
all 23538
imp 23539 89
imp 23540 89
all 23541
imp 23542 89
imp 23525 23543
imp 23544 89
imp 23521 23545
imp 23546 89
= 7408 350
imp 23548 89
all 23549
imp 23550 89
imp 23551 231
= 351 1058
imp 23553 89
all 23554
imp 23555 89
= 1593 1172
imp 7454 1710
imp 23558 89
imp 23559 89
imp 23557 23560
imp 23561 89
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
all 23566
imp 23567 89
imp 23568 89
all 23569
imp 23570 89
imp 23571 89
all 23572
imp 23573 89
imp 23556 23574
imp 23575 89
imp 23552 23576
imp 23577 89
imp 23547 23578
imp 23516 23579
imp 23485 23580
all 23581
all 23582
all 23583
spec 1738 142 3646
spec 23584 127 23585
spec 23484 1 23586
spec 23383 17 23587
spec 23321 5 23588
mp 1923 23589 3646
mp 5430 23590 3646
mp 23254 23591 3646
mp 23229 3646 23592
intro 23593
gen 23594
mp 1925 23204 23595
intro 23596
dne 23597
mp 2046 3646 23598
intro 23599
= 13 51
= 389 127
imp 23602 89
all 23603
imp 23604 89
imp 23605 1246
= 1786 390
imp 1835 1303
imp 23608 89
imp 23609 89
imp 1085 23610
imp 23611 89
imp 23612 89
imp 23607 23613
imp 23614 89
imp 23615 89
all 23616
imp 23617 89
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
all 23622
imp 23623 89
imp 23624 89
all 23625
imp 23626 89
imp 13159 23627
imp 23628 89
imp 23606 23629
imp 23630 89
imp 23605 1476
imp 1085 1838
imp 23633 89
imp 23634 89
imp 23607 23635
imp 23636 89
imp 23637 89
all 23638
imp 23639 89
imp 23640 89
all 23641
imp 23642 89
imp 23643 89
all 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 13159 23649
imp 23650 89
imp 23632 23651
imp 23652 89
= 351 142
imp 23654 89
all 23655
imp 23656 89
imp 23657 2171
= 143 142
imp 23659 89
all 23660
imp 23661 89
= 1482 352
imp 1811 5409
imp 23664 89
imp 23665 89
imp 23663 23666
imp 23667 89
imp 23668 89
all 23669
imp 23670 89
imp 23671 89
all 23672
imp 23673 89
imp 23674 89
all 23675
imp 23676 89
imp 23677 89
all 23678
imp 23679 89
imp 23662 23680
imp 23681 89
imp 23658 23682
imp 23683 89
imp 23657 206
imp 1811 9438
imp 23686 89
imp 23687 89
imp 23663 23688
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 23693 89
all 23694
imp 23695 89
imp 23696 89
all 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
imp 23662 23702
imp 23703 89
imp 23685 23704
imp 23705 89
imp 23706 3090
imp 23684 23707
= 312 249
imp 23709 89
all 23710
imp 23711 89
imp 23712 1476
= 5437 313
imp 1518 22921
imp 23715 89
imp 23716 89
imp 23714 23717
imp 23718 89
imp 23719 89
all 23720
imp 23721 89
imp 23722 89
all 23723
imp 23724 89
imp 23725 89
all 23726
imp 23727 89
imp 23728 89
all 23729
imp 23730 89
imp 15946 23731
imp 23732 89
imp 23713 23733
imp 23734 89
imp 23712 206
imp 1518 6445
imp 23737 89
imp 23738 89
imp 23714 23739
imp 23740 89
imp 23741 89
all 23742
imp 23743 89
imp 23744 89
all 23745
imp 23746 89
imp 23747 89
all 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 15946 23753
imp 23754 89
imp 23736 23755
imp 23756 89
imp 23757 119
imp 23735 23758
all 23759
= 5431 127
imp 23761 89
all 23762
imp 23763 89
imp 23764 1476
= 128 390
imp 23766 89
all 23767
imp 23768 89
= 1786 342
imp 5462 1838
imp 23771 89
imp 23772 89
imp 23770 23773
imp 23774 89
imp 23775 89
all 23776
imp 23777 89
imp 23778 89
all 23779
imp 23780 89
imp 23781 89
all 23782
imp 23783 89
imp 23784 89
all 23785
imp 23786 89
imp 23769 23787
imp 23788 89
imp 23765 23789
imp 23790 89
imp 23764 206
imp 5462 1863
imp 23793 89
imp 23794 89
imp 23770 23795
imp 23796 89
imp 23797 89
all 23798
imp 23799 89
imp 23800 89
all 23801
imp 23802 89
imp 23803 89
all 23804
imp 23805 89
imp 23806 89
all 23807
imp 23808 89
imp 23769 23809
imp 23810 89
imp 23792 23811
imp 23812 89
imp 23813 119
imp 23791 23814
all 23815
all 23816
spec 1889 17 3646
spec 23817 17 23818
spec 23760 5 23819
spec 23708 51 23820
imp 3043 2171
= 1482 142
imp 1273 5409
imp 23824 89
imp 23825 89
imp 23823 23826
imp 23827 89
imp 23828 89
all 23829
imp 23830 89
imp 23831 89
all 23832
imp 23833 89
imp 23834 89
all 23835
imp 23836 89
imp 23837 89
all 23838
imp 23839 89
imp 868 23840
imp 23841 89
imp 23822 23842
imp 23843 89
subst 23844 127 17 3646 3646
mp 23653 23821 23845
spec 1916 17 3646
mp 23631 23846 23847
subst 2245 5 51 23848 9502
= 471 51
imp 1657 206
imp 1587 23851
spec 9495 183 9496
spec 23852 1 23853
subst 12550 127 17 3646 20811
spec 107 183 3646
subst 13266 17 127 23855 23856
mp 1921 23854 23857
mp 1987 23858 3646
subst 5976 1 0 23859 6536
subst 23850 0 1 23860 22286
subst 23601 51 5 23849 23861
subst 9939 8 51 23862 9963
imp 13266 1246
= 1593 142
imp 1629 1303
imp 23866 89
imp 23867 89
imp 1273 23868
imp 23869 89
imp 23870 89
imp 23865 23871
imp 23872 89
imp 23873 89
all 23874
imp 23875 89
imp 23876 89
all 23877
imp 23878 89
imp 23879 89
all 23880
imp 23881 89
imp 23882 89
all 23883
imp 23884 89
imp 14127 23885
imp 23886 89
imp 23864 23887
imp 23888 89
= 388 208
refl 183
law 23891
subst 23890 17 127 23855 23892
spec 1916 183 3646
subst 23889 183 388 23893 23894
subst 9528 51 8 23863 23895
mp 2046 3646 23896
intro 23897
mp 23194 23600 23898
intro 23899
dne 23900
mp 2046 3646 23901
intro 23902
= 128 388
imp 23904 89
all 23905
imp 23906 89
imp 868 5897
imp 1475 23908
= 5431 5
imp 23910 89
all 23911
imp 23912 89
imp 123 23913
imp 9465 23914
all 23915
spec 140 388 3646
spec 23916 17 23917
spec 23909 183 23918
mp 1780 23919 3646
spec 117 17 3646
mp 23907 23920 23921
mp 1921 23854 23922
mp 1987 23923 3646
subst 5976 1 0 23924 6536
subst 9949 0 1 23925 9959
subst 9940 0 5 9503 23926
subst 9939 8 0 23927 9963
= 1659 5
imp 23929 89
all 23930
imp 23931 89
imp 23932 246
= 8 311
imp 23934 89
all 23935
imp 23936 89
= 248 314
imp 1700 427
imp 23939 89
imp 23940 89
imp 23938 23941
imp 23942 89
imp 23943 89
all 23944
imp 23945 89
imp 23946 89
all 23947
imp 23948 89
imp 23949 89
all 23950
imp 23951 89
imp 23952 89
all 23953
imp 23954 89
imp 23937 23955
imp 23956 89
imp 23933 23957
imp 23958 89
imp 23932 23959
spec 450 388 3646
spec 23960 183 23961
mp 1992 23962 9575
subst 9528 0 8 23928 23963
mp 2046 3646 23964
intro 23965
mp 6728 23903 23966
intro 23967
dne 23968
intro 23969
intro 23970
gen 23971
gen 23972
gen 23973
gen 23974
mp 2052 23193 23975
intro 23976
spec 1046 1 3646
imp 22345 1246
= 1048 249
imp 1109 1303
imp 23981 89
imp 23982 89
imp 341 23983
imp 23984 89
imp 23985 89
imp 23980 23986
imp 23987 89
imp 23988 89
all 23989
imp 23990 89
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
imp 13155 24000
imp 24001 89
imp 23979 24002
imp 24003 89
* 52 51
= 24005 1
= 14872 5
= 9597 17
= 1298 5
imp 24009 23631
imp 1356 24010
imp 1452 24011
imp 1452 24012
imp 24008 24013
= 9599 127
= 312 393
imp 24016 89
all 24017
imp 24018 89
+ 398 249
= 17 24020
imp 24021 89
all 24022
imp 24023 89
imp 24024 89
imp 24019 24025
imp 24026 89
imp 24027 89
imp 387 24028
imp 24029 89
imp 24030 89
imp 267 24031
imp 24032 89
imp 24033 89
all 24034
imp 24035 89
imp 24036 89
all 24037
imp 24038 89
imp 387 2494
imp 24040 89
imp 24041 89
imp 267 24042
imp 24043 89
imp 24044 89
all 24045
imp 24046 89
imp 24047 89
all 24048
imp 24049 89
imp 23657 1246
imp 1553 1303
imp 24052 89
imp 24053 89
imp 1811 24054
imp 24055 89
imp 24056 89
imp 23663 24057
imp 24058 89
imp 24059 89
all 24060
imp 24061 89
imp 24062 89
all 24063
imp 24064 89
imp 24065 89
all 24066
imp 24067 89
imp 24068 89
all 24069
imp 24070 89
imp 23662 24071
imp 24072 89
imp 24051 24073
imp 24074 89
imp 1299 24075
imp 1356 24076
imp 24050 24077
imp 24039 24078
imp 24015 24079
all 24080
= 9633 142
imp 23712 1246
imp 5486 1303
imp 24084 89
imp 24085 89
imp 1518 24086
imp 24087 89
imp 24088 89
imp 23714 24089
imp 24090 89
imp 24091 89
all 24092
imp 24093 89
imp 24094 89
all 24095
imp 24096 89
imp 24097 89
all 24098
imp 24099 89
imp 24100 89
all 24101
imp 24102 89
imp 15946 24103
imp 24104 89
imp 24083 24105
imp 24106 89
imp 1299 24107
imp 1356 24108
imp 380 24109
imp 1273 24110
imp 24082 24111
all 24112
all 24113
= 5431 390
imp 24115 89
all 24116
imp 24117 89
imp 24118 1246
= 1124 342
imp 1199 1303
imp 24121 89
imp 24122 89
imp 5462 24123
imp 24124 89
imp 24125 89
imp 24120 24126
imp 24127 89
imp 24128 89
all 24129
imp 24130 89
imp 24131 89
all 24132
imp 24133 89
imp 24134 89
all 24135
imp 24136 89
imp 24137 89
all 24138
imp 24139 89
imp 15950 24140
imp 24141 89
imp 24119 24142
imp 24143 89
imp 1299 24144
imp 418 24145
imp 1109 24146
imp 341 24147
imp 23980 24148
all 24149
all 24150
all 24151
= 1112 352
imp 24153 89
all 24154
imp 24155 89
imp 24156 1117
= 6590 268
imp 8762 1205
imp 24159 89
imp 24160 89
imp 1162 24161
imp 24162 89
imp 24163 89
imp 24158 24164
imp 24165 89
imp 24166 89
all 24167
imp 24168 89
imp 24169 89
all 24170
imp 24171 89
imp 24172 89
all 24173
imp 24174 89
imp 24175 89
all 24176
imp 24177 89
imp 15960 24178
imp 24179 89
imp 24157 24180
imp 24181 89
imp 1111 24182
imp 418 24183
imp 1835 24184
imp 1085 24185
imp 23607 24186
all 24187
all 24188
all 24189
all 24190
= 5745 390
imp 24192 89
all 24193
imp 24194 89
imp 24195 1117
= 1119 313
imp 24197 89
all 24198
imp 24199 89
= 1124 1050
imp 5789 1208
imp 24202 89
imp 24203 89
imp 24201 24204
imp 24205 89
imp 24206 89
all 24207
imp 24208 89
imp 24209 89
all 24210
imp 24211 89
imp 24212 89
all 24213
imp 24214 89
imp 24215 89
all 24216
imp 24217 89
imp 24200 24218
imp 24219 89
imp 24196 24220
imp 24221 89
imp 1111 24222
imp 418 24223
imp 1109 24224
imp 1811 24225
imp 3723 24226
all 24227
all 24228
all 24229
all 24230
all 24231
spec 1240 5 3646
spec 24232 5 24233
spec 24191 51 24234
spec 24152 0 24235
spec 24114 1 24236
spec 24081 1 24237
spec 24014 51 24238
mp 24007 24239 14874
mp 1002 24240 3646
mp 1002 24241 3646
mp 470 24242 3646
* 5 51
* 24244 51
= 24245 1
spec 53 1 3646
= 24245 52
refl 24005
law 24249
subst 24248 52 1 24247 24250
subst 24246 52 1 24247 24251
mp 24006 24243 24252
mp 24004 3646 24253
intro 24254
gen 24255
mp 1045 23978 24256
intro 24257
dne 24258
gen 24259
mp 1917 23977 24260
intro 24261
= 142 127
= 249 142
= 390 249
* 390 208
* 249 208
= 24266 24267
* 352 208
= 24269 24266
= 352 390
imp 24270 24271
* 313 208
= 24273 236
= 313 5
imp 24274 24275
all 24276
spec 244 390 3646
spec 24277 249 24278
spec 24272 1 24279
= 3345 2760
* 587 390
= 24282 1
* 390 587
= 1 24284
= 24284 1
= 24284 2760
refl 19960
law 24288
subst 24287 69 6883 7093 24289
subst 24286 6889 6874 7071 24290
subst 24285 19960 6874 24291 24289
= 24282 6933
refl 9697
law 24294
subst 24293 69 6883 7093 24295
subst 24283 7167 6874 7217 24296
subst 24283 6874 19960 24292 24297
= 1 24282
imp 8449 3299
imp 8514 7484
imp 24301 89
imp 24302 89
imp 8490 24303
imp 24304 89
imp 24305 89
imp 8456 24306
imp 24307 89
imp 24308 89
all 24309
imp 24310 89
imp 24311 89
all 24312
imp 24313 89
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
all 24318
imp 24319 89
imp 8454 24320
imp 24321 89
imp 24300 24322
imp 24323 89
imp 8542 3990
imp 8597 7586
imp 24326 89
imp 24327 89
imp 8573 24328
imp 24329 89
imp 24330 89
imp 8549 24331
imp 24332 89
imp 24333 89
all 24334
imp 24335 89
imp 24336 89
all 24337
imp 24338 89
imp 24339 89
all 24340
imp 24341 89
imp 24342 89
all 24343
imp 24344 89
imp 8547 24345
imp 24346 89
imp 24325 24347
imp 24348 89
* 493 390
= 24350 142
imp 6763 24351
imp 8353 24352
imp 8646 24353
imp 8622 24354
imp 24349 24355
= 5487 249
imp 7796 24357
imp 1199 24358
imp 8704 24359
imp 8680 24360
imp 5147 24361
all 24362
imp 5157 4050
imp 5219 5904
imp 24365 89
imp 24366 89
imp 5195 24367
imp 24368 89
imp 24369 89
imp 5160 24370
imp 24371 89
imp 24372 89
all 24373
imp 24374 89
imp 24375 89
all 24376
imp 24377 89
imp 24378 89
all 24379
imp 24380 89
imp 24381 89
all 24382
imp 24383 89
imp 5152 24384
imp 24385 89
imp 24364 24386
imp 24387 89
imp 8762 7926
imp 5789 24389
imp 8738 24390
imp 24388 24391
all 24392
all 24393
imp 8773 4225
imp 8804 8010
imp 24396 89
imp 24397 89
imp 5291 24398
imp 24399 89
imp 24400 89
imp 8780 24401
imp 24402 89
imp 24403 89
all 24404
imp 24405 89
imp 24406 89
all 24407
imp 24408 89
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
all 24413
imp 24414 89
imp 8778 24415
imp 24416 89
imp 24395 24417
imp 24418 89
imp 8514 8035
imp 8490 24420
imp 8456 24421
imp 24419 24422
all 24423
all 24424
all 24425
spec 8944 249 9021
spec 24426 142 24427
spec 24394 127 24428
spec 24363 17 24429
spec 24356 5 24430
mp 24324 24431 3646
mp 8445 24432 3646
mp 8353 24433 3646
mp 1811 24434 3646
mp 380 24435 3646
subst 24299 9697 127 24436 24295
subst 15861 9697 19960 24298 24437
subst 9158 127 19960 24438 9031
subst 15064 6859 9036 9165 9163
subst 15087 9036 6859 24440 15092
subst 15087 6859 19960 24439 24441
subst 24281 69 208 3646 24442
mp 24268 24280 24443
mp 24265 3646 24444
intro 24445
gen 24446
mp 6780 6831 24447
intro 24448
dne 24449
mp 24264 3646 24450
intro 24451
gen 24452
mp 6773 6774 24453
intro 24454
dne 24455
mp 24263 3646 24456
intro 24457
gen 24458
mp 6765 6766 24459
intro 24460
dne 24461
mp 19273 3646 24462
intro 24463
gen 24464
mp 6765 6766 24465
intro 24466
dne 24467
mp 37 3646 24468
intro 24469
gen 24470
mp 1784 6737 24471
intro 24472
dne 24473
mp 119 3646 24474
intro 24475
spec 9461 1 9497
mp 1780 24477 3646
mp 1884 24478 3646
subst 5976 1 0 24479 6536
subst 3090 0 1 24480 9500
mp 119 3646 24481
intro 24482
mp 6728 24476 24483
intro 24484
dne 24485
intro 24486
intro 24487
gen 24488
gen 24489
gen 24490
gen 24491
mp 1890 24262 24492
intro 24493
mp 1747 3646 3646
intro 24495
intro 24496
mp 1770 3646 24497
intro 24498
dne 24499
mp 1746 24500 3646
intro 24501
intro 24502
gen 24503
gen 24504
gen 24505
mp 1776 24494 24506
intro 24507
imp 1383 484
all 24509
imp 1741 24510
all 24511
imp 1356 484
all 24513
ind 1741
spec 1358 1 3646
mp 1356 24516 3646
subst 5976 1 51 24517 6536
spec 475 0 3646
subst 484 51 1 24518 24519
intro 24520
gen 24521
mp 24514 24515 24522
imp 18552 307
all 24524
all 24525
imp 24526 18571
imp 24527 89
imp 24528 89
imp 267 24529
imp 24530 89
imp 24531 89
all 24532
imp 24533 89
imp 24534 89
all 24535
imp 24536 89
= 5 542
imp 24538 89
imp 418 24539
imp 24540 89
imp 24541 89
all 24542
imp 24543 89
imp 24537 24544
spec 1427 5 3646
spec 24545 1 24546
mp 1383 24547 3646
subst 2245 5 1418 3646 9502
= 471 801
imp 24550 89
all 24551
imp 24552 89
imp 484 24553
imp 14123 24554
spec 491 183 3646
spec 24555 1 24556
spec 475 17 3646
mp 14119 24557 24558
imp 418 484
spec 24560 1 3646
mp 1417 24561 3646
mp 484 24559 24562
subst 484 1418 5 24549 24563
intro 24564
mp 1419 3646 3646
intro 24566
intro 24567
mp 1421 3646 24568
intro 24569
dne 24570
mp 1419 24565 24571
intro 24572
mp 1417 3646 3646
intro 24574
intro 24575
mp 1421 3646 24576
intro 24577
dne 24578
mp 1417 24573 24579
intro 24580
mp 1422 24581 3646
mp 480 3646 24582
intro 24583
gen 24584
mp 1424 24548 24585
intro 24586
dne 24587
intro 24588
gen 24589
intro 24590
gen 24591
mp 24512 24523 24592
mp 1742 24508 24593
intro 24594
imp 5522 22744
imp 5589 22756
imp 24597 89
imp 24598 89
imp 5565 24599
imp 24600 89
imp 24601 89
imp 5529 24602
imp 24603 89
imp 24604 89
all 24605
imp 24606 89
imp 24607 89
all 24608
imp 24609 89
imp 24610 89
all 24611
imp 24612 89
imp 24613 89
all 24614
imp 24615 89
imp 5527 24616
imp 24617 89
imp 24596 24618
imp 24619 89
imp 5648 3400
* 59 3413
= 24622 17
imp 24623 89
imp 418 24624
imp 24625 89
imp 24626 89
imp 5715 24627
imp 24628 89
imp 24629 89
imp 5691 24630
imp 24631 89
imp 24632 89
imp 5655 24633
imp 24634 89
imp 24635 89
all 24636
imp 24637 89
imp 24638 89
all 24639
imp 24640 89
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
all 24645
imp 24646 89
imp 5653 24647
imp 24648 89
imp 24621 24649
imp 24650 89
imp 23449 10800
* 59 10811
= 24653 17
imp 24654 89
imp 418 24655
imp 24656 89
imp 24657 89
imp 7925 24658
imp 24659 89
imp 24660 89
imp 5857 24661
imp 24662 89
imp 24663 89
imp 23455 24664
imp 24665 89
imp 24666 89
all 24667
imp 24668 89
imp 24669 89
all 24670
imp 24671 89
imp 24672 89
all 24673
imp 24674 89
imp 24675 89
all 24676
imp 24677 89
imp 23454 24678
imp 24679 89
imp 24652 24680
imp 24681 89
* 311 1
* 392 24683
* 24684 248
= 24685 6868
+ 21595 1
= 24687 17588
imp 24688 89
all 24689
imp 24690 89
+ 17593 6865
= 17 24692
imp 24693 89
all 24694
imp 24695 89
imp 24696 89
imp 24691 24697
imp 24698 89
imp 24699 89
imp 23101 24700
imp 24701 89
imp 24702 89
imp 267 24703
imp 24704 89
imp 24705 89
all 24706
imp 24707 89
imp 24708 89
all 24709
imp 24710 89
+ 21621 1
= 24712 1938
imp 24713 89
all 24714
imp 24715 89
+ 1943 6866
= 17 24717
imp 24718 89
all 24719
imp 24720 89
imp 24721 89
imp 24716 24722
imp 24723 89
imp 24724 89
imp 1935 24725
imp 24726 89
imp 24727 89
imp 267 24728
imp 24729 89
imp 24730 89
all 24731
imp 24732 89
imp 24733 89
all 24734
imp 24735 89
+ 391 311
= 24737 353
+ 353 391
= 24739 314
= 389 1938
imp 24741 89
all 24742
imp 24743 89
+ 1943 127
= 17 24745
imp 24746 89
all 24747
imp 24748 89
imp 24749 89
imp 24744 24750
imp 24751 89
imp 24752 89
imp 1935 24753
imp 24754 89
imp 24755 89
imp 267 24756
imp 24757 89
imp 24758 89
all 24759
imp 24760 89
imp 24761 89
all 24762
imp 24763 89
* 6868 1
* 24765 1701
= 24766 6865
imp 7412 11162
* 59 3405
= 24769 17
imp 24770 89
imp 418 24771
imp 24772 89
imp 24773 89
imp 7478 24774
imp 24775 89
imp 24776 89
imp 7454 24777
imp 24778 89
imp 24779 89
imp 7419 24780
imp 24781 89
imp 24782 89
all 24783
imp 24784 89
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
all 24789
imp 24790 89
imp 24791 89
all 24792
imp 24793 89
imp 7417 24794
imp 24795 89
imp 24768 24796
imp 24797 89
imp 24767 24798
imp 24764 24799
imp 7378 24800
imp 7405 24801
imp 24740 24802
+ 314 353
= 24804 1058
= 389 1604
imp 24806 89
all 24807
imp 24808 89
+ 1609 127
= 17 24810
imp 24811 89
all 24812
imp 24813 89
imp 24814 89
imp 24809 24815
imp 24816 89
imp 24817 89
imp 1601 24818
imp 24819 89
imp 24820 89
imp 267 24821
imp 24822 89
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
= 22751 6866
= 3846 0
imp 7513 24831
* 59 10803
= 24833 17
imp 24834 89
imp 418 24835
imp 24836 89
imp 24837 89
imp 7580 24838
imp 24839 89
imp 24840 89
imp 7556 24841
imp 24842 89
imp 24843 89
imp 7521 24844
imp 24845 89
imp 24846 89
all 24847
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
imp 7519 24858
imp 24859 89
imp 24832 24860
imp 24861 89
imp 24830 24862
imp 24829 24863
imp 5589 24864
imp 7639 24865
imp 24805 24866
all 24867
+ 1058 314
= 24869 1526
= 389 1675
imp 24871 89
all 24872
imp 24873 89
+ 1680 127
= 17 24875
imp 24876 89
all 24877
imp 24878 89
imp 24879 89
imp 24874 24880
imp 24881 89
imp 24882 89
imp 1672 24883
imp 24884 89
imp 24885 89
imp 267 24886
imp 24887 89
imp 24888 89
all 24889
imp 24890 89
imp 24891 89
all 24892
imp 24893 89
= 3413 0
imp 7652 24895
* 59 11165
= 24897 17
imp 24898 89
imp 418 24899
imp 24900 89
imp 24901 89
imp 7719 24902
imp 24903 89
imp 24904 89
imp 7695 24905
imp 24906 89
imp 24907 89
imp 7660 24908
imp 24909 89
imp 24910 89
all 24911
imp 24912 89
imp 24913 89
all 24914
imp 24915 89
imp 24916 89
all 24917
imp 24918 89
imp 24919 89
all 24920
imp 24921 89
imp 7658 24922
imp 24923 89
imp 24896 24924
imp 24925 89
imp 24623 24926
imp 24894 24927
imp 5715 24928
imp 5691 24929
imp 24870 24930
all 24931
all 24932
= 10811 0
imp 7808 24934
+ 1171 1050
* 59 24936
= 24937 17
imp 24938 89
imp 418 24939
imp 24940 89
imp 24941 89
imp 7875 24942
imp 24943 89
imp 24944 89
imp 7851 24945
imp 24946 89
imp 24947 89
imp 7815 24948
imp 24949 89
imp 24950 89
all 24951
imp 24952 89
imp 24953 89
all 24954
imp 24955 89
imp 24956 89
all 24957
imp 24958 89
imp 24959 89
all 24960
imp 24961 89
imp 7813 24962
imp 24963 89
imp 24935 24964
imp 24965 89
imp 24654 24966
imp 418 24967
imp 7925 24968
imp 5857 24969
imp 23455 24970
all 24971
all 24972
all 24973
imp 7937 1117
imp 8004 1205
imp 24976 89
imp 24977 89
imp 7980 24978
imp 24979 89
imp 24980 89
imp 7944 24981
imp 24982 89
imp 24983 89
all 24984
imp 24985 89
imp 24986 89
all 24987
imp 24988 89
imp 24989 89
all 24990
imp 24991 89
imp 24992 89
all 24993
imp 24994 89
imp 7942 24995
imp 24996 89
imp 24975 24997
imp 24998 89
imp 1111 24999
imp 418 25000
imp 7478 25001
imp 7454 25002
imp 7419 25003
all 25004
all 25005
all 25006
all 25007
= 1048 1135
= 8043 390
imp 25010 89
all 25011
imp 25012 89
imp 25013 1117
= 1119 5530
imp 25015 89
all 25016
imp 25017 89
= 1124 5055
imp 8090 1208
imp 25020 89
imp 25021 89
imp 25019 25022
imp 25023 89
imp 25024 89
all 25025
imp 25026 89
imp 25027 89
all 25028
imp 25029 89
imp 25030 89
all 25031
imp 25032 89
imp 25033 89
all 25034
imp 25035 89
imp 25018 25036
imp 25037 89
imp 25014 25038
imp 25039 89
imp 1111 25040
imp 418 25041
imp 1109 25042
imp 7556 25043
imp 25009 25044
all 25045
all 25046
all 25047
all 25048
all 25049
spec 1240 353 3646
spec 25050 391 25051
spec 25008 248 25052
spec 24974 311 25053
spec 24933 6868 25054
spec 24868 392 25055
spec 24803 24683 25056
= 24739 1
+ 391 249
s 25059
+ 353 390
s 25061
= 25062 208
refl 25060
law 25064
subst 25063 25059 352 3646 25065
+ 51 15806
+ 51 25067
= 1 25062
= 25062 1
+ 25067 51
+ 390 352
+ 51 25072
+ 25073 51
= 25074 1
+ 15806 51
+ 51 25076
+ 25072 51
+ 51 25078
= 25079 471
= 25078 1
+ 51 390
+ 249 25082
+ 390 471
+ 51 1119
= 25084 25085
+ 352 8
+ 5 3301
= 25087 25088
all 25089
spec 34 249 3646
spec 25090 51 25091
spec 25086 390 25092
+ 390 51
+ 249 25094
+ 390 7128
= 25096 1119
spec 15478 51 15479
refl 25095
law 25099
subst 25097 25094 25082 25098 25100
+ 25072 1
+ 390 3301
= 25102 25103
+ 7079 1
= 25105 25087
all 25106
spec 23 249 3646
spec 25107 390 25108
spec 25104 51 25109
subst 25081 25095 25083 25101 25110
subst 25081 25083 25067 25093 25111
refl 25077
law 25113
subst 25080 25076 25067 25112 25114
+ 25073 1
+ 51 25102
= 25116 25117
spec 8316 15806 8317
spec 25118 51 25119
subst 25075 25077 25068 25115 25120
s 25067
= 1 25074
+ 25067 0
s 25124
+ 25073 0
s 25126
= 25127 208
add0 25067
law 25129
refl 25125
law 25131
subst 25128 25124 25067 25130 25132
addS 25067 0
law 25134
subst 25075 25125 25122 25133 25135
refl 25071
law 25137
subst 25123 25071 25122 25136 25138
= 25061 1
+ 25082 249
+ 7100 390
= 25142 1
+ 51 3846
+ 51 3413
= 25145 471
spec 15478 249 15479
refl 25144
law 25148
subst 25146 3846 15806 25147 25149
+ 7100 1
+ 51 3301
= 25151 25152
spec 8316 390 8317
spec 25153 249 25154
subst 25143 25144 25067 25150 25155
= 25061 15349
= 353 1
= 1 7128
= 7128 1
= 7137 208
add0 390
law 25162
refl 18457
law 25164
subst 25161 18456 390 25163 25165
addS 390 0
law 25167
subst 25160 18457 391 25166 25168
refl 25094
law 25170
subst 25159 25094 391 25169 25171
subst 25158 25094 25082 25098 25172
refl 25059
law 25174
subst 25157 391 25082 25173 25175
subst 25140 25141 25067 25156 25176
subst 25063 25059 25067 25177 25065
subst 25070 25122 25071 25139 25178
subst 25070 25071 25068 25121 25179
subst 25069 25060 25068 25180 25065
+ 51 249
+ 25082 25182
+ 7100 25082
= 25184 1
+ 390 25182
+ 51 25186
+ 352 25082
+ 51 25188
= 25189 471
= 25188 1
+ 352 471
= 25192 25152
spec 15533 51 15534
spec 25193 249 25194
subst 25191 25144 25067 25150 25195
refl 25187
law 25197
subst 25190 25186 25067 25196 25198
spec 25153 25182 25154
subst 25185 25187 25068 25199 25200
+ 25082 311
+ 7100 391
= 25203 25151
= 391 1
spec 15350 51 15351
= 1 25094
= 25094 1
= 18457 208
add0 249
law 25210
refl 18418
law 25212
subst 25209 18417 249 25211 25213
addS 249 0
law 25215
subst 25208 18418 311 25214 25216
refl 18795
law 25218
subst 25207 18795 311 25217 25219
subst 25205 18795 25182 25206 25220
refl 25202
law 25222
subst 25204 311 25182 25221 25223
+ 1 391
= 24739 25225
refl 24737
law 25227
subst 25226 391 25082 25173 25228
subst 25058 25202 25183 25224 25229
subst 25058 25183 25068 25201 25230
subst 25058 25068 25060 25181 25231
subst 25058 25060 353 25066 25232
mp 24738 25057 25233
mp 7378 25234 8438
* 1526 127
s 25236
+ 25237 1
= 25238 1604
imp 25239 89
all 25240
imp 25241 89
+ 1609 25236
= 17 25243
imp 25244 89
all 25245
imp 25246 89
imp 25247 89
imp 25242 25248
imp 25249 89
imp 25250 89
imp 1601 25251
imp 25252 89
imp 25253 89
imp 267 25254
imp 25255 89
imp 25256 89
all 25257
imp 25258 89
imp 25259 89
all 25260
imp 25261 89
imp 6802 25262
spec 1042 390 3646
spec 25263 5 25264
mp 1835 25265 3646
mp 24736 25235 25266
* 1058 127
s 25268
+ 25269 1
= 25270 1938
imp 25271 89
all 25272
imp 25273 89
+ 1943 25268
= 17 25275
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
imp 25274 25280
imp 25281 89
imp 25282 89
imp 1935 25283
imp 25284 89
imp 25285 89
imp 267 25286
imp 25287 89
imp 25288 89
all 25289
imp 25290 89
imp 25291 89
all 25292
imp 25293 89
imp 7796 25294
spec 1042 249 3646
spec 25295 1 25296
mp 6763 25297 3646
mp 24711 25267 25298
* 6868 392
* 25300 1701
= 25301 1
* 5 24683
* 25303 142
* 391 25304
* 392 1
* 25306 127
* 311 25307
+ 25305 25308
* 17 392
* 25310 249
* 353 25311
* 6869 142
* 391 25313
+ 25312 25314
= 25315 1
+ 22140 19381
* 353 127
+ 25318 19728
* 208 127
= 25319 25320
= 1 25061
subst 25322 25059 352 3646 25175
subst 5322 352 25059 25323 5324
= 25319 1
+ 3193 6959
+ 17 25326
+ 17 25327
* 25060 17
* 25062 127
= 1 25330
= 25330 1
* 25068 17
+ 51 25073
* 25334 127
= 25335 1
* 25067 17
+ 7307 25337
* 25073 127
+ 7309 25339
= 25340 1
+ 17 25337
+ 127 25339
= 25343 128
= 25339 1
* 15806 17
+ 7307 25346
* 25072 127
+ 7309 25348
= 25349 1
+ 17 25346
+ 127 25348
= 25352 128
= 25348 1
+ 6927 6971
+ 6929 9228
= 25356 1
+ 3193 6971
+ 6897 9228
+ 6897 1
= 25359 25360
refl 25358
law 25362
subst 25361 6971 6959 9233 25363
+ 1 9228
= 25356 25365
refl 25355
law 25367
subst 25366 6927 3193 6936 25368
subst 25357 25358 25326 25364 25369
* 25072 1
+ 2760 3345
= 25371 25372
spec 7083 390 7084
spec 25373 17 25374
subst 25354 25355 25326 25370 25375
refl 25351
law 25377
subst 25353 25346 25326 25376 25378
+ 1 25348
= 25349 25380
refl 25347
law 25382
subst 25381 7307 17 7320 25383
subst 25350 25351 25327 25379 25384
* 25073 1
+ 55 25371
= 25386 25387
spec 7332 15806 7333
spec 25388 17 25389
subst 25345 25347 25327 25385 25390
refl 25342
law 25392
subst 25344 25337 25327 25391 25393
+ 1 25339
= 25340 25395
refl 25338
law 25397
subst 25396 7307 17 7320 25398
subst 25341 25342 25328 25394 25399
* 25334 1
+ 55 25386
= 25401 25402
spec 7332 25067 7333
spec 25403 17 25404
subst 25336 25338 25328 25400 25405
= 25330 2389
refl 25329
law 25408
subst 25407 25060 25068 25180 25409
subst 25332 25333 25328 25406 25410
subst 25331 25329 25328 25411 25409
+ 17 6959
+ 17 3193
+ 25413 25414
+ 127 9043
+ 127 6897
+ 25416 25417
= 25418 1
+ 6959 25414
+ 17 25420
+ 9043 25417
+ 127 25422
= 25423 128
= 25422 1
+ 6959 3193
+ 17 25426
+ 9043 6897
+ 127 25428
= 25429 128
+ 9043 1
+ 1 9043
= 25431 25432
spec 15 6959 3646
spec 25433 3193 25434
refl 25427
law 25436
subst 25430 25426 25326 25435 25437
+ 9043 128
+ 127 25431
= 25439 25440
+ 15453 8
+ 5 15460
= 25442 25443
all 25444
spec 34 6959 3646
spec 25445 17 25446
spec 25441 3193 25447
subst 25425 25427 25327 25438 25448
refl 25421
law 25450
subst 25424 25420 25327 25449 25451
+ 25416 1
= 25453 25440
spec 18806 6959 18807
spec 25454 25414 25455
subst 25419 25421 25328 25452 25456
+ 25413 19381
+ 25416 19728
= 25459 25453
= 19728 1
* 25182 17
* 25082 127
= 25463 1
+ 7307 6927
+ 7309 6929
= 25466 1
+ 17 6927
+ 127 6929
= 25469 128
refl 25468
law 25471
subst 25470 6927 3193 6936 25472
+ 1 6929
= 25466 25474
refl 25465
law 25476
subst 25475 7307 17 7320 25477
subst 25467 25468 25414 25473 25478
* 25082 1
+ 55 2760
= 25480 25481
spec 7332 249 7333
spec 25482 17 25483
subst 25464 25465 25414 25479 25484
= 19728 2389
refl 19381
law 25487
subst 25486 311 25182 25221 25488
subst 25461 25462 25414 25485 25489
refl 25458
law 25491
subst 25460 19381 25414 25490 25492
+ 1 19728
= 25319 25494
= 25318 1
* 25082 17
* 7100 127
= 25498 1
+ 7307 6971
+ 7309 9228
= 25501 1
+ 17 6971
+ 127 9228
= 25504 128
refl 25503
law 25506
subst 25505 6971 6959 9233 25507
= 25501 25365
refl 25500
law 25510
subst 25509 7307 17 7320 25511
subst 25502 25503 25413 25508 25512
* 7100 1
+ 55 3345
= 25514 25515
spec 7332 390 7333
spec 25516 17 25517
subst 25499 25500 25413 25513 25518
= 25318 2389
refl 22140
law 25521
subst 25520 391 25082 25173 25522
subst 25496 25497 25413 25519 25523
refl 25317
law 25525
subst 25495 22140 25413 25524 25526
subst 25325 25458 25415 25493 25527
subst 25325 25415 25328 25457 25528
subst 25325 25328 25329 25412 25529
subst 25321 25059 352 25324 25530
* 353 1
+ 25532 25314
= 25533 25319
= 1 25311
+ 390 311
= 25536 352
imp 9702 1117
imp 5789 24161
imp 25539 89
imp 25540 89
imp 9708 25541
imp 25542 89
imp 25543 89
all 25544
imp 25545 89
imp 25546 89
all 25547
imp 25548 89
imp 25549 89
all 25550
imp 25551 89
imp 25552 89
all 25553
imp 25554 89
imp 9707 25555
imp 25556 89
imp 25538 25557
imp 25558 89
+ 352 391
= 25560 313
imp 24764 9759
imp 1811 25562
imp 8353 25563
imp 25561 25564
imp 24324 25565
+ 313 353
= 25567 342
imp 24829 9791
imp 5486 25569
imp 8646 25570
imp 25568 25571
imp 24349 25572
all 25573
+ 342 314
= 25575 268
imp 24894 5488
imp 1199 25577
imp 1162 25578
imp 25576 25579
imp 5147 25580
all 25581
all 25582
imp 8762 9806
imp 5789 25584
imp 9708 25585
imp 24388 25586
all 25587
all 25588
all 25589
imp 8773 1117
imp 8804 1205
imp 25592 89
imp 25593 89
imp 5291 25594
imp 25595 89
imp 25596 89
imp 8780 25597
imp 25598 89
imp 25599 89
all 25600
imp 25601 89
imp 25602 89
all 25603
imp 25604 89
imp 25605 89
all 25606
imp 25607 89
imp 25608 89
all 25609
imp 25610 89
imp 8778 25611
imp 25612 89
imp 25591 25613
imp 25614 89
imp 8514 1458
imp 8490 25616
imp 8456 25617
imp 25615 25618
all 25619
all 25620
all 25621
all 25622
= 8843 390
imp 25624 89
all 25625
imp 25626 89
imp 25627 1117
= 1119 1163
imp 25629 89
all 25630
imp 25631 89
= 1124 3775
imp 8888 1208
imp 25634 89
imp 25635 89
imp 25633 25636
imp 25637 89
imp 25638 89
all 25639
imp 25640 89
imp 25641 89
all 25642
imp 25643 89
imp 25644 89
all 25645
imp 25646 89
imp 25647 89
all 25648
imp 25649 89
imp 25632 25650
imp 25651 89
imp 25628 25652
imp 25653 89
= 1048 1134
imp 8573 1459
imp 25655 25656
imp 25654 25657
all 25658
all 25659
all 25660
all 25661
all 25662
spec 1468 352 3646
spec 25663 390 25664
spec 25623 142 25665
spec 25590 311 25666
spec 25583 17 25667
spec 25574 5 25668
spec 25566 24683 25669
mp 25559 25670 3646
= 25560 1
subst 25322 25059 25067 25177 25175
= 25560 3301
refl 25536
law 25675
subst 25674 311 25182 25221 25676
subst 25672 25186 25067 25196 25677
subst 25672 25067 25059 25673 25678
subst 25672 25059 352 3646 25679
mp 25537 25671 25680
mp 1811 25681 3646
mp 1835 25682 3646
mp 24711 25683 25298
refl 25304
law 25685
subst 25535 25304 17 25684 25686
* 391 1
+ 25318 25688
= 25689 25319
= 1 25313
= 25059 352
imp 23414 2257
imp 7925 5492
imp 25694 89
imp 25695 89
imp 5789 25696
imp 25697 89
imp 25698 89
imp 23421 25699
imp 25700 89
imp 25701 89
all 25702
imp 25703 89
imp 25704 89
all 25705
imp 25706 89
imp 25707 89
all 25708
imp 25709 89
imp 25710 89
all 25711
imp 25712 89
imp 23419 25713
imp 25714 89
imp 25693 25715
imp 25716 89
= 7515 314
imp 25718 89
all 25719
imp 25720 89
imp 25721 1117
= 5745 342
imp 25723 89
all 25724
imp 25725 89
= 7418 1171
imp 7478 1205
imp 25728 89
imp 25729 89
imp 8490 25730
imp 25731 89
imp 25732 89
imp 25727 25733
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
imp 25726 25747
imp 25748 89
imp 25722 25749
imp 25750 89
= 25061 313
* 24765 142
= 25753 127
imp 7796 25754
imp 7378 25755
imp 8353 25756
imp 25752 25757
imp 25751 25758
= 7654 1058
imp 25760 89
all 25761
imp 25762 89
imp 25763 3299
= 7515 268
imp 25765 89
all 25766
imp 25767 89
= 7520 1134
imp 7580 7484
imp 25770 89
imp 25771 89
imp 8573 25772
imp 25773 89
imp 25774 89
imp 25769 25775
imp 25776 89
imp 25777 89
all 25778
imp 25779 89
imp 25780 89
all 25781
imp 25782 89
imp 25783 89
all 25784
imp 25785 89
imp 25786 89
all 25787
imp 25788 89
imp 25768 25789
imp 25790 89
imp 25764 25791
imp 25792 89
+ 314 352
= 25794 342
= 1554 142
imp 6802 25796
imp 5589 25797
imp 8646 25798
imp 25795 25799
imp 25793 25800
all 25801
= 5036 1526
imp 25803 89
all 25804
imp 25805 89
imp 25806 3990
= 7654 1050
imp 25808 89
all 25809
imp 25810 89
= 7659 1163
imp 7719 7586
imp 25813 89
imp 25814 89
imp 5082 25815
imp 25816 89
imp 25817 89
imp 25812 25818
imp 25819 89
imp 25820 89
all 25821
imp 25822 89
imp 25823 89
all 25824
imp 25825 89
imp 25826 89
all 25827
imp 25828 89
imp 25829 89
all 25830
imp 25831 89
imp 25811 25832
imp 25833 89
imp 25807 25834
imp 25835 89
+ 1058 313
= 25837 268
imp 8407 5402
imp 5715 25839
imp 1162 25840
imp 25838 25841
imp 25836 25842
all 25843
all 25844
= 5153 1491
imp 25846 89
all 25847
imp 25848 89
imp 25849 4048
= 5036 1171
imp 25851 89
all 25852
imp 25853 89
= 7814 1126
imp 7875 5123
imp 25856 89
imp 25857 89
imp 5195 25858
imp 25859 89
imp 25860 89
imp 25855 25861
imp 25862 89
imp 25863 89
all 25864
imp 25865 89
imp 25866 89
all 25867
imp 25868 89
imp 25869 89
all 25870
imp 25871 89
imp 25872 89
all 25873
imp 25874 89
imp 25854 25875
imp 25876 89
imp 25850 25877
imp 25878 89
imp 418 5488
imp 7925 25880
imp 5789 25881
imp 23421 25882
imp 25879 25883
all 25884
all 25885
all 25886
= 5250 1172
imp 25888 89
all 25889
imp 25890 89
imp 25891 1117
= 5153 1134
imp 25893 89
all 25894
imp 25895 89
= 7943 4506
imp 5291 24978
imp 25898 89
imp 25899 89
imp 25897 25900
imp 25901 89
imp 25902 89
all 25903
imp 25904 89
imp 25905 89
all 25906
imp 25907 89
imp 25908 89
all 25909
imp 25910 89
imp 25911 89
all 25912
imp 25913 89
imp 25896 25914
imp 25915 89
imp 25892 25916
imp 25917 89
imp 7478 1458
imp 8490 25919
imp 25727 25920
imp 25918 25921
all 25922
all 25923
all 25924
all 25925
spec 25663 391 25664
spec 25926 127 25927
spec 25887 249 25928
spec 25845 17 25929
spec 25802 392 25930
spec 25759 1 25931
mp 25717 25932 3646
mp 25692 25933 3646
mp 1811 25934 3646
mp 24736 25935 25266
mp 6763 25936 3646
refl 25307
law 25938
subst 25691 25307 17 25937 25939
subst 25690 17 25307 25940 25526
subst 25534 17 25304 25687 25941
subst 25316 25317 6868 25531 25942
* 5 2135
* 1 25944
* 127 12947
* 5 25946
* 1 25947
* 5 6897
* 1 25949
* 1 12150
* 5 12886
* 1 25952
* 142 12947
* 5 25954
* 1 25955
* 5 12813
* 1 25957
+ 25956 25958
+ 25953 25959
+ 25951 25960
+ 25950 25961
+ 25948 25962
+ 25945 25963
+ 12100 25964
= 1 25315
+ 25948 25950
+ 25945 25967
+ 12100 25968
+ 25961 25969
* 17 12947
* 5 25971
* 390 352
* 249 25973
* 17 25974
* 5 25975
+ 25976 6877
+ 25972 25977
+ 6874 25978
* 5 3198
* 17 12813
* 5 25981
* 142 25973
* 17 25983
* 5 25984
* 17 12808
* 5 25986
+ 25985 25987
+ 25982 25988
+ 25980 25989
+ 25979 25990
= 25991 1
+ 25950 25960
+ 25948 25993
+ 25945 25994
+ 12100 25995
+ 25951 25996
+ 25987 25978
+ 25985 25998
+ 25982 25999
+ 25980 26000
+ 6874 26001
= 26002 1
+ 25951 25995
+ 12100 26004
+ 6874 26000
+ 25980 26006
+ 25980 1
= 26007 26008
= 26006 1
+ 25951 25994
+ 25945 26011
+ 6874 25999
+ 25982 26013
+ 25982 1
= 26014 26015
= 26013 1
+ 25951 25993
+ 25948 26018
+ 6874 25998
+ 25985 26020
+ 25985 1
= 26021 26022
+ 25987 1
+ 6874 26024
+ 6874 1
+ 25987 26026
= 26025 26027
+ 6898 8
+ 5 6900
= 26029 26030
all 26031
spec 34 25951 3646
spec 26032 25950 26033
spec 26028 25960 26034
refl 26019
law 26036
subst 26023 26018 25962 26035 26037
+ 6874 26022
+ 25985 26026
= 26039 26040
spec 26032 25948 26033
spec 26041 25993 26042
subst 26017 26019 25963 26038 26043
refl 26012
law 26045
subst 26016 26011 25963 26044 26046
+ 6874 26015
+ 25982 26026
= 26048 26049
spec 26032 25945 26033
spec 26050 25994 26051
subst 26010 26012 25964 26047 26052
refl 26005
law 26054
subst 26009 26004 25964 26053 26055
+ 6874 26008
+ 25980 26026
= 26057 26058
spec 26032 12100 26033
spec 26059 25995 26060
subst 26003 26005 25965 26056 26061
+ 25960 25969
+ 25951 26063
+ 25978 25990
+ 6874 26065
= 26066 26026
= 26065 1
+ 25950 25959
+ 25948 26069
+ 25945 26070
+ 12100 26071
+ 25953 26072
+ 25987 25977
+ 25985 26074
+ 25982 26075
+ 25980 26076
+ 25972 26077
= 26078 1
+ 25953 26071
+ 12100 26080
+ 25972 26076
+ 25980 26082
= 26083 26008
= 26082 1
+ 25953 26070
+ 25945 26086
+ 25972 26075
+ 25982 26088
= 26089 26015
= 26088 1
+ 25953 26069
+ 25948 26092
+ 25972 26074
+ 25985 26094
= 26095 26022
+ 25972 26024
+ 25972 1
+ 25987 26098
= 26097 26099
* 127 25973
* 17 26101
+ 26102 8
+ 26102 1
+ 5 26104
= 26103 26105
all 26106
spec 34 25953 3646
spec 26107 25950 26108
spec 26100 25959 26109
refl 26093
law 26111
subst 26096 26092 25993 26110 26112
+ 25972 26022
+ 25985 26098
= 26114 26115
spec 26107 25948 26108
spec 26116 26069 26117
subst 26091 26093 25994 26113 26118
refl 26087
law 26120
subst 26090 26086 25994 26119 26121
+ 25972 26015
+ 25982 26098
= 26123 26124
spec 26107 25945 26108
spec 26125 26070 26126
subst 26085 26087 25995 26122 26127
refl 26081
law 26129
subst 26084 26080 25995 26128 26130
+ 25972 26008
+ 25980 26098
= 26132 26133
spec 26107 12100 26108
spec 26134 26071 26135
subst 26079 26081 25996 26131 26136
+ 25959 25969
+ 25953 26138
+ 25977 25990
+ 25972 26140
= 26141 26098
= 26140 1
+ 25950 25958
+ 25948 26144
+ 25945 26145
+ 12100 26146
+ 25956 26147
+ 25987 6877
+ 25985 26149
+ 25982 26150
+ 25980 26151
+ 25976 26152
= 26153 1
+ 25956 26146
+ 12100 26155
+ 25976 26151
+ 25980 26157
= 26158 26008
= 26157 1
+ 25956 26145
+ 25945 26161
+ 25976 26150
+ 25982 26163
= 26164 26015
= 26163 1
+ 25956 26144
+ 25948 26167
+ 25976 26149
+ 25985 26169
= 26170 26022
+ 25976 26024
+ 25976 1
+ 25987 26173
= 26172 26174
* 352 313
* 390 26176
* 127 26177
* 17 26178
+ 26179 8
+ 26179 1
+ 5 26181
= 26180 26182
all 26183
spec 34 25956 3646
spec 26184 25950 26185
spec 26175 25958 26186
refl 26168
law 26188
subst 26171 26167 26069 26187 26189
+ 25976 26022
+ 25985 26173
= 26191 26192
spec 26184 25948 26185
spec 26193 26144 26194
subst 26166 26168 26070 26190 26195
refl 26162
law 26197
subst 26165 26161 26070 26196 26198
+ 25976 26015
+ 25982 26173
= 26200 26201
spec 26184 25945 26185
spec 26202 26145 26203
subst 26160 26162 26071 26199 26204
refl 26156
law 26206
subst 26159 26155 26071 26205 26207
+ 25976 26008
+ 25980 26173
= 26209 26210
spec 26184 12100 26185
spec 26211 26146 26212
subst 26154 26156 26072 26208 26213
+ 25958 25969
+ 25956 26215
+ 6877 25990
+ 25976 26217
= 26218 26173
= 26217 1
+ 25958 25968
+ 12100 26221
+ 6877 25989
+ 25980 26223
= 26224 26008
= 26223 1
+ 25958 25967
+ 25945 26227
+ 6877 25988
+ 25982 26229
= 26230 26015
= 26229 1
+ 25958 25950
+ 25948 26233
+ 6877 25987
+ 25985 26235
= 26236 26022
+ 6877 1
+ 1 6877
= 26238 26239
spec 15 25958 3646
spec 26240 25950 26241
refl 26234
law 26243
subst 26237 26233 26144 26242 26244
+ 6877 26022
+ 25985 26238
= 26246 26247
* 127 6885
* 17 26249
+ 26250 8
+ 26250 1
+ 5 26252
= 26251 26253
all 26254
spec 34 25958 3646
spec 26255 25948 26256
spec 26248 25950 26257
subst 26232 26234 26145 26245 26258
refl 26228
law 26260
subst 26231 26227 26145 26259 26261
+ 6877 26015
+ 25982 26238
= 26263 26264
spec 26255 25945 26256
spec 26265 25967 26266
subst 26226 26228 26146 26262 26267
refl 26222
law 26269
subst 26225 26221 26146 26268 26270
+ 6877 26008
+ 25980 26238
= 26272 26273
spec 26255 12100 26256
spec 26274 25968 26275
subst 26220 26222 26147 26271 26276
refl 26216
law 26278
subst 26219 26215 26147 26277 26279
+ 25977 1
+ 25976 26238
= 26281 26282
+ 26179 5
+ 26284 1
= 26285 26180
all 26286
spec 23 25956 3646
spec 26287 25958 26288
spec 26283 25969 26289
subst 26143 26216 26148 26280 26290
subst 26143 26148 26072 26214 26291
refl 26139
law 26293
subst 26142 26138 26072 26292 26294
+ 25978 1
+ 25972 26281
= 26296 26297
+ 26102 5
+ 26299 1
= 26300 26103
all 26301
spec 23 25953 3646
spec 26302 25959 26303
spec 26298 25969 26304
subst 26068 26139 26073 26295 26305
subst 26068 26073 25996 26137 26306
refl 26064
law 26308
subst 26067 26063 25996 26307 26309
+ 25979 1
+ 6874 26296
= 26311 26312
+ 6898 5
+ 26314 1
= 26315 26029
all 26316
spec 23 25951 3646
spec 26317 25960 26318
spec 26313 25969 26319
subst 25992 26064 25997 26310 26320
subst 25992 25997 25965 26062 26321
+ 25961 25308
+ 25979 25314
= 26324 26311
= 25314 1
+ 12100 25950
* 25182 26327
+ 25980 25987
* 25082 26329
= 26330 1
+ 25945 25948
+ 26327 26332
+ 25982 25985
+ 26329 26334
= 26335 1
+ 25950 26332
+ 12100 26337
+ 25987 26334
+ 25980 26339
= 26340 26008
= 26339 1
+ 25950 25948
+ 25945 26343
+ 25987 25985
+ 25982 26345
= 26346 26015
+ 1 25987
= 26024 26348
spec 15 25950 3646
spec 26349 25948 26350
refl 26344
law 26352
subst 26347 26343 25967 26351 26353
+ 25987 26015
+ 25982 26024
= 26355 26356
* 127 12829
* 17 26358
+ 26359 8
+ 26359 1
+ 5 26361
= 26360 26362
all 26363
spec 34 25950 3646
spec 26364 25945 26365
spec 26357 25948 26366
subst 26342 26344 25968 26354 26367
refl 26338
law 26369
subst 26341 26337 25968 26368 26370
+ 26329 1
+ 25980 26024
= 26372 26373
* 17 2135
+ 26375 5
+ 26376 1
+ 26375 8
= 26377 26378
all 26379
spec 23 12100 3646
spec 26380 25950 26381
spec 26374 26332 26382
subst 26336 26338 25969 26371 26383
* 51 26327
* 249 26327
+ 26385 26386
* 51 26329
* 390 26329
+ 26388 26389
= 26390 1
+ 26327 26386
+ 26329 26389
= 26393 26372
= 26389 1
* 249 12100
* 249 25950
+ 26396 26397
* 390 25980
* 390 25987
+ 26399 26400
= 26401 1
+ 25945 26397
+ 25982 26400
= 26404 26015
= 26400 1
* 249 25949
* 1 26407
* 390 25986
* 5 26409
= 26410 59
= 26409 1
* 249 6897
* 5 26413
* 390 12808
* 17 26415
= 26416 70
= 26415 1
* 2135 390
* 12813 1
* 142 2760
= 26420 26421
spec 12167 249 12168
spec 26422 390 26423
* 2440 390
* 18626 352
= 26426 9087
spec 6934 127 6935
refl 26425
law 26429
subst 26427 2440 2135 26428 26430
= 1 26426
* 18626 1
* 390 2215
= 26433 26434
spec 6948 127 6949
spec 26435 390 26436
subst 26432 26425 26413 26437 26430
subst 26418 26425 26419 26431 26438
subst 26418 26419 25946 26424 26439
refl 26414
law 26441
subst 26417 26413 25946 26440 26442
* 2058 6897
spec 6962 6897 6968
* 2949 6897
* 6971 12808
* 1 12808
= 26447 26448
refl 26446
law 26450
subst 26449 2949 2058 6975 26451
= 1 26447
spec 6982 6897 6983
subst 26453 26446 26407 26454 26451
subst 26412 26446 26444 26452 26455
subst 26412 26444 26414 26445 26456
subst 26412 26414 25947 26443 26457
refl 26408
law 26459
subst 26411 26407 25947 26458 26460
* 14344 25949
* 2345 1
* 5 2760
= 26463 26464
spec 85 249 12118
spec 26465 25949 26466
* 2560 25949
* 9260 25986
* 1 25986
= 26469 26470
spec 6934 1 6935
refl 26468
law 26473
subst 26471 2560 14344 26472 26474
= 1 26469
spec 6948 1 6949
spec 19974 25949 26477
subst 26476 26468 26397 26478 26474
subst 26406 26468 26462 26475 26479
subst 26406 26462 26408 26467 26480
subst 26406 26408 25948 26461 26481
refl 26403
law 26483
subst 26405 26397 25948 26482 26484
+ 1 26400
= 26401 26486
= 26399 1
* 249 12090
* 1 26489
* 390 3198
* 5 26491
= 26492 59
= 26491 1
* 5 2440
* 17 18626
= 26496 70
refl 26495
law 26498
subst 26497 2440 2135 26428 26499
* 2058 127
spec 6962 127 6968
* 2949 127
* 6971 142
= 26504 12142
refl 26503
law 26506
subst 26505 2949 2058 6975 26507
= 1 26504
spec 6982 127 6983
subst 26509 26503 26489 26510 26507
subst 26494 26503 26501 26508 26511
subst 26494 26501 26495 26502 26512
subst 26494 26495 25944 26500 26513
refl 26490
law 26515
subst 26493 26489 25944 26514 26516
* 14344 12090
spec 26465 12090 26466
* 2560 12090
* 9260 3198
* 1 3198
= 26521 26522
refl 26520
law 26524
subst 26523 2560 14344 26472 26525
= 1 26521
spec 19974 12090 26477
subst 26527 26520 26396 26528 26525
subst 26488 26520 26518 26526 26529
subst 26488 26518 26490 26519 26530
subst 26488 26490 25945 26517 26531
refl 26398
law 26533
subst 26487 26396 25945 26532 26534
subst 26402 26403 26332 26485 26535
* 390 26008
+ 26399 2760
= 26537 26538
spec 7121 12100 7122
spec 26539 25950 26540
subst 26395 26398 26332 26536 26541
refl 26392
law 26543
subst 26394 26386 26332 26542 26544
+ 1 26389
= 26390 26546
= 26388 1
* 51 12100
* 51 25950
+ 26549 26550
* 51 25980
* 51 25987
+ 26552 26553
= 26554 1
+ 12100 26550
+ 25980 26553
= 26557 26008
spec 56 25950 3646
refl 26556
law 26560
subst 26558 26550 25950 26559 26561
+ 1 26553
= 26554 26563
spec 56 12100 3646
refl 26551
law 26566
subst 26564 26549 12100 26565 26567
subst 26555 26556 26327 26562 26568
* 51 26008
+ 26552 55
= 26570 26571
* 51 8
+ 253 55
= 26573 26574
all 26575
spec 74 51 3646
spec 26576 12100 26577
spec 26572 25950 26578
subst 26548 26551 26327 26569 26579
refl 26387
law 26581
subst 26547 26385 26327 26580 26582
subst 26391 26392 26333 26545 26583
spec 25482 26327 25483
subst 26331 26387 26333 26584 26585
subst 26331 26333 25969 26384 26586
* 25182 25307
* 25082 25313
= 26589 25480
= 25313 1
+ 64 20780
* 26592 127
* 7162 142
= 26594 1
* 64 127
* 20780 127
+ 26596 26597
* 6883 142
* 6904 142
+ 26599 26600
= 26601 1
+ 12100 26597
+ 25980 26600
= 26604 26008
= 26600 1
* 2345 127
* 1 26607
* 6903 142
* 5 26609
= 26610 59
= 26609 1
* 5 6929
* 17 18065
= 26614 70
spec 9231 127 9232
refl 26613
law 26617
subst 26615 6929 6897 26616 26618
spec 9257 127 9258
subst 26612 26613 25949 26619 26620
refl 26608
law 26622
subst 26611 26607 25949 26621 26623
* 6904 1
* 5 9255
= 26625 26626
spec 85 2345 12118
spec 26627 127 26628
subst 26606 26608 25950 26624 26629
refl 26603
law 26631
subst 26605 26597 25950 26630 26632
+ 1 26600
= 26601 26634
spec 12117 127 12119
refl 26598
law 26637
subst 26635 26596 12100 26636 26638
subst 26602 26603 26327 26633 26639
* 7162 1
+ 12115 26625
= 26641 26642
+ 3203 5
* 26644 1
+ 7213 59
= 26645 26646
all 26647
spec 80 64 3646
spec 26648 20780 26649
spec 26643 127 26650
subst 26595 26598 26327 26640 26651
= 25313 12142
= 6869 1
+ 5 2345
* 26655 1
= 7239 1
+ 59 26463
= 7244 1
+ 64 26463
+ 6883 1
= 7248 26661
= 7243 1
* 5 6933
= 7253 1
* 64 390
spec 12117 390 12119
= 7258 9087
refl 5401
law 26669
subst 26668 59 64 9691 26670
= 1 7258
spec 84 390 12129
subst 26672 5401 26664 26673 26670
subst 26665 5401 26666 26671 26674
subst 26665 26666 20780 26667 26675
= 7272 70
refl 26464
law 26678
subst 26677 2760 6933 14974 26679
spec 9257 1 9258
subst 26663 26464 26664 26680 26681
subst 26663 26664 20780 26676 26682
refl 26660
law 26684
subst 26662 26463 20780 26683 26685
+ 1 7243
= 7244 26687
refl 26658
law 26689
subst 26688 59 64 9691 26690
subst 26659 26660 26592 26686 26691
* 7238 1
+ 70 9255
= 26693 26694
* 150 1
+ 493 59
= 26696 26697
all 26698
spec 80 5 3646
spec 26699 2345 26700
spec 26695 1 26701
subst 26657 26658 26592 26692 26702
= 6869 64
= 6868 1
* 25082 5
= 7304 1
+ 253 9260
= 7308 1
+ 5 9260
= 7312 25
refl 26710
law 26712
subst 26711 9260 2345 9265 26713
= 7308 16015
refl 26708
law 26716
subst 26715 253 5 22105 26717
subst 26709 26710 26655 26714 26718
spec 25516 5 25517
subst 26707 26708 26655 26719 26720
= 6868 2634
refl 392
law 26723
subst 26722 391 25082 25173 26724
subst 26705 26706 26655 26721 26725
refl 25306
law 26727
subst 26704 392 26655 26726 26728
subst 26654 26656 26592 26703 26729
subst 26653 25306 26592 26730 25939
subst 26591 26593 26327 26652 26731
refl 26588
law 26733
subst 26590 25307 26327 26732 26734
* 1 25313
= 25314 26736
refl 25308
law 26738
subst 26737 311 25182 25221 26739
subst 26326 26588 26328 26735 26740
subst 26326 26328 25969 26587 26741
refl 26323
law 26743
subst 26325 25308 25969 26742 26744
+ 1 25314
= 25315 26746
= 25312 1
+ 25951 25953
* 25082 26749
+ 6874 25972
* 7100 26751
= 26752 1
+ 26749 25959
+ 26751 1
+ 6874 26098
= 26755 26756
spec 26317 25953 26318
spec 26757 25959 26758
* 51 26749
* 390 26749
+ 26760 26761
* 51 26751
* 352 26751
+ 26763 26764
= 26765 1
+ 26749 26761
+ 26751 26764
= 26768 26755
= 26764 1
+ 25958 25956
spec 26240 25956 26241
* 390 25951
* 390 25953
+ 26773 26774
* 352 6874
* 352 25972
+ 26776 26777
= 26778 1
+ 25958 26774
+ 6877 26777
= 26781 26238
= 26777 1
* 390 25952
* 1 26784
* 352 25971
* 5 26786
= 26787 59
= 26786 1
* 390 12886
* 5 26790
* 352 12947
* 17 26792
= 26793 70
= 26792 1
* 142 3443
* 249 10012
= 26797 2560
spec 9231 249 9232
refl 26796
law 26800
subst 26798 3443 12947 26799 26801
* 12813 249
* 6875 1
* 249 3345
= 26804 26805
spec 19975 390 19976
spec 26806 249 26807
* 18626 249
* 7184 390
= 26810 6933
spec 9231 142 9232
refl 26809
law 26813
subst 26811 18626 12813 26812 26814
= 1 26810
* 7184 1
* 352 2560
= 26817 26818
spec 9244 142 9245
spec 26819 249 26820
subst 26816 26809 26790 26821 26814
subst 26795 26809 26803 26815 26822
subst 26795 26803 26796 26808 26823
subst 26795 26796 25954 26802 26824
refl 26791
law 26826
subst 26794 26790 25954 26825 26827
* 2345 12886
spec 9257 12886 9258
* 9260 12886
* 6995 12947
* 1 12947
= 26832 26833
refl 26831
law 26835
subst 26834 9260 2345 9265 26836
= 1 26832
spec 9272 12886 9273
subst 26838 26831 26784 26839 26836
subst 26789 26831 26829 26837 26840
subst 26789 26829 26791 26830 26841
subst 26789 26791 25955 26828 26842
refl 26785
law 26844
subst 26788 26784 25955 26843 26845
* 6933 25952
spec 14968 25952 14969
* 2760 25952
* 6944 25971
* 1 25971
= 26850 26851
refl 26849
law 26853
subst 26852 2760 6933 14974 26854
= 1 26850
spec 6947 25952 14979
subst 26856 26849 26774 26857 26854
subst 26783 26849 26847 26855 26858
subst 26783 26847 26785 26848 26859
subst 26783 26785 25956 26846 26860
refl 26780
law 26862
subst 26782 26774 25956 26861 26863
+ 1 26777
= 26778 26865
= 26776 1
* 390 12150
* 1 26868
* 352 3193
* 5 26870
= 26871 59
= 26870 1
* 5 18626
= 7185 70
refl 26874
law 26876
subst 26875 18626 12813 26812 26877
* 2345 142
spec 9257 142 9258
* 9260 142
* 6995 249
= 26882 14344
refl 26881
law 26884
subst 26883 9260 2345 9265 26885
= 1 26882
spec 9272 142 9273
subst 26887 26881 26868 26888 26885
subst 26873 26881 26879 26886 26889
subst 26873 26879 26874 26880 26890
subst 26873 26874 25957 26878 26891
refl 26869
law 26893
subst 26872 26868 25957 26892 26894
* 6933 12150
spec 14968 12150 14969
* 2760 12150
* 6944 3193
* 1 3193
= 26899 26900
refl 26898
law 26902
subst 26901 2760 6933 14974 26903
= 1 26899
spec 6947 12150 14979
subst 26905 26898 26773 26906 26903
subst 26867 26898 26896 26904 26907
subst 26867 26896 26869 26897 26908
subst 26867 26869 25958 26895 26909
refl 26775
law 26911
subst 26866 26773 25958 26910 26912
subst 26779 26780 26771 26864 26913
* 352 26026
+ 26776 3345
= 26915 26916
all 15273
spec 74 390 3646
spec 26918 25951 26919
spec 26917 25953 26920
subst 26770 26775 26771 26914 26921
subst 26770 26771 25959 26772 26922
refl 26767
law 26924
subst 26769 26761 25959 26923 26925
+ 1 26764
= 26765 26927
= 26763 1
* 51 25951
* 51 25953
+ 26930 26931
* 51 6874
* 51 25972
+ 26933 26934
= 26935 1
+ 25951 26931
+ 6874 26934
= 26938 26026
spec 56 25953 3646
refl 26937
law 26941
subst 26939 26931 25953 26940 26942
+ 1 26934
= 26935 26944
spec 56 25951 3646
refl 26932
law 26947
subst 26945 26930 25951 26946 26948
subst 26936 26937 26749 26943 26949
* 51 26026
+ 26933 55
= 26951 26952
spec 26576 25951 26577
spec 26953 25953 26954
subst 26929 26932 26749 26950 26955
refl 26762
law 26957
subst 26928 26760 26749 26956 26958
subst 26766 26767 26754 26926 26959
spec 25516 26749 25517
subst 26753 26762 26754 26960 26961
subst 26753 26754 25961 26759 26962
* 25082 25304
* 7100 25311
= 26965 25514
= 25311 1
* 1 2058
+ 64 26968
* 26969 142
+ 6883 9036
* 26971 249
= 26972 1
* 64 142
* 26968 142
+ 26974 26975
* 9036 249
+ 7167 26977
= 26978 1
+ 25951 26975
+ 6874 26977
= 26981 26026
= 26977 1
* 2058 142
* 1 26984
* 6959 249
* 5 26986
= 26987 59
= 26986 1
* 5 3402
* 17 3443
= 26991 70
spec 6934 142 6935
refl 26990
law 26994
subst 26992 3402 12886 26993 26995
spec 6962 142 6968
subst 26989 26990 25952 26996 26997
refl 26985
law 26999
subst 26988 26984 25952 26998 27000
* 9036 1
* 5 6960
= 27002 27003
spec 85 2058 12118
spec 27004 142 27005
subst 26983 26985 25953 27001 27006
refl 26980
law 27008
subst 26982 26975 25953 27007 27009
+ 1 26977
= 26978 27011
spec 12117 142 12119
refl 26976
law 27014
subst 27012 26974 25951 27013 27015
subst 26979 26980 26749 27010 27016
* 26971 1
+ 12115 27002
= 27018 27019
spec 26648 26968 26649
spec 27020 142 27021
subst 26973 26976 26749 27017 27022
= 25311 14344
= 25310 1
+ 1 14344
* 5 27026
* 17 26655
= 27028 1
* 5 14344
+ 59 27030
+ 69 15061
= 27032 1
+ 64 27030
+ 6883 15061
= 27035 26661
= 15061 1
* 64 249
spec 12117 249 12119
= 6859 6933
refl 1554
law 27041
subst 27040 59 64 9691 27042
= 1 6859
spec 84 249 12129
subst 27044 1554 27030 27045 27042
subst 27037 1554 27038 27043 27046
subst 27037 27038 26968 27039 27047
refl 27034
law 27049
subst 27036 27030 26968 27048 27050
+ 1 15061
= 27032 27052
refl 27031
law 27054
subst 27053 59 64 9691 27055
subst 27033 27034 26969 27051 27056
* 127 8
+ 163 493
= 27058 27059
all 27060
spec 74 5 3646
spec 27061 1 27062
spec 72 14344 27063
subst 27029 27031 26969 27057 27064
= 25310 70
= 392 1
* 25182 1
= 26706 1
+ 55 2560
= 26708 1
+ 1 2560
= 26710 8
refl 27072
law 27074
subst 27073 2560 14344 26472 27075
= 26708 16011
refl 27070
law 27078
subst 27077 55 1 20406 27079
subst 27071 27072 27026 27076 27080
spec 25482 1 25483
subst 27069 27070 27026 27081 27082
= 392 64
refl 24683
law 27085
subst 27084 311 25182 25221 27086
subst 27067 27068 27026 27083 27087
refl 25303
law 27089
subst 27066 24683 27026 27088 27090
subst 27025 27027 26969 27065 27091
subst 27024 25303 26969 27092 25686
subst 26967 26970 26749 27023 27093
refl 26964
law 27095
subst 26966 25304 26749 27094 27096
* 1 25311
= 25312 27098
refl 25305
law 27100
subst 27099 391 25082 25173 27101
subst 26748 26964 26750 27097 27102
subst 26748 26750 25961 26963 27103
refl 25309
law 27105
subst 26747 25305 25961 27104 27106
subst 25316 26323 25970 26745 27107
subst 25316 25970 25965 26322 27108
subst 25966 25309 25965 27109 27106
* 5 12947
* 1 27111
+ 27112 20780
+ 26968 27113
+ 64 27114
* 27115 15749
* 17 25973
* 5 27117
+ 27118 6904
+ 9036 27119
+ 6883 27120
* 27121 15789
= 27122 1
+ 12100 25951
+ 27124 25995
+ 25980 6874
+ 27126 26000
= 27127 1
+ 27126 1
= 27129 26058
spec 26380 25951 26381
spec 27130 25995 27131
subst 27128 26005 25965 26056 27132
* 64 15749
* 27114 15749
+ 27134 27135
* 6883 15789
* 27120 15789
+ 27137 27138
= 27139 1
+ 27124 27135
+ 27126 27138
= 27142 27129
= 27138 1
+ 25945 25953
+ 27145 26070
+ 25982 25972
+ 27147 26075
= 27148 1
+ 27147 1
= 27150 26124
* 127 6875
* 17 27152
+ 27153 5
+ 27154 1
+ 27153 8
= 27155 27156
all 27157
spec 23 25945 3646
spec 27158 25953 27159
spec 27151 26070 27160
subst 27149 26087 25995 26122 27161
* 26968 15749
* 27113 15749
+ 27163 27164
* 9036 15789
* 27119 15789
+ 27166 27167
= 27168 1
+ 27145 27164
+ 27147 27167
= 27171 27150
= 27167 1
+ 25948 25956
+ 27174 26144
+ 25985 25976
+ 27176 26149
= 27177 1
+ 27176 1
= 27179 26192
* 249 26176
* 127 27181
* 17 27182
+ 27183 5
+ 27184 1
+ 27183 8
= 27185 27186
all 27187
spec 23 25948 3646
spec 27188 25956 27189
spec 27180 26144 27190
subst 27178 26168 26070 26190 27191
* 27112 15749
* 20780 15749
+ 27193 27194
* 27118 15789
* 6904 15789
+ 27196 27197
= 27198 1
+ 27174 27194
+ 27176 27197
= 27201 27179
= 27197 1
* 20780 142
+ 26597 27204
+ 26600 7168
= 27206 1
+ 25950 27204
+ 25987 7168
= 27209 26024
= 7168 1
* 1 26879
= 7179 59
= 7178 1
subst 27214 26874 25957 26878 26880
refl 27212
law 27216
subst 27213 26879 25957 27215 27217
spec 26627 142 26628
subst 27211 27212 25958 27218 27219
refl 27208
law 27221
subst 27210 27204 25958 27220 27222
+ 1 7168
= 27206 27224
refl 27205
law 27226
subst 27225 26597 25950 26630 27227
subst 27207 27208 26144 27223 27228
* 6904 143
+ 26600 26625
= 27230 27231
* 6907 8
* 6907 5
+ 27234 7202
= 27233 27235
all 27236
spec 74 20780 3646
spec 27237 127 27238
spec 27232 142 27239
subst 27203 27205 26144 27229 27240
refl 27200
law 27242
subst 27202 27194 26144 27241 27243
+ 1 27197
= 27198 27245
= 27196 1
* 27112 127
* 27112 142
+ 27248 27249
* 27118 142
* 27118 249
+ 27251 27252
= 27253 1
+ 25948 27249
+ 25985 27252
= 27256 26022
= 27252 1
* 27111 142
* 1 27259
* 27117 249
* 5 27261
= 27262 59
= 27261 1
* 12947 142
* 5 27265
* 25973 249
* 17 27267
= 27268 70
= 27267 1
* 249 12813
* 390 6875
= 27272 1
* 12886 390
* 12947 1
* 249 2760
= 27275 27276
spec 19975 249 19976
spec 27277 390 27278
* 3402 390
* 3443 352
= 27281 9087
refl 27280
law 27283
subst 27282 3402 12886 26993 27284
= 1 27281
* 3443 1
* 390 2560
= 27287 27288
spec 6948 142 6949
spec 27289 390 27290
subst 27286 27280 27271 27291 27284
subst 27273 27280 27274 27285 27292
subst 27273 27274 25954 27279 27293
* 249 18626
* 390 7184
= 27296 2760
refl 27295
law 27298
subst 27297 18626 12813 26812 27299
* 25973 1
* 390 3345
= 27301 27302
spec 6948 390 6949
spec 27303 142 27304
subst 27270 27295 27271 27300 27305
subst 27270 27271 25954 27294 27306
refl 27266
law 27308
subst 27269 27265 25954 27307 27309
* 27117 1
* 17 27301
= 27311 27312
spec 6966 12947 6967
spec 27313 142 27314
subst 27264 27266 25955 27310 27315
refl 27260
law 27317
subst 27263 27259 25955 27316 27318
* 27118 1
* 5 27311
= 27320 27321
spec 85 27111 12118
spec 27322 142 27323
subst 27258 27260 25956 27319 27324
refl 27255
law 27326
subst 27257 27249 25956 27325 27327
+ 1 27252
= 27253 27329
= 27251 1
* 27111 127
* 1 27332
* 27117 142
* 5 27334
= 27335 59
= 27334 1
* 12947 127
* 5 27338
* 25973 142
* 17 27340
= 27341 70
= 27340 1
* 249 6929
* 390 18065
= 27345 2760
refl 27344
law 27347
subst 27346 6929 6897 26616 27348
spec 27303 127 27304
subst 27343 27344 26413 27349 27350
subst 27343 26413 25946 26440 27351
refl 27339
law 27353
subst 27342 27338 25946 27352 27354
spec 27313 127 27314
subst 27337 27339 25947 27355 27356
refl 27333
law 27358
subst 27336 27332 25947 27357 27359
spec 27322 127 27323
subst 27331 27333 25948 27360 27361
refl 27250
law 27363
subst 27330 27248 25948 27362 27364
subst 27254 27255 27174 27328 27365
* 27118 143
+ 27251 27320
= 27367 27368
* 127 26176
* 17 27370
* 27371 8
* 27371 5
* 27371 1
+ 27373 27374
= 27372 27375
all 27376
spec 74 27112 3646
spec 27377 127 27378
spec 27369 142 27379
subst 27247 27250 27174 27366 27380
refl 27195
law 27382
subst 27246 27193 27174 27381 27383
subst 27199 27200 27175 27244 27384
* 27119 1
+ 27320 26625
= 27386 27387
+ 27371 5
* 27389 1
+ 27374 59
= 27390 27391
all 27392
spec 80 27112 3646
spec 27393 20780 27394
spec 27388 15749 27395
subst 27173 27195 27175 27385 27396
subst 27173 27175 26070 27192 27397
refl 27170
law 27399
subst 27172 27164 26070 27398 27400
+ 1 27167
= 27168 27402
= 27166 1
* 26968 127
+ 27405 26975
* 9036 142
+ 27407 26977
= 27408 1
+ 25945 26975
+ 25982 26977
= 27411 26015
refl 27410
law 27413
subst 27412 26975 25953 27007 27414
= 27408 27011
= 27407 1
* 1 26501
* 6959 142
* 5 27419
= 27420 59
= 27419 1
subst 27422 26495 25944 26500 26502
refl 27418
law 27424
subst 27421 26501 25944 27423 27425
spec 27004 127 27005
subst 27417 27418 25945 27426 27427
refl 27406
law 27429
subst 27416 27405 25945 27428 27430
subst 27409 27410 27145 27415 27431
* 9036 143
+ 27407 27002
= 27433 27434
* 9044 8
* 9044 5
* 9044 1
+ 27437 27438
= 27436 27439
all 27440
spec 74 26968 3646
spec 27441 127 27442
spec 27435 142 27443
subst 27404 27406 27145 27432 27444
refl 27165
law 27446
subst 27403 27163 27145 27445 27447
subst 27169 27170 27146 27401 27448
* 27120 1
+ 27002 27386
= 27450 27451
+ 9044 5
* 27453 1
+ 27438 59
= 27454 27455
all 27456
spec 80 26968 3646
spec 27457 27113 27458
spec 27452 15749 27459
subst 27144 27165 27146 27449 27460
subst 27144 27146 25995 27162 27461
refl 27141
law 27463
subst 27143 27135 25995 27462 27464
+ 1 27138
= 27139 27466
= 27137 1
+ 26596 26974
+ 26599 7167
= 27470 1
+ 12100 26974
+ 25980 7167
= 27473 26008
refl 27472
law 27475
subst 27474 26974 25951 27013 27476
+ 1 7167
= 27470 27478
refl 27469
law 27480
subst 27479 26596 12100 26636 27481
subst 27471 27472 27124 27477 27482
* 6883 143
+ 26599 12115
= 27484 27485
* 3203 8
* 3203 5
+ 27488 7213
= 27487 27489
all 27490
spec 74 64 3646
spec 27491 127 27492
spec 27486 142 27493
subst 27468 27469 27124 27483 27494
refl 27136
law 27496
subst 27467 27134 27124 27495 27497
subst 27140 27141 27125 27465 27498
* 27121 1
+ 12115 27450
= 27500 27501
spec 26648 27114 26649
spec 27502 15749 27503
subst 27123 27136 27125 27499 27504
subst 27123 27125 25965 27133 27505
* 27115 248
* 27121 1701
= 27508 27500
spec 15053 127 15054
refl 27507
law 27511
subst 27509 248 15749 27510 27512
* 1 1701
= 25301 27514
= 25300 1
* 26655 27026
* 7238 26655
= 27518 1
+ 26969 27113
+ 26971 1
+ 9036 1
+ 6883 27522
= 27521 27523
+ 26644 1
+ 3203 8
= 27525 27526
all 27527
spec 23 64 3646
spec 27528 26968 27529
spec 27524 27113 27530
* 2345 27026
+ 27027 27532
* 6903 26655
+ 27028 27534
= 27535 1
+ 26969 27532
+ 26971 27534
= 27538 27521
= 27534 1
+ 20780 27112
+ 6904 1
+ 1 6904
= 27542 27543
spec 15 20780 3646
spec 27544 27112 27545
* 2345 14344
+ 26463 27547
* 6903 2345
+ 7243 27549
= 27550 1
+ 20780 27547
+ 6904 27549
= 27553 27542
= 27549 1
* 5 26833
* 5 25973
* 17 27557
= 27558 1
* 64 12947
spec 12117 12947 12119
* 59 12947
* 69 25973
* 1 25973
= 27563 27564
refl 27562
law 27566
subst 27565 59 64 9691 27567
= 1 27563
spec 84 12947 12129
subst 27569 27562 27556 27570 27567
subst 27559 27562 27560 27568 27571
subst 27559 27560 27112 27561 27572
* 390 14344
* 5 27574
* 352 2345
* 17 27576
= 27577 70
= 27576 1
* 1 3443
* 5 10012
= 27581 59
refl 27580
law 27583
subst 27582 3443 12947 26799 27584
* 6933 249
spec 14968 249 14969
* 2760 249
* 6944 390
= 27589 6933
refl 27588
law 27591
subst 27590 2760 6933 14974 27592
= 1 27589
spec 6947 249 14979
subst 27594 27588 27574 27595 27592
subst 27579 27588 27586 27593 27596
subst 27579 27586 27580 27587 27597
subst 27579 27580 26833 27585 27598
refl 27575
law 27600
subst 27578 27574 26833 27599 27601
spec 9257 14344 9258
subst 27555 27575 27556 27602 27603
subst 27555 27556 27112 27573 27604
refl 27552
law 27606
subst 27554 27547 27112 27605 27607
+ 1 27549
= 27550 27609
refl 27548
law 27611
subst 27610 26463 20780 26683 27612
subst 27551 27552 27541 27608 27613
* 6903 8
+ 7243 9255
= 27615 27616
* 6906 8
* 6906 5
+ 27619 7193
= 27618 27620
all 27621
spec 74 2345 3646
spec 27622 1 27623
spec 27617 14344 27624
subst 27540 27548 27541 27614 27625
subst 27540 27541 27113 27546 27626
refl 27537
law 27628
subst 27539 27532 27113 27627 27629
+ 1 27534
= 27535 27631
refl 27533
law 27633
subst 27632 27027 26969 27065 27634
subst 27536 27537 27520 27630 27635
spec 26695 27026 26701
subst 27519 27533 27520 27636 27637
subst 27519 27520 27115 27531 27638
* 26655 24683
* 7238 392
= 27641 26693
refl 27640
law 27643
subst 27642 24683 27026 27088 27644
* 1 392
= 25300 27646
refl 24684
law 27648
subst 27647 392 26655 26726 27649
subst 27516 27640 27517 27645 27650
subst 27516 27517 27115 27639 27651
refl 24685
law 27653
subst 27515 24684 27115 27652 27654
subst 25302 27507 27116 27513 27655
subst 25302 27116 25965 27506 27656
subst 25302 25965 25309 27110 27657
subst 25302 25309 6868 25943 27658
mp 24686 25299 27659
mp 24682 3646 27660
intro 27661
gen 27662
mp 6765 6766 27663
intro 27664
dne 27665
mp 24651 3646 27666
intro 27667
gen 27668
mp 6765 6766 27669
intro 27670
dne 27671
mp 24620 3646 27672
intro 27673
gen 27674
mp 6765 6766 27675
intro 27676
dne 27677
intro 27678
intro 27679
intro 27680
gen 27681
gen 27682
gen 27683
gen 27684
gen 27685
mp 1739 24595 27686
intro 27687
mp 1226 3646 3646
intro 27689
intro 27690
mp 1228 3646 27691
intro 27692
dne 27693
spec 1121 127 3646
mp 1049 27695 3646
intro 27696
mp 1123 27694 27697
= 9697 127
= 24282 142
* 3075 352
= 27701 249
* 3402 313
= 27703 390
* 3443 342
= 27705 1
= 7515 1137
imp 27707 89
all 27708
imp 27709 89
+ 1142 342
= 17 27711
imp 27712 89
all 27713
imp 27714 89
imp 27715 89
imp 27710 27716
imp 27717 89
imp 27718 89
imp 1133 27719
imp 27720 89
imp 27721 89
imp 267 27722
imp 27723 89
imp 27724 89
all 27725
imp 27726 89
imp 27727 89
all 27728
imp 27729 89
= 7654 5764
imp 27731 89
all 27732
imp 27733 89
+ 5769 268
= 17 27735
imp 27736 89
all 27737
imp 27738 89
imp 27739 89
imp 27734 27740
imp 27741 89
imp 27742 89
imp 5762 27743
imp 27744 89
imp 27745 89
imp 267 27746
imp 27747 89
imp 27748 89
all 27749
imp 27750 89
imp 27751 89
all 27752
imp 27753 89
imp 5762 6109
imp 27755 89
imp 27756 89
imp 267 27757
imp 27758 89
imp 27759 89
all 27760
imp 27761 89
imp 27762 89
all 27763
imp 27764 89
imp 27765 14290
imp 27754 27766
= 389 8465
imp 27768 89
all 27769
imp 27770 89
+ 8470 127
= 17 27772
imp 27773 89
all 27774
imp 27775 89
imp 27776 89
imp 27771 27777
imp 27778 89
imp 27779 89
imp 8463 27780
imp 27781 89
imp 27782 89
imp 267 27783
imp 27784 89
imp 27785 89
all 27786
imp 27787 89
imp 27788 89
all 27789
imp 27790 89
imp 27791 119
imp 8597 27792
all 27793
spec 1456 268 3646
spec 27794 390 27795
spec 27767 17 27796
mp 27730 27797 3646
mp 1162 27798 3646
refl 390
law 27800
subst 3292 390 17 27799 27801
* 14344 342
= 27803 127
= 5745 1174
imp 27805 89
all 27806
imp 27807 89
+ 1179 313
= 17 27809
imp 27810 89
all 27811
imp 27812 89
imp 27813 89
imp 27808 27814
imp 27815 89
imp 27816 89
imp 1170 27817
imp 27818 89
imp 27819 89
imp 267 27820
imp 27821 89
imp 27822 89
all 27823
imp 27824 89
imp 27825 89
all 27826
imp 27827 89
imp 1133 6033
imp 27829 89
imp 27830 89
imp 267 27831
imp 27832 89
imp 27833 89
all 27834
imp 27835 89
imp 27836 89
all 27837
imp 27838 89
= 390 1
imp 27839 27840
imp 27730 27841
imp 27765 119
imp 8514 27843
all 27844
spec 1456 342 3646
spec 27845 249 27846
spec 27842 5 27847
mp 27828 27848 3646
mp 1199 27849 3646
subst 3573 249 5 27850 3700
* 70 342
= 27852 127
= 1112 1528
imp 27854 89
all 27855
imp 27856 89
+ 1533 352
= 17 27858
imp 27859 89
all 27860
imp 27861 89
imp 27862 89
imp 27857 27863
imp 27864 89
imp 27865 89
imp 1525 27866
imp 27867 89
imp 27868 89
imp 267 27869
imp 27870 89
imp 27871 89
all 27872
imp 27873 89
imp 27874 89
all 27875
imp 27876 89
= 5745 1493
imp 27878 89
all 27879
imp 27880 89
+ 1498 313
= 17 27882
imp 27883 89
all 27884
imp 27885 89
imp 27886 89
imp 27881 27887
imp 27888 89
imp 27889 89
imp 1490 27890
imp 27891 89
imp 27892 89
imp 267 27893
imp 27894 89
imp 27895 89
all 27896
imp 27897 89
imp 27898 89
all 27899
imp 27900 89
imp 8407 14176
imp 27901 27902
imp 8364 119
imp 1199 27904
all 27905
spec 1456 352 3646
spec 27906 142 27907
spec 27903 1 27908
mp 27877 27909 3646
imp 749 307
all 27911
all 27912
= 351 18130
imp 27914 89
all 27915
imp 27916 89
+ 18135 142
= 17 27918
imp 27919 89
all 27920
imp 27921 89
imp 27922 89
imp 27917 27923
imp 27924 89
imp 27925 89
imp 27913 27926
imp 27927 89
imp 27928 89
imp 267 27929
imp 27930 89
imp 27931 89
all 27932
imp 27933 89
imp 27934 89
all 27935
imp 27936 89
= 1124 18837
= 9626 7129
= 142 313
imp 27939 27940
spec 14285 352 14286
spec 27941 342 27942
= 11950 1
= 1 18873
refl 18837
law 27946
subst 27945 18837 268 3646 27947
subst 27944 268 18837 27948 3646
mp 27938 27943 27949
subst 27937 127 352 27950 3646
mp 6802 27910 27951
subst 9679 142 1 27952 9681
subst 27853 1 142 27953 3646
subst 27804 5 249 27851 27954
subst 27706 17 390 27802 27955
intro 27956
mp 1201 3646 3646
intro 27958
intro 27959
mp 1203 3646 27960
intro 27961
dne 27962
mp 1201 27957 27963
intro 27964
mp 418 3646 3646
intro 27966
intro 27967
mp 1203 3646 27968
intro 27969
dne 27970
mp 418 27965 27971
intro 27972
mp 1204 3646 3646
intro 27974
intro 27975
mp 1206 3646 27976
intro 27977
dne 27978
mp 1204 27973 27979
intro 27980
mp 1199 3646 3646
intro 27982
intro 27983
mp 1206 3646 27984
intro 27985
dne 27986
mp 1199 27981 27987
intro 27988
mp 1207 3646 3646
intro 27990
intro 27991
mp 1209 3646 27992
intro 27993
dne 27994
mp 1207 27989 27995
intro 27996
mp 1162 3646 3646
intro 27998
intro 27999
mp 1209 3646 28000
intro 28001
dne 28002
mp 1162 27997 28003
intro 28004
mp 1210 3646 3646
intro 28006
intro 28007
mp 1212 3646 28008
intro 28009
dne 28010
mp 1210 28005 28011
intro 28012
mp 1125 3646 3646
intro 28014
intro 28015
mp 1212 3646 28016
intro 28017
dne 28018
mp 1125 28013 28019
intro 28020
mp 1213 28021 3646
mp 27704 3646 28022
intro 28023
gen 28024
mp 1215 3646 28025
intro 28026
dne 28027
mp 27702 3646 28028
intro 28029
gen 28030
mp 1218 3646 28031
intro 28032
dne 28033
mp 27700 3646 28034
intro 28035
gen 28036
mp 1221 3646 28037
intro 28038
dne 28039
mp 27699 3646 28040
intro 28041
gen 28042
mp 1224 27698 28043
intro 28044
dne 28045
intro 28046
intro 28047
intro 28048
intro 28049
intro 28050
gen 28051
gen 28052
gen 28053
gen 28054
gen 28055
gen 28056
gen 28057
mp 1469 27688 28058
intro 28059
imp 24526 19060
imp 28061 89
imp 28062 89
imp 267 28063
imp 28064 89
imp 28065 89
all 28066
imp 28067 89
imp 28068 89
all 28069
imp 28070 89
imp 24537 119
imp 28071 28072
all 28073
all 28074
imp 1456 28075
all 28076
imp 1356 119
imp 1297 28078
all 28079
all 28080
ind 1456
spec 1358 5 3646
mp 1297 28083 3646
subst 3090 51 1 24518 28084
intro 28085
intro 28086
gen 28087
gen 28088
mp 28081 28082 28089
= 17 542
imp 28091 89
imp 418 28092
imp 28093 89
imp 28094 89
all 28095
imp 17481 307
all 28097
all 28098
imp 28099 19164
imp 28100 89
imp 28101 89
imp 267 28102
imp 28103 89
imp 28104 89
all 28105
imp 28106 89
imp 28107 89
all 28108
imp 28109 89
= 5 804
imp 28111 89
imp 6818 28112
imp 28113 89
imp 28114 89
all 28115
imp 28116 89
imp 28110 28117
spec 1427 17 3646
spec 28118 5 28119
mp 28071 28120 3646
= 17 804
imp 28122 89
imp 6818 28123
imp 28124 89
imp 28125 89
all 28126
imp 28099 19225
imp 28128 89
imp 28129 89
imp 267 28130
imp 28131 89
imp 28132 89
all 28133
imp 28134 89
imp 28135 89
all 28136
imp 28137 89
imp 17525 307
all 28139
all 28140
imp 28141 19252
imp 28142 89
imp 28143 89
imp 267 28144
imp 28145 89
imp 28146 89
all 28147
imp 28148 89
imp 28149 89
all 28150
imp 28151 89
= 5 24683
imp 28153 89
imp 6763 28154
imp 28155 89
imp 28156 89
all 28157
imp 28158 89
imp 28152 28159
spec 1427 127 3646
spec 28160 5 28161
mp 28138 28162 3646
= 19381 1
mp 28122 3646 3646
intro 28165
intro 28166
mp 28124 3646 28167
intro 28168
dne 28169
subst 2864 17 804 28170 6524
= 19381 24683
imp 6763 3090
imp 341 28173
imp 7796 119
imp 1835 28175
all 28176
spec 28177 5 3646
spec 28174 1 28178
= 127 801
imp 28180 89
imp 380 28181
mp 380 3646 3646
intro 28183
intro 28184
mp 28182 3646 28185
intro 28186
dne 28187
mp 380 28179 28188
mp 6818 3646 3646
intro 28190
intro 28191
mp 28124 3646 28192
intro 28193
dne 28194
mp 6818 28189 28195
refl 801
law 28197
subst 28172 5 1 28196 28198
subst 28164 804 17 28171 28199
mp 28180 3646 3646
intro 28201
intro 28202
mp 28182 3646 28203
intro 28204
dne 28205
subst 15861 801 17 28200 28206
mp 19273 3646 28207
intro 28208
gen 28209
mp 28127 28163 28210
intro 28211
dne 28212
mp 37 3646 28213
intro 28214
gen 28215
mp 28096 28121 28216
intro 28217
dne 28218
intro 28219
intro 28220
gen 28221
gen 28222
intro 28223
gen 28224
mp 28077 28090 28225
mp 1457 28060 28226
intro 28227
imp 28096 89
= 127 804
imp 28230 89
imp 6818 28231
imp 28232 89
imp 28233 89
all 28234
imp 28235 89
= 142 24683
imp 28237 89
imp 6763 28238
imp 28239 89
imp 28240 89
all 28241
imp 28242 89
spec 28241 1 3646
= 390 299
imp 28245 89
all 28246
imp 28247 89
imp 28248 89
imp 297 28249
imp 28250 89
imp 19433 28251
imp 384 28252
all 28253
all 28254
imp 28255 19457
imp 28256 89
imp 28257 89
imp 19426 28258
imp 28259 89
imp 28260 89
all 28261
imp 28262 89
spec 6816 17 3646
= 290 19482
imp 28265 89
all 28266
imp 28267 89
+ 19487 288
= 249 28269
imp 28270 89
all 28271
imp 28272 89
imp 28273 89
imp 28268 28274
imp 28275 89
imp 977 28276
imp 1387 28277
all 28278
all 28279
imp 28280 19396
imp 28281 89
imp 28282 89
imp 19480 28283
imp 28284 89
spec 28261 5 3646
+ 18130 1
= 28287 19522
imp 28288 89
all 28289
imp 28290 89
+ 19527 3634
= 390 28292
imp 28293 89
all 28294
imp 28295 89
imp 28296 89
imp 28291 28297
imp 28298 89
imp 19519 28299
imp 5821 28300
= 290 19539
imp 28302 89
all 28303
imp 28304 89
+ 19544 288
= 352 28306
imp 28307 89
all 28308
imp 28309 89
imp 28310 89
imp 28305 28311
imp 28312 89
imp 764 28313
imp 17525 28314
all 28315
spec 28316 5 3646
spec 28301 1 28317
mp 18552 28318 19576
mp 977 28319 3646
intro 28320
intro 28321
gen 28322
gen 28323
mp 28280 3646 28324
mp 19395 28325 3646
intro 28326
mp 28282 19506 28327
intro 28328
mp 28285 28286 28329
intro 28330
mp 28263 28264 28331
intro 28332
mp 6818 3646 28333
+ 1392 1
= 28335 19594
imp 28336 89
all 28337
imp 28338 89
+ 19599 1391
= 127 28340
imp 28341 89
all 28342
imp 28343 89
imp 28344 89
imp 28339 28345
imp 28346 89
spec 19648 804 19717
mp 19619 28348 3646
+ 393 1
= 28350 19621
imp 28351 89
all 28352
imp 28353 89
+ 19626 392
= 142 28355
imp 28356 89
all 28357
imp 28358 89
imp 28359 89
imp 28354 28360
imp 28361 89
imp 19742 28362
imp 19727 28363
imp 18552 28277
all 28365
spec 28366 142 3646
spec 28364 1 28367
mp 19723 28368 19761
mp 19395 28369 3646
mp 28347 28349 28370
mp 28230 28334 28371
intro 28372
mp 28233 28244 28373
intro 28374
mp 28243 3646 28375
intro 28376
gen 28377
mp 19397 19411 28378
intro 28379
dne 28380
intro 28381
mp 1373 3646 19778
intro 28383
dne 28384
mp 1371 28382 28385
intro 28386
mp 1009 3646 3646
intro 28388
intro 28389
mp 1373 3646 28390
intro 28391
dne 28392
mp 1009 28387 28393
intro 28394
mp 1374 3646 3646
intro 28396
intro 28397
mp 1376 3646 28398
intro 28399
dne 28400
mp 1374 28395 28401
intro 28402
mp 1376 3646 19802
intro 28404
dne 28405
mp 267 28403 28406
intro 28407
mp 1377 28408 3646
mp 28236 3646 28409
intro 28410
gen 28411
mp 1379 3646 28412
intro 28413
dne 28414
mp 28229 3646 28415
intro 28416
gen 28417
mp 1382 3646 28418
intro 28419
dne 28420
intro 28421
gen 28422
gen 28423
mp 1428 28228 28424
intro 28425
mp 1346 3646 19913
intro 28427
dne 28428
mp 1344 19910 28429
intro 28430
mp 458 3646 3646
intro 28432
intro 28433
mp 1346 3646 28434
intro 28435
dne 28436
mp 458 28431 28437
intro 28438
mp 1347 3646 3646
intro 28440
intro 28441
mp 1349 3646 28442
intro 28443
dne 28444
mp 1347 28439 28445
intro 28446
mp 1349 3646 19802
intro 28448
dne 28449
mp 267 28447 28450
intro 28451
mp 1350 28452 3646
mp 19828 3646 28453
intro 28454
gen 28455
mp 1352 3646 28456
intro 28457
dne 28458
mp 19827 3646 28459
intro 28460
gen 28461
mp 1355 3646 28462
intro 28463
dne 28464
intro 28465
gen 28466
mp 1359 28426 28467
intro 28468
imp 219 89
spec 795 1 3646
spec 794 5 28471
mp 28470 28472 3646
mp 201 3646 28473
intro 28474
dne 28475
intro 28476
gen 28477
gen 28478
mp 1332 28469 28479
intro 28480
imp 455 1246
= 1248 249
imp 341 1306
imp 28484 89
imp 28485 89
imp 28483 28486
imp 28487 89
imp 28488 89
all 28489
imp 28490 89
imp 28491 89
all 28492
imp 28493 89
imp 28494 89
all 28495
imp 28496 89
imp 28497 89
all 28498
imp 28499 89
imp 6621 28500
imp 28501 89
imp 28482 28502
imp 28503 89
* 55 51
= 28505 1
= 15757 5
+ 0 17
= 28508 17
= 28505 5
imp 22350 1246
= 1248 390
imp 1085 1306
imp 28513 89
imp 28514 89
imp 28512 28515
imp 28516 89
imp 28517 89
all 28518
imp 28519 89
imp 28520 89
all 28521
imp 28522 89
imp 28523 89
all 28524
imp 28525 89
imp 28526 89
all 28527
imp 28528 89
imp 13295 28529
imp 28530 89
imp 28511 28531
imp 28532 89
imp 28510 28533
imp 1417 28534
imp 470 28535
imp 1452 28536
imp 28509 28537
= 1248 127
= 351 0
imp 28540 89
all 28541
imp 28542 89
imp 28543 1246
= 2 142
imp 28545 89
all 28546
imp 28547 89
= 1248 352
imp 1811 1306
imp 28550 89
imp 28551 89
imp 28549 28552
imp 28553 89
imp 28554 89
all 28555
imp 28556 89
imp 28557 89
all 28558
imp 28559 89
imp 28560 89
all 28561
imp 28562 89
imp 28563 89
all 28564
imp 28565 89
imp 28548 28566
imp 28567 89
imp 28544 28568
imp 28569 89
imp 1299 28570
imp 418 28571
imp 1297 28572
imp 24039 28573
imp 28539 28574
all 28575
= 15751 142
= 312 0
imp 28578 89
all 28579
imp 28580 89
imp 28581 1246
= 1248 313
imp 1518 1306
imp 28584 89
imp 28585 89
imp 28583 28586
imp 28587 89
imp 28588 89
all 28589
imp 28590 89
imp 28591 89
all 28592
imp 28593 89
imp 28594 89
all 28595
imp 28596 89
imp 28597 89
all 28598
imp 28599 89
imp 3683 28600
imp 28601 89
imp 28582 28602
imp 28603 89
imp 1299 28604
imp 6818 28605
imp 1297 28606
imp 1273 28607
imp 28577 28608
all 28609
all 28610
= 5431 0
imp 28612 89
all 28613
imp 28614 89
imp 28615 1246
= 2 390
imp 28617 89
all 28618
imp 28619 89
= 1248 342
imp 5462 1306
imp 28622 89
imp 28623 89
imp 28621 28624
imp 28625 89
imp 28626 89
all 28627
imp 28628 89
imp 28629 89
all 28630
imp 28631 89
imp 28632 89
all 28633
imp 28634 89
imp 28635 89
all 28636
imp 28637 89
imp 28620 28638
imp 28639 89
imp 28616 28640
imp 28641 89
imp 1299 28642
imp 418 28643
imp 1297 28644
imp 341 28645
imp 28483 28646
all 28647
all 28648
all 28649
= 1112 0
imp 28651 89
all 28652
imp 28653 89
imp 28654 1117
= 1248 268
imp 1297 1205
imp 28657 89
imp 28658 89
imp 1162 28659
imp 28660 89
imp 28661 89
imp 28656 28662
imp 28663 89
imp 28664 89
all 28665
imp 28666 89
imp 28667 89
all 28668
imp 28669 89
imp 28670 89
all 28671
imp 28672 89
imp 28673 89
all 28674
imp 28675 89
imp 11848 28676
imp 28677 89
imp 28655 28678
imp 28679 89
imp 1111 28680
imp 418 28681
imp 1297 28682
imp 1085 28683
imp 28512 28684
all 28685
all 28686
all 28687
all 28688
spec 24232 0 24233
spec 28689 51 28690
spec 28650 5 28691
spec 28611 1 28692
spec 28576 51 28693
spec 28538 1 28694
spec 3 5 3646
mp 28507 28695 28696
mp 1002 28697 3646
mp 470 28698 3646
mp 1002 28699 3646
* 253 51
= 28701 1
= 28701 52
refl 28505
law 28704
subst 28703 55 1 20406 28705
subst 28702 52 1 24247 28706
mp 28506 28700 28707
mp 28504 3646 28708
intro 28709
gen 28710
mp 1045 23978 28711
intro 28712
dne 28713
gen 28714
mp 1328 28481 28715
intro 28716
spec 196 390 3646
= 5745 5
imp 28719 89
all 28720
imp 28721 89
imp 16649 28722
imp 9702 28723
= 7515 17
imp 28725 89
all 28726
imp 28727 89
= 7515 5
imp 28729 89
all 28730
imp 28731 89
imp 123 28732
imp 28728 28733
all 28734
spec 140 391 3646
spec 28735 249 28736
spec 28724 390 28737
mp 1116 28738 3646
mp 1123 28739 27697
mp 24156 28718 28740
intro 28741
dne 28742
intro 28743
mp 1118 3646 28744
imp 7796 5489
imp 28746 89
imp 28747 89
imp 5486 28748
imp 28749 89
imp 28750 89
imp 5462 28751
imp 28752 89
imp 28753 89
imp 9798 28754
imp 28755 89
imp 28756 89
all 28757
imp 28758 89
imp 28759 89
all 28760
imp 28761 89
imp 28762 89
all 28763
imp 28764 89
spec 1223 127 3646
imp 9791 89
imp 6763 28767
imp 28768 89
imp 28769 89
imp 1553 28770
imp 28771 89
imp 28772 89
imp 9790 28773
imp 28774 89
imp 28775 89
imp 9766 28776
imp 28777 89
imp 28778 89
all 28779
imp 28780 89
imp 28781 89
all 28782
imp 28783 89
spec 28763 17 3646
imp 9759 89
imp 6818 28786
imp 28787 89
imp 28788 89
imp 1085 28789
imp 28790 89
imp 28791 89
imp 9757 28792
imp 28793 89
imp 28794 89
imp 9733 28795
imp 28796 89
imp 28797 89
all 28798
imp 28799 89
spec 28782 5 3646
spec 28798 1 3646
mp 1049 3646 3646
mp 1085 3646 3646
mp 1109 3646 3646
mp 1111 27966 3646
intro 28806
mp 1632 28805 28807
intro 28808
mp 1749 28804 28809
intro 28810
mp 1752 28803 28811
intro 28812
mp 1755 28802 28813
intro 28814
mp 28800 28801 28815
intro 28816
mp 28784 28785 28817
intro 28818
mp 28765 28766 28819
intro 28820
intro 28821
mp 1226 28745 28822
intro 28823
intro 28824
intro 28825
intro 28826
intro 28827
intro 28828
gen 28829
gen 28830
gen 28831
gen 28832
gen 28833
gen 28834
gen 28835
mp 1241 28717 28836
intro 28837
imp 1383 89
all 28839
imp 28840 89
imp 1046 28841
all 28842
imp 1356 89
all 28844
imp 28845 89
ind 1046
spec 28844 51 3646
mp 470 28848 3646
intro 28849
mp 28846 28847 28850
imp 24537 89
all 28852
imp 28853 89
spec 28852 58 3646
s 5362
+ 28856 1
= 28857 18557
imp 28858 89
all 28859
imp 28860 89
+ 18562 5362
= 17 28862
imp 28863 89
all 28864
imp 28865 89
imp 28866 89
imp 28861 28867
imp 28868 89
imp 28869 89
imp 24526 28870
imp 28871 89
imp 28872 89
imp 267 28873
imp 28874 89
imp 28875 89
all 28876
imp 28877 89
imp 28878 89
all 28879
imp 28880 89
imp 1417 28881
spec 1042 5 3646
spec 28882 1 28883
mp 1002 28884 3646
mp 1040 28855 28885
intro 28886
mp 28854 3646 28887
intro 28888
gen 28889
mp 1045 3646 28890
intro 28891
dne 28892
intro 28893
gen 28894
mp 28843 28851 28895
mp 1047 28838 28896
intro 28897
* 311 142
s 28899
+ 28900 1
= 28901 18557
imp 28902 89
all 28903
imp 28904 89
+ 18562 28899
= 17 28906
imp 28907 89
all 28908
imp 28909 89
imp 28910 89
imp 28905 28911
imp 28912 89
imp 28913 89
imp 24526 28914
imp 28915 89
imp 28916 89
imp 267 28917
imp 28918 89
imp 28919 89
all 28920
imp 28921 89
imp 28922 89
all 28923
imp 28924 89
* 391 249
s 28926
+ 28927 1
= 28928 17488
imp 28929 89
all 28930
imp 28931 89
+ 17493 28926
= 17 28933
imp 28934 89
all 28935
imp 28936 89
imp 28937 89
imp 28932 28938
imp 28939 89
imp 28940 89
imp 28099 28941
imp 28942 89
imp 28943 89
imp 267 28944
imp 28945 89
imp 28946 89
all 28947
imp 28948 89
imp 28949 89
all 28950
imp 28951 89
imp 28940 21079
imp 28953 89
imp 28954 89
all 28955
imp 28956 89
imp 28957 89
all 28958
* 388 17
spec 21099 28960 21124
* 353 390
s 28962
+ 28963 1
= 28964 17533
imp 28965 89
all 28966
imp 28967 89
+ 17538 28962
= 17 28969
imp 28970 89
all 28971
imp 28972 89
imp 28973 89
imp 28968 28974
imp 28975 89
imp 28976 89
imp 28141 28977
imp 28978 89
imp 28979 89
imp 267 28980
imp 28981 89
imp 28982 89
all 28983
imp 28984 89
imp 28985 89
all 28986
imp 28987 89
* 314 352
s 28989
+ 28990 1
= 28991 17588
imp 28992 89
all 28993
imp 28994 89
+ 17593 28989
= 17 28996
imp 28997 89
all 28998
imp 28999 89
imp 29000 89
imp 28995 29001
imp 29002 89
imp 29003 89
imp 23101 29004
imp 29005 89
imp 29006 89
imp 267 29007
imp 29008 89
imp 29009 89
all 29010
imp 29011 89
imp 29012 89
all 29013
imp 29014 89
= 249 299
imp 29016 89
all 29017
imp 29018 89
imp 29019 89
imp 297 29020
imp 29021 89
imp 19404 29022
imp 17525 29023
all 29024
all 29025
= 127 28969
imp 29027 89
all 29028
imp 29029 89
imp 29030 89
imp 28968 29031
imp 29032 89
imp 29033 89
imp 29026 29034
imp 29035 89
imp 29036 89
imp 21187 29037
imp 29038 89
imp 29039 89
all 29040
imp 29041 89
spec 29013 5 3646
spec 29040 1 3646
= 290 21263
imp 29045 89
all 29046
imp 29047 89
+ 21268 288
= 390 29049
imp 29050 89
all 29051
imp 29052 89
imp 29053 89
imp 29048 29054
imp 29055 89
spec 21318 58 21322
mp 21281 29057 21331
= 28287 21288
imp 29059 89
all 29060
imp 29061 89
+ 21293 3634
= 352 29063
imp 29064 89
all 29065
imp 29066 89
imp 29067 89
imp 29062 29068
imp 29069 89
imp 21347 29070
imp 13990 29071
= 290 21363
imp 29073 89
all 29074
imp 29075 89
+ 21368 288
= 313 29077
imp 29078 89
all 29079
imp 29080 89
imp 29081 89
imp 29076 29082
imp 29083 89
imp 930 29084
imp 272 29085
all 29086
spec 29087 5 3646
spec 29072 1 29088
mp 384 29089 3646
mp 21074 29090 21541
mp 29056 29058 29091
intro 29092
mp 384 29093 21556
mp 306 3646 29094
intro 29095
* 6 17
s 29097
+ 29098 1
= 29099 21565
imp 29100 89
all 29101
imp 29102 89
+ 21570 29097
= 249 29104
imp 29105 89
all 29106
imp 29107 89
imp 29108 89
imp 29103 29109
imp 29110 89
+ 1060 1
= 29112 21581
imp 29113 89
all 29114
imp 29115 89
+ 21586 1059
= 249 29117
imp 29118 89
all 29119
imp 29120 89
imp 29121 89
imp 29116 29122
imp 29123 89
subst 29124 390 1 21777 3646
subst 29111 352 5 21579 29125
mp 306 3646 29126
intro 29127
mp 21261 29096 29128
intro 29129
dne 29130
intro 29131
intro 29132
gen 29133
gen 29134
mp 28099 3646 29135
mp 28940 29136 3646
intro 29137
mp 28943 21259 29138
intro 29139
mp 28946 29044 29140
intro 29141
mp 29042 29043 29142
intro 29143
intro 29144
mp 28953 3646 21801
intro 29146
dne 29147
mp 21078 29145 29148
intro 29149
mp 28940 3646 3646
intro 29151
intro 29152
mp 28953 3646 29153
intro 29154
dne 29155
mp 28940 29150 29156
intro 29157
mp 28954 29158 3646
mp 29015 3646 29159
intro 29160
gen 29161
mp 28956 3646 29162
intro 29163
dne 29164
mp 28988 3646 29165
intro 29166
gen 29167
mp 28959 28961 29168
intro 29169
dne 29170
intro 29171
mp 992 3646 21831
intro 29173
dne 29174
mp 911 29172 29175
intro 29176
mp 990 3646 3646
intro 29178
intro 29179
mp 992 3646 29180
intro 29181
dne 29182
mp 990 29177 29183
intro 29184
mp 993 3646 3646
intro 29186
intro 29187
mp 995 3646 29188
intro 29189
dne 29190
mp 993 29185 29191
intro 29192
mp 995 3646 19802
intro 29194
dne 29195
mp 267 29193 29196
intro 29197
mp 996 29198 3646
mp 28952 3646 29199
intro 29200
gen 29201
mp 998 3646 29202
intro 29203
dne 29204
mp 28925 3646 29205
intro 29206
gen 29207
mp 1001 3646 29208
intro 29209
dne 29210
intro 29211
gen 29212
gen 29213
mp 1043 28898 29214
intro 29215
* 388 352
s 29217
= 7 29218
imp 29219 89
all 29220
imp 29221 89
* 1 29218
+ 29223 5
= 313 29224
imp 29225 89
all 29226
imp 29227 89
imp 29228 89
imp 29222 29229
imp 29230 89
imp 29231 89
all 29232
imp 962 89
all 29234
imp 29235 89
= 268 280
imp 29237 89
all 29238
imp 29239 89
imp 29240 89
imp 278 29241
imp 29242 89
imp 29243 89
all 29244
imp 29245 89
all 29246
spec 574 390 3646
spec 29247 249 29248
spec 29236 5 29249
= 184 29218
imp 29251 89
all 29252
imp 29253 89
+ 29223 17
= 313 29255
imp 29256 89
all 29257
imp 29258 89
imp 29259 89
imp 29254 29260
imp 29261 89
* 350 313
s 29263
= 7 29264
imp 29265 89
all 29266
imp 29267 89
* 1 29264
+ 29269 5
= 342 29270
imp 29271 89
all 29272
imp 29273 89
imp 29274 89
imp 29268 29275
imp 29276 89
* 350 390
s 29278
= 184 29279
imp 29280 89
all 29281
imp 29282 89
* 1 29279
+ 29284 17
= 352 29285
imp 29286 89
all 29287
imp 29288 89
imp 29289 89
imp 29283 29290
imp 29291 89
= 7 29279
imp 29293 89
all 29294
imp 29295 89
+ 29284 5
= 352 29297
imp 29298 89
all 29299
imp 29300 89
imp 29301 89
imp 29296 29302
imp 29303 89
imp 29304 119
imp 29292 29305
* 311 352
s 29307
= 184 29308
imp 29309 89
all 29310
imp 29311 89
* 1 29308
+ 29313 17
= 313 29314
imp 29315 89
all 29316
imp 29317 89
imp 29318 89
imp 29312 29319
imp 29320 89
= 7 29308
imp 29322 89
all 29323
imp 29324 89
+ 29313 5
= 313 29326
imp 29327 89
all 29328
imp 29329 89
imp 29330 89
imp 29325 29331
imp 29332 89
imp 29333 119
imp 29321 29334
all 29335
* 388 313
s 29337
= 184 29338
imp 29339 89
all 29340
imp 29341 89
* 1 29338
+ 29343 17
= 342 29344
imp 29345 89
all 29346
imp 29347 89
imp 29348 89
imp 29342 29349
imp 29350 89
= 7 29338
imp 29352 89
all 29353
imp 29354 89
+ 29343 5
= 342 29356
imp 29357 89
all 29358
imp 29359 89
imp 29360 89
imp 29355 29361
imp 29362 89
imp 29363 119
imp 29351 29364
all 29365
all 29366
= 268 700
imp 29368 89
all 29369
imp 29370 89
imp 29371 89
imp 698 29372
imp 29373 89
= 268 850
imp 29375 89
all 29376
imp 29377 89
imp 29378 89
imp 849 29379
imp 29380 89
imp 29381 119
imp 29374 29382
all 29383
all 29384
all 29385
spec 863 249 3646
spec 29386 142 29387
spec 29367 17 29388
spec 29336 1 29389
spec 29306 5 29390
imp 29277 29304
imp 1592 29392
imp 915 21409
all 29394
spec 29395 17 3646
spec 29393 1 29396
mp 1926 29397 3646
mp 29231 29398 3646
mp 19519 29391 29399
mp 19690 29400 3646
subst 29277 1 5 29401 3646
mp 29262 3646 29402
intro 29403
gen 29404
mp 29233 29250 29405
intro 29406
dne 29407
intro 29408
intro 29409
intro 29410
gen 29411
gen 29412
gen 29413
gen 29414
gen 29415
gen 29416
gen 29417
mp 987 29216 29418
intro 29419
imp 602 523
imp 484 29421
all 29422
+ 249 17
+ 29424 1
= 29425 5
imp 29426 89
all 29427
imp 29428 89
imp 29429 89
imp 29423 29430
imp 29431 89
imp 29432 89
imp 484 29433
imp 29434 89
imp 29435 89
all 29436
+ 1786 1
= 29438 5
imp 29439 89
all 29440
imp 29441 89
imp 29442 89
imp 526 29443
imp 29444 89
imp 29445 89
imp 484 29446
imp 29447 89
imp 29448 89
all 29449
imp 29450 89
spec 536 128 3646
spec 29451 5 29452
imp 962 287
imp 1387 29454
all 29455
all 29456
imp 29457 89
imp 1440 29458
imp 29459 89
imp 29460 89
all 29461
imp 29462 89
imp 29463 89
all 29464
imp 29465 89
imp 930 883
imp 915 29467
all 29468
all 29469
imp 29470 89
all 29471
imp 6733 523
imp 484 29473
all 29474
imp 962 883
imp 1387 29476
all 29477
all 29478
imp 29479 89
all 29480
imp 29481 89
imp 3669 29482
imp 29475 29483
imp 484 29484
imp 21408 883
imp 749 29486
all 29487
all 29488
imp 29489 89
all 29490
imp 29491 89
imp 16649 29492
imp 526 29493
imp 484 29494
all 29495
= 1050 757
imp 29497 89
all 29498
imp 29499 89
imp 29500 89
imp 755 29501
imp 29502 89
imp 29503 883
imp 749 29504
all 29505
all 29506
imp 29507 89
all 29508
imp 29509 89
imp 19565 29510
imp 526 29511
imp 484 29512
all 29513
all 29514
spec 896 142 3646
spec 29515 127 29516
spec 29496 17 29517
spec 29485 1 29518
mp 484 29519 3646
mp 29423 29520 3646
= 2613 29424
imp 29522 89
all 29523
imp 29524 89
= 1119 1786
imp 29526 89
all 29527
imp 29528 89
imp 29442 3669
imp 29529 29530
imp 123 16649
imp 16613 29532
all 29533
spec 140 142 3646
spec 29534 7293 29535
spec 29531 1 29536
= 7293 7293
spec 29523 5 3646
refl 7293
law 29540
mp 29538 29539 29541
intro 29542
mp 29525 29537 29543
mp 29429 29544 3646
mp 6513 29521 29545
imp 21408 287
imp 384 29547
all 29548
all 29549
imp 29550 89
imp 24027 29551
imp 29552 89
imp 29553 89
all 29554
imp 29555 89
imp 29556 89
all 29557
imp 29558 89
= 351 28856
imp 29560 89
all 29561
imp 29562 89
* 1 28856
+ 29564 142
= 5 29565
imp 29566 89
all 29567
imp 29568 89
imp 29569 89
imp 29563 29570
imp 29571 89
= 142 21067
imp 29573 89
all 29574
imp 29575 89
imp 29576 89
imp 21065 29577
imp 29578 89
= 127 21067
imp 29580 89
all 29581
imp 29582 89
imp 29583 89
imp 21065 29584
imp 29585 89
imp 29579 29586
imp 1387 29587
all 29588
all 29589
imp 29590 89
imp 29572 29591
imp 29592 89
imp 29593 89
all 29594
imp 6733 654
imp 484 29596
all 29597
imp 14175 735
imp 484 29599
all 29600
s 6769
= 184 29602
imp 29603 89
all 29604
imp 29605 89
* 1 29602
+ 29607 17
= 5 29608
imp 29609 89
all 29610
imp 29611 89
imp 29612 89
imp 29606 29613
imp 29614 89
= 249 757
imp 29616 89
all 29617
imp 29618 89
imp 29619 89
imp 755 29620
imp 29621 89
imp 29622 771
imp 384 29623
all 29624
all 29625
imp 29626 89
imp 29615 29627
imp 29628 89
imp 29629 89
all 29630
imp 29631 89
imp 519 29632
imp 29601 29633
imp 731 29634
imp 519 606
imp 484 29636
all 29637
= 5 19683
imp 29639 89
all 29640
imp 29641 89
imp 29642 89
imp 19682 29643
imp 29644 89
= 390 923
imp 29646 89
all 29647
imp 29648 89
imp 29649 89
imp 921 29650
imp 29651 89
= 127 923
imp 29653 89
all 29654
imp 29655 89
imp 29656 89
imp 921 29657
imp 29658 89
imp 29652 29659
imp 749 29660
all 29661
all 29662
imp 29663 89
imp 29645 29664
imp 29665 89
imp 29666 89
all 29667
imp 29668 89
imp 602 29669
imp 29638 29670
imp 598 29671
all 29672
spec 787 1 3646
spec 786 5 29674
spec 29673 127 29675
spec 29635 17 29676
mp 480 29677 3646
mp 29598 29678 3646
= 29438 17
imp 29680 89
all 29681
imp 29682 89
= 128 1786
imp 29684 89
all 29685
imp 29686 89
= 143 8233
imp 29688 89
all 29689
imp 29690 89
+ 8233 1
= 29692 5
imp 29693 89
all 29694
imp 29695 89
imp 29696 868
imp 29691 29697
imp 123 6513
imp 15775 29699
all 29700
spec 140 17 3646
spec 29701 29424 29702
spec 29698 5 29703
+ 17 249
= 29705 29424
spec 29685 249 3646
spec 9591 249 9592
mp 29706 29707 29708
intro 29709
mp 29687 29704 29710
mp 29683 29711 3646
mp 132 29679 29712
= 5431 355
imp 29714 89
all 29715
imp 29716 89
+ 360 390
= 17 29718
imp 29719 89
all 29720
imp 29721 89
imp 29722 89
imp 29717 29723
imp 29724 89
imp 21431 287
imp 346 29726
all 29727
all 29728
imp 29729 89
imp 29725 29730
imp 29731 89
imp 29732 89
all 29733
imp 29734 89
imp 29735 89
all 29736
imp 29737 89
spec 29736 1 3646
imp 962 29586
imp 1387 29740
all 29741
all 29742
imp 29743 89
imp 29572 29744
imp 29745 89
spec 29554 17 3646
mp 29572 3646 3646
= 249 21340
imp 29749 89
all 29750
imp 29751 89
imp 29752 89
imp 21338 29753
imp 29754 89
= 142 21340
imp 29756 89
all 29757
imp 29758 89
imp 29759 89
imp 21338 29760
imp 29761 89
imp 29755 29762
imp 13965 29763
= 249 923
imp 29765 89
all 29766
imp 29767 89
imp 29768 89
imp 921 29769
imp 29770 89
imp 29652 29771
imp 346 29772
all 29773
spec 29774 5 3646
spec 29764 1 29775
mp 1387 29776 3646
* 388 342
s 29778
= 7 29779
imp 29780 89
all 29781
imp 29782 89
* 1 29779
+ 29784 5
= 268 29785
imp 29786 89
all 29787
imp 29788 89
imp 29789 89
imp 29783 29790
imp 29791 89
imp 29792 29755
imp 13965 29793
imp 21431 29652
imp 346 29795
all 29796
spec 29797 5 3646
spec 29794 1 29798
mp 1387 29799 3646
mp 962 29800 3646
mp 29579 29777 29801
intro 29802
intro 29803
gen 29804
gen 29805
mp 29743 29748 29806
intro 29807
mp 29746 29747 29808
intro 29809
mp 29556 29739 29810
intro 29811
intro 29812
mp 29590 3646 3646
intro 29814
intro 29815
mp 29592 3646 29816
intro 29817
dne 29818
mp 29590 29813 29819
intro 29820
intro 29748
intro 29822
mp 29592 3646 29823
intro 29824
dne 29825
mp 29572 29821 29826
intro 29827
mp 29593 29828 3646
mp 29738 3646 29829
intro 29830
gen 29831
mp 29595 29713 29832
intro 29833
dne 29834
mp 29559 3646 29835
intro 29836
gen 29837
mp 29472 29546 29838
intro 29839
dne 29840
intro 29841
mp 29429 3646 3646
intro 29843
intro 29844
mp 29431 3646 29845
intro 29846
dne 29847
mp 29429 29842 29848
intro 29849
mp 29423 3646 3646
intro 29851
intro 29852
mp 29431 3646 29853
intro 29854
dne 29855
mp 29423 29850 29856
intro 29857
mp 29432 3646 3646
intro 29859
intro 29860
mp 29434 3646 29861
intro 29862
dne 29863
mp 29432 29858 29864
intro 29865
mp 484 3646 3646
intro 29867
intro 29868
mp 29434 3646 29869
intro 29870
dne 29871
mp 484 29866 29872
intro 29873
mp 29435 29874 3646
mp 29466 3646 29875
intro 29876
gen 29877
mp 29437 29453 29878
intro 29879
dne 29880
gen 29881
gen 29882
gen 29883
gen 29884
mp 947 29420 29885
intro 29886
imp 930 29586
imp 3132 29888
all 29889
all 29890
imp 29891 89
all 29892
imp 29893 89
imp 519 29894
all 29895
spec 29895 5 3646
mp 13155 29897 13177
intro 29898
= 184 350
imp 29900 89
all 29901
imp 29902 89
imp 29903 29888
all 29904
all 29905
imp 29906 89
all 29907
imp 29908 89
imp 661 29909
imp 29895 29910
all 29911
imp 455 884
all 29913
all 29914
imp 29915 89
all 29916
imp 29917 89
imp 6621 29918
ind 29895
= 0 280
imp 29921 89
all 29922
imp 29923 89
imp 29924 89
imp 278 29925
imp 29926 89
imp 21074 29927
imp 455 29928
all 29929
all 29930
spec 29916 0 3646
mp 29931 29932 22363
intro 29933
intro 29934
mp 29919 29920 29935
mp 519 3646 3646
= 184 311
imp 29938 89
all 29939
imp 29940 89
imp 962 771
imp 29941 29942
all 29943
all 29944
imp 29945 89
all 29946
imp 29947 89
imp 21347 89
all 29949
imp 930 89
all 29951
imp 29952 89
= 342 280
imp 29954 89
all 29955
imp 29956 89
imp 29957 89
imp 278 29958
imp 29959 89
imp 29960 89
all 29961
imp 29962 89
all 29963
spec 574 249 3646
spec 29964 142 29965
spec 29953 5 29966
imp 21408 29659
imp 1006 29968
all 29969
all 29970
imp 29971 89
all 29972
imp 29973 89
* 350 249
s 29975
= 184 29976
imp 29977 89
all 29978
imp 29979 89
* 1 29976
+ 29981 17
= 5 29982
imp 29983 89
all 29984
imp 29985 89
imp 29986 89
imp 29980 29987
imp 29988 89
imp 29771 29659
imp 915 29990
all 29991
all 29992
imp 29993 89
imp 29989 29994
imp 29995 89
imp 29996 89
all 29997
imp 6733 3183
imp 484 29999
all 30000
* 311 390
s 30002
= 184 30003
imp 30004 89
all 30005
imp 30006 89
* 1 30003
+ 30008 17
= 5 30009
imp 30010 89
all 30011
imp 30012 89
imp 30013 89
imp 30007 30014
imp 30015 89
= 390 955
imp 30017 89
all 30018
imp 30019 89
imp 30020 89
imp 953 30021
imp 30022 89
= 127 955
imp 30024 89
all 30025
imp 30026 89
imp 30027 89
imp 953 30028
imp 30029 89
imp 30023 30030
imp 1387 30031
all 30032
all 30033
imp 30034 89
imp 30016 30035
imp 30036 89
imp 30037 89
all 30038
imp 30039 89
imp 6733 30040
imp 30001 30041
imp 3665 30042
imp 519 3572
imp 484 30044
all 30045
= 5 29255
imp 30047 89
all 30048
imp 30049 89
imp 30050 89
imp 29254 30051
imp 30052 89
= 352 21401
imp 30054 89
all 30055
imp 30056 89
imp 30057 89
imp 21399 30058
imp 30059 89
= 127 21401
imp 30061 89
all 30062
imp 30063 89
imp 30064 89
imp 21399 30065
imp 30066 89
imp 30060 30067
imp 749 30068
all 30069
all 30070
imp 30071 89
imp 30053 30072
imp 30073 89
imp 30074 89
all 30075
imp 30076 89
imp 14175 30077
imp 30046 30078
imp 3652 30079
all 30080
= 313 757
imp 30082 89
all 30083
imp 30084 89
imp 30085 89
imp 755 30086
imp 30087 89
imp 30088 771
imp 749 30089
all 30090
all 30091
imp 30092 89
imp 745 30093
imp 30094 89
imp 30095 89
all 30096
imp 30097 89
imp 519 30098
imp 738 30099
imp 731 30100
all 30101
all 30102
spec 787 5 3646
spec 30103 127 30104
spec 30081 17 30105
spec 30043 1 30106
mp 598 30107 3646
= 8 352
imp 30109 89
all 30110
imp 30111 89
imp 30112 3183
imp 484 30113
spec 30114 1 3646
mp 484 30115 3646
imp 6513 123
imp 13257 30117
spec 140 1 3646
spec 139 127 30119
spec 30118 249 30120
mp 602 30121 3646
mp 22817 30122 3646
mp 14175 30116 30123
intro 30124
intro 30125
gen 30126
mp 609 30108 30127
= 3301 142
imp 30129 89
all 30130
imp 30131 89
imp 19565 123
imp 21548 30133
spec 139 390 30119
spec 30134 127 30135
* 350 352
s 30137
= 7 30138
imp 30139 89
all 30140
imp 30141 89
* 1 30138
+ 30143 5
= 313 30144
imp 30145 89
all 30146
imp 30147 89
imp 30148 89
imp 30142 30149
imp 30150 89
= 8 313
imp 30152 89
all 30153
imp 30154 89
imp 30151 30155
= 8 342
imp 30157 89
all 30158
imp 30159 89
imp 962 30160
all 30161
= 8 268
imp 30163 89
all 30164
imp 30165 89
imp 29243 30166
all 30167
all 30168
spec 792 390 3646
spec 30169 249 30170
spec 30162 17 30171
spec 30156 1 30172
mp 21347 30173 3646
mp 30112 30136 30174
mp 30132 30175 3646
mp 602 30128 30176
imp 21431 30030
imp 18552 30178
all 30179
all 30180
imp 30181 89
all 30182
imp 30183 89
spec 30182 1 3646
= 5 249
imp 30186 89
= 389 352
imp 30188 89
all 30189
imp 30190 89
= 390 29356
imp 30192 89
all 30193
imp 30194 89
imp 30195 89
imp 29355 30196
imp 30197 89
= 142 29356
imp 30199 89
all 30200
imp 30201 89
imp 30202 89
imp 29355 30203
imp 30204 89
imp 30198 30205
imp 30191 30206
= 249 21401
imp 30208 89
all 30209
imp 30210 89
imp 30211 89
imp 21399 30212
imp 30213 89
imp 30060 30214
imp 384 30215
all 30216
spec 30217 5 3646
spec 30207 1 30218
mp 915 30219 3646
* 388 268
s 30221
= 7 30222
imp 30223 89
all 30224
imp 30225 89
* 1 30222
+ 30227 5
= 1050 30228
imp 30229 89
all 30230
imp 30231 89
imp 30232 89
imp 30226 30233
imp 30234 89
imp 30235 30198
imp 30191 30236
imp 21455 30060
imp 384 30238
all 30239
spec 30240 5 3646
spec 30237 1 30241
mp 915 30242 3646
mp 21408 30243 3646
mp 29771 30220 30244
intro 30245
spec 21550 249 21551
spec 20992 249 20993
mp 1006 30248 3646
mp 9470 30247 30249
mp 30187 30250 3646
mp 915 30246 30251
mp 29659 3646 30252
intro 30253
* 6 313
s 30255
= 184 30256
imp 30257 89
all 30258
imp 30259 89
* 1 30256
+ 30261 17
= 142 30262
imp 30263 89
all 30264
imp 30265 89
imp 30266 89
imp 30260 30267
imp 30268 89
subst 2245 5 249 3646 9502
* 391 342
s 30271
= 7 30272
imp 30273 89
all 30274
imp 30275 89
* 1 30272
+ 30277 5
= 268 30278
imp 30279 89
all 30280
imp 30281 89
imp 30282 89
imp 30276 30283
imp 30284 89
* 353 313
s 30286
= 7 30287
imp 30288 89
all 30289
imp 30290 89
* 1 30287
+ 30292 5
= 142 30293
imp 30294 89
all 30295
imp 30296 89
imp 30297 89
imp 30291 30298
imp 30299 89
= 351 30272
imp 30301 89
all 30302
imp 30303 89
+ 30277 142
= 268 30305
imp 30306 89
all 30307
imp 30308 89
imp 30309 89
imp 30304 30310
imp 30311 89
* 353 268
s 30313
= 312 30314
imp 30315 89
all 30316
imp 30317 89
* 1 30314
+ 30319 249
= 1050 30320
imp 30321 89
all 30322
imp 30323 89
imp 30324 89
imp 30318 30325
imp 30326 89
= 7 30314
imp 30328 89
all 30329
imp 30330 89
+ 30319 5
= 1050 30332
imp 30333 89
all 30334
imp 30335 89
imp 30336 89
imp 30331 30337
imp 30338 89
imp 30339 15861
imp 30327 30340
* 314 1050
s 30342
= 184 30343
imp 30344 89
all 30345
imp 30346 89
* 1 30343
+ 30348 17
= 1171 30349
imp 30350 89
all 30351
imp 30352 89
imp 30353 89
imp 30347 30354
imp 30355 89
= 7 30343
imp 30357 89
all 30358
imp 30359 89
+ 30348 5
= 1171 30361
imp 30362 89
all 30363
imp 30364 89
imp 30365 89
imp 30360 30366
imp 30367 89
imp 30368 119
imp 30356 30369
all 30370
* 388 1171
s 30372
= 184 30373
imp 30374 89
all 30375
imp 30376 89
* 1 30373
+ 30378 17
= 1134 30379
imp 30380 89
all 30381
imp 30382 89
imp 30383 89
imp 30377 30384
imp 30385 89
= 7 30373
imp 30387 89
all 30388
imp 30389 89
+ 30378 5
= 1134 30391
imp 30392 89
all 30393
imp 30394 89
imp 30395 89
imp 30390 30396
imp 30397 89
imp 30398 119
imp 30386 30399
all 30400
all 30401
= 1163 700
imp 30403 89
all 30404
imp 30405 89
imp 30406 89
imp 698 30407
imp 30408 89
= 1163 850
imp 30410 89
all 30411
imp 30412 89
imp 30413 89
imp 849 30414
imp 30415 89
imp 30416 119
imp 30409 30417
all 30418
all 30419
all 30420
spec 863 342 3646
spec 30421 313 30422
spec 30402 249 30423
spec 30371 127 30424
spec 30341 1 30425
mp 30312 30426 3646
mp 30285 30427 3646
subst 30300 127 1 30428 3646
intro 30429
* 6 268
s 30431
= 184 30432
imp 30433 89
all 30434
imp 30435 89
* 1 30432
+ 30437 17
= 1050 30438
imp 30439 89
all 30440
imp 30441 89
imp 30442 89
imp 30436 30443
imp 30444 89
subst 3573 249 5 30270 3700
subst 30445 5 249 30446 3646
mp 30285 30430 30447
subst 30269 249 5 30270 30448
mp 29659 3646 30449
intro 30450
mp 30187 30254 30451
intro 30452
dne 30453
intro 30454
intro 30455
gen 30456
gen 30457
mp 29971 30185 30458
intro 30459
intro 30460
mp 29993 3646 3646
intro 30462
intro 30463
mp 29995 3646 30464
intro 30465
dne 30466
mp 29993 30461 30467
intro 30468
mp 29989 3646 3646
intro 30470
intro 30471
mp 29995 3646 30472
intro 30473
dne 30474
mp 29989 30469 30475
intro 30476
mp 29996 30477 3646
mp 30184 3646 30478
intro 30479
gen 30480
mp 29998 30177 30481
intro 30482
dne 30483
mp 29974 3646 30484
intro 30485
gen 30486
mp 29950 29967 30487
intro 30488
dne 30489
mp 29948 3646 30490
intro 30491
gen 30492
mp 29893 29937 30493
intro 30494
dne 30495
intro 30496
= 25 183
imp 30498 89
all 30499
imp 30500 89
imp 201 123
imp 30501 30502
spec 139 208 30119
spec 30503 17 30504
spec 117 1 3646
mp 117 30505 30506
mp 661 30507 3646
mp 519 30497 30508
intro 30509
intro 30510
gen 30511
mp 29912 29936 30512
mp 29896 29899 30513
intro 30514
intro 30515
intro 30516
gen 30517
gen 30518
gen 30519
gen 30520
mp 897 29887 30521
intro 30522
+ 708 5
= 30524 249
imp 30525 89
all 30526
imp 30527 89
imp 30528 89
imp 849 30529
imp 30530 89
+ 708 17
= 30532 249
imp 30533 89
all 30534
imp 30535 89
imp 30536 89
imp 698 30537
imp 30538 89
= 389 29976
imp 30540 89
all 30541
imp 30542 89
* 29976 1
+ 30544 127
= 30545 390
imp 30546 89
all 30547
imp 30548 89
imp 30549 89
imp 30543 30550
imp 30551 89
= 7 29976
imp 30553 89
all 30554
imp 30555 89
+ 30544 5
= 30557 390
imp 30558 89
all 30559
imp 30560 89
imp 30561 89
imp 30556 30562
imp 30563 89
imp 30564 3090
imp 30552 30565
* 30003 1
+ 30567 17
= 30568 352
imp 30569 89
all 30570
imp 30571 89
imp 30572 89
imp 30007 30573
imp 30574 89
= 7 30003
imp 30576 89
all 30577
imp 30578 89
+ 30567 5
= 30580 352
imp 30581 89
all 30582
imp 30583 89
imp 30584 89
imp 30579 30585
imp 30586 89
imp 30587 119
imp 30575 30588
all 30589
= 820 313
imp 30591 89
all 30592
imp 30593 89
imp 30594 89
imp 819 30595
imp 30596 89
= 543 313
imp 30598 89
all 30599
imp 30600 89
imp 30601 89
imp 541 30602
imp 30603 89
imp 30604 119
imp 30597 30605
all 30606
all 30607
spec 839 142 3646
spec 30608 273 30609
spec 30590 5 30610
spec 30566 1 30611
+ 29981 5
= 390 30613
imp 30614 89
all 30615
imp 30616 89
imp 30617 89
imp 30556 30618
imp 30619 89
imp 30620 30564
* 751 1
+ 30622 5
= 30623 352
imp 30624 89
all 30625
imp 30626 89
imp 30627 89
imp 755 30628
imp 30629 89
imp 764 30630
all 30631
= 313 280
imp 30633 89
all 30634
imp 30635 89
imp 30636 89
imp 278 30637
imp 30638 89
= 557 313
imp 30640 89
all 30641
imp 30642 89
imp 30643 89
imp 278 30644
imp 30645 89
imp 30639 30646
all 30647
all 30648
spec 844 142 3646
spec 30649 127 30650
spec 30632 17 30651
spec 30621 5 30652
mp 707 30653 3646
mp 30539 30612 30654
spec 30621 1 30652
mp 857 30656 3646
mp 30531 30655 30657
intro 30658
intro 30659
gen 30660
gen 30661
gen 30662
gen 30663
gen 30664
mp 864 30523 30665
intro 30666
mp 278 3646 3646
intro 30668
intro 30669
mp 286 3646 30670
intro 30671
dne 30672
mp 278 3646 30673
mp 284 3646 3646
intro 30675
intro 30676
mp 286 3646 30677
intro 30678
dne 30679
spec 30534 1 3646
* 666 5
+ 30682 17
= 30683 1
subst 9679 142 280 3646 9681
= 30683 42
= 708 699
spec 66 274 3646
spec 30687 1 30688
refl 557
law 30690
subst 30686 556 279 30689 30691
subst 30684 280 142 30685 30692
mp 558 30681 30693
intro 30694
mp 30536 3646 30695
intro 30696
gen 30697
mp 283 30680 30698
intro 30699
dne 30700
mp 561 30674 30701
intro 30702
intro 30703
gen 30704
gen 30705
gen 30706
gen 30707
mp 845 30667 30708
intro 30709
imp 806 89
all 30711
+ 801 17
= 802 30713
= 9626 9590
imp 30715 24263
spec 14285 17 14286
spec 30716 801 30717
+ 19381 142
= 30719 1
+ 24683 127
+ 19381 127
= 30721 30722
imp 519 3090
imp 136 30724
spec 229 5 3646
spec 30725 1 30726
= 389 311
imp 30728 89
all 30729
imp 30730 89
+ 1391 127
= 30732 390
+ 24683 142
= 30734 390
imp 30735 219
imp 30733 30736
imp 22875 30737
+ 392 142
= 30739 352
+ 25688 249
= 30741 352
imp 30742 219
imp 30740 30743
imp 22978 30744
all 30745
= 5431 314
imp 30747 89
all 30748
imp 30749 89
+ 354 249
= 30751 313
+ 25532 17
= 30753 313
imp 30754 219
imp 30752 30755
imp 30750 30756
all 30757
all 30758
+ 315 127
= 30760 342
* 314 1
+ 30762 17
= 30763 342
imp 30764 219
imp 30761 30765
imp 23556 30766
all 30767
all 30768
all 30769
all 14216
spec 814 249 3646
spec 30771 142 30772
spec 30770 17 30773
spec 30759 127 30774
spec 30746 1 30775
spec 30738 5 30776
mp 30731 30777 3646
mp 806 30778 3646
mp 803 30779 3646
mp 123 30727 30780
= 30719 390
= 30721 390
imp 30783 519
imp 30782 30784
imp 5527 30785
+ 392 249
= 30787 352
+ 25688 142
= 30789 352
imp 30790 219
imp 30788 30791
imp 5653 30792
all 30793
+ 354 390
= 30795 313
imp 30796 30755
imp 23454 30797
all 30798
all 30799
spec 30770 127 30773
spec 30800 17 30801
spec 30794 5 30802
spec 30786 1 30803
mp 800 30804 3646
mp 803 30805 3646
mp 806 30806 3646
mp 219 30781 30807
subst 2245 5 1 30808 9502
subst 5976 1 5 30809 6536
refl 30713
law 30811
subst 30723 5 1 30810 30812
= 1 30732
refl 805
law 30815
subst 30814 805 249 3646 30816
subst 27840 805 30713 30813 30817
subst 30720 249 30713 30818 3646
mp 30714 30718 30819
mp 19273 3646 30820
intro 30821
gen 30822
mp 30712 3646 30823
intro 30824
dne 30825
mp 37 3646 30826
intro 30827
gen 30828
mp 823 3646 30829
intro 30830
dne 30831
intro 30832
mp 831 3646 3646
intro 30834
intro 30835
mp 833 3646 30836
intro 30837
dne 30838
mp 831 30833 30839
intro 30840
mp 541 3646 3646
intro 30842
intro 30843
mp 833 3646 30844
intro 30845
dne 30846
mp 541 30841 30847
intro 30848
mp 834 30849 3646
intro 30850
mp 824 3646 3646
intro 30852
intro 30853
mp 826 3646 30854
intro 30855
dne 30856
mp 824 30851 30857
intro 30858
intro 16273
intro 30860
mp 826 3646 30861
intro 30862
dne 30863
mp 819 30859 30864
intro 30865
mp 827 30866 3646
intro 30867
intro 30868
gen 30869
gen 30870
gen 30871
gen 30872
mp 840 30710 30873
intro 30874
s 30719
+ 30876 1
= 30877 30719
imp 30878 89
all 30879
imp 30880 89
spec 196 802 3646
+ 30732 1
= 30883 30719
imp 30884 89
all 30885
imp 30886 89
= 30877 30732
imp 30888 89
all 30889
imp 30890 89
+ 19728 249
s 30892
+ 30893 1
+ 22140 142
= 30894 30895
imp 30896 89
all 30897
imp 30898 89
+ 30895 1
= 30900 5
imp 30901 89
all 30902
imp 30903 89
= 30894 5
imp 30905 89
all 30906
imp 30907 89
imp 30904 30908
imp 30899 30909
* 353 142
+ 30911 390
s 30912
+ 30913 1
= 30914 17
imp 30915 89
all 30916
imp 30917 89
= 30914 5
imp 30919 89
all 30920
imp 30921 89
imp 123 30922
imp 30918 30923
all 30924
s 802
spec 140 30926 3646
spec 30925 805 30927
spec 30910 802 30928
+ 19381 311
+ 30930 1
= 30931 30732
imp 30932 89
all 30933
imp 30934 89
= 30877 30930
imp 30936 89
all 30937
imp 30938 89
+ 19728 391
= 30894 30940
imp 30941 89
all 30942
imp 30943 89
+ 30940 1
= 30945 5
imp 30946 89
all 30947
imp 30948 89
imp 30949 30908
imp 30944 30950
+ 801 350
spec 30925 30952 30927
spec 30951 805 30953
+ 19381 350
+ 30955 1
= 30956 30930
imp 30957 89
all 30958
imp 30959 89
= 30877 30955
imp 30961 89
all 30962
imp 30963 89
+ 19728 311
= 30894 30965
imp 30966 89
all 30967
imp 30968 89
+ 30965 1
= 30970 5
imp 30971 89
all 30972
imp 30973 89
imp 30974 30908
imp 30969 30975
+ 801 388
spec 30925 30977 30927
spec 30976 30952 30978
= 30926 30977
= 30876 1
imp 30981 30908
spec 125 30926 3646
spec 30982 30977 30983
= 1 30955
addS 801 127
law 30986
refl 30977
law 30988
subst 30985 30977 30926 30987 30989
mp 30980 30984 30990
mp 30964 30979 30991
+ 19381 1
= 30993 19381
imp 30994 89
all 30995
imp 30996 89
+ 19728 1
= 30998 19728
imp 30999 89
all 31000
imp 31001 89
+ 19728 5
= 30970 31003
imp 31004 89
all 31005
imp 31006 89
imp 5897 31007
imp 31002 31008
+ 30911 1
= 31010 30911
imp 31011 89
all 31012
imp 31013 89
+ 30911 17
+ 31015 1
+ 30911 5
= 31016 31017
imp 31018 89
all 31019
imp 31020 89
imp 123 31021
imp 31014 31022
all 31023
+ 21717 1
= 31025 127
imp 31026 89
all 31027
imp 31028 89
+ 21717 17
+ 31030 1
= 31031 150
imp 31032 89
all 31033
imp 31034 89
imp 123 31035
imp 31029 31036
all 31037
all 31038
spec 159 801 3646
spec 31039 801 31040
spec 31024 388 31041
spec 31009 350 31042
spec 107 801 3646
mp 30997 31043 31044
mp 800 31045 3646
mp 30960 30992 31046
mp 30939 30954 31047
+ 1391 1
= 31049 30732
imp 31050 89
all 31051
imp 31052 89
= 30931 1391
imp 31054 89
all 31055
imp 31056 89
= 30945 22140
imp 31058 89
all 31059
imp 31060 89
= 22141 5
imp 31062 89
all 31063
imp 31064 89
imp 31065 30949
imp 31061 31066
+ 30911 353
+ 31068 1
= 31069 17
imp 31070 89
all 31071
imp 31072 89
= 31069 5
imp 31074 89
all 31075
imp 31076 89
imp 123 31077
imp 31073 31078
all 31079
spec 140 30952 3646
spec 31080 804 31081
spec 31067 805 31082
* 311 183
+ 31084 1
= 31085 1391
imp 31086 89
all 31087
imp 31088 89
= 30931 31084
imp 31090 89
all 31091
imp 31092 89
* 391 388
= 30945 31094
imp 31095 89
all 31096
imp 31097 89
+ 31094 1
= 31099 5
imp 31100 89
all 31101
imp 31102 89
imp 31103 30949
imp 31098 31104
* 350 6
spec 31080 31106 31081
spec 31105 804 31107
= 30952 31106
= 30930 1
imp 31110 30949
spec 125 30952 3646
spec 31111 31106 31112
= 1 31084
mulS 350 5
law 31115
refl 31106
law 31117
subst 31114 31106 30952 31116 31118
mp 31109 31113 31119
mp 31093 31108 31120
= 31099 392
imp 31122 89
all 31123
imp 31124 89
imp 13278 31125
imp 19727 31126
= 1112 353
imp 31128 89
all 31129
imp 31130 89
= 22149 354
imp 31132 89
all 31133
imp 31134 89
imp 123 31135
imp 31131 31136
all 31137
* 314 17
+ 31139 1
= 31140 163
imp 31141 89
all 31142
imp 31143 89
imp 123 31144
imp 5749 31145
all 31146
all 31147
spec 172 350 3646
spec 31148 350 31149
spec 31138 6 31150
spec 31127 1 31151
mp 19723 31152 19761
mp 201 31153 3646
mp 31089 31121 31154
mp 31057 31083 31155
= 805 805
spec 31051 17 3646
mp 31157 31158 30816
intro 31159
mp 31053 31156 31160
mp 30935 31048 31161
mp 30891 30929 31162
= 805 802
= 30732 1
imp 31165 30904
spec 125 805 3646
spec 31166 802 31167
= 1 30719
refl 802
law 31170
subst 31169 802 249 3646 31171
subst 31165 249 802 31172 3646
mp 31164 31168 31173
mp 30887 31163 31174
mp 30881 30882 31175
intro 31176
mp 201 31177 28473
intro 31178
dne 31179
intro 31180
intro 31181
intro 31182
gen 31183
gen 31184
gen 31185
gen 31186
gen 31187
gen 31188
mp 815 30875 31189
intro 31190
imp 5976 89
spec 225 1 3646
spec 224 5 31193
mp 219 31194 15991
imp 3090 136
spec 125 5 3646
spec 31196 1 31197
subst 5976 1 5 3646 6536
mp 119 31198 31199
mp 123 3646 31200
intro 31201
mp 31192 31195 31202
intro 31203
gen 31204
gen 31205
mp 796 31191 31206
intro 31207
+ 5 279
= 31209 142
spec 13255 279 3646
* 5 666
+ 17 31212
= 31213 1
spec 13784 279 13785
subst 31214 280 142 30685 31215
mp 31210 31211 31216
intro 31217
mp 13257 3646 31218
intro 31219
gen 31220
mp 283 30680 31221
intro 31222
dne 31223
intro 31224
gen 31225
gen 31226
gen 31227
gen 31228
mp 793 31208 31229
intro 31230
s 14240
* 31232 1
* 29976 17
s 31234
= 31233 31235
imp 31236 89
all 31237
imp 31238 89
imp 3043 31239
all 31240
imp 31241 89
all 31242
imp 219 606
imp 484 31244
all 31245
* 6 390
s 31247
* 31248 1
* 21334 17
s 31250
= 31249 31251
imp 31252 89
all 31253
imp 31254 89
imp 661 31255
all 31256
imp 31257 89
all 31258
imp 31259 89
imp 31246 31260
imp 598 31261
spec 680 17 3646
spec 31262 5 31263
mp 731 31264 3646
mp 738 31265 3646
+ 29981 127
= 5 31267
imp 31268 89
all 31269
imp 31270 89
imp 31271 89
imp 30543 31272
imp 31273 89
imp 930 29659
imp 915 31275
all 31276
all 31277
imp 31278 89
imp 31274 31279
imp 31280 89
imp 31281 89
all 31282
imp 31283 89
s 30682
* 665 249
+ 31286 17
* 31285 31287
+ 249 31288
= 31289 700
imp 31290 89
all 31291
imp 31292 89
imp 31293 89
imp 698 31294
imp 31295 89
* 30003 127
s 31297
* 30002 352
+ 31299 142
* 31298 31300
+ 352 31301
= 31302 757
imp 31303 89
all 31304
imp 31305 89
imp 31306 89
imp 755 31307
imp 31308 89
imp 764 31309
imp 749 31310
all 31311
all 31312
imp 31313 89
imp 31296 31314
imp 31315 89
s 556
* 273 142
+ 31318 5
* 31317 31319
+ 142 31320
spec 31282 31321 3646
= 25 665
imp 31323 89
all 31324
imp 31325 89
imp 136 20991
spec 190 5 3646
spec 31327 273 31328
= 143 665
imp 31330 89
all 31331
imp 31332 89
imp 6513 136
imp 14167 31334
imp 123 868
imp 2598 31336
all 31337
spec 140 5 3646
spec 31338 127 31339
spec 31335 273 31340
mp 3722 31341 3646
+ 21237 1
= 31343 665
imp 31344 89
all 31345
imp 31346 89
= 143 21237
imp 31348 89
all 31349
imp 31350 89
* 51 249
= 2613 31352
imp 31353 89
all 31354
imp 31355 89
+ 31352 1
= 31357 5
imp 31358 89
all 31359
imp 31360 89
imp 31361 6513
imp 31356 31362
imp 123 3669
imp 16581 31364
all 31365
spec 140 127 3646
spec 31366 7309 31367
spec 31363 273 31368
= 127 7309
spec 15862 7309 15863
= 1 21237
spec 56 127 3646
refl 7309
law 31374
subst 31372 7309 127 31373 31375
mp 31370 31371 31376
mp 31351 31369 31377
= 31357 801
imp 31379 89
all 31380
imp 31381 89
imp 6513 31382
imp 14123 31383
= 471 311
imp 31385 89
all 31386
imp 31387 89
+ 7307 1
= 31389 1391
imp 31390 89
all 31391
imp 31392 89
imp 123 31393
imp 31388 31394
all 31395
= 31389 163
imp 31397 89
all 31398
imp 31399 89
imp 123 31400
imp 731 31401
all 31402
all 31403
spec 172 51 3646
spec 31404 183 31405
spec 31396 127 31406
spec 31384 127 31407
mp 14119 31408 24558
spec 107 127 3646
mp 23662 31409 31410
mp 31347 31378 31411
mp 31333 31342 31412
mp 31326 31329 31413
mp 698 3646 31414
* 1 31319
+ 31416 142
* 31417 274
+ 31418 5
= 31321 31419
spec 31291 31417 3646
s 708
* 31422 31287
+ 249 31423
* 1 31287
+ 31425 249
* 31426 666
+ 31427 17
= 31424 31428
s 30544
* 29975 390
+ 31431 5
* 31430 31432
+ 390 31433
* 1 31432
+ 31435 390
* 31436 29976
+ 31437 5
= 31434 31438
all 31439
s 30567
* 30002 17
+ 31442 5
* 31441 31443
+ 17 31444
* 1 31443
+ 31446 17
* 31447 30003
+ 31448 5
= 31445 31449
all 31450
all 31451
spec 693 273 3646
spec 31452 142 31453
spec 31440 5 31454
spec 31429 1 31455
mp 31420 31421 31456
intro 31457
mp 31293 31415 31458
intro 31459
mp 31296 3646 31460
= 30622 31301
imp 31462 89
all 31463
imp 31464 89
* 29218 1
= 31466 5
imp 31467 89
all 31468
imp 31469 89
= 3987 29255
imp 31471 89
all 31472
imp 31473 89
imp 31474 89
imp 29254 31475
imp 31476 89
imp 31470 31477
imp 29262 31478
+ 31431 127
* 31235 31480
= 184 29264
imp 31482 89
all 31483
imp 31484 89
+ 29269 17
= 342 31486
imp 31487 89
all 31488
imp 31489 89
imp 31490 89
imp 31485 31491
imp 31492 89
* 29264 1
= 31494 5
imp 31495 89
all 31496
imp 31497 89
+ 342 5
= 31499 31486
imp 31500 89
all 31501
imp 31502 89
imp 31503 89
imp 31485 31504
imp 31505 89
imp 31498 31506
imp 31493 31507
all 31508
= 184 29779
imp 31510 89
all 31511
imp 31512 89
+ 29784 17
= 268 31514
imp 31515 89
all 31516
imp 31517 89
imp 31518 89
imp 31513 31519
imp 31520 89
* 29779 1
= 31522 5
imp 31523 89
all 31524
imp 31525 89
= 6630 31514
imp 31527 89
all 31528
imp 31529 89
imp 31530 89
imp 31513 31531
imp 31532 89
imp 31526 31533
imp 31521 31534
all 31535
all 31536
= 1050 700
imp 31538 89
all 31539
imp 31540 89
imp 31541 89
imp 698 31542
imp 31543 89
= 6643 700
imp 31545 89
all 31546
imp 31547 89
imp 31548 89
imp 698 31549
imp 31550 89
imp 712 31551
imp 31544 31552
all 31553
all 31554
all 31555
spec 726 390 3646
spec 31556 249 31557
spec 31537 5 31558
spec 31509 1 31559
spec 31479 31481 31560
mp 764 31561 3646
= 30622 31298
imp 31563 89
all 31564
imp 31565 89
* 391 352
s 31567
* 31568 142
s 31569
= 31466 31570
imp 31571 89
all 31572
imp 31573 89
* 31570 5
= 31466 31575
imp 31576 89
all 31577
imp 31578 89
imp 31574 31579
= 31494 17
imp 31581 89
all 31582
imp 31583 89
= 31494 69
imp 31585 89
all 31586
imp 31587 89
imp 31584 31588
all 31589
spec 504 31232 3646
spec 31590 31235 31591
spec 31580 31480 31592
* 6 352
s 31594
* 31595 1
= 31596 31570
imp 31597 89
all 31598
imp 31599 89
imp 13713 31600
spec 31601 5 3646
mp 749 31602 3646
mp 31566 31593 31603
mp 31465 31562 31604
intro 31605
intro 31606
gen 31607
gen 31608
mp 31313 31461 31609
intro 31610
mp 31316 31322 31611
intro 31612
mp 31284 3646 31613
intro 31614
gen 31615
mp 31243 31266 31616
intro 31617
dne 31618
intro 31619
intro 31620
intro 31621
gen 31622
gen 31623
gen 31624
gen 31625
mp 788 31231 31626
intro 31627
mp 698 3646 3646
intro 31629
intro 31630
mp 706 3646 31631
intro 31632
dne 31633
mp 698 3646 31634
mp 704 3646 3646
intro 31636
intro 31637
mp 706 3646 31638
intro 31639
dne 31640
= 11285 31267
imp 31642 89
all 31643
imp 31644 89
= 30544 17
imp 31646 89
all 31647
+ 30008 142
= 1482 31649
imp 31650 89
all 31651
imp 31652 89
* 8 29976
+ 31654 127
= 11285 31655
spec 31651 8 3646
* 18 30003
+ 31658 142
= 9590 31659
* 5 29976
+ 31661 127
subst 3292 390 31662 3646 27801
* 17 30003
+ 31664 142
+ 31665 1
= 31666 31659
* 30003 5
= 1 31668
refl 30544
law 31670
subst 31669 30544 17 3646 31671
subst 2864 17 30544 31672 6524
+ 31665 31668
= 31674 1
* 1 12886
+ 2058 127
+ 25952 31677
+ 5 31678
+ 14344 31679
+ 31676 31680
+ 1 31681
= 1 31659
= 31659 1
+ 25952 2058
+ 5 31685
+ 14344 31686
+ 31676 31687
+ 1 31688
+ 31689 127
+ 25971 6959
+ 17 31691
+ 2345 31692
+ 27111 31693
+ 5 31694
+ 31695 142
= 31696 1
+ 31688 127
+ 1 31698
+ 31694 142
+ 5 31700
= 31701 8
= 31700 1
+ 31687 127
+ 31676 31704
+ 31693 142
+ 27111 31706
+ 27111 1
= 31707 31708
= 31706 1
+ 31686 127
+ 14344 31711
+ 31692 142
+ 2345 31713
+ 2345 1
= 31714 31715
= 31713 1
+ 31685 127
+ 5 31718
+ 31691 142
+ 17 31720
= 31721 25
+ 31691 1
+ 6959 1
+ 25971 31724
= 31723 31725
+ 26101 5
+ 31727 1
+ 26101 8
= 31728 31729
all 31730
spec 23 25952 3646
spec 31731 2058 31732
spec 31726 127 31733
refl 31719
law 31735
subst 31722 31718 31678 31734 31736
+ 31692 1
+ 17 31723
= 31738 31739
+ 127 8
= 174 31741
all 31742
spec 23 5 3646
spec 31743 31685 31744
spec 31740 127 31745
subst 31717 31719 31679 31737 31746
refl 31712
law 31748
subst 31716 31711 31679 31747 31749
+ 31693 1
+ 2345 31738
= 31751 31752
+ 6903 5
+ 31754 1
+ 6903 8
= 31755 31756
all 31757
spec 23 14344 3646
spec 31758 31686 31759
spec 31753 127 31760
subst 31710 31712 31680 31750 31761
refl 31705
law 31763
subst 31709 31704 31680 31762 31764
+ 31694 1
+ 27111 31751
= 31766 31767
+ 27117 5
+ 31769 1
+ 27117 8
= 31770 31771
all 31772
spec 23 31676 3646
spec 31773 31687 31774
spec 31768 127 31775
subst 31703 31705 31681 31765 31776
refl 31699
law 31778
subst 31702 31698 31681 31777 31779
+ 31695 1
+ 5 31766
= 31781 31782
spec 23 1 3646
spec 22 31688 31784
spec 31783 127 31785
subst 31697 31699 31682 31780 31786
= 31659 9626
= 31658 1
+ 12886 249
+ 51 31790
* 13 31791
+ 12947 390
+ 51 31793
* 15693 31794
= 31795 1
+ 31676 14344
+ 1 31797
+ 31798 31686
+ 27111 2345
+ 5 31800
+ 31801 31692
= 31802 1
+ 31797 31686
+ 1 31804
+ 31800 31692
+ 5 31806
= 31807 8
+ 31800 1
+ 27111 31715
= 31809 31810
spec 31773 14344 31774
spec 31811 31686 31812
refl 31805
law 31814
subst 31808 31804 31688 31813 31815
+ 31801 1
+ 5 31809
= 31817 31818
spec 22 31797 31784
spec 31819 31686 31820
subst 31803 31805 31689 31816 31821
* 1 31791
* 5 31791
+ 31823 31824
* 5 31794
* 17 31794
+ 31826 31827
= 31828 1
+ 31798 31824
+ 31801 31827
= 31831 31817
= 31827 1
* 5 31790
+ 24244 31834
* 17 31793
+ 12652 31836
= 31837 1
+ 5 31834
+ 17 31836
= 31840 25
+ 12947 1
* 17 31842
+ 25971 70
= 31843 31844
spec 27061 12886 27062
spec 31845 249 31846
refl 31839
law 31848
subst 31841 31834 31685 31847 31849
+ 1 31836
= 31837 31851
refl 31835
law 31853
subst 31852 24244 5 18504 31854
subst 31838 31839 31686 31850 31855
* 17 471
+ 12652 70
= 31857 31858
spec 27061 51 27062
spec 31859 31790 31860
subst 31833 31835 31686 31856 31861
refl 31830
law 31863
subst 31832 31824 31686 31862 31864
+ 1 31827
= 31828 31866
= 31826 1
* 1 31790
+ 52 31869
* 5 31793
+ 24244 31871
= 31872 1
+ 1 31869
+ 5 31871
= 31875 8
* 5 31842
+ 27111 59
= 31877 31878
spec 74 1 3646
spec 73 12886 31880
spec 31879 249 31881
refl 31874
law 31883
subst 31876 31869 31797 31882 31884
+ 1 31871
= 31872 31886
refl 31870
law 31888
subst 31887 52 1 24247 31889
subst 31873 31874 31798 31885 31890
* 5 471
+ 24244 59
= 31892 31893
spec 73 51 31880
spec 31894 31790 31895
subst 31868 31870 31798 31891 31896
refl 31825
law 31898
subst 31867 31823 31798 31897 31899
subst 31829 31830 31799 31865 31900
* 15693 1
+ 59 70
= 31902 31903
spec 80 1 3646
spec 79 5 31905
spec 31904 31791 31906
subst 31796 31825 31799 31901 31907
subst 31796 31799 31689 31822 31908
* 13 29976
* 15693 30003
= 31911 31902
= 30003 1
+ 31790 51
+ 31793 51
= 31915 1
+ 12886 25182
+ 12947 471
+ 51 31842
= 31918 31919
+ 25973 8
+ 25973 1
+ 5 31922
= 31921 31923
all 31924
spec 34 12886 3646
spec 31925 51 31926
spec 31920 249 31927
+ 12886 18795
+ 12947 25094
= 31930 31842
refl 31929
law 31932
subst 31931 18795 25182 25206 31933
+ 31793 1
+ 12947 1119
= 31935 31936
+ 25973 5
+ 31938 1
= 31939 31921
all 31940
spec 23 12886 3646
spec 31941 249 31942
spec 31937 51 31943
subst 31916 31929 31917 31934 31944
subst 31916 31917 31791 31928 31945
s 31790
= 1 31915
+ 31790 0
s 31949
+ 31793 0
s 31951
= 31952 208
add0 31790
law 31954
refl 31950
law 31956
subst 31953 31949 31790 31955 31957
addS 31790 0
law 31959
subst 31916 31950 31947 31958 31960
refl 31914
law 31962
subst 31948 31914 31947 31961 31963
= 30003 208
= 30002 1
* 18782 249
* 25182 390
= 31968 1
+ 249 12886
spec 15350 12886 15351
+ 31352 12886
+ 9367 12947
+ 1 12947
= 31973 31974
spec 56 249 3646
refl 31972
law 31977
subst 31975 31352 249 31976 31978
= 27068 27070
spec 7332 142 7333
spec 31980 249 31981
subst 31969 31972 31970 31979 31982
subst 31969 31970 31790 31971 31983
= 30002 6933
= 311 1
= 1 18795
= 18795 1
= 18418 208
add0 142
law 31990
refl 9634
law 31992
subst 31989 9633 142 31991 31993
addS 142 0
law 31995
subst 31988 9634 350 31994 31996
refl 9630
law 31998
subst 31987 9630 350 31997 31999
subst 31986 9630 18782 18798 32000
refl 29975
law 32002
subst 31985 350 18782 32001 32003
subst 31966 31967 31790 31984 32004
refl 29976
law 32006
subst 31965 29975 31790 32005 32007
subst 31913 31947 31914 31964 32008
subst 31913 31914 31791 31946 32009
refl 31910
law 32011
subst 31912 29976 31791 32010 32012
= 31658 30008
refl 31654
law 32015
subst 32014 8 13 15719 32016
subst 31789 31910 31792 32013 32017
subst 31789 31792 31689 31909 32018
refl 31655
law 32020
subst 31788 31654 31689 32019 32021
subst 31684 31690 31682 31787 32022
subst 31683 31655 31682 32023 32021
+ 31679 31798
+ 6959 142
+ 25971 32026
+ 17 32027
+ 32028 31801
= 32029 1
+ 14344 31678
+ 31676 32031
+ 1 32032
+ 5 32033
+ 2345 32027
+ 27111 32035
+ 5 32036
+ 17 32037
= 32038 1
+ 5 32032
+ 1 32040
+ 17 32036
+ 5 32042
= 32043 8
= 32042 1
+ 5 32031
+ 31676 32046
+ 17 32035
+ 27111 32048
= 32049 31708
+ 17 31715
+ 2345 25
= 32051 32052
+ 5 128
= 31741 32054
all 32055
spec 34 5 3646
spec 32056 14344 32057
spec 32053 31678 32058
refl 32047
law 32060
subst 32050 32046 31680 32059 32061
+ 17 31708
+ 27111 25
= 32063 32064
spec 32056 31676 32057
spec 32065 32031 32066
subst 32045 32047 31681 32062 32067
refl 32041
law 32069
subst 32044 32040 31681 32068 32070
spec 32056 1 32057
spec 32 32032 32072
subst 32039 32041 31682 32071 32073
+ 31678 31798
+ 5 32075
+ 32027 31801
+ 17 32077
= 32078 25
= 32077 1
+ 14344 31677
+ 31676 32081
+ 1 32082
+ 25952 32083
+ 2345 32026
+ 27111 32085
+ 5 32086
+ 25971 32087
= 32088 1
+ 25952 32082
+ 1 32090
+ 25971 32086
+ 5 32092
= 32093 8
= 32092 1
+ 25952 32081
+ 31676 32096
+ 25971 32085
+ 27111 32098
= 32099 31708
+ 25971 31715
+ 25971 1
+ 2345 32102
= 32101 32103
+ 26101 1
+ 5 32105
= 31729 32106
all 32107
spec 34 25952 3646
spec 32108 14344 32109
spec 32104 31677 32110
refl 32097
law 32112
subst 32100 32096 32031 32111 32113
+ 25971 31708
+ 27111 32102
= 32115 32116
spec 32108 31676 32109
spec 32117 32081 32118
subst 32095 32097 32032 32114 32119
refl 32091
law 32121
subst 32094 32090 32032 32120 32122
+ 25971 8
+ 5 32102
= 32124 32125
spec 32108 1 32109
spec 32126 32082 32127
subst 32089 32091 32033 32123 32128
+ 31677 31798
+ 25952 32130
+ 32026 31801
+ 25971 32132
= 32133 32102
= 32132 1
+ 14344 127
+ 31676 32136
+ 1 32137
+ 2058 32138
+ 2345 142
+ 27111 32140
+ 5 32141
+ 6959 32142
= 32143 1
+ 2058 32137
+ 1 32145
+ 6959 32141
+ 5 32147
= 32148 8
= 32147 1
+ 2058 32136
+ 31676 32151
+ 6959 32140
+ 27111 32153
= 32154 31708
+ 6959 31715
+ 2345 31724
= 32156 32157
+ 9043 8
+ 5 25431
= 32159 32160
all 32161
spec 34 2058 3646
spec 32162 14344 32163
spec 32158 127 32164
refl 32152
law 32166
subst 32155 32151 32081 32165 32167
+ 6959 31708
+ 27111 31724
= 32169 32170
spec 32162 31676 32163
spec 32171 32136 32172
subst 32150 32152 32082 32168 32173
refl 32146
law 32175
subst 32149 32145 32082 32174 32176
+ 6959 8
+ 5 31724
= 32178 32179
spec 32162 1 32163
spec 32180 32137 32181
subst 32144 32146 32083 32177 32182
+ 127 31798
+ 2058 32184
+ 142 31801
+ 6959 32186
= 32187 31724
= 32186 1
+ 127 31797
+ 1 32190
+ 142 31800
+ 5 32192
= 32193 8
= 32192 1
+ 127 14344
+ 31676 32196
+ 142 2345
+ 27111 32198
= 32199 31708
spec 9627 14344 9628
refl 32197
law 32202
subst 32200 32196 32136 32201 32203
+ 142 31708
+ 27111 143
= 32205 32206
+ 249 8
+ 5 2613
= 32208 32209
all 32210
spec 34 127 3646
spec 32211 31676 32212
spec 32207 14344 32213
subst 32195 32197 32137 32204 32214
refl 32191
law 32216
subst 32194 32190 32137 32215 32217
spec 32211 1 32212
spec 18789 31797 32219
subst 32189 32191 32138 32218 32220
refl 32185
law 32222
subst 32188 32184 32138 32221 32223
+ 32026 1
+ 6959 143
= 32225 32226
+ 9043 5
+ 32228 1
= 32229 32159
all 32230
spec 23 2058 3646
spec 32231 127 32232
spec 32227 31798 32233
subst 32135 32185 32139 32224 32234
subst 32135 32139 32083 32183 32235
refl 32131
law 32237
subst 32134 32130 32083 32236 32238
+ 32027 1
+ 25971 32225
= 32240 32241
spec 31731 31677 31732
spec 32242 31798 32243
subst 32080 32131 32084 32239 32244
subst 32080 32084 32033 32129 32245
refl 32076
law 32247
subst 32079 32075 32033 32246 32248
+ 32028 1
+ 17 32240
= 32250 32251
spec 31743 31678 31744
spec 32252 31798 32253
subst 32030 32076 32034 32249 32254
subst 32030 32034 31682 32074 32255
+ 31679 30544
+ 32028 31668
= 32258 32250
= 31668 1
* 31791 1
* 31794 5
= 32262 1
* 31790 1
+ 55 32264
* 31793 5
+ 253 32266
= 32267 1
+ 1 32264
+ 5 32266
= 32270 8
= 32266 1
+ 17989 2560
* 12947 5
+ 32274 9260
= 32275 1
+ 31676 2560
+ 27111 9260
= 32278 31708
refl 32277
law 32280
subst 32279 2560 14344 26472 32281
= 32275 16011
= 32274 1
* 142 14344
* 249 2345
= 32286 1
* 12142 249
* 2058 1
* 5 2560
= 32289 32290
spec 85 142 12118
spec 32291 249 32292
* 2215 249
* 2949 390
= 32295 6933
spec 17959 1 17960
refl 32294
law 32298
subst 32296 2215 12142 32297 32299
= 1 32295
spec 19975 1 19976
spec 12166 249 32302
subst 32301 32294 32285 32303 32299
subst 32287 32294 32288 32300 32304
subst 32287 32288 31676 32293 32305
* 249 9260
= 32307 2560
refl 17990
law 32309
subst 32308 2560 14344 26472 32310
spec 27277 1 27278
subst 32284 17990 32285 32311 32312
subst 32284 32285 31676 32306 32313
refl 32273
law 32315
subst 32283 17989 31676 32314 32316
subst 32276 32277 31797 32282 32317
* 31793 1
+ 27275 2760
= 32319 32320
* 31938 1
+ 27301 59
= 32322 32323
all 32324
spec 80 12886 3646
spec 32325 249 32326
spec 32321 1 32327
subst 32272 32273 31797 32318 32328
refl 32269
law 32330
subst 32271 32264 31797 32329 32331
+ 1 32266
= 32267 32333
refl 32265
law 32335
subst 32334 55 1 20406 32336
subst 32268 32269 31798 32332 32337
* 31794 1
+ 55 32319
= 32339 32340
spec 7332 31790 7333
spec 32341 1 32342
subst 32263 32265 31798 32338 32343
= 31668 64
subst 32345 29976 31791 32010 31671
subst 32260 32261 31798 32344 32346
refl 32257
law 32348
subst 32259 30544 31798 32347 32349
+ 1 31668
= 31674 32351
= 31665 1
= 31665 9626
= 31664 1
= 31664 70
refl 31661
law 32357
subst 32356 29976 31791 32010 32358
subst 32355 31824 31686 31862 32359
refl 31662
law 32361
subst 32354 31661 31686 32360 32362
subst 32353 31711 31679 31747 32363
+ 31662 30544
refl 32365
law 32366
subst 32352 31662 31679 32364 32367
subst 31675 32257 32025 32350 32368
subst 31675 32025 31682 32256 32369
subst 31675 31682 31655 32024 32370
subst 31667 30544 17 31673 32371
subst 31660 31662 390 31663 32372
mp 31656 31657 32373
intro 32374
mp 31653 3646 32375
intro 32376
gen 32377
mp 31648 3646 32378
intro 32379
dne 32380
mp 31645 3646 32381
intro 32382
gen 32383
mp 703 31641 32384
intro 32385
dne 32386
mp 717 31635 32387
intro 32388
intro 32389
intro 32390
gen 32391
gen 32392
gen 32393
gen 32394
gen 32395
mp 727 31628 32396
intro 32397
* 898 3076
+ 127 32399
= 32400 1
* 127 127
* 17 32402
* 1 32403
+ 17 3203
+ 5 32405
+ 32404 32406
+ 12109 32407
+ 12100 32408
+ 64 32409
* 5 3076
+ 32411 127
* 32412 350
+ 32413 17
= 1 32414
= 32414 1
+ 32404 32405
+ 12109 32417
+ 12100 32418
+ 64 32419
+ 32420 5
* 142 142
* 127 32422
* 5 32423
+ 127 7225
+ 32424 32425
+ 12111 32426
+ 25980 32427
+ 6883 32428
+ 32429 17
= 32430 1
+ 32419 5
+ 64 32432
+ 32428 17
+ 6883 32434
= 32435 26661
= 32434 1
+ 32418 5
+ 12100 32438
+ 32427 17
+ 25980 32440
= 32441 26008
= 32440 1
+ 32417 5
+ 12109 32444
+ 32426 17
+ 12111 32446
+ 12111 1
= 32447 32448
= 32446 1
+ 32405 5
+ 32404 32451
+ 32425 17
+ 32424 32453
+ 32424 1
= 32454 32455
= 32453 1
+ 5 3203
+ 17 32458
+ 127 25
+ 17 128
= 32460 32461
spec 18790 5 18791
spec 32462 3203 32463
+ 17 26644
+ 7225 17
+ 127 32466
= 32467 128
+ 7225 1
+ 1 7225
= 32469 32470
spec 15 3203 3646
spec 32471 5 32472
refl 32465
law 32474
subst 32468 26644 32458 32473 32475
+ 32425 1
+ 127 32469
= 32477 32478
spec 18806 3203 18807
spec 32479 5 32480
subst 32457 32465 32459 32476 32481
subst 32457 32459 32406 32464 32482
refl 32452
law 32484
subst 32456 32451 32406 32483 32485
+ 32426 1
+ 32424 32477
= 32487 32488
* 249 249
* 142 32490
* 17 32491
+ 32492 5
+ 32493 1
+ 32492 8
= 32494 32495
all 32496
spec 23 32404 3646
spec 32497 32405 32498
spec 32489 5 32499
subst 32450 32452 32407 32486 32500
refl 32445
law 32502
subst 32449 32444 32407 32501 32503
+ 32427 1
+ 12111 32487
= 32505 32506
* 17 12886
+ 32508 5
+ 32509 1
+ 32508 8
= 32510 32511
all 32512
spec 23 12109 3646
spec 32513 32417 32514
spec 32507 5 32515
subst 32443 32445 32408 32504 32516
refl 32439
law 32518
subst 32442 32438 32408 32517 32519
+ 32428 1
+ 25980 32505
= 32521 32522
spec 26380 32418 26381
spec 32523 5 32524
subst 32437 32439 32409 32520 32525
refl 32433
law 32527
subst 32436 32432 32409 32526 32528
+ 32429 1
+ 6883 32521
= 32530 32531
spec 27528 32419 27529
spec 32532 5 32533
subst 32431 32433 32410 32529 32534
= 32414 42
= 32413 1
+ 12109 17
+ 64 32538
* 32539 9619
+ 12111 127
+ 6883 32541
* 32542 18782
= 32543 1
+ 64 12100
+ 32545 32418
+ 6883 25980
+ 32547 1
+ 6883 26008
= 32548 32549
spec 27528 12100 27529
spec 32550 32418 32551
* 64 9619
* 32538 9619
+ 32553 32554
* 6883 18782
* 32541 18782
+ 32556 32557
= 32558 1
+ 32545 32554
+ 32547 32557
= 32561 32548
= 32557 1
+ 12109 32404
+ 32564 32405
+ 12111 32424
+ 32566 1
+ 12111 32455
= 32567 32568
spec 32513 32404 32514
spec 32569 32405 32570
* 12109 9619
* 17 9619
+ 32572 32573
* 12111 18782
* 127 18782
+ 32575 32576
= 32577 1
+ 32564 32573
+ 32566 32576
= 32580 32567
= 32576 1
+ 12652 3203
* 127 51
+ 32584 7225
= 32585 32470
refl 32583
law 32587
subst 32586 12652 17 12653 32588
* 127 471
+ 32584 493
= 32590 32591
* 142 8
+ 2981 2215
= 32593 32594
all 32595
spec 74 17 3646
spec 32596 51 32597
spec 32592 127 32598
subst 32582 32583 32405 32589 32599
refl 32579
law 32601
subst 32581 32573 32405 32600 32602
+ 1 32576
= 32577 32604
= 32575 1
* 12109 51
* 12109 127
+ 32607 32608
* 12111 51
* 12111 142
+ 32610 32611
= 32612 1
+ 12109 32608
+ 12111 32611
= 32615 32448
= 32611 1
* 3203 127
* 1 32618
* 7225 142
* 5 32620
= 32621 59
spec 13126 127 13127
refl 32619
law 32624
subst 32622 32618 32403 32623 32625
* 12111 1
* 5 7228
= 32627 32628
spec 85 3203 12118
spec 32629 127 32630
subst 32617 32619 32404 32626 32631
refl 32614
law 32633
subst 32616 32608 32404 32632 32634
+ 1 32611
= 32612 32636
spec 53 12109 3646
refl 32609
law 32639
subst 32637 32607 12109 32638 32640
subst 32613 32614 32564 32635 32641
* 12111 471
+ 32610 32627
= 32643 32644
* 32508 8
* 32508 5
* 32508 1
+ 32647 32648
= 32646 32649
all 32650
spec 74 12109 3646
spec 32651 51 32652
spec 32645 127 32653
subst 32606 32609 32564 32642 32654
refl 32574
law 32656
subst 32605 32572 32564 32655 32657
subst 32578 32579 32565 32603 32658
* 32541 1
+ 32627 493
= 32660 32661
* 32509 1
+ 32648 59
= 32663 32664
all 32665
spec 80 12109 3646
spec 32666 17 32667
spec 32662 9619 32668
subst 32563 32574 32565 32659 32669
subst 32563 32565 32418 32571 32670
refl 32560
law 32672
subst 32562 32554 32418 32671 32673
+ 1 32557
= 32558 32675
= 32556 1
* 64 51
+ 32678 26596
* 6883 51
+ 32680 26599
= 32681 1
+ 64 26596
+ 6883 26599
= 32684 26661
refl 32683
law 32686
subst 32685 26596 12100 26636 32687
+ 1 26599
= 32681 32689
spec 53 64 3646
refl 32679
law 32692
subst 32690 32678 64 32691 32693
subst 32682 32683 32545 32688 32694
* 6883 471
+ 32680 12115
= 32696 32697
spec 27491 51 27492
spec 32698 127 32699
subst 32677 32679 32545 32695 32700
refl 32555
law 32702
subst 32676 32553 32545 32701 32703
subst 32559 32560 32546 32674 32704
* 32542 1
+ 12115 32660
= 32706 32707
spec 26648 32538 26649
spec 32708 9619 32709
subst 32544 32555 32546 32705 32710
subst 32544 32546 32420 32552 32711
* 32539 388
* 32542 350
= 32714 32706
refl 32713
law 32716
subst 32715 388 9619 9647 32717
= 32413 5614
= 32412 1
+ 64 12109
+ 32721 17
+ 6883 12111
+ 32723 1
+ 6883 32448
= 32724 32725
spec 27528 12109 27529
spec 32726 17 32727
= 32412 9590
= 32411 1
* 1 32458
* 5 25
+ 6883 59
= 32732 32733
spec 73 5 31880
spec 32734 3203 32735
= 32411 59
= 3076 1
= 3076 42
refl 683
law 32740
subst 32739 587 3203 12145 32741
subst 32738 26644 32458 32473 32742
refl 686
law 32744
subst 32737 683 32458 32743 32745
subst 32730 32731 32721 32736 32746
refl 687
law 32748
subst 32729 686 32721 32747 32749
subst 32720 32722 32539 32728 32750
refl 688
law 32752
subst 32719 687 32539 32751 32753
subst 32537 32713 32540 32718 32754
subst 32537 32540 32420 32712 32755
refl 689
law 32757
subst 32536 688 32420 32756 32758
subst 32416 32421 32410 32535 32759
subst 32415 689 32410 32760 32758
+ 32404 32458
+ 12109 32762
+ 12100 32763
+ 64 32764
+ 17 32765
+ 17 7225
+ 32424 32767
+ 12111 32768
+ 25980 32769
+ 6883 32770
+ 127 32771
= 32772 1
+ 17 32764
+ 64 32774
+ 127 32770
+ 6883 32776
= 32777 26661
= 32776 1
+ 17 32763
+ 12100 32780
+ 127 32769
+ 25980 32782
= 32783 26008
= 32782 1
+ 17 32762
+ 12109 32786
+ 127 32768
+ 12111 32788
= 32789 32448
= 32788 1
+ 32404 32459
+ 127 32767
+ 32424 32793
= 32794 32455
refl 32792
law 32796
subst 32795 32459 32406 32464 32797
+ 127 32455
+ 32424 128
= 32799 32800
spec 18790 32404 18791
spec 32801 32458 32802
subst 32791 32792 32407 32798 32803
refl 32787
law 32805
subst 32790 32786 32407 32804 32806
+ 127 32448
+ 12111 128
= 32808 32809
spec 18790 12109 18791
spec 32810 32762 32811
subst 32785 32787 32408 32807 32812
refl 32781
law 32814
subst 32784 32780 32408 32813 32815
+ 127 26008
+ 25980 128
= 32817 32818
spec 18790 12100 18791
spec 32819 32763 32820
subst 32779 32781 32409 32816 32821
refl 32775
law 32823
subst 32778 32774 32409 32822 32824
+ 127 26661
+ 6883 128
= 32826 32827
spec 18790 64 18791
spec 32828 32764 32829
subst 32773 32775 32410 32825 32830
= 32400 128
= 32399 1
+ 1 2389
+ 51 32834
* 32835 32458
+ 5 12150
+ 51 32837
* 32838 32767
= 32839 1
+ 12100 32564
+ 64 32841
+ 32458 32842
+ 25980 32566
+ 6883 32844
+ 32767 32845
= 32846 1
+ 32404 3203
+ 12109 32848
+ 12100 32849
+ 64 32850
+ 5 32851
+ 32424 7225
+ 12111 32853
+ 25980 32854
+ 6883 32855
+ 17 32856
= 32857 1
+ 5 32850
+ 64 32859
+ 17 32855
+ 6883 32861
= 32862 26661
= 32861 1
+ 5 32849
+ 12100 32865
+ 17 32854
+ 25980 32867
= 32868 26008
= 32867 1
+ 5 32848
+ 12109 32871
+ 17 32853
+ 12111 32873
= 32874 32448
+ 17 32455
+ 32424 25
= 32876 32877
spec 32056 32404 32057
spec 32878 3203 32879
refl 32872
law 32881
subst 32875 32871 32762 32880 32882
+ 17 32448
+ 12111 25
= 32884 32885
spec 32056 12109 32057
spec 32886 32848 32887
subst 32870 32872 32763 32883 32888
refl 32866
law 32890
subst 32869 32865 32763 32889 32891
+ 17 26008
+ 25980 25
= 32893 32894
spec 32056 12100 32057
spec 32895 32849 32896
subst 32864 32866 32764 32892 32897
refl 32860
law 32899
subst 32863 32859 32764 32898 32900
+ 17 26661
+ 6883 25
= 32902 32903
spec 32056 64 32057
spec 32904 32850 32905
subst 32858 32860 32765 32901 32906
+ 3203 32842
+ 5 32908
+ 7225 32845
+ 17 32910
= 32911 25
= 32910 1
+ 3203 32841
+ 64 32914
+ 7225 32844
+ 6883 32916
= 32917 26661
= 32916 1
+ 3203 32564
+ 12100 32920
+ 7225 32566
+ 25980 32922
= 32923 26008
= 32922 1
+ 3203 32404
+ 12109 32926
+ 7225 32424
+ 12111 32928
= 32929 32448
spec 32471 32404 32472
refl 32927
law 32932
subst 32930 32926 32848 32931 32933
+ 7225 32448
+ 12111 32469
= 32935 32936
+ 12886 8
+ 12886 1
+ 5 32939
= 32938 32940
all 32941
spec 34 3203 3646
spec 32942 12109 32943
spec 32937 32404 32944
subst 32925 32927 32849 32934 32945
refl 32921
law 32947
subst 32924 32920 32849 32946 32948
+ 7225 26008
+ 25980 32469
= 32950 32951
spec 32942 12100 32943
spec 32952 32564 32953
subst 32919 32921 32850 32949 32954
refl 32915
law 32956
subst 32918 32914 32850 32955 32957
+ 7225 26661
+ 6883 32469
= 32959 32960
spec 32942 64 32943
spec 32961 32841 32962
subst 32913 32915 32851 32958 32963
refl 32909
law 32965
subst 32912 32908 32851 32964 32966
+ 32767 1
+ 17 32469
= 32968 32969
spec 31743 3203 31744
spec 32970 32842 32971
subst 32847 32909 32852 32967 32972
subst 32847 32852 32765 32907 32973
* 51 32458
* 32834 32458
+ 32975 32976
* 51 32767
* 32837 32767
+ 32978 32979
= 32980 1
+ 32458 32976
+ 32767 32979
= 32983 32968
= 32979 1
+ 12100 32404
+ 32721 32986
+ 25980 32424
+ 32723 32988
= 32989 1
+ 12109 32986
+ 64 32991
+ 12111 32988
+ 6883 32993
= 32994 26661
+ 12111 26008
+ 25980 32448
= 32996 32997
+ 32508 1
+ 5 32999
= 32511 33000
all 33001
spec 34 12109 3646
spec 33002 12100 33003
spec 32998 32404 33004
refl 32992
law 33006
subst 32995 32991 32841 33005 33007
spec 32726 32986 32727
subst 32990 32992 32842 33008 33009
* 2389 32458
+ 32731 33011
* 5 32767
* 12150 32767
+ 33013 33014
= 33015 1
+ 32721 33011
+ 32723 33014
= 33018 32724
= 33014 1
* 2389 5
* 2389 3203
+ 33021 33022
* 12150 17
* 12150 7225
+ 33024 33025
= 33026 1
+ 12100 33022
+ 25980 33025
= 33029 26008
= 33025 1
* 127 3203
* 1 33032
* 142 7225
* 5 33034
= 33035 59
= 33034 1
* 587 127
* 3075 142
= 33039 12142
refl 33038
law 33041
subst 33040 587 3203 12145 33042
= 1 33039
* 142 493
= 13079 33045
spec 12167 17 12168
spec 33046 127 33047
subst 33044 33038 33032 33048 33042
subst 33037 33038 32618 33043 33049
subst 33037 32618 32403 32623 33050
refl 33033
law 33052
subst 33036 33032 32403 33051 33053
spec 12153 3203 12154
subst 33031 33033 32404 33054 33055
refl 33028
law 33057
subst 33030 33022 32404 33056 33058
+ 1 33025
= 33026 33060
= 33024 1
* 5 161
= 33063 59
refl 11056
law 33065
subst 33064 163 12090 17971 33066
spec 12153 5 12154
subst 33062 11056 12100 33067 33068
refl 33023
law 33070
subst 33061 33021 12100 33069 33071
subst 33027 33028 32986 33059 33072
* 12150 25
+ 33024 12151
= 33074 33075
* 3193 8
* 3193 5
* 3193 1
+ 33078 33079
= 33077 33080
all 33081
spec 74 2389 3646
spec 33082 5 33083
spec 33076 3203 33084
subst 33020 33023 32986 33073 33085
refl 33017
law 33087
subst 33019 33011 32986 33086 33088
+ 1 33014
= 33015 33090
refl 33012
law 33092
subst 33091 32731 32721 32736 33093
subst 33016 33017 32987 33089 33094
* 32837 1
+ 59 12151
= 33096 33097
spec 79 2389 31905
spec 33098 32458 33099
subst 32985 33012 32987 33095 33100
subst 32985 32987 32842 33010 33101
refl 32982
law 33103
subst 32984 32976 32842 33102 33104
+ 1 32979
= 32980 33106
= 32978 1
* 51 3203
+ 253 33109
* 51 7225
+ 7307 33111
= 33112 1
+ 5 33109
+ 17 33111
= 33115 25
spec 56 3203 3646
refl 33114
law 33118
subst 33116 33109 3203 33117 33119
+ 1 33111
= 33112 33121
refl 33110
law 33123
subst 33122 253 5 22105 33124
subst 33113 33114 32458 33120 33125
* 51 25
+ 7307 55
= 33127 33128
spec 26576 5 26577
spec 33129 3203 33130
subst 33108 33110 32458 33126 33131
refl 32977
law 33133
subst 33107 32975 32458 33132 33134
subst 32981 32982 32843 33105 33135
* 32838 1
+ 55 33096
= 33137 33138
spec 7332 32834 7333
spec 33139 32458 33140
subst 32840 32977 32843 33136 33141
subst 32840 32843 32765 32974 33142
* 32835 683
* 32838 3076
= 33145 33137
refl 33144
law 33147
subst 33146 683 32458 32743 33148
* 1 3076
= 32399 33150
= 898 1
+ 32834 51
+ 32837 51
= 33154 1
+ 51 2389
+ 1 33156
+ 5 471
= 33158 8314
spec 34 1 3646
spec 33 51 33160
spec 33159 2389 33161
+ 2389 51
+ 1 33163
+ 12150 51
+ 5 33165
= 33166 8
+ 12150 1
+ 1 12150
= 33168 33169
spec 15 2389 3646
spec 33170 51 33171
refl 33164
law 33173
subst 33167 33163 33156 33172 33174
+ 32837 1
+ 5 33168
= 33176 33177
spec 22 2389 31784
spec 33178 51 33179
subst 33155 33164 33157 33175 33180
subst 33155 33157 32835 33162 33181
s 32834
= 1 33154
+ 32834 0
s 33185
+ 32837 0
s 33187
= 33188 208
add0 32834
law 33190
refl 33186
law 33192
subst 33189 33185 32834 33191 33193
addS 32834 0
law 33195
subst 33155 33186 33183 33194 33196
refl 33153
law 33198
subst 33184 33153 33183 33197 33199
= 898 208
= 801 1
* 9619 1
* 18782 5
= 33204 1
+ 55 493
+ 253 2981
= 33207 1
+ 1 493
+ 5 2981
= 33210 8
refl 33209
law 33212
subst 33211 493 2389 12159 33213
+ 1 2981
= 33207 33215
refl 33206
law 33217
subst 33216 55 1 20406 33218
subst 33208 33209 32834 33214 33219
spec 22112 1 22113
subst 33205 33206 32834 33220 33221
= 801 64
refl 542
law 33224
subst 33223 388 9619 9647 33225
subst 33202 33203 32834 33222 33226
refl 682
law 33228
subst 33201 542 32834 33227 33229
subst 33152 33183 33153 33200 33230
subst 33152 33153 32835 33182 33231
refl 684
law 33233
subst 33151 682 32835 33232 33234
subst 32833 33144 32836 33149 33235
subst 32833 32836 32765 33143 33236
refl 685
law 33238
subst 32832 684 32765 33237 33239
subst 32401 32766 32410 32831 33240
subst 32401 32410 689 32761 33241
gen 33242
gen 33243
gen 33244
gen 33245
mp 694 32398 33246
intro 33247
imp 661 31239
all 33249
imp 33250 89
all 33251
imp 33252 89
imp 219 33253
all 33254
spec 33254 1 3646
mp 107 33256 20611
intro 33257
imp 541 31239
all 33259
imp 33260 89
all 33261
imp 33262 89
imp 617 33263
imp 33254 33264
all 33265
imp 1245 672
all 33267
imp 33268 89
all 33269
imp 33270 89
imp 112 33271
ind 33254
s 14185
* 33274 1
* 274 0
s 33276
= 33275 33277
imp 33278 89
all 33279
imp 33280 89
imp 1245 33281
all 33282
spec 33269 0 3646
mp 33283 33284 20343
intro 33285
intro 33286
mp 33272 33273 33287
spec 30503 5 30504
mp 117 33289 30506
mp 617 33290 3646
mp 219 3646 33291
* 30003 17
s 33293
= 31249 33294
imp 33295 89
all 33296
imp 33297 89
imp 13266 33298
all 33299
imp 33300 89
all 33301
imp 33302 89
* 622 5
= 33304 31430
imp 33305 89
all 33306
imp 33307 89
imp 33308 89
all 33309
* 751 5
= 33311 31441
imp 33312 89
all 33313
imp 33314 89
imp 33315 89
all 33316
imp 33317 89
imp 3043 33318
imp 23662 33319
imp 30001 33320
imp 3665 33321
imp 14175 3572
imp 484 33323
all 33324
* 917 5
s 31466
= 33326 33327
imp 33328 89
all 33329
imp 33330 89
imp 33331 89
all 33332
imp 33333 89
imp 617 33334
imp 13257 33335
imp 33325 33336
imp 3652 33337
all 33338
imp 602 3291
imp 484 33340
all 33341
* 949 5
* 29338 1
s 33344
= 33343 33345
imp 33346 89
all 33347
imp 33348 89
imp 33349 89
all 33350
imp 33351 89
imp 617 33352
imp 613 33353
imp 33342 33354
imp 11817 33355
all 33356
all 33357
spec 638 127 3646
spec 33358 17 33359
spec 33339 17 33360
spec 33322 5 33361
mp 598 33362 3646
mp 609 33363 3646
spec 107 17 3646
mp 13159 33364 33365
mp 970 33366 3646
* 31568 17
s 33368
= 31596 33369
imp 33370 89
all 33371
imp 33372 89
imp 5892 33373
all 33374
imp 33375 89
all 33376
imp 33377 89
= 7 391
imp 33379 89
all 33380
imp 33381 89
* 30256 1
* 30287 17
s 33384
= 33383 33385
imp 33386 89
all 33387
imp 33388 89
imp 33382 33389
all 33390
imp 33391 89
all 33392
imp 33393 89
* 142 33369
+ 33395 17
* 31568 33396
s 33397
= 31596 33398
imp 33399 89
all 33400
imp 33401 89
imp 5892 33402
all 33403
* 17 31430
+ 33405 1
spec 33392 33406 3646
* 949 1
= 33408 5
imp 33409 89
all 33410
imp 33411 89
s 31668
* 31298 33413
* 127 33413
+ 33415 5
* 30003 33416
s 33417
= 1 33398
* 31568 1
s 33420
* 142 33421
+ 33422 1
* 31568 33423
s 33424
* 31570 33421
= 33425 33426
* 30287 1
s 33428
* 5 33429
+ 33430 1
* 30287 33431
s 33432
* 30287 5
s 33434
* 33435 33429
= 33433 33436
all 33437
spec 649 30003 3646
spec 33438 127 33439
spec 33427 5 33440
refl 33418
law 33442
subst 33419 33418 33414 33441 33443
imp 12550 89
* 31570 33369
= 31596 33446
imp 33447 89
all 33448
imp 33449 89
* 30287 249
s 33451
= 33408 33452
imp 33453 89
all 33454
imp 33455 89
* 33452 5
= 33408 33457
imp 33458 89
all 33459
imp 33460 89
imp 33456 33461
= 31522 17
imp 33463 89
all 33464
imp 33465 89
= 31522 69
imp 33467 89
all 33468
imp 33469 89
imp 33466 33470
all 33471
* 208 390
s 33473
spec 504 33474 3646
spec 33472 31298 33475
spec 33462 33413 33476
= 33383 33452
imp 33478 89
all 33479
imp 33480 89
imp 13713 33481
spec 33482 1 3646
spec 224 142 31193
spec 506 142 13267
mp 5892 33485 3646
mp 6733 33484 33486
mp 33445 33487 3646
mp 3084 33483 33488
mp 31600 33477 33489
mp 33450 3646 33490
intro 33491
* 30287 127
s 33493
* 33452 33494
= 33383 33495
imp 33496 89
all 33497
imp 33498 89
subst 5976 1 142 3646 6536
* 391 313
s 33501
* 33502 1
= 33503 5
imp 33504 89
all 33505
imp 33506 89
* 33413 31298
= 1 33446
* 31570 1
* 1 31570
= 33510 33511
spec 66 31298 3646
spec 33512 33413 33513
refl 33414
law 33515
subst 33509 33414 33508 33514 33516
* 29308 1
= 33518 33369
imp 33519 89
all 33520
imp 33521 89
= 33503 33494
imp 33523 89
all 33524
imp 33525 89
* 33494 5
= 33503 33527
imp 33528 89
all 33529
imp 33530 89
imp 33526 33531
* 353 342
s 33533
* 33534 1
= 33535 17
imp 33536 89
all 33537
imp 33538 89
= 33535 69
imp 33540 89
all 33541
imp 33542 89
imp 33539 33543
all 33544
spec 504 29279 3646
spec 33545 33413 33546
spec 33532 31298 33547
* 29279 17
= 33549 33413
spec 33520 17 3646
mp 33550 33551 3646
intro 33552
mp 33522 33548 33553
subst 33507 33508 33414 33517 33554
subst 33499 142 1 33500 33555
mp 33450 3646 33556
intro 33557
mp 33445 33492 33558
intro 33559
dne 33560
subst 33412 33414 33418 33444 33561
intro 33562
gen 33563
mp 33404 33407 33564
intro 33565
mp 33394 3646 33566
intro 33567
gen 33568
mp 33307 3646 33569
intro 33570
dne 33571
mp 33378 3646 33572
intro 33573
gen 33574
mp 33310 33367 33575
intro 33576
dne 33577
mp 33303 3646 33578
intro 33579
gen 33580
mp 33252 33292 33581
intro 33582
dne 33583
intro 33584
intro 33585
gen 33586
mp 33266 33288 33587
mp 33255 33258 33588
intro 33589
intro 33590
gen 33591
gen 33592
mp 681 33248 33593
intro 33594
* 17 21912
+ 33596 5
* 127 33597
s 33598
= 33599 1
* 17 17
* 5 33601
* 1 33602
+ 2634 6883
+ 33603 33604
+ 51 33605
s 587
* 33607 21912
= 1 33608
= 33608 1
+ 51 6883
+ 51 2634
* 33611 33612
+ 51 3203
* 33614 21946
= 33615 1
+ 33603 6883
+ 33612 33617
* 5 32403
+ 33619 3203
+ 21946 33620
= 33621 1
+ 2634 33617
+ 51 33623
+ 12090 33620
+ 51 33625
= 33626 471
+ 33619 1
+ 12090 33628
+ 12090 1
+ 33619 33630
= 33629 33631
+ 3198 8
+ 5 21950
= 33633 33634
all 33635
spec 34 2634 3646
spec 33636 33603 33637
spec 33632 6883 33638
refl 33624
law 33640
subst 33627 33623 33605 33639 33641
+ 21946 1
+ 51 33630
= 33643 33644
spec 8316 2634 8317
spec 33645 33617 33646
subst 33622 33624 33606 33642 33647
* 51 33612
* 6883 33612
+ 33649 33650
* 51 21946
* 3203 21946
+ 33652 33653
= 33654 1
+ 33612 33650
+ 21946 33653
= 33657 33643
= 33653 1
+ 6883 33603
+ 1 3203
= 7250 33661
spec 15 6883 3646
spec 33662 33603 33663
* 6883 2634
+ 32680 33665
* 3203 51
* 3203 12090
+ 33667 33668
= 33669 1
+ 6883 33665
+ 3203 33668
= 33672 7250
= 33668 1
* 1 33601
* 5 33675
* 5 32402
* 17 33677
= 33678 1
* 64 33601
spec 12117 33601 12119
* 59 33601
* 69 32402
* 1 32402
= 33683 33684
refl 33682
law 33686
subst 33685 59 64 9691 33687
= 1 33683
spec 84 33601 12129
subst 33689 33682 33676 33690 33687
subst 33679 33682 33680 33688 33691
subst 33679 33680 33603 33681 33692
* 17 2634
* 5 33694
* 127 12090
* 17 33696
= 33697 70
= 33696 1
* 2634 17
spec 13105 17 13106
* 70 17
* 163 127
= 33703 2389
refl 33702
law 33705
subst 33704 70 2634 12739 33706
= 1 33703
spec 6965 17 13115
subst 33708 33702 33694 33709 33706
subst 33699 33702 33700 33707 33710
subst 33699 33700 33675 33701 33711
refl 33695
law 33713
subst 33698 33694 33675 33712 33714
spec 7215 2634 7216
subst 33674 33695 33676 33715 33716
subst 33674 33676 33603 33693 33717
refl 33671
law 33719
subst 33673 33665 33603 33718 33720
+ 1 33668
= 33669 33722
spec 53 6883 3646
refl 33666
law 33725
subst 33723 32680 6883 33724 33726
subst 33670 33671 33660 33721 33727
* 3203 471
+ 33667 7213
= 33729 33730
* 7225 8
+ 13097 7228
= 33732 33733
all 33734
spec 74 6883 3646
spec 33735 51 33736
spec 33731 2634 33737
subst 33659 33666 33660 33728 33738
subst 33659 33660 33617 33664 33739
refl 33656
law 33741
subst 33658 33650 33617 33740 33742
+ 1 33653
= 33654 33744
= 33652 1
* 51 2634
+ 22216 33747
* 51 12090
+ 22216 33749
= 33750 1
+ 51 33747
+ 51 33749
= 33753 471
spec 56 2634 3646
refl 33752
law 33756
subst 33754 33747 2634 33755 33757
+ 1 33749
= 33750 33759
refl 33748
law 33761
subst 33760 22216 51 22297 33762
subst 33751 33752 33612 33758 33763
* 51 471
+ 22216 55
= 33765 33766
spec 26576 51 26577
spec 33767 2634 33768
subst 33746 33748 33612 33764 33769
refl 33651
law 33771
subst 33745 33649 33612 33770 33772
subst 33655 33656 33618 33743 33773
* 33614 1
+ 55 7213
= 33775 33776
spec 7332 6883 7333
spec 33777 33612 33778
subst 33616 33651 33618 33774 33779
subst 33616 33618 33606 33648 33780
* 33611 640
* 33614 21912
= 33783 33775
= 21912 1
+ 2634 51
+ 1 12090
= 33630 33787
spec 15 2634 3646
spec 33788 51 33789
s 2634
= 1 21949
= 21949 1
+ 2634 0
s 33794
= 21966 208
add0 2634
law 33797
refl 33795
law 33799
subst 33796 33794 2634 33798 33800
addS 2634 0
law 33802
subst 33793 33795 33791 33801 33803
refl 33786
law 33805
subst 33792 33786 33791 33804 33806
= 21912 208
refl 640
law 33809
subst 33808 70 2634 12739 33810
subst 33785 33791 33786 33807 33811
subst 33785 33786 33612 33790 33812
refl 33782
law 33814
subst 33784 640 33612 33813 33815
* 1 21912
= 33608 33817
= 33607 1
+ 6883 51
spec 33662 51 33663
s 6883
+ 3203 51
= 1 33823
= 33823 1
+ 6883 0
s 33826
+ 3203 0
s 33828
= 33829 208
add0 6883
law 33831
refl 33827
law 33833
subst 33830 33826 6883 33832 33834
addS 6883 0
law 33836
subst 33825 33827 33822 33835 33837
refl 33820
law 33839
subst 33824 33820 33822 33838 33840
= 33607 208
refl 645
law 33843
subst 33842 69 6883 7093 33844
subst 33819 33822 33820 33841 33845
subst 33819 33820 33611 33821 33846
refl 646
law 33848
subst 33818 645 33611 33847 33849
subst 33610 33782 33613 33816 33850
subst 33610 33613 33606 33781 33851
subst 33609 646 33606 33852 33849
+ 33605 51
+ 12090 3203
+ 33619 33855
+ 33856 51
= 33857 1
+ 51 33604
+ 33603 33859
+ 33619 471
+ 51 33628
= 33861 33862
* 17 32423
+ 33864 8
+ 33864 1
+ 5 33866
= 33865 33867
all 33868
spec 34 33603 3646
spec 33869 51 33870
spec 33863 33604 33871
+ 33604 51
+ 33603 33873
+ 33855 51
+ 33619 33875
= 33876 33628
= 33875 1
+ 2634 33611
+ 12090 471
= 33880 33644
spec 33636 51 33637
spec 33881 6883 33882
+ 2634 33820
+ 12090 33823
= 33885 33630
refl 33884
law 33887
subst 33886 33820 33611 33821 33888
+ 33855 1
+ 12090 7250
= 33890 33891
+ 3198 5
+ 33893 1
= 33894 33633
all 33895
spec 23 2634 3646
spec 33896 6883 33897
spec 33892 51 33898
subst 33878 33884 33879 33889 33899
subst 33878 33879 33859 33883 33900
refl 33874
law 33902
subst 33877 33873 33859 33901 33903
+ 33856 1
+ 33619 33890
= 33905 33906
+ 33864 5
+ 33908 1
= 33909 33865
all 33910
spec 23 33603 3646
spec 33911 33604 33912
spec 33907 51 33913
subst 33858 33874 33860 33904 33914
subst 33858 33860 33606 33872 33915
s 33605
= 1 33857
+ 33605 0
s 33919
+ 33856 0
s 33921
= 33922 208
add0 33605
law 33924
refl 33920
law 33926
subst 33923 33919 33605 33925 33927
addS 33605 0
law 33929
subst 33858 33920 33917 33928 33930
refl 33854
law 33932
subst 33918 33854 33917 33931 33933
= 33599 208
= 33598 1
* 1 6883
+ 33937 5
+ 1 33938
* 17 33939
+ 12106 17
+ 5 33941
* 127 33942
= 33943 1
* 17 33938
+ 70 33945
* 127 33941
+ 163 33947
= 33948 1
+ 2634 33945
+ 12090 33947
= 33951 33630
= 33947 1
* 17 33937
+ 33954 69
* 127 12106
+ 33956 587
= 33957 1
+ 33603 69
+ 33619 587
= 33960 33628
refl 33959
law 33962
subst 33961 69 6883 7093 33963
+ 1 587
= 33957 33965
= 33956 1
* 17 6883
* 1 33968
* 5 33032
= 33970 59
= 33032 1
* 6883 17
spec 7215 17 7216
* 69 17
= 33038 2389
refl 33975
law 33977
subst 33976 69 6883 7093 33978
= 1 33038
spec 7266 17 7267
subst 33980 33975 33968 33981 33978
subst 33972 33975 33973 33979 33982
subst 33972 33973 33602 33974 33983
refl 33969
law 33985
subst 33971 33968 33602 33984 33986
* 2634 6883
spec 13105 6883 13106
* 70 6883
* 163 3203
= 33991 12109
refl 33990
law 33993
subst 33992 70 2634 12739 33994
= 1 33991
spec 6965 6883 13115
subst 33996 33990 33954 33997 33994
subst 33967 33990 33988 33995 33998
subst 33967 33988 33969 33989 33999
subst 33967 33969 33603 33987 34000
refl 33955
law 34002
subst 33966 33954 33603 34001 34003
subst 33958 33959 33617 33964 34004
+ 12106 1
* 127 34006
+ 33956 493
= 34007 34008
spec 32596 33937 32597
spec 34009 5 34010
subst 33953 33955 33617 34005 34011
refl 33950
law 34013
subst 33952 33945 33617 34012 34014
+ 1 33947
= 33948 34016
refl 33946
law 34018
subst 34017 70 2634 12739 34019
subst 33949 33950 33623 34015 34020
spec 32596 1 32597
spec 27060 33938 34022
subst 33944 33946 33623 34021 34023
subst 33944 33623 33605 33639 34024
= 33598 493
= 33597 1
+ 33938 1
+ 33941 5
= 34029 1
+ 33937 13
+ 12106 8
+ 5 34006
= 34032 34033
* 17 7225
+ 34035 8
+ 34035 1
+ 5 34037
= 34036 34038
all 34039
spec 34 33937 3646
spec 34040 1 34041
spec 34034 5 34042
+ 33937 8
+ 12106 18
= 34045 34006
refl 34044
law 34047
subst 34046 8 13 15719 34048
+ 33941 1
+ 12106 25
= 34050 34051
+ 34035 5
+ 34053 1
= 34054 34036
all 34055
spec 23 33937 3646
spec 34056 5 34057
spec 34052 1 34058
subst 34030 34044 34031 34049 34059
subst 34030 34031 33939 34043 34060
= 33597 13
= 33596 1
* 5 33612
* 17 21946
= 34065 1
+ 5 33937
spec 13784 33937 13785
* 5 2634
+ 24244 34069
* 17 12090
+ 12652 34071
= 34072 1
+ 5 34069
+ 17 34071
= 34075 25
= 34071 1
* 64 17
spec 12117 17 12119
* 59 17
* 69 127
= 34081 2389
refl 34080
law 34083
subst 34082 59 64 9691 34084
= 1 34081
spec 84 17 12129
subst 34086 34080 34069 34087 34084
subst 34077 34080 34078 34085 34088
subst 34077 34078 33937 34079 34089
refl 34074
law 34091
subst 34076 34069 33937 34090 34092
+ 1 34071
= 34072 34094
refl 34070
law 34096
subst 34095 24244 5 18504 34097
subst 34073 34074 34067 34093 34098
spec 31859 2634 31860
subst 34066 34070 34067 34099 34100
subst 34066 34067 33938 34068 34101
= 33596 70
refl 641
law 34104
subst 34103 640 33612 33813 34105
subst 34063 34064 33938 34102 34106
refl 642
law 34108
subst 34062 641 33938 34107 34109
subst 34027 34028 33939 34061 34110
refl 643
law 34112
subst 34026 642 33939 34111 34113
subst 33936 33940 33605 34025 34114
refl 644
law 34116
subst 33935 643 33605 34115 34117
subst 33600 33917 33854 33934 34118
subst 33600 33854 33606 33916 34119
subst 33600 33606 646 33853 34120
gen 34121
gen 34122
gen 34123
mp 650 33595 34124
intro 34125
* 21334 5
* 29279 1
s 34128
= 34127 34129
imp 34130 89
all 34131
imp 34132 89
imp 34133 89
all 34134
imp 34135 89
= 58 249
imp 34137 89
all 34138
spec 30000 208 3646
spec 475 1 3646
mp 475 34140 34141
spec 13274 127 13283
+ 208 5
= 34144 17
spec 659 5 3646
+ 6 17
= 34147 1
+ 51 13
+ 183 5
= 1 34150
= 34150 1
+ 9584 5
= 34153 1
+ 51 18
= 34155 471
refl 8314
law 34157
subst 34156 8 13 15719 34158
+ 9584 1
+ 51 25
= 34160 34161
spec 8316 5 8317
spec 34162 1 34163
subst 34154 8314 34149 34159 34164
= 34150 13
= 183 1
spec 13784 51 13785
= 1 9589
= 9589 1
= 9598 208
refl 20508
law 34172
subst 34171 14872 5 14874 34173
addS 5 0
law 34175
subst 34170 20508 6 34174 34176
refl 20503
law 34178
subst 34169 20503 6 34177 34179
subst 34167 20503 7328 34168 34180
refl 7
law 34182
subst 34166 6 7328 34181 34183
subst 34152 8313 34149 34165 34184
subst 34151 7 34149 34185 34183
+ 471 5
spec 8316 1 8317
spec 8315 5 34188
= 34147 42
refl 34144
law 34191
subst 34190 208 471 20528 34192
subst 34148 34187 34149 34189 34193
subst 34148 34149 7 34186 34194
subst 34148 7 17 3646 34195
mp 34145 34146 34196
intro 34197
mp 661 34143 34198
mp 1785 34199 3646
mp 3043 34142 34200
* 30138 5
s 33518
= 34202 34203
imp 34204 89
all 34205
imp 34206 89
imp 34207 89
all 34208
imp 34209 89
* 21334 1
* 21333 21333
* 21333 34212
s 34213
= 34211 34214
imp 34215 89
all 34216
= 471 21333
imp 34218 89
all 34219
imp 34220 89
spec 585 618 3646
spec 24555 249 24556
mp 14119 34223 24558
mp 3652 34224 3646
mp 34221 34222 34225
* 311 313
s 34227
* 34228 5
s 33503
= 34229 34230
imp 34231 89
all 34232
imp 34233 89
imp 34234 89
all 34235
imp 34236 89
* 350 30137
* 5361 34238
+ 34239 5
* 30138 34240
= 34241 34203
imp 34242 89
all 34243
imp 34244 89
* 388 21333
* 3634 34246
+ 34247 1
spec 34235 34248 3646
* 21334 34248
* 29279 34247
s 34251
= 34250 34252
spec 34243 34247 3646
= 34241 1
* 21334 34247
+ 34256 34211
* 30138 34239
+ 34258 34202
= 34259 1
+ 34256 34214
* 30137 30137
* 30137 34262
s 34263
+ 34258 34264
= 34265 1
* 750 34247
s 34267
+ 34256 34268
* 29217 34239
s 34270
+ 34258 34271
= 34272 1
+ 21334 750
* 34274 34247
s 34275
+ 30138 29217
* 34277 34239
s 34278
* 1 34239
s 34280
= 34279 34281
= 1 29308
= 29308 1
+ 388 183
* 34285 390
s 34286
+ 350 388
* 34288 352
s 34289
= 34290 1
+ 21333 750
s 34292
= 1 34277
+ 30138 1
+ 30137 1
s 34296
= 34295 34297
spec 11 21333 3646
spec 34298 750 34299
refl 34274
law 34301
subst 34294 34274 34293 34300 34302
= 34290 208
* 34288 1
+ 804 542
= 34305 34306
+ 311 5
* 34308 1
+ 24683 59
= 34309 34310
all 34311
spec 80 388 3646
spec 34312 183 34313
spec 34307 390 34314
refl 34287
law 34316
subst 34304 34286 34292 34315 34317
subst 34291 34293 34274 34303 34318
s 9087
= 29308 34320
s 1470
= 1 34288
addS 388 17
law 34324
refl 34285
law 34326
subst 34323 34285 34322 34325 34327
= 311 208
+ 350 127
= 1 34330
refl 1470
law 34332
subst 34331 1470 142 3646 34333
refl 350
law 34335
subst 34329 142 1470 34334 34336
subst 31986 34322 34285 34328 34337
refl 29279
law 34339
subst 34321 350 34285 34338 34340
subst 34284 34287 34274 34319 34341
subst 34283 29279 34274 34342 34340
refl 34276
law 34344
subst 34282 34274 29279 34343 34345
+ 34256 34267
s 34347
+ 34258 34270
s 34349
= 34350 208
= 1 34278
* 34277 1
* 30138 1
* 29217 1
+ 34354 34355
= 34353 34356
+ 34228 5
* 34358 1
* 34228 1
+ 34360 59
= 34359 34361
all 34362
spec 80 21334 3646
spec 34363 750 34364
spec 34357 34247 34365
refl 34275
law 34367
subst 34352 34275 34347 34366 34368
refl 34348
law 34370
subst 34351 34347 34275 34369 34371
addS 34256 34267
law 34373
subst 34273 34348 34276 34372 34374
subst 34273 34276 34252 34346 34375
+ 34258 208
= 34265 34377
= 1 34270
= 34270 1
* 183 3634
* 390 34246
* 34381 34382
* 352 34238
* 1 34384
= 34385 34263
* 388 5361
= 1 34387
= 34387 1
* 388 288
* 350 28960
= 34391 804
refl 34390
law 34393
subst 34392 288 390 3646 34394
+ 12106 12090
+ 6883 34396
+ 5 34397
= 1 34391
= 34391 1
+ 5 6883
* 9619 34401
* 18782 32405
= 34403 1
+ 34401 34396
+ 32405 1
+ 17 7250
= 34406 34407
spec 31743 6883 31744
spec 34408 34396 34409
* 51 34401
* 127 34401
+ 34411 34412
* 51 32405
* 142 32405
+ 34414 34415
= 34416 1
+ 34401 34412
+ 32405 34415
= 34419 34406
= 34415 1
+ 12090 12106
spec 21952 12106 21953
* 127 6883
+ 163 34424
* 142 3203
+ 161 34426
= 34427 1
+ 12090 34424
+ 3198 34426
= 34430 21950
= 34426 1
* 5 587
* 17 3075
= 34434 70
refl 34433
law 34436
subst 34435 587 3203 12145 34437
* 12090 17
spec 12180 17 12181
* 163 17
* 161 127
= 34442 2389
refl 34441
law 34444
subst 34443 163 12090 17971 34445
= 1 34442
spec 17977 17 17978
subst 34447 34441 34424 34448 34445
subst 34432 34441 34439 34446 34449
subst 34432 34439 34433 34440 34450
subst 34432 34433 12106 34438 34451
refl 34429
law 34453
subst 34431 34424 12106 34452 34454
+ 1 34426
= 34427 34456
refl 34425
law 34458
subst 34457 163 12090 17971 34459
subst 34428 34429 34422 34455 34460
* 142 25
+ 161 2215
= 34462 34463
* 249 8
+ 2949 2560
= 34465 34466
all 34467
spec 74 127 3646
spec 34468 5 34469
spec 34464 6883 34470
subst 34421 34425 34422 34461 34471
subst 34421 34422 34396 34423 34472
refl 34418
law 34474
subst 34420 34412 34396 34473 34475
+ 1 34415
= 34416 34477
= 34414 1
* 51 6883
+ 253 34480
+ 7307 33109
= 34482 1
+ 5 34480
+ 17 33109
= 34485 25
spec 56 6883 3646
refl 34484
law 34488
subst 34486 34480 6883 34487 34489
+ 1 33109
= 34482 34491
refl 34481
law 34493
subst 34492 253 5 22105 34494
subst 34483 34484 34401 34490 34495
spec 33129 6883 33130
subst 34479 34481 34401 34496 34497
refl 34413
law 34499
subst 34478 34411 34401 34498 34500
subst 34417 34418 34405 34476 34501
spec 22112 34401 22113
subst 34404 34413 34405 34502 34503
subst 34404 34405 34398 34410 34504
* 9619 288
* 18782 28960
= 34507 22110
= 28960 1
* 9584 5
* 9619 17
= 34511 1
+ 253 69
+ 7307 587
= 34514 1
+ 5 69
+ 17 587
= 34517 25
refl 34516
law 34519
subst 34518 69 6883 7093 34520
= 34514 33965
refl 34513
law 34523
subst 34522 253 5 22105 34524
subst 34515 34516 34401 34521 34525
= 33203 33206
spec 7332 17 7333
spec 34527 5 34528
subst 34512 34513 34401 34526 34529
= 28960 2634
refl 288
law 34532
subst 34531 183 9584 9613 34533
subst 34509 34510 34401 34530 34534
refl 34506
law 34536
subst 34508 288 34401 34535 34537
* 1 28960
= 34391 34539
subst 34540 388 9619 9647 34394
subst 34400 34506 34402 34538 34541
subst 34400 34402 34398 34505 34542
subst 34399 34390 34398 34543 34394
* 9584 22088
+ 17 3198
* 9619 34546
= 34547 1
+ 6883 12106
+ 22088 34549
+ 3203 34035
+ 34546 34551
= 34552 1
+ 12090 34549
+ 5 34554
+ 3198 34551
+ 17 34556
= 34557 25
= 34556 1
+ 6883 34422
+ 3198 34035
+ 3203 34561
= 34562 7250
refl 34560
law 34564
subst 34563 34422 34396 34423 34565
+ 3198 7250
+ 3203 21950
= 34567 34568
+ 2135 8
+ 2135 1
+ 5 34571
= 34570 34572
all 34573
spec 34 12090 3646
spec 34574 6883 34575
spec 34569 12106 34576
subst 34559 34560 34397 34566 34577
refl 34555
law 34579
subst 34558 34554 34397 34578 34580
+ 34546 1
+ 17 21950
= 34582 34583
spec 31743 12090 31744
spec 34584 34549 34585
subst 34553 34555 34398 34581 34586
* 51 22088
* 17 22088
+ 34588 34589
* 51 34546
* 127 34546
+ 34591 34592
= 34593 1
+ 22088 34589
+ 34546 34592
= 34596 34582
= 34592 1
+ 69 34071
* 127 3198
+ 587 34600
= 34601 1
+ 6883 34071
+ 3203 34600
= 34604 7250
= 34600 1
* 6883 127
spec 7215 127 7216
* 587 142
= 34609 12142
refl 34081
law 34611
subst 34610 69 6883 7093 34612
= 1 34609
spec 7266 127 7267
subst 34614 34081 34071 34615 34612
subst 34606 34081 34607 34613 34616
subst 34606 34607 12106 34608 34617
refl 34603
law 34619
subst 34605 34071 12106 34618 34620
+ 1 34600
= 34601 34622
refl 34599
law 34624
subst 34623 69 6883 7093 34625
subst 34602 34603 34549 34621 34626
* 127 25
+ 587 493
= 34628 34629
spec 32596 5 32597
spec 34630 12090 34631
subst 34598 34599 34549 34627 34632
refl 34595
law 34634
subst 34597 34589 34549 34633 34635
+ 1 34592
= 34593 34637
= 34591 1
+ 253 33749
* 51 3198
+ 7307 34641
= 34642 1
+ 5 33749
+ 17 34641
= 34645 25
spec 56 12090 3646
refl 34644
law 34648
subst 34646 33749 12090 34647 34649
+ 1 34641
= 34642 34651
refl 34640
law 34653
subst 34652 253 5 22105 34654
subst 34643 34644 22088 34650 34655
spec 33129 12090 33130
subst 34639 34640 22088 34656 34657
refl 34590
law 34659
subst 34638 34588 22088 34658 34660
subst 34594 34595 34550 34636 34661
spec 34527 22088 34528
subst 34548 34590 34550 34662 34663
subst 34548 34550 34398 34587 34664
* 9584 3634
* 9619 5361
= 34667 33203
refl 34666
law 34669
subst 34668 3634 22088 22120 34670
* 1 5361
= 34387 34672
refl 34381
law 34674
subst 34673 183 9584 9613 34675
subst 34389 34666 34545 34671 34676
subst 34389 34545 34398 34665 34677
subst 34389 34398 34390 34544 34678
subst 34389 34390 21333 34395 34679
subst 34388 34381 21333 34680 34675
* 30137 1
= 34682 34263
= 1 34384
= 34384 1
* 390 388
* 34686 21333
* 352 350
* 34688 30137
* 1 30137
= 34689 34690
spec 9231 388 9232
refl 34687
law 34693
subst 34691 34686 21333 34692 34694
= 1 34689
* 34688 1
* 352 804
= 34697 34698
spec 9244 388 9245
spec 34699 21333 34700
subst 34696 34687 34382 34701 34694
subst 34685 34687 34212 34695 34702
refl 34382
law 34704
subst 34684 34382 34212 34703 34705
refl 34213
law 34707
subst 34683 34212 34382 34706 34708
subst 34386 21333 34381 34681 34709
* 5361 1
* 29217 34711
* 34387 3345
= 34712 34713
* 29263 59
* 801 5366
= 34715 34716
all 34717
* 19381 59
* 1391 70
= 34719 34720
all 34721
all 34722
spec 593 183 3646
spec 34723 390 34724
spec 34718 3634 34725
spec 34714 34246 34726
subst 34380 34383 34213 34710 34727
refl 34267
law 34729
subst 34379 34267 34213 34728 34730
refl 34261
law 34732
subst 34378 34213 34267 34731 34733
subst 34266 34269 34252 34376 34734
+ 34258 1
= 34259 34736
refl 34257
law 34738
subst 34737 34211 34214 3646 34739
subst 34260 34261 34252 34735 34740
+ 34239 1
* 30138 34742
+ 34258 34354
= 34743 34744
* 34228 8
+ 34229 34360
= 34746 34747
all 34748
spec 74 21334 3646
spec 34749 34247 34750
spec 34745 1 34751
subst 34255 34257 34252 34741 34752
mp 34253 34254 34753
intro 34754
mp 34245 34249 34755
intro 34756
mp 34237 3646 34757
intro 34758
gen 34759
mp 34217 34226 34760
intro 34761
dne 34762
mp 34210 3646 34763
intro 34764
gen 34765
mp 34139 34201 34766
intro 34767
dne 34768
mp 34136 3646 34769
intro 34770
gen 34771
mp 616 3646 34772
intro 34773
dne 34774
intro 34775
intro 34776
intro 34777
intro 34778
gen 34779
gen 34780
gen 34781
gen 34782
mp 639 34126 34783
intro 34784
* 3075 69
= 34786 1
* 127 83
* 127 69
* 142 34789
= 34790 1
* 127 12116
* 161 163
= 1 34793
spec 17977 70 17978
refl 589
law 34796
subst 34794 589 34792 34795 34797
= 34790 2215
= 34789 1
* 17 163
= 1 34801
= 34801 1
= 34801 70
refl 12116
law 34805
subst 34804 70 2634 12739 34806
subst 34803 34069 33937 34090 34807
subst 34802 12116 33937 34808 34806
* 17 64
= 34424 1
= 34433 59
refl 3442
law 34813
subst 34812 69 6883 7093 34814
* 2634 5
spec 13105 5 13106
* 70 5
= 34441 2634
refl 34818
law 34820
subst 34819 70 2634 12739 34821
= 1 34441
spec 6965 5 13115
subst 34823 34818 34810 34824 34821
subst 34811 34818 34816 34822 34825
subst 34811 34816 3442 34817 34826
subst 34811 3442 33937 34815 34827
= 34789 493
refl 83
law 34830
subst 34829 59 64 9691 34831
subst 34800 34810 33937 34828 34832
subst 34800 33937 12116 34809 34833
refl 34788
law 34835
subst 34799 83 12116 34834 34836
subst 34791 34792 589 34798 34837
spec 33046 59 33047
subst 34787 34788 589 34838 34839
gen 34840
gen 34841
gen 34842
gen 34843
mp 594 34785 34844
intro 34845
* 17 33601
s 34847
= 1418 34848
imp 34849 89
all 34850
imp 34851 89
s 59
* 6 34853
= 34854 580
spec 34850 34853 3646
s 64
* 208 34857
* 1 1
* 1 34859
s 34860
= 34858 34861
* 6 5
s 34863
* 21563 34864
= 34865 1
+ 34859 34860
+ 34859 34867
+ 34859 34868
+ 1 34869
+ 1 34870
+ 1 34871
+ 51 34872
+ 51 34873
* 208 208
* 208 34875
s 34876
* 6 6
* 6 34878
s 34879
= 1 34880
= 34880 1
+ 34873 51
+ 578 579
+ 578 34884
+ 578 34885
+ 5 34886
+ 5 34887
+ 5 34888
+ 51 34889
+ 34890 51
= 34891 1
+ 34872 51
+ 51 34893
+ 34889 51
+ 51 34895
= 34896 471
= 34895 1
+ 51 34871
+ 1 34899
spec 33159 34871 33161
+ 34871 51
+ 1 34902
+ 34888 51
+ 5 34904
= 34905 8
= 34904 1
+ 51 34870
+ 1 34908
spec 33159 34870 33161
+ 34870 51
+ 1 34911
+ 34887 51
+ 5 34913
= 34914 8
= 34913 1
+ 51 34869
+ 1 34917
spec 33159 34869 33161
+ 34869 51
+ 1 34920
+ 34886 51
+ 5 34922
= 34923 8
= 34922 1
+ 51 34868
+ 34859 34926
+ 578 471
+ 578 1
+ 51 34929
= 34928 34930
+ 33601 8
+ 33601 1
+ 5 34933
= 34932 34934
all 34935
spec 34 34859 3646
spec 34936 51 34937
spec 34931 34868 34938
+ 34868 51
+ 34859 34940
+ 34885 51
+ 578 34942
= 34943 34929
= 34942 1
+ 51 34867
+ 34859 34946
spec 34931 34867 34938
+ 34867 51
+ 34859 34949
+ 34884 51
+ 578 34951
= 34952 34929
= 34951 1
+ 51 34860
+ 34859 34955
spec 34931 34860 34938
+ 34860 51
+ 34859 34958
+ 579 51
+ 578 34960
= 34961 34929
+ 579 1
+ 1 579
= 34963 34964
spec 15 34860 3646
spec 34965 51 34966
refl 34959
law 34968
subst 34962 34958 34955 34967 34969
+ 34884 1
+ 578 34963
= 34971 34972
+ 33601 5
+ 34974 1
= 34975 34932
all 34976
spec 23 34859 3646
spec 34977 34860 34978
spec 34973 51 34979
subst 34954 34959 34956 34970 34980
subst 34954 34956 34946 34957 34981
refl 34950
law 34983
subst 34953 34949 34946 34982 34984
+ 34885 1
+ 578 34971
= 34986 34987
spec 34977 34867 34978
spec 34988 51 34989
subst 34945 34950 34947 34985 34990
subst 34945 34947 34926 34948 34991
refl 34941
law 34993
subst 34944 34940 34926 34992 34994
+ 34886 1
+ 578 34986
= 34996 34997
spec 34977 34868 34978
spec 34998 51 34999
subst 34925 34941 34927 34995 35000
subst 34925 34927 34917 34939 35001
refl 34921
law 35003
subst 34924 34920 34917 35002 35004
+ 34887 1
+ 5 34996
= 35006 35007
spec 22 34869 31784
spec 35008 51 35009
subst 34916 34921 34918 35005 35010
subst 34916 34918 34908 34919 35011
refl 34912
law 35013
subst 34915 34911 34908 35012 35014
+ 34888 1
+ 5 35006
= 35016 35017
spec 22 34870 31784
spec 35018 51 35019
subst 34907 34912 34909 35015 35020
subst 34907 34909 34899 34910 35021
refl 34903
law 35023
subst 34906 34902 34899 35022 35024
+ 34889 1
+ 5 35016
= 35026 35027
spec 22 34871 31784
spec 35028 51 35029
subst 34898 34903 34900 35025 35030
subst 34898 34900 34873 34901 35031
refl 34894
law 35033
subst 34897 34893 34873 35032 35034
+ 34890 1
+ 51 35026
= 35036 35037
spec 8316 34872 8317
spec 35038 51 35039
subst 34892 34894 34874 35035 35040
s 34873
= 1 34891
+ 34873 0
s 35044
+ 34890 0
s 35046
= 35047 208
add0 34873
law 35049
refl 35045
law 35051
subst 35048 35044 34873 35050 35052
addS 34873 0
law 35054
subst 34892 35045 35042 35053 35055
refl 34883
law 35057
subst 35043 34883 35042 35056 35058
= 34880 208
= 34879 1
+ 1 34859
+ 1 35062
+ 51 35063
* 471 35064
+ 5 578
+ 5 35066
+ 51 35067
* 7328 35068
= 35069 1
+ 1 34868
+ 35064 35071
+ 5 34885
+ 35068 35073
= 35074 1
+ 35063 35071
+ 51 35076
+ 35067 35073
+ 51 35078
= 35079 471
= 35078 1
+ 35062 35071
+ 1 35082
+ 35066 35073
+ 5 35084
= 35085 8
= 35084 1
+ 34859 35071
+ 1 35088
+ 578 35073
+ 5 35090
= 35091 8
+ 578 8
+ 5 34929
= 35093 35094
spec 34936 1 34937
spec 35095 34868 35096
refl 35089
law 35098
subst 35092 35088 34870 35097 35099
+ 35066 1
= 35101 35094
spec 22 34859 31784
spec 35102 35071 35103
subst 35087 35089 34871 35100 35104
refl 35083
law 35106
subst 35086 35082 34871 35105 35107
+ 35067 1
+ 5 35101
= 35109 35110
spec 22 35062 31784
spec 35111 35071 35112
subst 35081 35083 34872 35108 35113
refl 35077
law 35115
subst 35080 35076 34872 35114 35116
+ 35068 1
+ 51 35109
= 35118 35119
spec 8316 35063 8317
spec 35120 35071 35121
subst 35075 35077 34873 35117 35122
* 51 35064
* 1 35064
+ 35124 35125
* 51 35068
* 5 35068
+ 35127 35128
= 35129 1
+ 35064 35125
+ 35068 35128
= 35132 35118
= 35128 1
* 1 35063
+ 52 35135
* 5 35067
+ 24244 35137
= 35138 1
+ 1 35135
+ 5 35137
= 35141 8
= 35137 1
* 1 35062
+ 34859 35144
* 5 35066
+ 578 35146
= 35147 34929
* 5 8
+ 578 59
= 35149 35150
spec 73 1 31880
spec 35151 34859 35152
refl 35145
law 35154
subst 35148 35144 34867 35153 35155
spec 35151 35062 35152
subst 35143 35145 34868 35156 35157
refl 35140
law 35159
subst 35142 35135 34868 35158 35160
+ 1 35137
= 35138 35162
refl 35136
law 35164
subst 35163 52 1 24247 35165
subst 35139 35140 35071 35161 35166
spec 31894 35063 31895
subst 35134 35136 35071 35167 35168
refl 35131
law 35170
subst 35133 35125 35071 35169 35171
+ 1 35128
= 35129 35173
= 35127 1
* 51 35063
+ 22216 35176
* 51 35067
+ 22216 35178
= 35179 1
+ 51 35176
+ 51 35178
= 35182 471
= 35178 1
* 51 35062
+ 55 35185
* 51 35066
+ 253 35187
= 35188 1
+ 1 35185
+ 5 35187
= 35191 8
= 35187 1
* 51 34859
+ 55 35194
* 51 578
+ 253 35196
= 35197 1
+ 1 35194
+ 5 35196
= 35200 8
spec 56 34859 3646
refl 35199
law 35203
subst 35201 35194 34859 35202 35204
+ 1 35196
= 35197 35206
refl 35195
law 35208
subst 35207 55 1 20406 35209
subst 35198 35199 35062 35205 35210
spec 26576 1 26577
spec 26575 34859 35212
subst 35193 35195 35062 35211 35213
refl 35190
law 35215
subst 35192 35185 35062 35214 35216
+ 1 35187
= 35188 35218
refl 35186
law 35220
subst 35219 55 1 20406 35221
subst 35189 35190 35063 35217 35222
spec 26575 35062 35212
subst 35184 35186 35063 35223 35224
refl 35181
law 35226
subst 35183 35176 35063 35225 35227
+ 1 35178
= 35179 35229
refl 35177
law 35231
subst 35230 22216 51 22297 35232
subst 35180 35181 35064 35228 35233
spec 33767 35063 33768
subst 35175 35177 35064 35234 35235
refl 35126
law 35237
subst 35174 35124 35064 35236 35238
subst 35130 35131 35072 35172 35239
spec 7332 1 7333
spec 7331 35064 35241
subst 35070 35126 35072 35240 35242
subst 35070 35072 34873 35123 35243
* 471 34875
* 7328 34878
= 35246 7329
= 34878 1
* 471 471
* 7328 7328
= 35250 1
+ 471 35062
spec 8315 35062 34188
* 1 471
+ 33765 35254
* 51 7328
* 5 7328
+ 35256 35257
= 35258 1
+ 471 35254
+ 7328 35257
= 35261 8313
= 35257 1
+ 52 34859
+ 24244 578
+ 1 578
= 35265 35266
refl 35264
law 35268
subst 35267 52 1 24247 35269
spec 31894 1 31895
subst 35263 35264 35062 35270 35271
refl 35260
law 35273
subst 35262 35254 35062 35272 35274
+ 1 35257
= 35258 35276
= 35256 1
+ 22216 253
= 35279 1
+ 51 55
+ 51 253
= 35282 471
refl 35281
law 35284
subst 35283 55 1 20406 35285
+ 1 253
= 35279 35287
refl 33766
law 35289
subst 35288 22216 51 22297 35290
subst 35280 35281 471 35286 35291
spec 33767 1 33768
subst 35278 33766 471 35292 35293
refl 35255
law 35295
subst 35277 33765 471 35294 35296
subst 35259 35260 35252 35275 35297
spec 7331 471 35241
subst 35251 35255 35252 35298 35299
subst 35251 35252 35064 35253 35300
* 471 208
* 7328 6
= 35303 7329
refl 35302
law 35305
subst 35304 208 471 20528 35306
* 1 6
= 34878 35308
refl 34875
law 35310
subst 35309 208 471 20528 35311
subst 35248 35302 35249 35307 35312
subst 35248 35249 35064 35301 35313
refl 35245
law 35315
subst 35247 34875 35064 35314 35316
* 1 34878
= 34879 35318
refl 34876
law 35320
subst 35319 208 471 20528 35321
subst 35061 35245 35065 35317 35322
subst 35061 35065 34873 35244 35323
refl 34877
law 35325
subst 35060 34876 34873 35324 35326
subst 34882 35042 34883 35059 35327
subst 34882 34883 34874 35041 35328
subst 34881 34877 34874 35329 35326
+ 51 471
+ 51 35062
* 35331 35332
+ 51 7328
+ 51 35066
* 35334 35335
= 35336 1
+ 1 35071
+ 51 35338
+ 35332 35339
+ 5 35073
+ 51 35341
+ 35335 35342
= 35343 1
+ 35062 35339
+ 51 35345
+ 35066 35342
+ 51 35347
= 35348 471
= 35347 1
+ 34859 35339
+ 1 35351
+ 578 35342
+ 5 35353
= 35354 8
= 35353 1
+ 34859 35338
+ 51 35357
+ 578 35341
+ 51 35359
= 35360 471
= 35359 1
spec 35095 35071 35096
subst 35362 35089 34871 35100 35363
refl 35358
law 35365
subst 35361 35357 34871 35364 35366
spec 34931 35338 34938
subst 35356 35358 34899 35367 35368
refl 35352
law 35370
subst 35355 35351 34899 35369 35371
spec 35102 35339 35103
subst 35350 35352 34900 35372 35373
subst 35350 34900 34873 34901 35374
refl 35346
law 35376
subst 35349 35345 34873 35375 35377
+ 35335 1
+ 51 35101
= 35379 35380
spec 8316 35062 8317
spec 35381 35339 35382
subst 35344 35346 34874 35378 35383
* 51 35332
* 471 35332
+ 35385 35386
* 51 35335
* 7328 35335
+ 35388 35389
= 35390 1
+ 35332 35386
+ 35335 35389
= 35393 35379
= 35389 1
+ 1 34867
+ 35332 35396
+ 5 34884
+ 35335 35398
= 35399 1
+ 35062 35396
+ 51 35401
+ 35066 35398
+ 51 35403
= 35404 471
= 35403 1
+ 34859 35396
+ 1 35407
+ 578 35398
+ 5 35409
= 35410 8
spec 35095 34867 35096
refl 35408
law 35413
subst 35411 35407 35071 35412 35414
spec 35102 35396 35103
subst 35406 35408 35338 35415 35416
refl 35402
law 35418
subst 35405 35401 35338 35417 35419
spec 35381 35396 35382
subst 35400 35402 35339 35420 35421
* 1 35332
+ 35385 35423
* 5 35335
+ 35388 35425
= 35426 1
+ 35332 35423
+ 35335 35425
= 35429 35379
= 35425 1
+ 52 35144
+ 24244 35146
= 35433 1
+ 1 35144
+ 5 35146
= 35436 8
refl 35435
law 35438
subst 35437 35144 34867 35153 35439
+ 1 35146
= 35433 35441
refl 35432
law 35443
subst 35442 52 1 24247 35444
subst 35434 35435 35396 35440 35445
spec 31894 35062 31895
subst 35431 35432 35396 35446 35447
refl 35428
law 35449
subst 35430 35423 35396 35448 35450
+ 1 35425
= 35426 35452
= 35388 1
+ 22216 35185
+ 22216 35187
= 35456 1
+ 51 35185
+ 51 35187
= 35459 471
refl 35458
law 35461
subst 35460 35185 35062 35214 35462
= 35456 35218
refl 35455
law 35465
subst 35464 22216 51 22297 35466
subst 35457 35458 35332 35463 35467
spec 33767 35062 33768
subst 35454 35455 35332 35468 35469
refl 35424
law 35471
subst 35453 35385 35332 35470 35472
subst 35427 35428 35397 35451 35473
spec 7331 35332 35241
subst 35395 35424 35397 35474 35475
subst 35395 35397 35339 35422 35476
refl 35392
law 35478
subst 35394 35386 35339 35477 35479
+ 1 35389
= 35390 35481
refl 35387
law 35483
subst 35482 35385 35332 35470 35484
subst 35391 35392 35340 35480 35485
* 35334 1
+ 55 7329
= 35487 35488
spec 7332 471 7333
spec 35489 35332 35490
subst 35337 35387 35340 35486 35491
subst 35337 35340 34874 35384 35492
* 208 1
s 35494
* 35331 35495
* 35334 34864
= 35497 35487
= 34864 1
+ 35062 51
+ 35066 51
= 35501 1
+ 51 34859
+ 1 35503
spec 33159 34859 33161
+ 34859 51
+ 1 35506
+ 578 51
+ 5 35508
= 35509 8
= 34929 35266
spec 15 34859 3646
spec 35511 51 35512
refl 35507
law 35514
subst 35510 35506 35503 35513 35515
spec 35102 51 35103
subst 35502 35507 35504 35516 35517
subst 35502 35504 35332 35505 35518
s 35062
= 1 35501
+ 35062 0
s 35522
+ 35066 0
s 35524
= 35525 208
add0 35062
law 35527
refl 35523
law 35529
subst 35526 35522 35062 35528 35530
addS 35062 0
law 35532
subst 35502 35523 35520 35531 35533
refl 35500
law 35535
subst 35521 35500 35520 35534 35536
= 34864 208
= 34863 1
* 471 1
* 7328 5
= 35541 1
+ 55 34859
+ 253 578
= 35544 35266
refl 35543
law 35546
subst 35545 55 1 20406 35547
spec 7331 1 35241
subst 35542 35543 35062 35548 35549
= 34863 64
refl 35494
law 35552
subst 35551 208 471 20528 35553
subst 35539 35540 35062 35550 35554
refl 35495
law 35556
subst 35538 35494 35062 35555 35557
subst 35499 35520 35500 35537 35558
subst 35499 35500 35332 35519 35559
refl 35496
law 35561
subst 35498 35495 35332 35560 35562
* 1 34864
= 34865 35564
s 208
= 21563 1
+ 471 51
+ 7328 51
= 35569 1
+ 51 20500
+ 51 20503
= 35572 471
refl 35571
law 35574
subst 35573 20500 471 20502 35575
spec 8315 51 34188
subst 35570 35571 35331 35576 35577
s 471
= 1 35569
+ 471 0
s 35581
+ 7328 0
s 35583
= 35584 208
add0 471
law 35586
refl 35582
law 35588
subst 35585 35581 471 35587 35589
addS 471 0
law 35591
subst 35570 35582 35579 35590 35592
refl 35568
law 35594
subst 35580 35568 35579 35593 35595
= 21563 208
refl 35566
law 35598
subst 35597 208 471 20528 35599
subst 35567 35579 35568 35596 35600
subst 35567 35568 35331 35578 35601
* 35566 35495
refl 35603
law 35604
subst 35565 35566 35331 35602 35605
subst 34866 35496 35333 35563 35606
subst 34866 35333 34874 35493 35607
subst 34866 34874 34877 35330 35608
subst 34862 208 5 16230 35609
mp 34855 34856 35610
intro 35611
mp 34852 3646 35612
intro 35613
gen 35614
mp 211 16223 35615
intro 35616
dne 35617
intro 35618
gen 35619
mp 586 34846 35620
intro 35621
mp 207 22550 14450
intro 35623
gen 35624
mp 577 35622 35625
intro 35626
imp 564 89
all 35628
= 30524 17
imp 35630 89
all 35631
imp 35632 89
imp 35633 89
imp 849 35634
imp 35635 89
imp 35636 89
all 35637
imp 35638 89
* 208 5
spec 554 35640 3646
spec 35639 17 35641
imp 857 89
all 35643
imp 35644 89
spec 35643 1 3646
imp 30531 857
* 619 1
+ 35648 5
= 35649 390
imp 35650 89
all 35651
imp 35652 89
imp 35653 89
imp 21065 35654
imp 35655 89
imp 35656 21074
all 35657
= 557 352
imp 35659 89
all 35660
imp 35661 89
imp 35662 89
imp 278 35663
imp 35664 89
= 352 280
imp 35666 89
all 35667
imp 35668 89
imp 35669 89
imp 278 35670
imp 35671 89
imp 35665 35672
all 35673
all 35674
spec 568 127 3646
spec 35675 17 35676
spec 35658 5 35677
spec 35647 1 35678
mp 564 35679 3646
mp 287 35646 35680
intro 35681
mp 35645 3646 35682
intro 35683
gen 35684
mp 35629 35642 35685
intro 35686
dne 35687
gen 35688
gen 35689
gen 35690
mp 575 35627 35691
intro 35692
mp 563 3646 30670
intro 35694
dne 35695
mp 278 3646 35696
mp 561 3646 3646
intro 35698
intro 35699
mp 563 3646 35700
intro 35701
dne 35702
spec 702 1 3646
= 1 30683
subst 35705 557 142 3646 30691
subst 14176 557 280 30692 35706
mp 281 35704 35707
intro 35708
mp 704 3646 35709
intro 35710
gen 35711
mp 560 35703 35712
intro 35713
dne 35714
mp 284 35697 35715
intro 35716
intro 35717
gen 35718
gen 35719
gen 35720
gen 35721
mp 569 35693 35722
intro 35723
= 543 183
imp 35725 89
all 35726
imp 35727 89
imp 35728 89
imp 541 35729
imp 35730 89
imp 35731 89
all 35732
imp 35733 89
imp 553 35734
all 35735
= 16235 0
imp 35737 89
all 35738
imp 35739 89
imp 35740 89
imp 16234 35741
imp 35742 89
imp 35743 89
all 35744
imp 35745 89
ind 553
+ 58 0
= 35748 0
imp 35749 89
all 35750
imp 35751 89
imp 35752 89
imp 475 35753
imp 35754 89
spec 35744 0 3646
mp 475 3646 34141
* 208 0
+ 35758 0
= 35759 0
spec 35750 0 3646
* 6 0
+ 35762 0
= 35763 1
mul0 208
law 35765
add0 35758
law 35767
subst 35764 35758 0 35766 35768
mp 35760 35761 35769
intro 35770
mp 35752 35757 35771
intro 35772
mp 35755 35756 35773
intro 35774
mp 35746 35747 35775
+ 804 5
= 35777 388
imp 35778 89
all 35779
imp 35780 89
imp 35781 89
imp 13266 35782
imp 35783 89
imp 35784 89
all 35785
imp 35786 89
mp 547 3646 3646
intro 35788
intro 35789
mp 549 3646 35790
intro 35791
dne 35792
+ 24683 5
= 35794 350
imp 35795 89
all 35796
imp 35797 89
imp 35798 89
imp 5892 35799
imp 35800 89
imp 35801 89
all 35802
imp 35803 89
= 6 388
imp 35805 89
= 21277 350
imp 35807 89
all 35808
imp 35809 89
+ 804 183
= 35811 388
imp 35812 89
all 35813
imp 35814 89
imp 35815 89
imp 35810 35816
imp 35817 89
spec 35802 6 3646
imp 34167 89
imp 35820 23151
imp 13278 35821
spec 225 6 3646
spec 35822 388 35823
mp 29903 35824 3646
mp 35806 35825 3646
mp 35810 3646 35826
+ 542 6
= 35828 183
spec 35813 1 3646
+ 801 183
= 35831 1
s 543
s 30713
= 35834 208
refl 35833
law 35836
subst 35835 543 17 3646 35837
addS 542 5
law 35839
subst 35832 35833 183 35838 35840
mp 35829 35830 35841
intro 35842
mp 35815 35827 35843
intro 35844
mp 35818 35819 35845
intro 35846
mp 35804 3646 35847
intro 35848
+ 804 0
= 35850 388
imp 35851 89
all 35852
imp 35853 89
imp 35854 89
imp 14123 35855
imp 35856 89
spec 35802 0 3646
spec 475 127 3646
mp 14123 3646 35859
* 388 208
+ 35861 0
= 35862 183
spec 35852 208 3646
+ 31106 0
= 35865 1
+ 542 388
= 30952 1
+ 64 1
+ 64 183
= 35869 35870
= 1 350
= 1 183
refl 6
law 35874
subst 35873 6 388 3646 35875
refl 388
law 35877
subst 35872 388 6 35876 35878
+ 58 6
refl 35880
law 35881
subst 35871 6 388 35879 35882
subst 35868 35828 183 35841 35883
mulS 388 1
law 35885
add0 35861
law 35887
subst 35866 35861 35867 35886 35888
subst 35866 35867 183 35884 35889
mp 35863 35864 35890
intro 35891
mp 35854 35860 35892
intro 35893
mp 35857 35858 35894
intro 35895
mp 35804 3646 35896
intro 35897
mp 35806 35849 35898
intro 35899
dne 35900
mp 35804 3646 35901
intro 35902
gen 35903
mp 546 35793 35904
intro 35905
dne 35906
intro 35907
mp 549 3646 30844
intro 35909
dne 35910
mp 541 35908 35911
mp 35787 3646 35912
intro 35913
gen 35914
mp 552 3646 35915
intro 35916
dne 35917
intro 35918
gen 35919
mp 35736 35776 35920
gen 35921
mp 555 35724 35922
intro 35923
imp 23156 523
imp 484 35925
all 35926
imp 35927 527
imp 35928 89
imp 35929 89
imp 484 35930
imp 35931 89
imp 35932 89
all 35933
imp 35934 89
imp 535 35935
all 35936
imp 2837 523
imp 484 35938
all 35939
imp 35940 215
imp 35941 89
imp 35942 89
imp 484 35943
imp 35944 89
imp 35945 89
all 35946
imp 35947 89
ind 535
= 59 183
imp 35950 89
all 35951
imp 35952 89
imp 2837 35953
imp 484 35954
all 35955
imp 117 89
imp 35956 35957
imp 35958 89
imp 35959 89
imp 475 35960
imp 35961 89
spec 35946 208 3646
= 471 0
imp 35964 89
all 35965
imp 35966 89
spec 196 0 3646
spec 3674 1 3675
spec 3673 0 35969
mp 484 35970 3646
mp 2837 35971 3646
mp 35967 35968 35972
intro 35973
dne 35974
intro 35975
intro 35976
gen 35977
mp 35956 3646 35978
mp 117 35979 30506
intro 35980
mp 35959 35757 35981
intro 35982
mp 35962 35963 35983
intro 35984
mp 35948 35949 35985
= 8 350
imp 35987 89
all 35988
imp 35989 89
imp 35990 523
imp 484 35991
all 35992
imp 868 89
imp 35993 35994
imp 35995 89
imp 35996 89
imp 484 35997
imp 35998 89
imp 35999 89
all 36000
imp 36001 89
* 5 183
= 471 36003
imp 36004 89
all 36005
imp 36006 89
* 17 388
= 59 36008
imp 36009 89
all 36010
imp 36011 89
imp 23156 36012
imp 484 36013
all 36014
= 128 36003
imp 36016 89
all 36017
imp 36018 89
imp 36019 89
imp 36015 36020
imp 36021 89
imp 36022 89
imp 36007 36023
imp 36024 89
spec 36000 35308 3646
spec 491 1 3646
spec 490 6 36027
mp 484 36028 3646
spec 475 5 3646
mp 14469 36029 36030
mp 36007 3646 36031
imp 35873 89
spec 12637 183 12639
imp 602 654
imp 484 36035
spec 36036 1 3646
mp 484 36037 3646
spec 506 17 13267
spec 224 183 31193
mp 23156 36040 3646
mp 36033 36041 3646
mp 541 36039 36042
mp 519 36038 36043
mp 523 36034 36044
mp 36012 3646 36045
intro 36046
= 64 36003
spec 36010 5 3646
= 2634 36008
subst 5976 1 183 3646 6536
= 542 9505
spec 66 183 3646
spec 36052 5 36053
subst 36050 183 1 36051 36054
mp 36048 36049 36055
intro 36056
mp 36012 3646 36057
intro 36058
mp 36033 36047 36059
intro 36060
dne 36061
intro 36062
intro 36063
gen 36064
mp 36015 3646 36065
= 8 36003
imp 36067 89
all 36068
imp 36069 89
spec 29701 1 29702
spec 31337 35308 36071
mp 136 36072 3646
spec 514 1 3646
spec 513 6 36074
mp 14469 36075 36030
mp 36070 36073 36076
mp 36019 36066 36077
intro 36078
mp 36022 36032 36079
intro 36080
mp 36025 36026 36081
intro 36082
intro 36083
mp 136 3646 3646
intro 36085
intro 36086
mp 528 3646 36087
intro 36088
dne 36089
mp 136 36084 36090
intro 36091
mp 526 3646 3646
intro 36093
intro 36094
mp 528 3646 36095
intro 36096
dne 36097
mp 526 36092 36098
intro 36099
mp 529 3646 3646
intro 36101
intro 36102
mp 531 3646 36103
intro 36104
dne 36105
mp 529 36100 36106
intro 36107
mp 531 3646 29869
intro 36109
dne 36110
mp 484 36108 36111
intro 36112
mp 532 36113 3646
mp 36002 3646 36114
intro 36115
gen 36116
mp 534 3646 36117
intro 36118
dne 36119
intro 36120
gen 36121
mp 35937 35986 36122
gen 36123
mp 537 35924 36124
intro 36125
+ 12652 1
= 36127 69
imp 36128 89
all 36129
imp 36130 89
= 25 12652
imp 36132 89
all 36133
imp 36134 89
= 128 32584
imp 36136 89
all 36137
imp 36138 89
+ 32584 1
= 36140 5
imp 36141 89
all 36142
imp 36143 89
imp 36144 136
imp 36139 36145
spec 31338 24244 31339
spec 36146 59 36147
= 5 24244
spec 31196 24244 31197
= 1 12652
refl 24244
law 36152
subst 36151 24244 5 18504 36153
mp 36149 36150 36154
mp 36135 36148 36155
= 36140 163
imp 36157 89
all 36158
imp 36159 89
imp 484 36160
imp 13159 36161
= 162 2981
imp 36163 89
all 36164
imp 36165 89
imp 123 36166
imp 23662 36167
all 36168
= 13714 163
imp 36170 89
all 36171
imp 36172 89
imp 123 36173
imp 14171 36174
all 36175
all 36176
spec 172 5 3646
spec 36177 5 36178
spec 36169 51 36179
spec 36162 1 36180
mp 13155 36181 13177
mp 484 36182 3646
mp 36131 36156 36183
intro 36184
gen 36185
gen 36186
mp 515 36126 36187
intro 36188
+ 9589 1
= 36190 20503
imp 36191 89
all 36192
imp 36193 89
= 15756 18
imp 36195 89
all 36196
imp 36197 89
imp 36198 2598
all 36199
spec 181 5 3646
spec 36200 1 36201
spec 179 51 36202
= 184 20503
imp 36204 89
all 36205
imp 36206 89
= 36190 183
imp 36208 89
all 36209
imp 36210 89
+ 9594 1
= 36212 388
imp 36213 89
all 36214
imp 36215 89
= 36212 5
imp 36217 89
all 36218
imp 36219 89
imp 13278 36220
imp 36216 36221
+ 9630 1
= 36223 17
imp 36224 89
all 36225
imp 36226 89
= 36223 5
imp 36228 89
all 36229
imp 36230 89
imp 123 36231
imp 36227 36232
all 36233
spec 140 20503 3646
spec 36234 6 36235
spec 36222 20500 36236
= 20503 6
imp 34170 36220
spec 125 20503 3646
spec 36239 6 36240
subst 35873 6 7328 34181 35875
subst 34170 7328 6 36242 34168
mp 36238 36241 36243
mp 36211 36237 36244
= 7 20503
imp 36246 89
all 36247
imp 36248 89
imp 201 13278
imp 14184 36250
spec 19570 208 19571
spec 36251 20500 36252
mp 188 36253 3646
= 208 20500
spec 20495 20500 20496
subst 20504 20500 471 20502 20519
subst 20494 471 20500 36257 20528
mp 36255 36256 36258
mp 36249 36254 36259
mp 36207 36245 36260
mp 36194 36203 36261
intro 36262
gen 36263
gen 36264
mp 508 36189 36265
intro 36266
= 2215 587
imp 36268 89
all 36269
imp 36270 89
* 127 64
= 36272 69
spec 36269 64 3646
* 142 6883
= 36275 1
* 493 5
* 2981 17
= 36278 2634
refl 36277
law 36280
subst 36279 493 17 3646 36281
= 1 36278
spec 6922 5 12169
subst 36283 36277 36272 36284 36281
subst 36276 36277 69 36282 36285
mp 36273 36274 36286
intro 36287
mp 36271 3646 36288
intro 36289
gen 36290
mp 496 3646 36291
intro 36292
dne 36293
intro 36294
gen 36295
gen 36296
gen 36297
mp 505 36267 36298
intro 36299
+ 22216 1
= 36301 69
imp 36302 89
all 36303
imp 36304 89
= 471 22216
imp 36306 89
all 36307
imp 36308 89
= 36301 5
imp 36310 89
all 36311
imp 36312 89
imp 36313 484
imp 36309 36314
spec 3674 22216 3675
spec 36315 59 36316
= 51 22216
= 51 1
imp 36319 484
spec 125 51 3646
spec 36320 22216 36321
= 1 22216
refl 22216
law 36324
subst 36323 22216 51 22297 36325
mp 36318 36322 36326
mp 36309 36317 36327
= 36301 163
imp 36329 89
all 36330
imp 36331 89
imp 484 36332
imp 731 36333
= 31389 2981
imp 36335 89
all 36336
imp 36337 89
imp 123 36338
imp 598 36339
all 36340
spec 31404 5 31405
spec 36341 51 36342
spec 36334 1 36343
mp 480 36344 3646
mp 484 36345 3646
mp 36305 36328 36346
intro 36347
intro 36348
gen 36349
gen 36350
mp 492 36300 36351
intro 36352
gen 14475
mp 476 36353 36354
intro 36355
= 51 299
imp 36357 89
all 36358
imp 36359 89
imp 36360 89
imp 297 36361
imp 36362 89
imp 22187 36363
imp 455 36364
all 36365
all 36366
imp 36367 22206
imp 36368 89
imp 36369 89
imp 22180 36370
imp 36371 89
imp 36372 89
all 36373
imp 36374 89
spec 468 51 3646
= 290 22248
imp 36377 89
all 36378
imp 36379 89
+ 22253 288
= 51 36381
imp 36382 89
all 36383
imp 36384 89
imp 36385 89
imp 36380 36386
imp 36387 89
imp 22245 36388
imp 455 36389
all 36390
all 36391
imp 36392 22266
imp 36393 89
imp 36394 89
imp 22230 36395
imp 36396 89
spec 36373 51 3646
mp 36392 3646 22363
mp 22230 36399 22340
intro 36400
mp 36394 22341 36401
intro 36402
mp 36397 36398 36403
intro 36404
mp 36375 36376 36405
intro 36406
mp 470 36356 36407
intro 36408
mp 247 3646 14444
spec 19570 1 19571
spec 13280 5 36411
mp 201 36412 3646
mp 219 36413 3646
mp 22345 22346 36414
intro 36415
dne 36416
intro 36417
mp 445 36410 36418
intro 36419
intro 36420
gen 36421
gen 36422
mp 451 36409 36423
intro 36424
imp 132 89
= 236 235
= 235 17942
imp 36428 13326
imp 1785 36429
= 17942 236
imp 36431 2816
imp 2598 36432
all 36433
spec 241 5 3646
spec 36434 17 36435
spec 36430 1 36436
imp 35994 602
spec 221 17 3646
spec 36438 5 36439
mp 36426 36440 3646
mp 613 36437 36441
* 127 6
= 1 36443
refl 235
law 36445
subst 36444 235 236 3646 36446
mp 36427 36442 36447
subst 2245 5 17 36448 9502
mp 37 3646 36449
intro 36450
= 17942 235
imp 36452 19273
imp 147 36453
* 142 208
= 36455 236
imp 36456 13932
imp 15775 36457
all 36458
spec 241 17 3646
spec 36459 5 36460
spec 36454 1 36461
mp 132 36462 3646
mp 237 36463 3646
mp 37 3646 36464
intro 36465
mp 36426 36451 36466
intro 36467
dne 36468
intro 36469
gen 36470
gen 36471
gen 36472
mp 245 36425 36473
intro 36474
= 35308 0
= 142 143
= 1 9633
refl 9599
law 36479
subst 36478 9599 127 9637 36480
subst 36477 0 1 14448 36481
subst 15861 128 17 3646 36482
intro 36483
= 35869 0
= 26661 0
imp 36486 206
spec 233 64 3646
spec 36487 1 36488
+ 6883 5
= 36490 1
= 1 36003
mulS 1 5
law 36493
refl 35308
law 36495
subst 36492 35308 35869 36494 36496
subst 36491 35308 0 3646 36497
mp 36485 36489 36498
mp 206 36484 36499
intro 36500
+ 36443 35308
+ 36443 0
= 36502 36503
+ 1 36003
= 36505 20506
= 36003 0
imp 36506 36507
+ 1 36008
= 36509 13
= 36008 5
imp 36510 36511
all 36512
spec 46 35308 3646
spec 36513 0 36514
spec 36508 36443 36515
* 142 183
+ 36517 36003
= 36518 1
* 128 6
* 7293 183
= 36521 1
* 17 6
* 127 183
= 36524 1
+ 36517 0
= 1 36526
add0 36443
law 36528
refl 36503
law 36530
subst 36527 36503 36443 36529 36531
= 1 36517
refl 36443
law 36534
subst 36533 36443 36523 3646 36535
subst 36525 36443 36503 36532 36536
= 36521 3635
refl 36520
law 36539
subst 36538 128 17 3646 36540
subst 36522 36523 36503 36537 36541
+ 12090 127
+ 64 36543
+ 1 36544
= 1 36521
* 9590 7328
+ 5 142
* 36548 9584
= 36549 1
+ 1 64
+ 36551 36543
+ 34401 1
+ 5 26661
= 36553 36554
spec 22 64 31784
spec 36555 36543 36556
* 1 7328
* 127 7328
+ 36558 36559
* 5 9584
* 142 9584
+ 36561 36562
= 36563 1
+ 36551 36559
+ 34401 36562
= 36566 36553
= 36562 1
+ 127 12090
spec 9627 12090 9628
+ 32584 163
+ 12684 161
= 36572 1
+ 127 163
+ 142 161
= 36575 143
refl 36574
law 36577
subst 36576 163 12090 17971 36578
= 36572 22103
spec 53 127 3646
refl 36571
law 36582
subst 36580 32584 127 36581 36583
subst 36573 36574 36569 36579 36584
* 142 471
+ 12684 2215
= 36586 36587
spec 34468 51 34469
spec 36588 5 36589
subst 36568 36571 36569 36585 36590
subst 36568 36569 36543 36570 36591
refl 36565
law 36593
subst 36567 36559 36543 36592 36594
+ 1 36562
= 36563 36596
= 36561 1
+ 52 64
+ 24244 6883
+ 1 6883
= 36600 36601
refl 36599
law 36603
subst 36602 52 1 24247 36604
spec 31894 5 31895
subst 36598 36599 36551 36605 36606
refl 36560
law 36608
subst 36597 36558 36551 36607 36609
subst 36564 36565 36552 36595 36610
* 36548 1
+ 59 2215
= 36612 36613
spec 79 127 31905
spec 36614 7328 36615
subst 36550 36560 36552 36611 36616
subst 36550 36552 36545 36557 36617
* 9590 6
* 36548 183
= 36620 36612
refl 36619
law 36622
subst 36621 6 7328 34181 36623
spec 9627 1 9628
subst 36538 128 9590 36625 36540
subst 36522 36619 36547 36624 36626
subst 36522 36547 36545 36618 36627
subst 36546 36520 36545 36628 36540
+ 36543 36551
+ 3198 142
+ 36631 34401
= 36632 1
+ 64 127
+ 1 36634
+ 12090 36635
+ 6883 142
+ 5 36637
+ 3198 36638
= 36639 1
+ 12090 36634
+ 1 36641
+ 3198 36637
+ 5 36643
= 36644 8
+ 3198 26661
+ 6883 21950
= 36646 36647
spec 34574 64 34575
spec 36648 127 36649
refl 36642
law 36651
subst 36645 36641 36544 36650 36652
spec 34574 1 34575
spec 33635 36634 36654
subst 36640 36642 36545 36653 36655
+ 127 36551
+ 12090 36657
+ 142 34401
+ 3198 36659
= 36660 21950
= 36659 1
+ 127 64
+ 1 36663
+ 142 6883
+ 5 36665
= 36666 8
spec 9627 64 9628
refl 36664
law 36669
subst 36667 36663 36634 36668 36670
spec 18789 64 32219
subst 36662 36664 36635 36671 36672
refl 36658
law 36674
subst 36661 36657 36635 36673 36675
+ 36631 1
+ 3198 143
= 36677 36678
+ 2135 5
+ 36680 1
= 36681 34570
all 36682
spec 23 12090 3646
spec 36683 127 36684
spec 36679 36551 36685
subst 36633 36658 36636 36676 36686
subst 36633 36636 36545 36656 36687
+ 36543 35308
+ 36631 36003
= 36690 36677
= 36003 1
= 36003 59
subst 36693 6 7328 34181 36496
subst 36692 36558 36551 36607 36694
refl 36689
law 36696
subst 36691 35308 36551 36695 36697
= 36518 36505
= 36517 1
= 36517 2215
subst 36701 6 7328 34181 36535
subst 36700 36559 36543 36592 36702
refl 36502
law 36704
subst 36699 36443 36543 36703 36705
subst 36519 36689 36630 36698 36706
subst 36519 36630 36545 36688 36707
subst 36519 36545 36520 36629 36708
subst 36519 36520 36503 36542 36709
mp 36504 36516 36710
mp 36476 36501 36711
mp 19273 3646 36712
intro 36713
gen 36714
mp 131 3646 36715
intro 36716
dne 36717
intro 36718
intro 36719
gen 36720
gen 36721
gen 36722
mp 242 36475 36723
intro 36724
+ 5 208
= 36726 0
= 208 0
imp 36727 36728
imp 232 36729
all 36730
= 20506 0
imp 36732 246
ind 232
mp 36733 36734 14444
= 9 0
nz 8
law 36737
s 18
= 36739 1
+ 17 6
= 1 36741
addS 5 1
law 36743
refl 36726
law 36745
subst 36742 36726 9 36744 36746
subst 36740 36726 0 3646 36747
mp 36736 36738 36748
intro 36749
dne 36750
intro 36751
intro 36752
gen 36753
mp 36731 36735 36754
gen 36755
mp 234 36725 36756
intro 36757
spec 21550 1 21551
mp 123 36759 3646
mp 202 36760 3646
mp 201 36412 36761
mp 219 36762 3646
mp 22345 22346 36763
intro 36764
dne 36765
intro 36766
intro 36767
gen 36768
gen 36769
mp 230 36758 36770
intro 36771
spec 1778 1 3646
= 23255 1
= 1 148
refl 150
law 36776
subst 36775 150 17 3646 36777
subst 2864 17 150 36778 6524
= 23255 143
+ 51 9590
+ 127 208
+ 142 6
= 1 36783
= 36783 1
+ 142 7328
= 36786 1
+ 51 7293
= 36788 471
refl 18785
law 36790
subst 36789 128 9590 36625 36791
+ 142 471
+ 51 143
= 36793 36794
spec 32211 51 32212
spec 36795 1 36796
subst 36787 18785 36781 36792 36797
= 36783 143
refl 36782
law 36800
subst 36799 208 471 20528 36801
subst 36785 18784 36781 36798 36802
subst 36784 36782 36781 36803 36801
+ 9619 1
+ 18782 5
= 36806 1
+ 18782 1
= 36808 36794
spec 8316 127 8317
spec 36809 1 36810
subst 36807 18785 36781 36792 36811
= 23255 13
refl 389
law 36814
subst 36813 388 9619 9647 36815
subst 36774 36805 36781 36812 36816
subst 36774 36781 36782 36804 36817
subst 36780 208 5 16230 36818
subst 36774 150 17 36779 36819
mp 1743 36773 36820
intro 36821
mp 1780 3646 36822
intro 36823
gen 36824
mp 211 22551 36825
intro 36826
dne 36827
mp 1746 3646 36828
intro 36829
= 127 128
subst 36831 0 1 14448 18537
subst 9677 25 5 3646 36832
mp 37 3646 36833
intro 36834
dne 36835
mp 1746 3646 36836
intro 36837
mp 207 36830 36838
intro 36839
dne 36840
mp 1746 3646 36841
intro 36842
gen 36843
mp 122 3646 36844
intro 36845
dne 36846
intro 36847
intro 36848
gen 36849
gen 36850
mp 226 36772 36851
intro 36852
imp 1329 23097
all 36854
imp 221 36855
all 36856
imp 112 89
imp 36858 2837
all 36859
ind 221
mp 112 3646 14382
intro 36862
dne 36863
intro 36864
gen 36865
mp 36860 36861 36866
spec 190 1 3646
spec 189 17 36868
spec 36438 1 3646
imp 868 14151
spec 190 17 3646
spec 36871 1 36872
mp 136 36873 3646
subst 14127 208 5 16230 36874
mp 1746 3646 36875
intro 36876
mp 527 36870 36877
mp 519 36869 36878
subst 35990 208 5 16230 36879
mp 13186 3646 36880
intro 36881
gen 36882
mp 211 22551 36883
intro 36884
dne 36885
mp 23097 3646 36886
intro 36887
spec 112 6 3646
subst 23156 0 1 14448 36889
mp 23097 3646 36890
intro 36891
mp 207 36888 36892
intro 36893
dne 36894
intro 36895
gen 36896
intro 36897
gen 36898
mp 36857 36867 36899
mp 222 36853 36900
intro 36901
imp 36728 89
= 6 208
imp 36904 89
all 36905
imp 36906 89
imp 36903 36907
imp 213 36908
all 36909
= 0 208
imp 36911 89
all 36912
imp 36913 89
imp 2691 36914
ind 213
dne 17040
intro 36917
mp 36915 36916 36918
= 208 208
spec 36905 1 3646
refl 208
law 36922
mp 36920 36921 36923
intro 36924
intro 36925
intro 36926
gen 36927
mp 36910 36919 36928
mp 214 36902 36929
intro 36930
spec 125 1 3646
spec 124 5 36932
subst 2245 5 1 3646 9502
mp 5976 36933 36934
mp 219 36413 36935
mp 22345 22346 36936
intro 36937
intro 36938
gen 36939
gen 36940
mp 205 36931 36941
intro 36942
nz 1
law 36944
= 36726 14872
+ 1 6
= 36947 20506
= 6 0
imp 36948 36949
+ 1 183
= 36951 13
= 183 5
imp 36952 36953
all 36954
spec 46 208 3646
spec 36955 0 36956
spec 36950 5 36957
= 36741 1
= 1 9597
refl 14872
law 36961
subst 36960 14872 5 14874 36962
subst 34152 5 14872 36963 3646
+ 17 7328
= 36965 1
+ 17 471
= 36967 34161
spec 32056 51 32057
spec 36968 1 36969
subst 36966 8314 34149 34159 36970
= 36741 25
subst 36972 208 471 20528 36746
subst 36959 33158 34149 36971 36973
subst 36959 34149 7 34186 36974
subst 36959 7 14872 36964 36975
mp 36946 36958 36976
mp 36728 36945 36977
mp 89 3646 36978
intro 36979
gen 36980
mp 194 3646 36981
intro 36982
dne 36983
intro 36984
gen 36985
mp 197 36943 36986
intro 36987
spec 14182 1 3646
+ 388 5
= 36990 208
= 1 150
refl 25
law 36993
subst 36992 25 5 3646 36994
subst 2245 5 25 36995 9502
= 36990 1
+ 51 42
s 25
s 150
= 1 37000
= 37000 1
+ 42 51
+ 15253 51
= 37004 1
+ 1 9584
spec 33159 17 33161
+ 1 9589
+ 5 9594
= 37009 8
refl 37008
law 37011
subst 37010 9589 9584 9593 37012
+ 15253 1
= 37014 32054
spec 22 17 31784
spec 37015 51 37016
subst 37005 37008 37006 37013 37017
subst 37005 37006 36998 37007 37018
s 42
= 1 37004
+ 42 0
s 37022
+ 15253 0
s 37024
= 37025 208
add0 42
law 37027
refl 37023
law 37029
subst 37026 37022 42 37028 37030
addS 42 0
law 37032
subst 37005 37023 37020 37031 37033
refl 37003
law 37035
subst 37021 37003 37020 37034 37036
= 37000 208
refl 36999
law 37039
subst 37038 25 42 15283 37040
subst 37002 37020 37003 37037 37041
subst 37002 37003 36998 37019 37042
subst 37001 36999 36998 37043 37040
+ 9619 5
= 37045 1
+ 51 150
= 37047 471
refl 34161
law 37049
subst 37048 25 42 15283 37050
= 36805 18785
spec 8316 17 8317
spec 37052 1 37053
subst 37046 34161 36998 37051 37054
= 36990 13
refl 184
law 37057
subst 37056 183 9584 9613 37058
subst 36997 34160 36998 37055 37059
subst 36997 36998 36999 37044 37060
subst 36991 25 5 36996 37061
mp 185 36989 37062
intro 37063
mp 14184 3646 37064
intro 37065
gen 37066
mp 122 3646 37067
intro 37068
dne 37069
intro 37070
gen 37071
gen 37072
mp 191 36988 37073
intro 37074
spec 145 1 3646
+ 128 5
= 37077 18
= 15756 128
= 7293 127
imp 37079 37080
= 29425 8
= 29424 5
imp 37082 37083
all 37084
spec 40 128 3646
spec 37085 17 37086
spec 37081 5 37087
+ 7293 17
= 37089 1
+ 1 15253
+ 148 5
= 1 37092
= 37092 1
+ 15541 5
= 37095 1
+ 5 9590
spec 32 127 32072
+ 17 7293
= 37099 25
refl 32054
law 37101
subst 37100 128 9590 36625 37102
+ 15541 1
+ 17 143
= 37104 37105
spec 31743 127 31744
spec 37106 1 37107
subst 37096 32054 37097 37103 37108
subst 37096 37097 37091 37098 37109
= 37092 13
refl 174
law 37112
subst 37111 150 15253 15566 37113
subst 37094 37014 37091 37110 37114
subst 37093 174 37091 37115 37113
+ 9590 5
+ 36548 17
= 37118 1
+ 1 150
+ 5 148
= 37121 8
refl 37120
law 37123
subst 37122 150 15253 15566 37124
+ 36548 1
= 37126 18788
spec 22 127 31784
spec 37127 5 37128
subst 37119 37120 37091 37125 37129
= 37089 42
refl 37077
law 37132
subst 37131 128 9590 36625 37133
subst 37090 37117 37091 37130 37134
subst 37090 37091 174 37116 37135
subst 37090 174 18 3646 37136
mp 37078 37088 37137
mp 129 37076 37138
intro 37139
mp 147 3646 37140
intro 37141
gen 37142
mp 177 3646 37143
intro 37144
dne 37145
intro 37146
gen 37147
gen 37148
gen 37149
mp 182 37075 37150
intro 37151
= 22033 161
imp 37153 89
all 37154
imp 37155 89
= 22045 2440
imp 37157 89
all 37158
imp 37159 89
+ 12090 2215
+ 2440 37161
= 37162 161
spec 37158 37161 3646
+ 3198 64
+ 18626 37165
= 37166 2389
= 1 11285
refl 713
law 37169
subst 37168 713 142 3646 37170
subst 9679 142 713 37171 9681
* 11285 5
+ 3198 37173
+ 18626 37174
* 11285 1
= 37175 37176
= 1 7293
refl 128
law 37179
subst 37178 128 17 3646 37180
subst 2864 17 128 37181 6524
= 37175 1
+ 12090 2135
+ 14344 37184
+ 64 37185
* 713 128
* 11285 7293
= 1 37188
= 37188 1
+ 5 249
* 37191 9590
+ 17 390
* 37193 36548
= 37194 1
+ 64 12090
+ 14344 2135
+ 37196 37197
+ 6883 3198
+ 2345 12813
+ 37199 37200
= 37201 1
+ 12090 37197
+ 64 37203
+ 3198 37200
+ 6883 37205
= 37206 26661
+ 3198 31715
+ 2345 21950
= 37208 37209
spec 34574 14344 34575
spec 37210 2135 37211
refl 37204
law 37213
subst 37207 37203 37185 37212 37214
+ 37199 1
= 37216 36647
spec 27528 12090 27529
spec 37217 37197 37218
subst 37202 37204 37186 37215 37219
* 5 9590
* 249 9590
+ 37221 37222
* 17 36548
* 390 36548
+ 37224 37225
= 37226 1
+ 37196 37222
+ 37199 37225
= 37229 37216
= 37225 1
+ 2560 2440
+ 9260 18626
= 37233 1
+ 14344 2440
+ 2345 18626
= 37236 31715
refl 37235
law 37238
subst 37237 2440 2135 26428 37239
+ 1 18626
= 37233 37241
refl 37232
law 37243
subst 37242 2560 14344 26472 37244
subst 37234 37235 37197 37240 37245
* 390 8
+ 9260 2760
= 37247 37248
spec 7121 1 7122
spec 37249 127 37250
subst 37231 37232 37197 37246 37251
refl 37228
law 37253
subst 37230 37222 37197 37252 37254
+ 1 37225
= 37226 37256
= 37224 1
+ 59 12090
+ 69 3198
= 37260 21951
refl 37259
law 37262
subst 37261 59 64 9691 37263
spec 72 127 27063
subst 37258 37259 37196 37264 37265
refl 37223
law 37267
subst 37257 37221 37196 37266 37268
subst 37227 37228 37198 37255 37269
* 37193 1
+ 70 2760
= 37271 37272
spec 26699 249 26700
spec 37273 9590 37274
subst 37195 37223 37198 37270 37275
subst 37195 37198 37186 37220 37276
* 37191 128
* 37193 7293
= 37279 37271
refl 37278
law 37281
subst 37280 128 9590 36625 37282
* 1 7293
= 37188 37284
spec 15350 5 15351
refl 37187
law 37287
subst 37285 713 37191 37286 37288
subst 37190 37278 37192 37283 37289
subst 37190 37192 37186 37277 37290
subst 37189 37187 37186 37291 37288
+ 14344 12090
+ 64 37293
+ 2135 37294
+ 2345 3198
+ 6883 37296
+ 12813 37297
= 37298 1
+ 2135 37293
+ 64 37300
+ 12813 37296
+ 6883 37302
= 37303 26661
= 37302 1
+ 2135 12090
+ 14344 37306
+ 12813 3198
+ 2345 37308
= 37309 31715
+ 12813 1
+ 1 12813
= 37311 37312
spec 15 2135 3646
spec 37313 12090 37314
refl 37307
law 37316
subst 37310 37306 37184 37315 37317
+ 12813 31715
+ 2345 37311
= 37319 37320
+ 6875 8
+ 6875 1
+ 5 37323
= 37322 37324
all 37325
spec 34 2135 3646
spec 37326 14344 37327
spec 37321 12090 37328
subst 37305 37307 37185 37318 37329
refl 37301
law 37331
subst 37304 37300 37185 37330 37332
+ 12813 26661
+ 6883 37311
= 37334 37335
spec 37326 64 37327
spec 37336 37293 37337
subst 37299 37301 37186 37333 37338
* 713 1
+ 12090 37340
+ 2135 37341
+ 12813 37174
= 37343 37311
= 37174 1
+ 64 14344
+ 12090 37346
+ 6883 2345
+ 3198 37348
= 37349 1
+ 12090 14344
+ 64 37351
+ 3198 2345
+ 6883 37353
= 37354 26661
spec 21952 14344 21953
refl 37352
law 37357
subst 37355 37351 37293 37356 37358
spec 36648 14344 36649
subst 37350 37352 37294 37359 37360
= 37174 21950
= 37173 1
* 37191 1
* 37193 5
= 37365 1
+ 59 2560
+ 69 9260
= 37368 1
+ 64 2560
+ 6883 9260
= 37371 26661
refl 37370
law 37373
subst 37372 2560 14344 26472 37374
= 37368 16011
refl 37367
law 37377
subst 37376 59 64 9691 37378
subst 37369 37370 37346 37375 37379
spec 37273 1 37274
subst 37366 37367 37346 37380 37381
= 37173 64
refl 37340
law 37384
subst 37383 713 37191 37286 37385
subst 37363 37364 37346 37382 37386
refl 37341
law 37388
subst 37362 37340 37346 37387 37389
subst 37345 37347 37294 37361 37390
refl 37342
law 37392
subst 37344 37341 37294 37391 37393
+ 1 37174
= 37175 37395
+ 2440 37341
refl 37397
law 37398
subst 37396 2440 2135 26428 37399
subst 37183 37342 37295 37394 37400
subst 37183 37295 37186 37339 37401
subst 37183 37186 37187 37292 37402
subst 37177 128 17 37182 37403
subst 37167 713 142 37172 37404
mp 37163 37164 37405
intro 37406
mp 37160 3646 37407
intro 37408
gen 37409
mp 131 3646 37410
intro 37411
dne 37412
mp 37156 3646 37413
intro 37414
gen 37415
mp 146 3646 37416
intro 37417
dne 37418
intro 37419
intro 37420
gen 37421
gen 37422
gen 37423
gen 37424
mp 173 37152 37425
intro 37426
+ 1048 1
= 37428 148
imp 37429 89
all 37430
imp 37431 89
+ 2443 1
= 37433 1048
imp 37434 89
all 37435
imp 37436 89
+ 1048 8
= 37438 148
spec 37435 8 3646
+ 2443 18
= 37441 9590
+ 11285 1
= 37441 37443
= 37441 1
+ 5 18779
+ 1 37446
+ 713 128
+ 11285 7293
= 1 37449
= 37449 1
+ 37191 9590
+ 37193 36548
= 37453 1
+ 1 18779
+ 5 37455
spec 32 18779 32072
+ 249 9590
+ 5 37458
+ 390 36548
+ 17 37460
= 37461 25
= 37460 1
+ 1 1048
+ 5 2443
= 37465 8
spec 15350 127 15351
refl 37464
law 37468
subst 37466 1048 18779 37467 37469
spec 25090 1 25091
spec 8255 127 37471
subst 37463 37464 37455 37470 37472
refl 37459
law 37474
subst 37462 37458 37455 37473 37475
+ 37193 1
+ 17 1119
= 37477 37478
spec 31743 249 31744
spec 37479 9590 37480
subst 37454 37459 37456 37476 37481
subst 37454 37456 37447 37457 37482
+ 37191 128
+ 37193 7293
= 37485 37477
refl 37484
law 37487
subst 37486 128 9590 36625 37488
+ 1 7293
= 37449 37490
refl 37448
law 37492
subst 37491 713 37191 37286 37493
subst 37451 37484 37452 37489 37494
subst 37451 37452 37447 37483 37495
subst 37450 37448 37447 37496 37493
+ 18779 13
+ 142 390
+ 37499 15693
= 37500 1
+ 1 37191
+ 127 37502
+ 5 37193
+ 142 37504
= 37505 1
+ 127 37191
+ 1 37507
+ 142 37193
+ 5 37509
= 37510 8
+ 142 25
= 37512 37105
spec 32211 5 32212
spec 37513 249 37514
refl 37508
law 37516
subst 37511 37507 37446 37515 37517
spec 18789 37191 32219
subst 37506 37508 37447 37518 37519
+ 249 13
+ 127 37521
+ 390 15693
+ 142 37523
= 37524 143
= 37523 1
+ 1 713
+ 5 11285
= 37528 8
refl 37527
law 37530
subst 37529 713 37191 37286 37531
spec 8255 5 37471
subst 37526 37527 37502 37532 37533
refl 37522
law 37535
subst 37525 37521 37502 37534 37536
+ 37499 1
+ 142 1119
= 37538 37539
= 15767 32208
all 37541
spec 23 127 3646
spec 37542 249 37543
spec 37540 13 37544
subst 37501 37522 37503 37537 37545
subst 37501 37503 37447 37520 37546
+ 18779 8
+ 37499 18
= 37549 37538
refl 37548
law 37551
subst 37550 8 13 15719 37552
+ 1 18
= 37441 37554
refl 37438
law 37556
subst 37555 1048 18779 37467 37557
subst 37445 37548 37498 37553 37558
subst 37445 37498 37447 37547 37559
subst 37445 37447 37448 37497 37560
subst 37444 128 17 37182 37561
subst 37442 713 142 37172 37562
mp 37439 37440 37563
intro 37564
mp 37437 3646 37565
intro 37566
gen 37567
mp 131 3646 37568
intro 37569
dne 37570
mp 37432 3646 37571
intro 37572
gen 37573
mp 146 3646 37574
intro 37575
dne 37576
intro 37577
intro 37578
gen 37579
gen 37580
gen 37581
gen 37582
mp 160 37427 37583
intro 37584
= 18787 17
spec 14169 8 3646
+ 249 18
= 37588 1
= 37588 13
= 1 29424
subst 37591 7293 127 3646 29541
subst 12550 127 7293 37592 20811
+ 1 36548
+ 29424 5
= 1 37595
= 37595 1
+ 29705 5
= 37598 1
+ 5 9626
spec 32 142 32072
+ 17 713
= 37602 25
spec 15053 1 15054
refl 18788
law 37605
subst 37603 143 9626 37604 37606
+ 29705 1
+ 17 2613
= 37608 37609
spec 31743 142 31744
spec 37610 1 37611
subst 37599 18788 37600 37607 37612
subst 37599 37600 37594 37601 37613
= 37595 13
spec 15053 5 15054
refl 15756
law 37617
subst 37615 7293 36548 37616 37618
subst 37597 37126 37594 37614 37619
subst 37596 15756 37594 37620 37618
+ 142 13
+ 249 15693
= 37623 1
+ 5 29424
= 37625 8
refl 37490
law 37627
subst 37626 7293 36548 37616 37628
spec 8256 1 8257
spec 32210 5 37630
subst 37624 37490 37594 37629 37631
= 37588 2613
refl 18787
law 37634
subst 37633 8 13 15719 37635
subst 37589 37622 37594 37632 37636
subst 37589 37594 15756 37621 37637
subst 37590 7293 127 37593 37638
subst 37589 128 17 37182 37639
mp 37586 37587 37640
intro 37641
mp 14171 3646 37642
intro 37643
gen 37644
mp 131 3646 37645
intro 37646
dne 37647
mp 2598 3646 37648
intro 37649
gen 37650
mp 131 3646 37651
intro 37652
dne 37653
intro 37654
intro 37655
gen 37656
gen 37657
gen 37658
mp 141 37585 37659
intro 37660
= 14872 1
spec 121 0 3646
= 9597 1
subst 37664 5 1 3646 14874
mp 37662 37663 37665
intro 37666
intro 37667
gen 37668
gen 37669
mp 126 37661 37670
intro 37671
= 20500 208
spec 115 51 3646
= 1 6
subst 37675 208 471 20528 36923
subst 20505 471 208 37676 20502
mp 37673 37674 37677
intro 37678
gen 37679
mp 118 37672 37680
intro 37681
spec 110 1 3646
mp 3 37683 13860
intro 37684
gen 37685
mp 113 37682 37686
intro 37687
= 20506 1
spec 105 0 3646
mp 37689 37690 20511
intro 37691
gen 37692
mp 108 37688 37693
intro 37694
= 9623 0
spec 100 0 3646
mul0 1
law 37698
mp 37696 37697 37699
intro 37700
gen 37701
mp 103 37695 37702
intro 37703
spec 95 1 3646
mp 56 37705 20406
intro 37706
gen 37707
mp 98 37704 37708
intro 37709
spec 90 51 3646
mp 53 37711 24247
intro 37712
gen 37713
mp 93 37710 37714
intro 37715
* 69 208
* 17 236
= 37717 37718
imp 84 37719
all 37720
* 5 9623
= 419 37722
ind 84
= 13651 70
= 1 14430
refl 9623
law 37727
subst 37726 9623 0 37699 37728
refl 14430
law 37730
subst 37725 0 9623 37729 37731
= 1 13651
mul0 5
law 37734
subst 37733 14430 0 37735 37731
subst 3653 14430 37722 37732 37736
mul0 59
law 37738
subst 9684 0 37722 37737 37739
mp 37723 37724 37740
* 587 6
= 37742 1
+ 82 69
* 587 5
+ 37745 587
= 37746 1
+ 83 69
+ 34789 587
= 37749 1
+ 59 5
* 17 37751
+ 69 17
* 127 37753
= 37754 493
= 1 36523
mulS 5 1
law 37757
refl 236
law 37759
subst 37756 236 37751 37758 37760
refl 37752
law 37762
subst 37755 37751 236 37761 37763
= 1 37754
* 127 2850
+ 34789 493
= 37766 37767
spec 32596 59 32597
spec 37768 5 37769
subst 37765 37752 37748 37770 37763
subst 37750 37752 37718 37764 37771
= 37746 33965
refl 37744
law 37774
subst 37773 82 83 3646 37775
subst 37747 37748 37718 37772 37776
mulS 69 1
law 37778
subst 37743 37744 37718 37777 37779
intro 37780
gen 37781
mp 37721 37741 37782
gen 37783
gen 37784
mp 87 37716 37785
intro 37786
* 3399 5
= 37788 1
* 1 18
* 5 3399
= 37791 1
+ 2634 64
+ 12090 6883
= 37794 1
+ 70 64
+ 163 6883
= 37797 13611
spec 66 1 3646
spec 65 5 37799
refl 37796
law 37801
subst 37798 64 59 37800 37802
= 37794 36601
spec 65 17 37799
refl 37793
law 37806
subst 37804 2634 70 37805 37807
subst 37795 37796 77 37803 37808
* 5 128
+ 12090 59
= 37810 37811
spec 73 17 31880
spec 37812 5 37813
subst 37792 37793 77 37809 37814
* 3399 1
* 1 3399
= 37816 37817
spec 66 18 3646
spec 37818 1 37819
subst 37789 37790 77 37815 37820
gen 37821
gen 37822
gen 37823
mp 81 37787 37824
intro 37825
* 17 36726
+ 69 235
= 37827 37828
imp 72 37829
all 37830
* 5 20506
+ 59 14430
= 37832 37833
ind 72
* 17 14872
= 37836 1
= 69 1
+ 59 0
+ 69 0
= 37840 2850
refl 37839
law 37842
subst 37841 0 14430 37736 37843
= 1 37840
add0 59
law 37846
subst 37845 37839 59 37847 37843
subst 37838 37839 37833 37844 37848
= 37836 70
refl 37832
law 37851
subst 37850 20506 1 20511 37852
subst 37837 59 37833 37849 37853
mp 37834 37835 37854
* 127 36741
= 37856 1
* 17 9
* 127 36739
= 37859 1
+ 68 17
* 127 18
+ 37862 127
= 37863 1
+ 71 17
+ 587 163
+ 37866 127
= 37867 1
+ 70 17
+ 69 37869
+ 163 127
+ 587 37871
= 37872 3044
mulS 17 1
law 37874
subst 36444 235 37869 37875 36446
refl 37870
law 37877
subst 37873 37869 235 37876 37878
+ 37866 1
+ 587 13611
= 37880 37881
+ 13913 1
+ 3075 8
= 37883 37884
all 37885
spec 23 69 3646
spec 37886 70 37887
spec 37882 17 37888
subst 37868 37870 37828 37879 37889
= 37863 9590
refl 37861
law 37892
subst 37891 68 71 3646 37893
subst 37864 37865 37828 37890 37894
mulS 17 8
law 37896
subst 37860 37861 37828 37895 37897
= 37856 493
refl 37827
law 37900
subst 37899 36726 9 36744 37901
subst 37857 37858 37828 37898 37902
intro 37903
gen 37904
mp 37831 37855 37905
gen 37906
gen 37907
mp 75 37826 37908
intro 37909
= 236 35640
imp 65 37911
all 37912
= 9623 48
ind 65
= 14430 1
= 1 13863
spec 49 1 3646
refl 48
law 37919
subst 37917 48 0 37918 37920
subst 37916 0 48 37921 37699
mp 37914 37915 37922
= 36523 1
= 37753 1
+ 64 5
= 1 29097
spec 62 1 3646
spec 61 5 37928
refl 35640
law 37930
subst 37927 35640 37926 37929 37931
= 37753 42
refl 37751
law 37934
subst 37933 59 64 3646 37935
subst 37925 37926 35640 37932 37936
subst 37924 37751 35640 37937 37758
intro 37938
gen 37939
mp 37913 37923 37940
gen 37941
mp 67 37910 37942
intro 37943
* 6 208
+ 236 208
= 37945 37946
imp 61 37947
all 37948
+ 9623 0
= 35758 37950
ind 61
= 35762 1
+ 14430 0
= 1 37954
add0 9623
law 37956
refl 37950
law 37958
subst 37955 37950 9623 37957 37959
subst 3653 9623 37950 37960 37729
subst 37953 0 37950 37961 35766
mp 37951 37952 37962
* 183 6
= 37964 1
+ 288 183
= 37966 1
+ 60 6
+ 69 5
+ 37969 183
= 37970 1
+ 60 5
s 37972
+ 37969 17
s 37974
= 37975 1
+ 37751 1
s 37977
+ 37753 5
s 37979
= 37980 1
+ 37751 208
+ 37753 6
= 37983 36947
refl 37982
law 37985
subst 37984 37751 236 37761 37986
= 1 37983
addS 37751 1
law 37989
subst 37988 37982 37978 37990 37986
subst 37981 37982 37946 37987 37991
= 37975 208
+ 37969 1
+ 2850 5
= 37994 37995
+ 683 1
+ 3044 5
= 37997 37998
all 37999
spec 29 59 3646
spec 38000 1 38001
spec 37996 5 38002
refl 37973
law 38004
subst 37993 37972 37977 38003 38005
subst 37976 37978 37946 37992 38006
addS 60 5
law 38008
subst 37971 37973 37946 38007 38009
= 37966 36951
subst 38011 58 60 3646 35882
subst 37967 37968 37946 38010 38012
mulS 6 1
law 38014
subst 37965 35880 37946 38013 38015
intro 38016
gen 38017
mp 37949 37963 38018
gen 38019
mp 63 37944 38020
intro 38021
* 51 208
= 38023 208
imp 56 38024
all 38025
* 51 0
= 38027 0
ind 56
mul0 51
law 38030
mp 38028 38029 38031
* 51 6
= 38033 1
+ 55 51
+ 253 51
= 38036 1
+ 55 0
s 38038
+ 253 0
s 38040
= 38041 1
subst 20521 55 1 3646 20523
= 38041 208
add0 55
law 38045
refl 38039
law 38047
subst 38044 38038 55 38046 38048
subst 38042 20490 208 38043 38049
addS 55 0
law 38051
subst 38037 38039 208 38050 38052
mulS 51 1
law 38054
subst 38034 38035 208 38053 38055
intro 38056
gen 38057
mp 38026 38032 38058
mp 57 38022 38059
intro 38060
= 24244 1
+ 9623 1
+ 14430 5
= 38064 1
= 38064 13
refl 38063
law 38067
subst 38066 9623 0 37699 38068
subst 38065 2 1 13860 38069
mulS 1 0
law 38071
subst 38062 38063 1 38070 38072
gen 38073
mp 54 38061 38074
intro 38075
* 0 208
= 38077 0
imp 49 38078
all 38079
* 0 0
= 38081 0
ind 49
mul0 0
law 38084
mp 38082 38083 38085
* 0 6
= 38087 1
+ 48 0
+ 13863 0
= 38090 1
add0 48
law 38092
subst 38091 48 0 3646 38093
mulS 0 1
law 38095
subst 38088 38089 0 38094 38096
intro 38097
gen 38098
mp 38080 38086 38099
mp 50 38076 38100
intro 38101
= 128 25
imp 38103 19273
= 143 8
imp 38105 13932
all 38106
spec 40 17 3646
spec 38107 5 38108
spec 38104 1 38109
= 150 1
= 15253 1
spec 14 5 20501
subst 38112 13 8 38113 3646
subst 38111 42 8 38114 15283
mp 36 38110 38115
intro 38116
gen 38117
gen 38118
gen 38119
mp 47 38102 38120
intro 38121
+ 17 208
= 38123 36726
imp 38124 37
imp 38 38125
all 38126
= 14872 20506
imp 38128 119
ind 38
subst 37664 20506 1 20511 3646
subst 3090 14872 1 38131 36963
intro 38132
mp 38129 38130 38133
= 36999 9
inj 25 8
law 38136
+ 127 6
= 38138 1
subst 38139 36726 9 36744 3646
= 1 38138
addS 17 1
law 38142
refl 38123
law 38144
subst 38141 38123 36999 38143 38145
subst 37002 38123 9 38140 38146
mp 38135 38137 38147
mp 36 3646 38148
intro 38149
intro 38150
gen 38151
mp 38127 38134 38152
gen 38153
gen 38154
mp 41 38122 38155
intro 38156
+ 127 18
= 38158 1
+ 3399 5
= 38160 1
+ 15693 1
+ 15819 1
= 38163 32461
spec 31743 17 31744
spec 38164 1 38165
= 38160 13
spec 9591 5 9592
refl 19
law 38169
subst 38167 18 15693 38168 38170
subst 38161 38162 31 38166 38171
= 1 38160
+ 3399 1
= 38174 32460
spec 18806 5 18807
spec 38175 1 38176
subst 38173 19 20 38177 38170
subst 38159 19 31 38172 38178
gen 38179
gen 38180
gen 38181
mp 35 38157 38182
intro 38183
+ 17 13
+ 150 17
= 1 38186
spec 18806 1 18807
spec 31742 5 38188
refl 26
law 38190
subst 38187 26 38185 38189 38191
= 38158 128
refl 20
law 38194
subst 38193 8 13 15719 38195
subst 38159 38185 26 38192 38196
subst 38161 20 26 38197 38177
gen 38198
gen 38199
gen 38200
mp 30 38184 38201
intro 38202
+ 18 208
+ 17 36726
= 38204 38205
imp 21 38206
all 38207
+ 8 0
+ 5 20506
= 38209 38210
ind 21
+ 18 0
= 38213 1
= 18 25
= 1 14872
refl 20506
law 38217
subst 38216 20506 1 20511 38218
subst 38215 1 20506 38219 9963
add0 8
law 38221
subst 38214 8 38210 38220 38222
mp 38211 38212 38223
+ 3399 6
= 38225 1
s 19
s 38160
= 38228 1
s 20
s 38158
= 38231 1
+ 17 9
+ 127 36739
= 38234 128
refl 38233
law 38236
subst 38235 9 36726 36747 38237
= 1 38234
addS 17 8
law 38240
subst 38239 38233 38230 38241 38237
subst 38232 38233 38205 38238 38242
= 38228 208
refl 38227
law 38245
subst 38244 19 20 3646 38246
subst 38229 38230 38205 38243 38247
addS 18 1
law 38249
subst 38226 38227 38205 38248 38250
intro 38251
gen 38252
mp 38208 38224 38253
gen 38254
gen 38255
mp 24 38203 38256
intro 38257
= 36726 34144
imp 14 38259
all 38260
= 20506 2
ind 14
= 1 15757
refl 2
law 38265
subst 38264 2 1 13860 38266
subst 37662 1 2 38267 20511
mp 38262 38263 38268
s 13
= 1 34147
spec 11 1 3646
spec 10 5 38272
subst 38271 34144 38270 38273 34192
= 36739 208
refl 9
law 38276
subst 38275 8 13 3646 38277
subst 36740 38270 34144 38274 38278
subst 36959 9 34144 38279 36744
intro 38280
gen 38281
mp 38261 38269 38282
gen 38283
mp 16 38258 38284
intro 38285
+ 6 208
s 36726
= 38287 38288
imp 10 38289
all 38290
+ 208 0
= 38292 20507
ind 10
+ 6 0
= 38295 1
subst 36904 1 20506 38219 36923
add0 208
law 38298
subst 38296 208 20507 38297 38299
mp 38293 38294 38300
+ 183 6
= 38302 1
s 7
s 34150
= 38305 1
s 9
s 36739
= 38308 208
refl 38307
law 38310
subst 38309 9 36726 36747 38311
= 38305 208
refl 38304
law 38314
subst 38313 7 9 3646 38315
subst 38306 38307 38288 38312 38316
addS 6 1
law 38318
subst 38303 38304 38288 38317 38319
intro 38320
gen 38321
mp 38291 38301 38322
gen 38323
mp 12 38286 38324
intro 38325
+ 0 208
= 38327 208
imp 3 38328
all 38329
+ 0 0
= 38331 0
ind 3
mp 38332 38333 9959
+ 0 6
= 38335 1
s 2
s 15757
= 38338 208
refl 38337
law 38340
subst 38339 2 1 3646 38341
addS 0 1
law 38343
subst 38336 38337 208 38342 38344
intro 38345
gen 38346
mp 38330 38334 38347
mp 4 38326 38348"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 6
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 12
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 7
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 12
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 5
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 1
theorem result21 : part21.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part21.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 6 result14
    (link Peanis.Theory.pa target part14.rest 6 result15
    (link Peanis.Theory.pa target part15.rest 12 result16
    (link Peanis.Theory.pa target part16.rest 7 result17
    (link Peanis.Theory.pa target part17.rest 6 result18
    (link Peanis.Theory.pa target part18.rest 12 result19
    (link Peanis.Theory.pa target part19.rest 5 result20
    (link Peanis.Theory.pa target part20.rest 1 result21 bodyOk))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n1) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n2) → False)) → False) → (n4 = 0)) → ((((∀ n7 : Nat, (((n2 + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n2 + n7) = n1) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n4) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n4 = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n4) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n4 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n2) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → ((∀ n7 : Nat, (((n3 + n7) = (n5 + n6)) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n8)))))))) ∧ ((n8 * n7) = n1))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n1 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → False) → (n3 = 0))) → ((((∃ n7 : Nat, (((Nat.succ n1) + n7) = n2)) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((n2 + n7) = n1)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n2 + n7) = n1) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n4) = n8))))))))))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n4 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = n4))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n4 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → False) → (n5 = 0))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n2))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n2 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → False) → (n6 = 0))) → (∃ n7 : Nat, ((n3 + n7) = (n5 + n6)))))))))))))))) :=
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
