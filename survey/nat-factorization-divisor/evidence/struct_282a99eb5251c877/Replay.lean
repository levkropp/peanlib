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
= 0 1
bot
imp 2 3
v n0
= 5 1
imp 6 3
s 1
s 8
+ 9 5
= 10 0
imp 11 3
all 12
imp 13 3
* 0 5
v n2
= 15 16
imp 17 3
all 18
imp 19 3
= 5 8
imp 21 3
= 5 0
imp 22 23
imp 20 24
all 25
imp 26 3
imp 14 27
imp 28 3
v n3
= 10 30
imp 31 3
all 32
imp 33 3
v n4
= 15 35
imp 36 3
all 37
imp 38 3
= 5 30
imp 22 40
imp 39 41
all 42
imp 43 3
imp 34 44
imp 45 3
+ 35 5
= 47 8
imp 48 3
all 49
imp 50 3
= 16 1
imp 51 52
v n5
= 54 1
imp 55 52
* 8 0
s 57
= 10 58
imp 59 3
all 60
imp 61 3
* 5 58
+ 63 8
= 16 64
imp 65 3
all 66
imp 67 3
imp 68 3
imp 62 69
imp 70 3
s 16
+ 72 5
v n8
= 73 74
imp 75 3
all 76
imp 77 3
s 0
+ 79 5
* 72 30
s 81
= 80 82
imp 83 3
all 84
imp 85 3
* 5 82
+ 87 0
= 35 88
imp 89 3
all 90
imp 91 3
imp 92 3
imp 86 93
imp 94 3
v n9
* 0 96
s 97
+ 98 5
s 72
* 100 30
s 101
= 99 102
imp 103 3
all 104
imp 105 3
* 5 102
+ 107 97
= 35 108
imp 109 3
all 110
imp 111 3
imp 112 3
imp 106 113
imp 114 3
imp 95 115
imp 78 116
all 117
all 118
s 30
+ 120 5
v n6
s 122
* 123 0
s 124
= 121 125
imp 126 3
all 127
imp 128 3
* 5 125
+ 130 30
= 16 131
imp 132 3
all 133
imp 134 3
imp 135 3
imp 129 136
imp 137 3
imp 138 3
imp 119 139
imp 140 3
imp 141 3
imp 71 142
imp 143 3
imp 144 3
all 145
imp 146 3
imp 147 3
all 148
imp 149 3
* 5 0
= 151 122
imp 152 3
imp 150 153
imp 154 3
imp 155 3
all 156
imp 157 3
= 10 35
imp 159 3
all 160
imp 161 3
imp 55 3
* 35 5
= 164 0
imp 165 3
all 166
imp 167 3
imp 168 3
imp 163 169
imp 162 170
imp 171 3
imp 158 172
imp 173 3
imp 174 3
imp 56 175
imp 176 3
imp 177 3
imp 53 178
imp 179 3
imp 180 3
all 181
imp 182 3
imp 46 183
imp 46 3
imp 185 2
imp 186 3
imp 184 187
imp 188 3
imp 51 2
= 35 1
imp 191 2
v n7
= 73 193
imp 194 3
all 195
imp 196 3
imp 197 116
all 198
all 199
s 54
* 201 0
s 202
= 121 203
imp 204 3
all 205
imp 206 3
* 5 203
+ 208 30
= 16 209
imp 210 3
all 211
imp 212 3
imp 213 3
imp 207 214
imp 215 3
imp 216 3
imp 200 217
imp 218 3
imp 219 3
imp 71 220
imp 221 3
imp 222 3
all 223
imp 224 3
imp 225 3
all 226
imp 227 3
= 151 54
imp 229 3
imp 228 230
imp 231 3
imp 232 3
all 233
imp 234 3
imp 191 3
imp 236 169
imp 162 237
imp 238 3
imp 235 239
imp 240 3
imp 241 3
imp 192 242
imp 243 3
imp 244 3
imp 190 245
imp 246 3
imp 247 3
all 248
imp 249 3
imp 46 250
imp 185 6
imp 252 3
imp 251 253
imp 254 3
+ 16 5
= 256 0
imp 257 3
all 258
imp 259 3
imp 255 260
imp 189 261
all 262
all 263
imp 29 264
all 265
* 16 5
= 267 0
imp 268 3
all 269
imp 270 3
imp 266 271
imp 271 266
imp 273 3
imp 272 274
imp 275 3
imp 7 276
imp 4 277
all 278
all 279"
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
imp 188 123
all 246
all 247
s 51
+ 249 1
= 250 5
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
= 1 51
imp 259 89
= 1 5
imp 260 261
imp 258 262
all 263
imp 264 89
imp 254 265
imp 266 89
imp 267 89
imp 261 89
imp 269 89
imp 260 270
imp 271 89
imp 272 89
imp 258 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 268 278
imp 254 279
all 280
= 48 5
imp 282 89
all 283
imp 284 89
imp 285 206
all 286
= 70 5
imp 288 89
all 289
imp 290 89
= 5 0
imp 292 89
imp 207 293
imp 291 294
all 295
all 296
+ 51 1
= 298 5
imp 299 89
all 300
imp 301 89
= 25 69
imp 303 89
all 304
imp 305 89
imp 302 306
all 307
all 308
imp 207 123
imp 291 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 254 318
imp 319 89
imp 320 89
imp 258 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 268 326
imp 254 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 291 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 298 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 268
imp 419 420
imp 291 421
all 422
all 423
= 250 17
imp 425 89
all 426
imp 427 89
imp 201 268
imp 428 429
imp 291 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 298 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 254 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 254 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 258 89
imp 493 494
imp 254 495
all 496
imp 497 89
imp 254 498
imp 499 89
imp 267 500
imp 500 267
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 254 512
all 513
= 1 17
imp 260 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 250 249
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
= 1 249
imp 260 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 267 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 260 546
all 547
* 51 5
s 549
= 250 550
imp 551 89
all 552
imp 553 89
* 1 550
+ 555 51
= 17 556
imp 557 89
all 558
imp 559 89
imp 560 89
imp 554 561
imp 562 89
= 184 0
imp 564 89
all 565
imp 566 89
* 183 127
s 568
= 7 569
imp 570 89
all 571
imp 572 89
* 1 569
+ 574 5
= 142 575
imp 576 89
all 577
imp 578 89
imp 579 89
imp 573 580
imp 581 89
v n5
* 5 583
s 584
+ 585 1
s 183
* 587 127
s 588
= 586 589
imp 590 89
all 591
imp 592 89
* 1 589
+ 594 584
= 142 595
imp 596 89
all 597
imp 598 89
imp 599 89
imp 593 600
imp 601 89
imp 582 602
imp 567 603
all 604
all 605
imp 563 89
imp 606 607
imp 608 89
imp 609 89
imp 563 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 615 89
all 616
imp 617 89
all 618
= 298 6
imp 620 89
all 621
imp 622 89
all 623
= 298 69
imp 625 89
all 626
imp 627 89
imp 302 628
imp 443 629
all 630
all 631
= 330 69
imp 633 89
all 634
imp 635 89
imp 334 636
all 637
all 638
all 639
= 8 127
imp 641 89
all 642
imp 643 89
imp 644 258
imp 302 645
all 646
imp 136 89
imp 647 648
imp 649 89
imp 650 89
imp 302 651
imp 652 89
imp 653 89
all 654
imp 655 89
all 656
all 657
= 7 394
imp 659 89
all 660
imp 661 89
* 394 1
+ 663 5
= 664 17
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
imp 671 89
all 672
imp 673 89
all 674
all 675
* 569 1
+ 677 5
= 678 142
imp 679 89
all 680
imp 681 89
imp 682 89
imp 573 683
imp 684 89
imp 685 582
all 686
all 687
all 688
all 689
imp 582 89
all 691
imp 692 89
all 693
all 694
all 695
imp 302 212
all 697
* 5 365
s 699
= 58 700
imp 701 89
all 702
imp 703 89
imp 302 704
all 705
* 127 17
* 707 59
* 163 70
= 708 709
all 710
all 711
all 712
all 713
= 298 142
imp 715 89
all 716
imp 717 89
= 8 142
imp 719 89
all 720
imp 721 89
= 59 583
imp 723 89
all 724
imp 725 89
imp 722 726
imp 302 727
all 728
= 25 127
imp 730 89
all 731
imp 732 89
* 183 583
s 734
* 735 5
* 394 583
s 737
* 738 1
s 739
= 736 740
imp 741 89
all 742
imp 743 89
imp 744 89
all 745
imp 746 89
imp 317 747
imp 733 748
imp 729 749
imp 718 750
all 751
all 752
all 753
all 754
s 70
* 5 756
+ 757 1
* 17 758
s 759
s 69
* 761 756
= 760 762
all 763
all 764
all 765
imp 219 510
imp 302 767
all 768
= 7 127
imp 770 89
all 771
imp 772 89
* 6 142
s 774
* 775 1
* 394 142
s 777
* 778 17
s 779
= 776 780
imp 781 89
all 782
imp 783 89
imp 773 784
all 785
imp 786 89
all 787
imp 788 89
imp 769 789
imp 443 790
all 791
all 792
s 663
+ 707 5
* 794 795
+ 17 796
* 1 795
+ 798 17
* 799 394
+ 800 5
= 797 801
all 802
all 803
all 804
all 805
= 184 778
imp 807 89
all 808
imp 809 89
* 1 778
+ 811 17
= 583 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 810 817
imp 818 89
* 778 1
= 820 5
imp 821 89
all 822
imp 823 89
+ 583 5
= 825 812
imp 826 89
all 827
imp 828 89
imp 829 89
imp 810 830
imp 831 89
imp 824 832
imp 819 833
all 834
all 835
all 836
all 837
all 838
= 298 127
imp 840 89
all 841
imp 842 89
= 59 142
imp 844 89
all 845
imp 846 89
imp 644 847
imp 302 848
all 849
= 5 812
imp 851 89
all 852
imp 853 89
imp 854 89
imp 810 855
imp 856 89
= 184 583
imp 858 89
all 859
imp 860 89
v n6
* 183 862
s 863
= 7 864
imp 865 89
all 866
imp 867 89
v n7
* 1 864
+ 870 5
= 869 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 868 876
imp 877 89
= 127 871
imp 879 89
all 880
imp 881 89
imp 882 89
imp 868 883
imp 884 89
imp 878 885
imp 861 886
all 887
all 888
imp 889 89
imp 857 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 644 895
imp 850 896
imp 843 897
all 898
all 899
all 900
all 901
imp 582 722
all 903
all 904
all 905
all 906
s 583
= 435 908
imp 909 89
all 910
imp 911 89
* 434 5
+ 913 127
= 914 583
* 434 1
+ 916 17
= 917 583
imp 918 219
imp 915 919
imp 912 920
all 921
all 922
all 923
all 924
all 925
all 926
= 184 394
imp 928 89
all 929
imp 930 89
+ 663 17
= 932 142
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
= 664 142
imp 940 89
all 941
imp 942 89
imp 943 89
imp 662 944
imp 945 89
imp 946 119
imp 939 947
all 948
all 949
all 950
all 951
imp 582 685
all 953
all 954
all 955
all 956
= 7 778
imp 958 89
all 959
imp 960 89
+ 811 5
= 583 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 961 967
imp 968 89
imp 969 119
imp 819 970
all 971
all 972
all 973
all 974
all 975
= 143 5
imp 977 89
all 978
imp 979 89
* 183 142
s 981
= 7 982
imp 983 89
all 984
imp 985 89
* 1 982
+ 987 5
= 127 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 986 993
imp 994 89
imp 878 995
imp 861 996
all 997
all 998
imp 999 89
all 1000
imp 1001 89
imp 980 1002
imp 647 1003
imp 302 1004
all 1005
all 1006
all 1007
all 1008
s 913
= 480 1010
imp 1011 89
all 1012
imp 1013 89
* 1 1010
+ 1015 127
= 17 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1014 1021
imp 1022 89
= 184 862
imp 1024 89
all 1025
imp 1026 89
* 183 869
s 1028
= 7 1029
imp 1030 89
all 1031
imp 1032 89
v n8
* 1 1029
+ 1035 5
= 1034 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1033 1041
imp 1042 89
imp 1043 582
imp 1027 1044
all 1045
all 1046
imp 1047 89
imp 1023 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
all 1056
all 1057
all 1058
all 1059
* 183 1034
s 1061
= 7 1062
imp 1063 89
all 1064
imp 1065 89
v n9
* 1 1062
+ 1068 5
= 1067 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1066 1074
imp 1075 89
imp 1076 878
imp 861 1077
all 1078
all 1079
= 184 127
imp 1081 89
all 1082
imp 1083 89
= 583 988
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 986 1089
imp 1090 89
imp 1091 878
imp 1084 1092
imp 1080 1093
all 1094
all 1095
all 1096
all 1097
all 1098
all 1099
all 1100
* 5 869
s 1102
+ 1103 1
= 1104 589
imp 1105 89
all 1106
imp 1107 89
+ 594 1102
= 142 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1108 1114
imp 1115 89
imp 582 1116
imp 1027 1117
all 1118
all 1119
imp 1023 89
imp 1120 1121
imp 1122 89
imp 1123 89
imp 563 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
s 862
= 184 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 1117
all 1138
all 1139
* 127 583
s 1141
+ 1142 1
s 434
* 1144 5
s 1145
= 1143 1146
imp 1147 89
all 1148
imp 1149 89
* 1 1146
+ 1151 1141
= 17 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1150 1157
imp 1158 89
imp 1159 89
imp 1140 1160
imp 1161 89
imp 1162 89
imp 563 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1132 1171
all 1172
all 1173
all 1174
= 143 51
imp 1176 89
all 1177
imp 1178 89
imp 1179 292
= 17 0
imp 1181 292
= 184 869
imp 1183 89
all 1184
imp 1185 89
* 5 1067
s 1187
+ 1188 1
= 1189 589
imp 1190 89
all 1191
imp 1192 89
+ 594 1187
= 142 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 1193 1199
imp 1200 89
imp 582 1201
imp 1186 1202
all 1203
all 1204
* 908 5
s 1206
= 480 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 127
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1205 1221
imp 1222 89
imp 1223 89
imp 563 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
= 64 127
imp 1233 89
imp 1232 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
= 250 142
imp 1240 89
all 1241
imp 1242 89
imp 1181 89
* 142 1
= 1245 5
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1244 1250
imp 1243 1251
imp 1252 89
imp 1239 1253
imp 1254 89
imp 1255 89
imp 1182 1256
imp 1257 89
imp 1258 89
imp 1180 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
all 1267
all 1268
= 128 51
imp 1270 89
all 1271
imp 1272 89
imp 1273 292
= 127 0
imp 1275 292
* 5 1034
s 1277
+ 1278 1
= 1279 589
imp 1280 89
all 1281
imp 1282 89
+ 594 1277
= 142 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1283 1289
imp 1290 89
imp 582 1291
imp 1186 1292
all 1293
all 1294
imp 1295 1221
imp 1296 89
imp 1297 89
imp 563 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
= 64 142
imp 1307 89
imp 1306 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
= 250 127
imp 1314 89
all 1315
imp 1316 89
imp 1275 89
imp 338 89
imp 1318 1319
imp 1317 1320
imp 1321 89
imp 1313 1322
imp 1323 89
imp 1324 89
imp 1276 1325
imp 1326 89
imp 1327 89
imp 1274 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 521 1333
imp 521 89
imp 1335 206
imp 1336 89
imp 1334 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
all 1342
all 1343
imp 1132 89
all 1345
imp 1346 89
all 1347
all 1348
* 5 862
s 1350
+ 1351 1
= 1352 589
imp 1353 89
all 1354
imp 1355 89
+ 594 1350
= 142 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1356 1362
imp 1363 89
imp 582 1364
imp 567 1365
all 1366
all 1367
= 480 550
imp 1369 89
all 1370
imp 1371 89
+ 555 127
= 17 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1368 1381
imp 1382 89
imp 1383 89
imp 563 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 259
all 1393
all 1394
= 480 1146
imp 1396 89
all 1397
imp 1398 89
+ 1151 127
= 17 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1399 1405
imp 1406 89
imp 1407 89
imp 1140 1408
imp 1409 89
imp 1410 89
imp 563 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
* 1 127
= 5 1420
imp 1421 89
imp 1306 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1419 1427
all 1428
all 1429
all 1430
= 435 1207
imp 1432 89
all 1433
imp 1434 89
+ 1212 142
= 17 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1435 1441
imp 1442 89
imp 1443 89
imp 1295 1444
imp 1445 89
imp 1446 89
imp 563 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1306 119
imp 1455 1456
all 1457
all 1458
all 1459
all 1460
imp 1027 1202
all 1462
all 1463
imp 1464 1121
imp 1465 89
imp 1466 89
imp 563 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
+ 1034 862
= 184 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 1202
all 1481
all 1482
* 583 127
s 1484
+ 1485 1
+ 862 142
s 1487
* 1488 5
s 1489
= 1486 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 1484
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 89
imp 1483 1504
imp 1505 89
imp 1506 89
imp 563 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1475 1515
all 1516
all 1517
imp 1132 1518
all 1519
all 1520
all 1521
= 184 1034
imp 1523 89
all 1524
imp 1525 89
imp 1526 1202
all 1527
all 1528
* 1133 5
s 1530
= 435 1531
imp 1532 89
all 1533
imp 1534 89
* 1 1531
+ 1536 142
= 17 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1535 1542
imp 1543 89
imp 1544 89
imp 1529 1545
imp 1546 89
imp 1547 89
imp 563 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1232 291
imp 1556 1557
imp 147 1558
all 1559
all 1560
all 1561
all 1562
all 1563
* 707 1
= 1565 163
imp 1566 89
all 1567
imp 1568 89
imp 1569 291
imp 1244 1570
all 1571
all 1572
all 1573
= 250 583
imp 1575 89
all 1576
imp 1577 89
v n10
* 5 1579
s 1580
+ 1581 1
= 1582 589
imp 1583 89
all 1584
imp 1585 89
+ 594 1580
= 142 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1586 1592
imp 1593 89
imp 582 1594
imp 1186 1595
all 1596
all 1597
imp 1598 1221
imp 1599 89
imp 1600 89
imp 563 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 1233
all 1610
* 583 1
= 1612 5
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
= 184 1067
imp 1618 89
all 1619
imp 1620 89
imp 1621 1595
all 1622
all 1623
s 869
* 1625 5
s 1626
= 480 1627
imp 1628 89
all 1629
imp 1630 89
* 1 1627
+ 1632 127
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1631 1638
imp 1639 89
imp 1640 89
imp 1624 1641
imp 1642 89
imp 1643 89
imp 563 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 847
all 1653
= 143 17
imp 1655 89
all 1656
imp 1657 89
imp 1654 1658
imp 1658 1654
imp 1660 89
imp 1659 1661
imp 1662 89
imp 1617 1663
imp 1611 1664
imp 1244 1665
imp 1578 1666
all 1667
all 1668
all 1669
all 1670
all 1671
+ 583 1
= 1673 51
imp 1674 89
all 1675
imp 1676 89
imp 1677 1181
imp 1275 1181
imp 1526 1595
all 1680
all 1681
= 480 1531
imp 1683 89
all 1684
imp 1685 89
+ 1536 127
= 17 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 1694 89
imp 1682 1695
imp 1696 89
imp 1697 89
imp 563 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
* 1 17
= 1707 142
imp 1708 89
imp 1706 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
= 1612 17
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1318 1719
imp 1578 1720
imp 1721 89
imp 1714 1722
imp 1723 89
imp 1724 89
imp 1679 1725
imp 1726 89
imp 1727 89
imp 1678 1728
imp 1729 89
imp 1232 1233
imp 1730 1731
all 1732
all 1733
all 1734
all 1735
all 1736
all 1731
imp 1261 1738
all 1739
all 1740
all 1741
all 1742
imp 1261 1252
all 1744
all 1745
all 1746
all 1747
imp 1232 847
all 1749
imp 1261 1750
all 1751
all 1752
all 1753
all 1754
= 0 0
imp 1756 292
= 64 0
imp 1758 89
imp 1306 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1756 89
imp 1765 1319
imp 1317 1766
imp 1767 89
imp 1764 1768
imp 1769 89
imp 1770 89
imp 1757 1771
imp 1772 89
imp 1773 89
imp 1274 1774
imp 1775 89
imp 1776 292
all 1777
all 1778
all 1779
imp 1261 1180
all 1781
all 1782
all 1783
all 1784
+ 862 1
= 1786 51
imp 1787 89
all 1788
imp 1789 89
imp 1790 1275
= 142 0
imp 1792 1275
v n11
* 5 1794
s 1795
+ 1796 1
= 1797 589
imp 1798 89
all 1799
imp 1800 89
+ 594 1795
= 142 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1801 1807
imp 1808 89
imp 582 1809
imp 1621 1810
all 1811
all 1812
imp 1813 1641
imp 1814 89
imp 1815 89
imp 563 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
= 1420 583
imp 1825 89
imp 1824 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
= 250 862
imp 1832 89
all 1833
imp 1834 89
imp 1792 89
* 862 1
= 1837 127
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1836 1842
imp 1835 1843
imp 1844 89
imp 1831 1845
imp 1846 89
imp 1847 89
imp 1793 1848
imp 1849 89
imp 1850 89
imp 1791 1851
imp 1852 89
imp 1790 292
imp 1792 292
imp 1186 1810
all 1856
all 1857
imp 1858 1221
imp 1859 89
imp 1860 89
imp 563 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
= 64 583
imp 1870 89
imp 1869 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
= 1837 5
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1836 1881
imp 1835 1882
imp 1883 89
imp 1876 1884
imp 1885 89
imp 1886 89
imp 1855 1887
imp 1888 89
imp 1889 89
imp 1854 1890
imp 1891 89
= 127 5
imp 1892 1893
imp 1853 1894
all 1895
all 1896
all 1897
all 1898
all 1899
all 1900
imp 291 89
imp 1264 206
all 1903
imp 1902 1904
all 1905
all 1906
imp 1339 206
all 1908
imp 494 1909
all 1910
all 1911
imp 1339 302
all 1913
imp 1914 258
all 1915
all 1916
imp 1306 258
all 1918
imp 1677 292
imp 1609 1234
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1244 1617
imp 1578 1926
imp 1927 89
imp 1925 1928
imp 1929 89
imp 1930 89
imp 1182 1931
imp 1932 89
imp 1933 89
imp 1920 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 136
all 1940
imp 1919 1941
imp 1941 1919
imp 1943 89
imp 1942 1944
imp 1945 89
imp 207 1946
imp 1317 1947
all 1948
all 1949
all 1950
imp 1706 1308
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1318 1617
imp 1578 1957
imp 1958 89
imp 1956 1959
imp 1960 89
imp 1961 89
imp 1679 1962
imp 1963 89
imp 1964 89
imp 1678 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1609 1308
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 1959
imp 1976 89
imp 1977 89
imp 1276 1978
imp 1979 89
imp 1980 89
imp 1920 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 119
imp 1970 1987
all 1988
all 1989
all 1990
all 1991
= 1 127
imp 260 1993
imp 847 1994
all 1995
imp 1996 89
imp 1317 1997
imp 1998 89
= 1 142
imp 260 2000
imp 726 2001
all 2002
imp 2003 89
imp 1243 2004
imp 2005 89
imp 2006 1939
imp 2006 89
imp 2008 206
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 136
all 2013
imp 1919 2014
imp 2014 1919
imp 2016 89
imp 2015 2017
imp 2018 89
imp 207 2019
imp 1999 2020
all 2021
all 2022
all 2023
= 184 51
imp 2025 89
all 2026
imp 2027 89
imp 2028 603
all 2029
all 2030
* 249 5
s 2032
= 480 2033
imp 2034 89
all 2035
imp 2036 89
* 1 2033
+ 2038 127
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
imp 2046 89
imp 2031 2047
imp 2048 89
imp 2049 89
imp 563 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
all 2058
imp 1999 1264
imp 1999 89
imp 2061 206
imp 2062 89
imp 2060 2063
imp 2064 89
imp 2065 302
all 2066
imp 291 2067
imp 2067 291
imp 2069 89
imp 2068 2070
imp 2071 89
imp 207 2072
imp 521 2073
all 2074
all 2075
imp 258 1914
imp 293 2077
imp 267 2078
all 2079
all 2080
imp 1892 89
all 2082
imp 2083 89
imp 2084 515
all 2085
imp 1261 2086
all 2087
all 2088
all 2089
all 2090
imp 231 89
all 2092
imp 2093 89
imp 2094 206
all 2095
imp 258 258
imp 102 2097
all 2098
imp 2099 89
imp 92 2100
imp 2101 89
imp 2102 89
imp 102 2103
imp 2104 89
all 2105
+ 69 1
= 2107 127
imp 2108 89
imp 773 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 302 2117
all 2118
all 2119
imp 1181 1993
+ 330 5
= 2122 142
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 773 2127
imp 2128 89
imp 843 2129
imp 2130 89
imp 2121 2131
imp 2132 89
imp 2111 2133
all 2134
all 2135
all 2136
all 2137
imp 292 515
+ 70 5
= 2140 127
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 317 2145
imp 2146 89
imp 443 2147
imp 2148 89
imp 2139 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
all 2154
all 2155
imp 510 258
imp 847 2157
all 2158
imp 2159 89
imp 258 2160
imp 2161 89
imp 2162 89
imp 510 2163
imp 2164 89
imp 847 258
imp 510 2166
all 2167
imp 2168 89
imp 510 2169
imp 2170 89
imp 2171 89
imp 258 2172
imp 2173 89
imp 2165 2174
all 2175
all 2176
all 2177
= 330 18
imp 2179 89
all 2180
imp 2181 89
imp 2182 338
imp 334 2183
all 2184
all 2185
all 2186
imp 2182 334
imp 338 2188
all 2189
all 2190
all 2191
+ 17 163
+ 0 330
= 2193 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 291
all 2202
all 2203
* 583 5
+ 142 2205
+ 127 1612
= 2206 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
+ 127 2205
+ 17 1612
= 2215 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
= 2206 2216
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2223 2230
imp 2214 2231
all 2232
all 2233
all 2234
all 2235
* 142 5
+ 127 2237
+ 17 1245
= 2238 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
+ 17 2237
+ 127 1245
= 2247 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2246 2255
all 2256
all 2257
all 2258
= 1245 127
imp 2260 89
all 2261
imp 2262 89
imp 2246 2223
imp 2263 2264
all 2265
all 2266
all 2267
all 2268
imp 291 2201
all 2270
all 2271
imp 726 258
imp 847 2273
all 2274
imp 2275 89
imp 847 2276
imp 2277 89
imp 2278 89
imp 510 2279
imp 2280 89
imp 510 2273
all 2282
imp 2283 89
imp 847 2284
imp 2285 89
imp 2286 89
imp 258 2287
imp 2288 89
imp 2281 2289
imp 2214 2290
all 2291
all 2292
all 2293
all 2294
= 7 142
imp 2296 89
all 2297
imp 2298 89
+ 707 1
= 2300 142
imp 2301 89
imp 2299 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 843 2307
imp 2308 89
imp 1182 2309
imp 2310 89
imp 2111 2311
all 2312
all 2313
all 2314
all 2315
imp 292 206
imp 443 2114
imp 2318 89
imp 2317 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
all 2324
all 2325
= 480 583
imp 2327 89
all 2328
imp 2329 89
* 142 127
+ 2331 17
= 2332 583
imp 2333 89
imp 2330 2334
imp 2335 89
= 7 583
imp 2337 89
all 2338
imp 2339 89
+ 2237 1
= 2341 583
imp 2342 89
imp 2340 2343
imp 2344 89
= 17 1
imp 2346 89
imp 1893 2347
imp 2348 89
imp 2345 2349
imp 2336 2350
all 2351
all 2352
all 2353
all 2354
all 2355
all 2356
imp 2133 2111
imp 2311 2358
imp 843 2359
all 2360
all 2361
all 2362
all 2363
imp 2133 2108
imp 2311 2365
all 2366
all 2367
all 2368
all 2369
+ 142 330
= 2193 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2151 2378
all 2379
all 2380
all 2381
= 5 17
imp 1275 2383
= 184 142
imp 2385 89
all 2386
imp 2387 89
+ 1245 17
= 2389 127
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2388 2394
imp 2395 89
imp 718 2396
imp 2397 89
imp 2384 2398
imp 2399 89
imp 726 2166
all 2401
imp 2402 89
imp 510 2403
imp 2404 89
imp 2405 89
imp 847 2406
imp 2407 89
imp 2289 2408
imp 2400 2409
all 2410
all 2411
all 2412
all 2413
imp 2165 89
all 2415
imp 2416 89
imp 733 2417
all 2418
all 2419
all 2420
all 2417
all 2422
imp 291 1569
all 2424
all 2425
all 2426
= 330 583
imp 2428 89
all 2429
imp 2430 89
= 330 142
imp 2432 89
all 2433
imp 2434 89
= 59 862
imp 2436 89
all 2437
imp 2438 89
imp 726 847
imp 2439 2440
all 2441
imp 2442 89
imp 2435 2443
imp 2444 89
imp 2445 89
imp 2431 2446
imp 2447 89
* 17 583
= 59 2449
imp 2450 89
all 2451
imp 2452 89
* 17 142
= 59 2454
imp 2455 89
all 2456
imp 2457 89
* 17 127
= 59 2459
imp 2460 89
all 2461
imp 2462 89
imp 2458 2463
imp 2453 2464
imp 2448 2465
all 2466
all 2467
all 2468
all 2469
all 2470
imp 119 291
all 2472
all 2473
imp 258 259
imp 510 2475
all 2476
= 55 17
imp 2478 89
all 2479
imp 2480 89
= 59 51
imp 2482 89
all 2483
imp 2484 89
imp 258 2485
imp 510 2486
all 2487
imp 2488 89
imp 97 2489
imp 2490 89
imp 2491 89
imp 2481 2492
imp 2493 89
imp 2477 2494
all 2495
all 2496
imp 510 259
imp 258 2498
all 2499
= 59 707
imp 2501 89
all 2502
imp 2503 89
imp 2504 510
imp 510 2504
imp 2506 89
imp 2505 2507
imp 2508 89
imp 2500 2509
all 2510
all 2511
all 2512
imp 847 259
imp 258 2514
all 2515
imp 2504 258
imp 258 2504
imp 2518 89
imp 2517 2519
imp 2520 89
imp 2516 2521
all 2522
all 2523
all 2524
imp 334 89
imp 636 89
imp 1319 2527
imp 2526 2528
imp 1999 2529
all 2530
all 2531
all 2532
= 250 869
imp 2534 89
all 2535
imp 2536 89
= 59 1034
imp 2538 89
all 2539
imp 2540 89
= 1 869
imp 260 2542
imp 2541 2543
all 2544
imp 2545 89
imp 2537 2546
imp 2547 89
= 583 0
imp 2549 89
+ 869 1
= 2551 51
imp 2552 89
all 2553
imp 2554 89
imp 2555 1275
imp 2549 1275
v n12
* 5 2558
s 2559
+ 2560 1
= 2561 589
imp 2562 89
all 2563
imp 2564 89
+ 594 2559
= 142 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2565 2571
imp 2572 89
imp 582 2573
imp 1621 2574
all 2575
all 2576
imp 2577 1641
imp 2578 89
imp 2579 89
imp 563 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
= 1707 862
imp 2589 89
imp 2588 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
* 869 1
= 2596 17
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2550 2601
imp 2537 2602
imp 2603 89
imp 2595 2604
imp 2605 89
imp 2606 89
imp 2557 2607
imp 2608 89
imp 2609 89
imp 2556 2610
imp 2611 89
imp 2555 1181
imp 1792 1181
imp 1526 2574
all 2615
all 2616
imp 2617 1695
imp 2618 89
imp 2619 89
imp 563 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 1871
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
= 2596 5
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 1836 2638
imp 2537 2639
imp 2640 89
imp 2633 2641
imp 2642 89
imp 2643 89
imp 2614 2644
imp 2645 89
imp 2646 89
imp 2613 2647
imp 2648 89
+ 127 17
= 2650 0
imp 2555 2651
* 583 142
= 2653 0
imp 2654 2651
+ 1067 1034
= 184 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 2574
all 2661
all 2662
+ 869 862
s 2664
* 2665 5
s 2666
= 480 2667
imp 2668 89
all 2669
imp 2670 89
* 1 2667
+ 2672 127
= 17 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 2671 2678
imp 2679 89
imp 2680 89
imp 2663 2681
imp 2682 89
imp 2683 89
imp 563 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
* 1 69
* 862 583
= 2693 2694
imp 2695 89
imp 2692 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2654 89
= 2596 69
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2702 2707
imp 2537 2708
imp 2709 89
imp 2701 2710
imp 2711 89
imp 2712 89
imp 2655 2713
imp 2714 89
imp 2715 89
imp 2652 2716
imp 2717 89
imp 2649 2718
imp 2612 2719
imp 1836 2720
imp 2550 2721
imp 2548 2722
all 2723
all 2724
all 2725
all 2726
all 2727
all 2728
all 2729
imp 2654 1275
= 64 2694
imp 2732 89
imp 2588 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2702 2638
imp 2537 2739
imp 2740 89
imp 2738 2741
imp 2742 89
imp 2743 89
imp 2731 2744
imp 2745 89
imp 2746 89
imp 2556 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2549 1181
= 64 862
imp 2754 89
imp 2628 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2550 2638
imp 2537 2761
imp 2762 89
imp 2760 2763
imp 2764 89
imp 2765 89
imp 2753 2766
imp 2767 89
imp 2768 89
imp 2613 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2555 292
imp 1186 2574
all 2776
all 2777
imp 2778 1221
imp 2779 89
imp 2780 89
imp 563 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 1871
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 2641
imp 2795 89
imp 2796 89
imp 1855 2797
imp 2798 89
imp 2799 89
imp 2775 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
= 17 8
imp 2805 2806
imp 2774 2807
imp 2752 2808
all 2809
all 2810
all 2811
imp 207 2812
imp 293 2813
imp 1999 2814
all 2815
all 2816
all 2817
= 59 869
imp 2819 89
all 2820
imp 2821 89
= 1 862
imp 260 2823
imp 2822 2824
all 2825
imp 2826 89
imp 1835 2827
imp 2828 89
imp 2829 2752
imp 2829 89
imp 2831 1181
imp 2832 89
imp 2830 2833
imp 2834 89
imp 2829 2774
imp 2831 292
imp 2837 89
imp 2836 2838
imp 2839 89
imp 2829 2805
imp 2831 206
imp 2842 89
imp 2841 2843
imp 2844 89
imp 2845 2806
imp 2840 2846
imp 2835 2847
all 2848
all 2849
all 2850
imp 207 2851
imp 293 2852
all 2853
all 2854
all 2855
imp 1179 1181
imp 1529 1695
imp 2858 89
imp 2859 89
imp 563 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 2755
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2550 1250
imp 1243 2874
imp 2875 89
imp 2873 2876
imp 2877 89
imp 2878 89
imp 2753 2879
imp 2880 89
imp 2881 89
imp 2857 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 1999 2887
imp 2061 292
imp 2889 89
imp 2888 2890
imp 2891 89
imp 1232 1871
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 1836 1250
imp 1243 2898
imp 2899 89
imp 2897 2900
imp 2901 89
imp 2902 89
imp 1855 2903
imp 2904 89
imp 2905 89
imp 1180 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 1999 2911
imp 2912 2063
imp 2913 89
imp 2914 123
imp 2892 2915
all 2916
all 2917
imp 267 2918
all 2919
imp 2920 291
imp 207 2921
all 2922
imp 207 2923
all 2924
imp 2868 1871
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 2900
imp 2931 89
imp 2932 89
imp 2614 2933
imp 2934 89
imp 2935 89
imp 2857 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 1999 2941
imp 2942 2890
imp 2943 89
imp 1132 847
imp 2944 2945
all 2946
all 2947
all 2948
all 2949
= 1 583
imp 260 2951
imp 2439 2952
all 2953
imp 2954 89
imp 1578 2955
imp 2956 89
imp 1790 1181
imp 1526 1810
all 2959
all 2960
imp 2961 1695
imp 2962 89
imp 2963 89
imp 563 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 1871
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 1884
imp 2978 89
imp 2979 89
imp 2614 2980
imp 2981 89
imp 2982 89
imp 2958 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2957 2988
imp 2957 89
imp 2990 292
imp 2991 89
imp 2989 2992
imp 2993 89
imp 1869 1308
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 1318 1881
imp 1835 3000
imp 3001 89
imp 2999 3002
imp 3003 89
imp 3004 89
imp 1276 3005
imp 3006 89
imp 3007 89
imp 1854 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 2957 3013
imp 2990 206
imp 3015 89
imp 3014 3016
imp 3017 89
imp 3018 123
imp 2994 3019
all 3020
all 3021
imp 207 3022
imp 293 3023
imp 291 3024
all 3025
all 3026
all 3027
imp 291 2920
hyp
= 862 0
imp 3031 1181
= 64 869
imp 3033 89
imp 2868 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3031 89
imp 3040 1250
imp 1243 3041
imp 3042 89
imp 3039 3043
imp 3044 89
imp 3045 89
imp 3032 3046
imp 3047 89
imp 3048 89
imp 2857 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 1999 3054
imp 3055 2890
imp 3056 89
imp 3057 2915
all 3058
all 3059
imp 267 3060
all 3061
imp 3062 338
imp 207 3063
spec 2924 5 3030
mp 293 3065 3030
spec 3064 1 3066
mp 207 3067 3030
mp 2920 3068 3030
intro 3069
mp 2921 3030 3070
imp 1706 3034
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3040 1617
imp 1578 3077
imp 3078 89
imp 3076 3079
imp 3080 89
imp 3081 89
imp 3032 3082
imp 3083 89
imp 3084 89
imp 1678 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 2006 3090
imp 2008 292
imp 3092 89
imp 3091 3093
imp 3094 89
imp 2006 1986
imp 3096 2010
imp 3097 89
imp 3098 123
imp 3095 3099
all 3100
all 3101
imp 207 3102
imp 1318 3103
imp 1249 3104
spec 3027 1 3030
spec 3026 17 3106
spec 3105 5 3107
mp 334 3108 3030
mp 1244 3109 3030
mp 293 3110 3030
intro 3111
gen 3112
intro 3113
mp 3029 3071 3114
intro 3115
intro 3116
intro 3117
gen 3118
gen 3119
intro 3120
imp 2346 136
spec 125 5 3030
spec 3122 1 3123
mp 3015 3030 3030
intro 3125
intro 3126
mp 3017 3030 3127
intro 3128
dne 3129
mp 2990 3130 3030
refl 1
law 3132
subst 261 1 0 3131 3133
mp 2991 3030 3030
intro 3135
intro 3136
mp 2993 3030 3137
intro 3138
dne 3139
mp 2990 3140 3030
subst 2346 0 1 3134 3141
mp 119 3124 3142
mp 123 3030 3143
intro 3144
imp 2805 136
imp 1609 847
all 3147
all 3146
imp 3148 3149
imp 3149 3148
imp 3151 89
imp 3150 3152
imp 2972 258
all 3154
+ 1034 1
= 3156 51
imp 3157 89
all 3158
imp 3159 89
imp 3160 292
v n13
* 5 3162
s 3163
+ 3164 1
= 3165 589
imp 3166 89
all 3167
imp 3168 89
+ 594 3163
= 142 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3169 3175
imp 3176 89
imp 582 3177
imp 1186 3178
all 3179
all 3180
imp 3181 1221
imp 3182 89
imp 3183 89
imp 563 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 1234
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
= 250 1034
imp 3198 89
all 3199
imp 3200 89
* 1034 1
= 3202 5
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 1244 3207
imp 3201 3208
imp 3209 89
imp 3197 3210
imp 3211 89
imp 3212 89
imp 1182 3213
imp 3214 89
imp 3215 89
imp 3161 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 980
all 3222
imp 3155 3223
imp 3223 3155
imp 3225 89
imp 3224 3226
imp 3227 89
imp 207 3228
imp 1835 3229
imp 2789 258
all 3231
+ 1067 1
= 3233 51
imp 3234 89
all 3235
imp 3236 89
imp 3237 292
v n14
* 5 3239
s 3240
+ 3241 1
= 3242 589
imp 3243 89
all 3244
imp 3245 89
+ 594 3240
= 142 3247
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 3246 3252
imp 3253 89
imp 582 3254
imp 1186 3255
all 3256
all 3257
imp 3258 1221
imp 3259 89
imp 3260 89
imp 563 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 1234
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
= 250 1067
imp 3275 89
all 3276
imp 3277 89
* 1067 1
= 3279 5
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 1244 3284
imp 3278 3285
imp 3286 89
imp 3274 3287
imp 3288 89
imp 3289 89
imp 1182 3290
imp 3291 89
imp 3292 89
imp 3238 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 136
all 3299
imp 3232 3300
imp 3300 3232
imp 3302 89
imp 3301 3303
imp 3304 89
imp 207 3305
imp 2537 3306
all 3307
spec 1950 142 3030
spec 3308 5 3309
spec 3230 17 3310
mp 1578 3030 3030
intro 3312
intro 3313
mp 2956 3030 3314
intro 3315
dne 3316
mp 1578 3311 3317
mp 1244 3318 3030
mp 3150 3030 3030
intro 3320
intro 3321
mp 3153 3319 3322
intro 3323
dne 3324
= 1612 142
imp 3326 89
all 3327
imp 3328 89
= 70 862
imp 3330 89
all 3331
imp 3332 89
imp 1880 291
imp 3333 3334
spec 342 1 3030
spec 341 142 3336
spec 3335 127 3337
imp 2588 2755
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 2763
imp 3344 89
imp 3345 89
imp 2557 3346
imp 3347 89
imp 3348 89
imp 2556 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 2829 3354
imp 3355 2833
imp 3356 89
imp 3160 1792
imp 3031 1792
= 184 1579
imp 3360 89
all 3361
imp 3362 89
imp 3363 3178
all 3364
all 3365
s 1034
* 3367 5
s 3368
= 480 3369
imp 3370 89
all 3371
imp 3372 89
* 1 3369
+ 3374 127
= 17 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3373 3380
imp 3381 89
imp 3382 89
imp 3366 3383
imp 3384 89
imp 3385 89
imp 563 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 3034
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3040 3207
imp 3201 3400
imp 3401 89
imp 3399 3402
imp 3403 89
imp 3404 89
imp 3359 3405
imp 3406 89
imp 3407 89
imp 3358 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 2548 3413
imp 2548 89
imp 3415 1275
imp 3416 89
imp 3414 3417
imp 3418 89
imp 2972 2439
imp 3419 3420
= 59 1067
imp 3422 89
all 3423
imp 3424 89
= 1 1034
imp 260 3426
imp 3425 3427
all 3428
imp 3429 89
imp 3201 3430
imp 3431 89
imp 3237 1181
= 869 0
imp 3434 1181
imp 1526 3255
all 3436
all 3437
imp 3438 1695
imp 3439 89
imp 3440 89
imp 563 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
= 64 1034
imp 3450 89
imp 3449 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3434 89
imp 3457 3284
imp 3278 3458
imp 3459 89
imp 3456 3460
imp 3461 89
imp 3462 89
imp 3435 3463
imp 3464 89
imp 3465 89
imp 3433 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3432 3471
imp 3432 89
imp 3473 292
imp 3474 89
imp 3472 3475
imp 3476 89
imp 1027 2574
all 3478
all 3479
imp 3480 1121
imp 3481 89
imp 3482 89
imp 563 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 2822
imp 3477 3492
all 3493
= 1034 0
imp 3495 1181
= 64 1067
imp 3497 89
imp 2868 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3495 89
imp 3504 1250
imp 1243 3505
imp 3506 89
imp 3503 3507
imp 3508 89
imp 3509 89
imp 3496 3510
imp 3511 89
imp 3512 89
imp 2857 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 1999 3518
imp 3519 2890
imp 3520 89
imp 1132 2541
imp 3521 3522
all 3523
all 3524
spec 2949 142 3030
spec 3525 583 3526
spec 3494 17 3527
spec 3421 1 3528
mp 3357 3529 3030
mp 1609 3530 3030
mp 726 3338 3531
mp 3329 3532 3030
intro 3533
gen 3534
mp 3148 3325 3535
spec 3146 1 3536
mp 3014 3030 3030
intro 3538
intro 3539
mp 3017 3030 3540
intro 3541
dne 3542
mp 2957 3543 3030
mp 3013 3537 3544
mp 123 3030 3545
intro 3546
mp 2990 3145 3547
intro 3548
dne 3549
intro 3550
intro 3551
gen 3552
gen 3553
intro 3554
intro 3555
intro 3556
gen 3557
gen 3558
gen 3559
mp 3028 3121 3560
intro 3561
imp 567 1117
all 3563
all 3564
imp 3565 1381
imp 3566 89
imp 3567 89
imp 563 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 567 1292
all 3577
all 3578
imp 3579 1381
imp 3580 89
imp 3581 89
imp 563 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 259
spec 1394 17 3030
spec 3591 1 3592
imp 861 1292
all 3594
all 3595
* 394 5
s 3597
= 435 3598
imp 3599 89
all 3600
imp 3601 89
* 1 3598
+ 3603 142
= 17 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3602 3609
imp 3610 89
imp 3611 89
imp 3596 3612
imp 3613 89
imp 3614 89
imp 563 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
mp 2889 3030 3030
intro 3624
intro 3625
mp 2943 3030 3626
intro 3627
dne 3628
mp 2061 3629 3030
subst 3623 5 0 3630 3030
mp 3576 3593 3631
subst 261 1 51 3632 3133
spec 97 127 3030
subst 726 51 1 3633 3634
mp 847 3030 3635
intro 3636
mp 2942 3030 3030
intro 3638
intro 3639
mp 2943 3030 3640
intro 3641
dne 3642
mp 1999 3643 3030
= 70 583
imp 3645 89
all 3646
imp 3647 89
spec 3646 1 3030
imp 1677 1275
imp 1652 2590
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 2550 1719
imp 1578 3656
imp 3657 89
imp 3655 3658
imp 3659 89
imp 3660 89
imp 2557 3661
imp 3662 89
imp 3663 89
imp 3650 3664
imp 3665 89
imp 2868 1870
imp 3666 3667
imp 1790 1792
imp 3363 1810
all 3670
all 3671
imp 3672 3383
imp 3673 89
imp 3674 89
imp 563 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
= 1707 869
imp 3684 89
imp 3683 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
= 1837 17
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3040 3695
imp 1835 3696
imp 3697 89
imp 3690 3698
imp 3699 89
imp 3700 89
imp 3359 3701
imp 3702 89
imp 3703 89
imp 3669 3704
imp 3705 89
imp 1652 2754
imp 3706 3707
all 3708
= 1707 1034
imp 3710 89
imp 2628 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3457 2601
imp 2537 3717
imp 3718 89
imp 3716 3719
imp 3720 89
imp 3721 89
imp 3435 3722
imp 3723 89
imp 3724 89
imp 2613 3725
imp 3726 89
imp 1869 3033
imp 3727 3728
all 3729
all 3730
imp 3160 1181
imp 1526 3178
all 3733
all 3734
imp 3735 1695
imp 3736 89
imp 3737 89
imp 563 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 1709
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
= 3202 17
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 1318 3756
imp 3201 3757
imp 3758 89
imp 3751 3759
imp 3760 89
imp 3761 89
imp 1679 3762
imp 3763 89
imp 3764 89
imp 3732 3765
imp 3766 89
imp 2789 1233
imp 3767 3768
all 3769
all 3770
all 3771
spec 1736 127 3030
spec 3772 142 3773
spec 3731 17 3774
spec 3709 1 3775
spec 3668 5 3776
mp 2938 3777 3030
mp 1455 3778 3030
mp 844 3649 3779
intro 3780
mp 3648 3030 3781
intro 3782
gen 3783
mp 2940 3644 3784
intro 3785
dne 3786
mp 847 3030 3787
intro 3788
mp 2061 3637 3789
intro 3790
dne 3791
intro 3792
intro 3793
gen 3794
gen 3795
gen 3796
gen 3797
mp 2950 3562 3798
intro 3799
imp 317 2924
all 3801
all 3802
= 7 6
imp 3804 89
all 3805
imp 3806 89
= 7 183
imp 3808 89
all 3809
imp 3810 89
imp 3811 2924
spec 3802 208 3030
spec 3812 1 3813
spec 107 208 3030
mp 3807 3814 3815
gen 3816
intro 3817
all 3812
imp 3802 3819
all 3820
= 7 0
imp 3822 89
all 3823
imp 3824 89
imp 3825 2924
all 3826
ind 3802
spec 196 1 3030
imp 112 201
imp 567 3830
= 480 17
imp 3832 89
all 3833
imp 3834 89
= 480 5
imp 3836 89
all 3837
imp 3838 89
imp 123 3839
imp 3835 3840
all 3841
spec 140 208 3030
spec 3842 0 3843
spec 3831 1 3844
mp 3825 3845 3030
spec 112 1 3030
mp 112 3846 3847
mp 195 3829 3848
intro 3849
dne 3850
intro 3851
gen 3852
mp 3827 3828 3853
imp 267 511
imp 3855 89
imp 3856 89
all 3857
spec 547 5 3030
mp 419 3859 3030
= 70 127
imp 3861 89
all 3862
imp 2914 302
all 3864
imp 2549 292
imp 1306 2755
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 2550 1319
imp 1317 3872
imp 3873 89
imp 3871 3874
imp 3875 89
imp 3876 89
imp 3866 3877
imp 3878 89
imp 3879 89
imp 1274 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 521 3885
imp 3886 1337
imp 3887 89
imp 3888 302
all 3889
imp 3890 847
spec 1916 17 3030
spec 3891 5 3892
imp 3031 292
imp 1609 3034
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 3079
imp 3900 89
imp 3901 89
imp 3894 3902
imp 3903 89
imp 3904 89
imp 1920 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 2006 3910
imp 3911 2010
imp 3912 89
imp 3913 89
all 3914
imp 3434 292
imp 1306 3451
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3457 1319
imp 1317 3922
imp 3923 89
imp 3921 3924
imp 3925 89
imp 3926 89
imp 3916 3927
imp 3928 89
imp 3929 89
imp 1274 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 521 3935
imp 3936 1337
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
spec 1343 142 3030
spec 3941 17 3942
imp 123 302
imp 443 3944
all 3945
spec 140 51 3030
spec 3946 1 3947
spec 3945 5 3948
imp 1869 3451
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3457 1881
imp 1835 3955
imp 3956 89
imp 3954 3957
imp 3958 89
imp 3959 89
imp 3916 3960
imp 3961 89
imp 3962 89
imp 1854 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 2957 3968
imp 3969 3016
imp 3970 89
imp 3971 302
= 1245 862
imp 3973 89
all 3974
imp 3975 89
imp 3495 292
imp 1306 3498
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3504 1319
imp 1317 3983
imp 3984 89
imp 3982 3985
imp 3986 89
imp 3987 89
imp 3977 3988
imp 3989 89
imp 3990 89
imp 1274 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 521 3996
imp 3997 1337
imp 3998 89
imp 3999 302
all 4000
imp 2822 4001
imp 3040 4002
imp 267 4003
spec 2080 583 3030
spec 4004 127 4005
mp 2006 4006 3030
mp 2550 4007 3030
mp 3976 4008 3030
spec 3972 1 4009
mp 3913 4010 3030
mp 302 3949 4011
imp 1706 2755
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 2550 1617
imp 1578 4018
imp 4019 89
imp 4017 4020
imp 4021 89
imp 4022 89
imp 2753 4023
imp 4024 89
imp 4025 89
imp 1678 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 2006 4031
imp 4032 3093
imp 4033 89
imp 2972 3451
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 3957
imp 4040 89
imp 4041 89
imp 3435 4042
imp 4043 89
imp 4044 89
imp 2958 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 2957 4050
imp 4051 2992
imp 4052 89
imp 1869 3034
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 3040 1881
imp 1835 4059
imp 4060 89
imp 4058 4061
imp 4062 89
imp 4063 89
imp 3894 4064
imp 4065 89
imp 4066 89
imp 1854 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 2957 4072
imp 4073 3016
imp 4074 89
imp 4075 123
imp 4053 4076
imp 2628 3498
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 3504 2638
imp 2537 4083
imp 4084 89
imp 4082 4085
imp 4086 89
imp 4087 89
imp 3496 4088
imp 4089 89
imp 4090 89
imp 2613 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 2829 4096
imp 4097 2838
imp 4098 89
imp 2789 3451
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 3457 2638
imp 2537 4105
imp 4106 89
imp 4104 4107
imp 4108 89
imp 4109 89
imp 3916 4110
imp 4111 89
imp 4112 89
imp 2775 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 2829 4118
imp 4119 2843
imp 4120 89
imp 4121 123
imp 4099 4122
all 4123
= 1067 0
imp 4125 1181
= 64 1579
imp 4127 89
imp 2868 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4125 89
imp 4134 1250
imp 1243 4135
imp 4136 89
imp 4133 4137
imp 4138 89
imp 4139 89
imp 4126 4140
imp 4141 89
imp 4142 89
imp 2857 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 1999 4148
imp 4149 2890
imp 4150 89
imp 1232 3498
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 3507
imp 4157 89
imp 4158 89
imp 3977 4159
imp 4160 89
imp 4161 89
imp 1180 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 1999 4167
imp 4168 2063
imp 4169 89
imp 4170 123
imp 4151 4171
all 4172
all 4173
imp 267 4174
spec 4175 127 3030
mp 2006 4176 3030
spec 4124 1 4177
spec 4077 5 4178
mp 3913 4179 3030
mp 4034 4180 3030
mp 219 4012 4181
mp 443 3030 4182
intro 4183
gen 4184
mp 3915 3943 4185
intro 4186
dne 4187
intro 4188
gen 4189
mp 3865 3893 4190
= 7 862
imp 4192 89
all 4193
imp 4194 89
imp 4195 2924
spec 4196 5 3030
= 7 2331
imp 4198 89
all 4199
imp 4200 89
spec 56 5 3030
= 25 17
imp 4203 89
all 4204
imp 4205 89
* 51 127
s 4207
+ 4208 1
= 4209 2237
imp 4210 89
all 4211
imp 4212 89
imp 136 4213
imp 843 4214
imp 1243 4215
* 51 17
s 4217
+ 4218 1
= 4219 2205
imp 4220 89
all 4221
imp 4222 89
imp 123 4223
imp 443 4224
imp 1578 4225
all 4226
= 4219 163
imp 4228 89
all 4229
imp 4230 89
imp 123 4231
imp 443 4232
imp 1317 4233
all 4234
all 4235
spec 455 51 3030
spec 4236 17 4237
spec 4227 5 4238
spec 4216 5 4239
mp 1317 3030 3030
intro 4241
intro 4242
mp 1998 3030 4243
intro 4244
dne 4245
mp 1317 4240 4246
= 0 5
imp 4248 89
= 2 17
imp 4250 89
all 4251
imp 4252 89
= 0 1
imp 4254 89
imp 4255 302
imp 112 4256
spec 225 0 3030
spec 4257 5 4258
spec 112 5 3030
mp 4253 4259 4260
= 583 1
= 707 1
* 17 0
mul0 17
law 4265
= 707 330
refl 69
law 4268
subst 4267 5 0 3030 4269
subst 4263 4264 0 4266 4270
= 1 707
subst 4272 69 142 3030 4269
subst 4262 69 0 4271 4273
mp 1792 3030 4274
intro 4275
refl 0
law 4277
subst 206 0 5 3030 4278
mp 292 4276 4279
intro 4280
mp 4249 4261 4281
mp 443 4247 4282
spec 107 5 3030
mp 4206 4283 4284
subst 4201 549 5 4202 4285
subst 3839 69 142 3030 4286
mp 861 4197 4287
mp 293 4288 4276
spec 3064 1 4289
= 142 1
= 163 1
= 163 330
refl 70
law 4294
subst 4293 1 0 3030 4295
subst 4292 4264 0 4266 4296
= 1 163
subst 4298 70 127 3030 4295
subst 4291 70 0 4297 4299
mp 1275 3030 4300
intro 4301
mp 207 4290 4302
imp 1609 3451
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 3457 1617
imp 1578 4309
imp 4310 89
imp 4308 4311
imp 4312 89
imp 4313 89
imp 3916 4314
imp 4315 89
imp 4316 89
imp 1920 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 2006 4322
imp 4323 2010
imp 4324 89
imp 4325 89
all 4326
imp 3999 89
all 4328
imp 4329 89
spec 1343 583 3030
spec 4330 17 4331
= 1579 0
imp 4333 292
= 64 1794
imp 4335 89
imp 1869 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4333 89
imp 4342 1881
imp 1835 4343
imp 4344 89
imp 4341 4345
imp 4346 89
imp 4347 89
imp 4334 4348
imp 4349 89
imp 4350 89
imp 1854 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 2957 4356
imp 4357 3016
imp 4358 89
imp 4359 89
all 4360
= 1794 0
imp 4362 292
= 64 2558
imp 4364 89
imp 1306 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4362 89
imp 4371 1319
imp 1317 4372
imp 4373 89
imp 4370 4374
imp 4375 89
imp 4376 89
imp 4363 4377
imp 4378 89
imp 4379 89
imp 1274 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 521 4385
imp 4386 1337
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
spec 1343 1034 3030
spec 4391 127 4392
imp 2789 4336
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4342 2638
imp 2537 4399
imp 4400 89
imp 4398 4401
imp 4402 89
imp 4403 89
imp 4334 4404
imp 4405 89
imp 4406 89
imp 2775 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 2829 4412
imp 4413 2843
imp 4414 89
imp 4415 89
all 4416
spec 4391 142 4392
= 1673 142
imp 4419 89
all 4420
imp 4421 89
+ 583 127
+ 4423 1
+ 142 127
= 4424 4425
imp 4426 89
all 4427
imp 4428 89
+ 862 5
+ 4430 1
= 4431 825
imp 4432 89
all 4433
imp 4434 89
= 1786 583
imp 4436 89
all 4437
imp 4438 89
imp 4435 4439
+ 869 5
+ 4441 1
= 4442 18
imp 4443 89
all 4444
imp 4445 89
= 2551 17
imp 4447 89
all 4448
imp 4449 89
imp 4446 4450
all 4451
spec 181 142 3030
spec 4452 127 4453
spec 4440 17 4454
+ 127 583
+ 4456 1
= 4457 4425
imp 4458 89
all 4459
imp 4460 89
= 4424 4456
imp 4462 89
all 4463
imp 4464 89
+ 1487 1
+ 142 862
= 4466 4467
imp 4468 89
all 4469
imp 4470 89
+ 4467 1
= 4472 5
imp 4473 89
all 4474
imp 4475 89
= 4466 5
imp 4477 89
all 4478
imp 4479 89
imp 4476 4480
imp 4471 4481
+ 869 583
+ 4483 1
= 4484 17
imp 4485 89
all 4486
imp 4487 89
= 4484 5
imp 4489 89
all 4490
imp 4491 89
imp 123 4492
imp 4488 4493
all 4494
+ 17 142
spec 140 148 3030
spec 4495 4496 4497
spec 4482 2650 4498
= 148 4496
= 4423 1
imp 4501 4480
spec 125 148 3030
spec 4502 4496 4503
+ 1 583
= 1673 4505
spec 15 142 3030
spec 4506 17 4507
mp 4500 4504 4508
mp 4465 4499 4509
+ 127 142
+ 4511 1
= 4512 4425
imp 4513 89
all 4514
imp 4515 89
= 4457 4511
imp 4517 89
all 4518
imp 4519 89
+ 142 583
= 4472 4521
imp 4522 89
all 4523
imp 4524 89
+ 4521 1
= 4526 5
imp 4527 89
all 4528
imp 4529 89
imp 4530 4476
imp 4525 4531
+ 583 869
+ 4533 1
= 4534 17
imp 4535 89
all 4536
imp 4537 89
= 4534 5
imp 4539 89
all 4540
imp 4541 89
imp 123 4542
imp 4538 4543
all 4544
+ 17 127
spec 140 4496 3030
spec 4545 4546 4547
spec 4532 2650 4548
imp 2555 1792
imp 3434 1792
imp 3363 2574
all 4552
all 4553
imp 4554 3383
imp 4555 89
imp 4556 89
imp 563 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 3451
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 4107
imp 4571 89
imp 4572 89
imp 4551 4573
imp 4574 89
imp 4575 89
imp 4550 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 2829 4581
imp 2831 1275
imp 4583 89
imp 4582 4584
imp 4585 89
imp 4125 1275
imp 2588 4128
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4134 2638
imp 2537 4593
imp 4594 89
imp 4592 4595
imp 4596 89
imp 4597 89
imp 4587 4598
imp 4599 89
imp 4600 89
imp 2556 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 2829 4606
imp 4607 2833
imp 4608 89
* 1067 869
= 4610 0
imp 4611 292
* 1579 1034
= 64 4613
imp 4614 89
imp 2789 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4611 89
imp 4621 2638
imp 2537 4622
imp 4623 89
imp 4620 4624
imp 4625 89
imp 4626 89
imp 4612 4627
imp 4628 89
imp 4629 89
imp 2775 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 2829 4635
imp 4636 2843
imp 4637 89
= 4613 0
imp 4639 1181
* 1794 1067
= 64 4641
imp 4642 89
imp 3746 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4639 89
imp 4649 3207
imp 3201 4650
imp 4651 89
imp 4648 4652
imp 4653 89
imp 4654 89
imp 4640 4655
imp 4656 89
imp 4657 89
imp 3732 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 2548 4663
imp 3415 292
imp 4665 89
imp 4664 4666
imp 4667 89
imp 4333 1792
imp 3394 4336
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4342 3207
imp 3201 4675
imp 4676 89
imp 4674 4677
imp 4678 89
imp 4679 89
imp 4669 4680
imp 4681 89
imp 4682 89
imp 3358 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 2548 4688
imp 4689 3417
imp 4690 89
imp 3192 3498
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 3504 3207
imp 3201 4697
imp 4698 89
imp 4696 4699
imp 4700 89
imp 4701 89
imp 3977 4702
imp 4703 89
imp 4704 89
imp 3161 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 2548 4710
imp 3415 206
imp 4712 89
imp 4711 4713
imp 4714 89
= 5 128
imp 4715 4716
imp 4691 4717
imp 4668 4718
imp 3237 1275
= 4641 0
imp 4721 1275
imp 1621 3255
all 4723
all 4724
imp 4725 1641
imp 4726 89
imp 4727 89
imp 563 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
* 2558 1579
= 64 4737
imp 4738 89
imp 4736 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4721 89
imp 4745 3284
imp 3278 4746
imp 4747 89
imp 4744 4748
imp 4749 89
imp 4750 89
imp 4722 4751
imp 4752 89
imp 4753 89
imp 4720 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 3432 4759
imp 3473 1181
imp 4761 89
imp 4760 4762
imp 4763 89
imp 4362 1181
imp 3449 4365
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4371 3284
imp 3278 4771
imp 4772 89
imp 4770 4773
imp 4774 89
imp 4775 89
imp 4765 4776
imp 4777 89
imp 4778 89
imp 3433 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 3432 4784
imp 4785 3475
imp 4786 89
imp 4125 292
imp 3269 4128
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4134 3284
imp 3278 4794
imp 4795 89
imp 4793 4796
imp 4797 89
imp 4798 89
imp 4788 4799
imp 4800 89
imp 4801 89
imp 3238 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 3432 4807
imp 3473 206
imp 4809 89
imp 4808 4810
imp 4811 89
imp 4812 2806
imp 4787 4813
imp 4764 4814
all 4815
= 59 1579
imp 4817 89
all 4818
imp 4819 89
= 1 1067
imp 260 4821
imp 4820 4822
all 4823
imp 4824 89
imp 3278 4825
imp 4826 89
+ 1579 1
= 4828 51
imp 4829 89
all 4830
imp 4831 89
imp 4832 1275
= 4737 0
imp 4834 1275
v n15
* 5 4836
s 4837
+ 4838 1
= 4839 589
imp 4840 89
all 4841
imp 4842 89
+ 594 4837
= 142 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 4843 4849
imp 4850 89
imp 582 4851
imp 1621 4852
all 4853
all 4854
imp 4855 1641
imp 4856 89
imp 4857 89
imp 563 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
* 3162 1794
= 64 4867
imp 4868 89
imp 4866 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
= 250 1579
imp 4875 89
all 4876
imp 4877 89
imp 4834 89
* 1579 1
= 4880 5
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4879 4885
imp 4878 4886
imp 4887 89
imp 4874 4888
imp 4889 89
imp 4890 89
imp 4835 4891
imp 4892 89
imp 4893 89
imp 4833 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4827 4899
imp 4827 89
imp 4901 1181
imp 4902 89
imp 4900 4903
imp 4904 89
imp 4832 1181
= 2558 0
imp 4907 1181
imp 1526 4852
all 4909
all 4910
imp 4911 1695
imp 4912 89
imp 4913 89
imp 563 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
= 64 3162
imp 4923 89
imp 4922 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4907 89
imp 4930 4885
imp 4878 4931
imp 4932 89
imp 4929 4933
imp 4934 89
imp 4935 89
imp 4908 4936
imp 4937 89
imp 4938 89
imp 4906 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4827 4944
imp 4901 292
imp 4946 89
imp 4945 4947
imp 4948 89
imp 4832 292
imp 1186 4852
all 4951
all 4952
imp 4953 1221
imp 4954 89
imp 4955 89
imp 563 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 4336
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4342 4885
imp 4878 4970
imp 4971 89
imp 4969 4972
imp 4973 89
imp 4974 89
imp 4334 4975
imp 4976 89
imp 4977 89
imp 4950 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4827 4983
imp 4901 206
imp 4985 89
imp 4984 4986
imp 4987 89
imp 4988 2806
imp 4949 4989
imp 4905 4990
all 4991
all 4992
= 59 1794
imp 4994 89
all 4995
imp 4996 89
= 1 1579
imp 260 4998
imp 4997 4999
all 5000
imp 5001 89
imp 4878 5002
imp 5003 89
+ 1794 1
= 5005 51
imp 5006 89
all 5007
imp 5008 89
imp 5009 1275
* 3162 142
= 5011 0
imp 5012 1275
v n16
* 5 5014
s 5015
+ 5016 1
= 5017 589
imp 5018 89
all 5019
imp 5020 89
+ 594 5015
= 142 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5021 5027
imp 5028 89
imp 582 5029
imp 1621 5030
all 5031
all 5032
imp 5033 1641
imp 5034 89
imp 5035 89
imp 563 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
* 3239 583
= 64 5045
imp 5046 89
imp 5044 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
= 250 1794
imp 5053 89
all 5054
imp 5055 89
imp 5012 89
* 1794 1
= 5058 5
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5057 5063
imp 5056 5064
imp 5065 89
imp 5052 5066
imp 5067 89
imp 5068 89
imp 5013 5069
imp 5070 89
imp 5071 89
imp 5010 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5004 5077
imp 5004 89
imp 5079 1181
imp 5080 89
imp 5078 5081
imp 5082 89
imp 5009 1181
= 3162 0
imp 5085 1181
imp 1526 5030
all 5087
all 5088
imp 5089 1695
imp 5090 89
imp 5091 89
imp 563 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
= 64 3239
imp 5101 89
imp 5100 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5085 89
imp 5108 5063
imp 5056 5109
imp 5110 89
imp 5107 5111
imp 5112 89
imp 5113 89
imp 5086 5114
imp 5115 89
imp 5116 89
imp 5084 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5004 5122
imp 5079 292
imp 5124 89
imp 5123 5125
imp 5126 89
imp 5009 292
imp 1186 5030
all 5129
all 5130
imp 5131 1221
imp 5132 89
imp 5133 89
imp 563 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 1871
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 1836 5063
imp 5056 5148
imp 5149 89
imp 5147 5150
imp 5151 89
imp 5152 89
imp 1855 5153
imp 5154 89
imp 5155 89
imp 5128 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5004 5161
imp 5079 206
imp 5163 89
imp 5162 5164
imp 5165 89
imp 5166 2806
imp 5127 5167
imp 5083 5168
all 5169
all 5170
all 5171
imp 207 5172
imp 4134 5173
= 59 2558
imp 5175 89
all 5176
imp 5177 89
= 1 1794
imp 260 5179
imp 5178 5180
all 5181
imp 5182 89
imp 5056 5183
imp 5184 89
+ 2558 1
= 5186 51
imp 5187 89
all 5188
imp 5189 89
imp 5190 1275
v n17
* 5 5192
s 5193
+ 5194 1
= 5195 589
imp 5196 89
all 5197
imp 5198 89
+ 594 5193
= 142 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 582 5207
imp 1621 5208
all 5209
all 5210
imp 5211 1641
imp 5212 89
imp 5213 89
imp 563 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 2733
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
= 250 2558
imp 5228 89
all 5229
imp 5230 89
* 2558 1
= 5232 5
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 2702 5237
imp 5231 5238
imp 5239 89
imp 5227 5240
imp 5241 89
imp 5242 89
imp 2731 5243
imp 5244 89
imp 5245 89
imp 5191 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5185 5251
imp 5185 89
imp 5253 1181
imp 5254 89
imp 5252 5255
imp 5256 89
imp 5190 1181
imp 1526 5208
all 5259
all 5260
imp 5261 1695
imp 5262 89
imp 5263 89
imp 563 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 2755
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 2550 5237
imp 5231 5278
imp 5279 89
imp 5277 5280
imp 5281 89
imp 5282 89
imp 2753 5283
imp 5284 89
imp 5285 89
imp 5258 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5185 5291
imp 5253 292
imp 5293 89
imp 5292 5294
imp 5295 89
imp 5190 292
imp 1186 5208
all 5298
all 5299
imp 5300 1221
imp 5301 89
imp 5302 89
imp 563 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 1871
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 1836 5237
imp 5231 5317
imp 5318 89
imp 5316 5319
imp 5320 89
imp 5321 89
imp 1855 5322
imp 5323 89
imp 5324 89
imp 5297 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5185 5330
imp 5253 206
imp 5332 89
imp 5331 5333
imp 5334 89
imp 5335 2806
imp 5296 5336
imp 5257 5337
all 5338
all 5339
all 5340
imp 207 5341
imp 293 5342
all 5343
spec 2855 583 3030
spec 5344 1034 5345
spec 5174 862 5346
= 0 1034
= 298 1067
imp 5349 89
all 5350
imp 5351 89
imp 302 4255
spec 204 0 3030
spec 5353 1034 5354
= 298 249
imp 5356 89
all 5357
imp 5358 89
imp 254 302
imp 5359 5360
spec 3946 249 3947
spec 5361 1034 5362
spec 117 51 3030
mp 5359 5363 5364
mp 3278 3030 3030
intro 5366
intro 5367
mp 4826 3030 5368
intro 5369
dne 5370
mp 3278 5365 5371
mp 5352 5355 5372
refl 1034
law 5374
subst 4821 1034 0 3030 5375
mp 5348 5373 5376
intro 5377
mp 3504 5347 5378
= 1579 1
* 1034 862
= 4610 1
* 1034 0
mul0 1034
law 5384
= 4610 3279
refl 5381
law 5387
subst 5386 862 0 3030 5388
subst 5382 5383 0 5385 5389
= 1 4610
subst 5391 5381 1067 3030 5388
subst 5380 5381 0 5390 5392
mp 4125 3030 5393
intro 5394
mp 3040 5379 5395
spec 4993 1 5396
spec 4816 17 5397
spec 4719 127 5398
imp 292 1181
= 64 17
imp 5401 89
imp 3746 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 293 3207
imp 3201 5408
imp 5409 89
imp 5407 5410
imp 5411 89
imp 5412 89
imp 5400 5413
imp 5414 89
imp 5415 89
imp 3732 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 2548 5421
imp 5422 4666
imp 5423 89
subst 5424 1067 5381 5392 3030
mp 4638 5399 5425
mp 4609 5426 3030
mp 4586 5427 3030
imp 2555 2549
imp 3495 2549
= 184 1794
imp 5431 89
all 5432
imp 5433 89
imp 5434 2574
all 5435
all 5436
s 1067
* 5438 5
s 5439
= 480 5440
imp 5441 89
all 5442
imp 5443 89
* 1 5440
+ 5445 127
= 17 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5444 5451
imp 5452 89
imp 5453 89
imp 5437 5454
imp 5455 89
imp 5456 89
imp 563 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 3498
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 4085
imp 5471 89
imp 5472 89
imp 5430 5473
imp 5474 89
imp 5475 89
imp 5429 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 2829 5481
imp 2831 1792
imp 5483 89
imp 5482 5484
imp 5485 89
* 1067 1034
= 5487 0
imp 5488 1181
* 1579 1067
= 64 5490
imp 5491 89
imp 2628 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5488 89
imp 5498 2638
imp 2537 5499
imp 5500 89
imp 5497 5501
imp 5502 89
imp 5503 89
imp 5489 5504
imp 5505 89
imp 5506 89
imp 2613 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 2829 5512
imp 5513 2838
imp 5514 89
imp 3160 1275
= 5490 0
imp 5517 1275
imp 1621 3178
all 5519
all 5520
imp 5521 1641
imp 5522 89
imp 5523 89
imp 563 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
* 1794 1579
= 64 5533
imp 5534 89
imp 5532 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5517 89
imp 5541 3207
imp 3201 5542
imp 5543 89
imp 5540 5544
imp 5545 89
imp 5546 89
imp 5518 5547
imp 5548 89
imp 5549 89
imp 5516 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 2548 5555
imp 3415 1181
imp 5557 89
imp 5556 5558
imp 5559 89
imp 3192 4128
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 4134 3207
imp 3201 5566
imp 5567 89
imp 5565 5568
imp 5569 89
imp 5570 89
imp 4788 5571
imp 5572 89
imp 5573 89
imp 3161 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 2548 5579
imp 5580 4713
imp 5581 89
= 17 128
imp 5582 5583
imp 4691 5584
imp 5560 5585
imp 3237 1792
= 5533 0
imp 5588 1792
imp 3363 3255
all 5590
all 5591
imp 5592 3383
imp 5593 89
imp 5594 89
imp 563 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
* 2558 1794
= 64 5604
imp 5605 89
imp 5603 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5588 89
imp 5612 3284
imp 3278 5613
imp 5614 89
imp 5611 5615
imp 5616 89
imp 5617 89
imp 5589 5618
imp 5619 89
imp 5620 89
imp 5587 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 3432 5626
imp 3473 1275
imp 5628 89
imp 5627 5629
imp 5630 89
imp 3269 4336
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 4342 3284
imp 3278 5637
imp 5638 89
imp 5636 5639
imp 5640 89
imp 5641 89
imp 4334 5642
imp 5643 89
imp 5644 89
imp 3238 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 3432 5650
imp 5651 4810
imp 5652 89
= 127 8
imp 5653 5654
imp 4787 5655
imp 5631 5656
all 5657
= 5604 0
imp 5659 1275
* 3162 2558
= 64 5661
imp 5662 89
imp 4866 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5659 89
imp 5669 4885
imp 4878 5670
imp 5671 89
imp 5668 5672
imp 5673 89
imp 5674 89
imp 5660 5675
imp 5676 89
imp 5677 89
imp 4833 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 4827 5683
imp 5684 4903
imp 5685 89
imp 4964 4365
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 4371 4885
imp 4878 5692
imp 5693 89
imp 5691 5694
imp 5695 89
imp 5696 89
imp 4363 5697
imp 5698 89
imp 5699 89
imp 4950 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 4827 5705
imp 5706 4986
imp 5707 89
imp 5708 2806
imp 4949 5709
imp 5686 5710
all 5711
all 5712
spec 5174 869 5346
mp 3504 5714 5378
= 1794 1
* 1034 869
= 5487 1
= 5487 3279
refl 5717
law 5720
subst 5719 869 0 3030 5721
subst 5718 5383 0 5385 5722
= 1 5487
subst 5724 5717 1579 3030 5721
subst 5716 5717 0 5723 5725
mp 4333 3030 5726
intro 5727
mp 3457 5715 5728
spec 5713 5 5729
spec 5658 17 5730
spec 5586 142 5731
imp 292 1275
imp 5532 5402
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 5410
imp 5739 89
imp 5740 89
imp 5733 5741
imp 5742 89
imp 5743 89
imp 5516 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 2548 5749
imp 5750 5558
imp 5751 89
subst 5752 1579 5717 5725 3030
mp 5515 5732 5753
mp 4609 5754 3030
mp 5486 5755 3030
imp 2628 4365
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 4371 2638
imp 2537 5762
imp 5763 89
imp 5761 5764
imp 5765 89
imp 5766 89
imp 4765 5767
imp 5768 89
imp 5769 89
imp 2613 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 2829 5775
imp 5776 2838
imp 5777 89
imp 4907 1275
imp 5532 4924
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 4930 3207
imp 3201 5785
imp 5786 89
imp 5784 5787
imp 5788 89
imp 5789 89
imp 5779 5790
imp 5791 89
imp 5792 89
imp 5516 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 2548 5798
imp 5799 5558
imp 5800 89
imp 3192 4365
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 4371 3207
imp 3201 5807
imp 5808 89
imp 5806 5809
imp 5810 89
imp 5811 89
imp 4363 5812
imp 5813 89
imp 5814 89
imp 3161 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 2548 5820
imp 5821 4713
imp 5822 89
imp 5823 136
imp 5801 5824
imp 3449 5102
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5108 3284
imp 3278 5831
imp 5832 89
imp 5830 5833
imp 5834 89
imp 5835 89
imp 5086 5836
imp 5837 89
imp 5838 89
imp 3433 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 3432 5844
imp 5845 3475
imp 5846 89
imp 4907 292
imp 3269 4924
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 4930 3284
imp 3278 5854
imp 5855 89
imp 5853 5856
imp 5857 89
imp 5858 89
imp 5848 5859
imp 5860 89
imp 5861 89
imp 3238 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 3432 5867
imp 5868 4810
imp 5869 89
imp 5870 123
imp 5847 5871
all 5872
= 3239 0
imp 5874 1181
= 64 4836
imp 5876 89
imp 2868 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5874 89
imp 5883 1250
imp 1243 5884
imp 5885 89
imp 5882 5886
imp 5887 89
imp 5888 89
imp 5875 5889
imp 5890 89
imp 5891 89
imp 2857 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 1999 5897
imp 5898 2890
imp 5899 89
imp 5085 292
imp 1232 5102
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5108 1250
imp 1243 5907
imp 5908 89
imp 5906 5909
imp 5910 89
imp 5911 89
imp 5901 5912
imp 5913 89
imp 5914 89
imp 1180 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 1999 5920
imp 5921 2063
imp 5922 89
imp 5923 123
imp 5900 5924
all 5925
all 5926
imp 267 5927
spec 5928 583 3030
mp 2829 5929 3030
spec 5873 5 5930
spec 5825 1 5931
mp 5778 5932 3030
mp 4415 5933 3030
subst 219 5 4496 5756 5934
subst 4476 1 4546 5428 5935
mp 4520 4549 5936
= 4546 2650
= 4511 1
imp 5939 4530
spec 125 4546 3030
spec 5940 2650 5941
= 1 4425
+ 1 142
= 143 5944
spec 15 127 3030
spec 5945 17 5946
refl 2650
law 5948
subst 5943 2650 4546 5947 5949
mp 5938 5942 5950
mp 4516 5937 5951
mp 4461 4510 5952
mp 4429 4455 5953
mp 4422 3030 5954
intro 5955
gen 5956
mp 4417 4418 5957
intro 5958
dne 5959
mp 147 3030 5960
intro 5961
gen 5962
mp 4361 4393 5963
intro 5964
dne 5965
mp 132 3030 5966
intro 5967
gen 5968
mp 4327 4332 5969
intro 5970
dne 5971
intro 5972
intro 5973
gen 5974
gen 5975
intro 5976
gen 5977
mp 2920 4303 5978
= 1837 583
imp 5980 89
all 5981
imp 5982 89
spec 5981 1 3030
* 862 5
= 5985 1
* 2331 5
= 5987 1
* 127 70
* 142 163
= 5990 1
= 5990 1245
refl 5989
law 5993
subst 5992 70 5 3030 5994
subst 5991 163 142 3030 5995
* 1 2459
= 1 5990
* 127 1707
* 5 127
* 142 6000
= 6001 1
* 1 707
* 5 2331
= 6004 59
* 1 142
= 1245 6006
spec 66 127 3030
spec 6007 17 6008
refl 6003
law 6010
subst 6005 707 2459 6009 6011
* 1420 17
* 5 142
* 6014 1
* 5 1245
= 6015 6016
spec 86 1 3030
spec 85 127 6018
spec 6017 17 6019
* 330 17
* 2237 127
= 6022 1420
spec 6007 1 6008
refl 6021
law 6025
subst 6023 330 1420 6024 6026
= 1 6022
* 2237 1
* 142 59
= 6029 6030
* 2205 1
* 583 59
= 6032 6033
all 6034
spec 86 127 3030
spec 6035 1 6036
spec 6031 17 6037
subst 6028 6021 5999 6038 6026
subst 6002 6021 6013 6027 6039
subst 6002 6013 6003 6020 6040
subst 6002 6003 5997 6012 6041
= 330 1420
spec 66 17 3030
spec 6043 1 6044
subst 5992 70 1707 6045 5994
subst 5991 5999 5997 6042 6046
subst 5998 5989 5997 6047 5994
* 2459 1
* 127 142
* 6050 5
= 6051 1
* 17 1420
* 127 6014
= 6054 1
* 1707 127
* 6000 1
* 5 330
= 6057 6058
spec 85 17 6018
spec 6059 127 6060
* 70 127
* 163 142
= 6063 6006
refl 6062
law 6065
subst 6064 70 1707 6045 6066
= 1 6063
* 163 1
* 127 59
= 6069 6070
all 6031
spec 86 17 3030
spec 6072 1 6073
spec 6071 127 6074
subst 6068 6062 6053 6075 6066
subst 6055 6062 6056 6067 6076
subst 6055 6056 5997 6061 6077
* 17 330
* 127 2237
= 6080 330
refl 6079
law 6082
subst 6081 330 1420 6024 6083
* 6050 1
* 127 1245
= 6085 6086
spec 6072 127 6073
spec 6087 1 6088
subst 6052 6079 6053 6084 6089
subst 6052 6053 5997 6078 6090
= 5987 64
refl 1565
law 6093
subst 6092 707 2459 6009 6094
subst 5988 6049 5997 6091 6095
subst 5988 5997 5989 6048 6096
subst 5988 5989 142 5996 6097
= 5985 64
= 1 2331
refl 707
law 6101
subst 6100 707 583 3030 6102
refl 1612
law 6104
subst 6099 583 707 6103 6105
subst 5986 1565 142 6098 6106
mp 3326 5984 6107
intro 6108
mp 5983 3030 6109
intro 6110
gen 6111
mp 290 5979 6112
intro 6113
dne 6114
mp 3329 3030 6115
intro 6116
gen 6117
mp 3863 4191 6118
intro 6119
dne 6120
mp 2263 3030 6121
intro 6122
gen 6123
mp 509 3030 6124
intro 6125
dne 6126
intro 6127
mp 510 3030 3030
intro 6129
intro 6130
mp 3855 3030 6131
intro 6132
dne 6133
mp 510 6128 6134
intro 6135
mp 267 3030 3030
intro 6137
intro 6138
mp 3855 3030 6139
intro 6140
dne 6141
mp 267 6136 6142
intro 6143
mp 3856 6144 3030
mp 334 3030 6145
intro 6146
gen 6147
mp 3858 3860 6148
intro 6149
dne 6150
mp 291 3030 6151
intro 6152
refl 5
law 6154
subst 515 5 51 3030 6155
spec 97 1 3030
subst 258 51 5 6156 6157
mp 291 3030 6158
intro 6159
mp 419 6153 6160
intro 6161
dne 6162
intro 6163
intro 6164
gen 6165
intro 6166
intro 6167
imp 2299 2924
spec 6169 1 3030
imp 136 201
imp 1084 6171
spec 3842 5 3843
spec 6172 17 6173
mp 317 6174 3030
= 480 6
imp 6176 89
all 6177
imp 6178 89
imp 6179 136
spec 247 5 3030
spec 6180 17 6181
mp 931 6182 3030
mp 733 6175 6183
mp 773 6170 6184
intro 6185
gen 6186
mp 3802 6168 6187
intro 6188
gen 6189
intro 6190
gen 6191
mp 3821 3854 6192
mp 3803 3818 6193
mp 2925 3800 6194
intro 6195
= 127 1
= 1 18
= 13 0
mp 2837 3030 3030
intro 6200
intro 6201
mp 2839 3030 6202
intro 6203
dne 6204
mp 2831 6205 3030
subst 515 5 0 6206 6155
= 2 0
mp 2842 3030 3030
intro 6209
intro 6210
mp 2844 3030 6211
intro 6212
dne 6213
mp 2831 6214 3030
subst 261 1 0 6215 3133
add0 0
law 6217
subst 6208 0 1 6216 6218
subst 6199 0 5 6207 6219
refl 8
law 6221
subst 6198 8 0 6220 6222
mp 2832 3030 3030
intro 6224
intro 6225
mp 2834 3030 6226
intro 6227
dne 6228
mp 2831 6229 3030
subst 6197 0 8 6223 6230
mp 2806 3030 6231
intro 6232
= 2694 0
imp 6234 1792
* 869 862
= 64 6236
imp 6237 89
imp 3394 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6234 89
imp 6244 3207
imp 3201 6245
imp 6246 89
imp 6243 6247
imp 6248 89
imp 6249 89
imp 6235 6250
imp 6251 89
imp 6252 89
imp 3358 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 3031 1275
imp 5532 3034
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 3402
imp 6265 89
imp 6266 89
imp 6259 6267
imp 6268 89
imp 6269 89
imp 5516 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 3192 2755
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 2550 3207
imp 3201 6281
imp 6282 89
imp 6280 6283
imp 6284 89
imp 6285 89
imp 3866 6286
imp 6287 89
imp 6288 89
imp 3161 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
= 127 25
imp 6294 6295
imp 6275 6296
imp 6258 6297
imp 3237 2549
= 6236 0
imp 6300 2549
imp 5434 3255
all 6302
all 6303
imp 6304 5454
imp 6305 89
imp 6306 89
imp 563 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
= 64 5717
imp 6316 89
imp 6315 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6300 89
imp 6323 3284
imp 3278 6324
imp 6325 89
imp 6322 6326
imp 6327 89
imp 6328 89
imp 6301 6329
imp 6330 89
imp 6331 89
imp 6299 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 3269 3034
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 3040 3284
imp 3278 6343
imp 6344 89
imp 6342 6345
imp 6346 89
imp 6347 89
imp 3894 6348
imp 6349 89
imp 6350 89
imp 3238 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
= 142 8
imp 6356 6357
imp 3471 6358
imp 6337 6359
all 6360
= 5717 0
imp 6362 1275
= 64 5487
imp 6364 89
imp 4866 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6362 89
imp 6371 4885
imp 4878 6372
imp 6373 89
imp 6370 6374
imp 6375 89
imp 6376 89
imp 6363 6377
imp 6378 89
imp 6379 89
imp 4833 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 4922 3498
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 3504 4885
imp 4878 6391
imp 6392 89
imp 6390 6393
imp 6394 89
imp 6395 89
imp 3496 6396
imp 6397 89
imp 6398 89
imp 4906 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 4964 3451
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 3457 4885
imp 4878 6410
imp 6411 89
imp 6409 6412
imp 6413 89
imp 6414 89
imp 3916 6415
imp 6416 89
imp 6417 89
imp 4950 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 2806
imp 6404 6424
imp 6385 6425
all 6426
all 6427
* 1067 142
= 6429 0
imp 6430 1275
* 1579 583
= 64 6432
imp 6433 89
imp 5044 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6430 89
imp 6440 5063
imp 5056 6441
imp 6442 89
imp 6439 6443
imp 6444 89
imp 6445 89
imp 6431 6446
imp 6447 89
imp 6448 89
imp 5010 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 5100 4128
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 4134 5063
imp 5056 6460
imp 6461 89
imp 6459 6462
imp 6463 89
imp 6464 89
imp 4126 6465
imp 6466 89
imp 6467 89
imp 5084 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 5161 2806
imp 6473 6474
imp 6454 6475
all 6476
all 6477
all 6478
imp 207 6479
imp 2550 6480
imp 2548 6481
imp 5330 2806
imp 5291 6483
imp 5251 6484
all 6485
all 6486
all 6487
imp 207 6488
imp 293 6489
imp 3432 6490
all 6491
spec 2817 583 3030
spec 6492 142 6493
spec 6482 127 6494
mp 2829 6495 3030
mp 1836 6496 3030
mp 1318 6497 3030
spec 6428 17 6498
spec 6361 5 6499
spec 6298 1 6500
mp 2830 3030 3030
intro 6502
intro 6503
mp 2834 3030 6504
intro 6505
dne 6506
mp 2829 6507 3030
mp 2752 6501 6508
mp 2836 3030 3030
intro 6510
intro 6511
mp 2839 3030 6512
intro 6513
dne 6514
mp 2829 6515 3030
mp 2774 6509 6516
mp 2841 3030 3030
intro 6518
intro 6519
mp 2844 3030 6520
intro 6521
dne 6522
mp 2829 6523 3030
mp 2805 6517 6524
mp 2806 3030 6525
intro 6526
mp 2831 6233 6527
intro 6528
dne 6529
intro 6530
intro 6531
intro 6532
gen 6533
gen 6534
gen 6535
intro 6536
intro 6537
gen 6538
gen 6539
gen 6540
mp 2856 6196 6541
intro 6542
= 127 18
imp 3746 2755
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 6283
imp 6550 89
imp 6551 89
imp 2753 6552
imp 6553 89
imp 6554 89
imp 3732 6555
imp 6556 89
imp 6557 89
all 6558
= 142 2650
imp 6362 292
imp 4964 6365
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 6374
imp 6567 89
imp 6568 89
imp 6561 6569
imp 6570 89
imp 6571 89
imp 4950 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 5943
imp 3160 2651
imp 6234 2651
imp 2660 3178
all 6581
all 6582
imp 6583 2681
imp 6584 89
imp 6585 89
imp 563 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
= 2693 6236
imp 6595 89
imp 6594 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
= 3202 69
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6244 6606
imp 3201 6607
imp 6608 89
imp 6601 6609
imp 6610 89
imp 6611 89
imp 6580 6612
imp 6613 89
imp 6614 89
imp 6579 6615
imp 6616 89
= 4425 0
imp 3237 6618
imp 6300 6618
+ 1579 1067
= 184 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 3255
all 6626
all 6627
+ 1034 869
s 6629
* 6630 5
s 6631
= 480 6632
imp 6633 89
all 6634
imp 6635 89
* 1 6632
+ 6637 127
= 17 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6636 6643
imp 6644 89
imp 6645 89
imp 6628 6646
imp 6647 89
imp 6648 89
imp 563 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 6317
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 6326
imp 6663 89
imp 6664 89
imp 6620 6665
imp 6666 89
imp 6667 89
imp 6619 6668
imp 6669 89
imp 5488 292
imp 5142 5492
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 5498 5063
imp 5056 6677
imp 6678 89
imp 6676 6679
imp 6680 89
imp 6681 89
imp 6671 6682
imp 6683 89
imp 6684 89
imp 5128 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
+ 583 142
= 1 6691
imp 6690 6692
all 6693
imp 6670 6694
imp 5517 292
imp 5311 5535
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 5541 5237
imp 5231 6702
imp 6703 89
imp 6701 6704
imp 6705 89
imp 6706 89
imp 6696 6707
imp 6708 89
imp 6709 89
imp 5297 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 515
all 6716
imp 6574 6717
all 6718
imp 5142 1234
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 1244 5063
imp 5056 6725
imp 6726 89
imp 6724 6727
imp 6728 89
imp 6729 89
imp 1182 6730
imp 6731 89
imp 6732 89
imp 5128 6733
imp 6734 89
+ 3162 1
= 6736 51
imp 6737 89
all 6738
imp 6739 89
imp 6740 292
v n18
* 5 6742
s 6743
+ 6744 1
= 6745 589
imp 6746 89
all 6747
imp 6748 89
+ 594 6743
= 142 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6749 6755
imp 6756 89
imp 582 6757
imp 1186 6758
all 6759
all 6760
imp 6761 1221
imp 6762 89
imp 6763 89
imp 563 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 1871
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
= 250 3162
imp 6778 89
all 6779
imp 6780 89
* 3162 1
= 6782 5
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 1836 6787
imp 6781 6788
imp 6789 89
imp 6777 6790
imp 6791 89
imp 6792 89
imp 1855 6793
imp 6794 89
imp 6795 89
imp 6741 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 515
all 6802
imp 6735 6803
all 6804
all 6805
spec 2090 869 3030
spec 6806 2694 6807
spec 6719 2650 6808
spec 6695 59 6809
imp 5532 3685
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 3040 3756
imp 3201 6816
imp 6817 89
imp 6815 6818
imp 6819 89
imp 6820 89
imp 6259 6821
imp 6822 89
imp 6823 89
imp 5516 6824
imp 6825 89
= 1420 1034
imp 6827 89
imp 5603 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
= 3279 127
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 3457 6838
imp 3278 6839
imp 6840 89
imp 6833 6841
imp 6842 89
imp 6843 89
imp 4551 6844
imp 6845 89
imp 6846 89
imp 5587 6847
imp 6848 89
imp 4736 3034
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 6345
imp 6855 89
imp 6856 89
imp 6259 6857
imp 6858 89
imp 6859 89
imp 4720 6860
imp 6861 89
* 1 163
= 6863 5717
imp 6864 89
imp 6657 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
= 3279 163
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6323 6875
imp 3278 6876
imp 6877 89
imp 6870 6878
imp 6879 89
imp 6880 89
imp 6620 6881
imp 6882 89
imp 6883 89
imp 6619 6884
imp 6885 89
imp 6862 6886
imp 6849 6887
imp 3040 6888
imp 3457 6889
imp 4827 6890
imp 4832 2549
imp 5434 4852
all 6893
all 6894
imp 6895 5454
imp 6896 89
imp 6897 89
imp 563 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
= 1707 1067
imp 6907 89
imp 6906 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
= 4880 17
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 3504 6918
imp 4878 6919
imp 6920 89
imp 6913 6921
imp 6922 89
imp 6923 89
imp 5430 6924
imp 6925 89
imp 6926 89
imp 6892 6927
imp 6928 89
imp 4832 1792
imp 3363 4852
all 6931
all 6932
imp 6933 3383
imp 6934 89
imp 6935 89
imp 563 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 3451
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 6412
imp 6950 89
imp 6951 89
imp 4551 6952
imp 6953 89
imp 6954 89
imp 6930 6955
imp 6956 89
= 6691 0
imp 4832 6958
imp 6362 6958
+ 1794 1579
= 184 6961
imp 6962 89
all 6963
imp 6964 89
imp 6965 4852
all 6966
all 6967
s 2656
* 6969 5
s 6970
= 480 6971
imp 6972 89
all 6973
imp 6974 89
* 1 6971
+ 6976 127
= 17 6977
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6975 6982
imp 6983 89
imp 6984 89
imp 6968 6985
imp 6986 89
imp 6987 89
imp 563 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
= 2693 5487
imp 6997 89
imp 6996 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
= 4880 69
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 6371 7008
imp 4878 7009
imp 7010 89
imp 7003 7011
imp 7012 89
imp 7013 89
imp 6960 7014
imp 7015 89
imp 7016 89
imp 6959 7017
imp 7018 89
imp 6957 7019
imp 6929 7020
imp 3457 7021
imp 3504 7022
imp 5004 7023
all 7024
imp 5009 3031
imp 4125 3031
= 184 2558
imp 7028 89
all 7029
imp 7030 89
imp 7031 5030
all 7032
all 7033
s 1579
* 7035 5
s 7036
= 480 7037
imp 7038 89
all 7039
imp 7040 89
* 1 7037
+ 7042 127
= 17 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 7041 7048
imp 7049 89
imp 7050 89
imp 7034 7051
imp 7052 89
imp 7053 89
imp 563 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
= 1707 1579
imp 7063 89
imp 7062 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
= 5058 17
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 4134 7074
imp 5056 7075
imp 7076 89
imp 7069 7077
imp 7078 89
imp 7079 89
imp 7027 7080
imp 7081 89
imp 7082 89
imp 7026 7083
imp 7084 89
imp 5100 3498
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 3504 5063
imp 5056 7091
imp 7092 89
imp 7090 7093
imp 7094 89
imp 7095 89
imp 3496 7096
imp 7097 89
imp 7098 89
imp 5084 7099
imp 7100 89
+ 862 17
= 7102 0
imp 5009 7103
imp 5488 7103
+ 2558 1034
= 184 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 5030
all 7111
all 7112
+ 1579 862
s 7114
* 7115 5
s 7116
= 480 7117
imp 7118 89
all 7119
imp 7120 89
* 1 7117
+ 7122 127
= 17 7123
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 7121 7128
imp 7129 89
imp 7130 89
imp 7113 7131
imp 7132 89
imp 7133 89
imp 563 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
= 2693 5490
imp 7143 89
imp 7142 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
= 5058 69
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 5498 7154
imp 5056 7155
imp 7156 89
imp 7149 7157
imp 7158 89
imp 7159 89
imp 7105 7160
imp 7161 89
imp 7162 89
imp 7104 7163
imp 7164 89
imp 7101 7165
imp 7085 7166
imp 3504 7167
imp 4134 7168
imp 5185 7169
all 7170
all 7171
= 59 3162
imp 7173 89
all 7174
imp 7175 89
= 1 2558
imp 260 7177
imp 7176 7178
all 7179
imp 7180 89
imp 5231 7181
imp 7182 89
imp 4333 1275
= 1707 1794
imp 7185 89
imp 5222 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
= 5232 17
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 4342 7196
imp 5231 7197
imp 7198 89
imp 7191 7199
imp 7200 89
imp 7201 89
imp 7184 7202
imp 7203 89
imp 7204 89
imp 5191 7205
imp 7206 89
imp 5272 4128
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 4134 5237
imp 5231 7213
imp 7214 89
imp 7212 7215
imp 7216 89
imp 7217 89
imp 4126 7218
imp 7219 89
imp 7220 89
imp 5258 7221
imp 7222 89
imp 5190 2651
imp 5517 2651
imp 2660 5208
all 7226
all 7227
imp 7228 2681
imp 7229 89
imp 7230 89
imp 563 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
= 2693 5533
imp 7240 89
imp 7239 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
= 5232 69
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 5541 7251
imp 5231 7252
imp 7253 89
imp 7246 7254
imp 7255 89
imp 7256 89
imp 7225 7257
imp 7258 89
imp 7259 89
imp 7224 7260
imp 7261 89
imp 7223 7262
imp 7207 7263
imp 4134 7264
imp 4342 7265
imp 7183 7266
all 7267
all 7268
all 7269
= 59 3239
imp 7271 89
all 7272
imp 7273 89
= 1 3162
imp 260 7275
imp 7274 7276
all 7277
imp 7278 89
imp 6781 7279
imp 7280 89
imp 6740 1275
imp 4362 1275
imp 1621 6758
all 7284
all 7285
imp 7286 1641
imp 7287 89
imp 7288 89
imp 563 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
= 1707 2558
imp 7298 89
imp 7297 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
= 6782 17
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 4371 7309
imp 6781 7310
imp 7311 89
imp 7304 7312
imp 7313 89
imp 7314 89
imp 7283 7315
imp 7316 89
imp 7317 89
imp 7282 7318
imp 7319 89
imp 6740 1181
imp 1526 6758
all 7322
all 7323
imp 7324 1695
imp 7325 89
imp 7326 89
imp 563 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 1871
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 6790
imp 7341 89
imp 7342 89
imp 2614 7343
imp 7344 89
imp 7345 89
imp 7321 7346
imp 7347 89
imp 6740 2651
* 1794 142
= 7350 0
imp 7351 2651
imp 2660 6758
all 7353
all 7354
imp 7355 2681
imp 7356 89
imp 7357 89
imp 563 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
* 2558 583
= 2693 7367
imp 7368 89
imp 7366 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 7351 89
= 6782 69
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7375 7380
imp 6781 7381
imp 7382 89
imp 7374 7383
imp 7384 89
imp 7385 89
imp 7352 7386
imp 7387 89
imp 7388 89
imp 7349 7389
imp 7390 89
imp 7348 7391
imp 7320 7392
imp 1836 7393
imp 4371 7394
imp 7281 7395
all 7396
all 7397
all 7398
all 7399
= 250 3239
imp 7401 89
all 7402
imp 7403 89
= 59 4836
imp 7405 89
all 7406
imp 7407 89
= 1 3239
imp 260 7409
imp 7408 7410
all 7411
imp 7412 89
imp 7404 7413
imp 7414 89
+ 3239 1
= 7416 51
imp 7417 89
all 7418
imp 7419 89
imp 7420 1275
v n19
* 5 7422
s 7423
+ 7424 1
= 7425 589
imp 7426 89
all 7427
imp 7428 89
+ 594 7423
= 142 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7429 7435
imp 7436 89
imp 582 7437
imp 1621 7438
all 7439
all 7440
imp 7441 1641
imp 7442 89
imp 7443 89
imp 563 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7452 2590
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
* 3239 1
= 7458 17
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 2550 7463
imp 7404 7464
imp 7465 89
imp 7457 7466
imp 7467 89
imp 7468 89
imp 2557 7469
imp 7470 89
imp 7471 89
imp 7421 7472
imp 7473 89
imp 7420 1181
imp 1526 7438
all 7476
all 7477
imp 7478 1695
imp 7479 89
imp 7480 89
imp 563 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 1871
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
= 7458 5
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 1836 7499
imp 7404 7500
imp 7501 89
imp 7494 7502
imp 7503 89
imp 7504 89
imp 2614 7505
imp 7506 89
imp 7507 89
imp 7475 7508
imp 7509 89
imp 7420 2651
imp 2660 7438
all 7512
all 7513
imp 7514 2681
imp 7515 89
imp 7516 89
imp 563 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 2696
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
= 7458 69
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 2702 7535
imp 7404 7536
imp 7537 89
imp 7530 7538
imp 7539 89
imp 7540 89
imp 2655 7541
imp 7542 89
imp 7543 89
imp 7511 7544
imp 7545 89
imp 7510 7546
imp 7474 7547
imp 1836 7548
imp 2550 7549
imp 7415 7550
all 7551
all 7552
all 7553
all 7554
all 7555
spec 2729 869 3030
spec 7556 862 7557
spec 7400 583 7558
spec 7270 127 7559
spec 7172 17 7560
spec 7025 5 7561
spec 6891 1 7562
mp 3432 7563 3030
mp 3040 7564 3030
mp 2550 7565 3030
mp 6826 7566 3030
mp 6557 7567 3030
mp 6617 6810 7568
spec 6578 142 7569
mp 6337 7570 3030
mp 6560 3030 7571
intro 7572
gen 7573
mp 6559 3030 7574
intro 7575
dne 7576
mp 6544 3030 7577
intro 7578
gen 7579
mp 2773 3030 7580
intro 7581
dne 7582
intro 7583
intro 7584
intro 7585
gen 7586
gen 7587
gen 7588
intro 7589
intro 7590
intro 7591
gen 7592
gen 7593
gen 7594
mp 2818 6543 7595
intro 7596
imp 3160 6618
imp 6234 6618
imp 6625 3178
all 7600
all 7601
imp 7602 6646
imp 7603 89
imp 7604 89
imp 563 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
= 6003 6236
imp 7614 89
imp 7613 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
= 3202 707
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 6244 7625
imp 3201 7626
imp 7627 89
imp 7620 7628
imp 7629 89
imp 7630 89
imp 7599 7631
imp 7632 89
imp 7633 89
imp 7598 7634
imp 7635 89
imp 5532 2590
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 2550 3756
imp 3201 7642
imp 7643 89
imp 7641 7644
imp 7645 89
imp 7646 89
imp 2557 7647
imp 7648 89
imp 7649 89
imp 5516 7650
imp 7651 89
imp 3237 6958
imp 6300 6958
imp 6965 3255
all 7655
all 7656
imp 7657 6985
imp 7658 89
imp 7659 89
imp 563 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
* 1 2331
= 7669 5717
imp 7670 89
imp 7668 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
= 3279 2331
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 6323 7681
imp 3278 7682
imp 7683 89
imp 7676 7684
imp 7685 89
imp 7686 89
imp 7654 7687
imp 7688 89
imp 7689 89
imp 7653 7690
imp 7691 89
= 250 51
imp 7693 89
all 7694
imp 7695 89
spec 196 51 3030
= 4828 5
imp 7698 89
all 7699
imp 7700 89
imp 7701 254
imp 4878 7702
imp 123 254
imp 428 7704
all 7705
spec 140 249 3030
spec 7706 1034 7707
spec 7703 51 7708
mp 3278 7709 5371
mp 3237 7710 3030
mp 7696 7697 7711
intro 7712
dne 7713
intro 7714
mp 7653 3030 7715
= 0 6236
= 298 5717
imp 7718 89
all 7719
imp 7720 89
spec 5353 6236 5354
= 298 869
imp 7723 89
all 7724
imp 7725 89
= 298 1034
imp 7727 89
all 7728
imp 7729 89
* 1067 5
= 298 7731
imp 7732 89
all 7733
imp 7734 89
imp 302 7735
imp 5352 7736
spec 631 869 3030
spec 7737 862 7738
= 0 869
imp 7740 89
= 2 1034
imp 7742 89
all 7743
imp 7744 89
spec 4257 869 4258
spec 112 869 3030
mp 7745 7746 7747
subst 206 0 869 3030 4278
mp 3434 3030 7749
intro 7750
mp 7741 7748 7751
mp 7730 7739 7752
= 0 862
imp 7754 89
= 2 869
imp 7756 89
all 7757
imp 7758 89
spec 4257 862 4258
spec 112 862 3030
mp 7759 7760 7761
subst 206 0 862 3030 4278
mp 3031 3030 7763
intro 7764
mp 7755 7762 7765
mp 7726 7753 7766
mp 7721 7722 7767
= 1 5717
refl 6236
law 7770
subst 7769 6236 0 3030 7771
mp 7717 7768 7772
intro 7773
mp 6300 7774 3030
intro 7775
dne 7776
intro 7777
mp 7654 3030 7778
s 2331
+ 7780 1
= 7781 6632
imp 7782 89
all 7783
imp 7784 89
+ 6637 2331
= 17 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7785 7791
imp 7792 89
imp 7793 89
imp 7602 7794
imp 7795 89
imp 7796 89
imp 563 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
* 59 707
= 7806 6236
imp 7807 89
imp 7805 7808
imp 7809 89
spec 7674 59 3030
= 1486 6971
imp 7812 89
all 7813
imp 7814 89
+ 6976 1484
= 17 7816
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 7815 7821
imp 7822 89
imp 7823 89
imp 7657 7824
imp 7825 89
imp 7826 89
imp 563 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 5603 7835
imp 1027 4852
all 7837
all 7838
imp 7839 1121
imp 7840 89
imp 7841 89
imp 563 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
+ 2558 862
= 184 7851
imp 7852 89
all 7853
imp 7854 89
imp 7855 4852
all 7856
all 7857
* 862 127
s 7859
+ 7860 1
+ 1579 142
s 7862
* 7863 5
s 7864
= 7861 7865
imp 7866 89
all 7867
imp 7868 89
* 1 7865
+ 7870 7859
= 17 7871
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 7869 7876
imp 7877 89
imp 7878 89
imp 7858 7879
imp 7880 89
imp 7881 89
imp 563 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7850 7890
all 7891
= 435 3369
imp 7893 89
all 7894
imp 7895 89
+ 3374 142
= 17 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 7896 7902
imp 7903 89
imp 7904 89
imp 3366 7905
imp 7906 89
imp 7907 89
imp 563 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 1027 5030
all 7917
all 7918
imp 7919 1121
imp 7920 89
imp 7921 89
imp 563 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
+ 3162 862
= 184 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 5030
all 7936
all 7937
+ 1794 142
s 7939
* 7940 5
s 7941
= 1486 7942
imp 7943 89
all 7944
imp 7945 89
* 1 7942
+ 7947 1484
= 17 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 7946 7953
imp 7954 89
imp 7955 89
imp 7938 7956
imp 7957 89
imp 7958 89
imp 563 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7930 7967
all 7968
all 7969
imp 6315 7970
imp 1027 5208
all 7972
all 7973
imp 7974 1121
imp 7975 89
imp 7976 89
imp 563 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 1480 5208
all 7986
all 7987
imp 7988 1504
imp 7989 89
imp 7990 89
imp 563 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7985 7999
all 8000
all 8001
imp 7850 8002
all 8003
spec 1521 1034 3030
spec 8004 583 8005
spec 7971 5 8006
mp 7916 8007 3030
spec 7892 142 8008
spec 7836 1 8009
mp 5532 8010 3030
mp 7805 3030 8011
* 69 2331
= 8013 1
* 6000 1707
* 2454 6000
= 8016 1
* 869 1707
* 1034 6000
= 8019 3202
refl 8018
law 8021
subst 8020 1707 862 3030 8022
* 1 6000
= 8016 8024
refl 8015
law 8026
subst 8025 6000 869 3030 8027
subst 8017 8018 6236 8023 8028
* 5 2459
* 1 8030
= 1 8016
* 5 5997
* 5 6050
* 17 8034
= 8035 1
* 64 2459
* 5 17
* 8038 1
* 5 70
= 8039 8040
spec 85 5 6018
spec 8041 2459 8042
* 59 2459
* 69 6050
* 1 6050
= 8045 8046
= 70 1707
spec 66 5 3030
spec 8048 1 8049
refl 8044
law 8051
subst 8047 59 64 8050 8052
= 1 8045
all 6071
spec 86 5 3030
spec 8055 1 8056
spec 84 2459 8057
subst 8054 8044 8033 8058 8052
subst 8036 8044 8037 8053 8059
subst 8036 8037 8031 8043 8060
* 5 5999
* 17 6001
= 8063 70
refl 8062
law 8065
subst 8064 5999 5997 6042 8066
* 2454 1
* 17 1245
= 8068 8069
spec 8055 127 8056
spec 8070 1707 8071
subst 8017 8062 8033 8067 8072
subst 8017 8033 8031 8061 8073
subst 8032 8015 8031 8074 8027
* 64 707
* 8038 2331
= 8077 8039
refl 8076
law 8079
subst 8078 707 2459 6009 8080
= 8013 7669
refl 7806
law 8083
subst 8082 59 64 8050 8084
subst 8014 8076 8037 8081 8085
subst 8014 8037 8031 8043 8086
subst 8014 8031 8015 8075 8087
subst 8014 8015 6236 8029 8088
mp 7807 8012 8089
intro 8090
mp 7810 7811 8091
intro 8092
mp 7676 3030 8093
= 3279 142
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
= 4880 583
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
= 4880 2205
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 4885 8109
imp 8104 8110
imp 5004 8111
imp 5063 7154
imp 7074 8113
imp 5185 8114
all 8115
spec 2532 1034 3030
spec 8116 127 8117
spec 8112 17 8118
mp 4827 8119 3030
imp 3434 2549
= 6006 1034
imp 8122 89
imp 6315 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 3457 8099
imp 3278 8129
imp 8130 89
imp 8128 8131
imp 8132 89
imp 8133 89
imp 8121 8134
imp 8135 89
imp 8136 89
imp 6299 8137
imp 8138 89
imp 4832 3031
imp 3495 3031
imp 7031 4852
all 8142
all 8143
imp 8144 7051
imp 8145 89
imp 8146 89
imp 563 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8155 3498
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 6393
imp 8161 89
imp 8162 89
imp 8141 8163
imp 8164 89
imp 8165 89
imp 8140 8166
imp 8167 89
imp 8168 6392
imp 5142 4128
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 6462
imp 8175 89
imp 8176 89
imp 4788 8177
imp 8178 89
imp 8179 89
imp 5128 8180
imp 8181 89
imp 8182 6461
all 8183
imp 5311 1234
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 1244 5237
imp 5231 8190
imp 8191 89
imp 8189 8192
imp 8193 89
imp 8194 89
imp 1182 8195
imp 8196 89
imp 8197 89
imp 5297 8198
imp 8199 89
imp 8200 8191
all 8201
all 8202
spec 1747 1034 3030
spec 8203 869 8204
spec 8184 583 8205
spec 8169 127 8206
mp 8139 8207 3030
mp 3278 8208 5371
mp 3457 8209 3030
mp 8099 8120 8210
= 1420 869
imp 8212 89
imp 5603 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 3040 6838
imp 3278 8219
imp 8220 89
imp 8218 8221
imp 8222 89
imp 8223 89
imp 3359 8224
imp 8225 89
imp 8226 89
imp 5587 8227
imp 8228 89
imp 6906 3451
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8234 6412
imp 8235 89
imp 8236 89
imp 8121 8237
imp 8238 89
imp 8239 89
imp 6892 8240
imp 8241 89
imp 8242 6411
imp 5142 3498
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 7093
imp 8249 89
imp 8250 89
imp 3977 8251
imp 8252 89
imp 8253 89
imp 5128 8254
imp 8255 89
imp 8256 7092
all 8257
spec 8203 862 8204
spec 8258 142 8259
spec 8243 17 8260
mp 8229 8261 3030
mp 3278 8262 5371
mp 3040 8263 3030
mp 6838 8211 8264
intro 8265
intro 8266
mp 7683 8094 8267
intro 8268
mp 7686 7779 8269
intro 8270
mp 7689 7716 8271
intro 8272
intro 8273
mp 2589 3030 3030
intro 8275
intro 8276
mp 7637 3030 8277
intro 8278
dne 8279
mp 2589 8274 8280
intro 8281
mp 5532 3030 3030
intro 8283
intro 8284
mp 7637 3030 8285
intro 8286
dne 8287
mp 5532 8282 8288
intro 8289
mp 7638 8290 3030
mp 7692 3030 8291
intro 8292
gen 8293
mp 7640 3030 8294
intro 8295
dne 8296
intro 8297
mp 7643 3030 3030
intro 8299
intro 8300
mp 7645 3030 8301
intro 8302
dne 8303
mp 7643 8298 8304
intro 8305
mp 7641 3030 3030
intro 8307
intro 8308
mp 7645 3030 8309
intro 8310
dne 8311
mp 7641 8306 8312
intro 8313
mp 7646 3030 3030
intro 8315
intro 8316
mp 7648 3030 8317
intro 8318
dne 8319
mp 7646 8314 8320
intro 8321
mp 2557 3030 3030
intro 8323
intro 8324
mp 7648 3030 8325
intro 8326
dne 8327
mp 2557 8322 8328
intro 8329
mp 7649 3030 3030
intro 8331
intro 8332
mp 7651 3030 8333
intro 8334
dne 8335
mp 7649 8330 8336
intro 8337
mp 5516 3030 3030
intro 8339
intro 8340
mp 7651 3030 8341
intro 8342
dne 8343
mp 5516 8338 8344
intro 8345
mp 7652 8346 3030
intro 8347
mp 2591 3030 8277
intro 8349
dne 8350
mp 2589 8348 8351
intro 8352
mp 2588 3030 3030
intro 8354
intro 8355
mp 2591 3030 8356
intro 8357
dne 8358
mp 2588 8353 8359
intro 8360
mp 2592 8361 3030
mp 7636 3030 8362
intro 8363
gen 8364
mp 2594 3030 8365
intro 8366
dne 8367
intro 8368
mp 2603 3030 3030
intro 8370
intro 8371
mp 2605 3030 8372
intro 8373
dne 8374
mp 2603 8369 8375
intro 8376
mp 2595 3030 3030
intro 8378
intro 8379
mp 2605 3030 8380
intro 8381
dne 8382
mp 2595 8377 8383
intro 8384
mp 2606 3030 3030
intro 8386
intro 8387
mp 2608 3030 8388
intro 8389
dne 8390
mp 2606 8385 8391
intro 8392
mp 2608 3030 8325
intro 8394
dne 8395
mp 2557 8393 8396
intro 8397
mp 2609 3030 3030
intro 8399
intro 8400
mp 2611 3030 8401
intro 8402
dne 8403
mp 2609 8398 8404
intro 8405
mp 2556 3030 3030
intro 8407
intro 8408
mp 2611 3030 8409
intro 8410
dne 8411
mp 2556 8406 8412
intro 8413
mp 2612 8414 3030
intro 8415
intro 8416
intro 8417
intro 8418
intro 8419
gen 8420
gen 8421
gen 8422
gen 8423
gen 8424
gen 8425
gen 8426
mp 2730 7597 8427
intro 8428
imp 636 338
imp 338 636
imp 8431 89
imp 8430 8432
imp 847 2498
all 8434
imp 726 259
imp 258 8436
all 8437
= 59 161
imp 8439 89
all 8440
imp 8441 89
imp 8442 258
imp 258 8442
imp 8444 89
imp 8443 8445
imp 8446 89
imp 8438 8447
all 8448
spec 2524 5 3030
spec 8449 1 8450
spec 2522 17 8451
mp 2003 3030 3030
intro 8453
intro 8454
mp 2005 3030 8455
intro 8456
dne 8457
spec 2002 1 8458
mp 847 8459 3030
mp 260 8460 3030
subst 847 1 127 8461 3030
mp 2263 3030 8462
intro 8463
dne 8464
intro 8465
intro 8466
gen 8467
mp 8435 8452 8468
mp 8430 3030 3030
intro 8470
intro 8471
mp 8433 8469 8472
intro 8473
dne 8474
mp 636 8475 3030
mp 338 3030 8476
intro 8477
intro 8478
intro 8479
intro 8480
gen 8481
gen 8482
gen 8483
mp 2533 8429 8484
intro 8485
imp 2463 258
imp 258 2463
imp 8488 89
imp 8487 8489
= 59 6050
imp 8491 89
all 8492
imp 8493 89
imp 8494 510
imp 510 8494
imp 8496 89
imp 8495 8497
imp 8498 89
imp 8438 8499
imp 8442 847
imp 847 8442
imp 8502 89
imp 8501 8503
imp 8504 89
imp 2500 8505
all 8506
spec 2512 5 3030
spec 8507 17 8508
spec 8500 1 8509
mp 2516 8510 3030
mp 8487 3030 3030
intro 8512
intro 8513
mp 8490 8511 8514
intro 8515
dne 8516
spec 6043 5 6044
subst 291 69 8038 8518 3030
mp 2463 8517 8519
intro 8520
mp 2517 3030 8521
subst 4272 69 8038 8518 4269
imp 3863 89
= 70 163
imp 8525 89
all 8526
imp 8527 89
imp 8524 8528
spec 639 1 3030
spec 638 5 8530
spec 8529 17 8531
mp 258 8532 3030
subst 291 8038 69 8523 8533
intro 8534
mp 2518 8522 8535
intro 8536
intro 8537
gen 8538
gen 8539
gen 8540
mp 2525 8486 8541
intro 8542
* 17 51
spec 53 17 3030
= 59 163
imp 8546 89
all 8547
imp 8548 89
imp 510 2485
imp 258 8550
all 8551
imp 8552 89
imp 2481 8553
imp 8554 89
imp 8555 89
imp 97 8556
imp 8557 89
= 55 127
imp 8559 89
all 8560
imp 8561 89
imp 847 2485
imp 510 8563
all 8564
imp 8565 89
imp 8562 8566
imp 8567 89
imp 8568 89
imp 2481 8569
imp 8570 89
= 59 2331
imp 8572 89
all 8573
imp 8574 89
* 142 51
= 59 8576
imp 8577 89
all 8578
imp 8579 89
imp 8575 8580
imp 8442 8581
imp 8571 8582
= 55 142
imp 8584 89
all 8585
imp 8586 89
imp 726 2485
imp 847 8588
all 8589
imp 8590 89
imp 8587 8591
imp 8592 89
imp 8593 89
imp 8562 8594
imp 8595 89
= 59 8544
imp 8597 89
all 8598
imp 8599 89
imp 2458 8600
imp 2463 8601
imp 8596 8602
all 8603
imp 2439 847
imp 726 8605
all 8606
imp 8607 89
imp 2431 8608
imp 8609 89
imp 8610 89
imp 2435 8611
imp 8612 89
imp 2453 2463
imp 2458 8614
imp 8613 8615
all 8616
all 8617
spec 2470 1 3030
spec 2469 5 8619
spec 8618 51 8620
spec 8604 17 8621
spec 8583 1 8622
spec 2496 1 3030
spec 2495 5 8624
mp 2500 8625 3030
mp 8558 8623 8626
= 1707 70
spec 8547 17 3030
subst 4298 70 1707 6045 4295
mp 8628 8629 8630
intro 8631
mp 8549 8627 8632
mp 2504 8633 3030
subst 291 8544 17 8545 8634
intro 8635
mp 2505 3030 8636
= 70 142
imp 8638 89
all 8639
imp 8640 89
= 70 2237
imp 8642 89
all 8643
imp 8644 89
imp 8641 8645
spec 638 17 8530
spec 8646 5 8647
mp 510 8648 3030
intro 8649
mp 2506 8637 8650
intro 8651
intro 8652
gen 8653
gen 8654
gen 8655
mp 2513 8543 8656
intro 8657
spec 97 5 3030
mp 2481 3030 8659
mp 97 3030 6157
spec 2473 1 3030
spec 2472 51 8662
spec 8434 1 3030
mp 510 8664 3030
mp 258 8665 3030
mp 259 8663 8666
intro 8667
intro 8668
gen 8669
mp 2488 8661 8670
intro 8671
mp 2491 8660 8672
intro 8673
intro 8674
gen 8675
gen 8676
mp 2497 8658 8677
intro 8678
spec 92 5 3030
subst 338 5 1 3030 8680
intro 8681
gen 8682
gen 8683
mp 2474 8679 8684
intro 8685
* 127 862
= 59 8687
imp 8688 89
all 8689
imp 8690 89
= 59 1141
imp 8692 89
all 8693
imp 8694 89
* 142 869
= 59 8696
imp 8697 89
all 8698
imp 8699 89
* 142 862
= 59 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 258
imp 8700 8706
all 8707
imp 8708 89
imp 8695 8709
imp 8710 89
imp 8711 89
imp 8691 8712
imp 8713 89
imp 8714 89
all 8715
* 583 1034
= 59 8717
imp 8718 89
all 8719
imp 8720 89
imp 8721 2157
all 8722
imp 8723 89
imp 258 8724
imp 8725 89
imp 8726 89
imp 8700 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
spec 2422 6014 3030
spec 8732 6000 8733
= 70 6050
imp 8735 89
all 8736
imp 8737 89
= 330 1141
imp 8739 89
all 8740
imp 8741 89
= 330 8687
imp 8743 89
all 8744
imp 8745 89
mp 8711 3030 3030
intro 8747
intro 8748
mp 8713 3030 8749
intro 8750
dne 8751
mp 8708 3030 3030
intro 8753
intro 8754
mp 8710 8752 8755
intro 8756
dne 8757
spec 8707 17 8758
= 2449 2449
spec 8744 583 3030
refl 2449
law 8762
mp 8760 8761 8763
intro 8764
mp 8746 8759 8765
= 2454 2454
spec 8740 142 3030
refl 2454
law 8769
mp 8767 8768 8770
intro 8771
mp 8742 8766 8772
* 142 583
= 330 8774
imp 8775 89
all 8776
imp 8777 89
= 70 8774
imp 8779 89
all 8780
imp 8781 89
imp 338 1249
imp 2263 8783
imp 291 1616
imp 1718 8785
all 8786
spec 342 17 3030
spec 8787 5 8788
spec 8784 6050 8789
= 330 8701
imp 8791 89
all 8792
imp 8793 89
= 330 8696
imp 8795 89
all 8796
imp 8797 89
* 583 869
= 59 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 510
imp 8721 8804
= 70 8701
imp 8806 89
all 8807
imp 8808 89
all 8805
imp 8810 89
imp 8809 8811
= 70 8696
imp 8813 89
all 8814
imp 8815 89
imp 8812 89
imp 8817 89
imp 8816 8818
mp 8817 3030 3030
intro 8820
intro 8821
mp 8819 3030 8822
intro 8823
dne 8824
mp 8810 3030 3030
intro 8826
intro 8827
mp 8812 8825 8828
intro 8829
dne 8830
spec 8805 17 8831
mp 8798 8832 3030
mp 8794 8833 3030
mp 334 8790 8834
* 583 862
= 59 8836
imp 8837 89
all 8838
imp 8839 89
* 583 17
* 8841 1
= 8842 2205
imp 8843 89
all 8844
imp 8845 89
imp 291 8846
* 862 17
* 8848 1
= 8849 5985
imp 8850 89
all 8851
imp 8852 89
imp 291 8853
all 8854
spec 2426 127 3030
spec 8855 1 8856
spec 8847 142 8857
imp 2822 2439
imp 2541 8859
= 1612 862
imp 8861 89
all 8862
imp 8863 89
all 8860
imp 8865 89
imp 8864 8866
= 1612 869
imp 8868 89
all 8869
imp 8870 89
imp 8867 89
imp 8872 89
imp 8871 8873
mp 8872 3030 3030
intro 8875
intro 8876
mp 8874 3030 8877
intro 8878
dne 8879
mp 8865 3030 3030
intro 8881
intro 8882
mp 8867 8880 8883
intro 8884
dne 8885
spec 8860 1 8886
= 6029 8696
imp 8888 89
all 8889
imp 8890 89
imp 8846 291
imp 1836 8892
imp 8853 291
imp 2550 8894
all 8895
spec 1573 127 3030
spec 8896 1 8897
spec 8893 862 8898
mp 1318 8899 3030
= 1 2237
refl 330
law 8902
subst 8901 330 5 3030 8903
mp 8816 3030 3030
intro 8905
intro 8906
mp 8819 3030 8907
intro 8908
dne 8909
subst 8721 5 330 8904 8910
mp 8891 8900 8911
mp 2822 8887 8912
= 6029 8701
imp 8914 89
all 8915
imp 8916 89
spec 8893 583 8898
mp 1318 8918 3030
mp 8809 3030 3030
intro 8920
intro 8921
mp 8812 8825 8922
intro 8923
dne 8924
subst 8803 5 330 8904 8925
mp 8917 8919 8926
mp 2439 8913 8927
mp 726 8858 8928
subst 8840 330 5 3030 8929
mp 8782 8835 8930
mp 8778 3030 8931
intro 8932
gen 8933
mp 337 8773 8934
intro 8935
dne 8936
mp 8738 3030 8937
intro 8938
gen 8939
mp 8716 8734 8940
intro 8941
dne 8942
mp 2463 3030 8943
intro 8944
= 1 2459
= 1420 0
subst 515 5 0 3030 6155
spec 49 17 3030
subst 8947 0 5 8948 8949
refl 8038
law 8951
subst 8946 8038 0 8950 8952
spec 102 1 3030
subst 291 0 8038 8953 8954
mp 2463 3030 8955
intro 8956
mp 293 8945 8957
intro 8958
dne 8959
intro 8960
intro 8961
intro 8962
gen 8963
gen 8964
gen 8965
gen 8966
gen 8967
mp 2471 8686 8968
intro 8969
* 2331 1
= 8971 161
imp 8972 89
all 8973
imp 8974 89
spec 8973 1 3030
subst 5988 5989 163 5995 6097
mp 1566 8976 8977
intro 8978
mp 8975 3030 8979
intro 8980
gen 8981
mp 290 3030 8982
intro 8983
dne 8984
intro 8985
gen 8986
gen 8987
gen 8988
mp 2427 8970 8989
intro 8990
= 128 127
imp 8992 89
all 8993
imp 8994 89
imp 726 2157
all 8996
imp 8997 89
imp 258 8998
imp 8999 89
imp 9000 89
imp 847 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 8995 9006
= 25 142
imp 9008 89
all 9009
imp 9010 89
imp 9011 2417
all 9012
spec 2420 5 3030
spec 9013 5 9014
spec 9007 1 9015
mp 4206 9016 4284
gen 9017
gen 9018
mp 2423 8991 9019
intro 9020
= 25 394
imp 9022 89
all 9023
imp 9024 89
imp 9025 2417
all 9026
all 9027
imp 2420 9028
all 9029
= 25 0
imp 9031 89
all 9032
imp 9033 89
imp 9034 2417
all 9035
all 9036
ind 2420
imp 510 2097
all 9039
imp 9040 89
imp 92 9041
imp 9042 89
imp 9043 89
imp 258 9044
imp 9045 89
spec 2415 1 3030
= 70 17
imp 9048 89
all 9049
imp 9050 89
imp 510 510
imp 258 9052
all 9053
imp 9054 89
imp 9051 9055
imp 9056 89
imp 9057 89
imp 291 9058
imp 9059 89
spec 2095 5 3030
mp 9034 9061 3030
subst 515 5 0 9062 6155
spec 2105 1 3030
subst 9060 0 5 9063 9064
mp 9046 9047 9065
intro 9066
intro 9067
gen 9068
gen 9069
mp 9037 9038 9070
imp 1181 261
= 2122 17
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
imp 773 9077
imp 9078 89
imp 843 9079
imp 9080 89
imp 9072 9081
imp 9082 89
imp 9083 89
all 9084
spec 2155 1 3030
spec 2154 5 9086
imp 2408 89
all 9088
imp 9089 89
imp 2289 89
all 9091
= 25 583
imp 9093 89
all 9094
imp 9095 89
imp 9096 2417
= 25 862
imp 9098 89
all 9099
imp 9100 89
imp 9101 2417
all 9102
spec 9103 1 3030
spec 9097 17 9104
= 7 434
imp 9106 89
all 9107
imp 9108 89
spec 247 1 3030
spec 246 127 9110
= 128 434
imp 9112 89
all 9113
imp 9114 89
imp 980 201
imp 2388 9116
spec 3842 17 3843
spec 9117 394 9118
mp 9080 3030 3030
intro 9120
intro 9121
mp 9082 3030 9122
intro 9123
dne 9124
= 0 17
imp 9126 89
= 2 127
imp 9128 89
all 9129
imp 9130 89
spec 4257 17 4258
spec 112 17 3030
mp 9131 9132 9133
subst 206 0 17 3030 4278
mp 1181 3030 9135
intro 9136
mp 9127 9134 9137
mp 843 9125 9138
mp 773 3030 3030
intro 9140
intro 9141
mp 9078 9139 9142
intro 9143
dne 9144
mp 773 9119 9145
mp 9115 9146 3030
mp 9109 9111 9147
mp 722 9105 9148
imp 2439 2273
all 9150
imp 9151 89
imp 847 9152
imp 9153 89
imp 9154 89
imp 726 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
spec 9158 1 3030
= 17 127
imp 1792 9162
= 298 583
imp 9164 89
all 9165
imp 9166 89
+ 1612 127
= 9168 142
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 2330 9173
imp 9174 89
imp 9167 9175
imp 9176 89
imp 9163 9177
imp 9178 89
imp 2439 258
imp 847 9180
all 9181
imp 9182 89
imp 726 9183
imp 9184 89
imp 9185 89
imp 510 9186
imp 9187 89
imp 9188 9157
imp 9179 9189
= 5 142
imp 2549 9191
= 298 862
imp 9193 89
all 9194
imp 9195 89
+ 1837 17
= 9197 583
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
imp 1027 9202
imp 9203 89
imp 9196 9204
imp 9205 89
imp 9192 9206
imp 9207 89
imp 2822 258
imp 510 9209
all 9210
imp 9211 89
imp 2439 9212
imp 9213 89
imp 9214 89
imp 258 9215
imp 9216 89
imp 2822 9180
all 9218
imp 9219 89
imp 726 9220
imp 9221 89
imp 9222 89
imp 2439 9223
imp 9224 89
imp 9217 9225
imp 9208 9226
all 9227
imp 3031 2383
+ 2596 17
= 9230 127
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
imp 1186 9235
imp 9236 89
imp 7726 9237
imp 9238 89
imp 9229 9239
imp 9240 89
imp 2541 258
imp 510 9242
all 9243
imp 9244 89
imp 2822 9245
imp 9246 89
imp 9247 89
imp 258 9248
imp 9249 89
imp 2541 2166
all 9251
imp 9252 89
imp 510 9253
imp 9254 89
imp 9255 89
imp 2822 9256
imp 9257 89
imp 9250 9258
imp 9241 9259
all 9260
all 9261
spec 2413 127 3030
spec 9262 17 9263
spec 9228 5 9264
spec 9190 1 9265
mp 2400 9266 3030
mp 2289 9267 3030
mp 2408 9161 9268
intro 9269
mp 9160 3030 9270
intro 9271
gen 9272
mp 9092 9149 9273
intro 9274
dne 9275
mp 9090 3030 9276
intro 9277
gen 9278
mp 9085 9087 9279
intro 9280
dne 9281
mp 2417 3030 9282
intro 9283
subst 9060 0 5 8948 9064
mp 9046 9047 9285
intro 9286
mp 2417 3030 9287
intro 9288
mp 293 9284 9289
intro 9290
dne 9291
intro 9292
gen 9293
gen 9294
intro 9295
gen 9296
mp 9030 9071 9297
mp 2421 9021 9298
intro 9299
imp 726 9180
all 9301
imp 9302 89
imp 726 9303
imp 9304 89
imp 9305 89
imp 847 9306
imp 9307 89
imp 9308 9157
imp 2439 2157
all 9310
imp 9311 89
imp 258 9312
imp 9313 89
imp 9314 89
imp 726 9315
imp 9316 89
imp 510 9180
all 9318
imp 9319 89
imp 726 9320
imp 9321 89
imp 9322 89
imp 258 9323
imp 9324 89
imp 9317 9325
all 9326
spec 2177 17 3030
spec 9327 127 9328
spec 9309 1 9329
+ 142 1612
= 2215 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
+ 142 5985
+ 583 1837
= 9339 9340
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9188 9308
imp 9347 9348
* 869 5
+ 583 9350
+ 127 2596
= 9351 9352
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 726 9209
all 9360
imp 9361 89
imp 2439 9362
imp 9363 89
imp 9364 89
imp 847 9365
imp 9366 89
imp 9367 9217
imp 9359 9368
all 9369
* 1034 5
+ 142 9371
+ 127 3202
= 9372 9373
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 847 9242
all 9381
imp 9382 89
imp 2822 9383
imp 9384 89
imp 9385 89
imp 510 9386
imp 9387 89
imp 9388 9250
imp 9380 9389
all 9390
all 9391
spec 2294 127 3030
spec 9392 5 9393
spec 9370 17 9394
spec 9349 1 9395
imp 1792 1993
+ 1612 5
= 9398 142
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 2340 9403
imp 9404 89
imp 9167 9405
imp 9406 89
imp 9397 9407
imp 9408 89
+ 17 5985
= 9410 9340
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9409 9417
imp 292 2000
= 2140 583
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 317 9424
imp 9425 89
imp 443 9426
imp 9427 89
imp 9419 9428
imp 9429 89
+ 862 330
= 2193 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9430 9438
all 9439
spec 2381 17 3030
spec 9440 127 9441
spec 9418 5 9442
mp 2400 9443 3030
mp 9338 9396 9444
mp 2289 9445 3030
mp 2281 9330 9446
intro 9447
intro 9448
gen 9449
gen 9450
gen 9451
gen 9452
mp 2414 9300 9453
intro 9454
imp 1181 206
+ 163 1
= 9457 142
imp 9458 89
imp 2299 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 843 9464
imp 9465 89
imp 9456 9466
imp 9467 89
imp 9468 89
all 9469
= 2107 583
imp 9471 89
imp 773 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 443 9477
imp 9478 89
imp 2317 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
spec 2325 17 3030
spec 9484 5 9485
+ 583 1245
= 2238 9487
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
spec 9492 1 3030
+ 5 70
+ 127 4264
= 9496 9497
spec 2373 0 3030
= 2193 1
+ 163 17
= 9501 1
* 127 0
+ 142 9503
= 1 9504
= 9504 1
+ 127 0
add0 127
law 9508
= 9504 143
refl 9497
law 9511
subst 9510 4264 0 4266 9512
subst 9506 9507 127 9509 9513
subst 9505 9497 127 9514 9512
= 5 127
imp 1181 9516
+ 330 17
= 9518 142
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 1084 9523
imp 9524 89
imp 843 9525
imp 9526 89
imp 9517 9527
imp 9528 89
= 162 583
imp 9530 89
imp 2340 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 718 9536
imp 9537 89
imp 1276 9538
imp 9539 89
imp 1275 2000
+ 1245 5
= 9542 583
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
imp 2299 9547
imp 9548 89
imp 718 9549
imp 9550 89
imp 9541 9551
imp 9552 89
imp 9553 9458
imp 9540 9554
+ 8841 1
= 9556 862
imp 9557 89
imp 4195 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9167 9563
imp 9564 89
imp 1855 9565
imp 9566 89
imp 1792 2951
= 9398 862
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 2340 9573
imp 9574 89
imp 9167 9575
imp 9576 89
imp 9568 9577
imp 9578 89
imp 9579 2342
imp 9567 9580
all 9581
= 2300 869
imp 9583 89
imp 2299 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 843 9589
imp 9590 89
imp 1182 9591
imp 9592 89
imp 1181 2823
= 2122 869
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 773 9599
imp 9600 89
imp 843 9601
imp 9602 89
imp 9594 9603
imp 9604 89
= 2107 862
imp 9605 9606
imp 9593 9607
all 9608
all 9609
spec 2369 127 3030
spec 9610 17 9611
spec 9582 1 9612
spec 9555 5 9613
mp 9468 9614 3030
mp 9529 9615 3030
subst 9502 127 9497 9515 9616
+ 1707 5
= 1 9501
= 9501 42
refl 2140
law 9621
subst 9620 70 1707 6045 9622
subst 9619 2140 9618 9623 9622
+ 5 1707
= 25 42
spec 15 5 3030
spec 9626 1707 9627
= 2193 25
refl 9496
law 9630
subst 9629 70 1707 6045 9631
subst 9500 9625 9618 9628 9632
subst 9500 9618 2140 9624 9633
subst 9500 2140 9497 9617 9634
mp 9498 9499 9635
intro 9636
mp 2375 9495 9637
intro 9638
mp 9494 3030 9639
intro 9640
gen 9641
mp 9470 9486 9642
intro 9643
dne 9644
intro 9645
gen 9646
gen 9647
gen 9648
mp 2382 9455 9649
intro 9650
+ 2331 1
= 9652 583
imp 9653 89
imp 2340 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 718 9659
imp 9660 89
imp 1679 9661
imp 9662 89
imp 9553 2304
imp 9663 9664
imp 718 9665
imp 9579 2345
imp 9567 9667
imp 9167 9668
all 9669
imp 9606 89
imp 773 9671
imp 9672 89
imp 9605 9673
imp 9593 9674
imp 843 9675
all 9676
all 9677
spec 2363 127 3030
spec 9678 17 9679
spec 9670 5 9680
spec 9666 1 9681
mp 843 9682 9138
mp 2311 9683 3030
mp 2133 9684 3030
mp 2108 3030 3030
intro 9686
intro 9687
mp 2110 9685 9688
intro 9689
dne 9690
mp 2108 3030 9691
intro 9692
= 795 1
mp 2121 3030 3030
intro 9695
intro 9696
mp 2132 3030 9697
intro 9698
dne 9699
mp 1181 9700 3030
spec 3 1 3030
= 795 13
* 0 5
spec 49 5 3030
= 707 1707
subst 9706 17 0 3030 4269
subst 4263 9704 0 9705 9707
refl 2107
law 9709
subst 9703 69 0 9708 9710
subst 9694 2 1 9702 9711
subst 9694 1 127 9701 9712
mp 2108 3030 9713
intro 9714
mp 1244 9693 9715
intro 9716
dne 9717
intro 9718
intro 9719
gen 9720
gen 9721
gen 9722
gen 9723
mp 2370 9651 9724
intro 9725
mp 2308 3030 3030
intro 9727
intro 9728
mp 2310 3030 9729
intro 9730
dne 9731
mp 843 9732 3030
= 795 142
imp 9734 89
imp 2388 9735
imp 9736 89
= 2389 583
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 2388 9742
imp 9743 89
imp 2330 9739
imp 9745 89
+ 2653 1
= 9747 862
imp 9748 89
imp 4195 9749
imp 9750 89
imp 2383 89
imp 6197 9752
+ 2331 5
= 9754 583
imp 9755 89
imp 861 9756
imp 9757 89
= 480 862
imp 9759 89
all 9760
imp 9761 89
+ 2653 17
= 9763 862
imp 9764 89
imp 9762 9765
imp 9766 89
+ 2205 1
= 9768 862
imp 9769 89
imp 4195 9770
imp 9771 89
= 142 5
imp 9773 2347
imp 9774 89
imp 9772 9775
imp 9767 9776
= 435 869
imp 9778 89
all 9779
imp 9780 89
+ 2694 127
= 9782 869
imp 9783 89
imp 9781 9784
imp 9785 89
= 7 869
imp 9787 89
all 9788
imp 9789 89
+ 5985 1
= 9791 869
imp 9792 89
imp 9790 9793
imp 9794 89
= 583 5
imp 6197 89
imp 9796 9797
imp 9798 89
imp 9795 9799
imp 9786 9800
all 9801
= 480 1034
imp 9803 89
all 9804
imp 9805 89
+ 6236 17
= 9807 1034
imp 9808 89
imp 9806 9809
imp 9810 89
= 7 1034
imp 9812 89
all 9813
imp 9814 89
+ 9350 1
= 9816 1034
imp 9817 89
imp 9815 9818
imp 9819 89
= 862 5
imp 9821 2347
imp 9822 89
imp 9820 9823
imp 9811 9824
all 9825
all 9826
= 480 1067
imp 9828 89
all 9829
imp 9830 89
* 1034 127
+ 9832 17
= 9833 1067
imp 9834 89
imp 9831 9835
imp 9836 89
= 7 1067
imp 9838 89
all 9839
imp 9840 89
+ 9371 1
= 9842 1067
imp 9843 89
imp 9841 9844
imp 9845 89
imp 9846 2349
imp 9837 9847
all 9848
all 9849
all 9850
= 2332 1579
imp 9852 89
imp 2330 9853
imp 9854 89
= 2341 1579
imp 9856 89
imp 2340 9857
imp 9858 89
imp 9859 2349
imp 9855 9860
all 9861
all 9862
all 9863
all 9864
spec 2356 583 3030
spec 9865 142 9866
spec 9851 127 9867
spec 9827 5 9868
spec 9802 1 9869
spec 9777 17 9870
mp 9758 9871 3030
mp 9746 9872 3030
mp 2383 3030 3030
intro 9874
intro 9875
mp 9753 9873 9876
intro 9877
dne 9878
subst 9751 5 17 9879 3030
intro 9880
mp 2330 3030 3030
mp 9738 9882 3030
intro 9883
mp 9746 9881 9884
mp 2336 3030 9885
intro 9886
gen 9887
mp 9740 3030 9888
intro 9889
dne 9890
intro 9891
mp 9741 3030 3030
intro 9893
intro 9894
mp 9743 3030 9895
intro 9896
dne 9897
mp 9741 9892 9898
intro 9899
mp 2388 3030 3030
intro 9901
intro 9902
mp 9743 3030 9903
intro 9904
dne 9905
mp 2388 9900 9906
intro 9907
imp 1275 9191
imp 718 9744
imp 9910 89
imp 9909 9911
mp 9910 3030 3030
intro 9913
intro 9914
mp 9912 3030 9915
intro 9916
dne 9917
mp 718 9918 3030
mp 9744 9908 9919
intro 9920
mp 2301 3030 3030
intro 9922
intro 9923
mp 2303 3030 9924
intro 9925
dne 9926
mp 2301 9921 9927
intro 9928
mp 2299 3030 3030
intro 9930
intro 9931
mp 2303 3030 9932
intro 9933
dne 9934
mp 2299 9929 9935
intro 9936
mp 2304 9937 3030
mp 9737 3030 9938
intro 9939
gen 9940
mp 2306 9733 9941
intro 9942
dne 9943
intro 9944
intro 9945
intro 9946
gen 9947
gen 9948
gen 9949
gen 9950
mp 2364 9726 9951
intro 9952
= 583 208
imp 9954 89
all 9955
spec 697 142 3030
= 298 394
imp 9958 89
all 9959
imp 9960 89
= 298 434
imp 9962 89
all 9963
imp 9964 89
= 435 5
imp 9966 89
all 9967
imp 9968 89
imp 9969 302
imp 9965 9970
spec 3946 183 3947
spec 9971 142 9972
imp 112 623
spec 190 0 3030
spec 9974 17 9975
mp 9131 9976 9133
mp 9961 9973 9977
intro 9882
intro 9979
mp 2335 3030 9980
intro 9981
dne 9982
mp 2330 9978 9983
mp 9167 9957 9984
= 142 17
imp 1893 89
imp 9986 9987
imp 9988 89
= 435 6
imp 9990 89
all 9991
imp 9992 89
* 208 142
+ 9994 127
= 9995 862
imp 9996 89
imp 9993 9997
imp 9998 89
* 208 17
+ 10000 5
= 10001 862
imp 10002 89
imp 188 10003
imp 10004 89
= 128 583
imp 10006 89
all 10007
imp 10008 89
= 1673 127
imp 10010 89
all 10011
imp 10012 89
= 1786 5
imp 10014 89
all 10015
imp 10016 89
= 8 862
imp 10018 89
all 10019
imp 10020 89
imp 10021 4262
imp 10017 10022
spec 229 142 3030
spec 10023 17 10024
= 480 183
imp 10026 89
all 10027
imp 10028 89
* 6 127
+ 10030 17
= 10031 869
+ 58 142
= 10033 869
imp 10034 722
imp 10032 10035
imp 10029 10036
= 435 394
imp 10038 89
all 10039
imp 10040 89
* 183 5
+ 10042 127
= 10043 1034
* 183 1
+ 10045 583
= 10046 1034
imp 10047 219
imp 10044 10048
imp 10041 10049
all 10050
+ 908 1
= 10052 434
imp 10053 89
all 10054
imp 10055 89
+ 3597 142
= 10057 1067
= 932 1067
imp 10059 219
imp 10058 10060
imp 10056 10061
all 10062
all 10063
= 914 1579
= 917 1579
imp 10066 219
imp 10065 10067
imp 912 10068
all 10069
all 10070
all 10071
= 914 1794
= 917 1794
imp 10074 219
imp 10073 10075
imp 912 10076
all 10077
all 10078
all 10079
all 10080
spec 926 862 3030
spec 10081 1 10082
spec 10072 5 10083
spec 10064 127 10084
spec 10051 17 10085
spec 10037 142 10086
mp 188 10087 3030
mp 10002 10088 3030
mp 9996 10089 3030
mp 10013 10025 10090
= 10052 183
imp 10092 89
all 10093
imp 10094 89
* 6 583
+ 10096 142
= 10097 869
+ 58 17
= 10099 869
imp 10100 10021
imp 10098 10101
imp 10095 10102
+ 1133 1
= 10104 394
imp 10105 89
all 10106
imp 10107 89
+ 10042 583
= 10109 1034
+ 10045 127
= 10111 1034
imp 10112 219
imp 10110 10113
imp 10108 10114
all 10115
+ 1625 1
= 10117 434
imp 10118 89
all 10119
imp 10120 89
+ 3597 862
= 10122 1067
imp 10123 10060
imp 10121 10124
all 10125
all 10126
spec 10072 127 10083
spec 10127 5 10128
spec 10116 142 10129
spec 10103 17 10130
mp 9993 10131 3030
mp 9996 10132 3030
mp 10002 10133 3030
mp 10009 10091 10134
mp 9986 3030 10135
+ 9994 5
= 9995 10137
= 5944 42
imp 10139 9986
= 4505 13
imp 10141 9796
all 10142
spec 46 127 3030
spec 10143 5 10144
spec 10140 9994 10145
= 10097 1
= 869 1
= 10031 10099
refl 142
law 10150
subst 2951 142 17 10135 10151
refl 10001
law 10153
subst 10149 17 142 10152 10154
= 1 10031
subst 10156 10001 862 3030 10154
subst 10148 10001 10137 10155 10157
subst 10147 862 10137 10158 3030
mp 10138 10146 10159
mp 1893 10136 10160
intro 10161
intro 10162
mp 10002 3030 3030
intro 10164
intro 10165
mp 10004 3030 10166
intro 10167
dne 10168
mp 10002 10163 10169
intro 10170
mp 188 3030 3030
intro 10172
intro 10173
mp 10004 3030 10174
intro 10175
dne 10176
mp 188 10171 10177
intro 10178
+ 1420 17
= 10180 869
imp 10181 89
imp 3839 10182
imp 10183 89
subst 10184 583 208 3030 3030
mp 10005 10179 10185
intro 10186
mp 9996 3030 3030
intro 10188
intro 10189
mp 9998 3030 10190
intro 10191
dne 10192
mp 9996 10187 10193
intro 10194
mp 9993 3030 3030
intro 10196
intro 10197
mp 9998 3030 10198
intro 10199
dne 10200
mp 9993 10195 10201
intro 10202
= 10052 5
imp 10204 89
all 10205
imp 10206 89
* 1 583
+ 10208 142
= 10209 869
imp 10210 89
imp 10207 10211
imp 10212 89
subst 10213 583 208 3030 3030
mp 9999 10203 10214
mp 9989 3030 10215
intro 10216
gen 10217
mp 9956 9985 10218
intro 10219
dne 10220
intro 10221
intro 10222
gen 10223
gen 10224
gen 10225
gen 10226
gen 10227
gen 10228
mp 2357 9953 10229
intro 10230
= 2107 142
imp 10232 89
imp 773 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 302 10241
spec 2119 5 3030
spec 10242 1 10243
spec 4257 1 4258
mp 112 10245 3847
subst 206 0 1 3030 4278
mp 206 3030 10247
intro 10248
mp 4255 10246 10249
mp 302 10244 10250
imp 9470 89
imp 1275 206
imp 2345 89
all 10254
imp 10255 89
imp 718 10256
imp 10257 89
imp 10253 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
spec 10261 5 3030
imp 2304 9663
imp 2345 9567
all 10266
imp 9673 9593
all 10268
all 10269
spec 2315 127 3030
spec 10270 17 10271
spec 10267 5 10272
spec 10265 1 10273
mp 2111 10274 3030
mp 2311 10264 10275
intro 10276
mp 10263 3030 10277
intro 10278
gen 10279
mp 2113 3030 10280
intro 10281
dne 10282
mp 10252 3030 10283
intro 10284
gen 10285
mp 2116 10251 10286
intro 10287
dne 10288
mp 2324 3030 10289
intro 10290
imp 206 1756
* 5 0
+ 10293 1
= 10294 17
imp 10295 89
imp 317 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 302 10301
imp 10302 89
imp 10292 10303
imp 10304 89
spec 2322 0 3030
intro 4278
mp 10292 3030 10307
spec 5353 1 5354
mp 302 10309 3030
subst 261 1 0 3030 3133
mp 4254 10310 10311
intro 10312
dne 10313
intro 10314
mp 10302 10308 10315
intro 10316
mp 10305 10306 10317
intro 10318
mp 2324 3030 10319
intro 10320
mp 207 10291 10321
intro 10322
dne 10323
gen 10324
gen 10325
mp 2326 10231 10326
intro 10327
spec 5353 17 5354
= 298 183
imp 10330 89
all 10331
imp 10332 89
imp 201 302
imp 10333 10334
spec 3946 208 3947
spec 10335 17 10336
spec 9974 1 9975
mp 112 10338 3847
mp 623 10337 10339
mp 2110 3030 9142
intro 10341
dne 10342
mp 773 10340 10343
mp 843 10329 10344
refl 17
law 10346
subst 1993 17 0 3030 10347
mp 9126 10345 10348
intro 10349
dne 10350
intro 10351
mp 1182 3030 10352
spec 2305 1 3030
mp 2111 10354 3030
intro 10355
intro 10356
mp 2308 10353 10357
intro 10358
intro 10359
gen 10360
gen 10361
gen 10362
gen 10363
mp 2316 10328 10364
intro 10365
+ 127 69
+ 0 70
= 10367 10368
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
spec 2203 1 3030
spec 2202 5 10376
+ 142 69
= 10378 10368
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
+ 142 70
= 10367 10386
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
+ 142 163
+ 583 330
= 10394 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
+ 583 163
+ 17 330
= 10403 10404
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
= 10394 10404
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 10411 10418
imp 10402 10419
+ 583 2237
= 10421 2248
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
= 10421 2239
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 2246 10435
imp 10428 10436
all 10437
spec 2235 1 3030
spec 2234 5 10439
spec 10438 17 10440
spec 10420 0 10441
+ 127 70
= 10378 10443
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
= 2193 10395
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10411 10457
spec 2258 1 3030
spec 2257 17 10459
spec 10458 5 10460
+ 583 5985
+ 17 1837
= 10462 10463
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 10411
imp 3648 10471
= 330 862
imp 10473 89
all 10474
imp 10475 89
+ 127 9350
+ 17 2596
= 10477 10478
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 2246
imp 10476 10486
all 10487
spec 2268 1 3030
spec 2267 127 10489
spec 10488 17 10490
spec 10472 5 10491
mp 2278 3030 3030
intro 10493
intro 10494
mp 2280 3030 10495
intro 10496
dne 10497
mp 847 3030 3030
intro 10499
intro 10500
mp 2277 10498 10501
intro 10502
dne 10503
mp 847 10492 10504
mp 2214 10505 3030
mp 10450 10461 10506
mp 10393 10442 10507
spec 2271 1 3030
spec 2270 17 10509
mp 2280 3030 6131
intro 10511
dne 10512
mp 510 10510 10513
mp 10385 10508 10514
mp 10375 10377 10515
mp 258 3030 10516
mp 847 3030 10504
imp 2439 510
imp 726 10519
all 10520
imp 10521 89
imp 3648 10522
imp 10523 89
imp 10524 89
imp 8641 10525
mp 10524 3030 3030
intro 10527
intro 10528
mp 10526 3030 10529
intro 10530
dne 10531
mp 10521 3030 3030
intro 10533
intro 10534
mp 10523 10532 10535
intro 10536
dne 10537
spec 10520 1 10538
+ 583 69
= 10540 10368
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
spec 2202 127 10376
= 10540 10386
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
+ 862 163
= 10556 10395
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
= 10556 10404
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10411 10570
imp 10563 10571
+ 869 2237
= 10573 2248
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
= 10573 2239
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 2246 10587
imp 10580 10588
all 10589
spec 2234 127 10439
spec 10590 17 10591
spec 10572 0 10592
+ 583 70
= 10378 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
spec 10458 127 10460
= 9351 10478
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10609 10411
imp 3333 10610
= 330 869
imp 10612 89
all 10613
imp 10614 89
+ 127 9371
+ 17 3202
= 10616 10617
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 2246
imp 10615 10625
all 10626
spec 2267 142 10489
spec 10627 17 10628
spec 10611 127 10629
mp 726 10630 3030
+ 142 1837
= 10462 10632
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
+ 862 9350
= 10640 10478
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
+ 17 9350
+ 862 2596
= 10648 10649
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10647 10656
+ 17 9371
= 10658 9373
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10624 10665
all 10666
spec 2258 142 3030
spec 10667 127 10668
spec 10657 17 10669
mp 10639 10670 3030
mp 9347 10631 10671
mp 10601 10602 10672
mp 10555 10593 10673
mp 510 10510 3030
mp 10385 10674 10675
mp 10547 10548 10676
mp 847 10539 10677
mp 726 10678 3030
intro 10679
intro 10680
gen 10681
mp 2283 10518 10682
intro 10683
mp 2286 10517 10684
intro 10685
intro 10686
intro 10687
gen 10688
gen 10689
gen 10690
gen 10691
mp 2295 10366 10692
intro 10693
+ 0 1245
= 2238 10695
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
+ 17 9503
= 10703 2194
imp 10704 89
all 10705
imp 10706 89
spec 10700 0 3030
+ 5 4264
= 10709 10368
spec 10705 1 3030
= 10703 1
+ 0 163
= 1 10713
= 10713 1
+ 0 1707
spec 3 1707 3030
= 10713 2
refl 10368
law 10719
subst 10718 70 1707 6045 10720
subst 10715 10716 1707 10717 10721
subst 10714 10368 1707 10722 10720
subst 4292 1707 10368 10723 6045
subst 4298 70 5 3030 4295
subst 2346 70 10368 10724 10725
+ 5 0
add0 5
law 10728
= 10703 25
refl 10709
law 10731
subst 10730 4264 0 4266 10732
subst 10712 10727 5 10729 10733
subst 10712 5 10368 10726 10734
mp 10710 10711 10735
intro 10736
mp 10707 10708 10737
intro 10738
mp 10702 3030 10739
intro 10740
gen 10741
mp 290 3030 10742
intro 10743
dne 10744
intro 10745
gen 10746
gen 10747
mp 2272 10694 10748
intro 10749
+ 127 1837
= 9339 10751
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
+ 142 2596
= 9351 10759
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
+ 862 9371
+ 583 3202
= 10767 10768
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
* 869 707
+ 583 10776
= 10777 10759
imp 10778 89
all 10779
imp 10780 89
spec 10773 69 3030
* 862 69
+ 142 10783
* 862 70
+ 127 10785
= 10784 10786
spec 10779 70 3030
= 10777 1
* 8848 5
+ 142 10790
* 869 127
* 10792 17
+ 583 10793
= 10794 1
+ 583 8848
= 10796 1
= 9339 1
+ 127 8849
* 10792 5
+ 142 10800
= 10801 1
* 17 862
* 1 10803
+ 10804 127
* 869 163
+ 142 10806
= 1 10807
= 10807 1
+ 127 10804
spec 5945 10804 5946
= 10807 143
= 10806 1
* 862 1707
* 869 6000
= 10815 1
* 1 8848
* 5 10792
= 10818 59
* 1 869
= 2596 10820
spec 66 862 3030
spec 10821 17 10822
refl 10817
law 10824
subst 10819 8848 10803 10823 10825
* 1 862
* 10827 17
* 1102 1
* 5 2596
= 10829 10830
spec 85 862 6018
spec 10831 17 10832
* 1837 17
* 9350 127
= 10835 1420
spec 10821 1 10822
refl 10834
law 10838
subst 10836 1837 10827 10837 10839
= 1 10835
* 9350 1
* 869 59
= 10842 10843
* 9371 1
* 1034 59
= 10845 10846
all 10847
spec 86 862 3030
spec 10848 1 10849
spec 10844 17 10850
subst 10841 10834 10814 10851 10839
subst 10816 10834 10828 10840 10852
subst 10816 10828 10817 10833 10853
subst 10816 10817 10804 10826 10854
= 10806 2596
refl 10785
law 10857
subst 10856 70 1707 6045 10858
subst 10813 10814 10804 10855 10859
refl 10786
law 10861
subst 10812 10785 10804 10860 10862
subst 10809 10810 10805 10811 10863
subst 10808 10786 10805 10864 10862
= 10801 143
= 10800 1
* 10803 1
* 127 869
* 10869 5
= 10870 1
* 17 10827
* 127 1102
= 10873 1
* 1707 862
spec 6059 862 6060
* 70 862
* 163 869
= 10878 10820
refl 10877
law 10880
subst 10879 70 1707 6045 10881
= 1 10878
spec 6071 862 6074
subst 10883 10877 10872 10884 10881
subst 10874 10877 10875 10882 10885
subst 10874 10875 10804 10876 10886
* 17 1837
* 127 9350
= 10889 330
refl 10888
law 10891
subst 10890 1837 10827 10837 10892
* 10869 1
* 127 2596
= 10894 10895
spec 6072 862 6073
spec 10896 1 10897
subst 10871 10888 10872 10893 10898
subst 10871 10872 10804 10887 10899
= 10800 64
refl 8849
law 10902
subst 10901 8848 10803 10823 10903
subst 10867 10868 10804 10900 10904
refl 10799
law 10906
subst 10866 8849 10804 10905 10907
subst 10802 10810 10805 10811 10908
subst 10802 10805 10786 10865 10909
+ 142 64
= 9339 10911
= 1 10792
refl 8848
law 10914
subst 10913 8848 583 3030 10915
refl 2207
law 10917
subst 10912 583 8848 10916 10918
subst 10798 10799 10786 10910 10919
subst 10797 2207 10786 10920 3030
+ 583 1707
= 10794 10922
refl 10791
law 10924
subst 10923 8848 583 3030 10925
subst 10795 2206 10786 10921 10926
* 5 10803
+ 10928 142
= 1 10794
+ 142 10928
spec 4506 10928 4507
= 10794 1673
= 10793 1
* 10803 5
* 10869 17
= 10936 1
* 17 1350
* 17 869
* 127 10939
= 10940 1
* 8038 862
= 6049 6079
spec 8055 17 8056
spec 10943 862 10944
* 69 862
* 707 869
= 10947 10820
refl 10946
law 10949
subst 10948 69 8038 8518 10950
= 1 10947
= 1565 5989
spec 6072 5 6073
spec 10953 862 10954
subst 10952 10946 10938 10955 10950
subst 10941 10946 10942 10951 10956
subst 10941 10942 10928 10945 10957
* 17 5985
* 869 17
* 127 10960
= 10961 330
spec 10821 5 10822
refl 10959
law 10964
subst 10962 5985 1350 10963 10965
spec 10896 5 10897
subst 10937 10959 10938 10966 10967
subst 10937 10938 10928 10958 10968
= 10793 1707
refl 10790
law 10971
subst 10970 8848 10803 10823 10972
subst 10934 10935 10928 10969 10973
subst 10933 10790 10928 10974 10925
subst 10795 10931 10929 10932 10975
subst 10930 10791 10929 10976 10925
= 10777 1673
= 10776 1
* 862 8038
* 869 2459
= 10981 1
* 5 8848
* 17 10792
= 10984 70
refl 10983
law 10986
subst 10985 8848 10803 10823 10987
* 1350 17
* 10939 1
* 17 2596
= 10990 10991
spec 8055 862 8056
spec 10992 17 10993
* 5985 17
* 10960 127
= 10996 1420
refl 10995
law 10998
subst 10997 5985 1350 10963 10999
= 1 10996
* 10960 1
* 869 70
= 11002 11003
spec 10848 5 10849
spec 11004 17 11005
subst 11001 10995 10980 11006 10999
subst 10982 10995 10989 11000 11007
subst 10982 10989 10983 10994 11008
subst 10982 10983 10928 10988 11009
= 10776 2596
refl 10783
law 11012
subst 11011 69 8038 8518 11013
subst 10979 10980 10928 11010 11014
refl 10784
law 11016
subst 10978 10783 10928 11015 11017
subst 10789 10931 10929 10932 11018
subst 10789 10929 10791 10977 11019
subst 10789 10791 10786 10927 11020
mp 10787 10788 11021
intro 11022
mp 10781 10782 11023
intro 11024
mp 10775 3030 11025
intro 11026
gen 11027
mp 2210 3030 11028
intro 11029
dne 11030
mp 10766 3030 11031
intro 11032
gen 11033
mp 2213 3030 11034
intro 11035
dne 11036
mp 10758 3030 11037
intro 11038
gen 11039
mp 2262 3030 11040
intro 11041
dne 11042
intro 11043
intro 11044
gen 11045
gen 11046
gen 11047
gen 11048
mp 2269 10750 11049
intro 11050
spec 9345 1 3030
= 2239 2238
spec 9333 5 3030
+ 142 8841
= 1 11055
refl 2238
law 11057
subst 11056 2238 2239 3030 11058
mp 11053 11054 11059
intro 11060
mp 9335 11052 11061
intro 11062
mp 9347 3030 11063
intro 11064
gen 11065
mp 2242 3030 11066
intro 11067
dne 11068
mp 9338 3030 11069
intro 11070
gen 11071
mp 2245 3030 11072
intro 11073
dne 11074
intro 11075
gen 11076
gen 11077
gen 11078
mp 2259 11051 11079
intro 11080
= 10462 10751
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
= 10640 10759
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
+ 869 9371
= 11096 10768
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
+ 1034 7731
+ 862 3279
= 11104 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
* 1034 148
+ 869 11113
= 11114 10768
imp 11115 89
all 11116
imp 11117 89
spec 11110 150 3030
* 869 150
+ 862 11120
* 869 25
+ 142 11122
= 11121 11123
spec 11116 25 3030
= 11114 1
+ 862 10792
+ 11127 9350
* 1034 142
+ 869 11129
* 1034 17
+ 11130 11131
= 11132 1
+ 583 10960
+ 11134 9350
+ 862 9832
+ 11136 11131
= 11137 1
+ 9351 10960
+ 862 11131
+ 11140 9832
= 11141 1
+ 10759 10960
+ 583 9371
+ 11144 9832
= 11145 1
+ 10939 142
+ 10820 11147
* 1034 150
+ 583 11149
= 1 11150
= 11150 1
+ 10820 10939
+ 142 11153
* 127 1034
+ 1277 11155
+ 583 11156
= 11157 1
+ 142 10939
+ 10820 11159
+ 583 11155
+ 1277 11161
+ 1277 1
= 11162 11163
spec 4506 10939 4507
refl 11160
law 11166
subst 11164 11159 11147 11165 11167
+ 583 11163
+ 1277 1673
= 11169 11170
+ 862 8
+ 5 1786
= 11172 11173
all 11174
spec 34 142 3030
spec 11175 10820 11176
spec 11171 10939 11177
subst 11158 11160 11148 11168 11178
= 11150 1673
= 11149 1
* 869 42
+ 5 127
* 1034 11183
= 11184 1
+ 2596 10960
+ 9371 9832
= 11187 1
+ 10820 10960
+ 1277 9832
= 11190 11163
* 1 1034
= 3202 11192
spec 66 869 3030
spec 11193 17 11194
refl 11189
law 11196
subst 11191 10960 10939 11195 11197
+ 1 9832
= 11187 11199
spec 11193 1 11194
refl 11186
law 11202
subst 11200 2596 10820 11201 11203
subst 11188 11189 11153 11198 11204
* 1034 8
+ 9371 3202
= 11206 11207
* 1067 8
+ 7731 3279
= 11209 11210
all 11211
spec 74 869 3030
spec 11212 1 11213
spec 11208 17 11214
subst 11185 11186 11153 11205 11215
= 11149 3202
+ 1 127
= 128 11218
spec 15 17 3030
spec 11219 1 11220
refl 11122
law 11222
subst 11217 25 42 11221 11223
subst 11181 11182 11153 11216 11224
refl 11123
law 11226
subst 11180 11122 11153 11225 11227
subst 11152 11154 11148 11179 11228
subst 11151 11123 11148 11229 11227
+ 10820 142
+ 11231 10939
+ 1277 583
+ 11233 11155
= 11234 1
+ 11233 1
= 11236 11170
* 17 1067
+ 11238 5
+ 11239 1
+ 11238 8
= 11240 11241
all 11242
spec 23 10820 3030
spec 11243 142 11244
spec 11237 10939 11245
subst 11235 11160 11148 11168 11246
+ 11231 10960
+ 11233 9832
= 11249 11236
refl 11248
law 11251
subst 11250 10960 10939 11195 11252
= 11145 11199
= 11144 1
+ 142 10820
spec 4506 10820 4507
= 11144 1673
refl 10759
law 11259
subst 11258 2596 10820 11201 11260
subst 11255 11256 11231 11257 11261
refl 11143
law 11263
subst 11254 10759 11231 11262 11264
subst 11146 11248 11232 11253 11265
subst 11146 11232 11148 11247 11266
subst 11146 11148 11123 11230 11267
= 11141 11199
refl 11139
law 11270
subst 11269 9351 10759 3030 11271
subst 11142 11143 11123 11268 11272
+ 10939 583
+ 1102 11274
= 1 11141
+ 1102 583
+ 11277 10939
* 17 1034
+ 11279 862
+ 11280 11155
= 11281 1
+ 583 10939
+ 1102 11283
+ 862 11155
+ 11279 11285
+ 11279 1
= 11286 11287
+ 1 862
= 1786 11289
spec 15 583 3030
spec 11290 10939 11291
refl 11284
law 11293
subst 11288 11283 11274 11292 11294
+ 11280 1
+ 11279 1786
= 11296 11297
* 127 1067
+ 11299 5
+ 11300 1
+ 11299 8
= 11301 11302
all 11303
spec 23 1102 3030
spec 11304 583 11305
spec 11298 10939 11306
subst 11282 11284 11275 11295 11307
+ 11277 10960
+ 11280 9832
= 11310 11296
refl 11309
law 11312
subst 11311 10960 10939 11195 11313
= 11140 1
+ 583 1102
spec 11290 1102 11291
= 11140 1786
spec 11193 5 11194
refl 9351
law 11320
subst 11318 9350 1102 11319 11321
subst 11315 11316 11277 11317 11322
subst 11269 9351 11277 11323 11271
subst 11142 11309 11278 11314 11324
subst 11142 11278 11275 11308 11325
subst 11276 11139 11275 11326 11271
+ 11274 1102
+ 11155 862
+ 11329 11279
= 11330 1
+ 10939 11277
+ 11155 11287
+ 11155 1
+ 11279 11334
= 11333 11335
* 142 1067
+ 11337 8
+ 11337 1
+ 5 11339
= 11338 11340
all 11341
spec 34 10939 3030
spec 11342 1102 11343
spec 11336 583 11344
+ 10939 11316
+ 862 11279
+ 11155 11347
= 11348 11334
refl 11346
law 11350
subst 11349 11316 11277 11317 11351
+ 11329 1
+ 11155 1786
= 11353 11354
+ 11337 5
+ 11356 1
= 11357 11338
all 11358
spec 23 10939 3030
spec 11359 583 11360
spec 11355 1102 11361
subst 11331 11346 11332 11352 11362
subst 11331 11332 11275 11345 11363
+ 11274 9350
+ 11329 11131
= 11366 11353
refl 11365
law 11368
subst 11367 9350 1102 11319 11369
+ 1 11131
= 11137 11371
= 11136 1
= 11136 1786
refl 11134
law 11375
subst 11374 10960 10939 11195 11376
subst 11373 11283 11274 11292 11377
refl 11135
law 11379
subst 11372 11134 11274 11378 11380
subst 11138 11365 11328 11370 11381
subst 11138 11328 11275 11364 11382
subst 11138 11275 11139 11327 11383
subst 11138 11139 11123 11273 11384
= 11132 11371
refl 11128
law 11387
subst 11386 11127 11134 3030 11388
subst 11133 11135 11123 11385 11389
+ 10869 862
+ 1102 11391
= 1 11132
+ 11391 1102
* 142 1034
+ 11395 869
+ 11396 11279
= 11397 1
+ 1102 862
+ 10869 11399
+ 11395 11287
+ 11395 1
+ 11279 11402
= 11401 11403
* 583 1067
+ 11405 8
+ 11405 1
+ 5 11407
= 11406 11408
all 11409
spec 34 10869 3030
spec 11410 1102 11411
spec 11404 862 11412
+ 862 1102
+ 10869 11414
+ 869 11279
+ 11395 11416
= 11417 11402
+ 1 869
= 2551 11419
spec 15 862 3030
spec 11420 1102 11421
refl 11415
law 11423
subst 11418 11414 11399 11422 11424
+ 11396 1
+ 11395 2551
= 11426 11427
+ 11405 5
+ 11429 1
= 11430 11406
all 11431
spec 23 10869 3030
spec 11432 862 11433
spec 11428 1102 11434
subst 11398 11415 11400 11425 11435
subst 11398 11400 11392 11413 11436
+ 11391 9350
+ 11396 11131
= 11439 11426
refl 11438
law 11441
subst 11440 9350 1102 11319 11442
= 11130 1
+ 862 10869
spec 11420 10869 11421
= 11130 2551
spec 11193 127 11194
refl 11127
law 11449
subst 11447 10792 10869 11448 11450
subst 11444 11445 11391 11446 11451
subst 11386 11127 11391 11452 11388
subst 11133 11438 11394 11443 11453
subst 11133 11394 11392 11437 11454
subst 11393 11128 11392 11455 11388
+ 1102 10869
+ 862 11457
+ 11279 11395
+ 869 11459
= 11460 1
+ 1102 11445
+ 869 11395
+ 11279 11463
= 11464 11287
refl 11462
law 11466
subst 11465 11445 11391 11446 11467
+ 869 11287
+ 11279 2551
= 11469 11470
+ 1034 8
+ 5 3156
= 11472 11473
all 11474
spec 34 862 3030
spec 11475 1102 11476
spec 11471 10869 11477
subst 11461 11462 11392 11468 11478
= 11114 2551
= 11113 1
* 869 11183
* 1034 4496
= 11483 1
+ 9350 10792
+ 11131 11129
= 11486 1
+ 1102 10792
+ 11279 11129
= 11489 11287
refl 11488
law 11491
subst 11490 10792 10869 11448 11492
+ 1 11129
= 11486 11494
refl 11485
law 11496
subst 11495 9350 1102 11319 11497
subst 11487 11488 11457 11493 11498
* 1034 25
+ 11131 3202
= 11500 11501
spec 11212 5 11213
spec 11502 127 11503
subst 11484 11485 11457 11499 11504
= 11113 3202
spec 5945 5 5946
refl 11120
law 11508
subst 11506 150 11183 11507 11509
subst 11481 11482 11457 11505 11510
refl 11121
law 11512
subst 11480 11120 11457 11511 11513
subst 11126 11458 11392 11479 11514
subst 11126 11392 11128 11456 11515
subst 11126 11128 11123 11390 11516
mp 11124 11125 11517
intro 11518
mp 11118 11119 11519
intro 11520
mp 11112 3030 11521
intro 11522
gen 11523
mp 10762 3030 11524
intro 11525
dne 11526
mp 11103 3030 11527
intro 11528
gen 11529
mp 10765 3030 11530
intro 11531
dne 11532
mp 11095 3030 11533
intro 11534
gen 11535
mp 2210 3030 11536
intro 11537
dne 11538
mp 11088 3030 11539
intro 11540
gen 11541
mp 2213 3030 11542
intro 11543
dne 11544
intro 11545
intro 11546
gen 11547
gen 11548
gen 11549
gen 11550
mp 2236 11081 11551
intro 11552
+ 127 161
= 1245 11554
imp 11555 89
all 11556
imp 11557 89
= 1245 161
imp 11559 89
all 11560
imp 11561 89
+ 142 5
= 1612 11563
imp 11564 89
all 11565
imp 11566 89
imp 11567 3329
imp 1616 11568
= 1837 18
imp 11570 89
all 11571
imp 11572 89
imp 11573 3694
imp 1880 11574
all 11575
spec 2191 127 3030
spec 11576 17 11577
spec 11569 163 11578
= 163 163
spec 11560 5 3030
refl 163
law 11582
mp 11580 11581 11583
intro 11584
mp 11562 11579 11585
= 330 2193
spec 11556 1 3030
= 2237 1
= 1 11554
refl 2193
law 11591
subst 11590 2193 2194 3030 11592
+ 0 2237
= 1 11594
= 11594 1
+ 0 1420
spec 3 1420 3030
= 11594 2
refl 2194
law 11600
subst 11599 330 1420 6024 11601
subst 11596 11597 1420 11598 11602
subst 11595 2194 1420 11603 11601
subst 11589 1420 2194 11604 6024
subst 11589 2194 2193 11593 11605
mp 11587 11588 11606
intro 11607
mp 11558 11586 11608
mp 2263 3030 11609
intro 11610
gen 11611
mp 2197 3030 11612
intro 11613
dne 11614
mp 334 3030 11615
intro 11616
gen 11617
mp 2200 3030 11618
intro 11619
dne 11620
intro 11621
gen 11622
gen 11623
mp 2204 11553 11624
intro 11625
+ 5 17
= 330 11627
imp 11628 89
all 11629
imp 11630 89
= 1245 17
imp 11632 89
all 11633
imp 11634 89
= 1245 18
imp 11636 89
all 11637
imp 11638 89
imp 11639 1249
imp 11635 11640
= 1612 18
imp 11642 89
all 11643
imp 11644 89
imp 11645 1616
imp 1718 11646
all 11647
spec 2186 17 3030
spec 11648 1 11649
spec 11641 5 11650
mp 338 11651 3030
spec 9626 1 9627
subst 1249 8 13 11653 3030
mp 11631 11652 11654
intro 11655
intro 11656
gen 11657
gen 11658
gen 11659
mp 2192 11626 11660
intro 11661
= 1245 2650
imp 11663 89
all 11664
= 1612 127
imp 11666 89
all 11667
imp 11668 89
+ 4425 1
= 11670 142
imp 11671 89
all 11672
imp 11673 89
spec 102 142 3030
subst 1880 0 17 10348 11675
intro 11676
= 128 0
imp 11678 89
all 11679
imp 11680 89
spec 2095 17 3030
+ 0 142
= 4512 11683
imp 11684 89
all 11685
imp 11686 89
+ 11563 1
+ 0 5
= 11688 11689
imp 11690 89
all 11691
imp 11692 89
= 143 0
imp 11694 89
all 11695
imp 11696 89
imp 11693 11697
+ 825 1
= 11699 18
imp 11700 89
all 11701
imp 11702 89
= 1673 17
imp 11704 89
all 11705
imp 11706 89
imp 11703 11707
all 11708
spec 181 17 3030
spec 11709 0 11710
spec 11698 127 11711
= 11670 11683
imp 11713 89
all 11714
imp 11715 89
= 4526 6691
imp 11717 89
all 11718
imp 11719 89
+ 6691 1
= 11721 5
imp 11722 89
all 11723
imp 11724 89
imp 11725 4530
imp 11720 11726
+ 0 127
+ 583 862
+ 11729 1
= 11730 17
imp 11731 89
all 11732
imp 11733 89
= 11730 5
imp 11735 89
all 11736
imp 11737 89
imp 123 11738
imp 11734 11739
all 11740
spec 140 4546 3030
spec 11741 2650 11742
spec 11727 11728 11743
mp 4516 11744 5951
= 143 11683
imp 11746 89
all 11747
imp 11748 89
= 11721 583
imp 11750 89
all 11751
imp 11752 89
= 1673 5
imp 11754 89
all 11755
imp 11756 89
imp 11757 11725
imp 11753 11758
+ 862 583
+ 11760 1
= 11761 17
imp 11762 89
all 11763
imp 11764 89
= 11761 5
imp 11766 89
all 11767
imp 11768 89
imp 123 11769
imp 11765 11770
all 11771
spec 140 2650 3030
spec 11772 127 11773
spec 11759 11728 11774
mp 11674 11775 3030
= 127 11728
imp 4291 11757
spec 125 127 3030
spec 11778 11728 11779
= 1 11683
spec 3 127 3030
refl 11728
law 11783
subst 11781 11728 127 11782 11784
mp 11777 11780 11785
mp 11749 11776 11786
mp 11716 11745 11787
mp 11687 11712 11788
mp 11681 11682 11789
mp 1181 11677 11790
intro 11791
= 9768 142
imp 11793 89
all 11794
imp 11795 89
= 11670 2205
imp 11797 89
all 11798
imp 11799 89
= 11721 8848
imp 11801 89
all 11802
imp 11803 89
+ 8848 1
= 11805 5
imp 11806 89
all 11807
imp 11808 89
imp 11809 11725
imp 11804 11810
spec 11772 1245 11773
spec 11811 127 11812
= 2650 1245
= 4425 1
imp 11815 11725
spec 125 2650 3030
spec 11816 1245 11817
= 1 2205
refl 1245
law 11820
subst 11819 1245 2650 3030 11821
mp 11814 11818 11822
mp 11800 11813 11823
= 9556 142
imp 11825 89
all 11826
imp 11827 89
= 9768 8841
imp 11829 89
all 11830
imp 11831 89
= 11805 7859
imp 11833 89
all 11834
imp 11835 89
+ 7859 1
= 11837 5
imp 11838 89
all 11839
imp 11840 89
imp 11841 11809
imp 11836 11842
+ 10792 1
= 11844 17
imp 11845 89
all 11846
imp 11847 89
= 11844 5
imp 11849 89
all 11850
imp 11851 89
imp 123 11852
imp 11848 11853
all 11854
spec 140 1245 3030
spec 11855 2237 11856
spec 11843 127 11857
= 1673 583
imp 11859 89
all 11860
imp 11861 89
= 1786 862
imp 11863 89
all 11864
imp 11865 89
= 11805 5985
imp 11867 89
all 11868
imp 11869 89
imp 123 11870
imp 11866 11871
= 2551 869
imp 11873 89
all 11874
imp 11875 89
+ 10960 1
= 11877 9350
imp 11878 89
all 11879
imp 11880 89
imp 123 11881
imp 11876 11882
all 11883
= 3156 127
imp 11885 89
all 11886
imp 11887 89
+ 11131 1
= 11889 163
imp 11890 89
all 11891
imp 11892 89
imp 123 11893
imp 11888 11894
all 11895
all 11896
spec 172 142 3030
spec 11897 142 11898
spec 11884 1 11899
spec 11872 5 11900
spec 107 142 3030
mp 11862 11901 11902
imp 648 644
spec 221 5 3030
spec 11904 1 11905
mp 215 11906 3030
mp 219 11903 11907
mp 11832 11858 11908
= 2237 127
= 8841 1
imp 11911 11841
spec 125 2237 3030
spec 11912 127 11913
mp 11910 11914 3030
mp 11828 11909 11915
mp 11796 11824 11916
mp 11674 11792 11917
mp 11669 3030 11918
intro 11919
= 1837 142
imp 11921 89
all 11922
imp 11923 89
spec 11922 1 3030
= 9331 4425
+ 1 5985
= 11927 5944
= 5985 142
imp 11928 11929
+ 1 10960
= 11931 13
= 10960 5
imp 11932 11933
all 11934
spec 46 1612 3030
spec 11935 127 11936
spec 11930 142 11937
= 10462 1
+ 8841 1612
+ 7859 5985
= 11941 1
* 583 25
* 862 150
= 11944 1
= 11944 1837
refl 11943
law 11947
subst 11946 25 5 3030 11948
subst 11945 2205 4425 3030 11949
= 1 11944
* 862 128
+ 7859 1837
= 11952 11953
* 869 8
+ 9350 2596
= 11955 11956
all 11957
spec 74 583 3030
spec 11958 17 11959
spec 11954 1 11960
subst 11951 11943 11940 11961 11948
subst 11942 11943 4425 11950 11962
= 10462 11927
= 1 7859
refl 8841
law 11966
subst 11965 8841 142 3030 11967
refl 9331
law 11969
subst 11964 142 8841 11968 11970
subst 11939 11940 4425 11963 11971
mp 11926 11938 11972
mp 11666 11925 11973
intro 11974
mp 11924 3030 11975
intro 11976
gen 11977
mp 122 3030 11978
intro 11979
dne 11980
mp 11669 3030 11981
intro 11982
mp 215 11920 11983
intro 11984
dne 11985
mp 11669 3030 11986
intro 11987
gen 11988
mp 11665 3030 11989
intro 11990
dne 11991
mp 11635 3030 11992
intro 11993
gen 11994
mp 333 3030 11995
intro 11996
dne 11997
intro 11998
intro 11999
gen 12000
gen 12001
gen 12002
mp 2187 11662 12003
intro 12004
mp 2162 3030 3030
intro 12006
intro 12007
mp 2164 3030 12008
intro 12009
dne 12010
mp 258 3030 3030
intro 12012
intro 12013
mp 2161 12011 12014
intro 12015
dne 12016
mp 258 3030 12017
mp 2164 3030 6131
intro 12019
dne 12020
mp 510 3030 12021
imp 847 510
imp 726 12023
all 12024
imp 12025 89
imp 8524 12026
imp 12027 89
imp 12028 89
imp 8641 12029
mp 12028 3030 3030
intro 12031
intro 12032
mp 12030 3030 12033
intro 12034
dne 12035
mp 12025 3030 3030
intro 12037
intro 12038
mp 12027 12036 12039
intro 12040
dne 12041
spec 12024 1 12042
mp 847 12043 3030
mp 510 12044 3030
intro 12045
intro 12046
gen 12047
mp 2168 12022 12048
intro 12049
mp 2171 12018 12050
intro 12051
intro 12052
gen 12053
gen 12054
gen 12055
mp 2178 12005 12056
intro 12057
imp 2133 89
all 12059
imp 12060 89
imp 9553 89
all 12062
imp 12063 89
spec 12062 1 3030
imp 2304 9553
imp 2345 9579
all 12067
imp 9673 9605
all 12069
all 12070
spec 2137 127 3030
spec 12071 17 12072
spec 12068 5 12073
spec 12066 1 12074
mp 2111 12075 3030
mp 2133 12065 12076
intro 12077
mp 12064 3030 12078
intro 12079
gen 12080
mp 2113 3030 12081
intro 12082
dne 12083
mp 12061 3030 12084
intro 12085
gen 12086
mp 2116 10251 12087
intro 12088
dne 12089
mp 2154 3030 12090
intro 12091
= 5 5
imp 206 12093
+ 59 17
= 12095 17
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
imp 201 12100
imp 12101 89
imp 302 12102
imp 12103 89
imp 12094 12104
imp 12105 89
spec 2152 5 3030
intro 6155
mp 12094 3030 12108
mp 12103 12109 10315
intro 12110
mp 12106 12107 12111
intro 12112
mp 2154 3030 12113
intro 12114
mp 207 12092 12115
intro 12116
dne 12117
gen 12118
gen 12119
mp 2156 12058 12120
intro 12121
mp 2121 3030 10352
mp 773 3030 10343
spec 2124 5 3030
mp 2110 3030 9688
intro 12126
dne 12127
mp 2108 12125 12128
intro 12129
mp 2126 12124 12130
intro 12131
intro 12132
mp 2130 12123 12133
intro 12134
intro 12135
gen 12136
gen 12137
gen 12138
gen 12139
mp 2138 12122 12140
intro 12141
spec 697 1 3030
mp 302 12143 3030
imp 9464 89
all 12145
imp 12146 89
imp 9477 89
all 12148
imp 12149 89
subst 515 5 208 3030 6155
+ 10045 5
= 12152 142
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
imp 3811 12157
imp 12158 89
imp 12159 89
all 12160
spec 675 1 3030
spec 674 17 12162
+ 3597 1
= 12164 583
imp 12165 89
imp 9109 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
= 7 908
imp 12175 89
all 12176
imp 12177 89
+ 913 1
= 12179 862
imp 12180 89
imp 12178 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
spec 12187 1 3030
imp 931 12154
imp 12191 89
spec 12169 5 3030
mp 931 3030 3030
mp 12153 12194 3030
intro 12195
mp 12192 12193 12196
intro 12197
mp 12171 12190 12198
intro 12199
mp 12189 3030 12200
intro 12201
gen 12202
mp 12155 3030 12203
intro 12204
dne 12205
intro 12206
mp 12156 3030 3030
intro 12208
intro 12209
mp 12158 3030 12210
intro 12211
dne 12212
mp 12156 12207 12213
intro 12214
mp 3811 3030 3030
intro 12216
intro 12217
mp 12158 3030 12218
intro 12219
dne 12220
mp 3811 12215 12221
intro 12222
mp 12159 12223 3030
mp 12174 3030 12224
intro 12225
gen 12226
mp 12161 12163 12227
intro 12228
dne 12229
subst 12150 208 5 12151 12230
mp 12147 3030 12231
intro 12232
gen 12233
mp 211 12144 12234
intro 12235
dne 12236
intro 12237
gen 12238
gen 12239
mp 2120 12142 12240
intro 12241
mp 102 3030 8954
spec 92 1 3030
mp 92 3030 12244
intro 3030
intro 12246
gen 12247
mp 2099 12245 12248
intro 12249
mp 2102 12243 12250
intro 12251
gen 12252
mp 2106 12242 12253
intro 12254
spec 229 1 3030
spec 228 0 12256
mp 2094 12257 3030
mp 112 12258 3847
intro 12259
gen 12260
mp 2096 12255 12261
intro 12262
imp 2628 2590
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 12268 2604
imp 12269 89
imp 12270 89
imp 2753 12271
imp 12272 89
imp 12273 89
imp 2613 12274
imp 12275 89
imp 2549 1792
imp 4565 2755
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 12282 2763
imp 12283 89
imp 12284 89
imp 12277 12285
imp 12286 89
imp 12287 89
imp 4550 12288
imp 12289 89
= 17 142
imp 12290 12291
imp 12276 12292
imp 5532 8213
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
= 3202 127
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
imp 3040 12303
imp 3201 12304
imp 12305 89
imp 12298 12306
imp 12307 89
imp 12308 89
imp 6259 12309
imp 12310 89
imp 12311 89
imp 5516 12312
imp 12313 89
imp 3192 3034
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
imp 12319 3402
imp 12320 89
imp 12321 89
imp 3894 12322
imp 12323 89
imp 12324 89
imp 3161 12325
imp 12326 89
imp 12327 1893
imp 12314 12328
all 12329
imp 3269 3451
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
imp 12335 3460
imp 12336 89
imp 12337 89
imp 3916 12338
imp 12339 89
imp 12340 89
imp 3238 12341
imp 12342 89
imp 12343 9773
imp 6849 12344
all 12345
all 12346
imp 3495 1275
= 1420 1067
imp 12349 89
imp 4866 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
= 4880 127
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
imp 3504 12360
imp 4878 12361
imp 12362 89
imp 12355 12363
imp 12364 89
imp 12365 89
imp 12348 12366
imp 12367 89
imp 12368 89
imp 4833 12369
imp 12370 89
imp 4964 3498
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 12376 6393
imp 12377 89
imp 12378 89
imp 3977 12379
imp 12380 89
imp 12381 89
imp 4950 12382
imp 12383 89
imp 12384 1893
imp 12371 12385
all 12386
all 12387
all 12388
imp 5044 1826
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
= 5058 127
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
imp 1836 12399
imp 5056 12400
imp 12401 89
imp 12394 12402
imp 12403 89
imp 12404 89
imp 1793 12405
imp 12406 89
imp 12407 89
imp 5010 12408
imp 12409 89
imp 5158 1893
imp 12410 12411
all 12412
all 12413
all 12414
all 12415
spec 1900 583 3030
spec 12416 142 12417
spec 12389 5 12418
spec 12347 1 12419
spec 12330 127 12420
spec 12293 17 12421
mp 1892 12422 3030
mp 1853 12423 3030
mp 9516 3030 12424
intro 12425
gen 12426
mp 2083 3030 12427
intro 12428
dne 12429
intro 12430
gen 12431
intro 12432
gen 12433
gen 12434
gen 12435
gen 12436
mp 2091 12263 12437
intro 12438
imp 1915 89
imp 2077 12440
spec 2075 1 3030
spec 2074 5 12442
mp 267 12443 3030
mp 293 12444 3030
mp 2077 3030 3030
intro 12446
intro 12447
mp 12441 12445 12448
intro 12449
dne 12450
mp 258 12451 3030
intro 12452
intro 12453
intro 12454
gen 12455
gen 12456
mp 2081 12439 12457
intro 12458
imp 2028 1117
all 12460
all 12461
imp 12462 2047
imp 12463 89
imp 12464 89
imp 563 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12473 258
all 12474
imp 12475 2067
imp 2067 12475
imp 12477 89
imp 12476 12478
imp 2028 1292
all 12480
all 12481
imp 12482 2047
imp 12483 89
imp 12484 89
imp 563 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 258
all 12494
imp 2012 302
all 12496
imp 12495 12497
imp 12497 12495
imp 12499 89
imp 12498 12500
imp 12501 89
imp 207 12502
imp 1999 12503
imp 1232 258
all 12505
imp 1869 1234
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 1244 1881
imp 1835 12512
imp 12513 89
imp 12511 12514
imp 12515 89
imp 12516 89
imp 1182 12517
imp 12518 89
imp 12519 89
imp 1854 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 2957 12525
imp 12526 3016
imp 12527 89
imp 12528 136
all 12529
imp 12506 12530
imp 12530 12506
imp 12532 89
imp 12531 12533
imp 12534 89
imp 207 12535
imp 2006 12536
all 12537
spec 2023 5 3030
spec 12538 51 12539
spec 12504 1 12540
mp 521 12541 3030
mp 207 12542 3030
mp 12476 3030 3030
intro 12544
intro 12545
mp 12479 12543 12546
intro 12547
dne 12548
= 10052 2033
imp 12550 89
all 12551
imp 12552 89
+ 2038 583
= 17 12554
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
imp 12553 12559
imp 12560 89
imp 12561 89
imp 12462 12562
imp 12563 89
imp 12564 89
imp 563 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
= 435 2033
imp 12574 89
all 12575
imp 12576 89
+ 2038 142
= 17 12578
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
imp 12577 12583
imp 12584 89
imp 12585 89
imp 12482 12586
imp 12587 89
imp 12588 89
imp 563 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 12493 119
imp 12597 12598
imp 2028 1202
all 12600
all 12601
imp 12602 12586
imp 12603 89
imp 12604 89
imp 563 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
imp 12602 2047
imp 12614 89
imp 12615 89
imp 563 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 12624 119
imp 12613 12625
all 12626
imp 1598 1444
imp 12628 89
imp 12629 89
imp 563 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 1609 119
imp 12638 12639
all 12640
all 12641
spec 1460 17 3030
spec 12642 51 12643
spec 12627 1 12644
spec 12599 17 12645
mp 12473 12646 3030
spec 2058 17 3030
mp 12573 12647 12648
subst 261 1 17 12649 3133
subst 510 17 1 12650 3030
intro 12651
gen 12652
mp 12475 12549 12653
intro 12654
mp 2068 3030 12655
imp 2028 1365
all 12657
all 12658
imp 12659 12586
imp 12660 89
imp 12661 89
imp 563 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
mp 12477 3030 3030
intro 12671
intro 12672
mp 12479 12543 12673
intro 12674
dne 12675
mp 2067 12676 3030
spec 12474 5 12677
spec 2058 5 3030
mp 12670 12678 12679
intro 12680
mp 2069 12656 12681
intro 12682
intro 12683
intro 12684
gen 12685
gen 12686
mp 2076 12459 12687
intro 12688
imp 12659 2047
imp 12690 89
imp 12691 89
imp 563 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
spec 56 1 3030
s 6050
+ 12702 1
= 12703 2033
imp 12704 89
all 12705
imp 12706 89
+ 2038 6050
= 17 12708
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
imp 12707 12713
imp 12714 89
imp 12715 89
imp 12659 12716
imp 12717 89
imp 12718 89
imp 563 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 1392 12727
spec 1174 1 3030
spec 1173 0 12729
spec 12728 51 12730
spec 618 1 3030
mp 618 12731 12732
subst 12700 55 1 12701 12733
gen 12734
mp 2059 12689 12735
intro 12736
imp 3013 980
spec 12738 1 3030
mp 2007 3030 3030
intro 12740
intro 12741
mp 2011 3030 12742
intro 12743
dne 12744
mp 2006 12745 3030
mp 1939 12739 12746
intro 12747
gen 12748
intro 12749
imp 2868 258
all 12751
imp 12525 980
all 12753
imp 12752 12754
imp 12754 12752
imp 12756 89
imp 12755 12757
imp 12758 89
imp 207 12759
imp 1243 12760
imp 1609 258
all 12762
imp 2789 1234
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 1244 2638
imp 2537 12769
imp 12770 89
imp 12768 12771
imp 12772 89
imp 12773 89
imp 1182 12774
imp 12775 89
imp 12776 89
imp 2775 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 136
all 12783
imp 12763 12784
imp 12784 12763
imp 12786 89
imp 12785 12787
imp 12788 89
imp 207 12789
imp 1578 12790
all 12791
spec 1950 17 3030
spec 12792 5 12793
spec 12761 1 12794
mp 1317 12795 4246
mp 207 12796 3030
mp 1942 3030 3030
intro 12798
intro 12799
mp 1945 12797 12800
intro 12801
dne 12802
mp 1919 12803 3030
mp 1941 12750 12804
intro 12805
mp 2015 3030 12806
mp 1943 3030 3030
intro 12808
intro 12809
mp 1945 12797 12810
intro 12811
dne 12812
imp 3018 89
all 12814
imp 1306 1871
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
imp 1836 1319
imp 1317 12821
imp 12822 89
imp 12820 12823
imp 12824 89
imp 12825 89
imp 1855 12826
imp 12827 89
imp 12828 89
imp 1274 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
imp 521 12834
imp 12835 1337
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
spec 1343 5 3030
spec 12840 127 12841
imp 2972 1308
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 3002
imp 12848 89
imp 12849 89
imp 1679 12850
imp 12851 89
imp 12852 89
imp 2958 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 2649 89
all 12859
imp 12860 89
imp 2805 119
imp 12861 12862
imp 6559 89
imp 6294 119
imp 12864 12865
all 12866
imp 3449 1308
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
imp 1318 3284
imp 3278 12873
imp 12874 89
imp 12872 12875
imp 12876 89
imp 12877 89
imp 1679 12878
imp 12879 89
imp 12880 89
imp 3433 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
imp 3269 1308
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 12875
imp 12892 89
imp 12893 89
imp 1276 12894
imp 12895 89
imp 12896 89
imp 3238 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 12902 119
imp 12886 12903
all 12904
all 12905
spec 1991 142 3030
spec 12906 17 12907
spec 12867 1 12908
spec 12863 5 12909
mp 3013 12910 3544
mp 12858 12911 3030
imp 2845 11757
spec 12913 1 3030
mp 3018 12914 3030
subst 11757 1 5 12912 12915
mp 1658 3030 12916
intro 12917
gen 12918
mp 12815 12842 12919
intro 12920
dne 12921
intro 12922
gen 12923
mp 1941 12813 12924
intro 12925
mp 2016 12807 12926
intro 12927
intro 12928
intro 12929
gen 12930
gen 12931
gen 12932
mp 2024 12737 12933
intro 12934
= 127 17
= 1707 583
imp 12937 89
imp 1824 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 1836 3695
imp 1835 12944
imp 12945 89
imp 12943 12946
imp 12947 89
imp 12948 89
imp 1793 12949
imp 12950 89
imp 12951 89
imp 1791 12952
imp 12953 89
= 1420 862
imp 12955 89
imp 4565 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
= 2596 127
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
imp 2550 12966
imp 2537 12967
imp 12968 89
imp 12961 12969
imp 12970 89
imp 12971 89
imp 12277 12972
imp 12973 89
imp 12974 89
imp 4550 12975
imp 12976 89
= 142 127
imp 3351 12978
imp 12977 12979
imp 3160 2549
imp 3031 2549
imp 5434 3178
all 12983
all 12984
imp 12985 5454
imp 12986 89
imp 12987 89
imp 563 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
= 6006 869
imp 12997 89
imp 12996 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
= 3202 142
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
imp 3040 13008
imp 3201 13009
imp 13010 89
imp 13003 13011
imp 13012 89
imp 13013 89
imp 12982 13014
imp 13015 89
imp 13016 89
imp 12981 13017
imp 13018 89
imp 12327 9796
imp 13019 13020
all 13021
imp 3237 3031
imp 3434 3031
imp 7031 3255
all 13025
all 13026
imp 13027 7051
imp 13028 89
imp 13029 89
imp 563 13030
imp 13031 89
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
all 13036
imp 13037 89
imp 13038 6828
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 13043 6841
imp 13044 89
imp 13045 89
imp 13024 13046
imp 13047 89
imp 13048 89
imp 13023 13049
imp 13050 89
imp 12343 9821
imp 13051 13052
all 13053
all 13054
spec 12389 127 12418
spec 13055 5 13056
spec 13022 17 13057
spec 12980 1 13058
mp 12954 13059 3030
mp 2985 13060 3030
mp 12936 3030 13061
intro 13062
gen 13063
mp 2987 3030 13064
intro 13065
dne 13066
mp 37 3030 13067
intro 13068
gen 13069
mp 1969 3030 13070
intro 13071
dne 13072
intro 13073
intro 13074
gen 13075
gen 13076
gen 13077
gen 13078
mp 1992 12935 13079
intro 13080
imp 2972 1307
all 13082
imp 3683 726
all 13084
imp 13085 10013
imp 10013 13085
imp 13087 89
imp 13086 13088
imp 13089 89
imp 1881 13090
imp 13083 13091
imp 1318 13092
imp 1835 13093
imp 2789 1870
all 13095
imp 5465 2439
all 13097
= 1786 17
imp 13099 89
all 13100
imp 13101 89
imp 13098 13102
imp 13102 13098
imp 13104 89
imp 13103 13105
imp 13106 89
imp 2638 13107
imp 13096 13108
imp 1836 13109
imp 2537 13110
all 13111
imp 3192 1233
all 13113
imp 7031 3178
all 13115
all 13116
imp 13117 7051
imp 13118 89
imp 13119 89
imp 563 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 13128 847
all 13129
imp 13130 4450
imp 4450 13130
imp 13132 89
imp 13131 13133
imp 13134 89
imp 3207 13135
imp 13114 13136
imp 1244 13137
imp 3201 13138
all 13139
all 13140
imp 3269 1233
all 13142
imp 4736 847
all 13144
imp 13145 1658
imp 1658 13145
imp 13147 89
imp 13146 13148
imp 13149 89
imp 3284 13150
imp 13143 13151
imp 1244 13152
imp 3278 13153
all 13154
all 13155
all 13156
spec 1671 142 3030
spec 13157 127 13158
spec 13141 17 13159
spec 13112 5 13160
spec 13094 1 13161
mp 1578 13162 3030
mp 1244 13163 3030
imp 12855 13083
imp 2802 13096
all 13166
imp 3218 13114
all 13168
all 13169
spec 1742 142 3030
spec 13170 17 13171
spec 13167 5 13172
spec 13165 1 13173
mp 1936 13174 3030
mp 1611 13164 13175
imp 12855 3001
imp 2802 2640
all 13178
imp 3218 3209
all 13180
all 13181
spec 1747 142 3030
spec 13182 17 13183
spec 13179 5 13184
spec 13177 1 13185
mp 1936 13186 3030
mp 1578 13187 3030
mp 1244 13188 3030
mp 1617 13176 13189
mp 1659 3030 3030
intro 13191
intro 13192
mp 1662 13190 13193
intro 13194
dne 13195
mp 1654 13196 3030
mp 1658 3030 13197
intro 13198
gen 13199
mp 1938 3030 13200
intro 13201
dne 13202
intro 13203
gen 13204
intro 13205
mp 1942 3030 13206
imp 1939 89
all 13208
imp 12525 89
all 13210
imp 13211 89
spec 1268 17 3030
spec 13212 1 13213
imp 2868 510
all 13215
mp 1660 3030 3030
intro 13217
intro 13218
mp 1662 13190 13219
intro 13220
dne 13221
imp 2805 11757
spec 13223 5 3030
spec 12856 1 3030
mp 1936 13225 3030
intro 13226
mp 12858 13224 13227
mp 1658 13222 13228
mp 1654 3030 13229
intro 13230
gen 13231
mp 1938 3030 13232
intro 13233
dne 13234
mp 13216 3030 13235
intro 13236
gen 13237
mp 13209 13214 13238
intro 13239
dne 13240
intro 13241
mp 1943 13207 13242
intro 13243
intro 13244
intro 13245
gen 13246
gen 13247
gen 13248
mp 1951 13081 13249
intro 13250
spec 12840 1 12841
spec 3864 1 3030
mp 1339 13253 3030
mp 302 10309 13254
imp 2914 206
imp 8524 89
imp 847 89
imp 3888 206
all 13259
imp 13258 13260
spec 1911 17 3030
spec 13261 5 13262
mp 13257 13263 3030
spec 13256 1 13264
mp 1339 13265 3030
subst 261 1 0 13266 3133
mp 4254 13255 13267
mp 89 3030 13268
intro 13269
gen 13270
mp 1341 13252 13271
intro 13272
dne 13273
intro 13274
dne 13275
intro 13276
gen 13277
gen 13278
mp 1917 13251 13279
intro 13280
mp 1336 3030 3030
intro 13282
intro 13283
mp 1338 3030 13284
intro 13285
dne 13286
mp 1335 13287 3030
mp 206 3030 13288
intro 13289
imp 2911 206
imp 1939 206
all 13292
imp 1319 13293
spec 1906 5 3030
spec 13294 17 13295
mp 13257 13296 3030
spec 13291 1 13297
mp 1334 3030 3030
intro 13299
intro 13300
mp 1338 3030 13301
intro 13302
dne 13303
mp 521 13304 3030
mp 1333 13298 13305
mp 206 3030 13306
intro 13307
mp 1335 13290 13308
intro 13309
dne 13310
intro 13311
gen 13312
intro 13313
gen 13314
gen 13315
mp 1912 13281 13316
intro 13317
imp 1179 1756
imp 1181 1756
imp 567 1202
all 13321
all 13322
imp 13323 1381
imp 13324 89
imp 13325 89
imp 563 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
= 1420 127
imp 13335 89
imp 13334 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 2263 89
imp 1244 13342
imp 1243 13343
imp 13344 89
imp 13341 13345
imp 13346 89
imp 13347 89
imp 13320 13348
imp 13349 89
imp 13350 89
imp 13319 13351
imp 13352 89
imp 1677 1756
imp 1275 1756
imp 567 1595
all 13356
all 13357
imp 13358 1381
imp 13359 89
imp 13360 89
imp 563 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 13369 1308
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 1959
imp 13375 89
imp 13376 89
imp 13355 13377
imp 13378 89
imp 13379 89
imp 13354 13380
imp 13381 89
imp 13382 1181
imp 1730 13383
imp 2789 2755
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 13389 2763
imp 13390 89
imp 13391 89
imp 3866 13392
imp 13393 89
imp 13394 89
imp 2775 13395
imp 13396 89
imp 13397 9773
imp 12977 13398
all 13399
all 13400
all 12330
all 13402
imp 4736 1826
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 1836 6838
imp 3278 13409
imp 13410 89
imp 13408 13411
imp 13412 89
imp 13413 89
imp 1793 13414
imp 13415 89
imp 13416 89
imp 4720 13417
imp 13418 89
imp 3269 1871
imp 13420 89
imp 13421 89
all 13422
imp 13423 89
imp 1836 3284
imp 3278 13425
imp 13426 89
imp 13424 13427
imp 13428 89
imp 13429 89
imp 1855 13430
imp 13431 89
imp 13432 89
imp 3238 13433
imp 13434 89
imp 13435 1893
imp 13419 13436
all 13437
all 13438
all 13439
all 13440
spec 1900 127 3030
spec 13441 17 13442
spec 13403 5 13443
spec 13401 1 13444
spec 1896 0 13445
spec 13384 17 13446
mp 1261 13447 3030
mp 13319 3030 10307
mp 13320 3030 10307
imp 3579 607
imp 13451 89
imp 13452 89
imp 563 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
= 4217 17
imp 13462 89
imp 13461 13463
imp 13464 89
spec 13339 51 3030
spec 618 127 3030
mp 13461 3030 13467
spec 56 17 3030
mp 13462 13468 13469
intro 13470
mp 13465 13466 13471
intro 13472
mp 13341 3030 13473
mp 13344 13474 12247
intro 13475
mp 13347 13450 13476
intro 13477
mp 13350 13449 13478
intro 13479
mp 13353 13448 13480
mp 292 3030 13481
intro 13482
gen 13483
mp 1263 3030 13484
intro 13485
dne 13486
intro 13487
gen 13488
intro 13489
gen 13490
gen 13491
mp 1907 13318 13492
intro 13493
imp 1790 89
= 8 583
imp 13496 89
all 13497
imp 13498 89
imp 13499 4291
imp 11757 13500
spec 229 127 3030
spec 13501 5 13502
imp 1824 2439
all 13504
imp 13505 1658
imp 1658 13505
imp 13507 89
imp 13506 13508
imp 1869 1870
all 13510
imp 2628 2754
all 13512
imp 4565 2822
all 13514
imp 13515 10013
imp 10013 13515
imp 13517 89
imp 13516 13518
imp 13519 89
imp 2638 13520
imp 13513 13521
imp 2550 13522
imp 2537 13523
imp 3192 3033
all 13525
imp 12996 2541
all 13527
imp 13528 13102
imp 13102 13528
imp 13530 89
imp 13529 13531
imp 13532 89
imp 3207 13533
imp 13526 13534
imp 3040 13535
imp 3201 13536
all 13537
imp 13038 847
all 13539
imp 13540 4450
imp 4450 13540
imp 13542 89
imp 13541 13543
imp 13544 89
imp 3284 13545
imp 13143 13546
imp 1244 13547
imp 3278 13548
all 13549
all 13550
imp 4964 1233
all 13552
imp 4866 847
all 13554
imp 13555 1658
imp 1658 13555
imp 13557 89
imp 13556 13558
imp 13559 89
imp 4885 13560
imp 13553 13561
imp 1244 13562
imp 4878 13563
all 13564
all 13565
all 13566
spec 1671 583 3030
spec 13567 127 13568
spec 13551 142 13569
spec 13538 5 13570
spec 13524 1 13571
= 2551 5
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
imp 13577 9790
spec 359 583 3030
spec 13578 51 13579
mp 13495 13580 3030
mp 1835 13572 13581
mp 1836 13582 3030
imp 2771 13513
imp 12327 13526
all 13585
imp 3295 13143
all 13587
all 13588
spec 1742 583 3030
spec 13589 142 13590
spec 13586 5 13591
spec 13584 1 13592
mp 1892 13593 3030
mp 13511 13583 13594
imp 2771 2762
imp 12327 3401
all 13597
imp 3295 3286
all 13599
all 13600
spec 1747 583 3030
spec 13601 142 13602
spec 13598 5 13603
spec 13596 1 13604
mp 1892 13605 3030
mp 1835 13606 13581
mp 1836 13607 3030
mp 1881 13595 13608
mp 13506 3030 3030
intro 13610
intro 13611
mp 13509 13609 13612
intro 13613
dne 13614
imp 12290 13515
imp 3192 2541
all 13617
imp 12327 13618
all 13619
imp 3269 847
all 13621
imp 3295 13622
all 13623
all 13624
spec 1754 583 3030
spec 13625 142 13626
spec 13620 127 13627
spec 13616 17 13628
mp 1853 13629 3030
mp 13505 13615 13630
mp 1658 13503 13631
imp 1869 2439
all 13633
imp 13634 9011
imp 9011 13634
imp 13636 89
imp 13635 13637
imp 1824 1825
all 13639
imp 4565 2754
all 13641
imp 2628 2822
all 13643
imp 13644 10009
imp 10009 13644
imp 13646 89
imp 13645 13647
imp 13648 89
imp 2638 13649
imp 13642 13650
imp 2550 13651
imp 2537 13652
imp 5532 2541
all 13654
imp 13655 1658
imp 1658 13655
imp 13657 89
imp 13656 13658
imp 13659 89
imp 3207 13660
imp 13526 13661
imp 3040 13662
imp 3201 13663
all 13664
imp 5603 847
all 13666
imp 13667 11707
imp 11707 13667
imp 13669 89
imp 13668 13670
imp 13671 89
imp 3284 13672
imp 13143 13673
imp 1244 13674
imp 3278 13675
all 13676
all 13677
spec 13567 5 13568
spec 13678 142 13679
spec 13665 127 13680
spec 13653 17 13681
mp 1835 13682 13581
mp 1836 13683 3030
imp 12290 13642
spec 13586 127 13591
spec 13685 17 13686
mp 1853 13687 3030
mp 13640 13684 13688
imp 12290 2762
spec 13598 127 13603
spec 13690 17 13691
mp 1853 13692 3030
mp 1835 13693 13581
mp 1836 13694 3030
mp 1842 13689 13695
mp 13635 3030 3030
intro 13697
intro 13698
mp 13638 13696 13699
intro 13700
dne 13701
imp 2771 13644
spec 13620 5 13627
spec 13703 1 13704
mp 1892 13705 3030
mp 13634 13702 13706
mp 9011 13632 13707
mp 1893 3030 13708
intro 13709
imp 1869 1759
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
imp 1765 1881
imp 1835 13716
imp 13717 89
imp 13715 13718
imp 13719 89
imp 13720 89
imp 1757 13721
imp 13722 89
imp 13723 89
imp 1854 13724
imp 13725 89
imp 1756 1181
imp 2628 1759
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 1765 2638
imp 2537 13733
imp 13734 89
imp 13732 13735
imp 13736 89
imp 13737 89
imp 13727 13738
imp 13739 89
imp 13740 89
imp 2613 13741
imp 13742 89
imp 13743 1181
imp 3192 1759
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 1765 3207
imp 3201 13750
imp 13751 89
imp 13749 13752
imp 13753 89
imp 13754 89
imp 1757 13755
imp 13756 89
imp 13757 89
imp 3161 13758
imp 13759 89
imp 13760 292
all 13761
spec 1779 583 3030
spec 13762 5 13763
spec 13744 1 13764
imp 206 1181
= 1707 5
imp 13767 89
imp 2628 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
imp 207 2601
imp 2537 13774
imp 13775 89
imp 13773 13776
imp 13777 89
imp 13778 89
imp 13766 13779
imp 13780 89
imp 13781 89
imp 2613 13782
imp 13783 89
subst 13784 142 0 3030 3030
mp 13726 13765 13785
subst 515 5 0 13786 6155
imp 1756 1275
imp 8947 89
imp 1824 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 1765 1842
imp 1835 13795
imp 13796 89
imp 13794 13797
imp 13798 89
imp 13799 89
imp 13788 13800
imp 13801 89
imp 13802 89
imp 1791 13803
imp 13804 89
imp 1756 1792
imp 4565 1759
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 13811 13735
imp 13812 89
imp 13813 89
imp 13806 13814
imp 13815 89
imp 13816 89
imp 4550 13817
imp 13818 89
imp 13819 1792
spec 13762 127 13763
spec 13820 17 13821
imp 206 1792
= 6006 5
imp 13824 89
imp 4565 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
= 2596 142
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
imp 207 13835
imp 2537 13836
imp 13837 89
imp 13830 13838
imp 13839 89
imp 13840 89
imp 13823 13841
imp 13842 89
imp 13843 89
imp 4550 13844
imp 13845 89
subst 13846 142 0 3030 3030
mp 13805 13822 13847
subst 4291 0 5 13787 13848
mp 1893 3030 13849
intro 13850
mp 1836 13710 13851
intro 13852
dne 13853
mp 1893 3030 13854
intro 13855
imp 2771 2613
imp 12327 3161
all 13858
imp 3295 3238
all 13860
all 13861
spec 1784 583 3030
spec 13862 142 13863
spec 13859 5 13864
spec 13857 1 13865
mp 1892 13866 3030
mp 1790 13867 3030
subst 515 5 0 13868 6155
imp 12290 4550
spec 13859 127 13864
spec 13870 17 13871
mp 1853 13872 3030
mp 1790 13873 3030
subst 4291 0 5 13869 13874
mp 1893 3030 13875
intro 13876
mp 13495 13856 13877
intro 13878
dne 13879
intro 13880
intro 13881
gen 13882
gen 13883
gen 13884
gen 13885
gen 13886
gen 13887
mp 1901 13494 13888
intro 13889
mp 1179 3030 3030
intro 13891
mp 1252 3030 3030
intro 13893
intro 13894
mp 1254 3030 13895
intro 13896
dne 13897
mp 1252 13892 13898
intro 13899
mp 1239 3030 3030
intro 13901
intro 13902
mp 1254 3030 13903
intro 13904
dne 13905
mp 1239 13900 13906
intro 13907
mp 1255 3030 3030
intro 13909
intro 13910
mp 1257 3030 13911
intro 13912
dne 13913
mp 1255 13908 13914
intro 13915
mp 1182 3030 3030
intro 13917
intro 13918
mp 1257 3030 13919
intro 13920
dne 13921
mp 1182 13916 13922
intro 13923
mp 1258 3030 3030
intro 13925
intro 13926
mp 1260 3030 13927
intro 13928
dne 13929
mp 1258 13924 13930
intro 13931
mp 1180 3030 3030
intro 13933
intro 13934
mp 1260 3030 13935
intro 13936
dne 13937
mp 1180 13932 13938
intro 13939
mp 1261 13940 3030
intro 13941
intro 13942
gen 13943
gen 13944
gen 13945
gen 13946
mp 1785 13890 13947
intro 13948
mp 1756 3030 4278
intro 13950
mp 1767 3030 3030
intro 13952
intro 13953
mp 1769 3030 13954
intro 13955
dne 13956
mp 1767 13951 13957
intro 13958
mp 1764 3030 3030
intro 13960
intro 13961
mp 1769 3030 13962
intro 13963
dne 13964
mp 1764 13959 13965
intro 13966
mp 1770 3030 3030
intro 13968
intro 13969
mp 1772 3030 13970
intro 13971
dne 13972
mp 1770 13967 13973
intro 13974
mp 1757 3030 3030
intro 13976
intro 13977
mp 1772 3030 13978
intro 13979
dne 13980
mp 1757 13975 13981
intro 13982
mp 1773 3030 3030
intro 13984
intro 13985
mp 1775 3030 13986
intro 13987
dne 13988
mp 1773 13983 13989
intro 13990
mp 1274 3030 3030
intro 13992
intro 13993
mp 1775 3030 13994
intro 13995
dne 13996
mp 1274 13991 13997
intro 13998
mp 1776 13999 3030
intro 14000
gen 14001
gen 14002
gen 14003
mp 1780 13949 14004
intro 14005
spec 845 5 3030
imp 1706 1708
imp 1853 14008
imp 4565 2590
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
imp 14014 2604
imp 14015 89
imp 14016 89
imp 12277 14017
imp 14018 89
imp 14019 89
imp 4550 14020
imp 14021 89
imp 1824 1870
imp 14022 14023
all 14024
imp 3746 3685
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 14030 6818
imp 14031 89
imp 14032 89
imp 3032 14033
imp 14034 89
imp 14035 89
imp 3732 14036
imp 14037 89
imp 2789 2754
imp 14038 14039
all 14040
all 14041
imp 3449 1709
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
= 3279 17
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
imp 1318 14052
imp 3278 14053
imp 14054 89
imp 14047 14055
imp 14056 89
imp 14057 89
imp 1679 14058
imp 14059 89
imp 14060 89
imp 3433 14061
imp 14062 89
imp 14063 13113
all 14064
all 14065
all 14066
spec 1736 142 3030
spec 14067 127 14068
spec 14042 17 14069
spec 14025 5 14070
spec 14009 1 14071
mp 1730 14072 3030
mp 1232 14073 3030
mp 1233 14007 14074
intro 14075
intro 14076
gen 14077
intro 14078
gen 14079
gen 14080
gen 14081
gen 14082
mp 1755 14006 14083
intro 14084
mp 1243 3030 3030
mp 1244 14086 3030
intro 14087
mp 1252 14088 13898
intro 14089
mp 1239 14090 13906
intro 14091
mp 1255 14092 13914
intro 14093
mp 1182 14094 13922
intro 14095
mp 1258 14096 13930
intro 14097
mp 1180 14098 13938
intro 14099
mp 1261 14100 3030
intro 14101
intro 14102
intro 14103
gen 14104
gen 14105
gen 14106
gen 14107
mp 1748 14085 14108
intro 14109
intro 14074
gen 14111
intro 14112
gen 14113
gen 14114
gen 14115
gen 14116
mp 1743 14110 14117
intro 14118
= 8038 142
imp 1682 1545
imp 14121 89
imp 14122 89
imp 563 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
= 435 1627
imp 14132 89
all 14133
imp 14134 89
+ 1632 142
= 17 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 14135 14141
imp 14142 89
imp 14143 89
imp 1813 14144
imp 14145 89
imp 14146 89
imp 563 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
imp 1824 119
imp 14155 14156
imp 4554 7905
imp 14158 89
imp 14159 89
imp 563 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
all 14166
imp 14167 89
imp 4565 119
imp 14168 14169
all 14170
imp 3181 1444
imp 14172 89
imp 14173 89
imp 563 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
imp 3192 119
imp 14182 14183
all 14184
all 14185
spec 1460 583 3030
spec 14186 127 14187
spec 14171 1 14188
spec 14157 5 14189
mp 1706 14190 3030
mp 14131 14191 3030
subst 1825 1 5 14192 3030
intro 14193
mp 1708 3030 3030
intro 14195
intro 14196
mp 1710 3030 14197
intro 14198
dne 14199
mp 1708 14194 14200
intro 14201
mp 1706 3030 3030
intro 14203
intro 14204
mp 1710 3030 14205
intro 14206
dne 14207
mp 1706 14202 14208
intro 14209
mp 1711 14210 3030
mp 14120 3030 14211
intro 14212
gen 14213
mp 1713 3030 14214
intro 14215
dne 14216
intro 14217
mp 1721 3030 3030
intro 14219
intro 14220
mp 1723 3030 14221
intro 14222
dne 14223
mp 1721 14218 14224
intro 14225
mp 1714 3030 3030
intro 14227
intro 14228
mp 1723 3030 14229
intro 14230
dne 14231
mp 1714 14226 14232
intro 14233
mp 1724 3030 3030
intro 14235
intro 14236
mp 1726 3030 14237
intro 14238
dne 14239
mp 1724 14234 14240
intro 14241
mp 1679 3030 3030
intro 14243
intro 14244
mp 1726 3030 14245
intro 14246
dne 14247
mp 1679 14242 14248
intro 14249
mp 1727 3030 3030
intro 14251
intro 14252
mp 1729 3030 14253
intro 14254
dne 14255
mp 1727 14250 14256
intro 14257
mp 1678 3030 3030
intro 14259
intro 14260
mp 1729 3030 14261
intro 14262
dne 14263
mp 1678 14258 14264
intro 14265
mp 1730 14266 3030
intro 14267
intro 14268
gen 14269
gen 14270
gen 14271
gen 14272
gen 14273
mp 1737 14119 14274
intro 14275
imp 1609 89
all 14277
imp 1027 1810
all 14279
all 14280
imp 14281 1121
imp 14282 89
imp 14283 89
imp 563 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
spec 1348 142 3030
spec 14295 5 14296
imp 3683 89
all 14298
imp 3491 89
all 14300
imp 14301 89
spec 1348 583 3030
spec 14302 142 14303
= 10990 583
imp 14305 89
all 14306
imp 14307 89
= 10990 2459
imp 14309 89
all 14310
imp 14311 89
* 11155 1
= 14313 163
imp 14314 89
all 14315
imp 14316 89
imp 14317 3206
imp 1244 14318
* 161 1
= 14320 2237
imp 14321 89
all 14322
imp 14323 89
imp 14324 291
imp 1318 14325
all 14326
spec 1573 5 3030
spec 14327 862 14328
spec 14319 17 14329
subst 8946 8038 142 3030 8952
subst 4262 8038 0 8950 14331
mp 1792 3030 14332
intro 14333
mp 293 14330 14334
= 14313 5
imp 14336 89
all 14337
imp 14338 89
subst 14339 142 8038 14331 3030
mp 14312 14335 14340
mp 12965 3030 14341
intro 14342
= 10990 5
imp 14344 89
all 14345
imp 14346 89
= 14313 17
imp 14348 89
all 14349
imp 14350 89
imp 291 14339
imp 14351 14352
* 11337 1
= 14354 17
imp 14355 89
all 14356
imp 14357 89
= 14354 5
imp 14359 89
all 14360
imp 14361 89
imp 291 14362
imp 14358 14363
all 14364
spec 342 1350 3030
spec 14365 1 14366
spec 14353 142 14367
= 184 3367
imp 14369 89
all 14370
imp 14371 89
imp 14372 1810
all 14373
all 14374
s 11337
+ 14376 1
s 1133
* 14378 5
s 14379
= 14377 14380
imp 14381 89
all 14382
imp 14383 89
* 1 14380
+ 14385 11337
= 17 14386
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
imp 14384 14391
imp 14392 89
imp 14393 89
imp 14375 14394
imp 14395 89
imp 14396 89
imp 563 14397
imp 14398 89
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
all 14403
imp 14404 89
= 435 862
imp 14406 89
all 14407
imp 14408 89
= 10052 869
imp 14410 89
all 14411
imp 14412 89
= 184 5438
imp 14414 89
all 14415
imp 14416 89
imp 14417 2574
all 14418
all 14419
* 583 1579
s 14421
+ 14422 1
s 1625
* 14424 5
s 14425
= 14423 14426
imp 14427 89
all 14428
imp 14429 89
* 1 14426
+ 14431 14421
= 17 14432
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
imp 14430 14437
imp 14438 89
imp 14439 89
imp 14420 14440
imp 14441 89
imp 14442 89
imp 563 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 5465 14339
imp 14451 14452
imp 14413 14453
= 10104 1034
imp 14455 89
all 14456
imp 14457 89
= 184 7035
imp 14459 89
all 14460
imp 14461 89
imp 14462 3178
all 14463
all 14464
s 3367
* 14466 5
s 14467
= 435 14468
imp 14469 89
all 14470
imp 14471 89
* 1 14468
+ 14473 142
= 17 14474
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
imp 14472 14479
imp 14480 89
imp 14481 89
imp 14465 14482
imp 14483 89
imp 14484 89
imp 563 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
all 14491
imp 14492 89
imp 13128 291
imp 14493 14494
imp 14458 14495
all 14496
= 10117 127
imp 14498 89
all 14499
imp 14500 89
s 1794
= 184 14502
imp 14503 89
all 14504
imp 14505 89
imp 14506 3255
all 14507
all 14508
s 5438
* 14510 5
s 14511
= 435 14512
imp 14513 89
all 14514
imp 14515 89
* 1 14512
+ 14517 142
= 17 14518
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
imp 14516 14523
imp 14524 89
imp 14525 89
imp 14509 14526
imp 14527 89
imp 14528 89
imp 563 14529
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 3269 291
imp 14537 14538
imp 14501 14539
all 14540
all 14541
imp 4911 1545
imp 14543 89
imp 14544 89
imp 563 14545
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
imp 4964 291
imp 14553 14554
imp 147 14555
all 14556
all 14557
all 14558
spec 1563 862 3030
spec 14559 394 14560
spec 14542 583 14561
spec 14497 1350 14562
spec 14454 1 14563
= 1786 142
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
spec 13578 127 13579
mp 14569 14570 3030
mp 14409 14564 14571
imp 2961 1545
imp 14573 89
imp 14574 89
imp 563 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
all 14581
imp 14582 89
* 127 1579
s 14584
+ 14585 1
= 14586 14426
imp 14587 89
all 14588
imp 14589 89
+ 14431 14584
= 17 14591
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
imp 14590 14596
imp 14597 89
imp 14598 89
imp 14420 14599
imp 14600 89
imp 14601 89
imp 563 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
imp 2588 14610
imp 1027 3178
all 14612
all 14613
imp 14614 1121
imp 14615 89
imp 14616 89
imp 563 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 1137 3178
all 14626
all 14627
* 127 1794
s 14629
+ 14630 1
= 14631 1146
imp 14632 89
all 14633
imp 14634 89
+ 1151 14629
= 17 14636
imp 14637 89
all 14638
imp 14639 89
imp 14640 89
imp 14635 14641
imp 14642 89
imp 14643 89
imp 14628 14644
imp 14645 89
imp 14646 89
imp 563 14647
imp 14648 89
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
all 14653
imp 14654 89
imp 14625 14655
all 14656
spec 1174 862 3030
spec 14657 127 14658
spec 14611 5 14659
mp 14583 14660 3030
mp 14405 14572 14661
mp 3683 14662 3030
mp 14347 14368 14663
spec 13097 1 3030
mp 3683 14665 3030
mp 726 14664 14666
mp 14308 14343 14667
intro 14668
imp 2588 1825
spec 14670 5 3030
mp 14583 14671 3030
mp 14120 14669 14672
mp 89 3030 14673
intro 14674
gen 14675
mp 14299 14304 14676
intro 14677
dne 14678
mp 89 3030 14679
intro 14680
gen 14681
mp 14278 14297 14682
intro 14683
dne 14684
intro 14685
dne 14686
intro 14687
mp 1659 3030 14688
imp 2972 89
all 14690
spec 14302 17 14303
imp 291 1249
imp 11635 14693
all 14694
spec 342 5 3030
spec 14695 1 14696
spec 340 142 14697
imp 3672 7905
imp 14699 89
imp 14700 89
imp 563 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
= 2551 583
imp 14710 89
all 14711
imp 14712 89
= 10052 5440
imp 14714 89
all 14715
imp 14716 89
+ 5445 583
= 17 14718
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
imp 14717 14723
imp 14724 89
imp 14725 89
imp 5437 14726
imp 14727 89
imp 14728 89
imp 563 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 2588 338
imp 14737 14738
imp 14713 14739
= 3156 862
imp 14741 89
all 14742
imp 14743 89
= 435 7037
imp 14745 89
all 14746
imp 14747 89
+ 7042 142
= 17 14749
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
imp 14748 14754
imp 14755 89
imp 14756 89
imp 13117 14757
imp 14758 89
imp 14759 89
imp 563 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 3394 291
imp 14768 14769
imp 14744 14770
all 14771
= 3233 127
imp 14773 89
all 14774
imp 14775 89
= 184 3162
imp 14777 89
all 14778
imp 14779 89
imp 14780 3255
all 14781
all 14782
* 14502 5
s 14784
= 435 14785
imp 14786 89
all 14787
imp 14788 89
* 1 14785
+ 14790 142
= 17 14791
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
imp 14789 14796
imp 14797 89
imp 14798 89
imp 14783 14799
imp 14800 89
imp 14801 89
imp 563 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14810 14538
imp 14776 14811
all 14812
all 14813
spec 14559 583 14560
spec 14814 127 14815
spec 14772 5 14816
spec 14740 1 14817
mp 14568 14818 3030
mp 14709 14819 3030
mp 2972 14820 3030
mp 291 14698 14821
spec 724 17 3030
spec 14670 1 3030
mp 2972 14824 3030
mp 1708 14823 14825
intro 14826
mp 726 14822 14827
mp 3648 3030 14828
intro 14829
gen 14830
mp 14691 14692 14831
intro 14832
dne 14833
intro 14834
gen 14835
intro 14836
mp 1660 14689 14837
intro 14838
intro 14839
intro 14840
intro 14841
intro 14842
gen 14843
gen 14844
gen 14845
gen 14846
gen 14847
mp 1672 14276 14848
intro 14849
spec 332 1 3030
= 142 208
imp 14852 89
all 14853
spec 213 127 3030
mp 1318 14855 3030
= 163 17
* 163 208
= 14858 235
* 161 208
* 127 208
= 14860 14861
= 161 127
imp 14862 14863
* 1484 208
= 14865 236
= 1484 5
imp 14866 14867
all 14868
spec 244 163 3030
spec 14869 17 14870
spec 14864 1 14871
= 14320 330
* 161 583
= 14874 1
* 2653 17
= 14876 1
= 1612 10208
spec 66 142 3030
spec 14878 17 14879
subst 14877 161 2454 14880 3030
= 1 14876
* 8774 17
= 14883 1
* 142 2449
= 14885 1
* 6000 142
spec 8070 142 8071
= 14874 10208
spec 6007 5 6008
refl 6063
law 14891
subst 14889 163 6000 14890 14892
= 1 14874
* 142 70
= 14320 14895
spec 6035 5 6036
spec 14896 142 14897
subst 14894 6063 6054 14898 14892
subst 14886 6063 14887 14893 14899
subst 14886 14887 8034 14888 14900
* 142 8841
= 14902 1245
spec 14878 5 14879
refl 6080
law 14905
subst 14903 2237 6014 14904 14906
* 8774 1
* 142 1612
= 14908 14909
spec 6035 142 6036
spec 14910 5 14911
subst 14884 6080 6054 14907 14912
subst 14884 6054 8034 14901 14913
= 14876 1707
spec 14878 127 14879
refl 5987
law 14917
subst 14915 2331 6050 14916 14918
subst 14877 6051 8034 14914 14919
subst 14882 5987 8034 14920 14918
subst 14875 14887 8034 14888 14893
subst 14875 8034 5987 14921 14922
subst 14875 5987 2454 14881 14923
subst 14873 142 208 3030 14924
mp 14859 14872 14925
mp 14857 3030 14926
intro 14927
gen 14928
mp 14854 14856 14929
intro 14930
dne 14931
mp 288 14851 14932
intro 14933
mp 334 3030 14934
intro 14935
gen 14936
mp 1568 3030 14937
intro 14938
dne 14939
intro 14940
intro 14941
gen 14942
gen 14943
gen 14944
mp 1574 14850 14945
intro 14946
spec 14302 1 14303
= 10052 1627
imp 14949 89
all 14950
imp 14951 89
+ 1632 583
= 17 14953
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
imp 14952 14958
imp 14959 89
imp 14960 89
imp 1813 14961
imp 14962 89
imp 14963 89
imp 563 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
= 7861 1627
imp 14973 89
all 14974
imp 14975 89
+ 1632 7859
= 17 14977
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 14976 14982
imp 14983 89
imp 14984 89
imp 1813 14985
imp 14986 89
imp 14987 89
imp 563 14988
imp 14989 89
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
* 869 142
s 14997
+ 14998 1
= 14999 3369
imp 15000 89
all 15001
imp 15002 89
+ 3374 14997
= 17 15004
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
imp 15003 15009
imp 15010 89
imp 15011 89
imp 4554 15012
imp 15013 89
imp 15014 89
imp 563 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 4565 11589
imp 15023 15024
= 435 5440
imp 15026 89
all 15027
imp 15028 89
+ 5445 142
= 17 15030
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
imp 15029 15035
imp 15036 89
imp 15037 89
imp 12985 15038
imp 15039 89
imp 15040 89
imp 563 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 12996 119
imp 15049 15050
all 15051
imp 3258 1444
imp 15053 89
imp 15054 89
imp 563 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
imp 3269 119
imp 15063 15064
all 15065
all 15066
spec 1460 862 3030
spec 15067 142 15068
spec 15052 330 15069
spec 15025 17 15070
imp 861 2574
all 15072
all 15073
= 14999 3598
imp 15075 89
all 15076
imp 15077 89
+ 3603 14997
= 17 15079
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
imp 15078 15084
imp 15085 89
imp 15086 89
imp 15074 15087
imp 15088 89
imp 15089 89
imp 563 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
+ 1794 869
= 184 15099
imp 15100 89
all 15101
imp 15102 89
imp 15103 2574
all 15104
all 15105
s 10792
+ 15107 1
+ 1067 583
s 15109
* 15110 5
s 15111
= 15108 15112
imp 15113 89
all 15114
imp 15115 89
* 1 15112
+ 15117 10792
= 17 15118
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
imp 15116 15123
imp 15124 89
imp 15125 89
imp 15106 15126
imp 15127 89
imp 15128 89
imp 563 15129
imp 15130 89
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
imp 2789 15137
imp 7855 3178
all 15139
all 15140
s 9832
+ 15142 1
= 15143 7865
imp 15144 89
all 15145
imp 15146 89
+ 7870 9832
= 17 15148
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
imp 15147 15153
imp 15154 89
imp 15155 89
imp 15141 15156
imp 15157 89
imp 15158 89
imp 563 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 14625 15167
all 15168
= 10104 3369
imp 15170 89
all 15171
imp 15172 89
+ 3374 862
= 17 15174
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
imp 15173 15179
imp 15180 89
imp 15181 89
imp 3672 15182
imp 15183 89
imp 15184 89
imp 563 15185
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 1027 3255
all 15194
all 15195
imp 15196 1121
imp 15197 89
imp 15198 89
imp 563 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
all 15205
imp 15206 89
imp 7935 3255
all 15208
all 15209
imp 15210 7956
imp 15211 89
imp 15212 89
imp 563 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 15207 15221
all 15222
all 15223
imp 5465 15224
imp 1480 4852
all 15226
all 15227
imp 15228 1504
imp 15229 89
imp 15230 89
imp 563 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 7850 15239
all 15240
all 15241
imp 14625 15242
all 15243
spec 1521 862 3030
spec 15244 583 15245
spec 15225 127 15246
mp 15193 15247 3030
spec 15169 5 15248
spec 15138 1 15249
mp 14292 15250 3030
subst 15098 825 142 3030 15251
mp 14996 15071 15252
mp 14972 15253 3030
= 330 330
= 1245 2237
imp 15256 89
spec 15257 1 3030
mp 15255 15258 8903
intro 15259
subst 1616 330 17 15254 15260
mp 2263 3030 15261
intro 15262
gen 15263
mp 14294 14948 15264
intro 15265
dne 15266
mp 334 3030 15267
intro 15268
gen 15269
mp 146 3030 15270
intro 15271
dne 15272
intro 15273
intro 15274
intro 15275
gen 15276
gen 15277
gen 15278
gen 15279
gen 15280
mp 1564 14947 15281
intro 15282
imp 1137 1202
all 15284
all 15285
imp 15286 1408
imp 15287 89
imp 15288 89
imp 563 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
+ 1034 1133
= 184 15298
imp 15299 89
all 15300
imp 15301 89
imp 15302 1202
all 15303
all 15304
+ 862 434
s 15306
* 15307 5
s 15308
= 1486 15309
imp 15310 89
all 15311
imp 15312 89
* 1 15309
+ 15314 1484
= 17 15315
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 15313 15320
imp 15321 89
imp 15322 89
imp 15305 15323
imp 15324 89
imp 15325 89
imp 563 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
imp 15297 15334
all 15335
imp 1517 15336
all 15337
+ 869 0
= 184 15339
imp 15340 89
all 15341
imp 15342 89
imp 15343 1292
all 15344
all 15345
+ 583 0
s 15347
* 15348 5
s 15349
= 7781 15350
imp 15351 89
all 15352
imp 15353 89
* 1 15350
+ 15355 2331
= 17 15356
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
imp 15354 15361
imp 15362 89
imp 15363 89
imp 15346 15364
imp 15365 89
imp 15366 89
imp 563 15367
imp 15368 89
imp 15369 89
all 15370
imp 15371 89
imp 15372 89
all 15373
imp 15374 89
imp 3590 15375
all 15376
ind 1517
+ 1034 0
= 184 15379
imp 15380 89
all 15381
imp 15382 89
imp 15383 1202
all 15384
all 15385
+ 862 0
s 15387
* 15388 5
s 15389
= 480 15390
imp 15391 89
all 15392
imp 15393 89
* 1 15390
+ 15395 127
= 17 15396
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
imp 15394 15401
imp 15402 89
imp 15403 89
imp 15386 15404
imp 15405 89
imp 15406 89
imp 563 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
= 1 69
imp 13334 259
spec 1394 127 3030
spec 15417 1 15418
mp 3590 15419 3030
subst 261 1 51 15420 3133
spec 53 5 3030
subst 9048 51 1 15421 15422
refl 59
law 15424
subst 15416 59 5 15423 15425
imp 861 1202
all 15427
all 15428
= 10052 3598
imp 15430 89
all 15431
imp 15432 89
+ 3603 583
= 17 15434
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
imp 15433 15439
imp 15440 89
imp 15441 89
imp 15429 15442
imp 15443 89
imp 15444 89
imp 563 15445
imp 15446 89
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
+ 17 0
= 1 9507
add0 17
law 15456
refl 15454
law 15458
subst 15455 15454 17 15457 15459
subst 15453 17 15454 15460 3030
subst 15415 5 59 15426 15461
intro 15462
gen 15463
mp 15377 15378 15464
= 5 10208
imp 15466 89
imp 1609 15467
imp 15468 89
imp 15469 89
all 15470
= 184 1625
imp 15472 89
all 15473
imp 15474 89
imp 15475 1595
all 15476
all 15477
s 908
* 15479 5
s 15480
= 480 15481
imp 15482 89
all 15483
imp 15484 89
* 1 15481
+ 15486 127
= 17 15487
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
imp 15485 15492
imp 15493 89
imp 15494 89
imp 15478 15495
imp 15496 89
imp 15497 89
imp 563 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
= 5 10827
imp 15507 89
imp 2972 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
imp 15506 15513
imp 1137 1810
all 15515
all 15516
imp 15517 1408
imp 15518 89
imp 15519 89
imp 563 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
= 5 10820
imp 15529 89
imp 2789 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 15528 15535
all 15536
spec 1430 142 3030
spec 15537 5 15538
spec 15514 1 15539
mp 15297 15540 3030
+ 1067 1625
= 184 15542
imp 15543 89
all 15544
imp 15545 89
imp 15546 1595
all 15547
all 15548
* 862 142
s 15550
+ 15551 1
+ 869 908
s 15553
* 15554 5
s 15555
= 15552 15556
imp 15557 89
all 15558
imp 15559 89
* 1 15556
+ 15561 15550
= 17 15562
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 15560 15567
imp 15568 89
imp 15569 89
imp 15549 15570
imp 15571 89
imp 15572 89
imp 563 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
+ 1579 3367
= 184 15582
imp 15583 89
all 15584
imp 15585 89
imp 15586 1810
all 15587
all 15588
s 15298
* 15590 5
s 15591
= 480 15592
imp 15593 89
all 15594
imp 15595 89
* 1 15592
+ 15597 127
= 17 15598
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
imp 15596 15603
imp 15604 89
imp 15605 89
imp 15589 15606
imp 15607 89
imp 15608 89
imp 563 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
* 330 583
* 2237 862
= 15619 1
* 127 10208
* 142 1350
= 15622 1245
subst 515 5 10208 3030 6155
refl 15621
law 15625
subst 15623 10208 5 15624 15626
* 1 1141
= 1 15622
= 15622 1
* 1420 583
spec 6017 583 6019
= 15619 10827
refl 15618
law 15634
subst 15633 330 1420 6024 15635
= 1 15619
spec 6031 583 6037
subst 15637 15618 15621 15638 15635
subst 15630 15618 15631 15636 15639
subst 15630 15631 15628 15632 15640
subst 15629 15621 15628 15641 15626
subst 15620 15631 15628 15632 15636
subst 15620 15628 15621 15642 15643
subst 15620 15621 163 15627 15644
imp 861 1810
all 15646
all 15647
* 14997 1067
s 15649
+ 15650 1
= 15651 3598
imp 15652 89
all 15653
imp 15654 89
+ 3603 15649
= 17 15656
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
imp 15655 15661
imp 15662 89
imp 15663 89
imp 15648 15664
imp 15665 89
imp 15666 89
imp 563 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
s 148
+ 142 183
s 4423
= 15678 1
+ 51 4496
+ 583 394
= 1 15681
= 15681 1
+ 51 17
+ 142 15684
+ 51 127
+ 583 15686
= 15687 1
+ 51 148
+ 51 4423
= 15690 298
refl 15689
law 15692
subst 15691 148 4496 4508 15693
+ 583 298
+ 51 1673
= 15695 15696
spec 11175 51 11176
spec 15697 17 15698
subst 15688 15689 15680 15694 15699
= 15681 1673
= 394 1
+ 17 51
spec 11219 51 11220
+ 127 51
= 1 15705
= 15705 1
s 15454
s 9507
= 15709 208
refl 15708
law 15711
subst 15710 15454 17 15457 15712
addS 17 0
law 15714
subst 15707 15708 183 15713 15715
refl 15703
law 15717
subst 15706 15703 183 15716 15718
subst 15702 15703 15684 15704 15719
refl 15677
law 15721
subst 15701 183 15684 15720 15722
subst 15683 15685 15680 15700 15723
subst 15682 15677 15680 15724 15722
+ 4496 51
+ 4456 51
= 15727 1
+ 51 142
+ 17 15729
+ 127 298
+ 51 128
= 15731 15732
+ 142 8
+ 5 143
= 15734 15735
all 15736
spec 34 17 3030
spec 15737 51 15738
spec 15733 142 15739
+ 142 51
+ 17 15741
+ 583 51
+ 127 15743
= 15744 128
spec 4506 51 4507
refl 15742
law 15747
subst 15745 15741 15729 15746 15748
+ 127 1673
= 4457 15750
= 11688 15734
all 15752
spec 23 17 3030
spec 15753 142 15754
spec 15751 51 15755
subst 15728 15742 15730 15749 15756
subst 15728 15730 15680 15740 15757
s 4496
= 1 15727
+ 4496 0
s 15761
+ 4456 0
s 15763
= 15764 208
add0 4496
law 15766
refl 15762
law 15768
subst 15765 15761 4496 15767 15769
addS 4496 0
law 15771
subst 15728 15762 15759 15770 15772
refl 15726
law 15774
subst 15760 15726 15759 15773 15775
= 15678 208
refl 15676
law 15778
subst 15777 148 4496 4508 15779
subst 15679 15759 15726 15776 15780
subst 15679 15726 15680 15758 15781
subst 15679 15680 15677 15725 15782
+ 1067 869
= 184 15784
imp 15785 89
all 15786
imp 15787 89
imp 15788 1595
all 15789
all 15790
s 4483
* 15792 5
s 15793
= 7861 15794
imp 15795 89
all 15796
imp 15797 89
* 1 15794
+ 15799 7859
= 17 15800
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
imp 15798 15805
imp 15806 89
imp 15807 89
imp 15791 15808
imp 15809 89
imp 15810 89
imp 563 15811
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
+ 1579 1034
= 184 15820
imp 15821 89
all 15822
imp 15823 89
imp 15824 1810
all 15825
all 15826
s 1476
* 15828 5
s 15829
= 480 15830
imp 15831 89
all 15832
imp 15833 89
* 1 15830
+ 15835 127
= 17 15836
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
imp 15834 15841
imp 15842 89
imp 15843 89
imp 15827 15844
imp 15845 89
imp 15846 89
imp 563 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
all 15853
imp 15854 89
s 15820
= 184 15856
imp 15857 89
all 15858
imp 15859 89
imp 15860 1810
all 15861
all 15862
s 11299
+ 15864 1
s 15828
* 15866 5
s 15867
= 15865 15868
imp 15869 89
all 15870
imp 15871 89
* 1 15868
+ 15873 11299
= 17 15874
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
imp 15872 15879
imp 15880 89
imp 15881 89
imp 15863 15882
imp 15883 89
imp 15884 89
imp 563 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
all 15891
imp 15892 89
imp 15855 15893
imp 1137 2574
all 15895
all 15896
= 14586 1146
imp 15898 89
all 15899
imp 15900 89
+ 1151 14584
= 17 15902
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
imp 15901 15907
imp 15908 89
imp 15909 89
imp 15897 15910
imp 15911 89
imp 15912 89
imp 563 15913
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
all 15919
imp 15920 89
imp 3491 15921
all 15922
spec 1174 583 3030
spec 15923 148 15924
spec 15894 330 15925
= 15108 15830
imp 15927 89
all 15928
imp 15929 89
+ 15835 10792
= 17 15931
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
imp 15930 15936
imp 15937 89
imp 15938 89
imp 15827 15939
imp 15940 89
imp 15941 89
imp 563 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
imp 2972 15950
spec 15951 1 3030
mp 1609 15952 3030
mp 15819 15926 15953
subst 15675 15676 15677 15783 15954
subst 15617 15618 163 15645 15955
intro 15956
mp 15466 3030 3030
intro 15958
intro 15959
mp 15468 3030 15960
intro 15961
dne 15962
mp 15466 15957 15963
intro 15964
mp 1609 3030 3030
intro 15966
intro 15967
mp 15468 3030 15968
intro 15969
dne 15970
mp 1609 15965 15971
intro 15972
mp 15469 15973 3030
mp 15581 3030 15974
intro 15975
gen 15976
mp 15471 15541 15977
intro 15978
dne 15979
intro 15980
gen 15981
intro 15982
gen 15983
mp 15338 15465 15984
intro 15985
gen 15986
gen 15987
gen 15988
mp 1522 15283 15989
intro 15990
imp 15475 1292
all 15992
all 15993
= 435 15481
imp 15995 89
all 15996
imp 15997 89
+ 15486 142
= 17 15999
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
imp 15998 16004
imp 16005 89
imp 16006 89
imp 15994 16007
imp 16008 89
imp 16009 89
imp 563 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
imp 16015 89
all 16016
imp 16017 89
imp 15994 15495
imp 16019 89
imp 16020 89
imp 563 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
all 16027
imp 16028 89
imp 16029 119
imp 16018 16030
all 16031
all 16032
imp 1459 16033
all 16034
= 435 550
imp 16036 89
all 16037
imp 16038 89
+ 555 142
= 17 16040
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
imp 16039 16045
imp 16046 89
imp 16047 89
imp 3565 16048
imp 16049 89
imp 16050 89
imp 563 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
imp 3576 119
imp 16059 16060
all 16061
all 16062
ind 1459
mp 3576 3593 3030
subst 261 1 51 16065 3133
spec 3591 5 3592
mp 16059 16067 3030
subst 2346 51 1 16066 16068
intro 16069
intro 16070
gen 16071
gen 16072
mp 16063 16064 16073
= 17 6006
imp 16075 89
imp 2868 16076
imp 16077 89
imp 16078 89
all 16079
imp 14372 1202
all 16081
all 16082
= 480 14380
imp 16084 89
all 16085
imp 16086 89
+ 14385 127
= 17 16088
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
imp 16087 16093
imp 16094 89
imp 16095 89
imp 16083 16096
imp 16097 89
imp 16098 89
imp 563 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
imp 1652 15467
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
imp 16107 16112
imp 1137 1595
all 16114
all 16115
imp 16116 1408
imp 16117 89
imp 16118 89
imp 563 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
all 16125
imp 16126 89
imp 1869 15508
imp 16128 89
imp 16129 89
all 16130
imp 16131 89
imp 16127 16132
all 16133
spec 1430 127 3030
spec 16134 17 16135
spec 16113 5 16136
mp 16018 16137 3030
= 17 10208
imp 16139 89
imp 1652 16140
imp 16141 89
imp 16142 89
all 16143
= 435 14380
imp 16145 89
all 16146
imp 16147 89
+ 14385 142
= 17 16149
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
imp 16148 16154
imp 16155 89
imp 16156 89
imp 16083 16157
imp 16158 89
imp 16159 89
imp 563 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
imp 14417 1595
all 16169
all 16170
= 480 14426
imp 16172 89
all 16173
imp 16174 89
+ 14431 127
= 17 16176
imp 16177 89
all 16178
imp 16179 89
imp 16180 89
imp 16175 16181
imp 16182 89
imp 16183 89
imp 16171 16184
imp 16185 89
imp 16186 89
imp 563 16187
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 3683 15508
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 16195 16200
spec 15537 127 15538
spec 16201 5 16202
mp 16168 16203 3030
= 10803 1
mp 16139 3030 3030
intro 16206
intro 16207
mp 16141 3030 16208
intro 16209
dne 16210
subst 1993 17 10208 16211 10347
= 10803 10827
imp 1624 14144
imp 16214 89
imp 16215 89
imp 563 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
= 10052 3369
imp 16225 89
all 16226
imp 16227 89
+ 3374 583
= 17 16229
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
imp 16228 16234
imp 16235 89
imp 16236 89
imp 3672 16237
imp 16238 89
imp 16239 89
imp 563 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
imp 3683 2346
imp 16248 16249
imp 5437 15038
imp 16251 89
imp 16252 89
imp 563 16253
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
all 16259
imp 16260 89
imp 5465 119
imp 16261 16262
all 16263
spec 16264 5 3030
spec 16250 1 16265
= 127 584
imp 16267 89
imp 16224 16268
mp 16224 3030 3030
intro 16270
intro 16271
mp 16269 3030 16272
intro 16273
dne 16274
mp 16224 16266 16275
mp 1652 3030 3030
intro 16277
intro 16278
mp 16141 3030 16279
intro 16280
dne 16281
mp 1652 16276 16282
refl 584
law 16284
subst 16213 5 1 16283 16285
subst 16205 10208 17 16212 16286
mp 16267 3030 3030
intro 16288
intro 16289
mp 16269 3030 16290
intro 16291
dne 16292
subst 4291 584 17 16287 16293
mp 12936 3030 16294
intro 16295
gen 16296
mp 16144 16204 16297
intro 16298
dne 16299
mp 37 3030 16300
intro 16301
gen 16302
mp 16080 16138 16303
intro 16304
dne 16305
intro 16306
intro 16307
gen 16308
gen 16309
intro 16310
gen 16311
mp 16035 16074 16312
gen 16313
mp 1461 15991 16314
intro 16315
imp 16080 89
= 127 10208
imp 16318 89
imp 1652 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
* 908 17
s 16325
= 7 16326
imp 16327 89
all 16328
imp 16329 89
* 1 16326
+ 16331 5
= 127 16332
imp 16333 89
all 16334
imp 16335 89
imp 16336 89
imp 16330 16337
imp 16338 89
imp 16339 89
all 16340
= 583 575
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
imp 573 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
all 16351
spec 695 5 3030
spec 16352 1 16353
spec 693 127 16354
= 142 10827
imp 16356 89
imp 3683 16357
imp 16358 89
imp 16359 89
all 16360
imp 16361 89
spec 16360 1 3030
= 142 556
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 554 16368
imp 16369 89
= 862 575
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
imp 573 16375
imp 16376 89
= 862 1194
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
imp 1193 16382
imp 16383 89
imp 16377 16384
imp 1526 16385
all 16386
all 16387
= 184 1531
imp 16389 89
all 16390
imp 16391 89
+ 1536 17
= 142 16393
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 16392 16398
imp 16399 89
imp 16400 89
imp 16388 16401
imp 16402 89
imp 16403 89
imp 16370 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
spec 1650 17 3030
= 250 4218
imp 16411 89
all 16412
imp 16413 89
* 1 4218
+ 16415 51
= 127 16416
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
imp 16414 16421
imp 16422 89
* 587 142
s 16424
= 1279 16425
imp 16426 89
all 16427
imp 16428 89
* 1 16425
+ 16430 1277
= 583 16431
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
imp 16429 16436
imp 16437 89
imp 1091 16438
imp 1186 16439
all 16440
all 16441
imp 16442 16340
imp 16443 89
imp 16444 89
imp 16423 16445
imp 16446 89
spec 16407 5 3030
mp 16423 3030 3030
= 480 3367
imp 16450 89
all 16451
imp 16452 89
= 7 738
imp 16454 89
all 16455
imp 16456 89
* 1 738
+ 16458 5
= 862 16459
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
imp 16457 16464
imp 16465 89
* 399 583
s 16467
= 1189 16468
imp 16469 89
all 16470
imp 16471 89
* 1 16468
+ 16473 1187
= 862 16474
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
imp 16472 16479
imp 16480 89
imp 16466 16481
imp 16453 16482
* 587 862
s 16484
= 1582 16485
imp 16486 89
all 16487
imp 16488 89
* 1 16485
+ 16490 1580
= 869 16491
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
imp 16489 16496
imp 16497 89
imp 878 16498
imp 14417 16499
all 16500
spec 16501 5 3030
spec 16483 1 16502
= 2551 1625
imp 16504 89
all 16505
imp 16506 89
= 3156 5
imp 16508 89
all 16509
imp 16510 89
imp 16511 3839
imp 9806 16512
= 435 17
imp 16514 89
all 16515
imp 16516 89
imp 123 9969
imp 16517 16518
all 16519
spec 140 6 3030
spec 16520 862 16521
spec 16513 1133 16522
mp 1186 16523 3030
spec 117 862 3030
mp 16507 16524 16525
mp 15475 16503 16526
mp 1091 16527 3030
intro 16528
intro 16529
gen 16530
gen 16531
mp 16442 3030 16532
mp 16339 16533 3030
intro 16534
mp 16444 16449 16535
intro 16536
mp 16447 16448 16537
intro 16538
mp 16409 16410 16539
intro 16540
mp 1652 3030 16541
* 15479 17
s 16543
= 1352 16544
imp 16545 89
all 16546
imp 16547 89
* 1 16544
+ 16549 1350
= 127 16550
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
imp 16548 16555
imp 16556 89
= 435 16544
imp 16558 89
all 16559
imp 16560 89
+ 16549 142
= 127 16562
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
imp 16561 16567
imp 16568 89
* 14378 127
s 16570
= 10052 16571
imp 16572 89
all 16573
imp 16574 89
* 1 16571
+ 16576 583
= 142 16577
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
imp 16575 16582
imp 16583 89
= 7 16571
imp 16585 89
all 16586
imp 16587 89
+ 16576 5
= 142 16589
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
imp 16588 16594
imp 16595 89
imp 16596 4291
imp 16584 16597
* 14424 142
s 16599
= 184 16600
imp 16601 89
all 16602
imp 16603 89
* 1 16600
+ 16605 17
= 583 16606
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
imp 16604 16611
imp 16612 89
= 7 16600
imp 16614 89
all 16615
imp 16616 89
+ 16605 5
= 583 16618
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
imp 16617 16623
imp 16624 89
imp 16625 119
imp 16613 16626
all 16627
= 184 738
imp 16629 89
all 16630
imp 16631 89
+ 16458 17
= 862 16633
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
imp 16632 16638
imp 16639 89
imp 16466 119
imp 16640 16641
all 16642
all 16643
= 869 812
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
imp 810 16649
imp 16650 89
= 869 962
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
imp 961 16656
imp 16657 89
imp 16658 119
imp 16651 16659
all 16660
all 16661
all 16662
spec 975 17 3030
spec 16663 5 16664
spec 16644 434 16665
spec 16628 127 16666
spec 16598 10208 16667
mp 16569 16668 3030
= 10052 908
imp 16670 89
all 16671
imp 16672 89
= 10104 1133
imp 16674 89
all 16675
imp 16676 89
* 1133 127
s 16678
= 7 16679
imp 16680 89
all 16681
imp 16682 89
* 1 16679
+ 16684 5
= 142 16685
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
imp 16683 16690
imp 16691 89
= 1104 16571
imp 16693 89
all 16694
imp 16695 89
+ 16576 1102
= 142 16697
imp 16698 89
all 16699
imp 16700 89
imp 16701 89
imp 16696 16702
imp 16703 89
imp 16692 16704
imp 16677 16705
imp 15475 16439
all 16707
spec 16708 142 3030
spec 16706 1 16709
spec 107 434 3030
mp 16673 16710 16711
mp 16339 16712 3030
mp 16557 16669 16713
mp 16318 16542 16714
intro 16715
mp 16321 16363 16716
intro 16717
mp 16362 3030 16718
intro 16719
gen 16720
mp 16341 16355 16721
intro 16722
dne 16723
intro 16724
mp 1407 3030 3030
intro 16726
intro 16727
mp 1409 3030 16728
intro 16729
dne 16730
mp 1407 16725 16731
intro 16732
mp 1140 3030 3030
intro 16734
intro 16735
mp 1409 3030 16736
intro 16737
dne 16738
mp 1140 16733 16739
intro 16740
mp 1410 3030 3030
intro 16742
intro 16743
mp 1412 3030 16744
intro 16745
dne 16746
mp 1410 16741 16747
intro 16748
mp 563 3030 3030
intro 16750
intro 16751
mp 1412 3030 16752
intro 16753
dne 16754
mp 563 16749 16755
intro 16756
mp 1413 16757 3030
mp 16324 3030 16758
intro 16759
gen 16760
mp 1415 3030 16761
intro 16762
dne 16763
mp 16317 3030 16764
intro 16765
gen 16766
mp 1418 3030 16767
intro 16768
dne 16769
intro 16770
gen 16771
gen 16772
gen 16773
mp 1431 16316 16774
intro 16775
= 17 51
= 435 4218
imp 16778 89
all 16779
imp 16780 89
+ 16415 142
= 127 16782
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
imp 16781 16787
imp 16788 89
= 7 4218
imp 16790 89
all 16791
imp 16792 89
+ 16415 5
= 127 16794
imp 16795 89
all 16796
imp 16797 89
imp 16798 89
imp 16793 16799
imp 16800 89
imp 16801 6197
imp 16789 16802
= 184 4208
imp 16804 89
all 16805
imp 16806 89
* 1 4208
+ 16808 17
= 142 16809
imp 16810 89
all 16811
imp 16812 89
imp 16813 89
imp 16807 16814
imp 16815 89
= 7 4208
imp 16817 89
all 16818
imp 16819 89
+ 16808 5
= 142 16821
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
imp 16820 16826
imp 16827 89
imp 16828 119
imp 16816 16829
all 16830
= 862 812
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
imp 810 16836
imp 16837 89
= 862 962
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
imp 961 16843
imp 16844 89
imp 16845 119
imp 16838 16846
all 16847
all 16848
all 16849
spec 975 5 3030
spec 16850 1 16851
spec 973 0 16852
spec 16831 17 16853
spec 16803 51 16854
mp 1380 16855 3030
mp 563 16856 3030
intro 16857
mp 1380 3030 3030
intro 16859
intro 16860
mp 1382 3030 16861
intro 16862
dne 16863
mp 1380 16858 16864
intro 16865
mp 1368 3030 3030
intro 16867
intro 16868
mp 1382 3030 16869
intro 16870
dne 16871
mp 1368 16866 16872
intro 16873
mp 1383 3030 3030
intro 16875
intro 16876
mp 1385 3030 16877
intro 16878
dne 16879
mp 1383 16874 16880
intro 16881
mp 1385 3030 16752
intro 16883
dne 16884
mp 563 16882 16885
intro 16886
mp 1386 16887 3030
mp 16777 3030 16888
intro 16889
gen 16890
mp 1388 3030 16891
intro 16892
dne 16893
mp 418 3030 16894
intro 16895
gen 16896
mp 1391 3030 16897
intro 16898
dne 16899
intro 16900
gen 16901
gen 16902
mp 1395 16776 16903
intro 16904
imp 1419 89
all 16906
imp 16907 89
imp 1347 16908
all 16909
imp 1392 89
all 16911
imp 16912 89
ind 1347
spec 16911 51 3030
mp 618 16915 12732
intro 16916
mp 16913 16914 16917
imp 16029 89
all 16919
imp 16920 89
spec 16919 1707 3030
s 8687
+ 16923 1
= 16924 15481
imp 16925 89
all 16926
imp 16927 89
+ 15486 8687
= 17 16929
imp 16930 89
all 16931
imp 16932 89
imp 16933 89
imp 16928 16934
imp 16935 89
imp 16936 89
imp 15994 16937
imp 16938 89
imp 16939 89
imp 563 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
all 16946
imp 16947 89
imp 1306 16948
s 10869
+ 16950 1
= 16951 1146
imp 16952 89
all 16953
imp 16954 89
+ 1151 10869
= 17 16956
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
imp 16955 16961
imp 16962 89
imp 16963 89
imp 15286 16964
imp 16965 89
imp 16966 89
imp 563 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
all 16973
imp 16974 89
imp 1475 16975
all 16976
spec 1174 17 3030
spec 16977 5 16978
spec 16949 1 16979
mp 1132 16980 3030
mp 1171 16922 16981
intro 16982
mp 16921 3030 16983
intro 16984
gen 16985
mp 1346 3030 16986
intro 16987
dne 16988
intro 16989
gen 16990
mp 16910 16918 16991
gen 16992
mp 1349 16905 16993
intro 16994
= 25 51
imp 16996 89
all 16997
imp 16998 89
imp 16999 1756
imp 3576 1234
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
imp 1244 1902
imp 428 17006
imp 17007 89
imp 17005 17008
imp 17009 89
imp 17010 89
imp 13320 17011
imp 17012 89
imp 17013 89
imp 17000 17014
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 267 17019
imp 268 1756
imp 17021 89
imp 17020 17022
imp 17023 89
spec 1340 0 3030
dne 6138
intro 17026
mp 17020 3030 17027
mp 17021 17028 10307
intro 17029
mp 17024 17025 17030
intro 17031
mp 1342 3030 17032
intro 17033
imp 1333 89
all 17035
spec 1268 1 3030
spec 1267 5 17037
imp 2914 89
all 17039
imp 17040 89
spec 17039 1 3030
mp 1334 3030 12246
mp 521 3030 3030
intro 17044
dne 17045
intro 17046
mp 1336 17043 17047
intro 17048
mp 1339 17042 17049
intro 17050
mp 17041 3030 17051
intro 17052
gen 17053
mp 17036 17038 17054
intro 17055
dne 17056
mp 1342 3030 17057
intro 17058
mp 268 17034 17059
intro 17060
dne 17061
gen 17062
gen 17063
mp 1344 16995 17064
intro 17065
imp 13209 89
spec 1268 5 3030
spec 17067 1 17068
imp 1986 89
all 17070
imp 17071 89
imp 2084 89
all 17073
imp 17074 89
spec 17073 5 3030
spec 1968 1 3030
mp 1261 17077 3030
intro 17078
mp 1970 17076 17079
intro 17080
mp 17075 3030 17081
intro 17082
gen 17083
mp 1263 3030 17084
intro 17085
dne 17086
mp 17072 3030 17087
intro 17088
gen 17089
mp 1266 17069 17090
intro 17091
dne 17092
gen 17093
gen 17094
mp 1269 17066 17095
intro 17096
imp 317 17067
all 17098
all 17099
imp 3811 17067
imp 317 13212
all 17102
spec 17103 208 3030
spec 17101 1 17104
mp 3807 17105 3815
gen 17106
intro 17107
all 17101
imp 17099 17109
all 17110
imp 3825 1267
all 17112
ind 17099
mp 17113 17114 3853
imp 1273 89
imp 292 1756
imp 13334 5402
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 293 1250
imp 1243 17123
imp 17124 89
imp 17122 17125
imp 17126 89
imp 17127 89
imp 17117 17128
imp 17129 89
imp 17130 89
imp 13319 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
spec 13208 0 3030
imp 1273 1756
= 64 5
imp 17139 89
imp 3590 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 207 1319
imp 1317 17146
imp 17147 89
imp 17145 17148
imp 17149 89
imp 17150 89
imp 10292 17151
imp 17152 89
imp 17153 89
imp 17138 17154
imp 17155 89
spec 17134 1 3030
mp 17138 3030 10307
imp 3565 607
imp 17159 89
imp 17160 89
imp 563 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 56 89
imp 17169 17170
imp 17171 89
spec 17143 51 3030
spec 618 17 3030
mp 17169 3030 17174
mp 56 17175 12701
intro 17176
mp 17172 17173 17177
intro 17178
mp 17145 3030 17179
mp 17147 17180 12247
intro 17181
mp 17150 10308 17182
intro 17183
mp 17153 17158 17184
intro 17185
mp 17156 17157 17186
intro 17187
mp 17136 17137 17188
intro 17189
mp 17067 3030 17190
intro 17191
imp 3013 89
all 17193
imp 17194 89
imp 12782 89
all 17196
imp 17197 89
imp 773 17198
spec 17199 1 3030
+ 550 1
= 17201 17
imp 17202 89
all 17203
imp 17204 89
= 7 550
imp 17206 89
all 17207
imp 17208 89
= 184 4218
imp 17210 89
all 17211
imp 17212 89
= 4219 5
imp 17214 89
all 17215
imp 17216 89
imp 17217 201
imp 17213 17218
s 55
spec 3842 17220 3843
spec 17219 5 17221
= 208 17220
= 6 1
imp 17224 201
spec 125 208 3030
spec 17225 17220 17226
= 1 550
= 550 1
+ 1 51
spec 15 1 3030
spec 14 51 17231
+ 5 51
= 1 17233
= 17233 1
+ 1 0
s 17236
s 10727
= 17238 208
add0 1
law 17240
refl 17237
law 17242
subst 17239 17236 1 17241 17243
addS 1 0
law 17245
subst 17235 17237 208 17244 17246
refl 17230
law 17248
subst 17234 17230 208 17247 17249
= 550 208
refl 17220
law 17252
subst 17251 55 1 12701 17253
subst 17229 208 17230 17250 17254
subst 17229 17230 298 17232 17255
subst 17228 17220 298 17256 17253
subst 17224 17230 298 17232 17250
subst 17224 298 17220 17257 17258
mp 17223 17227 17259
mp 17209 17222 17260
= 2341 17
imp 17262 89
all 17263
imp 17264 89
= 17201 2237
imp 17266 89
all 17267
imp 17268 89
= 4219 8841
imp 17270 89
all 17271
imp 17272 89
= 9556 5
imp 17274 89
all 17275
imp 17276 89
imp 17277 17217
imp 17273 17278
= 4209 17
imp 17280 89
all 17281
imp 17282 89
= 4209 5
imp 17284 89
all 17285
imp 17286 89
imp 123 17287
imp 17283 17288
all 17289
spec 140 17220 3030
spec 17290 330 17291
spec 17279 5 17292
= 4219 5985
imp 17294 89
all 17295
imp 17296 89
imp 123 17297
imp 443 17298
imp 1835 17299
all 17300
spec 4236 127 4237
spec 17301 1 17302
spec 4226 1 17303
imp 1179 89
imp 11757 89
imp 17306 2340
spec 359 127 3030
spec 17307 51 17308
mp 17305 17309 3030
mp 1243 17304 17310
= 1245 0
mul0 127
law 17313
subst 17312 0 1 10311 17314
subst 2346 330 0 17315 8904
mp 292 3030 17316
intro 17317
mp 206 17318 10247
intro 17319
mp 4255 10246 17320
mp 302 17311 17321
spec 107 1 3030
mp 107 17322 17323
mp 17269 17293 17324
imp 11589 17277
spec 125 330 3030
spec 17326 5 17327
mp 335 17328 3030
mp 17265 17325 17329
mp 17205 17261 17330
mp 317 17200 17331
imp 2805 89
all 17333
imp 17334 89
imp 6294 89
all 17336
imp 17337 89
imp 6356 89
all 17339
imp 17340 89
= 394 0
imp 3160 17342
imp 2549 17342
imp 14417 3178
all 17345
all 17346
imp 17347 16184
imp 17348 89
imp 17349 89
imp 563 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
all 17356
imp 17357 89
imp 17358 2755
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
imp 17363 6283
imp 17364 89
imp 17365 89
imp 17344 17366
imp 17367 89
imp 17368 89
imp 17343 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
spec 17339 183 3030
= 183 0
imp 2555 17376
imp 1792 17376
imp 14372 2574
all 17379
all 17380
imp 17381 16096
imp 17382 89
imp 17383 89
imp 563 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
imp 17392 12938
imp 17393 89
imp 17394 89
all 17395
imp 17396 89
imp 1836 2601
imp 2537 17398
imp 17399 89
imp 17397 17400
imp 17401 89
imp 17402 89
imp 17378 17403
imp 17404 89
imp 17405 89
imp 17377 17406
imp 17407 89
spec 17372 5 3030
mp 2555 3030 3030
intro 17410
dne 17411
intro 17412
mp 17377 3030 17413
mp 1792 3030 3030
intro 17415
dne 17416
intro 17417
mp 17378 3030 17418
imp 15475 1810
all 17420
all 17421
= 15865 15481
imp 17423 89
all 17424
imp 17425 89
+ 15486 11299
= 17 17427
imp 17428 89
all 17429
imp 17430 89
imp 17431 89
imp 17426 17432
imp 17433 89
imp 17434 89
imp 17422 17435
imp 17436 89
imp 17437 89
imp 563 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
all 17444
imp 17445 89
* 10827 5
= 17447 142
imp 17448 89
imp 17446 17449
imp 17450 89
spec 17395 10827 3030
= 14586 14380
imp 17453 89
all 17454
imp 17455 89
+ 14385 14584
= 17 17457
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
imp 17456 17462
imp 17463 89
imp 17464 89
imp 17381 17465
imp 17466 89
imp 17467 89
imp 563 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
imp 17473 89
all 17474
imp 17475 89
imp 2628 17476
spec 14657 17 14658
spec 17477 1 17478
mp 1869 17479 3030
mp 17446 3030 17480
* 1102 17
= 17482 1
* 862 64
* 869 8038
= 17485 1
= 17485 2596
refl 17484
law 17488
subst 17487 64 127 3030 17489
subst 17486 7859 142 3030 17490
* 1 1350
= 1 17485
* 1 5985
* 5 10960
= 17495 59
refl 17494
law 17497
subst 17496 5985 1350 10963 17498
spec 10831 5 10832
* 1837 5
* 9350 17
= 17502 1707
refl 17501
law 17504
subst 17503 1837 10827 10837 17505
= 1 17502
spec 10844 5 10850
subst 17507 17501 17484 17508 17505
subst 17486 17501 17447 17506 17509
subst 17486 17447 17494 17500 17510
subst 17486 17494 17492 17499 17511
subst 17493 17484 17492 17512 17489
subst 17483 17494 17492 17499 17500
subst 17483 17492 17484 17513 17514
subst 17483 17484 142 17491 17515
mp 17448 17481 17516
intro 17517
mp 17451 17452 17518
intro 17519
mp 17397 3030 17520
mp 2537 3030 3030
= 2596 0
refl 127
law 17524
subst 2000 127 0 3030 17525
mul0 862
law 17527
subst 17523 0 127 17526 17528
= 1 14997
refl 7859
law 17531
subst 17530 7859 142 3030 17532
subst 4262 7859 0 17529 17533
mp 1792 3030 17534
intro 17535
mp 1318 17522 17536
intro 17537
intro 17538
mp 17399 17521 17539
intro 17540
mp 17402 17419 17541
intro 17542
mp 17405 17414 17543
intro 17544
mp 17408 17409 17545
intro 17546
mp 17374 17375 17547
intro 17548
intro 17549
mp 1233 3030 3030
intro 17551
intro 17552
mp 12507 3030 17553
intro 17554
dne 17555
mp 1233 17550 17556
intro 17557
mp 1869 3030 3030
intro 17559
intro 17560
mp 12507 3030 17561
intro 17562
dne 17563
mp 1869 17558 17564
intro 17565
mp 12508 17566 3030
mp 17341 3030 17567
intro 17568
gen 17569
mp 12510 3030 17570
intro 17571
dne 17572
intro 17573
mp 12513 3030 3030
intro 17575
intro 17576
mp 12515 3030 17577
intro 17578
dne 17579
mp 12513 17574 17580
intro 17581
mp 12511 3030 3030
intro 17583
intro 17584
mp 12515 3030 17585
intro 17586
dne 17587
mp 12511 17582 17588
intro 17589
mp 12516 3030 3030
intro 17591
intro 17592
mp 12518 3030 17593
intro 17594
dne 17595
mp 12516 17590 17596
intro 17597
mp 12518 3030 13919
intro 17599
dne 17600
mp 1182 17598 17601
intro 17602
mp 12519 3030 3030
intro 17604
intro 17605
mp 12521 3030 17606
intro 17607
dne 17608
mp 12519 17603 17609
intro 17610
mp 1854 3030 3030
intro 17612
intro 17613
mp 12521 3030 17614
intro 17615
dne 17616
mp 1854 17611 17617
intro 17618
mp 12522 17619 3030
mp 17338 3030 17620
intro 17621
gen 17622
mp 12524 3030 17623
intro 17624
dne 17625
mp 17335 3030 17626
intro 17627
gen 17628
mp 13211 17332 17629
intro 17630
dne 17631
mp 17195 3030 17632
intro 17633
gen 17634
mp 337 3030 17635
intro 17636
dne 17637
mp 17067 3030 17638
intro 17639
mp 1319 17192 17640
intro 17641
dne 17642
mp 17067 3030 17643
intro 17644
mp 206 3030 3030
intro 17646
dne 17647
intro 17648
intro 17649
mp 17147 17180 17650
intro 17651
mp 17150 10308 17652
intro 17653
mp 17153 17158 17654
intro 17655
mp 17156 17157 17656
intro 17657
mp 17136 17137 17658
intro 17659
mp 17067 3030 17660
intro 17661
mp 207 17645 17662
intro 17663
dne 17664
mp 17067 3030 17665
intro 17666
imp 980 254
imp 1243 17668
spec 7706 17 7707
spec 17669 51 17670
mp 1317 17671 3030
mp 1273 17672 3030
mp 7696 7697 17673
intro 17674
dne 17675
intro 17676
intro 17677
mp 17147 17180 17678
intro 17679
mp 17150 10308 17680
intro 17681
mp 17153 17158 17682
intro 17683
mp 17156 17157 17684
intro 17685
mp 17136 17137 17686
intro 17687
mp 17067 3030 17688
intro 17689
mp 17116 17667 17690
intro 17691
dne 17692
intro 17693
imp 2299 17198
spec 17695 1 3030
mp 773 17696 6184
intro 17697
gen 17698
mp 17103 17694 17699
intro 17700
gen 17701
intro 17702
gen 17703
mp 17111 17115 17704
mp 17100 17108 17705
gen 17706
mp 1269 17097 17707
intro 17708
s 8701
+ 17710 1
= 17711 15481
imp 17712 89
all 17713
imp 17714 89
+ 15486 8701
= 17 17716
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
imp 17715 17721
imp 17722 89
imp 17723 89
imp 15994 17724
imp 17725 89
imp 17726 89
imp 563 17727
imp 17728 89
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
s 8799
+ 17736 1
= 17737 14380
imp 17738 89
all 17739
imp 17740 89
+ 14385 8799
= 17 17742
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
imp 17741 17747
imp 17748 89
imp 17749 89
imp 16083 17750
imp 17751 89
imp 17752 89
imp 563 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
= 7 735
imp 17762 89
all 17763
imp 17764 89
* 1 735
+ 17766 5
= 862 17767
imp 17768 89
all 17769
imp 17770 89
imp 17771 89
imp 17765 17772
imp 17773 89
imp 17774 582
imp 14372 17775
all 17776
all 17777
imp 17778 89
imp 17749 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
all 17785
imp 878 582
imp 14417 17787
all 17788
all 17789
imp 17790 89
imp 16183 17791
imp 17792 89
imp 17793 89
all 17794
imp 17795 89
imp 17796 89
all 17797
imp 17798 89
= 1067 1036
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
imp 1033 17804
imp 17805 89
imp 17806 582
imp 1027 17807
all 17808
all 17809
imp 17810 89
imp 1023 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
all 17817
imp 17818 89
all 17819
all 17820
spec 1059 5 3030
spec 17821 1 17822
spec 1057 394 17823
spec 17799 2454 17824
* 862 1034
s 17826
+ 17827 1
= 17828 14426
imp 17829 89
all 17830
imp 17831 89
+ 14431 17826
= 17 17833
imp 17834 89
all 17835
imp 17836 89
imp 17837 89
imp 17832 17838
imp 17839 89
imp 17840 89
imp 16171 17841
imp 17842 89
imp 17843 89
imp 563 17844
imp 17845 89
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
imp 14462 1810
all 17853
all 17854
* 869 1067
s 17856
+ 17857 1
= 17858 14468
imp 17859 89
all 17860
imp 17861 89
+ 14473 17856
= 17 17863
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
imp 17862 17868
imp 17869 89
imp 17870 89
imp 17855 17871
imp 17872 89
imp 17873 89
imp 563 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
= 127 556
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
imp 554 17887
imp 17888 89
= 583 1587
imp 17890 89
all 17891
imp 17892 89
imp 17893 89
imp 1586 17894
imp 17895 89
imp 16348 17896
imp 14417 17897
all 17898
all 17899
= 127 17833
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
imp 17832 17905
imp 17906 89
imp 17907 89
imp 17900 17908
imp 17909 89
imp 17910 89
imp 17889 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
spec 17880 5 3030
spec 17914 1 3030
= 250 4208
imp 17919 89
all 17920
imp 17921 89
+ 16808 51
= 142 17923
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
imp 17922 17928
imp 17929 89
= 298 1133
imp 17931 89
all 17932
imp 17933 89
= 298 1625
imp 17935 89
all 17936
imp 17937 89
* 51 142
s 17939
= 7 17940
imp 17941 89
all 17942
imp 17943 89
* 1 17940
+ 17945 5
= 583 17946
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
imp 17944 17951
imp 17952 89
imp 17953 16801
imp 17938 17954
spec 17777 0 3030
spec 17955 51 17956
spec 623 583 3030
mp 17934 17957 17958
mp 17930 17959 3030
mp 563 3030 17960
= 5 869
imp 17962 89
* 587 583
s 17964
= 1189 17965
imp 17966 89
all 17967
imp 17968 89
* 1 17965
+ 17970 1187
= 862 17971
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
imp 17969 17976
imp 17977 89
+ 587 1
= 17979 3367
imp 17980 89
all 17981
imp 17982 89
= 400 5438
imp 17984 89
all 17985
imp 17986 89
* 399 862
s 17988
= 7 17989
imp 17990 89
all 17991
imp 17992 89
* 1 17989
+ 17994 5
= 869 17995
imp 17996 89
all 17997
imp 17998 89
imp 17999 89
imp 17993 18000
imp 18001 89
* 399 142
s 18003
= 7 18004
imp 18005 89
all 18006
imp 18007 89
* 1 18004
+ 18009 5
= 583 18010
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
imp 18008 18015
imp 18016 89
imp 18002 18017
imp 17987 18018
imp 1043 17774
imp 14462 18020
all 18021
spec 18022 6 3030
spec 18019 11192 18023
= 400 6
imp 18025 89
all 18026
imp 18027 89
imp 3839 18028
spec 190 6 3030
spec 18029 869 18030
mp 1526 18031 3030
mp 17983 18024 18032
* 394 862
s 18034
= 7 18035
imp 18036 89
all 18037
imp 18038 89
* 1 18035
+ 18040 5
= 869 18041
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
imp 18039 18046
imp 18047 89
= 1582 17989
imp 18049 89
all 18050
imp 18051 89
+ 17994 1580
= 869 18053
imp 18054 89
all 18055
imp 18056 89
imp 18057 89
imp 18052 18058
imp 18059 89
imp 18048 18060
imp 9831 18061
* 587 869
s 18063
= 1797 18064
imp 18065 89
all 18066
imp 18067 89
* 1 18064
+ 18069 1795
= 1034 18070
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
imp 18068 18075
imp 18076 89
imp 1043 18077
imp 3363 18078
all 18079
spec 18080 5 3030
spec 18062 1 18081
mp 1526 18082 3030
all 18022
imp 14506 1077
all 18085
all 18086
= 480 5438
imp 18088 89
all 18089
imp 18090 89
imp 969 18048
imp 18091 18092
imp 18087 18093
s 2558
= 184 18095
imp 18096 89
all 18097
imp 18098 89
* 183 1067
s 18100
= 7 18101
imp 18102 89
all 18103
imp 18104 89
* 1 18101
+ 18106 5
= 1579 18107
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
imp 18105 18112
imp 18113 89
imp 18114 1043
imp 18099 18115
all 18116
all 18117
imp 17774 1043
imp 14462 18119
imp 18118 18120
all 18121
* 183 1579
s 18123
= 7 18124
imp 18125 89
all 18126
imp 18127 89
* 1 18124
+ 18129 5
= 1794 18130
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
imp 18128 18135
imp 18136 89
imp 18137 1076
imp 861 18138
all 18139
all 18140
imp 878 1076
imp 1084 18142
imp 18141 18143
all 18144
all 18145
* 183 1794
s 18147
= 7 18148
imp 18149 89
all 18150
imp 18151 89
* 1 18148
+ 18153 5
= 2558 18154
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
imp 18152 18159
imp 18160 89
= 1579 871
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
imp 868 18166
imp 18167 89
imp 18161 18168
imp 861 18169
all 18170
all 18171
= 1034 988
imp 18173 89
all 18174
imp 18175 89
imp 18176 89
imp 986 18177
imp 18178 89
imp 18179 18114
imp 1084 18180
imp 18172 18181
all 18182
all 18183
all 18184
* 183 2558
s 18186
= 7 18187
imp 18188 89
all 18189
imp 18190 89
* 1 18187
+ 18192 5
= 3162 18193
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
imp 18191 18198
imp 18199 89
imp 18200 878
imp 861 18201
all 18202
all 18203
imp 1091 18137
imp 1084 18205
imp 18204 18206
all 18207
all 18208
all 18209
all 18210
= 3239 1069
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
imp 1066 18216
imp 18217 89
imp 18218 878
imp 861 18219
all 18220
all 18221
= 2558 871
imp 18223 89
all 18224
imp 18225 89
imp 18226 89
imp 868 18227
imp 18228 89
imp 1091 18229
imp 1084 18230
imp 18222 18231
all 18232
all 18233
all 18234
all 18235
all 18236
spec 1100 583 3030
spec 18237 142 18238
spec 18211 127 18239
spec 18185 17 18240
spec 18146 1625 18241
spec 18122 5 18242
spec 18094 1 18243
mp 18084 18244 3030
mp 14372 18245 3030
mp 582 18246 3030
mp 17774 18083 18247
mp 17978 18033 18248
intro 18249
= 25 1034
imp 18251 89
all 18252
imp 18253 89
imp 2347 3839
imp 136 18255
spec 225 5 3030
spec 18256 869 18257
spec 6180 869 6181
mp 14372 18259 3030
mp 18254 18258 18260
mp 17963 18261 3030
mp 1526 18250 18262
mp 1201 3030 18263
intro 18264
* 17 1579
s 18266
+ 18267 1
s 6
* 18269 142
s 18270
= 18268 18271
imp 18272 89
all 18273
imp 18274 89
* 1 18271
+ 18276 18266
= 583 18277
imp 18278 89
all 18279
imp 18280 89
imp 18281 89
imp 18275 18282
imp 18283 89
subst 515 5 869 3030 6155
* 14510 142
s 18286
= 1582 18287
imp 18288 89
all 18289
imp 18290 89
* 1 18287
+ 18292 1580
= 583 18293
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
imp 18291 18298
imp 18299 89
* 3367 127
s 18301
= 7 18302
imp 18303 89
all 18304
imp 18305 89
* 1 18302
+ 18307 5
= 142 18308
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
imp 18306 18313
imp 18314 89
= 10117 18302
imp 18316 89
all 18317
imp 18318 89
+ 18307 869
= 142 18320
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
imp 18319 18325
imp 18326 89
+ 3367 1
* 5438 142
s 18329
= 18328 18330
imp 18331 89
all 18332
imp 18333 89
* 1 18330
+ 18335 1034
= 583 18336
imp 18337 89
all 18338
imp 18339 89
imp 18340 89
imp 18334 18341
imp 18342 89
= 7 18330
imp 18344 89
all 18345
imp 18346 89
+ 18335 5
= 583 18348
imp 18349 89
all 18350
imp 18351 89
imp 18352 89
imp 18347 18353
imp 18354 89
imp 18355 10148
imp 18343 18356
* 7035 583
s 18358
= 184 18359
imp 18360 89
all 18361
imp 18362 89
* 1 18359
+ 18364 17
= 862 18365
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
imp 18363 18370
imp 18371 89
= 7 18359
imp 18373 89
all 18374
imp 18375 89
+ 18364 5
= 862 18377
imp 18378 89
all 18379
imp 18380 89
imp 18381 89
imp 18376 18382
imp 18383 89
imp 18384 119
imp 18372 18385
all 18386
= 184 18035
imp 18388 89
all 18389
imp 18390 89
+ 18040 17
= 869 18392
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
imp 18391 18397
imp 18398 89
imp 18048 119
imp 18399 18400
all 18401
all 18402
= 1034 812
imp 18404 89
all 18405
imp 18406 89
imp 18407 89
imp 810 18408
imp 18409 89
= 1034 962
imp 18411 89
all 18412
imp 18413 89
imp 18414 89
imp 961 18415
imp 18416 89
imp 18417 119
imp 18410 18418
all 18419
all 18420
all 18421
spec 975 127 3030
spec 18422 17 18423
spec 18403 869 18424
spec 18387 862 18425
spec 18357 1 18426
* 3367 583
s 18428
= 10117 18429
imp 18430 89
all 18431
imp 18432 89
* 1 18429
+ 18434 869
= 862 18435
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
imp 18433 18440
imp 18441 89
= 18328 3367
imp 18443 89
all 18444
imp 18445 89
+ 5438 1
= 18447 5438
imp 18448 89
all 18449
imp 18450 89
* 5438 862
s 18452
= 7 18453
imp 18454 89
all 18455
imp 18456 89
* 1 18453
+ 18458 5
= 869 18459
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
imp 18457 18464
imp 18465 89
imp 18466 18355
imp 18451 18467
spec 18022 869 3030
spec 18468 862 18469
spec 107 1625 3030
mp 18446 18470 18471
mp 18442 18472 3030
mp 18327 18427 18473
= 184 775
imp 18475 89
all 18476
imp 18477 89
* 1 775
+ 18479 17
= 583 18480
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
imp 18478 18485
imp 18486 89
subst 18487 5 869 3030 3030
mp 18315 18474 18488
subst 18300 862 1 18489 3030
subst 18284 869 5 18285 18490
mp 1201 3030 18491
intro 18492
mp 17963 18265 18493
intro 18494
dne 18495
intro 18496
intro 18497
gen 18498
gen 18499
mp 16083 3030 18500
mp 17749 18501 3030
intro 18502
mp 17752 17961 18503
intro 18504
mp 17755 17918 18505
intro 18506
mp 17916 17917 18507
intro 18508
intro 18509
mp 17778 3030 3030
intro 18511
intro 18512
mp 17780 3030 18513
intro 18514
dne 18515
mp 17778 18510 18516
intro 18517
mp 17749 3030 3030
intro 18519
intro 18520
mp 17780 3030 18521
intro 18522
dne 18523
mp 17749 18518 18524
intro 18525
mp 17781 18526 3030
mp 17882 3030 18527
intro 18528
gen 18529
mp 17783 3030 18530
intro 18531
dne 18532
mp 17852 3030 18533
intro 18534
gen 18535
mp 17786 17825 18536
intro 18537
dne 18538
intro 18539
mp 1023 3030 3030
intro 18541
intro 18542
mp 1122 3030 18543
intro 18544
dne 18545
mp 1023 18540 18546
intro 18547
mp 1120 3030 3030
intro 18549
intro 18550
mp 1122 3030 18551
intro 18552
dne 18553
mp 1120 18548 18554
intro 18555
mp 1123 3030 3030
intro 18557
intro 18558
mp 1125 3030 18559
intro 18560
dne 18561
mp 1123 18556 18562
intro 18563
mp 1125 3030 16752
intro 18565
dne 18566
mp 563 18564 18567
intro 18568
mp 1126 18569 3030
mp 17761 3030 18570
intro 18571
gen 18572
mp 1128 3030 18573
intro 18574
dne 18575
mp 17735 3030 18576
intro 18577
gen 18578
mp 1131 3030 18579
intro 18580
dne 18581
intro 18582
gen 18583
gen 18584
gen 18585
mp 1175 17709 18586
intro 18587
* 394 869
s 18589
= 7 18590
imp 18591 89
all 18592
imp 18593 89
* 1 18590
+ 18595 5
= 1034 18596
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
imp 18594 18601
imp 18602 89
imp 18603 89
all 18604
imp 1076 89
all 18606
imp 18607 89
= 1579 575
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
imp 573 18613
imp 18614 89
imp 18615 89
all 18616
imp 18617 89
all 18618
spec 695 862 3030
spec 18619 583 18620
spec 18608 5 18621
= 184 18590
imp 18623 89
all 18624
imp 18625 89
+ 18595 17
= 1034 18627
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
imp 18626 18632
imp 18633 89
* 434 1034
s 18635
= 7 18636
imp 18637 89
all 18638
imp 18639 89
* 1 18636
+ 18641 5
= 1067 18642
imp 18643 89
all 18644
imp 18645 89
imp 18646 89
imp 18640 18647
imp 18648 89
* 434 862
s 18650
= 184 18651
imp 18652 89
all 18653
imp 18654 89
* 1 18651
+ 18656 17
= 869 18657
imp 18658 89
all 18659
imp 18660 89
imp 18661 89
imp 18655 18662
imp 18663 89
= 7 18651
imp 18665 89
all 18666
imp 18667 89
+ 18656 5
= 869 18669
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
imp 18668 18674
imp 18675 89
imp 18676 119
imp 18664 18677
* 908 869
s 18679
= 184 18680
imp 18681 89
all 18682
imp 18683 89
* 1 18680
+ 18685 17
= 1034 18686
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
imp 18684 18691
imp 18692 89
= 7 18680
imp 18694 89
all 18695
imp 18696 89
+ 18685 5
= 1034 18698
imp 18699 89
all 18700
imp 18701 89
imp 18702 89
imp 18697 18703
imp 18704 89
imp 18705 119
imp 18693 18706
all 18707
* 394 1034
s 18709
= 184 18710
imp 18711 89
all 18712
imp 18713 89
* 1 18710
+ 18715 17
= 1067 18716
imp 18717 89
all 18718
imp 18719 89
imp 18720 89
imp 18714 18721
imp 18722 89
= 7 18710
imp 18724 89
all 18725
imp 18726 89
+ 18715 5
= 1067 18728
imp 18729 89
all 18730
imp 18731 89
imp 18732 89
imp 18727 18733
imp 18734 89
imp 18735 119
imp 18723 18736
all 18737
all 18738
= 1579 812
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
imp 810 18744
imp 18745 89
= 1579 962
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
imp 961 18751
imp 18752 89
imp 18753 119
imp 18746 18754
all 18755
all 18756
all 18757
spec 975 583 3030
spec 18758 142 18759
spec 18739 17 18760
spec 18708 1 18761
spec 18678 5 18762
= 480 142
imp 18764 89
all 18765
imp 18766 89
= 435 583
imp 18768 89
all 18769
imp 18770 89
imp 18649 18676
imp 18771 18772
imp 1027 18115
all 18774
spec 18775 17 3030
spec 18773 1 18776
mp 18767 18777 3030
mp 18603 18778 3030
mp 16466 18763 18779
mp 16640 18780 3030
subst 18649 1 5 18781 3030
mp 18634 3030 18782
intro 18783
gen 18784
mp 18605 18622 18785
intro 18786
dne 18787
intro 18788
intro 18789
intro 18790
gen 18791
gen 18792
gen 18793
gen 18794
gen 18795
gen 18796
gen 18797
mp 1101 18588 18798
intro 18799
imp 722 258
imp 302 18801
all 18802
+ 583 17
+ 18804 1
= 18805 5
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
imp 18803 18810
imp 18811 89
imp 18812 89
imp 302 18813
imp 18814 89
imp 18815 89
all 18816
+ 862 127
+ 18818 1
= 18819 5
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
imp 647 18824
imp 18825 89
imp 18826 89
imp 302 18827
imp 18828 89
imp 18829 89
all 18830
imp 18831 89
spec 657 128 3030
spec 18832 5 18833
imp 1076 582
imp 1186 18835
all 18836
all 18837
imp 18838 89
imp 1443 18839
imp 18840 89
imp 18841 89
all 18842
imp 18843 89
imp 18844 89
all 18845
imp 18846 89
imp 1043 995
imp 1027 18848
all 18849
all 18850
imp 18851 89
all 18852
imp 13499 258
imp 302 18854
all 18855
imp 1076 995
imp 1186 18857
all 18858
all 18859
imp 18860 89
all 18861
imp 18862 89
imp 10017 18863
imp 18856 18864
imp 302 18865
imp 18114 995
imp 861 18867
all 18868
all 18869
imp 18870 89
all 18871
imp 18872 89
imp 13576 18873
imp 647 18874
imp 302 18875
all 18876
= 1794 871
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
imp 868 18882
imp 18883 89
imp 18884 995
imp 861 18885
all 18886
all 18887
imp 18888 89
all 18889
imp 18890 89
imp 16511 18891
imp 647 18892
imp 302 18893
all 18894
all 18895
spec 1008 142 3030
spec 18896 127 18897
spec 18877 17 18898
spec 18866 1 18899
mp 302 18900 3030
mp 18803 18901 3030
= 1673 18804
imp 18903 89
all 18904
imp 18905 89
= 1786 18818
imp 18907 89
all 18908
imp 18909 89
imp 18823 10017
imp 18910 18911
imp 123 13576
imp 4450 18913
all 18914
spec 140 142 3030
spec 18915 11563 18916
spec 18912 1 18917
= 11563 11563
spec 18904 5 3030
refl 11563
law 18921
mp 18919 18920 18922
intro 18923
mp 18906 18918 18924
mp 18809 18925 3030
mp 11757 18902 18926
= 10052 1531
imp 18928 89
all 18929
imp 18930 89
+ 1536 583
= 17 18932
imp 18933 89
all 18934
imp 18935 89
imp 18936 89
imp 18931 18937
imp 18938 89
imp 18114 582
imp 1526 18940
all 18941
all 18942
imp 18943 89
imp 18939 18944
imp 18945 89
imp 18946 89
all 18947
imp 18948 89
imp 18949 89
all 18950
imp 18951 89
* 908 127
s 18953
= 435 18954
imp 18955 89
all 18956
imp 18957 89
* 1 18954
+ 18959 142
= 5 18960
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
imp 18958 18965
imp 18966 89
= 142 17767
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
imp 17765 18972
imp 18973 89
= 127 17767
imp 18975 89
all 18976
imp 18977 89
imp 18978 89
imp 17765 18979
imp 18980 89
imp 18974 18981
imp 1186 18982
all 18983
all 18984
imp 18985 89
imp 18967 18986
imp 18987 89
imp 18988 89
all 18989
imp 13499 510
imp 302 18991
all 18992
imp 10021 847
imp 302 18994
all 18995
* 1133 142
s 18997
= 184 18998
imp 18999 89
all 19000
imp 19001 89
* 1 18998
+ 19003 17
= 5 19004
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
imp 19002 19009
imp 19010 89
= 583 871
imp 19012 89
all 19013
imp 19014 89
imp 19015 89
imp 868 19016
imp 19017 89
imp 19018 885
imp 1526 19019
all 19020
all 19021
imp 19022 89
imp 19011 19023
imp 19024 89
imp 19025 89
all 19026
imp 19027 89
imp 644 19028
imp 18996 19029
imp 843 19030
imp 644 726
imp 302 19032
all 19033
= 5 16633
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
imp 16632 19039
imp 19040 89
= 862 1036
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
imp 1033 19046
imp 19047 89
= 127 1036
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 1033 19053
imp 19054 89
imp 19048 19055
imp 861 19056
all 19057
all 19058
imp 19059 89
imp 19041 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 722 19065
imp 19034 19066
imp 718 19067
all 19068
spec 901 1 3030
spec 900 5 19070
spec 19069 127 19071
spec 19031 17 19072
mp 443 19073 3030
mp 18993 19074 3030
= 18819 17
imp 19076 89
all 19077
imp 19078 89
= 128 18818
imp 19080 89
all 19081
imp 19082 89
+ 869 142
= 143 19084
imp 19085 89
all 19086
imp 19087 89
+ 19084 1
= 19089 5
imp 19090 89
all 19091
imp 19092 89
imp 19093 980
imp 19088 19094
imp 123 11757
imp 11707 19096
all 19097
spec 140 17 3030
spec 19098 18804 19099
spec 19095 5 19100
+ 17 583
= 19102 18804
spec 19081 583 3030
spec 11219 583 11220
mp 19103 19104 19105
intro 19106
mp 19083 19101 19107
mp 19079 19108 3030
mp 132 19075 19109
= 10104 1627
imp 19111 89
all 19112
imp 19113 89
+ 1632 862
= 17 19115
imp 19116 89
all 19117
imp 19118 89
imp 19119 89
imp 19114 19120
imp 19121 89
imp 18137 582
imp 1621 19123
all 19124
all 19125
imp 19126 89
imp 19122 19127
imp 19128 89
imp 19129 89
all 19130
imp 19131 89
imp 19132 89
all 19133
imp 19134 89
spec 19133 1 3030
imp 1076 18981
imp 1186 19137
all 19138
all 19139
imp 19140 89
imp 18967 19141
imp 19142 89
spec 18947 17 3030
mp 18967 3030 3030
= 583 18041
imp 19146 89
all 19147
imp 19148 89
imp 19149 89
imp 18039 19150
imp 19151 89
= 142 18041
imp 19153 89
all 19154
imp 19155 89
imp 19156 89
imp 18039 19157
imp 19158 89
imp 19152 19159
imp 9806 19160
= 583 1036
imp 19162 89
all 19163
imp 19164 89
imp 19165 89
imp 1033 19166
imp 19167 89
imp 19048 19168
imp 1621 19169
all 19170
spec 19171 5 3030
spec 19161 1 19172
mp 1186 19173 3030
* 394 1067
s 19175
= 7 19176
imp 19177 89
all 19178
imp 19179 89
* 1 19176
+ 19181 5
= 1579 19182
imp 19183 89
all 19184
imp 19185 89
imp 19186 89
imp 19180 19187
imp 19188 89
imp 19189 19152
imp 9806 19190
imp 18137 19048
imp 1621 19192
all 19193
spec 19194 5 3030
spec 19191 1 19195
mp 1186 19196 3030
mp 1076 19197 3030
mp 18974 19174 19198
intro 19199
intro 19200
gen 19201
gen 19202
mp 19140 19145 19203
intro 19204
mp 19143 19144 19205
intro 19206
mp 18949 19136 19207
intro 19208
intro 19209
mp 18985 3030 3030
intro 19211
intro 19212
mp 18987 3030 19213
intro 19214
dne 19215
mp 18985 19210 19216
intro 19217
intro 19145
intro 19219
mp 18987 3030 19220
intro 19221
dne 19222
mp 18967 19218 19223
intro 19224
mp 18988 19225 3030
mp 19135 3030 19226
intro 19227
gen 19228
mp 18990 19110 19229
intro 19230
dne 19231
mp 18952 3030 19232
intro 19233
gen 19234
mp 18853 18927 19235
intro 19236
dne 19237
intro 19238
mp 18809 3030 3030
intro 19240
intro 19241
mp 18811 3030 19242
intro 19243
dne 19244
mp 18809 19239 19245
intro 19246
mp 18803 3030 3030
intro 19248
intro 19249
mp 18811 3030 19250
intro 19251
dne 19252
mp 18803 19247 19253
intro 19254
mp 18812 3030 3030
intro 19256
intro 19257
mp 18814 3030 19258
intro 19259
dne 19260
mp 18812 19255 19261
intro 19262
mp 302 3030 3030
intro 19264
intro 19265
mp 18814 3030 19266
intro 19267
dne 19268
mp 302 19263 19269
intro 19270
mp 18815 19271 3030
mp 18847 3030 19272
intro 19273
gen 19274
mp 18817 18834 19275
intro 19276
dne 19277
gen 19278
gen 19279
gen 19280
gen 19281
mp 1060 18800 19282
intro 19283
imp 1043 18981
imp 2388 19285
all 19286
all 19287
imp 19288 89
all 19289
imp 19290 89
imp 644 19291
all 19292
spec 19292 5 3030
mp 4206 19294 4284
intro 19295
= 184 434
imp 19297 89
all 19298
imp 19299 89
imp 19300 19285
all 19301
all 19302
imp 19303 89
all 19304
imp 19305 89
imp 773 19306
imp 19292 19307
all 19308
imp 567 996
all 19310
all 19311
imp 19312 89
all 19313
imp 19314 89
imp 4253 19315
ind 19292
= 0 575
imp 19318 89
all 19319
imp 19320 89
imp 19321 89
imp 573 19322
imp 19323 89
imp 17774 19324
imp 567 19325
all 19326
all 19327
spec 19313 0 3030
= 184 17
imp 19330 89
all 19331
imp 19332 89
spec 196 5 3030
= 480 0
imp 19335 89
all 19336
imp 19337 89
imp 112 3839
imp 19338 19339
spec 16520 0 16521
spec 19340 5 19341
mp 567 19342 3030
mp 4253 19343 4260
mp 19333 19334 19344
intro 19345
dne 19346
intro 19347
intro 19348
gen 19349
gen 19350
mp 19328 19329 19351
intro 19352
intro 19353
mp 19316 19317 19354
mp 644 3030 3030
= 184 908
imp 19357 89
all 19358
imp 19359 89
imp 1076 885
imp 19360 19361
all 19362
all 19363
imp 19364 89
all 19365
imp 19366 89
imp 18048 89
all 19368
imp 1043 89
all 19370
imp 19371 89
= 1067 575
imp 19373 89
all 19374
imp 19375 89
imp 19376 89
imp 573 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
all 19382
spec 695 583 3030
spec 19383 142 19384
spec 19372 5 19385
imp 18114 19055
imp 1137 19387
all 19388
all 19389
imp 19390 89
all 19391
imp 19392 89
* 434 583
s 19394
= 184 19395
imp 19396 89
all 19397
imp 19398 89
* 1 19395
+ 19400 17
= 5 19401
imp 19402 89
all 19403
imp 19404 89
imp 19405 89
imp 19399 19406
imp 19407 89
imp 19168 19055
imp 1027 19409
all 19410
all 19411
imp 19412 89
imp 19408 19413
imp 19414 89
imp 19415 89
all 19416
imp 13499 2439
imp 302 19418
all 19419
* 908 862
s 19421
= 184 19422
imp 19423 89
all 19424
imp 19425 89
* 1 19422
+ 19427 17
= 5 19428
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
imp 19426 19433
imp 19434 89
= 862 1069
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
imp 1066 19440
imp 19441 89
= 127 1069
imp 19443 89
all 19444
imp 19445 89
imp 19446 89
imp 1066 19447
imp 19448 89
imp 19442 19449
imp 1186 19450
all 19451
all 19452
imp 19453 89
imp 19435 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 13499 19459
imp 19420 19460
imp 9167 19461
imp 644 2822
imp 302 19463
all 19464
= 5 18627
imp 19466 89
all 19467
imp 19468 89
imp 19469 89
imp 18626 19470
imp 19471 89
= 869 18107
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
imp 18105 19477
imp 19478 89
= 127 18107
imp 19480 89
all 19481
imp 19482 89
imp 19483 89
imp 18105 19484
imp 19485 89
imp 19479 19486
imp 861 19487
all 19488
all 19489
imp 19490 89
imp 19472 19491
imp 19492 89
imp 19493 89
all 19494
imp 19495 89
imp 10021 19496
imp 19465 19497
imp 9196 19498
all 19499
= 1034 871
imp 19501 89
all 19502
imp 19503 89
imp 19504 89
imp 868 19505
imp 19506 89
imp 19507 885
imp 861 19508
all 19509
all 19510
imp 19511 89
imp 857 19512
imp 19513 89
imp 19514 89
all 19515
imp 19516 89
imp 644 19517
imp 850 19518
imp 843 19519
all 19520
all 19521
spec 901 5 3030
spec 19522 127 19523
spec 19500 17 19524
spec 19462 1 19525
mp 718 19526 3030
= 8 869
imp 19528 89
all 19529
imp 19530 89
imp 19531 2439
imp 302 19532
spec 19533 1 3030
mp 302 19534 3030
= 143 862
imp 19536 89
all 19537
imp 19538 89
imp 11757 123
imp 9096 19540
spec 140 1 3030
spec 139 127 19542
spec 19541 583 19543
mp 722 19544 3030
mp 19539 19545 3030
mp 10021 19535 19546
intro 19547
intro 19548
gen 19549
mp 729 19527 19550
= 2551 142
imp 19552 89
all 19553
imp 19554 89
imp 16511 123
imp 18254 19556
spec 139 862 19542
spec 19557 127 19558
* 434 869
s 19560
= 7 19561
imp 19562 89
all 19563
imp 19564 89
* 1 19561
+ 19566 5
= 1034 19567
imp 19568 89
all 19569
imp 19570 89
imp 19571 89
imp 19565 19572
imp 19573 89
= 8 1034
imp 19575 89
all 19576
imp 19577 89
imp 19574 19578
= 8 1067
imp 19580 89
all 19581
imp 19582 89
imp 1076 19583
all 19584
= 8 1579
imp 19586 89
all 19587
imp 19588 89
imp 18615 19589
all 19590
all 19591
spec 906 862 3030
spec 19592 583 19593
spec 19585 17 19594
spec 19579 1 19595
mp 18048 19596 3030
mp 19531 19559 19597
mp 19555 19598 3030
mp 722 19551 19599
imp 18137 19449
imp 15475 19601
all 19602
all 19603
imp 19604 89
all 19605
imp 19606 89
spec 19605 1 3030
= 5 583
imp 19609 89
= 480 869
imp 19611 89
all 19612
imp 19613 89
= 862 18728
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
imp 18727 19619
imp 19620 89
= 142 18728
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
imp 18727 19626
imp 19627 89
imp 19621 19628
imp 19614 19629
= 583 18107
imp 19631 89
all 19632
imp 19633 89
imp 19634 89
imp 18105 19635
imp 19636 89
imp 19479 19637
imp 1526 19638
all 19639
spec 19640 5 3030
spec 19630 1 19641
mp 1027 19642 3030
* 394 1579
s 19644
= 7 19645
imp 19646 89
all 19647
imp 19648 89
* 1 19645
+ 19650 5
= 1794 19651
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
imp 19649 19656
imp 19657 89
imp 19658 19621
imp 19614 19659
imp 18161 19479
imp 1526 19661
all 19662
spec 19663 5 3030
spec 19660 1 19664
mp 1027 19665 3030
mp 18114 19666 3030
mp 19168 19643 19667
intro 19668
spec 18256 583 18257
spec 6180 583 6181
mp 1137 19671 3030
mp 9101 19670 19672
mp 19610 19673 3030
mp 1027 19669 19674
mp 19055 3030 19675
intro 19676
* 6 1034
s 19678
= 184 19679
imp 19680 89
all 19681
imp 19682 89
* 1 19679
+ 19684 17
= 142 19685
imp 19686 89
all 19687
imp 19688 89
imp 19689 89
imp 19683 19690
imp 19691 89
subst 515 5 583 3030 6155
* 1133 1067
s 19694
= 7 19695
imp 19696 89
all 19697
imp 19698 89
* 1 19695
+ 19700 5
= 1579 19701
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 19699 19706
imp 19707 89
* 1625 1034
s 19709
= 7 19710
imp 19711 89
all 19712
imp 19713 89
* 1 19710
+ 19715 5
= 142 19716
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
imp 19714 19721
imp 19722 89
= 435 19695
imp 19724 89
all 19725
imp 19726 89
+ 19700 142
= 1579 19728
imp 19729 89
all 19730
imp 19731 89
imp 19732 89
imp 19727 19733
imp 19734 89
* 1625 1579
s 19736
= 10052 19737
imp 19738 89
all 19739
imp 19740 89
* 1 19737
+ 19742 583
= 1794 19743
imp 19744 89
all 19745
imp 19746 89
imp 19747 89
imp 19741 19748
imp 19749 89
= 7 19737
imp 19751 89
all 19752
imp 19753 89
+ 19742 5
= 1794 19755
imp 19756 89
all 19757
imp 19758 89
imp 19759 89
imp 19754 19760
imp 19761 89
imp 19762 4291
imp 19750 19763
* 3367 1794
s 19765
= 184 19766
imp 19767 89
all 19768
imp 19769 89
* 1 19766
+ 19771 17
= 2558 19772
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 19770 19777
imp 19778 89
= 7 19766
imp 19780 89
all 19781
imp 19782 89
+ 19771 5
= 2558 19784
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
imp 19783 19789
imp 19790 89
imp 19791 119
imp 19779 19792
all 19793
* 394 2558
s 19795
= 184 19796
imp 19797 89
all 19798
imp 19799 89
* 1 19796
+ 19801 17
= 3162 19802
imp 19803 89
all 19804
imp 19805 89
imp 19806 89
imp 19800 19807
imp 19808 89
= 7 19796
imp 19810 89
all 19811
imp 19812 89
+ 19801 5
= 3162 19814
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
imp 19813 19819
imp 19820 89
imp 19821 119
imp 19809 19822
all 19823
all 19824
= 3239 812
imp 19826 89
all 19827
imp 19828 89
imp 19829 89
imp 810 19830
imp 19831 89
= 3239 962
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
imp 961 19837
imp 19838 89
imp 19839 119
imp 19832 19840
all 19841
all 19842
all 19843
spec 975 1067 3030
spec 19844 1034 19845
spec 19825 583 19846
spec 19794 127 19847
spec 19764 1 19848
mp 19735 19849 3030
mp 19708 19850 3030
subst 19723 127 1 19851 3030
intro 19852
* 6 1579
s 19854
= 184 19855
imp 19856 89
all 19857
imp 19858 89
* 1 19855
+ 19860 17
= 1794 19861
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
imp 19859 19866
imp 19867 89
refl 583
law 19869
subst 2823 583 5 19693 19870
subst 19868 5 583 19871 3030
mp 19708 19853 19872
subst 19692 583 5 19693 19873
mp 19055 3030 19874
intro 19875
mp 19610 19677 19876
intro 19877
dne 19878
intro 19879
intro 19880
gen 19881
gen 19882
mp 19390 19608 19883
intro 19884
intro 19885
mp 19412 3030 3030
intro 19887
intro 19888
mp 19414 3030 19889
intro 19890
dne 19891
mp 19412 19886 19892
intro 19893
mp 19408 3030 3030
intro 19895
intro 19896
mp 19414 3030 19897
intro 19898
dne 19899
mp 19408 19894 19900
intro 19901
mp 19415 19902 3030
mp 19607 3030 19903
intro 19904
gen 19905
mp 19417 19600 19906
intro 19907
dne 19908
mp 19393 3030 19909
intro 19910
gen 19911
mp 19369 19386 19912
intro 19913
dne 19914
mp 19367 3030 19915
intro 19916
gen 19917
mp 19290 19356 19918
intro 19919
dne 19920
intro 19921
= 25 183
imp 19923 89
all 19924
imp 19925 89
imp 201 123
imp 19926 19927
spec 139 208 19542
spec 19928 17 19929
spec 117 1 3030
mp 117 19930 19931
mp 773 19932 3030
mp 644 19922 19933
intro 19934
intro 19935
gen 19936
mp 19309 19355 19937
mp 19293 19296 19938
intro 19939
intro 19940
intro 19941
gen 19942
gen 19943
gen 19944
gen 19945
mp 1009 19284 19946
intro 19947
+ 820 5
= 19949 583
imp 19950 89
all 19951
imp 19952 89
imp 19953 89
imp 961 19954
imp 19955 89
+ 820 17
= 19957 583
imp 19958 89
all 19959
imp 19960 89
imp 19961 89
imp 810 19962
imp 19963 89
= 480 19395
imp 19965 89
all 19966
imp 19967 89
* 19395 1
+ 19969 127
= 19970 862
imp 19971 89
all 19972
imp 19973 89
imp 19974 89
imp 19968 19975
imp 19976 89
= 7 19395
imp 19978 89
all 19979
imp 19980 89
+ 19969 5
= 19982 862
imp 19983 89
all 19984
imp 19985 89
imp 19986 89
imp 19981 19987
imp 19988 89
imp 19989 2346
imp 19977 19990
* 19422 1
+ 19992 17
= 19993 869
imp 19994 89
all 19995
imp 19996 89
imp 19997 89
imp 19426 19998
imp 19999 89
= 7 19422
imp 20001 89
all 20002
imp 20003 89
+ 19992 5
= 20005 869
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
imp 20004 20010
imp 20011 89
imp 20012 119
imp 20000 20013
all 20014
= 932 1034
imp 20016 89
all 20017
imp 20018 89
imp 20019 89
imp 931 20020
imp 20021 89
= 664 1034
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
imp 662 20027
imp 20028 89
imp 20029 119
imp 20022 20030
all 20031
all 20032
spec 951 142 3030
spec 20033 568 20034
spec 20015 5 20035
spec 19991 1 20036
+ 19400 5
= 862 20038
imp 20039 89
all 20040
imp 20041 89
imp 20042 89
imp 19981 20043
imp 20044 89
imp 20045 19989
* 864 1
+ 20047 5
= 20048 869
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
imp 868 20053
imp 20054 89
imp 878 20055
all 20056
= 1034 575
imp 20058 89
all 20059
imp 20060 89
imp 20061 89
imp 573 20062
imp 20063 89
= 678 1034
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
imp 573 20069
imp 20070 89
imp 20064 20071
all 20072
all 20073
spec 956 142 3030
spec 20074 127 20075
spec 20057 17 20076
spec 20046 5 20077
mp 819 20078 3030
mp 19964 20037 20079
spec 20046 1 20077
mp 969 20081 3030
mp 19956 20080 20082
intro 20083
intro 20084
gen 20085
gen 20086
gen 20087
gen 20088
gen 20089
mp 976 19948 20090
intro 20091
mp 573 3030 3030
intro 20093
intro 20094
mp 581 3030 20095
intro 20096
dne 20097
mp 573 3030 20098
mp 579 3030 3030
intro 20100
intro 20101
mp 581 3030 20102
intro 20103
dne 20104
spec 19959 1 3030
* 778 5
+ 20107 17
= 20108 1
subst 2951 142 575 3030 10151
= 20108 42
= 820 811
spec 66 569 3030
spec 20112 1 20113
refl 678
law 20115
subst 20111 677 574 20114 20116
subst 20109 575 142 20110 20117
mp 679 20106 20118
intro 20119
mp 19961 3030 20120
intro 20121
gen 20122
mp 578 20105 20123
intro 20124
dne 20125
mp 682 20099 20126
intro 20127
intro 20128
gen 20129
gen 20130
gen 20131
gen 20132
mp 957 20092 20133
intro 20134
imp 918 89
all 20136
+ 913 17
= 914 20138
= 5944 11218
imp 20140 12978
spec 10143 17 10144
spec 20141 913 20142
+ 16325 142
= 20144 1
= 862 1
* 908 1
+ 20147 127
+ 16325 127
= 20148 20149
imp 644 2346
imp 136 20151
spec 229 5 3030
spec 20152 1 20153
= 480 908
imp 20155 89
all 20156
imp 20157 89
= 435 1133
imp 20159 89
all 20160
imp 20161 89
+ 1206 127
= 20163 862
+ 20147 142
= 20165 862
imp 20166 219
imp 20164 20167
imp 20162 20168
= 10052 1625
imp 20170 89
all 20171
imp 20172 89
+ 1530 142
= 20174 869
* 1133 1
+ 20176 583
= 20177 869
imp 20178 219
imp 20175 20179
imp 20173 20180
all 20181
= 10104 3367
imp 20183 89
all 20184
imp 20185 89
+ 1626 583
= 20187 1034
* 1625 1
+ 20189 17
= 20190 1034
imp 20191 219
imp 20188 20192
imp 20186 20193
all 20194
all 20195
= 435 5438
imp 20197 89
all 20198
imp 20199 89
+ 3368 127
= 20201 1067
* 3367 1
+ 20203 17
= 20204 1067
imp 20205 219
imp 20202 20206
imp 20200 20207
all 20208
all 20209
all 20210
all 10072
spec 926 583 3030
spec 20212 142 20213
spec 20211 17 20214
spec 20196 127 20215
spec 20182 1 20216
spec 20169 5 20217
mp 20158 20218 3030
mp 918 20219 3030
mp 915 20220 3030
mp 123 20154 20221
= 10052 1133
imp 20223 89
all 20224
imp 20225 89
= 20144 862
= 20148 862
imp 20228 644
imp 20227 20229
imp 20226 20230
= 10104 1625
imp 20232 89
all 20233
imp 20234 89
+ 1530 583
= 20236 869
+ 20176 142
= 20238 869
imp 20239 219
imp 20237 20240
imp 20235 20241
all 20242
= 10117 3367
imp 20244 89
all 20245
imp 20246 89
+ 1626 862
= 20248 1034
imp 20249 20192
imp 20247 20250
all 20251
all 20252
spec 20211 127 20214
spec 20253 17 20254
spec 20243 5 20255
spec 20231 1 20256
mp 912 20257 3030
mp 915 20258 3030
mp 918 20259 3030
mp 219 20222 20260
subst 515 5 1 20261 6155
subst 261 1 5 20262 3133
refl 20138
law 20264
subst 20150 5 1 20263 20265
= 1 20163
refl 917
law 20268
subst 20267 917 583 3030 20269
subst 20146 917 20138 20266 20270
subst 20145 583 20138 20271 3030
mp 20139 20143 20272
mp 12936 3030 20273
intro 20274
gen 20275
mp 20137 3030 20276
intro 20277
dne 20278
mp 37 3030 20279
intro 20280
gen 20281
mp 935 3030 20282
intro 20283
dne 20284
intro 20285
mp 943 3030 3030
intro 20287
intro 20288
mp 945 3030 20289
intro 20290
dne 20291
mp 943 20286 20292
intro 20293
mp 662 3030 3030
intro 20295
intro 20296
mp 945 3030 20297
intro 20298
dne 20299
mp 662 20294 20300
intro 20301
mp 946 20302 3030
intro 20303
mp 936 3030 3030
intro 20305
intro 20306
mp 938 3030 20307
intro 20308
dne 20309
mp 936 20304 20310
intro 20311
intro 12194
intro 20313
mp 938 3030 20314
intro 20315
dne 20316
mp 931 20312 20317
intro 20318
mp 939 20319 3030
intro 20320
intro 20321
gen 20322
gen 20323
gen 20324
gen 20325
mp 952 20135 20326
intro 20327
s 20144
+ 20329 1
= 20330 20144
imp 20331 89
all 20332
imp 20333 89
spec 196 914 3030
+ 20163 1
= 20336 20144
imp 20337 89
all 20338
imp 20339 89
= 20330 20163
imp 20341 89
all 20342
imp 20343 89
+ 16678 583
s 20345
+ 20346 1
* 1133 17
+ 20348 142
= 20347 20349
imp 20350 89
all 20351
imp 20352 89
+ 20349 1
= 20354 5
imp 20355 89
all 20356
imp 20357 89
= 20347 5
imp 20359 89
all 20360
imp 20361 89
imp 20358 20362
imp 20353 20363
* 1625 142
+ 20365 862
s 20366
+ 20367 1
= 20368 17
imp 20369 89
all 20370
imp 20371 89
= 20368 5
imp 20373 89
all 20374
imp 20375 89
imp 123 20376
imp 20372 20377
all 20378
s 914
spec 140 20380 3030
spec 20379 917 20381
spec 20364 914 20382
+ 16325 908
+ 20384 1
= 20385 20163
imp 20386 89
all 20387
imp 20388 89
= 20330 20384
imp 20390 89
all 20391
imp 20392 89
+ 16678 1133
= 20347 20394
imp 20395 89
all 20396
imp 20397 89
+ 20394 1
= 20399 5
imp 20400 89
all 20401
imp 20402 89
imp 20403 20362
imp 20398 20404
+ 913 434
spec 20379 20406 20381
spec 20405 917 20407
+ 16325 434
+ 20409 1
= 20410 20384
imp 20411 89
all 20412
imp 20413 89
= 20330 20409
imp 20415 89
all 20416
imp 20417 89
+ 16678 908
= 20347 20419
imp 20420 89
all 20421
imp 20422 89
+ 20419 1
= 20424 5
imp 20425 89
all 20426
imp 20427 89
imp 20428 20362
imp 20423 20429
+ 913 394
spec 20379 20431 20381
spec 20430 20406 20432
= 20380 20431
= 20329 1
imp 20435 20362
spec 125 20380 3030
spec 20436 20431 20437
= 1 20409
addS 913 127
law 20440
refl 20431
law 20442
subst 20439 20431 20380 20441 20443
mp 20434 20438 20444
mp 20418 20433 20445
+ 16325 1
= 20447 16325
imp 20448 89
all 20449
imp 20450 89
+ 16678 1
= 20452 16678
imp 20453 89
all 20454
imp 20455 89
+ 16678 5
= 20424 20457
imp 20458 89
all 20459
imp 20460 89
imp 10207 20461
imp 20456 20462
+ 20365 1
= 20464 20365
imp 20465 89
all 20466
imp 20467 89
+ 20365 17
+ 20469 1
+ 20365 5
= 20470 20471
imp 20472 89
all 20473
imp 20474 89
imp 123 20475
imp 20468 20476
all 20477
+ 18428 1
= 20479 127
imp 20480 89
all 20481
imp 20482 89
+ 18428 17
+ 20484 1
= 20485 150
imp 20486 89
all 20487
imp 20488 89
imp 123 20489
imp 20483 20490
all 20491
all 20492
spec 159 913 3030
spec 20493 913 20494
spec 20478 394 20495
spec 20463 434 20496
spec 107 913 3030
mp 20451 20497 20498
mp 912 20499 3030
mp 20414 20446 20500
mp 20393 20408 20501
+ 1206 1
= 20503 20163
imp 20504 89
all 20505
imp 20506 89
= 20385 1206
imp 20508 89
all 20509
imp 20510 89
= 20399 20348
imp 20512 89
all 20513
imp 20514 89
+ 20348 1
= 20516 5
imp 20517 89
all 20518
imp 20519 89
imp 20520 20403
imp 20515 20521
+ 20365 1625
+ 20523 1
= 20524 17
imp 20525 89
all 20526
imp 20527 89
= 20524 5
imp 20529 89
all 20530
imp 20531 89
imp 123 20532
imp 20528 20533
all 20534
spec 140 20406 3030
spec 20535 916 20536
spec 20522 917 20537
* 908 183
+ 20539 1
= 20540 1206
imp 20541 89
all 20542
imp 20543 89
= 20385 20539
imp 20545 89
all 20546
imp 20547 89
* 1133 394
= 20399 20549
imp 20550 89
all 20551
imp 20552 89
+ 20549 1
= 20554 5
imp 20555 89
all 20556
imp 20557 89
imp 20558 20403
imp 20553 20559
* 434 6
spec 20535 20561 20536
spec 20560 916 20562
= 20406 20561
= 20384 1
imp 20565 20403
spec 125 20406 3030
spec 20566 20561 20567
= 1 20539
mulS 434 5
law 20570
refl 20561
law 20572
subst 20569 20561 20406 20571 20573
mp 20564 20568 20574
mp 20548 20563 20575
= 20554 1530
imp 20577 89
all 20578
imp 20579 89
imp 3839 20580
imp 16677 20581
= 10117 1625
imp 20583 89
all 20584
imp 20585 89
* 1625 17
+ 20587 1
= 20588 1626
imp 20589 89
all 20590
imp 20591 89
imp 123 20592
imp 20586 20593
all 20594
= 18328 127
imp 20596 89
all 20597
imp 20598 89
* 3367 17
+ 20600 1
= 20601 163
imp 20602 89
all 20603
imp 20604 89
imp 123 20605
imp 20599 20606
all 20607
all 20608
spec 172 434 3030
spec 20609 434 20610
spec 20595 6 20611
spec 20582 1 20612
mp 16673 20613 16711
mp 201 20614 3030
mp 20544 20576 20615
mp 20511 20538 20616
= 917 917
spec 20505 17 3030
mp 20618 20619 20269
intro 20620
mp 20507 20617 20621
mp 20389 20502 20622
mp 20344 20383 20623
= 917 914
= 20163 1
imp 20626 20358
spec 125 917 3030
spec 20627 914 20628
= 1 20144
refl 914
law 20631
subst 20630 914 583 3030 20632
subst 20626 583 914 20633 3030
mp 20625 20629 20634
mp 20340 20624 20635
mp 20334 20335 20636
intro 20637
imp 219 89
spec 359 1 3030
spec 358 5 20640
mp 20639 20641 3030
mp 201 20638 20642
intro 20643
dne 20644
intro 20645
intro 20646
intro 20647
gen 20648
gen 20649
gen 20650
gen 20651
gen 20652
gen 20653
mp 927 20328 20654
intro 20655
+ 5 574
= 20657 142
spec 9094 574 3030
* 5 778
+ 17 20660
= 20661 1
spec 9626 574 9627
subst 20662 575 142 20110 20663
mp 20658 20659 20664
intro 20665
mp 9096 3030 20666
intro 20667
gen 20668
mp 578 20105 20669
intro 20670
dne 20671
intro 20672
gen 20673
gen 20674
gen 20675
gen 20676
mp 907 20656 20677
intro 20678
s 10096
* 20680 1
* 19395 17
s 20682
= 20681 20683
imp 20684 89
all 20685
imp 20686 89
imp 2299 20687
all 20688
imp 20689 89
all 20690
imp 219 726
imp 302 20692
all 20693
* 6 862
s 20695
* 20696 1
* 18035 17
s 20698
= 20697 20699
imp 20700 89
all 20701
imp 20702 89
imp 773 20703
all 20704
imp 20705 89
all 20706
imp 20707 89
imp 20694 20708
imp 718 20709
spec 792 17 3030
spec 20710 5 20711
mp 843 20712 3030
mp 850 20713 3030
+ 19400 127
= 5 20715
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 19968 20720
imp 20721 89
imp 1043 19055
imp 1027 20723
all 20724
all 20725
imp 20726 89
imp 20722 20727
imp 20728 89
imp 20729 89
all 20730
imp 20731 89
s 20107
* 777 583
+ 20734 17
* 20733 20735
+ 583 20736
= 20737 812
imp 20738 89
all 20739
imp 20740 89
imp 20741 89
imp 810 20742
imp 20743 89
* 19422 127
s 20745
* 19421 869
+ 20747 142
* 20746 20748
+ 869 20749
= 20750 871
imp 20751 89
all 20752
imp 20753 89
imp 20754 89
imp 868 20755
imp 20756 89
imp 878 20757
imp 861 20758
all 20759
all 20760
imp 20761 89
imp 20744 20762
imp 20763 89
s 677
* 568 142
+ 20766 5
* 20765 20767
+ 142 20768
spec 20730 20769 3030
= 25 777
imp 20771 89
all 20772
imp 20773 89
imp 136 6179
spec 190 5 3030
spec 20775 568 20776
= 143 777
imp 20778 89
all 20779
imp 20780 89
imp 11757 136
imp 10009 20782
imp 123 980
imp 1658 20784
all 20785
spec 140 5 3030
spec 20786 127 20787
spec 20783 568 20788
mp 9011 20789 3030
+ 17939 1
= 20791 777
imp 20792 89
all 20793
imp 20794 89
= 143 17939
imp 20796 89
all 20797
imp 20798 89
* 51 583
= 1673 20800
imp 20801 89
all 20802
imp 20803 89
+ 20800 1
= 20805 5
imp 20806 89
all 20807
imp 20808 89
imp 20809 11757
imp 20804 20810
imp 123 10017
imp 13102 20812
all 20813
spec 140 127 3030
spec 20814 4207 20815
spec 20811 568 20816
= 127 4207
spec 11778 4207 11779
= 1 17939
spec 56 127 3030
refl 4207
law 20822
subst 20820 4207 127 20821 20823
mp 20818 20819 20824
mp 20799 20817 20825
= 143 142
imp 20827 89
all 20828
imp 20829 89
= 20805 913
imp 20831 89
all 20832
imp 20833 89
imp 11757 20834
imp 9965 20835
= 298 908
imp 20837 89
all 20838
imp 20839 89
+ 4217 1
= 20841 1206
imp 20842 89
all 20843
imp 20844 89
imp 123 20845
imp 20840 20846
all 20847
= 20841 163
imp 20849 89
all 20850
imp 20851 89
imp 123 20852
imp 843 20853
all 20854
all 20855
spec 172 51 3030
spec 20856 183 20857
spec 20848 127 20858
spec 20836 127 20859
spec 623 17 3030
mp 9961 20860 20861
spec 107 127 3030
mp 20830 20862 20863
mp 20795 20826 20864
mp 20781 20790 20865
mp 20774 20777 20866
mp 810 3030 20867
* 1 20767
+ 20869 142
* 20870 569
+ 20871 5
= 20769 20872
spec 20739 20870 3030
s 820
* 20875 20735
+ 583 20876
* 1 20735
+ 20878 583
* 20879 778
+ 20880 17
= 20877 20881
s 19969
* 19394 862
+ 20884 5
* 20883 20885
+ 862 20886
* 1 20885
+ 20888 862
* 20889 19395
+ 20890 5
= 20887 20891
all 20892
s 19992
* 19421 17
+ 20895 5
* 20894 20896
+ 17 20897
* 1 20896
+ 20899 17
* 20900 19422
+ 20901 5
= 20898 20902
all 20903
all 20904
spec 805 568 3030
spec 20905 142 20906
spec 20893 5 20907
spec 20882 1 20908
mp 20873 20874 20909
intro 20910
mp 20741 20868 20911
intro 20912
mp 20744 3030 20913
= 20047 20749
imp 20915 89
all 20916
imp 20917 89
* 18590 1
= 20919 5
imp 20920 89
all 20921
imp 20922 89
+ 1034 5
= 20924 18627
imp 20925 89
all 20926
imp 20927 89
imp 20928 89
imp 18626 20929
imp 20930 89
imp 20923 20931
imp 18634 20932
+ 20884 127
* 20683 20934
= 184 18636
imp 20936 89
all 20937
imp 20938 89
+ 18641 17
= 1067 20940
imp 20941 89
all 20942
imp 20943 89
imp 20944 89
imp 20939 20945
imp 20946 89
* 18636 1
= 20948 5
imp 20949 89
all 20950
imp 20951 89
+ 1067 5
= 20953 20940
imp 20954 89
all 20955
imp 20956 89
imp 20957 89
imp 20939 20958
imp 20959 89
imp 20952 20960
imp 20947 20961
all 20962
= 184 19176
imp 20964 89
all 20965
imp 20966 89
+ 19181 17
= 1579 20968
imp 20969 89
all 20970
imp 20971 89
imp 20972 89
imp 20967 20973
imp 20974 89
* 19176 1
= 20976 5
imp 20977 89
all 20978
imp 20979 89
+ 1579 5
= 20981 20968
imp 20982 89
all 20983
imp 20984 89
imp 20985 89
imp 20967 20986
imp 20987 89
imp 20980 20988
imp 20975 20989
all 20990
all 20991
= 1794 812
imp 20993 89
all 20994
imp 20995 89
imp 20996 89
imp 810 20997
imp 20998 89
+ 1794 5
= 21000 812
imp 21001 89
all 21002
imp 21003 89
imp 21004 89
imp 810 21005
imp 21006 89
imp 824 21007
imp 20999 21008
all 21009
all 21010
all 21011
spec 838 862 3030
spec 21012 583 21013
spec 20992 5 21014
spec 20963 1 21015
spec 20933 20935 21016
mp 878 21017 3030
= 20047 20746
imp 21019 89
all 21020
imp 21021 89
* 1133 869
s 21023
* 21024 142
s 21025
= 20919 21026
imp 21027 89
all 21028
imp 21029 89
* 21026 5
= 20919 21031
imp 21032 89
all 21033
imp 21034 89
imp 21030 21035
= 20948 17
imp 21037 89
all 21038
imp 21039 89
= 20948 69
imp 21041 89
all 21042
imp 21043 89
imp 21040 21044
all 21045
spec 639 20680 3030
spec 21046 20683 21047
spec 21036 20934 21048
* 6 869
s 21050
* 21051 1
= 21052 21026
imp 21053 89
all 21054
imp 21055 89
imp 4195 21056
spec 21057 5 3030
mp 861 21058 3030
mp 21022 21049 21059
mp 20918 21018 21060
intro 21061
intro 21062
gen 21063
gen 21064
mp 20761 20914 21065
intro 21066
mp 20764 20770 21067
intro 21068
mp 20732 3030 21069
intro 21070
gen 21071
mp 20691 20714 21072
intro 21073
dne 21074
intro 21075
intro 21076
intro 21077
gen 21078
gen 21079
gen 21080
gen 21081
mp 902 20679 21082
intro 21083
mp 810 3030 3030
intro 21085
intro 21086
mp 818 3030 21087
intro 21088
dne 21089
mp 810 3030 21090
mp 816 3030 3030
intro 21092
intro 21093
mp 818 3030 21094
intro 21095
dne 21096
= 7102 20715
imp 21098 89
all 21099
imp 21100 89
= 19969 17
imp 21102 89
all 21103
+ 869 127
+ 19427 142
= 21105 21106
imp 21107 89
all 21108
imp 21109 89
* 8 19395
+ 21111 127
= 7102 21112
spec 21108 8 3030
* 18 19422
+ 21115 142
= 11218 21116
* 5 19395
+ 21118 127
refl 862
law 21120
subst 2542 862 21119 3030 21121
* 17 19422
+ 21123 142
+ 21124 1
= 21125 21116
* 19422 5
= 1 21127
refl 19969
law 21129
subst 21128 19969 17 3030 21130
subst 1993 17 19969 21131 10347
+ 21124 21127
= 21133 1
* 1 8774
* 5 8774
+ 584 127
+ 21136 21137
+ 5 21138
+ 10208 21139
+ 21135 21140
+ 1 21141
= 1 21116
= 21116 1
+ 21136 584
+ 5 21145
+ 10208 21146
+ 21135 21147
+ 1 21148
+ 21149 127
* 5 8836
* 17 8836
+ 21152 10803
+ 17 21153
+ 1350 21154
+ 21151 21155
+ 5 21156
+ 21157 142
= 21158 1
+ 21148 127
+ 1 21160
+ 21156 142
+ 5 21162
= 21163 8
= 21162 1
+ 21147 127
+ 21135 21166
+ 21155 142
+ 21151 21168
+ 21151 1
= 21169 21170
= 21168 1
+ 21146 127
+ 10208 21173
+ 21154 142
+ 1350 21175
+ 1350 1
= 21176 21177
= 21175 1
+ 21145 127
+ 5 21180
+ 21153 142
+ 17 21182
= 21183 25
+ 21153 1
+ 10803 1
+ 21152 21186
= 21185 21187
* 862 869
* 127 21189
+ 21190 5
+ 21191 1
+ 21190 8
= 21192 21193
all 21194
spec 23 21136 3030
spec 21195 584 21196
spec 21188 127 21197
refl 21181
law 21199
subst 21184 21180 21138 21198 21200
+ 21154 1
+ 17 21185
= 21202 21203
+ 127 8
= 174 21205
all 21206
spec 23 5 3030
spec 21207 21145 21208
spec 21204 127 21209
subst 21179 21181 21139 21201 21210
refl 21174
law 21212
subst 21178 21173 21139 21211 21213
+ 21155 1
+ 1350 21202
= 21215 21216
+ 10939 5
+ 21218 1
+ 10939 8
= 21219 21220
all 21221
spec 23 10208 3030
spec 21222 21146 21223
spec 21217 127 21224
subst 21172 21174 21140 21214 21225
refl 21167
law 21227
subst 21171 21166 21140 21226 21228
+ 21156 1
+ 21151 21215
= 21230 21231
* 17 21189
+ 21233 5
+ 21234 1
+ 21233 8
= 21235 21236
all 21237
spec 23 21135 3030
spec 21238 21147 21239
spec 21232 127 21240
subst 21165 21167 21141 21229 21241
refl 21161
law 21243
subst 21164 21160 21141 21242 21244
+ 21157 1
+ 5 21230
= 21246 21247
spec 23 1 3030
spec 22 21148 21249
spec 21248 127 21250
subst 21159 21161 21142 21245 21251
= 21116 5944
= 21115 1
+ 8774 583
+ 51 21255
* 13 21256
+ 8836 862
+ 51 21258
* 11627 21259
= 21260 1
+ 21135 10208
+ 1 21262
+ 21263 21146
+ 21151 1350
+ 5 21265
+ 21266 21154
= 21267 1
+ 21262 21146
+ 1 21269
+ 21265 21154
+ 5 21271
= 21272 8
+ 21265 1
+ 21151 21177
= 21274 21275
spec 21238 10208 21239
spec 21276 21146 21277
refl 21270
law 21279
subst 21273 21269 21148 21278 21280
+ 21266 1
+ 5 21274
= 21282 21283
spec 22 21262 21249
spec 21284 21146 21285
subst 21268 21270 21149 21281 21286
* 1 21256
* 5 21256
+ 21288 21289
* 5 21259
* 17 21259
+ 21291 21292
= 21293 1
+ 21263 21289
+ 21266 21292
= 21296 21282
= 21292 1
* 5 51
* 5 21255
+ 21299 21300
* 17 21258
+ 8544 21302
= 21303 1
+ 5 21300
+ 17 21302
= 21306 25
+ 8836 1
* 17 21308
+ 21152 70
= 21309 21310
* 127 8
+ 163 330
= 21312 21313
all 21314
spec 74 5 3030
spec 21315 8774 21316
spec 21311 583 21317
refl 21305
law 21319
subst 21307 21300 21145 21318 21320
+ 1 21302
= 21303 21322
refl 21301
law 21324
subst 21323 21299 5 15422 21325
subst 21304 21305 21146 21321 21326
* 17 298
+ 8544 70
= 21328 21329
spec 21315 51 21316
spec 21330 21255 21331
subst 21298 21301 21146 21327 21332
refl 21295
law 21334
subst 21297 21289 21146 21333 21335
+ 1 21292
= 21293 21337
= 21291 1
* 1 21255
+ 52 21340
* 5 21258
+ 21299 21342
= 21343 1
+ 1 21340
+ 5 21342
= 21346 8
* 5 21308
+ 21151 59
= 21348 21349
spec 74 1 3030
spec 73 8774 21351
spec 21350 583 21352
refl 21345
law 21354
subst 21347 21340 21262 21353 21355
+ 1 21342
= 21343 21357
spec 53 1 3030
refl 21341
law 21360
subst 21358 52 1 21359 21361
subst 21344 21345 21263 21356 21362
* 5 298
+ 21299 59
= 21364 21365
spec 73 51 21351
spec 21366 21255 21367
subst 21339 21341 21263 21363 21368
refl 21290
law 21370
subst 21338 21288 21263 21369 21371
subst 21294 21295 21264 21336 21372
* 11627 1
+ 59 70
= 21374 21375
spec 80 1 3030
spec 79 5 21377
spec 21376 21256 21378
subst 21261 21290 21264 21373 21379
subst 21261 21264 21149 21287 21380
* 13 19395
* 11627 19422
= 21383 21374
= 19422 1
+ 21255 51
+ 21258 51
= 21387 1
+ 51 583
+ 8774 21389
+ 8836 298
+ 51 21308
= 21391 21392
+ 21189 8
+ 21189 1
+ 5 21395
= 21394 21396
all 21397
spec 34 8774 3030
spec 21398 51 21399
spec 21393 583 21400
+ 8774 15743
+ 862 51
+ 8836 21403
= 21404 21308
spec 11290 51 11291
refl 21402
law 21407
subst 21405 15743 21389 21406 21408
+ 21258 1
+ 8836 1786
= 21410 21411
+ 21189 5
+ 21413 1
= 21414 21394
all 21415
spec 23 8774 3030
spec 21416 583 21417
spec 21412 51 21418
subst 21388 21402 21390 21409 21419
subst 21388 21390 21256 21401 21420
s 21255
= 1 21387
+ 21255 0
s 21424
+ 21258 0
s 21426
= 21427 208
add0 21255
law 21429
refl 21425
law 21431
subst 21428 21424 21255 21430 21432
addS 21255 0
law 21434
subst 21388 21425 21422 21433 21435
refl 21386
law 21437
subst 21423 21386 21422 21436 21438
= 19422 208
= 19421 1
* 15729 583
* 21389 862
= 21443 1
+ 583 8774
spec 11290 8774 11291
+ 20800 8774
* 51 862
+ 21448 8836
+ 1 8836
= 21449 21450
spec 56 583 3030
refl 21447
law 21453
subst 21451 20800 583 21452 21454
* 21389 1
+ 55 1612
= 21456 21457
+ 51 5
* 21459 1
+ 55 59
= 21460 21461
all 21462
spec 80 51 3030
spec 21463 142 21464
spec 21458 583 21465
subst 21444 21447 21445 21455 21466
subst 21444 21445 21255 21446 21467
= 19421 10827
= 908 1
= 1 15743
= 15743 1
+ 142 0
s 21473
= 15348 208
add0 142
law 21476
refl 21474
law 21478
subst 21475 21473 142 21477 21479
addS 142 0
law 21481
subst 21472 21474 434 21480 21482
refl 15741
law 21484
subst 21471 15741 434 21483 21485
subst 21470 15741 15729 15746 21486
refl 19394
law 21488
subst 21469 434 15729 21487 21489
subst 21441 21442 21255 21468 21490
refl 19395
law 21492
subst 21440 19394 21255 21491 21493
subst 21385 21422 21386 21439 21494
subst 21385 21386 21256 21421 21495
refl 21382
law 21497
subst 21384 19395 21256 21496 21498
= 21115 19427
refl 21111
law 21501
subst 21500 8 13 11653 21502
subst 21254 21382 21257 21499 21503
subst 21254 21257 21149 21381 21504
refl 21112
law 21506
subst 21253 21111 21149 21505 21507
subst 21144 21150 21142 21252 21508
subst 21143 21112 21142 21509 21507
+ 21139 21263
+ 10803 142
+ 21152 21512
+ 17 21513
+ 21514 21266
= 21515 1
+ 10208 21138
+ 21135 21517
+ 1 21518
+ 5 21519
+ 1350 21513
+ 21151 21521
+ 5 21522
+ 17 21523
= 21524 1
+ 5 21518
+ 1 21526
+ 17 21522
+ 5 21528
= 21529 8
= 21528 1
+ 5 21517
+ 21135 21532
+ 17 21521
+ 21151 21534
= 21535 21170
+ 17 21177
+ 1350 25
= 21537 21538
+ 5 128
= 21205 21540
all 21541
spec 34 5 3030
spec 21542 10208 21543
spec 21539 21138 21544
refl 21533
law 21546
subst 21536 21532 21140 21545 21547
+ 17 21170
+ 21151 25
= 21549 21550
spec 21542 21135 21543
spec 21551 21517 21552
subst 21531 21533 21141 21548 21553
refl 21527
law 21555
subst 21530 21526 21141 21554 21556
spec 21542 1 21543
spec 32 21518 21558
subst 21525 21527 21142 21557 21559
+ 21138 21263
+ 5 21561
+ 21513 21266
+ 17 21563
= 21564 25
= 21563 1
+ 10208 21137
+ 21135 21567
+ 1 21568
+ 21136 21569
+ 1350 21512
+ 21151 21571
+ 5 21572
+ 21152 21573
= 21574 1
+ 21136 21568
+ 1 21576
+ 21152 21572
+ 5 21578
= 21579 8
= 21578 1
+ 21136 21567
+ 21135 21582
+ 21152 21571
+ 21151 21584
= 21585 21170
+ 21152 21177
+ 21152 1
+ 1350 21588
= 21587 21589
+ 21190 1
+ 5 21591
= 21193 21592
all 21593
spec 34 21136 3030
spec 21594 10208 21595
spec 21590 21137 21596
refl 21583
law 21598
subst 21586 21582 21517 21597 21599
+ 21152 21170
+ 21151 21588
= 21601 21602
spec 21594 21135 21595
spec 21603 21567 21604
subst 21581 21583 21518 21600 21605
refl 21577
law 21607
subst 21580 21576 21518 21606 21608
+ 21152 8
+ 5 21588
= 21610 21611
spec 21594 1 21595
spec 21612 21568 21613
subst 21575 21577 21519 21609 21614
+ 21137 21263
+ 21136 21616
+ 21512 21266
+ 21152 21618
= 21619 21588
= 21618 1
+ 10208 127
+ 21135 21622
+ 1 21623
+ 584 21624
+ 1350 142
+ 21151 21626
+ 5 21627
+ 10803 21628
= 21629 1
+ 584 21623
+ 1 21631
+ 10803 21627
+ 5 21633
= 21634 8
= 21633 1
+ 584 21622
+ 21135 21637
+ 10803 21626
+ 21151 21639
= 21640 21170
+ 10803 21177
+ 1350 21186
= 21642 21643
+ 10869 8
+ 10869 1
+ 5 21646
= 21645 21647
all 21648
spec 34 584 3030
spec 21649 10208 21650
spec 21644 127 21651
refl 21638
law 21653
subst 21641 21637 21567 21652 21654
+ 10803 21170
+ 21151 21186
= 21656 21657
spec 21649 21135 21650
spec 21658 21622 21659
subst 21636 21638 21568 21655 21660
refl 21632
law 21662
subst 21635 21631 21568 21661 21663
+ 10803 8
+ 5 21186
= 21665 21666
spec 21649 1 21650
spec 21667 21623 21668
subst 21630 21632 21569 21664 21669
+ 127 21263
+ 584 21671
+ 142 21266
+ 10803 21673
= 21674 21186
= 21673 1
+ 127 21262
+ 1 21677
+ 142 21265
+ 5 21679
= 21680 8
= 21679 1
+ 127 10208
+ 21135 21683
+ 142 1350
+ 21151 21685
= 21686 21170
spec 5945 10208 5946
refl 21684
law 21689
subst 21687 21683 21622 21688 21690
+ 142 21170
+ 21151 143
= 21692 21693
+ 583 8
+ 5 1673
= 21695 21696
all 21697
spec 34 127 3030
spec 21698 21135 21699
spec 21694 10208 21700
subst 21682 21684 21623 21691 21701
refl 21678
law 21703
subst 21681 21677 21623 21702 21704
spec 21698 1 21699
spec 15736 21262 21706
subst 21676 21678 21624 21705 21707
refl 21672
law 21709
subst 21675 21671 21624 21708 21710
+ 21512 1
+ 10803 143
= 21712 21713
+ 10869 5
+ 21715 1
= 21716 21645
all 21717
spec 23 584 3030
spec 21718 127 21719
spec 21714 21263 21720
subst 21621 21672 21625 21711 21721
subst 21621 21625 21569 21670 21722
refl 21617
law 21724
subst 21620 21616 21569 21723 21725
+ 21513 1
+ 21152 21712
= 21727 21728
spec 21195 21137 21196
spec 21729 21263 21730
subst 21566 21617 21570 21726 21731
subst 21566 21570 21519 21615 21732
refl 21562
law 21734
subst 21565 21561 21519 21733 21735
+ 21514 1
+ 17 21727
= 21737 21738
spec 21207 21138 21208
spec 21739 21263 21740
subst 21516 21562 21520 21736 21741
subst 21516 21520 21142 21560 21742
+ 21139 19969
+ 21514 21127
= 21745 21737
= 21127 1
* 21256 1
* 21259 5
= 21749 1
* 21255 1
+ 55 21751
* 21258 5
+ 549 21753
= 21754 1
+ 1 21751
+ 5 21753
= 21757 8
= 21753 1
+ 14908 1612
* 8836 5
+ 21761 5985
= 21762 1
+ 21135 1612
+ 21151 5985
= 21765 21170
= 1837 10827
spec 66 583 3030
spec 21767 1 21768
refl 21764
law 21770
subst 21766 1612 10208 21769 21771
= 21762 11927
= 21761 1
* 142 10208
* 583 1350
= 21776 1
* 6006 583
* 584 1
* 5 1612
= 21779 21780
spec 85 142 6018
spec 21781 583 21782
* 1245 583
* 2205 862
= 21785 10827
spec 14878 1 14879
refl 21784
law 21788
subst 21786 1245 6006 21787 21789
= 1 21785
* 5985 1
* 862 59
= 21792 21793
all 21794
spec 86 142 3030
spec 21795 1 21796
spec 6034 583 21797
subst 21791 21784 21775 21798 21789
subst 21777 21784 21778 21790 21799
subst 21777 21778 21135 21783 21800
* 583 5985
= 21802 1612
refl 14909
law 21804
subst 21803 1612 10208 21769 21805
* 8836 1
* 583 1837
= 21807 21808
spec 21795 583 21796
spec 21809 1 21810
subst 21774 14909 21775 21806 21811
subst 21774 21775 21135 21801 21812
refl 21760
law 21814
subst 21773 14908 21135 21813 21815
subst 21763 21764 21262 21772 21816
* 21258 1
+ 21807 1837
= 21818 21819
* 21413 1
* 21189 1
+ 21822 59
= 21821 21823
all 21824
spec 80 8774 3030
spec 21825 583 21826
spec 21820 1 21827
subst 21759 21760 21262 21817 21828
refl 21756
law 21830
subst 21758 21751 21262 21829 21831
+ 1 21753
= 21754 21833
refl 21752
law 21835
subst 21834 55 1 12701 21836
subst 21755 21756 21263 21832 21837
* 21259 1
+ 55 21818
= 21839 21840
spec 21463 21255 21464
spec 21841 1 21842
subst 21750 21752 21263 21838 21843
= 21127 64
subst 21845 19395 21256 21496 21130
subst 21747 21748 21263 21844 21846
refl 21744
law 21848
subst 21746 19969 21263 21847 21849
+ 1 21127
= 21133 21851
= 21124 1
= 21124 5944
= 21123 1
= 21123 70
refl 21118
law 21857
subst 21856 19395 21256 21496 21858
subst 21855 21289 21146 21333 21859
refl 21119
law 21861
subst 21854 21118 21146 21860 21862
subst 21853 21173 21139 21211 21863
+ 21119 19969
refl 21865
law 21866
subst 21852 21119 21139 21864 21867
subst 21134 21744 21511 21850 21868
subst 21134 21511 21142 21743 21869
subst 21134 21142 21112 21510 21870
subst 21126 19969 17 21132 21871
subst 21117 21119 862 21122 21872
mp 21113 21114 21873
intro 21874
mp 21110 3030 21875
intro 21876
gen 21877
mp 21104 3030 21878
intro 21879
dne 21880
mp 21101 3030 21881
intro 21882
gen 21883
mp 815 21097 21884
intro 21885
dne 21886
mp 829 21091 21887
intro 21888
intro 21889
intro 21890
gen 21891
gen 21892
gen 21893
gen 21894
gen 21895
mp 839 21084 21896
intro 21897
* 1010 2332
+ 127 21899
= 21900 1
* 127 127
* 17 21902
* 1 21903
+ 17 2459
+ 5 21905
+ 21904 21906
+ 5997 21907
+ 8024 21908
+ 64 21909
* 5 2332
+ 21911 127
* 21912 434
+ 21913 17
= 1 21914
= 21914 1
+ 21904 21905
+ 5997 21917
+ 8024 21918
+ 64 21919
+ 21920 5
* 5 2454
* 142 142
* 127 21923
* 5 21924
+ 127 6050
+ 21925 21926
+ 8034 21927
+ 21922 21928
+ 8038 21929
+ 21930 17
= 21931 1
+ 21919 5
+ 64 21933
+ 21929 17
+ 8038 21935
+ 8038 1
= 21936 21937
= 21935 1
+ 21918 5
+ 8024 21940
+ 21928 17
+ 21922 21942
+ 21922 1
= 21943 21944
= 21942 1
+ 21917 5
+ 5997 21947
+ 21927 17
+ 8034 21949
+ 8034 1
= 21950 21951
= 21949 1
+ 21905 5
+ 21904 21954
+ 21926 17
+ 21925 21956
+ 21925 1
= 21957 21958
= 21956 1
+ 5 2459
+ 17 21961
+ 127 25
+ 17 128
= 21963 21964
spec 15737 5 15738
spec 21965 2459 21966
+ 2459 5
+ 17 21968
+ 6050 17
+ 127 21970
= 21971 128
+ 6050 1
+ 1 6050
= 21973 21974
spec 15 2459 3030
spec 21975 5 21976
refl 21969
law 21978
subst 21972 21968 21961 21977 21979
+ 21926 1
+ 127 21973
= 21981 21982
spec 15753 2459 15754
spec 21983 5 21984
subst 21960 21969 21962 21980 21985
subst 21960 21962 21906 21967 21986
refl 21955
law 21988
subst 21959 21954 21906 21987 21989
+ 21927 1
+ 21925 21981
= 21991 21992
* 583 583
* 142 21994
* 17 21995
+ 21996 5
+ 21997 1
+ 21996 8
= 21998 21999
all 22000
spec 23 21904 3030
spec 22001 21905 22002
spec 21993 5 22003
subst 21953 21955 21907 21990 22004
refl 21948
law 22006
subst 21952 21947 21907 22005 22007
+ 21928 1
+ 8034 21991
= 22009 22010
* 17 8774
+ 22012 5
+ 22013 1
+ 22012 8
= 22014 22015
all 22016
spec 23 5997 3030
spec 22017 21917 22018
spec 22011 5 22019
subst 21946 21948 21908 22008 22020
refl 21941
law 22022
subst 21945 21940 21908 22021 22023
+ 21929 1
+ 21922 22009
= 22025 22026
* 17 1141
+ 22028 5
+ 22029 1
+ 22028 8
= 22030 22031
all 22032
spec 23 8024 3030
spec 22033 21918 22034
spec 22027 5 22035
subst 21939 21941 21909 22024 22036
refl 21934
law 22038
subst 21938 21933 21909 22037 22039
+ 21930 1
+ 8038 22025
= 22041 22042
+ 21968 1
+ 2459 8
= 22044 22045
all 22046
spec 23 64 3030
spec 22047 21919 22048
spec 22043 5 22049
subst 21932 21934 21910 22040 22050
= 21914 42
= 21913 1
+ 5997 17
+ 64 22054
* 22055 15686
+ 8034 127
+ 8038 22057
* 22058 15729
= 22059 1
+ 64 8024
+ 22061 21918
+ 8038 21922
+ 22063 1
+ 8038 21944
= 22064 22065
spec 22047 8024 22048
spec 22066 21918 22067
* 64 15686
* 22054 15686
+ 22069 22070
* 8038 15729
* 22057 15729
+ 22072 22073
= 22074 1
+ 22061 22070
+ 22063 22073
= 22077 22064
= 22073 1
+ 5997 21904
+ 22080 21905
+ 8034 21925
+ 22082 1
+ 8034 21958
= 22083 22084
spec 22017 21904 22018
spec 22085 21905 22086
* 5997 15686
* 17 15686
+ 22088 22089
* 8034 15729
* 127 15729
+ 22091 22092
= 22093 1
+ 22080 22089
+ 22082 22092
= 22096 22083
= 22092 1
+ 8544 2459
* 127 51
+ 22100 6050
= 22101 21974
refl 22099
law 22103
subst 22102 8544 17 8545 22104
* 127 298
+ 22100 330
= 22106 22107
* 142 8
+ 2237 1245
= 22109 22110
all 22111
spec 74 17 3030
spec 22112 51 22113
spec 22108 127 22114
subst 22098 22099 21905 22105 22115
refl 22095
law 22117
subst 22097 22089 21905 22116 22118
+ 1 22092
= 22093 22120
= 22091 1
* 5997 51
* 5997 127
+ 22123 22124
* 8034 51
* 8034 142
+ 22126 22127
= 22128 1
+ 5997 22124
+ 8034 22127
= 22131 21951
= 22127 1
* 2459 127
* 1 22134
* 6050 142
* 5 22136
= 22137 59
spec 6087 127 6088
refl 22135
law 22140
subst 22138 22134 21903 22139 22141
* 8034 1
* 5 6085
= 22143 22144
spec 85 2459 6018
spec 22145 127 22146
subst 22133 22135 21904 22142 22147
refl 22130
law 22149
subst 22132 22124 21904 22148 22150
+ 1 22127
= 22128 22152
spec 53 5997 3030
refl 22125
law 22155
subst 22153 22123 5997 22154 22156
subst 22129 22130 22080 22151 22157
* 8034 298
+ 22126 22143
= 22159 22160
* 22012 8
* 22012 5
* 22012 1
+ 22163 22164
= 22162 22165
all 22166
spec 74 5997 3030
spec 22167 51 22168
spec 22161 127 22169
subst 22122 22125 22080 22158 22170
refl 22090
law 22172
subst 22121 22088 22080 22171 22173
subst 22094 22095 22081 22119 22174
* 22057 1
+ 22143 330
= 22176 22177
* 22013 1
+ 22164 59
= 22179 22180
all 22181
spec 80 5997 3030
spec 22182 17 22183
spec 22178 15686 22184
subst 22079 22090 22081 22175 22185
subst 22079 22081 21918 22087 22186
refl 22076
law 22188
subst 22078 22070 21918 22187 22189
+ 1 22073
= 22074 22191
= 22072 1
* 64 51
* 64 127
+ 22194 22195
* 8038 51
* 8038 142
+ 22197 22198
= 22199 1
+ 64 22195
+ 8038 22198
= 22202 21937
spec 8041 127 8042
refl 22201
law 22205
subst 22203 22195 8024 22204 22206
+ 1 22198
= 22199 22208
spec 53 64 3030
refl 22196
law 22211
subst 22209 22194 64 22210 22212
subst 22200 22201 22061 22207 22213
* 8038 298
+ 22197 8039
= 22215 22216
* 2459 8
* 2459 5
+ 22219 6049
= 22218 22220
all 22221
spec 74 64 3030
spec 22222 51 22223
spec 22217 127 22224
subst 22193 22196 22061 22214 22225
refl 22071
law 22227
subst 22192 22069 22061 22226 22228
subst 22075 22076 22062 22190 22229
* 22058 1
+ 8039 22176
= 22231 22232
* 21968 1
+ 6049 59
= 22234 22235
all 22236
spec 80 64 3030
spec 22237 22054 22238
spec 22233 15686 22239
subst 22060 22071 22062 22230 22240
subst 22060 22062 21920 22068 22241
* 22055 394
* 22058 434
= 22244 22231
= 434 1
spec 5945 51 5946
= 1 15741
= 15741 1
= 21474 208
refl 15709
law 22251
subst 22250 9507 127 9509 22252
addS 127 0
law 22254
subst 22249 15709 394 22253 22255
refl 15705
law 22257
subst 22248 15705 394 22256 22258
subst 22246 15705 15686 22247 22259
refl 22243
law 22261
subst 22245 394 15686 22260 22262
* 1 434
= 21913 22264
= 21912 1
+ 64 5997
+ 22267 17
+ 8038 8034
+ 22269 1
+ 8038 21951
= 22270 22271
spec 22047 5997 22048
spec 22272 17 22273
= 21912 11218
= 21911 1
* 1 21961
* 5 25
+ 8038 59
= 22278 22279
spec 73 5 21351
spec 22280 2459 22281
= 21911 59
= 2332 1
= 2332 42
refl 795
law 22286
subst 22285 707 2459 6009 22287
subst 22284 21968 21961 21977 22288
refl 798
law 22290
subst 22283 795 21961 22289 22291
subst 22276 22277 22267 22282 22292
refl 799
law 22294
subst 22275 798 22267 22293 22295
subst 22266 22268 22055 22274 22296
refl 800
law 22298
subst 22265 799 22055 22297 22299
subst 22053 22243 22056 22263 22300
subst 22053 22056 21920 22242 22301
refl 801
law 22303
subst 22052 800 21920 22302 22304
subst 21916 21921 21910 22051 22305
subst 21915 801 21910 22306 22304
+ 21904 21961
+ 5997 22308
+ 8024 22309
+ 64 22310
+ 17 22311
+ 17 6050
+ 21925 22313
+ 8034 22314
+ 21922 22315
+ 8038 22316
+ 127 22317
= 22318 1
+ 17 22310
+ 64 22320
+ 127 22316
+ 8038 22322
= 22323 21937
= 22322 1
+ 17 22309
+ 8024 22326
+ 127 22315
+ 21922 22328
= 22329 21944
= 22328 1
+ 17 22308
+ 5997 22332
+ 127 22314
+ 8034 22334
= 22335 21951
= 22334 1
+ 21904 21962
+ 127 22313
+ 21925 22339
= 22340 21958
refl 22338
law 22342
subst 22341 21962 21906 21967 22343
+ 127 21958
+ 21925 128
= 22345 22346
spec 15737 21904 15738
spec 22347 21961 22348
subst 22337 22338 21907 22344 22349
refl 22333
law 22351
subst 22336 22332 21907 22350 22352
+ 127 21951
+ 8034 128
= 22354 22355
spec 15737 5997 15738
spec 22356 22308 22357
subst 22331 22333 21908 22353 22358
refl 22327
law 22360
subst 22330 22326 21908 22359 22361
+ 127 21944
+ 21922 128
= 22363 22364
spec 15737 8024 15738
spec 22365 22309 22366
subst 22325 22327 21909 22362 22367
refl 22321
law 22369
subst 22324 22320 21909 22368 22370
+ 127 21937
+ 8038 128
= 22372 22373
spec 15737 64 15738
spec 22374 22310 22375
subst 22319 22321 21910 22371 22376
= 21900 128
= 21899 1
+ 1 1420
+ 51 22380
* 22381 21961
+ 5 6014
+ 51 22383
* 22384 22313
= 22385 1
+ 8024 22080
+ 64 22387
+ 21961 22388
+ 21922 22082
+ 8038 22390
+ 22313 22391
= 22392 1
+ 21904 2459
+ 5997 22394
+ 8024 22395
+ 64 22396
+ 5 22397
+ 21925 6050
+ 8034 22399
+ 21922 22400
+ 8038 22401
+ 17 22402
= 22403 1
+ 5 22396
+ 64 22405
+ 17 22401
+ 8038 22407
= 22408 21937
= 22407 1
+ 5 22395
+ 8024 22411
+ 17 22400
+ 21922 22413
= 22414 21944
= 22413 1
+ 5 22394
+ 5997 22417
+ 17 22399
+ 8034 22419
= 22420 21951
+ 17 21958
+ 21925 25
= 22422 22423
spec 21542 21904 21543
spec 22424 2459 22425
refl 22418
law 22427
subst 22421 22417 22308 22426 22428
+ 17 21951
+ 8034 25
= 22430 22431
spec 21542 5997 21543
spec 22432 22394 22433
subst 22416 22418 22309 22429 22434
refl 22412
law 22436
subst 22415 22411 22309 22435 22437
+ 17 21944
+ 21922 25
= 22439 22440
spec 21542 8024 21543
spec 22441 22395 22442
subst 22410 22412 22310 22438 22443
refl 22406
law 22445
subst 22409 22405 22310 22444 22446
+ 17 21937
+ 8038 25
= 22448 22449
spec 21542 64 21543
spec 22450 22396 22451
subst 22404 22406 22311 22447 22452
+ 2459 22388
+ 5 22454
+ 6050 22391
+ 17 22456
= 22457 25
= 22456 1
+ 2459 22387
+ 64 22460
+ 6050 22390
+ 8038 22462
= 22463 21937
= 22462 1
+ 2459 22080
+ 8024 22466
+ 6050 22082
+ 21922 22468
= 22469 21944
= 22468 1
+ 2459 21904
+ 5997 22472
+ 6050 21925
+ 8034 22474
= 22475 21951
spec 21975 21904 21976
refl 22473
law 22478
subst 22476 22472 22394 22477 22479
+ 6050 21951
+ 8034 21973
= 22481 22482
+ 8774 8
+ 8774 1
+ 5 22485
= 22484 22486
all 22487
spec 34 2459 3030
spec 22488 5997 22489
spec 22483 21904 22490
subst 22471 22473 22395 22480 22491
refl 22467
law 22493
subst 22470 22466 22395 22492 22494
+ 6050 21944
+ 21922 21973
= 22496 22497
spec 22488 8024 22489
spec 22498 22080 22499
subst 22465 22467 22396 22495 22500
refl 22461
law 22502
subst 22464 22460 22396 22501 22503
+ 6050 21937
+ 8038 21973
= 22505 22506
spec 22488 64 22489
spec 22507 22387 22508
subst 22459 22461 22397 22504 22509
refl 22455
law 22511
subst 22458 22454 22397 22510 22512
+ 22313 1
+ 17 21973
= 22514 22515
spec 21207 2459 21208
spec 22516 22388 22517
subst 22393 22455 22398 22513 22518
subst 22393 22398 22311 22453 22519
* 51 21961
* 22380 21961
+ 22521 22522
* 51 22313
* 22383 22313
+ 22524 22525
= 22526 1
+ 21961 22522
+ 22313 22525
= 22529 22514
= 22525 1
+ 8024 21904
+ 22267 22532
+ 21922 21925
+ 22269 22534
= 22535 1
+ 5997 22532
+ 64 22537
+ 8034 22534
+ 8038 22539
= 22540 21937
+ 8034 21944
+ 21922 21951
= 22542 22543
+ 22012 1
+ 5 22545
= 22015 22546
all 22547
spec 34 5997 3030
spec 22548 8024 22549
spec 22544 21904 22550
refl 22538
law 22552
subst 22541 22537 22387 22551 22553
spec 22272 22532 22273
subst 22536 22538 22388 22554 22555
* 1420 21961
+ 22277 22557
* 5 22313
* 6014 22313
+ 22559 22560
= 22561 1
+ 22267 22557
+ 22269 22560
= 22564 22270
= 22560 1
* 1420 5
* 1420 2459
+ 22567 22568
* 6014 17
* 6014 6050
+ 22570 22571
= 22572 1
+ 8024 22568
+ 21922 22571
= 22575 21944
= 22571 1
* 127 2459
* 1 22578
* 142 6050
* 5 22580
= 22581 59
= 22580 1
* 707 127
* 2331 142
= 22585 6006
refl 22584
law 22587
subst 22586 707 2459 6009 22588
= 1 22585
* 142 330
= 8971 22591
spec 6035 17 6036
spec 22592 127 22593
subst 22590 22584 22578 22594 22588
subst 22583 22584 22134 22589 22595
subst 22583 22134 21903 22139 22596
refl 22579
law 22598
subst 22582 22578 21903 22597 22599
spec 6017 2459 6019
subst 22577 22579 21904 22600 22601
refl 22574
law 22603
subst 22576 22568 21904 22602 22604
+ 1 22571
= 22572 22606
= 22570 1
* 5 161
= 22609 59
refl 6863
law 22611
subst 22610 163 6000 14890 22612
spec 6017 5 6019
subst 22608 6863 8024 22613 22614
refl 22569
law 22616
subst 22607 22567 8024 22615 22617
subst 22573 22574 22532 22605 22618
* 6014 25
+ 22570 6015
= 22620 22621
* 2449 8
* 2449 5
* 2449 1
+ 22624 22625
= 22623 22626
all 22627
spec 74 1420 3030
spec 22628 5 22629
spec 22622 2459 22630
subst 22566 22569 22532 22619 22631
refl 22563
law 22633
subst 22565 22557 22532 22632 22634
+ 1 22560
= 22561 22636
refl 22558
law 22638
subst 22637 22277 22267 22282 22639
subst 22562 22563 22533 22635 22640
* 22383 1
+ 59 6015
= 22642 22643
spec 79 1420 21377
spec 22644 21961 22645
subst 22531 22558 22533 22641 22646
subst 22531 22533 22388 22556 22647
refl 22528
law 22649
subst 22530 22522 22388 22648 22650
+ 1 22525
= 22526 22652
= 22524 1
* 51 2459
+ 549 22655
* 51 6050
+ 4217 22657
= 22658 1
+ 5 22655
+ 17 22657
= 22661 25
spec 56 2459 3030
refl 22660
law 22664
subst 22662 22655 2459 22663 22665
+ 1 22657
= 22658 22667
refl 22656
law 22669
subst 22668 549 5 4202 22670
subst 22659 22660 21961 22666 22671
* 51 25
+ 4217 55
= 22673 22674
* 51 8
+ 549 55
= 22676 22677
all 22678
spec 74 51 3030
spec 22679 5 22680
spec 22675 2459 22681
subst 22654 22656 21961 22672 22682
refl 22523
law 22684
subst 22653 22521 21961 22683 22685
subst 22527 22528 22389 22651 22686
* 22384 1
+ 55 22642
= 22688 22689
spec 21463 22380 21464
spec 22690 21961 22691
subst 22386 22523 22389 22687 22692
subst 22386 22389 22311 22520 22693
* 22381 795
* 22384 2332
= 22696 22688
refl 22695
law 22698
subst 22697 795 21961 22289 22699
* 1 2332
= 21899 22701
= 1010 1
+ 22380 51
+ 22383 51
= 22705 1
+ 51 1420
+ 1 22707
+ 5 298
+ 51 8
= 22709 22710
spec 34 1 3030
spec 33 51 22712
spec 22711 1420 22713
+ 1420 51
+ 1 22715
+ 6014 51
+ 5 22717
= 22718 8
+ 6014 1
+ 1 6014
= 22720 22721
spec 15 1420 3030
spec 22722 51 22723
refl 22716
law 22725
subst 22719 22715 22707 22724 22726
+ 22383 1
+ 5 22720
= 22728 22729
spec 22 1420 21249
spec 22730 51 22731
subst 22706 22716 22708 22727 22732
subst 22706 22708 22381 22714 22733
s 22380
= 1 22705
+ 22380 0
s 22737
+ 22383 0
s 22739
= 22740 208
add0 22380
law 22742
refl 22738
law 22744
subst 22741 22737 22380 22743 22745
addS 22380 0
law 22747
subst 22706 22738 22735 22746 22748
refl 22704
law 22750
subst 22736 22704 22735 22749 22751
= 1010 208
= 913 1
* 15686 1
* 15729 5
= 22756 1
+ 55 330
+ 549 2237
= 22759 1
+ 1 330
+ 5 2237
= 22762 8
refl 22761
law 22764
subst 22763 330 1420 6024 22765
+ 1 2237
= 22759 22767
refl 22758
law 22769
subst 22768 55 1 12701 22770
subst 22760 22761 22380 22766 22771
* 15729 1
+ 55 1245
= 22773 22774
spec 21463 127 21464
spec 22775 1 22776
subst 22757 22758 22380 22772 22777
= 913 64
refl 663
law 22780
subst 22779 394 15686 22260 22781
subst 22754 22755 22380 22778 22782
refl 794
law 22784
subst 22753 663 22380 22783 22785
subst 22703 22735 22704 22752 22786
subst 22703 22704 22381 22734 22787
refl 796
law 22789
subst 22702 794 22381 22788 22790
subst 22379 22695 22382 22700 22791
subst 22379 22382 22311 22694 22792
refl 797
law 22794
subst 22378 796 22311 22793 22795
subst 21901 22312 21910 22377 22796
subst 21901 21910 801 22307 22797
gen 22798
gen 22799
gen 22800
gen 22801
mp 806 21898 22802
intro 22803
imp 773 20687
all 22805
imp 22806 89
all 22807
imp 22808 89
imp 219 22809
all 22810
spec 22810 1 3030
mp 107 22812 17323
intro 22813
imp 662 20687
all 22815
imp 22816 89
all 22817
imp 22818 89
imp 317 22819
imp 22810 22820
all 22821
imp 3825 784
all 22823
imp 22824 89
all 22825
imp 22826 89
imp 112 22827
ind 22810
s 10030
* 22830 1
* 569 0
s 22832
= 22831 22833
imp 22834 89
all 22835
imp 22836 89
imp 3825 22837
all 22838
spec 22825 0 3030
mp 22839 22840 3853
intro 22841
intro 22842
mp 22828 22829 22843
spec 19928 5 19929
mp 117 22845 19931
mp 317 22846 3030
mp 219 3030 22847
* 19422 17
s 22849
= 20697 22850
imp 22851 89
all 22852
imp 22853 89
imp 9109 22854
all 22855
imp 22856 89
all 22857
imp 22858 89
* 738 5
= 22860 20883
imp 22861 89
all 22862
imp 22863 89
imp 22864 89
all 22865
* 864 5
= 22867 20894
imp 22868 89
all 22869
imp 22870 89
imp 22871 89
all 22872
imp 22873 89
imp 2299 22874
imp 20830 22875
imp 19420 22876
imp 9167 22877
imp 10021 2822
imp 302 22879
all 22880
* 1029 5
s 20919
= 22882 22883
imp 22884 89
all 22885
imp 22886 89
imp 22887 89
all 22888
imp 22889 89
imp 317 22890
imp 9096 22891
imp 22881 22892
imp 9196 22893
all 22894
imp 722 2541
imp 302 22896
all 22897
* 1062 5
* 18710 1
s 22900
= 22899 22901
imp 22902 89
all 22903
imp 22904 89
imp 22905 89
all 22906
imp 22907 89
imp 317 22908
imp 733 22909
imp 22898 22910
imp 7726 22911
all 22912
all 22913
spec 754 127 3030
spec 22914 17 22915
spec 22895 17 22916
spec 22878 5 22917
mp 718 22918 3030
mp 729 22919 3030
spec 107 17 3030
mp 8995 22920 22921
mp 1084 22922 3030
* 21024 17
s 22924
= 21052 22925
imp 22926 89
all 22927
imp 22928 89
imp 12178 22929
all 22930
imp 22931 89
all 22932
imp 22933 89
= 7 1133
imp 22935 89
all 22936
imp 22937 89
* 19679 1
* 19710 17
s 22940
= 22939 22941
imp 22942 89
all 22943
imp 22944 89
imp 22938 22945
all 22946
imp 22947 89
all 22948
imp 22949 89
* 142 22925
+ 22951 17
* 21024 22952
s 22953
= 21052 22954
imp 22955 89
all 22956
imp 22957 89
imp 12178 22958
all 22959
* 17 20883
+ 22961 1
spec 22948 22962 3030
* 1062 1
= 22964 5
imp 22965 89
all 22966
imp 22967 89
s 21127
* 20746 22969
* 127 22969
+ 22971 5
* 19422 22972
s 22973
= 1 22954
* 21024 1
s 22976
* 142 22977
+ 22978 1
* 21024 22979
s 22980
* 21026 22977
= 22981 22982
* 19710 1
s 22984
* 5 22985
+ 22986 1
* 19710 22987
s 22988
* 19710 5
s 22990
* 22991 22985
= 22989 22992
all 22993
spec 765 19422 3030
spec 22994 127 22995
spec 22983 5 22996
refl 22974
law 22998
subst 22975 22974 22970 22997 22999
imp 2000 89
* 21026 22925
= 21052 23002
imp 23003 89
all 23004
imp 23005 89
* 19710 583
s 23007
= 22964 23008
imp 23009 89
all 23010
imp 23011 89
* 23008 5
= 22964 23013
imp 23014 89
all 23015
imp 23016 89
imp 23012 23017
= 20976 17
imp 23019 89
all 23020
imp 23021 89
= 20976 69
imp 23023 89
all 23024
imp 23025 89
imp 23022 23026
all 23027
* 208 862
s 23029
spec 639 23030 3030
spec 23028 20746 23031
spec 23018 22969 23032
= 22939 23008
imp 23034 89
all 23035
imp 23036 89
imp 4195 23037
spec 23038 1 3030
spec 225 1 3030
spec 224 142 23040
spec 246 142 9110
mp 12178 23042 3030
mp 13499 23041 23043
mp 23001 23044 3030
mp 2340 23039 23045
mp 21056 23033 23046
mp 23006 3030 23047
intro 23048
* 19710 127
s 23050
* 23008 23051
= 22939 23052
imp 23053 89
all 23054
imp 23055 89
subst 261 1 142 3030 3133
* 1133 1034
s 23058
* 23059 1
= 23060 5
imp 23061 89
all 23062
imp 23063 89
* 22969 20746
= 1 23002
* 21026 1
* 1 21026
= 23067 23068
spec 66 20746 3030
spec 23069 22969 23070
refl 22970
law 23072
subst 23066 22970 23065 23071 23073
* 18680 1
= 23075 22925
imp 23076 89
all 23077
imp 23078 89
= 23060 23051
imp 23080 89
all 23081
imp 23082 89
* 23051 5
= 23060 23084
imp 23085 89
all 23086
imp 23087 89
imp 23083 23088
* 1625 1067
s 23090
* 23091 1
= 23092 17
imp 23093 89
all 23094
imp 23095 89
= 23092 69
imp 23097 89
all 23098
imp 23099 89
imp 23096 23100
all 23101
spec 639 18651 3030
spec 23102 22969 23103
spec 23089 20746 23104
* 18651 17
= 23106 22969
spec 23077 17 3030
mp 23107 23108 3030
intro 23109
mp 23079 23105 23110
subst 23064 23065 22970 23074 23111
subst 23056 142 1 23057 23112
mp 23006 3030 23113
intro 23114
mp 23001 23049 23115
intro 23116
dne 23117
subst 22968 22970 22974 23000 23118
intro 23119
gen 23120
mp 22960 22963 23121
intro 23122
mp 22950 3030 23123
intro 23124
gen 23125
mp 22863 3030 23126
intro 23127
dne 23128
mp 22934 3030 23129
intro 23130
gen 23131
mp 22866 22923 23132
intro 23133
dne 23134
mp 22859 3030 23135
intro 23136
gen 23137
mp 22808 22848 23138
intro 23139
dne 23140
intro 23141
intro 23142
gen 23143
mp 22822 22844 23144
mp 22811 22814 23145
intro 23146
intro 23147
gen 23148
gen 23149
mp 793 22804 23150
intro 23151
s 163
* 17 23153
+ 23154 5
* 127 23155
s 23156
= 23157 1
* 5 470
* 1 23159
+ 1707 8038
+ 23160 23161
+ 51 23162
s 707
* 23164 23153
= 1 23165
= 23165 1
+ 51 8038
+ 51 1707
* 23168 23169
+ 51 2459
+ 51 6000
* 23171 23172
= 23173 1
+ 23160 8038
+ 23169 23175
* 5 21903
+ 23177 2459
+ 23172 23178
= 23179 1
+ 1707 23175
+ 51 23181
+ 6000 23178
+ 51 23183
= 23184 298
+ 23177 1
+ 6000 23186
+ 6000 1
+ 23177 23188
= 23187 23189
+ 2454 8
+ 2454 1
+ 5 23192
= 23191 23193
all 23194
spec 34 1707 3030
spec 23195 23160 23196
spec 23190 8038 23197
refl 23182
law 23199
subst 23185 23181 23162 23198 23200
+ 23172 1
+ 51 23188
= 23202 23203
+ 21459 1
= 23205 22710
all 23206
spec 23 51 3030
spec 23207 1707 23208
spec 23204 23175 23209
subst 23180 23182 23163 23201 23210
* 51 23169
* 8038 23169
+ 23212 23213
* 51 23172
* 2459 23172
+ 23215 23216
= 23217 1
+ 23169 23213
+ 23172 23216
= 23220 23202
= 23216 1
+ 8038 23160
+ 2459 1
+ 1 2459
= 23224 23225
spec 15 8038 3030
spec 23226 23160 23227
* 8038 1707
+ 22197 23229
* 2459 51
* 2459 6000
+ 23231 23232
= 23233 1
+ 8038 23229
+ 2459 23232
= 23236 23224
= 23232 1
* 1 470
* 5 23239
* 5 21902
* 17 23241
= 23242 1
* 64 470
spec 8041 470 8042
* 59 470
* 69 21902
* 1 21902
= 23247 23248
refl 23246
law 23250
subst 23249 59 64 8050 23251
= 1 23247
spec 84 470 8057
subst 23253 23246 23240 23254 23251
subst 23243 23246 23244 23252 23255
subst 23243 23244 23160 23245 23256
* 17 1707
* 5 23258
* 127 6000
* 17 23260
= 23261 70
= 23260 1
* 1707 17
spec 6059 17 6060
* 70 17
* 163 127
= 23267 1420
refl 23266
law 23269
subst 23268 70 1707 6045 23270
= 1 23267
spec 6071 17 6074
subst 23272 23266 23258 23273 23270
subst 23263 23266 23264 23271 23274
subst 23263 23264 23239 23265 23275
refl 23259
law 23277
subst 23262 23258 23239 23276 23278
spec 10943 1707 10944
subst 23238 23259 23240 23279 23280
subst 23238 23240 23160 23257 23281
refl 23235
law 23283
subst 23237 23229 23160 23282 23284
+ 1 23232
= 23233 23286
spec 53 8038 3030
refl 23230
law 23289
subst 23287 22197 8038 23288 23290
subst 23234 23235 23223 23285 23291
* 2459 298
+ 23231 6049
= 23293 23294
* 6050 8
+ 6051 6085
= 23296 23297
all 23298
spec 74 8038 3030
spec 23299 51 23300
spec 23295 1707 23301
subst 23222 23230 23223 23292 23302
subst 23222 23223 23175 23228 23303
refl 23219
law 23305
subst 23221 23213 23175 23304 23306
+ 1 23216
= 23217 23308
= 23215 1
* 51 1707
+ 350 23311
* 51 6000
+ 350 23313
= 23314 1
+ 51 23311
+ 51 23313
= 23317 298
spec 56 1707 3030
refl 23316
law 23320
subst 23318 23311 1707 23319 23321
+ 1 23313
= 23314 23323
spec 56 51 3030
refl 23312
law 23326
subst 23324 350 51 23325 23327
subst 23315 23316 23169 23322 23328
* 51 298
+ 350 55
= 23330 23331
spec 22679 51 22680
spec 23332 1707 23333
subst 23310 23312 23169 23329 23334
refl 23214
law 23336
subst 23309 23212 23169 23335 23337
subst 23218 23219 23176 23307 23338
* 23171 1
+ 55 6049
= 23340 23341
spec 21463 8038 21464
spec 23342 23169 23343
subst 23174 23214 23176 23339 23344
subst 23174 23176 23163 23211 23345
* 23168 756
* 23171 23153
= 23348 23340
= 23153 1
+ 1707 51
+ 1 6000
= 23188 23352
spec 15 1707 3030
spec 23353 51 23354
s 1707
+ 6000 51
= 1 23357
= 23357 1
+ 1707 0
s 23360
+ 6000 0
s 23362
= 23363 208
add0 1707
law 23365
refl 23361
law 23367
subst 23364 23360 1707 23366 23368
addS 1707 0
law 23370
subst 23359 23361 23356 23369 23371
refl 23351
law 23373
subst 23358 23351 23356 23372 23374
= 23153 208
refl 756
law 23377
subst 23376 70 1707 6045 23378
subst 23350 23356 23351 23375 23379
subst 23350 23351 23169 23355 23380
refl 23347
law 23382
subst 23349 756 23169 23381 23383
* 1 23153
= 23165 23385
= 23164 1
+ 8038 51
spec 23226 51 23227
s 8038
+ 2459 51
= 1 23391
= 23391 1
+ 8038 0
s 23394
+ 2459 0
s 23396
= 23397 208
add0 8038
law 23399
refl 23395
law 23401
subst 23398 23394 8038 23400 23402
addS 8038 0
law 23404
subst 23393 23395 23390 23403 23405
refl 23388
law 23407
subst 23392 23388 23390 23406 23408
= 23164 208
refl 761
law 23411
subst 23410 69 8038 8518 23412
subst 23387 23390 23388 23409 23413
subst 23387 23388 23168 23389 23414
refl 762
law 23416
subst 23386 761 23168 23415 23417
subst 23167 23347 23170 23384 23418
subst 23167 23170 23163 23346 23419
subst 23166 762 23163 23420 23417
+ 23162 51
+ 6000 2459
+ 23177 23423
+ 23424 51
= 23425 1
+ 51 23161
+ 23160 23427
+ 23177 298
+ 51 23186
= 23429 23430
* 17 21924
+ 23432 8
+ 23432 1
+ 5 23434
= 23433 23435
all 23436
spec 34 23160 3030
spec 23437 51 23438
spec 23431 23161 23439
+ 23161 51
+ 23160 23441
+ 23423 51
+ 23177 23443
= 23444 23186
= 23443 1
+ 1707 23168
+ 6000 298
= 23448 23203
spec 23195 51 23196
spec 23449 8038 23450
+ 1707 23388
+ 6000 23391
= 23453 23188
refl 23452
law 23455
subst 23454 23388 23168 23389 23456
+ 23423 1
+ 6000 23224
= 23458 23459
+ 2454 5
+ 23461 1
= 23462 23191
all 23463
spec 23 1707 3030
spec 23464 8038 23465
spec 23460 51 23466
subst 23446 23452 23447 23457 23467
subst 23446 23447 23427 23451 23468
refl 23442
law 23470
subst 23445 23441 23427 23469 23471
+ 23424 1
+ 23177 23458
= 23473 23474
+ 23432 5
+ 23476 1
= 23477 23433
all 23478
spec 23 23160 3030
spec 23479 23161 23480
spec 23475 51 23481
subst 23426 23442 23428 23472 23482
subst 23426 23428 23163 23440 23483
s 23162
= 1 23425
+ 23162 0
s 23487
+ 23424 0
s 23489
= 23490 208
add0 23162
law 23492
refl 23488
law 23494
subst 23491 23487 23162 23493 23495
addS 23162 0
law 23497
subst 23426 23488 23485 23496 23498
refl 23422
law 23500
subst 23486 23422 23485 23499 23501
= 23157 208
= 23156 1
* 1 8038
+ 23505 5
+ 1 23506
* 17 23507
+ 8030 17
+ 5 23509
* 127 23510
= 23511 1
* 17 23506
+ 70 23513
* 127 23509
+ 163 23515
= 23516 1
+ 1707 23513
+ 6000 23515
= 23519 23188
= 23515 1
* 17 23505
+ 23522 69
* 127 8030
+ 23524 707
= 23525 1
+ 23160 69
+ 23177 707
= 23528 23186
refl 23527
law 23530
subst 23529 69 8038 8518 23531
+ 1 707
= 23525 23533
= 23524 1
* 17 8038
* 1 23536
* 5 22578
= 23538 59
= 22578 1
* 8038 17
spec 10943 17 10944
* 69 17
= 22584 1420
refl 23543
law 23545
subst 23544 69 8038 8518 23546
= 1 22584
spec 10953 17 10954
subst 23548 23543 23536 23549 23546
subst 23540 23543 23541 23547 23550
subst 23540 23541 23159 23542 23551
refl 23537
law 23553
subst 23539 23536 23159 23552 23554
* 1707 8038
spec 6059 8038 6060
* 70 8038
* 163 2459
= 23559 5997
refl 23558
law 23561
subst 23560 70 1707 6045 23562
= 1 23559
spec 6071 8038 6074
subst 23564 23558 23522 23565 23562
subst 23535 23558 23556 23563 23566
subst 23535 23556 23537 23557 23567
subst 23535 23537 23160 23555 23568
refl 23523
law 23570
subst 23534 23522 23160 23569 23571
subst 23526 23527 23175 23532 23572
+ 8030 1
* 127 23574
+ 23524 330
= 23575 23576
spec 22112 23505 22113
spec 23577 5 23578
subst 23521 23523 23175 23573 23579
refl 23518
law 23581
subst 23520 23513 23175 23580 23582
+ 1 23515
= 23516 23584
refl 23514
law 23586
subst 23585 70 1707 6045 23587
subst 23517 23518 23181 23583 23588
spec 22112 1 22113
spec 21314 23506 23590
subst 23512 23514 23181 23589 23591
subst 23512 23181 23162 23198 23592
= 23156 330
= 23155 1
+ 23506 1
+ 23509 5
= 23597 1
+ 23505 13
+ 8030 8
+ 5 23574
= 23600 23601
* 17 6050
+ 23603 8
+ 23603 1
+ 5 23605
= 23604 23606
all 23607
spec 34 23505 3030
spec 23608 1 23609
spec 23602 5 23610
+ 23505 8
+ 8030 18
= 23613 23574
refl 23612
law 23615
subst 23614 8 13 11653 23616
+ 23509 1
+ 8030 25
= 23618 23619
+ 23603 5
+ 23621 1
= 23622 23604
all 23623
spec 23 23505 3030
spec 23624 5 23625
spec 23620 1 23626
subst 23598 23612 23599 23617 23627
subst 23598 23599 23507 23611 23628
= 23155 13
= 23154 1
* 5 23169
* 17 23172
= 23633 1
+ 5 23505
spec 9626 23505 9627
* 5 1707
+ 21299 23637
* 17 6000
+ 8544 23639
= 23640 1
+ 5 23637
+ 17 23639
= 23643 25
= 23639 1
* 64 17
spec 8041 17 8042
* 59 17
* 69 127
= 23649 1420
refl 23648
law 23651
subst 23650 59 64 8050 23652
= 1 23649
spec 84 17 8057
subst 23654 23648 23637 23655 23652
subst 23645 23648 23646 23653 23656
subst 23645 23646 23505 23647 23657
refl 23642
law 23659
subst 23644 23637 23505 23658 23660
+ 1 23639
= 23640 23662
refl 23638
law 23664
subst 23663 21299 5 15422 23665
subst 23641 23642 23635 23661 23666
spec 21330 1707 21331
subst 23634 23638 23635 23667 23668
subst 23634 23635 23506 23636 23669
= 23154 70
refl 757
law 23672
subst 23671 756 23169 23381 23673
subst 23631 23632 23506 23670 23674
refl 758
law 23676
subst 23630 757 23506 23675 23677
subst 23595 23596 23507 23629 23678
refl 759
law 23680
subst 23594 758 23507 23679 23681
subst 23504 23508 23162 23593 23682
refl 760
law 23684
subst 23503 759 23162 23683 23685
subst 23158 23485 23422 23502 23686
subst 23158 23422 23163 23484 23687
subst 23158 23163 762 23421 23688
gen 23689
gen 23690
gen 23691
mp 766 23152 23692
intro 23693
* 18035 5
* 18651 1
s 23696
= 23695 23697
imp 23698 89
all 23699
imp 23700 89
imp 23701 89
all 23702
imp 23703 89
= 58 583
imp 23705 89
all 23706
spec 19419 208 3030
spec 623 1 3030
mp 623 23708 23709
= 128 142
imp 23711 89
all 23712
imp 23713 89
spec 9117 127 9118
+ 208 5
= 23716 17
spec 771 5 3030
+ 6 17
= 23719 1
+ 51 13
+ 183 5
= 1 23722
= 23722 1
+ 15684 5
= 23725 1
+ 51 18
= 23727 298
refl 22710
law 23729
subst 23728 8 13 11653 23730
+ 15684 1
+ 51 25
= 23732 23733
spec 23207 5 23208
spec 23734 1 23735
subst 23726 22710 23721 23731 23736
= 23722 13
= 183 1
spec 9626 51 9627
= 1 15703
= 15703 1
= 15708 208
refl 17238
law 23744
subst 23743 10727 5 10729 23745
addS 5 0
law 23747
subst 23742 17238 6 23746 23748
refl 17233
law 23750
subst 23741 17233 6 23749 23751
subst 23739 17233 21459 23740 23752
refl 7
law 23754
subst 23738 6 21459 23753 23755
subst 23724 23205 23721 23737 23756
subst 23723 7 23721 23757 23755
+ 298 5
spec 23207 1 23208
spec 23206 5 23760
= 23719 42
refl 23716
law 23763
subst 23762 208 298 17258 23764
subst 23720 23759 23721 23761 23765
subst 23720 23721 7 23758 23766
subst 23720 7 17 3030 23767
mp 23717 23718 23768
intro 23769
mp 773 23715 23770
mp 23714 23771 3030
mp 2299 23710 23772
* 19561 5
s 23075
= 23774 23775
imp 23776 89
all 23777
imp 23778 89
imp 23779 89
all 23780
imp 23781 89
* 18035 1
* 18034 18034
* 18034 23784
s 23785
= 23783 23786
imp 23787 89
all 23788
= 298 18034
imp 23790 89
all 23791
imp 23792 89
spec 705 734 3030
= 298 913
imp 23795 89
all 23796
imp 23797 89
imp 302 23798
imp 9965 23799
spec 631 183 3030
spec 23800 583 23801
mp 9961 23802 20861
mp 9196 23803 3030
mp 23793 23794 23804
* 908 1034
s 23806
* 23807 5
s 23060
= 23808 23809
imp 23810 89
all 23811
imp 23812 89
imp 23813 89
all 23814
imp 23815 89
* 434 17
* 434 19560
* 23817 23818
+ 23819 5
* 19561 23820
= 23821 23775
imp 23822 89
all 23823
imp 23824 89
* 394 18034
* 3597 23826
+ 23827 1
spec 23814 23828 3030
* 18035 23828
* 18651 23827
s 23831
= 23830 23832
spec 23823 23827 3030
= 23821 1
* 18035 23827
+ 23836 23783
* 19561 23819
+ 23838 23774
= 23839 1
+ 23836 23786
* 19560 19560
* 19560 23842
s 23843
+ 23838 23844
= 23845 1
* 863 23827
s 23847
+ 23836 23848
* 18589 23819
s 23850
+ 23838 23851
= 23852 1
+ 18035 863
* 23854 23827
s 23855
+ 19561 18589
* 23857 23819
s 23858
* 1 23819
s 23860
= 23859 23861
= 1 18680
= 18680 1
+ 394 183
* 23865 862
s 23866
+ 434 394
* 23868 869
s 23869
= 23870 1
+ 18034 863
s 23872
= 1 23857
+ 19561 1
+ 19560 1
s 23876
= 23875 23877
spec 11 18034 3030
spec 23878 863 23879
refl 23854
law 23881
subst 23874 23854 23873 23880 23882
= 23870 208
* 23868 1
+ 916 663
= 23885 23886
+ 908 5
* 23888 1
+ 20147 59
= 23889 23890
all 23891
spec 80 394 3030
spec 23892 183 23893
spec 23887 862 23894
refl 23867
law 23896
subst 23884 23866 23872 23895 23897
subst 23871 23873 23854 23883 23898
s 10820
= 18680 23900
+ 394 17
s 23902
= 1 23868
addS 394 17
law 23905
refl 23865
law 23907
subst 23904 23865 23903 23906 23908
= 908 208
+ 434 127
= 1 23911
refl 23902
law 23913
subst 23912 23902 142 3030 23914
refl 434
law 23916
subst 23910 142 23902 23915 23917
subst 21470 23903 23865 23909 23918
refl 18651
law 23920
subst 23901 434 23865 23919 23921
subst 23864 23867 23854 23899 23922
subst 23863 18651 23854 23923 23921
refl 23856
law 23925
subst 23862 23854 18651 23924 23926
+ 23836 23847
s 23928
+ 23838 23850
s 23930
= 23931 208
= 1 23858
* 23857 1
* 19561 1
* 18589 1
+ 23935 23936
= 23934 23937
+ 23807 5
* 23939 1
* 23807 1
+ 23941 59
= 23940 23942
all 23943
spec 80 18035 3030
spec 23944 863 23945
spec 23938 23827 23946
refl 23855
law 23948
subst 23933 23855 23928 23947 23949
refl 23929
law 23951
subst 23932 23928 23855 23950 23952
addS 23836 23847
law 23954
subst 23853 23929 23856 23953 23955
subst 23853 23856 23832 23927 23956
+ 23838 208
= 23845 23958
= 1 23850
= 23850 1
* 183 3597
* 862 23826
* 23962 23963
* 869 23818
* 1 23965
= 23966 23843
* 394 23817
= 1 23968
= 23968 1
* 394 10042
* 394 17
* 434 23972
= 23973 916
refl 23971
law 23975
subst 23974 10042 862 3030 23976
+ 8030 6000
+ 8038 23978
+ 5 23979
= 1 23973
= 23973 1
+ 5 8038
* 15686 23983
* 15729 21905
= 23985 1
+ 23983 23978
+ 21905 1
+ 17 23224
= 23988 23989
spec 21207 8038 21208
spec 23990 23978 23991
* 51 23983
* 127 23983
+ 23993 23994
* 51 21905
* 142 21905
+ 23996 23997
= 23998 1
+ 23983 23994
+ 21905 23997
= 24001 23988
= 23997 1
+ 6000 8030
+ 1 2454
= 23192 24005
spec 15 6000 3030
spec 24006 8030 24007
* 127 8038
+ 163 24009
* 142 2459
+ 161 24011
= 24012 1
+ 6000 24009
+ 2454 24011
= 24015 23192
= 24011 1
* 5 707
* 17 2331
= 24019 70
refl 24018
law 24021
subst 24020 707 2459 6009 24022
* 6000 17
spec 8070 17 8071
* 163 17
* 161 127
= 24027 1420
refl 24026
law 24029
subst 24028 163 6000 14890 24030
= 1 24027
spec 14896 17 14897
subst 24032 24026 24009 24033 24030
subst 24017 24026 24024 24031 24034
subst 24017 24024 24018 24025 24035
subst 24017 24018 8030 24023 24036
refl 24014
law 24038
subst 24016 24009 8030 24037 24039
+ 1 24011
= 24012 24041
refl 24010
law 24043
subst 24042 163 6000 14890 24044
subst 24013 24014 24004 24040 24045
* 142 25
+ 161 1245
= 24047 24048
* 583 8
+ 2205 1612
= 24050 24051
all 24052
spec 74 127 3030
spec 24053 5 24054
spec 24049 8038 24055
subst 24003 24010 24004 24046 24056
subst 24003 24004 23978 24008 24057
refl 24000
law 24059
subst 24002 23994 23978 24058 24060
+ 1 23997
= 23998 24062
= 23996 1
* 51 8038
+ 549 24065
+ 4217 22655
= 24067 1
+ 5 24065
+ 17 22655
= 24070 25
spec 56 8038 3030
refl 24069
law 24073
subst 24071 24065 8038 24072 24074
+ 1 22655
= 24067 24076
refl 24066
law 24078
subst 24077 549 5 4202 24079
subst 24068 24069 23983 24075 24080
spec 22675 8038 22681
subst 24064 24066 23983 24081 24082
refl 23995
law 24084
subst 24063 23993 23983 24083 24085
subst 23999 24000 23987 24061 24086
spec 22775 23983 22776
subst 23986 23995 23987 24087 24088
subst 23986 23987 23980 23992 24089
* 15686 10042
* 15729 23972
= 24092 22773
= 23972 1
* 15684 5
* 15686 17
= 24096 1
+ 549 69
+ 4217 707
= 24099 1
+ 5 69
+ 17 707
= 24102 25
refl 24101
law 24104
subst 24103 69 8038 8518 24105
= 24099 23533
refl 24098
law 24108
subst 24107 549 5 4202 24109
subst 24100 24101 23983 24106 24110
= 22755 22758
spec 21463 17 21464
spec 24112 5 24113
subst 24097 24098 23983 24111 24114
= 23972 1707
refl 10042
law 24117
subst 24116 183 15684 15720 24118
subst 24094 24095 23983 24115 24119
refl 24091
law 24121
subst 24093 10042 23983 24120 24122
* 1 23972
= 23973 24124
subst 24125 394 15686 22260 23976
subst 23982 24091 23984 24123 24126
subst 23982 23984 23980 24090 24127
subst 23981 23971 23980 24128 23976
+ 5 6000
* 15684 24130
+ 17 2454
* 15686 24132
= 24133 1
+ 8038 8030
+ 24130 24135
+ 2459 23603
+ 24132 24137
= 24138 1
+ 6000 24135
+ 5 24140
+ 2454 24137
+ 17 24142
= 24143 25
= 24142 1
+ 8038 24004
+ 2454 23603
+ 2459 24147
= 24148 23224
refl 24146
law 24150
subst 24149 24004 23978 24008 24151
+ 2454 23224
+ 2459 23192
= 24153 24154
+ 1141 8
+ 1141 1
+ 5 24157
= 24156 24158
all 24159
spec 34 6000 3030
spec 24160 8038 24161
spec 24155 8030 24162
subst 24145 24146 23979 24152 24163
refl 24141
law 24165
subst 24144 24140 23979 24164 24166
+ 24132 1
+ 17 23192
= 24168 24169
spec 21207 6000 21208
spec 24170 24135 24171
subst 24139 24141 23980 24167 24172
* 51 24130
* 17 24130
+ 24174 24175
* 51 24132
* 127 24132
+ 24177 24178
= 24179 1
+ 24130 24175
+ 24132 24178
= 24182 24168
= 24178 1
+ 69 23639
* 127 2454
+ 707 24186
= 24187 1
+ 8038 23639
+ 2459 24186
= 24190 23224
= 24186 1
* 8038 127
spec 10943 127 10944
* 707 142
= 24195 6006
refl 23649
law 24197
subst 24196 69 8038 8518 24198
= 1 24195
spec 10953 127 10954
subst 24200 23649 23639 24201 24198
subst 24192 23649 24193 24199 24202
subst 24192 24193 8030 24194 24203
refl 24189
law 24205
subst 24191 23639 8030 24204 24206
+ 1 24186
= 24187 24208
refl 24185
law 24210
subst 24209 69 8038 8518 24211
subst 24188 24189 24135 24207 24212
* 127 25
+ 707 330
= 24214 24215
spec 22112 5 22113
spec 24216 6000 24217
subst 24184 24185 24135 24213 24218
refl 24181
law 24220
subst 24183 24175 24135 24219 24221
+ 1 24178
= 24179 24223
= 24177 1
+ 549 23313
* 51 2454
+ 4217 24227
= 24228 1
+ 5 23313
+ 17 24227
= 24231 25
spec 56 6000 3030
refl 24230
law 24234
subst 24232 23313 6000 24233 24235
+ 1 24227
= 24228 24237
refl 24226
law 24239
subst 24238 549 5 4202 24240
subst 24229 24230 24130 24236 24241
spec 22675 6000 22681
subst 24225 24226 24130 24242 24243
refl 24176
law 24245
subst 24224 24174 24130 24244 24246
subst 24180 24181 24136 24222 24247
spec 24112 24130 24113
subst 24134 24176 24136 24248 24249
subst 24134 24136 23980 24173 24250
* 15684 3597
* 15686 23817
= 24253 22755
= 23817 1
* 15686 5
* 15729 17
= 24257 1
+ 549 163
+ 4217 161
= 24260 1
+ 5 163
+ 17 161
= 24263 25
refl 24262
law 24265
subst 24264 163 6000 14890 24266
+ 1 161
= 24260 24268
refl 24259
law 24270
subst 24269 549 5 4202 24271
subst 24261 24262 24130 24267 24272
spec 22775 5 22776
subst 24258 24259 24130 24273 24274
= 23817 1707
refl 3597
law 24277
subst 24276 394 15686 22260 24278
subst 24255 24256 24130 24275 24279
refl 24252
law 24281
subst 24254 3597 24130 24280 24282
* 1 23817
= 23968 24284
refl 23962
law 24286
subst 24285 183 15684 15720 24287
subst 23970 24252 24131 24283 24288
subst 23970 24131 23980 24251 24289
subst 23970 23980 23971 24129 24290
subst 23970 23971 18034 23977 24291
subst 23969 23962 18034 24292 24287
* 19560 1
= 24294 23843
= 1 23965
= 23965 1
* 862 394
* 24298 18034
* 869 434
* 24300 19560
* 1 19560
= 24301 24302
spec 10821 394 10822
refl 24299
law 24305
subst 24303 24298 18034 24304 24306
= 1 24301
* 24300 1
* 869 916
= 24309 24310
spec 10848 394 10849
spec 24311 18034 24312
subst 24308 24299 23963 24313 24306
subst 24297 24299 23784 24307 24314
refl 23963
law 24316
subst 24296 23963 23784 24315 24317
refl 23785
law 24319
subst 24295 23784 23963 24318 24320
subst 23967 18034 23962 24293 24321
* 23817 1
* 18589 24323
* 23968 2596
= 24324 24325
* 18635 59
* 913 3202
= 24327 24328
all 24329
* 16325 59
* 1206 70
= 24331 24332
all 24333
all 24334
spec 713 183 3030
spec 24335 862 24336
spec 24330 3597 24337
spec 24326 23826 24338
subst 23961 23964 23785 24322 24339
refl 23847
law 24341
subst 23960 23847 23785 24340 24342
refl 23841
law 24344
subst 23959 23785 23847 24343 24345
subst 23846 23849 23832 23957 24346
+ 23838 1
= 23839 24348
refl 23837
law 24350
subst 24349 23783 23786 3030 24351
subst 23840 23841 23832 24347 24352
+ 23819 1
* 19561 24354
+ 23838 23935
= 24355 24356
* 23807 8
+ 23808 23941
= 24358 24359
all 24360
spec 74 18035 3030
spec 24361 23827 24362
spec 24357 1 24363
subst 23835 23837 23832 24353 24364
mp 23833 23834 24365
intro 24366
mp 23825 23829 24367
intro 24368
mp 23816 3030 24369
intro 24370
gen 24371
mp 23789 23805 24372
intro 24373
dne 24374
mp 23782 3030 24375
intro 24376
gen 24377
mp 23707 23773 24378
intro 24379
dne 24380
mp 23704 3030 24381
intro 24382
gen 24383
mp 316 3030 24384
intro 24385
dne 24386
intro 24387
intro 24388
intro 24389
intro 24390
gen 24391
gen 24392
gen 24393
gen 24394
mp 755 23694 24395
intro 24396
* 2331 69
= 24398 1
* 127 83
* 127 69
* 142 24401
= 24402 1
* 127 8040
* 161 163
= 1 24405
spec 14896 70 14897
refl 709
law 24408
subst 24406 709 24404 24407 24409
= 24402 1245
= 24401 1
* 17 163
= 1 24413
= 24413 1
= 24413 70
refl 8040
law 24417
subst 24416 70 1707 6045 24418
subst 24415 23637 23505 23658 24419
subst 24414 8040 23505 24420 24418
* 17 64
= 24009 1
= 24018 59
refl 2693
law 24425
subst 24424 69 8038 8518 24426
* 1707 5
spec 6059 5 6060
* 70 5
= 24026 1707
refl 24430
law 24432
subst 24431 70 1707 6045 24433
= 1 24026
spec 6071 5 6074
subst 24435 24430 24422 24436 24433
subst 24423 24430 24428 24434 24437
subst 24423 24428 2693 24429 24438
subst 24423 2693 23505 24427 24439
= 24401 330
refl 83
law 24442
subst 24441 59 64 8050 24443
subst 24412 24422 23505 24440 24444
subst 24412 23505 8040 24421 24445
refl 24400
law 24447
subst 24411 83 8040 24446 24448
subst 24403 24404 709 24410 24449
spec 22592 59 22593
subst 24399 24400 709 24450 24451
gen 24452
gen 24453
gen 24454
gen 24455
mp 714 24397 24456
intro 24457
* 17 470
s 24459
= 10045 24460
imp 24461 89
all 24462
imp 24463 89
s 59
* 6 24465
= 24466 700
spec 24462 24465 3030
s 64
* 208 24469
* 1 1
* 1 24471
s 24472
= 24470 24473
* 6 5
s 24475
* 18269 24476
= 24477 1
+ 24471 24472
+ 24471 24479
+ 24471 24480
+ 1 24481
+ 1 24482
+ 1 24483
+ 51 24484
+ 51 24485
* 208 208
* 208 24487
s 24488
* 6 368
s 24490
= 1 24491
= 24491 1
+ 24485 51
+ 365 699
+ 365 24495
+ 365 24496
+ 5 24497
+ 5 24498
+ 5 24499
+ 51 24500
+ 24501 51
= 24502 1
+ 24484 51
+ 51 24504
+ 24500 51
+ 51 24506
= 24507 298
= 24506 1
+ 51 24483
+ 1 24510
spec 22711 24483 22713
+ 24483 51
+ 1 24513
+ 24499 51
+ 5 24515
= 24516 8
= 24515 1
+ 51 24482
+ 1 24519
spec 22711 24482 22713
+ 24482 51
+ 1 24522
+ 24498 51
+ 5 24524
= 24525 8
= 24524 1
+ 51 24481
+ 1 24528
spec 22711 24481 22713
+ 24481 51
+ 1 24531
+ 24497 51
+ 5 24533
= 24534 8
= 24533 1
+ 51 24480
+ 24471 24537
+ 365 298
+ 51 374
= 24539 24540
+ 470 8
+ 5 471
= 24542 24543
all 24544
spec 34 24471 3030
spec 24545 51 24546
spec 24541 24480 24547
+ 24480 51
+ 24471 24549
+ 24496 51
+ 365 24551
= 24552 374
= 24551 1
+ 51 24479
+ 24471 24555
spec 24541 24479 24547
+ 24479 51
+ 24471 24558
+ 24495 51
+ 365 24560
= 24561 374
= 24560 1
+ 51 24472
+ 24471 24564
spec 24541 24472 24547
+ 24472 51
+ 24471 24567
+ 699 51
+ 365 24569
= 24570 374
+ 699 1
+ 1 699
= 24572 24573
spec 15 24472 3030
spec 24574 51 24575
refl 24568
law 24577
subst 24571 24567 24564 24576 24578
+ 24495 1
+ 365 24572
= 24580 24581
+ 470 5
+ 24583 1
= 24584 24542
all 24585
spec 23 24471 3030
spec 24586 24472 24587
spec 24582 51 24588
subst 24563 24568 24565 24579 24589
subst 24563 24565 24555 24566 24590
refl 24559
law 24592
subst 24562 24558 24555 24591 24593
+ 24496 1
+ 365 24580
= 24595 24596
spec 24586 24479 24587
spec 24597 51 24598
subst 24554 24559 24556 24594 24599
subst 24554 24556 24537 24557 24600
refl 24550
law 24602
subst 24553 24549 24537 24601 24603
+ 24497 1
+ 365 24595
= 24605 24606
spec 24586 24480 24587
spec 24607 51 24608
subst 24536 24550 24538 24604 24609
subst 24536 24538 24528 24548 24610
refl 24532
law 24612
subst 24535 24531 24528 24611 24613
+ 24498 1
+ 5 24605
= 24615 24616
spec 22 24481 21249
spec 24617 51 24618
subst 24527 24532 24529 24614 24619
subst 24527 24529 24519 24530 24620
refl 24523
law 24622
subst 24526 24522 24519 24621 24623
+ 24499 1
+ 5 24615
= 24625 24626
spec 22 24482 21249
spec 24627 51 24628
subst 24518 24523 24520 24624 24629
subst 24518 24520 24510 24521 24630
refl 24514
law 24632
subst 24517 24513 24510 24631 24633
+ 24500 1
+ 5 24625
= 24635 24636
spec 22 24483 21249
spec 24637 51 24638
subst 24509 24514 24511 24634 24639
subst 24509 24511 24485 24512 24640
refl 24505
law 24642
subst 24508 24504 24485 24641 24643
+ 24501 1
+ 51 24635
= 24645 24646
spec 23207 24484 23208
spec 24647 51 24648
subst 24503 24505 24486 24644 24649
s 24485
= 1 24502
+ 24485 0
s 24653
+ 24501 0
s 24655
= 24656 208
add0 24485
law 24658
refl 24654
law 24660
subst 24657 24653 24485 24659 24661
addS 24485 0
law 24663
subst 24503 24654 24651 24662 24664
refl 24494
law 24666
subst 24652 24494 24651 24665 24667
= 24491 208
= 24490 1
+ 1 24471
+ 1 24671
+ 51 24672
* 298 24673
+ 5 365
+ 5 24675
+ 51 24676
* 21459 24677
= 24678 1
+ 1 24480
+ 24673 24680
+ 5 24496
+ 24677 24682
= 24683 1
+ 24672 24680
+ 51 24685
+ 24676 24682
+ 51 24687
= 24688 298
= 24687 1
+ 24671 24680
+ 1 24691
+ 24675 24682
+ 5 24693
= 24694 8
= 24693 1
+ 24471 24680
+ 1 24697
+ 365 24682
+ 5 24699
= 24700 8
+ 365 8
+ 5 374
= 24702 24703
spec 24545 1 24546
spec 24704 24480 24705
refl 24698
law 24707
subst 24701 24697 24482 24706 24708
+ 24675 1
= 24710 24703
spec 22 24471 21249
spec 24711 24680 24712
subst 24696 24698 24483 24709 24713
refl 24692
law 24715
subst 24695 24691 24483 24714 24716
+ 24676 1
+ 5 24710
= 24718 24719
spec 22 24671 21249
spec 24720 24680 24721
subst 24690 24692 24484 24717 24722
refl 24686
law 24724
subst 24689 24685 24484 24723 24725
+ 24677 1
+ 51 24718
= 24727 24728
spec 23207 24672 23208
spec 24729 24680 24730
subst 24684 24686 24485 24726 24731
* 51 24673
* 1 24673
+ 24733 24734
* 51 24677
* 5 24677
+ 24736 24737
= 24738 1
+ 24673 24734
+ 24677 24737
= 24741 24727
= 24737 1
* 1 24672
+ 52 24744
* 5 24676
+ 21299 24746
= 24747 1
+ 1 24744
+ 5 24746
= 24750 8
= 24746 1
* 1 24671
+ 24471 24753
* 5 24675
+ 365 24755
= 24756 374
* 5 8
+ 365 59
= 24758 24759
spec 73 1 21351
spec 24760 24471 24761
refl 24754
law 24763
subst 24757 24753 24479 24762 24764
spec 24760 24671 24761
subst 24752 24754 24480 24765 24766
refl 24749
law 24768
subst 24751 24744 24480 24767 24769
+ 1 24746
= 24747 24771
refl 24745
law 24773
subst 24772 52 1 21359 24774
subst 24748 24749 24680 24770 24775
spec 21366 24672 21367
subst 24743 24745 24680 24776 24777
refl 24740
law 24779
subst 24742 24734 24680 24778 24780
+ 1 24737
= 24738 24782
= 24736 1
* 51 24672
+ 350 24785
* 51 24676
+ 350 24787
= 24788 1
+ 51 24785
+ 51 24787
= 24791 298
= 24787 1
* 51 24671
+ 55 24794
* 51 24675
+ 549 24796
= 24797 1
+ 1 24794
+ 5 24796
= 24800 8
= 24796 1
* 51 24471
+ 55 24803
* 51 365
+ 549 24805
= 24806 1
+ 1 24803
+ 5 24805
= 24809 8
spec 56 24471 3030
refl 24808
law 24812
subst 24810 24803 24471 24811 24813
+ 1 24805
= 24806 24815
refl 24804
law 24817
subst 24816 55 1 12701 24818
subst 24807 24808 24671 24814 24819
spec 22679 1 22680
spec 22678 24471 24821
subst 24802 24804 24671 24820 24822
refl 24799
law 24824
subst 24801 24794 24671 24823 24825
+ 1 24796
= 24797 24827
refl 24795
law 24829
subst 24828 55 1 12701 24830
subst 24798 24799 24672 24826 24831
spec 22678 24671 24821
subst 24793 24795 24672 24832 24833
refl 24790
law 24835
subst 24792 24785 24672 24834 24836
+ 1 24787
= 24788 24838
refl 24786
law 24840
subst 24839 350 51 23325 24841
subst 24789 24790 24673 24837 24842
spec 23332 24672 23333
subst 24784 24786 24673 24843 24844
refl 24735
law 24846
subst 24783 24733 24673 24845 24847
subst 24739 24740 24681 24781 24848
spec 21463 1 21464
spec 21462 24673 24850
subst 24679 24735 24681 24849 24851
subst 24679 24681 24485 24732 24852
* 298 24487
* 21459 368
= 24855 21460
= 368 1
* 298 298
* 21459 21459
= 24859 1
+ 298 24671
spec 23206 24671 23760
* 1 298
+ 23330 24863
* 51 21459
* 5 21459
+ 24865 24866
= 24867 1
+ 298 24863
+ 21459 24866
= 24870 23205
= 24866 1
+ 52 24471
+ 21299 365
+ 1 365
= 24874 24875
refl 24873
law 24877
subst 24876 52 1 21359 24878
spec 21366 1 21367
subst 24872 24873 24671 24879 24880
refl 24869
law 24882
subst 24871 24863 24671 24881 24883
+ 1 24866
= 24867 24885
= 24865 1
+ 350 549
= 24888 1
+ 51 55
+ 51 549
= 24891 298
refl 24890
law 24893
subst 24892 55 1 12701 24894
+ 1 549
= 24888 24896
refl 23331
law 24898
subst 24897 350 51 23325 24899
subst 24889 24890 298 24895 24900
spec 23332 1 23333
subst 24887 23331 298 24901 24902
refl 24864
law 24904
subst 24886 23330 298 24903 24905
subst 24868 24869 24861 24884 24906
spec 21462 298 24850
subst 24860 24864 24861 24907 24908
subst 24860 24861 24673 24862 24909
* 298 208
* 21459 6
= 24912 21460
refl 24911
law 24914
subst 24913 208 298 17258 24915
* 1 6
= 368 24917
refl 24487
law 24919
subst 24918 208 298 17258 24920
subst 24857 24911 24858 24916 24921
subst 24857 24858 24673 24910 24922
refl 24854
law 24924
subst 24856 24487 24673 24923 24925
* 1 368
= 24490 24927
refl 24488
law 24929
subst 24928 208 298 17258 24930
subst 24670 24854 24674 24926 24931
subst 24670 24674 24485 24853 24932
refl 24489
law 24934
subst 24669 24488 24485 24933 24935
subst 24493 24651 24494 24668 24936
subst 24493 24494 24486 24650 24937
subst 24492 24489 24486 24938 24935
+ 51 298
+ 51 24671
* 24940 24941
+ 51 21459
+ 51 24675
* 24943 24944
= 24945 1
+ 1 24680
+ 51 24947
+ 24941 24948
+ 5 24682
+ 51 24950
+ 24944 24951
= 24952 1
+ 24671 24948
+ 51 24954
+ 24675 24951
+ 51 24956
= 24957 298
= 24956 1
+ 24471 24948
+ 1 24960
+ 365 24951
+ 5 24962
= 24963 8
= 24962 1
+ 24471 24947
+ 51 24966
+ 365 24950
+ 51 24968
= 24969 298
= 24968 1
spec 24704 24680 24705
subst 24971 24698 24483 24709 24972
refl 24967
law 24974
subst 24970 24966 24483 24973 24975
spec 24541 24947 24547
subst 24965 24967 24510 24976 24977
refl 24961
law 24979
subst 24964 24960 24510 24978 24980
spec 24711 24948 24712
subst 24959 24961 24511 24981 24982
subst 24959 24511 24485 24512 24983
refl 24955
law 24985
subst 24958 24954 24485 24984 24986
+ 24944 1
+ 51 24710
= 24988 24989
spec 23207 24671 23208
spec 24990 24948 24991
subst 24953 24955 24486 24987 24992
* 51 24941
* 298 24941
+ 24994 24995
* 51 24944
* 21459 24944
+ 24997 24998
= 24999 1
+ 24941 24995
+ 24944 24998
= 25002 24988
= 24998 1
+ 1 24479
+ 24941 25005
+ 5 24495
+ 24944 25007
= 25008 1
+ 24671 25005
+ 51 25010
+ 24675 25007
+ 51 25012
= 25013 298
= 25012 1
+ 24471 25005
+ 1 25016
+ 365 25007
+ 5 25018
= 25019 8
spec 24704 24479 24705
refl 25017
law 25022
subst 25020 25016 24680 25021 25023
spec 24711 25005 24712
subst 25015 25017 24947 25024 25025
refl 25011
law 25027
subst 25014 25010 24947 25026 25028
spec 24990 25005 24991
subst 25009 25011 24948 25029 25030
* 1 24941
+ 24994 25032
* 5 24944
+ 24997 25034
= 25035 1
+ 24941 25032
+ 24944 25034
= 25038 24988
= 25034 1
+ 52 24753
+ 21299 24755
= 25042 1
+ 1 24753
+ 5 24755
= 25045 8
refl 25044
law 25047
subst 25046 24753 24479 24762 25048
+ 1 24755
= 25042 25050
refl 25041
law 25052
subst 25051 52 1 21359 25053
subst 25043 25044 25005 25049 25054
spec 21366 24671 21367
subst 25040 25041 25005 25055 25056
refl 25037
law 25058
subst 25039 25032 25005 25057 25059
+ 1 25034
= 25035 25061
= 24997 1
+ 350 24794
+ 350 24796
= 25065 1
+ 51 24794
+ 51 24796
= 25068 298
refl 25067
law 25070
subst 25069 24794 24671 24823 25071
= 25065 24827
refl 25064
law 25074
subst 25073 350 51 23325 25075
subst 25066 25067 24941 25072 25076
spec 23332 24671 23333
subst 25063 25064 24941 25077 25078
refl 25033
law 25080
subst 25062 24994 24941 25079 25081
subst 25036 25037 25006 25060 25082
spec 21462 24941 24850
subst 25004 25033 25006 25083 25084
subst 25004 25006 24948 25031 25085
refl 25001
law 25087
subst 25003 24995 24948 25086 25088
+ 1 24998
= 24999 25090
refl 24996
law 25092
subst 25091 24994 24941 25079 25093
subst 25000 25001 24949 25089 25094
* 24943 1
+ 55 21460
= 25096 25097
spec 21463 298 21464
spec 25098 24941 25099
subst 24946 24996 24949 25095 25100
subst 24946 24949 24486 24993 25101
* 208 1
s 25103
* 24940 25104
* 24943 24476
= 25106 25096
= 24476 1
+ 24671 51
+ 24675 51
= 25110 1
+ 51 24471
+ 1 25112
spec 22711 24471 22713
+ 24471 51
+ 1 25115
+ 365 51
+ 5 25117
= 25118 8
= 374 24875
spec 15 24471 3030
spec 25120 51 25121
refl 25116
law 25123
subst 25119 25115 25112 25122 25124
spec 24711 51 24712
subst 25111 25116 25113 25125 25126
subst 25111 25113 24941 25114 25127
s 24671
= 1 25110
+ 24671 0
s 25131
+ 24675 0
s 25133
= 25134 208
add0 24671
law 25136
refl 25132
law 25138
subst 25135 25131 24671 25137 25139
addS 24671 0
law 25141
subst 25111 25132 25129 25140 25142
refl 25109
law 25144
subst 25130 25109 25129 25143 25145
= 24476 208
= 24475 1
* 298 1
* 21459 5
= 25150 1
+ 55 24471
+ 549 365
= 25153 24875
refl 25152
law 25155
subst 25154 55 1 12701 25156
spec 21462 1 24850
subst 25151 25152 24671 25157 25158
= 24475 64
refl 25103
law 25161
subst 25160 208 298 17258 25162
subst 25148 25149 24671 25159 25163
refl 25104
law 25165
subst 25147 25103 24671 25164 25166
subst 25108 25129 25109 25146 25167
subst 25108 25109 24941 25128 25168
refl 25105
law 25170
subst 25107 25104 24941 25169 25171
* 1 24476
= 24477 25173
s 208
= 18269 1
+ 298 51
+ 21459 51
= 25178 1
+ 51 17230
+ 51 17233
= 25181 298
refl 25180
law 25183
subst 25182 17230 298 17232 25184
spec 23206 51 23760
subst 25179 25180 24940 25185 25186
s 298
= 1 25178
+ 298 0
s 25190
+ 21459 0
s 25192
= 25193 208
add0 298
law 25195
refl 25191
law 25197
subst 25194 25190 298 25196 25198
addS 298 0
law 25200
subst 25179 25191 25188 25199 25201
refl 25177
law 25203
subst 25189 25177 25188 25202 25204
= 18269 208
refl 25175
law 25207
subst 25206 208 298 17258 25208
subst 25176 25188 25177 25205 25209
subst 25176 25177 24940 25187 25210
* 25175 25104
refl 25212
law 25213
subst 25174 25175 24940 25211 25214
subst 24478 25105 24942 25172 25215
subst 24478 24942 24486 25102 25216
subst 24478 24486 24489 24939 25217
subst 24474 208 5 12151 25218
mp 24467 24468 25219
intro 25220
mp 24464 3030 25221
intro 25222
gen 25223
mp 211 12144 25224
intro 25225
dne 25226
intro 25227
gen 25228
mp 706 24458 25229
intro 25230
spec 213 1 3030
mp 207 25232 10313
intro 25233
gen 25234
mp 698 25231 25235
intro 25236
imp 685 89
all 25238
= 19949 17
imp 25240 89
all 25241
imp 25242 89
imp 25243 89
imp 961 25244
imp 25245 89
imp 25246 89
all 25247
imp 25248 89
* 208 5
spec 675 25250 3030
spec 25249 17 25251
imp 969 89
all 25253
imp 25254 89
spec 25253 1 3030
imp 19956 969
* 735 1
+ 25258 5
= 25259 862
imp 25260 89
all 25261
imp 25262 89
imp 25263 89
imp 17765 25264
imp 25265 89
imp 25266 17774
all 25267
= 678 869
imp 25269 89
all 25270
imp 25271 89
imp 25272 89
imp 573 25273
imp 25274 89
= 869 575
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
imp 573 25280
imp 25281 89
imp 25275 25282
all 25283
all 25284
spec 689 127 3030
spec 25285 17 25286
spec 25268 5 25287
spec 25257 1 25288
mp 685 25289 3030
mp 582 25256 25290
intro 25291
mp 25255 3030 25292
intro 25293
gen 25294
mp 25239 25252 25295
intro 25296
dne 25297
gen 25298
gen 25299
gen 25300
mp 696 25237 25301
intro 25302
mp 684 3030 20095
intro 25304
dne 25305
mp 573 3030 25306
mp 682 3030 3030
intro 25308
intro 25309
mp 684 3030 25310
intro 25311
dne 25312
spec 814 1 3030
= 1 20108
subst 25315 678 142 3030 20116
subst 4262 678 575 20117 25316
mp 576 25314 25317
intro 25318
mp 816 3030 25319
intro 25320
gen 25321
mp 681 25313 25322
intro 25323
dne 25324
mp 579 25307 25325
intro 25326
intro 25327
gen 25328
gen 25329
gen 25330
gen 25331
mp 690 25303 25332
intro 25333
= 664 183
imp 25335 89
all 25336
imp 25337 89
imp 25338 89
imp 662 25339
imp 25340 89
imp 25341 89
all 25342
imp 25343 89
imp 674 25344
all 25345
= 12152 0
imp 25347 89
all 25348
imp 25349 89
imp 25350 89
imp 3811 25351
imp 25352 89
imp 25353 89
all 25354
imp 25355 89
ind 674
+ 58 0
= 25358 0
imp 25359 89
all 25360
imp 25361 89
imp 25362 89
imp 623 25363
imp 25364 89
spec 25354 0 3030
mp 623 3030 23709
* 208 0
+ 25368 0
= 25369 0
spec 25360 0 3030
* 6 0
+ 25372 0
= 25373 1
mul0 208
law 25375
add0 25368
law 25377
subst 25374 25368 0 25376 25378
mp 25370 25371 25379
intro 25380
mp 25362 25367 25381
intro 25382
mp 25365 25366 25383
intro 25384
mp 25356 25357 25385
+ 916 5
= 25387 394
imp 25388 89
all 25389
imp 25390 89
imp 25391 89
imp 9109 25392
imp 25393 89
imp 25394 89
all 25395
imp 25396 89
mp 668 3030 3030
intro 25398
intro 25399
mp 670 3030 25400
intro 25401
dne 25402
+ 20147 5
= 25404 434
imp 25405 89
all 25406
imp 25407 89
imp 25408 89
imp 12178 25409
imp 25410 89
imp 25411 89
all 25412
imp 25413 89
= 6 394
imp 25415 89
= 17979 434
imp 25417 89
all 25418
imp 25419 89
+ 916 183
= 25421 394
imp 25422 89
all 25423
imp 25424 89
imp 25425 89
imp 25420 25426
imp 25427 89
spec 25412 6 3030
imp 23739 89
= 400 5
imp 25431 89
all 25432
imp 25433 89
imp 25430 25434
imp 3839 25435
spec 225 6 3030
spec 25436 394 25437
mp 19300 25438 3030
mp 25416 25439 3030
mp 25420 3030 25440
+ 663 6
= 25442 183
spec 25423 1 3030
+ 913 183
= 25445 1
s 664
s 20138
= 25448 208
refl 25447
law 25450
subst 25449 664 17 3030 25451
addS 663 5
law 25453
subst 25446 25447 183 25452 25454
mp 25443 25444 25455
intro 25456
mp 25425 25441 25457
intro 25458
mp 25428 25429 25459
intro 25460
mp 25414 3030 25461
intro 25462
+ 916 0
= 25464 394
imp 25465 89
all 25466
imp 25467 89
imp 25468 89
imp 9965 25469
imp 25470 89
spec 25412 0 3030
spec 623 127 3030
mp 9965 3030 25473
* 394 208
+ 25475 0
= 25476 183
spec 25466 208 3030
+ 20561 0
= 25479 1
+ 663 394
= 20406 1
+ 64 1
+ 64 183
= 25483 25484
= 1 434
= 1 183
refl 6
law 25488
subst 25487 6 394 3030 25489
refl 394
law 25491
subst 25486 394 6 25490 25492
+ 58 6
refl 25494
law 25495
subst 25485 6 394 25493 25496
subst 25482 25442 183 25455 25497
mulS 394 1
law 25499
add0 25475
law 25501
subst 25480 25475 25481 25500 25502
subst 25480 25481 183 25498 25503
mp 25477 25478 25504
intro 25505
mp 25468 25474 25506
intro 25507
mp 25471 25472 25508
intro 25509
mp 25414 3030 25510
intro 25511
mp 25416 25463 25512
intro 25513
dne 25514
mp 25414 3030 25515
intro 25516
gen 25517
mp 667 25403 25518
intro 25519
dne 25520
intro 25521
mp 670 3030 20297
intro 25523
dne 25524
mp 662 25522 25525
mp 25397 3030 25526
intro 25527
gen 25528
mp 673 3030 25529
intro 25530
dne 25531
intro 25532
gen 25533
mp 25346 25386 25534
gen 25535
mp 676 25334 25536
intro 25537
= 8 394
imp 25539 89
all 25540
imp 25541 89
imp 25542 258
imp 302 25543
all 25544
imp 25545 648
imp 25546 89
imp 25547 89
imp 302 25548
imp 25549 89
imp 25550 89
all 25551
imp 25552 89
imp 656 25553
all 25554
imp 2094 258
imp 302 25556
all 25557
imp 25558 215
imp 25559 89
imp 25560 89
imp 302 25561
imp 25562 89
imp 25563 89
all 25564
imp 25565 89
ind 656
= 59 183
imp 25568 89
all 25569
imp 25570 89
imp 2094 25571
imp 302 25572
all 25573
imp 117 89
imp 25574 25575
imp 25576 89
imp 25577 89
imp 623 25578
imp 25579 89
spec 25564 208 3030
= 298 0
imp 25582 89
all 25583
imp 25584 89
spec 196 0 3030
spec 3945 0 3948
mp 302 25587 3030
mp 2094 25588 3030
mp 25585 25586 25589
intro 25590
dne 25591
intro 25592
intro 25593
gen 25594
mp 25574 3030 25595
mp 117 25596 19931
intro 25597
mp 25577 25367 25598
intro 25599
mp 25580 25581 25600
intro 25601
mp 25566 25567 25602
= 8 434
imp 25604 89
all 25605
imp 25606 89
imp 25607 258
imp 302 25608
all 25609
imp 980 89
imp 25610 25611
imp 25612 89
imp 25613 89
imp 302 25614
imp 25615 89
imp 25616 89
all 25617
imp 25618 89
* 5 183
= 298 25620
imp 25621 89
all 25622
imp 25623 89
* 17 394
= 59 25625
imp 25626 89
all 25627
imp 25628 89
imp 25542 25629
imp 302 25630
all 25631
= 128 25620
imp 25633 89
all 25634
imp 25635 89
imp 25636 89
imp 25632 25637
imp 25638 89
imp 25639 89
imp 25624 25640
imp 25641 89
spec 25617 24917 3030
spec 631 1 3030
spec 630 6 25644
mp 302 25645 3030
spec 623 5 3030
mp 10333 25646 25647
mp 25624 3030 25648
imp 25487 89
spec 8529 183 8531
imp 722 510
imp 302 25652
spec 25653 1 3030
mp 302 25654 3030
spec 246 17 9110
spec 224 183 23040
mp 25542 25657 3030
mp 25650 25658 3030
mp 662 25656 25659
mp 644 25655 25660
mp 258 25651 25661
mp 25629 3030 25662
intro 25663
= 64 25620
spec 25627 5 3030
= 1707 25625
subst 261 1 183 3030 3133
* 1 394
= 663 25669
spec 66 183 3030
spec 25670 5 25671
subst 25667 183 1 25668 25672
mp 25665 25666 25673
intro 25674
mp 25629 3030 25675
intro 25676
mp 25650 25664 25677
intro 25678
dne 25679
intro 25680
intro 25681
gen 25682
mp 25632 3030 25683
= 8 25620
imp 25685 89
all 25686
imp 25687 89
spec 19098 1 19099
spec 20785 24917 25689
mp 136 25690 3030
spec 308 1 3030
spec 307 6 25692
mp 10333 25693 25647
mp 25688 25691 25694
mp 25636 25684 25695
intro 25696
mp 25639 25649 25697
intro 25698
mp 25642 25643 25699
intro 25700
intro 25701
mp 136 3030 3030
intro 25703
intro 25704
mp 649 3030 25705
intro 25706
dne 25707
mp 136 25702 25708
intro 25709
mp 647 3030 3030
intro 25711
intro 25712
mp 649 3030 25713
intro 25714
dne 25715
mp 647 25710 25716
intro 25717
mp 650 3030 3030
intro 25719
intro 25720
mp 652 3030 25721
intro 25722
dne 25723
mp 650 25718 25724
intro 25725
mp 652 3030 19266
intro 25727
dne 25728
mp 302 25726 25729
intro 25730
mp 653 25731 3030
mp 25619 3030 25732
intro 25733
gen 25734
mp 655 3030 25735
intro 25736
dne 25737
intro 25738
gen 25739
mp 25555 25603 25740
gen 25741
mp 658 25538 25742
intro 25743
= 1245 707
imp 25745 89
all 25746
imp 25747 89
* 127 64
= 25749 69
spec 25746 64 3030
* 142 8038
= 25752 1
* 330 5
* 2237 17
= 25755 1707
refl 25754
law 25757
subst 25756 330 17 3030 25758
= 1 25755
spec 6031 5 6037
subst 25760 25754 25749 25761 25758
subst 25753 25754 69 25759 25762
mp 25750 25751 25763
intro 25764
mp 25748 3030 25765
intro 25766
gen 25767
mp 333 3030 25768
intro 25769
dne 25770
intro 25771
gen 25772
gen 25773
gen 25774
mp 640 25744 25775
intro 25776
+ 350 1
= 25778 69
imp 25779 89
all 25780
imp 25781 89
= 25778 5
imp 25783 89
all 25784
imp 25785 89
imp 25786 302
imp 354 25787
spec 3946 350 3947
spec 25788 59 25789
= 51 350
= 51 1
imp 25792 302
spec 125 51 3030
spec 25793 350 25794
= 1 350
refl 350
law 25797
subst 25796 350 51 23325 25798
mp 25791 25795 25799
mp 354 25790 25800
= 25778 163
imp 25802 89
all 25803
imp 25804 89
imp 302 25805
imp 843 25806
= 20841 2237
imp 25808 89
all 25809
imp 25810 89
imp 123 25811
imp 718 25812
all 25813
spec 20856 5 20857
spec 25814 51 25815
spec 25807 1 25816
mp 443 25817 3030
mp 302 25818 3030
mp 25782 25801 25819
intro 25820
intro 25821
gen 25822
gen 25823
mp 632 25777 25824
intro 25825
gen 10339
mp 624 25826 25827
intro 25828
= 51 556
imp 25830 89
all 25831
imp 25832 89
imp 25833 89
imp 554 25834
imp 25835 89
= 51 575
imp 25837 89
all 25838
imp 25839 89
imp 25840 89
imp 573 25841
imp 25842 89
s 6014
+ 25844 1
= 25845 589
imp 25846 89
all 25847
imp 25848 89
+ 594 6014
= 51 25850
imp 25851 89
all 25852
imp 25853 89
imp 25854 89
imp 25849 25855
imp 25856 89
imp 25843 25857
imp 567 25858
all 25859
all 25860
imp 25836 89
imp 25861 25862
imp 25863 89
imp 25864 89
imp 25836 25865
imp 25866 89
imp 25867 89
all 25868
imp 25869 89
spec 616 51 3030
s 350
= 250 25872
imp 25873 89
all 25874
imp 25875 89
* 1 25872
+ 25877 51
= 51 25878
imp 25879 89
all 25880
imp 25881 89
imp 25882 89
imp 25876 25883
imp 25884 89
* 183 51
s 25886
= 7 25887
imp 25888 89
all 25889
imp 25890 89
* 1 25887
+ 25892 5
= 51 25893
imp 25894 89
all 25895
imp 25896 89
imp 25897 89
imp 25891 25898
imp 25899 89
s 6000
+ 25901 1
* 587 51
s 25903
= 25902 25904
imp 25905 89
all 25906
imp 25907 89
* 1 25904
+ 25909 6000
= 51 25910
imp 25911 89
all 25912
imp 25913 89
imp 25914 89
imp 25908 25915
imp 25916 89
imp 25900 25917
imp 567 25918
all 25919
all 25920
imp 25885 89
imp 25921 25922
imp 25923 89
imp 25924 89
imp 25885 25925
imp 25926 89
spec 25868 51 3030
+ 249 0
= 25929 25872
spec 25874 0 3030
= 25929 1
+ 51 51
= 1 25872
= 25872 1
= 1 25933
= 25933 1
+ 51 0
s 25938
= 25939 208
add0 51
law 25941
refl 25939
law 25943
subst 25940 25938 51 25942 25944
addS 51 0
law 25946
subst 25937 25939 249 25945 25947
refl 25933
law 25949
subst 25936 25933 249 25948 25950
= 25872 208
refl 25872
law 25953
subst 25952 350 51 23325 25954
subst 25935 249 25933 25951 25955
subst 25934 25872 25933 25956 25954
+ 25933 0
add0 25933
law 25959
= 25929 17236
refl 25929
law 25962
subst 25961 249 25933 25951 25963
subst 25932 25958 25933 25960 25964
subst 25932 25933 25872 25957 25965
mp 25930 25931 25966
intro 25967
mp 25876 3030 25968
* 0 25872
+ 25970 51
= 51 25971
spec 25880 0 3030
= 1 25971
= 25971 1
+ 0 51
spec 3 51 3030
= 25971 17230
= 25970 1
* 0 25933
spec 49 25933 3030
= 25970 48
refl 25970
law 25983
subst 25982 25872 25933 25956 25984
subst 25979 25980 0 25981 25985
refl 25971
law 25987
subst 25978 25970 0 25986 25988
subst 25975 25976 51 25977 25989
subst 25974 25971 51 25990 25988
mp 25972 25973 25991
intro 25992
mp 25882 25969 25993
intro 25994
mp 25885 3030 25995
mp 25921 3030 19351
mp 25885 25997 25995
intro 25998
mp 25924 25996 25999
intro 26000
mp 25927 25928 26001
intro 26002
mp 25870 25871 26003
intro 26004
gen 26005
mp 619 25829 26006
intro 26007
imp 317 547
all 26009
all 26010
imp 3811 547
spec 26010 208 3030
spec 26012 1 26013
mp 3807 26014 3815
gen 26015
intro 26016
all 26012
imp 26010 26018
all 26019
imp 3825 547
all 26021
ind 26010
mp 26022 26023 3853
spec 328 1 3030
imp 25792 89
imp 26026 254
imp 302 26027
spec 225 51 3030
spec 26028 1 26029
mp 302 26030 10250
refl 51
law 26032
subst 259 51 1 3030 26033
mp 259 3030 26034
intro 26035
mp 26026 26031 26036
mp 254 26025 26037
mp 268 26038 3030
imp 3858 89
imp 773 547
spec 26041 1 3030
mp 317 26042 3030
imp 254 26026
spec 204 51 3030
spec 26044 1 26045
mp 254 26046 3030
subst 261 1 51 3030 3133
mp 25792 26047 26048
intro 26049
mp 260 26043 26050
imp 267 13258
imp 26052 89
imp 26053 89
all 26054
imp 26055 89
spec 26054 1 3030
imp 338 291
imp 8524 26058
spec 341 5 3336
spec 26059 17 26060
mp 258 26061 3030
mp 8524 26062 3030
mp 510 6137 26063
intro 26064
mp 3856 26057 26065
intro 26066
intro 26067
mp 542 3030 12014
intro 26069
dne 26070
mp 258 26068 26071
intro 26072
mp 542 3030 6139
intro 26074
dne 26075
mp 267 26073 26076
intro 26077
mp 543 26078 3030
mp 26056 3030 26079
intro 26080
gen 26081
mp 545 26051 26082
intro 26083
dne 26084
intro 26085
mp 317 3030 3030
intro 26087
intro 26088
mp 319 3030 26089
intro 26090
dne 26091
mp 317 26086 26092
intro 26093
mp 254 3030 3030
intro 26095
intro 26096
mp 319 3030 26097
intro 26098
dne 26099
mp 254 26094 26100
intro 26101
mp 320 3030 3030
intro 26103
intro 26104
mp 322 3030 26105
intro 26106
dne 26107
mp 320 26102 26108
intro 26109
mp 322 3030 12014
intro 26111
dne 26112
mp 258 26110 26113
intro 26114
mp 323 26115 3030
mp 26040 3030 26116
intro 26117
gen 26118
mp 325 26039 26119
intro 26120
dne 26121
mp 546 3030 26122
intro 26123
imp 92 89
imp 267 26125
imp 26126 89
spec 544 1 3030
mp 92 6137 12244
intro 26129
mp 26127 26128 26130
intro 26131
mp 546 3030 26132
intro 26133
mp 268 26124 26134
intro 26135
dne 26136
mp 546 3030 26137
intro 26138
* 249 1
= 26140 5
imp 26141 89
all 26142
imp 26143 89
imp 26144 89
imp 541 26145
imp 26146 89
spec 544 249 3030
mp 541 3030 3030
spec 102 249 3030
subst 26144 0 1 10311 26150
mp 26144 26149 26151
intro 26152
mp 26147 26148 26153
intro 26154
mp 546 3030 26155
intro 26156
mp 207 26139 26157
intro 26158
dne 26159
intro 26160
intro 26161
imp 2299 547
spec 26163 1 3030
mp 773 26164 6184
intro 26165
gen 26166
mp 26010 26162 26167
intro 26168
gen 26169
intro 26170
gen 26171
mp 26020 26024 26172
mp 26011 26017 26173
mp 548 26008 26174
intro 26175
= 8 51
imp 26177 89
all 26178
imp 26179 89
imp 534 89
imp 26180 26181
imp 254 26182
all 26183
s 249
+ 26185 1
* 249 249
= 26186 26187
imp 26188 89
all 26189
imp 26190 89
= 26186 368
imp 26192 89
all 26193
imp 26194 89
imp 219 26181
imp 254 26196
all 26197
imp 26198 541
imp 26195 26199
imp 530 26200
spec 525 249 3030
spec 26201 51 26202
= 25929 249
spec 528 0 3030
refl 249
law 26206
subst 535 249 25933 25951 26207
subst 25932 25933 249 26208 25965
mp 26204 26205 26209
intro 26210
mp 530 26203 26211
+ 26185 51
= 26213 26187
spec 26189 51 3030
= 26213 1
+ 51 25933
+ 51 26217
= 1 26187
= 26187 1
* 25933 25933
= 26221 1
+ 25933 25933
+ 25933 1
= 26224 24940
spec 23207 51 23208
spec 26225 25933 26226
* 51 25933
+ 26228 26228
= 26229 1
+ 25933 26228
= 26231 26224
= 26228 1
+ 350 350
= 26234 1
+ 51 350
= 26236 298
refl 26236
law 26238
subst 26237 350 51 23325 26239
+ 1 350
= 26234 26241
refl 26234
law 26243
subst 26242 350 51 23325 26244
subst 26235 26236 25933 26240 26245
spec 23332 51 23333
subst 26233 26234 25933 26246 26247
refl 26231
law 26249
subst 26232 26228 25933 26248 26250
+ 1 26228
= 26229 26252
refl 26229
law 26254
subst 26253 26228 25933 26248 26255
subst 26230 26231 26223 26251 26256
* 25933 1
+ 55 55
= 26258 26259
spec 21463 51 21464
spec 26260 25933 26261
subst 26222 26229 26223 26257 26262
subst 26222 26223 26218 26227 26263
* 25933 249
= 26265 26258
refl 26265
law 26267
subst 26266 249 25933 25951 26268
* 1 249
= 26187 26270
refl 26187
law 26272
subst 26271 249 25933 25951 26273
subst 26220 26265 26221 26269 26274
subst 26220 26221 26218 26264 26275
subst 26219 26187 26218 26276 26273
+ 26217 51
= 26278 1
+ 25933 51
+ 51 26280
= 26281 298
spec 26225 51 26226
refl 26281
law 26284
subst 26282 26280 26217 26283 26285
+ 26217 1
+ 51 26224
= 26287 26288
spec 23207 25933 23208
spec 26289 51 26290
subst 26279 26281 26218 26286 26291
= 26213 17230
= 26185 1
s 25933
= 1 26280
= 26280 1
s 25958
= 26298 208
refl 26298
law 26300
subst 26299 25958 25933 25960 26301
addS 25933 0
law 26303
subst 26297 26298 26295 26302 26304
refl 26280
law 26306
subst 26296 26280 26295 26305 26307
= 26185 208
refl 26185
law 26310
subst 26309 249 25933 25951 26311
subst 26294 26295 26280 26308 26312
subst 26294 26280 26217 26283 26313
refl 26213
law 26315
subst 26293 26185 26217 26314 26316
subst 26216 26278 26218 26292 26317
subst 26216 26218 26187 26277 26318
mp 26214 26215 26319
intro 26320
mp 26191 26212 26321
spec 7706 1 7707
spec 7705 51 26323
mp 254 26324 3030
mp 26180 26325 3030
mp 7696 7697 26326
intro 26327
intro 26328
intro 26329
gen 26330
mp 26184 26322 26331
mp 541 26176 26332
intro 26333
= 374 142
imp 26335 89
all 26336
imp 26337 89
= 435 368
imp 26339 89
all 26340
imp 26341 89
imp 26342 89
imp 26338 26343
imp 26344 89
imp 26345 123
all 26346
imp 26347 511
imp 254 26348
all 26349
imp 26350 89
imp 428 26351
imp 26352 89
imp 521 26353
imp 26353 521
imp 26355 89
imp 26354 26356
spec 505 5 3030
mp 26355 3030 3030
intro 26359
intro 26360
mp 26357 26358 26361
intro 26362
dne 26363
mp 428 3030 3030
imp 644 13258
imp 254 26366
spec 26367 1 3030
mp 254 26368 3030
imp 3839 89
imp 26370 644
spec 363 5 3030
spec 26371 1 26372
imp 26345 89
all 26374
spec 416 17 3030
= 435 142
imp 26377 89
all 26378
imp 26379 89
spec 196 127 3030
* 394 394
+ 26382 1
= 26383 142
imp 26384 89
all 26385
imp 26386 89
= 435 26382
imp 26388 89
all 26389
imp 26390 89
* 434 434
= 10052 26392
imp 26393 89
all 26394
imp 26395 89
+ 26392 1
= 26397 5
imp 26398 89
all 26399
imp 26400 89
imp 26401 10207
imp 26396 26402
= 10104 17
imp 26404 89
all 26405
imp 26406 89
= 10104 5
imp 26408 89
all 26409
imp 26410 89
imp 123 26411
imp 26407 26412
all 26413
* 183 183
spec 140 394 3030
spec 26414 26415 26416
spec 26403 127 26417
mp 26391 26418 3030
= 26383 365
imp 26420 89
all 26421
imp 26422 89
= 26397 470
imp 26424 89
all 26425
imp 26426 89
= 471 5
imp 26428 89
all 26429
imp 26430 89
imp 26431 26401
imp 26427 26432
* 908 908
+ 26434 1
= 26435 17
imp 26436 89
all 26437
imp 26438 89
= 26435 5
imp 26440 89
all 26441
imp 26442 89
imp 123 26443
imp 26439 26444
all 26445
spec 140 26415 3030
spec 26446 24471 26447
spec 26433 127 26448
= 26397 69
imp 26450 89
all 26451
imp 26452 89
imp 9969 26453
imp 16517 26454
= 10052 127
imp 26456 89
all 26457
imp 26458 89
= 20447 163
imp 26460 89
all 26461
imp 26462 89
imp 123 26463
imp 26459 26464
all 26465
= 10104 127
imp 26467 89
all 26468
imp 26469 89
= 20516 163
imp 26471 89
all 26472
imp 26473 89
imp 123 26474
imp 26470 26475
all 26476
all 26477
spec 172 183 3030
spec 26478 1 26479
spec 26466 183 26480
spec 26455 1 26481
imp 136 9969
imp 439 26483
= 10052 17
imp 26485 89
all 26486
imp 26487 89
imp 123 10207
imp 26488 26489
all 26490
spec 140 183 3030
spec 26491 5 26492
spec 26484 1 26493
mp 3835 26494 3030
= 374 583
imp 26496 89
all 26497
imp 26498 89
= 10052 368
imp 26500 89
all 26501
imp 26502 89
imp 26503 89
imp 26499 26504
imp 26505 89
imp 26506 136
spec 26507 1 3030
mp 26345 26508 3030
mp 123 26495 26509
mp 3839 26482 26510
mp 3839 26511 26510
mp 26423 26449 26512
mp 26338 3030 3030
intro 26514
intro 26515
mp 26344 3030 26516
intro 26517
dne 26518
mp 26338 26513 26519
mp 26387 26419 26520
mp 26380 26381 26521
mp 89 3030 26522
intro 26523
gen 26524
mp 26375 26376 26525
intro 26526
dne 26527
intro 26528
mp 361 26373 26529
mp 219 26369 26530
mp 510 26531 3030
intro 26532
intro 26533
intro 26534
gen 26535
mp 26350 26365 26536
intro 26537
mp 26353 26364 26538
intro 26539
intro 26540
intro 26541
gen 26542
gen 26543
mp 526 26334 26544
intro 26545
mp 266 3030 26097
intro 26547
dne 26548
mp 254 3030 26549
imp 487 89
all 26551
spec 416 5 3030
imp 3839 268
imp 1317 26554
imp 338 26555
spec 432 5 3030
spec 26556 17 26557
mp 8524 26558 3030
mp 428 26559 3030
imp 201 3839
imp 10029 26561
spec 16520 208 16521
spec 26562 17 26563
spec 20775 1 20776
imp 26345 136
spec 26566 1 3030
mp 487 26567 3030
mp 123 26565 26568
mp 188 26564 26569
imp 26345 2299
spec 468 17 3030
mp 1317 26572 4246
spec 26571 1 26573
mp 487 26574 3030
mp 773 26570 26575
mp 1084 26560 26576
mp 1999 26577 3030
mp 89 3030 26578
intro 26579
gen 26580
mp 26552 26553 26581
intro 26582
dne 26583
intro 26584
intro 26585
intro 26586
gen 26587
mp 497 26550 26588
intro 26589
intro 26590
mp 501 3030 26591
mp 254 26025 3030
mp 268 26593 3030
imp 26506 123
all 26595
imp 26596 13258
imp 254 26597
spec 26598 1 3030
spec 296 1 3030
spec 295 17 26600
spec 508 5 3030
= 8038 1
subst 15416 59 64 8050 15425
subst 26603 59 17 3030 26604
mp 5401 26602 26605
intro 26606
mp 510 26601 26607
spec 5361 17 5362
mp 5359 26609 5364
mp 1317 26610 3030
mp 843 10329 26611
mp 9126 26612 10348
intro 26613
mp 1244 26608 26614
mp 206 26615 10247
intro 26616
mp 4255 10246 26617
mp 302 26030 26618
imp 3839 2347
spec 204 5 3030
spec 26620 17 26621
mp 1084 26622 3030
subst 9048 51 1 26048 15422
subst 15416 59 5 26624 15425
subst 2346 59 17 3030 26625
mp 2383 26623 26626
intro 26627
mp 259 26628 26034
intro 26629
mp 26026 26619 26630
mp 254 26599 26631
= 471 142
imp 26633 89
all 26634
imp 26635 89
+ 21902 1
= 26637 583
imp 26638 89
all 26639
imp 26640 89
imp 26641 26507
= 471 862
imp 26643 89
all 26644
imp 26645 89
= 374 862
imp 26647 89
all 26648
imp 26649 89
= 10104 368
imp 26651 89
all 26652
imp 26653 89
imp 26654 89
imp 26650 26655
imp 26656 89
imp 26657 123
imp 26646 26658
all 26659
spec 491 127 3030
spec 26660 5 26661
spec 26642 1 26662
all 2302
imp 26664 89
= 471 707
imp 26666 89
all 26667
imp 26668 89
= 26637 2331
imp 26670 89
all 26671
imp 26672 89
= 9652 5
imp 26674 89
all 26675
imp 26676 89
= 26637 5
imp 26678 89
all 26679
imp 26680 89
imp 26677 26681
imp 26673 26682
+ 21923 1
= 26684 17
imp 26685 89
all 26686
imp 26687 89
= 26684 5
imp 26689 89
all 26690
imp 26691 89
imp 123 26692
imp 26688 26693
all 26694
spec 140 365 3030
spec 26695 69 26696
spec 26683 127 26697
= 26637 2237
imp 26699 89
all 26700
imp 26701 89
imp 136 26702
imp 23714 26703
= 143 583
imp 26705 89
all 26706
imp 26707 89
= 162 2205
imp 26709 89
all 26710
imp 26711 89
imp 123 26712
imp 26708 26713
all 26714
= 9556 163
imp 26716 89
all 26717
imp 26718 89
imp 123 26719
imp 10013 26720
all 26721
all 26722
spec 172 5 3030
spec 26723 17 26724
spec 26715 5 26725
spec 26704 5 26726
imp 132 89
imp 25611 722
spec 221 17 3030
spec 26729 5 26730
mp 26728 26731 3030
mp 733 26727 26732
mp 4206 26733 4284
mp 26669 26698 26734
= 69 127
imp 4263 26677
spec 125 69 3030
spec 26737 127 26738
mp 26736 26739 3030
mp 26665 26735 26740
mp 26636 26663 26741
mp 26345 26742 3030
intro 26743
gen 26744
mp 26347 26632 26745
mp 510 26746 26607
mp 89 3030 26747
intro 26748
all 26566
spec 26598 5 3030
mp 428 26751 3030
= 26637 142
imp 26753 89
all 26754
imp 26755 89
= 26684 583
imp 26757 89
all 26758
imp 26759 89
imp 26506 980
imp 26760 26761
spec 26660 17 26661
spec 26762 1 26763
= 26637 707
imp 26765 89
all 26766
imp 26767 89
= 26684 2331
imp 26769 89
all 26770
imp 26771 89
imp 26677 26692
imp 26772 26773
+ 21994 1
= 26775 17
imp 26776 89
all 26777
imp 26778 89
= 26775 5
imp 26780 89
all 26781
imp 26782 89
imp 123 26783
imp 26779 26784
all 26785
spec 140 470 3030
spec 26786 69 26787
spec 26774 127 26788
= 26684 2237
imp 26790 89
all 26791
imp 26792 89
imp 980 26793
imp 20830 26794
= 9556 2205
imp 26796 89
all 26797
imp 26798 89
imp 123 26799
imp 11862 26800
all 26801
= 1786 127
imp 26803 89
all 26804
imp 26805 89
= 11805 163
imp 26807 89
all 26808
imp 26809 89
imp 123 26810
imp 26806 26811
all 26812
all 26813
spec 172 17 3030
spec 26814 17 26815
spec 26802 17 26816
spec 26795 5 26817
mp 8995 26818 22921
mp 132 26819 3030
mp 26768 26789 26820
mp 26665 26821 26740
mp 26756 26764 26822
mp 26345 26823 3030
intro 26824
gen 26825
mp 26750 26752 26826
mp 8524 26827 3030
mp 89 3030 26828
intro 26829
mp 215 26749 26830
intro 26831
dne 26832
mp 89 3030 26833
intro 26834
gen 26835
mp 257 3030 26836
intro 26837
dne 26838
intro 26839
mp 317 26840 26092
intro 26841
mp 254 26842 26100
intro 26843
mp 320 26844 26108
intro 26845
mp 258 26846 26113
intro 26847
mp 323 26848 3030
mp 89 3030 26849
intro 26850
gen 26851
mp 325 26594 26852
intro 26853
dne 26854
intro 26855
dne 26856
intro 26857
mp 497 3030 3030
intro 26859
intro 26860
mp 499 3030 26861
intro 26862
dne 26863
mp 497 26858 26864
intro 26865
mp 499 3030 26097
intro 26867
dne 26868
mp 254 26866 26869
intro 26870
mp 500 26871 3030
intro 26872
mp 502 26592 26873
intro 26874
gen 26875
mp 506 26546 26876
intro 26877
spec 363 1 3030
spec 362 5 26879
= 480 127
imp 26881 89
all 26882
imp 26883 89
spec 196 17 3030
+ 368 1
= 26886 127
imp 26887 89
all 26888
imp 26889 89
= 435 26415
imp 26891 89
all 26892
imp 26893 89
+ 26415 1
= 26895 5
imp 26896 89
all 26897
imp 26898 89
imp 26899 9969
imp 26894 26900
spec 26491 24487 26492
spec 26901 17 26902
mp 484 3030 3030
intro 26904
intro 26905
mp 486 3030 26906
intro 26907
dne 26908
mp 484 26903 26909
= 26886 470
imp 26911 89
all 26912
imp 26913 89
= 26895 21902
imp 26915 89
all 26916
imp 26917 89
imp 26681 26899
imp 26918 26919
= 26383 17
imp 26921 89
all 26922
imp 26923 89
= 26383 5
imp 26925 89
all 26926
imp 26927 89
imp 123 26928
imp 26924 26929
all 26930
spec 140 24487 3030
spec 26931 365 26932
spec 26920 17 26933
= 26895 163
imp 26935 89
all 26936
imp 26937 89
imp 201 26938
imp 1084 26939
+ 23972 1
= 26941 2237
imp 26942 89
all 26943
imp 26944 89
imp 123 26945
imp 18767 26946
all 26947
+ 23817 1
= 26949 163
imp 26950 89
all 26951
imp 26952 89
imp 123 26953
imp 439 26954
all 26955
all 26956
spec 172 208 3030
spec 26957 5 26958
spec 26948 208 26959
spec 26940 5 26960
mp 317 26961 3030
mp 317 26962 3030
mp 26914 26934 26963
mp 475 26964 3030
mp 26890 26910 26965
mp 26884 26885 26966
intro 26967
mp 318 26880 26968
intro 26969
intro 26970
gen 26971
gen 26972
gen 26973
mp 492 26878 26974
intro 26975
imp 487 773
imp 1317 26977
spec 465 5 3030
spec 26978 1 26979
mp 428 26980 3030
mp 393 26981 3030
intro 26982
gen 26983
intro 26984
gen 26985
mp 469 26976 26986
intro 26987
imp 648 773
spec 359 5 3030
spec 26989 1 26990
= 471 17
imp 26992 89
all 26993
imp 26994 89
= 184 470
imp 26996 89
all 26997
imp 26998 89
= 480 21902
imp 27000 89
all 27001
imp 27002 89
imp 26681 3839
imp 27003 27004
spec 16520 365 16521
spec 27005 5 27006
spec 461 5 3030
mp 428 27008 3030
mp 26999 27007 27009
= 471 365
imp 27011 89
all 27012
imp 27013 89
= 26637 470
imp 27015 89
all 27016
imp 27017 89
imp 26431 26681
imp 27018 27019
spec 26695 24471 26696
spec 27020 5 27021
= 26637 69
imp 27023 89
all 27024
imp 27025 89
imp 136 27026
imp 132 27027
spec 26723 1 26724
spec 170 5 27029
spec 27028 1 27030
mp 123 27031 3030
mp 123 27032 3030
mp 27014 27022 27033
mp 386 3030 3030
intro 27035
intro 27036
mp 392 3030 27037
intro 27038
dne 27039
mp 386 27034 27040
mp 26995 27010 27041
mp 19333 19334 27042
intro 27043
mp 215 26991 27044
intro 27045
intro 27046
gen 27047
gen 27048
mp 466 26988 27049
intro 27050
= 17201 365
imp 27052 89
all 27053
imp 27054 89
spec 17219 24471 17221
mp 17209 27056 17260
= 4219 470
imp 27058 89
all 27059
imp 27060 89
imp 26431 17217
imp 27061 27062
spec 17290 24471 17291
spec 27063 24471 27064
= 4219 69
imp 27066 89
all 27067
imp 27068 89
imp 123 27069
imp 443 27070
imp 428 27071
spec 4236 1 4237
spec 4235 1 27073
spec 27072 1 27074
mp 254 27075 3030
spec 5361 1 5362
mp 5359 27077 5364
mp 254 27078 3030
mp 302 27076 27079
mp 107 27080 17323
mp 27055 27065 27081
= 24471 24471
= 365 1
imp 27084 26431
spec 125 24471 3030
spec 27085 24471 27086
refl 24471
law 27088
mp 27083 27087 27089
mp 378 27082 27090
mp 27055 27057 27091
intro 27092
gen 27093
mp 462 27051 27094
intro 27095
= 445 23817
imp 27097 89
all 27098
imp 27099 89
= 1486 18953
imp 27101 89
all 27102
imp 27103 89
+ 18953 1
= 27105 5
imp 27106 89
all 27107
imp 27108 89
= 1486 5
imp 27110 89
all 27111
imp 27112 89
imp 27109 27113
imp 27104 27114
= 15552 17
imp 27116 89
all 27117
imp 27118 89
= 15552 5
imp 27120 89
all 27121
imp 27122 89
imp 123 27123
imp 27119 27124
all 27125
spec 140 23153 3030
spec 27126 3597 27127
spec 27115 70 27128
+ 161 51
+ 27130 1
= 27131 23817
imp 27132 89
all 27133
imp 27134 89
= 445 27130
imp 27136 89
all 27137
imp 27138 89
+ 1484 51
= 1486 27140
imp 27141 89
all 27142
imp 27143 89
+ 27140 1
= 27145 5
imp 27146 89
all 27147
imp 27148 89
imp 27149 27113
imp 27144 27150
+ 163 51
spec 27126 27152 27127
spec 27151 3597 27153
= 23153 27152
= 444 1
imp 27156 27113
spec 125 23153 3030
spec 27157 27152 27158
= 1 27130
= 27130 1
spec 24006 51 24007
= 27130 17230
refl 27152
law 27164
subst 27163 163 6000 14890 27165
subst 27161 23357 23172 27162 27166
subst 27160 27152 23172 27167 27165
+ 2454 51
= 1 27169
= 27169 1
+ 2454 0
s 27172
= 27173 208
add0 6000
law 27175
refl 23363
law 27177
subst 27174 23362 6000 27176 27178
addS 6000 0
law 27180
subst 27171 23363 25901 27179 27181
refl 23357
law 27183
subst 27170 23357 25901 27182 27184
= 444 208
refl 23153
law 27187
subst 27186 163 6000 14890 27188
subst 27156 25901 23357 27185 27189
subst 27156 23357 23172 27162 27190
subst 27156 23172 27152 27168 27191
mp 27155 27159 27192
mp 27139 27154 27193
+ 161 17
+ 27195 1
= 27196 23817
imp 27197 89
all 27198
imp 27199 89
= 27131 27195
imp 27201 89
all 27202
imp 27203 89
+ 1484 127
= 27145 27205
imp 27206 89
all 27207
imp 27208 89
+ 27205 1
= 27210 5
imp 27211 89
all 27212
imp 27213 89
imp 27214 27149
imp 27209 27215
+ 15550 51
+ 27217 1
= 27218 17
imp 27219 89
all 27220
imp 27221 89
= 27218 5
imp 27223 89
all 27224
imp 27225 89
imp 123 27226
imp 27222 27227
all 27228
+ 163 5
spec 140 27152 3030
spec 27229 27230 27231
spec 27216 3597 27232
= 162 161
imp 27234 89
all 27235
imp 27236 89
+ 1484 1
= 27238 1484
imp 27239 89
all 27240
imp 27241 89
+ 1484 5
= 27145 27243
imp 27244 89
all 27245
imp 27246 89
imp 302 27247
imp 27242 27248
+ 15550 1
= 27250 15550
imp 27251 89
all 27252
imp 27253 89
+ 15550 17
+ 27255 1
+ 15550 5
= 27256 27257
imp 27258 89
all 27259
imp 27260 89
imp 123 27261
imp 27254 27262
all 27263
* 869 583
+ 27265 1
= 27266 127
imp 27267 89
all 27268
imp 27269 89
+ 27265 17
+ 27271 1
= 27272 150
imp 27273 89
all 27274
imp 27275 89
imp 123 27276
imp 27270 27277
all 27278
all 27279
spec 159 163 3030
spec 27280 163 27281
spec 27264 51 27282
spec 27249 5 27283
spec 107 163 3030
mp 27237 27284 27285
mp 443 27286 3030
mp 27204 27233 27287
= 27230 3597
= 27195 1
imp 27290 27214
spec 125 27230 3030
spec 27291 3597 27292
= 1 23817
subst 27294 3597 24130 24280 24278
+ 6000 5
spec 24006 5 24007
= 27195 42
refl 27230
law 27299
subst 27298 163 6000 14890 27300
subst 27290 27296 24130 27297 27301
subst 27290 24130 3597 27295 27302
mp 27289 27293 27303
mp 27200 27288 27304
mp 27135 27194 27305
mp 27100 27129 27306
= 10052 142
imp 27308 89
all 27309
imp 27310 89
= 27105 2237
imp 27312 89
all 27313
imp 27314 89
imp 136 27315
imp 27311 27316
= 10104 583
imp 27318 89
all 27319
imp 27320 89
= 20516 2205
imp 27322 89
all 27323
imp 27324 89
imp 123 27325
imp 27321 27326
all 27327
= 20588 163
imp 27329 89
all 27330
imp 27331 89
imp 123 27332
imp 14501 27333
all 27334
all 27335
spec 172 394 3030
spec 27336 17 27337
spec 27328 5 27338
spec 27317 1 27339
mp 439 27340 3030
mp 123 27341 3030
mp 26953 27307 27342
intro 27343
intro 27344
intro 27345
gen 27346
gen 27347
gen 27348
gen 27349
mp 456 27096 27350
intro 27351
imp 16777 89
imp 2347 268
imp 27353 27354
imp 338 27355
spec 423 5 3030
spec 27356 1 27357
mp 291 27358 3030
= 51 5
spec 26044 5 26045
mp 428 27361 3030
mp 27360 27362 6156
intro 27363
mp 419 27359 27364
spec 26620 1 26621
mp 201 27366 3030
mp 202 27365 27367
intro 27368
intro 27369
intro 27370
gen 27371
gen 27372
mp 433 27352 27373
intro 27374
mp 264 3030 3030
intro 27376
intro 27377
mp 266 3030 27378
intro 27379
dne 27380
spec 263 5 27381
mp 291 27382 3030
mp 419 27383 3030
mp 119 3030 27384
intro 27385
intro 27386
intro 27387
intro 27388
gen 27389
gen 27390
mp 424 27375 27391
intro 27392
= 374 183
imp 27394 89
all 27395
imp 27396 89
= 17979 368
imp 27398 89
all 27399
imp 27400 89
imp 27401 89
imp 27397 27402
imp 27403 89
imp 27404 89
all 27405
imp 27406 89
imp 416 27407
all 27408
= 374 0
imp 27410 89
all 27411
imp 27412 89
= 298 368
imp 27414 89
all 27415
imp 27416 89
imp 27417 89
imp 27413 27418
imp 27419 89
imp 27420 89
all 27421
imp 27422 89
ind 416
spec 27421 0 3030
mp 357 27425 3030
intro 27426
mp 27423 27424 27427
= 374 434
imp 27429 89
all 27430
imp 27431 89
+ 1144 1
= 27433 368
imp 27434 89
all 27435
imp 27436 89
imp 27437 89
imp 27432 27438
imp 27439 89
imp 27440 89
all 27441
imp 27442 89
imp 487 27443
spec 412 5 3030
spec 27444 1 27445
mp 393 27446 3030
mp 410 3030 27447
intro 27448
gen 27449
mp 415 3030 27450
intro 27451
dne 27452
intro 27453
gen 27454
mp 27409 27428 27455
mp 417 27393 27456
intro 27457
= 26886 183
imp 27459 89
all 27460
imp 27461 89
* 18269 18269
= 17979 27463
imp 27464 89
all 27465
imp 27466 89
imp 27467 89
imp 27462 27468
imp 27469 89
spec 408 208 3030
* 587 587
= 7 27472
imp 27473 89
all 27474
imp 27475 89
imp 27476 89
imp 26899 27477
imp 27478 89
= 8 26415
imp 27480 89
all 27481
imp 27482 89
imp 27483 24857
imp 26899 27484
spec 229 24487 3030
spec 27485 6 27486
imp 25434 89
imp 27488 25542
spec 363 6 3030
spec 27489 24487 27490
mp 27402 27491 3030
mp 27462 27487 27492
mp 390 3030 3030
intro 27494
intro 27495
mp 392 3030 27496
intro 27497
dne 27498
mp 390 27493 27499
spec 381 208 3030
subst 27479 24487 6 27500 27501
mp 27470 27471 27502
intro 27503
mp 410 3030 27504
intro 27505
spec 408 1 3030
imp 136 26431
imp 475 27508
= 26637 17
imp 27510 89
all 27511
imp 27512 89
imp 123 26681
imp 27513 27514
all 27515
spec 140 24471 3030
spec 27516 5 27517
spec 27509 6 27518
mp 386 27519 27040
spec 117 5 3030
mp 19926 27520 27521
mp 27397 3030 27522
mp 27401 27523 3030
intro 27524
mp 27404 27507 27525
intro 27526
mp 410 3030 27527
intro 27528
mp 27402 27506 27529
intro 27530
dne 27531
intro 27532
gen 27533
gen 27534
mp 413 27458 27535
intro 27536
spec 107 24471 3030
mp 378 3030 27538
spec 372 1 3030
mp 372 27539 27540
intro 27541
gen 27542
mp 382 27537 27543
intro 27544
s 24471
+ 1 1
+ 27546 27547
= 27548 24487
spec 370 27547 3030
+ 5 5
+ 366 27551
= 27552 1
= 1 368
subst 27554 24487 24673 24923 24920
+ 25112 27547
+ 51 365
+ 27557 27551
= 27558 1
+ 24471 27547
+ 51 27560
+ 365 27551
+ 51 27562
= 27563 298
= 27562 1
+ 24471 1
+ 1 27566
+ 365 5
+ 5 27568
= 27569 8
spec 25120 1 25121
refl 27567
law 27572
subst 27570 27566 24671 27571 27573
spec 24704 1 24705
subst 27565 27567 24672 27574 27575
refl 27561
law 27577
subst 27564 27560 24672 27576 27578
+ 27557 1
= 27580 24540
spec 23207 24471 23208
spec 27581 27547 27582
subst 27559 27561 24673 27579 27583
+ 1 27551
= 27552 27585
= 366 1
= 1 25117
= 25117 1
+ 24471 0
s 27590
+ 365 0
s 27592
= 27593 208
add0 24471
law 27595
refl 27591
law 27597
subst 27594 27590 24471 27596 27598
addS 24471 0
law 27600
subst 27589 27591 27546 27599 27601
refl 25115
law 27603
subst 27588 25115 27546 27602 27604
subst 27587 25115 25112 25122 27605
refl 27548
law 27607
subst 27586 27546 25112 27606 27608
subst 27553 27556 24673 27584 27609
subst 27553 24673 24487 27555 27610
mp 27549 27550 27611
intro 27612
gen 27613
mp 373 27545 27614
intro 27615
mp 201 3030 20642
intro 27617
dne 27618
intro 27619
gen 27620
gen 27621
mp 364 27616 27622
intro 27623
spec 224 5 23040
mp 219 27625 11907
subst 261 1 5 3030 3133
mp 119 3124 27627
mp 123 3030 27628
intro 27629
mp 269 27626 27630
intro 27631
gen 27632
gen 27633
mp 360 27624 27634
intro 27635
+ 344 0
= 27637 0
spec 347 0 3030
= 27637 1
+ 0 0
= 27637 17236
mul0 0
law 27643
refl 27637
law 27645
subst 27642 344 0 27644 27646
subst 27640 27641 0 6218 27647
mp 27638 27639 27648
intro 27649
mp 349 3030 27650
= 25938 350
spec 352 0 3030
= 25938 1
subst 27654 51 350 25799 25942
mp 27652 27653 27655
intro 27656
mp 354 27651 27657
intro 27658
mp 357 27636 27659
intro 27660
= 6030 17
spec 11667 59 3030
* 583 69
= 27664 1
* 8841 5
= 27666 1
= 27666 64
refl 6029
law 27669
subst 27668 2237 127 3030 27670
subst 27667 330 17 3030 27671
= 1 27666
* 583 70
= 8842 27674
spec 21795 5 21796
spec 27675 1 27676
subst 27673 6029 6030 27677 27670
subst 27665 6029 17 27672 27678
mp 27662 27663 27679
intro 27680
mp 11669 3030 27681
intro 27682
gen 27683
mp 333 3030 27684
intro 27685
dne 27686
mp 11635 3030 27687
intro 27688
gen 27689
mp 333 3030 27690
intro 27691
dne 27692
intro 27693
intro 27694
gen 27695
gen 27696
gen 27697
mp 343 27661 27698
intro 27699
spec 280 1 3030
mp 254 27701 3030
mp 268 27702 3030
imp 773 89
imp 254 27704
imp 27705 89
imp 27706 89
imp 510 27707
imp 27708 89
imp 27709 89
all 27710
imp 27711 89
spec 27710 1 3030
spec 295 5 26600
mp 258 27714 3030
spec 5353 5 5354
spec 5361 5 5362
mp 5359 27717 5364
mp 428 27718 3030
mp 443 27716 27719
mp 4248 27720 8948
intro 27721
mp 293 27715 27722
mp 206 27723 10247
intro 27724
mp 4255 10246 27725
mp 302 26030 27726
mp 26026 27727 26036
mp 254 3030 27728
spec 312 1 3030
spec 311 5 27730
mp 258 27731 3030
mp 293 27732 27722
mp 219 27625 27733
mp 269 27734 3030
mp 317 27729 27735
intro 27736
mp 320 12012 27737
intro 27738
mp 323 27713 27739
intro 27740
intro 27741
mp 269 3030 3030
intro 27743
intro 27744
mp 271 3030 27745
intro 27746
dne 27747
mp 269 27742 27748
intro 27749
mp 260 3030 3030
intro 27751
intro 27752
mp 271 3030 27753
intro 27754
dne 27755
mp 260 27750 27756
intro 27757
mp 272 3030 3030
intro 27759
intro 27760
mp 274 3030 27761
intro 27762
dne 27763
mp 272 27758 27764
intro 27765
mp 274 3030 12014
intro 27767
dne 27768
mp 258 27766 27769
intro 27770
mp 275 27771 3030
mp 27712 3030 27772
intro 27773
gen 27774
mp 277 27703 27775
intro 27776
dne 27777
intro 27778
intro 27779
gen 27780
mp 329 27700 27781
intro 27782
= 9457 17
imp 27784 89
all 27785
imp 27786 89
= 128 163
imp 27788 89
all 27789
imp 27790 89
= 143 161
imp 27792 89
all 27793
imp 27794 89
= 162 5
imp 27796 89
all 27797
imp 27798 89
imp 27799 980
imp 27795 27800
spec 19098 70 19099
spec 27801 5 27802
= 143 2237
imp 27804 89
all 27805
imp 27806 89
imp 302 27807
spec 308 17 3030
spec 27808 1 27809
mp 302 27810 10250
mp 27791 27803 27811
imp 4292 27799
spec 125 70 3030
spec 27813 5 27814
mp 288 27815 3030
mp 27787 27812 27816
intro 27817
subst 2346 70 0 4297 10725
mp 292 3030 27819
intro 27820
mp 207 27818 27821
mp 132 3030 27822
intro 27823
gen 27824
mp 290 3030 27825
intro 27826
dne 27827
intro 27828
intro 27829
gen 27830
gen 27831
mp 313 27783 27832
intro 27833
+ 8544 1
= 27835 69
imp 27836 89
all 27837
imp 27838 89
= 25 8544
imp 27840 89
all 27841
imp 27842 89
= 128 22100
imp 27844 89
all 27845
imp 27846 89
+ 22100 1
= 27848 5
imp 27849 89
all 27850
imp 27851 89
imp 27852 136
imp 27847 27853
spec 20786 21299 20787
spec 27854 59 27855
= 5 21299
spec 3122 21299 3123
= 1 8544
refl 21299
law 27860
subst 27859 21299 5 15422 27861
mp 27857 27858 27862
mp 27843 27856 27863
= 27848 163
imp 27865 89
all 27866
imp 27867 89
imp 302 27868
imp 8995 27869
= 162 2237
imp 27871 89
all 27872
imp 27873 89
imp 123 27874
imp 20830 27875
all 27876
spec 26723 5 26724
spec 27877 51 27878
spec 27870 1 27879
mp 4206 27880 4284
mp 302 27881 3030
mp 27839 27864 27882
intro 27883
gen 27884
gen 27885
mp 309 27834 27886
intro 27887
spec 286 1 3030
subst 258 5 0 3030 3030
mp 285 27889 27890
mp 206 3030 27891
intro 27892
intro 27893
intro 27894
gen 27895
gen 27896
mp 297 27888 27897
intro 27898
spec 49 1 3030
= 1 9704
refl 48
law 27902
subst 27901 48 5 3030 27903
subst 2346 48 0 27900 27904
mp 292 3030 27905
intro 27906
gen 27907
mp 284 3030 27908
intro 27909
dne 27910
intro 27911
gen 27912
mp 287 27899 27913
intro 27914
imp 515 89
imp 27916 89
imp 260 27917
imp 27918 89
imp 27919 89
imp 510 27920
imp 27921 89
imp 27922 89
all 27923
imp 27924 89
spec 27923 1 3030
mp 269 27751 3030
intro 27927
mp 272 12012 27928
intro 27929
mp 275 27926 27930
intro 27931
mp 27925 3030 27932
intro 27933
dne 27934
intro 27935
intro 27936
gen 27937
mp 264 26095 27938
intro 27939
mp 267 3030 27940
intro 27941
dne 27942
intro 27943
intro 27944
gen 27945
mp 281 27915 27946
intro 27947
+ 15703 1
= 27949 17233
imp 27950 89
all 27951
imp 27952 89
= 11688 18
imp 27954 89
all 27955
imp 27956 89
imp 27957 1658
all 27958
spec 181 5 3030
spec 27959 1 27960
spec 179 51 27961
= 184 17233
imp 27963 89
all 27964
imp 27965 89
= 27949 183
imp 27967 89
all 27968
imp 27969 89
+ 15705 1
= 27971 394
imp 27972 89
all 27973
imp 27974 89
= 27971 5
imp 27976 89
all 27977
imp 27978 89
imp 3839 27979
imp 27975 27980
+ 15741 1
= 27982 17
imp 27983 89
all 27984
imp 27985 89
= 27982 5
imp 27987 89
all 27988
imp 27989 89
imp 123 27990
imp 27986 27991
all 27992
spec 140 17233 3030
spec 27993 6 27994
spec 27981 17230 27995
= 17233 6
imp 23742 27979
spec 125 17233 3030
spec 27998 6 27999
subst 25487 6 21459 23753 25489
subst 23742 21459 6 28001 23740
mp 27997 28000 28002
mp 27970 27996 28003
= 7 17233
imp 28005 89
all 28006
imp 28007 89
spec 26562 17230 26563
mp 188 28009 3030
= 208 17230
spec 17225 17230 17226
subst 17234 17230 298 17232 17249
subst 17224 298 17230 28013 17258
mp 28011 28012 28014
mp 28008 28010 28015
mp 27966 28004 28016
mp 27953 27962 28017
intro 28018
gen 28019
gen 28020
mp 248 27948 28021
intro 28022
= 236 235
= 235 14861
imp 28025 9162
imp 23714 28026
= 14861 236
imp 28028 1893
imp 1658 28029
all 28030
spec 241 5 3030
spec 28031 17 28032
spec 28027 1 28033
mp 733 28034 26732
* 127 6
= 1 28036
refl 235
law 28038
subst 28037 235 236 3030 28039
mp 28024 28035 28040
subst 515 5 17 28041 6155
mp 37 3030 28042
intro 28043
= 14861 235
imp 28045 12936
imp 147 28046
* 142 208
= 28048 236
imp 28049 9773
imp 11707 28050
all 28051
spec 241 17 3030
spec 28052 5 28053
spec 28047 1 28054
mp 132 28055 3030
mp 237 28056 3030
mp 37 3030 28057
intro 28058
mp 26728 28044 28059
intro 28060
dne 28061
intro 28062
gen 28063
gen 28064
gen 28065
mp 245 28023 28066
intro 28067
= 24917 0
= 142 143
= 1 21473
refl 9507
law 28072
subst 28071 9507 127 9509 28073
subst 28070 0 1 10311 28074
subst 4291 128 17 3030 28075
intro 28076
= 25483 0
= 21937 0
imp 28079 206
spec 233 64 3030
spec 28080 1 28081
+ 8038 5
= 28083 1
= 1 25620
mulS 1 5
law 28086
refl 24917
law 28088
subst 28085 24917 25483 28087 28089
subst 28084 24917 0 3030 28090
mp 28078 28082 28091
mp 206 28077 28092
intro 28093
+ 28036 24917
+ 28036 0
= 28095 28096
+ 1 25620
= 28098 17236
= 25620 0
imp 28099 28100
+ 1 25625
= 28102 13
= 25625 5
imp 28103 28104
all 28105
spec 46 24917 3030
spec 28106 0 28107
spec 28101 28036 28108
* 142 183
+ 28110 25620
= 28111 1
* 128 6
* 11563 183
= 28114 1
* 17 6
* 127 183
= 28117 1
+ 28110 0
= 1 28119
add0 28036
law 28121
refl 28096
law 28123
subst 28120 28096 28036 28122 28124
= 1 28110
refl 28036
law 28127
subst 28126 28036 28116 3030 28128
subst 28118 28036 28096 28125 28129
* 1 183
= 28114 28131
refl 28113
law 28133
subst 28132 128 17 3030 28134
subst 28115 28116 28096 28130 28135
+ 6000 127
+ 64 28137
+ 1 28138
= 1 28114
* 11218 21459
+ 5 142
* 28142 15684
= 28143 1
+ 1 64
+ 28145 28137
+ 23983 1
+ 5 21937
= 28147 28148
spec 22 64 21249
spec 28149 28137 28150
* 1 21459
* 127 21459
+ 28152 28153
* 5 15684
* 142 15684
+ 28155 28156
= 28157 1
+ 28145 28153
+ 23983 28156
= 28160 28147
= 28156 1
+ 127 6000
spec 5945 6000 5946
+ 22100 163
+ 8576 161
= 28166 1
+ 127 163
+ 142 161
= 28169 143
refl 28168
law 28171
subst 28170 163 6000 14890 28172
= 28166 24268
spec 53 127 3030
refl 28165
law 28176
subst 28174 22100 127 28175 28177
subst 28167 28168 28163 28173 28178
* 142 298
+ 8576 1245
= 28180 28181
spec 24053 51 24054
spec 28182 5 28183
subst 28162 28165 28163 28179 28184
subst 28162 28163 28137 28164 28185
refl 28159
law 28187
subst 28161 28153 28137 28186 28188
+ 1 28156
= 28157 28190
= 28155 1
+ 52 64
+ 21299 8038
+ 1 8038
= 28194 28195
refl 28193
law 28197
subst 28196 52 1 21359 28198
spec 21366 5 21367
subst 28192 28193 28145 28199 28200
refl 28154
law 28202
subst 28191 28152 28145 28201 28203
subst 28158 28159 28146 28189 28204
* 28142 1
+ 59 1245
= 28206 28207
spec 79 127 21377
spec 28208 21459 28209
subst 28144 28154 28146 28205 28210
subst 28144 28146 28139 28151 28211
* 11218 6
* 28142 183
= 28214 28206
refl 28213
law 28216
subst 28215 6 21459 23753 28217
spec 5945 1 5946
subst 28132 128 11218 28219 28134
subst 28115 28213 28141 28218 28220
subst 28115 28141 28139 28212 28221
subst 28140 28113 28139 28222 28134
+ 28137 28145
+ 2454 142
+ 28225 23983
= 28226 1
+ 64 127
+ 1 28228
+ 6000 28229
+ 8038 142
+ 5 28231
+ 2454 28232
= 28233 1
+ 6000 28228
+ 1 28235
+ 2454 28231
+ 5 28237
= 28238 8
+ 2454 21937
+ 8038 23192
= 28240 28241
spec 24160 64 24161
spec 28242 127 28243
refl 28236
law 28245
subst 28239 28235 28138 28244 28246
spec 24160 1 24161
spec 23194 28228 28248
subst 28234 28236 28139 28247 28249
+ 127 28145
+ 6000 28251
+ 142 23983
+ 2454 28253
= 28254 23192
= 28253 1
+ 127 64
+ 1 28257
+ 142 8038
+ 5 28259
= 28260 8
spec 5945 64 5946
refl 28258
law 28263
subst 28261 28257 28228 28262 28264
spec 15736 64 21706
subst 28256 28258 28229 28265 28266
refl 28252
law 28268
subst 28255 28251 28229 28267 28269
+ 28225 1
+ 2454 143
= 28271 28272
+ 1141 5
+ 28274 1
= 28275 24156
all 28276
spec 23 6000 3030
spec 28277 127 28278
spec 28273 28145 28279
subst 28227 28252 28230 28270 28280
subst 28227 28230 28139 28250 28281
+ 28137 24917
+ 28225 25620
= 28284 28271
= 25620 1
= 25620 59
subst 28287 6 21459 23753 28089
subst 28286 28152 28145 28201 28288
refl 28283
law 28290
subst 28285 24917 28145 28289 28291
= 28111 28098
= 28110 1
= 28110 1245
subst 28295 6 21459 23753 28128
subst 28294 28153 28137 28186 28296
refl 28095
law 28298
subst 28293 28036 28137 28297 28299
subst 28112 28283 28224 28292 28300
subst 28112 28224 28139 28282 28301
subst 28112 28139 28113 28223 28302
subst 28112 28113 28096 28136 28303
mp 28097 28109 28304
mp 28069 28094 28305
mp 12936 3030 28306
intro 28307
gen 28308
mp 131 3030 28309
intro 28310
dne 28311
intro 28312
intro 28313
gen 28314
gen 28315
gen 28316
mp 242 28068 28317
intro 28318
+ 5 208
= 28320 0
= 208 0
imp 28321 28322
imp 232 28323
all 28324
= 17236 0
imp 28326 1756
ind 232
mp 28327 28328 10307
= 9 0
nz 8
law 28331
s 18
= 28333 1
+ 17 6
= 1 28335
addS 5 1
law 28337
refl 28320
law 28339
subst 28336 28320 9 28338 28340
subst 28334 28320 0 3030 28341
mp 28330 28332 28342
intro 28343
dne 28344
intro 28345
intro 28346
gen 28347
mp 28325 28329 28348
gen 28349
mp 234 28319 28350
intro 28351
spec 16520 1 16521
spec 3841 5 28353
spec 18256 1 18257
mp 123 28355 3030
mp 202 28356 3030
mp 201 28354 28357
mp 219 28358 3030
mp 19333 19334 28359
intro 28360
dne 28361
intro 28362
intro 28363
gen 28364
gen 28365
mp 230 28352 28366
intro 28367
mp 207 25232 3030
spec 437 1 3030
+ 434 5
= 28371 1
= 1 148
refl 150
law 28374
subst 28373 150 17 3030 28375
subst 1993 17 150 28376 10347
= 28371 143
+ 51 11218
+ 127 208
+ 142 6
= 1 28381
= 28381 1
+ 142 21459
= 28384 1
+ 51 11563
= 28386 298
refl 15732
law 28388
subst 28387 128 11218 28219 28389
+ 142 298
+ 51 143
= 28391 28392
spec 21698 51 21699
spec 28393 1 28394
subst 28385 15732 28379 28390 28395
= 28381 143
refl 28380
law 28398
subst 28397 208 298 17258 28399
subst 28383 15731 28379 28396 28400
subst 28382 28380 28379 28401 28399
+ 15686 1
+ 15729 5
= 28404 1
+ 15729 1
= 28406 28392
spec 23207 127 23208
spec 28407 1 28408
subst 28405 15732 28379 28390 28409
= 28371 13
refl 480
law 28412
subst 28411 394 15686 22260 28413
subst 28372 28403 28379 28410 28414
subst 28372 28379 28380 28402 28415
subst 28378 208 5 12151 28416
subst 28372 150 17 28377 28417
mp 3832 28370 28418
intro 28419
mp 439 3030 28420
intro 28421
gen 28422
mp 211 28369 28423
intro 28424
dne 28425
mp 3835 3030 28426
intro 28427
= 127 128
subst 28429 0 1 10311 15460
subst 6197 25 5 3030 28430
mp 37 3030 28431
intro 28432
dne 28433
mp 3835 3030 28434
intro 28435
mp 207 28428 28436
intro 28437
dne 28438
mp 3835 3030 28439
intro 28440
gen 28441
mp 122 3030 28442
intro 28443
dne 28444
intro 28445
intro 28446
gen 28447
gen 28448
mp 226 28368 28449
intro 28450
= 8 183
imp 28452 89
all 28453
imp 28454 89
imp 361 28455
all 28456
imp 221 28457
all 28458
imp 112 89
imp 28460 2094
all 28461
ind 221
mp 112 3030 3847
intro 28464
dne 28465
intro 28466
gen 28467
mp 28462 28463 28468
spec 190 1 3030
spec 189 17 28470
spec 26729 1 3030
imp 980 9993
spec 190 17 3030
spec 28473 1 28474
mp 136 28475 3030
subst 9969 208 5 12151 28476
mp 3835 3030 28477
intro 28478
mp 648 28472 28479
mp 644 28471 28480
subst 25607 208 5 12151 28481
mp 9025 3030 28482
intro 28483
gen 28484
mp 211 28369 28485
intro 28486
dne 28487
mp 28455 3030 28488
intro 28489
spec 112 6 3030
subst 25542 0 1 10311 28491
mp 28455 3030 28492
intro 28493
mp 207 28490 28494
intro 28495
dne 28496
intro 28497
gen 28498
intro 28499
gen 28500
mp 28459 28469 28501
mp 222 28451 28502
intro 28503
imp 28322 89
= 6 208
imp 28506 89
all 28507
imp 28508 89
imp 28505 28509
imp 213 28510
all 28511
= 0 208
imp 28513 89
all 28514
imp 28515 89
imp 1765 28516
ind 213
dne 13951
intro 28519
mp 28517 28518 28520
= 208 208
spec 28507 1 3030
refl 208
law 28524
mp 28522 28523 28525
intro 28526
intro 28527
intro 28528
gen 28529
mp 28512 28521 28530
mp 214 28504 28531
intro 28532
mp 201 28354 3030
spec 125 1 3030
spec 124 5 28535
subst 515 5 1 3030 6155
mp 261 28536 28537
mp 219 28534 28538
mp 19333 19334 28539
intro 28540
intro 28541
gen 28542
gen 28543
mp 205 28533 28544
intro 28545
nz 1
law 28547
= 28320 10727
+ 1 6
= 28550 17236
= 6 0
imp 28551 28552
+ 1 183
= 28554 13
= 183 5
imp 28555 28556
all 28557
spec 46 208 3030
spec 28558 0 28559
spec 28553 5 28560
= 28335 1
= 1 15454
refl 10727
law 28564
subst 28563 10727 5 10729 28565
subst 23724 5 10727 28566 3030
+ 17 21459
= 28568 1
+ 17 298
= 28570 23733
spec 21542 51 21543
spec 28571 1 28572
subst 28569 22710 23721 23731 28573
= 28335 25
subst 28575 208 298 17258 28340
subst 28562 22709 23721 28574 28576
subst 28562 23721 7 23758 28577
subst 28562 7 10727 28567 28578
mp 28549 28561 28579
mp 28322 28548 28580
mp 89 3030 28581
intro 28582
gen 28583
mp 194 3030 28584
intro 28585
dne 28586
intro 28587
gen 28588
mp 197 28546 28589
intro 28590
spec 10027 1 3030
+ 394 5
= 28593 208
= 1 150
refl 25
law 28596
subst 28595 25 5 3030 28597
subst 515 5 25 28598 6155
= 28593 1
+ 51 42
s 25
s 150
= 1 28603
= 28603 1
+ 42 51
+ 11183 51
= 28607 1
+ 1 15684
spec 22711 17 22713
+ 1 15703
+ 5 15705
= 28612 8
refl 28611
law 28614
subst 28613 15703 15684 15704 28615
+ 11183 1
= 28617 21540
spec 22 17 21249
spec 28618 51 28619
subst 28608 28611 28609 28616 28620
subst 28608 28609 28601 28610 28621
s 42
= 1 28607
+ 42 0
s 28625
+ 11183 0
s 28627
= 28628 208
add0 42
law 28630
refl 28626
law 28632
subst 28629 28625 42 28631 28633
addS 42 0
law 28635
subst 28608 28626 28623 28634 28636
refl 28606
law 28638
subst 28624 28606 28623 28637 28639
= 28603 208
refl 28602
law 28642
subst 28641 25 42 11221 28643
subst 28605 28623 28606 28640 28644
subst 28605 28606 28601 28622 28645
subst 28604 28602 28601 28646 28643
+ 15686 5
= 28648 1
+ 51 150
= 28650 298
refl 23733
law 28652
subst 28651 25 42 11221 28653
= 28403 15732
spec 23207 17 23208
spec 28655 1 28656
subst 28649 23733 28601 28654 28657
= 28593 13
refl 184
law 28660
subst 28659 183 15684 15720 28661
subst 28600 23732 28601 28658 28662
subst 28600 28601 28602 28647 28663
subst 28594 25 5 28599 28664
mp 185 28592 28665
intro 28666
mp 10029 3030 28667
intro 28668
gen 28669
mp 122 3030 28670
intro 28671
dne 28672
intro 28673
gen 28674
gen 28675
mp 191 28591 28676
intro 28677
spec 145 1 3030
+ 128 5
= 28680 18
= 11688 128
= 11563 127
imp 28682 28683
= 18805 8
= 18804 5
imp 28685 28686
all 28687
spec 40 128 3030
spec 28688 17 28689
spec 28684 5 28690
+ 11563 17
= 28692 1
+ 1 11183
+ 148 5
= 1 28695
= 28695 1
+ 4496 5
= 28698 1
+ 5 11218
spec 32 127 21558
+ 17 11563
= 28702 25
refl 21540
law 28704
subst 28703 128 11218 28219 28705
+ 4496 1
+ 17 143
= 28707 28708
spec 21207 127 21208
spec 28709 1 28710
subst 28699 21540 28700 28706 28711
subst 28699 28700 28694 28701 28712
= 28695 13
refl 174
law 28715
subst 28714 150 11183 11507 28716
subst 28697 28617 28694 28713 28717
subst 28696 174 28694 28718 28716
+ 11218 5
+ 28142 17
= 28721 1
+ 1 150
+ 5 148
= 28724 8
refl 28723
law 28726
subst 28725 150 11183 11507 28727
+ 28142 1
= 28729 15735
spec 22 127 21249
spec 28730 5 28731
subst 28722 28723 28694 28728 28732
= 28692 42
refl 28680
law 28735
subst 28734 128 11218 28219 28736
subst 28693 28720 28694 28733 28737
subst 28693 28694 174 28719 28738
subst 28693 174 18 3030 28739
mp 28681 28691 28740
mp 129 28679 28741
intro 28742
mp 147 3030 28743
intro 28744
gen 28745
mp 177 3030 28746
intro 28747
dne 28748
intro 28749
gen 28750
gen 28751
gen 28752
mp 182 28678 28753
intro 28754
= 27238 161
imp 28756 89
all 28757
imp 28758 89
= 27250 1484
imp 28760 89
all 28761
imp 28762 89
+ 6000 1245
+ 1484 28764
= 28765 161
spec 28761 28764 3030
+ 2454 64
+ 15550 28768
= 28769 1420
= 1 7102
refl 825
law 28772
subst 28771 825 142 3030 28773
subst 2951 142 825 28774 10151
* 7102 5
+ 2454 28776
+ 15550 28777
* 7102 1
= 28778 28779
= 1 11563
refl 128
law 28782
subst 28781 128 17 3030 28783
subst 1993 17 128 28784 10347
= 28778 1
+ 6000 1141
+ 10208 28787
+ 64 28788
* 825 128
* 7102 11563
= 1 28791
= 28791 1
+ 5 583
* 28794 11218
+ 17 862
* 28796 28142
= 28797 1
+ 64 6000
+ 10208 1141
+ 28799 28800
+ 8038 2454
+ 1350 8701
+ 28802 28803
= 28804 1
+ 6000 28800
+ 64 28806
+ 2454 28803
+ 8038 28808
= 28809 21937
+ 2454 21177
+ 1350 23192
= 28811 28812
spec 24160 10208 24161
spec 28813 1141 28814
refl 28807
law 28816
subst 28810 28806 28788 28815 28817
+ 28802 1
= 28819 28241
spec 22047 6000 22048
spec 28820 28800 28821
subst 28805 28807 28789 28818 28822
* 5 11218
* 583 11218
+ 28824 28825
* 17 28142
* 862 28142
+ 28827 28828
= 28829 1
+ 28799 28825
+ 28802 28828
= 28832 28819
= 28828 1
+ 1612 1484
+ 5985 15550
= 28836 1
+ 10208 1484
+ 1350 15550
= 28839 21177
spec 21767 127 21768
refl 28838
law 28842
subst 28840 1484 1141 28841 28843
+ 1 15550
= 28836 28845
refl 28835
law 28847
subst 28846 1612 10208 21769 28848
subst 28837 28838 28800 28844 28849
* 862 8
+ 5985 1837
= 28851 28852
spec 11958 1 11959
spec 28853 127 28854
subst 28834 28835 28800 28850 28855
refl 28831
law 28857
subst 28833 28825 28800 28856 28858
+ 1 28828
= 28829 28860
= 28827 1
+ 59 6000
+ 69 2454
= 28864 24005
refl 28863
law 28866
subst 28865 59 64 8050 28867
spec 21315 1 21316
spec 72 127 28869
subst 28862 28863 28799 28868 28870
refl 28826
law 28872
subst 28861 28824 28799 28871 28873
subst 28830 28831 28801 28859 28874
* 28796 1
+ 70 1837
= 28876 28877
* 150 1
+ 330 59
= 28879 28880
all 28881
spec 80 5 3030
spec 28882 583 28883
spec 28878 11218 28884
subst 28798 28826 28801 28875 28885
subst 28798 28801 28789 28823 28886
* 28794 128
* 28796 11563
= 28889 28876
refl 28888
law 28891
subst 28890 128 11218 28219 28892
* 1 11563
= 28791 28894
spec 11290 5 11291
refl 28790
law 28897
subst 28895 825 28794 28896 28898
subst 28793 28888 28795 28893 28899
subst 28793 28795 28789 28887 28900
subst 28792 28790 28789 28901 28898
+ 10208 6000
+ 64 28903
+ 1141 28904
+ 1350 2454
+ 8038 28906
+ 8701 28907
= 28908 1
+ 1141 28903
+ 64 28910
+ 8701 28906
+ 8038 28912
= 28913 21937
= 28912 1
+ 1141 6000
+ 10208 28916
+ 8701 2454
+ 1350 28918
= 28919 21177
+ 8701 1
+ 1 8701
= 28921 28922
spec 15 1141 3030
spec 28923 6000 28924
refl 28917
law 28926
subst 28920 28916 28787 28925 28927
+ 8701 21177
+ 1350 28921
= 28929 28930
+ 8799 8
+ 8799 1
+ 5 28933
= 28932 28934
all 28935
spec 34 1141 3030
spec 28936 10208 28937
spec 28931 6000 28938
subst 28915 28917 28788 28928 28939
refl 28911
law 28941
subst 28914 28910 28788 28940 28942
+ 8701 21937
+ 8038 28921
= 28944 28945
spec 28936 64 28937
spec 28946 28903 28947
subst 28909 28911 28789 28943 28948
* 825 1
+ 6000 28950
+ 1141 28951
+ 8701 28777
= 28953 28921
= 28777 1
+ 64 10208
+ 6000 28956
+ 8038 1350
+ 2454 28958
= 28959 1
+ 6000 10208
+ 64 28961
+ 2454 1350
+ 8038 28963
= 28964 21937
spec 24006 10208 24007
refl 28962
law 28967
subst 28965 28961 28903 28966 28968
spec 28242 10208 28243
subst 28960 28962 28904 28969 28970
= 28777 23192
= 28776 1
* 28794 1
* 28796 5
= 28975 1
+ 59 1612
+ 69 5985
= 28978 1
+ 64 1612
+ 8038 5985
= 28981 21937
refl 28980
law 28983
subst 28982 1612 10208 21769 28984
= 28978 11927
refl 28977
law 28987
subst 28986 59 64 8050 28988
subst 28979 28980 28956 28985 28989
spec 28878 1 28884
subst 28976 28977 28956 28990 28991
= 28776 64
refl 28950
law 28994
subst 28993 825 28794 28896 28995
subst 28973 28974 28956 28992 28996
refl 28951
law 28998
subst 28972 28950 28956 28997 28999
subst 28955 28957 28904 28971 29000
refl 28952
law 29002
subst 28954 28951 28904 29001 29003
+ 1 28777
= 28778 29005
+ 1484 28951
refl 29007
law 29008
subst 29006 1484 1141 28841 29009
subst 28786 28952 28905 29004 29010
subst 28786 28905 28789 28949 29011
subst 28786 28789 28790 28902 29012
subst 28780 128 17 28785 29013
subst 28770 825 142 28775 29014
mp 28766 28767 29015
intro 29016
mp 28763 3030 29017
intro 29018
gen 29019
mp 131 3030 29020
intro 29021
dne 29022
mp 28759 3030 29023
intro 29024
gen 29025
mp 146 3030 29026
intro 29027
dne 29028
intro 29029
intro 29030
gen 29031
gen 29032
gen 29033
gen 29034
mp 173 28755 29035
intro 29036
= 4424 148
imp 29038 89
all 29039
imp 29040 89
= 4466 4423
imp 29042 89
all 29043
imp 29044 89
+ 4423 8
= 29046 148
spec 29043 8 3030
+ 1487 18
= 29049 11218
+ 7102 1
= 29049 29051
= 29049 1
+ 5 4456
+ 1 29054
+ 825 128
+ 7102 11563
= 1 29057
= 29057 1
+ 28794 11218
+ 28796 28142
= 29061 1
+ 1 4456
+ 5 29063
spec 32 4456 21558
+ 583 11218
+ 5 29066
+ 862 28142
+ 17 29068
= 29069 25
= 29068 1
+ 1 4423
+ 5 1487
= 29073 8
spec 11290 127 11291
refl 29072
law 29076
subst 29074 4423 4456 29075 29077
+ 869 8
+ 5 2551
= 29079 29080
all 29081
spec 34 583 3030
spec 29082 1 29083
spec 11174 127 29084
subst 29071 29072 29063 29078 29085
refl 29067
law 29087
subst 29070 29066 29063 29086 29088
+ 28796 1
+ 17 1786
= 29090 29091
spec 21207 583 21208
spec 29092 11218 29093
subst 29062 29067 29064 29089 29094
subst 29062 29064 29055 29065 29095
+ 28794 128
+ 28796 11563
= 29098 29090
refl 29097
law 29100
subst 29099 128 11218 28219 29101
+ 1 11563
= 29057 29103
refl 29056
law 29105
subst 29104 825 28794 28896 29106
subst 29059 29097 29060 29102 29107
subst 29059 29060 29055 29096 29108
subst 29058 29056 29055 29109 29106
+ 4456 13
+ 4467 11627
= 29112 1
+ 1 28794
+ 127 29114
+ 5 28796
+ 142 29116
= 29117 1
+ 127 28794
+ 1 29119
+ 142 28796
+ 5 29121
= 29122 8
+ 142 25
= 29124 28708
spec 21698 5 21699
spec 29125 583 29126
refl 29120
law 29128
subst 29123 29119 29054 29127 29129
spec 15736 28794 21706
subst 29118 29120 29055 29130 29131
+ 583 13
+ 127 29133
+ 862 11627
+ 142 29135
= 29136 143
= 29135 1
+ 1 825
+ 5 7102
= 29140 8
refl 29139
law 29142
subst 29141 825 28794 28896 29143
spec 11174 5 29084
subst 29138 29139 29114 29144 29145
refl 29134
law 29147
subst 29137 29133 29114 29146 29148
+ 142 1786
= 4472 29150
= 11699 21695
all 29152
spec 23 127 3030
spec 29153 583 29154
spec 29151 13 29155
subst 29113 29134 29115 29149 29156
subst 29113 29115 29055 29132 29157
+ 4456 8
+ 4467 18
= 29160 4472
refl 29159
law 29162
subst 29161 8 13 11653 29163
+ 1 18
= 29049 29165
refl 29046
law 29167
subst 29166 4423 4456 29075 29168
subst 29053 29159 29111 29164 29169
subst 29053 29111 29055 29158 29170
subst 29053 29055 29056 29110 29171
subst 29052 128 17 28785 29172
subst 29050 825 142 28775 29173
mp 29047 29048 29174
intro 29175
mp 29045 3030 29176
intro 29177
gen 29178
mp 131 3030 29179
intro 29180
dne 29181
mp 29041 3030 29182
intro 29183
gen 29184
mp 146 3030 29185
intro 29186
dne 29187
intro 29188
intro 29189
gen 29190
gen 29191
gen 29192
gen 29193
mp 160 29037 29194
intro 29195
= 15734 17
spec 10011 8 3030
+ 583 18
= 29199 1
= 29199 13
= 1 18804
subst 29202 11563 127 3030 18922
subst 2000 127 11563 29203 17525
+ 1 28142
+ 18804 5
= 1 29206
= 29206 1
+ 19102 5
= 29209 1
+ 5 5944
spec 32 142 21558
+ 17 825
= 29213 25
spec 4506 1 4507
refl 15735
law 29216
subst 29214 143 5944 29215 29217
+ 19102 1
+ 17 1673
= 29219 29220
spec 21207 142 21208
spec 29221 1 29222
subst 29210 15735 29211 29218 29223
subst 29210 29211 29205 29212 29224
= 29206 13
spec 4506 5 4507
refl 11688
law 29228
subst 29226 11563 28142 29227 29229
subst 29208 28729 29205 29225 29230
subst 29207 11688 29205 29231 29229
+ 142 13
+ 583 11627
= 29234 1
+ 5 18804
= 29236 8
refl 29103
law 29238
subst 29237 11563 28142 29227 29239
spec 11175 1 11176
spec 21697 5 29241
subst 29235 29103 29205 29240 29242
= 29199 1673
refl 15734
law 29245
subst 29244 8 13 11653 29246
subst 29200 29233 29205 29243 29247
subst 29200 29205 11688 29232 29248
subst 29201 11563 127 29204 29249
subst 29200 128 17 28785 29250
mp 29197 29198 29251
intro 29252
mp 10013 3030 29253
intro 29254
gen 29255
mp 131 3030 29256
intro 29257
dne 29258
mp 1658 3030 29259
intro 29260
gen 29261
mp 131 3030 29262
intro 29263
dne 29264
intro 29265
intro 29266
gen 29267
gen 29268
gen 29269
mp 141 29196 29270
intro 29271
= 10727 1
spec 121 0 3030
= 15454 1
subst 29275 5 1 3030 10729
mp 29273 29274 29276
intro 29277
intro 29278
gen 29279
gen 29280
mp 126 29272 29281
intro 29282
= 17230 208
spec 115 51 3030
= 1 6
subst 29286 208 298 17258 28525
subst 17235 298 208 29287 17232
mp 29284 29285 29288
intro 29289
gen 29290
mp 118 29283 29291
intro 29292
spec 110 1 3030
mp 3 29294 9702
intro 29295
gen 29296
mp 113 29293 29297
intro 29298
= 17236 1
spec 105 0 3030
mp 29300 29301 17241
intro 29302
gen 29303
mp 108 29299 29304
intro 29305
* 1 0
= 29307 0
spec 100 0 3030
mul0 1
law 29310
mp 29308 29309 29311
intro 29312
gen 29313
mp 103 29306 29314
intro 29315
spec 95 1 3030
mp 56 29317 12701
intro 29318
gen 29319
mp 98 29316 29320
intro 29321
spec 90 51 3030
mp 53 29323 21359
intro 29324
gen 29325
mp 93 29322 29326
intro 29327
* 69 208
* 17 236
= 29329 29330
imp 84 29331
all 29332
* 59 0
* 5 29307
= 29334 29335
ind 84
* 69 0
= 29338 1
= 4264 70
= 1 10293
refl 29307
law 29342
subst 29341 29307 0 29311 29343
refl 10293
law 29345
subst 29340 0 29307 29344 29346
= 1 4264
mul0 5
law 29349
subst 29348 10293 0 29350 29346
subst 4254 10293 29335 29347 29351
mul0 59
law 29353
subst 29339 0 29335 29352 29354
mp 29336 29337 29355
* 707 6
= 29357 1
+ 82 69
* 707 5
+ 29360 707
= 29361 1
+ 83 69
+ 24401 707
= 29364 1
+ 59 5
* 17 29366
+ 69 17
* 127 29368
= 29369 330
= 1 28116
mulS 5 1
law 29372
refl 236
law 29374
subst 29371 236 29366 29373 29375
refl 29367
law 29377
subst 29370 29366 236 29376 29378
= 1 29369
* 127 2107
+ 24401 330
= 29381 29382
spec 22112 59 22113
spec 29383 5 29384
subst 29380 29367 29363 29385 29378
subst 29365 29367 29330 29379 29386
= 29361 23533
refl 29359
law 29389
subst 29388 82 83 3030 29390
subst 29362 29363 29330 29387 29391
mulS 69 1
law 29393
subst 29358 29359 29330 29392 29394
intro 29395
gen 29396
mp 29333 29356 29397
gen 29398
gen 29399
mp 87 29328 29400
intro 29401
* 2650 5
= 29403 1
* 1 18
* 5 2650
= 29406 1
+ 1707 64
+ 6000 8038
= 29409 1
+ 70 64
+ 163 8038
= 29412 9457
spec 66 1 3030
spec 65 5 29414
refl 29411
law 29416
subst 29413 64 59 29415 29417
= 29409 28195
spec 65 17 29414
refl 29408
law 29421
subst 29419 1707 70 29420 29422
subst 29410 29411 77 29418 29423
* 5 128
+ 6000 59
= 29425 29426
spec 73 17 21351
spec 29427 5 29428
subst 29407 29408 77 29424 29429
* 2650 1
* 1 2650
= 29431 29432
spec 66 18 3030
spec 29433 1 29434
subst 29404 29405 77 29430 29435
gen 29436
gen 29437
gen 29438
mp 81 29402 29439
intro 29440
* 17 28320
+ 69 235
= 29442 29443
imp 72 29444
all 29445
* 5 17236
+ 59 10293
= 29447 29448
ind 72
* 17 10727
= 29451 1
= 69 1
+ 59 0
+ 69 0
= 29455 2107
refl 29454
law 29457
subst 29456 0 10293 29351 29458
= 1 29455
add0 59
law 29461
subst 29460 29454 59 29462 29458
subst 29453 29454 29448 29459 29463
= 29451 70
refl 29447
law 29466
subst 29465 17236 1 17241 29467
subst 29452 59 29448 29464 29468
mp 29449 29450 29469
* 127 28335
= 29471 1
* 17 9
* 127 28333
= 29474 1
+ 68 17
* 127 18
+ 29477 127
= 29478 1
+ 71 17
+ 707 163
+ 29481 127
= 29482 1
+ 70 17
+ 69 29484
+ 163 127
+ 707 29486
= 29487 2300
mulS 17 1
law 29489
subst 28037 235 29484 29490 28039
refl 29485
law 29492
subst 29488 29484 235 29491 29493
+ 29481 1
+ 707 9457
= 29495 29496
+ 9754 1
+ 2331 8
= 29498 29499
all 29500
spec 23 69 3030
spec 29501 70 29502
spec 29497 17 29503
subst 29483 29485 29443 29494 29504
= 29478 11218
refl 29476
law 29507
subst 29506 68 71 3030 29508
subst 29479 29480 29443 29505 29509
mulS 17 8
law 29511
subst 29475 29476 29443 29510 29512
= 29471 330
refl 29442
law 29515
subst 29514 28320 9 28338 29516
subst 29472 29473 29443 29513 29517
intro 29518
gen 29519
mp 29446 29470 29520
gen 29521
gen 29522
mp 75 29441 29523
intro 29524
= 236 25250
imp 65 29526
all 29527
= 29307 48
ind 65
= 10293 1
subst 27901 48 0 27900 27903
subst 29531 0 48 29532 29311
mp 29529 29530 29533
= 28116 1
= 29368 1
+ 64 5
* 6 17
= 1 29538
spec 62 1 3030
spec 61 5 29540
refl 25250
law 29542
subst 29539 25250 29537 29541 29543
= 29368 42
refl 29366
law 29546
subst 29545 59 64 3030 29547
subst 29536 29537 25250 29544 29548
subst 29535 29366 25250 29549 29373
intro 29550
gen 29551
mp 29528 29534 29552
gen 29553
mp 67 29525 29554
intro 29555
* 6 208
+ 236 208
= 29557 29558
imp 61 29559
all 29560
+ 29307 0
= 25368 29562
ind 61
= 25372 1
+ 10293 0
= 1 29566
add0 29307
law 29568
refl 29562
law 29570
subst 29567 29562 29307 29569 29571
subst 4254 29307 29562 29572 29344
subst 29565 0 29562 29573 25376
mp 29563 29564 29574
* 183 6
= 29576 1
+ 10042 183
= 29578 1
+ 60 6
+ 69 5
+ 29581 183
= 29582 1
+ 60 5
s 29584
+ 29581 17
s 29586
= 29587 1
+ 29366 1
s 29589
+ 29368 5
s 29591
= 29592 1
+ 29366 208
+ 29368 6
= 29595 28550
refl 29594
law 29597
subst 29596 29366 236 29376 29598
= 1 29595
addS 29366 1
law 29601
subst 29600 29594 29590 29602 29598
subst 29593 29594 29558 29599 29603
= 29587 208
+ 29581 1
+ 2107 5
= 29606 29607
+ 795 1
+ 2300 5
= 29609 29610
all 29611
spec 29 59 3030
spec 29612 1 29613
spec 29608 5 29614
refl 29585
law 29616
subst 29605 29584 29589 29615 29617
subst 29588 29590 29558 29604 29618
addS 60 5
law 29620
subst 29583 29585 29558 29619 29621
= 29578 28554
subst 29623 58 60 3030 25496
subst 29579 29580 29558 29622 29624
mulS 6 1
law 29626
subst 29577 25494 29558 29625 29627
intro 29628
gen 29629
mp 29561 29575 29630
gen 29631
mp 63 29556 29632
intro 29633
* 51 208
= 29635 208
imp 56 29636
all 29637
* 51 0
= 29639 0
ind 56
mul0 51
law 29642
mp 29640 29641 29643
* 51 6
= 29645 1
+ 55 51
+ 549 51
= 29648 1
+ 55 0
s 29650
+ 549 0
s 29652
= 29653 1
subst 17251 55 1 3030 17253
= 29653 208
add0 55
law 29657
refl 29651
law 29659
subst 29656 29650 55 29658 29660
subst 29654 17220 208 29655 29661
addS 55 0
law 29663
subst 29649 29651 208 29662 29664
mulS 51 1
law 29666
subst 29646 29647 208 29665 29667
intro 29668
gen 29669
mp 29638 29644 29670
mp 57 29634 29671
intro 29672
= 21299 1
+ 29307 1
+ 10293 5
= 29676 1
= 29676 13
refl 29675
law 29679
subst 29678 29307 0 29311 29680
subst 29677 2 1 9702 29681
mulS 1 0
law 29683
subst 29674 29675 1 29682 29684
gen 29685
mp 54 29673 29686
intro 29687
* 0 208
= 29689 0
imp 49 29690
all 29691
= 344 0
ind 49
mp 29693 29694 27644
* 0 6
= 29696 1
+ 48 0
+ 9704 0
= 29699 1
add0 48
law 29701
subst 29700 48 0 3030 29702
mulS 0 1
law 29704
subst 29697 29698 0 29703 29705
intro 29706
gen 29707
mp 29692 29695 29708
mp 50 29688 29709
intro 29710
= 128 25
imp 29712 12936
= 143 8
imp 29714 9773
all 29715
spec 40 17 3030
spec 29716 5 29717
spec 29713 1 29718
= 150 1
= 11183 1
spec 14 5 17231
subst 29721 13 8 29722 3030
subst 29720 42 8 29723 11221
mp 36 29719 29724
intro 29725
gen 29726
gen 29727
gen 29728
mp 47 29711 29729
intro 29730
+ 17 208
= 29732 28320
imp 29733 37
imp 38 29734
all 29735
= 10727 17236
imp 29737 119
ind 38
subst 29275 17236 1 17241 3030
subst 2346 10727 1 29740 28566
intro 29741
mp 29738 29739 29742
= 28602 9
inj 25 8
law 29745
+ 127 6
= 29747 1
subst 29748 28320 9 28338 3030
= 1 29747
addS 17 1
law 29751
refl 29732
law 29753
subst 29750 29732 28602 29752 29754
subst 28605 29732 9 29749 29755
mp 29744 29746 29756
mp 36 3030 29757
intro 29758
intro 29759
gen 29760
mp 29736 29743 29761
gen 29762
gen 29763
mp 41 29731 29764
intro 29765
+ 127 18
= 29767 1
+ 2650 5
= 29769 1
+ 11627 1
+ 4546 1
= 29772 21964
spec 21207 17 21208
spec 29773 1 29774
= 29769 13
spec 11219 5 11220
refl 19
law 29778
subst 29776 18 11627 29777 29779
subst 29770 29771 31 29775 29780
= 1 29769
+ 2650 1
= 29783 21963
spec 15753 5 15754
spec 29784 1 29785
subst 29782 19 20 29786 29779
subst 29768 19 31 29781 29787
gen 29788
gen 29789
gen 29790
mp 35 29766 29791
intro 29792
+ 17 13
+ 150 17
= 1 29795
spec 15753 1 15754
spec 21206 5 29797
refl 26
law 29799
subst 29796 26 29794 29798 29800
= 29767 128
refl 20
law 29803
subst 29802 8 13 11653 29804
subst 29768 29794 26 29801 29805
subst 29770 20 26 29806 29786
gen 29807
gen 29808
gen 29809
mp 30 29793 29810
intro 29811
+ 18 208
+ 17 28320
= 29813 29814
imp 21 29815
all 29816
+ 8 0
+ 5 17236
= 29818 29819
ind 21
+ 18 0
= 29822 1
= 18 25
= 1 10727
refl 17236
law 29826
subst 29825 17236 1 17241 29827
subst 29824 1 17236 29828 6222
add0 8
law 29830
subst 29823 8 29819 29829 29831
mp 29820 29821 29832
+ 2650 6
= 29834 1
s 19
s 29769
= 29837 1
s 20
s 29767
= 29840 1
+ 17 9
+ 127 28333
= 29843 128
refl 29842
law 29845
subst 29844 9 28320 28341 29846
= 1 29843
addS 17 8
law 29849
subst 29848 29842 29839 29850 29846
subst 29841 29842 29814 29847 29851
= 29837 208
refl 29836
law 29854
subst 29853 19 20 3030 29855
subst 29838 29839 29814 29852 29856
addS 18 1
law 29858
subst 29835 29836 29814 29857 29859
intro 29860
gen 29861
mp 29817 29833 29862
gen 29863
gen 29864
mp 24 29812 29865
intro 29866
= 28320 23716
imp 14 29868
all 29869
= 17236 2
ind 14
= 1 11689
refl 2
law 29874
subst 29873 2 1 9702 29875
subst 29273 1 2 29876 17241
mp 29871 29872 29877
s 13
= 1 23719
spec 11 1 3030
spec 10 5 29881
subst 29880 23716 29879 29882 23764
= 28333 208
refl 9
law 29885
subst 29884 8 13 3030 29886
subst 28334 29879 23716 29883 29887
subst 28562 9 23716 29888 28338
intro 29889
gen 29890
mp 29870 29878 29891
gen 29892
mp 16 29867 29893
intro 29894
+ 6 208
s 28320
= 29896 29897
imp 10 29898
all 29899
+ 208 0
= 29901 17237
ind 10
+ 6 0
= 29904 1
subst 28506 1 17236 29828 28525
add0 208
law 29907
subst 29905 208 17237 29906 29908
mp 29902 29903 29909
+ 183 6
= 29911 1
s 7
s 23722
= 29914 1
s 9
s 28333
= 29917 208
refl 29916
law 29919
subst 29918 9 28320 28341 29920
= 29914 208
refl 29913
law 29923
subst 29922 7 9 3030 29924
subst 29915 29916 29897 29921 29925
addS 6 1
law 29927
subst 29912 29913 29897 29926 29928
intro 29929
gen 29930
mp 29900 29910 29931
gen 29932
mp 12 29895 29933
intro 29934
+ 0 208
= 29936 208
imp 3 29937
all 29938
= 27641 0
ind 3
mp 29940 29941 6218
+ 0 6
= 29943 1
s 2
s 11689
= 29946 208
refl 29945
law 29948
subst 29947 2 1 3030 29949
addS 0 1
law 29951
subst 29944 29945 208 29950 29952
intro 29953
gen 29954
mp 29939 29942 29955
mp 4 29935 29956"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 15
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 8
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 9
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 3
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 3
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 3 result11
    (link Peanis.Theory.pa target part11.rest 8 result12
    (link Peanis.Theory.pa target part12.rest 9 result13
    (link Peanis.Theory.pa target part13.rest 15 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 8 result16
    (link Peanis.Theory.pa target part16.rest 9 result17
    (link Peanis.Theory.pa target part17.rest 3 result18
    (link Peanis.Theory.pa target part18.rest 3 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n3 = 0))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n4 = 0))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))) → (∃ n2 : Nat, ((n0 * n2) = n1))) ∧ ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n3 = 0))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n4 = 0))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))))))) :=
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
