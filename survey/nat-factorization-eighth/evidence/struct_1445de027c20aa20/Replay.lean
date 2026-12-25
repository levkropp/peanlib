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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
= 11 0
imp 27 7
* 5 3
v n2
= 29 30
imp 31 7
all 32
imp 33 7
imp 34 7
= 4 13
imp 36 7
all 37
imp 38 7
v n5
= 12 40
imp 41 7
all 42
imp 43 7
= 3 13
imp 19 45
imp 44 46
all 47
imp 48 7
imp 39 49
imp 50 7
+ 40 3
= 52 1
imp 53 7
all 54
imp 55 7
imp 56 27
* 13 30
+ 58 5
= 59 0
imp 60 27
* 1 11
s 62
= 4 63
imp 64 7
all 65
imp 66 7
* 3 63
+ 68 1
= 30 69
imp 70 7
all 71
imp 72 7
imp 73 7
imp 67 74
imp 75 7
s 30
+ 77 3
v n7
= 78 79
imp 80 7
all 81
imp 82 7
s 11
+ 84 3
* 77 5
s 86
= 85 87
imp 88 7
all 89
imp 90 7
* 3 87
+ 92 11
= 13 93
imp 94 7
all 95
imp 96 7
imp 97 7
imp 91 98
imp 99 7
v n10
* 11 101
s 102
+ 103 3
s 77
* 105 5
s 106
= 104 107
imp 108 7
all 109
imp 110 7
* 3 107
+ 112 102
= 13 113
imp 114 7
all 115
imp 116 7
imp 117 7
imp 111 118
imp 119 7
imp 100 120
imp 83 121
all 122
all 123
s 5
+ 125 3
s 40
* 127 11
s 128
= 126 129
imp 130 7
all 131
imp 132 7
* 3 129
+ 134 5
= 30 135
imp 136 7
all 137
imp 138 7
imp 139 7
imp 133 140
imp 141 7
imp 142 7
imp 124 143
imp 144 7
imp 145 7
imp 76 146
imp 147 7
imp 148 7
all 149
imp 150 7
imp 151 7
all 152
imp 153 7
* 3 11
* 40 5
+ 156 13
= 155 157
imp 158 7
imp 154 159
imp 160 7
imp 161 7
all 162
imp 163 7
= 4 40
imp 165 7
all 166
imp 167 7
imp 60 7
* 40 3
= 170 11
imp 171 7
all 172
imp 173 7
imp 174 7
imp 169 175
imp 168 176
imp 177 7
imp 164 178
imp 179 7
imp 180 7
imp 61 181
imp 182 7
imp 183 7
imp 57 184
imp 185 7
imp 186 7
all 187
imp 188 7
imp 51 189
imp 51 7
= 3 0
imp 191 192
imp 193 7
imp 190 194
imp 195 7
imp 196 192
all 197
imp 35 198
imp 198 35
imp 200 7
imp 199 201
imp 202 7
imp 28 203
imp 26 204
all 205
all 206
all 207"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
= 174 0
imp 253 89
all 254
imp 255 89
* 173 117
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 132 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n5
* 5 272
s 273
+ 274 1
s 173
* 276 117
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 132 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
imp 252 89
imp 295 296
imp 297 89
imp 298 89
imp 252 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
+ 51 1
= 309 6
imp 310 89
all 311
imp 312 89
all 313
= 309 17
imp 315 89
all 316
imp 317 89
= 309 5
imp 319 89
all 320
imp 321 89
= 309 69
imp 323 89
all 324
imp 325 89
imp 322 326
imp 318 327
all 328
all 329
* 117 1
= 331 17
imp 332 89
all 333
imp 334 89
= 331 69
imp 336 89
all 337
imp 338 89
imp 335 339
all 340
all 341
all 342
imp 178 113
all 344
all 345
= 25 69
imp 347 89
all 348
imp 349 89
imp 322 350
all 351
all 352
= 8 117
imp 354 89
all 355
imp 356 89
= 59 17
imp 358 89
all 359
imp 360 89
imp 357 361
imp 322 362
all 363
imp 126 89
imp 364 365
imp 366 89
imp 367 89
imp 322 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
s 117
= 7 376
imp 377 89
all 378
imp 379 89
* 376 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
* 258 1
+ 395 5
= 396 132
imp 397 89
all 398
imp 399 89
imp 400 89
imp 262 401
imp 402 89
imp 403 271
all 404
all 405
all 406
all 407
imp 271 89
all 409
imp 410 89
all 411
all 412
all 413
imp 322 202
all 415
* 5 5
* 5 417
s 418
= 58 419
imp 420 89
all 421
imp 422 89
imp 322 423
all 424
* 117 17
* 426 59
* 153 70
= 427 428
all 429
all 430
all 431
all 432
= 309 132
imp 434 89
all 435
imp 436 89
= 8 132
imp 438 89
all 439
imp 440 89
= 59 272
imp 442 89
all 443
imp 444 89
imp 441 445
imp 322 446
all 447
= 25 117
imp 449 89
all 450
imp 451 89
= 7 17
imp 453 89
all 454
imp 455 89
* 173 272
s 457
* 458 5
* 376 272
s 460
* 461 1
s 462
= 459 463
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 456 470
imp 452 471
imp 448 472
imp 437 473
all 474
all 475
all 476
all 477
s 70
* 5 479
+ 480 1
* 17 481
s 482
s 69
* 484 479
= 483 485
all 486
all 487
all 488
= 59 117
imp 490 89
all 491
imp 492 89
imp 209 493
imp 322 494
all 495
= 7 117
imp 497 89
all 498
imp 499 89
* 6 132
s 501
* 502 1
* 376 132
s 504
* 505 17
s 506
= 503 507
imp 508 89
all 509
imp 510 89
imp 500 511
all 512
imp 513 89
all 514
imp 515 89
imp 496 516
imp 318 517
all 518
all 519
s 381
+ 426 5
* 521 522
+ 17 523
* 1 522
+ 525 17
* 526 376
+ 527 5
= 524 528
all 529
all 530
all 531
all 532
= 174 505
imp 534 89
all 535
imp 536 89
* 1 505
+ 538 17
= 272 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
* 505 1
= 547 5
imp 548 89
all 549
imp 550 89
+ 272 5
= 552 539
imp 553 89
all 554
imp 555 89
imp 556 89
imp 537 557
imp 558 89
imp 551 559
imp 546 560
all 561
all 562
all 563
all 564
all 565
= 309 117
imp 567 89
all 568
imp 569 89
= 59 132
imp 571 89
all 572
imp 573 89
imp 357 574
imp 322 575
all 576
= 5 539
imp 578 89
all 579
imp 580 89
imp 581 89
imp 537 582
imp 583 89
= 174 272
imp 585 89
all 586
imp 587 89
v n6
* 173 589
s 590
= 7 591
imp 592 89
all 593
imp 594 89
v n7
* 1 591
+ 597 5
= 596 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 595 603
imp 604 89
= 117 598
imp 606 89
all 607
imp 608 89
imp 609 89
imp 595 610
imp 611 89
imp 605 612
imp 588 613
all 614
all 615
imp 616 89
imp 584 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 357 622
imp 577 623
imp 570 624
all 625
all 626
all 627
all 628
imp 271 441
all 630
all 631
all 632
all 633
imp 205 456
all 635
all 636
s 132
+ 638 1
s 272
= 639 640
imp 641 89
all 642
imp 643 89
* 638 5
+ 645 117
= 646 272
* 638 1
+ 648 17
= 649 272
imp 650 209
imp 647 651
imp 644 652
all 653
all 654
all 655
all 656
all 657
all 658
= 174 376
imp 660 89
all 661
imp 662 89
+ 381 17
= 664 132
imp 665 89
all 666
imp 667 89
imp 668 89
imp 663 669
imp 670 89
= 382 132
imp 672 89
all 673
imp 674 89
imp 675 89
imp 380 676
imp 677 89
imp 678 109
imp 671 679
all 680
all 681
all 682
all 683
imp 271 403
all 685
all 686
all 687
all 688
= 7 505
imp 690 89
all 691
imp 692 89
+ 538 5
= 272 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 693 699
imp 700 89
imp 701 109
imp 546 702
all 703
all 704
all 705
all 706
all 707
= 133 5
imp 709 89
all 710
imp 711 89
* 173 132
s 713
= 7 714
imp 715 89
all 716
imp 717 89
* 1 714
+ 719 5
= 117 720
imp 721 89
all 722
imp 723 89
imp 724 89
imp 718 725
imp 726 89
imp 605 727
imp 588 728
all 729
all 730
imp 731 89
all 732
imp 733 89
imp 712 734
imp 364 735
imp 322 736
all 737
all 738
all 739
all 740
+ 376 1
s 645
= 742 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 117
= 17 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 174 589
imp 757 89
all 758
imp 759 89
* 173 596
s 761
= 7 762
imp 763 89
all 764
imp 765 89
v n8
* 1 762
+ 768 5
= 767 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 766 774
imp 775 89
imp 776 271
imp 760 777
all 778
all 779
imp 780 89
imp 756 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
all 789
all 790
all 791
all 792
* 173 767
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n9
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 605
imp 588 810
all 811
all 812
= 174 117
imp 814 89
all 815
imp 816 89
= 272 720
imp 818 89
all 819
imp 820 89
imp 821 89
imp 718 822
imp 823 89
imp 824 605
imp 817 825
imp 813 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
* 5 596
s 835
+ 836 1
= 837 278
imp 838 89
all 839
imp 840 89
+ 283 835
= 132 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 841 847
imp 848 89
imp 271 849
imp 760 850
all 851
all 852
imp 756 89
imp 853 854
imp 855 89
imp 856 89
imp 252 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
s 589
= 174 866
imp 867 89
all 868
imp 869 89
imp 870 850
all 871
all 872
* 117 272
s 874
+ 875 1
s 638
* 877 5
s 878
= 876 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 874
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 873 893
imp 894 89
imp 895 89
imp 252 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 865 904
all 905
all 906
all 907
imp 865 89
all 909
imp 910 89
all 911
all 912
= 70 5
imp 914 89
all 915
imp 916 89
= 331 5
imp 918 89
all 919
imp 920 89
imp 917 921
imp 335 922
all 923
all 924
all 925
* 5 589
s 927
+ 928 1
= 929 278
imp 930 89
all 931
imp 932 89
+ 283 927
= 132 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 933 939
imp 940 89
imp 271 941
imp 256 942
all 943
all 944
= 742 239
imp 946 89
all 947
imp 948 89
+ 244 117
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 945 958
imp 959 89
imp 960 89
imp 252 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
= 1 51
imp 969 970
all 971
all 972
= 742 879
imp 974 89
all 975
imp 976 89
+ 884 117
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 873 986
imp 987 89
imp 988 89
imp 252 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 174 596
imp 998 89
all 999
imp 1000 89
* 5 767
s 1002
+ 1003 1
= 1004 278
imp 1005 89
all 1006
imp 1007 89
+ 283 1002
= 132 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 271 1016
imp 1001 1017
all 1018
all 1019
* 640 5
s 1021
= 742 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 117
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1020 1036
imp 1037 89
imp 1038 89
imp 252 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
* 1 117
= 5 1048
imp 1049 89
imp 1047 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 997 1055
all 1056
all 1057
all 1058
= 639 1022
imp 1060 89
all 1061
imp 1062 89
+ 1027 132
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 1071 89
imp 1020 1072
imp 1073 89
imp 1074 89
imp 252 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1047 109
imp 1083 1084
all 1085
all 1086
all 1087
all 1088
* 5 800
s 1090
+ 1091 1
= 1092 278
imp 1093 89
all 1094
imp 1095 89
+ 283 1090
= 132 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 271 1104
imp 760 1105
all 1106
all 1107
imp 1108 854
imp 1109 89
imp 1110 89
imp 252 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
+ 767 589
= 174 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 1105
all 1125
all 1126
* 272 117
s 1128
+ 1129 1
+ 589 132
s 1131
* 1132 5
s 1133
= 1130 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 1128
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
imp 1127 1148
imp 1149 89
imp 1150 89
imp 252 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1119 1159
all 1160
all 1161
imp 865 1162
all 1163
all 1164
all 1165
= 174 767
imp 1167 89
all 1168
imp 1169 89
imp 1170 1105
all 1171
all 1172
* 866 5
s 1174
= 639 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 132
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 252 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1001 1105
all 1201
all 1202
imp 1203 1036
imp 1204 89
imp 1205 89
imp 252 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 917
imp 1200 1215
imp 137 1216
all 1217
all 1218
all 1219
all 1220
all 1221
= 17 0
imp 1223 89
* 426 1
= 1225 153
imp 1226 89
all 1227
imp 1228 89
imp 1229 917
imp 1224 1230
all 1231
all 1232
all 1233
= 237 272
imp 1235 89
all 1236
imp 1237 89
v n10
* 5 1239
s 1240
+ 1241 1
= 1242 278
imp 1243 89
all 1244
imp 1245 89
+ 283 1240
= 132 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1246 1252
imp 1253 89
imp 271 1254
imp 1001 1255
all 1256
all 1257
imp 1258 1036
imp 1259 89
imp 1260 89
imp 252 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 64 117
imp 1269 1270
all 1271
* 272 1
= 1273 5
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
= 174 800
imp 1279 89
all 1280
imp 1281 89
imp 1282 1255
all 1283
all 1284
s 596
* 1286 5
s 1287
= 742 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 117
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1285 1302
imp 1303 89
imp 1304 89
imp 252 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 574
all 1314
= 133 17
imp 1316 89
all 1317
imp 1318 89
imp 1315 1319
imp 1319 1315
imp 1321 89
imp 1320 1322
imp 1323 89
imp 1278 1324
imp 1272 1325
imp 1224 1326
imp 1238 1327
all 1328
all 1329
all 1330
all 1331
all 1332
+ 272 1
= 1334 51
imp 1335 89
all 1336
imp 1337 89
imp 1338 1223
= 117 0
imp 1340 1223
imp 1170 1255
all 1342
all 1343
= 742 1175
imp 1345 89
all 1346
imp 1347 89
+ 1180 117
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1344 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
* 1 17
= 1369 132
imp 1370 89
imp 1368 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1340 89
= 1273 17
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1377 1382
imp 1238 1383
imp 1384 89
imp 1376 1385
imp 1386 89
imp 1387 89
imp 1341 1388
imp 1389 89
imp 1390 89
imp 1339 1391
imp 1392 89
imp 1214 1270
imp 1393 1394
all 1395
all 1396
all 1397
all 1398
all 1399
= 133 51
imp 1401 89
all 1402
imp 1403 89
= 5 0
imp 1404 1405
imp 1223 1405
imp 1270 89
imp 1214 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 237 132
imp 1414 89
all 1415
imp 1416 89
* 132 1
= 1418 5
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1224 1423
imp 1417 1424
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 1407 1429
imp 1430 89
imp 1431 89
imp 1406 1432
imp 1433 89
all 1394
imp 1434 1435
all 1436
all 1437
all 1438
all 1439
imp 1434 1425
all 1441
all 1442
all 1443
all 1444
imp 1214 574
all 1446
imp 1434 1447
all 1448
all 1449
all 1450
all 1451
= 118 51
imp 1453 89
all 1454
imp 1455 89
imp 1456 1405
= 0 0
imp 1458 1405
= 64 0
imp 1460 89
imp 1047 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
= 237 117
imp 1467 89
all 1468
imp 1469 89
imp 1458 89
imp 921 89
imp 1471 1472
imp 1470 1473
imp 1474 89
imp 1466 1475
imp 1476 89
imp 1477 89
imp 1459 1478
imp 1479 89
imp 1480 89
imp 1457 1481
imp 1482 89
imp 1483 1405
all 1484
all 1485
all 1486
imp 1434 1406
all 1488
all 1489
all 1490
all 1491
+ 589 1
= 1493 51
imp 1494 89
all 1495
imp 1496 89
imp 1497 1340
= 132 0
imp 1499 1340
v n11
* 5 1501
s 1502
+ 1503 1
= 1504 278
imp 1505 89
all 1506
imp 1507 89
+ 283 1502
= 132 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 271 1516
imp 1282 1517
all 1518
all 1519
imp 1520 1302
imp 1521 89
imp 1522 89
imp 252 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
= 1048 272
imp 1532 89
imp 1531 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 237 589
imp 1539 89
all 1540
imp 1541 89
imp 1499 89
* 589 1
= 1544 117
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1542 1550
imp 1551 89
imp 1538 1552
imp 1553 89
imp 1554 89
imp 1500 1555
imp 1556 89
imp 1557 89
imp 1498 1558
imp 1559 89
imp 1497 1405
imp 1499 1405
imp 1001 1517
all 1563
all 1564
imp 1565 1036
imp 1566 89
imp 1567 89
imp 252 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 64 272
imp 1577 89
imp 1576 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
= 1544 5
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1543 1588
imp 1542 1589
imp 1590 89
imp 1583 1591
imp 1592 89
imp 1593 89
imp 1562 1594
imp 1595 89
imp 1596 89
imp 1561 1597
imp 1598 89
= 117 5
imp 1599 1600
imp 1560 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
imp 917 89
imp 1434 89
all 1610
imp 1611 89
imp 1612 196
all 1613
imp 1609 1614
all 1615
all 1616
imp 361 89
= 237 17
imp 1619 89
all 1620
imp 1621 89
imp 970 89
= 1 17
imp 1623 1624
imp 493 1625
all 1626
imp 1627 89
imp 1622 1628
imp 1629 89
imp 1340 1405
= 64 132
imp 1632 89
imp 1047 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1377 1472
imp 1470 1639
imp 1640 89
imp 1638 1641
imp 1642 89
imp 1643 89
imp 1631 1644
imp 1645 89
imp 1646 89
imp 1457 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1630 1652
imp 1630 89
imp 1654 196
imp 1655 89
imp 1653 1656
imp 1657 89
imp 1658 196
all 1659
imp 1618 1660
all 1661
all 1662
imp 221 89
all 1664
imp 1665 89
imp 1666 196
all 1667
= 331 18
imp 1669 89
all 1670
imp 1671 89
imp 1672 921
imp 335 1673
all 1674
all 1675
all 1676
= 639 117
imp 1678 89
all 1679
imp 1680 89
s 151
+ 1682 1
= 1683 153
imp 1684 89
all 1685
imp 1686 89
imp 113 1687
imp 318 1688
imp 1681 1689
all 1690
all 1691
all 1692
all 1693
imp 1612 89
all 1695
imp 1696 89
all 1697
all 1698
imp 1658 89
all 1700
imp 1701 89
all 1702
all 1703
imp 1047 361
all 1705
imp 1338 1405
imp 1269 1408
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1224 1278
imp 1238 1713
imp 1714 89
imp 1712 1715
imp 1716 89
imp 1717 89
imp 1407 1718
imp 1719 89
imp 1720 89
imp 1707 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 126
all 1727
imp 1706 1728
imp 1728 1706
imp 1730 89
imp 1729 1731
imp 1732 89
imp 197 1733
imp 1470 1734
all 1735
all 1736
all 1737
imp 1368 1633
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1377 1278
imp 1238 1744
imp 1745 89
imp 1743 1746
imp 1747 89
imp 1748 89
imp 1341 1749
imp 1750 89
imp 1751 89
imp 1339 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1269 1633
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 1746
imp 1763 89
imp 1764 89
imp 1631 1765
imp 1766 89
imp 1767 89
imp 1707 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 109
imp 1757 1774
all 1775
all 1776
all 1777
all 1778
= 1 117
imp 1623 1780
imp 574 1781
all 1782
imp 1783 89
imp 1470 1784
imp 1785 89
= 1 132
imp 1623 1787
imp 445 1788
all 1789
imp 1790 89
imp 1417 1791
imp 1792 89
imp 1793 1726
imp 1793 89
imp 1795 196
imp 1796 89
imp 1794 1797
imp 1798 89
imp 1799 126
all 1800
imp 1706 1801
imp 1801 1706
imp 1803 89
imp 1802 1804
imp 1805 89
imp 197 1806
imp 1786 1807
all 1808
all 1809
all 1810
= 174 51
imp 1812 89
all 1813
imp 1814 89
imp 1815 292
all 1816
all 1817
* 236 5
s 1819
= 742 1820
imp 1821 89
all 1822
imp 1823 89
* 1 1820
+ 1825 117
= 17 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1824 1831
imp 1832 89
imp 1833 89
imp 1818 1834
imp 1835 89
imp 1836 89
imp 252 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
all 1845
imp 1786 1612
imp 1786 89
imp 1848 196
imp 1849 89
imp 1847 1850
imp 1851 89
imp 1852 322
all 1853
imp 917 1854
imp 1854 917
imp 1856 89
imp 1855 1857
imp 1858 89
imp 197 1859
imp 1630 1860
all 1861
all 1862
= 237 5
imp 1864 89
all 1865
imp 1866 89
= 1 5
imp 1623 1868
imp 361 1869
all 1870
imp 1871 89
imp 1867 1872
imp 1873 89
imp 1405 89
imp 1658 322
all 1876
imp 361 1877
imp 1875 1878
imp 1874 1879
all 1880
all 1881
s 138
+ 1883 1
= 1884 140
imp 1885 89
all 1886
imp 1887 89
imp 113 1888
imp 1681 1889
all 1890
all 1891
all 1892
all 1893
imp 921 1672
imp 335 1895
all 1896
all 1897
all 1898
+ 151 117
= 1900 0
imp 1901 1405
+ 1128 132
= 64 1903
imp 1904 89
imp 1269 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1901 89
imp 1911 1278
imp 1238 1912
imp 1913 89
imp 1910 1914
imp 1915 89
imp 1916 89
imp 1902 1917
imp 1918 89
imp 1919 89
imp 1707 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1793 1925
imp 1926 1797
imp 1927 89
imp 1928 196
all 1929
imp 335 89
imp 1930 1931
imp 1931 1930
hyp
+ 153 17
= 331 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
= 59 1900
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
= 1903 0
imp 1946 1405
* 589 132
+ 1948 272
= 64 1949
imp 1950 89
imp 1047 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1946 89
imp 1957 1472
imp 1470 1958
imp 1959 89
imp 1956 1960
imp 1961 89
imp 1962 89
imp 1947 1963
imp 1964 89
imp 1965 89
imp 1457 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1630 1971
imp 1972 1656
imp 1973 89
imp 1974 196
all 1975
imp 1945 1976
+ 70 5
spec 1662 1978 1934
spec 1977 17 1979
= 331 153
imp 1981 89
all 1982
imp 1983 89
= 1418 151
imp 1985 89
all 1986
imp 1987 89
+ 151 5
= 1418 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 1422
imp 1988 1994
= 1273 18
imp 1996 89
all 1997
imp 1998 89
imp 1999 1277
imp 1381 2000
all 2001
spec 1676 17 1934
spec 2002 70 2003
spec 1995 5 2004
= 70 70
spec 1982 1 1934
refl 70
law 2008
mp 2006 2007 2009
intro 2010
mp 1984 2005 2011
mp 1939 2012 1934
mp 335 1934 2013
intro 2014
mp 1940 1980 2015
intro 2016
mp 1933 1934 2017
imp 1928 89
all 2019
imp 1974 89
all 2021
imp 2022 89
spec 1703 1978 1934
spec 2023 17 2024
spec 186 1 1934
= 59 589
imp 2027 89
all 2028
imp 2029 89
= 1 272
imp 1623 2031
imp 2030 2032
all 2033
imp 2034 89
imp 1238 2035
imp 2036 89
imp 1576 1951
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 1957 1588
imp 1542 2043
imp 2044 89
imp 2042 2045
imp 2046 89
imp 2047 89
imp 1947 2048
imp 2049 89
imp 2050 89
imp 1561 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2037 2056
imp 2037 89
imp 2058 196
imp 2059 89
imp 2057 2060
imp 2061 89
imp 2062 196
spec 2063 1 1934
mp 1928 2064 1934
refl 1
law 2066
subst 1868 1 0 2065 2067
imp 2062 322
= 1418 1900
imp 2070 89
all 2071
imp 2072 89
= 1935 0
imp 2074 89
= 59 1903
imp 2076 89
all 2077
imp 2078 89
= 1949 0
imp 2080 1405
* 596 272
+ 2082 589
= 64 2083
imp 2084 89
imp 1047 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2080 89
imp 2091 1472
imp 1470 2092
imp 2093 89
imp 2090 2094
imp 2095 89
imp 2096 89
imp 2081 2097
imp 2098 89
imp 2099 89
imp 1457 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 1630 2105
imp 2106 1656
imp 2107 89
imp 2108 322
all 2109
imp 2079 2110
imp 1911 2111
imp 1874 2112
spec 1881 1935 1934
spec 2113 117 2114
mp 1793 2115 1934
= 0 1935
= 309 1900
imp 2118 89
all 2119
imp 2120 89
= 0 1
imp 2122 89
imp 322 2123
spec 194 0 1934
spec 2124 1935 2125
= 7 1903
imp 2127 89
all 2128
imp 2129 89
+ 0 0
add0 0
law 2132
s 2131
+ 2134 1
= 2135 5
imp 2136 89
all 2137
imp 2138 89
+ 17 153
+ 117 151
= 2141 1
* 5 117
+ 2143 17
= 1 1900
+ 1 117
= 1900 2146
* 1 132
= 1418 2148
spec 66 117 1934
spec 2149 5 2150
refl 1935
law 2152
subst 2147 153 2143 2151 2153
subst 2145 1935 2144 2154 2153
+ 17 2143
= 118 2146
spec 15 17 1934
spec 2157 2143 2158
= 2141 118
refl 2140
law 2161
subst 2160 153 2143 2151 2162
subst 2142 2156 2144 2159 2163
subst 2142 2144 1935 2155 2164
= 2 151
imp 2166 89
all 2167
imp 2168 89
+ 132 5
= 2135 2170
imp 2171 89
all 2172
imp 2173 89
imp 102 2174
imp 437 2175
= 309 272
imp 2177 89
all 2178
imp 2179 89
+ 0 17
s 2181
+ 2182 1
= 2183 552
imp 2184 89
all 2185
imp 2186 89
imp 113 2187
imp 2180 2188
all 2189
= 2183 140
imp 2191 89
all 2192
imp 2193 89
imp 113 2194
imp 570 2195
all 2196
all 2197
spec 1893 0 1934
spec 2198 17 2199
spec 2190 0 2200
spec 2176 153 2201
= 0 17
imp 2203 89
= 2 117
imp 2205 89
all 2206
imp 2207 89
imp 2123 322
imp 102 2209
spec 215 0 1934
spec 2210 17 2211
spec 102 17 1934
mp 2208 2212 2213
refl 0
law 2215
subst 196 0 17 1934 2216
mp 1223 1934 2217
intro 2218
mp 2204 2214 2219
mp 570 2202 2220
spec 102 153 1934
mp 2169 2221 2222
subst 2139 2140 1935 2165 2223
subst 2130 2131 0 2133 2224
mp 2121 2126 2225
subst 2145 1935 0 1934 2153
mp 2117 2226 2227
intro 2228
mp 2075 2116 2229
= 1418 117
imp 2231 89
all 2232
imp 2233 89
= 1273 1128
imp 2235 89
all 2236
imp 2237 89
+ 1128 5
= 1273 2239
imp 2240 89
all 2241
imp 2242 89
imp 1277 2243
imp 2238 2244
= 1544 17
imp 2246 89
all 2247
imp 2248 89
= 1544 18
imp 2250 89
all 2251
imp 2252 89
imp 1587 2253
imp 2249 2254
all 2255
spec 1898 117 1934
spec 2256 153 2257
spec 2245 17 2258
= 153 153
spec 1986 5 1934
refl 153
law 2262
mp 2260 2261 2263
intro 2264
mp 1988 2259 2265
mp 2234 2266 1934
mp 2073 2230 2267
spec 2069 1 2268
mp 1928 2269 1934
subst 456 0 1 2068 2270
mp 185 2026 2271
mp 89 1934 2272
intro 2273
gen 2274
mp 2020 2025 2275
intro 2276
dne 2277
intro 2278
intro 2279
mp 1932 2018 2280
intro 2281
intro 2282
intro 2283
gen 2284
gen 2285
gen 2286
intro 2287
+ 117 17
= 1418 2289
imp 2290 89
all 2291
imp 2292 89
= 1418 17
imp 2294 89
all 2295
+ 132 117
= 1273 2297
imp 2298 89
all 2299
imp 2300 89
* 132 8
= 2302 2289
spec 2299 8 1934
* 272 18
= 2305 1
* 132 5
+ 2307 1418
* 272 17
* 272 5
+ 2309 2310
= 2311 1
+ 117 1418
+ 132 2310
= 2314 133
refl 2313
law 2316
subst 2315 1418 17 1934 2317
+ 1 2310
= 2311 2319
refl 2308
law 2321
subst 2320 2307 117 1934 2322
subst 2312 2313 2289 2318 2323
* 272 25
+ 2309 1273
= 2325 2326
* 589 8
* 589 5
+ 2329 1544
= 2328 2330
all 2331
spec 74 132 1934
spec 2332 5 2333
spec 2327 1 2334
subst 2306 2308 2289 2324 2335
mp 2303 2304 2336
intro 2337
mp 2301 1934 2338
intro 2339
gen 2340
mp 2296 1934 2341
intro 2342
dne 2343
mp 2293 1934 2344
intro 2345
gen 2346
mp 334 1934 2347
intro 2348
dne 2349
intro 2350
intro 2351
gen 2352
gen 2353
gen 2354
mp 1899 2288 2355
intro 2356
+ 638 17
+ 2358 1
= 2359 140
imp 2360 89
all 2361
imp 2362 89
= 1884 2358
imp 2364 89
all 2365
imp 2366 89
+ 272 117
s 2368
+ 2369 1
+ 640 117
= 2370 2371
imp 2372 89
all 2373
imp 2374 89
+ 2371 1
= 2376 5
imp 2377 89
all 2378
imp 2379 89
= 2370 5
imp 2381 89
all 2382
imp 2383 89
imp 2380 2384
imp 2375 2385
+ 1132 1
= 2387 17
imp 2388 89
all 2389
imp 2390 89
= 2387 5
imp 2392 89
all 2393
imp 2394 89
imp 113 2395
imp 2391 2396
all 2397
+ 376 5
s 140
spec 130 2400 1934
spec 2398 2399 2401
spec 2386 25 2402
= 2400 2399
= 1883 1
imp 2405 2384
spec 115 2400 1934
spec 2406 2399 2407
= 1 2358
s 133
= 639 2410
spec 11 117 1934
spec 2411 5 2412
refl 2399
law 2414
subst 2409 2399 2400 2413 2415
mp 2404 2408 2416
mp 2367 2403 2417
+ 640 1
= 2419 132
imp 2420 89
all 2421
imp 2422 89
= 2376 2170
imp 2424 89
all 2425
imp 2426 89
imp 126 2427
imp 2423 2428
+ 866 1
= 2430 272
imp 2431 89
all 2432
imp 2433 89
+ 866 17
+ 2435 1
= 2436 552
imp 2437 89
all 2438
imp 2439 89
imp 113 2440
imp 2434 2441
all 2442
+ 1286 1
= 2444 117
imp 2445 89
all 2446
imp 2447 89
+ 1286 17
+ 2449 1
= 2450 140
imp 2451 89
all 2452
imp 2453 89
imp 113 2454
imp 2448 2455
all 2456
all 2457
spec 149 376 1934
spec 2458 17 2459
spec 2443 5 2460
spec 2429 1 2461
mp 1681 2462 1934
mp 113 2463 1934
mp 2363 2418 2464
intro 2465
intro 2466
gen 2467
gen 2468
gen 2469
gen 2470
mp 1894 2357 2471
intro 2472
imp 1877 361
imp 2474 89
imp 1878 2475
spec 1862 1 1934
spec 1861 5 2477
mp 1874 2478 1934
mp 1875 2479 1934
mp 1878 1934 1934
intro 2481
intro 2482
mp 2476 2480 2483
intro 2484
dne 2485
mp 361 2486 1934
intro 2487
intro 2488
intro 2489
gen 2490
gen 2491
mp 1882 2473 2492
intro 2493
imp 1815 850
all 2495
all 2496
imp 2497 1834
imp 2498 89
imp 2499 89
imp 252 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 361
all 2509
imp 2510 1854
imp 1854 2510
imp 2512 89
imp 2511 2513
imp 1815 1017
all 2515
all 2516
imp 2517 1834
imp 2518 89
imp 2519 89
imp 252 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 361
all 2529
imp 1799 322
all 2531
imp 2530 2532
imp 2532 2530
imp 2534 89
imp 2533 2535
imp 2536 89
imp 197 2537
imp 1786 2538
imp 1214 361
all 2540
imp 1576 1408
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 1224 1588
imp 1542 2547
imp 2548 89
imp 2546 2549
imp 2550 89
imp 2551 89
imp 1407 2552
imp 2553 89
imp 2554 89
imp 1561 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2037 2560
imp 2561 2060
imp 2562 89
imp 2563 126
all 2564
imp 2541 2565
imp 2565 2541
imp 2567 89
imp 2566 2568
imp 2569 89
imp 197 2570
imp 1793 2571
all 2572
spec 1810 5 1934
spec 2573 51 2574
spec 2539 1 2575
mp 1630 2576 1934
mp 197 2577 1934
mp 2511 1934 1934
intro 2579
intro 2580
mp 2514 2578 2581
intro 2582
dne 2583
= 2419 1820
imp 2585 89
all 2586
imp 2587 89
+ 1825 272
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2596 89
imp 2497 2597
imp 2598 89
imp 2599 89
imp 252 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
= 639 1820
imp 2609 89
all 2610
imp 2611 89
+ 1825 132
= 17 2613
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2612 2618
imp 2619 89
imp 2620 89
imp 2517 2621
imp 2622 89
imp 2623 89
imp 252 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2528 109
imp 2632 2633
imp 1815 1105
all 2635
all 2636
imp 2637 2621
imp 2638 89
imp 2639 89
imp 252 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2637 1834
imp 2649 89
imp 2650 89
imp 252 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 109
imp 2648 2660
all 2661
imp 1258 1072
imp 2663 89
imp 2664 89
imp 252 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 1269 109
imp 2673 2674
all 2675
all 2676
spec 1088 17 1934
spec 2677 51 2678
spec 2662 1 2679
spec 2634 17 2680
mp 2508 2681 1934
spec 1845 17 1934
mp 2608 2682 2683
subst 1868 1 17 2684 2067
subst 493 17 1 2685 1934
intro 2686
gen 2687
mp 2510 2584 2688
intro 2689
mp 1855 1934 2690
imp 1815 942
all 2692
all 2693
imp 2694 2621
imp 2695 89
imp 2696 89
imp 252 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
mp 2512 1934 1934
intro 2706
intro 2707
mp 2514 2578 2708
intro 2709
dne 2710
mp 1854 2711 1934
spec 2509 5 2712
spec 1845 5 1934
mp 2705 2713 2714
intro 2715
mp 1856 2691 2716
intro 2717
intro 2718
intro 2719
gen 2720
gen 2721
mp 1863 2494 2722
intro 2723
imp 2694 1834
imp 2725 89
imp 2726 89
imp 252 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
spec 56 1 1934
* 117 132
s 2737
+ 2738 1
= 2739 1820
imp 2740 89
all 2741
imp 2742 89
+ 1825 2737
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2743 2749
imp 2750 89
imp 2751 89
imp 2694 2752
imp 2753 89
imp 2754 89
imp 252 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 969 2763
spec 907 1 1934
spec 906 0 2765
spec 2764 51 2766
spec 307 1 1934
mp 307 2767 2768
subst 2735 55 1 2736 2769
gen 2770
mp 1846 2724 2771
intro 2772
imp 1576 1633
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 1377 1588
imp 1542 2779
imp 2780 89
imp 2778 2781
imp 2782 89
imp 2783 89
imp 1631 2784
imp 2785 89
imp 2786 89
imp 1561 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 712
spec 2793 1 1934
mp 1794 1934 1934
intro 2795
intro 2796
mp 1798 1934 2797
intro 2798
dne 2799
mp 1793 2800 1934
mp 1726 2794 2801
intro 2802
gen 2803
intro 2804
imp 1173 1357
imp 2806 89
imp 2807 89
imp 252 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 361
all 2817
imp 2560 712
all 2819
imp 2818 2820
imp 2820 2818
imp 2822 89
imp 2821 2823
imp 2824 89
imp 197 2825
imp 1417 2826
imp 1269 361
all 2828
+ 596 1
= 2830 51
imp 2831 89
all 2832
imp 2833 89
imp 2834 1405
v n12
* 5 2836
s 2837
+ 2838 1
= 2839 278
imp 2840 89
all 2841
imp 2842 89
+ 283 2837
= 132 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2843 2849
imp 2850 89
imp 271 2851
imp 1001 2852
all 2853
all 2854
imp 2855 1036
imp 2856 89
imp 2857 89
imp 252 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 1408
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
= 237 596
imp 2872 89
all 2873
imp 2874 89
* 596 1
= 2876 5
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 1224 2881
imp 2875 2882
imp 2883 89
imp 2871 2884
imp 2885 89
imp 2886 89
imp 1407 2887
imp 2888 89
imp 2889 89
imp 2835 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 126
all 2896
imp 2829 2897
imp 2897 2829
imp 2899 89
imp 2898 2900
imp 2901 89
imp 197 2902
imp 1238 2903
all 2904
spec 1737 17 1934
spec 2905 5 2906
spec 2827 1 2907
mp 1470 1934 1934
intro 2909
intro 2910
mp 1785 1934 2911
intro 2912
dne 2913
mp 1470 2908 2914
mp 197 2915 1934
mp 1729 1934 1934
intro 2917
intro 2918
mp 1732 2916 2919
intro 2920
dne 2921
mp 1706 2922 1934
mp 1728 2805 2923
intro 2924
mp 1802 1934 2925
mp 1730 1934 1934
intro 2927
intro 2928
mp 1732 2916 2929
intro 2930
dne 2931
imp 2037 2792
imp 2933 2060
imp 2934 89
imp 2935 89
all 2936
imp 1047 1578
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 1543 1472
imp 1470 2943
imp 2944 89
imp 2942 2945
imp 2946 89
imp 2947 89
imp 1562 2948
imp 2949 89
imp 2950 89
imp 1457 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 1630 2956
imp 2957 1656
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
spec 1703 5 1934
spec 2962 117 2963
= 1334 5
imp 2965 89
all 2966
imp 2967 89
imp 1497 1223
imp 1170 1517
all 2970
all 2971
imp 2972 1357
imp 2973 89
imp 2974 89
imp 252 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 1633
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 2781
imp 2989 89
imp 2990 89
imp 1341 2991
imp 2992 89
imp 2993 89
imp 2969 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2834 1223
imp 1499 1223
imp 1170 2852
all 3002
all 3003
imp 3004 1357
imp 3005 89
imp 3006 89
imp 252 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 1578
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 1543 2881
imp 2875 3021
imp 3022 89
imp 3020 3023
imp 3024 89
imp 3025 89
imp 3001 3026
imp 3027 89
imp 3028 89
imp 3000 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 2866 1578
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 3023
imp 3040 89
imp 3041 89
imp 1562 3042
imp 3043 89
imp 3044 89
imp 2835 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 109
imp 3034 3051
+ 767 1
= 3053 51
imp 3054 89
all 3055
imp 3056 89
imp 3057 1223
= 272 0
imp 3059 1223
v n13
* 5 3061
s 3062
+ 3063 1
= 3064 278
imp 3065 89
all 3066
imp 3067 89
+ 283 3062
= 132 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3068 3074
imp 3075 89
imp 271 3076
imp 1170 3077
all 3078
all 3079
imp 3080 1357
imp 3081 89
imp 3082 89
imp 252 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
= 64 589
imp 3092 89
imp 3091 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
= 237 767
imp 3099 89
all 3100
imp 3101 89
imp 3059 89
* 767 1
= 3104 5
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3103 3109
imp 3102 3110
imp 3111 89
imp 3098 3112
imp 3113 89
imp 3114 89
imp 3060 3115
imp 3116 89
imp 3117 89
imp 3058 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3057 1405
imp 3059 1405
imp 1001 3077
all 3126
all 3127
imp 3128 1036
imp 3129 89
imp 3130 89
imp 252 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 3093
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 3112
imp 3145 89
imp 3146 89
imp 3125 3147
imp 3148 89
imp 3149 89
imp 3124 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 109
imp 3123 3156
all 3157
+ 800 1
= 3159 51
imp 3160 89
all 3161
imp 3162 89
imp 3163 1223
v n14
* 5 3165
s 3166
+ 3167 1
= 3168 278
imp 3169 89
all 3170
imp 3171 89
+ 283 3166
= 132 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 3172 3178
imp 3179 89
imp 271 3180
imp 1170 3181
all 3182
all 3183
imp 3184 1357
imp 3185 89
imp 3186 89
imp 252 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 1633
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
= 237 800
imp 3201 89
all 3202
imp 3203 89
* 800 1
= 3205 5
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 1377 3210
imp 3204 3211
imp 3212 89
imp 3200 3213
imp 3214 89
imp 3215 89
imp 1341 3216
imp 3217 89
imp 3218 89
imp 3164 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3163 1405
imp 1001 3181
all 3226
all 3227
imp 3228 1036
imp 3229 89
imp 3230 89
imp 252 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 1633
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 3213
imp 3245 89
imp 3246 89
imp 1631 3247
imp 3248 89
imp 3249 89
imp 3225 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 109
imp 3224 3256
all 3257
all 3258
spec 1778 132 1934
spec 3259 17 3260
spec 3158 1 3261
spec 3052 5 3262
mp 2933 1934 1934
intro 3264
intro 3265
mp 2934 1934 3266
intro 3267
dne 3268
mp 2037 3269 1934
mp 2792 3263 3270
mp 2999 3271 1934
= 59 596
imp 3273 89
all 3274
imp 3275 89
= 1 589
imp 1623 3277
imp 3276 3278
all 3279
imp 3280 89
imp 1542 3281
imp 3282 89
imp 3283 3050
imp 3283 89
imp 3285 196
imp 3286 89
imp 3284 3287
imp 3288 89
imp 3289 2968
spec 3290 1 1934
mp 2935 3291 1934
subst 2968 1 5 3272 3292
mp 1319 1934 3293
intro 3294
gen 3295
mp 2937 2964 3296
intro 3297
dne 3298
intro 3299
gen 3300
mp 1728 2932 3301
intro 3302
mp 1803 2926 3303
intro 3304
intro 3305
intro 3306
gen 3307
gen 3308
gen 3309
mp 1811 2773 3310
intro 3311
imp 2983 1578
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 1591
imp 3318 89
imp 3319 89
imp 3001 3320
imp 3321 89
imp 3322 89
imp 2969 3323
imp 3324 89
imp 3325 89
all 3326
= 117 17
= 1369 272
imp 3329 89
imp 1531 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 2249 89
imp 1543 3336
imp 1542 3337
imp 3338 89
imp 3335 3339
imp 3340 89
imp 3341 89
imp 1500 3342
imp 3343 89
imp 3344 89
imp 1498 3345
imp 3346 89
imp 2834 1499
imp 3059 1499
= 174 1239
imp 3350 89
all 3351
imp 3352 89
imp 3353 2852
all 3354
all 3355
s 767
* 3357 5
s 3358
= 742 3359
imp 3360 89
all 3361
imp 3362 89
* 1 3359
+ 3364 117
= 17 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3363 3370
imp 3371 89
imp 3372 89
imp 3356 3373
imp 3374 89
imp 3375 89
imp 252 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
= 1048 589
imp 3385 89
imp 3384 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
= 2876 117
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3103 3396
imp 2875 3397
imp 3398 89
imp 3391 3399
imp 3400 89
imp 3401 89
imp 3349 3402
imp 3403 89
imp 3404 89
imp 3348 3405
imp 3406 89
imp 2834 1340
imp 3059 1340
imp 1282 2852
all 3410
all 3411
imp 3412 1302
imp 3413 89
imp 3414 89
imp 252 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 3093
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3103 2881
imp 2875 3429
imp 3430 89
imp 3428 3431
imp 3432 89
imp 3433 89
imp 3409 3434
imp 3435 89
imp 3436 89
imp 3408 3437
imp 3438 89
= 132 117
imp 3439 3440
imp 3407 3441
imp 3057 3059
= 589 0
imp 3444 3059
= 174 1501
imp 3446 89
all 3447
imp 3448 89
imp 3449 3077
all 3450
all 3451
s 800
* 3453 5
s 3454
= 742 3455
imp 3456 89
all 3457
imp 3458 89
* 1 3455
+ 3460 117
= 17 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3459 3466
imp 3467 89
imp 3468 89
imp 3452 3469
imp 3470 89
imp 3471 89
imp 252 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
= 2148 596
imp 3481 89
imp 3480 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3444 89
= 3104 132
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3488 3493
imp 3102 3494
imp 3495 89
imp 3487 3496
imp 3497 89
imp 3498 89
imp 3445 3499
imp 3500 89
imp 3501 89
imp 3443 3502
imp 3503 89
imp 3444 1405
= 64 596
imp 3506 89
imp 3139 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3488 3109
imp 3102 3513
imp 3514 89
imp 3512 3515
imp 3516 89
imp 3517 89
imp 3505 3518
imp 3519 89
imp 3520 89
imp 3124 3521
imp 3522 89
= 272 5
imp 3523 3524
imp 3504 3525
all 3526
imp 3163 3444
= 596 0
imp 3529 3444
= 174 2836
imp 3531 89
all 3532
imp 3533 89
imp 3534 3181
all 3535
all 3536
s 1239
* 3538 5
s 3539
= 742 3540
imp 3541 89
all 3542
imp 3543 89
* 1 3540
+ 3545 117
= 17 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3544 3551
imp 3552 89
imp 3553 89
imp 3537 3554
imp 3555 89
imp 3556 89
imp 252 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
= 1048 767
imp 3566 89
imp 3565 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3529 89
= 3205 117
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3573 3578
imp 3204 3579
imp 3580 89
imp 3572 3581
imp 3582 89
imp 3583 89
imp 3530 3584
imp 3585 89
imp 3586 89
imp 3528 3587
imp 3588 89
imp 3529 1405
= 64 767
imp 3591 89
imp 3239 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3573 3210
imp 3204 3598
imp 3599 89
imp 3597 3600
imp 3601 89
imp 3602 89
imp 3590 3603
imp 3604 89
imp 3605 89
imp 3225 3606
imp 3607 89
= 589 5
imp 3608 3609
imp 3589 3610
all 3611
all 3612
+ 1239 1
= 3614 51
imp 3615 89
all 3616
imp 3617 89
imp 3618 1340
= 767 0
imp 3620 1340
v n15
* 5 3622
s 3623
+ 3624 1
= 3625 278
imp 3626 89
all 3627
imp 3628 89
+ 283 3623
= 132 3630
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 3629 3635
imp 3636 89
imp 271 3637
imp 1282 3638
all 3639
all 3640
imp 3641 1302
imp 3642 89
imp 3643 89
imp 252 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
= 1048 800
imp 3653 89
imp 3652 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
= 237 1239
imp 3660 89
all 3661
imp 3662 89
imp 3620 89
* 1239 1
= 3665 117
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3664 3670
imp 3663 3671
imp 3672 89
imp 3659 3673
imp 3674 89
imp 3675 89
imp 3621 3676
imp 3677 89
imp 3678 89
imp 3619 3679
imp 3680 89
imp 3618 1405
imp 3620 1405
imp 1001 3638
all 3684
all 3685
imp 3686 1036
imp 3687 89
imp 3688 89
imp 252 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
= 64 800
imp 3698 89
imp 3697 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
= 3665 5
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 3664 3709
imp 3663 3710
imp 3711 89
imp 3704 3712
imp 3713 89
imp 3714 89
imp 3683 3715
imp 3716 89
imp 3717 89
imp 3682 3718
imp 3719 89
imp 3720 1600
imp 3681 3721
all 3722
all 3723
all 3724
+ 1501 1
= 3726 51
imp 3727 89
all 3728
imp 3729 89
imp 3730 1340
v n16
* 5 3732
s 3733
+ 3734 1
= 3735 278
imp 3736 89
all 3737
imp 3738 89
+ 283 3733
= 132 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3739 3745
imp 3746 89
imp 271 3747
imp 1282 3748
all 3749
all 3750
imp 3751 1302
imp 3752 89
imp 3753 89
imp 252 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 1533
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
= 237 1501
imp 3768 89
all 3769
imp 3770 89
* 1501 1
= 3772 117
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 1543 3777
imp 3771 3778
imp 3779 89
imp 3767 3780
imp 3781 89
imp 3782 89
imp 1500 3783
imp 3784 89
imp 3785 89
imp 3731 3786
imp 3787 89
imp 3730 1405
imp 1001 3748
all 3790
all 3791
imp 3792 1036
imp 3793 89
imp 3794 89
imp 252 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 1578
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
= 3772 5
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 1543 3813
imp 3771 3814
imp 3815 89
imp 3808 3816
imp 3817 89
imp 3818 89
imp 1562 3819
imp 3820 89
imp 3821 89
imp 3789 3822
imp 3823 89
imp 3824 1600
imp 3788 3825
all 3826
all 3827
all 3828
all 3829
spec 1607 272 1934
spec 3830 132 3831
spec 3725 117 3832
spec 3613 5 3833
spec 3527 17 3834
spec 3442 1 3835
mp 3347 3836 1934
mp 3325 3837 1934
mp 3328 1934 3838
intro 3839
gen 3840
mp 3327 1934 3841
intro 3842
dne 3843
mp 37 1934 3844
intro 3845
gen 3846
mp 1756 1934 3847
intro 3848
dne 3849
intro 3850
intro 3851
gen 3852
gen 3853
gen 3854
gen 3855
mp 1779 3312 3856
intro 3857
imp 2983 1632
all 3859
imp 3353 1517
all 3861
all 3862
imp 3863 3373
imp 3864 89
imp 3865 89
imp 252 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 445
all 3875
= 1334 117
imp 3877 89
all 3878
imp 3879 89
imp 3876 3880
imp 3880 3876
imp 3882 89
imp 3881 3883
imp 3884 89
imp 1588 3885
imp 3860 3886
imp 1377 3887
imp 1542 3888
imp 2866 1577
all 3890
imp 3449 2852
all 3892
all 3893
imp 3894 3469
imp 3895 89
imp 3896 89
imp 252 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 2030
all 3906
= 1493 17
imp 3908 89
all 3909
imp 3910 89
imp 3907 3911
imp 3911 3907
imp 3913 89
imp 3912 3914
imp 3915 89
imp 2881 3916
imp 3891 3917
imp 1543 3918
imp 2875 3919
all 3920
imp 3139 1270
all 3922
imp 3534 3077
all 3924
all 3925
imp 3926 3554
imp 3927 89
imp 3928 89
imp 252 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 574
all 3938
= 2830 17
imp 3940 89
all 3941
imp 3942 89
imp 3939 3943
imp 3943 3939
imp 3945 89
imp 3944 3946
imp 3947 89
imp 3109 3948
imp 3923 3949
imp 1224 3950
imp 3102 3951
all 3952
all 3953
imp 3239 1270
all 3955
imp 1282 3181
all 3957
all 3958
imp 3959 1302
imp 3960 89
imp 3961 89
imp 252 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 574
all 3971
imp 3972 1319
imp 1319 3972
imp 3974 89
imp 3973 3975
imp 3976 89
imp 3210 3977
imp 3956 3978
imp 1224 3979
imp 3204 3980
all 3981
all 3982
all 3983
spec 1332 132 1934
spec 3984 117 3985
spec 3954 17 3986
spec 3921 5 3987
spec 3889 1 3988
mp 1238 3989 1934
mp 1224 3990 1934
imp 2996 3860
imp 3047 3891
all 3993
imp 3139 1408
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 1224 3109
imp 3102 4000
imp 4001 89
imp 3999 4002
imp 4003 89
imp 4004 89
imp 1407 4005
imp 4006 89
imp 4007 89
imp 3124 4008
imp 4009 89
imp 4010 3923
all 4011
all 4012
spec 1439 132 1934
spec 4013 17 4014
spec 3994 5 4015
spec 3992 1 4016
mp 1723 4017 1934
mp 1272 3991 4018
imp 2996 2780
imp 3047 3022
all 4021
imp 4010 4001
all 4023
all 4024
spec 1444 132 1934
spec 4025 17 4026
spec 4022 5 4027
spec 4020 1 4028
mp 1723 4029 1934
mp 1238 4030 1934
mp 1224 4031 1934
mp 1278 4019 4032
mp 1320 1934 1934
intro 4034
intro 4035
mp 1323 4033 4036
intro 4037
dne 4038
mp 1315 4039 1934
mp 1319 1934 4040
intro 4041
gen 4042
mp 1725 1934 4043
intro 4044
dne 4045
intro 4046
gen 4047
intro 4048
mp 1729 1934 4049
imp 1726 89
all 4051
imp 2560 89
all 4053
imp 4054 89
spec 1698 17 1934
spec 4055 1 4056
imp 2816 493
all 4058
mp 1321 1934 1934
intro 4060
intro 4061
mp 1323 4033 4062
intro 4063
dne 4064
imp 3050 2968
spec 4066 5 1934
spec 2997 1 1934
mp 1723 4068 1934
intro 4069
mp 2999 4067 4070
mp 1319 4065 4071
mp 1315 1934 4072
intro 4073
gen 4074
mp 1725 1934 4075
intro 4076
dne 4077
mp 4059 1934 4078
intro 4079
gen 4080
mp 4052 4057 4081
intro 4082
dne 4083
intro 4084
mp 1730 4050 4085
intro 4086
intro 4087
intro 4088
gen 4089
gen 4090
gen 4091
mp 1738 3858 4092
intro 4093
imp 1874 89
= 25 51
imp 4096 89
all 4097
imp 4098 89
imp 4099 1458
imp 1223 1458
imp 256 850
all 4102
all 4103
imp 4104 958
imp 4105 89
imp 4106 89
imp 252 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 1408
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 1224 1609
imp 1622 4121
imp 4122 89
imp 4120 4123
imp 4124 89
imp 4125 89
imp 4101 4126
imp 4127 89
imp 4128 89
imp 4100 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 1874 4134
imp 4095 1458
imp 4136 89
imp 4135 4137
imp 4138 89
spec 1700 0 1934
mp 1874 1934 1934
intro 4141
dne 4142
intro 4143
mp 4135 1934 4144
intro 2216
mp 4136 4145 4146
intro 4147
mp 4139 4140 4148
intro 4149
mp 1702 1934 4150
intro 4151
imp 1652 89
all 4153
spec 1698 1 1934
spec 1697 5 4155
imp 1214 1578
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 1543 1423
imp 1417 4162
imp 4163 89
imp 4161 4164
imp 4165 89
imp 4166 89
imp 1562 4167
imp 4168 89
imp 4169 89
imp 1406 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 1786 4175
imp 4176 1850
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
spec 4179 1 1934
intro 1934
mp 1653 1934 4183
mp 1630 1934 1934
intro 4185
dne 4186
intro 4187
mp 1655 4184 4188
intro 4189
mp 1658 4182 4190
intro 4191
mp 4181 1934 4192
intro 4193
gen 4194
mp 4154 4156 4195
intro 4196
dne 4197
mp 1702 1934 4198
intro 4199
mp 4095 4152 4200
intro 4201
dne 4202
gen 4203
gen 4204
mp 1704 4094 4205
intro 4206
imp 4052 89
spec 1698 5 1934
spec 4208 1 4209
imp 1773 89
all 4211
imp 4212 89
imp 1599 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
spec 4217 5 1934
spec 1755 1 1934
mp 1434 4221 1934
intro 4222
mp 1757 4220 4223
intro 4224
mp 4219 1934 4225
intro 4226
gen 4227
mp 1611 1934 4228
intro 4229
dne 4230
mp 4213 1934 4231
intro 4232
gen 4233
mp 1696 4210 4234
intro 4235
dne 4236
gen 4237
gen 4238
mp 1699 4207 4239
intro 4240
imp 456 4208
all 4242
all 4243
= 7 6
imp 4245 89
all 4246
imp 4247 89
= 7 173
imp 4249 89
all 4250
imp 4251 89
imp 4252 4208
imp 456 4055
all 4254
spec 4255 198 1934
spec 4253 1 4256
spec 97 198 1934
mp 4248 4257 4258
gen 4259
intro 4260
all 4253
imp 4243 4262
all 4263
= 7 0
imp 4265 89
all 4266
imp 4267 89
imp 4268 1697
all 4269
ind 4243
imp 102 191
imp 256 4272
= 742 17
imp 4274 89
all 4275
imp 4276 89
= 742 5
imp 4278 89
all 4279
imp 4280 89
imp 113 4281
imp 4277 4282
all 4283
spec 130 198 1934
spec 4284 0 4285
spec 4273 1 4286
mp 4268 4287 1934
spec 102 1 1934
mp 102 4288 4289
mp 185 2026 4290
intro 4291
dne 4292
intro 4293
gen 4294
mp 4270 4271 4295
imp 1456 89
imp 1404 1458
imp 1405 1458
imp 256 1105
all 4300
all 4301
imp 4302 958
imp 4303 89
imp 4304 89
imp 252 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
= 64 17
imp 4314 89
imp 4313 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 1875 1423
imp 1417 4321
imp 4322 89
imp 4320 4323
imp 4324 89
imp 4325 89
imp 4299 4326
imp 4327 89
imp 4328 89
imp 4298 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
spec 4051 0 1934
imp 1456 1458
imp 196 1458
imp 256 1017
all 4338
all 4339
imp 4340 958
imp 4341 89
imp 4342 89
imp 252 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
= 64 5
imp 4352 89
imp 4351 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 197 1472
imp 1470 4359
imp 4360 89
imp 4358 4361
imp 4362 89
imp 4363 89
imp 4337 4364
imp 4365 89
imp 4366 89
imp 4336 4367
imp 4368 89
spec 4332 1 1934
mp 4336 1934 4146
mp 4337 1934 4146
imp 4104 296
imp 4373 89
imp 4374 89
imp 252 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 56 89
imp 4383 4384
imp 4385 89
spec 4356 51 1934
spec 307 17 1934
mp 4383 1934 4388
mp 56 4389 2736
intro 4390
mp 4386 4387 4391
intro 4392
mp 4358 1934 4393
intro 4183
mp 4360 4394 4395
intro 4396
mp 4363 4372 4397
intro 4398
mp 4366 4371 4399
intro 4400
mp 4369 4370 4401
intro 4402
mp 4334 4335 4403
intro 4404
mp 4208 1934 4405
intro 4406
imp 2792 89
all 4408
imp 4409 89
imp 2895 89
all 4411
imp 4412 89
imp 500 4413
spec 4414 1 1934
+ 239 1
= 4416 17
imp 4417 89
all 4418
imp 4419 89
= 7 239
imp 4421 89
all 4422
imp 4423 89
* 51 17
s 4425
= 174 4426
imp 4427 89
all 4428
imp 4429 89
+ 4426 1
= 4431 5
imp 4432 89
all 4433
imp 4434 89
imp 4435 191
imp 4430 4436
s 55
spec 4284 4438 4285
spec 4437 5 4439
= 198 4438
= 6 1
imp 4442 191
spec 115 198 1934
spec 4443 4438 4444
= 1 239
= 239 1
+ 1 51
spec 15 1 1934
spec 14 51 4449
+ 5 51
= 1 4451
= 4451 1
+ 1 0
s 4454
+ 5 0
s 4456
= 4457 198
add0 1
law 4459
refl 4455
law 4461
subst 4458 4454 1 4460 4462
addS 1 0
law 4464
subst 4453 4455 198 4463 4465
refl 4448
law 4467
subst 4452 4448 198 4466 4468
= 239 198
refl 4438
law 4471
subst 4470 55 1 2736 4472
subst 4447 198 4448 4469 4473
subst 4447 4448 309 4450 4474
subst 4446 4438 309 4475 4472
subst 4442 4448 309 4450 4469
subst 4442 309 4438 4476 4477
mp 4441 4445 4478
mp 4424 4440 4479
+ 2307 1
= 4481 17
imp 4482 89
all 4483
imp 4484 89
= 4416 2307
imp 4486 89
all 4487
imp 4488 89
= 4431 2309
imp 4490 89
all 4491
imp 4492 89
+ 2309 1
= 4494 5
imp 4495 89
all 4496
imp 4497 89
imp 4498 4435
imp 4493 4499
* 51 117
s 4501
+ 4502 1
= 4503 17
imp 4504 89
all 4505
imp 4506 89
= 4503 5
imp 4508 89
all 4509
imp 4510 89
imp 113 4511
imp 4507 4512
all 4513
spec 130 4438 1934
spec 4514 331 4515
spec 4500 5 4516
= 4431 2310
imp 4518 89
all 4519
imp 4520 89
imp 113 4521
imp 318 4522
imp 1238 4523
= 4431 2329
imp 4525 89
all 4526
imp 4527 89
imp 113 4528
imp 318 4529
imp 1542 4530
all 4531
= 4431 153
imp 4533 89
all 4534
imp 4535 89
imp 113 4536
imp 318 4537
imp 1470 4538
all 4539
all 4540
spec 1693 51 1934
spec 4541 117 4542
spec 4532 1 4543
spec 4524 1 4544
imp 1404 89
imp 2968 89
= 7 272
imp 4548 89
all 4549
imp 4550 89
imp 4547 4551
spec 636 117 1934
spec 4552 51 4553
mp 4546 4554 1934
mp 1417 4545 4555
spec 2210 1 2211
mp 102 4557 4289
= 17 1
= 1418 0
subst 1868 1 0 1934 2067
mul0 117
law 4562
subst 4560 0 1 4561 4563
= 1 2307
refl 331
law 4566
subst 4565 331 5 1934 4567
subst 4559 331 0 4564 4568
mp 1405 1934 4569
intro 4570
subst 196 0 1 1934 2216
mp 196 4571 4572
intro 4573
mp 2123 4558 4574
mp 322 4556 4575
spec 97 1 1934
mp 97 4576 4577
mp 4489 4517 4578
= 2307 1
imp 4580 4498
spec 115 331 1934
spec 4581 5 4582
mp 918 4583 1934
mp 4485 4579 4584
mp 4420 4480 4585
mp 456 4415 4586
imp 3050 89
all 4588
imp 4589 89
imp 3155 89
all 4591
imp 4592 89
imp 3239 3507
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 3488 3210
imp 3204 4599
imp 4600 89
imp 4598 4601
imp 4602 89
imp 4603 89
imp 3505 4604
imp 4605 89
imp 4606 89
imp 3225 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
= 376 0
imp 3057 4616
imp 3059 4616
= 174 3453
imp 4619 89
all 4620
imp 4621 89
imp 4622 3077
all 4623
all 4624
s 1286
* 4626 5
s 4627
= 742 4628
imp 4629 89
all 4630
imp 4631 89
* 1 4628
+ 4633 117
= 17 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4632 4639
imp 4640 89
imp 4641 89
imp 4625 4642
imp 4643 89
imp 4644 89
imp 252 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 3093
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 3112
imp 4659 89
imp 4660 89
imp 4618 4661
imp 4662 89
imp 4663 89
imp 4617 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
spec 4613 173 1934
= 173 0
imp 2834 4671
imp 1499 4671
= 174 3357
imp 4674 89
all 4675
imp 4676 89
imp 4677 2852
all 4678
all 4679
s 866
* 4681 5
s 4682
= 742 4683
imp 4684 89
all 4685
imp 4686 89
* 1 4683
+ 4688 117
= 17 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4687 4694
imp 4695 89
imp 4696 89
imp 4680 4697
imp 4698 89
imp 4699 89
imp 252 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 3330
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
= 2876 17
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 1543 4718
imp 2875 4719
imp 4720 89
imp 4713 4721
imp 4722 89
imp 4723 89
imp 4673 4724
imp 4725 89
imp 4726 89
imp 4672 4727
imp 4728 89
spec 4667 5 1934
mp 2834 1934 1934
intro 4731
dne 4732
intro 4733
mp 4672 1934 4734
mp 1499 1934 1934
intro 4736
dne 4737
intro 4738
mp 4673 1934 4739
= 174 1286
imp 4741 89
all 4742
imp 4743 89
imp 4744 1517
all 4745
all 4746
* 117 800
s 4748
+ 4749 1
s 640
* 4751 5
s 4752
= 4750 4753
imp 4754 89
all 4755
imp 4756 89
* 1 4753
+ 4758 4748
= 17 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4757 4764
imp 4765 89
imp 4766 89
imp 4747 4767
imp 4768 89
imp 4769 89
imp 252 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
* 1 589
* 4779 5
= 4780 132
imp 4781 89
imp 4778 4782
imp 4783 89
spec 4711 4779 1934
* 117 1239
s 4786
+ 4787 1
= 4788 4683
imp 4789 89
all 4790
imp 4791 89
+ 4688 4786
= 17 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4792 4798
imp 4799 89
imp 4800 89
imp 4680 4801
imp 4802 89
imp 4803 89
imp 252 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 3015 4812
imp 760 3077
all 4814
all 4815
imp 4816 854
imp 4817 89
imp 4818 89
imp 252 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 870 3077
all 4828
all 4829
* 117 1501
s 4831
+ 4832 1
= 4833 879
imp 4834 89
all 4835
imp 4836 89
+ 884 4831
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4837 4843
imp 4844 89
imp 4845 89
imp 4830 4846
imp 4847 89
imp 4848 89
imp 252 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4827 4857
all 4858
spec 907 589 1934
spec 4859 17 4860
spec 4813 1 4861
mp 1576 4862 1934
mp 4778 1934 4863
* 835 17
= 4865 1
* 589 64
* 5 17
* 596 4868
= 4869 1
* 589 117
= 4869 2876
refl 4867
law 4873
subst 4872 64 117 1934 4874
subst 4870 4871 132 1934 4875
* 1 927
= 1 4869
* 1 2329
* 596 17
* 5 4880
= 4881 59
* 1 596
= 2876 4883
spec 66 589 1934
spec 4884 5 4885
refl 4879
law 4887
subst 4882 2329 927 4886 4888
* 835 1
* 5 2876
= 4890 4891
spec 86 1 1934
spec 85 589 4893
spec 4892 5 4894
* 1544 5
* 596 5
* 4897 17
= 4898 1369
spec 4884 1 4885
refl 4896
law 4901
subst 4899 1544 4779 4900 4902
= 1 4898
* 4897 1
* 596 59
= 4905 4906
* 767 5
* 4908 1
* 767 59
= 4909 4910
all 4911
spec 86 589 1934
spec 4912 1 4913
spec 4907 5 4914
subst 4904 4896 4867 4915 4902
subst 4870 4896 4780 4903 4916
subst 4870 4780 4879 4895 4917
subst 4870 4879 4877 4889 4918
subst 4878 4867 4877 4919 4874
subst 4866 4879 4877 4889 4895
subst 4866 4877 4867 4920 4921
subst 4866 4867 132 4876 4922
mp 4781 4864 4923
intro 4924
mp 4784 4785 4925
intro 4926
mp 4713 1934 4927
mp 2875 1934 1934
= 272 1
= 2876 0
refl 117
law 4932
subst 1787 117 0 1934 4933
mul0 589
law 4935
subst 4931 0 117 4934 4936
* 596 132
= 1 4938
refl 4871
law 4940
subst 4939 4871 132 1934 4941
subst 4930 4871 0 4937 4942
mp 1499 1934 4943
intro 4944
mp 1377 4929 4945
intro 4946
intro 4947
mp 4720 4928 4948
intro 4949
mp 4723 4740 4950
intro 4951
mp 4726 4735 4952
intro 4953
mp 4729 4730 4954
intro 4955
mp 4669 4670 4956
intro 4957
intro 4958
mp 1270 1934 1934
intro 4960
intro 4961
mp 2542 1934 4962
intro 4963
dne 4964
mp 1270 4959 4965
intro 4966
mp 1576 1934 1934
intro 4968
intro 4969
mp 2542 1934 4970
intro 4971
dne 4972
mp 1576 4967 4973
intro 4974
mp 2543 4975 1934
mp 4615 1934 4976
intro 4977
gen 4978
mp 2545 1934 4979
intro 4980
dne 4981
intro 4982
mp 2548 1934 1934
intro 4984
intro 4985
mp 2550 1934 4986
intro 4987
dne 4988
mp 2548 4983 4989
intro 4990
mp 2546 1934 1934
intro 4992
intro 4993
mp 2550 1934 4994
intro 4995
dne 4996
mp 2546 4991 4997
intro 4998
mp 2551 1934 1934
intro 5000
intro 5001
mp 2553 1934 5002
intro 5003
dne 5004
mp 2551 4999 5005
intro 5006
mp 1407 1934 1934
intro 5008
intro 5009
mp 2553 1934 5010
intro 5011
dne 5012
mp 1407 5007 5013
intro 5014
mp 2554 1934 1934
intro 5016
intro 5017
mp 2556 1934 5018
intro 5019
dne 5020
mp 2554 5015 5021
intro 5022
mp 1561 1934 1934
intro 5024
intro 5025
mp 2556 1934 5026
intro 5027
dne 5028
mp 1561 5023 5029
intro 5030
mp 2557 5031 1934
mp 4593 1934 5032
intro 5033
gen 5034
mp 2559 1934 5035
intro 5036
dne 5037
mp 4590 1934 5038
intro 5039
gen 5040
mp 4054 4587 5041
intro 5042
dne 5043
mp 4410 1934 5044
intro 5045
gen 5046
mp 920 1934 5047
intro 5048
dne 5049
mp 4208 1934 5050
intro 5051
mp 1472 4407 5052
intro 5053
dne 5054
mp 4208 1934 5055
intro 5056
mp 196 1934 1934
intro 5058
dne 5059
intro 5060
intro 5061
mp 4360 4394 5062
intro 5063
mp 4363 4372 5064
intro 5065
mp 4366 4371 5066
intro 5067
mp 4369 4370 5068
intro 5069
mp 4334 4335 5070
intro 5071
mp 4208 1934 5072
intro 5073
mp 197 5057 5074
intro 5075
dne 5076
mp 4208 1934 5077
intro 5078
= 237 51
imp 5080 89
all 5081
imp 5082 89
spec 186 51 1934
imp 712 1867
imp 1417 5085
imp 113 1867
imp 1622 5087
all 5088
spec 130 236 1934
spec 5089 17 5090
spec 5086 51 5091
mp 1470 5092 1934
mp 1456 5093 1934
mp 5083 5084 5094
intro 5095
dne 5096
intro 5097
intro 5098
mp 4360 4394 5099
intro 5100
mp 4363 4372 5101
intro 5102
mp 4366 4371 5103
intro 5104
mp 4369 4370 5105
intro 5106
mp 4334 4335 5107
intro 5108
mp 4208 1934 5109
intro 5110
mp 4297 5079 5111
intro 5112
dne 5113
intro 5114
= 7 132
imp 5116 89
all 5117
imp 5118 89
imp 5119 4413
spec 5120 1 1934
imp 126 191
imp 817 5122
spec 4284 5 4285
spec 5123 17 5124
mp 456 5125 1934
= 742 6
imp 5127 89
all 5128
imp 5129 89
imp 5130 126
spec 345 5 1934
spec 5131 17 5132
mp 663 5133 1934
mp 452 5126 5134
mp 500 5121 5135
intro 5136
gen 5137
mp 4255 5115 5138
intro 5139
gen 5140
intro 5141
gen 5142
mp 4264 4296 5143
mp 4244 4261 5144
gen 5145
mp 1699 4241 5146
intro 5147
* 638 17
+ 5149 1
= 5150 153
imp 5151 89
all 5152
imp 5153 89
= 1683 5149
imp 5155 89
all 5156
imp 5157 89
* 640 117
= 1130 5159
imp 5160 89
all 5161
imp 5162 89
+ 5159 1
= 5164 5
imp 5165 89
all 5166
imp 5167 89
= 1130 5
imp 5169 89
all 5170
imp 5171 89
imp 5168 5172
imp 5163 5173
s 1948
+ 5175 1
= 5176 17
imp 5177 89
all 5178
imp 5179 89
= 5176 5
imp 5181 89
all 5182
imp 5183 89
imp 113 5184
imp 5180 5185
all 5186
* 376 5
s 153
spec 130 5189 1934
spec 5187 5188 5190
spec 5174 70 5191
+ 151 51
+ 5193 1
= 5194 5149
imp 5195 89
all 5196
imp 5197 89
= 1683 5193
imp 5199 89
all 5200
imp 5201 89
+ 1128 51
= 1130 5203
imp 5204 89
all 5205
imp 5206 89
+ 5203 1
= 5208 5
imp 5209 89
all 5210
imp 5211 89
imp 5212 5172
imp 5207 5213
+ 153 51
spec 5187 5215 5190
spec 5214 5188 5216
= 5189 5215
= 1682 1
imp 5219 5172
spec 115 5189 1934
spec 5220 5215 5221
+ 51 2143
= 1 5193
= 5193 1
+ 2143 51
* 17 132
+ 5227 1
+ 1 5227
= 5228 5229
spec 15 2143 1934
spec 5230 51 5231
= 5193 4448
refl 5215
law 5234
subst 5233 153 2143 2151 5235
subst 5225 5226 5223 5232 5236
subst 5224 5215 5223 5237 5235
s 2143
+ 5227 51
= 1 5240
= 5240 1
+ 2143 0
s 5243
+ 5227 0
s 5245
= 5246 198
add0 2143
law 5248
refl 5244
law 5250
subst 5247 5243 2143 5249 5251
addS 2143 0
law 5253
subst 5242 5244 5239 5252 5254
refl 5226
law 5256
subst 5241 5226 5239 5255 5257
= 1682 198
refl 5189
law 5260
subst 5259 153 2143 2151 5261
subst 5219 5239 5226 5258 5262
subst 5219 5226 5223 5232 5263
subst 5219 5223 5215 5238 5264
mp 5218 5222 5265
mp 5202 5217 5266
+ 151 17
+ 5268 1
= 5269 5149
imp 5270 89
all 5271
imp 5272 89
= 5194 5268
imp 5274 89
all 5275
imp 5276 89
+ 1128 117
= 5208 5278
imp 5279 89
all 5280
imp 5281 89
+ 5278 1
= 5283 5
imp 5284 89
all 5285
imp 5286 89
imp 5287 5212
imp 5282 5288
+ 1948 51
+ 5290 1
= 5291 17
imp 5292 89
all 5293
imp 5294 89
= 5291 5
imp 5296 89
all 5297
imp 5298 89
imp 113 5299
imp 5295 5300
all 5301
+ 153 5
spec 130 5215 1934
spec 5302 5303 5304
spec 5289 5188 5305
= 152 151
imp 5307 89
all 5308
imp 5309 89
+ 1128 1
= 5311 1128
imp 5312 89
all 5313
imp 5314 89
= 5208 2239
imp 5316 89
all 5317
imp 5318 89
imp 322 5319
imp 5315 5320
+ 1948 1
= 5322 1948
imp 5323 89
all 5324
imp 5325 89
+ 1948 17
+ 5327 1
+ 1948 5
= 5328 5329
imp 5330 89
all 5331
imp 5332 89
imp 113 5333
imp 5326 5334
all 5335
+ 2082 1
= 5337 117
imp 5338 89
all 5339
imp 5340 89
+ 2082 17
+ 5342 1
= 5343 140
imp 5344 89
all 5345
imp 5346 89
imp 113 5347
imp 5341 5348
all 5349
all 5350
spec 149 153 1934
spec 5351 153 5352
spec 5336 51 5353
spec 5321 5 5354
spec 97 153 1934
mp 5310 5355 5356
mp 318 5357 1934
mp 5277 5306 5358
= 5303 5188
= 5268 1
imp 5361 5287
spec 115 5303 1934
spec 5362 5188 5363
+ 5 2143
= 1 5149
= 5149 1
+ 51 117
* 5368 5
+ 51 132
* 5370 17
= 5371 1
+ 238 153
+ 4425 151
= 5374 1
+ 5 153
+ 17 151
= 5377 25
refl 5376
law 5379
subst 5378 153 2143 2151 5380
+ 1 151
= 5374 5382
spec 56 5 1934
refl 5373
law 5385
subst 5383 238 5 5384 5386
subst 5375 5376 5365 5381 5387
* 5370 1
+ 55 1418
= 5389 5390
+ 51 5
* 5392 1
+ 55 59
= 5393 5394
all 5395
spec 80 51 1934
spec 5396 117 5397
spec 5391 5 5398
subst 5372 5373 5365 5388 5399
= 5149 1369
= 638 1
+ 117 51
+ 1 132
= 133 5404
spec 15 117 1934
spec 5405 51 5406
+ 132 51
= 1 5408
= 5408 1
+ 117 0
s 5411
+ 132 0
s 5413
= 5414 198
add0 117
law 5416
refl 5412
law 5418
subst 5415 5411 117 5417 5419
addS 117 0
law 5421
subst 5410 5412 376 5420 5422
refl 5403
law 5424
subst 5409 5403 376 5423 5425
subst 5402 5403 5368 5407 5426
refl 5188
law 5428
subst 5401 376 5368 5427 5429
subst 5367 5369 5365 5400 5430
subst 5366 5188 5365 5431 5429
+ 2143 5
spec 5230 5 5231
= 5268 42
refl 5303
law 5436
subst 5435 153 2143 2151 5437
subst 5361 5433 5365 5434 5438
subst 5361 5365 5188 5432 5439
mp 5360 5364 5440
mp 5273 5359 5441
mp 5198 5267 5442
mp 5158 5192 5443
= 5164 2307
imp 5445 89
all 5446
imp 5447 89
imp 126 5448
imp 2423 5449
* 866 17
+ 5451 1
= 5452 2310
imp 5453 89
all 5454
imp 5455 89
imp 113 5456
imp 2434 5457
all 5458
* 1286 17
+ 5460 1
= 5461 153
imp 5462 89
all 5463
imp 5464 89
imp 113 5465
imp 2448 5466
all 5467
all 5468
spec 162 376 1934
spec 5469 17 5470
spec 5459 5 5471
spec 5450 1 5472
mp 1681 5473 1934
mp 113 5474 1934
mp 5154 5444 5475
intro 5476
intro 5477
intro 5478
gen 5479
gen 5480
gen 5481
gen 5482
mp 1694 5148 5483
intro 5484
imp 2296 89
= 1273 117
imp 5487 89
all 5488
imp 5489 89
+ 2297 1
= 5491 132
imp 5492 89
all 5493
imp 5494 89
refl 17
law 5496
subst 1780 17 0 1934 5497
spec 92 132 1934
subst 1587 0 17 5498 5499
intro 5500
= 118 0
imp 5502 89
all 5503
imp 5504 89
spec 1667 17 1934
+ 117 132
+ 5507 1
+ 0 132
= 5508 5509
imp 5510 89
all 5511
imp 5512 89
+ 2170 1
+ 0 5
= 5514 5515
imp 5516 89
all 5517
imp 5518 89
= 133 0
imp 5520 89
all 5521
imp 5522 89
imp 5519 5523
+ 552 1
= 5525 18
imp 5526 89
all 5527
imp 5528 89
= 1334 17
imp 5530 89
all 5531
imp 5532 89
imp 5529 5533
all 5534
spec 171 17 1934
spec 5535 0 5536
spec 5524 117 5537
= 5491 5509
imp 5539 89
all 5540
imp 5541 89
= 5508 2297
imp 5543 89
all 5544
imp 5545 89
+ 132 272
+ 5547 1
+ 272 132
= 5548 5549
imp 5550 89
all 5551
imp 5552 89
+ 5549 1
= 5554 5
imp 5555 89
all 5556
imp 5557 89
= 5548 5
imp 5559 89
all 5560
imp 5561 89
imp 5558 5562
imp 5553 5563
+ 0 117
+ 272 589
+ 5566 1
= 5567 17
imp 5568 89
all 5569
imp 5570 89
= 5567 5
imp 5572 89
all 5573
imp 5574 89
imp 113 5575
imp 5571 5576
all 5577
+ 17 117
spec 130 5579 1934
spec 5578 2289 5580
spec 5564 5565 5581
= 5579 2289
= 5507 1
imp 5584 5562
spec 115 5579 1934
spec 5585 2289 5586
= 1 2297
spec 5405 17 5406
refl 2289
law 5590
subst 5588 2289 5579 5589 5591
mp 5583 5587 5592
mp 5546 5582 5593
= 133 5509
imp 5595 89
all 5596
imp 5597 89
= 5554 272
imp 5599 89
all 5600
imp 5601 89
imp 2968 5558
imp 5602 5603
+ 589 272
+ 5605 1
= 5606 17
imp 5607 89
all 5608
imp 5609 89
= 5606 5
imp 5611 89
all 5612
imp 5613 89
imp 113 5614
imp 5610 5615
all 5616
spec 130 2289 1934
spec 5617 117 5618
spec 5604 5565 5619
mp 5495 5620 1934
= 117 5565
= 132 1
imp 5623 2968
spec 115 117 1934
spec 5624 5565 5625
= 1 5509
spec 3 117 1934
refl 5565
law 5629
subst 5627 5565 117 5628 5630
mp 5622 5626 5631
mp 5598 5621 5632
mp 5542 5594 5633
mp 5513 5538 5634
mp 5505 5506 5635
mp 1223 5501 5636
intro 5637
+ 2310 1
= 5639 132
imp 5640 89
all 5641
imp 5642 89
= 5491 2310
imp 5644 89
all 5645
imp 5646 89
* 589 17
= 5554 5648
imp 5649 89
all 5650
imp 5651 89
+ 5648 1
= 5653 5
imp 5654 89
all 5655
imp 5656 89
imp 5657 5558
imp 5652 5658
spec 5617 1418 5618
spec 5659 117 5660
= 2289 1418
= 2297 1
imp 5663 5558
spec 115 2289 1934
spec 5664 1418 5665
= 1 2310
refl 1418
law 5668
subst 5667 1418 2289 1934 5669
mp 5662 5666 5670
mp 5647 5661 5671
= 4494 132
imp 5673 89
all 5674
imp 5675 89
= 5639 2309
imp 5677 89
all 5678
imp 5679 89
= 5653 4871
imp 5681 89
all 5682
imp 5683 89
+ 4871 1
= 5685 5
imp 5686 89
all 5687
imp 5688 89
imp 5689 5657
imp 5684 5690
* 596 117
+ 5692 1
= 5693 17
imp 5694 89
all 5695
imp 5696 89
= 5693 5
imp 5698 89
all 5699
imp 5700 89
imp 113 5701
imp 5697 5702
all 5703
spec 130 1418 1934
spec 5704 2307 5705
spec 5691 117 5706
= 1334 272
imp 5708 89
all 5709
imp 5710 89
= 1493 589
imp 5712 89
all 5713
imp 5714 89
= 5653 2329
imp 5716 89
all 5717
imp 5718 89
imp 113 5719
imp 5715 5720
= 2830 596
imp 5722 89
all 5723
imp 5724 89
+ 4880 1
= 5726 4897
imp 5727 89
all 5728
imp 5729 89
imp 113 5730
imp 5725 5731
all 5732
= 3053 117
imp 5734 89
all 5735
imp 5736 89
* 767 17
+ 5738 1
= 5739 153
imp 5740 89
all 5741
imp 5742 89
imp 113 5743
imp 5737 5744
all 5745
all 5746
spec 162 132 1934
spec 5747 132 5748
spec 5733 1 5749
spec 5721 5 5750
spec 97 132 1934
mp 5711 5751 5752
imp 365 357
spec 211 5 1934
spec 5754 1 5755
mp 205 5756 1934
mp 209 5753 5757
mp 5680 5707 5758
= 2307 117
= 2309 1
imp 5761 5689
spec 115 2307 1934
spec 5762 117 5763
mp 5760 5764 1934
mp 5676 5759 5765
mp 5643 5672 5766
mp 5495 5638 5767
mp 5490 1934 5768
intro 5769
= 1544 132
imp 5771 89
all 5772
imp 5773 89
spec 5772 1 1934
+ 132 1273
= 5776 2297
+ 1 2329
= 5778 5404
= 2329 132
imp 5779 5780
+ 1 4880
= 5782 13
= 4880 5
imp 5783 5784
all 5785
spec 46 1273 1934
spec 5786 117 5787
spec 5781 132 5788
+ 272 2329
= 5790 1
+ 4871 2329
= 5792 1
* 589 140
= 5794 1
= 5794 1544
refl 2325
law 5797
subst 5796 25 5 1934 5798
subst 5795 2310 2297 1934 5799
= 1 5794
* 589 118
+ 4871 1544
= 5802 5803
* 596 8
+ 4897 2876
= 5805 5806
all 5807
spec 74 272 1934
spec 5808 17 5809
spec 5804 1 5810
subst 5801 2325 2326 5811 5798
subst 5793 2325 2297 5800 5812
= 5790 5778
= 1 4871
refl 2309
law 5816
subst 5815 2309 132 1934 5817
refl 5776
law 5819
subst 5814 132 2309 5818 5820
subst 5791 2326 2297 5813 5821
mp 5777 5789 5822
mp 5487 5775 5823
intro 5824
mp 5774 1934 5825
intro 5826
gen 5827
mp 112 1934 5828
intro 5829
dne 5830
mp 5490 1934 5831
intro 5832
mp 205 5770 5833
intro 5834
dne 5835
mp 5490 1934 5836
intro 5837
gen 5838
mp 2292 1934 5839
intro 5840
dne 5841
mp 5486 1934 5842
intro 5843
gen 5844
mp 334 1934 5845
intro 5846
dne 5847
intro 5848
intro 5849
gen 5850
gen 5851
gen 5852
mp 1677 5485 5853
intro 5854
spec 219 1 1934
spec 218 0 5856
mp 1666 5857 1934
mp 102 5858 4289
intro 5859
gen 5860
mp 1668 5855 5861
intro 5862
mp 1655 1934 1934
intro 5864
intro 5865
mp 1657 1934 5866
intro 5867
dne 5868
mp 1654 5869 1934
mp 196 1934 5870
intro 5871
imp 4175 196
= 70 117
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 1726 196
all 5879
imp 1472 5880
spec 1616 5 1934
spec 5881 17 5882
mp 5878 5883 1934
spec 5873 1 5884
mp 1653 1934 1934
intro 5886
intro 5887
mp 1657 1934 5888
intro 5889
dne 5890
mp 1630 5891 1934
mp 1652 5885 5892
mp 196 1934 5893
intro 5894
mp 1654 5872 5895
intro 5896
dne 5897
intro 5898
gen 5899
intro 5900
gen 5901
gen 5902
mp 1663 5863 5903
intro 5904
= 1048 117
imp 5906 89
imp 4313 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 2234 89
imp 1224 5913
imp 1417 5914
imp 5915 89
imp 5912 5916
imp 5917 89
imp 5918 89
imp 4101 5919
imp 5920 89
imp 5921 89
imp 4298 5922
imp 5923 89
imp 1338 1458
imp 1340 1458
imp 256 1255
all 5927
all 5928
imp 5929 958
imp 5930 89
imp 5931 89
imp 252 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 1633
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 1746
imp 5946 89
imp 5947 89
imp 5926 5948
imp 5949 89
imp 5950 89
imp 5925 5951
imp 5952 89
imp 5953 1223
imp 1393 5954
imp 2866 3093
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 3431
imp 5961 89
imp 5962 89
imp 3125 5963
imp 5964 89
imp 5965 89
imp 2835 5966
imp 5967 89
= 132 5
imp 5968 5969
imp 3407 5970
all 5971
all 5972
imp 3057 1340
imp 3444 1340
imp 1282 3077
all 5976
all 5977
imp 5978 1302
imp 5979 89
imp 5980 89
imp 252 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
= 1048 596
imp 5990 89
imp 5989 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
= 3104 117
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 3488 6001
imp 3102 6002
imp 6003 89
imp 5996 6004
imp 6005 89
imp 6006 89
imp 5975 6007
imp 6008 89
imp 6009 89
imp 5974 6010
imp 6011 89
imp 3523 1600
imp 6012 6013
all 6014
all 6015
all 6016
imp 3163 1340
imp 3970 1533
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 1543 3578
imp 3204 6024
imp 6025 89
imp 6023 6026
imp 6027 89
imp 6028 89
imp 1500 6029
imp 6030 89
imp 6031 89
imp 6018 6032
imp 6033 89
imp 3239 1578
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 1543 3210
imp 3204 6040
imp 6041 89
imp 6039 6042
imp 6043 89
imp 6044 89
imp 1562 6045
imp 6046 89
imp 6047 89
imp 3225 6048
imp 6049 89
imp 6050 1600
imp 6034 6051
all 6052
all 6053
all 6054
all 6055
spec 1607 117 1934
spec 6056 17 6057
spec 6017 5 6058
spec 5973 1 6059
spec 1603 0 6060
spec 5955 17 6061
mp 1434 6062 1934
mp 4298 1934 4146
mp 4101 1934 4146
imp 4340 296
imp 6066 89
imp 6067 89
imp 252 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
= 4425 17
imp 6077 89
imp 6076 6078
imp 6079 89
spec 5910 51 1934
spec 307 117 1934
mp 6076 1934 6082
spec 56 17 1934
mp 6077 6083 6084
intro 6085
mp 6080 6081 6086
intro 6087
mp 5912 1934 6088
mp 5915 6089 4395
intro 6090
mp 5918 6065 6091
intro 6092
mp 5921 6064 6093
intro 6094
mp 5924 6063 6095
mp 1405 1934 6096
intro 6097
gen 6098
mp 1611 1934 6099
intro 6100
dne 6101
intro 6102
gen 6103
intro 6104
gen 6105
gen 6106
mp 1617 5905 6107
intro 6108
imp 1497 89
= 25 132
imp 6111 89
all 6112
imp 6113 89
= 8 272
imp 6115 89
all 6116
imp 6117 89
imp 6118 5623
imp 2968 6119
spec 219 117 1934
spec 6120 5 6121
imp 1531 2030
all 6123
imp 6124 1319
imp 1319 6124
imp 6126 89
imp 6125 6127
imp 1576 1577
all 6129
imp 3015 3092
all 6131
imp 3384 3276
all 6133
imp 6134 3880
imp 3880 6134
imp 6136 89
imp 6135 6137
imp 6138 89
imp 2881 6139
imp 6132 6140
imp 3103 6141
imp 2875 6142
imp 3139 3506
all 6144
= 59 767
imp 6146 89
all 6147
imp 6148 89
imp 3480 6149
all 6150
imp 6151 3911
imp 3911 6151
imp 6153 89
imp 6152 6154
imp 6155 89
imp 3109 6156
imp 6145 6157
imp 3488 6158
imp 3102 6159
all 6160
imp 3565 574
all 6162
imp 6163 3943
imp 3943 6163
imp 6165 89
imp 6164 6166
imp 6167 89
imp 3210 6168
imp 3956 6169
imp 1224 6170
imp 3204 6171
all 6172
all 6173
imp 3697 1270
all 6175
imp 3652 574
all 6177
imp 6178 1319
imp 1319 6178
imp 6180 89
imp 6179 6181
imp 6182 89
imp 3709 6183
imp 6176 6184
imp 1224 6185
imp 3663 6186
all 6187
all 6188
all 6189
spec 1332 272 1934
spec 6190 117 6191
spec 6174 132 6192
spec 6161 5 6193
spec 6143 1 6194
= 2830 5
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
= 7 596
imp 6201 89
all 6202
imp 6203 89
imp 6200 6204
spec 636 272 1934
spec 6205 51 6206
mp 6110 6207 1934
mp 1542 6195 6208
mp 1543 6209 1934
imp 3015 3093
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 3431
imp 6216 89
imp 6217 89
imp 3060 6218
imp 6219 89
imp 6220 89
imp 3000 6221
imp 6222 89
imp 6223 6132
imp 3523 6145
all 6225
imp 3239 1408
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 1224 3210
imp 3204 6232
imp 6233 89
imp 6231 6234
imp 6235 89
imp 6236 89
imp 1407 6237
imp 6238 89
imp 6239 89
imp 3225 6240
imp 6241 89
imp 6242 3956
all 6243
all 6244
spec 1439 272 1934
spec 6245 132 6246
spec 6226 5 6247
spec 6224 1 6248
mp 1599 6249 1934
mp 6130 6210 6250
imp 6223 3430
imp 3523 3514
all 6253
imp 6242 6233
all 6255
all 6256
spec 1444 272 1934
spec 6257 132 6258
spec 6254 5 6259
spec 6252 1 6260
mp 1599 6261 1934
mp 1542 6262 6208
mp 1543 6263 1934
mp 1588 6251 6264
mp 6125 1934 1934
intro 6266
intro 6267
mp 6128 6265 6268
intro 6269
dne 6270
imp 3384 3093
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 3431
imp 6277 89
imp 6278 89
imp 3349 6279
imp 6280 89
imp 6281 89
imp 3348 6282
imp 6283 89
imp 6284 6134
imp 3139 6149
all 6286
imp 3523 6287
all 6288
imp 3239 574
all 6290
imp 6242 6291
all 6292
all 6293
spec 1451 272 1934
spec 6294 132 6295
spec 6289 117 6296
spec 6285 17 6297
mp 1560 6298 1934
mp 6124 6271 6299
mp 1319 6122 6300
imp 1576 2030
all 6302
imp 6303 6114
imp 6114 6303
imp 6305 89
imp 6304 6306
imp 1531 1532
all 6308
imp 3384 3092
all 6310
imp 3015 3276
all 6312
= 118 272
imp 6314 89
all 6315
imp 6316 89
imp 6313 6317
imp 6317 6313
imp 6319 89
imp 6318 6320
imp 6321 89
imp 2881 6322
imp 6311 6323
imp 3103 6324
imp 2875 6325
imp 5989 6149
all 6327
imp 6328 1319
imp 1319 6328
imp 6330 89
imp 6329 6331
imp 6332 89
imp 3109 6333
imp 6145 6334
imp 3488 6335
imp 3102 6336
all 6337
imp 3353 3181
all 6339
all 6340
imp 6341 3373
imp 6342 89
imp 6343 89
imp 252 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 574
all 6353
imp 6354 5533
imp 5533 6354
imp 6356 89
imp 6355 6357
imp 6358 89
imp 3210 6359
imp 3956 6360
imp 1224 6361
imp 3204 6362
all 6363
all 6364
spec 6190 5 6191
spec 6365 132 6366
spec 6338 117 6367
spec 6326 17 6368
mp 1542 6369 6208
mp 1543 6370 1934
imp 6284 6311
spec 6226 117 6247
spec 6372 17 6373
mp 1560 6374 1934
mp 6309 6371 6375
imp 6284 3430
spec 6254 117 6259
spec 6377 17 6378
mp 1560 6379 1934
mp 1542 6380 6208
mp 1543 6381 1934
mp 1549 6376 6382
mp 6304 1934 1934
intro 6384
intro 6385
mp 6307 6383 6386
intro 6387
dne 6388
imp 6223 6313
spec 6289 5 6296
spec 6390 1 6391
mp 1599 6392 1934
mp 6303 6389 6393
mp 6114 6301 6394
mp 1600 1934 6395
intro 6396
imp 1576 1461
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 1471 1588
imp 1542 6403
imp 6404 89
imp 6402 6405
imp 6406 89
imp 6407 89
imp 1459 6408
imp 6409 89
imp 6410 89
imp 1561 6411
imp 6412 89
imp 1458 1223
imp 3015 1461
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 1471 2881
imp 2875 6420
imp 6421 89
imp 6419 6422
imp 6423 89
imp 6424 89
imp 6414 6425
imp 6426 89
imp 6427 89
imp 3000 6428
imp 6429 89
imp 6430 1223
imp 3139 1461
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 1471 3109
imp 3102 6437
imp 6438 89
imp 6436 6439
imp 6440 89
imp 6441 89
imp 1459 6442
imp 6443 89
imp 6444 89
imp 3124 6445
imp 6446 89
imp 6447 1405
all 6448
spec 1486 272 1934
spec 6449 5 6450
spec 6431 1 6451
imp 196 1223
= 1369 5
imp 6454 89
imp 3015 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 197 4718
imp 2875 6461
imp 6462 89
imp 6460 6463
imp 6464 89
imp 6465 89
imp 6453 6466
imp 6467 89
imp 6468 89
imp 3000 6469
imp 6470 89
subst 6471 132 0 1934 1934
mp 6413 6452 6472
refl 5
law 6474
subst 1624 5 0 6473 6475
imp 1458 1340
= 1048 0
imp 6478 89
imp 1531 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 1471 1549
imp 1542 6485
imp 6486 89
imp 6484 6487
imp 6488 89
imp 6489 89
imp 6477 6490
imp 6491 89
imp 6492 89
imp 1498 6493
imp 6494 89
imp 1458 1499
imp 3384 1461
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 6422
imp 6502 89
imp 6503 89
imp 6496 6504
imp 6505 89
imp 6506 89
imp 3348 6507
imp 6508 89
imp 6509 1499
spec 6449 117 6450
spec 6510 17 6511
imp 196 1499
= 2148 5
imp 6514 89
imp 3384 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
= 2876 132
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 197 6525
imp 2875 6526
imp 6527 89
imp 6520 6528
imp 6529 89
imp 6530 89
imp 6513 6531
imp 6532 89
imp 6533 89
imp 3348 6534
imp 6535 89
subst 6536 132 0 1934 1934
mp 6495 6512 6537
subst 5623 0 5 6476 6538
mp 1600 1934 6539
intro 6540
mp 1543 6397 6541
intro 6542
dne 6543
mp 1600 1934 6544
intro 6545
imp 6223 3000
imp 3523 3124
all 6548
imp 6242 3225
all 6550
all 6551
spec 1491 272 1934
spec 6552 132 6553
spec 6549 5 6554
spec 6547 1 6555
mp 1599 6556 1934
mp 1497 6557 1934
subst 1624 5 0 6558 6475
imp 6284 3348
spec 6549 117 6554
spec 6560 17 6561
mp 1560 6562 1934
mp 1497 6563 1934
subst 5623 0 5 6559 6564
mp 1600 1934 6565
intro 6566
mp 6110 6546 6567
intro 6568
dne 6569
intro 6570
intro 6571
gen 6572
gen 6573
gen 6574
gen 6575
gen 6576
gen 6577
mp 1608 6109 6578
intro 6579
mp 1404 1934 1934
intro 6581
mp 1425 1934 1934
intro 6583
intro 6584
mp 1427 1934 6585
intro 6586
dne 6587
mp 1425 6582 6588
intro 6589
mp 1413 1934 1934
intro 6591
intro 6592
mp 1427 1934 6593
intro 6594
dne 6595
mp 1413 6590 6596
intro 6597
mp 1428 1934 1934
intro 6599
intro 6600
mp 1430 1934 6601
intro 6602
dne 6603
mp 1428 6598 6604
intro 6605
mp 1430 1934 5010
intro 6607
dne 6608
mp 1407 6606 6609
intro 6610
mp 1431 1934 1934
intro 6612
intro 6613
mp 1433 1934 6614
intro 6615
dne 6616
mp 1431 6611 6617
intro 6618
mp 1406 1934 1934
intro 6620
intro 6621
mp 1433 1934 6622
intro 6623
dne 6624
mp 1406 6619 6625
intro 6626
mp 1434 6627 1934
intro 6628
intro 6629
gen 6630
gen 6631
gen 6632
gen 6633
mp 1492 6580 6634
intro 6635
mp 1458 1934 2216
intro 6637
mp 1474 1934 1934
intro 6639
intro 6640
mp 1476 1934 6641
intro 6642
dne 6643
mp 1474 6638 6644
intro 6645
mp 1466 1934 1934
intro 6647
intro 6648
mp 1476 1934 6649
intro 6650
dne 6651
mp 1466 6646 6652
intro 6653
mp 1477 1934 1934
intro 6655
intro 6656
mp 1479 1934 6657
intro 6658
dne 6659
mp 1477 6654 6660
intro 6661
mp 1459 1934 1934
intro 6663
intro 6664
mp 1479 1934 6665
intro 6666
dne 6667
mp 1459 6662 6668
intro 6669
mp 1480 1934 1934
intro 6671
intro 6672
mp 1482 1934 6673
intro 6674
dne 6675
mp 1480 6670 6676
intro 6677
mp 1457 1934 1934
intro 6679
intro 6680
mp 1482 1934 6681
intro 6682
dne 6683
mp 1457 6678 6684
intro 6685
mp 1483 6686 1934
intro 6687
gen 6688
gen 6689
gen 6690
mp 1487 6636 6691
intro 6692
spec 572 5 1934
imp 1368 1370
imp 1560 6695
= 1369 589
imp 6697 89
imp 3384 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 3103 4718
imp 2875 6704
imp 6705 89
imp 6703 6706
imp 6707 89
imp 6708 89
imp 3349 6709
imp 6710 89
imp 6711 89
imp 3348 6712
imp 6713 89
imp 1531 1577
imp 6714 6715
all 6716
imp 3444 1223
= 1369 596
imp 6719 89
imp 3091 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
= 3104 17
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 3488 6730
imp 3102 6731
imp 6732 89
imp 6725 6733
imp 6734 89
imp 6735 89
imp 6718 6736
imp 6737 89
imp 6738 89
imp 3058 6739
imp 6740 89
imp 2866 3092
imp 6741 6742
all 6743
all 6744
imp 3195 1371
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
= 3205 17
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 1377 6755
imp 3204 6756
imp 6757 89
imp 6750 6758
imp 6759 89
imp 6760 89
imp 1341 6761
imp 6762 89
imp 6763 89
imp 3164 6764
imp 6765 89
imp 6766 3922
all 6767
all 6768
all 6769
spec 1399 132 1934
spec 6770 117 6771
spec 6745 17 6772
spec 6717 5 6773
spec 6696 1 6774
mp 1393 6775 1934
mp 1214 6776 1934
mp 1270 6694 6777
intro 6778
intro 6779
gen 6780
intro 6781
gen 6782
gen 6783
gen 6784
gen 6785
mp 1452 6693 6786
intro 6787
mp 1417 1934 1934
mp 1224 6789 1934
intro 6790
mp 1425 6791 6588
intro 6792
mp 1413 6793 6596
intro 6794
mp 1428 6795 6604
intro 6796
mp 1407 6797 6609
intro 6798
mp 1431 6799 6617
intro 6800
mp 1406 6801 6625
intro 6802
mp 1434 6803 1934
intro 6804
intro 6805
intro 6806
gen 6807
gen 6808
gen 6809
gen 6810
mp 1445 6788 6811
intro 6812
intro 6777
gen 6814
intro 6815
gen 6816
gen 6817
gen 6818
gen 6819
mp 1440 6813 6820
intro 6821
= 4868 132
imp 1344 1189
imp 6824 89
imp 6825 89
imp 252 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
= 639 1288
imp 6835 89
all 6836
imp 6837 89
+ 1293 132
= 17 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6838 6844
imp 6845 89
imp 6846 89
imp 1520 6847
imp 6848 89
imp 6849 89
imp 252 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 1531 109
imp 6858 6859
= 639 3359
imp 6861 89
all 6862
imp 6863 89
+ 3364 132
= 17 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6864 6870
imp 6871 89
imp 6872 89
imp 3356 6873
imp 6874 89
imp 6875 89
imp 252 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 3384 109
imp 6884 6885
all 6886
imp 3128 1072
imp 6888 89
imp 6889 89
imp 252 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 3139 109
imp 6898 6899
all 6900
all 6901
spec 1088 272 1934
spec 6902 117 6903
spec 6887 1 6904
spec 6860 5 6905
mp 1368 6906 1934
mp 6834 6907 1934
subst 1532 1 5 6908 1934
intro 6909
mp 1370 1934 1934
intro 6911
intro 6912
mp 1372 1934 6913
intro 6914
dne 6915
mp 1370 6910 6916
intro 6917
mp 1368 1934 1934
intro 6919
intro 6920
mp 1372 1934 6921
intro 6922
dne 6923
mp 1368 6918 6924
intro 6925
mp 1373 6926 1934
mp 6823 1934 6927
intro 6928
gen 6929
mp 1375 1934 6930
intro 6931
dne 6932
intro 6933
mp 1384 1934 1934
intro 6935
intro 6936
mp 1386 1934 6937
intro 6938
dne 6939
mp 1384 6934 6940
intro 6941
mp 1376 1934 1934
intro 6943
intro 6944
mp 1386 1934 6945
intro 6946
dne 6947
mp 1376 6942 6948
intro 6949
mp 1387 1934 1934
intro 6951
intro 6952
mp 1389 1934 6953
intro 6954
dne 6955
mp 1387 6950 6956
intro 6957
mp 1341 1934 1934
intro 6959
intro 6960
mp 1389 1934 6961
intro 6962
dne 6963
mp 1341 6958 6964
intro 6965
mp 1390 1934 1934
intro 6967
intro 6968
mp 1392 1934 6969
intro 6970
dne 6971
mp 1390 6966 6972
intro 6973
mp 1339 1934 1934
intro 6975
intro 6976
mp 1392 1934 6977
intro 6978
dne 6979
mp 1339 6974 6980
intro 6981
mp 1393 6982 1934
intro 6983
intro 6984
gen 6985
gen 6986
gen 6987
gen 6988
gen 6989
mp 1400 6822 6990
intro 6991
imp 1269 89
all 6993
imp 760 1517
all 6995
all 6996
imp 6997 854
imp 6998 89
imp 6999 89
imp 252 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
spec 912 132 1934
spec 7011 5 7012
imp 3874 89
all 7014
imp 760 2852
all 7016
all 7017
imp 7018 854
imp 7019 89
imp 7020 89
imp 252 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
spec 912 272 1934
spec 7032 132 7033
* 17 596
* 7035 1
= 7036 272
imp 7037 89
all 7038
imp 7039 89
* 17 117
= 7036 7041
imp 7042 89
all 7043
imp 7044 89
* 117 767
* 7046 1
= 7047 153
imp 7048 89
all 7049
imp 7050 89
imp 7051 3108
imp 1224 7052
* 151 1
= 7054 2307
imp 7055 89
all 7056
imp 7057 89
imp 7058 917
imp 1377 7059
all 7060
spec 1233 5 1934
spec 7061 589 7062
spec 7053 17 7063
subst 1624 5 0 1934 6475
spec 49 17 1934
subst 6478 0 5 7065 7066
= 1 7041
refl 4868
law 7069
subst 7068 4868 132 1934 7070
subst 4930 4868 0 7067 7071
mp 1499 1934 7072
intro 7073
mp 1875 7064 7074
= 7047 5
imp 7076 89
all 7077
imp 7078 89
subst 7079 132 4868 7071 1934
mp 7045 7075 7080
mp 3395 1934 7081
intro 7082
= 7036 5
imp 7084 89
all 7085
imp 7086 89
= 7047 17
imp 7088 89
all 7089
imp 7090 89
imp 917 7079
imp 7091 7092
* 132 800
* 7094 1
= 7095 17
imp 7096 89
all 7097
imp 7098 89
= 7095 5
imp 7100 89
all 7101
imp 7102 89
imp 917 7103
imp 7099 7104
all 7105
spec 925 927 1934
spec 7106 1 7107
spec 7093 132 7108
imp 4677 1517
all 7110
all 7111
s 7094
+ 7113 1
= 7114 4683
imp 7115 89
all 7116
imp 7117 89
+ 4688 7094
= 17 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7118 7124
imp 7125 89
imp 7126 89
imp 7112 7127
imp 7128 89
imp 7129 89
imp 252 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
= 639 589
imp 7139 89
all 7140
imp 7141 89
= 2419 596
imp 7143 89
all 7144
imp 7145 89
imp 4622 2852
all 7147
all 7148
* 272 1239
s 7150
+ 7151 1
= 7152 4628
imp 7153 89
all 7154
imp 7155 89
+ 4633 7150
= 17 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7156 7162
imp 7163 89
imp 7164 89
imp 7149 7165
imp 7166 89
imp 7167 89
imp 252 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 3905 7079
imp 7176 7177
imp 7146 7178
= 2430 767
imp 7180 89
all 7181
imp 7182 89
= 174 3538
imp 7184 89
all 7185
imp 7186 89
imp 7187 3077
all 7188
all 7189
s 3357
* 7191 5
s 7192
= 639 7193
imp 7194 89
all 7195
imp 7196 89
* 1 7193
+ 7198 132
= 17 7199
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 7197 7204
imp 7205 89
imp 7206 89
imp 7190 7207
imp 7208 89
imp 7209 89
imp 252 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 3937 917
imp 7218 7219
imp 7183 7220
all 7221
s 1501
= 174 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 3181
all 7228
all 7229
s 3453
* 7231 5
s 7232
= 639 7233
imp 7234 89
all 7235
imp 7236 89
* 1 7233
+ 7238 132
= 17 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 7237 7244
imp 7245 89
imp 7246 89
imp 7230 7247
imp 7248 89
imp 7249 89
imp 252 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 3239 917
imp 7258 7259
imp 2448 7260
all 7261
all 7262
imp 1170 3638
all 7264
all 7265
imp 7266 1189
imp 7267 89
imp 7268 89
imp 252 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 3697 917
imp 7277 7278
imp 137 7279
all 7280
all 7281
all 7282
spec 1221 589 1934
spec 7283 376 7284
spec 7263 272 7285
spec 7222 927 7286
spec 7179 1 7287
= 1493 132
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
spec 6205 117 6206
mp 7293 7294 1934
mp 7142 7288 7295
imp 2972 1189
imp 7297 89
imp 7298 89
imp 252 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
= 4788 4628
imp 7308 89
all 7309
imp 7310 89
+ 4633 4786
= 17 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7311 7317
imp 7318 89
imp 7319 89
imp 7149 7320
imp 7321 89
imp 7322 89
imp 252 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 3423 7331
spec 4859 117 4860
spec 7332 5 7333
mp 7307 7334 1934
mp 7138 7296 7335
mp 3874 7336 1934
mp 7087 7109 7337
spec 3906 1 1934
mp 3874 7339 1934
mp 445 7338 7340
mp 7040 7083 7341
intro 7342
imp 3423 1532
spec 7344 5 1934
mp 7307 7345 1934
mp 6823 7343 7346
mp 89 1934 7347
intro 7348
gen 7349
mp 7015 7034 7350
intro 7351
dne 7352
mp 89 1934 7353
intro 7354
gen 7355
mp 6994 7013 7356
intro 7357
dne 7358
intro 7359
dne 7360
intro 7361
mp 1320 1934 7362
imp 2983 89
all 7364
spec 7032 17 7033
= 70 272
imp 7367 89
all 7368
imp 7369 89
imp 917 1422
imp 5486 7371
all 7372
spec 925 5 1934
spec 7373 1 7374
spec 923 132 7375
imp 3863 6873
imp 7377 89
imp 7378 89
imp 252 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
= 2830 272
imp 7388 89
all 7389
imp 7390 89
= 2419 3455
imp 7392 89
all 7393
imp 7394 89
+ 3460 272
= 17 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7395 7401
imp 7402 89
imp 7403 89
imp 3894 7404
imp 7405 89
imp 7406 89
imp 252 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 3423 921
imp 7415 7416
imp 7391 7417
= 3053 589
imp 7419 89
all 7420
imp 7421 89
= 639 3540
imp 7423 89
all 7424
imp 7425 89
+ 3545 132
= 17 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7426 7432
imp 7433 89
imp 7434 89
imp 3926 7435
imp 7436 89
imp 7437 89
imp 252 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 3353 3077
all 7447
all 7448
imp 7449 3373
imp 7450 89
imp 7451 89
imp 252 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 917
imp 7446 7461
imp 7422 7462
all 7463
= 3159 117
imp 7465 89
all 7466
imp 7467 89
= 174 3061
imp 7469 89
all 7470
imp 7471 89
imp 7472 3181
all 7473
all 7474
* 7223 5
s 7476
= 639 7477
imp 7478 89
all 7479
imp 7480 89
* 1 7477
+ 7482 132
= 17 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7481 7488
imp 7489 89
imp 7490 89
imp 7475 7491
imp 7492 89
imp 7493 89
imp 252 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 7259
imp 7468 7503
all 7504
all 7505
spec 7283 272 7284
spec 7506 117 7507
spec 7464 5 7508
spec 7418 1 7509
mp 7292 7510 1934
mp 7387 7511 1934
mp 2983 7512 1934
mp 917 7376 7513
spec 443 17 1934
spec 7344 1 1934
mp 2983 7516 1934
mp 1370 7515 7517
intro 7518
mp 445 7514 7519
mp 7370 1934 7520
intro 7521
gen 7522
mp 7365 7366 7523
intro 7524
dne 7525
intro 7526
gen 7527
intro 7528
mp 1321 7363 7529
intro 7530
intro 7531
intro 7532
intro 7533
intro 7534
gen 7535
gen 7536
gen 7537
gen 7538
gen 7539
mp 1333 6992 7540
intro 7541
spec 333 1 1934
= 132 198
imp 7544 89
all 7545
spec 203 117 1934
mp 1377 7547 1934
= 153 17
* 153 198
= 7550 225
* 151 198
* 117 198
= 7552 7553
= 151 117
imp 7554 7555
* 1128 198
= 7557 226
= 1128 5
imp 7558 7559
all 7560
spec 234 153 1934
spec 7561 17 7562
spec 7556 1 7563
= 7054 331
* 151 272
= 7566 1
* 132 117
* 7568 5
* 272 132
* 7570 17
= 7571 1
* 1 272
= 1273 7573
spec 66 132 1934
spec 7574 17 7575
subst 7572 151 5227 7576 1934
* 5 2737
= 1 7571
* 2737 5
* 132 272
* 7581 17
= 7582 1
* 5 132
* 117 7584
* 17 272
* 132 7586
= 7587 1
* 2143 132
* 5227 1
* 17 1418
= 7590 7591
* 153 1
* 117 59
= 7593 7594
all 7595
spec 86 5 1934
spec 7596 117 7597
spec 7592 132 7598
* 153 132
= 7566 7573
refl 7600
law 7602
subst 7601 153 2143 2151 7603
= 1 7566
* 132 70
= 7054 7606
* 2310 1
* 272 59
= 7608 7609
all 7610
spec 86 117 1934
spec 7611 5 7612
spec 7607 132 7613
subst 7605 7600 7585 7614 7603
subst 7588 7600 7589 7604 7615
subst 7588 7589 7578 7599 7616
* 117 2307
* 132 2309
= 7619 1418
spec 7574 5 7575
refl 7618
law 7622
subst 7620 2307 7584 7621 7623
* 7581 1
* 132 1273
= 7625 7626
spec 7611 132 7612
spec 7627 5 7628
subst 7583 7618 7585 7624 7629
subst 7583 7585 7578 7617 7630
= 7571 1369
spec 7574 117 7575
refl 7569
law 7634
subst 7632 7568 2737 7633 7635
subst 7572 7580 7578 7631 7636
subst 7579 7569 7578 7637 7635
subst 7567 7589 7578 7599 7604
subst 7567 7578 7569 7638 7639
subst 7567 7569 5227 7577 7640
subst 7565 132 198 1934 7641
mp 7551 7564 7642
mp 7549 1934 7643
intro 7644
gen 7645
mp 7546 7548 7646
intro 7647
dne 7648
mp 914 7543 7649
intro 7650
mp 335 1934 7651
intro 7652
gen 7653
mp 1228 1934 7654
intro 7655
dne 7656
intro 7657
intro 7658
gen 7659
gen 7660
gen 7661
mp 1234 7542 7662
intro 7663
spec 7032 1 7033
= 2419 1288
imp 7666 89
all 7667
imp 7668 89
+ 1293 272
= 17 7670
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 7669 7675
imp 7676 89
imp 7677 89
imp 1520 7678
imp 7679 89
imp 7680 89
imp 252 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
s 4871
+ 7690 1
= 7691 1288
imp 7692 89
all 7693
imp 7694 89
+ 1293 4871
= 17 7696
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 7695 7701
imp 7702 89
imp 7703 89
imp 1520 7704
imp 7705 89
imp 7706 89
imp 252 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
s 4938
+ 7716 1
= 7717 3359
imp 7718 89
all 7719
imp 7720 89
+ 3364 4938
= 17 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7721 7727
imp 7728 89
imp 7729 89
imp 3356 7730
imp 7731 89
imp 7732 89
imp 252 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 3384 4580
imp 7741 7742
= 639 3455
imp 7744 89
all 7745
imp 7746 89
+ 3460 132
= 17 7748
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 7747 7753
imp 7754 89
imp 7755 89
imp 3452 7756
imp 7757 89
imp 7758 89
imp 252 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 3480 109
imp 7767 7768
all 7769
imp 3228 1072
imp 7771 89
imp 7772 89
imp 252 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 3239 109
imp 7781 7782
all 7783
all 7784
spec 1088 589 1934
spec 7785 132 7786
spec 7770 331 7787
spec 7743 17 7788
imp 588 2852
all 7790
all 7791
s 5188
= 7717 7793
imp 7794 89
all 7795
imp 7796 89
* 1 7793
+ 7798 4938
= 17 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 7797 7804
imp 7805 89
imp 7806 89
imp 7792 7807
imp 7808 89
imp 7809 89
imp 252 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
+ 1501 596
= 174 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 2852
all 7824
all 7825
s 5692
+ 7827 1
+ 800 272
s 7829
* 7830 5
s 7831
= 7828 7832
imp 7833 89
all 7834
imp 7835 89
* 1 7832
+ 7837 5692
= 17 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 7836 7843
imp 7844 89
imp 7845 89
imp 7826 7846
imp 7847 89
imp 7848 89
imp 252 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 2866 7857
+ 2836 589
= 174 7859
imp 7860 89
all 7861
imp 7862 89
imp 7863 3077
all 7864
all 7865
* 767 117
s 7867
+ 7868 1
+ 1239 132
s 7870
* 7871 5
s 7872
= 7869 7873
imp 7874 89
all 7875
imp 7876 89
* 1 7873
+ 7878 7867
= 17 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7877 7884
imp 7885 89
imp 7886 89
imp 7866 7887
imp 7888 89
imp 7889 89
imp 252 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 4827 7898
all 7899
= 2430 3359
imp 7901 89
all 7902
imp 7903 89
+ 3364 589
= 17 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 7904 7910
imp 7911 89
imp 7912 89
imp 3863 7913
imp 7914 89
imp 7915 89
imp 252 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 760 3181
all 7925
all 7926
imp 7927 854
imp 7928 89
imp 7929 89
imp 252 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
+ 3061 589
= 174 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 3181
all 7944
all 7945
+ 1501 132
s 7947
* 7948 5
s 7949
= 1130 7950
imp 7951 89
all 7952
imp 7953 89
* 1 7950
+ 7955 1128
= 17 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7954 7961
imp 7962 89
imp 7963 89
imp 7946 7964
imp 7965 89
imp 7966 89
imp 252 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7938 7975
all 7976
all 7977
imp 3905 7978
imp 760 3638
all 7980
all 7981
imp 7982 854
imp 7983 89
imp 7984 89
imp 252 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 1124 3638
all 7994
all 7995
imp 7996 1148
imp 7997 89
imp 7998 89
imp 252 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 7993 8007
all 8008
all 8009
imp 4827 8010
all 8011
spec 1165 589 1934
spec 8012 272 8013
spec 7979 117 8014
mp 7924 8015 1934
spec 7900 5 8016
spec 7858 1 8017
mp 7008 8018 1934
subst 7818 552 132 1934 8019
mp 7715 7789 8020
mp 7689 8021 1934
= 331 331
= 1418 2307
imp 8024 89
spec 8025 1 1934
mp 8023 8026 4567
intro 8027
subst 1277 331 17 8022 8028
mp 2234 1934 8029
intro 8030
gen 8031
mp 7010 7665 8032
intro 8033
dne 8034
mp 335 1934 8035
intro 8036
gen 8037
mp 136 1934 8038
intro 8039
dne 8040
intro 8041
intro 8042
intro 8043
gen 8044
gen 8045
gen 8046
gen 8047
gen 8048
mp 1222 7664 8049
intro 8050
imp 870 1105
all 8052
all 8053
imp 8054 986
imp 8055 89
imp 8056 89
imp 252 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
+ 767 866
= 174 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 1105
all 8071
all 8072
+ 589 638
s 8074
* 8075 5
s 8076
= 1130 8077
imp 8078 89
all 8079
imp 8080 89
* 1 8077
+ 8082 1128
= 17 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8081 8088
imp 8089 89
imp 8090 89
imp 8073 8091
imp 8092 89
imp 8093 89
imp 252 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8065 8102
all 8103
imp 1161 8104
all 8105
+ 596 0
= 174 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 1017
all 8112
all 8113
s 7568
+ 8115 1
+ 272 0
s 8117
* 8118 5
s 8119
= 8116 8120
imp 8121 89
all 8122
imp 8123 89
* 1 8120
+ 8125 7568
= 17 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8124 8131
imp 8132 89
imp 8133 89
imp 8114 8134
imp 8135 89
imp 8136 89
imp 252 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 4351 8145
all 8146
ind 1161
+ 767 0
= 174 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 1105
all 8154
all 8155
+ 589 0
s 8157
* 8158 5
s 8159
= 742 8160
imp 8161 89
all 8162
imp 8163 89
* 1 8160
+ 8165 117
= 17 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8164 8171
imp 8172 89
imp 8173 89
imp 8156 8174
imp 8175 89
imp 8176 89
imp 252 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
= 1 69
= 70 17
imp 4313 970
spec 972 117 1934
spec 8188 1 8189
mp 4351 8190 1934
subst 1868 1 51 8191 2067
spec 53 5 1934
subst 8187 51 1 8192 8193
refl 59
law 8195
subst 8186 59 5 8194 8196
imp 588 1105
all 8198
all 8199
= 2419 7793
imp 8201 89
all 8202
imp 8203 89
+ 7798 272
= 17 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8204 8210
imp 8211 89
imp 8212 89
imp 8200 8213
imp 8214 89
imp 8215 89
imp 252 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
+ 17 0
= 1 5411
add0 17
law 8227
refl 8225
law 8229
subst 8226 8225 17 8228 8230
subst 8224 17 8225 8231 1934
subst 8185 5 59 8197 8232
intro 8233
gen 8234
mp 8147 8148 8235
= 5 7573
imp 8237 89
imp 1269 8238
imp 8239 89
imp 8240 89
all 8241
imp 4744 1255
all 8243
all 8244
= 742 4753
imp 8246 89
all 8247
imp 8248 89
+ 4758 117
= 17 8250
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 8249 8255
imp 8256 89
imp 8257 89
imp 8245 8258
imp 8259 89
imp 8260 89
imp 252 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
= 5 4779
imp 8270 89
imp 2983 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8269 8276
imp 870 1517
all 8278
all 8279
imp 8280 986
imp 8281 89
imp 8282 89
imp 252 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
= 5 4883
imp 8292 89
imp 2866 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8291 8298
all 8299
spec 1058 132 1934
spec 8300 5 8301
spec 8277 1 8302
mp 8065 8303 1934
+ 800 1286
= 174 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 1255
all 8310
all 8311
+ 596 640
s 8313
* 8314 5
s 8315
= 5176 8316
imp 8317 89
all 8318
imp 8319 89
* 1 8316
+ 8321 1948
= 17 8322
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 8320 8327
imp 8328 89
imp 8329 89
imp 8312 8330
imp 8331 89
imp 8332 89
imp 252 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
+ 1239 3357
= 174 8342
imp 8343 89
all 8344
imp 8345 89
imp 8346 1517
all 8347
all 8348
s 8066
* 8350 5
s 8351
= 742 8352
imp 8353 89
all 8354
imp 8355 89
* 1 8352
+ 8357 117
= 17 8358
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
imp 8356 8363
imp 8364 89
imp 8365 89
imp 8349 8366
imp 8367 89
imp 8368 89
imp 252 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
* 331 272
* 2307 589
= 8379 1
* 117 7573
* 132 927
= 8382 1418
subst 1624 5 7573 1934 6475
refl 8381
law 8385
subst 8383 7573 5 8384 8386
* 1 874
= 1 8382
= 8382 1
* 1048 272
* 7584 1
* 5 1418
= 8392 8393
spec 85 117 4893
spec 8394 272 8395
= 8379 4779
spec 2149 1 2150
refl 8378
law 8399
subst 8397 331 1048 8398 8400
= 1 8379
* 2307 1
* 132 59
= 8403 8404
spec 7611 1 7612
spec 8405 272 8406
subst 8402 8378 8381 8407 8400
subst 8390 8378 8391 8401 8408
subst 8390 8391 8388 8396 8409
subst 8389 8381 8388 8410 8386
subst 8380 8391 8388 8396 8401
subst 8380 8388 8381 8411 8412
subst 8380 8381 153 8387 8413
imp 588 1517
all 8415
all 8416
* 4938 800
s 8418
+ 8419 1
= 8420 7793
imp 8421 89
all 8422
imp 8423 89
+ 7798 8418
= 17 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8424 8430
imp 8431 89
imp 8432 89
imp 8417 8433
imp 8434 89
imp 8435 89
imp 252 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
+ 132 173
= 2369 1
+ 17 132
+ 51 8447
+ 272 376
= 1 8449
= 8449 1
+ 51 17
+ 132 8452
+ 272 5368
= 8454 1
+ 51 138
+ 51 2368
= 8457 309
+ 1 272
= 1334 8459
spec 15 132 1934
spec 8460 17 8461
refl 8456
law 8463
subst 8458 138 8447 8462 8464
+ 272 309
+ 51 1334
= 8466 8467
+ 589 8
+ 5 1493
= 8469 8470
all 8471
spec 34 132 1934
spec 8472 51 8473
spec 8468 17 8474
subst 8455 8456 8448 8465 8475
= 8449 1334
= 376 1
+ 17 51
spec 2157 51 2158
= 1 5403
= 5403 1
s 8225
= 5412 198
refl 8483
law 8485
subst 8484 8225 17 8228 8486
addS 17 0
law 8488
subst 8482 8483 173 8487 8489
refl 8479
law 8491
subst 8481 8479 173 8490 8492
subst 8478 8479 8452 8480 8493
refl 8445
law 8495
subst 8477 173 8452 8494 8496
subst 8451 8453 8448 8476 8497
subst 8450 8445 8448 8498 8496
+ 8447 51
+ 117 272
+ 8501 51
= 8502 1
+ 17 5370
+ 117 309
+ 51 118
= 8505 8506
+ 132 8
+ 5 133
= 8508 8509
all 8510
spec 34 17 1934
spec 8511 51 8512
spec 8507 132 8513
+ 17 5408
+ 272 51
+ 117 8516
= 8517 118
spec 8460 51 8461
refl 8515
law 8520
subst 8518 5408 5370 8519 8521
+ 8501 1
+ 117 1334
= 8523 8524
= 5514 8508
all 8526
spec 23 17 1934
spec 8527 132 8528
spec 8525 51 8529
subst 8503 8515 8504 8522 8530
subst 8503 8504 8448 8514 8531
s 8447
= 1 8502
+ 8447 0
s 8535
+ 8501 0
s 8537
= 8538 198
add0 8447
law 8540
refl 8536
law 8542
subst 8539 8535 8447 8541 8543
addS 8447 0
law 8545
subst 8503 8536 8533 8544 8546
refl 8500
law 8548
subst 8534 8500 8533 8547 8549
= 2369 198
refl 1883
law 8552
subst 8551 138 8447 8462 8553
subst 8446 8533 8500 8550 8554
subst 8446 8500 8448 8532 8555
subst 8446 8448 8445 8499 8556
+ 800 596
= 174 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 1255
all 8563
all 8564
+ 596 272
s 8566
* 8567 5
s 8568
= 7691 8569
imp 8570 89
all 8571
imp 8572 89
* 1 8569
+ 8574 4871
= 17 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8573 8580
imp 8581 89
imp 8582 89
imp 8565 8583
imp 8584 89
imp 8585 89
imp 252 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
+ 1239 767
= 174 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 1517
all 8600
all 8601
s 1120
* 8603 5
s 8604
= 742 8605
imp 8606 89
all 8607
imp 8608 89
* 1 8605
+ 8610 117
= 17 8611
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 8609 8616
imp 8617 89
imp 8618 89
imp 8602 8619
imp 8620 89
imp 8621 89
imp 252 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
s 8595
= 174 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 1517
all 8636
all 8637
s 8603
* 8639 5
s 8640
= 4750 8641
imp 8642 89
all 8643
imp 8644 89
* 1 8641
+ 8646 4748
= 17 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8645 8652
imp 8653 89
imp 8654 89
imp 8638 8655
imp 8656 89
imp 8657 89
imp 252 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8630 8666
imp 870 2852
all 8668
all 8669
= 4788 879
imp 8671 89
all 8672
imp 8673 89
+ 884 4786
= 17 8675
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 8674 8680
imp 8681 89
imp 8682 89
imp 8670 8683
imp 8684 89
imp 8685 89
imp 252 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 7029 8694
all 8695
spec 907 272 1934
spec 8696 138 8697
spec 8667 331 8698
= 7828 8605
imp 8700 89
all 8701
imp 8702 89
+ 8610 5692
= 17 8704
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
imp 8703 8709
imp 8710 89
imp 8711 89
imp 8602 8712
imp 8713 89
imp 8714 89
imp 252 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 2983 8723
spec 8724 1 1934
mp 1269 8725 1934
mp 8594 8699 8726
subst 8444 1883 8445 8557 8727
subst 8377 8378 153 8414 8728
intro 8729
mp 8237 1934 1934
intro 8731
intro 8732
mp 8239 1934 8733
intro 8734
dne 8735
mp 8237 8730 8736
intro 8737
mp 1269 1934 1934
intro 8739
intro 8740
mp 8239 1934 8741
intro 8742
dne 8743
mp 1269 8738 8744
intro 8745
mp 8240 8746 1934
mp 8341 1934 8747
intro 8748
gen 8749
mp 8242 8304 8750
intro 8751
dne 8752
intro 8753
gen 8754
intro 8755
gen 8756
mp 8106 8236 8757
intro 8758
gen 8759
gen 8760
gen 8761
mp 1166 8051 8762
intro 8763
imp 4744 1017
all 8765
all 8766
= 639 4753
imp 8768 89
all 8769
imp 8770 89
+ 4758 132
= 17 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8771 8777
imp 8778 89
imp 8779 89
imp 8767 8780
imp 8781 89
imp 8782 89
imp 252 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8767 8258
imp 8792 89
imp 8793 89
imp 252 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 109
imp 8791 8803
all 8804
all 8805
imp 1087 8806
all 8807
= 639 239
imp 8809 89
all 8810
imp 8811 89
+ 244 132
= 17 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 8812 8818
imp 8819 89
imp 8820 89
imp 4104 8821
imp 8822 89
imp 8823 89
imp 252 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 4115 109
imp 8832 8833
all 8834
all 8835
ind 1087
imp 4351 970
spec 972 17 1934
spec 8838 1 8839
mp 4115 8840 1934
subst 1868 1 51 8841 2067
spec 8838 5 8839
mp 8832 8843 1934
subst 4559 51 1 8842 8844
intro 8845
intro 8846
gen 8847
gen 8848
mp 8836 8837 8849
= 17 2148
imp 8851 89
imp 2816 8852
imp 8853 89
imp 8854 89
all 8855
imp 4677 1105
all 8857
all 8858
imp 8859 4697
imp 8860 89
imp 8861 89
imp 252 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 1313 8238
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8870 8875
imp 870 1255
all 8877
all 8878
imp 8879 986
imp 8880 89
imp 8881 89
imp 252 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 1576 8271
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8890 8895
all 8896
spec 1058 117 1934
spec 8897 17 8898
spec 8876 5 8899
mp 8791 8900 1934
= 17 7573
imp 8902 89
imp 1313 8903
imp 8904 89
imp 8905 89
all 8906
= 639 4683
imp 8908 89
all 8909
imp 8910 89
+ 4688 132
= 17 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8911 8917
imp 8918 89
imp 8919 89
imp 8859 8920
imp 8921 89
imp 8922 89
imp 252 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 4622 1255
all 8932
all 8933
imp 8934 4642
imp 8935 89
imp 8936 89
imp 252 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 3874 8271
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8945 8950
spec 8300 117 8301
spec 8951 5 8952
mp 8931 8953 1934
* 17 589
= 8955 1
mp 8902 1934 1934
intro 8957
intro 8958
mp 8904 1934 8959
intro 8960
dne 8961
subst 1780 17 7573 8962 5497
= 8955 4779
imp 1285 6847
imp 8965 89
imp 8966 89
imp 252 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
= 2419 3359
imp 8976 89
all 8977
imp 8978 89
+ 3364 272
= 17 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8979 8985
imp 8986 89
imp 8987 89
imp 3863 8988
imp 8989 89
imp 8990 89
imp 252 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 3874 4559
imp 8999 9000
imp 3894 7756
imp 9002 89
imp 9003 89
imp 252 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 3905 109
imp 9012 9013
all 9014
spec 9015 5 1934
spec 9001 1 9016
= 117 273
imp 9018 89
imp 8975 9019
mp 8975 1934 1934
intro 9021
intro 9022
mp 9020 1934 9023
intro 9024
dne 9025
mp 8975 9017 9026
mp 1313 1934 1934
intro 9028
intro 9029
mp 8904 1934 9030
intro 9031
dne 9032
mp 1313 9027 9033
refl 273
law 9035
subst 8964 5 1 9034 9036
subst 8956 7573 17 8963 9037
mp 9018 1934 1934
intro 9039
intro 9040
mp 9020 1934 9041
intro 9042
dne 9043
subst 5623 273 17 9038 9044
mp 3328 1934 9045
intro 9046
gen 9047
mp 8907 8954 9048
intro 9049
dne 9050
mp 37 1934 9051
intro 9052
gen 9053
mp 8856 8901 9054
intro 9055
dne 9056
intro 9057
intro 9058
gen 9059
gen 9060
intro 9061
gen 9062
mp 8808 8850 9063
gen 9064
mp 1089 8764 9065
intro 9066
imp 8856 89
= 117 7573
imp 9069 89
imp 1313 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
* 640 17
s 9076
= 7 9077
imp 9078 89
all 9079
imp 9080 89
* 1 9077
+ 9082 5
= 117 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 9081 9088
imp 9089 89
imp 9090 89
all 9091
= 272 264
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 262 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
all 9102
spec 413 5 1934
spec 9103 1 9104
spec 411 117 9105
= 132 4779
imp 9107 89
imp 3874 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
spec 9111 1 1934
= 132 245
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 243 9119
imp 9120 89
= 589 264
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 262 9126
imp 9127 89
= 589 1097
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 1096 9133
imp 9134 89
imp 9128 9135
imp 1170 9136
all 9137
all 9138
= 174 1175
imp 9140 89
all 9141
imp 9142 89
+ 1180 17
= 132 9144
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 9143 9149
imp 9150 89
imp 9151 89
imp 9139 9152
imp 9153 89
imp 9154 89
imp 9121 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
spec 1311 17 1934
= 237 4426
imp 9162 89
all 9163
imp 9164 89
* 1 4426
+ 9166 51
= 117 9167
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 9165 9172
imp 9173 89
* 276 132
s 9175
= 1004 9176
imp 9177 89
all 9178
imp 9179 89
* 1 9176
+ 9181 1002
= 272 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9180 9187
imp 9188 89
imp 824 9189
imp 1001 9190
all 9191
all 9192
imp 9193 9091
imp 9194 89
imp 9195 89
imp 9174 9196
imp 9197 89
spec 9158 5 1934
mp 9174 1934 1934
= 742 3357
imp 9201 89
all 9202
imp 9203 89
= 7 461
imp 9205 89
all 9206
imp 9207 89
* 1 461
+ 9209 5
= 589 9210
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 9208 9215
imp 9216 89
s 376
* 9218 272
s 9219
= 1092 9220
imp 9221 89
all 9222
imp 9223 89
* 1 9220
+ 9225 1090
= 589 9226
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 9224 9231
imp 9232 89
imp 9217 9233
imp 9204 9234
* 276 589
s 9236
= 1242 9237
imp 9238 89
all 9239
imp 9240 89
* 1 9237
+ 9242 1240
= 596 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9241 9248
imp 9249 89
imp 605 9250
imp 4622 9251
all 9252
spec 9253 5 1934
spec 9235 1 9254
= 2830 1286
imp 9256 89
all 9257
imp 9258 89
= 742 767
imp 9260 89
all 9261
imp 9262 89
= 3053 5
imp 9264 89
all 9265
imp 9266 89
imp 9267 4281
imp 9263 9268
= 639 17
imp 9270 89
all 9271
imp 9272 89
= 639 5
imp 9274 89
all 9275
imp 9276 89
imp 113 9277
imp 9273 9278
all 9279
spec 130 6 1934
spec 9280 589 9281
spec 9269 866 9282
mp 1001 9283 1934
spec 107 589 1934
mp 9259 9284 9285
mp 4744 9255 9286
mp 824 9287 1934
intro 9288
intro 9289
gen 9290
gen 9291
mp 9193 1934 9292
mp 9090 9293 1934
intro 9294
mp 9195 9200 9295
intro 9296
mp 9198 9199 9297
intro 9298
mp 9160 9161 9299
intro 9300
mp 1313 1934 9301
* 4751 17
s 9303
= 929 9304
imp 9305 89
all 9306
imp 9307 89
* 1 9304
+ 9309 927
= 117 9310
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 9308 9315
imp 9316 89
= 639 9304
imp 9318 89
all 9319
imp 9320 89
+ 9309 132
= 117 9322
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 9321 9327
imp 9328 89
* 4681 117
s 9330
= 2419 9331
imp 9332 89
all 9333
imp 9334 89
* 1 9331
+ 9336 272
= 132 9337
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 9335 9342
imp 9343 89
= 7 9331
imp 9345 89
all 9346
imp 9347 89
+ 9336 5
= 132 9349
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
imp 9348 9354
imp 9355 89
imp 9356 5623
imp 9344 9357
* 4626 132
s 9359
= 174 9360
imp 9361 89
all 9362
imp 9363 89
* 1 9360
+ 9365 17
= 272 9366
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
imp 9364 9371
imp 9372 89
= 7 9360
imp 9374 89
all 9375
imp 9376 89
+ 9365 5
= 272 9378
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
imp 9377 9383
imp 9384 89
imp 9385 109
imp 9373 9386
all 9387
= 174 461
imp 9389 89
all 9390
imp 9391 89
+ 9209 17
= 589 9393
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 9392 9398
imp 9399 89
imp 9217 109
imp 9400 9401
all 9402
all 9403
= 596 539
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 537 9409
imp 9410 89
= 596 694
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 693 9416
imp 9417 89
imp 9418 109
imp 9411 9419
all 9420
all 9421
all 9422
spec 707 17 1934
spec 9423 5 9424
spec 9404 638 9425
spec 9388 117 9426
spec 9358 7573 9427
mp 9329 9428 1934
= 2419 640
imp 9430 89
all 9431
imp 9432 89
= 2430 866
imp 9434 89
all 9435
imp 9436 89
* 866 117
s 9438
= 7 9439
imp 9440 89
all 9441
imp 9442 89
* 1 9439
+ 9444 5
= 132 9445
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 9443 9450
imp 9451 89
= 837 9331
imp 9453 89
all 9454
imp 9455 89
+ 9336 835
= 132 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 9456 9462
imp 9463 89
imp 9452 9464
imp 9437 9465
imp 4744 9190
all 9467
spec 9468 132 1934
spec 9466 1 9469
spec 97 638 1934
mp 9433 9470 9471
mp 9090 9472 1934
mp 9317 9429 9473
mp 9069 9302 9474
intro 9475
mp 9072 9114 9476
intro 9477
mp 9113 1934 9478
intro 9479
gen 9480
mp 9092 9106 9481
intro 9482
dne 9483
intro 9484
mp 985 1934 1934
intro 9486
intro 9487
mp 987 1934 9488
intro 9489
dne 9490
mp 985 9485 9491
intro 9492
mp 873 1934 1934
intro 9494
intro 9495
mp 987 1934 9496
intro 9497
dne 9498
mp 873 9493 9499
intro 9500
mp 988 1934 1934
intro 9502
intro 9503
mp 990 1934 9504
intro 9505
dne 9506
mp 988 9501 9507
intro 9508
mp 252 1934 1934
intro 9510
intro 9511
mp 990 1934 9512
intro 9513
dne 9514
mp 252 9509 9515
intro 9516
mp 991 9517 1934
mp 9075 1934 9518
intro 9519
gen 9520
mp 993 1934 9521
intro 9522
dne 9523
mp 9068 1934 9524
intro 9525
gen 9526
mp 996 1934 9527
intro 9528
dne 9529
intro 9530
gen 9531
gen 9532
gen 9533
mp 1059 9067 9534
intro 9535
= 5 51
= 17 51
= 639 4426
imp 9539 89
all 9540
imp 9541 89
+ 9166 132
= 117 9543
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 9542 9548
imp 9549 89
= 7 4426
imp 9551 89
all 9552
imp 9553 89
+ 9166 5
= 117 9555
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 9554 9560
imp 9561 89
= 117 1
imp 9562 9563
imp 9550 9564
= 174 4502
imp 9566 89
all 9567
imp 9568 89
* 1 4502
+ 9570 17
= 132 9571
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 9569 9576
imp 9577 89
= 7 4502
imp 9579 89
all 9580
imp 9581 89
+ 9570 5
= 132 9583
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
imp 9582 9588
imp 9589 89
imp 9590 109
imp 9578 9591
all 9592
= 589 539
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 537 9598
imp 9599 89
= 589 694
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 693 9605
imp 9606 89
imp 9607 109
imp 9600 9608
all 9609
all 9610
all 9611
spec 707 5 1934
spec 9612 1 9613
spec 705 0 9614
spec 9593 17 9615
spec 9565 51 9616
mp 957 9617 1934
mp 252 9618 1934
intro 9619
mp 957 1934 1934
intro 9621
intro 9622
mp 959 1934 9623
intro 9624
dne 9625
mp 957 9620 9626
intro 9627
mp 945 1934 1934
intro 9629
intro 9630
mp 959 1934 9631
intro 9632
dne 9633
mp 945 9628 9634
intro 9635
mp 960 1934 1934
intro 9637
intro 9638
mp 962 1934 9639
intro 9640
dne 9641
mp 960 9636 9642
intro 9643
mp 962 1934 9512
intro 9645
dne 9646
mp 252 9644 9647
intro 9648
mp 963 9649 1934
mp 9538 1934 9650
intro 9651
gen 9652
mp 965 1934 9653
intro 9654
dne 9655
mp 9537 1934 9656
intro 9657
gen 9658
mp 968 1934 9659
intro 9660
dne 9661
intro 9662
gen 9663
gen 9664
mp 973 9536 9665
intro 9666
= 8404 17
spec 5488 59 1934
* 272 69
= 9670 1
* 2309 5
= 9672 1
= 9672 64
refl 8403
law 9675
subst 9674 2307 117 1934 9676
subst 9673 331 17 1934 9677
= 1 9672
* 2309 1
* 272 70
= 9680 9681
* 2329 1
* 589 59
= 9683 9684
all 9685
spec 86 132 1934
spec 9686 5 9687
spec 9682 1 9688
subst 9679 8403 8404 9689 9676
subst 9671 8403 17 9678 9690
mp 9668 9669 9691
intro 9692
mp 5490 1934 9693
intro 9694
gen 9695
mp 334 1934 9696
intro 9697
dne 9698
mp 5486 1934 9699
intro 9700
gen 9701
mp 334 1934 9702
intro 9703
dne 9704
intro 9705
intro 9706
gen 9707
gen 9708
gen 9709
mp 926 9667 9710
intro 9711
imp 997 89
all 9713
imp 9714 89
imp 911 9715
all 9716
imp 969 89
all 9718
imp 9719 89
ind 911
spec 9718 51 1934
mp 307 9722 2768
intro 9723
mp 9720 9721 9724
imp 8802 89
all 9726
imp 9727 89
spec 9726 1369 1934
* 117 589
s 9730
+ 9731 1
= 9732 4753
imp 9733 89
all 9734
imp 9735 89
+ 4758 9730
= 17 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 9736 9742
imp 9743 89
imp 9744 89
imp 8767 9745
imp 9746 89
imp 9747 89
imp 252 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 1047 9756
* 117 596
s 9758
+ 9759 1
= 9760 879
imp 9761 89
all 9762
imp 9763 89
+ 884 9758
= 17 9765
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9764 9770
imp 9771 89
imp 9772 89
imp 8054 9773
imp 9774 89
imp 9775 89
imp 252 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 1119 9784
all 9785
spec 907 17 1934
spec 9786 5 9787
spec 9757 1 9788
mp 865 9789 1934
mp 904 9729 9790
intro 9791
mp 9728 1934 9792
intro 9793
gen 9794
mp 910 1934 9795
intro 9796
dne 9797
intro 9798
gen 9799
mp 9717 9725 9800
gen 9801
mp 913 9712 9802
intro 9803
* 132 589
s 9805
+ 9806 1
= 9807 4753
imp 9808 89
all 9809
imp 9810 89
+ 4758 9805
= 17 9812
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 9811 9817
imp 9818 89
imp 9819 89
imp 8767 9820
imp 9821 89
imp 9822 89
imp 252 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
* 272 596
s 9832
+ 9833 1
= 9834 4683
imp 9835 89
all 9836
imp 9837 89
+ 4688 9832
= 17 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9838 9844
imp 9845 89
imp 9846 89
imp 8859 9847
imp 9848 89
imp 9849 89
imp 252 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
= 7 458
imp 9859 89
all 9860
imp 9861 89
* 1 458
+ 9863 5
= 589 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 9862 9869
imp 9870 89
imp 9871 271
imp 4677 9872
all 9873
all 9874
imp 9875 89
imp 9846 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 605 271
imp 4622 9884
all 9885
all 9886
imp 9887 89
imp 4641 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
= 800 769
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 766 9901
imp 9902 89
imp 9903 271
imp 760 9904
all 9905
all 9906
imp 9907 89
imp 756 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
all 9916
all 9917
spec 792 5 1934
spec 9918 1 9919
spec 790 376 9920
spec 9896 5227 9921
* 589 767
s 9923
+ 9924 1
= 9925 4628
imp 9926 89
all 9927
imp 9928 89
+ 4633 9923
= 17 9930
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
imp 9929 9935
imp 9936 89
imp 9937 89
imp 8934 9938
imp 9939 89
imp 9940 89
imp 252 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 7187 1517
all 9950
all 9951
* 596 800
s 9953
+ 9954 1
= 9955 7193
imp 9956 89
all 9957
imp 9958 89
+ 7198 9953
= 17 9960
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
imp 9959 9965
imp 9966 89
imp 9967 89
imp 9952 9968
imp 9969 89
imp 9970 89
imp 252 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
= 117 245
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 243 9984
imp 9985 89
= 272 1247
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 1246 9991
imp 9992 89
imp 9099 9993
imp 4622 9994
all 9995
all 9996
= 117 9930
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
imp 9929 10002
imp 10003 89
imp 10004 89
imp 9997 10005
imp 10006 89
imp 10007 89
imp 9986 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
spec 9977 5 1934
spec 10011 1 1934
= 237 4502
imp 10016 89
all 10017
imp 10018 89
+ 9570 51
= 132 10020
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 10019 10025
imp 10026 89
= 309 866
imp 10028 89
all 10029
imp 10030 89
= 309 1286
imp 10032 89
all 10033
imp 10034 89
* 51 132
s 10036
= 7 10037
imp 10038 89
all 10039
imp 10040 89
* 1 10037
+ 10042 5
= 272 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10041 10048
imp 10049 89
imp 10050 9562
imp 10035 10051
spec 9874 0 1934
spec 10052 51 10053
spec 313 272 1934
mp 10031 10054 10055
mp 10027 10056 1934
mp 252 1934 10057
= 5 596
imp 10059 89
* 276 272
s 10061
= 1092 10062
imp 10063 89
all 10064
imp 10065 89
* 1 10062
+ 10067 1090
= 589 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10066 10073
imp 10074 89
+ 276 1
= 10076 3357
imp 10077 89
all 10078
imp 10079 89
+ 9218 1
= 10081 3453
imp 10082 89
all 10083
imp 10084 89
* 9218 589
s 10086
= 7 10087
imp 10088 89
all 10089
imp 10090 89
* 1 10087
+ 10092 5
= 596 10093
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
imp 10091 10098
imp 10099 89
* 9218 132
s 10101
= 7 10102
imp 10103 89
all 10104
imp 10105 89
* 1 10102
+ 10107 5
= 272 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
imp 10106 10113
imp 10114 89
imp 10100 10115
imp 10085 10116
* 1 767
imp 776 9871
imp 7187 10119
all 10120
spec 10121 6 1934
spec 10117 10118 10122
= 10081 6
imp 10124 89
all 10125
imp 10126 89
imp 4281 10127
spec 180 6 1934
spec 10128 596 10129
mp 1170 10130 1934
mp 10080 10123 10131
= 742 800
imp 10133 89
all 10134
imp 10135 89
* 376 589
s 10137
= 7 10138
imp 10139 89
all 10140
imp 10141 89
* 1 10138
+ 10143 5
= 596 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 10142 10149
imp 10150 89
= 1242 10087
imp 10152 89
all 10153
imp 10154 89
+ 10092 1240
= 596 10156
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 10155 10161
imp 10162 89
imp 10151 10163
imp 10136 10164
* 276 596
s 10166
= 1504 10167
imp 10168 89
all 10169
imp 10170 89
* 1 10167
+ 10172 1502
= 767 10173
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 10171 10178
imp 10179 89
imp 776 10180
imp 3353 10181
all 10182
spec 10183 5 1934
spec 10165 1 10184
mp 1170 10185 1934
all 10121
imp 7227 810
all 10188
all 10189
= 742 3453
imp 10191 89
all 10192
imp 10193 89
imp 701 10151
imp 10194 10195
imp 10190 10196
s 2836
= 174 10198
imp 10199 89
all 10200
imp 10201 89
* 173 800
s 10203
= 7 10204
imp 10205 89
all 10206
imp 10207 89
* 1 10204
+ 10209 5
= 1239 10210
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
imp 10208 10215
imp 10216 89
imp 10217 776
imp 10202 10218
all 10219
all 10220
imp 9871 776
imp 7187 10222
imp 10221 10223
all 10224
* 173 1239
s 10226
= 7 10227
imp 10228 89
all 10229
imp 10230 89
* 1 10227
+ 10232 5
= 1501 10233
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 10231 10238
imp 10239 89
imp 10240 809
imp 588 10241
all 10242
all 10243
imp 605 809
imp 817 10245
imp 10244 10246
all 10247
all 10248
* 173 1501
s 10250
= 7 10251
imp 10252 89
all 10253
imp 10254 89
* 1 10251
+ 10256 5
= 2836 10257
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 10255 10262
imp 10263 89
= 1239 598
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 595 10269
imp 10270 89
imp 10264 10271
imp 588 10272
all 10273
all 10274
= 767 720
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 718 10280
imp 10281 89
imp 10282 10217
imp 817 10283
imp 10275 10284
all 10285
all 10286
all 10287
* 173 2836
s 10289
= 7 10290
imp 10291 89
all 10292
imp 10293 89
* 1 10290
+ 10295 5
= 3061 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 10294 10301
imp 10302 89
imp 10303 605
imp 588 10304
all 10305
all 10306
imp 824 10240
imp 817 10308
imp 10307 10309
all 10310
all 10311
all 10312
all 10313
= 3165 802
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
imp 799 10319
imp 10320 89
imp 10321 605
imp 588 10322
all 10323
all 10324
= 2836 598
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
imp 595 10330
imp 10331 89
imp 824 10332
imp 817 10333
imp 10325 10334
all 10335
all 10336
all 10337
all 10338
all 10339
spec 833 272 1934
spec 10340 132 10341
spec 10314 117 10342
spec 10288 17 10343
spec 10249 1286 10344
spec 10225 5 10345
spec 10197 1 10346
mp 10187 10347 1934
mp 4677 10348 1934
mp 271 10349 1934
mp 9871 10186 10350
mp 10075 10132 10351
intro 10352
= 25 767
imp 10354 89
all 10355
imp 10356 89
imp 4559 89
imp 10358 4281
imp 126 10359
spec 215 5 1934
spec 10360 596 10361
spec 5131 596 5132
mp 4677 10363 1934
mp 10357 10362 10364
mp 10060 10365 1934
mp 1170 10353 10366
mp 1104 1934 10367
intro 10368
* 17 1239
s 10370
+ 10371 1
s 6
* 10373 132
s 10374
= 10372 10375
imp 10376 89
all 10377
imp 10378 89
* 1 10375
+ 10380 10370
= 272 10381
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 10379 10386
imp 10387 89
subst 1624 5 596 1934 6475
* 7231 132
s 10390
= 1242 10391
imp 10392 89
all 10393
imp 10394 89
* 1 10391
+ 10396 1240
= 272 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 10395 10402
imp 10403 89
* 3357 117
s 10405
= 7 10406
imp 10407 89
all 10408
imp 10409 89
* 1 10406
+ 10411 5
= 132 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10410 10417
imp 10418 89
= 2444 10406
imp 10420 89
all 10421
imp 10422 89
+ 10411 596
= 132 10424
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 10423 10429
imp 10430 89
+ 3357 1
* 3453 132
s 10433
= 10432 10434
imp 10435 89
all 10436
imp 10437 89
* 1 10434
+ 10439 767
= 272 10440
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 10438 10445
imp 10446 89
= 7 10434
imp 10448 89
all 10449
imp 10450 89
+ 10439 5
= 272 10452
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 10451 10457
imp 10458 89
= 596 1
imp 10459 10460
imp 10447 10461
* 3538 272
s 10463
= 174 10464
imp 10465 89
all 10466
imp 10467 89
* 1 10464
+ 10469 17
= 589 10470
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
imp 10468 10475
imp 10476 89
= 7 10464
imp 10478 89
all 10479
imp 10480 89
+ 10469 5
= 589 10482
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 10481 10487
imp 10488 89
imp 10489 109
imp 10477 10490
all 10491
= 174 10138
imp 10493 89
all 10494
imp 10495 89
+ 10143 17
= 596 10497
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 10496 10502
imp 10503 89
imp 10151 109
imp 10504 10505
all 10506
all 10507
= 767 539
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
imp 537 10513
imp 10514 89
= 767 694
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
imp 693 10520
imp 10521 89
imp 10522 109
imp 10515 10523
all 10524
all 10525
all 10526
spec 707 117 1934
spec 10527 17 10528
spec 10508 596 10529
spec 10492 589 10530
spec 10462 1 10531
* 3357 272
s 10533
= 2444 10534
imp 10535 89
all 10536
imp 10537 89
* 1 10534
+ 10539 596
= 589 10540
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
imp 10538 10545
imp 10546 89
= 10432 3357
imp 10548 89
all 10549
imp 10550 89
+ 3453 1
= 10552 3453
imp 10553 89
all 10554
imp 10555 89
* 3453 589
s 10557
= 7 10558
imp 10559 89
all 10560
imp 10561 89
* 1 10558
+ 10563 5
= 596 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 10562 10569
imp 10570 89
imp 10571 10459
imp 10556 10572
spec 10121 596 1934
spec 10573 589 10574
spec 97 1286 1934
mp 10551 10575 10576
mp 10547 10577 1934
mp 10431 10532 10578
= 174 502
imp 10580 89
all 10581
imp 10582 89
* 1 502
+ 10584 17
= 272 10585
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
imp 10583 10590
imp 10591 89
subst 10592 5 596 1934 1934
mp 10419 10579 10593
subst 10404 589 1 10594 1934
subst 10388 596 5 10389 10595
mp 1104 1934 10596
intro 10597
mp 10060 10369 10598
intro 10599
dne 10600
intro 10601
intro 10602
gen 10603
gen 10604
mp 8859 1934 10605
mp 9846 10606 1934
intro 10607
mp 9849 10058 10608
intro 10609
mp 9852 10015 10610
intro 10611
mp 10013 10014 10612
intro 10613
intro 10614
mp 9875 1934 1934
intro 10616
intro 10617
mp 9877 1934 10618
intro 10619
dne 10620
mp 9875 10615 10621
intro 10622
mp 9846 1934 1934
intro 10624
intro 10625
mp 9877 1934 10626
intro 10627
dne 10628
mp 9846 10623 10629
intro 10630
mp 9878 10631 1934
mp 9979 1934 10632
intro 10633
gen 10634
mp 9880 1934 10635
intro 10636
dne 10637
mp 9949 1934 10638
intro 10639
gen 10640
mp 9883 9922 10641
intro 10642
dne 10643
intro 10644
mp 756 1934 1934
intro 10646
intro 10647
mp 855 1934 10648
intro 10649
dne 10650
mp 756 10645 10651
intro 10652
mp 853 1934 1934
intro 10654
intro 10655
mp 855 1934 10656
intro 10657
dne 10658
mp 853 10653 10659
intro 10660
mp 856 1934 1934
intro 10662
intro 10663
mp 858 1934 10664
intro 10665
dne 10666
mp 856 10661 10667
intro 10668
mp 858 1934 9512
intro 10670
dne 10671
mp 252 10669 10672
intro 10673
mp 859 10674 1934
mp 9858 1934 10675
intro 10676
gen 10677
mp 861 1934 10678
intro 10679
dne 10680
mp 9831 1934 10681
intro 10682
gen 10683
mp 864 1934 10684
intro 10685
dne 10686
intro 10687
gen 10688
gen 10689
gen 10690
mp 908 9804 10691
intro 10692
* 376 596
s 10694
= 7 10695
imp 10696 89
all 10697
imp 10698 89
* 1 10695
+ 10700 5
= 767 10701
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
imp 10699 10706
imp 10707 89
imp 10708 89
all 10709
imp 809 89
all 10711
imp 10712 89
= 1239 264
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
imp 262 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
all 10723
spec 413 589 1934
spec 10724 272 10725
spec 10713 5 10726
= 174 10695
imp 10728 89
all 10729
imp 10730 89
+ 10700 17
= 767 10732
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 10731 10737
imp 10738 89
* 638 767
s 10740
= 7 10741
imp 10742 89
all 10743
imp 10744 89
* 1 10741
+ 10746 5
= 800 10747
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
imp 10745 10752
imp 10753 89
* 638 589
s 10755
= 174 10756
imp 10757 89
all 10758
imp 10759 89
* 1 10756
+ 10761 17
= 596 10762
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 10760 10767
imp 10768 89
= 7 10756
imp 10770 89
all 10771
imp 10772 89
+ 10761 5
= 596 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 10773 10779
imp 10780 89
imp 10781 109
imp 10769 10782
* 640 596
s 10784
= 174 10785
imp 10786 89
all 10787
imp 10788 89
* 1 10785
+ 10790 17
= 767 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10789 10796
imp 10797 89
= 7 10785
imp 10799 89
all 10800
imp 10801 89
+ 10790 5
= 767 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
imp 10802 10808
imp 10809 89
imp 10810 109
imp 10798 10811
all 10812
* 376 767
s 10814
= 174 10815
imp 10816 89
all 10817
imp 10818 89
* 1 10815
+ 10820 17
= 800 10821
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
imp 10819 10826
imp 10827 89
= 7 10815
imp 10829 89
all 10830
imp 10831 89
+ 10820 5
= 800 10833
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 10832 10838
imp 10839 89
imp 10840 109
imp 10828 10841
all 10842
all 10843
= 1239 539
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
imp 537 10849
imp 10850 89
= 1239 694
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 693 10856
imp 10857 89
imp 10858 109
imp 10851 10859
all 10860
all 10861
all 10862
spec 707 272 1934
spec 10863 132 10864
spec 10844 17 10865
spec 10813 1 10866
spec 10783 5 10867
= 742 132
imp 10869 89
all 10870
imp 10871 89
= 639 272
imp 10873 89
all 10874
imp 10875 89
imp 10754 10781
imp 10876 10877
imp 760 10218
all 10879
spec 10880 17 1934
spec 10878 1 10881
mp 10872 10882 1934
mp 10708 10883 1934
mp 9217 10868 10884
mp 9400 10885 1934
subst 10754 1 5 10886 1934
mp 10739 1934 10887
intro 10888
gen 10889
mp 10710 10727 10890
intro 10891
dne 10892
intro 10893
intro 10894
intro 10895
gen 10896
gen 10897
gen 10898
gen 10899
gen 10900
gen 10901
gen 10902
mp 834 10693 10903
intro 10904
imp 441 361
imp 322 10906
all 10907
+ 272 17
+ 10909 1
= 10910 5
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
imp 10908 10915
imp 10916 89
imp 10917 89
imp 322 10918
imp 10919 89
imp 10920 89
all 10921
+ 589 117
+ 10923 1
= 10924 5
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 364 10929
imp 10930 89
imp 10931 89
imp 322 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
spec 374 118 1934
spec 10937 5 10938
imp 809 271
imp 1001 10940
all 10941
all 10942
imp 10943 89
imp 1071 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 776 727
imp 760 10953
all 10954
all 10955
imp 10956 89
all 10957
imp 6118 361
imp 322 10959
all 10960
= 1493 5
imp 10962 89
all 10963
imp 10964 89
imp 809 727
imp 1001 10966
all 10967
all 10968
imp 10969 89
all 10970
imp 10971 89
imp 10965 10972
imp 10961 10973
imp 322 10974
imp 10217 727
imp 588 10976
all 10977
all 10978
imp 10979 89
all 10980
imp 10981 89
imp 6199 10982
imp 364 10983
imp 322 10984
all 10985
= 1501 598
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 595 10991
imp 10992 89
imp 10993 727
imp 588 10994
all 10995
all 10996
imp 10997 89
all 10998
imp 10999 89
imp 9267 11000
imp 364 11001
imp 322 11002
all 11003
all 11004
spec 740 132 1934
spec 11005 117 11006
spec 10986 17 11007
spec 10975 1 11008
mp 322 11009 1934
mp 10908 11010 1934
= 1334 10909
imp 11012 89
all 11013
imp 11014 89
= 1493 10923
imp 11016 89
all 11017
imp 11018 89
imp 10928 10965
imp 11019 11020
imp 113 6199
imp 3943 11022
all 11023
spec 130 132 1934
spec 11024 2170 11025
spec 11021 1 11026
= 2170 2170
spec 11013 5 1934
refl 2170
law 11030
mp 11028 11029 11031
intro 11032
mp 11015 11027 11033
mp 10914 11034 1934
mp 2968 11011 11035
= 2419 1175
imp 11037 89
all 11038
imp 11039 89
+ 1180 272
= 17 11041
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
imp 11040 11046
imp 11047 89
imp 10217 271
imp 1170 11049
all 11050
all 11051
imp 11052 89
imp 11048 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
s 5159
= 639 11062
imp 11063 89
all 11064
imp 11065 89
* 1 11062
+ 11067 132
= 5 11068
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 11066 11073
imp 11074 89
= 132 9864
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 9862 11080
imp 11081 89
= 117 9864
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 9862 11087
imp 11088 89
imp 11082 11089
imp 1001 11090
all 11091
all 11092
imp 11093 89
imp 11075 11094
imp 11095 89
imp 11096 89
all 11097
imp 6118 493
imp 322 11099
all 11100
= 8 589
imp 11102 89
all 11103
imp 11104 89
imp 11105 574
imp 322 11106
all 11107
* 866 132
s 11109
= 174 11110
imp 11111 89
all 11112
imp 11113 89
* 1 11110
+ 11115 17
= 5 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11114 11121
imp 11122 89
= 272 598
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 595 11128
imp 11129 89
imp 11130 612
imp 1170 11131
all 11132
all 11133
imp 11134 89
imp 11123 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
imp 357 11140
imp 11108 11141
imp 570 11142
imp 357 445
imp 322 11144
all 11145
= 5 9393
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 9392 11151
imp 11152 89
= 589 769
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
imp 766 11158
imp 11159 89
= 117 769
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 766 11165
imp 11166 89
imp 11160 11167
imp 588 11168
all 11169
all 11170
imp 11171 89
imp 11153 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 441 11177
imp 11146 11178
imp 437 11179
all 11180
spec 628 1 1934
spec 627 5 11182
spec 11181 117 11183
spec 11143 17 11184
mp 318 11185 1934
mp 11101 11186 1934
= 10924 17
imp 11188 89
all 11189
imp 11190 89
= 118 10923
imp 11192 89
all 11193
imp 11194 89
+ 596 132
= 133 11196
imp 11197 89
all 11198
imp 11199 89
+ 11196 1
= 11201 5
imp 11202 89
all 11203
imp 11204 89
imp 11205 712
imp 11200 11206
imp 113 2968
imp 5533 11208
all 11209
spec 130 17 1934
spec 11210 10909 11211
spec 11207 5 11212
+ 17 272
= 11214 10909
spec 11193 272 1934
spec 2157 272 2158
mp 11215 11216 11217
intro 11218
mp 11195 11213 11219
mp 11191 11220 1934
mp 122 11187 11221
= 2430 1288
imp 11223 89
all 11224
imp 11225 89
+ 1293 589
= 17 11227
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
imp 11226 11232
imp 11233 89
imp 10240 271
imp 1282 11235
all 11236
all 11237
imp 11238 89
imp 11234 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
spec 11245 1 1934
imp 809 11089
imp 1001 11249
all 11250
all 11251
imp 11252 89
imp 11075 11253
imp 11254 89
spec 11056 17 1934
mp 11075 1934 1934
= 272 10144
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 10142 11262
imp 11263 89
= 132 10144
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
imp 10142 11269
imp 11270 89
imp 11264 11271
imp 9263 11272
= 272 769
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 766 11278
imp 11279 89
imp 11160 11280
imp 1282 11281
all 11282
spec 11283 5 1934
spec 11273 1 11284
mp 1001 11285 1934
* 376 800
s 11287
= 7 11288
imp 11289 89
all 11290
imp 11291 89
* 1 11288
+ 11293 5
= 1239 11294
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 11292 11299
imp 11300 89
imp 11301 11264
imp 9263 11302
imp 10240 11160
imp 1282 11304
all 11305
spec 11306 5 1934
spec 11303 1 11307
mp 1001 11308 1934
mp 809 11309 1934
mp 11082 11286 11310
intro 11311
intro 11312
gen 11313
gen 11314
mp 11252 11257 11315
intro 11316
mp 11255 11256 11317
intro 11318
mp 11058 11248 11319
intro 11320
intro 11321
mp 11093 1934 1934
intro 11323
intro 11324
mp 11095 1934 11325
intro 11326
dne 11327
mp 11093 11322 11328
intro 11329
intro 11257
intro 11331
mp 11095 1934 11332
intro 11333
dne 11334
mp 11075 11330 11335
intro 11336
mp 11096 11337 1934
mp 11247 1934 11338
intro 11339
gen 11340
mp 11098 11222 11341
intro 11342
dne 11343
mp 11061 1934 11344
intro 11345
gen 11346
mp 10958 11036 11347
intro 11348
dne 11349
intro 11350
mp 10914 1934 1934
intro 11352
intro 11353
mp 10916 1934 11354
intro 11355
dne 11356
mp 10914 11351 11357
intro 11358
mp 10908 1934 1934
intro 11360
intro 11361
mp 10916 1934 11362
intro 11363
dne 11364
mp 10908 11359 11365
intro 11366
mp 10917 1934 1934
intro 11368
intro 11369
mp 10919 1934 11370
intro 11371
dne 11372
mp 10917 11367 11373
intro 11374
mp 322 1934 1934
intro 11376
intro 11377
mp 10919 1934 11378
intro 11379
dne 11380
mp 322 11375 11381
intro 11382
mp 10920 11383 1934
mp 10952 1934 11384
intro 11385
gen 11386
mp 10922 10939 11387
intro 11388
dne 11389
gen 11390
gen 11391
gen 11392
gen 11393
mp 793 10905 11394
intro 11395
= 174 132
imp 11397 89
all 11398
imp 11399 89
imp 776 11089
imp 11400 11401
all 11402
all 11403
imp 11404 89
all 11405
imp 11406 89
imp 357 11407
all 11408
= 25 17
imp 11410 89
all 11411
imp 11412 89
spec 11408 5 1934
spec 97 5 1934
mp 11413 11414 11415
intro 11416
= 174 638
imp 11418 89
all 11419
imp 11420 89
imp 11421 11401
all 11422
all 11423
imp 11424 89
all 11425
imp 11426 89
imp 500 11427
imp 11408 11428
all 11429
= 2 17
imp 11431 89
all 11432
imp 11433 89
imp 256 728
all 11435
all 11436
imp 11437 89
all 11438
imp 11439 89
imp 11434 11440
ind 11408
= 0 264
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 262 11447
imp 11448 89
imp 9871 11449
imp 256 11450
all 11451
all 11452
spec 11438 0 1934
= 174 17
imp 11455 89
all 11456
imp 11457 89
spec 186 5 1934
= 742 0
imp 11460 89
all 11461
imp 11462 89
imp 102 4281
imp 11463 11464
spec 9280 0 9281
spec 11465 5 11466
mp 256 11467 1934
spec 102 5 1934
mp 11434 11468 11469
mp 11458 11459 11470
intro 11471
dne 11472
intro 11473
intro 11474
gen 11475
gen 11476
mp 11453 11454 11477
intro 11478
intro 11479
mp 11441 11442 11480
mp 357 1934 1934
= 174 640
imp 11483 89
all 11484
imp 11485 89
imp 809 612
imp 11486 11487
all 11488
all 11489
imp 11490 89
all 11491
imp 11492 89
imp 10151 89
all 11494
imp 776 89
all 11496
imp 11497 89
= 800 264
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
imp 262 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
all 11508
spec 413 272 1934
spec 11509 132 11510
spec 11498 5 11511
imp 10217 11167
imp 870 11513
all 11514
all 11515
imp 11516 89
all 11517
imp 11518 89
* 638 272
s 11520
= 174 11521
imp 11522 89
all 11523
imp 11524 89
* 1 11521
+ 11526 17
= 5 11527
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 11525 11532
imp 11533 89
imp 11280 11167
imp 760 11535
all 11536
all 11537
imp 11538 89
imp 11534 11539
imp 11540 89
imp 11541 89
all 11542
imp 6118 2030
imp 322 11544
all 11545
* 640 589
s 11547
= 174 11548
imp 11549 89
all 11550
imp 11551 89
* 1 11548
+ 11553 17
= 5 11554
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
imp 11552 11559
imp 11560 89
= 589 802
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 799 11566
imp 11567 89
= 117 802
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 799 11573
imp 11574 89
imp 11568 11575
imp 1001 11576
all 11577
all 11578
imp 11579 89
imp 11561 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 6118 11585
imp 11546 11586
imp 2180 11587
= 309 589
imp 11589 89
all 11590
imp 11591 89
imp 357 3276
imp 322 11593
all 11594
= 5 10732
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 10731 11600
imp 11601 89
= 596 10210
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
imp 10208 11607
imp 11608 89
= 117 10210
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 10208 11614
imp 11615 89
imp 11609 11616
imp 588 11617
all 11618
all 11619
imp 11620 89
imp 11602 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 11105 11626
imp 11595 11627
imp 11592 11628
all 11629
= 767 598
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 595 11635
imp 11636 89
imp 11637 612
imp 588 11638
all 11639
all 11640
imp 11641 89
imp 584 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 357 11647
imp 577 11648
imp 570 11649
all 11650
all 11651
spec 628 5 1934
spec 11652 117 11653
spec 11630 17 11654
spec 11588 1 11655
mp 437 11656 1934
= 8 596
imp 11658 89
all 11659
imp 11660 89
imp 11661 2030
imp 322 11662
spec 11663 1 1934
mp 322 11664 1934
= 133 589
imp 11666 89
all 11667
imp 11668 89
= 25 272
imp 11670 89
all 11671
imp 11672 89
imp 2968 113
imp 11673 11674
spec 130 1 1934
spec 129 117 11676
spec 11675 272 11677
mp 441 11678 1934
mp 11669 11679 1934
mp 11105 11665 11680
intro 11681
intro 11682
gen 11683
mp 448 11657 11684
= 2830 132
imp 11686 89
all 11687
imp 11688 89
imp 9267 113
imp 10357 11690
spec 129 589 11676
spec 11691 117 11692
* 638 596
s 11694
= 7 11695
imp 11696 89
all 11697
imp 11698 89
* 1 11695
+ 11700 5
= 767 11701
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
imp 11699 11706
imp 11707 89
= 8 767
imp 11709 89
all 11710
imp 11711 89
imp 11708 11712
= 8 800
imp 11714 89
all 11715
imp 11716 89
imp 809 11717
all 11718
= 8 1239
imp 11720 89
all 11721
imp 11722 89
imp 10720 11723
all 11724
all 11725
spec 633 589 1934
spec 11726 272 11727
spec 11719 17 11728
spec 11713 1 11729
mp 10151 11730 1934
mp 11661 11693 11731
mp 11689 11732 1934
mp 441 11685 11733
imp 10240 11575
imp 4744 11735
all 11736
all 11737
imp 11738 89
all 11739
imp 11740 89
spec 11739 1 1934
= 5 272
imp 11743 89
= 742 596
imp 11745 89
all 11746
imp 11747 89
= 589 10833
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
imp 10832 11753
imp 11754 89
= 132 10833
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
imp 10832 11760
imp 11761 89
imp 11755 11762
imp 11748 11763
= 272 10210
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 10208 11769
imp 11770 89
imp 11609 11771
imp 1170 11772
all 11773
spec 11774 5 1934
spec 11764 1 11775
mp 760 11776 1934
* 376 1239
s 11778
= 7 11779
imp 11780 89
all 11781
imp 11782 89
* 1 11779
+ 11784 5
= 1501 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11783 11790
imp 11791 89
imp 11792 11755
imp 11748 11793
imp 10264 11609
imp 1170 11795
all 11796
spec 11797 5 1934
spec 11794 1 11798
mp 760 11799 1934
mp 10217 11800 1934
mp 11280 11777 11801
intro 11802
= 25 589
imp 11804 89
all 11805
imp 11806 89
spec 10360 272 10361
spec 5131 272 5132
mp 870 11809 1934
mp 11807 11808 11810
mp 11744 11811 1934
mp 760 11803 11812
mp 11167 1934 11813
intro 11814
* 6 767
s 11816
= 174 11817
imp 11818 89
all 11819
imp 11820 89
* 1 11817
+ 11822 17
= 132 11823
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
imp 11821 11828
imp 11829 89
subst 1624 5 272 1934 6475
* 866 800
s 11832
= 7 11833
imp 11834 89
all 11835
imp 11836 89
* 1 11833
+ 11838 5
= 1239 11839
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 11837 11844
imp 11845 89
* 1286 767
s 11847
= 7 11848
imp 11849 89
all 11850
imp 11851 89
* 1 11848
+ 11853 5
= 132 11854
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
imp 11852 11859
imp 11860 89
= 639 11833
imp 11862 89
all 11863
imp 11864 89
+ 11838 132
= 1239 11866
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 11865 11871
imp 11872 89
* 1286 1239
s 11874
= 2419 11875
imp 11876 89
all 11877
imp 11878 89
* 1 11875
+ 11880 272
= 1501 11881
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11879 11886
imp 11887 89
= 7 11875
imp 11889 89
all 11890
imp 11891 89
+ 11880 5
= 1501 11893
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
imp 11892 11898
imp 11899 89
imp 11900 5623
imp 11888 11901
* 3357 1501
s 11903
= 174 11904
imp 11905 89
all 11906
imp 11907 89
* 1 11904
+ 11909 17
= 2836 11910
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 11908 11915
imp 11916 89
= 7 11904
imp 11918 89
all 11919
imp 11920 89
+ 11909 5
= 2836 11922
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 11921 11927
imp 11928 89
imp 11929 109
imp 11917 11930
all 11931
* 376 2836
s 11933
= 174 11934
imp 11935 89
all 11936
imp 11937 89
* 1 11934
+ 11939 17
= 3061 11940
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
imp 11938 11945
imp 11946 89
= 7 11934
imp 11948 89
all 11949
imp 11950 89
+ 11939 5
= 3061 11952
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 11951 11957
imp 11958 89
imp 11959 109
imp 11947 11960
all 11961
all 11962
= 3165 539
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 537 11968
imp 11969 89
= 3165 694
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
imp 693 11975
imp 11976 89
imp 11977 109
imp 11970 11978
all 11979
all 11980
all 11981
spec 707 800 1934
spec 11982 767 11983
spec 11963 272 11984
spec 11932 117 11985
spec 11902 1 11986
mp 11873 11987 1934
mp 11846 11988 1934
subst 11861 117 1 11989 1934
intro 11990
* 6 1239
s 11992
= 174 11993
imp 11994 89
all 11995
imp 11996 89
* 1 11993
+ 11998 17
= 1501 11999
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
imp 11997 12004
imp 12005 89
refl 272
law 12007
subst 3277 272 5 11831 12008
subst 12006 5 272 12009 1934
mp 11846 11991 12010
subst 11830 272 5 11831 12011
mp 11167 1934 12012
intro 12013
mp 11744 11815 12014
intro 12015
dne 12016
intro 12017
intro 12018
gen 12019
gen 12020
mp 11516 11742 12021
intro 12022
intro 12023
mp 11538 1934 1934
intro 12025
intro 12026
mp 11540 1934 12027
intro 12028
dne 12029
mp 11538 12024 12030
intro 12031
mp 11534 1934 1934
intro 12033
intro 12034
mp 11540 1934 12035
intro 12036
dne 12037
mp 11534 12032 12038
intro 12039
mp 11541 12040 1934
mp 11741 1934 12041
intro 12042
gen 12043
mp 11543 11734 12044
intro 12045
dne 12046
mp 11519 1934 12047
intro 12048
gen 12049
mp 11495 11512 12050
intro 12051
dne 12052
mp 11493 1934 12053
intro 12054
gen 12055
mp 11406 11482 12056
intro 12057
dne 12058
intro 12059
= 25 173
imp 12061 89
all 12062
imp 12063 89
imp 191 113
imp 12064 12065
spec 129 198 11676
spec 12066 17 12067
spec 107 1 1934
mp 107 12068 12069
mp 500 12070 1934
mp 357 12060 12071
intro 12072
intro 12073
gen 12074
mp 11430 11481 12075
mp 11409 11417 12076
intro 12077
intro 12078
intro 12079
gen 12080
gen 12081
gen 12082
gen 12083
mp 741 11396 12084
intro 12085
+ 547 5
= 12087 272
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
imp 693 12092
imp 12093 89
+ 547 17
= 12095 272
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
imp 537 12100
imp 12101 89
= 742 11521
imp 12103 89
all 12104
imp 12105 89
* 11521 1
+ 12107 117
= 12108 589
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
imp 12106 12113
imp 12114 89
= 7 11521
imp 12116 89
all 12117
imp 12118 89
+ 12107 5
= 12120 589
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 12119 12125
imp 12126 89
imp 12127 4559
imp 12115 12128
* 11548 1
+ 12130 17
= 12131 596
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 11552 12136
imp 12137 89
= 7 11548
imp 12139 89
all 12140
imp 12141 89
+ 12130 5
= 12143 596
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
imp 12142 12148
imp 12149 89
imp 12150 109
imp 12138 12151
all 12152
= 664 767
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
imp 663 12158
imp 12159 89
= 382 767
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 380 12165
imp 12166 89
imp 12167 109
imp 12160 12168
all 12169
all 12170
spec 683 132 1934
spec 12171 257 12172
spec 12153 5 12173
spec 12129 1 12174
+ 11526 5
= 589 12176
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
imp 12119 12181
imp 12182 89
imp 12183 12127
* 591 1
+ 12185 5
= 12186 596
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 595 12191
imp 12192 89
imp 605 12193
all 12194
= 767 264
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
imp 262 12200
imp 12201 89
= 396 767
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 262 12207
imp 12208 89
imp 12202 12209
all 12210
all 12211
spec 688 132 1934
spec 12212 117 12213
spec 12195 17 12214
spec 12184 5 12215
mp 546 12216 1934
mp 12102 12175 12217
spec 12184 1 12215
mp 701 12219 1934
mp 12094 12218 12220
intro 12221
intro 12222
gen 12223
gen 12224
gen 12225
gen 12226
gen 12227
mp 708 12086 12228
intro 12229
mp 262 1934 1934
intro 12231
intro 12232
mp 270 1934 12233
intro 12234
dne 12235
mp 262 1934 12236
mp 268 1934 1934
intro 12238
intro 12239
mp 270 1934 12240
intro 12241
dne 12242
spec 12097 1 1934
* 505 5
+ 12245 17
= 12246 1
refl 132
law 12248
subst 2031 132 264 1934 12249
= 12246 42
= 547 538
spec 66 258 1934
spec 12252 1 12253
refl 396
law 12255
subst 12251 395 263 12254 12256
subst 12247 264 132 12250 12257
mp 397 12244 12258
intro 12259
mp 12099 1934 12260
intro 12261
gen 12262
mp 267 12243 12263
intro 12264
dne 12265
mp 400 12237 12266
intro 12267
intro 12268
gen 12269
gen 12270
gen 12271
gen 12272
mp 689 12230 12273
intro 12274
imp 650 89
all 12276
+ 645 17
= 646 12278
= 5404 2146
imp 12280 3440
= 8459 13
imp 12282 3524
all 12283
spec 46 117 1934
spec 12284 17 12285
spec 12281 645 12286
+ 9076 132
= 12288 1
= 589 1
* 640 1
+ 12291 117
+ 9076 117
= 12292 12293
imp 357 4559
imp 126 12295
spec 219 5 1934
spec 12296 1 12297
= 742 640
imp 12299 89
all 12300
imp 12301 89
= 639 866
imp 12303 89
all 12304
imp 12305 89
+ 1021 117
= 12307 589
+ 12291 132
= 12309 589
imp 12310 209
imp 12308 12311
imp 12306 12312
= 2419 1286
imp 12314 89
all 12315
imp 12316 89
+ 1174 132
= 12318 596
* 866 1
+ 12320 272
= 12321 596
imp 12322 209
imp 12319 12323
imp 12317 12324
all 12325
= 2430 3357
imp 12327 89
all 12328
imp 12329 89
+ 1287 272
= 12331 767
* 1286 1
+ 12333 17
= 12334 767
imp 12335 209
imp 12332 12336
imp 12330 12337
all 12338
all 12339
= 639 3453
imp 12341 89
all 12342
imp 12343 89
+ 3358 117
= 12345 800
* 3357 1
+ 12347 17
= 12348 800
imp 12349 209
imp 12346 12350
imp 12344 12351
all 12352
all 12353
all 12354
= 646 1239
= 649 1239
imp 12357 209
imp 12356 12358
imp 644 12359
all 12360
all 12361
all 12362
all 12363
spec 658 272 1934
spec 12364 132 12365
spec 12355 17 12366
spec 12340 117 12367
spec 12326 1 12368
spec 12313 5 12369
mp 12302 12370 1934
mp 650 12371 1934
mp 647 12372 1934
mp 113 12298 12373
= 2419 866
imp 12375 89
all 12376
imp 12377 89
= 12288 589
= 12292 589
imp 12380 357
imp 12379 12381
imp 12378 12382
= 2430 1286
imp 12384 89
all 12385
imp 12386 89
+ 1174 272
= 12388 596
+ 12320 132
= 12390 596
imp 12391 209
imp 12389 12392
imp 12387 12393
all 12394
= 2444 3357
imp 12396 89
all 12397
imp 12398 89
+ 1287 589
= 12400 767
imp 12401 12336
imp 12399 12402
all 12403
all 12404
spec 12355 117 12366
spec 12405 17 12406
spec 12395 5 12407
spec 12383 1 12408
mp 644 12409 1934
mp 647 12410 1934
mp 650 12411 1934
mp 209 12374 12412
subst 1624 5 1 12413 6475
subst 1868 1 5 12414 2067
refl 12278
law 12416
subst 12294 5 1 12415 12417
= 1 12307
refl 649
law 12420
subst 12419 649 272 1934 12421
subst 12290 649 12278 12418 12422
subst 12289 272 12278 12423 1934
mp 12279 12287 12424
mp 3328 1934 12425
intro 12426
gen 12427
mp 12277 1934 12428
intro 12429
dne 12430
mp 37 1934 12431
intro 12432
gen 12433
mp 667 1934 12434
intro 12435
dne 12436
intro 12437
mp 675 1934 1934
intro 12439
intro 12440
mp 677 1934 12441
intro 12442
dne 12443
mp 675 12438 12444
intro 12445
mp 380 1934 1934
intro 12447
intro 12448
mp 677 1934 12449
intro 12450
dne 12451
mp 380 12446 12452
intro 12453
mp 678 12454 1934
intro 12455
mp 668 1934 1934
intro 12457
intro 12458
mp 670 1934 12459
intro 12460
dne 12461
mp 668 12456 12462
intro 12463
mp 663 1934 1934
intro 12465
intro 12466
mp 670 1934 12467
intro 12468
dne 12469
mp 663 12464 12470
intro 12471
mp 671 12472 1934
intro 12473
intro 12474
gen 12475
gen 12476
gen 12477
gen 12478
mp 684 12275 12479
intro 12480
s 12288
+ 12482 1
= 12483 12288
imp 12484 89
all 12485
imp 12486 89
spec 186 646 1934
+ 12307 1
= 12489 12288
imp 12490 89
all 12491
imp 12492 89
= 12483 12307
imp 12494 89
all 12495
imp 12496 89
+ 9438 272
s 12498
+ 12499 1
+ 5451 132
= 12500 12501
imp 12502 89
all 12503
imp 12504 89
+ 12501 1
= 12506 5
imp 12507 89
all 12508
imp 12509 89
= 12500 5
imp 12511 89
all 12512
imp 12513 89
imp 12510 12514
imp 12505 12515
* 1286 132
+ 12517 589
s 12518
+ 12519 1
= 12520 17
imp 12521 89
all 12522
imp 12523 89
= 12520 5
imp 12525 89
all 12526
imp 12527 89
imp 113 12528
imp 12524 12529
all 12530
s 646
spec 130 12532 1934
spec 12531 649 12533
spec 12516 646 12534
+ 9076 640
+ 12536 1
= 12537 12307
imp 12538 89
all 12539
imp 12540 89
= 12483 12536
imp 12542 89
all 12543
imp 12544 89
+ 9438 866
= 12500 12546
imp 12547 89
all 12548
imp 12549 89
+ 12546 1
= 12551 5
imp 12552 89
all 12553
imp 12554 89
imp 12555 12514
imp 12550 12556
+ 645 638
spec 12531 12558 12533
spec 12557 649 12559
+ 9076 638
+ 12561 1
= 12562 12536
imp 12563 89
all 12564
imp 12565 89
= 12483 12561
imp 12567 89
all 12568
imp 12569 89
+ 9438 640
= 12500 12571
imp 12572 89
all 12573
imp 12574 89
+ 12571 1
= 12576 5
imp 12577 89
all 12578
imp 12579 89
imp 12580 12514
imp 12575 12581
+ 645 376
spec 12531 12583 12533
spec 12582 12558 12584
= 12532 12583
= 12482 1
imp 12587 12514
spec 115 12532 1934
spec 12588 12583 12589
= 1 12561
addS 645 117
law 12592
refl 12583
law 12594
subst 12591 12583 12532 12593 12595
mp 12586 12590 12596
mp 12570 12585 12597
+ 9076 1
= 12599 9076
imp 12600 89
all 12601
imp 12602 89
+ 9438 1
= 12604 9438
imp 12605 89
all 12606
imp 12607 89
= 2419 5
imp 12609 89
all 12610
imp 12611 89
+ 9438 5
= 12576 12613
imp 12614 89
all 12615
imp 12616 89
imp 12612 12617
imp 12608 12618
+ 12517 1
= 12620 12517
imp 12621 89
all 12622
imp 12623 89
+ 12517 17
+ 12625 1
+ 12517 5
= 12626 12627
imp 12628 89
all 12629
imp 12630 89
imp 113 12631
imp 12624 12632
all 12633
+ 10533 1
= 12635 117
imp 12636 89
all 12637
imp 12638 89
+ 10533 17
+ 12640 1
= 12641 140
imp 12642 89
all 12643
imp 12644 89
imp 113 12645
imp 12639 12646
all 12647
all 12648
spec 149 645 1934
spec 12649 645 12650
spec 12634 376 12651
spec 12619 638 12652
spec 97 645 1934
mp 12603 12653 12654
mp 644 12655 1934
mp 12566 12598 12656
mp 12545 12560 12657
+ 1021 1
= 12659 12307
imp 12660 89
all 12661
imp 12662 89
= 12537 1021
imp 12664 89
all 12665
imp 12666 89
= 12551 5451
imp 12668 89
all 12669
imp 12670 89
= 5452 5
imp 12672 89
all 12673
imp 12674 89
imp 12675 12555
imp 12671 12676
+ 12517 1286
+ 12678 1
= 12679 17
imp 12680 89
all 12681
imp 12682 89
= 12679 5
imp 12684 89
all 12685
imp 12686 89
imp 113 12687
imp 12683 12688
all 12689
spec 130 12558 1934
spec 12690 648 12691
spec 12677 649 12692
* 640 173
+ 12694 1
= 12695 1021
imp 12696 89
all 12697
imp 12698 89
= 12537 12694
imp 12700 89
all 12701
imp 12702 89
* 866 376
= 12551 12704
imp 12705 89
all 12706
imp 12707 89
+ 12704 1
= 12709 5
imp 12710 89
all 12711
imp 12712 89
imp 12713 12555
imp 12708 12714
* 638 6
spec 12690 12716 12691
spec 12715 648 12717
= 12558 12716
= 12536 1
imp 12720 12555
spec 115 12558 1934
spec 12721 12716 12722
= 1 12694
mulS 638 5
law 12725
refl 12716
law 12727
subst 12724 12716 12558 12726 12728
mp 12719 12723 12729
mp 12703 12718 12730
= 12709 1174
imp 12732 89
all 12733
imp 12734 89
imp 4281 12735
imp 9437 12736
= 2444 1286
imp 12738 89
all 12739
imp 12740 89
= 5461 1287
imp 12742 89
all 12743
imp 12744 89
imp 113 12745
imp 12741 12746
all 12747
= 10432 117
imp 12749 89
all 12750
imp 12751 89
* 3357 17
+ 12753 1
= 12754 153
imp 12755 89
all 12756
imp 12757 89
imp 113 12758
imp 12752 12759
all 12760
all 12761
spec 162 638 1934
spec 12762 638 12763
spec 12748 6 12764
spec 12737 1 12765
mp 9433 12766 9471
mp 191 12767 1934
mp 12699 12731 12768
mp 12667 12693 12769
= 649 649
spec 12661 17 1934
mp 12771 12772 12421
intro 12773
mp 12663 12770 12774
mp 12541 12658 12775
mp 12497 12535 12776
= 649 646
= 12307 1
imp 12779 12510
spec 115 649 1934
spec 12780 646 12781
= 1 12288
refl 646
law 12784
subst 12783 646 272 1934 12785
subst 12779 272 646 12786 1934
mp 12778 12782 12787
mp 12493 12777 12788
mp 12487 12488 12789
intro 12790
imp 209 89
spec 636 1 1934
spec 635 5 12793
mp 12792 12794 1934
mp 191 12791 12795
intro 12796
dne 12797
intro 12798
intro 12799
intro 12800
gen 12801
gen 12802
gen 12803
gen 12804
gen 12805
gen 12806
mp 659 12481 12807
intro 12808
imp 1868 89
spec 215 1 1934
spec 214 5 12811
mp 209 12812 5757
imp 4559 126
spec 115 5 1934
spec 12814 1 12815
subst 1868 1 5 1934 2067
mp 109 12816 12817
mp 113 1934 12818
intro 12819
mp 12810 12813 12820
intro 12821
gen 12822
gen 12823
mp 637 12809 12824
intro 12825
+ 5 263
= 12827 132
spec 11671 263 1934
* 5 505
+ 17 12830
= 12831 1
= 25 42
spec 15 5 1934
spec 12833 263 12834
subst 12832 264 132 12250 12835
mp 12828 12829 12836
intro 12837
mp 11673 1934 12838
intro 12839
gen 12840
mp 267 12243 12841
intro 12842
dne 12843
intro 12844
gen 12845
gen 12846
gen 12847
gen 12848
mp 634 12826 12849
intro 12850
* 6 272
s 12852
* 12853 1
* 11521 17
s 12855
= 12854 12856
imp 12857 89
all 12858
imp 12859 89
imp 5119 12860
all 12861
imp 12862 89
all 12863
imp 209 445
imp 322 12865
all 12866
* 6 589
s 12868
* 12869 1
* 10138 17
s 12871
= 12870 12872
imp 12873 89
all 12874
imp 12875 89
imp 500 12876
all 12877
imp 12878 89
all 12879
imp 12880 89
imp 12867 12881
imp 437 12882
spec 519 17 1934
spec 12883 5 12884
mp 570 12885 1934
mp 577 12886 1934
+ 11526 117
= 5 12888
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 12106 12893
imp 12894 89
imp 776 11167
imp 760 12896
all 12897
all 12898
imp 12899 89
imp 12895 12900
imp 12901 89
imp 12902 89
all 12903
imp 12904 89
s 12245
* 504 272
+ 12907 17
* 12906 12908
+ 272 12909
= 12910 539
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 537 12915
imp 12916 89
* 11548 117
s 12918
* 11547 596
+ 12920 132
* 12919 12921
+ 596 12922
= 12923 598
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
imp 595 12928
imp 12929 89
imp 605 12930
imp 588 12931
all 12932
all 12933
imp 12934 89
imp 12917 12935
imp 12936 89
s 395
* 257 132
+ 12939 5
* 12938 12940
+ 132 12941
spec 12903 12942 1934
= 25 504
imp 12944 89
all 12945
imp 12946 89
imp 126 5130
spec 180 5 1934
spec 12948 257 12949
= 133 504
imp 12951 89
all 12952
imp 12953 89
imp 2968 126
imp 6317 12955
imp 113 712
imp 1319 12957
all 12958
spec 130 5 1934
spec 12959 117 12960
spec 12956 257 12961
mp 6114 12962 1934
+ 10036 1
= 12964 504
imp 12965 89
all 12966
imp 12967 89
= 133 10036
imp 12969 89
all 12970
imp 12971 89
* 51 272
= 1334 12973
imp 12974 89
all 12975
imp 12976 89
+ 12973 1
= 12978 5
imp 12979 89
all 12980
imp 12981 89
imp 12982 2968
imp 12977 12983
imp 113 10965
imp 3911 12985
all 12986
spec 130 117 1934
spec 12987 4501 12988
spec 12984 257 12989
= 117 4501
spec 5624 4501 5625
= 1 10036
spec 56 117 1934
refl 4501
law 12995
subst 12993 4501 117 12994 12996
mp 12991 12992 12997
mp 12972 12990 12998
= 133 132
imp 13000 89
all 13001
imp 13002 89
= 309 376
imp 13004 89
all 13005
imp 13006 89
= 309 638
imp 13008 89
all 13009
imp 13010 89
= 12978 645
imp 13012 89
all 13013
imp 13014 89
imp 2968 13015
imp 13011 13016
= 309 640
imp 13018 89
all 13019
imp 13020 89
+ 4425 1
= 13022 1021
imp 13023 89
all 13024
imp 13025 89
imp 113 13026
imp 13021 13027
all 13028
= 13022 153
imp 13030 89
all 13031
imp 13032 89
imp 113 13033
imp 570 13034
all 13035
all 13036
spec 162 51 1934
spec 13037 173 13038
spec 13029 117 13039
spec 13017 117 13040
spec 313 17 1934
mp 13007 13041 13042
spec 97 117 1934
mp 13003 13043 13044
mp 12968 12999 13045
mp 12954 12963 13046
mp 12947 12950 13047
mp 537 1934 13048
* 1 12940
+ 13050 132
* 13051 258
+ 13052 5
= 12942 13053
spec 12912 13051 1934
s 547
* 13056 12908
+ 272 13057
* 1 12908
+ 13059 272
* 13060 505
+ 13061 17
= 13058 13062
s 12107
* 11520 589
+ 13065 5
* 13064 13066
+ 589 13067
* 1 13066
+ 13069 589
* 13070 11521
+ 13071 5
= 13068 13072
all 13073
s 12130
* 11547 17
+ 13076 5
* 13075 13077
+ 17 13078
* 1 13077
+ 13080 17
* 13081 11548
+ 13082 5
= 13079 13083
all 13084
all 13085
spec 532 257 1934
spec 13086 132 13087
spec 13074 5 13088
spec 13063 1 13089
mp 13054 13055 13090
intro 13091
mp 12914 13049 13092
intro 13093
mp 12917 1934 13094
= 12185 12922
imp 13096 89
all 13097
imp 13098 89
* 10695 1
= 13100 5
imp 13101 89
all 13102
imp 13103 89
+ 767 5
= 13105 10732
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
imp 10731 13110
imp 13111 89
imp 13104 13112
imp 10739 13113
+ 13065 117
* 12856 13115
= 174 10741
imp 13117 89
all 13118
imp 13119 89
+ 10746 17
= 800 13121
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
imp 13120 13126
imp 13127 89
* 10741 1
= 13129 5
imp 13130 89
all 13131
imp 13132 89
+ 800 5
= 13134 13121
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
imp 13120 13139
imp 13140 89
imp 13133 13141
imp 13128 13142
all 13143
= 174 11288
imp 13145 89
all 13146
imp 13147 89
+ 11293 17
= 1239 13149
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
imp 13148 13154
imp 13155 89
* 11288 1
= 13157 5
imp 13158 89
all 13159
imp 13160 89
+ 1239 5
= 13162 13149
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
imp 13148 13167
imp 13168 89
imp 13161 13169
imp 13156 13170
all 13171
all 13172
= 1501 539
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
imp 537 13178
imp 13179 89
+ 1501 5
= 13181 539
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
imp 537 13186
imp 13187 89
imp 551 13188
imp 13180 13189
all 13190
all 13191
all 13192
spec 565 589 1934
spec 13193 272 13194
spec 13173 5 13195
spec 13144 1 13196
spec 13114 13116 13197
mp 605 13198 1934
= 12185 12919
imp 13200 89
all 13201
imp 13202 89
* 866 596
s 13204
* 13205 132
s 13206
= 13100 13207
imp 13208 89
all 13209
imp 13210 89
* 13207 5
= 13100 13212
imp 13213 89
all 13214
imp 13215 89
imp 13211 13216
= 13129 17
imp 13218 89
all 13219
imp 13220 89
= 13129 69
imp 13222 89
all 13223
imp 13224 89
imp 13221 13225
all 13226
spec 342 12853 1934
spec 13227 12856 13228
spec 13217 13115 13229
= 7 589
imp 13231 89
all 13232
imp 13233 89
* 6 596
s 13235
* 13236 1
= 13237 13207
imp 13238 89
all 13239
imp 13240 89
imp 13234 13241
spec 13242 5 1934
mp 588 13243 1934
mp 13203 13230 13244
mp 13099 13199 13245
intro 13246
intro 13247
gen 13248
gen 13249
mp 12934 13095 13250
intro 13251
mp 12937 12943 13252
intro 13253
mp 12905 1934 13254
intro 13255
gen 13256
mp 12864 12887 13257
intro 13258
dne 13259
intro 13260
intro 13261
intro 13262
gen 13263
gen 13264
gen 13265
gen 13266
mp 629 12851 13267
intro 13268
mp 537 1934 1934
intro 13270
intro 13271
mp 545 1934 13272
intro 13273
dne 13274
mp 537 1934 13275
mp 543 1934 1934
intro 13277
intro 13278
mp 545 1934 13279
intro 13280
dne 13281
+ 589 17
= 13283 12888
imp 13284 89
all 13285
imp 13286 89
= 12107 17
imp 13288 89
all 13289
+ 596 117
+ 11553 132
= 13291 13292
imp 13293 89
all 13294
imp 13295 89
* 8 11521
+ 13297 117
= 13283 13298
spec 13294 8 1934
* 18 11548
+ 13301 132
= 2146 13302
* 5 11521
+ 13304 117
= 1 596
refl 589
law 13307
subst 13306 589 13305 1934 13308
* 17 11548
+ 13310 132
+ 13311 1
= 13312 13302
* 11548 5
= 1 13314
refl 12107
law 13316
subst 13315 12107 17 1934 13317
subst 1780 17 12107 13318 5497
+ 13311 13314
= 13320 1
* 1 7581
* 5 7581
+ 273 117
+ 13323 13324
+ 5 13325
+ 7573 13326
+ 13322 13327
+ 1 13328
= 1 13302
= 13302 1
+ 13323 273
+ 5 13332
+ 7573 13333
+ 13322 13334
+ 1 13335
+ 13336 117
* 272 589
* 5 13338
* 17 13338
+ 13340 8955
+ 17 13341
+ 927 13342
+ 13339 13343
+ 5 13344
+ 13345 132
= 13346 1
+ 13335 117
+ 1 13348
+ 13344 132
+ 5 13350
= 13351 8
= 13350 1
+ 13334 117
+ 13322 13354
+ 13343 132
+ 13339 13356
+ 13339 1
= 13357 13358
= 13356 1
+ 13333 117
+ 7573 13361
+ 13342 132
+ 927 13363
+ 927 1
= 13364 13365
= 13363 1
+ 13332 117
+ 5 13368
+ 13341 132
+ 17 13370
= 13371 25
+ 13341 1
+ 8955 1
+ 13340 13374
= 13373 13375
* 589 596
* 117 13377
+ 13378 5
+ 13379 1
+ 13378 8
= 13380 13381
all 13382
spec 23 13323 1934
spec 13383 273 13384
spec 13376 117 13385
refl 13369
law 13387
subst 13372 13368 13325 13386 13388
+ 13342 1
+ 17 13373
= 13390 13391
+ 117 8
= 164 13393
all 13394
spec 23 5 1934
spec 13395 13332 13396
spec 13392 117 13397
subst 13367 13369 13326 13389 13398
refl 13362
law 13400
subst 13366 13361 13326 13399 13401
+ 13343 1
+ 927 13390
= 13403 13404
+ 7035 5
+ 13406 1
+ 7035 8
= 13407 13408
all 13409
spec 23 7573 1934
spec 13410 13333 13411
spec 13405 117 13412
subst 13360 13362 13327 13402 13413
refl 13355
law 13415
subst 13359 13354 13327 13414 13416
+ 13344 1
+ 13339 13403
= 13418 13419
* 17 13377
+ 13421 5
+ 13422 1
+ 13421 8
= 13423 13424
all 13425
spec 23 13322 1934
spec 13426 13334 13427
spec 13420 117 13428
subst 13353 13355 13328 13417 13429
refl 13349
law 13431
subst 13352 13348 13328 13430 13432
+ 13345 1
+ 5 13418
= 13434 13435
spec 23 1 1934
spec 22 13335 13437
spec 13436 117 13438
subst 13347 13349 13329 13433 13439
= 13302 5404
= 13301 1
+ 7581 272
+ 51 13443
* 13 13444
+ 5 17
+ 13338 589
+ 51 13447
* 13446 13448
= 13449 1
+ 13322 7573
+ 1 13451
+ 13452 13333
+ 13339 927
+ 5 13454
+ 13455 13342
= 13456 1
+ 13451 13333
+ 1 13458
+ 13454 13342
+ 5 13460
= 13461 8
+ 13454 1
+ 13339 13365
= 13463 13464
spec 13426 7573 13427
spec 13465 13333 13466
refl 13459
law 13468
subst 13462 13458 13335 13467 13469
+ 13455 1
+ 5 13463
= 13471 13472
spec 22 13451 13437
spec 13473 13333 13474
subst 13457 13459 13336 13470 13475
* 1 13444
* 5 13444
+ 13477 13478
* 5 13448
* 17 13448
+ 13480 13481
= 13482 1
+ 13452 13478
+ 13455 13481
= 13485 13471
= 13481 1
* 5 51
* 5 13443
+ 13488 13489
* 17 51
* 17 13447
+ 13491 13492
= 13493 1
+ 5 13489
+ 17 13492
= 13496 25
+ 13338 1
* 17 13498
+ 13340 70
= 13499 13500
* 117 8
+ 153 331
= 13502 13503
all 13504
spec 74 5 1934
spec 13505 7581 13506
spec 13501 272 13507
refl 13495
law 13509
subst 13497 13489 13332 13508 13510
+ 1 13492
= 13493 13512
refl 13490
law 13514
subst 13513 13488 5 8193 13515
subst 13494 13495 13333 13511 13516
* 17 309
+ 13491 70
= 13518 13519
spec 13505 51 13506
spec 13520 13443 13521
subst 13487 13490 13333 13517 13522
refl 13484
law 13524
subst 13486 13478 13333 13523 13525
+ 1 13481
= 13482 13527
= 13480 1
* 1 13443
+ 52 13530
* 5 13447
+ 13488 13532
= 13533 1
+ 1 13530
+ 5 13532
= 13536 8
* 5 13498
+ 13339 59
= 13538 13539
spec 74 1 1934
spec 73 7581 13541
spec 13540 272 13542
refl 13535
law 13544
subst 13537 13530 13451 13543 13545
+ 1 13532
= 13533 13547
spec 53 1 1934
refl 13531
law 13550
subst 13548 52 1 13549 13551
subst 13534 13535 13452 13546 13552
* 5 309
+ 13488 59
= 13554 13555
spec 73 51 13541
spec 13556 13443 13557
subst 13529 13531 13452 13553 13558
refl 13479
law 13560
subst 13528 13477 13452 13559 13561
subst 13483 13484 13453 13526 13562
* 13446 1
+ 59 70
= 13564 13565
spec 80 1 1934
spec 79 5 13567
spec 13566 13444 13568
subst 13450 13479 13453 13563 13569
subst 13450 13453 13336 13476 13570
* 13 11521
* 13446 11548
= 13573 13564
= 11548 1
+ 13443 51
+ 13447 51
= 13577 1
+ 51 272
+ 7581 13579
+ 13338 309
+ 51 13498
= 13581 13582
+ 13377 8
+ 13377 1
+ 5 13585
= 13584 13586
all 13587
spec 34 7581 1934
spec 13588 51 13589
spec 13583 272 13590
+ 7581 8516
+ 589 51
+ 13338 13593
= 13594 13498
+ 1 589
= 1493 13596
spec 15 272 1934
spec 13597 51 13598
refl 13592
law 13600
subst 13595 8516 13579 13599 13601
+ 13447 1
+ 13338 1493
= 13603 13604
+ 13377 5
+ 13606 1
= 13607 13584
all 13608
spec 23 7581 1934
spec 13609 272 13610
spec 13605 51 13611
subst 13578 13592 13580 13602 13612
subst 13578 13580 13444 13591 13613
s 13443
= 1 13577
+ 13443 0
s 13617
+ 13447 0
s 13619
= 13620 198
add0 13443
law 13622
refl 13618
law 13624
subst 13621 13617 13443 13623 13625
addS 13443 0
law 13627
subst 13578 13618 13615 13626 13628
refl 13576
law 13630
subst 13616 13576 13615 13629 13631
= 11548 198
= 11547 1
* 5370 272
* 13579 589
= 13636 1
+ 272 7581
spec 13597 7581 13598
+ 12973 7581
* 51 589
+ 13641 13338
+ 1 13338
= 13642 13643
spec 56 272 1934
refl 13640
law 13646
subst 13644 12973 272 13645 13647
* 13579 1
+ 55 1273
= 13649 13650
spec 5396 132 5397
spec 13651 272 13652
subst 13637 13640 13638 13648 13653
subst 13637 13638 13443 13639 13654
= 11547 4779
= 640 1
= 1 8516
= 8516 1
= 8118 198
add0 132
law 13661
refl 5414
law 13663
subst 13660 5413 132 13662 13664
addS 132 0
law 13666
subst 13659 5414 638 13665 13667
refl 5408
law 13669
subst 13658 5408 638 13668 13670
subst 13657 5408 5370 8519 13671
refl 11520
law 13673
subst 13656 638 5370 13672 13674
subst 13634 13635 13443 13655 13675
refl 11521
law 13677
subst 13633 11520 13443 13676 13678
subst 13575 13615 13576 13632 13679
subst 13575 13576 13444 13614 13680
refl 13572
law 13682
subst 13574 11521 13444 13681 13683
= 13301 11553
spec 12833 1 12834
refl 13297
law 13687
subst 13685 8 13 13686 13688
subst 13442 13572 13445 13684 13689
subst 13442 13445 13336 13571 13690
refl 13298
law 13692
subst 13441 13297 13336 13691 13693
subst 13331 13337 13329 13440 13694
subst 13330 13298 13329 13695 13693
+ 13326 13452
+ 8955 132
+ 13340 13698
+ 17 13699
+ 13700 13455
= 13701 1
+ 7573 13325
+ 13322 13703
+ 1 13704
+ 5 13705
+ 927 13699
+ 13339 13707
+ 5 13708
+ 17 13709
= 13710 1
+ 5 13704
+ 1 13712
+ 17 13708
+ 5 13714
= 13715 8
= 13714 1
+ 5 13703
+ 13322 13718
+ 17 13707
+ 13339 13720
= 13721 13358
+ 17 13365
+ 927 25
= 13723 13724
+ 5 118
= 13393 13726
all 13727
spec 34 5 1934
spec 13728 7573 13729
spec 13725 13325 13730
refl 13719
law 13732
subst 13722 13718 13327 13731 13733
+ 17 13358
+ 13339 25
= 13735 13736
spec 13728 13322 13729
spec 13737 13703 13738
subst 13717 13719 13328 13734 13739
refl 13713
law 13741
subst 13716 13712 13328 13740 13742
spec 13728 1 13729
spec 32 13704 13744
subst 13711 13713 13329 13743 13745
+ 13325 13452
+ 5 13747
+ 13699 13455
+ 17 13749
= 13750 25
= 13749 1
+ 7573 13324
+ 13322 13753
+ 1 13754
+ 13323 13755
+ 927 13698
+ 13339 13757
+ 5 13758
+ 13340 13759
= 13760 1
+ 13323 13754
+ 1 13762
+ 13340 13758
+ 5 13764
= 13765 8
= 13764 1
+ 13323 13753
+ 13322 13768
+ 13340 13757
+ 13339 13770
= 13771 13358
+ 13340 13365
+ 13340 1
+ 927 13774
= 13773 13775
+ 13378 1
+ 5 13777
= 13381 13778
all 13779
spec 34 13323 1934
spec 13780 7573 13781
spec 13776 13324 13782
refl 13769
law 13784
subst 13772 13768 13703 13783 13785
+ 13340 13358
+ 13339 13774
= 13787 13788
spec 13780 13322 13781
spec 13789 13753 13790
subst 13767 13769 13704 13786 13791
refl 13763
law 13793
subst 13766 13762 13704 13792 13794
+ 13340 8
+ 5 13774
= 13796 13797
spec 13780 1 13781
spec 13798 13754 13799
subst 13761 13763 13705 13795 13800
+ 13324 13452
+ 13323 13802
+ 13698 13455
+ 13340 13804
= 13805 13774
= 13804 1
+ 7573 117
+ 13322 13808
+ 1 13809
+ 273 13810
+ 927 132
+ 13339 13812
+ 5 13813
+ 8955 13814
= 13815 1
+ 273 13809
+ 1 13817
+ 8955 13813
+ 5 13819
= 13820 8
= 13819 1
+ 273 13808
+ 13322 13823
+ 8955 13812
+ 13339 13825
= 13826 13358
+ 8955 13365
+ 927 13374
= 13828 13829
+ 9758 8
+ 9758 1
+ 5 13832
= 13831 13833
all 13834
spec 34 273 1934
spec 13835 7573 13836
spec 13830 117 13837
refl 13824
law 13839
subst 13827 13823 13753 13838 13840
+ 8955 13358
+ 13339 13374
= 13842 13843
spec 13835 13322 13836
spec 13844 13808 13845
subst 13822 13824 13754 13841 13846
refl 13818
law 13848
subst 13821 13817 13754 13847 13849
+ 8955 8
+ 5 13374
= 13851 13852
spec 13835 1 13836
spec 13853 13809 13854
subst 13816 13818 13755 13850 13855
+ 117 13452
+ 273 13857
+ 132 13455
+ 8955 13859
= 13860 13374
= 13859 1
+ 117 13451
+ 1 13863
+ 132 13454
+ 5 13865
= 13866 8
= 13865 1
+ 117 7573
+ 13322 13869
+ 132 927
+ 13339 13871
= 13872 13358
spec 5405 7573 5406
refl 13870
law 13875
subst 13873 13869 13808 13874 13876
+ 132 13358
+ 13339 133
= 13878 13879
+ 272 8
+ 5 1334
= 13881 13882
all 13883
spec 34 117 1934
spec 13884 13322 13885
spec 13880 7573 13886
subst 13868 13870 13809 13877 13887
refl 13864
law 13889
subst 13867 13863 13809 13888 13890
spec 13884 1 13885
spec 8510 13451 13892
subst 13862 13864 13810 13891 13893
refl 13858
law 13895
subst 13861 13857 13810 13894 13896
+ 13698 1
+ 8955 133
= 13898 13899
+ 9758 5
+ 13901 1
= 13902 13831
all 13903
spec 23 273 1934
spec 13904 117 13905
spec 13900 13452 13906
subst 13807 13858 13811 13897 13907
subst 13807 13811 13755 13856 13908
refl 13803
law 13910
subst 13806 13802 13755 13909 13911
+ 13699 1
+ 13340 13898
= 13913 13914
spec 13383 13324 13384
spec 13915 13452 13916
subst 13752 13803 13756 13912 13917
subst 13752 13756 13705 13801 13918
refl 13748
law 13920
subst 13751 13747 13705 13919 13921
+ 13700 1
+ 17 13913
= 13923 13924
spec 13395 13325 13396
spec 13925 13452 13926
subst 13702 13748 13706 13922 13927
subst 13702 13706 13329 13746 13928
+ 13326 12107
+ 13700 13314
= 13931 13923
= 13314 1
* 13444 1
* 13448 5
= 13935 1
* 13443 1
+ 55 13937
* 13447 5
+ 238 13939
= 13940 1
+ 1 13937
+ 5 13939
= 13943 8
= 13939 1
+ 7625 1273
* 13338 5
+ 13947 2329
= 13948 1
+ 13322 1273
+ 13339 2329
= 13951 13358
= 1544 4779
spec 66 272 1934
spec 13953 1 13954
refl 13950
law 13956
subst 13952 1273 7573 13955 13957
= 13948 5778
= 13947 1
* 132 7573
* 272 927
= 13962 1
* 2148 272
* 273 1
* 5 1273
= 13965 13966
spec 85 132 4893
spec 13967 272 13968
* 1418 272
* 2310 589
= 13971 4779
spec 7574 1 7575
refl 13970
law 13974
subst 13972 1418 2148 13973 13975
= 1 13971
spec 9686 1 9687
spec 7610 272 13978
subst 13977 13970 13961 13979 13975
subst 13963 13970 13964 13976 13980
subst 13963 13964 13322 13969 13981
* 272 2329
= 13983 1273
refl 7626
law 13985
subst 13984 1273 7573 13955 13986
* 13338 1
* 272 1544
= 13988 13989
spec 9686 272 9687
spec 13990 1 13991
subst 13960 7626 13961 13987 13992
subst 13960 13961 13322 13982 13993
refl 13946
law 13995
subst 13959 7625 13322 13994 13996
subst 13949 13950 13451 13958 13997
* 13447 1
+ 13988 1544
= 13999 14000
* 13606 1
* 13377 1
+ 14003 59
= 14002 14004
all 14005
spec 80 7581 1934
spec 14006 272 14007
spec 14001 1 14008
subst 13945 13946 13451 13998 14009
refl 13942
law 14011
subst 13944 13937 13451 14010 14012
+ 1 13939
= 13940 14014
refl 13938
law 14016
subst 14015 55 1 2736 14017
subst 13941 13942 13452 14013 14018
* 13448 1
+ 55 13999
= 14020 14021
spec 5396 13443 5397
spec 14022 1 14023
subst 13936 13938 13452 14019 14024
= 13314 64
subst 14026 11521 13444 13681 13317
subst 13933 13934 13452 14025 14027
refl 13930
law 14029
subst 13932 12107 13452 14028 14030
+ 1 13314
= 13320 14032
= 13311 1
= 13311 5404
= 13310 1
= 13310 70
refl 13304
law 14038
subst 14037 11521 13444 13681 14039
subst 14036 13478 13333 13523 14040
refl 13305
law 14042
subst 14035 13304 13333 14041 14043
subst 14034 13361 13326 13399 14044
+ 13305 12107
refl 14046
law 14047
subst 14033 13305 13326 14045 14048
subst 13321 13930 13697 14031 14049
subst 13321 13697 13329 13929 14050
subst 13321 13329 13298 13696 14051
subst 13313 12107 17 13319 14052
subst 13303 13305 589 13309 14053
mp 13299 13300 14054
intro 14055
mp 13296 1934 14056
intro 14057
gen 14058
mp 13290 1934 14059
intro 14060
dne 14061
mp 13287 1934 14062
intro 14063
gen 14064
mp 542 13282 14065
intro 14066
dne 14067
mp 556 13276 14068
intro 14069
intro 14070
intro 14071
gen 14072
gen 14073
gen 14074
gen 14075
gen 14076
mp 566 13269 14077
intro 14078
+ 7568 17
* 743 14080
+ 117 14081
= 14082 1
* 1 2143
* 1 7041
* 117 117
* 17 14086
* 1 14087
+ 17 7041
+ 5 14089
+ 14088 14090
+ 14085 14091
+ 14084 14092
+ 64 14093
* 5 14080
+ 14095 117
* 14096 638
+ 14097 17
= 1 14098
= 14098 1
+ 14088 14089
+ 14085 14101
+ 14084 14102
+ 64 14103
+ 14104 5
* 5 5227
* 132 132
* 117 14107
* 5 14108
+ 117 2737
+ 14109 14110
+ 7578 14111
+ 14106 14112
+ 4868 14113
+ 14114 17
= 14115 1
+ 14103 5
+ 64 14117
+ 14113 17
+ 4868 14119
+ 4868 1
= 14120 14121
= 14119 1
+ 14102 5
+ 14084 14124
+ 14112 17
+ 14106 14126
+ 14106 1
= 14127 14128
= 14126 1
+ 14101 5
+ 14085 14131
+ 14111 17
+ 7578 14133
+ 7578 1
= 14134 14135
= 14133 1
+ 14089 5
+ 14088 14138
+ 14110 17
+ 14109 14140
+ 14109 1
= 14141 14142
= 14140 1
+ 5 7041
+ 17 14145
+ 117 25
+ 17 118
= 14147 14148
spec 8511 5 8512
spec 14149 7041 14150
+ 7041 5
+ 17 14152
+ 2737 17
+ 117 14154
= 14155 118
+ 2737 1
+ 1 2737
= 14157 14158
spec 15 7041 1934
spec 14159 5 14160
refl 14153
law 14162
subst 14156 14152 14145 14161 14163
+ 14110 1
+ 117 14157
= 14165 14166
spec 8527 7041 8528
spec 14167 5 14168
subst 14144 14153 14146 14164 14169
subst 14144 14146 14090 14151 14170
refl 14139
law 14172
subst 14143 14138 14090 14171 14173
+ 14111 1
+ 14109 14165
= 14175 14176
* 272 272
* 132 14178
* 17 14179
+ 14180 5
+ 14181 1
+ 14180 8
= 14182 14183
all 14184
spec 23 14088 1934
spec 14185 14089 14186
spec 14177 5 14187
subst 14137 14139 14091 14174 14188
refl 14132
law 14190
subst 14136 14131 14091 14189 14191
+ 14112 1
+ 7578 14175
= 14193 14194
* 17 7581
+ 14196 5
+ 14197 1
+ 14196 8
= 14198 14199
all 14200
spec 23 14085 1934
spec 14201 14101 14202
spec 14195 5 14203
subst 14130 14132 14092 14192 14204
refl 14125
law 14206
subst 14129 14124 14092 14205 14207
+ 14113 1
+ 14106 14193
= 14209 14210
* 17 874
+ 14212 5
+ 14213 1
+ 14212 8
= 14214 14215
all 14216
spec 23 14084 1934
spec 14217 14102 14218
spec 14211 5 14219
subst 14123 14125 14093 14208 14220
refl 14118
law 14222
subst 14122 14117 14093 14221 14223
+ 14114 1
+ 4868 14209
= 14225 14226
+ 14152 1
+ 7041 8
= 14228 14229
all 14230
spec 23 64 1934
spec 14231 14103 14232
spec 14227 5 14233
subst 14116 14118 14094 14224 14234
= 14098 42
= 14097 1
+ 14085 17
+ 64 14238
* 14239 5368
+ 7578 117
+ 4868 14241
* 14242 5370
= 14243 1
+ 64 14084
+ 14245 14102
+ 4868 14106
+ 14247 1
+ 4868 14128
= 14248 14249
spec 14231 14084 14232
spec 14250 14102 14251
* 64 5368
* 14238 5368
+ 14253 14254
* 4868 5370
* 14241 5370
+ 14256 14257
= 14258 1
+ 14245 14254
+ 14247 14257
= 14261 14248
= 14257 1
+ 14085 14088
+ 14264 14089
+ 7578 14109
+ 14266 1
+ 7578 14142
= 14267 14268
spec 14201 14088 14202
spec 14269 14089 14270
* 14085 5368
* 17 5368
+ 14272 14273
* 7578 5370
* 117 5370
+ 14275 14276
= 14277 1
+ 14264 14273
+ 14266 14276
= 14280 14267
= 14276 1
+ 13491 7041
* 117 51
+ 14284 2737
= 14285 14158
spec 53 17 1934
refl 14283
law 14288
subst 14286 13491 17 14287 14289
* 117 309
+ 14284 331
= 14291 14292
= 2302 2308
all 14294
spec 74 17 1934
spec 14295 51 14296
spec 14293 117 14297
subst 14282 14283 14089 14290 14298
refl 14279
law 14300
subst 14281 14273 14089 14299 14301
+ 1 14276
= 14277 14303
= 14275 1
* 14085 51
* 14085 117
+ 14306 14307
* 7578 51
* 7578 132
+ 14309 14310
= 14311 1
+ 14085 14307
+ 7578 14310
= 14314 14135
= 14310 1
* 7041 117
* 1 14317
* 2737 132
* 5 14319
= 14320 59
* 2737 1
* 117 1418
= 14322 14323
all 8405
spec 86 17 1934
spec 14325 117 14326
spec 14324 117 14327
refl 14318
law 14329
subst 14321 14317 14087 14328 14330
* 7578 1
* 5 14322
= 14332 14333
spec 85 7041 4893
spec 14334 117 14335
subst 14316 14318 14088 14331 14336
refl 14313
law 14338
subst 14315 14307 14088 14337 14339
+ 1 14310
= 14311 14341
spec 53 14085 1934
refl 14308
law 14344
subst 14342 14306 14085 14343 14345
subst 14312 14313 14264 14340 14346
* 7578 309
+ 14309 14332
= 14348 14349
* 14196 8
* 14196 5
* 14196 1
+ 14352 14353
= 14351 14354
all 14355
spec 74 14085 1934
spec 14356 51 14357
spec 14350 117 14358
subst 14305 14308 14264 14347 14359
refl 14274
law 14361
subst 14304 14272 14264 14360 14362
subst 14278 14279 14265 14302 14363
* 14241 1
+ 14332 331
= 14365 14366
* 14197 1
+ 14353 59
= 14368 14369
all 14370
spec 80 14085 1934
spec 14371 17 14372
spec 14367 5368 14373
subst 14263 14274 14265 14364 14374
subst 14263 14265 14102 14271 14375
refl 14260
law 14377
subst 14262 14254 14102 14376 14378
+ 1 14257
= 14258 14380
= 14256 1
* 64 51
* 64 117
+ 14383 14384
* 4868 51
* 4868 132
+ 14386 14387
= 14388 1
+ 64 14384
+ 4868 14387
= 14391 14121
* 4868 1
* 5 70
= 14393 14394
spec 85 5 4893
spec 14395 117 14396
refl 14390
law 14398
subst 14392 14384 14084 14397 14399
+ 1 14387
= 14388 14401
spec 53 64 1934
refl 14385
law 14404
subst 14402 14383 64 14403 14405
subst 14389 14390 14245 14400 14406
* 4868 309
+ 14386 14393
= 14408 14409
* 7041 8
* 7041 5
* 7041 1
+ 14412 14413
= 14411 14414
all 14415
spec 74 64 1934
spec 14416 51 14417
spec 14410 117 14418
subst 14382 14385 14245 14407 14419
refl 14255
law 14421
subst 14381 14253 14245 14420 14422
subst 14259 14260 14246 14379 14423
* 14242 1
+ 14393 14365
= 14425 14426
* 14152 1
+ 14413 59
= 14428 14429
all 14430
spec 80 64 1934
spec 14431 14238 14432
spec 14427 5368 14433
subst 14244 14255 14246 14424 14434
subst 14244 14246 14104 14252 14435
* 14239 376
* 14242 638
= 14438 14425
refl 14437
law 14440
subst 14439 376 5368 5427 14441
* 1 638
= 14097 14443
= 14096 1
+ 64 14085
+ 14446 17
+ 4868 7578
+ 14448 1
+ 4868 14135
= 14449 14450
spec 14231 14085 14232
spec 14451 17 14452
= 14096 2146
= 14095 1
* 1 14145
* 5 25
+ 4868 59
= 14457 14458
spec 73 5 13541
spec 14459 7041 14460
= 14095 59
= 14080 1
= 14080 42
spec 2149 17 2150
refl 522
law 14466
subst 14464 426 7041 14465 14467
subst 14463 14152 14145 14161 14468
refl 525
law 14470
subst 14462 522 14145 14469 14471
subst 14455 14456 14446 14461 14472
refl 526
law 14474
subst 14454 525 14446 14473 14475
subst 14445 14447 14239 14453 14476
refl 527
law 14478
subst 14444 526 14239 14477 14479
subst 14237 14437 14240 14442 14480
subst 14237 14240 14104 14436 14481
refl 528
law 14483
subst 14236 527 14104 14482 14484
subst 14100 14105 14094 14235 14485
subst 14099 528 14094 14486 14484
+ 14088 14145
+ 14085 14488
+ 14084 14489
+ 64 14490
+ 17 14491
+ 17 2737
+ 14109 14493
+ 7578 14494
+ 14106 14495
+ 4868 14496
+ 117 14497
= 14498 1
+ 17 14490
+ 64 14500
+ 117 14496
+ 4868 14502
= 14503 14121
= 14502 1
+ 17 14489
+ 14084 14506
+ 117 14495
+ 14106 14508
= 14509 14128
= 14508 1
+ 17 14488
+ 14085 14512
+ 117 14494
+ 7578 14514
= 14515 14135
= 14514 1
+ 14088 14146
+ 117 14493
+ 14109 14519
= 14520 14142
refl 14518
law 14522
subst 14521 14146 14090 14151 14523
+ 117 14142
+ 14109 118
= 14525 14526
spec 8511 14088 8512
spec 14527 14145 14528
subst 14517 14518 14091 14524 14529
refl 14513
law 14531
subst 14516 14512 14091 14530 14532
+ 117 14135
+ 7578 118
= 14534 14535
spec 8511 14085 8512
spec 14536 14488 14537
subst 14511 14513 14092 14533 14538
refl 14507
law 14540
subst 14510 14506 14092 14539 14541
+ 117 14128
+ 14106 118
= 14543 14544
spec 8511 14084 8512
spec 14545 14489 14546
subst 14505 14507 14093 14542 14547
refl 14501
law 14549
subst 14504 14500 14093 14548 14550
+ 117 14121
+ 4868 118
= 14552 14553
spec 8511 64 8512
spec 14554 14490 14555
subst 14499 14501 14094 14551 14556
= 14082 118
= 14081 1
+ 1 1048
+ 51 14560
* 14561 14145
+ 5 7584
+ 51 14563
* 14564 14493
= 14565 1
+ 14084 14264
+ 64 14567
+ 14145 14568
+ 14106 14266
+ 4868 14570
+ 14493 14571
= 14572 1
+ 14088 7041
+ 14085 14574
+ 14084 14575
+ 64 14576
+ 5 14577
+ 14109 2737
+ 7578 14579
+ 14106 14580
+ 4868 14581
+ 17 14582
= 14583 1
+ 5 14576
+ 64 14585
+ 17 14581
+ 4868 14587
= 14588 14121
= 14587 1
+ 5 14575
+ 14084 14591
+ 17 14580
+ 14106 14593
= 14594 14128
= 14593 1
+ 5 14574
+ 14085 14597
+ 17 14579
+ 7578 14599
= 14600 14135
+ 17 14142
+ 14109 25
= 14602 14603
spec 13728 14088 13729
spec 14604 7041 14605
refl 14598
law 14607
subst 14601 14597 14488 14606 14608
+ 17 14135
+ 7578 25
= 14610 14611
spec 13728 14085 13729
spec 14612 14574 14613
subst 14596 14598 14489 14609 14614
refl 14592
law 14616
subst 14595 14591 14489 14615 14617
+ 17 14128
+ 14106 25
= 14619 14620
spec 13728 14084 13729
spec 14621 14575 14622
subst 14590 14592 14490 14618 14623
refl 14586
law 14625
subst 14589 14585 14490 14624 14626
+ 17 14121
+ 4868 25
= 14628 14629
spec 13728 64 13729
spec 14630 14576 14631
subst 14584 14586 14491 14627 14632
+ 7041 14568
+ 5 14634
+ 2737 14571
+ 17 14636
= 14637 25
= 14636 1
+ 7041 14567
+ 64 14640
+ 2737 14570
+ 4868 14642
= 14643 14121
= 14642 1
+ 7041 14264
+ 14084 14646
+ 2737 14266
+ 14106 14648
= 14649 14128
= 14648 1
+ 7041 14088
+ 14085 14652
+ 2737 14109
+ 7578 14654
= 14655 14135
spec 14159 14088 14160
refl 14653
law 14658
subst 14656 14652 14574 14657 14659
+ 2737 14135
+ 7578 14157
= 14661 14662
+ 7581 8
+ 7581 1
+ 5 14665
= 14664 14666
all 14667
spec 34 7041 1934
spec 14668 14085 14669
spec 14663 14088 14670
subst 14651 14653 14575 14660 14671
refl 14647
law 14673
subst 14650 14646 14575 14672 14674
+ 2737 14128
+ 14106 14157
= 14676 14677
spec 14668 14084 14669
spec 14678 14264 14679
subst 14645 14647 14576 14675 14680
refl 14641
law 14682
subst 14644 14640 14576 14681 14683
+ 2737 14121
+ 4868 14157
= 14685 14686
spec 14668 64 14669
spec 14687 14567 14688
subst 14639 14641 14577 14684 14689
refl 14635
law 14691
subst 14638 14634 14577 14690 14692
+ 14493 1
+ 17 14157
= 14694 14695
spec 13395 7041 13396
spec 14696 14568 14697
subst 14573 14635 14578 14693 14698
subst 14573 14578 14491 14633 14699
* 51 14145
* 14560 14145
+ 14701 14702
* 51 14493
* 14563 14493
+ 14704 14705
= 14706 1
+ 14145 14702
+ 14493 14705
= 14709 14694
= 14705 1
+ 14084 14088
+ 14446 14712
+ 14106 14109
+ 14448 14714
= 14715 1
+ 14085 14712
+ 64 14717
+ 7578 14714
+ 4868 14719
= 14720 14121
+ 7578 14128
+ 14106 14135
= 14722 14723
+ 14196 1
+ 5 14725
= 14199 14726
all 14727
spec 34 14085 1934
spec 14728 14084 14729
spec 14724 14088 14730
refl 14718
law 14732
subst 14721 14717 14567 14731 14733
spec 14451 14712 14452
subst 14716 14718 14568 14734 14735
* 1048 14145
+ 14456 14737
* 5 14493
* 7584 14493
+ 14739 14740
= 14741 1
+ 14446 14737
+ 14448 14740
= 14744 14449
= 14740 1
* 1048 5
* 1048 7041
+ 14747 14748
* 7584 17
* 7584 2737
+ 14750 14751
= 14752 1
+ 14084 14748
+ 14106 14751
= 14755 14128
= 14751 1
* 117 7041
* 1 14758
* 132 2737
* 5 14760
= 14761 59
= 14760 1
* 426 117
* 7568 132
= 14765 2148
refl 14764
law 14767
subst 14766 426 7041 14465 14768
= 1 14765
* 7568 1
* 132 331
= 14771 14772
spec 7611 17 7612
spec 14773 117 14774
subst 14770 14764 14758 14775 14768
subst 14763 14764 14317 14769 14776
subst 14763 14317 14087 14328 14777
refl 14759
law 14779
subst 14762 14758 14087 14778 14780
spec 8394 7041 8395
subst 14757 14759 14088 14781 14782
refl 14754
law 14784
subst 14756 14748 14088 14783 14785
+ 1 14751
= 14752 14787
= 14750 1
* 1 153
* 5 151
= 14791 59
refl 14790
law 14793
subst 14792 153 2143 2151 14794
spec 8394 5 8395
subst 14789 14790 14084 14795 14796
refl 14749
law 14798
subst 14788 14747 14084 14797 14799
subst 14753 14754 14712 14786 14800
* 7584 25
+ 14750 8392
= 14802 14803
* 7586 8
* 7586 5
* 7586 1
+ 14806 14807
= 14805 14808
all 14809
spec 74 1048 1934
spec 14810 5 14811
spec 14804 7041 14812
subst 14746 14749 14712 14801 14813
refl 14743
law 14815
subst 14745 14737 14712 14814 14816
+ 1 14740
= 14741 14818
refl 14738
law 14820
subst 14819 14456 14446 14461 14821
subst 14742 14743 14713 14817 14822
* 14563 1
+ 59 8392
= 14824 14825
spec 79 1048 13567
spec 14826 14145 14827
subst 14711 14738 14713 14823 14828
subst 14711 14713 14568 14736 14829
refl 14708
law 14831
subst 14710 14702 14568 14830 14832
+ 1 14705
= 14706 14834
= 14704 1
* 51 7041
+ 238 14837
* 51 2737
+ 4425 14839
= 14840 1
+ 5 14837
+ 17 14839
= 14843 25
spec 56 7041 1934
refl 14842
law 14846
subst 14844 14837 7041 14845 14847
+ 1 14839
= 14840 14849
refl 14838
law 14851
subst 14850 238 5 5384 14852
subst 14841 14842 14145 14848 14853
* 51 25
+ 4425 55
= 14855 14856
* 51 8
+ 238 55
= 14858 14859
all 14860
spec 74 51 1934
spec 14861 5 14862
spec 14857 7041 14863
subst 14836 14838 14145 14854 14864
refl 14703
law 14866
subst 14835 14701 14145 14865 14867
subst 14707 14708 14569 14833 14868
* 14564 1
+ 55 14824
= 14870 14871
spec 5396 14560 5397
spec 14872 14145 14873
subst 14566 14703 14569 14869 14874
subst 14566 14569 14491 14700 14875
* 14561 522
* 14564 14080
= 14878 14870
refl 14877
law 14880
subst 14879 522 14145 14469 14881
* 1 14080
= 14081 14883
= 743 1
+ 14560 51
+ 14563 51
= 14887 1
+ 51 1048
+ 1 14889
+ 5 309
+ 51 8
= 14891 14892
spec 34 1 1934
spec 33 51 14894
spec 14893 1048 14895
+ 1048 51
+ 1 14897
+ 7584 51
+ 5 14899
= 14900 8
+ 7584 1
+ 1 7584
= 14902 14903
spec 15 1048 1934
spec 14904 51 14905
refl 14898
law 14907
subst 14901 14897 14889 14906 14908
+ 14563 1
+ 5 14902
= 14910 14911
spec 22 1048 13437
spec 14912 51 14913
subst 14888 14898 14890 14909 14914
subst 14888 14890 14561 14896 14915
s 14560
= 1 14887
+ 14560 0
s 14919
+ 14563 0
s 14921
= 14922 198
add0 14560
law 14924
refl 14920
law 14926
subst 14923 14919 14560 14925 14927
addS 14560 0
law 14929
subst 14888 14920 14917 14928 14930
refl 14886
law 14932
subst 14918 14886 14917 14931 14933
= 743 198
= 645 1
* 5368 1
* 5370 5
= 14938 1
+ 55 331
+ 238 2307
= 14941 1
+ 1 331
+ 5 2307
= 14944 8
refl 14943
law 14946
subst 14945 331 1048 8398 14947
+ 1 2307
= 14941 14949
refl 14940
law 14951
subst 14950 55 1 2736 14952
subst 14942 14943 14560 14948 14953
spec 5391 1 5398
subst 14939 14940 14560 14954 14955
= 645 64
refl 381
law 14958
subst 14957 376 5368 5427 14959
subst 14936 14937 14560 14956 14960
refl 521
law 14962
subst 14935 381 14560 14961 14963
subst 14885 14917 14886 14934 14964
subst 14885 14886 14561 14916 14965
refl 523
law 14967
subst 14884 521 14561 14966 14968
subst 14559 14877 14562 14882 14969
subst 14559 14562 14491 14876 14970
refl 524
law 14972
subst 14558 523 14491 14971 14973
subst 14083 14492 14094 14557 14974
subst 14083 14094 528 14487 14975
gen 14976
gen 14977
gen 14978
gen 14979
mp 533 14079 14980
intro 14981
imp 500 12860
all 14983
imp 14984 89
all 14985
imp 14986 89
imp 209 14987
all 14988
spec 14988 1 1934
mp 97 14990 4577
intro 14991
imp 380 12860
all 14993
imp 14994 89
all 14995
imp 14996 89
imp 456 14997
imp 14988 14998
all 14999
imp 4268 511
all 15001
imp 15002 89
all 15003
imp 15004 89
imp 102 15005
ind 14988
* 6 117
s 15008
* 15009 1
* 258 0
s 15011
= 15010 15012
imp 15013 89
all 15014
imp 15015 89
imp 4268 15016
all 15017
spec 15003 0 1934
mp 15018 15019 4295
intro 15020
intro 15021
mp 15006 15007 15022
spec 12066 5 12067
mp 107 15024 12069
mp 456 15025 1934
mp 209 1934 15026
= 7 638
imp 15028 89
all 15029
imp 15030 89
* 11548 17
s 15032
= 12870 15033
imp 15034 89
all 15035
imp 15036 89
imp 15031 15037
all 15038
imp 15039 89
all 15040
imp 15041 89
* 461 5
= 15043 13064
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
all 15048
= 118 117
imp 15050 89
all 15051
imp 15052 89
* 591 5
= 15054 13075
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
imp 5119 15061
imp 13003 15062
imp 11546 15063
imp 2180 15064
imp 11105 3276
imp 322 15066
all 15067
* 762 5
s 13100
= 15069 15070
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 456 15077
imp 11673 15078
imp 15068 15079
imp 11592 15080
all 15081
= 309 596
imp 15083 89
all 15084
imp 15085 89
imp 441 6149
imp 322 15087
all 15088
* 795 5
* 10815 1
s 15091
= 15090 15092
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
imp 456 15099
imp 452 15100
imp 15089 15101
imp 15086 15102
all 15103
all 15104
spec 477 117 1934
spec 15105 17 15106
spec 15082 17 15107
spec 15065 5 15108
mp 437 15109 1934
mp 448 15110 1934
spec 97 17 1934
mp 15053 15111 15112
mp 817 15113 1934
= 7 640
imp 15115 89
all 15116
imp 15117 89
* 13205 17
s 15119
= 13237 15120
imp 15121 89
all 15122
imp 15123 89
imp 15118 15124
all 15125
imp 15126 89
all 15127
imp 15128 89
= 7 866
imp 15130 89
all 15131
imp 15132 89
* 11817 1
* 11848 17
s 15135
= 15134 15136
imp 15137 89
all 15138
imp 15139 89
imp 15133 15140
all 15141
imp 15142 89
all 15143
imp 15144 89
* 132 15120
+ 15146 17
* 13205 15147
s 15148
= 13237 15149
imp 15150 89
all 15151
imp 15152 89
imp 15118 15153
all 15154
* 17 13064
+ 15156 1
spec 15143 15157 1934
* 795 1
= 15159 5
imp 15160 89
all 15161
imp 15162 89
s 13314
* 12919 15164
* 117 15164
+ 15166 5
* 11548 15167
s 15168
= 1 15149
* 13205 1
s 15171
* 132 15172
+ 15173 1
* 13205 15174
s 15175
* 13207 15172
= 15176 15177
* 11848 1
s 15179
* 5 15180
+ 15181 1
* 11848 15182
s 15183
* 11848 5
s 15185
* 15186 15180
= 15184 15187
all 15188
spec 488 11548 1934
spec 15189 117 15190
spec 15178 5 15191
refl 15169
law 15193
subst 15170 15169 15165 15192 15194
imp 1787 89
* 13207 15120
= 13237 15197
imp 15198 89
all 15199
imp 15200 89
* 11848 272
s 15202
= 15159 15203
imp 15204 89
all 15205
imp 15206 89
* 15203 5
= 15159 15208
imp 15209 89
all 15210
imp 15211 89
imp 15207 15212
= 13157 17
imp 15214 89
all 15215
imp 15216 89
= 13157 69
imp 15218 89
all 15219
imp 15220 89
imp 15217 15221
all 15222
* 198 589
s 15224
spec 342 15225 1934
spec 15223 12919 15226
spec 15213 15164 15227
= 15134 15203
imp 15229 89
all 15230
imp 15231 89
imp 13234 15232
spec 15233 1 1934
spec 214 132 12811
spec 345 1 1934
spec 344 132 15236
mp 15118 15237 1934
mp 6118 15235 15238
mp 15196 15239 1934
mp 4551 15234 15240
mp 13241 15228 15241
mp 15201 1934 15242
intro 15243
* 11848 117
s 15245
* 15203 15246
= 15134 15247
imp 15248 89
all 15249
imp 15250 89
subst 1868 1 132 1934 2067
* 866 767
s 15253
* 15254 1
= 15255 5
imp 15256 89
all 15257
imp 15258 89
* 15164 12919
= 1 15197
* 13207 1
* 1 13207
= 15262 15263
spec 66 12919 1934
spec 15264 15164 15265
refl 15165
law 15267
subst 15261 15165 15260 15266 15268
* 10785 1
= 15270 15120
imp 15271 89
all 15272
imp 15273 89
= 15255 15246
imp 15275 89
all 15276
imp 15277 89
* 15246 5
= 15255 15279
imp 15280 89
all 15281
imp 15282 89
imp 15278 15283
* 1286 800
s 15285
* 15286 1
= 15287 17
imp 15288 89
all 15289
imp 15290 89
= 15287 69
imp 15292 89
all 15293
imp 15294 89
imp 15291 15295
all 15296
spec 342 10756 1934
spec 15297 15164 15298
spec 15284 12919 15299
* 10756 17
= 15301 15164
spec 15272 17 1934
mp 15302 15303 1934
intro 15304
mp 15274 15300 15305
subst 15259 15260 15165 15269 15306
subst 15251 132 1 15252 15307
mp 15201 1934 15308
intro 15309
mp 15196 15244 15310
intro 15311
dne 15312
subst 15163 15165 15169 15195 15313
intro 15314
gen 15315
mp 15155 15158 15316
intro 15317
mp 15145 1934 15318
intro 15319
gen 15320
mp 15046 1934 15321
intro 15322
dne 15323
mp 15129 1934 15324
intro 15325
gen 15326
mp 15049 15114 15327
intro 15328
dne 15329
mp 15042 1934 15330
intro 15331
gen 15332
mp 14986 15027 15333
intro 15334
dne 15335
intro 15336
intro 15337
gen 15338
mp 15000 15023 15339
mp 14989 14992 15340
intro 15341
intro 15342
gen 15343
gen 15344
mp 520 14982 15345
intro 15346
* 17 5189
+ 15348 5
* 117 15349
s 15350
= 15351 1
* 17 17
* 5 15353
* 1 15354
+ 1369 4868
+ 15355 15356
+ 51 15357
s 426
* 15359 5189
= 1 15360
= 15360 1
+ 51 4868
+ 51 1369
* 15363 15364
+ 51 7041
* 15366 5223
= 15367 1
+ 15355 4868
+ 15364 15369
* 5 14087
+ 15371 7041
+ 5223 15372
= 15373 1
+ 1369 15369
+ 51 15375
+ 2143 15372
+ 51 15377
= 15378 309
+ 15371 1
+ 2143 15380
+ 2143 1
+ 15371 15382
= 15381 15383
+ 5227 8
+ 5 5228
= 15385 15386
all 15387
spec 34 1369 1934
spec 15388 15355 15389
spec 15384 4868 15390
refl 15376
law 15392
subst 15379 15375 15357 15391 15393
+ 5223 1
+ 51 15382
= 15395 15396
+ 5392 1
= 15398 14892
all 15399
spec 23 51 1934
spec 15400 1369 15401
spec 15397 15369 15402
subst 15374 15376 15358 15394 15403
* 51 15364
* 4868 15364
+ 15405 15406
* 51 5223
* 7041 5223
+ 15408 15409
= 15410 1
+ 15364 15406
+ 5223 15409
= 15413 15395
= 15409 1
+ 4868 15355
+ 7041 1
+ 1 7041
= 15417 15418
spec 15 4868 1934
spec 15419 15355 15420
* 4868 1369
+ 14386 15422
* 7041 51
* 7041 2143
+ 15424 15425
= 15426 1
+ 4868 15422
+ 7041 15425
= 15429 15417
= 15425 1
* 1 15353
* 5 15432
* 5 14086
* 17 15434
= 15435 1
* 64 15353
spec 14395 15353 14396
* 59 15353
* 69 14086
* 1 14086
= 15440 15441
= 70 1369
spec 66 5 1934
spec 15443 1 15444
refl 15439
law 15446
subst 15442 59 64 15445 15447
= 1 15440
spec 7596 1 7597
spec 84 15353 15450
subst 15449 15439 15433 15451 15447
subst 15436 15439 15437 15448 15452
subst 15436 15437 15355 15438 15453
* 17 1369
* 5 15455
* 117 2143
* 17 15457
= 15458 70
= 15457 1
* 1369 17
* 2143 1
* 5 331
= 15462 15463
spec 85 17 4893
spec 15464 17 15465
* 70 17
* 153 117
= 15468 1048
= 331 1048
spec 66 17 1934
spec 15470 1 15471
refl 15467
law 15473
subst 15469 70 1369 15472 15474
= 1 15468
spec 14325 1 14326
spec 7595 17 15477
subst 15476 15467 15455 15478 15474
subst 15460 15467 15461 15475 15479
subst 15460 15461 15432 15466 15480
refl 15456
law 15482
subst 15459 15455 15432 15481 15483
* 17 331
= 14413 15485
spec 7596 17 7597
spec 15486 1369 15487
subst 15431 15456 15433 15484 15488
subst 15431 15433 15355 15454 15489
refl 15428
law 15491
subst 15430 15422 15355 15490 15492
+ 1 15425
= 15426 15494
spec 53 4868 1934
refl 15423
law 15497
subst 15495 14386 4868 15496 15498
subst 15427 15428 15416 15493 15499
* 7041 309
+ 15424 14413
= 15501 15502
* 2737 8
+ 7580 14322
= 15504 15505
all 15506
spec 74 4868 1934
spec 15507 51 15508
spec 15503 1369 15509
subst 15415 15423 15416 15500 15510
subst 15415 15416 15369 15421 15511
refl 15412
law 15513
subst 15414 15406 15369 15512 15514
+ 1 15409
= 15410 15516
= 15408 1
* 51 51
* 51 1369
+ 15519 15520
* 51 2143
+ 15519 15522
= 15523 1
+ 51 15520
+ 51 15522
= 15526 309
spec 56 1369 1934
refl 15525
law 15529
subst 15527 15520 1369 15528 15530
+ 1 15522
= 15523 15532
spec 56 51 1934
refl 15521
law 15535
subst 15533 15519 51 15534 15536
subst 15524 15525 15364 15531 15537
* 51 309
+ 15519 55
= 15539 15540
spec 14861 51 14862
spec 15541 1369 15542
subst 15518 15521 15364 15538 15543
refl 15407
law 15545
subst 15517 15405 15364 15544 15546
subst 15411 15412 15370 15515 15547
* 15366 1
+ 55 14413
= 15549 15550
spec 5396 4868 5397
spec 15551 15364 15552
subst 15368 15407 15370 15548 15553
subst 15368 15370 15358 15404 15554
* 15363 479
* 15366 5189
= 15557 15549
= 5189 1
+ 1369 51
+ 1 2143
= 15382 15561
spec 15 1369 1934
spec 15562 51 15563
s 1369
= 1 5226
= 5226 1
+ 1369 0
s 15568
= 5244 198
add0 1369
law 15571
refl 15569
law 15573
subst 15570 15568 1369 15572 15574
addS 1369 0
law 15576
subst 15567 15569 15565 15575 15577
refl 15560
law 15579
subst 15566 15560 15565 15578 15580
= 5189 198
refl 479
law 15583
subst 15582 70 1369 15472 15584
subst 15559 15565 15560 15581 15585
subst 15559 15560 15364 15564 15586
refl 15556
law 15588
subst 15558 479 15364 15587 15589
* 1 5189
= 15360 15591
= 15359 1
+ 4868 51
spec 15419 51 15420
s 4868
+ 7041 51
= 1 15597
= 15597 1
+ 4868 0
s 15600
+ 7041 0
s 15602
= 15603 198
add0 4868
law 15605
refl 15601
law 15607
subst 15604 15600 4868 15606 15608
addS 4868 0
law 15610
subst 15599 15601 15596 15609 15611
refl 15594
law 15613
subst 15598 15594 15596 15612 15614
= 15359 198
spec 15470 5 15471
refl 484
law 15618
subst 15616 69 4868 15617 15619
subst 15593 15596 15594 15615 15620
subst 15593 15594 15363 15595 15621
refl 485
law 15623
subst 15592 484 15363 15622 15624
subst 15362 15556 15365 15590 15625
subst 15362 15365 15358 15555 15626
subst 15361 485 15358 15627 15624
+ 15357 51
+ 2143 7041
+ 15371 15630
+ 15631 51
= 15632 1
+ 51 15356
+ 15355 15634
+ 15371 309
+ 51 15380
= 15636 15637
* 17 14108
+ 15639 8
+ 15639 1
+ 5 15641
= 15640 15642
all 15643
spec 34 15355 1934
spec 15644 51 15645
spec 15638 15356 15646
+ 15356 51
+ 15355 15648
+ 15630 51
+ 15371 15650
= 15651 15380
= 15650 1
+ 1369 15363
+ 2143 309
= 15655 15396
spec 15388 51 15389
spec 15656 4868 15657
+ 1369 15594
+ 2143 15597
= 15660 15382
refl 15659
law 15662
subst 15661 15594 15363 15595 15663
+ 15630 1
+ 2143 15417
= 15665 15666
+ 5227 5
+ 15668 1
= 15669 15385
all 15670
spec 23 1369 1934
spec 15671 4868 15672
spec 15667 51 15673
subst 15653 15659 15654 15664 15674
subst 15653 15654 15634 15658 15675
refl 15649
law 15677
subst 15652 15648 15634 15676 15678
+ 15631 1
+ 15371 15665
= 15680 15681
+ 15639 5
+ 15683 1
= 15684 15640
all 15685
spec 23 15355 1934
spec 15686 15356 15687
spec 15682 51 15688
subst 15633 15649 15635 15679 15689
subst 15633 15635 15358 15647 15690
s 15357
= 1 15632
+ 15357 0
s 15694
+ 15631 0
s 15696
= 15697 198
add0 15357
law 15699
refl 15695
law 15701
subst 15698 15694 15357 15700 15702
addS 15357 0
law 15704
subst 15633 15695 15692 15703 15705
refl 15629
law 15707
subst 15693 15629 15692 15706 15708
= 15351 198
= 15350 1
* 1 4868
+ 15712 5
+ 1 15713
* 17 15714
* 5 7041
+ 15716 17
+ 5 15717
* 117 15718
= 15719 1
* 17 15713
+ 70 15721
* 117 15717
+ 153 15723
= 15724 1
+ 1369 15721
+ 2143 15723
= 15727 15382
= 15723 1
* 17 15712
+ 15730 69
* 117 15716
+ 15732 426
= 15733 1
+ 15355 69
+ 15371 426
= 15736 15380
refl 15735
law 15738
subst 15737 69 4868 15617 15739
+ 1 426
= 15733 15741
= 15732 1
* 17 4868
* 1 15744
* 5 14758
= 15746 59
= 14758 1
* 4868 17
spec 15486 17 15487
* 69 17
= 14764 1048
refl 15751
law 15753
subst 15752 69 4868 15617 15754
= 1 14764
* 117 70
= 1225 15757
spec 14325 5 14326
spec 15758 17 15759
subst 15756 15751 15744 15760 15754
subst 15748 15751 15749 15755 15761
subst 15748 15749 15354 15750 15762
refl 15745
law 15764
subst 15747 15744 15354 15763 15765
* 1369 4868
spec 15464 4868 15465
* 70 4868
* 153 7041
= 15770 14085
refl 15769
law 15772
subst 15771 70 1369 15472 15773
= 1 15770
spec 7595 4868 15477
subst 15775 15769 15730 15776 15773
subst 15743 15769 15767 15774 15777
subst 15743 15767 15745 15768 15778
subst 15743 15745 15355 15766 15779
refl 15731
law 15781
subst 15742 15730 15355 15780 15782
subst 15734 15735 15369 15740 15783
+ 15716 1
* 117 15785
+ 15732 331
= 15786 15787
spec 14295 15712 14296
spec 15788 5 15789
subst 15729 15731 15369 15784 15790
refl 15726
law 15792
subst 15728 15721 15369 15791 15793
+ 1 15723
= 15724 15795
refl 15722
law 15797
subst 15796 70 1369 15472 15798
subst 15725 15726 15375 15794 15799
spec 14295 1 14296
spec 13504 15713 15801
subst 15720 15722 15375 15800 15802
subst 15720 15375 15357 15391 15803
= 15350 331
= 15349 1
+ 15713 1
+ 15717 5
= 15808 1
+ 15712 13
+ 15716 8
+ 5 15785
= 15811 15812
* 17 2737
+ 15814 8
+ 15814 1
+ 5 15816
= 15815 15817
all 15818
spec 34 15712 1934
spec 15819 1 15820
spec 15813 5 15821
+ 15712 8
+ 15716 18
= 15824 15785
refl 15823
law 15826
subst 15825 8 13 13686 15827
+ 15717 1
+ 15716 25
= 15829 15830
+ 15814 5
+ 15832 1
= 15833 15815
all 15834
spec 23 15712 1934
spec 15835 5 15836
spec 15831 1 15837
subst 15809 15823 15810 15828 15838
subst 15809 15810 15714 15822 15839
= 15349 13
= 15348 1
* 5 15364
* 17 5223
= 15844 1
+ 5 15712
spec 12833 15712 12834
* 5 1369
+ 13488 15848
* 17 2143
+ 13491 15850
= 15851 1
+ 5 15848
+ 17 15850
= 15854 25
= 15850 1
* 64 17
spec 14395 17 14396
* 59 17
* 69 117
= 15860 1048
refl 15859
law 15862
subst 15861 59 64 15445 15863
= 1 15860
spec 84 17 15450
subst 15865 15859 15848 15866 15863
subst 15856 15859 15857 15864 15867
subst 15856 15857 15712 15858 15868
refl 15853
law 15870
subst 15855 15848 15712 15869 15871
+ 1 15850
= 15851 15873
refl 15849
law 15875
subst 15874 13488 5 8193 15876
subst 15852 15853 15846 15872 15877
spec 13520 1369 13521
subst 15845 15849 15846 15878 15879
subst 15845 15846 15713 15847 15880
= 15348 70
refl 480
law 15883
subst 15882 479 15364 15587 15884
subst 15842 15843 15713 15881 15885
refl 481
law 15887
subst 15841 480 15713 15886 15888
subst 15806 15807 15714 15840 15889
refl 482
law 15891
subst 15805 481 15714 15890 15892
subst 15711 15715 15357 15804 15893
refl 483
law 15895
subst 15710 482 15357 15894 15896
subst 15352 15692 15629 15709 15897
subst 15352 15629 15358 15691 15898
subst 15352 15358 485 15628 15899
gen 15900
gen 15901
gen 15902
mp 489 15347 15903
intro 15904
* 10138 5
* 10756 1
s 15907
= 15906 15908
imp 15909 89
all 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
= 58 272
imp 15916 89
all 15917
spec 11545 198 1934
spec 313 1 1934
mp 313 15919 15920
= 118 132
imp 15922 89
all 15923
imp 15924 89
imp 712 191
imp 11400 15926
spec 4284 17 4285
spec 15927 117 15928
+ 198 5
= 15930 17
spec 498 5 1934
+ 6 17
= 15933 1
+ 51 13
+ 173 5
= 1 15936
= 15936 1
+ 8452 5
= 15939 1
+ 51 18
= 15941 309
refl 14892
law 15943
subst 15942 8 13 13686 15944
+ 8452 1
+ 51 25
= 15946 15947
spec 15400 5 15401
spec 15948 1 15949
subst 15940 14892 15935 15945 15950
= 15936 13
= 173 1
spec 12833 51 12834
= 1 8479
= 8479 1
= 8483 198
add0 5
law 15958
refl 4457
law 15960
subst 15957 4456 5 15959 15961
addS 5 0
law 15963
subst 15956 4457 6 15962 15964
refl 4451
law 15966
subst 15955 4451 6 15965 15967
subst 15953 4451 5392 15954 15968
refl 7
law 15970
subst 15952 6 5392 15969 15971
subst 15938 15398 15935 15951 15972
subst 15937 7 15935 15973 15971
+ 309 5
spec 15400 1 15401
spec 15399 5 15976
= 15933 42
refl 15930
law 15979
subst 15978 198 309 4477 15980
subst 15934 15975 15935 15977 15981
subst 15934 15935 7 15974 15982
subst 15934 7 17 1934 15983
mp 15931 15932 15984
intro 15985
mp 500 15929 15986
mp 15925 15987 1934
mp 5119 15921 15988
* 11695 5
s 15270
= 15990 15991
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
all 15996
imp 15997 89
* 10138 1
* 10137 10137
* 10137 16000
s 16001
= 15999 16002
imp 16003 89
all 16004
= 309 10137
imp 16006 89
all 16007
imp 16008 89
spec 424 457 1934
= 309 645
imp 16011 89
all 16012
imp 16013 89
imp 322 16014
imp 13011 16015
spec 329 173 1934
spec 16016 272 16017
mp 13007 16018 13042
mp 11592 16019 1934
mp 16009 16010 16020
* 640 767
s 16022
* 16023 5
s 15255
= 16024 16025
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
* 638 11694
* 5149 16033
+ 16034 5
* 11695 16035
= 16036 15991
imp 16037 89
all 16038
imp 16039 89
* 376 10137
* 5188 16041
+ 16042 1
spec 16030 16043 1934
* 10138 16043
* 10756 16042
s 16046
= 16045 16047
spec 16038 16042 1934
= 16036 1
* 10138 16042
+ 16051 15999
* 11695 16034
+ 16053 15990
= 16054 1
+ 16051 16002
* 11694 11694
* 11694 16057
s 16058
+ 16053 16059
= 16060 1
* 590 16042
s 16062
+ 16051 16063
* 10694 16034
s 16065
+ 16053 16066
= 16067 1
+ 10138 590
* 16069 16042
s 16070
+ 11695 10694
* 16072 16034
s 16073
* 1 16034
s 16075
= 16074 16076
= 1 10785
= 10785 1
+ 376 173
* 16080 589
s 16081
+ 638 376
* 16083 596
s 16084
= 16085 1
+ 10137 590
s 16087
= 1 16072
+ 11695 1
+ 11694 1
s 16091
= 16090 16092
spec 11 10137 1934
spec 16093 590 16094
refl 16069
law 16096
subst 16089 16069 16088 16095 16097
= 16085 198
* 16083 1
+ 648 381
= 16100 16101
+ 640 5
* 16103 1
+ 12291 59
= 16104 16105
all 16106
spec 80 376 1934
spec 16107 173 16108
spec 16102 589 16109
refl 16082
law 16111
subst 16099 16081 16087 16110 16112
subst 16086 16088 16069 16098 16113
s 4883
= 10785 16115
+ 376 17
s 16117
= 1 16083
addS 376 17
law 16120
refl 16080
law 16122
subst 16119 16080 16118 16121 16123
= 640 198
+ 638 117
= 1 16126
refl 16117
law 16128
subst 16127 16117 132 1934 16129
refl 638
law 16131
subst 16125 132 16117 16130 16132
subst 13657 16118 16080 16124 16133
refl 10756
law 16135
subst 16116 638 16080 16134 16136
subst 16079 16082 16069 16114 16137
subst 16078 10756 16069 16138 16136
refl 16071
law 16140
subst 16077 16069 10756 16139 16141
+ 16051 16062
s 16143
+ 16053 16065
s 16145
= 16146 198
= 1 16073
* 16072 1
* 11695 1
* 10694 1
+ 16150 16151
= 16149 16152
+ 16023 5
* 16154 1
* 16023 1
+ 16156 59
= 16155 16157
all 16158
spec 80 10138 1934
spec 16159 590 16160
spec 16153 16042 16161
refl 16070
law 16163
subst 16148 16070 16143 16162 16164
refl 16144
law 16166
subst 16147 16143 16070 16165 16167
addS 16051 16062
law 16169
subst 16068 16144 16071 16168 16170
subst 16068 16071 16047 16142 16171
+ 16053 198
= 16060 16173
= 1 16065
= 16065 1
* 173 5188
* 589 16041
* 16177 16178
* 596 16033
* 1 16180
= 16181 16058
* 376 5149
= 1 16183
= 16183 1
* 173 5
* 376 16186
* 376 17
* 638 16188
= 16189 648
refl 16187
law 16191
subst 16190 16186 589 1934 16192
+ 15716 2143
+ 4868 16194
+ 5 16195
= 1 16189
= 16189 1
+ 5 4868
* 5368 16199
* 5370 14089
= 16201 1
+ 16199 16194
+ 14089 1
+ 17 15417
= 16204 16205
spec 13395 4868 13396
spec 16206 16194 16207
* 51 16199
* 117 16199
+ 16209 16210
* 51 14089
* 132 14089
+ 16212 16213
= 16214 1
+ 16199 16210
+ 14089 16213
= 16217 16204
= 16213 1
+ 2143 15716
spec 5230 15716 5231
* 117 4868
+ 153 16222
* 132 7041
+ 151 16224
= 16225 1
+ 2143 16222
+ 5227 16224
= 16228 5228
= 16224 1
* 5 426
* 17 7568
= 16232 70
refl 16231
law 16234
subst 16233 426 7041 14465 16235
* 2143 17
spec 7592 17 7598
* 153 17
* 151 117
= 16240 1048
refl 16239
law 16242
subst 16241 153 2143 2151 16243
= 1 16240
spec 7607 17 7613
subst 16245 16239 16222 16246 16243
subst 16230 16239 16237 16244 16247
subst 16230 16237 16231 16238 16248
subst 16230 16231 15716 16236 16249
refl 16227
law 16251
subst 16229 16222 15716 16250 16252
+ 1 16224
= 16225 16254
refl 16223
law 16256
subst 16255 153 2143 2151 16257
subst 16226 16227 16220 16253 16258
* 132 25
+ 151 1418
= 16260 16261
* 272 8
+ 2310 1273
= 16263 16264
all 16265
spec 74 117 1934
spec 16266 5 16267
spec 16262 4868 16268
subst 16219 16223 16220 16259 16269
subst 16219 16220 16194 16221 16270
refl 16216
law 16272
subst 16218 16210 16194 16271 16273
+ 1 16213
= 16214 16275
= 16212 1
* 51 4868
+ 238 16278
+ 4425 14837
= 16280 1
+ 5 16278
+ 17 14837
= 16283 25
spec 56 4868 1934
refl 16282
law 16286
subst 16284 16278 4868 16285 16287
+ 1 14837
= 16280 16289
refl 16279
law 16291
subst 16290 238 5 5384 16292
subst 16281 16282 16199 16288 16293
spec 14857 4868 14863
subst 16277 16279 16199 16294 16295
refl 16211
law 16297
subst 16276 16209 16199 16296 16298
subst 16215 16216 16203 16274 16299
spec 5391 16199 5398
subst 16202 16211 16203 16300 16301
subst 16202 16203 16196 16208 16302
* 5368 16186
* 5370 16188
= 16305 5389
= 16188 1
* 8452 5
* 5368 17
= 16309 1
+ 238 69
+ 4425 426
= 16312 1
+ 5 69
+ 17 426
= 16315 25
refl 16314
law 16317
subst 16316 69 4868 15617 16318
= 16312 15741
refl 16311
law 16321
subst 16320 238 5 5384 16322
subst 16313 16314 16199 16319 16323
= 14937 14940
spec 5396 17 5397
spec 16325 5 16326
subst 16310 16311 16199 16324 16327
= 16188 1369
refl 16186
law 16330
subst 16329 173 8452 8494 16331
subst 16307 16308 16199 16328 16332
refl 16304
law 16334
subst 16306 16186 16199 16333 16335
* 1 16188
= 16189 16337
subst 16338 376 5368 5427 16192
subst 16198 16304 16200 16336 16339
subst 16198 16200 16196 16303 16340
subst 16197 16187 16196 16341 16192
* 8452 5365
+ 17 5227
* 5368 16344
= 16345 1
+ 4868 15716
+ 5365 16347
+ 7041 15814
+ 16344 16349
= 16350 1
+ 2143 16347
+ 5 16352
+ 5227 16349
+ 17 16354
= 16355 25
= 16354 1
+ 4868 16220
+ 5227 15814
+ 7041 16359
= 16360 15417
refl 16358
law 16362
subst 16361 16220 16194 16221 16363
+ 5227 15417
+ 7041 5228
= 16365 16366
+ 874 8
+ 874 1
+ 5 16369
= 16368 16370
all 16371
spec 34 2143 1934
spec 16372 4868 16373
spec 16367 15716 16374
subst 16357 16358 16195 16364 16375
refl 16353
law 16377
subst 16356 16352 16195 16376 16378
+ 16344 1
+ 17 5228
= 16380 16381
spec 13395 2143 13396
spec 16382 16347 16383
subst 16351 16353 16196 16379 16384
* 51 5365
* 17 5365
+ 16386 16387
* 51 16344
* 117 16344
+ 16389 16390
= 16391 1
+ 5365 16387
+ 16344 16390
= 16394 16380
= 16390 1
+ 69 15850
* 117 5227
+ 426 16398
= 16399 1
+ 4868 15850
+ 7041 16398
= 16402 15417
= 16398 1
* 4868 117
spec 15486 117 15487
* 426 132
= 16407 2148
refl 15860
law 16409
subst 16408 69 4868 15617 16410
= 1 16407
spec 15758 117 15759
subst 16412 15860 15850 16413 16410
subst 16404 15860 16405 16411 16414
subst 16404 16405 15716 16406 16415
refl 16401
law 16417
subst 16403 15850 15716 16416 16418
+ 1 16398
= 16399 16420
refl 16397
law 16422
subst 16421 69 4868 15617 16423
subst 16400 16401 16347 16419 16424
* 117 25
+ 426 331
= 16426 16427
spec 14295 5 14296
spec 16428 2143 16429
subst 16396 16397 16347 16425 16430
refl 16393
law 16432
subst 16395 16387 16347 16431 16433
+ 1 16390
= 16391 16435
= 16389 1
+ 238 15522
* 51 5227
+ 4425 16439
= 16440 1
+ 5 15522
+ 17 16439
= 16443 25
spec 56 2143 1934
refl 16442
law 16446
subst 16444 15522 2143 16445 16447
+ 1 16439
= 16440 16449
refl 16438
law 16451
subst 16450 238 5 5384 16452
subst 16441 16442 5365 16448 16453
spec 14857 2143 14863
subst 16437 16438 5365 16454 16455
refl 16388
law 16457
subst 16436 16386 5365 16456 16458
subst 16392 16393 16348 16434 16459
spec 16325 5365 16326
subst 16346 16388 16348 16460 16461
subst 16346 16348 16196 16385 16462
* 8452 5188
* 5368 5149
= 16465 14937
refl 16464
law 16467
subst 16466 5188 5365 5431 16468
* 1 5149
= 16183 16470
refl 16177
law 16472
subst 16471 173 8452 8494 16473
subst 16185 16464 16343 16469 16474
subst 16185 16343 16196 16463 16475
subst 16185 16196 16187 16342 16476
subst 16185 16187 10137 16193 16477
subst 16184 16177 10137 16478 16473
* 11694 1
= 16480 16058
= 1 16180
= 16180 1
* 589 376
* 16484 10137
* 596 638
* 16486 11694
* 1 11694
= 16487 16488
spec 4884 376 4885
refl 16485
law 16491
subst 16489 16484 10137 16490 16492
= 1 16487
* 16486 1
* 596 648
= 16495 16496
spec 4912 376 4913
spec 16497 10137 16498
subst 16494 16485 16178 16499 16492
subst 16483 16485 16000 16493 16500
refl 16178
law 16502
subst 16482 16178 16000 16501 16503
refl 16001
law 16505
subst 16481 16000 16178 16504 16506
subst 16182 10137 16177 16479 16507
* 5149 1
* 10694 16509
* 16183 2876
= 16510 16511
* 10740 59
* 645 3104
= 16513 16514
all 16515
* 9076 59
* 1021 70
= 16517 16518
all 16519
all 16520
spec 432 173 1934
spec 16521 589 16522
spec 16516 5188 16523
spec 16512 16041 16524
subst 16176 16179 16001 16508 16525
refl 16062
law 16527
subst 16175 16062 16001 16526 16528
refl 16056
law 16530
subst 16174 16001 16062 16529 16531
subst 16061 16064 16047 16172 16532
+ 16053 1
= 16054 16534
refl 16052
law 16536
subst 16535 15999 16002 1934 16537
subst 16055 16056 16047 16533 16538
+ 16034 1
* 11695 16540
+ 16053 16150
= 16541 16542
* 16023 8
+ 16024 16156
= 16544 16545
all 16546
spec 74 10138 1934
spec 16547 16042 16548
spec 16543 1 16549
subst 16050 16052 16047 16539 16550
mp 16048 16049 16551
intro 16552
mp 16040 16044 16553
intro 16554
mp 16032 1934 16555
intro 16556
gen 16557
mp 16005 16021 16558
intro 16559
dne 16560
mp 15998 1934 16561
intro 16562
gen 16563
mp 15918 15989 16564
intro 16565
dne 16566
mp 15915 1934 16567
intro 16568
gen 16569
mp 455 1934 16570
intro 16571
dne 16572
intro 16573
intro 16574
intro 16575
intro 16576
gen 16577
gen 16578
gen 16579
gen 16580
mp 478 15905 16581
intro 16582
* 7568 69
= 16584 1
* 117 83
* 117 69
* 132 16587
= 16588 1
* 117 14394
* 151 153
= 1 16591
spec 7607 70 7613
refl 428
law 16594
subst 16592 428 16590 16593 16595
= 16588 1418
= 16587 1
* 17 153
= 1 16599
= 16599 1
= 16599 70
refl 14394
law 16603
subst 16602 70 1369 15472 16604
subst 16601 15848 15712 15869 16605
subst 16600 14394 15712 16606 16604
* 17 64
= 16222 1
* 1 69
= 16231 59
refl 16610
law 16612
subst 16611 69 4868 15617 16613
* 1369 5
spec 15464 5 15465
* 70 5
= 16239 1369
refl 16617
law 16619
subst 16618 70 1369 15472 16620
= 1 16239
spec 7595 5 15477
subst 16622 16617 16608 16623 16620
subst 16609 16617 16615 16621 16624
subst 16609 16615 16610 16616 16625
subst 16609 16610 15712 16614 16626
= 16587 331
refl 83
law 16629
subst 16628 59 64 15445 16630
subst 16598 16608 15712 16627 16631
subst 16598 15712 14394 16607 16632
refl 16586
law 16634
subst 16597 83 14394 16633 16635
subst 16589 16590 428 16596 16636
spec 14773 59 14774
subst 16585 16586 428 16637 16638
gen 16639
gen 16640
gen 16641
gen 16642
mp 433 16583 16643
intro 16644
spec 415 1 1934
mp 322 16646 1934
* 173 1
* 17 15353
s 16649
= 16648 16650
imp 16651 89
all 16652
imp 16653 89
s 59
* 6 16655
= 16656 419
spec 16652 16655 1934
s 64
* 198 16659
* 1 1
* 1 16661
s 16662
= 16660 16663
subst 1624 5 198 1934 6475
* 6 5
s 16666
* 10373 16667
= 16668 1
+ 16661 16662
+ 16661 16670
+ 16661 16671
+ 1 16672
+ 1 16673
+ 1 16674
+ 51 16675
+ 51 16676
* 198 198
* 198 16678
s 16679
* 6 6
* 6 16681
s 16682
= 1 16683
= 16683 1
+ 16676 51
+ 417 418
+ 417 16687
+ 417 16688
+ 5 16689
+ 5 16690
+ 5 16691
+ 51 16692
+ 16693 51
= 16694 1
+ 16675 51
+ 51 16696
+ 16692 51
+ 51 16698
= 16699 309
= 16698 1
+ 51 16674
+ 1 16702
spec 14893 16674 14895
+ 16674 51
+ 1 16705
+ 16691 51
+ 5 16707
= 16708 8
= 16707 1
+ 51 16673
+ 1 16711
spec 14893 16673 14895
+ 16673 51
+ 1 16714
+ 16690 51
+ 5 16716
= 16717 8
= 16716 1
+ 51 16672
+ 1 16720
spec 14893 16672 14895
+ 16672 51
+ 1 16723
+ 16689 51
+ 5 16725
= 16726 8
= 16725 1
+ 51 16671
+ 16661 16729
+ 417 309
+ 417 1
+ 51 16732
= 16731 16733
+ 15353 8
+ 15353 1
+ 5 16736
= 16735 16737
all 16738
spec 34 16661 1934
spec 16739 51 16740
spec 16734 16671 16741
+ 16671 51
+ 16661 16743
+ 16688 51
+ 417 16745
= 16746 16732
= 16745 1
+ 51 16670
+ 16661 16749
spec 16734 16670 16741
+ 16670 51
+ 16661 16752
+ 16687 51
+ 417 16754
= 16755 16732
= 16754 1
+ 51 16662
+ 16661 16758
spec 16734 16662 16741
+ 16662 51
+ 16661 16761
+ 418 51
+ 417 16763
= 16764 16732
+ 418 1
+ 1 418
= 16766 16767
spec 15 16662 1934
spec 16768 51 16769
refl 16762
law 16771
subst 16765 16761 16758 16770 16772
+ 16687 1
+ 417 16766
= 16774 16775
+ 15353 5
+ 16777 1
= 16778 16735
all 16779
spec 23 16661 1934
spec 16780 16662 16781
spec 16776 51 16782
subst 16757 16762 16759 16773 16783
subst 16757 16759 16749 16760 16784
refl 16753
law 16786
subst 16756 16752 16749 16785 16787
+ 16688 1
+ 417 16774
= 16789 16790
spec 16780 16670 16781
spec 16791 51 16792
subst 16748 16753 16750 16788 16793
subst 16748 16750 16729 16751 16794
refl 16744
law 16796
subst 16747 16743 16729 16795 16797
+ 16689 1
+ 417 16789
= 16799 16800
spec 16780 16671 16781
spec 16801 51 16802
subst 16728 16744 16730 16798 16803
subst 16728 16730 16720 16742 16804
refl 16724
law 16806
subst 16727 16723 16720 16805 16807
+ 16690 1
+ 5 16799
= 16809 16810
spec 22 16672 13437
spec 16811 51 16812
subst 16719 16724 16721 16808 16813
subst 16719 16721 16711 16722 16814
refl 16715
law 16816
subst 16718 16714 16711 16815 16817
+ 16691 1
+ 5 16809
= 16819 16820
spec 22 16673 13437
spec 16821 51 16822
subst 16710 16715 16712 16818 16823
subst 16710 16712 16702 16713 16824
refl 16706
law 16826
subst 16709 16705 16702 16825 16827
+ 16692 1
+ 5 16819
= 16829 16830
spec 22 16674 13437
spec 16831 51 16832
subst 16701 16706 16703 16828 16833
subst 16701 16703 16676 16704 16834
refl 16697
law 16836
subst 16700 16696 16676 16835 16837
+ 16693 1
+ 51 16829
= 16839 16840
spec 15400 16675 15401
spec 16841 51 16842
subst 16695 16697 16677 16838 16843
s 16676
= 1 16694
+ 16676 0
s 16847
+ 16693 0
s 16849
= 16850 198
add0 16676
law 16852
refl 16848
law 16854
subst 16851 16847 16676 16853 16855
addS 16676 0
law 16857
subst 16695 16848 16845 16856 16858
refl 16686
law 16860
subst 16846 16686 16845 16859 16861
= 16683 198
= 16682 1
+ 1 16661
+ 1 16865
+ 51 16866
* 309 16867
+ 5 417
+ 5 16869
+ 51 16870
* 5392 16871
= 16872 1
+ 1 16671
+ 16867 16874
+ 5 16688
+ 16871 16876
= 16877 1
+ 16866 16874
+ 51 16879
+ 16870 16876
+ 51 16881
= 16882 309
= 16881 1
+ 16865 16874
+ 1 16885
+ 16869 16876
+ 5 16887
= 16888 8
= 16887 1
+ 16661 16874
+ 1 16891
+ 417 16876
+ 5 16893
= 16894 8
+ 417 8
+ 5 16732
= 16896 16897
spec 16739 1 16740
spec 16898 16671 16899
refl 16892
law 16901
subst 16895 16891 16673 16900 16902
+ 16869 1
= 16904 16897
spec 22 16661 13437
spec 16905 16874 16906
subst 16890 16892 16674 16903 16907
refl 16886
law 16909
subst 16889 16885 16674 16908 16910
+ 16870 1
+ 5 16904
= 16912 16913
spec 22 16865 13437
spec 16914 16874 16915
subst 16884 16886 16675 16911 16916
refl 16880
law 16918
subst 16883 16879 16675 16917 16919
+ 16871 1
+ 51 16912
= 16921 16922
spec 15400 16866 15401
spec 16923 16874 16924
subst 16878 16880 16676 16920 16925
* 51 16867
* 1 16867
+ 16927 16928
* 51 16871
* 5 16871
+ 16930 16931
= 16932 1
+ 16867 16928
+ 16871 16931
= 16935 16921
= 16931 1
* 1 16866
+ 52 16938
* 5 16870
+ 13488 16940
= 16941 1
+ 1 16938
+ 5 16940
= 16944 8
= 16940 1
* 1 16865
+ 16661 16947
* 5 16869
+ 417 16949
= 16950 16732
* 5 8
+ 417 59
= 16952 16953
spec 73 1 13541
spec 16954 16661 16955
refl 16948
law 16957
subst 16951 16947 16670 16956 16958
spec 16954 16865 16955
subst 16946 16948 16671 16959 16960
refl 16943
law 16962
subst 16945 16938 16671 16961 16963
+ 1 16940
= 16941 16965
refl 16939
law 16967
subst 16966 52 1 13549 16968
subst 16942 16943 16874 16964 16969
spec 13556 16866 13557
subst 16937 16939 16874 16970 16971
refl 16934
law 16973
subst 16936 16928 16874 16972 16974
+ 1 16931
= 16932 16976
= 16930 1
* 51 16866
+ 15519 16979
* 51 16870
+ 15519 16981
= 16982 1
+ 51 16979
+ 51 16981
= 16985 309
= 16981 1
* 51 16865
+ 55 16988
* 51 16869
+ 238 16990
= 16991 1
+ 1 16988
+ 5 16990
= 16994 8
= 16990 1
* 51 16661
+ 55 16997
* 51 417
+ 238 16999
= 17000 1
+ 1 16997
+ 5 16999
= 17003 8
spec 56 16661 1934
refl 17002
law 17006
subst 17004 16997 16661 17005 17007
+ 1 16999
= 17000 17009
refl 16998
law 17011
subst 17010 55 1 2736 17012
subst 17001 17002 16865 17008 17013
spec 14861 1 14862
spec 14860 16661 17015
subst 16996 16998 16865 17014 17016
refl 16993
law 17018
subst 16995 16988 16865 17017 17019
+ 1 16990
= 16991 17021
refl 16989
law 17023
subst 17022 55 1 2736 17024
subst 16992 16993 16866 17020 17025
spec 14860 16865 17015
subst 16987 16989 16866 17026 17027
refl 16984
law 17029
subst 16986 16979 16866 17028 17030
+ 1 16981
= 16982 17032
refl 16980
law 17034
subst 17033 15519 51 15534 17035
subst 16983 16984 16867 17031 17036
spec 15541 16866 15542
subst 16978 16980 16867 17037 17038
refl 16929
law 17040
subst 16977 16927 16867 17039 17041
subst 16933 16934 16875 16975 17042
spec 5396 1 5397
spec 5395 16867 17044
subst 16873 16929 16875 17043 17045
subst 16873 16875 16676 16926 17046
* 309 16678
* 5392 16681
= 17049 5393
= 16681 1
* 309 309
* 5392 5392
= 17053 1
+ 309 16865
spec 15399 16865 15976
* 1 309
+ 15539 17057
* 51 5392
* 5 5392
+ 17059 17060
= 17061 1
+ 309 17057
+ 5392 17060
= 17064 15398
= 17060 1
+ 52 16661
+ 13488 417
+ 1 417
= 17068 17069
refl 17067
law 17071
subst 17070 52 1 13549 17072
spec 13556 1 13557
subst 17066 17067 16865 17073 17074
refl 17063
law 17076
subst 17065 17057 16865 17075 17077
+ 1 17060
= 17061 17079
= 17059 1
+ 15519 238
= 17082 1
+ 51 55
+ 51 238
= 17085 309
refl 17084
law 17087
subst 17086 55 1 2736 17088
+ 1 238
= 17082 17090
refl 15540
law 17092
subst 17091 15519 51 15534 17093
subst 17083 17084 309 17089 17094
spec 15541 1 15542
subst 17081 15540 309 17095 17096
refl 17058
law 17098
subst 17080 15539 309 17097 17099
subst 17062 17063 17055 17078 17100
spec 5395 309 17044
subst 17054 17058 17055 17101 17102
subst 17054 17055 16867 17056 17103
* 309 198
* 5392 6
= 17106 5393
refl 17105
law 17108
subst 17107 198 309 4477 17109
* 1 6
= 16681 17111
refl 16678
law 17113
subst 17112 198 309 4477 17114
subst 17051 17105 17052 17110 17115
subst 17051 17052 16867 17104 17116
refl 17048
law 17118
subst 17050 16678 16867 17117 17119
* 1 16681
= 16682 17121
refl 16679
law 17123
subst 17122 198 309 4477 17124
subst 16864 17048 16868 17120 17125
subst 16864 16868 16676 17047 17126
refl 16680
law 17128
subst 16863 16679 16676 17127 17129
subst 16685 16845 16686 16862 17130
subst 16685 16686 16677 16844 17131
subst 16684 16680 16677 17132 17129
+ 51 309
+ 51 16865
* 17134 17135
+ 51 5392
+ 51 16869
* 17137 17138
= 17139 1
+ 1 16874
+ 51 17141
+ 17135 17142
+ 5 16876
+ 51 17144
+ 17138 17145
= 17146 1
+ 16865 17142
+ 51 17148
+ 16869 17145
+ 51 17150
= 17151 309
= 17150 1
+ 16661 17142
+ 1 17154
+ 417 17145
+ 5 17156
= 17157 8
= 17156 1
+ 16661 17141
+ 51 17160
+ 417 17144
+ 51 17162
= 17163 309
= 17162 1
spec 16898 16874 16899
subst 17165 16892 16674 16903 17166
refl 17161
law 17168
subst 17164 17160 16674 17167 17169
spec 16734 17141 16741
subst 17159 17161 16702 17170 17171
refl 17155
law 17173
subst 17158 17154 16702 17172 17174
spec 16905 17142 16906
subst 17153 17155 16703 17175 17176
subst 17153 16703 16676 16704 17177
refl 17149
law 17179
subst 17152 17148 16676 17178 17180
+ 17138 1
+ 51 16904
= 17182 17183
spec 15400 16865 15401
spec 17184 17142 17185
subst 17147 17149 16677 17181 17186
* 51 17135
* 309 17135
+ 17188 17189
* 51 17138
* 5392 17138
+ 17191 17192
= 17193 1
+ 17135 17189
+ 17138 17192
= 17196 17182
= 17192 1
+ 1 16670
+ 17135 17199
+ 5 16687
+ 17138 17201
= 17202 1
+ 16865 17199
+ 51 17204
+ 16869 17201
+ 51 17206
= 17207 309
= 17206 1
+ 16661 17199
+ 1 17210
+ 417 17201
+ 5 17212
= 17213 8
spec 16898 16670 16899
refl 17211
law 17216
subst 17214 17210 16874 17215 17217
spec 16905 17199 16906
subst 17209 17211 17141 17218 17219
refl 17205
law 17221
subst 17208 17204 17141 17220 17222
spec 17184 17199 17185
subst 17203 17205 17142 17223 17224
* 1 17135
+ 17188 17226
* 5 17138
+ 17191 17228
= 17229 1
+ 17135 17226
+ 17138 17228
= 17232 17182
= 17228 1
+ 52 16947
+ 13488 16949
= 17236 1
+ 1 16947
+ 5 16949
= 17239 8
refl 17238
law 17241
subst 17240 16947 16670 16956 17242
+ 1 16949
= 17236 17244
refl 17235
law 17246
subst 17245 52 1 13549 17247
subst 17237 17238 17199 17243 17248
spec 13556 16865 13557
subst 17234 17235 17199 17249 17250
refl 17231
law 17252
subst 17233 17226 17199 17251 17253
+ 1 17228
= 17229 17255
= 17191 1
+ 15519 16988
+ 15519 16990
= 17259 1
+ 51 16988
+ 51 16990
= 17262 309
refl 17261
law 17264
subst 17263 16988 16865 17017 17265
= 17259 17021
refl 17258
law 17268
subst 17267 15519 51 15534 17269
subst 17260 17261 17135 17266 17270
spec 15541 16865 15542
subst 17257 17258 17135 17271 17272
refl 17227
law 17274
subst 17256 17188 17135 17273 17275
subst 17230 17231 17200 17254 17276
spec 5395 17135 17044
subst 17198 17227 17200 17277 17278
subst 17198 17200 17142 17225 17279
refl 17195
law 17281
subst 17197 17189 17142 17280 17282
+ 1 17192
= 17193 17284
refl 17190
law 17286
subst 17285 17188 17135 17273 17287
subst 17194 17195 17143 17283 17288
* 17137 1
+ 55 5393
= 17290 17291
spec 5396 309 5397
spec 17292 17135 17293
subst 17140 17190 17143 17289 17294
subst 17140 17143 16677 17187 17295
* 198 1
s 17297
* 17134 17298
* 17137 16667
= 17300 17290
= 16667 1
+ 16865 51
+ 16869 51
= 17304 1
+ 51 16661
+ 1 17306
spec 14893 16661 14895
+ 16661 51
+ 1 17309
+ 417 51
+ 5 17311
= 17312 8
= 16732 17069
spec 15 16661 1934
spec 17314 51 17315
refl 17310
law 17317
subst 17313 17309 17306 17316 17318
spec 16905 51 16906
subst 17305 17310 17307 17319 17320
subst 17305 17307 17135 17308 17321
s 16865
= 1 17304
+ 16865 0
s 17325
+ 16869 0
s 17327
= 17328 198
add0 16865
law 17330
refl 17326
law 17332
subst 17329 17325 16865 17331 17333
addS 16865 0
law 17335
subst 17305 17326 17323 17334 17336
refl 17303
law 17338
subst 17324 17303 17323 17337 17339
= 16667 198
= 16666 1
* 309 1
* 5392 5
= 17344 1
+ 55 16661
+ 238 417
= 17347 17069
refl 17346
law 17349
subst 17348 55 1 2736 17350
spec 5395 1 17044
subst 17345 17346 16865 17351 17352
= 16666 64
refl 17297
law 17355
subst 17354 198 309 4477 17356
subst 17342 17343 16865 17353 17357
refl 17298
law 17359
subst 17341 17297 16865 17358 17360
subst 17302 17323 17303 17340 17361
subst 17302 17303 17135 17322 17362
refl 17299
law 17364
subst 17301 17298 17135 17363 17365
* 1 16667
= 16668 17367
s 198
= 10373 1
+ 309 51
+ 5392 51
= 17372 1
+ 51 4448
+ 51 4451
= 17375 309
refl 17374
law 17377
subst 17376 4448 309 4450 17378
spec 15399 51 15976
subst 17373 17374 17134 17379 17380
s 309
= 1 17372
+ 309 0
s 17384
+ 5392 0
s 17386
= 17387 198
add0 309
law 17389
refl 17385
law 17391
subst 17388 17384 309 17390 17392
addS 309 0
law 17394
subst 17373 17385 17382 17393 17395
refl 17371
law 17397
subst 17383 17371 17382 17396 17398
= 10373 198
refl 17369
law 17401
subst 17400 198 309 4477 17402
subst 17370 17382 17371 17399 17403
subst 17370 17371 17134 17381 17404
* 17369 17298
refl 17406
law 17407
subst 17368 17369 17134 17405 17408
subst 16669 17299 17136 17366 17409
subst 16669 17136 16677 17296 17410
subst 16669 16677 16680 17133 17411
subst 16664 198 5 16665 17412
mp 16657 16658 17413
intro 17414
mp 16654 1934 17415
intro 17416
gen 17417
mp 201 16647 17418
intro 17419
dne 17420
intro 17421
gen 17422
mp 425 16645 17423
intro 17424
spec 203 1 1934
spec 2124 1 2125
mp 322 17427 1934
mp 2122 17428 4561
intro 17429
mp 197 17426 17430
intro 17431
gen 17432
mp 416 17425 17433
intro 17434
imp 403 89
all 17436
= 12087 17
imp 17438 89
all 17439
imp 17440 89
imp 17441 89
imp 693 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
* 198 5
spec 393 17448 1934
spec 17447 17 17449
imp 701 89
all 17451
imp 17452 89
spec 17451 1 1934
imp 12094 701
* 458 1
+ 17456 5
= 17457 589
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
imp 9862 17462
imp 17463 89
imp 17464 9871
all 17465
= 396 596
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
imp 262 17471
imp 17472 89
= 596 264
imp 17474 89
all 17475
imp 17476 89
imp 17477 89
imp 262 17478
imp 17479 89
imp 17473 17480
all 17481
all 17482
spec 407 117 1934
spec 17483 17 17484
spec 17466 5 17485
spec 17455 1 17486
mp 403 17487 1934
mp 271 17454 17488
intro 17489
mp 17453 1934 17490
intro 17491
gen 17492
mp 17437 17450 17493
intro 17494
dne 17495
gen 17496
gen 17497
gen 17498
mp 414 17435 17499
intro 17500
mp 402 1934 12233
intro 17502
dne 17503
mp 262 1934 17504
mp 400 1934 1934
intro 17506
intro 17507
mp 402 1934 17508
intro 17509
dne 17510
spec 541 1 1934
= 1 12246
subst 17513 396 132 1934 12256
subst 4930 396 264 12257 17514
mp 265 17512 17515
intro 17516
mp 543 1934 17517
intro 17518
gen 17519
mp 399 17511 17520
intro 17521
dne 17522
mp 268 17505 17523
intro 17524
intro 17525
gen 17526
gen 17527
gen 17528
gen 17529
mp 408 17501 17530
intro 17531
= 382 173
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
imp 380 17537
imp 17538 89
imp 17539 89
all 17540
imp 17541 89
imp 392 17542
all 17543
+ 16648 5
= 17545 0
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
imp 4252 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
ind 392
+ 58 0
= 17557 0
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
imp 313 17562
imp 17563 89
spec 17553 0 1934
mp 313 1934 15920
* 198 0
+ 17567 0
= 17568 0
spec 17559 0 1934
* 6 0
+ 17571 0
= 17572 1
mul0 198
law 17574
add0 17567
law 17576
subst 17573 17567 0 17575 17577
mp 17569 17570 17578
intro 17579
mp 17561 17566 17580
intro 17581
mp 17564 17565 17582
intro 17583
mp 17555 17556 17584
+ 648 5
= 17586 376
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
imp 15031 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
mp 386 1934 1934
intro 17597
intro 17598
mp 388 1934 17599
intro 17600
dne 17601
+ 12291 5
= 17603 638
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
imp 15118 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
= 6 376
imp 17614 89
= 10076 638
imp 17616 89
all 17617
imp 17618 89
+ 648 173
= 17620 376
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
imp 17619 17625
imp 17626 89
spec 17611 6 1934
imp 15953 89
= 10081 5
imp 17630 89
all 17631
imp 17632 89
imp 17629 17633
imp 4281 17634
spec 215 6 1934
spec 17635 376 17636
mp 11421 17637 1934
mp 17615 17638 1934
mp 17619 1934 17639
+ 381 6
= 17641 173
spec 17622 1 1934
+ 645 173
= 17644 1
s 382
s 12278
= 17647 198
refl 17646
law 17649
subst 17648 382 17 1934 17650
addS 381 5
law 17652
subst 17645 17646 173 17651 17653
mp 17642 17643 17654
intro 17655
mp 17624 17640 17656
intro 17657
mp 17627 17628 17658
intro 17659
mp 17613 1934 17660
intro 17661
+ 648 0
= 17663 376
imp 17664 89
all 17665
imp 17666 89
imp 17667 89
imp 13011 17668
imp 17669 89
spec 17611 0 1934
spec 313 117 1934
mp 13011 1934 17672
* 376 198
+ 17674 0
= 17675 173
spec 17665 198 1934
+ 12716 0
= 17678 1
+ 381 376
= 12558 1
+ 64 1
+ 64 173
= 17682 17683
= 1 638
= 1 173
refl 6
law 17687
subst 17686 6 376 1934 17688
refl 376
law 17690
subst 17685 376 6 17689 17691
+ 58 6
refl 17693
law 17694
subst 17684 6 376 17692 17695
subst 17681 17641 173 17654 17696
mulS 376 1
law 17698
add0 17674
law 17700
subst 17679 17674 17680 17699 17701
subst 17679 17680 173 17697 17702
mp 17676 17677 17703
intro 17704
mp 17667 17673 17705
intro 17706
mp 17670 17671 17707
intro 17708
mp 17613 1934 17709
intro 17710
mp 17615 17662 17711
intro 17712
dne 17713
mp 17613 1934 17714
intro 17715
gen 17716
mp 385 17602 17717
intro 17718
dne 17719
intro 17720
mp 388 1934 12449
intro 17722
dne 17723
mp 380 17721 17724
mp 17596 1934 17725
intro 17726
gen 17727
mp 391 1934 17728
intro 17729
dne 17730
intro 17731
gen 17732
mp 17544 17585 17733
gen 17734
mp 394 17532 17735
intro 17736
= 8 376
imp 17738 89
all 17739
imp 17740 89
imp 17741 361
imp 322 17742
all 17743
imp 17744 365
imp 17745 89
imp 17746 89
imp 322 17747
imp 17748 89
imp 17749 89
all 17750
imp 17751 89
imp 373 17752
all 17753
imp 1666 361
imp 322 17755
all 17756
imp 17757 205
imp 17758 89
imp 17759 89
imp 322 17760
imp 17761 89
imp 17762 89
all 17763
imp 17764 89
ind 373
= 59 173
imp 17767 89
all 17768
imp 17769 89
imp 1666 17770
imp 322 17771
all 17772
imp 107 89
imp 17773 17774
imp 17775 89
imp 17776 89
imp 313 17777
imp 17778 89
spec 17763 198 1934
= 309 0
imp 17781 89
all 17782
imp 17783 89
spec 186 0 1934
imp 113 322
imp 318 17786
all 17787
spec 130 51 1934
spec 17788 1 17789
spec 17787 0 17790
mp 322 17791 1934
mp 1666 17792 1934
mp 17784 17785 17793
intro 17794
dne 17795
intro 17796
intro 17797
gen 17798
mp 17773 1934 17799
mp 107 17800 12069
intro 17801
mp 17776 17566 17802
intro 17803
mp 17779 17780 17804
intro 17805
mp 17765 17766 17806
= 8 638
imp 17808 89
all 17809
imp 17810 89
imp 17811 361
imp 322 17812
all 17813
imp 712 89
imp 17814 17815
imp 17816 89
imp 17817 89
imp 322 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
* 5 173
= 309 17824
imp 17825 89
all 17826
imp 17827 89
* 17 376
= 59 17829
imp 17830 89
all 17831
imp 17832 89
imp 17741 17833
imp 322 17834
all 17835
= 118 17824
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
imp 17836 17841
imp 17842 89
imp 17843 89
imp 17828 17844
imp 17845 89
spec 17821 17111 1934
= 309 173
imp 17848 89
all 17849
imp 17850 89
spec 329 1 1934
spec 328 6 17852
mp 322 17853 1934
spec 313 5 1934
mp 17851 17854 17855
mp 17828 1934 17856
imp 17686 89
= 70 153
imp 17859 89
all 17860
imp 17861 89
imp 5877 17862
spec 342 1 1934
spec 341 5 17864
spec 17863 173 17865
imp 441 493
imp 322 17867
spec 17868 1 1934
mp 322 17869 1934
spec 344 17 15236
spec 214 173 12811
mp 17741 17872 1934
mp 17858 17873 1934
mp 380 17871 17874
mp 357 17870 17875
mp 361 17866 17876
mp 17833 1934 17877
intro 17878
= 64 17824
spec 17831 5 1934
= 1369 17829
subst 1868 1 173 1934 2067
* 1 376
= 381 17884
spec 66 173 1934
spec 17885 5 17886
subst 17882 173 1 17883 17887
mp 17880 17881 17888
intro 17889
mp 17833 1934 17890
intro 17891
mp 17858 17879 17892
intro 17893
dne 17894
intro 17895
intro 17896
gen 17897
mp 17836 1934 17898
= 8 17824
imp 17900 89
all 17901
imp 17902 89
spec 11210 1 11211
spec 12958 17111 17904
mp 126 17905 1934
spec 352 1 1934
spec 351 6 17907
mp 17851 17908 17855
mp 17903 17906 17909
mp 17840 17899 17910
intro 17911
mp 17843 17857 17912
intro 17913
mp 17846 17847 17914
intro 17915
intro 17916
mp 126 1934 1934
intro 17918
intro 17919
mp 366 1934 17920
intro 17921
dne 17922
mp 126 17917 17923
intro 17924
mp 364 1934 1934
intro 17926
intro 17927
mp 366 1934 17928
intro 17929
dne 17930
mp 364 17925 17931
intro 17932
mp 367 1934 1934
intro 17934
intro 17935
mp 369 1934 17936
intro 17937
dne 17938
mp 367 17933 17939
intro 17940
mp 369 1934 11378
intro 17942
dne 17943
mp 322 17941 17944
intro 17945
mp 370 17946 1934
mp 17823 1934 17947
intro 17948
gen 17949
mp 372 1934 17950
intro 17951
dne 17952
intro 17953
gen 17954
mp 17754 17807 17955
gen 17956
mp 375 17737 17957
intro 17958
+ 13491 1
= 17960 69
imp 17961 89
all 17962
imp 17963 89
= 25 13491
imp 17965 89
all 17966
imp 17967 89
= 118 14284
imp 17969 89
all 17970
imp 17971 89
+ 14284 1
= 17973 5
imp 17974 89
all 17975
imp 17976 89
imp 17977 126
imp 17972 17978
spec 12959 13488 12960
spec 17979 59 17980
= 5 13488
spec 12814 13488 12815
= 1 13491
refl 13488
law 17985
subst 17984 13488 5 8193 17986
mp 17982 17983 17987
mp 17968 17981 17988
= 17973 153
imp 17990 89
all 17991
imp 17992 89
imp 322 17993
imp 15053 17994
= 152 2307
imp 17996 89
all 17997
imp 17998 89
imp 113 17999
imp 13003 18000
all 18001
= 4494 153
imp 18003 89
all 18004
imp 18005 89
imp 113 18006
imp 3880 18007
all 18008
all 18009
spec 162 5 1934
spec 18010 5 18011
spec 18002 51 18012
spec 17995 1 18013
mp 11413 18014 11415
mp 322 18015 1934
mp 17964 17989 18016
intro 18017
gen 18018
gen 18019
mp 353 17959 18020
intro 18021
+ 8479 1
= 18023 4451
imp 18024 89
all 18025
imp 18026 89
= 5514 18
imp 18028 89
all 18029
imp 18030 89
imp 18031 1319
all 18032
spec 171 5 1934
spec 18033 1 18034
spec 169 51 18035
= 174 4451
imp 18037 89
all 18038
imp 18039 89
= 18023 173
imp 18041 89
all 18042
imp 18043 89
+ 5403 1
= 18045 376
imp 18046 89
all 18047
imp 18048 89
= 18045 5
imp 18050 89
all 18051
imp 18052 89
imp 4281 18053
imp 18049 18054
+ 5408 1
= 18056 17
imp 18057 89
all 18058
imp 18059 89
= 18056 5
imp 18061 89
all 18062
imp 18063 89
imp 113 18064
imp 18060 18065
all 18066
spec 130 4451 1934
spec 18067 6 18068
spec 18055 4448 18069
= 4451 6
imp 15956 18053
spec 115 4451 1934
spec 18072 6 18073
subst 17686 6 5392 15969 17688
subst 15956 5392 6 18075 15954
mp 18071 18074 18076
mp 18044 18070 18077
= 7 4451
imp 18079 89
all 18080
imp 18081 89
= 742 173
imp 18083 89
all 18084
imp 18085 89
imp 191 4281
imp 18086 18087
spec 9280 198 9281
spec 18088 4448 18089
mp 178 18090 1934
= 198 4448
spec 4443 4448 4444
subst 4452 4448 309 4450 4468
subst 4442 309 4448 18094 4477
mp 18092 18093 18095
mp 18082 18091 18096
mp 18040 18078 18097
mp 18027 18036 18098
intro 18099
gen 18100
gen 18101
mp 346 18022 18102
intro 18103
= 1418 426
imp 18105 89
all 18106
imp 18107 89
* 117 64
= 18109 69
spec 18106 64 1934
* 132 4868
= 18112 1
* 331 5
* 2307 17
= 18115 1369
refl 18114
law 18117
subst 18116 331 17 1934 18118
= 1 18115
spec 8405 5 8406
subst 18120 18114 18109 18121 18118
subst 18113 18114 69 18119 18122
mp 18110 18111 18123
intro 18124
mp 18108 1934 18125
intro 18126
gen 18127
mp 334 1934 18128
intro 18129
dne 18130
intro 18131
gen 18132
gen 18133
gen 18134
mp 343 18104 18135
intro 18136
+ 15519 1
= 18138 69
imp 18139 89
all 18140
imp 18141 89
= 309 15519
imp 18143 89
all 18144
imp 18145 89
= 18138 5
imp 18147 89
all 18148
imp 18149 89
imp 18150 322
imp 18146 18151
spec 17788 15519 17789
spec 18152 59 18153
= 51 15519
= 51 1
imp 18156 322
spec 115 51 1934
spec 18157 15519 18158
= 1 15519
refl 15519
law 18161
subst 18160 15519 51 15534 18162
mp 18155 18159 18163
mp 18146 18154 18164
= 18138 153
imp 18166 89
all 18167
imp 18168 89
imp 322 18169
imp 570 18170
= 13022 2307
imp 18172 89
all 18173
imp 18174 89
imp 113 18175
imp 437 18176
all 18177
spec 13037 5 13038
spec 18178 51 18179
spec 18171 1 18180
mp 318 18181 1934
mp 322 18182 1934
mp 18142 18165 18183
intro 18184
intro 18185
gen 18186
gen 18187
mp 330 18137 18188
intro 18189
imp 102 313
spec 180 0 1934
spec 18191 1 18192
mp 102 18193 4289
gen 18194
mp 314 18190 18195
intro 18196
= 51 245
imp 18198 89
all 18199
imp 18200 89
imp 18201 89
imp 243 18202
imp 18203 89
= 51 264
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
imp 262 18209
imp 18210 89
s 7584
+ 18212 1
= 18213 278
imp 18214 89
all 18215
imp 18216 89
+ 283 7584
= 51 18218
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
imp 18217 18223
imp 18224 89
imp 18211 18225
imp 256 18226
all 18227
all 18228
imp 18204 89
imp 18229 18230
imp 18231 89
imp 18232 89
imp 18204 18233
imp 18234 89
imp 18235 89
all 18236
imp 18237 89
spec 305 51 1934
s 15519
= 237 18240
imp 18241 89
all 18242
imp 18243 89
* 1 18240
+ 18245 51
= 51 18246
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
imp 18244 18251
imp 18252 89
* 173 51
s 18254
= 7 18255
imp 18256 89
all 18257
imp 18258 89
* 1 18255
+ 18260 5
= 51 18261
imp 18262 89
all 18263
imp 18264 89
imp 18265 89
imp 18259 18266
imp 18267 89
+ 5239 1
* 276 51
s 18270
= 18269 18271
imp 18272 89
all 18273
imp 18274 89
* 1 18271
+ 18276 2143
= 51 18277
imp 18278 89
all 18279
imp 18280 89
imp 18281 89
imp 18275 18282
imp 18283 89
imp 18268 18284
imp 256 18285
all 18286
all 18287
imp 18253 89
imp 18288 18289
imp 18290 89
imp 18291 89
imp 18253 18292
imp 18293 89
spec 18236 51 1934
+ 236 0
= 18296 18240
spec 18242 0 1934
= 18296 1
+ 51 51
= 1 18240
= 18240 1
= 1 18300
= 18300 1
+ 51 0
s 18305
= 18306 198
add0 51
law 18308
refl 18306
law 18310
subst 18307 18305 51 18309 18311
addS 51 0
law 18313
subst 18304 18306 236 18312 18314
refl 18300
law 18316
subst 18303 18300 236 18315 18317
= 18240 198
refl 18240
law 18320
subst 18319 15519 51 15534 18321
subst 18302 236 18300 18318 18322
subst 18301 18240 18300 18323 18321
+ 18300 0
add0 18300
law 18326
= 18296 4454
refl 18296
law 18329
subst 18328 236 18300 18318 18330
subst 18299 18325 18300 18327 18331
subst 18299 18300 18240 18324 18332
mp 18297 18298 18333
intro 18334
mp 18244 1934 18335
* 0 18240
+ 18337 51
= 51 18338
spec 18248 0 1934
= 1 18338
= 18338 1
+ 0 51
spec 3 51 1934
= 18338 4448
= 18337 1
* 0 18300
spec 49 18300 1934
= 18337 48
refl 18337
law 18350
subst 18349 18240 18300 18323 18351
subst 18346 18347 0 18348 18352
refl 18338
law 18354
subst 18345 18337 0 18353 18355
subst 18342 18343 51 18344 18356
subst 18341 18338 51 18357 18355
mp 18339 18340 18358
intro 18359
mp 18250 18336 18360
intro 18361
mp 18253 1934 18362
mp 18288 1934 11477
mp 18253 18364 18362
intro 18365
mp 18291 18363 18366
intro 18367
mp 18294 18295 18368
intro 18369
mp 18238 18239 18370
intro 18371
gen 18372
mp 308 18197 18373
intro 18374
imp 122 89
= 226 225
= 225 7553
= 17 117
imp 18378 18379
imp 15925 18380
= 7553 226
imp 18382 1600
imp 1319 18383
all 18384
spec 231 5 1934
spec 18385 17 18386
spec 18381 1 18387
imp 17815 441
spec 211 17 1934
spec 18389 5 18390
mp 18376 18391 1934
mp 452 18388 18392
* 117 6
= 1 18394
refl 225
law 18396
subst 18395 225 226 1934 18397
mp 18377 18393 18398
subst 1624 5 17 18399 6475
mp 37 1934 18400
intro 18401
= 7553 225
imp 18403 3328
imp 137 18404
* 132 198
= 18406 226
imp 18407 5969
imp 5533 18408
all 18409
spec 231 17 1934
spec 18410 5 18411
spec 18405 1 18412
mp 122 18413 1934
mp 227 18414 1934
mp 37 1934 18415
intro 18416
mp 18376 18402 18417
intro 18418
dne 18419
intro 18420
gen 18421
gen 18422
gen 18423
mp 235 18375 18424
intro 18425
= 17111 0
= 132 133
= 1 5413
refl 5411
law 18430
subst 18429 5411 117 5417 18431
subst 18428 0 1 4561 18432
subst 5623 118 17 1934 18433
intro 18434
= 17682 0
= 14121 0
imp 18437 196
spec 223 64 1934
spec 18438 1 18439
+ 4868 5
= 18441 1
= 1 17824
mulS 1 5
law 18444
refl 17111
law 18446
subst 18443 17111 17682 18445 18447
subst 18442 17111 0 1934 18448
mp 18436 18440 18449
mp 196 18435 18450
intro 18451
+ 18394 17111
+ 18394 0
= 18453 18454
+ 1 17824
= 18456 4454
= 17824 0
imp 18457 18458
+ 1 17829
= 18460 13
= 17829 5
imp 18461 18462
all 18463
spec 46 17111 1934
spec 18464 0 18465
spec 18459 18394 18466
* 132 173
+ 18468 17824
= 18469 1
* 118 6
* 2170 173
= 18472 1
* 17 6
* 117 173
= 18475 1
+ 18468 0
= 1 18477
add0 18394
law 18479
refl 18454
law 18481
subst 18478 18454 18394 18480 18482
= 1 18468
refl 18394
law 18485
subst 18484 18394 18474 1934 18486
subst 18476 18394 18454 18483 18487
* 1 173
= 18472 18489
refl 18471
law 18491
subst 18490 118 17 1934 18492
subst 18473 18474 18454 18488 18493
+ 2143 117
+ 64 18495
+ 1 18496
= 1 18472
* 2146 5392
+ 5 132
* 18500 8452
= 18501 1
+ 1 64
+ 18503 18495
+ 16199 1
+ 5 14121
= 18505 18506
spec 22 64 13437
spec 18507 18495 18508
* 1 5392
* 117 5392
+ 18510 18511
* 5 8452
* 132 8452
+ 18513 18514
= 18515 1
+ 18503 18511
+ 16199 18514
= 18518 18505
= 18514 1
+ 117 2143
spec 5405 2143 5406
+ 14284 153
* 132 51
+ 18524 151
= 18525 1
+ 117 153
+ 132 151
= 18528 133
refl 18527
law 18530
subst 18529 153 2143 2151 18531
= 18525 5382
spec 53 117 1934
refl 18523
law 18535
subst 18533 14284 117 18534 18536
subst 18526 18527 18521 18532 18537
* 132 309
+ 18524 1418
= 18539 18540
spec 16266 51 16267
spec 18541 5 18542
subst 18520 18523 18521 18538 18543
subst 18520 18521 18495 18522 18544
refl 18517
law 18546
subst 18519 18511 18495 18545 18547
+ 1 18514
= 18515 18549
= 18513 1
+ 52 64
+ 13488 4868
+ 1 4868
= 18553 18554
refl 18552
law 18556
subst 18555 52 1 13549 18557
spec 13556 5 13557
subst 18551 18552 18503 18558 18559
refl 18512
law 18561
subst 18550 18510 18503 18560 18562
subst 18516 18517 18504 18548 18563
* 18500 1
+ 59 1418
= 18565 18566
spec 79 117 13567
spec 18567 5392 18568
subst 18502 18512 18504 18564 18569
subst 18502 18504 18497 18509 18570
* 2146 6
* 18500 173
= 18573 18565
refl 18572
law 18575
subst 18574 6 5392 15969 18576
spec 5405 1 5406
subst 18490 118 2146 18578 18492
subst 18473 18572 18499 18577 18579
subst 18473 18499 18497 18571 18580
subst 18498 18471 18497 18581 18492
+ 18495 18503
+ 5227 132
+ 18584 16199
= 18585 1
+ 64 117
+ 1 18587
+ 2143 18588
+ 4868 132
+ 5 18590
+ 5227 18591
= 18592 1
+ 2143 18587
+ 1 18594
+ 5227 18590
+ 5 18596
= 18597 8
+ 5227 14121
+ 4868 5228
= 18599 18600
spec 16372 64 16373
spec 18601 117 18602
refl 18595
law 18604
subst 18598 18594 18496 18603 18605
spec 16372 1 16373
spec 15387 18587 18607
subst 18593 18595 18497 18606 18608
+ 117 18503
+ 2143 18610
+ 132 16199
+ 5227 18612
= 18613 5228
= 18612 1
+ 117 64
+ 1 18616
+ 132 4868
+ 5 18618
= 18619 8
spec 5405 64 5406
refl 18617
law 18622
subst 18620 18616 18587 18621 18623
spec 8510 64 13892
subst 18615 18617 18588 18624 18625
refl 18611
law 18627
subst 18614 18610 18588 18626 18628
+ 18584 1
+ 5227 133
= 18630 18631
+ 874 5
+ 18633 1
= 18634 16368
all 18635
spec 23 2143 1934
spec 18636 117 18637
spec 18632 18503 18638
subst 18586 18611 18589 18629 18639
subst 18586 18589 18497 18609 18640
+ 18495 17111
+ 18584 17824
= 18643 18630
= 17824 1
= 17824 59
subst 18646 6 5392 15969 18447
subst 18645 18510 18503 18560 18647
refl 18642
law 18649
subst 18644 17111 18503 18648 18650
= 18469 18456
= 18468 1
= 18468 1418
subst 18654 6 5392 15969 18486
subst 18653 18511 18495 18545 18655
refl 18453
law 18657
subst 18652 18394 18495 18656 18658
subst 18470 18642 18583 18651 18659
subst 18470 18583 18497 18641 18660
subst 18470 18497 18471 18582 18661
subst 18470 18471 18454 18494 18662
mp 18455 18467 18663
mp 18427 18452 18664
mp 3328 1934 18665
intro 18666
gen 18667
mp 121 1934 18668
intro 18669
dne 18670
intro 18671
intro 18672
gen 18673
gen 18674
gen 18675
mp 232 18426 18676
intro 18677
+ 5 198
= 18679 0
= 198 0
imp 18680 18681
imp 222 18682
all 18683
= 4454 0
imp 18685 1458
ind 222
mp 18686 18687 4146
= 9 0
nz 8
law 18690
s 18
= 18692 1
+ 17 6
= 1 18694
addS 5 1
law 18696
refl 18679
law 18698
subst 18695 18679 9 18697 18699
subst 18693 18679 0 1934 18700
mp 18689 18691 18701
intro 18702
dne 18703
intro 18704
intro 18705
gen 18706
mp 18684 18688 18707
gen 18708
mp 224 18678 18709
intro 18710
spec 9280 1 9281
spec 4283 5 18712
spec 10360 1 10361
mp 113 18714 1934
mp 192 18715 1934
mp 191 18713 18716
mp 209 18717 1934
mp 11458 11459 18718
intro 18719
dne 18720
intro 18721
intro 18722
gen 18723
gen 18724
mp 220 18711 18725
intro 18726
mp 197 17426 1934
spec 1679 1 1934
+ 638 5
= 18730 1
= 1 138
refl 140
law 18733
subst 18732 140 17 1934 18734
subst 1780 17 140 18735 5497
= 18730 133
+ 51 2146
+ 117 198
+ 132 6
= 1 18740
= 18740 1
+ 132 5392
= 18743 1
+ 51 2170
= 18745 309
refl 8506
law 18747
subst 18746 118 2146 18578 18748
+ 132 309
+ 51 133
= 18750 18751
spec 13884 51 13885
spec 18752 1 18753
subst 18744 8506 18738 18749 18754
= 18740 133
refl 18739
law 18757
subst 18756 198 309 4477 18758
subst 18742 8505 18738 18755 18759
subst 18741 18739 18738 18760 18758
+ 5368 1
+ 5370 5
= 18763 1
+ 5370 1
= 18765 18751
spec 15400 117 15401
spec 18766 1 18767
subst 18764 8506 18738 18749 18768
= 18730 13
refl 742
law 18771
subst 18770 376 5368 5427 18772
subst 18731 18762 18738 18769 18773
subst 18731 18738 18739 18761 18774
subst 18737 198 5 16665 18775
subst 18731 140 17 18736 18776
mp 4274 18729 18777
intro 18778
mp 1681 1934 18779
intro 18780
gen 18781
mp 201 18728 18782
intro 18783
dne 18784
mp 4277 1934 18785
intro 18786
= 117 118
subst 18788 0 1 4561 8231
subst 9563 25 5 1934 18789
mp 37 1934 18790
intro 18791
dne 18792
mp 4277 1934 18793
intro 18794
mp 197 18787 18795
intro 18796
dne 18797
mp 4277 1934 18798
intro 18799
gen 18800
mp 112 1934 18801
intro 18802
dne 18803
intro 18804
intro 18805
gen 18806
gen 18807
mp 216 18727 18808
intro 18809
imp 191 89
= 8 173
imp 18812 89
all 18813
imp 18814 89
imp 18811 18815
all 18816
imp 211 18817
all 18818
imp 102 89
imp 18820 1666
all 18821
ind 211
mp 102 1934 4289
intro 18824
dne 18825
intro 18826
gen 18827
mp 18822 18823 18828
= 25 376
imp 18830 89
all 18831
imp 18832 89
spec 180 1 1934
spec 179 17 18834
spec 18389 1 1934
= 639 6
imp 18837 89
all 18838
imp 18839 89
imp 712 18840
spec 180 17 1934
spec 18841 1 18842
mp 126 18843 1934
subst 9277 198 5 16665 18844
mp 4277 1934 18845
intro 18846
mp 365 18836 18847
mp 357 18835 18848
subst 17811 198 5 16665 18849
mp 18833 1934 18850
intro 18851
gen 18852
mp 201 18728 18853
intro 18854
dne 18855
mp 18815 1934 18856
intro 18857
spec 102 6 1934
subst 17741 0 1 4561 18859
mp 18815 1934 18860
intro 18861
mp 197 18858 18862
intro 18863
dne 18864
intro 18865
gen 18866
intro 18867
gen 18868
mp 18819 18829 18869
mp 212 18810 18870
intro 18871
imp 18681 89
= 6 198
imp 18874 89
all 18875
imp 18876 89
imp 18873 18877
imp 203 18878
all 18879
= 0 198
imp 18881 89
all 18882
imp 18883 89
imp 1471 18884
ind 203
dne 6638
intro 18887
mp 18885 18886 18888
= 198 198
spec 18875 1 1934
refl 198
law 18892
mp 18890 18891 18893
intro 18894
intro 18895
intro 18896
gen 18897
mp 18880 18889 18898
mp 204 18872 18899
intro 18900
mp 191 18713 1934
spec 115 1 1934
spec 114 5 18903
subst 1624 5 1 1934 6475
mp 1868 18904 18905
mp 209 18902 18906
mp 11458 11459 18907
intro 18908
intro 18909
gen 18910
gen 18911
mp 195 18901 18912
intro 18913
nz 1
law 18915
= 18679 4456
+ 1 6
= 18918 4454
= 6 0
imp 18919 18920
+ 1 173
= 18922 13
= 173 5
imp 18923 18924
all 18925
spec 46 198 1934
spec 18926 0 18927
spec 18921 5 18928
= 18694 1
= 1 8225
refl 4456
law 18932
subst 18931 4456 5 15959 18933
subst 15938 5 4456 18934 1934
+ 17 5392
= 18936 1
+ 17 309
= 18938 15947
spec 13728 51 13729
spec 18939 1 18940
subst 18937 14892 15935 15945 18941
= 18694 25
subst 18943 198 309 4477 18699
subst 18930 14891 15935 18942 18944
subst 18930 15935 7 15974 18945
subst 18930 7 4456 18935 18946
mp 18917 18929 18947
mp 18681 18916 18948
mp 89 1934 18949
intro 18950
gen 18951
mp 184 1934 18952
intro 18953
dne 18954
intro 18955
gen 18956
mp 187 18914 18957
intro 18958
spec 18084 1 1934
= 2399 198
= 1 140
refl 25
law 18963
subst 18962 25 5 1934 18964
subst 1624 5 25 18965 6475
= 2399 1
+ 51 42
s 25
= 1 2400
= 2400 1
+ 42 51
+ 5 117
+ 18973 51
= 18974 1
+ 1 8452
spec 14893 17 14895
+ 1 8479
+ 5 5403
= 18979 8
refl 18978
law 18981
subst 18980 8479 8452 8480 18982
+ 18973 1
= 18984 13726
spec 22 17 13437
spec 18985 51 18986
subst 18975 18978 18976 18983 18987
subst 18975 18976 18968 18977 18988
s 42
= 1 18974
+ 42 0
s 18992
+ 18973 0
s 18994
= 18995 198
add0 42
law 18997
refl 18993
law 18999
subst 18996 18992 42 18998 19000
addS 42 0
law 19002
subst 18975 18993 18990 19001 19003
refl 18972
law 19005
subst 18991 18972 18990 19004 19006
= 2400 198
spec 2157 1 2158
refl 18969
law 19010
subst 19008 25 42 19009 19011
subst 18971 18990 18972 19007 19012
subst 18971 18972 18968 18989 19013
subst 18970 18969 18968 19014 19011
+ 5368 5
= 19016 1
+ 51 140
= 19018 309
refl 15947
law 19020
subst 19019 25 42 19009 19021
= 18762 8506
spec 15400 17 15401
spec 19023 1 19024
subst 19017 15947 18968 19022 19025
= 2399 13
refl 174
law 19028
subst 19027 173 8452 8494 19029
subst 18967 15946 18968 19026 19030
subst 18967 18968 18969 19015 19031
subst 18961 25 5 18966 19032
mp 175 18960 19033
intro 19034
mp 18086 1934 19035
intro 19036
gen 19037
mp 112 1934 19038
intro 19039
dne 19040
intro 19041
gen 19042
gen 19043
mp 181 18959 19044
intro 19045
spec 135 1 1934
+ 118 5
= 19048 18
= 5514 118
= 2170 117
imp 19050 19051
= 10910 8
= 10909 5
imp 19053 19054
all 19055
spec 40 118 1934
spec 19056 17 19057
spec 19052 5 19058
+ 2170 17
= 19060 1
+ 1 18973
+ 138 5
= 1 19063
= 19063 1
+ 8447 5
= 19066 1
+ 5 2146
spec 32 117 13744
+ 17 2170
= 19070 25
refl 13726
law 19072
subst 19071 118 2146 18578 19073
+ 8447 1
+ 17 133
= 19075 19076
spec 13395 117 13396
spec 19077 1 19078
subst 19067 13726 19068 19074 19079
subst 19067 19068 19062 19069 19080
= 19063 13
spec 5405 5 5406
refl 164
law 19084
subst 19082 140 18973 19083 19085
subst 19065 18984 19062 19081 19086
subst 19064 164 19062 19087 19085
+ 2146 5
+ 18500 17
= 19090 1
+ 1 140
+ 5 138
= 19093 8
refl 19092
law 19095
subst 19094 140 18973 19083 19096
+ 18500 1
= 19098 8509
spec 22 117 13437
spec 19099 5 19100
subst 19091 19092 19062 19097 19101
= 19060 42
refl 19048
law 19104
subst 19103 118 2146 18578 19105
subst 19061 19089 19062 19102 19106
subst 19061 19062 164 19088 19107
subst 19061 164 18 1934 19108
mp 19049 19059 19109
mp 119 19047 19110
intro 19111
mp 137 1934 19112
intro 19113
gen 19114
mp 167 1934 19115
intro 19116
dne 19117
intro 19118
gen 19119
gen 19120
gen 19121
mp 172 19046 19122
intro 19123
= 5311 151
imp 19125 89
all 19126
imp 19127 89
= 5322 1128
imp 19129 89
all 19130
imp 19131 89
+ 2143 1418
+ 1128 19133
= 19134 151
spec 19130 19133 1934
+ 5227 64
+ 1948 19137
= 19138 1048
= 1 13283
refl 552
law 19141
subst 19140 552 132 1934 19142
subst 2031 132 552 19143 12249
* 13283 5
+ 5227 19145
+ 1948 19146
* 13283 1
= 19147 19148
= 1 2170
refl 118
law 19151
subst 19150 118 17 1934 19152
subst 1780 17 118 19153 5497
= 19147 1
+ 2143 874
+ 7573 19156
+ 64 19157
* 552 118
* 13283 2170
= 1 19160
= 19160 1
+ 5 272
* 19163 2146
+ 17 589
* 19165 18500
= 19166 1
+ 64 2143
+ 7573 874
+ 19168 19169
+ 4868 5227
+ 927 9805
+ 19171 19172
= 19173 1
+ 2143 19169
+ 64 19175
+ 5227 19172
+ 4868 19177
= 19178 14121
+ 5227 13365
+ 927 5228
= 19180 19181
spec 16372 7573 16373
spec 19182 874 19183
refl 19176
law 19185
subst 19179 19175 19157 19184 19186
+ 19171 1
= 19188 18600
spec 14231 2143 14232
spec 19189 19169 19190
subst 19174 19176 19158 19187 19191
* 5 2146
* 272 2146
+ 19193 19194
* 17 18500
* 589 18500
+ 19196 19197
= 19198 1
+ 19168 19194
+ 19171 19197
= 19201 19188
= 19197 1
+ 1273 1128
+ 2329 1948
= 19205 1
+ 7573 1128
+ 927 1948
= 19208 13365
spec 13953 117 13954
refl 19207
law 19211
subst 19209 1128 874 19210 19212
+ 1 1948
= 19205 19214
refl 19204
law 19216
subst 19215 1273 7573 13955 19217
subst 19206 19207 19169 19213 19218
spec 5808 1 5809
spec 2331 117 19220
subst 19203 19204 19169 19219 19221
refl 19200
law 19223
subst 19202 19194 19169 19222 19224
+ 1 19197
= 19198 19226
= 19196 1
+ 59 2143
+ 69 5227
= 19230 5229
refl 19229
law 19232
subst 19231 59 64 15445 19233
spec 13505 1 13506
spec 72 117 19235
subst 19228 19229 19168 19234 19236
refl 19195
law 19238
subst 19227 19193 19168 19237 19239
subst 19199 19200 19170 19225 19240
* 19165 1
+ 70 1544
= 19242 19243
* 140 1
+ 331 59
= 19245 19246
all 19247
spec 80 5 1934
spec 19248 272 19249
spec 19244 2146 19250
subst 19167 19195 19170 19241 19251
subst 19167 19170 19158 19192 19252
* 19163 118
* 19165 2170
= 19255 19242
refl 19254
law 19257
subst 19256 118 2146 18578 19258
* 1 2170
= 19160 19260
spec 13597 5 13598
refl 19159
law 19263
subst 19261 552 19163 19262 19264
subst 19162 19254 19164 19259 19265
subst 19162 19164 19158 19253 19266
subst 19161 19159 19158 19267 19264
+ 7573 2143
+ 64 19269
+ 874 19270
+ 927 5227
+ 4868 19272
+ 9805 19273
= 19274 1
+ 874 19269
+ 64 19276
+ 9805 19272
+ 4868 19278
= 19279 14121
= 19278 1
+ 874 2143
+ 7573 19282
+ 9805 5227
+ 927 19284
= 19285 13365
+ 9805 1
+ 1 9805
= 19287 19288
spec 15 874 1934
spec 19289 2143 19290
refl 19283
law 19292
subst 19286 19282 19156 19291 19293
+ 9805 13365
+ 927 19287
= 19295 19296
+ 9832 8
+ 9832 1
+ 5 19299
= 19298 19300
all 19301
spec 34 874 1934
spec 19302 7573 19303
spec 19297 2143 19304
subst 19281 19283 19157 19294 19305
refl 19277
law 19307
subst 19280 19276 19157 19306 19308
+ 9805 14121
+ 4868 19287
= 19310 19311
spec 19302 64 19303
spec 19312 19269 19313
subst 19275 19277 19158 19309 19314
* 552 1
+ 2143 19316
+ 874 19317
+ 9805 19146
= 19319 19287
= 19146 1
+ 64 7573
+ 2143 19322
+ 4868 927
+ 5227 19324
= 19325 1
+ 2143 7573
+ 64 19327
+ 5227 927
+ 4868 19329
= 19330 14121
spec 5230 7573 5231
refl 19328
law 19333
subst 19331 19327 19269 19332 19334
spec 18601 7573 18602
subst 19326 19328 19270 19335 19336
= 19146 5228
= 19145 1
* 19163 1
* 19165 5
= 19341 1
+ 59 1273
+ 69 2329
= 19344 1
+ 64 1273
+ 4868 2329
= 19347 14121
refl 19346
law 19349
subst 19348 1273 7573 13955 19350
= 19344 5778
refl 19343
law 19353
subst 19352 59 64 15445 19354
subst 19345 19346 19322 19351 19355
spec 19244 1 19250
subst 19342 19343 19322 19356 19357
= 19145 64
refl 19316
law 19360
subst 19359 552 19163 19262 19361
subst 19339 19340 19322 19358 19362
refl 19317
law 19364
subst 19338 19316 19322 19363 19365
subst 19321 19323 19270 19337 19366
refl 19318
law 19368
subst 19320 19317 19270 19367 19369
+ 1 19146
= 19147 19371
+ 1128 19317
refl 19373
law 19374
subst 19372 1128 874 19210 19375
subst 19155 19318 19271 19370 19376
subst 19155 19271 19158 19315 19377
subst 19155 19158 19159 19268 19378
subst 19149 118 17 19154 19379
subst 19139 552 132 19144 19380
mp 19135 19136 19381
intro 19382
mp 19132 1934 19383
intro 19384
gen 19385
mp 121 1934 19386
intro 19387
dne 19388
mp 19128 1934 19389
intro 19390
gen 19391
mp 136 1934 19392
intro 19393
dne 19394
intro 19395
intro 19396
gen 19397
gen 19398
gen 19399
gen 19400
mp 163 19124 19401
intro 19402
+ 2368 1
= 19404 138
imp 19405 89
all 19406
imp 19407 89
+ 1131 1
= 19409 2368
imp 19410 89
all 19411
imp 19412 89
+ 2368 8
= 19414 138
spec 19411 8 1934
+ 1131 18
= 19417 2146
+ 13283 1
= 19417 19419
= 19417 1
+ 5 8501
+ 1 19422
+ 552 118
+ 13283 2170
= 1 19425
= 19425 1
+ 19163 2146
+ 19165 18500
= 19429 1
+ 1 8501
+ 5 19431
spec 32 8501 13744
+ 272 2146
+ 5 19434
+ 589 18500
+ 17 19436
= 19437 25
= 19436 1
+ 1 2368
+ 5 1131
= 19441 8
spec 13597 117 13598
refl 19440
law 19444
subst 19442 2368 8501 19443 19445
+ 596 8
+ 5 2830
= 19447 19448
all 19449
spec 34 272 1934
spec 19450 1 19451
spec 8471 117 19452
subst 19439 19440 19431 19446 19453
refl 19435
law 19455
subst 19438 19434 19431 19454 19456
+ 19165 1
+ 17 1493
= 19458 19459
spec 13395 272 13396
spec 19460 2146 19461
subst 19430 19435 19432 19457 19462
subst 19430 19432 19423 19433 19463
+ 19163 118
+ 19165 2170
= 19466 19458
refl 19465
law 19468
subst 19467 118 2146 18578 19469
+ 1 2170
= 19425 19471
refl 19424
law 19473
subst 19472 552 19163 19262 19474
subst 19427 19465 19428 19470 19475
subst 19427 19428 19423 19464 19476
subst 19426 19424 19423 19477 19474
+ 8501 13
+ 132 589
+ 19480 13446
= 19481 1
+ 1 19163
+ 117 19483
+ 5 19165
+ 132 19485
= 19486 1
+ 117 19163
+ 1 19488
+ 132 19165
+ 5 19490
= 19491 8
+ 132 25
= 19493 19076
spec 13884 5 13885
spec 19494 272 19495
refl 19489
law 19497
subst 19492 19488 19422 19496 19498
spec 8510 19163 13892
subst 19487 19489 19423 19499 19500
+ 272 13
+ 117 19502
+ 589 13446
+ 132 19504
= 19505 133
= 19504 1
+ 1 552
+ 5 13283
= 19509 8
refl 19508
law 19511
subst 19510 552 19163 19262 19512
spec 8471 5 19452
subst 19507 19508 19483 19513 19514
refl 19503
law 19516
subst 19506 19502 19483 19515 19517
+ 19480 1
+ 132 1493
= 19519 19520
= 5525 13881
all 19522
spec 23 117 1934
spec 19523 272 19524
spec 19521 13 19525
subst 19482 19503 19484 19518 19526
subst 19482 19484 19423 19501 19527
+ 8501 8
+ 19480 18
= 19530 19519
refl 19529
law 19532
subst 19531 8 13 13686 19533
+ 1 18
= 19417 19535
refl 19414
law 19537
subst 19536 2368 8501 19443 19538
subst 19421 19529 19479 19534 19539
subst 19421 19479 19423 19528 19540
subst 19421 19423 19424 19478 19541
subst 19420 118 17 19154 19542
subst 19418 552 132 19144 19543
mp 19415 19416 19544
intro 19545
mp 19413 1934 19546
intro 19547
gen 19548
mp 121 1934 19549
intro 19550
dne 19551
mp 19408 1934 19552
intro 19553
gen 19554
mp 136 1934 19555
intro 19556
dne 19557
intro 19558
intro 19559
gen 19560
gen 19561
gen 19562
gen 19563
mp 150 19403 19564
intro 19565
= 8508 17
spec 3878 8 1934
+ 272 18
= 19569 1
= 19569 13
= 1 10909
subst 19572 2170 117 1934 11031
subst 1787 117 2170 19573 4933
+ 1 18500
+ 10909 5
= 1 19576
= 19576 1
+ 11214 5
= 19579 1
+ 5 5404
spec 32 132 13744
+ 17 552
= 19583 25
spec 8460 1 8461
refl 8509
law 19586
subst 19584 133 5404 19585 19587
+ 11214 1
+ 17 1334
= 19589 19590
spec 13395 132 13396
spec 19591 1 19592
subst 19580 8509 19581 19588 19593
subst 19580 19581 19575 19582 19594
= 19576 13
spec 8460 5 8461
refl 5514
law 19598
subst 19596 2170 18500 19597 19599
subst 19578 19098 19575 19595 19600
subst 19577 5514 19575 19601 19599
+ 132 13
+ 272 13446
= 19604 1
+ 5 10909
= 19606 8
refl 19471
law 19608
subst 19607 2170 18500 19597 19609
spec 8472 1 8473
spec 13883 5 19611
subst 19605 19471 19575 19610 19612
= 19569 1334
refl 8508
law 19615
subst 19614 8 13 13686 19616
subst 19570 19603 19575 19613 19617
subst 19570 19575 5514 19602 19618
subst 19571 2170 117 19574 19619
subst 19570 118 17 19154 19620
mp 19567 19568 19621
intro 19622
mp 3880 1934 19623
intro 19624
gen 19625
mp 121 1934 19626
intro 19627
dne 19628
mp 1319 1934 19629
intro 19630
gen 19631
mp 121 1934 19632
intro 19633
dne 19634
intro 19635
intro 19636
gen 19637
gen 19638
gen 19639
mp 131 19566 19640
intro 19641
= 4456 1
spec 111 0 1934
= 8225 1
subst 19645 5 1 1934 15959
mp 19643 19644 19646
intro 19647
intro 19648
gen 19649
gen 19650
mp 116 19642 19651
intro 19652
= 4448 198
spec 105 51 1934
= 1 6
subst 19656 198 309 4477 18893
subst 4453 309 198 19657 4450
mp 19654 19655 19658
intro 19659
gen 19660
mp 108 19653 19661
intro 19662
spec 100 1 1934
spec 3 1 1934
mp 3 19664 19665
intro 19666
gen 19667
mp 103 19663 19668
intro 19669
= 4454 1
spec 95 0 1934
mp 19671 19672 4460
intro 19673
gen 19674
mp 98 19670 19675
intro 19676
* 1 0
= 19678 0
spec 90 0 1934
mul0 1
law 19681
mp 19679 19680 19682
intro 19683
gen 19684
mp 93 19677 19685
intro 19686
* 69 198
* 17 226
= 19688 19689
imp 84 19690
all 19691
* 59 0
* 5 19678
= 19693 19694
ind 84
* 69 0
= 19697 1
* 5 0
* 17 0
= 19700 70
= 1 19699
refl 19678
law 19703
subst 19702 19678 0 19682 19704
refl 19699
law 19706
subst 19701 0 19678 19705 19707
= 1 19700
mul0 5
law 19710
subst 19709 19699 0 19711 19707
subst 2122 19699 19694 19708 19712
mul0 59
law 19714
subst 19698 0 19694 19713 19715
mp 19695 19696 19716
* 426 6
= 19718 1
+ 82 69
* 426 5
+ 19721 426
= 19722 1
+ 83 69
+ 16587 426
= 19725 1
+ 59 5
* 17 19727
+ 69 17
* 117 19729
= 19730 331
= 1 18474
mulS 5 1
law 19733
refl 226
law 19735
subst 19732 226 19727 19734 19736
refl 19728
law 19738
subst 19731 19727 226 19737 19739
= 1 19730
+ 69 1
* 117 19742
+ 16587 331
= 19743 19744
spec 14295 59 14296
spec 19745 5 19746
subst 19741 19728 19724 19747 19739
subst 19726 19728 19689 19740 19748
= 19722 15741
refl 19720
law 19751
subst 19750 82 83 1934 19752
subst 19723 19724 19689 19749 19753
mulS 69 1
law 19755
subst 19719 19720 19689 19754 19756
intro 19757
gen 19758
mp 19692 19717 19759
gen 19760
gen 19761
mp 87 19687 19762
intro 19763
* 2289 5
= 19765 1
* 1 18
* 5 2289
= 19768 1
+ 1369 64
+ 2143 4868
= 19771 1
+ 70 64
+ 153 4868
+ 153 1
= 19774 19775
spec 66 1 1934
spec 65 5 19777
refl 19773
law 19779
subst 19776 64 59 19778 19780
= 19771 18554
spec 65 17 19777
refl 19770
law 19784
subst 19782 1369 70 19783 19785
subst 19772 19773 77 19781 19786
* 5 118
+ 2143 59
= 19788 19789
spec 73 17 13541
spec 19790 5 19791
subst 19769 19770 77 19787 19792
* 2289 1
* 1 2289
= 19794 19795
spec 66 18 1934
spec 19796 1 19797
subst 19766 19767 77 19793 19798
gen 19799
gen 19800
gen 19801
mp 81 19764 19802
intro 19803
* 17 18679
+ 69 225
= 19805 19806
imp 72 19807
all 19808
* 5 4454
+ 59 19699
= 19810 19811
ind 72
* 17 4456
= 19814 1
= 69 1
+ 59 0
+ 69 0
= 19818 19742
refl 19817
law 19820
subst 19819 0 19699 19712 19821
= 1 19818
add0 59
law 19824
subst 19823 19817 59 19825 19821
subst 19816 19817 19811 19822 19826
= 19814 70
refl 19810
law 19829
subst 19828 4454 1 4460 19830
subst 19815 59 19811 19827 19831
mp 19812 19813 19832
* 117 18694
= 19834 1
* 17 9
* 117 18692
= 19837 1
+ 68 17
* 117 18
+ 19840 117
= 19841 1
+ 71 17
+ 426 153
+ 19844 117
= 19845 1
+ 70 17
+ 69 19847
+ 153 117
+ 426 19849
+ 426 1
= 19850 19851
mulS 17 1
law 19853
subst 18395 225 19847 19854 18397
refl 19848
law 19856
subst 19852 19847 225 19855 19857
+ 19844 1
+ 426 19775
= 19859 19860
+ 7568 5
+ 19862 1
+ 7568 8
= 19863 19864
all 19865
spec 23 69 1934
spec 19866 70 19867
spec 19861 17 19868
subst 19846 19848 19806 19858 19869
= 19841 2146
refl 19839
law 19872
subst 19871 68 71 1934 19873
subst 19842 19843 19806 19870 19874
mulS 17 8
law 19876
subst 19838 19839 19806 19875 19877
= 19834 331
refl 19805
law 19880
subst 19879 18679 9 18697 19881
subst 19835 19836 19806 19878 19882
intro 19883
gen 19884
mp 19809 19833 19885
gen 19886
gen 19887
mp 75 19804 19888
intro 19889
= 226 17448
imp 65 19891
all 19892
= 19678 48
ind 65
= 19699 1
* 0 5
= 1 19897
spec 49 1 1934
refl 48
law 19900
subst 19898 48 0 19899 19901
subst 19896 0 48 19902 19682
mp 19894 19895 19903
= 18474 1
= 19729 1
+ 64 5
* 6 17
= 1 19908
spec 62 1 1934
spec 61 5 19910
refl 17448
law 19912
subst 19909 17448 19907 19911 19913
= 19729 42
refl 19727
law 19916
subst 19915 59 64 1934 19917
subst 19906 19907 17448 19914 19918
subst 19905 19727 17448 19919 19734
intro 19920
gen 19921
mp 19893 19904 19922
gen 19923
mp 67 19890 19924
intro 19925
* 6 198
+ 226 198
= 19927 19928
imp 61 19929
all 19930
+ 19678 0
= 17567 19932
ind 61
= 17571 1
+ 19699 0
= 1 19936
add0 19678
law 19938
refl 19932
law 19940
subst 19937 19932 19678 19939 19941
subst 2122 19678 19932 19942 19705
subst 19935 0 19932 19943 17575
mp 19933 19934 19944
* 173 6
= 19946 1
+ 16186 173
= 19948 1
+ 60 6
+ 69 5
+ 19951 173
= 19952 1
+ 60 5
s 19954
+ 19951 17
s 19956
= 19957 1
+ 19727 1
s 19959
+ 19729 5
s 19961
= 19962 1
+ 19727 198
+ 19729 6
= 19965 18918
refl 19964
law 19967
subst 19966 19727 226 19737 19968
= 1 19965
addS 19727 1
law 19971
subst 19970 19964 19960 19972 19968
subst 19963 19964 19928 19969 19973
= 19957 198
+ 19951 1
+ 19742 5
= 19976 19977
+ 522 1
+ 19851 5
= 19979 19980
all 19981
spec 29 59 1934
spec 19982 1 19983
spec 19978 5 19984
refl 19955
law 19986
subst 19975 19954 19959 19985 19987
subst 19958 19960 19928 19974 19988
addS 60 5
law 19990
subst 19953 19955 19928 19989 19991
= 19948 18922
subst 19993 58 60 1934 17695
subst 19949 19950 19928 19992 19994
mulS 6 1
law 19996
subst 19947 17693 19928 19995 19997
intro 19998
gen 19999
mp 19931 19945 20000
gen 20001
mp 63 19926 20002
intro 20003
* 51 198
= 20005 198
imp 56 20006
all 20007
* 51 0
= 20009 0
ind 56
mul0 51
law 20012
mp 20010 20011 20013
* 51 6
= 20015 1
+ 55 51
+ 238 51
= 20018 1
+ 55 0
s 20020
+ 238 0
s 20022
= 20023 1
subst 4470 55 1 1934 4472
= 20023 198
add0 55
law 20027
refl 20021
law 20029
subst 20026 20020 55 20028 20030
subst 20024 4438 198 20025 20031
addS 55 0
law 20033
subst 20019 20021 198 20032 20034
mulS 51 1
law 20036
subst 20016 20017 198 20035 20037
intro 20038
gen 20039
mp 20008 20014 20040
mp 57 20004 20041
intro 20042
= 13488 1
+ 19678 1
+ 19699 5
= 20046 1
= 20046 13
refl 20045
law 20049
subst 20048 19678 0 19682 20050
subst 20047 2 1 19665 20051
mulS 1 0
law 20053
subst 20044 20045 1 20052 20054
gen 20055
mp 54 20043 20056
intro 20057
* 0 198
= 20059 0
imp 49 20060
all 20061
* 0 0
= 20063 0
ind 49
mul0 0
law 20066
mp 20064 20065 20067
* 0 6
= 20069 1
+ 48 0
+ 19897 0
= 20072 1
add0 48
law 20074
subst 20073 48 0 1934 20075
mulS 0 1
law 20077
subst 20070 20071 0 20076 20078
intro 20079
gen 20080
mp 20062 20068 20081
mp 50 20058 20082
intro 20083
= 118 25
imp 20085 3328
= 133 8
imp 20087 5969
all 20088
spec 40 17 1934
spec 20089 5 20090
spec 20086 1 20091
= 140 1
= 18973 1
spec 14 5 4449
subst 20094 13 8 20095 1934
subst 20093 42 8 20096 19009
mp 36 20092 20097
intro 20098
gen 20099
gen 20100
gen 20101
mp 47 20084 20102
intro 20103
+ 17 198
= 20105 18679
imp 20106 37
imp 38 20107
all 20108
= 4456 4454
imp 20110 109
ind 38
subst 19645 4454 1 4460 1934
subst 4559 4456 1 20113 18934
intro 20114
mp 20111 20112 20115
= 18969 9
inj 25 8
law 20118
+ 117 6
= 20120 1
subst 20121 18679 9 18697 1934
= 1 20120
addS 17 1
law 20124
refl 20105
law 20126
subst 20123 20105 18969 20125 20127
subst 18971 20105 9 20122 20128
mp 20117 20119 20129
mp 36 1934 20130
intro 20131
intro 20132
gen 20133
mp 20109 20116 20134
gen 20135
gen 20136
mp 41 20104 20137
intro 20138
+ 117 18
= 20140 1
+ 2289 5
= 20142 1
+ 13446 1
+ 5579 1
= 20145 14148
spec 13395 17 13396
spec 20146 1 20147
= 20142 13
spec 2157 5 2158
refl 19
law 20151
subst 20149 18 13446 20150 20152
subst 20143 20144 31 20148 20153
= 1 20142
+ 2289 1
= 20156 14147
spec 8527 5 8528
spec 20157 1 20158
subst 20155 19 20 20159 20152
subst 20141 19 31 20154 20160
gen 20161
gen 20162
gen 20163
mp 35 20139 20164
intro 20165
+ 17 13
+ 140 17
= 1 20168
spec 8527 1 8528
spec 13394 5 20170
refl 26
law 20172
subst 20169 26 20167 20171 20173
= 20140 118
refl 20
law 20176
subst 20175 8 13 13686 20177
subst 20141 20167 26 20174 20178
subst 20143 20 26 20179 20159
gen 20180
gen 20181
gen 20182
mp 30 20166 20183
intro 20184
+ 18 198
+ 17 18679
= 20186 20187
imp 21 20188
all 20189
+ 8 0
+ 5 4454
= 20191 20192
ind 21
+ 18 0
= 20195 1
= 18 25
= 1 4456
refl 4454
law 20199
subst 20198 4454 1 4460 20200
refl 8
law 20202
subst 20197 1 4454 20201 20203
add0 8
law 20205
subst 20196 8 20192 20204 20206
mp 20193 20194 20207
+ 2289 6
= 20209 1
s 19
s 20142
= 20212 1
s 20
s 20140
= 20215 1
+ 17 9
+ 117 18692
= 20218 118
refl 20217
law 20220
subst 20219 9 18679 18700 20221
= 1 20218
addS 17 8
law 20224
subst 20223 20217 20214 20225 20221
subst 20216 20217 20187 20222 20226
= 20212 198
refl 20211
law 20229
subst 20228 19 20 1934 20230
subst 20213 20214 20187 20227 20231
addS 18 1
law 20233
subst 20210 20211 20187 20232 20234
intro 20235
gen 20236
mp 20190 20208 20237
gen 20238
gen 20239
mp 24 20185 20240
intro 20241
= 18679 15930
imp 14 20243
all 20244
= 4454 2
ind 14
= 1 5515
refl 2
law 20249
subst 20248 2 1 19665 20250
subst 19643 1 2 20251 4460
mp 20246 20247 20252
s 13
= 1 15933
spec 11 1 1934
spec 10 5 20256
subst 20255 15930 20254 20257 15980
= 18692 198
refl 9
law 20260
subst 20259 8 13 1934 20261
subst 18693 20254 15930 20258 20262
subst 18930 9 15930 20263 18697
intro 20264
gen 20265
mp 20245 20253 20266
gen 20267
mp 16 20242 20268
intro 20269
+ 6 198
s 18679
= 20271 20272
imp 10 20273
all 20274
+ 198 0
= 20276 4455
ind 10
+ 6 0
= 20279 1
subst 18874 1 4454 20201 18893
add0 198
law 20282
subst 20280 198 4455 20281 20283
mp 20277 20278 20284
+ 173 6
= 20286 1
s 7
s 15936
= 20289 1
s 9
s 18692
= 20292 198
refl 20291
law 20294
subst 20293 9 18679 18700 20295
= 20289 198
refl 20288
law 20298
subst 20297 7 9 1934 20299
subst 20290 20291 20272 20296 20300
addS 6 1
law 20302
subst 20287 20288 20272 20301 20303
intro 20304
gen 20305
mp 20275 20285 20306
gen 20307
mp 12 20270 20308
intro 20309
+ 0 198
= 20311 198
imp 3 20312
all 20313
= 2131 0
ind 3
mp 20315 20316 2133
+ 0 6
= 20318 1
s 2
s 5515
= 20321 198
refl 20320
law 20323
subst 20322 2 1 1934 20324
addS 0 1
law 20326
subst 20319 20320 198 20325 20327
intro 20328
gen 20329
mp 20314 20317 20330
mp 4 20310 20331"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 5 result11
    (link Peanis.Theory.pa target part11.rest 6 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((n1 = 0) → False) → ((((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → (∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((((n0 * n2) + n1) = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = ((n0 * n2) + n1)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((((n0 * n2) + n1) = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (n3 = 0)))) → (((∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((((n0 * n2) + n1) = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = ((n0 * n2) + n1)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((((n0 * n2) + n1) = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (n3 = 0))) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((n1 = 0) → False) → (((((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((((n0 * n2) + n1) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = ((n0 * n2) + n1)))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((((n0 * n2) + n1) = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → False) → (n3 = 0))) → (n3 = 0)))) → ((∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((((n0 * n2) + n1) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = ((n0 * n2) + n1)))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((((n0 * n2) + n1) = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → False) → (n3 = 0))) → (n3 = 0))) ∧ (∃ n3 : Nat, ((n0 * n3) = n1)))) → False)))))) :=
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
