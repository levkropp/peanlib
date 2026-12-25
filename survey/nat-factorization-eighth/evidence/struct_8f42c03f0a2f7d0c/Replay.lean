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
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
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
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
v n2
* 3 28
+ 34 1
= 33 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 32 40
imp 41 7
s 33
+ 43 3
v n8
= 44 45
imp 46 7
all 47
imp 48 7
s 11
+ 50 3
v n3
* 43 52
s 53
= 51 54
imp 55 7
all 56
imp 57 7
* 3 54
+ 59 11
= 5 60
imp 61 7
all 62
imp 63 7
imp 64 7
imp 58 65
imp 66 7
v n10
* 11 68
s 69
+ 70 3
s 43
* 72 52
s 73
= 71 74
imp 75 7
all 76
imp 77 7
* 3 74
+ 79 69
= 5 80
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
imp 67 87
imp 49 88
all 89
all 90
s 5
+ 92 3
v n6
s 94
* 95 11
s 96
= 93 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 5
= 33 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 91 111
imp 112 7
imp 113 7
imp 42 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
v n7
= 44 123
imp 124 7
all 125
imp 126 7
v n9
* 11 128
s 129
+ 130 3
= 131 74
imp 132 7
all 133
imp 134 7
+ 79 129
= 5 136
imp 137 7
all 138
imp 139 7
imp 140 7
imp 135 141
imp 142 7
imp 67 143
imp 127 144
all 145
all 146
s 52
+ 148 3
s 13
* 150 11
s 151
= 149 152
imp 153 7
all 154
imp 155 7
* 3 152
+ 157 52
= 33 158
imp 159 7
all 160
imp 161 7
imp 162 7
imp 156 163
imp 164 7
imp 165 7
imp 147 166
imp 167 7
imp 168 7
imp 42 169
imp 170 7
imp 171 7
all 172
imp 173 7
imp 174 7
all 175
imp 176 7
= 11 3
imp 177 178
imp 122 179
all 180
all 181
= 4 13
imp 183 7
all 184
imp 185 7
= 12 94
imp 187 7
all 188
imp 189 7
= 3 13
imp 19 191
imp 190 192
all 193
imp 194 7
imp 186 195
imp 196 7
+ 94 3
= 198 1
imp 199 7
all 200
imp 201 7
= 11 0
imp 202 203
= 5 0
imp 205 203
v n11
* 11 207
s 208
+ 209 3
= 210 74
imp 211 7
all 212
imp 213 7
+ 79 208
= 5 215
imp 216 7
all 217
imp 218 7
imp 219 7
imp 214 220
imp 221 7
imp 67 222
imp 127 223
all 224
all 225
imp 226 166
imp 227 7
imp 228 7
imp 42 229
imp 230 7
imp 231 7
all 232
imp 233 7
imp 234 7
all 235
imp 236 7
* 3 11
= 238 13
imp 239 7
imp 237 240
imp 241 7
imp 242 7
all 243
imp 244 7
= 4 94
imp 246 7
all 247
imp 248 7
imp 205 7
* 94 3
= 251 11
imp 252 7
all 253
imp 254 7
imp 255 7
imp 250 256
imp 249 257
imp 258 7
imp 245 259
imp 260 7
imp 261 7
imp 206 262
imp 263 7
imp 264 7
imp 204 265
imp 266 7
imp 267 7
all 268
imp 269 7
imp 197 270
imp 197 7
= 3 0
imp 272 273
imp 274 7
imp 271 275
imp 276 7
= 33 12
imp 277 278
all 279
imp 182 280
imp 26 281
all 282
all 283
all 284
all 285"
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
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 281
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 262 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 649 127
imp 924 89
all 925
imp 926 89
s 161
+ 928 1
= 929 163
imp 930 89
all 931
imp 932 89
imp 123 933
imp 328 934
imp 927 935
all 936
all 937
all 938
all 939
= 143 51
imp 941 89
all 942
imp 943 89
= 5 0
imp 944 945
= 17 0
imp 947 945
= 184 606
imp 949 89
all 950
imp 951 89
* 5 810
s 953
+ 954 1
= 955 288
imp 956 89
all 957
imp 958 89
+ 293 953
= 142 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 281 967
imp 952 968
all 969
all 970
* 650 5
s 972
= 752 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 127
= 17 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
imp 986 89
imp 971 987
imp 988 89
imp 989 89
imp 262 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
= 64 127
imp 999 89
imp 998 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
= 247 142
imp 1006 89
all 1007
imp 1008 89
imp 947 89
* 142 1
= 1011 5
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1010 1016
imp 1009 1017
imp 1018 89
imp 1005 1019
imp 1020 89
imp 1021 89
imp 948 1022
imp 1023 89
imp 1024 89
imp 946 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
all 1033
all 1034
= 70 5
imp 1036 89
all 1037
imp 1038 89
= 341 5
imp 1040 89
all 1041
imp 1042 89
imp 1039 1043
imp 345 1044
all 1045
all 1046
all 1047
* 5 599
s 1049
+ 1050 1
= 1051 288
imp 1052 89
all 1053
imp 1054 89
+ 293 1049
= 142 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 281 1063
imp 266 1064
all 1065
all 1066
= 752 249
imp 1068 89
all 1069
imp 1070 89
+ 254 127
= 17 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 1079 89
imp 1067 1080
imp 1081 89
imp 1082 89
imp 262 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 1 51
imp 1091 1092
all 1093
all 1094
= 752 889
imp 1096 89
all 1097
imp 1098 89
+ 894 127
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 1107 89
imp 883 1108
imp 1109 89
imp 1110 89
imp 262 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
* 5 777
s 1120
+ 1121 1
= 1122 288
imp 1123 89
all 1124
imp 1125 89
+ 293 1120
= 142 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1126 1132
imp 1133 89
imp 281 1134
imp 952 1135
all 1136
all 1137
imp 1138 987
imp 1139 89
imp 1140 89
imp 262 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
* 1 127
= 5 1150
imp 1151 89
imp 1149 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1119 1157
all 1158
all 1159
all 1160
= 649 973
imp 1162 89
all 1163
imp 1164 89
+ 978 142
= 17 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1165 1171
imp 1172 89
imp 1173 89
imp 1138 1174
imp 1175 89
imp 1176 89
imp 262 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1149 119
imp 1185 1186
all 1187
all 1188
all 1189
all 1190
imp 770 968
all 1192
all 1193
imp 1194 864
imp 1195 89
imp 1196 89
imp 262 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
+ 777 599
= 184 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 968
all 1211
all 1212
* 282 127
s 1214
+ 1215 1
+ 599 142
s 1217
* 1218 5
s 1219
= 1216 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 1214
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
imp 1233 89
imp 1213 1234
imp 1235 89
imp 1236 89
imp 262 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1205 1245
all 1246
all 1247
imp 875 1248
all 1249
all 1250
all 1251
= 184 777
imp 1253 89
all 1254
imp 1255 89
imp 1256 968
all 1257
all 1258
* 876 5
s 1260
= 649 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 142
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
imp 1274 89
imp 1259 1275
imp 1276 89
imp 1277 89
imp 262 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 998 1039
imp 1286 1287
imp 147 1288
all 1289
all 1290
all 1291
all 1292
all 1293
* 436 1
= 1295 163
imp 1296 89
all 1297
imp 1298 89
imp 1299 1039
imp 1010 1300
all 1301
all 1302
all 1303
= 247 282
imp 1305 89
all 1306
imp 1307 89
v n10
* 5 1309
s 1310
+ 1311 1
= 1312 288
imp 1313 89
all 1314
imp 1315 89
+ 293 1310
= 142 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1316 1322
imp 1323 89
imp 281 1324
imp 952 1325
all 1326
all 1327
imp 1328 987
imp 1329 89
imp 1330 89
imp 262 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 999
all 1340
* 282 1
= 1342 5
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
= 184 810
imp 1348 89
all 1349
imp 1350 89
imp 1351 1325
all 1352
all 1353
s 606
* 1355 5
s 1356
= 752 1357
imp 1358 89
all 1359
imp 1360 89
* 1 1357
+ 1362 127
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1361 1368
imp 1369 89
imp 1370 89
imp 1354 1371
imp 1372 89
imp 1373 89
imp 262 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 584
all 1383
= 143 17
imp 1385 89
all 1386
imp 1387 89
imp 1384 1388
imp 1388 1384
imp 1390 89
imp 1389 1391
imp 1392 89
imp 1347 1393
imp 1341 1394
imp 1010 1395
imp 1308 1396
all 1397
all 1398
all 1399
all 1400
all 1401
+ 282 1
= 1403 51
imp 1404 89
all 1405
imp 1406 89
imp 1407 947
= 127 0
imp 1409 947
imp 1256 1325
all 1411
all 1412
= 752 1261
imp 1414 89
all 1415
imp 1416 89
+ 1266 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 262 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
* 1 17
= 1438 142
imp 1439 89
imp 1437 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1409 89
= 1342 17
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1446 1451
imp 1308 1452
imp 1453 89
imp 1445 1454
imp 1455 89
imp 1456 89
imp 1410 1457
imp 1458 89
imp 1459 89
imp 1408 1460
imp 1461 89
imp 998 999
imp 1462 1463
all 1464
all 1465
all 1466
all 1467
all 1468
all 1463
imp 1027 1470
all 1471
all 1472
all 1473
all 1474
imp 1027 1018
all 1476
all 1477
all 1478
all 1479
imp 998 584
all 1481
imp 1027 1482
all 1483
all 1484
all 1485
all 1486
= 128 51
imp 1488 89
all 1489
imp 1490 89
imp 1491 945
= 0 0
imp 1493 945
= 64 0
imp 1495 89
imp 1149 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
= 247 127
imp 1502 89
all 1503
imp 1504 89
imp 1493 89
imp 1043 89
imp 1506 1507
imp 1505 1508
imp 1509 89
imp 1501 1510
imp 1511 89
imp 1512 89
imp 1494 1513
imp 1514 89
imp 1515 89
imp 1492 1516
imp 1517 89
imp 1518 945
all 1519
all 1520
all 1521
imp 1027 946
all 1523
all 1524
all 1525
all 1526
+ 599 1
= 1528 51
imp 1529 89
all 1530
imp 1531 89
imp 1532 1409
= 142 0
imp 1534 1409
v n11
* 5 1536
s 1537
+ 1538 1
= 1539 288
imp 1540 89
all 1541
imp 1542 89
+ 293 1537
= 142 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1550 89
imp 281 1551
imp 1351 1552
all 1553
all 1554
imp 1555 1371
imp 1556 89
imp 1557 89
imp 262 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
= 1150 282
imp 1567 89
imp 1566 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
= 247 599
imp 1574 89
all 1575
imp 1576 89
imp 1534 89
* 599 1
= 1579 127
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1578 1584
imp 1577 1585
imp 1586 89
imp 1573 1587
imp 1588 89
imp 1589 89
imp 1535 1590
imp 1591 89
imp 1592 89
imp 1533 1593
imp 1594 89
imp 1532 945
imp 1534 945
imp 952 1552
all 1598
all 1599
imp 1600 987
imp 1601 89
imp 1602 89
imp 262 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
= 64 282
imp 1612 89
imp 1611 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
= 1579 5
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1578 1623
imp 1577 1624
imp 1625 89
imp 1618 1626
imp 1627 89
imp 1628 89
imp 1597 1629
imp 1630 89
imp 1631 89
imp 1596 1632
imp 1633 89
= 127 5
imp 1634 1635
imp 1595 1636
all 1637
all 1638
all 1639
all 1640
all 1641
all 1642
imp 1634 89
all 1644
imp 1645 89
= 1 17
imp 1646 1647
all 1648
imp 1027 1649
all 1650
all 1651
all 1652
all 1653
imp 875 332
all 1655
all 1656
imp 332 1657
all 1658
imp 207 123
imp 1039 1660
all 1661
all 1662
= 48 5
imp 1664 89
all 1665
imp 1666 89
imp 1667 206
all 1668
imp 371 119
imp 1039 1670
all 1671
all 1672
= 59 51
imp 1674 89
all 1675
imp 1676 89
imp 1677 1092
all 1678
imp 206 945
= 52 5
imp 1681 89
imp 1149 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
= 341 51
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 207 1692
imp 1505 1693
imp 1694 89
imp 1687 1695
imp 1696 89
imp 1697 89
imp 1680 1698
imp 1699 89
imp 1700 89
imp 1492 1701
imp 1702 89
imp 875 1703
imp 1505 1704
all 1705
all 1706
all 1707
= 247 17
imp 1709 89
all 1710
imp 1711 89
imp 1407 945
imp 1339 1000
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1010 1347
imp 1308 1719
imp 1720 89
imp 1718 1721
imp 1722 89
imp 1723 89
imp 948 1724
imp 1725 89
imp 1726 89
imp 1713 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 1647
imp 1185 1733
all 1734
all 1735
imp 1712 1736
all 1737
all 1738
imp 1039 89
imp 1030 206
all 1741
imp 1740 1742
all 1743
all 1744
= 25 51
imp 1746 89
all 1747
imp 1748 89
imp 1749 1742
all 1750
all 1751
= 51 0
imp 1753 945
= 64 51
imp 1755 89
imp 1149 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1753 89
imp 1762 1507
imp 1505 1763
imp 1764 89
imp 1761 1765
imp 1766 89
imp 1767 89
imp 1754 1768
imp 1769 89
imp 1770 89
imp 1492 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 206
all 1777
all 1778
imp 231 89
all 1780
imp 1781 89
imp 1782 206
all 1783
imp 371 371
imp 102 1785
all 1786
imp 1787 89
imp 92 1788
imp 1789 89
imp 1790 89
imp 102 1791
imp 1792 89
all 1793
+ 69 1
= 1795 127
imp 1796 89
imp 510 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 332 1805
all 1806
all 1807
= 1 127
imp 947 1809
+ 341 5
= 1811 142
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 510 1816
imp 1817 89
imp 580 1818
imp 1819 89
imp 1810 1820
imp 1821 89
imp 1799 1822
all 1823
all 1824
all 1825
all 1826
imp 945 1647
+ 70 5
= 1829 127
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 466 1834
imp 1835 89
imp 328 1836
imp 1837 89
imp 1828 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
all 1843
all 1844
imp 503 371
imp 584 1846
all 1847
imp 1848 89
imp 371 1849
imp 1850 89
imp 1851 89
imp 503 1852
imp 1853 89
imp 584 371
imp 503 1855
all 1856
imp 1857 89
imp 503 1858
imp 1859 89
imp 1860 89
imp 371 1861
imp 1862 89
imp 1854 1863
all 1864
all 1865
all 1866
= 341 18
imp 1868 89
all 1869
imp 1870 89
imp 1871 1043
imp 345 1872
all 1873
all 1874
all 1875
imp 1871 345
imp 1043 1877
all 1878
all 1879
all 1880
+ 17 163
+ 0 341
= 1882 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 1039
all 1891
all 1892
* 282 5
+ 142 1894
+ 127 1342
= 1895 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
+ 127 1894
+ 17 1342
= 1904 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
= 1895 1905
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1912 1919
imp 1903 1920
all 1921
all 1922
all 1923
all 1924
* 142 5
+ 127 1926
+ 17 1011
= 1927 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
+ 17 1926
+ 127 1011
= 1936 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1935 1944
all 1945
all 1946
all 1947
= 1011 127
imp 1949 89
all 1950
imp 1951 89
imp 1935 1912
imp 1952 1953
all 1954
all 1955
all 1956
all 1957
imp 1039 1890
all 1959
all 1960
imp 455 371
imp 584 1962
all 1963
imp 1964 89
imp 584 1965
imp 1966 89
imp 1967 89
imp 503 1968
imp 1969 89
imp 503 1962
all 1971
imp 1972 89
imp 584 1973
imp 1974 89
imp 1975 89
imp 371 1976
imp 1977 89
imp 1970 1978
imp 1903 1979
all 1980
all 1981
all 1982
all 1983
= 7 142
imp 1985 89
all 1986
imp 1987 89
+ 436 1
= 1989 142
imp 1990 89
imp 1988 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 580 1996
imp 1997 89
imp 948 1998
imp 1999 89
imp 1799 2000
all 2001
all 2002
all 2003
all 2004
imp 945 206
imp 328 1802
imp 2007 89
imp 2006 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
all 2013
all 2014
= 752 282
imp 2016 89
all 2017
imp 2018 89
* 142 127
+ 2020 17
= 2021 282
imp 2022 89
imp 2019 2023
imp 2024 89
= 7 282
imp 2026 89
all 2027
imp 2028 89
+ 1926 1
= 2030 282
imp 2031 89
imp 2029 2032
imp 2033 89
= 17 1
imp 2035 89
imp 1635 2036
imp 2037 89
imp 2034 2038
imp 2025 2039
all 2040
all 2041
all 2042
all 2043
all 2044
all 2045
imp 1822 1799
imp 2000 2047
imp 580 2048
all 2049
all 2050
all 2051
all 2052
imp 1822 1796
imp 2000 2054
all 2055
all 2056
all 2057
all 2058
+ 142 341
= 1882 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 1840 2067
all 2068
all 2069
all 2070
= 5 17
imp 1409 2072
= 184 142
imp 2074 89
all 2075
imp 2076 89
+ 1011 17
= 2078 127
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2077 2083
imp 2084 89
imp 447 2085
imp 2086 89
imp 2073 2087
imp 2088 89
imp 455 1855
all 2090
imp 2091 89
imp 503 2092
imp 2093 89
imp 2094 89
imp 584 2095
imp 2096 89
imp 1978 2097
imp 2089 2098
all 2099
all 2100
all 2101
all 2102
imp 1854 89
all 2104
imp 2105 89
imp 462 2106
all 2107
all 2108
all 2109
all 2106
all 2111
imp 1039 1299
all 2113
all 2114
all 2115
= 341 282
imp 2117 89
all 2118
imp 2119 89
= 341 142
imp 2121 89
all 2122
imp 2123 89
= 59 599
imp 2125 89
all 2126
imp 2127 89
imp 455 584
imp 2128 2129
all 2130
imp 2131 89
imp 2124 2132
imp 2133 89
imp 2134 89
imp 2120 2135
imp 2136 89
* 17 282
= 59 2138
imp 2139 89
all 2140
imp 2141 89
* 17 142
= 59 2143
imp 2144 89
all 2145
imp 2146 89
* 17 127
= 59 2148
imp 2149 89
all 2150
imp 2151 89
imp 2147 2152
imp 2142 2153
imp 2137 2154
all 2155
all 2156
all 2157
all 2158
all 2159
imp 119 1039
all 2161
all 2162
imp 371 1092
imp 503 2164
all 2165
= 55 17
imp 2167 89
all 2168
imp 2169 89
imp 371 1677
imp 503 2171
all 2172
imp 2173 89
imp 97 2174
imp 2175 89
imp 2176 89
imp 2170 2177
imp 2178 89
imp 2166 2179
all 2180
all 2181
imp 503 1092
imp 371 2183
all 2184
= 59 436
imp 2186 89
all 2187
imp 2188 89
imp 2189 503
imp 503 2189
imp 2191 89
imp 2190 2192
imp 2193 89
imp 2185 2194
all 2195
all 2196
all 2197
imp 584 1092
imp 371 2199
all 2200
imp 2189 371
imp 371 2189
imp 2203 89
imp 2202 2204
imp 2205 89
imp 2201 2206
all 2207
all 2208
all 2209
imp 1092 89
imp 2211 1809
imp 584 2212
all 2213
imp 2214 89
imp 1505 2215
imp 2216 89
imp 345 89
imp 349 89
imp 1507 2219
imp 2218 2220
imp 2217 2221
all 2222
all 2223
all 2224
= 247 606
imp 2226 89
all 2227
imp 2228 89
= 59 777
imp 2230 89
all 2231
imp 2232 89
= 1 606
imp 2211 2234
imp 2233 2235
all 2236
imp 2237 89
imp 2229 2238
imp 2239 89
= 282 0
imp 2241 89
+ 606 1
= 2243 51
imp 2244 89
all 2245
imp 2246 89
imp 2247 1409
imp 2241 1409
v n12
* 5 2250
s 2251
+ 2252 1
= 2253 288
imp 2254 89
all 2255
imp 2256 89
+ 293 2251
= 142 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2257 2263
imp 2264 89
imp 281 2265
imp 1351 2266
all 2267
all 2268
imp 2269 1371
imp 2270 89
imp 2271 89
imp 262 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
= 1438 599
imp 2281 89
imp 2280 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
* 606 1
= 2288 17
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2242 2293
imp 2229 2294
imp 2295 89
imp 2287 2296
imp 2297 89
imp 2298 89
imp 2249 2299
imp 2300 89
imp 2301 89
imp 2248 2302
imp 2303 89
imp 2247 947
imp 1534 947
imp 1256 2266
all 2307
all 2308
imp 2309 1426
imp 2310 89
imp 2311 89
imp 262 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 1613
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
= 2288 5
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 1578 2330
imp 2229 2331
imp 2332 89
imp 2325 2333
imp 2334 89
imp 2335 89
imp 2306 2336
imp 2337 89
imp 2338 89
imp 2305 2339
imp 2340 89
+ 127 17
= 2342 0
imp 2247 2343
* 282 142
= 2345 0
imp 2346 2343
+ 810 777
= 184 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 2266
all 2353
all 2354
+ 606 599
s 2356
* 2357 5
s 2358
= 752 2359
imp 2360 89
all 2361
imp 2362 89
* 1 2359
+ 2364 127
= 17 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2363 2370
imp 2371 89
imp 2372 89
imp 2355 2373
imp 2374 89
imp 2375 89
imp 262 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
* 1 69
* 599 282
= 2385 2386
imp 2387 89
imp 2384 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2346 89
= 2288 69
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2394 2399
imp 2229 2400
imp 2401 89
imp 2393 2402
imp 2403 89
imp 2404 89
imp 2347 2405
imp 2406 89
imp 2407 89
imp 2344 2408
imp 2409 89
imp 2341 2410
imp 2304 2411
imp 1578 2412
imp 2242 2413
imp 2240 2414
all 2415
all 2416
all 2417
all 2418
all 2419
all 2420
all 2421
imp 945 89
imp 2346 1409
= 64 2386
imp 2425 89
imp 2280 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2394 2330
imp 2229 2432
imp 2433 89
imp 2431 2434
imp 2435 89
imp 2436 89
imp 2424 2437
imp 2438 89
imp 2439 89
imp 2248 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2241 947
= 64 599
imp 2447 89
imp 2320 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2242 2330
imp 2229 2454
imp 2455 89
imp 2453 2456
imp 2457 89
imp 2458 89
imp 2446 2459
imp 2460 89
imp 2461 89
imp 2305 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2247 945
imp 952 2266
all 2469
all 2470
imp 2471 987
imp 2472 89
imp 2473 89
imp 262 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 1613
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 2333
imp 2488 89
imp 2489 89
imp 1597 2490
imp 2491 89
imp 2492 89
imp 2468 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
= 17 8
imp 2498 2499
imp 2467 2500
imp 2445 2501
all 2502
all 2503
all 2504
imp 207 2505
imp 2423 2506
imp 2217 2507
all 2508
all 2509
all 2510
= 184 1355
imp 2512 89
all 2513
imp 2514 89
imp 2515 1135
all 2516
all 2517
s 650
* 2519 5
s 2520
= 752 2521
imp 2522 89
all 2523
imp 2524 89
* 1 2521
+ 2526 127
= 17 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2525 2532
imp 2533 89
imp 2534 89
imp 2518 2535
imp 2536 89
imp 2537 89
imp 262 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
* 5 127
= 1 2547
imp 2546 2548
imp 1185 2549
all 2550
all 2551
all 2552
all 2553
imp 1518 89
all 2555
imp 2556 89
imp 2557 206
all 2558
all 2559
* 5 0
s 2561
+ 2562 1
= 2563 288
imp 2564 89
all 2565
imp 2566 89
+ 293 2561
= 142 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2567 2573
imp 2574 89
imp 281 2575
imp 880 2576
all 2577
all 2578
imp 2579 1108
imp 2580 89
imp 2581 89
imp 262 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 206
all 2591
all 2592
imp 971 1174
imp 2594 89
imp 2595 89
imp 262 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2482 1000
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 1010 2330
imp 2229 2610
imp 2611 89
imp 2609 2612
imp 2613 89
imp 2614 89
imp 948 2615
imp 2616 89
imp 2617 89
imp 2468 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
= 1 2148
imp 2623 2624
imp 2604 2625
all 2626
all 2627
all 2628
imp 1030 2629
imp 2217 2630
all 2631
all 2632
all 2633
+ 650 1
= 2635 1261
imp 2636 89
all 2637
imp 2638 89
+ 1266 282
= 17 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
imp 2647 89
imp 1259 2648
imp 2649 89
imp 2650 89
imp 262 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
= 64 142
imp 2660 89
imp 2320 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 1446 2330
imp 2229 2667
imp 2668 89
imp 2666 2669
imp 2670 89
imp 2671 89
imp 1410 2672
imp 2673 89
imp 2674 89
imp 2305 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2241 945
imp 2482 2448
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 2456
imp 2687 89
imp 2688 89
imp 2681 2689
imp 2690 89
imp 2691 89
imp 2468 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
= 5 341
imp 2697 2698
imp 2680 2699
imp 2659 2700
all 2701
all 2702
all 2703
imp 2217 2704
all 2705
all 2706
all 2707
imp 2211 1647
imp 503 2709
all 2710
imp 2711 89
imp 1712 2712
imp 2713 89
imp 1409 945
imp 1149 2661
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 1446 1507
imp 1505 2721
imp 2722 89
imp 2720 2723
imp 2724 89
imp 2725 89
imp 2715 2726
imp 2727 89
imp 2728 89
imp 1492 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2714 2734
imp 2714 89
imp 2736 206
imp 2737 89
imp 2735 2738
imp 2739 89
imp 2740 2734
imp 2714 2741
all 2742
all 2743
all 2744
imp 1437 89
all 2746
imp 770 1552
all 2748
all 2749
imp 2750 864
imp 2751 89
imp 2752 89
imp 262 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
hyp
spec 922 142 2765
spec 2764 17 2766
= 127 69
= 142 436
+ 810 1
= 2770 51
imp 2771 89
all 2772
imp 2773 89
imp 2774 945
v n14
* 5 2776
s 2777
+ 2778 1
= 2779 288
imp 2780 89
all 2781
imp 2782 89
+ 293 2777
= 142 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
imp 281 2791
imp 952 2792
all 2793
all 2794
imp 2795 987
imp 2796 89
imp 2797 89
imp 262 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 2661
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
= 247 810
imp 2812 89
all 2813
imp 2814 89
* 810 1
= 2816 5
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 1446 2821
imp 2815 2822
imp 2823 89
imp 2811 2824
imp 2825 89
imp 2826 89
imp 2715 2827
imp 2828 89
imp 2829 89
imp 2775 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
+ 1309 1
= 2838 51
imp 2839 89
all 2840
imp 2841 89
imp 2842 945
v n15
* 5 2844
s 2845
+ 2846 1
= 2847 288
imp 2848 89
all 2849
imp 2850 89
+ 293 2845
= 142 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2851 2857
imp 2858 89
imp 281 2859
imp 952 2860
all 2861
all 2862
imp 2863 987
imp 2864 89
imp 2865 89
imp 262 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 1000
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
= 247 1309
imp 2880 89
all 2881
imp 2882 89
* 1309 1
= 2884 5
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 1010 2889
imp 2883 2890
imp 2891 89
imp 2879 2892
imp 2893 89
imp 2894 89
imp 948 2895
imp 2896 89
imp 2897 89
imp 2843 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
spec 1034 599 2765
spec 2906 5 2907
= 282 2020
= 599 1
imp 2774 1534
= 606 0
imp 2912 1534
= 184 1309
imp 2914 89
all 2915
imp 2916 89
imp 2917 2792
all 2918
all 2919
s 777
* 2921 5
s 2922
= 752 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 127
= 17 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
imp 2936 89
imp 2920 2937
imp 2938 89
imp 2939 89
imp 262 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
= 64 777
imp 2949 89
imp 2948 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2912 89
imp 2956 2821
imp 2815 2957
imp 2958 89
imp 2955 2959
imp 2960 89
imp 2961 89
imp 2913 2962
imp 2963 89
imp 2964 89
imp 2911 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2806 1000
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 1010 2821
imp 2815 2976
imp 2977 89
imp 2975 2978
imp 2979 89
imp 2980 89
imp 948 2981
imp 2982 89
imp 2983 89
imp 2775 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
= 649 1357
imp 2990 89
all 2991
imp 2992 89
+ 1362 142
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2993 2999
imp 3000 89
imp 3001 89
imp 1555 3002
imp 3003 89
imp 3004 89
imp 262 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 2917 2266
all 3014
all 3015
= 2635 2923
imp 3017 89
all 3018
imp 3019 89
+ 2928 282
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 3028 89
imp 3016 3029
imp 3030 89
imp 3031 89
imp 262 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 2842 947
imp 1256 2860
all 3042
all 3043
imp 3044 1426
imp 3045 89
imp 3046 89
imp 262 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 2661
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 1446 2889
imp 2883 3061
imp 3062 89
imp 3060 3063
imp 3064 89
imp 3065 89
imp 1410 3066
imp 3067 89
imp 3068 89
imp 3041 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
= 777 0
imp 3075 945
= 64 810
imp 3077 89
imp 2874 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3075 89
imp 3084 2889
imp 2883 3085
imp 3086 89
imp 3083 3087
imp 3088 89
imp 3089 89
imp 3076 3090
imp 3091 89
imp 3092 89
imp 2843 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
= 5 1342
imp 3098 3099
imp 3074 3100
imp 3040 3101
= 184 1536
imp 3103 89
all 3104
imp 3105 89
v n13
* 5 3107
s 3108
+ 3109 1
= 3110 288
imp 3111 89
all 3112
imp 3113 89
+ 293 3108
= 142 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3114 3120
imp 3121 89
imp 281 3122
imp 3106 3123
all 3124
all 3125
+ 876 1
s 810
* 3128 5
s 3129
= 3127 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 599
= 17 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
imp 3143 89
imp 3126 3144
imp 3145 89
imp 3146 89
imp 262 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
+ 1536 1
= 3156 51
imp 3157 89
all 3158
imp 3159 89
imp 3160 947
v n16
* 5 3162
s 3163
+ 3164 1
= 3165 288
imp 3166 89
all 3167
imp 3168 89
+ 293 3163
= 142 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3169 3175
imp 3176 89
imp 281 3177
imp 1256 3178
all 3179
all 3180
imp 3181 1426
imp 3182 89
imp 3183 89
imp 262 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 1613
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
= 247 1536
imp 3198 89
all 3199
imp 3200 89
* 1536 1
= 3202 5
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 1578 3207
imp 3201 3208
imp 3209 89
imp 3197 3210
imp 3211 89
imp 3212 89
imp 2306 3213
imp 3214 89
imp 3215 89
imp 3161 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3160 945
= 810 0
imp 3223 945
imp 952 3178
all 3225
all 3226
imp 3227 987
imp 3228 89
imp 3229 89
imp 262 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
= 64 1309
imp 3239 89
imp 3238 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3223 89
imp 3246 3207
imp 3201 3247
imp 3248 89
imp 3245 3249
imp 3250 89
imp 3251 89
imp 3224 3252
imp 3253 89
imp 3254 89
imp 3222 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
= 5 1579
imp 3260 3261
imp 3221 3262
imp 3155 3263
all 3264
= 184 2250
imp 3266 89
all 3267
imp 3268 89
imp 3269 2792
all 3270
all 3271
s 1309
* 3273 5
s 3274
= 2635 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 282
= 17 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
imp 3288 89
imp 3272 3289
imp 3290 89
imp 3291 89
imp 262 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
+ 2250 1
= 3301 51
imp 3302 89
all 3303
imp 3304 89
imp 3305 947
v n17
* 5 3307
s 3308
+ 3309 1
= 3310 288
imp 3311 89
all 3312
imp 3313 89
+ 293 3308
= 142 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3321 89
imp 281 3322
imp 1256 3323
all 3324
all 3325
imp 3326 1426
imp 3327 89
imp 3328 89
imp 262 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 2661
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
= 247 2250
imp 3343 89
all 3344
imp 3345 89
* 2250 1
= 3347 5
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 1446 3352
imp 3346 3353
imp 3354 89
imp 3342 3355
imp 3356 89
imp 3357 89
imp 1410 3358
imp 3359 89
imp 3360 89
imp 3306 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3305 945
= 1309 0
imp 3368 945
imp 952 3323
all 3370
all 3371
imp 3372 987
imp 3373 89
imp 3374 89
imp 262 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
= 64 1536
imp 3384 89
imp 3383 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3368 89
imp 3391 3352
imp 3346 3392
imp 3393 89
imp 3390 3394
imp 3395 89
imp 3396 89
imp 3369 3397
imp 3398 89
imp 3399 89
imp 3367 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
= 5 2288
imp 3405 3406
imp 3366 3407
imp 3300 3408
all 3409
all 3410
= 247 777
imp 3412 89
all 3413
imp 3414 89
= 59 810
imp 3416 89
all 3417
imp 3418 89
= 1 777
imp 2211 3420
imp 3419 3421
all 3422
imp 3423 89
imp 3415 3424
imp 3425 89
= 59 1309
imp 3427 89
all 3428
imp 3429 89
= 1 810
imp 2211 3431
imp 3430 3432
all 3433
imp 3434 89
imp 2815 3435
imp 3436 89
imp 3044 2648
imp 3438 89
imp 3439 89
imp 262 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
+ 3107 1
= 3449 51
imp 3450 89
all 3451
imp 3452 89
imp 3453 947
v n18
* 5 3455
s 3456
+ 3457 1
= 3458 288
imp 3459 89
all 3460
imp 3461 89
+ 293 3456
= 142 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3462 3468
imp 3469 89
imp 281 3470
imp 1256 3471
all 3472
all 3473
imp 3474 1426
imp 3475 89
imp 3476 89
imp 262 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 2661
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
= 247 3107
imp 3491 89
all 3492
imp 3493 89
* 3107 1
= 3495 5
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 1446 3500
imp 3494 3501
imp 3502 89
imp 3490 3503
imp 3504 89
imp 3505 89
imp 1410 3506
imp 3507 89
imp 3508 89
imp 3454 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3453 945
= 1536 0
imp 3516 945
imp 952 3471
all 3518
all 3519
imp 3520 987
imp 3521 89
imp 3522 89
imp 262 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
= 64 2250
imp 3532 89
imp 3531 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3516 89
imp 3539 3500
imp 3494 3540
imp 3541 89
imp 3538 3542
imp 3543 89
imp 3544 89
imp 3517 3545
imp 3546 89
imp 3547 89
imp 3515 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 2698
imp 3514 3554
imp 3448 3555
all 3556
all 3557
all 3558
imp 3437 3559
= 59 1536
imp 3561 89
all 3562
imp 3563 89
= 1 1309
imp 2211 3565
imp 3564 3566
all 3567
imp 3568 89
imp 2883 3569
imp 3570 89
+ 2776 1
= 3572 51
imp 3573 89
all 3574
imp 3575 89
imp 3576 947
v n19
* 5 3578
s 3579
+ 3580 1
= 3581 288
imp 3582 89
all 3583
imp 3584 89
+ 293 3579
= 142 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3585 3591
imp 3592 89
imp 281 3593
imp 1256 3594
all 3595
all 3596
imp 3597 1426
imp 3598 89
imp 3599 89
imp 262 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 2661
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
= 247 2776
imp 3614 89
all 3615
imp 3616 89
* 2776 1
= 3618 5
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 1446 3623
imp 3617 3624
imp 3625 89
imp 3613 3626
imp 3627 89
imp 3628 89
imp 1410 3629
imp 3630 89
imp 3631 89
imp 3577 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3576 945
imp 952 3594
all 3639
all 3640
imp 3641 987
imp 3642 89
imp 3643 89
imp 262 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 2448
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 2242 3623
imp 3617 3658
imp 3659 89
imp 3657 3660
imp 3661 89
imp 3662 89
imp 2681 3663
imp 3664 89
imp 3665 89
imp 3638 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 2698
imp 3637 3672
imp 2659 3673
all 3674
all 3675
all 3676
imp 3571 3677
all 3678
spec 2707 606 2765
spec 3679 599 3680
spec 3560 142 3681
mp 3426 3682 2765
spec 3411 5 3683
spec 3265 1 3684
spec 3102 127 3685
mp 3013 3686 2765
imp 945 947
= 64 17
imp 3689 89
imp 3055 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 2423 2889
imp 2883 3696
imp 3697 89
imp 3695 3698
imp 3699 89
imp 3700 89
imp 3688 3701
imp 3702 89
imp 3703 89
imp 3041 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3016 2937
imp 3710 89
imp 3711 89
imp 262 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
= 127 1
imp 3720 3721
imp 3155 3722
= 649 3275
imp 3724 89
all 3725
imp 3726 89
+ 3280 142
= 17 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3727 3733
imp 3734 89
imp 3735 89
imp 3272 3736
imp 3737 89
imp 3738 89
imp 262 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
= 752 3130
imp 3748 89
all 3749
imp 3750 89
+ 3135 127
= 17 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 3759 89
imp 3126 3760
imp 3761 89
imp 3762 89
imp 262 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 119
imp 3747 3772
all 3773
spec 3774 17 2765
spec 3723 5 3775
mp 3040 3776 2765
mp 3013 3777 2765
subst 3709 17 5 3778 2765
mp 2989 3687 3779
imp 3426 2970
imp 3426 89
imp 3782 1409
imp 3783 89
imp 3781 3784
imp 3785 89
imp 3437 3098
imp 3437 89
imp 3788 206
imp 3789 89
imp 3787 3790
imp 3791 89
imp 3792 3098
imp 3437 3793
imp 1149 3240
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3246 1507
imp 1505 3800
imp 3801 89
imp 3799 3802
imp 3803 89
imp 3804 89
imp 3224 3805
imp 3806 89
imp 3807 89
imp 1492 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 2714 3813
imp 3814 2738
imp 3815 89
imp 3816 3813
imp 2714 3817
all 3818
spec 2744 599 2765
spec 3819 606 3820
spec 3794 127 3821
mp 3426 3822 2765
mp 3786 3823 2765
mp 2970 3780 3824
= 1 5
imp 2874 1613
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 1578 2889
imp 2883 3832
imp 3833 89
imp 3831 3834
imp 3835 89
imp 3836 89
imp 1597 3837
imp 3838 89
imp 3839 89
imp 2843 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
= 1 599
imp 3845 3846
imp 3155 3847
imp 3238 1000
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 1010 3207
imp 3201 3854
imp 3855 89
imp 3853 3856
imp 3857 89
imp 3858 89
imp 948 3859
imp 3860 89
imp 3861 89
imp 3222 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 2234
imp 3747 3868
all 3869
imp 2863 1174
imp 3871 89
imp 3872 89
imp 262 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3383 1000
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 1010 3352
imp 3346 3887
imp 3888 89
imp 3886 3889
imp 3890 89
imp 3891 89
imp 948 3892
imp 3893 89
imp 3894 89
imp 3367 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 1647
imp 3881 3901
all 3902
all 3903
imp 2815 3904
spec 1738 606 2765
spec 3905 282 3906
mp 3415 2765 2765
intro 3908
intro 3909
mp 3425 2765 3910
intro 3911
dne 3912
mp 3415 3907 3913
spec 3870 17 3914
spec 3848 1 3915
mp 3040 3916 2765
mp 2835 3917 2765
refl 1
law 3919
subst 3826 1 282 3918 3920
subst 2910 1 2020 3825 3921
mp 2909 2765 3922
intro 3923
gen 3924
mp 2837 2908 3925
intro 3926
dne 3927
mp 2769 2765 3928
intro 3929
gen 3930
mp 2747 2767 3931
intro 3932
dne 3933
mp 2768 2765 3934
intro 3935
gen 3936
mp 2747 2767 3937
intro 3938
dne 3939
intro 3940
gen 3941
intro 3942
intro 3943
gen 3944
gen 3945
gen 3946
gen 3947
intro 3948
mp 2735 2765 2765
intro 3950
intro 3951
mp 2739 2765 3952
intro 3953
dne 3954
mp 2714 3955 2765
intro 3956
intro 3957
gen 3958
gen 3959
gen 3960
mp 2745 3949 3961
intro 3962
= 3127 1357
imp 3964 89
all 3965
imp 3966 89
+ 1362 599
= 17 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3967 3973
imp 3974 89
imp 3975 89
imp 1354 3976
imp 3977 89
imp 3978 89
imp 262 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
+ 777 1
= 3988 51
imp 3989 89
all 3990
imp 3991 89
imp 3992 945
imp 952 3123
all 3994
all 3995
imp 3996 987
imp 3997 89
imp 3998 89
imp 262 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 1613
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
* 777 1
= 4013 5
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 1578 4018
imp 3415 4019
imp 4020 89
imp 4012 4021
imp 4022 89
imp 4023 89
imp 1597 4024
imp 4025 89
imp 4026 89
imp 3993 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
= 1 1926
imp 4032 4033
imp 3987 4034
imp 2917 1552
all 4036
all 4037
= 649 2923
imp 4039 89
all 4040
imp 4041 89
+ 2928 142
= 17 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4042 4048
imp 4049 89
imp 4050 89
imp 4038 4051
imp 4052 89
imp 4053 89
imp 262 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
* 282 17
= 1 4063
imp 2989 4064
imp 4062 4065
all 4066
imp 2471 1174
imp 4068 89
imp 4069 89
imp 262 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 2903 2624
imp 4078 4079
all 4080
all 4081
= 59 606
imp 4083 89
all 4084
imp 4085 89
imp 2211 3846
imp 4086 4087
all 4088
imp 4089 89
imp 1577 4090
imp 4091 89
= 599 0
imp 4093 945
= 64 606
imp 4095 89
imp 4007 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4093 89
imp 4102 4018
imp 3415 4103
imp 4104 89
imp 4101 4105
imp 4106 89
imp 4107 89
imp 4094 4108
imp 4109 89
imp 4110 89
imp 3993 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 3996 1174
imp 4117 89
imp 4118 89
imp 262 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 3867 2624
imp 4127 4128
all 4129
all 4130
all 4131
imp 4116 4132
imp 2240 4133
imp 3900 2624
imp 2604 4135
all 4136
all 4137
all 4138
imp 2989 4139
imp 3426 4140
all 4141
spec 2633 282 2765
spec 4142 142 4143
spec 4134 1 4144
mp 4092 4145 2765
mp 2697 4146 2765
spec 4082 127 4147
spec 4067 17 4148
spec 4035 5 4149
mp 2659 4150 2765
mp 2680 4151 2765
intro 4152
intro 4153
intro 4154
gen 4155
gen 4156
gen 4157
intro 4158
gen 4159
gen 4160
gen 4161
mp 2708 3963 4162
intro 4163
imp 2515 968
all 4165
all 4166
= 649 2521
imp 4168 89
all 4169
imp 4170 89
+ 2526 142
= 17 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 4171 4177
imp 4178 89
imp 4179 89
imp 4167 4180
imp 4181 89
imp 4182 89
imp 262 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
= 1 267
imp 2623 4192
imp 4191 4193
all 4194
all 4195
imp 2628 4196
all 4197
imp 266 1135
all 4199
all 4200
= 649 249
imp 4202 89
all 4203
imp 4204 89
+ 254 142
= 17 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4205 4211
imp 4212 89
imp 4213 89
imp 4201 4214
imp 4215 89
imp 4216 89
imp 262 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 1611 1000
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 1010 1623
imp 1577 4231
imp 4232 89
imp 4230 4233
imp 4234 89
imp 4235 89
imp 948 4236
imp 4237 89
imp 4238 89
imp 1596 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
* 0 17
= 1 4245
imp 4244 4246
imp 4225 4247
all 4248
all 4249
ind 2628
* 0 127
= 1 4252
spec 49 17 2765
refl 4245
law 4255
subst 4253 4245 0 4254 4256
imp 1611 1756
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 1762 1623
imp 1577 4263
imp 4264 89
imp 4262 4265
imp 4266 89
imp 4267 89
imp 1754 4268
imp 4269 89
imp 4270 89
imp 1596 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 2482 1756
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 1762 2330
imp 2229 4282
imp 4283 89
imp 4281 4284
imp 4285 89
imp 4286 89
imp 1754 4287
imp 4288 89
imp 4289 89
imp 2468 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 206
spec 1778 142 2765
spec 4296 1 4297
imp 2320 3690
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 2423 2330
imp 2229 4304
imp 4305 89
imp 4303 4306
imp 4307 89
imp 4308 89
imp 3688 4309
imp 4310 89
imp 4311 89
imp 2305 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 266 968
all 4318
all 4319
imp 4320 1080
imp 4321 89
imp 4322 89
imp 262 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 1092
spec 1094 127 2765
spec 4332 5 4333
mp 4225 4334 2765
subst 4317 5 51 4335 2765
mp 4276 4298 4336
subst 119 0 4245 4257 4337
intro 4338
intro 4339
gen 4340
gen 4341
mp 4250 4251 4342
= 5 514
imp 2989 89
all 4345
spec 2906 1 2907
* 648 282
= 17 4348
+ 1 282
+ 5 599
= 4351 1
* 142 282
+ 4353 282
* 650 599
= 1 4355
= 4355 1
+ 51 142
* 4358 282
+ 51 282
* 4360 599
= 4361 1
+ 282 4353
+ 1 599
= 1528 4364
spec 15 282 2765
spec 4365 4353 4366
* 51 282
+ 4368 4353
* 51 599
* 282 599
+ 4370 4371
+ 1 4371
= 4372 4373
spec 56 282 2765
refl 4369
law 4376
subst 4374 4368 282 4375 4377
* 4360 1
+ 55 1342
= 4379 4380
+ 51 5
* 4382 1
+ 55 59
= 4383 4384
all 4385
spec 80 51 2765
spec 4386 142 4387
spec 4381 282 4388
subst 4362 4369 4363 4378 4389
subst 4362 4363 4354 4367 4390
* 1 599
= 4355 4392
= 650 1
+ 142 51
= 1403 4350
spec 15 142 2765
spec 4396 51 4397
+ 282 51
= 1 4399
= 4399 1
+ 142 0
s 4402
+ 282 0
s 4404
= 4405 208
add0 142
law 4407
refl 4403
law 4409
subst 4406 4402 142 4408 4410
addS 142 0
law 4412
subst 4401 4403 648 4411 4413
refl 4395
law 4415
subst 4400 4395 648 4414 4416
subst 4394 4395 4358 4398 4417
refl 4348
law 4419
subst 4393 648 4358 4418 4420
subst 4357 4359 4354 4391 4421
subst 4356 4348 4354 4422 4420
= 4351 4364
imp 2874 2661
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 3063
imp 4430 89
imp 4431 89
imp 2715 4432
imp 4433 89
imp 4434 89
imp 2843 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
= 1 4371
imp 4440 4441
imp 3040 4442
= 649 3130
imp 4444 89
all 4445
imp 4446 89
+ 3135 142
= 17 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 4447 4453
imp 4454 89
imp 4455 89
imp 3126 4456
imp 4457 89
imp 4458 89
imp 262 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
* 599 606
= 1 4468
imp 3867 4469
imp 4467 4470
all 4471
spec 4472 5 2765
spec 4443 1 4473
mp 3013 4474 2765
mp 2989 4475 2765
refl 4350
law 4477
subst 4424 1 4353 4476 4478
subst 4352 4354 4348 4423 4479
imp 2774 4093
imp 2912 4093
= 752 3275
imp 4483 89
all 4484
imp 4485 89
+ 3280 127
= 17 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4486 4492
imp 4493 89
imp 4494 89
imp 3272 4495
imp 4496 89
imp 4497 89
imp 262 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 2950
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 2959
imp 4512 89
imp 4513 89
imp 4482 4514
imp 4515 89
imp 4516 89
imp 4481 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 2774 1409
* 17 606
= 4524 0
imp 4525 1409
imp 1351 2792
all 4527
all 4528
imp 4529 1371
imp 4530 89
imp 4531 89
imp 262 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
* 127 777
= 64 4541
imp 4542 89
imp 4540 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4525 89
imp 4549 2821
imp 2815 4550
imp 4551 89
imp 4548 4552
imp 4553 89
imp 4554 89
imp 4526 4555
imp 4556 89
imp 4557 89
imp 4523 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 2842 1534
= 4541 0
imp 4565 1534
imp 2917 2860
all 4567
all 4568
imp 4569 2937
imp 4570 89
imp 4571 89
imp 262 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
* 142 810
= 64 4581
imp 4582 89
imp 4580 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4565 89
imp 4589 2889
imp 2883 4590
imp 4591 89
imp 4588 4592
imp 4593 89
imp 4594 89
imp 4566 4595
imp 4596 89
imp 4597 89
imp 4564 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
= 127 8
imp 3098 4604
imp 3074 4605
imp 4603 4606
imp 3160 2241
= 4581 0
imp 4609 2241
imp 3106 3178
all 4611
all 4612
imp 4613 3760
imp 4614 89
imp 4615 89
imp 262 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
* 282 1309
= 64 4625
imp 4626 89
imp 4624 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4609 89
imp 4633 3207
imp 3201 4634
imp 4635 89
imp 4632 4636
imp 4637 89
imp 4638 89
imp 4610 4639
imp 4640 89
imp 4641 89
imp 4608 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
= 142 8
imp 3260 4648
imp 3221 4649
imp 4647 4650
all 4651
imp 3305 1409
= 4625 0
imp 4654 1409
imp 1351 3323
all 4656
all 4657
imp 4658 1371
imp 4659 89
imp 4660 89
imp 262 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
* 599 1536
= 64 4670
imp 4671 89
imp 4669 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4654 89
imp 4678 3352
imp 3346 4679
imp 4680 89
imp 4677 4681
imp 4682 89
imp 4683 89
imp 4655 4684
imp 4685 89
imp 4686 89
imp 4653 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 3337 2448
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 2242 3352
imp 3346 4698
imp 4699 89
imp 4697 4700
imp 4701 89
imp 4702 89
imp 2446 4703
imp 4704 89
imp 4705 89
imp 3306 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 3405 2499
imp 4711 4712
imp 4692 4713
all 4714
all 4715
imp 3453 1409
* 599 142
= 4718 0
imp 4719 1409
imp 1351 3471
all 4721
all 4722
imp 4723 1371
imp 4724 89
imp 4725 89
imp 262 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
* 606 282
= 64 4735
imp 4736 89
imp 4734 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4719 89
imp 4743 3500
imp 3494 4744
imp 4745 89
imp 4742 4746
imp 4747 89
imp 4748 89
imp 4720 4749
imp 4750 89
imp 4751 89
imp 4717 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4093 947
imp 3485 4096
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4102 3500
imp 3494 4764
imp 4765 89
imp 4763 4766
imp 4767 89
imp 4768 89
imp 4758 4769
imp 4770 89
imp 4771 89
imp 3454 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 3531 1613
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 1578 3500
imp 3494 4783
imp 4784 89
imp 4782 4785
imp 4786 89
imp 4787 89
imp 1597 4788
imp 4789 89
imp 4790 89
imp 3515 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 2499
imp 4777 4797
imp 4757 4798
all 4799
all 4800
all 4801
imp 207 4802
imp 1010 4803
imp 3437 4804
imp 3576 1409
imp 1351 3594
all 4807
all 4808
imp 4809 1371
imp 4810 89
imp 4811 89
imp 262 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 2426
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 2394 3623
imp 3617 4826
imp 4827 89
imp 4825 4828
imp 4829 89
imp 4830 89
imp 2424 4831
imp 4832 89
imp 4833 89
imp 4806 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 3608 2448
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 3660
imp 4845 89
imp 4846 89
imp 2446 4847
imp 4848 89
imp 4849 89
imp 3577 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 3652 1613
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 1578 3623
imp 3617 4861
imp 4862 89
imp 4860 4863
imp 4864 89
imp 4865 89
imp 1597 4866
imp 4867 89
imp 4868 89
imp 3638 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 2499
imp 4855 4875
imp 4839 4876
all 4877
all 4878
all 4879
imp 207 4880
imp 2423 4881
imp 3571 4882
all 4883
spec 2510 606 2765
spec 4884 5 4885
spec 4805 599 4886
mp 3426 4887 2765
= 0 5
= 0 1
imp 4890 89
imp 332 4891
spec 204 0 2765
spec 4892 5 4893
imp 3720 332
imp 770 3123
all 4896
all 4897
imp 4898 864
imp 4899 89
imp 4900 89
imp 262 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 332
all 4910
= 319 606
imp 4912 89
all 4913
imp 4914 89
spec 1658 599 2765
= 0 599
imp 4917 89
= 2 606
imp 4919 89
all 4920
imp 4921 89
imp 4891 332
imp 112 4923
spec 225 0 2765
spec 4924 599 4925
spec 112 599 2765
mp 4922 4926 4927
refl 0
law 4929
subst 206 0 599 2765 4930
mp 4093 2765 4931
intro 4932
mp 4918 4928 4933
mp 4915 4916 4934
spec 4911 142 4935
spec 4895 5 4936
mp 3013 4937 2765
mp 328 4894 4938
refl 5
law 4940
subst 1647 5 0 2765 4941
mp 4889 4939 4942
intro 4943
mp 2423 4888 4944
mp 4102 4945 2765
spec 4716 17 4946
spec 4652 1 4947
spec 4607 282 4948
imp 945 1534
imp 4580 3690
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 3698
imp 4956 89
imp 4957 89
imp 4950 4958
imp 4959 89
imp 4960 89
imp 4564 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
= 184 3128
imp 4967 89
all 4968
imp 4969 89
imp 4970 1552
all 4971
all 4972
s 1355
* 4974 5
s 4975
= 3127 4976
imp 4977 89
all 4978
imp 4979 89
* 1 4976
+ 4981 599
= 17 4982
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 4980 4987
imp 4988 89
imp 4989 89
imp 4973 4990
imp 4991 89
imp 4992 89
imp 262 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
= 184 3273
imp 5002 89
all 5003
imp 5004 89
imp 5005 2266
all 5006
all 5007
s 2921
* 5009 5
s 5010
= 752 5011
imp 5012 89
all 5013
imp 5014 89
* 1 5011
+ 5016 127
= 17 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5015 5022
imp 5023 89
imp 5024 89
imp 5008 5025
imp 5026 89
imp 5027 89
imp 262 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
= 1 4524
imp 5036 5037
imp 3040 5038
s 1536
= 184 5040
imp 5041 89
all 5042
imp 5043 89
imp 5044 3123
all 5045
all 5046
s 3128
* 5048 5
s 5049
= 752 5050
imp 5051 89
all 5052
imp 5053 89
* 1 5050
+ 5055 127
= 17 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5054 5061
imp 5062 89
imp 5063 89
imp 5047 5064
imp 5065 89
imp 5066 89
imp 262 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
= 1 1120
imp 5075 5076
imp 4467 5077
all 5078
imp 2795 1174
imp 5080 89
imp 5081 89
imp 262 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 2515 2792
all 5091
all 5092
imp 5093 2535
imp 5094 89
imp 5095 89
imp 262 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
= 1 953
imp 5104 5105
imp 5090 5106
all 5107
all 5108
spec 2553 599 2765
spec 5109 142 5110
spec 5079 5 5111
spec 5039 127 5112
mp 3013 5113 2765
mp 5001 5114 2765
subst 4966 127 1049 5115 2765
mp 4563 4949 5116
mp 2989 5117 2765
mp 4522 5118 2765
subst 3721 4350 4348 4480 5119
mp 4349 2765 5120
intro 5121
gen 5122
mp 4346 4347 5123
intro 5124
dne 5125
mp 4344 2765 5126
intro 5127
gen 5128
mp 2747 2767 5129
intro 5130
dne 5131
mp 4192 2765 5132
intro 5133
* 183 0
* 386 0
= 5136 391
= 1 142
imp 2247 1534
imp 1493 1534
imp 3720 1496
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 1506 2330
imp 2229 5146
imp 5147 89
imp 5145 5148
imp 5149 89
imp 5150 89
imp 5140 5151
imp 5152 89
imp 5153 89
imp 5139 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 4007 1496
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 1506 4018
imp 3415 5165
imp 5166 89
imp 5164 5167
imp 5168 89
imp 5169 89
imp 1494 5170
imp 5171 89
imp 5172 89
imp 3993 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 206
spec 2559 282 2765
spec 5179 127 5180
imp 3992 2241
imp 945 2241
imp 3771 3690
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 2423 4018
imp 3415 5189
imp 5190 89
imp 5188 5191
imp 5192 89
imp 5193 89
imp 5183 5194
imp 5195 89
imp 5196 89
imp 5182 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
subst 5202 142 0 2765 2765
mp 5159 5181 5203
refl 127
law 5205
subst 5138 127 0 5204 5206
refl 5135
law 5208
subst 5137 0 127 5207 5209
= 1 5136
= 5136 1
+ 51 17
* 5213 0
mul0 5213
law 5215
* 1 0
= 5136 5217
= 386 1
+ 17 51
+ 1 127
= 128 5221
spec 15 17 2765
spec 5222 51 5223
+ 127 51
= 1 5225
= 5225 1
+ 17 0
s 5228
+ 127 0
s 5230
= 5231 208
add0 17
law 5233
refl 5229
law 5235
subst 5232 5228 17 5234 5236
addS 17 0
law 5238
subst 5227 5229 183 5237 5239
refl 5220
law 5241
subst 5226 5220 183 5240 5242
subst 5219 5220 5213 5224 5243
subst 5218 183 5213 5244 5209
subst 5212 5214 0 5216 5245
subst 5211 5135 0 5246 5209
subst 4890 5135 267 5210 5247
imp 2482 1496
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 5148
imp 5254 89
imp 5255 89
imp 1494 5256
imp 5257 89
imp 5258 89
imp 2468 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
spec 5179 1 5180
imp 3992 947
imp 1256 3123
all 5267
all 5268
imp 5269 1426
imp 5270 89
imp 5271 89
imp 262 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 3690
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 5191
imp 5286 89
imp 5287 89
imp 3688 5288
imp 5289 89
imp 5290 89
imp 5266 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 2515 2576
all 5297
all 5298
imp 5299 4180
imp 5300 89
imp 5301 89
imp 262 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
= 184 2921
imp 5311 89
all 5312
imp 5313 89
imp 5314 2576
all 5315
all 5316
s 876
* 5318 5
s 5319
= 752 5320
imp 5321 89
all 5322
imp 5323 89
* 1 5320
+ 5325 127
= 17 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5324 5331
imp 5332 89
imp 5333 89
imp 5317 5334
imp 5335 89
imp 5336 89
imp 262 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 206
spec 2592 17 2765
spec 5346 5 5347
imp 5314 302
all 5349
all 5350
= 2635 5320
imp 5352 89
all 5353
imp 5354 89
+ 5325 282
= 17 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5355 5361
imp 5362 89
imp 5363 89
imp 5351 5364
imp 5365 89
imp 5366 89
imp 262 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
subst 5375 142 0 2765 2765
mp 5310 5348 5376
subst 5296 5 0 5377 2765
mp 5264 5265 5378
subst 119 0 267 5248 5379
mp 4192 2765 5380
intro 5381
mp 1578 5134 5382
intro 5383
dne 5384
intro 5385
intro 5386
gen 5387
gen 5388
intro 5389
gen 5390
mp 4198 4343 5391
intro 5392
intro 5393
gen 5394
gen 5395
gen 5396
mp 2634 4164 5397
intro 5398
imp 952 2576
all 5400
all 5401
imp 5402 987
imp 5403 89
imp 5404 89
imp 262 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
= 5 5217
imp 5414 89
imp 5413 5415
imp 5416 89
imp 5417 89
all 5418
imp 5299 2535
imp 5420 89
imp 5421 89
imp 262 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 1256 2576
all 5431
all 5432
imp 5433 1426
imp 5434 89
imp 5435 89
imp 262 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 5415
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5430 5449
imp 5419 89
imp 2590 5451
all 5452
spec 1160 0 2765
spec 5453 5 5454
spec 5450 1 5455
mp 2590 5456 2765
mul0 1
law 5458
subst 2035 5217 0 5459 2765
intro 5460
mp 5414 2765 2765
intro 5462
intro 5463
mp 5416 2765 5464
intro 5465
dne 5466
mp 5414 5461 5467
intro 5468
mp 5413 2765 2765
intro 5470
intro 5471
mp 5416 2765 5472
intro 5473
dne 5474
mp 5413 5469 5475
intro 5476
mp 5417 5477 2765
mp 945 2765 5478
intro 5479
gen 5480
mp 5419 5457 5481
intro 5482
dne 5483
intro 5484
gen 5485
gen 5486
mp 2593 5399 5487
intro 5488
imp 944 947
imp 1493 947
imp 1259 1426
imp 5492 89
imp 5493 89
imp 262 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 1496
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 1506 1016
imp 1009 5508
imp 5509 89
imp 5507 5510
imp 5511 89
imp 5512 89
imp 5491 5513
imp 5514 89
imp 5515 89
imp 5490 5516
imp 5517 89
imp 5518 947
imp 1339 1496
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 1506 1347
imp 1308 5525
imp 5526 89
imp 5524 5527
imp 5528 89
imp 5529 89
imp 1494 5530
imp 5531 89
imp 5532 89
imp 1713 5533
imp 5534 89
imp 5535 945
all 5536
spec 1521 17 2765
spec 5537 5 5538
spec 5519 1 5539
mp 1518 5540 2765
mp 945 2765 5541
intro 5542
gen 5543
mp 2556 2765 5544
intro 5545
dne 5546
intro 5547
gen 5548
gen 5549
mp 2560 5489 5550
intro 5551
* 142 599
s 5553
+ 5554 1
= 5555 2521
imp 5556 89
all 5557
imp 5558 89
+ 2526 5553
= 17 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5559 5565
imp 5566 89
imp 5567 89
imp 2518 5568
imp 5569 89
imp 5570 89
imp 262 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5314 968
all 5580
all 5581
= 649 5320
imp 5583 89
all 5584
imp 5585 89
+ 5325 142
= 17 5587
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
imp 5586 5592
imp 5593 89
imp 5594 89
imp 5582 5595
imp 5596 89
imp 5597 89
imp 262 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5582 5334
imp 5607 89
imp 5608 89
imp 262 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 119
imp 5606 5618
imp 4970 1325
all 5620
all 5621
= 649 4976
imp 5623 89
all 5624
imp 5625 89
+ 4981 142
= 17 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5626 5632
imp 5633 89
imp 5634 89
imp 5622 5635
imp 5636 89
imp 5637 89
imp 262 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
= 752 4976
imp 5647 89
all 5648
imp 5649 89
+ 4981 127
= 17 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5650 5656
imp 5657 89
imp 5658 89
imp 5622 5659
imp 5660 89
imp 5661 89
imp 262 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 119
imp 5646 5671
all 5672
imp 1600 1174
imp 5674 89
imp 5675 89
imp 262 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 1611 119
imp 5684 5685
all 5686
all 5687
spec 1190 127 2765
spec 5688 183 5689
spec 5673 1 5690
spec 5619 2547 5691
mp 2546 5692 2765
* 127 606
s 5694
+ 5695 1
= 5696 5320
imp 5697 89
all 5698
imp 5699 89
+ 5325 5694
= 17 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
imp 5700 5706
imp 5707 89
imp 5708 89
imp 5582 5709
imp 5710 89
imp 5711 89
imp 262 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5502 5720
imp 770 1325
all 5722
all 5723
imp 5724 864
imp 5725 89
imp 5726 89
imp 262 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 880 1325
all 5736
all 5737
s 4541
+ 5739 1
= 5740 889
imp 5741 89
all 5742
imp 5743 89
+ 894 4541
= 17 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5744 5750
imp 5751 89
imp 5752 89
imp 5738 5753
imp 5754 89
imp 5755 89
imp 262 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5735 5764
all 5765
spec 917 127 2765
spec 5766 17 5767
spec 5721 5 5768
mp 1185 5769 2765
mp 5579 5693 5770
intro 5771
intro 5772
gen 5773
gen 5774
gen 5775
gen 5776
mp 2554 5552 5777
intro 5778
= 127 18
imp 5280 2448
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 2242 4018
imp 3415 5786
imp 5787 89
imp 5785 5788
imp 5789 89
imp 5790 89
imp 2446 5791
imp 5792 89
imp 5793 89
imp 5266 5794
imp 5795 89
imp 5796 89
all 5797
= 142 2342
imp 2774 2241
* 606 599
= 5801 0
imp 5802 2241
imp 3106 2792
all 5804
all 5805
imp 5806 3760
imp 5807 89
imp 5808 89
imp 262 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
* 777 606
= 64 5818
imp 5819 89
imp 5817 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5802 89
imp 5826 2821
imp 2815 5827
imp 5828 89
imp 5825 5829
imp 5830 89
imp 5831 89
imp 5803 5832
imp 5833 89
imp 5834 89
imp 5800 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
= 5818 0
imp 5841 945
* 810 777
= 64 5843
imp 5844 89
imp 2874 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5841 89
imp 5851 2889
imp 2883 5852
imp 5853 89
imp 5850 5854
imp 5855 89
imp 5856 89
imp 5842 5857
imp 5858 89
imp 5859 89
imp 2843 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
+ 142 127
= 1 5866
imp 5865 5867
imp 3992 2343
= 2386 0
imp 5870 2343
imp 2352 3123
all 5872
all 5873
imp 5874 2373
imp 5875 89
imp 5876 89
imp 262 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
= 2385 5801
imp 5886 89
imp 5885 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5870 89
= 4013 69
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5893 5898
imp 3415 5899
imp 5900 89
imp 5892 5901
imp 5902 89
imp 5903 89
imp 5871 5904
imp 5905 89
imp 5906 89
imp 5869 5907
imp 5908 89
= 5866 0
imp 2774 5910
imp 5802 5910
+ 1309 810
= 184 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 2792
all 5918
all 5919
+ 777 606
s 5921
* 5922 5
s 5923
= 752 5924
imp 5925 89
all 5926
imp 5927 89
* 1 5924
+ 5929 127
= 17 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5928 5935
imp 5936 89
imp 5937 89
imp 5920 5938
imp 5939 89
imp 5940 89
imp 262 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 5820
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 5829
imp 5955 89
imp 5956 89
imp 5912 5957
imp 5958 89
imp 5959 89
imp 5911 5960
imp 5961 89
= 5843 0
imp 5963 945
* 1309 810
= 64 5965
imp 5966 89
imp 3238 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5963 89
imp 5973 3207
imp 3201 5974
imp 5975 89
imp 5972 5976
imp 5977 89
imp 5978 89
imp 5964 5979
imp 5980 89
imp 5981 89
imp 3222 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
+ 282 142
= 1 5988
imp 5987 5989
all 5990
imp 5962 5991
= 5965 0
imp 5993 945
* 1536 1309
= 64 5995
imp 5996 89
imp 3383 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 5993 89
imp 6003 3352
imp 3346 6004
imp 6005 89
imp 6002 6006
imp 6007 89
imp 6008 89
imp 5994 6009
imp 6010 89
imp 6011 89
imp 3367 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 1647
all 6018
imp 5862 6019
all 6020
imp 4796 1647
all 6022
imp 3864 6023
all 6024
all 6025
spec 1653 606 2765
spec 6026 2386 6027
spec 6021 2342 6028
spec 5992 59 6029
imp 3992 1409
imp 4093 1409
imp 1351 3123
all 6033
all 6034
imp 6035 1371
imp 6036 89
imp 6037 89
imp 262 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
= 1438 606
imp 6047 89
imp 6046 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
= 4013 17
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 4102 6058
imp 3415 6059
imp 6060 89
imp 6053 6061
imp 6062 89
imp 6063 89
imp 6032 6064
imp 6065 89
imp 6066 89
imp 6031 6067
imp 6068 89
= 1150 777
imp 6070 89
imp 2948 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
= 2816 127
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 2956 6081
imp 2815 6082
imp 6083 89
imp 6076 6084
imp 6085 89
imp 6086 89
imp 2913 6087
imp 6088 89
imp 6089 89
imp 2911 6090
imp 6091 89
imp 4540 4096
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 4102 2821
imp 2815 6098
imp 6099 89
imp 6097 6100
imp 6101 89
imp 6102 89
imp 6032 6103
imp 6104 89
imp 6105 89
imp 4523 6106
imp 6107 89
* 1 163
= 6109 5818
imp 6110 89
imp 5949 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
= 2816 163
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 5826 6121
imp 2815 6122
imp 6123 89
imp 6116 6124
imp 6125 89
imp 6126 89
imp 5912 6127
imp 6128 89
imp 6129 89
imp 5911 6130
imp 6131 89
imp 6108 6132
imp 6092 6133
imp 4102 6134
imp 2956 6135
imp 3437 6136
imp 2842 2241
imp 3075 2241
imp 3106 2860
all 6140
all 6141
imp 6142 3760
imp 6143 89
imp 6144 89
imp 262 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
= 1438 810
imp 6154 89
imp 6153 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
= 2884 17
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 3084 6165
imp 2883 6166
imp 6167 89
imp 6160 6168
imp 6169 89
imp 6170 89
imp 6139 6171
imp 6172 89
imp 6173 89
imp 6138 6174
imp 6175 89
imp 4580 2950
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 2956 2889
imp 2883 6182
imp 6183 89
imp 6181 6184
imp 6185 89
imp 6186 89
imp 2913 6187
imp 6188 89
imp 6189 89
imp 4564 6190
imp 6191 89
= 5988 0
imp 2842 6193
imp 5841 6193
+ 1536 1309
= 184 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 2860
all 6201
all 6202
s 2348
* 6204 5
s 6205
= 752 6206
imp 6207 89
all 6208
imp 6209 89
* 1 6206
+ 6211 127
= 17 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 6210 6217
imp 6218 89
imp 6219 89
imp 6203 6220
imp 6221 89
imp 6222 89
imp 262 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
= 2385 5843
imp 6232 89
imp 6231 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
= 2884 69
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 5851 6243
imp 2883 6244
imp 6245 89
imp 6238 6246
imp 6247 89
imp 6248 89
imp 6195 6249
imp 6250 89
imp 6251 89
imp 6194 6252
imp 6253 89
imp 6192 6254
imp 6176 6255
imp 2956 6256
imp 3084 6257
imp 3571 6258
all 6259
= 59 2250
imp 6261 89
all 6262
imp 6263 89
= 1 1536
imp 2211 6265
imp 6264 6266
all 6267
imp 6268 89
imp 3201 6269
imp 6270 89
imp 3160 4093
imp 3223 4093
imp 3269 3178
all 6274
all 6275
imp 6276 4495
imp 6277 89
imp 6278 89
imp 262 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
= 1438 1309
imp 6288 89
imp 6287 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
= 3202 17
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 3246 6299
imp 3201 6300
imp 6301 89
imp 6294 6302
imp 6303 89
imp 6304 89
imp 6273 6305
imp 6306 89
imp 6307 89
imp 6272 6308
imp 6309 89
imp 3075 947
imp 3192 3078
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 3084 3207
imp 3201 6317
imp 6318 89
imp 6316 6319
imp 6320 89
imp 6321 89
imp 6311 6322
imp 6323 89
imp 6324 89
imp 3161 6325
imp 6326 89
+ 599 17
= 6328 0
imp 3160 6329
imp 5963 6329
+ 2250 777
= 184 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 3178
all 6337
all 6338
+ 1309 599
s 6340
* 6341 5
s 6342
= 752 6343
imp 6344 89
all 6345
imp 6346 89
* 1 6343
+ 6348 127
= 17 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6347 6354
imp 6355 89
imp 6356 89
imp 6339 6357
imp 6358 89
imp 6359 89
imp 262 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
= 2385 5965
imp 6369 89
imp 6368 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
= 3202 69
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 5973 6380
imp 3201 6381
imp 6382 89
imp 6375 6383
imp 6384 89
imp 6385 89
imp 6331 6386
imp 6387 89
imp 6388 89
imp 6330 6389
imp 6390 89
imp 6327 6391
imp 6310 6392
imp 3084 6393
imp 3246 6394
imp 6271 6395
all 6396
all 6397
= 59 3107
imp 6399 89
all 6400
imp 6401 89
= 1 2250
imp 2211 6403
imp 6402 6404
all 6405
imp 6406 89
imp 3346 6407
imp 6408 89
imp 3368 1409
= 1438 1536
imp 6411 89
imp 4669 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
= 3347 17
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 3391 6422
imp 3346 6423
imp 6424 89
imp 6417 6425
imp 6426 89
imp 6427 89
imp 6410 6428
imp 6429 89
imp 6430 89
imp 4653 6431
imp 6432 89
imp 3223 947
imp 3337 3240
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 3246 3352
imp 3346 6440
imp 6441 89
imp 6439 6442
imp 6443 89
imp 6444 89
imp 6434 6445
imp 6446 89
imp 6447 89
imp 3306 6448
imp 6449 89
imp 3305 2343
imp 5993 2343
imp 2352 3323
all 6453
all 6454
imp 6455 2373
imp 6456 89
imp 6457 89
imp 262 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
= 2385 5995
imp 6467 89
imp 6466 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
= 3347 69
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6003 6478
imp 3346 6479
imp 6480 89
imp 6473 6481
imp 6482 89
imp 6483 89
imp 6452 6484
imp 6485 89
imp 6486 89
imp 6451 6487
imp 6488 89
imp 6450 6489
imp 6433 6490
imp 3246 6491
imp 3391 6492
imp 6409 6493
all 6494
all 6495
all 6496
= 59 2776
imp 6498 89
all 6499
imp 6500 89
= 1 3107
imp 2211 6502
imp 6501 6503
all 6504
imp 6505 89
imp 3494 6506
imp 6507 89
imp 3516 1409
= 1438 2250
imp 6510 89
imp 4734 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
= 3495 17
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 3539 6521
imp 3494 6522
imp 6523 89
imp 6516 6524
imp 6525 89
imp 6526 89
imp 6509 6527
imp 6528 89
imp 6529 89
imp 4717 6530
imp 6531 89
imp 3485 1613
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 4785
imp 6538 89
imp 6539 89
imp 2306 6540
imp 6541 89
imp 6542 89
imp 3454 6543
imp 6544 89
imp 3453 2343
* 1536 142
= 6547 0
imp 6548 2343
imp 2352 3471
all 6550
all 6551
imp 6552 2373
imp 6553 89
imp 6554 89
imp 262 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
* 2250 282
= 2385 6564
imp 6565 89
imp 6563 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6548 89
= 3495 69
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6572 6577
imp 3494 6578
imp 6579 89
imp 6571 6580
imp 6581 89
imp 6582 89
imp 6549 6583
imp 6584 89
imp 6585 89
imp 6546 6586
imp 6587 89
imp 6545 6588
imp 6532 6589
imp 1578 6590
imp 3539 6591
imp 6508 6592
all 6593
all 6594
all 6595
all 6596
= 59 2844
imp 6598 89
all 6599
imp 6600 89
= 1 2776
imp 2211 6602
imp 6601 6603
all 6604
imp 6605 89
imp 3617 6606
imp 6607 89
imp 4820 2282
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
= 3618 17
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 2242 6618
imp 3617 6619
imp 6620 89
imp 6613 6621
imp 6622 89
imp 6623 89
imp 2249 6624
imp 6625 89
imp 6626 89
imp 4806 6627
imp 6628 89
imp 3608 1613
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 4863
imp 6635 89
imp 6636 89
imp 2306 6637
imp 6638 89
imp 6639 89
imp 3577 6640
imp 6641 89
imp 3576 2343
imp 2352 3594
all 6644
all 6645
imp 6646 2373
imp 6647 89
imp 6648 89
imp 262 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 2388
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
= 3618 69
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 2394 6667
imp 3617 6668
imp 6669 89
imp 6662 6670
imp 6671 89
imp 6672 89
imp 2347 6673
imp 6674 89
imp 6675 89
imp 6643 6676
imp 6677 89
imp 6642 6678
imp 6629 6679
imp 1578 6680
imp 2242 6681
imp 6608 6682
all 6683
all 6684
all 6685
all 6686
all 6687
spec 2421 606 2765
spec 6688 599 6689
spec 6597 282 6690
spec 6497 127 6691
spec 6398 17 6692
spec 6260 5 6693
spec 6137 1 6694
mp 3426 6695 2765
mp 4102 6696 2765
mp 2242 6697 2765
mp 6069 6698 2765
mp 5796 6699 2765
mp 5909 6030 6700
spec 5868 142 6701
mp 5840 6702 2765
mp 5799 2765 6703
intro 6704
gen 6705
mp 5798 2765 6706
intro 6707
dne 6708
mp 5780 2765 6709
intro 6710
gen 6711
mp 2466 2765 6712
intro 6713
dne 6714
intro 6715
intro 6716
intro 6717
gen 6718
gen 6719
gen 6720
intro 6721
intro 6722
intro 6723
gen 6724
gen 6725
gen 6726
mp 2511 5779 6727
intro 6728
imp 3992 5910
imp 5870 5910
imp 5917 3123
all 6732
all 6733
imp 6734 5938
imp 6735 89
imp 6736 89
imp 262 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
* 1 436
= 6746 5801
imp 6747 89
imp 6745 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
= 4013 436
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 5893 6758
imp 3415 6759
imp 6760 89
imp 6753 6761
imp 6762 89
imp 6763 89
imp 6731 6764
imp 6765 89
imp 6766 89
imp 6730 6767
imp 6768 89
imp 6046 2282
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 2242 6058
imp 3415 6775
imp 6776 89
imp 6774 6777
imp 6778 89
imp 6779 89
imp 2249 6780
imp 6781 89
imp 6782 89
imp 6031 6783
imp 6784 89
imp 2774 6193
imp 5802 6193
imp 6200 2792
all 6788
all 6789
imp 6790 6220
imp 6791 89
imp 6792 89
imp 262 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
* 1 2020
= 6802 5818
imp 6803 89
imp 6801 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
= 2816 2020
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 5826 6814
imp 2815 6815
imp 6816 89
imp 6809 6817
imp 6818 89
imp 6819 89
imp 6787 6820
imp 6821 89
imp 6822 89
imp 6786 6823
imp 6824 89
= 247 51
imp 6826 89
all 6827
imp 6828 89
spec 196 51 2765
= 2838 5
imp 6831 89
all 6832
imp 6833 89
= 247 5
imp 6835 89
all 6836
imp 6837 89
imp 6834 6838
imp 2883 6839
imp 123 6838
imp 1712 6841
all 6842
spec 140 246 2765
spec 6843 777 6844
spec 6840 51 6845
mp 2815 2765 2765
intro 6847
intro 6848
mp 3436 2765 6849
intro 6850
dne 6851
mp 2815 6846 6852
mp 2774 6853 2765
mp 6829 6830 6854
intro 6855
dne 6856
intro 6857
mp 6786 2765 6858
= 0 5801
= 319 5818
imp 6861 89
all 6862
imp 6863 89
spec 4892 5801 4893
= 319 777
imp 6866 89
all 6867
imp 6868 89
= 319 810
imp 6870 89
all 6871
imp 6872 89
* 810 5
= 319 6874
imp 6875 89
all 6876
imp 6877 89
imp 332 6878
imp 6873 6879
spec 339 606 2765
spec 6880 599 6881
= 0 606
imp 6883 89
= 2 777
imp 6885 89
all 6886
imp 6887 89
spec 4924 606 4925
spec 112 606 2765
mp 6888 6889 6890
subst 206 0 606 2765 4930
mp 2912 2765 6892
intro 6893
mp 6884 6891 6894
mp 6869 6882 6895
mp 4915 6896 4934
mp 6864 6865 6897
= 1 5818
refl 5801
law 6900
subst 6899 5801 0 2765 6901
mp 6860 6898 6902
intro 6903
mp 5802 6904 2765
intro 6905
dne 6906
intro 6907
mp 6787 2765 6908
s 2020
+ 6910 1
= 6911 5924
imp 6912 89
all 6913
imp 6914 89
+ 5929 2020
= 17 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6915 6921
imp 6922 89
imp 6923 89
imp 6734 6924
imp 6925 89
imp 6926 89
imp 262 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
* 59 436
= 6936 5801
imp 6937 89
imp 6935 6938
imp 6939 89
spec 6807 59 2765
= 1216 6206
imp 6942 89
all 6943
imp 6944 89
+ 6211 1214
= 17 6946
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 6945 6951
imp 6952 89
imp 6953 89
imp 6790 6954
imp 6955 89
imp 6956 89
imp 262 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 2948 6965
imp 770 2860
all 6967
all 6968
imp 6969 864
imp 6970 89
imp 6971 89
imp 262 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
+ 2250 599
= 184 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 2860
all 6986
all 6987
* 599 127
s 6989
+ 6990 1
+ 1309 142
s 6992
* 6993 5
s 6994
= 6991 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 6989
= 17 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
imp 7008 89
imp 6988 7009
imp 7010 89
imp 7011 89
imp 262 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 6980 7020
all 7021
imp 2917 3123
all 7023
all 7024
imp 7025 4051
imp 7026 89
imp 7027 89
imp 262 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 770 3178
all 7037
all 7038
imp 7039 864
imp 7040 89
imp 7041 89
imp 262 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
+ 3107 599
= 184 7051
imp 7052 89
all 7053
imp 7054 89
imp 7055 3178
all 7056
all 7057
+ 1536 142
s 7059
* 7060 5
s 7061
= 1216 7062
imp 7063 89
all 7064
imp 7065 89
* 1 7062
+ 7067 1214
= 17 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7066 7073
imp 7074 89
imp 7075 89
imp 7058 7076
imp 7077 89
imp 7078 89
imp 262 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7050 7087
all 7088
all 7089
imp 5817 7090
imp 770 3323
all 7092
all 7093
imp 7094 864
imp 7095 89
imp 7096 89
imp 262 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 1210 3323
all 7106
all 7107
imp 7108 1234
imp 7109 89
imp 7110 89
imp 262 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7105 7119
all 7120
all 7121
imp 6980 7122
all 7123
spec 1251 777 2765
spec 7124 282 7125
spec 7091 5 7126
mp 7036 7127 2765
spec 7022 142 7128
spec 6966 1 7129
mp 6046 7130 2765
mp 6935 2765 7131
* 69 2020
= 7133 1
* 2547 1438
* 2143 2547
= 7136 1
* 606 1438
* 777 2547
= 7139 4013
refl 7138
law 7141
subst 7140 1438 599 2765 7142
* 1 2547
= 7136 7144
refl 7135
law 7146
subst 7145 2547 606 2765 7147
subst 7137 7138 5801 7143 7148
* 5 2148
* 1 7150
= 1 7136
* 1 2148
* 5 7153
* 127 142
* 5 7155
* 17 7156
= 7157 1
* 64 2148
* 5 17
* 7160 1
* 5 70
= 7161 7162
spec 86 1 2765
spec 85 5 7164
spec 7163 2148 7165
* 59 2148
* 69 7155
* 1 7155
= 7168 7169
= 70 1438
spec 66 5 2765
spec 7171 1 7172
refl 7167
law 7174
subst 7170 59 64 7173 7175
= 1 7168
* 163 1
* 127 59
= 7178 7179
all 7180
spec 86 5 2765
spec 7181 1 7182
spec 84 2148 7183
subst 7177 7167 7154 7184 7175
subst 7158 7167 7159 7176 7185
subst 7158 7159 7151 7166 7186
* 127 1438
* 5 7188
* 142 2547
* 17 7190
= 7191 70
= 7190 1
* 5 2020
= 7194 59
* 1 142
= 1011 7196
spec 66 127 2765
spec 7197 17 7198
refl 6746
law 7200
subst 7195 436 2148 7199 7201
* 1150 17
* 5 142
* 7204 1
* 5 1011
= 7205 7206
spec 85 127 7164
spec 7207 17 7208
* 341 17
* 1926 127
= 7211 1150
spec 7197 1 7198
refl 7210
law 7214
subst 7212 341 1150 7213 7215
= 1 7211
* 1926 1
* 142 59
= 7218 7219
* 1894 1
* 282 59
= 7221 7222
all 7223
spec 86 127 2765
spec 7224 1 7225
spec 7220 17 7226
subst 7217 7210 7188 7227 7215
subst 7193 7210 7203 7216 7228
subst 7193 7203 6746 7209 7229
subst 7193 6746 7153 7202 7230
refl 7189
law 7232
subst 7192 7188 7153 7231 7233
* 2143 1
* 17 1011
= 7235 7236
spec 7181 127 7182
spec 7237 1438 7238
subst 7137 7189 7154 7234 7239
subst 7137 7154 7151 7187 7240
subst 7152 7135 7151 7241 7147
* 64 436
* 7160 2020
= 7244 7161
refl 7243
law 7246
subst 7245 436 2148 7199 7247
= 7133 6802
refl 6936
law 7250
subst 7249 59 64 7173 7251
subst 7134 7243 7159 7248 7252
subst 7134 7159 7151 7166 7253
subst 7134 7151 7135 7242 7254
subst 7134 7135 5801 7149 7255
mp 6937 7132 7256
intro 7257
mp 6940 6941 7258
intro 7259
mp 6809 2765 7260
= 2816 142
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
= 2884 282
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
= 2884 1894
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 2889 7276
imp 7271 7277
imp 3571 7278
imp 3207 6380
imp 6299 7280
imp 6271 7281
all 7282
spec 2224 777 2765
spec 7283 127 7284
spec 7279 17 7285
mp 3437 7286 2765
imp 2912 2241
= 7196 777
imp 7289 89
imp 5817 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 2956 7266
imp 2815 7296
imp 7297 89
imp 7295 7298
imp 7299 89
imp 7300 89
imp 7288 7301
imp 7302 89
imp 7303 89
imp 5800 7304
imp 7305 89
imp 2842 4093
imp 3075 4093
imp 3269 2860
all 7309
all 7310
imp 7311 4495
imp 7312 89
imp 7313 89
imp 262 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 3078
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 3087
imp 7328 89
imp 7329 89
imp 7308 7330
imp 7331 89
imp 7332 89
imp 7307 7333
imp 7334 89
imp 7335 3086
imp 3257 3248
all 7337
imp 3897 3888
all 7339
all 7340
spec 1479 777 2765
spec 7341 606 7342
spec 7338 282 7343
spec 7336 127 7344
mp 7306 7345 2765
mp 2815 7346 6852
mp 2956 7347 2765
mp 7266 7287 7348
imp 4093 1534
= 1150 606
imp 7351 89
imp 2948 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 4102 6081
imp 2815 7358
imp 7359 89
imp 7357 7360
imp 7361 89
imp 7362 89
imp 7350 7363
imp 7364 89
imp 7365 89
imp 2911 7366
imp 7367 89
imp 6153 2950
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7373 6184
imp 7374 89
imp 7375 89
imp 7288 7376
imp 7377 89
imp 7378 89
imp 6138 7379
imp 7380 89
imp 7381 6183
imp 3238 3078
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 6319
imp 7388 89
imp 7389 89
imp 3076 7390
imp 7391 89
imp 7392 89
imp 3222 7393
imp 7394 89
imp 7395 6318
all 7396
spec 7341 599 7342
spec 7397 142 7398
spec 7382 17 7399
mp 7368 7400 2765
mp 2815 7401 6852
mp 4102 7402 2765
mp 6081 7349 7403
intro 7404
intro 7405
mp 6816 7261 7406
intro 7407
mp 6819 6909 7408
intro 7409
mp 6822 6859 7410
intro 7411
intro 7412
mp 2281 2765 2765
intro 7414
intro 7415
mp 6770 2765 7416
intro 7417
dne 7418
mp 2281 7413 7419
intro 7420
mp 6046 2765 2765
intro 7422
intro 7423
mp 6770 2765 7424
intro 7425
dne 7426
mp 6046 7421 7427
intro 7428
mp 6771 7429 2765
mp 6825 2765 7430
intro 7431
gen 7432
mp 6773 2765 7433
intro 7434
dne 7435
intro 7436
mp 6776 2765 2765
intro 7438
intro 7439
mp 6778 2765 7440
intro 7441
dne 7442
mp 6776 7437 7443
intro 7444
mp 6774 2765 2765
intro 7446
intro 7447
mp 6778 2765 7448
intro 7449
dne 7450
mp 6774 7445 7451
intro 7452
mp 6779 2765 2765
intro 7454
intro 7455
mp 6781 2765 7456
intro 7457
dne 7458
mp 6779 7453 7459
intro 7460
mp 2249 2765 2765
intro 7462
intro 7463
mp 6781 2765 7464
intro 7465
dne 7466
mp 2249 7461 7467
intro 7468
mp 6782 2765 2765
intro 7470
intro 7471
mp 6784 2765 7472
intro 7473
dne 7474
mp 6782 7469 7475
intro 7476
mp 6031 2765 2765
intro 7478
intro 7479
mp 6784 2765 7480
intro 7481
dne 7482
mp 6031 7477 7483
intro 7484
mp 6785 7485 2765
intro 7486
mp 2283 2765 7416
intro 7488
dne 7489
mp 2281 7487 7490
intro 7491
mp 2280 2765 2765
intro 7493
intro 7494
mp 2283 2765 7495
intro 7496
dne 7497
mp 2280 7492 7498
intro 7499
mp 2284 7500 2765
mp 6769 2765 7501
intro 7502
gen 7503
mp 2286 2765 7504
intro 7505
dne 7506
intro 7507
mp 2295 2765 2765
intro 7509
intro 7510
mp 2297 2765 7511
intro 7512
dne 7513
mp 2295 7508 7514
intro 7515
mp 2287 2765 2765
intro 7517
intro 7518
mp 2297 2765 7519
intro 7520
dne 7521
mp 2287 7516 7522
intro 7523
mp 2298 2765 2765
intro 7525
intro 7526
mp 2300 2765 7527
intro 7528
dne 7529
mp 2298 7524 7530
intro 7531
mp 2300 2765 7464
intro 7533
dne 7534
mp 2249 7532 7535
intro 7536
mp 2301 2765 2765
intro 7538
intro 7539
mp 2303 2765 7540
intro 7541
dne 7542
mp 2301 7537 7543
intro 7544
mp 2248 2765 2765
intro 7546
intro 7547
mp 2303 2765 7548
intro 7549
dne 7550
mp 2248 7545 7551
intro 7552
mp 2304 7553 2765
intro 7554
intro 7555
intro 7556
intro 7557
intro 7558
gen 7559
gen 7560
gen 7561
gen 7562
gen 7563
gen 7564
gen 7565
mp 2422 6729 7566
intro 7567
imp 349 1043
imp 1043 349
imp 7570 89
imp 7569 7571
imp 584 2183
all 7573
imp 455 1092
imp 371 7575
all 7576
= 59 161
imp 7578 89
all 7579
imp 7580 89
imp 7581 371
imp 371 7581
imp 7583 89
imp 7582 7584
imp 7585 89
imp 7577 7586
all 7587
spec 2209 5 2765
spec 7588 1 7589
spec 2207 17 7590
imp 2211 5138
imp 455 7592
all 7593
imp 7594 89
imp 1009 7595
mp 7594 2765 2765
intro 7597
intro 7598
mp 7596 2765 7599
intro 7600
dne 7601
spec 7593 1 7602
mp 584 7603 2765
mp 2211 7604 2765
subst 584 1 127 7605 2765
mp 1952 2765 7606
intro 7607
dne 7608
intro 7609
intro 7610
gen 7611
mp 7574 7591 7612
mp 7569 2765 2765
intro 7614
intro 7615
mp 7572 7613 7616
intro 7617
dne 7618
mp 349 7619 2765
mp 1043 2765 7620
intro 7621
intro 7622
intro 7623
intro 7624
gen 7625
gen 7626
gen 7627
mp 2225 7568 7628
intro 7629
imp 2152 371
imp 371 2152
imp 7632 89
imp 7631 7633
= 59 7155
imp 7635 89
all 7636
imp 7637 89
imp 7638 503
imp 503 7638
imp 7640 89
imp 7639 7641
imp 7642 89
imp 7577 7643
imp 7581 584
imp 584 7581
imp 7646 89
imp 7645 7647
imp 7648 89
imp 2185 7649
all 7650
spec 2197 5 2765
spec 7651 17 7652
spec 7644 1 7653
mp 2201 7654 2765
mp 7631 2765 2765
intro 7656
intro 7657
mp 7634 7655 7658
intro 7659
dne 7660
= 341 1150
spec 66 17 2765
spec 7662 5 7663
subst 1039 69 7160 7664 2765
mp 2152 7661 7665
intro 7666
mp 2202 2765 7667
= 1 436
refl 69
law 7670
subst 7669 69 7160 7664 7671
= 70 127
imp 7673 89
all 7674
imp 7675 89
= 70 163
imp 7677 89
all 7678
imp 7679 89
imp 7676 7680
spec 352 1 2765
spec 351 5 7682
spec 7681 17 7683
mp 371 7684 2765
subst 1039 7160 69 7672 7685
intro 7686
mp 2203 7668 7687
intro 7688
intro 7689
gen 7690
gen 7691
gen 7692
mp 2210 7630 7693
intro 7694
* 17 51
spec 53 17 2765
= 59 163
imp 7698 89
all 7699
imp 7700 89
imp 503 1677
imp 371 7702
all 7703
imp 7704 89
imp 2170 7705
imp 7706 89
imp 7707 89
imp 97 7708
imp 7709 89
= 55 127
imp 7711 89
all 7712
imp 7713 89
imp 584 1677
imp 503 7715
all 7716
imp 7717 89
imp 7714 7718
imp 7719 89
imp 7720 89
imp 2170 7721
imp 7722 89
= 59 2020
imp 7724 89
all 7725
imp 7726 89
* 142 51
= 59 7728
imp 7729 89
all 7730
imp 7731 89
imp 7727 7732
imp 7581 7733
imp 7723 7734
= 55 142
imp 7736 89
all 7737
imp 7738 89
imp 455 1677
imp 584 7740
all 7741
imp 7742 89
imp 7739 7743
imp 7744 89
imp 7745 89
imp 7714 7746
imp 7747 89
= 59 7696
imp 7749 89
all 7750
imp 7751 89
imp 2147 7752
imp 2152 7753
imp 7748 7754
all 7755
imp 2128 584
imp 455 7757
all 7758
imp 7759 89
imp 2120 7760
imp 7761 89
imp 7762 89
imp 2124 7763
imp 7764 89
imp 2142 2152
imp 2147 7766
imp 7765 7767
all 7768
all 7769
spec 2159 1 2765
spec 2158 5 7771
spec 7770 51 7772
spec 7756 17 7773
spec 7735 1 7774
spec 2181 1 2765
spec 2180 5 7776
mp 2185 7777 2765
mp 7710 7775 7778
= 1438 70
spec 7699 17 2765
= 1 163
spec 7662 1 7663
refl 70
law 7784
subst 7782 70 1438 7783 7785
mp 7780 7781 7786
intro 7787
mp 7701 7779 7788
mp 2189 7789 2765
subst 1039 7696 17 7697 7790
intro 7791
mp 2190 2765 7792
= 70 142
imp 7794 89
all 7795
imp 7796 89
= 70 1926
imp 7798 89
all 7799
imp 7800 89
imp 7797 7801
spec 351 17 7682
spec 7802 5 7803
mp 503 7804 2765
intro 7805
mp 2191 7793 7806
intro 7807
intro 7808
gen 7809
gen 7810
gen 7811
mp 2198 7695 7812
intro 7813
spec 97 5 2765
mp 2170 2765 7815
spec 97 1 2765
mp 97 2765 7817
spec 2162 1 2765
spec 2161 51 7819
spec 7573 1 2765
mp 503 7821 2765
mp 371 7822 2765
mp 1092 7820 7823
intro 7824
intro 7825
gen 7826
mp 2173 7818 7827
intro 7828
mp 2176 7816 7829
intro 7830
intro 7831
gen 7832
gen 7833
mp 2182 7814 7834
intro 7835
spec 92 5 2765
subst 1043 5 1 2765 7837
intro 7838
gen 7839
gen 7840
mp 2163 7836 7841
intro 7842
* 127 599
= 59 7844
imp 7845 89
all 7846
imp 7847 89
= 59 884
imp 7849 89
all 7850
imp 7851 89
* 142 606
= 59 7853
imp 7854 89
all 7855
imp 7856 89
= 59 5553
imp 7858 89
all 7859
imp 7860 89
imp 7861 371
imp 7857 7862
all 7863
imp 7864 89
imp 7852 7865
imp 7866 89
imp 7867 89
imp 7848 7868
imp 7869 89
imp 7870 89
all 7871
* 282 777
= 59 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 1846
all 7878
imp 7879 89
imp 371 7880
imp 7881 89
imp 7882 89
imp 7857 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
spec 2111 7204 2765
spec 7888 2547 7889
= 70 7155
imp 7891 89
all 7892
imp 7893 89
= 341 884
imp 7895 89
all 7896
imp 7897 89
= 341 7844
imp 7899 89
all 7900
imp 7901 89
mp 7867 2765 2765
intro 7903
intro 7904
mp 7869 2765 7905
intro 7906
dne 7907
mp 7864 2765 2765
intro 7909
intro 7910
mp 7866 7908 7911
intro 7912
dne 7913
spec 7863 17 7914
= 2138 2138
spec 7900 282 2765
refl 2138
law 7918
mp 7916 7917 7919
intro 7920
mp 7902 7915 7921
= 2143 2143
spec 7896 142 2765
refl 2143
law 7925
mp 7923 7924 7926
intro 7927
mp 7898 7922 7928
= 341 4353
imp 7930 89
all 7931
imp 7932 89
= 70 4353
imp 7934 89
all 7935
imp 7936 89
imp 1043 1015
imp 1952 7938
imp 1039 1346
imp 1450 7940
all 7941
spec 1047 17 2765
spec 7942 5 7943
spec 7939 7155 7944
= 341 5553
imp 7946 89
all 7947
imp 7948 89
= 341 7853
imp 7950 89
all 7951
imp 7952 89
* 282 606
= 59 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 503
imp 7877 7959
= 70 5553
imp 7961 89
all 7962
imp 7963 89
all 7960
imp 7965 89
imp 7964 7966
= 70 7853
imp 7968 89
all 7969
imp 7970 89
imp 7967 89
imp 7972 89
imp 7971 7973
mp 7972 2765 2765
intro 7975
intro 7976
mp 7974 2765 7977
intro 7978
dne 7979
mp 7965 2765 2765
intro 7981
intro 7982
mp 7967 7980 7983
intro 7984
dne 7985
spec 7960 17 7986
mp 7953 7987 2765
mp 7949 7988 2765
mp 345 7945 7989
= 59 4371
imp 7991 89
all 7992
imp 7993 89
* 4063 1
= 7995 1894
imp 7996 89
all 7997
imp 7998 89
imp 1039 7999
* 599 17
* 8001 1
* 599 5
= 8002 8003
imp 8004 89
all 8005
imp 8006 89
imp 1039 8007
all 8008
spec 2115 127 2765
spec 8009 1 8010
spec 8000 142 8011
imp 4086 2128
imp 2233 8013
= 1342 599
imp 8015 89
all 8016
imp 8017 89
all 8014
imp 8019 89
imp 8018 8020
= 1342 606
imp 8022 89
all 8023
imp 8024 89
imp 8021 89
imp 8026 89
imp 8025 8027
mp 8026 2765 2765
intro 8029
intro 8030
mp 8028 2765 8031
intro 8032
dne 8033
mp 8019 2765 2765
intro 8035
intro 8036
mp 8021 8034 8037
intro 8038
dne 8039
spec 8014 1 8040
= 7218 7853
imp 8042 89
all 8043
imp 8044 89
imp 7999 1039
imp 1578 8046
imp 8007 1039
imp 2242 8048
all 8049
spec 1303 127 2765
spec 8050 1 8051
spec 8047 599 8052
mp 1446 8053 2765
refl 341
law 8055
subst 4033 341 5 2765 8056
mp 7971 2765 2765
intro 8058
intro 8059
mp 7974 2765 8060
intro 8061
dne 8062
subst 7877 5 341 8057 8063
mp 8045 8054 8064
mp 4086 8041 8065
= 7218 5553
imp 8067 89
all 8068
imp 8069 89
spec 8047 282 8052
mp 1446 8071 2765
mp 7964 2765 2765
intro 8073
intro 8074
mp 7967 7980 8075
intro 8076
dne 8077
subst 7958 5 341 8057 8078
mp 8070 8072 8079
mp 2128 8066 8080
mp 455 8012 8081
subst 7994 341 5 2765 8082
mp 7937 7990 8083
mp 7933 2765 8084
intro 8085
gen 8086
mp 1042 7929 8087
intro 8088
dne 8089
mp 7894 2765 8090
intro 8091
gen 8092
mp 7872 7890 8093
intro 8094
dne 8095
mp 2152 2765 8096
intro 8097
= 1150 0
subst 8099 0 5 4942 4254
refl 7160
law 8101
subst 2624 7160 0 8100 8102
spec 102 1 2765
subst 1039 0 7160 8103 8104
mp 2152 2765 8105
intro 8106
mp 2423 8098 8107
intro 8108
dne 8109
intro 8110
intro 8111
intro 8112
gen 8113
gen 8114
gen 8115
gen 8116
gen 8117
mp 2160 7843 8118
intro 8119
* 2020 1
= 8121 161
imp 8122 89
all 8123
imp 8124 89
spec 8123 1 2765
* 2020 5
= 8127 1
* 127 70
* 142 163
= 8130 1011
refl 8129
law 8132
subst 8131 70 5 2765 8133
= 1 8130
= 8130 1
subst 8131 70 1438 7783 8133
subst 8136 7188 7153 7231 8137
subst 8135 8129 7153 8138 8133
* 2148 1
* 7155 5
= 8141 1
* 17 1150
* 127 7204
= 8144 1
* 1438 127
* 2547 1
* 5 341
= 8147 8148
spec 85 17 7164
spec 8149 127 8150
* 70 127
* 163 142
= 8153 7196
refl 8152
law 8155
subst 8154 70 1438 7783 8156
= 1 8153
all 7220
spec 86 17 2765
spec 8159 1 8160
spec 7180 127 8161
subst 8158 8152 8143 8162 8156
subst 8145 8152 8146 8157 8163
subst 8145 8146 7153 8151 8164
* 17 341
* 127 1926
= 8167 341
refl 8166
law 8169
subst 8168 341 1150 7213 8170
* 7155 1
* 127 1011
= 8172 8173
spec 8159 127 8160
spec 8174 1 8175
subst 8142 8166 8143 8171 8176
subst 8142 8143 7153 8165 8177
= 8127 64
refl 1295
law 8180
subst 8179 436 2148 7199 8181
subst 8128 8140 7153 8178 8182
subst 8128 7153 8129 8139 8183
subst 8128 8129 163 8134 8184
mp 1296 8126 8185
intro 8186
mp 8125 2765 8187
intro 8188
gen 8189
mp 1038 2765 8190
intro 8191
dne 8192
intro 8193
gen 8194
gen 8195
gen 8196
mp 2116 8120 8197
intro 8198
= 25 17
imp 8200 89
all 8201
imp 8202 89
= 128 127
imp 8204 89
all 8205
imp 8206 89
imp 455 1846
all 8208
imp 8209 89
imp 371 8210
imp 8211 89
imp 8212 89
imp 584 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8207 8218
= 25 142
imp 8220 89
all 8221
imp 8222 89
imp 8223 2106
all 8224
spec 2109 5 2765
spec 8225 5 8226
spec 8219 1 8227
spec 107 5 2765
mp 8203 8228 8229
gen 8230
gen 8231
mp 2112 8199 8232
intro 8233
= 25 386
imp 8235 89
all 8236
imp 8237 89
imp 8238 2106
all 8239
all 8240
imp 2109 8241
all 8242
= 25 0
imp 8244 89
all 8245
imp 8246 89
imp 8247 2106
all 8248
all 8249
ind 2109
imp 503 1785
all 8252
imp 8253 89
imp 92 8254
imp 8255 89
imp 8256 89
imp 371 8257
imp 8258 89
spec 2104 1 2765
= 70 17
imp 8261 89
all 8262
imp 8263 89
imp 503 503
imp 371 8265
all 8266
imp 8267 89
imp 8264 8268
imp 8269 89
imp 8270 89
imp 1039 8271
imp 8272 89
spec 1783 5 2765
mp 8247 8274 2765
subst 1647 5 0 8275 4941
spec 1793 1 2765
subst 8273 0 5 8276 8277
mp 8259 8260 8278
intro 8279
intro 8280
gen 8281
gen 8282
mp 8250 8251 8283
imp 947 3826
= 1811 17
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
imp 510 8290
imp 8291 89
imp 580 8292
imp 8293 89
imp 8285 8294
imp 8295 89
imp 8296 89
all 8297
spec 1844 1 2765
spec 1843 5 8299
imp 2097 89
all 8301
imp 8302 89
imp 1978 89
all 8304
= 25 282
imp 8306 89
all 8307
imp 8308 89
imp 8309 2106
= 25 599
imp 8311 89
all 8312
imp 8313 89
imp 8314 2106
all 8315
spec 8316 1 2765
spec 8310 17 8317
= 7 648
imp 8319 89
all 8320
imp 8321 89
spec 355 1 2765
spec 354 127 8323
= 128 648
imp 8325 89
all 8326
imp 8327 89
imp 722 201
imp 2077 8329
= 752 17
imp 8331 89
all 8332
imp 8333 89
= 752 5
imp 8335 89
all 8336
imp 8337 89
imp 123 8338
imp 8334 8339
all 8340
spec 140 208 2765
spec 8341 17 8342
spec 8330 386 8343
mp 8293 2765 2765
intro 8345
intro 8346
mp 8295 2765 8347
intro 8348
dne 8349
= 0 17
imp 8351 89
= 2 127
imp 8353 89
all 8354
imp 8355 89
spec 4924 17 4925
spec 112 17 2765
mp 8356 8357 8358
subst 206 0 17 2765 4930
mp 947 2765 8360
intro 8361
mp 8352 8359 8362
mp 580 8350 8363
mp 510 2765 2765
intro 8365
intro 8366
mp 8291 8364 8367
intro 8368
dne 8369
mp 510 8344 8370
mp 8328 8371 2765
mp 8322 8324 8372
mp 451 8318 8373
imp 2128 1962
all 8375
imp 8376 89
imp 584 8377
imp 8378 89
imp 8379 89
imp 455 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
spec 8383 1 2765
= 17 127
imp 1534 8387
= 319 282
imp 8389 89
all 8390
imp 8391 89
+ 1342 127
= 8393 142
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 2019 8398
imp 8399 89
imp 8392 8400
imp 8401 89
imp 8388 8402
imp 8403 89
imp 2128 371
imp 584 8405
all 8406
imp 8407 89
imp 455 8408
imp 8409 89
imp 8410 89
imp 503 8411
imp 8412 89
imp 8413 8382
imp 8404 8414
= 5 142
imp 2241 8416
= 319 599
imp 8418 89
all 8419
imp 8420 89
+ 1579 17
= 8422 282
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 770 8427
imp 8428 89
imp 8421 8429
imp 8430 89
imp 8417 8431
imp 8432 89
imp 4086 371
imp 503 8434
all 8435
imp 8436 89
imp 2128 8437
imp 8438 89
imp 8439 89
imp 371 8440
imp 8441 89
imp 4086 8405
all 8443
imp 8444 89
imp 455 8445
imp 8446 89
imp 8447 89
imp 2128 8448
imp 8449 89
imp 8442 8450
imp 8433 8451
all 8452
imp 4093 2072
+ 2288 17
= 8455 127
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 952 8460
imp 8461 89
imp 4915 8462
imp 8463 89
imp 8454 8464
imp 8465 89
imp 2233 371
imp 503 8467
all 8468
imp 8469 89
imp 4086 8470
imp 8471 89
imp 8472 89
imp 371 8473
imp 8474 89
imp 2233 1855
all 8476
imp 8477 89
imp 503 8478
imp 8479 89
imp 8480 89
imp 4086 8481
imp 8482 89
imp 8475 8483
imp 8466 8484
all 8485
all 8486
spec 2102 127 2765
spec 8487 17 8488
spec 8453 5 8489
spec 8415 1 8490
mp 2089 8491 2765
mp 1978 8492 2765
mp 2097 8386 8493
intro 8494
mp 8385 2765 8495
intro 8496
gen 8497
mp 8305 8374 8498
intro 8499
dne 8500
mp 8303 2765 8501
intro 8502
gen 8503
mp 8298 8300 8504
intro 8505
dne 8506
mp 2106 2765 8507
intro 8508
subst 8273 0 5 4942 8277
mp 8259 8260 8510
intro 8511
mp 2106 2765 8512
intro 8513
mp 2423 8509 8514
intro 8515
dne 8516
intro 8517
gen 8518
gen 8519
intro 8520
gen 8521
mp 8243 8284 8522
mp 2110 8234 8523
intro 8524
imp 455 8405
all 8526
imp 8527 89
imp 455 8528
imp 8529 89
imp 8530 89
imp 584 8531
imp 8532 89
imp 8533 8382
imp 2128 1846
all 8535
imp 8536 89
imp 371 8537
imp 8538 89
imp 8539 89
imp 455 8540
imp 8541 89
imp 503 8405
all 8543
imp 8544 89
imp 455 8545
imp 8546 89
imp 8547 89
imp 371 8548
imp 8549 89
imp 8542 8550
all 8551
spec 1866 17 2765
spec 8552 127 8553
spec 8534 1 8554
+ 142 1342
= 1904 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
+ 142 8003
+ 282 1579
= 8564 8565
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8413 8533
imp 8572 8573
* 606 5
+ 282 8575
+ 127 2288
= 8576 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 455 8434
all 8585
imp 8586 89
imp 2128 8587
imp 8588 89
imp 8589 89
imp 584 8590
imp 8591 89
imp 8592 8442
imp 8584 8593
all 8594
* 777 5
+ 142 8596
+ 127 4013
= 8597 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 584 8467
all 8606
imp 8607 89
imp 4086 8608
imp 8609 89
imp 8610 89
imp 503 8611
imp 8612 89
imp 8613 8475
imp 8605 8614
all 8615
all 8616
spec 1983 127 2765
spec 8617 5 8618
spec 8595 17 8619
spec 8574 1 8620
imp 1534 1809
+ 1342 5
= 8623 142
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 2029 8628
imp 8629 89
imp 8392 8630
imp 8631 89
imp 8622 8632
imp 8633 89
+ 17 8003
= 8635 8565
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8634 8642
imp 945 5138
= 1829 282
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
imp 466 8649
imp 8650 89
imp 328 8651
imp 8652 89
imp 8644 8653
imp 8654 89
+ 599 341
= 1882 8656
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8655 8663
all 8664
spec 2070 17 2765
spec 8665 127 8666
spec 8643 5 8667
mp 2089 8668 2765
mp 8563 8621 8669
mp 1978 8670 2765
mp 1970 8555 8671
intro 8672
intro 8673
gen 8674
gen 8675
gen 8676
gen 8677
mp 2103 8525 8678
intro 8679
imp 947 206
+ 163 1
= 8682 142
imp 8683 89
imp 1988 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 580 8689
imp 8690 89
imp 8681 8691
imp 8692 89
imp 8693 89
all 8694
= 1795 282
imp 8696 89
imp 510 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 328 8702
imp 8703 89
imp 2006 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
spec 2014 17 2765
spec 8709 5 8710
+ 282 1011
= 1927 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
spec 8717 1 2765
+ 5 70
* 17 0
+ 127 8722
= 8721 8723
spec 2062 0 2765
= 1882 1
+ 163 17
= 8727 1
* 127 0
+ 142 8729
= 1 8730
= 8730 1
add0 127
law 8733
= 8730 143
mul0 17
law 8736
refl 8723
law 8738
subst 8735 8722 0 8737 8739
subst 8732 5230 127 8734 8740
subst 8731 8723 127 8741 8739
= 5 127
imp 947 8743
+ 341 17
= 8745 142
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
imp 827 8750
imp 8751 89
imp 580 8752
imp 8753 89
imp 8744 8754
imp 8755 89
= 162 282
imp 8757 89
imp 2029 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 447 8763
imp 8764 89
imp 2715 8765
imp 8766 89
imp 1409 5138
+ 1011 5
= 8769 282
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 1988 8774
imp 8775 89
imp 447 8776
imp 8777 89
imp 8768 8778
imp 8779 89
imp 8780 8683
imp 8767 8781
= 7 599
imp 8783 89
all 8784
imp 8785 89
+ 4063 1
= 8787 599
imp 8788 89
imp 8786 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8392 8794
imp 8795 89
imp 1597 8796
imp 8797 89
= 1 282
imp 1534 8799
= 8623 599
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 2029 8805
imp 8806 89
imp 8392 8807
imp 8808 89
imp 8800 8809
imp 8810 89
imp 8811 2031
imp 8798 8812
all 8813
= 1989 606
imp 8815 89
imp 1988 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 580 8821
imp 8822 89
imp 948 8823
imp 8824 89
imp 947 3846
= 1811 606
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 510 8831
imp 8832 89
imp 580 8833
imp 8834 89
imp 8826 8835
imp 8836 89
= 1795 599
imp 8837 8838
imp 8825 8839
all 8840
all 8841
spec 2058 127 2765
spec 8842 17 8843
spec 8814 1 8844
spec 8782 5 8845
mp 8693 8846 2765
mp 8756 8847 2765
subst 8728 127 8723 8742 8848
+ 1438 5
= 1 8727
= 8727 42
refl 1829
law 8853
subst 8852 70 1438 7783 8854
subst 8851 1829 8850 8855 8854
+ 5 1438
= 25 42
spec 15 5 2765
spec 8858 1438 8859
= 1882 25
refl 8721
law 8862
subst 8861 70 1438 7783 8863
subst 8726 8857 8850 8860 8864
subst 8726 8850 1829 8856 8865
subst 8726 1829 8723 8849 8866
mp 8724 8725 8867
intro 8868
mp 2064 8720 8869
intro 8870
mp 8719 2765 8871
intro 8872
gen 8873
mp 8695 8711 8874
intro 8875
dne 8876
intro 8877
gen 8878
gen 8879
gen 8880
mp 2071 8680 8881
intro 8882
+ 2020 1
= 8884 282
imp 8885 89
imp 2029 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 447 8891
imp 8892 89
imp 1410 8893
imp 8894 89
imp 8780 1993
imp 8895 8896
imp 447 8897
imp 8811 2034
imp 8798 8899
imp 8392 8900
all 8901
imp 8838 89
imp 510 8903
imp 8904 89
imp 8837 8905
imp 8825 8906
imp 580 8907
all 8908
all 8909
spec 2052 127 2765
spec 8910 17 8911
spec 8902 5 8912
spec 8898 1 8913
mp 580 8914 8363
mp 2000 8915 2765
mp 1822 8916 2765
mp 1796 2765 2765
intro 8918
intro 8919
mp 1798 8917 8920
intro 8921
dne 8922
mp 1796 2765 8923
intro 8924
= 532 1
mp 1810 2765 2765
intro 8927
intro 8928
mp 1821 2765 8929
intro 8930
dne 8931
mp 947 8932 2765
spec 3 1 2765
= 532 13
= 436 1
* 0 5
spec 49 5 2765
= 436 1438
subst 8939 17 0 2765 7671
subst 8936 8937 0 8938 8940
refl 1795
law 8942
subst 8935 69 0 8941 8943
subst 8926 2 1 8934 8944
subst 8926 1 127 8933 8945
mp 1796 2765 8946
intro 8947
mp 1010 8925 8948
intro 8949
dne 8950
intro 8951
intro 8952
gen 8953
gen 8954
gen 8955
gen 8956
mp 2059 8883 8957
intro 8958
mp 1997 2765 2765
intro 8960
intro 8961
mp 1999 2765 8962
intro 8963
dne 8964
mp 580 8965 2765
= 532 142
imp 8967 89
imp 2077 8968
imp 8969 89
= 2078 282
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
imp 2077 8975
imp 8976 89
imp 2019 8972
imp 8978 89
+ 2345 1
= 8980 599
imp 8981 89
imp 8786 8982
imp 8983 89
imp 2072 89
imp 3721 8985
+ 2020 5
= 8987 282
imp 8988 89
imp 598 8989
imp 8990 89
= 752 599
imp 8992 89
all 8993
imp 8994 89
+ 2345 17
= 8996 599
imp 8997 89
imp 8995 8998
imp 8999 89
+ 1894 1
= 9001 599
imp 9002 89
imp 8786 9003
imp 9004 89
= 142 5
imp 9006 2036
imp 9007 89
imp 9005 9008
imp 9000 9009
= 649 606
imp 9011 89
all 9012
imp 9013 89
+ 2386 127
= 9015 606
imp 9016 89
imp 9014 9017
imp 9018 89
= 7 606
imp 9020 89
all 9021
imp 9022 89
+ 8003 1
= 9024 606
imp 9025 89
imp 9023 9026
imp 9027 89
= 282 5
imp 3721 89
imp 9029 9030
imp 9031 89
imp 9028 9032
imp 9019 9033
all 9034
= 752 777
imp 9036 89
all 9037
imp 9038 89
+ 5801 17
= 9040 777
imp 9041 89
imp 9039 9042
imp 9043 89
= 7 777
imp 9045 89
all 9046
imp 9047 89
+ 8575 1
= 9049 777
imp 9050 89
imp 9048 9051
imp 9052 89
= 599 5
imp 9054 2036
imp 9055 89
imp 9053 9056
imp 9044 9057
all 9058
all 9059
= 752 810
imp 9061 89
all 9062
imp 9063 89
* 777 127
+ 9065 17
= 9066 810
imp 9067 89
imp 9064 9068
imp 9069 89
= 7 810
imp 9071 89
all 9072
imp 9073 89
+ 8596 1
= 9075 810
imp 9076 89
imp 9074 9077
imp 9078 89
imp 9079 2038
imp 9070 9080
all 9081
all 9082
all 9083
= 2021 1309
imp 9085 89
imp 2019 9086
imp 9087 89
= 2030 1309
imp 9089 89
imp 2029 9090
imp 9091 89
imp 9092 2038
imp 9088 9093
all 9094
all 9095
all 9096
all 9097
spec 2045 282 2765
spec 9098 142 9099
spec 9084 127 9100
spec 9060 5 9101
spec 9035 1 9102
spec 9010 17 9103
mp 8991 9104 2765
mp 8979 9105 2765
mp 2072 2765 2765
intro 9107
intro 9108
mp 8986 9106 9109
intro 9110
dne 9111
subst 8984 5 17 9112 2765
intro 9113
mp 2019 2765 2765
mp 8971 9115 2765
intro 9116
mp 8979 9114 9117
mp 2025 2765 9118
intro 9119
gen 9120
mp 8973 2765 9121
intro 9122
dne 9123
intro 9124
mp 8974 2765 2765
intro 9126
intro 9127
mp 8976 2765 9128
intro 9129
dne 9130
mp 8974 9125 9131
intro 9132
mp 2077 2765 2765
intro 9134
intro 9135
mp 8976 2765 9136
intro 9137
dne 9138
mp 2077 9133 9139
intro 9140
imp 1409 8416
imp 447 8977
imp 9143 89
imp 9142 9144
mp 9143 2765 2765
intro 9146
intro 9147
mp 9145 2765 9148
intro 9149
dne 9150
mp 447 9151 2765
mp 8977 9141 9152
intro 9153
mp 1990 2765 2765
intro 9155
intro 9156
mp 1992 2765 9157
intro 9158
dne 9159
mp 1990 9154 9160
intro 9161
mp 1988 2765 2765
intro 9163
intro 9164
mp 1992 2765 9165
intro 9166
dne 9167
mp 1988 9162 9168
intro 9169
mp 1993 9170 2765
mp 8970 2765 9171
intro 9172
gen 9173
mp 1995 8966 9174
intro 9175
dne 9176
intro 9177
intro 9178
intro 9179
gen 9180
gen 9181
gen 9182
gen 9183
mp 2053 8959 9184
intro 9185
= 282 208
imp 9187 89
all 9188
spec 425 142 2765
= 319 386
imp 9191 89
all 9192
imp 9193 89
= 319 648
imp 9195 89
all 9196
imp 9197 89
= 649 5
imp 9199 89
all 9200
imp 9201 89
imp 9202 332
imp 9198 9203
imp 123 332
imp 328 9205
all 9206
spec 140 51 2765
spec 9207 183 9208
spec 9204 142 9209
imp 112 323
spec 190 0 2765
spec 9211 17 9212
mp 8356 9213 8358
mp 9194 9210 9214
intro 9115
intro 9216
mp 2024 2765 9217
intro 9218
dne 9219
mp 2019 9215 9220
mp 8392 9190 9221
= 142 17
imp 1635 89
imp 9223 9224
imp 9225 89
= 649 6
imp 9227 89
all 9228
imp 9229 89
* 208 142
+ 9231 127
= 9232 599
imp 9233 89
imp 9230 9234
imp 9235 89
* 208 17
+ 9237 5
= 9238 599
imp 9239 89
imp 188 9240
imp 9241 89
= 128 282
imp 9243 89
all 9244
imp 9245 89
= 1403 127
imp 9247 89
all 9248
imp 9249 89
= 1528 5
imp 9251 89
all 9252
imp 9253 89
= 8 599
imp 9255 89
all 9256
imp 9257 89
= 282 1
imp 9258 9259
imp 9254 9260
spec 229 142 2765
spec 9261 17 9262
= 752 183
imp 9264 89
all 9265
imp 9266 89
* 6 127
+ 9268 17
= 9269 606
+ 58 142
= 9271 606
imp 9272 451
imp 9270 9273
imp 9267 9274
= 649 386
imp 9276 89
all 9277
imp 9278 89
* 183 5
+ 9280 127
= 9281 777
* 183 1
+ 9283 282
= 9284 777
imp 9285 219
imp 9282 9286
imp 9279 9287
all 9288
= 2635 648
imp 9290 89
all 9291
imp 9292 89
* 386 5
+ 9294 142
= 9295 810
= 674 810
imp 9297 219
imp 9296 9298
imp 9293 9299
all 9300
all 9301
= 656 1309
= 659 1309
imp 9304 219
imp 9303 9305
imp 654 9306
all 9307
all 9308
all 9309
= 656 1536
= 659 1536
imp 9312 219
imp 9311 9313
imp 654 9314
all 9315
all 9316
all 9317
all 9318
spec 668 599 2765
spec 9319 1 9320
spec 9310 5 9321
spec 9302 127 9322
spec 9289 17 9323
spec 9275 142 9324
mp 188 9325 2765
mp 9239 9326 2765
mp 9233 9327 2765
mp 9250 9263 9328
= 2635 183
imp 9330 89
all 9331
imp 9332 89
* 6 282
+ 9334 142
= 9335 606
+ 58 17
= 9337 606
imp 9338 9258
imp 9336 9339
imp 9333 9340
= 3127 386
imp 9342 89
all 9343
imp 9344 89
+ 9280 282
= 9346 777
+ 9283 127
= 9348 777
imp 9349 219
imp 9347 9350
imp 9345 9351
all 9352
+ 1355 1
= 9354 648
imp 9355 89
all 9356
imp 9357 89
+ 9294 599
= 9359 810
imp 9360 9298
imp 9358 9361
all 9362
all 9363
spec 9310 127 9321
spec 9364 5 9365
spec 9353 142 9366
spec 9341 17 9367
mp 9230 9368 2765
mp 9233 9369 2765
mp 9239 9370 2765
mp 9246 9329 9371
mp 9223 2765 9372
+ 9231 5
= 9232 9374
+ 1 142
= 9376 42
imp 9377 9223
= 4350 13
imp 9379 9029
all 9380
spec 46 127 2765
spec 9381 5 9382
spec 9378 9231 9383
= 9335 1
= 606 1
= 9269 9337
refl 142
law 9388
subst 8799 142 17 9372 9389
refl 9238
law 9391
subst 9387 17 142 9390 9392
= 1 9269
subst 9394 9238 599 2765 9392
subst 9386 9238 9374 9393 9395
subst 9385 599 9374 9396 2765
mp 9375 9384 9397
mp 1635 9373 9398
intro 9399
intro 9400
mp 9239 2765 2765
intro 9402
intro 9403
mp 9241 2765 9404
intro 9405
dne 9406
mp 9239 9401 9407
intro 9408
mp 188 2765 2765
intro 9410
intro 9411
mp 9241 2765 9412
intro 9413
dne 9414
mp 188 9409 9415
intro 9416
+ 1150 17
= 9418 606
imp 9419 89
imp 8338 9420
imp 9421 89
subst 9422 282 208 2765 2765
mp 9242 9417 9423
intro 9424
mp 9233 2765 2765
intro 9426
intro 9427
mp 9235 2765 9428
intro 9429
dne 9430
mp 9233 9425 9431
intro 9432
mp 9230 2765 2765
intro 9434
intro 9435
mp 9235 2765 9436
intro 9437
dne 9438
mp 9230 9433 9439
intro 9440
= 2635 5
imp 9442 89
all 9443
imp 9444 89
* 1 282
+ 9446 142
= 9447 606
imp 9448 89
imp 9445 9449
imp 9450 89
subst 9451 282 208 2765 2765
mp 9236 9441 9452
mp 9226 2765 9453
intro 9454
gen 9455
mp 9189 9222 9456
intro 9457
dne 9458
intro 9459
intro 9460
gen 9461
gen 9462
gen 9463
gen 9464
gen 9465
gen 9466
mp 2046 9186 9467
intro 9468
= 1795 142
imp 9470 89
imp 510 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 332 9479
spec 1807 5 2765
spec 9480 1 9481
spec 4924 1 4925
spec 112 1 2765
mp 112 9483 9484
subst 206 0 1 2765 4930
mp 206 2765 9486
intro 9487
mp 4891 9485 9488
mp 332 9482 9489
imp 8695 89
imp 1409 206
imp 2034 89
all 9493
imp 9494 89
imp 447 9495
imp 9496 89
imp 9492 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
spec 9500 5 2765
imp 1993 8895
imp 2034 8798
all 9505
imp 8905 8825
all 9507
all 9508
spec 2004 127 2765
spec 9509 17 9510
spec 9506 5 9511
spec 9504 1 9512
mp 1799 9513 2765
mp 2000 9503 9514
intro 9515
mp 9502 2765 9516
intro 9517
gen 9518
mp 1801 2765 9519
intro 9520
dne 9521
mp 9491 2765 9522
intro 9523
gen 9524
mp 1804 9490 9525
intro 9526
dne 9527
mp 2013 2765 9528
intro 9529
imp 206 1493
+ 2561 1
= 9532 17
imp 9533 89
imp 466 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 332 9539
imp 9540 89
imp 9531 9541
imp 9542 89
spec 2011 0 2765
intro 4930
mp 9531 2765 9545
spec 4892 1 4893
mp 332 9547 2765
subst 3826 1 0 2765 3920
mp 4890 9548 9549
intro 9550
dne 9551
intro 9552
mp 9540 9546 9553
intro 9554
mp 9543 9544 9555
intro 9556
mp 2013 2765 9557
intro 9558
mp 207 9530 9559
intro 9560
dne 9561
gen 9562
gen 9563
mp 2015 9469 9564
intro 9565
spec 4892 17 4893
= 319 183
imp 9568 89
all 9569
imp 9570 89
imp 201 332
imp 9571 9572
spec 9207 208 9208
spec 9573 17 9574
spec 9211 1 9212
mp 112 9576 9484
mp 323 9575 9577
mp 1798 2765 8367
intro 9579
dne 9580
mp 510 9578 9581
mp 580 9567 9582
refl 17
law 9584
subst 1809 17 0 2765 9585
mp 8351 9583 9586
intro 9587
dne 9588
intro 9589
mp 948 2765 9590
spec 1994 1 2765
mp 1799 9592 2765
intro 9593
intro 9594
mp 1997 9591 9595
intro 9596
intro 9597
gen 9598
gen 9599
gen 9600
gen 9601
mp 2005 9566 9602
intro 9603
+ 127 69
+ 0 70
= 9605 9606
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
spec 1892 1 2765
spec 1891 5 9614
+ 142 69
= 9616 9606
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
+ 142 70
= 9605 9624
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
+ 142 163
+ 282 341
= 9632 9633
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
+ 282 163
+ 17 341
= 9641 9642
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
= 9632 9642
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9649 9656
imp 9640 9657
+ 282 1926
= 9659 1937
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
= 9659 1928
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 1935 9673
imp 9666 9674
all 9675
spec 1924 1 2765
spec 1923 5 9677
spec 9676 17 9678
spec 9658 0 9679
+ 127 70
= 9616 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
= 1882 9633
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9649 9695
spec 1947 1 2765
spec 1946 17 9697
spec 9696 5 9698
= 70 282
imp 9700 89
all 9701
imp 9702 89
+ 282 8003
+ 17 1579
= 9704 9705
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 9649
imp 9703 9713
= 341 599
imp 9715 89
all 9716
imp 9717 89
+ 127 8575
+ 17 2288
= 9719 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 1935
imp 9718 9728
all 9729
spec 1957 1 2765
spec 1956 127 9731
spec 9730 17 9732
spec 9714 5 9733
mp 1967 2765 2765
intro 9735
intro 9736
mp 1969 2765 9737
intro 9738
dne 9739
mp 584 2765 2765
intro 9741
intro 9742
mp 1966 9740 9743
intro 9744
dne 9745
mp 584 9734 9746
mp 1903 9747 2765
mp 9688 9699 9748
mp 9631 9680 9749
spec 1960 1 2765
spec 1959 17 9751
mp 503 2765 2765
intro 9753
intro 9754
mp 1969 2765 9755
intro 9756
dne 9757
mp 503 9752 9758
mp 9623 9750 9759
mp 9613 9615 9760
mp 371 2765 9761
mp 584 2765 9746
imp 2128 503
imp 455 9764
all 9765
imp 9766 89
imp 9703 9767
imp 9768 89
imp 9769 89
imp 7797 9770
mp 9769 2765 2765
intro 9772
intro 9773
mp 9771 2765 9774
intro 9775
dne 9776
mp 9766 2765 2765
intro 9778
intro 9779
mp 9768 9777 9780
intro 9781
dne 9782
spec 9765 1 9783
+ 282 69
= 9785 9606
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
spec 1891 127 9614
= 9785 9624
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
+ 599 163
= 9801 9633
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
= 9801 9642
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9649 9815
imp 9808 9816
+ 606 1926
= 9818 1937
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
= 9818 1928
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 1935 9832
imp 9825 9833
all 9834
spec 1923 127 9677
spec 9835 17 9836
spec 9817 0 9837
+ 282 70
= 9616 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
spec 9696 127 9698
= 70 599
imp 9848 89
all 9849
imp 9850 89
= 8576 9720
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 9649
imp 9851 9859
= 341 606
imp 9861 89
all 9862
imp 9863 89
+ 127 8596
+ 17 4013
= 9865 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9873 1935
imp 9864 9874
all 9875
spec 1956 142 9731
spec 9876 17 9877
spec 9860 127 9878
mp 455 9879 2765
+ 142 1579
= 9704 9881
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
+ 599 8575
= 9889 9720
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
+ 17 8575
+ 599 2288
= 9897 9898
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9896 9905
+ 17 8596
= 9907 8598
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9873 9914
all 9915
spec 1947 142 2765
spec 9916 127 9917
spec 9906 17 9918
mp 9888 9919 2765
mp 8572 9880 9920
mp 9846 9847 9921
mp 9800 9838 9922
mp 503 9752 2765
mp 9623 9923 9924
mp 9792 9793 9925
mp 584 9784 9926
mp 455 9927 2765
intro 9928
intro 9929
gen 9930
mp 1972 9763 9931
intro 9932
mp 1975 9762 9933
intro 9934
intro 9935
intro 9936
gen 9937
gen 9938
gen 9939
gen 9940
mp 1984 9604 9941
intro 9942
+ 0 1011
= 1927 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
+ 17 8729
= 9952 1883
imp 9953 89
all 9954
imp 9955 89
spec 9949 0 2765
+ 5 8722
= 9958 9606
spec 9954 1 2765
= 9952 1
= 163 1
+ 0 163
= 1 9963
= 9963 1
+ 0 1438
spec 3 1438 2765
= 9963 2
refl 9606
law 9969
subst 9968 70 1438 7783 9970
subst 9965 9966 1438 9967 9971
subst 9964 9606 1438 9972 9970
subst 9962 1438 9606 9973 7783
subst 7782 70 5 2765 7785
subst 2035 70 9606 9974 9975
+ 5 0
add0 5
law 9978
= 9952 25
refl 9958
law 9981
subst 9980 8722 0 8737 9982
subst 9961 9977 5 9979 9983
subst 9961 5 9606 9976 9984
mp 9959 9960 9985
intro 9986
mp 9956 9957 9987
intro 9988
mp 9951 2765 9989
intro 9990
gen 9991
mp 1038 2765 9992
intro 9993
dne 9994
intro 9995
gen 9996
gen 9997
mp 1961 9943 9998
intro 9999
+ 127 1579
= 8564 10001
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
+ 142 2288
= 8576 10009
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
+ 599 8596
+ 282 4013
= 10017 10018
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
* 606 436
+ 282 10026
= 10027 10009
imp 10028 89
all 10029
imp 10030 89
spec 10023 69 2765
* 599 69
+ 142 10033
* 599 70
+ 127 10035
= 10034 10036
spec 10029 70 2765
= 10027 1
* 8001 5
+ 142 10040
* 606 127
* 10042 17
+ 282 10043
= 10044 1
+ 282 8001
= 10046 1
= 8564 1
+ 127 8002
* 10042 5
+ 142 10050
= 10051 1
* 17 599
* 1 10053
+ 10054 127
* 606 163
+ 142 10056
= 1 10057
= 10057 1
+ 127 10054
= 143 9376
spec 15 127 2765
spec 10061 10054 10062
= 10057 143
= 10056 1
* 599 1438
* 606 2547
= 10067 1
* 1 8001
* 5 10042
= 10070 59
* 1 606
= 2288 10072
spec 66 599 2765
spec 10073 17 10074
refl 10069
law 10076
subst 10071 8001 10053 10075 10077
* 4392 17
* 845 1
* 5 2288
= 10080 10081
spec 85 599 7164
spec 10082 17 10083
* 1579 17
* 8575 127
= 10086 1150
spec 10073 1 10074
refl 10085
law 10089
subst 10087 1579 4392 10088 10090
= 1 10086
* 8575 1
* 606 59
= 10093 10094
* 8596 1
* 777 59
= 10096 10097
all 10098
spec 86 599 2765
spec 10099 1 10100
spec 10095 17 10101
subst 10092 10085 10066 10102 10090
subst 10068 10085 10079 10091 10103
subst 10068 10079 10069 10084 10104
subst 10068 10069 10054 10078 10105
= 10056 2288
refl 10035
law 10108
subst 10107 70 1438 7783 10109
subst 10065 10066 10054 10106 10110
refl 10036
law 10112
subst 10064 10035 10054 10111 10113
subst 10059 10060 10055 10063 10114
subst 10058 10036 10055 10115 10113
= 10051 143
= 10050 1
* 10053 1
* 5694 5
= 10120 1
* 17 4392
* 127 845
= 10123 1
* 1438 599
spec 8149 599 8150
* 70 599
* 163 606
= 10128 10072
refl 10127
law 10130
subst 10129 70 1438 7783 10131
= 1 10128
spec 7180 599 8161
subst 10133 10127 10122 10134 10131
subst 10124 10127 10125 10132 10135
subst 10124 10125 10054 10126 10136
* 17 1579
* 127 8575
= 10139 341
refl 10138
law 10141
subst 10140 1579 4392 10088 10142
* 5694 1
* 127 2288
= 10144 10145
spec 8159 599 8160
spec 10146 1 10147
subst 10121 10138 10122 10143 10148
subst 10121 10122 10054 10137 10149
= 10050 64
refl 8002
law 10152
subst 10151 8001 10053 10075 10153
subst 10118 10119 10054 10150 10154
refl 10049
law 10156
subst 10117 8002 10054 10155 10157
subst 10052 10060 10055 10063 10158
subst 10052 10055 10036 10116 10159
+ 142 64
= 8564 10161
= 1 10042
refl 8001
law 10164
subst 10163 8001 282 2765 10165
refl 1896
law 10167
subst 10162 282 8001 10166 10168
subst 10048 10049 10036 10160 10169
subst 10047 1896 10036 10170 2765
+ 282 1438
= 10044 10172
refl 10041
law 10174
subst 10173 8001 282 2765 10175
subst 10045 1895 10036 10171 10176
* 5 10053
+ 10178 142
= 1 10044
+ 142 10178
spec 4396 10178 4397
= 10044 1403
= 10043 1
* 10053 5
* 5694 17
= 10186 1
* 17 1049
* 127 4524
= 10189 1
* 7160 599
= 8140 8166
spec 7181 17 7182
spec 10192 599 10193
* 69 599
* 436 606
= 10196 10072
refl 10195
law 10198
subst 10197 69 7160 7664 10199
= 1 10196
= 1295 8129
spec 8159 5 8160
spec 10202 599 10203
subst 10201 10195 10188 10204 10199
subst 10190 10195 10191 10200 10205
subst 10190 10191 10178 10194 10206
* 17 8003
* 606 17
* 127 10209
= 10210 341
spec 10073 5 10074
refl 10208
law 10213
subst 10211 8003 1049 10212 10214
spec 10146 5 10147
subst 10187 10208 10188 10215 10216
subst 10187 10188 10178 10207 10217
= 10043 1438
refl 10040
law 10220
subst 10219 8001 10053 10075 10221
subst 10184 10185 10178 10218 10222
subst 10183 10040 10178 10223 10175
subst 10045 10181 10179 10182 10224
subst 10180 10041 10179 10225 10175
= 10027 1403
= 10026 1
* 599 7160
* 606 2148
= 10230 1
* 5 8001
* 17 10042
= 10233 70
refl 10232
law 10235
subst 10234 8001 10053 10075 10236
* 1049 17
* 4524 1
* 17 2288
= 10239 10240
spec 7181 599 7182
spec 10241 17 10242
* 8003 17
* 10209 127
= 10245 1150
refl 10244
law 10247
subst 10246 8003 1049 10212 10248
= 1 10245
* 10209 1
* 606 70
= 10251 10252
spec 10099 5 10100
spec 10253 17 10254
subst 10250 10244 10229 10255 10248
subst 10231 10244 10238 10249 10256
subst 10231 10238 10232 10243 10257
subst 10231 10232 10178 10237 10258
= 10026 2288
refl 10033
law 10261
subst 10260 69 7160 7664 10262
subst 10228 10229 10178 10259 10263
refl 10034
law 10265
subst 10227 10033 10178 10264 10266
subst 10039 10181 10179 10182 10267
subst 10039 10179 10041 10226 10268
subst 10039 10041 10036 10177 10269
mp 10037 10038 10270
intro 10271
mp 10031 10032 10272
intro 10273
mp 10025 2765 10274
intro 10275
gen 10276
mp 1899 2765 10277
intro 10278
dne 10279
mp 10016 2765 10280
intro 10281
gen 10282
mp 1902 2765 10283
intro 10284
dne 10285
mp 10008 2765 10286
intro 10287
gen 10288
mp 1951 2765 10289
intro 10290
dne 10291
intro 10292
intro 10293
gen 10294
gen 10295
gen 10296
gen 10297
mp 1958 10000 10298
intro 10299
spec 8570 1 2765
= 1928 1927
spec 8558 5 2765
+ 142 4063
= 1 10304
refl 1927
law 10306
subst 10305 1927 1928 2765 10307
mp 10302 10303 10308
intro 10309
mp 8560 10301 10310
intro 10311
mp 8572 2765 10312
intro 10313
gen 10314
mp 1931 2765 10315
intro 10316
dne 10317
mp 8563 2765 10318
intro 10319
gen 10320
mp 1934 2765 10321
intro 10322
dne 10323
intro 10324
gen 10325
gen 10326
gen 10327
mp 1948 10300 10328
intro 10329
= 9704 10001
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
= 9889 10009
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
+ 606 8596
= 10345 10018
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
+ 777 6874
+ 599 2816
= 10353 10354
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
* 777 148
+ 606 10362
= 10363 10018
imp 10364 89
all 10365
imp 10366 89
spec 10359 150 2765
* 606 150
+ 599 10369
* 606 25
+ 142 10371
= 10370 10372
spec 10365 25 2765
= 10363 1
+ 599 10042
+ 10376 8575
* 777 142
+ 606 10378
* 777 17
+ 10379 10380
= 10381 1
+ 282 10209
+ 10383 8575
+ 599 9065
+ 10385 10380
= 10386 1
+ 8576 10209
+ 599 10380
+ 10389 9065
= 10390 1
+ 10009 10209
+ 282 8596
+ 10393 9065
= 10394 1
+ 4524 142
+ 10072 10396
* 777 150
+ 282 10398
= 1 10399
= 10399 1
+ 10072 4524
+ 142 10402
+ 1120 4541
+ 282 10404
= 10405 1
+ 142 4524
+ 10072 10407
+ 282 4541
+ 1120 10409
+ 1120 1
= 10410 10411
spec 4396 4524 4397
refl 10408
law 10414
subst 10412 10407 10396 10413 10415
+ 282 10411
+ 1120 1403
= 10417 10418
+ 599 8
+ 5 1528
= 10420 10421
all 10422
spec 34 142 2765
spec 10423 10072 10424
spec 10419 4524 10425
subst 10406 10408 10397 10416 10426
= 10399 1403
= 10398 1
* 606 42
+ 5 127
* 777 10431
= 10432 1
+ 2288 10209
+ 8596 9065
= 10435 1
+ 10072 10209
+ 1120 9065
= 10438 10411
* 1 777
= 4013 10440
spec 66 606 2765
spec 10441 17 10442
refl 10437
law 10444
subst 10439 10209 4524 10443 10445
+ 1 9065
= 10435 10447
spec 10441 1 10442
refl 10434
law 10450
subst 10448 2288 10072 10449 10451
subst 10436 10437 10402 10446 10452
* 777 8
+ 8596 4013
= 10454 10455
* 810 8
+ 6874 2816
= 10457 10458
all 10459
spec 74 606 2765
spec 10460 1 10461
spec 10456 17 10462
subst 10433 10434 10402 10453 10463
= 10398 4013
spec 5222 1 5223
refl 10371
law 10467
subst 10465 25 42 10466 10468
subst 10429 10430 10402 10464 10469
refl 10372
law 10471
subst 10428 10371 10402 10470 10472
subst 10401 10403 10397 10427 10473
subst 10400 10372 10397 10474 10472
+ 10072 142
+ 10476 4524
+ 1120 282
+ 10478 4541
= 10479 1
+ 10478 1
= 10481 10418
* 17 810
+ 10483 5
+ 10484 1
+ 10483 8
= 10485 10486
all 10487
spec 23 10072 2765
spec 10488 142 10489
spec 10482 4524 10490
subst 10480 10408 10397 10416 10491
+ 10476 10209
+ 10478 9065
= 10494 10481
refl 10493
law 10496
subst 10495 10209 4524 10443 10497
= 10394 10447
= 10393 1
+ 142 10072
spec 4396 10072 4397
= 10393 1403
refl 10009
law 10504
subst 10503 2288 10072 10449 10505
subst 10500 10501 10476 10502 10506
refl 10392
law 10508
subst 10499 10009 10476 10507 10509
subst 10395 10493 10477 10498 10510
subst 10395 10477 10397 10492 10511
subst 10395 10397 10372 10475 10512
= 10390 10447
refl 10388
law 10515
subst 10514 8576 10009 2765 10516
subst 10391 10392 10372 10513 10517
+ 4524 282
+ 845 10519
= 1 10390
+ 845 282
+ 10522 4524
* 17 777
+ 10524 599
+ 10525 4541
= 10526 1
+ 282 4524
+ 845 10528
+ 599 4541
+ 10524 10530
+ 10524 1
= 10531 10532
spec 4365 4524 4366
refl 10529
law 10535
subst 10533 10528 10519 10534 10536
+ 10525 1
+ 10524 1528
= 10538 10539
* 127 810
+ 10541 5
+ 10542 1
+ 10541 8
= 10543 10544
all 10545
spec 23 845 2765
spec 10546 282 10547
spec 10540 4524 10548
subst 10527 10529 10520 10537 10549
+ 10522 10209
+ 10525 9065
= 10552 10538
refl 10551
law 10554
subst 10553 10209 4524 10443 10555
= 10389 1
+ 282 845
spec 4365 845 4366
= 10389 1528
spec 10441 5 10442
refl 8576
law 10562
subst 10560 8575 845 10561 10563
subst 10557 10558 10522 10559 10564
subst 10514 8576 10522 10565 10516
subst 10391 10551 10523 10556 10566
subst 10391 10523 10520 10550 10567
subst 10521 10388 10520 10568 10516
+ 10519 845
+ 4541 599
+ 10571 10524
= 10572 1
+ 4524 10522
+ 4541 10532
+ 4541 1
+ 10524 10576
= 10575 10577
+ 4581 8
+ 4581 1
+ 5 10580
= 10579 10581
all 10582
spec 34 4524 2765
spec 10583 845 10584
spec 10578 282 10585
+ 4524 10558
+ 599 10524
+ 4541 10588
= 10589 10576
refl 10587
law 10591
subst 10590 10558 10522 10559 10592
+ 10571 1
+ 4541 1528
= 10594 10595
+ 4581 5
+ 10597 1
= 10598 10579
all 10599
spec 23 4524 2765
spec 10600 282 10601
spec 10596 845 10602
subst 10573 10587 10574 10593 10603
subst 10573 10574 10520 10586 10604
+ 10519 8575
+ 10571 10380
= 10607 10594
refl 10606
law 10609
subst 10608 8575 845 10561 10610
+ 1 10380
= 10386 10612
= 10385 1
= 10385 1528
refl 10383
law 10616
subst 10615 10209 4524 10443 10617
subst 10614 10528 10519 10534 10618
refl 10384
law 10620
subst 10613 10383 10519 10619 10621
subst 10387 10606 10570 10611 10622
subst 10387 10570 10520 10605 10623
subst 10387 10520 10388 10569 10624
subst 10387 10388 10372 10518 10625
= 10381 10612
refl 10377
law 10628
subst 10627 10376 10383 2765 10629
subst 10382 10384 10372 10626 10630
+ 5694 599
+ 845 10632
= 1 10381
+ 10632 845
* 142 777
+ 10636 606
+ 10637 10524
= 10638 1
+ 845 599
+ 5694 10640
+ 10636 10532
+ 10636 1
+ 10524 10643
= 10642 10644
* 282 810
+ 10646 8
+ 10646 1
+ 5 10648
= 10647 10649
all 10650
spec 34 5694 2765
spec 10651 845 10652
spec 10645 599 10653
+ 599 845
+ 5694 10655
+ 606 10524
+ 10636 10657
= 10658 10643
+ 1 606
= 2243 10660
spec 15 599 2765
spec 10661 845 10662
refl 10656
law 10664
subst 10659 10655 10640 10663 10665
+ 10637 1
+ 10636 2243
= 10667 10668
+ 10646 5
+ 10670 1
= 10671 10647
all 10672
spec 23 5694 2765
spec 10673 599 10674
spec 10669 845 10675
subst 10639 10656 10641 10666 10676
subst 10639 10641 10633 10654 10677
+ 10632 8575
+ 10637 10380
= 10680 10667
refl 10679
law 10682
subst 10681 8575 845 10561 10683
= 10379 1
+ 599 5694
spec 10661 5694 10662
= 10379 2243
spec 10441 127 10442
refl 10376
law 10690
subst 10688 10042 5694 10689 10691
subst 10685 10686 10632 10687 10692
subst 10627 10376 10632 10693 10629
subst 10382 10679 10635 10684 10694
subst 10382 10635 10633 10678 10695
subst 10634 10377 10633 10696 10629
+ 845 5694
+ 599 10698
+ 10524 10636
+ 606 10700
= 10701 1
+ 845 10686
+ 606 10636
+ 10524 10704
= 10705 10532
refl 10703
law 10707
subst 10706 10686 10632 10687 10708
+ 606 10532
+ 10524 2243
= 10710 10711
+ 777 8
+ 5 3988
= 10713 10714
all 10715
spec 34 599 2765
spec 10716 845 10717
spec 10712 5694 10718
subst 10702 10703 10633 10709 10719
= 10363 2243
= 10362 1
* 606 10431
+ 17 142
* 777 10724
= 10725 1
+ 8575 10042
+ 10380 10378
= 10728 1
+ 845 10042
+ 10524 10378
= 10731 10532
refl 10730
law 10733
subst 10732 10042 5694 10689 10734
+ 1 10378
= 10728 10736
refl 10727
law 10738
subst 10737 8575 845 10561 10739
subst 10729 10730 10698 10735 10740
* 777 25
+ 10380 4013
= 10742 10743
spec 10460 5 10461
spec 10744 127 10745
subst 10726 10727 10698 10741 10746
= 10362 4013
spec 10061 5 10062
refl 10369
law 10750
subst 10748 150 10431 10749 10751
subst 10722 10723 10698 10747 10752
refl 10370
law 10754
subst 10721 10369 10698 10753 10755
subst 10375 10699 10633 10720 10756
subst 10375 10633 10377 10697 10757
subst 10375 10377 10372 10631 10758
mp 10373 10374 10759
intro 10760
mp 10367 10368 10761
intro 10762
mp 10361 2765 10763
intro 10764
gen 10765
mp 10012 2765 10766
intro 10767
dne 10768
mp 10352 2765 10769
intro 10770
gen 10771
mp 10015 2765 10772
intro 10773
dne 10774
mp 10344 2765 10775
intro 10776
gen 10777
mp 1899 2765 10778
intro 10779
dne 10780
mp 10337 2765 10781
intro 10782
gen 10783
mp 1902 2765 10784
intro 10785
dne 10786
intro 10787
intro 10788
gen 10789
gen 10790
gen 10791
gen 10792
mp 1925 10330 10793
intro 10794
+ 127 161
= 1011 10796
imp 10797 89
all 10798
imp 10799 89
= 1011 161
imp 10801 89
all 10802
imp 10803 89
+ 142 5
= 1342 10805
imp 10806 89
all 10807
imp 10808 89
= 1342 142
imp 10810 89
all 10811
imp 10812 89
imp 10809 10813
imp 1346 10814
= 1579 18
imp 10816 89
all 10817
imp 10818 89
= 1579 17
imp 10820 89
all 10821
imp 10822 89
imp 10819 10823
imp 1622 10824
all 10825
spec 1880 127 2765
spec 10826 17 10827
spec 10815 163 10828
= 163 163
spec 10802 5 2765
refl 163
law 10832
mp 10830 10831 10833
intro 10834
mp 10804 10829 10835
= 341 1882
spec 10798 1 2765
= 1926 1
= 1 10796
refl 1882
law 10841
subst 10840 1882 1883 2765 10842
+ 0 1926
= 1 10844
= 10844 1
+ 0 1150
spec 3 1150 2765
= 10844 2
refl 1883
law 10850
subst 10849 341 1150 7213 10851
subst 10846 10847 1150 10848 10852
subst 10845 1883 1150 10853 10851
subst 10839 1150 1883 10854 7213
subst 10839 1883 1882 10843 10855
mp 10837 10838 10856
intro 10857
mp 10800 10836 10858
mp 1952 2765 10859
intro 10860
gen 10861
mp 1886 2765 10862
intro 10863
dne 10864
mp 345 2765 10865
intro 10866
gen 10867
mp 1889 2765 10868
intro 10869
dne 10870
intro 10871
gen 10872
gen 10873
mp 1893 10795 10874
intro 10875
+ 5 17
= 341 10877
imp 10878 89
all 10879
imp 10880 89
= 1011 17
imp 10882 89
all 10883
imp 10884 89
= 1011 18
imp 10886 89
all 10887
imp 10888 89
imp 10889 1015
imp 10885 10890
= 1342 18
imp 10892 89
all 10893
imp 10894 89
imp 10895 1346
imp 1450 10896
all 10897
spec 1875 17 2765
spec 10898 1 10899
spec 10891 5 10900
mp 1043 10901 2765
spec 8858 1 8859
subst 1015 8 13 10903 2765
mp 10881 10902 10904
intro 10905
intro 10906
gen 10907
gen 10908
gen 10909
mp 1881 10876 10910
intro 10911
= 1011 2342
imp 10913 89
all 10914
= 1342 127
imp 10916 89
all 10917
imp 10918 89
+ 5866 1
= 10920 142
imp 10921 89
all 10922
imp 10923 89
spec 102 142 2765
subst 1622 0 17 9586 10925
intro 10926
= 128 0
imp 10928 89
all 10929
imp 10930 89
spec 1783 17 2765
+ 127 142
+ 10933 1
+ 0 142
= 10934 10935
imp 10936 89
all 10937
imp 10938 89
+ 10805 1
+ 0 5
= 10940 10941
imp 10942 89
all 10943
imp 10944 89
= 143 0
imp 10946 89
all 10947
imp 10948 89
imp 10945 10949
+ 562 1
= 10951 18
imp 10952 89
all 10953
imp 10954 89
= 1403 17
imp 10956 89
all 10957
imp 10958 89
imp 10955 10959
all 10960
spec 181 17 2765
spec 10961 0 10962
spec 10950 127 10963
= 10920 10935
imp 10965 89
all 10966
imp 10967 89
= 10934 5866
imp 10969 89
all 10970
imp 10971 89
+ 142 282
+ 10973 1
= 10974 5988
imp 10975 89
all 10976
imp 10977 89
+ 5988 1
= 10979 5
imp 10980 89
all 10981
imp 10982 89
= 10974 5
imp 10984 89
all 10985
imp 10986 89
imp 10983 10987
imp 10978 10988
+ 0 127
+ 282 599
+ 10991 1
= 10992 17
imp 10993 89
all 10994
imp 10995 89
= 10992 5
imp 10997 89
all 10998
imp 10999 89
imp 123 11000
imp 10996 11001
all 11002
+ 17 127
spec 140 11004 2765
spec 11003 2342 11005
spec 10989 10990 11006
= 11004 2342
= 10933 1
imp 11009 10987
spec 125 11004 2765
spec 11010 2342 11011
spec 10061 17 10062
refl 2342
law 11014
subst 5867 2342 11004 11013 11015
mp 11008 11012 11016
mp 10972 11007 11017
= 143 10935
imp 11019 89
all 11020
imp 11021 89
= 10979 282
imp 11023 89
all 11024
imp 11025 89
= 1403 5
imp 11027 89
all 11028
imp 11029 89
imp 11030 10983
imp 11026 11031
+ 599 282
+ 11033 1
= 11034 17
imp 11035 89
all 11036
imp 11037 89
= 11034 5
imp 11039 89
all 11040
imp 11041 89
imp 123 11042
imp 11038 11043
all 11044
spec 140 2342 2765
spec 11045 127 11046
spec 11032 10990 11047
mp 10924 11048 2765
= 127 10990
= 142 1
imp 11051 11030
spec 125 127 2765
spec 11052 10990 11053
= 1 10935
spec 3 127 2765
refl 10990
law 11057
subst 11055 10990 127 11056 11058
mp 11050 11054 11059
mp 11022 11049 11060
mp 10968 11018 11061
mp 10939 10964 11062
mp 10931 10932 11063
mp 947 10927 11064
intro 11065
= 9001 142
imp 11067 89
all 11068
imp 11069 89
= 10920 1894
imp 11071 89
all 11072
imp 11073 89
= 10979 8001
imp 11075 89
all 11076
imp 11077 89
+ 8001 1
= 11079 5
imp 11080 89
all 11081
imp 11082 89
imp 11083 10983
imp 11078 11084
spec 11045 1011 11046
spec 11085 127 11086
= 2342 1011
= 5866 1
imp 11089 10983
spec 125 2342 2765
spec 11090 1011 11091
= 1 1894
refl 1011
law 11094
subst 11093 1011 2342 2765 11095
mp 11088 11092 11096
mp 11074 11087 11097
= 8787 142
imp 11099 89
all 11100
imp 11101 89
= 9001 4063
imp 11103 89
all 11104
imp 11105 89
= 11079 6989
imp 11107 89
all 11108
imp 11109 89
+ 6989 1
= 11111 5
imp 11112 89
all 11113
imp 11114 89
imp 11115 11083
imp 11110 11116
+ 10042 1
= 11118 17
imp 11119 89
all 11120
imp 11121 89
= 11118 5
imp 11123 89
all 11124
imp 11125 89
imp 123 11126
imp 11122 11127
all 11128
spec 140 1011 2765
spec 11129 1926 11130
spec 11117 127 11131
= 1403 282
imp 11133 89
all 11134
imp 11135 89
= 1528 599
imp 11137 89
all 11138
imp 11139 89
= 11079 8003
imp 11141 89
all 11142
imp 11143 89
imp 123 11144
imp 11140 11145
= 2243 606
imp 11147 89
all 11148
imp 11149 89
+ 10209 1
= 11151 8575
imp 11152 89
all 11153
imp 11154 89
imp 123 11155
imp 11150 11156
all 11157
= 3988 127
imp 11159 89
all 11160
imp 11161 89
+ 10380 1
= 11163 163
imp 11164 89
all 11165
imp 11166 89
imp 123 11167
imp 11162 11168
all 11169
all 11170
spec 172 142 2765
spec 11171 142 11172
spec 11158 1 11173
spec 11146 5 11174
spec 107 142 2765
mp 11136 11175 11176
imp 375 367
spec 221 5 2765
spec 11178 1 11179
mp 215 11180 2765
mp 219 11177 11181
mp 11106 11132 11182
= 1926 127
= 4063 1
imp 11185 11115
spec 125 1926 2765
spec 11186 127 11187
mp 11184 11188 2765
mp 11102 11183 11189
mp 11070 11098 11190
mp 10924 11066 11191
mp 10919 2765 11192
intro 11193
= 1579 142
imp 11195 89
all 11196
imp 11197 89
spec 11196 1 2765
= 8556 5866
+ 1 8003
= 11201 9376
= 8003 142
imp 11202 11203
+ 1 10209
= 11205 13
= 10209 5
imp 11206 11207
all 11208
spec 46 1342 2765
spec 11209 127 11210
spec 11204 142 11211
= 9704 1
+ 4063 1342
+ 6989 8003
= 11215 1
* 282 25
* 599 150
= 11218 1
= 11218 1579
refl 11217
law 11221
subst 11220 25 5 2765 11222
subst 11219 1894 5866 2765 11223
= 1 11218
* 599 128
+ 6989 1579
= 11226 11227
* 606 8
+ 8575 2288
= 11229 11230
all 11231
spec 74 282 2765
spec 11232 17 11233
spec 11228 1 11234
subst 11225 11217 11214 11235 11222
subst 11216 11217 5866 11224 11236
= 9704 11201
= 1 6989
refl 4063
law 11240
subst 11239 4063 142 2765 11241
refl 8556
law 11243
subst 11238 142 4063 11242 11244
subst 11213 11214 5866 11237 11245
mp 11200 11212 11246
mp 10916 11199 11247
intro 11248
mp 11198 2765 11249
intro 11250
gen 11251
mp 122 2765 11252
intro 11253
dne 11254
mp 10919 2765 11255
intro 11256
mp 215 11194 11257
intro 11258
dne 11259
mp 10919 2765 11260
intro 11261
gen 11262
mp 10915 2765 11263
intro 11264
dne 11265
mp 10885 2765 11266
intro 11267
gen 11268
mp 344 2765 11269
intro 11270
dne 11271
intro 11272
intro 11273
gen 11274
gen 11275
gen 11276
mp 1876 10912 11277
intro 11278
mp 1851 2765 2765
intro 11280
intro 11281
mp 1853 2765 11282
intro 11283
dne 11284
mp 371 2765 2765
intro 11286
intro 11287
mp 1850 11285 11288
intro 11289
dne 11290
mp 371 2765 11291
mp 1853 2765 9755
intro 11293
dne 11294
mp 503 2765 11295
imp 584 503
imp 455 11297
all 11298
imp 11299 89
imp 7676 11300
imp 11301 89
imp 11302 89
imp 7797 11303
mp 11302 2765 2765
intro 11305
intro 11306
mp 11304 2765 11307
intro 11308
dne 11309
mp 11299 2765 2765
intro 11311
intro 11312
mp 11301 11310 11313
intro 11314
dne 11315
spec 11298 1 11316
mp 584 11317 2765
mp 503 11318 2765
intro 11319
intro 11320
gen 11321
mp 1857 11296 11322
intro 11323
mp 1860 11292 11324
intro 11325
intro 11326
gen 11327
gen 11328
gen 11329
mp 1867 11279 11330
intro 11331
imp 1822 89
all 11333
imp 11334 89
imp 8780 89
all 11336
imp 11337 89
spec 11336 1 2765
imp 1993 8780
imp 2034 8811
all 11341
imp 8905 8837
all 11343
all 11344
spec 1826 127 2765
spec 11345 17 11346
spec 11342 5 11347
spec 11340 1 11348
mp 1799 11349 2765
mp 1822 11339 11350
intro 11351
mp 11338 2765 11352
intro 11353
gen 11354
mp 1801 2765 11355
intro 11356
dne 11357
mp 11335 2765 11358
intro 11359
gen 11360
mp 1804 9490 11361
intro 11362
dne 11363
mp 1843 2765 11364
intro 11365
= 5 5
imp 206 11367
+ 59 17
= 11369 17
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 201 11374
imp 11375 89
imp 332 11376
imp 11377 89
imp 11368 11378
imp 11379 89
spec 1841 5 2765
intro 4941
mp 11368 2765 11382
mp 11377 11383 9553
intro 11384
mp 11380 11381 11385
intro 11386
mp 1843 2765 11387
intro 11388
mp 207 11366 11389
intro 11390
dne 11391
gen 11392
gen 11393
mp 1845 11332 11394
intro 11395
mp 1810 2765 9590
mp 510 2765 9581
spec 1813 5 2765
mp 1798 2765 8920
intro 11400
dne 11401
mp 1796 11399 11402
intro 11403
mp 1815 11398 11404
intro 11405
intro 11406
mp 1819 11397 11407
intro 11408
intro 11409
gen 11410
gen 11411
gen 11412
gen 11413
mp 1827 11396 11414
intro 11415
spec 425 1 2765
mp 332 11417 2765
imp 8689 89
all 11419
imp 11420 89
imp 8702 89
all 11422
imp 11423 89
subst 1647 5 208 2765 4941
= 7 183
imp 11426 89
all 11427
imp 11428 89
+ 9283 5
= 11430 142
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 11429 11435
imp 11436 89
imp 11437 89
all 11438
spec 403 1 2765
spec 402 17 11440
+ 9294 1
= 11442 282
imp 11443 89
imp 8322 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
= 7 650
imp 11453 89
all 11454
imp 11455 89
+ 655 1
= 11457 599
imp 11458 89
imp 11456 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
spec 11465 1 2765
imp 673 11432
imp 11469 89
spec 11447 5 2765
mp 673 2765 2765
mp 11431 11472 2765
intro 11473
mp 11470 11471 11474
intro 11475
mp 11449 11468 11476
intro 11477
mp 11467 2765 11478
intro 11479
gen 11480
mp 11433 2765 11481
intro 11482
dne 11483
intro 11484
mp 11434 2765 2765
intro 11486
intro 11487
mp 11436 2765 11488
intro 11489
dne 11490
mp 11434 11485 11491
intro 11492
mp 11429 2765 2765
intro 11494
intro 11495
mp 11436 2765 11496
intro 11497
dne 11498
mp 11429 11493 11499
intro 11500
mp 11437 11501 2765
mp 11452 2765 11502
intro 11503
gen 11504
mp 11439 11441 11505
intro 11506
dne 11507
subst 11424 208 5 11425 11508
mp 11421 2765 11509
intro 11510
gen 11511
mp 211 11418 11512
intro 11513
dne 11514
intro 11515
gen 11516
gen 11517
mp 1808 11416 11518
intro 11519
mp 102 2765 8104
spec 92 1 2765
mp 92 2765 11522
intro 2765
intro 11524
gen 11525
mp 1787 11523 11526
intro 11527
mp 1790 11521 11528
intro 11529
gen 11530
mp 1794 11520 11531
intro 11532
spec 229 1 2765
spec 228 0 11534
mp 1782 11535 2765
mp 112 11536 9484
intro 11537
gen 11538
mp 1784 11533 11539
intro 11540
= 8 51
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 1677 89
spec 1744 1 2765
spec 1743 51 11548
spec 125 1 2765
spec 124 51 11550
spec 1678 1 2765
mp 1677 11552 2765
mp 1092 11551 11553
mp 11545 2765 11554
intro 11555
mp 11547 11549 11556
mp 1778 2765 11557
intro 11558
spec 1751 1 2765
spec 1750 51 11560
mp 11545 11561 2765
mp 1778 2765 11562
intro 11563
mp 11546 11559 11564
intro 11565
dne 11566
gen 11567
mp 1779 11541 11568
intro 11569
imp 1437 2661
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 1446 1347
imp 1308 11576
imp 11577 89
imp 11575 11578
imp 11579 89
imp 11580 89
imp 1410 11581
imp 11582 89
imp 11583 89
imp 1408 11584
imp 11585 89
imp 11586 1408
imp 1634 1596
all 11588
imp 2620 2468
all 11590
all 11591
spec 1526 127 2765
spec 11592 17 11593
spec 11589 5 11594
spec 11587 1 11595
mp 1027 11596 2765
mp 944 11597 2765
mp 945 2765 11598
intro 11599
gen 11600
mp 1029 2765 11601
intro 11602
dne 11603
intro 11604
gen 11605
intro 11606
gen 11607
gen 11608
mp 1752 11570 11609
intro 11610
imp 944 1493
imp 947 1493
= 1150 127
imp 11614 89
imp 4331 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 1952 89
imp 1010 11621
imp 1009 11622
imp 11623 89
imp 11620 11624
imp 11625 89
imp 11626 89
imp 11613 11627
imp 11628 89
imp 11629 89
imp 11612 11630
imp 11631 89
imp 1407 1493
imp 1409 1493
imp 266 1325
all 11635
all 11636
imp 11637 1080
imp 11638 89
imp 11639 89
imp 262 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 2661
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11653 11578
imp 11654 89
imp 11655 89
imp 11634 11656
imp 11657 89
imp 11658 89
imp 11633 11659
imp 11660 89
imp 11661 947
imp 1462 11662
imp 2241 1534
= 1150 599
imp 11665 89
imp 3720 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
= 2288 127
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
imp 2242 11676
imp 2229 11677
imp 11678 89
imp 11671 11679
imp 11680 89
imp 11681 89
imp 11664 11682
imp 11683 89
imp 11684 89
imp 5139 11685
imp 11686 89
imp 2694 9006
imp 11687 11688
all 11689
all 11690
imp 6046 7352
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
= 4013 127
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 4102 11701
imp 3415 11702
imp 11703 89
imp 11696 11704
imp 11705 89
imp 11706 89
imp 6032 11707
imp 11708 89
imp 11709 89
imp 6031 11710
imp 11711 89
imp 4113 1635
imp 11712 11713
all 11714
all 11715
all 11716
imp 4540 1568
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 1578 6081
imp 2815 11723
imp 11724 89
imp 11722 11725
imp 11726 89
imp 11727 89
imp 1535 11728
imp 11729 89
imp 11730 89
imp 4523 11731
imp 11732 89
imp 2806 1613
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 1578 2821
imp 2815 11739
imp 11740 89
imp 11738 11741
imp 11742 89
imp 11743 89
imp 1597 11744
imp 11745 89
imp 11746 89
imp 2775 11747
imp 11748 89
imp 11749 1635
imp 11733 11750
all 11751
all 11752
all 11753
all 11754
spec 1642 127 2765
spec 11755 17 11756
spec 11717 5 11757
spec 11691 1 11758
spec 1638 0 11759
spec 11663 17 11760
mp 1027 11761 2765
mp 11612 2765 9545
mp 11613 2765 9545
imp 4201 306
imp 11765 89
imp 11766 89
imp 262 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
* 51 17
= 11776 17
imp 11777 89
imp 11775 11778
imp 11779 89
spec 11618 51 2765
spec 317 127 2765
mp 11775 2765 11782
spec 56 17 2765
mp 11777 11783 11784
intro 11785
mp 11780 11781 11786
intro 11787
mp 11620 2765 11788
mp 11623 11789 11525
intro 11790
mp 11626 11764 11791
intro 11792
mp 11629 11763 11793
intro 11794
mp 11632 11762 11795
mp 945 2765 11796
intro 11797
gen 11798
mp 1029 2765 11799
intro 11800
dne 11801
intro 11802
gen 11803
intro 11804
gen 11805
gen 11806
mp 1745 11611 11807
intro 11808
imp 1611 2661
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 1446 1623
imp 1577 11815
imp 11816 89
imp 11814 11817
imp 11818 89
imp 11819 89
imp 2715 11820
imp 11821 89
imp 11822 89
imp 1596 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 1809
= 52 17
imp 11830 89
imp 5502 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
= 1011 51
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
imp 2423 11841
imp 1009 11842
imp 11843 89
imp 11836 11844
imp 11845 89
imp 11846 89
imp 3688 11847
imp 11848 89
imp 11849 89
imp 5490 11850
imp 11851 89
imp 1407 1409
imp 947 1409
imp 1382 1000
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 1721
imp 11860 89
imp 11861 89
imp 11854 11862
imp 11863 89
imp 11864 89
imp 11853 11865
imp 11866 89
imp 2498 5138
all 11868
imp 11867 11869
imp 4007 2448
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 11875 5788
imp 11876 89
imp 11877 89
imp 2681 11878
imp 11879 89
imp 11880 89
imp 3993 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
imp 11886 1647
all 11887
imp 11825 11888
all 11889
imp 11749 89
all 11891
imp 11892 89
imp 11893 1647
all 11894
imp 2620 11895
all 11896
all 11897
spec 1653 127 2765
spec 11898 5 11899
spec 11890 17 11900
spec 11870 51 11901
imp 206 1409
imp 1382 1682
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
= 1342 51
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
imp 207 11913
imp 1308 11914
imp 11915 89
imp 11908 11916
imp 11917 89
imp 11918 89
imp 11903 11919
imp 11920 89
imp 11921 89
imp 11853 11922
imp 11923 89
imp 5502 11924
imp 1308 11925
imp 1611 1682
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
= 1579 51
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 207 11936
imp 1577 11937
imp 11938 89
imp 11931 11939
imp 11940 89
imp 11941 89
imp 1680 11942
imp 11943 89
imp 11944 89
imp 1596 11945
imp 11946 89
imp 5735 11947
imp 1577 11948
all 11949
spec 1707 127 2765
spec 11950 17 11951
spec 11926 5 11952
mp 1009 11953 2765
mp 1185 11954 2765
mp 11852 11902 11955
spec 11829 1 11956
mp 1732 11957 2765
intro 11958
intro 11959
gen 11960
gen 11961
intro 11962
gen 11963
gen 11964
mp 1739 11809 11965
intro 11966
imp 722 6838
imp 1009 11968
spec 6843 17 6844
spec 11969 51 11970
mp 1505 11971 2765
mp 1491 11972 2765
mp 6829 6830 11973
intro 11974
dne 11975
intro 11976
mp 1492 2765 11977
imp 1149 332
imp 1205 332
all 11980
spec 1658 17 2765
= 319 246
imp 11983 89
all 11984
imp 11985 89
imp 6838 332
imp 11986 11987
spec 9207 246 9208
spec 11988 17 11989
spec 117 51 2765
mp 11986 11990 11991
mp 1505 11992 2765
mp 580 11982 11993
spec 11981 5 11994
spec 11979 1 11995
mp 875 11996 2765
mp 332 9547 11997
mp 4890 11998 9549
intro 11999
mp 206 12000 2765
intro 12001
dne 12002
intro 12003
mp 1680 2765 12004
imp 53 89
imp 875 12006
imp 12007 89
spec 1685 1 2765
mp 875 2765 2765
spec 53 1 2765
mp 53 12010 12011
intro 12012
mp 12008 12009 12013
intro 12014
mp 1687 2765 12015
= 17 51
= 51 17
= 51 1
imp 12019 89
imp 6838 12020
spec 204 51 2765
spec 12021 17 12022
mp 1505 12023 2765
subst 1809 17 51 2765 9585
mp 12018 12024 12025
intro 12026
spec 1678 17 2765
mp 1691 12028 2765
mp 12017 12027 12029
intro 12030
intro 12031
intro 12032
mp 1694 12016 12033
intro 12034
mp 1697 12005 12035
intro 12036
mp 1700 11978 12037
intro 12038
intro 12039
intro 12040
gen 12041
gen 12042
gen 12043
mp 1708 11967 12044
intro 12045
spec 1672 1 2765
spec 1671 51 12047
mp 1677 12048 2765
mp 97 12049 7817
intro 12050
gen 12051
mp 1679 12046 12052
intro 12053
imp 367 2035
imp 136 12055
spec 229 5 2765
spec 12056 1 12057
imp 207 136
imp 1043 12059
spec 1662 5 2765
spec 12060 1 12061
mp 1039 12062 2765
mp 207 12063 2765
mp 123 12058 12064
spec 1662 1 2765
spec 1661 5 12066
mp 371 12067 2765
mp 2423 12068 2765
mp 219 12065 12069
mp 119 2765 12070
intro 12071
subst 119 0 5 4942 2765
intro 12073
= 48 17
imp 12075 89
all 12076
imp 12077 89
spec 1668 5 2765
subst 503 1 0 2765 2765
mp 12078 12079 12080
mp 945 12074 12081
subst 3826 1 5 12082 3920
mp 119 2765 12083
intro 12084
mp 207 12072 12085
intro 12086
dne 12087
mp 119 2765 12088
intro 12089
subst 2035 0 1 9549 2765
intro 12091
spec 1668 1 2765
subst 371 5 0 2765 2765
mp 1667 12093 12094
mp 206 12092 12095
mp 119 2765 12096
intro 12097
mp 2423 12090 12098
intro 12099
dne 12100
intro 12101
intro 12102
gen 12103
gen 12104
mp 1673 12054 12105
intro 12106
spec 49 1 2765
= 1 8937
refl 48
law 12110
subst 12109 48 5 2765 12111
subst 2035 48 0 12108 12112
mp 945 2765 12113
intro 12114
gen 12115
mp 1666 2765 12116
intro 12117
dne 12118
intro 12119
gen 12120
mp 1669 12107 12121
intro 12122
= 8682 17
imp 12124 89
all 12125
imp 12126 89
= 128 163
imp 12128 89
all 12129
imp 12130 89
= 143 161
imp 12132 89
all 12133
imp 12134 89
= 162 5
imp 12136 89
all 12137
imp 12138 89
imp 12139 722
imp 12135 12140
imp 123 11030
imp 10959 12142
all 12143
spec 140 17 2765
spec 12144 70 12145
spec 12141 5 12146
= 143 1926
imp 12148 89
all 12149
imp 12150 89
imp 332 12151
spec 362 17 2765
spec 12152 1 12153
mp 332 12154 9489
mp 12131 12147 12155
imp 9962 12139
spec 125 70 2765
spec 12157 5 12158
mp 1036 12159 2765
mp 12127 12156 12160
intro 12161
= 163 341
subst 12163 1 0 2765 7785
subst 9962 8722 0 8737 12164
subst 2035 70 0 12165 9975
mp 945 2765 12166
intro 12167
mp 207 12162 12168
mp 132 2765 12169
intro 12170
gen 12171
mp 1038 2765 12172
intro 12173
dne 12174
intro 12175
intro 12176
gen 12177
gen 12178
mp 1663 12123 12179
intro 12180
imp 1119 332
all 12182
imp 1656 12183
all 12184
imp 1091 332
all 12186
ind 1656
imp 266 860
all 12189
all 12190
imp 12191 1080
imp 12192 89
imp 12193 89
imp 262 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 1092
spec 1094 5 2765
spec 12203 1 12204
mp 1091 12205 2765
subst 3826 1 51 12206 3920
spec 107 51 2765
subst 332 51 1 12207 12208
intro 12209
gen 12210
mp 12187 12188 12211
= 5 7196
imp 12213 89
imp 5502 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 2546 12219
imp 880 968
all 12221
all 12222
imp 12223 1108
imp 12224 89
imp 12225 89
imp 262 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
= 5 9446
imp 12235 89
imp 1339 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12234 12241
all 12242
spec 1160 17 2765
spec 12243 5 12244
spec 12220 1 12245
mp 1119 12246 2765
mp 1151 2765 2765
intro 12248
intro 12249
mp 1153 2765 12250
intro 12251
dne 12252
subst 1647 5 1150 12253 4941
spec 339 1 2765
spec 338 127 12255
imp 5502 332
spec 12257 1 2765
mp 1149 2765 2765
intro 12259
intro 12260
mp 1153 2765 12261
intro 12262
dne 12263
mp 1149 12258 12264
mp 332 12256 12265
mp 447 12266 2765
subst 332 1150 5 12254 12267
mp 328 2765 12268
intro 12269
gen 12270
mp 1156 12247 12271
intro 12272
dne 12273
intro 12274
gen 12275
intro 12276
gen 12277
mp 12185 12212 12278
intro 12279
gen 12280
mp 1659 12181 12281
intro 12282
imp 2320 2282
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 2296
imp 12289 89
imp 12290 89
imp 2446 12291
imp 12292 89
imp 12293 89
imp 2305 12294
imp 12295 89
imp 3720 2448
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 2456
imp 12302 89
imp 12303 89
imp 11664 12304
imp 12305 89
imp 12306 89
imp 5139 12307
imp 12308 89
= 17 142
imp 12309 12310
imp 12296 12311
imp 2912 945
imp 2806 2950
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 12318 2959
imp 12319 89
imp 12320 89
imp 12313 12321
imp 12322 89
imp 12323 89
imp 2775 12324
imp 12325 89
imp 12326 9006
imp 6092 12327
all 12328
all 12329
imp 2842 1409
imp 3075 1409
imp 1351 2860
all 12333
all 12334
imp 12335 1371
imp 12336 89
imp 12337 89
imp 262 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
= 1150 810
imp 12347 89
imp 12346 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
= 2884 127
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
imp 3084 12358
imp 2883 12359
imp 12360 89
imp 12353 12361
imp 12362 89
imp 12363 89
imp 12332 12364
imp 12365 89
imp 12366 89
imp 12331 12367
imp 12368 89
imp 3095 1635
imp 12369 12370
all 12371
all 12372
all 12373
imp 3160 1409
imp 1351 3178
all 12376
all 12377
imp 12378 1371
imp 12379 89
imp 12380 89
imp 262 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12389 1568
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
= 3202 127
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
imp 1578 12399
imp 3201 12400
imp 12401 89
imp 12394 12402
imp 12403 89
imp 12404 89
imp 1535 12405
imp 12406 89
imp 12407 89
imp 12375 12408
imp 12409 89
imp 3238 1613
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
imp 12415 3210
imp 12416 89
imp 12417 89
imp 1597 12418
imp 12419 89
imp 12420 89
imp 3222 12421
imp 12422 89
imp 12423 1635
imp 12410 12424
all 12425
all 12426
all 12427
all 12428
spec 1642 282 2765
spec 12429 142 12430
spec 12374 5 12431
spec 12330 1 12432
spec 11715 127 12433
spec 12312 17 12434
mp 1634 12435 2765
mp 1595 12436 2765
mp 8743 2765 12437
intro 12438
gen 12439
mp 1645 2765 12440
intro 12441
dne 12442
intro 12443
gen 12444
intro 12445
gen 12446
gen 12447
gen 12448
gen 12449
mp 1654 12283 12450
intro 12451
imp 1532 89
= 8 282
imp 12454 89
all 12455
imp 12456 89
imp 12457 11051
imp 11030 12458
spec 229 127 2765
spec 12459 5 12460
imp 1566 2128
all 12462
imp 12463 1388
imp 1388 12463
imp 12465 89
imp 12464 12466
imp 1611 1612
all 12468
imp 2320 2447
all 12470
imp 3720 4086
all 12472
imp 12473 9250
imp 9250 12473
imp 12475 89
imp 12474 12476
imp 12477 89
imp 2330 12478
imp 12471 12479
imp 2242 12480
imp 2229 12481
imp 4007 4095
all 12483
imp 3771 2233
all 12485
= 1528 17
imp 12487 89
all 12488
imp 12489 89
imp 12486 12490
imp 12490 12486
imp 12492 89
imp 12491 12493
imp 12494 89
imp 4018 12495
imp 12484 12496
imp 4102 12497
imp 3415 12498
all 12499
imp 2806 999
all 12501
imp 4506 584
all 12503
= 2243 17
imp 12505 89
all 12506
imp 12507 89
imp 12504 12508
imp 12508 12504
imp 12510 89
imp 12509 12511
imp 12512 89
imp 2821 12513
imp 12502 12514
imp 1010 12515
imp 2815 12516
all 12517
all 12518
imp 2874 999
all 12520
imp 12346 584
all 12522
imp 12523 1388
imp 1388 12523
imp 12525 89
imp 12524 12526
imp 12527 89
imp 2889 12528
imp 12521 12529
imp 1010 12530
imp 2883 12531
all 12532
all 12533
all 12534
spec 1401 282 2765
spec 12535 127 12536
spec 12519 142 12537
spec 12500 5 12538
spec 12482 1 12539
= 2243 5
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
imp 12545 9023
spec 646 282 2765
spec 12546 51 12547
mp 12453 12548 2765
mp 1577 12540 12549
mp 1578 12550 2765
imp 2464 12471
imp 4113 12484
all 12553
imp 2986 12502
all 12555
all 12556
spec 1474 282 2765
spec 12557 142 12558
spec 12554 5 12559
spec 12552 1 12560
mp 1634 12561 2765
mp 12469 12551 12562
imp 2464 2455
imp 4113 4104
all 12565
imp 2986 2977
all 12567
all 12568
spec 1479 282 2765
spec 12569 142 12570
spec 12566 5 12571
spec 12564 1 12572
mp 1634 12573 2765
mp 1577 12574 12549
mp 1578 12575 2765
mp 1623 12563 12576
mp 12464 2765 2765
intro 12578
intro 12579
mp 12467 12577 12580
intro 12581
dne 12582
imp 12309 12473
imp 4007 2233
all 12585
imp 4113 12586
all 12587
imp 2806 584
all 12589
imp 2986 12590
all 12591
all 12592
spec 1486 282 2765
spec 12593 142 12594
spec 12588 127 12595
spec 12584 17 12596
mp 1595 12597 2765
mp 12463 12583 12598
mp 1388 12461 12599
imp 1611 2128
all 12601
imp 12602 8223
imp 8223 12602
imp 12604 89
imp 12603 12605
imp 1566 1567
all 12607
imp 3720 2447
all 12609
imp 2320 4086
all 12611
imp 12612 9246
imp 9246 12612
imp 12614 89
imp 12613 12615
imp 12616 89
imp 2330 12617
imp 12610 12618
imp 2242 12619
imp 2229 12620
imp 6046 2233
all 12622
imp 12623 1388
imp 1388 12623
imp 12625 89
imp 12624 12626
imp 12627 89
imp 4018 12628
imp 12484 12629
imp 4102 12630
imp 3415 12631
all 12632
imp 2948 584
all 12634
imp 12635 10959
imp 10959 12635
imp 12637 89
imp 12636 12638
imp 12639 89
imp 2821 12640
imp 12502 12641
imp 1010 12642
imp 2815 12643
all 12644
all 12645
spec 12535 5 12536
spec 12646 142 12647
spec 12633 127 12648
spec 12621 17 12649
mp 1577 12650 12549
mp 1578 12651 2765
imp 12309 12610
spec 12554 127 12559
spec 12653 17 12654
mp 1595 12655 2765
mp 12608 12652 12656
imp 12309 2455
spec 12566 127 12571
spec 12658 17 12659
mp 1595 12660 2765
mp 1577 12661 12549
mp 1578 12662 2765
mp 1584 12657 12663
mp 12603 2765 2765
intro 12665
intro 12666
mp 12606 12664 12667
intro 12668
dne 12669
imp 2464 12612
spec 12588 5 12595
spec 12671 1 12672
mp 1634 12673 2765
mp 12602 12670 12674
mp 8223 12600 12675
mp 1635 2765 12676
intro 12677
imp 1611 1496
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 1506 1623
imp 1577 12684
imp 12685 89
imp 12683 12686
imp 12687 89
imp 12688 89
imp 1494 12689
imp 12690 89
imp 12691 89
imp 1596 12692
imp 12693 89
imp 2320 1496
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
imp 12699 5148
imp 12700 89
imp 12701 89
imp 5491 12702
imp 12703 89
imp 12704 89
imp 2305 12705
imp 12706 89
imp 12707 947
imp 5175 945
all 12709
spec 1521 282 2765
spec 12710 5 12711
spec 12708 1 12712
imp 206 947
= 1438 5
imp 12715 89
imp 2320 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 207 2293
imp 2229 12722
imp 12723 89
imp 12721 12724
imp 12725 89
imp 12726 89
imp 12714 12727
imp 12728 89
imp 12729 89
imp 2305 12730
imp 12731 89
subst 12732 142 0 2765 2765
mp 12694 12713 12733
subst 1647 5 0 12734 4941
imp 1493 1409
imp 8099 89
imp 1566 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 1506 1584
imp 1577 12743
imp 12744 89
imp 12742 12745
imp 12746 89
imp 12747 89
imp 12736 12748
imp 12749 89
imp 12750 89
imp 1533 12751
imp 12752 89
imp 5156 1534
spec 12710 127 12711
spec 12754 17 12755
imp 206 1534
= 7196 5
imp 12758 89
imp 3720 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
= 2288 142
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
imp 207 12769
imp 2229 12770
imp 12771 89
imp 12764 12772
imp 12773 89
imp 12774 89
imp 12757 12775
imp 12776 89
imp 12777 89
imp 5139 12778
imp 12779 89
subst 12780 142 0 2765 2765
mp 12753 12756 12781
subst 11051 0 5 12735 12782
mp 1635 2765 12783
intro 12784
mp 1578 12678 12785
intro 12786
dne 12787
mp 1635 2765 12788
intro 12789
imp 2464 2305
imp 4113 3993
all 12792
imp 2986 2775
all 12794
all 12795
spec 1526 282 2765
spec 12796 142 12797
spec 12793 5 12798
spec 12791 1 12799
mp 1634 12800 2765
mp 1532 12801 2765
subst 1647 5 0 12802 4941
imp 12309 5139
spec 12793 127 12798
spec 12804 17 12805
mp 1595 12806 2765
mp 1532 12807 2765
subst 11051 0 5 12803 12808
mp 1635 2765 12809
intro 12810
mp 12453 12790 12811
intro 12812
dne 12813
intro 12814
intro 12815
gen 12816
gen 12817
gen 12818
gen 12819
gen 12820
gen 12821
mp 1643 12452 12822
intro 12823
mp 944 2765 2765
intro 12825
mp 1018 2765 2765
intro 12827
intro 12828
mp 1020 2765 12829
intro 12830
dne 12831
mp 1018 12826 12832
intro 12833
mp 1005 2765 2765
intro 12835
intro 12836
mp 1020 2765 12837
intro 12838
dne 12839
mp 1005 12834 12840
intro 12841
mp 1021 2765 2765
intro 12843
intro 12844
mp 1023 2765 12845
intro 12846
dne 12847
mp 1021 12842 12848
intro 12849
mp 948 2765 2765
intro 12851
intro 12852
mp 1023 2765 12853
intro 12854
dne 12855
mp 948 12850 12856
intro 12857
mp 1024 2765 2765
intro 12859
intro 12860
mp 1026 2765 12861
intro 12862
dne 12863
mp 1024 12858 12864
intro 12865
mp 946 2765 2765
intro 12867
intro 12868
mp 1026 2765 12869
intro 12870
dne 12871
mp 946 12866 12872
intro 12873
mp 1027 12874 2765
intro 12875
intro 12876
gen 12877
gen 12878
gen 12879
gen 12880
mp 1527 12824 12881
intro 12882
mp 1493 2765 4930
intro 12884
mp 1509 2765 2765
intro 12886
intro 12887
mp 1511 2765 12888
intro 12889
dne 12890
mp 1509 12885 12891
intro 12892
mp 1501 2765 2765
intro 12894
intro 12895
mp 1511 2765 12896
intro 12897
dne 12898
mp 1501 12893 12899
intro 12900
mp 1512 2765 2765
intro 12902
intro 12903
mp 1514 2765 12904
intro 12905
dne 12906
mp 1512 12901 12907
intro 12908
mp 1494 2765 2765
intro 12910
intro 12911
mp 1514 2765 12912
intro 12913
dne 12914
mp 1494 12909 12915
intro 12916
mp 1515 2765 2765
intro 12918
intro 12919
mp 1517 2765 12920
intro 12921
dne 12922
mp 1515 12917 12923
intro 12924
mp 1492 2765 2765
intro 12926
intro 12927
mp 1517 2765 12928
intro 12929
dne 12930
mp 1492 12925 12931
intro 12932
mp 1518 12933 2765
intro 12934
gen 12935
gen 12936
gen 12937
mp 1522 12883 12938
intro 12939
spec 582 5 2765
imp 1437 1439
imp 1595 12942
imp 3720 2282
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 2296
imp 12949 89
imp 12950 89
imp 11664 12951
imp 12952 89
imp 12953 89
imp 5139 12954
imp 12955 89
imp 1566 1612
imp 12956 12957
all 12958
imp 5280 6048
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 6061
imp 12965 89
imp 12966 89
imp 4758 12967
imp 12968 89
imp 12969 89
imp 5266 12970
imp 12971 89
imp 2482 2447
imp 12972 12973
all 12974
all 12975
imp 2774 947
imp 1256 2792
all 12978
all 12979
imp 12980 1426
imp 12981 89
imp 12982 89
imp 262 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 12991 1440
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
= 2816 17
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
imp 1446 13001
imp 2815 13002
imp 13003 89
imp 12996 13004
imp 13005 89
imp 13006 89
imp 1410 13007
imp 13008 89
imp 13009 89
imp 12977 13010
imp 13011 89
imp 4007 999
imp 13012 13013
all 13014
all 13015
all 13016
spec 1468 142 2765
spec 13017 127 13018
spec 12976 17 13019
spec 12959 5 13020
spec 12943 1 13021
mp 1462 13022 2765
mp 998 13023 2765
mp 999 12941 13024
intro 13025
intro 13026
gen 13027
intro 13028
gen 13029
gen 13030
gen 13031
gen 13032
mp 1487 12940 13033
intro 13034
mp 1009 2765 2765
mp 1010 13036 2765
intro 13037
mp 1018 13038 12832
intro 13039
mp 1005 13040 12840
intro 13041
mp 1021 13042 12848
intro 13043
mp 948 13044 12856
intro 13045
mp 1024 13046 12864
intro 13047
mp 946 13048 12872
intro 13049
mp 1027 13050 2765
intro 13051
intro 13052
intro 13053
gen 13054
gen 13055
gen 13056
gen 13057
mp 1480 13035 13058
intro 13059
intro 13024
gen 13061
intro 13062
gen 13063
gen 13064
gen 13065
gen 13066
mp 1475 13060 13067
intro 13068
= 7160 142
imp 1413 1275
imp 13071 89
imp 13072 89
imp 262 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
imp 1566 119
imp 3013 13082
imp 3016 4051
imp 13084 89
imp 13085 89
imp 262 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 3720 119
imp 13094 13095
all 13096
imp 4007 119
imp 4127 13098
all 13099
all 13100
spec 1190 282 2765
spec 13101 127 13102
spec 13097 1 13103
spec 13083 5 13104
mp 1437 13105 2765
mp 13081 13106 2765
subst 1567 1 5 13107 2765
intro 13108
mp 1439 2765 2765
intro 13110
intro 13111
mp 1441 2765 13112
intro 13113
dne 13114
mp 1439 13109 13115
intro 13116
mp 1437 2765 2765
intro 13118
intro 13119
mp 1441 2765 13120
intro 13121
dne 13122
mp 1437 13117 13123
intro 13124
mp 1442 13125 2765
mp 13070 2765 13126
intro 13127
gen 13128
mp 1444 2765 13129
intro 13130
dne 13131
intro 13132
mp 1453 2765 2765
intro 13134
intro 13135
mp 1455 2765 13136
intro 13137
dne 13138
mp 1453 13133 13139
intro 13140
mp 1445 2765 2765
intro 13142
intro 13143
mp 1455 2765 13144
intro 13145
dne 13146
mp 1445 13141 13147
intro 13148
mp 1456 2765 2765
intro 13150
intro 13151
mp 1458 2765 13152
intro 13153
dne 13154
mp 1456 13149 13155
intro 13156
mp 1410 2765 2765
intro 13158
intro 13159
mp 1458 2765 13160
intro 13161
dne 13162
mp 1410 13157 13163
intro 13164
mp 1459 2765 2765
intro 13166
intro 13167
mp 1461 2765 13168
intro 13169
dne 13170
mp 1459 13165 13171
intro 13172
mp 1408 2765 2765
intro 13174
intro 13175
mp 1461 2765 13176
intro 13177
dne 13178
mp 1408 13173 13179
intro 13180
mp 1462 13181 2765
intro 13182
intro 13183
gen 13184
gen 13185
gen 13186
gen 13187
gen 13188
mp 1469 13069 13189
intro 13190
imp 1339 89
all 13192
spec 2764 5 2766
imp 4038 2937
imp 13195 89
imp 13196 89
imp 262 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
all 13206
imp 770 2266
all 13208
all 13209
imp 13210 864
imp 13211 89
imp 13212 89
imp 262 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
spec 922 282 2765
spec 13224 142 13225
= 10239 282
imp 13227 89
all 13228
imp 13229 89
= 10239 2148
imp 13231 89
all 13232
imp 13233 89
* 4541 1
= 13235 163
imp 13236 89
all 13237
imp 13238 89
imp 13239 4017
imp 1010 13240
* 161 1
= 13242 1926
imp 13243 89
all 13244
imp 13245 89
imp 13246 1039
imp 1446 13247
all 13248
spec 1303 5 2765
spec 13249 599 13250
spec 13241 17 13251
subst 2624 7160 142 2765 8102
subst 9259 7160 0 8100 13253
mp 1534 2765 13254
intro 13255
mp 2423 13252 13256
= 13235 5
imp 13258 89
all 13259
imp 13260 89
subst 13261 142 7160 13253 2765
mp 13234 13257 13262
mp 11675 2765 13263
intro 13264
= 10239 5
imp 13266 89
all 13267
imp 13268 89
= 13235 17
imp 13270 89
all 13271
imp 13272 89
imp 1039 13261
imp 13273 13274
* 4581 1
= 13276 17
imp 13277 89
all 13278
imp 13279 89
= 13276 5
imp 13281 89
all 13282
imp 13283 89
imp 1039 13284
imp 13280 13285
all 13286
spec 1047 1049 2765
spec 13287 1 13288
spec 13275 142 13289
imp 5314 1552
all 13291
all 13292
s 4581
+ 13294 1
= 13295 5320
imp 13296 89
all 13297
imp 13298 89
+ 5325 4581
= 17 13300
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 13299 13305
imp 13306 89
imp 13307 89
imp 13293 13308
imp 13309 89
imp 13310 89
imp 262 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
= 649 599
imp 13320 89
all 13321
imp 13322 89
= 2635 606
imp 13324 89
all 13325
imp 13326 89
imp 4970 2266
all 13328
all 13329
s 4625
+ 13331 1
= 13332 4976
imp 13333 89
all 13334
imp 13335 89
+ 4981 4625
= 17 13337
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 13336 13342
imp 13343 89
imp 13344 89
imp 13330 13345
imp 13346 89
imp 13347 89
imp 262 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
imp 3106 2266
all 13357
all 13358
imp 13359 3760
imp 13360 89
imp 13361 89
imp 262 13362
imp 13363 89
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
all 13368
imp 13369 89
imp 13370 13261
imp 13356 13371
imp 13327 13372
= 3127 777
imp 13374 89
all 13375
imp 13376 89
imp 5005 3123
all 13378
all 13379
= 649 5011
imp 13381 89
all 13382
imp 13383 89
+ 5016 142
= 17 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13384 13390
imp 13391 89
imp 13392 89
imp 13380 13393
imp 13394 89
imp 13395 89
imp 262 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 3269 3123
all 13405
all 13406
imp 13407 4495
imp 13408 89
imp 13409 89
imp 262 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 13418 1039
imp 13404 13419
imp 13377 13420
all 13421
= 9354 127
imp 13423 89
all 13424
imp 13425 89
imp 5044 2792
all 13427
all 13428
= 649 5050
imp 13430 89
all 13431
imp 13432 89
+ 5055 142
= 17 13434
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
imp 13433 13439
imp 13440 89
imp 13441 89
imp 13429 13442
imp 13443 89
imp 13444 89
imp 262 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
imp 2806 1039
imp 13453 13454
imp 13426 13455
all 13456
all 13457
imp 3044 1275
imp 13459 89
imp 13460 89
imp 262 13461
imp 13462 89
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
imp 2874 1039
imp 13469 13470
imp 147 13471
all 13472
all 13473
all 13474
spec 1293 599 2765
spec 13475 386 13476
spec 13458 282 13477
spec 13422 1049 13478
spec 13373 1 13479
= 1528 142
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
spec 12546 127 12547
mp 13485 13486 2765
mp 13323 13480 13487
imp 1256 1552
all 13489
all 13490
imp 13491 1275
imp 13492 89
imp 13493 89
imp 262 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
* 127 1309
s 13503
+ 13504 1
= 13505 4976
imp 13506 89
all 13507
imp 13508 89
+ 4981 13503
= 17 13510
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
imp 13509 13515
imp 13516 89
imp 13517 89
imp 13330 13518
imp 13519 89
imp 13520 89
imp 262 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 2280 13529
imp 880 3123
all 13531
all 13532
* 127 1536
s 13534
+ 13535 1
= 13536 889
imp 13537 89
all 13538
imp 13539 89
+ 894 13534
= 17 13541
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
imp 13540 13546
imp 13547 89
imp 13548 89
imp 13533 13549
imp 13550 89
imp 13551 89
imp 262 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 4909 13560
all 13561
spec 917 599 2765
spec 13562 127 13563
spec 13530 5 13564
mp 13502 13565 2765
mp 13319 13488 13566
mp 13205 13567 2765
mp 13269 13290 13568
imp 13370 2128
spec 13570 1 2765
mp 13205 13571 2765
mp 455 13569 13572
mp 13230 13265 13573
intro 13574
imp 2280 1567
spec 13576 5 2765
mp 13502 13577 2765
mp 13070 13575 13578
mp 89 2765 13579
intro 13580
gen 13581
mp 13207 13226 13582
intro 13583
dne 13584
mp 89 2765 13585
intro 13586
gen 13587
mp 13193 13194 13588
intro 13589
dne 13590
intro 13591
dne 13592
intro 13593
mp 1389 2765 13594
imp 13491 1426
imp 13596 89
imp 13597 89
imp 262 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
all 13607
spec 13224 17 13225
imp 1039 1015
imp 10885 13610
all 13611
spec 1047 5 2765
spec 13612 1 13613
spec 1045 142 13614
= 2243 282
imp 13616 89
all 13617
imp 13618 89
= 2635 3130
imp 13620 89
all 13621
imp 13622 89
+ 3135 282
= 17 13624
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
imp 13623 13629
imp 13630 89
imp 13631 89
imp 13359 13632
imp 13633 89
imp 13634 89
imp 262 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 2280 1043
imp 13643 13644
imp 13619 13645
= 3988 599
imp 13647 89
all 13648
imp 13649 89
imp 13407 3736
imp 13651 89
imp 13652 89
imp 262 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 7025 2937
imp 13662 89
imp 13663 89
imp 262 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 13672 1039
imp 13661 13673
imp 13650 13674
all 13675
= 2770 127
imp 13677 89
all 13678
imp 13679 89
= 184 3107
imp 13681 89
all 13682
imp 13683 89
imp 13684 2792
all 13685
all 13686
* 5040 5
s 13688
= 649 13689
imp 13690 89
all 13691
imp 13692 89
* 1 13689
+ 13694 142
= 17 13695
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
imp 13693 13700
imp 13701 89
imp 13702 89
imp 13687 13703
imp 13704 89
imp 13705 89
imp 262 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 13714 13454
imp 13680 13715
all 13716
all 13717
spec 13475 282 13476
spec 13718 127 13719
spec 13676 5 13720
spec 13646 1 13721
mp 13484 13722 2765
mp 4062 13723 2765
mp 13606 13724 2765
mp 1039 13615 13725
spec 453 17 2765
spec 13576 1 2765
mp 13606 13728 2765
mp 1439 13727 13729
intro 13730
mp 455 13726 13731
mp 9703 2765 13732
intro 13733
gen 13734
mp 13608 13609 13735
intro 13736
dne 13737
intro 13738
gen 13739
intro 13740
mp 1390 13595 13741
intro 13742
intro 13743
intro 13744
intro 13745
intro 13746
gen 13747
gen 13748
gen 13749
gen 13750
gen 13751
mp 1402 13191 13752
intro 13753
spec 343 1 2765
= 142 208
imp 13756 89
all 13757
spec 213 127 2765
mp 1446 13759 2765
= 163 17
* 163 208
= 13762 235
* 161 208
* 127 208
= 13764 13765
= 161 127
imp 13766 13767
* 1214 208
= 13769 236
= 1214 5
imp 13770 13771
all 13772
spec 244 163 2765
spec 13773 17 13774
spec 13768 1 13775
= 13242 341
* 161 282
= 13778 1
* 2345 17
= 13780 1
= 1342 9446
spec 66 142 2765
spec 13782 17 13783
subst 13781 161 2143 13784 2765
= 1 13780
* 4353 17
= 13787 1
* 142 2138
= 13789 1
* 2547 142
spec 7237 142 7238
= 13778 9446
spec 7197 5 7198
refl 8153
law 13795
subst 13793 163 2547 13794 13796
= 1 13778
* 142 70
= 13242 13799
spec 7224 5 7225
spec 13800 142 13801
subst 13798 8153 8144 13802 13796
subst 13790 8153 13791 13797 13803
subst 13790 13791 7156 13792 13804
* 142 4063
= 13806 1011
spec 13782 5 13783
refl 8167
law 13809
subst 13807 1926 7204 13808 13810
* 4353 1
* 142 1342
= 13812 13813
spec 7224 142 7225
spec 13814 5 13815
subst 13788 8167 8144 13811 13816
subst 13788 8144 7156 13805 13817
= 13780 1438
spec 13782 127 13783
refl 8127
law 13821
subst 13819 2020 7155 13820 13822
subst 13781 8141 7156 13818 13823
subst 13786 8127 7156 13824 13822
subst 13779 13791 7156 13792 13797
subst 13779 7156 8127 13825 13826
subst 13779 8127 2143 13785 13827
subst 13777 142 208 2765 13828
mp 13763 13776 13829
mp 13761 2765 13830
intro 13831
gen 13832
mp 13758 13760 13833
intro 13834
dne 13835
mp 1036 13755 13836
intro 13837
mp 345 2765 13838
intro 13839
gen 13840
mp 1298 2765 13841
intro 13842
dne 13843
intro 13844
intro 13845
gen 13846
gen 13847
gen 13848
mp 1304 13754 13849
intro 13850
spec 13224 1 13225
= 2635 1357
imp 13853 89
all 13854
imp 13855 89
+ 1362 282
= 17 13857
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 13856 13862
imp 13863 89
imp 13864 89
imp 1555 13865
imp 13866 89
imp 13867 89
imp 262 13868
imp 13869 89
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
= 6991 1357
imp 13877 89
all 13878
imp 13879 89
+ 1362 6989
= 17 13881
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
imp 13880 13886
imp 13887 89
imp 13888 89
imp 1555 13889
imp 13890 89
imp 13891 89
imp 262 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
* 606 142
s 13901
+ 13902 1
= 13903 2923
imp 13904 89
all 13905
imp 13906 89
+ 2928 13901
= 17 13908
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13907 13913
imp 13914 89
imp 13915 89
imp 3016 13916
imp 13917 89
imp 13918 89
imp 262 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 3720 10839
imp 13927 13928
imp 4467 3772
all 13930
imp 2806 119
imp 5090 13932
all 13933
all 13934
spec 1190 599 2765
spec 13935 142 13936
spec 13931 341 13937
spec 13929 17 13938
imp 598 2266
all 13940
all 13941
s 9294
= 13903 13943
imp 13944 89
all 13945
imp 13946 89
* 1 13943
+ 13948 13901
= 17 13949
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
imp 13947 13954
imp 13955 89
imp 13956 89
imp 13942 13957
imp 13958 89
imp 13959 89
imp 262 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
+ 1536 606
= 184 13969
imp 13970 89
all 13971
imp 13972 89
imp 13973 2266
all 13974
all 13975
s 10042
+ 13977 1
+ 810 282
s 13979
* 13980 5
s 13981
= 13978 13982
imp 13983 89
all 13984
imp 13985 89
* 1 13982
+ 13987 10042
= 17 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13986 13993
imp 13994 89
imp 13995 89
imp 13976 13996
imp 13997 89
imp 13998 89
imp 262 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 2482 14007
imp 6985 3123
all 14009
all 14010
s 9065
+ 14012 1
= 14013 6995
imp 14014 89
all 14015
imp 14016 89
+ 7000 9065
= 17 14018
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
imp 14017 14023
imp 14024 89
imp 14025 89
imp 14011 14026
imp 14027 89
imp 14028 89
imp 262 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
imp 4909 14037
all 14038
= 3127 2923
imp 14040 89
all 14041
imp 14042 89
+ 2928 599
= 17 14044
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
imp 14043 14049
imp 14050 89
imp 14051 89
imp 4038 14052
imp 14053 89
imp 14054 89
imp 262 14055
imp 14056 89
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 770 2792
all 14064
all 14065
imp 14066 864
imp 14067 89
imp 14068 89
imp 262 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 7055 2792
all 14078
all 14079
imp 14080 7076
imp 14081 89
imp 14082 89
imp 262 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
imp 14077 14091
all 14092
all 14093
imp 13370 14094
imp 1210 2860
all 14096
all 14097
imp 14098 1234
imp 14099 89
imp 14100 89
imp 262 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 6980 14109
all 14110
all 14111
imp 4909 14112
all 14113
spec 1251 599 2765
spec 14114 282 14115
spec 14095 127 14116
mp 14063 14117 2765
spec 14039 5 14118
spec 14008 1 14119
mp 2761 14120 2765
subst 13968 562 142 2765 14121
mp 13900 13939 14122
mp 13876 14123 2765
= 341 341
= 1011 1926
imp 14126 89
spec 14127 1 2765
mp 14125 14128 8056
intro 14129
subst 1346 341 17 14124 14130
mp 1952 2765 14131
intro 14132
gen 14133
mp 2763 13852 14134
intro 14135
dne 14136
mp 345 2765 14137
intro 14138
gen 14139
mp 146 2765 14140
intro 14141
dne 14142
intro 14143
intro 14144
intro 14145
gen 14146
gen 14147
gen 14148
gen 14149
gen 14150
mp 1294 13851 14151
intro 14152
+ 777 876
= 184 14154
imp 14155 89
all 14156
imp 14157 89
imp 14158 968
all 14159
all 14160
+ 599 648
s 14162
* 14163 5
s 14164
= 1216 14165
imp 14166 89
all 14167
imp 14168 89
* 1 14165
+ 14170 1214
= 17 14171
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
imp 14169 14176
imp 14177 89
imp 14178 89
imp 14161 14179
imp 14180 89
imp 14181 89
imp 262 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 12234 14190
all 14191
imp 1247 14192
all 14193
imp 4201 1080
imp 14195 89
imp 14196 89
imp 262 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
imp 14202 89
all 14203
imp 14204 89
+ 606 0
= 184 14206
imp 14207 89
all 14208
imp 14209 89
imp 14210 1135
all 14211
all 14212
* 4405 5
s 14214
= 6911 14215
imp 14216 89
all 14217
imp 14218 89
* 1 14215
+ 14220 2020
= 17 14221
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
imp 14219 14226
imp 14227 89
imp 14228 89
imp 14213 14229
imp 14230 89
imp 14231 89
imp 262 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 14205 14240
all 14241
ind 1247
+ 777 0
= 184 14244
imp 14245 89
all 14246
imp 14247 89
imp 14248 968
all 14249
all 14250
+ 599 0
s 14252
* 14253 5
s 14254
= 752 14255
imp 14256 89
all 14257
imp 14258 89
* 1 14255
+ 14260 127
= 17 14261
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 14259 14266
imp 14267 89
imp 14268 89
imp 14251 14269
imp 14270 89
imp 14271 89
imp 262 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
= 1 69
spec 4332 1 4333
mp 14205 14282 2765
subst 3826 1 51 14283 3920
spec 53 5 2765
subst 8261 51 1 14284 14285
refl 59
law 14287
subst 14281 59 5 14286 14288
imp 598 968
all 14290
all 14291
= 2635 13943
imp 14293 89
all 14294
imp 14295 89
+ 13948 282
= 17 14297
imp 14298 89
all 14299
imp 14300 89
imp 14301 89
imp 14296 14302
imp 14303 89
imp 14304 89
imp 14292 14305
imp 14306 89
imp 14307 89
imp 262 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
= 1 5230
refl 5228
law 14318
subst 14317 5228 17 5234 14319
subst 14316 17 5228 14320 2765
subst 14280 5 59 14289 14321
intro 14322
gen 14323
mp 14242 14243 14324
imp 2515 1325
all 14326
all 14327
imp 14328 2535
imp 14329 89
imp 14330 89
imp 262 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
= 5 4392
imp 14340 89
imp 13606 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 14339 14346
imp 880 1552
all 14348
all 14349
imp 14350 1108
imp 14351 89
imp 14352 89
imp 262 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
= 5 10072
imp 14362 89
imp 2482 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
imp 14361 14368
all 14369
spec 1160 142 2765
spec 14370 5 14371
spec 14347 1 14372
mp 12234 14373 2765
+ 810 1355
= 184 14375
imp 14376 89
all 14377
imp 14378 89
imp 14379 1325
all 14380
all 14381
s 4718
+ 14383 1
+ 606 650
s 14385
* 14386 5
s 14387
= 14384 14388
imp 14389 89
all 14390
imp 14391 89
* 1 14388
+ 14393 4718
= 17 14394
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 14392 14399
imp 14400 89
imp 14401 89
imp 14382 14402
imp 14403 89
imp 14404 89
imp 262 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
+ 1309 2921
= 184 14414
imp 14415 89
all 14416
imp 14417 89
imp 14418 1552
all 14419
all 14420
s 14154
* 14422 5
s 14423
= 752 14424
imp 14425 89
all 14426
imp 14427 89
* 1 14424
+ 14429 127
= 17 14430
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
imp 14428 14435
imp 14436 89
imp 14437 89
imp 14421 14438
imp 14439 89
imp 14440 89
imp 262 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
* 341 282
* 1926 599
= 14451 1
* 127 9446
* 142 1049
= 14454 1011
subst 1647 5 9446 2765 4941
refl 14453
law 14457
subst 14455 9446 5 14456 14458
* 1 884
= 1 14454
= 14454 1
* 1150 282
spec 7207 282 7208
= 14451 4392
refl 14450
law 14466
subst 14465 341 1150 7213 14467
= 1 14451
spec 7220 282 7226
subst 14469 14450 14453 14470 14467
subst 14462 14450 14463 14468 14471
subst 14462 14463 14460 14464 14472
subst 14461 14453 14460 14473 14458
subst 14452 14463 14460 14464 14468
subst 14452 14460 14453 14474 14475
subst 14452 14453 163 14459 14476
imp 598 1552
all 14478
all 14479
* 13901 810
s 14481
+ 14482 1
= 14483 13943
imp 14484 89
all 14485
imp 14486 89
+ 13948 14481
= 17 14488
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
imp 14487 14493
imp 14494 89
imp 14495 89
imp 14480 14496
imp 14497 89
imp 14498 89
imp 262 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
s 148
+ 142 183
+ 282 127
s 14510
= 14511 1
+ 51 10724
+ 282 386
= 1 14514
= 14514 1
+ 142 5213
+ 51 127
+ 282 14518
= 14519 1
+ 51 148
+ 51 14510
= 14522 319
spec 4396 17 4397
refl 14521
law 14525
subst 14523 148 10724 14524 14526
+ 282 319
+ 51 1403
= 14528 14529
spec 10423 51 10424
spec 14530 17 14531
subst 14520 14521 14513 14527 14532
= 14514 1403
refl 14509
law 14535
subst 14534 183 5213 5244 14536
subst 14516 14517 14513 14533 14537
subst 14515 14509 14513 14538 14536
+ 10724 51
+ 127 282
+ 14541 51
= 14542 1
+ 17 4358
+ 127 319
+ 51 128
= 14545 14546
+ 142 8
+ 5 143
= 14548 14549
all 14550
spec 34 17 2765
spec 14551 51 14552
spec 14547 142 14553
+ 17 4395
+ 127 4399
= 14556 128
refl 14555
law 14558
subst 14557 4395 4358 4398 14559
+ 14541 1
+ 127 1403
= 14561 14562
= 10940 14548
all 14564
spec 23 17 2765
spec 14565 142 14566
spec 14563 51 14567
subst 14543 14555 14544 14560 14568
subst 14543 14544 14513 14554 14569
s 10724
= 1 14542
+ 10724 0
s 14573
+ 14541 0
s 14575
= 14576 208
add0 10724
law 14578
refl 14574
law 14580
subst 14577 14573 10724 14579 14581
addS 10724 0
law 14583
subst 14543 14574 14571 14582 14584
refl 14540
law 14586
subst 14572 14540 14571 14585 14587
= 14511 208
refl 14508
law 14590
subst 14589 148 10724 14524 14591
subst 14512 14571 14540 14588 14592
subst 14512 14540 14513 14570 14593
subst 14512 14513 14509 14539 14594
+ 810 606
= 184 14596
imp 14597 89
all 14598
imp 14599 89
imp 14600 1325
all 14601
all 14602
+ 606 282
s 14604
* 14605 5
s 14606
= 6991 14607
imp 14608 89
all 14609
imp 14610 89
* 1 14607
+ 14612 6989
= 17 14613
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
imp 14611 14618
imp 14619 89
imp 14620 89
imp 14603 14621
imp 14622 89
imp 14623 89
imp 262 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
+ 1309 777
= 184 14633
imp 14634 89
all 14635
imp 14636 89
imp 14637 1552
all 14638
all 14639
s 1206
* 14641 5
s 14642
= 752 14643
imp 14644 89
all 14645
imp 14646 89
* 1 14643
+ 14648 127
= 17 14649
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
imp 14647 14654
imp 14655 89
imp 14656 89
imp 14640 14657
imp 14658 89
imp 14659 89
imp 262 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
s 14633
= 184 14669
imp 14670 89
all 14671
imp 14672 89
imp 14673 1552
all 14674
all 14675
s 10541
+ 14677 1
s 14641
* 14679 5
s 14680
= 14678 14681
imp 14682 89
all 14683
imp 14684 89
* 1 14681
+ 14686 10541
= 17 14687
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 14685 14692
imp 14693 89
imp 14694 89
imp 14676 14695
imp 14696 89
imp 14697 89
imp 262 14698
imp 14699 89
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 14668 14706
imp 880 2266
all 14708
all 14709
= 13505 889
imp 14711 89
all 14712
imp 14713 89
+ 894 13503
= 17 14715
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
imp 14714 14720
imp 14721 89
imp 14722 89
imp 14710 14723
imp 14724 89
imp 14725 89
imp 262 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 13221 14734
all 14735
spec 917 282 2765
spec 14736 148 14737
spec 14707 341 14738
= 13978 14643
imp 14740 89
all 14741
imp 14742 89
+ 14648 10042
= 17 14744
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 14743 14749
imp 14750 89
imp 14751 89
imp 14640 14752
imp 14753 89
imp 14754 89
imp 262 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 13606 14763
spec 14764 1 2765
mp 1339 14765 2765
mp 14632 14739 14766
subst 14507 14508 14509 14595 14767
subst 14449 14450 163 14477 14768
intro 14769
mp 12235 2765 2765
intro 14771
intro 14772
mp 12237 2765 14773
intro 14774
dne 14775
mp 12235 14770 14776
intro 14777
mp 1339 2765 2765
intro 14779
intro 14780
mp 12237 2765 14781
intro 14782
dne 14783
mp 1339 14778 14784
intro 14785
mp 12238 14786 2765
mp 14413 2765 14787
intro 14788
gen 14789
mp 12240 14374 14790
intro 14791
dne 14792
intro 14793
gen 14794
intro 14795
gen 14796
mp 14194 14325 14797
intro 14798
gen 14799
gen 14800
gen 14801
mp 1252 14153 14802
intro 14803
imp 2518 4180
imp 14805 89
imp 14806 89
imp 262 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 2546 119
imp 14815 14816
all 14817
all 14818
imp 1189 14819
all 14820
imp 12191 4214
imp 14822 89
imp 14823 89
imp 262 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 12202 119
imp 14832 14833
all 14834
all 14835
ind 1189
imp 14205 1092
spec 1094 17 2765
spec 14838 1 14839
mp 12202 14840 2765
subst 3826 1 51 14841 3920
spec 14838 5 14839
mp 14832 14843 2765
subst 2035 51 1 14842 14844
intro 14845
intro 14846
gen 14847
gen 14848
mp 14836 14837 14849
= 17 7196
imp 14851 89
imp 5502 14852
imp 14853 89
imp 14854 89
all 14855
imp 1382 12236
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
imp 5617 14861
imp 5738 1108
imp 14863 89
imp 14864 89
imp 262 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 1611 14341
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14873 14878
all 14879
spec 1160 127 2765
spec 14880 17 14881
spec 14862 5 14882
mp 14815 14883 2765
= 17 9446
imp 14885 89
imp 1382 14886
imp 14887 89
imp 14888 89
all 14889
imp 13205 14341
imp 14891 89
imp 14892 89
all 14893
imp 14894 89
imp 5670 14895
spec 14370 127 14371
spec 14896 5 14897
mp 5606 14898 2765
= 127 17
= 10053 1
mp 14885 2765 2765
intro 14902
intro 14903
mp 14887 2765 14904
intro 14905
dne 14906
subst 1809 17 9446 14907 9585
= 10053 4392
imp 1354 3002
imp 14910 89
imp 14911 89
imp 262 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 4038 3029
imp 14921 89
imp 14922 89
imp 262 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 13205 2035
imp 14931 14932
imp 13359 4456
imp 14934 89
imp 14935 89
imp 262 14936
imp 14937 89
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 13370 119
imp 14944 14945
all 14946
spec 14947 5 2765
spec 14933 1 14948
= 127 283
imp 14950 89
imp 14920 14951
mp 14920 2765 2765
intro 14953
intro 14954
mp 14952 2765 14955
intro 14956
dne 14957
mp 14920 14949 14958
mp 1382 2765 2765
intro 14960
intro 14961
mp 14887 2765 14962
intro 14963
dne 14964
mp 1382 14959 14965
refl 283
law 14967
subst 14909 5 1 14966 14968
subst 14901 9446 17 14908 14969
mp 14950 2765 2765
intro 14971
intro 14972
mp 14952 2765 14973
intro 14974
dne 14975
subst 11051 283 17 14970 14976
mp 14900 2765 14977
intro 14978
gen 14979
mp 14890 14899 14980
intro 14981
dne 14982
mp 37 2765 14983
intro 14984
gen 14985
mp 14856 14884 14986
intro 14987
dne 14988
intro 14989
intro 14990
gen 14991
gen 14992
intro 14993
gen 14994
mp 14821 14850 14995
gen 14996
mp 1191 14804 14997
intro 14998
imp 14856 89
= 127 9446
imp 15001 89
imp 1382 15002
imp 15003 89
imp 15004 89
all 15005
imp 15006 89
* 650 17
s 15008
= 7 15009
imp 15010 89
all 15011
imp 15012 89
* 1 15009
+ 15014 5
= 127 15015
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
imp 15013 15020
imp 15021 89
imp 15022 89
all 15023
= 282 274
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
imp 272 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
all 15034
spec 423 5 2765
spec 15035 1 15036
spec 421 127 15037
= 142 4392
imp 15039 89
imp 13205 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
spec 15043 1 2765
= 142 255
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 253 15051
imp 15052 89
= 599 274
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
imp 272 15058
imp 15059 89
= 599 960
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
imp 959 15065
imp 15066 89
imp 15060 15067
imp 1256 15068
all 15069
all 15070
= 184 1261
imp 15072 89
all 15073
imp 15074 89
+ 1266 17
= 142 15076
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 15075 15081
imp 15082 89
imp 15083 89
imp 15071 15084
imp 15085 89
imp 15086 89
imp 15053 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
spec 1380 17 2765
s 11776
= 247 15094
imp 15095 89
all 15096
imp 15097 89
* 1 15094
+ 15099 51
= 127 15100
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
imp 15098 15105
imp 15106 89
* 286 142
s 15108
= 1122 15109
imp 15110 89
all 15111
imp 15112 89
* 1 15109
+ 15114 1120
= 282 15115
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
imp 15113 15120
imp 15121 89
imp 834 15122
imp 952 15123
all 15124
all 15125
imp 15126 15023
imp 15127 89
imp 15128 89
imp 15107 15129
imp 15130 89
spec 15090 5 2765
mp 15107 2765 2765
= 752 2921
imp 15134 89
all 15135
imp 15136 89
= 7 471
imp 15138 89
all 15139
imp 15140 89
* 1 471
+ 15142 5
= 599 15143
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
imp 15141 15148
imp 15149 89
s 386
* 15151 282
s 15152
= 955 15153
imp 15154 89
all 15155
imp 15156 89
* 1 15153
+ 15158 953
= 599 15159
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 15157 15164
imp 15165 89
imp 15150 15166
imp 15137 15167
* 286 599
s 15169
= 1312 15170
imp 15171 89
all 15172
imp 15173 89
* 1 15170
+ 15175 1310
= 606 15176
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
imp 15174 15181
imp 15182 89
imp 615 15183
imp 4970 15184
all 15185
spec 15186 5 2765
spec 15168 1 15187
= 2243 1355
imp 15189 89
all 15190
imp 15191 89
= 3988 5
imp 15193 89
all 15194
imp 15195 89
imp 15196 8338
imp 9039 15197
= 649 17
imp 15199 89
all 15200
imp 15201 89
imp 123 9202
imp 15202 15203
all 15204
spec 140 6 2765
spec 15205 599 15206
spec 15198 876 15207
mp 952 15208 2765
spec 117 599 2765
mp 15192 15209 15210
mp 2515 15188 15211
mp 834 15212 2765
intro 15213
intro 15214
gen 15215
gen 15216
mp 15126 2765 15217
mp 15022 15218 2765
intro 15219
mp 15128 15133 15220
intro 15221
mp 15131 15132 15222
intro 15223
mp 15092 15093 15224
intro 15225
mp 1382 2765 15226
* 2519 17
s 15228
= 1051 15229
imp 15230 89
all 15231
imp 15232 89
* 1 15229
+ 15234 1049
= 127 15235
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
imp 15233 15240
imp 15241 89
= 649 15229
imp 15243 89
all 15244
imp 15245 89
+ 15234 142
= 127 15247
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
imp 15246 15252
imp 15253 89
* 5318 127
s 15255
= 2635 15256
imp 15257 89
all 15258
imp 15259 89
* 1 15256
+ 15261 282
= 142 15262
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
imp 15260 15267
imp 15268 89
= 7 15256
imp 15270 89
all 15271
imp 15272 89
+ 15261 5
= 142 15274
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
imp 15273 15279
imp 15280 89
imp 15281 11051
imp 15269 15282
* 4974 142
s 15284
= 184 15285
imp 15286 89
all 15287
imp 15288 89
* 1 15285
+ 15290 17
= 282 15291
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 15289 15296
imp 15297 89
= 7 15285
imp 15299 89
all 15300
imp 15301 89
+ 15290 5
= 282 15303
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
imp 15302 15308
imp 15309 89
imp 15310 119
imp 15298 15311
all 15312
= 184 471
imp 15314 89
all 15315
imp 15316 89
+ 15142 17
= 599 15318
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 15317 15323
imp 15324 89
imp 15150 119
imp 15325 15326
all 15327
all 15328
= 606 549
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
imp 547 15334
imp 15335 89
= 606 704
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
imp 703 15341
imp 15342 89
imp 15343 119
imp 15336 15344
all 15345
all 15346
all 15347
spec 717 17 2765
spec 15348 5 15349
spec 15329 648 15350
spec 15313 127 15351
spec 15283 9446 15352
mp 15254 15353 2765
= 2635 650
imp 15355 89
all 15356
imp 15357 89
= 3127 876
imp 15359 89
all 15360
imp 15361 89
* 876 127
s 15363
= 7 15364
imp 15365 89
all 15366
imp 15367 89
* 1 15364
+ 15369 5
= 142 15370
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
imp 15368 15375
imp 15376 89
= 847 15256
imp 15378 89
all 15379
imp 15380 89
+ 15261 845
= 142 15382
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
imp 15381 15387
imp 15388 89
imp 15377 15389
imp 15362 15390
imp 2515 15123
all 15392
spec 15393 142 2765
spec 15391 1 15394
spec 107 648 2765
mp 15358 15395 15396
mp 15022 15397 2765
mp 15242 15354 15398
mp 15001 15227 15399
intro 15400
mp 15004 15046 15401
intro 15402
mp 15045 2765 15403
intro 15404
gen 15405
mp 15024 15038 15406
intro 15407
dne 15408
intro 15409
mp 1107 2765 2765
intro 15411
intro 15412
mp 1109 2765 15413
intro 15414
dne 15415
mp 1107 15410 15416
intro 15417
mp 883 2765 2765
intro 15419
intro 15420
mp 1109 2765 15421
intro 15422
dne 15423
mp 883 15418 15424
intro 15425
mp 1110 2765 2765
intro 15427
intro 15428
mp 1112 2765 15429
intro 15430
dne 15431
mp 1110 15426 15432
intro 15433
mp 262 2765 2765
intro 15435
intro 15436
mp 1112 2765 15437
intro 15438
dne 15439
mp 262 15434 15440
intro 15441
mp 1113 15442 2765
mp 15007 2765 15443
intro 15444
gen 15445
mp 1115 2765 15446
intro 15447
dne 15448
mp 15000 2765 15449
intro 15450
gen 15451
mp 1118 2765 15452
intro 15453
dne 15454
intro 15455
gen 15456
gen 15457
gen 15458
mp 1161 14999 15459
intro 15460
= 5 51
= 649 15094
imp 15463 89
all 15464
imp 15465 89
+ 15099 142
= 127 15467
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
imp 15466 15472
imp 15473 89
= 7 15094
imp 15475 89
all 15476
imp 15477 89
+ 15099 5
= 127 15479
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
imp 15478 15484
imp 15485 89
imp 15486 3721
imp 15474 15487
* 51 127
s 15489
= 184 15490
imp 15491 89
all 15492
imp 15493 89
* 1 15490
+ 15495 17
= 142 15496
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
imp 15494 15501
imp 15502 89
= 7 15490
imp 15504 89
all 15505
imp 15506 89
+ 15495 5
= 142 15508
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
imp 15507 15513
imp 15514 89
imp 15515 119
imp 15503 15516
all 15517
= 599 549
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
imp 547 15523
imp 15524 89
= 599 704
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 703 15530
imp 15531 89
imp 15532 119
imp 15525 15533
all 15534
all 15535
all 15536
spec 717 5 2765
spec 15537 1 15538
spec 715 0 15539
spec 15518 17 15540
spec 15488 51 15541
mp 1079 15542 2765
mp 262 15543 2765
intro 15544
mp 1079 2765 2765
intro 15546
intro 15547
mp 1081 2765 15548
intro 15549
dne 15550
mp 1079 15545 15551
intro 15552
mp 1067 2765 2765
intro 15554
intro 15555
mp 1081 2765 15556
intro 15557
dne 15558
mp 1067 15553 15559
intro 15560
mp 1082 2765 2765
intro 15562
intro 15563
mp 1084 2765 15564
intro 15565
dne 15566
mp 1082 15561 15567
intro 15568
mp 1084 2765 15437
intro 15570
dne 15571
mp 262 15569 15572
intro 15573
mp 1085 15574 2765
mp 12017 2765 15575
intro 15576
gen 15577
mp 1087 2765 15578
intro 15579
dne 15580
mp 15462 2765 15581
intro 15582
gen 15583
mp 1090 2765 15584
intro 15585
dne 15586
intro 15587
gen 15588
gen 15589
mp 1095 15461 15590
intro 15591
= 7219 17
spec 10917 59 2765
* 282 69
= 15595 1
* 4063 5
= 15597 1
= 15597 64
refl 7218
law 15600
subst 15599 1926 127 2765 15601
subst 15598 341 17 2765 15602
= 1 15597
* 282 70
= 7995 15605
* 8003 1
* 599 59
= 15607 15608
all 15609
spec 86 142 2765
spec 15610 5 15611
spec 15606 1 15612
subst 15604 7218 7219 15613 15601
subst 15596 7218 17 15603 15614
mp 15593 15594 15615
intro 15616
mp 10919 2765 15617
intro 15618
gen 15619
mp 344 2765 15620
intro 15621
dne 15622
mp 10885 2765 15623
intro 15624
gen 15625
mp 344 2765 15626
intro 15627
dne 15628
intro 15629
intro 15630
gen 15631
gen 15632
gen 15633
mp 1048 15592 15634
intro 15635
imp 1732 89
all 15637
imp 15638 89
spec 1034 5 2765
spec 15639 1 15640
imp 1339 2661
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 15646 11578
imp 15647 89
imp 15648 89
imp 2715 15649
imp 15650 89
imp 15651 89
imp 1713 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 1646 89
all 15661
imp 15662 89
imp 11586 89
all 15664
imp 15665 89
spec 15661 5 2765
spec 15664 1 2765
mp 1027 15668 2765
intro 15669
mp 15666 15667 15670
intro 15671
mp 15663 2765 15672
intro 15673
gen 15674
mp 1029 2765 15675
intro 15676
dne 15677
mp 15660 2765 15678
intro 15679
gen 15680
mp 1032 15641 15681
intro 15682
dne 15683
gen 15684
gen 15685
mp 1035 15636 15686
intro 15687
imp 466 15639
all 15689
all 15690
= 7 6
imp 15692 89
all 15693
imp 15694 89
imp 11429 15639
imp 4244 89
all 15697
imp 15698 89
imp 466 15699
all 15700
spec 15701 208 2765
spec 15696 1 15702
spec 107 208 2765
mp 15695 15703 15704
gen 15705
intro 15706
all 15696
imp 15690 15708
all 15709
= 7 0
imp 15711 89
all 15712
imp 15713 89
imp 15714 1033
all 15715
ind 15690
spec 196 1 2765
imp 112 201
imp 266 15719
spec 8341 0 8342
spec 15720 1 15721
mp 15714 15722 2765
mp 112 15723 9484
mp 195 15718 15724
intro 15725
dne 15726
intro 15727
gen 15728
mp 15716 15717 15729
imp 1491 89
imp 945 1493
imp 4331 3690
imp 15733 89
imp 15734 89
all 15735
imp 15736 89
imp 2423 1016
imp 1009 15738
imp 15739 89
imp 15737 15740
imp 15741 89
imp 15742 89
imp 15732 15743
imp 15744 89
imp 15745 89
imp 11612 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
spec 15637 0 2765
imp 1491 1493
= 64 5
imp 15754 89
imp 14205 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 207 1507
imp 1505 15761
imp 15762 89
imp 15760 15763
imp 15764 89
imp 15765 89
imp 9531 15766
imp 15767 89
imp 15768 89
imp 15753 15769
imp 15770 89
spec 15749 1 2765
mp 15753 2765 9545
imp 12191 306
imp 15774 89
imp 15775 89
imp 262 15776
imp 15777 89
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 56 89
imp 15784 15785
imp 15786 89
spec 15758 51 2765
spec 317 17 2765
mp 15784 2765 15789
spec 56 1 2765
mp 56 15790 15791
intro 15792
mp 15787 15788 15793
intro 15794
mp 15760 2765 15795
mp 15762 15796 11525
intro 15797
mp 15765 9546 15798
intro 15799
mp 15768 15773 15800
intro 15801
mp 15771 15772 15802
intro 15803
mp 15751 15752 15804
intro 15805
mp 15639 2765 15806
intro 15807
imp 11828 89
all 15809
imp 15810 89
imp 2623 89
all 15812
imp 15813 89
imp 510 15814
spec 15815 1 2765
+ 249 1
= 15817 17
imp 15818 89
all 15819
imp 15820 89
= 7 249
imp 15822 89
all 15823
imp 15824 89
= 184 15094
imp 15826 89
all 15827
imp 15828 89
+ 15094 1
= 15830 5
imp 15831 89
all 15832
imp 15833 89
imp 15834 201
imp 15829 15835
s 55
spec 8341 15837 8342
spec 15836 5 15838
= 208 15837
= 6 1
imp 15841 201
spec 125 208 2765
spec 15842 15837 15843
= 1 249
= 249 1
+ 1 51
spec 15 1 2765
spec 14 51 15848
+ 5 51
= 1 15850
= 15850 1
+ 1 0
s 15853
s 9977
= 15855 208
add0 1
law 15857
refl 15854
law 15859
subst 15856 15853 1 15858 15860
addS 1 0
law 15862
subst 15852 15854 208 15861 15863
refl 15847
law 15865
subst 15851 15847 208 15864 15866
= 249 208
refl 15837
law 15869
subst 15868 55 1 15791 15870
subst 15846 208 15847 15867 15871
subst 15846 15847 319 15849 15872
subst 15845 15837 319 15873 15870
subst 15841 15847 319 15849 15867
subst 15841 319 15837 15874 15875
mp 15840 15844 15876
mp 15825 15839 15877
= 2030 17
imp 15879 89
all 15880
imp 15881 89
= 15817 1926
imp 15883 89
all 15884
imp 15885 89
= 15830 4063
imp 15887 89
all 15888
imp 15889 89
= 8787 5
imp 15891 89
all 15892
imp 15893 89
imp 15894 15834
imp 15890 15895
+ 15490 1
= 15897 17
imp 15898 89
all 15899
imp 15900 89
= 15897 5
imp 15902 89
all 15903
imp 15904 89
imp 123 15905
imp 15901 15906
all 15907
spec 140 15837 2765
spec 15908 341 15909
spec 15896 5 15910
= 15830 1894
imp 15912 89
all 15913
imp 15914 89
imp 123 15915
imp 328 15916
imp 1308 15917
= 15830 8003
imp 15919 89
all 15920
imp 15921 89
imp 123 15922
imp 328 15923
imp 1577 15924
all 15925
= 15830 163
imp 15927 89
all 15928
imp 15929 89
imp 123 15930
imp 328 15931
imp 1505 15932
all 15933
all 15934
spec 939 51 2765
spec 15935 127 15936
spec 15926 1 15937
spec 15918 1 15938
imp 944 89
imp 11030 89
imp 15941 2029
spec 646 127 2765
spec 15942 51 15943
mp 15940 15944 2765
mp 1009 15939 15945
= 1011 0
mul0 127
law 15948
subst 15947 0 1 9549 15949
subst 2035 341 0 15950 8057
mp 945 2765 15951
intro 15952
mp 206 15953 9486
intro 15954
mp 4891 9485 15955
mp 332 15946 15956
spec 107 1 2765
mp 107 15957 15958
mp 15886 15911 15959
imp 10839 15894
spec 125 341 2765
spec 15961 5 15962
mp 1040 15963 2765
mp 15882 15960 15964
mp 15821 15878 15965
mp 466 15816 15966
imp 2498 89
all 15968
imp 15969 89
imp 11886 89
all 15971
imp 15972 89
imp 2806 4096
imp 15974 89
imp 15975 89
all 15976
imp 15977 89
imp 15978 6100
imp 15979 89
imp 15980 89
imp 4094 15981
imp 15982 89
imp 15983 89
imp 2775 15984
imp 15985 89
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
all 15990
imp 15991 89
= 386 0
imp 3992 15993
imp 2241 15993
imp 4970 3123
all 15996
all 15997
imp 15998 5659
imp 15999 89
imp 16000 89
imp 262 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
imp 16009 2448
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 16014 5788
imp 16015 89
imp 16016 89
imp 15995 16017
imp 16018 89
imp 16019 89
imp 15994 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
spec 15990 183 2765
= 183 0
imp 2247 16027
imp 1534 16027
imp 5314 2266
all 16030
all 16031
imp 16032 5334
imp 16033 89
imp 16034 89
imp 262 16035
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
all 16041
imp 16042 89
= 1438 282
imp 16044 89
imp 16043 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
imp 1578 2293
imp 2229 16051
imp 16052 89
imp 16050 16053
imp 16054 89
imp 16055 89
imp 16029 16056
imp 16057 89
imp 16058 89
imp 16028 16059
imp 16060 89
spec 16023 5 2765
mp 2247 2765 2765
intro 16063
dne 16064
intro 16065
mp 16028 2765 16066
mp 1534 2765 2765
intro 16068
dne 16069
intro 16070
mp 16029 2765 16071
imp 2515 1552
all 16073
all 16074
= 14678 2521
imp 16076 89
all 16077
imp 16078 89
+ 2526 10541
= 17 16080
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 16079 16085
imp 16086 89
imp 16087 89
imp 16075 16088
imp 16089 89
imp 16090 89
imp 262 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
* 4392 5
= 16100 142
imp 16101 89
imp 16099 16102
imp 16103 89
spec 16048 4392 2765
= 13505 5320
imp 16106 89
all 16107
imp 16108 89
+ 5325 13503
= 17 16110
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
imp 16109 16115
imp 16116 89
imp 16117 89
imp 16032 16118
imp 16119 89
imp 16120 89
imp 262 16121
imp 16122 89
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
all 16127
imp 16128 89
imp 2320 16129
spec 13562 17 13563
spec 16130 1 16131
mp 1611 16132 2765
mp 16099 2765 16133
* 845 17
= 16135 1
* 599 64
* 606 7160
= 16138 1
= 16138 2288
refl 16137
law 16141
subst 16140 64 127 2765 16142
subst 16139 6989 142 2765 16143
* 1 1049
= 1 16138
* 1 8003
* 5 10209
= 16148 59
refl 16147
law 16150
subst 16149 8003 1049 10212 16151
spec 10082 5 10083
* 1579 5
* 8575 17
= 16155 1438
refl 16154
law 16157
subst 16156 1579 4392 10088 16158
= 1 16155
spec 10095 5 10101
subst 16160 16154 16137 16161 16158
subst 16139 16154 16100 16159 16162
subst 16139 16100 16147 16153 16163
subst 16139 16147 16145 16152 16164
subst 16146 16137 16145 16165 16142
subst 16136 16147 16145 16152 16153
subst 16136 16145 16137 16166 16167
subst 16136 16137 142 16144 16168
mp 16101 16134 16169
intro 16170
mp 16104 16105 16171
intro 16172
mp 16050 2765 16173
mp 2229 2765 2765
= 2288 0
subst 5138 127 0 2765 5206
mul0 599
law 16178
subst 16176 0 127 16177 16179
= 1 13901
refl 6989
law 16182
subst 16181 6989 142 2765 16183
subst 9259 6989 0 16180 16184
mp 1534 2765 16185
intro 16186
mp 1446 16175 16187
intro 16188
intro 16189
mp 16052 16174 16190
intro 16191
mp 16055 16072 16192
intro 16193
mp 16058 16067 16194
intro 16195
mp 16061 16062 16196
intro 16197
mp 16025 16026 16198
intro 16199
intro 16200
mp 999 2765 2765
intro 16202
intro 16203
mp 4226 2765 16204
intro 16205
dne 16206
mp 999 16201 16207
intro 16208
mp 1611 2765 2765
intro 16210
intro 16211
mp 4226 2765 16212
intro 16213
dne 16214
mp 1611 16209 16215
intro 16216
mp 4227 16217 2765
mp 15992 2765 16218
intro 16219
gen 16220
mp 4229 2765 16221
intro 16222
dne 16223
intro 16224
mp 4232 2765 2765
intro 16226
intro 16227
mp 4234 2765 16228
intro 16229
dne 16230
mp 4232 16225 16231
intro 16232
mp 4230 2765 2765
intro 16234
intro 16235
mp 4234 2765 16236
intro 16237
dne 16238
mp 4230 16233 16239
intro 16240
mp 4235 2765 2765
intro 16242
intro 16243
mp 4237 2765 16244
intro 16245
dne 16246
mp 4235 16241 16247
intro 16248
mp 4237 2765 12853
intro 16250
dne 16251
mp 948 16249 16252
intro 16253
mp 4238 2765 2765
intro 16255
intro 16256
mp 4240 2765 16257
intro 16258
dne 16259
mp 4238 16254 16260
intro 16261
mp 1596 2765 2765
intro 16263
intro 16264
mp 4240 2765 16265
intro 16266
dne 16267
mp 1596 16262 16268
intro 16269
mp 4241 16270 2765
mp 15973 2765 16271
intro 16272
gen 16273
mp 4243 2765 16274
intro 16275
dne 16276
mp 15970 2765 16277
intro 16278
gen 16279
mp 15698 15967 16280
intro 16281
dne 16282
mp 15811 2765 16283
intro 16284
gen 16285
mp 1042 2765 16286
intro 16287
dne 16288
mp 15639 2765 16289
intro 16290
mp 1507 15808 16291
intro 16292
dne 16293
mp 15639 2765 16294
intro 16295
mp 206 2765 2765
intro 16297
dne 16298
intro 16299
intro 16300
mp 15762 15796 16301
intro 16302
mp 15765 9546 16303
intro 16304
mp 15768 15773 16305
intro 16306
mp 15771 15772 16307
intro 16308
mp 15751 15752 16309
intro 16310
mp 15639 2765 16311
intro 16312
mp 207 16296 16313
intro 16314
dne 16315
mp 15639 2765 16316
intro 16317
intro 11977
mp 15762 15796 16319
intro 16320
mp 15765 9546 16321
intro 16322
mp 15768 15773 16323
intro 16324
mp 15771 15772 16325
intro 16326
mp 15751 15752 16327
intro 16328
mp 15639 2765 16329
intro 16330
mp 15731 16318 16331
intro 16332
dne 16333
intro 16334
imp 1988 15814
spec 16336 1 2765
imp 136 201
imp 827 16338
spec 8341 5 8342
spec 16339 17 16340
mp 466 16341 2765
= 752 6
imp 16343 89
all 16344
imp 16345 89
imp 16346 136
spec 355 5 2765
spec 16347 17 16348
mp 673 16349 2765
mp 462 16342 16350
mp 510 16337 16351
intro 16352
gen 16353
mp 15701 16335 16354
intro 16355
gen 16356
intro 16357
gen 16358
mp 15710 15730 16359
mp 15691 15707 16360
gen 16361
mp 1035 15688 16362
intro 16363
* 648 17
+ 16365 1
= 16366 163
imp 16367 89
all 16368
imp 16369 89
= 929 16365
imp 16371 89
all 16372
imp 16373 89
* 650 127
= 1216 16375
imp 16376 89
all 16377
imp 16378 89
+ 16375 1
= 16380 5
imp 16381 89
all 16382
imp 16383 89
= 1216 5
imp 16385 89
all 16386
imp 16387 89
imp 16384 16388
imp 16379 16389
= 14384 17
imp 16391 89
all 16392
imp 16393 89
= 14384 5
imp 16395 89
all 16396
imp 16397 89
imp 123 16398
imp 16394 16399
all 16400
s 163
spec 140 16402 2765
spec 16401 9294 16403
spec 16390 70 16404
+ 161 51
+ 16406 1
= 16407 16365
imp 16408 89
all 16409
imp 16410 89
= 929 16406
imp 16412 89
all 16413
imp 16414 89
+ 1214 51
= 1216 16416
imp 16417 89
all 16418
imp 16419 89
+ 16416 1
= 16421 5
imp 16422 89
all 16423
imp 16424 89
imp 16425 16388
imp 16420 16426
+ 163 51
spec 16401 16428 16403
spec 16427 9294 16429
= 16402 16428
= 928 1
imp 16432 16388
spec 125 16402 2765
spec 16433 16428 16434
+ 51 2547
= 1 16406
= 16406 1
+ 2547 51
+ 2143 1
+ 1 2143
= 16440 16441
spec 15 2547 2765
spec 16442 51 16443
= 16406 15847
refl 16428
law 16446
subst 16445 163 2547 13794 16447
subst 16438 16439 16436 16444 16448
subst 16437 16428 16436 16449 16447
s 2547
+ 2143 51
= 1 16452
= 16452 1
+ 2547 0
s 16455
+ 2143 0
s 16457
= 16458 208
add0 2547
law 16460
refl 16456
law 16462
subst 16459 16455 2547 16461 16463
addS 2547 0
law 16465
subst 16454 16456 16451 16464 16466
refl 16439
law 16468
subst 16453 16439 16451 16467 16469
= 928 208
refl 16402
law 16472
subst 16471 163 2547 13794 16473
subst 16432 16451 16439 16470 16474
subst 16432 16439 16436 16444 16475
subst 16432 16436 16428 16450 16476
mp 16431 16435 16477
mp 16415 16430 16478
+ 161 17
+ 16480 1
= 16481 16365
imp 16482 89
all 16483
imp 16484 89
= 16407 16480
imp 16486 89
all 16487
imp 16488 89
+ 1214 127
= 16421 16490
imp 16491 89
all 16492
imp 16493 89
+ 16490 1
= 16495 5
imp 16496 89
all 16497
imp 16498 89
imp 16499 16425
imp 16494 16500
+ 4718 51
+ 16502 1
= 16503 17
imp 16504 89
all 16505
imp 16506 89
= 16503 5
imp 16508 89
all 16509
imp 16510 89
imp 123 16511
imp 16507 16512
all 16513
+ 163 5
spec 140 16428 2765
spec 16514 16515 16516
spec 16501 9294 16517
= 162 161
imp 16519 89
all 16520
imp 16521 89
+ 1214 1
= 16523 1214
imp 16524 89
all 16525
imp 16526 89
+ 1214 5
= 16421 16528
imp 16529 89
all 16530
imp 16531 89
imp 332 16532
imp 16527 16533
+ 4718 1
= 16535 4718
imp 16536 89
all 16537
imp 16538 89
+ 4718 17
+ 16540 1
+ 4718 5
= 16541 16542
imp 16543 89
all 16544
imp 16545 89
imp 123 16546
imp 16539 16547
all 16548
+ 4735 1
= 16550 127
imp 16551 89
all 16552
imp 16553 89
+ 4735 17
+ 16555 1
= 16556 150
imp 16557 89
all 16558
imp 16559 89
imp 123 16560
imp 16554 16561
all 16562
all 16563
spec 159 163 2765
spec 16564 163 16565
spec 16549 51 16566
spec 16534 5 16567
spec 107 163 2765
mp 16522 16568 16569
mp 328 16570 2765
mp 16489 16518 16571
= 16515 9294
= 16480 1
imp 16574 16499
spec 125 16515 2765
spec 16575 9294 16576
+ 5 2547
= 1 16365
= 16365 1
* 14518 5
* 4358 17
= 16582 1
+ 248 163
+ 11776 161
= 16585 1
+ 5 163
+ 17 161
= 16588 25
refl 16587
law 16590
subst 16589 163 2547 13794 16591
+ 1 161
= 16585 16593
spec 56 5 2765
refl 16584
law 16596
subst 16594 248 5 16595 16597
subst 16586 16587 16578 16592 16598
* 4358 1
+ 55 1011
= 16600 16601
spec 4386 127 4387
spec 16602 5 16603
subst 16583 16584 16578 16599 16604
= 16365 1438
= 648 1
spec 10061 51 10062
= 1 4395
= 4395 1
= 4403 208
refl 5231
law 16612
subst 16611 5230 127 8734 16613
addS 127 0
law 16615
subst 16610 5231 386 16614 16616
refl 5225
law 16618
subst 16609 5225 386 16617 16619
subst 16607 5225 14518 16608 16620
refl 9294
law 16622
subst 16606 386 14518 16621 16623
subst 16580 16581 16578 16605 16624
subst 16579 9294 16578 16625 16623
+ 2547 5
spec 16442 5 16443
= 16480 42
refl 16515
law 16630
subst 16629 163 2547 13794 16631
subst 16574 16627 16578 16628 16632
subst 16574 16578 9294 16626 16633
mp 16573 16577 16634
mp 16485 16572 16635
mp 16411 16479 16636
mp 16374 16405 16637
= 2635 142
imp 16639 89
all 16640
imp 16641 89
= 16380 1926
imp 16643 89
all 16644
imp 16645 89
imp 136 16646
imp 16642 16647
= 3127 282
imp 16649 89
all 16650
imp 16651 89
* 876 17
+ 16653 1
= 16654 1894
imp 16655 89
all 16656
imp 16657 89
imp 123 16658
imp 16652 16659
all 16660
* 1355 17
+ 16662 1
= 16663 163
imp 16664 89
all 16665
imp 16666 89
imp 123 16667
imp 13426 16668
all 16669
all 16670
spec 172 386 2765
spec 16671 17 16672
spec 16661 5 16673
spec 16648 1 16674
mp 927 16675 2765
mp 123 16676 2765
mp 16370 16638 16677
intro 16678
intro 16679
intro 16680
gen 16681
gen 16682
gen 16683
gen 16684
mp 940 16364 16685
intro 16686
imp 1119 89
all 16688
imp 16689 89
imp 921 16690
all 16691
imp 1091 89
all 16693
imp 16694 89
ind 921
spec 16693 51 2765
spec 317 1 2765
mp 317 16697 16698
intro 16699
mp 16695 16696 16700
imp 2546 89
all 16702
imp 16703 89
spec 16702 1438 2765
s 7844
+ 16706 1
= 16707 2521
imp 16708 89
all 16709
imp 16710 89
+ 2526 7844
= 17 16712
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
imp 16711 16717
imp 16718 89
imp 16719 89
imp 2518 16720
imp 16721 89
imp 16722 89
imp 262 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
all 16729
imp 16730 89
imp 1149 16731
= 5696 889
imp 16733 89
all 16734
imp 16735 89
+ 894 5694
= 17 16737
imp 16738 89
all 16739
imp 16740 89
imp 16741 89
imp 16736 16742
imp 16743 89
imp 16744 89
imp 12223 16745
imp 16746 89
imp 16747 89
imp 262 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
all 16754
imp 16755 89
imp 1205 16756
all 16757
spec 917 17 2765
spec 16758 5 16759
spec 16732 1 16760
mp 875 16761 2765
mp 914 16705 16762
intro 16763
mp 16704 2765 16764
intro 16765
gen 16766
mp 920 2765 16767
intro 16768
dne 16769
intro 16770
gen 16771
mp 16692 16701 16772
gen 16773
mp 923 16687 16774
intro 16775
s 7954
+ 16777 1
= 16778 5320
imp 16779 89
all 16780
imp 16781 89
+ 5325 7954
= 17 16783
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
imp 16782 16788
imp 16789 89
imp 16790 89
imp 5582 16791
imp 16792 89
imp 16793 89
imp 262 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
= 7 468
imp 16803 89
all 16804
imp 16805 89
* 1 468
+ 16807 5
= 599 16808
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
imp 16806 16813
imp 16814 89
imp 16815 281
imp 5314 16816
all 16817
all 16818
imp 16819 89
imp 16790 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
all 16826
imp 615 281
imp 4970 16828
all 16829
all 16830
imp 16831 89
imp 5658 16832
imp 16833 89
imp 16834 89
all 16835
imp 16836 89
imp 16837 89
all 16838
imp 16839 89
= 810 779
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
imp 776 16845
imp 16846 89
imp 16847 281
imp 770 16848
all 16849
all 16850
imp 16851 89
imp 766 16852
imp 16853 89
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
all 16858
imp 16859 89
all 16860
all 16861
spec 802 5 2765
spec 16862 1 16863
spec 800 386 16864
spec 16840 2143 16865
* 599 777
s 16867
+ 16868 1
= 16869 4976
imp 16870 89
all 16871
imp 16872 89
+ 4981 16867
= 17 16874
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
imp 16873 16879
imp 16880 89
imp 16881 89
imp 5622 16882
imp 16883 89
imp 16884 89
imp 262 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
imp 5005 1552
all 16894
all 16895
* 606 810
s 16897
+ 16898 1
= 16899 5011
imp 16900 89
all 16901
imp 16902 89
+ 5016 16897
= 17 16904
imp 16905 89
all 16906
imp 16907 89
imp 16908 89
imp 16903 16909
imp 16910 89
imp 16911 89
imp 16896 16912
imp 16913 89
imp 16914 89
imp 262 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
all 16921
imp 16922 89
= 127 255
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
imp 253 16928
imp 16929 89
= 282 1317
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
imp 1316 16935
imp 16936 89
imp 15031 16937
imp 4970 16938
all 16939
all 16940
= 127 16874
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
imp 16873 16946
imp 16947 89
imp 16948 89
imp 16941 16949
imp 16950 89
imp 16951 89
imp 16930 16952
imp 16953 89
imp 16954 89
all 16955
imp 16956 89
spec 16921 5 2765
spec 16955 1 2765
= 247 15490
imp 16960 89
all 16961
imp 16962 89
+ 15495 51
= 142 16964
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
imp 16963 16969
imp 16970 89
= 319 876
imp 16972 89
all 16973
imp 16974 89
= 319 1355
imp 16976 89
all 16977
imp 16978 89
* 51 142
s 16980
= 7 16981
imp 16982 89
all 16983
imp 16984 89
* 1 16981
+ 16986 5
= 282 16987
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 16985 16992
imp 16993 89
imp 16994 15486
imp 16979 16995
spec 16818 0 2765
spec 16996 51 16997
spec 323 282 2765
mp 16975 16998 16999
mp 16971 17000 2765
mp 262 2765 17001
= 5 606
imp 17003 89
* 286 282
s 17005
= 955 17006
imp 17007 89
all 17008
imp 17009 89
* 1 17006
+ 17011 953
= 599 17012
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
imp 17010 17017
imp 17018 89
+ 286 1
= 17020 2921
imp 17021 89
all 17022
imp 17023 89
+ 15151 1
= 17025 3128
imp 17026 89
all 17027
imp 17028 89
* 15151 599
s 17030
= 7 17031
imp 17032 89
all 17033
imp 17034 89
* 1 17031
+ 17036 5
= 606 17037
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
imp 17035 17042
imp 17043 89
* 15151 142
s 17045
= 7 17046
imp 17047 89
all 17048
imp 17049 89
* 1 17046
+ 17051 5
= 282 17052
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
imp 17050 17057
imp 17058 89
imp 17044 17059
imp 17029 17060
imp 786 16815
imp 5005 17062
all 17063
spec 17064 6 2765
spec 17061 10440 17065
= 17025 6
imp 17067 89
all 17068
imp 17069 89
imp 8338 17070
spec 190 6 2765
spec 17071 606 17072
mp 1256 17073 2765
mp 17024 17066 17074
* 386 599
s 17076
= 7 17077
imp 17078 89
all 17079
imp 17080 89
* 1 17077
+ 17082 5
= 606 17083
imp 17084 89
all 17085
imp 17086 89
imp 17087 89
imp 17081 17088
imp 17089 89
= 1312 17031
imp 17091 89
all 17092
imp 17093 89
+ 17036 1310
= 606 17095
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
imp 17094 17100
imp 17101 89
imp 17090 17102
imp 9064 17103
* 286 606
s 17105
= 1539 17106
imp 17107 89
all 17108
imp 17109 89
* 1 17106
+ 17111 1537
= 777 17112
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
imp 17110 17117
imp 17118 89
imp 786 17119
imp 2917 17120
all 17121
spec 17122 5 2765
spec 17104 1 17123
mp 1256 17124 2765
all 17064
imp 5044 820
all 17127
all 17128
= 752 3128
imp 17130 89
all 17131
imp 17132 89
imp 711 17090
imp 17133 17134
imp 17129 17135
s 2250
= 184 17137
imp 17138 89
all 17139
imp 17140 89
* 183 810
s 17142
= 7 17143
imp 17144 89
all 17145
imp 17146 89
* 1 17143
+ 17148 5
= 1309 17149
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
imp 17147 17154
imp 17155 89
imp 17156 786
imp 17141 17157
all 17158
all 17159
imp 16815 786
imp 5005 17161
imp 17160 17162
all 17163
* 183 1309
s 17165
= 7 17166
imp 17167 89
all 17168
imp 17169 89
* 1 17166
+ 17171 5
= 1536 17172
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
imp 17170 17177
imp 17178 89
imp 17179 819
imp 598 17180
all 17181
all 17182
imp 615 819
imp 827 17184
imp 17183 17185
all 17186
all 17187
* 183 1536
s 17189
= 7 17190
imp 17191 89
all 17192
imp 17193 89
* 1 17190
+ 17195 5
= 2250 17196
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
imp 17194 17201
imp 17202 89
= 1309 608
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
imp 605 17208
imp 17209 89
imp 17203 17210
imp 598 17211
all 17212
all 17213
= 777 730
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
imp 728 17219
imp 17220 89
imp 17221 17156
imp 827 17222
imp 17214 17223
all 17224
all 17225
all 17226
* 183 2250
s 17228
= 7 17229
imp 17230 89
all 17231
imp 17232 89
* 1 17229
+ 17234 5
= 3107 17235
imp 17236 89
all 17237
imp 17238 89
imp 17239 89
imp 17233 17240
imp 17241 89
imp 17242 615
imp 598 17243
all 17244
all 17245
imp 834 17179
imp 827 17247
imp 17246 17248
all 17249
all 17250
all 17251
all 17252
= 2776 812
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
imp 809 17258
imp 17259 89
imp 17260 615
imp 598 17261
all 17262
all 17263
= 2250 608
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
imp 605 17269
imp 17270 89
imp 834 17271
imp 827 17272
imp 17264 17273
all 17274
all 17275
all 17276
all 17277
all 17278
spec 843 282 2765
spec 17279 142 17280
spec 17253 127 17281
spec 17227 17 17282
spec 17188 1355 17283
spec 17164 5 17284
spec 17136 1 17285
mp 17126 17286 2765
mp 5314 17287 2765
mp 281 17288 2765
mp 16815 17125 17289
mp 17019 17075 17290
intro 17291
= 25 777
imp 17293 89
all 17294
imp 17295 89
imp 2036 8338
imp 136 17297
spec 225 5 2765
spec 17298 606 17299
spec 16347 606 16348
mp 5314 17301 2765
mp 17296 17300 17302
mp 17004 17303 2765
mp 1256 17292 17304
mp 967 2765 17305
intro 17306
* 17 1309
s 17308
+ 17309 1
s 6
* 17311 142
s 17312
= 17310 17313
imp 17314 89
all 17315
imp 17316 89
* 1 17313
+ 17318 17308
= 282 17319
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
imp 17317 17324
imp 17325 89
subst 1647 5 606 2765 4941
* 5048 142
s 17328
= 1312 17329
imp 17330 89
all 17331
imp 17332 89
* 1 17329
+ 17334 1310
= 282 17335
imp 17336 89
all 17337
imp 17338 89
imp 17339 89
imp 17333 17340
imp 17341 89
* 2921 127
s 17343
= 7 17344
imp 17345 89
all 17346
imp 17347 89
* 1 17344
+ 17349 5
= 142 17350
imp 17351 89
all 17352
imp 17353 89
imp 17354 89
imp 17348 17355
imp 17356 89
= 9354 17344
imp 17358 89
all 17359
imp 17360 89
+ 17349 606
= 142 17362
imp 17363 89
all 17364
imp 17365 89
imp 17366 89
imp 17361 17367
imp 17368 89
+ 2921 1
* 3128 142
s 17371
= 17370 17372
imp 17373 89
all 17374
imp 17375 89
* 1 17372
+ 17377 777
= 282 17378
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
imp 17376 17383
imp 17384 89
= 7 17372
imp 17386 89
all 17387
imp 17388 89
+ 17377 5
= 282 17390
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
imp 17389 17395
imp 17396 89
imp 17397 9386
imp 17385 17398
* 3273 282
s 17400
= 184 17401
imp 17402 89
all 17403
imp 17404 89
* 1 17401
+ 17406 17
= 599 17407
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
imp 17405 17412
imp 17413 89
= 7 17401
imp 17415 89
all 17416
imp 17417 89
+ 17406 5
= 599 17419
imp 17420 89
all 17421
imp 17422 89
imp 17423 89
imp 17418 17424
imp 17425 89
imp 17426 119
imp 17414 17427
all 17428
= 184 17077
imp 17430 89
all 17431
imp 17432 89
+ 17082 17
= 606 17434
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
imp 17433 17439
imp 17440 89
imp 17090 119
imp 17441 17442
all 17443
all 17444
= 777 549
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
imp 547 17450
imp 17451 89
= 777 704
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
imp 703 17457
imp 17458 89
imp 17459 119
imp 17452 17460
all 17461
all 17462
all 17463
spec 717 127 2765
spec 17464 17 17465
spec 17445 606 17466
spec 17429 599 17467
spec 17399 1 17468
* 2921 282
s 17470
= 9354 17471
imp 17472 89
all 17473
imp 17474 89
* 1 17471
+ 17476 606
= 599 17477
imp 17478 89
all 17479
imp 17480 89
imp 17481 89
imp 17475 17482
imp 17483 89
= 17370 2921
imp 17485 89
all 17486
imp 17487 89
+ 3128 1
= 17489 3128
imp 17490 89
all 17491
imp 17492 89
* 3128 599
s 17494
= 7 17495
imp 17496 89
all 17497
imp 17498 89
* 1 17495
+ 17500 5
= 606 17501
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
imp 17499 17506
imp 17507 89
imp 17508 17397
imp 17493 17509
spec 17064 606 2765
spec 17510 599 17511
spec 107 1355 2765
mp 17488 17512 17513
mp 17484 17514 2765
mp 17369 17469 17515
= 184 512
imp 17517 89
all 17518
imp 17519 89
* 1 512
+ 17521 17
= 282 17522
imp 17523 89
all 17524
imp 17525 89
imp 17526 89
imp 17520 17527
imp 17528 89
subst 17529 5 606 2765 2765
mp 17357 17516 17530
subst 17342 599 1 17531 2765
subst 17326 606 5 17327 17532
mp 967 2765 17533
intro 17534
mp 17004 17307 17535
intro 17536
dne 17537
intro 17538
intro 17539
gen 17540
gen 17541
mp 5582 2765 17542
mp 16790 17543 2765
intro 17544
mp 16793 17002 17545
intro 17546
mp 16796 16959 17547
intro 17548
mp 16957 16958 17549
intro 17550
intro 17551
mp 16819 2765 2765
intro 17553
intro 17554
mp 16821 2765 17555
intro 17556
dne 17557
mp 16819 17552 17558
intro 17559
mp 16790 2765 2765
intro 17561
intro 17562
mp 16821 2765 17563
intro 17564
dne 17565
mp 16790 17560 17566
intro 17567
mp 16822 17568 2765
mp 16923 2765 17569
intro 17570
gen 17571
mp 16824 2765 17572
intro 17573
dne 17574
mp 16893 2765 17575
intro 17576
gen 17577
mp 16827 16866 17578
intro 17579
dne 17580
intro 17581
mp 766 2765 2765
intro 17583
intro 17584
mp 865 2765 17585
intro 17586
dne 17587
mp 766 17582 17588
intro 17589
mp 863 2765 2765
intro 17591
intro 17592
mp 865 2765 17593
intro 17594
dne 17595
mp 863 17590 17596
intro 17597
mp 866 2765 2765
intro 17599
intro 17600
mp 868 2765 17601
intro 17602
dne 17603
mp 866 17598 17604
intro 17605
mp 868 2765 15437
intro 17607
dne 17608
mp 262 17606 17609
intro 17610
mp 869 17611 2765
mp 16802 2765 17612
intro 17613
gen 17614
mp 871 2765 17615
intro 17616
dne 17617
mp 5579 2765 17618
intro 17619
gen 17620
mp 874 2765 17621
intro 17622
dne 17623
intro 17624
gen 17625
gen 17626
gen 17627
mp 918 16776 17628
intro 17629
* 386 606
s 17631
= 7 17632
imp 17633 89
all 17634
imp 17635 89
* 1 17632
+ 17637 5
= 777 17638
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
imp 17636 17643
imp 17644 89
imp 17645 89
all 17646
imp 819 89
all 17648
imp 17649 89
= 1309 274
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
imp 272 17655
imp 17656 89
imp 17657 89
all 17658
imp 17659 89
all 17660
spec 423 599 2765
spec 17661 282 17662
spec 17650 5 17663
= 184 17632
imp 17665 89
all 17666
imp 17667 89
+ 17637 17
= 777 17669
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
imp 17668 17674
imp 17675 89
* 648 777
s 17677
= 7 17678
imp 17679 89
all 17680
imp 17681 89
* 1 17678
+ 17683 5
= 810 17684
imp 17685 89
all 17686
imp 17687 89
imp 17688 89
imp 17682 17689
imp 17690 89
* 648 599
s 17692
= 184 17693
imp 17694 89
all 17695
imp 17696 89
* 1 17693
+ 17698 17
= 606 17699
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
imp 17697 17704
imp 17705 89
= 7 17693
imp 17707 89
all 17708
imp 17709 89
+ 17698 5
= 606 17711
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
imp 17710 17716
imp 17717 89
imp 17718 119
imp 17706 17719
* 650 606
s 17721
= 184 17722
imp 17723 89
all 17724
imp 17725 89
* 1 17722
+ 17727 17
= 777 17728
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 17726 17733
imp 17734 89
= 7 17722
imp 17736 89
all 17737
imp 17738 89
+ 17727 5
= 777 17740
imp 17741 89
all 17742
imp 17743 89
imp 17744 89
imp 17739 17745
imp 17746 89
imp 17747 119
imp 17735 17748
all 17749
* 386 777
s 17751
= 184 17752
imp 17753 89
all 17754
imp 17755 89
* 1 17752
+ 17757 17
= 810 17758
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
imp 17756 17763
imp 17764 89
= 7 17752
imp 17766 89
all 17767
imp 17768 89
+ 17757 5
= 810 17770
imp 17771 89
all 17772
imp 17773 89
imp 17774 89
imp 17769 17775
imp 17776 89
imp 17777 119
imp 17765 17778
all 17779
all 17780
= 1309 549
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
imp 547 17786
imp 17787 89
= 1309 704
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
imp 703 17793
imp 17794 89
imp 17795 119
imp 17788 17796
all 17797
all 17798
all 17799
spec 717 282 2765
spec 17800 142 17801
spec 17781 17 17802
spec 17750 1 17803
spec 17720 5 17804
= 752 142
imp 17806 89
all 17807
imp 17808 89
= 649 282
imp 17810 89
all 17811
imp 17812 89
imp 17691 17718
imp 17813 17814
imp 770 17157
all 17816
spec 17817 17 2765
spec 17815 1 17818
mp 17809 17819 2765
mp 17645 17820 2765
mp 15150 17805 17821
mp 15325 17822 2765
subst 17691 1 5 17823 2765
mp 17676 2765 17824
intro 17825
gen 17826
mp 17647 17664 17827
intro 17828
dne 17829
intro 17830
intro 17831
intro 17832
gen 17833
gen 17834
gen 17835
gen 17836
gen 17837
gen 17838
gen 17839
mp 844 17630 17840
intro 17841
imp 451 371
imp 332 17843
all 17844
+ 282 17
+ 17846 1
= 17847 5
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
imp 17845 17852
imp 17853 89
imp 17854 89
imp 332 17855
imp 17856 89
imp 17857 89
all 17858
+ 599 127
+ 17860 1
= 17861 5
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
imp 374 17866
imp 17867 89
imp 17868 89
imp 332 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
spec 384 128 2765
spec 17874 5 17875
imp 819 281
imp 952 17877
all 17878
all 17879
imp 17880 89
imp 1173 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
imp 786 737
imp 770 17890
all 17891
all 17892
imp 17893 89
all 17894
imp 12457 371
imp 332 17896
all 17897
imp 819 737
imp 952 17899
all 17900
all 17901
imp 17902 89
all 17903
imp 17904 89
imp 9254 17905
imp 17898 17906
imp 332 17907
imp 17156 737
imp 598 17909
all 17910
all 17911
imp 17912 89
all 17913
imp 17914 89
imp 12544 17915
imp 374 17916
imp 332 17917
all 17918
= 1536 608
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
imp 605 17924
imp 17925 89
imp 17926 737
imp 598 17927
all 17928
all 17929
imp 17930 89
all 17931
imp 17932 89
imp 15196 17933
imp 374 17934
imp 332 17935
all 17936
all 17937
spec 750 142 2765
spec 17938 127 17939
spec 17919 17 17940
spec 17908 1 17941
mp 332 17942 2765
mp 17845 17943 2765
= 1403 17846
imp 17945 89
all 17946
imp 17947 89
= 1528 17860
imp 17949 89
all 17950
imp 17951 89
imp 17865 9254
imp 17952 17953
imp 123 12544
imp 12508 17955
all 17956
spec 140 142 2765
spec 17957 10805 17958
spec 17954 1 17959
= 10805 10805
spec 17946 5 2765
refl 10805
law 17963
mp 17961 17962 17964
intro 17965
mp 17948 17960 17966
mp 17851 17967 2765
mp 11030 17944 17968
imp 17156 281
imp 1256 17970
all 17971
all 17972
imp 17973 89
imp 2647 17974
imp 17975 89
imp 17976 89
all 17977
imp 17978 89
imp 17979 89
all 17980
imp 17981 89
s 16375
= 649 17983
imp 17984 89
all 17985
imp 17986 89
* 1 17983
+ 17988 142
= 5 17989
imp 17990 89
all 17991
imp 17992 89
imp 17993 89
imp 17987 17994
imp 17995 89
= 142 16808
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
imp 16806 18001
imp 18002 89
= 127 16808
imp 18004 89
all 18005
imp 18006 89
imp 18007 89
imp 16806 18008
imp 18009 89
imp 18003 18010
imp 952 18011
all 18012
all 18013
imp 18014 89
imp 17996 18015
imp 18016 89
imp 18017 89
all 18018
imp 12457 503
imp 332 18020
all 18021
imp 9258 584
imp 332 18023
all 18024
* 876 142
s 18026
= 184 18027
imp 18028 89
all 18029
imp 18030 89
* 1 18027
+ 18032 17
= 5 18033
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
imp 18031 18038
imp 18039 89
= 282 608
imp 18041 89
all 18042
imp 18043 89
imp 18044 89
imp 605 18045
imp 18046 89
imp 18047 622
imp 1256 18048
all 18049
all 18050
imp 18051 89
imp 18040 18052
imp 18053 89
imp 18054 89
all 18055
imp 18056 89
imp 367 18057
imp 18025 18058
imp 580 18059
imp 367 455
imp 332 18061
all 18062
= 5 15318
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
imp 15317 18068
imp 18069 89
= 599 779
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
imp 776 18075
imp 18076 89
= 127 779
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
imp 776 18082
imp 18083 89
imp 18077 18084
imp 598 18085
all 18086
all 18087
imp 18088 89
imp 18070 18089
imp 18090 89
imp 18091 89
all 18092
imp 18093 89
imp 451 18094
imp 18063 18095
imp 447 18096
all 18097
spec 638 1 2765
spec 637 5 18099
spec 18098 127 18100
spec 18060 17 18101
mp 328 18102 2765
mp 18022 18103 2765
= 17861 17
imp 18105 89
all 18106
imp 18107 89
= 128 17860
imp 18109 89
all 18110
imp 18111 89
+ 606 142
= 143 18113
imp 18114 89
all 18115
imp 18116 89
+ 18113 1
= 18118 5
imp 18119 89
all 18120
imp 18121 89
imp 18122 722
imp 18117 18123
spec 12144 17846 12145
spec 18124 5 18125
+ 17 282
= 18127 17846
spec 18110 282 2765
spec 5222 282 5223
mp 18128 18129 18130
intro 18131
mp 18112 18126 18132
mp 18108 18133 2765
mp 132 18104 18134
imp 17179 281
imp 1351 18136
all 18137
all 18138
imp 18139 89
imp 3975 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
spec 18146 1 2765
imp 819 18010
imp 952 18150
all 18151
all 18152
imp 18153 89
imp 17996 18154
imp 18155 89
spec 17977 17 2765
mp 17996 2765 2765
= 282 17083
imp 18159 89
all 18160
imp 18161 89
imp 18162 89
imp 17081 18163
imp 18164 89
= 142 17083
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
imp 17081 18170
imp 18171 89
imp 18165 18172
imp 9039 18173
= 282 779
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
imp 776 18179
imp 18180 89
imp 18077 18181
imp 1351 18182
all 18183
spec 18184 5 2765
spec 18174 1 18185
mp 952 18186 2765
* 386 810
s 18188
= 7 18189
imp 18190 89
all 18191
imp 18192 89
* 1 18189
+ 18194 5
= 1309 18195
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
imp 18193 18200
imp 18201 89
imp 18202 18165
imp 9039 18203
imp 17179 18077
imp 1351 18205
all 18206
spec 18207 5 2765
spec 18204 1 18208
mp 952 18209 2765
mp 819 18210 2765
mp 18003 18187 18211
intro 18212
intro 18213
gen 18214
gen 18215
mp 18153 18158 18216
intro 18217
mp 18156 18157 18218
intro 18219
mp 17979 18149 18220
intro 18221
intro 18222
mp 18014 2765 2765
intro 18224
intro 18225
mp 18016 2765 18226
intro 18227
dne 18228
mp 18014 18223 18229
intro 18230
intro 18158
intro 18232
mp 18016 2765 18233
intro 18234
dne 18235
mp 17996 18231 18236
intro 18237
mp 18017 18238 2765
mp 18148 2765 18239
intro 18240
gen 18241
mp 18019 18135 18242
intro 18243
dne 18244
mp 17982 2765 18245
intro 18246
gen 18247
mp 17895 17969 18248
intro 18249
dne 18250
intro 18251
mp 17851 2765 2765
intro 18253
intro 18254
mp 17853 2765 18255
intro 18256
dne 18257
mp 17851 18252 18258
intro 18259
mp 17845 2765 2765
intro 18261
intro 18262
mp 17853 2765 18263
intro 18264
dne 18265
mp 17845 18260 18266
intro 18267
mp 17854 2765 2765
intro 18269
intro 18270
mp 17856 2765 18271
intro 18272
dne 18273
mp 17854 18268 18274
intro 18275
mp 332 2765 2765
intro 18277
intro 18278
mp 17856 2765 18279
intro 18280
dne 18281
mp 332 18276 18282
intro 18283
mp 17857 18284 2765
mp 17889 2765 18285
intro 18286
gen 18287
mp 17859 17876 18288
intro 18289
dne 18290
gen 18291
gen 18292
gen 18293
gen 18294
mp 803 17842 18295
intro 18296
imp 786 18010
imp 2077 18298
all 18299
all 18300
imp 18301 89
all 18302
imp 18303 89
imp 367 18304
all 18305
spec 18305 5 2765
mp 8203 18307 8229
intro 18308
= 184 648
imp 18310 89
all 18311
imp 18312 89
imp 18313 18298
all 18314
all 18315
imp 18316 89
all 18317
imp 18318 89
imp 510 18319
imp 18305 18320
all 18321
= 2 17
imp 18323 89
all 18324
imp 18325 89
imp 266 738
all 18327
all 18328
imp 18329 89
all 18330
imp 18331 89
imp 18326 18332
ind 18305
= 0 274
imp 18335 89
all 18336
imp 18337 89
imp 18338 89
imp 272 18339
imp 18340 89
imp 16815 18341
imp 266 18342
all 18343
all 18344
spec 18330 0 2765
= 184 17
imp 18347 89
all 18348
imp 18349 89
spec 196 5 2765
= 752 0
imp 18352 89
all 18353
imp 18354 89
imp 112 8338
imp 18355 18356
spec 15205 0 15206
spec 18357 5 18358
mp 266 18359 2765
spec 112 5 2765
mp 18326 18360 18361
mp 18350 18351 18362
intro 18363
dne 18364
intro 18365
intro 18366
gen 18367
gen 18368
mp 18345 18346 18369
intro 18370
intro 18371
mp 18333 18334 18372
mp 367 2765 2765
= 184 650
imp 18375 89
all 18376
imp 18377 89
imp 819 622
imp 18378 18379
all 18380
all 18381
imp 18382 89
all 18383
imp 18384 89
imp 17090 89
all 18386
imp 786 89
all 18388
imp 18389 89
= 810 274
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
imp 272 18395
imp 18396 89
imp 18397 89
all 18398
imp 18399 89
all 18400
spec 423 282 2765
spec 18401 142 18402
spec 18390 5 18403
imp 17156 18084
imp 880 18405
all 18406
all 18407
imp 18408 89
all 18409
imp 18410 89
s 4348
= 184 18412
imp 18413 89
all 18414
imp 18415 89
* 1 18412
+ 18417 17
= 5 18418
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
imp 18416 18423
imp 18424 89
imp 18181 18084
imp 770 18426
all 18427
all 18428
imp 18429 89
imp 18425 18430
imp 18431 89
imp 18432 89
all 18433
imp 12457 2128
imp 332 18435
all 18436
s 4355
= 184 18438
imp 18439 89
all 18440
imp 18441 89
* 1 18438
+ 18443 17
= 5 18444
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
imp 18442 18449
imp 18450 89
= 599 812
imp 18452 89
all 18453
imp 18454 89
imp 18455 89
imp 809 18456
imp 18457 89
= 127 812
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
imp 809 18463
imp 18464 89
imp 18458 18465
imp 952 18466
all 18467
all 18468
imp 18469 89
imp 18451 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 12457 18475
imp 18437 18476
imp 8392 18477
imp 367 4086
imp 332 18479
all 18480
= 5 17669
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
imp 17668 18486
imp 18487 89
= 606 17149
imp 18489 89
all 18490
imp 18491 89
imp 18492 89
imp 17147 18493
imp 18494 89
= 127 17149
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
imp 17147 18500
imp 18501 89
imp 18495 18502
imp 598 18503
all 18504
all 18505
imp 18506 89
imp 18488 18507
imp 18508 89
imp 18509 89
all 18510
imp 18511 89
imp 9258 18512
imp 18481 18513
imp 8421 18514
all 18515
= 777 608
imp 18517 89
all 18518
imp 18519 89
imp 18520 89
imp 605 18521
imp 18522 89
imp 18523 622
imp 598 18524
all 18525
all 18526
imp 18527 89
imp 594 18528
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
imp 367 18533
imp 587 18534
imp 580 18535
all 18536
all 18537
spec 638 5 2765
spec 18538 127 18539
spec 18516 17 18540
spec 18478 1 18541
mp 447 18542 2765
= 8 606
imp 18544 89
all 18545
imp 18546 89
imp 18547 2128
imp 332 18548
spec 18549 1 2765
mp 332 18550 2765
= 143 599
imp 18552 89
all 18553
imp 18554 89
imp 11030 123
imp 8309 18556
spec 140 1 2765
spec 139 127 18558
spec 18557 282 18559
mp 451 18560 2765
mp 18555 18561 2765
mp 9258 18551 18562
intro 18563
intro 18564
gen 18565
mp 458 18543 18566
= 2243 142
imp 18568 89
all 18569
imp 18570 89
imp 15196 123
imp 17296 18572
spec 139 599 18558
spec 18573 127 18574
* 648 606
s 18576
= 7 18577
imp 18578 89
all 18579
imp 18580 89
* 1 18577
+ 18582 5
= 777 18583
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
imp 18581 18588
imp 18589 89
= 8 777
imp 18591 89
all 18592
imp 18593 89
imp 18590 18594
= 8 810
imp 18596 89
all 18597
imp 18598 89
imp 819 18599
all 18600
= 8 1309
imp 18602 89
all 18603
imp 18604 89
imp 17657 18605
all 18606
all 18607
spec 643 599 2765
spec 18608 282 18609
spec 18601 17 18610
spec 18595 1 18611
mp 17090 18612 2765
mp 18547 18575 18613
mp 18571 18614 2765
mp 451 18567 18615
imp 17179 18465
imp 2515 18617
all 18618
all 18619
imp 18620 89
all 18621
imp 18622 89
spec 18621 1 2765
= 5 282
imp 18625 89
= 752 606
imp 18627 89
all 18628
imp 18629 89
= 599 17770
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
imp 17769 18635
imp 18636 89
= 142 17770
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
imp 17769 18642
imp 18643 89
imp 18637 18644
imp 18630 18645
= 282 17149
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
imp 17147 18651
imp 18652 89
imp 18495 18653
imp 1256 18654
all 18655
spec 18656 5 2765
spec 18646 1 18657
mp 770 18658 2765
* 386 1309
s 18660
= 7 18661
imp 18662 89
all 18663
imp 18664 89
* 1 18661
+ 18666 5
= 1536 18667
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
imp 18665 18672
imp 18673 89
imp 18674 18637
imp 18630 18675
imp 17203 18495
imp 1256 18677
all 18678
spec 18679 5 2765
spec 18676 1 18680
mp 770 18681 2765
mp 17156 18682 2765
mp 18181 18659 18683
intro 18684
spec 17298 282 17299
spec 16347 282 16348
mp 880 18687 2765
mp 8314 18686 18688
mp 18626 18689 2765
mp 770 18685 18690
mp 18084 2765 18691
intro 18692
* 6 777
s 18694
= 184 18695
imp 18696 89
all 18697
imp 18698 89
* 1 18695
+ 18700 17
= 142 18701
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
imp 18699 18706
imp 18707 89
subst 1647 5 282 2765 4941
* 876 810
s 18710
= 7 18711
imp 18712 89
all 18713
imp 18714 89
* 1 18711
+ 18716 5
= 1309 18717
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
imp 18715 18722
imp 18723 89
* 1355 777
s 18725
= 7 18726
imp 18727 89
all 18728
imp 18729 89
* 1 18726
+ 18731 5
= 142 18732
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
imp 18730 18737
imp 18738 89
= 649 18711
imp 18740 89
all 18741
imp 18742 89
+ 18716 142
= 1309 18744
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
imp 18743 18749
imp 18750 89
* 1355 1309
s 18752
= 2635 18753
imp 18754 89
all 18755
imp 18756 89
* 1 18753
+ 18758 282
= 1536 18759
imp 18760 89
all 18761
imp 18762 89
imp 18763 89
imp 18757 18764
imp 18765 89
= 7 18753
imp 18767 89
all 18768
imp 18769 89
+ 18758 5
= 1536 18771
imp 18772 89
all 18773
imp 18774 89
imp 18775 89
imp 18770 18776
imp 18777 89
imp 18778 11051
imp 18766 18779
* 2921 1536
s 18781
= 184 18782
imp 18783 89
all 18784
imp 18785 89
* 1 18782
+ 18787 17
= 2250 18788
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
imp 18786 18793
imp 18794 89
= 7 18782
imp 18796 89
all 18797
imp 18798 89
+ 18787 5
= 2250 18800
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
imp 18799 18805
imp 18806 89
imp 18807 119
imp 18795 18808
all 18809
* 386 2250
s 18811
= 184 18812
imp 18813 89
all 18814
imp 18815 89
* 1 18812
+ 18817 17
= 3107 18818
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
imp 18816 18823
imp 18824 89
= 7 18812
imp 18826 89
all 18827
imp 18828 89
+ 18817 5
= 3107 18830
imp 18831 89
all 18832
imp 18833 89
imp 18834 89
imp 18829 18835
imp 18836 89
imp 18837 119
imp 18825 18838
all 18839
all 18840
= 2776 549
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
imp 547 18846
imp 18847 89
= 2776 704
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
imp 703 18853
imp 18854 89
imp 18855 119
imp 18848 18856
all 18857
all 18858
all 18859
spec 717 810 2765
spec 18860 777 18861
spec 18841 282 18862
spec 18810 127 18863
spec 18780 1 18864
mp 18751 18865 2765
mp 18724 18866 2765
subst 18739 127 1 18867 2765
intro 18868
* 6 1309
s 18870
= 184 18871
imp 18872 89
all 18873
imp 18874 89
* 1 18871
+ 18876 17
= 1536 18877
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
imp 18875 18882
imp 18883 89
refl 282
law 18885
subst 3846 282 5 18709 18886
subst 18884 5 282 18887 2765
mp 18724 18869 18888
subst 18708 282 5 18709 18889
mp 18084 2765 18890
intro 18891
mp 18626 18693 18892
intro 18893
dne 18894
intro 18895
intro 18896
gen 18897
gen 18898
mp 18408 18624 18899
intro 18900
intro 18901
mp 18429 2765 2765
intro 18903
intro 18904
mp 18431 2765 18905
intro 18906
dne 18907
mp 18429 18902 18908
intro 18909
mp 18425 2765 2765
intro 18911
intro 18912
mp 18431 2765 18913
intro 18914
dne 18915
mp 18425 18910 18916
intro 18917
mp 18432 18918 2765
mp 18623 2765 18919
intro 18920
gen 18921
mp 18434 18616 18922
intro 18923
dne 18924
mp 18411 2765 18925
intro 18926
gen 18927
mp 18387 18404 18928
intro 18929
dne 18930
mp 18385 2765 18931
intro 18932
gen 18933
mp 18303 18374 18934
intro 18935
dne 18936
intro 18937
= 25 183
imp 18939 89
all 18940
imp 18941 89
imp 201 123
imp 18942 18943
spec 139 208 18558
spec 18944 17 18945
spec 117 1 2765
mp 117 18946 18947
mp 510 18948 2765
mp 367 18938 18949
intro 18950
intro 18951
gen 18952
mp 18322 18373 18953
mp 18306 18309 18954
intro 18955
intro 18956
intro 18957
gen 18958
gen 18959
gen 18960
gen 18961
mp 751 18297 18962
intro 18963
+ 557 5
= 18965 282
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
imp 703 18970
imp 18971 89
+ 557 17
= 18973 282
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
imp 547 18978
imp 18979 89
= 752 18412
imp 18981 89
all 18982
imp 18983 89
* 18412 1
+ 18985 127
= 18986 599
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
imp 18984 18991
imp 18992 89
= 7 18412
imp 18994 89
all 18995
imp 18996 89
+ 18985 5
= 18998 599
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
imp 18997 19003
imp 19004 89
imp 19005 2035
imp 18993 19006
* 18438 1
+ 19008 17
= 19009 606
imp 19010 89
all 19011
imp 19012 89
imp 19013 89
imp 18442 19014
imp 19015 89
= 7 18438
imp 19017 89
all 19018
imp 19019 89
+ 19008 5
= 19021 606
imp 19022 89
all 19023
imp 19024 89
imp 19025 89
imp 19020 19026
imp 19027 89
imp 19028 119
imp 19016 19029
all 19030
= 674 777
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
imp 673 19036
imp 19037 89
= 392 777
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
imp 390 19043
imp 19044 89
imp 19045 119
imp 19038 19046
all 19047
all 19048
spec 693 142 2765
spec 19049 267 19050
spec 19031 5 19051
spec 19007 1 19052
+ 18417 5
= 599 19054
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
imp 18997 19059
imp 19060 89
imp 19061 19005
* 601 1
+ 19063 5
= 19064 606
imp 19065 89
all 19066
imp 19067 89
imp 19068 89
imp 605 19069
imp 19070 89
imp 615 19071
all 19072
= 777 274
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
imp 272 19078
imp 19079 89
= 406 777
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
imp 272 19085
imp 19086 89
imp 19080 19087
all 19088
all 19089
spec 698 142 2765
spec 19090 127 19091
spec 19073 17 19092
spec 19062 5 19093
mp 556 19094 2765
mp 18980 19053 19095
spec 19062 1 19093
mp 711 19097 2765
mp 18972 19096 19098
intro 19099
intro 19100
gen 19101
gen 19102
gen 19103
gen 19104
gen 19105
mp 718 18964 19106
intro 19107
mp 272 2765 2765
intro 19109
intro 19110
mp 280 2765 19111
intro 19112
dne 19113
mp 272 2765 19114
mp 278 2765 2765
intro 19116
intro 19117
mp 280 2765 19118
intro 19119
dne 19120
spec 18975 1 2765
* 515 5
+ 19123 17
= 19124 1
subst 8799 142 274 2765 9389
= 19124 42
= 557 548
spec 66 268 2765
spec 19128 1 19129
refl 406
law 19131
subst 19127 405 273 19130 19132
subst 19125 274 142 19126 19133
mp 407 19122 19134
intro 19135
mp 18977 2765 19136
intro 19137
gen 19138
mp 277 19121 19139
intro 19140
dne 19141
mp 410 19115 19142
intro 19143
intro 19144
gen 19145
gen 19146
gen 19147
gen 19148
mp 699 19108 19149
intro 19150
imp 660 89
all 19152
+ 655 17
= 656 19154
= 9376 5221
= 142 127
imp 19156 19157
spec 9381 17 9382
spec 19158 655 19159
+ 15008 142
= 19161 1
* 650 1
+ 19163 127
+ 15008 127
= 19164 19165
= 752 650
imp 19167 89
all 19168
imp 19169 89
= 649 876
imp 19171 89
all 19172
imp 19173 89
+ 972 127
= 19175 599
+ 19163 142
= 19177 599
imp 19178 219
imp 19176 19179
imp 19174 19180
= 2635 1355
imp 19182 89
all 19183
imp 19184 89
+ 1260 142
= 19186 606
* 876 1
+ 19188 282
= 19189 606
imp 19190 219
imp 19187 19191
imp 19185 19192
all 19193
= 3127 2921
imp 19195 89
all 19196
imp 19197 89
+ 1356 282
= 19199 777
* 1355 1
+ 19201 17
= 19202 777
imp 19203 219
imp 19200 19204
imp 19198 19205
all 19206
all 19207
= 649 3128
imp 19209 89
all 19210
imp 19211 89
+ 2922 127
= 19213 810
* 2921 1
+ 19215 17
= 19216 810
imp 19217 219
imp 19214 19218
imp 19212 19219
all 19220
all 19221
all 19222
all 9310
spec 668 282 2765
spec 19224 142 19225
spec 19223 17 19226
spec 19208 127 19227
spec 19194 1 19228
spec 19181 5 19229
mp 19170 19230 2765
mp 660 19231 2765
mp 657 19232 2765
mp 123 12058 19233
= 2635 876
imp 19235 89
all 19236
imp 19237 89
= 19161 599
= 19164 599
imp 19240 367
imp 19239 19241
imp 19238 19242
= 3127 1355
imp 19244 89
all 19245
imp 19246 89
+ 1260 282
= 19248 606
+ 19188 142
= 19250 606
imp 19251 219
imp 19249 19252
imp 19247 19253
all 19254
= 9354 2921
imp 19256 89
all 19257
imp 19258 89
+ 1356 599
= 19260 777
imp 19261 19204
imp 19259 19262
all 19263
all 19264
spec 19223 127 19226
spec 19265 17 19266
spec 19255 5 19267
spec 19243 1 19268
mp 654 19269 2765
mp 657 19270 2765
mp 660 19271 2765
mp 219 19234 19272
subst 1647 5 1 19273 4941
subst 3826 1 5 19274 3920
refl 19154
law 19276
subst 19166 5 1 19275 19277
= 1 19175
refl 659
law 19280
subst 19279 659 282 2765 19281
subst 2910 659 19154 19278 19282
subst 19162 282 19154 19283 2765
mp 19155 19160 19284
mp 14900 2765 19285
intro 19286
gen 19287
mp 19153 2765 19288
intro 19289
dne 19290
mp 37 2765 19291
intro 19292
gen 19293
mp 677 2765 19294
intro 19295
dne 19296
intro 19297
mp 685 2765 2765
intro 19299
intro 19300
mp 687 2765 19301
intro 19302
dne 19303
mp 685 19298 19304
intro 19305
mp 390 2765 2765
intro 19307
intro 19308
mp 687 2765 19309
intro 19310
dne 19311
mp 390 19306 19312
intro 19313
mp 688 19314 2765
intro 19315
mp 678 2765 2765
intro 19317
intro 19318
mp 680 2765 19319
intro 19320
dne 19321
mp 678 19316 19322
intro 19323
intro 11472
intro 19325
mp 680 2765 19326
intro 19327
dne 19328
mp 673 19324 19329
intro 19330
mp 681 19331 2765
intro 19332
intro 19333
gen 19334
gen 19335
gen 19336
gen 19337
mp 694 19151 19338
intro 19339
s 19161
+ 19341 1
= 19342 19161
imp 19343 89
all 19344
imp 19345 89
spec 196 656 2765
+ 19175 1
= 19348 19161
imp 19349 89
all 19350
imp 19351 89
= 19342 19175
imp 19353 89
all 19354
imp 19355 89
+ 15363 282
s 19357
+ 19358 1
+ 16653 142
= 19359 19360
imp 19361 89
all 19362
imp 19363 89
+ 19360 1
= 19365 5
imp 19366 89
all 19367
imp 19368 89
= 19359 5
imp 19370 89
all 19371
imp 19372 89
imp 19369 19373
imp 19364 19374
* 1355 142
+ 19376 599
s 19377
+ 19378 1
= 19379 17
imp 19380 89
all 19381
imp 19382 89
= 19379 5
imp 19384 89
all 19385
imp 19386 89
imp 123 19387
imp 19383 19388
all 19389
s 656
spec 140 19391 2765
spec 19390 659 19392
spec 19375 656 19393
+ 15008 650
+ 19395 1
= 19396 19175
imp 19397 89
all 19398
imp 19399 89
= 19342 19395
imp 19401 89
all 19402
imp 19403 89
+ 15363 876
= 19359 19405
imp 19406 89
all 19407
imp 19408 89
+ 19405 1
= 19410 5
imp 19411 89
all 19412
imp 19413 89
imp 19414 19373
imp 19409 19415
+ 655 648
spec 19390 19417 19392
spec 19416 659 19418
+ 15008 648
+ 19420 1
= 19421 19395
imp 19422 89
all 19423
imp 19424 89
= 19342 19420
imp 19426 89
all 19427
imp 19428 89
+ 15363 650
= 19359 19430
imp 19431 89
all 19432
imp 19433 89
+ 19430 1
= 19435 5
imp 19436 89
all 19437
imp 19438 89
imp 19439 19373
imp 19434 19440
+ 655 386
spec 19390 19442 19392
spec 19441 19417 19443
= 19391 19442
= 19341 1
imp 19446 19373
spec 125 19391 2765
spec 19447 19442 19448
= 1 19420
addS 655 127
law 19451
refl 19442
law 19453
subst 19450 19442 19391 19452 19454
mp 19445 19449 19455
mp 19429 19444 19456
+ 15008 1
= 19458 15008
imp 19459 89
all 19460
imp 19461 89
+ 15363 1
= 19463 15363
imp 19464 89
all 19465
imp 19466 89
+ 15363 5
= 19435 19468
imp 19469 89
all 19470
imp 19471 89
imp 9445 19472
imp 19467 19473
+ 19376 1
= 19475 19376
imp 19476 89
all 19477
imp 19478 89
+ 19376 17
+ 19480 1
+ 19376 5
= 19481 19482
imp 19483 89
all 19484
imp 19485 89
imp 123 19486
imp 19479 19487
all 19488
+ 17470 1
= 19490 127
imp 19491 89
all 19492
imp 19493 89
+ 17470 17
+ 19495 1
= 19496 150
imp 19497 89
all 19498
imp 19499 89
imp 123 19500
imp 19494 19501
all 19502
all 19503
spec 159 655 2765
spec 19504 655 19505
spec 19489 386 19506
spec 19474 648 19507
spec 107 655 2765
mp 19462 19508 19509
mp 654 19510 2765
mp 19425 19457 19511
mp 19404 19419 19512
+ 972 1
= 19514 19175
imp 19515 89
all 19516
imp 19517 89
= 19396 972
imp 19519 89
all 19520
imp 19521 89
= 19410 16653
imp 19523 89
all 19524
imp 19525 89
= 16654 5
imp 19527 89
all 19528
imp 19529 89
imp 19530 19414
imp 19526 19531
+ 19376 1355
+ 19533 1
= 19534 17
imp 19535 89
all 19536
imp 19537 89
= 19534 5
imp 19539 89
all 19540
imp 19541 89
imp 123 19542
imp 19538 19543
all 19544
spec 140 19417 2765
spec 19545 658 19546
spec 19532 659 19547
* 650 183
+ 19549 1
= 19550 972
imp 19551 89
all 19552
imp 19553 89
= 19396 19549
imp 19555 89
all 19556
imp 19557 89
* 876 386
= 19410 19559
imp 19560 89
all 19561
imp 19562 89
+ 19559 1
= 19564 5
imp 19565 89
all 19566
imp 19567 89
imp 19568 19414
imp 19563 19569
* 648 6
spec 19545 19571 19546
spec 19570 658 19572
= 19417 19571
= 19395 1
imp 19575 19414
spec 125 19417 2765
spec 19576 19571 19577
= 1 19549
mulS 648 5
law 19580
refl 19571
law 19582
subst 19579 19571 19417 19581 19583
mp 19574 19578 19584
mp 19558 19573 19585
= 19564 1260
imp 19587 89
all 19588
imp 19589 89
imp 8338 19590
imp 15362 19591
= 9354 1355
imp 19593 89
all 19594
imp 19595 89
= 16663 1356
imp 19597 89
all 19598
imp 19599 89
imp 123 19600
imp 19596 19601
all 19602
= 17370 127
imp 19604 89
all 19605
imp 19606 89
* 2921 17
+ 19608 1
= 19609 163
imp 19610 89
all 19611
imp 19612 89
imp 123 19613
imp 19607 19614
all 19615
all 19616
spec 172 648 2765
spec 19617 648 19618
spec 19603 6 19619
spec 19592 1 19620
mp 15358 19621 15396
mp 201 19622 2765
mp 19554 19586 19623
mp 19522 19548 19624
= 659 659
spec 19516 17 2765
mp 19626 19627 19281
intro 19628
mp 19518 19625 19629
mp 19400 19513 19630
mp 19356 19394 19631
= 659 656
= 19175 1
imp 19634 19369
spec 125 659 2765
spec 19635 656 19636
= 1 19161
refl 656
law 19639
subst 19638 656 282 2765 19640
subst 19634 282 656 19641 2765
mp 19633 19637 19642
mp 19352 19632 19643
mp 19346 19347 19644
intro 19645
imp 219 89
spec 646 1 2765
spec 645 5 19648
mp 19647 19649 2765
mp 201 19646 19650
intro 19651
dne 19652
intro 19653
intro 19654
intro 19655
gen 19656
gen 19657
gen 19658
gen 19659
gen 19660
gen 19661
mp 669 19340 19662
intro 19663
imp 3826 89
spec 225 1 2765
spec 224 5 19666
mp 219 19667 11181
imp 2035 136
spec 125 5 2765
spec 19669 1 19670
subst 3826 1 5 2765 3920
mp 119 19671 19672
mp 123 2765 19673
intro 19674
mp 19665 19668 19675
intro 19676
gen 19677
gen 19678
mp 647 19664 19679
intro 19680
+ 5 273
= 19682 142
spec 8307 273 2765
* 5 515
+ 17 19685
= 19686 1
spec 8858 273 8859
subst 19687 274 142 19126 19688
mp 19683 19684 19689
intro 19690
mp 8309 2765 19691
intro 19692
gen 19693
mp 277 19121 19694
intro 19695
dne 19696
intro 19697
gen 19698
gen 19699
gen 19700
gen 19701
mp 644 19681 19702
intro 19703
s 9334
* 19705 1
* 18412 17
s 19707
= 19706 19708
imp 19709 89
all 19710
imp 19711 89
imp 1988 19712
all 19713
imp 19714 89
all 19715
imp 219 455
imp 332 19717
all 19718
* 6 599
s 19720
* 19721 1
* 17077 17
s 19723
= 19722 19724
imp 19725 89
all 19726
imp 19727 89
imp 510 19728
all 19729
imp 19730 89
all 19731
imp 19732 89
imp 19719 19733
imp 447 19734
spec 529 17 2765
spec 19735 5 19736
mp 580 19737 2765
mp 587 19738 2765
+ 18417 127
= 5 19740
imp 19741 89
all 19742
imp 19743 89
imp 19744 89
imp 18984 19745
imp 19746 89
imp 786 18084
imp 770 19748
all 19749
all 19750
imp 19751 89
imp 19747 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
s 19123
* 514 282
+ 19759 17
* 19758 19760
+ 282 19761
= 19762 549
imp 19763 89
all 19764
imp 19765 89
imp 19766 89
imp 547 19767
imp 19768 89
* 18438 127
s 19770
* 4355 606
+ 19772 142
* 19771 19773
+ 606 19774
= 19775 608
imp 19776 89
all 19777
imp 19778 89
imp 19779 89
imp 605 19780
imp 19781 89
imp 615 19782
imp 598 19783
all 19784
all 19785
imp 19786 89
imp 19769 19787
imp 19788 89
s 405
* 267 142
+ 19791 5
* 19790 19792
+ 142 19793
spec 19755 19794 2765
= 25 514
imp 19796 89
all 19797
imp 19798 89
imp 136 16346
spec 190 5 2765
spec 19800 267 19801
= 143 514
imp 19803 89
all 19804
imp 19805 89
imp 11030 136
imp 9246 19807
imp 123 722
imp 1388 19809
all 19810
spec 140 5 2765
spec 19811 127 19812
spec 19808 267 19813
mp 8223 19814 2765
+ 16980 1
= 19816 514
imp 19817 89
all 19818
imp 19819 89
= 143 16980
imp 19821 89
all 19822
imp 19823 89
= 1403 4368
imp 19825 89
all 19826
imp 19827 89
+ 4368 1
= 19829 5
imp 19830 89
all 19831
imp 19832 89
imp 19833 11030
imp 19828 19834
imp 123 9254
imp 12490 19836
all 19837
spec 140 127 2765
spec 19838 15489 19839
spec 19835 267 19840
= 127 15489
spec 11052 15489 11053
= 1 16980
spec 56 127 2765
refl 15489
law 19846
subst 19844 15489 127 19845 19847
mp 19842 19843 19848
mp 19824 19841 19849
= 143 142
imp 19851 89
all 19852
imp 19853 89
= 19829 655
imp 19855 89
all 19856
imp 19857 89
imp 11030 19858
imp 9198 19859
= 319 650
imp 19861 89
all 19862
imp 19863 89
+ 11776 1
= 19865 972
imp 19866 89
all 19867
imp 19868 89
imp 123 19869
imp 19864 19870
all 19871
= 19865 163
imp 19873 89
all 19874
imp 19875 89
imp 123 19876
imp 580 19877
all 19878
all 19879
spec 172 51 2765
spec 19880 183 19881
spec 19872 127 19882
spec 19860 127 19883
spec 323 17 2765
mp 9194 19884 19885
spec 107 127 2765
mp 19854 19886 19887
mp 19820 19850 19888
mp 19806 19815 19889
mp 19799 19802 19890
mp 547 2765 19891
* 1 19792
+ 19893 142
* 19894 268
+ 19895 5
= 19794 19896
spec 19764 19894 2765
s 557
* 19899 19760
+ 282 19900
* 1 19760
+ 19902 282
* 19903 515
+ 19904 17
= 19901 19905
s 18985
* 4348 599
+ 19908 5
* 19907 19909
+ 599 19910
* 1 19909
+ 19912 599
* 19913 18412
+ 19914 5
= 19911 19915
all 19916
s 19008
* 4355 17
+ 19919 5
* 19918 19920
+ 17 19921
* 1 19920
+ 19923 17
* 19924 18438
+ 19925 5
= 19922 19926
all 19927
all 19928
spec 542 267 2765
spec 19929 142 19930
spec 19917 5 19931
spec 19906 1 19932
mp 19897 19898 19933
intro 19934
mp 19766 19892 19935
intro 19936
mp 19769 2765 19937
= 19063 19774
imp 19939 89
all 19940
imp 19941 89
* 17632 1
= 19943 5
imp 19944 89
all 19945
imp 19946 89
+ 777 5
= 19948 17669
imp 19949 89
all 19950
imp 19951 89
imp 19952 89
imp 17668 19953
imp 19954 89
imp 19947 19955
imp 17676 19956
+ 19908 127
* 19708 19958
= 184 17678
imp 19960 89
all 19961
imp 19962 89
+ 17683 17
= 810 19964
imp 19965 89
all 19966
imp 19967 89
imp 19968 89
imp 19963 19969
imp 19970 89
* 17678 1
= 19972 5
imp 19973 89
all 19974
imp 19975 89
+ 810 5
= 19977 19964
imp 19978 89
all 19979
imp 19980 89
imp 19981 89
imp 19963 19982
imp 19983 89
imp 19976 19984
imp 19971 19985
all 19986
= 184 18189
imp 19988 89
all 19989
imp 19990 89
+ 18194 17
= 1309 19992
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
imp 19991 19997
imp 19998 89
* 18189 1
= 20000 5
imp 20001 89
all 20002
imp 20003 89
+ 1309 5
= 20005 19992
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
imp 19991 20010
imp 20011 89
imp 20004 20012
imp 19999 20013
all 20014
all 20015
= 1536 549
imp 20017 89
all 20018
imp 20019 89
imp 20020 89
imp 547 20021
imp 20022 89
+ 1536 5
= 20024 549
imp 20025 89
all 20026
imp 20027 89
imp 20028 89
imp 547 20029
imp 20030 89
imp 561 20031
imp 20023 20032
all 20033
all 20034
all 20035
spec 575 599 2765
spec 20036 282 20037
spec 20016 5 20038
spec 19987 1 20039
spec 19957 19959 20040
mp 615 20041 2765
= 19063 19771
imp 20043 89
all 20044
imp 20045 89
* 876 606
s 20047
* 20048 142
s 20049
= 19943 20050
imp 20051 89
all 20052
imp 20053 89
* 20050 5
= 19943 20055
imp 20056 89
all 20057
imp 20058 89
imp 20054 20059
= 19972 17
imp 20061 89
all 20062
imp 20063 89
= 19972 69
imp 20065 89
all 20066
imp 20067 89
imp 20064 20068
all 20069
spec 352 19705 2765
spec 20070 19708 20071
spec 20060 19958 20072
* 6 606
s 20074
* 20075 1
= 20076 20050
imp 20077 89
all 20078
imp 20079 89
imp 8786 20080
spec 20081 5 2765
mp 598 20082 2765
mp 20046 20073 20083
mp 19942 20042 20084
intro 20085
intro 20086
gen 20087
gen 20088
mp 19786 19938 20089
intro 20090
mp 19789 19795 20091
intro 20092
mp 19757 2765 20093
intro 20094
gen 20095
mp 19716 19739 20096
intro 20097
dne 20098
intro 20099
intro 20100
intro 20101
gen 20102
gen 20103
gen 20104
gen 20105
mp 639 19704 20106
intro 20107
mp 547 2765 2765
intro 20109
intro 20110
mp 555 2765 20111
intro 20112
dne 20113
mp 547 2765 20114
mp 553 2765 2765
intro 20116
intro 20117
mp 555 2765 20118
intro 20119
dne 20120
= 6328 19740
imp 20122 89
all 20123
imp 20124 89
= 18985 17
imp 20126 89
all 20127
+ 606 127
+ 18443 142
= 20129 20130
imp 20131 89
all 20132
imp 20133 89
* 8 18412
+ 20135 127
= 6328 20136
spec 20132 8 2765
* 18 18438
+ 20139 142
= 5221 20140
* 5 18412
+ 20142 127
refl 599
law 20144
subst 2234 599 20143 2765 20145
* 17 18438
+ 20147 142
+ 20148 1
= 20149 20140
* 18438 5
= 1 20151
refl 18985
law 20153
subst 20152 18985 17 2765 20154
subst 1809 17 18985 20155 9585
+ 20148 20151
= 20157 1
* 1 4353
* 5 4353
+ 283 127
+ 20160 20161
+ 5 20162
+ 9446 20163
+ 20159 20164
+ 1 20165
= 1 20140
= 20140 1
+ 20160 283
+ 5 20169
+ 9446 20170
+ 20159 20171
+ 1 20172
+ 20173 127
* 5 4371
* 17 4371
+ 20176 10053
+ 17 20177
+ 1049 20178
+ 20175 20179
+ 5 20180
+ 20181 142
= 20182 1
+ 20172 127
+ 1 20184
+ 20180 142
+ 5 20186
= 20187 8
= 20186 1
+ 20171 127
+ 20159 20190
+ 20179 142
+ 20175 20192
+ 20175 1
= 20193 20194
= 20192 1
+ 20170 127
+ 9446 20197
+ 20178 142
+ 1049 20199
+ 1049 1
= 20200 20201
= 20199 1
+ 20169 127
+ 5 20204
+ 20177 142
+ 17 20206
= 20207 25
+ 20177 1
+ 10053 1
+ 20176 20210
= 20209 20211
* 127 4468
+ 20213 5
+ 20214 1
+ 20213 8
= 20215 20216
all 20217
spec 23 20160 2765
spec 20218 283 20219
spec 20212 127 20220
refl 20205
law 20222
subst 20208 20204 20162 20221 20223
+ 20178 1
+ 17 20209
= 20225 20226
+ 127 8
= 174 20228
all 20229
spec 23 5 2765
spec 20230 20169 20231
spec 20227 127 20232
subst 20203 20205 20163 20224 20233
refl 20198
law 20235
subst 20202 20197 20163 20234 20236
+ 20179 1
+ 1049 20225
= 20238 20239
+ 4524 5
+ 20241 1
+ 4524 8
= 20242 20243
all 20244
spec 23 9446 2765
spec 20245 20170 20246
spec 20240 127 20247
subst 20196 20198 20164 20237 20248
refl 20191
law 20250
subst 20195 20190 20164 20249 20251
+ 20180 1
+ 20175 20238
= 20253 20254
* 17 4468
+ 20256 5
+ 20257 1
+ 20256 8
= 20258 20259
all 20260
spec 23 20159 2765
spec 20261 20171 20262
spec 20255 127 20263
subst 20189 20191 20165 20252 20264
refl 20185
law 20266
subst 20188 20184 20165 20265 20267
+ 20181 1
+ 5 20253
= 20269 20270
spec 23 1 2765
spec 22 20172 20272
spec 20271 127 20273
subst 20183 20185 20166 20268 20274
= 20140 9376
= 20139 1
+ 51 4354
* 13 20278
+ 4371 599
+ 51 20280
* 10877 20281
= 20282 1
+ 20159 9446
+ 1 20284
+ 20285 20170
+ 20175 1049
+ 5 20287
+ 20288 20178
= 20289 1
+ 20284 20170
+ 1 20291
+ 20287 20178
+ 5 20293
= 20294 8
+ 20287 1
+ 20175 20201
= 20296 20297
spec 20261 9446 20262
spec 20298 20170 20299
refl 20292
law 20301
subst 20295 20291 20172 20300 20302
+ 20288 1
+ 5 20296
= 20304 20305
spec 22 20284 20272
spec 20306 20170 20307
subst 20290 20292 20173 20303 20308
* 1 20278
* 5 20278
+ 20310 20311
* 5 20281
* 17 20281
+ 20313 20314
= 20315 1
+ 20285 20311
+ 20288 20314
= 20318 20304
= 20314 1
* 5 51
* 5 4354
+ 20321 20322
* 17 20280
+ 7696 20324
= 20325 1
+ 5 20322
+ 17 20324
= 20328 25
+ 4371 1
* 17 20330
+ 20176 70
= 20331 20332
* 127 8
+ 163 341
= 20334 20335
all 20336
spec 74 5 2765
spec 20337 4353 20338
spec 20333 282 20339
refl 20327
law 20341
subst 20329 20322 20169 20340 20342
+ 1 20324
= 20325 20344
refl 20323
law 20346
subst 20345 20321 5 14285 20347
subst 20326 20327 20170 20343 20348
* 17 319
+ 7696 70
= 20350 20351
spec 20337 51 20338
spec 20352 4354 20353
subst 20320 20323 20170 20349 20354
refl 20317
law 20356
subst 20319 20311 20170 20355 20357
+ 1 20314
= 20315 20359
= 20313 1
* 1 4354
+ 52 20362
* 5 20280
+ 20321 20364
= 20365 1
+ 1 20362
+ 5 20364
= 20368 8
* 5 20330
+ 20175 59
= 20370 20371
spec 74 1 2765
spec 73 4353 20373
spec 20372 282 20374
refl 20367
law 20376
subst 20369 20362 20284 20375 20377
+ 1 20364
= 20365 20379
refl 20363
law 20381
subst 20380 52 1 12011 20382
subst 20366 20367 20285 20378 20383
* 5 319
+ 20321 59
= 20385 20386
spec 73 51 20373
spec 20387 4354 20388
subst 20361 20363 20285 20384 20389
refl 20312
law 20391
subst 20360 20310 20285 20390 20392
subst 20316 20317 20286 20358 20393
* 10877 1
+ 59 70
= 20395 20396
spec 80 1 2765
spec 79 5 20398
spec 20397 20278 20399
subst 20283 20312 20286 20394 20400
subst 20283 20286 20173 20309 20401
* 13 18412
* 10877 18438
= 20404 20395
= 18438 1
+ 4354 51
+ 20280 51
= 20408 1
+ 4353 4360
+ 4371 319
+ 51 20330
= 20411 20412
+ 4468 8
+ 4468 1
+ 5 20415
= 20414 20416
all 20417
spec 34 4353 2765
spec 20418 51 20419
spec 20413 282 20420
+ 4353 4399
+ 599 51
+ 4371 20423
= 20424 20330
spec 4365 51 4366
refl 20422
law 20427
subst 20425 4399 4360 20426 20428
+ 20280 1
+ 4371 1528
= 20430 20431
+ 4468 5
+ 20433 1
= 20434 20414
all 20435
spec 23 4353 2765
spec 20436 282 20437
spec 20432 51 20438
subst 20409 20422 20410 20429 20439
subst 20409 20410 20278 20421 20440
s 4354
= 1 20408
+ 4354 0
s 20444
+ 20280 0
s 20446
= 20447 208
add0 4354
law 20449
refl 20445
law 20451
subst 20448 20444 4354 20450 20452
addS 4354 0
law 20454
subst 20409 20445 20442 20453 20455
refl 20407
law 20457
subst 20443 20407 20442 20456 20458
= 18438 208
refl 18412
law 20461
subst 20460 4348 4354 4422 20462
subst 20406 20442 20407 20459 20463
subst 20406 20407 20278 20441 20464
refl 20403
law 20466
subst 20405 18412 20278 20465 20467
= 20139 18443
refl 20135
law 20470
subst 20469 8 13 10903 20471
subst 20277 20403 20279 20468 20472
subst 20277 20279 20173 20402 20473
refl 20136
law 20475
subst 20276 20135 20173 20474 20476
subst 20168 20174 20166 20275 20477
subst 20167 20136 20166 20478 20476
+ 20163 20285
+ 10053 142
+ 20176 20481
+ 17 20482
+ 20483 20288
= 20484 1
+ 9446 20162
+ 20159 20486
+ 1 20487
+ 5 20488
+ 1049 20482
+ 20175 20490
+ 5 20491
+ 17 20492
= 20493 1
+ 5 20487
+ 1 20495
+ 17 20491
+ 5 20497
= 20498 8
= 20497 1
+ 5 20486
+ 20159 20501
+ 17 20490
+ 20175 20503
= 20504 20194
+ 17 20201
+ 1049 25
= 20506 20507
+ 5 128
= 20228 20509
all 20510
spec 34 5 2765
spec 20511 9446 20512
spec 20508 20162 20513
refl 20502
law 20515
subst 20505 20501 20164 20514 20516
+ 17 20194
+ 20175 25
= 20518 20519
spec 20511 20159 20512
spec 20520 20486 20521
subst 20500 20502 20165 20517 20522
refl 20496
law 20524
subst 20499 20495 20165 20523 20525
spec 20511 1 20512
spec 32 20487 20527
subst 20494 20496 20166 20526 20528
+ 20162 20285
+ 5 20530
+ 20482 20288
+ 17 20532
= 20533 25
= 20532 1
+ 9446 20161
+ 20159 20536
+ 1 20537
+ 20160 20538
+ 1049 20481
+ 20175 20540
+ 5 20541
+ 20176 20542
= 20543 1
+ 20160 20537
+ 1 20545
+ 20176 20541
+ 5 20547
= 20548 8
= 20547 1
+ 20160 20536
+ 20159 20551
+ 20176 20540
+ 20175 20553
= 20554 20194
+ 20176 20201
+ 20176 1
+ 1049 20557
= 20556 20558
+ 20213 1
+ 5 20560
= 20216 20561
all 20562
spec 34 20160 2765
spec 20563 9446 20564
spec 20559 20161 20565
refl 20552
law 20567
subst 20555 20551 20486 20566 20568
+ 20176 20194
+ 20175 20557
= 20570 20571
spec 20563 20159 20564
spec 20572 20536 20573
subst 20550 20552 20487 20569 20574
refl 20546
law 20576
subst 20549 20545 20487 20575 20577
+ 20176 8
+ 5 20557
= 20579 20580
spec 20563 1 20564
spec 20581 20537 20582
subst 20544 20546 20488 20578 20583
+ 20161 20285
+ 20160 20585
+ 20481 20288
+ 20176 20587
= 20588 20557
= 20587 1
+ 9446 127
+ 20159 20591
+ 1 20592
+ 283 20593
+ 1049 142
+ 20175 20595
+ 5 20596
+ 10053 20597
= 20598 1
+ 283 20592
+ 1 20600
+ 10053 20596
+ 5 20602
= 20603 8
= 20602 1
+ 283 20591
+ 20159 20606
+ 10053 20595
+ 20175 20608
= 20609 20194
+ 10053 20201
+ 1049 20210
= 20611 20612
+ 5694 8
+ 5694 1
+ 5 20615
= 20614 20616
all 20617
spec 34 283 2765
spec 20618 9446 20619
spec 20613 127 20620
refl 20607
law 20622
subst 20610 20606 20536 20621 20623
+ 10053 20194
+ 20175 20210
= 20625 20626
spec 20618 20159 20619
spec 20627 20591 20628
subst 20605 20607 20537 20624 20629
refl 20601
law 20631
subst 20604 20600 20537 20630 20632
+ 10053 8
+ 5 20210
= 20634 20635
spec 20618 1 20619
spec 20636 20592 20637
subst 20599 20601 20538 20633 20638
+ 127 20285
+ 283 20640
+ 142 20288
+ 10053 20642
= 20643 20210
= 20642 1
+ 127 20284
+ 1 20646
+ 142 20287
+ 5 20648
= 20649 8
= 20648 1
+ 127 9446
+ 20159 20652
+ 142 1049
+ 20175 20654
= 20655 20194
spec 10061 9446 10062
refl 20653
law 20658
subst 20656 20652 20591 20657 20659
+ 142 20194
+ 20175 143
= 20661 20662
+ 282 8
+ 5 1403
= 20664 20665
all 20666
spec 34 127 2765
spec 20667 20159 20668
spec 20663 9446 20669
subst 20651 20653 20592 20660 20670
refl 20647
law 20672
subst 20650 20646 20592 20671 20673
spec 20667 1 20668
spec 14550 20284 20675
subst 20645 20647 20593 20674 20676
refl 20641
law 20678
subst 20644 20640 20593 20677 20679
+ 20481 1
+ 10053 143
= 20681 20682
+ 5694 5
+ 20684 1
= 20685 20614
all 20686
spec 23 283 2765
spec 20687 127 20688
spec 20683 20285 20689
subst 20590 20641 20594 20680 20690
subst 20590 20594 20538 20639 20691
refl 20586
law 20693
subst 20589 20585 20538 20692 20694
+ 20482 1
+ 20176 20681
= 20696 20697
spec 20218 20161 20219
spec 20698 20285 20699
subst 20535 20586 20539 20695 20700
subst 20535 20539 20488 20584 20701
refl 20531
law 20703
subst 20534 20530 20488 20702 20704
+ 20483 1
+ 17 20696
= 20706 20707
spec 20230 20162 20231
spec 20708 20285 20709
subst 20485 20531 20489 20705 20710
subst 20485 20489 20166 20529 20711
+ 20163 18985
+ 20483 20151
= 20714 20706
= 20151 1
* 20278 1
* 20281 5
= 20718 1
* 4354 1
+ 55 20720
* 20280 5
+ 248 20722
= 20723 1
+ 1 20720
+ 5 20722
= 20726 8
= 20722 1
+ 13812 1342
* 4371 5
+ 20730 8003
= 20731 1
+ 20159 1342
+ 20175 8003
= 20734 20194
= 1579 4392
spec 66 282 2765
spec 20736 1 20737
refl 20733
law 20739
subst 20735 1342 9446 20738 20740
= 20731 11201
= 20730 1
* 142 9446
* 282 1049
= 20745 1
* 7196 282
* 283 1
* 5 1342
= 20748 20749
spec 85 142 7164
spec 20750 282 20751
* 1011 282
* 1894 599
= 20754 4392
spec 13782 1 13783
refl 20753
law 20757
subst 20755 1011 7196 20756 20758
= 1 20754
spec 15610 1 15611
spec 7223 282 20761
subst 20760 20753 20744 20762 20758
subst 20746 20753 20747 20759 20763
subst 20746 20747 20159 20752 20764
* 282 8003
= 20766 1342
refl 13813
law 20768
subst 20767 1342 9446 20738 20769
* 4371 1
* 282 1579
= 20771 20772
spec 15610 282 15611
spec 20773 1 20774
subst 20743 13813 20744 20770 20775
subst 20743 20744 20159 20765 20776
refl 20729
law 20778
subst 20742 13812 20159 20777 20779
subst 20732 20733 20284 20741 20780
* 20280 1
+ 20771 1579
= 20782 20783
* 20433 1
* 4468 1
+ 20786 59
= 20785 20787
all 20788
spec 80 4353 2765
spec 20789 282 20790
spec 20784 1 20791
subst 20728 20729 20284 20781 20792
refl 20725
law 20794
subst 20727 20720 20284 20793 20795
+ 1 20722
= 20723 20797
refl 20721
law 20799
subst 20798 55 1 15791 20800
subst 20724 20725 20285 20796 20801
* 20281 1
+ 55 20782
= 20803 20804
spec 4386 4354 4387
spec 20805 1 20806
subst 20719 20721 20285 20802 20807
= 20151 64
subst 20809 18412 20278 20465 20154
subst 20716 20717 20285 20808 20810
refl 20713
law 20812
subst 20715 18985 20285 20811 20813
+ 1 20151
= 20157 20815
= 20148 1
= 20148 9376
= 20147 1
= 20147 70
refl 20142
law 20821
subst 20820 18412 20278 20465 20822
subst 20819 20311 20170 20355 20823
refl 20143
law 20825
subst 20818 20142 20170 20824 20826
subst 20817 20197 20163 20234 20827
+ 20143 18985
refl 20829
law 20830
subst 20816 20143 20163 20828 20831
subst 20158 20713 20480 20814 20832
subst 20158 20480 20166 20712 20833
subst 20158 20166 20136 20479 20834
subst 20150 18985 17 20156 20835
subst 20141 20143 599 20146 20836
mp 20137 20138 20837
intro 20838
mp 20134 2765 20839
intro 20840
gen 20841
mp 20128 2765 20842
intro 20843
dne 20844
mp 20125 2765 20845
intro 20846
gen 20847
mp 552 20121 20848
intro 20849
dne 20850
mp 566 20115 20851
intro 20852
intro 20853
intro 20854
gen 20855
gen 20856
gen 20857
gen 20858
gen 20859
mp 576 20108 20860
intro 20861
* 753 2021
+ 127 20863
= 20864 1
* 127 127
* 17 20866
* 1 20867
+ 17 2148
+ 5 20869
+ 20868 20870
+ 7153 20871
+ 7144 20872
+ 64 20873
* 5 2021
+ 20875 127
* 20876 648
+ 20877 17
= 1 20878
= 20878 1
+ 20868 20869
+ 7153 20881
+ 7144 20882
+ 64 20883
+ 20884 5
* 5 2143
* 142 142
* 127 20887
* 5 20888
+ 127 7155
+ 20889 20890
+ 7156 20891
+ 20886 20892
+ 7160 20893
+ 20894 17
= 20895 1
+ 20883 5
+ 64 20897
+ 20893 17
+ 7160 20899
+ 7160 1
= 20900 20901
= 20899 1
+ 20882 5
+ 7144 20904
+ 20892 17
+ 20886 20906
+ 20886 1
= 20907 20908
= 20906 1
+ 20881 5
+ 7153 20911
+ 20891 17
+ 7156 20913
+ 7156 1
= 20914 20915
= 20913 1
+ 20869 5
+ 20868 20918
+ 20890 17
+ 20889 20920
+ 20889 1
= 20921 20922
= 20920 1
+ 5 2148
+ 17 20925
+ 127 25
+ 17 128
= 20927 20928
spec 14551 5 14552
spec 20929 2148 20930
+ 2148 5
+ 17 20932
+ 7155 17
+ 127 20934
= 20935 128
+ 7155 1
+ 1 7155
= 20937 20938
spec 15 2148 2765
spec 20939 5 20940
refl 20933
law 20942
subst 20936 20932 20925 20941 20943
+ 20890 1
+ 127 20937
= 20945 20946
spec 14565 2148 14566
spec 20947 5 20948
subst 20924 20933 20926 20944 20949
subst 20924 20926 20870 20931 20950
refl 20919
law 20952
subst 20923 20918 20870 20951 20953
+ 20891 1
+ 20889 20945
= 20955 20956
* 282 282
* 142 20958
* 17 20959
+ 20960 5
+ 20961 1
+ 20960 8
= 20962 20963
all 20964
spec 23 20868 2765
spec 20965 20869 20966
spec 20957 5 20967
subst 20917 20919 20871 20954 20968
refl 20912
law 20970
subst 20916 20911 20871 20969 20971
+ 20892 1
+ 7156 20955
= 20973 20974
* 17 4353
+ 20976 5
+ 20977 1
+ 20976 8
= 20978 20979
all 20980
spec 23 7153 2765
spec 20981 20881 20982
spec 20975 5 20983
subst 20910 20912 20872 20972 20984
refl 20905
law 20986
subst 20909 20904 20872 20985 20987
+ 20893 1
+ 20886 20973
= 20989 20990
* 17 884
+ 20992 5
+ 20993 1
+ 20992 8
= 20994 20995
all 20996
spec 23 7144 2765
spec 20997 20882 20998
spec 20991 5 20999
subst 20903 20905 20873 20988 21000
refl 20898
law 21002
subst 20902 20897 20873 21001 21003
+ 20894 1
+ 7160 20989
= 21005 21006
+ 20932 1
+ 2148 8
= 21008 21009
all 21010
spec 23 64 2765
spec 21011 20883 21012
spec 21007 5 21013
subst 20896 20898 20874 21004 21014
= 20878 42
= 20877 1
+ 7153 17
+ 64 21018
* 21019 14518
+ 7156 127
+ 7160 21021
* 21022 4358
= 21023 1
+ 64 7144
+ 21025 20882
+ 7160 20886
+ 21027 1
+ 7160 20908
= 21028 21029
spec 21011 7144 21012
spec 21030 20882 21031
* 64 14518
* 21018 14518
+ 21033 21034
* 7160 4358
* 21021 4358
+ 21036 21037
= 21038 1
+ 21025 21034
+ 21027 21037
= 21041 21028
= 21037 1
+ 7153 20868
+ 21044 20869
+ 7156 20889
+ 21046 1
+ 7156 20922
= 21047 21048
spec 20981 20868 20982
spec 21049 20869 21050
* 7153 14518
* 17 14518
+ 21052 21053
* 7156 4358
* 127 4358
+ 21055 21056
= 21057 1
+ 21044 21053
+ 21046 21056
= 21060 21047
= 21056 1
+ 7696 2148
* 127 51
+ 21064 7155
= 21065 20938
refl 21063
law 21067
subst 21066 7696 17 7697 21068
* 127 319
+ 21064 341
= 21070 21071
* 142 8
+ 1926 1011
= 21073 21074
all 21075
spec 74 17 2765
spec 21076 51 21077
spec 21072 127 21078
subst 21062 21063 20869 21069 21079
refl 21059
law 21081
subst 21061 21053 20869 21080 21082
+ 1 21056
= 21057 21084
= 21055 1
* 7153 51
* 7153 127
+ 21087 21088
* 7156 51
* 7156 142
+ 21090 21091
= 21092 1
+ 7153 21088
+ 7156 21091
= 21095 20915
= 21091 1
* 2148 127
* 1 21098
* 7155 142
* 5 21100
= 21101 59
spec 8174 127 8175
refl 21099
law 21104
subst 21102 21098 20867 21103 21105
* 7156 1
* 5 8172
= 21107 21108
spec 85 2148 7164
spec 21109 127 21110
subst 21097 21099 20868 21106 21111
refl 21094
law 21113
subst 21096 21088 20868 21112 21114
+ 1 21091
= 21092 21116
spec 53 7153 2765
refl 21089
law 21119
subst 21117 21087 7153 21118 21120
subst 21093 21094 21044 21115 21121
* 7156 319
+ 21090 21107
= 21123 21124
* 20976 8
* 20976 5
* 20976 1
+ 21127 21128
= 21126 21129
all 21130
spec 74 7153 2765
spec 21131 51 21132
spec 21125 127 21133
subst 21086 21089 21044 21122 21134
refl 21054
law 21136
subst 21085 21052 21044 21135 21137
subst 21058 21059 21045 21083 21138
* 21021 1
+ 21107 341
= 21140 21141
* 20977 1
+ 21128 59
= 21143 21144
all 21145
spec 80 7153 2765
spec 21146 17 21147
spec 21142 14518 21148
subst 21043 21054 21045 21139 21149
subst 21043 21045 20882 21051 21150
refl 21040
law 21152
subst 21042 21034 20882 21151 21153
+ 1 21037
= 21038 21155
= 21036 1
* 64 51
* 64 127
+ 21158 21159
* 7160 51
* 7160 142
+ 21161 21162
= 21163 1
+ 64 21159
+ 7160 21162
= 21166 20901
spec 7163 127 7165
refl 21165
law 21169
subst 21167 21159 7144 21168 21170
+ 1 21162
= 21163 21172
spec 53 64 2765
refl 21160
law 21175
subst 21173 21158 64 21174 21176
subst 21164 21165 21025 21171 21177
* 7160 319
+ 21161 7161
= 21179 21180
* 2148 8
* 2148 5
+ 21183 8140
= 21182 21184
all 21185
spec 74 64 2765
spec 21186 51 21187
spec 21181 127 21188
subst 21157 21160 21025 21178 21189
refl 21035
law 21191
subst 21156 21033 21025 21190 21192
subst 21039 21040 21026 21154 21193
* 21022 1
+ 7161 21140
= 21195 21196
* 20932 1
+ 8140 59
= 21198 21199
all 21200
spec 80 64 2765
spec 21201 21018 21202
spec 21197 14518 21203
subst 21024 21035 21026 21194 21204
subst 21024 21026 20884 21032 21205
* 21019 386
* 21022 648
= 21208 21195
refl 21207
law 21210
subst 21209 386 14518 16621 21211
* 1 648
= 20877 21213
= 20876 1
+ 64 7153
+ 21216 17
+ 7160 7156
+ 21218 1
+ 7160 20915
= 21219 21220
spec 21011 7153 21012
spec 21221 17 21222
= 20876 5221
= 20875 1
* 1 20925
* 5 25
+ 7160 59
= 21227 21228
spec 73 5 20373
spec 21229 2148 21230
= 20875 59
= 2021 1
= 2021 42
refl 532
law 21235
subst 21234 436 2148 7199 21236
subst 21233 20932 20925 20941 21237
refl 535
law 21239
subst 21232 532 20925 21238 21240
subst 21225 21226 21216 21231 21241
refl 536
law 21243
subst 21224 535 21216 21242 21244
subst 21215 21217 21019 21223 21245
refl 537
law 21247
subst 21214 536 21019 21246 21248
subst 21017 21207 21020 21212 21249
subst 21017 21020 20884 21206 21250
refl 538
law 21252
subst 21016 537 20884 21251 21253
subst 20880 20885 20874 21015 21254
subst 20879 538 20874 21255 21253
+ 20868 20925
+ 7153 21257
+ 7144 21258
+ 64 21259
+ 17 21260
+ 17 7155
+ 20889 21262
+ 7156 21263
+ 20886 21264
+ 7160 21265
+ 127 21266
= 21267 1
+ 17 21259
+ 64 21269
+ 127 21265
+ 7160 21271
= 21272 20901
= 21271 1
+ 17 21258
+ 7144 21275
+ 127 21264
+ 20886 21277
= 21278 20908
= 21277 1
+ 17 21257
+ 7153 21281
+ 127 21263
+ 7156 21283
= 21284 20915
= 21283 1
+ 20868 20926
+ 127 21262
+ 20889 21288
= 21289 20922
refl 21287
law 21291
subst 21290 20926 20870 20931 21292
+ 127 20922
+ 20889 128
= 21294 21295
spec 14551 20868 14552
spec 21296 20925 21297
subst 21286 21287 20871 21293 21298
refl 21282
law 21300
subst 21285 21281 20871 21299 21301
+ 127 20915
+ 7156 128
= 21303 21304
spec 14551 7153 14552
spec 21305 21257 21306
subst 21280 21282 20872 21302 21307
refl 21276
law 21309
subst 21279 21275 20872 21308 21310
+ 127 20908
+ 20886 128
= 21312 21313
spec 14551 7144 14552
spec 21314 21258 21315
subst 21274 21276 20873 21311 21316
refl 21270
law 21318
subst 21273 21269 20873 21317 21319
+ 127 20901
+ 7160 128
= 21321 21322
spec 14551 64 14552
spec 21323 21259 21324
subst 21268 21270 20874 21320 21325
= 20864 128
= 20863 1
+ 1 1150
+ 51 21329
* 21330 20925
+ 5 7204
+ 51 21332
* 21333 21262
= 21334 1
+ 7144 21044
+ 64 21336
+ 20925 21337
+ 20886 21046
+ 7160 21339
+ 21262 21340
= 21341 1
+ 20868 2148
+ 7153 21343
+ 7144 21344
+ 64 21345
+ 5 21346
+ 20889 7155
+ 7156 21348
+ 20886 21349
+ 7160 21350
+ 17 21351
= 21352 1
+ 5 21345
+ 64 21354
+ 17 21350
+ 7160 21356
= 21357 20901
= 21356 1
+ 5 21344
+ 7144 21360
+ 17 21349
+ 20886 21362
= 21363 20908
= 21362 1
+ 5 21343
+ 7153 21366
+ 17 21348
+ 7156 21368
= 21369 20915
+ 17 20922
+ 20889 25
= 21371 21372
spec 20511 20868 20512
spec 21373 2148 21374
refl 21367
law 21376
subst 21370 21366 21257 21375 21377
+ 17 20915
+ 7156 25
= 21379 21380
spec 20511 7153 20512
spec 21381 21343 21382
subst 21365 21367 21258 21378 21383
refl 21361
law 21385
subst 21364 21360 21258 21384 21386
+ 17 20908
+ 20886 25
= 21388 21389
spec 20511 7144 20512
spec 21390 21344 21391
subst 21359 21361 21259 21387 21392
refl 21355
law 21394
subst 21358 21354 21259 21393 21395
+ 17 20901
+ 7160 25
= 21397 21398
spec 20511 64 20512
spec 21399 21345 21400
subst 21353 21355 21260 21396 21401
+ 2148 21337
+ 5 21403
+ 7155 21340
+ 17 21405
= 21406 25
= 21405 1
+ 2148 21336
+ 64 21409
+ 7155 21339
+ 7160 21411
= 21412 20901
= 21411 1
+ 2148 21044
+ 7144 21415
+ 7155 21046
+ 20886 21417
= 21418 20908
= 21417 1
+ 2148 20868
+ 7153 21421
+ 7155 20889
+ 7156 21423
= 21424 20915
spec 20939 20868 20940
refl 21422
law 21427
subst 21425 21421 21343 21426 21428
+ 7155 20915
+ 7156 20937
= 21430 21431
+ 4353 8
+ 4353 1
+ 5 21434
= 21433 21435
all 21436
spec 34 2148 2765
spec 21437 7153 21438
spec 21432 20868 21439
subst 21420 21422 21344 21429 21440
refl 21416
law 21442
subst 21419 21415 21344 21441 21443
+ 7155 20908
+ 20886 20937
= 21445 21446
spec 21437 7144 21438
spec 21447 21044 21448
subst 21414 21416 21345 21444 21449
refl 21410
law 21451
subst 21413 21409 21345 21450 21452
+ 7155 20901
+ 7160 20937
= 21454 21455
spec 21437 64 21438
spec 21456 21336 21457
subst 21408 21410 21346 21453 21458
refl 21404
law 21460
subst 21407 21403 21346 21459 21461
+ 21262 1
+ 17 20937
= 21463 21464
spec 20230 2148 20231
spec 21465 21337 21466
subst 21342 21404 21347 21462 21467
subst 21342 21347 21260 21402 21468
* 51 20925
* 21329 20925
+ 21470 21471
* 51 21262
* 21332 21262
+ 21473 21474
= 21475 1
+ 20925 21471
+ 21262 21474
= 21478 21463
= 21474 1
+ 7144 20868
+ 21216 21481
+ 20886 20889
+ 21218 21483
= 21484 1
+ 7153 21481
+ 64 21486
+ 7156 21483
+ 7160 21488
= 21489 20901
+ 7156 20908
+ 20886 20915
= 21491 21492
+ 20976 1
+ 5 21494
= 20979 21495
all 21496
spec 34 7153 2765
spec 21497 7144 21498
spec 21493 20868 21499
refl 21487
law 21501
subst 21490 21486 21336 21500 21502
spec 21221 21481 21222
subst 21485 21487 21337 21503 21504
* 1150 20925
+ 21226 21506
* 5 21262
* 7204 21262
+ 21508 21509
= 21510 1
+ 21216 21506
+ 21218 21509
= 21513 21219
= 21509 1
* 1150 5
* 1150 2148
+ 21516 21517
* 7204 17
* 7204 7155
+ 21519 21520
= 21521 1
+ 7144 21517
+ 20886 21520
= 21524 20908
= 21520 1
* 127 2148
* 1 21527
* 142 7155
* 5 21529
= 21530 59
= 21529 1
* 436 127
* 2020 142
= 21534 7196
refl 21533
law 21536
subst 21535 436 2148 7199 21537
= 1 21534
* 142 341
= 8121 21540
spec 7224 17 7225
spec 21541 127 21542
subst 21539 21533 21527 21543 21537
subst 21532 21533 21098 21538 21544
subst 21532 21098 20867 21103 21545
refl 21528
law 21547
subst 21531 21527 20867 21546 21548
spec 7207 2148 7208
subst 21526 21528 20868 21549 21550
refl 21523
law 21552
subst 21525 21517 20868 21551 21553
+ 1 21520
= 21521 21555
= 21519 1
* 5 161
= 21558 59
refl 6109
law 21560
subst 21559 163 2547 13794 21561
spec 7207 5 7208
subst 21557 6109 7144 21562 21563
refl 21518
law 21565
subst 21556 21516 7144 21564 21566
subst 21522 21523 21481 21554 21567
* 7204 25
+ 21519 7205
= 21569 21570
* 2138 8
* 2138 5
* 2138 1
+ 21573 21574
= 21572 21575
all 21576
spec 74 1150 2765
spec 21577 5 21578
spec 21571 2148 21579
subst 21515 21518 21481 21568 21580
refl 21512
law 21582
subst 21514 21506 21481 21581 21583
+ 1 21509
= 21510 21585
refl 21507
law 21587
subst 21586 21226 21216 21231 21588
subst 21511 21512 21482 21584 21589
* 21332 1
+ 59 7205
= 21591 21592
spec 79 1150 20398
spec 21593 20925 21594
subst 21480 21507 21482 21590 21595
subst 21480 21482 21337 21505 21596
refl 21477
law 21598
subst 21479 21471 21337 21597 21599
+ 1 21474
= 21475 21601
= 21473 1
* 51 2148
+ 248 21604
* 51 7155
+ 11776 21606
= 21607 1
+ 5 21604
+ 17 21606
= 21610 25
spec 56 2148 2765
refl 21609
law 21613
subst 21611 21604 2148 21612 21614
+ 1 21606
= 21607 21616
refl 21605
law 21618
subst 21617 248 5 16595 21619
subst 21608 21609 20925 21615 21620
* 51 25
+ 11776 55
= 21622 21623
* 51 8
+ 248 55
= 21625 21626
all 21627
spec 74 51 2765
spec 21628 5 21629
spec 21624 2148 21630
subst 21603 21605 20925 21621 21631
refl 21472
law 21633
subst 21602 21470 20925 21632 21634
subst 21476 21477 21338 21600 21635
* 21333 1
+ 55 21591
= 21637 21638
spec 4386 21329 4387
spec 21639 20925 21640
subst 21335 21472 21338 21636 21641
subst 21335 21338 21260 21469 21642
* 21330 532
* 21333 2021
= 21645 21637
refl 21644
law 21647
subst 21646 532 20925 21238 21648
* 1 2021
= 20863 21650
= 753 1
+ 21329 51
+ 21332 51
= 21654 1
+ 51 1150
+ 1 21656
+ 5 319
+ 51 8
= 21658 21659
spec 34 1 2765
spec 33 51 21661
spec 21660 1150 21662
+ 1150 51
+ 1 21664
+ 7204 51
+ 5 21666
= 21667 8
+ 7204 1
+ 1 7204
= 21669 21670
spec 15 1150 2765
spec 21671 51 21672
refl 21665
law 21674
subst 21668 21664 21656 21673 21675
+ 21332 1
+ 5 21669
= 21677 21678
spec 22 1150 20272
spec 21679 51 21680
subst 21655 21665 21657 21676 21681
subst 21655 21657 21330 21663 21682
s 21329
= 1 21654
+ 21329 0
s 21686
+ 21332 0
s 21688
= 21689 208
add0 21329
law 21691
refl 21687
law 21693
subst 21690 21686 21329 21692 21694
addS 21329 0
law 21696
subst 21655 21687 21684 21695 21697
refl 21653
law 21699
subst 21685 21653 21684 21698 21700
= 753 208
= 655 1
* 14518 1
* 4358 5
= 21705 1
+ 55 341
+ 248 1926
= 21708 1
+ 1 341
+ 5 1926
= 21711 8
refl 21710
law 21713
subst 21712 341 1150 7213 21714
+ 1 1926
= 21708 21716
refl 21707
law 21718
subst 21717 55 1 15791 21719
subst 21709 21710 21329 21715 21720
spec 16602 1 16603
subst 21706 21707 21329 21721 21722
= 655 64
refl 391
law 21725
subst 21724 386 14518 16621 21726
subst 21703 21704 21329 21723 21727
refl 531
law 21729
subst 21702 391 21329 21728 21730
subst 21652 21684 21653 21701 21731
subst 21652 21653 21330 21683 21732
refl 533
law 21734
subst 21651 531 21330 21733 21735
subst 21328 21644 21331 21649 21736
subst 21328 21331 21260 21643 21737
refl 534
law 21739
subst 21327 533 21260 21738 21740
subst 20865 21261 20874 21326 21741
subst 20865 20874 538 21256 21742
gen 21743
gen 21744
gen 21745
gen 21746
mp 543 20862 21747
intro 21748
imp 510 19712
all 21750
imp 21751 89
all 21752
imp 21753 89
imp 219 21754
all 21755
spec 21755 1 2765
mp 107 21757 15958
intro 21758
imp 390 19712
all 21760
imp 21761 89
all 21762
imp 21763 89
imp 466 21764
imp 21755 21765
all 21766
imp 15714 521
all 21768
imp 21769 89
all 21770
imp 21771 89
imp 112 21772
ind 21755
s 9268
* 21775 1
* 268 0
s 21777
= 21776 21778
imp 21779 89
all 21780
imp 21781 89
imp 15714 21782
all 21783
spec 21770 0 2765
mp 21784 21785 15729
intro 21786
intro 21787
mp 21773 21774 21788
spec 18944 5 18945
mp 117 21790 18947
mp 466 21791 2765
mp 219 2765 21792
* 18438 17
s 21794
= 19722 21795
imp 21796 89
all 21797
imp 21798 89
imp 8322 21799
all 21800
imp 21801 89
all 21802
imp 21803 89
* 471 5
= 21805 19907
imp 21806 89
all 21807
imp 21808 89
imp 21809 89
all 21810
* 601 5
= 21812 19918
imp 21813 89
all 21814
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
imp 1988 21819
imp 19854 21820
imp 18437 21821
imp 8392 21822
imp 9258 4086
imp 332 21824
all 21825
* 772 5
s 19943
= 21827 21828
imp 21829 89
all 21830
imp 21831 89
imp 21832 89
all 21833
imp 21834 89
imp 466 21835
imp 8309 21836
imp 21826 21837
imp 8421 21838
all 21839
imp 451 2233
imp 332 21841
all 21842
* 805 5
* 17752 1
s 21845
= 21844 21846
imp 21847 89
all 21848
imp 21849 89
imp 21850 89
all 21851
imp 21852 89
imp 466 21853
imp 462 21854
imp 21843 21855
imp 4915 21856
all 21857
all 21858
spec 487 127 2765
spec 21859 17 21860
spec 21840 17 21861
spec 21823 5 21862
mp 447 21863 2765
mp 458 21864 2765
spec 107 17 2765
mp 8207 21865 21866
mp 827 21867 2765
* 20048 17
s 21869
= 20076 21870
imp 21871 89
all 21872
imp 21873 89
imp 11456 21874
all 21875
imp 21876 89
all 21877
imp 21878 89
= 7 876
imp 21880 89
all 21881
imp 21882 89
* 18695 1
* 18726 17
s 21885
= 21884 21886
imp 21887 89
all 21888
imp 21889 89
imp 21883 21890
all 21891
imp 21892 89
all 21893
imp 21894 89
* 142 21870
+ 21896 17
* 20048 21897
s 21898
= 20076 21899
imp 21900 89
all 21901
imp 21902 89
imp 11456 21903
all 21904
* 17 19907
+ 21906 1
spec 21893 21907 2765
* 805 1
= 21909 5
imp 21910 89
all 21911
imp 21912 89
s 20151
* 19771 21914
* 127 21914
+ 21916 5
* 18438 21917
s 21918
= 1 21899
* 20048 1
s 21921
* 142 21922
+ 21923 1
* 20048 21924
s 21925
* 20050 21922
= 21926 21927
* 18726 1
s 21929
* 5 21930
+ 21931 1
* 18726 21932
s 21933
* 18726 5
s 21935
* 21936 21930
= 21934 21937
all 21938
spec 498 18438 2765
spec 21939 127 21940
spec 21928 5 21941
refl 21919
law 21943
subst 21920 21919 21915 21942 21944
imp 5138 89
* 20050 21870
= 20076 21947
imp 21948 89
all 21949
imp 21950 89
* 18726 282
s 21952
= 21909 21953
imp 21954 89
all 21955
imp 21956 89
* 21953 5
= 21909 21958
imp 21959 89
all 21960
imp 21961 89
imp 21957 21962
= 20000 17
imp 21964 89
all 21965
imp 21966 89
= 20000 69
imp 21968 89
all 21969
imp 21970 89
imp 21967 21971
all 21972
* 208 599
s 21974
spec 352 21975 2765
spec 21973 19771 21976
spec 21963 21914 21977
= 21884 21953
imp 21979 89
all 21980
imp 21981 89
imp 8786 21982
spec 21983 1 2765
spec 224 142 19666
spec 354 142 8323
mp 11456 21986 2765
mp 12457 21985 21987
mp 21946 21988 2765
mp 2029 21984 21989
mp 20080 21978 21990
mp 21951 2765 21991
intro 21992
* 18726 127
s 21994
* 21953 21995
= 21884 21996
imp 21997 89
all 21998
imp 21999 89
subst 3826 1 142 2765 3920
* 876 777
s 22002
* 22003 1
= 22004 5
imp 22005 89
all 22006
imp 22007 89
* 21914 19771
= 1 21947
* 20050 1
* 1 20050
= 22011 22012
spec 66 19771 2765
spec 22013 21914 22014
refl 21915
law 22016
subst 22010 21915 22009 22015 22017
* 17722 1
= 22019 21870
imp 22020 89
all 22021
imp 22022 89
= 22004 21995
imp 22024 89
all 22025
imp 22026 89
* 21995 5
= 22004 22028
imp 22029 89
all 22030
imp 22031 89
imp 22027 22032
* 1355 810
s 22034
* 22035 1
= 22036 17
imp 22037 89
all 22038
imp 22039 89
= 22036 69
imp 22041 89
all 22042
imp 22043 89
imp 22040 22044
all 22045
spec 352 17693 2765
spec 22046 21914 22047
spec 22033 19771 22048
* 17693 17
= 22050 21914
spec 22021 17 2765
mp 22051 22052 2765
intro 22053
mp 22023 22049 22054
subst 22008 22009 21915 22018 22055
subst 22000 142 1 22001 22056
mp 21951 2765 22057
intro 22058
mp 21946 21993 22059
intro 22060
dne 22061
subst 21913 21915 21919 21945 22062
intro 22063
gen 22064
mp 21905 21908 22065
intro 22066
mp 21895 2765 22067
intro 22068
gen 22069
mp 21808 2765 22070
intro 22071
dne 22072
mp 21879 2765 22073
intro 22074
gen 22075
mp 21811 21868 22076
intro 22077
dne 22078
mp 21804 2765 22079
intro 22080
gen 22081
mp 21753 21793 22082
intro 22083
dne 22084
intro 22085
intro 22086
gen 22087
mp 21767 21789 22088
mp 21756 21759 22089
intro 22090
intro 22091
gen 22092
gen 22093
mp 530 21749 22094
intro 22095
* 17 16402
+ 22097 5
* 127 22098
s 22099
= 22100 1
* 17 17
* 5 22102
* 1 22103
+ 1438 7160
+ 22104 22105
+ 51 22106
s 436
* 22108 16402
= 1 22109
= 22109 1
+ 51 7160
+ 51 1438
* 22112 22113
+ 51 2148
* 22115 16436
= 22116 1
+ 22104 7160
+ 22113 22118
* 5 20867
+ 22120 2148
+ 16436 22121
= 22122 1
+ 1438 22118
+ 51 22124
+ 2547 22121
+ 51 22126
= 22127 319
+ 22120 1
+ 2547 22129
+ 2547 1
+ 22120 22131
= 22130 22132
+ 2143 8
+ 5 16440
= 22134 22135
all 22136
spec 34 1438 2765
spec 22137 22104 22138
spec 22133 7160 22139
refl 22125
law 22141
subst 22128 22124 22106 22140 22142
+ 16436 1
+ 51 22131
= 22144 22145
+ 4382 1
= 22147 21659
all 22148
spec 23 51 2765
spec 22149 1438 22150
spec 22146 22118 22151
subst 22123 22125 22107 22143 22152
* 51 22113
* 7160 22113
+ 22154 22155
* 51 16436
* 2148 16436
+ 22157 22158
= 22159 1
+ 22113 22155
+ 16436 22158
= 22162 22144
= 22158 1
+ 7160 22104
+ 2148 1
+ 1 2148
= 22166 22167
spec 15 7160 2765
spec 22168 22104 22169
* 7160 1438
+ 21161 22171
* 2148 51
* 2148 2547
+ 22173 22174
= 22175 1
+ 7160 22171
+ 2148 22174
= 22178 22166
= 22174 1
* 1 22102
* 5 22181
* 5 20866
* 17 22183
= 22184 1
* 64 22102
spec 7163 22102 7165
* 59 22102
* 69 20866
* 1 20866
= 22189 22190
refl 22188
law 22192
subst 22191 59 64 7173 22193
= 1 22189
spec 84 22102 7183
subst 22195 22188 22182 22196 22193
subst 22185 22188 22186 22194 22197
subst 22185 22186 22104 22187 22198
* 17 1438
* 5 22200
* 127 2547
* 17 22202
= 22203 70
= 22202 1
* 1438 17
spec 8149 17 8150
* 70 17
* 163 127
= 22209 1150
refl 22208
law 22211
subst 22210 70 1438 7783 22212
= 1 22209
spec 7180 17 8161
subst 22214 22208 22200 22215 22212
subst 22205 22208 22206 22213 22216
subst 22205 22206 22181 22207 22217
refl 22201
law 22219
subst 22204 22200 22181 22218 22220
spec 10192 1438 10193
subst 22180 22201 22182 22221 22222
subst 22180 22182 22104 22199 22223
refl 22177
law 22225
subst 22179 22171 22104 22224 22226
+ 1 22174
= 22175 22228
spec 53 7160 2765
refl 22172
law 22231
subst 22229 21161 7160 22230 22232
subst 22176 22177 22165 22227 22233
* 2148 319
+ 22173 8140
= 22235 22236
* 7155 8
+ 8141 8172
= 22238 22239
all 22240
spec 74 7160 2765
spec 22241 51 22242
spec 22237 1438 22243
subst 22164 22172 22165 22234 22244
subst 22164 22165 22118 22170 22245
refl 22161
law 22247
subst 22163 22155 22118 22246 22248
+ 1 22158
= 22159 22250
= 22157 1
* 51 51
* 51 1438
+ 22253 22254
* 51 2547
+ 22253 22256
= 22257 1
+ 51 22254
+ 51 22256
= 22260 319
spec 56 1438 2765
refl 22259
law 22263
subst 22261 22254 1438 22262 22264
+ 1 22256
= 22257 22266
spec 56 51 2765
refl 22255
law 22269
subst 22267 22253 51 22268 22270
subst 22258 22259 22113 22265 22271
* 51 319
+ 22253 55
= 22273 22274
spec 21628 51 21629
spec 22275 1438 22276
subst 22252 22255 22113 22272 22277
refl 22156
law 22279
subst 22251 22154 22113 22278 22280
subst 22160 22161 22119 22249 22281
* 22115 1
+ 55 8140
= 22283 22284
spec 4386 7160 4387
spec 22285 22113 22286
subst 22117 22156 22119 22282 22287
subst 22117 22119 22107 22153 22288
* 22112 489
* 22115 16402
= 22291 22283
= 16402 1
+ 1438 51
+ 1 2547
= 22131 22295
spec 15 1438 2765
spec 22296 51 22297
s 1438
= 1 16439
= 16439 1
+ 1438 0
s 22302
= 16456 208
add0 1438
law 22305
refl 22303
law 22307
subst 22304 22302 1438 22306 22308
addS 1438 0
law 22310
subst 22301 22303 22299 22309 22311
refl 22294
law 22313
subst 22300 22294 22299 22312 22314
= 16402 208
refl 489
law 22317
subst 22316 70 1438 7783 22318
subst 22293 22299 22294 22315 22319
subst 22293 22294 22113 22298 22320
refl 22290
law 22322
subst 22292 489 22113 22321 22323
* 1 16402
= 22109 22325
= 22108 1
+ 7160 51
spec 22168 51 22169
s 7160
+ 2148 51
= 1 22331
= 22331 1
+ 7160 0
s 22334
+ 2148 0
s 22336
= 22337 208
add0 7160
law 22339
refl 22335
law 22341
subst 22338 22334 7160 22340 22342
addS 7160 0
law 22344
subst 22333 22335 22330 22343 22345
refl 22328
law 22347
subst 22332 22328 22330 22346 22348
= 22108 208
refl 494
law 22351
subst 22350 69 7160 7664 22352
subst 22327 22330 22328 22349 22353
subst 22327 22328 22112 22329 22354
refl 495
law 22356
subst 22326 494 22112 22355 22357
subst 22111 22290 22114 22324 22358
subst 22111 22114 22107 22289 22359
subst 22110 495 22107 22360 22357
+ 22106 51
+ 2547 2148
+ 22120 22363
+ 22364 51
= 22365 1
+ 51 22105
+ 22104 22367
+ 22120 319
+ 51 22129
= 22369 22370
* 17 20888
+ 22372 8
+ 22372 1
+ 5 22374
= 22373 22375
all 22376
spec 34 22104 2765
spec 22377 51 22378
spec 22371 22105 22379
+ 22105 51
+ 22104 22381
+ 22363 51
+ 22120 22383
= 22384 22129
= 22383 1
+ 1438 22112
+ 2547 319
= 22388 22145
spec 22137 51 22138
spec 22389 7160 22390
+ 1438 22328
+ 2547 22331
= 22393 22131
refl 22392
law 22395
subst 22394 22328 22112 22329 22396
+ 22363 1
+ 2547 22166
= 22398 22399
+ 2143 5
+ 22401 1
= 22402 22134
all 22403
spec 23 1438 2765
spec 22404 7160 22405
spec 22400 51 22406
subst 22386 22392 22387 22397 22407
subst 22386 22387 22367 22391 22408
refl 22382
law 22410
subst 22385 22381 22367 22409 22411
+ 22364 1
+ 22120 22398
= 22413 22414
+ 22372 5
+ 22416 1
= 22417 22373
all 22418
spec 23 22104 2765
spec 22419 22105 22420
spec 22415 51 22421
subst 22366 22382 22368 22412 22422
subst 22366 22368 22107 22380 22423
s 22106
= 1 22365
+ 22106 0
s 22427
+ 22364 0
s 22429
= 22430 208
add0 22106
law 22432
refl 22428
law 22434
subst 22431 22427 22106 22433 22435
addS 22106 0
law 22437
subst 22366 22428 22425 22436 22438
refl 22362
law 22440
subst 22426 22362 22425 22439 22441
= 22100 208
= 22099 1
* 1 7160
+ 22445 5
+ 1 22446
* 17 22447
+ 7150 17
+ 5 22449
* 127 22450
= 22451 1
* 17 22446
+ 70 22453
* 127 22449
+ 163 22455
= 22456 1
+ 1438 22453
+ 2547 22455
= 22459 22131
= 22455 1
* 17 22445
+ 22462 69
* 127 7150
+ 22464 436
= 22465 1
+ 22104 69
+ 22120 436
= 22468 22129
refl 22467
law 22470
subst 22469 69 7160 7664 22471
+ 1 436
= 22465 22473
= 22464 1
* 17 7160
* 1 22476
* 5 21527
= 22478 59
= 21527 1
* 7160 17
spec 10192 17 10193
* 69 17
= 21533 1150
refl 22483
law 22485
subst 22484 69 7160 7664 22486
= 1 21533
spec 10202 17 10203
subst 22488 22483 22476 22489 22486
subst 22480 22483 22481 22487 22490
subst 22480 22481 22103 22482 22491
refl 22477
law 22493
subst 22479 22476 22103 22492 22494
* 1438 7160
spec 8149 7160 8150
* 70 7160
* 163 2148
= 22499 7153
refl 22498
law 22501
subst 22500 70 1438 7783 22502
= 1 22499
spec 7180 7160 8161
subst 22504 22498 22462 22505 22502
subst 22475 22498 22496 22503 22506
subst 22475 22496 22477 22497 22507
subst 22475 22477 22104 22495 22508
refl 22463
law 22510
subst 22474 22462 22104 22509 22511
subst 22466 22467 22118 22472 22512
+ 7150 1
* 127 22514
+ 22464 341
= 22515 22516
spec 21076 22445 21077
spec 22517 5 22518
subst 22461 22463 22118 22513 22519
refl 22458
law 22521
subst 22460 22453 22118 22520 22522
+ 1 22455
= 22456 22524
refl 22454
law 22526
subst 22525 70 1438 7783 22527
subst 22457 22458 22124 22523 22528
spec 21076 1 21077
spec 20336 22446 22530
subst 22452 22454 22124 22529 22531
subst 22452 22124 22106 22140 22532
= 22099 341
= 22098 1
+ 22446 1
+ 22449 5
= 22537 1
+ 22445 13
+ 7150 8
+ 5 22514
= 22540 22541
* 17 7155
+ 22543 8
+ 22543 1
+ 5 22545
= 22544 22546
all 22547
spec 34 22445 2765
spec 22548 1 22549
spec 22542 5 22550
+ 22445 8
+ 7150 18
= 22553 22514
refl 22552
law 22555
subst 22554 8 13 10903 22556
+ 22449 1
+ 7150 25
= 22558 22559
+ 22543 5
+ 22561 1
= 22562 22544
all 22563
spec 23 22445 2765
spec 22564 5 22565
spec 22560 1 22566
subst 22538 22552 22539 22557 22567
subst 22538 22539 22447 22551 22568
= 22098 13
= 22097 1
* 5 22113
* 17 16436
= 22573 1
+ 5 22445
spec 8858 22445 8859
* 5 1438
+ 20321 22577
* 17 2547
+ 7696 22579
= 22580 1
+ 5 22577
+ 17 22579
= 22583 25
= 22579 1
* 64 17
spec 7163 17 7165
* 59 17
* 69 127
= 22589 1150
refl 22588
law 22591
subst 22590 59 64 7173 22592
= 1 22589
spec 84 17 7183
subst 22594 22588 22577 22595 22592
subst 22585 22588 22586 22593 22596
subst 22585 22586 22445 22587 22597
refl 22582
law 22599
subst 22584 22577 22445 22598 22600
+ 1 22579
= 22580 22602
refl 22578
law 22604
subst 22603 20321 5 14285 22605
subst 22581 22582 22575 22601 22606
spec 20352 1438 20353
subst 22574 22578 22575 22607 22608
subst 22574 22575 22446 22576 22609
= 22097 70
refl 490
law 22612
subst 22611 489 22113 22321 22613
subst 22571 22572 22446 22610 22614
refl 491
law 22616
subst 22570 490 22446 22615 22617
subst 22535 22536 22447 22569 22618
refl 492
law 22620
subst 22534 491 22447 22619 22621
subst 22444 22448 22106 22533 22622
refl 493
law 22624
subst 22443 492 22106 22623 22625
subst 22101 22425 22362 22442 22626
subst 22101 22362 22107 22424 22627
subst 22101 22107 495 22361 22628
gen 22629
gen 22630
gen 22631
mp 499 22096 22632
intro 22633
* 17077 5
* 17693 1
s 22636
= 22635 22637
imp 22638 89
all 22639
imp 22640 89
imp 22641 89
all 22642
imp 22643 89
= 58 282
imp 22645 89
all 22646
spec 18436 208 2765
spec 323 1 2765
mp 323 22648 22649
= 128 142
imp 22651 89
all 22652
imp 22653 89
spec 8330 127 8343
+ 208 5
= 22656 17
spec 508 5 2765
+ 6 17
= 22659 1
+ 51 13
+ 183 5
= 1 22662
= 22662 1
+ 5213 5
= 22665 1
+ 51 18
= 22667 319
refl 21659
law 22669
subst 22668 8 13 10903 22670
+ 5213 1
+ 51 25
= 22672 22673
spec 22149 5 22150
spec 22674 1 22675
subst 22666 21659 22661 22671 22676
= 22662 13
= 183 1
spec 8858 51 8859
= 1 5220
= 5220 1
= 5229 208
refl 15855
law 22684
subst 22683 9977 5 9979 22685
addS 5 0
law 22687
subst 22682 15855 6 22686 22688
refl 15850
law 22690
subst 22681 15850 6 22689 22691
subst 22679 15850 4382 22680 22692
refl 7
law 22694
subst 22678 6 4382 22693 22695
subst 22664 22147 22661 22677 22696
subst 22663 7 22661 22697 22695
+ 319 5
spec 22149 1 22150
spec 22148 5 22700
= 22659 42
refl 22656
law 22703
subst 22702 208 319 15875 22704
subst 22660 22699 22661 22701 22705
subst 22660 22661 7 22698 22706
subst 22660 7 17 2765 22707
mp 22657 22658 22708
intro 22709
mp 510 22655 22710
mp 22654 22711 2765
mp 1988 22650 22712
* 18577 5
s 22019
= 22714 22715
imp 22716 89
all 22717
imp 22718 89
imp 22719 89
all 22720
imp 22721 89
* 17077 1
* 17076 17076
* 17076 22724
s 22725
= 22723 22726
imp 22727 89
all 22728
= 319 17076
imp 22730 89
all 22731
imp 22732 89
spec 434 467 2765
= 319 655
imp 22735 89
all 22736
imp 22737 89
imp 332 22738
imp 9198 22739
spec 339 183 2765
spec 22740 282 22741
mp 9194 22742 19885
mp 8421 22743 2765
mp 22733 22734 22744
* 650 777
s 22746
* 22747 5
s 22004
= 22748 22749
imp 22750 89
all 22751
imp 22752 89
imp 22753 89
all 22754
imp 22755 89
* 648 18576
* 16365 22757
+ 22758 5
* 18577 22759
= 22760 22715
imp 22761 89
all 22762
imp 22763 89
* 386 17076
* 9294 22765
+ 22766 1
spec 22754 22767 2765
* 17077 22767
* 17693 22766
s 22770
= 22769 22771
spec 22762 22766 2765
= 22760 1
* 17077 22766
+ 22775 22723
* 18577 22758
+ 22777 22714
= 22778 1
+ 22775 22726
* 18576 18576
* 18576 22781
s 22782
+ 22777 22783
= 22784 1
* 600 22766
s 22786
+ 22775 22787
* 17631 22758
s 22789
+ 22777 22790
= 22791 1
+ 17077 600
* 22793 22766
s 22794
+ 18577 17631
* 22796 22758
s 22797
* 1 22758
s 22799
= 22798 22800
= 1 17722
= 17722 1
+ 386 183
* 22804 599
s 22805
+ 648 386
* 22807 606
s 22808
= 22809 1
+ 17076 600
s 22811
= 1 22796
+ 18577 1
+ 18576 1
s 22815
= 22814 22816
spec 11 17076 2765
spec 22817 600 22818
refl 22793
law 22820
subst 22813 22793 22812 22819 22821
= 22809 208
* 22807 1
+ 658 391
= 22824 22825
+ 650 5
* 22827 1
+ 19163 59
= 22828 22829
all 22830
spec 80 386 2765
spec 22831 183 22832
spec 22826 599 22833
refl 22806
law 22835
subst 22823 22805 22811 22834 22836
subst 22810 22812 22793 22822 22837
s 10072
= 17722 22839
+ 386 17
s 22841
= 1 22807
addS 386 17
law 22844
refl 22804
law 22846
subst 22843 22804 22842 22845 22847
= 650 208
+ 648 127
= 1 22850
refl 22841
law 22852
subst 22851 22841 142 2765 22853
refl 648
law 22855
subst 22849 142 22841 22854 22856
subst 4394 22842 22804 22848 22857
refl 17693
law 22859
subst 22840 648 22804 22858 22860
subst 22803 22806 22793 22838 22861
subst 22802 17693 22793 22862 22860
refl 22795
law 22864
subst 22801 22793 17693 22863 22865
+ 22775 22786
s 22867
+ 22777 22789
s 22869
= 22870 208
= 1 22797
* 22796 1
* 18577 1
* 17631 1
+ 22874 22875
= 22873 22876
+ 22747 5
* 22878 1
* 22747 1
+ 22880 59
= 22879 22881
all 22882
spec 80 17077 2765
spec 22883 600 22884
spec 22877 22766 22885
refl 22794
law 22887
subst 22872 22794 22867 22886 22888
refl 22868
law 22890
subst 22871 22867 22794 22889 22891
addS 22775 22786
law 22893
subst 22792 22868 22795 22892 22894
subst 22792 22795 22771 22866 22895
+ 22777 208
= 22784 22897
= 1 22789
= 22789 1
* 183 9294
* 599 22765
* 22901 22902
* 606 22757
* 1 22904
= 22905 22782
* 386 16365
= 1 22907
= 22907 1
* 386 9280
* 386 17
* 648 22911
= 22912 658
refl 22910
law 22914
subst 22913 9280 599 2765 22915
+ 7150 2547
+ 7160 22917
+ 5 22918
= 1 22912
= 22912 1
+ 5 7160
* 14518 22922
* 4358 20869
= 22924 1
+ 22922 22917
+ 20869 1
+ 17 22166
= 22927 22928
spec 20230 7160 20231
spec 22929 22917 22930
* 51 22922
* 127 22922
+ 22932 22933
* 51 20869
* 142 20869
+ 22935 22936
= 22937 1
+ 22922 22933
+ 20869 22936
= 22940 22927
= 22936 1
+ 2547 7150
spec 16442 7150 16443
* 127 7160
+ 163 22945
* 142 2148
+ 161 22947
= 22948 1
+ 2547 22945
+ 2143 22947
= 22951 16440
= 22947 1
* 5 436
* 17 2020
= 22955 70
refl 22954
law 22957
subst 22956 436 2148 7199 22958
* 2547 17
spec 7237 17 7238
* 163 17
* 161 127
= 22963 1150
refl 22962
law 22965
subst 22964 163 2547 13794 22966
= 1 22963
spec 13800 17 13801
subst 22968 22962 22945 22969 22966
subst 22953 22962 22960 22967 22970
subst 22953 22960 22954 22961 22971
subst 22953 22954 7150 22959 22972
refl 22950
law 22974
subst 22952 22945 7150 22973 22975
+ 1 22947
= 22948 22977
refl 22946
law 22979
subst 22978 163 2547 13794 22980
subst 22949 22950 22943 22976 22981
* 142 25
+ 161 1011
= 22983 22984
* 282 8
+ 1894 1342
= 22986 22987
all 22988
spec 74 127 2765
spec 22989 5 22990
spec 22985 7160 22991
subst 22942 22946 22943 22982 22992
subst 22942 22943 22917 22944 22993
refl 22939
law 22995
subst 22941 22933 22917 22994 22996
+ 1 22936
= 22937 22998
= 22935 1
* 51 7160
+ 248 23001
+ 11776 21604
= 23003 1
+ 5 23001
+ 17 21604
= 23006 25
spec 56 7160 2765
refl 23005
law 23009
subst 23007 23001 7160 23008 23010
+ 1 21604
= 23003 23012
refl 23002
law 23014
subst 23013 248 5 16595 23015
subst 23004 23005 22922 23011 23016
spec 21624 7160 21630
subst 23000 23002 22922 23017 23018
refl 22934
law 23020
subst 22999 22932 22922 23019 23021
subst 22938 22939 22926 22997 23022
spec 16602 22922 16603
subst 22925 22934 22926 23023 23024
subst 22925 22926 22919 22931 23025
* 14518 9280
* 4358 22911
= 23028 16600
= 22911 1
* 5213 5
* 14518 17
= 23032 1
+ 248 69
+ 11776 436
= 23035 1
+ 5 69
+ 17 436
= 23038 25
refl 23037
law 23040
subst 23039 69 7160 7664 23041
= 23035 22473
refl 23034
law 23044
subst 23043 248 5 16595 23045
subst 23036 23037 22922 23042 23046
= 21704 21707
spec 4386 17 4387
spec 23048 5 23049
subst 23033 23034 22922 23047 23050
= 22911 1438
refl 9280
law 23053
subst 23052 183 5213 5244 23054
subst 23030 23031 22922 23051 23055
refl 23027
law 23057
subst 23029 9280 22922 23056 23058
* 1 22911
= 22912 23060
subst 23061 386 14518 16621 22915
subst 22921 23027 22923 23059 23062
subst 22921 22923 22919 23026 23063
subst 22920 22910 22919 23064 22915
* 5213 16578
+ 17 2143
* 14518 23067
= 23068 1
+ 7160 7150
+ 16578 23070
+ 2148 22543
+ 23067 23072
= 23073 1
+ 2547 23070
+ 5 23075
+ 2143 23072
+ 17 23077
= 23078 25
= 23077 1
+ 7160 22943
+ 2143 22543
+ 2148 23082
= 23083 22166
refl 23081
law 23085
subst 23084 22943 22917 22944 23086
+ 2143 22166
+ 2148 16440
= 23088 23089
+ 884 8
+ 884 1
+ 5 23092
= 23091 23093
all 23094
spec 34 2547 2765
spec 23095 7160 23096
spec 23090 7150 23097
subst 23080 23081 22918 23087 23098
refl 23076
law 23100
subst 23079 23075 22918 23099 23101
+ 23067 1
+ 17 16440
= 23103 23104
spec 20230 2547 20231
spec 23105 23070 23106
subst 23074 23076 22919 23102 23107
* 51 16578
* 17 16578
+ 23109 23110
* 51 23067
* 127 23067
+ 23112 23113
= 23114 1
+ 16578 23110
+ 23067 23113
= 23117 23103
= 23113 1
+ 69 22579
* 127 2143
+ 436 23121
= 23122 1
+ 7160 22579
+ 2148 23121
= 23125 22166
= 23121 1
* 7160 127
spec 10192 127 10193
* 436 142
= 23130 7196
refl 22589
law 23132
subst 23131 69 7160 7664 23133
= 1 23130
spec 10202 127 10203
subst 23135 22589 22579 23136 23133
subst 23127 22589 23128 23134 23137
subst 23127 23128 7150 23129 23138
refl 23124
law 23140
subst 23126 22579 7150 23139 23141
+ 1 23121
= 23122 23143
refl 23120
law 23145
subst 23144 69 7160 7664 23146
subst 23123 23124 23070 23142 23147
* 127 25
+ 436 341
= 23149 23150
spec 21076 5 21077
spec 23151 2547 23152
subst 23119 23120 23070 23148 23153
refl 23116
law 23155
subst 23118 23110 23070 23154 23156
+ 1 23113
= 23114 23158
= 23112 1
+ 248 22256
* 51 2143
+ 11776 23162
= 23163 1
+ 5 22256
+ 17 23162
= 23166 25
spec 56 2547 2765
refl 23165
law 23169
subst 23167 22256 2547 23168 23170
+ 1 23162
= 23163 23172
refl 23161
law 23174
subst 23173 248 5 16595 23175
subst 23164 23165 16578 23171 23176
spec 21624 2547 21630
subst 23160 23161 16578 23177 23178
refl 23111
law 23180
subst 23159 23109 16578 23179 23181
subst 23115 23116 23071 23157 23182
spec 23048 16578 23049
subst 23069 23111 23071 23183 23184
subst 23069 23071 22919 23108 23185
* 5213 9294
* 14518 16365
= 23188 21704
refl 23187
law 23190
subst 23189 9294 16578 16625 23191
* 1 16365
= 22907 23193
refl 22901
law 23195
subst 23194 183 5213 5244 23196
subst 22909 23187 23066 23192 23197
subst 22909 23066 22919 23186 23198
subst 22909 22919 22910 23065 23199
subst 22909 22910 17076 22916 23200
subst 22908 22901 17076 23201 23196
* 18576 1
= 23203 22782
= 1 22904
= 22904 1
* 599 386
* 23207 17076
* 606 648
* 23209 18576
* 1 18576
= 23210 23211
spec 10073 386 10074
refl 23208
law 23214
subst 23212 23207 17076 23213 23215
= 1 23210
* 23209 1
* 606 658
= 23218 23219
spec 10099 386 10100
spec 23220 17076 23221
subst 23217 23208 22902 23222 23215
subst 23206 23208 22724 23216 23223
refl 22902
law 23225
subst 23205 22902 22724 23224 23226
refl 22725
law 23228
subst 23204 22724 22902 23227 23229
subst 22906 17076 22901 23202 23230
* 16365 1
* 17631 23232
* 22907 2288
= 23233 23234
* 17677 59
* 655 4013
= 23236 23237
all 23238
* 15008 59
* 972 70
= 23240 23241
all 23242
all 23243
spec 442 183 2765
spec 23244 599 23245
spec 23239 9294 23246
spec 23235 22765 23247
subst 22900 22903 22725 23231 23248
refl 22786
law 23250
subst 22899 22786 22725 23249 23251
refl 22780
law 23253
subst 22898 22725 22786 23252 23254
subst 22785 22788 22771 22896 23255
+ 22777 1
= 22778 23257
refl 22776
law 23259
subst 23258 22723 22726 2765 23260
subst 22779 22780 22771 23256 23261
+ 22758 1
* 18577 23263
+ 22777 22874
= 23264 23265
* 22747 8
+ 22748 22880
= 23267 23268
all 23269
spec 74 17077 2765
spec 23270 22766 23271
spec 23266 1 23272
subst 22774 22776 22771 23262 23273
mp 22772 22773 23274
intro 23275
mp 22764 22768 23276
intro 23277
mp 22756 2765 23278
intro 23279
gen 23280
mp 22729 22745 23281
intro 23282
dne 23283
mp 22722 2765 23284
intro 23285
gen 23286
mp 22647 22713 23287
intro 23288
dne 23289
mp 22644 2765 23290
intro 23291
gen 23292
mp 465 2765 23293
intro 23294
dne 23295
intro 23296
intro 23297
intro 23298
intro 23299
gen 23300
gen 23301
gen 23302
gen 23303
mp 488 22634 23304
intro 23305
* 2020 69
= 23307 1
* 127 83
* 127 69
* 142 23310
= 23311 1
* 127 7162
* 161 163
= 1 23314
spec 13800 70 13801
refl 438
law 23317
subst 23315 438 23313 23316 23318
= 23311 1011
= 23310 1
* 17 163
= 1 23322
= 23322 1
= 23322 70
refl 7162
law 23326
subst 23325 70 1438 7783 23327
subst 23324 22577 22445 22598 23328
subst 23323 7162 22445 23329 23327
* 17 64
= 22945 1
= 22954 59
refl 2385
law 23334
subst 23333 69 7160 7664 23335
* 1438 5
spec 8149 5 8150
* 70 5
= 22962 1438
refl 23339
law 23341
subst 23340 70 1438 7783 23342
= 1 22962
spec 7180 5 8161
subst 23344 23339 23331 23345 23342
subst 23332 23339 23337 23343 23346
subst 23332 23337 2385 23338 23347
subst 23332 2385 22445 23336 23348
= 23310 341
refl 83
law 23351
subst 23350 59 64 7173 23352
subst 23321 23331 22445 23349 23353
subst 23321 22445 7162 23330 23354
refl 23309
law 23356
subst 23320 83 7162 23355 23357
subst 23312 23313 438 23319 23358
spec 21541 59 21542
subst 23308 23309 438 23359 23360
gen 23361
gen 23362
gen 23363
gen 23364
mp 443 23306 23365
intro 23366
* 17 22102
s 23368
= 9283 23369
imp 23370 89
all 23371
imp 23372 89
s 59
* 6 23374
= 23375 429
spec 23371 23374 2765
s 64
* 208 23378
* 1 1
* 1 23380
s 23381
= 23379 23382
* 6 5
s 23384
* 17311 23385
= 23386 1
+ 23380 23381
+ 23380 23388
+ 23380 23389
+ 1 23390
+ 1 23391
+ 1 23392
+ 51 23393
+ 51 23394
* 208 208
* 208 23396
s 23397
* 6 6
* 6 23399
s 23400
= 1 23401
= 23401 1
+ 23394 51
+ 427 428
+ 427 23405
+ 427 23406
+ 5 23407
+ 5 23408
+ 5 23409
+ 51 23410
+ 23411 51
= 23412 1
+ 23393 51
+ 51 23414
+ 23410 51
+ 51 23416
= 23417 319
= 23416 1
+ 51 23392
+ 1 23420
spec 21660 23392 21662
+ 23392 51
+ 1 23423
+ 23409 51
+ 5 23425
= 23426 8
= 23425 1
+ 51 23391
+ 1 23429
spec 21660 23391 21662
+ 23391 51
+ 1 23432
+ 23408 51
+ 5 23434
= 23435 8
= 23434 1
+ 51 23390
+ 1 23438
spec 21660 23390 21662
+ 23390 51
+ 1 23441
+ 23407 51
+ 5 23443
= 23444 8
= 23443 1
+ 51 23389
+ 23380 23447
+ 427 319
+ 427 1
+ 51 23450
= 23449 23451
+ 22102 8
+ 22102 1
+ 5 23454
= 23453 23455
all 23456
spec 34 23380 2765
spec 23457 51 23458
spec 23452 23389 23459
+ 23389 51
+ 23380 23461
+ 23406 51
+ 427 23463
= 23464 23450
= 23463 1
+ 51 23388
+ 23380 23467
spec 23452 23388 23459
+ 23388 51
+ 23380 23470
+ 23405 51
+ 427 23472
= 23473 23450
= 23472 1
+ 51 23381
+ 23380 23476
spec 23452 23381 23459
+ 23381 51
+ 23380 23479
+ 428 51
+ 427 23481
= 23482 23450
+ 428 1
+ 1 428
= 23484 23485
spec 15 23381 2765
spec 23486 51 23487
refl 23480
law 23489
subst 23483 23479 23476 23488 23490
+ 23405 1
+ 427 23484
= 23492 23493
+ 22102 5
+ 23495 1
= 23496 23453
all 23497
spec 23 23380 2765
spec 23498 23381 23499
spec 23494 51 23500
subst 23475 23480 23477 23491 23501
subst 23475 23477 23467 23478 23502
refl 23471
law 23504
subst 23474 23470 23467 23503 23505
+ 23406 1
+ 427 23492
= 23507 23508
spec 23498 23388 23499
spec 23509 51 23510
subst 23466 23471 23468 23506 23511
subst 23466 23468 23447 23469 23512
refl 23462
law 23514
subst 23465 23461 23447 23513 23515
+ 23407 1
+ 427 23507
= 23517 23518
spec 23498 23389 23499
spec 23519 51 23520
subst 23446 23462 23448 23516 23521
subst 23446 23448 23438 23460 23522
refl 23442
law 23524
subst 23445 23441 23438 23523 23525
+ 23408 1
+ 5 23517
= 23527 23528
spec 22 23390 20272
spec 23529 51 23530
subst 23437 23442 23439 23526 23531
subst 23437 23439 23429 23440 23532
refl 23433
law 23534
subst 23436 23432 23429 23533 23535
+ 23409 1
+ 5 23527
= 23537 23538
spec 22 23391 20272
spec 23539 51 23540
subst 23428 23433 23430 23536 23541
subst 23428 23430 23420 23431 23542
refl 23424
law 23544
subst 23427 23423 23420 23543 23545
+ 23410 1
+ 5 23537
= 23547 23548
spec 22 23392 20272
spec 23549 51 23550
subst 23419 23424 23421 23546 23551
subst 23419 23421 23394 23422 23552
refl 23415
law 23554
subst 23418 23414 23394 23553 23555
+ 23411 1
+ 51 23547
= 23557 23558
spec 22149 23393 22150
spec 23559 51 23560
subst 23413 23415 23395 23556 23561
s 23394
= 1 23412
+ 23394 0
s 23565
+ 23411 0
s 23567
= 23568 208
add0 23394
law 23570
refl 23566
law 23572
subst 23569 23565 23394 23571 23573
addS 23394 0
law 23575
subst 23413 23566 23563 23574 23576
refl 23404
law 23578
subst 23564 23404 23563 23577 23579
= 23401 208
= 23400 1
+ 1 23380
+ 1 23583
+ 51 23584
* 319 23585
+ 5 427
+ 5 23587
+ 51 23588
* 4382 23589
= 23590 1
+ 1 23389
+ 23585 23592
+ 5 23406
+ 23589 23594
= 23595 1
+ 23584 23592
+ 51 23597
+ 23588 23594
+ 51 23599
= 23600 319
= 23599 1
+ 23583 23592
+ 1 23603
+ 23587 23594
+ 5 23605
= 23606 8
= 23605 1
+ 23380 23592
+ 1 23609
+ 427 23594
+ 5 23611
= 23612 8
+ 427 8
+ 5 23450
= 23614 23615
spec 23457 1 23458
spec 23616 23389 23617
refl 23610
law 23619
subst 23613 23609 23391 23618 23620
+ 23587 1
= 23622 23615
spec 22 23380 20272
spec 23623 23592 23624
subst 23608 23610 23392 23621 23625
refl 23604
law 23627
subst 23607 23603 23392 23626 23628
+ 23588 1
+ 5 23622
= 23630 23631
spec 22 23583 20272
spec 23632 23592 23633
subst 23602 23604 23393 23629 23634
refl 23598
law 23636
subst 23601 23597 23393 23635 23637
+ 23589 1
+ 51 23630
= 23639 23640
spec 22149 23584 22150
spec 23641 23592 23642
subst 23596 23598 23394 23638 23643
* 51 23585
* 1 23585
+ 23645 23646
* 51 23589
* 5 23589
+ 23648 23649
= 23650 1
+ 23585 23646
+ 23589 23649
= 23653 23639
= 23649 1
* 1 23584
+ 52 23656
* 5 23588
+ 20321 23658
= 23659 1
+ 1 23656
+ 5 23658
= 23662 8
= 23658 1
* 1 23583
+ 23380 23665
* 5 23587
+ 427 23667
= 23668 23450
* 5 8
+ 427 59
= 23670 23671
spec 73 1 20373
spec 23672 23380 23673
refl 23666
law 23675
subst 23669 23665 23388 23674 23676
spec 23672 23583 23673
subst 23664 23666 23389 23677 23678
refl 23661
law 23680
subst 23663 23656 23389 23679 23681
+ 1 23658
= 23659 23683
refl 23657
law 23685
subst 23684 52 1 12011 23686
subst 23660 23661 23592 23682 23687
spec 20387 23584 20388
subst 23655 23657 23592 23688 23689
refl 23652
law 23691
subst 23654 23646 23592 23690 23692
+ 1 23649
= 23650 23694
= 23648 1
* 51 23584
+ 22253 23697
* 51 23588
+ 22253 23699
= 23700 1
+ 51 23697
+ 51 23699
= 23703 319
= 23699 1
* 51 23583
+ 55 23706
* 51 23587
+ 248 23708
= 23709 1
+ 1 23706
+ 5 23708
= 23712 8
= 23708 1
* 51 23380
+ 55 23715
* 51 427
+ 248 23717
= 23718 1
+ 1 23715
+ 5 23717
= 23721 8
spec 56 23380 2765
refl 23720
law 23724
subst 23722 23715 23380 23723 23725
+ 1 23717
= 23718 23727
refl 23716
law 23729
subst 23728 55 1 15791 23730
subst 23719 23720 23583 23726 23731
spec 21628 1 21629
spec 21627 23380 23733
subst 23714 23716 23583 23732 23734
refl 23711
law 23736
subst 23713 23706 23583 23735 23737
+ 1 23708
= 23709 23739
refl 23707
law 23741
subst 23740 55 1 15791 23742
subst 23710 23711 23584 23738 23743
spec 21627 23583 23733
subst 23705 23707 23584 23744 23745
refl 23702
law 23747
subst 23704 23697 23584 23746 23748
+ 1 23699
= 23700 23750
refl 23698
law 23752
subst 23751 22253 51 22268 23753
subst 23701 23702 23585 23749 23754
spec 22275 23584 22276
subst 23696 23698 23585 23755 23756
refl 23647
law 23758
subst 23695 23645 23585 23757 23759
subst 23651 23652 23593 23693 23760
spec 4386 1 4387
spec 4385 23585 23762
subst 23591 23647 23593 23761 23763
subst 23591 23593 23394 23644 23764
* 319 23396
* 4382 23399
= 23767 4383
= 23399 1
* 319 319
* 4382 4382
= 23771 1
+ 319 23583
spec 22148 23583 22700
* 1 319
+ 22273 23775
* 51 4382
* 5 4382
+ 23777 23778
= 23779 1
+ 319 23775
+ 4382 23778
= 23782 22147
= 23778 1
+ 52 23380
+ 20321 427
+ 1 427
= 23786 23787
refl 23785
law 23789
subst 23788 52 1 12011 23790
spec 20387 1 20388
subst 23784 23785 23583 23791 23792
refl 23781
law 23794
subst 23783 23775 23583 23793 23795
+ 1 23778
= 23779 23797
= 23777 1
+ 22253 248
= 23800 1
+ 51 55
+ 51 248
= 23803 319
refl 23802
law 23805
subst 23804 55 1 15791 23806
+ 1 248
= 23800 23808
refl 22274
law 23810
subst 23809 22253 51 22268 23811
subst 23801 23802 319 23807 23812
spec 22275 1 22276
subst 23799 22274 319 23813 23814
refl 23776
law 23816
subst 23798 22273 319 23815 23817
subst 23780 23781 23773 23796 23818
spec 4385 319 23762
subst 23772 23776 23773 23819 23820
subst 23772 23773 23585 23774 23821
* 319 208
* 4382 6
= 23824 4383
refl 23823
law 23826
subst 23825 208 319 15875 23827
* 1 6
= 23399 23829
refl 23396
law 23831
subst 23830 208 319 15875 23832
subst 23769 23823 23770 23828 23833
subst 23769 23770 23585 23822 23834
refl 23766
law 23836
subst 23768 23396 23585 23835 23837
* 1 23399
= 23400 23839
refl 23397
law 23841
subst 23840 208 319 15875 23842
subst 23582 23766 23586 23838 23843
subst 23582 23586 23394 23765 23844
refl 23398
law 23846
subst 23581 23397 23394 23845 23847
subst 23403 23563 23404 23580 23848
subst 23403 23404 23395 23562 23849
subst 23402 23398 23395 23850 23847
+ 51 319
+ 51 23583
* 23852 23853
+ 51 4382
+ 51 23587
* 23855 23856
= 23857 1
+ 1 23592
+ 51 23859
+ 23853 23860
+ 5 23594
+ 51 23862
+ 23856 23863
= 23864 1
+ 23583 23860
+ 51 23866
+ 23587 23863
+ 51 23868
= 23869 319
= 23868 1
+ 23380 23860
+ 1 23872
+ 427 23863
+ 5 23874
= 23875 8
= 23874 1
+ 23380 23859
+ 51 23878
+ 427 23862
+ 51 23880
= 23881 319
= 23880 1
spec 23616 23592 23617
subst 23883 23610 23392 23621 23884
refl 23879
law 23886
subst 23882 23878 23392 23885 23887
spec 23452 23859 23459
subst 23877 23879 23420 23888 23889
refl 23873
law 23891
subst 23876 23872 23420 23890 23892
spec 23623 23860 23624
subst 23871 23873 23421 23893 23894
subst 23871 23421 23394 23422 23895
refl 23867
law 23897
subst 23870 23866 23394 23896 23898
+ 23856 1
+ 51 23622
= 23900 23901
spec 22149 23583 22150
spec 23902 23860 23903
subst 23865 23867 23395 23899 23904
* 51 23853
* 319 23853
+ 23906 23907
* 51 23856
* 4382 23856
+ 23909 23910
= 23911 1
+ 23853 23907
+ 23856 23910
= 23914 23900
= 23910 1
+ 1 23388
+ 23853 23917
+ 5 23405
+ 23856 23919
= 23920 1
+ 23583 23917
+ 51 23922
+ 23587 23919
+ 51 23924
= 23925 319
= 23924 1
+ 23380 23917
+ 1 23928
+ 427 23919
+ 5 23930
= 23931 8
spec 23616 23388 23617
refl 23929
law 23934
subst 23932 23928 23592 23933 23935
spec 23623 23917 23624
subst 23927 23929 23859 23936 23937
refl 23923
law 23939
subst 23926 23922 23859 23938 23940
spec 23902 23917 23903
subst 23921 23923 23860 23941 23942
* 1 23853
+ 23906 23944
* 5 23856
+ 23909 23946
= 23947 1
+ 23853 23944
+ 23856 23946
= 23950 23900
= 23946 1
+ 52 23665
+ 20321 23667
= 23954 1
+ 1 23665
+ 5 23667
= 23957 8
refl 23956
law 23959
subst 23958 23665 23388 23674 23960
+ 1 23667
= 23954 23962
refl 23953
law 23964
subst 23963 52 1 12011 23965
subst 23955 23956 23917 23961 23966
spec 20387 23583 20388
subst 23952 23953 23917 23967 23968
refl 23949
law 23970
subst 23951 23944 23917 23969 23971
+ 1 23946
= 23947 23973
= 23909 1
+ 22253 23706
+ 22253 23708
= 23977 1
+ 51 23706
+ 51 23708
= 23980 319
refl 23979
law 23982
subst 23981 23706 23583 23735 23983
= 23977 23739
refl 23976
law 23986
subst 23985 22253 51 22268 23987
subst 23978 23979 23853 23984 23988
spec 22275 23583 22276
subst 23975 23976 23853 23989 23990
refl 23945
law 23992
subst 23974 23906 23853 23991 23993
subst 23948 23949 23918 23972 23994
spec 4385 23853 23762
subst 23916 23945 23918 23995 23996
subst 23916 23918 23860 23943 23997
refl 23913
law 23999
subst 23915 23907 23860 23998 24000
+ 1 23910
= 23911 24002
refl 23908
law 24004
subst 24003 23906 23853 23991 24005
subst 23912 23913 23861 24001 24006
* 23855 1
+ 55 4383
= 24008 24009
spec 4386 319 4387
spec 24010 23853 24011
subst 23858 23908 23861 24007 24012
subst 23858 23861 23395 23905 24013
* 208 1
s 24015
* 23852 24016
* 23855 23385
= 24018 24008
= 23385 1
+ 23583 51
+ 23587 51
= 24022 1
+ 51 23380
+ 1 24024
spec 21660 23380 21662
+ 23380 51
+ 1 24027
+ 427 51
+ 5 24029
= 24030 8
= 23450 23787
spec 15 23380 2765
spec 24032 51 24033
refl 24028
law 24035
subst 24031 24027 24024 24034 24036
spec 23623 51 23624
subst 24023 24028 24025 24037 24038
subst 24023 24025 23853 24026 24039
s 23583
= 1 24022
+ 23583 0
s 24043
+ 23587 0
s 24045
= 24046 208
add0 23583
law 24048
refl 24044
law 24050
subst 24047 24043 23583 24049 24051
addS 23583 0
law 24053
subst 24023 24044 24041 24052 24054
refl 24021
law 24056
subst 24042 24021 24041 24055 24057
= 23385 208
= 23384 1
* 319 1
* 4382 5
= 24062 1
+ 55 23380
+ 248 427
= 24065 23787
refl 24064
law 24067
subst 24066 55 1 15791 24068
spec 4385 1 23762
subst 24063 24064 23583 24069 24070
= 23384 64
refl 24015
law 24073
subst 24072 208 319 15875 24074
subst 24060 24061 23583 24071 24075
refl 24016
law 24077
subst 24059 24015 23583 24076 24078
subst 24020 24041 24021 24058 24079
subst 24020 24021 23853 24040 24080
refl 24017
law 24082
subst 24019 24016 23853 24081 24083
* 1 23385
= 23386 24085
s 208
= 17311 1
+ 319 51
+ 4382 51
= 24090 1
+ 51 15847
+ 51 15850
= 24093 319
refl 24092
law 24095
subst 24094 15847 319 15849 24096
spec 22148 51 22700
subst 24091 24092 23852 24097 24098
s 319
= 1 24090
+ 319 0
s 24102
+ 4382 0
s 24104
= 24105 208
add0 319
law 24107
refl 24103
law 24109
subst 24106 24102 319 24108 24110
addS 319 0
law 24112
subst 24091 24103 24100 24111 24113
refl 24089
law 24115
subst 24101 24089 24100 24114 24116
= 17311 208
refl 24087
law 24119
subst 24118 208 319 15875 24120
subst 24088 24100 24089 24117 24121
subst 24088 24089 23852 24099 24122
* 24087 24016
refl 24124
law 24125
subst 24086 24087 23852 24123 24126
subst 23387 24017 23854 24084 24127
subst 23387 23854 23395 24014 24128
subst 23387 23395 23398 23851 24129
subst 23383 208 5 11425 24130
mp 23376 23377 24131
intro 24132
mp 23373 2765 24133
intro 24134
gen 24135
mp 211 11418 24136
intro 24137
dne 24138
intro 24139
gen 24140
mp 435 23367 24141
intro 24142
spec 213 1 2765
mp 207 24144 9551
intro 24145
gen 24146
mp 426 24143 24147
intro 24148
imp 413 89
all 24150
= 18965 17
imp 24152 89
all 24153
imp 24154 89
imp 24155 89
imp 703 24156
imp 24157 89
imp 24158 89
all 24159
imp 24160 89
* 208 5
spec 403 24162 2765
spec 24161 17 24163
imp 711 89
all 24165
imp 24166 89
spec 24165 1 2765
imp 18972 711
* 468 1
+ 24170 5
= 24171 599
imp 24172 89
all 24173
imp 24174 89
imp 24175 89
imp 16806 24176
imp 24177 89
imp 24178 16815
all 24179
= 406 606
imp 24181 89
all 24182
imp 24183 89
imp 24184 89
imp 272 24185
imp 24186 89
= 606 274
imp 24188 89
all 24189
imp 24190 89
imp 24191 89
imp 272 24192
imp 24193 89
imp 24187 24194
all 24195
all 24196
spec 417 127 2765
spec 24197 17 24198
spec 24180 5 24199
spec 24169 1 24200
mp 413 24201 2765
mp 281 24168 24202
intro 24203
mp 24167 2765 24204
intro 24205
gen 24206
mp 24151 24164 24207
intro 24208
dne 24209
gen 24210
gen 24211
gen 24212
mp 424 24149 24213
intro 24214
mp 412 2765 19111
intro 24216
dne 24217
mp 272 2765 24218
mp 410 2765 2765
intro 24220
intro 24221
mp 412 2765 24222
intro 24223
dne 24224
spec 551 1 2765
= 1 19124
subst 24227 406 142 2765 19132
subst 9259 406 274 19133 24228
mp 275 24226 24229
intro 24230
mp 553 2765 24231
intro 24232
gen 24233
mp 409 24225 24234
intro 24235
dne 24236
mp 278 24219 24237
intro 24238
intro 24239
gen 24240
gen 24241
gen 24242
gen 24243
mp 418 24215 24244
intro 24245
= 392 183
imp 24247 89
all 24248
imp 24249 89
imp 24250 89
imp 390 24251
imp 24252 89
imp 24253 89
all 24254
imp 24255 89
imp 402 24256
all 24257
= 11430 0
imp 24259 89
all 24260
imp 24261 89
imp 24262 89
imp 11429 24263
imp 24264 89
imp 24265 89
all 24266
imp 24267 89
ind 402
+ 58 0
= 24270 0
imp 24271 89
all 24272
imp 24273 89
imp 24274 89
imp 323 24275
imp 24276 89
spec 24266 0 2765
mp 323 2765 22649
* 208 0
+ 24280 0
= 24281 0
spec 24272 0 2765
* 6 0
+ 24284 0
= 24285 1
mul0 208
law 24287
add0 24280
law 24289
subst 24286 24280 0 24288 24290
mp 24282 24283 24291
intro 24292
mp 24274 24279 24293
intro 24294
mp 24277 24278 24295
intro 24296
mp 24268 24269 24297
+ 658 5
= 24299 386
imp 24300 89
all 24301
imp 24302 89
imp 24303 89
imp 8322 24304
imp 24305 89
imp 24306 89
all 24307
imp 24308 89
mp 396 2765 2765
intro 24310
intro 24311
mp 398 2765 24312
intro 24313
dne 24314
+ 19163 5
= 24316 648
imp 24317 89
all 24318
imp 24319 89
imp 24320 89
imp 11456 24321
imp 24322 89
imp 24323 89
all 24324
imp 24325 89
= 6 386
imp 24327 89
= 17020 648
imp 24329 89
all 24330
imp 24331 89
+ 658 183
= 24333 386
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
imp 24332 24338
imp 24339 89
spec 24324 6 2765
imp 22679 89
= 17025 5
imp 24343 89
all 24344
imp 24345 89
imp 24342 24346
imp 8338 24347
spec 225 6 2765
spec 24348 386 24349
mp 18313 24350 2765
mp 24328 24351 2765
mp 24332 2765 24352
+ 391 6
= 24354 183
spec 24335 1 2765
+ 655 183
= 24357 1
s 392
s 19154
= 24360 208
refl 24359
law 24362
subst 24361 392 17 2765 24363
addS 391 5
law 24365
subst 24358 24359 183 24364 24366
mp 24355 24356 24367
intro 24368
mp 24337 24353 24369
intro 24370
mp 24340 24341 24371
intro 24372
mp 24326 2765 24373
intro 24374
+ 658 0
= 24376 386
imp 24377 89
all 24378
imp 24379 89
imp 24380 89
imp 9198 24381
imp 24382 89
spec 24324 0 2765
spec 323 127 2765
mp 9198 2765 24385
* 386 208
+ 24387 0
= 24388 183
spec 24378 208 2765
+ 19571 0
= 24391 1
+ 391 386
= 19417 1
+ 64 1
+ 64 183
= 24395 24396
= 1 648
= 1 183
refl 6
law 24400
subst 24399 6 386 2765 24401
refl 386
law 24403
subst 24398 386 6 24402 24404
+ 58 6
refl 24406
law 24407
subst 24397 6 386 24405 24408
subst 24394 24354 183 24367 24409
mulS 386 1
law 24411
add0 24387
law 24413
subst 24392 24387 24393 24412 24414
subst 24392 24393 183 24410 24415
mp 24389 24390 24416
intro 24417
mp 24380 24386 24418
intro 24419
mp 24383 24384 24420
intro 24421
mp 24326 2765 24422
intro 24423
mp 24328 24375 24424
intro 24425
dne 24426
mp 24326 2765 24427
intro 24428
gen 24429
mp 395 24315 24430
intro 24431
dne 24432
intro 24433
mp 398 2765 19309
intro 24435
dne 24436
mp 390 24434 24437
mp 24309 2765 24438
intro 24439
gen 24440
mp 401 2765 24441
intro 24442
dne 24443
intro 24444
gen 24445
mp 24258 24298 24446
gen 24447
mp 404 24246 24448
intro 24449
= 8 386
imp 24451 89
all 24452
imp 24453 89
imp 24454 371
imp 332 24455
all 24456
imp 24457 375
imp 24458 89
imp 24459 89
imp 332 24460
imp 24461 89
imp 24462 89
all 24463
imp 24464 89
imp 383 24465
all 24466
imp 1782 371
imp 332 24468
all 24469
imp 24470 215
imp 24471 89
imp 24472 89
imp 332 24473
imp 24474 89
imp 24475 89
all 24476
imp 24477 89
ind 383
= 59 183
imp 24480 89
all 24481
imp 24482 89
imp 1782 24483
imp 332 24484
all 24485
imp 117 89
imp 24486 24487
imp 24488 89
imp 24489 89
imp 323 24490
imp 24491 89
spec 24476 208 2765
= 319 0
imp 24494 89
all 24495
imp 24496 89
spec 196 0 2765
spec 9207 1 9208
spec 9206 0 24499
mp 332 24500 2765
mp 1782 24501 2765
mp 24497 24498 24502
intro 24503
dne 24504
intro 24505
intro 24506
gen 24507
mp 24486 2765 24508
mp 117 24509 18947
intro 24510
mp 24489 24279 24511
intro 24512
mp 24492 24493 24513
intro 24514
mp 24478 24479 24515
= 8 648
imp 24517 89
all 24518
imp 24519 89
imp 24520 371
imp 332 24521
all 24522
imp 722 89
imp 24523 24524
imp 24525 89
imp 24526 89
imp 332 24527
imp 24528 89
imp 24529 89
all 24530
imp 24531 89
* 5 183
= 319 24533
imp 24534 89
all 24535
imp 24536 89
* 17 386
= 59 24538
imp 24539 89
all 24540
imp 24541 89
imp 24454 24542
imp 332 24543
all 24544
= 128 24533
imp 24546 89
all 24547
imp 24548 89
imp 24549 89
imp 24545 24550
imp 24551 89
imp 24552 89
imp 24537 24553
imp 24554 89
spec 24530 23829 2765
spec 338 6 12255
mp 332 24557 2765
spec 323 5 2765
mp 9571 24558 24559
mp 24537 2765 24560
imp 24399 89
spec 7681 183 7683
imp 451 503
imp 332 24564
spec 24565 1 2765
mp 332 24566 2765
spec 354 17 8323
spec 224 183 19666
mp 24454 24569 2765
mp 24562 24570 2765
mp 390 24568 24571
mp 367 24567 24572
mp 371 24563 24573
mp 24542 2765 24574
intro 24575
= 64 24533
spec 24540 5 2765
= 1438 24538
subst 3826 1 183 2765 3920
* 1 386
= 391 24581
spec 66 183 2765
spec 24582 5 24583
subst 24579 183 1 24580 24584
mp 24577 24578 24585
intro 24586
mp 24542 2765 24587
intro 24588
mp 24562 24576 24589
intro 24590
dne 24591
intro 24592
intro 24593
gen 24594
mp 24545 2765 24595
= 8 24533
imp 24597 89
all 24598
imp 24599 89
spec 12144 1 12145
spec 19810 23829 24601
mp 136 24602 2765
spec 362 1 2765
spec 361 6 24604
mp 9571 24605 24559
mp 24600 24603 24606
mp 24549 24596 24607
intro 24608
mp 24552 24561 24609
intro 24610
mp 24555 24556 24611
intro 24612
intro 24613
mp 136 2765 2765
intro 24615
intro 24616
mp 376 2765 24617
intro 24618
dne 24619
mp 136 24614 24620
intro 24621
mp 374 2765 2765
intro 24623
intro 24624
mp 376 2765 24625
intro 24626
dne 24627
mp 374 24622 24628
intro 24629
mp 377 2765 2765
intro 24631
intro 24632
mp 379 2765 24633
intro 24634
dne 24635
mp 377 24630 24636
intro 24637
mp 379 2765 18279
intro 24639
dne 24640
mp 332 24638 24641
intro 24642
mp 380 24643 2765
mp 24532 2765 24644
intro 24645
gen 24646
mp 382 2765 24647
intro 24648
dne 24649
intro 24650
gen 24651
mp 24467 24516 24652
gen 24653
mp 385 24450 24654
intro 24655
+ 7696 1
= 24657 69
imp 24658 89
all 24659
imp 24660 89
= 25 7696
imp 24662 89
all 24663
imp 24664 89
= 128 21064
imp 24666 89
all 24667
imp 24668 89
+ 21064 1
= 24670 5
imp 24671 89
all 24672
imp 24673 89
imp 24674 136
imp 24669 24675
spec 19811 20321 19812
spec 24676 59 24677
= 5 20321
spec 19669 20321 19670
= 1 7696
refl 20321
law 24682
subst 24681 20321 5 14285 24683
mp 24679 24680 24684
mp 24665 24678 24685
= 24670 163
imp 24687 89
all 24688
imp 24689 89
imp 332 24690
imp 8207 24691
= 162 1926
imp 24693 89
all 24694
imp 24695 89
imp 123 24696
imp 19854 24697
all 24698
= 8787 163
imp 24700 89
all 24701
imp 24702 89
imp 123 24703
imp 9250 24704
all 24705
all 24706
spec 172 5 2765
spec 24707 5 24708
spec 24699 51 24709
spec 24692 1 24710
mp 8203 24711 8229
mp 332 24712 2765
mp 24661 24686 24713
intro 24714
gen 24715
gen 24716
mp 363 24656 24717
intro 24718
+ 5220 1
= 24720 15850
imp 24721 89
all 24722
imp 24723 89
= 10940 18
imp 24725 89
all 24726
imp 24727 89
imp 24728 1388
all 24729
spec 181 5 2765
spec 24730 1 24731
spec 179 51 24732
= 184 15850
imp 24734 89
all 24735
imp 24736 89
= 24720 183
imp 24738 89
all 24739
imp 24740 89
+ 5225 1
= 24742 386
imp 24743 89
all 24744
imp 24745 89
= 24742 5
imp 24747 89
all 24748
imp 24749 89
imp 8338 24750
imp 24746 24751
+ 4395 1
= 24753 17
imp 24754 89
all 24755
imp 24756 89
= 24753 5
imp 24758 89
all 24759
imp 24760 89
imp 123 24761
imp 24757 24762
all 24763
spec 140 15850 2765
spec 24764 6 24765
spec 24752 15847 24766
= 15850 6
imp 22682 24750
spec 125 15850 2765
spec 24769 6 24770
subst 24399 6 4382 22693 24401
subst 22682 4382 6 24772 22680
mp 24768 24771 24773
mp 24741 24767 24774
= 7 15850
imp 24776 89
all 24777
imp 24778 89
imp 201 8338
imp 9267 24780
spec 15205 208 15206
spec 24781 15847 24782
mp 188 24783 2765
= 208 15847
spec 15842 15847 15843
subst 15851 15847 319 15849 15866
subst 15841 319 15847 24787 15875
mp 24785 24786 24788
mp 24779 24784 24789
mp 24737 24775 24790
mp 24724 24733 24791
intro 24792
gen 24793
gen 24794
mp 356 24719 24795
intro 24796
= 1011 436
imp 24798 89
all 24799
imp 24800 89
* 127 64
= 24802 69
spec 24799 64 2765
* 142 7160
= 24805 1
* 341 5
* 1926 17
= 24808 1438
refl 24807
law 24810
subst 24809 341 17 2765 24811
= 1 24808
spec 7220 5 7226
subst 24813 24807 24802 24814 24811
subst 24806 24807 69 24812 24815
mp 24803 24804 24816
intro 24817
mp 24801 2765 24818
intro 24819
gen 24820
mp 344 2765 24821
intro 24822
dne 24823
intro 24824
gen 24825
gen 24826
gen 24827
mp 353 24797 24828
intro 24829
+ 22253 1
= 24831 69
imp 24832 89
all 24833
imp 24834 89
= 319 22253
imp 24836 89
all 24837
imp 24838 89
= 24831 5
imp 24840 89
all 24841
imp 24842 89
imp 24843 332
imp 24839 24844
spec 9207 22253 9208
spec 24845 59 24846
= 51 22253
imp 12019 332
spec 125 51 2765
spec 24849 22253 24850
= 1 22253
refl 22253
law 24853
subst 24852 22253 51 22268 24854
mp 24848 24851 24855
mp 24839 24847 24856
= 24831 163
imp 24858 89
all 24859
imp 24860 89
imp 332 24861
imp 580 24862
= 19865 1926
imp 24864 89
all 24865
imp 24866 89
imp 123 24867
imp 447 24868
all 24869
spec 19880 5 19881
spec 24870 51 24871
spec 24863 1 24872
mp 328 24873 2765
mp 332 24874 2765
mp 24835 24857 24875
intro 24876
intro 24877
gen 24878
gen 24879
mp 340 24830 24880
intro 24881
gen 9577
mp 324 24882 24883
intro 24884
= 51 255
imp 24886 89
all 24887
imp 24888 89
imp 24889 89
imp 253 24890
imp 24891 89
= 51 274
imp 24893 89
all 24894
imp 24895 89
imp 24896 89
imp 272 24897
imp 24898 89
s 7204
+ 24900 1
= 24901 288
imp 24902 89
all 24903
imp 24904 89
+ 293 7204
= 51 24906
imp 24907 89
all 24908
imp 24909 89
imp 24910 89
imp 24905 24911
imp 24912 89
imp 24899 24913
imp 266 24914
all 24915
all 24916
imp 24892 89
imp 24917 24918
imp 24919 89
imp 24920 89
imp 24892 24921
imp 24922 89
imp 24923 89
all 24924
imp 24925 89
spec 315 51 2765
s 22253
= 247 24928
imp 24929 89
all 24930
imp 24931 89
* 1 24928
+ 24933 51
= 51 24934
imp 24935 89
all 24936
imp 24937 89
imp 24938 89
imp 24932 24939
imp 24940 89
* 183 51
s 24942
= 7 24943
imp 24944 89
all 24945
imp 24946 89
* 1 24943
+ 24948 5
= 51 24949
imp 24950 89
all 24951
imp 24952 89
imp 24953 89
imp 24947 24954
imp 24955 89
+ 16451 1
* 286 51
s 24958
= 24957 24959
imp 24960 89
all 24961
imp 24962 89
* 1 24959
+ 24964 2547
= 51 24965
imp 24966 89
all 24967
imp 24968 89
imp 24969 89
imp 24963 24970
imp 24971 89
imp 24956 24972
imp 266 24973
all 24974
all 24975
imp 24941 89
imp 24976 24977
imp 24978 89
imp 24979 89
imp 24941 24980
imp 24981 89
spec 24924 51 2765
+ 246 0
= 24984 24928
spec 24930 0 2765
= 24984 1
+ 51 51
= 1 24928
= 24928 1
= 1 24988
= 24988 1
+ 51 0
s 24993
= 24994 208
add0 51
law 24996
refl 24994
law 24998
subst 24995 24993 51 24997 24999
addS 51 0
law 25001
subst 24992 24994 246 25000 25002
refl 24988
law 25004
subst 24991 24988 246 25003 25005
= 24928 208
refl 24928
law 25008
subst 25007 22253 51 22268 25009
subst 24990 246 24988 25006 25010
subst 24989 24928 24988 25011 25009
+ 24988 0
add0 24988
law 25014
= 24984 15853
refl 24984
law 25017
subst 25016 246 24988 25006 25018
subst 24987 25013 24988 25015 25019
subst 24987 24988 24928 25012 25020
mp 24985 24986 25021
intro 25022
mp 24932 2765 25023
* 0 24928
+ 25025 51
= 51 25026
spec 24936 0 2765
= 1 25026
= 25026 1
+ 0 51
spec 3 51 2765
= 25026 15847
= 25025 1
* 0 24988
spec 49 24988 2765
= 25025 48
refl 25025
law 25038
subst 25037 24928 24988 25011 25039
subst 25034 25035 0 25036 25040
refl 25026
law 25042
subst 25033 25025 0 25041 25043
subst 25030 25031 51 25032 25044
subst 25029 25026 51 25045 25043
mp 25027 25028 25046
intro 25047
mp 24938 25024 25048
intro 25049
mp 24941 2765 25050
mp 24976 2765 18369
mp 24941 25052 25050
intro 25053
mp 24979 25051 25054
intro 25055
mp 24982 24983 25056
intro 25057
mp 24926 24927 25058
intro 25059
gen 25060
mp 318 24885 25061
intro 25062
imp 132 89
= 236 235
= 235 13765
imp 25066 8387
imp 22654 25067
= 13765 236
imp 25069 1635
imp 1388 25070
all 25071
spec 241 5 2765
spec 25072 17 25073
spec 25068 1 25074
imp 24524 451
spec 221 17 2765
spec 25076 5 25077
mp 25064 25078 2765
mp 462 25075 25079
* 127 6
= 1 25081
refl 235
law 25083
subst 25082 235 236 2765 25084
mp 25065 25080 25085
subst 1647 5 17 25086 4941
mp 37 2765 25087
intro 25088
= 13765 235
imp 25090 14900
imp 147 25091
* 142 208
= 25093 236
imp 25094 9006
imp 10959 25095
all 25096
spec 241 17 2765
spec 25097 5 25098
spec 25092 1 25099
mp 132 25100 2765
mp 237 25101 2765
mp 37 2765 25102
intro 25103
mp 25064 25089 25104
intro 25105
dne 25106
intro 25107
gen 25108
gen 25109
gen 25110
mp 245 25063 25111
intro 25112
= 23829 0
= 142 143
= 1 4402
refl 5230
law 25117
subst 25116 5230 127 8734 25118
subst 25115 0 1 9549 25119
subst 11051 128 17 2765 25120
intro 25121
= 24395 0
= 20901 0
imp 25124 206
spec 233 64 2765
spec 25125 1 25126
+ 7160 5
= 25128 1
= 1 24533
mulS 1 5
law 25131
refl 23829
law 25133
subst 25130 23829 24395 25132 25134
subst 25129 23829 0 2765 25135
mp 25123 25127 25136
mp 206 25122 25137
intro 25138
+ 25081 23829
+ 25081 0
= 25140 25141
+ 1 24533
= 25143 15853
= 24533 0
imp 25144 25145
+ 1 24538
= 25147 13
= 24538 5
imp 25148 25149
all 25150
spec 46 23829 2765
spec 25151 0 25152
spec 25146 25081 25153
* 142 183
+ 25155 24533
= 25156 1
* 128 6
* 10805 183
= 25159 1
* 17 6
* 127 183
= 25162 1
+ 25155 0
= 1 25164
add0 25081
law 25166
refl 25141
law 25168
subst 25165 25141 25081 25167 25169
= 1 25155
refl 25081
law 25172
subst 25171 25081 25161 2765 25173
subst 25163 25081 25141 25170 25174
* 1 183
= 25159 25176
refl 25158
law 25178
subst 25177 128 17 2765 25179
subst 25160 25161 25141 25175 25180
+ 2547 127
+ 64 25182
+ 1 25183
= 1 25159
* 5221 4382
+ 5 142
* 25187 5213
= 25188 1
+ 1 64
+ 25190 25182
+ 22922 1
+ 5 20901
= 25192 25193
spec 22 64 20272
spec 25194 25182 25195
* 1 4382
* 127 4382
+ 25197 25198
* 5 5213
* 142 5213
+ 25200 25201
= 25202 1
+ 25190 25198
+ 22922 25201
= 25205 25192
= 25201 1
+ 127 2547
spec 10061 2547 10062
+ 21064 163
+ 7728 161
= 25211 1
+ 127 163
+ 142 161
= 25214 143
refl 25213
law 25216
subst 25215 163 2547 13794 25217
= 25211 16593
spec 53 127 2765
refl 25210
law 25221
subst 25219 21064 127 25220 25222
subst 25212 25213 25208 25218 25223
* 142 319
+ 7728 1011
= 25225 25226
spec 22989 51 22990
spec 25227 5 25228
subst 25207 25210 25208 25224 25229
subst 25207 25208 25182 25209 25230
refl 25204
law 25232
subst 25206 25198 25182 25231 25233
+ 1 25201
= 25202 25235
= 25200 1
+ 52 64
+ 20321 7160
+ 1 7160
= 25239 25240
refl 25238
law 25242
subst 25241 52 1 12011 25243
spec 20387 5 20388
subst 25237 25238 25190 25244 25245
refl 25199
law 25247
subst 25236 25197 25190 25246 25248
subst 25203 25204 25191 25234 25249
* 25187 1
+ 59 1011
= 25251 25252
spec 79 127 20398
spec 25253 4382 25254
subst 25189 25199 25191 25250 25255
subst 25189 25191 25184 25196 25256
* 5221 6
* 25187 183
= 25259 25251
refl 25258
law 25261
subst 25260 6 4382 22693 25262
spec 10061 1 10062
subst 25177 128 5221 25264 25179
subst 25160 25258 25186 25263 25265
subst 25160 25186 25184 25257 25266
subst 25185 25158 25184 25267 25179
+ 25182 25190
+ 2143 142
+ 25270 22922
= 25271 1
+ 64 127
+ 1 25273
+ 2547 25274
+ 7160 142
+ 5 25276
+ 2143 25277
= 25278 1
+ 2547 25273
+ 1 25280
+ 2143 25276
+ 5 25282
= 25283 8
+ 2143 20901
+ 7160 16440
= 25285 25286
spec 23095 64 23096
spec 25287 127 25288
refl 25281
law 25290
subst 25284 25280 25183 25289 25291
spec 23095 1 23096
spec 22136 25273 25293
subst 25279 25281 25184 25292 25294
+ 127 25190
+ 2547 25296
+ 142 22922
+ 2143 25298
= 25299 16440
= 25298 1
+ 127 64
+ 1 25302
+ 142 7160
+ 5 25304
= 25305 8
spec 10061 64 10062
refl 25303
law 25308
subst 25306 25302 25273 25307 25309
spec 14550 64 20675
subst 25301 25303 25274 25310 25311
refl 25297
law 25313
subst 25300 25296 25274 25312 25314
+ 25270 1
+ 2143 143
= 25316 25317
+ 884 5
+ 25319 1
= 25320 23091
all 25321
spec 23 2547 2765
spec 25322 127 25323
spec 25318 25190 25324
subst 25272 25297 25275 25315 25325
subst 25272 25275 25184 25295 25326
+ 25182 23829
+ 25270 24533
= 25329 25316
= 24533 1
= 24533 59
subst 25332 6 4382 22693 25134
subst 25331 25197 25190 25246 25333
refl 25328
law 25335
subst 25330 23829 25190 25334 25336
= 25156 25143
= 25155 1
= 25155 1011
subst 25340 6 4382 22693 25173
subst 25339 25198 25182 25231 25341
refl 25140
law 25343
subst 25338 25081 25182 25342 25344
subst 25157 25328 25269 25337 25345
subst 25157 25269 25184 25327 25346
subst 25157 25184 25158 25268 25347
subst 25157 25158 25141 25181 25348
mp 25142 25154 25349
mp 25114 25139 25350
mp 14900 2765 25351
intro 25352
gen 25353
mp 131 2765 25354
intro 25355
dne 25356
intro 25357
intro 25358
gen 25359
gen 25360
gen 25361
mp 242 25113 25362
intro 25363
+ 5 208
= 25365 0
= 208 0
imp 25366 25367
imp 232 25368
all 25369
= 15853 0
imp 25371 1493
ind 232
mp 25372 25373 9545
= 9 0
nz 8
law 25376
s 18
= 25378 1
+ 17 6
= 1 25380
addS 5 1
law 25382
refl 25365
law 25384
subst 25381 25365 9 25383 25385
subst 25379 25365 0 2765 25386
mp 25375 25377 25387
intro 25388
dne 25389
intro 25390
intro 25391
gen 25392
mp 25370 25374 25393
gen 25394
mp 234 25364 25395
intro 25396
spec 15205 1 15206
spec 8340 5 25398
spec 17298 1 17299
mp 123 25400 2765
mp 202 25401 2765
mp 201 25399 25402
mp 219 25403 2765
mp 18350 18351 25404
intro 25405
dne 25406
intro 25407
intro 25408
gen 25409
gen 25410
mp 230 25397 25411
intro 25412
mp 207 24144 2765
spec 925 1 2765
+ 648 5
= 25416 1
= 1 148
refl 150
law 25419
subst 25418 150 17 2765 25420
subst 1809 17 150 25421 9585
= 25416 143
+ 51 5221
+ 127 208
+ 142 6
= 1 25426
= 25426 1
+ 142 4382
= 25429 1
+ 51 10805
= 25431 319
refl 14546
law 25433
subst 25432 128 5221 25264 25434
+ 142 319
+ 51 143
= 25436 25437
spec 20667 51 20668
spec 25438 1 25439
subst 25430 14546 25424 25435 25440
= 25426 143
refl 25425
law 25443
subst 25442 208 319 15875 25444
subst 25428 14545 25424 25441 25445
subst 25427 25425 25424 25446 25444
+ 14518 1
+ 4358 5
= 25449 1
+ 4358 1
= 25451 25437
spec 22149 127 22150
spec 25452 1 25453
subst 25450 14546 25424 25435 25454
= 25416 13
refl 752
law 25457
subst 25456 386 14518 16621 25458
subst 25417 25448 25424 25455 25459
subst 25417 25424 25425 25447 25460
subst 25423 208 5 11425 25461
subst 25417 150 17 25422 25462
mp 8331 25415 25463
intro 25464
mp 927 2765 25465
intro 25466
gen 25467
mp 211 25414 25468
intro 25469
dne 25470
mp 8334 2765 25471
intro 25472
= 127 128
subst 25474 0 1 9549 14320
subst 3721 25 5 2765 25475
mp 37 2765 25476
intro 25477
dne 25478
mp 8334 2765 25479
intro 25480
mp 207 25473 25481
intro 25482
dne 25483
mp 8334 2765 25484
intro 25485
gen 25486
mp 122 2765 25487
intro 25488
dne 25489
intro 25490
intro 25491
gen 25492
gen 25493
mp 226 25413 25494
intro 25495
imp 201 89
= 8 183
imp 25498 89
all 25499
imp 25500 89
imp 25497 25501
all 25502
imp 221 25503
all 25504
imp 112 89
imp 25506 1782
all 25507
ind 221
mp 112 2765 9484
intro 25510
dne 25511
intro 25512
gen 25513
mp 25508 25509 25514
spec 190 1 2765
spec 189 17 25516
spec 25076 1 2765
imp 722 9230
spec 190 17 2765
spec 25519 1 25520
mp 136 25521 2765
subst 9202 208 5 11425 25522
mp 8334 2765 25523
intro 25524
mp 375 25518 25525
mp 367 25517 25526
subst 24520 208 5 11425 25527
mp 8238 2765 25528
intro 25529
gen 25530
mp 211 25414 25531
intro 25532
dne 25533
mp 25501 2765 25534
intro 25535
spec 112 6 2765
subst 24454 0 1 9549 25537
mp 25501 2765 25538
intro 25539
mp 207 25536 25540
intro 25541
dne 25542
intro 25543
gen 25544
intro 25545
gen 25546
mp 25505 25515 25547
mp 222 25496 25548
intro 25549
imp 25367 89
= 6 208
imp 25552 89
all 25553
imp 25554 89
imp 25551 25555
imp 213 25556
all 25557
= 0 208
imp 25559 89
all 25560
imp 25561 89
imp 1506 25562
ind 213
dne 12885
intro 25565
mp 25563 25564 25566
= 208 208
spec 25553 1 2765
refl 208
law 25570
mp 25568 25569 25571
intro 25572
intro 25573
intro 25574
gen 25575
mp 25558 25567 25576
mp 214 25550 25577
intro 25578
mp 201 25399 2765
spec 124 5 11550
subst 1647 5 1 2765 4941
mp 3826 25581 25582
mp 219 25580 25583
mp 18350 18351 25584
intro 25585
intro 25586
gen 25587
gen 25588
mp 205 25579 25589
intro 25590
nz 1
law 25592
= 25365 9977
+ 1 6
= 25595 15853
= 6 0
imp 25596 25597
+ 1 183
= 25599 13
= 183 5
imp 25600 25601
all 25602
spec 46 208 2765
spec 25603 0 25604
spec 25598 5 25605
= 25380 1
= 1 5228
refl 9977
law 25609
subst 25608 9977 5 9979 25610
subst 22664 5 9977 25611 2765
+ 17 4382
= 25613 1
+ 17 319
= 25615 22673
spec 20511 51 20512
spec 25616 1 25617
subst 25614 21659 22661 22671 25618
= 25380 25
subst 25620 208 319 15875 25385
subst 25607 21658 22661 25619 25621
subst 25607 22661 7 22698 25622
subst 25607 7 9977 25612 25623
mp 25594 25606 25624
mp 25367 25593 25625
mp 89 2765 25626
intro 25627
gen 25628
mp 194 2765 25629
intro 25630
dne 25631
intro 25632
gen 25633
mp 197 25591 25634
intro 25635
spec 9265 1 2765
+ 386 5
= 25638 208
= 1 150
refl 25
law 25641
subst 25640 25 5 2765 25642
subst 1647 5 25 25643 4941
= 25638 1
+ 51 42
s 25
s 150
= 1 25648
= 25648 1
+ 42 51
+ 10431 51
= 25652 1
+ 1 5213
spec 21660 17 21662
+ 1 5220
+ 5 5225
= 25657 8
refl 25656
law 25659
subst 25658 5220 5213 5224 25660
+ 10431 1
= 25662 20509
spec 22 17 20272
spec 25663 51 25664
subst 25653 25656 25654 25661 25665
subst 25653 25654 25646 25655 25666
s 42
= 1 25652
+ 42 0
s 25670
+ 10431 0
s 25672
= 25673 208
add0 42
law 25675
refl 25671
law 25677
subst 25674 25670 42 25676 25678
addS 42 0
law 25680
subst 25653 25671 25668 25679 25681
refl 25651
law 25683
subst 25669 25651 25668 25682 25684
= 25648 208
refl 25647
law 25687
subst 25686 25 42 10466 25688
subst 25650 25668 25651 25685 25689
subst 25650 25651 25646 25667 25690
subst 25649 25647 25646 25691 25688
+ 14518 5
= 25693 1
+ 51 150
= 25695 319
refl 22673
law 25697
subst 25696 25 42 10466 25698
= 25448 14546
spec 22149 17 22150
spec 25700 1 25701
subst 25694 22673 25646 25699 25702
= 25638 13
refl 184
law 25705
subst 25704 183 5213 5244 25706
subst 25645 22672 25646 25703 25707
subst 25645 25646 25647 25692 25708
subst 25639 25 5 25644 25709
mp 185 25637 25710
intro 25711
mp 9267 2765 25712
intro 25713
gen 25714
mp 122 2765 25715
intro 25716
dne 25717
intro 25718
gen 25719
gen 25720
mp 191 25636 25721
intro 25722
spec 145 1 2765
+ 128 5
= 25725 18
= 10940 128
= 10805 127
imp 25727 25728
= 17847 8
= 17846 5
imp 25730 25731
all 25732
spec 40 128 2765
spec 25733 17 25734
spec 25729 5 25735
+ 10805 17
= 25737 1
+ 1 10431
+ 148 5
= 1 25740
= 25740 1
+ 10724 5
= 25743 1
+ 5 5221
spec 32 127 20527
+ 17 10805
= 25747 25
refl 20509
law 25749
subst 25748 128 5221 25264 25750
+ 10724 1
+ 17 143
= 25752 25753
spec 20230 127 20231
spec 25754 1 25755
subst 25744 20509 25745 25751 25756
subst 25744 25745 25739 25746 25757
= 25740 13
refl 174
law 25760
subst 25759 150 10431 10749 25761
subst 25742 25662 25739 25758 25762
subst 25741 174 25739 25763 25761
+ 5221 5
+ 25187 17
= 25766 1
+ 1 150
+ 5 148
= 25769 8
refl 25768
law 25771
subst 25770 150 10431 10749 25772
+ 25187 1
= 25774 14549
spec 22 127 20272
spec 25775 5 25776
subst 25767 25768 25739 25773 25777
= 25737 42
refl 25725
law 25780
subst 25779 128 5221 25264 25781
subst 25738 25765 25739 25778 25782
subst 25738 25739 174 25764 25783
subst 25738 174 18 2765 25784
mp 25726 25736 25785
mp 129 25724 25786
intro 25787
mp 147 2765 25788
intro 25789
gen 25790
mp 177 2765 25791
intro 25792
dne 25793
intro 25794
gen 25795
gen 25796
gen 25797
mp 182 25723 25798
intro 25799
= 16523 161
imp 25801 89
all 25802
imp 25803 89
= 16535 1214
imp 25805 89
all 25806
imp 25807 89
+ 2547 1011
+ 1214 25809
= 25810 161
spec 25806 25809 2765
+ 2143 64
+ 4718 25813
= 25814 1150
= 1 6328
refl 562
law 25817
subst 25816 562 142 2765 25818
subst 8799 142 562 25819 9389
* 6328 5
+ 2143 25821
+ 4718 25822
* 6328 1
= 25823 25824
= 1 10805
refl 128
law 25827
subst 25826 128 17 2765 25828
subst 1809 17 128 25829 9585
= 25823 1
+ 2547 884
+ 9446 25832
+ 64 25833
* 562 128
* 6328 10805
= 1 25836
= 25836 1
+ 5 282
* 25839 5221
+ 17 599
* 25841 25187
= 25842 1
+ 64 2547
+ 9446 884
+ 25844 25845
+ 7160 2143
+ 1049 5553
+ 25847 25848
= 25849 1
+ 2547 25845
+ 64 25851
+ 2143 25848
+ 7160 25853
= 25854 20901
+ 2143 20201
+ 1049 16440
= 25856 25857
spec 23095 9446 23096
spec 25858 884 25859
refl 25852
law 25861
subst 25855 25851 25833 25860 25862
+ 25847 1
= 25864 25286
spec 21011 2547 21012
spec 25865 25845 25866
subst 25850 25852 25834 25863 25867
* 5 5221
* 282 5221
+ 25869 25870
* 17 25187
* 599 25187
+ 25872 25873
= 25874 1
+ 25844 25870
+ 25847 25873
= 25877 25864
= 25873 1
+ 1342 1214
+ 8003 4718
= 25881 1
+ 9446 1214
+ 1049 4718
= 25884 20201
spec 20736 127 20737
refl 25883
law 25887
subst 25885 1214 884 25886 25888
+ 1 4718
= 25881 25890
refl 25880
law 25892
subst 25891 1342 9446 20738 25893
subst 25882 25883 25845 25889 25894
* 599 8
+ 8003 1579
= 25896 25897
spec 11232 1 11233
spec 25898 127 25899
subst 25879 25880 25845 25895 25900
refl 25876
law 25902
subst 25878 25870 25845 25901 25903
+ 1 25873
= 25874 25905
= 25872 1
+ 59 2547
+ 69 2143
= 25909 16441
refl 25908
law 25911
subst 25910 59 64 7173 25912
spec 20337 1 20338
spec 72 127 25914
subst 25907 25908 25844 25913 25915
refl 25871
law 25917
subst 25906 25869 25844 25916 25918
subst 25875 25876 25846 25904 25919
* 25841 1
+ 70 1579
= 25921 25922
* 150 1
+ 341 59
= 25924 25925
all 25926
spec 80 5 2765
spec 25927 282 25928
spec 25923 5221 25929
subst 25843 25871 25846 25920 25930
subst 25843 25846 25834 25868 25931
* 25839 128
* 25841 10805
= 25934 25921
refl 25933
law 25936
subst 25935 128 5221 25264 25937
* 1 10805
= 25836 25939
spec 4365 5 4366
refl 25835
law 25942
subst 25940 562 25839 25941 25943
subst 25838 25933 25840 25938 25944
subst 25838 25840 25834 25932 25945
subst 25837 25835 25834 25946 25943
+ 9446 2547
+ 64 25948
+ 884 25949
+ 1049 2143
+ 7160 25951
+ 5553 25952
= 25953 1
+ 884 25948
+ 64 25955
+ 5553 25951
+ 7160 25957
= 25958 20901
= 25957 1
+ 884 2547
+ 9446 25961
+ 5553 2143
+ 1049 25963
= 25964 20201
+ 5553 1
+ 1 5553
= 25966 25967
spec 15 884 2765
spec 25968 2547 25969
refl 25962
law 25971
subst 25965 25961 25832 25970 25972
+ 5553 20201
+ 1049 25966
= 25974 25975
+ 7954 8
+ 7954 1
+ 5 25978
= 25977 25979
all 25980
spec 34 884 2765
spec 25981 9446 25982
spec 25976 2547 25983
subst 25960 25962 25833 25973 25984
refl 25956
law 25986
subst 25959 25955 25833 25985 25987
+ 5553 20901
+ 7160 25966
= 25989 25990
spec 25981 64 25982
spec 25991 25948 25992
subst 25954 25956 25834 25988 25993
* 562 1
+ 2547 25995
+ 884 25996
+ 5553 25822
= 25998 25966
= 25822 1
+ 64 9446
+ 2547 26001
+ 7160 1049
+ 2143 26003
= 26004 1
+ 2547 9446
+ 64 26006
+ 2143 1049
+ 7160 26008
= 26009 20901
spec 16442 9446 16443
refl 26007
law 26012
subst 26010 26006 25948 26011 26013
spec 25287 9446 25288
subst 26005 26007 25949 26014 26015
= 25822 16440
= 25821 1
* 25839 1
* 25841 5
= 26020 1
+ 59 1342
+ 69 8003
= 26023 1
+ 64 1342
+ 7160 8003
= 26026 20901
refl 26025
law 26028
subst 26027 1342 9446 20738 26029
= 26023 11201
refl 26022
law 26032
subst 26031 59 64 7173 26033
subst 26024 26025 26001 26030 26034
spec 25923 1 25929
subst 26021 26022 26001 26035 26036
= 25821 64
refl 25995
law 26039
subst 26038 562 25839 25941 26040
subst 26018 26019 26001 26037 26041
refl 25996
law 26043
subst 26017 25995 26001 26042 26044
subst 26000 26002 25949 26016 26045
refl 25997
law 26047
subst 25999 25996 25949 26046 26048
+ 1 25822
= 25823 26050
+ 1214 25996
refl 26052
law 26053
subst 26051 1214 884 25886 26054
subst 25831 25997 25950 26049 26055
subst 25831 25950 25834 25994 26056
subst 25831 25834 25835 25947 26057
subst 25825 128 17 25830 26058
subst 25815 562 142 25820 26059
mp 25811 25812 26060
intro 26061
mp 25808 2765 26062
intro 26063
gen 26064
mp 131 2765 26065
intro 26066
dne 26067
mp 25804 2765 26068
intro 26069
gen 26070
mp 146 2765 26071
intro 26072
dne 26073
intro 26074
intro 26075
gen 26076
gen 26077
gen 26078
gen 26079
mp 173 25800 26080
intro 26081
+ 14510 1
= 26083 148
imp 26084 89
all 26085
imp 26086 89
+ 1217 1
= 26088 14510
imp 26089 89
all 26090
imp 26091 89
+ 14510 8
= 26093 148
spec 26090 8 2765
+ 1217 18
= 26096 5221
+ 6328 1
= 26096 26098
= 26096 1
+ 5 14541
+ 1 26101
+ 562 128
+ 6328 10805
= 1 26104
= 26104 1
+ 25839 5221
+ 25841 25187
= 26108 1
+ 1 14541
+ 5 26110
spec 32 14541 20527
+ 282 5221
+ 5 26113
+ 599 25187
+ 17 26115
= 26116 25
= 26115 1
+ 1 14510
+ 5 1217
= 26120 8
spec 4365 127 4366
refl 26119
law 26123
subst 26121 14510 14541 26122 26124
+ 606 8
+ 5 2243
= 26126 26127
all 26128
spec 34 282 2765
spec 26129 1 26130
spec 10422 127 26131
subst 26118 26119 26110 26125 26132
refl 26114
law 26134
subst 26117 26113 26110 26133 26135
+ 25841 1
+ 17 1528
= 26137 26138
spec 20230 282 20231
spec 26139 5221 26140
subst 26109 26114 26111 26136 26141
subst 26109 26111 26102 26112 26142
+ 25839 128
+ 25841 10805
= 26145 26137
refl 26144
law 26147
subst 26146 128 5221 25264 26148
+ 1 10805
= 26104 26150
refl 26103
law 26152
subst 26151 562 25839 25941 26153
subst 26106 26144 26107 26149 26154
subst 26106 26107 26102 26143 26155
subst 26105 26103 26102 26156 26153
+ 14541 13
+ 142 599
+ 26159 10877
= 26160 1
+ 1 25839
+ 127 26162
+ 5 25841
+ 142 26164
= 26165 1
+ 127 25839
+ 1 26167
+ 142 25841
+ 5 26169
= 26170 8
+ 142 25
= 26172 25753
spec 20667 5 20668
spec 26173 282 26174
refl 26168
law 26176
subst 26171 26167 26101 26175 26177
spec 14550 25839 20675
subst 26166 26168 26102 26178 26179
+ 282 13
+ 127 26181
+ 599 10877
+ 142 26183
= 26184 143
= 26183 1
+ 1 562
+ 5 6328
= 26188 8
refl 26187
law 26190
subst 26189 562 25839 25941 26191
spec 10422 5 26131
subst 26186 26187 26162 26192 26193
refl 26182
law 26195
subst 26185 26181 26162 26194 26196
+ 26159 1
+ 142 1528
= 26198 26199
= 10951 20664
all 26201
spec 23 127 2765
spec 26202 282 26203
spec 26200 13 26204
subst 26161 26182 26163 26197 26205
subst 26161 26163 26102 26180 26206
+ 14541 8
+ 26159 18
= 26209 26198
refl 26208
law 26211
subst 26210 8 13 10903 26212
+ 1 18
= 26096 26214
refl 26093
law 26216
subst 26215 14510 14541 26122 26217
subst 26100 26208 26158 26213 26218
subst 26100 26158 26102 26207 26219
subst 26100 26102 26103 26157 26220
subst 26099 128 17 25830 26221
subst 26097 562 142 25820 26222
mp 26094 26095 26223
intro 26224
mp 26092 2765 26225
intro 26226
gen 26227
mp 131 2765 26228
intro 26229
dne 26230
mp 26087 2765 26231
intro 26232
gen 26233
mp 146 2765 26234
intro 26235
dne 26236
intro 26237
intro 26238
gen 26239
gen 26240
gen 26241
gen 26242
mp 160 26082 26243
intro 26244
= 14548 17
spec 9248 8 2765
+ 282 18
= 26248 1
= 26248 13
= 1 17846
subst 26251 10805 127 2765 17964
subst 5138 127 10805 26252 5206
+ 1 25187
+ 17846 5
= 1 26255
= 26255 1
+ 18127 5
= 26258 1
+ 5 9376
spec 32 142 20527
+ 17 562
= 26262 25
spec 4396 1 4397
refl 14549
law 26265
subst 26263 143 9376 26264 26266
+ 18127 1
+ 17 1403
= 26268 26269
spec 20230 142 20231
spec 26270 1 26271
subst 26259 14549 26260 26267 26272
subst 26259 26260 26254 26261 26273
= 26255 13
spec 4396 5 4397
refl 10940
law 26277
subst 26275 10805 25187 26276 26278
subst 26257 25774 26254 26274 26279
subst 26256 10940 26254 26280 26278
+ 142 13
+ 282 10877
= 26283 1
+ 5 17846
= 26285 8
refl 26150
law 26287
subst 26286 10805 25187 26276 26288
spec 10423 1 10424
spec 20666 5 26290
subst 26284 26150 26254 26289 26291
= 26248 1403
refl 14548
law 26294
subst 26293 8 13 10903 26295
subst 26249 26282 26254 26292 26296
subst 26249 26254 10940 26281 26297
subst 26250 10805 127 26253 26298
subst 26249 128 17 25830 26299
mp 26246 26247 26300
intro 26301
mp 9250 2765 26302
intro 26303
gen 26304
mp 131 2765 26305
intro 26306
dne 26307
mp 1388 2765 26308
intro 26309
gen 26310
mp 131 2765 26311
intro 26312
dne 26313
intro 26314
intro 26315
gen 26316
gen 26317
gen 26318
mp 141 26245 26319
intro 26320
= 9977 1
spec 121 0 2765
= 5228 1
subst 26324 5 1 2765 9979
mp 26322 26323 26325
intro 26326
intro 26327
gen 26328
gen 26329
mp 126 26321 26330
intro 26331
= 15847 208
spec 115 51 2765
= 1 6
subst 26335 208 319 15875 25571
subst 15852 319 208 26336 15849
mp 26333 26334 26337
intro 26338
gen 26339
mp 118 26332 26340
intro 26341
spec 110 1 2765
mp 3 26343 8934
intro 26344
gen 26345
mp 113 26342 26346
intro 26347
= 15853 1
spec 105 0 2765
mp 26349 26350 15858
intro 26351
gen 26352
mp 108 26348 26353
intro 26354
= 5217 0
spec 100 0 2765
mp 26356 26357 5459
intro 26358
gen 26359
mp 103 26355 26360
intro 26361
spec 95 1 2765
mp 56 26363 15791
intro 26364
gen 26365
mp 98 26362 26366
intro 26367
spec 90 51 2765
mp 53 26369 12011
intro 26370
gen 26371
mp 93 26368 26372
intro 26373
* 69 208
* 17 236
= 26375 26376
imp 84 26377
all 26378
* 59 0
* 5 5217
= 26380 26381
ind 84
* 69 0
= 26384 1
= 8722 70
= 1 2561
refl 5217
law 26388
subst 26387 5217 0 5459 26389
refl 2561
law 26391
subst 26386 0 5217 26390 26392
= 1 8722
mul0 5
law 26395
subst 26394 2561 0 26396 26392
subst 4890 2561 26381 26393 26397
mul0 59
law 26399
subst 26385 0 26381 26398 26400
mp 26382 26383 26401
* 436 6
= 26403 1
+ 82 69
* 436 5
+ 26406 436
= 26407 1
+ 83 69
+ 23310 436
= 26410 1
+ 59 5
* 17 26412
+ 69 17
* 127 26414
= 26415 341
= 1 25161
mulS 5 1
law 26418
refl 236
law 26420
subst 26417 236 26412 26419 26421
refl 26413
law 26423
subst 26416 26412 236 26422 26424
= 1 26415
* 127 1795
+ 23310 341
= 26427 26428
spec 21076 59 21077
spec 26429 5 26430
subst 26426 26413 26409 26431 26424
subst 26411 26413 26376 26425 26432
= 26407 22473
refl 26405
law 26435
subst 26434 82 83 2765 26436
subst 26408 26409 26376 26433 26437
mulS 69 1
law 26439
subst 26404 26405 26376 26438 26440
intro 26441
gen 26442
mp 26379 26402 26443
gen 26444
gen 26445
mp 87 26374 26446
intro 26447
* 2342 5
= 26449 1
* 1 18
* 5 2342
= 26452 1
+ 1438 64
+ 2547 7160
= 26455 1
+ 70 64
+ 163 7160
= 26458 8682
spec 66 1 2765
spec 65 5 26460
refl 26457
law 26462
subst 26459 64 59 26461 26463
= 26455 25240
spec 65 17 26460
refl 26454
law 26467
subst 26465 1438 70 26466 26468
subst 26456 26457 77 26464 26469
* 5 128
+ 2547 59
= 26471 26472
spec 73 17 20373
spec 26473 5 26474
subst 26453 26454 77 26470 26475
* 2342 1
* 1 2342
= 26477 26478
spec 66 18 2765
spec 26479 1 26480
subst 26450 26451 77 26476 26481
gen 26482
gen 26483
gen 26484
mp 81 26448 26485
intro 26486
* 17 25365
+ 69 235
= 26488 26489
imp 72 26490
all 26491
* 5 15853
+ 59 2561
= 26493 26494
ind 72
* 17 9977
= 26497 1
= 69 1
+ 59 0
+ 69 0
= 26501 1795
refl 26500
law 26503
subst 26502 0 2561 26397 26504
= 1 26501
add0 59
law 26507
subst 26506 26500 59 26508 26504
subst 26499 26500 26494 26505 26509
= 26497 70
refl 26493
law 26512
subst 26511 15853 1 15858 26513
subst 26498 59 26494 26510 26514
mp 26495 26496 26515
* 127 25380
= 26517 1
* 17 9
* 127 25378
= 26520 1
+ 68 17
* 127 18
+ 26523 127
= 26524 1
+ 71 17
+ 436 163
+ 26527 127
= 26528 1
+ 70 17
+ 69 26530
+ 163 127
+ 436 26532
= 26533 1989
mulS 17 1
law 26535
subst 25082 235 26530 26536 25084
refl 26531
law 26538
subst 26534 26530 235 26537 26539
+ 26527 1
+ 436 8682
= 26541 26542
+ 8987 1
+ 2020 8
= 26544 26545
all 26546
spec 23 69 2765
spec 26547 70 26548
spec 26543 17 26549
subst 26529 26531 26489 26540 26550
= 26524 5221
refl 26522
law 26553
subst 26552 68 71 2765 26554
subst 26525 26526 26489 26551 26555
mulS 17 8
law 26557
subst 26521 26522 26489 26556 26558
= 26517 341
refl 26488
law 26561
subst 26560 25365 9 25383 26562
subst 26518 26519 26489 26559 26563
intro 26564
gen 26565
mp 26492 26516 26566
gen 26567
gen 26568
mp 75 26487 26569
intro 26570
= 236 24162
imp 65 26572
all 26573
= 5217 48
ind 65
= 2561 1
subst 12109 48 0 12108 12111
subst 26577 0 48 26578 5459
mp 26575 26576 26579
= 25161 1
= 26414 1
+ 64 5
* 6 17
= 1 26584
spec 62 1 2765
spec 61 5 26586
refl 24162
law 26588
subst 26585 24162 26583 26587 26589
= 26414 42
refl 26412
law 26592
subst 26591 59 64 2765 26593
subst 26582 26583 24162 26590 26594
subst 26581 26412 24162 26595 26419
intro 26596
gen 26597
mp 26574 26580 26598
gen 26599
mp 67 26571 26600
intro 26601
* 6 208
+ 236 208
= 26603 26604
imp 61 26605
all 26606
+ 5217 0
= 24280 26608
ind 61
= 24284 1
+ 2561 0
= 1 26612
add0 5217
law 26614
refl 26608
law 26616
subst 26613 26608 5217 26615 26617
subst 4890 5217 26608 26618 26390
subst 26611 0 26608 26619 24288
mp 26609 26610 26620
* 183 6
= 26622 1
+ 9280 183
= 26624 1
+ 60 6
+ 69 5
+ 26627 183
= 26628 1
+ 60 5
s 26630
+ 26627 17
s 26632
= 26633 1
+ 26412 1
s 26635
+ 26414 5
s 26637
= 26638 1
+ 26412 208
+ 26414 6
= 26641 25595
refl 26640
law 26643
subst 26642 26412 236 26422 26644
= 1 26641
addS 26412 1
law 26647
subst 26646 26640 26636 26648 26644
subst 26639 26640 26604 26645 26649
= 26633 208
+ 26627 1
+ 1795 5
= 26652 26653
+ 532 1
+ 1989 5
= 26655 26656
all 26657
spec 29 59 2765
spec 26658 1 26659
spec 26654 5 26660
refl 26631
law 26662
subst 26651 26630 26635 26661 26663
subst 26634 26636 26604 26650 26664
addS 60 5
law 26666
subst 26629 26631 26604 26665 26667
= 26624 25599
subst 26669 58 60 2765 24408
subst 26625 26626 26604 26668 26670
mulS 6 1
law 26672
subst 26623 24406 26604 26671 26673
intro 26674
gen 26675
mp 26607 26621 26676
gen 26677
mp 63 26602 26678
intro 26679
* 51 208
= 26681 208
imp 56 26682
all 26683
* 51 0
= 26685 0
ind 56
mul0 51
law 26688
mp 26686 26687 26689
* 51 6
= 26691 1
+ 55 51
+ 248 51
= 26694 1
+ 55 0
s 26696
+ 248 0
s 26698
= 26699 1
subst 15868 55 1 2765 15870
= 26699 208
add0 55
law 26703
refl 26697
law 26705
subst 26702 26696 55 26704 26706
subst 26700 15837 208 26701 26707
addS 55 0
law 26709
subst 26695 26697 208 26708 26710
mulS 51 1
law 26712
subst 26692 26693 208 26711 26713
intro 26714
gen 26715
mp 26684 26690 26716
mp 57 26680 26717
intro 26718
= 20321 1
+ 5217 1
+ 2561 5
= 26722 1
= 26722 13
refl 26721
law 26725
subst 26724 5217 0 5459 26726
subst 26723 2 1 8934 26727
mulS 1 0
law 26729
subst 26720 26721 1 26728 26730
gen 26731
mp 54 26719 26732
intro 26733
* 0 208
= 26735 0
imp 49 26736
all 26737
* 0 0
= 26739 0
ind 49
mul0 0
law 26742
mp 26740 26741 26743
* 0 6
= 26745 1
+ 48 0
+ 8937 0
= 26748 1
add0 48
law 26750
subst 26749 48 0 2765 26751
mulS 0 1
law 26753
subst 26746 26747 0 26752 26754
intro 26755
gen 26756
mp 26738 26744 26757
mp 50 26734 26758
intro 26759
= 128 25
imp 26761 14900
= 143 8
imp 26763 9006
all 26764
spec 40 17 2765
spec 26765 5 26766
spec 26762 1 26767
= 150 1
= 10431 1
spec 14 5 15848
subst 26770 13 8 26771 2765
subst 26769 42 8 26772 10466
mp 36 26768 26773
intro 26774
gen 26775
gen 26776
gen 26777
mp 47 26760 26778
intro 26779
+ 17 208
= 26781 25365
imp 26782 37
imp 38 26783
all 26784
= 9977 15853
imp 26786 119
ind 38
subst 26324 15853 1 15858 2765
subst 2035 9977 1 26789 25611
intro 26790
mp 26787 26788 26791
= 25647 9
inj 25 8
law 26794
+ 127 6
= 26796 1
subst 26797 25365 9 25383 2765
= 1 26796
addS 17 1
law 26800
refl 26781
law 26802
subst 26799 26781 25647 26801 26803
subst 25650 26781 9 26798 26804
mp 26793 26795 26805
mp 36 2765 26806
intro 26807
intro 26808
gen 26809
mp 26785 26792 26810
gen 26811
gen 26812
mp 41 26780 26813
intro 26814
+ 127 18
= 26816 1
+ 2342 5
= 26818 1
+ 10877 1
+ 11004 1
= 26821 20928
spec 20230 17 20231
spec 26822 1 26823
= 26818 13
spec 5222 5 5223
refl 19
law 26827
subst 26825 18 10877 26826 26828
subst 26819 26820 31 26824 26829
= 1 26818
+ 2342 1
= 26832 20927
spec 14565 5 14566
spec 26833 1 26834
subst 26831 19 20 26835 26828
subst 26817 19 31 26830 26836
gen 26837
gen 26838
gen 26839
mp 35 26815 26840
intro 26841
+ 17 13
+ 150 17
= 1 26844
spec 14565 1 14566
spec 20229 5 26846
refl 26
law 26848
subst 26845 26 26843 26847 26849
= 26816 128
refl 20
law 26852
subst 26851 8 13 10903 26853
subst 26817 26843 26 26850 26854
subst 26819 20 26 26855 26835
gen 26856
gen 26857
gen 26858
mp 30 26842 26859
intro 26860
+ 18 208
+ 17 25365
= 26862 26863
imp 21 26864
all 26865
+ 8 0
+ 5 15853
= 26867 26868
ind 21
+ 18 0
= 26871 1
= 18 25
= 1 9977
refl 15853
law 26875
subst 26874 15853 1 15858 26876
refl 8
law 26878
subst 26873 1 15853 26877 26879
add0 8
law 26881
subst 26872 8 26868 26880 26882
mp 26869 26870 26883
+ 2342 6
= 26885 1
s 19
s 26818
= 26888 1
s 20
s 26816
= 26891 1
+ 17 9
+ 127 25378
= 26894 128
refl 26893
law 26896
subst 26895 9 25365 25386 26897
= 1 26894
addS 17 8
law 26900
subst 26899 26893 26890 26901 26897
subst 26892 26893 26863 26898 26902
= 26888 208
refl 26887
law 26905
subst 26904 19 20 2765 26906
subst 26889 26890 26863 26903 26907
addS 18 1
law 26909
subst 26886 26887 26863 26908 26910
intro 26911
gen 26912
mp 26866 26884 26913
gen 26914
gen 26915
mp 24 26861 26916
intro 26917
= 25365 22656
imp 14 26919
all 26920
= 15853 2
ind 14
= 1 10941
refl 2
law 26925
subst 26924 2 1 8934 26926
subst 26322 1 2 26927 15858
mp 26922 26923 26928
s 13
= 1 22659
spec 11 1 2765
spec 10 5 26932
subst 26931 22656 26930 26933 22704
= 25378 208
refl 9
law 26936
subst 26935 8 13 2765 26937
subst 25379 26930 22656 26934 26938
subst 25607 9 22656 26939 25383
intro 26940
gen 26941
mp 26921 26929 26942
gen 26943
mp 16 26918 26944
intro 26945
+ 6 208
s 25365
= 26947 26948
imp 10 26949
all 26950
+ 208 0
= 26952 15854
ind 10
+ 6 0
= 26955 1
subst 25552 1 15853 26877 25571
add0 208
law 26958
subst 26956 208 15854 26957 26959
mp 26953 26954 26960
+ 183 6
= 26962 1
s 7
s 22662
= 26965 1
s 9
s 25378
= 26968 208
refl 26967
law 26970
subst 26969 9 25365 25386 26971
= 26965 208
refl 26964
law 26974
subst 26973 7 9 2765 26975
subst 26966 26967 26948 26972 26976
addS 6 1
law 26978
subst 26963 26964 26948 26977 26979
intro 26980
gen 26981
mp 26951 26961 26982
gen 26983
mp 12 26946 26984
intro 26985
+ 0 208
= 26987 208
imp 3 26988
all 26989
+ 0 0
= 26991 0
ind 3
add0 0
law 26994
mp 26992 26993 26995
+ 0 6
= 26997 1
s 2
s 10941
= 27000 208
refl 26999
law 27002
subst 27001 2 1 2765 27003
addS 0 1
law 27005
subst 26998 26999 208 27004 27006
intro 27007
gen 27008
mp 26990 26996 27009
mp 4 26986 27010"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 15
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 9
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 7
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 7
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 15 result13
    (link Peanis.Theory.pa target part13.rest 7 result14
    (link Peanis.Theory.pa target part14.rest 9 result15
    (link Peanis.Theory.pa target part15.rest 7 result16
    (link Peanis.Theory.pa target part16.rest 7 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))) → (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → (n2 = (n3 * n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (n4 = n5))))) → (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → False) → (n4 = 0))) → (n2 = (n3 * n4)))))))))) :=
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
