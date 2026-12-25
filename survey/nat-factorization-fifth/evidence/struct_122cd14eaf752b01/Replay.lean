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
* 11 3
v n3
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
= 3 0
imp 27 7
* 1 11
s 29
= 4 30
imp 31 7
all 32
imp 33 7
* 3 30
+ 35 1
= 5 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 34 41
imp 42 7
s 5
+ 44 3
v n7
= 45 46
imp 47 7
all 48
imp 49 7
s 11
+ 51 3
* 44 13
s 53
= 52 54
imp 55 7
all 56
imp 57 7
v n4
* 3 54
+ 60 11
= 59 61
imp 62 7
all 63
imp 64 7
imp 65 7
imp 58 66
imp 67 7
* 44 11
s 69
+ 70 3
s 44
* 72 13
s 73
= 71 74
imp 75 7
all 76
imp 77 7
* 3 74
+ 79 69
= 59 80
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
imp 68 87
imp 50 88
all 89
all 90
s 59
+ 92 3
v n5
s 94
* 95 11
s 96
= 93 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 59
= 5 103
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
imp 43 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
+ 94 3
= 123 1
imp 124 7
all 125
imp 126 7
= 11 0
imp 127 128
= 5 0
imp 130 128
v n10
* 11 132
s 133
+ 134 3
= 135 74
imp 136 7
all 137
imp 138 7
+ 79 133
= 59 140
imp 141 7
all 142
imp 143 7
imp 144 7
imp 139 145
imp 146 7
imp 68 147
imp 50 148
all 149
all 150
s 13
+ 152 3
= 153 97
imp 154 7
all 155
imp 156 7
+ 102 13
= 5 158
imp 159 7
all 160
imp 161 7
imp 162 7
imp 157 163
imp 164 7
imp 165 7
imp 151 166
imp 167 7
imp 168 7
imp 43 169
imp 170 7
imp 171 7
all 172
imp 173 7
imp 174 7
all 175
imp 176 7
* 3 11
= 178 13
imp 179 7
imp 177 180
imp 181 7
imp 182 7
all 183
imp 184 7
= 4 94
imp 186 7
all 187
imp 188 7
imp 130 7
* 94 3
= 191 11
imp 192 7
all 193
imp 194 7
imp 195 7
imp 190 196
imp 189 197
imp 198 7
imp 185 199
imp 200 7
imp 201 7
imp 131 202
imp 203 7
imp 204 7
imp 129 205
imp 206 7
imp 207 7
all 208
imp 209 7
= 52 13
imp 211 7
all 212
imp 213 7
imp 210 214
imp 122 215
all 216
all 217
imp 28 218
imp 26 219
all 220
all 221"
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
+ 51 1
= 249 5
imp 250 89
all 251
imp 252 89
imp 253 212
all 254
= 249 6
imp 256 89
all 257
imp 258 89
all 259
s 127
= 7 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 5
= 267 17
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
imp 274 89
all 275
imp 276 89
all 277
all 278
= 7 127
imp 280 89
all 281
imp 282 89
+ 69 1
= 284 127
imp 285 89
imp 283 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 291 89
all 292
imp 293 89
imp 253 294
all 295
all 296
= 17 0
= 5 0
imp 298 299
= 249 127
imp 301 89
all 302
imp 303 89
= 7 142
imp 305 89
all 306
imp 307 89
* 127 17
+ 309 1
= 310 142
imp 311 89
imp 308 312
imp 313 89
imp 314 89
all 315
imp 316 89
imp 304 317
imp 318 89
imp 300 319
imp 320 89
imp 288 321
all 322
all 323
all 324
all 325
imp 299 206
= 249 17
imp 328 89
all 329
imp 330 89
imp 331 291
imp 332 89
imp 327 333
imp 334 89
imp 335 89
all 336
imp 337 89
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 184 0
imp 358 89
all 359
imp 360 89
* 183 127
s 362
= 7 363
imp 364 89
all 365
imp 366 89
* 1 363
+ 368 5
= 142 369
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
* 183 5
s 377
+ 378 1
s 183
* 380 127
s 381
= 379 382
imp 383 89
all 384
imp 385 89
* 1 382
+ 387 377
= 142 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 376 395
imp 361 396
all 397
all 398
imp 357 89
imp 399 400
imp 401 89
imp 402 89
imp 357 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 408 89
all 409
imp 410 89
= 249 69
imp 412 89
all 413
imp 414 89
imp 253 415
imp 331 416
all 417
all 418
* 127 1
= 420 17
imp 421 89
all 422
imp 423 89
= 420 69
imp 425 89
all 426
imp 427 89
imp 424 428
all 429
all 430
all 431
= 25 69
imp 433 89
all 434
imp 435 89
imp 253 436
all 437
all 438
= 8 127
imp 440 89
all 441
imp 442 89
= 59 17
imp 444 89
all 445
imp 446 89
imp 443 447
imp 253 448
all 449
imp 136 89
imp 450 451
imp 452 89
imp 453 89
imp 253 454
imp 455 89
imp 456 89
all 457
imp 458 89
all 459
all 460
* 363 1
+ 462 5
= 463 142
imp 464 89
all 465
imp 466 89
imp 467 89
imp 367 468
imp 469 89
imp 470 376
all 471
all 472
all 473
all 474
imp 376 89
all 476
imp 477 89
all 478
all 479
all 480
* 5 5
* 5 482
s 483
= 58 484
imp 485 89
all 486
imp 487 89
imp 253 488
all 489
* 309 59
* 163 70
= 491 492
all 493
all 494
all 495
all 496
= 249 142
imp 498 89
all 499
imp 500 89
= 8 142
imp 502 89
all 503
imp 504 89
v n5
= 59 506
imp 507 89
all 508
imp 509 89
imp 505 510
imp 253 511
all 512
= 25 127
imp 514 89
all 515
imp 516 89
= 7 17
imp 518 89
all 519
imp 520 89
* 183 506
s 522
* 523 5
* 261 506
s 525
* 526 1
s 527
= 524 528
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
imp 521 535
imp 517 536
imp 513 537
imp 501 538
all 539
all 540
all 541
all 542
s 70
* 5 544
+ 545 1
* 17 546
s 547
s 69
* 549 544
= 548 550
all 551
all 552
all 553
= 59 127
imp 555 89
all 556
imp 557 89
imp 219 558
imp 253 559
all 560
* 6 142
s 562
* 563 1
* 261 142
s 565
* 566 17
s 567
= 564 568
imp 569 89
all 570
imp 571 89
imp 283 572
all 573
imp 574 89
all 575
imp 576 89
imp 561 577
imp 331 578
all 579
all 580
s 266
+ 309 5
* 582 583
+ 17 584
* 1 583
+ 586 17
* 587 261
+ 588 5
= 585 589
all 590
all 591
all 592
all 593
= 184 566
imp 595 89
all 596
imp 597 89
* 1 566
+ 599 17
= 506 600
imp 601 89
all 602
imp 603 89
imp 604 89
imp 598 605
imp 606 89
* 566 1
= 608 5
imp 609 89
all 610
imp 611 89
+ 506 5
= 613 600
imp 614 89
all 615
imp 616 89
imp 617 89
imp 598 618
imp 619 89
imp 612 620
imp 607 621
all 622
all 623
all 624
all 625
all 626
= 59 142
imp 628 89
all 629
imp 630 89
imp 443 631
imp 253 632
all 633
= 5 600
imp 635 89
all 636
imp 637 89
imp 638 89
imp 598 639
imp 640 89
= 184 506
imp 642 89
all 643
imp 644 89
v n6
* 183 646
s 647
= 7 648
imp 649 89
all 650
imp 651 89
v n7
* 1 648
+ 654 5
= 653 655
imp 656 89
all 657
imp 658 89
imp 659 89
imp 652 660
imp 661 89
= 127 655
imp 663 89
all 664
imp 665 89
imp 666 89
imp 652 667
imp 668 89
imp 662 669
imp 645 670
all 671
all 672
imp 673 89
imp 641 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 443 679
imp 634 680
imp 304 681
all 682
all 683
all 684
all 685
imp 376 505
all 687
all 688
all 689
all 690
imp 215 521
all 692
all 693
s 142
+ 695 1
s 506
= 696 697
imp 698 89
all 699
imp 700 89
* 695 5
+ 702 127
= 703 506
* 695 1
+ 705 17
= 706 506
imp 707 219
imp 704 708
imp 701 709
all 710
all 711
all 712
all 713
all 714
all 715
= 184 261
imp 717 89
all 718
imp 719 89
+ 266 17
= 721 142
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 727 89
= 267 142
imp 729 89
all 730
imp 731 89
imp 732 89
imp 265 733
imp 734 89
imp 735 119
imp 728 736
all 737
all 738
all 739
all 740
imp 376 470
all 742
all 743
all 744
all 745
= 7 566
imp 747 89
all 748
imp 749 89
+ 599 5
= 506 751
imp 752 89
all 753
imp 754 89
imp 755 89
imp 750 756
imp 757 89
imp 758 119
imp 607 759
all 760
all 761
all 762
all 763
all 764
= 143 5
imp 766 89
all 767
imp 768 89
* 183 142
s 770
= 7 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 5
= 127 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
imp 662 784
imp 645 785
all 786
all 787
imp 788 89
all 789
imp 790 89
imp 769 791
imp 450 792
imp 253 793
all 794
all 795
all 796
all 797
+ 261 1
s 702
= 799 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 127
= 17 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
= 184 646
imp 814 89
all 815
imp 816 89
* 183 653
s 818
= 7 819
imp 820 89
all 821
imp 822 89
v n8
* 1 819
+ 825 5
= 824 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 823 831
imp 832 89
imp 833 376
imp 817 834
all 835
all 836
imp 837 89
imp 813 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
all 846
all 847
all 848
all 849
* 183 824
s 851
= 7 852
imp 853 89
all 854
imp 855 89
v n9
* 1 852
+ 858 5
= 857 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 856 864
imp 865 89
imp 866 662
imp 645 867
all 868
all 869
= 184 127
imp 871 89
all 872
imp 873 89
= 506 777
imp 875 89
all 876
imp 877 89
imp 878 89
imp 775 879
imp 880 89
imp 881 662
imp 874 882
imp 870 883
all 884
all 885
all 886
all 887
all 888
all 889
all 890
imp 817 396
all 892
all 893
imp 813 89
imp 894 895
imp 896 89
imp 897 89
imp 357 898
imp 899 89
imp 900 89
all 901
imp 902 89
imp 903 89
all 904
imp 905 89
s 646
= 184 907
imp 908 89
all 909
imp 910 89
imp 911 396
all 912
all 913
* 695 127
s 915
+ 916 1
s 695
* 918 5
s 919
= 917 920
imp 921 89
all 922
imp 923 89
* 1 920
+ 925 915
= 17 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 924 931
imp 932 89
imp 933 89
imp 914 934
imp 935 89
imp 936 89
imp 357 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 906 945
all 946
all 947
imp 906 89
all 949
imp 950 89
all 951
* 5 506
s 953
+ 954 1
= 955 382
imp 956 89
all 957
imp 958 89
+ 387 953
= 142 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 376 967
imp 361 968
all 969
all 970
imp 971 400
imp 972 89
imp 973 89
imp 357 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
all 982
= 696 127
imp 984 89
all 985
imp 986 89
s 161
+ 988 1
= 989 163
imp 990 89
all 991
imp 992 89
imp 123 993
imp 331 994
imp 987 995
all 996
all 997
all 998
all 999
* 5 653
s 1001
+ 1002 1
= 1003 382
imp 1004 89
all 1005
imp 1006 89
+ 387 1001
= 142 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1007 1013
imp 1014 89
imp 376 1015
imp 817 1016
all 1017
all 1018
imp 1019 895
imp 1020 89
imp 1021 89
imp 357 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 911 1016
all 1031
all 1032
* 127 506
s 1034
+ 1035 1
= 1036 920
imp 1037 89
all 1038
imp 1039 89
+ 925 1034
= 17 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1040 1046
imp 1047 89
imp 1048 89
imp 1033 1049
imp 1050 89
imp 1051 89
imp 357 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1030 1060
all 1061
all 1062
all 1063
= 143 51
imp 1065 89
all 1066
imp 1067 89
imp 1068 299
= 184 653
imp 1070 89
all 1071
imp 1072 89
* 5 857
s 1074
+ 1075 1
= 1076 382
imp 1077 89
all 1078
imp 1079 89
+ 387 1074
= 142 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
imp 1080 1086
imp 1087 89
imp 376 1088
imp 1073 1089
all 1090
all 1091
* 697 5
s 1093
= 799 1094
imp 1095 89
all 1096
imp 1097 89
* 1 1094
+ 1099 127
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1098 1105
imp 1106 89
imp 1107 89
imp 1092 1108
imp 1109 89
imp 1110 89
imp 357 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
= 64 127
imp 1120 89
imp 1119 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
= 342 142
imp 1127 89
all 1128
imp 1129 89
imp 298 89
* 142 1
= 1132 5
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1131 1137
imp 1130 1138
imp 1139 89
imp 1126 1140
imp 1141 89
imp 1142 89
imp 300 1143
imp 1144 89
imp 1145 89
imp 1069 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
all 1154
all 1155
= 342 17
imp 1157 89
all 1158
imp 1159 89
= 1 51
imp 1161 89
= 1 17
imp 1162 1163
imp 558 1164
all 1165
imp 1166 89
imp 1160 1167
imp 1168 89
= 128 51
imp 1170 89
all 1171
imp 1172 89
imp 1173 299
= 127 0
imp 1175 299
* 5 824
s 1177
+ 1178 1
= 1179 382
imp 1180 89
all 1181
imp 1182 89
+ 387 1177
= 142 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1183 1189
imp 1190 89
imp 376 1191
imp 1073 1192
all 1193
all 1194
imp 1195 1108
imp 1196 89
imp 1197 89
imp 357 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
= 64 142
imp 1207 89
imp 1206 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
= 342 127
imp 1214 89
all 1215
imp 1216 89
imp 1175 89
= 420 5
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1218 1223
imp 1217 1224
imp 1225 89
imp 1213 1226
imp 1227 89
imp 1228 89
imp 1176 1229
imp 1230 89
imp 1231 89
imp 1174 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1169 1237
imp 1169 89
imp 1239 206
imp 1240 89
imp 1238 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
all 1246
all 1247
= 184 824
imp 1249 89
all 1250
imp 1251 89
imp 1252 396
all 1253
all 1254
* 907 5
s 1256
= 799 1257
imp 1258 89
all 1259
imp 1260 89
* 1 1257
+ 1262 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1261 1268
imp 1269 89
imp 1270 89
imp 1255 1271
imp 1272 89
imp 1273 89
imp 357 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
= 1 127
imp 1162 1283
imp 631 1284
all 1285
imp 1286 89
imp 1217 1287
imp 1288 89
imp 1068 298
imp 299 298
imp 1252 1089
all 1292
all 1293
imp 1294 1271
imp 1295 89
imp 1296 89
imp 357 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
= 64 17
imp 1306 89
imp 1305 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 299 89
imp 1313 1137
imp 1130 1314
imp 1315 89
imp 1312 1316
imp 1317 89
imp 1318 89
imp 1291 1319
imp 1320 89
imp 1321 89
imp 1290 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1289 1327
imp 1289 89
imp 1329 299
imp 1330 89
imp 1328 1331
imp 1332 89
imp 1333 89
imp 1282 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
all 1342
all 1343
imp 298 1283
+ 420 5
= 1346 142
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 283 1351
imp 1352 89
imp 304 1353
imp 1354 89
imp 1345 1355
imp 1356 89
imp 288 1357
all 1358
all 1359
all 1360
all 1361
imp 299 1163
+ 70 5
= 1364 127
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 521 1369
imp 1370 89
imp 331 1371
imp 1372 89
imp 1363 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
all 1378
all 1379
imp 1030 89
all 1381
imp 1382 89
all 1383
all 1384
= 70 5
imp 1386 89
all 1387
imp 1388 89
imp 1389 1222
imp 424 1390
all 1391
all 1392
all 1393
* 5 646
s 1395
+ 1396 1
= 1397 382
imp 1398 89
all 1399
imp 1400 89
+ 387 1395
= 142 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 376 1409
imp 361 1410
all 1411
all 1412
= 799 344
imp 1414 89
all 1415
imp 1416 89
+ 349 127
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
imp 357 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 1161
all 1438
all 1439
= 799 920
imp 1441 89
all 1442
imp 1443 89
+ 925 127
= 17 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1444 1450
imp 1451 89
imp 1452 89
imp 1033 1453
imp 1454 89
imp 1455 89
imp 357 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
* 1 127
= 5 1465
imp 1466 89
imp 1206 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1464 1472
all 1473
all 1474
all 1475
= 696 1094
imp 1477 89
all 1478
imp 1479 89
+ 1099 142
= 17 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1480 1486
imp 1487 89
imp 1488 89
imp 1195 1489
imp 1490 89
imp 1491 89
imp 357 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1206 119
imp 1500 1501
all 1502
all 1503
all 1504
all 1505
imp 817 1089
all 1507
all 1508
imp 1509 895
imp 1510 89
imp 1511 89
imp 357 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
+ 824 646
= 184 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 1089
all 1526
all 1527
* 506 127
s 1529
+ 1530 1
+ 646 142
s 1532
* 1533 5
s 1534
= 1531 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 1529
= 17 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
imp 1548 89
imp 1528 1549
imp 1550 89
imp 1551 89
imp 357 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1520 1560
all 1561
all 1562
imp 1030 1563
all 1564
all 1565
all 1566
= 696 1257
imp 1568 89
all 1569
imp 1570 89
+ 1262 142
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1571 1577
imp 1578 89
imp 1579 89
imp 1294 1580
imp 1581 89
imp 1582 89
imp 357 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1119 1389
imp 1591 1592
imp 147 1593
all 1594
all 1595
all 1596
all 1597
all 1598
* 309 1
= 1600 163
imp 1601 89
all 1602
imp 1603 89
imp 1604 1389
imp 1131 1605
all 1606
all 1607
all 1608
= 342 506
imp 1610 89
all 1611
imp 1612 89
v n10
* 5 1614
s 1615
+ 1616 1
= 1617 382
imp 1618 89
all 1619
imp 1620 89
+ 387 1615
= 142 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 376 1629
imp 1073 1630
all 1631
all 1632
imp 1633 1108
imp 1634 89
imp 1635 89
imp 357 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 1120
all 1645
* 506 1
= 1647 5
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
= 184 857
imp 1653 89
all 1654
imp 1655 89
imp 1656 1630
all 1657
all 1658
s 653
* 1660 5
s 1661
= 799 1662
imp 1663 89
all 1664
imp 1665 89
* 1 1662
+ 1667 127
= 17 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1666 1673
imp 1674 89
imp 1675 89
imp 1659 1676
imp 1677 89
imp 1678 89
imp 357 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 631
all 1688
= 143 17
imp 1690 89
all 1691
imp 1692 89
imp 1689 1693
imp 1693 1689
imp 1695 89
imp 1694 1696
imp 1697 89
imp 1652 1698
imp 1646 1699
imp 1131 1700
imp 1613 1701
all 1702
all 1703
all 1704
all 1705
all 1706
+ 506 1
= 1708 51
imp 1709 89
all 1710
imp 1711 89
imp 1712 298
imp 1175 298
imp 1252 1630
all 1715
all 1716
imp 1717 1271
imp 1718 89
imp 1719 89
imp 357 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
* 1 17
= 1729 142
imp 1730 89
imp 1728 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 1647 17
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1218 1741
imp 1613 1742
imp 1743 89
imp 1736 1744
imp 1745 89
imp 1746 89
imp 1714 1747
imp 1748 89
imp 1749 89
imp 1713 1750
imp 1751 89
imp 1119 1120
imp 1752 1753
all 1754
all 1755
all 1756
all 1757
all 1758
all 1753
imp 1148 1760
all 1761
all 1762
all 1763
all 1764
imp 1148 1139
all 1766
all 1767
all 1768
all 1769
imp 1119 631
all 1771
imp 1148 1772
all 1773
all 1774
all 1775
all 1776
= 0 0
imp 1778 299
= 64 0
imp 1780 89
imp 1206 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1778 89
imp 1787 1223
imp 1217 1788
imp 1789 89
imp 1786 1790
imp 1791 89
imp 1792 89
imp 1779 1793
imp 1794 89
imp 1795 89
imp 1174 1796
imp 1797 89
imp 1798 299
all 1799
all 1800
all 1801
imp 1148 1069
all 1803
all 1804
all 1805
all 1806
+ 646 1
= 1808 51
imp 1809 89
all 1810
imp 1811 89
imp 1812 1175
= 142 0
imp 1814 1175
v n11
* 5 1816
s 1817
+ 1818 1
= 1819 382
imp 1820 89
all 1821
imp 1822 89
+ 387 1817
= 142 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1823 1829
imp 1830 89
imp 376 1831
imp 1656 1832
all 1833
all 1834
imp 1835 1676
imp 1836 89
imp 1837 89
imp 357 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
= 1465 506
imp 1847 89
imp 1846 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
= 342 646
imp 1854 89
all 1855
imp 1856 89
imp 1814 89
* 646 1
= 1859 127
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1858 1864
imp 1857 1865
imp 1866 89
imp 1853 1867
imp 1868 89
imp 1869 89
imp 1815 1870
imp 1871 89
imp 1872 89
imp 1813 1873
imp 1874 89
imp 1812 299
imp 1814 299
imp 1073 1832
all 1878
all 1879
imp 1880 1108
imp 1881 89
imp 1882 89
imp 357 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
= 64 506
imp 1892 89
imp 1891 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
= 1859 5
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1858 1903
imp 1857 1904
imp 1905 89
imp 1898 1906
imp 1907 89
imp 1908 89
imp 1877 1909
imp 1910 89
imp 1911 89
imp 1876 1912
imp 1913 89
= 127 5
imp 1914 1915
imp 1875 1916
all 1917
all 1918
all 1919
all 1920
all 1921
all 1922
imp 1728 1208
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1218 1652
imp 1613 1929
imp 1930 89
imp 1928 1931
imp 1932 89
imp 1933 89
imp 1714 1934
imp 1935 89
imp 1936 89
imp 1713 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1712 299
imp 1644 1208
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1931
imp 1949 89
imp 1950 89
imp 1176 1951
imp 1952 89
imp 1953 89
imp 1943 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 119
imp 1942 1960
all 1961
all 1962
all 1963
all 1964
imp 1814 298
imp 1305 1893
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1858 1137
imp 1130 1972
imp 1973 89
imp 1971 1974
imp 1975 89
imp 1976 89
imp 1966 1977
imp 1978 89
imp 1979 89
imp 1290 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1289 1985
imp 1986 1331
imp 1987 89
imp 1119 1893
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 1974
imp 1994 89
imp 1995 89
imp 1877 1996
imp 1997 89
imp 1998 89
imp 1069 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 1289 2004
imp 1329 206
imp 2006 89
imp 2005 2007
imp 2008 89
imp 2009 119
imp 1988 2010
all 2011
all 2012
all 2013
all 2014
imp 399 1426
imp 2016 89
imp 2017 89
imp 357 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 1161
all 2027
imp 914 1453
imp 2029 89
imp 2030 89
imp 357 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 1073 396
all 2040
all 2041
imp 2042 1108
imp 2043 89
imp 2044 89
imp 357 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
* 183 1
= 5 2054
imp 2055 89
imp 2053 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2039 2061
all 2062
all 2063
imp 2042 1489
imp 2065 89
imp 2066 89
imp 357 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2053 119
imp 2075 2076
all 2077
all 2078
all 2079
imp 1656 396
all 2081
all 2082
imp 2083 1676
imp 2084 89
imp 2085 89
imp 357 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
= 1 142
imp 1162 2095
imp 510 2096
all 2097
imp 2098 89
imp 1130 2099
imp 2100 89
imp 1712 1175
imp 299 1175
imp 1687 1307
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 1313 1652
imp 1613 2109
imp 2110 89
imp 2108 2111
imp 2112 89
imp 2113 89
imp 2103 2114
imp 2115 89
imp 2116 89
imp 2102 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2101 2122
imp 2101 89
imp 2124 298
imp 2125 89
imp 2123 2126
imp 2127 89
imp 2128 89
imp 2094 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 1728 1307
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 2111
imp 2140 89
imp 2141 89
imp 1291 2142
imp 2143 89
imp 2144 89
imp 1713 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2101 2150
imp 2124 299
imp 2152 89
imp 2151 2153
imp 2154 89
imp 2155 89
imp 2094 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 119
imp 2134 2162
all 2163
all 2164
all 2165
all 2166
imp 1914 89
all 2168
imp 2169 89
imp 2170 1163
all 2171
imp 1148 2172
all 2173
all 2174
all 2175
all 2176
imp 231 89
all 2178
imp 2179 89
imp 2180 206
all 2181
imp 447 447
imp 102 2183
all 2184
imp 2185 89
imp 92 2186
imp 2187 89
imp 2188 89
imp 102 2189
imp 2190 89
all 2191
imp 558 447
imp 631 2193
all 2194
imp 2195 89
imp 447 2196
imp 2197 89
imp 2198 89
imp 558 2199
imp 2200 89
imp 631 447
imp 558 2202
all 2203
imp 2204 89
imp 558 2205
imp 2206 89
imp 2207 89
imp 447 2208
imp 2209 89
imp 2201 2210
all 2211
all 2212
all 2213
= 420 18
imp 2215 89
all 2216
imp 2217 89
imp 2218 1222
imp 424 2219
all 2220
all 2221
all 2222
imp 2218 424
imp 1222 2224
all 2225
all 2226
all 2227
+ 17 163
+ 0 420
= 2229 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 1389
all 2238
all 2239
* 506 5
+ 142 2241
+ 127 1647
= 2242 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
+ 127 2241
+ 17 1647
= 2251 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
= 2242 2252
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2259 2266
imp 2250 2267
all 2268
all 2269
all 2270
all 2271
* 142 5
+ 127 2273
+ 17 1132
= 2274 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
+ 17 2273
+ 127 1132
= 2283 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2282 2291
all 2292
all 2293
all 2294
= 1132 127
imp 2296 89
all 2297
imp 2298 89
imp 2282 2259
imp 2299 2300
all 2301
all 2302
all 2303
all 2304
imp 1389 2237
all 2306
all 2307
imp 510 447
imp 631 2309
all 2310
imp 2311 89
imp 631 2312
imp 2313 89
imp 2314 89
imp 558 2315
imp 2316 89
imp 558 2309
all 2318
imp 2319 89
imp 631 2320
imp 2321 89
imp 2322 89
imp 447 2323
imp 2324 89
imp 2317 2325
imp 2250 2326
all 2327
all 2328
all 2329
all 2330
= 799 506
imp 2332 89
all 2333
imp 2334 89
* 142 127
+ 2336 17
= 2337 506
imp 2338 89
imp 2335 2339
imp 2340 89
= 7 506
imp 2342 89
all 2343
imp 2344 89
+ 2273 1
= 2346 506
imp 2347 89
imp 2345 2348
imp 2349 89
= 17 1
imp 2351 89
imp 1915 2352
imp 2353 89
imp 2350 2354
imp 2341 2355
all 2356
all 2357
all 2358
all 2359
all 2360
all 2361
imp 1357 288
imp 321 2363
imp 304 2364
all 2365
all 2366
all 2367
all 2368
imp 1357 285
imp 321 2370
all 2371
all 2372
all 2373
all 2374
+ 142 420
= 2229 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 1375 2383
all 2384
all 2385
all 2386
= 5 17
imp 1175 2388
= 184 142
imp 2390 89
all 2391
imp 2392 89
+ 1132 17
= 2394 127
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
imp 501 2401
imp 2402 89
imp 2389 2403
imp 2404 89
imp 510 2202
all 2406
imp 2407 89
imp 558 2408
imp 2409 89
imp 2410 89
imp 631 2411
imp 2412 89
imp 2325 2413
imp 2405 2414
all 2415
all 2416
all 2417
all 2418
imp 2201 89
all 2420
imp 2421 89
imp 517 2422
all 2423
all 2424
all 2425
all 2422
all 2427
imp 1389 1604
all 2429
all 2430
all 2431
= 420 506
imp 2433 89
all 2434
imp 2435 89
= 420 142
imp 2437 89
all 2438
imp 2439 89
= 59 646
imp 2441 89
all 2442
imp 2443 89
imp 510 631
imp 2444 2445
all 2446
imp 2447 89
imp 2440 2448
imp 2449 89
imp 2450 89
imp 2436 2451
imp 2452 89
* 17 506
= 59 2454
imp 2455 89
all 2456
imp 2457 89
* 17 142
= 59 2459
imp 2460 89
all 2461
imp 2462 89
* 17 127
= 59 2464
imp 2465 89
all 2466
imp 2467 89
imp 2463 2468
imp 2458 2469
imp 2453 2470
all 2471
all 2472
all 2473
all 2474
all 2475
imp 119 1389
all 2477
all 2478
imp 447 1161
imp 558 2480
all 2481
= 55 17
imp 2483 89
all 2484
imp 2485 89
= 59 51
imp 2487 89
all 2488
imp 2489 89
imp 447 2490
imp 558 2491
all 2492
imp 2493 89
imp 97 2494
imp 2495 89
imp 2496 89
imp 2486 2497
imp 2498 89
imp 2482 2499
all 2500
all 2501
imp 558 1161
imp 447 2503
all 2504
= 59 309
imp 2506 89
all 2507
imp 2508 89
imp 2509 558
imp 558 2509
imp 2511 89
imp 2510 2512
imp 2513 89
imp 2505 2514
all 2515
all 2516
all 2517
imp 631 1161
imp 447 2519
all 2520
imp 2509 447
imp 447 2509
imp 2523 89
imp 2522 2524
imp 2525 89
imp 2521 2526
all 2527
all 2528
all 2529
imp 424 89
imp 428 89
imp 1223 2532
imp 2531 2533
imp 1289 2534
all 2535
all 2536
all 2537
= 342 653
imp 2539 89
all 2540
imp 2541 89
= 59 824
imp 2543 89
all 2544
imp 2545 89
= 1 653
imp 1162 2547
imp 2546 2548
all 2549
imp 2550 89
imp 2542 2551
imp 2552 89
= 506 0
imp 2554 89
+ 653 1
= 2556 51
imp 2557 89
all 2558
imp 2559 89
imp 2560 1175
imp 2554 1175
v n12
* 5 2563
s 2564
+ 2565 1
= 2566 382
imp 2567 89
all 2568
imp 2569 89
+ 387 2564
= 142 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2570 2576
imp 2577 89
imp 376 2578
imp 1656 2579
all 2580
all 2581
imp 2582 1676
imp 2583 89
imp 2584 89
imp 357 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
= 1729 646
imp 2594 89
imp 2593 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
* 653 1
= 2601 17
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2555 2606
imp 2542 2607
imp 2608 89
imp 2600 2609
imp 2610 89
imp 2611 89
imp 2562 2612
imp 2613 89
imp 2614 89
imp 2561 2615
imp 2616 89
imp 2560 298
imp 1252 2579
all 2619
all 2620
imp 2621 1271
imp 2622 89
imp 2623 89
imp 357 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 1893
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 2601 5
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 1858 2642
imp 2542 2643
imp 2644 89
imp 2637 2645
imp 2646 89
imp 2647 89
imp 1966 2648
imp 2649 89
imp 2650 89
imp 2618 2651
imp 2652 89
+ 127 17
= 2654 0
imp 2560 2655
* 506 142
= 2657 0
imp 2658 2655
+ 857 824
= 184 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 2579
all 2665
all 2666
+ 653 646
s 2668
* 2669 5
s 2670
= 799 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 127
= 17 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
imp 2684 89
imp 2667 2685
imp 2686 89
imp 2687 89
imp 357 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
* 1 69
* 646 506
= 2697 2698
imp 2699 89
imp 2696 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2658 89
= 2601 69
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2706 2711
imp 2542 2712
imp 2713 89
imp 2705 2714
imp 2715 89
imp 2716 89
imp 2659 2717
imp 2718 89
imp 2719 89
imp 2656 2720
imp 2721 89
imp 2653 2722
imp 2617 2723
imp 1858 2724
imp 2555 2725
imp 2553 2726
all 2727
all 2728
all 2729
all 2730
all 2731
all 2732
all 2733
imp 2658 1175
= 64 2698
imp 2736 89
imp 2593 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2706 2642
imp 2542 2743
imp 2744 89
imp 2742 2745
imp 2746 89
imp 2747 89
imp 2735 2748
imp 2749 89
imp 2750 89
imp 2561 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2554 298
= 64 646
imp 2758 89
imp 2632 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2555 2642
imp 2542 2765
imp 2766 89
imp 2764 2767
imp 2768 89
imp 2769 89
imp 2757 2770
imp 2771 89
imp 2772 89
imp 2618 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2560 299
imp 1073 2579
all 2780
all 2781
imp 2782 1108
imp 2783 89
imp 2784 89
imp 357 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 1893
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 2645
imp 2799 89
imp 2800 89
imp 1877 2801
imp 2802 89
imp 2803 89
imp 2779 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
= 17 8
imp 2809 2810
imp 2778 2811
imp 2756 2812
all 2813
all 2814
all 2815
imp 207 2816
imp 1313 2817
imp 1289 2818
all 2819
all 2820
all 2821
= 59 653
imp 2823 89
all 2824
imp 2825 89
= 1 646
imp 1162 2827
imp 2826 2828
all 2829
imp 2830 89
imp 1857 2831
imp 2832 89
imp 2833 2756
imp 2833 89
imp 2835 298
imp 2836 89
imp 2834 2837
imp 2838 89
imp 2833 2778
imp 2835 299
imp 2841 89
imp 2840 2842
imp 2843 89
imp 2833 2809
imp 2835 206
imp 2846 89
imp 2845 2847
imp 2848 89
imp 2849 2810
imp 2844 2850
imp 2839 2851
all 2852
all 2853
all 2854
imp 207 2855
imp 1313 2856
all 2857
all 2858
all 2859
imp 906 253
all 2861
all 2862
= 184 1614
imp 2864 89
all 2865
imp 2866 89
imp 2867 396
all 2868
all 2869
s 824
* 2871 5
s 2872
= 799 2873
imp 2874 89
all 2875
imp 2876 89
* 1 2873
+ 2878 127
= 17 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2877 2884
imp 2885 89
imp 2886 89
imp 2870 2887
imp 2888 89
imp 2889 89
imp 357 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
= 1 506
imp 1162 2899
imp 2444 2900
all 2901
imp 2902 89
imp 1613 2903
imp 2904 89
imp 1812 1814
imp 299 1814
imp 2867 1832
all 2908
all 2909
imp 2910 2887
imp 2911 89
imp 2912 89
imp 357 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 1307
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 1313 1903
imp 1857 2927
imp 2928 89
imp 2926 2929
imp 2930 89
imp 2931 89
imp 2907 2932
imp 2933 89
imp 2934 89
imp 2906 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2905 2940
imp 2905 89
imp 2942 1175
imp 2943 89
imp 2941 2944
imp 2945 89
imp 2946 89
imp 2898 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
s 1614
= 184 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 396
all 2958
all 2959
s 2871
* 2961 5
s 2962
= 799 2963
imp 2964 89
all 2965
imp 2966 89
* 1 2963
+ 2968 127
= 17 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2967 2974
imp 2975 89
imp 2976 89
imp 2960 2977
imp 2978 89
imp 2979 89
imp 357 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 1846 1307
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 2929
imp 2994 89
imp 2995 89
imp 2103 2996
imp 2997 89
imp 2998 89
imp 1813 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2905 3004
imp 2942 298
imp 3006 89
imp 3005 3007
imp 3008 89
imp 3009 89
imp 2988 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
= 697 0
imp 3016 299
= 64 907
imp 3018 89
imp 1644 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3016 89
imp 3025 1652
imp 1613 3026
imp 3027 89
imp 3024 3028
imp 3029 89
imp 3030 89
imp 3017 3031
imp 3032 89
imp 3033 89
imp 1943 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 2101 3039
imp 2124 206
imp 3041 89
imp 3040 3042
imp 3043 89
= 5 25
imp 3044 3045
imp 3015 3046
imp 2952 3047
all 3048
all 3049
all 3050
all 3051
all 3052
imp 1389 89
imp 1151 206
all 3055
imp 3054 3056
all 3057
all 3058
imp 447 89
imp 1243 206
all 3061
imp 3060 3062
all 3063
all 3064
imp 207 123
imp 1389 3066
all 3067
all 3068
= 2337 0
imp 3070 299
+ 2657 127
= 64 3072
imp 3073 89
imp 1644 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3070 89
imp 3080 1652
imp 1613 3081
imp 3082 89
imp 3079 3083
imp 3084 89
imp 3085 89
imp 3071 3086
imp 3087 89
imp 3088 89
imp 1943 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 2101 3094
imp 3095 3042
imp 3096 89
imp 3097 206
all 3098
imp 283 3099
imp 253 3100
all 3101
all 3102
all 3103
* 1614 857
+ 3105 824
= 184 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 396
all 3111
all 3112
* 824 653
+ 3114 646
s 3115
* 3116 5
s 3117
= 799 3118
imp 3119 89
all 3120
imp 3121 89
* 1 3118
+ 3123 127
= 17 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3122 3129
imp 3130 89
imp 3131 89
imp 3113 3132
imp 3133 89
imp 3134 89
imp 357 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 2593 1307
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 1313 2642
imp 2542 3149
imp 3150 89
imp 3148 3151
imp 3152 89
imp 3153 89
imp 2103 3154
imp 3155 89
imp 3156 89
imp 2561 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 2833 3162
imp 3163 2837
imp 3164 89
imp 3165 89
imp 3143 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
= 184 3105
imp 3172 89
all 3173
imp 3174 89
imp 3175 396
all 3176
all 3177
s 3114
* 3179 5
s 3180
= 799 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 127
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 3178 3195
imp 3196 89
imp 3197 89
imp 357 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 2632 1307
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 3151
imp 3212 89
imp 3213 89
imp 1291 3214
imp 3215 89
imp 3216 89
imp 2618 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 2833 3222
imp 3223 2842
imp 3224 89
imp 3225 89
imp 3206 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 119
imp 3171 3232
all 3233
all 3234
imp 283 3235
all 3236
all 3237
all 3238
imp 1030 253
all 3240
all 3241
imp 253 3242
all 3243
imp 817 1630
all 3245
all 3246
imp 3247 895
imp 3248 89
imp 3249 89
imp 357 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
= 150 0
imp 1812 3259
* 1 142
= 3261 0
imp 3262 3259
+ 857 653
= 184 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 1832
all 3269
all 3270
+ 653 506
s 3272
* 3273 5
s 3274
= 799 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 127
= 17 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
imp 3288 89
imp 3271 3289
imp 3290 89
imp 3291 89
imp 357 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
= 1465 953
imp 3301 89
imp 3300 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3262 89
imp 3308 1864
imp 1857 3309
imp 3310 89
imp 3307 3311
imp 3312 89
imp 3313 89
imp 3263 3314
imp 3315 89
imp 3316 89
imp 3260 3317
imp 3318 89
imp 3258 3319
imp 1875 3320
imp 1858 3321
imp 1857 3322
all 3323
all 3324
all 3325
all 3326
all 3327
all 3328
+ 697 1
= 3330 1257
imp 3331 89
all 3332
imp 3333 89
+ 1262 506
= 17 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3334 3340
imp 3341 89
imp 3342 89
imp 1717 3343
imp 3344 89
imp 3345 89
imp 357 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
= 1034 0
imp 3355 298
* 142 646
= 64 3357
imp 3358 89
imp 2632 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3355 89
imp 3365 2642
imp 2542 3366
imp 3367 89
imp 3364 3368
imp 3369 89
imp 3370 89
imp 3356 3371
imp 3372 89
imp 3373 89
imp 2618 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 2554 299
imp 2793 2759
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 2767
imp 3386 89
imp 3387 89
imp 3380 3388
imp 3389 89
imp 3390 89
imp 2779 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
+ 1 127
= 5 3397
imp 3396 3398
imp 3379 3399
imp 3354 3400
all 3401
all 3402
all 3403
imp 1313 3404
imp 1217 3405
all 3406
all 3407
all 3408
= 184 51
imp 3410 89
all 3411
imp 3412 89
imp 3413 968
all 3414
all 3415
* 341 5
s 3417
= 799 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 127
= 17 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
imp 3431 89
imp 3416 3432
imp 3433 89
imp 3434 89
imp 357 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
all 3443
= 2336 0
imp 3445 298
= 64 2657
imp 3447 89
imp 1728 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3445 89
imp 3454 1652
imp 1613 3455
imp 3456 89
imp 3453 3457
imp 3458 89
imp 3459 89
imp 3446 3460
imp 3461 89
imp 3462 89
imp 1713 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
+ 1 51
= 5 3469
imp 1959 3470
imp 3468 3471
all 3472
all 3473
imp 207 3474
imp 1160 3475
all 3476
all 3477
s 857
* 1614 3479
= 184 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 396
all 3485
all 3486
* 824 1660
s 3488
* 3489 5
s 3490
= 799 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 127
= 17 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
imp 3504 89
imp 3487 3505
imp 3506 89
imp 3507 89
imp 357 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 2560 1814
imp 2867 2579
all 3518
all 3519
imp 3520 2887
imp 3521 89
imp 3522 89
imp 357 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 1307
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 3151
imp 3537 89
imp 3538 89
imp 2907 3539
imp 3540 89
imp 3541 89
imp 3517 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 2833 3547
imp 2835 1175
imp 3549 89
imp 3548 3550
imp 3551 89
imp 3552 89
imp 3516 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3206 3166
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
= 695 0
imp 3564 299
= 64 697
imp 3566 89
imp 1891 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3564 89
imp 3573 1903
imp 1857 3574
imp 3575 89
imp 3572 3576
imp 3577 89
imp 3578 89
imp 3565 3579
imp 3580 89
imp 3581 89
imp 1876 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 2905 3587
imp 2942 206
imp 3589 89
imp 3588 3590
imp 3591 89
+ 8 51
= 17 3593
imp 3592 3594
imp 3563 3595
imp 3558 3596
all 3597
all 3598
all 3599
imp 1169 3600
all 3601
all 3602
= 342 5
imp 3604 89
all 3605
imp 3606 89
= 1 5
imp 1162 3608
imp 447 3609
all 3610
imp 3611 89
imp 3607 3612
imp 3613 89
* 857 824
= 184 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 396
all 3620
all 3621
* 653 646
s 3623
* 3624 5
s 3625
= 799 3626
imp 3627 89
all 3628
imp 3629 89
* 1 3626
+ 3631 127
= 17 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3630 3637
imp 3638 89
imp 3639 89
imp 3622 3640
imp 3641 89
imp 3642 89
imp 357 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 3010
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 1812 298
imp 1252 1832
all 3658
all 3659
imp 3660 1271
imp 3661 89
imp 3662 89
imp 357 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 1307
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 2929
imp 3677 89
imp 3678 89
imp 1291 3679
imp 3680 89
imp 3681 89
imp 3657 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 2905 3687
imp 2942 299
imp 3689 89
imp 3688 3690
imp 3691 89
imp 3692 89
imp 1282 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
= 5 42
imp 3698 3699
imp 3656 3700
all 3701
all 3702
all 3703
imp 3614 3704
all 3705
imp 298 206
+ 163 1
= 3708 17
imp 3709 89
imp 308 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 304 3715
imp 3716 89
imp 3707 3717
imp 3718 89
imp 2094 3166
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 1282 3226
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 3699
imp 3724 3730
all 3731
all 3732
imp 3719 3733
imp 1289 3734
all 3735
all 3736
all 3737
s 148
+ 3739 1
= 3740 150
imp 3741 89
all 3742
imp 3743 89
imp 123 3744
imp 987 3745
all 3746
all 3747
all 3748
all 3749
all 286
imp 3751 89
imp 335 3752
all 3753
all 3754
all 3755
= 48 5
imp 3757 89
all 3758
imp 3759 89
imp 3760 206
all 3761
imp 447 119
imp 1389 3763
all 3764
all 3765
imp 2490 1161
all 3767
= 25 51
imp 3769 89
all 3770
imp 3771 89
imp 3772 3056
all 3773
all 3774
= 51 0
imp 3776 299
= 64 51
imp 3778 89
imp 1206 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3776 89
imp 3785 1223
imp 1217 3786
imp 3787 89
imp 3784 3788
imp 3789 89
imp 3790 89
imp 3777 3791
imp 3792 89
imp 3793 89
imp 1174 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 206
all 3800
all 3801
imp 1169 3799
imp 3803 1241
imp 3804 89
imp 3805 206
all 3806
all 3807
imp 2026 1334
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 206
all 3814
all 3815
imp 2053 2156
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 1313 521
imp 3821 3822
all 3823
all 3824
imp 3614 3825
all 3826
imp 2094 3226
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 1218 308
imp 3832 3833
+ 824 1
= 3835 51
imp 3836 89
all 3837
imp 3838 89
imp 3839 298
v n13
* 5 3841
s 3842
+ 3843 1
= 3844 382
imp 3845 89
all 3846
imp 3847 89
+ 387 3842
= 142 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3848 3854
imp 3855 89
imp 376 3856
imp 1252 3857
all 3858
all 3859
imp 3860 1271
imp 3861 89
imp 3862 89
imp 357 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 1307
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
= 342 824
imp 3877 89
all 3878
imp 3879 89
* 824 1
= 3881 5
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 1313 3886
imp 3880 3887
imp 3888 89
imp 3876 3889
imp 3890 89
imp 3891 89
imp 1291 3892
imp 3893 89
imp 3894 89
imp 3840 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 2553 3900
imp 2553 89
imp 3902 299
imp 3903 89
imp 3901 3904
imp 3905 89
imp 3906 89
imp 2053 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 3822
all 3913
hyp
spec 3826 127 3915
mp 2101 3916 3915
spec 3914 17 3917
spec 3834 1 3918
imp 1644 1121
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 1131 1652
imp 1613 3925
imp 3926 89
imp 3924 3927
imp 3928 89
imp 3929 89
imp 300 3930
imp 3931 89
imp 3932 89
imp 1943 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 2101 3938
imp 3939 3042
imp 3940 89
imp 3941 89
imp 2075 3942
imp 3943 89
spec 3696 5 3915
mp 2075 3915 3915
intro 3915
mp 3939 3915 3947
mp 2101 3915 3915
intro 3949
dne 3950
intro 3951
mp 3041 3948 3952
intro 3953
mp 3941 3946 3954
intro 3955
mp 3944 3945 3956
intro 3957
mp 3698 3919 3958
mp 1131 3959 3915
intro 3960
intro 3961
gen 3962
gen 3963
intro 3964
intro 3965
gen 3966
gen 3967
intro 3968
imp 2053 3693
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 3822
all 3975
imp 521 3976
all 3977
all 3978
= 7 6
imp 3980 89
all 3981
imp 3982 89
= 7 183
imp 3984 89
all 3985
imp 3986 89
imp 3987 3976
imp 2053 3226
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 3822
all 3994
imp 521 3995
all 3996
spec 3997 208 3915
spec 3988 1 3998
spec 107 208 3915
mp 3983 3999 4000
gen 4001
intro 4002
all 3988
imp 3978 4004
all 4005
= 7 0
imp 4007 89
all 4008
imp 4009 89
imp 4010 3824
all 4011
ind 3978
spec 196 1 3915
imp 112 201
imp 361 4015
= 799 17
imp 4017 89
all 4018
imp 4019 89
= 799 5
imp 4021 89
all 4022
imp 4023 89
imp 123 4024
imp 4020 4025
all 4026
spec 140 208 3915
spec 4027 0 4028
spec 4016 1 4029
mp 4010 4030 3915
spec 112 1 3915
mp 112 4031 4032
mp 195 4014 4033
intro 4034
dne 4035
intro 4036
gen 4037
mp 4012 4013 4038
imp 1814 206
= 249 506
imp 4041 89
all 4042
imp 4043 89
= 7 646
imp 4045 89
all 4046
imp 4047 89
+ 2241 1
= 4049 127
imp 4050 89
imp 4048 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4044 4056
imp 4057 89
imp 4040 4058
imp 4059 89
imp 4060 89
all 4061
= 284 142
imp 4063 89
imp 283 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 331 4069
imp 4070 89
imp 327 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
spec 339 5 3915
spec 4076 127 4077
imp 3912 89
all 4079
spec 1343 1 3915
spec 1342 142 4081
= 799 142
imp 4083 89
all 4084
imp 4085 89
imp 3839 1814
imp 2867 3857
all 4088
all 4089
imp 4090 2887
imp 4091 89
imp 4092 89
imp 357 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 1307
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 3889
imp 4107 89
imp 4108 89
imp 2907 4109
imp 4110 89
imp 4111 89
imp 4087 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 2553 4117
imp 3902 1175
imp 4119 89
imp 4118 4120
imp 4121 89
imp 4122 89
imp 2094 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
= 59 857
imp 4129 89
all 4130
imp 4131 89
= 1 824
imp 1162 4133
imp 4132 4134
all 4135
imp 4136 89
imp 3880 4137
imp 4138 89
+ 857 1
= 4140 51
imp 4141 89
all 4142
imp 4143 89
imp 4144 2554
imp 299 2554
= 184 1816
imp 4147 89
all 4148
imp 4149 89
v n14
* 5 4151
s 4152
+ 4153 1
= 4154 382
imp 4155 89
all 4156
imp 4157 89
+ 387 4152
= 142 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4158 4164
imp 4165 89
imp 376 4166
imp 4150 4167
all 4168
all 4169
* 3479 5
s 4171
= 799 4172
imp 4173 89
all 4174
imp 4175 89
* 1 4172
+ 4177 127
= 17 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4176 4183
imp 4184 89
imp 4185 89
imp 4170 4186
imp 4187 89
imp 4188 89
imp 357 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 1307
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
= 342 857
imp 4203 89
all 4204
imp 4205 89
* 857 1
= 4207 5
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 1313 4212
imp 4206 4213
imp 4214 89
imp 4202 4215
imp 4216 89
imp 4217 89
imp 4146 4218
imp 4219 89
imp 4220 89
imp 4145 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4139 4226
imp 4139 89
imp 4228 1814
imp 4229 89
imp 4227 4230
imp 4231 89
imp 4232 89
imp 2898 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4144 298
imp 1252 4167
all 4240
all 4241
imp 4242 1271
imp 4243 89
imp 4244 89
imp 357 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 1307
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 4215
imp 4259 89
imp 4260 89
imp 1291 4261
imp 4262 89
imp 4263 89
imp 4239 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4139 4269
imp 4228 299
imp 4271 89
imp 4270 4272
imp 4273 89
imp 4274 89
imp 1282 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
= 127 42
imp 4280 4281
imp 4238 4282
imp 4150 396
all 4284
all 4285
imp 4286 4186
imp 4287 89
imp 4288 89
imp 357 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
= 59 1614
imp 4298 89
all 4299
imp 4300 89
= 1 857
imp 1162 4302
imp 4301 4303
all 4304
imp 4305 89
imp 4206 4306
imp 4307 89
+ 1614 1
= 4309 51
imp 4310 89
all 4311
imp 4312 89
imp 4313 1175
v n15
* 5 4315
s 4316
+ 4317 1
= 4318 382
imp 4319 89
all 4320
imp 4321 89
+ 387 4316
= 142 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4322 4328
imp 4329 89
imp 376 4330
imp 1656 4331
all 4332
all 4333
imp 4334 1676
imp 4335 89
imp 4336 89
imp 357 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 1307
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
= 342 1614
imp 4351 89
all 4352
imp 4353 89
* 1614 1
= 4355 5
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 1313 4360
imp 4354 4361
imp 4362 89
imp 4350 4363
imp 4364 89
imp 4365 89
imp 2103 4366
imp 4367 89
imp 4368 89
imp 4314 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4308 4374
imp 4308 89
imp 4376 298
imp 4377 89
imp 4375 4378
imp 4379 89
imp 4380 89
imp 4297 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4313 298
imp 1252 4331
all 4388
all 4389
imp 4390 1271
imp 4391 89
imp 4392 89
imp 357 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 1307
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 4363
imp 4407 89
imp 4408 89
imp 1291 4409
imp 4410 89
imp 4411 89
imp 4387 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4308 4417
imp 4376 299
imp 4419 89
imp 4418 4420
imp 4421 89
imp 4422 89
imp 2094 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 3398
imp 4386 4429
all 4430
= 249 646
imp 4432 89
all 4433
imp 4434 89
= 7 653
imp 4436 89
all 4437
imp 4438 89
* 646 17
+ 4440 1
= 4441 142
imp 4442 89
imp 4439 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4435 4448
imp 4449 89
imp 3380 4450
imp 4451 89
= 646 0
imp 4453 206
= 249 653
imp 4455 89
all 4456
imp 4457 89
= 7 824
imp 4459 89
all 4460
imp 4461 89
* 653 5
+ 4463 1
= 4464 506
imp 4465 89
imp 4462 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4458 4471
imp 4472 89
imp 4454 4473
imp 4474 89
= 184 2563
imp 4476 89
all 4477
imp 4478 89
imp 4479 396
all 4480
all 4481
* 2953 5
s 4483
= 799 4484
imp 4485 89
all 4486
imp 4487 89
* 1 4484
+ 4489 127
= 17 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4488 4495
imp 4496 89
imp 4497 89
imp 4482 4498
imp 4499 89
imp 4500 89
imp 357 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
= 59 1816
imp 4510 89
all 4511
imp 4512 89
= 1 1614
imp 1162 4514
imp 4513 4515
all 4516
imp 4517 89
imp 4354 4518
imp 4519 89
+ 1816 1
= 4521 51
imp 4522 89
all 4523
imp 4524 89
imp 4525 1175
v n16
* 5 4527
s 4528
+ 4529 1
= 4530 382
imp 4531 89
all 4532
imp 4533 89
+ 387 4528
= 142 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4534 4540
imp 4541 89
imp 376 4542
imp 1656 4543
all 4544
all 4545
imp 4546 1676
imp 4547 89
imp 4548 89
imp 357 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 1307
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
= 342 1816
imp 4563 89
all 4564
imp 4565 89
* 1816 1
= 4567 5
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 1313 4572
imp 4566 4573
imp 4574 89
imp 4562 4575
imp 4576 89
imp 4577 89
imp 2103 4578
imp 4579 89
imp 4580 89
imp 4526 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4520 4586
imp 4520 89
imp 4588 298
imp 4589 89
imp 4587 4590
imp 4591 89
imp 4592 89
imp 4509 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4525 298
imp 1252 4543
all 4600
all 4601
imp 4602 1271
imp 4603 89
imp 4604 89
imp 357 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 1307
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 4575
imp 4619 89
imp 4620 89
imp 1291 4621
imp 4622 89
imp 4623 89
imp 4599 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4520 4629
imp 4588 299
imp 4631 89
imp 4630 4632
imp 4633 89
imp 4634 89
imp 1282 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 3699
imp 4598 4641
all 4642
all 4643
imp 4475 4644
imp 2553 4645
= 653 0
imp 4647 206
= 249 824
imp 4649 89
all 4650
imp 4651 89
= 7 857
imp 4653 89
all 4654
imp 4655 89
* 824 5
+ 4657 1
= 4658 17
imp 4659 89
imp 4656 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4652 4665
imp 4666 89
imp 4648 4667
imp 4668 89
= 59 2563
imp 4670 89
all 4671
imp 4672 89
= 1 1816
imp 1162 4674
imp 4673 4675
all 4676
imp 4677 89
imp 4566 4678
imp 4679 89
+ 2563 1
= 4681 51
imp 4682 89
all 4683
imp 4684 89
imp 4685 1175
v n17
* 5 4687
s 4688
+ 4689 1
= 4690 382
imp 4691 89
all 4692
imp 4693 89
+ 387 4688
= 142 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4694 4700
imp 4701 89
imp 376 4702
imp 1656 4703
all 4704
all 4705
imp 4706 1676
imp 4707 89
imp 4708 89
imp 357 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 1307
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
= 342 2563
imp 4723 89
all 4724
imp 4725 89
* 2563 1
= 4727 5
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 1313 4732
imp 4726 4733
imp 4734 89
imp 4722 4735
imp 4736 89
imp 4737 89
imp 2103 4738
imp 4739 89
imp 4740 89
imp 4686 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4680 4746
imp 4680 89
imp 4748 298
imp 4749 89
imp 4747 4750
imp 4751 89
imp 4752 89
imp 2094 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4685 298
imp 1252 4703
all 4760
all 4761
imp 4762 1271
imp 4763 89
imp 4764 89
imp 357 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 1307
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 4735
imp 4779 89
imp 4780 89
imp 1291 4781
imp 4782 89
imp 4783 89
imp 4759 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4680 4789
imp 4748 299
imp 4791 89
imp 4790 4792
imp 4793 89
imp 4794 89
imp 1282 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 3699
imp 4758 4801
all 4802
all 4803
imp 4669 4804
imp 4139 4805
all 4806
spec 3737 506 3915
spec 4807 127 4808
spec 4646 5 4809
mp 2833 4810 3915
mp 4452 4811 3915
spec 4431 17 4812
spec 4283 1 4813
mp 4128 4814 3915
mp 3912 4815 3915
refl 17
law 4817
subst 1283 17 13 4816 4818
+ 17 17
+ 4820 1
= 4821 142
imp 4822 89
all 4823
imp 4824 89
+ 5 17
s 4826
+ 4827 1
= 4828 4820
imp 4829 89
all 4830
imp 4831 89
+ 17 127
s 4833
+ 4834 1
+ 127 127
= 4835 4836
imp 4837 89
all 4838
imp 4839 89
+ 4836 1
= 4841 5
imp 4842 89
all 4843
imp 4844 89
= 4835 5
imp 4846 89
all 4847
imp 4848 89
imp 4845 4849
imp 4840 4850
+ 127 142
s 4852
+ 4853 1
= 4854 17
imp 4855 89
all 4856
imp 4857 89
= 4854 5
imp 4859 89
all 4860
imp 4861 89
imp 123 4862
imp 4858 4863
all 4864
+ 5 5
s 13
spec 140 4867 3915
spec 4865 4866 4868
spec 4851 127 4869
= 25 17
imp 4871 89
all 4872
imp 4873 89
= 4835 150
imp 4875 89
all 4876
imp 4877 89
imp 136 4878
imp 874 4879
s 2654
+ 4881 1
+ 142 5
= 4882 4883
imp 4884 89
all 4885
imp 4886 89
imp 123 4887
imp 4086 4888
all 4889
spec 3749 1 3915
spec 3748 5 4891
spec 4890 5 4892
spec 4880 5 4893
imp 1131 283
imp 4280 4895
imp 2053 4423
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 3822
all 4902
imp 2345 4903
spec 4904 5 3915
all 4443
imp 4906 89
= 184 4440
imp 4908 89
all 4909
imp 4910 89
* 653 127
= 799 4912
imp 4913 89
all 4914
imp 4915 89
+ 4912 1
= 4917 5
imp 4918 89
all 4919
imp 4920 89
imp 4921 4024
imp 4916 4922
= 696 17
imp 4924 89
all 4925
imp 4926 89
= 696 5
imp 4928 89
all 4929
imp 4930 89
imp 123 4931
imp 4927 4932
all 4933
spec 140 6 3915
spec 4934 2241 4935
spec 4923 127 4936
* 51 17
s 4938
+ 4939 1
= 4940 4440
imp 4941 89
all 4942
imp 4943 89
= 184 4939
imp 4945 89
all 4946
imp 4947 89
* 51 127
s 4949
= 799 4950
imp 4951 89
all 4952
imp 4953 89
+ 4950 1
= 4955 5
imp 4956 89
all 4957
imp 4958 89
imp 4959 4024
imp 4954 4960
spec 4934 344 4935
spec 4961 2241 4962
= 6 344
= 183 1
imp 4965 4024
spec 125 6 3915
spec 4966 344 4967
+ 51 5
= 1 4939
= 4939 1
+ 5 51
= 25 42
spec 15 5 3915
spec 4973 51 4974
+ 17 51
= 1 4976
= 4976 1
+ 5 0
s 4979
+ 17 0
s 4981
= 4982 208
add0 5
law 4984
refl 4980
law 4986
subst 4983 4979 5 4985 4987
addS 5 0
law 4989
subst 4978 4980 6 4988 4990
refl 4972
law 4992
subst 4977 4972 6 4991 4993
= 4939 208
spec 56 5 3915
refl 344
law 4997
subst 4995 343 5 4996 4998
subst 4971 6 4972 4994 4999
subst 4971 4972 4969 4975 5000
subst 4970 344 4969 5001 4998
subst 4965 4972 4969 4975 4994
subst 4965 4969 344 5002 5003
mp 4964 4968 5004
mp 4948 4963 5005
= 4441 4440
imp 5007 89
all 5008
imp 5009 89
= 4955 4912
imp 5011 89
all 5012
imp 5013 89
imp 4921 4959
imp 5014 5015
* 51 142
s 5017
+ 5018 1
= 5019 17
imp 5020 89
all 5021
imp 5022 89
= 5019 5
imp 5024 89
all 5025
imp 5026 89
imp 123 5027
imp 5023 5028
all 5029
spec 140 344 3915
spec 5030 2241 5031
spec 5016 2241 5032
= 4955 4463
imp 5034 89
all 5035
imp 5036 89
imp 136 5037
imp 304 5038
imp 2542 5039
= 4940 4657
imp 5041 89
all 5042
imp 5043 89
imp 123 5044
imp 331 5045
imp 3880 5046
all 5047
= 4940 163
imp 5049 89
all 5050
imp 5051 89
imp 123 5052
imp 331 5053
imp 1217 5054
all 5055
all 5056
spec 999 51 3915
spec 5057 506 5058
spec 5048 5 5059
spec 5040 5 5060
mp 1857 3915 3915
intro 5062
intro 5063
mp 2832 3915 5064
intro 5065
dne 5066
mp 1857 5061 5067
= 0 5
imp 5069 89
= 2 17
imp 5071 89
all 5072
imp 5073 89
= 0 1
imp 5075 89
imp 5076 253
imp 112 5077
spec 225 0 3915
spec 5078 5 5079
spec 112 5 3915
mp 5074 5080 5081
refl 0
law 5083
subst 206 0 5 3915 5084
mp 299 3915 5085
intro 5086
mp 5070 5082 5087
mp 331 5068 5088
spec 107 5 3915
mp 4874 5089 5090
mp 4944 5033 5091
= 2241 2241
= 4440 1
imp 5094 4921
spec 125 2241 3915
spec 5095 2241 5096
refl 2241
law 5098
mp 5093 5097 5099
mp 5010 5092 5100
mp 4944 5006 5101
mp 4911 4937 5102
all 4466
imp 5104 89
imp 4475 5105
= 284 646
imp 5107 89
imp 283 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 331 5113
imp 5114 89
imp 327 5115
imp 5116 89
all 5108
imp 5118 89
imp 5117 5119
all 5120
spec 3755 127 3915
spec 5121 506 5122
spec 5106 5 5123
mp 4452 5124 3915
mp 4907 5103 5125
mp 2393 3915 5126
intro 5127
refl 5
law 5129
subst 1163 5 0 3915 5130
= 0 127
imp 5132 89
= 2 142
imp 5134 89
all 5135
imp 5136 89
spec 5078 127 5079
spec 112 127 3915
mp 5137 5138 5139
subst 206 0 127 3915 5084
mp 1175 3915 5141
intro 5142
mp 5133 5140 5143
subst 2345 0 5 5131 5144
mp 2393 3915 5145
intro 5146
mp 1313 5128 5147
intro 5148
dne 5149
mp 2393 4905 5150
spec 4896 1 5151
mp 3912 5152 3915
mp 1313 5153 3915
mp 521 4894 5154
mp 4874 5155 5090
mp 4832 4870 5156
= 4821 4440
imp 5158 89
all 5159
imp 5160 89
= 4841 4912
imp 5162 89
all 5163
imp 5164 89
imp 4921 4845
imp 5165 5166
+ 142 142
+ 5168 1
= 5169 17
imp 5170 89
all 5171
imp 5172 89
= 5169 5
imp 5174 89
all 5175
imp 5176 89
imp 123 5177
imp 5173 5178
all 5179
spec 140 4866 3915
spec 5180 2241 5181
spec 5167 127 5182
* 341 17
+ 5184 1
= 5185 4440
imp 5186 89
all 5187
imp 5188 89
= 4821 5184
imp 5190 89
all 5191
imp 5192 89
* 341 127
= 4841 5194
imp 5195 89
all 5196
imp 5197 89
+ 5194 1
= 5199 5
imp 5200 89
all 5201
imp 5202 89
imp 5203 4845
imp 5198 5204
spec 5180 3417 5181
spec 5205 2241 5206
= 4866 3417
= 4820 1
imp 5209 4845
spec 125 4866 3915
spec 5210 3417 5211
= 1 5184
= 5184 1
+ 51 51
* 5215 5
* 5215 17
= 5217 1
+ 343 343
+ 4938 4938
= 5220 1
+ 5 343
+ 17 4938
= 5223 25
refl 5222
law 5225
subst 5224 343 5 4996 5226
+ 1 4938
= 5220 5228
refl 5219
law 5230
subst 5229 343 5 4996 5231
subst 5221 5222 4866 5227 5232
* 5215 1
+ 55 55
= 5234 5235
* 4969 1
+ 55 59
= 5237 5238
all 5239
spec 80 51 3915
spec 5240 51 5241
spec 5236 5 5242
subst 5218 5219 4866 5233 5243
= 5184 1729
= 1 5215
= 5215 1
+ 51 0
s 5248
= 5249 208
add0 51
law 5251
refl 5249
law 5253
subst 5250 5248 51 5252 5254
addS 51 0
law 5256
subst 5247 5249 341 5255 5257
refl 5215
law 5259
subst 5246 5215 341 5258 5260
refl 3417
law 5262
subst 5245 341 5215 5261 5263
subst 5214 5216 4866 5244 5264
subst 5213 3417 4866 5265 5263
mp 5208 5212 5266
mp 5193 5207 5267
= 5199 4912
imp 5269 89
all 5270
imp 5271 89
imp 4921 5203
imp 5272 5273
* 341 142
+ 5275 1
= 5276 17
imp 5277 89
all 5278
imp 5279 89
= 5276 5
imp 5281 89
all 5282
imp 5283 89
imp 123 5284
imp 5280 5285
all 5286
spec 140 3417 3915
spec 5287 2241 5288
spec 5274 2241 5289
= 5199 4463
imp 5291 89
all 5292
imp 5293 89
imp 136 5294
imp 2542 5295
= 5185 4657
imp 5297 89
all 5298
imp 5299 89
imp 123 5300
imp 3880 5301
all 5302
= 5185 163
imp 5304 89
all 5305
imp 5306 89
imp 123 5307
imp 1217 5308
all 5309
all 5310
spec 172 341 3915
spec 5311 506 5312
spec 5303 5 5313
spec 5296 5 5314
mp 1857 5315 5067
mp 4874 5316 5090
mp 5189 5290 5317
mp 5010 5318 5100
mp 5189 5268 5319
mp 5161 5183 5320
mp 4907 5321 5125
mp 4825 5157 5322
subst 2345 13 17 4819 5323
mp 4086 3915 5324
intro 5325
= 127 1
= 42 0
imp 2026 3907
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 2026 4275
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 206
spec 3815 506 3915
spec 5339 1 5340
imp 4144 1175
imp 1656 4167
all 5343
all 5344
imp 5345 1676
imp 5346 89
imp 5347 89
imp 357 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 1307
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 4215
imp 5362 89
imp 5363 89
imp 2103 5364
imp 5365 89
imp 5366 89
imp 5342 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 4139 5372
imp 4228 298
imp 5374 89
imp 5373 5375
imp 5376 89
imp 5377 89
imp 906 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
subst 5383 5 0 3915 3915
mp 5333 5341 5384
refl 1
law 5386
subst 3608 1 0 5385 5387
= 2 0
add0 0
law 5390
subst 5389 0 5 5131 5391
subst 5328 0 1 5388 5392
subst 5327 13 0 5393 4816
subst 1283 17 0 5394 4818
subst 2345 0 17 5395 5144
mp 4086 3915 5396
intro 5397
mp 1313 5326 5398
intro 5399
dne 5400
mp 4086 3915 5401
intro 5402
gen 5403
mp 4080 4082 5404
intro 5405
dne 5406
mp 874 3915 5407
intro 5408
gen 5409
mp 4062 4078 5410
intro 5411
dne 5412
intro 5413
intro 5414
gen 5415
intro 5416
imp 308 3914
spec 5418 1 3915
imp 136 201
imp 874 5420
spec 4027 5 4028
spec 5421 17 5422
mp 521 5423 3915
= 799 6
imp 5425 89
all 5426
imp 5427 89
imp 5428 136
spec 247 5 3915
spec 5429 17 5430
mp 720 5431 3915
mp 517 5424 5432
mp 283 5419 5433
intro 5434
gen 5435
mp 3997 5417 5436
intro 5437
gen 5438
intro 5439
gen 5440
mp 4006 4039 5441
mp 3979 4003 5442
intro 5443
gen 5444
mp 3827 3969 5445
intro 5446
imp 3776 298
imp 1305 3779
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 3785 1137
imp 1130 5454
imp 5455 89
imp 5453 5456
imp 5457 89
imp 5458 89
imp 5448 5459
imp 5460 89
imp 5461 89
imp 1290 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 1289 5467
imp 5468 1331
imp 5469 89
imp 1644 3779
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 3785 1652
imp 1613 5476
imp 5477 89
imp 5475 5478
imp 5479 89
imp 5480 89
imp 3777 5481
imp 5482 89
imp 5483 89
imp 1943 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 2101 5489
imp 5490 3042
imp 5491 89
imp 5492 206
spec 3807 17 3915
spec 5493 5 5494
= 696 344
imp 5496 89
all 5497
imp 5498 89
+ 349 142
= 17 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5499 5505
imp 5506 89
imp 5507 89
imp 399 5508
imp 5509 89
imp 5510 89
imp 357 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 2026 119
imp 5519 5520
all 5521
spec 2079 0 3915
spec 5522 1 5523
spec 5521 51 5524
mp 2026 5525 3915
mp 411 5526 3915
subst 2128 1 51 5527 3915
mp 5470 5495 5528
intro 5529
mp 1333 3915 3915
intro 5531
intro 5532
mp 3809 3915 5533
intro 5534
dne 5535
mp 1333 5530 5536
intro 5537
mp 2026 3915 3915
intro 5539
intro 5540
mp 3809 3915 5541
intro 5542
dne 5543
mp 2026 5538 5544
intro 5545
mp 3810 5546 3915
mp 299 3915 5547
intro 5548
gen 5549
mp 3812 3915 5550
intro 5551
dne 5552
intro 5553
gen 5554
gen 5555
mp 3816 5447 5556
intro 5557
mp 1240 3915 3915
intro 5559
intro 5560
mp 3804 3915 5561
intro 5562
dne 5563
mp 1239 5564 3915
mp 206 3915 5565
intro 5566
imp 1119 3779
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 5456
imp 5573 89
imp 5574 89
imp 3777 5575
imp 5576 89
imp 5577 89
imp 1069 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 206
spec 3801 5 3915
spec 5584 1 5585
mp 3803 3915 3915
intro 5587
intro 5588
mp 3804 3915 5589
intro 5590
dne 5591
mp 1169 5592 3915
mp 3799 5586 5593
mp 206 3915 5594
intro 5595
mp 1239 5567 5596
intro 5597
dne 5598
intro 5599
gen 5600
gen 5601
mp 3808 5558 5602
intro 5603
= 8 51
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 2490 89
spec 3058 1 3915
spec 3057 51 5611
spec 125 1 3915
spec 124 51 5613
spec 3767 1 3915
mp 2490 5615 3915
mp 1161 5614 5616
mp 5608 3915 5617
intro 5618
mp 5610 5612 5619
mp 3801 3915 5620
intro 5621
spec 3774 1 3915
spec 3773 51 5623
mp 5608 5624 3915
mp 3801 3915 5625
intro 5626
mp 5609 5622 5627
intro 5628
dne 5629
gen 5630
mp 3802 5604 5631
intro 5632
imp 1939 1713
imp 1914 1876
all 5635
imp 2793 1121
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 1131 2642
imp 2542 5642
imp 5643 89
imp 5641 5644
imp 5645 89
imp 5646 89
imp 300 5647
imp 5648 89
imp 5649 89
imp 2779 5650
imp 5651 89
imp 5652 2779
all 5653
all 5654
spec 1806 127 3915
spec 5655 17 5656
spec 5636 5 5657
spec 5634 1 5658
mp 1148 5659 3915
mp 1068 5660 3915
mp 299 3915 5661
intro 5662
gen 5663
mp 1150 3915 5664
intro 5665
dne 5666
intro 5667
gen 5668
intro 5669
gen 5670
gen 5671
mp 3775 5633 5672
intro 5673
spec 3765 1 3915
spec 3764 51 5675
mp 2490 5676 3915
spec 97 1 3915
mp 97 5677 5678
intro 5679
gen 5680
mp 3768 5674 5681
intro 5682
imp 443 2351
imp 136 5684
spec 229 5 3915
spec 5685 1 5686
imp 207 136
imp 1222 5688
spec 3068 5 3915
spec 5689 1 5690
mp 1389 5691 3915
mp 207 5692 3915
mp 123 5687 5693
spec 3068 1 3915
spec 3067 5 5695
mp 447 5696 3915
mp 1313 5697 3915
mp 219 5694 5698
mp 119 3915 5699
intro 5700
subst 119 0 5 5131 3915
intro 5702
= 48 17
imp 5704 89
all 5705
imp 5706 89
spec 3761 5 3915
subst 558 1 0 3915 3915
mp 5707 5708 5709
mp 299 5703 5710
subst 3608 1 5 5711 5387
mp 119 3915 5712
intro 5713
mp 207 5701 5714
intro 5715
dne 5716
mp 119 3915 5717
intro 5718
subst 3608 1 0 3915 5387
subst 2351 0 1 5720 3915
intro 5721
spec 3761 1 3915
subst 447 5 0 3915 3915
mp 3760 5723 5724
mp 206 5722 5725
mp 119 3915 5726
intro 5727
mp 1313 5719 5728
intro 5729
dne 5730
intro 5731
intro 5732
gen 5733
gen 5734
mp 3766 5683 5735
intro 5736
spec 49 1 3915
* 0 5
= 1 5739
refl 48
law 5741
subst 5740 48 5 3915 5742
subst 2351 48 0 5738 5743
mp 299 3915 5744
intro 5745
gen 5746
mp 3759 3915 5747
intro 5748
dne 5749
intro 5750
gen 5751
mp 3762 5737 5752
intro 5753
imp 1357 89
all 5755
imp 299 2095
= 1364 506
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 521 5762
imp 5763 89
imp 331 5764
imp 5765 89
imp 5757 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
spec 1379 17 3915
spec 5771 5 5772
all 312
imp 5774 89
spec 312 1 3915
+ 2336 1
= 5777 506
imp 5778 89
imp 2345 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 501 5784
imp 5785 89
imp 1714 5786
imp 5787 89
imp 1175 2095
+ 1132 5
= 5790 506
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 308 5795
imp 5796 89
imp 501 5797
imp 5798 89
imp 5789 5799
imp 5800 89
imp 5801 311
imp 5788 5802
* 506 17
+ 5804 1
= 5805 646
imp 5806 89
imp 4048 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 4044 5812
imp 5813 89
imp 1877 5814
imp 5815 89
imp 1814 2899
+ 1647 5
= 5818 646
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 2345 5823
imp 5824 89
imp 4044 5825
imp 5826 89
imp 5817 5827
imp 5828 89
imp 5829 2347
imp 5816 5830
all 5831
= 310 653
imp 5833 89
imp 308 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 304 5839
imp 5840 89
imp 300 5841
imp 5842 89
imp 298 2827
= 1346 653
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 283 5849
imp 5850 89
imp 304 5851
imp 5852 89
imp 5844 5853
imp 5854 89
imp 5855 5107
imp 5843 5856
all 5857
all 5858
spec 2374 127 3915
spec 5859 17 5860
spec 5832 5 5861
spec 5803 1 5862
mp 321 5863 3915
mp 1357 5864 3915
mp 285 5776 5865
intro 5866
mp 5775 3915 5867
intro 5868
gen 5869
mp 5756 5773 5870
intro 5871
dne 5872
intro 5873
gen 5874
gen 5875
gen 5876
mp 3756 5754 5877
intro 5878
+ 695 17
+ 5880 1
= 5881 150
imp 5882 89
all 5883
imp 5884 89
= 3740 5880
imp 5886 89
all 5887
imp 5888 89
+ 506 127
s 5890
+ 5891 1
+ 697 127
= 5892 5893
imp 5894 89
all 5895
imp 5896 89
+ 5893 1
= 5898 5
imp 5899 89
all 5900
imp 5901 89
= 5892 5
imp 5903 89
all 5904
imp 5905 89
imp 5902 5906
imp 5897 5907
+ 1533 1
= 5909 17
imp 5910 89
all 5911
imp 5912 89
= 5909 5
imp 5914 89
all 5915
imp 5916 89
imp 123 5917
imp 5913 5918
all 5919
+ 261 5
s 150
spec 140 5922 3915
spec 5920 5921 5923
spec 5908 25 5924
= 5922 5921
= 3739 1
imp 5927 5906
spec 125 5922 3915
spec 5928 5921 5929
= 1 5880
s 143
= 696 5932
spec 11 127 3915
spec 5933 5 5934
refl 5921
law 5936
subst 5931 5921 5922 5935 5937
mp 5926 5930 5938
mp 5889 5925 5939
= 3330 142
imp 5941 89
all 5942
imp 5943 89
= 5898 4883
imp 5945 89
all 5946
imp 5947 89
imp 136 5948
imp 5944 5949
+ 907 1
= 5951 506
imp 5952 89
all 5953
imp 5954 89
+ 907 17
+ 5956 1
= 5957 613
imp 5958 89
all 5959
imp 5960 89
imp 123 5961
imp 5955 5962
all 5963
+ 1660 1
= 5965 127
imp 5966 89
all 5967
imp 5968 89
+ 1660 17
+ 5970 1
= 5971 150
imp 5972 89
all 5973
imp 5974 89
imp 123 5975
imp 5969 5976
all 5977
all 5978
spec 159 261 3915
spec 5979 17 5980
spec 5964 5 5981
spec 5950 1 5982
mp 987 5983 3915
mp 123 5984 3915
mp 5885 5940 5985
intro 5986
intro 5987
gen 5988
gen 5989
gen 5990
gen 5991
mp 3750 5879 5992
intro 5993
imp 2554 2095
+ 1859 5
= 5996 506
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 4048 6001
imp 6002 89
imp 4435 6003
imp 6004 89
imp 5995 6005
imp 6006 89
imp 6007 89
all 6008
imp 299 2899
= 1364 646
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 521 6015
imp 6016 89
imp 331 6017
imp 6018 89
imp 6010 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
spec 1379 127 3915
spec 6024 142 6025
+ 5 127
= 17 6027
* 2563 1614
= 184 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 396
all 6034
all 6035
* 1614 824
s 6037
* 6038 5
s 6039
= 799 6040
imp 6041 89
all 6042
imp 6043 89
* 1 6040
+ 6045 127
= 17 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6044 6051
imp 6052 89
imp 6053 89
imp 6036 6054
imp 6055 89
imp 6056 89
imp 357 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 4275
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
* 3841 1816
= 184 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 396
all 6078
all 6079
* 1816 857
s 6081
* 6082 5
s 6083
= 799 6084
imp 6085 89
all 6086
imp 6087 89
* 1 6084
+ 6089 127
= 17 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6088 6095
imp 6096 89
imp 6097 89
imp 6080 6098
imp 6099 89
imp 6100 89
imp 357 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 1334
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
spec 1343 1529 3915
spec 6117 506 6118
+ 17 142
= 127 6120
= 142 1
imp 4144 1814
imp 2867 4167
all 6124
all 6125
imp 6126 2887
imp 6127 89
imp 6128 89
imp 357 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 1307
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 4215
imp 6143 89
imp 6144 89
imp 2907 6145
imp 6146 89
imp 6147 89
imp 6123 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 4139 6153
imp 4228 1175
imp 6155 89
imp 6154 6156
imp 6157 89
imp 6158 89
imp 2898 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6109 4381
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 4297 4423
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
+ 1 506
= 5 6175
imp 6174 6176
imp 6169 6177
* 4151 2563
= 184 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 396
all 6184
all 6185
s 6029
* 6187 5
s 6188
= 799 6189
imp 6190 89
all 6191
imp 6192 89
* 1 6189
+ 6194 127
= 17 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6193 6200
imp 6201 89
imp 6202 89
imp 6186 6203
imp 6204 89
imp 6205 89
imp 357 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 4593
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 4509 4635
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
+ 1 646
= 5 6225
imp 6224 6226
imp 6219 6227
all 6228
* 4315 824
= 184 6230
imp 6231 89
all 6232
imp 6233 89
imp 6234 396
all 6235
all 6236
* 3841 646
s 6238
* 6239 5
s 6240
= 799 6241
imp 6242 89
all 6243
imp 6244 89
* 1 6241
+ 6246 127
= 17 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 6245 6252
imp 6253 89
imp 6254 89
imp 6237 6255
imp 6256 89
imp 6257 89
imp 357 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 4753
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 4801
all 6272
all 6273
spec 3705 646 3915
mp 2553 6275 3915
spec 6274 142 6276
spec 6229 1 6277
spec 6178 17 6278
mp 6070 6279 3915
mp 6164 6280 3915
+ 6029 653
= 184 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 396
all 6287
all 6288
+ 6037 506
s 6290
* 6291 5
s 6292
= 799 6293
imp 6294 89
all 6295
imp 6296 89
* 1 6293
+ 6298 127
= 17 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6297 6304
imp 6305 89
imp 6306 89
imp 6289 6307
imp 6308 89
imp 6309 89
imp 357 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 4233
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
+ 6073 824
= 184 6324
imp 6325 89
all 6326
imp 6327 89
imp 6328 396
all 6329
all 6330
+ 6081 646
s 6332
* 6333 5
s 6334
= 799 6335
imp 6336 89
all 6337
imp 6338 89
* 1 6335
+ 6340 127
= 17 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6339 6346
imp 6347 89
imp 6348 89
imp 6331 6349
imp 6350 89
imp 6351 89
imp 357 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 4313 4453
imp 299 4453
imp 4479 4331
all 6363
all 6364
imp 6365 4498
imp 6366 89
imp 6367 89
imp 357 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 1307
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 4363
imp 6382 89
imp 6383 89
imp 6362 6384
imp 6385 89
imp 6386 89
imp 6361 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 4308 6392
imp 4376 2554
imp 6394 89
imp 6393 6395
imp 6396 89
imp 6397 89
imp 6360 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6109 4423
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 6122
imp 6403 6409
+ 6179 857
= 184 6411
imp 6412 89
all 6413
imp 6414 89
imp 6415 396
all 6416
all 6417
s 6282
* 6419 5
s 6420
= 799 6421
imp 6422 89
all 6423
imp 6424 89
* 1 6421
+ 6426 127
= 17 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 6425 6432
imp 6433 89
imp 6434 89
imp 6418 6435
imp 6436 89
imp 6437 89
imp 357 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 4593
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6214 4635
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 119
imp 6451 6457
all 6458
* 4315 3841
+ 6460 824
= 184 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 396
all 6466
all 6467
+ 6073 646
s 6469
* 6470 5
s 6471
= 799 6472
imp 6473 89
all 6474
imp 6475 89
* 1 6472
+ 6477 127
= 17 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6476 6483
imp 6484 89
imp 6485 89
imp 6468 6486
imp 6487 89
imp 6488 89
imp 357 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 4753
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
= 184 6460
imp 6503 89
all 6504
imp 6505 89
imp 6506 396
all 6507
all 6508
s 6073
* 6510 5
s 6511
= 799 6512
imp 6513 89
all 6514
imp 6515 89
* 1 6512
+ 6517 127
= 17 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6516 6523
imp 6524 89
imp 6525 89
imp 6509 6526
imp 6527 89
imp 6528 89
imp 357 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 4795
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 119
imp 6502 6543
all 6544
all 6545
imp 4462 6546
* 4527 857
+ 6548 824
= 184 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 396
all 6554
all 6555
* 4151 653
+ 6557 646
s 6558
* 6559 5
s 6560
= 799 6561
imp 6562 89
all 6563
imp 6564 89
* 1 6561
+ 6566 127
= 17 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6565 6572
imp 6573 89
imp 6574 89
imp 6556 6575
imp 6576 89
imp 6577 89
imp 357 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
= 59 3841
imp 6587 89
all 6588
imp 6589 89
= 1 2563
imp 1162 6591
imp 6590 6592
all 6593
imp 6594 89
imp 4726 6595
imp 6596 89
+ 3841 1
= 6598 51
imp 6599 89
all 6600
imp 6601 89
imp 6602 1175
v n18
* 5 6604
s 6605
+ 6606 1
= 6607 382
imp 6608 89
all 6609
imp 6610 89
+ 387 6605
= 142 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 6611 6617
imp 6618 89
imp 376 6619
imp 1656 6620
all 6621
all 6622
imp 6623 1676
imp 6624 89
imp 6625 89
imp 357 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 1307
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
= 342 3841
imp 6640 89
all 6641
imp 6642 89
* 3841 1
= 6644 5
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 1313 6649
imp 6643 6650
imp 6651 89
imp 6639 6652
imp 6653 89
imp 6654 89
imp 2103 6655
imp 6656 89
imp 6657 89
imp 6603 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6597 6663
imp 6597 89
imp 6665 298
imp 6666 89
imp 6664 6667
imp 6668 89
imp 6669 89
imp 6586 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
= 184 6548
imp 6676 89
all 6677
imp 6678 89
imp 6679 396
all 6680
all 6681
s 6557
* 6683 5
s 6684
= 799 6685
imp 6686 89
all 6687
imp 6688 89
* 1 6685
+ 6690 127
= 17 6691
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
imp 6689 6696
imp 6697 89
imp 6698 89
imp 6682 6699
imp 6700 89
imp 6701 89
imp 357 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6602 298
imp 1252 6620
all 6712
all 6713
imp 6714 1271
imp 6715 89
imp 6716 89
imp 357 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 1307
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 6652
imp 6731 89
imp 6732 89
imp 1291 6733
imp 6734 89
imp 6735 89
imp 6711 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6597 6741
imp 6665 299
imp 6743 89
imp 6742 6744
imp 6745 89
imp 6746 89
imp 6710 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 119
imp 6675 6753
all 6754
all 6755
imp 4656 6756
all 6757
spec 3238 646 3915
spec 6758 142 6759
spec 6547 5 6760
+ 2601 17
= 6762 646
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 1073 6767
= 5 506
imp 4453 6769
imp 6768 89
imp 4458 6771
imp 6772 89
imp 6770 6773
mp 6772 3915 3915
intro 6775
intro 6776
mp 6774 3915 6777
intro 6778
dne 6779
= 249 341
imp 6781 89
all 6782
imp 6783 89
imp 3607 253
imp 6784 6785
imp 123 253
imp 331 6787
all 6788
spec 140 51 3915
spec 6789 341 6790
spec 6786 646 6791
spec 117 51 3915
mp 6784 6792 6793
mp 2542 3915 3915
intro 6795
intro 6796
mp 2552 3915 6797
intro 6798
dne 6799
mp 2542 6794 6800
mp 4458 6780 6801
mp 1073 3915 3915
intro 6803
intro 6804
mp 6768 6802 6805
intro 6806
dne 6807
mp 1073 6761 6808
spec 6459 127 6809
spec 6410 1 6810
imp 906 6398
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
* 646 142
+ 6817 5
* 653 506
+ 6819 17
= 1 6820
imp 6774 89
imp 4453 1814
+ 6819 1
= 6824 646
imp 6825 89
imp 4462 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 4458 6831
imp 6832 89
imp 6823 6833
imp 6834 89
imp 4647 2554
* 824 646
+ 6837 1
= 6838 653
imp 6839 89
imp 4656 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 4652 6845
imp 6846 89
imp 6836 6847
imp 6848 89
imp 4647 2827
+ 3881 5
= 6851 653
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 4462 6856
imp 6857 89
imp 4652 6858
imp 6859 89
imp 6850 6860
imp 6861 89
imp 6862 6825
imp 6849 6863
= 824 0
imp 6865 299
= 249 857
imp 6867 89
all 6868
imp 6869 89
= 7 1614
imp 6871 89
all 6872
imp 6873 89
* 857 17
+ 6875 1
= 6876 824
imp 6877 89
imp 6874 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6870 6883
imp 6884 89
imp 6866 6885
imp 6886 89
imp 6865 2547
+ 4207 5
= 6889 824
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 4656 6894
imp 6895 89
imp 6870 6896
imp 6897 89
imp 6888 6898
imp 6899 89
= 4658 653
imp 6900 6901
imp 6887 6902
all 6903
= 310 857
imp 6905 89
imp 308 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 304 6911
imp 6912 89
imp 300 6913
imp 6914 89
imp 298 4133
= 1346 857
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 283 6921
imp 6922 89
imp 304 6923
imp 6924 89
imp 6916 6925
imp 6926 89
= 284 824
imp 6927 6928
imp 6915 6929
all 6930
all 6931
spec 2374 506 3915
spec 6932 646 6933
spec 6904 142 6934
spec 6864 5 6935
mp 6835 6936 3915
mp 6822 6937 3915
refl 6818
law 6939
subst 6821 6818 506 6938 6940
subst 6816 506 6818 6941 3915
mp 6323 6811 6942
mp 6070 6943 3915
subst 6122 1 6120 6281 6944
mp 6121 3915 6945
intro 6946
gen 6947
mp 6072 6119 6948
intro 6949
dne 6950
mp 6028 3915 6951
intro 6952
gen 6953
mp 6009 6026 6954
intro 6955
dne 6956
intro 6957
intro 6958
gen 6959
gen 6960
intro 6961
intro 6962
gen 6963
gen 6964
gen 6965
mp 3738 5994 6966
intro 6967
* 857 2871
= 184 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 396
all 6974
all 6975
* 653 907
s 6977
* 6978 5
s 6979
= 799 6980
imp 6981 89
all 6982
imp 6983 89
* 1 6980
+ 6985 127
= 17 6986
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 6984 6991
imp 6992 89
imp 6993 89
imp 6976 6994
imp 6995 89
imp 6996 89
imp 357 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 3010
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
= 184 2871
imp 7011 89
all 7012
imp 7013 89
imp 7014 396
all 7015
all 7016
s 907
* 7018 5
s 7019
= 799 7020
imp 7021 89
all 7022
imp 7023 89
* 1 7020
+ 7025 127
= 17 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 7024 7031
imp 7032 89
imp 7033 89
imp 7017 7034
imp 7035 89
imp 7036 89
imp 357 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 3693
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
+ 1 183
= 5 7051
imp 7050 7052
imp 7010 7053
all 7054
all 7055
imp 3703 7056
all 7057
* 824 0
= 184 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 396
all 7064
all 7065
* 646 0
s 7067
* 7068 5
s 7069
= 799 7070
imp 7071 89
all 7072
imp 7073 89
* 1 7070
+ 7075 127
= 17 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7074 7081
imp 7082 89
imp 7083 89
imp 7066 7084
imp 7085 89
imp 7086 89
imp 357 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 2129
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 2026 2156
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
+ 1 0
= 5 7106
imp 7105 7107
imp 7100 7108
all 7109
all 7110
ind 3703
= 1 4979
add0 1
law 7114
refl 7106
law 7116
subst 7113 7106 1 7115 7117
imp 2026 2129
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 2026 2947
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 2026 3693
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 2351
imp 7128 7134
imp 2026 3166
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 2026 3226
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 119
imp 7140 7146
all 7147
imp 7105 119
imp 7123 7149
all 7150
all 7151
spec 2166 0 3915
spec 7152 17 7153
spec 7148 5 7154
spec 7135 1 7155
imp 906 2947
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
* 17 0
mul0 17
law 7163
subst 7161 7162 0 7164 3915
mp 7123 7156 7165
mp 7105 7166 3915
subst 2351 1 7106 7118 7167
intro 7168
intro 7169
gen 7170
gen 7171
mp 7111 7112 7172
imp 3231 89
all 7174
* 1816 1614
= 184 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 396
all 7181
all 7182
s 3615
* 7184 5
s 7185
= 799 7186
imp 7187 89
all 7188
imp 7189 89
* 1 7186
+ 7191 127
= 17 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7190 7197
imp 7198 89
imp 7199 89
imp 7183 7200
imp 7201 89
imp 7202 89
imp 357 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 1334
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
spec 1343 309 3915
spec 7219 127 7220
+ 5 261
= 17 7222
imp 2898 3907
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 4297 1334
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
spec 1343 127 3915
spec 7238 142 7239
+ 17 695
= 127 7241
imp 3839 299
= 907 0
imp 7244 299
imp 1073 3857
all 7246
all 7247
imp 7248 1108
imp 7249 89
imp 7250 89
imp 357 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
= 64 1660
imp 7260 89
imp 7259 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7244 89
imp 7267 3886
imp 3880 7268
imp 7269 89
imp 7266 7270
imp 7271 89
imp 7272 89
imp 7245 7273
imp 7274 89
imp 7275 89
imp 7243 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 2553 7281
imp 3902 206
imp 7283 89
imp 7282 7284
imp 7285 89
imp 7286 89
all 7287
= 1660 0
imp 7289 299
= 64 2871
imp 7291 89
imp 1206 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7289 89
imp 7298 1223
imp 1217 7299
imp 7300 89
imp 7297 7301
imp 7302 89
imp 7303 89
imp 7290 7304
imp 7305 89
imp 7306 89
imp 1174 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 1169 7312
imp 7313 1241
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
spec 1247 695 3915
spec 7318 506 7319
+ 127 697
= 142 7321
= 506 1
+ 25 51
+ 13 51
+ 142 907
= 7325 7326
+ 5 506
imp 4297 5378
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
* 2563 1816
= 184 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 396
all 7339
all 7340
s 3105
* 7342 5
s 7343
= 799 7344
imp 7345 89
all 7346
imp 7347 89
* 1 7344
+ 7349 127
= 17 7350
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 7348 7355
imp 7356 89
imp 7357 89
imp 7341 7358
imp 7359 89
imp 7360 89
imp 357 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 6159
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
* 3841 2563
= 184 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 396
all 7380
all 7381
s 7176
* 7383 5
s 7384
= 799 7385
imp 7386 89
all 7387
imp 7388 89
* 1 7385
+ 7390 127
= 17 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 7389 7396
imp 7397 89
imp 7398 89
imp 7382 7399
imp 7400 89
imp 7401 89
imp 357 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 4313 2554
imp 4150 4331
all 7412
all 7413
imp 7414 4186
imp 7415 89
imp 7416 89
imp 357 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7425 1307
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 4363
imp 7431 89
imp 7432 89
imp 4146 7433
imp 7434 89
imp 7435 89
imp 7411 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 4308 7441
imp 4376 1814
imp 7443 89
imp 7442 7444
imp 7445 89
imp 7446 89
imp 7410 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 4509 4423
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
= 127 6225
imp 7457 7458
imp 7452 7459
* 4151 3841
= 184 7461
imp 7462 89
all 7463
imp 7464 89
imp 7465 396
all 7466
all 7467
s 7334
* 7469 5
s 7470
= 799 7471
imp 7472 89
all 7473
imp 7474 89
* 1 7471
+ 7476 127
= 17 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7475 7482
imp 7483 89
imp 7484 89
imp 7468 7485
imp 7486 89
imp 7487 89
imp 357 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 4593
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
= 184 3841
imp 7502 89
all 7503
imp 7504 89
imp 7505 396
all 7506
all 7507
s 1816
* 7509 5
s 7510
= 799 7511
imp 7512 89
all 7513
imp 7514 89
* 1 7511
+ 7516 127
= 17 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7515 7522
imp 7523 89
imp 7524 89
imp 7508 7525
imp 7526 89
imp 7527 89
imp 357 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 4635
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
+ 1 653
= 5 7542
imp 7541 7543
imp 7501 7544
all 7545
spec 7546 17 3915
spec 7460 5 7547
mp 7374 7548 3915
mp 7333 7549 3915
subst 1283 17 7328 7550 4818
+ 17 646
+ 7552 5
+ 7553 51
+ 1 907
= 7554 7555
= 184 7509
imp 7557 89
all 7558
imp 7559 89
imp 7560 396
all 7561
all 7562
s 3479
* 7564 5
s 7565
= 799 7566
imp 7567 89
all 7568
imp 7569 89
* 1 7566
+ 7571 127
= 17 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7570 7577
imp 7578 89
imp 7579 89
imp 7563 7580
imp 7581 89
imp 7582 89
imp 357 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7591 4233
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 4313 1814
imp 2867 4331
all 7598
all 7599
imp 7600 2887
imp 7601 89
imp 7602 89
imp 357 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 1307
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 4363
imp 7617 89
imp 7618 89
imp 2907 7619
imp 7620 89
imp 7621 89
imp 7597 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 4308 7627
imp 4376 1175
imp 7629 89
imp 7628 7630
imp 7631 89
imp 7632 89
imp 4509 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
s 2563
= 184 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 396
all 7644
all 7645
s 2953
* 7647 5
s 7648
= 799 7649
imp 7650 89
all 7651
imp 7652 89
* 1 7649
+ 7654 127
= 17 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7653 7660
imp 7661 89
imp 7662 89
imp 7646 7663
imp 7664 89
imp 7665 89
imp 357 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 6398
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 4144 299
imp 1073 4167
all 7681
all 7682
imp 7683 1108
imp 7684 89
imp 7685 89
imp 357 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 7292
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7298 4212
imp 4206 7700
imp 7701 89
imp 7699 7702
imp 7703 89
imp 7704 89
imp 7290 7705
imp 7706 89
imp 7707 89
imp 7680 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 4139 7713
imp 4228 206
imp 7715 89
imp 7714 7716
imp 7717 89
= 142 25
imp 7718 7719
imp 7679 7720
imp 7638 7721
imp 4525 2554
imp 4150 4543
all 7724
all 7725
imp 7726 4186
imp 7727 89
imp 7728 89
imp 357 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 1307
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 4575
imp 7743 89
imp 7744 89
imp 4146 7745
imp 7746 89
imp 7747 89
imp 7723 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 4520 7753
imp 4588 1814
imp 7755 89
imp 7754 7756
imp 7757 89
imp 7758 89
imp 7536 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
s 3841
= 184 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 396
all 7770
all 7771
s 7509
* 7773 5
s 7774
= 799 7775
imp 7776 89
all 7777
imp 7778 89
* 1 7775
+ 7780 127
= 17 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7779 7786
imp 7787 89
imp 7788 89
imp 7772 7789
imp 7790 89
imp 7791 89
imp 357 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 4593
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 4313 299
= 2871 0
imp 7807 299
imp 1073 4331
all 7809
all 7810
imp 7811 1108
imp 7812 89
imp 7813 89
imp 357 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
= 64 3479
imp 7823 89
imp 7822 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7807 89
imp 7830 4360
imp 4354 7831
imp 7832 89
imp 7829 7833
imp 7834 89
imp 7835 89
imp 7808 7836
imp 7837 89
imp 7838 89
imp 7806 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 4308 7844
imp 4376 206
imp 7846 89
imp 7845 7847
imp 7848 89
= 5 128
imp 7849 7850
imp 7805 7851
imp 7764 7852
all 7853
= 184 4151
imp 7855 89
all 7856
imp 7857 89
imp 7858 396
all 7859
all 7860
* 7639 5
s 7862
= 799 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 127
= 17 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
imp 7876 89
imp 7861 7877
imp 7878 89
imp 7879 89
imp 357 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 4685 1814
imp 2867 4703
all 7890
all 7891
imp 7892 2887
imp 7893 89
imp 7894 89
imp 357 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 1307
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 4735
imp 7909 89
imp 7910 89
imp 2907 7911
imp 7912 89
imp 7913 89
imp 7889 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 4680 7919
imp 4748 1175
imp 7921 89
imp 7920 7922
imp 7923 89
imp 7924 89
imp 7888 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
s 4151
= 184 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 396
all 7936
all 7937
s 7639
* 7939 5
s 7940
= 799 7941
imp 7942 89
all 7943
imp 7944 89
* 1 7941
+ 7946 127
= 17 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7945 7952
imp 7953 89
imp 7954 89
imp 7938 7955
imp 7956 89
imp 7957 89
imp 357 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 4753
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 4525 299
= 3479 0
imp 7973 299
imp 1073 4543
all 7975
all 7976
imp 7977 1108
imp 7978 89
imp 7979 89
imp 357 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
= 64 2953
imp 7989 89
imp 7988 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7973 89
imp 7996 4572
imp 4566 7997
imp 7998 89
imp 7995 7999
imp 8000 89
imp 8001 89
imp 7974 8002
imp 8003 89
imp 8004 89
imp 7972 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 4520 8010
imp 4588 206
imp 8012 89
imp 8011 8013
imp 8014 89
imp 8015 3045
imp 7971 8016
imp 7930 8017
all 8018
all 8019
= 184 4315
imp 8021 89
all 8022
imp 8023 89
imp 8024 396
all 8025
all 8026
* 7765 5
s 8028
= 799 8029
imp 8030 89
all 8031
imp 8032 89
* 1 8029
+ 8034 127
= 17 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8033 8040
imp 8041 89
imp 8042 89
imp 8027 8043
imp 8044 89
imp 8045 89
imp 357 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 2947
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
s 4315
= 184 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 396
all 8065
all 8066
s 7765
* 8068 5
s 8069
= 799 8070
imp 8071 89
all 8072
imp 8073 89
* 1 8070
+ 8075 127
= 17 8076
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
imp 8074 8081
imp 8082 89
imp 8083 89
imp 8067 8084
imp 8085 89
imp 8086 89
imp 357 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 3010
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
= 2953 0
imp 8101 299
= 64 7509
imp 8103 89
imp 1644 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8101 89
imp 8110 1652
imp 1613 8111
imp 8112 89
imp 8109 8113
imp 8114 89
imp 8115 89
imp 8102 8116
imp 8117 89
imp 8118 89
imp 1943 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 2101 8124
imp 8125 3042
imp 8126 89
imp 8127 3045
imp 8100 8128
imp 8059 8129
all 8130
all 8131
all 8132
spec 3052 506 3915
spec 8133 646 8134
spec 8020 5 8135
spec 7854 127 8136
spec 7722 1 8137
mp 7333 8138 3915
mp 7596 8139 3915
mp 7286 8140 3915
refl 127
law 8142
subst 2095 127 8 8141 8143
= 7554 1
+ 1 7328
+ 51 8146
+ 8 697
+ 18 907
= 1 8149
= 8149 1
+ 51 506
+ 13 8152
+ 51 646
+ 4826 8154
= 8155 1
+ 51 7328
+ 1 8157
+ 5 249
+ 51 8
= 8159 8160
spec 34 1 3915
spec 33 51 8162
spec 8161 7328 8163
+ 5 8152
+ 1 8165
+ 17 8154
+ 5 8167
= 8168 8
+ 17 249
+ 51 25
= 8170 8171
+ 127 8
+ 5 128
= 8173 8174
all 8175
spec 34 5 3915
spec 8176 51 8177
spec 8172 506 8178
refl 8166
law 8180
subst 8169 8165 8157 8179 8181
+ 4826 1
= 8183 31
spec 23 1 3915
spec 22 5 8185
spec 8184 8152 8186
subst 8156 8166 8158 8182 8187
subst 8156 8158 8147 8164 8188
+ 13 697
+ 4826 907
= 8191 8183
= 907 1
+ 506 51
= 1808 6225
spec 15 506 3915
spec 8195 51 8196
+ 646 51
= 1 8198
= 8198 1
+ 506 0
s 8201
+ 646 0
s 8203
= 8204 208
add0 506
law 8206
refl 8202
law 8208
subst 8205 8201 506 8207 8209
addS 506 0
law 8211
subst 8200 8202 697 8210 8212
refl 8194
law 8214
subst 8199 8194 697 8213 8215
subst 8193 8194 8152 8197 8216
refl 8190
law 8218
subst 8192 697 8152 8217 8219
= 8149 7555
spec 4973 1 4974
refl 8148
law 8223
subst 8221 8 13 8222 8224
subst 8151 8190 8153 8220 8225
subst 8151 8153 8147 8189 8226
subst 8150 8148 8147 8227 8224
+ 8146 51
+ 5 7552
+ 8230 51
= 8231 1
+ 7328 51
+ 1 8233
+ 7552 51
+ 5 8235
= 8236 8
= 8235 1
+ 5 8194
+ 17 8198
= 8240 25
refl 8239
law 8242
subst 8241 8194 8152 8197 8243
+ 7552 1
+ 17 1808
= 8245 8246
= 174 8173
all 8248
spec 23 5 3915
spec 8249 506 8250
spec 8247 51 8251
subst 8238 8239 8165 8244 8252
subst 8238 8165 8157 8179 8253
refl 8234
law 8255
subst 8237 8233 8157 8254 8256
+ 8230 1
+ 5 8245
= 8258 8259
spec 22 7328 8185
spec 8260 51 8261
subst 8232 8234 8158 8257 8262
subst 8232 8158 8147 8164 8263
= 7554 3469
+ 7328 1
= 7553 1
+ 5 6175
spec 8176 1 8177
spec 32 506 8269
+ 5 1708
+ 646 5
+ 17 8272
= 8273 25
spec 8195 1 8196
refl 8271
law 8276
subst 8274 1708 6175 8275 8277
spec 8247 1 8251
subst 8267 8271 8268 8278 8279
subst 8267 8268 8146 8270 8280
+ 8266 51
refl 8282
law 8283
subst 8265 8266 8146 8281 8284
subst 8145 8229 8147 8264 8285
subst 8145 8147 8148 8228 8286
subst 7556 8 127 8144 8287
subst 7327 7328 17 7551 8288
* 2563 7509
= 184 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 396
all 8295
all 8296
s 3480
* 8298 5
s 8299
= 799 8300
imp 8301 89
all 8302
imp 8303 89
* 1 8300
+ 8305 127
= 17 8306
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 8304 8311
imp 8312 89
imp 8313 89
imp 8297 8314
imp 8315 89
imp 8316 89
imp 357 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 4144 4453
imp 4479 4167
all 8327
all 8328
imp 8329 4498
imp 8330 89
imp 8331 89
imp 357 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 1307
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 4215
imp 8346 89
imp 8347 89
imp 6362 8348
imp 8349 89
imp 8350 89
imp 8326 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 4139 8356
imp 4228 2554
imp 8358 89
imp 8357 8359
imp 8360 89
imp 8361 89
imp 8325 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
* 3841 7639
= 184 8368
imp 8369 89
all 8370
imp 8371 89
imp 8372 396
all 8373
all 8374
* 1816 2953
s 8376
* 8377 5
s 8378
= 799 8379
imp 8380 89
all 8381
imp 8382 89
* 1 8379
+ 8384 127
= 17 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8383 8390
imp 8391 89
imp 8392 89
imp 8375 8393
imp 8394 89
imp 8395 89
imp 357 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 4313 4647
imp 299 4647
imp 7505 4331
all 8407
all 8408
imp 8409 7525
imp 8410 89
imp 8411 89
imp 357 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8420 1307
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 4363
imp 8426 89
imp 8427 89
imp 8406 8428
imp 8429 89
imp 8430 89
imp 8405 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 4308 8436
imp 4376 4453
imp 8438 89
imp 8437 8439
imp 8440 89
imp 8441 89
imp 8404 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
+ 128 51
= 506 8448
imp 7718 8449
imp 7452 8450
imp 8447 8451
* 4151 7765
= 184 8453
imp 8454 89
all 8455
imp 8456 89
imp 8457 396
all 8458
all 8459
s 8290
* 8461 5
s 8462
= 799 8463
imp 8464 89
all 8465
imp 8466 89
* 1 8463
+ 8468 127
= 17 8469
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 8467 8474
imp 8475 89
imp 8476 89
imp 8460 8477
imp 8478 89
imp 8479 89
imp 357 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 4525 6865
imp 299 6865
imp 7858 4543
all 8491
all 8492
imp 8493 7877
imp 8494 89
imp 8495 89
imp 357 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 1307
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 4575
imp 8510 89
imp 8511 89
imp 8490 8512
imp 8513 89
imp 8514 89
imp 8489 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 4520 8520
imp 4588 4647
imp 8522 89
imp 8521 8523
imp 8524 89
imp 8525 89
imp 8488 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
= 646 3593
imp 7849 8532
imp 7501 8533
imp 8531 8534
all 8535
* 4315 7931
= 184 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 396
all 8542
all 8543
s 8368
* 8545 5
s 8546
= 799 8547
imp 8548 89
all 8549
imp 8550 89
* 1 8547
+ 8552 127
= 17 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8551 8558
imp 8559 89
imp 8560 89
imp 8544 8561
imp 8562 89
imp 8563 89
imp 357 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 7925
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
* 4315 4151
= 184 8578
imp 8579 89
all 8580
imp 8581 89
imp 8582 396
all 8583
all 8584
s 7375
* 8586 5
s 8587
= 799 8588
imp 8589 89
all 8590
imp 8591 89
* 1 8588
+ 8593 127
= 17 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8592 8599
imp 8600 89
imp 8601 89
imp 8585 8602
imp 8603 89
imp 8604 89
imp 357 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8613 4753
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8015 3594
imp 8618 8619
imp 8577 8620
all 8621
all 8622
* 4527 3479
= 184 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 396
all 8629
all 8630
* 4151 1660
s 8632
* 8633 5
s 8634
= 799 8635
imp 8636 89
all 8637
imp 8638 89
* 1 8635
+ 8640 127
= 17 8641
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
imp 8639 8646
imp 8647 89
imp 8648 89
imp 8631 8649
imp 8650 89
imp 8651 89
imp 357 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 6602 1814
imp 2867 6620
all 8662
all 8663
imp 8664 2887
imp 8665 89
imp 8666 89
imp 357 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 1307
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 6652
imp 8681 89
imp 8682 89
imp 2907 8683
imp 8684 89
imp 8685 89
imp 8661 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 6597 8691
imp 6665 1175
imp 8693 89
imp 8692 8694
imp 8695 89
imp 8696 89
imp 8660 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 6710 6670
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 4685 299
imp 1073 4703
all 8709
all 8710
imp 8711 1108
imp 8712 89
imp 8713 89
imp 357 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 3567
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 3573 4732
imp 4726 8728
imp 8729 89
imp 8727 8730
imp 8731 89
imp 8732 89
imp 3565 8733
imp 8734 89
imp 8735 89
imp 8708 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 4680 8741
imp 4748 206
imp 8743 89
imp 8742 8744
imp 8745 89
imp 8746 3594
imp 8707 8747
imp 8702 8748
all 8749
all 8750
all 8751
imp 4139 8752
spec 3602 646 3915
spec 8753 506 8754
mp 2553 8755 3915
spec 8623 142 8756
spec 8536 17 8757
spec 8452 1 8758
mp 8367 8759 3915
mp 7374 8760 3915
mp 7286 8761 3915
subst 7323 7324 7321 8289 8762
mp 7322 3915 8763
intro 8764
gen 8765
mp 7288 7320 8766
intro 8767
dne 8768
mp 7242 3915 8769
intro 8770
gen 8771
mp 7230 7240 8772
intro 8773
dne 8774
mp 7223 3915 8775
intro 8776
gen 8777
mp 7175 7221 8778
intro 8779
dne 8780
intro 8781
intro 8782
gen 8783
gen 8784
intro 8785
gen 8786
mp 7058 7173 8787
intro 8788
gen 8789
mp 3706 6968 8790
intro 8791
= 506 208
imp 8793 89
all 8794
spec 254 142 3915
spec 6786 142 6791
mp 6784 8797 6793
mp 1613 3915 3915
intro 8799
intro 8800
mp 2904 3915 8801
intro 8802
dne 8803
mp 1613 8798 8804
mp 4044 8796 8805
+ 18 51
= 127 8807
+ 7334 653
= 184 8809
imp 8810 89
all 8811
imp 8812 89
imp 8813 396
all 8814
all 8815
+ 3105 506
s 8817
* 8818 5
s 8819
= 799 8820
imp 8821 89
all 8822
imp 8823 89
* 1 8820
+ 8825 127
= 17 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 8824 8831
imp 8832 89
imp 8833 89
imp 8816 8834
imp 8835 89
imp 8836 89
imp 357 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 8845 4275
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
+ 7375 824
= 184 8853
imp 8854 89
all 8855
imp 8856 89
imp 8857 396
all 8858
all 8859
+ 7176 646
s 8861
* 8862 5
s 8863
= 799 8864
imp 8865 89
all 8866
imp 8867 89
* 1 8864
+ 8869 127
= 17 8870
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 8868 8875
imp 8876 89
imp 8877 89
imp 8860 8878
imp 8879 89
imp 8880 89
imp 357 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8889 1334
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
+ 2657 1
spec 1343 8898 3915
spec 8897 506 8899
+ 2654 51
= 142 8901
= 3488 0
imp 8903 299
= 64 6969
imp 8905 89
imp 7694 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8903 89
imp 8912 4212
imp 4206 8913
imp 8914 89
imp 8911 8915
imp 8916 89
imp 8917 89
imp 8904 8918
imp 8919 89
imp 8920 89
imp 7680 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 4139 8926
imp 8927 7716
imp 8928 89
imp 8929 89
all 8930
= 6969 0
imp 8932 299
= 64 3480
imp 8934 89
imp 1206 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8932 89
imp 8941 1223
imp 1217 8942
imp 8943 89
imp 8940 8944
imp 8945 89
imp 8946 89
imp 8933 8947
imp 8948 89
imp 8949 89
imp 1174 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 1169 8955
imp 8956 1241
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
* 646 697
spec 1247 8962 3915
spec 8961 646 8963
+ 142 127
+ 8965 51
= 506 8966
= 646 1
+ 506 142
+ 8969 51
= 13 8970
imp 7410 6398
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8889 4381
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
+ 7461 857
= 184 8982
imp 8983 89
all 8984
imp 8985 89
imp 8986 396
all 8987
all 8988
s 8809
* 8990 5
s 8991
= 799 8992
imp 8993 89
all 8994
imp 8995 89
* 1 8992
+ 8997 127
= 17 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 8996 9003
imp 9004 89
imp 9005 89
imp 8989 9006
imp 9007 89
imp 9008 89
imp 357 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 4525 1814
imp 2867 4543
all 9019
all 9020
imp 9021 2887
imp 9022 89
imp 9023 89
imp 357 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 1307
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 4575
imp 9038 89
imp 9039 89
imp 2907 9040
imp 9041 89
imp 9042 89
imp 9018 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 4520 9048
imp 4588 1175
imp 9050 89
imp 9049 9051
imp 9052 89
imp 9053 89
imp 9017 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 7496 4635
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 2351
imp 9059 9065
+ 8578 1614
= 184 9067
imp 9068 89
all 9069
imp 9070 89
imp 9071 396
all 9072
all 9073
s 8853
* 9075 5
s 9076
= 799 9077
imp 9078 89
all 9079
imp 9080 89
* 1 9077
+ 9082 127
= 17 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 9081 9088
imp 9089 89
imp 9090 89
imp 9074 9091
imp 9092 89
imp 9093 89
imp 357 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 4753
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 8613 4795
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 119
imp 9107 9113
all 9114
= 799 824
imp 9116 89
all 9117
imp 9118 89
* 4527 4315
+ 9120 824
= 184 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 396
all 9126
all 9127
+ 7461 646
s 9129
* 9130 5
s 9131
= 799 9132
imp 9133 89
all 9134
imp 9135 89
* 1 9132
+ 9137 127
= 17 9138
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9136 9143
imp 9144 89
imp 9145 89
imp 9128 9146
imp 9147 89
imp 9148 89
imp 357 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 6670
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
= 184 9120
imp 9163 89
all 9164
imp 9165 89
imp 9166 396
all 9167
all 9168
s 7461
* 9170 5
s 9171
= 799 9172
imp 9173 89
all 9174
imp 9175 89
* 1 9172
+ 9177 127
= 17 9178
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 9176 9183
imp 9184 89
imp 9185 89
imp 9169 9186
imp 9187 89
imp 9188 89
imp 357 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 6747
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 119
imp 9162 9203
all 9204
all 9205
imp 4656 9206
* 4687 857
+ 9208 824
= 184 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 396
all 9214
all 9215
* 4315 653
+ 9217 646
s 9218
* 9219 5
s 9220
= 799 9221
imp 9222 89
all 9223
imp 9224 89
* 1 9221
+ 9226 127
= 17 9227
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 9225 9232
imp 9233 89
imp 9234 89
imp 9216 9235
imp 9236 89
imp 9237 89
imp 357 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
= 59 4151
imp 9247 89
all 9248
imp 9249 89
= 1 3841
imp 1162 9251
imp 9250 9252
all 9253
imp 9254 89
imp 6643 9255
imp 9256 89
+ 4151 1
= 9258 51
imp 9259 89
all 9260
imp 9261 89
imp 9262 1175
v n19
* 5 9264
s 9265
+ 9266 1
= 9267 382
imp 9268 89
all 9269
imp 9270 89
+ 387 9265
= 142 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9271 9277
imp 9278 89
imp 376 9279
imp 1656 9280
all 9281
all 9282
imp 9283 1676
imp 9284 89
imp 9285 89
imp 357 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9294 1307
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
= 342 4151
imp 9300 89
all 9301
imp 9302 89
* 4151 1
= 9304 5
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 1313 9309
imp 9303 9310
imp 9311 89
imp 9299 9312
imp 9313 89
imp 9314 89
imp 2103 9315
imp 9316 89
imp 9317 89
imp 9263 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9257 9323
imp 9257 89
imp 9325 298
imp 9326 89
imp 9324 9327
imp 9328 89
imp 9329 89
imp 9246 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
= 184 9208
imp 9336 89
all 9337
imp 9338 89
imp 9339 396
all 9340
all 9341
s 9217
* 9343 5
s 9344
= 799 9345
imp 9346 89
all 9347
imp 9348 89
* 1 9345
+ 9350 127
= 17 9351
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
imp 9349 9356
imp 9357 89
imp 9358 89
imp 9342 9359
imp 9360 89
imp 9361 89
imp 357 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9262 298
imp 1252 9280
all 9372
all 9373
imp 9374 1271
imp 9375 89
imp 9376 89
imp 357 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 9385 1307
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 9312
imp 9391 89
imp 9392 89
imp 1291 9393
imp 9394 89
imp 9395 89
imp 9371 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9257 9401
imp 9325 299
imp 9403 89
imp 9402 9404
imp 9405 89
imp 9406 89
imp 9370 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 9412 119
imp 9335 9413
all 9414
all 9415
imp 6874 9416
all 9417
spec 3238 653 3915
spec 9418 646 9419
spec 9207 17 9420
refl 653
law 9422
subst 4133 653 183 3915 9423
spec 107 183 3915
subst 4931 183 653 9424 9425
mp 9119 9421 9426
spec 9115 5 9427
spec 9066 142 9428
mp 8981 9429 3915
mp 8976 9430 3915
subst 1163 5 142 9431 5130
= 1708 8970
+ 127 51
imp 7289 1814
imp 6137 7292
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 7702
imp 9441 89
imp 9442 89
imp 9435 9443
imp 9444 89
imp 9445 89
imp 6123 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 8932 298
imp 4401 8935
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 8941 4360
imp 4354 9458
imp 9459 89
imp 9457 9460
imp 9461 89
imp 9462 89
imp 9452 9463
imp 9464 89
imp 9465 89
imp 4387 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 7844 3470
imp 9471 9472
= 3480 0
imp 9474 298
= 64 8376
imp 9476 89
imp 4613 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9474 89
imp 9483 4572
imp 4566 9484
imp 9485 89
imp 9482 9486
imp 9487 89
imp 9488 89
imp 9475 9489
imp 9490 89
imp 9491 89
imp 4599 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 8010 3470
imp 9497 9498
all 9499
* 1816 127
= 9501 0
imp 9502 298
* 2563 142
= 64 9504
imp 9505 89
imp 4773 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9502 89
imp 9512 4732
imp 4726 9513
imp 9514 89
imp 9511 9515
imp 9516 89
imp 9517 89
imp 9503 9518
imp 9519 89
imp 9520 89
imp 4759 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 8722 1208
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 1218 4732
imp 4726 9532
imp 9533 89
imp 9531 9534
imp 9535 89
imp 9536 89
imp 1176 9537
imp 9538 89
imp 9539 89
imp 8708 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 9545 3470
imp 9526 9546
all 9547
all 9548
imp 207 9549
imp 4206 9550
spec 3477 653 3915
spec 9551 907 9552
mp 3880 3915 3915
intro 9554
intro 9555
mp 4138 3915 9556
intro 9557
dne 9558
mp 3880 9553 9559
= 0 907
= 249 1660
imp 9562 89
all 9563
imp 9564 89
imp 253 5076
spec 204 0 3915
spec 9566 907 9567
spec 259 646 3915
mp 9565 9568 9569
= 1 1660
refl 907
law 9572
subst 9571 907 0 3915 9573
mp 9561 9570 9574
intro 9575
mp 7267 9560 9576
spec 9500 1 9577
spec 9473 127 9578
mp 8927 3915 3915
intro 9580
intro 9581
mp 8928 3915 9582
intro 9583
dne 9584
mp 4139 9585 3915
mp 8926 9579 9586
imp 4139 9451
imp 9588 6156
mp 9588 3915 3915
intro 9590
intro 9591
mp 9589 3915 9592
intro 9593
dne 9594
mp 4139 9595 3915
mp 9451 9587 9596
subst 3608 1 9434 9597 5387
+ 142 51
+ 506 9599
= 9600 1
+ 51 4852
= 1 8970
= 8970 1
+ 4852 51
+ 142 506
+ 9606 51
= 9607 1
+ 51 142
+ 127 9609
+ 142 249
+ 51 143
= 9611 9612
+ 506 8
= 9614 8271
all 9615
spec 34 127 3915
spec 9616 51 9617
spec 9613 142 9618
+ 127 9599
+ 142 8194
= 9621 143
= 1708 6175
spec 15 142 3915
spec 9623 51 9624
refl 9620
law 9626
subst 9622 9599 9609 9625 9627
+ 9606 1
+ 142 1708
= 9629 9630
+ 613 1
= 9632 9614
all 9633
spec 23 127 3915
spec 9634 142 9635
spec 9631 51 9636
subst 9608 9620 9610 9628 9637
subst 9608 9610 9602 9619 9638
= 8970 3469
spec 9623 127 9624
refl 8966
law 9642
subst 9640 8965 4852 9641 9643
subst 9604 9605 9602 9639 9644
subst 9603 8966 9602 9645 9643
+ 51 127
+ 142 9647
+ 506 9609
= 9649 1
+ 51 8965
+ 51 8969
= 9652 249
refl 9651
law 9654
subst 9653 8965 4852 9641 9655
+ 506 249
+ 51 1708
= 9657 9658
+ 646 8
+ 5 1808
= 9660 9661
all 9662
spec 34 142 3915
spec 9663 51 9664
spec 9659 127 9665
subst 9650 9651 9602 9656 9666
= 9600 1708
+ 1 142
= 143 9669
spec 15 127 3915
spec 9670 51 9671
+ 142 9434
refl 9673
law 9674
subst 9668 9434 9647 9672 9675
subst 9601 9648 9602 9667 9676
subst 9601 9602 8966 9646 9677
subst 9433 9434 1 9598 9678
subst 8971 142 5 9432 9679
+ 3114 127
s 9681
= 9682 0
imp 9683 299
+ 3615 142
s 9685
= 64 9686
imp 9687 89
imp 7694 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9683 89
imp 9694 4212
imp 4206 9695
imp 9696 89
imp 9693 9697
imp 9698 89
imp 9699 89
imp 9684 9700
imp 9701 89
imp 9702 89
imp 7680 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 4139 9708
imp 9709 7716
imp 9710 89
= 184 9075
imp 9712 89
all 9713
imp 9714 89
imp 9715 396
all 9716
all 9717
s 8862
* 9719 5
s 9720
= 799 9721
imp 9722 89
all 9723
imp 9724 89
* 1 9721
+ 9726 127
= 17 9727
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 9725 9732
imp 9733 89
imp 9734 89
imp 9718 9735
imp 9736 89
imp 9737 89
imp 357 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9746 8442
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
s 8982
= 184 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 396
all 9757
all 9758
s 8990
* 9760 5
s 9761
= 799 9762
imp 9763 89
all 9764
imp 9765 89
* 1 9762
+ 9767 127
= 17 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 9766 9773
imp 9774 89
imp 9775 89
imp 9759 9776
imp 9777 89
imp 9778 89
imp 357 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 8526
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
= 9686 0
imp 9793 299
= 64 8818
imp 9795 89
imp 7822 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9793 89
imp 9802 4360
imp 4354 9803
imp 9804 89
imp 9801 9805
imp 9806 89
imp 9807 89
imp 9794 9808
imp 9809 89
imp 9810 89
imp 7806 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 4308 9816
imp 9817 7847
imp 9818 89
= 646 25
imp 9819 9820
imp 9792 9821
imp 9059 9822
imp 4685 2554
imp 4150 4703
all 9825
all 9826
imp 9827 4186
imp 9828 89
imp 9829 89
imp 357 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 1307
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 4735
imp 9844 89
imp 9845 89
imp 4146 9846
imp 9847 89
imp 9848 89
imp 9824 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 4680 9854
imp 4748 1814
imp 9856 89
imp 9855 9857
imp 9858 89
imp 9859 89
imp 9102 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
s 9067
= 184 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 396
all 9871
all 9872
s 9075
* 9874 5
s 9875
= 799 9876
imp 9877 89
all 9878
imp 9879 89
* 1 9876
+ 9881 127
= 17 9882
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
imp 9880 9887
imp 9888 89
imp 9889 89
imp 9873 9890
imp 9891 89
imp 9892 89
imp 357 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 9901 4753
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
= 8818 0
imp 9907 299
= 64 8862
imp 9909 89
imp 7988 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 9907 89
imp 9916 4572
imp 4566 9917
imp 9918 89
imp 9915 9919
imp 9920 89
imp 9921 89
imp 9908 9922
imp 9923 89
imp 9924 89
imp 7972 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 4520 9930
imp 9931 8013
imp 9932 89
imp 9933 7850
imp 9906 9934
imp 9865 9935
all 9936
+ 9120 1816
= 184 9938
imp 9939 89
all 9940
imp 9941 89
imp 9942 396
all 9943
all 9944
* 9752 5
s 9946
= 799 9947
imp 9948 89
all 9949
imp 9950 89
* 1 9947
+ 9952 127
= 17 9953
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
imp 9951 9958
imp 9959 89
imp 9960 89
imp 9945 9961
imp 9962 89
imp 9963 89
imp 357 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 8697
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
s 9938
= 184 9978
imp 9979 89
all 9980
imp 9981 89
imp 9982 396
all 9983
all 9984
s 9752
* 9986 5
s 9987
= 799 9988
imp 9989 89
all 9990
imp 9991 89
* 1 9988
+ 9993 127
= 17 9994
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
imp 9992 9999
imp 10000 89
imp 10001 89
imp 9985 10002
imp 10003 89
imp 10004 89
imp 357 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
imp 10013 6670
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
= 8862 0
imp 10019 299
= 64 8990
imp 10021 89
imp 8722 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10019 89
imp 10028 4732
imp 4726 10029
imp 10030 89
imp 10027 10031
imp 10032 89
imp 10033 89
imp 10020 10034
imp 10035 89
imp 10036 89
imp 8708 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 4680 10042
imp 10043 8744
imp 10044 89
imp 10045 3045
imp 10018 10046
imp 9977 10047
all 10048
all 10049
* 4687 4527
+ 10051 2563
= 184 10052
imp 10053 89
all 10054
imp 10055 89
imp 10056 396
all 10057
all 10058
* 9866 5
s 10060
= 799 10061
imp 10062 89
all 10063
imp 10064 89
* 1 10061
+ 10066 127
= 17 10067
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
imp 10065 10072
imp 10073 89
imp 10074 89
imp 10059 10075
imp 10076 89
imp 10077 89
imp 357 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 2947
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
s 10052
= 184 10092
imp 10093 89
all 10094
imp 10095 89
imp 10096 396
all 10097
all 10098
s 9866
* 10100 5
s 10101
= 799 10102
imp 10103 89
all 10104
imp 10105 89
* 1 10102
+ 10107 127
= 17 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
imp 10106 10113
imp 10114 89
imp 10115 89
imp 10099 10116
imp 10117 89
imp 10118 89
imp 357 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 10127 3010
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
= 8990 0
imp 10133 299
= 64 9075
imp 10135 89
imp 1644 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10133 89
imp 10142 1652
imp 1613 10143
imp 10144 89
imp 10141 10145
imp 10146 89
imp 10147 89
imp 10134 10148
imp 10149 89
imp 10150 89
imp 1943 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 2101 10156
imp 10157 3042
imp 10158 89
imp 10159 3045
imp 10132 10160
imp 10091 10161
all 10162
all 10163
all 10164
+ 3623 17
spec 3052 10166 3915
spec 10165 653 10167
spec 10050 5 10168
spec 9937 506 10169
spec 9823 1 10170
mp 8981 10171 3915
imp 906 8526
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
s 10166
= 1 9682
* 1 653
+ 10180 127
s 10181
* 1 1660
= 10182 10183
* 261 653
+ 10185 127
s 10186
= 10187 1
* 17 646
+ 10189 646
+ 17 10190
+ 51 10191
* 183 907
* 261 1660
= 1 10194
= 10194 1
+ 51 17
* 10197 8154
+ 51 653
* 9647 10199
= 10200 1
+ 17 10189
+ 8154 10202
* 127 653
+ 127 10204
+ 10199 10205
= 10206 1
+ 646 10202
+ 51 10208
+ 653 10205
+ 51 10210
= 10211 249
= 10210 1
+ 646 10189
+ 17 10214
+ 653 10204
+ 127 10216
= 10217 128
= 2556 7542
spec 15 646 3915
spec 10219 10189 10220
refl 10215
law 10222
subst 10218 10214 10190 10221 10223
+ 653 128
+ 127 2556
= 10225 10226
+ 824 8
+ 5 3835
= 10228 10229
all 10230
spec 34 646 3915
spec 10231 17 10232
spec 10227 10189 10233
subst 10213 10215 10191 10224 10234
refl 10209
law 10236
subst 10212 10208 10191 10235 10237
+ 10199 1
+ 51 2556
= 10239 10240
+ 4969 1
= 10242 8160
all 10243
spec 23 51 3915
spec 10244 646 10245
spec 10241 10202 10246
subst 10207 10209 10192 10238 10247
* 51 8154
* 17 8154
+ 10249 10250
* 51 10199
* 127 10199
+ 10252 10253
= 10254 1
+ 8154 10250
+ 10199 10253
= 10257 10239
= 10253 1
* 17 51
+ 10260 10189
* 127 51
+ 10262 10204
+ 1 10204
= 10263 10264
spec 53 17 3915
refl 10261
law 10267
subst 10265 10260 17 10266 10268
* 127 249
+ 10262 420
= 10270 10271
* 142 8
+ 2273 1132
= 10273 10274
all 10275
spec 74 17 3915
spec 10276 51 10277
spec 10272 646 10278
subst 10259 10261 10202 10269 10279
refl 10256
law 10281
subst 10258 10250 10202 10280 10282
+ 1 10253
= 10254 10284
= 10252 1
* 51 51
* 51 646
+ 10287 10288
* 51 653
+ 10287 10290
= 10291 1
+ 51 10288
+ 51 10290
= 10294 249
spec 56 646 3915
refl 10293
law 10297
subst 10295 10288 646 10296 10298
+ 1 10290
= 10291 10300
spec 56 51 3915
refl 10289
law 10303
subst 10301 10287 51 10302 10304
subst 10292 10293 8154 10299 10305
* 51 249
+ 10287 55
= 10307 10308
* 51 8
+ 343 55
= 10310 10311
all 10312
spec 74 51 3915
spec 10313 51 10314
spec 10309 646 10315
subst 10286 10289 8154 10306 10316
refl 10251
law 10318
subst 10285 10249 8154 10317 10319
subst 10255 10256 10203 10283 10320
* 9647 1
+ 55 420
= 10322 10323
spec 5240 17 5241
spec 10324 8154 10325
subst 10201 10251 10203 10321 10326
subst 10201 10203 10192 10248 10327
* 10197 907
* 9647 1660
= 10330 10322
= 1660 1
spec 10219 51 10220
+ 653 51
= 1 10334
= 10334 1
+ 653 0
s 10337
= 10338 208
add0 646
law 10340
refl 8204
law 10342
subst 10339 8203 646 10341 10343
addS 646 0
law 10345
subst 10336 8204 907 10344 10346
refl 8198
law 10348
subst 10335 8198 907 10347 10349
subst 10332 8198 8154 10333 10350
refl 10329
law 10352
subst 10331 907 8154 10351 10353
= 10194 10183
= 261 1
= 128 3397
spec 15 17 3915
spec 10357 51 10358
= 1 9434
= 9434 1
+ 127 0
s 10362
= 10363 208
add0 17
law 10365
refl 4982
law 10367
subst 10364 4981 17 10366 10368
addS 17 0
law 10370
subst 10361 4982 183 10369 10371
refl 4976
law 10373
subst 10360 4976 183 10372 10374
subst 10356 4976 10197 10359 10375
refl 10193
law 10377
subst 10355 183 10197 10376 10378
subst 10196 10329 10198 10354 10379
subst 10196 10198 10192 10328 10380
subst 10195 10193 10192 10381 10378
+ 10191 51
+ 10204 653
+ 127 10384
+ 10385 51
= 10386 1
+ 51 10190
+ 17 10388
+ 127 249
+ 51 128
= 10390 10391
+ 142 8
+ 5 143
= 10393 10394
all 10395
spec 34 17 3915
spec 10396 51 10397
spec 10392 10190 10398
+ 10190 51
+ 17 10400
+ 10384 51
+ 127 10402
= 10403 128
= 10402 1
+ 10189 8154
+ 10204 249
+ 10204 1
+ 51 10408
= 10407 10409
* 142 824
+ 10411 8
+ 10411 1
+ 5 10413
= 10412 10414
all 10415
spec 34 10189 3915
spec 10416 51 10417
spec 10410 646 10418
+ 10189 8198
+ 10204 10334
= 10421 10408
refl 10420
law 10423
subst 10422 8198 8154 10333 10424
+ 10384 1
+ 10204 2556
= 10426 10427
+ 10411 5
+ 10429 1
= 10430 10412
all 10431
spec 23 10189 3915
spec 10432 646 10433
spec 10428 51 10434
subst 10405 10420 10406 10425 10435
subst 10405 10406 10388 10419 10436
refl 10401
law 10438
subst 10404 10400 10388 10437 10439
+ 10385 1
+ 127 10426
= 10441 10442
+ 4883 1
= 10444 10393
all 10445
spec 23 17 3915
spec 10446 10190 10447
spec 10443 51 10448
subst 10387 10401 10389 10440 10449
subst 10387 10389 10192 10399 10450
s 10191
= 1 10386
+ 10191 0
s 10454
+ 10385 0
s 10456
= 10457 208
add0 10191
law 10459
refl 10455
law 10461
subst 10458 10454 10191 10460 10462
addS 10191 0
law 10464
subst 10387 10455 10452 10463 10465
refl 10383
law 10467
subst 10453 10383 10452 10466 10468
= 10187 208
+ 647 17
= 10186 1
+ 10190 17
+ 10384 127
= 10474 1
+ 10189 7552
+ 10204 128
+ 127 10408
= 10477 10478
spec 10416 17 10417
spec 10479 646 10480
+ 646 17
+ 10189 10482
+ 653 127
+ 10204 10484
= 10485 10408
spec 10219 17 10220
refl 10483
law 10488
subst 10486 10482 7552 10487 10489
spec 10428 17 10434
subst 10475 10483 10476 10490 10491
subst 10475 10476 10191 10481 10492
= 10186 3397
= 10185 1
* 10197 646
* 9647 653
= 10497 1
+ 10288 10189
+ 10290 10204
= 10500 10264
refl 10499
law 10502
subst 10501 10288 646 10296 10503
spec 10324 646 10325
subst 10498 10499 10214 10504 10505
subst 10498 10214 10190 10221 10506
= 10185 10180
refl 647
law 10509
subst 10508 183 10197 10376 10510
subst 10495 10496 10190 10507 10511
refl 10471
law 10513
subst 10494 647 10190 10512 10514
subst 10472 10473 10191 10493 10515
s 10471
refl 10517
law 10518
subst 10470 10471 10191 10516 10519
subst 10188 10452 10383 10469 10520
subst 10188 10383 10192 10451 10521
subst 10188 10192 10193 10382 10522
subst 10184 183 653 9424 10523
refl 10178
law 10525
subst 10179 10178 6977 10524 10526
subst 10177 6977 10178 10527 3915
mp 9751 10172 10528
subst 4422 6977 10178 10527 3915
mp 9711 10529 10530
subst 8968 8 8966 9680 10531
mp 8967 3915 10532
intro 10533
gen 10534
mp 8931 8964 10535
intro 10536
dne 10537
mp 8902 3915 10538
intro 10539
gen 10540
mp 8852 8900 10541
intro 10542
dne 10543
mp 8808 3915 10544
intro 10545
gen 10546
mp 8795 8806 10547
intro 10548
dne 10549
intro 10550
intro 10551
intro 10552
gen 10553
gen 10554
gen 10555
intro 10556
gen 10557
gen 10558
mp 3603 8792 10559
intro 10560
imp 3413 1192
all 10562
all 10563
= 5951 3418
imp 10565 89
all 10566
imp 10567 89
+ 3423 646
= 17 10569
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
imp 10568 10574
imp 10575 89
imp 10576 89
imp 10564 10577
imp 10578 89
imp 10579 89
imp 357 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 3413 1089
all 10589
all 10590
= 5965 3418
imp 10592 89
all 10593
imp 10594 89
+ 3423 653
= 17 10596
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 10595 10601
imp 10602 89
imp 10603 89
imp 10591 10604
imp 10605 89
imp 10606 89
imp 357 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 1846 2737
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 2706 1903
imp 1857 10621
imp 10622 89
imp 10620 10623
imp 10624 89
imp 10625 89
imp 2735 10626
imp 10627 89
imp 10628 89
imp 1813 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
= 17 3469
imp 2170 10635
imp 10634 10636
imp 10615 10637
imp 3413 1630
all 10639
all 10640
+ 2871 1
= 10642 3418
imp 10643 89
all 10644
imp 10645 89
+ 3423 824
= 17 10647
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
imp 10646 10652
imp 10653 89
imp 10654 89
imp 10641 10655
imp 10656 89
imp 10657 89
imp 357 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
= 2698 0
imp 10667 298
= 64 3623
imp 10669 89
imp 2632 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10667 89
imp 10676 2642
imp 2542 10677
imp 10678 89
imp 10675 10679
imp 10680 89
imp 10681 89
imp 10668 10682
imp 10683 89
imp 10684 89
imp 2618 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 3396 3470
imp 10690 10691
imp 10666 10692
all 10693
imp 3413 1832
all 10695
all 10696
= 3330 3418
imp 10698 89
all 10699
imp 10700 89
+ 3423 506
= 17 10702
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 10701 10707
imp 10708 89
imp 10709 89
imp 10697 10710
imp 10711 89
imp 10712 89
imp 357 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
* 127 646
= 10722 0
imp 10723 298
* 142 653
= 64 10725
imp 10726 89
imp 3871 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10723 89
imp 10733 3886
imp 3880 10734
imp 10735 89
imp 10732 10736
imp 10737 89
imp 10738 89
imp 10724 10739
imp 10740 89
imp 10741 89
imp 3840 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 4453 299
= 64 653
imp 10749 89
imp 7259 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 4453 89
imp 10756 3886
imp 3880 10757
imp 10758 89
imp 10755 10759
imp 10760 89
imp 10761 89
imp 10748 10762
imp 10763 89
imp 10764 89
imp 7243 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 3470
imp 10747 10771
imp 10721 10772
all 10773
all 10774
imp 2621 3343
imp 10776 89
imp 10777 89
imp 357 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
= 10204 0
imp 10787 298
= 64 10411
imp 10789 89
imp 4253 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10787 89
imp 10796 4212
imp 4206 10797
imp 10798 89
imp 10795 10799
imp 10800 89
imp 10801 89
imp 10788 10802
imp 10803 89
imp 10804 89
imp 4239 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 4647 299
= 64 824
imp 10812 89
imp 7694 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 4647 89
imp 10819 4212
imp 4206 10820
imp 10821 89
imp 10818 10822
imp 10823 89
imp 10824 89
imp 10811 10825
imp 10826 89
imp 10827 89
imp 7680 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10833 3398
imp 10810 10834
imp 10786 10835
all 10836
all 10837
all 10838
imp 1218 10839
imp 1613 10840
imp 3860 3343
imp 10842 89
imp 10843 89
imp 357 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 4401 3359
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 3365 4360
imp 4354 10858
imp 10859 89
imp 10857 10860
imp 10861 89
imp 10862 89
imp 3356 10863
imp 10864 89
imp 10865 89
imp 4387 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 7822 2759
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
imp 2555 4360
imp 4354 10877
imp 10878 89
imp 10876 10879
imp 10880 89
imp 10881 89
imp 3380 10882
imp 10883 89
imp 10884 89
imp 7806 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10890 3398
imp 10871 10891
imp 10852 10892
all 10893
all 10894
all 10895
imp 1313 10896
imp 1857 10897
all 10898
spec 3408 127 3915
spec 10899 17 10900
spec 10841 51 10901
mp 1130 10902 3915
mp 1131 10903 3915
spec 10775 127 10904
spec 10694 5 10905
spec 10638 1 10906
spec 3443 127 3915
mp 10588 10907 10908
mp 3468 10909 3915
mp 1959 10910 3915
intro 10911
intro 10912
gen 10913
gen 10914
intro 10915
intro 10916
gen 10917
gen 10918
mp 3478 10561 10919
intro 10920
imp 3413 1410
all 10922
all 10923
imp 10924 3432
imp 10925 89
imp 10926 89
imp 357 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
spec 56 1 3915
* 127 142
s 10937
+ 10938 1
= 10939 3418
imp 10940 89
all 10941
imp 10942 89
+ 3423 10937
= 17 10944
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
imp 10943 10949
imp 10950 89
imp 10951 89
imp 10924 10952
imp 10953 89
imp 10954 89
imp 357 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 1437 10963
spec 1063 1 3915
spec 1062 0 10965
spec 10964 51 10966
spec 982 1 3915
mp 982 10967 10968
subst 10935 55 1 10936 10969
gen 10970
mp 3444 10921 10971
intro 10972
+ 5 142
= 17 10974
imp 3839 1175
= 3357 0
imp 10977 1175
imp 1656 3857
all 10979
all 10980
imp 10981 1676
imp 10982 89
imp 10983 89
imp 357 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
* 506 653
= 64 10993
imp 10994 89
imp 10992 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 10977 89
imp 11001 3886
imp 3880 11002
imp 11003 89
imp 11000 11004
imp 11005 89
imp 11006 89
imp 10978 11007
imp 11008 89
imp 11009 89
imp 10976 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
= 10993 0
imp 11016 299
* 646 824
= 64 11018
imp 11019 89
imp 7694 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11016 89
imp 11026 4212
imp 4206 11027
imp 11028 89
imp 11025 11029
imp 11030 89
imp 11031 89
imp 11017 11032
imp 11033 89
imp 11034 89
imp 7680 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
+ 17 506
= 1 11041
imp 11040 11042
= 10974 0
imp 2560 11044
imp 3355 11044
+ 653 1614
= 184 11047
imp 11048 89
all 11049
imp 11050 89
imp 11051 2579
all 11052
all 11053
+ 506 824
s 11055
* 11056 5
s 11057
= 799 11058
imp 11059 89
all 11060
imp 11061 89
* 1 11058
+ 11063 127
= 17 11064
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
imp 11062 11069
imp 11070 89
imp 11071 89
imp 11054 11072
imp 11073 89
imp 11074 89
imp 357 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 3359
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 11088 3368
imp 11089 89
imp 11090 89
imp 11046 11091
imp 11092 89
imp 11093 89
imp 11045 11094
imp 11095 89
= 11041 0
imp 3839 11097
imp 10977 11097
+ 824 1816
= 184 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 3857
all 11105
all 11106
+ 646 857
s 11108
* 11109 5
s 11110
= 799 11111
imp 11112 89
all 11113
imp 11114 89
* 1 11111
+ 11116 127
= 17 11117
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 11115 11122
imp 11123 89
imp 11124 89
imp 11107 11125
imp 11126 89
imp 11127 89
imp 357 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 10995
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 11004
imp 11142 89
imp 11143 89
imp 11099 11144
imp 11145 89
imp 11146 89
imp 11098 11147
imp 11148 89
= 11018 0
imp 11150 299
* 653 857
= 64 11152
imp 11153 89
imp 7822 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11150 89
imp 11160 4360
imp 4354 11161
imp 11162 89
imp 11159 11163
imp 11164 89
imp 11165 89
imp 11151 11166
imp 11167 89
imp 11168 89
imp 7806 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
+ 127 646
= 1 11175
imp 11174 11176
all 11177
imp 11149 11178
= 11152 0
imp 11180 299
* 824 1614
= 64 11182
imp 11183 89
imp 7988 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11180 89
imp 11190 4572
imp 4566 11191
imp 11192 89
imp 11189 11193
imp 11194 89
imp 11195 89
imp 11181 11196
imp 11197 89
imp 11198 89
imp 7972 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11204 1163
all 11205
imp 11037 11206
all 11207
imp 7822 1121
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 1131 4360
imp 4354 11214
imp 11215 89
imp 11213 11216
imp 11217 89
imp 11218 89
imp 300 11219
imp 11220 89
imp 11221 89
imp 7806 11222
imp 11223 89
imp 8722 1893
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 1858 4732
imp 4726 11230
imp 11231 89
imp 11229 11232
imp 11233 89
imp 11234 89
imp 1877 11235
imp 11236 89
imp 11237 89
imp 8708 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11243 1163
all 11244
imp 11224 11245
all 11246
all 11247
spec 2176 646 3915
spec 11248 1034 11249
spec 11208 10974 11250
spec 11179 1 11251
= 5951 1662
imp 11253 89
all 11254
imp 11255 89
+ 1667 646
= 17 11257
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 11256 11262
imp 11263 89
imp 11264 89
imp 1835 11265
imp 11266 89
imp 11267 89
imp 357 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 4453 298
= 1729 653
imp 11278 89
imp 3871 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
= 3881 17
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
imp 10756 11289
imp 3880 11290
imp 11291 89
imp 11284 11292
imp 11293 89
imp 11294 89
imp 11277 11295
imp 11296 89
imp 11297 89
imp 3840 11298
imp 11299 89
* 1 646
= 11301 0
imp 11302 11097
= 1729 1001
imp 11304 89
imp 11136 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 11302 89
imp 11311 11289
imp 3880 11312
imp 11313 89
imp 11310 11314
imp 11315 89
imp 11316 89
imp 11303 11317
imp 11318 89
imp 11319 89
imp 11098 11320
imp 11321 89
imp 3531 11322
imp 11300 11323
imp 10756 11324
imp 3880 11325
imp 4647 1175
= 1465 824
imp 11328 89
imp 5356 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
= 4207 127
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
imp 10819 11339
imp 4206 11340
imp 11341 89
imp 11334 11342
imp 11343 89
imp 11344 89
imp 11327 11345
imp 11346 89
imp 11347 89
imp 5342 11348
imp 11349 89
imp 817 3857
all 11351
all 11352
imp 11353 895
imp 11354 89
imp 11355 89
imp 357 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 4144 3259
= 10180 0
imp 11366 3259
imp 3268 4167
all 11368
all 11369
imp 11370 3289
imp 11371 89
imp 11372 89
imp 357 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
= 1465 1177
imp 11382 89
imp 11381 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11366 89
imp 11389 11339
imp 4206 11390
imp 11391 89
imp 11388 11392
imp 11393 89
imp 11394 89
imp 11367 11395
imp 11396 89
imp 11397 89
imp 11365 11398
imp 11399 89
imp 11364 11400
imp 11350 11401
imp 10819 11402
imp 4206 11403
all 11404
imp 6865 89
imp 6865 1814
= 1465 857
imp 11408 89
imp 7611 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
= 4355 127
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11406 11419
imp 4354 11420
imp 11421 89
imp 11414 11422
imp 11423 89
imp 11424 89
imp 11407 11425
imp 11426 89
imp 11427 89
imp 7597 11428
imp 11429 89
imp 817 4167
all 11431
all 11432
imp 11433 895
imp 11434 89
imp 11435 89
imp 357 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
= 4883 0
imp 4313 11445
* 1 824
= 11447 0
imp 11448 11445
+ 1614 653
= 184 11450
imp 11451 89
all 11452
imp 11453 89
imp 11454 4331
all 11455
all 11456
+ 824 506
s 11458
* 11459 5
s 11460
= 799 11461
imp 11462 89
all 11463
imp 11464 89
* 1 11461
+ 11466 127
= 17 11467
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
imp 11465 11472
imp 11473 89
imp 11474 89
imp 11457 11475
imp 11476 89
imp 11477 89
imp 357 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
= 1465 1074
imp 11487 89
imp 11486 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11448 89
imp 11494 11419
imp 4354 11495
imp 11496 89
imp 11493 11497
imp 11498 89
imp 11499 89
imp 11449 11500
imp 11501 89
imp 11502 89
imp 11446 11503
imp 11504 89
imp 11444 11505
imp 11430 11506
imp 11406 11507
imp 4354 11508
all 11509
all 11510
= 857 0
imp 11512 89
imp 11512 1175
= 1465 1614
imp 11515 89
imp 4557 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
= 4567 127
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 11513 11526
imp 4566 11527
imp 11528 89
imp 11521 11529
imp 11530 89
imp 11531 89
imp 11514 11532
imp 11533 89
imp 11534 89
imp 4526 11535
imp 11536 89
imp 817 4331
all 11538
all 11539
imp 11540 895
imp 11541 89
imp 11542 89
imp 357 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
imp 4525 3259
* 1 857
= 11553 0
imp 11554 3259
imp 3268 4543
all 11556
all 11557
imp 11558 3289
imp 11559 89
imp 11560 89
imp 357 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
= 1465 1615
imp 11570 89
imp 11569 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 11554 89
imp 11577 11526
imp 4566 11578
imp 11579 89
imp 11576 11580
imp 11581 89
imp 11582 89
imp 11555 11583
imp 11584 89
imp 11585 89
imp 11552 11586
imp 11587 89
imp 11551 11588
imp 11537 11589
imp 11513 11590
imp 4566 11591
all 11592
all 11593
all 11594
imp 4717 1848
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
= 4727 127
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
imp 1858 11605
imp 4726 11606
imp 11607 89
imp 11600 11608
imp 11609 89
imp 11610 89
imp 1815 11611
imp 11612 89
imp 11613 89
imp 4686 11614
imp 11615 89
imp 817 4543
all 11617
all 11618
imp 11619 895
imp 11620 89
imp 11621 89
imp 357 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 4685 3259
imp 3268 4703
all 11632
all 11633
imp 11634 3289
imp 11635 89
imp 11636 89
imp 357 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 3302
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
imp 3308 11605
imp 4726 11651
imp 11652 89
imp 11650 11653
imp 11654 89
imp 11655 89
imp 3263 11656
imp 11657 89
imp 11658 89
imp 11631 11659
imp 11660 89
imp 11630 11661
imp 11616 11662
imp 1858 11663
imp 4726 11664
all 11665
all 11666
all 11667
all 11668
spec 3328 646 3915
spec 11669 506 11670
spec 11595 5 11671
spec 11511 1 11672
spec 11405 142 11673
spec 11326 127 11674
mp 2542 11675 3915
mp 2555 11676 3915
mp 3393 11677 3915
mp 11276 11678 3915
mp 11096 11252 11679
spec 11043 17 11680
mp 11015 11681 3915
mp 10975 3915 11682
intro 11683
gen 11684
mp 3395 3915 11685
intro 11686
dne 11687
intro 11688
intro 11689
intro 11690
gen 11691
gen 11692
gen 11693
intro 11694
intro 11695
gen 11696
gen 11697
gen 11698
mp 3409 10973 11699
intro 11700
= 148 0
imp 2560 11702
= 953 0
imp 11704 11702
+ 1614 824
= 184 11706
imp 11707 89
all 11708
imp 11709 89
imp 11710 2579
all 11711
all 11712
s 1521
* 11714 5
s 11715
= 799 11716
imp 11717 89
all 11718
imp 11719 89
* 1 11716
+ 11721 127
= 17 11722
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
imp 11720 11727
imp 11728 89
imp 11729 89
imp 11713 11730
imp 11731 89
imp 11732 89
imp 357 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
= 3261 10189
imp 11742 89
imp 11741 11743
imp 11744 89
imp 11745 89
all 11746
imp 11747 89
imp 11704 89
= 2601 142
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 11749 11754
imp 2542 11755
imp 11756 89
imp 11748 11757
imp 11758 89
imp 11759 89
imp 11705 11760
imp 11761 89
imp 11762 89
imp 11703 11763
imp 11764 89
= 342 51
imp 11766 89
all 11767
imp 11768 89
spec 196 51 3915
= 3835 5
imp 11771 89
all 11772
imp 11773 89
imp 11774 3607
imp 3880 11775
imp 123 3607
imp 1160 11777
all 11778
spec 140 341 3915
spec 11779 646 11780
spec 11776 51 11781
mp 2542 11782 3915
mp 2560 11783 3915
mp 11769 11770 11784
intro 11785
dne 11786
intro 11787
mp 11703 3915 11788
= 0 953
= 249 10189
imp 11791 89
all 11792
imp 11793 89
spec 9566 953 9567
= 249 163
imp 11796 89
all 11797
imp 11798 89
imp 253 11799
imp 304 11800
spec 418 5 3915
spec 11801 506 11802
imp 1880 1489
imp 11804 89
imp 11805 89
imp 357 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 2632 253
imp 11364 253
all 11816
spec 3243 646 3915
mp 2542 6794 3915
mp 4458 11818 11819
spec 11817 17 11820
spec 11815 5 11821
mp 11814 11822 3915
mp 331 11803 11823
= 0 506
imp 11825 89
= 2 646
imp 11827 89
all 11828
imp 11829 89
spec 5078 506 5079
spec 112 506 3915
mp 11830 11831 11832
subst 206 0 506 3915 5084
mp 2554 3915 11834
intro 11835
mp 11826 11833 11836
mp 4435 11824 11837
mp 11794 11795 11838
= 1 10189
refl 953
law 11841
subst 11840 953 0 3915 11842
mp 11790 11839 11843
intro 11844
mp 11704 11845 3915
intro 11846
dne 11847
intro 11848
mp 11705 3915 11849
= 10939 3275
imp 11851 89
all 11852
imp 11853 89
+ 3280 10937
= 17 11855
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 11854 11860
imp 11861 89
imp 11862 89
imp 3271 11863
imp 11864 89
imp 11865 89
imp 357 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
* 64 127
= 11875 953
imp 11876 89
imp 11874 11877
imp 11878 89
spec 11746 64 3915
s 2336
+ 11881 1
= 11882 11716
imp 11883 89
all 11884
imp 11885 89
+ 11721 2336
= 17 11887
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
imp 11886 11892
imp 11893 89
imp 11894 89
imp 11713 11895
imp 11896 89
imp 11897 89
imp 357 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 2632 11906
+ 1816 646
= 184 11908
imp 11909 89
all 11910
imp 11911 89
imp 11912 3857
all 11913
all 11914
+ 857 142
s 11916
* 11917 5
s 11918
= 1531 11919
imp 11920 89
all 11921
imp 11922 89
* 1 11919
+ 11924 1529
= 17 11925
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
imp 11923 11930
imp 11931 89
imp 11932 89
imp 11915 11933
imp 11934 89
imp 11935 89
imp 357 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 11364 11944
all 11945
+ 2563 646
= 184 11947
imp 11948 89
all 11949
imp 11950 89
imp 11951 4167
all 11952
all 11953
+ 1614 142
s 11955
* 11956 5
s 11957
= 1531 11958
imp 11959 89
all 11960
imp 11961 89
* 1 11958
+ 11963 1529
= 17 11964
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 11962 11969
imp 11970 89
imp 11971 89
imp 11954 11972
imp 11973 89
imp 11974 89
imp 357 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11444 11983
all 11984
all 11985
imp 3531 11986
imp 1525 4331
all 11988
all 11989
imp 11990 1549
imp 11991 89
imp 11992 89
imp 357 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 11551 12001
all 12002
all 12003
imp 11364 12004
all 12005
spec 1566 646 3915
spec 12006 142 12007
spec 11987 1 12008
mp 1846 12009 3915
spec 11946 17 12010
spec 11907 5 12011
mp 11814 12012 3915
mp 11874 3915 12013
* 5 17
* 12015 142
= 12016 1
* 5 1465
* 5 142
* 17 12019
= 12020 70
refl 12018
law 12022
subst 12021 1465 506 3915 12023
* 5 127
* 1 12025
= 1 12020
= 12020 1
* 12015 1
* 5 70
= 12029 12030
spec 86 1 3915
spec 85 5 12032
spec 12031 127 12033
* 59 127
* 69 142
= 12036 3261
= 70 1729
spec 66 5 3915
spec 12038 1 12039
refl 12035
law 12041
subst 12037 59 64 12040 12042
= 1 12036
* 163 1
* 127 59
= 12045 12046
all 12047
spec 86 5 3915
spec 12048 1 12049
spec 84 127 12050
subst 12044 12035 12018 12051 12042
subst 12028 12035 11875 12043 12052
subst 12028 11875 12026 12034 12053
subst 12027 12018 12026 12054 12023
subst 12017 12026 12018 12055 12034
subst 12017 12018 953 12024 12056
mp 11876 12014 12057
intro 12058
mp 11879 11880 12059
intro 12060
mp 11748 3915 12061
imp 2554 1814
= 3261 646
imp 12064 89
imp 3531 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 2555 11754
imp 2542 12071
imp 12072 89
imp 12070 12073
imp 12074 89
imp 12075 89
imp 12063 12076
imp 12077 89
imp 12078 89
imp 3517 12079
imp 12080 89
imp 3839 2554
imp 4453 2554
imp 4150 3857
all 12084
all 12085
imp 12086 4186
imp 12087 89
imp 12088 89
imp 357 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 10750
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12102 10759
imp 12103 89
imp 12104 89
imp 12083 12105
imp 12106 89
imp 12107 89
imp 12082 12108
imp 12109 89
imp 12110 10758
imp 10830 10821
all 12112
imp 11224 11215
all 12114
all 12115
spec 1769 646 3915
spec 12116 506 12117
spec 12113 142 12118
spec 12111 127 12119
mp 12081 12120 3915
mp 2542 12121 3915
mp 2555 12122 3915
intro 12123
intro 12124
mp 11756 12062 12125
intro 12126
mp 11759 11850 12127
intro 12128
mp 11762 11789 12129
intro 12130
intro 12131
mp 1847 3915 3915
intro 12133
intro 12134
mp 1849 3915 12135
intro 12136
dne 12137
mp 1847 12132 12138
intro 12139
mp 1846 3915 3915
intro 12141
intro 12142
mp 1849 3915 12143
intro 12144
dne 12145
mp 1846 12140 12146
intro 12147
mp 1850 12148 3915
mp 11765 3915 12149
intro 12150
gen 12151
mp 1852 3915 12152
intro 12153
dne 12154
intro 12155
mp 1866 3915 3915
intro 12157
intro 12158
mp 1868 3915 12159
intro 12160
dne 12161
mp 1866 12156 12162
intro 12163
mp 1853 3915 3915
intro 12165
intro 12166
mp 1868 3915 12167
intro 12168
dne 12169
mp 1853 12164 12170
intro 12171
mp 1869 3915 3915
intro 12173
intro 12174
mp 1871 3915 12175
intro 12176
dne 12177
mp 1869 12172 12178
intro 12179
mp 1815 3915 3915
intro 12181
intro 12182
mp 1871 3915 12183
intro 12184
dne 12185
mp 1815 12180 12186
intro 12187
mp 1872 3915 3915
intro 12189
intro 12190
mp 1874 3915 12191
intro 12192
dne 12193
mp 1872 12188 12194
intro 12195
mp 1813 3915 3915
intro 12197
intro 12198
mp 1874 3915 12199
intro 12200
dne 12201
mp 1813 12196 12202
intro 12203
mp 1875 12204 3915
intro 12205
intro 12206
intro 12207
intro 12208
gen 12209
gen 12210
gen 12211
gen 12212
gen 12213
gen 12214
mp 3329 11701 12215
intro 12216
imp 1464 253
all 12218
imp 3241 12219
all 12220
imp 1437 253
all 12222
ind 3241
imp 361 1016
all 12225
all 12226
imp 12227 1426
imp 12228 89
imp 12229 89
imp 357 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 1161
spec 1439 5 3915
spec 12239 1 12240
mp 1437 12241 3915
subst 3608 1 51 12242 5387
spec 107 51 3915
subst 253 51 1 12243 12244
intro 12245
gen 12246
mp 12223 12224 12247
= 184 1660
imp 12249 89
all 12250
imp 12251 89
imp 12252 1192
all 12253
all 12254
s 697
* 12256 5
s 12257
= 799 12258
imp 12259 89
all 12260
imp 12261 89
* 1 12258
+ 12263 127
= 17 12264
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 12262 12269
imp 12270 89
imp 12271 89
imp 12255 12272
imp 12273 89
imp 12274 89
imp 357 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
= 5 3261
imp 12284 89
imp 1305 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12283 12290
imp 911 1089
all 12292
all 12293
imp 12294 1453
imp 12295 89
imp 12296 89
imp 357 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
* 1 506
= 5 12306
imp 12307 89
imp 1644 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
imp 12305 12313
all 12314
spec 1475 17 3915
spec 12315 5 12316
spec 12291 1 12317
mp 1464 12318 3915
mp 1466 3915 3915
intro 12320
intro 12321
mp 1468 3915 12322
intro 12323
dne 12324
subst 1163 5 1465 12325 5130
spec 418 1 3915
spec 417 127 12327
imp 1305 253
spec 12329 1 3915
mp 1206 3915 3915
intro 12331
intro 12332
mp 1468 3915 12333
intro 12334
dne 12335
mp 1206 12330 12336
mp 253 12328 12337
mp 501 12338 3915
subst 253 1465 5 12326 12339
mp 331 3915 12340
intro 12341
gen 12342
mp 1471 12319 12343
intro 12344
dne 12345
intro 12346
gen 12347
intro 12348
gen 12349
mp 12221 12248 12350
intro 12351
gen 12352
mp 3244 12217 12353
intro 12354
s 6
+ 12356 1
= 12357 127
imp 12358 89
all 12359
imp 12360 89
+ 3105 2871
= 184 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 396
all 12367
all 12368
+ 3114 907
s 12370
* 12371 5
s 12372
= 799 12373
imp 12374 89
all 12375
imp 12376 89
* 1 12373
+ 12378 127
= 17 12379
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
imp 12377 12384
imp 12385 89
imp 12386 89
imp 12369 12387
imp 12388 89
imp 12389 89
imp 357 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
imp 12398 3166
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12403 3232
all 12404
all 12405
imp 12361 12406
imp 3236 12407
all 12408
+ 3615 0
= 184 12410
imp 12411 89
all 12412
imp 12413 89
imp 12414 396
all 12415
all 12416
+ 3623 0
s 12418
* 12419 5
s 12420
= 799 12421
imp 12422 89
all 12423
imp 12424 89
* 1 12421
+ 12426 127
= 17 12427
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 12425 12432
imp 12433 89
imp 12434 89
imp 12417 12435
imp 12436 89
imp 12437 89
imp 357 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
imp 12446 3010
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 3651 3693
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 119
imp 12451 12457
all 12458
all 12459
imp 331 12460
ind 3236
imp 3206 3553
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
imp 3231 2351
imp 12467 12468
imp 10992 1307
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
imp 12474 3889
imp 12475 89
imp 12476 89
imp 2103 12477
imp 12478 89
imp 12479 89
imp 10976 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
imp 2553 12485
imp 3902 298
imp 12487 89
imp 12486 12488
imp 12489 89
imp 12490 89
imp 7211 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 7211 3907
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12501 119
imp 12496 12502
all 12503
imp 7369 2129
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 7369 2156
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 12514 119
imp 12509 12515
all 12516
all 12517
spec 2166 309 3915
spec 12518 127 12519
spec 12504 5 12520
spec 12469 1 12521
imp 906 3553
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
+ 309 0
+ 2336 0
= 12529 1
= 1 2336
= 1132 3261
spec 66 127 3915
spec 12532 17 12533
refl 309
law 12535
subst 12531 309 2464 12534 12536
+ 2464 0
add0 2464
law 12539
= 12529 7106
refl 12528
law 12542
subst 12541 309 2464 12534 12543
subst 12530 12538 2464 12540 12544
subst 12530 2464 309 12537 12545
subst 12527 12528 309 12546 3915
mp 3656 12522 12547
mp 12456 12548 3915
intro 12549
intro 12550
gen 12551
gen 12552
intro 12553
mp 12461 12462 12554
+ 7176 857
= 184 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 396
all 12561
all 12562
+ 3615 653
s 12564
* 12565 5
s 12566
= 799 12567
imp 12568 89
all 12569
imp 12570 89
* 1 12567
+ 12572 127
= 17 12573
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 12571 12578
imp 12579 89
imp 12580 89
imp 12563 12581
imp 12582 89
imp 12583 89
imp 357 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 12592 3907
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
all 12598
+ 7334 1614
= 184 12600
imp 12601 89
all 12602
imp 12603 89
imp 12604 396
all 12605
all 12606
s 3106
* 12608 5
s 12609
= 799 12610
imp 12611 89
all 12612
imp 12613 89
* 1 12610
+ 12615 127
= 17 12616
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
imp 12614 12621
imp 12622 89
imp 12623 89
imp 12607 12624
imp 12625 89
imp 12626 89
imp 357 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 12635 1334
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
spec 1343 2337 3915
spec 12643 142 12644
+ 3623 697
= 12646 0
imp 12647 299
= 64 12370
imp 12649 89
imp 7259 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12647 89
imp 12656 3886
imp 3880 12657
imp 12658 89
imp 12655 12659
imp 12660 89
imp 12661 89
imp 12648 12662
imp 12663 89
imp 12664 89
imp 7243 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 2553 12670
imp 12671 7284
imp 12672 89
imp 12673 89
all 12674
= 12370 0
imp 12676 299
+ 3615 1660
= 64 12678
imp 12679 89
imp 1206 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 12676 89
imp 12686 1223
imp 1217 12687
imp 12688 89
imp 12685 12689
imp 12690 89
imp 12691 89
imp 12677 12692
imp 12693 89
imp 12694 89
imp 1174 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 1169 12700
imp 12701 1241
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
+ 2657 261
spec 1247 12707 3915
spec 12706 506 12708
= 127 17
= 13 127
imp 12635 5378
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
+ 7375 1816
= 184 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 396
all 12722
all 12723
s 12556
* 12725 5
s 12726
= 799 12727
imp 12728 89
all 12729
imp 12730 89
* 1 12727
+ 12732 127
= 17 12733
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
imp 12731 12738
imp 12739 89
imp 12740 89
imp 12724 12741
imp 12742 89
imp 12743 89
imp 357 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 7633
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 7410 4423
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
imp 12762 2351
imp 12757 12763
+ 7461 2563
= 184 12765
imp 12766 89
all 12767
imp 12768 89
imp 12769 396
all 12770
all 12771
s 12600
* 12773 5
s 12774
= 799 12775
imp 12776 89
all 12777
imp 12778 89
* 1 12775
+ 12780 127
= 17 12781
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
imp 12779 12786
imp 12787 89
imp 12788 89
imp 12772 12789
imp 12790 89
imp 12791 89
imp 357 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 4593
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 9064 119
imp 12805 12806
all 12807
= 3330 653
imp 12809 89
all 12810
imp 12811 89
= 3330 697
imp 12813 89
all 12814
imp 12815 89
= 5951 907
imp 12817 89
all 12818
imp 12819 89
= 5951 5
imp 12821 89
all 12822
imp 12823 89
imp 12824 12824
imp 12820 12825
= 5965 17
imp 12827 89
all 12828
imp 12829 89
= 5965 5
imp 12831 89
all 12832
imp 12833 89
imp 123 12834
imp 12830 12835
all 12836
spec 140 695 3915
spec 12837 695 12838
spec 12826 646 12839
spec 107 695 3915
mp 12816 12840 12841
+ 12256 1
= 12843 653
imp 12844 89
all 12845
imp 12846 89
= 3330 12256
imp 12848 89
all 12849
imp 12850 89
= 5951 7018
imp 12852 89
all 12853
imp 12854 89
+ 7018 1
= 12856 5
imp 12857 89
all 12858
imp 12859 89
imp 12860 12824
imp 12855 12861
spec 12837 918 12838
spec 12862 646 12863
spec 117 695 3915
mp 12851 12864 12865
mp 12847 12866 3915
mp 12812 12842 12867
mp 12812 3915 12868
spec 12808 5 12869
spec 12764 17 12870
mp 12716 12871 3915
mp 7374 12872 3915
subst 1163 5 17 12873 5130
= 128 127
imp 7694 12680
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12686 4212
imp 4206 12881
imp 12882 89
imp 12880 12883
imp 12884 89
imp 12885 89
imp 12677 12886
imp 12887 89
imp 12888 89
imp 7680 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 4139 12894
imp 12895 7716
imp 12896 89
imp 12897 206
= 249 697
imp 12899 89
all 12900
imp 12901 89
+ 3615 17
= 12903 0
imp 12904 299
+ 3105 127
= 64 12906
imp 12907 89
imp 7822 12908
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
imp 12904 89
imp 12914 4360
imp 4354 12915
imp 12916 89
imp 12913 12917
imp 12918 89
imp 12919 89
imp 12905 12920
imp 12921 89
imp 12922 89
imp 7806 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 4308 12928
imp 12929 7847
imp 12930 89
imp 12931 206
all 12932
imp 4462 12933
imp 253 12934
* 1614 127
+ 12936 17
= 12937 0
imp 12938 299
* 1816 142
+ 12940 127
= 64 12941
imp 12942 89
imp 7988 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12938 89
imp 12949 4572
imp 4566 12950
imp 12951 89
imp 12948 12952
imp 12953 89
imp 12954 89
imp 12939 12955
imp 12956 89
imp 12957 89
imp 7972 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 4520 12963
imp 12964 8013
imp 12965 89
imp 12966 206
all 12967
imp 4656 12968
imp 253 12969
all 12970
spec 3103 646 3915
spec 12971 506 12972
spec 12935 695 12973
spec 259 142 3915
mp 12902 12974 12975
mp 12847 12976 3915
spec 12898 1 12977
mp 12673 12978 3915
subst 3608 1 0 12979 5387
subst 12875 0 1 12980 10366
subst 12711 17 5 12874 12981
+ 3623 506
s 12983
= 12984 0
imp 12985 299
= 64 3116
imp 12987 89
imp 7259 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
imp 12985 89
imp 12994 3886
imp 3880 12995
imp 12996 89
imp 12993 12997
imp 12998 89
imp 12999 89
imp 12986 13000
imp 13001 89
imp 13002 89
imp 7243 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 2553 13008
imp 13009 7284
imp 13010 89
= 184 12773
imp 13012 89
all 13013
imp 13014 89
imp 13015 396
all 13016
all 13017
s 12608
* 13019 5
s 13020
= 799 13021
imp 13022 89
all 13023
imp 13024 89
* 1 13021
+ 13026 127
= 17 13027
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
imp 13025 13032
imp 13033 89
imp 13034 89
imp 13018 13035
imp 13036 89
imp 13037 89
imp 357 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 13046 4233
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
s 12717
= 184 13052
imp 13053 89
all 13054
imp 13055 89
imp 13056 396
all 13057
all 13058
s 12725
* 13060 5
s 13061
= 799 13062
imp 13063 89
all 13064
imp 13065 89
* 1 13062
+ 13067 127
= 17 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
imp 13066 13073
imp 13074 89
imp 13075 89
imp 13059 13076
imp 13077 89
imp 13078 89
imp 357 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 13087 6398
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
= 3116 0
imp 13093 299
= 64 12565
imp 13095 89
imp 7694 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13093 89
imp 13102 4212
imp 4206 13103
imp 13104 89
imp 13101 13105
imp 13106 89
imp 13107 89
imp 13094 13108
imp 13109 89
imp 13110 89
imp 7680 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 4139 13116
imp 13117 7716
imp 13118 89
imp 13119 7719
imp 13092 13120
imp 12757 13121
imp 12800 7759
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
s 12765
= 184 13128
imp 13129 89
all 13130
imp 13131 89
imp 13132 396
all 13133
all 13134
s 12773
* 13136 5
s 13137
= 799 13138
imp 13139 89
all 13140
imp 13141 89
* 1 13138
+ 13143 127
= 17 13144
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
imp 13142 13149
imp 13150 89
imp 13151 89
imp 13135 13152
imp 13153 89
imp 13154 89
imp 357 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 13163 4593
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
= 12565 0
imp 13169 299
= 64 12608
imp 13171 89
imp 7822 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
imp 13169 89
imp 13178 4360
imp 4354 13179
imp 13180 89
imp 13177 13181
imp 13182 89
imp 13183 89
imp 13170 13184
imp 13185 89
imp 13186 89
imp 7806 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 4308 13192
imp 13193 7847
imp 13194 89
imp 13195 7850
imp 13168 13196
imp 13127 13197
all 13198
+ 8578 3841
= 184 13200
imp 13201 89
all 13202
imp 13203 89
imp 13204 396
all 13205
all 13206
* 13052 5
s 13208
= 799 13209
imp 13210 89
all 13211
imp 13212 89
* 1 13209
+ 13214 127
= 17 13215
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
imp 13213 13220
imp 13221 89
imp 13222 89
imp 13207 13223
imp 13224 89
imp 13225 89
imp 357 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13234 7925
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
s 13200
= 184 13240
imp 13241 89
all 13242
imp 13243 89
imp 13244 396
all 13245
all 13246
s 13052
* 13248 5
s 13249
= 799 13250
imp 13251 89
all 13252
imp 13253 89
* 1 13250
+ 13255 127
= 17 13256
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 13254 13261
imp 13262 89
imp 13263 89
imp 13247 13264
imp 13265 89
imp 13266 89
imp 357 13267
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
imp 13275 4753
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
= 12608 0
imp 13281 299
= 64 12725
imp 13283 89
imp 7988 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 13281 89
imp 13290 4572
imp 4566 13291
imp 13292 89
imp 13289 13293
imp 13294 89
imp 13295 89
imp 13282 13296
imp 13297 89
imp 13298 89
imp 7972 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 4520 13304
imp 13305 8013
imp 13306 89
imp 13307 3045
imp 13280 13308
imp 13239 13309
all 13310
all 13311
+ 9120 4151
= 184 13313
imp 13314 89
all 13315
imp 13316 89
imp 13317 396
all 13318
all 13319
* 13128 5
s 13321
= 799 13322
imp 13323 89
all 13324
imp 13325 89
* 1 13322
+ 13327 127
= 17 13328
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 13326 13333
imp 13334 89
imp 13335 89
imp 13320 13336
imp 13337 89
imp 13338 89
imp 357 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 13347 2947
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
s 13313
= 184 13353
imp 13354 89
all 13355
imp 13356 89
imp 13357 396
all 13358
all 13359
s 13128
* 13361 5
s 13362
= 799 13363
imp 13364 89
all 13365
imp 13366 89
* 1 13363
+ 13368 127
= 17 13369
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
imp 13367 13374
imp 13375 89
imp 13376 89
imp 13360 13377
imp 13378 89
imp 13379 89
imp 357 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
all 13386
imp 13387 89
imp 13388 3010
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
= 12725 0
imp 13394 299
= 64 12773
imp 13396 89
imp 1644 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 13394 89
imp 13403 1652
imp 1613 13404
imp 13405 89
imp 13402 13406
imp 13407 89
imp 13408 89
imp 13395 13409
imp 13410 89
imp 13411 89
imp 1943 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 2101 13417
imp 13418 3042
imp 13419 89
imp 13420 3045
imp 13393 13421
imp 13352 13422
all 13423
all 13424
all 13425
+ 2698 142
spec 3052 13427 3915
spec 13426 646 13428
spec 13312 5 13429
spec 13199 127 13430
spec 13122 1 13431
mp 12716 13432 3915
+ 2698 695
s 13427
= 12646 1
* 506 646
+ 142 13437
+ 51 13438
= 1 12984
= 12984 1
+ 13438 51
* 646 653
+ 506 13443
+ 13444 51
= 13445 1
+ 51 13437
+ 142 13447
spec 9659 13437 9665
+ 13437 51
+ 142 13450
+ 13443 51
+ 506 13452
= 13453 1708
+ 13443 1
+ 1 13443
= 13455 13456
spec 15 13437 3915
spec 13457 51 13458
refl 13451
law 13460
subst 13454 13450 13447 13459 13461
+ 13444 1
+ 506 13455
= 13463 13464
+ 8272 1
= 13466 9660
all 13467
spec 23 142 3915
spec 13468 13437 13469
spec 13465 51 13470
subst 13446 13451 13448 13462 13471
subst 13446 13448 13439 13449 13472
s 13438
= 1 13445
+ 13438 0
s 13476
+ 13444 0
s 13478
= 13479 208
add0 13438
law 13481
refl 13477
law 13483
subst 13480 13476 13438 13482 13484
addS 13438 0
law 13486
subst 13446 13477 13474 13485 13487
refl 13442
law 13489
subst 13475 13442 13474 13488 13490
= 12984 208
= 12983 1
+ 13437 142
spec 13457 142 13458
= 12983 6175
= 2601 10180
spec 66 646 3915
spec 13497 506 13498
refl 13427
law 13500
subst 13496 2698 13437 13499 13501
subst 13493 13494 13438 13495 13502
refl 13435
law 13504
subst 13492 13427 13438 13503 13505
subst 13441 13474 13442 13491 13506
subst 13441 13442 13439 13473 13507
subst 13440 13435 13439 13508 13505
+ 13437 9609
+ 13443 8152
= 13511 1
+ 51 13494
+ 13443 506
+ 51 13514
= 13515 249
refl 13513
law 13517
subst 13516 13494 13438 13495 13518
+ 13443 249
+ 51 13455
= 13520 13521
* 653 824
+ 13523 8
+ 13523 1
+ 5 13525
= 13524 13526
all 13527
spec 34 13437 3915
spec 13528 51 13529
spec 13522 142 13530
subst 13512 13513 13439 13519 13531
+ 13437 695
+ 13443 697
= 13534 13455
= 697 1
= 1 8194
= 8194 1
+ 142 0
s 13539
= 8202 208
add0 142
law 13542
refl 13540
law 13544
subst 13541 13539 142 13543 13545
addS 142 0
law 13547
subst 13538 13540 695 13546 13548
refl 9599
law 13550
subst 13537 9599 695 13549 13551
subst 13536 9599 9609 9625 13552
refl 13533
law 13554
subst 13535 695 9609 13553 13555
+ 1 697
= 12646 13557
refl 13434
law 13559
subst 13558 2698 13437 13499 13560
subst 13436 13533 13510 13556 13561
subst 13436 13510 13439 13532 13562
subst 13436 13439 13435 13509 13563
subst 6816 13434 13435 13564 3915
mp 13051 13433 13565
subst 4274 13434 13435 13564 3915
mp 13011 13566 13567
subst 6122 8 17 12982 13568
mp 12710 3915 13569
intro 13570
gen 13571
mp 12675 12709 13572
intro 13573
dne 13574
mp 37 3915 13575
intro 13576
gen 13577
mp 12599 12645 13578
intro 13579
dne 13580
intro 13581
intro 13582
gen 13583
gen 13584
intro 13585
intro 13586
gen 13587
mp 12409 12555 13588
gen 13589
gen 13590
mp 3239 12355 13591
intro 13592
= 420 583
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
= 59 2337
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
= 3072 0
imp 13604 299
= 64 13427
imp 13606 89
imp 1206 13607
imp 13608 89
imp 13609 89
all 13610
imp 13611 89
imp 13604 89
imp 13613 1223
imp 1217 13614
imp 13615 89
imp 13612 13616
imp 13617 89
imp 13618 89
imp 13605 13619
imp 13620 89
imp 13621 89
imp 1174 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 1169 13627
imp 13628 1241
imp 13629 89
imp 13630 206
all 13631
imp 13603 13632
spec 3064 284 3915
spec 13633 17 13634
imp 769 201
imp 2393 13636
spec 4027 17 4028
spec 13637 1 13638
mp 283 13639 3915
imp 207 769
imp 1136 13641
spec 3068 17 3915
spec 13642 1 13643
= 420 309
imp 13645 89
all 13646
imp 13647 89
= 1132 2336
imp 13649 89
all 13650
imp 13651 89
+ 2336 5
= 1132 13653
imp 13654 89
all 13655
imp 13656 89
imp 13657 1136
imp 13652 13658
= 1647 18
imp 13660 89
all 13661
imp 13662 89
imp 13663 1651
imp 1740 13664
all 13665
spec 2222 17 3915
spec 13666 69 13667
spec 13659 1 13668
= 69 69
spec 13646 5 3915
refl 69
law 13672
mp 13670 13671 13673
intro 13674
mp 13648 13669 13675
mp 13597 13676 3915
mp 1222 13644 13677
spec 9566 1 9567
mp 253 13679 3915
mp 5075 13680 5720
intro 13681
mp 207 13678 13682
mp 136 13640 13683
mp 195 4014 13684
intro 13685
mp 13598 13635 13686
intro 13687
intro 13688
gen 13689
gen 13690
gen 13691
mp 3104 13593 13692
intro 13693
all 3710
imp 13695 89
= 128 163
imp 13697 89
all 13698
imp 13699 89
= 143 161
imp 13701 89
all 13702
imp 13703 89
= 162 5
imp 13705 89
all 13706
imp 13707 89
imp 13708 769
imp 13704 13709
= 1708 17
imp 13711 89
all 13712
imp 13713 89
= 1708 5
imp 13715 89
all 13716
imp 13717 89
imp 123 13718
imp 13714 13719
all 13720
spec 140 17 3915
spec 13721 70 13722
spec 13710 5 13723
= 143 2273
imp 13725 89
all 13726
imp 13727 89
imp 253 13728
spec 438 17 3915
spec 13729 1 13730
spec 5078 1 5079
mp 112 13732 4032
subst 206 0 1 3915 5084
mp 206 3915 13734
intro 13735
mp 5076 13733 13736
mp 253 13731 13737
mp 13700 13724 13738
= 163 1
imp 13740 13708
spec 125 70 3915
spec 13741 5 13742
mp 1386 13743 3915
mp 13696 13739 13744
intro 13745
= 163 420
refl 70
law 13748
subst 13747 1 0 3915 13749
subst 13740 7162 0 7164 13750
= 1 163
subst 13752 70 5 3915 13749
subst 2351 70 0 13751 13753
mp 299 3915 13754
intro 13755
mp 207 13746 13756
mp 132 3915 13757
intro 13758
gen 13759
mp 1388 3915 13760
intro 13761
dne 13762
intro 13763
intro 13764
gen 13765
gen 13766
mp 3069 13694 13767
intro 13768
mp 1242 3915 5561
intro 13770
dne 13771
mp 1239 13772 3915
mp 206 3915 13773
intro 13774
imp 2004 206
= 70 127
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
imp 3938 206
all 13782
imp 1223 13783
spec 3058 5 3915
spec 13784 17 13785
mp 13781 13786 3915
spec 13776 1 13787
mp 1238 3915 3915
intro 13789
intro 13790
mp 1242 3915 13791
intro 13792
dne 13793
mp 1169 13794 3915
mp 1237 13788 13795
mp 206 3915 13796
intro 13797
mp 1239 13775 13798
intro 13799
dne 13800
intro 13801
gen 13802
intro 13803
gen 13804
gen 13805
mp 3065 13769 13806
intro 13807
imp 1068 1778
imp 298 1778
imp 361 1089
all 13811
all 13812
imp 13813 1426
imp 13814 89
imp 13815 89
imp 357 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
= 1465 127
imp 13825 89
imp 13824 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 2299 89
imp 1131 13832
imp 1130 13833
imp 13834 89
imp 13831 13835
imp 13836 89
imp 13837 89
imp 13810 13838
imp 13839 89
imp 13840 89
imp 13809 13841
imp 13842 89
imp 1712 1778
imp 1175 1778
imp 361 1630
all 13846
all 13847
imp 13848 1426
imp 13849 89
imp 13850 89
imp 357 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 1208
imp 13860 89
imp 13861 89
all 13862
imp 13863 89
imp 13864 1931
imp 13865 89
imp 13866 89
imp 13845 13867
imp 13868 89
imp 13869 89
imp 13844 13870
imp 13871 89
imp 13872 298
imp 1752 13873
= 1465 646
imp 13875 89
imp 3531 13876
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
= 2601 127
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
imp 2555 13886
imp 2542 13887
imp 13888 89
imp 13881 13889
imp 13890 89
imp 13891 89
imp 12063 13892
imp 13893 89
imp 13894 89
imp 3517 13895
imp 13896 89
= 142 5
imp 3393 13898
imp 13897 13899
all 13900
all 13901
imp 4453 1175
= 1465 653
imp 13904 89
imp 10992 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
= 3881 127
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 10756 13915
imp 3880 13916
imp 13917 89
imp 13910 13918
imp 13919 89
imp 13920 89
imp 13903 13921
imp 13922 89
imp 13923 89
imp 10976 13924
imp 13925 89
imp 10767 1915
imp 13926 13927
all 13928
all 13929
all 13930
imp 5356 1848
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 1858 11339
imp 4206 13937
imp 13938 89
imp 13936 13939
imp 13940 89
imp 13941 89
imp 1815 13942
imp 13943 89
imp 13944 89
imp 5342 13945
imp 13946 89
imp 7694 1893
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 1858 4212
imp 4206 13953
imp 13954 89
imp 13952 13955
imp 13956 89
imp 13957 89
imp 1877 13958
imp 13959 89
imp 13960 89
imp 7680 13961
imp 13962 89
imp 13963 1915
imp 13947 13964
all 13965
all 13966
all 13967
all 13968
spec 1922 127 3915
spec 13969 17 13970
spec 13931 5 13971
spec 13902 1 13972
spec 1918 0 13973
spec 13874 17 13974
mp 1148 13975 3915
intro 5084
mp 13809 3915 13977
mp 13810 3915 13977
imp 361 1192
all 13980
all 13981
imp 13982 400
imp 13983 89
imp 13984 89
imp 357 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
all 13991
imp 13992 89
= 4938 17
imp 13994 89
imp 13993 13995
imp 13996 89
spec 13829 51 3915
spec 982 127 3915
mp 13993 3915 13999
spec 56 17 3915
mp 13994 14000 14001
intro 14002
mp 13997 13998 14003
intro 14004
mp 13831 3915 14005
intro 3947
mp 13834 14006 14007
intro 14008
mp 13837 13979 14009
intro 14010
mp 13840 13978 14011
intro 14012
mp 13843 13976 14013
mp 299 3915 14014
intro 14015
gen 14016
mp 1150 3915 14017
intro 14018
dne 14019
intro 14020
gen 14021
intro 14022
gen 14023
gen 14024
mp 3059 13808 14025
intro 14026
= 17 150
imp 7591 3553
imp 14029 89
imp 14030 89
all 14031
= 127 148
= 1 5890
spec 9623 17 9624
refl 148
law 14036
subst 14034 148 6120 14035 14037
imp 2560 2554
imp 298 2554
imp 4150 2579
all 14041
all 14042
imp 14043 4186
imp 14044 89
imp 14045 89
imp 357 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
all 14052
imp 14053 89
imp 14054 1121
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 5644
imp 14060 89
imp 14061 89
imp 14040 14062
imp 14063 89
imp 14064 89
imp 14039 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
imp 2833 14070
imp 2835 1814
imp 14072 89
imp 14071 14073
imp 14074 89
imp 7289 1175
imp 2593 7292
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 7298 2642
imp 2542 14082
imp 14083 89
imp 14081 14084
imp 14085 89
imp 14086 89
imp 14076 14087
imp 14088 89
imp 14089 89
imp 2561 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 2833 14095
imp 14096 2837
imp 14097 89
* 1660 17
= 14099 0
imp 14100 1814
* 2871 127
= 64 14102
imp 14103 89
imp 3531 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14100 89
imp 14110 2642
imp 2542 14111
imp 14112 89
imp 14109 14113
imp 14114 89
imp 14115 89
imp 14101 14116
imp 14117 89
imp 14118 89
imp 3517 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 2833 14124
imp 14125 3550
imp 14126 89
= 14102 0
imp 14128 2554
* 3479 142
= 64 14130
imp 14131 89
imp 12097 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 14128 89
imp 14138 3886
imp 3880 14139
imp 14140 89
imp 14137 14141
imp 14142 89
imp 14143 89
imp 14129 14144
imp 14145 89
imp 14146 89
imp 12082 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 2553 14152
imp 3902 1814
imp 14154 89
imp 14153 14155
imp 14156 89
imp 7807 1814
imp 4101 7824
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
imp 7830 3886
imp 3880 14164
imp 14165 89
imp 14163 14166
imp 14167 89
imp 14168 89
imp 14158 14169
imp 14170 89
imp 14171 89
imp 4087 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
imp 2553 14177
imp 14178 4120
imp 14179 89
imp 7259 1208
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 1218 3886
imp 3880 14186
imp 14187 89
imp 14185 14188
imp 14189 89
imp 14190 89
imp 1176 14191
imp 14192 89
imp 14193 89
imp 7243 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 2553 14199
imp 14200 7284
imp 14201 89
= 142 128
imp 14202 14203
imp 14180 14204
imp 14157 14205
= 14130 0
imp 14207 4453
* 2953 506
= 64 14209
imp 14210 89
imp 8340 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
imp 14207 89
imp 14217 4212
imp 4206 14218
imp 14219 89
imp 14216 14220
imp 14221 89
imp 14222 89
imp 14208 14223
imp 14224 89
imp 14225 89
imp 8326 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
imp 4139 14231
imp 14232 8359
imp 14233 89
imp 7973 298
imp 4253 7990
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 7996 4212
imp 4206 14241
imp 14242 89
imp 14240 14243
imp 14244 89
imp 14245 89
imp 14235 14246
imp 14247 89
imp 14248 89
imp 4239 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 4139 14254
imp 14255 4272
imp 14256 89
imp 13963 89
all 14258
imp 14259 89
imp 4139 14260
imp 14261 7716
imp 14262 89
= 506 8
imp 14263 14264
imp 14257 14265
imp 14234 14266
all 14267
= 14209 0
imp 14269 1175
* 7509 646
= 64 14271
imp 14272 89
imp 4345 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 14269 89
imp 14279 4360
imp 4354 14280
imp 14281 89
imp 14278 14282
imp 14283 89
imp 14284 89
imp 14270 14285
imp 14286 89
imp 14287 89
imp 4314 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
imp 4308 14293
imp 14294 4378
imp 14295 89
imp 8101 298
imp 4401 8104
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 8110 4360
imp 4354 14303
imp 14304 89
imp 14302 14305
imp 14306 89
imp 14307 89
imp 14297 14308
imp 14309 89
imp 14310 89
imp 4387 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 4308 14316
imp 14317 4420
imp 14318 89
imp 4308 10890
imp 14320 7847
imp 14321 89
imp 14322 2810
imp 14319 14323
imp 14296 14324
all 14325
all 14326
* 7509 142
= 14328 0
imp 14329 1175
* 7639 506
= 64 14331
imp 14332 89
imp 4557 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 14329 89
imp 14339 4572
imp 4566 14340
imp 14341 89
imp 14338 14342
imp 14343 89
imp 14344 89
imp 14330 14345
imp 14346 89
imp 14347 89
imp 4526 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
imp 4520 14353
imp 14354 4590
imp 14355 89
= 7509 0
imp 14357 298
= 64 7639
imp 14359 89
imp 4613 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14357 89
imp 14366 4572
imp 4566 14367
imp 14368 89
imp 14365 14369
imp 14370 89
imp 14371 89
imp 14358 14372
imp 14373 89
imp 14374 89
imp 4599 14375
imp 14376 89
imp 14377 89
all 14378
imp 14379 89
imp 4520 14380
imp 14381 4632
imp 14382 89
imp 7988 1893
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 1858 4572
imp 4566 14389
imp 14390 89
imp 14388 14391
imp 14392 89
imp 14393 89
imp 1877 14394
imp 14395 89
imp 14396 89
imp 7972 14397
imp 14398 89
imp 14399 89
all 14400
imp 14401 89
imp 4520 14402
imp 14403 8013
imp 14404 89
imp 14405 2810
imp 14383 14406
imp 14356 14407
all 14408
all 14409
all 14410
imp 207 14411
imp 7298 14412
imp 4717 2737
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 2706 4732
imp 4726 14419
imp 14420 89
imp 14418 14421
imp 14422 89
imp 14423 89
imp 2735 14424
imp 14425 89
imp 14426 89
imp 4686 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
imp 4680 14432
imp 14433 4750
imp 14434 89
imp 4773 2759
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 2555 4732
imp 4726 14441
imp 14442 89
imp 14440 14443
imp 14444 89
imp 14445 89
imp 2757 14446
imp 14447 89
imp 14448 89
imp 4759 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 4680 14454
imp 14455 4792
imp 14456 89
imp 4680 11243
imp 14458 8744
imp 14459 89
imp 14460 2810
imp 14457 14461
imp 14435 14462
all 14463
all 14464
all 14465
imp 207 14466
imp 1313 14467
all 14468
spec 2859 506 3915
spec 14469 907 14470
spec 14413 5 14471
mp 7267 14472 9576
spec 9566 5 9567
= 696 4172
imp 14475 89
all 14476
imp 14477 89
+ 4177 142
= 17 14479
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
imp 14478 14484
imp 14485 89
imp 14486 89
imp 4286 14487
imp 14488 89
imp 14489 89
imp 357 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 4509 253
spec 2862 646 3915
spec 14499 5 14500
mp 14498 14501 3915
mp 331 14474 14502
mp 5069 14503 5131
intro 14504
mp 1313 14473 14505
spec 14327 127 14506
spec 14268 17 14507
spec 14206 142 14508
imp 12097 1307
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
imp 14514 3889
imp 14515 89
imp 14516 89
imp 4146 14517
imp 14518 89
imp 14519 89
imp 12082 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 2553 14525
imp 14526 14155
imp 14527 89
s 14130
+ 14529 1
= 14530 7566
imp 14531 89
all 14532
imp 14533 89
+ 7571 14130
= 17 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 14534 14540
imp 14541 89
imp 14542 89
imp 7563 14543
imp 14544 89
imp 14545 89
imp 357 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
= 696 7649
imp 14555 89
all 14556
imp 14557 89
+ 7654 142
= 17 14559
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 14558 14564
imp 14565 89
imp 14566 89
imp 7646 14567
imp 14568 89
imp 14569 89
imp 357 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 7674 119
imp 14578 14579
= 696 7775
imp 14581 89
all 14582
imp 14583 89
+ 7780 142
= 17 14585
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
imp 14584 14590
imp 14591 89
imp 14592 89
imp 7772 14593
imp 14594 89
imp 14595 89
imp 357 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
imp 7800 119
imp 14604 14605
all 14606
spec 2079 907 3915
spec 14607 1 14608
spec 14580 1256 14609
mp 7591 14610 3915
* 2953 127
s 14612
+ 14613 1
= 14614 7649
imp 14615 89
all 14616
imp 14617 89
+ 7654 14612
= 17 14619
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
imp 14618 14624
imp 14625 89
imp 14626 89
imp 7646 14627
imp 14628 89
imp 14629 89
imp 357 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 4509 14638
spec 947 646 3915
spec 14639 5 14640
mp 14498 14641 3915
mp 14554 14611 14642
subst 14528 1 1256 14643 3915
mp 14127 14509 14644
mp 14098 14645 3915
mp 14075 14646 3915
subst 6122 6120 148 14038 14647
intro 14648
mp 3552 3915 3915
intro 14650
intro 14651
mp 14029 3915 14652
intro 14653
dne 14654
mp 3552 14649 14655
intro 14656
mp 7591 3915 3915
intro 14658
intro 14659
mp 14029 3915 14660
intro 14661
dne 14662
mp 7591 14657 14663
intro 14664
mp 14030 14665 3915
mp 14033 3915 14666
intro 14667
gen 14668
mp 14032 3915 14669
intro 14670
dne 14671
intro 14672
mp 2946 3915 3915
intro 14674
intro 14675
mp 2948 3915 14676
intro 14677
dne 14678
mp 2946 14673 14679
intro 14680
mp 2898 3915 3915
intro 14682
intro 14683
mp 2948 3915 14684
intro 14685
dne 14686
mp 2898 14681 14687
intro 14688
mp 2949 14689 3915
mp 14028 3915 14690
intro 14691
gen 14692
mp 2951 3915 14693
intro 14694
dne 14695
intro 14696
intro 14697
intro 14698
gen 14699
gen 14700
gen 14701
gen 14702
gen 14703
mp 3053 14027 14704
intro 14705
imp 2039 253
all 14707
imp 2862 14708
all 14709
imp 2026 253
all 14711
ind 2862
spec 2027 1 3915
mp 2026 14714 3915
subst 3608 1 51 14715 5387
spec 259 0 3915
subst 253 51 1 14716 14717
intro 14718
gen 14719
mp 14712 14713 14720
imp 12252 396
all 14722
all 14723
imp 14724 12272
imp 14725 89
imp 14726 89
imp 357 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
= 5 266
imp 14736 89
imp 1282 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 14735 14742
spec 2063 5 3915
spec 14743 1 14744
mp 2039 14745 3915
subst 1163 5 2054 3915 5130
= 249 261
imp 14748 89
all 14749
imp 14750 89
= 249 695
imp 14752 89
all 14753
imp 14754 89
= 249 702
imp 14756 89
all 14757
imp 14758 89
imp 253 14759
imp 14755 14760
spec 418 183 3915
spec 14761 1 14762
spec 259 17 3915
mp 14751 14763 14764
imp 1282 253
spec 14766 1 3915
mp 2053 14767 3915
mp 253 14765 14768
subst 253 2054 5 14747 14769
intro 14770
mp 2055 3915 3915
intro 14772
intro 14773
mp 2057 3915 14774
intro 14775
dne 14776
mp 2055 14771 14777
intro 14778
mp 2053 3915 3915
intro 14780
intro 14781
mp 2057 3915 14782
intro 14783
dne 14784
mp 2053 14779 14785
intro 14786
mp 2058 14787 3915
mp 331 3915 14788
intro 14789
gen 14790
mp 2060 14746 14791
intro 14792
dne 14793
intro 14794
gen 14795
intro 14796
gen 14797
mp 14710 14721 14798
mp 2863 14706 14799
intro 14800
= 1 18
= 13 0
mp 2841 3915 3915
intro 14804
intro 14805
mp 2843 3915 14806
intro 14807
dne 14808
mp 2835 14809 3915
subst 1163 5 0 14810 5130
mp 2846 3915 3915
intro 14812
intro 14813
mp 2848 3915 14814
intro 14815
dne 14816
mp 2835 14817 3915
subst 3608 1 0 14818 5387
subst 5389 0 1 14819 5391
subst 14803 0 5 14811 14820
refl 8
law 14822
subst 14802 8 0 14821 14823
mp 2836 3915 3915
intro 14825
intro 14826
mp 2838 3915 14827
intro 14828
dne 14829
mp 2835 14830 3915
subst 5327 0 8 14824 14831
mp 2810 3915 14832
intro 14833
imp 10667 1814
imp 4101 10670
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 10676 3886
imp 3880 14841
imp 14842 89
imp 14840 14843
imp 14844 89
imp 14845 89
imp 14835 14846
imp 14847 89
imp 14848 89
imp 4087 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 10992 10750
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
imp 14859 10759
imp 14860 89
imp 14861 89
imp 13903 14862
imp 14863 89
imp 14864 89
imp 10976 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
imp 7259 2759
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 2555 3886
imp 3880 14876
imp 14877 89
imp 14875 14878
imp 14879 89
imp 14880 89
imp 3380 14881
imp 14882 89
imp 14883 89
imp 7243 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
= 127 25
imp 14889 14890
imp 14870 14891
imp 14854 14892
= 3623 0
imp 14894 2554
= 64 3114
imp 14896 89
imp 4197 14897
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
imp 14894 89
imp 14903 4212
imp 4206 14904
imp 14905 89
imp 14902 14906
imp 14907 89
imp 14908 89
imp 14895 14909
imp 14910 89
imp 14911 89
imp 4145 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 4647 298
imp 4253 10813
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 14923 10822
imp 14924 89
imp 14925 89
imp 14918 14926
imp 14927 89
imp 14928 89
imp 4239 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 7694 10750
imp 14935 89
imp 14936 89
all 14937
imp 14938 89
imp 10756 4212
imp 4206 14940
imp 14941 89
imp 14939 14942
imp 14943 89
imp 14944 89
imp 10748 14945
imp 14946 89
imp 14947 89
imp 7680 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
= 142 8
imp 14953 14954
imp 14934 14955
imp 14917 14956
all 14957
= 3114 0
imp 14959 1175
= 64 3615
imp 14961 89
imp 4345 14962
imp 14963 89
imp 14964 89
all 14965
imp 14966 89
imp 14959 89
imp 14968 4360
imp 4354 14969
imp 14970 89
imp 14967 14971
imp 14972 89
imp 14973 89
imp 14960 14974
imp 14975 89
imp 14976 89
imp 4314 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 6865 298
= 64 857
imp 14984 89
imp 4401 14985
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
imp 11406 4360
imp 4354 14991
imp 14992 89
imp 14990 14993
imp 14994 89
imp 14995 89
imp 14983 14996
imp 14997 89
imp 14998 89
imp 4387 14999
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
imp 7822 10813
imp 15005 89
imp 15006 89
all 15007
imp 15008 89
imp 10819 4360
imp 4354 15010
imp 15011 89
imp 15009 15012
imp 15013 89
imp 15014 89
imp 10811 15015
imp 15016 89
imp 15017 89
imp 7806 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 15023 2810
imp 15004 15024
imp 14982 15025
all 15026
all 15027
* 857 142
= 15029 0
imp 15030 1175
* 1614 506
= 64 15032
imp 15033 89
imp 4557 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15030 89
imp 15040 4572
imp 4566 15041
imp 15042 89
imp 15039 15043
imp 15044 89
imp 15045 89
imp 15031 15046
imp 15047 89
imp 15048 89
imp 4526 15049
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
imp 11512 298
= 64 1614
imp 15056 89
imp 4613 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 11513 4572
imp 4566 15063
imp 15064 89
imp 15062 15065
imp 15066 89
imp 15067 89
imp 15055 15068
imp 15069 89
imp 15070 89
imp 4599 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 14402 2810
imp 15076 15077
imp 15054 15078
all 15079
all 15080
all 15081
imp 207 15082
imp 2555 15083
imp 2553 15084
imp 11243 2810
imp 14454 15086
imp 14432 15087
all 15088
all 15089
all 15090
imp 207 15091
imp 1313 15092
imp 4139 15093
all 15094
spec 2821 506 3915
spec 15095 142 15096
spec 15085 127 15097
mp 2833 15098 3915
mp 1858 15099 3915
mp 1218 15100 3915
spec 15028 17 15101
spec 14958 5 15102
spec 14893 1 15103
mp 2834 3915 3915
intro 15105
intro 15106
mp 2838 3915 15107
intro 15108
dne 15109
mp 2833 15110 3915
mp 2756 15104 15111
mp 2840 3915 3915
intro 15113
intro 15114
mp 2843 3915 15115
intro 15116
dne 15117
mp 2833 15118 3915
mp 2778 15112 15119
mp 2845 3915 3915
intro 15121
intro 15122
mp 2848 3915 15123
intro 15124
dne 15125
mp 2833 15126 3915
mp 2809 15120 15127
mp 2810 3915 15128
intro 15129
mp 2835 14834 15130
intro 15131
dne 15132
intro 15133
intro 15134
intro 15135
gen 15136
gen 15137
gen 15138
intro 15139
intro 15140
gen 15141
gen 15142
gen 15143
mp 2860 14801 15144
intro 15145
= 127 18
imp 3871 2759
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
imp 15152 14878
imp 15153 89
imp 15154 89
imp 2757 15155
imp 15156 89
imp 15157 89
imp 3840 15158
imp 15159 89
imp 15160 89
all 15161
= 142 2654
imp 14959 299
imp 7822 14962
imp 15165 89
imp 15166 89
all 15167
imp 15168 89
imp 15169 14971
imp 15170 89
imp 15171 89
imp 15164 15172
imp 15173 89
imp 15174 89
imp 7806 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
= 1 8965
imp 15180 15181
imp 3839 2655
imp 10667 2655
imp 2664 3857
all 15185
all 15186
imp 15187 2685
imp 15188 89
imp 15189 89
imp 357 15190
imp 15191 89
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
= 2697 3623
imp 15199 89
imp 15198 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
= 3881 69
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
imp 10676 15210
imp 3880 15211
imp 15212 89
imp 15205 15213
imp 15214 89
imp 15215 89
imp 15184 15216
imp 15217 89
imp 15218 89
imp 15183 15219
imp 15220 89
= 8965 0
imp 4144 15222
imp 14894 15222
+ 1614 857
= 184 15225
imp 15226 89
all 15227
imp 15228 89
imp 15229 4167
all 15230
all 15231
+ 824 653
s 15233
* 15234 5
s 15235
= 799 15236
imp 15237 89
all 15238
imp 15239 89
* 1 15236
+ 15241 127
= 17 15242
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
imp 15240 15247
imp 15248 89
imp 15249 89
imp 15232 15250
imp 15251 89
imp 15252 89
imp 357 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 15258 89
all 15259
imp 15260 89
imp 15261 14897
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 15266 14906
imp 15267 89
imp 15268 89
imp 15224 15269
imp 15270 89
imp 15271 89
imp 15223 15272
imp 15273 89
= 3615 0
imp 15275 299
= 64 3105
imp 15277 89
imp 7988 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
imp 15275 89
imp 15284 4572
imp 4566 15285
imp 15286 89
imp 15283 15287
imp 15288 89
imp 15289 89
imp 15276 15290
imp 15291 89
imp 15292 89
imp 7972 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
= 1 8969
imp 15298 15299
all 15300
imp 15274 15301
= 3105 0
imp 15303 299
= 64 7176
imp 15305 89
imp 8722 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 15303 89
imp 15312 4732
imp 4726 15313
imp 15314 89
imp 15311 15315
imp 15316 89
imp 15317 89
imp 15304 15318
imp 15319 89
imp 15320 89
imp 8708 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15326 1163
all 15327
imp 15177 15328
all 15329
imp 7988 1121
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
imp 1131 4572
imp 4566 15336
imp 15337 89
imp 15335 15338
imp 15339 89
imp 15340 89
imp 300 15341
imp 15342 89
imp 15343 89
imp 7972 15344
imp 15345 89
imp 6602 299
imp 1073 6620
all 15348
all 15349
imp 15350 1108
imp 15351 89
imp 15352 89
imp 357 15353
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 15361 1893
imp 15362 89
imp 15363 89
all 15364
imp 15365 89
imp 1858 6649
imp 6643 15367
imp 15368 89
imp 15366 15369
imp 15370 89
imp 15371 89
imp 1877 15372
imp 15373 89
imp 15374 89
imp 15347 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
imp 15380 1163
all 15381
imp 15346 15382
all 15383
all 15384
spec 2176 653 3915
spec 15385 2698 15386
spec 15330 2654 15387
spec 15302 59 15388
imp 10992 11279
imp 15390 89
imp 15391 89
all 15392
imp 15393 89
imp 15394 11292
imp 15395 89
imp 15396 89
imp 13903 15397
imp 15398 89
imp 15399 89
imp 10976 15400
imp 15401 89
imp 4647 1814
imp 6137 11329
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
imp 15408 11342
imp 15409 89
imp 15410 89
imp 15403 15411
imp 15412 89
imp 15413 89
imp 6123 15414
imp 15415 89
imp 5356 10750
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 15421 14942
imp 15422 89
imp 15423 89
imp 13903 15424
imp 15425 89
imp 15426 89
imp 5342 15427
imp 15428 89
* 1 163
= 15430 3114
imp 15431 89
imp 15261 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
= 4207 163
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
imp 14903 15442
imp 4206 15443
imp 15444 89
imp 15437 15445
imp 15446 89
imp 15447 89
imp 15224 15448
imp 15449 89
imp 15450 89
imp 15223 15451
imp 15452 89
imp 15429 15453
imp 15416 15454
imp 10756 15455
imp 10819 15456
imp 4308 15457
imp 6865 2554
= 1729 857
imp 15460 89
imp 7425 15461
imp 15462 89
imp 15463 89
all 15464
imp 15465 89
= 4355 17
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
imp 11406 15471
imp 4354 15472
imp 15473 89
imp 15466 15474
imp 15475 89
imp 15476 89
imp 15459 15477
imp 15478 89
imp 15479 89
imp 7411 15480
imp 15481 89
imp 7611 10813
imp 15483 89
imp 15484 89
all 15485
imp 15486 89
imp 15487 15012
imp 15488 89
imp 15489 89
imp 15403 15490
imp 15491 89
imp 15492 89
imp 7597 15493
imp 15494 89
= 8969 0
imp 4313 15496
imp 14959 15496
+ 1816 1614
= 184 15499
imp 15500 89
all 15501
imp 15502 89
imp 15503 4331
all 15504
all 15505
s 2660
* 15507 5
s 15508
= 799 15509
imp 15510 89
all 15511
imp 15512 89
* 1 15509
+ 15514 127
= 17 15515
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
imp 15513 15520
imp 15521 89
imp 15522 89
imp 15506 15523
imp 15524 89
imp 15525 89
imp 357 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
= 2697 3615
imp 15535 89
imp 15534 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
= 4355 69
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
imp 14968 15546
imp 4354 15547
imp 15548 89
imp 15541 15549
imp 15550 89
imp 15551 89
imp 15498 15552
imp 15553 89
imp 15554 89
imp 15497 15555
imp 15556 89
imp 15495 15557
imp 15482 15558
imp 10819 15559
imp 11406 15560
imp 4520 15561
all 15562
imp 4525 4453
imp 11512 4453
imp 4479 4543
all 15566
all 15567
imp 15568 4498
imp 15569 89
imp 15570 89
imp 357 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
= 1729 1614
imp 15580 89
imp 15579 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
= 4567 17
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 11513 15591
imp 4566 15592
imp 15593 89
imp 15586 15594
imp 15595 89
imp 15596 89
imp 15565 15597
imp 15598 89
imp 15599 89
imp 15564 15600
imp 15601 89
imp 4613 14985
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
imp 11406 4572
imp 4566 15608
imp 15609 89
imp 15607 15610
imp 15611 89
imp 15612 89
imp 14983 15613
imp 15614 89
imp 15615 89
imp 4599 15616
imp 15617 89
= 10482 0
imp 4525 15619
imp 15275 15619
+ 2563 824
= 184 15622
imp 15623 89
all 15624
imp 15625 89
imp 15626 4543
all 15627
all 15628
+ 1614 646
s 15630
* 15631 5
s 15632
= 799 15633
imp 15634 89
all 15635
imp 15636 89
* 1 15633
+ 15638 127
= 17 15639
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
imp 15637 15644
imp 15645 89
imp 15646 89
imp 15629 15647
imp 15648 89
imp 15649 89
imp 357 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
= 2697 3105
imp 15659 89
imp 15658 15660
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
= 4567 69
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
imp 15284 15670
imp 4566 15671
imp 15672 89
imp 15665 15673
imp 15674 89
imp 15675 89
imp 15621 15676
imp 15677 89
imp 15678 89
imp 15620 15679
imp 15680 89
imp 15618 15681
imp 15602 15682
imp 11406 15683
imp 11513 15684
imp 4680 15685
all 15686
all 15687
= 1614 0
imp 15689 89
imp 15689 1175
= 1729 1816
imp 15692 89
imp 4717 15693
imp 15694 89
imp 15695 89
all 15696
imp 15697 89
= 4727 17
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
imp 15690 15703
imp 4726 15704
imp 15705 89
imp 15698 15706
imp 15707 89
imp 15708 89
imp 15691 15709
imp 15710 89
imp 15711 89
imp 4686 15712
imp 15713 89
imp 4773 15057
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 11513 4732
imp 4726 15720
imp 15721 89
imp 15719 15722
imp 15723 89
imp 15724 89
imp 15055 15725
imp 15726 89
imp 15727 89
imp 4759 15728
imp 15729 89
imp 4685 2655
imp 15303 2655
imp 2664 4703
all 15733
all 15734
imp 15735 2685
imp 15736 89
imp 15737 89
imp 357 15738
imp 15739 89
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
= 2697 7176
imp 15747 89
imp 15746 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
= 4727 69
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
imp 15312 15758
imp 4726 15759
imp 15760 89
imp 15753 15761
imp 15762 89
imp 15763 89
imp 15732 15764
imp 15765 89
imp 15766 89
imp 15731 15767
imp 15768 89
imp 15730 15769
imp 15714 15770
imp 11513 15771
imp 15690 15772
imp 6597 15773
all 15774
all 15775
all 15776
= 1816 0
imp 15778 89
imp 15778 1175
= 1729 2563
imp 15781 89
imp 6634 15782
imp 15783 89
imp 15784 89
all 15785
imp 15786 89
= 6644 17
imp 15788 89
all 15789
imp 15790 89
imp 15791 89
imp 15779 15792
imp 6643 15793
imp 15794 89
imp 15787 15795
imp 15796 89
imp 15797 89
imp 15780 15798
imp 15799 89
imp 15800 89
imp 6603 15801
imp 15802 89
imp 6725 1893
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
imp 15808 15369
imp 15809 89
imp 15810 89
imp 1966 15811
imp 15812 89
imp 15813 89
imp 6711 15814
imp 15815 89
imp 6602 2655
= 12940 0
imp 15818 2655
imp 2664 6620
all 15820
all 15821
imp 15822 2685
imp 15823 89
imp 15824 89
imp 357 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
* 2563 506
= 2697 15834
imp 15835 89
imp 15833 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15818 89
= 6644 69
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
imp 15842 15847
imp 6643 15848
imp 15849 89
imp 15841 15850
imp 15851 89
imp 15852 89
imp 15819 15853
imp 15854 89
imp 15855 89
imp 15817 15856
imp 15857 89
imp 15816 15858
imp 15803 15859
imp 1858 15860
imp 15779 15861
imp 9257 15862
all 15863
all 15864
all 15865
all 15866
= 59 4315
imp 15868 89
all 15869
imp 15870 89
= 1 4151
imp 1162 15872
imp 15871 15873
all 15874
imp 15875 89
imp 9303 15876
imp 15877 89
imp 9294 2595
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
= 9304 17
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
imp 2555 15888
imp 9303 15889
imp 15890 89
imp 15883 15891
imp 15892 89
imp 15893 89
imp 2562 15894
imp 15895 89
imp 15896 89
imp 9263 15897
imp 15898 89
imp 9385 1893
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 1858 9309
imp 9303 15905
imp 15906 89
imp 15904 15907
imp 15908 89
imp 15909 89
imp 1966 15910
imp 15911 89
imp 15912 89
imp 9371 15913
imp 15914 89
imp 9262 2655
imp 2664 9280
all 15917
all 15918
imp 15919 2685
imp 15920 89
imp 15921 89
imp 357 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 2700
imp 15931 89
imp 15932 89
all 15933
imp 15934 89
= 9304 69
imp 15936 89
all 15937
imp 15938 89
imp 15939 89
imp 2706 15940
imp 9303 15941
imp 15942 89
imp 15935 15943
imp 15944 89
imp 15945 89
imp 2659 15946
imp 15947 89
imp 15948 89
imp 15916 15949
imp 15950 89
imp 15915 15951
imp 15899 15952
imp 1858 15953
imp 2555 15954
imp 15878 15955
all 15956
all 15957
all 15958
all 15959
all 15960
spec 2733 653 3915
spec 15961 646 15962
spec 15867 506 15963
spec 15777 127 15964
spec 15688 17 15965
spec 15563 5 15966
spec 15458 1 15967
mp 4139 15968 3915
mp 10756 15969 3915
mp 2555 15970 3915
mp 15402 15971 3915
mp 15160 15972 3915
mp 15221 15389 15973
spec 15182 142 15974
mp 14917 15975 3915
mp 15163 3915 15976
intro 15977
gen 15978
mp 15162 3915 15979
intro 15980
dne 15981
mp 15147 3915 15982
intro 15983
gen 15984
mp 2777 3915 15985
intro 15986
dne 15987
intro 15988
intro 15989
intro 15990
gen 15991
gen 15992
gen 15993
intro 15994
intro 15995
intro 15996
gen 15997
gen 15998
gen 15999
mp 2822 15146 16000
intro 16001
imp 3839 15222
imp 10667 15222
imp 15229 3857
all 16005
all 16006
imp 16007 15250
imp 16008 89
imp 16009 89
imp 357 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
imp 16015 89
all 16016
imp 16017 89
* 1 309
= 16019 3623
imp 16020 89
imp 16018 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
= 3881 309
imp 16027 89
all 16028
imp 16029 89
imp 16030 89
imp 10676 16031
imp 3880 16032
imp 16033 89
imp 16026 16034
imp 16035 89
imp 16036 89
imp 16004 16037
imp 16038 89
imp 16039 89
imp 16003 16040
imp 16041 89
imp 10992 2595
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
imp 2555 11289
imp 3880 16048
imp 16049 89
imp 16047 16050
imp 16051 89
imp 16052 89
imp 2562 16053
imp 16054 89
imp 16055 89
imp 10976 16056
imp 16057 89
imp 4144 15496
imp 14894 15496
imp 15503 4167
all 16061
all 16062
imp 16063 15523
imp 16064 89
imp 16065 89
imp 357 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
* 1 2336
= 16075 3114
imp 16076 89
imp 16074 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
= 4207 2336
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
imp 14903 16087
imp 4206 16088
imp 16089 89
imp 16082 16090
imp 16091 89
imp 16092 89
imp 16060 16093
imp 16094 89
imp 16095 89
imp 16059 16096
imp 16097 89
= 4309 5
imp 16099 89
all 16100
imp 16101 89
imp 16102 3607
imp 4354 16103
spec 11779 824 11780
spec 16104 51 16105
mp 4206 3915 3915
intro 16107
intro 16108
mp 4307 3915 16109
intro 16110
dne 16111
mp 4206 16106 16112
mp 4144 16113 3915
mp 11769 11770 16114
intro 16115
dne 16116
intro 16117
mp 16059 3915 16118
= 0 3623
= 249 3114
imp 16121 89
all 16122
imp 16123 89
spec 9566 3623 9567
* 857 5
= 249 16126
imp 16127 89
all 16128
imp 16129 89
imp 253 16130
imp 6870 16131
spec 418 653 3915
spec 16132 646 16133
= 0 653
imp 16135 89
= 2 824
imp 16137 89
all 16138
imp 16139 89
spec 5078 653 5079
spec 112 653 3915
mp 16140 16141 16142
subst 206 0 653 3915 5084
mp 4647 3915 16144
intro 16145
mp 16136 16143 16146
mp 4652 16134 16147
= 0 646
imp 16149 89
= 2 653
imp 16151 89
all 16152
imp 16153 89
spec 5078 646 5079
spec 112 646 3915
mp 16154 16155 16156
subst 206 0 646 3915 5084
mp 4453 3915 16158
intro 16159
mp 16150 16157 16160
mp 4458 16148 16161
mp 16124 16125 16162
= 1 3114
refl 3623
law 16165
subst 16164 3623 0 3915 16166
mp 16120 16163 16167
intro 16168
mp 14894 16169 3915
intro 16170
dne 16171
intro 16172
mp 16060 3915 16173
= 11882 15236
imp 16175 89
all 16176
imp 16177 89
+ 15241 2336
= 17 16179
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
imp 16178 16184
imp 16185 89
imp 16186 89
imp 16007 16187
imp 16188 89
imp 16189 89
imp 357 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
all 16196
imp 16197 89
* 59 309
= 16199 3623
imp 16200 89
imp 16198 16201
imp 16202 89
spec 16080 59 3915
= 1531 15509
imp 16205 89
all 16206
imp 16207 89
+ 15514 1529
= 17 16209
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
imp 16208 16214
imp 16215 89
imp 16216 89
imp 16063 16217
imp 16218 89
imp 16219 89
imp 357 16220
imp 16221 89
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
imp 6137 16228
imp 11951 4331
all 16230
all 16231
* 646 127
s 16233
+ 16234 1
= 16235 11958
imp 16236 89
all 16237
imp 16238 89
+ 11963 16233
= 17 16240
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
imp 16239 16245
imp 16246 89
imp 16247 89
imp 16232 16248
imp 16249 89
imp 16250 89
imp 357 16251
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
all 16257
imp 16258 89
imp 11551 16259
all 16260
= 696 2873
imp 16262 89
all 16263
imp 16264 89
+ 2878 142
= 17 16266
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 16265 16271
imp 16272 89
imp 16273 89
imp 4090 16274
imp 16275 89
imp 16276 89
imp 357 16277
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
all 16283
imp 16284 89
+ 3841 646
= 184 16286
imp 16287 89
all 16288
imp 16289 89
imp 16290 4543
all 16291
all 16292
+ 1816 142
s 16294
* 16295 5
s 16296
= 1531 16297
imp 16298 89
all 16299
imp 16300 89
* 1 16297
+ 16302 1529
= 17 16303
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
imp 16301 16308
imp 16309 89
imp 16310 89
imp 16293 16311
imp 16312 89
imp 16313 89
imp 357 16314
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
all 16320
imp 16321 89
imp 11630 16322
all 16323
all 16324
imp 4197 16325
imp 817 4703
all 16327
all 16328
imp 16329 895
imp 16330 89
imp 16331 89
imp 357 16332
imp 16333 89
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
imp 1525 4703
all 16341
all 16342
imp 16343 1549
imp 16344 89
imp 16345 89
imp 357 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 16340 16354
all 16355
all 16356
imp 11551 16357
all 16358
spec 1566 824 3915
spec 16359 506 16360
spec 16326 5 16361
mp 16285 16362 3915
spec 16261 142 16363
spec 16229 1 16364
mp 10992 16365 3915
mp 16198 3915 16366
* 69 2336
= 16368 1
* 12025 1729
* 2459 12025
= 16371 1
* 653 1729
* 824 12025
= 16374 3881
refl 16373
law 16376
subst 16375 1729 646 3915 16377
= 16371 12026
refl 16370
law 16380
subst 16379 12025 653 3915 16381
subst 16372 16373 3623 16378 16382
* 5 2464
* 1 16384
= 1 16371
* 1 2464
* 5 16387
* 5 10937
* 17 16389
= 16390 1
* 64 2464
spec 12031 2464 12033
* 59 2464
* 69 10937
* 1 10937
= 16395 16396
refl 16394
law 16398
subst 16397 59 64 12040 16399
= 1 16395
spec 84 2464 12050
subst 16401 16394 16388 16402 16399
subst 16391 16394 16392 16400 16403
subst 16391 16392 16385 16393 16404
* 127 1729
* 5 16406
* 142 12025
* 17 16408
= 16409 70
= 16408 1
* 5 2336
= 16412 59
refl 16019
law 16414
subst 16413 309 2464 12534 16415
* 1465 17
* 12019 1
* 5 1132
= 16418 16419
spec 85 127 12032
spec 16420 17 16421
* 420 17
* 2273 127
= 16424 1465
spec 12532 1 12533
refl 16423
law 16427
subst 16425 420 1465 16426 16428
= 1 16424
* 2273 1
* 142 59
= 16431 16432
* 2241 1
* 506 59
= 16434 16435
all 16436
spec 86 127 3915
spec 16437 1 16438
spec 16433 17 16439
subst 16430 16423 16406 16440 16428
subst 16411 16423 16417 16429 16441
subst 16411 16417 16019 16422 16442
subst 16411 16019 16387 16416 16443
refl 16407
law 16445
subst 16410 16406 16387 16444 16446
* 2459 1
* 17 1132
= 16448 16449
spec 12048 127 12049
spec 16450 1729 16451
subst 16372 16407 16388 16447 16452
subst 16372 16388 16385 16405 16453
subst 16386 16370 16385 16454 16381
* 64 309
* 12015 2336
= 16457 12029
refl 16456
law 16459
subst 16458 309 2464 12534 16460
= 16368 16075
refl 16199
law 16463
subst 16462 59 64 12040 16464
subst 16369 16456 16392 16461 16465
subst 16369 16392 16385 16393 16466
subst 16369 16385 16370 16455 16467
subst 16369 16370 3623 16383 16468
mp 16200 16367 16469
intro 16470
mp 16203 16204 16471
intro 16472
mp 16082 3915 16473
= 4207 142
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
= 4355 506
imp 16480 89
all 16481
imp 16482 89
imp 16483 89
= 4355 2241
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
imp 4360 16489
imp 16484 16490
imp 4520 16491
imp 4572 15670
imp 15591 16493
imp 4680 16494
all 16495
spec 2537 824 3915
spec 16496 127 16497
spec 16492 17 16498
mp 4308 16499 3915
= 3261 824
imp 16501 89
imp 4197 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
imp 10819 16479
imp 4206 16508
imp 16509 89
imp 16507 16510
imp 16511 89
imp 16512 89
imp 6836 16513
imp 16514 89
imp 16515 89
imp 4145 16516
imp 16517 89
imp 6865 4453
imp 6376 14985
imp 16520 89
imp 16521 89
all 16522
imp 16523 89
imp 16524 14993
imp 16525 89
imp 16526 89
imp 16519 16527
imp 16528 89
imp 16529 89
imp 6361 16530
imp 16531 89
imp 16532 14992
imp 11512 299
imp 7988 15057
imp 16535 89
imp 16536 89
all 16537
imp 16538 89
imp 16539 15065
imp 16540 89
imp 16541 89
imp 16534 16542
imp 16543 89
imp 16544 89
imp 7972 16545
imp 16546 89
imp 16547 15064
all 16548
imp 8722 1121
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 1131 4732
imp 4726 16555
imp 16556 89
imp 16554 16557
imp 16558 89
imp 16559 89
imp 300 16560
imp 16561 89
imp 16562 89
imp 8708 16563
imp 16564 89
imp 16565 16556
all 16566
all 16567
spec 1769 824 3915
spec 16568 653 16569
spec 16549 506 16570
spec 16533 127 16571
mp 16518 16572 3915
mp 4206 16573 16112
mp 10819 16574 3915
mp 16479 16500 16575
imp 6137 13905
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 10756 11339
imp 4206 16582
imp 16583 89
imp 16581 16584
imp 16585 89
imp 16586 89
imp 6823 16587
imp 16588 89
imp 16589 89
imp 6123 16590
imp 16591 89
imp 7425 10813
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
imp 16597 15012
imp 16598 89
imp 16599 89
imp 6836 16600
imp 16601 89
imp 16602 89
imp 7411 16603
imp 16604 89
imp 16605 15011
imp 7988 14985
imp 16607 89
imp 16608 89
all 16609
imp 16610 89
imp 16611 15610
imp 16612 89
imp 16613 89
imp 6866 16614
imp 16615 89
imp 16616 89
imp 7972 16617
imp 16618 89
imp 16619 15609
all 16620
spec 16568 646 16569
spec 16621 142 16622
spec 16606 17 16623
mp 16592 16624 3915
mp 4206 16625 16112
mp 10756 16626 3915
mp 11339 16576 16627
intro 16628
intro 16629
mp 16089 16474 16630
intro 16631
mp 16092 16174 16632
intro 16633
mp 16095 16119 16634
intro 16635
intro 16636
mp 2594 3915 3915
intro 16638
intro 16639
mp 16043 3915 16640
intro 16641
dne 16642
mp 2594 16637 16643
intro 16644
mp 10992 3915 3915
intro 16646
intro 16647
mp 16043 3915 16648
intro 16649
dne 16650
mp 10992 16645 16651
intro 16652
mp 16044 16653 3915
mp 16098 3915 16654
intro 16655
gen 16656
mp 16046 3915 16657
intro 16658
dne 16659
intro 16660
mp 16049 3915 3915
intro 16662
intro 16663
mp 16051 3915 16664
intro 16665
dne 16666
mp 16049 16661 16667
intro 16668
mp 16047 3915 3915
intro 16670
intro 16671
mp 16051 3915 16672
intro 16673
dne 16674
mp 16047 16669 16675
intro 16676
mp 16052 3915 3915
intro 16678
intro 16679
mp 16054 3915 16680
intro 16681
dne 16682
mp 16052 16677 16683
intro 16684
mp 2562 3915 3915
intro 16686
intro 16687
mp 16054 3915 16688
intro 16689
dne 16690
mp 2562 16685 16691
intro 16692
mp 16055 3915 3915
intro 16694
intro 16695
mp 16057 3915 16696
intro 16697
dne 16698
mp 16055 16693 16699
intro 16700
mp 10976 3915 3915
intro 16702
intro 16703
mp 16057 3915 16704
intro 16705
dne 16706
mp 10976 16701 16707
intro 16708
mp 16058 16709 3915
intro 16710
mp 2596 3915 16640
intro 16712
dne 16713
mp 2594 16711 16714
intro 16715
mp 2593 3915 3915
intro 16717
intro 16718
mp 2596 3915 16719
intro 16720
dne 16721
mp 2593 16716 16722
intro 16723
mp 2597 16724 3915
mp 16042 3915 16725
intro 16726
gen 16727
mp 2599 3915 16728
intro 16729
dne 16730
intro 16731
mp 2608 3915 3915
intro 16733
intro 16734
mp 2610 3915 16735
intro 16736
dne 16737
mp 2608 16732 16738
intro 16739
mp 2600 3915 3915
intro 16741
intro 16742
mp 2610 3915 16743
intro 16744
dne 16745
mp 2600 16740 16746
intro 16747
mp 2611 3915 3915
intro 16749
intro 16750
mp 2613 3915 16751
intro 16752
dne 16753
mp 2611 16748 16754
intro 16755
mp 2613 3915 16688
intro 16757
dne 16758
mp 2562 16756 16759
intro 16760
mp 2614 3915 3915
intro 16762
intro 16763
mp 2616 3915 16764
intro 16765
dne 16766
mp 2614 16761 16767
intro 16768
mp 2561 3915 3915
intro 16770
intro 16771
mp 2616 3915 16772
intro 16773
dne 16774
mp 2561 16769 16775
intro 16776
mp 2617 16777 3915
intro 16778
intro 16779
intro 16780
intro 16781
intro 16782
gen 16783
gen 16784
gen 16785
gen 16786
gen 16787
gen 16788
gen 16789
mp 2734 16002 16790
intro 16791
imp 428 1222
imp 1222 428
imp 16794 89
imp 16793 16795
imp 631 2503
all 16797
imp 510 1161
imp 447 16799
all 16800
= 59 161
imp 16802 89
all 16803
imp 16804 89
imp 16805 447
imp 447 16805
imp 16807 89
imp 16806 16808
imp 16809 89
imp 16801 16810
all 16811
spec 2529 5 3915
spec 16812 1 16813
spec 2527 17 16814
mp 2098 3915 3915
intro 16816
intro 16817
mp 2100 3915 16818
intro 16819
dne 16820
spec 2097 1 16821
mp 631 16822 3915
mp 1162 16823 3915
subst 631 1 127 16824 3915
mp 2299 3915 16825
intro 16826
dne 16827
intro 16828
intro 16829
gen 16830
mp 16798 16815 16831
mp 16793 3915 3915
intro 16833
intro 16834
mp 16796 16832 16835
intro 16836
dne 16837
mp 428 16838 3915
mp 1222 3915 16839
intro 16840
intro 16841
intro 16842
intro 16843
gen 16844
gen 16845
gen 16846
mp 2538 16792 16847
intro 16848
imp 2468 447
imp 447 2468
imp 16851 89
imp 16850 16852
= 59 10937
imp 16854 89
all 16855
imp 16856 89
imp 16857 558
imp 558 16857
imp 16859 89
imp 16858 16860
imp 16861 89
imp 16801 16862
imp 16805 631
imp 631 16805
imp 16865 89
imp 16864 16866
imp 16867 89
imp 2505 16868
all 16869
spec 2517 5 3915
spec 16870 17 16871
spec 16863 1 16872
mp 2521 16873 3915
mp 16850 3915 3915
intro 16875
intro 16876
mp 16853 16874 16877
intro 16878
dne 16879
= 420 1465
spec 66 17 3915
spec 16881 5 16882
subst 1389 69 12015 16883 3915
mp 2468 16880 16884
intro 16885
mp 2522 3915 16886
= 1 309
subst 16888 69 12015 16883 13673
= 70 163
imp 16890 89
all 16891
imp 16892 89
imp 13780 16893
spec 431 1 3915
spec 430 5 16895
spec 16894 17 16896
mp 447 16897 3915
subst 1389 12015 69 16889 16898
intro 16899
mp 2523 16887 16900
intro 16901
intro 16902
gen 16903
gen 16904
gen 16905
mp 2530 16849 16906
intro 16907
= 59 163
imp 16909 89
all 16910
imp 16911 89
imp 558 2490
imp 447 16913
all 16914
imp 16915 89
imp 2486 16916
imp 16917 89
imp 16918 89
imp 97 16919
imp 16920 89
= 55 127
imp 16922 89
all 16923
imp 16924 89
imp 631 2490
imp 558 16926
all 16927
imp 16928 89
imp 16925 16929
imp 16930 89
imp 16931 89
imp 2486 16932
imp 16933 89
= 59 2336
imp 16935 89
all 16936
imp 16937 89
* 142 51
= 59 16939
imp 16940 89
all 16941
imp 16942 89
imp 16938 16943
imp 16805 16944
imp 16934 16945
= 55 142
imp 16947 89
all 16948
imp 16949 89
imp 510 2490
imp 631 16951
all 16952
imp 16953 89
imp 16950 16954
imp 16955 89
imp 16956 89
imp 16925 16957
imp 16958 89
= 59 10260
imp 16960 89
all 16961
imp 16962 89
imp 2463 16963
imp 2468 16964
imp 16959 16965
all 16966
imp 2444 631
imp 510 16968
all 16969
imp 16970 89
imp 2436 16971
imp 16972 89
imp 16973 89
imp 2440 16974
imp 16975 89
imp 2458 2468
imp 2463 16977
imp 16976 16978
all 16979
all 16980
spec 2475 1 3915
spec 2474 5 16982
spec 16981 51 16983
spec 16967 17 16984
spec 16946 1 16985
spec 2501 1 3915
spec 2500 5 16987
mp 2505 16988 3915
mp 16921 16986 16989
= 1729 70
spec 16910 17 3915
spec 16881 1 16882
subst 13752 70 1729 16993 13749
mp 16991 16992 16994
intro 16995
mp 16912 16990 16996
mp 2509 16997 3915
subst 1389 10260 17 10266 16998
intro 16999
mp 2510 3915 17000
= 70 142
imp 17002 89
all 17003
imp 17004 89
= 70 2273
imp 17006 89
all 17007
imp 17008 89
imp 17005 17009
spec 430 17 16895
spec 17010 5 17011
mp 558 17012 3915
intro 17013
mp 2511 17001 17014
intro 17015
intro 17016
gen 17017
gen 17018
gen 17019
mp 2518 16908 17020
intro 17021
spec 97 5 3915
mp 2486 3915 17023
mp 97 3915 5678
spec 2478 1 3915
spec 2477 51 17026
spec 16797 1 3915
mp 558 17028 3915
mp 447 17029 3915
mp 1161 17027 17030
intro 17031
intro 17032
gen 17033
mp 2493 17025 17034
intro 17035
mp 2496 17024 17036
intro 17037
intro 17038
gen 17039
gen 17040
mp 2502 17022 17041
intro 17042
spec 92 5 3915
subst 1222 5 1 3915 17044
intro 17045
gen 17046
gen 17047
mp 2479 17043 17048
intro 17049
= 59 10722
imp 17051 89
all 17052
imp 17053 89
= 59 1034
imp 17055 89
all 17056
imp 17057 89
= 59 10725
imp 17059 89
all 17060
imp 17061 89
= 59 3357
imp 17063 89
all 17064
imp 17065 89
imp 17066 447
imp 17062 17067
all 17068
imp 17069 89
imp 17058 17070
imp 17071 89
imp 17072 89
imp 17054 17073
imp 17074 89
imp 17075 89
all 17076
* 506 824
= 59 17078
imp 17079 89
all 17080
imp 17081 89
imp 17082 2193
all 17083
imp 17084 89
imp 447 17085
imp 17086 89
imp 17087 89
imp 17062 17088
imp 17089 89
imp 17090 89
all 17091
imp 17092 89
spec 2427 12019 3915
spec 17093 12025 17094
= 70 10937
imp 17096 89
all 17097
imp 17098 89
= 420 1034
imp 17100 89
all 17101
imp 17102 89
= 420 10722
imp 17104 89
all 17105
imp 17106 89
mp 17072 3915 3915
intro 17108
intro 17109
mp 17074 3915 17110
intro 17111
dne 17112
mp 17069 3915 3915
intro 17114
intro 17115
mp 17071 17113 17116
intro 17117
dne 17118
spec 17068 17 17119
= 2454 2454
spec 17105 506 3915
refl 2454
law 17123
mp 17121 17122 17124
intro 17125
mp 17107 17120 17126
= 2459 2459
spec 17101 142 3915
refl 2459
law 17130
mp 17128 17129 17131
intro 17132
mp 17103 17127 17133
* 142 506
= 420 17135
imp 17136 89
all 17137
imp 17138 89
= 70 17135
imp 17140 89
all 17141
imp 17142 89
imp 1222 1136
imp 2299 17144
imp 1389 1651
imp 1740 17146
all 17147
spec 1393 17 3915
spec 17148 5 17149
spec 17145 10937 17150
= 420 3357
imp 17152 89
all 17153
imp 17154 89
= 420 10725
imp 17156 89
all 17157
imp 17158 89
= 59 10993
imp 17160 89
all 17161
imp 17162 89
imp 17163 558
imp 17082 17164
= 70 3357
imp 17166 89
all 17167
imp 17168 89
all 17165
imp 17170 89
imp 17169 17171
= 70 10725
imp 17173 89
all 17174
imp 17175 89
imp 17172 89
imp 17177 89
imp 17176 17178
mp 17177 3915 3915
intro 17180
intro 17181
mp 17179 3915 17182
intro 17183
dne 17184
mp 17170 3915 3915
intro 17186
intro 17187
mp 17172 17185 17188
intro 17189
dne 17190
spec 17165 17 17191
mp 17159 17192 3915
mp 17155 17193 3915
mp 424 17151 17194
= 59 13437
imp 17196 89
all 17197
imp 17198 89
* 5804 1
= 17200 2241
imp 17201 89
all 17202
imp 17203 89
imp 1389 17204
* 4440 1
* 646 5
= 17206 17207
imp 17208 89
all 17209
imp 17210 89
imp 1389 17211
all 17212
spec 2431 127 3915
spec 17213 1 17214
spec 17205 142 17215
imp 2826 2444
imp 2546 17217
= 1647 646
imp 17219 89
all 17220
imp 17221 89
all 17218
imp 17223 89
imp 17222 17224
= 1647 653
imp 17226 89
all 17227
imp 17228 89
imp 17225 89
imp 17230 89
imp 17229 17231
mp 17230 3915 3915
intro 17233
intro 17234
mp 17232 3915 17235
intro 17236
dne 17237
mp 17223 3915 3915
intro 17239
intro 17240
mp 17225 17238 17241
intro 17242
dne 17243
spec 17218 1 17244
= 16431 10725
imp 17246 89
all 17247
imp 17248 89
imp 17204 1389
imp 1858 17250
imp 17211 1389
imp 2555 17252
all 17253
spec 1608 127 3915
spec 17254 1 17255
spec 17251 646 17256
mp 1218 17257 3915
= 1 2273
refl 420
law 17260
subst 17259 420 5 3915 17261
mp 17176 3915 3915
intro 17263
intro 17264
mp 17179 3915 17265
intro 17266
dne 17267
subst 17082 5 420 17262 17268
mp 17249 17258 17269
mp 2826 17245 17270
= 16431 3357
imp 17272 89
all 17273
imp 17274 89
spec 17251 506 17256
mp 1218 17276 3915
mp 17169 3915 3915
intro 17278
intro 17279
mp 17172 17185 17280
intro 17281
dne 17282
subst 17163 5 420 17262 17283
mp 17275 17277 17284
mp 2444 17271 17285
mp 510 17216 17286
subst 17199 420 5 3915 17287
mp 17143 17195 17288
mp 17139 3915 17289
intro 17290
gen 17291
mp 1221 17134 17292
intro 17293
dne 17294
mp 17099 3915 17295
intro 17296
gen 17297
mp 17077 17095 17298
intro 17299
dne 17300
mp 2468 3915 17301
intro 17302
= 1 2464
= 1465 0
spec 49 17 3915
subst 17305 0 5 5131 17306
refl 12015
law 17308
subst 17304 12015 0 17307 17309
spec 102 1 3915
subst 1389 0 12015 17310 17311
mp 2468 3915 17312
intro 17313
mp 1313 17303 17314
intro 17315
dne 17316
intro 17317
intro 17318
intro 17319
gen 17320
gen 17321
gen 17322
gen 17323
gen 17324
mp 2476 17050 17325
intro 17326
* 2336 1
= 17328 161
imp 17329 89
all 17330
imp 17331 89
spec 17330 1 3915
* 2336 5
= 17334 1
* 127 70
* 142 163
= 17337 1132
refl 17336
law 17339
subst 17338 70 5 3915 17340
= 1 17337
= 17337 1
subst 17338 70 1729 16993 17340
subst 17343 16406 16387 16444 17344
subst 17342 17336 16387 17345 17340
* 2464 1
* 10937 5
= 17348 1
* 17 1465
* 127 12019
= 17351 1
* 1729 127
* 12025 1
* 5 420
= 17354 17355
spec 85 17 12032
spec 17356 127 17357
* 70 127
* 163 142
= 17360 3261
refl 17359
law 17362
subst 17361 70 1729 16993 17363
= 1 17360
all 16433
spec 86 17 3915
spec 17366 1 17367
spec 12047 127 17368
subst 17365 17359 17350 17369 17363
subst 17352 17359 17353 17364 17370
subst 17352 17353 16387 17358 17371
* 17 420
* 127 2273
= 17374 420
refl 17373
law 17376
subst 17375 420 1465 16426 17377
* 10937 1
* 127 1132
= 17379 17380
spec 17366 127 17367
spec 17381 1 17382
subst 17349 17373 17350 17378 17383
subst 17349 17350 16387 17372 17384
= 17334 64
refl 1600
law 17387
subst 17386 309 2464 12534 17388
subst 17335 17347 16387 17385 17389
subst 17335 16387 17336 17346 17390
subst 17335 17336 163 17341 17391
mp 1601 17333 17392
intro 17393
mp 17332 3915 17394
intro 17395
gen 17396
mp 1388 3915 17397
intro 17398
dne 17399
intro 17400
gen 17401
gen 17402
gen 17403
mp 2432 17327 17404
intro 17405
imp 12875 89
all 17407
imp 17408 89
imp 510 2193
all 17410
imp 17411 89
imp 447 17412
imp 17413 89
imp 17414 89
imp 631 17415
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
imp 17409 17420
= 25 142
imp 17422 89
all 17423
imp 17424 89
imp 17425 2422
all 17426
spec 2425 5 3915
spec 17427 5 17428
spec 17421 1 17429
mp 4874 17430 5090
gen 17431
gen 17432
mp 2428 17406 17433
intro 17434
= 25 261
imp 17436 89
all 17437
imp 17438 89
imp 17439 2422
all 17440
all 17441
imp 2425 17442
all 17443
= 25 0
imp 17445 89
all 17446
imp 17447 89
imp 17448 2422
all 17449
all 17450
ind 2425
imp 558 2183
all 17453
imp 17454 89
imp 92 17455
imp 17456 89
imp 17457 89
imp 447 17458
imp 17459 89
spec 2420 1 3915
= 70 17
imp 17462 89
all 17463
imp 17464 89
imp 558 558
imp 447 17466
all 17467
imp 17468 89
imp 17465 17469
imp 17470 89
imp 17471 89
imp 1389 17472
imp 17473 89
spec 2181 5 3915
mp 17448 17475 3915
subst 1163 5 0 17476 5130
spec 2191 1 3915
subst 17474 0 5 17477 17478
mp 17460 17461 17479
intro 17480
intro 17481
gen 17482
gen 17483
mp 17451 17452 17484
imp 298 3608
= 1346 17
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
imp 283 17491
imp 17492 89
imp 304 17493
imp 17494 89
imp 17486 17495
imp 17496 89
imp 17497 89
all 17498
spec 1379 1 3915
spec 1378 5 17500
imp 2413 89
all 17502
imp 17503 89
imp 2325 89
all 17505
= 25 506
imp 17507 89
all 17508
imp 17509 89
imp 17510 2422
= 25 646
imp 17512 89
all 17513
imp 17514 89
imp 17515 2422
all 17516
spec 17517 1 3915
spec 17511 17 17518
= 7 695
imp 17520 89
all 17521
imp 17522 89
spec 247 1 3915
spec 246 127 17524
= 128 695
imp 17526 89
all 17527
imp 17528 89
spec 13637 261 13638
mp 17494 3915 3915
intro 17531
intro 17532
mp 17496 3915 17533
intro 17534
dne 17535
= 0 17
imp 17537 89
= 2 127
imp 17539 89
all 17540
imp 17541 89
spec 5078 17 5079
spec 112 17 3915
mp 17542 17543 17544
subst 206 0 17 3915 5084
mp 298 3915 17546
intro 17547
mp 17538 17545 17548
mp 304 17536 17549
mp 283 3915 3915
intro 17551
intro 17552
mp 17492 17550 17553
intro 17554
dne 17555
mp 283 17530 17556
mp 17529 17557 3915
mp 17523 17525 17558
mp 505 17519 17559
imp 2444 2309
all 17561
imp 17562 89
imp 631 17563
imp 17564 89
imp 17565 89
imp 510 17566
imp 17567 89
imp 17568 89
all 17569
imp 17570 89
spec 17569 1 3915
= 17 127
imp 1814 17573
+ 1647 127
= 17575 142
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
imp 2335 17580
imp 17581 89
imp 4044 17582
imp 17583 89
imp 17574 17584
imp 17585 89
imp 2444 447
imp 631 17587
all 17588
imp 17589 89
imp 510 17590
imp 17591 89
imp 17592 89
imp 558 17593
imp 17594 89
imp 17595 17568
imp 17586 17596
= 5 142
imp 2554 17598
+ 1859 17
= 17600 506
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
imp 817 17605
imp 17606 89
imp 4435 17607
imp 17608 89
imp 17599 17609
imp 17610 89
imp 2826 447
imp 558 17612
all 17613
imp 17614 89
imp 2444 17615
imp 17616 89
imp 17617 89
imp 447 17618
imp 17619 89
imp 2826 17587
all 17621
imp 17622 89
imp 510 17623
imp 17624 89
imp 17625 89
imp 2444 17626
imp 17627 89
imp 17620 17628
imp 17611 17629
all 17630
imp 4453 2388
= 6762 127
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
imp 1073 17637
imp 17638 89
imp 4458 17639
imp 17640 89
imp 17632 17641
imp 17642 89
imp 2546 447
imp 558 17644
all 17645
imp 17646 89
imp 2826 17647
imp 17648 89
imp 17649 89
imp 447 17650
imp 17651 89
imp 2546 2202
all 17653
imp 17654 89
imp 558 17655
imp 17656 89
imp 17657 89
imp 2826 17658
imp 17659 89
imp 17652 17660
imp 17643 17661
all 17662
all 17663
spec 2418 127 3915
spec 17664 17 17665
spec 17631 5 17666
spec 17597 1 17667
mp 2405 17668 3915
mp 2325 17669 3915
mp 2413 17572 17670
intro 17671
mp 17571 3915 17672
intro 17673
gen 17674
mp 17506 17560 17675
intro 17676
dne 17677
mp 17504 3915 17678
intro 17679
gen 17680
mp 17499 17501 17681
intro 17682
dne 17683
mp 2422 3915 17684
intro 17685
subst 17474 0 5 5131 17478
mp 17460 17461 17687
intro 17688
mp 2422 3915 17689
intro 17690
mp 1313 17686 17691
intro 17692
dne 17693
intro 17694
gen 17695
gen 17696
intro 17697
gen 17698
mp 17444 17485 17699
mp 2426 17435 17700
intro 17701
imp 510 17587
all 17703
imp 17704 89
imp 510 17705
imp 17706 89
imp 17707 89
imp 631 17708
imp 17709 89
imp 17710 17568
imp 2444 2193
all 17712
imp 17713 89
imp 447 17714
imp 17715 89
imp 17716 89
imp 510 17717
imp 17718 89
imp 558 17587
all 17720
imp 17721 89
imp 510 17722
imp 17723 89
imp 17724 89
imp 447 17725
imp 17726 89
imp 17719 17727
all 17728
spec 2213 17 3915
spec 17729 127 17730
spec 17711 1 17731
+ 142 1647
= 2251 17733
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
+ 142 17207
+ 506 1859
= 17741 17742
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
all 17747
imp 17748 89
imp 17595 17710
imp 17749 17750
+ 506 4463
+ 127 2601
= 17752 17753
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
all 17758
imp 17759 89
imp 510 17612
all 17761
imp 17762 89
imp 2444 17763
imp 17764 89
imp 17765 89
imp 631 17766
imp 17767 89
imp 17768 17620
imp 17760 17769
all 17770
+ 142 4657
+ 127 3881
= 17772 17773
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
imp 631 17644
all 17781
imp 17782 89
imp 2826 17783
imp 17784 89
imp 17785 89
imp 558 17786
imp 17787 89
imp 17788 17652
imp 17780 17789
all 17790
all 17791
spec 2330 127 3915
spec 17792 5 17793
spec 17771 17 17794
spec 17751 1 17795
imp 1814 1283
= 5818 142
imp 17798 89
all 17799
imp 17800 89
imp 17801 89
imp 2345 17802
imp 17803 89
imp 4044 17804
imp 17805 89
imp 17797 17806
imp 17807 89
+ 17 17207
= 17809 17742
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17808 17816
+ 646 420
= 2229 17818
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
imp 5768 17825
all 17826
spec 2386 17 3915
spec 17827 127 17828
spec 17817 5 17829
mp 2405 17830 3915
mp 17740 17796 17831
mp 2325 17832 3915
mp 2317 17732 17833
intro 17834
intro 17835
gen 17836
gen 17837
gen 17838
gen 17839
mp 2419 17702 17840
intro 17841
= 3708 142
imp 17843 89
imp 308 17844
imp 17845 89
imp 17846 89
all 17847
imp 17848 89
imp 304 17849
imp 17850 89
imp 3707 17851
imp 17852 89
imp 17853 89
all 17854
= 284 506
imp 17856 89
imp 283 17857
imp 17858 89
imp 17859 89
all 17860
imp 17861 89
imp 331 17862
imp 17863 89
imp 327 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
spec 339 17 3915
spec 17869 5 17870
+ 506 1132
= 2274 17872
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
spec 17877 1 3915
+ 5 70
+ 127 7162
= 17881 17882
spec 2378 0 3915
= 2229 1
+ 163 17
= 17886 1
* 127 0
+ 142 17888
= 1 17889
= 17889 1
add0 127
law 17892
= 17889 143
refl 17882
law 17895
subst 17894 7162 0 7164 17896
subst 17891 10362 127 17893 17897
subst 17890 17882 127 17898 17896
= 5 127
imp 298 17900
+ 420 17
= 17902 142
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
imp 874 17907
imp 17908 89
imp 304 17909
imp 17910 89
imp 17901 17911
imp 17912 89
= 162 506
imp 17914 89
imp 2345 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 501 17920
imp 17921 89
imp 1176 17922
imp 17923 89
imp 5801 17843
imp 17924 17925
spec 5832 1 5861
spec 17926 5 17927
mp 17853 17928 3915
mp 17913 17929 3915
subst 17887 127 17882 17899 17930
+ 1729 5
= 1 17886
= 17886 42
refl 1364
law 17935
subst 17934 70 1729 16993 17936
subst 17933 1364 17932 17937 17936
+ 5 1729
spec 4973 1729 4974
= 2229 25
refl 17881
law 17942
subst 17941 70 1729 16993 17943
subst 17885 17939 17932 17940 17944
subst 17885 17932 1364 17938 17945
subst 17885 1364 17882 17931 17946
mp 17883 17884 17947
intro 17948
mp 2380 17880 17949
intro 17950
mp 17879 3915 17951
intro 17952
gen 17953
mp 17855 17871 17954
intro 17955
dne 17956
intro 17957
gen 17958
gen 17959
gen 17960
mp 2387 17842 17961
intro 17962
imp 5801 314
imp 5788 17964
imp 501 17965
imp 5829 2350
imp 5816 17967
imp 4044 17968
all 17969
imp 5855 5110
imp 5843 17971
imp 304 17972
all 17973
all 17974
spec 2368 127 3915
spec 17975 17 17976
spec 17970 5 17977
spec 17966 1 17978
mp 304 17979 17549
mp 321 17980 3915
mp 1357 17981 3915
mp 285 3915 3915
intro 17983
intro 17984
mp 287 17982 17985
intro 17986
dne 17987
mp 285 3915 17988
intro 17989
= 583 1
mp 1345 3915 3915
intro 17992
intro 17993
mp 1356 3915 17994
intro 17995
dne 17996
mp 298 17997 3915
spec 3 1 3915
= 583 13
= 309 1
spec 49 5 3915
= 309 1729
subst 18003 17 0 3915 13673
subst 18001 5739 0 18002 18004
refl 284
law 18006
subst 18000 69 0 18005 18007
subst 17991 2 1 17999 18008
subst 17991 1 127 17998 18009
mp 285 3915 18010
intro 18011
mp 1131 17990 18012
intro 18013
dne 18014
intro 18015
intro 18016
gen 18017
gen 18018
gen 18019
gen 18020
mp 2375 17963 18021
intro 18022
mp 318 3915 3915
intro 18024
intro 18025
mp 320 3915 18026
intro 18027
dne 18028
mp 304 18029 3915
= 583 142
imp 18031 89
imp 2393 18032
imp 18033 89
= 2394 506
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
imp 2393 18039
imp 18040 89
imp 2335 18036
imp 18042 89
= 8898 646
imp 18044 89
imp 4048 18045
imp 18046 89
imp 2388 89
imp 5327 18048
= 13653 506
imp 18050 89
imp 645 18051
imp 18052 89
= 799 646
imp 18054 89
all 18055
imp 18056 89
+ 2657 17
= 18058 646
imp 18059 89
imp 18057 18060
imp 18061 89
= 4049 646
imp 18063 89
imp 4048 18064
imp 18065 89
imp 13898 2352
imp 18067 89
imp 18066 18068
imp 18062 18069
= 696 653
imp 18071 89
all 18072
imp 18073 89
+ 2698 127
= 18075 653
imp 18076 89
imp 18074 18077
imp 18078 89
+ 17207 1
= 18080 653
imp 18081 89
imp 4439 18082
imp 18083 89
= 506 5
imp 5327 89
imp 18085 18086
imp 18087 89
imp 18084 18088
imp 18079 18089
all 18090
= 10166 824
imp 18092 89
imp 9119 18093
imp 18094 89
= 4464 824
imp 18096 89
imp 4462 18097
imp 18098 89
= 646 5
imp 18100 2352
imp 18101 89
imp 18099 18102
imp 18095 18103
all 18104
all 18105
= 799 857
imp 18107 89
all 18108
imp 18109 89
* 824 127
+ 18111 17
= 18112 857
imp 18113 89
imp 18110 18114
imp 18115 89
= 4658 857
imp 18117 89
imp 4656 18118
imp 18119 89
imp 18120 2354
imp 18116 18121
all 18122
all 18123
all 18124
= 2337 1614
imp 18126 89
imp 2335 18127
imp 18128 89
= 2346 1614
imp 18130 89
imp 2345 18131
imp 18132 89
imp 18133 2354
imp 18129 18134
all 18135
all 18136
all 18137
all 18138
spec 2361 506 3915
spec 18139 142 18140
spec 18125 127 18141
spec 18106 5 18142
spec 18091 1 18143
spec 18070 17 18144
mp 18053 18145 3915
mp 18043 18146 3915
mp 2388 3915 3915
intro 18148
intro 18149
mp 18049 18147 18150
intro 18151
dne 18152
subst 18047 5 17 18153 3915
intro 18154
mp 2335 3915 3915
mp 18035 18156 3915
intro 18157
mp 18043 18155 18158
mp 2341 3915 18159
intro 18160
gen 18161
mp 18037 3915 18162
intro 18163
dne 18164
intro 18165
mp 18038 3915 3915
intro 18167
intro 18168
mp 18040 3915 18169
intro 18170
dne 18171
mp 18038 18166 18172
intro 18173
mp 2393 3915 3915
intro 18175
intro 18176
mp 18040 3915 18177
intro 18178
dne 18179
mp 2393 18174 18180
intro 18181
imp 1175 17598
imp 501 18041
imp 18184 89
imp 18183 18185
mp 18184 3915 3915
intro 18187
intro 18188
mp 18186 3915 18189
intro 18190
dne 18191
mp 501 18192 3915
mp 18041 18182 18193
intro 18194
mp 311 3915 3915
intro 18196
intro 18197
mp 313 3915 18198
intro 18199
dne 18200
mp 311 18195 18201
intro 18202
mp 308 3915 3915
intro 18204
intro 18205
mp 313 3915 18206
intro 18207
dne 18208
mp 308 18203 18209
intro 18210
mp 314 18211 3915
mp 18034 3915 18212
intro 18213
gen 18214
mp 316 18030 18215
intro 18216
dne 18217
intro 18218
intro 18219
intro 18220
gen 18221
gen 18222
gen 18223
gen 18224
mp 2369 18023 18225
intro 18226
imp 4931 253
imp 14755 18228
spec 6789 183 6790
spec 18229 142 18230
imp 112 259
spec 190 0 3915
spec 18232 17 18233
mp 17542 18234 17544
mp 14751 18231 18235
intro 18156
intro 18237
mp 2340 3915 18238
intro 18239
dne 18240
mp 2335 18236 18241
mp 4044 8796 18242
= 142 17
imp 1915 89
imp 18244 18245
imp 18246 89
= 696 6
imp 18248 89
all 18249
imp 18250 89
* 208 142
+ 18252 127
= 18253 646
imp 18254 89
imp 18251 18255
imp 18256 89
* 208 17
+ 18258 5
= 18259 646
imp 18260 89
imp 188 18261
imp 18262 89
= 128 506
imp 18264 89
all 18265
imp 18266 89
= 1708 127
imp 18268 89
all 18269
imp 18270 89
= 1808 5
imp 18272 89
all 18273
imp 18274 89
= 8 646
imp 18276 89
all 18277
imp 18278 89
imp 18279 7323
imp 18275 18280
spec 229 142 3915
spec 18281 17 18282
= 799 183
imp 18284 89
all 18285
imp 18286 89
* 6 127
+ 18288 17
= 18289 653
+ 58 142
= 18291 653
imp 18292 505
imp 18290 18293
imp 18287 18294
= 696 261
imp 18296 89
all 18297
imp 18298 89
+ 377 127
= 18300 824
+ 2054 506
= 18302 824
imp 18303 219
imp 18301 18304
imp 18299 18305
all 18306
= 3330 695
imp 18308 89
all 18309
imp 18310 89
* 261 5
+ 18312 142
= 18313 857
= 721 857
imp 18315 219
imp 18314 18316
imp 18311 18317
all 18318
all 18319
= 703 1614
= 706 1614
imp 18322 219
imp 18321 18323
imp 701 18324
all 18325
all 18326
all 18327
= 703 1816
= 706 1816
imp 18330 219
imp 18329 18331
imp 701 18332
all 18333
all 18334
all 18335
all 18336
spec 715 646 3915
spec 18337 1 18338
spec 18328 5 18339
spec 18320 127 18340
spec 18307 17 18341
spec 18295 142 18342
mp 188 18343 3915
mp 18260 18344 3915
mp 18254 18345 3915
mp 18271 18283 18346
= 3330 183
imp 18348 89
all 18349
imp 18350 89
* 6 506
+ 18352 142
= 18353 653
+ 58 17
= 18355 653
imp 18356 18279
imp 18354 18357
imp 18351 18358
= 5951 261
imp 18360 89
all 18361
imp 18362 89
+ 377 506
= 18364 824
+ 2054 127
= 18366 824
imp 18367 219
imp 18365 18368
imp 18363 18369
all 18370
= 5965 695
imp 18372 89
all 18373
imp 18374 89
+ 18312 646
= 18376 857
imp 18377 18316
imp 18375 18378
all 18379
all 18380
spec 18328 127 18339
spec 18381 5 18382
spec 18371 142 18383
spec 18359 17 18384
mp 18251 18385 3915
mp 18254 18386 3915
mp 18260 18387 3915
mp 18267 18347 18388
mp 18244 3915 18389
+ 18252 5
= 18253 18391
= 9669 42
imp 18393 18244
= 6175 13
imp 18395 18085
all 18396
spec 46 127 3915
spec 18397 5 18398
spec 18394 18252 18399
= 18353 1
= 653 1
= 18289 18355
refl 142
law 18404
subst 2899 142 17 18389 18405
refl 18259
law 18407
subst 18403 17 142 18406 18408
= 1 18289
subst 18410 18259 646 3915 18408
subst 18402 18259 18391 18409 18411
subst 18401 646 18391 18412 3915
mp 18392 18400 18413
mp 1915 18390 18414
intro 18415
intro 18416
mp 18260 3915 3915
intro 18418
intro 18419
mp 18262 3915 18420
intro 18421
dne 18422
mp 18260 18417 18423
intro 18424
mp 188 3915 3915
intro 18426
intro 18427
mp 18262 3915 18428
intro 18429
dne 18430
mp 188 18425 18431
intro 18432
+ 1465 17
= 18434 653
imp 18435 89
imp 4024 18436
imp 18437 89
subst 18438 506 208 3915 3915
mp 18263 18433 18439
intro 18440
mp 18254 3915 3915
intro 18442
intro 18443
mp 18256 3915 18444
intro 18445
dne 18446
mp 18254 18441 18447
intro 18448
mp 18251 3915 3915
intro 18450
intro 18451
mp 18256 3915 18452
intro 18453
dne 18454
mp 18251 18449 18455
intro 18456
= 3330 5
imp 18458 89
all 18459
imp 18460 89
+ 12306 142
= 18462 653
imp 18463 89
imp 18461 18464
imp 18465 89
subst 18466 506 208 3915 3915
mp 18257 18457 18467
mp 18247 3915 18468
intro 18469
gen 18470
mp 8795 18243 18471
intro 18472
dne 18473
intro 18474
intro 18475
gen 18476
gen 18477
gen 18478
gen 18479
gen 18480
gen 18481
mp 2362 18227 18482
intro 18483
+ 127 69
+ 0 70
= 18485 18486
imp 18487 89
all 18488
imp 18489 89
imp 18490 89
all 18491
imp 18492 89
spec 2239 1 3915
spec 2238 5 18494
+ 142 69
= 18496 18486
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
all 18501
imp 18502 89
+ 142 70
= 18485 18504
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
+ 142 163
+ 506 420
= 18512 18513
imp 18514 89
all 18515
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
+ 506 163
+ 17 420
= 18521 18522
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
= 18512 18522
imp 18530 89
all 18531
imp 18532 89
imp 18533 89
all 18534
imp 18535 89
imp 18529 18536
imp 18520 18537
+ 506 2273
= 18539 2284
imp 18540 89
all 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
= 18539 2275
imp 18547 89
all 18548
imp 18549 89
imp 18550 89
all 18551
imp 18552 89
imp 2282 18553
imp 18546 18554
all 18555
spec 2271 1 3915
spec 2270 5 18557
spec 18556 17 18558
spec 18538 0 18559
+ 127 70
= 18496 18561
imp 18562 89
all 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
= 2229 18513
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
all 18573
imp 18574 89
imp 18529 18575
spec 2294 1 3915
spec 2293 17 18577
spec 18576 5 18578
= 70 506
imp 18580 89
all 18581
imp 18582 89
+ 506 17207
+ 17 1859
= 18584 18585
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 18592 18529
imp 18583 18593
= 420 646
imp 18595 89
all 18596
imp 18597 89
+ 127 4463
+ 17 2601
= 18599 18600
imp 18601 89
all 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 18607 2282
imp 18598 18608
all 18609
spec 2304 1 3915
spec 2303 127 18611
spec 18610 17 18612
spec 18594 5 18613
mp 2314 3915 3915
intro 18615
intro 18616
mp 2316 3915 18617
intro 18618
dne 18619
mp 631 3915 3915
intro 18621
intro 18622
mp 2313 18620 18623
intro 18624
dne 18625
mp 631 18614 18626
mp 2250 18627 3915
mp 18568 18579 18628
mp 18511 18560 18629
spec 2307 1 3915
spec 2306 17 18631
mp 558 3915 3915
intro 18633
intro 18634
mp 2316 3915 18635
intro 18636
dne 18637
mp 558 18632 18638
mp 18503 18630 18639
mp 18493 18495 18640
mp 447 3915 18641
mp 631 3915 18626
imp 2444 558
imp 510 18644
all 18645
imp 18646 89
imp 18583 18647
imp 18648 89
imp 18649 89
imp 17005 18650
mp 18649 3915 3915
intro 18652
intro 18653
mp 18651 3915 18654
intro 18655
dne 18656
mp 18646 3915 3915
intro 18658
intro 18659
mp 18648 18657 18660
intro 18661
dne 18662
spec 18645 1 18663
+ 506 69
= 18665 18486
imp 18666 89
all 18667
imp 18668 89
imp 18669 89
all 18670
imp 18671 89
spec 2238 127 18494
= 18665 18504
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
+ 646 163
= 18681 18513
imp 18682 89
all 18683
imp 18684 89
imp 18685 89
all 18686
imp 18687 89
= 18681 18522
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
all 18693
imp 18694 89
imp 18529 18695
imp 18688 18696
+ 653 2273
= 18698 2284
imp 18699 89
all 18700
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
= 18698 2275
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 2282 18712
imp 18705 18713
all 18714
spec 2270 127 18557
spec 18715 17 18716
spec 18697 0 18717
+ 506 70
= 18496 18719
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
spec 18576 127 18578
= 70 646
imp 18728 89
all 18729
imp 18730 89
= 17752 18600
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
all 18736
imp 18737 89
imp 18738 18529
imp 18731 18739
= 420 653
imp 18741 89
all 18742
imp 18743 89
+ 127 4657
+ 17 3881
= 18745 18746
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
imp 18753 2282
imp 18744 18754
all 18755
spec 2303 142 18611
spec 18756 17 18757
spec 18740 127 18758
mp 510 18759 3915
+ 142 1859
= 18584 18761
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
+ 646 4463
= 18769 18600
imp 18770 89
all 18771
imp 18772 89
imp 18773 89
all 18774
imp 18775 89
+ 17 4463
+ 646 2601
= 18777 18778
imp 18779 89
all 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18776 18785
+ 17 4657
= 18787 17773
imp 18788 89
all 18789
imp 18790 89
imp 18791 89
all 18792
imp 18793 89
imp 18753 18794
all 18795
spec 2294 142 3915
spec 18796 127 18797
spec 18786 17 18798
mp 18768 18799 3915
mp 17749 18760 18800
mp 18726 18727 18801
mp 18680 18718 18802
mp 558 18632 3915
mp 18503 18803 18804
mp 18672 18673 18805
mp 631 18664 18806
mp 510 18807 3915
intro 18808
intro 18809
gen 18810
mp 2319 18643 18811
intro 18812
mp 2322 18642 18813
intro 18814
intro 18815
intro 18816
gen 18817
gen 18818
gen 18819
gen 18820
mp 2331 18484 18821
intro 18822
+ 0 1132
= 2274 18824
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
+ 17 17888
= 18832 2230
imp 18833 89
all 18834
imp 18835 89
spec 18829 0 3915
+ 5 7162
= 18838 18486
spec 18834 1 3915
= 18832 1
+ 0 163
= 1 18842
= 18842 1
+ 0 1729
spec 3 1729 3915
= 18842 2
refl 18486
law 18848
subst 18847 70 1729 16993 18849
subst 18844 18845 1729 18846 18850
subst 18843 18486 1729 18851 18849
subst 13740 1729 18486 18852 16993
subst 2351 70 18486 18853 13753
= 18832 25
refl 18838
law 18856
subst 18855 7162 0 7164 18857
subst 18841 4979 5 4985 18858
subst 18841 5 18486 18854 18859
mp 18839 18840 18860
intro 18861
mp 18836 18837 18862
intro 18863
mp 18831 3915 18864
intro 18865
gen 18866
mp 1388 3915 18867
intro 18868
dne 18869
intro 18870
gen 18871
gen 18872
mp 2308 18823 18873
intro 18874
+ 127 1859
= 17741 18876
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
+ 142 2601
= 17752 18884
imp 18885 89
all 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
+ 646 4657
+ 506 3881
= 18892 18893
imp 18894 89
all 18895
imp 18896 89
imp 18897 89
all 18898
imp 18899 89
* 653 309
+ 506 18901
= 18902 18884
imp 18903 89
all 18904
imp 18905 89
spec 18898 69 3915
* 646 69
+ 142 18908
* 646 70
+ 127 18910
= 18909 18911
spec 18904 70 3915
= 18902 1
* 4440 5
+ 142 18915
* 4912 17
+ 506 18917
= 18918 1
+ 506 4440
= 18920 1
= 17741 1
+ 127 17206
* 4912 5
+ 142 18924
= 18925 1
* 1 10189
+ 18927 127
* 653 163
+ 142 18929
= 1 18930
= 18930 1
+ 127 18927
spec 9670 18927 9671
= 18930 143
= 18929 1
* 646 1729
* 653 12025
= 18938 1
* 1 4440
* 5 4912
= 18941 59
spec 13497 17 13498
refl 18940
law 18944
subst 18942 4440 10189 18943 18945
* 11301 17
* 1001 1
* 5 2601
= 18948 18949
spec 85 646 12032
spec 18950 17 18951
* 1859 17
* 4463 127
= 18954 1465
spec 13497 1 13498
refl 18953
law 18957
subst 18955 1859 11301 18956 18958
= 1 18954
* 4463 1
* 653 59
= 18961 18962
* 4657 1
* 824 59
= 18964 18965
all 18966
spec 86 646 3915
spec 18967 1 18968
spec 18963 17 18969
subst 18960 18953 18937 18970 18958
subst 18939 18953 18947 18959 18971
subst 18939 18947 18940 18952 18972
subst 18939 18940 18927 18946 18973
= 18929 2601
refl 18910
law 18976
subst 18975 70 1729 16993 18977
subst 18936 18937 18927 18974 18978
refl 18911
law 18980
subst 18935 18910 18927 18979 18981
subst 18932 18933 18928 18934 18982
subst 18931 18911 18928 18983 18981
= 18925 143
= 18924 1
* 10189 1
* 10204 5
= 18988 1
* 17 11301
* 127 1001
= 18991 1
* 1729 646
spec 17356 646 17357
* 70 646
* 163 653
= 18996 10180
refl 18995
law 18998
subst 18997 70 1729 16993 18999
= 1 18996
spec 12047 646 17368
subst 19001 18995 18990 19002 18999
subst 18992 18995 18993 19000 19003
subst 18992 18993 18927 18994 19004
* 17 1859
* 127 4463
= 19007 420
refl 19006
law 19009
subst 19008 1859 11301 18956 19010
* 10204 1
* 127 2601
= 19012 19013
spec 17366 646 17367
spec 19014 1 19015
subst 18989 19006 18990 19011 19016
subst 18989 18990 18927 19005 19017
= 18924 64
refl 17206
law 19020
subst 19019 4440 10189 18943 19021
subst 18986 18987 18927 19018 19022
refl 18923
law 19024
subst 18985 17206 18927 19023 19025
subst 18926 18933 18928 18934 19026
subst 18926 18928 18911 18984 19027
+ 142 64
= 17741 19029
= 1 4912
refl 4440
law 19032
subst 19031 4440 506 3915 19033
refl 2243
law 19035
subst 19030 506 4440 19034 19036
subst 18922 18923 18911 19028 19037
subst 18921 2243 18911 19038 3915
+ 506 1729
= 18918 19040
refl 18916
law 19042
subst 19041 4440 506 3915 19043
subst 18919 2242 18911 19039 19044
* 5 10189
+ 19046 142
= 1 18918
+ 142 19046
spec 9623 19046 9624
= 18918 1708
= 18917 1
* 10189 5
* 10204 17
= 19054 1
* 17 1395
* 17 653
* 127 19057
= 19058 1
* 12015 646
= 17347 17373
spec 12048 17 12049
spec 19061 646 19062
* 69 646
* 309 653
= 19065 10180
refl 19064
law 19067
subst 19066 69 12015 16883 19068
= 1 19065
= 1600 17336
spec 17366 5 17367
spec 19071 646 19072
subst 19070 19064 19056 19073 19068
subst 19059 19064 19060 19069 19074
subst 19059 19060 19046 19063 19075
* 17 17207
* 653 17
* 127 19078
= 19079 420
spec 13497 5 13498
refl 19077
law 19082
subst 19080 17207 1395 19081 19083
spec 19014 5 19015
subst 19055 19077 19056 19084 19085
subst 19055 19056 19046 19076 19086
= 18917 1729
refl 18915
law 19089
subst 19088 4440 10189 18943 19090
subst 19052 19053 19046 19087 19091
subst 19051 18915 19046 19092 19043
subst 18919 19049 19047 19050 19093
subst 19048 18916 19047 19094 19043
= 18902 1708
= 18901 1
* 646 12015
* 653 2464
= 19099 1
* 5 4440
* 17 4912
= 19102 70
refl 19101
law 19104
subst 19103 4440 10189 18943 19105
* 1395 17
* 19057 1
* 17 2601
= 19108 19109
spec 12048 646 12049
spec 19110 17 19111
* 17207 17
* 19078 127
= 19114 1465
refl 19113
law 19116
subst 19115 17207 1395 19081 19117
= 1 19114
* 19078 1
* 653 70
= 19120 19121
spec 18967 5 18968
spec 19122 17 19123
subst 19119 19113 19098 19124 19117
subst 19100 19113 19107 19118 19125
subst 19100 19107 19101 19112 19126
subst 19100 19101 19046 19106 19127
= 18901 2601
refl 18908
law 19130
subst 19129 69 12015 16883 19131
subst 19097 19098 19046 19128 19132
refl 18909
law 19134
subst 19096 18908 19046 19133 19135
subst 18914 19049 19047 19050 19136
subst 18914 19047 18916 19095 19137
subst 18914 18916 18911 19045 19138
mp 18912 18913 19139
intro 19140
mp 18906 18907 19141
intro 19142
mp 18900 3915 19143
intro 19144
gen 19145
mp 2246 3915 19146
intro 19147
dne 19148
mp 18891 3915 19149
intro 19150
gen 19151
mp 2249 3915 19152
intro 19153
dne 19154
mp 18883 3915 19155
intro 19156
gen 19157
mp 2298 3915 19158
intro 19159
dne 19160
intro 19161
intro 19162
gen 19163
gen 19164
gen 19165
gen 19166
mp 2305 18875 19167
intro 19168
spec 17747 1 3915
= 2275 2274
spec 17735 5 3915
+ 142 5804
= 1 19173
refl 2274
law 19175
subst 19174 2274 2275 3915 19176
mp 19171 19172 19177
intro 19178
mp 17737 19170 19179
intro 19180
mp 17749 3915 19181
intro 19182
gen 19183
mp 2278 3915 19184
intro 19185
dne 19186
mp 17740 3915 19187
intro 19188
gen 19189
mp 2281 3915 19190
intro 19191
dne 19192
intro 19193
gen 19194
gen 19195
gen 19196
mp 2295 19169 19197
intro 19198
= 18584 18876
imp 19200 89
all 19201
imp 19202 89
imp 19203 89
all 19204
imp 19205 89
= 18769 18884
imp 19207 89
all 19208
imp 19209 89
imp 19210 89
all 19211
imp 19212 89
+ 653 4657
= 19214 18893
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
+ 824 16126
+ 646 4207
= 19222 19223
imp 19224 89
all 19225
imp 19226 89
imp 19227 89
all 19228
imp 19229 89
* 824 148
+ 653 19231
= 19232 18893
imp 19233 89
all 19234
imp 19235 89
spec 19228 150 3915
* 653 150
+ 646 19238
* 653 25
+ 142 19240
= 19239 19241
spec 19234 25 3915
= 19232 1
+ 646 4912
+ 19245 4463
* 824 142
+ 653 19247
* 824 17
+ 19248 19249
= 19250 1
+ 506 19078
+ 19252 4463
+ 646 18111
+ 19254 19249
= 19255 1
+ 17752 19078
+ 646 19249
+ 19258 18111
= 19259 1
+ 18884 19078
+ 506 4657
+ 19262 18111
= 19263 1
+ 19057 142
+ 10180 19265
* 824 150
+ 506 19267
= 1 19268
= 19268 1
+ 10180 19057
+ 142 19271
* 127 824
+ 1177 19273
+ 506 19274
= 19275 1
+ 142 19057
+ 10180 19277
+ 506 19273
+ 1177 19279
+ 1177 1
= 19280 19281
spec 9623 19057 9624
refl 19278
law 19284
subst 19282 19277 19265 19283 19285
+ 506 19281
+ 1177 1708
= 19287 19288
spec 9663 10180 9664
spec 19289 19057 19290
subst 19276 19278 19266 19286 19291
= 19268 1708
= 19267 1
* 653 42
* 824 6027
= 19296 1
+ 2601 19078
+ 4657 18111
= 19299 1
+ 10180 19078
+ 1177 18111
= 19302 19281
= 3881 11447
spec 66 653 3915
spec 19304 17 19305
refl 19301
law 19307
subst 19303 19078 19057 19306 19308
+ 1 18111
= 19299 19310
spec 19304 1 19305
refl 19298
law 19313
subst 19311 2601 10180 19312 19314
subst 19300 19301 19271 19309 19315
* 824 8
+ 4657 3881
= 19317 19318
* 857 8
+ 16126 4207
= 19320 19321
all 19322
spec 74 653 3915
spec 19323 1 19324
spec 19319 17 19325
subst 19297 19298 19271 19316 19326
= 19267 3881
spec 10357 1 10358
refl 19240
law 19330
subst 19328 25 42 19329 19331
subst 19294 19295 19271 19327 19332
refl 19241
law 19334
subst 19293 19240 19271 19333 19335
subst 19270 19272 19266 19292 19336
subst 19269 19241 19266 19337 19335
+ 10180 142
+ 19339 19057
+ 1177 506
+ 19341 19273
= 19342 1
+ 19341 1
= 19344 19288
* 17 857
+ 19346 5
+ 19347 1
+ 19346 8
= 19348 19349
all 19350
spec 23 10180 3915
spec 19351 142 19352
spec 19345 19057 19353
subst 19343 19278 19266 19286 19354
+ 19339 19078
+ 19341 18111
= 19357 19344
refl 19356
law 19359
subst 19358 19078 19057 19306 19360
= 19263 19310
= 19262 1
+ 142 10180
spec 9623 10180 9624
= 19262 1708
refl 18884
law 19367
subst 19366 2601 10180 19312 19368
subst 19363 19364 19339 19365 19369
refl 19261
law 19371
subst 19362 18884 19339 19370 19372
subst 19264 19356 19340 19361 19373
subst 19264 19340 19266 19355 19374
subst 19264 19266 19241 19338 19375
= 19259 19310
refl 19257
law 19378
subst 19377 17752 18884 3915 19379
subst 19260 19261 19241 19376 19380
+ 19057 506
+ 1001 19382
= 1 19259
+ 1001 506
+ 19385 19057
* 17 824
+ 19387 646
+ 19388 19273
= 19389 1
+ 506 19057
+ 1001 19391
+ 646 19273
+ 19387 19393
+ 19387 1
= 19394 19395
spec 8195 19057 8196
refl 19392
law 19398
subst 19396 19391 19382 19397 19399
+ 19388 1
+ 19387 1808
= 19401 19402
* 127 857
+ 19404 5
+ 19405 1
+ 19404 8
= 19406 19407
all 19408
spec 23 1001 3915
spec 19409 506 19410
spec 19403 19057 19411
subst 19390 19392 19383 19400 19412
+ 19385 19078
+ 19388 18111
= 19415 19401
refl 19414
law 19417
subst 19416 19078 19057 19306 19418
= 19258 1
+ 506 1001
spec 8195 1001 8196
= 19258 1808
spec 19304 5 19305
refl 17752
law 19425
subst 19423 4463 1001 19424 19426
subst 19420 19421 19385 19422 19427
subst 19377 17752 19385 19428 19379
subst 19260 19414 19386 19419 19429
subst 19260 19386 19383 19413 19430
subst 19384 19257 19383 19431 19379
+ 19382 1001
+ 19273 646
+ 19434 19387
= 19435 1
+ 19057 19385
+ 19273 19395
+ 19273 1
+ 19387 19439
= 19438 19440
* 142 857
+ 19442 8
+ 19442 1
+ 5 19444
= 19443 19445
all 19446
spec 34 19057 3915
spec 19447 1001 19448
spec 19441 506 19449
+ 19057 19421
+ 646 19387
+ 19273 19452
= 19453 19439
refl 19451
law 19455
subst 19454 19421 19385 19422 19456
+ 19434 1
+ 19273 1808
= 19458 19459
+ 19442 5
+ 19461 1
= 19462 19443
all 19463
spec 23 19057 3915
spec 19464 506 19465
spec 19460 1001 19466
subst 19436 19451 19437 19457 19467
subst 19436 19437 19383 19450 19468
+ 19382 4463
+ 19434 19249
= 19471 19458
refl 19470
law 19473
subst 19472 4463 1001 19424 19474
+ 1 19249
= 19255 19476
= 19254 1
= 19254 1808
refl 19252
law 19480
subst 19479 19078 19057 19306 19481
subst 19478 19391 19382 19397 19482
refl 19253
law 19484
subst 19477 19252 19382 19483 19485
subst 19256 19470 19433 19475 19486
subst 19256 19433 19383 19469 19487
subst 19256 19383 19257 19432 19488
subst 19256 19257 19241 19381 19489
= 19250 19476
refl 19246
law 19492
subst 19491 19245 19252 3915 19493
subst 19251 19253 19241 19490 19494
+ 10204 646
+ 1001 19496
= 1 19250
+ 19496 1001
+ 10411 653
+ 19500 19387
= 19501 1
+ 1001 646
+ 10204 19503
+ 10411 19395
+ 19387 10413
= 19505 19506
* 506 857
+ 19508 8
+ 19508 1
+ 5 19510
= 19509 19511
all 19512
spec 34 10204 3915
spec 19513 1001 19514
spec 19507 646 19515
+ 646 1001
+ 10204 19517
+ 653 19387
+ 10411 19519
= 19520 10413
spec 10219 1001 10220
refl 19518
law 19523
subst 19521 19517 19503 19522 19524
+ 19500 1
+ 10411 2556
= 19526 19527
+ 19508 5
+ 19529 1
= 19530 19509
all 19531
spec 23 10204 3915
spec 19532 646 19533
spec 19528 1001 19534
subst 19502 19518 19504 19525 19535
subst 19502 19504 19497 19516 19536
+ 19496 4463
+ 19500 19249
= 19539 19526
refl 19538
law 19541
subst 19540 4463 1001 19424 19542
= 19248 1
+ 646 10204
spec 10219 10204 10220
= 19248 2556
spec 19304 127 19305
refl 19245
law 19549
subst 19547 4912 10204 19548 19550
subst 19544 19545 19496 19546 19551
subst 19491 19245 19496 19552 19493
subst 19251 19538 19499 19543 19553
subst 19251 19499 19497 19537 19554
subst 19498 19246 19497 19555 19493
+ 1001 10204
+ 646 19557
+ 19387 10411
+ 653 19559
= 19560 1
+ 1001 19545
+ 653 10411
+ 19387 19563
= 19564 19395
refl 19562
law 19566
subst 19565 19545 19496 19546 19567
+ 653 19395
+ 19387 2556
= 19569 19570
spec 10231 1001 10232
spec 19571 10204 19572
subst 19561 19562 19497 19568 19573
= 19232 2556
= 19231 1
* 653 6027
* 824 6120
= 19578 1
+ 4463 4912
+ 19249 19247
= 19581 1
+ 1001 4912
+ 19387 19247
= 19584 19395
refl 19583
law 19586
subst 19585 4912 10204 19548 19587
+ 1 19247
= 19581 19589
refl 19580
law 19591
subst 19590 4463 1001 19424 19592
subst 19582 19583 19557 19588 19593
* 824 25
+ 19249 3881
= 19595 19596
spec 19323 5 19324
spec 19597 127 19598
subst 19579 19580 19557 19594 19599
= 19231 3881
spec 9670 5 9671
refl 19238
law 19603
subst 19601 150 6027 19602 19604
subst 19576 19577 19557 19600 19605
refl 19239
law 19607
subst 19575 19238 19557 19606 19608
subst 19244 19558 19497 19574 19609
subst 19244 19497 19246 19556 19610
subst 19244 19246 19241 19495 19611
mp 19242 19243 19612
intro 19613
mp 19236 19237 19614
intro 19615
mp 19230 3915 19616
intro 19617
gen 19618
mp 18887 3915 19619
intro 19620
dne 19621
mp 19221 3915 19622
intro 19623
gen 19624
mp 18890 3915 19625
intro 19626
dne 19627
mp 19213 3915 19628
intro 19629
gen 19630
mp 2246 3915 19631
intro 19632
dne 19633
mp 19206 3915 19634
intro 19635
gen 19636
mp 2249 3915 19637
intro 19638
dne 19639
intro 19640
intro 19641
gen 19642
gen 19643
gen 19644
gen 19645
mp 2272 19199 19646
intro 19647
+ 127 161
= 1132 19649
imp 19650 89
all 19651
imp 19652 89
= 1132 161
imp 19654 89
all 19655
imp 19656 89
= 1647 4883
imp 19658 89
all 19659
imp 19660 89
= 1647 142
imp 19662 89
all 19663
imp 19664 89
imp 19661 19665
imp 1651 19666
= 1859 18
imp 19668 89
all 19669
imp 19670 89
= 1859 17
imp 19672 89
all 19673
imp 19674 89
imp 19671 19675
imp 1902 19676
all 19677
spec 2227 127 3915
spec 19678 17 19679
spec 19667 163 19680
= 163 163
spec 19655 5 3915
refl 163
law 19684
mp 19682 19683 19685
intro 19686
mp 19657 19681 19687
= 420 2229
spec 19651 1 3915
= 2273 1
= 1 19649
refl 2229
law 19693
subst 19692 2229 2230 3915 19694
+ 0 2273
= 1 19696
= 19696 1
+ 0 1465
spec 3 1465 3915
= 19696 2
refl 2230
law 19702
subst 19701 420 1465 16426 19703
subst 19698 19699 1465 19700 19704
subst 19697 2230 1465 19705 19703
subst 19691 1465 2230 19706 16426
subst 19691 2230 2229 19695 19707
mp 19689 19690 19708
intro 19709
mp 19653 19688 19710
mp 2299 3915 19711
intro 19712
gen 19713
mp 2233 3915 19714
intro 19715
dne 19716
mp 424 3915 19717
intro 19718
gen 19719
mp 2236 3915 19720
intro 19721
dne 19722
intro 19723
gen 19724
gen 19725
mp 2240 19648 19726
intro 19727
= 420 4826
imp 19729 89
all 19730
imp 19731 89
= 1132 17
imp 19733 89
all 19734
imp 19735 89
= 1132 18
imp 19737 89
all 19738
imp 19739 89
imp 19740 1136
imp 19736 19741
spec 13666 1 13667
spec 19742 5 19743
mp 1222 19744 3915
subst 1136 8 13 8222 3915
mp 19732 19745 19746
intro 19747
intro 19748
gen 19749
gen 19750
gen 19751
mp 2228 19728 19752
intro 19753
= 1132 2654
imp 19755 89
all 19756
= 1647 127
imp 19758 89
all 19759
imp 19760 89
+ 8965 1
= 19762 142
imp 19763 89
all 19764
imp 19765 89
subst 1283 17 0 3915 4818
spec 102 142 3915
subst 1902 0 17 19767 19768
intro 19769
= 128 0
imp 19771 89
all 19772
imp 19773 89
spec 2181 17 3915
+ 4852 1
+ 0 142
= 19776 19777
imp 19778 89
all 19779
imp 19780 89
+ 0 5
= 10444 19782
imp 19783 89
all 19784
imp 19785 89
= 143 0
imp 19787 89
all 19788
imp 19789 89
imp 19786 19790
= 9632 18
imp 19792 89
all 19793
imp 19794 89
imp 19795 13714
all 19796
spec 181 17 3915
spec 19797 0 19798
spec 19791 127 19799
= 19762 19777
imp 19801 89
all 19802
imp 19803 89
= 19776 8965
imp 19805 89
all 19806
imp 19807 89
= 9629 8969
imp 19809 89
all 19810
imp 19811 89
+ 8969 1
= 19813 5
imp 19814 89
all 19815
imp 19816 89
= 9629 5
imp 19818 89
all 19819
imp 19820 89
imp 19817 19821
imp 19812 19822
+ 0 127
+ 506 646
+ 19825 1
= 19826 17
imp 19827 89
all 19828
imp 19829 89
= 19826 5
imp 19831 89
all 19832
imp 19833 89
imp 123 19834
imp 19830 19835
all 19836
spec 140 4833 3915
spec 19837 2654 19838
spec 19823 19824 19839
= 4833 2654
= 4852 1
imp 19842 19821
spec 125 4833 3915
spec 19843 2654 19844
spec 9670 17 9671
refl 2654
law 19847
subst 15181 2654 4833 19846 19848
mp 19841 19845 19849
mp 19808 19840 19850
= 143 19777
imp 19852 89
all 19853
imp 19854 89
= 19813 506
imp 19856 89
all 19857
imp 19858 89
imp 13718 19817
imp 19859 19860
+ 646 506
+ 19862 1
= 19863 17
imp 19864 89
all 19865
imp 19866 89
= 19863 5
imp 19868 89
all 19869
imp 19870 89
imp 123 19871
imp 19867 19872
all 19873
spec 140 2654 3915
spec 19874 127 19875
spec 19861 19824 19876
mp 19766 19877 3915
= 127 19824
imp 6122 13718
spec 125 127 3915
spec 19880 19824 19881
= 1 19777
spec 3 127 3915
refl 19824
law 19885
subst 19883 19824 127 19884 19886
mp 19879 19882 19887
mp 19855 19878 19888
mp 19804 19851 19889
mp 19781 19800 19890
mp 19774 19775 19891
mp 298 19770 19892
intro 19893
= 4049 142
imp 19895 89
all 19896
imp 19897 89
= 19762 2241
imp 19899 89
all 19900
imp 19901 89
= 19813 4440
imp 19903 89
all 19904
imp 19905 89
= 4441 5
imp 19907 89
all 19908
imp 19909 89
imp 19910 19817
imp 19906 19911
spec 19874 1132 19875
spec 19912 127 19913
= 2654 1132
= 8965 1
imp 19916 19817
spec 125 2654 3915
spec 19917 1132 19918
= 1 2241
refl 1132
law 19921
subst 19920 1132 2654 3915 19922
mp 19915 19919 19923
mp 19902 19914 19924
= 5805 142
imp 19926 89
all 19927
imp 19928 89
= 4049 5804
imp 19930 89
all 19931
imp 19932 89
= 4441 16233
imp 19934 89
all 19935
imp 19936 89
+ 16233 1
= 19938 5
imp 19939 89
all 19940
imp 19941 89
imp 19942 19910
imp 19937 19943
= 4917 17
imp 19945 89
all 19946
imp 19947 89
imp 123 4921
imp 19948 19949
all 19950
spec 140 1132 3915
spec 19951 2273 19952
spec 19944 127 19953
= 1708 506
imp 19955 89
all 19956
imp 19957 89
= 1808 646
imp 19959 89
all 19960
imp 19961 89
= 4441 17207
imp 19963 89
all 19964
imp 19965 89
imp 123 19966
imp 19962 19967
= 2556 653
imp 19969 89
all 19970
imp 19971 89
+ 19078 1
= 19973 4463
imp 19974 89
all 19975
imp 19976 89
imp 123 19977
imp 19972 19978
all 19979
= 3835 127
imp 19981 89
all 19982
imp 19983 89
+ 19249 1
= 19985 163
imp 19986 89
all 19987
imp 19988 89
imp 123 19989
imp 19984 19990
all 19991
all 19992
spec 172 142 3915
spec 19993 142 19994
spec 19980 1 19995
spec 19968 5 19996
spec 107 142 3915
mp 19958 19997 19998
imp 451 443
spec 221 5 3915
spec 20000 1 20001
mp 215 20002 3915
mp 219 19999 20003
mp 19933 19954 20004
= 2273 127
= 5804 1
imp 20007 19942
spec 125 2273 3915
spec 20008 127 20009
mp 20006 20010 3915
mp 19929 20005 20011
mp 19898 19925 20012
mp 19766 19894 20013
mp 19761 3915 20014
intro 20015
= 1859 142
imp 20017 89
all 20018
imp 20019 89
spec 20018 1 3915
= 17733 8965
+ 1 17207
= 20023 9669
= 17207 142
imp 20024 20025
+ 1 19078
= 20027 13
= 19078 5
imp 20028 20029
all 20030
spec 46 1647 3915
spec 20031 127 20032
spec 20026 142 20033
= 18584 1
+ 5804 1647
+ 16233 17207
= 20037 1
* 506 25
* 646 150
= 20040 1
= 20040 1859
refl 20039
law 20043
subst 20042 25 5 3915 20044
subst 20041 2241 8965 3915 20045
= 1 20040
* 646 128
+ 16233 1859
= 20048 20049
* 653 8
+ 4463 2601
= 20051 20052
all 20053
spec 74 506 3915
spec 20054 17 20055
spec 20050 1 20056
subst 20047 20039 20036 20057 20044
subst 20038 20039 8965 20046 20058
= 18584 20023
= 1 16233
refl 5804
law 20062
subst 20061 5804 142 3915 20063
refl 17733
law 20065
subst 20060 142 5804 20064 20066
subst 20035 20036 8965 20059 20067
mp 20022 20034 20068
mp 19758 20021 20069
intro 20070
mp 20020 3915 20071
intro 20072
gen 20073
mp 122 3915 20074
intro 20075
dne 20076
mp 19761 3915 20077
intro 20078
mp 215 20016 20079
intro 20080
dne 20081
mp 19761 3915 20082
intro 20083
gen 20084
mp 19757 3915 20085
intro 20086
dne 20087
mp 19736 3915 20088
intro 20089
gen 20090
mp 423 3915 20091
intro 20092
dne 20093
intro 20094
intro 20095
gen 20096
gen 20097
gen 20098
mp 2223 19754 20099
intro 20100
mp 2198 3915 3915
intro 20102
intro 20103
mp 2200 3915 20104
intro 20105
dne 20106
mp 447 3915 3915
intro 20108
intro 20109
mp 2197 20107 20110
intro 20111
dne 20112
mp 447 3915 20113
mp 2200 3915 18635
intro 20115
dne 20116
mp 558 3915 20117
imp 631 558
imp 510 20119
all 20120
imp 20121 89
imp 13780 20122
imp 20123 89
imp 20124 89
imp 17005 20125
mp 20124 3915 3915
intro 20127
intro 20128
mp 20126 3915 20129
intro 20130
dne 20131
mp 20121 3915 3915
intro 20133
intro 20134
mp 20123 20132 20135
intro 20136
dne 20137
spec 20120 1 20138
mp 631 20139 3915
mp 558 20140 3915
intro 20141
intro 20142
gen 20143
mp 2204 20118 20144
intro 20145
mp 2207 20114 20146
intro 20147
intro 20148
gen 20149
gen 20150
gen 20151
mp 2214 20101 20152
intro 20153
mp 102 3915 17311
spec 92 1 3915
mp 92 3915 20156
gen 14007
mp 2185 20157 20158
intro 20159
mp 2188 20155 20160
intro 20161
gen 20162
mp 2192 20154 20163
intro 20164
spec 229 1 3915
spec 228 0 20166
mp 2180 20167 3915
mp 112 20168 4032
intro 20169
gen 20170
mp 2182 20165 20171
intro 20172
imp 2632 2595
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
imp 20178 2609
imp 20179 89
imp 20180 89
imp 2757 20181
imp 20182 89
imp 20183 89
imp 2618 20184
imp 20185 89
imp 3531 2759
imp 20187 89
imp 20188 89
all 20189
imp 20190 89
imp 20191 2767
imp 20192 89
imp 20193 89
imp 12063 20194
imp 20195 89
imp 20196 89
imp 3517 20197
imp 20198 89
= 17 142
imp 20199 20200
imp 20186 20201
imp 10830 13898
imp 15416 20203
all 20204
all 20205
imp 6865 1175
imp 4345 11409
imp 20208 89
imp 20209 89
all 20210
imp 20211 89
imp 20212 11422
imp 20213 89
imp 20214 89
imp 20207 20215
imp 20216 89
imp 20217 89
imp 4314 20218
imp 20219 89
imp 7822 14985
imp 20221 89
imp 20222 89
all 20223
imp 20224 89
imp 20225 14993
imp 20226 89
imp 20227 89
imp 6866 20228
imp 20229 89
imp 20230 89
imp 7806 20231
imp 20232 89
imp 20233 1915
imp 20220 20234
all 20235
all 20236
all 20237
imp 4557 1848
imp 20239 89
imp 20240 89
all 20241
imp 20242 89
imp 1858 11526
imp 4566 20244
imp 20245 89
imp 20243 20246
imp 20247 89
imp 20248 89
imp 1815 20249
imp 20250 89
imp 20251 89
imp 4526 20252
imp 20253 89
imp 14399 1915
imp 20254 20255
all 20256
all 20257
all 20258
all 20259
spec 1922 506 3915
spec 20260 142 20261
spec 20238 5 20262
spec 20206 1 20263
spec 13929 127 20264
spec 20202 17 20265
mp 1914 20266 3915
mp 1875 20267 3915
mp 17900 3915 20268
intro 20269
gen 20270
mp 2169 3915 20271
intro 20272
dne 20273
intro 20274
gen 20275
intro 20276
gen 20277
gen 20278
gen 20279
gen 20280
mp 2177 20173 20281
intro 20282
imp 2898 3010
imp 20284 89
imp 20285 89
all 20286
imp 5652 89
all 20288
imp 20289 89
imp 2833 20290
imp 20291 2847
imp 20292 89
imp 20293 6122
imp 14075 20294
imp 3871 1208
imp 20296 89
imp 20297 89
all 20298
imp 20299 89
imp 20300 14188
imp 20301 89
imp 20302 89
imp 1714 20303
imp 20304 89
imp 20305 89
imp 3840 20306
imp 20307 89
imp 20308 89
all 20309
imp 20310 89
imp 2553 20311
imp 20312 3904
imp 20313 89
imp 14202 119
imp 20314 20315
all 20316
spec 2014 1 3915
spec 2013 142 20318
spec 20317 127 20319
spec 20295 17 20320
imp 14054 1307
imp 20322 89
imp 20323 89
all 20324
imp 20325 89
imp 20326 3151
imp 20327 89
imp 20328 89
imp 4146 20329
imp 20330 89
imp 20331 89
imp 14039 20332
imp 20333 89
imp 20334 89
all 20335
imp 20336 89
imp 2833 20337
imp 20338 14073
imp 20339 89
imp 2870 16274
imp 20341 89
imp 20342 89
imp 357 20343
imp 20344 89
imp 20345 89
all 20346
imp 20347 89
imp 20348 89
all 20349
imp 20350 89
= 3330 4172
imp 20352 89
all 20353
imp 20354 89
+ 4177 506
= 17 20356
imp 20357 89
all 20358
imp 20359 89
imp 20360 89
imp 20355 20361
imp 20362 89
imp 20363 89
imp 4286 20364
imp 20365 89
imp 20366 89
imp 357 20367
imp 20368 89
imp 20369 89
all 20370
imp 20371 89
imp 20372 89
all 20373
imp 20374 89
imp 4297 2351
imp 20375 20376
= 696 4484
imp 20378 89
all 20379
imp 20380 89
+ 4489 142
= 17 20382
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
imp 20381 20387
imp 20388 89
imp 20389 89
imp 4482 20390
imp 20391 89
imp 20392 89
imp 357 20393
imp 20394 89
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
all 20399
imp 20400 89
imp 4509 119
imp 20401 20402
all 20403
spec 2079 506 3915
spec 20404 5 20405
spec 20377 1 20406
mp 20351 20407 3915
mp 2898 20408 3915
subst 20340 5 1 20409 3915
mp 2946 20321 20410
mp 3009 20411 3915
intro 20412
mp 3009 3915 3915
intro 20414
intro 20415
mp 20284 3915 20416
intro 20417
dne 20418
mp 3009 20413 20419
intro 20420
mp 20284 3915 14684
intro 20422
dne 20423
mp 2898 20421 20424
intro 20425
mp 20285 20426 3915
mp 12710 3915 20427
intro 20428
gen 20429
mp 20287 3915 20430
intro 20431
dne 20432
intro 20433
mp 2128 3915 3915
intro 20435
intro 20436
mp 2130 3915 20437
intro 20438
dne 20439
mp 2128 20434 20440
intro 20441
mp 2094 3915 3915
intro 20443
intro 20444
mp 2130 3915 20445
intro 20446
dne 20447
mp 2094 20442 20448
intro 20449
mp 2131 20450 3915
mp 37 3915 20451
intro 20452
gen 20453
mp 2133 3915 20454
intro 20455
dne 20456
intro 20457
intro 20458
gen 20459
gen 20460
gen 20461
gen 20462
mp 2167 20283 20463
intro 20464
= 696 12258
imp 20466 89
all 20467
imp 20468 89
+ 12263 142
= 17 20470
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 20469 20475
imp 20476 89
imp 20477 89
imp 14724 20478
imp 20479 89
imp 20480 89
imp 357 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
imp 14735 119
imp 20489 20490
all 20491
all 20492
imp 2079 20493
all 20494
all 5522
ind 2079
spec 2027 5 3915
mp 5519 20498 3915
subst 2351 51 1 14716 20499
intro 20500
intro 20501
gen 20502
gen 20503
mp 20496 20497 20504
= 17 266
imp 20506 89
imp 1282 20507
imp 20508 89
imp 20509 89
all 20510
= 5 705
imp 20512 89
imp 2094 20513
imp 20514 89
imp 20515 89
all 20516
imp 20517 89
imp 7045 20518
spec 2063 17 3915
spec 20519 5 20520
mp 20489 20521 3915
= 17 705
imp 20523 89
imp 2094 20524
imp 20525 89
imp 20526 89
all 20527
= 696 7020
imp 20529 89
all 20530
imp 20531 89
+ 7025 142
= 17 20533
imp 20534 89
all 20535
imp 20536 89
imp 20537 89
imp 20532 20538
imp 20539 89
imp 20540 89
imp 7017 20541
imp 20542 89
imp 20543 89
imp 357 20544
imp 20545 89
imp 20546 89
all 20547
imp 20548 89
imp 20549 89
all 20550
imp 20551 89
= 184 3479
imp 20553 89
all 20554
imp 20555 89
imp 20556 396
all 20557
all 20558
s 1660
* 20560 5
s 20561
= 799 20562
imp 20563 89
all 20564
imp 20565 89
* 1 20562
+ 20567 127
= 17 20568
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
imp 20566 20573
imp 20574 89
imp 20575 89
imp 20559 20576
imp 20577 89
imp 20578 89
imp 357 20579
imp 20580 89
imp 20581 89
all 20582
imp 20583 89
imp 20584 89
all 20585
imp 20586 89
* 697 1
= 5 20588
imp 20589 89
imp 2898 20590
imp 20591 89
imp 20592 89
all 20593
imp 20594 89
imp 20587 20595
spec 2063 127 3915
spec 20596 5 20597
mp 20552 20598 3915
* 697 17
= 20600 1
mp 20523 3915 3915
intro 20602
intro 20603
mp 20525 3915 20604
intro 20605
dne 20606
subst 1283 17 705 20607 4818
= 20600 20588
= 696 1662
imp 20610 89
all 20611
imp 20612 89
+ 1667 142
= 17 20614
imp 20615 89
all 20616
imp 20617 89
imp 20618 89
imp 20613 20619
imp 20620 89
imp 20621 89
imp 2083 20622
imp 20623 89
imp 20624 89
imp 357 20625
imp 20626 89
imp 20627 89
all 20628
imp 20629 89
imp 20630 89
all 20631
imp 20632 89
= 3330 2873
imp 20634 89
all 20635
imp 20636 89
+ 2878 506
= 17 20638
imp 20639 89
all 20640
imp 20641 89
imp 20642 89
imp 20637 20643
imp 20644 89
imp 20645 89
imp 2870 20646
imp 20647 89
imp 20648 89
imp 357 20649
imp 20650 89
imp 20651 89
all 20652
imp 20653 89
imp 20654 89
all 20655
imp 20656 89
imp 2898 2351
imp 20657 20658
imp 4297 119
imp 14498 20660
all 20661
spec 20662 5 3915
spec 20659 1 20663
= 127 702
imp 20665 89
imp 20633 20666
mp 20633 3915 3915
intro 20668
intro 20669
mp 20667 3915 20670
intro 20671
dne 20672
mp 20633 20664 20673
mp 20525 3915 20445
intro 20675
dne 20676
mp 2094 20674 20677
refl 702
law 20679
subst 20609 5 1 20678 20680
subst 20601 705 17 20608 20681
mp 20665 3915 3915
intro 20683
intro 20684
mp 20667 3915 20685
intro 20686
dne 20687
subst 6122 702 17 20682 20688
mp 12710 3915 20689
intro 20690
gen 20691
mp 20528 20599 20692
intro 20693
dne 20694
mp 37 3915 20695
intro 20696
gen 20697
mp 20511 20522 20698
intro 20699
dne 20700
intro 20701
intro 20702
gen 20703
gen 20704
intro 20705
gen 20706
mp 20495 20505 20707
mp 2080 20465 20708
intro 20709
imp 20511 89
= 127 705
imp 20712 89
imp 2094 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
s 20600
= 7 20719
imp 20720 89
all 20721
imp 20722 89
* 1 20719
+ 20724 5
= 127 20725
imp 20726 89
all 20727
imp 20728 89
imp 20729 89
imp 20723 20730
imp 20731 89
imp 20732 89
all 20733
= 506 369
imp 20735 89
all 20736
imp 20737 89
imp 20738 89
imp 367 20739
imp 20740 89
imp 20741 89
all 20742
imp 20743 89
all 20744
spec 480 5 3915
spec 20745 1 20746
spec 478 127 20747
= 142 20588
imp 20749 89
imp 2898 20750
imp 20751 89
imp 20752 89
all 20753
imp 20754 89
spec 20753 1 3915
= 142 350
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
imp 348 20761
imp 20762 89
= 646 369
imp 20764 89
all 20765
imp 20766 89
imp 20767 89
imp 367 20768
imp 20769 89
= 646 388
imp 20771 89
all 20772
imp 20773 89
imp 20774 89
imp 386 20775
imp 20776 89
imp 20770 20777
imp 1252 20778
all 20779
all 20780
= 184 1257
imp 20782 89
all 20783
imp 20784 89
+ 1262 17
= 142 20786
imp 20787 89
all 20788
imp 20789 89
imp 20790 89
imp 20785 20791
imp 20792 89
imp 20793 89
imp 20781 20794
imp 20795 89
imp 20796 89
imp 20763 20797
imp 20798 89
imp 20799 89
all 20800
imp 20801 89
spec 2092 17 3915
= 342 4939
imp 20804 89
all 20805
imp 20806 89
* 1 4939
+ 20808 51
= 127 20809
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
imp 20807 20814
imp 20815 89
* 380 142
s 20817
= 379 20818
imp 20819 89
all 20820
imp 20821 89
* 1 20818
+ 20823 377
= 506 20824
imp 20825 89
all 20826
imp 20827 89
imp 20828 89
imp 20822 20829
imp 20830 89
imp 881 20831
imp 1073 20832
all 20833
all 20834
imp 20835 20733
imp 20836 89
imp 20837 89
imp 20816 20838
imp 20839 89
spec 20800 5 3915
mp 20816 3915 3915
= 799 2871
imp 20843 89
all 20844
imp 20845 89
= 7 526
imp 20847 89
all 20848
imp 20849 89
* 1 526
+ 20851 5
= 646 20852
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
imp 20850 20857
imp 20858 89
s 18312
+ 20860 1
s 261
* 20862 506
s 20863
= 20861 20864
imp 20865 89
all 20866
imp 20867 89
* 1 20864
+ 20869 18312
= 646 20870
imp 20871 89
all 20872
imp 20873 89
imp 20874 89
imp 20868 20875
imp 20876 89
imp 20859 20877
imp 20846 20878
* 380 646
s 20880
= 379 20881
imp 20882 89
all 20883
imp 20884 89
* 1 20881
+ 20886 377
= 653 20887
imp 20888 89
all 20889
imp 20890 89
imp 20891 89
imp 20885 20892
imp 20893 89
imp 662 20894
imp 20556 20895
all 20896
spec 20897 5 3915
spec 20879 1 20898
= 2556 1660
imp 20900 89
all 20901
imp 20902 89
imp 11774 4024
imp 9119 20904
spec 4934 646 4935
spec 20905 907 20906
mp 1073 20907 3915
spec 117 646 3915
mp 20903 20908 20909
mp 12252 20899 20910
mp 881 20911 3915
intro 20912
intro 20913
gen 20914
gen 20915
mp 20835 3915 20916
mp 20732 20917 3915
intro 20918
mp 20837 20842 20919
intro 20920
mp 20840 20841 20921
intro 20922
mp 20802 20803 20923
intro 20924
mp 2094 3915 20925
+ 1094 1
* 12256 17
s 20928
= 20927 20929
imp 20930 89
all 20931
imp 20932 89
* 1 20929
+ 20934 1093
= 127 20935
imp 20936 89
all 20937
imp 20938 89
imp 20939 89
imp 20933 20940
imp 20941 89
= 696 20929
imp 20943 89
all 20944
imp 20945 89
+ 20934 142
= 127 20947
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
imp 20946 20952
imp 20953 89
* 7018 127
s 20955
= 3330 20956
imp 20957 89
all 20958
imp 20959 89
* 1 20956
+ 20961 506
= 142 20962
imp 20963 89
all 20964
imp 20965 89
imp 20966 89
imp 20960 20967
imp 20968 89
= 7 20956
imp 20970 89
all 20971
imp 20972 89
+ 20961 5
= 142 20974
imp 20975 89
all 20976
imp 20977 89
imp 20978 89
imp 20973 20979
imp 20980 89
imp 20981 6122
imp 20969 20982
* 20560 142
s 20984
= 184 20985
imp 20986 89
all 20987
imp 20988 89
* 1 20985
+ 20990 17
= 506 20991
imp 20992 89
all 20993
imp 20994 89
imp 20995 89
imp 20989 20996
imp 20997 89
= 7 20985
imp 20999 89
all 21000
imp 21001 89
+ 20990 5
= 506 21003
imp 21004 89
all 21005
imp 21006 89
imp 21007 89
imp 21002 21008
imp 21009 89
imp 21010 119
imp 20998 21011
all 21012
= 184 526
imp 21014 89
all 21015
imp 21016 89
+ 20851 17
= 646 21018
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
imp 21017 21023
imp 21024 89
imp 20859 119
imp 21025 21026
all 21027
all 21028
= 653 600
imp 21030 89
all 21031
imp 21032 89
imp 21033 89
imp 598 21034
imp 21035 89
= 653 751
imp 21037 89
all 21038
imp 21039 89
imp 21040 89
imp 750 21041
imp 21042 89
imp 21043 119
imp 21036 21044
all 21045
all 21046
all 21047
spec 764 17 3915
spec 21048 5 21049
spec 21029 695 21050
spec 21013 127 21051
spec 20983 705 21052
mp 20954 21053 3915
* 907 127
s 21055
= 7 21056
imp 21057 89
all 21058
imp 21059 89
* 1 21056
+ 21061 5
= 142 21062
imp 21063 89
all 21064
imp 21065 89
imp 21066 89
imp 21060 21067
imp 21068 89
+ 1257 1
= 21070 20956
imp 21071 89
all 21072
imp 21073 89
+ 20961 1256
= 142 21075
imp 21076 89
all 21077
imp 21078 89
imp 21079 89
imp 21074 21080
imp 21081 89
imp 21069 21082
imp 12820 21083
imp 12252 20832
all 21085
spec 21086 142 3915
spec 21084 1 21087
mp 12816 21088 12841
mp 20732 21089 3915
mp 20942 21054 21090
mp 20712 20926 21091
intro 21092
mp 20715 20756 21093
intro 21094
mp 20755 3915 21095
intro 21096
gen 21097
mp 20734 20748 21098
intro 21099
dne 21100
intro 21101
mp 1452 3915 3915
intro 21103
intro 21104
mp 2029 3915 21105
intro 21106
dne 21107
mp 1452 21102 21108
intro 21109
mp 914 3915 3915
intro 21111
intro 21112
mp 2029 3915 21113
intro 21114
dne 21115
mp 914 21110 21116
intro 21117
mp 2030 3915 3915
intro 21119
intro 21120
mp 2032 3915 21121
intro 21122
dne 21123
mp 2030 21118 21124
intro 21125
mp 357 3915 3915
intro 21127
intro 21128
mp 2032 3915 21129
intro 21130
dne 21131
mp 357 21126 21132
intro 21133
mp 2033 21134 3915
mp 20718 3915 21135
intro 21136
gen 21137
mp 2035 3915 21138
intro 21139
dne 21140
mp 20711 3915 21141
intro 21142
gen 21143
mp 2038 3915 21144
intro 21145
dne 21146
intro 21147
gen 21148
gen 21149
mp 2064 20710 21150
intro 21151
= 5 51
= 17 51
= 696 4939
imp 21155 89
all 21156
imp 21157 89
+ 20808 142
= 127 21159
imp 21160 89
all 21161
imp 21162 89
imp 21163 89
imp 21158 21164
imp 21165 89
= 7 4939
imp 21167 89
all 21168
imp 21169 89
+ 20808 5
= 127 21171
imp 21172 89
all 21173
imp 21174 89
imp 21175 89
imp 21170 21176
imp 21177 89
imp 21178 5327
imp 21166 21179
= 184 4950
imp 21181 89
all 21182
imp 21183 89
* 1 4950
+ 21185 17
= 142 21186
imp 21187 89
all 21188
imp 21189 89
imp 21190 89
imp 21184 21191
imp 21192 89
= 7 4950
imp 21194 89
all 21195
imp 21196 89
+ 21185 5
= 142 21198
imp 21199 89
all 21200
imp 21201 89
imp 21202 89
imp 21197 21203
imp 21204 89
imp 21205 119
imp 21193 21206
all 21207
= 646 600
imp 21209 89
all 21210
imp 21211 89
imp 21212 89
imp 598 21213
imp 21214 89
= 646 751
imp 21216 89
all 21217
imp 21218 89
imp 21219 89
imp 750 21220
imp 21221 89
imp 21222 119
imp 21215 21223
all 21224
all 21225
all 21226
spec 764 5 3915
spec 21227 1 21228
spec 762 0 21229
spec 21208 17 21230
spec 21180 51 21231
mp 1425 21232 3915
mp 357 21233 3915
intro 21234
mp 1425 3915 3915
intro 21236
intro 21237
mp 2016 3915 21238
intro 21239
dne 21240
mp 1425 21235 21241
intro 21242
mp 399 3915 3915
intro 21244
intro 21245
mp 2016 3915 21246
intro 21247
dne 21248
mp 399 21243 21249
intro 21250
mp 2017 3915 3915
intro 21252
intro 21253
mp 2019 3915 21254
intro 21255
dne 21256
mp 2017 21251 21257
intro 21258
mp 2019 3915 21129
intro 21260
dne 21261
mp 357 21259 21262
intro 21263
mp 2020 21264 3915
mp 21154 3915 21265
intro 21266
gen 21267
mp 2022 3915 21268
intro 21269
dne 21270
mp 21153 3915 21271
intro 21272
gen 21273
mp 2025 3915 21274
intro 21275
dne 21276
intro 21277
gen 21278
mp 2028 21152 21279
intro 21280
mp 2006 3915 3915
intro 21282
intro 21283
mp 2008 3915 21284
intro 21285
dne 21286
mp 1329 21287 3915
subst 3608 1 0 21288 5387
mp 1330 3915 3915
intro 21290
intro 21291
mp 1987 3915 21292
intro 21293
dne 21294
mp 1329 21295 3915
subst 2351 0 1 21289 21296
mp 119 3915 21297
intro 21298
imp 1687 2759
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 2555 1652
imp 1613 21305
imp 21306 89
imp 21304 21307
imp 21308 89
imp 21309 89
imp 2562 21310
imp 21311 89
imp 21312 89
imp 2102 21313
imp 21314 89
imp 21315 89
all 21316
imp 21317 89
imp 1644 2759
imp 21319 89
imp 21320 89
all 21321
imp 21322 89
imp 21323 21307
imp 21324 89
imp 21325 89
imp 3380 21326
imp 21327 89
imp 21328 89
imp 1943 21329
imp 21330 89
imp 21331 89
all 21332
imp 21333 89
imp 21334 2351
imp 21318 21335
imp 3671 10750
imp 21337 89
imp 21338 89
all 21339
imp 21340 89
imp 10756 1903
imp 1857 21342
imp 21343 89
imp 21341 21344
imp 21345 89
imp 21346 89
imp 11277 21347
imp 21348 89
imp 21349 89
imp 3657 21350
imp 21351 89
imp 21352 89
all 21353
imp 21354 89
imp 1891 10750
imp 21356 89
imp 21357 89
all 21358
imp 21359 89
imp 21360 21344
imp 21361 89
imp 21362 89
imp 10748 21363
imp 21364 89
imp 21365 89
imp 1876 21366
imp 21367 89
imp 21368 89
all 21369
imp 21370 89
imp 21371 119
imp 21355 21372
all 21373
imp 2632 1208
imp 21375 89
imp 21376 89
all 21377
imp 21378 89
imp 1218 2642
imp 2542 21380
imp 21381 89
imp 21379 21382
imp 21383 89
imp 21384 89
imp 1714 21385
imp 21386 89
imp 21387 89
imp 2618 21388
imp 21389 89
imp 21390 89
all 21391
imp 21392 89
imp 2793 1208
imp 21394 89
imp 21395 89
all 21396
imp 21397 89
imp 21398 21382
imp 21399 89
imp 21400 89
imp 1176 21401
imp 21402 89
imp 21403 89
imp 2779 21404
imp 21405 89
imp 21406 89
all 21407
imp 21408 89
imp 21409 119
imp 21393 21410
all 21411
all 21412
spec 1964 17 3915
spec 21413 127 21414
spec 21374 5 21415
spec 21336 1 21416
mp 1986 3915 3915
intro 21418
intro 21419
mp 1987 3915 21420
intro 21421
dne 21422
mp 1289 21423 3915
mp 1985 21417 21424
mp 2005 3915 3915
intro 21426
intro 21427
mp 2008 3915 21428
intro 21429
dne 21430
mp 1289 21431 3915
mp 2004 21425 21432
mp 119 3915 21433
intro 21434
mp 1329 21299 21435
intro 21436
dne 21437
intro 21438
intro 21439
gen 21440
gen 21441
gen 21442
gen 21443
mp 2015 21281 21444
intro 21445
imp 3671 1893
imp 21447 89
imp 21448 89
all 21449
imp 21450 89
imp 21451 1906
imp 21452 89
imp 21453 89
imp 1966 21454
imp 21455 89
imp 21456 89
imp 3657 21457
imp 21458 89
imp 21459 89
all 21460
= 1729 506
imp 21462 89
imp 1846 21463
imp 21464 89
imp 21465 89
all 21466
imp 21467 89
imp 19675 89
imp 1858 21469
imp 1857 21470
imp 21471 89
imp 21468 21472
imp 21473 89
imp 21474 89
imp 1815 21475
imp 21476 89
imp 21477 89
imp 1813 21478
imp 21479 89
imp 2593 2759
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
imp 21485 2767
imp 21486 89
imp 21487 89
imp 2562 21488
imp 21489 89
imp 21490 89
imp 2561 21491
imp 21492 89
= 142 127
imp 21493 21494
imp 13897 21495
= 3261 653
imp 21497 89
imp 12097 21498
imp 21499 89
imp 21500 89
all 21501
imp 21502 89
= 3881 142
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
imp 10756 21508
imp 3880 21509
imp 21510 89
imp 21503 21511
imp 21512 89
imp 21513 89
imp 12083 21514
imp 21515 89
imp 21516 89
imp 12082 21517
imp 21518 89
imp 10767 18085
imp 21519 21520
all 21521
imp 4647 4453
imp 8340 11329
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 21528 11342
imp 21529 89
imp 21530 89
imp 21523 21531
imp 21532 89
imp 21533 89
imp 8326 21534
imp 21535 89
imp 10830 18100
imp 21536 21537
all 21538
all 21539
spec 20238 127 20262
spec 21540 5 21541
spec 21522 17 21542
spec 21496 1 21543
mp 21480 21544 3915
mp 21459 21545 3915
mp 12710 3915 21546
intro 21547
gen 21548
mp 21461 3915 21549
intro 21550
dne 21551
mp 37 3915 21552
intro 21553
gen 21554
mp 1941 3915 21555
intro 21556
dne 21557
intro 21558
intro 21559
gen 21560
gen 21561
gen 21562
gen 21563
mp 1965 21446 21564
intro 21565
imp 1812 89
= 8 506
imp 21568 89
all 21569
imp 21570 89
imp 21571 6122
imp 13718 21572
spec 229 127 3915
spec 21573 5 21574
imp 1846 2444
all 21576
imp 21577 1693
imp 1693 21577
imp 21579 89
imp 21578 21580
imp 1891 1892
all 21582
imp 2632 2758
all 21584
imp 3531 2826
all 21586
imp 21587 18271
imp 18271 21587
imp 21589 89
imp 21588 21590
imp 21591 89
imp 2642 21592
imp 21585 21593
imp 2555 21594
imp 2542 21595
imp 7259 10749
all 21597
imp 12097 2546
all 21599
= 1808 17
imp 21601 89
all 21602
imp 21603 89
imp 21600 21604
imp 21604 21600
imp 21606 89
imp 21605 21607
imp 21608 89
imp 3886 21609
imp 21598 21610
imp 10756 21611
imp 3880 21612
all 21613
imp 7694 1120
all 21615
imp 8340 631
all 21617
= 2556 17
imp 21619 89
all 21620
imp 21621 89
imp 21618 21622
imp 21622 21618
imp 21624 89
imp 21623 21625
imp 21626 89
imp 4212 21627
imp 21616 21628
imp 1131 21629
imp 4206 21630
all 21631
all 21632
imp 7822 1120
all 21634
imp 4345 631
all 21636
imp 21637 1693
imp 1693 21637
imp 21639 89
imp 21638 21640
imp 21641 89
imp 4360 21642
imp 21635 21643
imp 1131 21644
imp 4354 21645
all 21646
all 21647
all 21648
spec 1706 506 3915
spec 21649 127 21650
spec 21633 142 21651
spec 21614 5 21652
spec 21596 1 21653
= 2556 5
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
imp 21659 4439
spec 693 506 3915
spec 21660 51 21661
mp 21567 21662 3915
mp 1857 21654 21663
mp 1858 21664 3915
imp 2775 21585
imp 10767 21598
all 21667
imp 7694 1121
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
imp 1131 4212
imp 4206 21674
imp 21675 89
imp 21673 21676
imp 21677 89
imp 21678 89
imp 300 21679
imp 21680 89
imp 21681 89
imp 7680 21682
imp 21683 89
imp 21684 21616
all 21685
all 21686
spec 1764 506 3915
spec 21687 142 21688
spec 21668 5 21689
spec 21666 1 21690
mp 1914 21691 3915
mp 21583 21665 21692
imp 2775 2766
imp 10767 10758
all 21695
imp 21684 21675
all 21697
all 21698
spec 1769 506 3915
spec 21699 142 21700
spec 21696 5 21701
spec 21694 1 21702
mp 1914 21703 3915
mp 1857 21704 21663
mp 1858 21705 3915
mp 1903 21693 21706
mp 21578 3915 3915
intro 21708
intro 21709
mp 21581 21707 21710
intro 21711
dne 21712
imp 20199 21587
imp 7259 2546
all 21715
imp 10767 21716
all 21717
imp 7694 631
all 21719
imp 21684 21720
all 21721
all 21722
spec 1776 506 3915
spec 21723 142 21724
spec 21718 127 21725
spec 21714 17 21726
mp 1875 21727 3915
mp 21577 21713 21728
mp 1693 21575 21729
imp 1891 2444
all 21731
imp 21732 17425
imp 17425 21732
imp 21734 89
imp 21733 21735
imp 1846 1847
all 21737
imp 3531 2758
all 21739
imp 2632 2826
all 21741
imp 21742 18267
imp 18267 21742
imp 21744 89
imp 21743 21745
imp 21746 89
imp 2642 21747
imp 21740 21748
imp 2555 21749
imp 2542 21750
imp 10992 2546
all 21752
imp 21753 1693
imp 1693 21753
imp 21755 89
imp 21754 21756
imp 21757 89
imp 3886 21758
imp 21598 21759
imp 10756 21760
imp 3880 21761
all 21762
imp 6137 631
all 21764
imp 21765 13714
imp 13714 21765
imp 21767 89
imp 21766 21768
imp 21769 89
imp 4212 21770
imp 21616 21771
imp 1131 21772
imp 4206 21773
all 21774
all 21775
spec 21649 5 21650
spec 21776 142 21777
spec 21763 127 21778
spec 21751 17 21779
mp 1857 21780 21663
mp 1858 21781 3915
imp 20199 21740
spec 21668 127 21689
spec 21783 17 21784
mp 1875 21785 3915
mp 21738 21782 21786
imp 20199 2766
spec 21696 127 21701
spec 21788 17 21789
mp 1875 21790 3915
mp 1857 21791 21663
mp 1858 21792 3915
mp 1864 21787 21793
mp 21733 3915 3915
intro 21795
intro 21796
mp 21736 21794 21797
intro 21798
dne 21799
imp 2775 21742
spec 21718 5 21725
spec 21801 1 21802
mp 1914 21803 3915
mp 21732 21800 21804
mp 17425 21730 21805
mp 1915 3915 21806
intro 21807
imp 1891 1781
imp 21809 89
imp 21810 89
all 21811
imp 21812 89
imp 1787 1903
imp 1857 21814
imp 21815 89
imp 21813 21816
imp 21817 89
imp 21818 89
imp 1779 21819
imp 21820 89
imp 21821 89
imp 1876 21822
imp 21823 89
imp 1778 298
imp 2632 1781
imp 21826 89
imp 21827 89
all 21828
imp 21829 89
imp 1787 2642
imp 2542 21831
imp 21832 89
imp 21830 21833
imp 21834 89
imp 21835 89
imp 21825 21836
imp 21837 89
imp 21838 89
imp 2618 21839
imp 21840 89
imp 21841 298
imp 7259 1781
imp 21843 89
imp 21844 89
all 21845
imp 21846 89
imp 1787 3886
imp 3880 21848
imp 21849 89
imp 21847 21850
imp 21851 89
imp 21852 89
imp 1779 21853
imp 21854 89
imp 21855 89
imp 7243 21856
imp 21857 89
imp 21858 299
all 21859
spec 1801 506 3915
spec 21860 5 21861
spec 21842 1 21862
imp 206 298
= 1729 5
imp 21865 89
imp 2632 21866
imp 21867 89
imp 21868 89
all 21869
imp 21870 89
imp 207 2606
imp 2542 21872
imp 21873 89
imp 21871 21874
imp 21875 89
imp 21876 89
imp 21864 21877
imp 21878 89
imp 21879 89
imp 2618 21880
imp 21881 89
subst 21882 142 0 3915 3915
mp 21824 21863 21883
subst 1163 5 0 21884 5130
imp 1778 1175
imp 17305 89
imp 1846 21887
imp 21888 89
imp 21889 89
all 21890
imp 21891 89
imp 1787 1864
imp 1857 21893
imp 21894 89
imp 21892 21895
imp 21896 89
imp 21897 89
imp 21886 21898
imp 21899 89
imp 21900 89
imp 1813 21901
imp 21902 89
imp 1778 1814
imp 3531 1781
imp 21905 89
imp 21906 89
all 21907
imp 21908 89
imp 21909 21833
imp 21910 89
imp 21911 89
imp 21904 21912
imp 21913 89
imp 21914 89
imp 3517 21915
imp 21916 89
imp 21917 1814
spec 21860 127 21861
spec 21918 17 21919
imp 206 1814
= 3261 5
imp 21922 89
imp 3531 21923
imp 21924 89
imp 21925 89
all 21926
imp 21927 89
imp 207 11754
imp 2542 21929
imp 21930 89
imp 21928 21931
imp 21932 89
imp 21933 89
imp 21921 21934
imp 21935 89
imp 21936 89
imp 3517 21937
imp 21938 89
subst 21939 142 0 3915 3915
mp 21903 21920 21940
subst 6122 0 5 21885 21941
mp 1915 3915 21942
intro 21943
mp 1858 21808 21944
intro 21945
dne 21946
mp 1915 3915 21947
intro 21948
imp 2775 2618
imp 10767 7243
all 21951
imp 21684 7680
all 21953
all 21954
spec 1806 506 3915
spec 21955 142 21956
spec 21952 5 21957
spec 21950 1 21958
mp 1914 21959 3915
mp 1812 21960 3915
subst 1163 5 0 21961 5130
imp 20199 3517
spec 21952 127 21957
spec 21963 17 21964
mp 1875 21965 3915
mp 1812 21966 3915
subst 6122 0 5 21962 21967
mp 1915 3915 21968
intro 21969
mp 21567 21949 21970
intro 21971
dne 21972
intro 21973
intro 21974
gen 21975
gen 21976
gen 21977
gen 21978
gen 21979
gen 21980
mp 1923 21566 21981
intro 21982
mp 1068 3915 3915
intro 21984
mp 1139 3915 3915
intro 21986
intro 21987
mp 1141 3915 21988
intro 21989
dne 21990
mp 1139 21985 21991
intro 21992
mp 1126 3915 3915
intro 21994
intro 21995
mp 1141 3915 21996
intro 21997
dne 21998
mp 1126 21993 21999
intro 22000
mp 1142 3915 3915
intro 22002
intro 22003
mp 1144 3915 22004
intro 22005
dne 22006
mp 1142 22001 22007
intro 22008
mp 300 3915 3915
intro 22010
intro 22011
mp 1144 3915 22012
intro 22013
dne 22014
mp 300 22009 22015
intro 22016
mp 1145 3915 3915
intro 22018
intro 22019
mp 1147 3915 22020
intro 22021
dne 22022
mp 1145 22017 22023
intro 22024
mp 1069 3915 3915
intro 22026
intro 22027
mp 1147 3915 22028
intro 22029
dne 22030
mp 1069 22025 22031
intro 22032
mp 1148 22033 3915
intro 22034
intro 22035
gen 22036
gen 22037
gen 22038
gen 22039
mp 1807 21983 22040
intro 22041
mp 1778 3915 5084
intro 22043
mp 1789 3915 3915
intro 22045
intro 22046
mp 1791 3915 22047
intro 22048
dne 22049
mp 1789 22044 22050
intro 22051
mp 1786 3915 3915
intro 22053
intro 22054
mp 1791 3915 22055
intro 22056
dne 22057
mp 1786 22052 22058
intro 22059
mp 1792 3915 3915
intro 22061
intro 22062
mp 1794 3915 22063
intro 22064
dne 22065
mp 1792 22060 22066
intro 22067
mp 1779 3915 3915
intro 22069
intro 22070
mp 1794 3915 22071
intro 22072
dne 22073
mp 1779 22068 22074
intro 22075
mp 1795 3915 3915
intro 22077
intro 22078
mp 1797 3915 22079
intro 22080
dne 22081
mp 1795 22076 22082
intro 22083
mp 1174 3915 3915
intro 22085
intro 22086
mp 1797 3915 22087
intro 22088
dne 22089
mp 1174 22084 22090
intro 22091
mp 1798 22092 3915
intro 22093
gen 22094
gen 22095
gen 22096
mp 1802 22042 22097
intro 22098
spec 629 5 3915
imp 1728 1730
imp 1875 22101
imp 3531 2595
imp 22103 89
imp 22104 89
all 22105
imp 22106 89
imp 22107 2609
imp 22108 89
imp 22109 89
imp 12063 22110
imp 22111 89
imp 22112 89
imp 3517 22113
imp 22114 89
imp 1846 1892
imp 22115 22116
all 22117
imp 2793 2758
imp 11300 22119
all 22120
all 22121
imp 4253 1731
imp 22123 89
imp 22124 89
all 22125
imp 22126 89
= 4207 17
imp 22128 89
all 22129
imp 22130 89
imp 22131 89
imp 1218 22132
imp 4206 22133
imp 22134 89
imp 22127 22135
imp 22136 89
imp 22137 89
imp 1714 22138
imp 22139 89
imp 22140 89
imp 4239 22141
imp 22142 89
imp 7259 1120
imp 22143 22144
all 22145
all 22146
all 22147
spec 1758 142 3915
spec 22148 127 22149
spec 22122 17 22150
spec 22118 5 22151
spec 22102 1 22152
mp 1752 22153 3915
mp 1119 22154 3915
mp 1120 22100 22155
intro 22156
intro 22157
gen 22158
intro 22159
gen 22160
gen 22161
gen 22162
gen 22163
mp 1777 22099 22164
intro 22165
mp 1130 3915 3915
mp 1131 22167 3915
intro 22168
mp 1139 22169 21991
intro 22170
mp 1126 22171 21999
intro 22172
mp 1142 22173 22007
intro 22174
mp 300 22175 22015
intro 22176
mp 1145 22177 22023
intro 22178
mp 1069 22179 22031
intro 22180
mp 1148 22181 3915
intro 22182
intro 22183
intro 22184
gen 22185
gen 22186
gen 22187
gen 22188
mp 1770 22166 22189
intro 22190
intro 22155
gen 22192
intro 22193
gen 22194
gen 22195
gen 22196
gen 22197
mp 1765 22191 22198
intro 22199
= 12015 142
imp 1717 1580
imp 22202 89
imp 22203 89
imp 357 22204
imp 22205 89
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
all 22210
imp 22211 89
imp 1835 20622
imp 22213 89
imp 22214 89
imp 357 22215
imp 22216 89
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
imp 1846 119
imp 22223 22224
imp 3520 16274
imp 22226 89
imp 22227 89
imp 357 22228
imp 22229 89
imp 22230 89
all 22231
imp 22232 89
imp 22233 89
all 22234
imp 22235 89
imp 3531 119
imp 22236 22237
all 22238
imp 7248 1489
imp 22240 89
imp 22241 89
imp 357 22242
imp 22243 89
imp 22244 89
all 22245
imp 22246 89
imp 22247 89
all 22248
imp 22249 89
imp 7259 119
imp 22250 22251
all 22252
all 22253
spec 1505 506 3915
spec 22254 127 22255
spec 22239 1 22256
spec 22225 5 22257
mp 1728 22258 3915
mp 22212 22259 3915
subst 1847 1 5 22260 3915
intro 22261
mp 1730 3915 3915
intro 22263
intro 22264
mp 1732 3915 22265
intro 22266
dne 22267
mp 1730 22262 22268
intro 22269
mp 1728 3915 3915
intro 22271
intro 22272
mp 1732 3915 22273
intro 22274
dne 22275
mp 1728 22270 22276
intro 22277
mp 1733 22278 3915
mp 22201 3915 22279
intro 22280
gen 22281
mp 1735 3915 22282
intro 22283
dne 22284
intro 22285
mp 1743 3915 3915
intro 22287
intro 22288
mp 1745 3915 22289
intro 22290
dne 22291
mp 1743 22286 22292
intro 22293
mp 1736 3915 3915
intro 22295
intro 22296
mp 1745 3915 22297
intro 22298
dne 22299
mp 1736 22294 22300
intro 22301
mp 1746 3915 3915
intro 22303
intro 22304
mp 1748 3915 22305
intro 22306
dne 22307
mp 1746 22302 22308
intro 22309
mp 1714 3915 3915
intro 22311
intro 22312
mp 1748 3915 22313
intro 22314
dne 22315
mp 1714 22310 22316
intro 22317
mp 1749 3915 3915
intro 22319
intro 22320
mp 1751 3915 22321
intro 22322
dne 22323
mp 1749 22318 22324
intro 22325
mp 1713 3915 3915
intro 22327
intro 22328
mp 1751 3915 22329
intro 22330
dne 22331
mp 1713 22326 22332
intro 22333
mp 1752 22334 3915
intro 22335
intro 22336
gen 22337
gen 22338
gen 22339
gen 22340
gen 22341
mp 1759 22200 22342
intro 22343
imp 1644 89
all 22345
imp 817 1832
all 22347
all 22348
imp 22349 895
imp 22350 89
imp 22351 89
imp 357 22352
imp 22353 89
imp 22354 89
all 22355
imp 22356 89
imp 22357 89
all 22358
imp 22359 89
imp 22360 89
all 22361
imp 22362 89
spec 1384 142 3915
spec 22363 5 22364
imp 2921 89
all 22366
imp 817 2579
all 22368
all 22369
imp 22370 895
imp 22371 89
imp 22372 89
imp 357 22373
imp 22374 89
imp 22375 89
all 22376
imp 22377 89
imp 22378 89
all 22379
imp 22380 89
imp 22381 89
all 22382
imp 22383 89
spec 1384 506 3915
spec 22384 142 22385
= 19108 506
imp 22387 89
all 22388
imp 22389 89
= 19108 2464
imp 22391 89
all 22392
imp 22393 89
* 19273 1
= 22395 163
imp 22396 89
all 22397
imp 22398 89
imp 22399 3885
imp 1131 22400
* 161 1
= 22402 2273
imp 22403 89
all 22404
imp 22405 89
imp 22406 1389
imp 1218 22407
all 22408
spec 1608 5 3915
spec 22409 646 22410
spec 22401 17 22411
subst 17304 12015 142 3915 17309
subst 7323 12015 0 17307 22413
mp 1814 3915 22414
intro 22415
mp 1313 22412 22416
= 22395 5
imp 22418 89
all 22419
imp 22420 89
subst 22421 142 12015 22413 3915
mp 22394 22417 22422
mp 13885 3915 22423
intro 22424
= 19108 5
imp 22426 89
all 22427
imp 22428 89
= 22395 17
imp 22430 89
all 22431
imp 22432 89
imp 1389 22421
imp 22433 22434
* 19442 1
= 22436 17
imp 22437 89
all 22438
imp 22439 89
= 22436 5
imp 22441 89
all 22442
imp 22443 89
imp 1389 22444
imp 22440 22445
all 22446
spec 1393 1395 3915
spec 22447 1 22448
spec 22435 142 22449
imp 7014 1832
all 22451
all 22452
s 19442
+ 22454 1
= 22455 7020
imp 22456 89
all 22457
imp 22458 89
+ 7025 19442
= 17 22460
imp 22461 89
all 22462
imp 22463 89
imp 22464 89
imp 22459 22465
imp 22466 89
imp 22467 89
imp 22453 22468
imp 22469 89
imp 22470 89
imp 357 22471
imp 22472 89
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
= 696 646
imp 22480 89
all 22481
imp 22482 89
imp 20556 2579
all 22484
all 22485
* 506 1614
s 22487
+ 22488 1
= 22489 20562
imp 22490 89
all 22491
imp 22492 89
+ 20567 22487
= 17 22494
imp 22495 89
all 22496
imp 22497 89
imp 22498 89
imp 22493 22499
imp 22500 89
imp 22501 89
imp 22486 22502
imp 22503 89
imp 22504 89
imp 357 22505
imp 22506 89
imp 22507 89
all 22508
imp 22509 89
imp 22510 89
all 22511
imp 22512 89
imp 14054 22421
imp 22513 22514
imp 12812 22515
= 5951 824
imp 22517 89
all 22518
imp 22519 89
imp 2957 3857
all 22521
all 22522
= 696 2963
imp 22524 89
all 22525
imp 22526 89
+ 2968 142
= 17 22528
imp 22529 89
all 22530
imp 22531 89
imp 22532 89
imp 22527 22533
imp 22534 89
imp 22535 89
imp 22523 22536
imp 22537 89
imp 22538 89
imp 357 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
imp 22544 89
all 22545
imp 22546 89
imp 4479 3857
all 22548
all 22549
imp 22550 4498
imp 22551 89
imp 22552 89
imp 357 22553
imp 22554 89
imp 22555 89
all 22556
imp 22557 89
imp 22558 89
all 22559
imp 22560 89
imp 22561 1389
imp 22547 22562
imp 22520 22563
all 22564
imp 7560 4167
all 22566
all 22567
= 696 7566
imp 22569 89
all 22570
imp 22571 89
+ 7571 142
= 17 22573
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
imp 22572 22578
imp 22579 89
imp 22580 89
imp 22568 22581
imp 22582 89
imp 22583 89
imp 357 22584
imp 22585 89
imp 22586 89
all 22587
imp 22588 89
imp 22589 89
all 22590
imp 22591 89
imp 7694 1389
imp 22592 22593
imp 5969 22594
all 22595
all 22596
imp 4390 1580
imp 22598 89
imp 22599 89
imp 357 22600
imp 22601 89
imp 22602 89
all 22603
imp 22604 89
imp 22605 89
all 22606
imp 22607 89
imp 7822 1389
imp 22608 22609
imp 147 22610
all 22611
all 22612
all 22613
spec 1598 646 3915
spec 22614 261 22615
spec 22597 506 22616
spec 22565 1395 22617
spec 22516 1 22618
= 1808 142
imp 22620 89
all 22621
imp 22622 89
imp 22623 89
spec 21660 127 21661
mp 22624 22625 3915
mp 22483 22619 22626
imp 3660 1580
imp 22628 89
imp 22629 89
imp 357 22630
imp 22631 89
imp 22632 89
all 22633
imp 22634 89
imp 22635 89
all 22636
imp 22637 89
* 127 1614
s 22639
+ 22640 1
= 22641 20562
imp 22642 89
all 22643
imp 22644 89
+ 20567 22639
= 17 22646
imp 22647 89
all 22648
imp 22649 89
imp 22650 89
imp 22645 22651
imp 22652 89
imp 22653 89
imp 22486 22654
imp 22655 89
imp 22656 89
imp 357 22657
imp 22658 89
imp 22659 89
all 22660
imp 22661 89
imp 22662 89
all 22663
imp 22664 89
imp 2593 22665
imp 911 3857
all 22667
all 22668
* 127 1816
s 22670
+ 22671 1
= 22672 920
imp 22673 89
all 22674
imp 22675 89
+ 925 22670
= 17 22677
imp 22678 89
all 22679
imp 22680 89
imp 22681 89
imp 22676 22682
imp 22683 89
imp 22684 89
imp 22669 22685
imp 22686 89
imp 22687 89
imp 357 22688
imp 22689 89
imp 22690 89
all 22691
imp 22692 89
imp 22693 89
all 22694
imp 22695 89
imp 11364 22696
all 22697
spec 1063 646 3915
spec 22698 127 22699
spec 22666 5 22700
mp 22638 22701 3915
mp 22479 22627 22702
mp 2921 22703 3915
mp 22429 22450 22704
imp 14054 2444
spec 22706 1 3915
mp 2921 22707 3915
mp 510 22705 22708
mp 22390 22425 22709
intro 22710
imp 2593 1847
spec 22712 5 3915
mp 22638 22713 3915
mp 22201 22711 22714
mp 89 3915 22715
intro 22716
gen 22717
mp 22367 22386 22718
intro 22719
dne 22720
mp 89 3915 22721
intro 22722
gen 22723
mp 22346 22365 22724
intro 22725
dne 22726
intro 22727
dne 22728
intro 22729
mp 1694 3915 22730
imp 3671 89
all 22732
spec 22384 17 22385
imp 1389 1136
imp 19736 22735
all 22736
spec 1393 5 3915
spec 22737 1 22738
spec 1391 142 22739
imp 2910 16274
imp 22741 89
imp 22742 89
imp 357 22743
imp 22744 89
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
= 2556 506
imp 22752 89
all 22753
imp 22754 89
imp 14043 20364
imp 22756 89
imp 22757 89
imp 357 22758
imp 22759 89
imp 22760 89
all 22761
imp 22762 89
imp 22763 89
all 22764
imp 22765 89
imp 2593 1222
imp 22766 22767
imp 22755 22768
= 3835 646
imp 22770 89
all 22771
imp 22772 89
imp 22550 20390
imp 22774 89
imp 22775 89
imp 357 22776
imp 22777 89
imp 22778 89
all 22779
imp 22780 89
imp 22781 89
all 22782
imp 22783 89
imp 4101 1389
imp 22784 22785
imp 22773 22786
all 22787
= 4140 127
imp 22789 89
all 22790
imp 22791 89
imp 7505 4167
all 22793
all 22794
= 696 7511
imp 22796 89
all 22797
imp 22798 89
+ 7516 142
= 17 22800
imp 22801 89
all 22802
imp 22803 89
imp 22804 89
imp 22799 22805
imp 22806 89
imp 22807 89
imp 22795 22808
imp 22809 89
imp 22810 89
imp 357 22811
imp 22812 89
imp 22813 89
all 22814
imp 22815 89
imp 22816 89
all 22817
imp 22818 89
imp 22819 22593
imp 22792 22820
all 22821
all 22822
spec 22614 506 22615
spec 22823 127 22824
spec 22788 5 22825
spec 22769 1 22826
mp 22623 22827 3915
mp 22751 22828 3915
mp 3671 22829 3915
mp 1389 22740 22830
spec 508 17 3915
spec 22712 1 3915
mp 3671 22833 3915
mp 1730 22832 22834
intro 22835
mp 510 22831 22836
mp 18583 3915 22837
intro 22838
gen 22839
mp 22733 22734 22840
intro 22841
dne 22842
intro 22843
gen 22844
intro 22845
mp 1695 22731 22846
intro 22847
intro 22848
intro 22849
intro 22850
intro 22851
gen 22852
gen 22853
gen 22854
gen 22855
gen 22856
mp 1707 22344 22857
intro 22858
spec 422 1 3915
= 142 208
imp 22861 89
all 22862
spec 213 127 3915
mp 1218 22864 3915
= 163 17
* 163 208
= 22867 235
* 161 208
* 127 208
= 22869 22870
= 161 127
imp 22871 22872
* 1529 208
= 22874 236
= 1529 5
imp 22875 22876
all 22877
spec 244 163 3915
spec 22878 17 22879
spec 22873 1 22880
= 22402 420
* 161 506
= 22883 1
* 2657 17
= 22885 1
= 1647 12306
spec 66 142 3915
spec 22887 17 22888
subst 22886 161 2459 22889 3915
= 1 22885
* 17135 17
= 22892 1
* 142 2454
= 22894 1
* 12025 142
spec 16450 142 16451
= 22883 12306
spec 12532 5 12533
refl 17360
law 22900
subst 22898 163 12025 22899 22901
= 1 22883
* 142 70
= 22402 22904
spec 16437 5 16438
spec 22905 142 22906
subst 22903 17360 17351 22907 22901
subst 22895 17360 22896 22902 22908
subst 22895 22896 16389 22897 22909
* 142 5804
= 22911 1132
spec 22887 5 22888
refl 17374
law 22914
subst 22912 2273 12019 22913 22915
* 17135 1
* 142 1647
= 22917 22918
spec 16437 142 16438
spec 22919 5 22920
subst 22893 17374 17351 22916 22921
subst 22893 17351 16389 22910 22922
= 22885 1729
spec 22887 127 22888
refl 17334
law 22926
subst 22924 2336 10937 22925 22927
subst 22886 17348 16389 22923 22928
subst 22891 17334 16389 22929 22927
subst 22884 22896 16389 22897 22902
subst 22884 16389 17334 22930 22931
subst 22884 17334 2459 22890 22932
subst 22882 142 208 3915 22933
mp 22868 22881 22934
mp 22866 3915 22935
intro 22936
gen 22937
mp 22863 22865 22938
intro 22939
dne 22940
mp 1386 22860 22941
intro 22942
mp 424 3915 22943
intro 22944
gen 22945
mp 1603 3915 22946
intro 22947
dne 22948
intro 22949
intro 22950
gen 22951
gen 22952
gen 22953
mp 1609 22859 22954
intro 22955
spec 22384 1 22385
= 3330 1662
imp 22958 89
all 22959
imp 22960 89
+ 1667 506
= 17 22962
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
imp 22961 22967
imp 22968 89
imp 22969 89
imp 1835 22970
imp 22971 89
imp 22972 89
imp 357 22973
imp 22974 89
imp 22975 89
all 22976
imp 22977 89
imp 22978 89
all 22979
imp 22980 89
= 16235 1662
imp 22982 89
all 22983
imp 22984 89
+ 1667 16233
= 17 22986
imp 22987 89
all 22988
imp 22989 89
imp 22990 89
imp 22985 22991
imp 22992 89
imp 22993 89
imp 1835 22994
imp 22995 89
imp 22996 89
imp 357 22997
imp 22998 89
imp 22999 89
all 23000
imp 23001 89
imp 23002 89
all 23003
imp 23004 89
* 653 142
s 23006
+ 23007 1
= 23008 2873
imp 23009 89
all 23010
imp 23011 89
+ 2878 23006
= 17 23013
imp 23014 89
all 23015
imp 23016 89
imp 23017 89
imp 23012 23018
imp 23019 89
imp 23020 89
imp 3520 23021
imp 23022 89
imp 23023 89
imp 357 23024
imp 23025 89
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
all 23030
imp 23031 89
imp 3531 19691
imp 23032 23033
imp 12086 14487
imp 23035 89
imp 23036 89
imp 357 23037
imp 23038 89
imp 23039 89
all 23040
imp 23041 89
imp 23042 89
all 23043
imp 23044 89
imp 12097 119
imp 23045 23046
all 23047
imp 7683 1489
imp 23049 89
imp 23050 89
imp 357 23051
imp 23052 89
imp 23053 89
all 23054
imp 23055 89
imp 23056 89
all 23057
imp 23058 89
imp 7694 119
imp 23059 23060
all 23061
all 23062
spec 1505 646 3915
spec 23063 142 23064
spec 23048 420 23065
spec 23034 17 23066
imp 645 2579
all 23068
all 23069
= 23008 20860
imp 23071 89
all 23072
imp 23073 89
* 1 20860
+ 23075 23006
= 17 23076
imp 23077 89
all 23078
imp 23079 89
imp 23080 89
imp 23074 23081
imp 23082 89
imp 23083 89
imp 23070 23084
imp 23085 89
imp 23086 89
imp 357 23087
imp 23088 89
imp 23089 89
all 23090
imp 23091 89
imp 23092 89
all 23093
imp 23094 89
+ 1816 653
= 184 23096
imp 23097 89
all 23098
imp 23099 89
imp 23100 2579
all 23101
all 23102
s 4912
+ 23104 1
+ 857 506
s 23106
* 23107 5
s 23108
= 23105 23109
imp 23110 89
all 23111
imp 23112 89
* 1 23109
+ 23114 4912
= 17 23115
imp 23116 89
all 23117
imp 23118 89
imp 23119 89
imp 23113 23120
imp 23121 89
imp 23122 89
imp 23103 23123
imp 23124 89
imp 23125 89
imp 357 23126
imp 23127 89
imp 23128 89
all 23129
imp 23130 89
imp 23131 89
all 23132
imp 23133 89
imp 2793 23134
imp 11951 3857
all 23136
all 23137
s 18111
+ 23139 1
= 23140 11958
imp 23141 89
all 23142
imp 23143 89
+ 11963 18111
= 17 23145
imp 23146 89
all 23147
imp 23148 89
imp 23149 89
imp 23144 23150
imp 23151 89
imp 23152 89
imp 23138 23153
imp 23154 89
imp 23155 89
imp 357 23156
imp 23157 89
imp 23158 89
all 23159
imp 23160 89
imp 23161 89
all 23162
imp 23163 89
imp 11364 23164
all 23165
= 5951 2873
imp 23167 89
all 23168
imp 23169 89
+ 2878 646
= 17 23171
imp 23172 89
all 23173
imp 23174 89
imp 23175 89
imp 23170 23176
imp 23177 89
imp 23178 89
imp 2910 23179
imp 23180 89
imp 23181 89
imp 357 23182
imp 23183 89
imp 23184 89
all 23185
imp 23186 89
imp 23187 89
all 23188
imp 23189 89
imp 16290 4167
all 23191
all 23192
imp 23193 16311
imp 23194 89
imp 23195 89
imp 357 23196
imp 23197 89
imp 23198 89
all 23199
imp 23200 89
imp 23201 89
all 23202
imp 23203 89
imp 11444 23204
all 23205
all 23206
imp 14054 23207
spec 12006 506 12007
spec 23208 127 23209
mp 23190 23210 3915
spec 23166 5 23211
spec 23135 1 23212
mp 22360 23213 3915
subst 23095 613 142 3915 23214
mp 23005 23067 23215
mp 22981 23216 3915
= 420 420
= 1132 2273
imp 23219 89
spec 23220 1 3915
mp 23218 23221 17261
intro 23222
subst 1651 420 17 23217 23223
mp 2299 3915 23224
intro 23225
gen 23226
mp 22362 22957 23227
intro 23228
dne 23229
mp 424 3915 23230
intro 23231
gen 23232
mp 146 3915 23233
intro 23234
dne 23235
intro 23236
intro 23237
intro 23238
gen 23239
gen 23240
gen 23241
gen 23242
gen 23243
mp 1599 22956 23244
intro 23245
+ 824 907
= 184 23247
imp 23248 89
all 23249
imp 23250 89
imp 23251 1089
all 23252
all 23253
+ 646 695
s 23255
* 23256 5
s 23257
= 1531 23258
imp 23259 89
all 23260
imp 23261 89
* 1 23258
+ 23263 1529
= 17 23264
imp 23265 89
all 23266
imp 23267 89
imp 23268 89
imp 23262 23269
imp 23270 89
imp 23271 89
imp 23254 23272
imp 23273 89
imp 23274 89
imp 357 23275
imp 23276 89
imp 23277 89
all 23278
imp 23279 89
imp 23280 89
all 23281
imp 23282 89
imp 12305 23283
all 23284
imp 1562 23285
all 23286
imp 13982 1426
imp 23288 89
imp 23289 89
imp 357 23290
imp 23291 89
imp 23292 89
all 23293
imp 23294 89
imp 23295 89
all 23296
imp 23297 89
= 184 10337
imp 23299 89
all 23300
imp 23301 89
imp 23302 1192
all 23303
all 23304
* 8202 5
s 23306
= 11882 23307
imp 23308 89
all 23309
imp 23310 89
* 1 23307
+ 23312 2336
= 17 23313
imp 23314 89
all 23315
imp 23316 89
imp 23317 89
imp 23311 23318
imp 23319 89
imp 23320 89
imp 23305 23321
imp 23322 89
imp 23323 89
imp 357 23324
imp 23325 89
imp 23326 89
all 23327
imp 23328 89
imp 23329 89
all 23330
imp 23331 89
imp 23298 23332
all 23333
ind 1562
+ 824 0
= 184 23336
imp 23337 89
all 23338
imp 23339 89
imp 23340 1089
all 23341
all 23342
* 8204 5
s 23344
= 799 23345
imp 23346 89
all 23347
imp 23348 89
* 1 23345
+ 23350 127
= 17 23351
imp 23352 89
all 23353
imp 23354 89
imp 23355 89
imp 23349 23356
imp 23357 89
imp 23358 89
imp 23343 23359
imp 23360 89
imp 23361 89
imp 357 23362
imp 23363 89
imp 23364 89
all 23365
imp 23366 89
imp 23367 89
all 23368
imp 23369 89
= 1 69
imp 13824 1161
spec 1439 127 3915
spec 23372 1 23373
mp 23298 23374 3915
subst 3608 1 51 23375 5387
spec 53 5 3915
subst 17462 51 1 23376 23377
refl 59
law 23379
subst 23371 59 5 23378 23380
imp 645 1089
all 23382
all 23383
= 3330 20860
imp 23385 89
all 23386
imp 23387 89
+ 23075 506
= 17 23389
imp 23390 89
all 23391
imp 23392 89
imp 23393 89
imp 23388 23394
imp 23395 89
imp 23396 89
imp 23384 23397
imp 23398 89
imp 23399 89
imp 357 23400
imp 23401 89
imp 23402 89
all 23403
imp 23404 89
imp 23405 89
all 23406
imp 23407 89
= 1 10362
refl 4981
law 23410
subst 23409 4981 17 10366 23411
subst 23408 17 4981 23412 3915
subst 23370 5 59 23381 23413
intro 23414
gen 23415
mp 23334 23335 23416
imp 12252 1630
all 23418
all 23419
imp 23420 12272
imp 23421 89
imp 23422 89
imp 357 23423
imp 23424 89
imp 23425 89
all 23426
imp 23427 89
imp 23428 89
all 23429
imp 23430 89
= 5 11301
imp 23432 89
imp 3671 23433
imp 23434 89
imp 23435 89
all 23436
imp 23437 89
imp 23431 23438
imp 911 1832
all 23440
all 23441
imp 23442 1453
imp 23443 89
imp 23444 89
imp 357 23445
imp 23446 89
imp 23447 89
all 23448
imp 23449 89
imp 23450 89
all 23451
imp 23452 89
= 5 10180
imp 23454 89
imp 2793 23455
imp 23456 89
imp 23457 89
all 23458
imp 23459 89
imp 23453 23460
all 23461
spec 1475 142 3915
spec 23462 5 23463
spec 23439 1 23464
mp 12305 23465 3915
+ 857 1660
= 184 23467
imp 23468 89
all 23469
imp 23470 89
imp 23471 1630
all 23472
all 23473
s 6817
+ 23475 1
+ 653 697
s 23477
* 23478 5
s 23479
= 23476 23480
imp 23481 89
all 23482
imp 23483 89
* 1 23480
+ 23485 6817
= 17 23486
imp 23487 89
all 23488
imp 23489 89
imp 23490 89
imp 23484 23491
imp 23492 89
imp 23493 89
imp 23474 23494
imp 23495 89
imp 23496 89
imp 357 23497
imp 23498 89
imp 23499 89
all 23500
imp 23501 89
imp 23502 89
all 23503
imp 23504 89
+ 1614 2871
= 184 23506
imp 23507 89
all 23508
imp 23509 89
imp 23510 1832
all 23511
all 23512
s 23247
* 23514 5
s 23515
= 799 23516
imp 23517 89
all 23518
imp 23519 89
* 1 23516
+ 23521 127
= 17 23522
imp 23523 89
all 23524
imp 23525 89
imp 23526 89
imp 23520 23527
imp 23528 89
imp 23529 89
imp 23513 23530
imp 23531 89
imp 23532 89
imp 357 23533
imp 23534 89
imp 23535 89
all 23536
imp 23537 89
imp 23538 89
all 23539
imp 23540 89
* 420 506
* 2273 646
= 23543 1
* 127 12306
* 142 1395
= 23546 1132
subst 1163 5 12306 3915 5130
refl 23545
law 23549
subst 23547 12306 5 23548 23550
* 1 1034
= 1 23546
= 23546 1
* 1465 506
spec 16420 506 16421
= 23543 11301
refl 23542
law 23558
subst 23557 420 1465 16426 23559
= 1 23543
spec 16433 506 16439
subst 23561 23542 23545 23562 23559
subst 23554 23542 23555 23560 23563
subst 23554 23555 23552 23556 23564
subst 23553 23545 23552 23565 23550
subst 23544 23555 23552 23556 23560
subst 23544 23552 23545 23566 23567
subst 23544 23545 163 23551 23568
imp 645 1832
all 23570
all 23571
* 23006 857
s 23573
+ 23574 1
= 23575 20860
imp 23576 89
all 23577
imp 23578 89
+ 23075 23573
= 17 23580
imp 23581 89
all 23582
imp 23583 89
imp 23584 89
imp 23579 23585
imp 23586 89
imp 23587 89
imp 23572 23588
imp 23589 89
imp 23590 89
imp 357 23591
imp 23592 89
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
+ 142 183
= 5891 1
+ 51 6120
+ 506 261
= 1 23603
= 23603 1
+ 142 10197
+ 506 9647
= 23607 1
+ 51 148
+ 51 5890
= 23610 249
refl 23609
law 23612
subst 23611 148 6120 14035 23613
spec 9659 17 9665
subst 23608 23609 23602 23614 23615
= 23603 1708
refl 23600
law 23618
subst 23617 183 10197 10376 23619
subst 23605 23606 23602 23616 23620
subst 23604 23600 23602 23621 23619
+ 6120 51
+ 127 506
+ 23624 51
= 23625 1
+ 17 9609
spec 10392 142 10398
+ 17 9599
+ 127 8194
= 23630 128
refl 23629
law 23632
subst 23631 9599 9609 9625 23633
+ 23624 1
+ 127 1708
= 23635 23636
spec 10446 142 10447
spec 23637 51 23638
subst 23626 23629 23627 23634 23639
subst 23626 23627 23602 23628 23640
s 6120
= 1 23625
+ 6120 0
s 23644
+ 23624 0
s 23646
= 23647 208
add0 6120
law 23649
refl 23645
law 23651
subst 23648 23644 6120 23650 23652
addS 6120 0
law 23654
subst 23626 23645 23642 23653 23655
refl 23623
law 23657
subst 23643 23623 23642 23656 23658
= 5891 208
refl 3739
law 23661
subst 23660 148 6120 14035 23662
subst 23601 23642 23623 23659 23663
subst 23601 23623 23602 23641 23664
subst 23601 23602 23600 23622 23665
imp 3268 1630
all 23667
all 23668
= 16235 3275
imp 23670 89
all 23671
imp 23672 89
+ 3280 16233
= 17 23674
imp 23675 89
all 23676
imp 23677 89
imp 23678 89
imp 23673 23679
imp 23680 89
imp 23681 89
imp 23669 23682
imp 23683 89
imp 23684 89
imp 357 23685
imp 23686 89
imp 23687 89
all 23688
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 11710 1832
all 23694
all 23695
imp 23696 11730
imp 23697 89
imp 23698 89
imp 357 23699
imp 23700 89
imp 23701 89
all 23702
imp 23703 89
imp 23704 89
all 23705
imp 23706 89
s 11706
= 184 23708
imp 23709 89
all 23710
imp 23711 89
imp 23712 1832
all 23713
all 23714
s 19404
+ 23716 1
s 11714
* 23718 5
s 23719
= 23717 23720
imp 23721 89
all 23722
imp 23723 89
* 1 23720
+ 23725 19404
= 17 23726
imp 23727 89
all 23728
imp 23729 89
imp 23730 89
imp 23724 23731
imp 23732 89
imp 23733 89
imp 23715 23734
imp 23735 89
imp 23736 89
imp 357 23737
imp 23738 89
imp 23739 89
all 23740
imp 23741 89
imp 23742 89
all 23743
imp 23744 89
imp 23707 23745
imp 911 2579
all 23747
all 23748
= 22641 920
imp 23750 89
all 23751
imp 23752 89
+ 925 22639
= 17 23754
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
imp 23753 23759
imp 23760 89
imp 23761 89
imp 23749 23762
imp 23763 89
imp 23764 89
imp 357 23765
imp 23766 89
imp 23767 89
all 23768
imp 23769 89
imp 23770 89
all 23771
imp 23772 89
imp 22381 23773
all 23774
spec 1063 506 3915
spec 23775 148 23776
spec 23746 420 23777
= 23105 11716
imp 23779 89
all 23780
imp 23781 89
+ 11721 4912
= 17 23783
imp 23784 89
all 23785
imp 23786 89
imp 23787 89
imp 23782 23788
imp 23789 89
imp 23790 89
imp 23696 23791
imp 23792 89
imp 23793 89
imp 357 23794
imp 23795 89
imp 23796 89
all 23797
imp 23798 89
imp 23799 89
all 23800
imp 23801 89
imp 3671 23802
spec 23803 1 3915
mp 1644 23804 3915
mp 23693 23778 23805
subst 23599 3739 23600 23666 23806
subst 23541 23542 163 23569 23807
intro 23808
mp 12307 3915 3915
intro 23810
intro 23811
mp 12309 3915 23812
intro 23813
dne 23814
mp 12307 23809 23815
intro 23816
mp 1644 3915 3915
intro 23818
intro 23819
mp 12309 3915 23820
intro 23821
dne 23822
mp 1644 23817 23823
intro 23824
mp 12310 23825 3915
mp 23505 3915 23826
intro 23827
gen 23828
mp 12312 23466 23829
intro 23830
dne 23831
intro 23832
gen 23833
intro 23834
gen 23835
mp 23287 23417 23836
intro 23837
gen 23838
gen 23839
gen 23840
mp 1567 23246 23841
intro 23842
imp 12255 20478
imp 23844 89
imp 23845 89
imp 357 23846
imp 23847 89
imp 23848 89
all 23849
imp 23850 89
imp 23851 89
all 23852
imp 23853 89
imp 12283 119
imp 23854 23855
all 23856
all 23857
imp 1504 23858
all 23859
imp 12227 5508
imp 23861 89
imp 23862 89
imp 357 23863
imp 23864 89
imp 23865 89
all 23866
imp 23867 89
imp 23868 89
all 23869
imp 23870 89
imp 12238 119
imp 23871 23872
all 23873
all 23874
ind 1504
imp 23298 1161
spec 1439 17 3915
spec 23877 1 23878
mp 12238 23879 3915
subst 3608 1 51 23880 5387
spec 23877 5 23878
mp 23871 23882 3915
subst 2351 51 1 23881 23883
intro 23884
intro 23885
gen 23886
gen 23887
mp 23875 23876 23888
= 17 3261
imp 23890 89
imp 1305 23891
imp 23892 89
imp 23893 89
all 23894
imp 7014 1089
all 23896
all 23897
imp 23898 7034
imp 23899 89
imp 23900 89
imp 357 23901
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
imp 23906 89
all 23907
imp 23908 89
imp 1687 12308
imp 23910 89
imp 23911 89
all 23912
imp 23913 89
imp 23909 23914
imp 911 1630
all 23916
all 23917
imp 23918 1453
imp 23919 89
imp 23920 89
imp 357 23921
imp 23922 89
imp 23923 89
all 23924
imp 23925 89
imp 23926 89
all 23927
imp 23928 89
imp 1891 23433
imp 23930 89
imp 23931 89
all 23932
imp 23933 89
imp 23929 23934
all 23935
spec 1475 127 3915
spec 23936 17 23937
spec 23915 5 23938
mp 23854 23939 3915
= 17 12306
imp 23941 89
imp 1687 23942
imp 23943 89
imp 23944 89
all 23945
imp 23898 20541
imp 23947 89
imp 23948 89
imp 357 23949
imp 23950 89
imp 23951 89
all 23952
imp 23953 89
imp 23954 89
all 23955
imp 23956 89
imp 20556 1630
all 23958
all 23959
imp 23960 20576
imp 23961 89
imp 23962 89
imp 357 23963
imp 23964 89
imp 23965 89
all 23966
imp 23967 89
imp 23968 89
all 23969
imp 23970 89
imp 2921 23433
imp 23972 89
imp 23973 89
all 23974
imp 23975 89
imp 23971 23976
spec 23462 127 23463
spec 23977 5 23978
mp 23957 23979 3915
= 10189 1
mp 23941 3915 3915
intro 23982
intro 23983
mp 23943 3915 23984
intro 23985
dne 23986
subst 1283 17 12306 23987 4818
= 10189 11301
imp 1659 20622
imp 23990 89
imp 23991 89
imp 357 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
imp 2910 20646
imp 24001 89
imp 24002 89
imp 357 24003
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
imp 24008 89
all 24009
imp 24010 89
imp 2921 2351
imp 24011 24012
imp 14043 14487
imp 24014 89
imp 24015 89
imp 357 24016
imp 24017 89
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
all 24022
imp 24023 89
imp 14054 119
imp 24024 24025
all 24026
spec 24027 5 3915
spec 24013 1 24028
= 127 953
imp 24030 89
imp 24000 24031
mp 24000 3915 3915
intro 24033
intro 24034
mp 24032 3915 24035
intro 24036
dne 24037
mp 24000 24029 24038
mp 1687 3915 3915
intro 24040
intro 24041
mp 23943 3915 24042
intro 24043
dne 24044
mp 1687 24039 24045
subst 23989 5 1 24046 11842
subst 23981 12306 17 23988 24047
mp 24030 3915 3915
intro 24049
intro 24050
mp 24032 3915 24051
intro 24052
dne 24053
subst 6122 953 17 24048 24054
mp 12710 3915 24055
intro 24056
gen 24057
mp 23946 23980 24058
intro 24059
dne 24060
mp 37 3915 24061
intro 24062
gen 24063
mp 23895 23940 24064
intro 24065
dne 24066
intro 24067
intro 24068
gen 24069
gen 24070
intro 24071
gen 24072
mp 23860 23889 24073
gen 24074
mp 1506 23843 24075
intro 24076
imp 23895 89
= 127 12306
imp 24079 89
imp 1687 24080
imp 24081 89
imp 24082 89
all 24083
imp 24084 89
= 142 11301
imp 24086 89
imp 2921 24087
imp 24088 89
imp 24089 89
all 24090
imp 24091 89
spec 24090 1 3915
= 646 1081
imp 24094 89
all 24095
imp 24096 89
imp 24097 89
imp 1080 24098
imp 24099 89
imp 20770 24100
imp 1252 24101
all 24102
all 24103
imp 24104 20794
imp 24105 89
imp 24106 89
imp 20763 24107
imp 24108 89
imp 24109 89
all 24110
imp 24111 89
spec 1685 17 3915
= 1179 20818
imp 24114 89
all 24115
imp 24116 89
+ 20823 1177
= 506 24118
imp 24119 89
all 24120
imp 24121 89
imp 24122 89
imp 24117 24123
imp 24124 89
imp 881 24125
imp 1073 24126
all 24127
all 24128
imp 24129 20733
imp 24130 89
imp 24131 89
imp 20816 24132
imp 24133 89
spec 24110 5 3915
= 1076 20864
imp 24136 89
all 24137
imp 24138 89
+ 20869 1074
= 646 24140
imp 24141 89
all 24142
imp 24143 89
imp 24144 89
imp 24139 24145
imp 24146 89
imp 20859 24147
imp 20846 24148
= 1617 20881
imp 24150 89
all 24151
imp 24152 89
+ 20886 1615
= 653 24154
imp 24155 89
all 24156
imp 24157 89
imp 24158 89
imp 24153 24159
imp 24160 89
imp 662 24161
imp 20556 24162
all 24163
spec 24164 5 3915
spec 24149 1 24165
mp 12252 24166 20910
mp 881 24167 3915
intro 24168
intro 24169
gen 24170
gen 24171
mp 24129 3915 24172
mp 20732 24173 3915
intro 24174
mp 24131 20842 24175
intro 24176
mp 24134 24135 24177
intro 24178
mp 24112 24113 24179
intro 24180
mp 1687 3915 24181
= 1397 20929
imp 24183 89
all 24184
imp 24185 89
+ 20934 1395
= 127 24187
imp 24188 89
all 24189
imp 24190 89
imp 24191 89
imp 24186 24192
imp 24193 89
spec 20983 12306 21052
mp 20954 24195 3915
= 1003 20956
imp 24197 89
all 24198
imp 24199 89
+ 20961 1001
= 142 24201
imp 24202 89
all 24203
imp 24204 89
imp 24205 89
imp 24200 24206
imp 24207 89
imp 21069 24208
imp 12820 24209
imp 12252 24126
all 24211
spec 24212 142 3915
spec 24210 1 24213
mp 12816 24214 12841
mp 20732 24215 3915
mp 24194 24196 24216
mp 24079 24182 24217
intro 24218
mp 24082 24093 24219
intro 24220
mp 24092 3915 24221
intro 24222
gen 24223
mp 20734 20748 24224
intro 24225
dne 24226
intro 24227
mp 1454 3915 21105
intro 24229
dne 24230
mp 1452 24228 24231
intro 24232
mp 1033 3915 3915
intro 24234
intro 24235
mp 1454 3915 24236
intro 24237
dne 24238
mp 1033 24233 24239
intro 24240
mp 1455 3915 3915
intro 24242
intro 24243
mp 1457 3915 24244
intro 24245
dne 24246
mp 1455 24241 24247
intro 24248
mp 1457 3915 21129
intro 24250
dne 24251
mp 357 24249 24252
intro 24253
mp 1458 24254 3915
mp 24085 3915 24255
intro 24256
gen 24257
mp 1460 3915 24258
intro 24259
dne 24260
mp 24078 3915 24261
intro 24262
gen 24263
mp 1463 3915 24264
intro 24265
dne 24266
intro 24267
gen 24268
gen 24269
gen 24270
mp 1476 24077 24271
intro 24272
mp 1427 3915 21238
intro 24274
dne 24275
mp 1425 21235 24276
intro 24277
mp 1413 3915 3915
intro 24279
intro 24280
mp 1427 3915 24281
intro 24282
dne 24283
mp 1413 24278 24284
intro 24285
mp 1428 3915 3915
intro 24287
intro 24288
mp 1430 3915 24289
intro 24290
dne 24291
mp 1428 24286 24292
intro 24293
mp 1430 3915 21129
intro 24295
dne 24296
mp 357 24294 24297
intro 24298
mp 1431 24299 3915
mp 21154 3915 24300
intro 24301
gen 24302
mp 1433 3915 24303
intro 24304
dne 24305
mp 21153 3915 24306
intro 24307
gen 24308
mp 1436 3915 24309
intro 24310
dne 24311
intro 24312
gen 24313
gen 24314
mp 1440 24273 24315
intro 24316
= 16432 17
spec 19759 59 3915
* 506 69
= 24320 1
* 5804 5
= 24322 1
= 24322 64
refl 16431
law 24325
subst 24324 2273 127 3915 24326
subst 24323 420 17 3915 24327
= 1 24322
* 506 70
= 17200 24330
* 17207 1
* 646 59
= 24332 24333
all 24334
spec 86 142 3915
spec 24335 5 24336
spec 24331 1 24337
subst 24329 16431 16432 24338 24326
subst 24321 16431 17 24328 24339
mp 24318 24319 24340
intro 24341
mp 19761 3915 24342
intro 24343
gen 24344
mp 423 3915 24345
intro 24346
dne 24347
mp 19736 3915 24348
intro 24349
gen 24350
mp 423 3915 24351
intro 24352
dne 24353
intro 24354
intro 24355
gen 24356
gen 24357
gen 24358
mp 1394 24317 24359
intro 24360
imp 1464 89
all 24362
imp 24363 89
imp 1383 24364
all 24365
imp 1437 89
all 24367
imp 24368 89
ind 1383
spec 24367 51 3915
mp 982 24371 10968
intro 24372
mp 24369 24370 24373
imp 12283 89
all 24375
imp 24376 89
spec 24375 1729 3915
s 10722
+ 24379 1
= 24380 12258
imp 24381 89
all 24382
imp 24383 89
+ 12263 10722
= 17 24385
imp 24386 89
all 24387
imp 24388 89
imp 24389 89
imp 24384 24390
imp 24391 89
imp 24392 89
imp 12255 24393
imp 24394 89
imp 24395 89
imp 357 24396
imp 24397 89
imp 24398 89
all 24399
imp 24400 89
imp 24401 89
all 24402
imp 24403 89
imp 1206 24404
s 10204
+ 24406 1
= 24407 920
imp 24408 89
all 24409
imp 24410 89
+ 925 10204
= 17 24412
imp 24413 89
all 24414
imp 24415 89
imp 24416 89
imp 24411 24417
imp 24418 89
imp 24419 89
imp 12294 24420
imp 24421 89
imp 24422 89
imp 357 24423
imp 24424 89
imp 24425 89
all 24426
imp 24427 89
imp 24428 89
all 24429
imp 24430 89
imp 1520 24431
all 24432
spec 1063 17 3915
spec 24433 5 24434
spec 24405 1 24435
mp 1030 24436 3915
mp 1060 24378 24437
intro 24438
mp 24377 3915 24439
intro 24440
gen 24441
mp 1382 3915 24442
intro 24443
dne 24444
intro 24445
gen 24446
mp 24366 24374 24447
gen 24448
mp 1385 24361 24449
intro 24450
imp 4069 89
all 24452
imp 24453 89
imp 253 24454
spec 296 5 3915
spec 24455 1 24456
mp 253 24457 13737
imp 5756 89
imp 5801 89
all 24460
imp 24461 89
spec 24460 1 3915
imp 314 5801
imp 2350 5829
all 24465
imp 5110 5855
all 24467
all 24468
spec 1361 127 3915
spec 24469 17 24470
spec 24466 5 24471
spec 24464 1 24472
mp 288 24473 3915
mp 1357 24463 24474
intro 24475
mp 24462 3915 24476
intro 24477
gen 24478
mp 290 3915 24479
intro 24480
dne 24481
mp 24459 3915 24482
intro 24483
gen 24484
mp 293 24458 24485
intro 24486
dne 24487
mp 1378 3915 24488
intro 24489
= 5 5
imp 206 24491
+ 59 17
= 24493 17
imp 24494 89
all 24495
imp 24496 89
imp 24497 89
imp 201 24498
imp 24499 89
imp 253 24500
imp 24501 89
imp 24492 24502
imp 24503 89
spec 1376 5 3915
intro 5130
mp 24492 3915 24506
dne 13682
intro 24508
mp 24501 24507 24509
intro 24510
mp 24504 24505 24511
intro 24512
mp 1378 3915 24513
intro 24514
mp 207 24490 24515
intro 24516
dne 24517
gen 24518
gen 24519
mp 1380 24451 24520
intro 24521
spec 9566 17 9567
= 249 183
imp 24524 89
all 24525
imp 24526 89
imp 201 253
imp 24527 24528
spec 6789 208 6790
spec 24529 17 24530
spec 18232 1 18233
mp 112 24532 4032
mp 259 24531 24533
mp 287 3915 17553
intro 24535
dne 24536
mp 283 24534 24537
mp 304 24523 24538
mp 17537 24539 19767
intro 24540
dne 24541
intro 24542
mp 1345 3915 24543
mp 283 3915 24537
spec 1348 5 3915
mp 287 3915 17985
intro 24547
dne 24548
mp 285 24546 24549
intro 24550
mp 1350 24545 24551
intro 24552
intro 24553
mp 1354 24544 24554
intro 24555
intro 24556
gen 24557
gen 24558
gen 24559
gen 24560
mp 1362 24522 24561
intro 24562
imp 2053 89
all 24564
spec 951 5 3915
imp 2161 89
all 24567
imp 24568 89
imp 1289 1151
imp 24570 2007
imp 24571 89
imp 24572 89
all 24573
spec 1247 1 3915
spec 1246 5 24575
imp 2898 3693
imp 24577 89
imp 24578 89
all 24579
imp 24580 89
imp 24581 89
all 24582
imp 24583 89
spec 24582 1 3915
imp 1255 1580
imp 24586 89
imp 24587 89
imp 357 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 24593 89
all 24594
imp 24595 89
imp 24596 24573
imp 24597 89
spec 2159 5 3915
mp 24596 3915 3915
mp 24572 24600 3915
intro 24601
mp 24598 24599 24602
intro 24603
mp 2161 24585 24604
intro 24605
mp 24584 3915 24606
intro 24607
gen 24608
mp 24574 24576 24609
intro 24610
dne 24611
mp 24569 3915 24612
intro 24613
gen 24614
mp 24565 24566 24615
intro 24616
dne 24617
gen 24618
gen 24619
mp 1344 24563 24620
intro 24621
imp 3614 89
imp 3772 1778
imp 12238 1121
imp 24625 89
imp 24626 89
all 24627
imp 24628 89
imp 1131 3054
imp 1160 24630
imp 24631 89
imp 24629 24632
imp 24633 89
imp 24634 89
imp 13810 24635
imp 24636 89
imp 24637 89
imp 24624 24638
imp 24639 89
imp 24640 89
all 24641
imp 24642 89
imp 3614 24643
imp 24623 1778
imp 24645 89
imp 24644 24646
imp 24647 89
spec 1244 0 3915
mp 3614 3915 3915
intro 24650
dne 24651
intro 24652
mp 24644 3915 24653
mp 24645 24654 13977
intro 24655
mp 24648 24649 24656
intro 24657
mp 1246 3915 24658
intro 24659
imp 1237 89
all 24661
spec 1155 1 3915
spec 1154 5 24663
imp 2009 89
all 24665
imp 24666 89
spec 24665 1 3915
mp 1238 3915 3947
mp 1169 3915 3915
intro 24670
dne 24671
intro 24672
mp 1240 24669 24673
intro 24674
mp 1243 24668 24675
intro 24676
mp 24667 3915 24677
intro 24678
gen 24679
mp 24662 24664 24680
intro 24681
dne 24682
mp 1246 3915 24683
intro 24684
mp 24623 24660 24685
intro 24686
dne 24687
gen 24688
gen 24689
mp 1248 24622 24690
intro 24691
imp 3938 89
all 24693
imp 24694 89
spec 1155 5 3915
spec 24695 1 24696
imp 1959 89
all 24698
imp 24699 89
imp 2170 89
all 24701
imp 24702 89
spec 24701 5 3915
spec 1940 1 3915
mp 1148 24705 3915
intro 24706
mp 1942 24704 24707
intro 24708
mp 24703 3915 24709
intro 24710
gen 24711
mp 1150 3915 24712
intro 24713
dne 24714
mp 24700 3915 24715
intro 24716
gen 24717
mp 1153 24697 24718
intro 24719
dne 24720
gen 24721
gen 24722
mp 1156 24692 24723
intro 24724
imp 521 24695
all 24726
all 24727
imp 3987 24695
imp 1891 1121
imp 24730 89
imp 24731 89
all 24732
imp 24733 89
imp 1131 1903
imp 1857 24735
imp 24736 89
imp 24734 24737
imp 24738 89
imp 24739 89
imp 300 24740
imp 24741 89
imp 24742 89
imp 1876 24743
imp 24744 89
imp 24745 89
all 24746
imp 24747 89
imp 24748 89
all 24749
imp 24750 89
imp 521 24751
all 24752
spec 24753 208 3915
spec 24729 1 24754
mp 3983 24755 4000
gen 24756
intro 24757
all 24729
imp 24727 24759
all 24760
imp 4010 1154
all 24762
ind 24727
mp 24763 24764 4038
imp 1173 89
imp 299 1778
imp 13824 1307
imp 24768 89
imp 24769 89
all 24770
imp 24771 89
imp 24772 1316
imp 24773 89
imp 24774 89
imp 24767 24775
imp 24776 89
imp 24777 89
imp 13809 24778
imp 24779 89
imp 24780 89
all 24781
imp 24782 89
spec 24693 0 3915
imp 1173 1778
imp 206 1778
= 64 5
imp 24787 89
imp 23298 24788
imp 24789 89
imp 24790 89
all 24791
imp 24792 89
imp 207 1223
imp 1217 24794
imp 24795 89
imp 24793 24796
imp 24797 89
imp 24798 89
imp 24786 24799
imp 24800 89
imp 24801 89
imp 24785 24802
imp 24803 89
spec 24781 1 3915
mp 24785 3915 13977
mp 24786 3915 13977
imp 12227 400
imp 24808 89
imp 24809 89
imp 357 24810
imp 24811 89
imp 24812 89
all 24813
imp 24814 89
imp 24815 89
all 24816
imp 24817 89
imp 56 89
imp 24818 24819
imp 24820 89
spec 24791 51 3915
spec 982 17 3915
mp 24818 3915 24823
mp 56 24824 10936
intro 24825
mp 24821 24822 24826
intro 24827
mp 24793 3915 24828
mp 24795 24829 14007
intro 24830
mp 24798 24807 24831
intro 24832
mp 24801 24806 24833
intro 24834
mp 24804 24805 24835
intro 24836
mp 24783 24784 24837
intro 24838
mp 24695 3915 24839
intro 24840
imp 1891 1208
imp 24842 89
imp 24843 89
all 24844
imp 24845 89
imp 1218 1903
imp 1857 24847
imp 24848 89
imp 24846 24849
imp 24850 89
imp 24851 89
imp 1176 24852
imp 24853 89
imp 24854 89
imp 1876 24855
imp 24856 89
imp 24857 89
all 24858
imp 24859 89
imp 24860 89
all 24861
imp 24862 89
imp 20290 89
all 24864
imp 24865 89
imp 283 24866
spec 24867 1 3915
+ 344 1
= 24869 17
imp 24870 89
all 24871
imp 24872 89
= 7 344
imp 24874 89
all 24875
imp 24876 89
= 4940 5
imp 24878 89
all 24879
imp 24880 89
imp 24881 201
imp 4948 24882
s 55
spec 4027 24884 4028
spec 24883 5 24885
= 208 24884
= 6 1
imp 24888 201
spec 125 208 3915
spec 24889 24884 24890
= 1 344
= 344 1
spec 15 1 3915
spec 14 51 24894
= 1 4972
= 4972 1
s 7106
= 4980 208
refl 24898
law 24900
subst 24899 7106 1 7115 24901
addS 1 0
law 24903
subst 24897 24898 208 24902 24904
refl 3469
law 24906
subst 24896 3469 208 24905 24907
= 344 208
refl 24884
law 24910
subst 24909 55 1 10936 24911
subst 24893 208 3469 24908 24912
subst 24893 3469 249 24895 24913
subst 24892 24884 249 24914 24911
subst 24888 3469 249 24895 24908
subst 24888 249 24884 24915 24916
mp 24887 24891 24917
mp 24877 24886 24918
= 2346 17
imp 24920 89
all 24921
imp 24922 89
= 24869 2273
imp 24924 89
all 24925
imp 24926 89
= 4940 5804
imp 24928 89
all 24929
imp 24930 89
= 5805 5
imp 24932 89
all 24933
imp 24934 89
imp 24935 24881
imp 24931 24936
= 4955 17
imp 24938 89
all 24939
imp 24940 89
imp 123 4959
imp 24941 24942
all 24943
spec 140 24884 3915
spec 24944 420 24945
spec 24937 5 24946
= 4940 2241
imp 24948 89
all 24949
imp 24950 89
imp 123 24951
imp 331 24952
imp 1613 24953
= 4940 17207
imp 24955 89
all 24956
imp 24957 89
imp 123 24958
imp 331 24959
imp 1857 24960
all 24961
spec 5057 127 5058
spec 24962 1 24963
spec 24954 1 24964
imp 1068 89
imp 13718 89
imp 24967 2345
spec 693 127 3915
spec 24968 51 24969
mp 24966 24970 3915
mp 1130 24965 24971
= 1132 0
mul0 127
law 24974
subst 24973 0 1 5720 24975
subst 2351 420 0 24976 17262
mp 299 3915 24977
intro 24978
mp 206 24979 13734
intro 24980
mp 5076 13733 24981
mp 253 24972 24982
spec 107 1 3915
mp 107 24983 24984
mp 24927 24947 24985
imp 19691 24935
spec 125 420 3915
spec 24987 5 24988
mp 1219 24989 3915
mp 24923 24986 24990
mp 24873 24919 24991
mp 521 24868 24992
imp 2809 89
all 24994
imp 24995 89
imp 14889 89
all 24997
imp 24998 89
imp 14953 89
all 25000
imp 25001 89
= 261 0
imp 3839 25003
imp 2554 25003
imp 20556 3857
all 25006
all 25007
imp 25008 20576
imp 25009 89
imp 25010 89
imp 357 25011
imp 25012 89
imp 25013 89
all 25014
imp 25015 89
imp 25016 89
all 25017
imp 25018 89
imp 25019 2759
imp 25020 89
imp 25021 89
all 25022
imp 25023 89
imp 25024 14878
imp 25025 89
imp 25026 89
imp 25005 25027
imp 25028 89
imp 25029 89
imp 25004 25030
imp 25031 89
imp 25032 89
all 25033
imp 25034 89
spec 25000 183 3915
= 183 0
imp 2560 25037
imp 1814 25037
imp 7014 2579
all 25040
all 25041
imp 25042 7034
imp 25043 89
imp 25044 89
imp 357 25045
imp 25046 89
imp 25047 89
all 25048
imp 25049 89
imp 25050 89
all 25051
imp 25052 89
imp 25053 21463
imp 25054 89
imp 25055 89
all 25056
imp 25057 89
imp 1858 2606
imp 2542 25059
imp 25060 89
imp 25058 25061
imp 25062 89
imp 25063 89
imp 25039 25064
imp 25065 89
imp 25066 89
imp 25038 25067
imp 25068 89
spec 25033 5 3915
mp 2560 3915 3915
intro 25071
dne 25072
intro 25073
mp 25038 3915 25074
mp 1814 3915 3915
intro 25076
dne 25077
intro 25078
mp 25039 3915 25079
imp 12252 1832
all 25081
all 25082
= 23717 12258
imp 25084 89
all 25085
imp 25086 89
+ 12263 19404
= 17 25088
imp 25089 89
all 25090
imp 25091 89
imp 25092 89
imp 25087 25093
imp 25094 89
imp 25095 89
imp 25083 25096
imp 25097 89
imp 25098 89
imp 357 25099
imp 25100 89
imp 25101 89
all 25102
imp 25103 89
imp 25104 89
all 25105
imp 25106 89
* 11301 5
= 25108 142
imp 25109 89
imp 25107 25110
imp 25111 89
spec 25056 11301 3915
= 22641 7020
imp 25114 89
all 25115
imp 25116 89
+ 7025 22639
= 17 25118
imp 25119 89
all 25120
imp 25121 89
imp 25122 89
imp 25117 25123
imp 25124 89
imp 25125 89
imp 25042 25126
imp 25127 89
imp 25128 89
imp 357 25129
imp 25130 89
imp 25131 89
all 25132
imp 25133 89
imp 25134 89
all 25135
imp 25136 89
imp 2632 25137
spec 22698 17 22699
spec 25138 1 25139
mp 1891 25140 3915
mp 25107 3915 25141
* 1001 17
= 25143 1
* 646 64
* 653 12015
= 25146 1
= 25146 2601
refl 25145
law 25149
subst 25148 64 127 3915 25150
subst 25147 16233 142 3915 25151
* 1 1395
= 1 25146
* 1 17207
* 5 19078
= 25156 59
refl 25155
law 25158
subst 25157 17207 1395 19081 25159
spec 18950 5 18951
* 1859 5
* 4463 17
= 25163 1729
refl 25162
law 25165
subst 25164 1859 11301 18956 25166
= 1 25163
spec 18963 5 18969
subst 25168 25162 25145 25169 25166
subst 25147 25162 25108 25167 25170
subst 25147 25108 25155 25161 25171
subst 25147 25155 25153 25160 25172
subst 25154 25145 25153 25173 25150
subst 25144 25155 25153 25160 25161
subst 25144 25153 25145 25174 25175
subst 25144 25145 142 25152 25176
mp 25109 25142 25177
intro 25178
mp 25112 25113 25179
intro 25180
mp 25058 3915 25181
= 2601 0
subst 2095 127 0 3915 8143
mul0 646
law 25185
subst 25183 0 127 25184 25186
= 1 23006
refl 16233
law 25189
subst 25188 16233 142 3915 25190
subst 7323 16233 0 25187 25191
mp 1814 3915 25192
intro 25193
mp 1218 6795 25194
intro 25195
intro 25196
mp 25060 25182 25197
intro 25198
mp 25063 25080 25199
intro 25200
mp 25066 25075 25201
intro 25202
mp 25069 25070 25203
intro 25204
mp 25035 25036 25205
intro 25206
intro 25207
mp 1120 3915 3915
intro 25209
intro 25210
mp 24730 3915 25211
intro 25212
dne 25213
mp 1120 25208 25214
intro 25215
mp 1891 3915 3915
intro 25217
intro 25218
mp 24730 3915 25219
intro 25220
dne 25221
mp 1891 25216 25222
intro 25223
mp 24731 25224 3915
mp 25002 3915 25225
intro 25226
gen 25227
mp 24733 3915 25228
intro 25229
dne 25230
intro 25231
mp 24736 3915 3915
intro 25233
intro 25234
mp 24738 3915 25235
intro 25236
dne 25237
mp 24736 25232 25238
intro 25239
mp 24734 3915 3915
intro 25241
intro 25242
mp 24738 3915 25243
intro 25244
dne 25245
mp 24734 25240 25246
intro 25247
mp 24739 3915 3915
intro 25249
intro 25250
mp 24741 3915 25251
intro 25252
dne 25253
mp 24739 25248 25254
intro 25255
mp 24741 3915 22012
intro 25257
dne 25258
mp 300 25256 25259
intro 25260
mp 24742 3915 3915
intro 25262
intro 25263
mp 24744 3915 25264
intro 25265
dne 25266
mp 24742 25261 25267
intro 25268
mp 1876 3915 3915
intro 25270
intro 25271
mp 24744 3915 25272
intro 25273
dne 25274
mp 1876 25269 25275
intro 25276
mp 24745 25277 3915
mp 24999 3915 25278
intro 25279
gen 25280
mp 24747 3915 25281
intro 25282
dne 25283
mp 24996 3915 25284
intro 25285
gen 25286
mp 24750 24993 25287
intro 25288
dne 25289
mp 24863 3915 25290
intro 25291
gen 25292
mp 1221 3915 25293
intro 25294
dne 25295
mp 24695 3915 25296
intro 25297
mp 1223 24841 25298
intro 25299
dne 25300
mp 24695 3915 25301
intro 25302
mp 206 3915 3915
intro 25304
dne 25305
intro 25306
intro 25307
mp 24795 24829 25308
intro 25309
mp 24798 24807 25310
intro 25311
mp 24801 24806 25312
intro 25313
mp 24804 24805 25314
intro 25315
mp 24783 24784 25316
intro 25317
mp 24695 3915 25318
intro 25319
mp 207 25303 25320
intro 25321
dne 25322
mp 24695 3915 25323
intro 25324
imp 769 3607
imp 1130 25326
spec 11779 17 11780
spec 25327 51 25328
mp 1217 25329 3915
mp 1173 25330 3915
mp 11769 11770 25331
intro 25332
dne 25333
intro 25334
intro 25335
mp 24795 24829 25336
intro 25337
mp 24798 24807 25338
intro 25339
mp 24801 24806 25340
intro 25341
mp 24804 24805 25342
intro 25343
mp 24783 24784 25344
intro 25345
mp 24695 3915 25346
intro 25347
mp 24766 25325 25348
intro 25349
dne 25350
intro 25351
imp 308 24866
spec 25353 1 3915
mp 283 25354 5433
intro 25355
gen 25356
mp 24753 25352 25357
intro 25358
gen 25359
intro 25360
gen 25361
mp 24761 24765 25362
mp 24728 24758 25363
gen 25364
mp 1156 24725 25365
intro 25366
s 3357
+ 25368 1
= 25369 12258
imp 25370 89
all 25371
imp 25372 89
+ 12263 3357
= 17 25374
imp 25375 89
all 25376
imp 25377 89
imp 25378 89
imp 25373 25379
imp 25380 89
imp 25381 89
imp 12255 25382
imp 25383 89
imp 25384 89
imp 357 25385
imp 25386 89
imp 25387 89
all 25388
imp 25389 89
imp 25390 89
all 25391
imp 25392 89
s 10993
+ 25394 1
= 25395 7020
imp 25396 89
all 25397
imp 25398 89
+ 7025 10993
= 17 25400
imp 25401 89
all 25402
imp 25403 89
imp 25404 89
imp 25399 25405
imp 25406 89
imp 25407 89
imp 23898 25408
imp 25409 89
imp 25410 89
imp 357 25411
imp 25412 89
imp 25413 89
all 25414
imp 25415 89
imp 25416 89
all 25417
imp 25418 89
= 7 523
imp 25420 89
all 25421
imp 25422 89
* 1 523
+ 25424 5
= 646 25425
imp 25426 89
all 25427
imp 25428 89
imp 25429 89
imp 25423 25430
imp 25431 89
imp 25432 376
imp 7014 25433
all 25434
all 25435
imp 25436 89
imp 25407 25437
imp 25438 89
imp 25439 89
all 25440
imp 25441 89
imp 25442 89
all 25443
imp 662 376
imp 20556 25445
all 25446
all 25447
imp 25448 89
imp 20575 25449
imp 25450 89
imp 25451 89
all 25452
imp 25453 89
imp 25454 89
all 25455
imp 25456 89
= 857 826
imp 25458 89
all 25459
imp 25460 89
imp 25461 89
imp 823 25462
imp 25463 89
imp 25464 376
imp 817 25465
all 25466
all 25467
imp 25468 89
imp 813 25469
imp 25470 89
imp 25471 89
all 25472
imp 25473 89
imp 25474 89
all 25475
imp 25476 89
all 25477
all 25478
spec 849 5 3915
spec 25479 1 25480
spec 847 261 25481
spec 25457 2459 25482
s 11018
+ 25484 1
= 25485 20562
imp 25486 89
all 25487
imp 25488 89
+ 20567 11018
= 17 25490
imp 25491 89
all 25492
imp 25493 89
imp 25494 89
imp 25489 25495
imp 25496 89
imp 25497 89
imp 23960 25498
imp 25499 89
imp 25500 89
imp 357 25501
imp 25502 89
imp 25503 89
all 25504
imp 25505 89
imp 25506 89
all 25507
imp 25508 89
imp 2957 1832
all 25510
all 25511
s 11152
+ 25513 1
= 25514 2963
imp 25515 89
all 25516
imp 25517 89
+ 2968 11152
= 17 25519
imp 25520 89
all 25521
imp 25522 89
imp 25523 89
imp 25518 25524
imp 25525 89
imp 25526 89
imp 25512 25527
imp 25528 89
imp 25529 89
imp 357 25530
imp 25531 89
imp 25532 89
all 25533
imp 25534 89
imp 25535 89
all 25536
imp 25537 89
= 127 350
imp 25539 89
all 25540
imp 25541 89
imp 25542 89
imp 348 25543
imp 25544 89
= 506 1622
imp 25546 89
all 25547
imp 25548 89
imp 25549 89
imp 1621 25550
imp 25551 89
imp 20741 25552
imp 20556 25553
all 25554
all 25555
= 127 25490
imp 25557 89
all 25558
imp 25559 89
imp 25560 89
imp 25489 25561
imp 25562 89
imp 25563 89
imp 25556 25564
imp 25565 89
imp 25566 89
imp 25545 25567
imp 25568 89
imp 25569 89
all 25570
imp 25571 89
spec 25536 5 3915
spec 25570 1 3915
= 342 4950
imp 25575 89
all 25576
imp 25577 89
+ 21185 51
= 142 25579
imp 25580 89
all 25581
imp 25582 89
imp 25583 89
imp 25578 25584
imp 25585 89
= 249 907
imp 25587 89
all 25588
imp 25589 89
= 7 5018
imp 25591 89
all 25592
imp 25593 89
* 1 5018
+ 25595 5
= 506 25596
imp 25597 89
all 25598
imp 25599 89
imp 25600 89
imp 25594 25601
imp 25602 89
imp 25603 21178
imp 9565 25604
spec 25435 0 3915
spec 25605 51 25606
spec 259 506 3915
mp 25590 25607 25608
mp 25586 25609 3915
mp 357 3915 25610
= 5 653
imp 25612 89
* 380 506
s 25614
= 1076 25615
imp 25616 89
all 25617
imp 25618 89
* 1 25615
+ 25620 1074
= 646 25621
imp 25622 89
all 25623
imp 25624 89
imp 25625 89
imp 25619 25626
imp 25627 89
+ 380 1
= 25629 2871
imp 25630 89
all 25631
imp 25632 89
+ 20862 1
= 25634 3479
imp 25635 89
all 25636
imp 25637 89
* 20862 646
s 25639
= 7 25640
imp 25641 89
all 25642
imp 25643 89
* 1 25640
+ 25645 5
= 653 25646
imp 25647 89
all 25648
imp 25649 89
imp 25650 89
imp 25644 25651
imp 25652 89
* 20862 142
s 25654
= 7 25655
imp 25656 89
all 25657
imp 25658 89
* 1 25655
+ 25660 5
= 506 25661
imp 25662 89
all 25663
imp 25664 89
imp 25665 89
imp 25659 25666
imp 25667 89
imp 25653 25668
imp 25638 25669
imp 833 25432
imp 2957 25671
all 25672
spec 25673 6 3915
spec 25670 11447 25674
= 25634 6
imp 25676 89
all 25677
imp 25678 89
imp 4024 25679
spec 190 6 3915
spec 25680 653 25681
mp 1252 25682 3915
mp 25633 25675 25683
* 261 646
s 25685
= 7 25686
imp 25687 89
all 25688
imp 25689 89
* 1 25686
+ 25691 5
= 653 25692
imp 25693 89
all 25694
imp 25695 89
imp 25696 89
imp 25690 25697
imp 25698 89
= 1617 25640
imp 25700 89
all 25701
imp 25702 89
+ 25645 1615
= 653 25704
imp 25705 89
all 25706
imp 25707 89
imp 25708 89
imp 25703 25709
imp 25710 89
imp 25699 25711
imp 18110 25712
* 380 653
s 25714
= 1819 25715
imp 25716 89
all 25717
imp 25718 89
* 1 25715
+ 25720 1817
= 824 25721
imp 25722 89
all 25723
imp 25724 89
imp 25725 89
imp 25719 25726
imp 25727 89
imp 833 25728
imp 2867 25729
all 25730
spec 25731 5 3915
spec 25713 1 25732
mp 1252 25733 3915
all 25673
imp 7560 867
all 25736
all 25737
= 799 3479
imp 25739 89
all 25740
imp 25741 89
imp 758 25699
imp 25742 25743
imp 25738 25744
* 183 857
s 25746
= 7 25747
imp 25748 89
all 25749
imp 25750 89
* 1 25747
+ 25752 5
= 1614 25753
imp 25754 89
all 25755
imp 25756 89
imp 25757 89
imp 25751 25758
imp 25759 89
imp 25760 833
imp 7643 25761
all 25762
all 25763
imp 25432 833
imp 2957 25765
imp 25764 25766
all 25767
* 183 1614
s 25769
= 7 25770
imp 25771 89
all 25772
imp 25773 89
* 1 25770
+ 25775 5
= 1816 25776
imp 25777 89
all 25778
imp 25779 89
imp 25780 89
imp 25774 25781
imp 25782 89
imp 25783 866
imp 645 25784
all 25785
all 25786
imp 662 866
imp 874 25788
imp 25787 25789
all 25790
all 25791
* 183 1816
s 25793
= 7 25794
imp 25795 89
all 25796
imp 25797 89
* 1 25794
+ 25799 5
= 2563 25800
imp 25801 89
all 25802
imp 25803 89
imp 25804 89
imp 25798 25805
imp 25806 89
= 1614 655
imp 25808 89
all 25809
imp 25810 89
imp 25811 89
imp 652 25812
imp 25813 89
imp 25807 25814
imp 645 25815
all 25816
all 25817
= 824 777
imp 25819 89
all 25820
imp 25821 89
imp 25822 89
imp 775 25823
imp 25824 89
imp 25825 25760
imp 874 25826
imp 25818 25827
all 25828
all 25829
all 25830
* 183 2563
s 25832
= 7 25833
imp 25834 89
all 25835
imp 25836 89
* 1 25833
+ 25838 5
= 3841 25839
imp 25840 89
all 25841
imp 25842 89
imp 25843 89
imp 25837 25844
imp 25845 89
imp 25846 662
imp 645 25847
all 25848
all 25849
imp 881 25783
imp 874 25851
imp 25850 25852
all 25853
all 25854
all 25855
all 25856
= 4151 859
imp 25858 89
all 25859
imp 25860 89
imp 25861 89
imp 856 25862
imp 25863 89
imp 25864 662
imp 645 25865
all 25866
all 25867
= 2563 655
imp 25869 89
all 25870
imp 25871 89
imp 25872 89
imp 652 25873
imp 25874 89
imp 881 25875
imp 874 25876
imp 25868 25877
all 25878
all 25879
all 25880
all 25881
all 25882
spec 890 506 3915
spec 25883 142 25884
spec 25857 127 25885
spec 25831 17 25886
spec 25792 1660 25887
spec 25768 5 25888
spec 25745 1 25889
mp 25735 25890 3915
mp 7014 25891 3915
mp 376 25892 3915
mp 25432 25734 25893
mp 25628 25684 25894
intro 25895
= 25 824
imp 25897 89
all 25898
imp 25899 89
imp 2352 4024
imp 136 25901
spec 225 5 3915
spec 25902 653 25903
spec 5429 653 5430
mp 7014 25905 3915
mp 25900 25904 25906
mp 25613 25907 3915
mp 1252 25896 25908
mp 1088 3915 25909
intro 25910
* 17 1614
s 25912
+ 25913 1
* 12356 142
s 25915
= 25914 25916
imp 25917 89
all 25918
imp 25919 89
* 1 25916
+ 25921 25912
= 506 25922
imp 25923 89
all 25924
imp 25925 89
imp 25926 89
imp 25920 25927
imp 25928 89
subst 1163 5 653 3915 5130
* 7564 142
s 25931
= 1617 25932
imp 25933 89
all 25934
imp 25935 89
* 1 25932
+ 25937 1615
= 506 25938
imp 25939 89
all 25940
imp 25941 89
imp 25942 89
imp 25936 25943
imp 25944 89
s 14102
= 7 25946
imp 25947 89
all 25948
imp 25949 89
* 1 25946
+ 25951 5
= 142 25952
imp 25953 89
all 25954
imp 25955 89
imp 25956 89
imp 25950 25957
imp 25958 89
= 5965 25946
imp 25960 89
all 25961
imp 25962 89
+ 25951 653
= 142 25964
imp 25965 89
all 25966
imp 25967 89
imp 25968 89
imp 25963 25969
imp 25970 89
= 10642 14529
imp 25972 89
all 25973
imp 25974 89
* 1 14529
+ 25976 824
= 506 25977
imp 25978 89
all 25979
imp 25980 89
imp 25981 89
imp 25975 25982
imp 25983 89
= 7 14529
imp 25985 89
all 25986
imp 25987 89
+ 25976 5
= 506 25989
imp 25990 89
all 25991
imp 25992 89
imp 25993 89
imp 25988 25994
imp 25995 89
imp 25996 18402
imp 25984 25997
s 14209
= 184 25999
imp 26000 89
all 26001
imp 26002 89
* 1 25999
+ 26004 17
= 646 26005
imp 26006 89
all 26007
imp 26008 89
imp 26009 89
imp 26003 26010
imp 26011 89
= 7 25999
imp 26013 89
all 26014
imp 26015 89
+ 26004 5
= 646 26017
imp 26018 89
all 26019
imp 26020 89
imp 26021 89
imp 26016 26022
imp 26023 89
imp 26024 119
imp 26012 26025
all 26026
= 184 25686
imp 26028 89
all 26029
imp 26030 89
+ 25691 17
= 653 26032
imp 26033 89
all 26034
imp 26035 89
imp 26036 89
imp 26031 26037
imp 26038 89
imp 25699 119
imp 26039 26040
all 26041
all 26042
= 824 600
imp 26044 89
all 26045
imp 26046 89
imp 26047 89
imp 598 26048
imp 26049 89
= 824 751
imp 26051 89
all 26052
imp 26053 89
imp 26054 89
imp 750 26055
imp 26056 89
imp 26057 119
imp 26050 26058
all 26059
all 26060
all 26061
spec 764 127 3915
spec 26062 17 26063
spec 26043 653 26064
spec 26027 646 26065
spec 25998 1 26066
* 2871 506
s 26068
= 5965 26069
imp 26070 89
all 26071
imp 26072 89
* 1 26069
+ 26074 653
= 646 26075
imp 26076 89
all 26077
imp 26078 89
imp 26079 89
imp 26073 26080
imp 26081 89
= 10642 2871
imp 26083 89
all 26084
imp 26085 89
+ 3479 1
= 26087 3479
imp 26088 89
all 26089
imp 26090 89
* 3479 646
s 26092
= 7 26093
imp 26094 89
all 26095
imp 26096 89
* 1 26093
+ 26098 5
= 653 26099
imp 26100 89
all 26101
imp 26102 89
imp 26103 89
imp 26097 26104
imp 26105 89
imp 26106 25996
imp 26091 26107
spec 25673 653 3915
spec 26108 646 26109
spec 107 1660 3915
mp 26086 26110 26111
mp 26082 26112 3915
mp 25971 26067 26113
= 184 563
imp 26115 89
all 26116
imp 26117 89
* 1 563
+ 26119 17
= 506 26120
imp 26121 89
all 26122
imp 26123 89
imp 26124 89
imp 26118 26125
imp 26126 89
subst 26127 5 653 3915 3915
mp 25959 26114 26128
subst 25945 646 1 26129 3915
subst 25929 653 5 25930 26130
mp 1088 3915 26131
intro 26132
mp 25613 25911 26133
intro 26134
dne 26135
intro 26136
intro 26137
gen 26138
gen 26139
mp 23898 3915 26140
mp 25407 26141 3915
intro 26142
mp 25410 25611 26143
intro 26144
mp 25413 25574 26145
intro 26146
mp 25572 25573 26147
intro 26148
intro 26149
mp 25436 3915 3915
intro 26151
intro 26152
mp 25438 3915 26153
intro 26154
dne 26155
mp 25436 26150 26156
intro 26157
mp 25407 3915 3915
intro 26159
intro 26160
mp 25438 3915 26161
intro 26162
dne 26163
mp 25407 26158 26164
intro 26165
mp 25439 26166 3915
mp 25538 3915 26167
intro 26168
gen 26169
mp 25441 3915 26170
intro 26171
dne 26172
mp 25509 3915 26173
intro 26174
gen 26175
mp 25444 25483 26176
intro 26177
dne 26178
intro 26179
mp 813 3915 3915
intro 26181
intro 26182
mp 1020 3915 26183
intro 26184
dne 26185
mp 813 26180 26186
intro 26187
mp 1019 3915 3915
intro 26189
intro 26190
mp 1020 3915 26191
intro 26192
dne 26193
mp 1019 26188 26194
intro 26195
mp 1021 3915 3915
intro 26197
intro 26198
mp 1023 3915 26199
intro 26200
dne 26201
mp 1021 26196 26202
intro 26203
mp 1023 3915 21129
intro 26205
dne 26206
mp 357 26204 26207
intro 26208
mp 1024 26209 3915
mp 25419 3915 26210
intro 26211
gen 26212
mp 1026 3915 26213
intro 26214
dne 26215
mp 25393 3915 26216
intro 26217
gen 26218
mp 1029 3915 26219
intro 26220
dne 26221
intro 26222
gen 26223
gen 26224
gen 26225
mp 1064 25367 26226
intro 26227
* 695 17
+ 26229 1
= 26230 163
imp 26231 89
all 26232
imp 26233 89
= 989 26229
imp 26235 89
all 26236
imp 26237 89
* 697 127
= 1531 26239
imp 26240 89
all 26241
imp 26242 89
+ 26239 1
= 26244 5
imp 26245 89
all 26246
imp 26247 89
= 1531 5
imp 26249 89
all 26250
imp 26251 89
imp 26248 26252
imp 26243 26253
= 23476 17
imp 26255 89
all 26256
imp 26257 89
= 23476 5
imp 26259 89
all 26260
imp 26261 89
imp 123 26262
imp 26258 26263
all 26264
s 163
spec 140 26266 3915
spec 26265 18312 26267
spec 26254 70 26268
+ 161 51
+ 26270 1
= 26271 26229
imp 26272 89
all 26273
imp 26274 89
= 989 26270
imp 26276 89
all 26277
imp 26278 89
+ 1529 51
= 1531 26280
imp 26281 89
all 26282
imp 26283 89
+ 26280 1
= 26285 5
imp 26286 89
all 26287
imp 26288 89
imp 26289 26252
imp 26284 26290
+ 163 51
spec 26265 26292 26267
spec 26291 18312 26293
= 26266 26292
= 988 1
imp 26296 26252
spec 125 26266 3915
spec 26297 26292 26298
+ 51 12025
= 1 26270
= 26270 1
+ 12025 51
+ 2459 1
+ 1 2459
= 26304 26305
spec 15 12025 3915
spec 26306 51 26307
= 26270 3469
refl 26292
law 26310
subst 26309 163 12025 22899 26311
subst 26302 26303 26300 26308 26312
subst 26301 26292 26300 26313 26311
s 12025
+ 2459 51
= 1 26316
= 26316 1
+ 12025 0
s 26319
+ 2459 0
s 26321
= 26322 208
add0 12025
law 26324
refl 26320
law 26326
subst 26323 26319 12025 26325 26327
addS 12025 0
law 26329
subst 26318 26320 26315 26328 26330
refl 26303
law 26332
subst 26317 26303 26315 26331 26333
= 988 208
refl 26266
law 26336
subst 26335 163 12025 22899 26337
subst 26296 26315 26303 26334 26338
subst 26296 26303 26300 26308 26339
subst 26296 26300 26292 26314 26340
mp 26295 26299 26341
mp 26279 26294 26342
+ 161 17
+ 26344 1
= 26345 26229
imp 26346 89
all 26347
imp 26348 89
= 26271 26344
imp 26350 89
all 26351
imp 26352 89
+ 1529 127
= 26285 26354
imp 26355 89
all 26356
imp 26357 89
+ 26354 1
= 26359 5
imp 26360 89
all 26361
imp 26362 89
imp 26363 26289
imp 26358 26364
+ 6817 51
+ 26366 1
= 26367 17
imp 26368 89
all 26369
imp 26370 89
= 26367 5
imp 26372 89
all 26373
imp 26374 89
imp 123 26375
imp 26371 26376
all 26377
+ 163 5
spec 140 26292 3915
spec 26378 26379 26380
spec 26365 18312 26381
= 162 161
imp 26383 89
all 26384
imp 26385 89
+ 1529 1
= 26387 1529
imp 26388 89
all 26389
imp 26390 89
+ 1529 5
= 26285 26392
imp 26393 89
all 26394
imp 26395 89
imp 253 26396
imp 26391 26397
+ 6817 1
= 26399 6817
imp 26400 89
all 26401
imp 26402 89
+ 6817 17
+ 26404 1
= 26405 6818
imp 26406 89
all 26407
imp 26408 89
imp 123 26409
imp 26403 26410
all 26411
= 6824 127
imp 26413 89
all 26414
imp 26415 89
+ 6820 1
= 26417 150
imp 26418 89
all 26419
imp 26420 89
imp 123 26421
imp 26416 26422
all 26423
all 26424
spec 159 163 3915
spec 26425 163 26426
spec 26412 51 26427
spec 26398 5 26428
spec 107 163 3915
mp 26386 26429 26430
mp 331 26431 3915
mp 26353 26382 26432
= 26379 18312
= 26344 1
imp 26435 26363
spec 125 26379 3915
spec 26436 18312 26437
+ 5 12025
= 1 26229
= 26229 1
* 9647 5
* 9609 17
= 26443 1
+ 343 163
+ 4938 161
= 26446 1
+ 5 163
+ 17 161
= 26449 25
refl 26448
law 26451
subst 26450 163 12025 22899 26452
+ 1 161
= 26446 26454
refl 26445
law 26456
subst 26455 343 5 4996 26457
subst 26447 26448 26439 26453 26458
* 9609 1
+ 55 1132
= 26460 26461
spec 5240 127 5241
spec 26462 5 26463
subst 26444 26445 26439 26459 26464
= 26229 1729
= 695 1
= 1 9599
= 9599 1
= 13540 208
refl 10363
law 26471
subst 26470 10362 127 17893 26472
addS 127 0
law 26474
subst 26469 10363 261 26473 26475
refl 9434
law 26477
subst 26468 9434 261 26476 26478
subst 26467 9434 9647 9672 26479
refl 18312
law 26481
subst 26466 261 9647 26480 26482
subst 26441 26442 26439 26465 26483
subst 26440 18312 26439 26484 26482
+ 12025 5
spec 26306 5 26307
= 26344 42
refl 26379
law 26489
subst 26488 163 12025 22899 26490
subst 26435 26486 26439 26487 26491
subst 26435 26439 18312 26485 26492
mp 26434 26438 26493
mp 26349 26433 26494
mp 26275 26343 26495
mp 26238 26269 26496
= 26244 2273
imp 26498 89
all 26499
imp 26500 89
imp 136 26501
imp 5944 26502
* 907 17
+ 26504 1
= 26505 2241
imp 26506 89
all 26507
imp 26508 89
imp 123 26509
imp 5955 26510
all 26511
+ 14099 1
= 26513 163
imp 26514 89
all 26515
imp 26516 89
imp 123 26517
imp 5969 26518
all 26519
all 26520
spec 172 261 3915
spec 26521 17 26522
spec 26512 5 26523
spec 26503 1 26524
mp 987 26525 3915
mp 123 26526 3915
mp 26234 26497 26527
intro 26528
intro 26529
intro 26530
gen 26531
gen 26532
gen 26533
gen 26534
mp 1000 26228 26535
intro 26536
= 51 350
imp 26538 89
all 26539
imp 26540 89
imp 26541 89
imp 348 26542
imp 26543 89
= 51 369
imp 26545 89
all 26546
imp 26547 89
imp 26548 89
imp 367 26549
imp 26550 89
s 12019
+ 26552 1
= 26553 382
imp 26554 89
all 26555
imp 26556 89
+ 387 12019
= 51 26558
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
imp 26557 26563
imp 26564 89
imp 26551 26565
imp 361 26566
all 26567
all 26568
imp 26544 89
imp 26569 26570
imp 26571 89
imp 26572 89
imp 26544 26573
imp 26574 89
imp 26575 89
all 26576
imp 26577 89
spec 980 51 3915
s 10287
= 342 26580
imp 26581 89
all 26582
imp 26583 89
* 1 26580
+ 26585 51
= 51 26586
imp 26587 89
all 26588
imp 26589 89
imp 26590 89
imp 26584 26591
imp 26592 89
* 183 51
s 26594
= 7 26595
imp 26596 89
all 26597
imp 26598 89
* 1 26595
+ 26600 5
= 51 26601
imp 26602 89
all 26603
imp 26604 89
imp 26605 89
imp 26599 26606
imp 26607 89
+ 26315 1
* 380 51
s 26610
= 26609 26611
imp 26612 89
all 26613
imp 26614 89
* 1 26611
+ 26616 12025
= 51 26617
imp 26618 89
all 26619
imp 26620 89
imp 26621 89
imp 26615 26622
imp 26623 89
imp 26608 26624
imp 361 26625
all 26626
all 26627
imp 26593 89
imp 26628 26629
imp 26630 89
imp 26631 89
imp 26593 26632
imp 26633 89
spec 26576 51 3915
+ 341 0
= 26636 26580
spec 26582 0 3915
= 26636 1
= 1 26580
= 26580 1
= 26580 208
refl 26580
law 26643
subst 26642 10287 51 10302 26644
subst 26641 341 5215 5261 26645
subst 26640 26580 5215 26646 26644
+ 5215 0
add0 5215
law 26649
= 26636 7106
refl 26636
law 26652
subst 26651 341 5215 5261 26653
subst 26639 26648 5215 26650 26654
subst 26639 5215 26580 26647 26655
mp 26637 26638 26656
intro 26657
mp 26584 3915 26658
* 0 26580
+ 26660 51
= 51 26661
spec 26588 0 3915
= 1 26661
= 26661 1
+ 0 51
spec 3 51 3915
= 26661 3469
= 26660 1
* 0 5215
spec 49 5215 3915
= 26660 48
refl 26660
law 26673
subst 26672 26580 5215 26646 26674
subst 26669 26670 0 26671 26675
refl 26661
law 26677
subst 26668 26660 0 26676 26678
subst 26665 26666 51 26667 26679
subst 26664 26661 51 26680 26678
mp 26662 26663 26681
intro 26682
mp 26590 26659 26683
intro 26684
mp 26593 3915 26685
= 184 17
imp 26687 89
all 26688
imp 26689 89
spec 196 5 3915
= 799 0
imp 26692 89
all 26693
imp 26694 89
imp 112 4024
imp 26695 26696
spec 4934 0 4935
spec 26697 5 26698
mp 361 26699 3915
mp 5074 26700 5081
mp 26690 26691 26701
intro 26702
dne 26703
intro 26704
intro 26705
gen 26706
gen 26707
mp 26628 3915 26708
mp 26593 26709 26685
intro 26710
mp 26631 26686 26711
intro 26712
mp 26634 26635 26713
intro 26714
mp 26578 26579 26715
intro 26716
gen 26717
mp 983 26537 26718
intro 26719
imp 2039 89
all 26721
imp 26722 89
imp 951 26723
all 26724
imp 2026 89
all 26726
imp 26727 89
ind 951
spec 26726 51 3915
mp 411 26730 3915
intro 26731
mp 26728 26729 26732
imp 14735 89
all 26734
imp 26735 89
spec 26734 58 3915
s 26239
+ 26738 1
= 26739 12258
imp 26740 89
all 26741
imp 26742 89
+ 12263 26239
= 17 26744
imp 26745 89
all 26746
imp 26747 89
imp 26748 89
imp 26743 26749
imp 26750 89
imp 26751 89
imp 14724 26752
imp 26753 89
imp 26754 89
imp 357 26755
imp 26756 89
imp 26757 89
all 26758
imp 26759 89
imp 26760 89
all 26761
imp 26762 89
imp 2053 26763
spec 947 5 3915
spec 26764 1 26765
mp 906 26766 3915
mp 945 26737 26767
intro 26768
mp 26736 3915 26769
intro 26770
gen 26771
mp 950 3915 26772
intro 26773
dne 26774
intro 26775
gen 26776
mp 26725 26733 26777
mp 952 26720 26778
intro 26779
* 697 142
s 26781
+ 26782 1
= 26783 12258
imp 26784 89
all 26785
imp 26786 89
+ 12263 26781
= 17 26788
imp 26789 89
all 26790
imp 26791 89
imp 26792 89
imp 26787 26793
imp 26794 89
imp 26795 89
imp 14724 26796
imp 26797 89
imp 26798 89
imp 357 26799
imp 26800 89
imp 26801 89
all 26802
imp 26803 89
imp 26804 89
all 26805
imp 26806 89
* 907 506
s 26808
+ 26809 1
= 26810 7020
imp 26811 89
all 26812
imp 26813 89
+ 7025 26808
= 17 26815
imp 26816 89
all 26817
imp 26818 89
imp 26819 89
imp 26814 26820
imp 26821 89
imp 26822 89
imp 7017 26823
imp 26824 89
imp 26825 89
imp 357 26826
imp 26827 89
imp 26828 89
all 26829
imp 26830 89
imp 26831 89
all 26832
imp 26833 89
imp 26822 25437
imp 26835 89
imp 26836 89
all 26837
imp 26838 89
imp 26839 89
all 26840
* 261 17
spec 25457 26842 25482
* 1660 646
s 26844
+ 26845 1
= 26846 20562
imp 26847 89
all 26848
imp 26849 89
+ 20567 26844
= 17 26851
imp 26852 89
all 26853
imp 26854 89
imp 26855 89
imp 26850 26856
imp 26857 89
imp 26858 89
imp 20559 26859
imp 26860 89
imp 26861 89
imp 357 26862
imp 26863 89
imp 26864 89
all 26865
imp 26866 89
imp 26867 89
all 26868
imp 26869 89
* 2871 653
s 26871
+ 26872 1
= 26873 2963
imp 26874 89
all 26875
imp 26876 89
+ 2968 26871
= 17 26878
imp 26879 89
all 26880
imp 26881 89
imp 26882 89
imp 26877 26883
imp 26884 89
imp 26885 89
imp 2960 26886
imp 26887 89
imp 26888 89
imp 357 26889
imp 26890 89
imp 26891 89
all 26892
imp 26893 89
imp 26894 89
all 26895
imp 26896 89
= 506 388
imp 26898 89
all 26899
imp 26900 89
imp 26901 89
imp 386 26902
imp 26903 89
imp 20741 26904
imp 20556 26905
all 26906
all 26907
= 127 26851
imp 26909 89
all 26910
imp 26911 89
imp 26912 89
imp 26850 26913
imp 26914 89
imp 26915 89
imp 26908 26916
imp 26917 89
imp 26918 89
imp 25545 26919
imp 26920 89
imp 26921 89
all 26922
imp 26923 89
spec 26895 5 3915
spec 26922 1 3915
= 379 25615
imp 26927 89
all 26928
imp 26929 89
+ 25620 377
= 646 26931
imp 26932 89
all 26933
imp 26934 89
imp 26935 89
imp 26930 26936
imp 26937 89
spec 25670 58 25674
mp 25633 26939 25683
= 20861 25640
imp 26941 89
all 26942
imp 26943 89
+ 25645 18312
= 653 26945
imp 26946 89
all 26947
imp 26948 89
imp 26949 89
imp 26944 26950
imp 26951 89
imp 25699 26952
imp 18110 26953
= 379 25715
imp 26955 89
all 26956
imp 26957 89
+ 25720 377
= 824 26959
imp 26960 89
all 26961
imp 26962 89
imp 26963 89
imp 26958 26964
imp 26965 89
imp 833 26966
imp 2867 26967
all 26968
spec 26969 5 3915
spec 26954 1 26970
mp 1252 26971 3915
mp 25432 26972 25893
mp 26938 26940 26973
intro 26974
mp 1252 26975 25908
mp 395 3915 26976
intro 26977
* 6 17
s 26979
+ 26980 1
= 26981 25916
imp 26982 89
all 26983
imp 26984 89
+ 25921 26979
= 506 26986
imp 26987 89
all 26988
imp 26989 89
imp 26990 89
imp 26985 26991
imp 26992 89
+ 4172 1
= 26994 25932
imp 26995 89
all 26996
imp 26997 89
+ 25937 4171
= 506 26999
imp 27000 89
all 27001
imp 27002 89
imp 27003 89
imp 26998 27004
imp 27005 89
subst 27006 646 1 26129 3915
subst 26993 653 5 25930 27007
mp 395 3915 27008
intro 27009
mp 25613 26978 27010
intro 27011
dne 27012
intro 27013
intro 27014
gen 27015
gen 27016
mp 7017 3915 27017
mp 26822 27018 3915
intro 27019
mp 26825 25611 27020
intro 27021
mp 26828 26926 27022
intro 27023
mp 26924 26925 27024
intro 27025
intro 27026
mp 26835 3915 26153
intro 27028
dne 27029
mp 25436 27027 27030
intro 27031
mp 26822 3915 3915
intro 27033
intro 27034
mp 26835 3915 27035
intro 27036
dne 27037
mp 26822 27032 27038
intro 27039
mp 26836 27040 3915
mp 26897 3915 27041
intro 27042
gen 27043
mp 26838 3915 27044
intro 27045
dne 27046
mp 26870 3915 27047
intro 27048
gen 27049
mp 26841 26843 27050
intro 27051
dne 27052
intro 27053
mp 896 3915 26183
intro 27055
dne 27056
mp 813 27054 27057
intro 27058
mp 894 3915 3915
intro 27060
intro 27061
mp 896 3915 27062
intro 27063
dne 27064
mp 894 27059 27065
intro 27066
mp 897 3915 3915
intro 27068
intro 27069
mp 899 3915 27070
intro 27071
dne 27072
mp 897 27067 27073
intro 27074
mp 899 3915 21129
intro 27076
dne 27077
mp 357 27075 27078
intro 27079
mp 900 27080 3915
mp 26834 3915 27081
intro 27082
gen 27083
mp 902 3915 27084
intro 27085
dne 27086
mp 26807 3915 27087
intro 27088
gen 27089
mp 905 3915 27090
intro 27091
dne 27092
intro 27093
gen 27094
gen 27095
mp 948 26780 27096
intro 27097
s 10185
= 7 27099
imp 27100 89
all 27101
imp 27102 89
* 1 27099
+ 27104 5
= 824 27105
imp 27106 89
all 27107
imp 27108 89
imp 27109 89
imp 27103 27110
imp 27111 89
imp 27112 89
all 27113
imp 866 89
all 27115
imp 27116 89
= 1614 369
imp 27118 89
all 27119
imp 27120 89
imp 27121 89
imp 367 27122
imp 27123 89
imp 27124 89
all 27125
imp 27126 89
all 27127
spec 480 646 3915
spec 27128 506 27129
spec 27117 5 27130
= 184 27099
imp 27132 89
all 27133
imp 27134 89
+ 27104 17
= 824 27136
imp 27137 89
all 27138
imp 27139 89
imp 27140 89
imp 27135 27141
imp 27142 89
* 695 824
s 27144
= 7 27145
imp 27146 89
all 27147
imp 27148 89
* 1 27145
+ 27150 5
= 857 27151
imp 27152 89
all 27153
imp 27154 89
imp 27155 89
imp 27149 27156
imp 27157 89
* 695 646
s 27159
= 184 27160
imp 27161 89
all 27162
imp 27163 89
* 1 27160
+ 27165 17
= 653 27166
imp 27167 89
all 27168
imp 27169 89
imp 27170 89
imp 27164 27171
imp 27172 89
= 7 27160
imp 27174 89
all 27175
imp 27176 89
+ 27165 5
= 653 27178
imp 27179 89
all 27180
imp 27181 89
imp 27182 89
imp 27177 27183
imp 27184 89
imp 27185 119
imp 27173 27186
* 697 653
s 27188
= 184 27189
imp 27190 89
all 27191
imp 27192 89
* 1 27189
+ 27194 17
= 824 27195
imp 27196 89
all 27197
imp 27198 89
imp 27199 89
imp 27193 27200
imp 27201 89
= 7 27189
imp 27203 89
all 27204
imp 27205 89
+ 27194 5
= 824 27207
imp 27208 89
all 27209
imp 27210 89
imp 27211 89
imp 27206 27212
imp 27213 89
imp 27214 119
imp 27202 27215
all 27216
* 261 824
s 27218
= 184 27219
imp 27220 89
all 27221
imp 27222 89
* 1 27219
+ 27224 17
= 857 27225
imp 27226 89
all 27227
imp 27228 89
imp 27229 89
imp 27223 27230
imp 27231 89
= 7 27219
imp 27233 89
all 27234
imp 27235 89
+ 27224 5
= 857 27237
imp 27238 89
all 27239
imp 27240 89
imp 27241 89
imp 27236 27242
imp 27243 89
imp 27244 119
imp 27232 27245
all 27246
all 27247
= 1614 600
imp 27249 89
all 27250
imp 27251 89
imp 27252 89
imp 598 27253
imp 27254 89
= 1614 751
imp 27256 89
all 27257
imp 27258 89
imp 27259 89
imp 750 27260
imp 27261 89
imp 27262 119
imp 27255 27263
all 27264
all 27265
all 27266
spec 764 506 3915
spec 27267 142 27268
spec 27248 17 27269
spec 27217 1 27270
spec 27187 5 27271
= 696 506
imp 27273 89
all 27274
imp 27275 89
imp 27158 27185
imp 27276 27277
imp 817 25761
all 27279
spec 27280 17 3915
spec 27278 1 27281
mp 4086 27282 3915
mp 27112 27283 3915
mp 20859 27272 27284
mp 21025 27285 3915
subst 27158 1 5 27286 3915
mp 27143 3915 27287
intro 27288
gen 27289
mp 27114 27131 27290
intro 27291
dne 27292
intro 27293
intro 27294
intro 27295
gen 27296
gen 27297
gen 27298
gen 27299
gen 27300
gen 27301
gen 27302
mp 891 27098 27303
intro 27304
imp 505 447
imp 253 27306
all 27307
+ 506 17
+ 27309 1
= 27310 5
imp 27311 89
all 27312
imp 27313 89
imp 27314 89
imp 27308 27315
imp 27316 89
imp 27317 89
imp 253 27318
imp 27319 89
imp 27320 89
all 27321
+ 646 127
+ 27323 1
= 27324 5
imp 27325 89
all 27326
imp 27327 89
imp 27328 89
imp 450 27329
imp 27330 89
imp 27331 89
imp 253 27332
imp 27333 89
imp 27334 89
all 27335
imp 27336 89
spec 460 128 3915
spec 27337 5 27338
imp 866 376
imp 1073 27340
all 27341
all 27342
imp 27343 89
imp 1488 27344
imp 27345 89
imp 27346 89
all 27347
imp 27348 89
imp 27349 89
all 27350
imp 27351 89
imp 833 784
imp 817 27353
all 27354
all 27355
imp 27356 89
all 27357
imp 21571 447
imp 253 27359
all 27360
imp 866 784
imp 1073 27362
all 27363
all 27364
imp 27365 89
all 27366
imp 27367 89
imp 18275 27368
imp 27361 27369
imp 253 27370
imp 25760 784
imp 645 27372
all 27373
all 27374
imp 27375 89
all 27376
imp 27377 89
imp 21658 27378
imp 450 27379
imp 253 27380
all 27381
= 1816 655
imp 27383 89
all 27384
imp 27385 89
imp 27386 89
imp 652 27387
imp 27388 89
imp 27389 784
imp 645 27390
all 27391
all 27392
imp 27393 89
all 27394
imp 27395 89
imp 11774 27396
imp 450 27397
imp 253 27398
all 27399
all 27400
spec 797 142 3915
spec 27401 127 27402
spec 27382 17 27403
spec 27371 1 27404
mp 253 27405 3915
mp 27308 27406 3915
= 1708 27309
imp 27408 89
all 27409
imp 27410 89
= 1808 27323
imp 27412 89
all 27413
imp 27414 89
imp 27328 18275
imp 27415 27416
imp 123 21658
imp 21622 27418
all 27419
spec 140 142 3915
spec 27420 4883 27421
spec 27417 1 27422
= 4883 4883
spec 27409 5 3915
refl 4883
law 27426
mp 27424 27425 27427
intro 27428
mp 27411 27423 27429
mp 27314 27430 3915
mp 13718 27407 27431
imp 25760 376
imp 1252 27433
all 27434
all 27435
imp 27436 89
imp 3342 27437
imp 27438 89
imp 27439 89
all 27440
imp 27441 89
imp 27442 89
all 27443
imp 27444 89
= 696 26738
imp 27446 89
all 27447
imp 27448 89
* 1 26738
+ 27450 142
= 5 27451
imp 27452 89
all 27453
imp 27454 89
imp 27455 89
imp 27449 27456
imp 27457 89
= 142 25425
imp 27459 89
all 27460
imp 27461 89
imp 27462 89
imp 25423 27463
imp 27464 89
= 127 25425
imp 27466 89
all 27467
imp 27468 89
imp 27469 89
imp 25423 27470
imp 27471 89
imp 27465 27472
imp 1073 27473
all 27474
all 27475
imp 27476 89
imp 27458 27477
imp 27478 89
imp 27479 89
all 27480
imp 21571 558
imp 253 27482
all 27483
imp 18279 631
imp 253 27485
all 27486
* 907 142
s 27488
= 184 27489
imp 27490 89
all 27491
imp 27492 89
* 1 27489
+ 27494 17
= 5 27495
imp 27496 89
all 27497
imp 27498 89
imp 27499 89
imp 27493 27500
imp 27501 89
= 506 655
imp 27503 89
all 27504
imp 27505 89
imp 27506 89
imp 652 27507
imp 27508 89
imp 27509 669
imp 1252 27510
all 27511
all 27512
imp 27513 89
imp 27502 27514
imp 27515 89
imp 27516 89
all 27517
imp 27518 89
imp 443 27519
imp 27487 27520
imp 304 27521
imp 443 510
imp 253 27523
all 27524
= 5 21018
imp 27526 89
all 27527
imp 27528 89
imp 27529 89
imp 21017 27530
imp 27531 89
= 646 826
imp 27533 89
all 27534
imp 27535 89
imp 27536 89
imp 823 27537
imp 27538 89
= 127 826
imp 27540 89
all 27541
imp 27542 89
imp 27543 89
imp 823 27544
imp 27545 89
imp 27539 27546
imp 645 27547
all 27548
all 27549
imp 27550 89
imp 27532 27551
imp 27552 89
imp 27553 89
all 27554
imp 27555 89
imp 505 27556
imp 27525 27557
imp 501 27558
all 27559
spec 685 1 3915
spec 684 5 27561
spec 27560 127 27562
spec 27522 17 27563
mp 331 27564 3915
mp 27484 27565 3915
= 27324 17
imp 27567 89
all 27568
imp 27569 89
= 128 27323
imp 27571 89
all 27572
imp 27573 89
+ 653 142
= 143 27575
imp 27576 89
all 27577
imp 27578 89
+ 27575 1
= 27580 5
imp 27581 89
all 27582
imp 27583 89
imp 27584 769
imp 27579 27585
spec 13721 27309 13722
spec 27586 5 27587
= 11041 27309
spec 27572 506 3915
spec 10357 506 10358
mp 27589 27590 27591
intro 27592
mp 27574 27588 27593
mp 27570 27594 3915
mp 132 27566 27595
imp 25783 376
imp 1656 27597
all 27598
all 27599
imp 27600 89
imp 11264 27601
imp 27602 89
imp 27603 89
all 27604
imp 27605 89
imp 27606 89
all 27607
imp 27608 89
spec 27607 1 3915
imp 866 27472
imp 1073 27611
all 27612
all 27613
imp 27614 89
imp 27458 27615
imp 27616 89
spec 27440 17 3915
mp 27458 3915 3915
= 506 25692
imp 27620 89
all 27621
imp 27622 89
imp 27623 89
imp 25690 27624
imp 27625 89
= 142 25692
imp 27627 89
all 27628
imp 27629 89
imp 27630 89
imp 25690 27631
imp 27632 89
imp 27626 27633
imp 9119 27634
= 506 826
imp 27636 89
all 27637
imp 27638 89
imp 27639 89
imp 823 27640
imp 27641 89
imp 27539 27642
imp 1656 27643
all 27644
spec 27645 5 3915
spec 27635 1 27646
mp 1073 27647 3915
* 261 857
s 27649
= 7 27650
imp 27651 89
all 27652
imp 27653 89
* 1 27650
+ 27655 5
= 1614 27656
imp 27657 89
all 27658
imp 27659 89
imp 27660 89
imp 27654 27661
imp 27662 89
imp 27663 27626
imp 9119 27664
imp 25783 27539
imp 1656 27666
all 27667
spec 27668 5 3915
spec 27665 1 27669
mp 1073 27670 3915
mp 866 27671 3915
mp 27465 27648 27672
intro 27673
intro 27674
gen 27675
gen 27676
mp 27614 27619 27677
intro 27678
mp 27617 27618 27679
intro 27680
mp 27442 27610 27681
intro 27682
intro 27683
mp 27476 3915 3915
intro 27685
intro 27686
mp 27478 3915 27687
intro 27688
dne 27689
mp 27476 27684 27690
intro 27691
intro 27619
intro 27693
mp 27478 3915 27694
intro 27695
dne 27696
mp 27458 27692 27697
intro 27698
mp 27479 27699 3915
mp 27609 3915 27700
intro 27701
gen 27702
mp 27481 27596 27703
intro 27704
dne 27705
mp 27445 3915 27706
intro 27707
gen 27708
mp 27358 27432 27709
intro 27710
dne 27711
intro 27712
mp 27314 3915 3915
intro 27714
intro 27715
mp 27316 3915 27716
intro 27717
dne 27718
mp 27314 27713 27719
intro 27720
mp 27308 3915 3915
intro 27722
intro 27723
mp 27316 3915 27724
intro 27725
dne 27726
mp 27308 27721 27727
intro 27728
mp 27317 3915 3915
intro 27730
intro 27731
mp 27319 3915 27732
intro 27733
dne 27734
mp 27317 27729 27735
intro 27736
mp 253 3915 3915
intro 27738
intro 27739
mp 27319 3915 27740
intro 27741
dne 27742
mp 253 27737 27743
intro 27744
mp 27320 27745 3915
mp 27352 3915 27746
intro 27747
gen 27748
mp 27322 27339 27749
intro 27750
dne 27751
gen 27752
gen 27753
gen 27754
gen 27755
mp 850 27305 27756
intro 27757
imp 833 27472
imp 2393 27759
all 27760
all 27761
imp 27762 89
all 27763
imp 27764 89
imp 443 27765
all 27766
spec 27766 5 3915
mp 4874 27768 5090
intro 27769
= 184 695
imp 27771 89
all 27772
imp 27773 89
imp 27774 27759
all 27775
all 27776
imp 27777 89
all 27778
imp 27779 89
imp 283 27780
imp 27766 27781
all 27782
imp 361 785
all 27784
all 27785
imp 27786 89
all 27787
imp 27788 89
imp 5074 27789
ind 27766
= 0 369
imp 27792 89
all 27793
imp 27794 89
imp 27795 89
imp 367 27796
imp 27797 89
imp 25432 27798
imp 361 27799
all 27800
all 27801
spec 27787 0 3915
mp 27802 27803 26708
intro 27804
intro 27805
mp 27790 27791 27806
mp 443 3915 3915
= 184 697
imp 27809 89
all 27810
imp 27811 89
imp 866 669
imp 27812 27813
all 27814
all 27815
imp 27816 89
all 27817
imp 27818 89
imp 25699 89
all 27820
imp 833 89
all 27822
imp 27823 89
= 857 369
imp 27825 89
all 27826
imp 27827 89
imp 27828 89
imp 367 27829
imp 27830 89
imp 27831 89
all 27832
imp 27833 89
all 27834
spec 480 506 3915
spec 27835 142 27836
spec 27824 5 27837
imp 25760 27546
imp 911 27839
all 27840
all 27841
imp 27842 89
all 27843
imp 27844 89
* 695 506
s 27846
= 184 27847
imp 27848 89
all 27849
imp 27850 89
* 1 27847
+ 27852 17
= 5 27853
imp 27854 89
all 27855
imp 27856 89
imp 27857 89
imp 27851 27858
imp 27859 89
imp 27642 27546
imp 817 27861
all 27862
all 27863
imp 27864 89
imp 27860 27865
imp 27866 89
imp 27867 89
all 27868
imp 21571 2444
imp 253 27870
all 27871
* 697 646
s 27873
= 184 27874
imp 27875 89
all 27876
imp 27877 89
* 1 27874
+ 27879 17
= 5 27880
imp 27881 89
all 27882
imp 27883 89
imp 27884 89
imp 27878 27885
imp 27886 89
= 646 859
imp 27888 89
all 27889
imp 27890 89
imp 27891 89
imp 856 27892
imp 27893 89
= 127 859
imp 27895 89
all 27896
imp 27897 89
imp 27898 89
imp 856 27899
imp 27900 89
imp 27894 27901
imp 1073 27902
all 27903
all 27904
imp 27905 89
imp 27887 27906
imp 27907 89
imp 27908 89
all 27909
imp 27910 89
imp 21571 27911
imp 27872 27912
imp 4044 27913
imp 443 2826
imp 253 27915
all 27916
= 5 27136
imp 27918 89
all 27919
imp 27920 89
imp 27921 89
imp 27135 27922
imp 27923 89
= 653 25753
imp 27925 89
all 27926
imp 27927 89
imp 27928 89
imp 25751 27929
imp 27930 89
= 127 25753
imp 27932 89
all 27933
imp 27934 89
imp 27935 89
imp 25751 27936
imp 27937 89
imp 27931 27938
imp 645 27939
all 27940
all 27941
imp 27942 89
imp 27924 27943
imp 27944 89
imp 27945 89
all 27946
imp 27947 89
imp 18279 27948
imp 27917 27949
imp 4435 27950
all 27951
= 824 655
imp 27953 89
all 27954
imp 27955 89
imp 27956 89
imp 652 27957
imp 27958 89
imp 27959 669
imp 645 27960
all 27961
all 27962
imp 27963 89
imp 641 27964
imp 27965 89
imp 27966 89
all 27967
imp 27968 89
imp 443 27969
imp 634 27970
imp 304 27971
all 27972
all 27973
spec 685 5 3915
spec 27974 127 27975
spec 27952 17 27976
spec 27914 1 27977
mp 501 27978 3915
= 8 653
imp 27980 89
all 27981
imp 27982 89
imp 27983 2444
imp 253 27984
spec 27985 1 3915
mp 253 27986 3915
= 143 646
imp 27988 89
all 27989
imp 27990 89
imp 13718 123
imp 17510 27992
spec 140 1 3915
spec 139 127 27994
spec 27993 506 27995
mp 505 27996 3915
mp 27991 27997 3915
mp 18279 27987 27998
intro 27999
intro 28000
gen 28001
mp 513 27979 28002
= 2556 142
imp 28004 89
all 28005
imp 28006 89
imp 11774 123
imp 25900 28008
spec 139 646 27994
spec 28009 127 28010
* 695 653
s 28012
= 7 28013
imp 28014 89
all 28015
imp 28016 89
* 1 28013
+ 28018 5
= 824 28019
imp 28020 89
all 28021
imp 28022 89
imp 28023 89
imp 28017 28024
imp 28025 89
= 8 824
imp 28027 89
all 28028
imp 28029 89
imp 28026 28030
= 8 857
imp 28032 89
all 28033
imp 28034 89
imp 866 28035
all 28036
= 8 1614
imp 28038 89
all 28039
imp 28040 89
imp 27124 28041
all 28042
all 28043
spec 690 646 3915
spec 28044 506 28045
spec 28037 17 28046
spec 28031 1 28047
mp 25699 28048 3915
mp 27983 28011 28049
mp 28007 28050 3915
mp 505 28003 28051
imp 25783 27901
imp 12252 28053
all 28054
all 28055
imp 28056 89
all 28057
imp 28058 89
spec 28057 1 3915
imp 6769 89
= 799 653
imp 28062 89
all 28063
imp 28064 89
= 646 27237
imp 28066 89
all 28067
imp 28068 89
imp 28069 89
imp 27236 28070
imp 28071 89
= 142 27237
imp 28073 89
all 28074
imp 28075 89
imp 28076 89
imp 27236 28077
imp 28078 89
imp 28072 28079
imp 28065 28080
= 506 25753
imp 28082 89
all 28083
imp 28084 89
imp 28085 89
imp 25751 28086
imp 28087 89
imp 27931 28088
imp 1252 28089
all 28090
spec 28091 5 3915
spec 28081 1 28092
mp 817 28093 3915
* 261 1614
s 28095
= 7 28096
imp 28097 89
all 28098
imp 28099 89
* 1 28096
+ 28101 5
= 1816 28102
imp 28103 89
all 28104
imp 28105 89
imp 28106 89
imp 28100 28107
imp 28108 89
imp 28109 28072
imp 28065 28110
imp 25807 27931
imp 1252 28112
all 28113
spec 28114 5 3915
spec 28111 1 28115
mp 817 28116 3915
mp 25760 28117 3915
mp 27642 28094 28118
intro 28119
spec 25902 506 25903
spec 5429 506 5430
mp 911 28122 3915
mp 17515 28121 28123
mp 28061 28124 3915
mp 817 28120 28125
mp 27546 3915 28126
intro 28127
* 6 824
s 28129
= 184 28130
imp 28131 89
all 28132
imp 28133 89
* 1 28130
+ 28135 17
= 142 28136
imp 28137 89
all 28138
imp 28139 89
imp 28140 89
imp 28134 28141
imp 28142 89
subst 1163 5 506 3915 5130
* 907 857
s 28145
= 7 28146
imp 28147 89
all 28148
imp 28149 89
* 1 28146
+ 28151 5
= 1614 28152
imp 28153 89
all 28154
imp 28155 89
imp 28156 89
imp 28150 28157
imp 28158 89
* 1660 824
s 28160
= 7 28161
imp 28162 89
all 28163
imp 28164 89
* 1 28161
+ 28166 5
= 142 28167
imp 28168 89
all 28169
imp 28170 89
imp 28171 89
imp 28165 28172
imp 28173 89
= 696 28146
imp 28175 89
all 28176
imp 28177 89
+ 28151 142
= 1614 28179
imp 28180 89
all 28181
imp 28182 89
imp 28183 89
imp 28178 28184
imp 28185 89
* 1660 1614
s 28187
= 3330 28188
imp 28189 89
all 28190
imp 28191 89
* 1 28188
+ 28193 506
= 1816 28194
imp 28195 89
all 28196
imp 28197 89
imp 28198 89
imp 28192 28199
imp 28200 89
= 7 28188
imp 28202 89
all 28203
imp 28204 89
+ 28193 5
= 1816 28206
imp 28207 89
all 28208
imp 28209 89
imp 28210 89
imp 28205 28211
imp 28212 89
imp 28213 6122
imp 28201 28214
* 2871 1816
s 28216
= 184 28217
imp 28218 89
all 28219
imp 28220 89
* 1 28217
+ 28222 17
= 2563 28223
imp 28224 89
all 28225
imp 28226 89
imp 28227 89
imp 28221 28228
imp 28229 89
= 7 28217
imp 28231 89
all 28232
imp 28233 89
+ 28222 5
= 2563 28235
imp 28236 89
all 28237
imp 28238 89
imp 28239 89
imp 28234 28240
imp 28241 89
imp 28242 119
imp 28230 28243
all 28244
* 261 2563
s 28246
= 184 28247
imp 28248 89
all 28249
imp 28250 89
* 1 28247
+ 28252 17
= 3841 28253
imp 28254 89
all 28255
imp 28256 89
imp 28257 89
imp 28251 28258
imp 28259 89
= 7 28247
imp 28261 89
all 28262
imp 28263 89
+ 28252 5
= 3841 28265
imp 28266 89
all 28267
imp 28268 89
imp 28269 89
imp 28264 28270
imp 28271 89
imp 28272 119
imp 28260 28273
all 28274
all 28275
= 4151 600
imp 28277 89
all 28278
imp 28279 89
imp 28280 89
imp 598 28281
imp 28282 89
= 4151 751
imp 28284 89
all 28285
imp 28286 89
imp 28287 89
imp 750 28288
imp 28289 89
imp 28290 119
imp 28283 28291
all 28292
all 28293
all 28294
spec 764 857 3915
spec 28295 824 28296
spec 28276 506 28297
spec 28245 127 28298
spec 28215 1 28299
mp 28186 28300 3915
mp 28159 28301 3915
subst 28174 127 1 28302 3915
intro 28303
* 6 1614
s 28305
= 184 28306
imp 28307 89
all 28308
imp 28309 89
* 1 28306
+ 28311 17
= 1816 28312
imp 28313 89
all 28314
imp 28315 89
imp 28316 89
imp 28310 28317
imp 28318 89
refl 506
law 28320
subst 2827 506 5 28144 28321
subst 28319 5 506 28322 3915
mp 28159 28304 28323
subst 28143 506 5 28144 28324
mp 27546 3915 28325
intro 28326
mp 28061 28128 28327
intro 28328
dne 28329
intro 28330
intro 28331
gen 28332
gen 28333
mp 27842 28060 28334
intro 28335
intro 28336
mp 27864 3915 3915
intro 28338
intro 28339
mp 27866 3915 28340
intro 28341
dne 28342
mp 27864 28337 28343
intro 28344
mp 27860 3915 3915
intro 28346
intro 28347
mp 27866 3915 28348
intro 28349
dne 28350
mp 27860 28345 28351
intro 28352
mp 27867 28353 3915
mp 28059 3915 28354
intro 28355
gen 28356
mp 27869 28052 28357
intro 28358
dne 28359
mp 27845 3915 28360
intro 28361
gen 28362
mp 27821 27838 28363
intro 28364
dne 28365
mp 27819 3915 28366
intro 28367
gen 28368
mp 27764 27808 28369
intro 28370
dne 28371
intro 28372
= 25 183
imp 28374 89
all 28375
imp 28376 89
imp 201 123
imp 28377 28378
spec 139 208 27994
spec 28379 17 28380
spec 117 1 3915
mp 117 28381 28382
mp 283 28383 3915
mp 443 28373 28384
intro 28385
intro 28386
gen 28387
mp 27783 27807 28388
mp 27767 27770 28389
intro 28390
intro 28391
intro 28392
gen 28393
gen 28394
gen 28395
gen 28396
mp 798 27758 28397
intro 28398
+ 608 5
= 28400 506
imp 28401 89
all 28402
imp 28403 89
imp 28404 89
imp 750 28405
imp 28406 89
+ 608 17
= 28408 506
imp 28409 89
all 28410
imp 28411 89
imp 28412 89
imp 598 28413
imp 28414 89
= 799 27847
imp 28416 89
all 28417
imp 28418 89
* 27847 1
+ 28420 127
= 28421 646
imp 28422 89
all 28423
imp 28424 89
imp 28425 89
imp 28419 28426
imp 28427 89
= 7 27847
imp 28429 89
all 28430
imp 28431 89
+ 28420 5
= 28433 646
imp 28434 89
all 28435
imp 28436 89
imp 28437 89
imp 28432 28438
imp 28439 89
imp 28440 2351
imp 28428 28441
* 27874 1
+ 28443 17
= 28444 653
imp 28445 89
all 28446
imp 28447 89
imp 28448 89
imp 27878 28449
imp 28450 89
= 7 27874
imp 28452 89
all 28453
imp 28454 89
+ 28443 5
= 28456 653
imp 28457 89
all 28458
imp 28459 89
imp 28460 89
imp 28455 28461
imp 28462 89
imp 28463 119
imp 28451 28464
all 28465
= 721 824
imp 28467 89
all 28468
imp 28469 89
imp 28470 89
imp 720 28471
imp 28472 89
= 267 824
imp 28474 89
all 28475
imp 28476 89
imp 28477 89
imp 265 28478
imp 28479 89
imp 28480 119
imp 28473 28481
all 28482
all 28483
spec 740 142 3915
spec 28484 362 28485
spec 28466 5 28486
spec 28442 1 28487
+ 27852 5
= 646 28489
imp 28490 89
all 28491
imp 28492 89
imp 28493 89
imp 28432 28494
imp 28495 89
imp 28496 28440
* 648 1
+ 28498 5
= 28499 653
imp 28500 89
all 28501
imp 28502 89
imp 28503 89
imp 652 28504
imp 28505 89
imp 662 28506
all 28507
= 824 369
imp 28509 89
all 28510
imp 28511 89
imp 28512 89
imp 367 28513
imp 28514 89
= 463 824
imp 28516 89
all 28517
imp 28518 89
imp 28519 89
imp 367 28520
imp 28521 89
imp 28515 28522
all 28523
all 28524
spec 745 142 3915
spec 28525 127 28526
spec 28508 17 28527
spec 28497 5 28528
mp 607 28529 3915
mp 28415 28488 28530
spec 28497 1 28528
mp 758 28532 3915
mp 28407 28531 28533
intro 28534
intro 28535
gen 28536
gen 28537
gen 28538
gen 28539
gen 28540
mp 765 28399 28541
intro 28542
mp 367 3915 3915
intro 28544
intro 28545
mp 375 3915 28546
intro 28547
dne 28548
mp 367 3915 28549
mp 373 3915 3915
intro 28551
intro 28552
mp 375 3915 28553
intro 28554
dne 28555
spec 28410 1 3915
* 566 5
+ 28558 17
= 28559 1
subst 2899 142 369 3915 18405
= 28559 42
= 608 599
spec 66 363 3915
spec 28563 1 28564
refl 463
law 28566
subst 28562 462 368 28565 28567
subst 28560 369 142 28561 28568
mp 464 28557 28569
intro 28570
mp 28412 3915 28571
intro 28572
gen 28573
mp 372 28556 28574
intro 28575
dne 28576
mp 467 28550 28577
intro 28578
intro 28579
gen 28580
gen 28581
gen 28582
gen 28583
mp 746 28543 28584
intro 28585
imp 707 89
all 28587
+ 702 17
= 703 28589
= 9669 3397
imp 28591 21494
spec 18397 17 18398
spec 28592 702 28593
+ 20600 142
= 28595 1
+ 20588 127
+ 20600 127
= 28597 28598
= 799 697
imp 28600 89
all 28601
imp 28602 89
= 696 907
imp 28604 89
all 28605
imp 28606 89
+ 1093 127
= 28608 646
+ 20588 142
= 28610 646
imp 28611 219
imp 28609 28612
imp 28607 28613
= 3330 1660
imp 28615 89
all 28616
imp 28617 89
+ 1256 142
= 28619 653
* 907 1
+ 28621 506
= 28622 653
imp 28623 219
imp 28620 28624
imp 28618 28625
all 28626
= 5951 2871
imp 28628 89
all 28629
imp 28630 89
+ 1661 506
= 28632 824
* 1660 1
+ 28634 17
= 28635 824
imp 28636 219
imp 28633 28637
imp 28631 28638
all 28639
all 28640
= 696 3479
imp 28642 89
all 28643
imp 28644 89
+ 2872 127
= 28646 857
* 2871 1
+ 28648 17
= 28649 857
imp 28650 219
imp 28647 28651
imp 28645 28652
all 28653
all 28654
all 28655
all 18328
spec 715 506 3915
spec 28657 142 28658
spec 28656 17 28659
spec 28641 127 28660
spec 28627 1 28661
spec 28614 5 28662
mp 28603 28663 3915
mp 707 28664 3915
mp 704 28665 3915
mp 123 5687 28666
= 3330 907
imp 28668 89
all 28669
imp 28670 89
= 28595 646
= 28597 646
imp 28673 443
imp 28672 28674
imp 28671 28675
= 5951 1660
imp 28677 89
all 28678
imp 28679 89
+ 1256 506
= 28681 653
+ 28621 142
= 28683 653
imp 28684 219
imp 28682 28685
imp 28680 28686
all 28687
= 5965 2871
imp 28689 89
all 28690
imp 28691 89
+ 1661 646
= 28693 824
imp 28694 28637
imp 28692 28695
all 28696
all 28697
spec 28656 127 28659
spec 28698 17 28699
spec 28688 5 28700
spec 28676 1 28701
mp 701 28702 3915
mp 704 28703 3915
mp 707 28704 3915
mp 219 28667 28705
subst 1163 5 1 28706 5130
subst 3608 1 5 28707 5387
refl 28589
law 28709
subst 28599 5 1 28708 28710
= 1 28608
refl 706
law 28713
subst 28712 706 506 3915 28714
subst 8968 706 28589 28711 28715
subst 28596 506 28589 28716 3915
mp 28590 28594 28717
mp 12710 3915 28718
intro 28719
gen 28720
mp 28588 3915 28721
intro 28722
dne 28723
mp 37 3915 28724
intro 28725
gen 28726
mp 724 3915 28727
intro 28728
dne 28729
intro 28730
mp 732 3915 3915
intro 28732
intro 28733
mp 734 3915 28734
intro 28735
dne 28736
mp 732 28731 28737
intro 28738
mp 265 3915 3915
intro 28740
intro 28741
mp 734 3915 28742
intro 28743
dne 28744
mp 265 28739 28745
intro 28746
mp 735 28747 3915
intro 28748
mp 725 3915 3915
intro 28750
intro 28751
mp 727 3915 28752
intro 28753
dne 28754
mp 725 28749 28755
intro 28756
mp 720 3915 3915
intro 28758
intro 28759
mp 727 3915 28760
intro 28761
dne 28762
mp 720 28757 28763
intro 28764
mp 728 28765 3915
intro 28766
intro 28767
gen 28768
gen 28769
gen 28770
gen 28771
mp 741 28586 28772
intro 28773
s 28595
+ 28775 1
= 28776 28595
imp 28777 89
all 28778
imp 28779 89
spec 196 703 3915
+ 28608 1
= 28782 28595
imp 28783 89
all 28784
imp 28785 89
= 28776 28608
imp 28787 89
all 28788
imp 28789 89
+ 21055 506
s 28791
+ 28792 1
+ 26504 142
= 28793 28794
imp 28795 89
all 28796
imp 28797 89
+ 28794 1
= 28799 5
imp 28800 89
all 28801
imp 28802 89
= 28793 5
imp 28804 89
all 28805
imp 28806 89
imp 28803 28807
imp 28798 28808
* 1660 142
+ 28810 646
s 28811
+ 28812 1
= 28813 17
imp 28814 89
all 28815
imp 28816 89
= 28813 5
imp 28818 89
all 28819
imp 28820 89
imp 123 28821
imp 28817 28822
all 28823
s 703
spec 140 28825 3915
spec 28824 706 28826
spec 28809 703 28827
+ 20600 697
+ 28829 1
= 28830 28608
imp 28831 89
all 28832
imp 28833 89
= 28776 28829
imp 28835 89
all 28836
imp 28837 89
+ 21055 907
= 28793 28839
imp 28840 89
all 28841
imp 28842 89
+ 28839 1
= 28844 5
imp 28845 89
all 28846
imp 28847 89
imp 28848 28807
imp 28843 28849
+ 702 695
spec 28824 28851 28826
spec 28850 706 28852
+ 20600 695
+ 28854 1
= 28855 28829
imp 28856 89
all 28857
imp 28858 89
= 28776 28854
imp 28860 89
all 28861
imp 28862 89
+ 21055 697
= 28793 28864
imp 28865 89
all 28866
imp 28867 89
+ 28864 1
= 28869 5
imp 28870 89
all 28871
imp 28872 89
imp 28873 28807
imp 28868 28874
+ 702 261
spec 28824 28876 28826
spec 28875 28851 28877
= 28825 28876
= 28775 1
imp 28880 28807
spec 125 28825 3915
spec 28881 28876 28882
= 1 28854
addS 702 127
law 28885
refl 28876
law 28887
subst 28884 28876 28825 28886 28888
mp 28879 28883 28889
mp 28863 28878 28890
+ 20600 1
= 28892 20600
imp 28893 89
all 28894
imp 28895 89
+ 21055 1
= 28897 21055
imp 28898 89
all 28899
imp 28900 89
+ 21055 5
= 28869 28902
imp 28903 89
all 28904
imp 28905 89
imp 18461 28906
imp 28901 28907
+ 28810 1
= 28909 28810
imp 28910 89
all 28911
imp 28912 89
+ 28810 17
+ 28914 1
+ 28810 5
= 28915 28916
imp 28917 89
all 28918
imp 28919 89
imp 123 28920
imp 28913 28921
all 28922
+ 26068 1
= 28924 127
imp 28925 89
all 28926
imp 28927 89
+ 26068 17
+ 28929 1
= 28930 150
imp 28931 89
all 28932
imp 28933 89
imp 123 28934
imp 28928 28935
all 28936
all 28937
spec 159 702 3915
spec 28938 702 28939
spec 28923 261 28940
spec 28908 695 28941
spec 107 702 3915
mp 28896 28942 28943
mp 701 28944 3915
mp 28859 28891 28945
mp 28838 28853 28946
+ 1093 1
= 28948 28608
imp 28949 89
all 28950
imp 28951 89
= 28830 1093
imp 28953 89
all 28954
imp 28955 89
= 28844 26504
imp 28957 89
all 28958
imp 28959 89
= 26505 5
imp 28961 89
all 28962
imp 28963 89
imp 28964 28848
imp 28960 28965
+ 28810 1660
+ 28967 1
= 28968 17
imp 28969 89
all 28970
imp 28971 89
= 28968 5
imp 28973 89
all 28974
imp 28975 89
imp 123 28976
imp 28972 28977
all 28978
spec 140 28851 3915
spec 28979 705 28980
spec 28966 706 28981
* 697 183
+ 28983 1
= 28984 1093
imp 28985 89
all 28986
imp 28987 89
= 28830 28983
imp 28989 89
all 28990
imp 28991 89
* 907 261
= 28844 28993
imp 28994 89
all 28995
imp 28996 89
+ 28993 1
= 28998 5
imp 28999 89
all 29000
imp 29001 89
imp 29002 28848
imp 28997 29003
* 695 6
spec 28979 29005 28980
spec 29004 705 29006
= 28851 29005
= 28829 1
imp 29009 28848
spec 125 28851 3915
spec 29010 29005 29011
= 1 28983
mulS 695 5
law 29014
refl 29005
law 29016
subst 29013 29005 28851 29015 29017
mp 29008 29012 29018
mp 28992 29007 29019
= 28998 1256
imp 29021 89
all 29022
imp 29023 89
imp 4024 29024
imp 12820 29025
= 5965 1660
imp 29027 89
all 29028
imp 29029 89
= 26513 1661
imp 29031 89
all 29032
imp 29033 89
imp 123 29034
imp 29030 29035
all 29036
= 10642 127
imp 29038 89
all 29039
imp 29040 89
* 2871 17
+ 29042 1
= 29043 163
imp 29044 89
all 29045
imp 29046 89
imp 123 29047
imp 29041 29048
all 29049
all 29050
spec 172 695 3915
spec 29051 695 29052
spec 29037 6 29053
spec 29026 1 29054
mp 12816 29055 12841
mp 201 29056 3915
mp 28988 29020 29057
mp 28956 28982 29058
= 706 706
spec 28950 17 3915
mp 29060 29061 28714
intro 29062
mp 28952 29059 29063
mp 28834 28947 29064
mp 28790 28828 29065
= 706 703
= 28608 1
imp 29068 28803
spec 125 706 3915
spec 29069 703 29070
= 1 28595
refl 703
law 29073
subst 29072 703 506 3915 29074
subst 29068 506 703 29075 3915
mp 29067 29071 29076
mp 28786 29066 29077
mp 28780 28781 29078
intro 29079
imp 219 89
spec 693 1 3915
spec 692 5 29082
mp 29081 29083 3915
mp 201 29080 29084
intro 29085
dne 29086
intro 29087
intro 29088
intro 29089
gen 29090
gen 29091
gen 29092
gen 29093
gen 29094
gen 29095
mp 716 28774 29096
intro 29097
imp 3608 89
spec 225 1 3915
spec 224 5 29100
mp 219 29101 20003
imp 2351 136
spec 125 5 3915
spec 29103 1 29104
subst 3608 1 5 3915 5387
mp 119 29105 29106
mp 123 3915 29107
intro 29108
mp 29099 29102 29109
intro 29110
gen 29111
gen 29112
mp 694 29098 29113
intro 29114
+ 5 368
= 29116 142
spec 17508 368 3915
* 5 566
+ 17 29119
= 29120 1
spec 4973 368 4974
subst 29121 369 142 28561 29122
mp 29117 29118 29123
intro 29124
mp 17510 3915 29125
intro 29126
gen 29127
mp 372 28556 29128
intro 29129
dne 29130
intro 29131
gen 29132
gen 29133
gen 29134
gen 29135
mp 691 29115 29136
intro 29137
s 18352
* 29139 1
* 27847 17
s 29141
= 29140 29142
imp 29143 89
all 29144
imp 29145 89
imp 308 29146
all 29147
imp 29148 89
all 29149
imp 219 510
imp 253 29151
all 29152
* 6 646
s 29154
* 29155 1
* 25686 17
s 29157
= 29156 29158
imp 29159 89
all 29160
imp 29161 89
imp 283 29162
all 29163
imp 29164 89
all 29165
imp 29166 89
imp 29153 29167
imp 501 29168
spec 580 17 3915
spec 29169 5 29170
mp 304 29171 3915
mp 634 29172 3915
+ 27852 127
= 5 29174
imp 29175 89
all 29176
imp 29177 89
imp 29178 89
imp 28419 29179
imp 29180 89
imp 833 27546
imp 817 29182
all 29183
all 29184
imp 29185 89
imp 29181 29186
imp 29187 89
imp 29188 89
all 29189
imp 29190 89
s 28558
* 565 506
+ 29193 17
* 29192 29194
+ 506 29195
= 29196 600
imp 29197 89
all 29198
imp 29199 89
imp 29200 89
imp 598 29201
imp 29202 89
* 27874 127
s 29204
* 27873 653
+ 29206 142
* 29205 29207
+ 653 29208
= 29209 655
imp 29210 89
all 29211
imp 29212 89
imp 29213 89
imp 652 29214
imp 29215 89
imp 662 29216
imp 645 29217
all 29218
all 29219
imp 29220 89
imp 29203 29221
imp 29222 89
s 462
* 362 142
+ 29225 5
* 29224 29226
+ 142 29227
spec 29189 29228 3915
= 25 565
imp 29230 89
all 29231
imp 29232 89
imp 136 5428
spec 190 5 3915
spec 29234 362 29235
= 143 565
imp 29237 89
all 29238
imp 29239 89
imp 13718 136
imp 18267 29241
imp 123 769
imp 1693 29243
all 29244
spec 140 5 3915
spec 29245 127 29246
spec 29242 362 29247
mp 17425 29248 3915
+ 5017 1
= 29250 565
imp 29251 89
all 29252
imp 29253 89
= 143 5017
imp 29255 89
all 29256
imp 29257 89
* 51 506
= 1708 29259
imp 29260 89
all 29261
imp 29262 89
+ 29259 1
= 29264 5
imp 29265 89
all 29266
imp 29267 89
imp 29268 13718
imp 29263 29269
imp 123 18275
imp 21604 29271
all 29272
spec 140 127 3915
spec 29273 4949 29274
spec 29270 362 29275
= 127 4949
spec 19880 4949 19881
= 1 5017
spec 56 127 3915
refl 4949
law 29281
subst 29279 4949 127 29280 29282
mp 29277 29278 29283
mp 29258 29276 29284
= 143 142
imp 29286 89
all 29287
imp 29288 89
= 29264 702
imp 29290 89
all 29291
imp 29292 89
imp 13718 29293
imp 14755 29294
+ 4938 1
= 29296 1093
imp 29297 89
all 29298
imp 29299 89
imp 123 29300
imp 12902 29301
all 29302
= 29296 163
imp 29304 89
all 29305
imp 29306 89
imp 123 29307
imp 304 29308
all 29309
all 29310
spec 172 51 3915
spec 29311 183 29312
spec 29303 127 29313
spec 29295 127 29314
mp 14751 29315 14764
spec 107 127 3915
mp 29289 29316 29317
mp 29254 29285 29318
mp 29240 29249 29319
mp 29233 29236 29320
mp 598 3915 29321
* 1 29226
+ 29323 142
* 29324 363
+ 29325 5
= 29228 29326
spec 29198 29324 3915
s 608
* 29329 29194
+ 506 29330
* 1 29194
+ 29332 506
* 29333 566
+ 29334 17
= 29331 29335
s 28420
* 27846 646
+ 29338 5
* 29337 29339
+ 646 29340
* 1 29339
+ 29342 646
* 29343 27847
+ 29344 5
= 29341 29345
all 29346
s 28443
* 27873 17
+ 29349 5
* 29348 29350
+ 17 29351
* 1 29350
+ 29353 17
* 29354 27874
+ 29355 5
= 29352 29356
all 29357
all 29358
spec 593 362 3915
spec 29359 142 29360
spec 29347 5 29361
spec 29336 1 29362
mp 29327 29328 29363
intro 29364
mp 29200 29322 29365
intro 29366
mp 29203 3915 29367
= 28498 29208
imp 29369 89
all 29370
imp 29371 89
* 27099 1
= 29373 5
imp 29374 89
all 29375
imp 29376 89
+ 824 5
= 29378 27136
imp 29379 89
all 29380
imp 29381 89
imp 29382 89
imp 27135 29383
imp 29384 89
imp 29377 29385
imp 27143 29386
+ 29338 127
* 29142 29388
= 184 27145
imp 29390 89
all 29391
imp 29392 89
+ 27150 17
= 857 29394
imp 29395 89
all 29396
imp 29397 89
imp 29398 89
imp 29393 29399
imp 29400 89
* 27145 1
= 29402 5
imp 29403 89
all 29404
imp 29405 89
+ 857 5
= 29407 29394
imp 29408 89
all 29409
imp 29410 89
imp 29411 89
imp 29393 29412
imp 29413 89
imp 29406 29414
imp 29401 29415
all 29416
= 184 27650
imp 29418 89
all 29419
imp 29420 89
+ 27655 17
= 1614 29422
imp 29423 89
all 29424
imp 29425 89
imp 29426 89
imp 29421 29427
imp 29428 89
* 27650 1
= 29430 5
imp 29431 89
all 29432
imp 29433 89
+ 1614 5
= 29435 29422
imp 29436 89
all 29437
imp 29438 89
imp 29439 89
imp 29421 29440
imp 29441 89
imp 29434 29442
imp 29429 29443
all 29444
all 29445
= 1816 600
imp 29447 89
all 29448
imp 29449 89
imp 29450 89
imp 598 29451
imp 29452 89
+ 1816 5
= 29454 600
imp 29455 89
all 29456
imp 29457 89
imp 29458 89
imp 598 29459
imp 29460 89
imp 612 29461
imp 29453 29462
all 29463
all 29464
all 29465
spec 626 646 3915
spec 29466 506 29467
spec 29446 5 29468
spec 29417 1 29469
spec 29387 29389 29470
mp 662 29471 3915
= 28498 29205
imp 29473 89
all 29474
imp 29475 89
* 907 653
s 29477
* 29478 142
s 29479
= 29373 29480
imp 29481 89
all 29482
imp 29483 89
* 29480 5
= 29373 29485
imp 29486 89
all 29487
imp 29488 89
imp 29484 29489
= 29402 17
imp 29491 89
all 29492
imp 29493 89
= 29402 69
imp 29495 89
all 29496
imp 29497 89
imp 29494 29498
all 29499
spec 431 29139 3915
spec 29500 29142 29501
spec 29490 29388 29502
* 6 653
s 29504
* 29505 1
= 29506 29480
imp 29507 89
all 29508
imp 29509 89
imp 4048 29510
spec 29511 5 3915
mp 645 29512 3915
mp 29476 29503 29513
mp 29372 29472 29514
intro 29515
intro 29516
gen 29517
gen 29518
mp 29220 29368 29519
intro 29520
mp 29223 29229 29521
intro 29522
mp 29191 3915 29523
intro 29524
gen 29525
mp 29150 29173 29526
intro 29527
dne 29528
intro 29529
intro 29530
intro 29531
gen 29532
gen 29533
gen 29534
gen 29535
mp 686 29138 29536
intro 29537
mp 598 3915 3915
intro 29539
intro 29540
mp 606 3915 29541
intro 29542
dne 29543
mp 598 3915 29544
mp 604 3915 3915
intro 29546
intro 29547
mp 606 3915 29548
intro 29549
dne 29550
= 10482 29174
imp 29552 89
all 29553
imp 29554 89
= 28420 17
imp 29556 89
all 29557
+ 27879 142
= 10484 29559
imp 29560 89
all 29561
imp 29562 89
* 8 27847
+ 29564 127
= 10482 29565
spec 29561 8 3915
* 18 27874
+ 29568 142
= 3397 29569
* 5 27847
+ 29571 127
refl 646
law 29573
subst 2547 646 29572 3915 29574
* 17 27874
+ 29576 142
+ 29577 1
= 29578 29569
* 27874 5
= 1 29580
refl 28420
law 29582
subst 29581 28420 17 3915 29583
subst 1283 17 28420 29584 4818
+ 29577 29580
= 29586 1
* 1 17135
* 5 17135
+ 953 127
+ 29589 29590
+ 5 29591
+ 12306 29592
+ 29588 29593
+ 1 29594
= 1 29569
= 29569 1
+ 29589 953
+ 5 29598
+ 12306 29599
+ 29588 29600
+ 1 29601
+ 29602 127
* 5 13437
* 17 13437
+ 29605 10189
+ 17 29606
+ 1395 29607
+ 29604 29608
+ 5 29609
+ 29610 142
= 29611 1
+ 29601 127
+ 1 29613
+ 29609 142
+ 5 29615
= 29616 8
= 29615 1
+ 29600 127
+ 29588 29619
+ 29608 142
+ 29604 29621
+ 29604 1
= 29622 29623
= 29621 1
+ 29599 127
+ 12306 29626
+ 29607 142
+ 1395 29628
+ 1395 1
= 29629 29630
= 29628 1
+ 29598 127
+ 5 29633
+ 29606 142
+ 17 29635
= 29636 25
+ 29606 1
+ 10189 1
+ 29605 29639
= 29638 29640
* 127 13443
+ 29642 5
+ 29643 1
+ 29642 8
= 29644 29645
all 29646
spec 23 29589 3915
spec 29647 953 29648
spec 29641 127 29649
refl 29634
law 29651
subst 29637 29633 29591 29650 29652
+ 29607 1
+ 17 29638
= 29654 29655
spec 8249 29598 8250
spec 29656 127 29657
subst 29632 29634 29592 29653 29658
refl 29627
law 29660
subst 29631 29626 29592 29659 29661
+ 29608 1
+ 1395 29654
= 29663 29664
+ 19057 5
+ 29666 1
+ 19057 8
= 29667 29668
all 29669
spec 23 12306 3915
spec 29670 29599 29671
spec 29665 127 29672
subst 29625 29627 29593 29662 29673
refl 29620
law 29675
subst 29624 29619 29593 29674 29676
+ 29609 1
+ 29604 29663
= 29678 29679
* 17 13443
+ 29681 5
+ 29682 1
+ 29681 8
= 29683 29684
all 29685
spec 23 29588 3915
spec 29686 29600 29687
spec 29680 127 29688
subst 29618 29620 29594 29677 29689
refl 29614
law 29691
subst 29617 29613 29594 29690 29692
+ 29610 1
+ 5 29678
= 29694 29695
spec 22 29601 8185
spec 29696 127 29697
subst 29612 29614 29595 29693 29698
= 29569 9669
= 29568 1
+ 17135 506
+ 51 29702
* 13 29703
+ 13437 646
+ 51 29705
* 4826 29706
= 29707 1
+ 29588 12306
+ 1 29709
+ 29710 29599
+ 29604 1395
+ 5 29712
+ 29713 29607
= 29714 1
+ 29709 29599
+ 1 29716
+ 29712 29607
+ 5 29718
= 29719 8
+ 29712 1
+ 29604 29630
= 29721 29722
spec 29686 12306 29687
spec 29723 29599 29724
refl 29717
law 29726
subst 29720 29716 29601 29725 29727
+ 29713 1
+ 5 29721
= 29729 29730
spec 22 29709 8185
spec 29731 29599 29732
subst 29715 29717 29602 29728 29733
* 1 29703
* 5 29703
+ 29735 29736
* 5 29706
* 17 29706
+ 29738 29739
= 29740 1
+ 29710 29736
+ 29713 29739
= 29743 29729
= 29739 1
* 5 51
* 5 29702
+ 29746 29747
* 17 29705
+ 10260 29749
= 29750 1
+ 5 29747
+ 17 29749
= 29753 25
+ 13437 1
* 17 29755
+ 29605 70
= 29756 29757
* 127 8
+ 163 420
= 29759 29760
all 29761
spec 74 5 3915
spec 29762 17135 29763
spec 29758 506 29764
refl 29752
law 29766
subst 29754 29747 29598 29765 29767
+ 1 29749
= 29750 29769
refl 29748
law 29771
subst 29770 29746 5 23377 29772
subst 29751 29752 29599 29768 29773
* 17 249
+ 10260 70
= 29775 29776
spec 29762 51 29763
spec 29777 29702 29778
subst 29745 29748 29599 29774 29779
refl 29742
law 29781
subst 29744 29736 29599 29780 29782
+ 1 29739
= 29740 29784
= 29738 1
* 1 29702
+ 52 29787
* 5 29705
+ 29746 29789
= 29790 1
+ 1 29787
+ 5 29789
= 29793 8
* 5 29755
+ 29604 59
= 29795 29796
spec 74 1 3915
spec 73 17135 29798
spec 29797 506 29799
refl 29792
law 29801
subst 29794 29787 29709 29800 29802
+ 1 29789
= 29790 29804
spec 53 1 3915
refl 29788
law 29807
subst 29805 52 1 29806 29808
subst 29791 29792 29710 29803 29809
* 5 249
+ 29746 59
= 29811 29812
spec 73 51 29798
spec 29813 29702 29814
subst 29786 29788 29710 29810 29815
refl 29737
law 29817
subst 29785 29735 29710 29816 29818
subst 29741 29742 29711 29783 29819
* 4826 1
+ 59 70
= 29821 29822
spec 80 1 3915
spec 79 5 29824
spec 29823 29703 29825
subst 29708 29737 29711 29820 29826
subst 29708 29711 29602 29734 29827
* 13 27847
* 4826 27874
= 29830 29821
= 27874 1
+ 29702 51
+ 29705 51
= 29834 1
+ 17135 8152
+ 13437 249
+ 51 29755
= 29837 29838
+ 13443 8
+ 5 13455
= 29840 29841
all 29842
spec 34 17135 3915
spec 29843 51 29844
spec 29839 506 29845
+ 17135 8194
+ 13437 8198
= 29848 29755
refl 29847
law 29850
subst 29849 8194 8152 8197 29851
+ 29705 1
+ 13437 1808
= 29853 29854
+ 13443 5
+ 29856 1
= 29857 29840
all 29858
spec 23 17135 3915
spec 29859 506 29860
spec 29855 51 29861
subst 29835 29847 29836 29852 29862
subst 29835 29836 29703 29846 29863
s 29702
= 1 29834
+ 29702 0
s 29867
+ 29705 0
s 29869
= 29870 208
add0 29702
law 29872
refl 29868
law 29874
subst 29871 29867 29702 29873 29875
addS 29702 0
law 29877
subst 29835 29868 29865 29876 29878
refl 29833
law 29880
subst 29866 29833 29865 29879 29881
= 27874 208
= 27873 1
* 9609 506
* 8152 646
= 29886 1
+ 506 17135
spec 8195 17135 8196
+ 29259 17135
+ 10288 13437
+ 1 13437
= 29891 29892
spec 56 506 3915
refl 29890
law 29895
subst 29893 29259 506 29894 29896
* 8152 1
+ 55 1647
= 29898 29899
spec 5240 142 5241
spec 29900 506 29901
subst 29887 29890 29888 29897 29902
subst 29887 29888 29702 29889 29903
= 27873 11301
refl 27846
law 29906
subst 29905 695 9609 13553 29907
subst 29884 29885 29702 29904 29908
refl 27847
law 29910
subst 29883 27846 29702 29909 29911
subst 29832 29865 29833 29882 29912
subst 29832 29833 29703 29864 29913
refl 29829
law 29915
subst 29831 27847 29703 29914 29916
= 29568 27879
refl 29564
law 29919
subst 29918 8 13 8222 29920
subst 29701 29829 29704 29917 29921
subst 29701 29704 29602 29828 29922
refl 29565
law 29924
subst 29700 29564 29602 29923 29925
subst 29597 29603 29595 29699 29926
subst 29596 29565 29595 29927 29925
+ 29592 29710
+ 10189 142
+ 29605 29930
+ 17 29931
+ 29932 29713
= 29933 1
+ 12306 29591
+ 29588 29935
+ 1 29936
+ 5 29937
+ 1395 29931
+ 29604 29939
+ 5 29940
+ 17 29941
= 29942 1
+ 5 29936
+ 1 29944
+ 17 29940
+ 5 29946
= 29947 8
= 29946 1
+ 5 29935
+ 29588 29950
+ 17 29939
+ 29604 29952
= 29953 29623
+ 17 29630
+ 1395 25
= 29955 29956
spec 8176 12306 8177
spec 29957 29591 29958
refl 29951
law 29960
subst 29954 29950 29593 29959 29961
+ 17 29623
+ 29604 25
= 29963 29964
spec 8176 29588 8177
spec 29965 29935 29966
subst 29949 29951 29594 29962 29967
refl 29945
law 29969
subst 29948 29944 29594 29968 29970
spec 32 29936 8269
subst 29943 29945 29595 29971 29972
+ 29591 29710
+ 5 29974
+ 29931 29713
+ 17 29976
= 29977 25
= 29976 1
+ 12306 29590
+ 29588 29980
+ 1 29981
+ 29589 29982
+ 1395 29930
+ 29604 29984
+ 5 29985
+ 29605 29986
= 29987 1
+ 29589 29981
+ 1 29989
+ 29605 29985
+ 5 29991
= 29992 8
= 29991 1
+ 29589 29980
+ 29588 29995
+ 29605 29984
+ 29604 29997
= 29998 29623
+ 29605 29630
+ 29605 1
+ 1395 30001
= 30000 30002
+ 29642 1
+ 5 30004
= 29645 30005
all 30006
spec 34 29589 3915
spec 30007 12306 30008
spec 30003 29590 30009
refl 29996
law 30011
subst 29999 29995 29935 30010 30012
+ 29605 29623
+ 29604 30001
= 30014 30015
spec 30007 29588 30008
spec 30016 29980 30017
subst 29994 29996 29936 30013 30018
refl 29990
law 30020
subst 29993 29989 29936 30019 30021
+ 29605 8
+ 5 30001
= 30023 30024
spec 30007 1 30008
spec 30025 29981 30026
subst 29988 29990 29937 30022 30027
+ 29590 29710
+ 29589 30029
+ 29930 29713
+ 29605 30031
= 30032 30001
= 30031 1
+ 12306 127
+ 29588 30035
+ 1 30036
+ 953 30037
+ 1395 142
+ 29604 30039
+ 5 30040
+ 10189 30041
= 30042 1
+ 953 30036
+ 1 30044
+ 10189 30040
+ 5 30046
= 30047 8
= 30046 1
+ 953 30035
+ 29588 30050
+ 10189 30039
+ 29604 30052
= 30053 29623
+ 10189 29630
+ 1395 29639
= 30055 30056
+ 10204 8
+ 5 10408
= 30058 30059
all 30060
spec 34 953 3915
spec 30061 12306 30062
spec 30057 127 30063
refl 30051
law 30065
subst 30054 30050 29980 30064 30066
+ 10189 29623
+ 29604 29639
= 30068 30069
spec 30061 29588 30062
spec 30070 30035 30071
subst 30049 30051 29981 30067 30072
refl 30045
law 30074
subst 30048 30044 29981 30073 30075
+ 10189 8
+ 5 29639
= 30077 30078
spec 30061 1 30062
spec 30079 30036 30080
subst 30043 30045 29982 30076 30081
+ 127 29710
+ 953 30083
+ 142 29713
+ 10189 30085
= 30086 29639
= 30085 1
+ 127 29709
+ 1 30089
+ 142 29712
+ 5 30091
= 30092 8
= 30091 1
+ 127 12306
+ 29588 30095
+ 142 1395
+ 29604 30097
= 30098 29623
spec 9670 12306 9671
refl 30096
law 30101
subst 30099 30095 30035 30100 30102
+ 142 29623
+ 29604 143
= 30104 30105
spec 9616 29588 9617
spec 30106 12306 30107
subst 30094 30096 30036 30103 30108
refl 30090
law 30110
subst 30093 30089 30036 30109 30111
spec 9616 1 9617
spec 10395 29709 30113
subst 30088 30090 30037 30112 30114
refl 30084
law 30116
subst 30087 30083 30037 30115 30117
+ 29930 1
+ 10189 143
= 30119 30120
+ 10204 5
+ 30122 1
= 30123 30058
all 30124
spec 23 953 3915
spec 30125 127 30126
spec 30121 29710 30127
subst 30034 30084 30038 30118 30128
subst 30034 30038 29982 30082 30129
refl 30030
law 30131
subst 30033 30029 29982 30130 30132
+ 29931 1
+ 29605 30119
= 30134 30135
spec 29647 29590 29648
spec 30136 29710 30137
subst 29979 30030 29983 30133 30138
subst 29979 29983 29937 30028 30139
refl 29975
law 30141
subst 29978 29974 29937 30140 30142
+ 29932 1
+ 17 30134
= 30144 30145
spec 8249 29591 8250
spec 30146 29710 30147
subst 29934 29975 29938 30143 30148
subst 29934 29938 29595 29973 30149
+ 29592 28420
+ 29932 29580
= 30152 30144
= 29580 1
* 29703 1
* 29706 5
= 30156 1
* 29702 1
+ 55 30158
* 29705 5
+ 343 30160
= 30161 1
+ 1 30158
+ 5 30160
= 30164 8
= 30160 1
+ 22917 1647
* 13437 5
+ 30168 17207
= 30169 1
+ 29588 1647
+ 29604 17207
= 30172 29623
= 1859 11301
spec 66 506 3915
spec 30174 1 30175
refl 30171
law 30177
subst 30173 1647 12306 30176 30178
= 30169 20023
= 30168 1
* 142 12306
* 506 1395
= 30183 1
* 3261 506
* 953 1
* 5 1647
= 30186 30187
spec 85 142 12032
spec 30188 506 30189
* 1132 506
* 2241 646
= 30192 11301
spec 22887 1 22888
refl 30191
law 30195
subst 30193 1132 3261 30194 30196
= 1 30192
spec 24335 1 24336
spec 16436 506 30199
subst 30198 30191 30182 30200 30196
subst 30184 30191 30185 30197 30201
subst 30184 30185 29588 30190 30202
* 506 17207
= 30204 1647
refl 22918
law 30206
subst 30205 1647 12306 30176 30207
* 13437 1
* 506 1859
= 30209 30210
spec 24335 506 24336
spec 30211 1 30212
subst 30181 22918 30182 30208 30213
subst 30181 30182 29588 30203 30214
refl 30167
law 30216
subst 30180 22917 29588 30215 30217
subst 30170 30171 29709 30179 30218
* 29705 1
+ 30209 1859
= 30220 30221
* 29856 1
* 13443 1
+ 30224 59
= 30223 30225
all 30226
spec 80 17135 3915
spec 30227 506 30228
spec 30222 1 30229
subst 30166 30167 29709 30219 30230
refl 30163
law 30232
subst 30165 30158 29709 30231 30233
+ 1 30160
= 30161 30235
refl 30159
law 30237
subst 30236 55 1 10936 30238
subst 30162 30163 29710 30234 30239
* 29706 1
+ 55 30220
= 30241 30242
spec 5240 29702 5241
spec 30243 1 30244
subst 30157 30159 29710 30240 30245
= 29580 64
subst 30247 27847 29703 29914 29583
subst 30154 30155 29710 30246 30248
refl 30151
law 30250
subst 30153 28420 29710 30249 30251
+ 1 29580
= 29586 30253
= 29577 1
= 29577 9669
= 29576 1
= 29576 70
refl 29571
law 30259
subst 30258 27847 29703 29914 30260
subst 30257 29736 29599 29780 30261
refl 29572
law 30263
subst 30256 29571 29599 30262 30264
subst 30255 29626 29592 29659 30265
+ 29572 28420
refl 30267
law 30268
subst 30254 29572 29592 30266 30269
subst 29587 30151 29929 30252 30270
subst 29587 29929 29595 30150 30271
subst 29587 29595 29565 29928 30272
subst 29579 28420 17 29585 30273
subst 29570 29572 646 29575 30274
mp 29566 29567 30275
intro 30276
mp 29563 3915 30277
intro 30278
gen 30279
mp 29558 3915 30280
intro 30281
dne 30282
mp 29555 3915 30283
intro 30284
gen 30285
mp 603 29551 30286
intro 30287
dne 30288
mp 617 29545 30289
intro 30290
intro 30291
intro 30292
gen 30293
gen 30294
gen 30295
gen 30296
gen 30297
mp 627 29538 30298
intro 30299
* 800 2337
+ 127 30301
= 30302 1
* 127 127
* 17 30304
* 1 30305
+ 17 2464
+ 5 30307
+ 30306 30308
+ 16387 30309
+ 12026 30310
+ 64 30311
* 5 2337
+ 30313 127
* 30314 695
+ 30315 17
= 1 30316
= 30316 1
+ 30306 30307
+ 16387 30319
+ 12026 30320
+ 64 30321
+ 30322 5
* 5 2459
* 142 142
* 127 30325
* 5 30326
+ 127 10937
+ 30327 30328
+ 16389 30329
+ 30324 30330
+ 12015 30331
+ 30332 17
= 30333 1
+ 30321 5
+ 64 30335
+ 30331 17
+ 12015 30337
+ 12015 1
= 30338 30339
= 30337 1
+ 30320 5
+ 12026 30342
+ 30330 17
+ 30324 30344
+ 30324 1
= 30345 30346
= 30344 1
+ 30319 5
+ 16387 30349
+ 30329 17
+ 16389 30351
+ 16389 1
= 30352 30353
= 30351 1
+ 30307 5
+ 30306 30356
+ 30328 17
+ 30327 30358
+ 30327 1
= 30359 30360
= 30358 1
+ 5 2464
+ 17 30363
+ 127 25
+ 17 128
= 30365 30366
spec 10396 5 10397
spec 30367 2464 30368
+ 2464 5
+ 17 30370
+ 10937 17
+ 127 30372
= 30373 128
+ 10937 1
+ 1 10937
= 30375 30376
spec 15 2464 3915
spec 30377 5 30378
refl 30371
law 30380
subst 30374 30370 30363 30379 30381
+ 30328 1
+ 127 30375
= 30383 30384
spec 10446 2464 10447
spec 30385 5 30386
subst 30362 30371 30364 30382 30387
subst 30362 30364 30308 30369 30388
refl 30357
law 30390
subst 30361 30356 30308 30389 30391
+ 30329 1
+ 30327 30383
= 30393 30394
* 506 506
* 142 30396
* 17 30397
+ 30398 5
+ 30399 1
+ 30398 8
= 30400 30401
all 30402
spec 23 30306 3915
spec 30403 30307 30404
spec 30395 5 30405
subst 30355 30357 30309 30392 30406
refl 30350
law 30408
subst 30354 30349 30309 30407 30409
+ 30330 1
+ 16389 30393
= 30411 30412
* 17 17135
+ 30414 5
+ 30415 1
+ 30414 8
= 30416 30417
all 30418
spec 23 16387 3915
spec 30419 30319 30420
spec 30413 5 30421
subst 30348 30350 30310 30410 30422
refl 30343
law 30424
subst 30347 30342 30310 30423 30425
+ 30331 1
+ 30324 30411
= 30427 30428
* 17 1034
+ 30430 5
+ 30431 1
+ 30430 8
= 30432 30433
all 30434
spec 23 12026 3915
spec 30435 30320 30436
spec 30429 5 30437
subst 30341 30343 30311 30426 30438
refl 30336
law 30440
subst 30340 30335 30311 30439 30441
+ 30332 1
+ 12015 30427
= 30443 30444
+ 30370 1
+ 2464 8
= 30446 30447
all 30448
spec 23 64 3915
spec 30449 30321 30450
spec 30445 5 30451
subst 30334 30336 30312 30442 30452
= 30316 42
= 30315 1
+ 16387 17
+ 64 30456
* 30457 9647
+ 16389 127
+ 12015 30459
* 30460 9609
= 30461 1
+ 64 12026
+ 30463 30320
+ 12015 30324
+ 30465 1
+ 12015 30346
= 30466 30467
spec 30449 12026 30450
spec 30468 30320 30469
* 64 9647
* 30456 9647
+ 30471 30472
* 12015 9609
* 30459 9609
+ 30474 30475
= 30476 1
+ 30463 30472
+ 30465 30475
= 30479 30466
= 30475 1
+ 16387 30306
+ 30482 30307
+ 16389 30327
+ 30484 1
+ 16389 30360
= 30485 30486
spec 30419 30306 30420
spec 30487 30307 30488
* 16387 9647
* 17 9647
+ 30490 30491
* 16389 9609
* 127 9609
+ 30493 30494
= 30495 1
+ 30482 30491
+ 30484 30494
= 30498 30485
= 30494 1
+ 10260 2464
+ 10262 10937
= 30502 30376
refl 30501
law 30504
subst 30503 10260 17 10266 30505
spec 10272 127 10278
subst 30500 30501 30307 30506 30507
refl 30497
law 30509
subst 30499 30491 30307 30508 30510
+ 1 30494
= 30495 30512
= 30493 1
* 16387 51
* 16387 127
+ 30515 30516
* 16389 51
* 16389 142
+ 30518 30519
= 30520 1
+ 16387 30516
+ 16389 30519
= 30523 30353
= 30519 1
* 2464 127
* 1 30526
* 10937 142
* 5 30528
= 30529 59
spec 17381 127 17382
refl 30527
law 30532
subst 30530 30526 30305 30531 30533
* 16389 1
* 5 17379
= 30535 30536
spec 85 2464 12032
spec 30537 127 30538
subst 30525 30527 30306 30534 30539
refl 30522
law 30541
subst 30524 30516 30306 30540 30542
+ 1 30519
= 30520 30544
spec 53 16387 3915
refl 30517
law 30547
subst 30545 30515 16387 30546 30548
subst 30521 30522 30482 30543 30549
* 16389 249
+ 30518 30535
= 30551 30552
* 30414 8
* 30414 5
* 30414 1
+ 30555 30556
= 30554 30557
all 30558
spec 74 16387 3915
spec 30559 51 30560
spec 30553 127 30561
subst 30514 30517 30482 30550 30562
refl 30492
law 30564
subst 30513 30490 30482 30563 30565
subst 30496 30497 30483 30511 30566
* 30459 1
+ 30535 420
= 30568 30569
* 30415 1
+ 30556 59
= 30571 30572
all 30573
spec 80 16387 3915
spec 30574 17 30575
spec 30570 9647 30576
subst 30481 30492 30483 30567 30577
subst 30481 30483 30320 30489 30578
refl 30478
law 30580
subst 30480 30472 30320 30579 30581
+ 1 30475
= 30476 30583
= 30474 1
* 64 51
+ 30586 11875
* 12015 51
+ 30588 12016
= 30589 1
+ 64 11875
+ 12015 12016
= 30592 30339
refl 30591
law 30594
subst 30593 11875 12026 12034 30595
+ 1 12016
= 30589 30597
spec 53 64 3915
refl 30587
law 30600
subst 30598 30586 64 30599 30601
subst 30590 30591 30463 30596 30602
* 12015 249
+ 30588 12029
= 30604 30605
* 2464 8
* 2464 5
+ 30608 17347
= 30607 30609
all 30610
spec 74 64 3915
spec 30611 51 30612
spec 30606 127 30613
subst 30585 30587 30463 30603 30614
refl 30473
law 30616
subst 30584 30471 30463 30615 30617
subst 30477 30478 30464 30582 30618
* 30460 1
+ 12029 30568
= 30620 30621
* 30370 1
+ 17347 59
= 30623 30624
all 30625
spec 80 64 3915
spec 30626 30456 30627
spec 30622 9647 30628
subst 30462 30473 30464 30619 30629
subst 30462 30464 30322 30470 30630
* 30457 261
* 30460 695
= 30633 30620
refl 30632
law 30635
subst 30634 261 9647 26480 30636
* 1 695
= 30315 30638
= 30314 1
+ 64 16387
+ 30641 17
+ 12015 16389
+ 30643 1
+ 12015 30353
= 30644 30645
spec 30449 16387 30450
spec 30646 17 30647
= 30314 3397
= 30313 1
* 1 30363
* 5 25
+ 12015 59
= 30652 30653
spec 73 5 29798
spec 30654 2464 30655
= 30313 59
= 2337 1
= 2337 42
refl 583
law 30660
subst 30659 309 2464 12534 30661
subst 30658 30370 30363 30379 30662
refl 586
law 30664
subst 30657 583 30363 30663 30665
subst 30650 30651 30641 30656 30666
refl 587
law 30668
subst 30649 586 30641 30667 30669
subst 30640 30642 30457 30648 30670
refl 588
law 30672
subst 30639 587 30457 30671 30673
subst 30455 30632 30458 30637 30674
subst 30455 30458 30322 30631 30675
refl 589
law 30677
subst 30454 588 30322 30676 30678
subst 30318 30323 30312 30453 30679
subst 30317 589 30312 30680 30678
+ 30306 30363
+ 16387 30682
+ 12026 30683
+ 64 30684
+ 17 30685
+ 17 10937
+ 30327 30687
+ 16389 30688
+ 30324 30689
+ 12015 30690
+ 127 30691
= 30692 1
+ 17 30684
+ 64 30694
+ 127 30690
+ 12015 30696
= 30697 30339
= 30696 1
+ 17 30683
+ 12026 30700
+ 127 30689
+ 30324 30702
= 30703 30346
= 30702 1
+ 17 30682
+ 16387 30706
+ 127 30688
+ 16389 30708
= 30709 30353
= 30708 1
+ 30306 30364
+ 127 30687
+ 30327 30713
= 30714 30360
refl 30712
law 30716
subst 30715 30364 30308 30369 30717
+ 127 30360
+ 30327 128
= 30719 30720
spec 10396 30306 10397
spec 30721 30363 30722
subst 30711 30712 30309 30718 30723
refl 30707
law 30725
subst 30710 30706 30309 30724 30726
+ 127 30353
+ 16389 128
= 30728 30729
spec 10396 16387 10397
spec 30730 30682 30731
subst 30705 30707 30310 30727 30732
refl 30701
law 30734
subst 30704 30700 30310 30733 30735
+ 127 30346
+ 30324 128
= 30737 30738
spec 10396 12026 10397
spec 30739 30683 30740
subst 30699 30701 30311 30736 30741
refl 30695
law 30743
subst 30698 30694 30311 30742 30744
+ 127 30339
+ 12015 128
= 30746 30747
spec 10396 64 10397
spec 30748 30684 30749
subst 30693 30695 30312 30745 30750
= 30302 128
= 30301 1
+ 1 1465
+ 51 30754
* 30755 30363
+ 5 12019
+ 51 30757
* 30758 30687
= 30759 1
+ 12026 30482
+ 64 30761
+ 30363 30762
+ 30324 30484
+ 12015 30764
+ 30687 30765
= 30766 1
+ 30306 2464
+ 16387 30768
+ 12026 30769
+ 64 30770
+ 5 30771
+ 30327 10937
+ 16389 30773
+ 30324 30774
+ 12015 30775
+ 17 30776
= 30777 1
+ 5 30770
+ 64 30779
+ 17 30775
+ 12015 30781
= 30782 30339
= 30781 1
+ 5 30769
+ 12026 30785
+ 17 30774
+ 30324 30787
= 30788 30346
= 30787 1
+ 5 30768
+ 16387 30791
+ 17 30773
+ 16389 30793
= 30794 30353
+ 17 30360
+ 30327 25
= 30796 30797
spec 8176 30306 8177
spec 30798 2464 30799
refl 30792
law 30801
subst 30795 30791 30682 30800 30802
+ 17 30353
+ 16389 25
= 30804 30805
spec 8176 16387 8177
spec 30806 30768 30807
subst 30790 30792 30683 30803 30808
refl 30786
law 30810
subst 30789 30785 30683 30809 30811
+ 17 30346
+ 30324 25
= 30813 30814
spec 8176 12026 8177
spec 30815 30769 30816
subst 30784 30786 30684 30812 30817
refl 30780
law 30819
subst 30783 30779 30684 30818 30820
+ 17 30339
+ 12015 25
= 30822 30823
spec 8176 64 8177
spec 30824 30770 30825
subst 30778 30780 30685 30821 30826
+ 2464 30762
+ 5 30828
+ 10937 30765
+ 17 30830
= 30831 25
= 30830 1
+ 2464 30761
+ 64 30834
+ 10937 30764
+ 12015 30836
= 30837 30339
= 30836 1
+ 2464 30482
+ 12026 30840
+ 10937 30484
+ 30324 30842
= 30843 30346
= 30842 1
+ 2464 30306
+ 16387 30846
+ 10937 30327
+ 16389 30848
= 30849 30353
spec 30377 30306 30378
refl 30847
law 30852
subst 30850 30846 30768 30851 30853
+ 10937 30353
+ 16389 30375
= 30855 30856
+ 17135 8
+ 17135 1
+ 5 30859
= 30858 30860
all 30861
spec 34 2464 3915
spec 30862 16387 30863
spec 30857 30306 30864
subst 30845 30847 30769 30854 30865
refl 30841
law 30867
subst 30844 30840 30769 30866 30868
+ 10937 30346
+ 30324 30375
= 30870 30871
spec 30862 12026 30863
spec 30872 30482 30873
subst 30839 30841 30770 30869 30874
refl 30835
law 30876
subst 30838 30834 30770 30875 30877
+ 10937 30339
+ 12015 30375
= 30879 30880
spec 30862 64 30863
spec 30881 30761 30882
subst 30833 30835 30771 30878 30883
refl 30829
law 30885
subst 30832 30828 30771 30884 30886
+ 30687 1
+ 17 30375
= 30888 30889
spec 8249 2464 8250
spec 30890 30762 30891
subst 30767 30829 30772 30887 30892
subst 30767 30772 30685 30827 30893
* 51 30363
* 30754 30363
+ 30895 30896
* 51 30687
* 30757 30687
+ 30898 30899
= 30900 1
+ 30363 30896
+ 30687 30899
= 30903 30888
= 30899 1
+ 12026 30306
+ 30641 30906
+ 30324 30327
+ 30643 30908
= 30909 1
+ 16387 30906
+ 64 30911
+ 16389 30908
+ 12015 30913
= 30914 30339
+ 16389 30346
+ 30324 30353
= 30916 30917
+ 30414 1
+ 5 30919
= 30417 30920
all 30921
spec 34 16387 3915
spec 30922 12026 30923
spec 30918 30306 30924
refl 30912
law 30926
subst 30915 30911 30761 30925 30927
spec 30646 30906 30647
subst 30910 30912 30762 30928 30929
* 1465 30363
+ 30651 30931
* 5 30687
* 12019 30687
+ 30933 30934
= 30935 1
+ 30641 30931
+ 30643 30934
= 30938 30644
= 30934 1
* 1465 5
* 1465 2464
+ 30941 30942
* 12019 17
* 12019 10937
+ 30944 30945
= 30946 1
+ 12026 30942
+ 30324 30945
= 30949 30346
= 30945 1
* 127 2464
* 1 30952
* 142 10937
* 5 30954
= 30955 59
= 30954 1
* 309 127
* 2336 142
= 30959 3261
refl 30958
law 30961
subst 30960 309 2464 12534 30962
= 1 30959
* 142 420
= 17328 30965
spec 16437 17 16438
spec 30966 127 30967
subst 30964 30958 30952 30968 30962
subst 30957 30958 30526 30963 30969
subst 30957 30526 30305 30531 30970
refl 30953
law 30972
subst 30956 30952 30305 30971 30973
spec 16420 2464 16421
subst 30951 30953 30306 30974 30975
refl 30948
law 30977
subst 30950 30942 30306 30976 30978
+ 1 30945
= 30946 30980
= 30944 1
* 5 161
= 30983 59
refl 15430
law 30985
subst 30984 163 12025 22899 30986
spec 16420 5 16421
subst 30982 15430 12026 30987 30988
refl 30943
law 30990
subst 30981 30941 12026 30989 30991
subst 30947 30948 30906 30979 30992
* 12019 25
+ 30944 16418
= 30994 30995
* 2454 8
* 2454 5
* 2454 1
+ 30998 30999
= 30997 31000
all 31001
spec 74 1465 3915
spec 31002 5 31003
spec 30996 2464 31004
subst 30940 30943 30906 30993 31005
refl 30937
law 31007
subst 30939 30931 30906 31006 31008
+ 1 30934
= 30935 31010
refl 30932
law 31012
subst 31011 30651 30641 30656 31013
subst 30936 30937 30907 31009 31014
* 30757 1
+ 59 16418
= 31016 31017
spec 79 1465 29824
spec 31018 30363 31019
subst 30905 30932 30907 31015 31020
subst 30905 30907 30762 30930 31021
refl 30902
law 31023
subst 30904 30896 30762 31022 31024
+ 1 30899
= 30900 31026
= 30898 1
* 51 2464
+ 343 31029
* 51 10937
+ 4938 31031
= 31032 1
+ 5 31029
+ 17 31031
= 31035 25
spec 56 2464 3915
refl 31034
law 31038
subst 31036 31029 2464 31037 31039
+ 1 31031
= 31032 31041
refl 31030
law 31043
subst 31042 343 5 4996 31044
subst 31033 31034 30363 31040 31045
* 51 25
+ 4938 55
= 31047 31048
spec 10313 5 10314
spec 31049 2464 31050
subst 31028 31030 30363 31046 31051
refl 30897
law 31053
subst 31027 30895 30363 31052 31054
subst 30901 30902 30763 31025 31055
* 30758 1
+ 55 31016
= 31057 31058
spec 5240 30754 5241
spec 31059 30363 31060
subst 30760 30897 30763 31056 31061
subst 30760 30763 30685 30894 31062
* 30755 583
* 30758 2337
= 31065 31057
refl 31064
law 31067
subst 31066 583 30363 30663 31068
* 1 2337
= 30301 31070
= 800 1
+ 30754 51
+ 30757 51
= 31074 1
+ 51 1465
+ 1 31076
spec 8161 1465 8163
+ 1465 51
+ 1 31079
+ 12019 51
+ 5 31081
= 31082 8
+ 12019 1
+ 1 12019
= 31084 31085
spec 15 1465 3915
spec 31086 51 31087
refl 31080
law 31089
subst 31083 31079 31076 31088 31090
+ 30757 1
+ 5 31084
= 31092 31093
spec 22 1465 8185
spec 31094 51 31095
subst 31075 31080 31077 31091 31096
subst 31075 31077 30755 31078 31097
s 30754
= 1 31074
+ 30754 0
s 31101
+ 30757 0
s 31103
= 31104 208
add0 30754
law 31106
refl 31102
law 31108
subst 31105 31101 30754 31107 31109
addS 30754 0
law 31111
subst 31075 31102 31099 31110 31112
refl 31073
law 31114
subst 31100 31073 31099 31113 31115
= 800 208
= 702 1
* 9609 5
= 31119 1
+ 343 2273
= 31121 1
+ 1 420
+ 5 2273
= 31124 8
refl 31123
law 31126
subst 31125 420 1465 16426 31127
+ 1 2273
= 31121 31129
refl 10323
law 31131
subst 31130 55 1 10936 31132
subst 31122 31123 30754 31128 31133
spec 26462 1 26463
subst 31120 10323 30754 31134 31135
= 702 64
refl 266
law 31138
subst 31137 261 9647 26480 31139
subst 31118 10322 30754 31136 31140
refl 582
law 31142
subst 31117 266 30754 31141 31143
subst 31072 31099 31073 31116 31144
subst 31072 31073 30755 31098 31145
refl 584
law 31147
subst 31071 582 30755 31146 31148
subst 30753 31064 30756 31069 31149
subst 30753 30756 30685 31063 31150
refl 585
law 31152
subst 30752 584 30685 31151 31153
subst 30303 30686 30312 30751 31154
subst 30303 30312 589 30681 31155
gen 31156
gen 31157
gen 31158
gen 31159
mp 594 30300 31160
intro 31161
imp 283 29146
all 31163
imp 31164 89
all 31165
imp 31166 89
imp 219 31167
all 31168
spec 31168 1 3915
mp 107 31170 24984
intro 31171
imp 265 29146
all 31173
imp 31174 89
all 31175
imp 31176 89
imp 521 31177
imp 31168 31178
all 31179
imp 4010 572
all 31181
imp 31182 89
all 31183
imp 31184 89
imp 112 31185
ind 31168
s 18288
* 31188 1
* 363 0
s 31190
= 31189 31191
imp 31192 89
all 31193
imp 31194 89
imp 4010 31195
all 31196
spec 31183 0 3915
mp 31197 31198 4038
intro 31199
intro 31200
mp 31186 31187 31201
spec 28379 5 28380
mp 117 31203 28382
mp 521 31204 3915
mp 219 3915 31205
* 27874 17
s 31207
= 29156 31208
imp 31209 89
all 31210
imp 31211 89
imp 17523 31212
all 31213
imp 31214 89
all 31215
imp 31216 89
* 526 5
= 31218 29337
imp 31219 89
all 31220
imp 31221 89
imp 31222 89
all 31223
* 648 5
= 31225 29348
imp 31226 89
all 31227
imp 31228 89
imp 31229 89
all 31230
imp 31231 89
imp 308 31232
imp 29289 31233
imp 27872 31234
imp 4044 31235
imp 18279 2826
imp 253 31237
all 31238
* 819 5
s 29373
= 31240 31241
imp 31242 89
all 31243
imp 31244 89
imp 31245 89
all 31246
imp 31247 89
imp 521 31248
imp 17510 31249
imp 31239 31250
imp 4435 31251
all 31252
imp 505 2546
imp 253 31254
all 31255
* 852 5
* 27219 1
s 31258
= 31257 31259
imp 31260 89
all 31261
imp 31262 89
imp 31263 89
all 31264
imp 31265 89
imp 521 31266
imp 517 31267
imp 31256 31268
imp 4458 31269
all 31270
all 31271
spec 542 127 3915
spec 31272 17 31273
spec 31253 17 31274
spec 31236 5 31275
mp 501 31276 3915
mp 513 31277 3915
spec 107 17 3915
mp 17409 31278 31279
mp 874 31280 3915
= 7 697
imp 31282 89
all 31283
imp 31284 89
* 29478 17
s 31286
= 29506 31287
imp 31288 89
all 31289
imp 31290 89
imp 31285 31291
all 31292
imp 31293 89
all 31294
imp 31295 89
= 7 907
imp 31297 89
all 31298
imp 31299 89
* 28130 1
* 28161 17
s 31302
= 31301 31303
imp 31304 89
all 31305
imp 31306 89
imp 31300 31307
all 31308
imp 31309 89
all 31310
imp 31311 89
* 142 31287
+ 31313 17
* 29478 31314
s 31315
= 29506 31316
imp 31317 89
all 31318
imp 31319 89
imp 31285 31320
all 31321
* 17 29337
+ 31323 1
spec 31310 31324 3915
* 852 1
= 31326 5
imp 31327 89
all 31328
imp 31329 89
s 29580
* 29205 31331
* 127 31331
+ 31333 5
* 27874 31334
s 31335
= 1 31316
* 29478 1
s 31338
* 142 31339
+ 31340 1
* 29478 31341
s 31342
* 29480 31339
= 31343 31344
* 28161 1
s 31346
* 5 31347
+ 31348 1
* 28161 31349
s 31350
* 28161 5
s 31352
* 31353 31347
= 31351 31354
all 31355
spec 553 27874 3915
spec 31356 127 31357
spec 31345 5 31358
refl 31336
law 31360
subst 31337 31336 31332 31359 31361
imp 2095 89
* 29480 31287
= 29506 31364
imp 31365 89
all 31366
imp 31367 89
* 28161 506
s 31369
= 31326 31370
imp 31371 89
all 31372
imp 31373 89
* 31370 5
= 31326 31375
imp 31376 89
all 31377
imp 31378 89
imp 31374 31379
= 29430 17
imp 31381 89
all 31382
imp 31383 89
= 29430 69
imp 31385 89
all 31386
imp 31387 89
imp 31384 31388
all 31389
* 208 646
s 31391
spec 431 31392 3915
spec 31390 29205 31393
spec 31380 31331 31394
= 31301 31370
imp 31396 89
all 31397
imp 31398 89
imp 4048 31399
spec 31400 1 3915
spec 224 142 29100
spec 246 142 17524
mp 31285 31403 3915
mp 21571 31402 31404
mp 31363 31405 3915
mp 2345 31401 31406
mp 29510 31395 31407
mp 31368 3915 31408
intro 31409
* 28161 127
s 31411
* 31370 31412
= 31301 31413
imp 31414 89
all 31415
imp 31416 89
subst 3608 1 142 3915 5387
* 907 824
s 31419
* 31420 1
= 31421 5
imp 31422 89
all 31423
imp 31424 89
* 31331 29205
= 1 31364
* 29480 1
* 1 29480
= 31428 31429
spec 66 29205 3915
spec 31430 31331 31431
refl 31332
law 31433
subst 31427 31332 31426 31432 31434
* 27189 1
= 31436 31287
imp 31437 89
all 31438
imp 31439 89
= 31421 31412
imp 31441 89
all 31442
imp 31443 89
* 31412 5
= 31421 31445
imp 31446 89
all 31447
imp 31448 89
imp 31444 31449
* 1660 857
s 31451
* 31452 1
= 31453 17
imp 31454 89
all 31455
imp 31456 89
= 31453 69
imp 31458 89
all 31459
imp 31460 89
imp 31457 31461
all 31462
spec 431 27160 3915
spec 31463 31331 31464
spec 31450 29205 31465
* 27160 17
= 31467 31331
spec 31438 17 3915
mp 31468 31469 3915
intro 31470
mp 31440 31466 31471
subst 31425 31426 31332 31435 31472
subst 31417 142 1 31418 31473
mp 31368 3915 31474
intro 31475
mp 31363 31410 31476
intro 31477
dne 31478
subst 31330 31332 31336 31362 31479
intro 31480
gen 31481
mp 31322 31325 31482
intro 31483
mp 31312 3915 31484
intro 31485
gen 31486
mp 31221 3915 31487
intro 31488
dne 31489
mp 31296 3915 31490
intro 31491
gen 31492
mp 31224 31281 31493
intro 31494
dne 31495
mp 31217 3915 31496
intro 31497
gen 31498
mp 31166 31206 31499
intro 31500
dne 31501
intro 31502
intro 31503
gen 31504
mp 31180 31202 31505
mp 31169 31172 31506
intro 31507
intro 31508
gen 31509
gen 31510
mp 581 31162 31511
intro 31512
* 17 26266
+ 31514 5
* 127 31515
s 31516
= 31517 1
* 17 17
* 5 31519
* 1 31520
+ 1729 12015
+ 31521 31522
+ 51 31523
s 309
* 31525 26266
= 1 31526
= 31526 1
+ 51 12015
+ 51 1729
* 31529 31530
+ 51 2464
* 31532 26300
= 31533 1
+ 31521 12015
+ 31530 31535
* 5 30305
+ 31537 2464
+ 26300 31538
= 31539 1
+ 1729 31535
+ 51 31541
+ 12025 31538
+ 51 31543
= 31544 249
+ 31537 1
+ 12025 31546
+ 12025 1
+ 31537 31548
= 31547 31549
+ 2459 8
+ 5 26304
= 31551 31552
all 31553
spec 34 1729 3915
spec 31554 31521 31555
spec 31550 12015 31556
refl 31542
law 31558
subst 31545 31541 31523 31557 31559
+ 26300 1
+ 51 31548
= 31561 31562
spec 10244 1729 10245
spec 31563 31535 31564
subst 31540 31542 31524 31560 31565
* 51 31530
* 12015 31530
+ 31567 31568
* 51 26300
* 2464 26300
+ 31570 31571
= 31572 1
+ 31530 31568
+ 26300 31571
= 31575 31561
= 31571 1
+ 12015 31521
+ 2464 1
+ 1 2464
= 31579 31580
spec 15 12015 3915
spec 31581 31521 31582
* 12015 1729
+ 30588 31584
* 2464 51
* 2464 12025
+ 31586 31587
= 31588 1
+ 12015 31584
+ 2464 31587
= 31591 31579
= 31587 1
* 1 31519
* 5 31594
* 5 30304
* 17 31596
= 31597 1
* 64 31519
spec 12031 31519 12033
* 59 31519
* 69 30304
* 1 30304
= 31602 31603
refl 31601
law 31605
subst 31604 59 64 12040 31606
= 1 31602
spec 84 31519 12050
subst 31608 31601 31595 31609 31606
subst 31598 31601 31599 31607 31610
subst 31598 31599 31521 31600 31611
* 17 1729
* 5 31613
* 127 12025
* 17 31615
= 31616 70
= 31615 1
* 1729 17
spec 17356 17 17357
* 70 17
* 163 127
= 31622 1465
refl 31621
law 31624
subst 31623 70 1729 16993 31625
= 1 31622
spec 12047 17 17368
subst 31627 31621 31613 31628 31625
subst 31618 31621 31619 31626 31629
subst 31618 31619 31594 31620 31630
refl 31614
law 31632
subst 31617 31613 31594 31631 31633
spec 19061 1729 19062
subst 31593 31614 31595 31634 31635
subst 31593 31595 31521 31612 31636
refl 31590
law 31638
subst 31592 31584 31521 31637 31639
+ 1 31587
= 31588 31641
spec 53 12015 3915
refl 31585
law 31644
subst 31642 30588 12015 31643 31645
subst 31589 31590 31578 31640 31646
* 2464 249
+ 31586 17347
= 31648 31649
* 10937 8
+ 17348 17379
= 31651 31652
all 31653
spec 74 12015 3915
spec 31654 51 31655
spec 31650 1729 31656
subst 31577 31585 31578 31647 31657
subst 31577 31578 31535 31583 31658
refl 31574
law 31660
subst 31576 31568 31535 31659 31661
+ 1 31571
= 31572 31663
= 31570 1
* 51 1729
+ 10287 31666
* 51 12025
+ 10287 31668
= 31669 1
+ 51 31666
+ 51 31668
= 31672 249
spec 56 1729 3915
refl 31671
law 31675
subst 31673 31666 1729 31674 31676
+ 1 31668
= 31669 31678
refl 31667
law 31680
subst 31679 10287 51 10302 31681
subst 31670 31671 31530 31677 31682
spec 10309 1729 10315
subst 31665 31667 31530 31683 31684
refl 31569
law 31686
subst 31664 31567 31530 31685 31687
subst 31573 31574 31536 31662 31688
* 31532 1
+ 55 17347
= 31690 31691
spec 5240 12015 5241
spec 31692 31530 31693
subst 31534 31569 31536 31689 31694
subst 31534 31536 31524 31566 31695
* 31529 544
* 31532 26266
= 31698 31690
= 26266 1
+ 1729 51
+ 1 12025
= 31548 31702
spec 15 1729 3915
spec 31703 51 31704
s 1729
= 1 26303
= 26303 1
+ 1729 0
s 31709
= 26320 208
add0 1729
law 31712
refl 31710
law 31714
subst 31711 31709 1729 31713 31715
addS 1729 0
law 31717
subst 31708 31710 31706 31716 31718
refl 31701
law 31720
subst 31707 31701 31706 31719 31721
= 26266 208
refl 544
law 31724
subst 31723 70 1729 16993 31725
subst 31700 31706 31701 31722 31726
subst 31700 31701 31530 31705 31727
refl 31697
law 31729
subst 31699 544 31530 31728 31730
* 1 26266
= 31526 31732
= 31525 1
+ 12015 51
spec 31581 51 31582
s 12015
+ 2464 51
= 1 31738
= 31738 1
+ 12015 0
s 31741
s 12538
= 31743 208
add0 12015
law 31745
refl 31742
law 31747
subst 31744 31741 12015 31746 31748
addS 12015 0
law 31750
subst 31740 31742 31737 31749 31751
refl 31735
law 31753
subst 31739 31735 31737 31752 31754
= 31525 208
refl 549
law 31757
subst 31756 69 12015 16883 31758
subst 31734 31737 31735 31755 31759
subst 31734 31735 31529 31736 31760
refl 550
law 31762
subst 31733 549 31529 31761 31763
subst 31528 31697 31531 31731 31764
subst 31528 31531 31524 31696 31765
subst 31527 550 31524 31766 31763
+ 31523 51
+ 12025 2464
+ 31537 31769
+ 31770 51
= 31771 1
+ 51 31522
+ 31521 31773
+ 31537 249
+ 51 31546
= 31775 31776
* 17 30326
+ 31778 8
+ 31778 1
+ 5 31780
= 31779 31781
all 31782
spec 34 31521 3915
spec 31783 51 31784
spec 31777 31522 31785
+ 31522 51
+ 31521 31787
+ 31769 51
+ 31537 31789
= 31790 31546
= 31789 1
+ 1729 31529
+ 12025 249
= 31794 31562
spec 31554 51 31555
spec 31795 12015 31796
+ 1729 31735
+ 12025 31738
= 31799 31548
refl 31798
law 31801
subst 31800 31735 31529 31736 31802
+ 31769 1
+ 12025 31579
= 31804 31805
+ 2459 5
+ 31807 1
= 31808 31551
all 31809
spec 23 1729 3915
spec 31810 12015 31811
spec 31806 51 31812
subst 31792 31798 31793 31803 31813
subst 31792 31793 31773 31797 31814
refl 31788
law 31816
subst 31791 31787 31773 31815 31817
+ 31770 1
+ 31537 31804
= 31819 31820
+ 31778 5
+ 31822 1
= 31823 31779
all 31824
spec 23 31521 3915
spec 31825 31522 31826
spec 31821 51 31827
subst 31772 31788 31774 31818 31828
subst 31772 31774 31524 31786 31829
s 31523
= 1 31771
+ 31523 0
s 31833
+ 31770 0
s 31835
= 31836 208
add0 31523
law 31838
refl 31834
law 31840
subst 31837 31833 31523 31839 31841
addS 31523 0
law 31843
subst 31772 31834 31831 31842 31844
refl 31768
law 31846
subst 31832 31768 31831 31845 31847
= 31517 208
= 31516 1
* 1 12015
+ 31851 5
+ 1 31852
* 17 31853
+ 16384 17
+ 5 31855
* 127 31856
= 31857 1
* 17 31852
+ 70 31859
* 127 31855
+ 163 31861
= 31862 1
+ 1729 31859
+ 12025 31861
= 31865 31548
= 31861 1
* 17 31851
+ 31868 69
* 127 16384
+ 31870 309
= 31871 1
+ 31521 69
+ 31537 309
= 31874 31546
refl 31873
law 31876
subst 31875 69 12015 16883 31877
+ 1 309
= 31871 31879
= 31870 1
* 17 12015
* 1 31882
* 5 30952
= 31884 59
= 30952 1
* 12015 17
spec 19061 17 19062
* 69 17
= 30958 1465
refl 31889
law 31891
subst 31890 69 12015 16883 31892
= 1 30958
spec 19071 17 19072
subst 31894 31889 31882 31895 31892
subst 31886 31889 31887 31893 31896
subst 31886 31887 31520 31888 31897
refl 31883
law 31899
subst 31885 31882 31520 31898 31900
* 1729 12015
spec 17356 12015 17357
* 70 12015
* 163 2464
= 31905 16387
refl 31904
law 31907
subst 31906 70 1729 16993 31908
= 1 31905
spec 12047 12015 17368
subst 31910 31904 31868 31911 31908
subst 31881 31904 31902 31909 31912
subst 31881 31902 31883 31903 31913
subst 31881 31883 31521 31901 31914
refl 31869
law 31916
subst 31880 31868 31521 31915 31917
subst 31872 31873 31535 31878 31918
+ 16384 1
* 127 31920
+ 31870 420
= 31921 31922
spec 10276 31851 10277
spec 31923 5 31924
subst 31867 31869 31535 31919 31925
refl 31864
law 31927
subst 31866 31859 31535 31926 31928
+ 1 31861
= 31862 31930
refl 31860
law 31932
subst 31931 70 1729 16993 31933
subst 31863 31864 31541 31929 31934
spec 10276 1 10277
spec 29761 31852 31936
subst 31858 31860 31541 31935 31937
subst 31858 31541 31523 31557 31938
= 31516 420
= 31515 1
+ 31852 1
+ 31855 5
= 31943 1
+ 31851 13
+ 16384 8
+ 5 31920
= 31946 31947
* 17 10937
+ 31949 8
+ 31949 1
+ 5 31951
= 31950 31952
all 31953
spec 34 31851 3915
spec 31954 1 31955
spec 31948 5 31956
+ 31851 8
+ 16384 18
= 31959 31920
refl 31958
law 31961
subst 31960 8 13 8222 31962
+ 31855 1
+ 16384 25
= 31964 31965
+ 31949 5
+ 31967 1
= 31968 31950
all 31969
spec 23 31851 3915
spec 31970 5 31971
spec 31966 1 31972
subst 31944 31958 31945 31963 31973
subst 31944 31945 31853 31957 31974
= 31515 13
= 31514 1
* 5 31530
* 17 26300
= 31979 1
+ 5 31851
spec 4973 31851 4974
* 5 1729
+ 29746 31983
* 17 12025
+ 10260 31985
= 31986 1
+ 5 31983
+ 17 31985
= 31989 25
= 31985 1
* 64 17
spec 12031 17 12033
* 59 17
* 69 127
= 31995 1465
refl 31994
law 31997
subst 31996 59 64 12040 31998
= 1 31995
spec 84 17 12050
subst 32000 31994 31983 32001 31998
subst 31991 31994 31992 31999 32002
subst 31991 31992 31851 31993 32003
refl 31988
law 32005
subst 31990 31983 31851 32004 32006
+ 1 31985
= 31986 32008
refl 31984
law 32010
subst 32009 29746 5 23377 32011
subst 31987 31988 31981 32007 32012
spec 29777 1729 29778
subst 31980 31984 31981 32013 32014
subst 31980 31981 31852 31982 32015
= 31514 70
refl 545
law 32018
subst 32017 544 31530 31728 32019
subst 31977 31978 31852 32016 32020
refl 546
law 32022
subst 31976 545 31852 32021 32023
subst 31941 31942 31853 31975 32024
refl 547
law 32026
subst 31940 546 31853 32025 32027
subst 31850 31854 31523 31939 32028
refl 548
law 32030
subst 31849 547 31523 32029 32031
subst 31518 31831 31768 31848 32032
subst 31518 31768 31524 31830 32033
subst 31518 31524 550 31767 32034
gen 32035
gen 32036
gen 32037
mp 554 31513 32038
intro 32039
* 25686 5
* 27160 1
s 32042
= 32041 32043
imp 32044 89
all 32045
imp 32046 89
imp 32047 89
all 32048
imp 32049 89
= 58 506
imp 32051 89
all 32052
spec 27871 208 3915
spec 259 1 3915
mp 259 32054 32055
= 128 142
imp 32057 89
all 32058
imp 32059 89
spec 13637 127 13638
+ 208 5
= 32062 17
spec 281 5 3915
+ 6 17
= 32065 1
+ 51 13
+ 183 5
= 1 32068
= 32068 1
+ 10197 5
= 32071 1
+ 51 18
= 32073 249
refl 8160
law 32075
subst 32074 8 13 8222 32076
+ 10197 1
= 32078 8171
spec 10244 5 10245
spec 32079 1 32080
subst 32072 8160 32067 32077 32081
= 32068 13
refl 7
law 32084
subst 32083 6 4969 5003 32085
subst 32070 10242 32067 32082 32086
subst 32069 7 32067 32087 32085
+ 249 5
spec 10244 1 10245
spec 10243 5 32090
= 32065 42
refl 32062
law 32093
subst 32092 208 249 24916 32094
subst 32066 32089 32067 32091 32095
subst 32066 32067 7 32088 32096
subst 32066 7 17 3915 32097
mp 32063 32064 32098
intro 32099
mp 283 32061 32100
mp 32060 32101 3915
mp 308 32056 32102
* 28013 5
s 31436
= 32104 32105
imp 32106 89
all 32107
imp 32108 89
imp 32109 89
all 32110
imp 32111 89
* 25686 1
* 25685 25685
* 25685 32114
s 32115
= 32113 32116
imp 32117 89
all 32118
= 249 25685
imp 32120 89
all 32121
imp 32122 89
spec 489 522 3915
spec 14761 506 14762
mp 14751 32125 14764
mp 4435 32126 3915
mp 32123 32124 32127
* 697 824
s 32129
* 32130 5
s 31421
= 32131 32132
imp 32133 89
all 32134
imp 32135 89
imp 32136 89
all 32137
imp 32138 89
* 695 28012
* 26229 32140
+ 32141 5
* 28013 32142
= 32143 32105
imp 32144 89
all 32145
imp 32146 89
* 261 25685
* 18312 32148
+ 32149 1
spec 32137 32150 3915
* 25686 32150
* 27160 32149
s 32153
= 32152 32154
spec 32145 32149 3915
= 32143 1
* 25686 32149
+ 32158 32113
* 28013 32141
+ 32160 32104
= 32161 1
+ 32158 32116
* 28012 28012
* 28012 32164
s 32165
+ 32160 32166
= 32167 1
* 647 32149
s 32169
+ 32158 32170
* 10185 32141
s 32172
+ 32160 32173
= 32174 1
+ 25686 647
* 32176 32149
s 32177
+ 28013 10185
* 32179 32141
s 32180
* 1 32141
s 32182
= 32181 32183
= 1 27189
= 27189 1
+ 261 183
* 32187 646
s 32188
+ 695 261
* 32190 653
s 32191
= 32192 1
+ 25685 647
s 32194
= 1 32179
+ 28013 1
+ 28012 1
s 32198
= 32197 32199
spec 11 25685 3915
spec 32200 647 32201
refl 32176
law 32203
subst 32196 32176 32195 32202 32204
= 32192 208
* 32190 1
+ 705 266
= 32207 32208
+ 697 5
* 32210 1
+ 20588 59
= 32211 32212
all 32213
spec 80 261 3915
spec 32214 183 32215
spec 32209 646 32216
refl 32189
law 32218
subst 32206 32188 32194 32217 32219
subst 32193 32195 32176 32205 32220
s 10180
= 27189 32222
+ 261 17
s 32224
= 1 32190
addS 261 17
law 32227
refl 32187
law 32229
subst 32226 32187 32225 32228 32230
= 697 208
+ 695 127
= 1 32233
refl 32224
law 32235
subst 32234 32224 142 3915 32236
refl 695
law 32238
subst 32232 142 32224 32237 32239
subst 13536 32225 32187 32231 32240
refl 27160
law 32242
subst 32223 695 32187 32241 32243
subst 32186 32189 32176 32221 32244
subst 32185 27160 32176 32245 32243
refl 32178
law 32247
subst 32184 32176 27160 32246 32248
+ 32158 32169
s 32250
+ 32160 32172
s 32252
= 32253 208
= 1 32180
* 32179 1
* 28013 1
* 10185 1
+ 32257 32258
= 32256 32259
+ 32130 5
* 32261 1
* 32130 1
+ 32263 59
= 32262 32264
all 32265
spec 80 25686 3915
spec 32266 647 32267
spec 32260 32149 32268
refl 32177
law 32270
subst 32255 32177 32250 32269 32271
refl 32251
law 32273
subst 32254 32250 32177 32272 32274
addS 32158 32169
law 32276
subst 32175 32251 32178 32275 32277
subst 32175 32178 32154 32249 32278
+ 32160 208
= 32167 32280
= 1 32172
= 32172 1
* 183 18312
* 646 32148
* 32284 32285
* 653 32140
* 1 32287
= 32288 32165
* 261 26229
= 1 32290
= 32290 1
* 261 377
* 695 26842
= 32294 705
refl 32293
law 32296
subst 32295 377 646 3915 32297
+ 16384 12025
+ 12015 32299
+ 5 32300
= 1 32294
= 32294 1
+ 5 12015
* 9647 32304
* 9609 30307
= 32306 1
+ 32304 32299
+ 30307 1
+ 17 31579
= 32309 32310
spec 8249 12015 8250
spec 32311 32299 32312
* 51 32304
* 127 32304
+ 32314 32315
* 51 30307
* 142 30307
+ 32317 32318
= 32319 1
+ 32304 32315
+ 30307 32318
= 32322 32309
= 32318 1
+ 12025 16384
spec 26306 16384 26307
* 127 12015
+ 163 32327
* 142 2464
+ 161 32329
= 32330 1
+ 12025 32327
+ 2459 32329
= 32333 26304
= 32329 1
* 5 309
* 17 2336
= 32337 70
refl 32336
law 32339
subst 32338 309 2464 12534 32340
* 12025 17
spec 16450 17 16451
* 163 17
* 161 127
= 32345 1465
refl 32344
law 32347
subst 32346 163 12025 22899 32348
= 1 32345
spec 22905 17 22906
subst 32350 32344 32327 32351 32348
subst 32335 32344 32342 32349 32352
subst 32335 32342 32336 32343 32353
subst 32335 32336 16384 32341 32354
refl 32332
law 32356
subst 32334 32327 16384 32355 32357
+ 1 32329
= 32330 32359
refl 32328
law 32361
subst 32360 163 12025 22899 32362
subst 32331 32332 32325 32358 32363
* 142 25
+ 161 1132
= 32365 32366
* 506 8
+ 2241 1647
= 32368 32369
all 32370
spec 74 127 3915
spec 32371 5 32372
spec 32367 12015 32373
subst 32324 32328 32325 32364 32374
subst 32324 32325 32299 32326 32375
refl 32321
law 32377
subst 32323 32315 32299 32376 32378
+ 1 32318
= 32319 32380
= 32317 1
* 51 12015
+ 343 32383
+ 4938 31029
= 32385 1
+ 5 32383
+ 17 31029
= 32388 25
spec 56 12015 3915
refl 32387
law 32391
subst 32389 32383 12015 32390 32392
+ 1 31029
= 32385 32394
refl 32384
law 32396
subst 32395 343 5 4996 32397
subst 32386 32387 32304 32393 32398
spec 31049 12015 31050
subst 32382 32384 32304 32399 32400
refl 32316
law 32402
subst 32381 32314 32304 32401 32403
subst 32320 32321 32308 32379 32404
spec 26462 32304 26463
subst 32307 32316 32308 32405 32406
subst 32307 32308 32301 32313 32407
* 9647 377
* 9609 26842
= 32410 26460
= 26842 1
* 10197 5
* 9647 17
= 32414 1
+ 343 69
+ 4938 309
= 32417 1
+ 5 69
+ 17 309
= 32420 25
refl 32419
law 32422
subst 32421 69 12015 16883 32423
= 32417 31879
refl 32416
law 32426
subst 32425 343 5 4996 32427
subst 32418 32419 32304 32424 32428
spec 10324 5 10325
subst 32415 32416 32304 32429 32430
= 26842 1729
refl 377
law 32433
subst 32432 183 10197 10376 32434
subst 32412 32413 32304 32431 32435
refl 32409
law 32437
subst 32411 377 32304 32436 32438
* 1 26842
= 32294 32440
subst 32441 261 9647 26480 32297
subst 32303 32409 32305 32439 32442
subst 32303 32305 32301 32408 32443
subst 32302 32293 32301 32444 32297
* 10197 26439
+ 17 2459
* 9647 32447
= 32448 1
+ 12015 16384
+ 26439 32450
+ 2464 31949
+ 32447 32452
= 32453 1
+ 12025 32450
+ 5 32455
+ 2459 32452
+ 17 32457
= 32458 25
= 32457 1
+ 12015 32325
+ 2459 31949
+ 2464 32462
= 32463 31579
refl 32461
law 32465
subst 32464 32325 32299 32326 32466
+ 2459 31579
+ 2464 26304
= 32468 32469
+ 1034 8
+ 1034 1
+ 5 32472
= 32471 32473
all 32474
spec 34 12025 3915
spec 32475 12015 32476
spec 32470 16384 32477
subst 32460 32461 32300 32467 32478
refl 32456
law 32480
subst 32459 32455 32300 32479 32481
+ 32447 1
+ 17 26304
= 32483 32484
spec 8249 12025 8250
spec 32485 32450 32486
subst 32454 32456 32301 32482 32487
* 51 26439
* 17 26439
+ 32489 32490
* 51 32447
* 127 32447
+ 32492 32493
= 32494 1
+ 26439 32490
+ 32447 32493
= 32497 32483
= 32493 1
+ 69 31985
* 127 2459
+ 309 32501
= 32502 1
+ 12015 31985
+ 2464 32501
= 32505 31579
= 32501 1
* 12015 127
spec 19061 127 19062
* 309 142
= 32510 3261
refl 31995
law 32512
subst 32511 69 12015 16883 32513
= 1 32510
spec 19071 127 19072
subst 32515 31995 31985 32516 32513
subst 32507 31995 32508 32514 32517
subst 32507 32508 16384 32509 32518
refl 32504
law 32520
subst 32506 31985 16384 32519 32521
+ 1 32501
= 32502 32523
refl 32500
law 32525
subst 32524 69 12015 16883 32526
subst 32503 32504 32450 32522 32527
* 127 25
+ 309 420
= 32529 32530
spec 10276 5 10277
spec 32531 12025 32532
subst 32499 32500 32450 32528 32533
refl 32496
law 32535
subst 32498 32490 32450 32534 32536
+ 1 32493
= 32494 32538
= 32492 1
+ 343 31668
* 51 2459
+ 4938 32542
= 32543 1
+ 5 31668
+ 17 32542
= 32546 25
spec 56 12025 3915
refl 32545
law 32549
subst 32547 31668 12025 32548 32550
+ 1 32542
= 32543 32552
refl 32541
law 32554
subst 32553 343 5 4996 32555
subst 32544 32545 26439 32551 32556
spec 31049 12025 31050
subst 32540 32541 26439 32557 32558
refl 32491
law 32560
subst 32539 32489 26439 32559 32561
subst 32495 32496 32451 32537 32562
spec 10324 26439 10325
subst 32449 32491 32451 32563 32564
subst 32449 32451 32301 32488 32565
* 10197 18312
* 9647 26229
= 32568 10322
refl 32567
law 32570
subst 32569 18312 26439 26484 32571
* 1 26229
= 32290 32573
refl 32284
law 32575
subst 32574 183 10197 10376 32576
subst 32292 32567 32446 32572 32577
subst 32292 32446 32301 32566 32578
subst 32292 32301 32293 32445 32579
subst 32292 32293 25685 32298 32580
subst 32291 32284 25685 32581 32576
* 28012 1
= 32583 32165
= 1 32287
= 32287 1
* 646 261
* 32587 25685
* 653 695
* 32589 28012
* 1 28012
= 32590 32591
spec 13497 261 13498
refl 32588
law 32594
subst 32592 32587 25685 32593 32595
= 1 32590
* 32589 1
* 653 705
= 32598 32599
spec 18967 261 18968
spec 32600 25685 32601
subst 32597 32588 32285 32602 32595
subst 32586 32588 32114 32596 32603
refl 32285
law 32605
subst 32585 32285 32114 32604 32606
refl 32115
law 32608
subst 32584 32114 32285 32607 32609
subst 32289 25685 32284 32582 32610
* 26229 1
* 10185 32612
* 32290 2601
= 32613 32614
* 27144 59
* 702 3881
= 32616 32617
all 32618
* 20600 59
* 1093 70
= 32620 32621
all 32622
all 32623
spec 496 183 3915
spec 32624 646 32625
spec 32619 18312 32626
spec 32615 32148 32627
subst 32283 32286 32115 32611 32628
refl 32169
law 32630
subst 32282 32169 32115 32629 32631
refl 32163
law 32633
subst 32281 32115 32169 32632 32634
subst 32168 32171 32154 32279 32635
+ 32160 1
= 32161 32637
refl 32159
law 32639
subst 32638 32113 32116 3915 32640
subst 32162 32163 32154 32636 32641
+ 32141 1
* 28013 32643
+ 32160 32257
= 32644 32645
* 32130 8
+ 32131 32263
= 32647 32648
all 32649
spec 74 25686 3915
spec 32650 32149 32651
spec 32646 1 32652
subst 32157 32159 32154 32642 32653
mp 32155 32156 32654
intro 32655
mp 32147 32151 32656
intro 32657
mp 32139 3915 32658
intro 32659
gen 32660
mp 32119 32128 32661
intro 32662
dne 32663
mp 32112 3915 32664
intro 32665
gen 32666
mp 32053 32103 32667
intro 32668
dne 32669
mp 32050 3915 32670
intro 32671
gen 32672
mp 520 3915 32673
intro 32674
dne 32675
intro 32676
intro 32677
intro 32678
intro 32679
gen 32680
gen 32681
gen 32682
gen 32683
mp 543 32040 32684
intro 32685
* 2336 69
= 32687 1
* 127 83
* 127 69
* 142 32690
= 32691 1
* 127 12030
* 161 163
= 1 32694
spec 22905 70 22906
refl 492
law 32697
subst 32695 492 32693 32696 32698
= 32691 1132
= 32690 1
* 17 163
= 1 32702
= 32702 1
= 32702 70
refl 12030
law 32706
subst 32705 70 1729 16993 32707
subst 32704 31983 31851 32004 32708
subst 32703 12030 31851 32709 32707
* 17 64
= 32327 1
= 32336 59
refl 2697
law 32714
subst 32713 69 12015 16883 32715
* 1729 5
spec 17356 5 17357
* 70 5
= 32344 1729
refl 32719
law 32721
subst 32720 70 1729 16993 32722
= 1 32344
spec 12047 5 17368
subst 32724 32719 32711 32725 32722
subst 32712 32719 32717 32723 32726
subst 32712 32717 2697 32718 32727
subst 32712 2697 31851 32716 32728
= 32690 420
refl 83
law 32731
subst 32730 59 64 12040 32732
subst 32701 32711 31851 32729 32733
subst 32701 31851 12030 32710 32734
refl 32689
law 32736
subst 32700 83 12030 32735 32737
subst 32692 32693 492 32699 32738
spec 30966 59 30967
subst 32688 32689 492 32739 32740
gen 32741
gen 32742
gen 32743
gen 32744
mp 497 32686 32745
intro 32746
spec 254 1 3915
mp 253 32748 3915
* 17 31519
s 32750
= 2054 32751
imp 32752 89
all 32753
imp 32754 89
s 59
* 6 32756
= 32757 484
spec 32753 32756 3915
s 64
* 208 32760
* 1 1
* 1 32762
s 32763
= 32761 32764
subst 1163 5 208 3915 5130
* 6 5
s 32767
* 12356 32768
= 32769 1
+ 32762 32763
+ 32762 32771
+ 32762 32772
+ 1 32773
+ 1 32774
+ 1 32775
+ 51 32776
+ 51 32777
* 208 208
* 208 32779
s 32780
* 6 6
* 6 32782
s 32783
= 1 32784
= 32784 1
+ 32777 51
+ 482 483
+ 482 32788
+ 482 32789
+ 5 32790
+ 5 32791
+ 5 32792
+ 51 32793
+ 32794 51
= 32795 1
+ 32776 51
+ 51 32797
+ 32793 51
+ 51 32799
= 32800 249
= 32799 1
+ 51 32775
+ 1 32803
spec 8161 32775 8163
+ 32775 51
+ 1 32806
+ 32792 51
+ 5 32808
= 32809 8
= 32808 1
+ 51 32774
+ 1 32812
spec 8161 32774 8163
+ 32774 51
+ 1 32815
+ 32791 51
+ 5 32817
= 32818 8
= 32817 1
+ 51 32773
+ 1 32821
spec 8161 32773 8163
+ 32773 51
+ 1 32824
+ 32790 51
+ 5 32826
= 32827 8
= 32826 1
+ 51 32772
+ 32762 32830
+ 482 249
+ 482 1
+ 51 32833
= 32832 32834
+ 31519 8
+ 31519 1
+ 5 32837
= 32836 32838
all 32839
spec 34 32762 3915
spec 32840 51 32841
spec 32835 32772 32842
+ 32772 51
+ 32762 32844
+ 32789 51
+ 482 32846
= 32847 32833
= 32846 1
+ 51 32771
+ 32762 32850
spec 32835 32771 32842
+ 32771 51
+ 32762 32853
+ 32788 51
+ 482 32855
= 32856 32833
= 32855 1
+ 51 32763
+ 32762 32859
spec 32835 32763 32842
+ 32763 51
+ 32762 32862
+ 483 51
+ 482 32864
= 32865 32833
+ 483 1
+ 1 483
= 32867 32868
spec 15 32763 3915
spec 32869 51 32870
refl 32863
law 32872
subst 32866 32862 32859 32871 32873
+ 32788 1
+ 482 32867
= 32875 32876
+ 31519 5
+ 32878 1
= 32879 32836
all 32880
spec 23 32762 3915
spec 32881 32763 32882
spec 32877 51 32883
subst 32858 32863 32860 32874 32884
subst 32858 32860 32850 32861 32885
refl 32854
law 32887
subst 32857 32853 32850 32886 32888
+ 32789 1
+ 482 32875
= 32890 32891
spec 32881 32771 32882
spec 32892 51 32893
subst 32849 32854 32851 32889 32894
subst 32849 32851 32830 32852 32895
refl 32845
law 32897
subst 32848 32844 32830 32896 32898
+ 32790 1
+ 482 32890
= 32900 32901
spec 32881 32772 32882
spec 32902 51 32903
subst 32829 32845 32831 32899 32904
subst 32829 32831 32821 32843 32905
refl 32825
law 32907
subst 32828 32824 32821 32906 32908
+ 32791 1
+ 5 32900
= 32910 32911
spec 22 32773 8185
spec 32912 51 32913
subst 32820 32825 32822 32909 32914
subst 32820 32822 32812 32823 32915
refl 32816
law 32917
subst 32819 32815 32812 32916 32918
+ 32792 1
+ 5 32910
= 32920 32921
spec 22 32774 8185
spec 32922 51 32923
subst 32811 32816 32813 32919 32924
subst 32811 32813 32803 32814 32925
refl 32807
law 32927
subst 32810 32806 32803 32926 32928
+ 32793 1
+ 5 32920
= 32930 32931
spec 22 32775 8185
spec 32932 51 32933
subst 32802 32807 32804 32929 32934
subst 32802 32804 32777 32805 32935
refl 32798
law 32937
subst 32801 32797 32777 32936 32938
+ 32794 1
+ 51 32930
= 32940 32941
spec 10244 32776 10245
spec 32942 51 32943
subst 32796 32798 32778 32939 32944
s 32777
= 1 32795
+ 32777 0
s 32948
+ 32794 0
s 32950
= 32951 208
add0 32777
law 32953
refl 32949
law 32955
subst 32952 32948 32777 32954 32956
addS 32777 0
law 32958
subst 32796 32949 32946 32957 32959
refl 32787
law 32961
subst 32947 32787 32946 32960 32962
= 32784 208
= 32783 1
+ 1 32762
+ 1 32966
+ 51 32967
* 249 32968
+ 5 482
+ 5 32970
+ 51 32971
* 4969 32972
= 32973 1
+ 1 32772
+ 32968 32975
+ 5 32789
+ 32972 32977
= 32978 1
+ 32967 32975
+ 51 32980
+ 32971 32977
+ 51 32982
= 32983 249
= 32982 1
+ 32966 32975
+ 1 32986
+ 32970 32977
+ 5 32988
= 32989 8
= 32988 1
+ 32762 32975
+ 1 32992
+ 482 32977
+ 5 32994
= 32995 8
+ 482 8
+ 5 32833
= 32997 32998
spec 32840 1 32841
spec 32999 32772 33000
refl 32993
law 33002
subst 32996 32992 32774 33001 33003
+ 32970 1
= 33005 32998
spec 22 32762 8185
spec 33006 32975 33007
subst 32991 32993 32775 33004 33008
refl 32987
law 33010
subst 32990 32986 32775 33009 33011
+ 32971 1
+ 5 33005
= 33013 33014
spec 22 32966 8185
spec 33015 32975 33016
subst 32985 32987 32776 33012 33017
refl 32981
law 33019
subst 32984 32980 32776 33018 33020
+ 32972 1
+ 51 33013
= 33022 33023
spec 10244 32967 10245
spec 33024 32975 33025
subst 32979 32981 32777 33021 33026
* 51 32968
* 1 32968
+ 33028 33029
* 51 32972
* 5 32972
+ 33031 33032
= 33033 1
+ 32968 33029
+ 32972 33032
= 33036 33022
= 33032 1
* 1 32967
+ 52 33039
* 5 32971
+ 29746 33041
= 33042 1
+ 1 33039
+ 5 33041
= 33045 8
= 33041 1
* 1 32966
+ 32762 33048
* 5 32970
+ 482 33050
= 33051 32833
* 5 8
+ 482 59
= 33053 33054
spec 73 1 29798
spec 33055 32762 33056
refl 33049
law 33058
subst 33052 33048 32771 33057 33059
spec 33055 32966 33056
subst 33047 33049 32772 33060 33061
refl 33044
law 33063
subst 33046 33039 32772 33062 33064
+ 1 33041
= 33042 33066
refl 33040
law 33068
subst 33067 52 1 29806 33069
subst 33043 33044 32975 33065 33070
spec 29813 32967 29814
subst 33038 33040 32975 33071 33072
refl 33035
law 33074
subst 33037 33029 32975 33073 33075
+ 1 33032
= 33033 33077
= 33031 1
* 51 32967
+ 10287 33080
* 51 32971
+ 10287 33082
= 33083 1
+ 51 33080
+ 51 33082
= 33086 249
= 33082 1
* 51 32966
+ 55 33089
* 51 32970
+ 343 33091
= 33092 1
+ 1 33089
+ 5 33091
= 33095 8
= 33091 1
* 51 32762
+ 55 33098
* 51 482
+ 343 33100
= 33101 1
+ 1 33098
+ 5 33100
= 33104 8
spec 56 32762 3915
refl 33103
law 33107
subst 33105 33098 32762 33106 33108
+ 1 33100
= 33101 33110
refl 33099
law 33112
subst 33111 55 1 10936 33113
subst 33102 33103 32966 33109 33114
spec 10313 1 10314
spec 10312 32762 33116
subst 33097 33099 32966 33115 33117
refl 33094
law 33119
subst 33096 33089 32966 33118 33120
+ 1 33091
= 33092 33122
refl 33090
law 33124
subst 33123 55 1 10936 33125
subst 33093 33094 32967 33121 33126
spec 10312 32966 33116
subst 33088 33090 32967 33127 33128
refl 33085
law 33130
subst 33087 33080 32967 33129 33131
+ 1 33082
= 33083 33133
refl 33081
law 33135
subst 33134 10287 51 10302 33136
subst 33084 33085 32968 33132 33137
spec 10309 32967 10315
subst 33079 33081 32968 33138 33139
refl 33030
law 33141
subst 33078 33028 32968 33140 33142
subst 33034 33035 32976 33076 33143
spec 5240 1 5241
spec 5239 32968 33145
subst 32974 33030 32976 33144 33146
subst 32974 32976 32777 33027 33147
* 249 32779
* 4969 32782
= 33150 5237
= 32782 1
* 249 249
* 4969 4969
= 33154 1
+ 249 32966
spec 10243 32966 32090
* 1 249
+ 10307 33158
* 51 4969
* 5 4969
+ 33160 33161
= 33162 1
+ 249 33158
+ 4969 33161
= 33165 10242
= 33161 1
+ 52 32762
+ 29746 482
+ 1 482
= 33169 33170
refl 33168
law 33172
subst 33171 52 1 29806 33173
spec 29813 1 29814
subst 33167 33168 32966 33174 33175
refl 33164
law 33177
subst 33166 33158 32966 33176 33178
+ 1 33161
= 33162 33180
= 33160 1
+ 10287 343
= 33183 1
+ 51 55
+ 51 343
= 33186 249
refl 33185
law 33188
subst 33187 55 1 10936 33189
+ 1 343
= 33183 33191
refl 10308
law 33193
subst 33192 10287 51 10302 33194
subst 33184 33185 249 33190 33195
spec 10309 1 10315
subst 33182 10308 249 33196 33197
refl 33159
law 33199
subst 33181 10307 249 33198 33200
subst 33163 33164 33156 33179 33201
spec 5239 249 33145
subst 33155 33159 33156 33202 33203
subst 33155 33156 32968 33157 33204
* 249 208
* 4969 6
= 33207 5237
refl 33206
law 33209
subst 33208 208 249 24916 33210
* 1 6
= 32782 33212
refl 32779
law 33214
subst 33213 208 249 24916 33215
subst 33152 33206 33153 33211 33216
subst 33152 33153 32968 33205 33217
refl 33149
law 33219
subst 33151 32779 32968 33218 33220
* 1 32782
= 32783 33222
refl 32780
law 33224
subst 33223 208 249 24916 33225
subst 32965 33149 32969 33221 33226
subst 32965 32969 32777 33148 33227
refl 32781
law 33229
subst 32964 32780 32777 33228 33230
subst 32786 32946 32787 32963 33231
subst 32786 32787 32778 32945 33232
subst 32785 32781 32778 33233 33230
+ 51 249
+ 51 32966
* 33235 33236
+ 51 4969
+ 51 32970
* 33238 33239
= 33240 1
+ 1 32975
+ 51 33242
+ 33236 33243
+ 5 32977
+ 51 33245
+ 33239 33246
= 33247 1
+ 32966 33243
+ 51 33249
+ 32970 33246
+ 51 33251
= 33252 249
= 33251 1
+ 32762 33243
+ 1 33255
+ 482 33246
+ 5 33257
= 33258 8
= 33257 1
+ 32762 33242
+ 51 33261
+ 482 33245
+ 51 33263
= 33264 249
= 33263 1
spec 32999 32975 33000
subst 33266 32993 32775 33004 33267
refl 33262
law 33269
subst 33265 33261 32775 33268 33270
spec 32835 33242 32842
subst 33260 33262 32803 33271 33272
refl 33256
law 33274
subst 33259 33255 32803 33273 33275
spec 33006 33243 33007
subst 33254 33256 32804 33276 33277
subst 33254 32804 32777 32805 33278
refl 33250
law 33280
subst 33253 33249 32777 33279 33281
+ 33239 1
+ 51 33005
= 33283 33284
spec 10244 32966 10245
spec 33285 33243 33286
subst 33248 33250 32778 33282 33287
* 51 33236
* 249 33236
+ 33289 33290
* 51 33239
* 4969 33239
+ 33292 33293
= 33294 1
+ 33236 33290
+ 33239 33293
= 33297 33283
= 33293 1
+ 1 32771
+ 33236 33300
+ 5 32788
+ 33239 33302
= 33303 1
+ 32966 33300
+ 51 33305
+ 32970 33302
+ 51 33307
= 33308 249
= 33307 1
+ 32762 33300
+ 1 33311
+ 482 33302
+ 5 33313
= 33314 8
spec 32999 32771 33000
refl 33312
law 33317
subst 33315 33311 32975 33316 33318
spec 33006 33300 33007
subst 33310 33312 33242 33319 33320
refl 33306
law 33322
subst 33309 33305 33242 33321 33323
spec 33285 33300 33286
subst 33304 33306 33243 33324 33325
* 1 33236
+ 33289 33327
* 5 33239
+ 33292 33329
= 33330 1
+ 33236 33327
+ 33239 33329
= 33333 33283
= 33329 1
+ 52 33048
+ 29746 33050
= 33337 1
+ 1 33048
+ 5 33050
= 33340 8
refl 33339
law 33342
subst 33341 33048 32771 33057 33343
+ 1 33050
= 33337 33345
refl 33336
law 33347
subst 33346 52 1 29806 33348
subst 33338 33339 33300 33344 33349
spec 29813 32966 29814
subst 33335 33336 33300 33350 33351
refl 33332
law 33353
subst 33334 33327 33300 33352 33354
+ 1 33329
= 33330 33356
= 33292 1
+ 10287 33089
+ 10287 33091
= 33360 1
+ 51 33089
+ 51 33091
= 33363 249
refl 33362
law 33365
subst 33364 33089 32966 33118 33366
= 33360 33122
refl 33359
law 33369
subst 33368 10287 51 10302 33370
subst 33361 33362 33236 33367 33371
spec 10309 32966 10315
subst 33358 33359 33236 33372 33373
refl 33328
law 33375
subst 33357 33289 33236 33374 33376
subst 33331 33332 33301 33355 33377
spec 5239 33236 33145
subst 33299 33328 33301 33378 33379
subst 33299 33301 33243 33326 33380
refl 33296
law 33382
subst 33298 33290 33243 33381 33383
+ 1 33293
= 33294 33385
refl 33291
law 33387
subst 33386 33289 33236 33374 33388
subst 33295 33296 33244 33384 33389
* 33238 1
+ 55 5237
= 33391 33392
spec 5240 249 5241
spec 33393 33236 33394
subst 33241 33291 33244 33390 33395
subst 33241 33244 32778 33288 33396
* 208 1
s 33398
* 33235 33399
* 33238 32768
= 33401 33391
= 32768 1
+ 32966 51
+ 32970 51
= 33405 1
+ 51 32762
+ 1 33407
spec 8161 32762 8163
+ 32762 51
+ 1 33410
+ 482 51
+ 5 33412
= 33413 8
= 32833 33170
spec 15 32762 3915
spec 33415 51 33416
refl 33411
law 33418
subst 33414 33410 33407 33417 33419
spec 33006 51 33007
subst 33406 33411 33408 33420 33421
subst 33406 33408 33236 33409 33422
s 32966
= 1 33405
+ 32966 0
s 33426
+ 32970 0
s 33428
= 33429 208
add0 32966
law 33431
refl 33427
law 33433
subst 33430 33426 32966 33432 33434
addS 32966 0
law 33436
subst 33406 33427 33424 33435 33437
refl 33404
law 33439
subst 33425 33404 33424 33438 33440
= 32768 208
= 32767 1
* 249 1
* 4969 5
= 33445 1
+ 55 32762
+ 343 482
= 33448 33170
refl 33447
law 33450
subst 33449 55 1 10936 33451
spec 5239 1 33145
subst 33446 33447 32966 33452 33453
= 32767 64
refl 33398
law 33456
subst 33455 208 249 24916 33457
subst 33443 33444 32966 33454 33458
refl 33399
law 33460
subst 33442 33398 32966 33459 33461
subst 33403 33424 33404 33441 33462
subst 33403 33404 33236 33423 33463
refl 33400
law 33465
subst 33402 33399 33236 33464 33466
* 1 32768
= 32769 33468
s 208
= 12356 1
+ 249 51
+ 4969 51
= 33473 1
+ 51 3469
+ 51 4972
= 33476 249
refl 33475
law 33478
subst 33477 3469 249 24895 33479
spec 10243 51 32090
subst 33474 33475 33235 33480 33481
s 249
= 1 33473
+ 249 0
s 33485
+ 4969 0
s 33487
= 33488 208
add0 249
law 33490
refl 33486
law 33492
subst 33489 33485 249 33491 33493
addS 249 0
law 33495
subst 33474 33486 33483 33494 33496
refl 33472
law 33498
subst 33484 33472 33483 33497 33499
= 12356 208
refl 33470
law 33502
subst 33501 208 249 24916 33503
subst 33471 33483 33472 33500 33504
subst 33471 33472 33235 33482 33505
* 33470 33399
refl 33507
law 33508
subst 33469 33470 33235 33506 33509
subst 32770 33400 33237 33467 33510
subst 32770 33237 32778 33397 33511
subst 32770 32778 32781 33234 33512
subst 32765 208 5 32766 33513
mp 32758 32759 33514
intro 33515
mp 32755 3915 33516
intro 33517
gen 33518
mp 211 32749 33519
intro 33520
dne 33521
intro 33522
gen 33523
mp 490 32747 33524
intro 33525
imp 470 89
all 33527
= 28400 17
imp 33529 89
all 33530
imp 33531 89
imp 33532 89
imp 750 33533
imp 33534 89
imp 33535 89
all 33536
imp 33537 89
* 208 5
spec 278 33539 3915
spec 33538 17 33540
imp 758 89
all 33542
imp 33543 89
spec 33542 1 3915
imp 28407 758
* 523 1
+ 33547 5
= 33548 646
imp 33549 89
all 33550
imp 33551 89
imp 33552 89
imp 25423 33553
imp 33554 89
imp 33555 25432
all 33556
= 463 653
imp 33558 89
all 33559
imp 33560 89
imp 33561 89
imp 367 33562
imp 33563 89
= 653 369
imp 33565 89
all 33566
imp 33567 89
imp 33568 89
imp 367 33569
imp 33570 89
imp 33564 33571
all 33572
all 33573
spec 474 127 3915
spec 33574 17 33575
spec 33557 5 33576
spec 33546 1 33577
mp 470 33578 3915
mp 376 33545 33579
intro 33580
mp 33544 3915 33581
intro 33582
gen 33583
mp 33528 33541 33584
intro 33585
dne 33586
gen 33587
gen 33588
gen 33589
mp 481 33526 33590
intro 33591
mp 469 3915 28546
intro 33593
dne 33594
mp 367 3915 33595
mp 467 3915 3915
intro 33597
intro 33598
mp 469 3915 33599
intro 33600
dne 33601
spec 602 1 3915
= 1 28559
subst 33604 463 142 3915 28567
subst 7323 463 369 28568 33605
mp 370 33603 33606
intro 33607
mp 604 3915 33608
intro 33609
gen 33610
mp 466 33602 33611
intro 33612
dne 33613
mp 373 33596 33614
intro 33615
intro 33616
gen 33617
gen 33618
gen 33619
gen 33620
mp 475 33592 33621
intro 33622
= 8 261
imp 33624 89
all 33625
imp 33626 89
imp 33627 447
imp 253 33628
all 33629
imp 33630 451
imp 33631 89
imp 33632 89
imp 253 33633
imp 33634 89
imp 33635 89
all 33636
imp 33637 89
imp 459 33638
all 33639
imp 2180 447
imp 253 33641
all 33642
imp 33643 215
imp 33644 89
imp 33645 89
imp 253 33646
imp 33647 89
imp 33648 89
all 33649
imp 33650 89
ind 459
= 59 183
imp 33653 89
all 33654
imp 33655 89
imp 2180 33656
imp 253 33657
all 33658
imp 117 89
imp 33659 33660
imp 33661 89
imp 33662 89
imp 259 33663
imp 33664 89
spec 33649 208 3915
mp 259 3915 32055
= 249 0
imp 33668 89
all 33669
imp 33670 89
spec 196 0 3915
spec 6789 1 6790
spec 6788 0 33673
mp 253 33674 3915
mp 2180 33675 3915
mp 33671 33672 33676
intro 33677
dne 33678
intro 33679
intro 33680
gen 33681
mp 33659 3915 33682
mp 117 33683 28382
intro 33684
mp 33662 33667 33685
intro 33686
mp 33665 33666 33687
intro 33688
mp 33651 33652 33689
= 8 695
imp 33691 89
all 33692
imp 33693 89
imp 33694 447
imp 253 33695
all 33696
imp 769 89
imp 33697 33698
imp 33699 89
imp 33700 89
imp 253 33701
imp 33702 89
imp 33703 89
all 33704
imp 33705 89
* 5 183
= 249 33707
imp 33708 89
all 33709
imp 33710 89
* 17 261
= 59 33712
imp 33713 89
all 33714
imp 33715 89
imp 33627 33716
imp 253 33717
all 33718
= 128 33707
imp 33720 89
all 33721
imp 33722 89
imp 33723 89
imp 33719 33724
imp 33725 89
imp 33726 89
imp 33711 33727
imp 33728 89
spec 33704 33212 3915
spec 417 6 12327
mp 253 33731 3915
spec 259 5 3915
mp 24527 33732 33733
mp 33711 3915 33734
= 1 183
imp 33736 89
spec 16894 183 16896
imp 505 558
imp 253 33739
spec 33740 1 3915
mp 253 33741 3915
spec 246 17 17524
spec 224 183 29100
mp 33627 33744 3915
mp 33737 33745 3915
mp 265 33743 33746
mp 443 33742 33747
mp 447 33738 33748
mp 33716 3915 33749
intro 33750
= 64 33707
spec 33714 5 3915
= 1729 33712
subst 3608 1 183 3915 5387
* 1 261
= 266 33756
spec 66 183 3915
spec 33757 5 33758
subst 33754 183 1 33755 33759
mp 33752 33753 33760
intro 33761
mp 33716 3915 33762
intro 33763
mp 33737 33751 33764
intro 33765
dne 33766
intro 33767
intro 33768
gen 33769
mp 33719 3915 33770
= 8 33707
imp 33772 89
all 33773
imp 33774 89
spec 13721 1 13722
spec 29244 33212 33776
mp 136 33777 3915
spec 438 1 3915
spec 437 6 33779
mp 24527 33780 33733
mp 33775 33778 33781
mp 33723 33771 33782
intro 33783
mp 33726 33735 33784
intro 33785
mp 33729 33730 33786
intro 33787
intro 33788
mp 136 3915 3915
intro 33790
intro 33791
mp 452 3915 33792
intro 33793
dne 33794
mp 136 33789 33795
intro 33796
mp 450 3915 3915
intro 33798
intro 33799
mp 452 3915 33800
intro 33801
dne 33802
mp 450 33797 33803
intro 33804
mp 453 3915 3915
intro 33806
intro 33807
mp 455 3915 33808
intro 33809
dne 33810
mp 453 33805 33811
intro 33812
mp 455 3915 27740
intro 33814
dne 33815
mp 253 33813 33816
intro 33817
mp 456 33818 3915
mp 33706 3915 33819
intro 33820
gen 33821
mp 458 3915 33822
intro 33823
dne 33824
intro 33825
gen 33826
mp 33640 33690 33827
gen 33828
mp 461 33623 33829
intro 33830
+ 10260 1
= 33832 69
imp 33833 89
all 33834
imp 33835 89
= 25 10260
imp 33837 89
all 33838
imp 33839 89
= 128 10262
imp 33841 89
all 33842
imp 33843 89
+ 10262 1
= 33845 5
imp 33846 89
all 33847
imp 33848 89
imp 33849 136
imp 33844 33850
spec 29245 29746 29246
spec 33851 59 33852
= 5 29746
spec 29103 29746 29104
= 1 10260
refl 29746
law 33857
subst 33856 29746 5 23377 33858
mp 33854 33855 33859
mp 33840 33853 33860
= 33845 163
imp 33862 89
all 33863
imp 33864 89
imp 253 33865
imp 17409 33866
= 162 2273
imp 33868 89
all 33869
imp 33870 89
imp 123 33871
imp 29289 33872
all 33873
= 5805 163
imp 33875 89
all 33876
imp 33877 89
imp 123 33878
imp 18271 33879
all 33880
all 33881
spec 172 5 3915
spec 33882 5 33883
spec 33874 51 33884
spec 33867 1 33885
mp 4874 33886 5090
mp 253 33887 3915
mp 33836 33861 33888
intro 33889
gen 33890
gen 33891
mp 439 33831 33892
intro 33893
= 1132 309
imp 33895 89
all 33896
imp 33897 89
* 127 64
= 33899 69
spec 33896 64 3915
* 142 12015
= 33902 1
* 420 5
* 2273 17
= 33905 1729
refl 33904
law 33907
subst 33906 420 17 3915 33908
= 1 33905
spec 16433 5 16439
subst 33910 33904 33899 33911 33908
subst 33903 33904 69 33909 33912
mp 33900 33901 33913
intro 33914
mp 33898 3915 33915
intro 33916
gen 33917
mp 423 3915 33918
intro 33919
dne 33920
intro 33921
gen 33922
gen 33923
gen 33924
mp 432 33894 33925
intro 33926
+ 10287 1
= 33928 69
imp 33929 89
all 33930
imp 33931 89
= 249 10287
imp 33933 89
all 33934
imp 33935 89
= 33928 5
imp 33937 89
all 33938
imp 33939 89
imp 33940 253
imp 33936 33941
spec 6789 10287 6790
spec 33942 59 33943
= 51 10287
= 51 1
imp 33946 253
spec 125 51 3915
spec 33947 10287 33948
= 1 10287
refl 10287
law 33951
subst 33950 10287 51 10302 33952
mp 33945 33949 33953
mp 33936 33944 33954
= 33928 163
imp 33956 89
all 33957
imp 33958 89
imp 253 33959
imp 304 33960
= 29296 2273
imp 33962 89
all 33963
imp 33964 89
imp 123 33965
imp 501 33966
all 33967
spec 29311 5 29312
spec 33968 51 33969
spec 33961 1 33970
mp 331 33971 3915
mp 253 33972 3915
mp 33932 33955 33973
intro 33974
intro 33975
gen 33976
gen 33977
mp 419 33927 33978
intro 33979
= 51 388
imp 33981 89
all 33982
imp 33983 89
imp 33984 89
imp 386 33985
imp 33986 89
imp 26551 33987
imp 361 33988
all 33989
all 33990
imp 33991 26570
imp 33992 89
imp 33993 89
imp 26544 33994
imp 33995 89
imp 33996 89
all 33997
imp 33998 89
spec 409 51 3915
= 379 26611
imp 34001 89
all 34002
imp 34003 89
+ 26616 377
= 51 34005
imp 34006 89
all 34007
imp 34008 89
imp 34009 89
imp 34004 34010
imp 34011 89
imp 26608 34012
imp 361 34013
all 34014
all 34015
imp 34016 26629
imp 34017 89
imp 34018 89
imp 26593 34019
imp 34020 89
spec 33997 51 3915
mp 34016 3915 26708
mp 26593 34023 26685
intro 34024
mp 34018 26686 34025
intro 34026
mp 34021 34022 34027
intro 34028
mp 33999 34000 34029
intro 34030
mp 411 33980 34031
intro 34032
imp 17855 89
imp 1175 206
imp 2350 89
all 34036
imp 34037 89
imp 501 34038
imp 34039 89
imp 34035 34040
imp 34041 89
imp 34042 89
all 34043
imp 34044 89
spec 34043 5 3915
imp 314 5788
imp 2350 5816
all 34048
imp 5110 5843
all 34050
all 34051
spec 325 127 3915
spec 34052 17 34053
spec 34049 5 34054
spec 34047 1 34055
mp 288 34056 3915
mp 321 34046 34057
intro 34058
mp 34045 3915 34059
intro 34060
gen 34061
mp 290 3915 34062
intro 34063
dne 34064
mp 34034 3915 34065
intro 34066
gen 34067
mp 293 24458 34068
intro 34069
dne 34070
mp 338 3915 34071
intro 34072
* 5 0
+ 34074 1
= 34075 17
imp 34076 89
imp 521 34077
imp 34078 89
imp 34079 89
all 34080
imp 34081 89
imp 253 34082
imp 34083 89
imp 24786 34084
imp 34085 89
spec 336 0 3915
mp 34083 24807 24509
intro 34088
mp 34086 34087 34089
intro 34090
mp 338 3915 34091
intro 34092
mp 207 34073 34093
intro 34094
dne 34095
gen 34096
gen 34097
mp 340 34033 34098
intro 34099
mp 300 3915 24543
spec 315 1 3915
mp 288 34102 3915
intro 34103
intro 34104
mp 318 34101 34105
intro 34106
intro 34107
gen 34108
gen 34109
gen 34110
gen 34111
mp 326 34100 34112
intro 34113
imp 17849 89
all 34115
imp 34116 89
imp 17862 89
all 34118
imp 34119 89
+ 2054 5
= 34121 142
imp 34122 89
all 34123
imp 34124 89
imp 34125 89
imp 3987 34126
imp 34127 89
imp 34128 89
all 34129
spec 278 1 3915
spec 277 17 34131
+ 18312 1
= 34133 506
imp 34134 89
imp 17523 34135
imp 34136 89
imp 34137 89
all 34138
imp 34139 89
imp 34140 89
all 34141
imp 34142 89
+ 702 1
= 34144 646
imp 34145 89
imp 31285 34146
imp 34147 89
imp 34148 89
all 34149
imp 34150 89
imp 34151 89
all 34152
imp 34153 89
spec 34152 1 3915
imp 720 34123
imp 34156 89
spec 34138 5 3915
mp 34122 28758 3915
intro 34159
mp 34157 34158 34160
intro 34161
mp 34140 34155 34162
intro 34163
mp 34154 3915 34164
intro 34165
gen 34166
mp 34124 3915 34167
intro 34168
dne 34169
intro 34170
mp 34125 3915 3915
intro 34172
intro 34173
mp 34127 3915 34174
intro 34175
dne 34176
mp 34125 34171 34177
intro 34178
mp 3987 3915 3915
intro 34180
intro 34181
mp 34127 3915 34182
intro 34183
dne 34184
mp 3987 34179 34185
intro 34186
mp 34128 34187 3915
mp 34143 3915 34188
intro 34189
gen 34190
mp 34130 34132 34191
intro 34192
dne 34193
subst 34120 208 5 32766 34194
mp 34117 3915 34195
intro 34196
gen 34197
mp 211 32749 34198
intro 34199
dne 34200
intro 34201
gen 34202
gen 34203
mp 297 34114 34204
intro 34205
= 267 183
imp 34207 89
all 34208
imp 34209 89
imp 34210 89
imp 265 34211
imp 34212 89
imp 34213 89
all 34214
imp 34215 89
imp 277 34216
all 34217
= 34121 0
imp 34219 89
all 34220
imp 34221 89
imp 34222 89
imp 3987 34223
imp 34224 89
imp 34225 89
all 34226
imp 34227 89
ind 277
+ 58 0
= 34230 0
imp 34231 89
all 34232
imp 34233 89
imp 34234 89
imp 259 34235
imp 34236 89
spec 34226 0 3915
* 208 0
+ 34239 0
= 34240 0
spec 34232 0 3915
* 6 0
+ 34243 0
= 34244 1
mul0 208
law 34246
add0 34239
law 34248
subst 34245 34239 0 34247 34249
mp 34241 34242 34250
intro 34251
mp 34234 33667 34252
intro 34253
mp 34237 34238 34254
intro 34255
mp 34228 34229 34256
+ 705 5
= 34258 261
imp 34259 89
all 34260
imp 34261 89
imp 34262 89
imp 17523 34263
imp 34264 89
imp 34265 89
all 34266
imp 34267 89
mp 271 3915 3915
intro 34269
intro 34270
mp 273 3915 34271
intro 34272
dne 34273
+ 20588 5
= 34275 695
imp 34276 89
all 34277
imp 34278 89
imp 34279 89
imp 31285 34280
imp 34281 89
imp 34282 89
all 34283
imp 34284 89
= 6 261
imp 34286 89
= 25629 695
imp 34288 89
all 34289
imp 34290 89
+ 705 183
= 34292 261
imp 34293 89
all 34294
imp 34295 89
imp 34296 89
imp 34291 34297
imp 34298 89
spec 34283 6 3915
imp 4965 89
= 25634 5
imp 34302 89
all 34303
imp 34304 89
imp 34301 34305
imp 4024 34306
spec 225 6 3915
spec 34307 261 34308
mp 27774 34309 3915
mp 34287 34310 3915
mp 34291 3915 34311
+ 266 6
= 34313 183
spec 34294 1 3915
+ 702 183
= 34316 1
s 267
s 28589
= 34319 208
refl 34318
law 34321
subst 34320 267 17 3915 34322
addS 266 5
law 34324
subst 34317 34318 183 34323 34325
mp 34314 34315 34326
intro 34327
mp 34296 34312 34328
intro 34329
mp 34299 34300 34330
intro 34331
mp 34285 3915 34332
intro 34333
+ 705 0
= 34335 261
imp 34336 89
all 34337
imp 34338 89
imp 34339 89
imp 14755 34340
imp 34341 89
spec 34283 0 3915
spec 259 127 3915
mp 14755 3915 34344
* 261 208
+ 34346 0
= 34347 183
spec 34337 208 3915
+ 29005 0
= 34350 1
+ 266 261
= 28851 1
+ 64 1
+ 64 183
= 34354 34355
= 1 695
refl 6
law 34358
subst 33736 6 261 3915 34359
refl 261
law 34361
subst 34357 261 6 34360 34362
+ 58 6
refl 34364
law 34365
subst 34356 6 261 34363 34366
subst 34353 34313 183 34326 34367
mulS 261 1
law 34369
add0 34346
law 34371
subst 34351 34346 34352 34370 34372
subst 34351 34352 183 34368 34373
mp 34348 34349 34374
intro 34375
mp 34339 34345 34376
intro 34377
mp 34342 34343 34378
intro 34379
mp 34285 3915 34380
intro 34381
mp 34287 34334 34382
intro 34383
dne 34384
mp 34285 3915 34385
intro 34386
gen 34387
mp 270 34274 34388
intro 34389
dne 34390
intro 34391
mp 273 3915 28742
intro 34393
dne 34394
mp 265 34392 34395
mp 34268 3915 34396
intro 34397
gen 34398
mp 276 3915 34399
intro 34400
dne 34401
intro 34402
gen 34403
mp 34218 34257 34404
gen 34405
mp 279 34206 34406
intro 34407
gen 24533
mp 260 34408 34409
intro 34410
spec 213 1 3915
mp 207 34412 13682
intro 34413
gen 34414
mp 255 34411 34415
intro 34416
+ 4976 1
= 34418 4972
imp 34419 89
all 34420
imp 34421 89
= 10444 18
imp 34423 89
all 34424
imp 34425 89
imp 34426 1693
all 34427
spec 181 5 3915
spec 34428 1 34429
spec 179 51 34430
= 184 4972
imp 34432 89
all 34433
imp 34434 89
= 34418 183
imp 34436 89
all 34437
imp 34438 89
+ 9434 1
= 34440 261
imp 34441 89
all 34442
imp 34443 89
= 34440 5
imp 34445 89
all 34446
imp 34447 89
imp 4024 34448
imp 34444 34449
+ 9599 1
= 34451 17
imp 34452 89
all 34453
imp 34454 89
= 34451 5
imp 34456 89
all 34457
imp 34458 89
imp 123 34459
imp 34455 34460
all 34461
spec 140 4972 3915
spec 34462 6 34463
spec 34450 3469 34464
= 4972 6
imp 4978 34448
spec 125 4972 3915
spec 34467 6 34468
subst 33736 6 4969 5003 34359
subst 4978 4969 6 34470 4975
mp 34466 34469 34471
mp 34439 34465 34472
= 7 4972
imp 34474 89
all 34475
imp 34476 89
imp 201 4024
imp 18287 34478
spec 4934 208 4935
spec 34479 3469 34480
mp 188 34481 3915
= 208 3469
spec 24889 3469 24890
subst 24896 3469 249 24895 24907
subst 24888 249 3469 34485 24916
mp 34483 34484 34486
mp 34477 34482 34487
mp 34435 34473 34488
mp 34422 34431 34489
intro 34490
gen 34491
gen 34492
mp 248 34417 34493
intro 34494
imp 132 89
= 236 235
= 235 22870
imp 34498 17573
imp 32060 34499
= 22870 236
imp 34501 1915
imp 1693 34502
all 34503
spec 241 5 3915
spec 34504 17 34505
spec 34500 1 34506
imp 33698 505
spec 221 17 3915
spec 34508 5 34509
mp 34496 34510 3915
mp 517 34507 34511
* 127 6
= 1 34513
refl 235
law 34515
subst 34514 235 236 3915 34516
mp 34497 34512 34517
subst 1163 5 17 34518 5130
mp 37 3915 34519
intro 34520
= 22870 235
imp 34522 12710
imp 147 34523
* 142 208
= 34525 236
imp 34526 13898
imp 13714 34527
all 34528
spec 241 17 3915
spec 34529 5 34530
spec 34524 1 34531
mp 132 34532 3915
mp 237 34533 3915
mp 37 3915 34534
intro 34535
mp 34496 34521 34536
intro 34537
dne 34538
intro 34539
gen 34540
gen 34541
gen 34542
mp 245 34495 34543
intro 34544
= 33212 0
= 142 143
= 1 13539
refl 10362
law 34549
subst 34548 10362 127 17893 34550
subst 34547 0 1 5720 34551
subst 6122 128 17 3915 34552
intro 34553
= 34354 0
= 30339 0
imp 34556 206
spec 233 64 3915
spec 34557 1 34558
+ 12015 5
= 34560 1
= 1 33707
mulS 1 5
law 34563
refl 33212
law 34565
subst 34562 33212 34354 34564 34566
subst 34561 33212 0 3915 34567
mp 34555 34559 34568
mp 206 34554 34569
intro 34570
+ 34513 33212
+ 34513 0
= 34572 34573
+ 1 33707
= 34575 7106
= 33707 0
imp 34576 34577
+ 1 33712
= 34579 13
= 33712 5
imp 34580 34581
all 34582
spec 46 33212 3915
spec 34583 0 34584
spec 34578 34513 34585
* 142 183
+ 34587 33707
= 34588 1
* 128 6
* 4883 183
= 34591 1
* 17 6
* 127 183
= 34594 1
+ 34587 0
= 1 34596
add0 34513
law 34598
refl 34573
law 34600
subst 34597 34573 34513 34599 34601
= 1 34587
refl 34513
law 34604
subst 34603 34513 34593 3915 34605
subst 34595 34513 34573 34602 34606
* 1 183
= 34591 34608
refl 34590
law 34610
subst 34609 128 17 3915 34611
subst 34592 34593 34573 34607 34612
+ 12025 127
+ 64 34614
+ 1 34615
= 1 34591
* 3397 4969
* 10974 10197
= 34619 1
+ 1 64
+ 34621 34614
+ 32304 1
+ 5 30339
= 34623 34624
spec 22 64 8185
spec 34625 34614 34626
* 1 4969
* 127 4969
+ 34628 34629
* 5 10197
* 142 10197
+ 34631 34632
= 34633 1
+ 34621 34629
+ 32304 34632
= 34636 34623
= 34632 1
+ 127 12025
spec 9670 12025 9671
+ 10262 163
+ 16939 161
= 34642 1
+ 127 163
+ 142 161
= 34645 143
refl 34644
law 34647
subst 34646 163 12025 22899 34648
= 34642 26454
spec 53 127 3915
refl 34641
law 34652
subst 34650 10262 127 34651 34653
subst 34643 34644 34639 34649 34654
* 142 249
+ 16939 1132
= 34656 34657
spec 32371 51 32372
spec 34658 5 34659
subst 34638 34641 34639 34655 34660
subst 34638 34639 34614 34640 34661
refl 34635
law 34663
subst 34637 34629 34614 34662 34664
+ 1 34632
= 34633 34666
= 34631 1
+ 52 64
+ 29746 12015
+ 1 12015
= 34670 34671
refl 34669
law 34673
subst 34672 52 1 29806 34674
spec 29813 5 29814
subst 34668 34669 34621 34675 34676
refl 34630
law 34678
subst 34667 34628 34621 34677 34679
subst 34634 34635 34622 34665 34680
* 10974 1
+ 59 1132
= 34682 34683
spec 79 127 29824
spec 34684 4969 34685
subst 34620 34630 34622 34681 34686
subst 34620 34622 34616 34627 34687
* 3397 6
* 10974 183
= 34690 34682
refl 34689
law 34692
subst 34691 6 4969 5003 34693
spec 9670 1 9671
subst 34609 128 3397 34695 34611
subst 34592 34689 34618 34694 34696
subst 34592 34618 34616 34688 34697
subst 34617 34590 34616 34698 34611
+ 34614 34621
+ 2459 142
+ 34701 32304
= 34702 1
+ 64 127
+ 1 34704
+ 12025 34705
+ 12015 142
+ 5 34707
+ 2459 34708
= 34709 1
+ 12025 34704
+ 1 34711
+ 2459 34707
+ 5 34713
= 34714 8
+ 2459 30339
+ 12015 26304
= 34716 34717
spec 32475 64 32476
spec 34718 127 34719
refl 34712
law 34721
subst 34715 34711 34615 34720 34722
spec 32475 1 32476
spec 31553 34704 34724
subst 34710 34712 34616 34723 34725
+ 127 34621
+ 12025 34727
+ 142 32304
+ 2459 34729
= 34730 26304
= 34729 1
+ 127 64
+ 1 34733
+ 142 12015
+ 5 34735
= 34736 8
spec 9670 64 9671
refl 34734
law 34739
subst 34737 34733 34704 34738 34740
spec 10395 64 30113
subst 34732 34734 34705 34741 34742
refl 34728
law 34744
subst 34731 34727 34705 34743 34745
+ 34701 1
+ 2459 143
= 34747 34748
+ 1034 5
+ 34750 1
= 34751 32471
all 34752
spec 23 12025 3915
spec 34753 127 34754
spec 34749 34621 34755
subst 34703 34728 34706 34746 34756
subst 34703 34706 34616 34726 34757
+ 34614 33212
+ 34701 33707
= 34760 34747
= 33707 1
= 33707 59
subst 34763 6 4969 5003 34566
subst 34762 34628 34621 34677 34764
refl 34759
law 34766
subst 34761 33212 34621 34765 34767
= 34588 34575
= 34587 1
= 34587 1132
subst 34771 6 4969 5003 34605
subst 34770 34629 34614 34662 34772
refl 34572
law 34774
subst 34769 34513 34614 34773 34775
subst 34589 34759 34700 34768 34776
subst 34589 34700 34616 34758 34777
subst 34589 34616 34590 34699 34778
subst 34589 34590 34573 34613 34779
mp 34574 34586 34780
mp 34546 34571 34781
mp 12710 3915 34782
intro 34783
gen 34784
mp 131 3915 34785
intro 34786
dne 34787
intro 34788
intro 34789
gen 34790
gen 34791
gen 34792
mp 242 34545 34793
intro 34794
+ 5 208
= 34796 0
= 208 0
imp 34797 34798
imp 232 34799
all 34800
= 7106 0
imp 34802 1778
ind 232
mp 34803 34804 13977
= 9 0
nz 8
law 34807
s 18
= 34809 1
+ 17 6
= 1 34811
addS 5 1
law 34813
refl 34796
law 34815
subst 34812 34796 9 34814 34816
subst 34810 34796 0 3915 34817
mp 34806 34808 34818
intro 34819
dne 34820
intro 34821
intro 34822
gen 34823
mp 34801 34805 34824
gen 34825
mp 234 34795 34826
intro 34827
spec 4934 1 4935
spec 4026 5 34829
spec 25902 1 25903
mp 123 34831 3915
mp 202 34832 3915
mp 201 34830 34833
mp 219 34834 3915
mp 26690 26691 34835
intro 34836
dne 34837
intro 34838
intro 34839
gen 34840
gen 34841
mp 230 34828 34842
intro 34843
mp 207 34412 3915
spec 985 1 3915
+ 695 5
= 34847 1
= 1 148
refl 150
law 34850
subst 34849 150 17 3915 34851
subst 1283 17 150 34852 4818
= 34847 143
+ 51 3397
+ 127 208
+ 142 6
= 1 34857
= 34857 1
+ 142 4969
= 34860 1
+ 51 4883
= 34862 249
refl 10391
law 34864
subst 34863 128 3397 34695 34865
spec 9613 1 9618
subst 34861 10391 34855 34866 34867
= 34857 143
refl 34856
law 34870
subst 34869 208 249 24916 34871
subst 34859 10390 34855 34868 34872
subst 34858 34856 34855 34873 34871
+ 9647 1
+ 9609 5
= 34876 1
+ 9609 1
= 34878 9612
spec 10244 127 10245
spec 34879 1 34880
subst 34877 10391 34855 34866 34881
= 34847 13
refl 799
law 34884
subst 34883 261 9647 26480 34885
subst 34848 34875 34855 34882 34886
subst 34848 34855 34856 34874 34887
subst 34854 208 5 32766 34888
subst 34848 150 17 34853 34889
mp 4017 34846 34890
intro 34891
mp 987 3915 34892
intro 34893
gen 34894
mp 211 34845 34895
intro 34896
dne 34897
mp 4020 3915 34898
intro 34899
= 127 128
subst 34901 0 1 5720 23412
subst 5327 25 5 3915 34902
mp 37 3915 34903
intro 34904
dne 34905
mp 4020 3915 34906
intro 34907
mp 207 34900 34908
intro 34909
dne 34910
mp 4020 3915 34911
intro 34912
gen 34913
mp 122 3915 34914
intro 34915
dne 34916
intro 34917
intro 34918
gen 34919
gen 34920
mp 226 34844 34921
intro 34922
imp 201 89
= 8 183
imp 34925 89
all 34926
imp 34927 89
imp 34924 34928
all 34929
imp 221 34930
all 34931
imp 112 89
imp 34933 2180
all 34934
ind 221
mp 112 3915 4032
intro 34937
dne 34938
intro 34939
gen 34940
mp 34935 34936 34941
spec 190 1 3915
spec 189 17 34943
spec 34508 1 3915
imp 769 18251
spec 190 17 3915
spec 34946 1 34947
mp 136 34948 3915
subst 4931 208 5 32766 34949
mp 4020 3915 34950
intro 34951
mp 451 34945 34952
mp 443 34944 34953
subst 33694 208 5 32766 34954
mp 17439 3915 34955
intro 34956
gen 34957
mp 211 34845 34958
intro 34959
dne 34960
mp 34928 3915 34961
intro 34962
spec 112 6 3915
subst 33627 0 1 5720 34964
mp 34928 3915 34965
intro 34966
mp 207 34963 34967
intro 34968
dne 34969
intro 34970
gen 34971
intro 34972
gen 34973
mp 34932 34942 34974
mp 222 34923 34975
intro 34976
imp 34798 89
= 6 208
imp 34979 89
all 34980
imp 34981 89
imp 34978 34982
imp 213 34983
all 34984
= 0 208
imp 34986 89
all 34987
imp 34988 89
imp 1787 34989
ind 213
dne 22044
intro 34992
mp 34990 34991 34993
= 208 208
spec 34980 1 3915
refl 208
law 34997
mp 34995 34996 34998
intro 34999
intro 35000
intro 35001
gen 35002
mp 34985 34994 35003
mp 214 34977 35004
intro 35005
mp 201 34830 3915
spec 124 5 5613
subst 1163 5 1 3915 5130
mp 3608 35008 35009
mp 219 35007 35010
mp 26690 26691 35011
intro 35012
intro 35013
gen 35014
gen 35015
mp 205 35006 35016
intro 35017
nz 1
law 35019
= 34796 4979
+ 1 6
= 35022 7106
= 6 0
imp 35023 35024
= 7051 13
= 183 5
imp 35026 35027
all 35028
spec 46 208 3915
spec 35029 0 35030
spec 35025 5 35031
= 34811 1
= 1 4981
refl 4979
law 35035
subst 35034 4979 5 4985 35036
subst 32070 5 4979 35037 3915
+ 17 4969
= 35039 1
spec 8172 1 8178
subst 35040 8160 32067 32077 35041
= 34811 25
subst 35043 208 249 24916 34816
subst 35033 8159 32067 35042 35044
subst 35033 32067 7 32088 35045
subst 35033 7 4979 35038 35046
mp 35021 35032 35047
mp 34798 35020 35048
mp 89 3915 35049
intro 35050
gen 35051
mp 194 3915 35052
intro 35053
dne 35054
intro 35055
gen 35056
mp 197 35018 35057
intro 35058
spec 18285 1 3915
= 5921 208
= 1 150
refl 25
law 35063
subst 35062 25 5 3915 35064
subst 1163 5 25 35065 5130
= 5921 1
+ 51 42
s 25
= 1 5922
= 5922 1
+ 42 51
+ 6027 51
= 35073 1
+ 1 10197
spec 8161 17 8163
+ 1 4976
+ 5 9434
= 35078 8
refl 35077
law 35080
subst 35079 4976 10197 10359 35081
+ 6027 1
= 35083 8174
spec 22 17 8185
spec 35084 51 35085
subst 35074 35077 35075 35082 35086
subst 35074 35075 35068 35076 35087
s 42
= 1 35073
+ 42 0
s 35091
+ 6027 0
s 35093
= 35094 208
add0 42
law 35096
refl 35092
law 35098
subst 35095 35091 42 35097 35099
addS 42 0
law 35101
subst 35074 35092 35089 35100 35102
refl 35072
law 35104
subst 35090 35072 35089 35103 35105
= 5922 208
refl 35069
law 35108
subst 35107 25 42 19329 35109
subst 35071 35089 35072 35106 35110
subst 35071 35072 35068 35088 35111
subst 35070 35069 35068 35112 35109
+ 9647 5
= 35114 1
+ 51 150
= 35116 249
refl 8171
law 35118
subst 35117 25 42 19329 35119
= 34875 10391
spec 10244 17 10245
spec 35121 1 35122
subst 35115 8171 35068 35120 35123
= 5921 13
refl 184
law 35126
subst 35125 183 10197 10376 35127
subst 35067 32078 35068 35124 35128
subst 35067 35068 35069 35113 35129
subst 35061 25 5 35066 35130
mp 185 35060 35131
intro 35132
mp 18287 3915 35133
intro 35134
gen 35135
mp 122 3915 35136
intro 35137
dne 35138
intro 35139
gen 35140
gen 35141
mp 191 35059 35142
intro 35143
spec 145 1 3915
+ 128 5
= 35146 18
= 10444 128
= 4883 127
imp 35148 35149
= 27310 8
= 27309 5
imp 35151 35152
all 35153
spec 40 128 3915
spec 35154 17 35155
spec 35150 5 35156
+ 4883 17
= 35158 1
+ 1 6027
+ 148 5
= 1 35161
= 35161 1
+ 6120 5
= 35164 1
+ 5 3397
spec 32 127 8269
+ 17 4883
= 35168 25
refl 8174
law 35170
subst 35169 128 3397 34695 35171
+ 6120 1
+ 17 143
= 35173 35174
spec 8249 127 8250
spec 35175 1 35176
subst 35165 8174 35166 35172 35177
subst 35165 35166 35160 35167 35178
= 35161 13
refl 174
law 35181
subst 35180 150 6027 19602 35182
subst 35163 35083 35160 35179 35183
subst 35162 174 35160 35184 35182
+ 3397 5
+ 10974 17
= 35187 1
+ 1 150
+ 5 148
= 35190 8
refl 35189
law 35192
subst 35191 150 6027 19602 35193
+ 10974 1
= 35195 10394
spec 22 127 8185
spec 35196 5 35197
subst 35188 35189 35160 35194 35198
= 35158 42
refl 35146
law 35201
subst 35200 128 3397 34695 35202
subst 35159 35186 35160 35199 35203
subst 35159 35160 174 35185 35204
subst 35159 174 18 3915 35205
mp 35147 35157 35206
mp 129 35145 35207
intro 35208
mp 147 3915 35209
intro 35210
gen 35211
mp 177 3915 35212
intro 35213
dne 35214
intro 35215
gen 35216
gen 35217
gen 35218
mp 182 35144 35219
intro 35220
= 26387 161
imp 35222 89
all 35223
imp 35224 89
= 26399 1529
imp 35226 89
all 35227
imp 35228 89
+ 12025 1132
+ 1529 35230
= 35231 161
spec 35227 35230 3915
+ 2459 64
+ 6817 35234
= 35235 1465
= 1 10482
refl 613
law 35238
subst 35237 613 142 3915 35239
subst 2899 142 613 35240 18405
* 10482 5
+ 2459 35242
+ 6817 35243
* 10482 1
= 35244 35245
= 1 4883
refl 128
law 35248
subst 35247 128 17 3915 35249
subst 1283 17 128 35250 4818
= 35244 1
+ 12025 1034
+ 12306 35253
+ 64 35254
* 613 128
* 10482 4883
= 1 35257
= 35257 1
* 7328 3397
* 7552 10974
= 35261 1
+ 64 12025
+ 12306 1034
+ 35263 35264
+ 12015 2459
+ 1395 3357
+ 35266 35267
= 35268 1
+ 12025 35264
+ 64 35270
+ 2459 35267
+ 12015 35272
= 35273 30339
+ 2459 29630
+ 1395 26304
= 35275 35276
spec 32475 12306 32476
spec 35277 1034 35278
refl 35271
law 35280
subst 35274 35270 35254 35279 35281
+ 35266 1
= 35283 34717
spec 30449 12025 30450
spec 35284 35264 35285
subst 35269 35271 35255 35282 35286
* 5 3397
* 506 3397
+ 35288 35289
* 17 10974
* 646 10974
+ 35291 35292
= 35293 1
+ 35263 35289
+ 35266 35292
= 35296 35283
= 35292 1
+ 1647 1529
+ 17207 6817
= 35300 1
+ 12306 1529
+ 1395 6817
= 35303 29630
spec 30174 127 30175
refl 35302
law 35306
subst 35304 1529 1034 35305 35307
+ 1 6817
= 35300 35309
refl 35299
law 35311
subst 35310 1647 12306 30176 35312
subst 35301 35302 35264 35308 35313
* 646 8
+ 17207 1859
= 35315 35316
spec 20054 1 20055
spec 35317 127 35318
subst 35298 35299 35264 35314 35319
refl 35295
law 35321
subst 35297 35289 35264 35320 35322
+ 1 35292
= 35293 35324
= 35291 1
+ 59 12025
+ 69 2459
= 35328 26305
refl 35327
law 35330
subst 35329 59 64 12040 35331
spec 29762 1 29763
spec 72 127 35333
subst 35326 35327 35263 35332 35334
refl 35290
law 35336
subst 35325 35288 35263 35335 35337
subst 35294 35295 35265 35323 35338
* 7552 1
+ 70 1859
= 35340 35341
* 150 1
+ 420 59
= 35343 35344
all 35345
spec 80 5 3915
spec 35346 506 35347
spec 35342 3397 35348
subst 35262 35290 35265 35339 35349
subst 35262 35265 35255 35287 35350
* 7328 128
* 7552 4883
= 35353 35340
refl 35352
law 35355
subst 35354 128 3397 34695 35356
* 1 4883
= 35257 35358
spec 8195 5 8196
refl 35256
law 35361
subst 35359 613 7328 35360 35362
subst 35259 35352 35260 35357 35363
subst 35259 35260 35255 35351 35364
subst 35258 35256 35255 35365 35362
+ 12306 12025
+ 64 35367
+ 1034 35368
+ 1395 2459
+ 12015 35370
+ 3357 35371
= 35372 1
+ 1034 35367
+ 64 35374
+ 3357 35370
+ 12015 35376
= 35377 30339
= 35376 1
+ 1034 12025
+ 12306 35380
+ 3357 2459
+ 1395 35382
= 35383 29630
+ 3357 1
+ 1 3357
= 35385 35386
spec 15 1034 3915
spec 35387 12025 35388
refl 35381
law 35390
subst 35384 35380 35253 35389 35391
+ 3357 29630
+ 1395 35385
= 35393 35394
+ 10993 8
+ 10993 1
+ 5 35397
= 35396 35398
all 35399
spec 34 1034 3915
spec 35400 12306 35401
spec 35395 12025 35402
subst 35379 35381 35254 35392 35403
refl 35375
law 35405
subst 35378 35374 35254 35404 35406
+ 3357 30339
+ 12015 35385
= 35408 35409
spec 35400 64 35401
spec 35410 35367 35411
subst 35373 35375 35255 35407 35412
* 613 1
+ 12025 35414
+ 1034 35415
+ 3357 35243
= 35417 35385
= 35243 1
+ 64 12306
+ 12025 35420
+ 12015 1395
+ 2459 35422
= 35423 1
+ 12025 12306
+ 64 35425
+ 2459 1395
+ 12015 35427
= 35428 30339
spec 26306 12306 26307
refl 35426
law 35431
subst 35429 35425 35367 35430 35432
spec 34718 12306 34719
subst 35424 35426 35368 35433 35434
= 35243 26304
= 35242 1
* 7328 1
* 7552 5
= 35439 1
+ 59 1647
+ 69 17207
= 35442 1
+ 64 1647
+ 12015 17207
= 35445 30339
refl 35444
law 35447
subst 35446 1647 12306 30176 35448
= 35442 20023
refl 35441
law 35451
subst 35450 59 64 12040 35452
subst 35443 35444 35420 35449 35453
spec 35342 1 35348
subst 35440 35441 35420 35454 35455
= 35242 64
refl 35414
law 35458
subst 35457 613 7328 35360 35459
subst 35437 35438 35420 35456 35460
refl 35415
law 35462
subst 35436 35414 35420 35461 35463
subst 35419 35421 35368 35435 35464
refl 35416
law 35466
subst 35418 35415 35368 35465 35467
+ 1 35243
= 35244 35469
+ 1529 35415
refl 35471
law 35472
subst 35470 1529 1034 35305 35473
subst 35252 35416 35369 35468 35474
subst 35252 35369 35255 35413 35475
subst 35252 35255 35256 35366 35476
subst 35246 128 17 35251 35477
subst 35236 613 142 35241 35478
mp 35232 35233 35479
intro 35480
mp 35229 3915 35481
intro 35482
gen 35483
mp 131 3915 35484
intro 35485
dne 35486
mp 35225 3915 35487
intro 35488
gen 35489
mp 146 3915 35490
intro 35491
dne 35492
intro 35493
intro 35494
gen 35495
gen 35496
gen 35497
gen 35498
mp 173 35221 35499
intro 35500
+ 5890 1
= 35502 148
imp 35503 89
all 35504
imp 35505 89
+ 1532 1
= 35507 5890
imp 35508 89
all 35509
imp 35510 89
+ 5890 8
= 35512 148
spec 35509 8 3915
+ 1532 18
= 35515 3397
+ 10482 1
= 35515 35517
= 35515 1
+ 5 23624
+ 1 35520
+ 613 128
+ 10482 4883
= 1 35523
= 35523 1
+ 7328 3397
+ 7552 10974
= 35527 1
+ 1 23624
+ 5 35529
spec 32 23624 8269
+ 506 3397
+ 5 35532
+ 646 10974
+ 17 35534
= 35535 25
= 35534 1
+ 1 5890
+ 5 1532
= 35539 8
spec 8195 127 8196
refl 35538
law 35542
subst 35540 5890 23624 35541 35543
+ 653 8
+ 5 2556
= 35545 35546
all 35547
spec 34 506 3915
spec 35548 1 35549
spec 9662 127 35550
subst 35537 35538 35529 35544 35551
refl 35533
law 35553
subst 35536 35532 35529 35552 35554
spec 8247 3397 8251
subst 35528 35533 35530 35555 35556
subst 35528 35530 35521 35531 35557
+ 7328 128
+ 7552 4883
= 35560 8245
refl 35559
law 35562
subst 35561 128 3397 34695 35563
+ 1 4883
= 35523 35565
refl 35522
law 35567
subst 35566 613 7328 35360 35568
subst 35525 35559 35526 35564 35569
subst 35525 35526 35521 35558 35570
subst 35524 35522 35521 35571 35568
+ 23624 13
+ 142 646
+ 35574 4826
= 35575 1
+ 127 8146
+ 142 8230
= 35578 1
+ 127 7328
+ 1 35580
+ 142 7552
+ 5 35582
= 35583 8
+ 142 25
= 35585 35174
spec 9616 5 9617
spec 35586 506 35587
refl 35581
law 35589
subst 35584 35580 35520 35588 35590
spec 10395 7328 30113
subst 35579 35581 35521 35591 35592
+ 506 13
+ 127 35594
+ 646 4826
+ 142 35596
= 35597 143
= 35596 1
+ 1 613
+ 5 10482
= 35601 8
refl 35600
law 35603
subst 35602 613 7328 35360 35604
spec 9662 5 35550
subst 35599 35600 8146 35605 35606
refl 35595
law 35608
subst 35598 35594 8146 35607 35609
+ 35574 1
+ 142 1808
= 35611 35612
spec 9634 506 9635
spec 35613 13 35614
subst 35576 35595 35577 35610 35615
subst 35576 35577 35521 35593 35616
+ 23624 8
+ 35574 18
= 35619 35611
refl 35618
law 35621
subst 35620 8 13 8222 35622
+ 1 18
= 35515 35624
refl 35512
law 35626
subst 35625 5890 23624 35541 35627
subst 35519 35618 35573 35623 35628
subst 35519 35573 35521 35617 35629
subst 35519 35521 35522 35572 35630
subst 35518 128 17 35251 35631
subst 35516 613 142 35241 35632
mp 35513 35514 35633
intro 35634
mp 35511 3915 35635
intro 35636
gen 35637
mp 131 3915 35638
intro 35639
dne 35640
mp 35506 3915 35641
intro 35642
gen 35643
mp 146 3915 35644
intro 35645
dne 35646
intro 35647
intro 35648
gen 35649
gen 35650
gen 35651
gen 35652
mp 160 35501 35653
intro 35654
= 10393 17
spec 18269 8 3915
+ 506 18
= 35658 1
= 35658 13
= 1 27309
subst 35661 4883 127 3915 27427
subst 2095 127 4883 35662 8143
+ 1 10974
+ 27309 5
= 1 35665
= 35665 1
+ 11041 5
= 35668 1
+ 5 9669
spec 32 142 8269
+ 17 613
= 35672 25
spec 9623 1 9624
refl 10394
law 35675
subst 35673 143 9669 35674 35676
+ 11041 1
+ 17 1708
= 35678 35679
spec 8249 142 8250
spec 35680 1 35681
subst 35669 10394 35670 35677 35682
subst 35669 35670 35664 35671 35683
= 35665 13
spec 9623 5 9624
refl 10444
law 35687
subst 35685 4883 10974 35686 35688
subst 35667 35195 35664 35684 35689
subst 35666 10444 35664 35690 35688
+ 142 13
+ 506 4826
= 35693 1
+ 5 27309
= 35695 8
refl 35565
law 35697
subst 35696 4883 10974 35686 35698
spec 9663 1 9664
spec 9615 5 35700
subst 35694 35565 35664 35699 35701
= 35658 1708
refl 10393
law 35704
subst 35703 8 13 8222 35705
subst 35659 35692 35664 35702 35706
subst 35659 35664 10444 35691 35707
subst 35660 4883 127 35663 35708
subst 35659 128 17 35251 35709
mp 35656 35657 35710
intro 35711
mp 18271 3915 35712
intro 35713
gen 35714
mp 131 3915 35715
intro 35716
dne 35717
mp 1693 3915 35718
intro 35719
gen 35720
mp 131 3915 35721
intro 35722
dne 35723
intro 35724
intro 35725
gen 35726
gen 35727
gen 35728
mp 141 35655 35729
intro 35730
= 4979 1
spec 121 0 3915
= 4981 1
subst 35734 5 1 3915 4985
mp 35732 35733 35735
intro 35736
intro 35737
gen 35738
gen 35739
mp 126 35731 35740
intro 35741
= 3469 208
spec 115 51 3915
= 1 6
subst 35745 208 249 24916 34998
subst 24897 249 208 35746 24895
mp 35743 35744 35747
intro 35748
gen 35749
mp 118 35742 35750
intro 35751
spec 110 1 3915
mp 3 35753 17999
intro 35754
gen 35755
mp 113 35752 35756
intro 35757
= 7106 1
spec 105 0 3915
mp 35759 35760 7115
intro 35761
gen 35762
mp 108 35758 35763
intro 35764
* 1 0
= 35766 0
spec 100 0 3915
mul0 1
law 35769
mp 35767 35768 35770
intro 35771
gen 35772
mp 103 35765 35773
intro 35774
spec 95 1 3915
mp 56 35776 10936
intro 35777
gen 35778
mp 98 35775 35779
intro 35780
spec 90 51 3915
mp 53 35782 29806
intro 35783
gen 35784
mp 93 35781 35785
intro 35786
* 69 208
* 17 236
= 35788 35789
imp 84 35790
all 35791
* 59 0
* 5 35766
= 35793 35794
ind 84
* 69 0
= 35797 1
= 7162 70
= 1 34074
refl 35766
law 35801
subst 35800 35766 0 35770 35802
refl 34074
law 35804
subst 35799 0 35766 35803 35805
= 1 7162
mul0 5
law 35808
subst 35807 34074 0 35809 35805
subst 5075 34074 35794 35806 35810
mul0 59
law 35812
subst 35798 0 35794 35811 35813
mp 35795 35796 35814
* 309 6
= 35816 1
+ 82 69
* 309 5
+ 35819 309
= 35820 1
+ 83 69
+ 32690 309
= 35823 1
+ 59 5
* 17 35825
+ 69 17
* 127 35827
= 35828 420
= 1 34593
mulS 5 1
law 35831
refl 236
law 35833
subst 35830 236 35825 35832 35834
refl 35826
law 35836
subst 35829 35825 236 35835 35837
= 1 35828
* 127 284
+ 32690 420
= 35840 35841
spec 10276 59 10277
spec 35842 5 35843
subst 35839 35826 35822 35844 35837
subst 35824 35826 35789 35838 35845
= 35820 31879
refl 35818
law 35848
subst 35847 82 83 3915 35849
subst 35821 35822 35789 35846 35850
mulS 69 1
law 35852
subst 35817 35818 35789 35851 35853
intro 35854
gen 35855
mp 35792 35815 35856
gen 35857
gen 35858
mp 87 35787 35859
intro 35860
* 2654 5
= 35862 1
* 1 18
* 5 2654
= 35865 1
+ 1729 64
+ 12025 12015
= 35868 1
+ 70 64
+ 163 12015
= 35871 3708
spec 66 1 3915
spec 65 5 35873
refl 35870
law 35875
subst 35872 64 59 35874 35876
= 35868 34671
spec 65 17 35873
refl 35867
law 35880
subst 35878 1729 70 35879 35881
subst 35869 35870 77 35877 35882
* 5 128
+ 12025 59
= 35884 35885
spec 73 17 29798
spec 35886 5 35887
subst 35866 35867 77 35883 35888
* 2654 1
* 1 2654
= 35890 35891
spec 66 18 3915
spec 35892 1 35893
subst 35863 35864 77 35889 35894
gen 35895
gen 35896
gen 35897
mp 81 35861 35898
intro 35899
* 17 34796
+ 69 235
= 35901 35902
imp 72 35903
all 35904
* 5 7106
+ 59 34074
= 35906 35907
ind 72
* 17 4979
= 35910 1
= 69 1
+ 59 0
+ 69 0
= 35914 284
refl 35913
law 35916
subst 35915 0 34074 35810 35917
= 1 35914
add0 59
law 35920
subst 35919 35913 59 35921 35917
subst 35912 35913 35907 35918 35922
= 35910 70
refl 35906
law 35925
subst 35924 7106 1 7115 35926
subst 35911 59 35907 35923 35927
mp 35908 35909 35928
* 127 34811
= 35930 1
* 17 9
* 127 34809
= 35933 1
+ 68 17
* 127 18
+ 35936 127
= 35937 1
+ 71 17
+ 309 163
+ 35940 127
= 35941 1
+ 70 17
+ 69 35943
+ 163 127
+ 309 35945
= 35946 310
mulS 17 1
law 35948
subst 34514 235 35943 35949 34516
refl 35944
law 35951
subst 35947 35943 235 35950 35952
+ 35940 1
+ 309 3708
= 35954 35955
+ 13653 1
+ 2336 8
= 35957 35958
all 35959
spec 23 69 3915
spec 35960 70 35961
spec 35956 17 35962
subst 35942 35944 35902 35953 35963
= 35937 3397
refl 35935
law 35966
subst 35965 68 71 3915 35967
subst 35938 35939 35902 35964 35968
mulS 17 8
law 35970
subst 35934 35935 35902 35969 35971
= 35930 420
refl 35901
law 35974
subst 35973 34796 9 34814 35975
subst 35931 35932 35902 35972 35976
intro 35977
gen 35978
mp 35905 35929 35979
gen 35980
gen 35981
mp 75 35900 35982
intro 35983
= 236 33539
imp 65 35985
all 35986
= 35766 48
ind 65
= 34074 1
subst 5740 48 0 5738 5742
subst 35990 0 48 35991 35770
mp 35988 35989 35992
= 34593 1
= 35827 1
+ 64 5
= 1 26979
spec 62 1 3915
spec 61 5 35998
refl 33539
law 36000
subst 35997 33539 35996 35999 36001
= 35827 42
refl 35825
law 36004
subst 36003 59 64 3915 36005
subst 35995 35996 33539 36002 36006
subst 35994 35825 33539 36007 35832
intro 36008
gen 36009
mp 35987 35993 36010
gen 36011
mp 67 35984 36012
intro 36013
* 6 208
+ 236 208
= 36015 36016
imp 61 36017
all 36018
+ 35766 0
= 34239 36020
ind 61
= 34243 1
+ 34074 0
= 1 36024
add0 35766
law 36026
refl 36020
law 36028
subst 36025 36020 35766 36027 36029
subst 5075 35766 36020 36030 35803
subst 36023 0 36020 36031 34247
mp 36021 36022 36032
* 183 6
= 36034 1
+ 377 183
= 36036 1
+ 60 6
+ 69 5
+ 36039 183
= 36040 1
+ 60 5
s 36042
+ 36039 17
s 36044
= 36045 1
+ 35825 1
s 36047
+ 35827 5
s 36049
= 36050 1
+ 35825 208
+ 35827 6
= 36053 35022
refl 36052
law 36055
subst 36054 35825 236 35835 36056
= 1 36053
addS 35825 1
law 36059
subst 36058 36052 36048 36060 36056
subst 36051 36052 36016 36057 36061
= 36045 208
+ 36039 1
+ 284 5
= 36064 36065
+ 583 1
+ 310 5
= 36067 36068
all 36069
spec 29 59 3915
spec 36070 1 36071
spec 36066 5 36072
refl 36043
law 36074
subst 36063 36042 36047 36073 36075
subst 36046 36048 36016 36062 36076
addS 60 5
law 36078
subst 36041 36043 36016 36077 36079
= 36036 7051
subst 36081 58 60 3915 34366
subst 36037 36038 36016 36080 36082
mulS 6 1
law 36084
subst 36035 34364 36016 36083 36085
intro 36086
gen 36087
mp 36019 36033 36088
gen 36089
mp 63 36014 36090
intro 36091
* 51 208
= 36093 208
imp 56 36094
all 36095
* 51 0
= 36097 0
ind 56
mul0 51
law 36100
mp 36098 36099 36101
* 51 6
= 36103 1
+ 55 51
+ 343 51
= 36106 1
+ 55 0
s 36108
+ 343 0
s 36110
= 36111 1
subst 24909 55 1 3915 24911
= 36111 208
add0 55
law 36115
refl 36109
law 36117
subst 36114 36108 55 36116 36118
subst 36112 24884 208 36113 36119
addS 55 0
law 36121
subst 36107 36109 208 36120 36122
mulS 51 1
law 36124
subst 36104 36105 208 36123 36125
intro 36126
gen 36127
mp 36096 36102 36128
mp 57 36092 36129
intro 36130
= 29746 1
+ 35766 1
+ 34074 5
= 36134 1
= 36134 13
refl 36133
law 36137
subst 36136 35766 0 35770 36138
subst 36135 2 1 17999 36139
mulS 1 0
law 36141
subst 36132 36133 1 36140 36142
gen 36143
mp 54 36131 36144
intro 36145
* 0 208
= 36147 0
imp 49 36148
all 36149
* 0 0
= 36151 0
ind 49
mul0 0
law 36154
mp 36152 36153 36155
* 0 6
= 36157 1
+ 48 0
+ 5739 0
= 36160 1
add0 48
law 36162
subst 36161 48 0 3915 36163
mulS 0 1
law 36165
subst 36158 36159 0 36164 36166
intro 36167
gen 36168
mp 36150 36156 36169
mp 50 36146 36170
intro 36171
= 128 25
imp 36173 12710
= 143 8
imp 36175 13898
all 36176
spec 40 17 3915
spec 36177 5 36178
spec 36174 1 36179
= 150 1
= 6027 1
spec 14 5 24894
subst 36182 13 8 36183 3915
subst 36181 42 8 36184 19329
mp 36 36180 36185
intro 36186
gen 36187
gen 36188
gen 36189
mp 47 36172 36190
intro 36191
+ 17 208
= 36193 34796
imp 36194 37
imp 38 36195
all 36196
= 4979 7106
imp 36198 119
ind 38
subst 35734 7106 1 7115 3915
subst 2351 4979 1 36201 35037
intro 36202
mp 36199 36200 36203
= 35069 9
inj 25 8
law 36206
+ 127 6
= 36208 1
subst 36209 34796 9 34814 3915
= 1 36208
addS 17 1
law 36212
refl 36193
law 36214
subst 36211 36193 35069 36213 36215
subst 35071 36193 9 36210 36216
mp 36205 36207 36217
mp 36 3915 36218
intro 36219
intro 36220
gen 36221
mp 36197 36204 36222
gen 36223
gen 36224
mp 41 36192 36225
intro 36226
+ 127 18
= 36228 1
+ 2654 5
= 36230 1
+ 4833 1
= 36232 30366
spec 8249 17 8250
spec 36233 1 36234
= 36230 13
spec 10357 5 10358
refl 19
law 36238
subst 36236 18 4826 36237 36239
subst 36231 8183 31 36235 36240
= 1 36230
+ 2654 1
= 36243 30365
spec 10446 5 10447
spec 36244 1 36245
subst 36242 19 20 36246 36239
subst 36229 19 31 36241 36247
gen 36248
gen 36249
gen 36250
mp 35 36227 36251
intro 36252
+ 17 13
+ 150 17
= 1 36255
spec 10446 1 10447
spec 8248 5 36257
refl 26
law 36259
subst 36256 26 36254 36258 36260
= 36228 128
refl 20
law 36263
subst 36262 8 13 8222 36264
subst 36229 36254 26 36261 36265
subst 36231 20 26 36266 36246
gen 36267
gen 36268
gen 36269
mp 30 36253 36270
intro 36271
+ 18 208
+ 17 34796
= 36273 36274
imp 21 36275
all 36276
+ 8 0
+ 5 7106
= 36278 36279
ind 21
+ 18 0
= 36282 1
= 18 25
subst 36284 1 7106 7118 14823
add0 8
law 36286
subst 36283 8 36279 36285 36287
mp 36280 36281 36288
+ 2654 6
= 36290 1
s 19
s 36230
= 36293 1
s 20
s 36228
= 36296 1
+ 17 9
+ 127 34809
= 36299 128
refl 36298
law 36301
subst 36300 9 34796 34817 36302
= 1 36299
addS 17 8
law 36305
subst 36304 36298 36295 36306 36302
subst 36297 36298 36274 36303 36307
= 36293 208
refl 36292
law 36310
subst 36309 19 20 3915 36311
subst 36294 36295 36274 36308 36312
addS 18 1
law 36314
subst 36291 36292 36274 36313 36315
intro 36316
gen 36317
mp 36277 36289 36318
gen 36319
gen 36320
mp 24 36272 36321
intro 36322
= 34796 32062
imp 14 36324
all 36325
= 7106 2
ind 14
= 1 19782
refl 2
law 36330
subst 36329 2 1 17999 36331
subst 35732 1 2 36332 7115
mp 36327 36328 36333
= 1 32065
spec 11 1 3915
spec 10 5 36336
subst 36335 32062 4867 36337 32094
= 34809 208
refl 9
law 36340
subst 36339 8 13 3915 36341
subst 34810 4867 32062 36338 36342
subst 35033 9 32062 36343 34814
intro 36344
gen 36345
mp 36326 36334 36346
gen 36347
mp 16 36323 36348
intro 36349
+ 6 208
s 34796
= 36351 36352
imp 10 36353
all 36354
+ 208 0
= 36356 24898
ind 10
+ 6 0
= 36359 1
subst 34979 1 7106 7118 34998
add0 208
law 36362
subst 36360 208 24898 36361 36363
mp 36357 36358 36364
+ 183 6
= 36366 1
s 7
s 32068
= 36369 1
s 9
s 34809
= 36372 208
refl 36371
law 36374
subst 36373 9 34796 34817 36375
= 36369 208
refl 36368
law 36378
subst 36377 7 9 3915 36379
subst 36370 36371 36352 36376 36380
addS 6 1
law 36382
subst 36367 36368 36352 36381 36383
intro 36384
gen 36385
mp 36355 36365 36386
gen 36387
mp 12 36350 36388
intro 36389
+ 0 208
= 36391 208
imp 3 36392
all 36393
+ 0 0
= 36395 0
ind 3
mp 36396 36397 5391
+ 0 6
= 36399 1
s 2
s 19782
= 36402 208
refl 36401
law 36404
subst 36403 2 1 3915 36405
addS 0 1
law 36407
subst 36400 36401 208 36406 36408
intro 36409
gen 36410
mp 36394 36398 36411
mp 4 36390 36412"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 11
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 6
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 8
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 7
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 8
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 2
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 11
theorem result20 : part20.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part20.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 11 result13
    (link Peanis.Theory.pa target part13.rest 6 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 7 result16
    (link Peanis.Theory.pa target part16.rest 8 result17
    (link Peanis.Theory.pa target part17.rest 6 result18
    (link Peanis.Theory.pa target part18.rest 2 result19
    (link Peanis.Theory.pa target part19.rest 11 result20 bodyOk)))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)))))))))) :=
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
