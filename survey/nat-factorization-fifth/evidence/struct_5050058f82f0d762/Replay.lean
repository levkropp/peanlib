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
v n6
= 27 0
v n4
= 29 0
imp 28 30
+ 1 3
v n7
= 32 33
imp 34 7
all 35
imp 36 7
s 11
+ 38 3
v n8
= 39 40
imp 41 7
all 42
imp 43 7
v n5
* 33 45
+ 46 3
= 47 27
imp 48 7
imp 44 49
imp 50 7
imp 51 7
all 52
imp 53 7
imp 37 54
imp 55 7
imp 31 56
imp 57 7
* 1 11
s 59
= 4 60
imp 61 7
all 62
imp 63 7
* 3 60
+ 65 1
= 5 66
imp 67 7
all 68
imp 69 7
imp 70 7
imp 64 71
imp 72 7
s 5
+ 74 3
v n11
v n9
* 76 77
= 75 78
imp 79 7
all 80
imp 81 7
* 74 13
s 83
= 39 84
imp 85 7
all 86
imp 87 7
* 3 84
+ 89 11
= 29 90
imp 91 7
all 92
imp 93 7
imp 94 7
imp 88 95
imp 96 7
* 74 11
s 98
+ 99 3
s 74
* 101 13
s 102
= 100 103
imp 104 7
all 105
imp 106 7
* 3 103
+ 108 98
= 29 109
imp 110 7
all 111
imp 112 7
imp 113 7
imp 107 114
imp 115 7
imp 97 116
imp 82 117
all 118
all 119
s 27
+ 121 3
* 77 33
s 123
* 124 11
s 125
= 122 126
imp 127 7
all 128
imp 129 7
* 3 126
+ 131 27
= 5 132
imp 133 7
all 134
imp 135 7
imp 136 7
imp 130 137
imp 138 7
imp 139 7
imp 120 140
imp 141 7
imp 142 7
imp 73 143
imp 144 7
imp 145 7
all 146
imp 147 7
imp 148 7
all 149
imp 150 7
+ 40 3
= 152 1
imp 153 7
all 154
imp 155 7
= 13 0
imp 156 157
imp 30 157
= 75 77
imp 160 7
all 161
imp 162 7
v n13
* 11 164
s 165
+ 166 3
= 167 103
imp 168 7
all 169
imp 170 7
+ 108 165
= 29 172
imp 173 7
all 174
imp 175 7
imp 176 7
imp 171 177
imp 178 7
imp 97 179
imp 163 180
all 181
all 182
s 13
+ 184 3
s 33
* 186 11
s 187
= 185 188
imp 189 7
all 190
imp 191 7
* 3 188
+ 193 13
= 5 194
imp 195 7
all 196
imp 197 7
imp 198 7
imp 192 199
imp 200 7
imp 201 7
imp 183 202
imp 203 7
imp 204 7
imp 73 205
imp 206 7
imp 207 7
all 208
imp 209 7
imp 210 7
all 211
imp 212 7
* 3 11
= 214 45
imp 215 7
imp 213 216
imp 217 7
imp 218 7
all 219
imp 220 7
= 4 40
imp 222 7
all 223
imp 224 7
imp 30 7
* 40 3
= 227 11
imp 228 7
all 229
imp 230 7
imp 231 7
imp 226 232
imp 225 233
imp 234 7
imp 221 235
imp 236 7
imp 237 7
imp 159 238
imp 239 7
imp 240 7
imp 158 241
imp 242 7
imp 243 7
all 244
imp 245 7
v n10
= 75 247
imp 248 7
all 249
imp 250 7
imp 251 117
all 252
all 253
s 29
+ 255 3
s 40
* 257 11
s 258
= 256 259
imp 260 7
all 261
imp 262 7
* 3 259
+ 264 29
= 5 265
imp 266 7
all 267
imp 268 7
imp 269 7
imp 263 270
imp 271 7
imp 272 7
imp 254 273
imp 274 7
imp 275 7
imp 73 276
imp 277 7
imp 278 7
all 279
imp 280 7
imp 281 7
all 282
imp 283 7
= 11 0
imp 156 285
= 5 0
imp 287 285
= 75 33
imp 289 7
all 290
imp 291 7
imp 292 180
all 293
all 294
s 45
* 296 11
s 297
= 185 298
imp 299 7
all 300
imp 301 7
* 3 298
+ 303 13
= 5 304
imp 305 7
all 306
imp 307 7
imp 308 7
imp 302 309
imp 310 7
imp 311 7
imp 295 312
imp 313 7
imp 314 7
imp 73 315
imp 316 7
imp 317 7
all 318
imp 319 7
imp 320 7
all 321
imp 322 7
= 214 13
imp 324 7
imp 323 325
imp 326 7
imp 327 7
all 328
imp 329 7
imp 287 7
imp 331 232
imp 225 332
imp 333 7
imp 330 334
imp 335 7
imp 336 7
imp 288 337
imp 338 7
imp 339 7
imp 286 340
imp 341 7
imp 342 7
all 343
imp 344 7
= 5 3
imp 345 346
imp 284 347
imp 246 348
imp 151 349
imp 58 350
all 351
all 352
all 353
all 354
all 355
imp 26 356
all 357
all 358"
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
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 212
all 251
= 246 6
imp 253 89
all 254
imp 255 89
all 256
s 127
= 7 258
imp 259 89
all 260
imp 261 89
* 258 1
+ 263 5
= 264 17
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 271 89
all 272
imp 273 89
all 274
all 275
= 7 127
imp 277 89
all 278
imp 279 89
+ 69 1
= 281 127
imp 282 89
imp 280 283
imp 284 89
imp 285 89
all 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 250 291
all 292
all 293
= 17 0
= 1 127
imp 295 296
= 246 127
imp 298 89
all 299
imp 300 89
* 127 1
+ 302 5
= 303 142
imp 304 89
all 305
imp 306 89
imp 307 89
imp 280 308
imp 309 89
imp 301 310
imp 311 89
imp 297 312
imp 313 89
imp 285 314
all 315
all 316
all 317
all 318
= 5 0
= 1 17
imp 320 321
= 246 17
imp 323 89
all 324
imp 325 89
= 7 17
imp 327 89
all 328
imp 329 89
+ 70 5
= 331 127
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 326 338
imp 339 89
imp 322 340
imp 341 89
imp 342 89
all 343
imp 344 89
all 345
all 346
s 51
+ 348 1
* 51 5
s 350
= 349 351
imp 352 89
all 353
imp 354 89
* 1 351
+ 356 51
= 17 357
imp 358 89
all 359
imp 360 89
imp 361 89
imp 355 362
imp 363 89
= 184 0
imp 365 89
all 366
imp 367 89
* 183 127
s 369
= 7 370
imp 371 89
all 372
imp 373 89
* 1 370
+ 375 5
= 142 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
v n5
* 5 384
s 385
+ 386 1
s 183
* 388 127
s 389
= 387 390
imp 391 89
all 392
imp 393 89
* 1 390
+ 395 385
= 142 396
imp 397 89
all 398
imp 399 89
imp 400 89
imp 394 401
imp 402 89
imp 383 403
imp 368 404
all 405
all 406
imp 364 89
imp 407 408
imp 409 89
imp 410 89
imp 364 411
imp 412 89
imp 413 89
all 414
imp 415 89
imp 416 89
all 417
imp 418 89
all 419
= 246 69
imp 421 89
all 422
imp 423 89
imp 250 424
imp 326 425
all 426
all 427
= 302 17
imp 429 89
all 430
imp 431 89
= 302 69
imp 433 89
all 434
imp 435 89
imp 432 436
all 437
all 438
all 439
imp 188 123
all 441
all 442
= 25 69
imp 444 89
all 445
imp 446 89
imp 250 447
all 448
all 449
= 8 127
imp 451 89
all 452
imp 453 89
= 59 17
imp 455 89
all 456
imp 457 89
imp 454 458
imp 250 459
all 460
imp 136 89
imp 461 462
imp 463 89
imp 464 89
imp 250 465
imp 466 89
imp 467 89
all 468
imp 469 89
all 470
all 471
* 370 1
+ 473 5
= 474 142
imp 475 89
all 476
imp 477 89
imp 478 89
imp 374 479
imp 480 89
imp 481 383
all 482
all 483
all 484
all 485
imp 383 89
all 487
imp 488 89
all 489
all 490
all 491
* 5 5
* 5 493
s 494
= 58 495
imp 496 89
all 497
imp 498 89
imp 250 499
all 500
* 127 17
* 502 59
* 163 70
= 503 504
all 505
all 506
all 507
all 508
= 246 142
imp 510 89
all 511
imp 512 89
= 8 142
imp 514 89
all 515
imp 516 89
= 59 384
imp 518 89
all 519
imp 520 89
imp 517 521
imp 250 522
all 523
= 25 127
imp 525 89
all 526
imp 527 89
* 183 384
s 529
* 530 5
* 258 384
s 532
* 533 1
s 534
= 531 535
imp 536 89
all 537
imp 538 89
imp 539 89
all 540
imp 541 89
imp 330 542
imp 528 543
imp 524 544
imp 513 545
all 546
all 547
all 548
all 549
s 70
* 5 551
+ 552 1
* 17 553
s 554
s 69
* 556 551
= 555 557
all 558
all 559
all 560
= 59 127
imp 562 89
all 563
imp 564 89
imp 219 565
imp 250 566
all 567
* 6 142
s 569
* 570 1
* 258 142
s 572
* 573 17
s 574
= 571 575
imp 576 89
all 577
imp 578 89
imp 280 579
all 580
imp 581 89
all 582
imp 583 89
imp 568 584
imp 326 585
all 586
all 587
s 263
+ 502 5
* 589 590
+ 17 591
* 1 590
+ 593 17
* 594 258
+ 595 5
= 592 596
all 597
all 598
all 599
all 600
= 184 573
imp 602 89
all 603
imp 604 89
* 1 573
+ 606 17
= 384 607
imp 608 89
all 609
imp 610 89
imp 611 89
imp 605 612
imp 613 89
* 573 1
= 615 5
imp 616 89
all 617
imp 618 89
+ 384 5
= 620 607
imp 621 89
all 622
imp 623 89
imp 624 89
imp 605 625
imp 626 89
imp 619 627
imp 614 628
all 629
all 630
all 631
all 632
all 633
= 59 142
imp 635 89
all 636
imp 637 89
imp 454 638
imp 250 639
all 640
= 5 607
imp 642 89
all 643
imp 644 89
imp 645 89
imp 605 646
imp 647 89
= 184 384
imp 649 89
all 650
imp 651 89
v n6
* 183 653
s 654
= 7 655
imp 656 89
all 657
imp 658 89
v n7
* 1 655
+ 661 5
= 660 662
imp 663 89
all 664
imp 665 89
imp 666 89
imp 659 667
imp 668 89
= 127 662
imp 670 89
all 671
imp 672 89
imp 673 89
imp 659 674
imp 675 89
imp 669 676
imp 652 677
all 678
all 679
imp 680 89
imp 648 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 454 686
imp 641 687
imp 301 688
all 689
all 690
all 691
all 692
imp 383 517
all 694
all 695
all 696
all 697
imp 215 330
all 699
all 700
s 142
+ 702 1
s 384
= 703 704
imp 705 89
all 706
imp 707 89
* 702 5
+ 709 127
= 710 384
* 702 1
+ 712 17
= 713 384
imp 714 219
imp 711 715
imp 708 716
all 717
all 718
all 719
all 720
all 721
all 722
= 184 258
imp 724 89
all 725
imp 726 89
+ 263 17
= 728 142
imp 729 89
all 730
imp 731 89
imp 732 89
imp 727 733
imp 734 89
= 264 142
imp 736 89
all 737
imp 738 89
imp 739 89
imp 262 740
imp 741 89
imp 742 119
imp 735 743
all 744
all 745
all 746
all 747
imp 383 481
all 749
all 750
all 751
all 752
= 7 573
imp 754 89
all 755
imp 756 89
+ 606 5
= 384 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 757 763
imp 764 89
imp 765 119
imp 614 766
all 767
all 768
all 769
all 770
all 771
= 143 5
imp 773 89
all 774
imp 775 89
* 183 142
s 777
= 7 778
imp 779 89
all 780
imp 781 89
* 1 778
+ 783 5
= 127 784
imp 785 89
all 786
imp 787 89
imp 788 89
imp 782 789
imp 790 89
imp 669 791
imp 652 792
all 793
all 794
imp 795 89
all 796
imp 797 89
imp 776 798
imp 461 799
imp 250 800
all 801
all 802
all 803
all 804
+ 258 1
s 709
= 806 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 127
= 17 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 184 653
imp 821 89
all 822
imp 823 89
* 183 660
s 825
= 7 826
imp 827 89
all 828
imp 829 89
v n8
* 1 826
+ 832 5
= 831 833
imp 834 89
all 835
imp 836 89
imp 837 89
imp 830 838
imp 839 89
imp 840 383
imp 824 841
all 842
all 843
imp 844 89
imp 820 845
imp 846 89
imp 847 89
all 848
imp 849 89
imp 850 89
all 851
imp 852 89
all 853
all 854
all 855
all 856
* 183 831
s 858
= 7 859
imp 860 89
all 861
imp 862 89
v n9
* 1 859
+ 865 5
= 864 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 863 871
imp 872 89
imp 873 669
imp 652 874
all 875
all 876
= 184 127
imp 878 89
all 879
imp 880 89
= 384 784
imp 882 89
all 883
imp 884 89
imp 885 89
imp 782 886
imp 887 89
imp 888 669
imp 881 889
imp 877 890
all 891
all 892
all 893
all 894
all 895
all 896
all 897
* 5 660
s 899
+ 900 1
= 901 390
imp 902 89
all 903
imp 904 89
+ 395 899
= 142 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 905 911
imp 912 89
imp 383 913
imp 824 914
all 915
all 916
imp 820 89
imp 917 918
imp 919 89
imp 920 89
imp 364 921
imp 922 89
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
s 653
= 184 930
imp 931 89
all 932
imp 933 89
imp 934 914
all 935
all 936
* 127 384
s 938
+ 939 1
s 702
* 941 5
s 942
= 940 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 938
= 17 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
imp 956 89
imp 937 957
imp 958 89
imp 959 89
imp 364 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 929 968
all 969
all 970
all 971
imp 929 89
all 973
imp 974 89
all 975
all 976
= 70 5
imp 978 89
all 979
imp 980 89
= 302 5
imp 982 89
all 983
imp 984 89
imp 981 985
imp 432 986
all 987
all 988
all 989
* 5 653
s 991
+ 992 1
= 993 390
imp 994 89
all 995
imp 996 89
+ 395 991
= 142 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 383 1005
imp 368 1006
all 1007
all 1008
= 806 351
imp 1010 89
all 1011
imp 1012 89
+ 356 127
= 17 1014
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1013 1019
imp 1020 89
imp 1021 89
imp 1009 1022
imp 1023 89
imp 1024 89
imp 364 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
= 1 51
imp 1033 1034
all 1035
all 1036
= 806 943
imp 1038 89
all 1039
imp 1040 89
+ 948 127
= 17 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1041 1047
imp 1048 89
imp 1049 89
imp 937 1050
imp 1051 89
imp 1052 89
imp 364 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
= 184 660
imp 1062 89
all 1063
imp 1064 89
* 5 831
s 1066
+ 1067 1
= 1068 390
imp 1069 89
all 1070
imp 1071 89
+ 395 1066
= 142 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 383 1080
imp 1065 1081
all 1082
all 1083
* 704 5
s 1085
= 806 1086
imp 1087 89
all 1088
imp 1089 89
* 1 1086
+ 1091 127
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1090 1097
imp 1098 89
imp 1099 89
imp 1084 1100
imp 1101 89
imp 1102 89
imp 364 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
* 1 127
= 5 1112
imp 1113 89
imp 1111 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1061 1119
all 1120
all 1121
all 1122
= 703 1086
imp 1124 89
all 1125
imp 1126 89
+ 1091 142
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1127 1133
imp 1134 89
imp 1135 89
imp 1084 1136
imp 1137 89
imp 1138 89
imp 364 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1111 119
imp 1147 1148
all 1149
all 1150
all 1151
all 1152
* 5 864
s 1154
+ 1155 1
= 1156 390
imp 1157 89
all 1158
imp 1159 89
+ 395 1154
= 142 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1160 1166
imp 1167 89
imp 383 1168
imp 824 1169
all 1170
all 1171
imp 1172 918
imp 1173 89
imp 1174 89
imp 364 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
+ 831 653
= 184 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 1169
all 1189
all 1190
* 384 127
s 1192
+ 1193 1
+ 653 142
s 1195
* 1196 5
s 1197
= 1194 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 1192
= 17 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1211 89
imp 1191 1212
imp 1213 89
imp 1214 89
imp 364 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1183 1223
all 1224
all 1225
imp 929 1226
all 1227
all 1228
all 1229
= 184 831
imp 1231 89
all 1232
imp 1233 89
imp 1234 1169
all 1235
all 1236
* 930 5
s 1238
= 703 1239
imp 1240 89
all 1241
imp 1242 89
* 1 1239
+ 1244 142
= 17 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1243 1250
imp 1251 89
imp 1252 89
imp 1237 1253
imp 1254 89
imp 1255 89
imp 364 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1065 1169
all 1265
all 1266
imp 1267 1100
imp 1268 89
imp 1269 89
imp 364 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 981
imp 1264 1279
imp 147 1280
all 1281
all 1282
all 1283
all 1284
all 1285
imp 295 89
* 502 1
= 1288 163
imp 1289 89
all 1290
imp 1291 89
imp 1292 981
imp 1287 1293
all 1294
all 1295
all 1296
= 349 384
imp 1298 89
all 1299
imp 1300 89
v n10
* 5 1302
s 1303
+ 1304 1
= 1305 390
imp 1306 89
all 1307
imp 1308 89
+ 395 1303
= 142 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1309 1315
imp 1316 89
imp 383 1317
imp 1065 1318
all 1319
all 1320
imp 1321 1100
imp 1322 89
imp 1323 89
imp 364 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
= 64 127
imp 1332 1333
all 1334
* 384 1
= 1336 5
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
= 184 864
imp 1342 89
all 1343
imp 1344 89
imp 1345 1318
all 1346
all 1347
s 660
* 1349 5
s 1350
= 806 1351
imp 1352 89
all 1353
imp 1354 89
* 1 1351
+ 1356 127
= 17 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1355 1362
imp 1363 89
imp 1364 89
imp 1348 1365
imp 1366 89
imp 1367 89
imp 364 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 638
all 1377
= 143 17
imp 1379 89
all 1380
imp 1381 89
imp 1378 1382
imp 1382 1378
imp 1384 89
imp 1383 1385
imp 1386 89
imp 1341 1387
imp 1335 1388
imp 1287 1389
imp 1301 1390
all 1391
all 1392
all 1393
all 1394
all 1395
+ 384 1
= 1397 51
imp 1398 89
all 1399
imp 1400 89
imp 1401 295
= 127 0
imp 1403 295
imp 1234 1318
all 1405
all 1406
= 806 1239
imp 1408 89
all 1409
imp 1410 89
+ 1244 127
= 17 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1411 1417
imp 1418 89
imp 1419 89
imp 1407 1420
imp 1421 89
imp 1422 89
imp 364 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
* 1 17
= 1432 142
imp 1433 89
imp 1431 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1403 89
= 1336 17
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1440 1445
imp 1301 1446
imp 1447 89
imp 1439 1448
imp 1449 89
imp 1450 89
imp 1404 1451
imp 1452 89
imp 1453 89
imp 1402 1454
imp 1455 89
imp 1278 1333
imp 1456 1457
all 1458
all 1459
all 1460
all 1461
all 1462
= 143 51
imp 1464 89
all 1465
imp 1466 89
imp 1467 320
imp 295 320
imp 1333 89
imp 1278 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
= 349 142
imp 1476 89
all 1477
imp 1478 89
* 142 1
= 1480 5
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1287 1485
imp 1479 1486
imp 1487 89
imp 1475 1488
imp 1489 89
imp 1490 89
imp 1469 1491
imp 1492 89
imp 1493 89
imp 1468 1494
imp 1495 89
all 1457
imp 1496 1497
all 1498
all 1499
all 1500
all 1501
imp 1496 1487
all 1503
all 1504
all 1505
all 1506
imp 1278 638
all 1508
imp 1496 1509
all 1510
all 1511
all 1512
all 1513
= 128 51
imp 1515 89
all 1516
imp 1517 89
imp 1518 320
= 0 0
imp 1520 320
= 64 0
imp 1522 89
imp 1111 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
= 349 127
imp 1529 89
all 1530
imp 1531 89
imp 1520 89
imp 985 89
imp 1533 1534
imp 1532 1535
imp 1536 89
imp 1528 1537
imp 1538 89
imp 1539 89
imp 1521 1540
imp 1541 89
imp 1542 89
imp 1519 1543
imp 1544 89
imp 1545 320
all 1546
all 1547
all 1548
imp 1496 1468
all 1550
all 1551
all 1552
all 1553
+ 653 1
= 1555 51
imp 1556 89
all 1557
imp 1558 89
imp 1559 1403
= 142 0
imp 1561 1403
v n11
* 5 1563
s 1564
+ 1565 1
= 1566 390
imp 1567 89
all 1568
imp 1569 89
+ 395 1564
= 142 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1570 1576
imp 1577 89
imp 383 1578
imp 1345 1579
all 1580
all 1581
imp 1582 1365
imp 1583 89
imp 1584 89
imp 364 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 1112 384
imp 1594 89
imp 1593 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
= 349 653
imp 1601 89
all 1602
imp 1603 89
imp 1561 89
* 653 1
= 1606 127
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1605 1611
imp 1604 1612
imp 1613 89
imp 1600 1614
imp 1615 89
imp 1616 89
imp 1562 1617
imp 1618 89
imp 1619 89
imp 1560 1620
imp 1621 89
imp 1559 320
imp 1561 320
imp 1065 1579
all 1625
all 1626
imp 1627 1100
imp 1628 89
imp 1629 89
imp 364 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
= 64 384
imp 1639 89
imp 1638 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
= 1606 5
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1605 1650
imp 1604 1651
imp 1652 89
imp 1645 1653
imp 1654 89
imp 1655 89
imp 1624 1656
imp 1657 89
imp 1658 89
imp 1623 1659
imp 1660 89
= 127 5
imp 1661 1662
imp 1622 1663
all 1664
all 1665
all 1666
all 1667
all 1668
all 1669
= 64 142
imp 1671 89
imp 1431 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1440 1341
imp 1301 1678
imp 1679 89
imp 1677 1680
imp 1681 89
imp 1682 89
imp 1404 1683
imp 1684 89
imp 1685 89
imp 1402 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1401 320
imp 1403 320
imp 1332 1672
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 1680
imp 1699 89
imp 1700 89
imp 1693 1701
imp 1702 89
imp 1703 89
imp 1692 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 119
imp 1691 1710
all 1711
all 1712
all 1713
all 1714
imp 1034 89
imp 1716 296
imp 638 1717
all 1718
imp 1719 89
imp 1532 1720
imp 1721 89
imp 1467 295
imp 1561 295
imp 1237 1420
imp 1725 89
imp 1726 89
imp 364 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 1640
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1605 1485
imp 1479 1741
imp 1742 89
imp 1740 1743
imp 1744 89
imp 1745 89
imp 1724 1746
imp 1747 89
imp 1748 89
imp 1723 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1722 1754
imp 1722 89
imp 1756 320
imp 1757 89
imp 1755 1758
imp 1759 89
imp 1278 1640
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 1743
imp 1766 89
imp 1767 89
imp 1624 1768
imp 1769 89
imp 1770 89
imp 1468 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1722 1776
imp 1756 206
imp 1778 89
imp 1777 1779
imp 1780 89
imp 1781 119
imp 1760 1782
all 1783
all 1784
all 1785
all 1786
* 183 5
s 1788
+ 1789 1
= 1790 390
imp 1791 89
all 1792
imp 1793 89
+ 395 1788
= 142 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 383 1802
imp 368 1803
all 1804
all 1805
imp 1806 1022
imp 1807 89
imp 1808 89
imp 364 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 1034
all 1818
imp 934 1803
all 1820
all 1821
imp 1822 1050
imp 1823 89
imp 1824 89
imp 364 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1065 1803
all 1834
all 1835
imp 1836 1100
imp 1837 89
imp 1838 89
imp 364 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
* 183 1
= 5 1848
imp 1849 89
imp 1847 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1833 1855
all 1856
all 1857
imp 1836 1136
imp 1859 89
imp 1860 89
imp 364 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1847 119
imp 1869 1870
all 1871
all 1872
all 1873
imp 1345 1803
all 1875
all 1876
imp 1877 1365
imp 1878 89
imp 1879 89
imp 364 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
= 1 142
imp 1716 1889
imp 521 1890
all 1891
imp 1892 89
imp 1479 1893
imp 1894 89
imp 1401 1403
imp 320 1403
= 64 17
imp 1898 89
imp 1376 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 320 89
imp 1905 1341
imp 1301 1906
imp 1907 89
imp 1904 1908
imp 1909 89
imp 1910 89
imp 1897 1911
imp 1912 89
imp 1913 89
imp 1896 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1895 1919
imp 1895 89
imp 1921 295
imp 1922 89
imp 1920 1923
imp 1924 89
imp 1925 89
imp 1888 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 320 295
imp 1431 1899
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 1908
imp 1938 89
imp 1939 89
imp 1932 1940
imp 1941 89
imp 1942 89
imp 1402 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1895 1948
imp 1921 320
imp 1950 89
imp 1949 1951
imp 1952 89
imp 1953 89
imp 1888 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 119
imp 1931 1960
all 1961
all 1962
all 1963
all 1964
imp 1806 408
imp 1966 89
imp 1967 89
imp 364 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 824 1803
all 1977
all 1978
imp 1979 918
imp 1980 89
imp 1981 89
imp 364 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
* 702 127
s 1991
+ 1992 1
= 1993 943
imp 1994 89
all 1995
imp 1996 89
+ 948 1991
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1822 2006
imp 2007 89
imp 2008 89
imp 364 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 1990 2017
all 2018
all 2019
imp 1990 89
all 2021
imp 2022 89
all 2023
= 703 127
imp 2025 89
all 2026
imp 2027 89
s 161
+ 2029 1
= 2030 163
imp 2031 89
all 2032
imp 2033 89
imp 123 2034
imp 326 2035
imp 2028 2036
all 2037
all 2038
all 2039
all 2040
imp 1496 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
all 2047
all 2048
= 349 17
imp 2050 89
all 2051
imp 2052 89
imp 1716 321
imp 565 2054
all 2055
imp 2056 89
imp 2053 2057
imp 2058 89
imp 1111 1672
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 1440 1534
imp 1532 2065
imp 2066 89
imp 2064 2067
imp 2068 89
imp 2069 89
imp 1693 2070
imp 2071 89
imp 2072 89
imp 1519 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2059 2078
imp 2059 89
imp 2080 206
imp 2081 89
imp 2079 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
all 2087
all 2088
imp 1234 1803
all 2090
all 2091
imp 2092 1420
imp 2093 89
imp 2094 89
imp 364 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 1735 1899
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 1905 1485
imp 1479 2109
imp 2110 89
imp 2108 2111
imp 2112 89
imp 2113 89
imp 1932 2114
imp 2115 89
imp 2116 89
imp 1723 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 1722 2122
imp 2123 1758
imp 2124 89
imp 2125 89
imp 2103 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
all 2134
all 2135
imp 1661 89
all 2137
imp 2138 89
imp 2139 321
all 2140
imp 1496 2141
all 2142
all 2143
all 2144
all 2145
imp 231 89
all 2147
imp 2148 89
imp 2149 206
all 2150
imp 458 458
imp 102 2152
all 2153
imp 2154 89
imp 92 2155
imp 2156 89
imp 2157 89
imp 102 2158
imp 2159 89
all 2160
imp 565 458
imp 638 2162
all 2163
imp 2164 89
imp 458 2165
imp 2166 89
imp 2167 89
imp 565 2168
imp 2169 89
imp 638 458
imp 565 2171
all 2172
imp 2173 89
imp 565 2174
imp 2175 89
imp 2176 89
imp 458 2177
imp 2178 89
imp 2170 2179
all 2180
all 2181
all 2182
= 302 18
imp 2184 89
all 2185
imp 2186 89
imp 2187 985
imp 432 2188
all 2189
all 2190
all 2191
imp 2187 432
imp 985 2193
all 2194
all 2195
all 2196
+ 17 163
+ 0 302
= 2198 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 981
all 2207
all 2208
* 384 5
+ 142 2210
+ 127 1336
= 2211 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
+ 127 2210
+ 17 1336
= 2220 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
= 2211 2221
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2228 2235
imp 2219 2236
all 2237
all 2238
all 2239
all 2240
* 142 5
+ 127 2242
+ 17 1480
= 2243 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
+ 17 2242
+ 127 1480
= 2252 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2251 2260
all 2261
all 2262
all 2263
= 1480 127
imp 2265 89
all 2266
imp 2267 89
imp 2251 2228
imp 2268 2269
all 2270
all 2271
all 2272
all 2273
imp 981 2206
all 2275
all 2276
imp 521 458
imp 638 2278
all 2279
imp 2280 89
imp 638 2281
imp 2282 89
imp 2283 89
imp 565 2284
imp 2285 89
imp 565 2278
all 2287
imp 2288 89
imp 638 2289
imp 2290 89
imp 2291 89
imp 458 2292
imp 2293 89
imp 2286 2294
imp 2219 2295
all 2296
all 2297
all 2298
all 2299
= 7 142
imp 2301 89
all 2302
imp 2303 89
+ 502 1
= 2305 142
imp 2306 89
imp 2304 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 301 2312
imp 2313 89
imp 1469 2314
imp 2315 89
imp 285 2316
all 2317
all 2318
all 2319
all 2320
imp 320 206
imp 326 288
imp 2323 89
imp 2322 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
all 2329
all 2330
= 806 384
imp 2332 89
all 2333
imp 2334 89
* 142 127
+ 2336 17
= 2337 384
imp 2338 89
imp 2335 2339
imp 2340 89
= 7 384
imp 2342 89
all 2343
imp 2344 89
+ 2242 1
= 2346 384
imp 2347 89
imp 2345 2348
imp 2349 89
= 17 1
imp 2351 89
imp 1662 2352
imp 2353 89
imp 2350 2354
imp 2341 2355
all 2356
all 2357
all 2358
all 2359
all 2360
all 2361
imp 314 285
imp 2316 2363
imp 301 2364
all 2365
all 2366
all 2367
all 2368
imp 314 282
imp 2316 2370
all 2371
all 2372
all 2373
all 2374
+ 142 302
= 2198 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 342 2383
all 2384
all 2385
all 2386
= 5 17
imp 1403 2388
= 184 142
imp 2390 89
all 2391
imp 2392 89
+ 1480 17
= 2394 127
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
imp 513 2401
imp 2402 89
imp 2389 2403
imp 2404 89
imp 521 2171
all 2406
imp 2407 89
imp 565 2408
imp 2409 89
imp 2410 89
imp 638 2411
imp 2412 89
imp 2294 2413
imp 2405 2414
all 2415
all 2416
all 2417
all 2418
imp 2170 89
all 2420
imp 2421 89
imp 528 2422
all 2423
all 2424
all 2425
all 2422
all 2427
imp 981 1292
all 2429
all 2430
all 2431
= 302 384
imp 2433 89
all 2434
imp 2435 89
= 302 142
imp 2437 89
all 2438
imp 2439 89
= 59 653
imp 2441 89
all 2442
imp 2443 89
imp 521 638
imp 2444 2445
all 2446
imp 2447 89
imp 2440 2448
imp 2449 89
imp 2450 89
imp 2436 2451
imp 2452 89
* 17 384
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
imp 119 981
all 2477
all 2478
imp 458 1034
imp 565 2480
all 2481
= 55 17
imp 2483 89
all 2484
imp 2485 89
= 59 51
imp 2487 89
all 2488
imp 2489 89
imp 458 2490
imp 565 2491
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
imp 565 1034
imp 458 2503
all 2504
= 59 502
imp 2506 89
all 2507
imp 2508 89
imp 2509 565
imp 565 2509
imp 2511 89
imp 2510 2512
imp 2513 89
imp 2505 2514
all 2515
all 2516
all 2517
imp 638 1034
imp 458 2519
all 2520
imp 2509 458
imp 458 2509
imp 2523 89
imp 2522 2524
imp 2525 89
imp 2521 2526
all 2527
all 2528
all 2529
imp 432 89
imp 436 89
imp 1534 2532
imp 2531 2533
imp 1722 2534
all 2535
all 2536
all 2537
= 349 660
imp 2539 89
all 2540
imp 2541 89
= 59 831
imp 2543 89
all 2544
imp 2545 89
= 1 660
imp 1716 2547
imp 2546 2548
all 2549
imp 2550 89
imp 2542 2551
imp 2552 89
= 384 0
imp 2554 89
+ 660 1
= 2556 51
imp 2557 89
all 2558
imp 2559 89
imp 2560 1403
imp 2554 1403
v n12
* 5 2563
s 2564
+ 2565 1
= 2566 390
imp 2567 89
all 2568
imp 2569 89
+ 395 2564
= 142 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2570 2576
imp 2577 89
imp 383 2578
imp 1345 2579
all 2580
all 2581
imp 2582 1365
imp 2583 89
imp 2584 89
imp 364 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
= 1432 653
imp 2594 89
imp 2593 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
* 660 1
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
imp 2560 295
imp 1234 2579
all 2619
all 2620
imp 2621 1420
imp 2622 89
imp 2623 89
imp 364 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 1640
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 2601 5
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 1605 2642
imp 2542 2643
imp 2644 89
imp 2637 2645
imp 2646 89
imp 2647 89
imp 1724 2648
imp 2649 89
imp 2650 89
imp 2618 2651
imp 2652 89
+ 127 17
= 2654 0
imp 2560 2655
* 384 142
= 2657 0
imp 2658 2655
+ 864 831
= 184 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 2579
all 2665
all 2666
+ 660 653
s 2668
* 2669 5
s 2670
= 806 2671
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
imp 364 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
* 1 69
* 653 384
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
imp 1605 2724
imp 2555 2725
imp 2553 2726
all 2727
all 2728
all 2729
all 2730
all 2731
all 2732
all 2733
imp 2658 1403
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
imp 2554 295
= 64 653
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
imp 2560 320
imp 1065 2579
all 2780
all 2781
imp 2782 1100
imp 2783 89
imp 2784 89
imp 364 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 1640
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 2645
imp 2799 89
imp 2800 89
imp 1624 2801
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
imp 1905 2817
imp 1722 2818
all 2819
all 2820
all 2821
= 59 660
imp 2823 89
all 2824
imp 2825 89
= 1 653
imp 1716 2827
imp 2826 2828
all 2829
imp 2830 89
imp 1604 2831
imp 2832 89
imp 2833 2756
imp 2833 89
imp 2835 295
imp 2836 89
imp 2834 2837
imp 2838 89
imp 2833 2778
imp 2835 320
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
imp 1905 2856
all 2857
all 2858
all 2859
imp 1990 250
all 2861
all 2862
= 184 1302
imp 2864 89
all 2865
imp 2866 89
imp 2867 1803
all 2868
all 2869
s 831
* 2871 5
s 2872
= 806 2873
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
imp 364 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
= 1 384
imp 1716 2899
imp 2444 2900
all 2901
imp 2902 89
imp 1301 2903
imp 2904 89
imp 1559 1561
imp 320 1561
imp 2867 1579
all 2908
all 2909
imp 2910 2887
imp 2911 89
imp 2912 89
imp 364 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 1899
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 1905 1650
imp 1604 2927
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
imp 2942 1403
imp 2943 89
imp 2941 2944
imp 2945 89
imp 2946 89
imp 2898 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
s 1302
= 184 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 1803
all 2958
all 2959
s 2871
* 2961 5
s 2962
= 806 2963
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
imp 364 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 1593 1899
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 2929
imp 2994 89
imp 2995 89
imp 1897 2996
imp 2997 89
imp 2998 89
imp 1560 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2905 3004
imp 2942 295
imp 3006 89
imp 3005 3007
imp 3008 89
imp 3009 89
imp 2988 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
= 704 0
imp 3016 320
= 64 930
imp 3018 89
imp 1332 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3016 89
imp 3025 1341
imp 1301 3026
imp 3027 89
imp 3024 3028
imp 3029 89
imp 3030 89
imp 3017 3031
imp 3032 89
imp 3033 89
imp 1692 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 1895 3039
imp 1921 206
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
imp 981 89
imp 2044 206
all 3055
imp 3054 3056
all 3057
all 3058
imp 458 89
imp 2084 206
all 3061
imp 3060 3062
all 3063
all 3064
imp 207 123
imp 981 3066
all 3067
all 3068
= 2337 0
imp 3070 320
+ 2657 127
= 64 3072
imp 3073 89
imp 1332 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3070 89
imp 3080 1341
imp 1301 3081
imp 3082 89
imp 3079 3083
imp 3084 89
imp 3085 89
imp 3071 3086
imp 3087 89
imp 3088 89
imp 1692 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 1895 3094
imp 3095 3042
imp 3096 89
imp 3097 206
all 3098
imp 280 3099
imp 250 3100
all 3101
all 3102
all 3103
* 1302 864
+ 3105 831
= 184 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 1803
all 3111
all 3112
* 831 660
+ 3114 653
s 3115
* 3116 5
s 3117
= 806 3118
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
imp 364 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 2593 1899
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 1905 2642
imp 2542 3149
imp 3150 89
imp 3148 3151
imp 3152 89
imp 3153 89
imp 1897 3154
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
imp 3175 1803
all 3176
all 3177
s 3114
* 3179 5
s 3180
= 806 3181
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
imp 364 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 2632 1899
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 3151
imp 3212 89
imp 3213 89
imp 1932 3214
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
imp 280 3235
all 3236
all 3237
all 3238
= 660 0
imp 3240 2827
= 246 831
imp 3242 89
all 3243
imp 3244 89
= 7 831
imp 3246 89
all 3247
imp 3248 89
* 831 1
+ 3250 5
= 3251 660
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3249 3256
imp 3257 89
imp 3245 3258
imp 3259 89
imp 3241 3260
imp 3261 89
imp 3262 89
all 3263
imp 320 2547
= 331 831
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 330 3270
imp 3271 89
imp 326 3272
imp 3273 89
imp 3265 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
hyp
spec 346 384 3280
spec 3279 653 3281
v n13
* 3283 1563
= 184 3284
imp 3285 89
all 3286
imp 3287 89
imp 3288 1803
all 3289
all 3290
* 1563 864
s 3292
* 3293 5
s 3294
= 806 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 127
= 17 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
imp 3308 89
imp 3291 3309
imp 3310 89
imp 3311 89
imp 364 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
= 349 864
imp 3321 89
all 3322
imp 3323 89
= 59 1302
imp 3325 89
all 3326
imp 3327 89
= 1 864
imp 1716 3329
imp 3328 3330
all 3331
imp 3332 89
imp 3324 3333
imp 3334 89
+ 1302 1
= 3336 51
imp 3337 89
all 3338
imp 3339 89
imp 3340 2554
imp 320 2554
= 184 1563
imp 3343 89
all 3344
imp 3345 89
v n15
* 5 3347
s 3348
+ 3349 1
= 3350 390
imp 3351 89
all 3352
imp 3353 89
+ 395 3348
= 142 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3354 3360
imp 3361 89
imp 383 3362
imp 3346 3363
all 3364
all 3365
s 864
* 3367 5
s 3368
= 806 3369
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
imp 364 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 1899
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
= 349 1302
imp 3400 89
all 3401
imp 3402 89
* 1302 1
= 3404 5
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 1905 3409
imp 3403 3410
imp 3411 89
imp 3399 3412
imp 3413 89
imp 3414 89
imp 3342 3415
imp 3416 89
imp 3417 89
imp 3341 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3335 3423
imp 3335 89
imp 3425 1561
imp 3426 89
imp 3424 3427
imp 3428 89
imp 3429 89
imp 3320 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
+ 3284 653
= 184 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 1803
all 3441
all 3442
+ 3292 142
s 3444
* 3445 5
s 3446
= 806 3447
imp 3448 89
all 3449
imp 3450 89
* 1 3447
+ 3452 127
= 17 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3451 3458
imp 3459 89
imp 3460 89
imp 3443 3461
imp 3462 89
imp 3463 89
imp 364 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3340 1403
imp 1345 3363
all 3474
all 3475
imp 3476 1365
imp 3477 89
imp 3478 89
imp 364 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 1899
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 3412
imp 3493 89
imp 3494 89
imp 1897 3495
imp 3496 89
imp 3497 89
imp 3473 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3335 3503
imp 3425 295
imp 3505 89
imp 3504 3506
imp 3507 89
imp 3508 89
imp 3472 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
v n14
* 3515 2563
+ 3516 660
= 184 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 1803
all 3522
all 3523
* 2563 1302
+ 3525 384
s 3526
* 3527 5
s 3528
= 806 3529
imp 3530 89
all 3531
imp 3532 89
* 1 3529
+ 3534 127
= 17 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3533 3540
imp 3541 89
imp 3542 89
imp 3524 3543
imp 3544 89
imp 3545 89
imp 364 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
= 59 1563
imp 3555 89
all 3556
imp 3557 89
= 1 1302
imp 1716 3559
imp 3558 3560
all 3561
imp 3562 89
imp 3403 3563
imp 3564 89
+ 1563 1
= 3566 51
imp 3567 89
all 3568
imp 3569 89
imp 3570 1561
v n16
* 5 3572
s 3573
+ 3574 1
= 3575 390
imp 3576 89
all 3577
imp 3578 89
+ 395 3573
= 142 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3579 3585
imp 3586 89
imp 383 3587
imp 2867 3588
all 3589
all 3590
imp 3591 2887
imp 3592 89
imp 3593 89
imp 364 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 1899
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
= 349 1563
imp 3608 89
all 3609
imp 3610 89
* 1563 1
= 3612 5
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 1905 3617
imp 3611 3618
imp 3619 89
imp 3607 3620
imp 3621 89
imp 3622 89
imp 2907 3623
imp 3624 89
imp 3625 89
imp 3571 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3565 3631
imp 3565 89
imp 3633 1403
imp 3634 89
imp 3632 3635
imp 3636 89
imp 3637 89
imp 3554 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
= 184 3516
imp 3644 89
all 3645
imp 3646 89
imp 3647 1803
all 3648
all 3649
s 3525
* 3651 5
s 3652
= 806 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 127
= 17 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
imp 3666 89
imp 3650 3667
imp 3668 89
imp 3669 89
imp 364 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3570 295
imp 1234 3588
all 3680
all 3681
imp 3682 1420
imp 3683 89
imp 3684 89
imp 364 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 1899
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 3620
imp 3699 89
imp 3700 89
imp 1932 3701
imp 3702 89
imp 3703 89
imp 3679 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3565 3709
imp 3633 320
imp 3711 89
imp 3710 3712
imp 3713 89
imp 3714 89
imp 3678 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 2351
imp 3643 3721
* 3347 3283
+ 3723 831
= 184 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 1803
all 3729
all 3730
s 3436
* 3732 5
s 3733
= 806 3734
imp 3735 89
all 3736
imp 3737 89
* 1 3734
+ 3739 127
= 17 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3738 3745
imp 3746 89
imp 3747 89
imp 3731 3748
imp 3749 89
imp 3750 89
imp 364 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
= 59 2563
imp 3760 89
all 3761
imp 3762 89
= 1 1563
imp 1716 3764
imp 3763 3765
all 3766
imp 3767 89
imp 3611 3768
imp 3769 89
+ 2563 1
= 3771 51
imp 3772 89
all 3773
imp 3774 89
imp 3775 1403
v n17
* 5 3777
s 3778
+ 3779 1
= 3780 390
imp 3781 89
all 3782
imp 3783 89
+ 395 3778
= 142 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3784 3790
imp 3791 89
imp 383 3792
imp 1345 3793
all 3794
all 3795
imp 3796 1365
imp 3797 89
imp 3798 89
imp 364 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 1899
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
= 349 2563
imp 3813 89
all 3814
imp 3815 89
* 2563 1
= 3817 5
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 1905 3822
imp 3816 3823
imp 3824 89
imp 3812 3825
imp 3826 89
imp 3827 89
imp 1897 3828
imp 3829 89
imp 3830 89
imp 3776 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3770 3836
imp 3770 89
imp 3838 295
imp 3839 89
imp 3837 3840
imp 3841 89
imp 3842 89
imp 3759 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
= 184 3723
imp 3849 89
all 3850
imp 3851 89
imp 3852 1803
all 3853
all 3854
s 3284
* 3856 5
s 3857
= 806 3858
imp 3859 89
all 3860
imp 3861 89
* 1 3858
+ 3863 127
= 17 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3862 3869
imp 3870 89
imp 3871 89
imp 3855 3872
imp 3873 89
imp 3874 89
imp 364 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3775 295
imp 1234 3793
all 3885
all 3886
imp 3887 1420
imp 3888 89
imp 3889 89
imp 364 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 1899
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 3825
imp 3904 89
imp 3905 89
imp 1932 3906
imp 3907 89
imp 3908 89
imp 3884 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3770 3914
imp 3838 320
imp 3916 89
imp 3915 3917
imp 3918 89
imp 3919 89
imp 3883 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 119
imp 3848 3926
all 3927
= 7 864
imp 3929 89
all 3930
imp 3931 89
* 3572 3515
+ 3933 831
= 184 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 1803
all 3939
all 3940
+ 3516 653
s 3942
* 3943 5
s 3944
= 806 3945
imp 3946 89
all 3947
imp 3948 89
* 1 3945
+ 3950 127
= 17 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3949 3956
imp 3957 89
imp 3958 89
imp 3941 3959
imp 3960 89
imp 3961 89
imp 364 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
= 59 3283
imp 3971 89
all 3972
imp 3973 89
= 1 2563
imp 1716 3975
imp 3974 3976
all 3977
imp 3978 89
imp 3816 3979
imp 3980 89
+ 3283 1
= 3982 51
imp 3983 89
all 3984
imp 3985 89
imp 3986 1403
v n18
* 5 3988
s 3989
+ 3990 1
= 3991 390
imp 3992 89
all 3993
imp 3994 89
+ 395 3989
= 142 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3995 4001
imp 4002 89
imp 383 4003
imp 1345 4004
all 4005
all 4006
imp 4007 1365
imp 4008 89
imp 4009 89
imp 364 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 1899
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
= 349 3283
imp 4024 89
all 4025
imp 4026 89
* 3283 1
= 4028 5
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 1905 4033
imp 4027 4034
imp 4035 89
imp 4023 4036
imp 4037 89
imp 4038 89
imp 1897 4039
imp 4040 89
imp 4041 89
imp 3987 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 3981 4047
imp 3981 89
imp 4049 295
imp 4050 89
imp 4048 4051
imp 4052 89
imp 4053 89
imp 3970 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
= 184 3933
imp 4060 89
all 4061
imp 4062 89
imp 4063 1803
all 4064
all 4065
s 3516
* 4067 5
s 4068
= 806 4069
imp 4070 89
all 4071
imp 4072 89
* 1 4069
+ 4074 127
= 17 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4073 4080
imp 4081 89
imp 4082 89
imp 4066 4083
imp 4084 89
imp 4085 89
imp 364 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 3986 295
imp 1234 4004
all 4096
all 4097
imp 4098 1420
imp 4099 89
imp 4100 89
imp 364 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 1899
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 4036
imp 4115 89
imp 4116 89
imp 1932 4117
imp 4118 89
imp 4119 89
imp 4095 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 3981 4125
imp 4049 320
imp 4127 89
imp 4126 4128
imp 4129 89
imp 4130 89
imp 4094 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 119
imp 4059 4137
all 4138
all 4139
imp 3932 4140
= 7 1302
imp 4142 89
all 4143
imp 4144 89
* 3777 864
+ 4146 831
= 184 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 1803
all 4152
all 4153
* 3347 660
+ 4155 653
s 4156
* 4157 5
s 4158
= 806 4159
imp 4160 89
all 4161
imp 4162 89
* 1 4159
+ 4164 127
= 17 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
imp 4163 4170
imp 4171 89
imp 4172 89
imp 4154 4173
imp 4174 89
imp 4175 89
imp 364 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
= 59 3515
imp 4185 89
all 4186
imp 4187 89
= 1 3283
imp 1716 4189
imp 4188 4190
all 4191
imp 4192 89
imp 4027 4193
imp 4194 89
+ 3515 1
= 4196 51
imp 4197 89
all 4198
imp 4199 89
imp 4200 1403
v n19
* 5 4202
s 4203
+ 4204 1
= 4205 390
imp 4206 89
all 4207
imp 4208 89
+ 395 4203
= 142 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 4209 4215
imp 4216 89
imp 383 4217
imp 1345 4218
all 4219
all 4220
imp 4221 1365
imp 4222 89
imp 4223 89
imp 364 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 1899
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
= 349 3515
imp 4238 89
all 4239
imp 4240 89
* 3515 1
= 4242 5
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 1905 4247
imp 4241 4248
imp 4249 89
imp 4237 4250
imp 4251 89
imp 4252 89
imp 1897 4253
imp 4254 89
imp 4255 89
imp 4201 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4195 4261
imp 4195 89
imp 4263 295
imp 4264 89
imp 4262 4265
imp 4266 89
imp 4267 89
imp 4184 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
= 184 4146
imp 4274 89
all 4275
imp 4276 89
imp 4277 1803
all 4278
all 4279
s 4155
* 4281 5
s 4282
= 806 4283
imp 4284 89
all 4285
imp 4286 89
* 1 4283
+ 4288 127
= 17 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 4287 4294
imp 4295 89
imp 4296 89
imp 4280 4297
imp 4298 89
imp 4299 89
imp 364 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4200 295
imp 1234 4218
all 4310
all 4311
imp 4312 1420
imp 4313 89
imp 4314 89
imp 364 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 1899
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 4250
imp 4329 89
imp 4330 89
imp 1932 4331
imp 4332 89
imp 4333 89
imp 4309 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4195 4339
imp 4263 320
imp 4341 89
imp 4340 4342
imp 4343 89
imp 4344 89
imp 4308 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 119
imp 4273 4351
all 4352
all 4353
imp 4145 4354
all 4355
spec 3238 660 3280
spec 4356 384 4357
spec 4141 1 4358
mp 3259 3280 3280
intro 4360
intro 4361
mp 3261 3280 4362
intro 4363
dne 4364
= 349 831
imp 4366 89
all 4367
imp 4368 89
= 246 348
imp 4370 89
all 4371
imp 4372 89
= 349 5
imp 4374 89
all 4375
imp 4376 89
imp 4377 250
imp 4373 4378
imp 123 250
imp 326 4380
all 4381
spec 140 51 3280
spec 4382 348 4383
spec 4379 660 4384
spec 117 51 3280
mp 4373 4385 4386
= 59 864
imp 4388 89
all 4389
imp 4390 89
= 1 831
imp 1716 4392
imp 4391 4393
all 4394
imp 4395 89
imp 4369 4396
mp 4369 3280 3280
intro 4398
intro 4399
mp 4397 3280 4400
intro 4401
dne 4402
mp 4369 4387 4403
mp 3245 4365 4404
mp 3249 3280 3280
intro 4406
intro 4407
mp 3257 4405 4408
intro 4409
dne 4410
mp 3249 4359 4411
spec 3928 5 4412
spec 3722 127 4413
imp 1990 3638
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
* 660 384
+ 4420 1
* 831 653
+ 4422 5
= 1 4423
imp 3240 2554
+ 4422 1
= 4426 660
imp 4427 89
imp 3932 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 3245 4433
imp 4434 89
imp 4425 4435
imp 4436 89
= 831 0
= 653 0
imp 4438 4439
= 246 864
imp 4441 89
all 4442
imp 4443 89
* 864 660
+ 4445 1
= 4446 831
imp 4447 89
imp 4145 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4444 4453
imp 4454 89
imp 4440 4455
imp 4456 89
imp 4438 2547
* 864 1
+ 4459 5
= 4460 831
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 3932 4465
imp 4466 89
imp 4444 4467
imp 4468 89
imp 4458 4469
imp 4470 89
imp 4471 4427
imp 4457 4472
= 864 0
imp 4474 320
= 246 1302
imp 4476 89
all 4477
imp 4478 89
= 7 1563
imp 4480 89
all 4481
imp 4482 89
* 1302 17
+ 4484 1
= 4485 864
imp 4486 89
imp 4483 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4479 4492
imp 4493 89
imp 4475 4494
imp 4495 89
imp 4474 4392
+ 3404 5
= 4498 864
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4145 4503
imp 4504 89
imp 4479 4505
imp 4506 89
imp 4497 4507
imp 4508 89
* 864 5
+ 4510 1
= 4511 831
imp 4509 4512
imp 4496 4513
all 4514
= 2305 1302
imp 4516 89
imp 2304 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 301 4522
imp 4523 89
imp 1469 4524
imp 4525 89
imp 295 3329
= 303 1302
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 280 4532
imp 4533 89
imp 301 4534
imp 4535 89
imp 4527 4536
imp 4537 89
= 281 864
imp 4538 4539
imp 4526 4540
all 4541
all 4542
spec 2374 653 3280
spec 4543 660 4544
spec 4515 384 4545
spec 4473 1 4546
mp 4437 4547 3280
mp 3262 4548 3280
refl 4421
law 4550
subst 4424 4421 653 4549 4551
imp 3346 1803
all 4553
all 4554
+ 704 1
= 4556 3369
imp 4557 89
all 4558
imp 4559 89
+ 3374 384
= 17 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4560 4566
imp 4567 89
imp 4568 89
imp 4555 4569
imp 4570 89
imp 4571 89
imp 364 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4397 89
+ 864 1
= 4582 51
imp 4583 89
all 4584
imp 4585 89
imp 4586 295
* 5 3515
s 4588
+ 4589 1
= 4590 390
imp 4591 89
all 4592
imp 4593 89
+ 395 4588
= 142 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4594 4600
imp 4601 89
imp 383 4602
imp 1234 4603
all 4604
all 4605
imp 4606 1420
imp 4607 89
imp 4608 89
imp 364 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 1672
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
= 4459 5
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 1440 4627
imp 3324 4628
imp 4629 89
imp 4622 4630
imp 4631 89
imp 4632 89
imp 1404 4633
imp 4634 89
imp 4635 89
imp 4587 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4581 4641
imp 4581 89
imp 4643 320
imp 4644 89
imp 4642 4645
imp 4646 89
imp 4647 89
imp 4580 4648
imp 4649 89
= 184 2563
imp 4651 89
all 4652
imp 4653 89
imp 4654 1803
all 4655
all 4656
* 2953 5
s 4658
= 806 4659
imp 4660 89
all 4661
imp 4662 89
* 1 4659
+ 4664 127
= 17 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4663 4670
imp 4671 89
imp 4672 89
imp 4657 4673
imp 4674 89
imp 4675 89
imp 364 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 3509
imp 4685 89
imp 4686 89
spec 4687 17 3280
mp 4580 3280 3280
intro 3280
mp 4642 3280 4690
mp 4581 3280 3280
intro 4692
dne 4693
intro 4694
mp 4644 4691 4695
intro 4696
mp 4647 4689 4697
intro 4698
mp 4650 4688 4699
intro 4700
subst 4419 653 4421 4552 4701
mp 3514 4414 4702
= 184 3525
imp 4704 89
all 4705
imp 4706 89
imp 4707 1803
all 4708
all 4709
+ 1349 1
* 1302 831
s 4712
* 4713 5
s 4714
= 4711 4715
imp 4716 89
all 4717
imp 4718 89
* 1 4715
+ 4720 660
= 17 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4719 4726
imp 4727 89
imp 4728 89
imp 4710 4729
imp 4730 89
imp 4731 89
imp 364 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4586 1561
imp 2554 1561
imp 2867 4603
all 4743
all 4744
imp 4745 2887
imp 4746 89
imp 4747 89
imp 364 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 2759
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 2555 4627
imp 3324 4762
imp 4763 89
imp 4761 4764
imp 4765 89
imp 4766 89
imp 4742 4767
imp 4768 89
imp 4769 89
imp 4741 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4581 4775
imp 4643 1403
imp 4777 89
imp 4776 4778
imp 4779 89
imp 4780 89
imp 4740 4781
imp 4782 89
spec 3433 142 3280
mp 4740 3280 3280
mp 4776 3280 4690
mp 4777 4786 4695
intro 4787
mp 4780 4785 4788
intro 4789
mp 4783 4784 4790
intro 4791
mp 3435 4703 4792
refl 5
law 4794
subst 321 5 127 4793 4795
mp 1662 3280 4796
intro 4797
gen 4798
mp 3264 3282 4799
intro 4800
dne 4801
intro 4802
intro 4803
intro 4804
intro 4805
intro 4806
gen 4807
gen 4808
gen 4809
gen 4810
gen 4811
intro 4812
gen 4813
gen 4814
intro 4815
s 6
+ 4817 1
= 4818 127
imp 4819 89
all 4820
imp 4821 89
+ 3105 2871
= 184 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 1803
all 4828
all 4829
+ 3114 930
s 4831
* 4832 5
s 4833
= 806 4834
imp 4835 89
all 4836
imp 4837 89
* 1 4834
+ 4839 127
= 17 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4838 4845
imp 4846 89
imp 4847 89
imp 4830 4848
imp 4849 89
imp 4850 89
imp 364 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 3166
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 3232
all 4865
all 4866
imp 4822 4867
imp 3236 4868
all 4869
* 864 831
+ 4871 0
= 184 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 1803
all 4877
all 4878
* 660 653
+ 4880 0
s 4881
* 4882 5
s 4883
= 806 4884
imp 4885 89
all 4886
imp 4887 89
* 1 4884
+ 4889 127
= 17 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4888 4895
imp 4896 89
imp 4897 89
imp 4879 4898
imp 4899 89
imp 4900 89
imp 364 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 3010
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
= 184 4871
imp 4915 89
all 4916
imp 4917 89
imp 4918 1803
all 4919
all 4920
s 4880
* 4922 5
s 4923
= 806 4924
imp 4925 89
all 4926
imp 4927 89
* 1 4924
+ 4929 127
= 17 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 4928 4935
imp 4936 89
imp 4937 89
imp 4921 4938
imp 4939 89
imp 4940 89
imp 364 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 1559 295
imp 1234 1579
all 4951
all 4952
imp 4953 1420
imp 4954 89
imp 4955 89
imp 364 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 1899
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 2929
imp 4970 89
imp 4971 89
imp 1932 4972
imp 4973 89
imp 4974 89
imp 4950 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 2905 4980
imp 2942 320
imp 4982 89
imp 4981 4983
imp 4984 89
imp 4985 89
imp 4949 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 119
imp 4914 4992
all 4993
all 4994
imp 326 4995
ind 3236
imp 4949 3010
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 2560 1561
imp 2867 2579
all 5004
all 5005
imp 5006 2887
imp 5007 89
imp 5008 89
imp 364 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 1899
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 3151
imp 5023 89
imp 5024 89
imp 2907 5025
imp 5026 89
imp 5027 89
imp 5003 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 2833 5033
imp 2835 1403
imp 5035 89
imp 5034 5036
imp 5037 89
imp 5038 89
imp 3206 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 3231 2351
imp 5044 5045
* 1563 1302
= 184 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 1803
all 5052
all 5053
s 4871
* 5055 5
s 5056
= 806 5057
imp 5058 89
all 5059
imp 5060 89
* 1 5057
+ 5062 127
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
imp 364 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
+ 831 1
= 5083 51
imp 5084 89
all 5085
imp 5086 89
imp 5087 1403
* 5 3283
s 5089
+ 5090 1
= 5091 390
imp 5092 89
all 5093
imp 5094 89
+ 395 5089
= 142 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 5095 5101
imp 5102 89
imp 383 5103
imp 1345 5104
all 5105
all 5106
imp 5107 1365
imp 5108 89
imp 5109 89
imp 364 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 1899
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
= 3250 5
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 1905 5128
imp 4369 5129
imp 5130 89
imp 5123 5131
imp 5132 89
imp 5133 89
imp 1897 5134
imp 5135 89
imp 5136 89
imp 5088 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 2553 5142
imp 2553 89
imp 5144 295
imp 5145 89
imp 5143 5146
imp 5147 89
imp 5148 89
imp 5082 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5087 295
imp 1234 5104
all 5156
all 5157
imp 5158 1420
imp 5159 89
imp 5160 89
imp 364 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 1899
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 5131
imp 5175 89
imp 5176 89
imp 1932 5177
imp 5178 89
imp 5179 89
imp 5155 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 2553 5185
imp 5144 320
imp 5187 89
imp 5186 5188
imp 5189 89
imp 5190 89
imp 5082 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 119
imp 5154 5197
all 5198
* 2563 1563
= 184 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 1803
all 5205
all 5206
s 3105
* 5208 5
s 5209
= 806 5210
imp 5211 89
all 5212
imp 5213 89
* 1 5210
+ 5215 127
= 17 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5214 5221
imp 5222 89
imp 5223 89
imp 5207 5224
imp 5225 89
imp 5226 89
imp 364 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 1926
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5235 1954
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 119
imp 5240 5246
all 5247
all 5248
spec 1964 502 3280
spec 5249 127 5250
spec 5199 5 5251
spec 5046 1 5252
imp 1990 5039
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
+ 502 0
+ 2336 0
= 5260 1
= 1 2336
* 1 142
= 1480 5263
spec 66 127 3280
spec 5264 17 5265
refl 502
law 5267
subst 5262 502 2464 5266 5268
+ 2464 0
add0 2464
law 5271
+ 1 0
= 5260 5273
refl 5259
law 5275
subst 5274 502 2464 5266 5276
subst 5261 5270 2464 5272 5277
subst 5261 2464 502 5269 5278
subst 5258 5259 502 5279 3280
mp 5002 5253 5280
mp 4991 5281 3280
intro 5282
intro 5283
gen 5284
gen 5285
intro 5286
mp 4996 4997 5287
+ 5047 864
= 184 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 1803
all 5294
all 5295
+ 4871 660
s 5297
* 5298 5
s 5299
= 806 5300
imp 5301 89
all 5302
imp 5303 89
* 1 5300
+ 5305 127
= 17 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5304 5311
imp 5312 89
imp 5313 89
imp 5296 5314
imp 5315 89
imp 5316 89
imp 364 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 5191
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
+ 5200 1302
= 184 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 1803
all 5338
all 5339
s 3106
* 5341 5
s 5342
= 806 5343
imp 5344 89
all 5345
imp 5346 89
* 1 5343
+ 5348 127
= 17 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5347 5354
imp 5355 89
imp 5356 89
imp 5340 5357
imp 5358 89
imp 5359 89
imp 364 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 2126
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
spec 2135 2337 3280
spec 5376 142 5377
imp 5087 320
+ 4880 704
= 5380 0
imp 5381 320
imp 1065 5104
all 5383
all 5384
imp 5385 1100
imp 5386 89
imp 5387 89
imp 364 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
= 64 4831
imp 5397 89
imp 5396 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5381 89
imp 5404 5128
imp 4369 5405
imp 5406 89
imp 5403 5407
imp 5408 89
imp 5409 89
imp 5382 5410
imp 5411 89
imp 5412 89
imp 5379 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 2553 5418
imp 5144 206
imp 5420 89
imp 5419 5421
imp 5422 89
imp 5423 89
all 5424
= 4831 0
imp 5426 320
+ 4871 1349
= 64 5428
imp 5429 89
imp 1111 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5426 89
imp 5436 1534
imp 1532 5437
imp 5438 89
imp 5435 5439
imp 5440 89
imp 5441 89
imp 5427 5442
imp 5443 89
imp 5444 89
imp 1519 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 2059 5450
imp 5451 2082
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
+ 2657 258
spec 2088 5457 3280
spec 5456 384 5458
= 127 17
= 142 1
= 13 127
imp 4756 1899
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 1905 4627
imp 3324 5468
imp 5469 89
imp 5467 5470
imp 5471 89
imp 5472 89
imp 2907 5473
imp 5474 89
imp 5475 89
imp 4741 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 4581 5481
imp 5482 4778
imp 5483 89
imp 5484 89
imp 5235 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 4586 1403
imp 1345 4603
all 5492
all 5493
imp 5494 1365
imp 5495 89
imp 5496 89
imp 364 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 1899
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 5470
imp 5511 89
imp 5512 89
imp 1897 5513
imp 5514 89
imp 5515 89
imp 5491 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 4581 5521
imp 4643 295
imp 5523 89
imp 5522 5524
imp 5525 89
imp 5526 89
imp 5368 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
* 3283 2563
+ 5533 1563
= 184 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 1803
all 5539
all 5540
s 5289
* 5542 5
s 5543
= 806 5544
imp 5545 89
all 5546
imp 5547 89
* 1 5544
+ 5549 127
= 17 5550
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 5548 5555
imp 5556 89
imp 5557 89
imp 5541 5558
imp 5559 89
imp 5560 89
imp 364 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 3340 1561
imp 2867 3363
all 5571
all 5572
imp 5573 2887
imp 5574 89
imp 5575 89
imp 364 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 1899
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 3412
imp 5590 89
imp 5591 89
imp 2907 5592
imp 5593 89
imp 5594 89
imp 5570 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 3335 5600
imp 3425 1403
imp 5602 89
imp 5601 5603
imp 5604 89
imp 5605 89
imp 5569 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
= 184 5533
imp 5612 89
all 5613
imp 5614 89
imp 5615 1803
all 5616
all 5617
s 5047
* 5619 5
s 5620
= 806 5621
imp 5622 89
all 5623
imp 5624 89
* 1 5621
+ 5626 127
= 17 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5625 5632
imp 5633 89
imp 5634 89
imp 5618 5635
imp 5636 89
imp 5637 89
imp 364 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 3340 295
imp 1234 3363
all 5648
all 5649
imp 5650 1420
imp 5651 89
imp 5652 89
imp 364 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 1899
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 3412
imp 5667 89
imp 5668 89
imp 1932 5669
imp 5670 89
imp 5671 89
imp 5647 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 3335 5677
imp 3425 320
imp 5679 89
imp 5678 5680
imp 5681 89
imp 5682 89
imp 5646 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 2351
imp 5611 5689
* 3515 3283
+ 5691 2563
= 184 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 1803
all 5697
all 5698
s 5333
* 5700 5
s 5701
= 806 5702
imp 5703 89
all 5704
imp 5705 89
* 1 5702
+ 5707 127
= 17 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5706 5713
imp 5714 89
imp 5715 89
imp 5699 5716
imp 5717 89
imp 5718 89
imp 364 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 3570 1403
imp 1345 3588
all 5729
all 5730
imp 5731 1365
imp 5732 89
imp 5733 89
imp 364 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 1899
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 3620
imp 5748 89
imp 5749 89
imp 1897 5750
imp 5751 89
imp 5752 89
imp 5728 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 3565 5758
imp 3633 295
imp 5760 89
imp 5759 5761
imp 5762 89
imp 5763 89
imp 5727 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
= 184 5691
imp 5770 89
all 5771
imp 5772 89
imp 5773 1803
all 5774
all 5775
s 5200
* 5777 5
s 5778
= 806 5779
imp 5780 89
all 5781
imp 5782 89
* 1 5779
+ 5784 127
= 17 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5783 5790
imp 5791 89
imp 5792 89
imp 5776 5793
imp 5794 89
imp 5795 89
imp 364 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 3715
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 119
imp 5769 5810
all 5811
= 4556 660
imp 5813 89
all 5814
imp 5815 89
= 4556 704
imp 5817 89
all 5818
imp 5819 89
+ 930 1
= 5821 930
imp 5822 89
all 5823
imp 5824 89
= 5821 5
imp 5826 89
all 5827
imp 5828 89
imp 5829 5829
imp 5825 5830
= 4711 17
imp 5832 89
all 5833
imp 5834 89
= 4711 5
imp 5836 89
all 5837
imp 5838 89
imp 123 5839
imp 5835 5840
all 5841
spec 140 702 3280
spec 5842 702 5843
spec 5831 653 5844
spec 107 702 3280
mp 5820 5845 5846
s 704
+ 5848 1
= 5849 660
imp 5850 89
all 5851
imp 5852 89
= 4556 5848
imp 5854 89
all 5855
imp 5856 89
s 930
= 5821 5858
imp 5859 89
all 5860
imp 5861 89
+ 5858 1
= 5863 5
imp 5864 89
all 5865
imp 5866 89
imp 5867 5829
imp 5862 5868
spec 5842 941 5843
spec 5869 653 5870
spec 117 702 3280
mp 5857 5871 5872
mp 5853 5873 3280
mp 5816 5847 5874
mp 5816 3280 5875
spec 5812 5 5876
spec 5690 17 5877
mp 5532 5878 3280
mp 5490 5879 3280
subst 321 5 17 5880 4795
= 128 127
= 1 5
imp 4586 320
imp 1065 4603
all 5885
all 5886
imp 5887 1100
imp 5888 89
imp 5889 89
imp 364 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 5430
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5436 4627
imp 3324 5904
imp 5905 89
imp 5903 5906
imp 5907 89
imp 5908 89
imp 5427 5909
imp 5910 89
imp 5911 89
imp 5884 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 4581 5917
imp 4643 206
imp 5919 89
imp 5918 5920
imp 5921 89
imp 5922 206
= 246 704
imp 5924 89
all 5925
imp 5926 89
imp 3340 320
+ 4871 17
= 5929 0
imp 5930 320
imp 1065 3363
all 5932
all 5933
imp 5934 1100
imp 5935 89
imp 5936 89
imp 364 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
+ 3105 127
= 64 5946
imp 5947 89
imp 5945 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5930 89
imp 5954 3409
imp 3403 5955
imp 5956 89
imp 5953 5957
imp 5958 89
imp 5959 89
imp 5931 5960
imp 5961 89
imp 5962 89
imp 5928 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 3335 5968
imp 3425 206
imp 5970 89
imp 5969 5971
imp 5972 89
imp 5973 206
all 5974
imp 3249 5975
imp 250 5976
imp 3570 320
* 1302 127
+ 5979 17
= 5980 0
imp 5981 320
imp 1065 3588
all 5983
all 5984
imp 5985 1100
imp 5986 89
imp 5987 89
imp 364 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
* 1563 142
+ 5997 127
= 64 5998
imp 5999 89
imp 5996 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 5981 89
imp 6006 3617
imp 3611 6007
imp 6008 89
imp 6005 6009
imp 6010 89
imp 6011 89
imp 5982 6012
imp 6013 89
imp 6014 89
imp 5978 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 3565 6020
imp 3633 206
imp 6022 89
imp 6021 6023
imp 6024 89
imp 6025 206
all 6026
imp 3932 6027
imp 250 6028
all 6029
spec 3103 653 3280
spec 6030 384 6031
spec 5977 702 6032
spec 256 142 3280
mp 5927 6033 6034
mp 5853 6035 3280
spec 5923 1 6036
mp 5423 6037 3280
refl 1
law 6039
subst 5883 1 0 6038 6040
add0 17
law 6042
subst 5882 0 1 6041 6043
subst 5462 17 5 5881 6044
+ 4880 384
s 6046
= 6047 0
imp 6048 320
= 64 3116
imp 6050 89
imp 5396 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6048 89
imp 6057 5128
imp 4369 6058
imp 6059 89
imp 6056 6060
imp 6061 89
imp 6062 89
imp 6049 6063
imp 6064 89
imp 6065 89
imp 5379 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 2553 6071
imp 6072 5421
imp 6073 89
= 184 5700
imp 6075 89
all 6076
imp 6077 89
imp 6078 1803
all 6079
all 6080
s 5341
* 6082 5
s 6083
= 806 6084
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
imp 6081 6098
imp 6099 89
imp 6100 89
imp 364 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 4586 2554
imp 3346 4603
all 6111
all 6112
imp 6113 3383
imp 6114 89
imp 6115 89
imp 364 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 1899
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 5470
imp 6130 89
imp 6131 89
imp 3342 6132
imp 6133 89
imp 6134 89
imp 6110 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 4581 6140
imp 4643 1561
imp 6142 89
imp 6141 6143
imp 6144 89
imp 6145 89
imp 6109 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
s 5534
= 184 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 1803
all 6157
all 6158
s 5542
* 6160 5
s 6161
= 806 6162
imp 6163 89
all 6164
imp 6165 89
* 1 6162
+ 6167 127
= 17 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
imp 6175 89
imp 6159 6176
imp 6177 89
imp 6178 89
imp 364 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 3340 4439
imp 320 4439
imp 4654 3363
all 6190
all 6191
imp 6192 4673
imp 6193 89
imp 6194 89
imp 364 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 1899
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 3412
imp 6209 89
imp 6210 89
imp 6189 6211
imp 6212 89
imp 6213 89
imp 6188 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 3335 6219
imp 3425 2554
imp 6221 89
imp 6220 6222
imp 6223 89
imp 6224 89
imp 6187 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
= 3116 0
imp 6231 320
= 64 5298
imp 6233 89
imp 5898 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6231 89
imp 6240 4627
imp 3324 6241
imp 6242 89
imp 6239 6243
imp 6244 89
imp 6245 89
imp 6232 6246
imp 6247 89
imp 6248 89
imp 5884 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 4581 6254
imp 6255 5920
imp 6256 89
= 142 25
imp 6257 6258
imp 6230 6259
imp 5611 6260
imp 3570 2554
imp 3346 3588
all 6263
all 6264
imp 6265 3383
imp 6266 89
imp 6267 89
imp 364 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 1899
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 3620
imp 6282 89
imp 6283 89
imp 3342 6284
imp 6285 89
imp 6286 89
imp 6262 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 3565 6292
imp 3633 1561
imp 6294 89
imp 6293 6295
imp 6296 89
imp 6297 89
imp 5727 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
s 5692
= 184 6304
imp 6305 89
all 6306
imp 6307 89
imp 6308 1803
all 6309
all 6310
s 5700
* 6312 5
s 6313
= 806 6314
imp 6315 89
all 6316
imp 6317 89
* 1 6314
+ 6319 127
= 17 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6318 6325
imp 6326 89
imp 6327 89
imp 6311 6328
imp 6329 89
imp 6330 89
imp 364 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 5764
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
= 5298 0
imp 6345 320
= 64 5341
imp 6347 89
imp 5945 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6345 89
imp 6354 3409
imp 3403 6355
imp 6356 89
imp 6353 6357
imp 6358 89
imp 6359 89
imp 6346 6360
imp 6361 89
imp 6362 89
imp 5928 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 3335 6368
imp 6369 5971
imp 6370 89
= 5 128
imp 6371 6372
imp 6344 6373
imp 6303 6374
all 6375
* 3347 3515
+ 6377 3283
= 184 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 1803
all 6383
all 6384
* 6152 5
s 6386
= 806 6387
imp 6388 89
all 6389
imp 6390 89
* 1 6387
+ 6392 127
= 17 6393
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 6391 6398
imp 6399 89
imp 6400 89
imp 6385 6401
imp 6402 89
imp 6403 89
imp 364 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 3775 1561
imp 2867 3793
all 6414
all 6415
imp 6416 2887
imp 6417 89
imp 6418 89
imp 364 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 1899
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 3825
imp 6433 89
imp 6434 89
imp 2907 6435
imp 6436 89
imp 6437 89
imp 6413 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 3770 6443
imp 3838 1403
imp 6445 89
imp 6444 6446
imp 6447 89
imp 6448 89
imp 6412 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
s 6378
= 184 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 1803
all 6460
all 6461
s 6152
* 6463 5
s 6464
= 806 6465
imp 6466 89
all 6467
imp 6468 89
* 1 6465
+ 6470 127
= 17 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6469 6476
imp 6477 89
imp 6478 89
imp 6462 6479
imp 6480 89
imp 6481 89
imp 364 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 3843
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
= 5341 0
imp 6496 320
= 64 5542
imp 6498 89
imp 5996 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6496 89
imp 6505 3617
imp 3611 6506
imp 6507 89
imp 6504 6508
imp 6509 89
imp 6510 89
imp 6497 6511
imp 6512 89
imp 6513 89
imp 5978 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 3565 6519
imp 6520 6023
imp 6521 89
imp 6522 3045
imp 6495 6523
imp 6454 6524
all 6525
all 6526
* 3572 3347
+ 6528 3515
= 184 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 1803
all 6534
all 6535
* 6304 5
s 6537
= 806 6538
imp 6539 89
all 6540
imp 6541 89
* 1 6538
+ 6543 127
= 17 6544
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
imp 6542 6549
imp 6550 89
imp 6551 89
imp 6536 6552
imp 6553 89
imp 6554 89
imp 364 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 2947
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
s 6529
= 184 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 1803
all 6574
all 6575
s 6304
* 6577 5
s 6578
= 806 6579
imp 6580 89
all 6581
imp 6582 89
* 1 6579
+ 6584 127
= 17 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6583 6590
imp 6591 89
imp 6592 89
imp 6576 6593
imp 6594 89
imp 6595 89
imp 364 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6604 3010
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
= 5542 0
imp 6610 320
= 64 5700
imp 6612 89
imp 1332 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6610 89
imp 6619 1341
imp 1301 6620
imp 6621 89
imp 6618 6622
imp 6623 89
imp 6624 89
imp 6611 6625
imp 6626 89
imp 6627 89
imp 1692 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 1895 6633
imp 6634 3042
imp 6635 89
imp 6636 3045
imp 6609 6637
imp 6568 6638
all 6639
all 6640
all 6641
+ 2698 142
spec 3052 6643 3280
spec 6642 653 6644
spec 6527 5 6645
spec 6376 127 6646
spec 6261 1 6647
mp 5532 6648 3280
imp 1990 6225
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
+ 2698 702
s 6643
= 5380 1
* 384 653
+ 142 6658
+ 51 6659
= 1 6047
= 6047 1
+ 6659 51
* 653 660
+ 384 6664
+ 6665 51
= 6666 1
+ 51 6658
+ 142 6668
+ 384 246
+ 51 1397
= 6670 6671
+ 653 8
+ 5 1555
= 6673 6674
all 6675
spec 34 142 3280
spec 6676 51 6677
spec 6672 6658 6678
+ 6658 51
+ 142 6680
+ 6664 51
+ 384 6682
= 6683 1397
+ 6664 1
+ 1 6664
= 6685 6686
spec 15 6658 3280
spec 6687 51 6688
refl 6681
law 6690
subst 6684 6680 6668 6689 6691
+ 6665 1
+ 384 6685
= 6693 6694
+ 653 5
+ 6696 1
= 6697 6673
all 6698
spec 23 142 3280
spec 6699 6658 6700
spec 6695 51 6701
subst 6667 6681 6669 6692 6702
subst 6667 6669 6660 6679 6703
s 6659
= 1 6666
+ 6659 0
s 6707
+ 6665 0
s 6709
= 6710 208
add0 6659
law 6712
refl 6708
law 6714
subst 6711 6707 6659 6713 6715
addS 6659 0
law 6717
subst 6667 6708 6705 6716 6718
refl 6663
law 6720
subst 6706 6663 6705 6719 6721
= 6047 208
= 6046 1
+ 6658 142
spec 6687 142 6688
+ 1 384
= 6046 6727
* 1 660
= 2601 6729
spec 66 653 3280
spec 6730 384 6731
refl 6643
law 6733
subst 6728 2698 6658 6732 6734
subst 6724 6725 6659 6726 6735
refl 6656
law 6737
subst 6723 6643 6659 6736 6738
subst 6662 6705 6663 6722 6739
subst 6662 6663 6660 6704 6740
subst 6661 6656 6660 6741 6738
+ 51 142
+ 6658 6743
+ 51 384
+ 6664 6745
= 6746 1
+ 51 6725
+ 6664 384
+ 51 6749
= 6750 246
refl 6748
law 6752
subst 6751 6725 6659 6726 6753
+ 6664 246
+ 51 6685
= 6755 6756
* 660 831
+ 6758 8
+ 6758 1
+ 5 6760
= 6759 6761
all 6762
spec 34 6658 3280
spec 6763 51 6764
spec 6757 142 6765
subst 6747 6748 6660 6754 6766
+ 6658 702
+ 6664 704
= 6769 6685
= 704 1
+ 142 51
= 1397 6727
spec 15 142 3280
spec 6773 51 6774
+ 384 51
= 1 6776
= 6776 1
+ 142 0
s 6779
+ 384 0
s 6781
= 6782 208
add0 142
law 6784
refl 6780
law 6786
subst 6783 6779 142 6785 6787
addS 142 0
law 6789
subst 6778 6780 702 6788 6790
refl 6772
law 6792
subst 6777 6772 702 6791 6793
subst 6771 6772 6743 6775 6794
refl 6768
law 6796
subst 6770 702 6743 6795 6797
+ 1 704
= 5380 6799
refl 6655
law 6801
subst 6800 2698 6658 6732 6802
subst 6657 6768 6744 6798 6803
subst 6657 6744 6660 6767 6804
subst 6657 6660 6656 6742 6805
subst 6654 6655 6656 6806 3280
mp 6151 6649 6807
imp 4617 1899
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 5470
imp 6814 89
imp 6815 89
imp 1932 6816
imp 6817 89
imp 6818 89
imp 4587 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 4581 6824
imp 6825 4645
imp 6826 89
subst 6827 6655 6656 6806 3280
mp 6074 6808 6828
subst 5461 8 17 6045 6829
mp 5460 3280 6830
intro 6831
gen 6832
mp 5425 5459 6833
intro 6834
dne 6835
mp 37 3280 6836
intro 6837
gen 6838
mp 5332 5378 6839
intro 6840
dne 6841
intro 6842
intro 6843
gen 6844
gen 6845
intro 6846
intro 6847
gen 6848
mp 4870 5288 6849
gen 6850
gen 6851
mp 3239 4816 6852
intro 6853
= 302 590
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
= 59 2337
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
= 3072 0
imp 6865 320
= 64 6643
imp 6867 89
imp 1111 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6865 89
imp 6874 1534
imp 1532 6875
imp 6876 89
imp 6873 6877
imp 6878 89
imp 6879 89
imp 6866 6880
imp 6881 89
imp 6882 89
imp 1519 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 2059 6888
imp 6889 2082
imp 6890 89
imp 6891 206
all 6892
imp 6864 6893
spec 3064 281 3280
spec 6894 17 6895
spec 196 1 3280
imp 776 201
imp 2393 6898
= 806 17
imp 6900 89
all 6901
imp 6902 89
= 806 5
imp 6904 89
all 6905
imp 6906 89
imp 123 6907
imp 6903 6908
all 6909
spec 140 208 3280
spec 6910 17 6911
spec 6899 1 6912
mp 280 6913 3280
imp 207 776
imp 1484 6915
spec 3068 17 3280
spec 6916 1 6917
= 302 502
imp 6919 89
all 6920
imp 6921 89
= 1480 2336
imp 6923 89
all 6924
imp 6925 89
+ 2336 5
= 1480 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 1484
imp 6926 6932
= 1336 18
imp 6934 89
all 6935
imp 6936 89
imp 6937 1340
imp 1444 6938
all 6939
spec 2191 17 3280
spec 6940 69 6941
spec 6933 1 6942
= 69 69
spec 6920 5 3280
refl 69
law 6946
mp 6944 6945 6947
intro 6948
mp 6922 6943 6949
mp 6858 6950 3280
mp 985 6918 6951
= 0 1
imp 6953 89
imp 250 6954
spec 204 0 3280
spec 6955 1 6956
mp 250 6957 3280
subst 5883 1 0 3280 6040
mp 6953 6958 6959
intro 6960
mp 207 6952 6961
mp 136 6914 6962
mp 195 6897 6963
intro 6964
mp 6859 6896 6965
intro 6966
intro 6967
gen 6968
gen 6969
gen 6970
mp 3104 6854 6971
intro 6972
+ 163 1
= 6974 17
imp 6975 89
all 6976
imp 6977 89
= 128 163
imp 6979 89
all 6980
imp 6981 89
= 143 161
imp 6983 89
all 6984
imp 6985 89
= 162 5
imp 6987 89
all 6988
imp 6989 89
imp 6990 776
imp 6986 6991
= 1397 17
imp 6993 89
all 6994
imp 6995 89
= 1397 5
imp 6997 89
all 6998
imp 6999 89
imp 123 7000
imp 6996 7001
all 7002
spec 140 17 3280
spec 7003 70 7004
spec 6992 5 7005
= 143 2242
imp 7007 89
all 7008
imp 7009 89
imp 250 7010
spec 449 17 3280
spec 7011 1 7012
imp 6954 250
imp 112 7014
spec 225 0 3280
spec 7015 1 7016
spec 112 1 3280
mp 112 7017 7018
refl 0
law 7020
subst 206 0 1 3280 7021
mp 206 3280 7022
intro 7023
mp 6954 7019 7024
mp 250 7013 7025
mp 6982 7006 7026
= 163 1
imp 7028 6990
spec 125 70 3280
spec 7029 5 7030
mp 978 7031 3280
mp 6978 7027 7032
intro 7033
* 17 0
mul0 17
law 7036
= 163 302
refl 70
law 7039
subst 7038 1 0 3280 7040
subst 7028 7035 0 7037 7041
= 1 163
subst 7043 70 5 3280 7040
subst 2351 70 0 7042 7044
mp 320 3280 7045
intro 7046
mp 207 7034 7047
mp 132 3280 7048
intro 7049
gen 7050
mp 980 3280 7051
intro 7052
dne 7053
intro 7054
intro 7055
gen 7056
gen 7057
mp 3069 6973 7058
intro 7059
mp 2081 3280 3280
intro 7061
intro 7062
mp 2083 3280 7063
intro 7064
dne 7065
mp 2080 7066 3280
mp 206 3280 7067
intro 7068
imp 1776 206
= 70 127
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 1332 1470
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 1287 1341
imp 1301 7081
imp 7082 89
imp 7080 7083
imp 7084 89
imp 7085 89
imp 1469 7086
imp 7087 89
imp 7088 89
imp 1692 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 206
all 7095
imp 1534 7096
spec 3058 5 3280
spec 7097 17 7098
mp 7075 7099 3280
spec 7070 1 7100
mp 2079 3280 3280
intro 7102
intro 7103
mp 2083 3280 7104
intro 7105
dne 7106
mp 2059 7107 3280
mp 2078 7101 7108
mp 206 3280 7109
intro 7110
mp 2080 7069 7111
intro 7112
dne 7113
intro 7114
gen 7115
intro 7116
gen 7117
gen 7118
mp 3065 7060 7119
intro 7120
imp 1467 1520
imp 295 1520
imp 368 1169
all 7124
all 7125
imp 7126 1022
imp 7127 89
imp 7128 89
imp 364 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
= 1112 127
imp 7138 89
imp 7137 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 2268 89
imp 1287 7145
imp 1479 7146
imp 7147 89
imp 7144 7148
imp 7149 89
imp 7150 89
imp 7123 7151
imp 7152 89
imp 7153 89
imp 7122 7154
imp 7155 89
imp 1401 1520
imp 1403 1520
imp 368 1318
all 7159
all 7160
imp 7161 1022
imp 7162 89
imp 7163 89
imp 364 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 1672
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 1680
imp 7178 89
imp 7179 89
imp 7158 7180
imp 7181 89
imp 7182 89
imp 7157 7183
imp 7184 89
imp 7185 295
imp 1456 7186
= 1112 653
imp 7188 89
imp 5017 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
= 2601 127
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 2555 7199
imp 2542 7200
imp 7201 89
imp 7194 7202
imp 7203 89
imp 7204 89
imp 4742 7205
imp 7206 89
imp 7207 89
imp 5003 7208
imp 7209 89
imp 2554 320
imp 2793 2759
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 2767
imp 7217 89
imp 7218 89
imp 7211 7219
imp 7220 89
imp 7221 89
imp 2779 7222
imp 7223 89
= 142 5
imp 7224 7225
imp 7210 7226
all 7227
all 7228
imp 4439 1403
= 1112 660
imp 7231 89
imp 5118 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 4439 89
= 3250 127
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7238 7243
imp 4369 7244
imp 7245 89
imp 7237 7246
imp 7247 89
imp 7248 89
imp 7230 7249
imp 7250 89
imp 7251 89
imp 5088 7252
imp 7253 89
imp 4439 320
= 64 660
imp 7256 89
imp 5396 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7238 5128
imp 4369 7263
imp 7264 89
imp 7262 7265
imp 7266 89
imp 7267 89
imp 7255 7268
imp 7269 89
imp 7270 89
imp 5379 7271
imp 7272 89
imp 7273 1662
imp 7254 7274
all 7275
all 7276
all 7277
imp 5505 1595
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
= 4459 127
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 1605 7288
imp 3324 7289
imp 7290 89
imp 7283 7291
imp 7292 89
imp 7293 89
imp 1562 7294
imp 7295 89
imp 7296 89
imp 5491 7297
imp 7298 89
imp 5898 1640
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 1605 4627
imp 3324 7305
imp 7306 89
imp 7304 7307
imp 7308 89
imp 7309 89
imp 1624 7310
imp 7311 89
imp 7312 89
imp 5884 7313
imp 7314 89
imp 7315 1662
imp 7299 7316
all 7317
all 7318
all 7319
all 7320
spec 1669 127 3280
spec 7321 17 7322
spec 7278 5 7323
spec 7229 1 7324
spec 1665 0 7325
spec 7187 17 7326
mp 1496 7327 3280
intro 7021
mp 7122 3280 7329
mp 7123 3280 7329
imp 368 1081
all 7332
all 7333
imp 7334 408
imp 7335 89
imp 7336 89
imp 364 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
* 51 17
= 7346 17
imp 7347 89
imp 7345 7348
imp 7349 89
spec 7142 51 3280
spec 419 127 3280
mp 7345 3280 7352
spec 56 17 3280
mp 7347 7353 7354
intro 7355
mp 7350 7351 7356
intro 7357
mp 7144 3280 7358
intro 4690
mp 7147 7359 7360
intro 7361
mp 7150 7331 7362
intro 7363
mp 7153 7330 7364
intro 7365
mp 7156 7328 7366
mp 320 3280 7367
intro 7368
gen 7369
mp 2043 3280 7370
intro 7371
dne 7372
intro 7373
gen 7374
intro 7375
gen 7376
gen 7377
mp 3059 7121 7378
intro 7379
= 17 150
s 1563
= 184 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 1803
all 7387
all 7388
s 3367
* 7390 5
s 7391
= 806 7392
imp 7393 89
all 7394
imp 7395 89
* 1 7392
+ 7397 127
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
imp 364 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 5039
imp 7418 89
imp 7419 89
all 7420
= 127 148
+ 17 142
+ 384 127
= 1 7424
spec 6773 17 6774
refl 148
law 7427
subst 7425 148 7423 7426 7428
imp 2560 2554
imp 295 2554
imp 3346 2579
all 7432
all 7433
imp 7434 3383
imp 7435 89
imp 7436 89
imp 364 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 1470
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 1287 2642
imp 2542 7451
imp 7452 89
imp 7450 7453
imp 7454 89
imp 7455 89
imp 7431 7456
imp 7457 89
imp 7458 89
imp 7430 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 2833 7464
imp 2835 1561
imp 7466 89
imp 7465 7467
imp 7468 89
= 1349 0
imp 7470 1403
= 64 2871
imp 7472 89
imp 2593 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7470 89
imp 7479 2642
imp 2542 7480
imp 7481 89
imp 7478 7482
imp 7483 89
imp 7484 89
imp 7471 7485
imp 7486 89
imp 7487 89
imp 2561 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 2833 7493
imp 7494 2837
imp 7495 89
* 1349 17
= 7497 0
imp 7498 1561
* 2871 127
= 64 7500
imp 7501 89
imp 5017 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7498 89
imp 7508 2642
imp 2542 7509
imp 7510 89
imp 7507 7511
imp 7512 89
imp 7513 89
imp 7499 7514
imp 7515 89
imp 7516 89
imp 5003 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 2833 7522
imp 7523 5036
imp 7524 89
imp 5087 2554
= 7500 0
imp 7527 2554
imp 3346 5104
all 7529
all 7530
imp 7531 3383
imp 7532 89
imp 7533 89
imp 364 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
* 3367 142
= 64 7543
imp 7544 89
imp 7542 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7527 89
imp 7551 5128
imp 4369 7552
imp 7553 89
imp 7550 7554
imp 7555 89
imp 7556 89
imp 7528 7557
imp 7558 89
imp 7559 89
imp 7526 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 2553 7565
imp 5144 1561
imp 7567 89
imp 7566 7568
imp 7569 89
imp 5087 1561
= 2871 0
imp 7572 1561
imp 2867 5104
all 7574
all 7575
imp 7576 2887
imp 7577 89
imp 7578 89
imp 364 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
= 64 3367
imp 7588 89
imp 7587 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7572 89
imp 7595 5128
imp 4369 7596
imp 7597 89
imp 7594 7598
imp 7599 89
imp 7600 89
imp 7573 7601
imp 7602 89
imp 7603 89
imp 7571 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 2553 7609
imp 5144 1403
imp 7611 89
imp 7610 7612
imp 7613 89
imp 5396 1672
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 1440 5128
imp 4369 7620
imp 7621 89
imp 7619 7622
imp 7623 89
imp 7624 89
imp 1693 7625
imp 7626 89
imp 7627 89
imp 5379 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 2553 7633
imp 7634 5421
imp 7635 89
= 142 128
imp 7636 7637
imp 7614 7638
imp 7570 7639
imp 4586 4439
= 7543 0
imp 7642 4439
imp 4654 4603
all 7644
all 7645
imp 7646 4673
imp 7647 89
imp 7648 89
imp 364 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
* 2953 384
= 64 7658
imp 7659 89
imp 7657 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7642 89
imp 7666 4627
imp 3324 7667
imp 7668 89
imp 7665 7669
imp 7670 89
imp 7671 89
imp 7643 7672
imp 7673 89
imp 7674 89
imp 7641 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 4581 7680
imp 4643 2554
imp 7682 89
imp 7681 7683
imp 7684 89
= 3367 0
imp 7686 295
= 64 2953
imp 7688 89
imp 4617 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7686 89
imp 7695 4627
imp 3324 7696
imp 7697 89
imp 7694 7698
imp 7699 89
imp 7700 89
imp 7687 7701
imp 7702 89
imp 7703 89
imp 4587 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 4581 7709
imp 7710 4645
imp 7711 89
imp 7315 89
all 7713
imp 7714 89
imp 4581 7715
imp 7716 5920
imp 7717 89
= 384 8
imp 7718 7719
imp 7712 7720
imp 7685 7721
all 7722
= 7658 0
imp 7724 1403
* 7382 653
= 64 7726
imp 7727 89
imp 3487 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7724 89
imp 7734 3409
imp 3403 7735
imp 7736 89
imp 7733 7737
imp 7738 89
imp 7739 89
imp 7725 7740
imp 7741 89
imp 7742 89
imp 3473 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 3335 7748
imp 7749 3506
imp 7750 89
= 2953 0
imp 7752 295
= 64 7382
imp 7754 89
imp 5661 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7752 89
imp 7761 3409
imp 3403 7762
imp 7763 89
imp 7760 7764
imp 7765 89
imp 7766 89
imp 7753 7767
imp 7768 89
imp 7769 89
imp 5647 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 3335 7775
imp 7776 5680
imp 7777 89
imp 5945 2759
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 2555 3409
imp 3403 7784
imp 7785 89
imp 7783 7786
imp 7787 89
imp 7788 89
imp 7211 7789
imp 7790 89
imp 7791 89
imp 5928 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 3335 7797
imp 7798 5971
imp 7799 89
imp 7800 2810
imp 7778 7801
imp 7751 7802
all 7803
all 7804
= 930 0
imp 7806 89
* 7382 142
= 7808 0
imp 7809 1403
s 2563
* 7811 384
= 64 7812
imp 7813 89
imp 5742 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7809 89
imp 7820 3617
imp 3611 7821
imp 7822 89
imp 7819 7823
imp 7824 89
imp 7825 89
imp 7810 7826
imp 7827 89
imp 7828 89
imp 5728 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 3565 7834
imp 7835 5761
imp 7836 89
= 7382 0
imp 7838 295
= 64 7811
imp 7840 89
imp 3693 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7838 89
imp 7847 3617
imp 3611 7848
imp 7849 89
imp 7846 7850
imp 7851 89
imp 7852 89
imp 7839 7853
imp 7854 89
imp 7855 89
imp 3679 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 3565 7861
imp 7862 3712
imp 7863 89
imp 5996 1640
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 1605 3617
imp 3611 7870
imp 7871 89
imp 7869 7872
imp 7873 89
imp 7874 89
imp 1624 7875
imp 7876 89
imp 7877 89
imp 5978 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 3565 7883
imp 7884 6023
imp 7885 89
imp 7886 2810
imp 7864 7887
imp 7837 7888
all 7889
all 7890
all 7891
imp 207 7892
imp 7479 7893
imp 3807 2737
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 2706 3822
imp 3816 7900
imp 7901 89
imp 7899 7902
imp 7903 89
imp 7904 89
imp 2735 7905
imp 7906 89
imp 7907 89
imp 3776 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 3770 7913
imp 7914 3840
imp 7915 89
imp 3898 2759
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 2555 3822
imp 3816 7922
imp 7923 89
imp 7921 7924
imp 7925 89
imp 7926 89
imp 2757 7927
imp 7928 89
imp 7929 89
imp 3884 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 3770 7935
imp 7936 3917
imp 7937 89
imp 3775 320
imp 1065 3793
all 7940
all 7941
imp 7942 1100
imp 7943 89
imp 7944 89
imp 364 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 1640
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 1605 3822
imp 3816 7959
imp 7960 89
imp 7958 7961
imp 7962 89
imp 7963 89
imp 1624 7964
imp 7965 89
imp 7966 89
imp 7939 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 3770 7972
imp 3838 206
imp 7974 89
imp 7973 7975
imp 7976 89
imp 7977 2810
imp 7938 7978
imp 7916 7979
all 7980
all 7981
all 7982
imp 207 7983
imp 1905 7984
all 7985
spec 2859 384 3280
spec 7986 930 7987
spec 7894 5 7988
= 0 930
= 246 1349
imp 7991 89
all 7992
imp 7993 89
spec 6955 930 6956
spec 256 653 3280
mp 7994 7995 7996
= 1 1349
refl 930
law 7999
subst 7998 930 0 3280 8000
mp 7990 7997 8001
intro 8002
mp 7807 7989 8003
= 0 5
spec 6955 5 6956
= 703 3369
imp 8007 89
all 8008
imp 8009 89
+ 3374 142
= 17 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8010 8016
imp 8017 89
imp 8018 89
imp 4555 8019
imp 8020 89
imp 8021 89
imp 364 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 4684 250
spec 2862 653 3280
spec 8031 5 8032
mp 8030 8033 3280
mp 326 8006 8034
subst 321 5 0 3280 4795
mp 8005 8035 8036
intro 8037
mp 1905 8004 8038
spec 7805 127 8039
spec 7723 17 8040
spec 7640 142 8041
imp 7542 1899
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 5131
imp 8048 89
imp 8049 89
imp 3342 8050
imp 8051 89
imp 8052 89
imp 7526 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 2553 8058
imp 8059 7568
imp 8060 89
s 7543
+ 8062 1
= 8063 7392
imp 8064 89
all 8065
imp 8066 89
+ 7397 7543
= 17 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8067 8073
imp 8074 89
imp 8075 89
imp 7389 8076
imp 8077 89
imp 8078 89
imp 364 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
= 184 7811
imp 8088 89
all 8089
imp 8090 89
imp 8091 1803
all 8092
all 8093
s 2953
* 8095 5
s 8096
= 703 8097
imp 8098 89
all 8099
imp 8100 89
* 1 8097
+ 8102 142
= 17 8103
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
imp 8101 8108
imp 8109 89
imp 8110 89
imp 8094 8111
imp 8112 89
imp 8113 89
imp 364 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
= 806 8097
imp 8123 89
all 8124
imp 8125 89
+ 8102 127
= 17 8127
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 8126 8132
imp 8133 89
imp 8134 89
imp 8094 8135
imp 8136 89
imp 8137 89
imp 364 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 119
imp 8122 8147
s 3283
= 184 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 1803
all 8154
all 8155
s 7382
* 8157 5
s 8158
= 703 8159
imp 8160 89
all 8161
imp 8162 89
* 1 8159
+ 8164 142
= 17 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8163 8170
imp 8171 89
imp 8172 89
imp 8156 8173
imp 8174 89
imp 8175 89
imp 364 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
= 806 8159
imp 8185 89
all 8186
imp 8187 89
+ 8164 127
= 17 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 8188 8194
imp 8195 89
imp 8196 89
imp 8156 8197
imp 8198 89
imp 8199 89
imp 364 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 119
imp 8184 8209
all 8210
spec 1873 930 3280
spec 8211 1 8212
spec 8148 1238 8213
mp 7417 8214 3280
* 2953 127
s 8216
+ 8217 1
= 8218 8097
imp 8219 89
all 8220
imp 8221 89
+ 8102 8216
= 17 8223
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 8222 8228
imp 8229 89
imp 8230 89
imp 8094 8231
imp 8232 89
imp 8233 89
imp 364 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 4684 8242
spec 2019 653 3280
spec 8243 5 8244
mp 8030 8245 3280
mp 8087 8215 8246
subst 8061 1 1238 8247 3280
mp 7525 8042 8248
mp 7496 8249 3280
mp 7469 8250 3280
subst 5461 7423 148 7429 8251
intro 8252
mp 5038 3280 3280
intro 8254
intro 8255
mp 7418 3280 8256
intro 8257
dne 8258
mp 5038 8253 8259
intro 8260
mp 7417 3280 3280
intro 8262
intro 8263
mp 7418 3280 8264
intro 8265
dne 8266
mp 7417 8261 8267
intro 8268
mp 7419 8269 3280
mp 7422 3280 8270
intro 8271
gen 8272
mp 7421 3280 8273
intro 8274
dne 8275
intro 8276
mp 2946 3280 3280
intro 8278
intro 8279
mp 2948 3280 8280
intro 8281
dne 8282
mp 2946 8277 8283
intro 8284
mp 2898 3280 3280
intro 8286
intro 8287
mp 2948 3280 8288
intro 8289
dne 8290
mp 2898 8285 8291
intro 8292
mp 2949 8293 3280
mp 7381 3280 8294
intro 8295
gen 8296
mp 2951 3280 8297
intro 8298
dne 8299
intro 8300
intro 8301
intro 8302
gen 8303
gen 8304
gen 8305
gen 8306
gen 8307
mp 3053 7380 8308
intro 8309
imp 1833 250
all 8311
imp 2862 8312
all 8313
imp 1817 250
all 8315
ind 2862
spec 1818 1 3280
mp 1817 8318 3280
subst 5883 1 51 8319 6040
spec 256 0 3280
subst 250 51 1 8320 8321
intro 8322
gen 8323
mp 8316 8317 8324
= 184 1349
imp 8326 89
all 8327
imp 8328 89
imp 8329 1803
all 8330
all 8331
* 5848 5
s 8333
= 806 8334
imp 8335 89
all 8336
imp 8337 89
* 1 8334
+ 8339 127
= 17 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 8338 8345
imp 8346 89
imp 8347 89
imp 8332 8348
imp 8349 89
imp 8350 89
imp 364 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
= 5 263
imp 8360 89
imp 2103 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8359 8366
spec 1857 5 3280
spec 8367 1 8368
mp 1833 8369 3280
subst 321 5 1848 3280 4795
= 246 258
imp 8372 89
all 8373
imp 8374 89
= 246 702
imp 8376 89
all 8377
imp 8378 89
= 246 709
imp 8380 89
all 8381
imp 8382 89
imp 250 8383
imp 8379 8384
spec 427 183 3280
spec 8385 1 8386
spec 256 17 3280
mp 8375 8387 8388
imp 2103 250
spec 8390 1 3280
mp 1847 8391 3280
mp 250 8389 8392
subst 250 1848 5 8371 8393
intro 8394
mp 1849 3280 3280
intro 8396
intro 8397
mp 1851 3280 8398
intro 8399
dne 8400
mp 1849 8395 8401
intro 8402
mp 1847 3280 3280
intro 8404
intro 8405
mp 1851 3280 8406
intro 8407
dne 8408
mp 1847 8403 8409
intro 8410
mp 1852 8411 3280
mp 326 3280 8412
intro 8413
gen 8414
mp 1854 8370 8415
intro 8416
dne 8417
intro 8418
gen 8419
intro 8420
gen 8421
mp 8314 8325 8422
mp 2863 8310 8423
intro 8424
= 127 1
= 1 18
= 13 0
mp 2841 3280 3280
intro 8429
intro 8430
mp 2843 3280 8431
intro 8432
dne 8433
mp 2835 8434 3280
subst 321 5 0 8435 4795
= 2 0
mp 2846 3280 3280
intro 8438
intro 8439
mp 2848 3280 8440
intro 8441
dne 8442
mp 2835 8443 3280
subst 5883 1 0 8444 6040
add0 0
law 8446
subst 8437 0 1 8445 8447
subst 8428 0 5 8436 8448
refl 8
law 8450
subst 8427 8 0 8449 8451
mp 2836 3280 3280
intro 8453
intro 8454
mp 2838 3280 8455
intro 8456
dne 8457
mp 2835 8458 3280
subst 8426 0 8 8452 8459
mp 2810 3280 8460
intro 8461
= 2698 0
imp 8463 1561
= 64 4880
imp 8465 89
imp 7587 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8463 89
imp 8472 5128
imp 4369 8473
imp 8474 89
imp 8471 8475
imp 8476 89
imp 8477 89
imp 8464 8478
imp 8479 89
imp 8480 89
imp 7571 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 5118 7257
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 7265
imp 8492 89
imp 8493 89
imp 7230 8494
imp 8495 89
imp 8496 89
imp 5088 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 5396 2759
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 2555 5128
imp 4369 8508
imp 8509 89
imp 8507 8510
imp 8511 89
imp 8512 89
imp 7211 8513
imp 8514 89
imp 8515 89
imp 5379 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
= 127 25
imp 8521 8522
imp 8502 8523
imp 8486 8524
= 4880 0
imp 8526 2554
= 64 3114
imp 8528 89
imp 6124 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8526 89
imp 8535 4627
imp 3324 8536
imp 8537 89
imp 8534 8538
imp 8539 89
imp 8540 89
imp 8527 8541
imp 8542 89
imp 8543 89
imp 6110 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 3240 295
= 64 831
imp 8551 89
imp 4617 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 3240 89
imp 8558 4627
imp 3324 8559
imp 8560 89
imp 8557 8561
imp 8562 89
imp 8563 89
imp 8550 8564
imp 8565 89
imp 8566 89
imp 4587 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 5898 7257
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 7238 4627
imp 3324 8578
imp 8579 89
imp 8577 8580
imp 8581 89
imp 8582 89
imp 7255 8583
imp 8584 89
imp 8585 89
imp 5884 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
= 142 8
imp 8591 8592
imp 8572 8593
imp 8549 8594
all 8595
= 3114 0
imp 8597 1403
= 64 4871
imp 8599 89
imp 3487 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8597 89
imp 8606 3409
imp 3403 8607
imp 8608 89
imp 8605 8609
imp 8610 89
imp 8611 89
imp 8598 8612
imp 8613 89
imp 8614 89
imp 3473 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 4438 295
= 64 864
imp 8622 89
imp 5661 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 4438 89
imp 8629 3409
imp 3403 8630
imp 8631 89
imp 8628 8632
imp 8633 89
imp 8634 89
imp 8621 8635
imp 8636 89
imp 8637 89
imp 5647 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 3240 320
imp 5945 8552
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8558 3409
imp 3403 8650
imp 8651 89
imp 8649 8652
imp 8653 89
imp 8654 89
imp 8644 8655
imp 8656 89
imp 8657 89
imp 5928 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 2810
imp 8643 8664
imp 8620 8665
all 8666
all 8667
* 864 142
= 8669 0
imp 8670 1403
* 1302 384
= 64 8672
imp 8673 89
imp 5742 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8670 89
imp 8680 3617
imp 3611 8681
imp 8682 89
imp 8679 8683
imp 8684 89
imp 8685 89
imp 8671 8686
imp 8687 89
imp 8688 89
imp 5728 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 4474 295
= 64 1302
imp 8696 89
imp 3693 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 4474 89
imp 8703 3617
imp 3611 8704
imp 8705 89
imp 8702 8706
imp 8707 89
imp 8708 89
imp 8695 8709
imp 8710 89
imp 8711 89
imp 3679 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 7883 2810
imp 8717 8718
imp 8694 8719
all 8720
all 8721
all 8722
imp 207 8723
imp 2555 8724
imp 2553 8725
imp 7972 2810
imp 7935 8727
imp 7913 8728
all 8729
all 8730
all 8731
imp 207 8732
imp 1905 8733
imp 4581 8734
all 8735
spec 2821 384 3280
spec 8736 142 8737
spec 8726 127 8738
mp 2833 8739 3280
mp 1605 8740 3280
mp 1440 8741 3280
spec 8668 17 8742
spec 8596 5 8743
spec 8525 1 8744
mp 2834 3280 3280
intro 8746
intro 8747
mp 2838 3280 8748
intro 8749
dne 8750
mp 2833 8751 3280
mp 2756 8745 8752
mp 2840 3280 3280
intro 8754
intro 8755
mp 2843 3280 8756
intro 8757
dne 8758
mp 2833 8759 3280
mp 2778 8753 8760
mp 2845 3280 3280
intro 8762
intro 8763
mp 2848 3280 8764
intro 8765
dne 8766
mp 2833 8767 3280
mp 2809 8761 8768
mp 2810 3280 8769
intro 8770
mp 2835 8462 8771
intro 8772
dne 8773
intro 8774
intro 8775
intro 8776
gen 8777
gen 8778
gen 8779
intro 8780
intro 8781
gen 8782
gen 8783
gen 8784
mp 2860 8425 8785
intro 8786
= 127 18
imp 5169 2759
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 8793 8510
imp 8794 89
imp 8795 89
imp 2757 8796
imp 8797 89
imp 8798 89
imp 5155 8799
imp 8800 89
imp 8801 89
all 8802
= 142 2654
imp 8597 320
imp 5945 8600
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8810 8609
imp 8811 89
imp 8812 89
imp 8805 8813
imp 8814 89
imp 8815 89
imp 5928 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
+ 142 127
= 1 8822
imp 8821 8823
imp 5087 2655
imp 8463 2655
imp 2664 5104
all 8827
all 8828
imp 8829 2685
imp 8830 89
imp 8831 89
imp 364 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
= 2697 4880
imp 8841 89
imp 8840 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
= 3250 69
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 8472 8852
imp 4369 8853
imp 8854 89
imp 8847 8855
imp 8856 89
imp 8857 89
imp 8826 8858
imp 8859 89
imp 8860 89
imp 8825 8861
imp 8862 89
= 8822 0
imp 4586 8864
imp 8526 8864
+ 1302 864
= 184 8867
imp 8868 89
all 8869
imp 8870 89
imp 8871 4603
all 8872
all 8873
+ 831 660
s 8875
* 8876 5
s 8877
= 806 8878
imp 8879 89
all 8880
imp 8881 89
* 1 8878
+ 8883 127
= 17 8884
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 8882 8889
imp 8890 89
imp 8891 89
imp 8874 8892
imp 8893 89
imp 8894 89
imp 364 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 8903 8529
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 8538
imp 8909 89
imp 8910 89
imp 8866 8911
imp 8912 89
imp 8913 89
imp 8865 8914
imp 8915 89
= 4871 0
imp 8917 320
= 64 3105
imp 8919 89
imp 5996 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8917 89
imp 8926 3617
imp 3611 8927
imp 8928 89
imp 8925 8929
imp 8930 89
imp 8931 89
imp 8918 8932
imp 8933 89
imp 8934 89
imp 5978 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
+ 384 142
= 1 8941
imp 8940 8942
all 8943
imp 8916 8944
= 3105 0
imp 8946 320
= 64 5047
imp 8948 89
imp 7953 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8946 89
imp 8955 3822
imp 3816 8956
imp 8957 89
imp 8954 8958
imp 8959 89
imp 8960 89
imp 8947 8961
imp 8962 89
imp 8963 89
imp 7939 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 321
all 8970
imp 8818 8971
all 8972
imp 5996 1470
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 1287 3617
imp 3611 8979
imp 8980 89
imp 8978 8981
imp 8982 89
imp 8983 89
imp 1469 8984
imp 8985 89
imp 8986 89
imp 5978 8987
imp 8988 89
imp 3986 320
imp 1065 4004
all 8991
all 8992
imp 8993 1100
imp 8994 89
imp 8995 89
imp 364 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 1640
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 1605 4033
imp 4027 9010
imp 9011 89
imp 9009 9012
imp 9013 89
imp 9014 89
imp 1624 9015
imp 9016 89
imp 9017 89
imp 8990 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 321
all 9024
imp 8989 9025
all 9026
all 9027
spec 2145 660 3280
spec 9028 2698 9029
spec 8973 2654 9030
spec 8945 59 9031
= 1432 660
imp 9033 89
imp 5118 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
= 3250 17
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 7238 9044
imp 4369 9045
imp 9046 89
imp 9039 9047
imp 9048 89
imp 9049 89
imp 7230 9050
imp 9051 89
imp 9052 89
imp 5088 9053
imp 9054 89
imp 3240 1561
= 1112 831
imp 9057 89
imp 4756 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 8558 7288
imp 3324 9064
imp 9065 89
imp 9063 9066
imp 9067 89
imp 9068 89
imp 9056 9069
imp 9070 89
imp 9071 89
imp 4741 9072
imp 9073 89
imp 5505 7257
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9079 8580
imp 9080 89
imp 9081 89
imp 7230 9082
imp 9083 89
imp 9084 89
imp 5491 9085
imp 9086 89
* 1 163
= 9088 3114
imp 9089 89
imp 8903 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
= 4459 163
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 8535 9100
imp 3324 9101
imp 9102 89
imp 9095 9103
imp 9104 89
imp 9105 89
imp 8866 9106
imp 9107 89
imp 9108 89
imp 8865 9109
imp 9110 89
imp 9087 9111
imp 9074 9112
imp 7238 9113
imp 8558 9114
imp 3335 9115
imp 4438 2554
= 1432 864
imp 9118 89
imp 3394 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
= 3404 17
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
imp 8629 9129
imp 3403 9130
imp 9131 89
imp 9124 9132
imp 9133 89
imp 9134 89
imp 9117 9135
imp 9136 89
imp 9137 89
imp 3341 9138
imp 9139 89
imp 5584 8552
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 8652
imp 9146 89
imp 9147 89
imp 9056 9148
imp 9149 89
imp 9150 89
imp 5570 9151
imp 9152 89
= 8941 0
imp 3340 9154
imp 8597 9154
+ 1563 1302
= 184 9157
imp 9158 89
all 9159
imp 9160 89
imp 9161 3363
all 9162
all 9163
s 2660
* 9165 5
s 9166
= 806 9167
imp 9168 89
all 9169
imp 9170 89
* 1 9167
+ 9172 127
= 17 9173
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 9171 9178
imp 9179 89
imp 9180 89
imp 9164 9181
imp 9182 89
imp 9183 89
imp 364 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
= 2697 4871
imp 9193 89
imp 9192 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
= 3404 69
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 8606 9204
imp 3403 9205
imp 9206 89
imp 9199 9207
imp 9208 89
imp 9209 89
imp 9156 9210
imp 9211 89
imp 9212 89
imp 9155 9213
imp 9214 89
imp 9153 9215
imp 9140 9216
imp 8558 9217
imp 8629 9218
imp 3565 9219
all 9220
imp 3570 4439
imp 4474 4439
imp 4654 3588
all 9224
all 9225
imp 9226 4673
imp 9227 89
imp 9228 89
imp 364 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
= 1432 1302
imp 9238 89
imp 9237 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
= 3612 17
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 8703 9249
imp 3611 9250
imp 9251 89
imp 9244 9252
imp 9253 89
imp 9254 89
imp 9223 9255
imp 9256 89
imp 9257 89
imp 9222 9258
imp 9259 89
imp 3693 8623
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 8629 3617
imp 3611 9266
imp 9267 89
imp 9265 9268
imp 9269 89
imp 9270 89
imp 8621 9271
imp 9272 89
imp 9273 89
imp 3679 9274
imp 9275 89
+ 653 17
= 9277 0
imp 3570 9278
imp 8917 9278
+ 2563 831
= 184 9281
imp 9282 89
all 9283
imp 9284 89
imp 9285 3588
all 9286
all 9287
+ 1302 653
s 9289
* 9290 5
s 9291
= 806 9292
imp 9293 89
all 9294
imp 9295 89
* 1 9292
+ 9297 127
= 17 9298
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 9296 9303
imp 9304 89
imp 9305 89
imp 9288 9306
imp 9307 89
imp 9308 89
imp 364 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
= 2697 3105
imp 9318 89
imp 9317 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
= 3612 69
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 8926 9329
imp 3611 9330
imp 9331 89
imp 9324 9332
imp 9333 89
imp 9334 89
imp 9280 9335
imp 9336 89
imp 9337 89
imp 9279 9338
imp 9339 89
imp 9276 9340
imp 9260 9341
imp 8629 9342
imp 8703 9343
imp 3770 9344
all 9345
all 9346
= 1302 0
imp 9348 89
imp 9348 1403
= 1432 1563
imp 9351 89
imp 3807 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
= 3817 17
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9349 9362
imp 3816 9363
imp 9364 89
imp 9357 9365
imp 9366 89
imp 9367 89
imp 9350 9368
imp 9369 89
imp 9370 89
imp 3776 9371
imp 9372 89
imp 3898 8697
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 8703 3822
imp 3816 9379
imp 9380 89
imp 9378 9381
imp 9382 89
imp 9383 89
imp 8695 9384
imp 9385 89
imp 9386 89
imp 3884 9387
imp 9388 89
imp 3775 2655
imp 8946 2655
imp 2664 3793
all 9392
all 9393
imp 9394 2685
imp 9395 89
imp 9396 89
imp 364 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
= 2697 5047
imp 9406 89
imp 9405 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
= 3817 69
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 8955 9417
imp 3816 9418
imp 9419 89
imp 9412 9420
imp 9421 89
imp 9422 89
imp 9391 9423
imp 9424 89
imp 9425 89
imp 9390 9426
imp 9427 89
imp 9389 9428
imp 9373 9429
imp 8703 9430
imp 9349 9431
imp 3981 9432
all 9433
all 9434
all 9435
= 1563 0
imp 9437 89
imp 9437 1403
= 1432 2563
imp 9440 89
imp 4018 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
= 4028 17
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 9438 9451
imp 4027 9452
imp 9453 89
imp 9446 9454
imp 9455 89
imp 9456 89
imp 9439 9457
imp 9458 89
imp 9459 89
imp 3987 9460
imp 9461 89
imp 4109 1640
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9467 9012
imp 9468 89
imp 9469 89
imp 1724 9470
imp 9471 89
imp 9472 89
imp 4095 9473
imp 9474 89
imp 3986 2655
= 5997 0
imp 9477 2655
imp 2664 4004
all 9479
all 9480
imp 9481 2685
imp 9482 89
imp 9483 89
imp 364 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
* 2563 384
= 2697 9493
imp 9494 89
imp 9492 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9477 89
= 4028 69
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
imp 9501 9506
imp 4027 9507
imp 9508 89
imp 9500 9509
imp 9510 89
imp 9511 89
imp 9478 9512
imp 9513 89
imp 9514 89
imp 9476 9515
imp 9516 89
imp 9475 9517
imp 9462 9518
imp 1605 9519
imp 9438 9520
imp 4195 9521
all 9522
all 9523
all 9524
all 9525
= 59 3347
imp 9527 89
all 9528
imp 9529 89
= 1 3515
imp 1716 9531
imp 9530 9532
all 9533
imp 9534 89
imp 4241 9535
imp 9536 89
imp 4232 2595
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
= 4242 17
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
imp 2555 9547
imp 4241 9548
imp 9549 89
imp 9542 9550
imp 9551 89
imp 9552 89
imp 2562 9553
imp 9554 89
imp 9555 89
imp 4201 9556
imp 9557 89
imp 4323 1640
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 1605 4247
imp 4241 9564
imp 9565 89
imp 9563 9566
imp 9567 89
imp 9568 89
imp 1724 9569
imp 9570 89
imp 9571 89
imp 4309 9572
imp 9573 89
imp 4200 2655
imp 2664 4218
all 9576
all 9577
imp 9578 2685
imp 9579 89
imp 9580 89
imp 364 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9589 2700
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
= 4242 69
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 2706 9599
imp 4241 9600
imp 9601 89
imp 9594 9602
imp 9603 89
imp 9604 89
imp 2659 9605
imp 9606 89
imp 9607 89
imp 9575 9608
imp 9609 89
imp 9574 9610
imp 9558 9611
imp 1605 9612
imp 2555 9613
imp 9537 9614
all 9615
all 9616
all 9617
all 9618
all 9619
spec 2733 660 3280
spec 9620 653 9621
spec 9526 384 9622
spec 9436 127 9623
spec 9347 17 9624
spec 9221 5 9625
spec 9116 1 9626
mp 4581 9627 3280
mp 7238 9628 3280
mp 2555 9629 3280
mp 9055 9630 3280
mp 8801 9631 3280
mp 8863 9032 9632
spec 8824 142 9633
mp 8549 9634 3280
mp 8804 3280 9635
intro 9636
gen 9637
mp 8803 3280 9638
intro 9639
dne 9640
mp 8788 3280 9641
intro 9642
gen 9643
mp 2777 3280 9644
intro 9645
dne 9646
intro 9647
intro 9648
intro 9649
gen 9650
gen 9651
gen 9652
intro 9653
intro 9654
intro 9655
gen 9656
gen 9657
gen 9658
mp 2822 8787 9659
intro 9660
imp 5087 8864
imp 8463 8864
imp 8871 5104
all 9664
all 9665
imp 9666 8892
imp 9667 89
imp 9668 89
imp 364 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
* 1 502
= 9678 4880
imp 9679 89
imp 9677 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
= 3250 502
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 8472 9690
imp 4369 9691
imp 9692 89
imp 9685 9693
imp 9694 89
imp 9695 89
imp 9663 9696
imp 9697 89
imp 9698 89
imp 9662 9699
imp 9700 89
imp 5118 2595
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 2555 9044
imp 4369 9707
imp 9708 89
imp 9706 9709
imp 9710 89
imp 9711 89
imp 2562 9712
imp 9713 89
imp 9714 89
imp 5088 9715
imp 9716 89
imp 4586 9154
imp 8526 9154
imp 9161 4603
all 9720
all 9721
imp 9722 9181
imp 9723 89
imp 9724 89
imp 364 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
* 1 2336
= 9734 3114
imp 9735 89
imp 9733 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
= 4459 2336
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 8535 9746
imp 3324 9747
imp 9748 89
imp 9741 9749
imp 9750 89
imp 9751 89
imp 9719 9752
imp 9753 89
imp 9754 89
imp 9718 9755
imp 9756 89
= 349 51
imp 9758 89
all 9759
imp 9760 89
spec 196 51 3280
= 3336 5
imp 9763 89
all 9764
imp 9765 89
imp 9766 4377
imp 3403 9767
imp 123 4377
imp 2053 9769
all 9770
spec 140 348 3280
spec 9771 831 9772
spec 9768 51 9773
mp 3324 3280 3280
intro 9775
intro 9776
mp 3334 3280 9777
intro 9778
dne 9779
mp 3324 9774 9780
mp 4586 9781 3280
mp 9761 9762 9782
intro 9783
dne 9784
intro 9785
mp 9718 3280 9786
= 0 4880
= 246 3114
imp 9789 89
all 9790
imp 9791 89
spec 6955 4880 6956
= 246 660
imp 9794 89
all 9795
imp 9796 89
= 246 4510
imp 9798 89
all 9799
imp 9800 89
imp 250 9801
imp 4444 9802
spec 427 660 3280
spec 9803 653 9804
= 0 660
imp 9806 89
= 2 831
imp 9808 89
all 9809
imp 9810 89
spec 7015 660 7016
spec 112 660 3280
mp 9811 9812 9813
subst 206 0 660 3280 7021
mp 3240 3280 9815
intro 9816
mp 9807 9814 9817
mp 3245 9805 9818
= 0 653
imp 9820 89
= 2 660
imp 9822 89
all 9823
imp 9824 89
spec 7015 653 7016
spec 112 653 3280
mp 9825 9826 9827
subst 206 0 653 3280 7021
mp 4439 3280 9829
intro 9830
mp 9821 9828 9831
mp 9797 9819 9832
mp 9792 9793 9833
= 1 3114
refl 4880
law 9836
subst 9835 4880 0 3280 9837
mp 9788 9834 9838
intro 9839
mp 8526 9840 3280
intro 9841
dne 9842
intro 9843
mp 9719 3280 9844
s 2336
+ 9846 1
= 9847 8878
imp 9848 89
all 9849
imp 9850 89
+ 8883 2336
= 17 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
imp 9851 9857
imp 9858 89
imp 9859 89
imp 9666 9860
imp 9861 89
imp 9862 89
imp 364 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
* 59 502
= 9872 4880
imp 9873 89
imp 9871 9874
imp 9875 89
spec 9739 59 3280
= 1194 9167
imp 9878 89
all 9879
imp 9880 89
+ 9172 1192
= 17 9882
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
imp 9881 9887
imp 9888 89
imp 9889 89
imp 9722 9890
imp 9891 89
imp 9892 89
imp 364 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 4756 9901
imp 824 3363
all 9903
all 9904
imp 9905 918
imp 9906 89
imp 9907 89
imp 364 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
+ 2563 653
= 184 9917
imp 9918 89
all 9919
imp 9920 89
imp 9921 3363
all 9922
all 9923
* 653 127
s 9925
+ 9926 1
+ 1302 142
s 9928
* 9929 5
s 9930
= 9927 9931
imp 9932 89
all 9933
imp 9934 89
* 1 9931
+ 9936 9925
= 17 9937
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
imp 9935 9942
imp 9943 89
imp 9944 89
imp 9924 9945
imp 9946 89
imp 9947 89
imp 364 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9916 9956
all 9957
= 703 2873
imp 9959 89
all 9960
imp 9961 89
+ 2878 142
= 17 9963
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 9962 9968
imp 9969 89
imp 9970 89
imp 7576 9971
imp 9972 89
imp 9973 89
imp 364 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 824 3588
all 9983
all 9984
imp 9985 918
imp 9986 89
imp 9987 89
imp 364 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
+ 3283 653
= 184 9997
imp 9998 89
all 9999
imp 10000 89
imp 10001 3588
all 10002
all 10003
+ 1563 142
s 10005
* 10006 5
s 10007
= 1194 10008
imp 10009 89
all 10010
imp 10011 89
* 1 10008
+ 10013 1192
= 17 10014
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
imp 10012 10019
imp 10020 89
imp 10021 89
imp 10004 10022
imp 10023 89
imp 10024 89
imp 364 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 9996 10033
all 10034
all 10035
imp 6124 10036
imp 824 3793
all 10038
all 10039
imp 10040 918
imp 10041 89
imp 10042 89
imp 364 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 1188 3793
all 10052
all 10053
imp 10054 1212
imp 10055 89
imp 10056 89
imp 364 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 10051 10065
all 10066
all 10067
imp 9916 10068
all 10069
spec 1229 831 3280
spec 10070 384 10071
spec 10037 5 10072
mp 9982 10073 3280
spec 9958 142 10074
spec 9902 1 10075
mp 5118 10076 3280
mp 9871 3280 10077
* 69 2336
= 10079 1
* 5 127
* 10081 1432
* 2459 10081
= 10083 1
* 660 1432
* 831 10081
= 10086 3250
refl 10085
law 10088
subst 10087 1432 653 3280 10089
* 1 10081
= 10083 10091
refl 10082
law 10093
subst 10092 10081 660 3280 10094
subst 10084 10085 4880 10090 10095
* 5 2464
* 1 10097
= 1 10083
* 1 2464
* 5 10100
* 127 142
* 5 10102
* 17 10103
= 10104 1
* 64 2464
* 5 17
* 10107 1
* 5 70
= 10108 10109
spec 86 1 3280
spec 85 5 10111
spec 10110 2464 10112
* 59 2464
* 69 10102
* 1 10102
= 10115 10116
= 70 1432
spec 66 5 3280
spec 10118 1 10119
refl 10114
law 10121
subst 10117 59 64 10120 10122
= 1 10115
* 163 1
* 127 59
= 10125 10126
all 10127
spec 86 5 3280
spec 10128 1 10129
spec 84 2464 10130
subst 10124 10114 10101 10131 10122
subst 10105 10114 10106 10123 10132
subst 10105 10106 10098 10113 10133
* 127 1432
* 5 10135
* 142 10081
* 17 10137
= 10138 70
= 10137 1
* 5 2336
= 10141 59
refl 9678
law 10143
subst 10142 502 2464 5266 10144
* 1112 17
* 5 142
* 10147 1
* 5 1480
= 10148 10149
spec 85 127 10111
spec 10150 17 10151
* 302 17
* 2242 127
= 10154 1112
spec 5264 1 5265
refl 10153
law 10157
subst 10155 302 1112 10156 10158
= 1 10154
* 2242 1
* 142 59
= 10161 10162
* 2210 1
* 384 59
= 10164 10165
all 10166
spec 86 127 3280
spec 10167 1 10168
spec 10163 17 10169
subst 10160 10153 10135 10170 10158
subst 10140 10153 10146 10159 10171
subst 10140 10146 9678 10152 10172
subst 10140 9678 10100 10145 10173
refl 10136
law 10175
subst 10139 10135 10100 10174 10176
* 2459 1
* 17 1480
= 10178 10179
spec 10128 127 10129
spec 10180 1432 10181
subst 10084 10136 10101 10177 10182
subst 10084 10101 10098 10134 10183
subst 10099 10082 10098 10184 10094
* 64 502
* 10107 2336
= 10187 10108
refl 10186
law 10189
subst 10188 502 2464 5266 10190
= 10079 9734
refl 9872
law 10193
subst 10192 59 64 10120 10194
subst 10080 10186 10106 10191 10195
subst 10080 10106 10098 10113 10196
subst 10080 10098 10082 10185 10197
subst 10080 10082 4880 10096 10198
mp 9873 10078 10199
intro 10200
mp 9876 9877 10201
intro 10202
mp 9741 3280 10203
= 4459 142
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
= 3404 384
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
= 3404 2210
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
imp 3409 10219
imp 10214 10220
imp 3565 10221
imp 3617 9329
imp 9249 10223
imp 3770 10224
all 10225
spec 2537 831 3280
spec 10226 127 10227
spec 10222 17 10228
mp 3335 10229 3280
= 5263 831
imp 10231 89
imp 6124 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 8558 10209
imp 3324 10238
imp 10239 89
imp 10237 10240
imp 10241 89
imp 10242 89
imp 4425 10243
imp 10244 89
imp 10245 89
imp 6110 10246
imp 10247 89
imp 6203 8623
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10253 8632
imp 10254 89
imp 10255 89
imp 4440 10256
imp 10257 89
imp 10258 89
imp 6188 10259
imp 10260 89
imp 10261 8631
imp 5996 8697
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 8706
imp 10268 89
imp 10269 89
imp 4475 10270
imp 10271 89
imp 10272 89
imp 5978 10273
imp 10274 89
imp 10275 8705
all 10276
imp 7953 1470
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 1287 3822
imp 3816 10283
imp 10284 89
imp 10282 10285
imp 10286 89
imp 10287 89
imp 1469 10288
imp 10289 89
imp 10290 89
imp 7939 10291
imp 10292 89
imp 10293 10284
all 10294
all 10295
spec 1506 831 3280
spec 10296 660 10297
spec 10277 384 10298
spec 10262 127 10299
mp 10248 10300 3280
mp 3324 10301 9780
mp 8558 10302 3280
mp 10209 10230 10303
imp 4439 1561
imp 4756 7232
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 7238 7288
imp 3324 10311
imp 10312 89
imp 10310 10313
imp 10314 89
imp 10315 89
imp 10305 10316
imp 10317 89
imp 10318 89
imp 4741 10319
imp 10320 89
imp 3394 8552
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 8652
imp 10327 89
imp 10328 89
imp 4425 10329
imp 10330 89
imp 10331 89
imp 3341 10332
imp 10333 89
imp 10334 8651
imp 4438 320
imp 5996 8623
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 9268
imp 10342 89
imp 10343 89
imp 10336 10344
imp 10345 89
imp 10346 89
imp 5978 10347
imp 10348 89
imp 10349 9267
all 10350
spec 10296 653 10297
spec 10351 142 10352
spec 10335 17 10353
mp 10321 10354 3280
mp 3324 10355 9780
mp 7238 10356 3280
mp 7288 10304 10357
intro 10358
intro 10359
mp 9748 10204 10360
intro 10361
mp 9751 9845 10362
intro 10363
mp 9754 9787 10364
intro 10365
intro 10366
mp 2594 3280 3280
intro 10368
intro 10369
mp 9702 3280 10370
intro 10371
dne 10372
mp 2594 10367 10373
intro 10374
mp 5118 3280 3280
intro 10376
intro 10377
mp 9702 3280 10378
intro 10379
dne 10380
mp 5118 10375 10381
intro 10382
mp 9703 10383 3280
mp 9757 3280 10384
intro 10385
gen 10386
mp 9705 3280 10387
intro 10388
dne 10389
intro 10390
mp 9708 3280 3280
intro 10392
intro 10393
mp 9710 3280 10394
intro 10395
dne 10396
mp 9708 10391 10397
intro 10398
mp 9706 3280 3280
intro 10400
intro 10401
mp 9710 3280 10402
intro 10403
dne 10404
mp 9706 10399 10405
intro 10406
mp 9711 3280 3280
intro 10408
intro 10409
mp 9713 3280 10410
intro 10411
dne 10412
mp 9711 10407 10413
intro 10414
mp 2562 3280 3280
intro 10416
intro 10417
mp 9713 3280 10418
intro 10419
dne 10420
mp 2562 10415 10421
intro 10422
mp 9714 3280 3280
intro 10424
intro 10425
mp 9716 3280 10426
intro 10427
dne 10428
mp 9714 10423 10429
intro 10430
mp 5088 3280 3280
intro 10432
intro 10433
mp 9716 3280 10434
intro 10435
dne 10436
mp 5088 10431 10437
intro 10438
mp 9717 10439 3280
intro 10440
mp 2596 3280 10370
intro 10442
dne 10443
mp 2594 10441 10444
intro 10445
mp 2593 3280 3280
intro 10447
intro 10448
mp 2596 3280 10449
intro 10450
dne 10451
mp 2593 10446 10452
intro 10453
mp 2597 10454 3280
mp 9701 3280 10455
intro 10456
gen 10457
mp 2599 3280 10458
intro 10459
dne 10460
intro 10461
mp 2608 3280 3280
intro 10463
intro 10464
mp 2610 3280 10465
intro 10466
dne 10467
mp 2608 10462 10468
intro 10469
mp 2600 3280 3280
intro 10471
intro 10472
mp 2610 3280 10473
intro 10474
dne 10475
mp 2600 10470 10476
intro 10477
mp 2611 3280 3280
intro 10479
intro 10480
mp 2613 3280 10481
intro 10482
dne 10483
mp 2611 10478 10484
intro 10485
mp 2613 3280 10418
intro 10487
dne 10488
mp 2562 10486 10489
intro 10490
mp 2614 3280 3280
intro 10492
intro 10493
mp 2616 3280 10494
intro 10495
dne 10496
mp 2614 10491 10497
intro 10498
mp 2561 3280 3280
intro 10500
intro 10501
mp 2616 3280 10502
intro 10503
dne 10504
mp 2561 10499 10505
intro 10506
mp 2617 10507 3280
intro 10508
intro 10509
intro 10510
intro 10511
intro 10512
gen 10513
gen 10514
gen 10515
gen 10516
gen 10517
gen 10518
gen 10519
mp 2734 9661 10520
intro 10521
imp 436 985
imp 985 436
imp 10524 89
imp 10523 10525
imp 638 2503
all 10527
imp 521 1034
imp 458 10529
all 10530
= 59 161
imp 10532 89
all 10533
imp 10534 89
imp 10535 458
imp 458 10535
imp 10537 89
imp 10536 10538
imp 10539 89
imp 10531 10540
all 10541
spec 2529 5 3280
spec 10542 1 10543
spec 2527 17 10544
mp 1892 3280 3280
intro 10546
intro 10547
mp 1894 3280 10548
intro 10549
dne 10550
spec 1891 1 10551
mp 638 10552 3280
mp 1716 10553 3280
subst 638 1 127 10554 3280
mp 2268 3280 10555
intro 10556
dne 10557
intro 10558
intro 10559
gen 10560
mp 10528 10545 10561
mp 10523 3280 3280
intro 10563
intro 10564
mp 10526 10562 10565
intro 10566
dne 10567
mp 436 10568 3280
mp 985 3280 10569
intro 10570
intro 10571
intro 10572
intro 10573
gen 10574
gen 10575
gen 10576
mp 2538 10522 10577
intro 10578
imp 2468 458
imp 458 2468
imp 10581 89
imp 10580 10582
= 59 10102
imp 10584 89
all 10585
imp 10586 89
imp 10587 565
imp 565 10587
imp 10589 89
imp 10588 10590
imp 10591 89
imp 10531 10592
imp 10535 638
imp 638 10535
imp 10595 89
imp 10594 10596
imp 10597 89
imp 2505 10598
all 10599
spec 2517 5 3280
spec 10600 17 10601
spec 10593 1 10602
mp 2521 10603 3280
mp 10580 3280 3280
intro 10605
intro 10606
mp 10583 10604 10607
intro 10608
dne 10609
= 302 1112
spec 66 17 3280
spec 10611 5 10612
subst 981 69 10107 10613 3280
mp 2468 10610 10614
intro 10615
mp 2522 3280 10616
= 1 502
subst 10618 69 10107 10613 6947
= 70 163
imp 10620 89
all 10621
imp 10622 89
imp 7074 10623
spec 439 1 3280
spec 438 5 10625
spec 10624 17 10626
mp 458 10627 3280
subst 981 10107 69 10619 10628
intro 10629
mp 2523 10617 10630
intro 10631
intro 10632
gen 10633
gen 10634
gen 10635
mp 2530 10579 10636
intro 10637
* 17 51
spec 53 17 3280
= 59 163
imp 10641 89
all 10642
imp 10643 89
imp 565 2490
imp 458 10645
all 10646
imp 10647 89
imp 2486 10648
imp 10649 89
imp 10650 89
imp 97 10651
imp 10652 89
= 55 127
imp 10654 89
all 10655
imp 10656 89
imp 638 2490
imp 565 10658
all 10659
imp 10660 89
imp 10657 10661
imp 10662 89
imp 10663 89
imp 2486 10664
imp 10665 89
= 59 2336
imp 10667 89
all 10668
imp 10669 89
* 142 51
= 59 10671
imp 10672 89
all 10673
imp 10674 89
imp 10670 10675
imp 10535 10676
imp 10666 10677
= 55 142
imp 10679 89
all 10680
imp 10681 89
imp 521 2490
imp 638 10683
all 10684
imp 10685 89
imp 10682 10686
imp 10687 89
imp 10688 89
imp 10657 10689
imp 10690 89
= 59 10639
imp 10692 89
all 10693
imp 10694 89
imp 2463 10695
imp 2468 10696
imp 10691 10697
all 10698
imp 2444 638
imp 521 10700
all 10701
imp 10702 89
imp 2436 10703
imp 10704 89
imp 10705 89
imp 2440 10706
imp 10707 89
imp 2458 2468
imp 2463 10709
imp 10708 10710
all 10711
all 10712
spec 2475 1 3280
spec 2474 5 10714
spec 10713 51 10715
spec 10699 17 10716
spec 10678 1 10717
spec 2501 1 3280
spec 2500 5 10719
mp 2505 10720 3280
mp 10653 10718 10721
= 1432 70
spec 10642 17 3280
spec 10611 1 10612
subst 7043 70 1432 10725 7040
mp 10723 10724 10726
intro 10727
mp 10644 10722 10728
mp 2509 10729 3280
subst 981 10639 17 10640 10730
intro 10731
mp 2510 3280 10732
= 70 142
imp 10734 89
all 10735
imp 10736 89
= 70 2242
imp 10738 89
all 10739
imp 10740 89
imp 10737 10741
spec 438 17 10625
spec 10742 5 10743
mp 565 10744 3280
intro 10745
mp 2511 10733 10746
intro 10747
intro 10748
gen 10749
gen 10750
gen 10751
mp 2518 10638 10752
intro 10753
spec 97 5 3280
mp 2486 3280 10755
spec 97 1 3280
mp 97 3280 10757
spec 2478 1 3280
spec 2477 51 10759
spec 10527 1 3280
mp 565 10761 3280
mp 458 10762 3280
mp 1034 10760 10763
intro 10764
intro 10765
gen 10766
mp 2493 10758 10767
intro 10768
mp 2496 10756 10769
intro 10770
intro 10771
gen 10772
gen 10773
mp 2502 10754 10774
intro 10775
spec 92 5 3280
subst 985 5 1 3280 10777
intro 10778
gen 10779
gen 10780
mp 2479 10776 10781
intro 10782
* 127 653
= 59 10784
imp 10785 89
all 10786
imp 10787 89
= 59 938
imp 10789 89
all 10790
imp 10791 89
* 142 660
= 59 10793
imp 10794 89
all 10795
imp 10796 89
* 142 653
= 59 10798
imp 10799 89
all 10800
imp 10801 89
imp 10802 458
imp 10797 10803
all 10804
imp 10805 89
imp 10792 10806
imp 10807 89
imp 10808 89
imp 10788 10809
imp 10810 89
imp 10811 89
all 10812
* 384 831
= 59 10814
imp 10815 89
all 10816
imp 10817 89
imp 10818 2162
all 10819
imp 10820 89
imp 458 10821
imp 10822 89
imp 10823 89
imp 10797 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
spec 2427 10147 3280
spec 10829 10081 10830
= 70 10102
imp 10832 89
all 10833
imp 10834 89
= 302 938
imp 10836 89
all 10837
imp 10838 89
= 302 10784
imp 10840 89
all 10841
imp 10842 89
mp 10808 3280 3280
intro 10844
intro 10845
mp 10810 3280 10846
intro 10847
dne 10848
mp 10805 3280 3280
intro 10850
intro 10851
mp 10807 10849 10852
intro 10853
dne 10854
spec 10804 17 10855
= 2454 2454
spec 10841 384 3280
refl 2454
law 10859
mp 10857 10858 10860
intro 10861
mp 10843 10856 10862
= 2459 2459
spec 10837 142 3280
refl 2459
law 10866
mp 10864 10865 10867
intro 10868
mp 10839 10863 10869
* 142 384
= 302 10871
imp 10872 89
all 10873
imp 10874 89
= 70 10871
imp 10876 89
all 10877
imp 10878 89
imp 985 1484
imp 2268 10880
imp 981 1340
imp 1444 10882
all 10883
spec 989 17 3280
spec 10884 5 10885
spec 10881 10102 10886
= 302 10798
imp 10888 89
all 10889
imp 10890 89
= 302 10793
imp 10892 89
all 10893
imp 10894 89
* 384 660
= 59 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 565
imp 10818 10901
= 70 10798
imp 10903 89
all 10904
imp 10905 89
all 10902
imp 10907 89
imp 10906 10908
= 70 10793
imp 10910 89
all 10911
imp 10912 89
imp 10909 89
imp 10914 89
imp 10913 10915
mp 10914 3280 3280
intro 10917
intro 10918
mp 10916 3280 10919
intro 10920
dne 10921
mp 10907 3280 3280
intro 10923
intro 10924
mp 10909 10922 10925
intro 10926
dne 10927
spec 10902 17 10928
mp 10895 10929 3280
mp 10891 10930 3280
mp 432 10887 10931
= 59 6658
imp 10933 89
all 10934
imp 10935 89
* 384 17
* 10937 1
= 10938 2210
imp 10939 89
all 10940
imp 10941 89
imp 981 10942
* 653 17
* 10944 1
* 653 5
= 10945 10946
imp 10947 89
all 10948
imp 10949 89
imp 981 10950
all 10951
spec 2431 127 3280
spec 10952 1 10953
spec 10943 142 10954
imp 2826 2444
imp 2546 10956
= 1336 653
imp 10958 89
all 10959
imp 10960 89
all 10957
imp 10962 89
imp 10961 10963
= 1336 660
imp 10965 89
all 10966
imp 10967 89
imp 10964 89
imp 10969 89
imp 10968 10970
mp 10969 3280 3280
intro 10972
intro 10973
mp 10971 3280 10974
intro 10975
dne 10976
mp 10962 3280 3280
intro 10978
intro 10979
mp 10964 10977 10980
intro 10981
dne 10982
spec 10957 1 10983
= 10161 10793
imp 10985 89
all 10986
imp 10987 89
imp 10942 981
imp 1605 10989
imp 10950 981
imp 2555 10991
all 10992
spec 1296 127 3280
spec 10993 1 10994
spec 10990 653 10995
mp 1440 10996 3280
= 1 2242
refl 302
law 10999
subst 10998 302 5 3280 11000
mp 10913 3280 3280
intro 11002
intro 11003
mp 10916 3280 11004
intro 11005
dne 11006
subst 10818 5 302 11001 11007
mp 10988 10997 11008
mp 2826 10984 11009
= 10161 10798
imp 11011 89
all 11012
imp 11013 89
spec 10990 384 10995
mp 1440 11015 3280
mp 10906 3280 3280
intro 11017
intro 11018
mp 10909 10922 11019
intro 11020
dne 11021
subst 10900 5 302 11001 11022
mp 11014 11016 11023
mp 2444 11010 11024
mp 521 10955 11025
subst 10936 302 5 3280 11026
mp 10879 10932 11027
mp 10875 3280 11028
intro 11029
gen 11030
mp 984 10870 11031
intro 11032
dne 11033
mp 10835 3280 11034
intro 11035
gen 11036
mp 10813 10831 11037
intro 11038
dne 11039
mp 2468 3280 11040
intro 11041
= 1 2464
= 1112 0
spec 49 17 3280
subst 11044 0 5 8036 11045
refl 10107
law 11047
subst 11043 10107 0 11046 11048
spec 102 1 3280
subst 981 0 10107 11049 11050
mp 2468 3280 11051
intro 11052
mp 1905 11042 11053
intro 11054
dne 11055
intro 11056
intro 11057
intro 11058
gen 11059
gen 11060
gen 11061
gen 11062
gen 11063
mp 2476 10783 11064
intro 11065
* 2336 1
= 11067 161
imp 11068 89
all 11069
imp 11070 89
spec 11069 1 3280
* 2336 5
= 11073 1
* 127 70
* 142 163
= 11076 1480
refl 11075
law 11078
subst 11077 70 5 3280 11079
= 1 11076
= 11076 1
subst 11077 70 1432 10725 11079
subst 11082 10135 10100 10174 11083
subst 11081 11075 10100 11084 11079
* 2464 1
* 10102 5
= 11087 1
* 17 1112
* 127 10147
= 11090 1
* 1432 127
* 10081 1
* 5 302
= 11093 11094
spec 85 17 10111
spec 11095 127 11096
* 70 127
* 163 142
= 11099 5263
refl 11098
law 11101
subst 11100 70 1432 10725 11102
= 1 11099
all 10163
spec 86 17 3280
spec 11105 1 11106
spec 10127 127 11107
subst 11104 11098 11089 11108 11102
subst 11091 11098 11092 11103 11109
subst 11091 11092 10100 11097 11110
* 17 302
* 127 2242
= 11113 302
refl 11112
law 11115
subst 11114 302 1112 10156 11116
* 10102 1
* 127 1480
= 11118 11119
spec 11105 127 11106
spec 11120 1 11121
subst 11088 11112 11089 11117 11122
subst 11088 11089 10100 11111 11123
= 11073 64
refl 1288
law 11126
subst 11125 502 2464 5266 11127
subst 11074 11086 10100 11124 11128
subst 11074 10100 11075 11085 11129
subst 11074 11075 163 11080 11130
mp 1289 11072 11131
intro 11132
mp 11071 3280 11133
intro 11134
gen 11135
mp 980 3280 11136
intro 11137
dne 11138
intro 11139
gen 11140
gen 11141
gen 11142
mp 2432 11066 11143
intro 11144
= 25 17
imp 11146 89
all 11147
imp 11148 89
imp 5882 89
all 11150
imp 11151 89
imp 521 2162
all 11153
imp 11154 89
imp 458 11155
imp 11156 89
imp 11157 89
imp 638 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 11152 11163
= 25 142
imp 11165 89
all 11166
imp 11167 89
imp 11168 2422
all 11169
spec 2425 5 3280
spec 11170 5 11171
spec 11164 1 11172
spec 107 5 3280
mp 11149 11173 11174
gen 11175
gen 11176
mp 2428 11145 11177
intro 11178
= 25 258
imp 11180 89
all 11181
imp 11182 89
imp 11183 2422
all 11184
all 11185
imp 2425 11186
all 11187
= 25 0
imp 11189 89
all 11190
imp 11191 89
imp 11192 2422
all 11193
all 11194
ind 2425
imp 565 2152
all 11197
imp 11198 89
imp 92 11199
imp 11200 89
imp 11201 89
imp 458 11202
imp 11203 89
spec 2420 1 3280
= 70 17
imp 11206 89
all 11207
imp 11208 89
imp 565 565
imp 458 11210
all 11211
imp 11212 89
imp 11209 11213
imp 11214 89
imp 11215 89
imp 981 11216
imp 11217 89
spec 2150 5 3280
mp 11192 11219 3280
subst 321 5 0 11220 4795
spec 2160 1 3280
subst 11218 0 5 11221 11222
mp 11204 11205 11223
intro 11224
intro 11225
gen 11226
gen 11227
mp 11195 11196 11228
imp 295 5883
= 303 17
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
imp 280 11235
imp 11236 89
imp 301 11237
imp 11238 89
imp 11230 11239
imp 11240 89
imp 11241 89
all 11242
spec 346 1 3280
spec 345 5 11244
imp 2413 89
all 11246
imp 11247 89
imp 2294 89
all 11249
= 25 384
imp 11251 89
all 11252
imp 11253 89
imp 11254 2422
= 25 653
imp 11256 89
all 11257
imp 11258 89
imp 11259 2422
all 11260
spec 11261 1 3280
spec 11255 17 11262
= 7 702
imp 11264 89
all 11265
imp 11266 89
spec 442 1 3280
spec 441 127 11268
= 128 702
imp 11270 89
all 11271
imp 11272 89
spec 6899 258 6912
mp 11238 3280 3280
intro 11275
intro 11276
mp 11240 3280 11277
intro 11278
dne 11279
= 0 17
imp 11281 89
= 2 127
imp 11283 89
all 11284
imp 11285 89
spec 7015 17 7016
spec 112 17 3280
mp 11286 11287 11288
subst 206 0 17 3280 7021
mp 295 3280 11290
intro 11291
mp 11282 11289 11292
mp 301 11280 11293
mp 280 3280 3280
intro 11295
intro 11296
mp 11236 11294 11297
intro 11298
dne 11299
mp 280 11274 11300
mp 11273 11301 3280
mp 11267 11269 11302
mp 517 11263 11303
imp 2444 2278
all 11305
imp 11306 89
imp 638 11307
imp 11308 89
imp 11309 89
imp 521 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
spec 11313 1 3280
= 17 127
imp 1561 11317
= 246 384
imp 11319 89
all 11320
imp 11321 89
+ 1336 127
= 11323 142
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 2335 11328
imp 11329 89
imp 11322 11330
imp 11331 89
imp 11318 11332
imp 11333 89
imp 2444 458
imp 638 11335
all 11336
imp 11337 89
imp 521 11338
imp 11339 89
imp 11340 89
imp 565 11341
imp 11342 89
imp 11343 11312
imp 11334 11344
= 5 142
imp 2554 11346
= 246 653
imp 11348 89
all 11349
imp 11350 89
+ 1606 17
= 11352 384
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
imp 824 11357
imp 11358 89
imp 11351 11359
imp 11360 89
imp 11347 11361
imp 11362 89
imp 2826 458
imp 565 11364
all 11365
imp 11366 89
imp 2444 11367
imp 11368 89
imp 11369 89
imp 458 11370
imp 11371 89
imp 2826 11335
all 11373
imp 11374 89
imp 521 11375
imp 11376 89
imp 11377 89
imp 2444 11378
imp 11379 89
imp 11372 11380
imp 11363 11381
all 11382
imp 4439 2388
+ 2601 17
= 11385 127
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
imp 1065 11390
imp 11391 89
imp 9797 11392
imp 11393 89
imp 11384 11394
imp 11395 89
imp 2546 458
imp 565 11397
all 11398
imp 11399 89
imp 2826 11400
imp 11401 89
imp 11402 89
imp 458 11403
imp 11404 89
imp 2546 2171
all 11406
imp 11407 89
imp 565 11408
imp 11409 89
imp 11410 89
imp 2826 11411
imp 11412 89
imp 11405 11413
imp 11396 11414
all 11415
all 11416
spec 2418 127 3280
spec 11417 17 11418
spec 11383 5 11419
spec 11345 1 11420
mp 2405 11421 3280
mp 2294 11422 3280
mp 2413 11316 11423
intro 11424
mp 11315 3280 11425
intro 11426
gen 11427
mp 11250 11304 11428
intro 11429
dne 11430
mp 11248 3280 11431
intro 11432
gen 11433
mp 11243 11245 11434
intro 11435
dne 11436
mp 2422 3280 11437
intro 11438
subst 11218 0 5 8036 11222
mp 11204 11205 11440
intro 11441
mp 2422 3280 11442
intro 11443
mp 1905 11439 11444
intro 11445
dne 11446
intro 11447
gen 11448
gen 11449
intro 11450
gen 11451
mp 11188 11229 11452
mp 2426 11179 11453
intro 11454
imp 521 11335
all 11456
imp 11457 89
imp 521 11458
imp 11459 89
imp 11460 89
imp 638 11461
imp 11462 89
imp 11463 11312
imp 2444 2162
all 11465
imp 11466 89
imp 458 11467
imp 11468 89
imp 11469 89
imp 521 11470
imp 11471 89
imp 565 11335
all 11473
imp 11474 89
imp 521 11475
imp 11476 89
imp 11477 89
imp 458 11478
imp 11479 89
imp 11472 11480
all 11481
spec 2182 17 3280
spec 11482 127 11483
spec 11464 1 11484
+ 142 1336
= 2220 11486
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
+ 142 10946
+ 384 1606
= 11494 11495
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
imp 11343 11463
imp 11502 11503
* 660 5
+ 384 11505
+ 127 2601
= 11506 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 521 11364
all 11515
imp 11516 89
imp 2444 11517
imp 11518 89
imp 11519 89
imp 638 11520
imp 11521 89
imp 11522 11372
imp 11514 11523
all 11524
* 831 5
+ 142 11526
+ 127 3250
= 11527 11528
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 638 11397
all 11536
imp 11537 89
imp 2826 11538
imp 11539 89
imp 11540 89
imp 565 11541
imp 11542 89
imp 11543 11405
imp 11535 11544
all 11545
all 11546
spec 2299 127 3280
spec 11547 5 11548
spec 11525 17 11549
spec 11504 1 11550
imp 1561 296
+ 1336 5
= 11553 142
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 2345 11558
imp 11559 89
imp 11322 11560
imp 11561 89
imp 11552 11562
imp 11563 89
+ 17 10946
= 11565 11495
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11564 11572
imp 320 1889
= 331 384
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 330 11579
imp 11580 89
imp 326 11581
imp 11582 89
imp 11574 11583
imp 11584 89
+ 653 302
= 2198 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 11585 11593
all 11594
spec 2386 17 3280
spec 11595 127 11596
spec 11573 5 11597
mp 2405 11598 3280
mp 11493 11551 11599
mp 2294 11600 3280
mp 2286 11485 11601
intro 11602
intro 11603
gen 11604
gen 11605
gen 11606
gen 11607
mp 2419 11455 11608
intro 11609
imp 295 206
= 6974 142
imp 11612 89
imp 2304 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 301 11618
imp 11619 89
imp 11611 11620
imp 11621 89
imp 11622 89
all 11623
= 281 384
imp 11625 89
imp 280 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 326 11631
imp 11632 89
imp 2322 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
spec 2330 17 3280
spec 11638 5 11639
+ 384 1480
= 2243 11641
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
spec 11646 1 3280
+ 5 70
+ 127 7035
= 11650 11651
spec 2378 0 3280
= 2198 1
+ 163 17
= 11655 1
* 127 0
+ 142 11657
= 1 11658
= 11658 1
+ 127 0
add0 127
law 11662
= 11658 143
refl 11651
law 11665
subst 11664 7035 0 7037 11666
subst 11660 11661 127 11663 11667
subst 11659 11651 127 11668 11666
= 5 127
imp 295 11670
+ 302 17
= 11672 142
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
imp 881 11677
imp 11678 89
imp 301 11679
imp 11680 89
imp 11671 11681
imp 11682 89
= 162 384
imp 11684 89
imp 2345 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
imp 513 11690
imp 11691 89
imp 1693 11692
imp 11693 89
imp 1403 1889
+ 1480 5
= 11696 384
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 2304 11701
imp 11702 89
imp 513 11703
imp 11704 89
imp 11695 11705
imp 11706 89
imp 11707 11612
imp 11694 11708
= 7 653
imp 11710 89
all 11711
imp 11712 89
+ 10937 1
= 11714 653
imp 11715 89
imp 11713 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 11322 11721
imp 11722 89
imp 1624 11723
imp 11724 89
imp 1561 2899
= 11553 653
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 2345 11731
imp 11732 89
imp 11322 11733
imp 11734 89
imp 11726 11735
imp 11736 89
imp 11737 2347
imp 11725 11738
all 11739
= 2305 660
imp 11741 89
imp 2304 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 301 11747
imp 11748 89
imp 1469 11749
imp 11750 89
imp 295 2827
= 303 660
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
imp 280 11757
imp 11758 89
imp 301 11759
imp 11760 89
imp 11752 11761
imp 11762 89
= 281 653
imp 11763 11764
imp 11751 11765
all 11766
all 11767
spec 2374 127 3280
spec 11768 17 11769
spec 11740 1 11770
spec 11709 5 11771
mp 11622 11772 3280
mp 11683 11773 3280
subst 11656 127 11651 11669 11774
+ 1432 5
= 1 11655
= 11655 42
refl 331
law 11779
subst 11778 70 1432 10725 11780
subst 11777 331 11776 11781 11780
+ 5 1432
= 25 42
spec 15 5 3280
spec 11784 1432 11785
= 2198 25
refl 11650
law 11788
subst 11787 70 1432 10725 11789
subst 11654 11783 11776 11786 11790
subst 11654 11776 331 11782 11791
subst 11654 331 11651 11775 11792
mp 11652 11653 11793
intro 11794
mp 2380 11649 11795
intro 11796
mp 11648 3280 11797
intro 11798
gen 11799
mp 11624 11640 11800
intro 11801
dne 11802
intro 11803
gen 11804
gen 11805
gen 11806
mp 2387 11610 11807
intro 11808
+ 2336 1
= 11810 384
imp 11811 89
imp 2345 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 513 11817
imp 11818 89
imp 1404 11819
imp 11820 89
imp 11707 2309
imp 11821 11822
imp 513 11823
imp 11737 2350
imp 11725 11825
imp 11322 11826
all 11827
imp 11764 89
imp 280 11829
imp 11830 89
imp 11763 11831
imp 11751 11832
imp 301 11833
all 11834
all 11835
spec 2368 127 3280
spec 11836 17 11837
spec 11828 5 11838
spec 11824 1 11839
mp 301 11840 11293
mp 2316 11841 3280
mp 314 11842 3280
mp 282 3280 3280
intro 11844
intro 11845
mp 284 11843 11846
intro 11847
dne 11848
mp 282 3280 11849
intro 11850
= 590 1
mp 297 3280 3280
intro 11853
intro 11854
mp 313 3280 11855
intro 11856
dne 11857
mp 295 11858 3280
spec 3 1 3280
= 590 13
= 502 1
* 0 5
spec 49 5 3280
= 502 1432
subst 11865 17 0 3280 6947
subst 11862 11863 0 11864 11866
refl 281
law 11868
subst 11861 69 0 11867 11869
subst 11852 2 1 11860 11870
subst 11852 1 127 11859 11871
mp 282 3280 11872
intro 11873
mp 1287 11851 11874
intro 11875
dne 11876
intro 11877
intro 11878
gen 11879
gen 11880
gen 11881
gen 11882
mp 2375 11809 11883
intro 11884
mp 2313 3280 3280
intro 11886
intro 11887
mp 2315 3280 11888
intro 11889
dne 11890
mp 301 11891 3280
= 590 142
imp 11893 89
imp 2393 11894
imp 11895 89
= 2394 384
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 2393 11901
imp 11902 89
imp 2335 11898
imp 11904 89
+ 2657 1
= 11906 653
imp 11907 89
imp 11713 11908
imp 11909 89
imp 2388 89
imp 8426 11911
= 6927 384
imp 11913 89
imp 652 11914
imp 11915 89
= 806 653
imp 11917 89
all 11918
imp 11919 89
+ 2657 17
= 11921 653
imp 11922 89
imp 11920 11923
imp 11924 89
+ 2210 1
= 11926 653
imp 11927 89
imp 11713 11928
imp 11929 89
imp 7225 2352
imp 11931 89
imp 11930 11932
imp 11925 11933
= 703 660
imp 11935 89
all 11936
imp 11937 89
+ 2698 127
= 11939 660
imp 11940 89
imp 11938 11941
imp 11942 89
= 7 660
imp 11944 89
all 11945
imp 11946 89
+ 10946 1
= 11948 660
imp 11949 89
imp 11947 11950
imp 11951 89
= 384 5
imp 8426 89
imp 11953 11954
imp 11955 89
imp 11952 11956
imp 11943 11957
all 11958
= 806 831
imp 11960 89
all 11961
imp 11962 89
+ 4880 17
= 11964 831
imp 11965 89
imp 11963 11966
imp 11967 89
+ 11505 1
= 11969 831
imp 11970 89
imp 3249 11971
imp 11972 89
= 653 5
imp 11974 2352
imp 11975 89
imp 11973 11976
imp 11968 11977
all 11978
all 11979
= 806 864
imp 11981 89
all 11982
imp 11983 89
* 831 127
+ 11985 17
= 11986 864
imp 11987 89
imp 11984 11988
imp 11989 89
+ 11526 1
= 11991 864
imp 11992 89
imp 3932 11993
imp 11994 89
imp 11995 2354
imp 11990 11996
all 11997
all 11998
all 11999
= 2337 1302
imp 12001 89
imp 2335 12002
imp 12003 89
= 2346 1302
imp 12005 89
imp 2345 12006
imp 12007 89
imp 12008 2354
imp 12004 12009
all 12010
all 12011
all 12012
all 12013
spec 2361 384 3280
spec 12014 142 12015
spec 12000 127 12016
spec 11980 5 12017
spec 11959 1 12018
spec 11934 17 12019
mp 11916 12020 3280
mp 11905 12021 3280
mp 2388 3280 3280
intro 12023
intro 12024
mp 11912 12022 12025
intro 12026
dne 12027
subst 11910 5 17 12028 3280
intro 12029
mp 2335 3280 3280
mp 11897 12031 3280
intro 12032
mp 11905 12030 12033
mp 2341 3280 12034
intro 12035
gen 12036
mp 11899 3280 12037
intro 12038
dne 12039
intro 12040
mp 11900 3280 3280
intro 12042
intro 12043
mp 11902 3280 12044
intro 12045
dne 12046
mp 11900 12041 12047
intro 12048
mp 2393 3280 3280
intro 12050
intro 12051
mp 11902 3280 12052
intro 12053
dne 12054
mp 2393 12049 12055
intro 12056
imp 1403 11346
imp 513 11903
imp 12059 89
imp 12058 12060
mp 12059 3280 3280
intro 12062
intro 12063
mp 12061 3280 12064
intro 12065
dne 12066
mp 513 12067 3280
mp 11903 12057 12068
intro 12069
mp 2306 3280 3280
intro 12071
intro 12072
mp 2308 3280 12073
intro 12074
dne 12075
mp 2306 12070 12076
intro 12077
mp 2304 3280 3280
intro 12079
intro 12080
mp 2308 3280 12081
intro 12082
dne 12083
mp 2304 12078 12084
intro 12085
mp 2309 12086 3280
mp 11896 3280 12087
intro 12088
gen 12089
mp 2311 11892 12090
intro 12091
dne 12092
intro 12093
intro 12094
intro 12095
gen 12096
gen 12097
gen 12098
gen 12099
mp 2369 11885 12100
intro 12101
= 384 208
imp 12103 89
all 12104
spec 251 142 3280
= 703 5
imp 12107 89
all 12108
imp 12109 89
imp 12110 250
imp 8379 12111
spec 4382 183 4383
spec 12112 142 12113
imp 112 256
spec 190 0 3280
spec 12115 17 12116
mp 11286 12117 11288
mp 8375 12114 12118
intro 12031
intro 12120
mp 2340 3280 12121
intro 12122
dne 12123
mp 2335 12119 12124
mp 11322 12106 12125
= 142 17
imp 1662 89
imp 12127 12128
imp 12129 89
= 703 6
imp 12131 89
all 12132
imp 12133 89
* 208 142
+ 12135 127
= 12136 653
imp 12137 89
imp 12134 12138
imp 12139 89
* 208 17
+ 12141 5
= 12142 653
imp 12143 89
imp 188 12144
imp 12145 89
= 128 384
imp 12147 89
all 12148
imp 12149 89
= 1397 127
imp 12151 89
all 12152
imp 12153 89
= 1555 5
imp 12155 89
all 12156
imp 12157 89
= 8 653
imp 12159 89
all 12160
imp 12161 89
= 384 1
imp 12162 12163
imp 12158 12164
spec 229 142 3280
spec 12165 17 12166
= 806 183
imp 12168 89
all 12169
imp 12170 89
* 6 127
+ 12172 17
= 12173 660
+ 58 142
= 12175 660
imp 12176 517
imp 12174 12177
imp 12171 12178
= 703 258
imp 12180 89
all 12181
imp 12182 89
+ 1788 127
= 12184 831
+ 1848 384
= 12186 831
imp 12187 219
imp 12185 12188
imp 12183 12189
all 12190
= 4556 702
imp 12192 89
all 12193
imp 12194 89
* 258 5
+ 12196 142
= 12197 864
= 728 864
imp 12199 219
imp 12198 12200
imp 12195 12201
all 12202
all 12203
= 710 1302
= 713 1302
imp 12206 219
imp 12205 12207
imp 708 12208
all 12209
all 12210
all 12211
= 710 1563
= 713 1563
imp 12214 219
imp 12213 12215
imp 708 12216
all 12217
all 12218
all 12219
all 12220
spec 722 653 3280
spec 12221 1 12222
spec 12212 5 12223
spec 12204 127 12224
spec 12191 17 12225
spec 12179 142 12226
mp 188 12227 3280
mp 12143 12228 3280
mp 12137 12229 3280
mp 12154 12167 12230
= 4556 183
imp 12232 89
all 12233
imp 12234 89
* 6 384
+ 12236 142
= 12237 660
+ 58 17
= 12239 660
imp 12240 12162
imp 12238 12241
imp 12235 12242
= 5821 258
imp 12244 89
all 12245
imp 12246 89
+ 1788 384
= 12248 831
+ 1848 127
= 12250 831
imp 12251 219
imp 12249 12252
imp 12247 12253
all 12254
= 4711 702
imp 12256 89
all 12257
imp 12258 89
+ 12196 653
= 12260 864
imp 12261 12200
imp 12259 12262
all 12263
all 12264
spec 12212 127 12223
spec 12265 5 12266
spec 12255 142 12267
spec 12243 17 12268
mp 12134 12269 3280
mp 12137 12270 3280
mp 12143 12271 3280
mp 12150 12231 12272
mp 12127 3280 12273
+ 12135 5
= 12136 12275
+ 1 142
= 12277 42
imp 12278 12127
= 6727 13
imp 12280 11953
all 12281
spec 46 127 3280
spec 12282 5 12283
spec 12279 12135 12284
= 12237 1
= 660 1
= 12173 12239
refl 142
law 12289
subst 2899 142 17 12273 12290
refl 12142
law 12292
subst 12288 17 142 12291 12293
= 1 12173
subst 12295 12142 653 3280 12293
subst 12287 12142 12275 12294 12296
subst 12286 653 12275 12297 3280
mp 12276 12285 12298
mp 1662 12274 12299
intro 12300
intro 12301
mp 12143 3280 3280
intro 12303
intro 12304
mp 12145 3280 12305
intro 12306
dne 12307
mp 12143 12302 12308
intro 12309
mp 188 3280 3280
intro 12311
intro 12312
mp 12145 3280 12313
intro 12314
dne 12315
mp 188 12310 12316
intro 12317
+ 1112 17
= 12319 660
imp 12320 89
imp 6907 12321
imp 12322 89
subst 12323 384 208 3280 3280
mp 12146 12318 12324
intro 12325
mp 12137 3280 3280
intro 12327
intro 12328
mp 12139 3280 12329
intro 12330
dne 12331
mp 12137 12326 12332
intro 12333
mp 12134 3280 3280
intro 12335
intro 12336
mp 12139 3280 12337
intro 12338
dne 12339
mp 12134 12334 12340
intro 12341
= 4556 5
imp 12343 89
all 12344
imp 12345 89
* 1 384
+ 12347 142
= 12348 660
imp 12349 89
imp 12346 12350
imp 12351 89
subst 12352 384 208 3280 3280
mp 12140 12342 12353
mp 12130 3280 12354
intro 12355
gen 12356
mp 12105 12126 12357
intro 12358
dne 12359
intro 12360
intro 12361
gen 12362
gen 12363
gen 12364
gen 12365
gen 12366
gen 12367
mp 2362 12102 12368
intro 12369
= 281 142
imp 12371 89
imp 280 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
all 12378
imp 12379 89
imp 250 12380
spec 293 5 3280
spec 12381 1 12382
mp 250 12383 7025
imp 11624 89
imp 1403 206
imp 2350 89
all 12387
imp 12388 89
imp 513 12389
imp 12390 89
imp 12386 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
spec 12394 5 3280
imp 2309 11821
imp 2350 11725
all 12399
imp 11831 11751
all 12401
all 12402
spec 2320 127 3280
spec 12403 17 12404
spec 12400 5 12405
spec 12398 1 12406
mp 285 12407 3280
mp 2316 12397 12408
intro 12409
mp 12396 3280 12410
intro 12411
gen 12412
mp 287 3280 12413
intro 12414
dne 12415
mp 12385 3280 12416
intro 12417
gen 12418
mp 290 12384 12419
intro 12420
dne 12421
mp 2329 3280 12422
intro 12423
imp 206 1520
* 5 0
+ 12426 1
= 12427 17
imp 12428 89
imp 330 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 250 12434
imp 12435 89
imp 12425 12436
imp 12437 89
spec 2327 0 3280
mp 12425 3280 7329
dne 6961
intro 12441
mp 12435 12440 12442
intro 12443
mp 12438 12439 12444
intro 12445
mp 2329 3280 12446
intro 12447
mp 207 12424 12448
intro 12449
dne 12450
gen 12451
gen 12452
mp 2331 12370 12453
intro 12454
spec 6955 17 6956
= 246 183
imp 12457 89
all 12458
imp 12459 89
imp 201 250
imp 12460 12461
spec 4382 208 4383
spec 12462 17 12463
spec 12115 1 12116
mp 112 12465 7018
mp 256 12464 12466
mp 284 3280 11297
intro 12468
dne 12469
mp 280 12467 12470
mp 301 12456 12471
refl 17
law 12473
subst 296 17 0 3280 12474
mp 11281 12472 12475
intro 12476
dne 12477
intro 12478
mp 1469 3280 12479
spec 2310 1 3280
mp 285 12481 3280
intro 12482
intro 12483
mp 2313 12480 12484
intro 12485
intro 12486
gen 12487
gen 12488
gen 12489
gen 12490
mp 2321 12455 12491
intro 12492
+ 127 69
+ 0 70
= 12494 12495
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
spec 2208 1 3280
spec 2207 5 12503
+ 142 69
= 12505 12495
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
+ 142 70
= 12494 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
+ 142 163
+ 384 302
= 12521 12522
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
+ 384 163
+ 17 302
= 12530 12531
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
= 12521 12531
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12538 12545
imp 12529 12546
+ 384 2242
= 12548 2253
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
= 12548 2244
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 2251 12562
imp 12555 12563
all 12564
spec 2240 1 3280
spec 2239 5 12566
spec 12565 17 12567
spec 12547 0 12568
+ 127 70
= 12505 12570
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
all 12575
imp 12576 89
= 2198 12522
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12538 12584
spec 2263 1 3280
spec 2262 17 12586
spec 12585 5 12587
= 70 384
imp 12589 89
all 12590
imp 12591 89
+ 384 10946
+ 17 1606
= 12593 12594
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 12538
imp 12592 12602
= 302 653
imp 12604 89
all 12605
imp 12606 89
+ 127 11505
+ 17 2601
= 12608 12609
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 2251
imp 12607 12617
all 12618
spec 2273 1 3280
spec 2272 127 12620
spec 12619 17 12621
spec 12603 5 12622
mp 2283 3280 3280
intro 12624
intro 12625
mp 2285 3280 12626
intro 12627
dne 12628
mp 638 3280 3280
intro 12630
intro 12631
mp 2282 12629 12632
intro 12633
dne 12634
mp 638 12623 12635
mp 2219 12636 3280
mp 12577 12588 12637
mp 12520 12569 12638
spec 2276 1 3280
spec 2275 17 12640
mp 565 3280 3280
intro 12642
intro 12643
mp 2285 3280 12644
intro 12645
dne 12646
mp 565 12641 12647
mp 12512 12639 12648
mp 12502 12504 12649
mp 458 3280 12650
mp 638 3280 12635
imp 2444 565
imp 521 12653
all 12654
imp 12655 89
imp 12592 12656
imp 12657 89
imp 12658 89
imp 10737 12659
mp 12658 3280 3280
intro 12661
intro 12662
mp 12660 3280 12663
intro 12664
dne 12665
mp 12655 3280 3280
intro 12667
intro 12668
mp 12657 12666 12669
intro 12670
dne 12671
spec 12654 1 12672
+ 384 69
= 12674 12495
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
spec 2207 127 12503
= 12674 12513
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
+ 653 163
= 12690 12522
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
= 12690 12531
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
imp 12538 12704
imp 12697 12705
+ 660 2242
= 12707 2253
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
= 12707 2244
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 2251 12721
imp 12714 12722
all 12723
spec 2239 127 12566
spec 12724 17 12725
spec 12706 0 12726
+ 384 70
= 12505 12728
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
spec 12585 127 12587
= 70 653
imp 12737 89
all 12738
imp 12739 89
= 11506 12609
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12747 12538
imp 12740 12748
= 302 660
imp 12750 89
all 12751
imp 12752 89
+ 127 11526
+ 17 3250
= 12754 12755
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
imp 12762 2251
imp 12753 12763
all 12764
spec 2272 142 12620
spec 12765 17 12766
spec 12749 127 12767
mp 521 12768 3280
+ 142 1606
= 12593 12770
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
+ 653 11505
= 12778 12609
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
+ 17 11505
+ 653 2601
= 12786 12787
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12785 12794
+ 17 11526
= 12796 11528
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12762 12803
all 12804
spec 2263 142 3280
spec 12805 127 12806
spec 12795 17 12807
mp 12777 12808 3280
mp 11502 12769 12809
mp 12735 12736 12810
mp 12689 12727 12811
mp 565 12641 3280
mp 12512 12812 12813
mp 12681 12682 12814
mp 638 12673 12815
mp 521 12816 3280
intro 12817
intro 12818
gen 12819
mp 2288 12652 12820
intro 12821
mp 2291 12651 12822
intro 12823
intro 12824
intro 12825
gen 12826
gen 12827
gen 12828
gen 12829
mp 2300 12493 12830
intro 12831
+ 0 1480
= 2243 12833
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
+ 17 11657
= 12841 2199
imp 12842 89
all 12843
imp 12844 89
spec 12838 0 3280
+ 5 7035
= 12847 12495
spec 12843 1 3280
= 12841 1
+ 0 163
= 1 12851
= 12851 1
+ 0 1432
spec 3 1432 3280
= 12851 2
refl 12495
law 12857
subst 12856 70 1432 10725 12858
subst 12853 12854 1432 12855 12859
subst 12852 12495 1432 12860 12858
subst 7028 1432 12495 12861 10725
subst 2351 70 12495 12862 7044
+ 5 0
add0 5
law 12865
= 12841 25
refl 12847
law 12868
subst 12867 7035 0 7037 12869
subst 12850 12864 5 12866 12870
subst 12850 5 12495 12863 12871
mp 12848 12849 12872
intro 12873
mp 12845 12846 12874
intro 12875
mp 12840 3280 12876
intro 12877
gen 12878
mp 980 3280 12879
intro 12880
dne 12881
intro 12882
gen 12883
gen 12884
mp 2277 12832 12885
intro 12886
+ 127 1606
= 11494 12888
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
+ 142 2601
= 11506 12896
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
+ 653 11526
+ 384 3250
= 12904 12905
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
* 660 502
+ 384 12913
= 12914 12896
imp 12915 89
all 12916
imp 12917 89
spec 12910 69 3280
* 653 69
+ 142 12920
* 653 70
+ 127 12922
= 12921 12923
spec 12916 70 3280
= 12914 1
* 10944 5
+ 142 12927
* 660 127
* 12929 17
+ 384 12930
= 12931 1
+ 384 10944
= 12933 1
= 11494 1
+ 127 10945
* 12929 5
+ 142 12937
= 12938 1
* 17 653
* 1 12940
+ 12941 127
* 660 163
+ 142 12943
= 1 12944
= 12944 1
+ 127 12941
= 143 12277
spec 15 127 3280
spec 12948 12941 12949
= 12944 143
= 12943 1
* 653 1432
* 660 10081
= 12954 1
* 1 10944
* 5 12929
= 12957 59
spec 6730 17 6731
refl 12956
law 12960
subst 12958 10944 12940 12959 12961
* 1 653
* 12963 17
* 899 1
* 5 2601
= 12965 12966
spec 85 653 10111
spec 12967 17 12968
* 1606 17
* 11505 127
= 12971 1112
spec 6730 1 6731
refl 12970
law 12974
subst 12972 1606 12963 12973 12975
= 1 12971
* 11505 1
* 660 59
= 12978 12979
* 11526 1
* 831 59
= 12981 12982
all 12983
spec 86 653 3280
spec 12984 1 12985
spec 12980 17 12986
subst 12977 12970 12953 12987 12975
subst 12955 12970 12964 12976 12988
subst 12955 12964 12956 12969 12989
subst 12955 12956 12941 12962 12990
= 12943 2601
refl 12922
law 12993
subst 12992 70 1432 10725 12994
subst 12952 12953 12941 12991 12995
refl 12923
law 12997
subst 12951 12922 12941 12996 12998
subst 12946 12947 12942 12950 12999
subst 12945 12923 12942 13000 12998
= 12938 143
= 12937 1
* 12940 1
* 127 660
* 13005 5
= 13006 1
* 17 12963
* 127 899
= 13009 1
* 1432 653
spec 11095 653 11096
* 70 653
* 163 660
= 13014 6729
refl 13013
law 13016
subst 13015 70 1432 10725 13017
= 1 13014
spec 10127 653 11107
subst 13019 13013 13008 13020 13017
subst 13010 13013 13011 13018 13021
subst 13010 13011 12941 13012 13022
* 17 1606
* 127 11505
= 13025 302
refl 13024
law 13027
subst 13026 1606 12963 12973 13028
* 13005 1
* 127 2601
= 13030 13031
spec 11105 653 11106
spec 13032 1 13033
subst 13007 13024 13008 13029 13034
subst 13007 13008 12941 13023 13035
= 12937 64
refl 10945
law 13038
subst 13037 10944 12940 12959 13039
subst 13003 13004 12941 13036 13040
refl 12936
law 13042
subst 13002 10945 12941 13041 13043
subst 12939 12947 12942 12950 13044
subst 12939 12942 12923 13001 13045
+ 142 64
= 11494 13047
= 1 12929
refl 10944
law 13050
subst 13049 10944 384 3280 13051
refl 2212
law 13053
subst 13048 384 10944 13052 13054
subst 12935 12936 12923 13046 13055
subst 12934 2212 12923 13056 3280
+ 384 1432
= 12931 13058
refl 12928
law 13060
subst 13059 10944 384 3280 13061
subst 12932 2211 12923 13057 13062
* 5 12940
+ 13064 142
= 1 12931
+ 142 13064
spec 6773 13064 6774
= 12931 1397
= 12930 1
* 12940 5
* 13005 17
= 13072 1
* 17 991
* 17 660
* 127 13075
= 13076 1
* 10107 653
= 11086 11112
spec 10128 17 10129
spec 13079 653 13080
* 69 653
* 502 660
= 13083 6729
refl 13082
law 13085
subst 13084 69 10107 10613 13086
= 1 13083
= 1288 11075
spec 11105 5 11106
spec 13089 653 13090
subst 13088 13082 13074 13091 13086
subst 13077 13082 13078 13087 13092
subst 13077 13078 13064 13081 13093
* 17 10946
* 660 17
* 127 13096
= 13097 302
spec 6730 5 6731
refl 13095
law 13100
subst 13098 10946 991 13099 13101
spec 13032 5 13033
subst 13073 13095 13074 13102 13103
subst 13073 13074 13064 13094 13104
= 12930 1432
refl 12927
law 13107
subst 13106 10944 12940 12959 13108
subst 13070 13071 13064 13105 13109
subst 13069 12927 13064 13110 13061
subst 12932 13067 13065 13068 13111
subst 13066 12928 13065 13112 13061
= 12914 1397
= 12913 1
* 653 10107
* 660 2464
= 13117 1
* 5 10944
* 17 12929
= 13120 70
refl 13119
law 13122
subst 13121 10944 12940 12959 13123
* 991 17
* 13075 1
* 17 2601
= 13126 13127
spec 10128 653 10129
spec 13128 17 13129
* 10946 17
* 13096 127
= 13132 1112
refl 13131
law 13134
subst 13133 10946 991 13099 13135
= 1 13132
* 13096 1
* 660 70
= 13138 13139
spec 12984 5 12985
spec 13140 17 13141
subst 13137 13131 13116 13142 13135
subst 13118 13131 13125 13136 13143
subst 13118 13125 13119 13130 13144
subst 13118 13119 13064 13124 13145
= 12913 2601
refl 12920
law 13148
subst 13147 69 10107 10613 13149
subst 13115 13116 13064 13146 13150
refl 12921
law 13152
subst 13114 12920 13064 13151 13153
subst 12926 13067 13065 13068 13154
subst 12926 13065 12928 13113 13155
subst 12926 12928 12923 13063 13156
mp 12924 12925 13157
intro 13158
mp 12918 12919 13159
intro 13160
mp 12912 3280 13161
intro 13162
gen 13163
mp 2215 3280 13164
intro 13165
dne 13166
mp 12903 3280 13167
intro 13168
gen 13169
mp 2218 3280 13170
intro 13171
dne 13172
mp 12895 3280 13173
intro 13174
gen 13175
mp 2267 3280 13176
intro 13177
dne 13178
intro 13179
intro 13180
gen 13181
gen 13182
gen 13183
gen 13184
mp 2274 12887 13185
intro 13186
spec 11500 1 3280
= 2244 2243
spec 11488 5 3280
+ 142 10937
= 1 13191
refl 2243
law 13193
subst 13192 2243 2244 3280 13194
mp 13189 13190 13195
intro 13196
mp 11490 13188 13197
intro 13198
mp 11502 3280 13199
intro 13200
gen 13201
mp 2247 3280 13202
intro 13203
dne 13204
mp 11493 3280 13205
intro 13206
gen 13207
mp 2250 3280 13208
intro 13209
dne 13210
intro 13211
gen 13212
gen 13213
gen 13214
mp 2264 13187 13215
intro 13216
= 12593 12888
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
= 12778 12896
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
+ 660 11526
= 13232 12905
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
+ 831 4510
+ 653 4459
= 13240 13241
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
* 831 148
+ 660 13249
= 13250 12905
imp 13251 89
all 13252
imp 13253 89
spec 13246 150 3280
* 660 150
+ 653 13256
* 660 25
+ 142 13258
= 13257 13259
spec 13252 25 3280
= 13250 1
+ 653 12929
+ 13263 11505
* 831 142
+ 660 13265
* 831 17
+ 13266 13267
= 13268 1
+ 384 13096
+ 13270 11505
+ 653 11985
+ 13272 13267
= 13273 1
+ 11506 13096
+ 653 13267
+ 13276 11985
= 13277 1
+ 12896 13096
+ 384 11526
+ 13280 11985
= 13281 1
+ 13075 142
+ 6729 13283
* 831 150
+ 384 13285
= 1 13286
= 13286 1
+ 6729 13075
+ 142 13289
* 127 831
+ 1066 13291
+ 384 13292
= 13293 1
+ 142 13075
+ 6729 13295
+ 384 13291
+ 1066 13297
+ 1066 1
= 13298 13299
spec 6773 13075 6774
refl 13296
law 13302
subst 13300 13295 13283 13301 13303
+ 384 13299
+ 1066 1397
= 13305 13306
spec 6676 6729 6677
spec 13307 13075 13308
subst 13294 13296 13284 13304 13309
= 13286 1397
= 13285 1
* 660 42
+ 5 127
* 831 13314
= 13315 1
+ 2601 13096
+ 11526 11985
= 13318 1
+ 6729 13096
+ 1066 11985
= 13321 13299
* 1 831
= 3250 13323
spec 66 660 3280
spec 13324 17 13325
refl 13320
law 13327
subst 13322 13096 13075 13326 13328
+ 1 11985
= 13318 13330
spec 13324 1 13325
refl 13317
law 13333
subst 13331 2601 6729 13332 13334
subst 13319 13320 13289 13329 13335
* 831 8
+ 11526 3250
= 13337 13338
* 864 8
+ 4510 4459
= 13340 13341
all 13342
spec 74 660 3280
spec 13343 1 13344
spec 13339 17 13345
subst 13316 13317 13289 13336 13346
= 13285 3250
+ 1 127
= 128 13349
spec 15 17 3280
spec 13350 1 13351
refl 13258
law 13353
subst 13348 25 42 13352 13354
subst 13312 13313 13289 13347 13355
refl 13259
law 13357
subst 13311 13258 13289 13356 13358
subst 13288 13290 13284 13310 13359
subst 13287 13259 13284 13360 13358
+ 6729 142
+ 13362 13075
+ 1066 384
+ 13364 13291
= 13365 1
+ 13364 1
= 13367 13306
* 17 864
+ 13369 5
+ 13370 1
+ 13369 8
= 13371 13372
all 13373
spec 23 6729 3280
spec 13374 142 13375
spec 13368 13075 13376
subst 13366 13296 13284 13304 13377
+ 13362 13096
+ 13364 11985
= 13380 13367
refl 13379
law 13382
subst 13381 13096 13075 13326 13383
= 13281 13330
= 13280 1
+ 142 6729
spec 6773 6729 6774
= 13280 1397
refl 12896
law 13390
subst 13389 2601 6729 13332 13391
subst 13386 13387 13362 13388 13392
refl 13279
law 13394
subst 13385 12896 13362 13393 13395
subst 13282 13379 13363 13384 13396
subst 13282 13363 13284 13378 13397
subst 13282 13284 13259 13361 13398
= 13277 13330
refl 13275
law 13401
subst 13400 11506 12896 3280 13402
subst 13278 13279 13259 13399 13403
+ 13075 384
+ 899 13405
= 1 13277
+ 899 384
+ 13408 13075
* 17 831
+ 13410 653
+ 13411 13291
= 13412 1
+ 384 13075
+ 899 13414
+ 653 13291
+ 13410 13416
+ 13410 1
= 13417 13418
+ 1 653
= 1555 13420
spec 15 384 3280
spec 13421 13075 13422
refl 13415
law 13424
subst 13419 13414 13405 13423 13425
+ 13411 1
+ 13410 1555
= 13427 13428
* 127 864
+ 13430 5
+ 13431 1
+ 13430 8
= 13432 13433
all 13434
spec 23 899 3280
spec 13435 384 13436
spec 13429 13075 13437
subst 13413 13415 13406 13426 13438
+ 13408 13096
+ 13411 11985
= 13441 13427
refl 13440
law 13443
subst 13442 13096 13075 13326 13444
= 13276 1
+ 384 899
spec 13421 899 13422
= 13276 1555
spec 13324 5 13325
refl 11506
law 13451
subst 13449 11505 899 13450 13452
subst 13446 13447 13408 13448 13453
subst 13400 11506 13408 13454 13402
subst 13278 13440 13409 13445 13455
subst 13278 13409 13406 13439 13456
subst 13407 13275 13406 13457 13402
+ 13405 899
+ 13291 653
+ 13460 13410
= 13461 1
+ 13075 13408
+ 13291 13418
+ 13291 1
+ 13410 13465
= 13464 13466
* 142 864
+ 13468 8
+ 13468 1
+ 5 13470
= 13469 13471
all 13472
spec 34 13075 3280
spec 13473 899 13474
spec 13467 384 13475
+ 13075 13447
+ 653 13410
+ 13291 13478
= 13479 13465
refl 13477
law 13481
subst 13480 13447 13408 13448 13482
+ 13460 1
+ 13291 1555
= 13484 13485
+ 13468 5
+ 13487 1
= 13488 13469
all 13489
spec 23 13075 3280
spec 13490 384 13491
spec 13486 899 13492
subst 13462 13477 13463 13483 13493
subst 13462 13463 13406 13476 13494
+ 13405 11505
+ 13460 13267
= 13497 13484
refl 13496
law 13499
subst 13498 11505 899 13450 13500
+ 1 13267
= 13273 13502
= 13272 1
= 13272 1555
refl 13270
law 13506
subst 13505 13096 13075 13326 13507
subst 13504 13414 13405 13423 13508
refl 13271
law 13510
subst 13503 13270 13405 13509 13511
subst 13274 13496 13459 13501 13512
subst 13274 13459 13406 13495 13513
subst 13274 13406 13275 13458 13514
subst 13274 13275 13259 13404 13515
= 13268 13502
refl 13264
law 13518
subst 13517 13263 13270 3280 13519
subst 13269 13271 13259 13516 13520
+ 13005 653
+ 899 13522
= 1 13268
+ 13522 899
* 142 831
+ 13526 660
+ 13527 13410
= 13528 1
+ 899 653
+ 13005 13530
+ 13526 13418
+ 13526 1
+ 13410 13533
= 13532 13534
* 384 864
+ 13536 8
+ 13536 1
+ 5 13538
= 13537 13539
all 13540
spec 34 13005 3280
spec 13541 899 13542
spec 13535 653 13543
+ 653 899
+ 13005 13545
+ 660 13410
+ 13526 13547
= 13548 13533
+ 1 660
= 2556 13550
spec 15 653 3280
spec 13551 899 13552
refl 13546
law 13554
subst 13549 13545 13530 13553 13555
+ 13527 1
+ 13526 2556
= 13557 13558
+ 13536 5
+ 13560 1
= 13561 13537
all 13562
spec 23 13005 3280
spec 13563 653 13564
spec 13559 899 13565
subst 13529 13546 13531 13556 13566
subst 13529 13531 13523 13544 13567
+ 13522 11505
+ 13527 13267
= 13570 13557
refl 13569
law 13572
subst 13571 11505 899 13450 13573
= 13266 1
+ 653 13005
spec 13551 13005 13552
= 13266 2556
spec 13324 127 13325
refl 13263
law 13580
subst 13578 12929 13005 13579 13581
subst 13575 13576 13522 13577 13582
subst 13517 13263 13522 13583 13519
subst 13269 13569 13525 13574 13584
subst 13269 13525 13523 13568 13585
subst 13524 13264 13523 13586 13519
+ 899 13005
+ 653 13588
+ 13410 13526
+ 660 13590
= 13591 1
+ 899 13576
+ 660 13526
+ 13410 13594
= 13595 13418
refl 13593
law 13597
subst 13596 13576 13522 13577 13598
+ 660 13418
+ 13410 2556
= 13600 13601
+ 831 8
+ 5 5083
= 13603 13604
all 13605
spec 34 653 3280
spec 13606 899 13607
spec 13602 13005 13608
subst 13592 13593 13523 13599 13609
= 13250 2556
= 13249 1
* 660 13314
* 831 7423
= 13614 1
+ 11505 12929
+ 13267 13265
= 13617 1
+ 899 12929
+ 13410 13265
= 13620 13418
refl 13619
law 13622
subst 13621 12929 13005 13579 13623
+ 1 13265
= 13617 13625
refl 13616
law 13627
subst 13626 11505 899 13450 13628
subst 13618 13619 13588 13624 13629
* 831 25
+ 13267 3250
= 13631 13632
spec 13343 5 13344
spec 13633 127 13634
subst 13615 13616 13588 13630 13635
= 13249 3250
spec 12948 5 12949
refl 13256
law 13639
subst 13637 150 13314 13638 13640
subst 13612 13613 13588 13636 13641
refl 13257
law 13643
subst 13611 13256 13588 13642 13644
subst 13262 13589 13523 13610 13645
subst 13262 13523 13264 13587 13646
subst 13262 13264 13259 13521 13647
mp 13260 13261 13648
intro 13649
mp 13254 13255 13650
intro 13651
mp 13248 3280 13652
intro 13653
gen 13654
mp 12899 3280 13655
intro 13656
dne 13657
mp 13239 3280 13658
intro 13659
gen 13660
mp 12902 3280 13661
intro 13662
dne 13663
mp 13231 3280 13664
intro 13665
gen 13666
mp 2215 3280 13667
intro 13668
dne 13669
mp 13224 3280 13670
intro 13671
gen 13672
mp 2218 3280 13673
intro 13674
dne 13675
intro 13676
intro 13677
gen 13678
gen 13679
gen 13680
gen 13681
mp 2241 13217 13682
intro 13683
+ 127 161
= 1480 13685
imp 13686 89
all 13687
imp 13688 89
= 1480 161
imp 13690 89
all 13691
imp 13692 89
+ 142 5
= 1336 13694
imp 13695 89
all 13696
imp 13697 89
= 1336 142
imp 13699 89
all 13700
imp 13701 89
imp 13698 13702
imp 1340 13703
= 1606 18
imp 13705 89
all 13706
imp 13707 89
= 1606 17
imp 13709 89
all 13710
imp 13711 89
imp 13708 13712
imp 1649 13713
all 13714
spec 2196 127 3280
spec 13715 17 13716
spec 13704 163 13717
= 163 163
spec 13691 5 3280
refl 163
law 13721
mp 13719 13720 13722
intro 13723
mp 13693 13718 13724
= 302 2198
spec 13687 1 3280
= 2242 1
= 1 13685
refl 2198
law 13730
subst 13729 2198 2199 3280 13731
+ 0 2242
= 1 13733
= 13733 1
+ 0 1112
spec 3 1112 3280
= 13733 2
refl 2199
law 13739
subst 13738 302 1112 10156 13740
subst 13735 13736 1112 13737 13741
subst 13734 2199 1112 13742 13740
subst 13728 1112 2199 13743 10156
subst 13728 2199 2198 13732 13744
mp 13726 13727 13745
intro 13746
mp 13689 13725 13747
mp 2268 3280 13748
intro 13749
gen 13750
mp 2202 3280 13751
intro 13752
dne 13753
mp 432 3280 13754
intro 13755
gen 13756
mp 2205 3280 13757
intro 13758
dne 13759
intro 13760
gen 13761
gen 13762
mp 2209 13684 13763
intro 13764
+ 5 17
= 302 13766
imp 13767 89
all 13768
imp 13769 89
= 1480 17
imp 13771 89
all 13772
imp 13773 89
= 1480 18
imp 13775 89
all 13776
imp 13777 89
imp 13778 1484
imp 13774 13779
spec 6940 1 6941
spec 13780 5 13781
mp 985 13782 3280
spec 11784 1 11785
subst 1484 8 13 13784 3280
mp 13770 13783 13785
intro 13786
intro 13787
gen 13788
gen 13789
gen 13790
mp 2197 13765 13791
intro 13792
= 1480 2654
imp 13794 89
all 13795
= 1336 127
imp 13797 89
all 13798
imp 13799 89
+ 8822 1
= 13801 142
imp 13802 89
all 13803
imp 13804 89
spec 102 142 3280
subst 1649 0 17 12475 13806
intro 13807
= 128 0
imp 13809 89
all 13810
imp 13811 89
spec 2150 17 3280
+ 127 142
+ 13814 1
+ 0 142
= 13815 13816
imp 13817 89
all 13818
imp 13819 89
+ 13694 1
+ 0 5
= 13821 13822
imp 13823 89
all 13824
imp 13825 89
= 143 0
imp 13827 89
all 13828
imp 13829 89
imp 13826 13830
+ 620 1
= 13832 18
imp 13833 89
all 13834
imp 13835 89
imp 13836 6996
all 13837
spec 181 17 3280
spec 13838 0 13839
spec 13831 127 13840
= 13801 13816
imp 13842 89
all 13843
imp 13844 89
= 13815 8822
imp 13846 89
all 13847
imp 13848 89
+ 142 384
+ 13850 1
= 13851 8941
imp 13852 89
all 13853
imp 13854 89
+ 8941 1
= 13856 5
imp 13857 89
all 13858
imp 13859 89
= 13851 5
imp 13861 89
all 13862
imp 13863 89
imp 13860 13864
imp 13855 13865
+ 0 127
+ 384 653
+ 13868 1
= 13869 17
imp 13870 89
all 13871
imp 13872 89
= 13869 5
imp 13874 89
all 13875
imp 13876 89
imp 123 13877
imp 13873 13878
all 13879
+ 17 127
spec 140 13881 3280
spec 13880 2654 13882
spec 13866 13867 13883
= 13881 2654
= 13814 1
imp 13886 13864
spec 125 13881 3280
spec 13887 2654 13888
spec 12948 17 12949
refl 2654
law 13891
subst 8823 2654 13881 13890 13892
mp 13885 13889 13893
mp 13849 13884 13894
= 143 13816
imp 13896 89
all 13897
imp 13898 89
= 13856 384
imp 13900 89
all 13901
imp 13902 89
imp 7000 13860
imp 13903 13904
+ 653 384
+ 13906 1
= 13907 17
imp 13908 89
all 13909
imp 13910 89
= 13907 5
imp 13912 89
all 13913
imp 13914 89
imp 123 13915
imp 13911 13916
all 13917
spec 140 2654 3280
spec 13918 127 13919
spec 13905 13867 13920
mp 13805 13921 3280
= 127 13867
imp 5461 7000
spec 125 127 3280
spec 13924 13867 13925
= 1 13816
spec 3 127 3280
refl 13867
law 13929
subst 13927 13867 127 13928 13930
mp 13923 13926 13931
mp 13899 13922 13932
mp 13845 13895 13933
mp 13820 13841 13934
mp 13812 13813 13935
mp 295 13808 13936
intro 13937
= 11926 142
imp 13939 89
all 13940
imp 13941 89
= 13801 2210
imp 13943 89
all 13944
imp 13945 89
= 13856 10944
imp 13947 89
all 13948
imp 13949 89
+ 10944 1
= 13951 5
imp 13952 89
all 13953
imp 13954 89
imp 13955 13860
imp 13950 13956
spec 13918 1480 13919
spec 13957 127 13958
= 2654 1480
= 8822 1
imp 13961 13860
spec 125 2654 3280
spec 13962 1480 13963
= 1 2210
refl 1480
law 13966
subst 13965 1480 2654 3280 13967
mp 13960 13964 13968
mp 13946 13959 13969
= 11714 142
imp 13971 89
all 13972
imp 13973 89
= 11926 10937
imp 13975 89
all 13976
imp 13977 89
= 13951 9925
imp 13979 89
all 13980
imp 13981 89
+ 9925 1
= 13983 5
imp 13984 89
all 13985
imp 13986 89
imp 13987 13955
imp 13982 13988
+ 12929 1
= 13990 17
imp 13991 89
all 13992
imp 13993 89
= 13990 5
imp 13995 89
all 13996
imp 13997 89
imp 123 13998
imp 13994 13999
all 14000
spec 140 1480 3280
spec 14001 2242 14002
spec 13989 127 14003
= 1397 384
imp 14005 89
all 14006
imp 14007 89
= 1555 653
imp 14009 89
all 14010
imp 14011 89
= 13951 10946
imp 14013 89
all 14014
imp 14015 89
imp 123 14016
imp 14012 14017
= 2556 660
imp 14019 89
all 14020
imp 14021 89
+ 13096 1
= 14023 11505
imp 14024 89
all 14025
imp 14026 89
imp 123 14027
imp 14022 14028
all 14029
= 5083 127
imp 14031 89
all 14032
imp 14033 89
+ 13267 1
= 14035 163
imp 14036 89
all 14037
imp 14038 89
imp 123 14039
imp 14034 14040
all 14041
all 14042
spec 172 142 3280
spec 14043 142 14044
spec 14030 1 14045
spec 14018 5 14046
spec 107 142 3280
mp 14008 14047 14048
imp 462 454
spec 221 5 3280
spec 14050 1 14051
mp 215 14052 3280
mp 219 14049 14053
mp 13978 14004 14054
= 2242 127
= 10937 1
imp 14057 13987
spec 125 2242 3280
spec 14058 127 14059
mp 14056 14060 3280
mp 13974 14055 14061
mp 13942 13970 14062
mp 13805 13938 14063
mp 13800 3280 14064
intro 14065
= 1606 142
imp 14067 89
all 14068
imp 14069 89
spec 14068 1 3280
= 11486 8822
+ 1 10946
= 14073 12277
= 10946 142
imp 14074 14075
+ 1 13096
= 14077 13
= 13096 5
imp 14078 14079
all 14080
spec 46 1336 3280
spec 14081 127 14082
spec 14076 142 14083
= 12593 1
+ 10937 1336
+ 9925 10946
= 14087 1
* 384 25
* 653 150
= 14090 1
= 14090 1606
refl 14089
law 14093
subst 14092 25 5 3280 14094
subst 14091 2210 8822 3280 14095
= 1 14090
* 653 128
+ 9925 1606
= 14098 14099
* 660 8
+ 11505 2601
= 14101 14102
all 14103
spec 74 384 3280
spec 14104 17 14105
spec 14100 1 14106
subst 14097 14089 14086 14107 14094
subst 14088 14089 8822 14096 14108
= 12593 14073
= 1 9925
refl 10937
law 14112
subst 14111 10937 142 3280 14113
refl 11486
law 14115
subst 14110 142 10937 14114 14116
subst 14085 14086 8822 14109 14117
mp 14072 14084 14118
mp 13797 14071 14119
intro 14120
mp 14070 3280 14121
intro 14122
gen 14123
mp 122 3280 14124
intro 14125
dne 14126
mp 13800 3280 14127
intro 14128
mp 215 14066 14129
intro 14130
dne 14131
mp 13800 3280 14132
intro 14133
gen 14134
mp 13796 3280 14135
intro 14136
dne 14137
mp 13774 3280 14138
intro 14139
gen 14140
mp 431 3280 14141
intro 14142
dne 14143
intro 14144
intro 14145
gen 14146
gen 14147
gen 14148
mp 2192 13793 14149
intro 14150
mp 2167 3280 3280
intro 14152
intro 14153
mp 2169 3280 14154
intro 14155
dne 14156
mp 458 3280 3280
intro 14158
intro 14159
mp 2166 14157 14160
intro 14161
dne 14162
mp 458 3280 14163
mp 2169 3280 12644
intro 14165
dne 14166
mp 565 3280 14167
imp 638 565
imp 521 14169
all 14170
imp 14171 89
imp 7074 14172
imp 14173 89
imp 14174 89
imp 10737 14175
mp 14174 3280 3280
intro 14177
intro 14178
mp 14176 3280 14179
intro 14180
dne 14181
mp 14171 3280 3280
intro 14183
intro 14184
mp 14173 14182 14185
intro 14186
dne 14187
spec 14170 1 14188
mp 638 14189 3280
mp 565 14190 3280
intro 14191
intro 14192
gen 14193
mp 2173 14168 14194
intro 14195
mp 2176 14164 14196
intro 14197
intro 14198
gen 14199
gen 14200
gen 14201
mp 2183 14151 14202
intro 14203
mp 102 3280 11050
spec 92 1 3280
mp 92 3280 14206
gen 7360
mp 2154 14207 14208
intro 14209
mp 2157 14205 14210
intro 14211
gen 14212
mp 2161 14204 14213
intro 14214
spec 229 1 3280
spec 228 0 14216
mp 2149 14217 3280
mp 112 14218 7018
intro 14219
gen 14220
mp 2151 14215 14221
intro 14222
imp 2632 2595
imp 14224 89
imp 14225 89
all 14226
imp 14227 89
imp 14228 2609
imp 14229 89
imp 14230 89
imp 2757 14231
imp 14232 89
imp 14233 89
imp 2618 14234
imp 14235 89
imp 5017 2759
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 14241 2767
imp 14242 89
imp 14243 89
imp 4742 14244
imp 14245 89
imp 14246 89
imp 5003 14247
imp 14248 89
= 17 142
imp 14249 14250
imp 14236 14251
imp 5898 8552
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
imp 14257 8561
imp 14258 89
imp 14259 89
imp 8644 14260
imp 14261 89
imp 14262 89
imp 5884 14263
imp 14264 89
imp 14265 7225
imp 9074 14266
all 14267
all 14268
imp 4438 1403
= 1112 864
imp 14271 89
imp 3487 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
= 3404 127
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
imp 8629 14282
imp 3403 14283
imp 14284 89
imp 14277 14285
imp 14286 89
imp 14287 89
imp 14270 14288
imp 14289 89
imp 14290 89
imp 3473 14291
imp 14292 89
imp 5945 8623
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 14298 8632
imp 14299 89
imp 14300 89
imp 10336 14301
imp 14302 89
imp 14303 89
imp 5928 14304
imp 14305 89
imp 14306 1662
imp 14293 14307
all 14308
all 14309
all 14310
imp 5742 1595
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
= 3612 127
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 1605 14321
imp 3611 14322
imp 14323 89
imp 14316 14324
imp 14325 89
imp 14326 89
imp 1562 14327
imp 14328 89
imp 14329 89
imp 5728 14330
imp 14331 89
imp 7880 1662
imp 14332 14333
all 14334
all 14335
all 14336
all 14337
spec 1669 384 3280
spec 14338 142 14339
spec 14311 5 14340
spec 14269 1 14341
spec 7276 127 14342
spec 14252 17 14343
mp 1661 14344 3280
mp 1622 14345 3280
mp 11670 3280 14346
intro 14347
gen 14348
mp 2138 3280 14349
intro 14350
dne 14351
intro 14352
gen 14353
intro 14354
gen 14355
gen 14356
gen 14357
gen 14358
mp 2146 14223 14359
intro 14360
imp 1847 89
all 14362
spec 2023 5 3280
imp 1959 89
all 14365
imp 14366 89
imp 1722 2044
imp 14368 1779
imp 14369 89
imp 14370 89
all 14371
spec 2088 1 3280
spec 2087 5 14373
imp 2898 4986
imp 14375 89
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
spec 14380 1 3280
imp 2092 1253
imp 14384 89
imp 14385 89
imp 364 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 14371
imp 14395 89
spec 1957 5 3280
mp 14394 3280 3280
mp 14370 14398 3280
intro 14399
mp 14396 14397 14400
intro 14401
mp 1959 14383 14402
intro 14403
mp 14382 3280 14404
intro 14405
gen 14406
mp 14372 14374 14407
intro 14408
dne 14409
mp 14367 3280 14410
intro 14411
gen 14412
mp 14363 14364 14413
intro 14414
dne 14415
gen 14416
gen 14417
mp 2136 14361 14418
intro 14419
imp 1716 5883
imp 458 14421
all 14422
imp 14423 89
imp 4377 14424
imp 14425 89
imp 14426 89
= 25 51
imp 14428 89
all 14429
imp 14430 89
imp 14431 1520
imp 368 914
all 14433
all 14434
imp 14435 1022
imp 14436 89
imp 14437 89
imp 364 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14446 1470
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 1287 3054
imp 2053 14452
imp 14453 89
imp 14451 14454
imp 14455 89
imp 14456 89
imp 7123 14457
imp 14458 89
imp 14459 89
imp 14432 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
imp 14426 14465
imp 14427 1520
imp 14467 89
imp 14466 14468
imp 14469 89
spec 2085 0 3280
mp 14426 3280 3280
intro 14472
dne 14473
intro 14474
mp 14466 3280 14475
mp 14467 14476 7329
intro 14477
mp 14470 14471 14478
intro 14479
mp 2087 3280 14480
intro 14481
imp 2078 89
all 14483
spec 2048 1 3280
spec 2047 5 14485
imp 1781 89
all 14487
imp 14488 89
spec 14487 1 3280
mp 2079 3280 4690
mp 2059 3280 3280
intro 14492
dne 14493
intro 14494
mp 2081 14491 14495
intro 14496
mp 2084 14490 14497
intro 14498
mp 14489 3280 14499
intro 14500
gen 14501
mp 14484 14486 14502
intro 14503
dne 14504
mp 2087 3280 14505
intro 14506
mp 14427 14482 14507
intro 14508
dne 14509
gen 14510
gen 14511
mp 2089 14420 14512
intro 14513
imp 7094 89
all 14515
imp 14516 89
spec 2048 5 3280
spec 14517 1 14518
imp 1709 89
all 14520
imp 14521 89
imp 2139 89
all 14523
imp 14524 89
spec 14523 5 3280
spec 1689 1 3280
mp 1496 14527 3280
intro 14528
mp 1691 14526 14529
intro 14530
mp 14525 3280 14531
intro 14532
gen 14533
mp 2043 3280 14534
intro 14535
dne 14536
mp 14522 3280 14537
intro 14538
gen 14539
mp 2046 14519 14540
intro 14541
dne 14542
gen 14543
gen 14544
mp 2049 14514 14545
intro 14546
imp 330 14517
all 14548
all 14549
= 7 6
imp 14551 89
all 14552
imp 14553 89
= 7 183
imp 14555 89
all 14556
imp 14557 89
imp 14558 14517
imp 1638 1470
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 1287 1650
imp 1604 14565
imp 14566 89
imp 14564 14567
imp 14568 89
imp 14569 89
imp 1469 14570
imp 14571 89
imp 14572 89
imp 1623 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 330 14581
all 14582
spec 14583 208 3280
spec 14559 1 14584
spec 107 208 3280
mp 14554 14585 14586
gen 14587
intro 14588
all 14559
imp 14549 14590
all 14591
= 7 0
imp 14593 89
all 14594
imp 14595 89
imp 14596 2047
all 14597
ind 14549
imp 112 201
imp 368 14600
spec 6910 0 6911
spec 14601 1 14602
mp 14596 14603 3280
mp 112 14604 7018
mp 195 6897 14605
intro 14606
dne 14607
intro 14608
gen 14609
mp 14598 14599 14610
imp 1518 89
imp 320 1520
imp 7137 1899
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 14618 2111
imp 14619 89
imp 14620 89
imp 14613 14621
imp 14622 89
imp 14623 89
imp 7122 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
spec 14515 0 3280
imp 1518 1520
imp 7334 1022
imp 14632 89
imp 14633 89
imp 364 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
= 64 5
imp 14643 89
imp 14642 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
imp 207 1534
imp 1532 14650
imp 14651 89
imp 14649 14652
imp 14653 89
imp 14654 89
imp 12425 14655
imp 14656 89
imp 14657 89
imp 14631 14658
imp 14659 89
spec 14627 1 3280
mp 14631 3280 7329
imp 14435 408
imp 14663 89
imp 14664 89
imp 364 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 56 89
imp 14673 14674
imp 14675 89
spec 14647 51 3280
spec 419 17 3280
mp 14673 3280 14678
spec 56 1 3280
mp 56 14679 14680
intro 14681
mp 14676 14677 14682
intro 14683
mp 14649 3280 14684
mp 14651 14685 7360
intro 14686
mp 14654 12440 14687
intro 14688
mp 14657 14662 14689
intro 14690
mp 14660 14661 14691
intro 14692
mp 14629 14630 14693
intro 14694
mp 14517 3280 14695
intro 14696
imp 1638 1672
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 1440 1650
imp 1604 14703
imp 14704 89
imp 14702 14705
imp 14706 89
imp 14707 89
imp 1693 14708
imp 14709 89
imp 14710 89
imp 1623 14711
imp 14712 89
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
all 14717
imp 14718 89
imp 2793 1470
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14724 7453
imp 14725 89
imp 14726 89
imp 1469 14727
imp 14728 89
imp 14729 89
imp 2779 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 280 14738
spec 14739 1 3280
+ 351 1
= 14741 17
imp 14742 89
all 14743
imp 14744 89
= 7 351
imp 14746 89
all 14747
imp 14748 89
s 7346
= 184 14750
imp 14751 89
all 14752
imp 14753 89
+ 14750 1
= 14755 5
imp 14756 89
all 14757
imp 14758 89
imp 14759 201
imp 14754 14760
s 55
spec 6910 14762 6911
spec 14761 5 14763
= 208 14762
= 6 1
imp 14766 201
spec 125 208 3280
spec 14767 14762 14768
= 1 351
= 351 1
+ 1 51
spec 15 1 3280
spec 14 51 14773
+ 5 51
= 1 14775
= 14775 1
s 5273
s 12864
= 14779 208
add0 1
law 14781
refl 14778
law 14783
subst 14780 5273 1 14782 14784
addS 1 0
law 14786
subst 14777 14778 208 14785 14787
refl 14772
law 14789
subst 14776 14772 208 14788 14790
= 351 208
refl 14762
law 14793
subst 14792 55 1 14680 14794
subst 14771 208 14772 14791 14795
subst 14771 14772 246 14774 14796
subst 14770 14762 246 14797 14794
subst 14766 14772 246 14774 14791
subst 14766 246 14762 14798 14799
mp 14765 14769 14800
mp 14749 14764 14801
= 2346 17
imp 14803 89
all 14804
imp 14805 89
= 14741 2242
imp 14807 89
all 14808
imp 14809 89
= 14755 10937
imp 14811 89
all 14812
imp 14813 89
= 11714 5
imp 14815 89
all 14816
imp 14817 89
imp 14818 14759
imp 14814 14819
* 51 127
s 14821
+ 14822 1
= 14823 17
imp 14824 89
all 14825
imp 14826 89
= 14823 5
imp 14828 89
all 14829
imp 14830 89
imp 123 14831
imp 14827 14832
all 14833
spec 140 14762 3280
spec 14834 302 14835
spec 14820 5 14836
= 14755 2210
imp 14838 89
all 14839
imp 14840 89
imp 123 14841
imp 326 14842
imp 1301 14843
= 14755 10946
imp 14845 89
all 14846
imp 14847 89
imp 123 14848
imp 326 14849
imp 1604 14850
all 14851
= 14755 163
imp 14853 89
all 14854
imp 14855 89
imp 123 14856
imp 326 14857
imp 1532 14858
all 14859
all 14860
spec 2040 51 3280
spec 14861 127 14862
spec 14852 1 14863
spec 14844 1 14864
imp 1467 89
imp 7000 89
imp 14867 2345
spec 700 127 3280
spec 14868 51 14869
mp 14866 14870 3280
mp 1479 14865 14871
= 1480 0
mul0 127
law 14874
subst 14873 0 1 6959 14875
subst 2351 302 0 14876 11001
mp 320 3280 14877
intro 14878
mp 206 14879 7022
intro 14880
mp 6954 7019 14881
mp 250 14872 14882
spec 107 1 3280
mp 107 14883 14884
mp 14810 14837 14885
imp 13728 14818
spec 125 302 3280
spec 14887 5 14888
mp 982 14889 3280
mp 14806 14886 14890
mp 14745 14802 14891
mp 330 14740 14892
imp 2809 89
all 14894
imp 14895 89
imp 8521 89
all 14897
imp 14898 89
imp 8591 89
all 14900
imp 14901 89
= 258 0
imp 5087 14903
imp 2554 14903
= 184 3367
imp 14906 89
all 14907
imp 14908 89
imp 14909 5104
all 14910
all 14911
s 1349
* 14913 5
s 14914
= 806 14915
imp 14916 89
all 14917
imp 14918 89
* 1 14915
+ 14920 127
= 17 14921
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
imp 14919 14926
imp 14927 89
imp 14928 89
imp 14912 14929
imp 14930 89
imp 14931 89
imp 364 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 14940 2759
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 14945 8510
imp 14946 89
imp 14947 89
imp 14905 14948
imp 14949 89
imp 14950 89
imp 14904 14951
imp 14952 89
imp 14953 89
all 14954
imp 14955 89
spec 14900 183 3280
= 183 0
imp 2560 14958
imp 1561 14958
= 184 2871
imp 14961 89
all 14962
imp 14963 89
imp 14964 2579
all 14965
all 14966
* 5858 5
s 14968
= 806 14969
imp 14970 89
all 14971
imp 14972 89
* 1 14969
+ 14974 127
= 17 14975
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
imp 14973 14980
imp 14981 89
imp 14982 89
imp 14967 14983
imp 14984 89
imp 14985 89
imp 364 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
= 1432 384
imp 14995 89
imp 14994 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 1605 2606
imp 2542 15002
imp 15003 89
imp 15001 15004
imp 15005 89
imp 15006 89
imp 14960 15007
imp 15008 89
imp 15009 89
imp 14959 15010
imp 15011 89
spec 14954 5 3280
mp 2560 3280 3280
intro 15014
dne 15015
intro 15016
mp 14959 3280 15017
mp 1561 3280 3280
intro 15019
dne 15020
intro 15021
mp 14960 3280 15022
imp 8329 1579
all 15024
all 15025
s 13430
+ 15027 1
= 15028 8334
imp 15029 89
all 15030
imp 15031 89
+ 8339 13430
= 17 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 15032 15038
imp 15039 89
imp 15040 89
imp 15026 15041
imp 15042 89
imp 15043 89
imp 364 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
* 12963 5
= 15053 142
imp 15054 89
imp 15052 15055
imp 15056 89
spec 14999 12963 3280
* 127 1302
s 15059
+ 15060 1
= 15061 14969
imp 15062 89
all 15063
imp 15064 89
+ 14974 15059
= 17 15066
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
imp 15065 15071
imp 15072 89
imp 15073 89
imp 14967 15074
imp 15075 89
imp 15076 89
imp 364 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
imp 2632 15085
imp 824 5104
all 15087
all 15088
imp 15089 918
imp 15090 89
imp 15091 89
imp 364 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
imp 934 5104
all 15101
all 15102
* 127 1563
s 15104
+ 15105 1
= 15106 943
imp 15107 89
all 15108
imp 15109 89
+ 948 15104
= 17 15111
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 15110 15116
imp 15117 89
imp 15118 89
imp 15103 15119
imp 15120 89
imp 15121 89
imp 364 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15100 15130
all 15131
spec 971 653 3280
spec 15132 17 15133
spec 15086 1 15134
mp 1638 15135 3280
mp 15052 3280 15136
* 899 17
= 15138 1
* 653 64
* 660 10107
= 15141 1
= 15141 2601
refl 15140
law 15144
subst 15143 64 127 3280 15145
subst 15142 9925 142 3280 15146
* 1 991
= 1 15141
* 1 10946
* 5 13096
= 15151 59
refl 15150
law 15153
subst 15152 10946 991 13099 15154
spec 12967 5 12968
* 1606 5
* 11505 17
= 15158 1432
refl 15157
law 15160
subst 15159 1606 12963 12973 15161
= 1 15158
spec 12980 5 12986
subst 15163 15157 15140 15164 15161
subst 15142 15157 15053 15162 15165
subst 15142 15053 15150 15156 15166
subst 15142 15150 15148 15155 15167
subst 15149 15140 15148 15168 15145
subst 15139 15150 15148 15155 15156
subst 15139 15148 15140 15169 15170
subst 15139 15140 142 15147 15171
mp 15054 15137 15172
intro 15173
mp 15057 15058 15174
intro 15175
mp 15001 3280 15176
mp 2542 3280 3280
= 2601 0
refl 127
law 15180
subst 1889 127 0 3280 15181
mul0 653
law 15183
subst 15179 0 127 15182 15184
* 660 142
= 1 15186
refl 9925
law 15188
subst 15187 9925 142 3280 15189
subst 12163 9925 0 15185 15190
mp 1561 3280 15191
intro 15192
mp 1440 15178 15193
intro 15194
intro 15195
mp 15003 15177 15196
intro 15197
mp 15006 15023 15198
intro 15199
mp 15009 15018 15200
intro 15201
mp 15012 15013 15202
intro 15203
mp 14956 14957 15204
intro 15205
intro 15206
mp 1333 3280 3280
intro 15208
intro 15209
mp 14560 3280 15210
intro 15211
dne 15212
mp 1333 15207 15213
intro 15214
mp 1638 3280 3280
intro 15216
intro 15217
mp 14560 3280 15218
intro 15219
dne 15220
mp 1638 15215 15221
intro 15222
mp 14561 15223 3280
mp 14902 3280 15224
intro 15225
gen 15226
mp 14563 3280 15227
intro 15228
dne 15229
intro 15230
mp 14566 3280 3280
intro 15232
intro 15233
mp 14568 3280 15234
intro 15235
dne 15236
mp 14566 15231 15237
intro 15238
mp 14564 3280 3280
intro 15240
intro 15241
mp 14568 3280 15242
intro 15243
dne 15244
mp 14564 15239 15245
intro 15246
mp 14569 3280 3280
intro 15248
intro 15249
mp 14571 3280 15250
intro 15251
dne 15252
mp 14569 15247 15253
intro 15254
mp 1469 3280 3280
intro 15256
intro 15257
mp 14571 3280 15258
intro 15259
dne 15260
mp 1469 15255 15261
intro 15262
mp 14572 3280 3280
intro 15264
intro 15265
mp 14574 3280 15266
intro 15267
dne 15268
mp 14572 15263 15269
intro 15270
mp 1623 3280 3280
intro 15272
intro 15273
mp 14574 3280 15274
intro 15275
dne 15276
mp 1623 15271 15277
intro 15278
mp 14575 15279 3280
mp 14899 3280 15280
intro 15281
gen 15282
mp 14577 3280 15283
intro 15284
dne 15285
mp 14896 3280 15286
intro 15287
gen 15288
mp 14580 14893 15289
intro 15290
dne 15291
mp 14719 3280 15292
intro 15293
gen 15294
mp 984 3280 15295
intro 15296
dne 15297
mp 14517 3280 15298
intro 15299
mp 1534 14697 15300
intro 15301
dne 15302
mp 14517 3280 15303
intro 15304
mp 206 3280 3280
intro 15306
dne 15307
intro 15308
intro 15309
mp 14651 14685 15310
intro 15311
mp 14654 12440 15312
intro 15313
mp 14657 14662 15314
intro 15315
mp 14660 14661 15316
intro 15317
mp 14629 14630 15318
intro 15319
mp 14517 3280 15320
intro 15321
mp 207 15305 15322
intro 15323
dne 15324
mp 14517 3280 15325
intro 15326
imp 776 4377
imp 1479 15328
spec 9771 17 9772
spec 15329 51 15330
mp 1532 15331 3280
mp 1518 15332 3280
mp 9761 9762 15333
intro 15334
dne 15335
intro 15336
intro 15337
mp 14651 14685 15338
intro 15339
mp 14654 12440 15340
intro 15341
mp 14657 14662 15342
intro 15343
mp 14660 14661 15344
intro 15345
mp 14629 14630 15346
intro 15347
mp 14517 3280 15348
intro 15349
mp 14612 15327 15350
intro 15351
dne 15352
intro 15353
imp 2304 14738
spec 15355 1 3280
imp 136 201
imp 881 15357
spec 6910 5 6911
spec 15358 17 15359
mp 330 15360 3280
= 806 6
imp 15362 89
all 15363
imp 15364 89
imp 15365 136
spec 442 5 3280
spec 15366 17 15367
mp 727 15368 3280
mp 528 15361 15369
mp 280 15356 15370
intro 15371
gen 15372
mp 14583 15354 15373
intro 15374
gen 15375
intro 15376
gen 15377
mp 14592 14611 15378
mp 14550 14589 15379
gen 15380
mp 2049 14547 15381
intro 15382
* 702 17
+ 15384 1
= 15385 163
imp 15386 89
all 15387
imp 15388 89
= 2030 15384
imp 15390 89
all 15391
imp 15392 89
* 704 127
= 1194 15394
imp 15395 89
all 15396
imp 15397 89
+ 15394 1
= 15399 5
imp 15400 89
all 15401
imp 15402 89
= 1194 5
imp 15404 89
all 15405
imp 15406 89
imp 15403 15407
imp 15398 15408
* 653 142
s 15410
+ 15411 1
= 15412 17
imp 15413 89
all 15414
imp 15415 89
= 15412 5
imp 15417 89
all 15418
imp 15419 89
imp 123 15420
imp 15416 15421
all 15422
s 163
spec 140 15424 3280
spec 15423 12196 15425
spec 15409 70 15426
+ 161 51
+ 15428 1
= 15429 15384
imp 15430 89
all 15431
imp 15432 89
= 2030 15428
imp 15434 89
all 15435
imp 15436 89
+ 1192 51
= 1194 15438
imp 15439 89
all 15440
imp 15441 89
+ 15438 1
= 15443 5
imp 15444 89
all 15445
imp 15446 89
imp 15447 15407
imp 15442 15448
+ 163 51
spec 15423 15450 15425
spec 15449 12196 15451
= 15424 15450
= 2029 1
imp 15454 15407
spec 125 15424 3280
spec 15455 15450 15456
+ 51 10081
= 1 15428
= 15428 1
+ 10081 51
+ 2459 1
+ 1 2459
= 15462 15463
spec 15 10081 3280
spec 15464 51 15465
= 15428 14772
spec 5264 5 5265
refl 15450
law 15469
subst 15467 163 10081 15468 15470
subst 15460 15461 15458 15466 15471
subst 15459 15450 15458 15472 15470
s 10081
+ 2459 51
= 1 15475
= 15475 1
+ 10081 0
s 15478
+ 2459 0
s 15480
= 15481 208
add0 10081
law 15483
refl 15479
law 15485
subst 15482 15478 10081 15484 15486
addS 10081 0
law 15488
subst 15477 15479 15474 15487 15489
refl 15461
law 15491
subst 15476 15461 15474 15490 15492
= 2029 208
refl 15424
law 15495
subst 15494 163 10081 15468 15496
subst 15454 15474 15461 15493 15497
subst 15454 15461 15458 15466 15498
subst 15454 15458 15450 15473 15499
mp 15453 15457 15500
mp 15437 15452 15501
+ 161 17
+ 15503 1
= 15504 15384
imp 15505 89
all 15506
imp 15507 89
= 15429 15503
imp 15509 89
all 15510
imp 15511 89
+ 1192 127
= 15443 15513
imp 15514 89
all 15515
imp 15516 89
+ 15513 1
= 15518 5
imp 15519 89
all 15520
imp 15521 89
imp 15522 15447
imp 15517 15523
+ 15410 51
+ 15525 1
= 15526 17
imp 15527 89
all 15528
imp 15529 89
= 15526 5
imp 15531 89
all 15532
imp 15533 89
imp 123 15534
imp 15530 15535
all 15536
+ 163 5
spec 140 15450 3280
spec 15537 15538 15539
spec 15524 12196 15540
= 162 161
imp 15542 89
all 15543
imp 15544 89
+ 1192 1
= 15546 1192
imp 15547 89
all 15548
imp 15549 89
+ 1192 5
= 15443 15551
imp 15552 89
all 15553
imp 15554 89
imp 250 15555
imp 15550 15556
+ 15410 1
= 15558 15410
imp 15559 89
all 15560
imp 15561 89
+ 15410 17
+ 15563 1
+ 15410 5
= 15564 15565
imp 15566 89
all 15567
imp 15568 89
imp 123 15569
imp 15562 15570
all 15571
= 4421 127
imp 15573 89
all 15574
imp 15575 89
+ 4420 17
+ 15577 1
= 15578 150
imp 15579 89
all 15580
imp 15581 89
imp 123 15582
imp 15576 15583
all 15584
all 15585
spec 159 163 3280
spec 15586 163 15587
spec 15572 51 15588
spec 15557 5 15589
spec 107 163 3280
mp 15545 15590 15591
mp 326 15592 3280
mp 15512 15541 15593
= 15538 12196
= 15503 1
imp 15596 15522
spec 125 15538 3280
spec 15597 12196 15598
+ 5 10081
= 1 15384
= 15384 1
+ 51 127
* 15603 5
* 6743 17
= 15605 1
+ 350 163
+ 7346 161
= 15608 1
+ 5 163
+ 17 161
= 15611 25
refl 15610
law 15613
subst 15612 163 10081 15468 15614
+ 1 161
= 15608 15616
spec 56 5 3280
refl 15607
law 15619
subst 15617 350 5 15618 15620
subst 15609 15610 15600 15615 15621
* 6743 1
+ 55 1480
= 15623 15624
+ 51 5
* 15626 1
+ 55 59
= 15627 15628
all 15629
spec 80 51 3280
spec 15630 127 15631
spec 15625 5 15632
subst 15606 15607 15600 15622 15633
= 15384 1432
= 702 1
+ 127 51
spec 12948 51 12949
= 1 6772
= 6772 1
s 11661
= 6780 208
refl 15641
law 15643
subst 15642 11661 127 11663 15644
addS 127 0
law 15646
subst 15640 15641 258 15645 15647
refl 15637
law 15649
subst 15639 15637 258 15648 15650
subst 15636 15637 15603 15638 15651
refl 12196
law 15653
subst 15635 258 15603 15652 15654
subst 15602 15604 15600 15634 15655
subst 15601 12196 15600 15656 15654
+ 10081 5
spec 15464 5 15465
= 15503 42
refl 15538
law 15661
subst 15660 163 10081 15468 15662
subst 15596 15658 15600 15659 15663
subst 15596 15600 12196 15657 15664
mp 15595 15599 15665
mp 15508 15594 15666
mp 15433 15502 15667
mp 15393 15427 15668
= 4556 142
imp 15670 89
all 15671
imp 15672 89
= 15399 2242
imp 15674 89
all 15675
imp 15676 89
imp 136 15677
imp 15673 15678
= 5821 384
imp 15680 89
all 15681
imp 15682 89
* 930 17
+ 15684 1
= 15685 2210
imp 15686 89
all 15687
imp 15688 89
imp 123 15689
imp 15683 15690
all 15691
= 4711 127
imp 15693 89
all 15694
imp 15695 89
+ 7497 1
= 15697 163
imp 15698 89
all 15699
imp 15700 89
imp 123 15701
imp 15696 15702
all 15703
all 15704
spec 172 258 3280
spec 15705 17 15706
spec 15692 5 15707
spec 15679 1 15708
mp 2028 15709 3280
mp 123 15710 3280
mp 15389 15669 15711
intro 15712
intro 15713
intro 15714
gen 15715
gen 15716
gen 15717
gen 15718
mp 2041 15383 15719
intro 15720
imp 1833 89
all 15722
imp 15723 89
imp 2023 15724
all 15725
imp 1817 89
all 15727
imp 15728 89
ind 2023
spec 15727 51 3280
mp 1976 15731 3280
intro 15732
mp 15729 15730 15733
imp 8359 89
all 15735
imp 15736 89
spec 15735 58 3280
s 15394
+ 15739 1
= 15740 8334
imp 15741 89
all 15742
imp 15743 89
+ 8339 15394
= 17 15745
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
imp 15744 15750
imp 15751 89
imp 15752 89
imp 8332 15753
imp 15754 89
imp 15755 89
imp 364 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
imp 1847 15764
spec 2019 5 3280
spec 15765 1 15766
mp 1990 15767 3280
mp 2017 15738 15768
intro 15769
mp 15737 3280 15770
intro 15771
gen 15772
mp 2022 3280 15773
intro 15774
dne 15775
intro 15776
gen 15777
mp 15726 15734 15778
mp 2024 15721 15779
intro 15780
* 704 142
s 15782
+ 15783 1
= 15784 8334
imp 15785 89
all 15786
imp 15787 89
+ 8339 15782
= 17 15789
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
imp 15788 15794
imp 15795 89
imp 15796 89
imp 8332 15797
imp 15798 89
imp 15799 89
imp 364 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
imp 14964 1803
all 15809
all 15810
* 930 384
s 15812
+ 15813 1
= 15814 14969
imp 15815 89
all 15816
imp 15817 89
+ 14974 15812
= 17 15819
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
imp 15818 15824
imp 15825 89
imp 15826 89
imp 15811 15827
imp 15828 89
imp 15829 89
imp 364 15830
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
all 15836
imp 15837 89
= 7 530
imp 15839 89
all 15840
imp 15841 89
* 1 530
+ 15843 5
= 653 15844
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
imp 15842 15849
imp 15850 89
imp 15851 383
imp 14964 15852
all 15853
all 15854
imp 15855 89
imp 15826 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
all 15862
imp 669 383
imp 14909 15864
all 15865
all 15866
imp 15867 89
imp 14928 15868
imp 15869 89
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
all 15874
imp 15875 89
* 258 17
= 864 833
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
imp 830 15882
imp 15883 89
imp 15884 383
imp 824 15885
all 15886
all 15887
imp 15888 89
imp 820 15889
imp 15890 89
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
all 15897
all 15898
spec 856 5 3280
spec 15899 1 15900
spec 854 258 15901
spec 15876 15877 15902
imp 14909 1803
all 15904
all 15905
* 1349 653
s 15907
+ 15908 1
= 15909 14915
imp 15910 89
all 15911
imp 15912 89
+ 14920 15907
= 17 15914
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
imp 15913 15919
imp 15920 89
imp 15921 89
imp 15906 15922
imp 15923 89
imp 15924 89
imp 364 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
* 2871 660
s 15934
+ 15935 1
= 15936 2963
imp 15937 89
all 15938
imp 15939 89
+ 2968 15934
= 17 15941
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
imp 15940 15946
imp 15947 89
imp 15948 89
imp 2960 15949
imp 15950 89
imp 15951 89
imp 364 15952
imp 15953 89
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
all 15958
imp 15959 89
= 127 357
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
imp 355 15965
imp 15966 89
= 384 376
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
imp 374 15972
imp 15973 89
= 384 1795
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
imp 1794 15979
imp 15980 89
imp 15974 15981
imp 14909 15982
all 15983
all 15984
= 127 15914
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
imp 15913 15990
imp 15991 89
imp 15992 89
imp 15985 15993
imp 15994 89
imp 15995 89
imp 15967 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
spec 15958 5 3280
spec 15999 1 3280
= 349 14822
imp 16004 89
all 16005
imp 16006 89
* 1 14822
+ 16008 51
= 142 16009
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
imp 16007 16014
imp 16015 89
= 246 930
imp 16017 89
all 16018
imp 16019 89
* 51 142
s 16021
= 7 16022
imp 16023 89
all 16024
imp 16025 89
* 1 16022
+ 16027 5
= 384 16028
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
imp 16026 16033
imp 16034 89
= 7 14750
imp 16036 89
all 16037
imp 16038 89
* 1 14750
+ 16040 5
= 127 16041
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
imp 16039 16046
imp 16047 89
imp 16035 16048
imp 7994 16049
spec 15854 0 3280
spec 16050 51 16051
spec 256 384 3280
mp 16020 16052 16053
mp 16016 16054 3280
mp 364 3280 16055
= 5 660
imp 16057 89
* 388 384
s 16059
= 1790 16060
imp 16061 89
all 16062
imp 16063 89
* 1 16060
+ 16065 1788
= 653 16066
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
imp 16064 16071
imp 16072 89
+ 388 1
= 16074 2871
imp 16075 89
all 16076
imp 16077 89
s 258
+ 16079 1
= 16080 3367
imp 16081 89
all 16082
imp 16083 89
* 16079 653
s 16085
= 7 16086
imp 16087 89
all 16088
imp 16089 89
* 1 16086
+ 16091 5
= 660 16092
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
imp 16090 16097
imp 16098 89
* 16079 142
s 16100
= 7 16101
imp 16102 89
all 16103
imp 16104 89
* 1 16101
+ 16106 5
= 384 16107
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
imp 16105 16112
imp 16113 89
imp 16099 16114
imp 16084 16115
imp 840 15851
imp 2957 16117
all 16118
spec 16119 6 3280
spec 16116 58 16120
= 16080 6
imp 16122 89
all 16123
imp 16124 89
imp 6907 16125
spec 190 6 3280
spec 16126 660 16127
mp 1234 16128 3280
mp 16078 16121 16129
* 258 653
s 16131
= 7 16132
imp 16133 89
all 16134
imp 16135 89
* 1 16132
+ 16137 5
= 660 16138
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
imp 16136 16143
imp 16144 89
s 12196
+ 16146 1
= 16147 16086
imp 16148 89
all 16149
imp 16150 89
+ 16091 12196
= 660 16152
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
imp 16151 16157
imp 16158 89
imp 16145 16159
imp 11984 16160
* 388 660
s 16162
= 1790 16163
imp 16164 89
all 16165
imp 16166 89
* 1 16163
+ 16168 1788
= 831 16169
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
imp 16167 16174
imp 16175 89
imp 840 16176
imp 2867 16177
all 16178
spec 16179 5 3280
spec 16161 1 16180
mp 1234 16181 3280
all 16119
imp 7386 874
all 16184
all 16185
= 806 3367
imp 16187 89
all 16188
imp 16189 89
imp 765 16145
imp 16190 16191
imp 16186 16192
* 183 864
s 16194
= 7 16195
imp 16196 89
all 16197
imp 16198 89
* 1 16195
+ 16200 5
= 1302 16201
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
imp 16199 16206
imp 16207 89
imp 16208 840
imp 8091 16209
all 16210
all 16211
imp 15851 840
imp 2957 16213
imp 16212 16214
all 16215
* 183 1302
s 16217
= 7 16218
imp 16219 89
all 16220
imp 16221 89
* 1 16218
+ 16223 5
= 1563 16224
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
imp 16222 16229
imp 16230 89
imp 16231 873
imp 652 16232
all 16233
all 16234
imp 669 873
imp 881 16236
imp 16235 16237
all 16238
all 16239
* 183 1563
s 16241
= 7 16242
imp 16243 89
all 16244
imp 16245 89
* 1 16242
+ 16247 5
= 2563 16248
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
imp 16246 16253
imp 16254 89
= 1302 662
imp 16256 89
all 16257
imp 16258 89
imp 16259 89
imp 659 16260
imp 16261 89
imp 16255 16262
imp 652 16263
all 16264
all 16265
= 831 784
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 782 16271
imp 16272 89
imp 16273 16208
imp 881 16274
imp 16266 16275
all 16276
all 16277
all 16278
* 183 2563
s 16280
= 7 16281
imp 16282 89
all 16283
imp 16284 89
* 1 16281
+ 16286 5
= 3283 16287
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
imp 16285 16292
imp 16293 89
imp 16294 669
imp 652 16295
all 16296
all 16297
imp 888 16231
imp 881 16299
imp 16298 16300
all 16301
all 16302
all 16303
all 16304
= 3515 866
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
imp 863 16310
imp 16311 89
imp 16312 669
imp 652 16313
all 16314
all 16315
= 2563 662
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
imp 659 16321
imp 16322 89
imp 888 16323
imp 881 16324
imp 16316 16325
all 16326
all 16327
all 16328
all 16329
all 16330
spec 897 384 3280
spec 16331 142 16332
spec 16305 127 16333
spec 16279 17 16334
spec 16240 1349 16335
spec 16216 5 16336
spec 16193 1 16337
mp 16183 16338 3280
mp 14964 16339 3280
mp 383 16340 3280
mp 15851 16182 16341
mp 16073 16130 16342
intro 16343
= 25 831
imp 16345 89
all 16346
imp 16347 89
imp 2352 6907
imp 136 16349
spec 225 5 3280
spec 16350 660 16351
spec 15366 660 15367
mp 14964 16353 3280
mp 16348 16352 16354
mp 16058 16355 3280
mp 1234 16344 16356
mp 1802 3280 16357
intro 16358
* 6 17
s 16360
+ 16361 1
* 4817 142
s 16363
= 16362 16364
imp 16365 89
all 16366
imp 16367 89
* 1 16364
+ 16369 16360
= 384 16370
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
imp 16368 16375
imp 16376 89
subst 321 5 660 3280 4795
+ 3369 1
* 7390 142
s 16380
= 16379 16381
imp 16382 89
all 16383
imp 16384 89
* 1 16381
+ 16386 3368
= 384 16387
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
imp 16385 16392
imp 16393 89
s 7500
= 7 16395
imp 16396 89
all 16397
imp 16398 89
* 1 16395
+ 16400 5
= 142 16401
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
imp 16399 16406
imp 16407 89
= 4711 16395
imp 16409 89
all 16410
imp 16411 89
+ 16400 660
= 142 16413
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
imp 16412 16418
imp 16419 89
+ 2871 1
= 16421 8062
imp 16422 89
all 16423
imp 16424 89
* 1 8062
+ 16426 831
= 384 16427
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
imp 16425 16432
imp 16433 89
= 7 8062
imp 16435 89
all 16436
imp 16437 89
+ 16426 5
= 384 16439
imp 16440 89
all 16441
imp 16442 89
imp 16443 89
imp 16438 16444
imp 16445 89
imp 16446 12287
imp 16434 16447
s 7658
= 184 16449
imp 16450 89
all 16451
imp 16452 89
* 1 16449
+ 16454 17
= 653 16455
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 16453 16460
imp 16461 89
= 7 16449
imp 16463 89
all 16464
imp 16465 89
+ 16454 5
= 653 16467
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 16466 16472
imp 16473 89
imp 16474 119
imp 16462 16475
all 16476
= 184 16132
imp 16478 89
all 16479
imp 16480 89
+ 16137 17
= 660 16482
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
imp 16481 16487
imp 16488 89
imp 16145 119
imp 16489 16490
all 16491
all 16492
= 831 607
imp 16494 89
all 16495
imp 16496 89
imp 16497 89
imp 605 16498
imp 16499 89
= 831 758
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
imp 757 16505
imp 16506 89
imp 16507 119
imp 16500 16508
all 16509
all 16510
all 16511
spec 771 127 3280
spec 16512 17 16513
spec 16493 660 16514
spec 16477 653 16515
spec 16448 1 16516
* 2871 384
s 16518
= 4711 16519
imp 16520 89
all 16521
imp 16522 89
* 1 16519
+ 16524 660
= 653 16525
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
imp 16523 16530
imp 16531 89
= 16421 2871
imp 16533 89
all 16534
imp 16535 89
+ 3367 1
= 16537 3367
imp 16538 89
all 16539
imp 16540 89
* 3367 653
s 16542
= 7 16543
imp 16544 89
all 16545
imp 16546 89
* 1 16543
+ 16548 5
= 660 16549
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
imp 16547 16554
imp 16555 89
imp 16556 16446
imp 16541 16557
spec 16119 660 3280
spec 16558 653 16559
spec 107 1349 3280
mp 16536 16560 16561
mp 16532 16562 3280
mp 16420 16517 16563
= 184 570
imp 16565 89
all 16566
imp 16567 89
* 1 570
+ 16569 17
= 384 16570
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
imp 16568 16575
imp 16576 89
subst 16577 5 660 3280 3280
mp 16408 16564 16578
subst 16394 653 1 16579 3280
subst 16377 660 5 16378 16580
mp 1802 3280 16581
intro 16582
mp 16058 16359 16583
intro 16584
dne 16585
intro 16586
intro 16587
gen 16588
gen 16589
mp 15811 3280 16590
mp 15826 16591 3280
intro 16592
mp 15829 16056 16593
intro 16594
mp 15832 16003 16595
intro 16596
mp 16001 16002 16597
intro 16598
intro 16599
mp 15855 3280 3280
intro 16601
intro 16602
mp 15857 3280 16603
intro 16604
dne 16605
mp 15855 16600 16606
intro 16607
mp 15826 3280 3280
intro 16609
intro 16610
mp 15857 3280 16611
intro 16612
dne 16613
mp 15826 16608 16614
intro 16615
mp 15858 16616 3280
mp 15960 3280 16617
intro 16618
gen 16619
mp 15860 3280 16620
intro 16621
dne 16622
mp 15933 3280 16623
intro 16624
gen 16625
mp 15863 15903 16626
intro 16627
dne 16628
intro 16629
mp 820 3280 3280
intro 16631
intro 16632
mp 1980 3280 16633
intro 16634
dne 16635
mp 820 16630 16636
intro 16637
mp 1979 3280 3280
intro 16639
intro 16640
mp 1980 3280 16641
intro 16642
dne 16643
mp 1979 16638 16644
intro 16645
mp 1981 3280 3280
intro 16647
intro 16648
mp 1983 3280 16649
intro 16650
dne 16651
mp 1981 16646 16652
intro 16653
mp 364 3280 3280
intro 16655
intro 16656
mp 1983 3280 16657
intro 16658
dne 16659
mp 364 16654 16660
intro 16661
mp 1984 16662 3280
mp 15838 3280 16663
intro 16664
gen 16665
mp 1986 3280 16666
intro 16667
dne 16668
mp 15808 3280 16669
intro 16670
gen 16671
mp 1989 3280 16672
intro 16673
dne 16674
intro 16675
gen 16676
gen 16677
mp 2020 15781 16678
intro 16679
= 51 357
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
imp 355 16685
imp 16686 89
= 51 376
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
imp 374 16692
imp 16693 89
= 51 1795
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
imp 1794 16699
imp 16700 89
imp 16694 16701
imp 368 16702
all 16703
all 16704
imp 16687 89
imp 16705 16706
imp 16707 89
imp 16708 89
imp 16687 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
spec 1974 51 3280
* 51 51
s 16716
= 349 16717
imp 16718 89
all 16719
imp 16720 89
* 1 16717
+ 16722 51
= 51 16723
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
imp 16721 16728
imp 16729 89
* 183 51
s 16731
= 7 16732
imp 16733 89
all 16734
imp 16735 89
* 1 16732
+ 16737 5
= 51 16738
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
imp 16736 16743
imp 16744 89
* 388 51
s 16746
= 1790 16747
imp 16748 89
all 16749
imp 16750 89
* 1 16747
+ 16752 1788
= 51 16753
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
imp 16751 16758
imp 16759 89
imp 16745 16760
imp 368 16761
all 16762
all 16763
imp 16730 89
imp 16764 16765
imp 16766 89
imp 16767 89
imp 16730 16768
imp 16769 89
spec 16712 51 3280
+ 348 0
= 16772 16717
spec 16719 0 3280
= 16772 1
+ 51 51
= 1 16717
= 16717 1
= 1 16776
= 16776 1
+ 51 0
s 16781
= 16782 208
add0 51
law 16784
refl 16782
law 16786
subst 16783 16781 51 16785 16787
addS 51 0
law 16789
subst 16780 16782 348 16788 16790
refl 16776
law 16792
subst 16779 16776 348 16791 16793
= 16717 208
spec 56 51 3280
refl 16717
law 16797
subst 16795 16716 51 16796 16798
subst 16778 348 16776 16794 16799
subst 16777 16717 16776 16800 16798
+ 16776 0
add0 16776
law 16803
= 16772 5273
refl 16772
law 16806
subst 16805 348 16776 16794 16807
subst 16775 16802 16776 16804 16808
subst 16775 16776 16717 16801 16809
mp 16773 16774 16810
intro 16811
mp 16721 3280 16812
* 0 16717
+ 16814 51
= 51 16815
spec 16725 0 3280
= 1 16815
= 16815 1
+ 0 51
spec 3 51 3280
= 16815 14772
= 16814 1
* 0 16776
spec 49 16776 3280
= 16814 48
refl 16814
law 16827
subst 16826 16717 16776 16800 16828
subst 16823 16824 0 16825 16829
refl 16815
law 16831
subst 16822 16814 0 16830 16832
subst 16819 16820 51 16821 16833
subst 16818 16815 51 16834 16832
mp 16816 16817 16835
intro 16836
mp 16727 16813 16837
intro 16838
mp 16730 3280 16839
= 184 17
imp 16841 89
all 16842
imp 16843 89
spec 196 5 3280
= 2 17
imp 16846 89
all 16847
imp 16848 89
= 806 0
imp 16850 89
all 16851
imp 16852 89
imp 112 6907
imp 16853 16854
= 703 17
imp 16856 89
all 16857
imp 16858 89
imp 123 12110
imp 16859 16860
all 16861
spec 140 6 3280
spec 16862 0 16863
spec 16855 5 16864
mp 368 16865 3280
spec 112 5 3280
mp 16849 16866 16867
mp 16844 16845 16868
intro 16869
dne 16870
intro 16871
intro 16872
gen 16873
gen 16874
mp 16764 3280 16875
mp 16730 16876 16839
intro 16877
mp 16767 16840 16878
intro 16879
mp 16770 16771 16880
intro 16881
mp 16714 16715 16882
intro 16883
mp 1976 16680 16884
intro 16885
imp 2898 3010
imp 16887 89
imp 16888 89
all 16889
imp 2833 14735
imp 16891 2847
imp 16892 89
imp 16893 5461
imp 7469 16894
imp 5169 1672
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 16900 7622
imp 16901 89
imp 16902 89
imp 1404 16903
imp 16904 89
imp 16905 89
imp 5155 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 2553 16911
imp 16912 5188
imp 16913 89
imp 7636 119
imp 16914 16915
all 16916
spec 1786 1 3280
spec 1785 142 16918
spec 16917 127 16919
spec 16895 17 16920
imp 7445 1899
imp 16922 89
imp 16923 89
all 16924
imp 16925 89
imp 16926 3151
imp 16927 89
imp 16928 89
imp 3342 16929
imp 16930 89
imp 16931 89
imp 7430 16932
imp 16933 89
imp 16934 89
all 16935
imp 16936 89
imp 2833 16937
imp 16938 7467
imp 16939 89
imp 2870 9971
imp 16941 89
imp 16942 89
imp 364 16943
imp 16944 89
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
imp 4555 3383
imp 16952 89
imp 16953 89
imp 364 16954
imp 16955 89
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
imp 16962 2351
imp 4580 16963
= 703 4659
imp 16965 89
all 16966
imp 16967 89
+ 4664 142
= 17 16969
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
imp 16968 16974
imp 16975 89
imp 16976 89
imp 4657 16977
imp 16978 89
imp 16979 89
imp 364 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
all 16986
imp 16987 89
imp 4684 119
imp 16988 16989
all 16990
spec 1873 384 3280
spec 16991 5 16992
spec 16964 1 16993
mp 16951 16994 3280
mp 2898 16995 3280
subst 16940 5 1 16996 3280
mp 2946 16921 16997
mp 3009 16998 3280
intro 16999
mp 3009 3280 3280
intro 17001
intro 17002
mp 16887 3280 17003
intro 17004
dne 17005
mp 3009 17000 17006
intro 17007
mp 16887 3280 8288
intro 17009
dne 17010
mp 2898 17008 17011
intro 17012
mp 16888 17013 3280
mp 5460 3280 17014
intro 17015
gen 17016
mp 16890 3280 17017
intro 17018
dne 17019
intro 17020
mp 1925 3280 3280
intro 17022
intro 17023
mp 1927 3280 17024
intro 17025
dne 17026
mp 1925 17021 17027
intro 17028
mp 1888 3280 3280
intro 17030
intro 17031
mp 1927 3280 17032
intro 17033
dne 17034
mp 1888 17029 17035
intro 17036
mp 1928 17037 3280
mp 37 3280 17038
intro 17039
gen 17040
mp 1930 3280 17041
intro 17042
dne 17043
intro 17044
intro 17045
gen 17046
gen 17047
gen 17048
gen 17049
mp 1965 16886 17050
intro 17051
= 703 8334
imp 17053 89
all 17054
imp 17055 89
+ 8339 142
= 17 17057
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
imp 17056 17062
imp 17063 89
imp 17064 89
imp 8332 17065
imp 17066 89
imp 17067 89
imp 364 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
imp 8359 119
imp 17076 17077
all 17078
all 17079
imp 1873 17080
all 17081
= 703 351
imp 17083 89
all 17084
imp 17085 89
+ 356 142
= 17 17087
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
imp 17086 17092
imp 17093 89
imp 17094 89
imp 1806 17095
imp 17096 89
imp 17097 89
imp 364 17098
imp 17099 89
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
all 17104
imp 17105 89
imp 1817 119
imp 17106 17107
all 17108
all 17109
ind 1873
spec 1818 5 3280
mp 17106 17112 3280
subst 2351 51 1 8320 17113
intro 17114
intro 17115
gen 17116
gen 17117
mp 17110 17111 17118
= 17 263
imp 17120 89
imp 2103 17121
imp 17122 89
imp 17123 89
all 17124
imp 15811 14983
imp 17126 89
imp 17127 89
imp 364 17128
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
= 5 712
imp 17137 89
imp 1888 17138
imp 17139 89
imp 17140 89
all 17141
imp 17142 89
imp 17136 17143
spec 1857 17 3280
spec 17144 5 17145
mp 17076 17146 3280
= 17 712
imp 17148 89
imp 1888 17149
imp 17150 89
imp 17151 89
all 17152
= 703 14969
imp 17154 89
all 17155
imp 17156 89
+ 14974 142
= 17 17158
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
imp 17157 17163
imp 17164 89
imp 17165 89
imp 15811 17166
imp 17167 89
imp 17168 89
imp 364 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
imp 15906 14929
imp 17178 89
imp 17179 89
imp 364 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
* 704 1
= 5 17189
imp 17190 89
imp 2898 17191
imp 17192 89
imp 17193 89
all 17194
imp 17195 89
imp 17188 17196
spec 1857 127 3280
spec 17197 5 17198
mp 17177 17199 3280
* 704 17
= 17201 1
mp 17148 3280 3280
intro 17203
intro 17204
mp 17150 3280 17205
intro 17206
dne 17207
subst 296 17 712 17208 12474
= 17201 17189
= 703 1351
imp 17211 89
all 17212
imp 17213 89
+ 1356 142
= 17 17215
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
imp 17214 17220
imp 17221 89
imp 17222 89
imp 1877 17223
imp 17224 89
imp 17225 89
imp 364 17226
imp 17227 89
imp 17228 89
all 17229
imp 17230 89
imp 17231 89
all 17232
imp 17233 89
= 4556 2873
imp 17235 89
all 17236
imp 17237 89
+ 2878 384
= 17 17239
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
imp 17238 17244
imp 17245 89
imp 17246 89
imp 2870 17247
imp 17248 89
imp 17249 89
imp 364 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
imp 2898 2351
imp 17258 17259
imp 16962 119
imp 8030 17261
all 17262
spec 17263 5 3280
spec 17260 1 17264
= 127 709
imp 17266 89
imp 17234 17267
mp 17234 3280 3280
intro 17269
intro 17270
mp 17268 3280 17271
intro 17272
dne 17273
mp 17234 17265 17274
mp 17150 3280 17032
intro 17276
dne 17277
mp 1888 17275 17278
refl 709
law 17280
subst 17210 5 1 17279 17281
subst 17202 712 17 17209 17282
mp 17266 3280 3280
intro 17284
intro 17285
mp 17268 3280 17286
intro 17287
dne 17288
subst 5461 709 17 17283 17289
mp 5460 3280 17290
intro 17291
gen 17292
mp 17153 17200 17293
intro 17294
dne 17295
mp 37 3280 17296
intro 17297
gen 17298
mp 17125 17147 17299
intro 17300
dne 17301
intro 17302
intro 17303
gen 17304
gen 17305
intro 17306
gen 17307
mp 17082 17119 17308
mp 1874 17052 17309
intro 17310
imp 17125 89
= 127 712
imp 17313 89
imp 1888 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
s 17201
= 7 17320
imp 17321 89
all 17322
imp 17323 89
* 1 17320
+ 17325 5
= 127 17326
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
imp 17324 17331
imp 17332 89
imp 17333 89
all 17334
imp 15974 89
all 17336
imp 17337 89
all 17338
spec 491 5 3280
spec 17339 1 17340
spec 489 127 17341
= 142 17189
imp 17343 89
imp 2898 17344
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
spec 17347 1 3280
= 142 357
imp 17351 89
all 17352
imp 17353 89
imp 17354 89
imp 355 17355
imp 17356 89
= 653 376
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
imp 374 17362
imp 17363 89
= 653 1795
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
imp 1794 17369
imp 17370 89
imp 17364 17371
imp 1234 17372
all 17373
all 17374
= 184 1239
imp 17376 89
all 17377
imp 17378 89
+ 1244 17
= 142 17380
imp 17381 89
all 17382
imp 17383 89
imp 17384 89
imp 17379 17385
imp 17386 89
imp 17387 89
imp 17375 17388
imp 17389 89
imp 17390 89
imp 17357 17391
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
spec 1886 17 3280
= 349 14750
imp 17398 89
all 17399
imp 17400 89
+ 16040 51
= 127 17402
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
imp 17401 17407
imp 17408 89
* 388 142
s 17410
= 1790 17411
imp 17412 89
all 17413
imp 17414 89
* 1 17411
+ 17416 1788
= 384 17417
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
imp 17415 17422
imp 17423 89
imp 888 17424
imp 1065 17425
all 17426
all 17427
imp 17428 17334
imp 17429 89
imp 17430 89
imp 17409 17431
imp 17432 89
spec 17394 5 3280
mp 17409 3280 3280
= 806 2871
imp 17436 89
all 17437
imp 17438 89
= 7 533
imp 17440 89
all 17441
imp 17442 89
* 1 533
+ 17444 5
= 653 17445
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
imp 17443 17450
imp 17451 89
* 16079 384
s 17453
= 16147 17454
imp 17455 89
all 17456
imp 17457 89
* 1 17454
+ 17459 12196
= 653 17460
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
imp 17458 17465
imp 17466 89
imp 17452 17467
imp 17439 17468
* 388 653
s 17470
= 1790 17471
imp 17472 89
all 17473
imp 17474 89
* 1 17471
+ 17476 1788
= 660 17477
imp 17478 89
all 17479
imp 17480 89
imp 17481 89
imp 17475 17482
imp 17483 89
imp 669 17484
imp 14909 17485
all 17486
spec 17487 5 3280
spec 17469 1 17488
= 2556 1349
imp 17490 89
all 17491
imp 17492 89
= 5083 5
imp 17494 89
all 17495
imp 17496 89
imp 17497 6907
imp 11963 17498
spec 16862 653 16863
spec 17499 930 17500
mp 1065 17501 3280
spec 117 653 3280
mp 17493 17502 17503
mp 8329 17489 17504
mp 888 17505 3280
intro 17506
intro 17507
gen 17508
gen 17509
mp 17428 3280 17510
mp 17333 17511 3280
intro 17512
mp 17430 17435 17513
intro 17514
mp 17433 17434 17515
intro 17516
mp 17396 17397 17517
intro 17518
mp 1888 3280 17519
+ 1086 1
* 5848 17
s 17522
= 17521 17523
imp 17524 89
all 17525
imp 17526 89
* 1 17523
+ 17528 1085
= 127 17529
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
imp 17527 17534
imp 17535 89
= 703 17523
imp 17537 89
all 17538
imp 17539 89
+ 17528 142
= 127 17541
imp 17542 89
all 17543
imp 17544 89
imp 17545 89
imp 17540 17546
imp 17547 89
* 5858 127
s 17549
= 4556 17550
imp 17551 89
all 17552
imp 17553 89
* 1 17550
+ 17555 384
= 142 17556
imp 17557 89
all 17558
imp 17559 89
imp 17560 89
imp 17554 17561
imp 17562 89
= 7 17550
imp 17564 89
all 17565
imp 17566 89
+ 17555 5
= 142 17568
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
imp 17567 17573
imp 17574 89
imp 17575 5461
imp 17563 17576
* 14913 142
s 17578
= 184 17579
imp 17580 89
all 17581
imp 17582 89
* 1 17579
+ 17584 17
= 384 17585
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
imp 17583 17590
imp 17591 89
= 7 17579
imp 17593 89
all 17594
imp 17595 89
+ 17584 5
= 384 17597
imp 17598 89
all 17599
imp 17600 89
imp 17601 89
imp 17596 17602
imp 17603 89
imp 17604 119
imp 17592 17605
all 17606
= 184 533
imp 17608 89
all 17609
imp 17610 89
+ 17444 17
= 653 17612
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
imp 17611 17617
imp 17618 89
imp 17452 119
imp 17619 17620
all 17621
all 17622
= 660 607
imp 17624 89
all 17625
imp 17626 89
imp 17627 89
imp 605 17628
imp 17629 89
= 660 758
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
imp 757 17635
imp 17636 89
imp 17637 119
imp 17630 17638
all 17639
all 17640
all 17641
spec 771 17 3280
spec 17642 5 17643
spec 17623 702 17644
spec 17607 127 17645
spec 17577 712 17646
mp 17548 17647 3280
* 930 127
s 17649
= 7 17650
imp 17651 89
all 17652
imp 17653 89
* 1 17650
+ 17655 5
= 142 17656
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
imp 17654 17661
imp 17662 89
+ 1239 1
= 17664 17550
imp 17665 89
all 17666
imp 17667 89
+ 17555 1238
= 142 17669
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
imp 17668 17674
imp 17675 89
imp 17663 17676
imp 5825 17677
imp 8329 17425
all 17679
spec 17680 142 3280
spec 17678 1 17681
mp 5820 17682 5846
mp 17333 17683 3280
mp 17536 17648 17684
mp 17313 17520 17685
intro 17686
mp 17316 17350 17687
intro 17688
mp 17349 3280 17689
intro 17690
gen 17691
mp 17335 17342 17692
intro 17693
dne 17694
intro 17695
mp 1049 3280 3280
intro 17697
intro 17698
mp 1823 3280 17699
intro 17700
dne 17701
mp 1049 17696 17702
intro 17703
mp 1822 3280 3280
intro 17705
intro 17706
mp 1823 3280 17707
intro 17708
dne 17709
mp 1822 17704 17710
intro 17711
mp 1824 3280 3280
intro 17713
intro 17714
mp 1826 3280 17715
intro 17716
dne 17717
mp 1824 17712 17718
intro 17719
mp 1826 3280 16657
intro 17721
dne 17722
mp 364 17720 17723
intro 17724
mp 1827 17725 3280
mp 17319 3280 17726
intro 17727
gen 17728
mp 1829 3280 17729
intro 17730
dne 17731
mp 17312 3280 17732
intro 17733
gen 17734
mp 1832 3280 17735
intro 17736
dne 17737
intro 17738
gen 17739
gen 17740
mp 1858 17311 17741
intro 17742
= 5 51
= 17 51
= 703 14750
imp 17746 89
all 17747
imp 17748 89
+ 16040 142
= 127 17750
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
imp 17749 17755
imp 17756 89
imp 16048 8426
imp 17757 17758
= 184 14822
imp 17760 89
all 17761
imp 17762 89
+ 16008 17
= 142 17764
imp 17765 89
all 17766
imp 17767 89
imp 17768 89
imp 17763 17769
imp 17770 89
= 7 14822
imp 17772 89
all 17773
imp 17774 89
+ 16008 5
= 142 17776
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
imp 17775 17781
imp 17782 89
imp 17783 119
imp 17771 17784
all 17785
= 653 607
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
imp 605 17791
imp 17792 89
= 653 758
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
imp 757 17798
imp 17799 89
imp 17800 119
imp 17793 17801
all 17802
all 17803
all 17804
spec 771 5 3280
spec 17805 1 17806
spec 769 0 17807
spec 17786 17 17808
spec 17759 51 17809
mp 1021 17810 3280
mp 364 17811 3280
intro 17812
mp 1021 3280 3280
intro 17814
intro 17815
mp 1807 3280 17816
intro 17817
dne 17818
mp 1021 17813 17819
intro 17820
mp 1806 3280 3280
intro 17822
intro 17823
mp 1807 3280 17824
intro 17825
dne 17826
mp 1806 17821 17827
intro 17828
mp 1808 3280 3280
intro 17830
intro 17831
mp 1810 3280 17832
intro 17833
dne 17834
mp 1808 17829 17835
intro 17836
mp 1810 3280 16657
intro 17838
dne 17839
mp 364 17837 17840
intro 17841
mp 1811 17842 3280
mp 17745 3280 17843
intro 17844
gen 17845
mp 1813 3280 17846
intro 17847
dne 17848
mp 17744 3280 17849
intro 17850
gen 17851
mp 1816 3280 17852
intro 17853
dne 17854
intro 17855
gen 17856
mp 1819 17743 17857
intro 17858
mp 1778 3280 3280
intro 17860
intro 17861
mp 1780 3280 17862
intro 17863
dne 17864
mp 1756 17865 3280
subst 5883 1 0 17866 6040
mp 1757 3280 3280
intro 17868
intro 17869
mp 1759 3280 17870
intro 17871
dne 17872
mp 1756 17873 3280
subst 2351 0 1 17867 17874
mp 119 3280 17875
intro 17876
imp 1376 2759
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
imp 2555 1341
imp 1301 17883
imp 17884 89
imp 17882 17885
imp 17886 89
imp 17887 89
imp 2562 17888
imp 17889 89
imp 17890 89
imp 1896 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
imp 1332 2759
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 17901 17885
imp 17902 89
imp 17903 89
imp 7211 17904
imp 17905 89
imp 17906 89
imp 1692 17907
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
imp 17912 2351
imp 17896 17913
imp 4439 295
imp 4964 7257
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 7238 1650
imp 1604 17921
imp 17922 89
imp 17920 17923
imp 17924 89
imp 17925 89
imp 17915 17926
imp 17927 89
imp 17928 89
imp 4950 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 1638 7257
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 17939 17923
imp 17940 89
imp 17941 89
imp 7255 17942
imp 17943 89
imp 17944 89
imp 1623 17945
imp 17946 89
imp 17947 89
all 17948
imp 17949 89
imp 17950 119
imp 17934 17951
all 17952
imp 2632 1672
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 1440 2642
imp 2542 17959
imp 17960 89
imp 17958 17961
imp 17962 89
imp 17963 89
imp 1404 17964
imp 17965 89
imp 17966 89
imp 2618 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 2793 1672
imp 17973 89
imp 17974 89
all 17975
imp 17976 89
imp 17977 17961
imp 17978 89
imp 17979 89
imp 1693 17980
imp 17981 89
imp 17982 89
imp 2779 17983
imp 17984 89
imp 17985 89
all 17986
imp 17987 89
imp 17988 119
imp 17972 17989
all 17990
all 17991
spec 1714 17 3280
spec 17992 127 17993
spec 17953 5 17994
spec 17914 1 17995
mp 1755 3280 3280
intro 17997
intro 17998
mp 1759 3280 17999
intro 18000
dne 18001
mp 1722 18002 3280
mp 1754 17996 18003
mp 1777 3280 3280
intro 18005
intro 18006
mp 1780 3280 18007
intro 18008
dne 18009
mp 1722 18010 3280
mp 1776 18004 18011
mp 119 3280 18012
intro 18013
mp 1756 17877 18014
intro 18015
dne 18016
intro 18017
intro 18018
gen 18019
gen 18020
gen 18021
gen 18022
mp 1787 17859 18023
intro 18024
imp 4964 1640
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
imp 18030 1653
imp 18031 89
imp 18032 89
imp 1724 18033
imp 18034 89
imp 18035 89
imp 4950 18036
imp 18037 89
imp 18038 89
all 18039
imp 1593 14996
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 13712 89
imp 1605 18046
imp 1604 18047
imp 18048 89
imp 18045 18049
imp 18050 89
imp 18051 89
imp 1562 18052
imp 18053 89
imp 18054 89
imp 1560 18055
imp 18056 89
imp 2593 2759
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
imp 18062 2767
imp 18063 89
imp 18064 89
imp 2562 18065
imp 18066 89
imp 18067 89
imp 2561 18068
imp 18069 89
= 142 127
imp 18070 18071
imp 7210 18072
imp 4439 2554
= 5263 660
imp 18075 89
imp 7542 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
= 3250 142
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
imp 7238 18086
imp 4369 18087
imp 18088 89
imp 18081 18089
imp 18090 89
imp 18091 89
imp 18074 18092
imp 18093 89
imp 18094 89
imp 7526 18095
imp 18096 89
imp 7273 11953
imp 18097 18098
all 18099
imp 3240 4439
imp 7657 9058
imp 18102 89
imp 18103 89
all 18104
imp 18105 89
imp 18106 9066
imp 18107 89
imp 18108 89
imp 18101 18109
imp 18110 89
imp 18111 89
imp 7641 18112
imp 18113 89
imp 14265 11974
imp 18114 18115
all 18116
all 18117
spec 14311 127 14340
spec 18118 5 18119
spec 18100 17 18120
spec 18073 1 18121
mp 18057 18122 3280
mp 18038 18123 3280
mp 5460 3280 18124
intro 18125
gen 18126
mp 18040 3280 18127
intro 18128
dne 18129
mp 37 3280 18130
intro 18131
gen 18132
mp 1690 3280 18133
intro 18134
dne 18135
intro 18136
intro 18137
gen 18138
gen 18139
gen 18140
gen 18141
mp 1715 18025 18142
intro 18143
imp 1559 89
= 8 384
imp 18146 89
all 18147
imp 18148 89
imp 18149 5461
imp 7000 18150
spec 229 127 3280
spec 18151 5 18152
imp 1593 2444
all 18154
imp 18155 1382
imp 1382 18155
imp 18157 89
imp 18156 18158
imp 1638 1639
all 18160
imp 2632 2758
all 18162
imp 5017 2826
all 18164
imp 18165 12154
imp 12154 18165
imp 18167 89
imp 18166 18168
imp 18169 89
imp 2642 18170
imp 18163 18171
imp 2555 18172
imp 2542 18173
imp 5396 7256
all 18175
imp 7542 2546
all 18177
= 1555 17
imp 18179 89
all 18180
imp 18181 89
imp 18178 18182
imp 18182 18178
imp 18184 89
imp 18183 18185
imp 18186 89
imp 5128 18187
imp 18176 18188
imp 7238 18189
imp 4369 18190
all 18191
imp 5898 1333
all 18193
imp 7657 638
all 18195
= 2556 17
imp 18197 89
all 18198
imp 18199 89
imp 18196 18200
imp 18200 18196
imp 18202 89
imp 18201 18203
imp 18204 89
imp 4627 18205
imp 18194 18206
imp 1287 18207
imp 3324 18208
all 18209
all 18210
imp 5945 1333
all 18212
imp 3487 638
all 18214
imp 18215 1382
imp 1382 18215
imp 18217 89
imp 18216 18218
imp 18219 89
imp 3409 18220
imp 18213 18221
imp 1287 18222
imp 3403 18223
all 18224
all 18225
all 18226
spec 1395 384 3280
spec 18227 127 18228
spec 18211 142 18229
spec 18192 5 18230
spec 18174 1 18231
= 2556 5
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
imp 18237 11947
spec 700 384 3280
spec 18238 51 18239
mp 18145 18240 3280
mp 1604 18232 18241
mp 1605 18242 3280
imp 2775 18163
imp 7273 18176
all 18245
imp 5898 1470
imp 18247 89
imp 18248 89
all 18249
imp 18250 89
imp 1287 4627
imp 3324 18252
imp 18253 89
imp 18251 18254
imp 18255 89
imp 18256 89
imp 1469 18257
imp 18258 89
imp 18259 89
imp 5884 18260
imp 18261 89
imp 18262 18194
all 18263
all 18264
spec 1501 384 3280
spec 18265 142 18266
spec 18246 5 18267
spec 18244 1 18268
mp 1661 18269 3280
mp 18161 18243 18270
imp 2775 2766
imp 7273 7264
all 18273
imp 18262 18253
all 18275
all 18276
spec 1506 384 3280
spec 18277 142 18278
spec 18274 5 18279
spec 18272 1 18280
mp 1661 18281 3280
mp 1604 18282 18241
mp 1605 18283 3280
mp 1650 18271 18284
mp 18156 3280 3280
intro 18286
intro 18287
mp 18159 18285 18288
intro 18289
dne 18290
imp 14249 18165
imp 5396 2546
all 18293
imp 7273 18294
all 18295
imp 5898 638
all 18297
imp 18262 18298
all 18299
all 18300
spec 1513 384 3280
spec 18301 142 18302
spec 18296 127 18303
spec 18292 17 18304
mp 1622 18305 3280
mp 18155 18291 18306
mp 1382 18153 18307
imp 1638 2444
all 18309
imp 18310 11168
imp 11168 18310
imp 18312 89
imp 18311 18313
imp 1593 1594
all 18315
imp 5017 2758
all 18317
imp 2632 2826
all 18319
imp 18320 12150
imp 12150 18320
imp 18322 89
imp 18321 18323
imp 18324 89
imp 2642 18325
imp 18318 18326
imp 2555 18327
imp 2542 18328
imp 5118 2546
all 18330
imp 18331 1382
imp 1382 18331
imp 18333 89
imp 18332 18334
imp 18335 89
imp 5128 18336
imp 18176 18337
imp 7238 18338
imp 4369 18339
all 18340
imp 4756 638
all 18342
imp 18343 6996
imp 6996 18343
imp 18345 89
imp 18344 18346
imp 18347 89
imp 4627 18348
imp 18194 18349
imp 1287 18350
imp 3324 18351
all 18352
all 18353
spec 18227 5 18228
spec 18354 142 18355
spec 18341 127 18356
spec 18329 17 18357
mp 1604 18358 18241
mp 1605 18359 3280
imp 14249 18318
spec 18246 127 18267
spec 18361 17 18362
mp 1622 18363 3280
mp 18316 18360 18364
imp 14249 2766
spec 18274 127 18279
spec 18366 17 18367
mp 1622 18368 3280
mp 1604 18369 18241
mp 1605 18370 3280
mp 1611 18365 18371
mp 18311 3280 3280
intro 18373
intro 18374
mp 18314 18372 18375
intro 18376
dne 18377
imp 2775 18320
spec 18296 5 18303
spec 18379 1 18380
mp 1661 18381 3280
mp 18310 18378 18382
mp 11168 18308 18383
mp 1662 3280 18384
intro 18385
imp 1638 1523
imp 18387 89
imp 18388 89
all 18389
imp 18390 89
imp 1533 1650
imp 1604 18392
imp 18393 89
imp 18391 18394
imp 18395 89
imp 18396 89
imp 1521 18397
imp 18398 89
imp 18399 89
imp 1623 18400
imp 18401 89
imp 1520 295
imp 2632 1523
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
imp 1533 2642
imp 2542 18409
imp 18410 89
imp 18408 18411
imp 18412 89
imp 18413 89
imp 18403 18414
imp 18415 89
imp 18416 89
imp 2618 18417
imp 18418 89
imp 18419 295
imp 5396 1523
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 1533 5128
imp 4369 18426
imp 18427 89
imp 18425 18428
imp 18429 89
imp 18430 89
imp 1521 18431
imp 18432 89
imp 18433 89
imp 5379 18434
imp 18435 89
imp 18436 320
all 18437
spec 1548 384 3280
spec 18438 5 18439
spec 18420 1 18440
imp 206 295
= 1432 5
imp 18443 89
imp 2632 18444
imp 18445 89
imp 18446 89
all 18447
imp 18448 89
imp 207 2606
imp 2542 18450
imp 18451 89
imp 18449 18452
imp 18453 89
imp 18454 89
imp 18442 18455
imp 18456 89
imp 18457 89
imp 2618 18458
imp 18459 89
subst 18460 142 0 3280 3280
mp 18402 18441 18461
subst 321 5 0 18462 4795
imp 1520 1403
imp 11044 89
imp 1593 18465
imp 18466 89
imp 18467 89
all 18468
imp 18469 89
imp 1533 1611
imp 1604 18471
imp 18472 89
imp 18470 18473
imp 18474 89
imp 18475 89
imp 18464 18476
imp 18477 89
imp 18478 89
imp 1560 18479
imp 18480 89
imp 1520 1561
imp 5017 1523
imp 18483 89
imp 18484 89
all 18485
imp 18486 89
imp 18487 18411
imp 18488 89
imp 18489 89
imp 18482 18490
imp 18491 89
imp 18492 89
imp 5003 18493
imp 18494 89
imp 18495 1561
spec 18438 127 18439
spec 18496 17 18497
imp 206 1561
= 5263 5
imp 18500 89
imp 5017 18501
imp 18502 89
imp 18503 89
all 18504
imp 18505 89
= 2601 142
imp 18507 89
all 18508
imp 18509 89
imp 18510 89
imp 207 18511
imp 2542 18512
imp 18513 89
imp 18506 18514
imp 18515 89
imp 18516 89
imp 18499 18517
imp 18518 89
imp 18519 89
imp 5003 18520
imp 18521 89
subst 18522 142 0 3280 3280
mp 18481 18498 18523
subst 5461 0 5 18463 18524
mp 1662 3280 18525
intro 18526
mp 1605 18386 18527
intro 18528
dne 18529
mp 1662 3280 18530
intro 18531
imp 2775 2618
imp 7273 5379
all 18534
imp 18262 5884
all 18536
all 18537
spec 1553 384 3280
spec 18538 142 18539
spec 18535 5 18540
spec 18533 1 18541
mp 1661 18542 3280
mp 1559 18543 3280
subst 321 5 0 18544 4795
imp 14249 5003
spec 18535 127 18540
spec 18546 17 18547
mp 1622 18548 3280
mp 1559 18549 3280
subst 5461 0 5 18545 18550
mp 1662 3280 18551
intro 18552
mp 18145 18532 18553
intro 18554
dne 18555
intro 18556
intro 18557
gen 18558
gen 18559
gen 18560
gen 18561
gen 18562
gen 18563
mp 1670 18144 18564
intro 18565
mp 1467 3280 3280
intro 18567
mp 1487 3280 3280
intro 18569
intro 18570
mp 1489 3280 18571
intro 18572
dne 18573
mp 1487 18568 18574
intro 18575
mp 1475 3280 3280
intro 18577
intro 18578
mp 1489 3280 18579
intro 18580
dne 18581
mp 1475 18576 18582
intro 18583
mp 1490 3280 3280
intro 18585
intro 18586
mp 1492 3280 18587
intro 18588
dne 18589
mp 1490 18584 18590
intro 18591
mp 1492 3280 15258
intro 18593
dne 18594
mp 1469 18592 18595
intro 18596
mp 1493 3280 3280
intro 18598
intro 18599
mp 1495 3280 18600
intro 18601
dne 18602
mp 1493 18597 18603
intro 18604
mp 1468 3280 3280
intro 18606
intro 18607
mp 1495 3280 18608
intro 18609
dne 18610
mp 1468 18605 18611
intro 18612
mp 1496 18613 3280
intro 18614
intro 18615
gen 18616
gen 18617
gen 18618
gen 18619
mp 1554 18566 18620
intro 18621
mp 1520 3280 7021
intro 18623
mp 1536 3280 3280
intro 18625
intro 18626
mp 1538 3280 18627
intro 18628
dne 18629
mp 1536 18624 18630
intro 18631
mp 1528 3280 3280
intro 18633
intro 18634
mp 1538 3280 18635
intro 18636
dne 18637
mp 1528 18632 18638
intro 18639
mp 1539 3280 3280
intro 18641
intro 18642
mp 1541 3280 18643
intro 18644
dne 18645
mp 1539 18640 18646
intro 18647
mp 1521 3280 3280
intro 18649
intro 18650
mp 1541 3280 18651
intro 18652
dne 18653
mp 1521 18648 18654
intro 18655
mp 1542 3280 3280
intro 18657
intro 18658
mp 1544 3280 18659
intro 18660
dne 18661
mp 1542 18656 18662
intro 18663
mp 1519 3280 3280
intro 18665
intro 18666
mp 1544 3280 18667
intro 18668
dne 18669
mp 1519 18664 18670
intro 18671
mp 1545 18672 3280
intro 18673
gen 18674
gen 18675
gen 18676
mp 1549 18622 18677
intro 18678
spec 636 5 3280
imp 1431 1433
imp 1622 18681
imp 5017 2595
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
imp 18687 2609
imp 18688 89
imp 18689 89
imp 4742 18690
imp 18691 89
imp 18692 89
imp 5003 18693
imp 18694 89
imp 1593 1639
imp 18695 18696
all 18697
imp 5169 9034
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
imp 18703 9047
imp 18704 89
imp 18705 89
imp 17915 18706
imp 18707 89
imp 18708 89
imp 5155 18709
imp 18710 89
imp 2793 2758
imp 18711 18712
all 18713
all 18714
imp 4617 1434
imp 18716 89
imp 18717 89
all 18718
imp 18719 89
= 4459 17
imp 18721 89
all 18722
imp 18723 89
imp 18724 89
imp 1440 18725
imp 3324 18726
imp 18727 89
imp 18720 18728
imp 18729 89
imp 18730 89
imp 1404 18731
imp 18732 89
imp 18733 89
imp 4587 18734
imp 18735 89
imp 5396 1333
imp 18736 18737
all 18738
all 18739
all 18740
spec 1462 142 3280
spec 18741 127 18742
spec 18715 17 18743
spec 18698 5 18744
spec 18682 1 18745
mp 1456 18746 3280
mp 1278 18747 3280
mp 1333 18680 18748
intro 18749
intro 18750
gen 18751
intro 18752
gen 18753
gen 18754
gen 18755
gen 18756
mp 1514 18679 18757
intro 18758
mp 1479 3280 3280
mp 1287 18760 3280
intro 18761
mp 1487 18762 18574
intro 18763
mp 1475 18764 18582
intro 18765
mp 1490 18766 18590
intro 18767
mp 1469 18768 18595
intro 18769
mp 1493 18770 18603
intro 18771
mp 1468 18772 18611
intro 18773
mp 1496 18774 3280
intro 18775
intro 18776
intro 18777
gen 18778
gen 18779
gen 18780
gen 18781
mp 1507 18759 18782
intro 18783
intro 18748
gen 18785
intro 18786
gen 18787
gen 18788
gen 18789
gen 18790
mp 1502 18784 18791
intro 18792
= 10107 142
imp 1407 1253
imp 18795 89
imp 18796 89
imp 364 18797
imp 18798 89
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
imp 1582 17223
imp 18806 89
imp 18807 89
imp 364 18808
imp 18809 89
imp 18810 89
all 18811
imp 18812 89
imp 18813 89
all 18814
imp 18815 89
imp 1593 119
imp 18816 18817
imp 5006 9971
imp 18819 89
imp 18820 89
imp 364 18821
imp 18822 89
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
all 18827
imp 18828 89
imp 5017 119
imp 18829 18830
all 18831
imp 5385 1136
imp 18833 89
imp 18834 89
imp 364 18835
imp 18836 89
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
all 18841
imp 18842 89
imp 5396 119
imp 18843 18844
all 18845
all 18846
spec 1152 384 3280
spec 18847 127 18848
spec 18832 1 18849
spec 18818 5 18850
mp 1431 18851 3280
mp 18805 18852 3280
subst 1594 1 5 18853 3280
intro 18854
mp 1433 3280 3280
intro 18856
intro 18857
mp 1435 3280 18858
intro 18859
dne 18860
mp 1433 18855 18861
intro 18862
mp 1431 3280 3280
intro 18864
intro 18865
mp 1435 3280 18866
intro 18867
dne 18868
mp 1431 18863 18869
intro 18870
mp 1436 18871 3280
mp 18794 3280 18872
intro 18873
gen 18874
mp 1438 3280 18875
intro 18876
dne 18877
intro 18878
mp 1447 3280 3280
intro 18880
intro 18881
mp 1449 3280 18882
intro 18883
dne 18884
mp 1447 18879 18885
intro 18886
mp 1439 3280 3280
intro 18888
intro 18889
mp 1449 3280 18890
intro 18891
dne 18892
mp 1439 18887 18893
intro 18894
mp 1450 3280 3280
intro 18896
intro 18897
mp 1452 3280 18898
intro 18899
dne 18900
mp 1450 18895 18901
intro 18902
mp 1404 3280 3280
intro 18904
intro 18905
mp 1452 3280 18906
intro 18907
dne 18908
mp 1404 18903 18909
intro 18910
mp 1453 3280 3280
intro 18912
intro 18913
mp 1455 3280 18914
intro 18915
dne 18916
mp 1453 18911 18917
intro 18918
mp 1402 3280 3280
intro 18920
intro 18921
mp 1455 3280 18922
intro 18923
dne 18924
mp 1402 18919 18925
intro 18926
mp 1456 18927 3280
intro 18928
intro 18929
gen 18930
gen 18931
gen 18932
gen 18933
gen 18934
mp 1463 18793 18935
intro 18936
imp 1332 89
all 18938
imp 824 1579
all 18940
all 18941
imp 18942 918
imp 18943 89
imp 18944 89
imp 364 18945
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
imp 18953 89
all 18954
imp 18955 89
spec 976 142 3280
spec 18956 5 18957
imp 2921 89
all 18959
imp 824 2579
all 18961
all 18962
imp 18963 918
imp 18964 89
imp 18965 89
imp 364 18966
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
all 18972
imp 18973 89
imp 18974 89
all 18975
imp 18976 89
spec 976 384 3280
spec 18977 142 18978
= 13126 384
imp 18980 89
all 18981
imp 18982 89
= 13126 2464
imp 18984 89
all 18985
imp 18986 89
* 13291 1
= 18988 163
imp 18989 89
all 18990
imp 18991 89
imp 18992 5127
imp 1287 18993
* 161 1
= 18995 2242
imp 18996 89
all 18997
imp 18998 89
imp 18999 981
imp 1440 19000
all 19001
spec 1296 5 3280
spec 19002 653 19003
spec 18994 17 19004
subst 11043 10107 142 3280 11048
subst 12163 10107 0 11046 19006
mp 1561 3280 19007
intro 19008
mp 1905 19005 19009
= 18988 5
imp 19011 89
all 19012
imp 19013 89
subst 19014 142 10107 19006 3280
mp 18987 19010 19015
mp 7198 3280 19016
intro 19017
= 13126 5
imp 19019 89
all 19020
imp 19021 89
= 18988 17
imp 19023 89
all 19024
imp 19025 89
imp 981 19014
imp 19026 19027
* 13468 1
= 19029 17
imp 19030 89
all 19031
imp 19032 89
= 19029 5
imp 19034 89
all 19035
imp 19036 89
imp 981 19037
imp 19033 19038
all 19039
spec 989 991 3280
spec 19040 1 19041
spec 19028 142 19042
imp 14964 1579
all 19044
all 19045
s 13468
+ 19047 1
= 19048 14969
imp 19049 89
all 19050
imp 19051 89
+ 14974 13468
= 17 19053
imp 19054 89
all 19055
imp 19056 89
imp 19057 89
imp 19052 19058
imp 19059 89
imp 19060 89
imp 19046 19061
imp 19062 89
imp 19063 89
imp 364 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
imp 19069 89
all 19070
imp 19071 89
= 703 653
imp 19073 89
all 19074
imp 19075 89
imp 14909 2579
all 19077
all 19078
* 384 1302
s 19080
+ 19081 1
= 19082 14915
imp 19083 89
all 19084
imp 19085 89
+ 14920 19080
= 17 19087
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
imp 19086 19092
imp 19093 89
imp 19094 89
imp 19079 19095
imp 19096 89
imp 19097 89
imp 364 19098
imp 19099 89
imp 19100 89
all 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
imp 7445 19014
imp 19106 19107
imp 5816 19108
= 5821 831
imp 19110 89
all 19111
imp 19112 89
imp 2957 5104
all 19114
all 19115
= 703 2963
imp 19117 89
all 19118
imp 19119 89
+ 2968 142
= 17 19121
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
imp 19120 19126
imp 19127 89
imp 19128 89
imp 19116 19129
imp 19130 89
imp 19131 89
imp 364 19132
imp 19133 89
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
all 19138
imp 19139 89
imp 4654 5104
all 19141
all 19142
imp 19143 4673
imp 19144 89
imp 19145 89
imp 364 19146
imp 19147 89
imp 19148 89
all 19149
imp 19150 89
imp 19151 89
all 19152
imp 19153 89
imp 19154 981
imp 19140 19155
imp 19113 19156
all 19157
imp 7386 4603
all 19159
all 19160
= 703 7392
imp 19162 89
all 19163
imp 19164 89
+ 7397 142
= 17 19166
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
imp 19165 19171
imp 19172 89
imp 19173 89
imp 19161 19174
imp 19175 89
imp 19176 89
imp 364 19177
imp 19178 89
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
all 19183
imp 19184 89
imp 5898 981
imp 19185 19186
imp 15696 19187
all 19188
all 19189
imp 5650 1253
imp 19191 89
imp 19192 89
imp 364 19193
imp 19194 89
imp 19195 89
all 19196
imp 19197 89
imp 19198 89
all 19199
imp 19200 89
imp 5945 981
imp 19201 19202
imp 147 19203
all 19204
all 19205
all 19206
spec 1285 653 3280
spec 19207 258 19208
spec 19190 384 19209
spec 19158 991 19210
spec 19109 1 19211
= 1555 142
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
spec 18238 127 18239
mp 19217 19218 3280
mp 19076 19212 19219
imp 4953 1253
imp 19221 89
imp 19222 89
imp 364 19223
imp 19224 89
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
= 15061 14915
imp 19232 89
all 19233
imp 19234 89
+ 14920 15059
= 17 19236
imp 19237 89
all 19238
imp 19239 89
imp 19240 89
imp 19235 19241
imp 19242 89
imp 19243 89
imp 19079 19244
imp 19245 89
imp 19246 89
imp 364 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
imp 2593 19255
spec 15132 127 15133
spec 19256 5 19257
mp 19231 19258 3280
mp 19072 19220 19259
mp 2921 19260 3280
mp 19022 19043 19261
imp 7445 2444
spec 19263 1 3280
mp 2921 19264 3280
mp 521 19262 19265
mp 18983 19018 19266
intro 19267
imp 2593 1594
spec 19269 5 3280
mp 19231 19270 3280
mp 18794 19268 19271
mp 89 3280 19272
intro 19273
gen 19274
mp 18960 18979 19275
intro 19276
dne 19277
mp 89 3280 19278
intro 19279
gen 19280
mp 18939 18958 19281
intro 19282
dne 19283
intro 19284
dne 19285
intro 19286
mp 1383 3280 19287
imp 4964 89
all 19289
spec 18977 17 18978
imp 981 1484
imp 13774 19292
all 19293
spec 989 5 3280
spec 19294 1 19295
spec 987 142 19296
imp 2910 9971
imp 19298 89
imp 19299 89
imp 364 19300
imp 19301 89
imp 19302 89
all 19303
imp 19304 89
imp 19305 89
all 19306
imp 19307 89
= 2556 384
imp 19309 89
all 19310
imp 19311 89
imp 7434 4569
imp 19313 89
imp 19314 89
imp 364 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
imp 19320 89
all 19321
imp 19322 89
imp 2593 985
imp 19323 19324
imp 19312 19325
= 5083 653
imp 19327 89
all 19328
imp 19329 89
imp 19143 16977
imp 19331 89
imp 19332 89
imp 364 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
imp 7587 981
imp 19341 19342
imp 19330 19343
all 19344
= 4582 127
imp 19346 89
all 19347
imp 19348 89
= 184 3283
imp 19350 89
all 19351
imp 19352 89
imp 19353 4603
all 19354
all 19355
* 7382 5
s 19357
= 703 19358
imp 19359 89
all 19360
imp 19361 89
* 1 19358
+ 19363 142
= 17 19364
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 19362 19369
imp 19370 89
imp 19371 89
imp 19356 19372
imp 19373 89
imp 19374 89
imp 364 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 19383 19186
imp 19349 19384
all 19385
all 19386
spec 19207 384 19208
spec 19387 127 19388
spec 19345 5 19389
spec 19326 1 19390
mp 19216 19391 3280
mp 19308 19392 3280
mp 4964 19393 3280
mp 981 19297 19394
spec 519 17 3280
spec 19269 1 3280
mp 4964 19397 3280
mp 1433 19396 19398
intro 19399
mp 521 19395 19400
mp 12592 3280 19401
intro 19402
gen 19403
mp 19290 19291 19404
intro 19405
dne 19406
intro 19407
gen 19408
intro 19409
mp 1384 19288 19410
intro 19411
intro 19412
intro 19413
intro 19414
intro 19415
gen 19416
gen 19417
gen 19418
gen 19419
gen 19420
mp 1396 18937 19421
intro 19422
spec 430 1 3280
= 142 208
imp 19425 89
all 19426
spec 213 127 3280
mp 1440 19428 3280
= 163 17
* 163 208
= 19431 235
* 161 208
* 127 208
= 19433 19434
= 161 127
imp 19435 19436
* 1192 208
= 19438 236
= 1192 5
imp 19439 19440
all 19441
spec 244 163 3280
spec 19442 17 19443
spec 19437 1 19444
= 18995 302
* 161 384
= 19447 1
* 2657 17
= 19449 1
= 1336 12347
spec 66 142 3280
spec 19451 17 19452
subst 19450 161 2459 19453 3280
= 1 19449
* 10871 17
= 19456 1
* 142 2454
= 19458 1
* 10081 142
spec 10180 142 10181
= 19447 12347
refl 11099
law 19463
subst 19462 163 10081 15468 19464
= 1 19447
* 142 70
= 18995 19467
spec 10167 5 10168
spec 19468 142 19469
subst 19466 11099 11090 19470 19464
subst 19459 11099 19460 19465 19471
subst 19459 19460 10103 19461 19472
* 142 10937
= 19474 1480
spec 19451 5 19452
refl 11113
law 19477
subst 19475 2242 10147 19476 19478
* 10871 1
* 142 1336
= 19480 19481
spec 10167 142 10168
spec 19482 5 19483
subst 19457 11113 11090 19479 19484
subst 19457 11090 10103 19473 19485
= 19449 1432
spec 19451 127 19452
refl 11073
law 19489
subst 19487 2336 10102 19488 19490
subst 19450 11087 10103 19486 19491
subst 19455 11073 10103 19492 19490
subst 19448 19460 10103 19461 19465
subst 19448 10103 11073 19493 19494
subst 19448 11073 2459 19454 19495
subst 19446 142 208 3280 19496
mp 19432 19445 19497
mp 19430 3280 19498
intro 19499
gen 19500
mp 19427 19429 19501
intro 19502
dne 19503
mp 978 19424 19504
intro 19505
mp 432 3280 19506
intro 19507
gen 19508
mp 1291 3280 19509
intro 19510
dne 19511
intro 19512
intro 19513
gen 19514
gen 19515
gen 19516
mp 1297 19423 19517
intro 19518
spec 18977 1 18978
= 4556 1351
imp 19521 89
all 19522
imp 19523 89
+ 1356 384
= 17 19525
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
imp 19524 19530
imp 19531 89
imp 19532 89
imp 1582 19533
imp 19534 89
imp 19535 89
imp 364 19536
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
= 9927 1351
imp 19545 89
all 19546
imp 19547 89
+ 1356 9925
= 17 19549
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
imp 19548 19554
imp 19555 89
imp 19556 89
imp 1582 19557
imp 19558 89
imp 19559 89
imp 364 19560
imp 19561 89
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
s 15186
+ 19569 1
= 19570 2873
imp 19571 89
all 19572
imp 19573 89
+ 2878 15186
= 17 19575
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
imp 19574 19580
imp 19581 89
imp 19582 89
imp 5006 19583
imp 19584 89
imp 19585 89
imp 364 19586
imp 19587 89
imp 19588 89
all 19589
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
imp 5017 13728
imp 19594 19595
imp 7531 8019
imp 19597 89
imp 19598 89
imp 364 19599
imp 19600 89
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 7542 119
imp 19607 19608
all 19609
imp 5887 1136
imp 19611 89
imp 19612 89
imp 364 19613
imp 19614 89
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 5898 119
imp 19621 19622
all 19623
all 19624
spec 1152 653 3280
spec 19625 142 19626
spec 19610 302 19627
spec 19596 17 19628
imp 652 2579
all 19630
all 19631
= 19570 16146
imp 19633 89
all 19634
imp 19635 89
* 1 16146
+ 19637 15186
= 17 19638
imp 19639 89
all 19640
imp 19641 89
imp 19642 89
imp 19636 19643
imp 19644 89
imp 19645 89
imp 19632 19646
imp 19647 89
imp 19648 89
imp 364 19649
imp 19650 89
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
all 19655
imp 19656 89
+ 1563 660
= 184 19658
imp 19659 89
all 19660
imp 19661 89
imp 19662 2579
all 19663
all 19664
s 12929
+ 19666 1
+ 864 384
s 19668
* 19669 5
s 19670
= 19667 19671
imp 19672 89
all 19673
imp 19674 89
* 1 19671
+ 19676 12929
= 17 19677
imp 19678 89
all 19679
imp 19680 89
imp 19681 89
imp 19675 19682
imp 19683 89
imp 19684 89
imp 19665 19685
imp 19686 89
imp 19687 89
imp 364 19688
imp 19689 89
imp 19690 89
all 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
imp 2793 19696
imp 9921 5104
all 19698
all 19699
s 11985
+ 19701 1
= 19702 9931
imp 19703 89
all 19704
imp 19705 89
+ 9936 11985
= 17 19707
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
imp 19706 19712
imp 19713 89
imp 19714 89
imp 19700 19715
imp 19716 89
imp 19717 89
imp 364 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
imp 15100 19726
all 19727
= 5821 2873
imp 19729 89
all 19730
imp 19731 89
+ 2878 653
= 17 19733
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
imp 19732 19738
imp 19739 89
imp 19740 89
imp 2910 19741
imp 19742 89
imp 19743 89
imp 364 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
imp 19749 89
all 19750
imp 19751 89
imp 824 4603
all 19753
all 19754
imp 19755 918
imp 19756 89
imp 19757 89
imp 364 19758
imp 19759 89
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
all 19764
imp 19765 89
imp 10001 4603
all 19767
all 19768
imp 19769 10022
imp 19770 89
imp 19771 89
imp 364 19772
imp 19773 89
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
all 19778
imp 19779 89
imp 19766 19780
all 19781
all 19782
imp 7445 19783
imp 1188 3363
all 19785
all 19786
imp 19787 1212
imp 19788 89
imp 19789 89
imp 364 19790
imp 19791 89
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
all 19796
imp 19797 89
imp 9916 19798
all 19799
all 19800
imp 15100 19801
all 19802
spec 1229 653 3280
spec 19803 384 19804
spec 19784 127 19805
mp 19752 19806 3280
spec 19728 5 19807
spec 19697 1 19808
mp 18953 19809 3280
subst 19657 620 142 3280 19810
mp 19568 19629 19811
mp 19544 19812 3280
= 302 302
= 1480 2242
imp 19815 89
spec 19816 1 3280
mp 19814 19817 11000
intro 19818
subst 1340 302 17 19813 19819
mp 2268 3280 19820
intro 19821
gen 19822
mp 18955 19520 19823
intro 19824
dne 19825
mp 432 3280 19826
intro 19827
gen 19828
mp 146 3280 19829
intro 19830
dne 19831
intro 19832
intro 19833
intro 19834
gen 19835
gen 19836
gen 19837
gen 19838
gen 19839
mp 1286 19519 19840
intro 19841
imp 934 1169
all 19843
all 19844
imp 19845 1050
imp 19846 89
imp 19847 89
imp 364 19848
imp 19849 89
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
all 19854
imp 19855 89
+ 831 930
= 184 19857
imp 19858 89
all 19859
imp 19860 89
imp 19861 1169
all 19862
all 19863
+ 653 702
s 19865
* 19866 5
s 19867
= 1194 19868
imp 19869 89
all 19870
imp 19871 89
* 1 19868
+ 19873 1192
= 17 19874
imp 19875 89
all 19876
imp 19877 89
imp 19878 89
imp 19872 19879
imp 19880 89
imp 19881 89
imp 19864 19882
imp 19883 89
imp 19884 89
imp 364 19885
imp 19886 89
imp 19887 89
all 19888
imp 19889 89
imp 19890 89
all 19891
imp 19892 89
imp 19856 19893
all 19894
imp 1225 19895
all 19896
+ 660 0
= 184 19898
imp 19899 89
all 19900
imp 19901 89
imp 19902 1081
all 19903
all 19904
* 6782 5
s 19906
= 9847 19907
imp 19908 89
all 19909
imp 19910 89
* 1 19907
+ 19912 2336
= 17 19913
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
imp 19911 19918
imp 19919 89
imp 19920 89
imp 19905 19921
imp 19922 89
imp 19923 89
imp 364 19924
imp 19925 89
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
all 19930
imp 19931 89
imp 14642 19932
all 19933
ind 1225
+ 831 0
= 184 19936
imp 19937 89
all 19938
imp 19939 89
imp 19940 1169
all 19941
all 19942
+ 653 0
s 19944
* 19945 5
s 19946
= 806 19947
imp 19948 89
all 19949
imp 19950 89
* 1 19947
+ 19952 127
= 17 19953
imp 19954 89
all 19955
imp 19956 89
imp 19957 89
imp 19951 19958
imp 19959 89
imp 19960 89
imp 19943 19961
imp 19962 89
imp 19963 89
imp 364 19964
imp 19965 89
imp 19966 89
all 19967
imp 19968 89
imp 19969 89
all 19970
imp 19971 89
= 1 69
imp 7137 1034
spec 1036 127 3280
spec 19974 1 19975
mp 14642 19976 3280
subst 5883 1 51 19977 6040
spec 53 5 3280
subst 11206 51 1 19978 19979
refl 59
law 19981
subst 19973 59 5 19980 19982
imp 652 1169
all 19984
all 19985
= 4556 16146
imp 19987 89
all 19988
imp 19989 89
+ 19637 384
= 17 19991
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
imp 19990 19996
imp 19997 89
imp 19998 89
imp 19986 19999
imp 20000 89
imp 20001 89
imp 364 20002
imp 20003 89
imp 20004 89
all 20005
imp 20006 89
imp 20007 89
all 20008
imp 20009 89
+ 17 0
= 1 11661
refl 20011
law 20013
subst 20012 20011 17 6043 20014
subst 20010 17 20011 20015 3280
subst 19972 5 59 19983 20016
intro 20017
gen 20018
mp 19934 19935 20019
= 5 12347
imp 20021 89
imp 1332 20022
imp 20023 89
imp 20024 89
all 20025
imp 8329 1318
all 20027
all 20028
imp 20029 8348
imp 20030 89
imp 20031 89
imp 364 20032
imp 20033 89
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
all 20038
imp 20039 89
= 5 12963
imp 20041 89
imp 4964 20042
imp 20043 89
imp 20044 89
all 20045
imp 20046 89
imp 20040 20047
imp 934 1579
all 20049
all 20050
imp 20051 1050
imp 20052 89
imp 20053 89
imp 364 20054
imp 20055 89
imp 20056 89
all 20057
imp 20058 89
imp 20059 89
all 20060
imp 20061 89
= 5 6729
imp 20063 89
imp 2793 20064
imp 20065 89
imp 20066 89
all 20067
imp 20068 89
imp 20062 20069
all 20070
spec 1122 142 3280
spec 20071 5 20072
spec 20048 1 20073
mp 19856 20074 3280
+ 864 1349
= 184 20076
imp 20077 89
all 20078
imp 20079 89
imp 20080 1318
all 20081
all 20082
+ 660 704
s 20084
* 20085 5
s 20086
= 15412 20087
imp 20088 89
all 20089
imp 20090 89
* 1 20087
+ 20092 15410
= 17 20093
imp 20094 89
all 20095
imp 20096 89
imp 20097 89
imp 20091 20098
imp 20099 89
imp 20100 89
imp 20083 20101
imp 20102 89
imp 20103 89
imp 364 20104
imp 20105 89
imp 20106 89
all 20107
imp 20108 89
imp 20109 89
all 20110
imp 20111 89
+ 1302 2871
= 184 20113
imp 20114 89
all 20115
imp 20116 89
imp 20117 1579
all 20118
all 20119
s 19857
* 20121 5
s 20122
= 806 20123
imp 20124 89
all 20125
imp 20126 89
* 1 20123
+ 20128 127
= 17 20129
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
imp 20127 20134
imp 20135 89
imp 20136 89
imp 20120 20137
imp 20138 89
imp 20139 89
imp 364 20140
imp 20141 89
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
all 20146
imp 20147 89
* 302 384
* 2242 653
= 20150 1
* 127 12347
* 142 991
= 20153 1480
subst 321 5 12347 3280 4795
refl 20152
law 20156
subst 20154 12347 5 20155 20157
* 1 938
= 1 20153
= 20153 1
* 1112 384
spec 10150 384 10151
= 20150 12963
refl 20149
law 20165
subst 20164 302 1112 10156 20166
= 1 20150
spec 10163 384 10169
subst 20168 20149 20152 20169 20166
subst 20161 20149 20162 20167 20170
subst 20161 20162 20159 20163 20171
subst 20160 20152 20159 20172 20157
subst 20151 20162 20159 20163 20167
subst 20151 20159 20152 20173 20174
subst 20151 20152 163 20158 20175
imp 652 1579
all 20177
all 20178
* 15186 864
s 20180
+ 20181 1
= 20182 16146
imp 20183 89
all 20184
imp 20185 89
+ 19637 20180
= 17 20187
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
imp 20186 20192
imp 20193 89
imp 20194 89
imp 20179 20195
imp 20196 89
imp 20197 89
imp 364 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
s 148
+ 142 183
s 7424
= 20209 1
+ 51 7423
+ 384 258
= 1 20212
= 20212 1
+ 51 17
+ 142 20215
+ 384 15603
= 20217 1
+ 51 148
+ 51 7424
= 20220 246
refl 20219
law 20222
subst 20221 148 7423 7426 20223
spec 6672 17 6678
subst 20218 20219 20211 20224 20225
= 20212 1397
= 258 1
+ 17 51
spec 13350 51 13351
= 1 15637
= 15637 1
s 20011
= 15641 208
refl 20233
law 20235
subst 20234 20011 17 6043 20236
addS 17 0
law 20238
subst 20232 20233 183 20237 20239
refl 20229
law 20241
subst 20231 20229 183 20240 20242
subst 20228 20229 20215 20230 20243
refl 20208
law 20245
subst 20227 183 20215 20244 20246
subst 20214 20216 20211 20226 20247
subst 20213 20208 20211 20248 20246
+ 7423 51
+ 127 384
+ 20251 51
= 20252 1
+ 17 6743
+ 127 246
+ 51 128
= 20255 20256
+ 142 8
+ 5 143
= 20258 20259
all 20260
spec 34 17 3280
spec 20261 51 20262
spec 20257 142 20263
+ 17 6772
+ 127 6776
= 20266 128
refl 20265
law 20268
subst 20267 6772 6743 6775 20269
+ 20251 1
+ 127 1397
= 20271 20272
= 13821 20258
all 20274
spec 23 17 3280
spec 20275 142 20276
spec 20273 51 20277
subst 20253 20265 20254 20270 20278
subst 20253 20254 20211 20264 20279
s 7423
= 1 20252
+ 7423 0
s 20283
+ 20251 0
s 20285
= 20286 208
add0 7423
law 20288
refl 20284
law 20290
subst 20287 20283 7423 20289 20291
addS 7423 0
law 20293
subst 20253 20284 20281 20292 20294
refl 20250
law 20296
subst 20282 20250 20281 20295 20297
= 20209 208
refl 20207
law 20300
subst 20299 148 7423 7426 20301
subst 20210 20281 20250 20298 20302
subst 20210 20250 20211 20280 20303
subst 20210 20211 20208 20249 20304
+ 864 660
= 184 20306
imp 20307 89
all 20308
imp 20309 89
imp 20310 1318
all 20311
all 20312
+ 660 384
s 20314
* 20315 5
s 20316
= 9927 20317
imp 20318 89
all 20319
imp 20320 89
* 1 20317
+ 20322 9925
= 17 20323
imp 20324 89
all 20325
imp 20326 89
imp 20327 89
imp 20321 20328
imp 20329 89
imp 20330 89
imp 20313 20331
imp 20332 89
imp 20333 89
imp 364 20334
imp 20335 89
imp 20336 89
all 20337
imp 20338 89
imp 20339 89
all 20340
imp 20341 89
+ 1302 831
= 184 20343
imp 20344 89
all 20345
imp 20346 89
imp 20347 1579
all 20348
all 20349
s 1184
* 20351 5
s 20352
= 806 20353
imp 20354 89
all 20355
imp 20356 89
* 1 20353
+ 20358 127
= 17 20359
imp 20360 89
all 20361
imp 20362 89
imp 20363 89
imp 20357 20364
imp 20365 89
imp 20366 89
imp 20350 20367
imp 20368 89
imp 20369 89
imp 364 20370
imp 20371 89
imp 20372 89
all 20373
imp 20374 89
imp 20375 89
all 20376
imp 20377 89
s 20343
= 184 20379
imp 20380 89
all 20381
imp 20382 89
imp 20383 1579
all 20384
all 20385
s 20351
* 20387 5
s 20388
= 15028 20389
imp 20390 89
all 20391
imp 20392 89
* 1 20389
+ 20394 13430
= 17 20395
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
imp 20393 20400
imp 20401 89
imp 20402 89
imp 20386 20403
imp 20404 89
imp 20405 89
imp 364 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
imp 20411 89
all 20412
imp 20413 89
imp 20378 20414
imp 934 2579
all 20416
all 20417
= 15061 943
imp 20419 89
all 20420
imp 20421 89
+ 948 15059
= 17 20423
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
imp 20422 20428
imp 20429 89
imp 20430 89
imp 20418 20431
imp 20432 89
imp 20433 89
imp 364 20434
imp 20435 89
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 18974 20442
all 20443
spec 971 384 3280
spec 20444 148 20445
spec 20415 302 20446
= 19667 20353
imp 20448 89
all 20449
imp 20450 89
+ 20358 12929
= 17 20452
imp 20453 89
all 20454
imp 20455 89
imp 20456 89
imp 20451 20457
imp 20458 89
imp 20459 89
imp 20350 20460
imp 20461 89
imp 20462 89
imp 364 20463
imp 20464 89
imp 20465 89
all 20466
imp 20467 89
imp 20468 89
all 20469
imp 20470 89
imp 4964 20471
spec 20472 1 3280
mp 1332 20473 3280
mp 20342 20447 20474
subst 20206 20207 20208 20305 20475
subst 20148 20149 163 20176 20476
intro 20477
mp 20021 3280 3280
intro 20479
intro 20480
mp 20023 3280 20481
intro 20482
dne 20483
mp 20021 20478 20484
intro 20485
mp 1332 3280 3280
intro 20487
intro 20488
mp 20023 3280 20489
intro 20490
dne 20491
mp 1332 20486 20492
intro 20493
mp 20024 20494 3280
mp 20112 3280 20495
intro 20496
gen 20497
mp 20026 20075 20498
intro 20499
dne 20500
intro 20501
gen 20502
intro 20503
gen 20504
mp 19897 20020 20505
intro 20506
gen 20507
gen 20508
gen 20509
mp 1230 19842 20510
intro 20511
imp 8329 1081
all 20513
all 20514
imp 20515 17065
imp 20516 89
imp 20517 89
imp 364 20518
imp 20519 89
imp 20520 89
all 20521
imp 20522 89
imp 20523 89
all 20524
imp 20525 89
imp 20515 8348
imp 20527 89
imp 20528 89
imp 364 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
all 20535
imp 20536 89
imp 20537 119
imp 20526 20538
all 20539
all 20540
imp 1151 20541
all 20542
imp 14435 17095
imp 20544 89
imp 20545 89
imp 364 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
imp 20551 89
all 20552
imp 20553 89
imp 14446 119
imp 20554 20555
all 20556
all 20557
ind 1151
imp 14642 1034
spec 1036 17 3280
spec 20560 1 20561
mp 14446 20562 3280
subst 5883 1 51 20563 6040
spec 20560 5 20561
mp 20554 20565 3280
subst 2351 51 1 20564 20566
intro 20567
intro 20568
gen 20569
gen 20570
mp 20558 20559 20571
= 17 5263
imp 20573 89
imp 1735 20574
imp 20575 89
imp 20576 89
all 20577
imp 14964 1169
all 20579
all 20580
imp 20581 14983
imp 20582 89
imp 20583 89
imp 364 20584
imp 20585 89
imp 20586 89
all 20587
imp 20588 89
imp 20589 89
all 20590
imp 20591 89
imp 1376 20022
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
imp 20592 20597
imp 934 1318
all 20599
all 20600
imp 20601 1050
imp 20602 89
imp 20603 89
imp 364 20604
imp 20605 89
imp 20606 89
all 20607
imp 20608 89
imp 20609 89
all 20610
imp 20611 89
imp 1638 20042
imp 20613 89
imp 20614 89
all 20615
imp 20616 89
imp 20612 20617
all 20618
spec 1122 127 3280
spec 20619 17 20620
spec 20598 5 20621
mp 20526 20622 3280
= 17 12347
imp 20624 89
imp 1376 20625
imp 20626 89
imp 20627 89
all 20628
imp 20581 17166
imp 20630 89
imp 20631 89
imp 364 20632
imp 20633 89
imp 20634 89
all 20635
imp 20636 89
imp 20637 89
all 20638
imp 20639 89
imp 14909 1318
all 20641
all 20642
imp 20643 14929
imp 20644 89
imp 20645 89
imp 364 20646
imp 20647 89
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
all 20652
imp 20653 89
imp 2921 20042
imp 20655 89
imp 20656 89
all 20657
imp 20658 89
imp 20654 20659
spec 20071 127 20072
spec 20660 5 20661
mp 20640 20662 3280
= 12940 1
mp 20624 3280 3280
intro 20665
intro 20666
mp 20626 3280 20667
intro 20668
dne 20669
subst 296 17 12347 20670 12474
= 12940 12963
imp 1348 17223
imp 20673 89
imp 20674 89
imp 364 20675
imp 20676 89
imp 20677 89
all 20678
imp 20679 89
imp 20680 89
all 20681
imp 20682 89
imp 2910 17247
imp 20684 89
imp 20685 89
imp 364 20686
imp 20687 89
imp 20688 89
all 20689
imp 20690 89
imp 20691 89
all 20692
imp 20693 89
imp 2921 2351
imp 20694 20695
imp 7434 8019
imp 20697 89
imp 20698 89
imp 364 20699
imp 20700 89
imp 20701 89
all 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
imp 7445 119
imp 20707 20708
all 20709
spec 20710 5 3280
spec 20696 1 20711
= 127 385
imp 20713 89
imp 20683 20714
mp 20683 3280 3280
intro 20716
intro 20717
mp 20715 3280 20718
intro 20719
dne 20720
mp 20683 20712 20721
mp 1376 3280 3280
intro 20723
intro 20724
mp 20626 3280 20725
intro 20726
dne 20727
mp 1376 20722 20728
refl 385
law 20730
subst 20672 5 1 20729 20731
subst 20664 12347 17 20671 20732
mp 20713 3280 3280
intro 20734
intro 20735
mp 20715 3280 20736
intro 20737
dne 20738
subst 5461 385 17 20733 20739
mp 5460 3280 20740
intro 20741
gen 20742
mp 20629 20663 20743
intro 20744
dne 20745
mp 37 3280 20746
intro 20747
gen 20748
mp 20578 20623 20749
intro 20750
dne 20751
intro 20752
intro 20753
gen 20754
gen 20755
intro 20756
gen 20757
mp 20543 20572 20758
gen 20759
mp 1153 20512 20760
intro 20761
imp 20578 89
= 127 12347
imp 20764 89
imp 1376 20765
imp 20766 89
imp 20767 89
all 20768
imp 20769 89
= 142 12963
imp 20771 89
imp 2921 20772
imp 20773 89
imp 20774 89
all 20775
imp 20776 89
spec 20775 1 3280
= 653 1161
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
imp 1160 20783
imp 20784 89
imp 17364 20785
imp 1234 20786
all 20787
all 20788
imp 20789 17388
imp 20790 89
imp 20791 89
imp 17357 20792
imp 20793 89
imp 20794 89
all 20795
imp 20796 89
spec 1374 17 3280
= 1068 17411
imp 20799 89
all 20800
imp 20801 89
+ 17416 1066
= 384 20803
imp 20804 89
all 20805
imp 20806 89
imp 20807 89
imp 20802 20808
imp 20809 89
imp 888 20810
imp 1065 20811
all 20812
all 20813
imp 20814 17334
imp 20815 89
imp 20816 89
imp 17409 20817
imp 20818 89
spec 20795 5 3280
= 1156 17454
imp 20821 89
all 20822
imp 20823 89
+ 17459 1154
= 653 20825
imp 20826 89
all 20827
imp 20828 89
imp 20829 89
imp 20824 20830
imp 20831 89
imp 17452 20832
imp 17439 20833
= 1305 17471
imp 20835 89
all 20836
imp 20837 89
+ 17476 1303
= 660 20839
imp 20840 89
all 20841
imp 20842 89
imp 20843 89
imp 20838 20844
imp 20845 89
imp 669 20846
imp 14909 20847
all 20848
spec 20849 5 3280
spec 20834 1 20850
mp 8329 20851 17504
mp 888 20852 3280
intro 20853
intro 20854
gen 20855
gen 20856
mp 20814 3280 20857
mp 17333 20858 3280
intro 20859
mp 20816 17435 20860
intro 20861
mp 20819 20820 20862
intro 20863
mp 20797 20798 20864
intro 20865
mp 1376 3280 20866
= 993 17523
imp 20868 89
all 20869
imp 20870 89
+ 17528 991
= 127 20872
imp 20873 89
all 20874
imp 20875 89
imp 20876 89
imp 20871 20877
imp 20878 89
spec 17577 12347 17646
mp 17548 20880 3280
= 901 17550
imp 20882 89
all 20883
imp 20884 89
+ 17555 899
= 142 20886
imp 20887 89
all 20888
imp 20889 89
imp 20890 89
imp 20885 20891
imp 20892 89
imp 17663 20893
imp 5825 20894
imp 8329 20811
all 20896
spec 20897 142 3280
spec 20895 1 20898
mp 5820 20899 5846
mp 17333 20900 3280
mp 20879 20881 20901
mp 20764 20867 20902
intro 20903
mp 20767 20778 20904
intro 20905
mp 20777 3280 20906
intro 20907
gen 20908
mp 17335 17342 20909
intro 20910
dne 20911
intro 20912
mp 1051 3280 17699
intro 20914
dne 20915
mp 1049 20913 20916
intro 20917
mp 937 3280 3280
intro 20919
intro 20920
mp 1051 3280 20921
intro 20922
dne 20923
mp 937 20918 20924
intro 20925
mp 1052 3280 3280
intro 20927
intro 20928
mp 1054 3280 20929
intro 20930
dne 20931
mp 1052 20926 20932
intro 20933
mp 1054 3280 16657
intro 20935
dne 20936
mp 364 20934 20937
intro 20938
mp 1055 20939 3280
mp 20770 3280 20940
intro 20941
gen 20942
mp 1057 3280 20943
intro 20944
dne 20945
mp 20763 3280 20946
intro 20947
gen 20948
mp 1060 3280 20949
intro 20950
dne 20951
intro 20952
gen 20953
gen 20954
gen 20955
mp 1123 20762 20956
intro 20957
mp 1023 3280 17816
intro 20959
dne 20960
mp 1021 17813 20961
intro 20962
mp 1009 3280 3280
intro 20964
intro 20965
mp 1023 3280 20966
intro 20967
dne 20968
mp 1009 20963 20969
intro 20970
mp 1024 3280 3280
intro 20972
intro 20973
mp 1026 3280 20974
intro 20975
dne 20976
mp 1024 20971 20977
intro 20978
mp 1026 3280 16657
intro 20980
dne 20981
mp 364 20979 20982
intro 20983
mp 1027 20984 3280
mp 17745 3280 20985
intro 20986
gen 20987
mp 1029 3280 20988
intro 20989
dne 20990
mp 17744 3280 20991
intro 20992
gen 20993
mp 1032 3280 20994
intro 20995
dne 20996
intro 20997
gen 20998
gen 20999
mp 1037 20958 21000
intro 21001
= 10162 17
spec 13798 59 3280
* 384 69
= 21005 1
* 10937 5
= 21007 1
= 21007 64
refl 10161
law 21010
subst 21009 2242 127 3280 21011
subst 21008 302 17 3280 21012
= 1 21007
* 384 70
= 10938 21015
* 10946 1
* 653 59
= 21017 21018
all 21019
spec 86 142 3280
spec 21020 5 21021
spec 21016 1 21022
subst 21014 10161 10162 21023 21011
subst 21006 10161 17 21013 21024
mp 21003 21004 21025
intro 21026
mp 13800 3280 21027
intro 21028
gen 21029
mp 431 3280 21030
intro 21031
dne 21032
mp 13774 3280 21033
intro 21034
gen 21035
mp 431 3280 21036
intro 21037
dne 21038
intro 21039
intro 21040
gen 21041
gen 21042
gen 21043
mp 990 21002 21044
intro 21045
imp 1061 89
all 21047
imp 21048 89
imp 975 21049
all 21050
imp 1033 89
all 21052
imp 21053 89
ind 975
spec 21052 51 3280
spec 419 1 3280
mp 419 21056 21057
intro 21058
mp 21054 21055 21059
imp 20537 89
all 21061
imp 21062 89
spec 21061 1432 3280
s 10784
+ 21065 1
= 21066 8334
imp 21067 89
all 21068
imp 21069 89
+ 8339 10784
= 17 21071
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
imp 21070 21076
imp 21077 89
imp 21078 89
imp 20515 21079
imp 21080 89
imp 21081 89
imp 364 21082
imp 21083 89
imp 21084 89
all 21085
imp 21086 89
imp 21087 89
all 21088
imp 21089 89
imp 1111 21090
s 13005
+ 21092 1
= 21093 943
imp 21094 89
all 21095
imp 21096 89
+ 948 13005
= 17 21098
imp 21099 89
all 21100
imp 21101 89
imp 21102 89
imp 21097 21103
imp 21104 89
imp 21105 89
imp 19845 21106
imp 21107 89
imp 21108 89
imp 364 21109
imp 21110 89
imp 21111 89
all 21112
imp 21113 89
imp 21114 89
all 21115
imp 21116 89
imp 1183 21117
all 21118
spec 971 17 3280
spec 21119 5 21120
spec 21091 1 21121
mp 929 21122 3280
mp 968 21064 21123
intro 21124
mp 21063 3280 21125
intro 21126
gen 21127
mp 974 3280 21128
intro 21129
dne 21130
intro 21131
gen 21132
mp 21051 21060 21133
gen 21134
mp 977 21046 21135
intro 21136
s 10798
+ 21138 1
= 21139 8334
imp 21140 89
all 21141
imp 21142 89
+ 8339 10798
= 17 21144
imp 21145 89
all 21146
imp 21147 89
imp 21148 89
imp 21143 21149
imp 21150 89
imp 21151 89
imp 20515 21152
imp 21153 89
imp 21154 89
imp 364 21155
imp 21156 89
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
all 21161
imp 21162 89
s 10896
+ 21164 1
= 21165 14969
imp 21166 89
all 21167
imp 21168 89
+ 14974 10896
= 17 21170
imp 21171 89
all 21172
imp 21173 89
imp 21174 89
imp 21169 21175
imp 21176 89
imp 21177 89
imp 20581 21178
imp 21179 89
imp 21180 89
imp 364 21181
imp 21182 89
imp 21183 89
all 21184
imp 21185 89
imp 21186 89
all 21187
imp 21188 89
imp 21177 15856
imp 21190 89
imp 21191 89
all 21192
imp 21193 89
imp 21194 89
all 21195
spec 15876 2459 15902
* 653 831
s 21198
+ 21199 1
= 21200 14915
imp 21201 89
all 21202
imp 21203 89
+ 14920 21198
= 17 21205
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
imp 21204 21210
imp 21211 89
imp 21212 89
imp 20643 21213
imp 21214 89
imp 21215 89
imp 364 21216
imp 21217 89
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
all 21222
imp 21223 89
imp 2957 1579
all 21225
all 21226
* 660 864
s 21228
+ 21229 1
= 21230 2963
imp 21231 89
all 21232
imp 21233 89
+ 2968 21228
= 17 21235
imp 21236 89
all 21237
imp 21238 89
imp 21239 89
imp 21234 21240
imp 21241 89
imp 21242 89
imp 21227 21243
imp 21244 89
imp 21245 89
imp 364 21246
imp 21247 89
imp 21248 89
all 21249
imp 21250 89
imp 21251 89
all 21252
imp 21253 89
= 384 1310
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
imp 1309 21259
imp 21260 89
imp 15974 21261
imp 14909 21262
all 21263
all 21264
= 127 21205
imp 21266 89
all 21267
imp 21268 89
imp 21269 89
imp 21204 21270
imp 21271 89
imp 21272 89
imp 21265 21273
imp 21274 89
imp 21275 89
imp 15967 21276
imp 21277 89
imp 21278 89
all 21279
imp 21280 89
spec 21252 5 3280
spec 21279 1 3280
= 1156 16060
imp 21284 89
all 21285
imp 21286 89
+ 16065 1154
= 653 21288
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
imp 21287 21293
imp 21294 89
spec 16116 13323 16120
mp 16078 21296 16129
= 1305 16086
imp 21298 89
all 21299
imp 21300 89
+ 16091 1303
= 660 21302
imp 21303 89
all 21304
imp 21305 89
imp 21306 89
imp 21301 21307
imp 21308 89
imp 16145 21309
imp 11984 21310
= 1566 16163
imp 21312 89
all 21313
imp 21314 89
+ 16168 1564
= 831 21316
imp 21317 89
all 21318
imp 21319 89
imp 21320 89
imp 21315 21321
imp 21322 89
imp 840 21323
imp 2867 21324
all 21325
spec 21326 5 3280
spec 21311 1 21327
mp 1234 21328 3280
mp 15851 21329 16341
mp 21295 21297 21330
intro 21331
mp 1234 21332 16356
mp 1168 3280 21333
intro 21334
* 17 1302
s 21336
+ 21337 1
= 21338 16364
imp 21339 89
all 21340
imp 21341 89
+ 16369 21336
= 384 21343
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
imp 21342 21348
imp 21349 89
= 1305 16381
imp 21351 89
all 21352
imp 21353 89
+ 16386 1303
= 384 21355
imp 21356 89
all 21357
imp 21358 89
imp 21359 89
imp 21354 21360
imp 21361 89
subst 21362 653 1 16579 3280
subst 21350 660 5 16378 21363
mp 1168 3280 21364
intro 21365
mp 16058 21335 21366
intro 21367
dne 21368
intro 21369
intro 21370
gen 21371
gen 21372
mp 20581 3280 21373
mp 21177 21374 3280
intro 21375
mp 21180 16056 21376
intro 21377
mp 21183 21283 21378
intro 21379
mp 21281 21282 21380
intro 21381
intro 21382
mp 21190 3280 16603
intro 21384
dne 21385
mp 15855 21383 21386
intro 21387
mp 21177 3280 3280
intro 21389
intro 21390
mp 21190 3280 21391
intro 21392
dne 21393
mp 21177 21388 21394
intro 21395
mp 21191 21396 3280
mp 21254 3280 21397
intro 21398
gen 21399
mp 21193 3280 21400
intro 21401
dne 21402
mp 21224 3280 21403
intro 21404
gen 21405
mp 21196 21197 21406
intro 21407
dne 21408
intro 21409
mp 919 3280 16633
intro 21411
dne 21412
mp 820 21410 21413
intro 21414
mp 917 3280 3280
intro 21416
intro 21417
mp 919 3280 21418
intro 21419
dne 21420
mp 917 21415 21421
intro 21422
mp 920 3280 3280
intro 21424
intro 21425
mp 922 3280 21426
intro 21427
dne 21428
mp 920 21423 21429
intro 21430
mp 922 3280 16657
intro 21432
dne 21433
mp 364 21431 21434
intro 21435
mp 923 21436 3280
mp 21189 3280 21437
intro 21438
gen 21439
mp 925 3280 21440
intro 21441
dne 21442
mp 21163 3280 21443
intro 21444
gen 21445
mp 928 3280 21446
intro 21447
dne 21448
intro 21449
gen 21450
gen 21451
gen 21452
mp 972 21137 21453
intro 21454
* 258 660
s 21456
= 7 21457
imp 21458 89
all 21459
imp 21460 89
* 1 21457
+ 21462 5
= 831 21463
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
imp 21461 21468
imp 21469 89
imp 21470 89
all 21471
imp 873 89
all 21473
imp 21474 89
= 1302 376
imp 21476 89
all 21477
imp 21478 89
imp 21479 89
imp 374 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
all 21485
spec 491 653 3280
spec 21486 384 21487
spec 21475 5 21488
= 184 21457
imp 21490 89
all 21491
imp 21492 89
+ 21462 17
= 831 21494
imp 21495 89
all 21496
imp 21497 89
imp 21498 89
imp 21493 21499
imp 21500 89
* 702 831
s 21502
= 7 21503
imp 21504 89
all 21505
imp 21506 89
* 1 21503
+ 21508 5
= 864 21509
imp 21510 89
all 21511
imp 21512 89
imp 21513 89
imp 21507 21514
imp 21515 89
* 702 653
s 21517
= 184 21518
imp 21519 89
all 21520
imp 21521 89
* 1 21518
+ 21523 17
= 660 21524
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
imp 21522 21529
imp 21530 89
= 7 21518
imp 21532 89
all 21533
imp 21534 89
+ 21523 5
= 660 21536
imp 21537 89
all 21538
imp 21539 89
imp 21540 89
imp 21535 21541
imp 21542 89
imp 21543 119
imp 21531 21544
* 704 660
s 21546
= 184 21547
imp 21548 89
all 21549
imp 21550 89
* 1 21547
+ 21552 17
= 831 21553
imp 21554 89
all 21555
imp 21556 89
imp 21557 89
imp 21551 21558
imp 21559 89
= 7 21547
imp 21561 89
all 21562
imp 21563 89
+ 21552 5
= 831 21565
imp 21566 89
all 21567
imp 21568 89
imp 21569 89
imp 21564 21570
imp 21571 89
imp 21572 119
imp 21560 21573
all 21574
* 258 831
s 21576
= 184 21577
imp 21578 89
all 21579
imp 21580 89
* 1 21577
+ 21582 17
= 864 21583
imp 21584 89
all 21585
imp 21586 89
imp 21587 89
imp 21581 21588
imp 21589 89
= 7 21577
imp 21591 89
all 21592
imp 21593 89
+ 21582 5
= 864 21595
imp 21596 89
all 21597
imp 21598 89
imp 21599 89
imp 21594 21600
imp 21601 89
imp 21602 119
imp 21590 21603
all 21604
all 21605
= 1302 607
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
imp 605 21611
imp 21612 89
= 1302 758
imp 21614 89
all 21615
imp 21616 89
imp 21617 89
imp 757 21618
imp 21619 89
imp 21620 119
imp 21613 21621
all 21622
all 21623
all 21624
spec 771 384 3280
spec 21625 142 21626
spec 21606 17 21627
spec 21575 1 21628
spec 21545 5 21629
= 806 142
imp 21631 89
all 21632
imp 21633 89
= 703 384
imp 21635 89
all 21636
imp 21637 89
imp 21516 21543
imp 21638 21639
imp 824 16209
all 21641
spec 21642 17 3280
spec 21640 1 21643
mp 21634 21644 3280
mp 21470 21645 3280
mp 17452 21630 21646
mp 17619 21647 3280
subst 21516 1 5 21648 3280
mp 21501 3280 21649
intro 21650
gen 21651
mp 21472 21489 21652
intro 21653
dne 21654
intro 21655
intro 21656
intro 21657
gen 21658
gen 21659
gen 21660
gen 21661
gen 21662
gen 21663
gen 21664
mp 898 21455 21665
intro 21666
imp 517 458
imp 250 21668
all 21669
+ 384 17
+ 21671 1
= 21672 5
imp 21673 89
all 21674
imp 21675 89
imp 21676 89
imp 21670 21677
imp 21678 89
imp 21679 89
imp 250 21680
imp 21681 89
imp 21682 89
all 21683
+ 653 127
+ 21685 1
= 21686 5
imp 21687 89
all 21688
imp 21689 89
imp 21690 89
imp 461 21691
imp 21692 89
imp 21693 89
imp 250 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
spec 471 128 3280
spec 21699 5 21700
imp 873 383
imp 1065 21702
all 21703
all 21704
imp 21705 89
imp 1135 21706
imp 21707 89
imp 21708 89
all 21709
imp 21710 89
imp 21711 89
all 21712
imp 21713 89
imp 840 791
imp 824 21715
all 21716
all 21717
imp 21718 89
all 21719
imp 18149 458
imp 250 21721
all 21722
imp 873 791
imp 1065 21724
all 21725
all 21726
imp 21727 89
all 21728
imp 21729 89
imp 12158 21730
imp 21723 21731
imp 250 21732
imp 16208 791
imp 652 21734
all 21735
all 21736
imp 21737 89
all 21738
imp 21739 89
imp 18236 21740
imp 461 21741
imp 250 21742
all 21743
= 1563 662
imp 21745 89
all 21746
imp 21747 89
imp 21748 89
imp 659 21749
imp 21750 89
imp 21751 791
imp 652 21752
all 21753
all 21754
imp 21755 89
all 21756
imp 21757 89
imp 17497 21758
imp 461 21759
imp 250 21760
all 21761
all 21762
spec 804 142 3280
spec 21763 127 21764
spec 21744 17 21765
spec 21733 1 21766
mp 250 21767 3280
mp 21670 21768 3280
= 1397 21671
imp 21770 89
all 21771
imp 21772 89
= 1555 21685
imp 21774 89
all 21775
imp 21776 89
imp 21690 12158
imp 21777 21778
imp 123 18236
imp 18200 21780
all 21781
spec 140 142 3280
spec 21782 13694 21783
spec 21779 1 21784
= 13694 13694
spec 21771 5 3280
refl 13694
law 21788
mp 21786 21787 21789
intro 21790
mp 21773 21785 21791
mp 21676 21792 3280
mp 7000 21769 21793
= 4556 1239
imp 21795 89
all 21796
imp 21797 89
+ 1244 384
= 17 21799
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
imp 21798 21804
imp 21805 89
imp 16208 383
imp 1234 21807
all 21808
all 21809
imp 21810 89
imp 21806 21811
imp 21812 89
imp 21813 89
all 21814
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
= 703 15739
imp 21820 89
all 21821
imp 21822 89
* 1 15739
+ 21824 142
= 5 21825
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
imp 21823 21830
imp 21831 89
= 142 15844
imp 21833 89
all 21834
imp 21835 89
imp 21836 89
imp 15842 21837
imp 21838 89
= 127 15844
imp 21840 89
all 21841
imp 21842 89
imp 21843 89
imp 15842 21844
imp 21845 89
imp 21839 21846
imp 1065 21847
all 21848
all 21849
imp 21850 89
imp 21832 21851
imp 21852 89
imp 21853 89
all 21854
imp 18149 565
imp 250 21856
all 21857
imp 12162 638
imp 250 21859
all 21860
* 930 142
s 21862
= 184 21863
imp 21864 89
all 21865
imp 21866 89
* 1 21863
+ 21868 17
= 5 21869
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
imp 21867 21874
imp 21875 89
= 384 662
imp 21877 89
all 21878
imp 21879 89
imp 21880 89
imp 659 21881
imp 21882 89
imp 21883 676
imp 1234 21884
all 21885
all 21886
imp 21887 89
imp 21876 21888
imp 21889 89
imp 21890 89
all 21891
imp 21892 89
imp 454 21893
imp 21861 21894
imp 301 21895
imp 454 521
imp 250 21897
all 21898
= 5 17612
imp 21900 89
all 21901
imp 21902 89
imp 21903 89
imp 17611 21904
imp 21905 89
= 653 833
imp 21907 89
all 21908
imp 21909 89
imp 21910 89
imp 830 21911
imp 21912 89
= 127 833
imp 21914 89
all 21915
imp 21916 89
imp 21917 89
imp 830 21918
imp 21919 89
imp 21913 21920
imp 652 21921
all 21922
all 21923
imp 21924 89
imp 21906 21925
imp 21926 89
imp 21927 89
all 21928
imp 21929 89
imp 517 21930
imp 21899 21931
imp 513 21932
all 21933
spec 692 1 3280
spec 691 5 21935
spec 21934 127 21936
spec 21896 17 21937
mp 326 21938 3280
mp 21858 21939 3280
= 21686 17
imp 21941 89
all 21942
imp 21943 89
= 128 21685
imp 21945 89
all 21946
imp 21947 89
+ 660 142
= 143 21949
imp 21950 89
all 21951
imp 21952 89
+ 21949 1
= 21954 5
imp 21955 89
all 21956
imp 21957 89
imp 21958 776
imp 21953 21959
spec 7003 21671 7004
spec 21960 5 21961
+ 17 384
= 21963 21671
spec 21946 384 3280
spec 13350 384 13351
mp 21964 21965 21966
intro 21967
mp 21948 21962 21968
mp 21944 21969 3280
mp 132 21940 21970
= 5821 1351
imp 21972 89
all 21973
imp 21974 89
+ 1356 653
= 17 21976
imp 21977 89
all 21978
imp 21979 89
imp 21980 89
imp 21975 21981
imp 21982 89
imp 16231 383
imp 1345 21984
all 21985
all 21986
imp 21987 89
imp 21983 21988
imp 21989 89
imp 21990 89
all 21991
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
spec 21994 1 3280
imp 873 21846
imp 1065 21998
all 21999
all 22000
imp 22001 89
imp 21832 22002
imp 22003 89
spec 21814 17 3280
mp 21832 3280 3280
= 384 16138
imp 22007 89
all 22008
imp 22009 89
imp 22010 89
imp 16136 22011
imp 22012 89
= 142 16138
imp 22014 89
all 22015
imp 22016 89
imp 22017 89
imp 16136 22018
imp 22019 89
imp 22013 22020
imp 11963 22021
= 384 833
imp 22023 89
all 22024
imp 22025 89
imp 22026 89
imp 830 22027
imp 22028 89
imp 21913 22029
imp 1345 22030
all 22031
spec 22032 5 3280
spec 22022 1 22033
mp 1065 22034 3280
* 258 864
s 22036
= 7 22037
imp 22038 89
all 22039
imp 22040 89
* 1 22037
+ 22042 5
= 1302 22043
imp 22044 89
all 22045
imp 22046 89
imp 22047 89
imp 22041 22048
imp 22049 89
imp 22050 22013
imp 11963 22051
imp 16231 21913
imp 1345 22053
all 22054
spec 22055 5 3280
spec 22052 1 22056
mp 1065 22057 3280
mp 873 22058 3280
mp 21839 22035 22059
intro 22060
intro 22061
gen 22062
gen 22063
mp 22001 22006 22064
intro 22065
mp 22004 22005 22066
intro 22067
mp 21816 21997 22068
intro 22069
intro 22070
mp 21850 3280 3280
intro 22072
intro 22073
mp 21852 3280 22074
intro 22075
dne 22076
mp 21850 22071 22077
intro 22078
intro 22006
intro 22080
mp 21852 3280 22081
intro 22082
dne 22083
mp 21832 22079 22084
intro 22085
mp 21853 22086 3280
mp 21996 3280 22087
intro 22088
gen 22089
mp 21855 21971 22090
intro 22091
dne 22092
mp 21819 3280 22093
intro 22094
gen 22095
mp 21720 21794 22096
intro 22097
dne 22098
intro 22099
mp 21676 3280 3280
intro 22101
intro 22102
mp 21678 3280 22103
intro 22104
dne 22105
mp 21676 22100 22106
intro 22107
mp 21670 3280 3280
intro 22109
intro 22110
mp 21678 3280 22111
intro 22112
dne 22113
mp 21670 22108 22114
intro 22115
mp 21679 3280 3280
intro 22117
intro 22118
mp 21681 3280 22119
intro 22120
dne 22121
mp 21679 22116 22122
intro 22123
mp 250 3280 3280
intro 22125
intro 22126
mp 21681 3280 22127
intro 22128
dne 22129
mp 250 22124 22130
intro 22131
mp 21682 22132 3280
mp 21714 3280 22133
intro 22134
gen 22135
mp 21684 21701 22136
intro 22137
dne 22138
gen 22139
gen 22140
gen 22141
gen 22142
mp 857 21667 22143
intro 22144
imp 840 21846
imp 2393 22146
all 22147
all 22148
imp 22149 89
all 22150
imp 22151 89
imp 454 22152
all 22153
spec 22153 5 3280
mp 11149 22155 11174
intro 22156
= 184 702
imp 22158 89
all 22159
imp 22160 89
imp 22161 22146
all 22162
all 22163
imp 22164 89
all 22165
imp 22166 89
imp 280 22167
imp 22153 22168
all 22169
imp 368 792
all 22171
all 22172
imp 22173 89
all 22174
imp 22175 89
imp 16849 22176
ind 22153
= 0 376
imp 22179 89
all 22180
imp 22181 89
imp 22182 89
imp 374 22183
imp 22184 89
imp 15851 22185
imp 368 22186
all 22187
all 22188
spec 22174 0 3280
mp 22189 22190 16875
intro 22191
intro 22192
mp 22177 22178 22193
mp 454 3280 3280
= 184 704
imp 22196 89
all 22197
imp 22198 89
imp 873 676
imp 22199 22200
all 22201
all 22202
imp 22203 89
all 22204
imp 22205 89
imp 16145 89
all 22207
imp 840 89
all 22209
imp 22210 89
= 864 376
imp 22212 89
all 22213
imp 22214 89
imp 22215 89
imp 374 22216
imp 22217 89
imp 22218 89
all 22219
imp 22220 89
all 22221
spec 491 384 3280
spec 22222 142 22223
spec 22211 5 22224
imp 16208 21920
imp 934 22226
all 22227
all 22228
imp 22229 89
all 22230
imp 22231 89
* 702 384
s 22233
= 184 22234
imp 22235 89
all 22236
imp 22237 89
* 1 22234
+ 22239 17
= 5 22240
imp 22241 89
all 22242
imp 22243 89
imp 22244 89
imp 22238 22245
imp 22246 89
imp 22029 21920
imp 824 22248
all 22249
all 22250
imp 22251 89
imp 22247 22252
imp 22253 89
imp 22254 89
all 22255
imp 18149 2444
imp 250 22257
all 22258
* 704 653
s 22260
= 184 22261
imp 22262 89
all 22263
imp 22264 89
* 1 22261
+ 22266 17
= 5 22267
imp 22268 89
all 22269
imp 22270 89
imp 22271 89
imp 22265 22272
imp 22273 89
= 653 866
imp 22275 89
all 22276
imp 22277 89
imp 22278 89
imp 863 22279
imp 22280 89
= 127 866
imp 22282 89
all 22283
imp 22284 89
imp 22285 89
imp 863 22286
imp 22287 89
imp 22281 22288
imp 1065 22289
all 22290
all 22291
imp 22292 89
imp 22274 22293
imp 22294 89
imp 22295 89
all 22296
imp 22297 89
imp 18149 22298
imp 22259 22299
imp 11322 22300
imp 454 2826
imp 250 22302
all 22303
= 5 21494
imp 22305 89
all 22306
imp 22307 89
imp 22308 89
imp 21493 22309
imp 22310 89
= 660 16201
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
imp 16199 22316
imp 22317 89
= 127 16201
imp 22319 89
all 22320
imp 22321 89
imp 22322 89
imp 16199 22323
imp 22324 89
imp 22318 22325
imp 652 22326
all 22327
all 22328
imp 22329 89
imp 22311 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
imp 12162 22335
imp 22304 22336
imp 11351 22337
all 22338
= 831 662
imp 22340 89
all 22341
imp 22342 89
imp 22343 89
imp 659 22344
imp 22345 89
imp 22346 676
imp 652 22347
all 22348
all 22349
imp 22350 89
imp 648 22351
imp 22352 89
imp 22353 89
all 22354
imp 22355 89
imp 454 22356
imp 641 22357
imp 301 22358
all 22359
all 22360
spec 692 5 3280
spec 22361 127 22362
spec 22339 17 22363
spec 22301 1 22364
mp 513 22365 3280
= 8 660
imp 22367 89
all 22368
imp 22369 89
imp 22370 2444
imp 250 22371
spec 22372 1 3280
mp 250 22373 3280
= 143 653
imp 22375 89
all 22376
imp 22377 89
imp 7000 123
imp 11254 22379
spec 140 1 3280
spec 139 127 22381
spec 22380 384 22382
mp 517 22383 3280
mp 22378 22384 3280
mp 12162 22374 22385
intro 22386
intro 22387
gen 22388
mp 524 22366 22389
= 2556 142
imp 22391 89
all 22392
imp 22393 89
imp 17497 123
imp 16348 22395
spec 139 653 22381
spec 22396 127 22397
* 702 660
s 22399
= 7 22400
imp 22401 89
all 22402
imp 22403 89
* 1 22400
+ 22405 5
= 831 22406
imp 22407 89
all 22408
imp 22409 89
imp 22410 89
imp 22404 22411
imp 22412 89
= 8 831
imp 22414 89
all 22415
imp 22416 89
imp 22413 22417
= 8 864
imp 22419 89
all 22420
imp 22421 89
imp 873 22422
all 22423
= 8 1302
imp 22425 89
all 22426
imp 22427 89
imp 21482 22428
all 22429
all 22430
spec 697 653 3280
spec 22431 384 22432
spec 22424 17 22433
spec 22418 1 22434
mp 16145 22435 3280
mp 22370 22398 22436
mp 22394 22437 3280
mp 517 22390 22438
imp 16231 22288
imp 8329 22440
all 22441
all 22442
imp 22443 89
all 22444
imp 22445 89
spec 22444 1 3280
= 5 384
imp 22448 89
= 806 660
imp 22450 89
all 22451
imp 22452 89
= 653 21595
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
imp 21594 22458
imp 22459 89
= 142 21595
imp 22461 89
all 22462
imp 22463 89
imp 22464 89
imp 21594 22465
imp 22466 89
imp 22460 22467
imp 22453 22468
= 384 16201
imp 22470 89
all 22471
imp 22472 89
imp 22473 89
imp 16199 22474
imp 22475 89
imp 22318 22476
imp 1234 22477
all 22478
spec 22479 5 3280
spec 22469 1 22480
mp 824 22481 3280
* 258 1302
s 22483
= 7 22484
imp 22485 89
all 22486
imp 22487 89
* 1 22484
+ 22489 5
= 1563 22490
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
imp 22488 22495
imp 22496 89
imp 22497 22460
imp 22453 22498
imp 16255 22318
imp 1234 22500
all 22501
spec 22502 5 3280
spec 22499 1 22503
mp 824 22504 3280
mp 16208 22505 3280
mp 22029 22482 22506
intro 22507
spec 16350 384 16351
spec 15366 384 15367
mp 934 22510 3280
mp 11259 22509 22511
mp 22449 22512 3280
mp 824 22508 22513
mp 21920 3280 22514
intro 22515
* 6 831
s 22517
= 184 22518
imp 22519 89
all 22520
imp 22521 89
* 1 22518
+ 22523 17
= 142 22524
imp 22525 89
all 22526
imp 22527 89
imp 22528 89
imp 22522 22529
imp 22530 89
subst 321 5 384 3280 4795
* 930 864
s 22533
= 7 22534
imp 22535 89
all 22536
imp 22537 89
* 1 22534
+ 22539 5
= 1302 22540
imp 22541 89
all 22542
imp 22543 89
imp 22544 89
imp 22538 22545
imp 22546 89
* 1349 831
s 22548
= 7 22549
imp 22550 89
all 22551
imp 22552 89
* 1 22549
+ 22554 5
= 142 22555
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
imp 22553 22560
imp 22561 89
= 703 22534
imp 22563 89
all 22564
imp 22565 89
+ 22539 142
= 1302 22567
imp 22568 89
all 22569
imp 22570 89
imp 22571 89
imp 22566 22572
imp 22573 89
* 1349 1302
s 22575
= 4556 22576
imp 22577 89
all 22578
imp 22579 89
* 1 22576
+ 22581 384
= 1563 22582
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
imp 22580 22587
imp 22588 89
= 7 22576
imp 22590 89
all 22591
imp 22592 89
+ 22581 5
= 1563 22594
imp 22595 89
all 22596
imp 22597 89
imp 22598 89
imp 22593 22599
imp 22600 89
imp 22601 5461
imp 22589 22602
* 2871 1563
s 22604
= 184 22605
imp 22606 89
all 22607
imp 22608 89
* 1 22605
+ 22610 17
= 2563 22611
imp 22612 89
all 22613
imp 22614 89
imp 22615 89
imp 22609 22616
imp 22617 89
= 7 22605
imp 22619 89
all 22620
imp 22621 89
+ 22610 5
= 2563 22623
imp 22624 89
all 22625
imp 22626 89
imp 22627 89
imp 22622 22628
imp 22629 89
imp 22630 119
imp 22618 22631
all 22632
* 258 2563
s 22634
= 184 22635
imp 22636 89
all 22637
imp 22638 89
* 1 22635
+ 22640 17
= 3283 22641
imp 22642 89
all 22643
imp 22644 89
imp 22645 89
imp 22639 22646
imp 22647 89
= 7 22635
imp 22649 89
all 22650
imp 22651 89
+ 22640 5
= 3283 22653
imp 22654 89
all 22655
imp 22656 89
imp 22657 89
imp 22652 22658
imp 22659 89
imp 22660 119
imp 22648 22661
all 22662
all 22663
= 3515 607
imp 22665 89
all 22666
imp 22667 89
imp 22668 89
imp 605 22669
imp 22670 89
= 3515 758
imp 22672 89
all 22673
imp 22674 89
imp 22675 89
imp 757 22676
imp 22677 89
imp 22678 119
imp 22671 22679
all 22680
all 22681
all 22682
spec 771 864 3280
spec 22683 831 22684
spec 22664 384 22685
spec 22633 127 22686
spec 22603 1 22687
mp 22574 22688 3280
mp 22547 22689 3280
subst 22562 127 1 22690 3280
intro 22691
* 6 1302
s 22693
= 184 22694
imp 22695 89
all 22696
imp 22697 89
* 1 22694
+ 22699 17
= 1563 22700
imp 22701 89
all 22702
imp 22703 89
imp 22704 89
imp 22698 22705
imp 22706 89
refl 384
law 22708
subst 2827 384 5 22532 22709
subst 22707 5 384 22710 3280
mp 22547 22692 22711
subst 22531 384 5 22532 22712
mp 21920 3280 22713
intro 22714
mp 22449 22516 22715
intro 22716
dne 22717
intro 22718
intro 22719
gen 22720
gen 22721
mp 22229 22447 22722
intro 22723
intro 22724
mp 22251 3280 3280
intro 22726
intro 22727
mp 22253 3280 22728
intro 22729
dne 22730
mp 22251 22725 22731
intro 22732
mp 22247 3280 3280
intro 22734
intro 22735
mp 22253 3280 22736
intro 22737
dne 22738
mp 22247 22733 22739
intro 22740
mp 22254 22741 3280
mp 22446 3280 22742
intro 22743
gen 22744
mp 22256 22439 22745
intro 22746
dne 22747
mp 22232 3280 22748
intro 22749
gen 22750
mp 22208 22225 22751
intro 22752
dne 22753
mp 22206 3280 22754
intro 22755
gen 22756
mp 22151 22195 22757
intro 22758
dne 22759
intro 22760
= 25 183
imp 22762 89
all 22763
imp 22764 89
imp 201 123
imp 22765 22766
spec 139 208 22381
spec 22767 17 22768
spec 117 1 3280
mp 117 22769 22770
mp 280 22771 3280
mp 454 22761 22772
intro 22773
intro 22774
gen 22775
mp 22170 22194 22776
mp 22154 22157 22777
intro 22778
intro 22779
intro 22780
gen 22781
gen 22782
gen 22783
gen 22784
mp 805 22145 22785
intro 22786
+ 615 5
= 22788 384
imp 22789 89
all 22790
imp 22791 89
imp 22792 89
imp 757 22793
imp 22794 89
+ 615 17
= 22796 384
imp 22797 89
all 22798
imp 22799 89
imp 22800 89
imp 605 22801
imp 22802 89
= 806 22234
imp 22804 89
all 22805
imp 22806 89
* 22234 1
+ 22808 127
= 22809 653
imp 22810 89
all 22811
imp 22812 89
imp 22813 89
imp 22807 22814
imp 22815 89
= 7 22234
imp 22817 89
all 22818
imp 22819 89
+ 22808 5
= 22821 653
imp 22822 89
all 22823
imp 22824 89
imp 22825 89
imp 22820 22826
imp 22827 89
imp 22828 2351
imp 22816 22829
* 22261 1
+ 22831 17
= 22832 660
imp 22833 89
all 22834
imp 22835 89
imp 22836 89
imp 22265 22837
imp 22838 89
= 7 22261
imp 22840 89
all 22841
imp 22842 89
+ 22831 5
= 22844 660
imp 22845 89
all 22846
imp 22847 89
imp 22848 89
imp 22843 22849
imp 22850 89
imp 22851 119
imp 22839 22852
all 22853
= 728 831
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
imp 727 22859
imp 22860 89
= 264 831
imp 22862 89
all 22863
imp 22864 89
imp 22865 89
imp 262 22866
imp 22867 89
imp 22868 119
imp 22861 22869
all 22870
all 22871
spec 747 142 3280
spec 22872 369 22873
spec 22854 5 22874
spec 22830 1 22875
+ 22239 5
= 653 22877
imp 22878 89
all 22879
imp 22880 89
imp 22881 89
imp 22820 22882
imp 22883 89
imp 22884 22828
* 655 1
+ 22886 5
= 22887 660
imp 22888 89
all 22889
imp 22890 89
imp 22891 89
imp 659 22892
imp 22893 89
imp 669 22894
all 22895
= 831 376
imp 22897 89
all 22898
imp 22899 89
imp 22900 89
imp 374 22901
imp 22902 89
= 474 831
imp 22904 89
all 22905
imp 22906 89
imp 22907 89
imp 374 22908
imp 22909 89
imp 22903 22910
all 22911
all 22912
spec 752 142 3280
spec 22913 127 22914
spec 22896 17 22915
spec 22885 5 22916
mp 614 22917 3280
mp 22803 22876 22918
spec 22885 1 22916
mp 765 22920 3280
mp 22795 22919 22921
intro 22922
intro 22923
gen 22924
gen 22925
gen 22926
gen 22927
gen 22928
mp 772 22787 22929
intro 22930
mp 374 3280 3280
intro 22932
intro 22933
mp 382 3280 22934
intro 22935
dne 22936
mp 374 3280 22937
mp 380 3280 3280
intro 22939
intro 22940
mp 382 3280 22941
intro 22942
dne 22943
spec 22798 1 3280
* 573 5
+ 22946 17
= 22947 1
subst 2899 142 376 3280 12290
= 22947 42
= 615 606
spec 66 370 3280
spec 22951 1 22952
refl 474
law 22954
subst 22950 473 375 22953 22955
subst 22948 376 142 22949 22956
mp 475 22945 22957
intro 22958
mp 22800 3280 22959
intro 22960
gen 22961
mp 379 22944 22962
intro 22963
dne 22964
mp 478 22938 22965
intro 22966
intro 22967
gen 22968
gen 22969
gen 22970
gen 22971
mp 753 22931 22972
intro 22973
imp 714 89
all 22975
+ 709 17
= 710 22977
= 12277 13349
imp 22979 18071
spec 12282 17 12283
spec 22980 709 22981
+ 17201 142
= 22983 1
= 653 1
+ 17189 127
+ 17201 127
= 22986 22987
imp 454 2351
imp 136 22989
spec 229 5 3280
spec 22990 1 22991
= 806 704
imp 22993 89
all 22994
imp 22995 89
= 703 930
imp 22997 89
all 22998
imp 22999 89
+ 1085 127
= 23001 653
+ 17189 142
= 23003 653
imp 23004 219
imp 23002 23005
imp 23000 23006
= 4556 1349
imp 23008 89
all 23009
imp 23010 89
+ 1238 142
= 23012 660
* 930 1
+ 23014 384
= 23015 660
imp 23016 219
imp 23013 23017
imp 23011 23018
all 23019
= 5821 2871
imp 23021 89
all 23022
imp 23023 89
+ 1350 384
= 23025 831
* 1349 1
+ 23027 17
= 23028 831
imp 23029 219
imp 23026 23030
imp 23024 23031
all 23032
all 23033
= 703 3367
imp 23035 89
all 23036
imp 23037 89
+ 2872 127
= 23039 864
* 2871 1
+ 23041 17
= 23042 864
imp 23043 219
imp 23040 23044
imp 23038 23045
all 23046
all 23047
all 23048
all 12212
spec 722 384 3280
spec 23050 142 23051
spec 23049 17 23052
spec 23034 127 23053
spec 23020 1 23054
spec 23007 5 23055
mp 22996 23056 3280
mp 714 23057 3280
mp 711 23058 3280
mp 123 22992 23059
= 4556 930
imp 23061 89
all 23062
imp 23063 89
= 22983 653
= 22986 653
imp 23066 454
imp 23065 23067
imp 23064 23068
= 5821 1349
imp 23070 89
all 23071
imp 23072 89
+ 1238 384
= 23074 660
+ 23014 142
= 23076 660
imp 23077 219
imp 23075 23078
imp 23073 23079
all 23080
= 4711 2871
imp 23082 89
all 23083
imp 23084 89
+ 1350 653
= 23086 831
imp 23087 23030
imp 23085 23088
all 23089
all 23090
spec 23049 127 23052
spec 23091 17 23092
spec 23081 5 23093
spec 23069 1 23094
mp 708 23095 3280
mp 711 23096 3280
mp 714 23097 3280
mp 219 23060 23098
subst 321 5 1 23099 4795
subst 5883 1 5 23100 6040
refl 22977
law 23102
subst 22988 5 1 23101 23103
= 1 23001
refl 713
law 23106
subst 23105 713 384 3280 23107
subst 22985 713 22977 23104 23108
subst 22984 384 22977 23109 3280
mp 22978 22982 23110
mp 5460 3280 23111
intro 23112
gen 23113
mp 22976 3280 23114
intro 23115
dne 23116
mp 37 3280 23117
intro 23118
gen 23119
mp 731 3280 23120
intro 23121
dne 23122
intro 23123
mp 739 3280 3280
intro 23125
intro 23126
mp 741 3280 23127
intro 23128
dne 23129
mp 739 23124 23130
intro 23131
mp 262 3280 3280
intro 23133
intro 23134
mp 741 3280 23135
intro 23136
dne 23137
mp 262 23132 23138
intro 23139
mp 742 23140 3280
intro 23141
mp 732 3280 3280
intro 23143
intro 23144
mp 734 3280 23145
intro 23146
dne 23147
mp 732 23142 23148
intro 23149
mp 727 3280 3280
intro 23151
intro 23152
mp 734 3280 23153
intro 23154
dne 23155
mp 727 23150 23156
intro 23157
mp 735 23158 3280
intro 23159
intro 23160
gen 23161
gen 23162
gen 23163
gen 23164
mp 748 22974 23165
intro 23166
s 22983
+ 23168 1
= 23169 22983
imp 23170 89
all 23171
imp 23172 89
spec 196 710 3280
+ 23001 1
= 23175 22983
imp 23176 89
all 23177
imp 23178 89
= 23169 23001
imp 23180 89
all 23181
imp 23182 89
+ 17649 384
s 23184
+ 23185 1
+ 15684 142
= 23186 23187
imp 23188 89
all 23189
imp 23190 89
+ 23187 1
= 23192 5
imp 23193 89
all 23194
imp 23195 89
= 23186 5
imp 23197 89
all 23198
imp 23199 89
imp 23196 23200
imp 23191 23201
* 1349 142
+ 23203 653
s 23204
+ 23205 1
= 23206 17
imp 23207 89
all 23208
imp 23209 89
= 23206 5
imp 23211 89
all 23212
imp 23213 89
imp 123 23214
imp 23210 23215
all 23216
s 710
spec 140 23218 3280
spec 23217 713 23219
spec 23202 710 23220
+ 17201 704
+ 23222 1
= 23223 23001
imp 23224 89
all 23225
imp 23226 89
= 23169 23222
imp 23228 89
all 23229
imp 23230 89
+ 17649 930
= 23186 23232
imp 23233 89
all 23234
imp 23235 89
+ 23232 1
= 23237 5
imp 23238 89
all 23239
imp 23240 89
imp 23241 23200
imp 23236 23242
+ 709 702
spec 23217 23244 23219
spec 23243 713 23245
+ 17201 702
+ 23247 1
= 23248 23222
imp 23249 89
all 23250
imp 23251 89
= 23169 23247
imp 23253 89
all 23254
imp 23255 89
+ 17649 704
= 23186 23257
imp 23258 89
all 23259
imp 23260 89
+ 23257 1
= 23262 5
imp 23263 89
all 23264
imp 23265 89
imp 23266 23200
imp 23261 23267
+ 709 258
spec 23217 23269 23219
spec 23268 23244 23270
= 23218 23269
= 23168 1
imp 23273 23200
spec 125 23218 3280
spec 23274 23269 23275
= 1 23247
addS 709 127
law 23278
refl 23269
law 23280
subst 23277 23269 23218 23279 23281
mp 23272 23276 23282
mp 23256 23271 23283
+ 17201 1
= 23285 17201
imp 23286 89
all 23287
imp 23288 89
+ 17649 1
= 23290 17649
imp 23291 89
all 23292
imp 23293 89
+ 17649 5
= 23262 23295
imp 23296 89
all 23297
imp 23298 89
imp 12346 23299
imp 23294 23300
+ 23203 1
= 23302 23203
imp 23303 89
all 23304
imp 23305 89
+ 23203 17
+ 23307 1
+ 23203 5
= 23308 23309
imp 23310 89
all 23311
imp 23312 89
imp 123 23313
imp 23306 23314
all 23315
+ 16518 1
= 23317 127
imp 23318 89
all 23319
imp 23320 89
+ 16518 17
+ 23322 1
= 23323 150
imp 23324 89
all 23325
imp 23326 89
imp 123 23327
imp 23321 23328
all 23329
all 23330
spec 159 709 3280
spec 23331 709 23332
spec 23316 258 23333
spec 23301 702 23334
spec 107 709 3280
mp 23289 23335 23336
mp 708 23337 3280
mp 23252 23284 23338
mp 23231 23246 23339
+ 1085 1
= 23341 23001
imp 23342 89
all 23343
imp 23344 89
= 23223 1085
imp 23346 89
all 23347
imp 23348 89
= 23237 15684
imp 23350 89
all 23351
imp 23352 89
= 15685 5
imp 23354 89
all 23355
imp 23356 89
imp 23357 23241
imp 23353 23358
+ 23203 1349
+ 23360 1
= 23361 17
imp 23362 89
all 23363
imp 23364 89
= 23361 5
imp 23366 89
all 23367
imp 23368 89
imp 123 23369
imp 23365 23370
all 23371
spec 140 23244 3280
spec 23372 712 23373
spec 23359 713 23374
* 704 183
+ 23376 1
= 23377 1085
imp 23378 89
all 23379
imp 23380 89
= 23223 23376
imp 23382 89
all 23383
imp 23384 89
* 930 258
= 23237 23386
imp 23387 89
all 23388
imp 23389 89
+ 23386 1
= 23391 5
imp 23392 89
all 23393
imp 23394 89
imp 23395 23241
imp 23390 23396
* 702 6
spec 23372 23398 23373
spec 23397 712 23399
= 23244 23398
= 23222 1
imp 23402 23241
spec 125 23244 3280
spec 23403 23398 23404
= 1 23376
mulS 702 5
law 23407
refl 23398
law 23409
subst 23406 23398 23244 23408 23410
mp 23401 23405 23411
mp 23385 23400 23412
= 23391 1238
imp 23414 89
all 23415
imp 23416 89
imp 6907 23417
imp 5825 23418
= 4711 1349
imp 23420 89
all 23421
imp 23422 89
= 15697 1350
imp 23424 89
all 23425
imp 23426 89
imp 123 23427
imp 23423 23428
all 23429
= 16421 127
imp 23431 89
all 23432
imp 23433 89
* 2871 17
+ 23435 1
= 23436 163
imp 23437 89
all 23438
imp 23439 89
imp 123 23440
imp 23434 23441
all 23442
all 23443
spec 172 702 3280
spec 23444 702 23445
spec 23430 6 23446
spec 23419 1 23447
mp 5820 23448 5846
mp 201 23449 3280
mp 23381 23413 23450
mp 23349 23375 23451
= 713 713
spec 23343 17 3280
mp 23453 23454 23107
intro 23455
mp 23345 23452 23456
mp 23227 23340 23457
mp 23183 23221 23458
= 713 710
= 23001 1
imp 23461 23196
spec 125 713 3280
spec 23462 710 23463
= 1 22983
refl 710
law 23466
subst 23465 710 384 3280 23467
subst 23461 384 710 23468 3280
mp 23460 23464 23469
mp 23179 23459 23470
mp 23173 23174 23471
intro 23472
imp 219 89
spec 700 1 3280
spec 699 5 23475
mp 23474 23476 3280
mp 201 23473 23477
intro 23478
dne 23479
intro 23480
intro 23481
intro 23482
gen 23483
gen 23484
gen 23485
gen 23486
gen 23487
gen 23488
mp 723 23167 23489
intro 23490
imp 5883 89
spec 225 1 3280
spec 224 5 23493
mp 219 23494 14053
imp 2351 136
spec 125 5 3280
spec 23496 1 23497
subst 5883 1 5 3280 6040
mp 119 23498 23499
mp 123 3280 23500
intro 23501
mp 23492 23495 23502
intro 23503
gen 23504
gen 23505
mp 701 23491 23506
intro 23507
+ 5 375
= 23509 142
spec 11252 375 3280
* 5 573
+ 17 23512
= 23513 1
spec 11784 375 11785
subst 23514 376 142 22949 23515
mp 23510 23511 23516
intro 23517
mp 11254 3280 23518
intro 23519
gen 23520
mp 379 22944 23521
intro 23522
dne 23523
intro 23524
gen 23525
gen 23526
gen 23527
gen 23528
mp 698 23508 23529
intro 23530
s 12236
* 23532 1
* 22234 17
s 23534
= 23533 23535
imp 23536 89
all 23537
imp 23538 89
imp 2304 23539
all 23540
imp 23541 89
all 23542
imp 219 521
imp 250 23544
all 23545
* 6 653
s 23547
* 23548 1
* 16132 17
s 23550
= 23549 23551
imp 23552 89
all 23553
imp 23554 89
imp 280 23555
all 23556
imp 23557 89
all 23558
imp 23559 89
imp 23546 23560
imp 513 23561
spec 587 17 3280
spec 23562 5 23563
mp 301 23564 3280
mp 641 23565 3280
+ 22239 127
= 5 23567
imp 23568 89
all 23569
imp 23570 89
imp 23571 89
imp 22807 23572
imp 23573 89
imp 840 21920
imp 824 23575
all 23576
all 23577
imp 23578 89
imp 23574 23579
imp 23580 89
imp 23581 89
all 23582
imp 23583 89
s 22946
* 572 384
+ 23586 17
* 23585 23587
+ 384 23588
= 23589 607
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
imp 605 23594
imp 23595 89
* 22261 127
s 23597
* 22260 660
+ 23599 142
* 23598 23600
+ 660 23601
= 23602 662
imp 23603 89
all 23604
imp 23605 89
imp 23606 89
imp 659 23607
imp 23608 89
imp 669 23609
imp 652 23610
all 23611
all 23612
imp 23613 89
imp 23596 23614
imp 23615 89
s 473
* 369 142
+ 23618 5
* 23617 23619
+ 142 23620
spec 23582 23621 3280
= 25 572
imp 23623 89
all 23624
imp 23625 89
imp 136 15365
spec 190 5 3280
spec 23627 369 23628
= 143 572
imp 23630 89
all 23631
imp 23632 89
imp 7000 136
imp 12150 23634
imp 123 776
imp 1382 23636
all 23637
spec 140 5 3280
spec 23638 127 23639
spec 23635 369 23640
mp 11168 23641 3280
+ 16021 1
= 23643 572
imp 23644 89
all 23645
imp 23646 89
= 143 16021
imp 23648 89
all 23649
imp 23650 89
* 51 384
= 1397 23652
imp 23653 89
all 23654
imp 23655 89
+ 23652 1
= 23657 5
imp 23658 89
all 23659
imp 23660 89
imp 23661 7000
imp 23656 23662
imp 123 12158
imp 18182 23664
all 23665
spec 140 127 3280
spec 23666 14821 23667
spec 23663 369 23668
= 127 14821
spec 13924 14821 13925
= 1 16021
spec 56 127 3280
refl 14821
law 23674
subst 23672 14821 127 23673 23675
mp 23670 23671 23676
mp 23651 23669 23677
= 143 142
imp 23679 89
all 23680
imp 23681 89
= 23657 709
imp 23683 89
all 23684
imp 23685 89
imp 7000 23686
imp 8379 23687
+ 7346 1
= 23689 1085
imp 23690 89
all 23691
imp 23692 89
imp 123 23693
imp 5927 23694
all 23695
= 23689 163
imp 23697 89
all 23698
imp 23699 89
imp 123 23700
imp 301 23701
all 23702
all 23703
spec 172 51 3280
spec 23704 183 23705
spec 23696 127 23706
spec 23688 127 23707
mp 8375 23708 8388
spec 107 127 3280
mp 23682 23709 23710
mp 23647 23678 23711
mp 23633 23642 23712
mp 23626 23629 23713
mp 605 3280 23714
* 1 23619
+ 23716 142
* 23717 370
+ 23718 5
= 23621 23719
spec 23591 23717 3280
s 615
* 23722 23587
+ 384 23723
* 1 23587
+ 23725 384
* 23726 573
+ 23727 17
= 23724 23728
s 22808
* 22233 653
+ 23731 5
* 23730 23732
+ 653 23733
* 1 23732
+ 23735 653
* 23736 22234
+ 23737 5
= 23734 23738
all 23739
s 22831
* 22260 17
+ 23742 5
* 23741 23743
+ 17 23744
* 1 23743
+ 23746 17
* 23747 22261
+ 23748 5
= 23745 23749
all 23750
all 23751
spec 600 369 3280
spec 23752 142 23753
spec 23740 5 23754
spec 23729 1 23755
mp 23720 23721 23756
intro 23757
mp 23593 23715 23758
intro 23759
mp 23596 3280 23760
= 22886 23601
imp 23762 89
all 23763
imp 23764 89
* 21457 1
= 23766 5
imp 23767 89
all 23768
imp 23769 89
+ 831 5
= 23771 21494
imp 23772 89
all 23773
imp 23774 89
imp 23775 89
imp 21493 23776
imp 23777 89
imp 23770 23778
imp 21501 23779
+ 23731 127
* 23535 23781
= 184 21503
imp 23783 89
all 23784
imp 23785 89
+ 21508 17
= 864 23787
imp 23788 89
all 23789
imp 23790 89
imp 23791 89
imp 23786 23792
imp 23793 89
* 21503 1
= 23795 5
imp 23796 89
all 23797
imp 23798 89
+ 864 5
= 23800 23787
imp 23801 89
all 23802
imp 23803 89
imp 23804 89
imp 23786 23805
imp 23806 89
imp 23799 23807
imp 23794 23808
all 23809
= 184 22037
imp 23811 89
all 23812
imp 23813 89
+ 22042 17
= 1302 23815
imp 23816 89
all 23817
imp 23818 89
imp 23819 89
imp 23814 23820
imp 23821 89
* 22037 1
= 23823 5
imp 23824 89
all 23825
imp 23826 89
+ 1302 5
= 23828 23815
imp 23829 89
all 23830
imp 23831 89
imp 23832 89
imp 23814 23833
imp 23834 89
imp 23827 23835
imp 23822 23836
all 23837
all 23838
= 1563 607
imp 23840 89
all 23841
imp 23842 89
imp 23843 89
imp 605 23844
imp 23845 89
+ 1563 5
= 23847 607
imp 23848 89
all 23849
imp 23850 89
imp 23851 89
imp 605 23852
imp 23853 89
imp 619 23854
imp 23846 23855
all 23856
all 23857
all 23858
spec 633 653 3280
spec 23859 384 23860
spec 23839 5 23861
spec 23810 1 23862
spec 23780 23782 23863
mp 669 23864 3280
= 22886 23598
imp 23866 89
all 23867
imp 23868 89
* 930 660
s 23870
* 23871 142
s 23872
= 23766 23873
imp 23874 89
all 23875
imp 23876 89
* 23873 5
= 23766 23878
imp 23879 89
all 23880
imp 23881 89
imp 23877 23882
= 23795 17
imp 23884 89
all 23885
imp 23886 89
= 23795 69
imp 23888 89
all 23889
imp 23890 89
imp 23887 23891
all 23892
spec 439 23532 3280
spec 23893 23535 23894
spec 23883 23781 23895
* 6 660
s 23897
* 23898 1
= 23899 23873
imp 23900 89
all 23901
imp 23902 89
imp 11713 23903
spec 23904 5 3280
mp 652 23905 3280
mp 23869 23896 23906
mp 23765 23865 23907
intro 23908
intro 23909
gen 23910
gen 23911
mp 23613 23761 23912
intro 23913
mp 23616 23622 23914
intro 23915
mp 23584 3280 23916
intro 23917
gen 23918
mp 23543 23566 23919
intro 23920
dne 23921
intro 23922
intro 23923
intro 23924
gen 23925
gen 23926
gen 23927
gen 23928
mp 693 23531 23929
intro 23930
mp 605 3280 3280
intro 23932
intro 23933
mp 613 3280 23934
intro 23935
dne 23936
mp 605 3280 23937
mp 611 3280 3280
intro 23939
intro 23940
mp 613 3280 23941
intro 23942
dne 23943
= 9277 23567
imp 23945 89
all 23946
imp 23947 89
= 22808 17
imp 23949 89
all 23950
+ 660 127
+ 22266 142
= 23952 23953
imp 23954 89
all 23955
imp 23956 89
* 8 22234
+ 23958 127
= 9277 23959
spec 23955 8 3280
* 18 22261
+ 23962 142
= 13349 23963
* 5 22234
+ 23965 127
refl 653
law 23967
subst 2547 653 23966 3280 23968
* 17 22261
+ 23970 142
+ 23971 1
= 23972 23963
* 22261 5
= 1 23974
refl 22808
law 23976
subst 23975 22808 17 3280 23977
subst 296 17 22808 23978 12474
+ 23971 23974
= 23980 1
* 1 10871
* 5 10871
+ 385 127
+ 23983 23984
+ 5 23985
+ 12347 23986
+ 23982 23987
+ 1 23988
= 1 23963
= 23963 1
+ 23983 385
+ 5 23992
+ 12347 23993
+ 23982 23994
+ 1 23995
+ 23996 127
* 5 6658
* 17 6658
+ 23999 12940
+ 17 24000
+ 991 24001
+ 23998 24002
+ 5 24003
+ 24004 142
= 24005 1
+ 23995 127
+ 1 24007
+ 24003 142
+ 5 24009
= 24010 8
= 24009 1
+ 23994 127
+ 23982 24013
+ 24002 142
+ 23998 24015
+ 23998 1
= 24016 24017
= 24015 1
+ 23993 127
+ 12347 24020
+ 24001 142
+ 991 24022
+ 991 1
= 24023 24024
= 24022 1
+ 23992 127
+ 5 24027
+ 24000 142
+ 17 24029
= 24030 25
+ 24000 1
+ 12940 1
+ 23999 24033
= 24032 24034
* 127 6664
+ 24036 5
+ 24037 1
+ 24036 8
= 24038 24039
all 24040
spec 23 23983 3280
spec 24041 385 24042
spec 24035 127 24043
refl 24028
law 24045
subst 24031 24027 23985 24044 24046
+ 24001 1
+ 17 24032
= 24048 24049
+ 127 8
= 174 24051
all 24052
spec 23 5 3280
spec 24053 23992 24054
spec 24050 127 24055
subst 24026 24028 23986 24047 24056
refl 24021
law 24058
subst 24025 24020 23986 24057 24059
+ 24002 1
+ 991 24048
= 24061 24062
+ 13075 5
+ 24064 1
+ 13075 8
= 24065 24066
all 24067
spec 23 12347 3280
spec 24068 23993 24069
spec 24063 127 24070
subst 24019 24021 23987 24060 24071
refl 24014
law 24073
subst 24018 24013 23987 24072 24074
+ 24003 1
+ 23998 24061
= 24076 24077
* 17 6664
+ 24079 5
+ 24080 1
+ 24079 8
= 24081 24082
all 24083
spec 23 23982 3280
spec 24084 23994 24085
spec 24078 127 24086
subst 24012 24014 23988 24075 24087
refl 24008
law 24089
subst 24011 24007 23988 24088 24090
+ 24004 1
+ 5 24076
= 24092 24093
spec 23 1 3280
spec 22 23995 24095
spec 24094 127 24096
subst 24006 24008 23989 24091 24097
= 23963 12277
= 23962 1
+ 10871 384
+ 51 24101
* 13 24102
+ 6658 653
+ 51 24104
* 13766 24105
= 24106 1
+ 23982 12347
+ 1 24108
+ 24109 23993
+ 23998 991
+ 5 24111
+ 24112 24001
= 24113 1
+ 24108 23993
+ 1 24115
+ 24111 24001
+ 5 24117
= 24118 8
+ 24111 1
+ 23998 24024
= 24120 24121
spec 24084 12347 24085
spec 24122 23993 24123
refl 24116
law 24125
subst 24119 24115 23995 24124 24126
+ 24112 1
+ 5 24120
= 24128 24129
spec 22 24108 24095
spec 24130 23993 24131
subst 24114 24116 23996 24127 24132
* 1 24102
* 5 24102
+ 24134 24135
* 5 24105
* 17 24105
+ 24137 24138
= 24139 1
+ 24109 24135
+ 24112 24138
= 24142 24128
= 24138 1
* 5 51
* 5 24101
+ 24145 24146
* 17 24104
+ 10639 24148
= 24149 1
+ 5 24146
+ 17 24148
= 24152 25
+ 6658 1
* 17 24154
+ 23999 70
= 24155 24156
* 127 8
+ 163 302
= 24158 24159
all 24160
spec 74 5 3280
spec 24161 10871 24162
spec 24157 384 24163
refl 24151
law 24165
subst 24153 24146 23992 24164 24166
+ 1 24148
= 24149 24168
refl 24147
law 24170
subst 24169 24145 5 19979 24171
subst 24150 24151 23993 24167 24172
* 17 246
+ 10639 70
= 24174 24175
spec 24161 51 24162
spec 24176 24101 24177
subst 24144 24147 23993 24173 24178
refl 24141
law 24180
subst 24143 24135 23993 24179 24181
+ 1 24138
= 24139 24183
= 24137 1
* 1 24101
+ 52 24186
* 5 24104
+ 24145 24188
= 24189 1
+ 1 24186
+ 5 24188
= 24192 8
* 5 24154
+ 23998 59
= 24194 24195
spec 74 1 3280
spec 73 10871 24197
spec 24196 384 24198
refl 24191
law 24200
subst 24193 24186 24108 24199 24201
+ 1 24188
= 24189 24203
spec 53 1 3280
refl 24187
law 24206
subst 24204 52 1 24205 24207
subst 24190 24191 24109 24202 24208
* 5 246
+ 24145 59
= 24210 24211
spec 73 51 24197
spec 24212 24101 24213
subst 24185 24187 24109 24209 24214
refl 24136
law 24216
subst 24184 24134 24109 24215 24217
subst 24140 24141 24110 24182 24218
* 13766 1
+ 59 70
= 24220 24221
spec 80 1 3280
spec 79 5 24223
spec 24222 24102 24224
subst 24107 24136 24110 24219 24225
subst 24107 24110 23996 24133 24226
* 13 22234
* 13766 22261
= 24229 24220
= 22261 1
+ 24101 51
+ 24104 51
= 24233 1
+ 10871 6745
+ 6658 246
+ 51 24154
= 24236 24237
+ 6664 8
+ 5 6685
= 24239 24240
all 24241
spec 34 10871 3280
spec 24242 51 24243
spec 24238 384 24244
+ 10871 6776
+ 653 51
+ 6658 24247
= 24248 24154
spec 13421 51 13422
refl 24246
law 24251
subst 24249 6776 6745 24250 24252
+ 24104 1
+ 6658 1555
= 24254 24255
+ 6664 5
+ 24257 1
= 24258 24239
all 24259
spec 23 10871 3280
spec 24260 384 24261
spec 24256 51 24262
subst 24234 24246 24235 24253 24263
subst 24234 24235 24102 24245 24264
s 24101
= 1 24233
+ 24101 0
s 24268
+ 24104 0
s 24270
= 24271 208
add0 24101
law 24273
refl 24269
law 24275
subst 24272 24268 24101 24274 24276
addS 24101 0
law 24278
subst 24234 24269 24266 24277 24279
refl 24232
law 24281
subst 24267 24232 24266 24280 24282
= 22261 208
= 22260 1
* 6743 384
* 6745 653
= 24287 1
+ 384 10871
spec 13421 10871 13422
+ 23652 10871
* 51 653
+ 24292 6658
+ 1 6658
= 24293 24294
spec 56 384 3280
refl 24291
law 24297
subst 24295 23652 384 24296 24298
* 6745 1
+ 55 1336
= 24300 24301
spec 15630 142 15631
spec 24302 384 24303
subst 24288 24291 24289 24299 24304
subst 24288 24289 24101 24290 24305
= 22260 12963
refl 22233
law 24308
subst 24307 702 6743 6795 24309
subst 24285 24286 24101 24306 24310
refl 22234
law 24312
subst 24284 22233 24101 24311 24313
subst 24231 24266 24232 24283 24314
subst 24231 24232 24102 24265 24315
refl 24228
law 24317
subst 24230 22234 24102 24316 24318
= 23962 22266
refl 23958
law 24321
subst 24320 8 13 13784 24322
subst 24100 24228 24103 24319 24323
subst 24100 24103 23996 24227 24324
refl 23959
law 24326
subst 24099 23958 23996 24325 24327
subst 23991 23997 23989 24098 24328
subst 23990 23959 23989 24329 24327
+ 23986 24109
+ 12940 142
+ 23999 24332
+ 17 24333
+ 24334 24112
= 24335 1
+ 12347 23985
+ 23982 24337
+ 1 24338
+ 5 24339
+ 991 24333
+ 23998 24341
+ 5 24342
+ 17 24343
= 24344 1
+ 5 24338
+ 1 24346
+ 17 24342
+ 5 24348
= 24349 8
= 24348 1
+ 5 24337
+ 23982 24352
+ 17 24341
+ 23998 24354
= 24355 24017
+ 17 24024
+ 991 25
= 24357 24358
+ 5 128
= 24051 24360
all 24361
spec 34 5 3280
spec 24362 12347 24363
spec 24359 23985 24364
refl 24353
law 24366
subst 24356 24352 23987 24365 24367
+ 17 24017
+ 23998 25
= 24369 24370
spec 24362 23982 24363
spec 24371 24337 24372
subst 24351 24353 23988 24368 24373
refl 24347
law 24375
subst 24350 24346 23988 24374 24376
spec 24362 1 24363
spec 32 24338 24378
subst 24345 24347 23989 24377 24379
+ 23985 24109
+ 5 24381
+ 24333 24112
+ 17 24383
= 24384 25
= 24383 1
+ 12347 23984
+ 23982 24387
+ 1 24388
+ 23983 24389
+ 991 24332
+ 23998 24391
+ 5 24392
+ 23999 24393
= 24394 1
+ 23983 24388
+ 1 24396
+ 23999 24392
+ 5 24398
= 24399 8
= 24398 1
+ 23983 24387
+ 23982 24402
+ 23999 24391
+ 23998 24404
= 24405 24017
+ 23999 24024
+ 23999 1
+ 991 24408
= 24407 24409
+ 24036 1
+ 5 24411
= 24039 24412
all 24413
spec 34 23983 3280
spec 24414 12347 24415
spec 24410 23984 24416
refl 24403
law 24418
subst 24406 24402 24337 24417 24419
+ 23999 24017
+ 23998 24408
= 24421 24422
spec 24414 23982 24415
spec 24423 24387 24424
subst 24401 24403 24338 24420 24425
refl 24397
law 24427
subst 24400 24396 24338 24426 24428
+ 23999 8
+ 5 24408
= 24430 24431
spec 24414 1 24415
spec 24432 24388 24433
subst 24395 24397 24339 24429 24434
+ 23984 24109
+ 23983 24436
+ 24332 24112
+ 23999 24438
= 24439 24408
= 24438 1
+ 12347 127
+ 23982 24442
+ 1 24443
+ 385 24444
+ 991 142
+ 23998 24446
+ 5 24447
+ 12940 24448
= 24449 1
+ 385 24443
+ 1 24451
+ 12940 24447
+ 5 24453
= 24454 8
= 24453 1
+ 385 24442
+ 23982 24457
+ 12940 24446
+ 23998 24459
= 24460 24017
+ 12940 24024
+ 991 24033
= 24462 24463
+ 13005 8
+ 13005 1
+ 5 24466
= 24465 24467
all 24468
spec 34 385 3280
spec 24469 12347 24470
spec 24464 127 24471
refl 24458
law 24473
subst 24461 24457 24387 24472 24474
+ 12940 24017
+ 23998 24033
= 24476 24477
spec 24469 23982 24470
spec 24478 24442 24479
subst 24456 24458 24388 24475 24480
refl 24452
law 24482
subst 24455 24451 24388 24481 24483
+ 12940 8
+ 5 24033
= 24485 24486
spec 24469 1 24470
spec 24487 24443 24488
subst 24450 24452 24389 24484 24489
+ 127 24109
+ 385 24491
+ 142 24112
+ 12940 24493
= 24494 24033
= 24493 1
+ 127 24108
+ 1 24497
+ 142 24111
+ 5 24499
= 24500 8
= 24499 1
+ 127 12347
+ 23982 24503
+ 142 991
+ 23998 24505
= 24506 24017
spec 12948 12347 12949
refl 24504
law 24509
subst 24507 24503 24442 24508 24510
+ 142 24017
+ 23998 143
= 24512 24513
+ 384 8
+ 5 1397
= 24515 24516
all 24517
spec 34 127 3280
spec 24518 23982 24519
spec 24514 12347 24520
subst 24502 24504 24443 24511 24521
refl 24498
law 24523
subst 24501 24497 24443 24522 24524
spec 24518 1 24519
spec 20260 24108 24526
subst 24496 24498 24444 24525 24527
refl 24492
law 24529
subst 24495 24491 24444 24528 24530
+ 24332 1
+ 12940 143
= 24532 24533
+ 13005 5
+ 24535 1
= 24536 24465
all 24537
spec 23 385 3280
spec 24538 127 24539
spec 24534 24109 24540
subst 24441 24492 24445 24531 24541
subst 24441 24445 24389 24490 24542
refl 24437
law 24544
subst 24440 24436 24389 24543 24545
+ 24333 1
+ 23999 24532
= 24547 24548
spec 24041 23984 24042
spec 24549 24109 24550
subst 24386 24437 24390 24546 24551
subst 24386 24390 24339 24435 24552
refl 24382
law 24554
subst 24385 24381 24339 24553 24555
+ 24334 1
+ 17 24547
= 24557 24558
spec 24053 23985 24054
spec 24559 24109 24560
subst 24336 24382 24340 24556 24561
subst 24336 24340 23989 24380 24562
+ 23986 22808
+ 24334 23974
= 24565 24557
= 23974 1
* 24102 1
* 24105 5
= 24569 1
* 24101 1
+ 55 24571
* 24104 5
+ 350 24573
= 24574 1
+ 1 24571
+ 5 24573
= 24577 8
= 24573 1
+ 19480 1336
* 6658 5
+ 24581 10946
= 24582 1
+ 23982 1336
+ 23998 10946
= 24585 24017
= 1606 12963
spec 66 384 3280
spec 24587 1 24588
refl 24584
law 24590
subst 24586 1336 12347 24589 24591
= 24582 14073
= 24581 1
* 142 12347
* 384 991
= 24596 1
* 5263 384
* 385 1
* 5 1336
= 24599 24600
spec 85 142 10111
spec 24601 384 24602
* 1480 384
* 2210 653
= 24605 12963
spec 19451 1 19452
refl 24604
law 24608
subst 24606 1480 5263 24607 24609
= 1 24605
spec 21020 1 21021
spec 10166 384 24612
subst 24611 24604 24595 24613 24609
subst 24597 24604 24598 24610 24614
subst 24597 24598 23982 24603 24615
* 384 10946
= 24617 1336
refl 19481
law 24619
subst 24618 1336 12347 24589 24620
* 6658 1
* 384 1606
= 24622 24623
spec 21020 384 21021
spec 24624 1 24625
subst 24594 19481 24595 24621 24626
subst 24594 24595 23982 24616 24627
refl 24580
law 24629
subst 24593 19480 23982 24628 24630
subst 24583 24584 24108 24592 24631
* 24104 1
+ 24622 1606
= 24633 24634
* 24257 1
* 6664 1
+ 24637 59
= 24636 24638
all 24639
spec 80 10871 3280
spec 24640 384 24641
spec 24635 1 24642
subst 24579 24580 24108 24632 24643
refl 24576
law 24645
subst 24578 24571 24108 24644 24646
+ 1 24573
= 24574 24648
refl 24572
law 24650
subst 24649 55 1 14680 24651
subst 24575 24576 24109 24647 24652
* 24105 1
+ 55 24633
= 24654 24655
spec 15630 24101 15631
spec 24656 1 24657
subst 24570 24572 24109 24653 24658
= 23974 64
subst 24660 22234 24102 24316 23977
subst 24567 24568 24109 24659 24661
refl 24564
law 24663
subst 24566 22808 24109 24662 24664
+ 1 23974
= 23980 24666
= 23971 1
= 23971 12277
= 23970 1
= 23970 70
refl 23965
law 24672
subst 24671 22234 24102 24316 24673
subst 24670 24135 23993 24179 24674
refl 23966
law 24676
subst 24669 23965 23993 24675 24677
subst 24668 24020 23986 24057 24678
+ 23966 22808
refl 24680
law 24681
subst 24667 23966 23986 24679 24682
subst 23981 24564 24331 24665 24683
subst 23981 24331 23989 24563 24684
subst 23981 23989 23959 24330 24685
subst 23973 22808 17 23979 24686
subst 23964 23966 653 23969 24687
mp 23960 23961 24688
intro 24689
mp 23957 3280 24690
intro 24691
gen 24692
mp 23951 3280 24693
intro 24694
dne 24695
mp 23948 3280 24696
intro 24697
gen 24698
mp 610 23944 24699
intro 24700
dne 24701
mp 624 23938 24702
intro 24703
intro 24704
intro 24705
gen 24706
gen 24707
gen 24708
gen 24709
gen 24710
mp 634 23931 24711
intro 24712
* 807 2337
+ 127 24714
= 24715 1
* 127 127
* 17 24717
* 1 24718
+ 17 2464
+ 5 24720
+ 24719 24721
+ 10100 24722
+ 10091 24723
+ 64 24724
* 5 2337
+ 24726 127
* 24727 702
+ 24728 17
= 1 24729
= 24729 1
+ 24719 24720
+ 10100 24732
+ 10091 24733
+ 64 24734
+ 24735 5
* 5 2459
* 142 142
* 127 24738
* 5 24739
+ 127 10102
+ 24740 24741
+ 10103 24742
+ 24737 24743
+ 10107 24744
+ 24745 17
= 24746 1
+ 24734 5
+ 64 24748
+ 24744 17
+ 10107 24750
+ 10107 1
= 24751 24752
= 24750 1
+ 24733 5
+ 10091 24755
+ 24743 17
+ 24737 24757
+ 24737 1
= 24758 24759
= 24757 1
+ 24732 5
+ 10100 24762
+ 24742 17
+ 10103 24764
+ 10103 1
= 24765 24766
= 24764 1
+ 24720 5
+ 24719 24769
+ 24741 17
+ 24740 24771
+ 24740 1
= 24772 24773
= 24771 1
+ 5 2464
+ 17 24776
+ 127 25
+ 17 128
= 24778 24779
spec 20261 5 20262
spec 24780 2464 24781
+ 2464 5
+ 17 24783
+ 10102 17
+ 127 24785
= 24786 128
+ 10102 1
+ 1 10102
= 24788 24789
spec 15 2464 3280
spec 24790 5 24791
refl 24784
law 24793
subst 24787 24783 24776 24792 24794
+ 24741 1
+ 127 24788
= 24796 24797
spec 20275 2464 20276
spec 24798 5 24799
subst 24775 24784 24777 24795 24800
subst 24775 24777 24721 24782 24801
refl 24770
law 24803
subst 24774 24769 24721 24802 24804
+ 24742 1
+ 24740 24796
= 24806 24807
* 384 384
* 142 24809
* 17 24810
+ 24811 5
+ 24812 1
+ 24811 8
= 24813 24814
all 24815
spec 23 24719 3280
spec 24816 24720 24817
spec 24808 5 24818
subst 24768 24770 24722 24805 24819
refl 24763
law 24821
subst 24767 24762 24722 24820 24822
+ 24743 1
+ 10103 24806
= 24824 24825
* 17 10871
+ 24827 5
+ 24828 1
+ 24827 8
= 24829 24830
all 24831
spec 23 10100 3280
spec 24832 24732 24833
spec 24826 5 24834
subst 24761 24763 24723 24823 24835
refl 24756
law 24837
subst 24760 24755 24723 24836 24838
+ 24744 1
+ 24737 24824
= 24840 24841
* 17 938
+ 24843 5
+ 24844 1
+ 24843 8
= 24845 24846
all 24847
spec 23 10091 3280
spec 24848 24733 24849
spec 24842 5 24850
subst 24754 24756 24724 24839 24851
refl 24749
law 24853
subst 24753 24748 24724 24852 24854
+ 24745 1
+ 10107 24840
= 24856 24857
+ 24783 1
+ 2464 8
= 24859 24860
all 24861
spec 23 64 3280
spec 24862 24734 24863
spec 24858 5 24864
subst 24747 24749 24725 24855 24865
= 24729 42
= 24728 1
+ 10100 17
+ 64 24869
* 24870 15603
+ 10103 127
+ 10107 24872
* 24873 6743
= 24874 1
+ 64 10091
+ 24876 24733
+ 10107 24737
+ 24878 1
+ 10107 24759
= 24879 24880
spec 24862 10091 24863
spec 24881 24733 24882
* 64 15603
* 24869 15603
+ 24884 24885
* 10107 6743
* 24872 6743
+ 24887 24888
= 24889 1
+ 24876 24885
+ 24878 24888
= 24892 24879
= 24888 1
+ 10100 24719
+ 24895 24720
+ 10103 24740
+ 24897 1
+ 10103 24773
= 24898 24899
spec 24832 24719 24833
spec 24900 24720 24901
* 10100 15603
* 17 15603
+ 24903 24904
* 10103 6743
* 127 6743
+ 24906 24907
= 24908 1
+ 24895 24904
+ 24897 24907
= 24911 24898
= 24907 1
+ 10639 2464
* 127 51
+ 24915 10102
= 24916 24789
refl 24914
law 24918
subst 24917 10639 17 10640 24919
* 127 246
+ 24915 302
= 24921 24922
* 142 8
+ 2242 1480
= 24924 24925
all 24926
spec 74 17 3280
spec 24927 51 24928
spec 24923 127 24929
subst 24913 24914 24720 24920 24930
refl 24910
law 24932
subst 24912 24904 24720 24931 24933
+ 1 24907
= 24908 24935
= 24906 1
* 10100 51
* 10100 127
+ 24938 24939
* 10103 51
* 10103 142
+ 24941 24942
= 24943 1
+ 10100 24939
+ 10103 24942
= 24946 24766
= 24942 1
* 2464 127
* 1 24949
* 10102 142
* 5 24951
= 24952 59
spec 11120 127 11121
refl 24950
law 24955
subst 24953 24949 24718 24954 24956
* 10103 1
* 5 11118
= 24958 24959
spec 85 2464 10111
spec 24960 127 24961
subst 24948 24950 24719 24957 24962
refl 24945
law 24964
subst 24947 24939 24719 24963 24965
+ 1 24942
= 24943 24967
spec 53 10100 3280
refl 24940
law 24970
subst 24968 24938 10100 24969 24971
subst 24944 24945 24895 24966 24972
* 10103 246
+ 24941 24958
= 24974 24975
* 24827 8
* 24827 5
* 24827 1
+ 24978 24979
= 24977 24980
all 24981
spec 74 10100 3280
spec 24982 51 24983
spec 24976 127 24984
subst 24937 24940 24895 24973 24985
refl 24905
law 24987
subst 24936 24903 24895 24986 24988
subst 24909 24910 24896 24934 24989
* 24872 1
+ 24958 302
= 24991 24992
* 24828 1
+ 24979 59
= 24994 24995
all 24996
spec 80 10100 3280
spec 24997 17 24998
spec 24993 15603 24999
subst 24894 24905 24896 24990 25000
subst 24894 24896 24733 24902 25001
refl 24891
law 25003
subst 24893 24885 24733 25002 25004
+ 1 24888
= 24889 25006
= 24887 1
* 64 51
* 64 127
+ 25009 25010
* 10107 51
* 10107 142
+ 25012 25013
= 25014 1
+ 64 25010
+ 10107 25013
= 25017 24752
spec 10110 127 10112
refl 25016
law 25020
subst 25018 25010 10091 25019 25021
+ 1 25013
= 25014 25023
spec 53 64 3280
refl 25011
law 25026
subst 25024 25009 64 25025 25027
subst 25015 25016 24876 25022 25028
* 10107 246
+ 25012 10108
= 25030 25031
* 2464 8
* 2464 5
+ 25034 11086
= 25033 25035
all 25036
spec 74 64 3280
spec 25037 51 25038
spec 25032 127 25039
subst 25008 25011 24876 25029 25040
refl 24886
law 25042
subst 25007 24884 24876 25041 25043
subst 24890 24891 24877 25005 25044
* 24873 1
+ 10108 24991
= 25046 25047
* 24783 1
+ 11086 59
= 25049 25050
all 25051
spec 80 64 3280
spec 25052 24869 25053
spec 25048 15603 25054
subst 24875 24886 24877 25045 25055
subst 24875 24877 24735 24883 25056
* 24870 258
* 24873 702
= 25059 25046
refl 25058
law 25061
subst 25060 258 15603 15652 25062
* 1 702
= 24728 25064
= 24727 1
+ 64 10100
+ 25067 17
+ 10107 10103
+ 25069 1
+ 10107 24766
= 25070 25071
spec 24862 10100 24863
spec 25072 17 25073
= 24727 13349
= 24726 1
* 1 24776
* 5 25
+ 10107 59
= 25078 25079
spec 73 5 24197
spec 25080 2464 25081
= 24726 59
= 2337 1
= 2337 42
refl 590
law 25086
subst 25085 502 2464 5266 25087
subst 25084 24783 24776 24792 25088
refl 593
law 25090
subst 25083 590 24776 25089 25091
subst 25076 25077 25067 25082 25092
refl 594
law 25094
subst 25075 593 25067 25093 25095
subst 25066 25068 24870 25074 25096
refl 595
law 25098
subst 25065 594 24870 25097 25099
subst 24868 25058 24871 25063 25100
subst 24868 24871 24735 25057 25101
refl 596
law 25103
subst 24867 595 24735 25102 25104
subst 24731 24736 24725 24866 25105
subst 24730 596 24725 25106 25104
+ 24719 24776
+ 10100 25108
+ 10091 25109
+ 64 25110
+ 17 25111
+ 17 10102
+ 24740 25113
+ 10103 25114
+ 24737 25115
+ 10107 25116
+ 127 25117
= 25118 1
+ 17 25110
+ 64 25120
+ 127 25116
+ 10107 25122
= 25123 24752
= 25122 1
+ 17 25109
+ 10091 25126
+ 127 25115
+ 24737 25128
= 25129 24759
= 25128 1
+ 17 25108
+ 10100 25132
+ 127 25114
+ 10103 25134
= 25135 24766
= 25134 1
+ 24719 24777
+ 127 25113
+ 24740 25139
= 25140 24773
refl 25138
law 25142
subst 25141 24777 24721 24782 25143
+ 127 24773
+ 24740 128
= 25145 25146
spec 20261 24719 20262
spec 25147 24776 25148
subst 25137 25138 24722 25144 25149
refl 25133
law 25151
subst 25136 25132 24722 25150 25152
+ 127 24766
+ 10103 128
= 25154 25155
spec 20261 10100 20262
spec 25156 25108 25157
subst 25131 25133 24723 25153 25158
refl 25127
law 25160
subst 25130 25126 24723 25159 25161
+ 127 24759
+ 24737 128
= 25163 25164
spec 20261 10091 20262
spec 25165 25109 25166
subst 25125 25127 24724 25162 25167
refl 25121
law 25169
subst 25124 25120 24724 25168 25170
+ 127 24752
+ 10107 128
= 25172 25173
spec 20261 64 20262
spec 25174 25110 25175
subst 25119 25121 24725 25171 25176
= 24715 128
= 24714 1
+ 1 1112
+ 51 25180
* 25181 24776
+ 5 10147
+ 51 25183
* 25184 25113
= 25185 1
+ 10091 24895
+ 64 25187
+ 24776 25188
+ 24737 24897
+ 10107 25190
+ 25113 25191
= 25192 1
+ 24719 2464
+ 10100 25194
+ 10091 25195
+ 64 25196
+ 5 25197
+ 24740 10102
+ 10103 25199
+ 24737 25200
+ 10107 25201
+ 17 25202
= 25203 1
+ 5 25196
+ 64 25205
+ 17 25201
+ 10107 25207
= 25208 24752
= 25207 1
+ 5 25195
+ 10091 25211
+ 17 25200
+ 24737 25213
= 25214 24759
= 25213 1
+ 5 25194
+ 10100 25217
+ 17 25199
+ 10103 25219
= 25220 24766
+ 17 24773
+ 24740 25
= 25222 25223
spec 24362 24719 24363
spec 25224 2464 25225
refl 25218
law 25227
subst 25221 25217 25108 25226 25228
+ 17 24766
+ 10103 25
= 25230 25231
spec 24362 10100 24363
spec 25232 25194 25233
subst 25216 25218 25109 25229 25234
refl 25212
law 25236
subst 25215 25211 25109 25235 25237
+ 17 24759
+ 24737 25
= 25239 25240
spec 24362 10091 24363
spec 25241 25195 25242
subst 25210 25212 25110 25238 25243
refl 25206
law 25245
subst 25209 25205 25110 25244 25246
+ 17 24752
+ 10107 25
= 25248 25249
spec 24362 64 24363
spec 25250 25196 25251
subst 25204 25206 25111 25247 25252
+ 2464 25188
+ 5 25254
+ 10102 25191
+ 17 25256
= 25257 25
= 25256 1
+ 2464 25187
+ 64 25260
+ 10102 25190
+ 10107 25262
= 25263 24752
= 25262 1
+ 2464 24895
+ 10091 25266
+ 10102 24897
+ 24737 25268
= 25269 24759
= 25268 1
+ 2464 24719
+ 10100 25272
+ 10102 24740
+ 10103 25274
= 25275 24766
spec 24790 24719 24791
refl 25273
law 25278
subst 25276 25272 25194 25277 25279
+ 10102 24766
+ 10103 24788
= 25281 25282
+ 10871 8
+ 10871 1
+ 5 25285
= 25284 25286
all 25287
spec 34 2464 3280
spec 25288 10100 25289
spec 25283 24719 25290
subst 25271 25273 25195 25280 25291
refl 25267
law 25293
subst 25270 25266 25195 25292 25294
+ 10102 24759
+ 24737 24788
= 25296 25297
spec 25288 10091 25289
spec 25298 24895 25299
subst 25265 25267 25196 25295 25300
refl 25261
law 25302
subst 25264 25260 25196 25301 25303
+ 10102 24752
+ 10107 24788
= 25305 25306
spec 25288 64 25289
spec 25307 25187 25308
subst 25259 25261 25197 25304 25309
refl 25255
law 25311
subst 25258 25254 25197 25310 25312
+ 25113 1
+ 17 24788
= 25314 25315
spec 24053 2464 24054
spec 25316 25188 25317
subst 25193 25255 25198 25313 25318
subst 25193 25198 25111 25253 25319
* 51 24776
* 25180 24776
+ 25321 25322
* 51 25113
* 25183 25113
+ 25324 25325
= 25326 1
+ 24776 25322
+ 25113 25325
= 25329 25314
= 25325 1
+ 10091 24719
+ 25067 25332
+ 24737 24740
+ 25069 25334
= 25335 1
+ 10100 25332
+ 64 25337
+ 10103 25334
+ 10107 25339
= 25340 24752
+ 10103 24759
+ 24737 24766
= 25342 25343
+ 24827 1
+ 5 25345
= 24830 25346
all 25347
spec 34 10100 3280
spec 25348 10091 25349
spec 25344 24719 25350
refl 25338
law 25352
subst 25341 25337 25187 25351 25353
spec 25072 25332 25073
subst 25336 25338 25188 25354 25355
* 1112 24776
+ 25077 25357
* 5 25113
* 10147 25113
+ 25359 25360
= 25361 1
+ 25067 25357
+ 25069 25360
= 25364 25070
= 25360 1
* 1112 5
* 1112 2464
+ 25367 25368
* 10147 17
* 10147 10102
+ 25370 25371
= 25372 1
+ 10091 25368
+ 24737 25371
= 25375 24759
= 25371 1
* 127 2464
* 1 25378
* 142 10102
* 5 25380
= 25381 59
= 25380 1
* 502 127
* 2336 142
= 25385 5263
refl 25384
law 25387
subst 25386 502 2464 5266 25388
= 1 25385
* 142 302
= 11067 25391
spec 10167 17 10168
spec 25392 127 25393
subst 25390 25384 25378 25394 25388
subst 25383 25384 24949 25389 25395
subst 25383 24949 24718 24954 25396
refl 25379
law 25398
subst 25382 25378 24718 25397 25399
spec 10150 2464 10151
subst 25377 25379 24719 25400 25401
refl 25374
law 25403
subst 25376 25368 24719 25402 25404
+ 1 25371
= 25372 25406
= 25370 1
* 5 161
= 25409 59
refl 9088
law 25411
subst 25410 163 10081 15468 25412
spec 10150 5 10151
subst 25408 9088 10091 25413 25414
refl 25369
law 25416
subst 25407 25367 10091 25415 25417
subst 25373 25374 25332 25405 25418
* 10147 25
+ 25370 10148
= 25420 25421
* 2454 8
* 2454 5
* 2454 1
+ 25424 25425
= 25423 25426
all 25427
spec 74 1112 3280
spec 25428 5 25429
spec 25422 2464 25430
subst 25366 25369 25332 25419 25431
refl 25363
law 25433
subst 25365 25357 25332 25432 25434
+ 1 25360
= 25361 25436
refl 25358
law 25438
subst 25437 25077 25067 25082 25439
subst 25362 25363 25333 25435 25440
* 25183 1
+ 59 10148
= 25442 25443
spec 79 1112 24223
spec 25444 24776 25445
subst 25331 25358 25333 25441 25446
subst 25331 25333 25188 25356 25447
refl 25328
law 25449
subst 25330 25322 25188 25448 25450
+ 1 25325
= 25326 25452
= 25324 1
* 51 2464
+ 350 25455
* 51 10102
+ 7346 25457
= 25458 1
+ 5 25455
+ 17 25457
= 25461 25
spec 56 2464 3280
refl 25460
law 25464
subst 25462 25455 2464 25463 25465
+ 1 25457
= 25458 25467
refl 25456
law 25469
subst 25468 350 5 15618 25470
subst 25459 25460 24776 25466 25471
* 51 25
+ 7346 55
= 25473 25474
* 51 8
+ 350 55
= 25476 25477
all 25478
spec 74 51 3280
spec 25479 5 25480
spec 25475 2464 25481
subst 25454 25456 24776 25472 25482
refl 25323
law 25484
subst 25453 25321 24776 25483 25485
subst 25327 25328 25189 25451 25486
* 25184 1
+ 55 25442
= 25488 25489
spec 15630 25180 15631
spec 25490 24776 25491
subst 25186 25323 25189 25487 25492
subst 25186 25189 25111 25320 25493
* 25181 590
* 25184 2337
= 25496 25488
refl 25495
law 25498
subst 25497 590 24776 25089 25499
* 1 2337
= 24714 25501
= 807 1
+ 25180 51
+ 25183 51
= 25505 1
+ 51 1112
+ 1 25507
+ 5 246
+ 51 8
= 25509 25510
spec 34 1 3280
spec 33 51 25512
spec 25511 1112 25513
+ 1112 51
+ 1 25515
+ 10147 51
+ 5 25517
= 25518 8
+ 10147 1
+ 1 10147
= 25520 25521
spec 15 1112 3280
spec 25522 51 25523
refl 25516
law 25525
subst 25519 25515 25507 25524 25526
+ 25183 1
+ 5 25520
= 25528 25529
spec 22 1112 24095
spec 25530 51 25531
subst 25506 25516 25508 25527 25532
subst 25506 25508 25181 25514 25533
s 25180
= 1 25505
+ 25180 0
s 25537
+ 25183 0
s 25539
= 25540 208
add0 25180
law 25542
refl 25538
law 25544
subst 25541 25537 25180 25543 25545
addS 25180 0
law 25547
subst 25506 25538 25535 25546 25548
refl 25504
law 25550
subst 25536 25504 25535 25549 25551
= 807 208
= 709 1
* 15603 1
* 6743 5
= 25556 1
+ 55 302
+ 350 2242
= 25559 1
+ 1 302
+ 5 2242
= 25562 8
refl 25561
law 25564
subst 25563 302 1112 10156 25565
+ 1 2242
= 25559 25567
refl 25558
law 25569
subst 25568 55 1 14680 25570
subst 25560 25561 25180 25566 25571
spec 15625 1 15632
subst 25557 25558 25180 25572 25573
= 709 64
refl 263
law 25576
subst 25575 258 15603 15652 25577
subst 25554 25555 25180 25574 25578
refl 589
law 25580
subst 25553 263 25180 25579 25581
subst 25503 25535 25504 25552 25582
subst 25503 25504 25181 25534 25583
refl 591
law 25585
subst 25502 589 25181 25584 25586
subst 25179 25495 25182 25500 25587
subst 25179 25182 25111 25494 25588
refl 592
law 25590
subst 25178 591 25111 25589 25591
subst 24716 25112 24725 25177 25592
subst 24716 24725 596 25107 25593
gen 25594
gen 25595
gen 25596
gen 25597
mp 601 24713 25598
intro 25599
imp 280 23539
all 25601
imp 25602 89
all 25603
imp 25604 89
imp 219 25605
all 25606
spec 25606 1 3280
mp 107 25608 14884
intro 25609
imp 262 23539
all 25611
imp 25612 89
all 25613
imp 25614 89
imp 330 25615
imp 25606 25616
all 25617
imp 14596 579
all 25619
imp 25620 89
all 25621
imp 25622 89
imp 112 25623
ind 25606
s 12172
* 25626 1
* 370 0
s 25628
= 25627 25629
imp 25630 89
all 25631
imp 25632 89
imp 14596 25633
all 25634
spec 25621 0 3280
mp 25635 25636 14610
intro 25637
intro 25638
mp 25624 25625 25639
spec 22767 5 22768
mp 117 25641 22770
mp 330 25642 3280
mp 219 3280 25643
* 22261 17
s 25645
= 23549 25646
imp 25647 89
all 25648
imp 25649 89
imp 11267 25650
all 25651
imp 25652 89
all 25653
imp 25654 89
* 533 5
= 25656 23730
imp 25657 89
all 25658
imp 25659 89
imp 25660 89
all 25661
* 655 5
= 25663 23741
imp 25664 89
all 25665
imp 25666 89
imp 25667 89
all 25668
imp 25669 89
imp 2304 25670
imp 23682 25671
imp 22259 25672
imp 11322 25673
imp 12162 2826
imp 250 25675
all 25676
* 826 5
s 23766
= 25678 25679
imp 25680 89
all 25681
imp 25682 89
imp 25683 89
all 25684
imp 25685 89
imp 330 25686
imp 11254 25687
imp 25677 25688
imp 11351 25689
all 25690
imp 517 2546
imp 250 25692
all 25693
* 859 5
* 21577 1
s 25696
= 25695 25697
imp 25698 89
all 25699
imp 25700 89
imp 25701 89
all 25702
imp 25703 89
imp 330 25704
imp 528 25705
imp 25694 25706
imp 9797 25707
all 25708
all 25709
spec 549 127 3280
spec 25710 17 25711
spec 25691 17 25712
spec 25674 5 25713
mp 513 25714 3280
mp 524 25715 3280
spec 107 17 3280
mp 11152 25716 25717
mp 881 25718 3280
= 7 704
imp 25720 89
all 25721
imp 25722 89
* 23871 17
s 25724
= 23899 25725
imp 25726 89
all 25727
imp 25728 89
imp 25723 25729
all 25730
imp 25731 89
all 25732
imp 25733 89
= 7 930
imp 25735 89
all 25736
imp 25737 89
* 22518 1
* 22549 17
s 25740
= 25739 25741
imp 25742 89
all 25743
imp 25744 89
imp 25738 25745
all 25746
imp 25747 89
all 25748
imp 25749 89
* 142 25725
+ 25751 17
* 23871 25752
s 25753
= 23899 25754
imp 25755 89
all 25756
imp 25757 89
imp 25723 25758
all 25759
* 17 23730
+ 25761 1
spec 25748 25762 3280
* 859 1
= 25764 5
imp 25765 89
all 25766
imp 25767 89
s 23974
* 23598 25769
* 127 25769
+ 25771 5
* 22261 25772
s 25773
= 1 25754
* 23871 1
s 25776
* 142 25777
+ 25778 1
* 23871 25779
s 25780
* 23873 25777
= 25781 25782
* 22549 1
s 25784
* 5 25785
+ 25786 1
* 22549 25787
s 25788
* 22549 5
s 25790
* 25791 25785
= 25789 25792
all 25793
spec 560 22261 3280
spec 25794 127 25795
spec 25783 5 25796
refl 25774
law 25798
subst 25775 25774 25770 25797 25799
imp 1889 89
* 23873 25725
= 23899 25802
imp 25803 89
all 25804
imp 25805 89
* 22549 384
s 25807
= 25764 25808
imp 25809 89
all 25810
imp 25811 89
* 25808 5
= 25764 25813
imp 25814 89
all 25815
imp 25816 89
imp 25812 25817
= 23823 17
imp 25819 89
all 25820
imp 25821 89
= 23823 69
imp 25823 89
all 25824
imp 25825 89
imp 25822 25826
all 25827
* 208 653
s 25829
spec 439 25830 3280
spec 25828 23598 25831
spec 25818 25769 25832
= 25739 25808
imp 25834 89
all 25835
imp 25836 89
imp 11713 25837
spec 25838 1 3280
spec 224 142 23493
spec 441 142 11268
mp 25723 25841 3280
mp 18149 25840 25842
mp 25801 25843 3280
mp 2345 25839 25844
mp 23903 25833 25845
mp 25806 3280 25846
intro 25847
* 22549 127
s 25849
* 25808 25850
= 25739 25851
imp 25852 89
all 25853
imp 25854 89
subst 5883 1 142 3280 6040
* 930 831
s 25857
* 25858 1
= 25859 5
imp 25860 89
all 25861
imp 25862 89
* 25769 23598
= 1 25802
* 23873 1
* 1 23873
= 25866 25867
spec 66 23598 3280
spec 25868 25769 25869
refl 25770
law 25871
subst 25865 25770 25864 25870 25872
* 21547 1
= 25874 25725
imp 25875 89
all 25876
imp 25877 89
= 25859 25850
imp 25879 89
all 25880
imp 25881 89
* 25850 5
= 25859 25883
imp 25884 89
all 25885
imp 25886 89
imp 25882 25887
* 1349 864
s 25889
* 25890 1
= 25891 17
imp 25892 89
all 25893
imp 25894 89
= 25891 69
imp 25896 89
all 25897
imp 25898 89
imp 25895 25899
all 25900
spec 439 21518 3280
spec 25901 25769 25902
spec 25888 23598 25903
* 21518 17
= 25905 25769
spec 25876 17 3280
mp 25906 25907 3280
intro 25908
mp 25878 25904 25909
subst 25863 25864 25770 25873 25910
subst 25855 142 1 25856 25911
mp 25806 3280 25912
intro 25913
mp 25801 25848 25914
intro 25915
dne 25916
subst 25768 25770 25774 25800 25917
intro 25918
gen 25919
mp 25760 25763 25920
intro 25921
mp 25750 3280 25922
intro 25923
gen 25924
mp 25659 3280 25925
intro 25926
dne 25927
mp 25734 3280 25928
intro 25929
gen 25930
mp 25662 25719 25931
intro 25932
dne 25933
mp 25655 3280 25934
intro 25935
gen 25936
mp 25604 25644 25937
intro 25938
dne 25939
intro 25940
intro 25941
gen 25942
mp 25618 25640 25943
mp 25607 25610 25944
intro 25945
intro 25946
gen 25947
gen 25948
mp 588 25600 25949
intro 25950
* 17 15424
+ 25952 5
* 127 25953
s 25954
= 25955 1
* 17 17
* 5 25957
* 1 25958
+ 1432 10107
+ 25959 25960
+ 51 25961
s 502
* 25963 15424
= 1 25964
= 25964 1
+ 51 10107
+ 51 1432
* 25967 25968
+ 51 2464
* 25970 15458
= 25971 1
+ 25959 10107
+ 25968 25973
* 5 24718
+ 25975 2464
+ 15458 25976
= 25977 1
+ 1432 25973
+ 51 25979
+ 10081 25976
+ 51 25981
= 25982 246
+ 25975 1
+ 10081 25984
+ 10081 1
+ 25975 25986
= 25985 25987
+ 2459 8
+ 5 15462
= 25989 25990
all 25991
spec 34 1432 3280
spec 25992 25959 25993
spec 25988 10107 25994
refl 25980
law 25996
subst 25983 25979 25961 25995 25997
+ 15458 1
+ 51 25986
= 25999 26000
+ 15626 1
= 26002 25510
all 26003
spec 23 51 3280
spec 26004 1432 26005
spec 26001 25973 26006
subst 25978 25980 25962 25998 26007
* 51 25968
* 10107 25968
+ 26009 26010
* 51 15458
* 2464 15458
+ 26012 26013
= 26014 1
+ 25968 26010
+ 15458 26013
= 26017 25999
= 26013 1
+ 10107 25959
+ 2464 1
+ 1 2464
= 26021 26022
spec 15 10107 3280
spec 26023 25959 26024
* 10107 1432
+ 25012 26026
* 2464 51
* 2464 10081
+ 26028 26029
= 26030 1
+ 10107 26026
+ 2464 26029
= 26033 26021
= 26029 1
* 1 25957
* 5 26036
* 5 24717
* 17 26038
= 26039 1
* 64 25957
spec 10110 25957 10112
* 59 25957
* 69 24717
* 1 24717
= 26044 26045
refl 26043
law 26047
subst 26046 59 64 10120 26048
= 1 26044
spec 84 25957 10130
subst 26050 26043 26037 26051 26048
subst 26040 26043 26041 26049 26052
subst 26040 26041 25959 26042 26053
* 17 1432
* 5 26055
* 127 10081
* 17 26057
= 26058 70
= 26057 1
* 1432 17
spec 11095 17 11096
* 70 17
* 163 127
= 26064 1112
refl 26063
law 26066
subst 26065 70 1432 10725 26067
= 1 26064
spec 10127 17 11107
subst 26069 26063 26055 26070 26067
subst 26060 26063 26061 26068 26071
subst 26060 26061 26036 26062 26072
refl 26056
law 26074
subst 26059 26055 26036 26073 26075
spec 13079 1432 13080
subst 26035 26056 26037 26076 26077
subst 26035 26037 25959 26054 26078
refl 26032
law 26080
subst 26034 26026 25959 26079 26081
+ 1 26029
= 26030 26083
spec 53 10107 3280
refl 26027
law 26086
subst 26084 25012 10107 26085 26087
subst 26031 26032 26020 26082 26088
* 2464 246
+ 26028 11086
= 26090 26091
* 10102 8
+ 11087 11118
= 26093 26094
all 26095
spec 74 10107 3280
spec 26096 51 26097
spec 26092 1432 26098
subst 26019 26027 26020 26089 26099
subst 26019 26020 25973 26025 26100
refl 26016
law 26102
subst 26018 26010 25973 26101 26103
+ 1 26013
= 26014 26105
= 26012 1
* 51 1432
+ 16716 26108
* 51 10081
+ 16716 26110
= 26111 1
+ 51 26108
+ 51 26110
= 26114 246
spec 56 1432 3280
refl 26113
law 26117
subst 26115 26108 1432 26116 26118
+ 1 26110
= 26111 26120
refl 26109
law 26122
subst 26121 16716 51 16796 26123
subst 26112 26113 25968 26119 26124
* 51 246
+ 16716 55
= 26126 26127
spec 25479 51 25480
spec 26128 1432 26129
subst 26107 26109 25968 26125 26130
refl 26011
law 26132
subst 26106 26009 25968 26131 26133
subst 26015 26016 25974 26104 26134
* 25970 1
+ 55 11086
= 26136 26137
spec 15630 10107 15631
spec 26138 25968 26139
subst 25972 26011 25974 26135 26140
subst 25972 25974 25962 26008 26141
* 25967 551
* 25970 15424
= 26144 26136
= 15424 1
+ 1432 51
+ 1 10081
= 25986 26148
spec 15 1432 3280
spec 26149 51 26150
s 1432
= 1 15461
= 15461 1
+ 1432 0
s 26155
= 15479 208
add0 1432
law 26158
refl 26156
law 26160
subst 26157 26155 1432 26159 26161
addS 1432 0
law 26163
subst 26154 26156 26152 26162 26164
refl 26147
law 26166
subst 26153 26147 26152 26165 26167
= 15424 208
refl 551
law 26170
subst 26169 70 1432 10725 26171
subst 26146 26152 26147 26168 26172
subst 26146 26147 25968 26151 26173
refl 26143
law 26175
subst 26145 551 25968 26174 26176
* 1 15424
= 25964 26178
= 25963 1
+ 10107 51
spec 26023 51 26024
s 10107
+ 2464 51
= 1 26184
= 26184 1
+ 10107 0
s 26187
s 5270
= 26189 208
add0 10107
law 26191
refl 26188
law 26193
subst 26190 26187 10107 26192 26194
addS 10107 0
law 26196
subst 26186 26188 26183 26195 26197
refl 26181
law 26199
subst 26185 26181 26183 26198 26200
= 25963 208
refl 556
law 26203
subst 26202 69 10107 10613 26204
subst 26180 26183 26181 26201 26205
subst 26180 26181 25967 26182 26206
refl 557
law 26208
subst 26179 556 25967 26207 26209
subst 25966 26143 25969 26177 26210
subst 25966 25969 25962 26142 26211
subst 25965 557 25962 26212 26209
+ 25961 51
+ 10081 2464
+ 25975 26215
+ 26216 51
= 26217 1
+ 51 25960
+ 25959 26219
+ 25975 246
+ 51 25984
= 26221 26222
* 17 24739
+ 26224 8
+ 26224 1
+ 5 26226
= 26225 26227
all 26228
spec 34 25959 3280
spec 26229 51 26230
spec 26223 25960 26231
+ 25960 51
+ 25959 26233
+ 26215 51
+ 25975 26235
= 26236 25984
= 26235 1
+ 1432 25967
+ 10081 246
= 26240 26000
spec 25992 51 25993
spec 26241 10107 26242
+ 1432 26181
+ 10081 26184
= 26245 25986
refl 26244
law 26247
subst 26246 26181 25967 26182 26248
+ 26215 1
+ 10081 26021
= 26250 26251
+ 2459 5
+ 26253 1
= 26254 25989
all 26255
spec 23 1432 3280
spec 26256 10107 26257
spec 26252 51 26258
subst 26238 26244 26239 26249 26259
subst 26238 26239 26219 26243 26260
refl 26234
law 26262
subst 26237 26233 26219 26261 26263
+ 26216 1
+ 25975 26250
= 26265 26266
+ 26224 5
+ 26268 1
= 26269 26225
all 26270
spec 23 25959 3280
spec 26271 25960 26272
spec 26267 51 26273
subst 26218 26234 26220 26264 26274
subst 26218 26220 25962 26232 26275
s 25961
= 1 26217
+ 25961 0
s 26279
+ 26216 0
s 26281
= 26282 208
add0 25961
law 26284
refl 26280
law 26286
subst 26283 26279 25961 26285 26287
addS 25961 0
law 26289
subst 26218 26280 26277 26288 26290
refl 26214
law 26292
subst 26278 26214 26277 26291 26293
= 25955 208
= 25954 1
* 1 10107
+ 26297 5
+ 1 26298
* 17 26299
+ 10097 17
+ 5 26301
* 127 26302
= 26303 1
* 17 26298
+ 70 26305
* 127 26301
+ 163 26307
= 26308 1
+ 1432 26305
+ 10081 26307
= 26311 25986
= 26307 1
* 17 26297
+ 26314 69
* 127 10097
+ 26316 502
= 26317 1
+ 25959 69
+ 25975 502
= 26320 25984
refl 26319
law 26322
subst 26321 69 10107 10613 26323
+ 1 502
= 26317 26325
= 26316 1
* 17 10107
* 1 26328
* 5 25378
= 26330 59
= 25378 1
* 10107 17
spec 13079 17 13080
* 69 17
= 25384 1112
refl 26335
law 26337
subst 26336 69 10107 10613 26338
= 1 25384
spec 13089 17 13090
subst 26340 26335 26328 26341 26338
subst 26332 26335 26333 26339 26342
subst 26332 26333 25958 26334 26343
refl 26329
law 26345
subst 26331 26328 25958 26344 26346
* 1432 10107
spec 11095 10107 11096
* 70 10107
* 163 2464
= 26351 10100
refl 26350
law 26353
subst 26352 70 1432 10725 26354
= 1 26351
spec 10127 10107 11107
subst 26356 26350 26314 26357 26354
subst 26327 26350 26348 26355 26358
subst 26327 26348 26329 26349 26359
subst 26327 26329 25959 26347 26360
refl 26315
law 26362
subst 26326 26314 25959 26361 26363
subst 26318 26319 25973 26324 26364
+ 10097 1
* 127 26366
+ 26316 302
= 26367 26368
spec 24927 26297 24928
spec 26369 5 26370
subst 26313 26315 25973 26365 26371
refl 26310
law 26373
subst 26312 26305 25973 26372 26374
+ 1 26307
= 26308 26376
refl 26306
law 26378
subst 26377 70 1432 10725 26379
subst 26309 26310 25979 26375 26380
spec 24927 1 24928
spec 24160 26298 26382
subst 26304 26306 25979 26381 26383
subst 26304 25979 25961 25995 26384
= 25954 302
= 25953 1
+ 26298 1
+ 26301 5
= 26389 1
+ 26297 13
+ 10097 8
+ 5 26366
= 26392 26393
* 17 10102
+ 26395 8
+ 26395 1
+ 5 26397
= 26396 26398
all 26399
spec 34 26297 3280
spec 26400 1 26401
spec 26394 5 26402
+ 26297 8
+ 10097 18
= 26405 26366
refl 26404
law 26407
subst 26406 8 13 13784 26408
+ 26301 1
+ 10097 25
= 26410 26411
+ 26395 5
+ 26413 1
= 26414 26396
all 26415
spec 23 26297 3280
spec 26416 5 26417
spec 26412 1 26418
subst 26390 26404 26391 26409 26419
subst 26390 26391 26299 26403 26420
= 25953 13
= 25952 1
* 5 25968
* 17 15458
= 26425 1
+ 5 26297
spec 11784 26297 11785
* 5 1432
+ 24145 26429
* 17 10081
+ 10639 26431
= 26432 1
+ 5 26429
+ 17 26431
= 26435 25
= 26431 1
* 64 17
spec 10110 17 10112
* 59 17
* 69 127
= 26441 1112
refl 26440
law 26443
subst 26442 59 64 10120 26444
= 1 26441
spec 84 17 10130
subst 26446 26440 26429 26447 26444
subst 26437 26440 26438 26445 26448
subst 26437 26438 26297 26439 26449
refl 26434
law 26451
subst 26436 26429 26297 26450 26452
+ 1 26431
= 26432 26454
refl 26430
law 26456
subst 26455 24145 5 19979 26457
subst 26433 26434 26427 26453 26458
spec 24176 1432 24177
subst 26426 26430 26427 26459 26460
subst 26426 26427 26298 26428 26461
= 25952 70
refl 552
law 26464
subst 26463 551 25968 26174 26465
subst 26423 26424 26298 26462 26466
refl 553
law 26468
subst 26422 552 26298 26467 26469
subst 26387 26388 26299 26421 26470
refl 554
law 26472
subst 26386 553 26299 26471 26473
subst 26296 26300 25961 26385 26474
refl 555
law 26476
subst 26295 554 25961 26475 26477
subst 25956 26277 26214 26294 26478
subst 25956 26214 25962 26276 26479
subst 25956 25962 557 26213 26480
gen 26481
gen 26482
gen 26483
mp 561 25951 26484
intro 26485
* 16132 5
* 21518 1
s 26488
= 26487 26489
imp 26490 89
all 26491
imp 26492 89
imp 26493 89
all 26494
imp 26495 89
= 58 384
imp 26497 89
all 26498
spec 22258 208 3280
spec 256 1 3280
mp 256 26500 26501
= 128 142
imp 26503 89
all 26504
imp 26505 89
spec 6899 127 6912
+ 208 5
= 26508 17
spec 278 5 3280
+ 6 17
= 26511 1
+ 51 13
+ 183 5
= 1 26514
= 26514 1
+ 20215 5
= 26517 1
+ 51 18
= 26519 246
refl 25510
law 26521
subst 26520 8 13 13784 26522
+ 20215 1
+ 51 25
= 26524 26525
spec 26004 5 26005
spec 26526 1 26527
subst 26518 25510 26513 26523 26528
= 26514 13
= 183 1
spec 11784 51 11785
= 1 20229
= 20229 1
= 20233 208
refl 14779
law 26536
subst 26535 12864 5 12866 26537
addS 5 0
law 26539
subst 26534 14779 6 26538 26540
refl 14775
law 26542
subst 26533 14775 6 26541 26543
subst 26531 14775 15626 26532 26544
refl 7
law 26546
subst 26530 6 15626 26545 26547
subst 26516 26002 26513 26529 26548
subst 26515 7 26513 26549 26547
+ 246 5
spec 26004 1 26005
spec 26003 5 26552
= 26511 42
refl 26508
law 26555
subst 26554 208 246 14799 26556
subst 26512 26551 26513 26553 26557
subst 26512 26513 7 26550 26558
subst 26512 7 17 3280 26559
mp 26509 26510 26560
intro 26561
mp 280 26507 26562
mp 26506 26563 3280
mp 2304 26502 26564
* 22400 5
s 25874
= 26566 26567
imp 26568 89
all 26569
imp 26570 89
imp 26571 89
all 26572
imp 26573 89
* 16132 1
* 16131 16131
* 16131 26576
s 26577
= 26575 26578
imp 26579 89
all 26580
= 246 16131
imp 26582 89
all 26583
imp 26584 89
spec 500 529 3280
spec 8385 384 8386
mp 8375 26587 8388
mp 11351 26588 3280
mp 26585 26586 26589
* 704 831
s 26591
* 26592 5
s 25859
= 26593 26594
imp 26595 89
all 26596
imp 26597 89
imp 26598 89
all 26599
imp 26600 89
* 702 22399
* 15384 26602
+ 26603 5
* 22400 26604
= 26605 26567
imp 26606 89
all 26607
imp 26608 89
* 258 16131
* 12196 26610
+ 26611 1
spec 26599 26612 3280
* 16132 26612
* 21518 26611
s 26615
= 26614 26616
spec 26607 26611 3280
= 26605 1
* 16132 26611
+ 26620 26575
* 22400 26603
+ 26622 26566
= 26623 1
+ 26620 26578
* 22399 22399
* 22399 26626
s 26627
+ 26622 26628
= 26629 1
* 654 26611
s 26631
+ 26620 26632
* 21456 26603
s 26634
+ 26622 26635
= 26636 1
+ 16132 654
* 26638 26611
s 26639
+ 22400 21456
* 26641 26603
s 26642
* 1 26603
s 26644
= 26643 26645
= 1 21547
= 21547 1
+ 258 183
* 26649 653
s 26650
+ 702 258
* 26652 660
s 26653
= 26654 1
+ 16131 654
s 26656
= 1 26641
+ 22400 1
+ 22399 1
s 26660
= 26659 26661
spec 11 16131 3280
spec 26662 654 26663
refl 26638
law 26665
subst 26658 26638 26657 26664 26666
= 26654 208
* 26652 1
+ 712 263
= 26669 26670
+ 704 5
* 26672 1
+ 17189 59
= 26673 26674
all 26675
spec 80 258 3280
spec 26676 183 26677
spec 26671 653 26678
refl 26651
law 26680
subst 26668 26650 26656 26679 26681
subst 26655 26657 26638 26667 26682
s 6729
= 21547 26684
+ 258 17
s 26686
= 1 26652
addS 258 17
law 26689
refl 26649
law 26691
subst 26688 26649 26687 26690 26692
= 704 208
+ 702 127
= 1 26695
refl 26686
law 26697
subst 26696 26686 142 3280 26698
refl 702
law 26700
subst 26694 142 26686 26699 26701
subst 6771 26687 26649 26693 26702
refl 21518
law 26704
subst 26685 702 26649 26703 26705
subst 26648 26651 26638 26683 26706
subst 26647 21518 26638 26707 26705
refl 26640
law 26709
subst 26646 26638 21518 26708 26710
+ 26620 26631
s 26712
+ 26622 26634
s 26714
= 26715 208
= 1 26642
* 26641 1
* 22400 1
* 21456 1
+ 26719 26720
= 26718 26721
+ 26592 5
* 26723 1
* 26592 1
+ 26725 59
= 26724 26726
all 26727
spec 80 16132 3280
spec 26728 654 26729
spec 26722 26611 26730
refl 26639
law 26732
subst 26717 26639 26712 26731 26733
refl 26713
law 26735
subst 26716 26712 26639 26734 26736
addS 26620 26631
law 26738
subst 26637 26713 26640 26737 26739
subst 26637 26640 26616 26711 26740
+ 26622 208
= 26629 26742
= 1 26634
= 26634 1
* 183 12196
* 653 26610
* 26746 26747
* 660 26602
* 1 26749
= 26750 26627
* 258 15384
= 1 26752
= 26752 1
* 258 1788
* 702 15877
= 26756 712
refl 26755
law 26758
subst 26757 1788 653 3280 26759
+ 10097 10081
+ 10107 26761
+ 5 26762
= 1 26756
= 26756 1
+ 5 10107
* 15603 26766
* 6743 24720
= 26768 1
+ 26766 26761
+ 24720 1
+ 17 26021
= 26771 26772
spec 24053 10107 24054
spec 26773 26761 26774
* 51 26766
* 127 26766
+ 26776 26777
* 51 24720
* 142 24720
+ 26779 26780
= 26781 1
+ 26766 26777
+ 24720 26780
= 26784 26771
= 26780 1
+ 10081 10097
spec 15464 10097 15465
* 127 10107
+ 163 26789
* 142 2464
+ 161 26791
= 26792 1
+ 10081 26789
+ 2459 26791
= 26795 15462
= 26791 1
* 5 502
* 17 2336
= 26799 70
refl 26798
law 26801
subst 26800 502 2464 5266 26802
* 10081 17
spec 10180 17 10181
* 163 17
* 161 127
= 26807 1112
refl 26806
law 26809
subst 26808 163 10081 15468 26810
= 1 26807
spec 19468 17 19469
subst 26812 26806 26789 26813 26810
subst 26797 26806 26804 26811 26814
subst 26797 26804 26798 26805 26815
subst 26797 26798 10097 26803 26816
refl 26794
law 26818
subst 26796 26789 10097 26817 26819
+ 1 26791
= 26792 26821
refl 26790
law 26823
subst 26822 163 10081 15468 26824
subst 26793 26794 26787 26820 26825
* 142 25
+ 161 1480
= 26827 26828
* 384 8
+ 2210 1336
= 26830 26831
all 26832
spec 74 127 3280
spec 26833 5 26834
spec 26829 10107 26835
subst 26786 26790 26787 26826 26836
subst 26786 26787 26761 26788 26837
refl 26783
law 26839
subst 26785 26777 26761 26838 26840
+ 1 26780
= 26781 26842
= 26779 1
* 51 10107
+ 350 26845
+ 7346 25455
= 26847 1
+ 5 26845
+ 17 25455
= 26850 25
spec 56 10107 3280
refl 26849
law 26853
subst 26851 26845 10107 26852 26854
+ 1 25455
= 26847 26856
refl 26846
law 26858
subst 26857 350 5 15618 26859
subst 26848 26849 26766 26855 26860
spec 25475 10107 25481
subst 26844 26846 26766 26861 26862
refl 26778
law 26864
subst 26843 26776 26766 26863 26865
subst 26782 26783 26770 26841 26866
spec 15625 26766 15632
subst 26769 26778 26770 26867 26868
subst 26769 26770 26763 26775 26869
* 15603 1788
* 6743 15877
= 26872 15623
= 15877 1
* 20215 5
* 15603 17
= 26876 1
+ 350 69
+ 7346 502
= 26879 1
+ 5 69
+ 17 502
= 26882 25
refl 26881
law 26884
subst 26883 69 10107 10613 26885
= 26879 26325
refl 26878
law 26888
subst 26887 350 5 15618 26889
subst 26880 26881 26766 26886 26890
= 25555 25558
spec 15630 17 15631
spec 26892 5 26893
subst 26877 26878 26766 26891 26894
= 15877 1432
refl 1788
law 26897
subst 26896 183 20215 20244 26898
subst 26874 26875 26766 26895 26899
refl 26871
law 26901
subst 26873 1788 26766 26900 26902
* 1 15877
= 26756 26904
subst 26905 258 15603 15652 26759
subst 26765 26871 26767 26903 26906
subst 26765 26767 26763 26870 26907
subst 26764 26755 26763 26908 26759
* 20215 15600
+ 17 2459
* 15603 26911
= 26912 1
+ 10107 10097
+ 15600 26914
+ 2464 26395
+ 26911 26916
= 26917 1
+ 10081 26914
+ 5 26919
+ 2459 26916
+ 17 26921
= 26922 25
= 26921 1
+ 10107 26787
+ 2459 26395
+ 2464 26926
= 26927 26021
refl 26925
law 26929
subst 26928 26787 26761 26788 26930
+ 2459 26021
+ 2464 15462
= 26932 26933
+ 938 8
+ 938 1
+ 5 26936
= 26935 26937
all 26938
spec 34 10081 3280
spec 26939 10107 26940
spec 26934 10097 26941
subst 26924 26925 26762 26931 26942
refl 26920
law 26944
subst 26923 26919 26762 26943 26945
+ 26911 1
+ 17 15462
= 26947 26948
spec 24053 10081 24054
spec 26949 26914 26950
subst 26918 26920 26763 26946 26951
* 51 15600
* 17 15600
+ 26953 26954
* 51 26911
* 127 26911
+ 26956 26957
= 26958 1
+ 15600 26954
+ 26911 26957
= 26961 26947
= 26957 1
+ 69 26431
* 127 2459
+ 502 26965
= 26966 1
+ 10107 26431
+ 2464 26965
= 26969 26021
= 26965 1
* 10107 127
spec 13079 127 13080
* 502 142
= 26974 5263
refl 26441
law 26976
subst 26975 69 10107 10613 26977
= 1 26974
spec 13089 127 13090
subst 26979 26441 26431 26980 26977
subst 26971 26441 26972 26978 26981
subst 26971 26972 10097 26973 26982
refl 26968
law 26984
subst 26970 26431 10097 26983 26985
+ 1 26965
= 26966 26987
refl 26964
law 26989
subst 26988 69 10107 10613 26990
subst 26967 26968 26914 26986 26991
* 127 25
+ 502 302
= 26993 26994
spec 24927 5 24928
spec 26995 10081 26996
subst 26963 26964 26914 26992 26997
refl 26960
law 26999
subst 26962 26954 26914 26998 27000
+ 1 26957
= 26958 27002
= 26956 1
+ 350 26110
* 51 2459
+ 7346 27006
= 27007 1
+ 5 26110
+ 17 27006
= 27010 25
spec 56 10081 3280
refl 27009
law 27013
subst 27011 26110 10081 27012 27014
+ 1 27006
= 27007 27016
refl 27005
law 27018
subst 27017 350 5 15618 27019
subst 27008 27009 15600 27015 27020
spec 25475 10081 25481
subst 27004 27005 15600 27021 27022
refl 26955
law 27024
subst 27003 26953 15600 27023 27025
subst 26959 26960 26915 27001 27026
spec 26892 15600 26893
subst 26913 26955 26915 27027 27028
subst 26913 26915 26763 26952 27029
* 20215 12196
* 15603 15384
= 27032 25555
refl 27031
law 27034
subst 27033 12196 15600 15656 27035
* 1 15384
= 26752 27037
refl 26746
law 27039
subst 27038 183 20215 20244 27040
subst 26754 27031 26910 27036 27041
subst 26754 26910 26763 27030 27042
subst 26754 26763 26755 26909 27043
subst 26754 26755 16131 26760 27044
subst 26753 26746 16131 27045 27040
* 22399 1
= 27047 26627
= 1 26749
= 26749 1
* 653 258
* 27051 16131
* 660 702
* 27053 22399
* 1 22399
= 27054 27055
spec 6730 258 6731
refl 27052
law 27058
subst 27056 27051 16131 27057 27059
= 1 27054
* 27053 1
* 660 712
= 27062 27063
spec 12984 258 12985
spec 27064 16131 27065
subst 27061 27052 26747 27066 27059
subst 27050 27052 26576 27060 27067
refl 26747
law 27069
subst 27049 26747 26576 27068 27070
refl 26577
law 27072
subst 27048 26576 26747 27071 27073
subst 26751 16131 26746 27046 27074
* 15384 1
* 21456 27076
* 26752 2601
= 27077 27078
* 21502 59
* 709 3250
= 27080 27081
all 27082
* 17201 59
* 1085 70
= 27084 27085
all 27086
all 27087
spec 508 183 3280
spec 27088 653 27089
spec 27083 12196 27090
spec 27079 26610 27091
subst 26745 26748 26577 27075 27092
refl 26631
law 27094
subst 26744 26631 26577 27093 27095
refl 26625
law 27097
subst 26743 26577 26631 27096 27098
subst 26630 26633 26616 26741 27099
+ 26622 1
= 26623 27101
refl 26621
law 27103
subst 27102 26575 26578 3280 27104
subst 26624 26625 26616 27100 27105
+ 26603 1
* 22400 27107
+ 26622 26719
= 27108 27109
* 26592 8
+ 26593 26725
= 27111 27112
all 27113
spec 74 16132 3280
spec 27114 26611 27115
spec 27110 1 27116
subst 26619 26621 26616 27106 27117
mp 26617 26618 27118
intro 27119
mp 26609 26613 27120
intro 27121
mp 26601 3280 27122
intro 27123
gen 27124
mp 26581 26590 27125
intro 27126
dne 27127
mp 26574 3280 27128
intro 27129
gen 27130
mp 26499 26565 27131
intro 27132
dne 27133
mp 26496 3280 27134
intro 27135
gen 27136
mp 329 3280 27137
intro 27138
dne 27139
intro 27140
intro 27141
intro 27142
intro 27143
gen 27144
gen 27145
gen 27146
gen 27147
mp 550 26486 27148
intro 27149
* 2336 69
= 27151 1
* 127 83
* 127 69
* 142 27154
= 27155 1
* 127 10109
* 161 163
= 1 27158
spec 19468 70 19469
refl 504
law 27161
subst 27159 504 27157 27160 27162
= 27155 1480
= 27154 1
* 17 163
= 1 27166
= 27166 1
= 27166 70
refl 10109
law 27170
subst 27169 70 1432 10725 27171
subst 27168 26429 26297 26450 27172
subst 27167 10109 26297 27173 27171
* 17 64
= 26789 1
= 26798 59
refl 2697
law 27178
subst 27177 69 10107 10613 27179
* 1432 5
spec 11095 5 11096
* 70 5
= 26806 1432
refl 27183
law 27185
subst 27184 70 1432 10725 27186
= 1 26806
spec 10127 5 11107
subst 27188 27183 27175 27189 27186
subst 27176 27183 27181 27187 27190
subst 27176 27181 2697 27182 27191
subst 27176 2697 26297 27180 27192
= 27154 302
refl 83
law 27195
subst 27194 59 64 10120 27196
subst 27165 27175 26297 27193 27197
subst 27165 26297 10109 27174 27198
refl 27153
law 27200
subst 27164 83 10109 27199 27201
subst 27156 27157 504 27163 27202
spec 25392 59 25393
subst 27152 27153 504 27203 27204
gen 27205
gen 27206
gen 27207
gen 27208
mp 509 27150 27209
intro 27210
spec 251 1 3280
mp 250 27212 3280
* 17 25957
s 27214
= 1848 27215
imp 27216 89
all 27217
imp 27218 89
s 59
* 6 27220
= 27221 495
spec 27217 27220 3280
s 64
* 208 27224
* 1 1
* 1 27226
s 27227
= 27225 27228
subst 321 5 208 3280 4795
* 6 5
s 27231
* 4817 27232
= 27233 1
+ 27226 27227
+ 27226 27235
+ 27226 27236
+ 1 27237
+ 1 27238
+ 1 27239
+ 51 27240
+ 51 27241
* 208 208
* 208 27243
s 27244
* 6 6
* 6 27246
s 27247
= 1 27248
= 27248 1
+ 27241 51
+ 493 494
+ 493 27252
+ 493 27253
+ 5 27254
+ 5 27255
+ 5 27256
+ 51 27257
+ 27258 51
= 27259 1
+ 27240 51
+ 51 27261
+ 27257 51
+ 51 27263
= 27264 246
= 27263 1
+ 51 27239
+ 1 27267
spec 25511 27239 25513
+ 27239 51
+ 1 27270
+ 27256 51
+ 5 27272
= 27273 8
= 27272 1
+ 51 27238
+ 1 27276
spec 25511 27238 25513
+ 27238 51
+ 1 27279
+ 27255 51
+ 5 27281
= 27282 8
= 27281 1
+ 51 27237
+ 1 27285
spec 25511 27237 25513
+ 27237 51
+ 1 27288
+ 27254 51
+ 5 27290
= 27291 8
= 27290 1
+ 51 27236
+ 27226 27294
+ 493 246
+ 493 1
+ 51 27297
= 27296 27298
+ 25957 8
+ 25957 1
+ 5 27301
= 27300 27302
all 27303
spec 34 27226 3280
spec 27304 51 27305
spec 27299 27236 27306
+ 27236 51
+ 27226 27308
+ 27253 51
+ 493 27310
= 27311 27297
= 27310 1
+ 51 27235
+ 27226 27314
spec 27299 27235 27306
+ 27235 51
+ 27226 27317
+ 27252 51
+ 493 27319
= 27320 27297
= 27319 1
+ 51 27227
+ 27226 27323
spec 27299 27227 27306
+ 27227 51
+ 27226 27326
+ 494 51
+ 493 27328
= 27329 27297
+ 494 1
+ 1 494
= 27331 27332
spec 15 27227 3280
spec 27333 51 27334
refl 27327
law 27336
subst 27330 27326 27323 27335 27337
+ 27252 1
+ 493 27331
= 27339 27340
+ 25957 5
+ 27342 1
= 27343 27300
all 27344
spec 23 27226 3280
spec 27345 27227 27346
spec 27341 51 27347
subst 27322 27327 27324 27338 27348
subst 27322 27324 27314 27325 27349
refl 27318
law 27351
subst 27321 27317 27314 27350 27352
+ 27253 1
+ 493 27339
= 27354 27355
spec 27345 27235 27346
spec 27356 51 27357
subst 27313 27318 27315 27353 27358
subst 27313 27315 27294 27316 27359
refl 27309
law 27361
subst 27312 27308 27294 27360 27362
+ 27254 1
+ 493 27354
= 27364 27365
spec 27345 27236 27346
spec 27366 51 27367
subst 27293 27309 27295 27363 27368
subst 27293 27295 27285 27307 27369
refl 27289
law 27371
subst 27292 27288 27285 27370 27372
+ 27255 1
+ 5 27364
= 27374 27375
spec 22 27237 24095
spec 27376 51 27377
subst 27284 27289 27286 27373 27378
subst 27284 27286 27276 27287 27379
refl 27280
law 27381
subst 27283 27279 27276 27380 27382
+ 27256 1
+ 5 27374
= 27384 27385
spec 22 27238 24095
spec 27386 51 27387
subst 27275 27280 27277 27383 27388
subst 27275 27277 27267 27278 27389
refl 27271
law 27391
subst 27274 27270 27267 27390 27392
+ 27257 1
+ 5 27384
= 27394 27395
spec 22 27239 24095
spec 27396 51 27397
subst 27266 27271 27268 27393 27398
subst 27266 27268 27241 27269 27399
refl 27262
law 27401
subst 27265 27261 27241 27400 27402
+ 27258 1
+ 51 27394
= 27404 27405
spec 26004 27240 26005
spec 27406 51 27407
subst 27260 27262 27242 27403 27408
s 27241
= 1 27259
+ 27241 0
s 27412
+ 27258 0
s 27414
= 27415 208
add0 27241
law 27417
refl 27413
law 27419
subst 27416 27412 27241 27418 27420
addS 27241 0
law 27422
subst 27260 27413 27410 27421 27423
refl 27251
law 27425
subst 27411 27251 27410 27424 27426
= 27248 208
= 27247 1
+ 1 27226
+ 1 27430
+ 51 27431
* 246 27432
+ 5 493
+ 5 27434
+ 51 27435
* 15626 27436
= 27437 1
+ 1 27236
+ 27432 27439
+ 5 27253
+ 27436 27441
= 27442 1
+ 27431 27439
+ 51 27444
+ 27435 27441
+ 51 27446
= 27447 246
= 27446 1
+ 27430 27439
+ 1 27450
+ 27434 27441
+ 5 27452
= 27453 8
= 27452 1
+ 27226 27439
+ 1 27456
+ 493 27441
+ 5 27458
= 27459 8
+ 493 8
+ 5 27297
= 27461 27462
spec 27304 1 27305
spec 27463 27236 27464
refl 27457
law 27466
subst 27460 27456 27238 27465 27467
+ 27434 1
= 27469 27462
spec 22 27226 24095
spec 27470 27439 27471
subst 27455 27457 27239 27468 27472
refl 27451
law 27474
subst 27454 27450 27239 27473 27475
+ 27435 1
+ 5 27469
= 27477 27478
spec 22 27430 24095
spec 27479 27439 27480
subst 27449 27451 27240 27476 27481
refl 27445
law 27483
subst 27448 27444 27240 27482 27484
+ 27436 1
+ 51 27477
= 27486 27487
spec 26004 27431 26005
spec 27488 27439 27489
subst 27443 27445 27241 27485 27490
* 51 27432
* 1 27432
+ 27492 27493
* 51 27436
* 5 27436
+ 27495 27496
= 27497 1
+ 27432 27493
+ 27436 27496
= 27500 27486
= 27496 1
* 1 27431
+ 52 27503
* 5 27435
+ 24145 27505
= 27506 1
+ 1 27503
+ 5 27505
= 27509 8
= 27505 1
* 1 27430
+ 27226 27512
* 5 27434
+ 493 27514
= 27515 27297
* 5 8
+ 493 59
= 27517 27518
spec 73 1 24197
spec 27519 27226 27520
refl 27513
law 27522
subst 27516 27512 27235 27521 27523
spec 27519 27430 27520
subst 27511 27513 27236 27524 27525
refl 27508
law 27527
subst 27510 27503 27236 27526 27528
+ 1 27505
= 27506 27530
refl 27504
law 27532
subst 27531 52 1 24205 27533
subst 27507 27508 27439 27529 27534
spec 24212 27431 24213
subst 27502 27504 27439 27535 27536
refl 27499
law 27538
subst 27501 27493 27439 27537 27539
+ 1 27496
= 27497 27541
= 27495 1
* 51 27431
+ 16716 27544
* 51 27435
+ 16716 27546
= 27547 1
+ 51 27544
+ 51 27546
= 27550 246
= 27546 1
* 51 27430
+ 55 27553
* 51 27434
+ 350 27555
= 27556 1
+ 1 27553
+ 5 27555
= 27559 8
= 27555 1
* 51 27226
+ 55 27562
* 51 493
+ 350 27564
= 27565 1
+ 1 27562
+ 5 27564
= 27568 8
spec 56 27226 3280
refl 27567
law 27571
subst 27569 27562 27226 27570 27572
+ 1 27564
= 27565 27574
refl 27563
law 27576
subst 27575 55 1 14680 27577
subst 27566 27567 27430 27573 27578
spec 25479 1 25480
spec 25478 27226 27580
subst 27561 27563 27430 27579 27581
refl 27558
law 27583
subst 27560 27553 27430 27582 27584
+ 1 27555
= 27556 27586
refl 27554
law 27588
subst 27587 55 1 14680 27589
subst 27557 27558 27431 27585 27590
spec 25478 27430 27580
subst 27552 27554 27431 27591 27592
refl 27549
law 27594
subst 27551 27544 27431 27593 27595
+ 1 27546
= 27547 27597
refl 27545
law 27599
subst 27598 16716 51 16796 27600
subst 27548 27549 27432 27596 27601
spec 26128 27431 26129
subst 27543 27545 27432 27602 27603
refl 27494
law 27605
subst 27542 27492 27432 27604 27606
subst 27498 27499 27440 27540 27607
spec 15630 1 15631
spec 15629 27432 27609
subst 27438 27494 27440 27608 27610
subst 27438 27440 27241 27491 27611
* 246 27243
* 15626 27246
= 27614 15627
= 27246 1
* 246 246
* 15626 15626
= 27618 1
+ 246 27430
spec 26003 27430 26552
* 1 246
+ 26126 27622
* 51 15626
* 5 15626
+ 27624 27625
= 27626 1
+ 246 27622
+ 15626 27625
= 27629 26002
= 27625 1
+ 52 27226
+ 24145 493
+ 1 493
= 27633 27634
refl 27632
law 27636
subst 27635 52 1 24205 27637
spec 24212 1 24213
subst 27631 27632 27430 27638 27639
refl 27628
law 27641
subst 27630 27622 27430 27640 27642
+ 1 27625
= 27626 27644
= 27624 1
+ 16716 350
= 27647 1
+ 51 55
+ 51 350
= 27650 246
refl 27649
law 27652
subst 27651 55 1 14680 27653
+ 1 350
= 27647 27655
refl 26127
law 27657
subst 27656 16716 51 16796 27658
subst 27648 27649 246 27654 27659
spec 26128 1 26129
subst 27646 26127 246 27660 27661
refl 27623
law 27663
subst 27645 26126 246 27662 27664
subst 27627 27628 27620 27643 27665
spec 15629 246 27609
subst 27619 27623 27620 27666 27667
subst 27619 27620 27432 27621 27668
* 246 208
* 15626 6
= 27671 15627
refl 27670
law 27673
subst 27672 208 246 14799 27674
* 1 6
= 27246 27676
refl 27243
law 27678
subst 27677 208 246 14799 27679
subst 27616 27670 27617 27675 27680
subst 27616 27617 27432 27669 27681
refl 27613
law 27683
subst 27615 27243 27432 27682 27684
* 1 27246
= 27247 27686
refl 27244
law 27688
subst 27687 208 246 14799 27689
subst 27429 27613 27433 27685 27690
subst 27429 27433 27241 27612 27691
refl 27245
law 27693
subst 27428 27244 27241 27692 27694
subst 27250 27410 27251 27427 27695
subst 27250 27251 27242 27409 27696
subst 27249 27245 27242 27697 27694
+ 51 246
+ 51 27430
* 27699 27700
+ 51 15626
+ 51 27434
* 27702 27703
= 27704 1
+ 1 27439
+ 51 27706
+ 27700 27707
+ 5 27441
+ 51 27709
+ 27703 27710
= 27711 1
+ 27430 27707
+ 51 27713
+ 27434 27710
+ 51 27715
= 27716 246
= 27715 1
+ 27226 27707
+ 1 27719
+ 493 27710
+ 5 27721
= 27722 8
= 27721 1
+ 27226 27706
+ 51 27725
+ 493 27709
+ 51 27727
= 27728 246
= 27727 1
spec 27463 27439 27464
subst 27730 27457 27239 27468 27731
refl 27726
law 27733
subst 27729 27725 27239 27732 27734
spec 27299 27706 27306
subst 27724 27726 27267 27735 27736
refl 27720
law 27738
subst 27723 27719 27267 27737 27739
spec 27470 27707 27471
subst 27718 27720 27268 27740 27741
subst 27718 27268 27241 27269 27742
refl 27714
law 27744
subst 27717 27713 27241 27743 27745
+ 27703 1
+ 51 27469
= 27747 27748
spec 26004 27430 26005
spec 27749 27707 27750
subst 27712 27714 27242 27746 27751
* 51 27700
* 246 27700
+ 27753 27754
* 51 27703
* 15626 27703
+ 27756 27757
= 27758 1
+ 27700 27754
+ 27703 27757
= 27761 27747
= 27757 1
+ 1 27235
+ 27700 27764
+ 5 27252
+ 27703 27766
= 27767 1
+ 27430 27764
+ 51 27769
+ 27434 27766
+ 51 27771
= 27772 246
= 27771 1
+ 27226 27764
+ 1 27775
+ 493 27766
+ 5 27777
= 27778 8
spec 27463 27235 27464
refl 27776
law 27781
subst 27779 27775 27439 27780 27782
spec 27470 27764 27471
subst 27774 27776 27706 27783 27784
refl 27770
law 27786
subst 27773 27769 27706 27785 27787
spec 27749 27764 27750
subst 27768 27770 27707 27788 27789
* 1 27700
+ 27753 27791
* 5 27703
+ 27756 27793
= 27794 1
+ 27700 27791
+ 27703 27793
= 27797 27747
= 27793 1
+ 52 27512
+ 24145 27514
= 27801 1
+ 1 27512
+ 5 27514
= 27804 8
refl 27803
law 27806
subst 27805 27512 27235 27521 27807
+ 1 27514
= 27801 27809
refl 27800
law 27811
subst 27810 52 1 24205 27812
subst 27802 27803 27764 27808 27813
spec 24212 27430 24213
subst 27799 27800 27764 27814 27815
refl 27796
law 27817
subst 27798 27791 27764 27816 27818
+ 1 27793
= 27794 27820
= 27756 1
+ 16716 27553
+ 16716 27555
= 27824 1
+ 51 27553
+ 51 27555
= 27827 246
refl 27826
law 27829
subst 27828 27553 27430 27582 27830
= 27824 27586
refl 27823
law 27833
subst 27832 16716 51 16796 27834
subst 27825 27826 27700 27831 27835
spec 26128 27430 26129
subst 27822 27823 27700 27836 27837
refl 27792
law 27839
subst 27821 27753 27700 27838 27840
subst 27795 27796 27765 27819 27841
spec 15629 27700 27609
subst 27763 27792 27765 27842 27843
subst 27763 27765 27707 27790 27844
refl 27760
law 27846
subst 27762 27754 27707 27845 27847
+ 1 27757
= 27758 27849
refl 27755
law 27851
subst 27850 27753 27700 27838 27852
subst 27759 27760 27708 27848 27853
* 27702 1
+ 55 15627
= 27855 27856
spec 15630 246 15631
spec 27857 27700 27858
subst 27705 27755 27708 27854 27859
subst 27705 27708 27242 27752 27860
* 208 1
s 27862
* 27699 27863
* 27702 27232
= 27865 27855
= 27232 1
+ 27430 51
+ 27434 51
= 27869 1
+ 51 27226
+ 1 27871
spec 25511 27226 25513
+ 27226 51
+ 1 27874
+ 493 51
+ 5 27876
= 27877 8
= 27297 27634
spec 15 27226 3280
spec 27879 51 27880
refl 27875
law 27882
subst 27878 27874 27871 27881 27883
spec 27470 51 27471
subst 27870 27875 27872 27884 27885
subst 27870 27872 27700 27873 27886
s 27430
= 1 27869
+ 27430 0
s 27890
+ 27434 0
s 27892
= 27893 208
add0 27430
law 27895
refl 27891
law 27897
subst 27894 27890 27430 27896 27898
addS 27430 0
law 27900
subst 27870 27891 27888 27899 27901
refl 27868
law 27903
subst 27889 27868 27888 27902 27904
= 27232 208
= 27231 1
* 246 1
* 15626 5
= 27909 1
+ 55 27226
+ 350 493
= 27912 27634
refl 27911
law 27914
subst 27913 55 1 14680 27915
spec 15629 1 27609
subst 27910 27911 27430 27916 27917
= 27231 64
refl 27862
law 27920
subst 27919 208 246 14799 27921
subst 27907 27908 27430 27918 27922
refl 27863
law 27924
subst 27906 27862 27430 27923 27925
subst 27867 27888 27868 27905 27926
subst 27867 27868 27700 27887 27927
refl 27864
law 27929
subst 27866 27863 27700 27928 27930
* 1 27232
= 27233 27932
s 208
= 4817 1
+ 246 51
+ 15626 51
= 27937 1
+ 51 14772
+ 51 14775
= 27940 246
refl 27939
law 27942
subst 27941 14772 246 14774 27943
spec 26003 51 26552
subst 27938 27939 27699 27944 27945
s 246
= 1 27937
+ 246 0
s 27949
+ 15626 0
s 27951
= 27952 208
add0 246
law 27954
refl 27950
law 27956
subst 27953 27949 246 27955 27957
addS 246 0
law 27959
subst 27938 27950 27947 27958 27960
refl 27936
law 27962
subst 27948 27936 27947 27961 27963
= 4817 208
refl 27934
law 27966
subst 27965 208 246 14799 27967
subst 27935 27947 27936 27964 27968
subst 27935 27936 27699 27946 27969
* 27934 27863
refl 27971
law 27972
subst 27933 27934 27699 27970 27973
subst 27234 27864 27701 27931 27974
subst 27234 27701 27242 27861 27975
subst 27234 27242 27245 27698 27976
subst 27229 208 5 27230 27977
mp 27222 27223 27978
intro 27979
mp 27219 3280 27980
intro 27981
gen 27982
mp 211 27213 27983
intro 27984
dne 27985
intro 27986
gen 27987
mp 501 27211 27988
intro 27989
imp 481 89
all 27991
= 22788 17
imp 27993 89
all 27994
imp 27995 89
imp 27996 89
imp 757 27997
imp 27998 89
imp 27999 89
all 28000
imp 28001 89
* 208 5
spec 275 28003 3280
spec 28002 17 28004
imp 765 89
all 28006
imp 28007 89
spec 28006 1 3280
imp 22795 765
* 530 1
+ 28011 5
= 28012 653
imp 28013 89
all 28014
imp 28015 89
imp 28016 89
imp 15842 28017
imp 28018 89
imp 28019 15851
all 28020
= 474 660
imp 28022 89
all 28023
imp 28024 89
imp 28025 89
imp 374 28026
imp 28027 89
= 660 376
imp 28029 89
all 28030
imp 28031 89
imp 28032 89
imp 374 28033
imp 28034 89
imp 28028 28035
all 28036
all 28037
spec 485 127 3280
spec 28038 17 28039
spec 28021 5 28040
spec 28010 1 28041
mp 481 28042 3280
mp 383 28009 28043
intro 28044
mp 28008 3280 28045
intro 28046
gen 28047
mp 27992 28005 28048
intro 28049
dne 28050
gen 28051
gen 28052
gen 28053
mp 492 27990 28054
intro 28055
mp 480 3280 22934
intro 28057
dne 28058
mp 374 3280 28059
mp 478 3280 3280
intro 28061
intro 28062
mp 480 3280 28063
intro 28064
dne 28065
spec 609 1 3280
= 1 22947
subst 28068 474 142 3280 22955
subst 12163 474 376 22956 28069
mp 377 28067 28070
intro 28071
mp 611 3280 28072
intro 28073
gen 28074
mp 477 28066 28075
intro 28076
dne 28077
mp 380 28060 28078
intro 28079
intro 28080
gen 28081
gen 28082
gen 28083
gen 28084
mp 486 28056 28085
intro 28086
= 8 258
imp 28088 89
all 28089
imp 28090 89
imp 28091 458
imp 250 28092
all 28093
imp 28094 462
imp 28095 89
imp 28096 89
imp 250 28097
imp 28098 89
imp 28099 89
all 28100
imp 28101 89
imp 470 28102
all 28103
imp 2149 458
imp 250 28105
all 28106
imp 28107 215
imp 28108 89
imp 28109 89
imp 250 28110
imp 28111 89
imp 28112 89
all 28113
imp 28114 89
ind 470
= 59 183
imp 28117 89
all 28118
imp 28119 89
imp 2149 28120
imp 250 28121
all 28122
imp 117 89
imp 28123 28124
imp 28125 89
imp 28126 89
imp 256 28127
imp 28128 89
spec 28113 208 3280
mp 256 3280 26501
= 246 0
imp 28132 89
all 28133
imp 28134 89
spec 196 0 3280
spec 4382 1 4383
spec 4381 0 28137
mp 250 28138 3280
mp 2149 28139 3280
mp 28135 28136 28140
intro 28141
dne 28142
intro 28143
intro 28144
gen 28145
mp 28123 3280 28146
mp 117 28147 22770
intro 28148
mp 28126 28131 28149
intro 28150
mp 28129 28130 28151
intro 28152
mp 28115 28116 28153
= 8 702
imp 28155 89
all 28156
imp 28157 89
imp 28158 458
imp 250 28159
all 28160
imp 776 89
imp 28161 28162
imp 28163 89
imp 28164 89
imp 250 28165
imp 28166 89
imp 28167 89
all 28168
imp 28169 89
* 5 183
= 246 28171
imp 28172 89
all 28173
imp 28174 89
* 17 258
= 59 28176
imp 28177 89
all 28178
imp 28179 89
imp 28091 28180
imp 250 28181
all 28182
= 128 28171
imp 28184 89
all 28185
imp 28186 89
imp 28187 89
imp 28183 28188
imp 28189 89
imp 28190 89
imp 28175 28191
imp 28192 89
spec 28168 27676 3280
spec 427 1 3280
spec 426 6 28195
mp 250 28196 3280
spec 256 5 3280
mp 12460 28197 28198
mp 28175 3280 28199
= 1 183
imp 28201 89
spec 10624 183 10626
imp 517 565
imp 250 28204
spec 28205 1 3280
mp 250 28206 3280
spec 441 17 11268
spec 224 183 23493
mp 28091 28209 3280
mp 28202 28210 3280
mp 262 28208 28211
mp 454 28207 28212
mp 458 28203 28213
mp 28180 3280 28214
intro 28215
= 64 28171
spec 28178 5 3280
= 1432 28176
subst 5883 1 183 3280 6040
* 1 258
= 263 28221
spec 66 183 3280
spec 28222 5 28223
subst 28219 183 1 28220 28224
mp 28217 28218 28225
intro 28226
mp 28180 3280 28227
intro 28228
mp 28202 28216 28229
intro 28230
dne 28231
intro 28232
intro 28233
gen 28234
mp 28183 3280 28235
= 8 28171
imp 28237 89
all 28238
imp 28239 89
spec 7003 1 7004
spec 23637 27676 28241
mp 136 28242 3280
spec 449 1 3280
spec 448 6 28244
mp 12460 28245 28198
mp 28240 28243 28246
mp 28187 28236 28247
intro 28248
mp 28190 28200 28249
intro 28250
mp 28193 28194 28251
intro 28252
intro 28253
mp 136 3280 3280
intro 28255
intro 28256
mp 463 3280 28257
intro 28258
dne 28259
mp 136 28254 28260
intro 28261
mp 461 3280 3280
intro 28263
intro 28264
mp 463 3280 28265
intro 28266
dne 28267
mp 461 28262 28268
intro 28269
mp 464 3280 3280
intro 28271
intro 28272
mp 466 3280 28273
intro 28274
dne 28275
mp 464 28270 28276
intro 28277
mp 466 3280 22127
intro 28279
dne 28280
mp 250 28278 28281
intro 28282
mp 467 28283 3280
mp 28170 3280 28284
intro 28285
gen 28286
mp 469 3280 28287
intro 28288
dne 28289
intro 28290
gen 28291
mp 28104 28154 28292
gen 28293
mp 472 28087 28294
intro 28295
+ 10639 1
= 28297 69
imp 28298 89
all 28299
imp 28300 89
= 25 10639
imp 28302 89
all 28303
imp 28304 89
= 128 24915
imp 28306 89
all 28307
imp 28308 89
+ 24915 1
= 28310 5
imp 28311 89
all 28312
imp 28313 89
imp 28314 136
imp 28309 28315
spec 23638 24145 23639
spec 28316 59 28317
= 5 24145
spec 23496 24145 23497
= 1 10639
refl 24145
law 28322
subst 28321 24145 5 19979 28323
mp 28319 28320 28324
mp 28305 28318 28325
= 28310 163
imp 28327 89
all 28328
imp 28329 89
imp 250 28330
imp 11152 28331
= 162 2242
imp 28333 89
all 28334
imp 28335 89
imp 123 28336
imp 23682 28337
all 28338
= 11714 163
imp 28340 89
all 28341
imp 28342 89
imp 123 28343
imp 12154 28344
all 28345
all 28346
spec 172 5 3280
spec 28347 5 28348
spec 28339 51 28349
spec 28332 1 28350
mp 11149 28351 11174
mp 250 28352 3280
mp 28301 28326 28353
intro 28354
gen 28355
gen 28356
mp 450 28296 28357
intro 28358
+ 20229 1
= 28360 14775
imp 28361 89
all 28362
imp 28363 89
= 13821 18
imp 28365 89
all 28366
imp 28367 89
imp 28368 1382
all 28369
spec 181 5 3280
spec 28370 1 28371
spec 179 51 28372
= 184 14775
imp 28374 89
all 28375
imp 28376 89
= 28360 183
imp 28378 89
all 28379
imp 28380 89
+ 15637 1
= 28382 258
imp 28383 89
all 28384
imp 28385 89
= 28382 5
imp 28387 89
all 28388
imp 28389 89
imp 6907 28390
imp 28386 28391
+ 6772 1
= 28393 17
imp 28394 89
all 28395
imp 28396 89
= 28393 5
imp 28398 89
all 28399
imp 28400 89
imp 123 28401
imp 28397 28402
all 28403
spec 140 14775 3280
spec 28404 6 28405
spec 28392 14772 28406
= 14775 6
imp 26534 28390
spec 125 14775 3280
spec 28409 6 28410
refl 6
law 28412
subst 28201 6 15626 26545 28413
subst 26534 15626 6 28414 26532
mp 28408 28411 28415
mp 28381 28407 28416
= 7 14775
imp 28418 89
all 28419
imp 28420 89
imp 201 6907
imp 12171 28422
spec 16862 208 16863
spec 28423 14772 28424
mp 188 28425 3280
= 208 14772
spec 14767 14772 14768
subst 14776 14772 246 14774 14790
subst 14766 246 14772 28429 14799
mp 28427 28428 28430
mp 28421 28426 28431
mp 28377 28417 28432
mp 28364 28373 28433
intro 28434
gen 28435
gen 28436
mp 443 28359 28437
intro 28438
= 1480 502
imp 28440 89
all 28441
imp 28442 89
* 127 64
= 28444 69
spec 28441 64 3280
* 142 10107
= 28447 1
* 302 5
* 2242 17
= 28450 1432
refl 28449
law 28452
subst 28451 302 17 3280 28453
= 1 28450
spec 10163 5 10169
subst 28455 28449 28444 28456 28453
subst 28448 28449 69 28454 28457
mp 28445 28446 28458
intro 28459
mp 28443 3280 28460
intro 28461
gen 28462
mp 431 3280 28463
intro 28464
dne 28465
intro 28466
gen 28467
gen 28468
gen 28469
mp 440 28439 28470
intro 28471
+ 16716 1
= 28473 69
imp 28474 89
all 28475
imp 28476 89
= 246 16716
imp 28478 89
all 28479
imp 28480 89
= 28473 5
imp 28482 89
all 28483
imp 28484 89
imp 28485 250
imp 28481 28486
spec 4382 16716 4383
spec 28487 59 28488
= 51 16716
= 51 1
imp 28491 250
spec 125 51 3280
spec 28492 16716 28493
= 1 16716
refl 16716
law 28496
subst 28495 16716 51 16796 28497
mp 28490 28494 28498
mp 28481 28489 28499
= 28473 163
imp 28501 89
all 28502
imp 28503 89
imp 250 28504
imp 301 28505
= 23689 2242
imp 28507 89
all 28508
imp 28509 89
imp 123 28510
imp 513 28511
all 28512
spec 23704 5 23705
spec 28513 51 28514
spec 28506 1 28515
mp 326 28516 3280
mp 250 28517 3280
mp 28477 28500 28518
intro 28519
intro 28520
gen 28521
gen 28522
mp 428 28472 28523
intro 28524
s 10147
+ 28526 1
= 28527 390
imp 28528 89
all 28529
imp 28530 89
+ 395 10147
= 51 28532
imp 28533 89
all 28534
imp 28535 89
imp 28536 89
imp 28531 28537
imp 28538 89
imp 16694 28539
imp 368 28540
all 28541
all 28542
imp 28543 16706
imp 28544 89
imp 28545 89
imp 16687 28546
imp 28547 89
imp 28548 89
all 28549
imp 28550 89
spec 417 51 3280
+ 15474 1
= 28553 16747
imp 28554 89
all 28555
imp 28556 89
+ 16752 10081
= 51 28558
imp 28559 89
all 28560
imp 28561 89
imp 28562 89
imp 28557 28563
imp 28564 89
imp 16745 28565
imp 368 28566
all 28567
all 28568
imp 28569 16765
imp 28570 89
imp 28571 89
imp 16730 28572
imp 28573 89
spec 28549 51 3280
mp 28569 3280 16875
mp 16730 28576 16839
intro 28577
mp 28571 16840 28578
intro 28579
mp 28574 28575 28580
intro 28581
mp 28551 28552 28582
intro 28583
gen 28584
mp 420 28525 28585
intro 28586
imp 314 89
all 28588
imp 28589 89
imp 11707 89
all 28591
imp 28592 89
spec 28591 1 3280
imp 2309 11707
imp 2350 11737
all 28596
imp 11831 11763
all 28598
all 28599
spec 318 127 3280
spec 28600 17 28601
spec 28597 5 28602
spec 28595 1 28603
mp 285 28604 3280
mp 314 28594 28605
intro 28606
mp 28593 3280 28607
intro 28608
gen 28609
mp 287 3280 28610
intro 28611
dne 28612
mp 28590 3280 28613
intro 28614
gen 28615
mp 290 12384 28616
intro 28617
dne 28618
mp 345 3280 28619
intro 28620
= 5 5
imp 206 28622
+ 59 17
= 28624 17
imp 28625 89
all 28626
imp 28627 89
imp 28628 89
imp 201 28629
imp 28630 89
imp 250 28631
imp 28632 89
imp 28623 28633
imp 28634 89
spec 343 5 3280
intro 4795
mp 28623 3280 28637
mp 28632 28638 12442
intro 28639
mp 28635 28636 28640
intro 28641
mp 345 3280 28642
intro 28643
mp 207 28621 28644
intro 28645
dne 28646
gen 28647
gen 28648
mp 347 28587 28649
intro 28650
mp 297 3280 12479
mp 280 3280 12470
spec 305 5 3280
mp 284 3280 11846
intro 28655
dne 28656
mp 282 28654 28657
intro 28658
mp 307 28653 28659
intro 28660
intro 28661
mp 311 28652 28662
intro 28663
intro 28664
gen 28665
gen 28666
gen 28667
gen 28668
mp 319 28651 28669
intro 28670
imp 11618 89
all 28672
imp 28673 89
imp 11631 89
all 28675
imp 28676 89
+ 1848 5
= 28678 142
imp 28679 89
all 28680
imp 28681 89
imp 28682 89
imp 14558 28683
imp 28684 89
imp 28685 89
all 28686
spec 275 1 3280
spec 274 17 28688
+ 12196 1
= 28690 384
imp 28691 89
imp 11267 28692
imp 28693 89
imp 28694 89
all 28695
imp 28696 89
imp 28697 89
all 28698
imp 28699 89
+ 709 1
= 28701 653
imp 28702 89
imp 25723 28703
imp 28704 89
imp 28705 89
all 28706
imp 28707 89
imp 28708 89
all 28709
imp 28710 89
spec 28709 1 3280
imp 727 28680
imp 28713 89
spec 28695 5 3280
mp 28679 23151 3280
intro 28716
mp 28714 28715 28717
intro 28718
mp 28697 28712 28719
intro 28720
mp 28711 3280 28721
intro 28722
gen 28723
mp 28681 3280 28724
intro 28725
dne 28726
intro 28727
mp 28682 3280 3280
intro 28729
intro 28730
mp 28684 3280 28731
intro 28732
dne 28733
mp 28682 28728 28734
intro 28735
mp 14558 3280 3280
intro 28737
intro 28738
mp 28684 3280 28739
intro 28740
dne 28741
mp 14558 28736 28742
intro 28743
mp 28685 28744 3280
mp 28700 3280 28745
intro 28746
gen 28747
mp 28687 28689 28748
intro 28749
dne 28750
subst 28677 208 5 27230 28751
mp 28674 3280 28752
intro 28753
gen 28754
mp 211 27213 28755
intro 28756
dne 28757
intro 28758
gen 28759
gen 28760
mp 294 28671 28761
intro 28762
= 264 183
imp 28764 89
all 28765
imp 28766 89
imp 28767 89
imp 262 28768
imp 28769 89
imp 28770 89
all 28771
imp 28772 89
imp 274 28773
all 28774
= 28678 0
imp 28776 89
all 28777
imp 28778 89
imp 28779 89
imp 14558 28780
imp 28781 89
imp 28782 89
all 28783
imp 28784 89
ind 274
+ 58 0
= 28787 0
imp 28788 89
all 28789
imp 28790 89
imp 28791 89
imp 256 28792
imp 28793 89
spec 28783 0 3280
* 208 0
+ 28796 0
= 28797 0
spec 28789 0 3280
* 6 0
+ 28800 0
= 28801 1
mul0 208
law 28803
add0 28796
law 28805
subst 28802 28796 0 28804 28806
mp 28798 28799 28807
intro 28808
mp 28791 28131 28809
intro 28810
mp 28794 28795 28811
intro 28812
mp 28785 28786 28813
+ 712 5
= 28815 258
imp 28816 89
all 28817
imp 28818 89
imp 28819 89
imp 11267 28820
imp 28821 89
imp 28822 89
all 28823
imp 28824 89
mp 268 3280 3280
intro 28826
intro 28827
mp 270 3280 28828
intro 28829
dne 28830
+ 17189 5
= 28832 702
imp 28833 89
all 28834
imp 28835 89
imp 28836 89
imp 25723 28837
imp 28838 89
imp 28839 89
all 28840
imp 28841 89
= 6 258
imp 28843 89
= 16074 702
imp 28845 89
all 28846
imp 28847 89
+ 712 183
= 28849 258
imp 28850 89
all 28851
imp 28852 89
imp 28853 89
imp 28848 28854
imp 28855 89
spec 28840 6 3280
imp 26531 89
= 16080 5
imp 28859 89
all 28860
imp 28861 89
imp 28858 28862
imp 6907 28863
spec 225 6 3280
spec 28864 258 28865
mp 22161 28866 3280
mp 28844 28867 3280
mp 28848 3280 28868
+ 263 6
= 28870 183
spec 28851 1 3280
+ 709 183
= 28873 1
s 264
s 22977
= 28876 208
refl 28875
law 28878
subst 28877 264 17 3280 28879
addS 263 5
law 28881
subst 28874 28875 183 28880 28882
mp 28871 28872 28883
intro 28884
mp 28853 28869 28885
intro 28886
mp 28856 28857 28887
intro 28888
mp 28842 3280 28889
intro 28890
+ 712 0
= 28892 258
imp 28893 89
all 28894
imp 28895 89
imp 28896 89
imp 8379 28897
imp 28898 89
spec 28840 0 3280
spec 256 127 3280
mp 8379 3280 28901
* 258 208
+ 28903 0
= 28904 183
spec 28894 208 3280
+ 23398 0
= 28907 1
+ 263 258
= 23244 1
+ 64 1
+ 64 183
= 28911 28912
= 1 702
subst 28201 6 258 3280 28413
refl 258
law 28916
subst 28914 258 6 28915 28917
+ 58 6
refl 28919
law 28920
subst 28913 6 258 28918 28921
subst 28910 28870 183 28883 28922
mulS 258 1
law 28924
add0 28903
law 28926
subst 28908 28903 28909 28925 28927
subst 28908 28909 183 28923 28928
mp 28905 28906 28929
intro 28930
mp 28896 28902 28931
intro 28932
mp 28899 28900 28933
intro 28934
mp 28842 3280 28935
intro 28936
mp 28844 28891 28937
intro 28938
dne 28939
mp 28842 3280 28940
intro 28941
gen 28942
mp 267 28831 28943
intro 28944
dne 28945
intro 28946
mp 270 3280 23135
intro 28948
dne 28949
mp 262 28947 28950
mp 28825 3280 28951
intro 28952
gen 28953
mp 273 3280 28954
intro 28955
dne 28956
intro 28957
gen 28958
mp 28775 28814 28959
gen 28960
mp 276 28763 28961
intro 28962
gen 12466
mp 257 28963 28964
intro 28965
spec 213 1 3280
mp 207 28967 6961
intro 28968
gen 28969
mp 252 28966 28970
intro 28971
imp 132 89
= 236 235
= 235 19434
imp 28975 11317
imp 26506 28976
= 19434 236
imp 28978 1662
imp 1382 28979
all 28980
spec 241 5 3280
spec 28981 17 28982
spec 28977 1 28983
imp 28162 517
spec 221 17 3280
spec 28985 5 28986
mp 28973 28987 3280
mp 528 28984 28988
* 127 6
= 1 28990
refl 235
law 28992
subst 28991 235 236 3280 28993
mp 28974 28989 28994
subst 321 5 17 28995 4795
mp 37 3280 28996
intro 28997
= 19434 235
imp 28999 5460
imp 147 29000
* 142 208
= 29002 236
imp 29003 7225
imp 6996 29004
all 29005
spec 241 17 3280
spec 29006 5 29007
spec 29001 1 29008
mp 132 29009 3280
mp 237 29010 3280
mp 37 3280 29011
intro 29012
mp 28973 28998 29013
intro 29014
dne 29015
intro 29016
gen 29017
gen 29018
gen 29019
mp 245 28972 29020
intro 29021
= 27676 0
= 142 143
= 1 6779
refl 11661
law 29026
subst 29025 11661 127 11663 29027
subst 29024 0 1 6959 29028
subst 5461 128 17 3280 29029
intro 29030
= 28911 0
= 24752 0
imp 29033 206
spec 233 64 3280
spec 29034 1 29035
+ 10107 5
= 29037 1
= 1 28171
mulS 1 5
law 29040
refl 27676
law 29042
subst 29039 27676 28911 29041 29043
subst 29038 27676 0 3280 29044
mp 29032 29036 29045
mp 206 29031 29046
intro 29047
+ 28990 27676
+ 28990 0
= 29049 29050
+ 1 28171
= 29052 5273
= 28171 0
imp 29053 29054
+ 1 28176
= 29056 13
= 28176 5
imp 29057 29058
all 29059
spec 46 27676 3280
spec 29060 0 29061
spec 29055 28990 29062
* 142 183
+ 29064 28171
= 29065 1
* 128 6
* 13694 183
= 29068 1
* 17 6
* 127 183
= 29071 1
+ 29064 0
= 1 29073
add0 28990
law 29075
refl 29050
law 29077
subst 29074 29050 28990 29076 29078
= 1 29064
refl 28990
law 29081
subst 29080 28990 29070 3280 29082
subst 29072 28990 29050 29079 29083
* 1 183
= 29068 29085
refl 29067
law 29087
subst 29086 128 17 3280 29088
subst 29069 29070 29050 29084 29089
+ 10081 127
+ 64 29091
+ 1 29092
= 1 29068
* 13349 15626
+ 5 142
* 29096 20215
= 29097 1
+ 1 64
+ 29099 29091
+ 26766 1
+ 5 24752
= 29101 29102
spec 22 64 24095
spec 29103 29091 29104
* 1 15626
* 127 15626
+ 29106 29107
* 5 20215
* 142 20215
+ 29109 29110
= 29111 1
+ 29099 29107
+ 26766 29110
= 29114 29101
= 29110 1
+ 127 10081
spec 12948 10081 12949
+ 24915 163
+ 10671 161
= 29120 1
+ 127 163
+ 142 161
= 29123 143
refl 29122
law 29125
subst 29124 163 10081 15468 29126
= 29120 15616
spec 53 127 3280
refl 29119
law 29130
subst 29128 24915 127 29129 29131
subst 29121 29122 29117 29127 29132
* 142 246
+ 10671 1480
= 29134 29135
spec 26833 51 26834
spec 29136 5 29137
subst 29116 29119 29117 29133 29138
subst 29116 29117 29091 29118 29139
refl 29113
law 29141
subst 29115 29107 29091 29140 29142
+ 1 29110
= 29111 29144
= 29109 1
+ 52 64
+ 24145 10107
+ 1 10107
= 29148 29149
refl 29147
law 29151
subst 29150 52 1 24205 29152
spec 24212 5 24213
subst 29146 29147 29099 29153 29154
refl 29108
law 29156
subst 29145 29106 29099 29155 29157
subst 29112 29113 29100 29143 29158
* 29096 1
+ 59 1480
= 29160 29161
spec 79 127 24223
spec 29162 15626 29163
subst 29098 29108 29100 29159 29164
subst 29098 29100 29093 29105 29165
* 13349 6
* 29096 183
= 29168 29160
refl 29167
law 29170
subst 29169 6 15626 26545 29171
spec 12948 1 12949
subst 29086 128 13349 29173 29088
subst 29069 29167 29095 29172 29174
subst 29069 29095 29093 29166 29175
subst 29094 29067 29093 29176 29088
+ 29091 29099
+ 2459 142
+ 29179 26766
= 29180 1
+ 64 127
+ 1 29182
+ 10081 29183
+ 10107 142
+ 5 29185
+ 2459 29186
= 29187 1
+ 10081 29182
+ 1 29189
+ 2459 29185
+ 5 29191
= 29192 8
+ 2459 24752
+ 10107 15462
= 29194 29195
spec 26939 64 26940
spec 29196 127 29197
refl 29190
law 29199
subst 29193 29189 29092 29198 29200
spec 26939 1 26940
spec 25991 29182 29202
subst 29188 29190 29093 29201 29203
+ 127 29099
+ 10081 29205
+ 142 26766
+ 2459 29207
= 29208 15462
= 29207 1
+ 127 64
+ 1 29211
+ 142 10107
+ 5 29213
= 29214 8
spec 12948 64 12949
refl 29212
law 29217
subst 29215 29211 29182 29216 29218
spec 20260 64 24526
subst 29210 29212 29183 29219 29220
refl 29206
law 29222
subst 29209 29205 29183 29221 29223
+ 29179 1
+ 2459 143
= 29225 29226
+ 938 5
+ 29228 1
= 29229 26935
all 29230
spec 23 10081 3280
spec 29231 127 29232
spec 29227 29099 29233
subst 29181 29206 29184 29224 29234
subst 29181 29184 29093 29204 29235
+ 29091 27676
+ 29179 28171
= 29238 29225
= 28171 1
= 28171 59
subst 29241 6 15626 26545 29043
subst 29240 29106 29099 29155 29242
refl 29237
law 29244
subst 29239 27676 29099 29243 29245
= 29065 29052
= 29064 1
= 29064 1480
subst 29249 6 15626 26545 29082
subst 29248 29107 29091 29140 29250
refl 29049
law 29252
subst 29247 28990 29091 29251 29253
subst 29066 29237 29178 29246 29254
subst 29066 29178 29093 29236 29255
subst 29066 29093 29067 29177 29256
subst 29066 29067 29050 29090 29257
mp 29051 29063 29258
mp 29023 29048 29259
mp 5460 3280 29260
intro 29261
gen 29262
mp 131 3280 29263
intro 29264
dne 29265
intro 29266
intro 29267
gen 29268
gen 29269
gen 29270
mp 242 29022 29271
intro 29272
+ 5 208
= 29274 0
= 208 0
imp 29275 29276
imp 232 29277
all 29278
= 5273 0
imp 29280 1520
ind 232
mp 29281 29282 7329
= 9 0
nz 8
law 29285
s 18
= 29287 1
+ 17 6
= 1 29289
addS 5 1
law 29291
refl 29274
law 29293
subst 29290 29274 9 29292 29294
subst 29288 29274 0 3280 29295
mp 29284 29286 29296
intro 29297
dne 29298
intro 29299
intro 29300
gen 29301
mp 29279 29283 29302
gen 29303
mp 234 29273 29304
intro 29305
spec 16862 1 16863
spec 6909 5 29307
spec 16350 1 16351
mp 123 29309 3280
mp 202 29310 3280
mp 201 29308 29311
mp 219 29312 3280
mp 16844 16845 29313
intro 29314
dne 29315
intro 29316
intro 29317
gen 29318
gen 29319
mp 230 29306 29320
intro 29321
mp 207 28967 3280
spec 2026 1 3280
+ 702 5
= 29325 1
= 1 148
refl 150
law 29328
subst 29327 150 17 3280 29329
subst 296 17 150 29330 12474
= 29325 143
+ 51 13349
+ 127 208
+ 142 6
= 1 29335
= 29335 1
+ 142 15626
= 29338 1
+ 51 13694
= 29340 246
refl 20256
law 29342
subst 29341 128 13349 29173 29343
+ 142 246
+ 51 143
= 29345 29346
spec 24518 51 24519
spec 29347 1 29348
subst 29339 20256 29333 29344 29349
= 29335 143
refl 29334
law 29352
subst 29351 208 246 14799 29353
subst 29337 20255 29333 29350 29354
subst 29336 29334 29333 29355 29353
+ 15603 1
+ 6743 5
= 29358 1
+ 6743 1
= 29360 29346
spec 26004 127 26005
spec 29361 1 29362
subst 29359 20256 29333 29344 29363
= 29325 13
refl 806
law 29366
subst 29365 258 15603 15652 29367
subst 29326 29357 29333 29364 29368
subst 29326 29333 29334 29356 29369
subst 29332 208 5 27230 29370
subst 29326 150 17 29331 29371
mp 6900 29324 29372
intro 29373
mp 2028 3280 29374
intro 29375
gen 29376
mp 211 29323 29377
intro 29378
dne 29379
mp 6903 3280 29380
intro 29381
= 127 128
subst 29383 0 1 6959 20015
subst 8426 25 5 3280 29384
mp 37 3280 29385
intro 29386
dne 29387
mp 6903 3280 29388
intro 29389
mp 207 29382 29390
intro 29391
dne 29392
mp 6903 3280 29393
intro 29394
gen 29395
mp 122 3280 29396
intro 29397
dne 29398
intro 29399
intro 29400
gen 29401
gen 29402
mp 226 29322 29403
intro 29404
imp 201 89
= 8 183
imp 29407 89
all 29408
imp 29409 89
imp 29406 29410
all 29411
imp 221 29412
all 29413
imp 112 89
imp 29415 2149
all 29416
ind 221
mp 112 3280 7018
intro 29419
dne 29420
intro 29421
gen 29422
mp 29417 29418 29423
spec 190 1 3280
spec 189 17 29425
spec 28985 1 3280
imp 776 12134
spec 190 17 3280
spec 29428 1 29429
mp 136 29430 3280
subst 12110 208 5 27230 29431
mp 6903 3280 29432
intro 29433
mp 462 29427 29434
mp 454 29426 29435
subst 28158 208 5 27230 29436
mp 11183 3280 29437
intro 29438
gen 29439
mp 211 29323 29440
intro 29441
dne 29442
mp 29410 3280 29443
intro 29444
spec 112 6 3280
subst 28091 0 1 6959 29446
mp 29410 3280 29447
intro 29448
mp 207 29445 29449
intro 29450
dne 29451
intro 29452
gen 29453
intro 29454
gen 29455
mp 29414 29424 29456
mp 222 29405 29457
intro 29458
imp 29276 89
= 6 208
imp 29461 89
all 29462
imp 29463 89
imp 29460 29464
imp 213 29465
all 29466
= 0 208
imp 29468 89
all 29469
imp 29470 89
imp 1533 29471
ind 213
dne 18624
intro 29474
mp 29472 29473 29475
= 208 208
spec 29462 1 3280
refl 208
law 29479
mp 29477 29478 29480
intro 29481
intro 29482
intro 29483
gen 29484
mp 29467 29476 29485
mp 214 29459 29486
intro 29487
mp 201 29308 3280
spec 125 1 3280
spec 124 5 29490
subst 321 5 1 3280 4795
mp 5883 29491 29492
mp 219 29489 29493
mp 16844 16845 29494
intro 29495
intro 29496
gen 29497
gen 29498
mp 205 29488 29499
intro 29500
nz 1
law 29502
= 29274 12864
+ 1 6
= 29505 5273
= 6 0
imp 29506 29507
+ 1 183
= 29509 13
= 183 5
imp 29510 29511
all 29512
spec 46 208 3280
spec 29513 0 29514
spec 29508 5 29515
= 29289 1
= 1 20011
refl 12864
law 29519
subst 29518 12864 5 12866 29520
subst 26516 5 12864 29521 3280
+ 17 15626
= 29523 1
+ 17 246
= 29525 26525
spec 24362 51 24363
spec 29526 1 29527
subst 29524 25510 26513 26523 29528
= 29289 25
subst 29530 208 246 14799 29294
subst 29517 25509 26513 29529 29531
subst 29517 26513 7 26550 29532
subst 29517 7 12864 29522 29533
mp 29504 29516 29534
mp 29276 29503 29535
mp 89 3280 29536
intro 29537
gen 29538
mp 194 3280 29539
intro 29540
dne 29541
intro 29542
gen 29543
mp 197 29501 29544
intro 29545
spec 12169 1 3280
+ 258 5
= 29548 208
= 1 150
refl 25
law 29551
subst 29550 25 5 3280 29552
subst 321 5 25 29553 4795
= 29548 1
+ 51 42
s 25
s 150
= 1 29558
= 29558 1
+ 42 51
+ 13314 51
= 29562 1
+ 1 20215
spec 25511 17 25513
+ 1 20229
+ 5 15637
= 29567 8
refl 29566
law 29569
subst 29568 20229 20215 20230 29570
+ 13314 1
= 29572 24360
spec 22 17 24095
spec 29573 51 29574
subst 29563 29566 29564 29571 29575
subst 29563 29564 29556 29565 29576
s 42
= 1 29562
+ 42 0
s 29580
+ 13314 0
s 29582
= 29583 208
add0 42
law 29585
refl 29581
law 29587
subst 29584 29580 42 29586 29588
addS 42 0
law 29590
subst 29563 29581 29578 29589 29591
refl 29561
law 29593
subst 29579 29561 29578 29592 29594
= 29558 208
refl 29557
law 29597
subst 29596 25 42 13352 29598
subst 29560 29578 29561 29595 29599
subst 29560 29561 29556 29577 29600
subst 29559 29557 29556 29601 29598
+ 15603 5
= 29603 1
+ 51 150
= 29605 246
refl 26525
law 29607
subst 29606 25 42 13352 29608
= 29357 20256
spec 26004 17 26005
spec 29610 1 29611
subst 29604 26525 29556 29609 29612
= 29548 13
refl 184
law 29615
subst 29614 183 20215 20244 29616
subst 29555 26524 29556 29613 29617
subst 29555 29556 29557 29602 29618
subst 29549 25 5 29554 29619
mp 185 29547 29620
intro 29621
mp 12171 3280 29622
intro 29623
gen 29624
mp 122 3280 29625
intro 29626
dne 29627
intro 29628
gen 29629
gen 29630
mp 191 29546 29631
intro 29632
spec 145 1 3280
+ 128 5
= 29635 18
= 13821 128
= 13694 127
imp 29637 29638
= 21672 8
= 21671 5
imp 29640 29641
all 29642
spec 40 128 3280
spec 29643 17 29644
spec 29639 5 29645
+ 13694 17
= 29647 1
+ 1 13314
+ 148 5
= 1 29650
= 29650 1
+ 7423 5
= 29653 1
+ 5 13349
spec 32 127 24378
+ 17 13694
= 29657 25
refl 24360
law 29659
subst 29658 128 13349 29173 29660
+ 7423 1
+ 17 143
= 29662 29663
spec 24053 127 24054
spec 29664 1 29665
subst 29654 24360 29655 29661 29666
subst 29654 29655 29649 29656 29667
= 29650 13
refl 174
law 29670
subst 29669 150 13314 13638 29671
subst 29652 29572 29649 29668 29672
subst 29651 174 29649 29673 29671
+ 13349 5
+ 29096 17
= 29676 1
+ 1 150
+ 5 148
= 29679 8
refl 29678
law 29681
subst 29680 150 13314 13638 29682
+ 29096 1
= 29684 20259
spec 22 127 24095
spec 29685 5 29686
subst 29677 29678 29649 29683 29687
= 29647 42
refl 29635
law 29690
subst 29689 128 13349 29173 29691
subst 29648 29675 29649 29688 29692
subst 29648 29649 174 29674 29693
subst 29648 174 18 3280 29694
mp 29636 29646 29695
mp 129 29634 29696
intro 29697
mp 147 3280 29698
intro 29699
gen 29700
mp 177 3280 29701
intro 29702
dne 29703
intro 29704
gen 29705
gen 29706
gen 29707
mp 182 29633 29708
intro 29709
= 15546 161
imp 29711 89
all 29712
imp 29713 89
= 15558 1192
imp 29715 89
all 29716
imp 29717 89
+ 10081 1480
+ 1192 29719
= 29720 161
spec 29716 29719 3280
+ 2459 64
+ 15410 29723
= 29724 1112
= 1 9277
refl 620
law 29727
subst 29726 620 142 3280 29728
subst 2899 142 620 29729 12290
* 9277 5
+ 2459 29731
+ 15410 29732
* 9277 1
= 29733 29734
= 1 13694
refl 128
law 29737
subst 29736 128 17 3280 29738
subst 296 17 128 29739 12474
= 29733 1
+ 10081 938
+ 12347 29742
+ 64 29743
* 620 128
* 9277 13694
= 1 29746
= 29746 1
+ 5 384
* 29749 13349
+ 17 653
* 29751 29096
= 29752 1
+ 64 10081
+ 12347 938
+ 29754 29755
+ 10107 2459
+ 991 10798
+ 29757 29758
= 29759 1
+ 10081 29755
+ 64 29761
+ 2459 29758
+ 10107 29763
= 29764 24752
+ 2459 24024
+ 991 15462
= 29766 29767
spec 26939 12347 26940
spec 29768 938 29769
refl 29762
law 29771
subst 29765 29761 29743 29770 29772
+ 29757 1
= 29774 29195
spec 24862 10081 24863
spec 29775 29755 29776
subst 29760 29762 29744 29773 29777
* 5 13349
* 384 13349
+ 29779 29780
* 17 29096
* 653 29096
+ 29782 29783
= 29784 1
+ 29754 29780
+ 29757 29783
= 29787 29774
= 29783 1
+ 1336 1192
+ 10946 15410
= 29791 1
+ 12347 1192
+ 991 15410
= 29794 24024
spec 24587 127 24588
refl 29793
law 29797
subst 29795 1192 938 29796 29798
+ 1 15410
= 29791 29800
refl 29790
law 29802
subst 29801 1336 12347 24589 29803
subst 29792 29793 29755 29799 29804
* 653 8
+ 10946 1606
= 29806 29807
spec 14104 1 14105
spec 29808 127 29809
subst 29789 29790 29755 29805 29810
refl 29786
law 29812
subst 29788 29780 29755 29811 29813
+ 1 29783
= 29784 29815
= 29782 1
+ 59 10081
+ 69 2459
= 29819 15463
refl 29818
law 29821
subst 29820 59 64 10120 29822
spec 24161 1 24162
spec 72 127 29824
subst 29817 29818 29754 29823 29825
refl 29781
law 29827
subst 29816 29779 29754 29826 29828
subst 29785 29786 29756 29814 29829
* 29751 1
+ 70 1606
= 29831 29832
* 150 1
+ 302 59
= 29834 29835
all 29836
spec 80 5 3280
spec 29837 384 29838
spec 29833 13349 29839
subst 29753 29781 29756 29830 29840
subst 29753 29756 29744 29778 29841
* 29749 128
* 29751 13694
= 29844 29831
refl 29843
law 29846
subst 29845 128 13349 29173 29847
* 1 13694
= 29746 29849
spec 13421 5 13422
refl 29745
law 29852
subst 29850 620 29749 29851 29853
subst 29748 29843 29750 29848 29854
subst 29748 29750 29744 29842 29855
subst 29747 29745 29744 29856 29853
+ 12347 10081
+ 64 29858
+ 938 29859
+ 991 2459
+ 10107 29861
+ 10798 29862
= 29863 1
+ 938 29858
+ 64 29865
+ 10798 29861
+ 10107 29867
= 29868 24752
= 29867 1
+ 938 10081
+ 12347 29871
+ 10798 2459
+ 991 29873
= 29874 24024
+ 10798 1
+ 1 10798
= 29876 29877
spec 15 938 3280
spec 29878 10081 29879
refl 29872
law 29881
subst 29875 29871 29742 29880 29882
+ 10798 24024
+ 991 29876
= 29884 29885
+ 10896 8
+ 10896 1
+ 5 29888
= 29887 29889
all 29890
spec 34 938 3280
spec 29891 12347 29892
spec 29886 10081 29893
subst 29870 29872 29743 29883 29894
refl 29866
law 29896
subst 29869 29865 29743 29895 29897
+ 10798 24752
+ 10107 29876
= 29899 29900
spec 29891 64 29892
spec 29901 29858 29902
subst 29864 29866 29744 29898 29903
* 620 1
+ 10081 29905
+ 938 29906
+ 10798 29732
= 29908 29876
= 29732 1
+ 64 12347
+ 10081 29911
+ 10107 991
+ 2459 29913
= 29914 1
+ 10081 12347
+ 64 29916
+ 2459 991
+ 10107 29918
= 29919 24752
spec 15464 12347 15465
refl 29917
law 29922
subst 29920 29916 29858 29921 29923
spec 29196 12347 29197
subst 29915 29917 29859 29924 29925
= 29732 15462
= 29731 1
* 29749 1
* 29751 5
= 29930 1
+ 59 1336
+ 69 10946
= 29933 1
+ 64 1336
+ 10107 10946
= 29936 24752
refl 29935
law 29938
subst 29937 1336 12347 24589 29939
= 29933 14073
refl 29932
law 29942
subst 29941 59 64 10120 29943
subst 29934 29935 29911 29940 29944
spec 29833 1 29839
subst 29931 29932 29911 29945 29946
= 29731 64
refl 29905
law 29949
subst 29948 620 29749 29851 29950
subst 29928 29929 29911 29947 29951
refl 29906
law 29953
subst 29927 29905 29911 29952 29954
subst 29910 29912 29859 29926 29955
refl 29907
law 29957
subst 29909 29906 29859 29956 29958
+ 1 29732
= 29733 29960
+ 1192 29906
refl 29962
law 29963
subst 29961 1192 938 29796 29964
subst 29741 29907 29860 29959 29965
subst 29741 29860 29744 29904 29966
subst 29741 29744 29745 29857 29967
subst 29735 128 17 29740 29968
subst 29725 620 142 29730 29969
mp 29721 29722 29970
intro 29971
mp 29718 3280 29972
intro 29973
gen 29974
mp 131 3280 29975
intro 29976
dne 29977
mp 29714 3280 29978
intro 29979
gen 29980
mp 146 3280 29981
intro 29982
dne 29983
intro 29984
intro 29985
gen 29986
gen 29987
gen 29988
gen 29989
mp 173 29710 29990
intro 29991
+ 7424 1
= 29993 148
imp 29994 89
all 29995
imp 29996 89
+ 1195 1
= 29998 7424
imp 29999 89
all 30000
imp 30001 89
+ 7424 8
= 30003 148
spec 30000 8 3280
+ 1195 18
= 30006 13349
+ 9277 1
= 30006 30008
= 30006 1
+ 5 20251
+ 1 30011
+ 620 128
+ 9277 13694
= 1 30014
= 30014 1
+ 29749 13349
+ 29751 29096
= 30018 1
+ 1 20251
+ 5 30020
spec 32 20251 24378
+ 384 13349
+ 5 30023
+ 653 29096
+ 17 30025
= 30026 25
= 30025 1
+ 1 7424
+ 5 1195
= 30030 8
spec 13421 127 13422
refl 30029
law 30033
subst 30031 7424 20251 30032 30034
+ 660 8
+ 5 2556
= 30036 30037
all 30038
spec 34 384 3280
spec 30039 1 30040
spec 6675 127 30041
subst 30028 30029 30020 30035 30042
refl 30024
law 30044
subst 30027 30023 30020 30043 30045
+ 29751 1
+ 17 1555
= 30047 30048
spec 24053 384 24054
spec 30049 13349 30050
subst 30019 30024 30021 30046 30051
subst 30019 30021 30012 30022 30052
+ 29749 128
+ 29751 13694
= 30055 30047
refl 30054
law 30057
subst 30056 128 13349 29173 30058
+ 1 13694
= 30014 30060
refl 30013
law 30062
subst 30061 620 29749 29851 30063
subst 30016 30054 30017 30059 30064
subst 30016 30017 30012 30053 30065
subst 30015 30013 30012 30066 30063
+ 20251 13
+ 142 653
+ 30069 13766
= 30070 1
+ 1 29749
+ 127 30072
+ 5 29751
+ 142 30074
= 30075 1
+ 127 29749
+ 1 30077
+ 142 29751
+ 5 30079
= 30080 8
+ 142 25
= 30082 29663
spec 24518 5 24519
spec 30083 384 30084
refl 30078
law 30086
subst 30081 30077 30011 30085 30087
spec 20260 29749 24526
subst 30076 30078 30012 30088 30089
+ 384 13
+ 127 30091
+ 653 13766
+ 142 30093
= 30094 143
= 30093 1
+ 1 620
+ 5 9277
= 30098 8
refl 30097
law 30100
subst 30099 620 29749 29851 30101
spec 6675 5 30041
subst 30096 30097 30072 30102 30103
refl 30092
law 30105
subst 30095 30091 30072 30104 30106
+ 30069 1
+ 142 1555
= 30108 30109
= 13832 24515
all 30111
spec 23 127 3280
spec 30112 384 30113
spec 30110 13 30114
subst 30071 30092 30073 30107 30115
subst 30071 30073 30012 30090 30116
+ 20251 8
+ 30069 18
= 30119 30108
refl 30118
law 30121
subst 30120 8 13 13784 30122
+ 1 18
= 30006 30124
refl 30003
law 30126
subst 30125 7424 20251 30032 30127
subst 30010 30118 30068 30123 30128
subst 30010 30068 30012 30117 30129
subst 30010 30012 30013 30067 30130
subst 30009 128 17 29740 30131
subst 30007 620 142 29730 30132
mp 30004 30005 30133
intro 30134
mp 30002 3280 30135
intro 30136
gen 30137
mp 131 3280 30138
intro 30139
dne 30140
mp 29997 3280 30141
intro 30142
gen 30143
mp 146 3280 30144
intro 30145
dne 30146
intro 30147
intro 30148
gen 30149
gen 30150
gen 30151
gen 30152
mp 160 29992 30153
intro 30154
= 20258 17
spec 12152 8 3280
+ 384 18
= 30158 1
= 30158 13
= 1 21671
subst 30161 13694 127 3280 21789
subst 1889 127 13694 30162 15181
+ 1 29096
+ 21671 5
= 1 30165
= 30165 1
+ 21963 5
= 30168 1
+ 5 12277
spec 32 142 24378
+ 17 620
= 30172 25
spec 6773 1 6774
refl 20259
law 30175
subst 30173 143 12277 30174 30176
+ 21963 1
+ 17 1397
= 30178 30179
spec 24053 142 24054
spec 30180 1 30181
subst 30169 20259 30170 30177 30182
subst 30169 30170 30164 30171 30183
= 30165 13
spec 6773 5 6774
refl 13821
law 30187
subst 30185 13694 29096 30186 30188
subst 30167 29684 30164 30184 30189
subst 30166 13821 30164 30190 30188
+ 142 13
+ 384 13766
= 30193 1
+ 5 21671
= 30195 8
refl 30060
law 30197
subst 30196 13694 29096 30186 30198
spec 6676 1 6677
spec 24517 5 30200
subst 30194 30060 30164 30199 30201
= 30158 1397
refl 20258
law 30204
subst 30203 8 13 13784 30205
subst 30159 30192 30164 30202 30206
subst 30159 30164 13821 30191 30207
subst 30160 13694 127 30163 30208
subst 30159 128 17 29740 30209
mp 30156 30157 30210
intro 30211
mp 12154 3280 30212
intro 30213
gen 30214
mp 131 3280 30215
intro 30216
dne 30217
mp 1382 3280 30218
intro 30219
gen 30220
mp 131 3280 30221
intro 30222
dne 30223
intro 30224
intro 30225
gen 30226
gen 30227
gen 30228
mp 141 30155 30229
intro 30230
= 12864 1
spec 121 0 3280
= 20011 1
subst 30234 5 1 3280 12866
mp 30232 30233 30235
intro 30236
intro 30237
gen 30238
gen 30239
mp 126 30231 30240
intro 30241
= 14772 208
spec 115 51 3280
= 1 6
subst 30245 208 246 14799 29480
subst 14777 246 208 30246 14774
mp 30243 30244 30247
intro 30248
gen 30249
mp 118 30242 30250
intro 30251
spec 110 1 3280
mp 3 30253 11860
intro 30254
gen 30255
mp 113 30252 30256
intro 30257
= 5273 1
spec 105 0 3280
mp 30259 30260 14782
intro 30261
gen 30262
mp 108 30258 30263
intro 30264
* 1 0
= 30266 0
spec 100 0 3280
mul0 1
law 30269
mp 30267 30268 30270
intro 30271
gen 30272
mp 103 30265 30273
intro 30274
spec 95 1 3280
mp 56 30276 14680
intro 30277
gen 30278
mp 98 30275 30279
intro 30280
spec 90 51 3280
mp 53 30282 24205
intro 30283
gen 30284
mp 93 30281 30285
intro 30286
* 69 208
* 17 236
= 30288 30289
imp 84 30290
all 30291
* 59 0
* 5 30266
= 30293 30294
ind 84
* 69 0
= 30297 1
= 7035 70
= 1 12426
refl 30266
law 30301
subst 30300 30266 0 30270 30302
refl 12426
law 30304
subst 30299 0 30266 30303 30305
= 1 7035
mul0 5
law 30308
subst 30307 12426 0 30309 30305
subst 6953 12426 30294 30306 30310
mul0 59
law 30312
subst 30298 0 30294 30311 30313
mp 30295 30296 30314
* 502 6
= 30316 1
+ 82 69
* 502 5
+ 30319 502
= 30320 1
+ 83 69
+ 27154 502
= 30323 1
+ 59 5
* 17 30325
+ 69 17
* 127 30327
= 30328 302
= 1 29070
mulS 5 1
law 30331
refl 236
law 30333
subst 30330 236 30325 30332 30334
refl 30326
law 30336
subst 30329 30325 236 30335 30337
= 1 30328
* 127 281
+ 27154 302
= 30340 30341
spec 24927 59 24928
spec 30342 5 30343
subst 30339 30326 30322 30344 30337
subst 30324 30326 30289 30338 30345
= 30320 26325
refl 30318
law 30348
subst 30347 82 83 3280 30349
subst 30321 30322 30289 30346 30350
mulS 69 1
law 30352
subst 30317 30318 30289 30351 30353
intro 30354
gen 30355
mp 30292 30315 30356
gen 30357
gen 30358
mp 87 30287 30359
intro 30360
* 2654 5
= 30362 1
* 1 18
* 5 2654
= 30365 1
+ 1432 64
+ 10081 10107
= 30368 1
+ 70 64
+ 163 10107
= 30371 6974
spec 66 1 3280
spec 65 5 30373
refl 30370
law 30375
subst 30372 64 59 30374 30376
= 30368 29149
spec 65 17 30373
refl 30367
law 30380
subst 30378 1432 70 30379 30381
subst 30369 30370 77 30377 30382
* 5 128
+ 10081 59
= 30384 30385
spec 73 17 24197
spec 30386 5 30387
subst 30366 30367 77 30383 30388
* 2654 1
* 1 2654
= 30390 30391
spec 66 18 3280
spec 30392 1 30393
subst 30363 30364 77 30389 30394
gen 30395
gen 30396
gen 30397
mp 81 30361 30398
intro 30399
* 17 29274
+ 69 235
= 30401 30402
imp 72 30403
all 30404
* 5 5273
+ 59 12426
= 30406 30407
ind 72
* 17 12864
= 30410 1
= 69 1
+ 59 0
+ 69 0
= 30414 281
refl 30413
law 30416
subst 30415 0 12426 30310 30417
= 1 30414
add0 59
law 30420
subst 30419 30413 59 30421 30417
subst 30412 30413 30407 30418 30422
= 30410 70
refl 30406
law 30425
subst 30424 5273 1 14782 30426
subst 30411 59 30407 30423 30427
mp 30408 30409 30428
* 127 29289
= 30430 1
* 17 9
* 127 29287
= 30433 1
+ 68 17
* 127 18
+ 30436 127
= 30437 1
+ 71 17
+ 502 163
+ 30440 127
= 30441 1
+ 70 17
+ 69 30443
+ 163 127
+ 502 30445
= 30446 2305
mulS 17 1
law 30448
subst 28991 235 30443 30449 28993
refl 30444
law 30451
subst 30447 30443 235 30450 30452
+ 30440 1
+ 502 6974
= 30454 30455
+ 6927 1
+ 2336 8
= 30457 30458
all 30459
spec 23 69 3280
spec 30460 70 30461
spec 30456 17 30462
subst 30442 30444 30402 30453 30463
= 30437 13349
refl 30435
law 30466
subst 30465 68 71 3280 30467
subst 30438 30439 30402 30464 30468
mulS 17 8
law 30470
subst 30434 30435 30402 30469 30471
= 30430 302
refl 30401
law 30474
subst 30473 29274 9 29292 30475
subst 30431 30432 30402 30472 30476
intro 30477
gen 30478
mp 30405 30429 30479
gen 30480
gen 30481
mp 75 30400 30482
intro 30483
= 236 28003
imp 65 30485
all 30486
= 30266 48
ind 65
= 12426 1
= 1 11863
spec 49 1 3280
refl 48
law 30493
subst 30491 48 0 30492 30494
subst 30490 0 48 30495 30270
mp 30488 30489 30496
= 29070 1
= 30327 1
+ 64 5
= 1 16360
spec 62 1 3280
spec 61 5 30502
refl 28003
law 30504
subst 30501 28003 30500 30503 30505
= 30327 42
refl 30325
law 30508
subst 30507 59 64 3280 30509
subst 30499 30500 28003 30506 30510
subst 30498 30325 28003 30511 30332
intro 30512
gen 30513
mp 30487 30497 30514
gen 30515
mp 67 30484 30516
intro 30517
* 6 208
+ 236 208
= 30519 30520
imp 61 30521
all 30522
+ 30266 0
= 28796 30524
ind 61
= 28800 1
+ 12426 0
= 1 30528
add0 30266
law 30530
refl 30524
law 30532
subst 30529 30524 30266 30531 30533
subst 6953 30266 30524 30534 30303
subst 30527 0 30524 30535 28804
mp 30525 30526 30536
* 183 6
= 30538 1
+ 1788 183
= 30540 1
+ 60 6
+ 69 5
+ 30543 183
= 30544 1
+ 60 5
s 30546
+ 30543 17
s 30548
= 30549 1
+ 30325 1
s 30551
+ 30327 5
s 30553
= 30554 1
+ 30325 208
+ 30327 6
= 30557 29505
refl 30556
law 30559
subst 30558 30325 236 30335 30560
= 1 30557
addS 30325 1
law 30563
subst 30562 30556 30552 30564 30560
subst 30555 30556 30520 30561 30565
= 30549 208
+ 30543 1
+ 281 5
= 30568 30569
+ 590 1
+ 2305 5
= 30571 30572
all 30573
spec 29 59 3280
spec 30574 1 30575
spec 30570 5 30576
refl 30547
law 30578
subst 30567 30546 30551 30577 30579
subst 30550 30552 30520 30566 30580
addS 60 5
law 30582
subst 30545 30547 30520 30581 30583
= 30540 29509
subst 30585 58 60 3280 28921
subst 30541 30542 30520 30584 30586
mulS 6 1
law 30588
subst 30539 28919 30520 30587 30589
intro 30590
gen 30591
mp 30523 30537 30592
gen 30593
mp 63 30518 30594
intro 30595
* 51 208
= 30597 208
imp 56 30598
all 30599
* 51 0
= 30601 0
ind 56
mul0 51
law 30604
mp 30602 30603 30605
* 51 6
= 30607 1
+ 55 51
+ 350 51
= 30610 1
+ 55 0
s 30612
+ 350 0
s 30614
= 30615 1
subst 14792 55 1 3280 14794
= 30615 208
add0 55
law 30619
refl 30613
law 30621
subst 30618 30612 55 30620 30622
subst 30616 14762 208 30617 30623
addS 55 0
law 30625
subst 30611 30613 208 30624 30626
mulS 51 1
law 30628
subst 30608 30609 208 30627 30629
intro 30630
gen 30631
mp 30600 30606 30632
mp 57 30596 30633
intro 30634
= 24145 1
+ 30266 1
+ 12426 5
= 30638 1
= 30638 13
refl 30637
law 30641
subst 30640 30266 0 30270 30642
subst 30639 2 1 11860 30643
mulS 1 0
law 30645
subst 30636 30637 1 30644 30646
gen 30647
mp 54 30635 30648
intro 30649
* 0 208
= 30651 0
imp 49 30652
all 30653
* 0 0
= 30655 0
ind 49
mul0 0
law 30658
mp 30656 30657 30659
* 0 6
= 30661 1
+ 48 0
+ 11863 0
= 30664 1
add0 48
law 30666
subst 30665 48 0 3280 30667
mulS 0 1
law 30669
subst 30662 30663 0 30668 30670
intro 30671
gen 30672
mp 30654 30660 30673
mp 50 30650 30674
intro 30675
= 128 25
imp 30677 5460
= 143 8
imp 30679 7225
all 30680
spec 40 17 3280
spec 30681 5 30682
spec 30678 1 30683
= 150 1
= 13314 1
spec 14 5 14773
subst 30686 13 8 30687 3280
subst 30685 42 8 30688 13352
mp 36 30684 30689
intro 30690
gen 30691
gen 30692
gen 30693
mp 47 30676 30694
intro 30695
+ 17 208
= 30697 29274
imp 30698 37
imp 38 30699
all 30700
= 12864 5273
imp 30702 119
ind 38
subst 30234 5273 1 14782 3280
subst 2351 12864 1 30705 29521
intro 30706
mp 30703 30704 30707
= 29557 9
inj 25 8
law 30710
+ 127 6
= 30712 1
subst 30713 29274 9 29292 3280
= 1 30712
addS 17 1
law 30716
refl 30697
law 30718
subst 30715 30697 29557 30717 30719
subst 29560 30697 9 30714 30720
mp 30709 30711 30721
mp 36 3280 30722
intro 30723
intro 30724
gen 30725
mp 30701 30708 30726
gen 30727
gen 30728
mp 41 30696 30729
intro 30730
+ 127 18
= 30732 1
+ 2654 5
= 30734 1
+ 13766 1
+ 13881 1
= 30737 24779
spec 24053 17 24054
spec 30738 1 30739
= 30734 13
spec 13350 5 13351
refl 19
law 30743
subst 30741 18 13766 30742 30744
subst 30735 30736 31 30740 30745
= 1 30734
+ 2654 1
= 30748 24778
spec 20275 5 20276
spec 30749 1 30750
subst 30747 19 20 30751 30744
subst 30733 19 31 30746 30752
gen 30753
gen 30754
gen 30755
mp 35 30731 30756
intro 30757
+ 17 13
+ 150 17
= 1 30760
spec 20275 1 20276
spec 24052 5 30762
refl 26
law 30764
subst 30761 26 30759 30763 30765
= 30732 128
refl 20
law 30768
subst 30767 8 13 13784 30769
subst 30733 30759 26 30766 30770
subst 30735 20 26 30771 30751
gen 30772
gen 30773
gen 30774
mp 30 30758 30775
intro 30776
+ 18 208
+ 17 29274
= 30778 30779
imp 21 30780
all 30781
+ 8 0
+ 5 5273
= 30783 30784
ind 21
+ 18 0
= 30787 1
= 18 25
= 1 12864
refl 5273
law 30791
subst 30790 5273 1 14782 30792
subst 30789 1 5273 30793 8451
add0 8
law 30795
subst 30788 8 30784 30794 30796
mp 30785 30786 30797
+ 2654 6
= 30799 1
s 19
s 30734
= 30802 1
s 20
s 30732
= 30805 1
+ 17 9
+ 127 29287
= 30808 128
refl 30807
law 30810
subst 30809 9 29274 29295 30811
= 1 30808
addS 17 8
law 30814
subst 30813 30807 30804 30815 30811
subst 30806 30807 30779 30812 30816
= 30802 208
refl 30801
law 30819
subst 30818 19 20 3280 30820
subst 30803 30804 30779 30817 30821
addS 18 1
law 30823
subst 30800 30801 30779 30822 30824
intro 30825
gen 30826
mp 30782 30798 30827
gen 30828
gen 30829
mp 24 30777 30830
intro 30831
= 29274 26508
imp 14 30833
all 30834
= 5273 2
ind 14
= 1 13822
refl 2
law 30839
subst 30838 2 1 11860 30840
subst 30232 1 2 30841 14782
mp 30836 30837 30842
s 13
= 1 26511
spec 11 1 3280
spec 10 5 30846
subst 30845 26508 30844 30847 26556
= 29287 208
refl 9
law 30850
subst 30849 8 13 3280 30851
subst 29288 30844 26508 30848 30852
subst 29517 9 26508 30853 29292
intro 30854
gen 30855
mp 30835 30843 30856
gen 30857
mp 16 30832 30858
intro 30859
+ 6 208
s 29274
= 30861 30862
imp 10 30863
all 30864
+ 208 0
= 30866 14778
ind 10
+ 6 0
= 30869 1
subst 29461 1 5273 30793 29480
add0 208
law 30872
subst 30870 208 14778 30871 30873
mp 30867 30868 30874
+ 183 6
= 30876 1
s 7
s 26514
= 30879 1
s 9
s 29287
= 30882 208
refl 30881
law 30884
subst 30883 9 29274 29295 30885
= 30879 208
refl 30878
law 30888
subst 30887 7 9 3280 30889
subst 30880 30881 30862 30886 30890
addS 6 1
law 30892
subst 30877 30878 30862 30891 30893
intro 30894
gen 30895
mp 30865 30875 30896
gen 30897
mp 12 30860 30898
intro 30899
+ 0 208
= 30901 208
imp 3 30902
all 30903
+ 0 0
= 30905 0
ind 3
mp 30906 30907 8447
+ 0 6
= 30909 1
s 2
s 13822
= 30912 208
refl 30911
law 30914
subst 30913 2 1 3280 30915
addS 0 1
law 30917
subst 30910 30911 208 30916 30918
intro 30919
gen 30920
mp 30904 30908 30921
mp 4 30900 30922"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 8
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 8
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 9
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part18.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 8 result13
    (link Peanis.Theory.pa target part13.rest 7 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 9 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 6 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 = 0) → (n2 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n0) → False)) → False) → ((((n0 * n2) + n7) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n0 * n2)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ (n0 * n2)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n0 * n2)) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n3) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n5 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n5) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n5 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n6)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n0)) ∧ (((n0 * n2) + n7) = n1))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n0 * n2))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ (n0 * n2)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n0 * n2)) * n8))) + n3)))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)))))))) ∧ ((n8 * n7) = n3))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n3 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n5 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n5))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n5 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → (n4 = n6)))))))))))))) :=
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
