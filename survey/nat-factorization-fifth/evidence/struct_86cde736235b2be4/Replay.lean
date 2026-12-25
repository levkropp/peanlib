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
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
* 3 28
+ 33 1
= 5 34
imp 35 7
all 36
imp 37 7
imp 38 7
imp 32 39
imp 40 7
s 5
+ 42 3
v n9
= 43 44
imp 45 7
all 46
imp 47 7
s 11
+ 49 3
* 42 13
s 51
= 50 52
imp 53 7
all 54
imp 55 7
v n4
* 3 52
+ 58 11
= 57 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 56 64
imp 65 7
* 42 11
s 67
+ 68 3
s 42
* 70 13
s 71
= 69 72
imp 73 7
all 74
imp 75 7
* 3 72
+ 77 67
= 57 78
imp 79 7
all 80
imp 81 7
imp 82 7
imp 76 83
imp 84 7
imp 66 85
imp 48 86
all 87
all 88
v n6
s 90
+ 91 3
v n7
s 93
* 94 11
s 95
= 92 96
imp 97 7
all 98
imp 99 7
* 3 96
+ 101 90
= 5 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 109 7
imp 89 110
imp 111 7
imp 112 7
imp 41 113
imp 114 7
imp 115 7
all 116
imp 117 7
imp 118 7
all 119
imp 120 7
= 4 90
imp 122 7
all 123
imp 124 7
= 12 93
imp 126 7
all 127
imp 128 7
= 3 90
imp 19 130
imp 129 131
all 132
imp 133 7
imp 125 134
imp 135 7
+ 93 3
= 137 1
imp 138 7
all 139
imp 140 7
= 13 0
imp 141 142
= 57 0
imp 144 142
v n12
* 11 146
s 147
+ 148 3
= 149 72
imp 150 7
all 151
imp 152 7
+ 77 147
= 57 154
imp 155 7
all 156
imp 157 7
imp 158 7
imp 153 159
imp 160 7
imp 66 161
imp 48 162
all 163
all 164
s 13
+ 166 3
= 167 96
imp 168 7
all 169
imp 170 7
+ 101 13
= 5 172
imp 173 7
all 174
imp 175 7
imp 176 7
imp 171 177
imp 178 7
imp 179 7
imp 165 180
imp 181 7
imp 182 7
imp 41 183
imp 184 7
imp 185 7
all 186
imp 187 7
imp 188 7
all 189
imp 190 7
* 3 11
v n5
= 192 193
imp 194 7
imp 191 195
imp 196 7
imp 197 7
all 198
imp 199 7
= 4 93
imp 201 7
all 202
imp 203 7
imp 144 7
* 93 3
= 206 11
imp 207 7
all 208
imp 209 7
imp 210 7
imp 205 211
imp 204 212
imp 213 7
imp 200 214
imp 215 7
imp 216 7
imp 145 217
imp 218 7
imp 219 7
imp 143 220
imp 221 7
imp 222 7
all 223
imp 224 7
imp 136 225
imp 136 7
= 5 0
imp 227 228
imp 229 7
imp 226 230
imp 231 7
+ 1 3
= 233 90
imp 234 7
all 235
imp 236 7
+ 1 11
= 238 193
imp 237 239
+ 90 3
= 241 1
imp 242 7
all 243
imp 244 7
= 11 0
imp 245 246
imp 247 7
imp 240 248
imp 249 7
= 3 0
imp 246 251
= 233 5
imp 253 7
all 254
imp 255 7
= 50 13
imp 257 7
all 258
imp 259 7
* 5 11
+ 261 3
= 262 193
imp 263 7
imp 260 264
imp 265 7
imp 266 7
all 267
imp 268 7
imp 256 269
imp 270 7
imp 252 271
imp 272 7
+ 13 3
= 274 11
imp 275 7
all 276
imp 277 7
imp 273 278
imp 250 279
imp 232 280
imp 121 281
all 282
all 283
all 284
all 285
imp 26 286
all 287
all 288"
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
imp 215 330
all 348
all 349
s 142
+ 351 1
v n5
s 353
= 352 354
imp 355 89
all 356
imp 357 89
* 351 5
+ 359 127
= 360 353
* 351 1
+ 362 17
= 363 353
imp 364 219
imp 361 365
imp 358 366
all 367
all 368
all 369
all 370
all 371
all 372
+ 258 1
= 374 353
imp 375 89
all 376
imp 377 89
* 142 127
+ 379 17
= 380 353
imp 381 89
imp 378 382
imp 383 89
= 7 353
imp 385 89
all 386
imp 387 89
* 142 5
+ 389 1
= 390 353
imp 391 89
imp 388 392
imp 393 89
= 127 5
= 17 1
imp 396 89
imp 395 397
imp 398 89
imp 394 399
imp 384 400
all 401
all 402
all 403
all 404
all 405
all 406
imp 295 320
= 7 142
imp 409 89
all 410
imp 411 89
* 127 17
+ 413 1
= 414 142
imp 415 89
imp 412 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 301 421
imp 422 89
imp 408 423
imp 424 89
imp 314 285
imp 425 426
imp 301 427
all 428
all 429
all 430
all 431
imp 314 282
imp 425 433
all 434
all 435
all 436
all 437
imp 320 206
imp 326 288
imp 440 89
imp 439 441
imp 442 89
all 283
imp 444 89
imp 443 445
all 446
all 447
all 448
= 352 127
imp 450 89
all 451
imp 452 89
s 148
+ 454 1
= 455 150
imp 456 89
all 457
imp 458 89
imp 123 459
imp 453 460
all 461
all 462
all 463
all 464
* 17 6
= 374 466
imp 467 89
all 468
imp 469 89
imp 443 470
imp 326 471
all 472
all 473
all 474
+ 163 1
= 476 142
imp 477 89
all 478
imp 479 89
imp 219 480
imp 480 219
imp 482 89
imp 481 483
imp 484 89
imp 425 485
imp 301 486
all 487
all 488
all 489
all 490
= 25 127
imp 492 89
all 493
imp 494 89
imp 495 216
imp 132 206
imp 497 89
imp 496 498
imp 499 89
imp 500 496
all 501
all 502
all 503
imp 188 123
all 505
all 506
imp 285 425
all 508
all 509
all 510
all 511
imp 443 89
all 513
imp 514 89
all 515
all 516
s 51
+ 518 1
* 51 5
s 520
= 519 521
imp 522 89
all 523
imp 524 89
* 1 521
+ 526 51
= 17 527
imp 528 89
all 529
imp 530 89
imp 531 89
imp 525 532
imp 533 89
= 184 0
imp 535 89
all 536
imp 537 89
* 183 127
s 539
= 7 540
imp 541 89
all 542
imp 543 89
* 1 540
+ 545 5
= 142 546
imp 547 89
all 548
imp 549 89
imp 550 89
imp 544 551
imp 552 89
* 183 5
s 554
+ 555 1
s 183
* 557 127
s 558
= 556 559
imp 560 89
all 561
imp 562 89
* 1 559
+ 564 554
= 142 565
imp 566 89
all 567
imp 568 89
imp 569 89
imp 563 570
imp 571 89
imp 553 572
imp 538 573
all 574
all 575
imp 534 89
imp 576 577
imp 578 89
imp 579 89
imp 534 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
= 246 69
imp 589 89
all 590
imp 591 89
imp 250 592
imp 326 593
all 594
all 595
= 302 17
imp 597 89
all 598
imp 599 89
= 302 69
imp 601 89
all 602
imp 603 89
imp 600 604
all 605
all 606
all 607
= 25 69
imp 609 89
all 610
imp 611 89
imp 250 612
all 613
all 614
= 8 127
imp 616 89
all 617
imp 618 89
= 59 17
imp 620 89
all 621
imp 622 89
imp 619 623
imp 250 624
all 625
imp 136 89
imp 626 627
imp 628 89
imp 629 89
imp 250 630
imp 631 89
imp 632 89
all 633
imp 634 89
all 635
all 636
* 540 1
+ 638 5
= 639 142
imp 640 89
all 641
imp 642 89
imp 643 89
imp 544 644
imp 645 89
imp 646 553
all 647
all 648
all 649
all 650
imp 553 89
all 652
imp 653 89
all 654
all 655
all 656
* 5 5
* 5 658
s 659
= 58 660
imp 661 89
all 662
imp 663 89
imp 250 664
all 665
* 413 59
* 163 70
= 667 668
all 669
all 670
all 671
all 672
= 246 142
imp 674 89
all 675
imp 676 89
= 8 142
imp 678 89
all 679
imp 680 89
= 59 353
imp 682 89
all 683
imp 684 89
imp 681 685
imp 250 686
all 687
* 183 353
s 689
* 690 5
* 258 353
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 330 702
imp 495 703
imp 688 704
imp 677 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 127
imp 722 89
all 723
imp 724 89
imp 219 725
imp 250 726
all 727
* 6 142
s 729
* 730 1
* 258 142
s 732
* 733 17
s 734
= 731 735
imp 736 89
all 737
imp 738 89
imp 280 739
all 740
imp 741 89
all 742
imp 743 89
imp 728 744
imp 326 745
all 746
all 747
s 263
+ 413 5
* 749 750
+ 17 751
* 1 750
+ 753 17
* 754 258
+ 755 5
= 752 756
all 757
all 758
all 759
all 760
= 184 733
imp 762 89
all 763
imp 764 89
* 1 733
+ 766 17
= 353 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
* 733 1
= 775 5
imp 776 89
all 777
imp 778 89
+ 353 5
= 780 767
imp 781 89
all 782
imp 783 89
imp 784 89
imp 765 785
imp 786 89
imp 779 787
imp 774 788
all 789
all 790
all 791
all 792
all 793
= 59 142
imp 795 89
all 796
imp 797 89
imp 619 798
imp 250 799
all 800
= 5 767
imp 802 89
all 803
imp 804 89
imp 805 89
imp 765 806
imp 807 89
= 184 353
imp 809 89
all 810
imp 811 89
v n6
* 183 813
s 814
= 7 815
imp 816 89
all 817
imp 818 89
v n7
* 1 815
+ 821 5
= 820 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 819 827
imp 828 89
= 127 822
imp 830 89
all 831
imp 832 89
imp 833 89
imp 819 834
imp 835 89
imp 829 836
imp 812 837
all 838
all 839
imp 840 89
imp 808 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 619 846
imp 801 847
imp 301 848
all 849
all 850
all 851
all 852
imp 553 681
all 854
all 855
all 856
all 857
= 184 258
imp 859 89
all 860
imp 861 89
+ 263 17
= 863 142
imp 864 89
all 865
imp 866 89
imp 867 89
imp 862 868
imp 869 89
= 264 142
imp 871 89
all 872
imp 873 89
imp 874 89
imp 262 875
imp 876 89
imp 877 119
imp 870 878
all 879
all 880
all 881
all 882
imp 553 646
all 884
all 885
all 886
all 887
= 7 733
imp 889 89
all 890
imp 891 89
+ 766 5
= 353 893
imp 894 89
all 895
imp 896 89
imp 897 89
imp 892 898
imp 899 89
imp 900 119
imp 774 901
all 902
all 903
all 904
all 905
all 906
= 143 5
imp 908 89
all 909
imp 910 89
* 183 142
s 912
= 7 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 5
= 127 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 829 926
imp 812 927
all 928
all 929
imp 930 89
all 931
imp 932 89
imp 911 933
imp 626 934
imp 250 935
all 936
all 937
all 938
all 939
s 359
= 374 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 127
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
= 184 813
imp 955 89
all 956
imp 957 89
* 183 820
s 959
= 7 960
imp 961 89
all 962
imp 963 89
v n8
* 1 960
+ 966 5
= 965 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 964 972
imp 973 89
imp 974 553
imp 958 975
all 976
all 977
imp 978 89
imp 954 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
all 987
all 988
all 989
all 990
* 183 965
s 992
= 7 993
imp 994 89
all 995
imp 996 89
v n9
* 1 993
+ 999 5
= 998 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 997 1005
imp 1006 89
imp 1007 829
imp 812 1008
all 1009
all 1010
= 184 127
imp 1012 89
all 1013
imp 1014 89
= 353 919
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 917 1020
imp 1021 89
imp 1022 829
imp 1015 1023
imp 1011 1024
all 1025
all 1026
all 1027
all 1028
all 1029
all 1030
all 1031
imp 958 573
all 1033
all 1034
imp 954 89
imp 1035 1036
imp 1037 89
imp 1038 89
imp 534 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
s 813
= 184 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 573
all 1053
all 1054
* 351 127
s 1056
+ 1057 1
s 351
* 1059 5
s 1060
= 1058 1061
imp 1062 89
all 1063
imp 1064 89
* 1 1061
+ 1066 1056
= 17 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1065 1072
imp 1073 89
imp 1074 89
imp 1055 1075
imp 1076 89
imp 1077 89
imp 534 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1047 1086
all 1087
all 1088
imp 1047 89
all 1090
imp 1091 89
all 1092
* 5 353
s 1094
+ 1095 1
= 1096 559
imp 1097 89
all 1098
imp 1099 89
+ 564 1094
= 142 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1100 1106
imp 1107 89
imp 553 1108
imp 538 1109
all 1110
all 1111
imp 1112 577
imp 1113 89
imp 1114 89
imp 534 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
all 1123
s 161
+ 1125 1
= 1126 163
imp 1127 89
all 1128
imp 1129 89
imp 123 1130
imp 326 1131
imp 453 1132
all 1133
all 1134
all 1135
all 1136
* 5 820
s 1138
+ 1139 1
= 1140 559
imp 1141 89
all 1142
imp 1143 89
+ 564 1138
= 142 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1144 1150
imp 1151 89
imp 553 1152
imp 958 1153
all 1154
all 1155
imp 1156 1036
imp 1157 89
imp 1158 89
imp 534 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1052 1153
all 1168
all 1169
* 127 353
s 1171
+ 1172 1
= 1173 1061
imp 1174 89
all 1175
imp 1176 89
+ 1066 1171
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1177 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 534 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1167 1197
all 1198
all 1199
all 1200
= 143 51
imp 1202 89
all 1203
imp 1204 89
imp 1205 320
= 184 820
imp 1207 89
all 1208
imp 1209 89
* 5 998
s 1211
+ 1212 1
= 1213 559
imp 1214 89
all 1215
imp 1216 89
+ 564 1211
= 142 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1217 1223
imp 1224 89
imp 553 1225
imp 1210 1226
all 1227
all 1228
* 354 5
s 1230
= 374 1231
imp 1232 89
all 1233
imp 1234 89
* 1 1231
+ 1236 127
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1235 1242
imp 1243 89
imp 1244 89
imp 1229 1245
imp 1246 89
imp 1247 89
imp 534 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
= 64 127
imp 1257 89
imp 1256 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
= 519 142
imp 1264 89
all 1265
imp 1266 89
imp 295 89
* 142 1
= 1269 5
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1268 1274
imp 1267 1275
imp 1276 89
imp 1263 1277
imp 1278 89
imp 1279 89
imp 408 1280
imp 1281 89
imp 1282 89
imp 1206 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
all 1291
all 1292
= 519 17
imp 1294 89
all 1295
imp 1296 89
= 1 51
imp 1298 89
imp 1299 321
imp 725 1300
all 1301
imp 1302 89
imp 1297 1303
imp 1304 89
= 128 51
imp 1306 89
all 1307
imp 1308 89
imp 1309 320
= 127 0
imp 1311 320
* 5 965
s 1313
+ 1314 1
= 1315 559
imp 1316 89
all 1317
imp 1318 89
+ 564 1313
= 142 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
imp 553 1327
imp 1210 1328
all 1329
all 1330
imp 1331 1245
imp 1332 89
imp 1333 89
imp 534 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
= 64 142
imp 1343 89
imp 1342 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
= 519 127
imp 1350 89
all 1351
imp 1352 89
imp 1311 89
= 302 5
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1354 1359
imp 1353 1360
imp 1361 89
imp 1349 1362
imp 1363 89
imp 1364 89
imp 1312 1365
imp 1366 89
imp 1367 89
imp 1310 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1305 1373
imp 1305 89
imp 1375 206
imp 1376 89
imp 1374 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
all 1382
all 1383
= 184 965
imp 1385 89
all 1386
imp 1387 89
imp 1388 573
all 1389
all 1390
* 1048 5
s 1392
= 374 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 127
= 17 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
imp 1406 89
imp 1391 1407
imp 1408 89
imp 1409 89
imp 534 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1299 296
imp 798 1419
all 1420
imp 1421 89
imp 1353 1422
imp 1423 89
imp 1205 295
imp 320 295
imp 1388 1226
all 1427
all 1428
imp 1429 1407
imp 1430 89
imp 1431 89
imp 534 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
= 64 17
imp 1441 89
imp 1440 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 320 89
imp 1448 1274
imp 1267 1449
imp 1450 89
imp 1447 1451
imp 1452 89
imp 1453 89
imp 1426 1454
imp 1455 89
imp 1456 89
imp 1425 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1424 1462
imp 1424 89
imp 1464 320
imp 1465 89
imp 1463 1466
imp 1467 89
imp 1468 89
imp 1418 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
all 1477
all 1478
imp 1167 89
all 1480
imp 1481 89
all 1482
all 1483
= 70 5
imp 1485 89
all 1486
imp 1487 89
imp 1488 1358
imp 600 1489
all 1490
all 1491
all 1492
* 5 813
s 1494
+ 1495 1
= 1496 559
imp 1497 89
all 1498
imp 1499 89
+ 564 1494
= 142 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1500 1506
imp 1507 89
imp 553 1508
imp 538 1509
all 1510
all 1511
= 374 521
imp 1513 89
all 1514
imp 1515 89
+ 526 127
= 17 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1516 1522
imp 1523 89
imp 1524 89
imp 1512 1525
imp 1526 89
imp 1527 89
imp 534 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 1298
all 1537
all 1538
= 374 1061
imp 1540 89
all 1541
imp 1542 89
+ 1066 127
= 17 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1550 89
imp 1551 89
imp 1170 1552
imp 1553 89
imp 1554 89
imp 534 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
* 1 127
= 5 1564
imp 1565 89
imp 1342 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1563 1571
all 1572
all 1573
all 1574
= 352 1231
imp 1576 89
all 1577
imp 1578 89
+ 1236 142
= 17 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1579 1585
imp 1586 89
imp 1587 89
imp 1331 1588
imp 1589 89
imp 1590 89
imp 534 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1342 119
imp 1599 1600
all 1601
all 1602
all 1603
all 1604
imp 958 1226
all 1606
all 1607
imp 1608 1036
imp 1609 89
imp 1610 89
imp 534 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
+ 965 813
= 184 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 1226
all 1625
all 1626
* 353 127
s 1628
+ 1629 1
+ 813 142
s 1631
* 1632 5
s 1633
= 1630 1634
imp 1635 89
all 1636
imp 1637 89
* 1 1634
+ 1639 1628
= 17 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1638 1645
imp 1646 89
imp 1647 89
imp 1627 1648
imp 1649 89
imp 1650 89
imp 534 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1619 1659
all 1660
all 1661
imp 1167 1662
all 1663
all 1664
all 1665
= 352 1393
imp 1667 89
all 1668
imp 1669 89
+ 1398 142
= 17 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1670 1676
imp 1677 89
imp 1678 89
imp 1429 1679
imp 1680 89
imp 1681 89
imp 534 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1256 1488
imp 1690 1691
imp 147 1692
all 1693
all 1694
all 1695
all 1696
all 1697
* 413 1
= 1699 163
imp 1700 89
all 1701
imp 1702 89
imp 1703 1488
imp 1268 1704
all 1705
all 1706
all 1707
= 519 353
imp 1709 89
all 1710
imp 1711 89
v n10
* 5 1713
s 1714
+ 1715 1
= 1716 559
imp 1717 89
all 1718
imp 1719 89
+ 564 1714
= 142 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1720 1726
imp 1727 89
imp 553 1728
imp 1210 1729
all 1730
all 1731
imp 1732 1245
imp 1733 89
imp 1734 89
imp 534 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 1257
all 1744
* 353 1
= 1746 5
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
= 184 998
imp 1752 89
all 1753
imp 1754 89
imp 1755 1729
all 1756
all 1757
s 820
* 1759 5
s 1760
= 374 1761
imp 1762 89
all 1763
imp 1764 89
* 1 1761
+ 1766 127
= 17 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1765 1772
imp 1773 89
imp 1774 89
imp 1758 1775
imp 1776 89
imp 1777 89
imp 534 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 798
all 1787
= 143 17
imp 1789 89
all 1790
imp 1791 89
imp 1788 1792
imp 1792 1788
imp 1794 89
imp 1793 1795
imp 1796 89
imp 1751 1797
imp 1745 1798
imp 1268 1799
imp 1712 1800
all 1801
all 1802
all 1803
all 1804
all 1805
+ 353 1
= 1807 51
imp 1808 89
all 1809
imp 1810 89
imp 1811 295
imp 1311 295
imp 1388 1729
all 1814
all 1815
imp 1816 1407
imp 1817 89
imp 1818 89
imp 534 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
* 1 17
= 1828 142
imp 1829 89
imp 1827 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
= 1746 17
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1354 1840
imp 1712 1841
imp 1842 89
imp 1835 1843
imp 1844 89
imp 1845 89
imp 1813 1846
imp 1847 89
imp 1848 89
imp 1812 1849
imp 1850 89
imp 1256 1257
imp 1851 1852
all 1853
all 1854
all 1855
all 1856
all 1857
all 1852
imp 1285 1859
all 1860
all 1861
all 1862
all 1863
imp 1285 1276
all 1865
all 1866
all 1867
all 1868
imp 1256 798
all 1870
imp 1285 1871
all 1872
all 1873
all 1874
all 1875
= 0 0
imp 1877 320
= 64 0
imp 1879 89
imp 1342 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1877 89
imp 1886 1359
imp 1353 1887
imp 1888 89
imp 1885 1889
imp 1890 89
imp 1891 89
imp 1878 1892
imp 1893 89
imp 1894 89
imp 1310 1895
imp 1896 89
imp 1897 320
all 1898
all 1899
all 1900
imp 1285 1206
all 1902
all 1903
all 1904
all 1905
+ 813 1
= 1907 51
imp 1908 89
all 1909
imp 1910 89
imp 1911 1311
= 142 0
imp 1913 1311
v n11
* 5 1915
s 1916
+ 1917 1
= 1918 559
imp 1919 89
all 1920
imp 1921 89
+ 564 1916
= 142 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1922 1928
imp 1929 89
imp 553 1930
imp 1755 1931
all 1932
all 1933
imp 1934 1775
imp 1935 89
imp 1936 89
imp 534 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
= 1564 353
imp 1946 89
imp 1945 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
= 519 813
imp 1953 89
all 1954
imp 1955 89
imp 1913 89
* 813 1
= 1958 127
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1957 1963
imp 1956 1964
imp 1965 89
imp 1952 1966
imp 1967 89
imp 1968 89
imp 1914 1969
imp 1970 89
imp 1971 89
imp 1912 1972
imp 1973 89
imp 1911 320
imp 1913 320
imp 1210 1931
all 1977
all 1978
imp 1979 1245
imp 1980 89
imp 1981 89
imp 534 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
= 64 353
imp 1991 89
imp 1990 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
= 1958 5
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1957 2002
imp 1956 2003
imp 2004 89
imp 1997 2005
imp 2006 89
imp 2007 89
imp 1976 2008
imp 2009 89
imp 2010 89
imp 1975 2011
imp 2012 89
imp 2013 395
imp 1974 2014
all 2015
all 2016
all 2017
all 2018
all 2019
all 2020
imp 1827 1344
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 1354 1751
imp 1712 2027
imp 2028 89
imp 2026 2029
imp 2030 89
imp 2031 89
imp 1813 2032
imp 2033 89
imp 2034 89
imp 1812 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 1811 320
imp 1743 1344
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 2029
imp 2047 89
imp 2048 89
imp 1312 2049
imp 2050 89
imp 2051 89
imp 2041 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 119
imp 2040 2058
all 2059
all 2060
all 2061
all 2062
imp 1913 295
imp 1440 1992
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 1957 1274
imp 1267 2070
imp 2071 89
imp 2069 2072
imp 2073 89
imp 2074 89
imp 2064 2075
imp 2076 89
imp 2077 89
imp 1425 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 1424 2083
imp 2084 1466
imp 2085 89
imp 1256 1992
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 2072
imp 2092 89
imp 2093 89
imp 1976 2094
imp 2095 89
imp 2096 89
imp 1206 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 1424 2102
imp 1464 206
imp 2104 89
imp 2103 2105
imp 2106 89
imp 2107 119
imp 2086 2108
all 2109
all 2110
all 2111
all 2112
imp 576 1525
imp 2114 89
imp 2115 89
imp 534 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 1298
all 2125
imp 1055 1552
imp 2127 89
imp 2128 89
imp 534 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 1210 573
all 2138
all 2139
imp 2140 1245
imp 2141 89
imp 2142 89
imp 534 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
* 183 1
= 5 2152
imp 2153 89
imp 2151 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2137 2159
all 2160
all 2161
imp 2140 1588
imp 2163 89
imp 2164 89
imp 534 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2151 119
imp 2173 2174
all 2175
all 2176
all 2177
imp 1755 573
all 2179
all 2180
imp 2181 1775
imp 2182 89
imp 2183 89
imp 534 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
= 1 142
imp 1299 2193
imp 685 2194
all 2195
imp 2196 89
imp 1267 2197
imp 2198 89
imp 1811 1311
imp 320 1311
imp 1786 1442
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 1448 1751
imp 1712 2207
imp 2208 89
imp 2206 2209
imp 2210 89
imp 2211 89
imp 2201 2212
imp 2213 89
imp 2214 89
imp 2200 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2199 2220
imp 2199 89
imp 2222 295
imp 2223 89
imp 2221 2224
imp 2225 89
imp 2226 89
imp 2192 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 1827 1442
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 2209
imp 2238 89
imp 2239 89
imp 1426 2240
imp 2241 89
imp 2242 89
imp 1812 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2199 2248
imp 2222 320
imp 2250 89
imp 2249 2251
imp 2252 89
imp 2253 89
imp 2192 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 119
imp 2232 2260
all 2261
all 2262
all 2263
all 2264
imp 2013 89
all 2266
imp 2267 89
imp 2268 321
all 2269
imp 1285 2270
all 2271
all 2272
all 2273
all 2274
imp 231 89
all 2276
imp 2277 89
imp 2278 206
all 2279
imp 623 623
imp 102 2281
all 2282
imp 2283 89
imp 92 2284
imp 2285 89
imp 2286 89
imp 102 2287
imp 2288 89
all 2289
imp 725 623
imp 798 2291
all 2292
imp 2293 89
imp 623 2294
imp 2295 89
imp 2296 89
imp 725 2297
imp 2298 89
imp 798 623
imp 725 2300
all 2301
imp 2302 89
imp 725 2303
imp 2304 89
imp 2305 89
imp 623 2306
imp 2307 89
imp 2299 2308
all 2309
all 2310
all 2311
= 302 18
imp 2313 89
all 2314
imp 2315 89
imp 2316 1358
imp 600 2317
all 2318
all 2319
all 2320
imp 2316 600
imp 1358 2322
all 2323
all 2324
all 2325
+ 17 163
+ 0 302
= 2327 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 1488
all 2336
all 2337
* 353 5
+ 142 2339
+ 127 1746
= 2340 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
+ 127 2339
+ 17 1746
= 2349 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
= 2340 2350
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2357 2364
imp 2348 2365
all 2366
all 2367
all 2368
all 2369
+ 127 389
+ 17 1269
= 2371 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
+ 17 389
+ 127 1269
= 2380 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2379 2388
all 2389
all 2390
all 2391
= 1269 127
imp 2393 89
all 2394
imp 2395 89
imp 2379 2357
imp 2396 2397
all 2398
all 2399
all 2400
all 2401
imp 1488 2335
all 2403
all 2404
imp 685 623
imp 798 2406
all 2407
imp 2408 89
imp 798 2409
imp 2410 89
imp 2411 89
imp 725 2412
imp 2413 89
imp 725 2406
all 2415
imp 2416 89
imp 798 2417
imp 2418 89
imp 2419 89
imp 623 2420
imp 2421 89
imp 2414 2422
imp 2348 2423
all 2424
all 2425
all 2426
all 2427
+ 142 302
= 2327 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 342 2436
all 2437
all 2438
all 2439
= 5 17
imp 1311 2441
= 184 142
imp 2443 89
all 2444
imp 2445 89
+ 1269 17
= 2447 127
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
imp 677 2454
imp 2455 89
imp 2442 2456
imp 2457 89
imp 685 2300
all 2459
imp 2460 89
imp 725 2461
imp 2462 89
imp 2463 89
imp 798 2464
imp 2465 89
imp 2422 2466
imp 2458 2467
all 2468
all 2469
all 2470
all 2471
imp 2299 89
all 2473
imp 2474 89
imp 495 2475
all 2476
all 2477
all 2478
all 2475
all 2480
imp 1488 1703
all 2482
all 2483
all 2484
= 302 353
imp 2486 89
all 2487
imp 2488 89
= 302 142
imp 2490 89
all 2491
imp 2492 89
= 59 813
imp 2494 89
all 2495
imp 2496 89
imp 685 798
imp 2497 2498
all 2499
imp 2500 89
imp 2493 2501
imp 2502 89
imp 2503 89
imp 2489 2504
imp 2505 89
* 17 353
= 59 2507
imp 2508 89
all 2509
imp 2510 89
* 17 142
= 59 2512
imp 2513 89
all 2514
imp 2515 89
* 17 127
= 59 2517
imp 2518 89
all 2519
imp 2520 89
imp 2516 2521
imp 2511 2522
imp 2506 2523
all 2524
all 2525
all 2526
all 2527
all 2528
imp 119 1488
all 2530
all 2531
imp 623 1298
imp 725 2533
all 2534
= 55 17
imp 2536 89
all 2537
imp 2538 89
= 59 51
imp 2540 89
all 2541
imp 2542 89
imp 623 2543
imp 725 2544
all 2545
imp 2546 89
imp 97 2547
imp 2548 89
imp 2549 89
imp 2539 2550
imp 2551 89
imp 2535 2552
all 2553
all 2554
imp 725 1298
imp 623 2556
all 2557
= 59 413
imp 2559 89
all 2560
imp 2561 89
imp 2562 725
imp 725 2562
imp 2564 89
imp 2563 2565
imp 2566 89
imp 2558 2567
all 2568
all 2569
all 2570
imp 798 1298
imp 623 2572
all 2573
imp 2562 623
imp 623 2562
imp 2576 89
imp 2575 2577
imp 2578 89
imp 2574 2579
all 2580
all 2581
all 2582
imp 600 89
imp 604 89
imp 1359 2585
imp 2584 2586
imp 1424 2587
all 2588
all 2589
all 2590
= 519 820
imp 2592 89
all 2593
imp 2594 89
= 59 965
imp 2596 89
all 2597
imp 2598 89
= 1 820
imp 1299 2600
imp 2599 2601
all 2602
imp 2603 89
imp 2595 2604
imp 2605 89
= 353 0
imp 2607 89
+ 820 1
= 2609 51
imp 2610 89
all 2611
imp 2612 89
imp 2613 1311
imp 2607 1311
v n12
* 5 2616
s 2617
+ 2618 1
= 2619 559
imp 2620 89
all 2621
imp 2622 89
+ 564 2617
= 142 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2623 2629
imp 2630 89
imp 553 2631
imp 1755 2632
all 2633
all 2634
imp 2635 1775
imp 2636 89
imp 2637 89
imp 534 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
= 1828 813
imp 2647 89
imp 2646 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
* 820 1
= 2654 17
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2608 2659
imp 2595 2660
imp 2661 89
imp 2653 2662
imp 2663 89
imp 2664 89
imp 2615 2665
imp 2666 89
imp 2667 89
imp 2614 2668
imp 2669 89
imp 2613 295
imp 1388 2632
all 2672
all 2673
imp 2674 1407
imp 2675 89
imp 2676 89
imp 534 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 1992
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
= 2654 5
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 1957 2695
imp 2595 2696
imp 2697 89
imp 2690 2698
imp 2699 89
imp 2700 89
imp 2064 2701
imp 2702 89
imp 2703 89
imp 2671 2704
imp 2705 89
+ 127 17
= 2707 0
imp 2613 2708
* 353 142
= 2710 0
imp 2711 2708
+ 998 965
= 184 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 2632
all 2718
all 2719
+ 820 813
s 2721
* 2722 5
s 2723
= 374 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 127
= 17 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
imp 2737 89
imp 2720 2738
imp 2739 89
imp 2740 89
imp 534 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
* 1 69
* 813 353
= 2750 2751
imp 2752 89
imp 2749 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2711 89
= 2654 69
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2759 2764
imp 2595 2765
imp 2766 89
imp 2758 2767
imp 2768 89
imp 2769 89
imp 2712 2770
imp 2771 89
imp 2772 89
imp 2709 2773
imp 2774 89
imp 2706 2775
imp 2670 2776
imp 1957 2777
imp 2608 2778
imp 2606 2779
all 2780
all 2781
all 2782
all 2783
all 2784
all 2785
all 2786
imp 2711 1311
= 64 2751
imp 2789 89
imp 2646 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2759 2695
imp 2595 2796
imp 2797 89
imp 2795 2798
imp 2799 89
imp 2800 89
imp 2788 2801
imp 2802 89
imp 2803 89
imp 2614 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2607 295
= 64 813
imp 2811 89
imp 2685 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2608 2695
imp 2595 2818
imp 2819 89
imp 2817 2820
imp 2821 89
imp 2822 89
imp 2810 2823
imp 2824 89
imp 2825 89
imp 2671 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2613 320
imp 1210 2632
all 2833
all 2834
imp 2835 1245
imp 2836 89
imp 2837 89
imp 534 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 1992
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 2698
imp 2852 89
imp 2853 89
imp 1976 2854
imp 2855 89
imp 2856 89
imp 2832 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
= 17 8
imp 2862 2863
imp 2831 2864
imp 2809 2865
all 2866
all 2867
all 2868
imp 207 2869
imp 1448 2870
imp 1424 2871
all 2872
all 2873
all 2874
= 59 820
imp 2876 89
all 2877
imp 2878 89
= 1 813
imp 1299 2880
imp 2879 2881
all 2882
imp 2883 89
imp 1956 2884
imp 2885 89
imp 2886 2809
imp 2886 89
imp 2888 295
imp 2889 89
imp 2887 2890
imp 2891 89
imp 2886 2831
imp 2888 320
imp 2894 89
imp 2893 2895
imp 2896 89
imp 2886 2862
imp 2888 206
imp 2899 89
imp 2898 2900
imp 2901 89
imp 2902 2863
imp 2897 2903
imp 2892 2904
all 2905
all 2906
all 2907
imp 207 2908
imp 1448 2909
all 2910
all 2911
all 2912
imp 1047 250
all 2914
all 2915
= 184 1713
imp 2917 89
all 2918
imp 2919 89
imp 2920 573
all 2921
all 2922
s 965
* 2924 5
s 2925
= 374 2926
imp 2927 89
all 2928
imp 2929 89
* 1 2926
+ 2931 127
= 17 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2930 2937
imp 2938 89
imp 2939 89
imp 2923 2940
imp 2941 89
imp 2942 89
imp 534 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
= 1 353
imp 1299 2952
imp 2497 2953
all 2954
imp 2955 89
imp 1712 2956
imp 2957 89
imp 1911 1913
imp 320 1913
imp 2920 1931
all 2961
all 2962
imp 2963 2940
imp 2964 89
imp 2965 89
imp 534 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 1442
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 1448 2002
imp 1956 2980
imp 2981 89
imp 2979 2982
imp 2983 89
imp 2984 89
imp 2960 2985
imp 2986 89
imp 2987 89
imp 2959 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2958 2993
imp 2958 89
imp 2995 1311
imp 2996 89
imp 2994 2997
imp 2998 89
imp 2999 89
imp 2951 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
s 1713
= 184 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 573
all 3011
all 3012
s 2924
* 3014 5
s 3015
= 374 3016
imp 3017 89
all 3018
imp 3019 89
* 1 3016
+ 3021 127
= 17 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3020 3027
imp 3028 89
imp 3029 89
imp 3013 3030
imp 3031 89
imp 3032 89
imp 534 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 1945 1442
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 2982
imp 3047 89
imp 3048 89
imp 2201 3049
imp 3050 89
imp 3051 89
imp 1912 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 2958 3057
imp 2995 295
imp 3059 89
imp 3058 3060
imp 3061 89
imp 3062 89
imp 3041 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
= 354 0
imp 3069 320
= 64 1048
imp 3071 89
imp 1743 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3069 89
imp 3078 1751
imp 1712 3079
imp 3080 89
imp 3077 3081
imp 3082 89
imp 3083 89
imp 3070 3084
imp 3085 89
imp 3086 89
imp 2041 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 2199 3092
imp 2222 206
imp 3094 89
imp 3093 3095
imp 3096 89
= 5 25
imp 3097 3098
imp 3068 3099
imp 3005 3100
all 3101
all 3102
all 3103
all 3104
all 3105
imp 1488 89
imp 1288 206
all 3108
imp 3107 3109
all 3110
all 3111
imp 623 89
imp 1379 206
all 3114
imp 3113 3115
all 3116
all 3117
imp 207 123
imp 1488 3119
all 3120
all 3121
= 380 0
imp 3123 320
+ 2710 127
= 64 3125
imp 3126 89
imp 1743 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3123 89
imp 3133 1751
imp 1712 3134
imp 3135 89
imp 3132 3136
imp 3137 89
imp 3138 89
imp 3124 3139
imp 3140 89
imp 3141 89
imp 2041 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 2199 3147
imp 3148 3095
imp 3149 89
imp 3150 206
all 3151
imp 280 3152
imp 250 3153
all 3154
all 3155
all 3156
* 1713 998
+ 3158 965
= 184 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 573
all 3164
all 3165
* 965 820
+ 3167 813
s 3168
* 3169 5
s 3170
= 374 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 127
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
imp 534 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 2646 1442
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 1448 2695
imp 2595 3202
imp 3203 89
imp 3201 3204
imp 3205 89
imp 3206 89
imp 2201 3207
imp 3208 89
imp 3209 89
imp 2614 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 2886 3215
imp 3216 2890
imp 3217 89
imp 3218 89
imp 3196 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
= 184 3158
imp 3225 89
all 3226
imp 3227 89
imp 3228 573
all 3229
all 3230
s 3167
* 3232 5
s 3233
= 374 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 127
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
imp 3247 89
imp 3231 3248
imp 3249 89
imp 3250 89
imp 534 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 2685 1442
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 3204
imp 3265 89
imp 3266 89
imp 1426 3267
imp 3268 89
imp 3269 89
imp 2671 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 2886 3275
imp 3276 2895
imp 3277 89
imp 3278 89
imp 3259 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 119
imp 3224 3285
all 3286
all 3287
imp 280 3288
all 3289
all 3290
all 3291
imp 1167 250
all 3293
all 3294
imp 250 3295
all 3296
imp 958 1729
all 3298
all 3299
imp 3300 1036
imp 3301 89
imp 3302 89
imp 534 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
= 150 0
imp 1911 3312
* 1 142
= 3314 0
imp 3315 3312
+ 998 820
= 184 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 1931
all 3322
all 3323
+ 820 353
s 3325
* 3326 5
s 3327
= 374 3328
imp 3329 89
all 3330
imp 3331 89
* 1 3328
+ 3333 127
= 17 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3332 3339
imp 3340 89
imp 3341 89
imp 3324 3342
imp 3343 89
imp 3344 89
imp 534 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
= 1564 1094
imp 3354 89
imp 3353 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3315 89
imp 3361 1963
imp 1956 3362
imp 3363 89
imp 3360 3364
imp 3365 89
imp 3366 89
imp 3316 3367
imp 3368 89
imp 3369 89
imp 3313 3370
imp 3371 89
imp 3311 3372
imp 1974 3373
imp 1957 3374
imp 1956 3375
all 3376
all 3377
all 3378
all 3379
all 3380
all 3381
+ 354 1
= 3383 1393
imp 3384 89
all 3385
imp 3386 89
+ 1398 353
= 17 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3387 3393
imp 3394 89
imp 3395 89
imp 1816 3396
imp 3397 89
imp 3398 89
imp 534 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
= 1171 0
imp 3408 295
* 142 813
= 64 3410
imp 3411 89
imp 2685 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3408 89
imp 3418 2695
imp 2595 3419
imp 3420 89
imp 3417 3421
imp 3422 89
imp 3423 89
imp 3409 3424
imp 3425 89
imp 3426 89
imp 2671 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 2607 320
imp 2846 2812
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 2820
imp 3439 89
imp 3440 89
imp 3433 3441
imp 3442 89
imp 3443 89
imp 2832 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
+ 1 127
= 5 3450
imp 3449 3451
imp 3432 3452
imp 3407 3453
all 3454
all 3455
all 3456
imp 1448 3457
imp 1353 3458
all 3459
all 3460
all 3461
= 184 51
imp 3463 89
all 3464
imp 3465 89
imp 3466 1109
all 3467
all 3468
* 518 5
s 3470
= 374 3471
imp 3472 89
all 3473
imp 3474 89
* 1 3471
+ 3476 127
= 17 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3475 3482
imp 3483 89
imp 3484 89
imp 3469 3485
imp 3486 89
imp 3487 89
imp 534 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
all 3496
= 379 0
imp 3498 295
= 64 2710
imp 3500 89
imp 1827 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3498 89
imp 3507 1751
imp 1712 3508
imp 3509 89
imp 3506 3510
imp 3511 89
imp 3512 89
imp 3499 3513
imp 3514 89
imp 3515 89
imp 1812 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
+ 1 51
= 5 3522
imp 2057 3523
imp 3521 3524
all 3525
all 3526
imp 207 3527
imp 1297 3528
all 3529
all 3530
s 998
* 1713 3532
= 184 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 573
all 3538
all 3539
* 965 1759
s 3541
* 3542 5
s 3543
= 374 3544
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
imp 534 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 2613 1913
imp 2920 2632
all 3571
all 3572
imp 3573 2940
imp 3574 89
imp 3575 89
imp 534 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 1442
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 3204
imp 3590 89
imp 3591 89
imp 2960 3592
imp 3593 89
imp 3594 89
imp 3570 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 2886 3600
imp 2888 1311
imp 3602 89
imp 3601 3603
imp 3604 89
imp 3605 89
imp 3569 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3259 3219
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
= 351 0
imp 3617 320
= 64 354
imp 3619 89
imp 1990 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3617 89
imp 3626 2002
imp 1956 3627
imp 3628 89
imp 3625 3629
imp 3630 89
imp 3631 89
imp 3618 3632
imp 3633 89
imp 3634 89
imp 1975 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 2958 3640
imp 2995 206
imp 3642 89
imp 3641 3643
imp 3644 89
+ 8 51
= 17 3646
imp 3645 3647
imp 3616 3648
imp 3611 3649
all 3650
all 3651
all 3652
imp 1305 3653
all 3654
all 3655
= 519 5
imp 3657 89
all 3658
imp 3659 89
= 1 5
imp 1299 3661
imp 623 3662
all 3663
imp 3664 89
imp 3660 3665
imp 3666 89
* 998 965
= 184 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 573
all 3673
all 3674
* 820 813
s 3676
* 3677 5
s 3678
= 374 3679
imp 3680 89
all 3681
imp 3682 89
* 1 3679
+ 3684 127
= 17 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3683 3690
imp 3691 89
imp 3692 89
imp 3675 3693
imp 3694 89
imp 3695 89
imp 534 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 3063
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 1911 295
imp 1388 1931
all 3711
all 3712
imp 3713 1407
imp 3714 89
imp 3715 89
imp 534 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 1442
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 2982
imp 3730 89
imp 3731 89
imp 1426 3732
imp 3733 89
imp 3734 89
imp 3710 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 2958 3740
imp 2995 320
imp 3742 89
imp 3741 3743
imp 3744 89
imp 3745 89
imp 1418 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
= 5 42
imp 3751 3752
imp 3709 3753
all 3754
all 3755
all 3756
imp 3667 3757
all 3758
imp 295 206
= 476 17
imp 3761 89
imp 412 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 301 3767
imp 3768 89
imp 3760 3769
imp 3770 89
imp 2192 3219
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 1418 3279
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 3752
imp 3776 3782
all 3783
all 3784
imp 3771 3785
imp 1424 3786
all 3787
all 3788
all 3789
= 48 5
imp 3791 89
all 3792
imp 3793 89
imp 3794 206
all 3795
imp 623 119
imp 1488 3797
all 3798
all 3799
imp 2543 1298
all 3801
= 25 51
imp 3803 89
all 3804
imp 3805 89
imp 3806 3109
all 3807
all 3808
= 51 0
imp 3810 320
= 64 51
imp 3812 89
imp 1342 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3810 89
imp 3819 1359
imp 1353 3820
imp 3821 89
imp 3818 3822
imp 3823 89
imp 3824 89
imp 3811 3825
imp 3826 89
imp 3827 89
imp 1310 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 206
all 3834
all 3835
imp 1305 3833
imp 3837 1377
imp 3838 89
imp 3839 206
all 3840
all 3841
imp 2124 1469
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 206
all 3848
all 3849
imp 326 247
imp 3806 206
imp 3852 89
imp 3851 3853
imp 3854 89
imp 2151 3746
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
all 3762
imp 3861 89
imp 3860 3862
all 3863
all 3864
imp 3855 3865
imp 1305 3866
all 3867
all 3868
+ 2517 1
= 3870 353
imp 3871 89
all 3872
imp 3873 89
imp 136 3874
imp 3874 136
imp 3876 89
imp 3875 3877
= 281 353
imp 3879 89
imp 280 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 326 3885
imp 3886 89
imp 439 3887
imp 3888 89
= 414 813
imp 3890 89
imp 412 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 301 3896
imp 3897 89
imp 408 3898
imp 3899 89
= 476 813
imp 3901 89
all 3902
imp 3903 89
imp 219 3904
imp 3904 219
imp 3906 89
imp 3905 3907
imp 3908 89
imp 3900 3909
imp 301 3910
= 162 820
imp 3912 89
imp 388 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 677 3918
imp 3919 89
imp 1312 3920
imp 3921 89
= 390 820
imp 3923 89
all 3924
imp 3925 89
imp 219 3926
imp 3926 219
imp 3928 89
imp 3927 3929
imp 3930 89
imp 3922 3931
imp 677 3932
all 3933
= 414 965
imp 3935 89
imp 412 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 301 3941
imp 3942 89
imp 408 3943
imp 3944 89
= 476 965
imp 3946 89
all 3947
imp 3948 89
imp 219 3949
imp 3949 219
imp 3951 89
imp 3950 3952
imp 3953 89
imp 3945 3954
imp 301 3955
all 3956
all 3957
hyp
spec 490 142 3959
spec 3958 5 3960
spec 3934 1 3961
spec 3911 17 3962
= 0 5
imp 3964 89
= 2 17
imp 3966 89
all 3967
imp 3968 89
= 0 1
imp 3970 89
imp 3971 250
imp 112 3972
spec 225 0 3959
spec 3973 5 3974
spec 112 5 3959
mp 3969 3975 3976
= 353 51
= 51 353
= 51 1
imp 3980 89
imp 3660 3981
spec 204 51 3959
spec 3982 353 3983
mp 1956 3959 3959
intro 3985
intro 3986
mp 2885 3959 3987
intro 3988
dne 3989
mp 1956 3984 3990
refl 353
law 3992
subst 2880 353 51 3959 3993
mp 3979 3991 3994
intro 3995
= 813 1
+ 51 5
= 246 51
refl 5
law 4000
subst 321 5 0 3959 4001
add0 51
law 4003
subst 3999 0 5 4002 4004
+ 51 17
= 1 4006
= 246 813
imp 4008 89
all 4009
imp 4010 89
= 3998 353
imp 4011 4012
imp 1975 89
imp 4013 4014
imp 4015 89
= 246 820
imp 4017 89
all 4018
imp 4019 89
imp 4020 4008
imp 2613 206
imp 4022 89
imp 4021 4023
imp 4024 89
imp 4025 4021
= 25 965
imp 4027 89
all 4028
imp 4029 89
= 8 820
imp 4030 4031
+ 965 1
= 4033 17
imp 4034 89
all 4035
imp 4036 89
imp 4037 206
imp 4038 89
imp 4032 4039
imp 4040 89
imp 4041 4032
all 4042
spec 503 353 3959
spec 4043 51 4044
spec 4026 5 4045
mp 4016 4046 3959
= 246 518
imp 4048 89
all 4049
imp 4050 89
imp 3660 250
imp 4051 4052
imp 123 250
imp 326 4054
all 4055
spec 140 51 3959
spec 4056 518 4057
spec 4053 353 4058
spec 117 51 3959
mp 4051 4059 4060
mp 1956 4061 3990
mp 4011 4047 4062
refl 3998
law 4064
subst 4007 3998 353 4063 4065
subst 3997 3998 51 4005 4066
mp 3978 3996 4067
intro 4068
refl 0
law 4070
subst 206 0 5 3959 4071
mp 320 4069 4072
intro 4073
mp 3965 3977 4074
mp 326 3963 4075
mp 3889 4076 3959
mp 3876 3959 3959
intro 4078
intro 4079
mp 3878 4077 4080
intro 4081
dne 4082
= 4033 51
imp 4084 89
all 4085
imp 4086 89
imp 4087 1913
v n13
* 5 4089
s 4090
+ 4091 1
= 4092 559
imp 4093 89
all 4094
imp 4095 89
+ 564 4090
= 142 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4096 4102
imp 4103 89
imp 553 4104
imp 2920 4105
all 4106
all 4107
imp 4108 2940
imp 4109 89
imp 4110 89
imp 534 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 1442
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
= 519 965
imp 4125 89
all 4126
imp 4127 89
* 965 1
= 4129 5
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 1448 4134
imp 4128 4135
imp 4136 89
imp 4124 4137
imp 4138 89
imp 4139 89
imp 2960 4140
imp 4141 89
imp 4142 89
imp 4088 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 2606 4148
imp 2606 89
imp 4150 1311
imp 4151 89
imp 4149 4152
imp 4153 89
imp 4154 89
imp 2951 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
= 184 1915
imp 4161 89
all 4162
imp 4163 89
imp 4164 573
all 4165
all 4166
* 3532 5
s 4168
= 374 4169
imp 4170 89
all 4171
imp 4172 89
* 1 4169
+ 4174 127
= 17 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4173 4180
imp 4181 89
imp 4182 89
imp 4167 4183
imp 4184 89
imp 4185 89
imp 534 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
= 59 998
imp 4195 89
all 4196
imp 4197 89
= 1 965
imp 1299 4199
imp 4198 4200
all 4201
imp 4202 89
imp 4128 4203
imp 4204 89
+ 998 1
= 4206 51
imp 4207 89
all 4208
imp 4209 89
imp 4210 295
v n14
* 5 4212
s 4213
+ 4214 1
= 4215 559
imp 4216 89
all 4217
imp 4218 89
+ 564 4213
= 142 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4219 4225
imp 4226 89
imp 553 4227
imp 1388 4228
all 4229
all 4230
imp 4231 1407
imp 4232 89
imp 4233 89
imp 534 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 1442
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
= 519 998
imp 4248 89
all 4249
imp 4250 89
* 998 1
= 4252 5
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 1448 4257
imp 4251 4258
imp 4259 89
imp 4247 4260
imp 4261 89
imp 4262 89
imp 1426 4263
imp 4264 89
imp 4265 89
imp 4211 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4205 4271
imp 4205 89
imp 4273 320
imp 4274 89
imp 4272 4275
imp 4276 89
imp 4277 89
imp 4194 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 3904
= 59 1713
imp 4285 89
all 4286
imp 4287 89
= 1 998
imp 1299 4289
imp 4288 4290
all 4291
imp 4292 89
imp 4251 4293
imp 4294 89
+ 1713 1
= 4296 51
imp 4297 89
all 4298
imp 4299 89
imp 4300 295
v n15
* 5 4302
s 4303
+ 4304 1
= 4305 559
imp 4306 89
all 4307
imp 4308 89
+ 564 4303
= 142 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4309 4315
imp 4316 89
imp 553 4317
imp 1388 4318
all 4319
all 4320
imp 4321 1407
imp 4322 89
imp 4323 89
imp 534 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 1442
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
= 519 1713
imp 4338 89
all 4339
imp 4340 89
* 1713 1
= 4342 5
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 1448 4347
imp 4341 4348
imp 4349 89
imp 4337 4350
imp 4351 89
imp 4352 89
imp 1426 4353
imp 4354 89
imp 4355 89
imp 4301 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4295 4361
imp 4295 89
imp 4363 320
imp 4364 89
imp 4362 4365
imp 4366 89
imp 4367 89
imp 2151 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
= 390 17
imp 4374 89
all 4375
imp 4376 89
imp 4373 4377
all 4378
= 59 1915
imp 4380 89
all 4381
imp 4382 89
= 1 1713
imp 1299 4384
imp 4383 4385
all 4386
imp 4387 89
imp 4341 4388
imp 4389 89
+ 1915 1
= 4391 51
imp 4392 89
all 4393
imp 4394 89
imp 4395 295
v n16
* 5 4397
s 4398
+ 4399 1
= 4400 559
imp 4401 89
all 4402
imp 4403 89
+ 564 4398
= 142 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4404 4410
imp 4411 89
imp 553 4412
imp 1388 4413
all 4414
all 4415
imp 4416 1407
imp 4417 89
imp 4418 89
imp 534 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 1442
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
= 519 1915
imp 4433 89
all 4434
imp 4435 89
* 1915 1
= 4437 5
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 1448 4442
imp 4436 4443
imp 4444 89
imp 4432 4445
imp 4446 89
imp 4447 89
imp 1426 4448
imp 4449 89
imp 4450 89
imp 4396 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4390 4456
imp 4390 89
imp 4458 320
imp 4459 89
imp 4457 4460
imp 4461 89
imp 4462 89
imp 2151 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 3862
all 4469
all 4470
imp 4025 4471
imp 2606 4472
spec 3868 353 3959
spec 4473 5 4474
mp 2886 4475 3959
mp 4016 4476 3959
spec 4379 142 4477
spec 4284 17 4478
+ 1048 1
= 4480 1761
imp 4481 89
all 4482
imp 4483 89
+ 1766 813
= 17 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4484 4490
imp 4491 89
imp 4492 89
imp 2181 4493
imp 4494 89
imp 4495 89
imp 534 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 2646 1992
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 2698
imp 4510 89
imp 4511 89
imp 1914 4512
imp 4513 89
imp 4514 89
imp 2614 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 2886 4520
imp 4521 2890
imp 4522 89
imp 4523 89
imp 4504 4524
imp 4525 89
spec 4158 127 3959
mp 4504 3959 3959
mp 4523 4528 3959
intro 4529
mp 4526 4527 4530
intro 4531
mp 4160 4479 4532
mp 3874 4083 4533
intro 4534
intro 4535
intro 4536
intro 4537
gen 4538
gen 4539
gen 4540
gen 4541
intro 4542
gen 4543
gen 4544
intro 4545
imp 2151 3279
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 4377
all 4552
imp 330 4553
all 4554
all 4555
= 7 6
imp 4557 89
all 4558
imp 4559 89
= 7 183
imp 4561 89
all 4562
imp 4563 89
imp 4564 4553
imp 4087 295
imp 1388 4105
all 4567
all 4568
imp 4569 1407
imp 4570 89
imp 4571 89
imp 534 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 1442
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 4137
imp 4586 89
imp 4587 89
imp 1426 4588
imp 4589 89
imp 4590 89
imp 4566 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 2606 4596
imp 4150 320
imp 4598 89
imp 4597 4599
imp 4600 89
imp 4601 89
imp 2151 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
+ 2339 1
= 4608 17
imp 4609 89
all 4610
imp 4611 89
imp 4607 4612
all 4613
imp 330 4614
all 4615
spec 4616 208 3959
spec 4565 1 4617
spec 107 208 3959
mp 4560 4618 4619
gen 4620
intro 4621
all 4565
imp 4555 4623
all 4624
= 7 0
imp 4626 89
all 4627
imp 4628 89
imp 4629 3864
all 4630
ind 4555
spec 196 1 3959
imp 112 201
imp 538 4634
= 374 17
imp 4636 89
all 4637
imp 4638 89
= 374 5
imp 4640 89
all 4641
imp 4642 89
imp 123 4643
imp 4639 4644
all 4645
spec 140 208 3959
spec 4646 0 4647
spec 4635 1 4648
mp 4629 4649 3959
spec 112 1 3959
mp 112 4650 4651
mp 195 4633 4652
intro 4653
dne 4654
intro 4655
gen 4656
mp 4631 4632 4657
imp 2607 206
= 7 820
imp 4660 89
all 4661
imp 4662 89
* 813 5
+ 4664 1
= 4665 127
imp 4666 89
imp 4663 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4011 4672
imp 4673 89
imp 4659 4674
imp 4675 89
imp 4676 89
all 4677
= 281 142
imp 4679 89
imp 280 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 326 4685
imp 4686 89
imp 439 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
spec 516 5 3959
spec 4692 142 4693
* 353 17
+ 4695 1
= 4696 127
imp 4697 89
all 4698
imp 4699 89
imp 2151 4278
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
spec 1478 1 3959
spec 1477 353 4708
* 813 127
+ 4710 1
= 4711 142
imp 4712 89
all 4713
imp 4714 89
* 820 17
+ 4716 1
= 4717 142
imp 4718 89
all 4719
imp 4720 89
= 4711 4716
imp 4722 89
all 4723
imp 4724 89
* 820 142
+ 4726 1
* 965 127
= 4727 4728
imp 4729 89
all 4730
imp 4731 89
+ 4728 1
= 4733 5
imp 4734 89
all 4735
imp 4736 89
= 4727 5
imp 4738 89
all 4739
imp 4740 89
imp 4737 4741
imp 4732 4742
* 965 353
+ 4744 1
= 4745 17
imp 4746 89
all 4747
imp 4748 89
= 4745 5
imp 4750 89
all 4751
imp 4752 89
imp 123 4753
imp 4749 4754
all 4755
spec 140 4695 3959
spec 4756 4664 4757
spec 4743 127 4758
* 813 17
+ 4664 4760
+ 4761 1
= 4762 4716
imp 4763 89
all 4764
imp 4765 89
= 4711 4761
imp 4767 89
all 4768
imp 4769 89
* 820 127
+ 4716 4771
= 4727 4772
imp 4773 89
all 4774
imp 4775 89
+ 4772 1
= 4777 5
imp 4778 89
all 4779
imp 4780 89
imp 4781 4741
imp 4776 4782
+ 1746 2339
spec 4756 4784 4757
spec 4783 4664 4785
= 4695 4784
= 4710 1
imp 4788 4741
spec 125 4695 3959
spec 4789 4784 4790
= 1958 4761
imp 4210 1913
imp 2920 4228
all 4794
all 4795
imp 4796 2940
imp 4797 89
imp 4798 89
imp 534 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 1442
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 4260
imp 4813 89
imp 4814 89
imp 2960 4815
imp 4816 89
imp 4817 89
imp 4793 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4205 4823
imp 4273 1311
imp 4825 89
imp 4824 4826
imp 4827 89
imp 4828 89
imp 2192 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4300 2607
imp 320 2607
imp 4164 4318
all 4837
all 4838
imp 4839 4183
imp 4840 89
imp 4841 89
imp 534 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 1442
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 4350
imp 4856 89
imp 4857 89
imp 4836 4858
imp 4859 89
imp 4860 89
imp 4835 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4295 4866
imp 4363 1913
imp 4868 89
imp 4867 4869
imp 4870 89
imp 4871 89
imp 2951 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 1418 4368
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
= 127 42
imp 4882 4883
imp 4877 4884
imp 4395 1311
imp 1755 4413
all 4887
all 4888
imp 4889 1775
imp 4890 89
imp 4891 89
imp 534 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 1442
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 4445
imp 4906 89
imp 4907 89
imp 2201 4908
imp 4909 89
imp 4910 89
imp 4886 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4390 4916
imp 4458 295
imp 4918 89
imp 4917 4919
imp 4920 89
imp 4921 89
imp 4194 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 2192 4463
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 3451
imp 4927 4933
all 4934
= 813 0
imp 4936 320
= 7 965
imp 4938 89
all 4939
imp 4940 89
imp 4941 4719
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4020 4946
imp 4947 89
imp 4937 4948
imp 4949 89
= 820 0
imp 4951 206
= 246 965
imp 4953 89
all 4954
imp 4955 89
= 7 998
imp 4957 89
all 4958
imp 4959 89
* 965 5
+ 4961 1
= 4962 353
imp 4963 89
imp 4960 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4956 4969
imp 4970 89
imp 4952 4971
imp 4972 89
= 184 2616
imp 4974 89
all 4975
imp 4976 89
imp 4977 573
all 4978
all 4979
* 3006 5
s 4981
= 374 4982
imp 4983 89
all 4984
imp 4985 89
* 1 4982
+ 4987 127
= 17 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4986 4993
imp 4994 89
imp 4995 89
imp 4980 4996
imp 4997 89
imp 4998 89
imp 534 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
= 59 2616
imp 5008 89
all 5009
imp 5010 89
= 1 1915
imp 1299 5012
imp 5011 5013
all 5014
imp 5015 89
imp 4436 5016
imp 5017 89
+ 2616 1
= 5019 51
imp 5020 89
all 5021
imp 5022 89
imp 5023 1311
v n17
* 5 5025
s 5026
+ 5027 1
= 5028 559
imp 5029 89
all 5030
imp 5031 89
+ 564 5026
= 142 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5032 5038
imp 5039 89
imp 553 5040
imp 1755 5041
all 5042
all 5043
imp 5044 1775
imp 5045 89
imp 5046 89
imp 534 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 1442
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
= 519 2616
imp 5061 89
all 5062
imp 5063 89
* 2616 1
= 5065 5
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 1448 5070
imp 5064 5071
imp 5072 89
imp 5060 5073
imp 5074 89
imp 5075 89
imp 2201 5076
imp 5077 89
imp 5078 89
imp 5024 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5018 5084
imp 5018 89
imp 5086 295
imp 5087 89
imp 5085 5088
imp 5089 89
imp 5090 89
imp 5007 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5023 295
imp 1388 5041
all 5098
all 5099
imp 5100 1407
imp 5101 89
imp 5102 89
imp 534 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 1442
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 5073
imp 5117 89
imp 5118 89
imp 1426 5119
imp 5120 89
imp 5121 89
imp 5097 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5018 5127
imp 5086 320
imp 5129 89
imp 5128 5130
imp 5131 89
imp 5132 89
imp 1418 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 3752
imp 5096 5139
all 5140
all 5141
imp 4973 5142
imp 4205 5143
= 965 0
imp 5145 206
= 246 998
imp 5147 89
all 5148
imp 5149 89
= 7 1713
imp 5151 89
all 5152
imp 5153 89
* 998 5
+ 5155 1
= 5156 17
imp 5157 89
imp 5154 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5150 5163
imp 5164 89
imp 5146 5165
imp 5166 89
= 59 4089
imp 5168 89
all 5169
imp 5170 89
= 1 2616
imp 1299 5172
imp 5171 5173
all 5174
imp 5175 89
imp 5064 5176
imp 5177 89
+ 4089 1
= 5179 51
imp 5180 89
all 5181
imp 5182 89
imp 5183 1311
v n18
* 5 5185
s 5186
+ 5187 1
= 5188 559
imp 5189 89
all 5190
imp 5191 89
+ 564 5186
= 142 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5192 5198
imp 5199 89
imp 553 5200
imp 1755 5201
all 5202
all 5203
imp 5204 1775
imp 5205 89
imp 5206 89
imp 534 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 1442
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
= 519 4089
imp 5221 89
all 5222
imp 5223 89
* 4089 1
= 5225 5
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 1448 5230
imp 5224 5231
imp 5232 89
imp 5220 5233
imp 5234 89
imp 5235 89
imp 2201 5236
imp 5237 89
imp 5238 89
imp 5184 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5178 5244
imp 5178 89
imp 5246 295
imp 5247 89
imp 5245 5248
imp 5249 89
imp 5250 89
imp 2192 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5183 295
imp 1388 5201
all 5258
all 5259
imp 5260 1407
imp 5261 89
imp 5262 89
imp 534 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 1442
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 5233
imp 5277 89
imp 5278 89
imp 1426 5279
imp 5280 89
imp 5281 89
imp 5257 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5178 5287
imp 5246 320
imp 5289 89
imp 5288 5290
imp 5291 89
imp 5292 89
imp 1418 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 3752
imp 5256 5299
all 5300
all 5301
imp 5167 5302
imp 4295 5303
all 5304
spec 3789 813 3959
spec 5305 127 5306
spec 5144 5 5307
mp 2606 5308 3959
mp 4950 5309 3959
spec 4935 17 5310
spec 4885 1 5311
mp 4834 5312 3959
mp 4705 5313 3959
refl 17
law 5315
subst 296 17 13 5314 5316
+ 5 17
* 813 5318
= 5319 1
* 1 353
+ 5321 1094
= 1 4761
= 4761 1
+ 5321 2339
+ 1494 4760
+ 1494 1
= 5326 5327
* 1 813
= 1958 5329
spec 66 353 3959
spec 5330 5 5331
refl 5325
law 5333
subst 5328 2339 1094 5332 5334
+ 1 4760
= 4761 5336
spec 5330 1 5331
refl 4784
law 5339
subst 5337 1746 5321 5338 5340
subst 5324 5325 5322 5335 5341
subst 5323 4784 5322 5342 5340
* 813 8
+ 4664 1958
= 5344 5345
* 820 8
* 820 5
+ 5348 2654
= 5347 5349
all 5350
spec 74 353 3959
spec 5351 1 5352
spec 5346 5 5353
subst 5320 4784 5322 5342 5354
subst 5320 5322 4784 5343 5355
subst 4792 13 17 5317 5356
mp 4787 4791 5357
mp 4770 4786 5358
+ 17 4760
+ 5360 1
= 5361 4716
imp 5362 89
all 5363
imp 5364 89
= 4762 5360
imp 5366 89
all 5367
imp 5368 89
+ 127 4771
= 4777 5370
imp 5371 89
all 5372
imp 5373 89
+ 5370 1
= 5375 5
imp 5376 89
all 5377
imp 5378 89
imp 5379 4781
imp 5374 5380
* 965 142
+ 4728 5382
+ 5383 1
= 5384 17
imp 5385 89
all 5386
imp 5387 89
= 5384 5
imp 5389 89
all 5390
imp 5391 89
imp 123 5392
imp 5388 5393
all 5394
+ 5 2339
spec 140 4784 3959
spec 5395 5396 5397
spec 5381 4664 5398
+ 4760 1
= 5400 4760
imp 5401 89
all 5402
imp 5403 89
= 4665 17
imp 5405 89
all 5406
imp 5407 89
= 4717 127
imp 5409 89
all 5410
imp 5411 89
+ 4771 1
= 5413 5
imp 5414 89
all 5415
imp 5416 89
= 4777 150
imp 5418 89
all 5419
imp 5420 89
imp 5417 5421
imp 5412 5422
= 4733 142
imp 5424 89
all 5425
imp 5426 89
+ 4728 17
+ 5428 1
+ 142 5
= 5429 5430
imp 5431 89
all 5432
imp 5433 89
imp 123 5434
imp 5427 5435
all 5436
* 998 142
+ 5438 1
= 5439 127
imp 5440 89
all 5441
imp 5442 89
+ 5438 17
+ 5444 1
= 5445 150
imp 5446 89
all 5447
imp 5448 89
imp 123 5449
imp 5443 5450
all 5451
all 5452
spec 159 1746 3959
spec 5453 5 5454
spec 5437 2339 5455
spec 5423 2339 5456
+ 5348 1
= 5458 127
imp 5459 89
all 5460
imp 5461 89
imp 4882 5462
= 4962 17
imp 5464 89
all 5465
imp 5466 89
imp 4468 5467
all 5468
imp 388 5469
spec 5470 5 3959
= 184 4716
imp 5472 89
all 5473
imp 5474 89
= 374 4728
imp 5476 89
all 5477
imp 5478 89
imp 4737 4643
imp 5479 5480
= 352 17
imp 5482 89
all 5483
imp 5484 89
= 352 5
imp 5486 89
all 5487
imp 5488 89
imp 123 5489
imp 5485 5490
all 5491
spec 140 6 3959
spec 5492 4664 5493
spec 5481 127 5494
* 51 17
s 5496
+ 5497 1
= 5498 4716
imp 5499 89
all 5500
imp 5501 89
= 184 5497
imp 5503 89
all 5504
imp 5505 89
* 51 127
s 5507
= 374 5508
imp 5509 89
all 5510
imp 5511 89
+ 5508 1
= 5513 5
imp 5514 89
all 5515
imp 5516 89
imp 5517 4643
imp 5512 5518
spec 5492 521 5493
spec 5519 4664 5520
= 6 521
= 183 1
imp 5523 4643
spec 125 6 3959
spec 5524 521 5525
= 1 5497
= 5497 1
+ 5 51
= 25 42
spec 15 5 3959
spec 5530 51 5531
+ 17 51
= 1 5533
= 5533 1
+ 5 0
s 5536
+ 17 0
s 5538
= 5539 208
add0 5
law 5541
refl 5537
law 5543
subst 5540 5536 5 5542 5544
addS 5 0
law 5546
subst 5535 5537 6 5545 5547
refl 5529
law 5549
subst 5534 5529 6 5548 5550
= 5497 208
spec 56 5 3959
refl 521
law 5554
subst 5552 520 5 5553 5555
subst 5528 6 5529 5551 5556
subst 5528 5529 3998 5532 5557
subst 5527 521 3998 5558 5555
subst 5523 5529 3998 5532 5551
subst 5523 3998 521 5559 5560
mp 5522 5526 5561
mp 5506 5521 5562
= 4717 4716
imp 5564 89
all 5565
imp 5566 89
= 5513 4728
imp 5568 89
all 5569
imp 5570 89
imp 4737 5517
imp 5571 5572
* 51 142
s 5574
+ 5575 1
= 5576 17
imp 5577 89
all 5578
imp 5579 89
= 5576 5
imp 5581 89
all 5582
imp 5583 89
imp 123 5584
imp 5580 5585
all 5586
spec 140 521 3959
spec 5587 4664 5588
spec 5573 4664 5589
= 25 17
imp 5591 89
all 5592
imp 5593 89
= 5513 4961
imp 5595 89
all 5596
imp 5597 89
imp 136 5598
imp 301 5599
imp 4128 5600
= 5498 5155
imp 5602 89
all 5603
imp 5604 89
imp 123 5605
imp 326 5606
imp 4251 5607
all 5608
= 5498 163
imp 5610 89
all 5611
imp 5612 89
imp 123 5613
imp 326 5614
imp 1353 5615
all 5616
all 5617
spec 1136 51 3959
spec 5618 813 5619
spec 5609 5 5620
spec 5601 5 5621
mp 2595 3959 3959
intro 5623
intro 5624
mp 2605 3959 5625
intro 5626
dne 5627
mp 2595 5622 5628
mp 320 3959 4072
intro 5630
mp 3965 3977 5631
mp 326 5629 5632
spec 107 5 3959
mp 5594 5633 5634
mp 5502 5590 5635
= 4664 4664
= 4716 1
imp 5638 4737
spec 125 4664 3959
spec 5639 4664 5640
refl 4664
law 5642
mp 5637 5641 5643
mp 5567 5636 5644
mp 5502 5563 5645
mp 5475 5495 5646
all 4964
imp 5648 89
imp 4973 5649
= 281 813
imp 5651 89
imp 280 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 326 5657
imp 5658 89
imp 439 5659
imp 5660 89
all 5652
imp 5662 89
imp 5661 5663
all 5664
spec 448 127 3959
spec 5665 813 5666
spec 5650 5 5667
mp 4950 5668 3959
mp 4721 5647 5669
mp 2446 3959 5670
intro 5671
= 0 127
imp 5673 89
= 2 142
imp 5675 89
all 5676
imp 5677 89
spec 3973 127 3974
spec 112 127 3959
mp 5678 5679 5680
subst 206 0 127 3959 4071
mp 1311 3959 5682
intro 5683
mp 5674 5681 5684
subst 388 0 5 4002 5685
mp 2446 3959 5686
intro 5687
mp 1448 5672 5688
intro 5689
dne 5690
mp 2446 5471 5691
spec 5463 1 5692
mp 4705 5693 3959
mp 5408 5457 5694
spec 107 2339 3959
mp 5404 5695 5696
mp 5369 5399 5697
= 5396 4664
= 5360 1
imp 5700 5379
spec 125 5396 3959
spec 5701 4664 5702
= 5360 1828
+ 51 353
+ 51 813
= 1 5706
= 5705 813
imp 4020 5708
imp 2613 2607
imp 5710 89
imp 5709 5711
imp 5712 89
imp 4956 4017
imp 4087 206
imp 5715 89
imp 5714 5716
imp 5717 89
imp 5718 5714
= 25 998
imp 5720 89
all 5721
imp 5722 89
= 8 965
imp 5723 5724
= 4206 17
imp 5726 89
all 5727
imp 5728 89
imp 5729 206
imp 5730 89
imp 5725 5731
imp 5732 89
imp 5733 5725
all 5734
spec 503 813 3959
spec 5735 51 5736
spec 5719 353 5737
mp 5713 5738 3959
spec 4053 813 4058
mp 4051 5740 4060
mp 2595 5741 5628
mp 4020 5739 5742
refl 5705
law 5744
subst 5707 5705 813 5743 5745
refl 813
law 5747
subst 2600 813 5705 5746 5748
+ 5 1094
* 5705 5
* 5706 17
= 1 5752
= 5752 1
+ 520 2339
+ 5496 4760
= 5756 1
= 5360 25
refl 5396
law 5759
subst 5758 2339 1094 5332 5760
= 5756 5336
refl 5755
law 5763
subst 5762 520 5 5553 5764
subst 5757 5396 5750 5761 5765
* 5706 1
+ 55 1958
= 5767 5768
* 3998 1
+ 55 59
= 5770 5771
all 5772
spec 80 51 3959
spec 5773 353 5774
spec 5769 5 5775
subst 5754 5755 5750 5766 5776
refl 5751
law 5778
subst 5753 5751 5750 5777 5779
subst 5700 5750 5751 5780 5761
subst 5704 5705 813 5749 5781
mp 5699 5703 5782
mp 5365 5698 5783
mp 4766 5359 5784
mp 4725 4759 5785
mp 4721 5786 5669
mp 4715 3959 5787
intro 5788
gen 5789
mp 4707 4709 5790
intro 5791
dne 5792
mp 4700 3959 5793
intro 5794
gen 5795
mp 4678 4694 5796
intro 5797
dne 5798
mp 4377 3959 5799
intro 5800
= 390 0
imp 5802 89
all 5803
imp 5804 89
= 4696 0
imp 5806 89
all 5807
imp 5808 89
= 4696 5
imp 5810 89
all 5811
imp 5812 89
imp 112 5813
imp 5809 5814
= 4711 17
imp 5816 89
all 5817
imp 5818 89
= 4711 5
imp 5820 89
all 5821
imp 5822 89
imp 123 5823
imp 5819 5824
all 5825
spec 140 302 3959
spec 5826 0 5827
spec 5815 5 5828
= 302 0
= 389 1
imp 5831 5813
spec 125 302 3959
spec 5832 0 5833
= 1269 0
imp 2124 3279
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 2124 4602
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 206
spec 3849 142 3959
spec 5846 1 5847
imp 4087 1311
imp 1755 4105
all 5850
all 5851
imp 5852 1775
imp 5853 89
imp 5854 89
imp 534 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 1442
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 4137
imp 5869 89
imp 5870 89
imp 2201 5871
imp 5872 89
imp 5873 89
imp 5849 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 2606 5879
imp 4150 295
imp 5881 89
imp 5880 5882
imp 5883 89
imp 5884 89
imp 1047 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
subst 5890 5 0 3959 3959
mp 5840 5848 5891
refl 1
law 5893
subst 3661 1 0 5892 5894
mul0 127
law 5896
subst 5835 0 1 5895 5897
mp 5830 5834 5898
mp 5805 5829 5899
= 2 127
imp 5901 89
all 5902
imp 5903 89
imp 136 112
imp 5904 5905
imp 123 112
imp 3969 5907
all 5908
spec 140 0 3959
spec 5909 5 5910
spec 5906 5 5911
mp 3969 5912 3976
= 5 5
imp 396 136
spec 125 5 3959
spec 5915 5 5916
mp 5914 5917 4001
mp 5594 5913 5918
mp 3969 5900 5919
mp 4377 3959 5920
intro 5921
mp 1448 5801 5922
intro 5923
dne 5924
intro 5925
gen 5926
intro 5927
imp 4705 5408
all 5929
imp 412 5930
spec 5931 1 3959
imp 136 201
imp 1015 5933
spec 4646 5 4647
spec 5934 17 5935
mp 330 5936 3959
= 374 6
imp 5938 89
all 5939
imp 5940 89
imp 5941 136
spec 506 5 3959
spec 5942 17 5943
mp 862 5944 3959
mp 495 5937 5945
mp 280 5932 5946
intro 5947
gen 5948
mp 4616 5928 5949
intro 5950
gen 5951
intro 5952
gen 5953
mp 4625 4658 5954
mp 4556 4622 5955
intro 5956
intro 5957
gen 5958
gen 5959
mp 3869 4546 5960
intro 5961
imp 3810 295
imp 1440 3813
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 3819 1274
imp 1267 5969
imp 5970 89
imp 5968 5971
imp 5972 89
imp 5973 89
imp 5963 5974
imp 5975 89
imp 5976 89
imp 1425 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 1424 5982
imp 5983 1466
imp 5984 89
imp 1743 3813
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 3819 1751
imp 1712 5991
imp 5992 89
imp 5990 5993
imp 5994 89
imp 5995 89
imp 3811 5996
imp 5997 89
imp 5998 89
imp 2041 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 2199 6004
imp 6005 3095
imp 6006 89
imp 6007 206
spec 3841 17 3959
spec 6008 5 6009
= 352 521
imp 6011 89
all 6012
imp 6013 89
+ 526 142
= 17 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6014 6020
imp 6021 89
imp 6022 89
imp 576 6023
imp 6024 89
imp 6025 89
imp 534 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 2124 119
imp 6034 6035
all 6036
spec 2177 0 3959
spec 6037 1 6038
spec 6036 51 6039
mp 2124 6040 3959
mp 588 6041 3959
subst 2226 1 51 6042 3959
mp 5985 6010 6043
intro 6044
mp 1468 3959 3959
intro 6046
intro 6047
mp 3843 3959 6048
intro 6049
dne 6050
mp 1468 6045 6051
intro 6052
mp 2124 3959 3959
intro 6054
intro 6055
mp 3843 3959 6056
intro 6057
dne 6058
mp 2124 6053 6059
intro 6060
mp 3844 6061 3959
mp 320 3959 6062
intro 6063
gen 6064
mp 3846 3959 6065
intro 6066
dne 6067
intro 6068
gen 6069
gen 6070
mp 3850 5962 6071
intro 6072
mp 1376 3959 3959
intro 6074
intro 6075
mp 3838 3959 6076
intro 6077
dne 6078
mp 1375 6079 3959
mp 206 3959 6080
intro 6081
imp 1256 3813
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 5971
imp 6088 89
imp 6089 89
imp 3811 6090
imp 6091 89
imp 6092 89
imp 1206 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 206
spec 3835 5 3959
spec 6099 1 6100
mp 3837 3959 3959
intro 6102
intro 6103
mp 3838 3959 6104
intro 6105
dne 6106
mp 1305 6107 3959
mp 3833 6101 6108
mp 206 3959 6109
intro 6110
mp 1375 6082 6111
intro 6112
dne 6113
intro 6114
gen 6115
gen 6116
mp 3842 6073 6117
intro 6118
= 8 51
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 2543 89
spec 3111 1 3959
spec 3110 51 6126
spec 125 1 3959
spec 124 51 6128
spec 3801 1 3959
mp 2543 6130 3959
mp 1298 6129 6131
mp 6123 3959 6132
intro 6133
mp 6125 6127 6134
mp 3835 3959 6135
intro 6136
spec 3808 1 3959
spec 3807 51 6138
mp 6123 6139 3959
mp 3835 3959 6140
intro 6141
mp 6124 6137 6142
intro 6143
dne 6144
gen 6145
mp 3836 6119 6146
intro 6147
imp 2037 1812
imp 2013 1975
all 6150
imp 2846 1258
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 1268 2695
imp 2595 6157
imp 6158 89
imp 6156 6159
imp 6160 89
imp 6161 89
imp 408 6162
imp 6163 89
imp 6164 89
imp 2832 6165
imp 6166 89
imp 6167 2832
all 6168
all 6169
spec 1905 127 3959
spec 6170 17 6171
spec 6151 5 6172
spec 6149 1 6173
mp 1285 6174 3959
mp 1205 6175 3959
mp 320 3959 6176
intro 6177
gen 6178
mp 1287 3959 6179
intro 6180
dne 6181
intro 6182
gen 6183
intro 6184
gen 6185
gen 6186
mp 3809 6148 6187
intro 6188
spec 3799 1 3959
spec 3798 51 6190
mp 2543 6191 3959
spec 97 1 3959
mp 97 6192 6193
intro 6194
gen 6195
mp 3802 6189 6196
intro 6197
imp 619 396
imp 136 6199
spec 229 5 3959
spec 6200 1 6201
imp 207 136
imp 1358 6203
spec 3121 5 3959
spec 6204 1 6205
mp 1488 6206 3959
mp 207 6207 3959
mp 123 6202 6208
spec 3121 1 3959
spec 3120 5 6210
mp 623 6211 3959
mp 1448 6212 3959
mp 219 6209 6213
mp 119 3959 6214
intro 6215
subst 119 0 5 4002 3959
intro 6217
= 48 17
imp 6219 89
all 6220
imp 6221 89
spec 3795 5 3959
subst 725 1 0 3959 3959
mp 6222 6223 6224
mp 320 6218 6225
subst 3661 1 5 6226 5894
mp 119 3959 6227
intro 6228
mp 207 6216 6229
intro 6230
dne 6231
mp 119 3959 6232
intro 6233
subst 3661 1 0 3959 5894
subst 396 0 1 6235 3959
intro 6236
spec 3795 1 3959
subst 623 5 0 3959 3959
mp 3794 6238 6239
mp 206 6237 6240
mp 119 3959 6241
intro 6242
mp 1448 6234 6243
intro 6244
dne 6245
intro 6246
intro 6247
gen 6248
gen 6249
mp 3800 6198 6250
intro 6251
spec 49 1 3959
* 0 5
= 1 6254
refl 48
law 6256
subst 6255 48 5 3959 6257
subst 396 48 0 6253 6258
mp 320 3959 6259
intro 6260
gen 6261
mp 3793 3959 6262
intro 6263
dne 6264
intro 6265
gen 6266
mp 3796 6252 6267
intro 6268
imp 2607 2193
= 7 813
imp 6271 89
all 6272
imp 6273 89
+ 1958 5
= 6275 353
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6274 6280
imp 6281 89
imp 4011 6282
imp 6283 89
imp 6270 6284
imp 6285 89
imp 6286 89
all 6287
imp 320 2952
= 331 813
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 330 6294
imp 6295 89
imp 326 6296
imp 6297 89
imp 6289 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
spec 346 127 3959
spec 6303 142 6304
+ 5 127
= 17 6306
* 2616 1713
= 184 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 573
all 6313
all 6314
* 1713 965
s 6316
* 6317 5
s 6318
= 374 6319
imp 6320 89
all 6321
imp 6322 89
* 1 6319
+ 6324 127
= 17 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6323 6330
imp 6331 89
imp 6332 89
imp 6315 6333
imp 6334 89
imp 6335 89
imp 534 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 4278
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
* 4089 1915
= 184 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 573
all 6357
all 6358
* 1915 998
s 6360
* 6361 5
s 6362
= 374 6363
imp 6364 89
all 6365
imp 6366 89
* 1 6363
+ 6368 127
= 17 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 6367 6374
imp 6375 89
imp 6376 89
imp 6359 6377
imp 6378 89
imp 6379 89
imp 534 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 1469
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
spec 1478 1628 3959
spec 6396 353 6397
+ 17 142
= 127 6399
= 142 1
imp 2951 4829
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 4300 1311
imp 1755 4318
all 6408
all 6409
imp 6410 1775
imp 6411 89
imp 6412 89
imp 534 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 1442
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 4350
imp 6427 89
imp 6428 89
imp 2201 6429
imp 6430 89
imp 6431 89
imp 6407 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 4295 6437
imp 4363 295
imp 6439 89
imp 6438 6440
imp 6441 89
imp 6442 89
imp 6388 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 4194 4368
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
+ 1 353
= 5 6454
imp 6453 6455
imp 6448 6456
* 4212 2616
= 184 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 573
all 6463
all 6464
s 6308
* 6466 5
s 6467
= 374 6468
imp 6469 89
all 6470
imp 6471 89
* 1 6468
+ 6473 127
= 17 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6472 6479
imp 6480 89
imp 6481 89
imp 6465 6482
imp 6483 89
imp 6484 89
imp 534 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 4922
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 5007 4463
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
+ 1 813
= 5 6504
imp 6503 6505
imp 6498 6506
all 6507
* 4302 965
= 184 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 573
all 6514
all 6515
* 4089 813
s 6517
* 6518 5
s 6519
= 374 6520
imp 6521 89
all 6522
imp 6523 89
* 1 6520
+ 6525 127
= 17 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6524 6531
imp 6532 89
imp 6533 89
imp 6516 6534
imp 6535 89
imp 6536 89
imp 534 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 5091
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 5139
all 6551
all 6552
spec 3758 813 3959
mp 2606 6554 3959
spec 6553 142 6555
spec 6508 1 6556
spec 6457 17 6557
mp 6349 6558 3959
mp 6406 6559 3959
+ 6308 820
= 184 6561
imp 6562 89
all 6563
imp 6564 89
imp 6565 573
all 6566
all 6567
+ 6316 353
s 6569
* 6570 5
s 6571
= 374 6572
imp 6573 89
all 6574
imp 6575 89
* 1 6572
+ 6577 127
= 17 6578
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 6576 6583
imp 6584 89
imp 6585 89
imp 6568 6586
imp 6587 89
imp 6588 89
imp 534 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 4210 2607
imp 4164 4228
all 6599
all 6600
imp 6601 4183
imp 6602 89
imp 6603 89
imp 534 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 1442
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 4260
imp 6618 89
imp 6619 89
imp 4836 6620
imp 6621 89
imp 6622 89
imp 6598 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 4205 6628
imp 4273 1913
imp 6630 89
imp 6629 6631
imp 6632 89
imp 6633 89
imp 6597 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
+ 6352 965
= 184 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 573
all 6645
all 6646
+ 6360 813
s 6648
* 6649 5
s 6650
= 374 6651
imp 6652 89
all 6653
imp 6654 89
* 1 6651
+ 6656 127
= 17 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6655 6662
imp 6663 89
imp 6664 89
imp 6647 6665
imp 6666 89
imp 6667 89
imp 534 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 4300 4936
imp 320 4936
imp 4977 4318
all 6679
all 6680
imp 6681 4996
imp 6682 89
imp 6683 89
imp 534 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 1442
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 4350
imp 6698 89
imp 6699 89
imp 6678 6700
imp 6701 89
imp 6702 89
imp 6677 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 4295 6708
imp 4363 2607
imp 6710 89
imp 6709 6711
imp 6712 89
imp 6713 89
imp 6676 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6388 4368
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 6401
imp 6719 6725
+ 6458 998
= 184 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 573
all 6732
all 6733
s 6561
* 6735 5
s 6736
= 374 6737
imp 6738 89
all 6739
imp 6740 89
* 1 6737
+ 6742 127
= 17 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6741 6748
imp 6749 89
imp 6750 89
imp 6734 6751
imp 6752 89
imp 6753 89
imp 534 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 4922
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6493 4463
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 119
imp 6767 6773
all 6774
* 4302 4089
+ 6776 965
= 184 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 573
all 6782
all 6783
+ 6352 813
s 6785
* 6786 5
s 6787
= 374 6788
imp 6789 89
all 6790
imp 6791 89
* 1 6788
+ 6793 127
= 17 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6792 6799
imp 6800 89
imp 6801 89
imp 6784 6802
imp 6803 89
imp 6804 89
imp 534 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 5091
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
= 184 6776
imp 6819 89
all 6820
imp 6821 89
imp 6822 573
all 6823
all 6824
s 6352
* 6826 5
s 6827
= 374 6828
imp 6829 89
all 6830
imp 6831 89
* 1 6828
+ 6833 127
= 17 6834
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 6832 6839
imp 6840 89
imp 6841 89
imp 6825 6842
imp 6843 89
imp 6844 89
imp 534 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 5133
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 119
imp 6818 6859
all 6860
all 6861
imp 4941 6862
* 4397 998
+ 6864 965
= 184 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 573
all 6870
all 6871
* 4212 820
+ 6873 813
s 6874
* 6875 5
s 6876
= 374 6877
imp 6878 89
all 6879
imp 6880 89
* 1 6877
+ 6882 127
= 17 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6881 6888
imp 6889 89
imp 6890 89
imp 6872 6891
imp 6892 89
imp 6893 89
imp 534 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 5251
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
= 184 6864
imp 6908 89
all 6909
imp 6910 89
imp 6911 573
all 6912
all 6913
s 6873
* 6915 5
s 6916
= 374 6917
imp 6918 89
all 6919
imp 6920 89
* 1 6917
+ 6922 127
= 17 6923
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 6921 6928
imp 6929 89
imp 6930 89
imp 6914 6931
imp 6932 89
imp 6933 89
imp 534 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 5293
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 119
imp 6907 6948
all 6949
all 6950
imp 4960 6951
all 6952
spec 3291 813 3959
spec 6953 142 6954
spec 6863 5 6955
+ 2654 17
= 6957 813
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 1210 6962
= 5 353
imp 4936 6964
imp 6963 89
imp 4020 6966
imp 6967 89
imp 6965 6968
mp 6967 3959 3959
intro 6970
intro 6971
mp 6969 3959 6972
intro 6973
dne 6974
mp 4020 6975 5742
mp 1210 3959 3959
intro 6977
intro 6978
mp 6963 6976 6979
intro 6980
dne 6981
mp 1210 6956 6982
spec 6775 127 6983
spec 6726 1 6984
imp 1047 6714
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
* 813 142
+ 6991 5
* 820 353
+ 6993 17
= 1 6994
imp 6969 89
imp 4936 1913
+ 6993 1
= 6998 813
imp 6999 89
imp 4941 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 4020 7005
imp 7006 89
imp 6997 7007
imp 7008 89
imp 4951 2607
* 965 813
+ 7011 1
= 7012 820
imp 7013 89
imp 4960 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 4956 7019
imp 7020 89
imp 7010 7021
imp 7022 89
imp 4951 2880
+ 4129 5
= 7025 820
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 4941 7030
imp 7031 89
imp 4956 7032
imp 7033 89
imp 7024 7034
imp 7035 89
imp 7036 6999
imp 7023 7037
imp 5145 320
* 998 17
+ 7040 1
= 7041 965
imp 7042 89
imp 5154 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 5150 7048
imp 7049 89
imp 7039 7050
imp 7051 89
imp 5145 2600
+ 4252 5
= 7054 965
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 4960 7059
imp 7060 89
imp 5150 7061
imp 7062 89
imp 7053 7063
imp 7064 89
= 4962 820
imp 7065 7066
imp 7052 7067
all 7068
= 414 998
imp 7070 89
imp 412 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 301 7076
imp 7077 89
imp 408 7078
imp 7079 89
imp 295 4199
= 303 998
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 280 7086
imp 7087 89
imp 301 7088
imp 7089 89
imp 7081 7090
imp 7091 89
= 281 965
imp 7092 7093
imp 7080 7094
all 7095
all 7096
spec 437 353 3959
spec 7097 813 7098
spec 7069 142 7099
spec 7038 5 7100
mp 7009 7101 3959
mp 6996 7102 3959
refl 6992
law 7104
subst 6995 6992 353 7103 7105
subst 6990 353 6992 7106 3959
mp 6639 6985 7107
mp 6349 7108 3959
subst 6401 1 6399 6560 7109
mp 6400 3959 7110
intro 7111
gen 7112
mp 6351 6398 7113
intro 7114
dne 7115
mp 6307 3959 7116
intro 7117
gen 7118
mp 6288 6305 7119
intro 7120
dne 7121
intro 7122
intro 7123
gen 7124
gen 7125
intro 7126
intro 7127
gen 7128
gen 7129
gen 7130
mp 3790 6269 7131
intro 7132
* 998 2924
= 184 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 573
all 7139
all 7140
* 820 1048
s 7142
* 7143 5
s 7144
= 374 7145
imp 7146 89
all 7147
imp 7148 89
* 1 7145
+ 7150 127
= 17 7151
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 7149 7156
imp 7157 89
imp 7158 89
imp 7141 7159
imp 7160 89
imp 7161 89
imp 534 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 3063
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
= 184 2924
imp 7176 89
all 7177
imp 7178 89
imp 7179 573
all 7180
all 7181
s 1048
* 7183 5
s 7184
= 374 7185
imp 7186 89
all 7187
imp 7188 89
* 1 7185
+ 7190 127
= 17 7191
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 7189 7196
imp 7197 89
imp 7198 89
imp 7182 7199
imp 7200 89
imp 7201 89
imp 534 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 3746
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
+ 1 183
= 5 7216
imp 7215 7217
imp 7175 7218
all 7219
all 7220
imp 3756 7221
all 7222
* 965 0
= 184 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 573
all 7229
all 7230
* 813 0
s 7232
* 7233 5
s 7234
= 374 7235
imp 7236 89
all 7237
imp 7238 89
* 1 7235
+ 7240 127
= 17 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7239 7246
imp 7247 89
imp 7248 89
imp 7231 7249
imp 7250 89
imp 7251 89
imp 534 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 2227
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 2124 2254
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
+ 1 0
= 5 7271
imp 7270 7272
imp 7265 7273
all 7274
all 7275
ind 3756
= 1 5536
add0 1
law 7279
refl 7271
law 7281
subst 7278 7271 1 7280 7282
imp 2124 2227
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 2124 3000
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 2124 3746
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 396
imp 7293 7299
imp 2124 3219
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 5840 119
imp 7305 7306
all 7307
imp 7270 119
imp 7288 7309
all 7310
all 7311
spec 2264 0 3959
spec 7312 17 7313
spec 7308 5 7314
spec 7300 1 7315
imp 1047 3000
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
* 17 0
mul0 17
law 7323
subst 7321 7322 0 7324 3959
mp 7288 7316 7325
mp 7270 7326 3959
subst 396 1 7271 7283 7327
intro 7328
intro 7329
gen 7330
gen 7331
mp 7276 7277 7332
imp 3284 89
all 7334
* 1915 1713
= 184 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 573
all 7341
all 7342
s 3668
* 7344 5
s 7345
= 374 7346
imp 7347 89
all 7348
imp 7349 89
* 1 7346
+ 7351 127
= 17 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7350 7357
imp 7358 89
imp 7359 89
imp 7343 7360
imp 7361 89
imp 7362 89
imp 534 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 1469
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
spec 1478 413 3959
spec 7379 127 7380
+ 5 258
= 17 7382
imp 2951 4602
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 4194 1469
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
spec 1478 127 3959
spec 7398 142 7399
+ 17 351
= 127 7401
imp 4087 320
= 1048 0
imp 7404 320
imp 1210 4105
all 7406
all 7407
imp 7408 1245
imp 7409 89
imp 7410 89
imp 534 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
= 64 1759
imp 7420 89
imp 7419 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7404 89
imp 7427 4134
imp 4128 7428
imp 7429 89
imp 7426 7430
imp 7431 89
imp 7432 89
imp 7405 7433
imp 7434 89
imp 7435 89
imp 7403 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 2606 7441
imp 4150 206
imp 7443 89
imp 7442 7444
imp 7445 89
imp 7446 89
all 7447
= 1759 0
imp 7449 320
= 64 2924
imp 7451 89
imp 1342 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7449 89
imp 7458 1359
imp 1353 7459
imp 7460 89
imp 7457 7461
imp 7462 89
imp 7463 89
imp 7450 7464
imp 7465 89
imp 7466 89
imp 1310 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 1305 7472
imp 7473 1377
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
spec 1383 351 3959
spec 7478 353 7479
+ 127 354
= 142 7481
= 353 1
+ 25 51
+ 13 51
+ 142 1048
= 7485 7486
+ 5 353
imp 4210 1311
imp 1755 4228
all 7490
all 7491
imp 7492 1775
imp 7493 89
imp 7494 89
imp 534 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7503 1442
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 4260
imp 7509 89
imp 7510 89
imp 2201 7511
imp 7512 89
imp 7513 89
imp 7489 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 4205 7519
imp 4273 295
imp 7521 89
imp 7520 7522
imp 7523 89
imp 7524 89
imp 4194 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
* 2616 1915
= 184 7531
imp 7532 89
all 7533
imp 7534 89
imp 7535 573
all 7536
all 7537
s 3158
* 7539 5
s 7540
= 374 7541
imp 7542 89
all 7543
imp 7544 89
* 1 7541
+ 7546 127
= 17 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7545 7552
imp 7553 89
imp 7554 89
imp 7538 7555
imp 7556 89
imp 7557 89
imp 534 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 4829
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
* 4089 2616
= 184 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 573
all 7577
all 7578
s 7336
* 7580 5
s 7581
= 374 7582
imp 7583 89
all 7584
imp 7585 89
* 1 7582
+ 7587 127
= 17 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7586 7593
imp 7594 89
imp 7595 89
imp 7579 7596
imp 7597 89
imp 7598 89
imp 534 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 4872
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 5007 4368
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
= 127 6504
imp 7617 7618
imp 7612 7619
* 4212 4089
= 184 7621
imp 7622 89
all 7623
imp 7624 89
imp 7625 573
all 7626
all 7627
s 7531
* 7629 5
s 7630
= 374 7631
imp 7632 89
all 7633
imp 7634 89
* 1 7631
+ 7636 127
= 17 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 7635 7642
imp 7643 89
imp 7644 89
imp 7628 7645
imp 7646 89
imp 7647 89
imp 534 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 4922
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
= 184 4089
imp 7662 89
all 7663
imp 7664 89
imp 7665 573
all 7666
all 7667
s 1915
* 7669 5
s 7670
= 374 7671
imp 7672 89
all 7673
imp 7674 89
* 1 7671
+ 7676 127
= 17 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7675 7682
imp 7683 89
imp 7684 89
imp 7668 7685
imp 7686 89
imp 7687 89
imp 534 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 4463
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
+ 1 820
= 5 7702
imp 7701 7703
imp 7661 7704
all 7705
spec 7706 17 3959
spec 7620 5 7707
mp 7571 7708 3959
mp 7530 7709 3959
subst 296 17 7488 7710 5316
+ 17 813
+ 7712 5
+ 7713 51
+ 1 1048
= 7714 7715
= 184 7669
imp 7717 89
all 7718
imp 7719 89
imp 7720 573
all 7721
all 7722
s 3532
* 7724 5
s 7725
= 374 7726
imp 7727 89
all 7728
imp 7729 89
* 1 7726
+ 7731 127
= 17 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 7730 7737
imp 7738 89
imp 7739 89
imp 7723 7740
imp 7741 89
imp 7742 89
imp 534 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 6634
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 4300 1913
imp 2920 4318
all 7758
all 7759
imp 7760 2940
imp 7761 89
imp 7762 89
imp 534 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 1442
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 7776 4350
imp 7777 89
imp 7778 89
imp 2960 7779
imp 7780 89
imp 7781 89
imp 7757 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 4295 7787
imp 4363 1311
imp 7789 89
imp 7788 7790
imp 7791 89
imp 7792 89
imp 5007 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
s 2616
= 184 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 573
all 7804
all 7805
s 3006
* 7807 5
s 7808
= 374 7809
imp 7810 89
all 7811
imp 7812 89
* 1 7809
+ 7814 127
= 17 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7813 7820
imp 7821 89
imp 7822 89
imp 7806 7823
imp 7824 89
imp 7825 89
imp 534 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 6714
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 4210 320
imp 1210 4228
all 7841
all 7842
imp 7843 1245
imp 7844 89
imp 7845 89
imp 534 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 7452
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7458 4257
imp 4251 7860
imp 7861 89
imp 7859 7862
imp 7863 89
imp 7864 89
imp 7450 7865
imp 7866 89
imp 7867 89
imp 7840 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 4205 7873
imp 4273 206
imp 7875 89
imp 7874 7876
imp 7877 89
= 142 25
imp 7878 7879
imp 7839 7880
imp 7798 7881
imp 4395 2607
imp 4164 4413
all 7884
all 7885
imp 7886 4183
imp 7887 89
imp 7888 89
imp 534 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 1442
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7902 4445
imp 7903 89
imp 7904 89
imp 4836 7905
imp 7906 89
imp 7907 89
imp 7883 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 4390 7913
imp 4458 1913
imp 7915 89
imp 7914 7916
imp 7917 89
imp 7918 89
imp 7696 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
s 4089
= 184 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 573
all 7930
all 7931
s 7669
* 7933 5
s 7934
= 374 7935
imp 7936 89
all 7937
imp 7938 89
* 1 7935
+ 7940 127
= 17 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7939 7946
imp 7947 89
imp 7948 89
imp 7932 7949
imp 7950 89
imp 7951 89
imp 534 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 4922
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 4300 320
= 2924 0
imp 7967 320
imp 1210 4318
all 7969
all 7970
imp 7971 1245
imp 7972 89
imp 7973 89
imp 534 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
= 64 3532
imp 7983 89
imp 7982 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7967 89
imp 7990 4347
imp 4341 7991
imp 7992 89
imp 7989 7993
imp 7994 89
imp 7995 89
imp 7968 7996
imp 7997 89
imp 7998 89
imp 7966 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 4295 8004
imp 4363 206
imp 8006 89
imp 8005 8007
imp 8008 89
= 5 128
imp 8009 8010
imp 7965 8011
imp 7924 8012
all 8013
= 184 4212
imp 8015 89
all 8016
imp 8017 89
imp 8018 573
all 8019
all 8020
* 7799 5
s 8022
= 374 8023
imp 8024 89
all 8025
imp 8026 89
* 1 8023
+ 8028 127
= 17 8029
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 8027 8034
imp 8035 89
imp 8036 89
imp 8021 8037
imp 8038 89
imp 8039 89
imp 534 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 5023 1913
imp 2920 5041
all 8050
all 8051
imp 8052 2940
imp 8053 89
imp 8054 89
imp 534 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 1442
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 5073
imp 8069 89
imp 8070 89
imp 2960 8071
imp 8072 89
imp 8073 89
imp 8049 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 5018 8079
imp 5086 1311
imp 8081 89
imp 8080 8082
imp 8083 89
imp 8084 89
imp 8048 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
s 4212
= 184 8091
imp 8092 89
all 8093
imp 8094 89
imp 8095 573
all 8096
all 8097
s 7799
* 8099 5
s 8100
= 374 8101
imp 8102 89
all 8103
imp 8104 89
* 1 8101
+ 8106 127
= 17 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8105 8112
imp 8113 89
imp 8114 89
imp 8098 8115
imp 8116 89
imp 8117 89
imp 534 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8126 5091
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 4395 320
= 3532 0
imp 8133 320
imp 1210 4413
all 8135
all 8136
imp 8137 1245
imp 8138 89
imp 8139 89
imp 534 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
= 64 3006
imp 8149 89
imp 8148 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8133 89
imp 8156 4442
imp 4436 8157
imp 8158 89
imp 8155 8159
imp 8160 89
imp 8161 89
imp 8134 8162
imp 8163 89
imp 8164 89
imp 8132 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 4390 8170
imp 4458 206
imp 8172 89
imp 8171 8173
imp 8174 89
imp 8175 3098
imp 8131 8176
imp 8090 8177
all 8178
all 8179
= 184 4302
imp 8181 89
all 8182
imp 8183 89
imp 8184 573
all 8185
all 8186
* 7925 5
s 8188
= 374 8189
imp 8190 89
all 8191
imp 8192 89
* 1 8189
+ 8194 127
= 17 8195
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 8193 8200
imp 8201 89
imp 8202 89
imp 8187 8203
imp 8204 89
imp 8205 89
imp 534 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 3000
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
s 4302
= 184 8220
imp 8221 89
all 8222
imp 8223 89
imp 8224 573
all 8225
all 8226
s 7925
* 8228 5
s 8229
= 374 8230
imp 8231 89
all 8232
imp 8233 89
* 1 8230
+ 8235 127
= 17 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 8234 8241
imp 8242 89
imp 8243 89
imp 8227 8244
imp 8245 89
imp 8246 89
imp 534 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 3063
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
= 3006 0
imp 8261 320
= 64 7669
imp 8263 89
imp 1743 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8261 89
imp 8270 1751
imp 1712 8271
imp 8272 89
imp 8269 8273
imp 8274 89
imp 8275 89
imp 8262 8276
imp 8277 89
imp 8278 89
imp 2041 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 2199 8284
imp 8285 3095
imp 8286 89
imp 8287 3098
imp 8260 8288
imp 8219 8289
all 8290
all 8291
all 8292
spec 3105 353 3959
spec 8293 813 8294
spec 8180 5 8295
spec 8014 127 8296
spec 7882 1 8297
mp 7530 8298 3959
mp 7756 8299 3959
mp 7446 8300 3959
refl 127
law 8302
subst 2193 127 8 8301 8303
= 7714 1
+ 1 7488
+ 51 8306
+ 8 354
+ 18 1048
= 1 8309
= 8309 1
+ 13 5705
+ 5318 5706
= 8313 1
+ 51 7488
+ 1 8315
+ 5 246
+ 51 8
= 8317 8318
spec 34 1 3959
spec 33 51 8320
spec 8319 7488 8321
+ 5 5705
+ 1 8323
+ 17 5706
+ 5 8325
= 8326 8
+ 17 246
+ 51 25
= 8328 8329
+ 127 8
+ 5 128
= 8331 8332
all 8333
spec 34 5 3959
spec 8334 51 8335
spec 8330 353 8336
refl 8324
law 8338
subst 8327 8323 8315 8337 8339
+ 5318 1
= 8341 31
spec 23 1 3959
spec 22 5 8343
spec 8342 5705 8344
subst 8314 8324 8316 8340 8345
subst 8314 8316 8307 8322 8346
+ 13 354
+ 5318 1048
= 8349 8341
= 1048 1
+ 353 51
= 1907 6504
spec 15 353 3959
spec 8353 51 8354
+ 813 51
= 1 8356
= 8356 1
+ 353 0
s 8359
+ 813 0
s 8361
= 8362 208
add0 353
law 8364
refl 8360
law 8366
subst 8363 8359 353 8365 8367
addS 353 0
law 8369
subst 8358 8360 354 8368 8370
refl 8352
law 8372
subst 8357 8352 354 8371 8373
subst 8351 8352 5705 8355 8374
refl 8348
law 8376
subst 8350 354 5705 8375 8377
= 8309 7715
spec 5530 1 5531
refl 8308
law 8381
subst 8379 8 13 8380 8382
subst 8311 8348 8312 8378 8383
subst 8311 8312 8307 8347 8384
subst 8310 8308 8307 8385 8382
+ 8306 51
+ 5 7712
+ 8388 51
= 8389 1
+ 7488 51
+ 1 8391
+ 7712 51
+ 5 8393
= 8394 8
= 8393 1
+ 5 8352
+ 17 8356
= 8398 25
refl 8397
law 8400
subst 8399 8352 5705 8355 8401
+ 7712 1
+ 17 1907
= 8403 8404
= 174 8331
all 8406
spec 23 5 3959
spec 8407 353 8408
spec 8405 51 8409
subst 8396 8397 8323 8402 8410
subst 8396 8323 8315 8337 8411
refl 8392
law 8413
subst 8395 8391 8315 8412 8414
+ 8388 1
+ 5 8403
= 8416 8417
spec 22 7488 8343
spec 8418 51 8419
subst 8390 8392 8316 8415 8420
subst 8390 8316 8307 8322 8421
= 7714 3522
+ 7488 1
= 7713 1
+ 5 6454
spec 8334 1 8335
spec 32 353 8427
+ 5 1807
+ 813 5
+ 17 8430
= 8431 25
spec 8353 1 8354
refl 8429
law 8434
subst 8432 1807 6454 8433 8435
spec 8405 1 8409
subst 8425 8429 8426 8436 8437
subst 8425 8426 8306 8428 8438
+ 8424 51
refl 8440
law 8441
subst 8423 8424 8306 8439 8442
subst 8305 8387 8307 8422 8443
subst 8305 8307 8308 8386 8444
subst 7716 8 127 8304 8445
subst 7487 7488 17 7711 8446
* 2616 7669
= 184 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 573
all 8453
all 8454
s 3533
* 8456 5
s 8457
= 374 8458
imp 8459 89
all 8460
imp 8461 89
* 1 8458
+ 8463 127
= 17 8464
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 8462 8469
imp 8470 89
imp 8471 89
imp 8455 8472
imp 8473 89
imp 8474 89
imp 534 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 4210 4936
imp 4977 4228
all 8485
all 8486
imp 8487 4996
imp 8488 89
imp 8489 89
imp 534 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 1442
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 4260
imp 8504 89
imp 8505 89
imp 6678 8506
imp 8507 89
imp 8508 89
imp 8484 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 4205 8514
imp 4273 2607
imp 8516 89
imp 8515 8517
imp 8518 89
imp 8519 89
imp 8483 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
* 4089 7799
= 184 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 573
all 8531
all 8532
* 1915 3006
s 8534
* 8535 5
s 8536
= 374 8537
imp 8538 89
all 8539
imp 8540 89
* 1 8537
+ 8542 127
= 17 8543
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
imp 8541 8548
imp 8549 89
imp 8550 89
imp 8533 8551
imp 8552 89
imp 8553 89
imp 534 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 4300 4951
imp 320 4951
imp 7665 4318
all 8565
all 8566
imp 8567 7685
imp 8568 89
imp 8569 89
imp 534 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 1442
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8583 4350
imp 8584 89
imp 8585 89
imp 8564 8586
imp 8587 89
imp 8588 89
imp 8563 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 4295 8594
imp 4363 4936
imp 8596 89
imp 8595 8597
imp 8598 89
imp 8599 89
imp 8562 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
+ 128 51
= 353 8606
imp 7878 8607
imp 7612 8608
imp 8605 8609
* 4212 7925
= 184 8611
imp 8612 89
all 8613
imp 8614 89
imp 8615 573
all 8616
all 8617
s 8448
* 8619 5
s 8620
= 374 8621
imp 8622 89
all 8623
imp 8624 89
* 1 8621
+ 8626 127
= 17 8627
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 8625 8632
imp 8633 89
imp 8634 89
imp 8618 8635
imp 8636 89
imp 8637 89
imp 534 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 4395 5145
imp 320 5145
imp 8018 4413
all 8649
all 8650
imp 8651 8037
imp 8652 89
imp 8653 89
imp 534 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 8662 1442
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 4445
imp 8668 89
imp 8669 89
imp 8648 8670
imp 8671 89
imp 8672 89
imp 8647 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 4390 8678
imp 4458 4951
imp 8680 89
imp 8679 8681
imp 8682 89
imp 8683 89
imp 8646 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
= 813 3646
imp 8009 8690
imp 7661 8691
imp 8689 8692
all 8693
* 4302 8091
= 184 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 573
all 8700
all 8701
s 8526
* 8703 5
s 8704
= 374 8705
imp 8706 89
all 8707
imp 8708 89
* 1 8705
+ 8710 127
= 17 8711
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 8709 8716
imp 8717 89
imp 8718 89
imp 8702 8719
imp 8720 89
imp 8721 89
imp 534 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 8085
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
* 4302 4212
= 184 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 573
all 8741
all 8742
s 7572
* 8744 5
s 8745
= 374 8746
imp 8747 89
all 8748
imp 8749 89
* 1 8746
+ 8751 127
= 17 8752
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 8750 8757
imp 8758 89
imp 8759 89
imp 8743 8760
imp 8761 89
imp 8762 89
imp 534 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 5091
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 8175 3647
imp 8776 8777
imp 8735 8778
all 8779
all 8780
* 4397 3532
= 184 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 573
all 8787
all 8788
* 4212 1759
s 8790
* 8791 5
s 8792
= 374 8793
imp 8794 89
all 8795
imp 8796 89
* 1 8793
+ 8798 127
= 17 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8797 8804
imp 8805 89
imp 8806 89
imp 8789 8807
imp 8808 89
imp 8809 89
imp 534 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 5183 1913
imp 2920 5201
all 8820
all 8821
imp 8822 2940
imp 8823 89
imp 8824 89
imp 534 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 1442
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 5233
imp 8839 89
imp 8840 89
imp 2960 8841
imp 8842 89
imp 8843 89
imp 8819 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 5178 8849
imp 5246 1311
imp 8851 89
imp 8850 8852
imp 8853 89
imp 8854 89
imp 8818 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 6942 5251
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 5023 320
imp 1210 5041
all 8867
all 8868
imp 8869 1245
imp 8870 89
imp 8871 89
imp 534 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 8880 3620
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 3626 5070
imp 5064 8886
imp 8887 89
imp 8885 8888
imp 8889 89
imp 8890 89
imp 3618 8891
imp 8892 89
imp 8893 89
imp 8866 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 5018 8899
imp 5086 206
imp 8901 89
imp 8900 8902
imp 8903 89
imp 8904 3647
imp 8865 8905
imp 8860 8906
all 8907
all 8908
all 8909
imp 4205 8910
spec 3655 813 3959
spec 8911 353 8912
mp 2606 8913 3959
spec 8781 142 8914
spec 8694 17 8915
spec 8610 1 8916
mp 8525 8917 3959
mp 7571 8918 3959
mp 7446 8919 3959
subst 7483 7484 7481 8447 8920
mp 7482 3959 8921
intro 8922
gen 8923
mp 7448 7480 8924
intro 8925
dne 8926
mp 7402 3959 8927
intro 8928
gen 8929
mp 7390 7400 8930
intro 8931
dne 8932
mp 7383 3959 8933
intro 8934
gen 8935
mp 7335 7381 8936
intro 8937
dne 8938
intro 8939
intro 8940
gen 8941
gen 8942
intro 8943
gen 8944
mp 7223 7333 8945
intro 8946
gen 8947
mp 3759 7133 8948
intro 8949
= 353 208
imp 8951 89
all 8952
= 246 353
imp 8954 89
all 8955
imp 8956 89
spec 251 142 3959
spec 4053 142 4058
mp 4051 8959 4060
mp 1712 3959 3959
intro 8961
intro 8962
mp 2957 3959 8963
intro 8964
dne 8965
mp 1712 8960 8966
mp 8957 8958 8967
+ 18 51
= 127 8969
+ 7531 820
= 184 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 573
all 8976
all 8977
+ 3158 353
s 8979
* 8980 5
s 8981
= 374 8982
imp 8983 89
all 8984
imp 8985 89
* 1 8982
+ 8987 127
= 17 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8986 8993
imp 8994 89
imp 8995 89
imp 8978 8996
imp 8997 89
imp 8998 89
imp 534 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 4278
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
+ 7572 965
= 184 9015
imp 9016 89
all 9017
imp 9018 89
imp 9019 573
all 9020
all 9021
+ 7336 813
s 9023
* 9024 5
s 9025
= 374 9026
imp 9027 89
all 9028
imp 9029 89
* 1 9026
+ 9031 127
= 17 9032
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 9030 9037
imp 9038 89
imp 9039 89
imp 9022 9040
imp 9041 89
imp 9042 89
imp 534 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 1469
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
+ 2710 1
spec 1478 9060 3959
spec 9059 353 9061
+ 2707 51
= 142 9063
= 3541 0
imp 9065 320
= 64 7134
imp 9067 89
imp 7854 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9065 89
imp 9074 4257
imp 4251 9075
imp 9076 89
imp 9073 9077
imp 9078 89
imp 9079 89
imp 9066 9080
imp 9081 89
imp 9082 89
imp 7840 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 4205 9088
imp 9089 7876
imp 9090 89
imp 9091 89
all 9092
= 7134 0
imp 9094 320
= 64 3533
imp 9096 89
imp 1342 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9094 89
imp 9103 1359
imp 1353 9104
imp 9105 89
imp 9102 9106
imp 9107 89
imp 9108 89
imp 9095 9109
imp 9110 89
imp 9111 89
imp 1310 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 1305 9117
imp 9118 1377
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
* 813 354
spec 1383 9124 3959
spec 9123 813 9125
+ 142 127
+ 9127 51
= 353 9128
+ 353 142
+ 9130 51
= 13 9131
imp 7607 6714
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9051 6443
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
+ 7621 998
= 184 9143
imp 9144 89
all 9145
imp 9146 89
imp 9147 573
all 9148
all 9149
s 8971
* 9151 5
s 9152
= 374 9153
imp 9154 89
all 9155
imp 9156 89
* 1 9153
+ 9158 127
= 17 9159
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 9157 9164
imp 9165 89
imp 9166 89
imp 9150 9167
imp 9168 89
imp 9169 89
imp 534 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 4395 1913
imp 2920 4413
all 9180
all 9181
imp 9182 2940
imp 9183 89
imp 9184 89
imp 534 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9193 1442
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 4445
imp 9199 89
imp 9200 89
imp 2960 9201
imp 9202 89
imp 9203 89
imp 9179 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 4390 9209
imp 4458 1311
imp 9211 89
imp 9210 9212
imp 9213 89
imp 9214 89
imp 9178 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 7656 4463
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 9225 396
imp 9220 9226
+ 8736 1713
= 184 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 573
all 9233
all 9234
s 9015
* 9236 5
s 9237
= 374 9238
imp 9239 89
all 9240
imp 9241 89
* 1 9238
+ 9243 127
= 17 9244
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 9242 9249
imp 9250 89
imp 9251 89
imp 9235 9252
imp 9253 89
imp 9254 89
imp 534 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 5091
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 8771 5133
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 119
imp 9268 9274
all 9275
= 374 965
imp 9277 89
all 9278
imp 9279 89
* 4397 4302
+ 9281 965
= 184 9282
imp 9283 89
all 9284
imp 9285 89
imp 9286 573
all 9287
all 9288
+ 7621 813
s 9290
* 9291 5
s 9292
= 374 9293
imp 9294 89
all 9295
imp 9296 89
* 1 9293
+ 9298 127
= 17 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9297 9304
imp 9305 89
imp 9306 89
imp 9289 9307
imp 9308 89
imp 9309 89
imp 534 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 5251
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
= 184 9281
imp 9324 89
all 9325
imp 9326 89
imp 9327 573
all 9328
all 9329
s 7621
* 9331 5
s 9332
= 374 9333
imp 9334 89
all 9335
imp 9336 89
* 1 9333
+ 9338 127
= 17 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9337 9344
imp 9345 89
imp 9346 89
imp 9330 9347
imp 9348 89
imp 9349 89
imp 534 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 5293
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 119
imp 9323 9364
all 9365
all 9366
imp 4960 9367
* 5025 998
+ 9369 965
= 184 9370
imp 9371 89
all 9372
imp 9373 89
imp 9374 573
all 9375
all 9376
* 4302 820
+ 9378 813
s 9379
* 9380 5
s 9381
= 374 9382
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
imp 9377 9396
imp 9397 89
imp 9398 89
imp 534 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
= 59 4212
imp 9408 89
all 9409
imp 9410 89
= 1 4089
imp 1299 9412
imp 9411 9413
all 9414
imp 9415 89
imp 5224 9416
imp 9417 89
+ 4212 1
= 9419 51
imp 9420 89
all 9421
imp 9422 89
imp 9423 1311
v n19
* 5 9425
s 9426
+ 9427 1
= 9428 559
imp 9429 89
all 9430
imp 9431 89
+ 564 9426
= 142 9433
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 9432 9438
imp 9439 89
imp 553 9440
imp 1755 9441
all 9442
all 9443
imp 9444 1775
imp 9445 89
imp 9446 89
imp 534 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9455 1442
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
= 519 4212
imp 9461 89
all 9462
imp 9463 89
* 4212 1
= 9465 5
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 1448 9470
imp 9464 9471
imp 9472 89
imp 9460 9473
imp 9474 89
imp 9475 89
imp 2201 9476
imp 9477 89
imp 9478 89
imp 9424 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9418 9484
imp 9418 89
imp 9486 295
imp 9487 89
imp 9485 9488
imp 9489 89
imp 9490 89
imp 9407 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
= 184 9369
imp 9497 89
all 9498
imp 9499 89
imp 9500 573
all 9501
all 9502
s 9378
* 9504 5
s 9505
= 374 9506
imp 9507 89
all 9508
imp 9509 89
* 1 9506
+ 9511 127
= 17 9512
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 9510 9517
imp 9518 89
imp 9519 89
imp 9503 9520
imp 9521 89
imp 9522 89
imp 534 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 9423 295
imp 1388 9441
all 9533
all 9534
imp 9535 1407
imp 9536 89
imp 9537 89
imp 534 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9546 1442
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 9473
imp 9552 89
imp 9553 89
imp 1426 9554
imp 9555 89
imp 9556 89
imp 9532 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9418 9562
imp 9486 320
imp 9564 89
imp 9563 9565
imp 9566 89
imp 9567 89
imp 9531 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 119
imp 9496 9574
all 9575
all 9576
imp 5154 9577
all 9578
spec 3291 820 3959
spec 9579 813 9580
spec 9368 17 9581
refl 820
law 9583
subst 4199 820 183 3959 9584
spec 107 183 3959
subst 5489 183 820 9585 9586
mp 9280 9582 9587
spec 9276 5 9588
spec 9227 142 9589
mp 9142 9590 3959
mp 9137 9591 3959
subst 321 5 142 9592 4001
= 1807 9131
+ 127 51
imp 7449 1913
imp 4807 7452
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9601 7862
imp 9602 89
imp 9603 89
imp 9596 9604
imp 9605 89
imp 9606 89
imp 4793 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9094 295
imp 4332 9097
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9103 4347
imp 4341 9619
imp 9620 89
imp 9618 9621
imp 9622 89
imp 9623 89
imp 9613 9624
imp 9625 89
imp 9626 89
imp 4301 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 8004 3523
imp 9632 9633
= 3533 0
imp 9635 295
= 64 8534
imp 9637 89
imp 4427 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 9635 89
imp 9644 4442
imp 4436 9645
imp 9646 89
imp 9643 9647
imp 9648 89
imp 9649 89
imp 9636 9650
imp 9651 89
imp 9652 89
imp 4396 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 8170 3523
imp 9658 9659
all 9660
* 1915 127
= 9662 0
imp 9663 295
* 2616 142
= 64 9665
imp 9666 89
imp 5111 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9663 89
imp 9673 5070
imp 5064 9674
imp 9675 89
imp 9672 9676
imp 9677 89
imp 9678 89
imp 9664 9679
imp 9680 89
imp 9681 89
imp 5097 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 8880 1344
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 1354 5070
imp 5064 9693
imp 9694 89
imp 9692 9695
imp 9696 89
imp 9697 89
imp 1312 9698
imp 9699 89
imp 9700 89
imp 8866 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 3523
imp 9687 9707
all 9708
all 9709
imp 207 9710
imp 4251 9711
spec 3530 820 3959
spec 9712 1048 9713
mp 4128 3959 3959
intro 9715
intro 9716
mp 4204 3959 9717
intro 9718
dne 9719
mp 4128 9714 9720
= 0 1048
= 246 1759
imp 9723 89
all 9724
imp 9725 89
imp 250 3971
spec 204 0 3959
spec 9727 1048 9728
spec 256 813 3959
mp 9726 9729 9730
= 1 1759
refl 1048
law 9733
subst 9732 1048 0 3959 9734
mp 9722 9731 9735
intro 9736
mp 7427 9721 9737
spec 9661 1 9738
spec 9634 127 9739
mp 9089 3959 3959
intro 9741
intro 9742
mp 9090 3959 9743
intro 9744
dne 9745
mp 4205 9746 3959
mp 9088 9740 9747
imp 4205 9612
imp 9749 4826
mp 9749 3959 3959
intro 9751
intro 9752
mp 9750 3959 9753
intro 9754
dne 9755
mp 4205 9756 3959
mp 9612 9748 9757
subst 3661 1 9595 9758 5894
+ 142 51
+ 353 9760
= 9761 1
+ 127 142
+ 51 9763
= 1 9131
= 9131 1
+ 9763 51
+ 142 353
+ 9768 51
= 9769 1
+ 51 142
+ 127 9771
+ 142 246
+ 51 143
= 9773 9774
+ 353 8
= 9776 8429
all 9777
spec 34 127 3959
spec 9778 51 9779
spec 9775 142 9780
+ 127 9760
+ 142 8352
= 9783 143
= 1807 6454
spec 15 142 3959
spec 9785 51 9786
refl 9782
law 9788
subst 9784 9760 9771 9787 9789
+ 9768 1
+ 142 1807
= 9791 9792
+ 780 1
= 9794 9776
all 9795
spec 23 127 3959
spec 9796 142 9797
spec 9793 51 9798
subst 9770 9782 9772 9790 9799
subst 9770 9772 9764 9781 9800
= 9131 3522
spec 9785 127 9786
refl 9128
law 9804
subst 9802 9127 9763 9803 9805
subst 9766 9767 9764 9801 9806
subst 9765 9128 9764 9807 9805
+ 51 127
+ 142 9809
+ 353 9771
= 9811 1
+ 51 9127
+ 51 9130
= 9814 246
refl 9813
law 9816
subst 9815 9127 9763 9803 9817
+ 353 246
+ 51 1807
= 9819 9820
+ 813 8
+ 5 1907
= 9822 9823
all 9824
spec 34 142 3959
spec 9825 51 9826
spec 9821 127 9827
subst 9812 9813 9764 9818 9828
= 9761 1807
+ 1 142
= 143 9831
spec 15 127 3959
spec 9832 51 9833
+ 142 9595
refl 9835
law 9836
subst 9830 9595 9809 9834 9837
subst 9762 9810 9764 9829 9838
subst 9762 9764 9128 9808 9839
subst 9594 9595 1 9759 9840
subst 9132 142 5 9593 9841
+ 3167 127
s 9843
= 9844 0
imp 9845 320
+ 3668 142
s 9847
= 64 9848
imp 9849 89
imp 7854 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9845 89
imp 9856 4257
imp 4251 9857
imp 9858 89
imp 9855 9859
imp 9860 89
imp 9861 89
imp 9846 9862
imp 9863 89
imp 9864 89
imp 7840 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 4205 9870
imp 9871 7876
imp 9872 89
= 184 9236
imp 9874 89
all 9875
imp 9876 89
imp 9877 573
all 9878
all 9879
s 9024
* 9881 5
s 9882
= 374 9883
imp 9884 89
all 9885
imp 9886 89
* 1 9883
+ 9888 127
= 17 9889
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 9887 9894
imp 9895 89
imp 9896 89
imp 9880 9897
imp 9898 89
imp 9899 89
imp 534 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9908 8600
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
s 9143
= 184 9914
imp 9915 89
all 9916
imp 9917 89
imp 9918 573
all 9919
all 9920
s 9151
* 9922 5
s 9923
= 374 9924
imp 9925 89
all 9926
imp 9927 89
* 1 9924
+ 9929 127
= 17 9930
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
imp 9928 9935
imp 9936 89
imp 9937 89
imp 9921 9938
imp 9939 89
imp 9940 89
imp 534 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9949 8684
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
= 9848 0
imp 9955 320
= 64 8980
imp 9957 89
imp 7982 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9955 89
imp 9964 4347
imp 4341 9965
imp 9966 89
imp 9963 9967
imp 9968 89
imp 9969 89
imp 9956 9970
imp 9971 89
imp 9972 89
imp 7966 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 4295 9978
imp 9979 8007
imp 9980 89
= 813 25
imp 9981 9982
imp 9954 9983
imp 9220 9984
imp 5023 2607
imp 4164 5041
all 9987
all 9988
imp 9989 4183
imp 9990 89
imp 9991 89
imp 534 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 1442
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 5073
imp 10006 89
imp 10007 89
imp 4836 10008
imp 10009 89
imp 10010 89
imp 9986 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 5018 10016
imp 5086 1913
imp 10018 89
imp 10017 10019
imp 10020 89
imp 10021 89
imp 9263 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
s 9228
= 184 10028
imp 10029 89
all 10030
imp 10031 89
imp 10032 573
all 10033
all 10034
s 9236
* 10036 5
s 10037
= 374 10038
imp 10039 89
all 10040
imp 10041 89
* 1 10038
+ 10043 127
= 17 10044
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
imp 10042 10049
imp 10050 89
imp 10051 89
imp 10035 10052
imp 10053 89
imp 10054 89
imp 534 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10063 5091
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
= 8980 0
imp 10069 320
= 64 9024
imp 10071 89
imp 8148 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10069 89
imp 10078 4442
imp 4436 10079
imp 10080 89
imp 10077 10081
imp 10082 89
imp 10083 89
imp 10070 10084
imp 10085 89
imp 10086 89
imp 8132 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 4390 10092
imp 10093 8173
imp 10094 89
imp 10095 8010
imp 10068 10096
imp 10027 10097
all 10098
+ 9281 1915
= 184 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 573
all 10105
all 10106
* 9914 5
s 10108
= 374 10109
imp 10110 89
all 10111
imp 10112 89
* 1 10109
+ 10114 127
= 17 10115
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 10113 10120
imp 10121 89
imp 10122 89
imp 10107 10123
imp 10124 89
imp 10125 89
imp 534 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 8855
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
s 10100
= 184 10140
imp 10141 89
all 10142
imp 10143 89
imp 10144 573
all 10145
all 10146
s 9914
* 10148 5
s 10149
= 374 10150
imp 10151 89
all 10152
imp 10153 89
* 1 10150
+ 10155 127
= 17 10156
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 10154 10161
imp 10162 89
imp 10163 89
imp 10147 10164
imp 10165 89
imp 10166 89
imp 534 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 10175 5251
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
= 9024 0
imp 10181 320
= 64 9151
imp 10183 89
imp 8880 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10181 89
imp 10190 5070
imp 5064 10191
imp 10192 89
imp 10189 10193
imp 10194 89
imp 10195 89
imp 10182 10196
imp 10197 89
imp 10198 89
imp 8866 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 5018 10204
imp 10205 8902
imp 10206 89
imp 10207 3098
imp 10180 10208
imp 10139 10209
all 10210
all 10211
* 5025 4397
+ 10213 2616
= 184 10214
imp 10215 89
all 10216
imp 10217 89
imp 10218 573
all 10219
all 10220
* 10028 5
s 10222
= 374 10223
imp 10224 89
all 10225
imp 10226 89
* 1 10223
+ 10228 127
= 17 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 10227 10234
imp 10235 89
imp 10236 89
imp 10221 10237
imp 10238 89
imp 10239 89
imp 534 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 3000
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
s 10214
= 184 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 573
all 10259
all 10260
s 10028
* 10262 5
s 10263
= 374 10264
imp 10265 89
all 10266
imp 10267 89
* 1 10264
+ 10269 127
= 17 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 10268 10275
imp 10276 89
imp 10277 89
imp 10261 10278
imp 10279 89
imp 10280 89
imp 534 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10289 3063
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
= 9151 0
imp 10295 320
= 64 9236
imp 10297 89
imp 1743 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10295 89
imp 10304 1751
imp 1712 10305
imp 10306 89
imp 10303 10307
imp 10308 89
imp 10309 89
imp 10296 10310
imp 10311 89
imp 10312 89
imp 2041 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 2199 10318
imp 10319 3095
imp 10320 89
imp 10321 3098
imp 10294 10322
imp 10253 10323
all 10324
all 10325
all 10326
+ 3676 17
spec 3105 10328 3959
spec 10327 820 10329
spec 10212 5 10330
spec 10099 353 10331
spec 9985 1 10332
mp 9142 10333 3959
imp 1047 8684
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
s 10328
= 1 9844
* 1 820
+ 10342 127
s 10343
* 1 1759
= 10344 10345
* 258 820
+ 10347 127
s 10348
= 10349 1
* 17 813
+ 10351 813
+ 17 10352
+ 51 10353
* 183 1048
* 258 1759
= 1 10356
= 10356 1
* 4006 5706
+ 51 820
* 9809 10360
= 10361 1
+ 17 10351
+ 5706 10363
* 127 820
+ 127 10365
+ 10360 10366
= 10367 1
+ 813 10363
+ 51 10369
+ 820 10366
+ 51 10371
= 10372 246
= 10371 1
+ 813 10351
+ 17 10375
+ 820 10365
+ 127 10377
= 10378 128
= 2609 7702
spec 15 813 3959
spec 10380 10351 10381
refl 10376
law 10383
subst 10379 10375 10352 10382 10384
+ 820 128
+ 127 2609
= 10386 10387
+ 965 8
+ 5 4033
= 10389 10390
all 10391
spec 34 813 3959
spec 10392 17 10393
spec 10388 10351 10394
subst 10374 10376 10353 10385 10395
refl 10370
law 10397
subst 10373 10369 10353 10396 10398
+ 10360 1
+ 51 2609
= 10400 10401
+ 3998 1
= 10403 8318
all 10404
spec 23 51 3959
spec 10405 813 10406
spec 10402 10363 10407
subst 10368 10370 10354 10399 10408
* 51 5706
* 17 5706
+ 10410 10411
* 51 10360
* 127 10360
+ 10413 10414
= 10415 1
+ 5706 10411
+ 10360 10414
= 10418 10400
= 10414 1
* 17 51
+ 10421 10351
* 127 51
+ 10423 10365
+ 1 10365
= 10424 10425
spec 53 17 3959
refl 10422
law 10428
subst 10426 10421 17 10427 10429
* 127 246
+ 10423 302
= 10431 10432
* 142 8
+ 389 1269
= 10434 10435
all 10436
spec 74 17 3959
spec 10437 51 10438
spec 10433 813 10439
subst 10420 10422 10363 10430 10440
refl 10417
law 10442
subst 10419 10411 10363 10441 10443
+ 1 10414
= 10415 10445
= 10413 1
* 51 51
* 51 813
+ 10448 10449
* 51 820
+ 10448 10451
= 10452 1
+ 51 10449
+ 51 10451
= 10455 246
spec 56 813 3959
refl 10454
law 10458
subst 10456 10449 813 10457 10459
+ 1 10451
= 10452 10461
spec 56 51 3959
refl 10450
law 10464
subst 10462 10448 51 10463 10465
subst 10453 10454 5706 10460 10466
* 51 246
+ 10448 55
= 10468 10469
* 51 8
+ 520 55
= 10471 10472
all 10473
spec 74 51 3959
spec 10474 51 10475
spec 10470 813 10476
subst 10447 10450 5706 10467 10477
refl 10412
law 10479
subst 10446 10410 5706 10478 10480
subst 10416 10417 10364 10444 10481
* 9809 1
+ 55 302
= 10483 10484
spec 5773 17 5774
spec 10485 5706 10486
subst 10362 10412 10364 10482 10487
subst 10362 10364 10354 10409 10488
* 4006 1048
* 9809 1759
= 10491 10483
= 1759 1
spec 10380 51 10381
+ 820 51
= 1 10495
= 10495 1
+ 820 0
s 10498
= 10499 208
add0 813
law 10501
refl 8362
law 10503
subst 10500 8361 813 10502 10504
addS 813 0
law 10506
subst 10497 8362 1048 10505 10507
refl 8356
law 10509
subst 10496 8356 1048 10508 10510
subst 10493 8356 5706 10494 10511
refl 10490
law 10513
subst 10492 1048 5706 10512 10514
= 10356 10345
= 258 1
= 128 3450
spec 15 17 3959
spec 10518 51 10519
= 1 9595
= 9595 1
+ 127 0
s 10523
= 10524 208
add0 17
law 10526
refl 5539
law 10528
subst 10525 5538 17 10527 10529
addS 17 0
law 10531
subst 10522 5539 183 10530 10532
refl 5533
law 10534
subst 10521 5533 183 10533 10535
subst 10517 5533 4006 10520 10536
refl 10355
law 10538
subst 10516 183 4006 10537 10539
subst 10358 10490 10359 10515 10540
subst 10358 10359 10354 10489 10541
subst 10357 10355 10354 10542 10539
+ 10353 51
+ 10365 820
+ 127 10545
+ 10546 51
= 10547 1
+ 51 10352
+ 17 10549
+ 127 246
+ 51 128
= 10551 10552
+ 142 8
+ 5 143
= 10554 10555
all 10556
spec 34 17 3959
spec 10557 51 10558
spec 10553 10352 10559
+ 10352 51
+ 17 10561
+ 10545 51
+ 127 10563
= 10564 128
= 10563 1
+ 10351 5706
+ 10365 246
+ 10365 1
+ 51 10569
= 10568 10570
* 142 965
+ 10572 8
+ 10572 1
+ 5 10574
= 10573 10575
all 10576
spec 34 10351 3959
spec 10577 51 10578
spec 10571 813 10579
+ 10351 8356
+ 10365 10495
= 10582 10569
refl 10581
law 10584
subst 10583 8356 5706 10494 10585
+ 10545 1
+ 10365 2609
= 10587 10588
+ 10572 5
+ 10590 1
= 10591 10573
all 10592
spec 23 10351 3959
spec 10593 813 10594
spec 10589 51 10595
subst 10566 10581 10567 10586 10596
subst 10566 10567 10549 10580 10597
refl 10562
law 10599
subst 10565 10561 10549 10598 10600
+ 10546 1
+ 127 10587
= 10602 10603
+ 5430 1
= 10605 10554
all 10606
spec 23 17 3959
spec 10607 10352 10608
spec 10604 51 10609
subst 10548 10562 10550 10601 10610
subst 10548 10550 10354 10560 10611
s 10353
= 1 10547
+ 10353 0
s 10615
+ 10546 0
s 10617
= 10618 208
add0 10353
law 10620
refl 10616
law 10622
subst 10619 10615 10353 10621 10623
addS 10353 0
law 10625
subst 10548 10616 10613 10624 10626
refl 10544
law 10628
subst 10614 10544 10613 10627 10629
= 10349 208
+ 814 17
= 10348 1
+ 10352 17
+ 10545 127
= 10635 1
+ 10351 7712
+ 10365 128
+ 127 10569
= 10638 10639
spec 10577 17 10578
spec 10640 813 10641
+ 813 17
+ 10351 10643
+ 820 127
+ 10365 10645
= 10646 10569
spec 10380 17 10381
refl 10644
law 10649
subst 10647 10643 7712 10648 10650
spec 10589 17 10595
subst 10636 10644 10637 10651 10652
subst 10636 10637 10353 10642 10653
= 10348 3450
= 10347 1
* 4006 813
* 9809 820
= 10658 1
+ 10449 10351
+ 10451 10365
= 10661 10425
refl 10660
law 10663
subst 10662 10449 813 10457 10664
spec 10485 813 10486
subst 10659 10660 10375 10665 10666
subst 10659 10375 10352 10382 10667
= 10347 10342
refl 814
law 10670
subst 10669 183 4006 10537 10671
subst 10656 10657 10352 10668 10672
refl 10632
law 10674
subst 10655 814 10352 10673 10675
subst 10633 10634 10353 10654 10676
s 10632
refl 10678
law 10679
subst 10631 10632 10353 10677 10680
subst 10350 10613 10544 10630 10681
subst 10350 10544 10354 10612 10682
subst 10350 10354 10355 10543 10683
subst 10346 183 820 9585 10684
refl 10340
law 10686
subst 10341 10340 7142 10685 10687
subst 10339 7142 10340 10688 3959
mp 9913 10334 10689
subst 4367 7142 10340 10688 3959
mp 9873 10690 10691
subst 3997 8 9128 9842 10692
mp 9129 3959 10693
intro 10694
gen 10695
mp 9093 9126 10696
intro 10697
dne 10698
mp 9064 3959 10699
intro 10700
gen 10701
mp 9014 9062 10702
intro 10703
dne 10704
mp 8970 3959 10705
intro 10706
gen 10707
mp 8953 8968 10708
intro 10709
dne 10710
intro 10711
intro 10712
intro 10713
gen 10714
gen 10715
gen 10716
intro 10717
gen 10718
gen 10719
mp 3656 8950 10720
intro 10721
imp 3466 1328
all 10723
all 10724
= 4480 3471
imp 10726 89
all 10727
imp 10728 89
+ 3476 813
= 17 10730
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 10729 10735
imp 10736 89
imp 10737 89
imp 10725 10738
imp 10739 89
imp 10740 89
imp 534 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 3466 1226
all 10750
all 10751
+ 1759 1
= 10753 3471
imp 10754 89
all 10755
imp 10756 89
+ 3476 820
= 17 10758
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
imp 10757 10763
imp 10764 89
imp 10765 89
imp 10752 10766
imp 10767 89
imp 10768 89
imp 534 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 1945 2790
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 2759 2002
imp 1956 10783
imp 10784 89
imp 10782 10785
imp 10786 89
imp 10787 89
imp 2788 10788
imp 10789 89
imp 10790 89
imp 1912 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
= 17 3522
imp 2268 10797
imp 10796 10798
imp 10777 10799
imp 3466 1729
all 10801
all 10802
+ 2924 1
= 10804 3471
imp 10805 89
all 10806
imp 10807 89
+ 3476 965
= 17 10809
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
imp 10808 10814
imp 10815 89
imp 10816 89
imp 10803 10817
imp 10818 89
imp 10819 89
imp 534 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
= 2751 0
imp 10829 295
= 64 3676
imp 10831 89
imp 2685 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 10829 89
imp 10838 2695
imp 2595 10839
imp 10840 89
imp 10837 10841
imp 10842 89
imp 10843 89
imp 10830 10844
imp 10845 89
imp 10846 89
imp 2671 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 3449 3523
imp 10852 10853
imp 10828 10854
all 10855
imp 3466 1931
all 10857
all 10858
= 3383 3471
imp 10860 89
all 10861
imp 10862 89
+ 3476 353
= 17 10864
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10863 10869
imp 10870 89
imp 10871 89
imp 10859 10872
imp 10873 89
imp 10874 89
imp 534 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
* 127 813
= 10884 0
imp 10885 295
* 142 820
= 64 10887
imp 10888 89
imp 4580 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10885 89
imp 10895 4134
imp 4128 10896
imp 10897 89
imp 10894 10898
imp 10899 89
imp 10900 89
imp 10886 10901
imp 10902 89
imp 10903 89
imp 4566 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
= 64 820
imp 10910 89
imp 7419 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 4936 89
imp 10917 4134
imp 4128 10918
imp 10919 89
imp 10916 10920
imp 10921 89
imp 10922 89
imp 4937 10923
imp 10924 89
imp 10925 89
imp 7403 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 3523
imp 10909 10932
imp 10883 10933
all 10934
all 10935
imp 2674 3396
imp 10937 89
imp 10938 89
imp 534 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
= 10365 0
imp 10948 295
= 64 10572
imp 10950 89
imp 4242 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 10948 89
imp 10957 4257
imp 4251 10958
imp 10959 89
imp 10956 10960
imp 10961 89
imp 10962 89
imp 10949 10963
imp 10964 89
imp 10965 89
imp 4211 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 4951 320
= 64 965
imp 10973 89
imp 7854 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 4951 89
imp 10980 4257
imp 4251 10981
imp 10982 89
imp 10979 10983
imp 10984 89
imp 10985 89
imp 10972 10986
imp 10987 89
imp 10988 89
imp 7840 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
imp 10994 3451
imp 10971 10995
imp 10947 10996
all 10997
all 10998
all 10999
imp 1354 11000
imp 1712 11001
imp 4569 3396
imp 11003 89
imp 11004 89
imp 534 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 4332 3412
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 3418 4347
imp 4341 11019
imp 11020 89
imp 11018 11021
imp 11022 89
imp 11023 89
imp 3409 11024
imp 11025 89
imp 11026 89
imp 4301 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 7982 2812
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 2608 4347
imp 4341 11038
imp 11039 89
imp 11037 11040
imp 11041 89
imp 11042 89
imp 3433 11043
imp 11044 89
imp 11045 89
imp 7966 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11051 3451
imp 11032 11052
imp 11013 11053
all 11054
all 11055
all 11056
imp 1448 11057
imp 1956 11058
all 11059
spec 3461 127 3959
spec 11060 17 11061
spec 11002 51 11062
mp 1267 11063 3959
mp 1268 11064 3959
spec 10936 127 11065
spec 10856 5 11066
spec 10800 1 11067
spec 3496 127 3959
mp 10749 11068 11069
mp 3521 11070 3959
mp 2057 11071 3959
intro 11072
intro 11073
gen 11074
gen 11075
intro 11076
intro 11077
gen 11078
gen 11079
mp 3531 10722 11080
intro 11081
imp 3466 1509
all 11083
all 11084
imp 11085 3485
imp 11086 89
imp 11087 89
imp 534 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
spec 56 1 3959
* 127 142
s 11098
+ 11099 1
= 11100 3471
imp 11101 89
all 11102
imp 11103 89
+ 3476 11098
= 17 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 11104 11110
imp 11111 89
imp 11112 89
imp 11085 11113
imp 11114 89
imp 11115 89
imp 534 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 1536 11124
spec 1200 1 3959
spec 1199 0 11126
spec 11125 51 11127
spec 1123 1 3959
mp 1123 11128 11129
subst 11096 55 1 11097 11130
gen 11131
mp 3497 11082 11132
intro 11133
+ 5 142
= 17 11135
= 3410 0
imp 11137 1311
* 353 820
= 64 11139
imp 11140 89
imp 5863 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11137 89
imp 11147 4134
imp 4128 11148
imp 11149 89
imp 11146 11150
imp 11151 89
imp 11152 89
imp 11138 11153
imp 11154 89
imp 11155 89
imp 5849 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
= 11139 0
imp 11162 320
* 813 965
= 64 11164
imp 11165 89
imp 7854 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11162 89
imp 11172 4257
imp 4251 11173
imp 11174 89
imp 11171 11175
imp 11176 89
imp 11177 89
imp 11163 11178
imp 11179 89
imp 11180 89
imp 7840 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
+ 17 353
= 1 11187
imp 11186 11188
= 11135 0
imp 2613 11190
imp 3408 11190
+ 820 1713
= 184 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 2632
all 11198
all 11199
+ 353 965
s 11201
* 11202 5
s 11203
= 374 11204
imp 11205 89
all 11206
imp 11207 89
* 1 11204
+ 11209 127
= 17 11210
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
imp 11208 11215
imp 11216 89
imp 11217 89
imp 11200 11218
imp 11219 89
imp 11220 89
imp 534 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 3412
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 3421
imp 11235 89
imp 11236 89
imp 11192 11237
imp 11238 89
imp 11239 89
imp 11191 11240
imp 11241 89
= 11187 0
imp 4087 11243
imp 11137 11243
+ 965 1915
= 184 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 4105
all 11251
all 11252
+ 813 998
s 11254
* 11255 5
s 11256
= 374 11257
imp 11258 89
all 11259
imp 11260 89
* 1 11257
+ 11262 127
= 17 11263
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
imp 11261 11268
imp 11269 89
imp 11270 89
imp 11253 11271
imp 11272 89
imp 11273 89
imp 534 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11282 11141
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 11287 11150
imp 11288 89
imp 11289 89
imp 11245 11290
imp 11291 89
imp 11292 89
imp 11244 11293
imp 11294 89
= 11164 0
imp 11296 320
* 820 998
= 64 11298
imp 11299 89
imp 7982 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 11296 89
imp 11306 4347
imp 4341 11307
imp 11308 89
imp 11305 11309
imp 11310 89
imp 11311 89
imp 11297 11312
imp 11313 89
imp 11314 89
imp 7966 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
+ 127 813
= 1 11321
imp 11320 11322
all 11323
imp 11295 11324
= 11298 0
imp 11326 320
* 965 1713
= 64 11328
imp 11329 89
imp 8148 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11326 89
imp 11336 4442
imp 4436 11337
imp 11338 89
imp 11335 11339
imp 11340 89
imp 11341 89
imp 11327 11342
imp 11343 89
imp 11344 89
imp 8132 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 11350 321
all 11351
imp 11183 11352
all 11353
imp 7982 1258
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 1268 4347
imp 4341 11360
imp 11361 89
imp 11359 11362
imp 11363 89
imp 11364 89
imp 408 11365
imp 11366 89
imp 11367 89
imp 7966 11368
imp 11369 89
imp 8880 1992
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 1957 5070
imp 5064 11376
imp 11377 89
imp 11375 11378
imp 11379 89
imp 11380 89
imp 1976 11381
imp 11382 89
imp 11383 89
imp 8866 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11389 321
all 11390
imp 11370 11391
all 11392
all 11393
spec 2274 813 3959
spec 11394 1171 11395
spec 11354 11135 11396
spec 11325 1 11397
imp 1934 4493
imp 11399 89
imp 11400 89
imp 534 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 4936 295
= 1828 820
imp 11411 89
imp 4580 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
= 4129 17
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
imp 10917 11422
imp 4128 11423
imp 11424 89
imp 11417 11425
imp 11426 89
imp 11427 89
imp 11410 11428
imp 11429 89
imp 11430 89
imp 4566 11431
imp 11432 89
= 5329 0
imp 11434 11243
= 1828 1138
imp 11436 89
imp 11282 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
imp 11434 89
imp 11443 11422
imp 4128 11444
imp 11445 89
imp 11442 11446
imp 11447 89
imp 11448 89
imp 11435 11449
imp 11450 89
imp 11451 89
imp 11244 11452
imp 11453 89
imp 3584 11454
imp 11433 11455
imp 10917 11456
imp 4128 11457
imp 4951 1311
= 1564 965
imp 11460 89
imp 7503 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
= 4252 127
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
imp 10980 11471
imp 4251 11472
imp 11473 89
imp 11466 11474
imp 11475 89
imp 11476 89
imp 11459 11477
imp 11478 89
imp 11479 89
imp 7489 11480
imp 11481 89
imp 958 4105
all 11483
all 11484
imp 11485 1036
imp 11486 89
imp 11487 89
imp 534 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 4210 3312
= 10342 0
imp 11498 3312
imp 3321 4228
all 11500
all 11501
imp 11502 3342
imp 11503 89
imp 11504 89
imp 534 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
= 1564 1313
imp 11514 89
imp 11513 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11498 89
imp 11521 11471
imp 4251 11522
imp 11523 89
imp 11520 11524
imp 11525 89
imp 11526 89
imp 11499 11527
imp 11528 89
imp 11529 89
imp 11497 11530
imp 11531 89
imp 11496 11532
imp 11482 11533
imp 10980 11534
imp 4251 11535
all 11536
imp 5145 89
imp 5145 1913
= 1564 998
imp 11540 89
imp 7771 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
= 4342 127
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
imp 11538 11551
imp 4341 11552
imp 11553 89
imp 11546 11554
imp 11555 89
imp 11556 89
imp 11539 11557
imp 11558 89
imp 11559 89
imp 7757 11560
imp 11561 89
imp 958 4228
all 11563
all 11564
imp 11565 1036
imp 11566 89
imp 11567 89
imp 534 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
= 5430 0
imp 4300 11577
* 1 965
= 11579 0
imp 11580 11577
+ 1713 820
= 184 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 4318
all 11587
all 11588
+ 965 353
s 11590
* 11591 5
s 11592
= 374 11593
imp 11594 89
all 11595
imp 11596 89
* 1 11593
+ 11598 127
= 17 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 11597 11604
imp 11605 89
imp 11606 89
imp 11589 11607
imp 11608 89
imp 11609 89
imp 534 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
= 1564 1211
imp 11619 89
imp 11618 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11580 89
imp 11626 11551
imp 4341 11627
imp 11628 89
imp 11625 11629
imp 11630 89
imp 11631 89
imp 11581 11632
imp 11633 89
imp 11634 89
imp 11578 11635
imp 11636 89
imp 11576 11637
imp 11562 11638
imp 11538 11639
imp 4341 11640
all 11641
all 11642
= 998 0
imp 11644 89
imp 11644 1311
= 1564 1713
imp 11647 89
imp 4900 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
= 4437 127
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 11645 11658
imp 4436 11659
imp 11660 89
imp 11653 11661
imp 11662 89
imp 11663 89
imp 11646 11664
imp 11665 89
imp 11666 89
imp 4886 11667
imp 11668 89
imp 958 4318
all 11670
all 11671
imp 11672 1036
imp 11673 89
imp 11674 89
imp 534 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 4395 3312
* 1 998
= 11685 0
imp 11686 3312
imp 3321 4413
all 11688
all 11689
imp 11690 3342
imp 11691 89
imp 11692 89
imp 534 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
= 1564 1714
imp 11702 89
imp 11701 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11686 89
imp 11709 11658
imp 4436 11710
imp 11711 89
imp 11708 11712
imp 11713 89
imp 11714 89
imp 11687 11715
imp 11716 89
imp 11717 89
imp 11684 11718
imp 11719 89
imp 11683 11720
imp 11669 11721
imp 11645 11722
imp 4436 11723
all 11724
all 11725
all 11726
imp 5055 1947
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
= 5065 127
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 1957 11737
imp 5064 11738
imp 11739 89
imp 11732 11740
imp 11741 89
imp 11742 89
imp 1914 11743
imp 11744 89
imp 11745 89
imp 5024 11746
imp 11747 89
imp 958 4413
all 11749
all 11750
imp 11751 1036
imp 11752 89
imp 11753 89
imp 534 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
imp 5023 3312
imp 3321 5041
all 11764
all 11765
imp 11766 3342
imp 11767 89
imp 11768 89
imp 534 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11777 3355
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 3361 11737
imp 5064 11783
imp 11784 89
imp 11782 11785
imp 11786 89
imp 11787 89
imp 3316 11788
imp 11789 89
imp 11790 89
imp 11763 11791
imp 11792 89
imp 11762 11793
imp 11748 11794
imp 1957 11795
imp 5064 11796
all 11797
all 11798
all 11799
all 11800
spec 3381 813 3959
spec 11801 353 11802
spec 11727 5 11803
spec 11643 1 11804
spec 11537 142 11805
spec 11458 127 11806
mp 2595 11807 3959
mp 2608 11808 3959
mp 3446 11809 3959
mp 11409 11810 3959
mp 11242 11398 11811
spec 11189 17 11812
mp 11161 11813 3959
mp 11136 3959 11814
intro 11815
gen 11816
mp 3448 3959 11817
intro 11818
dne 11819
intro 11820
intro 11821
intro 11822
gen 11823
gen 11824
gen 11825
intro 11826
intro 11827
gen 11828
gen 11829
gen 11830
mp 3462 11134 11831
intro 11832
= 148 0
imp 2613 11834
= 1094 0
imp 11836 11834
+ 1713 965
= 184 11838
imp 11839 89
all 11840
imp 11841 89
imp 11842 2632
all 11843
all 11844
s 1620
* 11846 5
s 11847
= 374 11848
imp 11849 89
all 11850
imp 11851 89
* 1 11848
+ 11853 127
= 17 11854
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
imp 11852 11859
imp 11860 89
imp 11861 89
imp 11845 11862
imp 11863 89
imp 11864 89
imp 534 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
= 3314 10351
imp 11874 89
imp 11873 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 11836 89
= 2654 142
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11881 11886
imp 2595 11887
imp 11888 89
imp 11880 11889
imp 11890 89
imp 11891 89
imp 11837 11892
imp 11893 89
imp 11894 89
imp 11835 11895
imp 11896 89
= 519 51
imp 11898 89
all 11899
imp 11900 89
spec 196 51 3959
= 4033 5
imp 11903 89
all 11904
imp 11905 89
imp 11906 3660
imp 4128 11907
imp 123 3660
imp 1297 11909
all 11910
spec 140 518 3959
spec 11911 813 11912
spec 11908 51 11913
mp 2595 11914 3959
mp 2613 11915 3959
mp 11901 11902 11916
intro 11917
dne 11918
intro 11919
mp 11835 3959 11920
= 0 1094
= 246 10351
imp 11923 89
all 11924
imp 11925 89
spec 9727 1094 9728
= 246 163
imp 11928 89
all 11929
imp 11930 89
imp 250 11931
imp 301 11932
spec 595 5 3959
spec 11933 353 11934
imp 1979 1588
imp 11936 89
imp 11937 89
imp 534 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 2685 250
imp 11496 250
all 11948
spec 3296 813 3959
mp 2595 5741 3959
mp 4020 11950 11951
spec 11949 17 11952
spec 11947 5 11953
mp 11946 11954 3959
mp 326 11935 11955
= 0 353
imp 11957 89
= 2 813
imp 11959 89
all 11960
imp 11961 89
spec 3973 353 3974
spec 112 353 3959
mp 11962 11963 11964
subst 206 0 353 3959 4071
mp 2607 3959 11966
intro 11967
mp 11958 11965 11968
mp 4011 11956 11969
mp 11926 11927 11970
= 1 10351
refl 1094
law 11973
subst 11972 1094 0 3959 11974
mp 11922 11971 11975
intro 11976
mp 11836 11977 3959
intro 11978
dne 11979
intro 11980
mp 11837 3959 11981
= 11100 3328
imp 11983 89
all 11984
imp 11985 89
+ 3333 11098
= 17 11987
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
imp 11986 11992
imp 11993 89
imp 11994 89
imp 3324 11995
imp 11996 89
imp 11997 89
imp 534 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
* 64 127
= 12007 1094
imp 12008 89
imp 12006 12009
imp 12010 89
spec 11878 64 3959
s 379
+ 12013 1
= 12014 11848
imp 12015 89
all 12016
imp 12017 89
+ 11853 379
= 17 12019
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
imp 12018 12024
imp 12025 89
imp 12026 89
imp 11845 12027
imp 12028 89
imp 12029 89
imp 534 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
imp 2685 12038
+ 1915 813
= 184 12040
imp 12041 89
all 12042
imp 12043 89
imp 12044 4105
all 12045
all 12046
+ 998 142
s 12048
* 12049 5
s 12050
= 1630 12051
imp 12052 89
all 12053
imp 12054 89
* 1 12051
+ 12056 1628
= 17 12057
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
imp 12055 12062
imp 12063 89
imp 12064 89
imp 12047 12065
imp 12066 89
imp 12067 89
imp 534 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 11496 12076
all 12077
+ 2616 813
= 184 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 4228
all 12084
all 12085
+ 1713 142
s 12087
* 12088 5
s 12089
= 1630 12090
imp 12091 89
all 12092
imp 12093 89
* 1 12090
+ 12095 1628
= 17 12096
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 12094 12101
imp 12102 89
imp 12103 89
imp 12086 12104
imp 12105 89
imp 12106 89
imp 534 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 11576 12115
all 12116
all 12117
imp 3584 12118
imp 1624 4318
all 12120
all 12121
imp 12122 1648
imp 12123 89
imp 12124 89
imp 534 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
imp 11683 12133
all 12134
all 12135
imp 11496 12136
all 12137
spec 1665 813 3959
spec 12138 142 12139
spec 12119 1 12140
mp 1945 12141 3959
spec 12078 17 12142
spec 12039 5 12143
mp 11946 12144 3959
mp 12006 3959 12145
* 5 17
* 12147 142
= 12148 1
* 5 1564
* 5 142
* 17 12151
= 12152 70
refl 12150
law 12154
subst 12153 1564 353 3959 12155
* 5 127
* 1 12157
= 1 12152
= 12152 1
* 12147 1
* 5 70
= 12161 12162
spec 86 1 3959
spec 85 5 12164
spec 12163 127 12165
* 59 127
* 69 142
= 12168 3314
= 70 1828
spec 66 5 3959
spec 12170 1 12171
refl 12167
law 12173
subst 12169 59 64 12172 12174
= 1 12168
* 163 1
* 127 59
= 12177 12178
all 12179
spec 86 5 3959
spec 12180 1 12181
spec 84 127 12182
subst 12176 12167 12150 12183 12174
subst 12160 12167 12007 12175 12184
subst 12160 12007 12158 12166 12185
subst 12159 12150 12158 12186 12155
subst 12149 12158 12150 12187 12166
subst 12149 12150 1094 12156 12188
mp 12008 12146 12189
intro 12190
mp 12011 12012 12191
intro 12192
mp 11880 3959 12193
imp 2607 1913
= 3314 813
imp 12196 89
imp 3584 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 2608 11886
imp 2595 12203
imp 12204 89
imp 12202 12205
imp 12206 89
imp 12207 89
imp 12195 12208
imp 12209 89
imp 12210 89
imp 3570 12211
imp 12212 89
imp 4087 2607
imp 4936 2607
imp 4164 4105
all 12216
all 12217
imp 12218 4183
imp 12219 89
imp 12220 89
imp 534 12221
imp 12222 89
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12229 10911
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
imp 12234 10920
imp 12235 89
imp 12236 89
imp 12215 12237
imp 12238 89
imp 12239 89
imp 12214 12240
imp 12241 89
imp 12242 10919
imp 10991 10982
all 12244
imp 11370 11361
all 12246
all 12247
spec 1868 813 3959
spec 12248 353 12249
spec 12245 142 12250
spec 12243 127 12251
mp 12213 12252 3959
mp 2595 12253 3959
mp 2608 12254 3959
intro 12255
intro 12256
mp 11888 12194 12257
intro 12258
mp 11891 11982 12259
intro 12260
mp 11894 11921 12261
intro 12262
intro 12263
mp 1946 3959 3959
intro 12265
intro 12266
mp 1948 3959 12267
intro 12268
dne 12269
mp 1946 12264 12270
intro 12271
mp 1945 3959 3959
intro 12273
intro 12274
mp 1948 3959 12275
intro 12276
dne 12277
mp 1945 12272 12278
intro 12279
mp 1949 12280 3959
mp 11897 3959 12281
intro 12282
gen 12283
mp 1951 3959 12284
intro 12285
dne 12286
intro 12287
mp 1965 3959 3959
intro 12289
intro 12290
mp 1967 3959 12291
intro 12292
dne 12293
mp 1965 12288 12294
intro 12295
mp 1952 3959 3959
intro 12297
intro 12298
mp 1967 3959 12299
intro 12300
dne 12301
mp 1952 12296 12302
intro 12303
mp 1968 3959 3959
intro 12305
intro 12306
mp 1970 3959 12307
intro 12308
dne 12309
mp 1968 12304 12310
intro 12311
mp 1914 3959 3959
intro 12313
intro 12314
mp 1970 3959 12315
intro 12316
dne 12317
mp 1914 12312 12318
intro 12319
mp 1971 3959 3959
intro 12321
intro 12322
mp 1973 3959 12323
intro 12324
dne 12325
mp 1971 12320 12326
intro 12327
mp 1912 3959 3959
intro 12329
intro 12330
mp 1973 3959 12331
intro 12332
dne 12333
mp 1912 12328 12334
intro 12335
mp 1974 12336 3959
intro 12337
intro 12338
intro 12339
intro 12340
gen 12341
gen 12342
gen 12343
gen 12344
gen 12345
gen 12346
mp 3382 11833 12347
intro 12348
imp 1563 250
all 12350
imp 3294 12351
all 12352
imp 1536 250
all 12354
ind 3294
imp 538 1153
all 12357
all 12358
imp 12359 1525
imp 12360 89
imp 12361 89
imp 534 12362
imp 12363 89
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
imp 12370 1298
spec 1538 5 3959
spec 12371 1 12372
mp 1536 12373 3959
subst 3661 1 51 12374 5894
spec 107 51 3959
subst 250 51 1 12375 12376
intro 12377
gen 12378
mp 12355 12356 12379
= 184 1759
imp 12381 89
all 12382
imp 12383 89
imp 12384 1328
all 12385
all 12386
s 354
* 12388 5
s 12389
= 374 12390
imp 12391 89
all 12392
imp 12393 89
* 1 12390
+ 12395 127
= 17 12396
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
imp 12394 12401
imp 12402 89
imp 12403 89
imp 12387 12404
imp 12405 89
imp 12406 89
imp 534 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
= 5 3314
imp 12416 89
imp 1440 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 12415 12422
imp 1052 1226
all 12424
all 12425
imp 12426 1552
imp 12427 89
imp 12428 89
imp 534 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
= 5 5321
imp 12438 89
imp 1743 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
imp 12437 12444
all 12445
spec 1574 17 3959
spec 12446 5 12447
spec 12423 1 12448
mp 1563 12449 3959
mp 1565 3959 3959
intro 12451
intro 12452
mp 1567 3959 12453
intro 12454
dne 12455
subst 321 5 1564 12456 4001
spec 595 1 3959
spec 594 127 12458
imp 1440 250
spec 12460 1 3959
mp 1342 3959 3959
intro 12462
intro 12463
mp 1567 3959 12464
intro 12465
dne 12466
mp 1342 12461 12467
mp 250 12459 12468
mp 677 12469 3959
subst 250 1564 5 12457 12470
mp 326 3959 12471
intro 12472
gen 12473
mp 1570 12450 12474
intro 12475
dne 12476
intro 12477
gen 12478
intro 12479
gen 12480
mp 12353 12380 12481
intro 12482
gen 12483
mp 3297 12349 12484
intro 12485
s 6
+ 12487 1
= 12488 127
imp 12489 89
all 12490
imp 12491 89
+ 3158 2924
= 184 12493
imp 12494 89
all 12495
imp 12496 89
imp 12497 573
all 12498
all 12499
+ 3167 1048
s 12501
* 12502 5
s 12503
= 374 12504
imp 12505 89
all 12506
imp 12507 89
* 1 12504
+ 12509 127
= 17 12510
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 12508 12515
imp 12516 89
imp 12517 89
imp 12500 12518
imp 12519 89
imp 12520 89
imp 534 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 12529 3219
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12534 3285
all 12535
all 12536
imp 12492 12537
imp 3289 12538
all 12539
+ 3668 0
= 184 12541
imp 12542 89
all 12543
imp 12544 89
imp 12545 573
all 12546
all 12547
+ 3676 0
s 12549
* 12550 5
s 12551
= 374 12552
imp 12553 89
all 12554
imp 12555 89
* 1 12552
+ 12557 127
= 17 12558
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
imp 12556 12563
imp 12564 89
imp 12565 89
imp 12548 12566
imp 12567 89
imp 12568 89
imp 534 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
all 12575
imp 12576 89
imp 12577 3063
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 3704 3746
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
imp 12587 119
imp 12582 12588
all 12589
all 12590
imp 326 12591
ind 3289
imp 3259 3606
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
imp 3284 396
imp 12598 12599
imp 7371 5885
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 7371 4602
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 119
imp 12605 12611
all 12612
imp 7566 2227
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
imp 7566 2254
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12623 119
imp 12618 12624
all 12625
all 12626
spec 2264 413 3959
spec 12627 127 12628
spec 12613 5 12629
spec 12600 1 12630
imp 1047 3606
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
+ 413 0
+ 379 0
= 12638 1
= 1 379
= 1269 3314
spec 66 127 3959
spec 12641 17 12642
refl 413
law 12644
subst 12640 413 2517 12643 12645
+ 2517 0
add0 2517
law 12648
= 12638 7271
refl 12637
law 12651
subst 12650 413 2517 12643 12652
subst 12639 12647 2517 12649 12653
subst 12639 2517 413 12646 12654
subst 12636 12637 413 12655 3959
mp 3709 12631 12656
mp 12587 12657 3959
intro 12658
intro 12659
gen 12660
gen 12661
intro 12662
mp 12592 12593 12663
+ 7336 998
= 184 12665
imp 12666 89
all 12667
imp 12668 89
imp 12669 573
all 12670
all 12671
+ 3668 820
s 12673
* 12674 5
s 12675
= 374 12676
imp 12677 89
all 12678
imp 12679 89
* 1 12676
+ 12681 127
= 17 12682
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 12680 12687
imp 12688 89
imp 12689 89
imp 12672 12690
imp 12691 89
imp 12692 89
imp 534 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12701 4602
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
all 12707
+ 7531 1713
= 184 12709
imp 12710 89
all 12711
imp 12712 89
imp 12713 573
all 12714
all 12715
s 3159
* 12717 5
s 12718
= 374 12719
imp 12720 89
all 12721
imp 12722 89
* 1 12719
+ 12724 127
= 17 12725
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 12723 12730
imp 12731 89
imp 12732 89
imp 12716 12733
imp 12734 89
imp 12735 89
imp 534 12736
imp 12737 89
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
imp 12744 1469
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
spec 1478 380 3959
spec 12752 142 12753
+ 3676 354
= 12755 0
imp 12756 320
= 64 12501
imp 12758 89
imp 7419 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12756 89
imp 12765 4134
imp 4128 12766
imp 12767 89
imp 12764 12768
imp 12769 89
imp 12770 89
imp 12757 12771
imp 12772 89
imp 12773 89
imp 7403 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 2606 12779
imp 12780 7444
imp 12781 89
imp 12782 89
all 12783
= 12501 0
imp 12785 320
+ 3668 1759
= 64 12787
imp 12788 89
imp 1342 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12785 89
imp 12795 1359
imp 1353 12796
imp 12797 89
imp 12794 12798
imp 12799 89
imp 12800 89
imp 12786 12801
imp 12802 89
imp 12803 89
imp 1310 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
imp 1305 12809
imp 12810 1377
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
+ 2710 258
spec 1383 12816 3959
spec 12815 353 12817
= 127 17
= 13 127
imp 12744 7525
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
+ 7572 1915
= 184 12826
imp 12827 89
all 12828
imp 12829 89
imp 12830 573
all 12831
all 12832
s 12665
* 12834 5
s 12835
= 374 12836
imp 12837 89
all 12838
imp 12839 89
* 1 12836
+ 12841 127
= 17 12842
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
imp 12840 12847
imp 12848 89
imp 12849 89
imp 12833 12850
imp 12851 89
imp 12852 89
imp 534 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 12861 7793
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 7607 4368
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 12871 396
imp 12866 12872
+ 7621 2616
= 184 12874
imp 12875 89
all 12876
imp 12877 89
imp 12878 573
all 12879
all 12880
s 12709
* 12882 5
s 12883
= 374 12884
imp 12885 89
all 12886
imp 12887 89
* 1 12884
+ 12889 127
= 17 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12888 12895
imp 12896 89
imp 12897 89
imp 12881 12898
imp 12899 89
imp 12900 89
imp 534 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 4922
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 9225 119
imp 12914 12915
all 12916
= 3383 820
imp 12918 89
all 12919
imp 12920 89
= 3383 354
imp 12922 89
all 12923
imp 12924 89
= 4480 1048
imp 12926 89
all 12927
imp 12928 89
= 4480 5
imp 12930 89
all 12931
imp 12932 89
imp 12933 12933
imp 12929 12934
= 10753 17
imp 12936 89
all 12937
imp 12938 89
= 10753 5
imp 12940 89
all 12941
imp 12942 89
imp 123 12943
imp 12939 12944
all 12945
spec 140 351 3959
spec 12946 351 12947
spec 12935 813 12948
spec 107 351 3959
mp 12925 12949 12950
+ 12388 1
= 12952 820
imp 12953 89
all 12954
imp 12955 89
= 3383 12388
imp 12957 89
all 12958
imp 12959 89
= 4480 7183
imp 12961 89
all 12962
imp 12963 89
+ 7183 1
= 12965 5
imp 12966 89
all 12967
imp 12968 89
imp 12969 12933
imp 12964 12970
spec 12946 1059 12947
spec 12971 813 12972
spec 117 351 3959
mp 12960 12973 12974
mp 12956 12975 3959
mp 12921 12951 12976
mp 12921 3959 12977
spec 12917 5 12978
spec 12873 17 12979
mp 12825 12980 3959
mp 7571 12981 3959
subst 321 5 17 12982 4001
= 128 127
imp 7854 12789
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12795 4257
imp 4251 12990
imp 12991 89
imp 12989 12992
imp 12993 89
imp 12994 89
imp 12786 12995
imp 12996 89
imp 12997 89
imp 7840 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 4205 13003
imp 13004 7876
imp 13005 89
imp 13006 206
= 246 354
imp 13008 89
all 13009
imp 13010 89
+ 3668 17
= 13012 0
imp 13013 320
+ 3158 127
= 64 13015
imp 13016 89
imp 7982 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 13013 89
imp 13023 4347
imp 4341 13024
imp 13025 89
imp 13022 13026
imp 13027 89
imp 13028 89
imp 13014 13029
imp 13030 89
imp 13031 89
imp 7966 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 4295 13037
imp 13038 8007
imp 13039 89
imp 13040 206
all 13041
imp 4941 13042
imp 250 13043
* 1713 127
+ 13045 17
= 13046 0
imp 13047 320
* 1915 142
+ 13049 127
= 64 13050
imp 13051 89
imp 8148 13052
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
imp 13047 89
imp 13058 4442
imp 4436 13059
imp 13060 89
imp 13057 13061
imp 13062 89
imp 13063 89
imp 13048 13064
imp 13065 89
imp 13066 89
imp 8132 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
imp 4390 13072
imp 13073 8173
imp 13074 89
imp 13075 206
all 13076
imp 4960 13077
imp 250 13078
all 13079
spec 3156 813 3959
spec 13080 353 13081
spec 13044 351 13082
spec 256 142 3959
mp 13011 13083 13084
mp 12956 13085 3959
spec 13007 1 13086
mp 12782 13087 3959
subst 3661 1 0 13088 5894
subst 12984 0 1 13089 10527
subst 12820 17 5 12983 13090
+ 3676 353
s 13092
= 13093 0
imp 13094 320
= 64 3169
imp 13096 89
imp 7419 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13094 89
imp 13103 4134
imp 4128 13104
imp 13105 89
imp 13102 13106
imp 13107 89
imp 13108 89
imp 13095 13109
imp 13110 89
imp 13111 89
imp 7403 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 2606 13117
imp 13118 7444
imp 13119 89
= 184 12882
imp 13121 89
all 13122
imp 13123 89
imp 13124 573
all 13125
all 13126
s 12717
* 13128 5
s 13129
= 374 13130
imp 13131 89
all 13132
imp 13133 89
* 1 13130
+ 13135 127
= 17 13136
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 13134 13141
imp 13142 89
imp 13143 89
imp 13127 13144
imp 13145 89
imp 13146 89
imp 534 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 13155 6634
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
s 12826
= 184 13161
imp 13162 89
all 13163
imp 13164 89
imp 13165 573
all 13166
all 13167
s 12834
* 13169 5
s 13170
= 374 13171
imp 13172 89
all 13173
imp 13174 89
* 1 13171
+ 13176 127
= 17 13177
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
imp 13175 13182
imp 13183 89
imp 13184 89
imp 13168 13185
imp 13186 89
imp 13187 89
imp 534 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 6714
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
= 3169 0
imp 13202 320
= 64 12674
imp 13204 89
imp 7854 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13202 89
imp 13211 4257
imp 4251 13212
imp 13213 89
imp 13210 13214
imp 13215 89
imp 13216 89
imp 13203 13217
imp 13218 89
imp 13219 89
imp 7840 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 4205 13225
imp 13226 7876
imp 13227 89
imp 13228 7879
imp 13201 13229
imp 12866 13230
imp 12909 7919
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
s 12874
= 184 13237
imp 13238 89
all 13239
imp 13240 89
imp 13241 573
all 13242
all 13243
s 12882
* 13245 5
s 13246
= 374 13247
imp 13248 89
all 13249
imp 13250 89
* 1 13247
+ 13252 127
= 17 13253
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
imp 13251 13258
imp 13259 89
imp 13260 89
imp 13244 13261
imp 13262 89
imp 13263 89
imp 534 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
imp 13272 4922
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
= 12674 0
imp 13278 320
= 64 12717
imp 13280 89
imp 7982 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13278 89
imp 13287 4347
imp 4341 13288
imp 13289 89
imp 13286 13290
imp 13291 89
imp 13292 89
imp 13279 13293
imp 13294 89
imp 13295 89
imp 7966 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 4295 13301
imp 13302 8007
imp 13303 89
imp 13304 8010
imp 13277 13305
imp 13236 13306
all 13307
+ 8736 4089
= 184 13309
imp 13310 89
all 13311
imp 13312 89
imp 13313 573
all 13314
all 13315
* 13161 5
s 13317
= 374 13318
imp 13319 89
all 13320
imp 13321 89
* 1 13318
+ 13323 127
= 17 13324
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 13322 13329
imp 13330 89
imp 13331 89
imp 13316 13332
imp 13333 89
imp 13334 89
imp 534 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 8085
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
s 13309
= 184 13349
imp 13350 89
all 13351
imp 13352 89
imp 13353 573
all 13354
all 13355
s 13161
* 13357 5
s 13358
= 374 13359
imp 13360 89
all 13361
imp 13362 89
* 1 13359
+ 13364 127
= 17 13365
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
imp 13363 13370
imp 13371 89
imp 13372 89
imp 13356 13373
imp 13374 89
imp 13375 89
imp 534 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
imp 13384 5091
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
= 12717 0
imp 13390 320
= 64 12834
imp 13392 89
imp 8148 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 13390 89
imp 13399 4442
imp 4436 13400
imp 13401 89
imp 13398 13402
imp 13403 89
imp 13404 89
imp 13391 13405
imp 13406 89
imp 13407 89
imp 8132 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 4390 13413
imp 13414 8173
imp 13415 89
imp 13416 3098
imp 13389 13417
imp 13348 13418
all 13419
all 13420
+ 9281 4212
= 184 13422
imp 13423 89
all 13424
imp 13425 89
imp 13426 573
all 13427
all 13428
* 13237 5
s 13430
= 374 13431
imp 13432 89
all 13433
imp 13434 89
* 1 13431
+ 13436 127
= 17 13437
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
imp 13435 13442
imp 13443 89
imp 13444 89
imp 13429 13445
imp 13446 89
imp 13447 89
imp 534 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
imp 13456 3000
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
s 13422
= 184 13462
imp 13463 89
all 13464
imp 13465 89
imp 13466 573
all 13467
all 13468
s 13237
* 13470 5
s 13471
= 374 13472
imp 13473 89
all 13474
imp 13475 89
* 1 13472
+ 13477 127
= 17 13478
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 13476 13483
imp 13484 89
imp 13485 89
imp 13469 13486
imp 13487 89
imp 13488 89
imp 534 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 13497 3063
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
= 12834 0
imp 13503 320
= 64 12882
imp 13505 89
imp 1743 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13503 89
imp 13512 1751
imp 1712 13513
imp 13514 89
imp 13511 13515
imp 13516 89
imp 13517 89
imp 13504 13518
imp 13519 89
imp 13520 89
imp 2041 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 2199 13526
imp 13527 3095
imp 13528 89
imp 13529 3098
imp 13502 13530
imp 13461 13531
all 13532
all 13533
all 13534
+ 2751 142
spec 3105 13536 3959
spec 13535 813 13537
spec 13421 5 13538
spec 13308 127 13539
spec 13231 1 13540
mp 12825 13541 3959
+ 2751 351
s 13536
= 12755 1
* 353 813
+ 142 13546
+ 51 13547
= 1 13093
= 13093 1
+ 13547 51
* 813 820
+ 353 13552
+ 13553 51
= 13554 1
+ 51 13546
+ 142 13556
spec 9821 13546 9827
+ 13546 51
+ 142 13559
+ 13552 51
+ 353 13561
= 13562 1807
+ 13552 1
+ 1 13552
= 13564 13565
spec 15 13546 3959
spec 13566 51 13567
refl 13560
law 13569
subst 13563 13559 13556 13568 13570
+ 13553 1
+ 353 13564
= 13572 13573
+ 8430 1
= 13575 9822
all 13576
spec 23 142 3959
spec 13577 13546 13578
spec 13574 51 13579
subst 13555 13560 13557 13571 13580
subst 13555 13557 13548 13558 13581
s 13547
= 1 13554
+ 13547 0
s 13585
+ 13553 0
s 13587
= 13588 208
add0 13547
law 13590
refl 13586
law 13592
subst 13589 13585 13547 13591 13593
addS 13547 0
law 13595
subst 13555 13586 13583 13594 13596
refl 13551
law 13598
subst 13584 13551 13583 13597 13599
= 13093 208
= 13092 1
+ 13546 142
spec 13566 142 13567
= 13092 6454
= 2654 10342
spec 66 813 3959
spec 13606 353 13607
refl 13536
law 13609
subst 13605 2751 13546 13608 13610
subst 13602 13603 13547 13604 13611
refl 13544
law 13613
subst 13601 13536 13547 13612 13614
subst 13550 13583 13551 13600 13615
subst 13550 13551 13548 13582 13616
subst 13549 13544 13548 13617 13614
+ 13546 9771
+ 13552 5705
= 13620 1
+ 51 13603
+ 13552 353
+ 51 13623
= 13624 246
refl 13622
law 13626
subst 13625 13603 13547 13604 13627
+ 13552 246
+ 51 13564
= 13629 13630
* 820 965
+ 13632 8
+ 13632 1
+ 5 13634
= 13633 13635
all 13636
spec 34 13546 3959
spec 13637 51 13638
spec 13631 142 13639
subst 13621 13622 13548 13628 13640
+ 13546 351
+ 13552 354
= 13643 13564
= 354 1
= 1 8352
= 8352 1
+ 142 0
s 13648
= 8360 208
add0 142
law 13651
refl 13649
law 13653
subst 13650 13648 142 13652 13654
addS 142 0
law 13656
subst 13647 13649 351 13655 13657
refl 9760
law 13659
subst 13646 9760 351 13658 13660
subst 13645 9760 9771 9787 13661
refl 13642
law 13663
subst 13644 351 9771 13662 13664
+ 1 354
= 12755 13666
refl 13543
law 13668
subst 13667 2751 13546 13608 13669
subst 13545 13642 13619 13665 13670
subst 13545 13619 13548 13641 13671
subst 13545 13548 13544 13618 13672
subst 6990 13543 13544 13673 3959
mp 13160 13542 13674
subst 4277 13543 13544 13673 3959
mp 13120 13675 13676
subst 6401 8 17 13091 13677
mp 12819 3959 13678
intro 13679
gen 13680
mp 12784 12818 13681
intro 13682
dne 13683
mp 37 3959 13684
intro 13685
gen 13686
mp 12708 12754 13687
intro 13688
dne 13689
intro 13690
intro 13691
gen 13692
gen 13693
intro 13694
intro 13695
gen 13696
mp 12540 12664 13697
gen 13698
gen 13699
mp 3292 12486 13700
intro 13701
= 302 750
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
= 59 380
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
= 3125 0
imp 13713 320
= 64 13536
imp 13715 89
imp 1342 13716
imp 13717 89
imp 13718 89
all 13719
imp 13720 89
imp 13713 89
imp 13722 1359
imp 1353 13723
imp 13724 89
imp 13721 13725
imp 13726 89
imp 13727 89
imp 13714 13728
imp 13729 89
imp 13730 89
imp 1310 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
imp 1305 13736
imp 13737 1377
imp 13738 89
imp 13739 206
all 13740
imp 13712 13741
spec 3117 281 3959
spec 13742 17 13743
imp 911 201
imp 2446 13745
spec 4646 17 4647
spec 13746 1 13747
mp 280 13748 3959
imp 207 911
imp 1273 13750
spec 3121 17 3959
spec 13751 1 13752
= 302 413
imp 13754 89
all 13755
imp 13756 89
= 1269 379
imp 13758 89
all 13759
imp 13760 89
+ 379 5
= 1269 13762
imp 13763 89
all 13764
imp 13765 89
imp 13766 1273
imp 13761 13767
= 1746 18
imp 13769 89
all 13770
imp 13771 89
imp 13772 1750
imp 1839 13773
all 13774
spec 2320 17 3959
spec 13775 69 13776
spec 13768 1 13777
= 69 69
spec 13755 5 3959
refl 69
law 13781
mp 13779 13780 13782
intro 13783
mp 13757 13778 13784
mp 13706 13785 3959
mp 1358 13753 13786
spec 9727 1 9728
mp 250 13788 3959
mp 3970 13789 6235
intro 13790
mp 207 13787 13791
mp 136 13749 13792
mp 195 4633 13793
intro 13794
mp 13707 13744 13795
intro 13796
intro 13797
gen 13798
gen 13799
gen 13800
mp 3157 13702 13801
intro 13802
= 128 163
imp 13804 89
all 13805
imp 13806 89
= 143 161
imp 13808 89
all 13809
imp 13810 89
= 162 5
imp 13812 89
all 13813
imp 13814 89
imp 13815 911
imp 13811 13816
= 1807 17
imp 13818 89
all 13819
imp 13820 89
= 1807 5
imp 13822 89
all 13823
imp 13824 89
imp 123 13825
imp 13821 13826
all 13827
spec 140 17 3959
spec 13828 70 13829
spec 13817 5 13830
= 143 389
imp 13832 89
all 13833
imp 13834 89
imp 250 13835
spec 614 17 3959
spec 13836 1 13837
spec 3973 1 3974
mp 112 13839 4651
subst 206 0 1 3959 4071
mp 206 3959 13841
intro 13842
mp 3971 13840 13843
mp 250 13838 13844
mp 13807 13831 13845
= 163 1
imp 13847 13815
spec 125 70 3959
spec 13848 5 13849
mp 1485 13850 3959
mp 3862 13846 13851
intro 13852
= 163 302
refl 70
law 13855
subst 13854 1 0 3959 13856
subst 13847 7322 0 7324 13857
= 1 163
subst 13859 70 5 3959 13856
subst 396 70 0 13858 13860
mp 320 3959 13861
intro 13862
mp 207 13853 13863
mp 132 3959 13864
intro 13865
gen 13866
mp 1487 3959 13867
intro 13868
dne 13869
intro 13870
intro 13871
gen 13872
gen 13873
mp 3122 13803 13874
intro 13875
mp 1378 3959 6076
intro 13877
dne 13878
mp 1375 13879 3959
mp 206 3959 13880
intro 13881
imp 2102 206
= 70 127
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 1743 1258
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 1268 1751
imp 1712 13894
imp 13895 89
imp 13893 13896
imp 13897 89
imp 13898 89
imp 408 13899
imp 13900 89
imp 13901 89
imp 2041 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13907 206
all 13908
imp 1359 13909
spec 3111 5 3959
spec 13910 17 13911
mp 13888 13912 3959
spec 13883 1 13913
mp 1374 3959 3959
intro 13915
intro 13916
mp 1378 3959 13917
intro 13918
dne 13919
mp 1305 13920 3959
mp 1373 13914 13921
mp 206 3959 13922
intro 13923
mp 1375 13882 13924
intro 13925
dne 13926
intro 13927
gen 13928
intro 13929
gen 13930
gen 13931
mp 3118 13876 13932
intro 13933
imp 1205 1877
imp 295 1877
imp 538 1226
all 13937
all 13938
imp 13939 1525
imp 13940 89
imp 13941 89
imp 534 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
= 1564 127
imp 13951 89
imp 13950 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
imp 2396 89
imp 1268 13958
imp 1267 13959
imp 13960 89
imp 13957 13961
imp 13962 89
imp 13963 89
imp 13936 13964
imp 13965 89
imp 13966 89
imp 13935 13967
imp 13968 89
imp 1811 1877
imp 1311 1877
imp 538 1729
all 13972
all 13973
imp 13974 1525
imp 13975 89
imp 13976 89
imp 534 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
imp 13985 1344
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 13990 2029
imp 13991 89
imp 13992 89
imp 13971 13993
imp 13994 89
imp 13995 89
imp 13970 13996
imp 13997 89
imp 13998 295
imp 1851 13999
= 1564 813
imp 14001 89
imp 3584 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
= 2654 127
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 2608 14012
imp 2595 14013
imp 14014 89
imp 14007 14015
imp 14016 89
imp 14017 89
imp 12195 14018
imp 14019 89
imp 14020 89
imp 3570 14021
imp 14022 89
= 142 5
imp 3446 14024
imp 14023 14025
all 14026
all 14027
imp 4936 1311
= 1564 820
imp 14030 89
imp 5863 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
= 4129 127
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 10917 14041
imp 4128 14042
imp 14043 89
imp 14036 14044
imp 14045 89
imp 14046 89
imp 14029 14047
imp 14048 89
imp 14049 89
imp 5849 14050
imp 14051 89
imp 10928 395
imp 14052 14053
all 14054
all 14055
all 14056
imp 7503 1947
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 1957 11471
imp 4251 14063
imp 14064 89
imp 14062 14065
imp 14066 89
imp 14067 89
imp 1914 14068
imp 14069 89
imp 14070 89
imp 7489 14071
imp 14072 89
imp 7854 1992
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
imp 1957 4257
imp 4251 14079
imp 14080 89
imp 14078 14081
imp 14082 89
imp 14083 89
imp 1976 14084
imp 14085 89
imp 14086 89
imp 7840 14087
imp 14088 89
imp 14089 395
imp 14073 14090
all 14091
all 14092
all 14093
all 14094
spec 2020 127 3959
spec 14095 17 14096
spec 14057 5 14097
spec 14028 1 14098
spec 2016 0 14099
spec 14000 17 14100
mp 1285 14101 3959
intro 4071
mp 13935 3959 14103
mp 13936 3959 14103
imp 538 1328
all 14106
all 14107
imp 14108 577
imp 14109 89
imp 14110 89
imp 534 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
all 14117
imp 14118 89
= 5496 17
imp 14120 89
imp 14119 14121
imp 14122 89
spec 13955 51 3959
spec 1123 127 3959
mp 14119 3959 14125
spec 56 17 3959
mp 14120 14126 14127
intro 14128
mp 14123 14124 14129
intro 14130
mp 13957 3959 14131
intro 3959
intro 14133
mp 13960 14132 14134
intro 14135
mp 13963 14105 14136
intro 14137
mp 13966 14104 14138
intro 14139
mp 13969 14102 14140
mp 320 3959 14141
intro 14142
gen 14143
mp 1287 3959 14144
intro 14145
dne 14146
intro 14147
gen 14148
intro 14149
gen 14150
gen 14151
mp 3112 13934 14152
intro 14153
= 17 150
imp 7751 3606
imp 14156 89
imp 14157 89
all 14158
= 127 148
+ 353 127
= 1 14161
spec 9785 17 9786
refl 148
law 14164
subst 14162 148 6399 14163 14165
imp 295 2607
imp 4164 2632
all 14168
all 14169
imp 14170 4183
imp 14171 89
imp 14172 89
imp 534 14173
imp 14174 89
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
all 14179
imp 14180 89
imp 14181 1258
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
imp 14186 6159
imp 14187 89
imp 14188 89
imp 14167 14189
imp 14190 89
imp 14191 89
imp 5710 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 2886 14197
imp 2888 1913
imp 14199 89
imp 14198 14200
imp 14201 89
imp 7449 1311
imp 2646 7452
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 7458 2695
imp 2595 14209
imp 14210 89
imp 14208 14211
imp 14212 89
imp 14213 89
imp 14203 14214
imp 14215 89
imp 14216 89
imp 2614 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
imp 2886 14222
imp 14223 2890
imp 14224 89
* 1759 17
= 14226 0
imp 14227 1913
* 2924 127
= 64 14229
imp 14230 89
imp 3584 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
imp 14227 89
imp 14237 2695
imp 2595 14238
imp 14239 89
imp 14236 14240
imp 14241 89
imp 14242 89
imp 14228 14243
imp 14244 89
imp 14245 89
imp 3570 14246
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
imp 2886 14251
imp 14252 3603
imp 14253 89
= 14229 0
imp 14255 2607
* 3532 142
= 64 14257
imp 14258 89
imp 12229 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 14255 89
imp 14265 4134
imp 4128 14266
imp 14267 89
imp 14264 14268
imp 14269 89
imp 14270 89
imp 14256 14271
imp 14272 89
imp 14273 89
imp 12214 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
imp 2606 14279
imp 4150 1913
imp 14281 89
imp 14280 14282
imp 14283 89
imp 7967 1913
imp 4119 7984
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
imp 7990 4134
imp 4128 14291
imp 14292 89
imp 14290 14293
imp 14294 89
imp 14295 89
imp 14285 14296
imp 14297 89
imp 14298 89
imp 4088 14299
imp 14300 89
imp 14301 89
all 14302
imp 14303 89
imp 2606 14304
imp 14305 4152
imp 14306 89
imp 7419 1344
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 1354 4134
imp 4128 14313
imp 14314 89
imp 14312 14315
imp 14316 89
imp 14317 89
imp 1312 14318
imp 14319 89
imp 14320 89
imp 7403 14321
imp 14322 89
imp 14323 89
all 14324
imp 14325 89
imp 2606 14326
imp 14327 7444
imp 14328 89
= 142 128
imp 14329 14330
imp 14307 14331
imp 14284 14332
= 14257 0
imp 14334 4936
* 3006 353
= 64 14336
imp 14337 89
imp 8498 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 14334 89
imp 14344 4257
imp 4251 14345
imp 14346 89
imp 14343 14347
imp 14348 89
imp 14349 89
imp 14335 14350
imp 14351 89
imp 14352 89
imp 8484 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 4205 14358
imp 14359 8517
imp 14360 89
imp 8133 295
imp 4242 8150
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 8156 4257
imp 4251 14368
imp 14369 89
imp 14367 14370
imp 14371 89
imp 14372 89
imp 14362 14373
imp 14374 89
imp 14375 89
imp 4211 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 4205 14381
imp 14382 4275
imp 14383 89
imp 14089 89
all 14385
imp 14386 89
imp 4205 14387
imp 14388 7876
imp 14389 89
= 353 8
imp 14390 14391
imp 14384 14392
imp 14361 14393
all 14394
= 14336 0
imp 14396 1311
* 7669 813
= 64 14398
imp 14399 89
imp 6421 14400
imp 14401 89
imp 14402 89
all 14403
imp 14404 89
imp 14396 89
imp 14406 4347
imp 4341 14407
imp 14408 89
imp 14405 14409
imp 14410 89
imp 14411 89
imp 14397 14412
imp 14413 89
imp 14414 89
imp 6407 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 4295 14420
imp 14421 6440
imp 14422 89
imp 8261 295
imp 4332 8264
imp 14425 89
imp 14426 89
all 14427
imp 14428 89
imp 8270 4347
imp 4341 14430
imp 14431 89
imp 14429 14432
imp 14433 89
imp 14434 89
imp 14424 14435
imp 14436 89
imp 14437 89
imp 4301 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 4295 14443
imp 14444 4365
imp 14445 89
imp 4295 11051
imp 14447 8007
imp 14448 89
imp 14449 2863
imp 14446 14450
imp 14423 14451
all 14452
all 14453
* 7669 142
= 14455 0
imp 14456 1311
* 7799 353
= 64 14458
imp 14459 89
imp 4900 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
imp 14456 89
imp 14466 4442
imp 4436 14467
imp 14468 89
imp 14465 14469
imp 14470 89
imp 14471 89
imp 14457 14472
imp 14473 89
imp 14474 89
imp 4886 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 4390 14480
imp 14481 4919
imp 14482 89
= 7669 0
imp 14484 295
= 64 7799
imp 14486 89
imp 4427 14487
imp 14488 89
imp 14489 89
all 14490
imp 14491 89
imp 14484 89
imp 14493 4442
imp 4436 14494
imp 14495 89
imp 14492 14496
imp 14497 89
imp 14498 89
imp 14485 14499
imp 14500 89
imp 14501 89
imp 4396 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 4390 14507
imp 14508 4460
imp 14509 89
imp 8148 1992
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 1957 4442
imp 4436 14516
imp 14517 89
imp 14515 14518
imp 14519 89
imp 14520 89
imp 1976 14521
imp 14522 89
imp 14523 89
imp 8132 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
imp 4390 14529
imp 14530 8173
imp 14531 89
imp 14532 2863
imp 14510 14533
imp 14483 14534
all 14535
all 14536
all 14537
imp 207 14538
imp 7458 14539
imp 5055 2790
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
imp 2759 5070
imp 5064 14546
imp 14547 89
imp 14545 14548
imp 14549 89
imp 14550 89
imp 2788 14551
imp 14552 89
imp 14553 89
imp 5024 14554
imp 14555 89
imp 14556 89
all 14557
imp 14558 89
imp 5018 14559
imp 14560 5088
imp 14561 89
imp 5111 2812
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 2608 5070
imp 5064 14568
imp 14569 89
imp 14567 14570
imp 14571 89
imp 14572 89
imp 2810 14573
imp 14574 89
imp 14575 89
imp 5097 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 5018 14581
imp 14582 5130
imp 14583 89
imp 5018 11389
imp 14585 8902
imp 14586 89
imp 14587 2863
imp 14584 14588
imp 14562 14589
all 14590
all 14591
all 14592
imp 207 14593
imp 1448 14594
all 14595
spec 2912 353 3959
spec 14596 1048 14597
spec 14540 5 14598
mp 7427 14599 9737
spec 9727 5 9728
= 352 4169
imp 14602 89
all 14603
imp 14604 89
+ 4174 142
= 17 14606
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
imp 14605 14611
imp 14612 89
imp 14613 89
imp 4167 14614
imp 14615 89
imp 14616 89
imp 534 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 5007 250
spec 2915 813 3959
spec 14626 5 14627
mp 14625 14628 3959
mp 326 14601 14629
mp 3964 14630 4002
intro 14631
mp 1448 14600 14632
spec 14454 127 14633
spec 14395 17 14634
spec 14333 142 14635
imp 12229 1442
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 14641 4137
imp 14642 89
imp 14643 89
imp 4836 14644
imp 14645 89
imp 14646 89
imp 12214 14647
imp 14648 89
imp 14649 89
all 14650
imp 14651 89
imp 2606 14652
imp 14653 14282
imp 14654 89
s 14257
+ 14656 1
= 14657 7726
imp 14658 89
all 14659
imp 14660 89
+ 7731 14257
= 17 14662
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
imp 14661 14667
imp 14668 89
imp 14669 89
imp 7723 14670
imp 14671 89
imp 14672 89
imp 534 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
= 352 7809
imp 14682 89
all 14683
imp 14684 89
+ 7814 142
= 17 14686
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
imp 14685 14691
imp 14692 89
imp 14693 89
imp 7806 14694
imp 14695 89
imp 14696 89
imp 534 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 7834 119
imp 14705 14706
= 352 7935
imp 14708 89
all 14709
imp 14710 89
+ 7940 142
= 17 14712
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 14711 14717
imp 14718 89
imp 14719 89
imp 7932 14720
imp 14721 89
imp 14722 89
imp 534 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 7960 119
imp 14731 14732
all 14733
spec 2177 1048 3959
spec 14734 1 14735
spec 14707 1392 14736
mp 7751 14737 3959
* 3006 127
s 14739
+ 14740 1
= 14741 7809
imp 14742 89
all 14743
imp 14744 89
+ 7814 14739
= 17 14746
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 14745 14751
imp 14752 89
imp 14753 89
imp 7806 14754
imp 14755 89
imp 14756 89
imp 534 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 5007 14765
spec 1088 813 3959
spec 14766 5 14767
mp 14625 14768 3959
mp 14681 14738 14769
subst 14655 1 1392 14770 3959
mp 14254 14636 14771
mp 14225 14772 3959
mp 14202 14773 3959
subst 6401 6399 148 14166 14774
intro 14775
mp 3605 3959 3959
intro 14777
intro 14778
mp 14156 3959 14779
intro 14780
dne 14781
mp 3605 14776 14782
intro 14783
mp 7751 3959 3959
intro 14785
intro 14786
mp 14156 3959 14787
intro 14788
dne 14789
mp 7751 14784 14790
intro 14791
mp 14157 14792 3959
mp 14160 3959 14793
intro 14794
gen 14795
mp 14159 3959 14796
intro 14797
dne 14798
intro 14799
mp 2999 3959 3959
intro 14801
intro 14802
mp 3001 3959 14803
intro 14804
dne 14805
mp 2999 14800 14806
intro 14807
mp 2951 3959 3959
intro 14809
intro 14810
mp 3001 3959 14811
intro 14812
dne 14813
mp 2951 14808 14814
intro 14815
mp 3002 14816 3959
mp 14155 3959 14817
intro 14818
gen 14819
mp 3004 3959 14820
intro 14821
dne 14822
intro 14823
intro 14824
intro 14825
gen 14826
gen 14827
gen 14828
gen 14829
gen 14830
mp 3106 14154 14831
intro 14832
imp 2137 250
all 14834
imp 2915 14835
all 14836
imp 2124 250
all 14838
ind 2915
spec 2125 1 3959
mp 2124 14841 3959
subst 3661 1 51 14842 5894
spec 256 0 3959
subst 250 51 1 14843 14844
intro 14845
gen 14846
mp 14839 14840 14847
imp 12384 573
all 14849
all 14850
imp 14851 12404
imp 14852 89
imp 14853 89
imp 534 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
= 5 263
imp 14863 89
imp 1418 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
imp 14862 14869
spec 2161 5 3959
spec 14870 1 14871
mp 2137 14872 3959
subst 321 5 2152 3959 4001
= 246 258
imp 14875 89
all 14876
imp 14877 89
= 246 351
imp 14879 89
all 14880
imp 14881 89
= 246 359
imp 14883 89
all 14884
imp 14885 89
imp 250 14886
imp 14882 14887
spec 595 183 3959
spec 14888 1 14889
spec 256 17 3959
mp 14878 14890 14891
imp 1418 250
spec 14893 1 3959
mp 2151 14894 3959
mp 250 14892 14895
subst 250 2152 5 14874 14896
intro 14897
mp 2153 3959 3959
intro 14899
intro 14900
mp 2155 3959 14901
intro 14902
dne 14903
mp 2153 14898 14904
intro 14905
mp 2151 3959 3959
intro 14907
intro 14908
mp 2155 3959 14909
intro 14910
dne 14911
mp 2151 14906 14912
intro 14913
mp 2156 14914 3959
mp 326 3959 14915
intro 14916
gen 14917
mp 2158 14873 14918
intro 14919
dne 14920
intro 14921
gen 14922
intro 14923
gen 14924
mp 14837 14848 14925
mp 2916 14833 14926
intro 14927
= 127 1
= 1 18
= 13 0
mp 2894 3959 3959
intro 14932
intro 14933
mp 2896 3959 14934
intro 14935
dne 14936
mp 2888 14937 3959
subst 321 5 0 14938 4001
= 2 0
mp 2899 3959 3959
intro 14941
intro 14942
mp 2901 3959 14943
intro 14944
dne 14945
mp 2888 14946 3959
subst 3661 1 0 14947 5894
add0 0
law 14949
subst 14940 0 1 14948 14950
subst 14931 0 5 14939 14951
refl 8
law 14953
subst 14930 8 0 14952 14954
mp 2889 3959 3959
intro 14956
intro 14957
mp 2891 3959 14958
intro 14959
dne 14960
mp 2888 14961 3959
subst 14929 0 8 14955 14962
mp 2863 3959 14963
intro 14964
imp 10829 1913
imp 4119 10832
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 10838 4134
imp 4128 14972
imp 14973 89
imp 14971 14974
imp 14975 89
imp 14976 89
imp 14966 14977
imp 14978 89
imp 14979 89
imp 4088 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 5863 10911
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
imp 14990 10920
imp 14991 89
imp 14992 89
imp 14029 14993
imp 14994 89
imp 14995 89
imp 5849 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 7419 2812
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
imp 2608 4134
imp 4128 15007
imp 15008 89
imp 15006 15009
imp 15010 89
imp 15011 89
imp 3433 15012
imp 15013 89
imp 15014 89
imp 7403 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
= 127 25
imp 15020 15021
imp 15001 15022
imp 14985 15023
= 3676 0
imp 15025 2607
= 64 3167
imp 15027 89
imp 6612 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 15025 89
imp 15034 4257
imp 4251 15035
imp 15036 89
imp 15033 15037
imp 15038 89
imp 15039 89
imp 15026 15040
imp 15041 89
imp 15042 89
imp 6598 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 4951 295
imp 4242 10974
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
imp 15054 10983
imp 15055 89
imp 15056 89
imp 15049 15057
imp 15058 89
imp 15059 89
imp 4211 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 7854 10911
imp 15066 89
imp 15067 89
all 15068
imp 15069 89
imp 10917 4257
imp 4251 15071
imp 15072 89
imp 15070 15073
imp 15074 89
imp 15075 89
imp 4937 15076
imp 15077 89
imp 15078 89
imp 7840 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
= 142 8
imp 15084 15085
imp 15065 15086
imp 15048 15087
all 15088
= 3167 0
imp 15090 1311
= 64 3668
imp 15092 89
imp 6421 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 15090 89
imp 15099 4347
imp 4341 15100
imp 15101 89
imp 15098 15102
imp 15103 89
imp 15104 89
imp 15091 15105
imp 15106 89
imp 15107 89
imp 6407 15108
imp 15109 89
imp 15110 89
all 15111
imp 15112 89
imp 5145 295
= 64 998
imp 15115 89
imp 4332 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
imp 11538 4347
imp 4341 15122
imp 15123 89
imp 15121 15124
imp 15125 89
imp 15126 89
imp 15114 15127
imp 15128 89
imp 15129 89
imp 4301 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
imp 7982 10974
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 10980 4347
imp 4341 15141
imp 15142 89
imp 15140 15143
imp 15144 89
imp 15145 89
imp 10972 15146
imp 15147 89
imp 15148 89
imp 7966 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 15154 2863
imp 15135 15155
imp 15113 15156
all 15157
all 15158
= 5438 0
imp 15160 1311
* 1713 353
= 64 15162
imp 15163 89
imp 4900 15164
imp 15165 89
imp 15166 89
all 15167
imp 15168 89
imp 15160 89
imp 15170 4442
imp 4436 15171
imp 15172 89
imp 15169 15173
imp 15174 89
imp 15175 89
imp 15161 15176
imp 15177 89
imp 15178 89
imp 4886 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 11644 295
= 64 1713
imp 15186 89
imp 4427 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
imp 11645 4442
imp 4436 15193
imp 15194 89
imp 15192 15195
imp 15196 89
imp 15197 89
imp 15185 15198
imp 15199 89
imp 15200 89
imp 4396 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 14529 2863
imp 15206 15207
imp 15184 15208
all 15209
all 15210
all 15211
imp 207 15212
imp 2608 15213
imp 2606 15214
imp 11389 2863
imp 14581 15216
imp 14559 15217
all 15218
all 15219
all 15220
imp 207 15221
imp 1448 15222
imp 4205 15223
all 15224
spec 2874 353 3959
spec 15225 142 15226
spec 15215 127 15227
mp 2886 15228 3959
mp 1957 15229 3959
mp 1354 15230 3959
spec 15159 17 15231
spec 15089 5 15232
spec 15024 1 15233
mp 2887 3959 3959
intro 15235
intro 15236
mp 2891 3959 15237
intro 15238
dne 15239
mp 2886 15240 3959
mp 2809 15234 15241
mp 2893 3959 3959
intro 15243
intro 15244
mp 2896 3959 15245
intro 15246
dne 15247
mp 2886 15248 3959
mp 2831 15242 15249
mp 2898 3959 3959
intro 15251
intro 15252
mp 2901 3959 15253
intro 15254
dne 15255
mp 2886 15256 3959
mp 2862 15250 15257
mp 2863 3959 15258
intro 15259
mp 2888 14965 15260
intro 15261
dne 15262
intro 15263
intro 15264
intro 15265
gen 15266
gen 15267
gen 15268
intro 15269
intro 15270
gen 15271
gen 15272
gen 15273
mp 2913 14928 15274
intro 15275
= 127 18
imp 4580 2812
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 15009
imp 15283 89
imp 15284 89
imp 2810 15285
imp 15286 89
imp 15287 89
imp 4566 15288
imp 15289 89
imp 15290 89
all 15291
= 142 2707
imp 15090 320
imp 7982 15093
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 15299 15102
imp 15300 89
imp 15301 89
imp 15294 15302
imp 15303 89
imp 15304 89
imp 7966 15305
imp 15306 89
imp 15307 89
all 15308
imp 15309 89
= 1 9127
imp 15310 15311
imp 4087 2708
imp 10829 2708
imp 2717 4105
all 15315
all 15316
imp 15317 2738
imp 15318 89
imp 15319 89
imp 534 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
= 2750 3676
imp 15329 89
imp 15328 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
= 4129 69
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
imp 10838 15340
imp 4128 15341
imp 15342 89
imp 15335 15343
imp 15344 89
imp 15345 89
imp 15314 15346
imp 15347 89
imp 15348 89
imp 15313 15349
imp 15350 89
= 9127 0
imp 4210 15352
imp 15025 15352
+ 1713 998
= 184 15355
imp 15356 89
all 15357
imp 15358 89
imp 15359 4228
all 15360
all 15361
+ 965 820
s 15363
* 15364 5
s 15365
= 374 15366
imp 15367 89
all 15368
imp 15369 89
* 1 15366
+ 15371 127
= 17 15372
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 15370 15377
imp 15378 89
imp 15379 89
imp 15362 15380
imp 15381 89
imp 15382 89
imp 534 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
all 15389
imp 15390 89
imp 15391 15028
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
imp 15396 15037
imp 15397 89
imp 15398 89
imp 15354 15399
imp 15400 89
imp 15401 89
imp 15353 15402
imp 15403 89
= 3668 0
imp 15405 320
= 64 3158
imp 15407 89
imp 8148 15408
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
imp 15405 89
imp 15414 4442
imp 4436 15415
imp 15416 89
imp 15413 15417
imp 15418 89
imp 15419 89
imp 15406 15420
imp 15421 89
imp 15422 89
imp 8132 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
= 1 9130
imp 15428 15429
all 15430
imp 15404 15431
= 3158 0
imp 15433 320
= 64 7336
imp 15435 89
imp 8880 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 15433 89
imp 15442 5070
imp 5064 15443
imp 15444 89
imp 15441 15445
imp 15446 89
imp 15447 89
imp 15434 15448
imp 15449 89
imp 15450 89
imp 8866 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15456 321
all 15457
imp 15307 15458
all 15459
imp 8148 1258
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 1268 4442
imp 4436 15466
imp 15467 89
imp 15465 15468
imp 15469 89
imp 15470 89
imp 408 15471
imp 15472 89
imp 15473 89
imp 8132 15474
imp 15475 89
imp 5183 320
imp 1210 5201
all 15478
all 15479
imp 15480 1245
imp 15481 89
imp 15482 89
imp 534 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15491 1992
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 1957 5230
imp 5224 15497
imp 15498 89
imp 15496 15499
imp 15500 89
imp 15501 89
imp 1976 15502
imp 15503 89
imp 15504 89
imp 15477 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 15510 321
all 15511
imp 15476 15512
all 15513
all 15514
spec 2274 820 3959
spec 15515 2751 15516
spec 15460 2707 15517
spec 15432 59 15518
imp 5863 11412
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
imp 15524 11425
imp 15525 89
imp 15526 89
imp 14029 15527
imp 15528 89
imp 15529 89
imp 5849 15530
imp 15531 89
imp 4951 1913
imp 4807 11461
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 15538 11474
imp 15539 89
imp 15540 89
imp 15533 15541
imp 15542 89
imp 15543 89
imp 4793 15544
imp 15545 89
imp 7503 10911
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 15073
imp 15552 89
imp 15553 89
imp 14029 15554
imp 15555 89
imp 15556 89
imp 7489 15557
imp 15558 89
* 1 163
= 15560 3167
imp 15561 89
imp 15391 15562
imp 15563 89
imp 15564 89
all 15565
imp 15566 89
= 4252 163
imp 15568 89
all 15569
imp 15570 89
imp 15571 89
imp 15034 15572
imp 4251 15573
imp 15574 89
imp 15567 15575
imp 15576 89
imp 15577 89
imp 15354 15578
imp 15579 89
imp 15580 89
imp 15353 15581
imp 15582 89
imp 15559 15583
imp 15546 15584
imp 10917 15585
imp 10980 15586
imp 4295 15587
imp 5145 2607
= 1828 998
imp 15590 89
imp 4850 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
= 4342 17
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
imp 11538 15601
imp 4341 15602
imp 15603 89
imp 15596 15604
imp 15605 89
imp 15606 89
imp 15589 15607
imp 15608 89
imp 15609 89
imp 4835 15610
imp 15611 89
imp 7771 10974
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 15617 15143
imp 15618 89
imp 15619 89
imp 15533 15620
imp 15621 89
imp 15622 89
imp 7757 15623
imp 15624 89
= 9130 0
imp 4300 15626
imp 15090 15626
+ 1915 1713
= 184 15629
imp 15630 89
all 15631
imp 15632 89
imp 15633 4318
all 15634
all 15635
s 2713
* 15637 5
s 15638
= 374 15639
imp 15640 89
all 15641
imp 15642 89
* 1 15639
+ 15644 127
= 17 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 15643 15650
imp 15651 89
imp 15652 89
imp 15636 15653
imp 15654 89
imp 15655 89
imp 534 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
= 2750 3668
imp 15665 89
imp 15664 15666
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
= 4342 69
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
imp 15099 15676
imp 4341 15677
imp 15678 89
imp 15671 15679
imp 15680 89
imp 15681 89
imp 15628 15682
imp 15683 89
imp 15684 89
imp 15627 15685
imp 15686 89
imp 15625 15687
imp 15612 15688
imp 10980 15689
imp 11538 15690
imp 4390 15691
all 15692
imp 4395 4936
imp 11644 4936
imp 4977 4413
all 15696
all 15697
imp 15698 4996
imp 15699 89
imp 15700 89
imp 534 15701
imp 15702 89
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
= 1828 1713
imp 15710 89
imp 15709 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
= 4437 17
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
imp 11645 15721
imp 4436 15722
imp 15723 89
imp 15716 15724
imp 15725 89
imp 15726 89
imp 15695 15727
imp 15728 89
imp 15729 89
imp 15694 15730
imp 15731 89
imp 4427 15116
imp 15733 89
imp 15734 89
all 15735
imp 15736 89
imp 11538 4442
imp 4436 15738
imp 15739 89
imp 15737 15740
imp 15741 89
imp 15742 89
imp 15114 15743
imp 15744 89
imp 15745 89
imp 4396 15746
imp 15747 89
= 10643 0
imp 4395 15749
imp 15405 15749
+ 2616 965
= 184 15752
imp 15753 89
all 15754
imp 15755 89
imp 15756 4413
all 15757
all 15758
+ 1713 813
s 15760
* 15761 5
s 15762
= 374 15763
imp 15764 89
all 15765
imp 15766 89
* 1 15763
+ 15768 127
= 17 15769
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
imp 15767 15774
imp 15775 89
imp 15776 89
imp 15759 15777
imp 15778 89
imp 15779 89
imp 534 15780
imp 15781 89
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
= 2750 3158
imp 15789 89
imp 15788 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
= 4437 69
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
imp 15414 15800
imp 4436 15801
imp 15802 89
imp 15795 15803
imp 15804 89
imp 15805 89
imp 15751 15806
imp 15807 89
imp 15808 89
imp 15750 15809
imp 15810 89
imp 15748 15811
imp 15732 15812
imp 11538 15813
imp 11645 15814
imp 5018 15815
all 15816
all 15817
= 1713 0
imp 15819 89
imp 15819 1311
= 1828 1915
imp 15822 89
imp 5055 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
= 5065 17
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
imp 15820 15833
imp 5064 15834
imp 15835 89
imp 15828 15836
imp 15837 89
imp 15838 89
imp 15821 15839
imp 15840 89
imp 15841 89
imp 5024 15842
imp 15843 89
imp 5111 15187
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 11645 5070
imp 5064 15850
imp 15851 89
imp 15849 15852
imp 15853 89
imp 15854 89
imp 15185 15855
imp 15856 89
imp 15857 89
imp 5097 15858
imp 15859 89
imp 5023 2708
imp 15433 2708
imp 2717 5041
all 15863
all 15864
imp 15865 2738
imp 15866 89
imp 15867 89
imp 534 15868
imp 15869 89
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
all 15874
imp 15875 89
= 2750 7336
imp 15877 89
imp 15876 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
= 5065 69
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
imp 15442 15888
imp 5064 15889
imp 15890 89
imp 15883 15891
imp 15892 89
imp 15893 89
imp 15862 15894
imp 15895 89
imp 15896 89
imp 15861 15897
imp 15898 89
imp 15860 15899
imp 15844 15900
imp 11645 15901
imp 15820 15902
imp 5178 15903
all 15904
all 15905
all 15906
= 1915 0
imp 15908 89
imp 15908 1311
= 1828 2616
imp 15911 89
imp 5215 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
= 5225 17
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
imp 15909 15922
imp 5224 15923
imp 15924 89
imp 15917 15925
imp 15926 89
imp 15927 89
imp 15910 15928
imp 15929 89
imp 15930 89
imp 5184 15931
imp 15932 89
imp 5271 1992
imp 15934 89
imp 15935 89
all 15936
imp 15937 89
imp 15938 15499
imp 15939 89
imp 15940 89
imp 2064 15941
imp 15942 89
imp 15943 89
imp 5257 15944
imp 15945 89
imp 5183 2708
= 13049 0
imp 15948 2708
imp 2717 5201
all 15950
all 15951
imp 15952 2738
imp 15953 89
imp 15954 89
imp 534 15955
imp 15956 89
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
* 2616 353
= 2750 15964
imp 15965 89
imp 15963 15966
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
imp 15948 89
= 5225 69
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
imp 15972 15977
imp 5224 15978
imp 15979 89
imp 15971 15980
imp 15981 89
imp 15982 89
imp 15949 15983
imp 15984 89
imp 15985 89
imp 15947 15986
imp 15987 89
imp 15946 15988
imp 15933 15989
imp 1957 15990
imp 15909 15991
imp 9418 15992
all 15993
all 15994
all 15995
all 15996
= 59 4302
imp 15998 89
all 15999
imp 16000 89
= 1 4212
imp 1299 16002
imp 16001 16003
all 16004
imp 16005 89
imp 9464 16006
imp 16007 89
imp 9455 2648
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
= 9465 17
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
imp 2608 16018
imp 9464 16019
imp 16020 89
imp 16013 16021
imp 16022 89
imp 16023 89
imp 2615 16024
imp 16025 89
imp 16026 89
imp 9424 16027
imp 16028 89
imp 9546 1992
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 1957 9470
imp 9464 16035
imp 16036 89
imp 16034 16037
imp 16038 89
imp 16039 89
imp 2064 16040
imp 16041 89
imp 16042 89
imp 9532 16043
imp 16044 89
imp 9423 2708
imp 2717 9441
all 16047
all 16048
imp 16049 2738
imp 16050 89
imp 16051 89
imp 534 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 16060 2753
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
= 9465 69
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 2759 16070
imp 9464 16071
imp 16072 89
imp 16065 16073
imp 16074 89
imp 16075 89
imp 2712 16076
imp 16077 89
imp 16078 89
imp 16046 16079
imp 16080 89
imp 16045 16081
imp 16029 16082
imp 1957 16083
imp 2608 16084
imp 16008 16085
all 16086
all 16087
all 16088
all 16089
all 16090
spec 2786 820 3959
spec 16091 813 16092
spec 15997 353 16093
spec 15907 127 16094
spec 15818 17 16095
spec 15693 5 16096
spec 15588 1 16097
mp 4205 16098 3959
mp 10917 16099 3959
mp 2608 16100 3959
mp 15532 16101 3959
mp 15290 16102 3959
mp 15351 15519 16103
spec 15312 142 16104
mp 15048 16105 3959
mp 15293 3959 16106
intro 16107
gen 16108
mp 15292 3959 16109
intro 16110
dne 16111
mp 15277 3959 16112
intro 16113
gen 16114
mp 2830 3959 16115
intro 16116
dne 16117
intro 16118
intro 16119
intro 16120
gen 16121
gen 16122
gen 16123
intro 16124
intro 16125
intro 16126
gen 16127
gen 16128
gen 16129
mp 2875 15276 16130
intro 16131
imp 4087 15352
imp 10829 15352
imp 15359 4105
all 16135
all 16136
imp 16137 15380
imp 16138 89
imp 16139 89
imp 534 16140
imp 16141 89
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
all 16146
imp 16147 89
* 1 413
= 16149 3676
imp 16150 89
imp 16148 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
= 4129 413
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
imp 10838 16161
imp 4128 16162
imp 16163 89
imp 16156 16164
imp 16165 89
imp 16166 89
imp 16134 16167
imp 16168 89
imp 16169 89
imp 16133 16170
imp 16171 89
imp 5863 2648
imp 16173 89
imp 16174 89
all 16175
imp 16176 89
imp 2608 11422
imp 4128 16178
imp 16179 89
imp 16177 16180
imp 16181 89
imp 16182 89
imp 2615 16183
imp 16184 89
imp 16185 89
imp 5849 16186
imp 16187 89
imp 4210 15626
imp 15025 15626
imp 15633 4228
all 16191
all 16192
imp 16193 15653
imp 16194 89
imp 16195 89
imp 534 16196
imp 16197 89
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
* 1 379
= 16205 3167
imp 16206 89
imp 16204 16207
imp 16208 89
imp 16209 89
all 16210
imp 16211 89
= 4252 379
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
imp 15034 16217
imp 4251 16218
imp 16219 89
imp 16212 16220
imp 16221 89
imp 16222 89
imp 16190 16223
imp 16224 89
imp 16225 89
imp 16189 16226
imp 16227 89
= 4296 5
imp 16229 89
all 16230
imp 16231 89
imp 16232 3660
imp 4341 16233
spec 11911 965 11912
spec 16234 51 16235
mp 4251 3959 3959
intro 16237
intro 16238
mp 4294 3959 16239
intro 16240
dne 16241
mp 4251 16236 16242
mp 4210 16243 3959
mp 11901 11902 16244
intro 16245
dne 16246
intro 16247
mp 16189 3959 16248
= 0 3676
= 246 3167
imp 16251 89
all 16252
imp 16253 89
spec 9727 3676 9728
= 246 5155
imp 16256 89
all 16257
imp 16258 89
imp 250 16259
imp 5150 16260
spec 595 820 3959
spec 16261 813 16262
= 0 820
imp 16264 89
= 2 965
imp 16266 89
all 16267
imp 16268 89
spec 3973 820 3974
spec 112 820 3959
mp 16269 16270 16271
subst 206 0 820 3959 4071
mp 4951 3959 16273
intro 16274
mp 16265 16272 16275
mp 4956 16263 16276
= 0 813
imp 16278 89
= 2 820
imp 16280 89
all 16281
imp 16282 89
spec 3973 813 3974
spec 112 813 3959
mp 16283 16284 16285
subst 206 0 813 3959 4071
mp 4936 3959 16287
intro 16288
mp 16279 16286 16289
mp 4020 16277 16290
mp 16254 16255 16291
= 1 3167
refl 3676
law 16294
subst 16293 3676 0 3959 16295
mp 16250 16292 16296
intro 16297
mp 15025 16298 3959
intro 16299
dne 16300
intro 16301
mp 16190 3959 16302
= 12014 15366
imp 16304 89
all 16305
imp 16306 89
+ 15371 379
= 17 16308
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
imp 16307 16313
imp 16314 89
imp 16315 89
imp 16137 16316
imp 16317 89
imp 16318 89
imp 534 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
* 59 413
= 16328 3676
imp 16329 89
imp 16327 16330
imp 16331 89
spec 16210 59 3959
= 1630 15639
imp 16334 89
all 16335
imp 16336 89
+ 15644 1628
= 17 16338
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
imp 16337 16343
imp 16344 89
imp 16345 89
imp 16193 16346
imp 16347 89
imp 16348 89
imp 534 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 4807 16357
imp 12083 4318
all 16359
all 16360
s 4710
+ 16362 1
= 16363 12090
imp 16364 89
all 16365
imp 16366 89
+ 12095 4710
= 17 16368
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
imp 16367 16373
imp 16374 89
imp 16375 89
imp 16361 16376
imp 16377 89
imp 16378 89
imp 534 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 11683 16387
all 16388
= 352 2926
imp 16390 89
all 16391
imp 16392 89
+ 2931 142
= 17 16394
imp 16395 89
all 16396
imp 16397 89
imp 16398 89
imp 16393 16399
imp 16400 89
imp 16401 89
imp 4108 16402
imp 16403 89
imp 16404 89
imp 534 16405
imp 16406 89
imp 16407 89
all 16408
imp 16409 89
imp 16410 89
all 16411
imp 16412 89
+ 4089 813
= 184 16414
imp 16415 89
all 16416
imp 16417 89
imp 16418 4413
all 16419
all 16420
+ 1915 142
s 16422
* 16423 5
s 16424
= 1630 16425
imp 16426 89
all 16427
imp 16428 89
* 1 16425
+ 16430 1628
= 17 16431
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
imp 16429 16436
imp 16437 89
imp 16438 89
imp 16421 16439
imp 16440 89
imp 16441 89
imp 534 16442
imp 16443 89
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 11762 16450
all 16451
all 16452
imp 6612 16453
imp 958 5041
all 16455
all 16456
imp 16457 1036
imp 16458 89
imp 16459 89
imp 534 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 1624 5041
all 16469
all 16470
imp 16471 1648
imp 16472 89
imp 16473 89
imp 534 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16468 16482
all 16483
all 16484
imp 11683 16485
all 16486
spec 1665 965 3959
spec 16487 353 16488
spec 16454 5 16489
mp 16413 16490 3959
spec 16389 142 16491
spec 16358 1 16492
mp 5863 16493 3959
mp 16327 3959 16494
* 69 379
= 16496 1
* 12157 1828
* 2512 12157
= 16499 1
* 820 1828
* 965 12157
= 16502 4129
refl 16501
law 16504
subst 16503 1828 813 3959 16505
= 16499 12158
refl 16498
law 16508
subst 16507 12157 820 3959 16509
subst 16500 16501 3676 16506 16510
* 5 2517
* 1 16512
= 1 16499
* 1 2517
* 5 16515
* 5 11098
* 17 16517
= 16518 1
* 64 2517
spec 12163 2517 12165
* 59 2517
* 69 11098
* 1 11098
= 16523 16524
refl 16522
law 16526
subst 16525 59 64 12172 16527
= 1 16523
spec 84 2517 12182
subst 16529 16522 16516 16530 16527
subst 16519 16522 16520 16528 16531
subst 16519 16520 16513 16521 16532
* 127 1828
* 5 16534
* 142 12157
* 17 16536
= 16537 70
= 16536 1
* 5 379
= 16540 59
refl 16149
law 16542
subst 16541 413 2517 12643 16543
* 1564 17
* 12151 1
* 5 1269
= 16546 16547
spec 85 127 12164
spec 16548 17 16549
* 302 17
* 389 127
= 16552 1564
spec 12641 1 12642
refl 16551
law 16555
subst 16553 302 1564 16554 16556
= 1 16552
* 389 1
* 142 59
= 16559 16560
* 2339 1
* 353 59
= 16562 16563
all 16564
spec 86 127 3959
spec 16565 1 16566
spec 16561 17 16567
subst 16558 16551 16534 16568 16556
subst 16539 16551 16545 16557 16569
subst 16539 16545 16149 16550 16570
subst 16539 16149 16515 16544 16571
refl 16535
law 16573
subst 16538 16534 16515 16572 16574
* 2512 1
* 17 1269
= 16576 16577
spec 12180 127 12181
spec 16578 1828 16579
subst 16500 16535 16516 16575 16580
subst 16500 16516 16513 16533 16581
subst 16514 16498 16513 16582 16509
* 64 413
* 12147 379
= 16585 12161
refl 16584
law 16587
subst 16586 413 2517 12643 16588
= 16496 16205
refl 16328
law 16591
subst 16590 59 64 12172 16592
subst 16497 16584 16520 16589 16593
subst 16497 16520 16513 16521 16594
subst 16497 16513 16498 16583 16595
subst 16497 16498 3676 16511 16596
mp 16329 16495 16597
intro 16598
mp 16332 16333 16599
intro 16600
mp 16212 3959 16601
= 4252 142
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
= 4342 353
imp 16608 89
all 16609
imp 16610 89
imp 16611 89
= 4342 2339
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 4347 16617
imp 16612 16618
imp 4390 16619
imp 4442 15800
imp 15721 16621
imp 5018 16622
all 16623
spec 2590 965 3959
spec 16624 127 16625
spec 16620 17 16626
mp 4295 16627 3959
= 3314 965
imp 16629 89
imp 6612 16630
imp 16631 89
imp 16632 89
all 16633
imp 16634 89
imp 10980 16607
imp 4251 16636
imp 16637 89
imp 16635 16638
imp 16639 89
imp 16640 89
imp 7010 16641
imp 16642 89
imp 16643 89
imp 6598 16644
imp 16645 89
imp 5145 4936
imp 6692 15116
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
imp 16652 15124
imp 16653 89
imp 16654 89
imp 16647 16655
imp 16656 89
imp 16657 89
imp 6677 16658
imp 16659 89
imp 16660 15123
imp 11644 320
imp 8148 15187
imp 16663 89
imp 16664 89
all 16665
imp 16666 89
imp 16667 15195
imp 16668 89
imp 16669 89
imp 16662 16670
imp 16671 89
imp 16672 89
imp 8132 16673
imp 16674 89
imp 16675 15194
all 16676
imp 8880 1258
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
imp 1268 5070
imp 5064 16683
imp 16684 89
imp 16682 16685
imp 16686 89
imp 16687 89
imp 408 16688
imp 16689 89
imp 16690 89
imp 8866 16691
imp 16692 89
imp 16693 16684
all 16694
all 16695
spec 1868 965 3959
spec 16696 820 16697
spec 16677 353 16698
spec 16661 127 16699
mp 16646 16700 3959
mp 4251 16701 16242
mp 10980 16702 3959
mp 16607 16628 16703
imp 4807 14031
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
imp 10917 11471
imp 4251 16710
imp 16711 89
imp 16709 16712
imp 16713 89
imp 16714 89
imp 6997 16715
imp 16716 89
imp 16717 89
imp 4793 16718
imp 16719 89
imp 4850 10974
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16725 15143
imp 16726 89
imp 16727 89
imp 7010 16728
imp 16729 89
imp 16730 89
imp 4835 16731
imp 16732 89
imp 16733 15142
imp 8148 15116
imp 16735 89
imp 16736 89
all 16737
imp 16738 89
imp 16739 15740
imp 16740 89
imp 16741 89
imp 7039 16742
imp 16743 89
imp 16744 89
imp 8132 16745
imp 16746 89
imp 16747 15739
all 16748
spec 16696 813 16697
spec 16749 142 16750
spec 16734 17 16751
mp 16720 16752 3959
mp 4251 16753 16242
mp 10917 16754 3959
mp 11471 16704 16755
intro 16756
intro 16757
mp 16219 16602 16758
intro 16759
mp 16222 16303 16760
intro 16761
mp 16225 16249 16762
intro 16763
intro 16764
mp 2647 3959 3959
intro 16766
intro 16767
mp 16173 3959 16768
intro 16769
dne 16770
mp 2647 16765 16771
intro 16772
mp 5863 3959 3959
intro 16774
intro 16775
mp 16173 3959 16776
intro 16777
dne 16778
mp 5863 16773 16779
intro 16780
mp 16174 16781 3959
mp 16228 3959 16782
intro 16783
gen 16784
mp 16176 3959 16785
intro 16786
dne 16787
intro 16788
mp 16179 3959 3959
intro 16790
intro 16791
mp 16181 3959 16792
intro 16793
dne 16794
mp 16179 16789 16795
intro 16796
mp 16177 3959 3959
intro 16798
intro 16799
mp 16181 3959 16800
intro 16801
dne 16802
mp 16177 16797 16803
intro 16804
mp 16182 3959 3959
intro 16806
intro 16807
mp 16184 3959 16808
intro 16809
dne 16810
mp 16182 16805 16811
intro 16812
mp 2615 3959 3959
intro 16814
intro 16815
mp 16184 3959 16816
intro 16817
dne 16818
mp 2615 16813 16819
intro 16820
mp 16185 3959 3959
intro 16822
intro 16823
mp 16187 3959 16824
intro 16825
dne 16826
mp 16185 16821 16827
intro 16828
mp 5849 3959 3959
intro 16830
intro 16831
mp 16187 3959 16832
intro 16833
dne 16834
mp 5849 16829 16835
intro 16836
mp 16188 16837 3959
intro 16838
mp 2649 3959 16768
intro 16840
dne 16841
mp 2647 16839 16842
intro 16843
mp 2646 3959 3959
intro 16845
intro 16846
mp 2649 3959 16847
intro 16848
dne 16849
mp 2646 16844 16850
intro 16851
mp 2650 16852 3959
mp 16172 3959 16853
intro 16854
gen 16855
mp 2652 3959 16856
intro 16857
dne 16858
intro 16859
mp 2661 3959 3959
intro 16861
intro 16862
mp 2663 3959 16863
intro 16864
dne 16865
mp 2661 16860 16866
intro 16867
mp 2653 3959 3959
intro 16869
intro 16870
mp 2663 3959 16871
intro 16872
dne 16873
mp 2653 16868 16874
intro 16875
mp 2664 3959 3959
intro 16877
intro 16878
mp 2666 3959 16879
intro 16880
dne 16881
mp 2664 16876 16882
intro 16883
mp 2666 3959 16816
intro 16885
dne 16886
mp 2615 16884 16887
intro 16888
mp 2667 3959 3959
intro 16890
intro 16891
mp 2669 3959 16892
intro 16893
dne 16894
mp 2667 16889 16895
intro 16896
mp 2614 3959 3959
intro 16898
intro 16899
mp 2669 3959 16900
intro 16901
dne 16902
mp 2614 16897 16903
intro 16904
mp 2670 16905 3959
intro 16906
intro 16907
intro 16908
intro 16909
intro 16910
gen 16911
gen 16912
gen 16913
gen 16914
gen 16915
gen 16916
gen 16917
mp 2787 16132 16918
intro 16919
imp 604 1358
imp 1358 604
imp 16922 89
imp 16921 16923
imp 798 2556
all 16925
imp 685 1298
imp 623 16927
all 16928
= 59 161
imp 16930 89
all 16931
imp 16932 89
imp 16933 623
imp 623 16933
imp 16935 89
imp 16934 16936
imp 16937 89
imp 16929 16938
all 16939
spec 2582 5 3959
spec 16940 1 16941
spec 2580 17 16942
mp 2196 3959 3959
intro 16944
intro 16945
mp 2198 3959 16946
intro 16947
dne 16948
spec 2195 1 16949
mp 798 16950 3959
mp 1299 16951 3959
subst 798 1 127 16952 3959
mp 2396 3959 16953
intro 16954
dne 16955
intro 16956
intro 16957
gen 16958
mp 16926 16943 16959
mp 16921 3959 3959
intro 16961
intro 16962
mp 16924 16960 16963
intro 16964
dne 16965
mp 604 16966 3959
mp 1358 3959 16967
intro 16968
intro 16969
intro 16970
intro 16971
gen 16972
gen 16973
gen 16974
mp 2591 16920 16975
intro 16976
imp 2521 623
imp 623 2521
imp 16979 89
imp 16978 16980
= 59 11098
imp 16982 89
all 16983
imp 16984 89
imp 16985 725
imp 725 16985
imp 16987 89
imp 16986 16988
imp 16989 89
imp 16929 16990
imp 16933 798
imp 798 16933
imp 16993 89
imp 16992 16994
imp 16995 89
imp 2558 16996
all 16997
spec 2570 5 3959
spec 16998 17 16999
spec 16991 1 17000
mp 2574 17001 3959
mp 16978 3959 3959
intro 17003
intro 17004
mp 16981 17002 17005
intro 17006
dne 17007
= 302 1564
spec 66 17 3959
spec 17009 5 17010
subst 1488 69 12147 17011 3959
mp 2521 17008 17012
intro 17013
mp 2575 3959 17014
= 1 413
subst 17016 69 12147 17011 13782
= 70 163
imp 17018 89
all 17019
imp 17020 89
imp 13887 17021
spec 607 1 3959
spec 606 5 17023
spec 17022 17 17024
mp 623 17025 3959
subst 1488 12147 69 17017 17026
intro 17027
mp 2576 17015 17028
intro 17029
intro 17030
gen 17031
gen 17032
gen 17033
mp 2583 16977 17034
intro 17035
= 59 163
imp 17037 89
all 17038
imp 17039 89
imp 725 2543
imp 623 17041
all 17042
imp 17043 89
imp 2539 17044
imp 17045 89
imp 17046 89
imp 97 17047
imp 17048 89
= 55 127
imp 17050 89
all 17051
imp 17052 89
imp 798 2543
imp 725 17054
all 17055
imp 17056 89
imp 17053 17057
imp 17058 89
imp 17059 89
imp 2539 17060
imp 17061 89
= 59 379
imp 17063 89
all 17064
imp 17065 89
* 142 51
= 59 17067
imp 17068 89
all 17069
imp 17070 89
imp 17066 17071
imp 16933 17072
imp 17062 17073
= 55 142
imp 17075 89
all 17076
imp 17077 89
imp 685 2543
imp 798 17079
all 17080
imp 17081 89
imp 17078 17082
imp 17083 89
imp 17084 89
imp 17053 17085
imp 17086 89
= 59 10421
imp 17088 89
all 17089
imp 17090 89
imp 2516 17091
imp 2521 17092
imp 17087 17093
all 17094
imp 2497 798
imp 685 17096
all 17097
imp 17098 89
imp 2489 17099
imp 17100 89
imp 17101 89
imp 2493 17102
imp 17103 89
imp 2511 2521
imp 2516 17105
imp 17104 17106
all 17107
all 17108
spec 2528 1 3959
spec 2527 5 17110
spec 17109 51 17111
spec 17095 17 17112
spec 17074 1 17113
spec 2554 1 3959
spec 2553 5 17115
mp 2558 17116 3959
mp 17049 17114 17117
= 1828 70
spec 17038 17 3959
spec 17009 1 17010
subst 13859 70 1828 17121 13856
mp 17119 17120 17122
intro 17123
mp 17040 17118 17124
mp 2562 17125 3959
subst 1488 10421 17 10427 17126
intro 17127
mp 2563 3959 17128
= 70 142
imp 17130 89
all 17131
imp 17132 89
= 70 389
imp 17134 89
all 17135
imp 17136 89
imp 17133 17137
spec 606 17 17023
spec 17138 5 17139
mp 725 17140 3959
intro 17141
mp 2564 17129 17142
intro 17143
intro 17144
gen 17145
gen 17146
gen 17147
mp 2571 17036 17148
intro 17149
spec 97 5 3959
mp 2539 3959 17151
mp 97 3959 6193
spec 2531 1 3959
spec 2530 51 17154
spec 16925 1 3959
mp 725 17156 3959
mp 623 17157 3959
mp 1298 17155 17158
intro 17159
intro 17160
gen 17161
mp 2546 17153 17162
intro 17163
mp 2549 17152 17164
intro 17165
intro 17166
gen 17167
gen 17168
mp 2555 17150 17169
intro 17170
spec 92 5 3959
subst 1358 5 1 3959 17172
intro 17173
gen 17174
gen 17175
mp 2532 17171 17176
intro 17177
= 59 10884
imp 17179 89
all 17180
imp 17181 89
= 59 1171
imp 17183 89
all 17184
imp 17185 89
= 59 10887
imp 17187 89
all 17188
imp 17189 89
= 59 3410
imp 17191 89
all 17192
imp 17193 89
imp 17194 623
imp 17190 17195
all 17196
imp 17197 89
imp 17186 17198
imp 17199 89
imp 17200 89
imp 17182 17201
imp 17202 89
imp 17203 89
all 17204
* 353 965
= 59 17206
imp 17207 89
all 17208
imp 17209 89
imp 17210 2291
all 17211
imp 17212 89
imp 623 17213
imp 17214 89
imp 17215 89
imp 17190 17216
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
spec 2480 12151 3959
spec 17221 12157 17222
= 70 11098
imp 17224 89
all 17225
imp 17226 89
= 302 1171
imp 17228 89
all 17229
imp 17230 89
= 302 10884
imp 17232 89
all 17233
imp 17234 89
mp 17200 3959 3959
intro 17236
intro 17237
mp 17202 3959 17238
intro 17239
dne 17240
mp 17197 3959 3959
intro 17242
intro 17243
mp 17199 17241 17244
intro 17245
dne 17246
spec 17196 17 17247
= 2507 2507
spec 17233 353 3959
refl 2507
law 17251
mp 17249 17250 17252
intro 17253
mp 17235 17248 17254
= 2512 2512
spec 17229 142 3959
refl 2512
law 17258
mp 17256 17257 17259
intro 17260
mp 17231 17255 17261
* 142 353
= 302 17263
imp 17264 89
all 17265
imp 17266 89
= 70 17263
imp 17268 89
all 17269
imp 17270 89
imp 1358 1273
imp 2396 17272
imp 1488 1750
imp 1839 17274
all 17275
spec 1492 17 3959
spec 17276 5 17277
spec 17273 11098 17278
= 302 3410
imp 17280 89
all 17281
imp 17282 89
= 302 10887
imp 17284 89
all 17285
imp 17286 89
= 59 11139
imp 17288 89
all 17289
imp 17290 89
imp 17291 725
imp 17210 17292
= 70 3410
imp 17294 89
all 17295
imp 17296 89
all 17293
imp 17298 89
imp 17297 17299
= 70 10887
imp 17301 89
all 17302
imp 17303 89
imp 17300 89
imp 17305 89
imp 17304 17306
mp 17305 3959 3959
intro 17308
intro 17309
mp 17307 3959 17310
intro 17311
dne 17312
mp 17298 3959 3959
intro 17314
intro 17315
mp 17300 17313 17316
intro 17317
dne 17318
spec 17293 17 17319
mp 17287 17320 3959
mp 17283 17321 3959
mp 600 17279 17322
= 59 13546
imp 17324 89
all 17325
imp 17326 89
* 4695 1
= 17328 2339
imp 17329 89
all 17330
imp 17331 89
imp 1488 17332
* 4760 1
= 17334 4664
imp 17335 89
all 17336
imp 17337 89
imp 1488 17338
all 17339
spec 2484 127 3959
spec 17340 1 17341
spec 17333 142 17342
imp 2879 2497
imp 2599 17344
= 1746 813
imp 17346 89
all 17347
imp 17348 89
all 17345
imp 17350 89
imp 17349 17351
= 1746 820
imp 17353 89
all 17354
imp 17355 89
imp 17352 89
imp 17357 89
imp 17356 17358
mp 17357 3959 3959
intro 17360
intro 17361
mp 17359 3959 17362
intro 17363
dne 17364
mp 17350 3959 3959
intro 17366
intro 17367
mp 17352 17365 17368
intro 17369
dne 17370
spec 17345 1 17371
= 16559 10887
imp 17373 89
all 17374
imp 17375 89
imp 17332 1488
imp 1957 17377
imp 17338 1488
imp 2608 17379
all 17380
spec 1707 127 3959
spec 17381 1 17382
spec 17378 813 17383
mp 1354 17384 3959
= 1 389
refl 302
law 17387
subst 17386 302 5 3959 17388
mp 17304 3959 3959
intro 17390
intro 17391
mp 17307 3959 17392
intro 17393
dne 17394
subst 17210 5 302 17389 17395
mp 17376 17385 17396
mp 2879 17372 17397
= 16559 3410
imp 17399 89
all 17400
imp 17401 89
spec 17378 353 17383
mp 1354 17403 3959
mp 17297 3959 3959
intro 17405
intro 17406
mp 17300 17313 17407
intro 17408
dne 17409
subst 17291 5 302 17389 17410
mp 17402 17404 17411
mp 2497 17398 17412
mp 685 17343 17413
subst 17327 302 5 3959 17414
mp 17271 17323 17415
mp 17267 3959 17416
intro 17417
gen 17418
mp 1357 17262 17419
intro 17420
dne 17421
mp 17227 3959 17422
intro 17423
gen 17424
mp 17205 17223 17425
intro 17426
dne 17427
mp 2521 3959 17428
intro 17429
= 1 2517
= 1564 0
spec 49 17 3959
subst 17432 0 5 4002 17433
refl 12147
law 17435
subst 17431 12147 0 17434 17436
spec 102 1 3959
subst 1488 0 12147 17437 17438
mp 2521 3959 17439
intro 17440
mp 1448 17430 17441
intro 17442
dne 17443
intro 17444
intro 17445
intro 17446
gen 17447
gen 17448
gen 17449
gen 17450
gen 17451
mp 2529 17178 17452
intro 17453
* 379 1
= 17455 161
imp 17456 89
all 17457
imp 17458 89
spec 17457 1 3959
* 379 5
= 17461 1
* 127 70
* 142 163
= 17464 1269
refl 17463
law 17466
subst 17465 70 5 3959 17467
= 1 17464
= 17464 1
subst 17465 70 1828 17121 17467
subst 17470 16534 16515 16572 17471
subst 17469 17463 16515 17472 17467
* 2517 1
* 11098 5
= 17475 1
* 17 1564
* 127 12151
= 17478 1
* 1828 127
* 12157 1
* 5 302
= 17481 17482
spec 85 17 12164
spec 17483 127 17484
* 70 127
* 163 142
= 17487 3314
refl 17486
law 17489
subst 17488 70 1828 17121 17490
= 1 17487
all 16561
spec 86 17 3959
spec 17493 1 17494
spec 12179 127 17495
subst 17492 17486 17477 17496 17490
subst 17479 17486 17480 17491 17497
subst 17479 17480 16515 17485 17498
* 17 302
* 127 389
= 17501 302
refl 17500
law 17503
subst 17502 302 1564 16554 17504
* 11098 1
* 127 1269
= 17506 17507
spec 17493 127 17494
spec 17508 1 17509
subst 17476 17500 17477 17505 17510
subst 17476 17477 16515 17499 17511
= 17461 64
refl 1699
law 17514
subst 17513 413 2517 12643 17515
subst 17462 17474 16515 17512 17516
subst 17462 16515 17463 17473 17517
subst 17462 17463 163 17468 17518
mp 1700 17460 17519
intro 17520
mp 17459 3959 17521
intro 17522
gen 17523
mp 1487 3959 17524
intro 17525
dne 17526
intro 17527
gen 17528
gen 17529
gen 17530
mp 2485 17454 17531
intro 17532
imp 12984 89
all 17534
imp 17535 89
imp 685 2291
all 17537
imp 17538 89
imp 623 17539
imp 17540 89
imp 17541 89
imp 798 17542
imp 17543 89
imp 17544 89
all 17545
imp 17546 89
imp 17536 17547
= 25 142
imp 17549 89
all 17550
imp 17551 89
imp 17552 2475
all 17553
spec 2478 5 3959
spec 17554 5 17555
spec 17548 1 17556
mp 5594 17557 5634
gen 17558
gen 17559
mp 2481 17533 17560
intro 17561
= 25 258
imp 17563 89
all 17564
imp 17565 89
imp 17566 2475
all 17567
all 17568
imp 2478 17569
all 17570
= 25 0
imp 17572 89
all 17573
imp 17574 89
imp 17575 2475
all 17576
all 17577
ind 2478
imp 725 2281
all 17580
imp 17581 89
imp 92 17582
imp 17583 89
imp 17584 89
imp 623 17585
imp 17586 89
spec 2473 1 3959
= 70 17
imp 17589 89
all 17590
imp 17591 89
imp 725 725
imp 623 17593
all 17594
imp 17595 89
imp 17592 17596
imp 17597 89
imp 17598 89
imp 1488 17599
imp 17600 89
spec 2279 5 3959
mp 17575 17602 3959
subst 321 5 0 17603 4001
spec 2289 1 3959
subst 17601 0 5 17604 17605
mp 17587 17588 17606
intro 17607
intro 17608
gen 17609
gen 17610
mp 17578 17579 17611
imp 295 3661
= 303 17
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
imp 280 17618
imp 17619 89
imp 301 17620
imp 17621 89
imp 17613 17622
imp 17623 89
imp 17624 89
all 17625
spec 346 1 3959
spec 345 5 17627
imp 2466 89
all 17629
imp 17630 89
imp 2422 89
all 17632
= 25 353
imp 17634 89
all 17635
imp 17636 89
imp 17637 2475
= 25 813
imp 17639 89
all 17640
imp 17641 89
imp 17642 2475
all 17643
spec 17644 1 3959
spec 17638 17 17645
= 7 351
imp 17647 89
all 17648
imp 17649 89
spec 506 1 3959
spec 505 127 17651
= 128 351
imp 17653 89
all 17654
imp 17655 89
spec 13746 258 13747
mp 17621 3959 3959
intro 17658
intro 17659
mp 17623 3959 17660
intro 17661
dne 17662
= 0 17
imp 17664 89
spec 3973 17 3974
spec 112 17 3959
mp 5904 17666 17667
subst 206 0 17 3959 4071
mp 295 3959 17669
intro 17670
mp 17665 17668 17671
mp 301 17663 17672
mp 280 3959 3959
intro 17674
intro 17675
mp 17619 17673 17676
intro 17677
dne 17678
mp 280 17657 17679
mp 17656 17680 3959
mp 17650 17652 17681
mp 681 17646 17682
imp 2497 2406
all 17684
imp 17685 89
imp 798 17686
imp 17687 89
imp 17688 89
imp 685 17689
imp 17690 89
imp 17691 89
all 17692
imp 17693 89
spec 17692 1 3959
= 17 127
imp 1913 17696
+ 1746 127
= 17698 142
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
imp 378 17703
imp 17704 89
imp 8957 17705
imp 17706 89
imp 17697 17707
imp 17708 89
imp 2497 623
imp 798 17710
all 17711
imp 17712 89
imp 685 17713
imp 17714 89
imp 17715 89
imp 725 17716
imp 17717 89
imp 17718 17691
imp 17709 17719
= 5 142
imp 2607 17721
+ 1958 17
= 17723 353
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
imp 958 17728
imp 17729 89
imp 4011 17730
imp 17731 89
imp 17722 17732
imp 17733 89
imp 2879 623
imp 725 17735
all 17736
imp 17737 89
imp 2497 17738
imp 17739 89
imp 17740 89
imp 623 17741
imp 17742 89
imp 2879 17710
all 17744
imp 17745 89
imp 685 17746
imp 17747 89
imp 17748 89
imp 2497 17749
imp 17750 89
imp 17743 17751
imp 17734 17752
all 17753
imp 4936 2441
= 6957 127
imp 17756 89
all 17757
imp 17758 89
imp 17759 89
imp 1210 17760
imp 17761 89
imp 4020 17762
imp 17763 89
imp 17755 17764
imp 17765 89
imp 2599 623
imp 725 17767
all 17768
imp 17769 89
imp 2879 17770
imp 17771 89
imp 17772 89
imp 623 17773
imp 17774 89
imp 2599 2300
all 17776
imp 17777 89
imp 725 17778
imp 17779 89
imp 17780 89
imp 2879 17781
imp 17782 89
imp 17775 17783
imp 17766 17784
all 17785
all 17786
spec 2471 127 3959
spec 17787 17 17788
spec 17754 5 17789
spec 17720 1 17790
mp 2458 17791 3959
mp 2422 17792 3959
mp 2466 17695 17793
intro 17794
mp 17694 3959 17795
intro 17796
gen 17797
mp 17633 17683 17798
intro 17799
dne 17800
mp 17631 3959 17801
intro 17802
gen 17803
mp 17626 17628 17804
intro 17805
dne 17806
mp 2475 3959 17807
intro 17808
subst 17601 0 5 4002 17605
mp 17587 17588 17810
intro 17811
mp 2475 3959 17812
intro 17813
mp 1448 17809 17814
intro 17815
dne 17816
intro 17817
gen 17818
gen 17819
intro 17820
gen 17821
mp 17571 17612 17822
mp 2479 17562 17823
intro 17824
imp 685 17710
all 17826
imp 17827 89
imp 685 17828
imp 17829 89
imp 17830 89
imp 798 17831
imp 17832 89
imp 17833 17691
imp 2497 2291
all 17835
imp 17836 89
imp 623 17837
imp 17838 89
imp 17839 89
imp 685 17840
imp 17841 89
imp 725 17710
all 17843
imp 17844 89
imp 685 17845
imp 17846 89
imp 17847 89
imp 623 17848
imp 17849 89
imp 17842 17850
all 17851
spec 2311 17 3959
spec 17852 127 17853
spec 17834 1 17854
+ 142 1746
= 2349 17856
imp 17857 89
all 17858
imp 17859 89
imp 17860 89
all 17861
imp 17862 89
+ 142 4664
+ 353 1958
= 17864 17865
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17718 17833
imp 17872 17873
+ 353 5348
+ 127 2654
= 17875 17876
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
all 17881
imp 17882 89
imp 685 17735
all 17884
imp 17885 89
imp 2497 17886
imp 17887 89
imp 17888 89
imp 798 17889
imp 17890 89
imp 17891 17743
imp 17883 17892
all 17893
+ 142 4961
+ 127 4129
= 17895 17896
imp 17897 89
all 17898
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
imp 798 17767
all 17904
imp 17905 89
imp 2879 17906
imp 17907 89
imp 17908 89
imp 725 17909
imp 17910 89
imp 17911 17775
imp 17903 17912
all 17913
all 17914
spec 2427 127 3959
spec 17915 5 17916
spec 17894 17 17917
spec 17874 1 17918
imp 1913 296
+ 1746 5
= 17921 142
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
imp 388 17926
imp 17927 89
imp 8957 17928
imp 17929 89
imp 17920 17930
imp 17931 89
+ 17 4664
= 17933 17865
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
all 17938
imp 17939 89
imp 17932 17940
imp 320 2193
= 331 353
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
imp 330 17947
imp 17948 89
imp 326 17949
imp 17950 89
imp 17942 17951
imp 17952 89
+ 813 302
= 2327 17954
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
imp 17953 17961
all 17962
spec 2439 17 3959
spec 17963 127 17964
spec 17941 5 17965
mp 2458 17966 3959
mp 17863 17919 17967
mp 2422 17968 3959
mp 2414 17855 17969
intro 17970
intro 17971
gen 17972
gen 17973
gen 17974
gen 17975
mp 2472 17825 17976
intro 17977
imp 412 478
imp 17979 89
imp 17980 89
all 17981
imp 17982 89
imp 301 17983
imp 17984 89
imp 3760 17985
imp 17986 89
imp 17987 89
all 17988
imp 3889 89
all 17990
imp 17991 89
spec 516 17 3959
spec 17992 5 17993
+ 353 1269
= 2371 17995
imp 17996 89
all 17997
imp 17998 89
imp 17999 89
all 18000
imp 18001 89
spec 18000 1 3959
+ 5 70
+ 127 7322
= 18004 18005
spec 2431 0 3959
= 2327 1
+ 163 17
= 18009 1
* 127 0
+ 142 18011
= 1 18012
= 18012 1
add0 127
law 18015
= 18012 143
refl 18005
law 18018
subst 18017 7322 0 7324 18019
subst 18014 10523 127 18016 18020
subst 18013 18005 127 18021 18019
= 5 127
imp 295 18023
+ 302 17
= 18025 142
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
imp 1015 18030
imp 18031 89
imp 301 18032
imp 18033 89
imp 18024 18034
imp 18035 89
= 162 353
imp 18037 89
imp 388 18038
imp 18039 89
imp 18040 89
all 18041
imp 18042 89
imp 677 18043
imp 18044 89
imp 1312 18045
imp 18046 89
imp 1311 2193
+ 1269 5
= 18049 353
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
imp 412 18054
imp 18055 89
imp 677 18056
imp 18057 89
imp 18048 18058
imp 18059 89
imp 18060 477
imp 18047 18061
= 4696 813
imp 18063 89
imp 6274 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 8957 18069
imp 18070 89
imp 1976 18071
imp 18072 89
imp 1913 2952
= 17921 813
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
imp 388 18079
imp 18080 89
imp 8957 18081
imp 18082 89
imp 18074 18083
imp 18084 89
imp 18085 391
imp 18073 18086
all 18087
= 414 820
imp 18089 89
imp 412 18090
imp 18091 89
imp 18092 89
all 18093
imp 18094 89
imp 301 18095
imp 18096 89
imp 408 18097
imp 18098 89
imp 295 2880
= 303 820
imp 18101 89
all 18102
imp 18103 89
imp 18104 89
imp 280 18105
imp 18106 89
imp 301 18107
imp 18108 89
imp 18100 18109
imp 18110 89
imp 18111 5651
imp 18099 18112
all 18113
all 18114
spec 437 127 3959
spec 18115 17 18116
spec 18088 1 18117
spec 18062 5 18118
mp 17987 18119 3959
mp 18036 18120 3959
subst 18010 127 18005 18022 18121
+ 1828 5
= 1 18009
= 18009 42
refl 331
law 18126
subst 18125 70 1828 17121 18127
subst 18124 331 18123 18128 18127
+ 5 1828
spec 5530 1828 5531
= 2327 25
refl 18004
law 18133
subst 18132 70 1828 17121 18134
subst 18008 18130 18123 18131 18135
subst 18008 18123 331 18129 18136
subst 18008 331 18005 18122 18137
mp 18006 18007 18138
intro 18139
mp 2433 18003 18140
intro 18141
mp 18002 3959 18142
intro 18143
gen 18144
mp 17989 17994 18145
intro 18146
dne 18147
intro 18148
gen 18149
gen 18150
gen 18151
mp 2440 17978 18152
intro 18153
+ 127 69
+ 0 70
= 18155 18156
imp 18157 89
all 18158
imp 18159 89
imp 18160 89
all 18161
imp 18162 89
spec 2337 1 3959
spec 2336 5 18164
+ 142 69
= 18166 18156
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
all 18171
imp 18172 89
+ 142 70
= 18155 18174
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
+ 142 163
+ 353 302
= 18182 18183
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
+ 353 163
+ 17 302
= 18191 18192
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
all 18197
imp 18198 89
= 18182 18192
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
imp 18199 18206
imp 18190 18207
+ 353 389
= 18209 2381
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
all 18214
imp 18215 89
= 18209 2372
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
imp 2379 18223
imp 18216 18224
all 18225
spec 2369 1 3959
spec 2368 5 18227
spec 18226 17 18228
spec 18208 0 18229
+ 127 70
= 18166 18231
imp 18232 89
all 18233
imp 18234 89
imp 18235 89
all 18236
imp 18237 89
= 2327 18183
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 18199 18245
spec 2391 1 3959
spec 2390 17 18247
spec 18246 5 18248
= 70 353
imp 18250 89
all 18251
imp 18252 89
+ 353 4664
+ 17 1958
= 18254 18255
imp 18256 89
all 18257
imp 18258 89
imp 18259 89
all 18260
imp 18261 89
imp 18262 18199
imp 18253 18263
= 302 813
imp 18265 89
all 18266
imp 18267 89
+ 127 5348
+ 17 2654
= 18269 18270
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
all 18275
imp 18276 89
imp 18277 2379
imp 18268 18278
all 18279
spec 2401 1 3959
spec 2400 127 18281
spec 18280 17 18282
spec 18264 5 18283
mp 2411 3959 3959
intro 18285
intro 18286
mp 2413 3959 18287
intro 18288
dne 18289
mp 798 3959 3959
intro 18291
intro 18292
mp 2410 18290 18293
intro 18294
dne 18295
mp 798 18284 18296
mp 2348 18297 3959
mp 18238 18249 18298
mp 18181 18230 18299
spec 2404 1 3959
spec 2403 17 18301
mp 725 3959 3959
intro 18303
intro 18304
mp 2413 3959 18305
intro 18306
dne 18307
mp 725 18302 18308
mp 18173 18300 18309
mp 18163 18165 18310
mp 623 3959 18311
mp 798 3959 18296
imp 2497 725
imp 685 18314
all 18315
imp 18316 89
imp 18253 18317
imp 18318 89
imp 18319 89
imp 17133 18320
mp 18319 3959 3959
intro 18322
intro 18323
mp 18321 3959 18324
intro 18325
dne 18326
mp 18316 3959 3959
intro 18328
intro 18329
mp 18318 18327 18330
intro 18331
dne 18332
spec 18315 1 18333
+ 353 69
= 18335 18156
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
spec 2336 127 18164
= 18335 18174
imp 18344 89
all 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
+ 813 163
= 18351 18183
imp 18352 89
all 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
= 18351 18192
imp 18359 89
all 18360
imp 18361 89
imp 18362 89
all 18363
imp 18364 89
imp 18199 18365
imp 18358 18366
+ 820 389
= 18368 2381
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
= 18368 2372
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
imp 2379 18382
imp 18375 18383
all 18384
spec 2368 127 18227
spec 18385 17 18386
spec 18367 0 18387
+ 353 70
= 18166 18389
imp 18390 89
all 18391
imp 18392 89
imp 18393 89
all 18394
imp 18395 89
spec 18246 127 18248
= 70 813
imp 18398 89
all 18399
imp 18400 89
= 17875 18270
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
imp 18408 18199
imp 18401 18409
= 302 820
imp 18411 89
all 18412
imp 18413 89
+ 127 4961
+ 17 4129
= 18415 18416
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
all 18421
imp 18422 89
imp 18423 2379
imp 18414 18424
all 18425
spec 2400 142 18281
spec 18426 17 18427
spec 18410 127 18428
mp 685 18429 3959
+ 142 1958
= 18254 18431
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
all 18436
imp 18437 89
+ 813 5348
= 18439 18270
imp 18440 89
all 18441
imp 18442 89
imp 18443 89
all 18444
imp 18445 89
+ 17 5348
+ 813 2654
= 18447 18448
imp 18449 89
all 18450
imp 18451 89
imp 18452 89
all 18453
imp 18454 89
imp 18446 18455
+ 17 4961
= 18457 17896
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
all 18462
imp 18463 89
imp 18423 18464
all 18465
spec 2391 142 3959
spec 18466 127 18467
spec 18456 17 18468
mp 18438 18469 3959
mp 17872 18430 18470
mp 18396 18397 18471
mp 18350 18388 18472
mp 725 18302 3959
mp 18173 18473 18474
mp 18342 18343 18475
mp 798 18334 18476
mp 685 18477 3959
intro 18478
intro 18479
gen 18480
mp 2416 18313 18481
intro 18482
mp 2419 18312 18483
intro 18484
intro 18485
intro 18486
gen 18487
gen 18488
gen 18489
gen 18490
mp 2428 18154 18491
intro 18492
+ 0 1269
= 2371 18494
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
all 18499
imp 18500 89
+ 17 18011
= 18502 2328
imp 18503 89
all 18504
imp 18505 89
spec 18499 0 3959
+ 5 7322
= 18508 18156
spec 18504 1 3959
= 18502 1
+ 0 163
= 1 18512
= 18512 1
+ 0 1828
spec 3 1828 3959
= 18512 2
refl 18156
law 18518
subst 18517 70 1828 17121 18519
subst 18514 18515 1828 18516 18520
subst 18513 18156 1828 18521 18519
subst 13847 1828 18156 18522 17121
subst 396 70 18156 18523 13860
= 18502 25
refl 18508
law 18526
subst 18525 7322 0 7324 18527
subst 18511 5536 5 5542 18528
subst 18511 5 18156 18524 18529
mp 18509 18510 18530
intro 18531
mp 18506 18507 18532
intro 18533
mp 18501 3959 18534
intro 18535
gen 18536
mp 1487 3959 18537
intro 18538
dne 18539
intro 18540
gen 18541
gen 18542
mp 2405 18493 18543
intro 18544
+ 127 1958
= 17864 18546
imp 18547 89
all 18548
imp 18549 89
imp 18550 89
all 18551
imp 18552 89
+ 142 2654
= 17875 18554
imp 18555 89
all 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
+ 813 4961
+ 353 4129
= 18562 18563
imp 18564 89
all 18565
imp 18566 89
imp 18567 89
all 18568
imp 18569 89
* 820 413
+ 353 18571
= 18572 18554
imp 18573 89
all 18574
imp 18575 89
spec 18568 69 3959
* 813 69
+ 142 18578
* 813 70
+ 127 18580
= 18579 18581
spec 18574 70 3959
= 18572 1
* 4760 5
+ 142 18585
* 4771 17
+ 353 18587
= 18588 1
+ 353 4760
= 18590 1
= 17864 1
+ 127 17334
* 4771 5
+ 142 18594
= 18595 1
* 1 10351
+ 18597 127
* 820 163
+ 142 18599
= 1 18600
= 18600 1
+ 127 18597
spec 9832 18597 9833
= 18600 143
= 18599 1
* 813 1828
* 820 12157
= 18608 1
* 1 4760
* 5 4771
= 18611 59
spec 13606 17 13607
refl 18610
law 18614
subst 18612 4760 10351 18613 18615
* 5329 17
* 1138 1
* 5 2654
= 18618 18619
spec 85 813 12164
spec 18620 17 18621
* 1958 17
* 5348 127
= 18624 1564
spec 13606 1 13607
refl 18623
law 18627
subst 18625 1958 5329 18626 18628
= 1 18624
* 5348 1
* 820 59
= 18631 18632
* 4961 1
* 965 59
= 18634 18635
all 18636
spec 86 813 3959
spec 18637 1 18638
spec 18633 17 18639
subst 18630 18623 18607 18640 18628
subst 18609 18623 18617 18629 18641
subst 18609 18617 18610 18622 18642
subst 18609 18610 18597 18616 18643
= 18599 2654
refl 18580
law 18646
subst 18645 70 1828 17121 18647
subst 18606 18607 18597 18644 18648
refl 18581
law 18650
subst 18605 18580 18597 18649 18651
subst 18602 18603 18598 18604 18652
subst 18601 18581 18598 18653 18651
= 18595 143
= 18594 1
* 10351 1
* 10365 5
= 18658 1
* 17 5329
* 127 1138
= 18661 1
* 1828 813
spec 17483 813 17484
* 70 813
* 163 820
= 18666 10342
refl 18665
law 18668
subst 18667 70 1828 17121 18669
= 1 18666
spec 12179 813 17495
subst 18671 18665 18660 18672 18669
subst 18662 18665 18663 18670 18673
subst 18662 18663 18597 18664 18674
* 17 1958
* 127 5348
= 18677 302
refl 18676
law 18679
subst 18678 1958 5329 18626 18680
* 10365 1
* 127 2654
= 18682 18683
spec 17493 813 17494
spec 18684 1 18685
subst 18659 18676 18660 18681 18686
subst 18659 18660 18597 18675 18687
= 18594 64
refl 17334
law 18690
subst 18689 4760 10351 18613 18691
subst 18656 18657 18597 18688 18692
refl 18593
law 18694
subst 18655 17334 18597 18693 18695
subst 18596 18603 18598 18604 18696
subst 18596 18598 18581 18654 18697
+ 142 64
= 17864 18699
= 1 4771
refl 4760
law 18702
subst 18701 4760 353 3959 18703
refl 2341
law 18705
subst 18700 353 4760 18704 18706
subst 18592 18593 18581 18698 18707
subst 18591 2341 18581 18708 3959
+ 353 1828
= 18588 18710
refl 18586
law 18712
subst 18711 4760 353 3959 18713
subst 18589 2340 18581 18709 18714
* 5 10351
+ 18716 142
= 1 18588
+ 142 18716
spec 9785 18716 9786
= 18588 1807
= 18587 1
* 10351 5
* 10365 17
= 18724 1
* 17 1494
* 17 820
* 127 18727
= 18728 1
* 12147 813
= 17474 17500
spec 12180 17 12181
spec 18731 813 18732
* 69 813
* 413 820
= 18735 10342
refl 18734
law 18737
subst 18736 69 12147 17011 18738
= 1 18735
= 1699 17463
spec 17493 5 17494
spec 18741 813 18742
subst 18740 18734 18726 18743 18738
subst 18729 18734 18730 18739 18744
subst 18729 18730 18716 18733 18745
* 17 4664
* 127 4716
= 18748 302
spec 13606 5 13607
refl 18747
law 18751
subst 18749 4664 1494 18750 18752
spec 18684 5 18685
subst 18725 18747 18726 18753 18754
subst 18725 18726 18716 18746 18755
= 18587 1828
refl 18585
law 18758
subst 18757 4760 10351 18613 18759
subst 18722 18723 18716 18756 18760
subst 18721 18585 18716 18761 18713
subst 18589 18719 18717 18720 18762
subst 18718 18586 18717 18763 18713
= 18572 1807
= 18571 1
* 813 12147
* 820 2517
= 18768 1
* 5 4760
* 17 4771
= 18771 70
refl 18770
law 18773
subst 18772 4760 10351 18613 18774
* 1494 17
* 18727 1
* 17 2654
= 18777 18778
spec 12180 813 12181
spec 18779 17 18780
* 4664 17
* 4716 127
= 18783 1564
refl 18782
law 18785
subst 18784 4664 1494 18750 18786
= 1 18783
* 4716 1
* 820 70
= 18789 18790
spec 18637 5 18638
spec 18791 17 18792
subst 18788 18782 18767 18793 18786
subst 18769 18782 18776 18787 18794
subst 18769 18776 18770 18781 18795
subst 18769 18770 18716 18775 18796
= 18571 2654
refl 18578
law 18799
subst 18798 69 12147 17011 18800
subst 18766 18767 18716 18797 18801
refl 18579
law 18803
subst 18765 18578 18716 18802 18804
subst 18584 18719 18717 18720 18805
subst 18584 18717 18586 18764 18806
subst 18584 18586 18581 18715 18807
mp 18582 18583 18808
intro 18809
mp 18576 18577 18810
intro 18811
mp 18570 3959 18812
intro 18813
gen 18814
mp 2344 3959 18815
intro 18816
dne 18817
mp 18561 3959 18818
intro 18819
gen 18820
mp 2347 3959 18821
intro 18822
dne 18823
mp 18553 3959 18824
intro 18825
gen 18826
mp 2395 3959 18827
intro 18828
dne 18829
intro 18830
intro 18831
gen 18832
gen 18833
gen 18834
gen 18835
mp 2402 18545 18836
intro 18837
spec 17870 1 3959
= 2372 2371
spec 17858 5 3959
+ 142 4695
= 1 18842
refl 2371
law 18844
subst 18843 2371 2372 3959 18845
mp 18840 18841 18846
intro 18847
mp 17860 18839 18848
intro 18849
mp 17872 3959 18850
intro 18851
gen 18852
mp 2375 3959 18853
intro 18854
dne 18855
mp 17863 3959 18856
intro 18857
gen 18858
mp 2378 3959 18859
intro 18860
dne 18861
intro 18862
gen 18863
gen 18864
gen 18865
mp 2392 18838 18866
intro 18867
= 18254 18546
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
= 18439 18554
imp 18876 89
all 18877
imp 18878 89
imp 18879 89
all 18880
imp 18881 89
+ 820 4961
= 18883 18563
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
+ 965 5155
+ 813 4252
= 18891 18892
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
* 965 148
+ 820 18900
= 18901 18563
imp 18902 89
all 18903
imp 18904 89
spec 18897 150 3959
* 820 150
+ 813 18907
* 820 25
+ 142 18909
= 18908 18910
spec 18903 25 3959
= 18901 1
+ 813 4771
+ 18914 5348
+ 820 5382
* 965 17
+ 18916 18917
= 18918 1
+ 353 4716
+ 18920 5348
+ 813 4728
+ 18922 18917
= 18923 1
+ 17875 4716
+ 813 18917
+ 18926 4728
= 18927 1
+ 18554 4716
+ 353 4961
+ 18930 4728
= 18931 1
+ 18727 142
+ 10342 18933
* 965 150
+ 353 18935
= 1 18936
= 18936 1
+ 10342 18727
+ 142 18939
* 127 965
+ 1313 18941
+ 353 18942
= 18943 1
+ 142 18727
+ 10342 18945
+ 353 18941
+ 1313 18947
+ 1313 1
= 18948 18949
spec 9785 18727 9786
refl 18946
law 18952
subst 18950 18945 18933 18951 18953
+ 353 18949
+ 1313 1807
= 18955 18956
spec 9825 10342 9826
spec 18957 18727 18958
subst 18944 18946 18934 18954 18959
= 18936 1807
= 18935 1
* 820 42
* 965 6306
= 18964 1
+ 2654 4716
+ 4961 4728
= 18967 1
+ 10342 4716
+ 1313 4728
= 18970 18949
= 4129 11579
spec 66 820 3959
spec 18972 17 18973
refl 18969
law 18975
subst 18971 4716 18727 18974 18976
+ 1 4728
= 18967 18978
spec 18972 1 18973
refl 18966
law 18981
subst 18979 2654 10342 18980 18982
subst 18968 18969 18939 18977 18983
* 965 8
+ 4961 4129
= 18985 18986
* 998 8
+ 5155 4252
= 18988 18989
all 18990
spec 74 820 3959
spec 18991 1 18992
spec 18987 17 18993
subst 18965 18966 18939 18984 18994
= 18935 4129
spec 10518 1 10519
refl 18909
law 18998
subst 18996 25 42 18997 18999
subst 18962 18963 18939 18995 19000
refl 18910
law 19002
subst 18961 18909 18939 19001 19003
subst 18938 18940 18934 18960 19004
subst 18937 18910 18934 19005 19003
+ 10342 142
+ 19007 18727
+ 1313 353
+ 19009 18941
= 19010 1
+ 19009 1
= 19012 18956
* 17 998
+ 19014 5
+ 19015 1
+ 19014 8
= 19016 19017
all 19018
spec 23 10342 3959
spec 19019 142 19020
spec 19013 18727 19021
subst 19011 18946 18934 18954 19022
+ 19007 4716
+ 19009 4728
= 19025 19012
refl 19024
law 19027
subst 19026 4716 18727 18974 19028
= 18931 18978
= 18930 1
+ 142 10342
spec 9785 10342 9786
= 18930 1807
refl 18554
law 19035
subst 19034 2654 10342 18980 19036
subst 19031 19032 19007 19033 19037
refl 18929
law 19039
subst 19030 18554 19007 19038 19040
subst 18932 19024 19008 19029 19041
subst 18932 19008 18934 19023 19042
subst 18932 18934 18910 19006 19043
= 18927 18978
refl 18925
law 19046
subst 19045 17875 18554 3959 19047
subst 18928 18929 18910 19044 19048
+ 18727 353
+ 1138 19050
= 1 18927
+ 1138 353
+ 19053 18727
* 17 965
+ 19055 813
+ 19056 18941
= 19057 1
+ 353 18727
+ 1138 19059
+ 813 18941
+ 19055 19061
+ 19055 1
= 19062 19063
spec 8353 18727 8354
refl 19060
law 19066
subst 19064 19059 19050 19065 19067
+ 19056 1
+ 19055 1907
= 19069 19070
* 127 998
+ 19072 5
+ 19073 1
+ 19072 8
= 19074 19075
all 19076
spec 23 1138 3959
spec 19077 353 19078
spec 19071 18727 19079
subst 19058 19060 19051 19068 19080
+ 19053 4716
+ 19056 4728
= 19083 19069
refl 19082
law 19085
subst 19084 4716 18727 18974 19086
= 18926 1
+ 353 1138
spec 8353 1138 8354
= 18926 1907
spec 18972 5 18973
refl 17875
law 19093
subst 19091 5348 1138 19092 19094
subst 19088 19089 19053 19090 19095
subst 19045 17875 19053 19096 19047
subst 18928 19082 19054 19087 19097
subst 18928 19054 19051 19081 19098
subst 19052 18925 19051 19099 19047
+ 19050 1138
+ 18941 813
+ 19102 19055
= 19103 1
+ 18727 19053
+ 18941 19063
+ 18941 1
+ 19055 19107
= 19106 19108
* 142 998
+ 19110 8
+ 19110 1
+ 5 19112
= 19111 19113
all 19114
spec 34 18727 3959
spec 19115 1138 19116
spec 19109 353 19117
+ 18727 19089
+ 813 19055
+ 18941 19120
= 19121 19107
refl 19119
law 19123
subst 19122 19089 19053 19090 19124
+ 19102 1
+ 18941 1907
= 19126 19127
+ 19110 5
+ 19129 1
= 19130 19111
all 19131
spec 23 18727 3959
spec 19132 353 19133
spec 19128 1138 19134
subst 19104 19119 19105 19125 19135
subst 19104 19105 19051 19118 19136
+ 19050 5348
+ 19102 18917
= 19139 19126
refl 19138
law 19141
subst 19140 5348 1138 19092 19142
+ 1 18917
= 18923 19144
= 18922 1
= 18922 1907
refl 18920
law 19148
subst 19147 4716 18727 18974 19149
subst 19146 19059 19050 19065 19150
refl 18921
law 19152
subst 19145 18920 19050 19151 19153
subst 18924 19138 19101 19143 19154
subst 18924 19101 19051 19137 19155
subst 18924 19051 18925 19100 19156
subst 18924 18925 18910 19049 19157
= 18918 19144
refl 18915
law 19160
subst 19159 18914 18920 3959 19161
subst 18919 18921 18910 19158 19162
+ 10365 813
+ 1138 19164
= 1 18918
+ 19164 1138
+ 10572 820
+ 19168 19055
= 19169 1
+ 1138 813
+ 10365 19171
+ 10572 19063
+ 19055 10574
= 19173 19174
* 353 998
+ 19176 8
+ 19176 1
+ 5 19178
= 19177 19179
all 19180
spec 34 10365 3959
spec 19181 1138 19182
spec 19175 813 19183
+ 813 1138
+ 10365 19185
+ 820 19055
+ 10572 19187
= 19188 10574
spec 10380 1138 10381
refl 19186
law 19191
subst 19189 19185 19171 19190 19192
+ 19168 1
+ 10572 2609
= 19194 19195
+ 19176 5
+ 19197 1
= 19198 19177
all 19199
spec 23 10365 3959
spec 19200 813 19201
spec 19196 1138 19202
subst 19170 19186 19172 19193 19203
subst 19170 19172 19165 19184 19204
+ 19164 5348
+ 19168 18917
= 19207 19194
refl 19206
law 19209
subst 19208 5348 1138 19092 19210
= 18916 1
+ 813 10365
spec 10380 10365 10381
= 18916 2609
spec 18972 127 18973
refl 18914
law 19217
subst 19215 4771 10365 19216 19218
subst 19212 19213 19164 19214 19219
subst 19159 18914 19164 19220 19161
subst 18919 19206 19167 19211 19221
subst 18919 19167 19165 19205 19222
subst 19166 18915 19165 19223 19161
+ 1138 10365
+ 813 19225
+ 19055 10572
+ 820 19227
= 19228 1
+ 1138 19213
+ 820 10572
+ 19055 19231
= 19232 19063
refl 19230
law 19234
subst 19233 19213 19164 19214 19235
+ 820 19063
+ 19055 2609
= 19237 19238
spec 10392 1138 10393
spec 19239 10365 19240
subst 19229 19230 19165 19236 19241
= 18901 2609
= 18900 1
* 820 6306
* 965 6399
= 19246 1
+ 5348 4771
+ 18917 5382
= 19249 1
+ 1138 4771
+ 19055 5382
= 19252 19063
refl 19251
law 19254
subst 19253 4771 10365 19216 19255
+ 1 5382
= 19249 19257
refl 19248
law 19259
subst 19258 5348 1138 19092 19260
subst 19250 19251 19225 19256 19261
* 965 25
+ 18917 4129
= 19263 19264
spec 18991 5 18992
spec 19265 127 19266
subst 19247 19248 19225 19262 19267
= 18900 4129
spec 9832 5 9833
refl 18907
law 19271
subst 19269 150 6306 19270 19272
subst 19244 19245 19225 19268 19273
refl 18908
law 19275
subst 19243 18907 19225 19274 19276
subst 18913 19226 19165 19242 19277
subst 18913 19165 18915 19224 19278
subst 18913 18915 18910 19163 19279
mp 18911 18912 19280
intro 19281
mp 18905 18906 19282
intro 19283
mp 18899 3959 19284
intro 19285
gen 19286
mp 18557 3959 19287
intro 19288
dne 19289
mp 18890 3959 19290
intro 19291
gen 19292
mp 18560 3959 19293
intro 19294
dne 19295
mp 18882 3959 19296
intro 19297
gen 19298
mp 2344 3959 19299
intro 19300
dne 19301
mp 18875 3959 19302
intro 19303
gen 19304
mp 2347 3959 19305
intro 19306
dne 19307
intro 19308
intro 19309
gen 19310
gen 19311
gen 19312
gen 19313
mp 2370 18868 19314
intro 19315
+ 127 161
= 1269 19317
imp 19318 89
all 19319
imp 19320 89
= 1269 161
imp 19322 89
all 19323
imp 19324 89
= 1746 5430
imp 19326 89
all 19327
imp 19328 89
= 1746 142
imp 19330 89
all 19331
imp 19332 89
imp 19329 19333
imp 1750 19334
= 1958 18
imp 19336 89
all 19337
imp 19338 89
= 1958 17
imp 19340 89
all 19341
imp 19342 89
imp 19339 19343
imp 2001 19344
all 19345
spec 2325 127 3959
spec 19346 17 19347
spec 19335 163 19348
= 163 163
spec 19323 5 3959
refl 163
law 19352
mp 19350 19351 19353
intro 19354
mp 19325 19349 19355
= 302 2327
spec 19319 1 3959
= 1 19317
refl 2327
law 19360
subst 19359 2327 2328 3959 19361
+ 0 389
= 1 19363
= 19363 1
+ 0 1564
spec 3 1564 3959
= 19363 2
refl 2328
law 19369
subst 19368 302 1564 16554 19370
subst 19365 19366 1564 19367 19371
subst 19364 2328 1564 19372 19370
subst 5831 1564 2328 19373 16554
subst 5831 2328 2327 19362 19374
mp 19357 19358 19375
intro 19376
mp 19321 19356 19377
mp 2396 3959 19378
intro 19379
gen 19380
mp 2331 3959 19381
intro 19382
dne 19383
mp 600 3959 19384
intro 19385
gen 19386
mp 2334 3959 19387
intro 19388
dne 19389
intro 19390
gen 19391
gen 19392
mp 2338 19316 19393
intro 19394
= 302 5318
imp 19396 89
all 19397
imp 19398 89
= 1269 17
imp 19400 89
all 19401
imp 19402 89
= 1269 18
imp 19404 89
all 19405
imp 19406 89
imp 19407 1273
imp 19403 19408
spec 13775 1 13776
spec 19409 5 19410
mp 1358 19411 3959
subst 1273 8 13 8380 3959
mp 19399 19412 19413
intro 19414
intro 19415
gen 19416
gen 19417
gen 19418
mp 2326 19395 19419
intro 19420
= 1269 2707
imp 19422 89
all 19423
= 1746 127
imp 19425 89
all 19426
imp 19427 89
+ 9127 1
= 19429 142
imp 19430 89
all 19431
imp 19432 89
subst 296 17 0 3959 5316
spec 102 142 3959
subst 2001 0 17 19434 19435
intro 19436
= 128 0
imp 19438 89
all 19439
imp 19440 89
spec 2279 17 3959
+ 9763 1
+ 0 142
= 19443 19444
imp 19445 89
all 19446
imp 19447 89
+ 0 5
= 10605 19449
imp 19450 89
all 19451
imp 19452 89
= 143 0
imp 19454 89
all 19455
imp 19456 89
imp 19453 19457
= 9794 18
imp 19459 89
all 19460
imp 19461 89
imp 19462 13821
all 19463
spec 181 17 3959
spec 19464 0 19465
spec 19458 127 19466
= 19429 19444
imp 19468 89
all 19469
imp 19470 89
= 19443 9127
imp 19472 89
all 19473
imp 19474 89
= 9791 9130
imp 19476 89
all 19477
imp 19478 89
+ 9130 1
= 19480 5
imp 19481 89
all 19482
imp 19483 89
= 9791 5
imp 19485 89
all 19486
imp 19487 89
imp 19484 19488
imp 19479 19489
+ 0 127
+ 353 813
+ 19492 1
= 19493 17
imp 19494 89
all 19495
imp 19496 89
= 19493 5
imp 19498 89
all 19499
imp 19500 89
imp 123 19501
imp 19497 19502
all 19503
+ 17 127
spec 140 19505 3959
spec 19504 2707 19506
spec 19490 19491 19507
= 19505 2707
= 9763 1
imp 19510 19488
spec 125 19505 3959
spec 19511 2707 19512
spec 9832 17 9833
refl 2707
law 19515
subst 15311 2707 19505 19514 19516
mp 19509 19513 19517
mp 19475 19508 19518
= 143 19444
imp 19520 89
all 19521
imp 19522 89
= 19480 353
imp 19524 89
all 19525
imp 19526 89
imp 13825 19484
imp 19527 19528
+ 813 353
+ 19530 1
= 19531 17
imp 19532 89
all 19533
imp 19534 89
= 19531 5
imp 19536 89
all 19537
imp 19538 89
imp 123 19539
imp 19535 19540
all 19541
spec 140 2707 3959
spec 19542 127 19543
spec 19529 19491 19544
mp 19433 19545 3959
= 127 19491
imp 6401 13825
spec 125 127 3959
spec 19548 19491 19549
= 1 19444
spec 3 127 3959
refl 19491
law 19553
subst 19551 19491 127 19552 19554
mp 19547 19550 19555
mp 19523 19546 19556
mp 19471 19519 19557
mp 19448 19467 19558
mp 19441 19442 19559
mp 295 19437 19560
intro 19561
= 4608 142
imp 19563 89
all 19564
imp 19565 89
= 19429 2339
imp 19567 89
all 19568
imp 19569 89
= 19480 4760
imp 19571 89
all 19572
imp 19573 89
= 5400 5
imp 19575 89
all 19576
imp 19577 89
imp 19578 19484
imp 19574 19579
spec 19542 1269 19543
spec 19580 127 19581
= 2707 1269
= 9127 1
imp 19584 19484
spec 125 2707 3959
spec 19585 1269 19586
= 1 2339
refl 1269
law 19589
subst 19588 1269 2707 3959 19590
mp 19583 19587 19591
mp 19570 19582 19592
= 4696 142
imp 19594 89
all 19595
imp 19596 89
= 4608 4695
imp 19598 89
all 19599
imp 19600 89
= 5400 4710
imp 19602 89
all 19603
imp 19604 89
imp 5823 19578
imp 19605 19606
= 5413 17
imp 19608 89
all 19609
imp 19610 89
imp 123 5417
imp 19611 19612
all 19613
spec 140 1269 3959
spec 19614 389 19615
spec 19607 127 19616
= 1807 353
imp 19618 89
all 19619
imp 19620 89
= 1907 813
imp 19622 89
all 19623
imp 19624 89
= 5400 4664
imp 19626 89
all 19627
imp 19628 89
imp 123 19629
imp 19625 19630
= 2609 820
imp 19632 89
all 19633
imp 19634 89
= 4717 5348
imp 19636 89
all 19637
imp 19638 89
imp 123 19639
imp 19635 19640
all 19641
= 4033 127
imp 19643 89
all 19644
imp 19645 89
+ 18917 1
= 19647 163
imp 19648 89
all 19649
imp 19650 89
imp 123 19651
imp 19646 19652
all 19653
all 19654
spec 172 142 3959
spec 19655 142 19656
spec 19642 1 19657
spec 19631 5 19658
spec 107 142 3959
mp 19621 19659 19660
imp 627 619
spec 221 5 3959
spec 19662 1 19663
mp 215 19664 3959
mp 219 19661 19665
mp 19601 19617 19666
= 389 127
= 4695 1
imp 19669 5823
spec 125 389 3959
spec 19670 127 19671
mp 19668 19672 3959
mp 19597 19667 19673
mp 19566 19593 19674
mp 19433 19562 19675
mp 19428 3959 19676
intro 19677
= 1958 142
imp 19679 89
all 19680
imp 19681 89
spec 19680 1 3959
= 17856 9127
+ 1 4664
= 19685 9831
= 4664 142
imp 19686 19687
+ 1 4716
= 19689 13
= 4716 5
imp 19690 19691
all 19692
spec 46 1746 3959
spec 19693 127 19694
spec 19688 142 19695
= 18254 1
+ 4695 1746
+ 4710 4664
= 19699 1
* 353 25
* 813 150
= 19702 1
= 19702 1958
refl 19701
law 19705
subst 19704 25 5 3959 19706
subst 19703 2339 9127 3959 19707
= 1 19702
* 813 128
+ 4710 1958
= 19710 19711
spec 5351 17 5352
spec 19712 1 19713
subst 19709 19701 19698 19714 19706
subst 19700 19701 9127 19708 19715
= 18254 19685
= 1 4710
refl 4695
law 19719
subst 19718 4695 142 3959 19720
refl 17856
law 19722
subst 19717 142 4695 19721 19723
subst 19697 19698 9127 19716 19724
mp 19684 19696 19725
mp 19425 19683 19726
intro 19727
mp 19682 3959 19728
intro 19729
gen 19730
mp 122 3959 19731
intro 19732
dne 19733
mp 19428 3959 19734
intro 19735
mp 215 19678 19736
intro 19737
dne 19738
mp 19428 3959 19739
intro 19740
gen 19741
mp 19424 3959 19742
intro 19743
dne 19744
mp 19403 3959 19745
intro 19746
gen 19747
mp 599 3959 19748
intro 19749
dne 19750
intro 19751
intro 19752
gen 19753
gen 19754
gen 19755
mp 2321 19421 19756
intro 19757
mp 2296 3959 3959
intro 19759
intro 19760
mp 2298 3959 19761
intro 19762
dne 19763
mp 623 3959 3959
intro 19765
intro 19766
mp 2295 19764 19767
intro 19768
dne 19769
mp 623 3959 19770
mp 2298 3959 18305
intro 19772
dne 19773
mp 725 3959 19774
imp 798 725
imp 685 19776
all 19777
imp 19778 89
imp 13887 19779
imp 19780 89
imp 19781 89
imp 17133 19782
mp 19781 3959 3959
intro 19784
intro 19785
mp 19783 3959 19786
intro 19787
dne 19788
mp 19778 3959 3959
intro 19790
intro 19791
mp 19780 19789 19792
intro 19793
dne 19794
spec 19777 1 19795
mp 798 19796 3959
mp 725 19797 3959
intro 19798
intro 19799
gen 19800
mp 2302 19775 19801
intro 19802
mp 2305 19771 19803
intro 19804
intro 19805
gen 19806
gen 19807
gen 19808
mp 2312 19758 19809
intro 19810
mp 102 3959 17438
spec 92 1 3959
mp 92 3959 19813
gen 14134
mp 2283 19814 19815
intro 19816
mp 2286 19812 19817
intro 19818
gen 19819
mp 2290 19811 19820
intro 19821
spec 229 1 3959
spec 228 0 19823
mp 2278 19824 3959
mp 112 19825 4651
intro 19826
gen 19827
mp 2280 19822 19828
intro 19829
imp 2685 2648
imp 19831 89
imp 19832 89
all 19833
imp 19834 89
imp 19835 2662
imp 19836 89
imp 19837 89
imp 2810 19838
imp 19839 89
imp 19840 89
imp 2671 19841
imp 19842 89
imp 3584 2812
imp 19844 89
imp 19845 89
all 19846
imp 19847 89
imp 19848 2820
imp 19849 89
imp 19850 89
imp 12195 19851
imp 19852 89
imp 19853 89
imp 3570 19854
imp 19855 89
= 17 142
imp 19856 19857
imp 19843 19858
imp 10991 14024
imp 15546 19860
all 19861
all 19862
imp 5145 1311
imp 6421 11541
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 19869 11554
imp 19870 89
imp 19871 89
imp 19864 19872
imp 19873 89
imp 19874 89
imp 6407 19875
imp 19876 89
imp 7982 15116
imp 19878 89
imp 19879 89
all 19880
imp 19881 89
imp 19882 15124
imp 19883 89
imp 19884 89
imp 7039 19885
imp 19886 89
imp 19887 89
imp 7966 19888
imp 19889 89
imp 19890 395
imp 19877 19891
all 19892
all 19893
all 19894
imp 4900 1947
imp 19896 89
imp 19897 89
all 19898
imp 19899 89
imp 1957 11658
imp 4436 19901
imp 19902 89
imp 19900 19903
imp 19904 89
imp 19905 89
imp 1914 19906
imp 19907 89
imp 19908 89
imp 4886 19909
imp 19910 89
imp 14526 395
imp 19911 19912
all 19913
all 19914
all 19915
all 19916
spec 2020 353 3959
spec 19917 142 19918
spec 19895 5 19919
spec 19863 1 19920
spec 14055 127 19921
spec 19859 17 19922
mp 2013 19923 3959
mp 1974 19924 3959
mp 18023 3959 19925
intro 19926
gen 19927
mp 2267 3959 19928
intro 19929
dne 19930
intro 19931
gen 19932
intro 19933
gen 19934
gen 19935
gen 19936
gen 19937
mp 2275 19830 19938
intro 19939
imp 2951 3063
imp 19941 89
imp 19942 89
all 19943
imp 6167 89
all 19945
imp 19946 89
imp 2886 19947
imp 19948 2900
imp 19949 89
imp 19950 6401
imp 14202 19951
imp 4580 1344
imp 19953 89
imp 19954 89
all 19955
imp 19956 89
imp 19957 14315
imp 19958 89
imp 19959 89
imp 1813 19960
imp 19961 89
imp 19962 89
imp 4566 19963
imp 19964 89
imp 19965 89
all 19966
imp 19967 89
imp 2606 19968
imp 19969 4599
imp 19970 89
imp 14329 119
imp 19971 19972
all 19973
spec 2112 1 3959
spec 2111 142 19975
spec 19974 127 19976
spec 19952 17 19977
imp 14181 1442
imp 19979 89
imp 19980 89
all 19981
imp 19982 89
imp 19983 3204
imp 19984 89
imp 19985 89
imp 4836 19986
imp 19987 89
imp 19988 89
imp 5710 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 2886 19994
imp 19995 14200
imp 19996 89
imp 2923 16402
imp 19998 89
imp 19999 89
imp 534 20000
imp 20001 89
imp 20002 89
all 20003
imp 20004 89
imp 20005 89
all 20006
imp 20007 89
= 3383 4169
imp 20009 89
all 20010
imp 20011 89
+ 4174 353
= 17 20013
imp 20014 89
all 20015
imp 20016 89
imp 20017 89
imp 20012 20018
imp 20019 89
imp 20020 89
imp 4167 20021
imp 20022 89
imp 20023 89
imp 534 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
all 20030
imp 20031 89
imp 4194 396
imp 20032 20033
= 352 4982
imp 20035 89
all 20036
imp 20037 89
+ 4987 142
= 17 20039
imp 20040 89
all 20041
imp 20042 89
imp 20043 89
imp 20038 20044
imp 20045 89
imp 20046 89
imp 4980 20047
imp 20048 89
imp 20049 89
imp 534 20050
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 5007 119
imp 20058 20059
all 20060
spec 2177 353 3959
spec 20061 5 20062
spec 20034 1 20063
mp 20008 20064 3959
mp 2951 20065 3959
subst 19997 5 1 20066 3959
mp 2999 19978 20067
mp 3062 20068 3959
intro 20069
mp 3062 3959 3959
intro 20071
intro 20072
mp 19941 3959 20073
intro 20074
dne 20075
mp 3062 20070 20076
intro 20077
mp 19941 3959 14811
intro 20079
dne 20080
mp 2951 20078 20081
intro 20082
mp 19942 20083 3959
mp 12819 3959 20084
intro 20085
gen 20086
mp 19944 3959 20087
intro 20088
dne 20089
intro 20090
mp 2226 3959 3959
intro 20092
intro 20093
mp 2228 3959 20094
intro 20095
dne 20096
mp 2226 20091 20097
intro 20098
mp 2192 3959 3959
intro 20100
intro 20101
mp 2228 3959 20102
intro 20103
dne 20104
mp 2192 20099 20105
intro 20106
mp 2229 20107 3959
mp 37 3959 20108
intro 20109
gen 20110
mp 2231 3959 20111
intro 20112
dne 20113
intro 20114
intro 20115
gen 20116
gen 20117
gen 20118
gen 20119
mp 2265 19940 20120
intro 20121
= 352 12390
imp 20123 89
all 20124
imp 20125 89
+ 12395 142
= 17 20127
imp 20128 89
all 20129
imp 20130 89
imp 20131 89
imp 20126 20132
imp 20133 89
imp 20134 89
imp 14851 20135
imp 20136 89
imp 20137 89
imp 534 20138
imp 20139 89
imp 20140 89
all 20141
imp 20142 89
imp 20143 89
all 20144
imp 20145 89
imp 14862 119
imp 20146 20147
all 20148
all 20149
imp 2177 20150
all 20151
all 6037
ind 2177
spec 2125 5 3959
mp 6034 20155 3959
subst 396 51 1 14843 20156
intro 20157
intro 20158
gen 20159
gen 20160
mp 20153 20154 20161
= 17 263
imp 20163 89
imp 1418 20164
imp 20165 89
imp 20166 89
all 20167
= 5 362
imp 20169 89
imp 2192 20170
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
imp 7210 20175
spec 2161 17 3959
spec 20176 5 20177
mp 20146 20178 3959
= 17 362
imp 20180 89
imp 2192 20181
imp 20182 89
imp 20183 89
all 20184
= 352 7185
imp 20186 89
all 20187
imp 20188 89
+ 7190 142
= 17 20190
imp 20191 89
all 20192
imp 20193 89
imp 20194 89
imp 20189 20195
imp 20196 89
imp 20197 89
imp 7182 20198
imp 20199 89
imp 20200 89
imp 534 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
imp 20206 89
all 20207
imp 20208 89
= 184 3532
imp 20210 89
all 20211
imp 20212 89
imp 20213 573
all 20214
all 20215
s 1759
* 20217 5
s 20218
= 374 20219
imp 20220 89
all 20221
imp 20222 89
* 1 20219
+ 20224 127
= 17 20225
imp 20226 89
all 20227
imp 20228 89
imp 20229 89
imp 20223 20230
imp 20231 89
imp 20232 89
imp 20216 20233
imp 20234 89
imp 20235 89
imp 534 20236
imp 20237 89
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
all 20242
imp 20243 89
* 354 1
= 5 20245
imp 20246 89
imp 2951 20247
imp 20248 89
imp 20249 89
all 20250
imp 20251 89
imp 20244 20252
spec 2161 127 3959
spec 20253 5 20254
mp 20209 20255 3959
* 354 17
= 20257 1
mp 20180 3959 3959
intro 20259
intro 20260
mp 20182 3959 20261
intro 20262
dne 20263
subst 296 17 362 20264 5316
= 20257 20245
= 352 1761
imp 20267 89
all 20268
imp 20269 89
+ 1766 142
= 17 20271
imp 20272 89
all 20273
imp 20274 89
imp 20275 89
imp 20270 20276
imp 20277 89
imp 20278 89
imp 2181 20279
imp 20280 89
imp 20281 89
imp 534 20282
imp 20283 89
imp 20284 89
all 20285
imp 20286 89
imp 20287 89
all 20288
imp 20289 89
= 3383 2926
imp 20291 89
all 20292
imp 20293 89
+ 2931 353
= 17 20295
imp 20296 89
all 20297
imp 20298 89
imp 20299 89
imp 20294 20300
imp 20301 89
imp 20302 89
imp 2923 20303
imp 20304 89
imp 20305 89
imp 534 20306
imp 20307 89
imp 20308 89
all 20309
imp 20310 89
imp 20311 89
all 20312
imp 20313 89
imp 2951 396
imp 20314 20315
imp 4194 119
imp 14625 20317
all 20318
spec 20319 5 3959
spec 20316 1 20320
= 127 359
imp 20322 89
imp 20290 20323
mp 20290 3959 3959
intro 20325
intro 20326
mp 20324 3959 20327
intro 20328
dne 20329
mp 20290 20321 20330
mp 20182 3959 20102
intro 20332
dne 20333
mp 2192 20331 20334
refl 359
law 20336
subst 20266 5 1 20335 20337
subst 20258 362 17 20265 20338
mp 20322 3959 3959
intro 20340
intro 20341
mp 20324 3959 20342
intro 20343
dne 20344
subst 6401 359 17 20339 20345
mp 12819 3959 20346
intro 20347
gen 20348
mp 20185 20256 20349
intro 20350
dne 20351
mp 37 3959 20352
intro 20353
gen 20354
mp 20168 20179 20355
intro 20356
dne 20357
intro 20358
intro 20359
gen 20360
gen 20361
intro 20362
gen 20363
mp 20152 20162 20364
mp 2178 20122 20365
intro 20366
imp 20168 89
= 127 362
imp 20369 89
imp 2192 20370
imp 20371 89
imp 20372 89
all 20373
imp 20374 89
s 20257
= 7 20376
imp 20377 89
all 20378
imp 20379 89
* 1 20376
+ 20381 5
= 127 20382
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
imp 20380 20387
imp 20388 89
imp 20389 89
all 20390
= 353 546
imp 20392 89
all 20393
imp 20394 89
imp 20395 89
imp 544 20396
imp 20397 89
imp 20398 89
all 20399
imp 20400 89
all 20401
spec 656 5 3959
spec 20402 1 20403
spec 654 127 20404
= 142 20245
imp 20406 89
imp 2951 20407
imp 20408 89
imp 20409 89
all 20410
imp 20411 89
spec 20410 1 3959
= 142 527
imp 20414 89
all 20415
imp 20416 89
imp 20417 89
imp 525 20418
imp 20419 89
= 813 546
imp 20421 89
all 20422
imp 20423 89
imp 20424 89
imp 544 20425
imp 20426 89
= 813 565
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
imp 563 20432
imp 20433 89
imp 20427 20434
imp 1388 20435
all 20436
all 20437
= 184 1393
imp 20439 89
all 20440
imp 20441 89
+ 1398 17
= 142 20443
imp 20444 89
all 20445
imp 20446 89
imp 20447 89
imp 20442 20448
imp 20449 89
imp 20450 89
imp 20438 20451
imp 20452 89
imp 20453 89
imp 20420 20454
imp 20455 89
imp 20456 89
all 20457
imp 20458 89
spec 2190 17 3959
= 519 5497
imp 20461 89
all 20462
imp 20463 89
* 1 5497
+ 20465 51
= 127 20466
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
imp 20464 20471
imp 20472 89
* 557 142
s 20474
= 556 20475
imp 20476 89
all 20477
imp 20478 89
* 1 20475
+ 20480 554
= 353 20481
imp 20482 89
all 20483
imp 20484 89
imp 20485 89
imp 20479 20486
imp 20487 89
imp 1022 20488
imp 1210 20489
all 20490
all 20491
imp 20492 20390
imp 20493 89
imp 20494 89
imp 20473 20495
imp 20496 89
spec 20457 5 3959
mp 20473 3959 3959
= 374 2924
imp 20500 89
all 20501
imp 20502 89
= 7 693
imp 20504 89
all 20505
imp 20506 89
* 1 693
+ 20508 5
= 813 20509
imp 20510 89
all 20511
imp 20512 89
imp 20513 89
imp 20507 20514
imp 20515 89
* 258 5
s 20517
+ 20518 1
s 258
* 20520 353
s 20521
= 20519 20522
imp 20523 89
all 20524
imp 20525 89
* 1 20522
+ 20527 20517
= 813 20528
imp 20529 89
all 20530
imp 20531 89
imp 20532 89
imp 20526 20533
imp 20534 89
imp 20516 20535
imp 20503 20536
* 557 813
s 20538
= 556 20539
imp 20540 89
all 20541
imp 20542 89
* 1 20539
+ 20544 554
= 820 20545
imp 20546 89
all 20547
imp 20548 89
imp 20549 89
imp 20543 20550
imp 20551 89
imp 829 20552
imp 20213 20553
all 20554
spec 20555 5 3959
spec 20537 1 20556
= 2609 1759
imp 20558 89
all 20559
imp 20560 89
imp 11906 4643
imp 9280 20562
spec 5492 813 5493
spec 20563 1048 20564
mp 1210 20565 3959
spec 117 813 3959
mp 20561 20566 20567
mp 12384 20557 20568
mp 1022 20569 3959
intro 20570
intro 20571
gen 20572
gen 20573
mp 20492 3959 20574
mp 20389 20575 3959
intro 20576
mp 20494 20499 20577
intro 20578
mp 20497 20498 20579
intro 20580
mp 20459 20460 20581
intro 20582
mp 2192 3959 20583
+ 1231 1
* 12388 17
s 20586
= 20585 20587
imp 20588 89
all 20589
imp 20590 89
* 1 20587
+ 20592 1230
= 127 20593
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
imp 20591 20598
imp 20599 89
= 352 20587
imp 20601 89
all 20602
imp 20603 89
+ 20592 142
= 127 20605
imp 20606 89
all 20607
imp 20608 89
imp 20609 89
imp 20604 20610
imp 20611 89
* 7183 127
s 20613
= 3383 20614
imp 20615 89
all 20616
imp 20617 89
* 1 20614
+ 20619 353
= 142 20620
imp 20621 89
all 20622
imp 20623 89
imp 20624 89
imp 20618 20625
imp 20626 89
= 7 20614
imp 20628 89
all 20629
imp 20630 89
+ 20619 5
= 142 20632
imp 20633 89
all 20634
imp 20635 89
imp 20636 89
imp 20631 20637
imp 20638 89
imp 20639 6401
imp 20627 20640
* 20217 142
s 20642
= 184 20643
imp 20644 89
all 20645
imp 20646 89
* 1 20643
+ 20648 17
= 353 20649
imp 20650 89
all 20651
imp 20652 89
imp 20653 89
imp 20647 20654
imp 20655 89
= 7 20643
imp 20657 89
all 20658
imp 20659 89
+ 20648 5
= 353 20661
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
imp 20660 20666
imp 20667 89
imp 20668 119
imp 20656 20669
all 20670
= 184 693
imp 20672 89
all 20673
imp 20674 89
+ 20508 17
= 813 20676
imp 20677 89
all 20678
imp 20679 89
imp 20680 89
imp 20675 20681
imp 20682 89
imp 20516 119
imp 20683 20684
all 20685
all 20686
= 820 767
imp 20688 89
all 20689
imp 20690 89
imp 20691 89
imp 765 20692
imp 20693 89
= 820 893
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
imp 892 20699
imp 20700 89
imp 20701 119
imp 20694 20702
all 20703
all 20704
all 20705
spec 906 17 3959
spec 20706 5 20707
spec 20687 351 20708
spec 20671 127 20709
spec 20641 362 20710
mp 20612 20711 3959
* 1048 127
s 20713
= 7 20714
imp 20715 89
all 20716
imp 20717 89
* 1 20714
+ 20719 5
= 142 20720
imp 20721 89
all 20722
imp 20723 89
imp 20724 89
imp 20718 20725
imp 20726 89
+ 1393 1
= 20728 20614
imp 20729 89
all 20730
imp 20731 89
+ 20619 1392
= 142 20733
imp 20734 89
all 20735
imp 20736 89
imp 20737 89
imp 20732 20738
imp 20739 89
imp 20727 20740
imp 12929 20741
imp 12384 20489
all 20743
spec 20744 142 3959
spec 20742 1 20745
mp 12925 20746 12950
mp 20389 20747 3959
mp 20600 20712 20748
mp 20369 20584 20749
intro 20750
mp 20372 20413 20751
intro 20752
mp 20412 3959 20753
intro 20754
gen 20755
mp 20391 20405 20756
intro 20757
dne 20758
intro 20759
mp 1551 3959 3959
intro 20761
intro 20762
mp 2127 3959 20763
intro 20764
dne 20765
mp 1551 20760 20766
intro 20767
mp 1055 3959 3959
intro 20769
intro 20770
mp 2127 3959 20771
intro 20772
dne 20773
mp 1055 20768 20774
intro 20775
mp 2128 3959 3959
intro 20777
intro 20778
mp 2130 3959 20779
intro 20780
dne 20781
mp 2128 20776 20782
intro 20783
mp 534 3959 3959
intro 20785
intro 20786
mp 2130 3959 20787
intro 20788
dne 20789
mp 534 20784 20790
intro 20791
mp 2131 20792 3959
mp 20375 3959 20793
intro 20794
gen 20795
mp 2133 3959 20796
intro 20797
dne 20798
mp 20368 3959 20799
intro 20800
gen 20801
mp 2136 3959 20802
intro 20803
dne 20804
intro 20805
gen 20806
gen 20807
mp 2162 20367 20808
intro 20809
= 5 51
= 17 51
= 352 5497
imp 20813 89
all 20814
imp 20815 89
+ 20465 142
= 127 20817
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
imp 20816 20822
imp 20823 89
= 7 5497
imp 20825 89
all 20826
imp 20827 89
+ 20465 5
= 127 20829
imp 20830 89
all 20831
imp 20832 89
imp 20833 89
imp 20828 20834
imp 20835 89
imp 20836 14929
imp 20824 20837
= 184 5508
imp 20839 89
all 20840
imp 20841 89
* 1 5508
+ 20843 17
= 142 20844
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
imp 20842 20849
imp 20850 89
= 7 5508
imp 20852 89
all 20853
imp 20854 89
+ 20843 5
= 142 20856
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
imp 20855 20861
imp 20862 89
imp 20863 119
imp 20851 20864
all 20865
= 813 767
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
imp 765 20871
imp 20872 89
= 813 893
imp 20874 89
all 20875
imp 20876 89
imp 20877 89
imp 892 20878
imp 20879 89
imp 20880 119
imp 20873 20881
all 20882
all 20883
all 20884
spec 906 5 3959
spec 20885 1 20886
spec 904 0 20887
spec 20866 17 20888
spec 20838 51 20889
mp 1524 20890 3959
mp 534 20891 3959
intro 20892
mp 1524 3959 3959
intro 20894
intro 20895
mp 2114 3959 20896
intro 20897
dne 20898
mp 1524 20893 20899
intro 20900
mp 576 3959 3959
intro 20902
intro 20903
mp 2114 3959 20904
intro 20905
dne 20906
mp 576 20901 20907
intro 20908
mp 2115 3959 3959
intro 20910
intro 20911
mp 2117 3959 20912
intro 20913
dne 20914
mp 2115 20909 20915
intro 20916
mp 2117 3959 20787
intro 20918
dne 20919
mp 534 20917 20920
intro 20921
mp 2118 20922 3959
mp 20812 3959 20923
intro 20924
gen 20925
mp 2120 3959 20926
intro 20927
dne 20928
mp 20811 3959 20929
intro 20930
gen 20931
mp 2123 3959 20932
intro 20933
dne 20934
intro 20935
gen 20936
mp 2126 20810 20937
intro 20938
mp 2104 3959 3959
intro 20940
intro 20941
mp 2106 3959 20942
intro 20943
dne 20944
mp 1464 20945 3959
subst 3661 1 0 20946 5894
mp 1465 3959 3959
intro 20948
intro 20949
mp 2085 3959 20950
intro 20951
dne 20952
mp 1464 20953 3959
subst 396 0 1 20947 20954
mp 119 3959 20955
intro 20956
imp 1786 2812
imp 20958 89
imp 20959 89
all 20960
imp 20961 89
imp 2608 1751
imp 1712 20963
imp 20964 89
imp 20962 20965
imp 20966 89
imp 20967 89
imp 2615 20968
imp 20969 89
imp 20970 89
imp 2200 20971
imp 20972 89
imp 20973 89
all 20974
imp 20975 89
imp 1743 2812
imp 20977 89
imp 20978 89
all 20979
imp 20980 89
imp 20981 20965
imp 20982 89
imp 20983 89
imp 3433 20984
imp 20985 89
imp 20986 89
imp 2041 20987
imp 20988 89
imp 20989 89
all 20990
imp 20991 89
imp 20992 396
imp 20976 20993
imp 3724 10911
imp 20995 89
imp 20996 89
all 20997
imp 20998 89
imp 10917 2002
imp 1956 21000
imp 21001 89
imp 20999 21002
imp 21003 89
imp 21004 89
imp 11410 21005
imp 21006 89
imp 21007 89
imp 3710 21008
imp 21009 89
imp 21010 89
all 21011
imp 21012 89
imp 1990 10911
imp 21014 89
imp 21015 89
all 21016
imp 21017 89
imp 21018 21002
imp 21019 89
imp 21020 89
imp 4937 21021
imp 21022 89
imp 21023 89
imp 1975 21024
imp 21025 89
imp 21026 89
all 21027
imp 21028 89
imp 21029 119
imp 21013 21030
all 21031
imp 2685 1344
imp 21033 89
imp 21034 89
all 21035
imp 21036 89
imp 1354 2695
imp 2595 21038
imp 21039 89
imp 21037 21040
imp 21041 89
imp 21042 89
imp 1813 21043
imp 21044 89
imp 21045 89
imp 2671 21046
imp 21047 89
imp 21048 89
all 21049
imp 21050 89
imp 2846 1344
imp 21052 89
imp 21053 89
all 21054
imp 21055 89
imp 21056 21040
imp 21057 89
imp 21058 89
imp 1312 21059
imp 21060 89
imp 21061 89
imp 2832 21062
imp 21063 89
imp 21064 89
all 21065
imp 21066 89
imp 21067 119
imp 21051 21068
all 21069
all 21070
spec 2062 17 3959
spec 21071 127 21072
spec 21032 5 21073
spec 20994 1 21074
mp 2084 3959 3959
intro 21076
intro 21077
mp 2085 3959 21078
intro 21079
dne 21080
mp 1424 21081 3959
mp 2083 21075 21082
mp 2103 3959 3959
intro 21084
intro 21085
mp 2106 3959 21086
intro 21087
dne 21088
mp 1424 21089 3959
mp 2102 21083 21090
mp 119 3959 21091
intro 21092
mp 1464 20957 21093
intro 21094
dne 21095
intro 21096
intro 21097
gen 21098
gen 21099
gen 21100
gen 21101
mp 2113 20939 21102
intro 21103
imp 3724 1992
imp 21105 89
imp 21106 89
all 21107
imp 21108 89
imp 21109 2005
imp 21110 89
imp 21111 89
imp 2064 21112
imp 21113 89
imp 21114 89
imp 3710 21115
imp 21116 89
imp 21117 89
all 21118
= 1828 353
imp 21120 89
imp 1945 21121
imp 21122 89
imp 21123 89
all 21124
imp 21125 89
imp 19343 89
imp 1957 21127
imp 1956 21128
imp 21129 89
imp 21126 21130
imp 21131 89
imp 21132 89
imp 1914 21133
imp 21134 89
imp 21135 89
imp 1912 21136
imp 21137 89
imp 2646 2812
imp 21139 89
imp 21140 89
all 21141
imp 21142 89
imp 21143 2820
imp 21144 89
imp 21145 89
imp 2615 21146
imp 21147 89
imp 21148 89
imp 2614 21149
imp 21150 89
= 142 127
imp 21151 21152
imp 14023 21153
= 3314 820
imp 21155 89
imp 12229 21156
imp 21157 89
imp 21158 89
all 21159
imp 21160 89
= 4129 142
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
imp 10917 21166
imp 4128 21167
imp 21168 89
imp 21161 21169
imp 21170 89
imp 21171 89
imp 12215 21172
imp 21173 89
imp 21174 89
imp 12214 21175
imp 21176 89
= 353 5
imp 10928 21178
imp 21177 21179
all 21180
imp 4951 4936
imp 8498 11461
imp 21183 89
imp 21184 89
all 21185
imp 21186 89
imp 21187 11474
imp 21188 89
imp 21189 89
imp 21182 21190
imp 21191 89
imp 21192 89
imp 8484 21193
imp 21194 89
= 813 5
imp 10991 21196
imp 21195 21197
all 21198
all 21199
spec 19895 127 19919
spec 21200 5 21201
spec 21181 17 21202
spec 21154 1 21203
mp 21138 21204 3959
mp 21117 21205 3959
mp 12819 3959 21206
intro 21207
gen 21208
mp 21119 3959 21209
intro 21210
dne 21211
mp 37 3959 21212
intro 21213
gen 21214
mp 2039 3959 21215
intro 21216
dne 21217
intro 21218
intro 21219
gen 21220
gen 21221
gen 21222
gen 21223
mp 2063 21104 21224
intro 21225
imp 1911 89
= 8 353
imp 21228 89
all 21229
imp 21230 89
imp 21231 6401
imp 13825 21232
spec 229 127 3959
spec 21233 5 21234
imp 1945 2497
all 21236
imp 21237 1792
imp 1792 21237
imp 21239 89
imp 21238 21240
imp 1990 1991
all 21242
imp 2685 2811
all 21244
imp 3584 2879
all 21246
= 1807 127
imp 21248 89
all 21249
imp 21250 89
imp 21247 21251
imp 21251 21247
imp 21253 89
imp 21252 21254
imp 21255 89
imp 2695 21256
imp 21245 21257
imp 2608 21258
imp 2595 21259
imp 7419 10910
all 21261
imp 12229 2599
all 21263
= 1907 17
imp 21265 89
all 21266
imp 21267 89
imp 21264 21268
imp 21268 21264
imp 21270 89
imp 21269 21271
imp 21272 89
imp 4134 21273
imp 21262 21274
imp 10917 21275
imp 4128 21276
all 21277
imp 7854 1257
all 21279
imp 8498 798
all 21281
= 2609 17
imp 21283 89
all 21284
imp 21285 89
imp 21282 21286
imp 21286 21282
imp 21288 89
imp 21287 21289
imp 21290 89
imp 4257 21291
imp 21280 21292
imp 1268 21293
imp 4251 21294
all 21295
all 21296
imp 7982 1257
all 21298
imp 6421 798
all 21300
imp 21301 1792
imp 1792 21301
imp 21303 89
imp 21302 21304
imp 21305 89
imp 4347 21306
imp 21299 21307
imp 1268 21308
imp 4341 21309
all 21310
all 21311
all 21312
spec 1805 353 3959
spec 21313 127 21314
spec 21297 142 21315
spec 21278 5 21316
spec 21260 1 21317
= 2609 5
imp 21319 89
all 21320
imp 21321 89
imp 21322 89
imp 21323 4663
spec 349 353 3959
spec 21324 51 21325
mp 21227 21326 3959
mp 1956 21318 21327
mp 1957 21328 3959
imp 2828 21245
imp 10928 21262
all 21331
imp 7854 1258
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
imp 1268 4257
imp 4251 21338
imp 21339 89
imp 21337 21340
imp 21341 89
imp 21342 89
imp 408 21343
imp 21344 89
imp 21345 89
imp 7840 21346
imp 21347 89
imp 21348 21280
all 21349
all 21350
spec 1863 353 3959
spec 21351 142 21352
spec 21332 5 21353
spec 21330 1 21354
mp 2013 21355 3959
mp 21243 21329 21356
imp 2828 2819
imp 10928 10919
all 21359
imp 21348 21339
all 21361
all 21362
spec 1868 353 3959
spec 21363 142 21364
spec 21360 5 21365
spec 21358 1 21366
mp 2013 21367 3959
mp 1956 21368 21327
mp 1957 21369 3959
mp 2002 21357 21370
mp 21238 3959 3959
intro 21372
intro 21373
mp 21241 21371 21374
intro 21375
dne 21376
imp 19856 21247
imp 7419 2599
all 21379
imp 10928 21380
all 21381
imp 7854 798
all 21383
imp 21348 21384
all 21385
all 21386
spec 1875 353 3959
spec 21387 142 21388
spec 21382 127 21389
spec 21378 17 21390
mp 1974 21391 3959
mp 21237 21377 21392
mp 1792 21235 21393
imp 1990 2497
all 21395
imp 21396 17552
imp 17552 21396
imp 21398 89
imp 21397 21399
imp 1945 1946
all 21401
imp 3584 2811
all 21403
imp 2685 2879
all 21405
= 128 353
imp 21407 89
all 21408
imp 21409 89
imp 21406 21410
imp 21410 21406
imp 21412 89
imp 21411 21413
imp 21414 89
imp 2695 21415
imp 21404 21416
imp 2608 21417
imp 2595 21418
imp 5863 2599
all 21420
imp 21421 1792
imp 1792 21421
imp 21423 89
imp 21422 21424
imp 21425 89
imp 4134 21426
imp 21262 21427
imp 10917 21428
imp 4128 21429
all 21430
imp 4807 798
all 21432
imp 21433 13821
imp 13821 21433
imp 21435 89
imp 21434 21436
imp 21437 89
imp 4257 21438
imp 21280 21439
imp 1268 21440
imp 4251 21441
all 21442
all 21443
spec 21313 5 21314
spec 21444 142 21445
spec 21431 127 21446
spec 21419 17 21447
mp 1956 21448 21327
mp 1957 21449 3959
imp 19856 21404
spec 21332 127 21353
spec 21451 17 21452
mp 1974 21453 3959
mp 21402 21450 21454
imp 19856 2819
spec 21360 127 21365
spec 21456 17 21457
mp 1974 21458 3959
mp 1956 21459 21327
mp 1957 21460 3959
mp 1963 21455 21461
mp 21397 3959 3959
intro 21463
intro 21464
mp 21400 21462 21465
intro 21466
dne 21467
imp 2828 21406
spec 21382 5 21389
spec 21469 1 21470
mp 2013 21471 3959
mp 21396 21468 21472
mp 17552 21394 21473
mp 395 3959 21474
intro 21475
imp 1990 1880
imp 21477 89
imp 21478 89
all 21479
imp 21480 89
imp 1886 2002
imp 1956 21482
imp 21483 89
imp 21481 21484
imp 21485 89
imp 21486 89
imp 1878 21487
imp 21488 89
imp 21489 89
imp 1975 21490
imp 21491 89
imp 1877 295
imp 2685 1880
imp 21494 89
imp 21495 89
all 21496
imp 21497 89
imp 1886 2695
imp 2595 21499
imp 21500 89
imp 21498 21501
imp 21502 89
imp 21503 89
imp 21493 21504
imp 21505 89
imp 21506 89
imp 2671 21507
imp 21508 89
imp 21509 295
imp 7419 1880
imp 21511 89
imp 21512 89
all 21513
imp 21514 89
imp 1886 4134
imp 4128 21516
imp 21517 89
imp 21515 21518
imp 21519 89
imp 21520 89
imp 1878 21521
imp 21522 89
imp 21523 89
imp 7403 21524
imp 21525 89
imp 21526 320
all 21527
spec 1900 353 3959
spec 21528 5 21529
spec 21510 1 21530
imp 206 295
= 1828 5
imp 21533 89
imp 2685 21534
imp 21535 89
imp 21536 89
all 21537
imp 21538 89
imp 207 2659
imp 2595 21540
imp 21541 89
imp 21539 21542
imp 21543 89
imp 21544 89
imp 21532 21545
imp 21546 89
imp 21547 89
imp 2671 21548
imp 21549 89
subst 21550 142 0 3959 3959
mp 21492 21531 21551
subst 321 5 0 21552 4001
imp 1877 1311
imp 17432 89
imp 1945 21555
imp 21556 89
imp 21557 89
all 21558
imp 21559 89
imp 1886 1963
imp 1956 21561
imp 21562 89
imp 21560 21563
imp 21564 89
imp 21565 89
imp 21554 21566
imp 21567 89
imp 21568 89
imp 1912 21569
imp 21570 89
imp 1877 1913
imp 3584 1880
imp 21573 89
imp 21574 89
all 21575
imp 21576 89
imp 21577 21501
imp 21578 89
imp 21579 89
imp 21572 21580
imp 21581 89
imp 21582 89
imp 3570 21583
imp 21584 89
imp 21585 1913
spec 21528 127 21529
spec 21586 17 21587
imp 206 1913
= 3314 5
imp 21590 89
imp 3584 21591
imp 21592 89
imp 21593 89
all 21594
imp 21595 89
imp 207 11886
imp 2595 21597
imp 21598 89
imp 21596 21599
imp 21600 89
imp 21601 89
imp 21589 21602
imp 21603 89
imp 21604 89
imp 3570 21605
imp 21606 89
subst 21607 142 0 3959 3959
mp 21571 21588 21608
subst 6401 0 5 21553 21609
mp 395 3959 21610
intro 21611
mp 1957 21476 21612
intro 21613
dne 21614
mp 395 3959 21615
intro 21616
imp 2828 2671
imp 10928 7403
all 21619
imp 21348 7840
all 21621
all 21622
spec 1905 353 3959
spec 21623 142 21624
spec 21620 5 21625
spec 21618 1 21626
mp 2013 21627 3959
mp 1911 21628 3959
subst 321 5 0 21629 4001
imp 19856 3570
spec 21620 127 21625
spec 21631 17 21632
mp 1974 21633 3959
mp 1911 21634 3959
subst 6401 0 5 21630 21635
mp 395 3959 21636
intro 21637
mp 21227 21617 21638
intro 21639
dne 21640
intro 21641
intro 21642
gen 21643
gen 21644
gen 21645
gen 21646
gen 21647
gen 21648
mp 2021 21226 21649
intro 21650
mp 1205 3959 3959
intro 21652
mp 1276 3959 3959
intro 21654
intro 21655
mp 1278 3959 21656
intro 21657
dne 21658
mp 1276 21653 21659
intro 21660
mp 1263 3959 3959
intro 21662
intro 21663
mp 1278 3959 21664
intro 21665
dne 21666
mp 1263 21661 21667
intro 21668
mp 1279 3959 3959
intro 21670
intro 21671
mp 1281 3959 21672
intro 21673
dne 21674
mp 1279 21669 21675
intro 21676
mp 408 3959 3959
intro 21678
intro 21679
mp 1281 3959 21680
intro 21681
dne 21682
mp 408 21677 21683
intro 21684
mp 1282 3959 3959
intro 21686
intro 21687
mp 1284 3959 21688
intro 21689
dne 21690
mp 1282 21685 21691
intro 21692
mp 1206 3959 3959
intro 21694
intro 21695
mp 1284 3959 21696
intro 21697
dne 21698
mp 1206 21693 21699
intro 21700
mp 1285 21701 3959
intro 21702
intro 21703
gen 21704
gen 21705
gen 21706
gen 21707
mp 1906 21651 21708
intro 21709
mp 1877 3959 4071
intro 21711
mp 1888 3959 3959
intro 21713
intro 21714
mp 1890 3959 21715
intro 21716
dne 21717
mp 1888 21712 21718
intro 21719
mp 1885 3959 3959
intro 21721
intro 21722
mp 1890 3959 21723
intro 21724
dne 21725
mp 1885 21720 21726
intro 21727
mp 1891 3959 3959
intro 21729
intro 21730
mp 1893 3959 21731
intro 21732
dne 21733
mp 1891 21728 21734
intro 21735
mp 1878 3959 3959
intro 21737
intro 21738
mp 1893 3959 21739
intro 21740
dne 21741
mp 1878 21736 21742
intro 21743
mp 1894 3959 3959
intro 21745
intro 21746
mp 1896 3959 21747
intro 21748
dne 21749
mp 1894 21744 21750
intro 21751
mp 1310 3959 3959
intro 21753
intro 21754
mp 1896 3959 21755
intro 21756
dne 21757
mp 1310 21752 21758
intro 21759
mp 1897 21760 3959
intro 21761
gen 21762
gen 21763
gen 21764
mp 1901 21710 21765
intro 21766
spec 796 5 3959
imp 1827 1829
imp 1974 21769
imp 3584 2648
imp 21771 89
imp 21772 89
all 21773
imp 21774 89
imp 21775 2662
imp 21776 89
imp 21777 89
imp 12195 21778
imp 21779 89
imp 21780 89
imp 3570 21781
imp 21782 89
imp 1945 1991
imp 21783 21784
all 21785
imp 2846 2811
imp 11433 21787
all 21788
all 21789
imp 4242 1830
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
= 4252 17
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
imp 1354 21800
imp 4251 21801
imp 21802 89
imp 21795 21803
imp 21804 89
imp 21805 89
imp 1813 21806
imp 21807 89
imp 21808 89
imp 4211 21809
imp 21810 89
imp 7419 1257
imp 21811 21812
all 21813
all 21814
all 21815
spec 1857 142 3959
spec 21816 127 21817
spec 21790 17 21818
spec 21786 5 21819
spec 21770 1 21820
mp 1851 21821 3959
mp 1256 21822 3959
mp 1257 21768 21823
intro 21824
intro 21825
gen 21826
intro 21827
gen 21828
gen 21829
gen 21830
gen 21831
mp 1876 21767 21832
intro 21833
mp 1267 3959 3959
mp 1268 21835 3959
intro 21836
mp 1276 21837 21659
intro 21838
mp 1263 21839 21667
intro 21840
mp 1279 21841 21675
intro 21842
mp 408 21843 21683
intro 21844
mp 1282 21845 21691
intro 21846
mp 1206 21847 21699
intro 21848
mp 1285 21849 3959
intro 21850
intro 21851
intro 21852
gen 21853
gen 21854
gen 21855
gen 21856
mp 1869 21834 21857
intro 21858
intro 21823
gen 21860
intro 21861
gen 21862
gen 21863
gen 21864
gen 21865
mp 1864 21859 21866
intro 21867
= 12147 142
imp 1816 1679
imp 21870 89
imp 21871 89
imp 534 21872
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
all 21878
imp 21879 89
imp 1934 20279
imp 21881 89
imp 21882 89
imp 534 21883
imp 21884 89
imp 21885 89
all 21886
imp 21887 89
imp 21888 89
all 21889
imp 21890 89
imp 1945 119
imp 21891 21892
imp 3573 16402
imp 21894 89
imp 21895 89
imp 534 21896
imp 21897 89
imp 21898 89
all 21899
imp 21900 89
imp 21901 89
all 21902
imp 21903 89
imp 3584 119
imp 21904 21905
all 21906
imp 7408 1588
imp 21908 89
imp 21909 89
imp 534 21910
imp 21911 89
imp 21912 89
all 21913
imp 21914 89
imp 21915 89
all 21916
imp 21917 89
imp 7419 119
imp 21918 21919
all 21920
all 21921
spec 1604 353 3959
spec 21922 127 21923
spec 21907 1 21924
spec 21893 5 21925
mp 1827 21926 3959
mp 21880 21927 3959
subst 1946 1 5 21928 3959
intro 21929
mp 1829 3959 3959
intro 21931
intro 21932
mp 1831 3959 21933
intro 21934
dne 21935
mp 1829 21930 21936
intro 21937
mp 1827 3959 3959
intro 21939
intro 21940
mp 1831 3959 21941
intro 21942
dne 21943
mp 1827 21938 21944
intro 21945
mp 1832 21946 3959
mp 21869 3959 21947
intro 21948
gen 21949
mp 1834 3959 21950
intro 21951
dne 21952
intro 21953
mp 1842 3959 3959
intro 21955
intro 21956
mp 1844 3959 21957
intro 21958
dne 21959
mp 1842 21954 21960
intro 21961
mp 1835 3959 3959
intro 21963
intro 21964
mp 1844 3959 21965
intro 21966
dne 21967
mp 1835 21962 21968
intro 21969
mp 1845 3959 3959
intro 21971
intro 21972
mp 1847 3959 21973
intro 21974
dne 21975
mp 1845 21970 21976
intro 21977
mp 1813 3959 3959
intro 21979
intro 21980
mp 1847 3959 21981
intro 21982
dne 21983
mp 1813 21978 21984
intro 21985
mp 1848 3959 3959
intro 21987
intro 21988
mp 1850 3959 21989
intro 21990
dne 21991
mp 1848 21986 21992
intro 21993
mp 1812 3959 3959
intro 21995
intro 21996
mp 1850 3959 21997
intro 21998
dne 21999
mp 1812 21994 22000
intro 22001
mp 1851 22002 3959
intro 22003
intro 22004
gen 22005
gen 22006
gen 22007
gen 22008
gen 22009
mp 1858 21868 22010
intro 22011
imp 1743 89
all 22013
imp 958 1931
all 22015
all 22016
imp 22017 1036
imp 22018 89
imp 22019 89
imp 534 22020
imp 22021 89
imp 22022 89
all 22023
imp 22024 89
imp 22025 89
all 22026
imp 22027 89
imp 22028 89
all 22029
imp 22030 89
spec 1483 142 3959
spec 22031 5 22032
imp 2974 89
all 22034
imp 958 2632
all 22036
all 22037
imp 22038 1036
imp 22039 89
imp 22040 89
imp 534 22041
imp 22042 89
imp 22043 89
all 22044
imp 22045 89
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
all 22050
imp 22051 89
spec 1483 353 3959
spec 22052 142 22053
= 18777 353
imp 22055 89
all 22056
imp 22057 89
= 18777 2517
imp 22059 89
all 22060
imp 22061 89
* 18941 1
= 22063 163
imp 22064 89
all 22065
imp 22066 89
imp 22067 4133
imp 1268 22068
* 161 1
= 22070 389
imp 22071 89
all 22072
imp 22073 89
imp 22074 1488
imp 1354 22075
all 22076
spec 1707 5 3959
spec 22077 813 22078
spec 22069 17 22079
subst 17431 12147 142 3959 17436
subst 7483 12147 0 17434 22081
mp 1913 3959 22082
intro 22083
mp 1448 22080 22084
= 22063 5
imp 22086 89
all 22087
imp 22088 89
subst 22089 142 12147 22081 3959
mp 22062 22085 22090
mp 14011 3959 22091
intro 22092
= 18777 5
imp 22094 89
all 22095
imp 22096 89
= 22063 17
imp 22098 89
all 22099
imp 22100 89
imp 1488 22089
imp 22101 22102
* 19110 1
= 22104 17
imp 22105 89
all 22106
imp 22107 89
= 22104 5
imp 22109 89
all 22110
imp 22111 89
imp 1488 22112
imp 22108 22113
all 22114
spec 1492 1494 3959
spec 22115 1 22116
spec 22103 142 22117
imp 7179 1931
all 22119
all 22120
s 19110
+ 22122 1
= 22123 7185
imp 22124 89
all 22125
imp 22126 89
+ 7190 19110
= 17 22128
imp 22129 89
all 22130
imp 22131 89
imp 22132 89
imp 22127 22133
imp 22134 89
imp 22135 89
imp 22121 22136
imp 22137 89
imp 22138 89
imp 534 22139
imp 22140 89
imp 22141 89
all 22142
imp 22143 89
imp 22144 89
all 22145
imp 22146 89
= 352 813
imp 22148 89
all 22149
imp 22150 89
imp 20213 2632
all 22152
all 22153
* 353 1713
s 22155
+ 22156 1
= 22157 20219
imp 22158 89
all 22159
imp 22160 89
+ 20224 22155
= 17 22162
imp 22163 89
all 22164
imp 22165 89
imp 22166 89
imp 22161 22167
imp 22168 89
imp 22169 89
imp 22154 22170
imp 22171 89
imp 22172 89
imp 534 22173
imp 22174 89
imp 22175 89
all 22176
imp 22177 89
imp 22178 89
all 22179
imp 22180 89
imp 14181 22089
imp 22181 22182
imp 12921 22183
= 4480 965
imp 22185 89
all 22186
imp 22187 89
imp 3010 4105
all 22189
all 22190
= 352 3016
imp 22192 89
all 22193
imp 22194 89
+ 3021 142
= 17 22196
imp 22197 89
all 22198
imp 22199 89
imp 22200 89
imp 22195 22201
imp 22202 89
imp 22203 89
imp 22191 22204
imp 22205 89
imp 22206 89
imp 534 22207
imp 22208 89
imp 22209 89
all 22210
imp 22211 89
imp 22212 89
all 22213
imp 22214 89
imp 4977 4105
all 22216
all 22217
imp 22218 4996
imp 22219 89
imp 22220 89
imp 534 22221
imp 22222 89
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
all 22227
imp 22228 89
imp 22229 1488
imp 22215 22230
imp 22188 22231
all 22232
= 10753 127
imp 22234 89
all 22235
imp 22236 89
imp 7720 4228
all 22238
all 22239
= 352 7726
imp 22241 89
all 22242
imp 22243 89
+ 7731 142
= 17 22245
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
imp 22244 22250
imp 22251 89
imp 22252 89
imp 22240 22253
imp 22254 89
imp 22255 89
imp 534 22256
imp 22257 89
imp 22258 89
all 22259
imp 22260 89
imp 22261 89
all 22262
imp 22263 89
imp 7854 1488
imp 22264 22265
imp 22237 22266
all 22267
all 22268
imp 4321 1679
imp 22270 89
imp 22271 89
imp 534 22272
imp 22273 89
imp 22274 89
all 22275
imp 22276 89
imp 22277 89
all 22278
imp 22279 89
imp 7982 1488
imp 22280 22281
imp 147 22282
all 22283
all 22284
all 22285
spec 1697 813 3959
spec 22286 258 22287
spec 22269 353 22288
spec 22233 1494 22289
spec 22184 1 22290
= 1907 142
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
spec 21324 127 21325
mp 22296 22297 3959
mp 22151 22291 22298
imp 3713 1679
imp 22300 89
imp 22301 89
imp 534 22302
imp 22303 89
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
all 22308
imp 22309 89
* 127 1713
s 22311
+ 22312 1
= 22313 20219
imp 22314 89
all 22315
imp 22316 89
+ 20224 22311
= 17 22318
imp 22319 89
all 22320
imp 22321 89
imp 22322 89
imp 22317 22323
imp 22324 89
imp 22325 89
imp 22154 22326
imp 22327 89
imp 22328 89
imp 534 22329
imp 22330 89
imp 22331 89
all 22332
imp 22333 89
imp 22334 89
all 22335
imp 22336 89
imp 2646 22337
imp 1052 4105
all 22339
all 22340
* 127 1915
s 22342
+ 22343 1
= 22344 1061
imp 22345 89
all 22346
imp 22347 89
+ 1066 22342
= 17 22349
imp 22350 89
all 22351
imp 22352 89
imp 22353 89
imp 22348 22354
imp 22355 89
imp 22356 89
imp 22341 22357
imp 22358 89
imp 22359 89
imp 534 22360
imp 22361 89
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
all 22366
imp 22367 89
imp 11496 22368
all 22369
spec 1200 813 3959
spec 22370 127 22371
spec 22338 5 22372
mp 22310 22373 3959
mp 22147 22299 22374
mp 2974 22375 3959
mp 22097 22118 22376
imp 14181 2497
spec 22378 1 3959
mp 2974 22379 3959
mp 685 22377 22380
mp 22058 22093 22381
intro 22382
imp 2646 1946
spec 22384 5 3959
mp 22310 22385 3959
mp 21869 22383 22386
mp 89 3959 22387
intro 22388
gen 22389
mp 22035 22054 22390
intro 22391
dne 22392
mp 89 3959 22393
intro 22394
gen 22395
mp 22014 22033 22396
intro 22397
dne 22398
intro 22399
dne 22400
intro 22401
mp 1793 3959 22402
imp 3724 89
all 22404
spec 22052 17 22053
imp 1488 1273
imp 19403 22407
all 22408
spec 1492 5 3959
spec 22409 1 22410
spec 1490 142 22411
imp 2963 16402
imp 22413 89
imp 22414 89
imp 534 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 22420 89
all 22421
imp 22422 89
= 2609 353
imp 22424 89
all 22425
imp 22426 89
imp 14170 20021
imp 22428 89
imp 22429 89
imp 534 22430
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
imp 2646 1358
imp 22438 22439
imp 22427 22440
= 4033 813
imp 22442 89
all 22443
imp 22444 89
imp 22218 20047
imp 22446 89
imp 22447 89
imp 534 22448
imp 22449 89
imp 22450 89
all 22451
imp 22452 89
imp 22453 89
all 22454
imp 22455 89
imp 4119 1488
imp 22456 22457
imp 22445 22458
all 22459
= 4206 127
imp 22461 89
all 22462
imp 22463 89
imp 7665 4228
all 22465
all 22466
= 352 7671
imp 22468 89
all 22469
imp 22470 89
+ 7676 142
= 17 22472
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
imp 22471 22477
imp 22478 89
imp 22479 89
imp 22467 22480
imp 22481 89
imp 22482 89
imp 534 22483
imp 22484 89
imp 22485 89
all 22486
imp 22487 89
imp 22488 89
all 22489
imp 22490 89
imp 22491 22265
imp 22464 22492
all 22493
all 22494
spec 22286 353 22287
spec 22495 127 22496
spec 22460 5 22497
spec 22441 1 22498
mp 22295 22499 3959
mp 22423 22500 3959
mp 3724 22501 3959
mp 1488 22412 22502
spec 683 17 3959
spec 22384 1 3959
mp 3724 22505 3959
mp 1829 22504 22506
intro 22507
mp 685 22503 22508
mp 18253 3959 22509
intro 22510
gen 22511
mp 22405 22406 22512
intro 22513
dne 22514
intro 22515
gen 22516
intro 22517
mp 1794 22403 22518
intro 22519
intro 22520
intro 22521
intro 22522
intro 22523
gen 22524
gen 22525
gen 22526
gen 22527
gen 22528
mp 1806 22012 22529
intro 22530
spec 598 1 3959
= 142 208
imp 22533 89
all 22534
spec 213 127 3959
mp 1354 22536 3959
= 163 17
* 163 208
= 22539 235
* 161 208
* 127 208
= 22541 22542
= 161 127
imp 22543 22544
* 1628 208
= 22546 236
= 1628 5
imp 22547 22548
all 22549
spec 244 163 3959
spec 22550 17 22551
spec 22545 1 22552
= 22070 302
* 161 353
= 22555 1
* 2710 17
= 22557 1
= 1746 5321
spec 66 142 3959
spec 22559 17 22560
subst 22558 161 2512 22561 3959
= 1 22557
* 17263 17
= 22564 1
* 142 2507
= 22566 1
* 12157 142
spec 16578 142 16579
= 22555 5321
spec 12641 5 12642
refl 17487
law 22572
subst 22570 163 12157 22571 22573
= 1 22555
* 142 70
= 22070 22576
spec 16565 5 16566
spec 22577 142 22578
subst 22575 17487 17478 22579 22573
subst 22567 17487 22568 22574 22580
subst 22567 22568 16517 22569 22581
* 142 4695
= 22583 1269
spec 22559 5 22560
refl 17501
law 22586
subst 22584 389 12151 22585 22587
* 17263 1
* 142 1746
= 22589 22590
spec 16565 142 16566
spec 22591 5 22592
subst 22565 17501 17478 22588 22593
subst 22565 17478 16517 22582 22594
= 22557 1828
spec 22559 127 22560
refl 17461
law 22598
subst 22596 379 11098 22597 22599
subst 22558 17475 16517 22595 22600
subst 22563 17461 16517 22601 22599
subst 22556 22568 16517 22569 22574
subst 22556 16517 17461 22602 22603
subst 22556 17461 2512 22562 22604
subst 22554 142 208 3959 22605
mp 22540 22553 22606
mp 22538 3959 22607
intro 22608
gen 22609
mp 22535 22537 22610
intro 22611
dne 22612
mp 1485 22532 22613
intro 22614
mp 600 3959 22615
intro 22616
gen 22617
mp 1702 3959 22618
intro 22619
dne 22620
intro 22621
intro 22622
gen 22623
gen 22624
gen 22625
mp 1708 22531 22626
intro 22627
spec 22052 1 22053
= 3383 1761
imp 22630 89
all 22631
imp 22632 89
+ 1766 353
= 17 22634
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
imp 22633 22639
imp 22640 89
imp 22641 89
imp 1934 22642
imp 22643 89
imp 22644 89
imp 534 22645
imp 22646 89
imp 22647 89
all 22648
imp 22649 89
imp 22650 89
all 22651
imp 22652 89
= 16363 1761
imp 22654 89
all 22655
imp 22656 89
+ 1766 4710
= 17 22658
imp 22659 89
all 22660
imp 22661 89
imp 22662 89
imp 22657 22663
imp 22664 89
imp 22665 89
imp 1934 22666
imp 22667 89
imp 22668 89
imp 534 22669
imp 22670 89
imp 22671 89
all 22672
imp 22673 89
imp 22674 89
all 22675
imp 22676 89
s 4726
+ 22678 1
= 22679 2926
imp 22680 89
all 22681
imp 22682 89
+ 2931 4726
= 17 22684
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
imp 22683 22689
imp 22690 89
imp 22691 89
imp 3573 22692
imp 22693 89
imp 22694 89
imp 534 22695
imp 22696 89
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
all 22701
imp 22702 89
imp 3584 5831
imp 22703 22704
imp 12218 14614
imp 22706 89
imp 22707 89
imp 534 22708
imp 22709 89
imp 22710 89
all 22711
imp 22712 89
imp 22713 89
all 22714
imp 22715 89
imp 12229 119
imp 22716 22717
all 22718
imp 7843 1588
imp 22720 89
imp 22721 89
imp 534 22722
imp 22723 89
imp 22724 89
all 22725
imp 22726 89
imp 22727 89
all 22728
imp 22729 89
imp 7854 119
imp 22730 22731
all 22732
all 22733
spec 1604 813 3959
spec 22734 142 22735
spec 22719 302 22736
spec 22705 17 22737
imp 812 2632
all 22739
all 22740
= 22679 20518
imp 22742 89
all 22743
imp 22744 89
* 1 20518
+ 22746 4726
= 17 22747
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
imp 22745 22752
imp 22753 89
imp 22754 89
imp 22741 22755
imp 22756 89
imp 22757 89
imp 534 22758
imp 22759 89
imp 22760 89
all 22761
imp 22762 89
imp 22763 89
all 22764
imp 22765 89
+ 1915 820
= 184 22767
imp 22768 89
all 22769
imp 22770 89
imp 22771 2632
all 22772
all 22773
s 4771
+ 22775 1
+ 998 353
s 22777
* 22778 5
s 22779
= 22776 22780
imp 22781 89
all 22782
imp 22783 89
* 1 22780
+ 22785 4771
= 17 22786
imp 22787 89
all 22788
imp 22789 89
imp 22790 89
imp 22784 22791
imp 22792 89
imp 22793 89
imp 22774 22794
imp 22795 89
imp 22796 89
imp 534 22797
imp 22798 89
imp 22799 89
all 22800
imp 22801 89
imp 22802 89
all 22803
imp 22804 89
imp 2846 22805
imp 12083 4105
all 22807
all 22808
s 4728
+ 22810 1
= 22811 12090
imp 22812 89
all 22813
imp 22814 89
+ 12095 4728
= 17 22816
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
imp 22815 22821
imp 22822 89
imp 22823 89
imp 22809 22824
imp 22825 89
imp 22826 89
imp 534 22827
imp 22828 89
imp 22829 89
all 22830
imp 22831 89
imp 22832 89
all 22833
imp 22834 89
imp 11496 22835
all 22836
= 4480 2926
imp 22838 89
all 22839
imp 22840 89
+ 2931 813
= 17 22842
imp 22843 89
all 22844
imp 22845 89
imp 22846 89
imp 22841 22847
imp 22848 89
imp 22849 89
imp 2963 22850
imp 22851 89
imp 22852 89
imp 534 22853
imp 22854 89
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
all 22859
imp 22860 89
imp 16418 4228
all 22862
all 22863
imp 22864 16439
imp 22865 89
imp 22866 89
imp 534 22867
imp 22868 89
imp 22869 89
all 22870
imp 22871 89
imp 22872 89
all 22873
imp 22874 89
imp 11576 22875
all 22876
all 22877
imp 14181 22878
spec 12138 353 12139
spec 22879 127 22880
mp 22861 22881 3959
spec 22837 5 22882
spec 22806 1 22883
mp 22028 22884 3959
subst 22766 780 142 3959 22885
mp 22677 22738 22886
mp 22653 22887 3959
= 302 302
= 1269 389
imp 22890 89
spec 22891 1 3959
mp 22889 22892 17388
intro 22893
subst 1750 302 17 22888 22894
mp 2396 3959 22895
intro 22896
gen 22897
mp 22030 22629 22898
intro 22899
dne 22900
mp 600 3959 22901
intro 22902
gen 22903
mp 146 3959 22904
intro 22905
dne 22906
intro 22907
intro 22908
intro 22909
gen 22910
gen 22911
gen 22912
gen 22913
gen 22914
mp 1698 22628 22915
intro 22916
+ 965 1048
= 184 22918
imp 22919 89
all 22920
imp 22921 89
imp 22922 1226
all 22923
all 22924
+ 813 351
s 22926
* 22927 5
s 22928
= 1630 22929
imp 22930 89
all 22931
imp 22932 89
* 1 22929
+ 22934 1628
= 17 22935
imp 22936 89
all 22937
imp 22938 89
imp 22939 89
imp 22933 22940
imp 22941 89
imp 22942 89
imp 22925 22943
imp 22944 89
imp 22945 89
imp 534 22946
imp 22947 89
imp 22948 89
all 22949
imp 22950 89
imp 22951 89
all 22952
imp 22953 89
imp 12437 22954
all 22955
imp 1661 22956
all 22957
imp 14108 1525
imp 22959 89
imp 22960 89
imp 534 22961
imp 22962 89
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
all 22967
imp 22968 89
= 184 10498
imp 22970 89
all 22971
imp 22972 89
imp 22973 1328
all 22974
all 22975
* 8360 5
s 22977
= 12014 22978
imp 22979 89
all 22980
imp 22981 89
* 1 22978
+ 22983 379
= 17 22984
imp 22985 89
all 22986
imp 22987 89
imp 22988 89
imp 22982 22989
imp 22990 89
imp 22991 89
imp 22976 22992
imp 22993 89
imp 22994 89
imp 534 22995
imp 22996 89
imp 22997 89
all 22998
imp 22999 89
imp 23000 89
all 23001
imp 23002 89
imp 22969 23003
all 23004
ind 1661
+ 965 0
= 184 23007
imp 23008 89
all 23009
imp 23010 89
imp 23011 1226
all 23012
all 23013
* 8362 5
s 23015
= 374 23016
imp 23017 89
all 23018
imp 23019 89
* 1 23016
+ 23021 127
= 17 23022
imp 23023 89
all 23024
imp 23025 89
imp 23026 89
imp 23020 23027
imp 23028 89
imp 23029 89
imp 23014 23030
imp 23031 89
imp 23032 89
imp 534 23033
imp 23034 89
imp 23035 89
all 23036
imp 23037 89
imp 23038 89
all 23039
imp 23040 89
= 1 69
imp 13950 1298
spec 1538 127 3959
spec 23043 1 23044
mp 22969 23045 3959
subst 3661 1 51 23046 5894
spec 53 5 3959
subst 17589 51 1 23047 23048
refl 59
law 23050
subst 23042 59 5 23049 23051
imp 812 1226
all 23053
all 23054
= 3383 20518
imp 23056 89
all 23057
imp 23058 89
+ 22746 353
= 17 23060
imp 23061 89
all 23062
imp 23063 89
imp 23064 89
imp 23059 23065
imp 23066 89
imp 23067 89
imp 23055 23068
imp 23069 89
imp 23070 89
imp 534 23071
imp 23072 89
imp 23073 89
all 23074
imp 23075 89
imp 23076 89
all 23077
imp 23078 89
= 1 10523
refl 5538
law 23081
subst 23080 5538 17 10527 23082
subst 23079 17 5538 23083 3959
subst 23041 5 59 23052 23084
intro 23085
gen 23086
mp 23005 23006 23087
imp 12384 1729
all 23089
all 23090
imp 23091 12404
imp 23092 89
imp 23093 89
imp 534 23094
imp 23095 89
imp 23096 89
all 23097
imp 23098 89
imp 23099 89
all 23100
imp 23101 89
= 5 5329
imp 23103 89
imp 3724 23104
imp 23105 89
imp 23106 89
all 23107
imp 23108 89
imp 23102 23109
imp 1052 1931
all 23111
all 23112
imp 23113 1552
imp 23114 89
imp 23115 89
imp 534 23116
imp 23117 89
imp 23118 89
all 23119
imp 23120 89
imp 23121 89
all 23122
imp 23123 89
= 5 10342
imp 23125 89
imp 2846 23126
imp 23127 89
imp 23128 89
all 23129
imp 23130 89
imp 23124 23131
all 23132
spec 1574 142 3959
spec 23133 5 23134
spec 23110 1 23135
mp 12437 23136 3959
+ 998 1759
= 184 23138
imp 23139 89
all 23140
imp 23141 89
imp 23142 1729
all 23143
all 23144
s 6991
+ 23146 1
+ 820 354
s 23148
* 23149 5
s 23150
= 23147 23151
imp 23152 89
all 23153
imp 23154 89
* 1 23151
+ 23156 6991
= 17 23157
imp 23158 89
all 23159
imp 23160 89
imp 23161 89
imp 23155 23162
imp 23163 89
imp 23164 89
imp 23145 23165
imp 23166 89
imp 23167 89
imp 534 23168
imp 23169 89
imp 23170 89
all 23171
imp 23172 89
imp 23173 89
all 23174
imp 23175 89
+ 1713 2924
= 184 23177
imp 23178 89
all 23179
imp 23180 89
imp 23181 1931
all 23182
all 23183
s 22918
* 23185 5
s 23186
= 374 23187
imp 23188 89
all 23189
imp 23190 89
* 1 23187
+ 23192 127
= 17 23193
imp 23194 89
all 23195
imp 23196 89
imp 23197 89
imp 23191 23198
imp 23199 89
imp 23200 89
imp 23184 23201
imp 23202 89
imp 23203 89
imp 534 23204
imp 23205 89
imp 23206 89
all 23207
imp 23208 89
imp 23209 89
all 23210
imp 23211 89
* 302 353
* 389 813
= 23214 1
* 127 5321
* 142 1494
= 23217 1269
subst 321 5 5321 3959 4001
refl 23216
law 23220
subst 23218 5321 5 23219 23221
* 1 1171
= 1 23217
= 23217 1
* 1564 353
spec 16548 353 16549
= 23214 5329
refl 23213
law 23229
subst 23228 302 1564 16554 23230
= 1 23214
spec 16561 353 16567
subst 23232 23213 23216 23233 23230
subst 23225 23213 23226 23231 23234
subst 23225 23226 23223 23227 23235
subst 23224 23216 23223 23236 23221
subst 23215 23226 23223 23227 23231
subst 23215 23223 23216 23237 23238
subst 23215 23216 163 23222 23239
imp 812 1931
all 23241
all 23242
* 4726 998
s 23244
+ 23245 1
= 23246 20518
imp 23247 89
all 23248
imp 23249 89
+ 22746 23244
= 17 23251
imp 23252 89
all 23253
imp 23254 89
imp 23255 89
imp 23250 23256
imp 23257 89
imp 23258 89
imp 23243 23259
imp 23260 89
imp 23261 89
imp 534 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
imp 23267 89
all 23268
imp 23269 89
+ 142 183
s 14161
= 23272 1
+ 51 6399
+ 353 258
= 1 23275
= 23275 1
+ 142 4006
+ 353 9809
= 23279 1
+ 51 148
+ 51 14161
= 23282 246
refl 23281
law 23284
subst 23283 148 6399 14163 23285
spec 9821 17 9827
subst 23280 23281 23274 23286 23287
= 23275 1807
refl 23271
law 23290
subst 23289 183 4006 10537 23291
subst 23277 23278 23274 23288 23292
subst 23276 23271 23274 23293 23291
+ 6399 51
+ 127 353
+ 23296 51
= 23297 1
+ 17 9771
spec 10553 142 10559
+ 17 9760
+ 127 8352
= 23302 128
refl 23301
law 23304
subst 23303 9760 9771 9787 23305
+ 23296 1
+ 127 1807
= 23307 23308
spec 10607 142 10608
spec 23309 51 23310
subst 23298 23301 23299 23306 23311
subst 23298 23299 23274 23300 23312
s 6399
= 1 23297
+ 6399 0
s 23316
+ 23296 0
s 23318
= 23319 208
add0 6399
law 23321
refl 23317
law 23323
subst 23320 23316 6399 23322 23324
addS 6399 0
law 23326
subst 23298 23317 23314 23325 23327
refl 23295
law 23329
subst 23315 23295 23314 23328 23330
= 23272 208
refl 454
law 23333
subst 23332 148 6399 14163 23334
subst 23273 23314 23295 23331 23335
subst 23273 23295 23274 23313 23336
subst 23273 23274 23271 23294 23337
imp 3321 1729
all 23339
all 23340
= 16363 3328
imp 23342 89
all 23343
imp 23344 89
+ 3333 4710
= 17 23346
imp 23347 89
all 23348
imp 23349 89
imp 23350 89
imp 23345 23351
imp 23352 89
imp 23353 89
imp 23341 23354
imp 23355 89
imp 23356 89
imp 534 23357
imp 23358 89
imp 23359 89
all 23360
imp 23361 89
imp 23362 89
all 23363
imp 23364 89
imp 11842 1931
all 23366
all 23367
imp 23368 11862
imp 23369 89
imp 23370 89
imp 534 23371
imp 23372 89
imp 23373 89
all 23374
imp 23375 89
imp 23376 89
all 23377
imp 23378 89
s 11838
= 184 23380
imp 23381 89
all 23382
imp 23383 89
imp 23384 1931
all 23385
all 23386
s 19072
+ 23388 1
s 11846
* 23390 5
s 23391
= 23389 23392
imp 23393 89
all 23394
imp 23395 89
* 1 23392
+ 23397 19072
= 17 23398
imp 23399 89
all 23400
imp 23401 89
imp 23402 89
imp 23396 23403
imp 23404 89
imp 23405 89
imp 23387 23406
imp 23407 89
imp 23408 89
imp 534 23409
imp 23410 89
imp 23411 89
all 23412
imp 23413 89
imp 23414 89
all 23415
imp 23416 89
imp 23379 23417
imp 1052 2632
all 23419
all 23420
= 22313 1061
imp 23422 89
all 23423
imp 23424 89
+ 1066 22311
= 17 23426
imp 23427 89
all 23428
imp 23429 89
imp 23430 89
imp 23425 23431
imp 23432 89
imp 23433 89
imp 23421 23434
imp 23435 89
imp 23436 89
imp 534 23437
imp 23438 89
imp 23439 89
all 23440
imp 23441 89
imp 23442 89
all 23443
imp 23444 89
imp 22049 23445
all 23446
spec 1200 353 3959
spec 23447 148 23448
spec 23418 302 23449
= 22776 11848
imp 23451 89
all 23452
imp 23453 89
+ 11853 4771
= 17 23455
imp 23456 89
all 23457
imp 23458 89
imp 23459 89
imp 23454 23460
imp 23461 89
imp 23462 89
imp 23368 23463
imp 23464 89
imp 23465 89
imp 534 23466
imp 23467 89
imp 23468 89
all 23469
imp 23470 89
imp 23471 89
all 23472
imp 23473 89
imp 3724 23474
spec 23475 1 3959
mp 1743 23476 3959
mp 23365 23450 23477
subst 23270 454 23271 23338 23478
subst 23212 23213 163 23240 23479
intro 23480
mp 12438 3959 3959
intro 23482
intro 23483
mp 12440 3959 23484
intro 23485
dne 23486
mp 12438 23481 23487
intro 23488
mp 1743 3959 3959
intro 23490
intro 23491
mp 12440 3959 23492
intro 23493
dne 23494
mp 1743 23489 23495
intro 23496
mp 12441 23497 3959
mp 23176 3959 23498
intro 23499
gen 23500
mp 12443 23137 23501
intro 23502
dne 23503
intro 23504
gen 23505
intro 23506
gen 23507
mp 22958 23088 23508
intro 23509
gen 23510
gen 23511
gen 23512
mp 1666 22917 23513
intro 23514
imp 12387 20135
imp 23516 89
imp 23517 89
imp 534 23518
imp 23519 89
imp 23520 89
all 23521
imp 23522 89
imp 23523 89
all 23524
imp 23525 89
imp 12415 119
imp 23526 23527
all 23528
all 23529
imp 1603 23530
all 23531
imp 12359 6023
imp 23533 89
imp 23534 89
imp 534 23535
imp 23536 89
imp 23537 89
all 23538
imp 23539 89
imp 23540 89
all 23541
imp 23542 89
imp 12370 119
imp 23543 23544
all 23545
all 23546
ind 1603
imp 22969 1298
spec 1538 17 3959
spec 23549 1 23550
mp 12370 23551 3959
subst 3661 1 51 23552 5894
spec 23549 5 23550
mp 23543 23554 3959
subst 396 51 1 23553 23555
intro 23556
intro 23557
gen 23558
gen 23559
mp 23547 23548 23560
= 17 3314
imp 23562 89
imp 1440 23563
imp 23564 89
imp 23565 89
all 23566
imp 7179 1226
all 23568
all 23569
imp 23570 7199
imp 23571 89
imp 23572 89
imp 534 23573
imp 23574 89
imp 23575 89
all 23576
imp 23577 89
imp 23578 89
all 23579
imp 23580 89
imp 1786 12439
imp 23582 89
imp 23583 89
all 23584
imp 23585 89
imp 23581 23586
imp 1052 1729
all 23588
all 23589
imp 23590 1552
imp 23591 89
imp 23592 89
imp 534 23593
imp 23594 89
imp 23595 89
all 23596
imp 23597 89
imp 23598 89
all 23599
imp 23600 89
imp 1990 23104
imp 23602 89
imp 23603 89
all 23604
imp 23605 89
imp 23601 23606
all 23607
spec 1574 127 3959
spec 23608 17 23609
spec 23587 5 23610
mp 23526 23611 3959
= 17 5321
imp 23613 89
imp 1786 23614
imp 23615 89
imp 23616 89
all 23617
imp 23570 20198
imp 23619 89
imp 23620 89
imp 534 23621
imp 23622 89
imp 23623 89
all 23624
imp 23625 89
imp 23626 89
all 23627
imp 23628 89
imp 20213 1729
all 23630
all 23631
imp 23632 20233
imp 23633 89
imp 23634 89
imp 534 23635
imp 23636 89
imp 23637 89
all 23638
imp 23639 89
imp 23640 89
all 23641
imp 23642 89
imp 2974 23104
imp 23644 89
imp 23645 89
all 23646
imp 23647 89
imp 23643 23648
spec 23133 127 23134
spec 23649 5 23650
mp 23629 23651 3959
= 10351 1
mp 23613 3959 3959
intro 23654
intro 23655
mp 23615 3959 23656
intro 23657
dne 23658
subst 296 17 5321 23659 5316
= 10351 5329
imp 1758 20279
imp 23662 89
imp 23663 89
imp 534 23664
imp 23665 89
imp 23666 89
all 23667
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
imp 2963 20303
imp 23673 89
imp 23674 89
imp 534 23675
imp 23676 89
imp 23677 89
all 23678
imp 23679 89
imp 23680 89
all 23681
imp 23682 89
imp 2974 396
imp 23683 23684
imp 14170 14614
imp 23686 89
imp 23687 89
imp 534 23688
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 23693 89
all 23694
imp 23695 89
imp 14181 119
imp 23696 23697
all 23698
spec 23699 5 3959
spec 23685 1 23700
= 127 1094
imp 23702 89
imp 23672 23703
mp 23672 3959 3959
intro 23705
intro 23706
mp 23704 3959 23707
intro 23708
dne 23709
mp 23672 23701 23710
mp 1786 3959 3959
intro 23712
intro 23713
mp 23615 3959 23714
intro 23715
dne 23716
mp 1786 23711 23717
subst 23661 5 1 23718 11974
subst 23653 5321 17 23660 23719
mp 23702 3959 3959
intro 23721
intro 23722
mp 23704 3959 23723
intro 23724
dne 23725
subst 6401 1094 17 23720 23726
mp 12819 3959 23727
intro 23728
gen 23729
mp 23618 23652 23730
intro 23731
dne 23732
mp 37 3959 23733
intro 23734
gen 23735
mp 23567 23612 23736
intro 23737
dne 23738
intro 23739
intro 23740
gen 23741
gen 23742
intro 23743
gen 23744
mp 23532 23561 23745
gen 23746
mp 1605 23515 23747
intro 23748
imp 23567 89
= 127 5321
imp 23751 89
imp 1786 23752
imp 23753 89
imp 23754 89
all 23755
imp 23756 89
= 142 5329
imp 23758 89
imp 2974 23759
imp 23760 89
imp 23761 89
all 23762
imp 23763 89
spec 23762 1 3959
= 813 1218
imp 23766 89
all 23767
imp 23768 89
imp 23769 89
imp 1217 23770
imp 23771 89
imp 20427 23772
imp 1388 23773
all 23774
all 23775
imp 23776 20451
imp 23777 89
imp 23778 89
imp 20420 23779
imp 23780 89
imp 23781 89
all 23782
imp 23783 89
spec 1784 17 3959
= 1315 20475
imp 23786 89
all 23787
imp 23788 89
+ 20480 1313
= 353 23790
imp 23791 89
all 23792
imp 23793 89
imp 23794 89
imp 23789 23795
imp 23796 89
imp 1022 23797
imp 1210 23798
all 23799
all 23800
imp 23801 20390
imp 23802 89
imp 23803 89
imp 20473 23804
imp 23805 89
spec 23782 5 3959
= 1213 20522
imp 23808 89
all 23809
imp 23810 89
+ 20527 1211
= 813 23812
imp 23813 89
all 23814
imp 23815 89
imp 23816 89
imp 23811 23817
imp 23818 89
imp 20516 23819
imp 20503 23820
= 1716 20539
imp 23822 89
all 23823
imp 23824 89
+ 20544 1714
= 820 23826
imp 23827 89
all 23828
imp 23829 89
imp 23830 89
imp 23825 23831
imp 23832 89
imp 829 23833
imp 20213 23834
all 23835
spec 23836 5 3959
spec 23821 1 23837
mp 12384 23838 20568
mp 1022 23839 3959
intro 23840
intro 23841
gen 23842
gen 23843
mp 23801 3959 23844
mp 20389 23845 3959
intro 23846
mp 23803 20499 23847
intro 23848
mp 23806 23807 23849
intro 23850
mp 23784 23785 23851
intro 23852
mp 1786 3959 23853
= 1496 20587
imp 23855 89
all 23856
imp 23857 89
+ 20592 1494
= 127 23859
imp 23860 89
all 23861
imp 23862 89
imp 23863 89
imp 23858 23864
imp 23865 89
spec 20641 5321 20710
mp 20612 23867 3959
= 1140 20614
imp 23869 89
all 23870
imp 23871 89
+ 20619 1138
= 142 23873
imp 23874 89
all 23875
imp 23876 89
imp 23877 89
imp 23872 23878
imp 23879 89
imp 20727 23880
imp 12929 23881
imp 12384 23798
all 23883
spec 23884 142 3959
spec 23882 1 23885
mp 12925 23886 12950
mp 20389 23887 3959
mp 23866 23868 23888
mp 23751 23854 23889
intro 23890
mp 23754 23765 23891
intro 23892
mp 23764 3959 23893
intro 23894
gen 23895
mp 20391 20405 23896
intro 23897
dne 23898
intro 23899
mp 1553 3959 20763
intro 23901
dne 23902
mp 1551 23900 23903
intro 23904
mp 1170 3959 3959
intro 23906
intro 23907
mp 1553 3959 23908
intro 23909
dne 23910
mp 1170 23905 23911
intro 23912
mp 1554 3959 3959
intro 23914
intro 23915
mp 1556 3959 23916
intro 23917
dne 23918
mp 1554 23913 23919
intro 23920
mp 1556 3959 20787
intro 23922
dne 23923
mp 534 23921 23924
intro 23925
mp 1557 23926 3959
mp 23757 3959 23927
intro 23928
gen 23929
mp 1559 3959 23930
intro 23931
dne 23932
mp 23750 3959 23933
intro 23934
gen 23935
mp 1562 3959 23936
intro 23937
dne 23938
intro 23939
gen 23940
gen 23941
gen 23942
mp 1575 23749 23943
intro 23944
mp 1526 3959 20896
intro 23946
dne 23947
mp 1524 20893 23948
intro 23949
mp 1512 3959 3959
intro 23951
intro 23952
mp 1526 3959 23953
intro 23954
dne 23955
mp 1512 23950 23956
intro 23957
mp 1527 3959 3959
intro 23959
intro 23960
mp 1529 3959 23961
intro 23962
dne 23963
mp 1527 23958 23964
intro 23965
mp 1529 3959 20787
intro 23967
dne 23968
mp 534 23966 23969
intro 23970
mp 1530 23971 3959
mp 20812 3959 23972
intro 23973
gen 23974
mp 1532 3959 23975
intro 23976
dne 23977
mp 20811 3959 23978
intro 23979
gen 23980
mp 1535 3959 23981
intro 23982
dne 23983
intro 23984
gen 23985
gen 23986
mp 1539 23945 23987
intro 23988
= 16560 17
spec 19426 59 3959
* 353 69
= 23992 1
* 4695 5
= 23994 1
= 23994 64
refl 16559
law 23997
subst 23996 389 127 3959 23998
subst 23995 302 17 3959 23999
= 1 23994
* 353 70
= 17328 24002
* 4664 1
* 813 59
= 24004 24005
all 24006
spec 86 142 3959
spec 24007 5 24008
spec 24003 1 24009
subst 24001 16559 16560 24010 23998
subst 23993 16559 17 24000 24011
mp 23990 23991 24012
intro 24013
mp 19428 3959 24014
intro 24015
gen 24016
mp 599 3959 24017
intro 24018
dne 24019
mp 19403 3959 24020
intro 24021
gen 24022
mp 599 3959 24023
intro 24024
dne 24025
intro 24026
intro 24027
gen 24028
gen 24029
gen 24030
mp 1493 23989 24031
intro 24032
imp 1563 89
all 24034
imp 24035 89
imp 1482 24036
all 24037
imp 1536 89
all 24039
imp 24040 89
ind 1482
spec 24039 51 3959
mp 1123 24043 11129
intro 24044
mp 24041 24042 24045
imp 12415 89
all 24047
imp 24048 89
spec 24047 1828 3959
s 10884
+ 24051 1
= 24052 12390
imp 24053 89
all 24054
imp 24055 89
+ 12395 10884
= 17 24057
imp 24058 89
all 24059
imp 24060 89
imp 24061 89
imp 24056 24062
imp 24063 89
imp 24064 89
imp 12387 24065
imp 24066 89
imp 24067 89
imp 534 24068
imp 24069 89
imp 24070 89
all 24071
imp 24072 89
imp 24073 89
all 24074
imp 24075 89
imp 1342 24076
s 10365
+ 24078 1
= 24079 1061
imp 24080 89
all 24081
imp 24082 89
+ 1066 10365
= 17 24084
imp 24085 89
all 24086
imp 24087 89
imp 24088 89
imp 24083 24089
imp 24090 89
imp 24091 89
imp 12426 24092
imp 24093 89
imp 24094 89
imp 534 24095
imp 24096 89
imp 24097 89
all 24098
imp 24099 89
imp 24100 89
all 24101
imp 24102 89
imp 1619 24103
all 24104
spec 1200 17 3959
spec 24105 5 24106
spec 24077 1 24107
mp 1167 24108 3959
mp 1197 24050 24109
intro 24110
mp 24049 3959 24111
intro 24112
gen 24113
mp 1481 3959 24114
intro 24115
dne 24116
intro 24117
gen 24118
mp 24038 24046 24119
gen 24120
mp 1484 24033 24121
intro 24122
imp 2151 89
all 24124
spec 1092 5 3959
imp 2259 89
all 24127
imp 24128 89
imp 1424 1288
imp 24130 2105
imp 24131 89
imp 24132 89
all 24133
spec 1383 1 3959
spec 1382 5 24135
imp 2951 3746
imp 24137 89
imp 24138 89
all 24139
imp 24140 89
imp 24141 89
all 24142
imp 24143 89
spec 24142 1 3959
imp 1391 1679
imp 24146 89
imp 24147 89
imp 534 24148
imp 24149 89
imp 24150 89
all 24151
imp 24152 89
imp 24153 89
all 24154
imp 24155 89
imp 24156 24133
imp 24157 89
spec 2257 5 3959
mp 24156 3959 3959
mp 24132 24160 3959
intro 24161
mp 24158 24159 24162
intro 24163
mp 2259 24145 24164
intro 24165
mp 24144 3959 24166
intro 24167
gen 24168
mp 24134 24136 24169
intro 24170
dne 24171
mp 24129 3959 24172
intro 24173
gen 24174
mp 24125 24126 24175
intro 24176
dne 24177
gen 24178
gen 24179
mp 1479 24123 24180
intro 24181
imp 3667 89
imp 3806 1877
imp 12370 1258
imp 24185 89
imp 24186 89
all 24187
imp 24188 89
imp 1268 3107
imp 1297 24190
imp 24191 89
imp 24189 24192
imp 24193 89
imp 24194 89
imp 13936 24195
imp 24196 89
imp 24197 89
imp 24184 24198
imp 24199 89
imp 24200 89
all 24201
imp 24202 89
imp 3667 24203
imp 24183 1877
imp 24205 89
imp 24204 24206
imp 24207 89
spec 1380 0 3959
mp 3667 3959 3959
intro 24210
dne 24211
intro 24212
mp 24204 3959 24213
mp 24205 24214 14103
intro 24215
mp 24208 24209 24216
intro 24217
mp 1382 3959 24218
intro 24219
imp 1373 89
all 24221
spec 1292 1 3959
spec 1291 5 24223
imp 2107 89
all 24225
imp 24226 89
spec 24225 1 3959
mp 1374 3959 14133
mp 1305 3959 3959
intro 24230
dne 24231
intro 24232
mp 1376 24229 24233
intro 24234
mp 1379 24228 24235
intro 24236
mp 24227 3959 24237
intro 24238
gen 24239
mp 24222 24224 24240
intro 24241
dne 24242
mp 1382 3959 24243
intro 24244
mp 24183 24220 24245
intro 24246
dne 24247
gen 24248
gen 24249
mp 1384 24182 24250
intro 24251
imp 13907 89
all 24253
imp 24254 89
spec 1292 5 3959
spec 24255 1 24256
imp 2057 89
all 24258
imp 24259 89
imp 2268 89
all 24261
imp 24262 89
spec 24261 5 3959
spec 2038 1 3959
mp 1285 24265 3959
intro 24266
mp 2040 24264 24267
intro 24268
mp 24263 3959 24269
intro 24270
gen 24271
mp 1287 3959 24272
intro 24273
dne 24274
mp 24260 3959 24275
intro 24276
gen 24277
mp 1290 24257 24278
intro 24279
dne 24280
gen 24281
gen 24282
mp 1293 24252 24283
intro 24284
imp 330 24255
all 24286
all 24287
imp 4564 24255
imp 1990 1258
imp 24290 89
imp 24291 89
all 24292
imp 24293 89
imp 1268 2002
imp 1956 24295
imp 24296 89
imp 24294 24297
imp 24298 89
imp 24299 89
imp 408 24300
imp 24301 89
imp 24302 89
imp 1975 24303
imp 24304 89
imp 24305 89
all 24306
imp 24307 89
imp 24308 89
all 24309
imp 24310 89
imp 330 24311
all 24312
spec 24313 208 3959
spec 24289 1 24314
mp 4560 24315 4619
gen 24316
intro 24317
all 24289
imp 24287 24319
all 24320
imp 4629 1291
all 24322
ind 24287
mp 24323 24324 4657
imp 1309 89
imp 320 1877
imp 13950 1442
imp 24328 89
imp 24329 89
all 24330
imp 24331 89
imp 24332 1451
imp 24333 89
imp 24334 89
imp 24327 24335
imp 24336 89
imp 24337 89
imp 13935 24338
imp 24339 89
imp 24340 89
all 24341
imp 24342 89
spec 24253 0 3959
imp 1309 1877
imp 206 1877
= 64 5
imp 24347 89
imp 22969 24348
imp 24349 89
imp 24350 89
all 24351
imp 24352 89
imp 207 1359
imp 1353 24354
imp 24355 89
imp 24353 24356
imp 24357 89
imp 24358 89
imp 24346 24359
imp 24360 89
imp 24361 89
imp 24345 24362
imp 24363 89
spec 24341 1 3959
mp 24345 3959 14103
mp 24346 3959 14103
imp 12359 577
imp 24368 89
imp 24369 89
imp 534 24370
imp 24371 89
imp 24372 89
all 24373
imp 24374 89
imp 24375 89
all 24376
imp 24377 89
imp 56 89
imp 24378 24379
imp 24380 89
spec 24351 51 3959
spec 1123 17 3959
mp 24378 3959 24383
mp 56 24384 11097
intro 24385
mp 24381 24382 24386
intro 24387
mp 24353 3959 24388
mp 24355 24389 14134
intro 24390
mp 24358 24367 24391
intro 24392
mp 24361 24366 24393
intro 24394
mp 24364 24365 24395
intro 24396
mp 24343 24344 24397
intro 24398
mp 24255 3959 24399
intro 24400
imp 1990 1344
imp 24402 89
imp 24403 89
all 24404
imp 24405 89
imp 1354 2002
imp 1956 24407
imp 24408 89
imp 24406 24409
imp 24410 89
imp 24411 89
imp 1312 24412
imp 24413 89
imp 24414 89
imp 1975 24415
imp 24416 89
imp 24417 89
all 24418
imp 24419 89
imp 24420 89
all 24421
imp 24422 89
imp 19947 89
all 24424
imp 24425 89
imp 280 24426
spec 24427 1 3959
+ 521 1
= 24429 17
imp 24430 89
all 24431
imp 24432 89
= 7 521
imp 24434 89
all 24435
imp 24436 89
= 5498 5
imp 24438 89
all 24439
imp 24440 89
imp 24441 201
imp 5506 24442
s 55
spec 4646 24444 4647
spec 24443 5 24445
= 208 24444
= 6 1
imp 24448 201
spec 125 208 3959
spec 24449 24444 24450
= 1 521
= 521 1
spec 15 1 3959
spec 14 51 24454
= 1 5529
= 5529 1
s 7271
= 5537 208
refl 24458
law 24460
subst 24459 7271 1 7280 24461
addS 1 0
law 24463
subst 24457 24458 208 24462 24464
refl 3522
law 24466
subst 24456 3522 208 24465 24467
= 521 208
refl 24444
law 24470
subst 24469 55 1 11097 24471
subst 24453 208 3522 24468 24472
subst 24453 3522 246 24455 24473
subst 24452 24444 246 24474 24471
subst 24448 3522 246 24455 24468
subst 24448 246 24444 24475 24476
mp 24447 24451 24477
mp 24437 24446 24478
= 24429 389
imp 24480 89
all 24481
imp 24482 89
= 5498 4695
imp 24484 89
all 24485
imp 24486 89
imp 5813 24441
imp 24487 24488
= 5513 17
imp 24490 89
all 24491
imp 24492 89
imp 123 5517
imp 24493 24494
all 24495
spec 140 24444 3959
spec 24496 302 24497
spec 24489 5 24498
= 5498 2339
imp 24500 89
all 24501
imp 24502 89
imp 123 24503
imp 326 24504
imp 1712 24505
= 5498 4664
imp 24507 89
all 24508
imp 24509 89
imp 123 24510
imp 326 24511
imp 1956 24512
all 24513
spec 5618 127 5619
spec 24514 1 24515
spec 24506 1 24516
imp 1205 89
imp 13825 89
imp 24519 388
spec 349 127 3959
spec 24520 51 24521
mp 24518 24522 3959
mp 1267 24517 24523
subst 5835 0 1 6235 5897
subst 396 302 0 24525 17389
mp 320 3959 24526
intro 24527
mp 206 24528 13841
intro 24529
mp 3971 13840 24530
mp 250 24524 24531
spec 107 1 3959
mp 107 24532 24533
mp 24483 24499 24534
spec 5832 5 5833
mp 1355 24536 3959
mp 4377 24535 24537
mp 24433 24479 24538
mp 330 24428 24539
imp 2862 89
all 24541
imp 24542 89
imp 15020 89
all 24544
imp 24545 89
imp 15084 89
all 24547
imp 24548 89
= 258 0
imp 4087 24550
imp 2607 24550
imp 20213 4105
all 24553
all 24554
imp 24555 20233
imp 24556 89
imp 24557 89
imp 534 24558
imp 24559 89
imp 24560 89
all 24561
imp 24562 89
imp 24563 89
all 24564
imp 24565 89
imp 24566 2812
imp 24567 89
imp 24568 89
all 24569
imp 24570 89
imp 24571 15009
imp 24572 89
imp 24573 89
imp 24552 24574
imp 24575 89
imp 24576 89
imp 24551 24577
imp 24578 89
imp 24579 89
all 24580
imp 24581 89
spec 24547 183 3959
= 183 0
imp 2613 24584
imp 1913 24584
imp 7179 2632
all 24587
all 24588
imp 24589 7199
imp 24590 89
imp 24591 89
imp 534 24592
imp 24593 89
imp 24594 89
all 24595
imp 24596 89
imp 24597 89
all 24598
imp 24599 89
imp 24600 21121
imp 24601 89
imp 24602 89
all 24603
imp 24604 89
imp 1957 2659
imp 2595 24606
imp 24607 89
imp 24605 24608
imp 24609 89
imp 24610 89
imp 24586 24611
imp 24612 89
imp 24613 89
imp 24585 24614
imp 24615 89
spec 24580 5 3959
mp 2613 3959 3959
intro 24618
dne 24619
intro 24620
mp 24585 3959 24621
mp 1913 3959 3959
intro 24623
dne 24624
intro 24625
mp 24586 3959 24626
imp 12384 1931
all 24628
all 24629
= 23389 12390
imp 24631 89
all 24632
imp 24633 89
+ 12395 19072
= 17 24635
imp 24636 89
all 24637
imp 24638 89
imp 24639 89
imp 24634 24640
imp 24641 89
imp 24642 89
imp 24630 24643
imp 24644 89
imp 24645 89
imp 534 24646
imp 24647 89
imp 24648 89
all 24649
imp 24650 89
imp 24651 89
all 24652
imp 24653 89
* 5329 5
= 24655 142
imp 24656 89
imp 24654 24657
imp 24658 89
spec 24603 5329 3959
= 22313 7185
imp 24661 89
all 24662
imp 24663 89
+ 7190 22311
= 17 24665
imp 24666 89
all 24667
imp 24668 89
imp 24669 89
imp 24664 24670
imp 24671 89
imp 24672 89
imp 24589 24673
imp 24674 89
imp 24675 89
imp 534 24676
imp 24677 89
imp 24678 89
all 24679
imp 24680 89
imp 24681 89
all 24682
imp 24683 89
imp 2685 24684
spec 22370 17 22371
spec 24685 1 24686
mp 1990 24687 3959
mp 24654 3959 24688
* 1138 17
= 24690 1
* 813 64
* 820 12147
= 24693 1
= 24693 2654
refl 24692
law 24696
subst 24695 64 127 3959 24697
subst 24694 4710 142 3959 24698
* 1 1494
= 1 24693
* 1 4664
* 5 4716
= 24703 59
refl 24702
law 24705
subst 24704 4664 1494 18750 24706
spec 18620 5 18621
* 1958 5
* 5348 17
= 24710 1828
refl 24709
law 24712
subst 24711 1958 5329 18626 24713
= 1 24710
spec 18633 5 18639
subst 24715 24709 24692 24716 24713
subst 24694 24709 24655 24714 24717
subst 24694 24655 24702 24708 24718
subst 24694 24702 24700 24707 24719
subst 24701 24692 24700 24720 24697
subst 24691 24702 24700 24707 24708
subst 24691 24700 24692 24721 24722
subst 24691 24692 142 24699 24723
mp 24656 24689 24724
intro 24725
mp 24659 24660 24726
intro 24727
mp 24605 3959 24728
= 2654 0
subst 2193 127 0 3959 8303
mul0 813
law 24732
subst 24730 0 127 24731 24733
= 1 4726
refl 4710
law 24736
subst 24735 4710 142 3959 24737
subst 7483 4710 0 24734 24738
mp 1913 3959 24739
intro 24740
mp 1354 5623 24741
intro 24742
intro 24743
mp 24607 24729 24744
intro 24745
mp 24610 24627 24746
intro 24747
mp 24613 24622 24748
intro 24749
mp 24616 24617 24750
intro 24751
mp 24582 24583 24752
intro 24753
intro 24754
mp 1257 3959 3959
intro 24756
intro 24757
mp 24290 3959 24758
intro 24759
dne 24760
mp 1257 24755 24761
intro 24762
mp 1990 3959 3959
intro 24764
intro 24765
mp 24290 3959 24766
intro 24767
dne 24768
mp 1990 24763 24769
intro 24770
mp 24291 24771 3959
mp 24549 3959 24772
intro 24773
gen 24774
mp 24293 3959 24775
intro 24776
dne 24777
intro 24778
mp 24296 3959 3959
intro 24780
intro 24781
mp 24298 3959 24782
intro 24783
dne 24784
mp 24296 24779 24785
intro 24786
mp 24294 3959 3959
intro 24788
intro 24789
mp 24298 3959 24790
intro 24791
dne 24792
mp 24294 24787 24793
intro 24794
mp 24299 3959 3959
intro 24796
intro 24797
mp 24301 3959 24798
intro 24799
dne 24800
mp 24299 24795 24801
intro 24802
mp 24301 3959 21680
intro 24804
dne 24805
mp 408 24803 24806
intro 24807
mp 24302 3959 3959
intro 24809
intro 24810
mp 24304 3959 24811
intro 24812
dne 24813
mp 24302 24808 24814
intro 24815
mp 1975 3959 3959
intro 24817
intro 24818
mp 24304 3959 24819
intro 24820
dne 24821
mp 1975 24816 24822
intro 24823
mp 24305 24824 3959
mp 24546 3959 24825
intro 24826
gen 24827
mp 24307 3959 24828
intro 24829
dne 24830
mp 24543 3959 24831
intro 24832
gen 24833
mp 24310 24540 24834
intro 24835
dne 24836
mp 24423 3959 24837
intro 24838
gen 24839
mp 1357 3959 24840
intro 24841
dne 24842
mp 24255 3959 24843
intro 24844
mp 1359 24401 24845
intro 24846
dne 24847
mp 24255 3959 24848
intro 24849
mp 206 3959 3959
intro 24851
dne 24852
intro 24853
intro 24854
mp 24355 24389 24855
intro 24856
mp 24358 24367 24857
intro 24858
mp 24361 24366 24859
intro 24860
mp 24364 24365 24861
intro 24862
mp 24343 24344 24863
intro 24864
mp 24255 3959 24865
intro 24866
mp 207 24850 24867
intro 24868
dne 24869
mp 24255 3959 24870
intro 24871
imp 911 3660
imp 1267 24873
spec 11911 17 11912
spec 24874 51 24875
mp 1353 24876 3959
mp 1309 24877 3959
mp 11901 11902 24878
intro 24879
dne 24880
intro 24881
intro 24882
mp 24355 24389 24883
intro 24884
mp 24358 24367 24885
intro 24886
mp 24361 24366 24887
intro 24888
mp 24364 24365 24889
intro 24890
mp 24343 24344 24891
intro 24892
mp 24255 3959 24893
intro 24894
mp 24326 24872 24895
intro 24896
dne 24897
intro 24898
imp 412 24426
spec 24900 1 3959
mp 280 24901 5946
intro 24902
gen 24903
mp 24313 24899 24904
intro 24905
gen 24906
intro 24907
gen 24908
mp 24321 24325 24909
mp 24288 24318 24910
gen 24911
mp 1293 24285 24912
intro 24913
s 3410
+ 24915 1
= 24916 12390
imp 24917 89
all 24918
imp 24919 89
+ 12395 3410
= 17 24921
imp 24922 89
all 24923
imp 24924 89
imp 24925 89
imp 24920 24926
imp 24927 89
imp 24928 89
imp 12387 24929
imp 24930 89
imp 24931 89
imp 534 24932
imp 24933 89
imp 24934 89
all 24935
imp 24936 89
imp 24937 89
all 24938
imp 24939 89
s 11139
+ 24941 1
= 24942 7185
imp 24943 89
all 24944
imp 24945 89
+ 7190 11139
= 17 24947
imp 24948 89
all 24949
imp 24950 89
imp 24951 89
imp 24946 24952
imp 24953 89
imp 24954 89
imp 23570 24955
imp 24956 89
imp 24957 89
imp 534 24958
imp 24959 89
imp 24960 89
all 24961
imp 24962 89
imp 24963 89
all 24964
imp 24965 89
= 7 690
imp 24967 89
all 24968
imp 24969 89
* 1 690
+ 24971 5
= 813 24972
imp 24973 89
all 24974
imp 24975 89
imp 24976 89
imp 24970 24977
imp 24978 89
imp 24979 553
imp 7179 24980
all 24981
all 24982
imp 24983 89
imp 24954 24984
imp 24985 89
imp 24986 89
all 24987
imp 24988 89
imp 24989 89
all 24990
imp 829 553
imp 20213 24992
all 24993
all 24994
imp 24995 89
imp 20232 24996
imp 24997 89
imp 24998 89
all 24999
imp 25000 89
imp 25001 89
all 25002
imp 25003 89
= 998 967
imp 25005 89
all 25006
imp 25007 89
imp 25008 89
imp 964 25009
imp 25010 89
imp 25011 553
imp 958 25012
all 25013
all 25014
imp 25015 89
imp 954 25016
imp 25017 89
imp 25018 89
all 25019
imp 25020 89
imp 25021 89
all 25022
imp 25023 89
all 25024
all 25025
spec 990 5 3959
spec 25026 1 25027
spec 988 258 25028
spec 25004 2512 25029
s 11164
+ 25031 1
= 25032 20219
imp 25033 89
all 25034
imp 25035 89
+ 20224 11164
= 17 25037
imp 25038 89
all 25039
imp 25040 89
imp 25041 89
imp 25036 25042
imp 25043 89
imp 25044 89
imp 23632 25045
imp 25046 89
imp 25047 89
imp 534 25048
imp 25049 89
imp 25050 89
all 25051
imp 25052 89
imp 25053 89
all 25054
imp 25055 89
imp 3010 1931
all 25057
all 25058
s 11298
+ 25060 1
= 25061 3016
imp 25062 89
all 25063
imp 25064 89
+ 3021 11298
= 17 25066
imp 25067 89
all 25068
imp 25069 89
imp 25070 89
imp 25065 25071
imp 25072 89
imp 25073 89
imp 25059 25074
imp 25075 89
imp 25076 89
imp 534 25077
imp 25078 89
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
all 25083
imp 25084 89
= 127 527
imp 25086 89
all 25087
imp 25088 89
imp 25089 89
imp 525 25090
imp 25091 89
= 353 1721
imp 25093 89
all 25094
imp 25095 89
imp 25096 89
imp 1720 25097
imp 25098 89
imp 20398 25099
imp 20213 25100
all 25101
all 25102
= 127 25037
imp 25104 89
all 25105
imp 25106 89
imp 25107 89
imp 25036 25108
imp 25109 89
imp 25110 89
imp 25103 25111
imp 25112 89
imp 25113 89
imp 25092 25114
imp 25115 89
imp 25116 89
all 25117
imp 25118 89
spec 25083 5 3959
spec 25117 1 3959
= 519 5508
imp 25122 89
all 25123
imp 25124 89
+ 20843 51
= 142 25126
imp 25127 89
all 25128
imp 25129 89
imp 25130 89
imp 25125 25131
imp 25132 89
= 246 1048
imp 25134 89
all 25135
imp 25136 89
= 7 5575
imp 25138 89
all 25139
imp 25140 89
* 1 5575
+ 25142 5
= 353 25143
imp 25144 89
all 25145
imp 25146 89
imp 25147 89
imp 25141 25148
imp 25149 89
imp 25150 20836
imp 9726 25151
spec 24982 0 3959
spec 25152 51 25153
spec 256 353 3959
mp 25137 25154 25155
mp 25133 25156 3959
mp 534 3959 25157
= 5 820
imp 25159 89
* 557 353
s 25161
= 1213 25162
imp 25163 89
all 25164
imp 25165 89
* 1 25162
+ 25167 1211
= 813 25168
imp 25169 89
all 25170
imp 25171 89
imp 25172 89
imp 25166 25173
imp 25174 89
+ 557 1
= 25176 2924
imp 25177 89
all 25178
imp 25179 89
+ 20520 1
= 25181 3532
imp 25182 89
all 25183
imp 25184 89
* 20520 813
s 25186
= 7 25187
imp 25188 89
all 25189
imp 25190 89
* 1 25187
+ 25192 5
= 820 25193
imp 25194 89
all 25195
imp 25196 89
imp 25197 89
imp 25191 25198
imp 25199 89
* 20520 142
s 25201
= 7 25202
imp 25203 89
all 25204
imp 25205 89
* 1 25202
+ 25207 5
= 353 25208
imp 25209 89
all 25210
imp 25211 89
imp 25212 89
imp 25206 25213
imp 25214 89
imp 25200 25215
imp 25185 25216
imp 974 24979
imp 3010 25218
all 25219
spec 25220 6 3959
spec 25217 11579 25221
= 25181 6
imp 25223 89
all 25224
imp 25225 89
imp 4643 25226
spec 190 6 3959
spec 25227 820 25228
mp 1388 25229 3959
mp 25180 25222 25230
= 374 998
imp 25232 89
all 25233
imp 25234 89
* 258 813
s 25236
= 7 25237
imp 25238 89
all 25239
imp 25240 89
* 1 25237
+ 25242 5
= 820 25243
imp 25244 89
all 25245
imp 25246 89
imp 25247 89
imp 25241 25248
imp 25249 89
= 1716 25187
imp 25251 89
all 25252
imp 25253 89
+ 25192 1714
= 820 25255
imp 25256 89
all 25257
imp 25258 89
imp 25259 89
imp 25254 25260
imp 25261 89
imp 25250 25262
imp 25235 25263
* 557 820
s 25265
= 1918 25266
imp 25267 89
all 25268
imp 25269 89
* 1 25266
+ 25271 1916
= 965 25272
imp 25273 89
all 25274
imp 25275 89
imp 25276 89
imp 25270 25277
imp 25278 89
imp 974 25279
imp 2920 25280
all 25281
spec 25282 5 3959
spec 25264 1 25283
mp 1388 25284 3959
all 25220
imp 7720 1008
all 25287
all 25288
= 374 3532
imp 25290 89
all 25291
imp 25292 89
imp 900 25250
imp 25293 25294
imp 25289 25295
* 183 998
s 25297
= 7 25298
imp 25299 89
all 25300
imp 25301 89
* 1 25298
+ 25303 5
= 1713 25304
imp 25305 89
all 25306
imp 25307 89
imp 25308 89
imp 25302 25309
imp 25310 89
imp 25311 974
imp 7803 25312
all 25313
all 25314
imp 24979 974
imp 3010 25316
imp 25315 25317
all 25318
* 183 1713
s 25320
= 7 25321
imp 25322 89
all 25323
imp 25324 89
* 1 25321
+ 25326 5
= 1915 25327
imp 25328 89
all 25329
imp 25330 89
imp 25331 89
imp 25325 25332
imp 25333 89
imp 25334 1007
imp 812 25335
all 25336
all 25337
imp 829 1007
imp 1015 25339
imp 25338 25340
all 25341
all 25342
* 183 1915
s 25344
= 7 25345
imp 25346 89
all 25347
imp 25348 89
* 1 25345
+ 25350 5
= 2616 25351
imp 25352 89
all 25353
imp 25354 89
imp 25355 89
imp 25349 25356
imp 25357 89
= 1713 822
imp 25359 89
all 25360
imp 25361 89
imp 25362 89
imp 819 25363
imp 25364 89
imp 25358 25365
imp 812 25366
all 25367
all 25368
= 965 919
imp 25370 89
all 25371
imp 25372 89
imp 25373 89
imp 917 25374
imp 25375 89
imp 25376 25311
imp 1015 25377
imp 25369 25378
all 25379
all 25380
all 25381
* 183 2616
s 25383
= 7 25384
imp 25385 89
all 25386
imp 25387 89
* 1 25384
+ 25389 5
= 4089 25390
imp 25391 89
all 25392
imp 25393 89
imp 25394 89
imp 25388 25395
imp 25396 89
imp 25397 829
imp 812 25398
all 25399
all 25400
imp 1022 25334
imp 1015 25402
imp 25401 25403
all 25404
all 25405
all 25406
all 25407
= 4212 1000
imp 25409 89
all 25410
imp 25411 89
imp 25412 89
imp 997 25413
imp 25414 89
imp 25415 829
imp 812 25416
all 25417
all 25418
= 2616 822
imp 25420 89
all 25421
imp 25422 89
imp 25423 89
imp 819 25424
imp 25425 89
imp 1022 25426
imp 1015 25427
imp 25419 25428
all 25429
all 25430
all 25431
all 25432
all 25433
spec 1031 353 3959
spec 25434 142 25435
spec 25408 127 25436
spec 25382 17 25437
spec 25343 1759 25438
spec 25319 5 25439
spec 25296 1 25440
mp 25286 25441 3959
mp 7179 25442 3959
mp 553 25443 3959
mp 24979 25285 25444
mp 25175 25231 25445
intro 25446
imp 397 4643
imp 136 25448
spec 225 5 3959
spec 25449 820 25450
spec 5942 820 5943
mp 7179 25452 3959
mp 4030 25451 25453
mp 25160 25454 3959
mp 1388 25447 25455
mp 1225 3959 25456
intro 25457
* 17 1713
s 25459
+ 25460 1
* 12487 142
s 25462
= 25461 25463
imp 25464 89
all 25465
imp 25466 89
* 1 25463
+ 25468 25459
= 353 25469
imp 25470 89
all 25471
imp 25472 89
imp 25473 89
imp 25467 25474
imp 25475 89
subst 321 5 820 3959 4001
* 7724 142
s 25478
= 1716 25479
imp 25480 89
all 25481
imp 25482 89
* 1 25479
+ 25484 1714
= 353 25485
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
imp 25483 25490
imp 25491 89
s 14229
= 7 25493
imp 25494 89
all 25495
imp 25496 89
* 1 25493
+ 25498 5
= 142 25499
imp 25500 89
all 25501
imp 25502 89
imp 25503 89
imp 25497 25504
imp 25505 89
= 10753 25493
imp 25507 89
all 25508
imp 25509 89
+ 25498 820
= 142 25511
imp 25512 89
all 25513
imp 25514 89
imp 25515 89
imp 25510 25516
imp 25517 89
= 10804 14656
imp 25519 89
all 25520
imp 25521 89
* 1 14656
+ 25523 965
= 353 25524
imp 25525 89
all 25526
imp 25527 89
imp 25528 89
imp 25522 25529
imp 25530 89
= 7 14656
imp 25532 89
all 25533
imp 25534 89
+ 25523 5
= 353 25536
imp 25537 89
all 25538
imp 25539 89
imp 25540 89
imp 25535 25541
imp 25542 89
= 820 1
imp 25543 25544
imp 25531 25545
s 14336
= 184 25547
imp 25548 89
all 25549
imp 25550 89
* 1 25547
+ 25552 17
= 813 25553
imp 25554 89
all 25555
imp 25556 89
imp 25557 89
imp 25551 25558
imp 25559 89
= 7 25547
imp 25561 89
all 25562
imp 25563 89
+ 25552 5
= 813 25565
imp 25566 89
all 25567
imp 25568 89
imp 25569 89
imp 25564 25570
imp 25571 89
imp 25572 119
imp 25560 25573
all 25574
= 184 25237
imp 25576 89
all 25577
imp 25578 89
+ 25242 17
= 820 25580
imp 25581 89
all 25582
imp 25583 89
imp 25584 89
imp 25579 25585
imp 25586 89
imp 25250 119
imp 25587 25588
all 25589
all 25590
= 965 767
imp 25592 89
all 25593
imp 25594 89
imp 25595 89
imp 765 25596
imp 25597 89
= 965 893
imp 25599 89
all 25600
imp 25601 89
imp 25602 89
imp 892 25603
imp 25604 89
imp 25605 119
imp 25598 25606
all 25607
all 25608
all 25609
spec 906 127 3959
spec 25610 17 25611
spec 25591 820 25612
spec 25575 813 25613
spec 25546 1 25614
* 2924 353
s 25616
= 10753 25617
imp 25618 89
all 25619
imp 25620 89
* 1 25617
+ 25622 820
= 813 25623
imp 25624 89
all 25625
imp 25626 89
imp 25627 89
imp 25621 25628
imp 25629 89
= 10804 2924
imp 25631 89
all 25632
imp 25633 89
+ 3532 1
= 25635 3532
imp 25636 89
all 25637
imp 25638 89
* 3532 813
s 25640
= 7 25641
imp 25642 89
all 25643
imp 25644 89
* 1 25641
+ 25646 5
= 820 25647
imp 25648 89
all 25649
imp 25650 89
imp 25651 89
imp 25645 25652
imp 25653 89
imp 25654 25543
imp 25639 25655
spec 25220 820 3959
spec 25656 813 25657
spec 107 1759 3959
mp 25634 25658 25659
mp 25630 25660 3959
mp 25518 25615 25661
= 184 730
imp 25663 89
all 25664
imp 25665 89
* 1 730
+ 25667 17
= 353 25668
imp 25669 89
all 25670
imp 25671 89
imp 25672 89
imp 25666 25673
imp 25674 89
subst 25675 5 820 3959 3959
mp 25506 25662 25676
subst 25492 813 1 25677 3959
subst 25476 820 5 25477 25678
mp 1225 3959 25679
intro 25680
mp 25160 25458 25681
intro 25682
dne 25683
intro 25684
intro 25685
gen 25686
gen 25687
mp 23570 3959 25688
mp 24954 25689 3959
intro 25690
mp 24957 25158 25691
intro 25692
mp 24960 25121 25693
intro 25694
mp 25119 25120 25695
intro 25696
intro 25697
mp 24983 3959 3959
intro 25699
intro 25700
mp 24985 3959 25701
intro 25702
dne 25703
mp 24983 25698 25704
intro 25705
mp 24954 3959 3959
intro 25707
intro 25708
mp 24985 3959 25709
intro 25710
dne 25711
mp 24954 25706 25712
intro 25713
mp 24986 25714 3959
mp 25085 3959 25715
intro 25716
gen 25717
mp 24988 3959 25718
intro 25719
dne 25720
mp 25056 3959 25721
intro 25722
gen 25723
mp 24991 25030 25724
intro 25725
dne 25726
intro 25727
mp 954 3959 3959
intro 25729
intro 25730
mp 1157 3959 25731
intro 25732
dne 25733
mp 954 25728 25734
intro 25735
mp 1156 3959 3959
intro 25737
intro 25738
mp 1157 3959 25739
intro 25740
dne 25741
mp 1156 25736 25742
intro 25743
mp 1158 3959 3959
intro 25745
intro 25746
mp 1160 3959 25747
intro 25748
dne 25749
mp 1158 25744 25750
intro 25751
mp 1160 3959 20787
intro 25753
dne 25754
mp 534 25752 25755
intro 25756
mp 1161 25757 3959
mp 24966 3959 25758
intro 25759
gen 25760
mp 1163 3959 25761
intro 25762
dne 25763
mp 24940 3959 25764
intro 25765
gen 25766
mp 1166 3959 25767
intro 25768
dne 25769
intro 25770
gen 25771
gen 25772
gen 25773
mp 1201 24914 25774
intro 25775
* 351 17
+ 25777 1
= 25778 163
imp 25779 89
all 25780
imp 25781 89
= 1126 25777
imp 25783 89
all 25784
imp 25785 89
* 354 127
= 1630 25787
imp 25788 89
all 25789
imp 25790 89
+ 25787 1
= 25792 5
imp 25793 89
all 25794
imp 25795 89
= 1630 5
imp 25797 89
all 25798
imp 25799 89
imp 25796 25800
imp 25791 25801
= 23147 17
imp 25803 89
all 25804
imp 25805 89
= 23147 5
imp 25807 89
all 25808
imp 25809 89
imp 123 25810
imp 25806 25811
all 25812
s 163
spec 140 25814 3959
spec 25813 20517 25815
spec 25802 70 25816
+ 161 51
+ 25818 1
= 25819 25777
imp 25820 89
all 25821
imp 25822 89
= 1126 25818
imp 25824 89
all 25825
imp 25826 89
+ 1628 51
= 1630 25828
imp 25829 89
all 25830
imp 25831 89
+ 25828 1
= 25833 5
imp 25834 89
all 25835
imp 25836 89
imp 25837 25800
imp 25832 25838
+ 163 51
spec 25813 25840 25815
spec 25839 20517 25841
= 25814 25840
= 1125 1
imp 25844 25800
spec 125 25814 3959
spec 25845 25840 25846
+ 51 12157
= 1 25818
= 25818 1
+ 12157 51
+ 2512 1
+ 1 2512
= 25852 25853
spec 15 12157 3959
spec 25854 51 25855
= 25818 3522
refl 25840
law 25858
subst 25857 163 12157 22571 25859
subst 25850 25851 25848 25856 25860
subst 25849 25840 25848 25861 25859
s 12157
+ 2512 51
= 1 25864
= 25864 1
+ 12157 0
s 25867
+ 2512 0
s 25869
= 25870 208
add0 12157
law 25872
refl 25868
law 25874
subst 25871 25867 12157 25873 25875
addS 12157 0
law 25877
subst 25866 25868 25863 25876 25878
refl 25851
law 25880
subst 25865 25851 25863 25879 25881
= 1125 208
refl 25814
law 25884
subst 25883 163 12157 22571 25885
subst 25844 25863 25851 25882 25886
subst 25844 25851 25848 25856 25887
subst 25844 25848 25840 25862 25888
mp 25843 25847 25889
mp 25827 25842 25890
+ 161 17
+ 25892 1
= 25893 25777
imp 25894 89
all 25895
imp 25896 89
= 25819 25892
imp 25898 89
all 25899
imp 25900 89
+ 1628 127
= 25833 25902
imp 25903 89
all 25904
imp 25905 89
+ 25902 1
= 25907 5
imp 25908 89
all 25909
imp 25910 89
imp 25911 25837
imp 25906 25912
+ 6991 51
+ 25914 1
= 25915 17
imp 25916 89
all 25917
imp 25918 89
= 25915 5
imp 25920 89
all 25921
imp 25922 89
imp 123 25923
imp 25919 25924
all 25925
+ 163 5
spec 140 25840 3959
spec 25926 25927 25928
spec 25913 20517 25929
= 162 161
imp 25931 89
all 25932
imp 25933 89
+ 1628 1
= 25935 1628
imp 25936 89
all 25937
imp 25938 89
+ 1628 5
= 25833 25940
imp 25941 89
all 25942
imp 25943 89
imp 250 25944
imp 25939 25945
+ 6991 1
= 25947 6991
imp 25948 89
all 25949
imp 25950 89
+ 6991 17
+ 25952 1
= 25953 6992
imp 25954 89
all 25955
imp 25956 89
imp 123 25957
imp 25951 25958
all 25959
= 6998 127
imp 25961 89
all 25962
imp 25963 89
+ 6994 1
= 25965 150
imp 25966 89
all 25967
imp 25968 89
imp 123 25969
imp 25964 25970
all 25971
all 25972
spec 159 163 3959
spec 25973 163 25974
spec 25960 51 25975
spec 25946 5 25976
spec 107 163 3959
mp 25934 25977 25978
mp 326 25979 3959
mp 25901 25930 25980
= 25927 20517
= 25892 1
imp 25983 25911
spec 125 25927 3959
spec 25984 20517 25985
+ 5 12157
= 1 25777
= 25777 1
* 9809 5
* 9771 17
= 25991 1
+ 520 163
+ 5496 161
= 25994 1
+ 5 163
+ 17 161
= 25997 25
refl 25996
law 25999
subst 25998 163 12157 22571 26000
+ 1 161
= 25994 26002
refl 25993
law 26004
subst 26003 520 5 5553 26005
subst 25995 25996 25987 26001 26006
* 9771 1
+ 55 1269
= 26008 26009
spec 5773 127 5774
spec 26010 5 26011
subst 25992 25993 25987 26007 26012
= 25777 1828
= 351 1
= 1 9760
= 9760 1
= 13649 208
refl 10524
law 26019
subst 26018 10523 127 18016 26020
addS 127 0
law 26022
subst 26017 10524 258 26021 26023
refl 9595
law 26025
subst 26016 9595 258 26024 26026
subst 26015 9595 9809 9834 26027
refl 20517
law 26029
subst 26014 258 9809 26028 26030
subst 25989 25990 25987 26013 26031
subst 25988 20517 25987 26032 26030
+ 12157 5
spec 25854 5 25855
= 25892 42
refl 25927
law 26037
subst 26036 163 12157 22571 26038
subst 25983 26034 25987 26035 26039
subst 25983 25987 20517 26033 26040
mp 25982 25986 26041
mp 25897 25981 26042
mp 25823 25891 26043
mp 25786 25817 26044
= 3383 142
imp 26046 89
all 26047
imp 26048 89
= 25792 389
imp 26050 89
all 26051
imp 26052 89
imp 136 26053
imp 26049 26054
= 4480 353
imp 26056 89
all 26057
imp 26058 89
* 1048 17
+ 26060 1
= 26061 2339
imp 26062 89
all 26063
imp 26064 89
imp 123 26065
imp 26059 26066
all 26067
+ 14226 1
= 26069 163
imp 26070 89
all 26071
imp 26072 89
imp 123 26073
imp 22237 26074
all 26075
all 26076
spec 172 258 3959
spec 26077 17 26078
spec 26068 5 26079
spec 26055 1 26080
mp 453 26081 3959
mp 123 26082 3959
mp 25782 26045 26083
intro 26084
intro 26085
intro 26086
gen 26087
gen 26088
gen 26089
gen 26090
mp 1137 25776 26091
intro 26092
= 51 527
imp 26094 89
all 26095
imp 26096 89
imp 26097 89
imp 525 26098
imp 26099 89
= 51 546
imp 26101 89
all 26102
imp 26103 89
imp 26104 89
imp 544 26105
imp 26106 89
s 12151
+ 26108 1
= 26109 559
imp 26110 89
all 26111
imp 26112 89
+ 564 12151
= 51 26114
imp 26115 89
all 26116
imp 26117 89
imp 26118 89
imp 26113 26119
imp 26120 89
imp 26107 26121
imp 538 26122
all 26123
all 26124
imp 26100 89
imp 26125 26126
imp 26127 89
imp 26128 89
imp 26100 26129
imp 26130 89
imp 26131 89
all 26132
imp 26133 89
spec 1121 51 3959
s 10448
= 519 26136
imp 26137 89
all 26138
imp 26139 89
* 1 26136
+ 26141 51
= 51 26142
imp 26143 89
all 26144
imp 26145 89
imp 26146 89
imp 26140 26147
imp 26148 89
* 183 51
s 26150
= 7 26151
imp 26152 89
all 26153
imp 26154 89
* 1 26151
+ 26156 5
= 51 26157
imp 26158 89
all 26159
imp 26160 89
imp 26161 89
imp 26155 26162
imp 26163 89
+ 25863 1
* 557 51
s 26166
= 26165 26167
imp 26168 89
all 26169
imp 26170 89
* 1 26167
+ 26172 12157
= 51 26173
imp 26174 89
all 26175
imp 26176 89
imp 26177 89
imp 26171 26178
imp 26179 89
imp 26164 26180
imp 538 26181
all 26182
all 26183
imp 26149 89
imp 26184 26185
imp 26186 89
imp 26187 89
imp 26149 26188
imp 26189 89
spec 26132 51 3959
+ 518 0
= 26192 26136
spec 26138 0 3959
= 26192 1
+ 51 51
= 1 26136
= 26136 1
= 1 26196
= 26196 1
+ 51 0
s 26201
= 26202 208
refl 26202
law 26204
subst 26203 26201 51 4004 26205
addS 51 0
law 26207
subst 26200 26202 518 26206 26208
refl 26196
law 26210
subst 26199 26196 518 26209 26211
= 26136 208
refl 26136
law 26214
subst 26213 10448 51 10463 26215
subst 26198 518 26196 26212 26216
subst 26197 26136 26196 26217 26215
+ 26196 0
add0 26196
law 26220
= 26192 7271
refl 26192
law 26223
subst 26222 518 26196 26212 26224
subst 26195 26219 26196 26221 26225
subst 26195 26196 26136 26218 26226
mp 26193 26194 26227
intro 26228
mp 26140 3959 26229
* 0 26136
+ 26231 51
= 51 26232
spec 26144 0 3959
= 1 26232
= 26232 1
+ 0 51
spec 3 51 3959
= 26232 3522
= 26231 1
* 0 26196
spec 49 26196 3959
= 26231 48
refl 26231
law 26244
subst 26243 26136 26196 26217 26245
subst 26240 26241 0 26242 26246
refl 26232
law 26248
subst 26239 26231 0 26247 26249
subst 26236 26237 51 26238 26250
subst 26235 26232 51 26251 26249
mp 26233 26234 26252
intro 26253
mp 26146 26230 26254
intro 26255
mp 26149 3959 26256
= 184 17
imp 26258 89
all 26259
imp 26260 89
spec 196 5 3959
= 374 0
imp 26263 89
all 26264
imp 26265 89
imp 112 4643
imp 26266 26267
spec 5492 0 5493
spec 26268 5 26269
mp 538 26270 3959
mp 3969 26271 3976
mp 26261 26262 26272
intro 26273
dne 26274
intro 26275
intro 26276
gen 26277
gen 26278
mp 26184 3959 26279
mp 26149 26280 26256
intro 26281
mp 26187 26257 26282
intro 26283
mp 26190 26191 26284
intro 26285
mp 26134 26135 26286
intro 26287
gen 26288
mp 1124 26093 26289
intro 26290
imp 2137 89
all 26292
imp 26293 89
imp 1092 26294
all 26295
imp 2124 89
all 26297
imp 26298 89
ind 1092
spec 26297 51 3959
mp 588 26301 3959
intro 26302
mp 26299 26300 26303
imp 14862 89
all 26305
imp 26306 89
spec 26305 58 3959
s 25787
+ 26309 1
= 26310 12390
imp 26311 89
all 26312
imp 26313 89
+ 12395 25787
= 17 26315
imp 26316 89
all 26317
imp 26318 89
imp 26319 89
imp 26314 26320
imp 26321 89
imp 26322 89
imp 14851 26323
imp 26324 89
imp 26325 89
imp 534 26326
imp 26327 89
imp 26328 89
all 26329
imp 26330 89
imp 26331 89
all 26332
imp 26333 89
imp 2151 26334
spec 1088 5 3959
spec 26335 1 26336
mp 1047 26337 3959
mp 1086 26308 26338
intro 26339
mp 26307 3959 26340
intro 26341
gen 26342
mp 1091 3959 26343
intro 26344
dne 26345
intro 26346
gen 26347
mp 26296 26304 26348
mp 1093 26291 26349
intro 26350
* 354 142
s 26352
+ 26353 1
= 26354 12390
imp 26355 89
all 26356
imp 26357 89
+ 12395 26352
= 17 26359
imp 26360 89
all 26361
imp 26362 89
imp 26363 89
imp 26358 26364
imp 26365 89
imp 26366 89
imp 14851 26367
imp 26368 89
imp 26369 89
imp 534 26370
imp 26371 89
imp 26372 89
all 26373
imp 26374 89
imp 26375 89
all 26376
imp 26377 89
* 1048 353
s 26379
+ 26380 1
= 26381 7185
imp 26382 89
all 26383
imp 26384 89
+ 7190 26379
= 17 26386
imp 26387 89
all 26388
imp 26389 89
imp 26390 89
imp 26385 26391
imp 26392 89
imp 26393 89
imp 7182 26394
imp 26395 89
imp 26396 89
imp 534 26397
imp 26398 89
imp 26399 89
all 26400
imp 26401 89
imp 26402 89
all 26403
imp 26404 89
imp 26393 24984
imp 26406 89
imp 26407 89
all 26408
imp 26409 89
imp 26410 89
all 26411
* 258 17
spec 25004 26413 25029
* 1759 813
s 26415
+ 26416 1
= 26417 20219
imp 26418 89
all 26419
imp 26420 89
+ 20224 26415
= 17 26422
imp 26423 89
all 26424
imp 26425 89
imp 26426 89
imp 26421 26427
imp 26428 89
imp 26429 89
imp 20216 26430
imp 26431 89
imp 26432 89
imp 534 26433
imp 26434 89
imp 26435 89
all 26436
imp 26437 89
imp 26438 89
all 26439
imp 26440 89
* 2924 820
s 26442
+ 26443 1
= 26444 3016
imp 26445 89
all 26446
imp 26447 89
+ 3021 26442
= 17 26449
imp 26450 89
all 26451
imp 26452 89
imp 26453 89
imp 26448 26454
imp 26455 89
imp 26456 89
imp 3013 26457
imp 26458 89
imp 26459 89
imp 534 26460
imp 26461 89
imp 26462 89
all 26463
imp 26464 89
imp 26465 89
all 26466
imp 26467 89
= 353 565
imp 26469 89
all 26470
imp 26471 89
imp 26472 89
imp 563 26473
imp 26474 89
imp 20398 26475
imp 20213 26476
all 26477
all 26478
= 127 26422
imp 26480 89
all 26481
imp 26482 89
imp 26483 89
imp 26421 26484
imp 26485 89
imp 26486 89
imp 26479 26487
imp 26488 89
imp 26489 89
imp 25092 26490
imp 26491 89
imp 26492 89
all 26493
imp 26494 89
spec 26466 5 3959
spec 26493 1 3959
= 556 25162
imp 26498 89
all 26499
imp 26500 89
+ 25167 554
= 813 26502
imp 26503 89
all 26504
imp 26505 89
imp 26506 89
imp 26501 26507
imp 26508 89
spec 25217 58 25221
mp 25180 26510 25230
= 20519 25187
imp 26512 89
all 26513
imp 26514 89
+ 25192 20517
= 820 26516
imp 26517 89
all 26518
imp 26519 89
imp 26520 89
imp 26515 26521
imp 26522 89
imp 25250 26523
imp 25235 26524
= 556 25266
imp 26526 89
all 26527
imp 26528 89
+ 25271 554
= 965 26530
imp 26531 89
all 26532
imp 26533 89
imp 26534 89
imp 26529 26535
imp 26536 89
imp 974 26537
imp 2920 26538
all 26539
spec 26540 5 3959
spec 26525 1 26541
mp 1388 26542 3959
mp 24979 26543 25444
mp 26509 26511 26544
intro 26545
mp 1388 26546 25455
mp 572 3959 26547
intro 26548
* 6 17
s 26550
+ 26551 1
= 26552 25463
imp 26553 89
all 26554
imp 26555 89
+ 25468 26550
= 353 26557
imp 26558 89
all 26559
imp 26560 89
imp 26561 89
imp 26556 26562
imp 26563 89
+ 4169 1
= 26565 25479
imp 26566 89
all 26567
imp 26568 89
+ 25484 4168
= 353 26570
imp 26571 89
all 26572
imp 26573 89
imp 26574 89
imp 26569 26575
imp 26576 89
subst 26577 813 1 25677 3959
subst 26564 820 5 25477 26578
mp 572 3959 26579
intro 26580
mp 25160 26549 26581
intro 26582
dne 26583
intro 26584
intro 26585
gen 26586
gen 26587
mp 7182 3959 26588
mp 26393 26589 3959
intro 26590
mp 26396 25158 26591
intro 26592
mp 26399 26497 26593
intro 26594
mp 26495 26496 26595
intro 26596
intro 26597
mp 26406 3959 25701
intro 26599
dne 26600
mp 24983 26598 26601
intro 26602
mp 26393 3959 3959
intro 26604
intro 26605
mp 26406 3959 26606
intro 26607
dne 26608
mp 26393 26603 26609
intro 26610
mp 26407 26611 3959
mp 26468 3959 26612
intro 26613
gen 26614
mp 26409 3959 26615
intro 26616
dne 26617
mp 26441 3959 26618
intro 26619
gen 26620
mp 26412 26414 26621
intro 26622
dne 26623
intro 26624
mp 1037 3959 25731
intro 26626
dne 26627
mp 954 26625 26628
intro 26629
mp 1035 3959 3959
intro 26631
intro 26632
mp 1037 3959 26633
intro 26634
dne 26635
mp 1035 26630 26636
intro 26637
mp 1038 3959 3959
intro 26639
intro 26640
mp 1040 3959 26641
intro 26642
dne 26643
mp 1038 26638 26644
intro 26645
mp 1040 3959 20787
intro 26647
dne 26648
mp 534 26646 26649
intro 26650
mp 1041 26651 3959
mp 26405 3959 26652
intro 26653
gen 26654
mp 1043 3959 26655
intro 26656
dne 26657
mp 26378 3959 26658
intro 26659
gen 26660
mp 1046 3959 26661
intro 26662
dne 26663
intro 26664
gen 26665
gen 26666
mp 1089 26351 26667
intro 26668
s 10347
= 7 26670
imp 26671 89
all 26672
imp 26673 89
* 1 26670
+ 26675 5
= 965 26676
imp 26677 89
all 26678
imp 26679 89
imp 26680 89
imp 26674 26681
imp 26682 89
imp 26683 89
all 26684
imp 1007 89
all 26686
imp 26687 89
= 1713 546
imp 26689 89
all 26690
imp 26691 89
imp 26692 89
imp 544 26693
imp 26694 89
imp 26695 89
all 26696
imp 26697 89
all 26698
spec 656 813 3959
spec 26699 353 26700
spec 26688 5 26701
= 184 26670
imp 26703 89
all 26704
imp 26705 89
+ 26675 17
= 965 26707
imp 26708 89
all 26709
imp 26710 89
imp 26711 89
imp 26706 26712
imp 26713 89
* 351 965
s 26715
= 7 26716
imp 26717 89
all 26718
imp 26719 89
* 1 26716
+ 26721 5
= 998 26722
imp 26723 89
all 26724
imp 26725 89
imp 26726 89
imp 26720 26727
imp 26728 89
* 351 813
s 26730
= 184 26731
imp 26732 89
all 26733
imp 26734 89
* 1 26731
+ 26736 17
= 820 26737
imp 26738 89
all 26739
imp 26740 89
imp 26741 89
imp 26735 26742
imp 26743 89
= 7 26731
imp 26745 89
all 26746
imp 26747 89
+ 26736 5
= 820 26749
imp 26750 89
all 26751
imp 26752 89
imp 26753 89
imp 26748 26754
imp 26755 89
imp 26756 119
imp 26744 26757
* 354 820
s 26759
= 184 26760
imp 26761 89
all 26762
imp 26763 89
* 1 26760
+ 26765 17
= 965 26766
imp 26767 89
all 26768
imp 26769 89
imp 26770 89
imp 26764 26771
imp 26772 89
= 7 26760
imp 26774 89
all 26775
imp 26776 89
+ 26765 5
= 965 26778
imp 26779 89
all 26780
imp 26781 89
imp 26782 89
imp 26777 26783
imp 26784 89
imp 26785 119
imp 26773 26786
all 26787
* 258 965
s 26789
= 184 26790
imp 26791 89
all 26792
imp 26793 89
* 1 26790
+ 26795 17
= 998 26796
imp 26797 89
all 26798
imp 26799 89
imp 26800 89
imp 26794 26801
imp 26802 89
= 7 26790
imp 26804 89
all 26805
imp 26806 89
+ 26795 5
= 998 26808
imp 26809 89
all 26810
imp 26811 89
imp 26812 89
imp 26807 26813
imp 26814 89
imp 26815 119
imp 26803 26816
all 26817
all 26818
= 1713 767
imp 26820 89
all 26821
imp 26822 89
imp 26823 89
imp 765 26824
imp 26825 89
= 1713 893
imp 26827 89
all 26828
imp 26829 89
imp 26830 89
imp 892 26831
imp 26832 89
imp 26833 119
imp 26826 26834
all 26835
all 26836
all 26837
spec 906 353 3959
spec 26838 142 26839
spec 26819 17 26840
spec 26788 1 26841
spec 26758 5 26842
= 374 142
imp 26844 89
all 26845
imp 26846 89
= 352 353
imp 26848 89
all 26849
imp 26850 89
imp 26729 26756
imp 26851 26852
imp 958 25312
all 26854
spec 26855 17 3959
spec 26853 1 26856
mp 26847 26857 3959
mp 26683 26858 3959
mp 20516 26843 26859
mp 20683 26860 3959
subst 26729 1 5 26861 3959
mp 26714 3959 26862
intro 26863
gen 26864
mp 26685 26702 26865
intro 26866
dne 26867
intro 26868
intro 26869
intro 26870
gen 26871
gen 26872
gen 26873
gen 26874
gen 26875
gen 26876
gen 26877
mp 1032 26669 26878
intro 26879
imp 681 623
imp 250 26881
all 26882
+ 353 17
+ 26884 1
= 26885 5
imp 26886 89
all 26887
imp 26888 89
imp 26889 89
imp 26883 26890
imp 26891 89
imp 26892 89
imp 250 26893
imp 26894 89
imp 26895 89
all 26896
+ 813 127
+ 26898 1
= 26899 5
imp 26900 89
all 26901
imp 26902 89
imp 26903 89
imp 626 26904
imp 26905 89
imp 26906 89
imp 250 26907
imp 26908 89
imp 26909 89
all 26910
imp 26911 89
spec 636 128 3959
spec 26912 5 26913
imp 1007 553
imp 1210 26915
all 26916
all 26917
imp 26918 89
imp 1587 26919
imp 26920 89
imp 26921 89
all 26922
imp 26923 89
imp 26924 89
all 26925
imp 26926 89
imp 974 926
imp 958 26928
all 26929
all 26930
imp 26931 89
all 26932
imp 21231 623
imp 250 26934
all 26935
= 1907 5
imp 26937 89
all 26938
imp 26939 89
imp 1007 926
imp 1210 26941
all 26942
all 26943
imp 26944 89
all 26945
imp 26946 89
imp 26940 26947
imp 26936 26948
imp 250 26949
imp 25311 926
imp 812 26951
all 26952
all 26953
imp 26954 89
all 26955
imp 26956 89
imp 21322 26957
imp 626 26958
imp 250 26959
all 26960
= 1915 822
imp 26962 89
all 26963
imp 26964 89
imp 26965 89
imp 819 26966
imp 26967 89
imp 26968 926
imp 812 26969
all 26970
all 26971
imp 26972 89
all 26973
imp 26974 89
imp 11906 26975
imp 626 26976
imp 250 26977
all 26978
all 26979
spec 939 142 3959
spec 26980 127 26981
spec 26961 17 26982
spec 26950 1 26983
mp 250 26984 3959
mp 26883 26985 3959
= 1807 26884
imp 26987 89
all 26988
imp 26989 89
= 1907 26898
imp 26991 89
all 26992
imp 26993 89
imp 26903 26940
imp 26994 26995
imp 123 21322
imp 21286 26997
all 26998
spec 140 142 3959
spec 26999 5430 27000
spec 26996 1 27001
= 5430 5430
spec 26988 5 3959
refl 5430
law 27005
mp 27003 27004 27006
intro 27007
mp 26990 27002 27008
mp 26889 27009 3959
mp 13825 26986 27010
imp 25311 553
imp 1388 27012
all 27013
all 27014
imp 27015 89
imp 3395 27016
imp 27017 89
imp 27018 89
all 27019
imp 27020 89
imp 27021 89
all 27022
imp 27023 89
= 352 26309
imp 27025 89
all 27026
imp 27027 89
* 1 26309
+ 27029 142
= 5 27030
imp 27031 89
all 27032
imp 27033 89
imp 27034 89
imp 27028 27035
imp 27036 89
= 142 24972
imp 27038 89
all 27039
imp 27040 89
imp 27041 89
imp 24970 27042
imp 27043 89
= 127 24972
imp 27045 89
all 27046
imp 27047 89
imp 27048 89
imp 24970 27049
imp 27050 89
imp 27044 27051
imp 1210 27052
all 27053
all 27054
imp 27055 89
imp 27037 27056
imp 27057 89
imp 27058 89
all 27059
imp 21231 725
imp 250 27061
all 27062
= 8 813
imp 27064 89
all 27065
imp 27066 89
imp 27067 798
imp 250 27068
all 27069
* 1048 142
s 27071
= 184 27072
imp 27073 89
all 27074
imp 27075 89
* 1 27072
+ 27077 17
= 5 27078
imp 27079 89
all 27080
imp 27081 89
imp 27082 89
imp 27076 27083
imp 27084 89
= 353 822
imp 27086 89
all 27087
imp 27088 89
imp 27089 89
imp 819 27090
imp 27091 89
imp 27092 836
imp 1388 27093
all 27094
all 27095
imp 27096 89
imp 27085 27097
imp 27098 89
imp 27099 89
all 27100
imp 27101 89
imp 619 27102
imp 27070 27103
imp 301 27104
imp 619 685
imp 250 27106
all 27107
= 5 20676
imp 27109 89
all 27110
imp 27111 89
imp 27112 89
imp 20675 27113
imp 27114 89
= 813 967
imp 27116 89
all 27117
imp 27118 89
imp 27119 89
imp 964 27120
imp 27121 89
= 127 967
imp 27123 89
all 27124
imp 27125 89
imp 27126 89
imp 964 27127
imp 27128 89
imp 27122 27129
imp 812 27130
all 27131
all 27132
imp 27133 89
imp 27115 27134
imp 27135 89
imp 27136 89
all 27137
imp 27138 89
imp 681 27139
imp 27108 27140
imp 677 27141
all 27142
spec 852 1 3959
spec 851 5 27144
spec 27143 127 27145
spec 27105 17 27146
mp 326 27147 3959
mp 27063 27148 3959
= 26899 17
imp 27150 89
all 27151
imp 27152 89
= 128 26898
imp 27154 89
all 27155
imp 27156 89
+ 820 142
= 143 27158
imp 27159 89
all 27160
imp 27161 89
+ 27158 1
= 27163 5
imp 27164 89
all 27165
imp 27166 89
imp 27167 911
imp 27162 27168
spec 13828 26884 13829
spec 27169 5 27170
= 11187 26884
spec 27155 353 3959
spec 10518 353 10519
mp 27172 27173 27174
intro 27175
mp 27157 27171 27176
mp 27153 27177 3959
mp 132 27149 27178
imp 25334 553
imp 1755 27180
all 27181
all 27182
imp 27183 89
imp 4492 27184
imp 27185 89
imp 27186 89
all 27187
imp 27188 89
imp 27189 89
all 27190
imp 27191 89
spec 27190 1 3959
imp 1007 27051
imp 1210 27194
all 27195
all 27196
imp 27197 89
imp 27037 27198
imp 27199 89
spec 27019 17 3959
mp 27037 3959 3959
= 353 25243
imp 27203 89
all 27204
imp 27205 89
imp 27206 89
imp 25241 27207
imp 27208 89
= 142 25243
imp 27210 89
all 27211
imp 27212 89
imp 27213 89
imp 25241 27214
imp 27215 89
imp 27209 27216
imp 9280 27217
= 353 967
imp 27219 89
all 27220
imp 27221 89
imp 27222 89
imp 964 27223
imp 27224 89
imp 27122 27225
imp 1755 27226
all 27227
spec 27228 5 3959
spec 27218 1 27229
mp 1210 27230 3959
* 258 998
s 27232
= 7 27233
imp 27234 89
all 27235
imp 27236 89
* 1 27233
+ 27238 5
= 1713 27239
imp 27240 89
all 27241
imp 27242 89
imp 27243 89
imp 27237 27244
imp 27245 89
imp 27246 27209
imp 9280 27247
imp 25334 27122
imp 1755 27249
all 27250
spec 27251 5 3959
spec 27248 1 27252
mp 1210 27253 3959
mp 1007 27254 3959
mp 27044 27231 27255
intro 27256
intro 27257
gen 27258
gen 27259
mp 27197 27202 27260
intro 27261
mp 27200 27201 27262
intro 27263
mp 27021 27193 27264
intro 27265
intro 27266
mp 27055 3959 3959
intro 27268
intro 27269
mp 27057 3959 27270
intro 27271
dne 27272
mp 27055 27267 27273
intro 27274
intro 27202
intro 27276
mp 27057 3959 27277
intro 27278
dne 27279
mp 27037 27275 27280
intro 27281
mp 27058 27282 3959
mp 27192 3959 27283
intro 27284
gen 27285
mp 27060 27179 27286
intro 27287
dne 27288
mp 27024 3959 27289
intro 27290
gen 27291
mp 26933 27011 27292
intro 27293
dne 27294
intro 27295
mp 26889 3959 3959
intro 27297
intro 27298
mp 26891 3959 27299
intro 27300
dne 27301
mp 26889 27296 27302
intro 27303
mp 26883 3959 3959
intro 27305
intro 27306
mp 26891 3959 27307
intro 27308
dne 27309
mp 26883 27304 27310
intro 27311
mp 26892 3959 3959
intro 27313
intro 27314
mp 26894 3959 27315
intro 27316
dne 27317
mp 26892 27312 27318
intro 27319
mp 250 3959 3959
intro 27321
intro 27322
mp 26894 3959 27323
intro 27324
dne 27325
mp 250 27320 27326
intro 27327
mp 26895 27328 3959
mp 26927 3959 27329
intro 27330
gen 27331
mp 26897 26914 27332
intro 27333
dne 27334
gen 27335
gen 27336
gen 27337
gen 27338
mp 991 26880 27339
intro 27340
imp 974 27051
imp 2446 27342
all 27343
all 27344
imp 27345 89
all 27346
imp 27347 89
imp 619 27348
all 27349
spec 27349 5 3959
mp 5594 27351 5634
intro 27352
= 184 351
imp 27354 89
all 27355
imp 27356 89
imp 27357 27342
all 27358
all 27359
imp 27360 89
all 27361
imp 27362 89
imp 280 27363
imp 27349 27364
all 27365
imp 538 927
all 27367
all 27368
imp 27369 89
all 27370
imp 27371 89
imp 3969 27372
ind 27349
= 0 546
imp 27375 89
all 27376
imp 27377 89
imp 27378 89
imp 544 27379
imp 27380 89
imp 24979 27381
imp 538 27382
all 27383
all 27384
spec 27370 0 3959
mp 27385 27386 26279
intro 27387
intro 27388
mp 27373 27374 27389
mp 619 3959 3959
= 184 354
imp 27392 89
all 27393
imp 27394 89
imp 1007 836
imp 27395 27396
all 27397
all 27398
imp 27399 89
all 27400
imp 27401 89
imp 25250 89
all 27403
imp 974 89
all 27405
imp 27406 89
= 998 546
imp 27408 89
all 27409
imp 27410 89
imp 27411 89
imp 544 27412
imp 27413 89
imp 27414 89
all 27415
imp 27416 89
all 27417
spec 656 353 3959
spec 27418 142 27419
spec 27407 5 27420
imp 25311 27129
imp 1052 27422
all 27423
all 27424
imp 27425 89
all 27426
imp 27427 89
* 351 353
s 27429
= 184 27430
imp 27431 89
all 27432
imp 27433 89
* 1 27430
+ 27435 17
= 5 27436
imp 27437 89
all 27438
imp 27439 89
imp 27440 89
imp 27434 27441
imp 27442 89
imp 27225 27129
imp 958 27444
all 27445
all 27446
imp 27447 89
imp 27443 27448
imp 27449 89
imp 27450 89
all 27451
imp 21231 2497
imp 250 27453
all 27454
* 354 813
s 27456
= 184 27457
imp 27458 89
all 27459
imp 27460 89
* 1 27457
+ 27462 17
= 5 27463
imp 27464 89
all 27465
imp 27466 89
imp 27467 89
imp 27461 27468
imp 27469 89
= 813 1000
imp 27471 89
all 27472
imp 27473 89
imp 27474 89
imp 997 27475
imp 27476 89
= 127 1000
imp 27478 89
all 27479
imp 27480 89
imp 27481 89
imp 997 27482
imp 27483 89
imp 27477 27484
imp 1210 27485
all 27486
all 27487
imp 27488 89
imp 27470 27489
imp 27490 89
imp 27491 89
all 27492
imp 27493 89
imp 21231 27494
imp 27455 27495
imp 8957 27496
imp 619 2879
imp 250 27498
all 27499
= 5 26707
imp 27501 89
all 27502
imp 27503 89
imp 27504 89
imp 26706 27505
imp 27506 89
= 820 25304
imp 27508 89
all 27509
imp 27510 89
imp 27511 89
imp 25302 27512
imp 27513 89
= 127 25304
imp 27515 89
all 27516
imp 27517 89
imp 27518 89
imp 25302 27519
imp 27520 89
imp 27514 27521
imp 812 27522
all 27523
all 27524
imp 27525 89
imp 27507 27526
imp 27527 89
imp 27528 89
all 27529
imp 27530 89
imp 27067 27531
imp 27500 27532
imp 4011 27533
all 27534
= 965 822
imp 27536 89
all 27537
imp 27538 89
imp 27539 89
imp 819 27540
imp 27541 89
imp 27542 836
imp 812 27543
all 27544
all 27545
imp 27546 89
imp 808 27547
imp 27548 89
imp 27549 89
all 27550
imp 27551 89
imp 619 27552
imp 801 27553
imp 301 27554
all 27555
all 27556
spec 852 5 3959
spec 27557 127 27558
spec 27535 17 27559
spec 27497 1 27560
mp 677 27561 3959
imp 4031 89
all 27563
imp 27564 89
imp 27565 2497
imp 250 27566
spec 27567 1 3959
mp 250 27568 3959
= 143 813
imp 27570 89
all 27571
imp 27572 89
imp 13825 123
imp 17637 27574
spec 140 1 3959
spec 139 127 27576
spec 27575 353 27577
mp 681 27578 3959
mp 27573 27579 3959
mp 27067 27569 27580
intro 27581
intro 27582
gen 27583
mp 688 27562 27584
= 2609 142
imp 27586 89
all 27587
imp 27588 89
imp 11906 123
imp 4030 27590
spec 139 813 27576
spec 27591 127 27592
* 351 820
s 27594
= 7 27595
imp 27596 89
all 27597
imp 27598 89
* 1 27595
+ 27600 5
= 965 27601
imp 27602 89
all 27603
imp 27604 89
imp 27605 89
imp 27599 27606
imp 27607 89
imp 5724 89
all 27609
imp 27610 89
imp 27608 27611
= 8 998
imp 27613 89
all 27614
imp 27615 89
imp 1007 27616
all 27617
= 8 1713
imp 27619 89
all 27620
imp 27621 89
imp 26695 27622
all 27623
all 27624
spec 857 813 3959
spec 27625 353 27626
spec 27618 17 27627
spec 27612 1 27628
mp 25250 27629 3959
mp 27565 27593 27630
mp 27589 27631 3959
mp 681 27585 27632
imp 25334 27484
imp 12384 27634
all 27635
all 27636
imp 27637 89
all 27638
imp 27639 89
spec 27638 1 3959
imp 6964 89
= 374 820
imp 27643 89
all 27644
imp 27645 89
= 813 26808
imp 27647 89
all 27648
imp 27649 89
imp 27650 89
imp 26807 27651
imp 27652 89
= 142 26808
imp 27654 89
all 27655
imp 27656 89
imp 27657 89
imp 26807 27658
imp 27659 89
imp 27653 27660
imp 27646 27661
= 353 25304
imp 27663 89
all 27664
imp 27665 89
imp 27666 89
imp 25302 27667
imp 27668 89
imp 27514 27669
imp 1388 27670
all 27671
spec 27672 5 3959
spec 27662 1 27673
mp 958 27674 3959
* 258 1713
s 27676
= 7 27677
imp 27678 89
all 27679
imp 27680 89
* 1 27677
+ 27682 5
= 1915 27683
imp 27684 89
all 27685
imp 27686 89
imp 27687 89
imp 27681 27688
imp 27689 89
imp 27690 27653
imp 27646 27691
imp 25358 27514
imp 1388 27693
all 27694
spec 27695 5 3959
spec 27692 1 27696
mp 958 27697 3959
mp 25311 27698 3959
mp 27225 27675 27699
intro 27700
spec 25449 353 25450
spec 5942 353 5943
mp 1052 27703 3959
mp 17642 27702 27704
mp 27642 27705 3959
mp 958 27701 27706
mp 27129 3959 27707
intro 27708
* 6 965
s 27710
= 184 27711
imp 27712 89
all 27713
imp 27714 89
* 1 27711
+ 27716 17
= 142 27717
imp 27718 89
all 27719
imp 27720 89
imp 27721 89
imp 27715 27722
imp 27723 89
subst 321 5 353 3959 4001
* 1048 998
s 27726
= 7 27727
imp 27728 89
all 27729
imp 27730 89
* 1 27727
+ 27732 5
= 1713 27733
imp 27734 89
all 27735
imp 27736 89
imp 27737 89
imp 27731 27738
imp 27739 89
* 1759 965
s 27741
= 7 27742
imp 27743 89
all 27744
imp 27745 89
* 1 27742
+ 27747 5
= 142 27748
imp 27749 89
all 27750
imp 27751 89
imp 27752 89
imp 27746 27753
imp 27754 89
= 352 27727
imp 27756 89
all 27757
imp 27758 89
+ 27732 142
= 1713 27760
imp 27761 89
all 27762
imp 27763 89
imp 27764 89
imp 27759 27765
imp 27766 89
* 1759 1713
s 27768
= 3383 27769
imp 27770 89
all 27771
imp 27772 89
* 1 27769
+ 27774 353
= 1915 27775
imp 27776 89
all 27777
imp 27778 89
imp 27779 89
imp 27773 27780
imp 27781 89
= 7 27769
imp 27783 89
all 27784
imp 27785 89
+ 27774 5
= 1915 27787
imp 27788 89
all 27789
imp 27790 89
imp 27791 89
imp 27786 27792
imp 27793 89
imp 27794 6401
imp 27782 27795
* 2924 1915
s 27797
= 184 27798
imp 27799 89
all 27800
imp 27801 89
* 1 27798
+ 27803 17
= 2616 27804
imp 27805 89
all 27806
imp 27807 89
imp 27808 89
imp 27802 27809
imp 27810 89
= 7 27798
imp 27812 89
all 27813
imp 27814 89
+ 27803 5
= 2616 27816
imp 27817 89
all 27818
imp 27819 89
imp 27820 89
imp 27815 27821
imp 27822 89
imp 27823 119
imp 27811 27824
all 27825
* 258 2616
s 27827
= 184 27828
imp 27829 89
all 27830
imp 27831 89
* 1 27828
+ 27833 17
= 4089 27834
imp 27835 89
all 27836
imp 27837 89
imp 27838 89
imp 27832 27839
imp 27840 89
= 7 27828
imp 27842 89
all 27843
imp 27844 89
+ 27833 5
= 4089 27846
imp 27847 89
all 27848
imp 27849 89
imp 27850 89
imp 27845 27851
imp 27852 89
imp 27853 119
imp 27841 27854
all 27855
all 27856
= 4212 767
imp 27858 89
all 27859
imp 27860 89
imp 27861 89
imp 765 27862
imp 27863 89
= 4212 893
imp 27865 89
all 27866
imp 27867 89
imp 27868 89
imp 892 27869
imp 27870 89
imp 27871 119
imp 27864 27872
all 27873
all 27874
all 27875
spec 906 998 3959
spec 27876 965 27877
spec 27857 353 27878
spec 27826 127 27879
spec 27796 1 27880
mp 27767 27881 3959
mp 27740 27882 3959
subst 27755 127 1 27883 3959
intro 27884
* 6 1713
s 27886
= 184 27887
imp 27888 89
all 27889
imp 27890 89
* 1 27887
+ 27892 17
= 1915 27893
imp 27894 89
all 27895
imp 27896 89
imp 27897 89
imp 27891 27898
imp 27899 89
subst 2880 353 5 27725 3993
subst 27900 5 353 27901 3959
mp 27740 27885 27902
subst 27724 353 5 27725 27903
mp 27129 3959 27904
intro 27905
mp 27642 27709 27906
intro 27907
dne 27908
intro 27909
intro 27910
gen 27911
gen 27912
mp 27425 27641 27913
intro 27914
intro 27915
mp 27447 3959 3959
intro 27917
intro 27918
mp 27449 3959 27919
intro 27920
dne 27921
mp 27447 27916 27922
intro 27923
mp 27443 3959 3959
intro 27925
intro 27926
mp 27449 3959 27927
intro 27928
dne 27929
mp 27443 27924 27930
intro 27931
mp 27450 27932 3959
mp 27640 3959 27933
intro 27934
gen 27935
mp 27452 27633 27936
intro 27937
dne 27938
mp 27428 3959 27939
intro 27940
gen 27941
mp 27404 27421 27942
intro 27943
dne 27944
mp 27402 3959 27945
intro 27946
gen 27947
mp 27347 27391 27948
intro 27949
dne 27950
intro 27951
= 25 183
imp 27953 89
all 27954
imp 27955 89
imp 201 123
imp 27956 27957
spec 139 208 27576
spec 27958 17 27959
spec 117 1 3959
mp 117 27960 27961
mp 280 27962 3959
mp 619 27952 27963
intro 27964
intro 27965
gen 27966
mp 27366 27390 27967
mp 27350 27353 27968
intro 27969
intro 27970
intro 27971
gen 27972
gen 27973
gen 27974
gen 27975
mp 940 27341 27976
intro 27977
+ 775 5
= 27979 353
imp 27980 89
all 27981
imp 27982 89
imp 27983 89
imp 892 27984
imp 27985 89
+ 775 17
= 27987 353
imp 27988 89
all 27989
imp 27990 89
imp 27991 89
imp 765 27992
imp 27993 89
= 374 27430
imp 27995 89
all 27996
imp 27997 89
* 27430 1
+ 27999 127
= 28000 813
imp 28001 89
all 28002
imp 28003 89
imp 28004 89
imp 27998 28005
imp 28006 89
= 7 27430
imp 28008 89
all 28009
imp 28010 89
+ 27999 5
= 28012 813
imp 28013 89
all 28014
imp 28015 89
imp 28016 89
imp 28011 28017
imp 28018 89
imp 28019 396
imp 28007 28020
* 27457 1
+ 28022 17
= 28023 820
imp 28024 89
all 28025
imp 28026 89
imp 28027 89
imp 27461 28028
imp 28029 89
= 7 27457
imp 28031 89
all 28032
imp 28033 89
+ 28022 5
= 28035 820
imp 28036 89
all 28037
imp 28038 89
imp 28039 89
imp 28034 28040
imp 28041 89
imp 28042 119
imp 28030 28043
all 28044
= 863 965
imp 28046 89
all 28047
imp 28048 89
imp 28049 89
imp 862 28050
imp 28051 89
= 264 965
imp 28053 89
all 28054
imp 28055 89
imp 28056 89
imp 262 28057
imp 28058 89
imp 28059 119
imp 28052 28060
all 28061
all 28062
spec 882 142 3959
spec 28063 539 28064
spec 28045 5 28065
spec 28021 1 28066
+ 27435 5
= 813 28068
imp 28069 89
all 28070
imp 28071 89
imp 28072 89
imp 28011 28073
imp 28074 89
imp 28075 28019
* 815 1
+ 28077 5
= 28078 820
imp 28079 89
all 28080
imp 28081 89
imp 28082 89
imp 819 28083
imp 28084 89
imp 829 28085
all 28086
= 965 546
imp 28088 89
all 28089
imp 28090 89
imp 28091 89
imp 544 28092
imp 28093 89
= 639 965
imp 28095 89
all 28096
imp 28097 89
imp 28098 89
imp 544 28099
imp 28100 89
imp 28094 28101
all 28102
all 28103
spec 887 142 3959
spec 28104 127 28105
spec 28087 17 28106
spec 28076 5 28107
mp 774 28108 3959
mp 27994 28067 28109
spec 28076 1 28107
mp 900 28111 3959
mp 27986 28110 28112
intro 28113
intro 28114
gen 28115
gen 28116
gen 28117
gen 28118
gen 28119
mp 907 27978 28120
intro 28121
mp 544 3959 3959
intro 28123
intro 28124
mp 552 3959 28125
intro 28126
dne 28127
mp 544 3959 28128
mp 550 3959 3959
intro 28130
intro 28131
mp 552 3959 28132
intro 28133
dne 28134
spec 27989 1 3959
* 733 5
+ 28137 17
= 28138 1
refl 142
law 28140
subst 2952 142 546 3959 28141
= 28138 42
= 775 766
spec 66 540 3959
spec 28144 1 28145
refl 639
law 28147
subst 28143 638 545 28146 28148
subst 28139 546 142 28142 28149
mp 640 28136 28150
intro 28151
mp 27991 3959 28152
intro 28153
gen 28154
mp 549 28135 28155
intro 28156
dne 28157
mp 643 28129 28158
intro 28159
intro 28160
gen 28161
gen 28162
gen 28163
gen 28164
mp 888 28122 28165
intro 28166
imp 364 89
all 28168
+ 359 17
= 360 28170
= 9831 3450
imp 28172 21152
= 6454 13
imp 28174 21178
all 28175
spec 46 127 3959
spec 28176 17 28177
spec 28173 359 28178
+ 20257 142
= 28180 1
+ 20245 127
+ 20257 127
= 28182 28183
= 374 354
imp 28185 89
all 28186
imp 28187 89
= 352 1048
imp 28189 89
all 28190
imp 28191 89
+ 1230 127
= 28193 813
+ 20245 142
= 28195 813
imp 28196 219
imp 28194 28197
imp 28192 28198
= 3383 1759
imp 28200 89
all 28201
imp 28202 89
+ 1392 142
= 28204 820
* 1048 1
+ 28206 353
= 28207 820
imp 28208 219
imp 28205 28209
imp 28203 28210
all 28211
= 4480 2924
imp 28213 89
all 28214
imp 28215 89
+ 1760 353
= 28217 965
* 1759 1
+ 28219 17
= 28220 965
imp 28221 219
imp 28218 28222
imp 28216 28223
all 28224
all 28225
= 352 3532
imp 28227 89
all 28228
imp 28229 89
+ 2925 127
= 28231 998
* 2924 1
+ 28233 17
= 28234 998
imp 28235 219
imp 28232 28236
imp 28230 28237
all 28238
all 28239
all 28240
= 360 1713
= 363 1713
imp 28243 219
imp 28242 28244
imp 358 28245
all 28246
all 28247
all 28248
all 28249
spec 372 353 3959
spec 28250 142 28251
spec 28241 17 28252
spec 28226 127 28253
spec 28212 1 28254
spec 28199 5 28255
mp 28188 28256 3959
mp 364 28257 3959
mp 361 28258 3959
mp 123 6202 28259
= 3383 1048
imp 28261 89
all 28262
imp 28263 89
= 28180 813
= 28182 813
imp 28266 619
imp 28265 28267
imp 28264 28268
= 4480 1759
imp 28270 89
all 28271
imp 28272 89
+ 1392 353
= 28274 820
+ 28206 142
= 28276 820
imp 28277 219
imp 28275 28278
imp 28273 28279
all 28280
= 10753 2924
imp 28282 89
all 28283
imp 28284 89
+ 1760 813
= 28286 965
imp 28287 28222
imp 28285 28288
all 28289
all 28290
spec 28241 127 28252
spec 28291 17 28292
spec 28281 5 28293
spec 28269 1 28294
mp 358 28295 3959
mp 361 28296 3959
mp 364 28297 3959
mp 219 28260 28298
subst 321 5 1 28299 4001
subst 3661 1 5 28300 5894
refl 28170
law 28302
subst 28184 5 1 28301 28303
= 1 28193
refl 363
law 28306
subst 28305 363 353 3959 28307
subst 3997 363 28170 28304 28308
subst 28181 353 28170 28309 3959
mp 28171 28179 28310
mp 12819 3959 28311
intro 28312
gen 28313
mp 28169 3959 28314
intro 28315
dne 28316
mp 37 3959 28317
intro 28318
gen 28319
mp 866 3959 28320
intro 28321
dne 28322
intro 28323
mp 874 3959 3959
intro 28325
intro 28326
mp 876 3959 28327
intro 28328
dne 28329
mp 874 28324 28330
intro 28331
mp 262 3959 3959
intro 28333
intro 28334
mp 876 3959 28335
intro 28336
dne 28337
mp 262 28332 28338
intro 28339
mp 877 28340 3959
intro 28341
mp 867 3959 3959
intro 28343
intro 28344
mp 869 3959 28345
intro 28346
dne 28347
mp 867 28342 28348
intro 28349
mp 862 3959 3959
intro 28351
intro 28352
mp 869 3959 28353
intro 28354
dne 28355
mp 862 28350 28356
intro 28357
mp 870 28358 3959
intro 28359
intro 28360
gen 28361
gen 28362
gen 28363
gen 28364
mp 883 28167 28365
intro 28366
+ 5 545
= 28368 142
spec 17635 545 3959
* 5 733
+ 17 28371
= 28372 1
spec 5530 545 5531
subst 28373 546 142 28142 28374
mp 28369 28370 28375
intro 28376
mp 17637 3959 28377
intro 28378
gen 28379
mp 549 28135 28380
intro 28381
dne 28382
intro 28383
gen 28384
gen 28385
gen 28386
gen 28387
mp 858 28367 28388
intro 28389
* 6 353
s 28391
* 28392 1
* 27430 17
s 28394
= 28393 28395
imp 28396 89
all 28397
imp 28398 89
imp 412 28399
all 28400
imp 28401 89
all 28402
imp 219 685
imp 250 28404
all 28405
* 6 813
s 28407
* 28408 1
* 25237 17
s 28410
= 28409 28411
imp 28412 89
all 28413
imp 28414 89
imp 280 28415
all 28416
imp 28417 89
all 28418
imp 28419 89
imp 28406 28420
imp 677 28421
spec 747 17 3959
spec 28422 5 28423
mp 301 28424 3959
mp 801 28425 3959
+ 27435 127
= 5 28427
imp 28428 89
all 28429
imp 28430 89
imp 28431 89
imp 27998 28432
imp 28433 89
imp 974 27129
imp 958 28435
all 28436
all 28437
imp 28438 89
imp 28434 28439
imp 28440 89
imp 28441 89
all 28442
imp 28443 89
s 28137
* 732 353
+ 28446 17
* 28445 28447
+ 353 28448
= 28449 767
imp 28450 89
all 28451
imp 28452 89
imp 28453 89
imp 765 28454
imp 28455 89
* 27457 127
s 28457
* 27456 820
+ 28459 142
* 28458 28460
+ 820 28461
= 28462 822
imp 28463 89
all 28464
imp 28465 89
imp 28466 89
imp 819 28467
imp 28468 89
imp 829 28469
imp 812 28470
all 28471
all 28472
imp 28473 89
imp 28456 28474
imp 28475 89
s 638
* 539 142
+ 28478 5
* 28477 28479
+ 142 28480
spec 28442 28481 3959
= 25 732
imp 28483 89
all 28484
imp 28485 89
imp 136 5941
spec 190 5 3959
spec 28487 539 28488
= 143 732
imp 28490 89
all 28491
imp 28492 89
imp 13825 136
imp 21410 28494
imp 123 911
imp 1792 28496
all 28497
spec 140 5 3959
spec 28498 127 28499
spec 28495 539 28500
mp 17552 28501 3959
+ 5574 1
= 28503 732
imp 28504 89
all 28505
imp 28506 89
= 143 5574
imp 28508 89
all 28509
imp 28510 89
* 51 353
= 1807 28512
imp 28513 89
all 28514
imp 28515 89
+ 28512 1
= 28517 5
imp 28518 89
all 28519
imp 28520 89
imp 28521 13825
imp 28516 28522
imp 123 26940
imp 21268 28524
all 28525
spec 140 127 3959
spec 28526 5507 28527
spec 28523 539 28528
= 127 5507
spec 19548 5507 19549
= 1 5574
spec 56 127 3959
refl 5507
law 28534
subst 28532 5507 127 28533 28535
mp 28530 28531 28536
mp 28511 28529 28537
= 143 142
imp 28539 89
all 28540
imp 28541 89
= 28517 359
imp 28543 89
all 28544
imp 28545 89
imp 13825 28546
imp 14882 28547
+ 5496 1
= 28549 1230
imp 28550 89
all 28551
imp 28552 89
imp 123 28553
imp 13011 28554
all 28555
= 28549 163
imp 28557 89
all 28558
imp 28559 89
imp 123 28560
imp 301 28561
all 28562
all 28563
spec 172 51 3959
spec 28564 183 28565
spec 28556 127 28566
spec 28548 127 28567
mp 14878 28568 14891
spec 107 127 3959
mp 28542 28569 28570
mp 28507 28538 28571
mp 28493 28502 28572
mp 28486 28489 28573
mp 765 3959 28574
* 1 28479
+ 28576 142
* 28577 540
+ 28578 5
= 28481 28579
spec 28451 28577 3959
s 775
* 28582 28447
+ 353 28583
* 1 28447
+ 28585 353
* 28586 733
+ 28587 17
= 28584 28588
s 27999
* 27429 813
+ 28591 5
* 28590 28592
+ 813 28593
* 1 28592
+ 28595 813
* 28596 27430
+ 28597 5
= 28594 28598
all 28599
s 28022
* 27456 17
+ 28602 5
* 28601 28603
+ 17 28604
* 1 28603
+ 28606 17
* 28607 27457
+ 28608 5
= 28605 28609
all 28610
all 28611
spec 760 539 3959
spec 28612 142 28613
spec 28600 5 28614
spec 28589 1 28615
mp 28580 28581 28616
intro 28617
mp 28453 28575 28618
intro 28619
mp 28456 3959 28620
= 28077 28461
imp 28622 89
all 28623
imp 28624 89
* 26670 1
= 28626 5
imp 28627 89
all 28628
imp 28629 89
+ 965 5
= 28631 26707
imp 28632 89
all 28633
imp 28634 89
imp 28635 89
imp 26706 28636
imp 28637 89
imp 28630 28638
imp 26714 28639
+ 28591 127
* 28395 28641
= 184 26716
imp 28643 89
all 28644
imp 28645 89
+ 26721 17
= 998 28647
imp 28648 89
all 28649
imp 28650 89
imp 28651 89
imp 28646 28652
imp 28653 89
* 26716 1
= 28655 5
imp 28656 89
all 28657
imp 28658 89
+ 998 5
= 28660 28647
imp 28661 89
all 28662
imp 28663 89
imp 28664 89
imp 28646 28665
imp 28666 89
imp 28659 28667
imp 28654 28668
all 28669
= 184 27233
imp 28671 89
all 28672
imp 28673 89
+ 27238 17
= 1713 28675
imp 28676 89
all 28677
imp 28678 89
imp 28679 89
imp 28674 28680
imp 28681 89
* 27233 1
= 28683 5
imp 28684 89
all 28685
imp 28686 89
+ 1713 5
= 28688 28675
imp 28689 89
all 28690
imp 28691 89
imp 28692 89
imp 28674 28693
imp 28694 89
imp 28687 28695
imp 28682 28696
all 28697
all 28698
= 1915 767
imp 28700 89
all 28701
imp 28702 89
imp 28703 89
imp 765 28704
imp 28705 89
+ 1915 5
= 28707 767
imp 28708 89
all 28709
imp 28710 89
imp 28711 89
imp 765 28712
imp 28713 89
imp 779 28714
imp 28706 28715
all 28716
all 28717
all 28718
spec 793 813 3959
spec 28719 353 28720
spec 28699 5 28721
spec 28670 1 28722
spec 28640 28642 28723
mp 829 28724 3959
= 28077 28458
imp 28726 89
all 28727
imp 28728 89
* 1048 820
s 28730
* 28731 142
s 28732
= 28626 28733
imp 28734 89
all 28735
imp 28736 89
* 28733 5
= 28626 28738
imp 28739 89
all 28740
imp 28741 89
imp 28737 28742
= 28655 17
imp 28744 89
all 28745
imp 28746 89
= 28655 69
imp 28748 89
all 28749
imp 28750 89
imp 28747 28751
all 28752
spec 607 28392 3959
spec 28753 28395 28754
spec 28743 28641 28755
* 6 820
s 28757
* 28758 1
= 28759 28733
imp 28760 89
all 28761
imp 28762 89
imp 6274 28763
spec 28764 5 3959
mp 812 28765 3959
mp 28729 28756 28766
mp 28625 28725 28767
intro 28768
intro 28769
gen 28770
gen 28771
mp 28473 28621 28772
intro 28773
mp 28476 28482 28774
intro 28775
mp 28444 3959 28776
intro 28777
gen 28778
mp 28403 28426 28779
intro 28780
dne 28781
intro 28782
intro 28783
intro 28784
gen 28785
gen 28786
gen 28787
gen 28788
mp 853 28390 28789
intro 28790
mp 765 3959 3959
intro 28792
intro 28793
mp 773 3959 28794
intro 28795
dne 28796
mp 765 3959 28797
mp 771 3959 3959
intro 28799
intro 28800
mp 773 3959 28801
intro 28802
dne 28803
= 10643 28427
imp 28805 89
all 28806
imp 28807 89
= 27999 17
imp 28809 89
all 28810
+ 27462 142
= 10645 28812
imp 28813 89
all 28814
imp 28815 89
* 8 27430
+ 28817 127
= 10643 28818
spec 28814 8 3959
* 18 27457
+ 28821 142
= 3450 28822
* 5 27430
+ 28824 127
subst 2600 813 28825 3959 5748
* 17 27457
+ 28827 142
+ 28828 1
= 28829 28822
* 27457 5
= 1 28831
refl 27999
law 28833
subst 28832 27999 17 3959 28834
subst 296 17 27999 28835 5316
+ 28828 28831
= 28837 1
* 1 17263
* 5 17263
+ 1094 127
+ 28840 28841
+ 5 28842
+ 5321 28843
+ 28839 28844
+ 1 28845
= 1 28822
= 28822 1
+ 28840 1094
+ 5 28849
+ 5321 28850
+ 28839 28851
+ 1 28852
+ 28853 127
* 5 13546
* 17 13546
+ 28856 10351
+ 17 28857
+ 1494 28858
+ 28855 28859
+ 5 28860
+ 28861 142
= 28862 1
+ 28852 127
+ 1 28864
+ 28860 142
+ 5 28866
= 28867 8
= 28866 1
+ 28851 127
+ 28839 28870
+ 28859 142
+ 28855 28872
+ 28855 1
= 28873 28874
= 28872 1
+ 28850 127
+ 5321 28877
+ 28858 142
+ 1494 28879
= 28880 5327
= 28879 1
+ 28849 127
+ 5 28883
+ 28857 142
+ 17 28885
= 28886 25
+ 28857 1
+ 10351 1
+ 28856 28889
= 28888 28890
* 127 13552
+ 28892 5
+ 28893 1
+ 28892 8
= 28894 28895
all 28896
spec 23 28840 3959
spec 28897 1094 28898
spec 28891 127 28899
refl 28884
law 28901
subst 28887 28883 28842 28900 28902
+ 28858 1
+ 17 28888
= 28904 28905
spec 8407 28849 8408
spec 28906 127 28907
subst 28882 28884 28843 28903 28908
refl 28878
law 28910
subst 28881 28877 28843 28909 28911
+ 28859 1
+ 1494 28904
= 28913 28914
+ 18727 5
+ 28916 1
+ 18727 8
= 28917 28918
all 28919
spec 23 5321 3959
spec 28920 28850 28921
spec 28915 127 28922
subst 28876 28878 28844 28912 28923
refl 28871
law 28925
subst 28875 28870 28844 28924 28926
+ 28860 1
+ 28855 28913
= 28928 28929
* 17 13552
+ 28931 5
+ 28932 1
+ 28931 8
= 28933 28934
all 28935
spec 23 28839 3959
spec 28936 28851 28937
spec 28930 127 28938
subst 28869 28871 28845 28927 28939
refl 28865
law 28941
subst 28868 28864 28845 28940 28942
+ 28861 1
+ 5 28928
= 28944 28945
spec 22 28852 8343
spec 28946 127 28947
subst 28863 28865 28846 28943 28948
= 28822 9831
= 28821 1
+ 17263 353
+ 51 28952
* 13 28953
+ 13546 813
+ 51 28955
* 5318 28956
= 28957 1
+ 28839 5321
+ 1 28959
+ 28960 28850
+ 28855 1494
+ 5 28962
+ 28963 28858
= 28964 1
+ 28959 28850
+ 1 28966
+ 28962 28858
+ 5 28968
= 28969 8
+ 28962 1
+ 28855 5327
= 28971 28972
spec 28936 5321 28937
spec 28973 28850 28974
refl 28967
law 28976
subst 28970 28966 28852 28975 28977
+ 28963 1
+ 5 28971
= 28979 28980
spec 22 28959 8343
spec 28981 28850 28982
subst 28965 28967 28853 28978 28983
* 1 28953
* 5 28953
+ 28985 28986
* 5 28956
* 17 28956
+ 28988 28989
= 28990 1
+ 28960 28986
+ 28963 28989
= 28993 28979
= 28989 1
* 5 51
* 5 28952
+ 28996 28997
* 17 28955
+ 10421 28999
= 29000 1
+ 5 28997
+ 17 28999
= 29003 25
+ 13546 1
* 17 29005
+ 28856 70
= 29006 29007
* 127 8
+ 163 302
= 29009 29010
all 29011
spec 74 5 3959
spec 29012 17263 29013
spec 29008 353 29014
refl 29002
law 29016
subst 29004 28997 28849 29015 29017
+ 1 28999
= 29000 29019
refl 28998
law 29021
subst 29020 28996 5 23048 29022
subst 29001 29002 28850 29018 29023
* 17 246
+ 10421 70
= 29025 29026
spec 29012 51 29013
spec 29027 28952 29028
subst 28995 28998 28850 29024 29029
refl 28992
law 29031
subst 28994 28986 28850 29030 29032
+ 1 28989
= 28990 29034
= 28988 1
* 1 28952
+ 52 29037
* 5 28955
+ 28996 29039
= 29040 1
+ 1 29037
+ 5 29039
= 29043 8
* 5 29005
+ 28855 59
= 29045 29046
spec 74 1 3959
spec 73 17263 29048
spec 29047 353 29049
refl 29042
law 29051
subst 29044 29037 28959 29050 29052
+ 1 29039
= 29040 29054
spec 53 1 3959
refl 29038
law 29057
subst 29055 52 1 29056 29058
subst 29041 29042 28960 29053 29059
* 5 246
+ 28996 59
= 29061 29062
spec 73 51 29048
spec 29063 28952 29064
subst 29036 29038 28960 29060 29065
refl 28987
law 29067
subst 29035 28985 28960 29066 29068
subst 28991 28992 28961 29033 29069
* 5318 1
+ 59 70
= 29071 29072
spec 80 1 3959
spec 79 5 29074
spec 29073 28953 29075
subst 28958 28987 28961 29070 29076
subst 28958 28961 28853 28984 29077
* 13 27430
* 5318 27457
= 29080 29071
= 27457 1
+ 28952 51
+ 28955 51
= 29084 1
+ 17263 5705
+ 13546 246
+ 51 29005
= 29087 29088
+ 13552 8
+ 5 13564
= 29090 29091
all 29092
spec 34 17263 3959
spec 29093 51 29094
spec 29089 353 29095
+ 17263 8352
+ 13546 8356
= 29098 29005
refl 29097
law 29100
subst 29099 8352 5705 8355 29101
+ 28955 1
+ 13546 1907
= 29103 29104
+ 13552 5
+ 29106 1
= 29107 29090
all 29108
spec 23 17263 3959
spec 29109 353 29110
spec 29105 51 29111
subst 29085 29097 29086 29102 29112
subst 29085 29086 28953 29096 29113
s 28952
= 1 29084
+ 28952 0
s 29117
+ 28955 0
s 29119
= 29120 208
add0 28952
law 29122
refl 29118
law 29124
subst 29121 29117 28952 29123 29125
addS 28952 0
law 29127
subst 29085 29118 29115 29126 29128
refl 29083
law 29130
subst 29116 29083 29115 29129 29131
= 27457 208
= 27456 1
* 9771 353
* 5705 813
= 29136 1
+ 353 17263
spec 8353 17263 8354
+ 28512 17263
+ 10449 13546
+ 1 13546
= 29141 29142
spec 56 353 3959
refl 29140
law 29145
subst 29143 28512 353 29144 29146
* 5705 1
+ 55 1746
= 29148 29149
spec 5773 142 5774
spec 29150 353 29151
subst 29137 29140 29138 29147 29152
subst 29137 29138 28952 29139 29153
= 27456 5329
refl 27429
law 29156
subst 29155 351 9771 13662 29157
subst 29134 29135 28952 29154 29158
refl 27430
law 29160
subst 29133 27429 28952 29159 29161
subst 29082 29115 29083 29132 29162
subst 29082 29083 28953 29114 29163
refl 29079
law 29165
subst 29081 27430 28953 29164 29166
= 28821 27462
refl 28817
law 29169
subst 29168 8 13 8380 29170
subst 28951 29079 28954 29167 29171
subst 28951 28954 28853 29078 29172
refl 28818
law 29174
subst 28950 28817 28853 29173 29175
subst 28848 28854 28846 28949 29176
subst 28847 28818 28846 29177 29175
+ 28843 28960
+ 10351 142
+ 28856 29180
+ 17 29181
+ 29182 28963
= 29183 1
+ 5321 28842
+ 28839 29185
+ 1 29186
+ 5 29187
+ 1494 29181
+ 28855 29189
+ 5 29190
+ 17 29191
= 29192 1
+ 5 29186
+ 1 29194
+ 17 29190
+ 5 29196
= 29197 8
= 29196 1
+ 5 29185
+ 28839 29200
+ 17 29189
+ 28855 29202
= 29203 28874
+ 17 5327
+ 1494 25
= 29205 29206
spec 8334 5321 8335
spec 29207 28842 29208
refl 29201
law 29210
subst 29204 29200 28844 29209 29211
+ 17 28874
+ 28855 25
= 29213 29214
spec 8334 28839 8335
spec 29215 29185 29216
subst 29199 29201 28845 29212 29217
refl 29195
law 29219
subst 29198 29194 28845 29218 29220
spec 32 29186 8427
subst 29193 29195 28846 29221 29222
+ 28842 28960
+ 5 29224
+ 29181 28963
+ 17 29226
= 29227 25
= 29226 1
+ 5321 28841
+ 28839 29230
+ 1 29231
+ 28840 29232
+ 1494 29180
+ 28855 29234
+ 5 29235
+ 28856 29236
= 29237 1
+ 28840 29231
+ 1 29239
+ 28856 29235
+ 5 29241
= 29242 8
= 29241 1
+ 28840 29230
+ 28839 29245
+ 28856 29234
+ 28855 29247
= 29248 28874
+ 28856 5327
+ 28856 1
+ 1494 29251
= 29250 29252
+ 28892 1
+ 5 29254
= 28895 29255
all 29256
spec 34 28840 3959
spec 29257 5321 29258
spec 29253 28841 29259
refl 29246
law 29261
subst 29249 29245 29185 29260 29262
+ 28856 28874
+ 28855 29251
= 29264 29265
spec 29257 28839 29258
spec 29266 29230 29267
subst 29244 29246 29186 29263 29268
refl 29240
law 29270
subst 29243 29239 29186 29269 29271
+ 28856 8
+ 5 29251
= 29273 29274
spec 29257 1 29258
spec 29275 29231 29276
subst 29238 29240 29187 29272 29277
+ 28841 28960
+ 28840 29279
+ 29180 28963
+ 28856 29281
= 29282 29251
= 29281 1
+ 5321 127
+ 28839 29285
+ 1 29286
+ 1094 29287
+ 1494 142
+ 28855 29289
+ 5 29290
+ 10351 29291
= 29292 1
+ 1094 29286
+ 1 29294
+ 10351 29290
+ 5 29296
= 29297 8
= 29296 1
+ 1094 29285
+ 28839 29300
+ 10351 29289
+ 28855 29302
= 29303 28874
+ 10351 5327
+ 1494 28889
= 29305 29306
+ 10365 8
+ 5 10569
= 29308 29309
all 29310
spec 34 1094 3959
spec 29311 5321 29312
spec 29307 127 29313
refl 29301
law 29315
subst 29304 29300 29230 29314 29316
+ 10351 28874
+ 28855 28889
= 29318 29319
spec 29311 28839 29312
spec 29320 29285 29321
subst 29299 29301 29231 29317 29322
refl 29295
law 29324
subst 29298 29294 29231 29323 29325
+ 10351 8
+ 5 28889
= 29327 29328
spec 29311 1 29312
spec 29329 29286 29330
subst 29293 29295 29232 29326 29331
+ 127 28960
+ 1094 29333
+ 142 28963
+ 10351 29335
= 29336 28889
= 29335 1
+ 127 28959
+ 1 29339
+ 142 28962
+ 5 29341
= 29342 8
= 29341 1
+ 127 5321
+ 28839 29345
+ 142 1494
+ 28855 29347
= 29348 28874
spec 9832 5321 9833
refl 29346
law 29351
subst 29349 29345 29285 29350 29352
+ 142 28874
+ 28855 143
= 29354 29355
spec 9778 28839 9779
spec 29356 5321 29357
subst 29344 29346 29286 29353 29358
refl 29340
law 29360
subst 29343 29339 29286 29359 29361
spec 9778 1 9779
spec 10556 28959 29363
subst 29338 29340 29287 29362 29364
refl 29334
law 29366
subst 29337 29333 29287 29365 29367
+ 29180 1
+ 10351 143
= 29369 29370
+ 10365 5
+ 29372 1
= 29373 29308
all 29374
spec 23 1094 3959
spec 29375 127 29376
spec 29371 28960 29377
subst 29284 29334 29288 29368 29378
subst 29284 29288 29232 29332 29379
refl 29280
law 29381
subst 29283 29279 29232 29380 29382
+ 29181 1
+ 28856 29369
= 29384 29385
spec 28897 28841 28898
spec 29386 28960 29387
subst 29229 29280 29233 29383 29388
subst 29229 29233 29187 29278 29389
refl 29225
law 29391
subst 29228 29224 29187 29390 29392
+ 29182 1
+ 17 29384
= 29394 29395
spec 8407 28842 8408
spec 29396 28960 29397
subst 29184 29225 29188 29393 29398
subst 29184 29188 28846 29223 29399
+ 28843 27999
+ 29182 28831
= 29402 29394
= 28831 1
* 28953 1
* 28956 5
= 29406 1
* 28952 1
+ 55 29408
* 28955 5
+ 520 29410
= 29411 1
+ 1 29408
+ 5 29410
= 29414 8
= 29410 1
+ 22589 1746
* 13546 5
+ 29418 4664
= 29419 1
+ 28839 1746
+ 28855 4664
= 29422 28874
refl 29421
law 29424
subst 29423 1746 5321 5338 29425
= 29419 19685
= 29418 1
* 142 5321
* 353 1494
= 29430 1
* 3314 353
* 1094 1
* 5 1746
= 29433 29434
spec 85 142 12164
spec 29435 353 29436
* 1269 353
* 2339 813
= 29439 5329
spec 22559 1 22560
refl 29438
law 29442
subst 29440 1269 3314 29441 29443
= 1 29439
spec 24007 1 24008
spec 16564 353 29446
subst 29445 29438 29429 29447 29443
subst 29431 29438 29432 29444 29448
subst 29431 29432 28839 29437 29449
* 353 4664
= 29451 1746
refl 22590
law 29453
subst 29452 1746 5321 5338 29454
* 13546 1
* 353 1958
= 29456 29457
spec 24007 353 24008
spec 29458 1 29459
subst 29428 22590 29429 29455 29460
subst 29428 29429 28839 29450 29461
refl 29417
law 29463
subst 29427 22589 28839 29462 29464
subst 29420 29421 28959 29426 29465
* 28955 1
+ 29456 1958
= 29467 29468
* 29106 1
* 13552 1
+ 29471 59
= 29470 29472
all 29473
spec 80 17263 3959
spec 29474 353 29475
spec 29469 1 29476
subst 29416 29417 28959 29466 29477
refl 29413
law 29479
subst 29415 29408 28959 29478 29480
+ 1 29410
= 29411 29482
refl 29409
law 29484
subst 29483 55 1 11097 29485
subst 29412 29413 28960 29481 29486
* 28956 1
+ 55 29467
= 29488 29489
spec 5773 28952 5774
spec 29490 1 29491
subst 29407 29409 28960 29487 29492
= 28831 64
subst 29494 27430 28953 29164 28834
subst 29404 29405 28960 29493 29495
refl 29401
law 29497
subst 29403 27999 28960 29496 29498
+ 1 28831
= 28837 29500
= 28828 1
= 28828 9831
= 28827 1
= 28827 70
refl 28824
law 29506
subst 29505 27430 28953 29164 29507
subst 29504 28986 28850 29030 29508
refl 28825
law 29510
subst 29503 28824 28850 29509 29511
subst 29502 28877 28843 28909 29512
+ 28825 27999
refl 29514
law 29515
subst 29501 28825 28843 29513 29516
subst 28838 29401 29179 29499 29517
subst 28838 29179 28846 29400 29518
subst 28838 28846 28818 29178 29519
subst 28830 27999 17 28836 29520
subst 28823 28825 813 28826 29521
mp 28819 28820 29522
intro 29523
mp 28816 3959 29524
intro 29525
gen 29526
mp 28811 3959 29527
intro 29528
dne 29529
mp 28808 3959 29530
intro 29531
gen 29532
mp 770 28804 29533
intro 29534
dne 29535
mp 784 28798 29536
intro 29537
intro 29538
intro 29539
gen 29540
gen 29541
gen 29542
gen 29543
gen 29544
mp 794 28791 29545
intro 29546
* 941 380
+ 127 29548
= 29549 1
* 127 127
* 17 29551
* 1 29552
+ 17 2517
+ 5 29554
+ 29553 29555
+ 16515 29556
+ 12158 29557
+ 64 29558
* 5 380
+ 29560 127
* 29561 351
+ 29562 17
= 1 29563
= 29563 1
+ 29553 29554
+ 16515 29566
+ 12158 29567
+ 64 29568
+ 29569 5
* 5 2512
* 142 142
* 127 29572
* 5 29573
+ 127 11098
+ 29574 29575
+ 16517 29576
+ 29571 29577
+ 12147 29578
+ 29579 17
= 29580 1
+ 29568 5
+ 64 29582
+ 29578 17
+ 12147 29584
+ 12147 1
= 29585 29586
= 29584 1
+ 29567 5
+ 12158 29589
+ 29577 17
+ 29571 29591
+ 29571 1
= 29592 29593
= 29591 1
+ 29566 5
+ 16515 29596
+ 29576 17
+ 16517 29598
+ 16517 1
= 29599 29600
= 29598 1
+ 29554 5
+ 29553 29603
+ 29575 17
+ 29574 29605
+ 29574 1
= 29606 29607
= 29605 1
+ 5 2517
+ 17 29610
+ 127 25
+ 17 128
= 29612 29613
spec 10557 5 10558
spec 29614 2517 29615
+ 2517 5
+ 17 29617
+ 11098 17
+ 127 29619
= 29620 128
+ 11098 1
+ 1 11098
= 29622 29623
spec 15 2517 3959
spec 29624 5 29625
refl 29618
law 29627
subst 29621 29617 29610 29626 29628
+ 29575 1
+ 127 29622
= 29630 29631
spec 10607 2517 10608
spec 29632 5 29633
subst 29609 29618 29611 29629 29634
subst 29609 29611 29555 29616 29635
refl 29604
law 29637
subst 29608 29603 29555 29636 29638
+ 29576 1
+ 29574 29630
= 29640 29641
* 353 353
* 142 29643
* 17 29644
+ 29645 5
+ 29646 1
+ 29645 8
= 29647 29648
all 29649
spec 23 29553 3959
spec 29650 29554 29651
spec 29642 5 29652
subst 29602 29604 29556 29639 29653
refl 29597
law 29655
subst 29601 29596 29556 29654 29656
+ 29577 1
+ 16517 29640
= 29658 29659
* 17 17263
+ 29661 5
+ 29662 1
+ 29661 8
= 29663 29664
all 29665
spec 23 16515 3959
spec 29666 29566 29667
spec 29660 5 29668
subst 29595 29597 29557 29657 29669
refl 29590
law 29671
subst 29594 29589 29557 29670 29672
+ 29578 1
+ 29571 29658
= 29674 29675
* 17 1171
+ 29677 5
+ 29678 1
+ 29677 8
= 29679 29680
all 29681
spec 23 12158 3959
spec 29682 29567 29683
spec 29676 5 29684
subst 29588 29590 29558 29673 29685
refl 29583
law 29687
subst 29587 29582 29558 29686 29688
+ 29579 1
+ 12147 29674
= 29690 29691
+ 29617 1
+ 2517 8
= 29693 29694
all 29695
spec 23 64 3959
spec 29696 29568 29697
spec 29692 5 29698
subst 29581 29583 29559 29689 29699
= 29563 42
= 29562 1
+ 16515 17
+ 64 29703
* 29704 9809
+ 16517 127
+ 12147 29706
* 29707 9771
= 29708 1
+ 64 12158
+ 29710 29567
+ 12147 29571
+ 29712 1
+ 12147 29593
= 29713 29714
spec 29696 12158 29697
spec 29715 29567 29716
* 64 9809
* 29703 9809
+ 29718 29719
* 12147 9771
* 29706 9771
+ 29721 29722
= 29723 1
+ 29710 29719
+ 29712 29722
= 29726 29713
= 29722 1
+ 16515 29553
+ 29729 29554
+ 16517 29574
+ 29731 1
+ 16517 29607
= 29732 29733
spec 29666 29553 29667
spec 29734 29554 29735
* 16515 9809
* 17 9809
+ 29737 29738
* 16517 9771
* 127 9771
+ 29740 29741
= 29742 1
+ 29729 29738
+ 29731 29741
= 29745 29732
= 29741 1
+ 10421 2517
+ 10423 11098
= 29749 29623
refl 29748
law 29751
subst 29750 10421 17 10427 29752
spec 10433 127 10439
subst 29747 29748 29554 29753 29754
refl 29744
law 29756
subst 29746 29738 29554 29755 29757
+ 1 29741
= 29742 29759
= 29740 1
* 16515 51
* 16515 127
+ 29762 29763
* 16517 51
* 16517 142
+ 29765 29766
= 29767 1
+ 16515 29763
+ 16517 29766
= 29770 29600
= 29766 1
* 2517 127
* 1 29773
* 11098 142
* 5 29775
= 29776 59
spec 17508 127 17509
refl 29774
law 29779
subst 29777 29773 29552 29778 29780
* 16517 1
* 5 17506
= 29782 29783
spec 85 2517 12164
spec 29784 127 29785
subst 29772 29774 29553 29781 29786
refl 29769
law 29788
subst 29771 29763 29553 29787 29789
+ 1 29766
= 29767 29791
spec 53 16515 3959
refl 29764
law 29794
subst 29792 29762 16515 29793 29795
subst 29768 29769 29729 29790 29796
* 16517 246
+ 29765 29782
= 29798 29799
* 29661 8
* 29661 5
* 29661 1
+ 29802 29803
= 29801 29804
all 29805
spec 74 16515 3959
spec 29806 51 29807
spec 29800 127 29808
subst 29761 29764 29729 29797 29809
refl 29739
law 29811
subst 29760 29737 29729 29810 29812
subst 29743 29744 29730 29758 29813
* 29706 1
+ 29782 302
= 29815 29816
* 29662 1
+ 29803 59
= 29818 29819
all 29820
spec 80 16515 3959
spec 29821 17 29822
spec 29817 9809 29823
subst 29728 29739 29730 29814 29824
subst 29728 29730 29567 29736 29825
refl 29725
law 29827
subst 29727 29719 29567 29826 29828
+ 1 29722
= 29723 29830
= 29721 1
* 64 51
+ 29833 12007
* 12147 51
+ 29835 12148
= 29836 1
+ 64 12007
+ 12147 12148
= 29839 29586
refl 29838
law 29841
subst 29840 12007 12158 12166 29842
+ 1 12148
= 29836 29844
spec 53 64 3959
refl 29834
law 29847
subst 29845 29833 64 29846 29848
subst 29837 29838 29710 29843 29849
* 12147 246
+ 29835 12161
= 29851 29852
* 2517 8
* 2517 5
+ 29855 17474
= 29854 29856
all 29857
spec 74 64 3959
spec 29858 51 29859
spec 29853 127 29860
subst 29832 29834 29710 29850 29861
refl 29720
law 29863
subst 29831 29718 29710 29862 29864
subst 29724 29725 29711 29829 29865
* 29707 1
+ 12161 29815
= 29867 29868
* 29617 1
+ 17474 59
= 29870 29871
all 29872
spec 80 64 3959
spec 29873 29703 29874
spec 29869 9809 29875
subst 29709 29720 29711 29866 29876
subst 29709 29711 29569 29717 29877
* 29704 258
* 29707 351
= 29880 29867
refl 29879
law 29882
subst 29881 258 9809 26028 29883
* 1 351
= 29562 29885
= 29561 1
+ 64 16515
+ 29888 17
+ 12147 16517
+ 29890 1
+ 12147 29600
= 29891 29892
spec 29696 16515 29697
spec 29893 17 29894
= 29561 3450
= 29560 1
* 1 29610
* 5 25
+ 12147 59
= 29899 29900
spec 73 5 29048
spec 29901 2517 29902
= 29560 59
= 380 1
= 380 42
refl 750
law 29907
subst 29906 413 2517 12643 29908
subst 29905 29617 29610 29626 29909
refl 753
law 29911
subst 29904 750 29610 29910 29912
subst 29897 29898 29888 29903 29913
refl 754
law 29915
subst 29896 753 29888 29914 29916
subst 29887 29889 29704 29895 29917
refl 755
law 29919
subst 29886 754 29704 29918 29920
subst 29702 29879 29705 29884 29921
subst 29702 29705 29569 29878 29922
refl 756
law 29924
subst 29701 755 29569 29923 29925
subst 29565 29570 29559 29700 29926
subst 29564 756 29559 29927 29925
+ 29553 29610
+ 16515 29929
+ 12158 29930
+ 64 29931
+ 17 29932
+ 17 11098
+ 29574 29934
+ 16517 29935
+ 29571 29936
+ 12147 29937
+ 127 29938
= 29939 1
+ 17 29931
+ 64 29941
+ 127 29937
+ 12147 29943
= 29944 29586
= 29943 1
+ 17 29930
+ 12158 29947
+ 127 29936
+ 29571 29949
= 29950 29593
= 29949 1
+ 17 29929
+ 16515 29953
+ 127 29935
+ 16517 29955
= 29956 29600
= 29955 1
+ 29553 29611
+ 127 29934
+ 29574 29960
= 29961 29607
refl 29959
law 29963
subst 29962 29611 29555 29616 29964
+ 127 29607
+ 29574 128
= 29966 29967
spec 10557 29553 10558
spec 29968 29610 29969
subst 29958 29959 29556 29965 29970
refl 29954
law 29972
subst 29957 29953 29556 29971 29973
+ 127 29600
+ 16517 128
= 29975 29976
spec 10557 16515 10558
spec 29977 29929 29978
subst 29952 29954 29557 29974 29979
refl 29948
law 29981
subst 29951 29947 29557 29980 29982
+ 127 29593
+ 29571 128
= 29984 29985
spec 10557 12158 10558
spec 29986 29930 29987
subst 29946 29948 29558 29983 29988
refl 29942
law 29990
subst 29945 29941 29558 29989 29991
+ 127 29586
+ 12147 128
= 29993 29994
spec 10557 64 10558
spec 29995 29931 29996
subst 29940 29942 29559 29992 29997
= 29549 128
= 29548 1
+ 1 1564
+ 51 30001
* 30002 29610
+ 5 12151
+ 51 30004
* 30005 29934
= 30006 1
+ 12158 29729
+ 64 30008
+ 29610 30009
+ 29571 29731
+ 12147 30011
+ 29934 30012
= 30013 1
+ 29553 2517
+ 16515 30015
+ 12158 30016
+ 64 30017
+ 5 30018
+ 29574 11098
+ 16517 30020
+ 29571 30021
+ 12147 30022
+ 17 30023
= 30024 1
+ 5 30017
+ 64 30026
+ 17 30022
+ 12147 30028
= 30029 29586
= 30028 1
+ 5 30016
+ 12158 30032
+ 17 30021
+ 29571 30034
= 30035 29593
= 30034 1
+ 5 30015
+ 16515 30038
+ 17 30020
+ 16517 30040
= 30041 29600
+ 17 29607
+ 29574 25
= 30043 30044
spec 8334 29553 8335
spec 30045 2517 30046
refl 30039
law 30048
subst 30042 30038 29929 30047 30049
+ 17 29600
+ 16517 25
= 30051 30052
spec 8334 16515 8335
spec 30053 30015 30054
subst 30037 30039 29930 30050 30055
refl 30033
law 30057
subst 30036 30032 29930 30056 30058
+ 17 29593
+ 29571 25
= 30060 30061
spec 8334 12158 8335
spec 30062 30016 30063
subst 30031 30033 29931 30059 30064
refl 30027
law 30066
subst 30030 30026 29931 30065 30067
+ 17 29586
+ 12147 25
= 30069 30070
spec 8334 64 8335
spec 30071 30017 30072
subst 30025 30027 29932 30068 30073
+ 2517 30009
+ 5 30075
+ 11098 30012
+ 17 30077
= 30078 25
= 30077 1
+ 2517 30008
+ 64 30081
+ 11098 30011
+ 12147 30083
= 30084 29586
= 30083 1
+ 2517 29729
+ 12158 30087
+ 11098 29731
+ 29571 30089
= 30090 29593
= 30089 1
+ 2517 29553
+ 16515 30093
+ 11098 29574
+ 16517 30095
= 30096 29600
spec 29624 29553 29625
refl 30094
law 30099
subst 30097 30093 30015 30098 30100
+ 11098 29600
+ 16517 29622
= 30102 30103
+ 17263 8
+ 17263 1
+ 5 30106
= 30105 30107
all 30108
spec 34 2517 3959
spec 30109 16515 30110
spec 30104 29553 30111
subst 30092 30094 30016 30101 30112
refl 30088
law 30114
subst 30091 30087 30016 30113 30115
+ 11098 29593
+ 29571 29622
= 30117 30118
spec 30109 12158 30110
spec 30119 29729 30120
subst 30086 30088 30017 30116 30121
refl 30082
law 30123
subst 30085 30081 30017 30122 30124
+ 11098 29586
+ 12147 29622
= 30126 30127
spec 30109 64 30110
spec 30128 30008 30129
subst 30080 30082 30018 30125 30130
refl 30076
law 30132
subst 30079 30075 30018 30131 30133
+ 29934 1
+ 17 29622
= 30135 30136
spec 8407 2517 8408
spec 30137 30009 30138
subst 30014 30076 30019 30134 30139
subst 30014 30019 29932 30074 30140
* 51 29610
* 30001 29610
+ 30142 30143
* 51 29934
* 30004 29934
+ 30145 30146
= 30147 1
+ 29610 30143
+ 29934 30146
= 30150 30135
= 30146 1
+ 12158 29553
+ 29888 30153
+ 29571 29574
+ 29890 30155
= 30156 1
+ 16515 30153
+ 64 30158
+ 16517 30155
+ 12147 30160
= 30161 29586
+ 16517 29593
+ 29571 29600
= 30163 30164
+ 29661 1
+ 5 30166
= 29664 30167
all 30168
spec 34 16515 3959
spec 30169 12158 30170
spec 30165 29553 30171
refl 30159
law 30173
subst 30162 30158 30008 30172 30174
spec 29893 30153 29894
subst 30157 30159 30009 30175 30176
* 1564 29610
+ 29898 30178
* 5 29934
* 12151 29934
+ 30180 30181
= 30182 1
+ 29888 30178
+ 29890 30181
= 30185 29891
= 30181 1
* 1564 5
* 1564 2517
+ 30188 30189
* 12151 17
* 12151 11098
+ 30191 30192
= 30193 1
+ 12158 30189
+ 29571 30192
= 30196 29593
= 30192 1
* 127 2517
* 1 30199
* 142 11098
* 5 30201
= 30202 59
= 30201 1
* 413 127
* 379 142
= 30206 3314
refl 30205
law 30208
subst 30207 413 2517 12643 30209
= 1 30206
* 142 302
= 17455 30212
spec 16565 17 16566
spec 30213 127 30214
subst 30211 30205 30199 30215 30209
subst 30204 30205 29773 30210 30216
subst 30204 29773 29552 29778 30217
refl 30200
law 30219
subst 30203 30199 29552 30218 30220
spec 16548 2517 16549
subst 30198 30200 29553 30221 30222
refl 30195
law 30224
subst 30197 30189 29553 30223 30225
+ 1 30192
= 30193 30227
= 30191 1
* 5 161
= 30230 59
refl 15560
law 30232
subst 30231 163 12157 22571 30233
spec 16548 5 16549
subst 30229 15560 12158 30234 30235
refl 30190
law 30237
subst 30228 30188 12158 30236 30238
subst 30194 30195 30153 30226 30239
* 12151 25
+ 30191 16546
= 30241 30242
* 2507 8
* 2507 5
* 2507 1
+ 30245 30246
= 30244 30247
all 30248
spec 74 1564 3959
spec 30249 5 30250
spec 30243 2517 30251
subst 30187 30190 30153 30240 30252
refl 30184
law 30254
subst 30186 30178 30153 30253 30255
+ 1 30181
= 30182 30257
refl 30179
law 30259
subst 30258 29898 29888 29903 30260
subst 30183 30184 30154 30256 30261
* 30004 1
+ 59 16546
= 30263 30264
spec 79 1564 29074
spec 30265 29610 30266
subst 30152 30179 30154 30262 30267
subst 30152 30154 30009 30177 30268
refl 30149
law 30270
subst 30151 30143 30009 30269 30271
+ 1 30146
= 30147 30273
= 30145 1
* 51 2517
+ 520 30276
* 51 11098
+ 5496 30278
= 30279 1
+ 5 30276
+ 17 30278
= 30282 25
spec 56 2517 3959
refl 30281
law 30285
subst 30283 30276 2517 30284 30286
+ 1 30278
= 30279 30288
refl 30277
law 30290
subst 30289 520 5 5553 30291
subst 30280 30281 29610 30287 30292
* 51 25
+ 5496 55
= 30294 30295
spec 10474 5 10475
spec 30296 2517 30297
subst 30275 30277 29610 30293 30298
refl 30144
law 30300
subst 30274 30142 29610 30299 30301
subst 30148 30149 30010 30272 30302
* 30005 1
+ 55 30263
= 30304 30305
spec 5773 30001 5774
spec 30306 29610 30307
subst 30007 30144 30010 30303 30308
subst 30007 30010 29932 30141 30309
* 30002 750
* 30005 380
= 30312 30304
refl 30311
law 30314
subst 30313 750 29610 29910 30315
* 1 380
= 29548 30317
= 941 1
+ 30001 51
+ 30004 51
= 30321 1
+ 51 1564
+ 1 30323
spec 8319 1564 8321
+ 1564 51
+ 1 30326
+ 12151 51
+ 5 30328
= 30329 8
+ 12151 1
+ 1 12151
= 30331 30332
spec 15 1564 3959
spec 30333 51 30334
refl 30327
law 30336
subst 30330 30326 30323 30335 30337
+ 30004 1
+ 5 30331
= 30339 30340
spec 22 1564 8343
spec 30341 51 30342
subst 30322 30327 30324 30338 30343
subst 30322 30324 30002 30325 30344
s 30001
= 1 30321
+ 30001 0
s 30348
+ 30004 0
s 30350
= 30351 208
add0 30001
law 30353
refl 30349
law 30355
subst 30352 30348 30001 30354 30356
addS 30001 0
law 30358
subst 30322 30349 30346 30357 30359
refl 30320
law 30361
subst 30347 30320 30346 30360 30362
= 941 208
= 359 1
* 9771 5
= 30366 1
+ 520 389
= 30368 1
+ 1 302
+ 5 389
= 30371 8
refl 30370
law 30373
subst 30372 302 1564 16554 30374
+ 1 389
= 30368 30376
refl 10484
law 30378
subst 30377 55 1 11097 30379
subst 30369 30370 30001 30375 30380
spec 26010 1 26011
subst 30367 10484 30001 30381 30382
= 359 64
refl 263
law 30385
subst 30384 258 9809 26028 30386
subst 30365 10483 30001 30383 30387
refl 749
law 30389
subst 30364 263 30001 30388 30390
subst 30319 30346 30320 30363 30391
subst 30319 30320 30002 30345 30392
refl 751
law 30394
subst 30318 749 30002 30393 30395
subst 30000 30311 30003 30316 30396
subst 30000 30003 29932 30310 30397
refl 752
law 30399
subst 29999 751 29932 30398 30400
subst 29550 29933 29559 29998 30401
subst 29550 29559 756 29928 30402
gen 30403
gen 30404
gen 30405
gen 30406
mp 761 29547 30407
intro 30408
imp 280 28399
all 30410
imp 30411 89
all 30412
imp 30413 89
imp 219 30414
all 30415
spec 30415 1 3959
mp 107 30417 24533
intro 30418
imp 262 28399
all 30420
imp 30421 89
all 30422
imp 30423 89
imp 330 30424
imp 30415 30425
all 30426
imp 4629 739
all 30428
imp 30429 89
all 30430
imp 30431 89
imp 112 30432
ind 30415
* 6 127
s 30435
* 30436 1
* 540 0
s 30438
= 30437 30439
imp 30440 89
all 30441
imp 30442 89
imp 4629 30443
all 30444
spec 30430 0 3959
mp 30445 30446 4657
intro 30447
intro 30448
mp 30433 30434 30449
spec 27958 5 27959
mp 117 30451 27961
mp 330 30452 3959
mp 219 3959 30453
* 27457 17
s 30455
= 28409 30456
imp 30457 89
all 30458
imp 30459 89
imp 17650 30460
all 30461
imp 30462 89
all 30463
imp 30464 89
* 693 5
= 30466 28590
imp 30467 89
all 30468
imp 30469 89
imp 30470 89
all 30471
* 815 5
= 30473 28601
imp 30474 89
all 30475
imp 30476 89
imp 30477 89
all 30478
imp 30479 89
imp 412 30480
imp 28542 30481
imp 27455 30482
imp 8957 30483
imp 27067 2879
imp 250 30485
all 30486
* 960 5
s 28626
= 30488 30489
imp 30490 89
all 30491
imp 30492 89
imp 30493 89
all 30494
imp 30495 89
imp 330 30496
imp 17637 30497
imp 30487 30498
imp 4011 30499
all 30500
imp 681 2599
imp 250 30502
all 30503
* 993 5
* 26790 1
s 30506
= 30505 30507
imp 30508 89
all 30509
imp 30510 89
imp 30511 89
all 30512
imp 30513 89
imp 330 30514
imp 495 30515
imp 30504 30516
imp 4020 30517
all 30518
all 30519
spec 709 127 3959
spec 30520 17 30521
spec 30501 17 30522
spec 30484 5 30523
mp 677 30524 3959
mp 688 30525 3959
spec 107 17 3959
mp 17536 30526 30527
mp 1015 30528 3959
= 7 354
imp 30530 89
all 30531
imp 30532 89
* 28731 17
s 30534
= 28759 30535
imp 30536 89
all 30537
imp 30538 89
imp 30533 30539
all 30540
imp 30541 89
all 30542
imp 30543 89
= 7 1048
imp 30545 89
all 30546
imp 30547 89
* 27711 1
* 27742 17
s 30550
= 30549 30551
imp 30552 89
all 30553
imp 30554 89
imp 30548 30555
all 30556
imp 30557 89
all 30558
imp 30559 89
* 142 30535
+ 30561 17
* 28731 30562
s 30563
= 28759 30564
imp 30565 89
all 30566
imp 30567 89
imp 30533 30568
all 30569
* 17 28590
+ 30571 1
spec 30558 30572 3959
* 993 1
= 30574 5
imp 30575 89
all 30576
imp 30577 89
s 28831
* 28458 30579
* 127 30579
+ 30581 5
* 27457 30582
s 30583
= 1 30564
* 28731 1
s 30586
* 142 30587
+ 30588 1
* 28731 30589
s 30590
* 28733 30587
= 30591 30592
* 27742 1
s 30594
* 5 30595
+ 30596 1
* 27742 30597
s 30598
* 27742 5
s 30600
* 30601 30595
= 30599 30602
all 30603
spec 720 27457 3959
spec 30604 127 30605
spec 30593 5 30606
refl 30584
law 30608
subst 30585 30584 30580 30607 30609
imp 2193 89
* 28733 30535
= 28759 30612
imp 30613 89
all 30614
imp 30615 89
* 27742 353
s 30617
= 30574 30618
imp 30619 89
all 30620
imp 30621 89
* 30618 5
= 30574 30623
imp 30624 89
all 30625
imp 30626 89
imp 30622 30627
= 28683 17
imp 30629 89
all 30630
imp 30631 89
= 28683 69
imp 30633 89
all 30634
imp 30635 89
imp 30632 30636
all 30637
* 208 813
s 30639
spec 607 30640 3959
spec 30638 28458 30641
spec 30628 30579 30642
= 30549 30618
imp 30644 89
all 30645
imp 30646 89
imp 6274 30647
spec 30648 1 3959
spec 225 1 3959
spec 224 142 30650
spec 505 142 17651
mp 30533 30652 3959
mp 21231 30651 30653
mp 30611 30654 3959
mp 388 30649 30655
mp 28763 30643 30656
mp 30616 3959 30657
intro 30658
* 27742 127
s 30660
* 30618 30661
= 30549 30662
imp 30663 89
all 30664
imp 30665 89
subst 3661 1 142 3959 5894
* 1048 965
s 30668
* 30669 1
= 30670 5
imp 30671 89
all 30672
imp 30673 89
* 30579 28458
= 1 30612
* 28733 1
* 1 28733
= 30677 30678
spec 66 28458 3959
spec 30679 30579 30680
refl 30580
law 30682
subst 30676 30580 30675 30681 30683
* 26760 1
= 30685 30535
imp 30686 89
all 30687
imp 30688 89
= 30670 30661
imp 30690 89
all 30691
imp 30692 89
* 30661 5
= 30670 30694
imp 30695 89
all 30696
imp 30697 89
imp 30693 30698
* 1759 998
s 30700
* 30701 1
= 30702 17
imp 30703 89
all 30704
imp 30705 89
= 30702 69
imp 30707 89
all 30708
imp 30709 89
imp 30706 30710
all 30711
spec 607 26731 3959
spec 30712 30579 30713
spec 30699 28458 30714
* 26731 17
= 30716 30579
spec 30687 17 3959
mp 30717 30718 3959
intro 30719
mp 30689 30715 30720
subst 30674 30675 30580 30684 30721
subst 30666 142 1 30667 30722
mp 30616 3959 30723
intro 30724
mp 30611 30659 30725
intro 30726
dne 30727
subst 30578 30580 30584 30610 30728
intro 30729
gen 30730
mp 30570 30573 30731
intro 30732
mp 30560 3959 30733
intro 30734
gen 30735
mp 30469 3959 30736
intro 30737
dne 30738
mp 30544 3959 30739
intro 30740
gen 30741
mp 30472 30529 30742
intro 30743
dne 30744
mp 30465 3959 30745
intro 30746
gen 30747
mp 30413 30454 30748
intro 30749
dne 30750
intro 30751
intro 30752
gen 30753
mp 30427 30450 30754
mp 30416 30419 30755
intro 30756
intro 30757
gen 30758
gen 30759
mp 748 30409 30760
intro 30761
* 17 25814
+ 30763 5
* 127 30764
s 30765
= 30766 1
* 17 17
* 5 30768
* 1 30769
+ 1828 12147
+ 30770 30771
+ 51 30772
s 413
* 30774 25814
= 1 30775
= 30775 1
+ 51 12147
+ 51 1828
* 30778 30779
+ 51 2517
* 30781 25848
= 30782 1
+ 30770 12147
+ 30779 30784
* 5 29552
+ 30786 2517
+ 25848 30787
= 30788 1
+ 1828 30784
+ 51 30790
+ 12157 30787
+ 51 30792
= 30793 246
+ 30786 1
+ 12157 30795
+ 12157 1
+ 30786 30797
= 30796 30798
+ 2512 8
+ 5 25852
= 30800 30801
all 30802
spec 34 1828 3959
spec 30803 30770 30804
spec 30799 12147 30805
refl 30791
law 30807
subst 30794 30790 30772 30806 30808
+ 25848 1
+ 51 30797
= 30810 30811
spec 10405 1828 10406
spec 30812 30784 30813
subst 30789 30791 30773 30809 30814
* 51 30779
* 12147 30779
+ 30816 30817
* 51 25848
* 2517 25848
+ 30819 30820
= 30821 1
+ 30779 30817
+ 25848 30820
= 30824 30810
= 30820 1
+ 12147 30770
+ 1 2517
= 3870 30828
spec 15 12147 3959
spec 30829 30770 30830
* 12147 1828
+ 29835 30832
* 2517 51
* 2517 12157
+ 30834 30835
= 30836 1
+ 12147 30832
+ 2517 30835
= 30839 3870
= 30835 1
* 1 30768
* 5 30842
* 5 29551
* 17 30844
= 30845 1
* 64 30768
spec 12163 30768 12165
* 59 30768
* 69 29551
* 1 29551
= 30850 30851
refl 30849
law 30853
subst 30852 59 64 12172 30854
= 1 30850
spec 84 30768 12182
subst 30856 30849 30843 30857 30854
subst 30846 30849 30847 30855 30858
subst 30846 30847 30770 30848 30859
* 17 1828
* 5 30861
* 127 12157
* 17 30863
= 30864 70
= 30863 1
* 1828 17
spec 17483 17 17484
* 70 17
* 163 127
= 30870 1564
refl 30869
law 30872
subst 30871 70 1828 17121 30873
= 1 30870
spec 12179 17 17495
subst 30875 30869 30861 30876 30873
subst 30866 30869 30867 30874 30877
subst 30866 30867 30842 30868 30878
refl 30862
law 30880
subst 30865 30861 30842 30879 30881
spec 18731 1828 18732
subst 30841 30862 30843 30882 30883
subst 30841 30843 30770 30860 30884
refl 30838
law 30886
subst 30840 30832 30770 30885 30887
+ 1 30835
= 30836 30889
spec 53 12147 3959
refl 30833
law 30892
subst 30890 29835 12147 30891 30893
subst 30837 30838 30827 30888 30894
* 2517 246
+ 30834 17474
= 30896 30897
* 11098 8
+ 17475 17506
= 30899 30900
all 30901
spec 74 12147 3959
spec 30902 51 30903
spec 30898 1828 30904
subst 30826 30833 30827 30895 30905
subst 30826 30827 30784 30831 30906
refl 30823
law 30908
subst 30825 30817 30784 30907 30909
+ 1 30820
= 30821 30911
= 30819 1
* 51 1828
+ 10448 30914
* 51 12157
+ 10448 30916
= 30917 1
+ 51 30914
+ 51 30916
= 30920 246
spec 56 1828 3959
refl 30919
law 30923
subst 30921 30914 1828 30922 30924
+ 1 30916
= 30917 30926
refl 30915
law 30928
subst 30927 10448 51 10463 30929
subst 30918 30919 30779 30925 30930
spec 10470 1828 10476
subst 30913 30915 30779 30931 30932
refl 30818
law 30934
subst 30912 30816 30779 30933 30935
subst 30822 30823 30785 30910 30936
* 30781 1
+ 55 17474
= 30938 30939
spec 5773 12147 5774
spec 30940 30779 30941
subst 30783 30818 30785 30937 30942
subst 30783 30785 30773 30815 30943
* 30778 711
* 30781 25814
= 30946 30938
= 25814 1
+ 1828 51
+ 1 12157
= 30797 30950
spec 15 1828 3959
spec 30951 51 30952
s 1828
= 1 25851
= 25851 1
+ 1828 0
s 30957
= 25868 208
add0 1828
law 30960
refl 30958
law 30962
subst 30959 30957 1828 30961 30963
addS 1828 0
law 30965
subst 30956 30958 30954 30964 30966
refl 30949
law 30968
subst 30955 30949 30954 30967 30969
= 25814 208
refl 711
law 30972
subst 30971 70 1828 17121 30973
subst 30948 30954 30949 30970 30974
subst 30948 30949 30779 30953 30975
refl 30945
law 30977
subst 30947 711 30779 30976 30978
* 1 25814
= 30775 30980
= 30774 1
+ 12147 51
spec 30829 51 30830
s 12147
+ 2517 51
= 1 30986
= 30986 1
+ 12147 0
s 30989
s 12647
= 30991 208
add0 12147
law 30993
refl 30990
law 30995
subst 30992 30989 12147 30994 30996
addS 12147 0
law 30998
subst 30988 30990 30985 30997 30999
refl 30983
law 31001
subst 30987 30983 30985 31000 31002
= 30774 208
refl 716
law 31005
subst 31004 69 12147 17011 31006
subst 30982 30985 30983 31003 31007
subst 30982 30983 30778 30984 31008
refl 717
law 31010
subst 30981 716 30778 31009 31011
subst 30777 30945 30780 30979 31012
subst 30777 30780 30773 30944 31013
subst 30776 717 30773 31014 31011
+ 30772 51
+ 12157 2517
+ 30786 31017
+ 31018 51
= 31019 1
+ 51 30771
+ 30770 31021
+ 30786 246
+ 51 30795
= 31023 31024
* 17 29573
+ 31026 8
+ 31026 1
+ 5 31028
= 31027 31029
all 31030
spec 34 30770 3959
spec 31031 51 31032
spec 31025 30771 31033
+ 30771 51
+ 30770 31035
+ 31017 51
+ 30786 31037
= 31038 30795
= 31037 1
+ 1828 30778
+ 12157 246
= 31042 30811
spec 30803 51 30804
spec 31043 12147 31044
+ 1828 30983
+ 12157 30986
= 31047 30797
refl 31046
law 31049
subst 31048 30983 30778 30984 31050
+ 31017 1
+ 12157 3870
= 31052 31053
+ 2512 5
+ 31055 1
= 31056 30800
all 31057
spec 23 1828 3959
spec 31058 12147 31059
spec 31054 51 31060
subst 31040 31046 31041 31051 31061
subst 31040 31041 31021 31045 31062
refl 31036
law 31064
subst 31039 31035 31021 31063 31065
+ 31018 1
+ 30786 31052
= 31067 31068
+ 31026 5
+ 31070 1
= 31071 31027
all 31072
spec 23 30770 3959
spec 31073 30771 31074
spec 31069 51 31075
subst 31020 31036 31022 31066 31076
subst 31020 31022 30773 31034 31077
s 30772
= 1 31019
+ 30772 0
s 31081
+ 31018 0
s 31083
= 31084 208
add0 30772
law 31086
refl 31082
law 31088
subst 31085 31081 30772 31087 31089
addS 30772 0
law 31091
subst 31020 31082 31079 31090 31092
refl 31016
law 31094
subst 31080 31016 31079 31093 31095
= 30766 208
= 30765 1
* 1 12147
+ 31099 5
+ 1 31100
* 17 31101
+ 16512 17
+ 5 31103
* 127 31104
= 31105 1
* 17 31100
+ 70 31107
* 127 31103
+ 163 31109
= 31110 1
+ 1828 31107
+ 12157 31109
= 31113 30797
= 31109 1
* 17 31099
+ 31116 69
* 127 16512
+ 31118 413
= 31119 1
+ 30770 69
+ 30786 413
= 31122 30795
refl 31121
law 31124
subst 31123 69 12147 17011 31125
+ 1 413
= 31119 31127
= 31118 1
* 17 12147
* 1 31130
* 5 30199
= 31132 59
= 30199 1
* 12147 17
spec 18731 17 18732
* 69 17
= 30205 1564
refl 31137
law 31139
subst 31138 69 12147 17011 31140
= 1 30205
spec 18741 17 18742
subst 31142 31137 31130 31143 31140
subst 31134 31137 31135 31141 31144
subst 31134 31135 30769 31136 31145
refl 31131
law 31147
subst 31133 31130 30769 31146 31148
* 1828 12147
spec 17483 12147 17484
* 70 12147
* 163 2517
= 31153 16515
refl 31152
law 31155
subst 31154 70 1828 17121 31156
= 1 31153
spec 12179 12147 17495
subst 31158 31152 31116 31159 31156
subst 31129 31152 31150 31157 31160
subst 31129 31150 31131 31151 31161
subst 31129 31131 30770 31149 31162
refl 31117
law 31164
subst 31128 31116 30770 31163 31165
subst 31120 31121 30784 31126 31166
+ 16512 1
* 127 31168
+ 31118 302
= 31169 31170
spec 10437 31099 10438
spec 31171 5 31172
subst 31115 31117 30784 31167 31173
refl 31112
law 31175
subst 31114 31107 30784 31174 31176
+ 1 31109
= 31110 31178
refl 31108
law 31180
subst 31179 70 1828 17121 31181
subst 31111 31112 30790 31177 31182
spec 10437 1 10438
spec 29011 31100 31184
subst 31106 31108 30790 31183 31185
subst 31106 30790 30772 30806 31186
= 30765 302
= 30764 1
+ 31100 1
+ 31103 5
= 31191 1
+ 31099 13
+ 16512 8
+ 5 31168
= 31194 31195
* 17 11098
+ 31197 8
+ 31197 1
+ 5 31199
= 31198 31200
all 31201
spec 34 31099 3959
spec 31202 1 31203
spec 31196 5 31204
+ 31099 8
+ 16512 18
= 31207 31168
refl 31206
law 31209
subst 31208 8 13 8380 31210
+ 31103 1
+ 16512 25
= 31212 31213
+ 31197 5
+ 31215 1
= 31216 31198
all 31217
spec 23 31099 3959
spec 31218 5 31219
spec 31214 1 31220
subst 31192 31206 31193 31211 31221
subst 31192 31193 31101 31205 31222
= 30764 13
= 30763 1
* 5 30779
* 17 25848
= 31227 1
+ 5 31099
spec 5530 31099 5531
* 5 1828
+ 28996 31231
* 17 12157
+ 10421 31233
= 31234 1
+ 5 31231
+ 17 31233
= 31237 25
= 31233 1
* 64 17
spec 12163 17 12165
* 59 17
* 69 127
= 31243 1564
refl 31242
law 31245
subst 31244 59 64 12172 31246
= 1 31243
spec 84 17 12182
subst 31248 31242 31231 31249 31246
subst 31239 31242 31240 31247 31250
subst 31239 31240 31099 31241 31251
refl 31236
law 31253
subst 31238 31231 31099 31252 31254
+ 1 31233
= 31234 31256
refl 31232
law 31258
subst 31257 28996 5 23048 31259
subst 31235 31236 31229 31255 31260
spec 29027 1828 29028
subst 31228 31232 31229 31261 31262
subst 31228 31229 31100 31230 31263
= 30763 70
refl 712
law 31266
subst 31265 711 30779 30976 31267
subst 31225 31226 31100 31264 31268
refl 713
law 31270
subst 31224 712 31100 31269 31271
subst 31189 31190 31101 31223 31272
refl 714
law 31274
subst 31188 713 31101 31273 31275
subst 31098 31102 30772 31187 31276
refl 715
law 31278
subst 31097 714 30772 31277 31279
subst 30767 31079 31016 31096 31280
subst 30767 31016 30773 31078 31281
subst 30767 30773 717 31015 31282
gen 31283
gen 31284
gen 31285
mp 721 30762 31286
intro 31287
* 25237 5
* 26731 1
s 31290
= 31289 31291
imp 31292 89
all 31293
imp 31294 89
imp 31295 89
all 31296
imp 31297 89
= 58 353
imp 31299 89
all 31300
spec 27454 208 3959
spec 256 1 3959
mp 256 31302 31303
= 128 142
imp 31305 89
all 31306
imp 31307 89
spec 13746 127 13747
+ 208 5
= 31310 17
spec 278 5 3959
+ 6 17
= 31313 1
+ 51 13
+ 183 5
= 1 31316
= 31316 1
+ 4006 5
= 31319 1
+ 51 18
= 31321 246
refl 8318
law 31323
subst 31322 8 13 8380 31324
+ 4006 1
= 31326 8329
spec 10405 5 10406
spec 31327 1 31328
subst 31320 8318 31315 31325 31329
= 31316 13
refl 7
law 31332
subst 31331 6 3998 5560 31333
subst 31318 10403 31315 31330 31334
subst 31317 7 31315 31335 31333
+ 246 5
spec 10405 1 10406
spec 10404 5 31338
= 31313 42
refl 31310
law 31341
subst 31340 208 246 24476 31342
subst 31314 31337 31315 31339 31343
subst 31314 31315 7 31336 31344
subst 31314 7 17 3959 31345
mp 31311 31312 31346
intro 31347
mp 280 31309 31348
mp 31308 31349 3959
mp 412 31304 31350
* 27595 5
s 30685
= 31352 31353
imp 31354 89
all 31355
imp 31356 89
imp 31357 89
all 31358
imp 31359 89
* 25237 1
* 25236 25236
* 25236 31362
s 31363
= 31361 31364
imp 31365 89
all 31366
= 246 25236
imp 31368 89
all 31369
imp 31370 89
spec 665 689 3959
spec 14888 353 14889
mp 14878 31373 14891
mp 4011 31374 3959
mp 31371 31372 31375
* 354 965
s 31377
* 31378 5
s 30670
= 31379 31380
imp 31381 89
all 31382
imp 31383 89
imp 31384 89
all 31385
imp 31386 89
* 351 27594
* 25777 31388
+ 31389 5
* 27595 31390
= 31391 31353
imp 31392 89
all 31393
imp 31394 89
* 258 25236
* 20517 31396
+ 31397 1
spec 31385 31398 3959
* 25237 31398
* 26731 31397
s 31401
= 31400 31402
spec 31393 31397 3959
= 31391 1
* 25237 31397
+ 31406 31361
* 27595 31389
+ 31408 31352
= 31409 1
+ 31406 31364
* 27594 27594
* 27594 31412
s 31413
+ 31408 31414
= 31415 1
* 814 31397
s 31417
+ 31406 31418
* 10347 31389
s 31420
+ 31408 31421
= 31422 1
+ 25237 814
* 31424 31397
s 31425
+ 27595 10347
* 31427 31389
s 31428
* 1 31389
s 31430
= 31429 31431
= 1 26760
= 26760 1
+ 258 183
* 31435 813
s 31436
+ 351 258
* 31438 820
s 31439
= 31440 1
+ 25236 814
s 31442
= 1 31427
+ 27595 1
+ 27594 1
s 31446
= 31445 31447
spec 11 25236 3959
spec 31448 814 31449
refl 31424
law 31451
subst 31444 31424 31443 31450 31452
= 31440 208
* 31438 1
+ 362 263
= 31455 31456
+ 354 5
* 31458 1
+ 20245 59
= 31459 31460
all 31461
spec 80 258 3959
spec 31462 183 31463
spec 31457 813 31464
refl 31437
law 31466
subst 31454 31436 31442 31465 31467
subst 31441 31443 31424 31453 31468
s 10342
= 26760 31470
+ 258 17
s 31472
= 1 31438
addS 258 17
law 31475
refl 31435
law 31477
subst 31474 31435 31473 31476 31478
= 354 208
+ 351 127
= 1 31481
refl 31472
law 31483
subst 31482 31472 142 3959 31484
refl 351
law 31486
subst 31480 142 31472 31485 31487
subst 13645 31473 31435 31479 31488
refl 26731
law 31490
subst 31471 351 31435 31489 31491
subst 31434 31437 31424 31469 31492
subst 31433 26731 31424 31493 31491
refl 31426
law 31495
subst 31432 31424 26731 31494 31496
+ 31406 31417
s 31498
+ 31408 31420
s 31500
= 31501 208
= 1 31428
* 31427 1
* 27595 1
* 10347 1
+ 31505 31506
= 31504 31507
+ 31378 5
* 31509 1
* 31378 1
+ 31511 59
= 31510 31512
all 31513
spec 80 25237 3959
spec 31514 814 31515
spec 31508 31397 31516
refl 31425
law 31518
subst 31503 31425 31498 31517 31519
refl 31499
law 31521
subst 31502 31498 31425 31520 31522
addS 31406 31417
law 31524
subst 31423 31499 31426 31523 31525
subst 31423 31426 31402 31497 31526
+ 31408 208
= 31415 31528
= 1 31420
= 31420 1
* 183 20517
* 813 31396
* 31532 31533
* 820 31388
* 1 31535
= 31536 31413
* 258 25777
= 1 31538
= 31538 1
* 258 554
* 351 26413
= 31542 362
refl 31541
law 31544
subst 31543 554 813 3959 31545
+ 16512 12157
+ 12147 31547
+ 5 31548
= 1 31542
= 31542 1
+ 5 12147
* 9809 31552
* 9771 29554
= 31554 1
+ 31552 31547
+ 29554 1
+ 17 3870
= 31557 31558
spec 8407 12147 8408
spec 31559 31547 31560
* 51 31552
* 127 31552
+ 31562 31563
* 51 29554
* 142 29554
+ 31565 31566
= 31567 1
+ 31552 31563
+ 29554 31566
= 31570 31557
= 31566 1
+ 12157 16512
spec 25854 16512 25855
* 127 12147
+ 163 31575
* 142 2517
+ 161 31577
= 31578 1
+ 12157 31575
+ 2512 31577
= 31581 25852
= 31577 1
* 5 413
* 17 379
= 31585 70
refl 31584
law 31587
subst 31586 413 2517 12643 31588
* 12157 17
spec 16578 17 16579
* 163 17
* 161 127
= 31593 1564
refl 31592
law 31595
subst 31594 163 12157 22571 31596
= 1 31593
spec 22577 17 22578
subst 31598 31592 31575 31599 31596
subst 31583 31592 31590 31597 31600
subst 31583 31590 31584 31591 31601
subst 31583 31584 16512 31589 31602
refl 31580
law 31604
subst 31582 31575 16512 31603 31605
+ 1 31577
= 31578 31607
refl 31576
law 31609
subst 31608 163 12157 22571 31610
subst 31579 31580 31573 31606 31611
* 142 25
+ 161 1269
= 31613 31614
* 353 8
+ 2339 1746
= 31616 31617
all 31618
spec 74 127 3959
spec 31619 5 31620
spec 31615 12147 31621
subst 31572 31576 31573 31612 31622
subst 31572 31573 31547 31574 31623
refl 31569
law 31625
subst 31571 31563 31547 31624 31626
+ 1 31566
= 31567 31628
= 31565 1
* 51 12147
+ 520 31631
+ 5496 30276
= 31633 1
+ 5 31631
+ 17 30276
= 31636 25
spec 56 12147 3959
refl 31635
law 31639
subst 31637 31631 12147 31638 31640
+ 1 30276
= 31633 31642
refl 31632
law 31644
subst 31643 520 5 5553 31645
subst 31634 31635 31552 31641 31646
spec 30296 12147 30297
subst 31630 31632 31552 31647 31648
refl 31564
law 31650
subst 31629 31562 31552 31649 31651
subst 31568 31569 31556 31627 31652
spec 26010 31552 26011
subst 31555 31564 31556 31653 31654
subst 31555 31556 31549 31561 31655
* 9809 554
* 9771 26413
= 31658 26008
= 26413 1
* 4006 5
* 9809 17
= 31662 1
+ 520 69
+ 5496 413
= 31665 1
+ 5 69
+ 17 413
= 31668 25
refl 31667
law 31670
subst 31669 69 12147 17011 31671
= 31665 31127
refl 31664
law 31674
subst 31673 520 5 5553 31675
subst 31666 31667 31552 31672 31676
spec 10485 5 10486
subst 31663 31664 31552 31677 31678
= 26413 1828
refl 554
law 31681
subst 31680 183 4006 10537 31682
subst 31660 31661 31552 31679 31683
refl 31657
law 31685
subst 31659 554 31552 31684 31686
* 1 26413
= 31542 31688
subst 31689 258 9809 26028 31545
subst 31551 31657 31553 31687 31690
subst 31551 31553 31549 31656 31691
subst 31550 31541 31549 31692 31545
* 4006 25987
+ 17 2512
* 9809 31695
= 31696 1
+ 12147 16512
+ 25987 31698
+ 2517 31197
+ 31695 31700
= 31701 1
+ 12157 31698
+ 5 31703
+ 2512 31700
+ 17 31705
= 31706 25
= 31705 1
+ 12147 31573
+ 2512 31197
+ 2517 31710
= 31711 3870
refl 31709
law 31713
subst 31712 31573 31547 31574 31714
+ 2512 3870
+ 2517 25852
= 31716 31717
+ 1171 8
+ 1171 1
+ 5 31720
= 31719 31721
all 31722
spec 34 12157 3959
spec 31723 12147 31724
spec 31718 16512 31725
subst 31708 31709 31548 31715 31726
refl 31704
law 31728
subst 31707 31703 31548 31727 31729
+ 31695 1
+ 17 25852
= 31731 31732
spec 8407 12157 8408
spec 31733 31698 31734
subst 31702 31704 31549 31730 31735
* 51 25987
* 17 25987
+ 31737 31738
* 51 31695
* 127 31695
+ 31740 31741
= 31742 1
+ 25987 31738
+ 31695 31741
= 31745 31731
= 31741 1
+ 69 31233
* 127 2512
+ 413 31749
= 31750 1
+ 12147 31233
+ 2517 31749
= 31753 3870
= 31749 1
* 12147 127
spec 18731 127 18732
* 413 142
= 31758 3314
refl 31243
law 31760
subst 31759 69 12147 17011 31761
= 1 31758
spec 18741 127 18742
subst 31763 31243 31233 31764 31761
subst 31755 31243 31756 31762 31765
subst 31755 31756 16512 31757 31766
refl 31752
law 31768
subst 31754 31233 16512 31767 31769
+ 1 31749
= 31750 31771
refl 31748
law 31773
subst 31772 69 12147 17011 31774
subst 31751 31752 31698 31770 31775
* 127 25
+ 413 302
= 31777 31778
spec 10437 5 10438
spec 31779 12157 31780
subst 31747 31748 31698 31776 31781
refl 31744
law 31783
subst 31746 31738 31698 31782 31784
+ 1 31741
= 31742 31786
= 31740 1
+ 520 30916
* 51 2512
+ 5496 31790
= 31791 1
+ 5 30916
+ 17 31790
= 31794 25
spec 56 12157 3959
refl 31793
law 31797
subst 31795 30916 12157 31796 31798
+ 1 31790
= 31791 31800
refl 31789
law 31802
subst 31801 520 5 5553 31803
subst 31792 31793 25987 31799 31804
spec 30296 12157 30297
subst 31788 31789 25987 31805 31806
refl 31739
law 31808
subst 31787 31737 25987 31807 31809
subst 31743 31744 31699 31785 31810
spec 10485 25987 10486
subst 31697 31739 31699 31811 31812
subst 31697 31699 31549 31736 31813
* 4006 20517
* 9809 25777
= 31816 10483
refl 31815
law 31818
subst 31817 20517 25987 26032 31819
* 1 25777
= 31538 31821
refl 31532
law 31823
subst 31822 183 4006 10537 31824
subst 31540 31815 31694 31820 31825
subst 31540 31694 31549 31814 31826
subst 31540 31549 31541 31693 31827
subst 31540 31541 25236 31546 31828
subst 31539 31532 25236 31829 31824
* 27594 1
= 31831 31413
= 1 31535
= 31535 1
* 813 258
* 31835 25236
* 820 351
* 31837 27594
* 1 27594
= 31838 31839
spec 13606 258 13607
refl 31836
law 31842
subst 31840 31835 25236 31841 31843
= 1 31838
* 31837 1
* 820 362
= 31846 31847
spec 18637 258 18638
spec 31848 25236 31849
subst 31845 31836 31533 31850 31843
subst 31834 31836 31362 31844 31851
refl 31533
law 31853
subst 31833 31533 31362 31852 31854
refl 31363
law 31856
subst 31832 31362 31533 31855 31857
subst 31537 25236 31532 31830 31858
* 25777 1
* 10347 31860
* 31538 2654
= 31861 31862
* 26715 59
* 359 4129
= 31864 31865
all 31866
* 20257 59
* 1230 70
= 31868 31869
all 31870
all 31871
spec 672 183 3959
spec 31872 813 31873
spec 31867 20517 31874
spec 31863 31396 31875
subst 31531 31534 31363 31859 31876
refl 31417
law 31878
subst 31530 31417 31363 31877 31879
refl 31411
law 31881
subst 31529 31363 31417 31880 31882
subst 31416 31419 31402 31527 31883
+ 31408 1
= 31409 31885
refl 31407
law 31887
subst 31886 31361 31364 3959 31888
subst 31410 31411 31402 31884 31889
+ 31389 1
* 27595 31891
+ 31408 31505
= 31892 31893
* 31378 8
+ 31379 31511
= 31895 31896
all 31897
spec 74 25237 3959
spec 31898 31397 31899
spec 31894 1 31900
subst 31405 31407 31402 31890 31901
mp 31403 31404 31902
intro 31903
mp 31395 31399 31904
intro 31905
mp 31387 3959 31906
intro 31907
gen 31908
mp 31367 31376 31909
intro 31910
dne 31911
mp 31360 3959 31912
intro 31913
gen 31914
mp 31301 31351 31915
intro 31916
dne 31917
mp 31298 3959 31918
intro 31919
gen 31920
mp 329 3959 31921
intro 31922
dne 31923
intro 31924
intro 31925
intro 31926
intro 31927
gen 31928
gen 31929
gen 31930
gen 31931
mp 710 31288 31932
intro 31933
* 379 69
= 31935 1
* 127 83
* 127 69
* 142 31938
= 31939 1
* 127 12162
* 161 163
= 1 31942
spec 22577 70 22578
refl 668
law 31945
subst 31943 668 31941 31944 31946
= 31939 1269
= 31938 1
* 17 163
= 1 31950
= 31950 1
= 31950 70
refl 12162
law 31954
subst 31953 70 1828 17121 31955
subst 31952 31231 31099 31252 31956
subst 31951 12162 31099 31957 31955
* 17 64
= 31575 1
= 31584 59
refl 2750
law 31962
subst 31961 69 12147 17011 31963
* 1828 5
spec 17483 5 17484
* 70 5
= 31592 1828
refl 31967
law 31969
subst 31968 70 1828 17121 31970
= 1 31592
spec 12179 5 17495
subst 31972 31967 31959 31973 31970
subst 31960 31967 31965 31971 31974
subst 31960 31965 2750 31966 31975
subst 31960 2750 31099 31964 31976
= 31938 302
refl 83
law 31979
subst 31978 59 64 12172 31980
subst 31949 31959 31099 31977 31981
subst 31949 31099 12162 31958 31982
refl 31937
law 31984
subst 31948 83 12162 31983 31985
subst 31940 31941 668 31947 31986
spec 30213 59 30214
subst 31936 31937 668 31987 31988
gen 31989
gen 31990
gen 31991
gen 31992
mp 673 31934 31993
intro 31994
spec 251 1 3959
mp 250 31996 3959
* 17 30768
s 31998
= 2152 31999
imp 32000 89
all 32001
imp 32002 89
s 59
* 6 32004
= 32005 660
spec 32001 32004 3959
s 64
* 208 32008
* 1 1
* 1 32010
s 32011
= 32009 32012
subst 321 5 208 3959 4001
* 6 5
s 32015
* 12487 32016
= 32017 1
+ 32010 32011
+ 32010 32019
+ 32010 32020
+ 1 32021
+ 1 32022
+ 1 32023
+ 51 32024
+ 51 32025
* 208 208
* 208 32027
s 32028
* 6 6
* 6 32030
s 32031
= 1 32032
= 32032 1
+ 32025 51
+ 658 659
+ 658 32036
+ 658 32037
+ 5 32038
+ 5 32039
+ 5 32040
+ 51 32041
+ 32042 51
= 32043 1
+ 32024 51
+ 51 32045
+ 32041 51
+ 51 32047
= 32048 246
= 32047 1
+ 51 32023
+ 1 32051
spec 8319 32023 8321
+ 32023 51
+ 1 32054
+ 32040 51
+ 5 32056
= 32057 8
= 32056 1
+ 51 32022
+ 1 32060
spec 8319 32022 8321
+ 32022 51
+ 1 32063
+ 32039 51
+ 5 32065
= 32066 8
= 32065 1
+ 51 32021
+ 1 32069
spec 8319 32021 8321
+ 32021 51
+ 1 32072
+ 32038 51
+ 5 32074
= 32075 8
= 32074 1
+ 51 32020
+ 32010 32078
+ 658 246
+ 658 1
+ 51 32081
= 32080 32082
+ 30768 8
+ 30768 1
+ 5 32085
= 32084 32086
all 32087
spec 34 32010 3959
spec 32088 51 32089
spec 32083 32020 32090
+ 32020 51
+ 32010 32092
+ 32037 51
+ 658 32094
= 32095 32081
= 32094 1
+ 51 32019
+ 32010 32098
spec 32083 32019 32090
+ 32019 51
+ 32010 32101
+ 32036 51
+ 658 32103
= 32104 32081
= 32103 1
+ 51 32011
+ 32010 32107
spec 32083 32011 32090
+ 32011 51
+ 32010 32110
+ 659 51
+ 658 32112
= 32113 32081
+ 659 1
+ 1 659
= 32115 32116
spec 15 32011 3959
spec 32117 51 32118
refl 32111
law 32120
subst 32114 32110 32107 32119 32121
+ 32036 1
+ 658 32115
= 32123 32124
+ 30768 5
+ 32126 1
= 32127 32084
all 32128
spec 23 32010 3959
spec 32129 32011 32130
spec 32125 51 32131
subst 32106 32111 32108 32122 32132
subst 32106 32108 32098 32109 32133
refl 32102
law 32135
subst 32105 32101 32098 32134 32136
+ 32037 1
+ 658 32123
= 32138 32139
spec 32129 32019 32130
spec 32140 51 32141
subst 32097 32102 32099 32137 32142
subst 32097 32099 32078 32100 32143
refl 32093
law 32145
subst 32096 32092 32078 32144 32146
+ 32038 1
+ 658 32138
= 32148 32149
spec 32129 32020 32130
spec 32150 51 32151
subst 32077 32093 32079 32147 32152
subst 32077 32079 32069 32091 32153
refl 32073
law 32155
subst 32076 32072 32069 32154 32156
+ 32039 1
+ 5 32148
= 32158 32159
spec 22 32021 8343
spec 32160 51 32161
subst 32068 32073 32070 32157 32162
subst 32068 32070 32060 32071 32163
refl 32064
law 32165
subst 32067 32063 32060 32164 32166
+ 32040 1
+ 5 32158
= 32168 32169
spec 22 32022 8343
spec 32170 51 32171
subst 32059 32064 32061 32167 32172
subst 32059 32061 32051 32062 32173
refl 32055
law 32175
subst 32058 32054 32051 32174 32176
+ 32041 1
+ 5 32168
= 32178 32179
spec 22 32023 8343
spec 32180 51 32181
subst 32050 32055 32052 32177 32182
subst 32050 32052 32025 32053 32183
refl 32046
law 32185
subst 32049 32045 32025 32184 32186
+ 32042 1
+ 51 32178
= 32188 32189
spec 10405 32024 10406
spec 32190 51 32191
subst 32044 32046 32026 32187 32192
s 32025
= 1 32043
+ 32025 0
s 32196
+ 32042 0
s 32198
= 32199 208
add0 32025
law 32201
refl 32197
law 32203
subst 32200 32196 32025 32202 32204
addS 32025 0
law 32206
subst 32044 32197 32194 32205 32207
refl 32035
law 32209
subst 32195 32035 32194 32208 32210
= 32032 208
= 32031 1
+ 1 32010
+ 1 32214
+ 51 32215
* 246 32216
+ 5 658
+ 5 32218
+ 51 32219
* 3998 32220
= 32221 1
+ 1 32020
+ 32216 32223
+ 5 32037
+ 32220 32225
= 32226 1
+ 32215 32223
+ 51 32228
+ 32219 32225
+ 51 32230
= 32231 246
= 32230 1
+ 32214 32223
+ 1 32234
+ 32218 32225
+ 5 32236
= 32237 8
= 32236 1
+ 32010 32223
+ 1 32240
+ 658 32225
+ 5 32242
= 32243 8
+ 658 8
+ 5 32081
= 32245 32246
spec 32088 1 32089
spec 32247 32020 32248
refl 32241
law 32250
subst 32244 32240 32022 32249 32251
+ 32218 1
= 32253 32246
spec 22 32010 8343
spec 32254 32223 32255
subst 32239 32241 32023 32252 32256
refl 32235
law 32258
subst 32238 32234 32023 32257 32259
+ 32219 1
+ 5 32253
= 32261 32262
spec 22 32214 8343
spec 32263 32223 32264
subst 32233 32235 32024 32260 32265
refl 32229
law 32267
subst 32232 32228 32024 32266 32268
+ 32220 1
+ 51 32261
= 32270 32271
spec 10405 32215 10406
spec 32272 32223 32273
subst 32227 32229 32025 32269 32274
* 51 32216
* 1 32216
+ 32276 32277
* 51 32220
* 5 32220
+ 32279 32280
= 32281 1
+ 32216 32277
+ 32220 32280
= 32284 32270
= 32280 1
* 1 32215
+ 52 32287
* 5 32219
+ 28996 32289
= 32290 1
+ 1 32287
+ 5 32289
= 32293 8
= 32289 1
* 1 32214
+ 32010 32296
* 5 32218
+ 658 32298
= 32299 32081
* 5 8
+ 658 59
= 32301 32302
spec 73 1 29048
spec 32303 32010 32304
refl 32297
law 32306
subst 32300 32296 32019 32305 32307
spec 32303 32214 32304
subst 32295 32297 32020 32308 32309
refl 32292
law 32311
subst 32294 32287 32020 32310 32312
+ 1 32289
= 32290 32314
refl 32288
law 32316
subst 32315 52 1 29056 32317
subst 32291 32292 32223 32313 32318
spec 29063 32215 29064
subst 32286 32288 32223 32319 32320
refl 32283
law 32322
subst 32285 32277 32223 32321 32323
+ 1 32280
= 32281 32325
= 32279 1
* 51 32215
+ 10448 32328
* 51 32219
+ 10448 32330
= 32331 1
+ 51 32328
+ 51 32330
= 32334 246
= 32330 1
* 51 32214
+ 55 32337
* 51 32218
+ 520 32339
= 32340 1
+ 1 32337
+ 5 32339
= 32343 8
= 32339 1
* 51 32010
+ 55 32346
* 51 658
+ 520 32348
= 32349 1
+ 1 32346
+ 5 32348
= 32352 8
spec 56 32010 3959
refl 32351
law 32355
subst 32353 32346 32010 32354 32356
+ 1 32348
= 32349 32358
refl 32347
law 32360
subst 32359 55 1 11097 32361
subst 32350 32351 32214 32357 32362
spec 10474 1 10475
spec 10473 32010 32364
subst 32345 32347 32214 32363 32365
refl 32342
law 32367
subst 32344 32337 32214 32366 32368
+ 1 32339
= 32340 32370
refl 32338
law 32372
subst 32371 55 1 11097 32373
subst 32341 32342 32215 32369 32374
spec 10473 32214 32364
subst 32336 32338 32215 32375 32376
refl 32333
law 32378
subst 32335 32328 32215 32377 32379
+ 1 32330
= 32331 32381
refl 32329
law 32383
subst 32382 10448 51 10463 32384
subst 32332 32333 32216 32380 32385
spec 10470 32215 10476
subst 32327 32329 32216 32386 32387
refl 32278
law 32389
subst 32326 32276 32216 32388 32390
subst 32282 32283 32224 32324 32391
spec 5773 1 5774
spec 5772 32216 32393
subst 32222 32278 32224 32392 32394
subst 32222 32224 32025 32275 32395
* 246 32027
* 3998 32030
= 32398 5770
= 32030 1
* 246 246
* 3998 3998
= 32402 1
+ 246 32214
spec 10404 32214 31338
* 1 246
+ 10468 32406
* 51 3998
* 5 3998
+ 32408 32409
= 32410 1
+ 246 32406
+ 3998 32409
= 32413 10403
= 32409 1
+ 52 32010
+ 28996 658
+ 1 658
= 32417 32418
refl 32416
law 32420
subst 32419 52 1 29056 32421
spec 29063 1 29064
subst 32415 32416 32214 32422 32423
refl 32412
law 32425
subst 32414 32406 32214 32424 32426
+ 1 32409
= 32410 32428
= 32408 1
+ 10448 520
= 32431 1
+ 51 55
+ 51 520
= 32434 246
refl 32433
law 32436
subst 32435 55 1 11097 32437
+ 1 520
= 32431 32439
refl 10469
law 32441
subst 32440 10448 51 10463 32442
subst 32432 32433 246 32438 32443
spec 10470 1 10476
subst 32430 10469 246 32444 32445
refl 32407
law 32447
subst 32429 10468 246 32446 32448
subst 32411 32412 32404 32427 32449
spec 5772 246 32393
subst 32403 32407 32404 32450 32451
subst 32403 32404 32216 32405 32452
* 246 208
* 3998 6
= 32455 5770
refl 32454
law 32457
subst 32456 208 246 24476 32458
* 1 6
= 32030 32460
refl 32027
law 32462
subst 32461 208 246 24476 32463
subst 32400 32454 32401 32459 32464
subst 32400 32401 32216 32453 32465
refl 32397
law 32467
subst 32399 32027 32216 32466 32468
* 1 32030
= 32031 32470
refl 32028
law 32472
subst 32471 208 246 24476 32473
subst 32213 32397 32217 32469 32474
subst 32213 32217 32025 32396 32475
refl 32029
law 32477
subst 32212 32028 32025 32476 32478
subst 32034 32194 32035 32211 32479
subst 32034 32035 32026 32193 32480
subst 32033 32029 32026 32481 32478
+ 51 246
+ 51 32214
* 32483 32484
+ 51 3998
+ 51 32218
* 32486 32487
= 32488 1
+ 1 32223
+ 51 32490
+ 32484 32491
+ 5 32225
+ 51 32493
+ 32487 32494
= 32495 1
+ 32214 32491
+ 51 32497
+ 32218 32494
+ 51 32499
= 32500 246
= 32499 1
+ 32010 32491
+ 1 32503
+ 658 32494
+ 5 32505
= 32506 8
= 32505 1
+ 32010 32490
+ 51 32509
+ 658 32493
+ 51 32511
= 32512 246
= 32511 1
spec 32247 32223 32248
subst 32514 32241 32023 32252 32515
refl 32510
law 32517
subst 32513 32509 32023 32516 32518
spec 32083 32490 32090
subst 32508 32510 32051 32519 32520
refl 32504
law 32522
subst 32507 32503 32051 32521 32523
spec 32254 32491 32255
subst 32502 32504 32052 32524 32525
subst 32502 32052 32025 32053 32526
refl 32498
law 32528
subst 32501 32497 32025 32527 32529
+ 32487 1
+ 51 32253
= 32531 32532
spec 10405 32214 10406
spec 32533 32491 32534
subst 32496 32498 32026 32530 32535
* 51 32484
* 246 32484
+ 32537 32538
* 51 32487
* 3998 32487
+ 32540 32541
= 32542 1
+ 32484 32538
+ 32487 32541
= 32545 32531
= 32541 1
+ 1 32019
+ 32484 32548
+ 5 32036
+ 32487 32550
= 32551 1
+ 32214 32548
+ 51 32553
+ 32218 32550
+ 51 32555
= 32556 246
= 32555 1
+ 32010 32548
+ 1 32559
+ 658 32550
+ 5 32561
= 32562 8
spec 32247 32019 32248
refl 32560
law 32565
subst 32563 32559 32223 32564 32566
spec 32254 32548 32255
subst 32558 32560 32490 32567 32568
refl 32554
law 32570
subst 32557 32553 32490 32569 32571
spec 32533 32548 32534
subst 32552 32554 32491 32572 32573
* 1 32484
+ 32537 32575
* 5 32487
+ 32540 32577
= 32578 1
+ 32484 32575
+ 32487 32577
= 32581 32531
= 32577 1
+ 52 32296
+ 28996 32298
= 32585 1
+ 1 32296
+ 5 32298
= 32588 8
refl 32587
law 32590
subst 32589 32296 32019 32305 32591
+ 1 32298
= 32585 32593
refl 32584
law 32595
subst 32594 52 1 29056 32596
subst 32586 32587 32548 32592 32597
spec 29063 32214 29064
subst 32583 32584 32548 32598 32599
refl 32580
law 32601
subst 32582 32575 32548 32600 32602
+ 1 32577
= 32578 32604
= 32540 1
+ 10448 32337
+ 10448 32339
= 32608 1
+ 51 32337
+ 51 32339
= 32611 246
refl 32610
law 32613
subst 32612 32337 32214 32366 32614
= 32608 32370
refl 32607
law 32617
subst 32616 10448 51 10463 32618
subst 32609 32610 32484 32615 32619
spec 10470 32214 10476
subst 32606 32607 32484 32620 32621
refl 32576
law 32623
subst 32605 32537 32484 32622 32624
subst 32579 32580 32549 32603 32625
spec 5772 32484 32393
subst 32547 32576 32549 32626 32627
subst 32547 32549 32491 32574 32628
refl 32544
law 32630
subst 32546 32538 32491 32629 32631
+ 1 32541
= 32542 32633
refl 32539
law 32635
subst 32634 32537 32484 32622 32636
subst 32543 32544 32492 32632 32637
* 32486 1
+ 55 5770
= 32639 32640
spec 5773 246 5774
spec 32641 32484 32642
subst 32489 32539 32492 32638 32643
subst 32489 32492 32026 32536 32644
* 208 1
s 32646
* 32483 32647
* 32486 32016
= 32649 32639
= 32016 1
+ 32214 51
+ 32218 51
= 32653 1
+ 51 32010
+ 1 32655
spec 8319 32010 8321
+ 32010 51
+ 1 32658
+ 658 51
+ 5 32660
= 32661 8
= 32081 32418
spec 15 32010 3959
spec 32663 51 32664
refl 32659
law 32666
subst 32662 32658 32655 32665 32667
spec 32254 51 32255
subst 32654 32659 32656 32668 32669
subst 32654 32656 32484 32657 32670
s 32214
= 1 32653
+ 32214 0
s 32674
+ 32218 0
s 32676
= 32677 208
add0 32214
law 32679
refl 32675
law 32681
subst 32678 32674 32214 32680 32682
addS 32214 0
law 32684
subst 32654 32675 32672 32683 32685
refl 32652
law 32687
subst 32673 32652 32672 32686 32688
= 32016 208
= 32015 1
* 246 1
* 3998 5
= 32693 1
+ 55 32010
+ 520 658
= 32696 32418
refl 32695
law 32698
subst 32697 55 1 11097 32699
spec 5772 1 32393
subst 32694 32695 32214 32700 32701
= 32015 64
refl 32646
law 32704
subst 32703 208 246 24476 32705
subst 32691 32692 32214 32702 32706
refl 32647
law 32708
subst 32690 32646 32214 32707 32709
subst 32651 32672 32652 32689 32710
subst 32651 32652 32484 32671 32711
refl 32648
law 32713
subst 32650 32647 32484 32712 32714
* 1 32016
= 32017 32716
s 208
= 12487 1
+ 246 51
+ 3998 51
= 32721 1
+ 51 3522
+ 51 5529
= 32724 246
refl 32723
law 32726
subst 32725 3522 246 24455 32727
spec 10404 51 31338
subst 32722 32723 32483 32728 32729
s 246
= 1 32721
+ 246 0
s 32733
+ 3998 0
s 32735
= 32736 208
add0 246
law 32738
refl 32734
law 32740
subst 32737 32733 246 32739 32741
addS 246 0
law 32743
subst 32722 32734 32731 32742 32744
refl 32720
law 32746
subst 32732 32720 32731 32745 32747
= 12487 208
refl 32718
law 32750
subst 32749 208 246 24476 32751
subst 32719 32731 32720 32748 32752
subst 32719 32720 32483 32730 32753
* 32718 32647
refl 32755
law 32756
subst 32717 32718 32483 32754 32757
subst 32018 32648 32485 32715 32758
subst 32018 32485 32026 32645 32759
subst 32018 32026 32029 32482 32760
subst 32013 208 5 32014 32761
mp 32006 32007 32762
intro 32763
mp 32003 3959 32764
intro 32765
gen 32766
mp 211 31997 32767
intro 32768
dne 32769
intro 32770
gen 32771
mp 666 31995 32772
intro 32773
imp 646 89
all 32775
= 27979 17
imp 32777 89
all 32778
imp 32779 89
imp 32780 89
imp 892 32781
imp 32782 89
imp 32783 89
all 32784
imp 32785 89
* 208 5
spec 275 32787 3959
spec 32786 17 32788
imp 900 89
all 32790
imp 32791 89
spec 32790 1 3959
imp 27986 900
* 690 1
+ 32795 5
= 32796 813
imp 32797 89
all 32798
imp 32799 89
imp 32800 89
imp 24970 32801
imp 32802 89
imp 32803 24979
all 32804
= 639 820
imp 32806 89
all 32807
imp 32808 89
imp 32809 89
imp 544 32810
imp 32811 89
= 820 546
imp 32813 89
all 32814
imp 32815 89
imp 32816 89
imp 544 32817
imp 32818 89
imp 32812 32819
all 32820
all 32821
spec 650 127 3959
spec 32822 17 32823
spec 32805 5 32824
spec 32794 1 32825
mp 646 32826 3959
mp 553 32793 32827
intro 32828
mp 32792 3959 32829
intro 32830
gen 32831
mp 32776 32789 32832
intro 32833
dne 32834
gen 32835
gen 32836
gen 32837
mp 657 32774 32838
intro 32839
mp 645 3959 28125
intro 32841
dne 32842
mp 544 3959 32843
mp 643 3959 3959
intro 32845
intro 32846
mp 645 3959 32847
intro 32848
dne 32849
spec 769 1 3959
= 1 28138
subst 32852 639 142 3959 28148
subst 7483 639 546 28149 32853
mp 547 32851 32854
intro 32855
mp 771 3959 32856
intro 32857
gen 32858
mp 642 32850 32859
intro 32860
dne 32861
mp 550 32844 32862
intro 32863
intro 32864
gen 32865
gen 32866
gen 32867
gen 32868
mp 651 32840 32869
intro 32870
= 8 258
imp 32872 89
all 32873
imp 32874 89
imp 32875 623
imp 250 32876
all 32877
imp 32878 627
imp 32879 89
imp 32880 89
imp 250 32881
imp 32882 89
imp 32883 89
all 32884
imp 32885 89
imp 635 32886
all 32887
imp 2278 623
imp 250 32889
all 32890
imp 32891 215
imp 32892 89
imp 32893 89
imp 250 32894
imp 32895 89
imp 32896 89
all 32897
imp 32898 89
ind 635
= 59 183
imp 32901 89
all 32902
imp 32903 89
imp 2278 32904
imp 250 32905
all 32906
imp 117 89
imp 32907 32908
imp 32909 89
imp 32910 89
imp 256 32911
imp 32912 89
spec 32897 208 3959
mp 256 3959 31303
= 246 0
imp 32916 89
all 32917
imp 32918 89
spec 196 0 3959
spec 4056 1 4057
spec 4055 0 32921
mp 250 32922 3959
mp 2278 32923 3959
mp 32919 32920 32924
intro 32925
dne 32926
intro 32927
intro 32928
gen 32929
mp 32907 3959 32930
mp 117 32931 27961
intro 32932
mp 32910 32915 32933
intro 32934
mp 32913 32914 32935
intro 32936
mp 32899 32900 32937
= 8 351
imp 32939 89
all 32940
imp 32941 89
imp 32942 623
imp 250 32943
all 32944
imp 911 89
imp 32945 32946
imp 32947 89
imp 32948 89
imp 250 32949
imp 32950 89
imp 32951 89
all 32952
imp 32953 89
* 5 183
= 246 32955
imp 32956 89
all 32957
imp 32958 89
* 17 258
= 59 32960
imp 32961 89
all 32962
imp 32963 89
imp 32875 32964
imp 250 32965
all 32966
= 128 32955
imp 32968 89
all 32969
imp 32970 89
imp 32971 89
imp 32967 32972
imp 32973 89
imp 32974 89
imp 32959 32975
imp 32976 89
spec 32952 32460 3959
= 246 183
imp 32979 89
all 32980
imp 32981 89
spec 594 6 12458
mp 250 32983 3959
spec 256 5 3959
mp 32982 32984 32985
mp 32959 3959 32986
= 1 183
imp 32988 89
spec 17022 183 17024
imp 681 725
imp 250 32991
spec 32992 1 3959
mp 250 32993 3959
spec 505 17 17651
spec 224 183 30650
mp 32875 32996 3959
mp 32989 32997 3959
mp 262 32995 32998
mp 619 32994 32999
mp 623 32990 33000
mp 32964 3959 33001
intro 33002
= 64 32955
spec 32962 5 3959
= 1828 32960
subst 3661 1 183 3959 5894
* 1 258
= 263 33008
spec 66 183 3959
spec 33009 5 33010
subst 33006 183 1 33007 33011
mp 33004 33005 33012
intro 33013
mp 32964 3959 33014
intro 33015
mp 32989 33003 33016
intro 33017
dne 33018
intro 33019
intro 33020
gen 33021
mp 32967 3959 33022
= 8 32955
imp 33024 89
all 33025
imp 33026 89
spec 13828 1 13829
spec 28497 32460 33028
mp 136 33029 3959
spec 614 1 3959
spec 613 6 33031
mp 32982 33032 32985
mp 33027 33030 33033
mp 32971 33023 33034
intro 33035
mp 32974 32987 33036
intro 33037
mp 32977 32978 33038
intro 33039
intro 33040
mp 136 3959 3959
intro 33042
intro 33043
mp 628 3959 33044
intro 33045
dne 33046
mp 136 33041 33047
intro 33048
mp 626 3959 3959
intro 33050
intro 33051
mp 628 3959 33052
intro 33053
dne 33054
mp 626 33049 33055
intro 33056
mp 629 3959 3959
intro 33058
intro 33059
mp 631 3959 33060
intro 33061
dne 33062
mp 629 33057 33063
intro 33064
mp 631 3959 27323
intro 33066
dne 33067
mp 250 33065 33068
intro 33069
mp 632 33070 3959
mp 32954 3959 33071
intro 33072
gen 33073
mp 634 3959 33074
intro 33075
dne 33076
intro 33077
gen 33078
mp 32888 32938 33079
gen 33080
mp 637 32871 33081
intro 33082
+ 10421 1
= 33084 69
imp 33085 89
all 33086
imp 33087 89
= 25 10421
imp 33089 89
all 33090
imp 33091 89
= 128 10423
imp 33093 89
all 33094
imp 33095 89
+ 10423 1
= 33097 5
imp 33098 89
all 33099
imp 33100 89
imp 33101 136
imp 33096 33102
spec 28498 28996 28499
spec 33103 59 33104
= 5 28996
spec 5915 28996 5916
= 1 10421
refl 28996
law 33109
subst 33108 28996 5 23048 33110
mp 33106 33107 33111
mp 33092 33105 33112
= 33097 163
imp 33114 89
all 33115
imp 33116 89
imp 250 33117
imp 17536 33118
= 162 389
imp 33120 89
all 33121
imp 33122 89
imp 123 33123
imp 28542 33124
all 33125
= 4696 163
imp 33127 89
all 33128
imp 33129 89
imp 123 33130
imp 21251 33131
all 33132
all 33133
spec 172 5 3959
spec 33134 5 33135
spec 33126 51 33136
spec 33119 1 33137
mp 5594 33138 5634
mp 250 33139 3959
mp 33088 33113 33140
intro 33141
gen 33142
gen 33143
mp 615 33083 33144
intro 33145
= 1269 413
imp 33147 89
all 33148
imp 33149 89
* 127 64
= 33151 69
spec 33148 64 3959
* 142 12147
= 33154 1
* 302 5
* 389 17
= 33157 1828
refl 33156
law 33159
subst 33158 302 17 3959 33160
= 1 33157
spec 16561 5 16567
subst 33162 33156 33151 33163 33160
subst 33155 33156 69 33161 33164
mp 33152 33153 33165
intro 33166
mp 33150 3959 33167
intro 33168
gen 33169
mp 599 3959 33170
intro 33171
dne 33172
intro 33173
gen 33174
gen 33175
gen 33176
mp 608 33146 33177
intro 33178
+ 10448 1
= 33180 69
imp 33181 89
all 33182
imp 33183 89
= 246 10448
imp 33185 89
all 33186
imp 33187 89
= 33180 5
imp 33189 89
all 33190
imp 33191 89
imp 33192 250
imp 33188 33193
spec 4056 10448 4057
spec 33194 59 33195
= 51 10448
imp 3980 250
spec 125 51 3959
spec 33198 10448 33199
= 1 10448
refl 10448
law 33202
subst 33201 10448 51 10463 33203
mp 33197 33200 33204
mp 33188 33196 33205
= 33180 163
imp 33207 89
all 33208
imp 33209 89
imp 250 33210
imp 301 33211
= 28549 389
imp 33213 89
all 33214
imp 33215 89
imp 123 33216
imp 677 33217
all 33218
spec 28564 5 28565
spec 33219 51 33220
spec 33212 1 33221
mp 326 33222 3959
mp 250 33223 3959
mp 33184 33206 33224
intro 33225
intro 33226
gen 33227
gen 33228
mp 596 33179 33229
intro 33230
= 51 565
imp 33232 89
all 33233
imp 33234 89
imp 33235 89
imp 563 33236
imp 33237 89
imp 26107 33238
imp 538 33239
all 33240
all 33241
imp 33242 26126
imp 33243 89
imp 33244 89
imp 26100 33245
imp 33246 89
imp 33247 89
all 33248
imp 33249 89
spec 586 51 3959
= 556 26167
imp 33252 89
all 33253
imp 33254 89
+ 26172 554
= 51 33256
imp 33257 89
all 33258
imp 33259 89
imp 33260 89
imp 33255 33261
imp 33262 89
imp 26164 33263
imp 538 33264
all 33265
all 33266
imp 33267 26185
imp 33268 89
imp 33269 89
imp 26149 33270
imp 33271 89
spec 33248 51 3959
mp 33267 3959 26279
mp 26149 33274 26256
intro 33275
mp 33269 26257 33276
intro 33277
mp 33272 33273 33278
intro 33279
mp 33250 33251 33280
intro 33281
mp 588 33231 33282
intro 33283
imp 4685 89
all 33285
imp 33286 89
imp 250 33287
spec 293 5 3959
spec 33288 1 33289
mp 250 33290 13844
imp 17989 89
imp 1311 206
imp 394 89
all 33294
imp 33295 89
imp 677 33296
imp 33297 89
imp 33293 33298
imp 33299 89
imp 33300 89
all 33301
imp 33302 89
spec 33301 5 3959
+ 379 1
= 33305 353
imp 33306 89
imp 388 33307
imp 33308 89
imp 33309 89
all 33310
imp 33311 89
imp 677 33312
imp 33313 89
imp 1813 33314
imp 33315 89
imp 418 33316
imp 394 18073
all 33318
imp 5654 18099
all 33320
all 33321
spec 511 127 3959
spec 33322 17 33323
spec 33319 5 33324
spec 33317 1 33325
mp 285 33326 3959
mp 425 33304 33327
intro 33328
mp 33303 3959 33329
intro 33330
gen 33331
mp 287 3959 33332
intro 33333
dne 33334
mp 33292 3959 33335
intro 33336
gen 33337
mp 290 33291 33338
intro 33339
dne 33340
mp 515 3959 33341
intro 33342
* 5 0
+ 33344 1
= 33345 17
imp 33346 89
imp 330 33347
imp 33348 89
imp 33349 89
all 33350
imp 33351 89
imp 250 33352
imp 33353 89
imp 24346 33354
imp 33355 89
spec 513 0 3959
dne 13791
intro 33358
mp 33353 24367 33359
intro 33360
mp 33356 33357 33361
intro 33362
mp 515 3959 33363
intro 33364
mp 207 33343 33365
intro 33366
dne 33367
gen 33368
gen 33369
mp 517 33284 33370
intro 33371
spec 9727 17 9728
imp 201 250
imp 32982 33374
spec 4056 208 4057
spec 33375 17 33376
imp 112 256
spec 190 0 3959
spec 33378 1 33379
mp 112 33380 4651
mp 256 33377 33381
mp 284 3959 17676
intro 33383
dne 33384
mp 280 33382 33385
mp 301 33373 33386
mp 17664 33387 19434
intro 33388
dne 33389
intro 33390
mp 408 3959 33391
spec 419 1 3959
mp 285 33393 3959
intro 33394
intro 33395
mp 422 33392 33396
intro 33397
intro 33398
gen 33399
gen 33400
gen 33401
gen 33402
mp 512 33372 33403
intro 33404
+ 5533 1
= 33406 5529
imp 33407 89
all 33408
imp 33409 89
= 10605 18
imp 33411 89
all 33412
imp 33413 89
imp 33414 1792
all 33415
spec 181 5 3959
spec 33416 1 33417
spec 179 51 33418
= 184 5529
imp 33420 89
all 33421
imp 33422 89
= 33406 183
imp 33424 89
all 33425
imp 33426 89
+ 9595 1
= 33428 258
imp 33429 89
all 33430
imp 33431 89
= 33428 5
imp 33433 89
all 33434
imp 33435 89
imp 4643 33436
imp 33432 33437
+ 9760 1
= 33439 17
imp 33440 89
all 33441
imp 33442 89
= 33439 5
imp 33444 89
all 33445
imp 33446 89
imp 123 33447
imp 33443 33448
all 33449
spec 140 5529 3959
spec 33450 6 33451
spec 33438 3522 33452
= 5529 6
imp 5535 33436
spec 125 5529 3959
spec 33455 6 33456
refl 6
law 33458
subst 32988 6 3998 5560 33459
subst 5535 3998 6 33460 5532
mp 33454 33457 33461
mp 33427 33453 33462
= 7 5529
imp 33464 89
all 33465
imp 33466 89
= 374 183
imp 33468 89
all 33469
imp 33470 89
imp 201 4643
imp 33471 33472
spec 5492 208 5493
spec 33473 3522 33474
mp 188 33475 3959
= 208 3522
spec 24449 3522 24450
subst 24456 3522 246 24455 24467
subst 24448 246 3522 33479 24476
mp 33477 33478 33480
mp 33467 33476 33481
mp 33423 33463 33482
mp 33410 33419 33483
intro 33484
gen 33485
gen 33486
mp 507 33405 33487
intro 33488
mp 496 3959 3959
intro 33490
intro 33491
mp 499 3959 33492
intro 33493
dne 33494
mp 495 33495 3959
intro 33496
intro 33497
gen 33498
gen 33499
gen 33500
mp 504 33489 33501
intro 33502
all 416
imp 33504 89
= 476 413
imp 33506 89
all 33507
imp 33508 89
= 162 379
imp 33510 89
all 33511
imp 33512 89
= 33305 5
imp 33514 89
all 33515
imp 33516 89
imp 33517 13815
imp 33513 33518
= 25935 17
imp 33520 89
all 33521
imp 33522 89
= 25935 5
imp 33524 89
all 33525
imp 33526 89
imp 123 33527
imp 33523 33528
all 33529
spec 140 70 3959
spec 33530 69 33531
spec 33519 127 33532
= 4696 2339
imp 33534 89
all 33535
imp 33536 89
imp 123 33537
imp 19621 33538
all 33539
= 1907 127
imp 33541 89
all 33542
imp 33543 89
= 5400 163
imp 33545 89
all 33546
imp 33547 89
imp 123 33548
imp 33544 33549
all 33550
all 33551
spec 172 17 3959
spec 33552 17 33553
spec 33540 1 33554
spec 33125 5 33555
mp 17536 33556 30527
mp 219 33557 3959
mp 33509 33533 33558
all 392
imp 33560 89
imp 33300 33561
spec 5665 17 5666
spec 33562 5 33563
mp 425 33564 3959
mp 33505 33559 33565
intro 33566
mp 481 3959 33567
= 352 142
imp 33569 89
all 33570
imp 33571 89
spec 196 127 3959
= 352 163
imp 33574 89
all 33575
imp 33576 89
= 3383 161
imp 33578 89
all 33579
imp 33580 89
= 3383 5
imp 33582 89
all 33583
imp 33584 89
imp 13815 33585
imp 33581 33586
= 4480 17
imp 33588 89
all 33589
imp 33590 89
imp 123 12933
imp 33591 33592
all 33593
spec 140 258 3959
spec 33594 70 33595
spec 33587 127 33596
* 127 183
+ 33598 1
= 33599 163
imp 33600 89
all 33601
imp 33602 89
= 352 33598
imp 33604 89
all 33605
imp 33606 89
* 142 258
= 3383 33608
imp 33609 89
all 33610
imp 33611 89
+ 33608 1
= 33613 5
imp 33614 89
all 33615
imp 33616 89
imp 33617 33585
imp 33612 33618
spec 33594 466 33595
spec 33619 70 33620
* 142 6
= 3383 33622
imp 33623 89
all 33624
imp 33625 89
imp 33300 33626
imp 677 33627
= 4480 466
imp 33629 89
all 33630
imp 33631 89
imp 5661 33632
imp 326 33633
all 33634
spec 474 127 3959
spec 33635 17 33636
spec 33628 5 33637
mp 301 33638 3959
mp 425 33639 3959
mp 33607 33621 33640
= 33613 389
imp 33642 89
all 33643
imp 33644 89
imp 4643 33645
imp 28542 33646
spec 33540 6 33554
spec 33647 1 33648
mp 17536 33649 30527
imp 219 89
spec 349 1 3959
spec 348 5 33652
mp 33651 33653 3959
mp 201 33650 33654
mp 33603 33641 33655
mp 33577 33597 33656
mp 480 33657 3959
mp 33572 33573 33658
intro 33659
dne 33660
intro 33661
mp 482 33568 33662
intro 33663
intro 33664
intro 33665
gen 33666
gen 33667
gen 33668
gen 33669
mp 491 33503 33670
intro 33671
mp 440 3959 3959
intro 33673
intro 33674
mp 442 3959 33675
intro 33676
dne 33677
mp 326 33678 3959
+ 5 413
s 33680
+ 33681 1
= 33682 33598
imp 33683 89
all 33684
imp 33685 89
= 352 33681
imp 33687 89
all 33688
imp 33689 89
+ 17 379
s 33691
= 3383 33692
imp 33693 89
all 33694
imp 33695 89
+ 33692 1
= 33697 5
imp 33698 89
all 33699
imp 33700 89
imp 33701 33585
imp 33696 33702
+ 1 69
s 33704
spec 33594 33705 33595
spec 33703 466 33706
= 258 33705
imp 26015 33585
spec 125 258 3959
spec 33709 33705 33710
= 351 208
= 750 1
+ 1 12147
= 1 33680
= 33680 8
refl 33704
law 33717
subst 33716 69 12147 17011 33718
subst 33715 33704 33714 33719 33718
spec 30829 1 30830
= 750 13
refl 281
law 33723
subst 33722 69 12147 17011 33724
subst 33713 29586 33714 33721 33725
subst 33713 33714 33704 33720 33726
= 1 750
subst 33728 281 127 3959 33724
subst 6401 281 33704 33727 33729
refl 258
law 33731
subst 33712 127 33704 33730 33732
mp 33708 33711 33733
mp 33690 33707 33734
+ 127 413
+ 33736 1
= 33737 33598
imp 33738 89
all 33739
imp 33740 89
= 33682 33736
imp 33742 89
all 33743
imp 33744 89
+ 142 379
= 33697 33746
imp 33747 89
all 33748
imp 33749 89
+ 33746 1
= 33751 5
imp 33752 89
all 33753
imp 33754 89
imp 33755 33701
imp 33750 33756
+ 127 2710
s 33758
+ 33759 1
= 33760 17
imp 33761 89
all 33762
imp 33763 89
= 33760 5
imp 33765 89
all 33766
imp 33767 89
imp 123 33768
imp 33764 33769
all 33770
+ 17 69
spec 140 33705 3959
spec 33771 33772 33773
spec 33757 466 33774
= 414 413
imp 33776 89
all 33777
imp 33778 89
= 33697 5430
imp 33780 89
all 33781
imp 33782 89
imp 33517 33783
imp 2446 33784
s 2707
+ 33786 1
= 33787 780
imp 33788 89
all 33789
imp 33790 89
imp 123 33791
imp 378 33792
all 33793
spec 464 1 3959
spec 463 17 33795
spec 33794 69 33796
spec 33785 69 33797
mp 280 33798 3959
spec 107 69 3959
mp 33779 33799 33800
mp 33745 33775 33801
= 33772 466
= 33736 1
imp 33804 33755
spec 125 33772 3959
spec 33805 466 33806
+ 12147 17
= 1 33598
= 33598 1
* 17 3998
* 127 4006
= 33812 1
+ 17 12147
spec 10518 12147 10519
+ 10421 69
+ 10423 413
= 33817 1
= 33736 128
refl 33772
law 33820
subst 33819 69 12147 17011 33821
= 33817 31127
refl 33816
law 33824
subst 33823 10421 17 10427 33825
subst 33818 33772 33814 33822 33826
spec 10433 5 10439
subst 33813 33816 33814 33827 33828
subst 33813 33814 33808 33815 33829
= 33598 302
refl 466
law 33832
subst 33831 6 3998 5560 33833
subst 33810 33811 33808 33830 33834
subst 33809 466 33808 33835 33833
subst 33804 33814 33808 33815 33822
subst 33804 33808 466 33836 33837
mp 33803 33807 33838
mp 33741 33802 33839
mp 33686 33735 33840
intro 33841
mp 282 3959 3959
intro 33843
intro 33844
mp 284 3959 33845
intro 33846
dne 33847
mp 282 33842 33848
intro 33849
mp 280 33850 33385
intro 33851
mp 285 33852 3959
mp 33607 3959 33853
intro 33854
gen 33855
mp 287 33679 33856
intro 33857
dne 33858
intro 33859
intro 33860
gen 33861
gen 33862
gen 33863
mp 475 33672 33864
intro 33865
+ 351 17
+ 33867 1
= 33868 150
imp 33869 89
all 33870
imp 33871 89
= 455 33867
imp 33873 89
all 33874
imp 33875 89
+ 23272 1
+ 354 127
= 33877 33878
imp 33879 89
all 33880
imp 33881 89
+ 33878 1
= 33883 5
imp 33884 89
all 33885
imp 33886 89
= 33877 5
imp 33888 89
all 33889
imp 33890 89
imp 33887 33891
imp 33882 33892
+ 1632 1
= 33894 17
imp 33895 89
all 33896
imp 33897 89
= 33894 5
imp 33899 89
all 33900
imp 33901 89
imp 123 33902
imp 33898 33903
all 33904
+ 258 5
s 150
spec 140 33907 3959
spec 33905 33906 33908
spec 33893 25 33909
= 33907 33906
= 454 1
imp 33912 33891
spec 125 33907 3959
spec 33913 33906 33914
= 1 33867
s 143
= 352 33917
spec 11 127 3959
spec 33918 5 33919
refl 33906
law 33921
subst 33916 33906 33907 33920 33922
mp 33911 33915 33923
mp 33876 33910 33924
= 33883 5430
imp 33926 89
all 33927
imp 33928 89
imp 136 33929
imp 26049 33930
+ 1048 17
+ 33932 1
= 33933 780
imp 33934 89
all 33935
imp 33936 89
imp 123 33937
imp 26059 33938
all 33939
+ 1759 17
+ 33941 1
= 33942 150
imp 33943 89
all 33944
imp 33945 89
imp 123 33946
imp 22237 33947
all 33948
all 33949
spec 159 258 3959
spec 33950 17 33951
spec 33940 5 33952
spec 33931 1 33953
mp 453 33954 3959
mp 123 33955 3959
mp 33872 33925 33956
intro 33957
intro 33958
gen 33959
gen 33960
gen 33961
gen 33962
mp 465 33866 33963
intro 33964
imp 314 89
all 33966
imp 17953 89
all 33968
imp 33969 89
spec 346 17 3959
spec 33970 5 33971
spec 416 1 3959
imp 18060 415
imp 33316 33974
spec 18088 5 18117
spec 33975 1 33976
mp 425 33977 3959
mp 314 33978 3959
mp 282 33973 33979
intro 33980
mp 33505 3959 33981
intro 33982
gen 33983
mp 33967 33972 33984
intro 33985
dne 33986
intro 33987
gen 33988
gen 33989
gen 33990
mp 449 33965 33991
intro 33992
imp 18060 418
imp 33316 33994
imp 677 33995
imp 18085 394
imp 18073 33997
imp 8957 33998
all 33999
imp 18111 5654
imp 18099 34001
imp 301 34002
all 34003
all 34004
spec 431 127 3959
spec 34005 17 34006
spec 34000 5 34007
spec 33996 1 34008
mp 301 34009 17672
mp 425 34010 3959
mp 314 34011 3959
mp 284 34012 33845
intro 34013
dne 34014
mp 282 3959 34015
intro 34016
mp 297 3959 3959
intro 34018
intro 34019
mp 313 3959 34020
intro 34021
dne 34022
mp 295 34023 3959
spec 3 1 3959
= 413 1
spec 49 5 3959
= 413 1828
subst 34028 17 0 3959 13782
subst 34026 6254 0 34027 34029
subst 33722 69 0 34030 33724
subst 33713 2 1 34025 34031
subst 33713 1 127 34024 34032
mp 282 3959 34033
intro 34034
mp 1268 34017 34035
intro 34036
dne 34037
intro 34038
intro 34039
gen 34040
gen 34041
gen 34042
gen 34043
mp 438 33993 34044
intro 34045
mp 422 3959 3959
intro 34047
intro 34048
mp 424 3959 34049
intro 34050
dne 34051
mp 301 34052 3959
= 750 142
imp 34054 89
imp 2446 34055
imp 34056 89
= 2447 353
imp 34058 89
all 34059
imp 34060 89
imp 34061 89
imp 2446 34062
imp 34063 89
imp 378 34059
imp 34065 89
= 9060 813
imp 34067 89
imp 6274 34068
imp 34069 89
imp 2441 89
imp 14929 34071
= 13762 353
imp 34073 89
imp 812 34074
imp 34075 89
= 374 813
imp 34077 89
all 34078
imp 34079 89
+ 2710 17
= 34081 813
imp 34082 89
imp 34080 34083
imp 34084 89
= 4608 813
imp 34086 89
imp 6274 34087
imp 34088 89
imp 14024 397
imp 34090 89
imp 34089 34091
imp 34085 34092
= 352 820
imp 34094 89
all 34095
imp 34096 89
+ 2751 127
= 34098 820
imp 34099 89
imp 34097 34100
imp 34101 89
= 4665 820
imp 34103 89
imp 4663 34104
imp 34105 89
imp 14929 89
imp 21178 34107
imp 34108 89
imp 34106 34109
imp 34102 34110
all 34111
= 10328 965
imp 34113 89
imp 9280 34114
imp 34115 89
= 5458 965
imp 34117 89
imp 4941 34118
imp 34119 89
imp 21196 397
imp 34121 89
imp 34120 34122
imp 34116 34123
all 34124
all 34125
= 5428 998
imp 34127 89
imp 25235 34128
imp 34129 89
= 4962 998
imp 34131 89
imp 4960 34132
imp 34133 89
imp 34134 399
imp 34130 34135
all 34136
all 34137
all 34138
= 380 1713
imp 34140 89
imp 378 34141
imp 34142 89
= 390 1713
imp 34144 89
imp 388 34145
imp 34146 89
imp 34147 399
imp 34143 34148
all 34149
all 34150
all 34151
all 34152
spec 406 353 3959
spec 34153 142 34154
spec 34139 127 34155
spec 34126 5 34156
spec 34112 1 34157
spec 34093 17 34158
mp 34076 34159 3959
mp 34066 34160 3959
mp 2441 3959 3959
intro 34162
intro 34163
mp 34072 34161 34164
intro 34165
dne 34166
subst 34070 5 17 34167 3959
intro 34168
mp 378 3959 3959
mp 34058 34170 3959
intro 34171
mp 34066 34169 34172
mp 384 3959 34173
intro 34174
gen 34175
mp 34060 3959 34176
intro 34177
dne 34178
intro 34179
mp 34061 3959 3959
intro 34181
intro 34182
mp 34063 3959 34183
intro 34184
dne 34185
mp 34061 34180 34186
intro 34187
mp 2446 3959 3959
intro 34189
intro 34190
mp 34063 3959 34191
intro 34192
dne 34193
mp 2446 34188 34194
intro 34195
imp 1311 17721
imp 677 34064
imp 34198 89
imp 34197 34199
mp 34198 3959 3959
intro 34201
intro 34202
mp 34200 3959 34203
intro 34204
dne 34205
mp 677 34206 3959
mp 34064 34196 34207
intro 34208
mp 415 3959 3959
intro 34210
intro 34211
mp 417 3959 34212
intro 34213
dne 34214
mp 415 34209 34215
intro 34216
mp 412 3959 3959
intro 34218
intro 34219
mp 417 3959 34220
intro 34221
dne 34222
mp 412 34217 34223
intro 34224
mp 418 34225 3959
mp 34057 3959 34226
intro 34227
gen 34228
mp 420 34053 34229
intro 34230
dne 34231
intro 34232
intro 34233
intro 34234
gen 34235
gen 34236
gen 34237
gen 34238
mp 432 34046 34239
intro 34240
imp 5489 250
imp 14882 34242
spec 4056 183 4057
spec 34243 142 34244
spec 33378 17 33379
mp 5904 34246 17667
mp 14878 34245 34247
intro 34170
intro 34249
mp 383 3959 34250
intro 34251
dne 34252
mp 378 34248 34253
mp 8957 8958 34254
= 142 17
imp 395 89
imp 34256 34257
imp 34258 89
= 352 6
imp 34260 89
all 34261
imp 34262 89
* 208 142
+ 34264 127
= 34265 813
imp 34266 89
imp 34263 34267
imp 34268 89
* 208 17
+ 34270 5
= 34271 813
imp 34272 89
imp 188 34273
imp 34274 89
imp 27067 7483
imp 26940 34276
spec 229 142 3959
spec 34277 17 34278
+ 30435 17
= 34280 820
+ 58 142
= 34282 820
imp 34283 681
imp 34281 34284
imp 33471 34285
= 352 258
imp 34287 89
all 34288
imp 34289 89
+ 554 127
= 34291 965
+ 2152 353
= 34293 965
imp 34294 219
imp 34292 34295
imp 34290 34296
all 34297
= 3383 351
imp 34299 89
all 34300
imp 34301 89
+ 20517 142
= 34303 998
= 863 998
imp 34305 219
imp 34304 34306
imp 34302 34307
all 34308
all 34309
= 360 1915
= 363 1915
imp 34312 219
imp 34311 34313
imp 358 34314
all 34315
all 34316
all 34317
all 34318
spec 372 813 3959
spec 34319 1 34320
spec 28249 5 34321
spec 34310 127 34322
spec 34298 17 34323
spec 34286 142 34324
mp 188 34325 3959
mp 34272 34326 3959
mp 34266 34327 3959
mp 21251 34279 34328
= 3383 183
imp 34330 89
all 34331
imp 34332 89
+ 28391 142
= 34334 820
+ 58 17
= 34336 820
imp 34337 27067
imp 34335 34338
imp 34333 34339
= 4480 258
imp 34341 89
all 34342
imp 34343 89
+ 554 353
= 34345 965
+ 2152 127
= 34347 965
imp 34348 219
imp 34346 34349
imp 34344 34350
all 34351
= 10753 351
imp 34353 89
all 34354
imp 34355 89
+ 20517 813
= 34357 998
imp 34358 34306
imp 34356 34359
all 34360
all 34361
spec 28249 127 34321
spec 34362 5 34363
spec 34352 142 34364
spec 34340 17 34365
mp 34263 34366 3959
mp 34266 34367 3959
mp 34272 34368 3959
mp 21410 34329 34369
mp 34256 3959 34370
+ 34264 5
= 34265 34372
= 9831 42
imp 34374 34256
spec 28176 5 28177
spec 34375 34264 34376
= 34334 1
= 34280 34336
subst 2952 142 17 34370 28141
refl 34271
law 34381
subst 34379 17 142 34380 34382
= 1 34280
subst 34384 34271 813 3959 34382
subst 25544 34271 34372 34383 34385
subst 34378 813 34372 34386 3959
mp 34373 34377 34387
mp 395 34371 34388
intro 34389
intro 34390
mp 34272 3959 3959
intro 34392
intro 34393
mp 34274 3959 34394
intro 34395
dne 34396
mp 34272 34391 34397
intro 34398
mp 188 3959 3959
intro 34400
intro 34401
mp 34274 3959 34402
intro 34403
dne 34404
mp 188 34399 34405
intro 34406
+ 1564 17
= 34408 820
imp 34409 89
imp 4643 34410
imp 34411 89
subst 34412 353 208 3959 3959
mp 34275 34407 34413
intro 34414
mp 34266 3959 3959
intro 34416
intro 34417
mp 34268 3959 34418
intro 34419
dne 34420
mp 34266 34415 34421
intro 34422
mp 34263 3959 3959
intro 34424
intro 34425
mp 34268 3959 34426
intro 34427
dne 34428
mp 34263 34423 34429
intro 34430
+ 5321 142
= 34432 820
imp 34433 89
imp 33585 34434
imp 34435 89
subst 34436 353 208 3959 3959
mp 34269 34431 34437
mp 34259 3959 34438
intro 34439
gen 34440
mp 8953 34255 34441
intro 34442
dne 34443
intro 34444
intro 34445
gen 34446
gen 34447
gen 34448
gen 34449
gen 34450
gen 34451
mp 407 34241 34452
intro 34453
s 28180
+ 34455 1
= 34456 28180
imp 34457 89
all 34458
imp 34459 89
spec 196 360 3959
+ 28193 1
= 34462 28180
imp 34463 89
all 34464
imp 34465 89
= 34456 28193
imp 34467 89
all 34468
imp 34469 89
+ 20713 353
s 34471
+ 34472 1
+ 26060 142
= 34473 34474
imp 34475 89
all 34476
imp 34477 89
+ 34474 1
= 34479 5
imp 34480 89
all 34481
imp 34482 89
= 34473 5
imp 34484 89
all 34485
imp 34486 89
imp 34483 34487
imp 34478 34488
* 1759 142
+ 34490 813
s 34491
+ 34492 1
= 34493 17
imp 34494 89
all 34495
imp 34496 89
= 34493 5
imp 34498 89
all 34499
imp 34500 89
imp 123 34501
imp 34497 34502
all 34503
s 360
spec 140 34505 3959
spec 34504 363 34506
spec 34489 360 34507
+ 20257 354
+ 34509 1
= 34510 28193
imp 34511 89
all 34512
imp 34513 89
= 34456 34509
imp 34515 89
all 34516
imp 34517 89
+ 20713 1048
= 34473 34519
imp 34520 89
all 34521
imp 34522 89
+ 34519 1
= 34524 5
imp 34525 89
all 34526
imp 34527 89
imp 34528 34487
imp 34523 34529
+ 359 351
spec 34504 34531 34506
spec 34530 363 34532
+ 20257 351
+ 34534 1
= 34535 34509
imp 34536 89
all 34537
imp 34538 89
= 34456 34534
imp 34540 89
all 34541
imp 34542 89
+ 20713 354
= 34473 34544
imp 34545 89
all 34546
imp 34547 89
+ 34544 1
= 34549 5
imp 34550 89
all 34551
imp 34552 89
imp 34553 34487
imp 34548 34554
+ 359 258
spec 34504 34556 34506
spec 34555 34531 34557
= 34505 34556
= 34455 1
imp 34560 34487
spec 125 34505 3959
spec 34561 34556 34562
= 1 34534
addS 359 127
law 34565
refl 34556
law 34567
subst 34564 34556 34505 34566 34568
mp 34559 34563 34569
mp 34543 34558 34570
+ 20257 1
= 34572 20257
imp 34573 89
all 34574
imp 34575 89
+ 20713 1
= 34577 20713
imp 34578 89
all 34579
imp 34580 89
+ 20713 5
= 34549 34582
imp 34583 89
all 34584
imp 34585 89
imp 33585 34586
imp 34581 34587
+ 34490 1
= 34589 34490
imp 34590 89
all 34591
imp 34592 89
+ 34490 17
+ 34594 1
+ 34490 5
= 34595 34596
imp 34597 89
all 34598
imp 34599 89
imp 123 34600
imp 34593 34601
all 34602
+ 25616 1
= 34604 127
imp 34605 89
all 34606
imp 34607 89
+ 25616 17
+ 34609 1
= 34610 150
imp 34611 89
all 34612
imp 34613 89
imp 123 34614
imp 34608 34615
all 34616
all 34617
spec 159 359 3959
spec 34618 359 34619
spec 34603 258 34620
spec 34588 351 34621
spec 107 359 3959
mp 34576 34622 34623
mp 358 34624 3959
mp 34539 34571 34625
mp 34518 34533 34626
+ 1230 1
= 34628 28193
imp 34629 89
all 34630
imp 34631 89
= 34510 1230
imp 34633 89
all 34634
imp 34635 89
= 34524 26060
imp 34637 89
all 34638
imp 34639 89
= 26061 5
imp 34641 89
all 34642
imp 34643 89
imp 34644 34528
imp 34640 34645
+ 34490 1759
+ 34647 1
= 34648 17
imp 34649 89
all 34650
imp 34651 89
= 34648 5
imp 34653 89
all 34654
imp 34655 89
imp 123 34656
imp 34652 34657
all 34658
spec 140 34531 3959
spec 34659 362 34660
spec 34646 363 34661
* 354 183
+ 34663 1
= 34664 1230
imp 34665 89
all 34666
imp 34667 89
= 34510 34663
imp 34669 89
all 34670
imp 34671 89
* 1048 258
= 34524 34673
imp 34674 89
all 34675
imp 34676 89
+ 34673 1
= 34678 5
imp 34679 89
all 34680
imp 34681 89
imp 34682 34528
imp 34677 34683
* 351 6
spec 34659 34685 34660
spec 34684 362 34686
= 34531 34685
= 34509 1
imp 34689 34528
spec 125 34531 3959
spec 34690 34685 34691
= 1 34663
mulS 351 5
law 34694
refl 34685
law 34696
subst 34693 34685 34531 34695 34697
mp 34688 34692 34698
mp 34672 34687 34699
= 34678 1392
imp 34701 89
all 34702
imp 34703 89
imp 4643 34704
imp 12929 34705
= 10753 1759
imp 34707 89
all 34708
imp 34709 89
= 26069 1760
imp 34711 89
all 34712
imp 34713 89
imp 123 34714
imp 34710 34715
all 34716
= 10804 127
imp 34718 89
all 34719
imp 34720 89
* 2924 17
+ 34722 1
= 34723 163
imp 34724 89
all 34725
imp 34726 89
imp 123 34727
imp 34721 34728
all 34729
all 34730
spec 172 351 3959
spec 34731 351 34732
spec 34717 6 34733
spec 34706 1 34734
mp 12925 34735 12950
mp 201 34736 3959
mp 34668 34700 34737
mp 34636 34662 34738
= 363 363
spec 34630 17 3959
mp 34740 34741 28307
intro 34742
mp 34632 34739 34743
mp 34514 34627 34744
mp 34470 34508 34745
= 363 360
= 28193 1
imp 34748 34483
spec 125 363 3959
spec 34749 360 34750
= 1 28180
refl 360
law 34753
subst 34752 360 353 3959 34754
subst 34748 353 360 34755 3959
mp 34747 34751 34756
mp 34466 34746 34757
mp 34460 34461 34758
intro 34759
mp 201 34760 33654
intro 34761
dne 34762
intro 34763
intro 34764
intro 34765
gen 34766
gen 34767
gen 34768
gen 34769
gen 34770
gen 34771
mp 373 34454 34772
intro 34773
imp 3661 89
spec 224 5 30650
mp 219 34776 19665
spec 5915 1 5916
subst 3661 1 5 3959 5894
mp 119 34778 34779
mp 123 3959 34780
intro 34781
mp 34775 34777 34782
intro 34783
gen 34784
gen 34785
mp 350 34774 34786
intro 34787
imp 33967 89
imp 18060 89
all 34790
imp 34791 89
spec 34790 1 3959
imp 418 18060
imp 394 18085
all 34795
imp 5654 18111
all 34797
all 34798
spec 318 127 3959
spec 34799 17 34800
spec 34796 5 34801
spec 34794 1 34802
mp 285 34803 3959
mp 314 34793 34804
intro 34805
mp 34792 3959 34806
intro 34807
gen 34808
mp 287 3959 34809
intro 34810
dne 34811
mp 34789 3959 34812
intro 34813
gen 34814
mp 290 33291 34815
intro 34816
dne 34817
mp 345 3959 34818
intro 34819
imp 206 5914
+ 59 17
= 34822 17
imp 34823 89
all 34824
imp 34825 89
imp 34826 89
imp 201 34827
imp 34828 89
imp 250 34829
imp 34830 89
imp 34821 34831
imp 34832 89
spec 343 5 3959
intro 4001
mp 34821 3959 34835
mp 34830 34836 33359
intro 34837
mp 34833 34834 34838
intro 34839
mp 345 3959 34840
intro 34841
mp 207 34820 34842
intro 34843
dne 34844
gen 34845
gen 34846
mp 347 34788 34847
intro 34848
mp 297 3959 33391
mp 280 3959 33385
spec 305 5 3959
mp 282 34852 33848
intro 34853
mp 307 34851 34854
intro 34855
intro 34856
mp 311 34850 34857
intro 34858
intro 34859
gen 34860
gen 34861
gen 34862
gen 34863
mp 319 34849 34864
intro 34865
imp 17983 89
all 34867
imp 34868 89
imp 3885 89
all 34870
imp 34871 89
+ 2152 5
= 34873 142
imp 34874 89
all 34875
imp 34876 89
imp 34877 89
imp 4564 34878
imp 34879 89
imp 34880 89
all 34881
spec 275 1 3959
spec 274 17 34883
+ 20517 1
= 34885 353
imp 34886 89
imp 17650 34887
imp 34888 89
imp 34889 89
all 34890
imp 34891 89
imp 34892 89
all 34893
imp 34894 89
+ 359 1
= 34896 813
imp 34897 89
imp 30533 34898
imp 34899 89
imp 34900 89
all 34901
imp 34902 89
imp 34903 89
all 34904
imp 34905 89
spec 34904 1 3959
imp 862 34875
imp 34908 89
spec 34890 5 3959
mp 34874 28351 3959
intro 34911
mp 34909 34910 34912
intro 34913
mp 34892 34907 34914
intro 34915
mp 34906 3959 34916
intro 34917
gen 34918
mp 34876 3959 34919
intro 34920
dne 34921
intro 34922
mp 34877 3959 3959
intro 34924
intro 34925
mp 34879 3959 34926
intro 34927
dne 34928
mp 34877 34923 34929
intro 34930
mp 4564 3959 3959
intro 34932
intro 34933
mp 34879 3959 34934
intro 34935
dne 34936
mp 4564 34931 34937
intro 34938
mp 34880 34939 3959
mp 34895 3959 34940
intro 34941
gen 34942
mp 34882 34884 34943
intro 34944
dne 34945
subst 34872 208 5 32014 34946
mp 34869 3959 34947
intro 34948
gen 34949
mp 211 31997 34950
intro 34951
dne 34952
intro 34953
gen 34954
gen 34955
mp 294 34866 34956
intro 34957
= 264 183
imp 34959 89
all 34960
imp 34961 89
imp 34962 89
imp 262 34963
imp 34964 89
imp 34965 89
all 34966
imp 34967 89
imp 274 34968
all 34969
= 34873 0
imp 34971 89
all 34972
imp 34973 89
imp 34974 89
imp 4564 34975
imp 34976 89
imp 34977 89
all 34978
imp 34979 89
ind 274
+ 58 0
= 34982 0
imp 34983 89
all 34984
imp 34985 89
imp 34986 89
imp 256 34987
imp 34988 89
spec 34978 0 3959
* 208 0
+ 34991 0
= 34992 0
spec 34984 0 3959
* 6 0
+ 34995 0
= 34996 1
mul0 208
law 34998
add0 34991
law 35000
subst 34997 34991 0 34999 35001
mp 34993 34994 35002
intro 35003
mp 34986 32915 35004
intro 35005
mp 34989 34990 35006
intro 35007
mp 34980 34981 35008
+ 362 5
= 35010 258
imp 35011 89
all 35012
imp 35013 89
imp 35014 89
imp 17650 35015
imp 35016 89
imp 35017 89
all 35018
imp 35019 89
mp 268 3959 3959
intro 35021
intro 35022
mp 270 3959 35023
intro 35024
dne 35025
+ 20245 5
= 35027 351
imp 35028 89
all 35029
imp 35030 89
imp 35031 89
imp 30533 35032
imp 35033 89
imp 35034 89
all 35035
imp 35036 89
= 6 258
imp 35038 89
= 25176 351
imp 35040 89
all 35041
imp 35042 89
+ 362 183
= 35044 258
imp 35045 89
all 35046
imp 35047 89
imp 35048 89
imp 35043 35049
imp 35050 89
spec 35035 6 3959
imp 5523 89
= 25181 5
imp 35054 89
all 35055
imp 35056 89
imp 35053 35057
imp 4643 35058
spec 225 6 3959
spec 35059 258 35060
mp 27357 35061 3959
mp 35039 35062 3959
mp 35043 3959 35063
+ 263 6
= 35065 183
spec 35046 1 3959
+ 359 183
= 35068 1
s 264
s 28170
= 35071 208
refl 35070
law 35073
subst 35072 264 17 3959 35074
addS 263 5
law 35076
subst 35069 35070 183 35075 35077
mp 35066 35067 35078
intro 35079
mp 35048 35064 35080
intro 35081
mp 35051 35052 35082
intro 35083
mp 35037 3959 35084
intro 35085
+ 362 0
= 35087 258
imp 35088 89
all 35089
imp 35090 89
imp 35091 89
imp 14882 35092
imp 35093 89
spec 35035 0 3959
spec 256 127 3959
mp 14882 3959 35096
* 258 208
+ 35098 0
= 35099 183
spec 35089 208 3959
+ 34685 0
= 35102 1
+ 263 258
= 34531 1
+ 64 1
+ 64 183
= 35106 35107
= 1 351
subst 32988 6 258 3959 33459
subst 35109 258 6 35110 33732
+ 58 6
refl 35112
law 35113
subst 35108 6 258 35111 35114
subst 35105 35065 183 35078 35115
mulS 258 1
law 35117
add0 35098
law 35119
subst 35103 35098 35104 35118 35120
subst 35103 35104 183 35116 35121
mp 35100 35101 35122
intro 35123
mp 35091 35097 35124
intro 35125
mp 35094 35095 35126
intro 35127
mp 35037 3959 35128
intro 35129
mp 35039 35086 35130
intro 35131
dne 35132
mp 35037 3959 35133
intro 35134
gen 35135
mp 267 35026 35136
intro 35137
dne 35138
intro 35139
mp 270 3959 28335
intro 35141
dne 35142
mp 262 35140 35143
mp 35020 3959 35144
intro 35145
gen 35146
mp 273 3959 35147
intro 35148
dne 35149
intro 35150
gen 35151
mp 34970 35009 35152
gen 35153
mp 276 34958 35154
intro 35155
gen 33381
mp 257 35156 35157
intro 35158
spec 213 1 3959
mp 207 35160 13791
intro 35161
gen 35162
mp 252 35159 35163
intro 35164
imp 132 89
= 236 235
= 235 22542
imp 35168 17696
imp 31308 35169
= 22542 236
imp 35171 395
imp 1792 35172
all 35173
spec 241 5 3959
spec 35174 17 35175
spec 35170 1 35176
imp 32946 681
spec 221 17 3959
spec 35178 5 35179
mp 35166 35180 3959
mp 495 35177 35181
* 127 6
= 1 35183
refl 235
law 35185
subst 35184 235 236 3959 35186
mp 35167 35182 35187
subst 321 5 17 35188 4001
mp 37 3959 35189
intro 35190
= 22542 235
imp 35192 12819
imp 147 35193
* 142 208
= 35195 236
imp 35196 14024
imp 13821 35197
all 35198
spec 241 17 3959
spec 35199 5 35200
spec 35194 1 35201
mp 132 35202 3959
mp 237 35203 3959
mp 37 3959 35204
intro 35205
mp 35166 35191 35206
intro 35207
dne 35208
intro 35209
gen 35210
gen 35211
gen 35212
mp 245 35165 35213
intro 35214
= 32460 0
= 142 143
= 1 13648
refl 10523
law 35219
subst 35218 10523 127 18016 35220
subst 35217 0 1 6235 35221
subst 6401 128 17 3959 35222
intro 35223
= 35106 0
= 29586 0
imp 35226 206
spec 233 64 3959
spec 35227 1 35228
+ 12147 5
= 35230 1
= 1 32955
mulS 1 5
law 35233
refl 32460
law 35235
subst 35232 32460 35106 35234 35236
subst 35231 32460 0 3959 35237
mp 35225 35229 35238
mp 206 35224 35239
intro 35240
+ 35183 32460
+ 35183 0
= 35242 35243
+ 1 32955
= 35245 7271
= 32955 0
imp 35246 35247
+ 1 32960
= 35249 13
= 32960 5
imp 35250 35251
all 35252
spec 46 32460 3959
spec 35253 0 35254
spec 35248 35183 35255
* 142 183
+ 35257 32955
= 35258 1
* 128 6
* 5430 183
= 35261 1
+ 35257 0
= 1 35263
add0 35183
law 35265
refl 35243
law 35267
subst 35264 35243 35183 35266 35268
= 1 35257
refl 35183
law 35271
subst 35270 35183 466 3959 35272
subst 33810 35183 35243 35269 35273
* 1 183
= 35261 35275
refl 35260
law 35277
subst 35276 128 17 3959 35278
subst 35262 466 35243 35274 35279
+ 12157 127
+ 64 35281
+ 1 35282
= 1 35261
* 3450 3998
* 11135 4006
= 35286 1
+ 1 64
+ 35288 35281
+ 31552 1
+ 5 29586
= 35290 35291
spec 22 64 8343
spec 35292 35281 35293
* 1 3998
* 127 3998
+ 35295 35296
* 5 4006
* 142 4006
+ 35298 35299
= 35300 1
+ 35288 35296
+ 31552 35299
= 35303 35290
= 35299 1
+ 127 12157
spec 9832 12157 9833
+ 10423 163
+ 17067 161
= 35309 1
+ 127 163
+ 142 161
= 35312 143
refl 35311
law 35314
subst 35313 163 12157 22571 35315
= 35309 26002
spec 53 127 3959
refl 35308
law 35319
subst 35317 10423 127 35318 35320
subst 35310 35311 35306 35316 35321
* 142 246
+ 17067 1269
= 35323 35324
spec 31619 51 31620
spec 35325 5 35326
subst 35305 35308 35306 35322 35327
subst 35305 35306 35281 35307 35328
refl 35302
law 35330
subst 35304 35296 35281 35329 35331
+ 1 35299
= 35300 35333
= 35298 1
+ 52 64
+ 28996 12147
= 35337 33714
refl 35336
law 35339
subst 35338 52 1 29056 35340
spec 29063 5 29064
subst 35335 35336 35288 35341 35342
refl 35297
law 35344
subst 35334 35295 35288 35343 35345
subst 35301 35302 35289 35332 35346
* 11135 1
+ 59 1269
= 35348 35349
spec 79 127 29074
spec 35350 3998 35351
subst 35287 35297 35289 35347 35352
subst 35287 35289 35283 35294 35353
* 3450 6
* 11135 183
= 35356 35348
refl 35355
law 35358
subst 35357 6 3998 5560 35359
spec 9832 1 9833
subst 35276 128 3450 35361 35278
subst 35262 35355 35285 35360 35362
subst 35262 35285 35283 35354 35363
subst 35284 35260 35283 35364 35278
+ 35281 35288
+ 2512 142
+ 35367 31552
= 35368 1
+ 64 127
+ 1 35370
+ 12157 35371
+ 12147 142
+ 5 35373
+ 2512 35374
= 35375 1
+ 12157 35370
+ 1 35377
+ 2512 35373
+ 5 35379
= 35380 8
+ 2512 29586
+ 12147 25852
= 35382 35383
spec 31723 64 31724
spec 35384 127 35385
refl 35378
law 35387
subst 35381 35377 35282 35386 35388
spec 31723 1 31724
spec 30802 35370 35390
subst 35376 35378 35283 35389 35391
+ 127 35288
+ 12157 35393
+ 142 31552
+ 2512 35395
= 35396 25852
= 35395 1
+ 127 64
+ 1 35399
+ 142 12147
+ 5 35401
= 35402 8
spec 9832 64 9833
refl 35400
law 35405
subst 35403 35399 35370 35404 35406
spec 10556 64 29363
subst 35398 35400 35371 35407 35408
refl 35394
law 35410
subst 35397 35393 35371 35409 35411
+ 35367 1
+ 2512 143
= 35413 35414
+ 1171 5
+ 35416 1
= 35417 31719
all 35418
spec 23 12157 3959
spec 35419 127 35420
spec 35415 35288 35421
subst 35369 35394 35372 35412 35422
subst 35369 35372 35283 35392 35423
+ 35281 32460
+ 35367 32955
= 35426 35413
= 32955 1
= 32955 59
subst 35429 6 3998 5560 35236
subst 35428 35295 35288 35343 35430
refl 35425
law 35432
subst 35427 32460 35288 35431 35433
= 35258 35245
= 35257 1
= 35257 1269
subst 35437 6 3998 5560 35272
subst 35436 35296 35281 35329 35438
refl 35242
law 35440
subst 35435 35183 35281 35439 35441
subst 35259 35425 35366 35434 35442
subst 35259 35366 35283 35424 35443
subst 35259 35283 35260 35365 35444
subst 35259 35260 35243 35280 35445
mp 35244 35256 35446
mp 35216 35241 35447
mp 12819 3959 35448
intro 35449
gen 35450
mp 131 3959 35451
intro 35452
dne 35453
intro 35454
intro 35455
gen 35456
gen 35457
gen 35458
mp 242 35215 35459
intro 35460
+ 5 208
= 35462 0
= 208 0
imp 35463 35464
imp 232 35465
all 35466
= 7271 0
imp 35468 1877
ind 232
mp 35469 35470 14103
= 9 0
nz 8
law 35473
s 18
= 35475 1
+ 17 6
= 1 35477
addS 5 1
law 35479
refl 35462
law 35481
subst 35478 35462 9 35480 35482
subst 35476 35462 0 3959 35483
mp 35472 35474 35484
intro 35485
dne 35486
intro 35487
intro 35488
gen 35489
mp 35467 35471 35490
gen 35491
mp 234 35461 35492
intro 35493
spec 5492 1 5493
spec 4645 5 35495
spec 25449 1 25450
mp 123 35497 3959
mp 202 35498 3959
mp 201 35496 35499
mp 219 35500 3959
mp 26261 26262 35501
intro 35502
dne 35503
intro 35504
intro 35505
gen 35506
gen 35507
mp 230 35494 35508
intro 35509
mp 207 35160 3959
spec 451 1 3959
+ 351 5
= 35513 1
= 1 148
refl 150
law 35516
subst 35515 150 17 3959 35517
subst 296 17 150 35518 5316
= 35513 143
+ 51 3450
+ 127 208
+ 142 6
= 1 35523
= 35523 1
+ 142 3998
= 35526 1
+ 51 5430
= 35528 246
refl 10552
law 35530
subst 35529 128 3450 35361 35531
spec 9775 1 9780
subst 35527 10552 35521 35532 35533
= 35523 143
refl 35522
law 35536
subst 35535 208 246 24476 35537
subst 35525 10551 35521 35534 35538
subst 35524 35522 35521 35539 35537
+ 9809 1
+ 9771 5
= 35542 1
+ 9771 1
= 35544 9774
spec 10405 127 10406
spec 35545 1 35546
subst 35543 10552 35521 35532 35547
= 35513 13
refl 374
law 35550
subst 35549 258 9809 26028 35551
subst 35514 35541 35521 35548 35552
subst 35514 35521 35522 35540 35553
subst 35520 208 5 32014 35554
subst 35514 150 17 35519 35555
mp 4636 35512 35556
intro 35557
mp 453 3959 35558
intro 35559
gen 35560
mp 211 35511 35561
intro 35562
dne 35563
mp 4639 3959 35564
intro 35565
= 127 128
subst 35567 0 1 6235 23083
subst 14929 25 5 3959 35568
mp 37 3959 35569
intro 35570
dne 35571
mp 4639 3959 35572
intro 35573
mp 207 35566 35574
intro 35575
dne 35576
mp 4639 3959 35577
intro 35578
gen 35579
mp 122 3959 35580
intro 35581
dne 35582
intro 35583
intro 35584
gen 35585
gen 35586
mp 226 35510 35587
intro 35588
imp 201 89
= 8 183
imp 35591 89
all 35592
imp 35593 89
imp 35590 35594
all 35595
imp 221 35596
all 35597
imp 112 89
imp 35599 2278
all 35600
ind 221
mp 112 3959 4651
intro 35603
dne 35604
intro 35605
gen 35606
mp 35601 35602 35607
spec 190 1 3959
spec 189 17 35609
spec 35178 1 3959
imp 911 34263
spec 190 17 3959
spec 35612 1 35613
mp 136 35614 3959
subst 5489 208 5 32014 35615
mp 4639 3959 35616
intro 35617
mp 627 35611 35618
mp 619 35610 35619
subst 32942 208 5 32014 35620
mp 17566 3959 35621
intro 35622
gen 35623
mp 211 35511 35624
intro 35625
dne 35626
mp 35594 3959 35627
intro 35628
spec 112 6 3959
subst 32875 0 1 6235 35630
mp 35594 3959 35631
intro 35632
mp 207 35629 35633
intro 35634
dne 35635
intro 35636
gen 35637
intro 35638
gen 35639
mp 35598 35608 35640
mp 222 35589 35641
intro 35642
imp 35464 89
= 6 208
imp 35645 89
all 35646
imp 35647 89
imp 35644 35648
imp 213 35649
all 35650
= 0 208
imp 35652 89
all 35653
imp 35654 89
imp 1886 35655
ind 213
dne 21712
intro 35658
mp 35656 35657 35659
= 208 208
spec 35646 1 3959
refl 208
law 35663
mp 35661 35662 35664
intro 35665
intro 35666
intro 35667
gen 35668
mp 35651 35660 35669
mp 214 35643 35670
intro 35671
mp 201 35496 3959
spec 124 5 6128
subst 321 5 1 3959 4001
mp 3661 35674 35675
mp 219 35673 35676
mp 26261 26262 35677
intro 35678
intro 35679
gen 35680
gen 35681
mp 205 35672 35682
intro 35683
nz 1
law 35685
= 35462 5536
+ 1 6
= 35688 7271
= 6 0
imp 35689 35690
= 7216 13
= 183 5
imp 35692 35693
all 35694
spec 46 208 3959
spec 35695 0 35696
spec 35691 5 35697
= 35477 1
= 1 5538
refl 5536
law 35701
subst 35700 5536 5 5542 35702
subst 31318 5 5536 35703 3959
+ 17 3998
= 35705 1
spec 8330 1 8336
subst 35706 8318 31315 31325 35707
= 35477 25
subst 35709 208 246 24476 35482
subst 35699 8317 31315 35708 35710
subst 35699 31315 7 31336 35711
subst 35699 7 5536 35704 35712
mp 35687 35698 35713
mp 35464 35686 35714
mp 89 3959 35715
intro 35716
gen 35717
mp 194 3959 35718
intro 35719
dne 35720
intro 35721
gen 35722
mp 197 35684 35723
intro 35724
spec 33469 1 3959
= 33906 208
= 1 150
refl 25
law 35729
subst 35728 25 5 3959 35730
subst 321 5 25 35731 4001
= 33906 1
+ 51 42
s 25
= 1 33907
= 33907 1
+ 42 51
+ 6306 51
= 35739 1
+ 1 4006
spec 8319 17 8321
+ 1 5533
+ 5 9595
= 35744 8
refl 35743
law 35746
subst 35745 5533 4006 10520 35747
+ 6306 1
= 35749 8332
spec 22 17 8343
spec 35750 51 35751
subst 35740 35743 35741 35748 35752
subst 35740 35741 35734 35742 35753
s 42
= 1 35739
+ 42 0
s 35757
+ 6306 0
s 35759
= 35760 208
add0 42
law 35762
refl 35758
law 35764
subst 35761 35757 42 35763 35765
addS 42 0
law 35767
subst 35740 35758 35755 35766 35768
refl 35738
law 35770
subst 35756 35738 35755 35769 35771
= 33907 208
refl 35735
law 35774
subst 35773 25 42 18997 35775
subst 35737 35755 35738 35772 35776
subst 35737 35738 35734 35754 35777
subst 35736 35735 35734 35778 35775
+ 9809 5
= 35780 1
+ 51 150
= 35782 246
refl 8329
law 35784
subst 35783 25 42 18997 35785
= 35541 10552
spec 10405 17 10406
spec 35787 1 35788
subst 35781 8329 35734 35786 35789
= 33906 13
refl 184
law 35792
subst 35791 183 4006 10537 35793
subst 35733 31326 35734 35790 35794
subst 35733 35734 35735 35779 35795
subst 35727 25 5 35732 35796
mp 185 35726 35797
intro 35798
mp 33471 3959 35799
intro 35800
gen 35801
mp 122 3959 35802
intro 35803
dne 35804
intro 35805
gen 35806
gen 35807
mp 191 35725 35808
intro 35809
spec 145 1 3959
+ 128 5
= 35812 18
= 10605 128
= 5430 127
imp 35814 35815
= 26885 8
= 26884 5
imp 35817 35818
all 35819
spec 40 128 3959
spec 35820 17 35821
spec 35816 5 35822
+ 5430 17
= 35824 1
+ 1 6306
+ 148 5
= 1 35827
= 35827 1
+ 6399 5
= 35830 1
+ 5 3450
spec 32 127 8427
+ 17 5430
= 35834 25
refl 8332
law 35836
subst 35835 128 3450 35361 35837
+ 6399 1
+ 17 143
= 35839 35840
spec 8407 127 8408
spec 35841 1 35842
subst 35831 8332 35832 35838 35843
subst 35831 35832 35826 35833 35844
= 35827 13
refl 174
law 35847
subst 35846 150 6306 19270 35848
subst 35829 35749 35826 35845 35849
subst 35828 174 35826 35850 35848
+ 3450 5
+ 11135 17
= 35853 1
+ 1 150
+ 5 148
= 35856 8
refl 35855
law 35858
subst 35857 150 6306 19270 35859
+ 11135 1
= 35861 10555
spec 22 127 8343
spec 35862 5 35863
subst 35854 35855 35826 35860 35864
= 35824 42
refl 35812
law 35867
subst 35866 128 3450 35361 35868
subst 35825 35852 35826 35865 35869
subst 35825 35826 174 35851 35870
subst 35825 174 18 3959 35871
mp 35813 35823 35872
mp 129 35811 35873
intro 35874
mp 147 3959 35875
intro 35876
gen 35877
mp 177 3959 35878
intro 35879
dne 35880
intro 35881
gen 35882
gen 35883
gen 35884
mp 182 35810 35885
intro 35886
= 25935 161
imp 35888 89
all 35889
imp 35890 89
= 25947 1628
imp 35892 89
all 35893
imp 35894 89
+ 12157 1269
+ 1628 35896
= 35897 161
spec 35893 35896 3959
+ 2512 64
+ 6991 35900
= 35901 1564
= 1 10643
refl 780
law 35904
subst 35903 780 142 3959 35905
subst 2952 142 780 35906 28141
* 10643 5
+ 2512 35908
+ 6991 35909
* 10643 1
= 35910 35911
= 1 5430
refl 128
law 35914
subst 35913 128 17 3959 35915
subst 296 17 128 35916 5316
= 35910 1
+ 12157 1171
+ 5321 35919
+ 64 35920
* 780 128
* 10643 5430
= 1 35923
= 35923 1
* 7488 3450
* 7712 11135
= 35927 1
+ 64 12157
+ 5321 1171
+ 35929 35930
+ 12147 2512
+ 1494 3410
+ 35932 35933
= 35934 1
+ 12157 35930
+ 64 35936
+ 2512 35933
+ 12147 35938
= 35939 29586
+ 2512 5327
+ 1494 25852
= 35941 35942
spec 31723 5321 31724
spec 35943 1171 35944
refl 35937
law 35946
subst 35940 35936 35920 35945 35947
+ 35932 1
= 35949 35383
spec 29696 12157 29697
spec 35950 35930 35951
subst 35935 35937 35921 35948 35952
* 5 3450
* 353 3450
+ 35954 35955
* 17 11135
* 813 11135
+ 35957 35958
= 35959 1
+ 35929 35955
+ 35932 35958
= 35962 35949
= 35958 1
+ 1746 1628
+ 4664 6991
= 35966 1
+ 5321 1628
+ 1494 6991
= 35969 5327
spec 5330 127 5331
refl 35968
law 35972
subst 35970 1628 1171 35971 35973
+ 1 6991
= 35966 35975
refl 35965
law 35977
subst 35976 1746 5321 5338 35978
subst 35967 35968 35930 35974 35979
spec 5346 127 5353
subst 35964 35965 35930 35980 35981
refl 35961
law 35983
subst 35963 35955 35930 35982 35984
+ 1 35958
= 35959 35986
= 35957 1
+ 59 12157
+ 69 2512
= 35990 25853
refl 35989
law 35992
subst 35991 59 64 12172 35993
spec 29012 1 29013
spec 72 127 35995
subst 35988 35989 35929 35994 35996
refl 35956
law 35998
subst 35987 35954 35929 35997 35999
subst 35960 35961 35931 35985 36000
* 7712 1
+ 70 1958
= 36002 36003
* 150 1
+ 302 59
= 36005 36006
all 36007
spec 80 5 3959
spec 36008 353 36009
spec 36004 3450 36010
subst 35928 35956 35931 36001 36011
subst 35928 35931 35921 35953 36012
* 7488 128
* 7712 5430
= 36015 36002
refl 36014
law 36017
subst 36016 128 3450 35361 36018
* 1 5430
= 35923 36020
spec 8353 5 8354
refl 35922
law 36023
subst 36021 780 7488 36022 36024
subst 35925 36014 35926 36019 36025
subst 35925 35926 35921 36013 36026
subst 35924 35922 35921 36027 36024
+ 5321 12157
+ 64 36029
+ 1171 36030
+ 1494 2512
+ 12147 36032
+ 3410 36033
= 36034 1
+ 1171 36029
+ 64 36036
+ 3410 36032
+ 12147 36038
= 36039 29586
= 36038 1
+ 1171 12157
+ 5321 36042
+ 3410 2512
+ 1494 36044
= 36045 5327
+ 3410 1
+ 1 3410
= 36047 36048
spec 15 1171 3959
spec 36049 12157 36050
refl 36043
law 36052
subst 36046 36042 35919 36051 36053
+ 3410 5327
+ 1494 36047
= 36055 36056
+ 11139 8
+ 11139 1
+ 5 36059
= 36058 36060
all 36061
spec 34 1171 3959
spec 36062 5321 36063
spec 36057 12157 36064
subst 36041 36043 35920 36054 36065
refl 36037
law 36067
subst 36040 36036 35920 36066 36068
+ 3410 29586
+ 12147 36047
= 36070 36071
spec 36062 64 36063
spec 36072 36029 36073
subst 36035 36037 35921 36069 36074
* 780 1
+ 12157 36076
+ 1171 36077
+ 3410 35909
= 36079 36047
= 35909 1
+ 64 5321
+ 12157 36082
+ 12147 1494
+ 2512 36084
= 36085 1
+ 12157 5321
+ 64 36087
+ 2512 1494
+ 12147 36089
= 36090 29586
spec 25854 5321 25855
refl 36088
law 36093
subst 36091 36087 36029 36092 36094
spec 35384 5321 35385
subst 36086 36088 36030 36095 36096
= 35909 25852
= 35908 1
* 7488 1
* 7712 5
= 36101 1
+ 59 1746
+ 69 4664
= 36104 1
+ 64 1746
+ 12147 4664
= 36107 29586
refl 36106
law 36109
subst 36108 1746 5321 5338 36110
= 36104 19685
refl 36103
law 36113
subst 36112 59 64 12172 36114
subst 36105 36106 36082 36111 36115
spec 36004 1 36010
subst 36102 36103 36082 36116 36117
= 35908 64
refl 36076
law 36120
subst 36119 780 7488 36022 36121
subst 36099 36100 36082 36118 36122
refl 36077
law 36124
subst 36098 36076 36082 36123 36125
subst 36081 36083 36030 36097 36126
refl 36078
law 36128
subst 36080 36077 36030 36127 36129
+ 1 35909
= 35910 36131
+ 1628 36077
refl 36133
law 36134
subst 36132 1628 1171 35971 36135
subst 35918 36078 36031 36130 36136
subst 35918 36031 35921 36075 36137
subst 35918 35921 35922 36028 36138
subst 35912 128 17 35917 36139
subst 35902 780 142 35907 36140
mp 35898 35899 36141
intro 36142
mp 35895 3959 36143
intro 36144
gen 36145
mp 131 3959 36146
intro 36147
dne 36148
mp 35891 3959 36149
intro 36150
gen 36151
mp 146 3959 36152
intro 36153
dne 36154
intro 36155
intro 36156
gen 36157
gen 36158
gen 36159
gen 36160
mp 173 35887 36161
intro 36162
+ 14161 1
= 36164 148
imp 36165 89
all 36166
imp 36167 89
+ 1631 1
= 36169 14161
imp 36170 89
all 36171
imp 36172 89
+ 14161 8
= 36174 148
spec 36171 8 3959
+ 1631 18
= 36177 3450
+ 10643 1
= 36177 36179
= 36177 1
+ 5 23296
+ 1 36182
+ 780 128
+ 10643 5430
= 1 36185
= 36185 1
+ 7488 3450
+ 7712 11135
= 36189 1
+ 1 23296
+ 5 36191
spec 32 23296 8427
+ 353 3450
+ 5 36194
+ 813 11135
+ 17 36196
= 36197 25
= 36196 1
+ 1 14161
+ 5 1631
= 36201 8
spec 8353 127 8354
refl 36200
law 36204
subst 36202 14161 23296 36203 36205
+ 820 8
+ 5 2609
= 36207 36208
all 36209
spec 34 353 3959
spec 36210 1 36211
spec 9824 127 36212
subst 36199 36200 36191 36206 36213
refl 36195
law 36215
subst 36198 36194 36191 36214 36216
spec 8405 3450 8409
subst 36190 36195 36192 36217 36218
subst 36190 36192 36183 36193 36219
+ 7488 128
+ 7712 5430
= 36222 8403
refl 36221
law 36224
subst 36223 128 3450 35361 36225
+ 1 5430
= 36185 36227
refl 36184
law 36229
subst 36228 780 7488 36022 36230
subst 36187 36221 36188 36226 36231
subst 36187 36188 36183 36220 36232
subst 36186 36184 36183 36233 36230
+ 23296 13
+ 142 813
+ 36236 5318
= 36237 1
+ 127 8306
+ 142 8388
= 36240 1
+ 127 7488
+ 1 36242
+ 142 7712
+ 5 36244
= 36245 8
+ 142 25
= 36247 35840
spec 9778 5 9779
spec 36248 353 36249
refl 36243
law 36251
subst 36246 36242 36182 36250 36252
spec 10556 7488 29363
subst 36241 36243 36183 36253 36254
+ 353 13
+ 127 36256
+ 813 5318
+ 142 36258
= 36259 143
= 36258 1
+ 1 780
+ 5 10643
= 36263 8
refl 36262
law 36265
subst 36264 780 7488 36022 36266
spec 9824 5 36212
subst 36261 36262 8306 36267 36268
refl 36257
law 36270
subst 36260 36256 8306 36269 36271
+ 36236 1
+ 142 1907
= 36273 36274
spec 9796 353 9797
spec 36275 13 36276
subst 36238 36257 36239 36272 36277
subst 36238 36239 36183 36255 36278
+ 23296 8
+ 36236 18
= 36281 36273
refl 36280
law 36283
subst 36282 8 13 8380 36284
+ 1 18
= 36177 36286
refl 36174
law 36288
subst 36287 14161 23296 36203 36289
subst 36181 36280 36235 36285 36290
subst 36181 36235 36183 36279 36291
subst 36181 36183 36184 36234 36292
subst 36180 128 17 35917 36293
subst 36178 780 142 35907 36294
mp 36175 36176 36295
intro 36296
mp 36173 3959 36297
intro 36298
gen 36299
mp 131 3959 36300
intro 36301
dne 36302
mp 36168 3959 36303
intro 36304
gen 36305
mp 146 3959 36306
intro 36307
dne 36308
intro 36309
intro 36310
gen 36311
gen 36312
gen 36313
gen 36314
mp 160 36163 36315
intro 36316
= 10554 17
spec 21249 8 3959
+ 353 18
= 36320 1
= 36320 13
= 1 26884
subst 36323 5430 127 3959 27006
subst 2193 127 5430 36324 8303
+ 1 11135
+ 26884 5
= 1 36327
= 36327 1
+ 11187 5
= 36330 1
+ 5 9831
spec 32 142 8427
+ 17 780
= 36334 25
spec 9785 1 9786
refl 10555
law 36337
subst 36335 143 9831 36336 36338
+ 11187 1
+ 17 1807
= 36340 36341
spec 8407 142 8408
spec 36342 1 36343
subst 36331 10555 36332 36339 36344
subst 36331 36332 36326 36333 36345
= 36327 13
spec 9785 5 9786
refl 10605
law 36349
subst 36347 5430 11135 36348 36350
subst 36329 35861 36326 36346 36351
subst 36328 10605 36326 36352 36350
+ 142 13
+ 353 5318
= 36355 1
+ 5 26884
= 36357 8
refl 36227
law 36359
subst 36358 5430 11135 36348 36360
spec 9825 1 9826
spec 9777 5 36362
subst 36356 36227 36326 36361 36363
= 36320 1807
refl 10554
law 36366
subst 36365 8 13 8380 36367
subst 36321 36354 36326 36364 36368
subst 36321 36326 10605 36353 36369
subst 36322 5430 127 36325 36370
subst 36321 128 17 35917 36371
mp 36318 36319 36372
intro 36373
mp 21251 3959 36374
intro 36375
gen 36376
mp 131 3959 36377
intro 36378
dne 36379
mp 1792 3959 36380
intro 36381
gen 36382
mp 131 3959 36383
intro 36384
dne 36385
intro 36386
intro 36387
gen 36388
gen 36389
gen 36390
mp 141 36317 36391
intro 36392
= 5536 1
spec 121 0 3959
= 5538 1
subst 36396 5 1 3959 5542
mp 36394 36395 36397
intro 36398
intro 36399
gen 36400
gen 36401
mp 126 36393 36402
intro 36403
= 3522 208
spec 115 51 3959
= 1 6
subst 36407 208 246 24476 35664
subst 24457 246 208 36408 24455
mp 36405 36406 36409
intro 36410
gen 36411
mp 118 36404 36412
intro 36413
spec 110 1 3959
mp 3 36415 34025
intro 36416
gen 36417
mp 113 36414 36418
intro 36419
= 7271 1
spec 105 0 3959
mp 36421 36422 7280
intro 36423
gen 36424
mp 108 36420 36425
intro 36426
* 1 0
= 36428 0
spec 100 0 3959
mul0 1
law 36431
mp 36429 36430 36432
intro 36433
gen 36434
mp 103 36427 36435
intro 36436
spec 95 1 3959
mp 56 36438 11097
intro 36439
gen 36440
mp 98 36437 36441
intro 36442
spec 90 51 3959
mp 53 36444 29056
intro 36445
gen 36446
mp 93 36443 36447
intro 36448
* 69 208
* 17 236
= 36450 36451
imp 84 36452
all 36453
* 59 0
* 5 36428
= 36455 36456
ind 84
* 69 0
= 36459 1
= 7322 70
= 1 33344
refl 36428
law 36463
subst 36462 36428 0 36432 36464
refl 33344
law 36466
subst 36461 0 36428 36465 36467
= 1 7322
mul0 5
law 36470
subst 36469 33344 0 36471 36467
subst 3970 33344 36456 36468 36472
mul0 59
law 36474
subst 36460 0 36456 36473 36475
mp 36457 36458 36476
* 413 6
= 36478 1
+ 82 69
* 413 5
+ 36481 413
= 36482 1
+ 83 69
+ 31938 413
= 36485 1
+ 59 5
* 17 36487
+ 69 17
* 127 36489
= 36490 302
= 1 466
mulS 5 1
law 36493
refl 236
law 36495
subst 36492 236 36487 36494 36496
refl 36488
law 36498
subst 36491 36487 236 36497 36499
= 1 36490
* 127 281
+ 31938 302
= 36502 36503
spec 10437 59 10438
spec 36504 5 36505
subst 36501 36488 36484 36506 36499
subst 36486 36488 36451 36500 36507
= 36482 31127
refl 36480
law 36510
subst 36509 82 83 3959 36511
subst 36483 36484 36451 36508 36512
mulS 69 1
law 36514
subst 36479 36480 36451 36513 36515
intro 36516
gen 36517
mp 36454 36477 36518
gen 36519
gen 36520
mp 87 36449 36521
intro 36522
* 2707 5
= 36524 1
* 1 18
* 5 2707
= 36527 1
+ 1828 64
+ 12157 12147
= 36530 1
+ 70 64
+ 163 12147
= 36533 476
spec 66 1 3959
spec 65 5 36535
refl 36532
law 36537
subst 36534 64 59 36536 36538
= 36530 33714
spec 65 17 36535
refl 36529
law 36542
subst 36540 1828 70 36541 36543
subst 36531 36532 77 36539 36544
* 5 128
+ 12157 59
= 36546 36547
spec 73 17 29048
spec 36548 5 36549
subst 36528 36529 77 36545 36550
* 2707 1
* 1 2707
= 36552 36553
spec 66 18 3959
spec 36554 1 36555
subst 36525 36526 77 36551 36556
gen 36557
gen 36558
gen 36559
mp 81 36523 36560
intro 36561
* 17 35462
+ 69 235
= 36563 36564
imp 72 36565
all 36566
* 5 7271
+ 59 33344
= 36568 36569
ind 72
* 17 5536
= 36572 1
= 69 1
+ 59 0
+ 69 0
= 36576 281
refl 36575
law 36578
subst 36577 0 33344 36472 36579
= 1 36576
add0 59
law 36582
subst 36581 36575 59 36583 36579
subst 36574 36575 36569 36580 36584
= 36572 70
refl 36568
law 36587
subst 36586 7271 1 7280 36588
subst 36573 59 36569 36585 36589
mp 36570 36571 36590
* 127 35477
= 36592 1
* 17 9
* 127 35475
= 36595 1
+ 68 17
* 127 18
+ 36598 127
= 36599 1
+ 71 17
+ 413 163
+ 36602 127
= 36603 1
+ 70 17
+ 69 36605
+ 163 127
+ 413 36607
= 36608 414
mulS 17 1
law 36610
subst 35184 235 36605 36611 35186
refl 36606
law 36613
subst 36609 36605 235 36612 36614
+ 36602 1
+ 413 476
= 36616 36617
+ 13762 1
+ 379 8
= 36619 36620
all 36621
spec 23 69 3959
spec 36622 70 36623
spec 36618 17 36624
subst 36604 36606 36564 36615 36625
= 36599 3450
refl 36597
law 36628
subst 36627 68 71 3959 36629
subst 36600 36601 36564 36626 36630
mulS 17 8
law 36632
subst 36596 36597 36564 36631 36633
= 36592 302
refl 36563
law 36636
subst 36635 35462 9 35480 36637
subst 36593 36594 36564 36634 36638
intro 36639
gen 36640
mp 36567 36591 36641
gen 36642
gen 36643
mp 75 36562 36644
intro 36645
= 236 32787
imp 65 36647
all 36648
= 36428 48
ind 65
= 33344 1
subst 6255 48 0 6253 6257
subst 36652 0 48 36653 36432
mp 36650 36651 36654
= 466 1
= 36489 1
+ 64 5
= 1 26550
spec 62 1 3959
spec 61 5 36660
refl 32787
law 36662
subst 36659 32787 36658 36661 36663
= 36489 42
refl 36487
law 36666
subst 36665 59 64 3959 36667
subst 36657 36658 32787 36664 36668
subst 36656 36487 32787 36669 36494
intro 36670
gen 36671
mp 36649 36655 36672
gen 36673
mp 67 36646 36674
intro 36675
* 6 208
+ 236 208
= 36677 36678
imp 61 36679
all 36680
+ 36428 0
= 34991 36682
ind 61
= 34995 1
+ 33344 0
= 1 36686
add0 36428
law 36688
refl 36682
law 36690
subst 36687 36682 36428 36689 36691
subst 3970 36428 36682 36692 36465
subst 36685 0 36682 36693 34999
mp 36683 36684 36694
* 183 6
= 36696 1
+ 554 183
= 36698 1
+ 60 6
+ 69 5
+ 36701 183
= 36702 1
+ 60 5
s 36704
+ 36701 17
s 36706
= 36707 1
+ 36487 1
s 36709
+ 36489 5
s 36711
= 36712 1
+ 36487 208
+ 36489 6
= 36715 35688
refl 36714
law 36717
subst 36716 36487 236 36497 36718
= 1 36715
addS 36487 1
law 36721
subst 36720 36714 36710 36722 36718
subst 36713 36714 36678 36719 36723
= 36707 208
+ 36701 1
+ 281 5
= 36726 36727
+ 750 1
+ 414 5
= 36729 36730
all 36731
spec 29 59 3959
spec 36732 1 36733
spec 36728 5 36734
refl 36705
law 36736
subst 36725 36704 36709 36735 36737
subst 36708 36710 36678 36724 36738
addS 60 5
law 36740
subst 36703 36705 36678 36739 36741
= 36698 7216
subst 36743 58 60 3959 35114
subst 36699 36700 36678 36742 36744
mulS 6 1
law 36746
subst 36697 35112 36678 36745 36747
intro 36748
gen 36749
mp 36681 36695 36750
gen 36751
mp 63 36676 36752
intro 36753
* 51 208
= 36755 208
imp 56 36756
all 36757
* 51 0
= 36759 0
ind 56
mul0 51
law 36762
mp 36760 36761 36763
* 51 6
= 36765 1
+ 55 51
+ 520 51
= 36768 1
+ 55 0
s 36770
+ 520 0
s 36772
= 36773 1
subst 24469 55 1 3959 24471
= 36773 208
add0 55
law 36777
refl 36771
law 36779
subst 36776 36770 55 36778 36780
subst 36774 24444 208 36775 36781
addS 55 0
law 36783
subst 36769 36771 208 36782 36784
mulS 51 1
law 36786
subst 36766 36767 208 36785 36787
intro 36788
gen 36789
mp 36758 36764 36790
mp 57 36754 36791
intro 36792
= 28996 1
+ 36428 1
+ 33344 5
= 36796 1
= 36796 13
refl 36795
law 36799
subst 36798 36428 0 36432 36800
subst 36797 2 1 34025 36801
mulS 1 0
law 36803
subst 36794 36795 1 36802 36804
gen 36805
mp 54 36793 36806
intro 36807
* 0 208
= 36809 0
imp 49 36810
all 36811
* 0 0
= 36813 0
ind 49
mul0 0
law 36816
mp 36814 36815 36817
* 0 6
= 36819 1
+ 48 0
+ 6254 0
= 36822 1
add0 48
law 36824
subst 36823 48 0 3959 36825
mulS 0 1
law 36827
subst 36820 36821 0 36826 36828
intro 36829
gen 36830
mp 36812 36818 36831
mp 50 36808 36832
intro 36833
= 128 25
imp 36835 12819
= 143 8
imp 36837 14024
all 36838
spec 40 17 3959
spec 36839 5 36840
spec 36836 1 36841
= 150 1
= 6306 1
spec 14 5 24454
subst 36844 13 8 36845 3959
subst 36843 42 8 36846 18997
mp 36 36842 36847
intro 36848
gen 36849
gen 36850
gen 36851
mp 47 36834 36852
intro 36853
+ 17 208
= 36855 35462
imp 36856 37
imp 38 36857
all 36858
= 5536 7271
imp 36860 119
ind 38
subst 36396 7271 1 7280 3959
subst 396 5536 1 36863 35703
intro 36864
mp 36861 36862 36865
= 35735 9
inj 25 8
law 36868
+ 127 6
= 36870 1
subst 36871 35462 9 35480 3959
= 1 36870
addS 17 1
law 36874
refl 36855
law 36876
subst 36873 36855 35735 36875 36877
subst 35737 36855 9 36872 36878
mp 36867 36869 36879
mp 36 3959 36880
intro 36881
intro 36882
gen 36883
mp 36859 36866 36884
gen 36885
gen 36886
mp 41 36854 36887
intro 36888
+ 127 18
= 36890 1
+ 2707 5
= 36892 1
+ 19505 1
= 36894 29613
spec 8407 17 8408
spec 36895 1 36896
= 36892 13
spec 10518 5 10519
refl 19
law 36900
subst 36898 18 5318 36899 36901
subst 36893 8341 31 36897 36902
= 1 36892
+ 2707 1
= 36905 29612
spec 10607 5 10608
spec 36906 1 36907
subst 36904 19 20 36908 36901
subst 36891 19 31 36903 36909
gen 36910
gen 36911
gen 36912
mp 35 36889 36913
intro 36914
+ 17 13
+ 150 17
= 1 36917
spec 10607 1 10608
spec 8406 5 36919
refl 26
law 36921
subst 36918 26 36916 36920 36922
= 36890 128
refl 20
law 36925
subst 36924 8 13 8380 36926
subst 36891 36916 26 36923 36927
subst 36893 20 26 36928 36908
gen 36929
gen 36930
gen 36931
mp 30 36915 36932
intro 36933
+ 18 208
+ 17 35462
= 36935 36936
imp 21 36937
all 36938
+ 8 0
+ 5 7271
= 36940 36941
ind 21
+ 18 0
= 36944 1
= 18 25
subst 36946 1 7271 7283 14954
add0 8
law 36948
subst 36945 8 36941 36947 36949
mp 36942 36943 36950
+ 2707 6
= 36952 1
s 19
s 36892
= 36955 1
s 20
s 36890
= 36958 1
+ 17 9
+ 127 35475
= 36961 128
refl 36960
law 36963
subst 36962 9 35462 35483 36964
= 1 36961
addS 17 8
law 36967
subst 36966 36960 36957 36968 36964
subst 36959 36960 36936 36965 36969
= 36955 208
refl 36954
law 36972
subst 36971 19 20 3959 36973
subst 36956 36957 36936 36970 36974
addS 18 1
law 36976
subst 36953 36954 36936 36975 36977
intro 36978
gen 36979
mp 36939 36951 36980
gen 36981
gen 36982
mp 24 36934 36983
intro 36984
= 35462 31310
imp 14 36986
all 36987
= 7271 2
ind 14
= 1 19449
refl 2
law 36992
subst 36991 2 1 34025 36993
subst 36394 1 2 36994 7280
mp 36989 36990 36995
s 13
= 1 31313
spec 11 1 3959
spec 10 5 36999
subst 36998 31310 36997 37000 31342
= 35475 208
refl 9
law 37003
subst 37002 8 13 3959 37004
subst 35476 36997 31310 37001 37005
subst 35699 9 31310 37006 35480
intro 37007
gen 37008
mp 36988 36996 37009
gen 37010
mp 16 36985 37011
intro 37012
+ 6 208
s 35462
= 37014 37015
imp 10 37016
all 37017
+ 208 0
= 37019 24458
ind 10
+ 6 0
= 37022 1
subst 35645 1 7271 7283 35664
add0 208
law 37025
subst 37023 208 24458 37024 37026
mp 37020 37021 37027
+ 183 6
= 37029 1
s 7
s 31316
= 37032 1
s 9
s 35475
= 37035 208
refl 37034
law 37037
subst 37036 9 35462 35483 37038
= 37032 208
refl 37031
law 37041
subst 37040 7 9 3959 37042
subst 37033 37034 37015 37039 37043
addS 6 1
law 37045
subst 37030 37031 37015 37044 37046
intro 37047
gen 37048
mp 37018 37028 37049
gen 37050
mp 12 37013 37051
intro 37052
+ 0 208
= 37054 208
imp 3 37055
all 37056
+ 0 0
= 37058 0
ind 3
mp 37059 37060 14950
+ 0 6
= 37062 1
s 2
s 19449
= 37065 208
refl 37064
law 37067
subst 37066 2 1 3959 37068
addS 0 1
law 37070
subst 37063 37064 208 37069 37071
intro 37072
gen 37073
mp 37057 37061 37074
mp 4 37053 37075"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 10
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 9
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 7
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 4
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 2
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 9
theorem result21 : part21.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part21.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 10 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 9 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 7 result18
    (link Peanis.Theory.pa target part18.rest 4 result19
    (link Peanis.Theory.pa target part19.rest 2 result20
    (link Peanis.Theory.pa target part20.rest 9 result21 bodyOk))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → (((Nat.succ 0) + n4) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((((n4 * n5) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((n3 + n6) = n5) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)))))))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n3 = 0))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (((Nat.succ 0) + n4) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (((n4 * n5) + n6) = n1))))) → (∃ n6 : Nat, ((n3 + n6) = n5))))))))))))) :=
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
