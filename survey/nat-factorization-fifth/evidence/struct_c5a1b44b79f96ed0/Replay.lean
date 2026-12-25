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
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
* 1 5
s 26
= 4 27
imp 28 7
all 29
imp 30 7
* 3 27
+ 32 1
= 12 33
imp 34 7
all 35
imp 36 7
imp 37 7
imp 31 38
imp 39 7
s 12
+ 41 3
v n10
v n11
+ 44 1
* 43 45
= 42 46
imp 47 7
all 48
imp 49 7
s 5
+ 51 3
v n3
* 41 53
s 54
= 52 55
imp 56 7
all 57
imp 58 7
v n4
* 3 55
+ 61 5
= 60 62
imp 63 7
all 64
imp 65 7
imp 66 7
imp 59 67
imp 68 7
* 41 5
s 70
+ 71 3
s 41
* 73 53
s 74
= 72 75
imp 76 7
all 77
imp 78 7
* 3 75
+ 80 70
= 60 81
imp 82 7
all 83
imp 84 7
imp 85 7
imp 79 86
imp 87 7
imp 69 88
imp 50 89
all 90
all 91
v n7
s 93
+ 94 3
v n8
v n9
+ 97 1
* 96 98
s 99
* 100 5
s 101
= 95 102
imp 103 7
all 104
imp 105 7
* 3 102
+ 107 93
= 12 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 106 113
imp 114 7
imp 115 7
imp 92 116
imp 117 7
imp 118 7
imp 40 119
imp 120 7
imp 121 7
all 122
imp 123 7
imp 124 7
all 125
imp 126 7
v n6
= 4 128
imp 129 7
all 130
imp 131 7
= 11 93
imp 133 7
all 134
imp 135 7
= 3 128
imp 18 137
imp 136 138
all 139
imp 140 7
imp 132 141
imp 142 7
+ 93 3
= 144 1
imp 145 7
all 146
imp 147 7
= 60 0
imp 148 149
v n5
= 151 0
imp 152 149
= 42 43
imp 154 7
all 155
imp 156 7
v n12
* 5 158
s 159
+ 160 3
= 161 75
imp 162 7
all 163
imp 164 7
+ 80 159
= 60 166
imp 167 7
all 168
imp 169 7
imp 170 7
imp 165 171
imp 172 7
imp 69 173
imp 157 174
all 175
all 176
s 53
+ 178 3
s 96
* 180 5
s 181
= 179 182
imp 183 7
all 184
imp 185 7
* 3 182
+ 187 53
= 12 188
imp 189 7
all 190
imp 191 7
imp 192 7
imp 186 193
imp 194 7
imp 195 7
imp 177 196
imp 197 7
imp 198 7
imp 40 199
imp 200 7
imp 201 7
all 202
imp 203 7
imp 204 7
all 205
imp 206 7
* 3 5
= 208 128
imp 209 7
imp 207 210
imp 211 7
imp 212 7
all 213
imp 214 7
= 4 93
imp 216 7
all 217
imp 218 7
imp 152 7
* 93 3
= 221 5
imp 222 7
all 223
imp 224 7
imp 225 7
imp 220 226
imp 219 227
imp 228 7
imp 215 229
imp 230 7
imp 231 7
imp 153 232
imp 233 7
imp 234 7
imp 150 235
imp 236 7
imp 237 7
all 238
imp 239 7
imp 143 240
imp 143 7
= 53 0
imp 242 243
imp 244 7
imp 241 245
imp 246 7
* 43 44
= 42 248
imp 249 7
all 250
imp 251 7
imp 252 89
all 253
all 254
s 151
+ 256 3
* 96 97
s 258
* 259 5
s 260
= 257 261
imp 262 7
all 263
imp 264 7
* 3 261
+ 266 151
= 12 267
imp 268 7
all 269
imp 270 7
imp 271 7
imp 265 272
imp 273 7
imp 274 7
imp 255 275
imp 276 7
imp 277 7
imp 40 278
imp 279 7
imp 280 7
all 281
imp 282 7
imp 283 7
all 284
imp 285 7
= 12 0
imp 148 287
imp 243 287
= 42 96
imp 290 7
all 291
imp 292 7
imp 293 174
all 294
all 295
s 128
* 297 5
s 298
= 179 299
imp 300 7
all 301
imp 302 7
* 3 299
+ 304 53
= 12 305
imp 306 7
all 307
imp 308 7
imp 309 7
imp 303 310
imp 311 7
imp 312 7
imp 296 313
imp 314 7
imp 315 7
imp 40 316
imp 317 7
imp 318 7
all 319
imp 320 7
imp 321 7
all 322
imp 323 7
= 208 60
imp 325 7
imp 324 326
imp 327 7
imp 328 7
all 329
imp 330 7
imp 243 7
imp 332 226
imp 219 333
imp 334 7
imp 331 335
imp 336 7
imp 337 7
imp 289 338
imp 339 7
imp 340 7
imp 288 341
imp 342 7
imp 343 7
all 344
imp 345 7
imp 143 346
= 5 0
imp 242 348
imp 349 7
imp 347 350
imp 351 7
imp 148 348
+ 93 1
= 354 0
imp 355 348
= 42 93
imp 357 7
all 358
imp 359 7
imp 360 174
all 361
all 362
* 256 5
s 364
= 179 365
imp 366 7
all 367
imp 368 7
* 3 365
+ 370 53
= 12 371
imp 372 7
all 373
imp 374 7
imp 375 7
imp 369 376
imp 377 7
imp 378 7
imp 363 379
imp 380 7
imp 381 7
imp 40 382
imp 383 7
imp 384 7
all 385
imp 386 7
imp 387 7
all 388
imp 389 7
+ 96 1
= 208 391
imp 392 7
imp 390 393
imp 394 7
imp 395 7
all 396
imp 397 7
imp 355 7
imp 399 226
imp 219 400
imp 401 7
imp 398 402
imp 403 7
imp 404 7
imp 356 405
imp 406 7
imp 407 7
imp 353 408
imp 409 7
imp 410 7
all 411
imp 412 7
imp 143 413
= 3 0
imp 242 415
imp 416 7
imp 414 417
imp 418 7
+ 5 3
+ 420 1
= 53 421
imp 419 422
imp 352 423
imp 286 424
imp 247 425
imp 127 426
all 427
all 428
all 429
all 430
all 431
imp 25 432
all 433
all 434"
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
s 51
+ 253 1
* 51 5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 51
= 17 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
= 184 0
imp 270 89
all 271
imp 272 89
* 183 127
s 274
= 7 275
imp 276 89
all 277
imp 278 89
* 1 275
+ 280 5
= 142 281
imp 282 89
all 283
imp 284 89
imp 285 89
imp 279 286
imp 287 89
* 183 5
s 289
+ 290 1
s 183
* 292 127
s 293
= 291 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 289
= 142 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
imp 288 307
imp 273 308
all 309
all 310
imp 269 89
imp 311 312
imp 313 89
imp 314 89
imp 269 315
imp 316 89
imp 317 89
all 318
imp 319 89
imp 320 89
all 321
imp 322 89
= 246 6
imp 324 89
all 325
imp 326 89
all 327
= 246 17
imp 329 89
all 330
imp 331 89
= 246 69
imp 333 89
all 334
imp 335 89
imp 250 336
imp 332 337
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
imp 250 360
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
imp 250 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 250 378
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
* 275 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 279 411
imp 412 89
imp 413 288
all 414
all 415
all 416
all 417
imp 288 89
all 419
imp 420 89
all 421
all 422
all 423
* 5 5
* 5 425
s 426
= 58 427
imp 428 89
all 429
imp 430 89
imp 250 431
all 432
* 127 17
* 434 59
* 163 70
= 435 436
all 437
all 438
all 439
all 440
= 246 142
imp 442 89
all 443
imp 444 89
= 8 142
imp 446 89
all 447
imp 448 89
v n5
= 59 450
imp 451 89
all 452
imp 453 89
imp 449 454
imp 250 455
all 456
= 25 127
imp 458 89
all 459
imp 460 89
= 7 17
imp 462 89
all 463
imp 464 89
* 183 450
s 466
* 467 5
* 386 450
s 469
* 470 1
s 471
= 468 472
imp 473 89
all 474
imp 475 89
imp 476 89
all 477
imp 478 89
imp 465 479
imp 461 480
imp 457 481
imp 445 482
all 483
all 484
all 485
all 486
s 70
* 5 488
+ 489 1
* 17 490
s 491
s 69
* 493 488
= 492 494
all 495
all 496
all 497
= 59 127
imp 499 89
all 500
imp 501 89
imp 219 502
imp 250 503
all 504
= 7 127
imp 506 89
all 507
imp 508 89
* 6 142
s 510
* 511 1
* 386 142
s 513
* 514 17
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 509 520
all 521
imp 522 89
all 523
imp 524 89
imp 505 525
imp 332 526
all 527
all 528
s 391
+ 434 5
* 530 531
+ 17 532
* 1 531
+ 534 17
* 535 386
+ 536 5
= 533 537
all 538
all 539
all 540
all 541
= 184 514
imp 543 89
all 544
imp 545 89
* 1 514
+ 547 17
= 450 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
* 514 1
= 556 5
imp 557 89
all 558
imp 559 89
+ 450 5
= 561 548
imp 562 89
all 563
imp 564 89
imp 565 89
imp 546 566
imp 567 89
imp 560 568
imp 555 569
all 570
all 571
all 572
all 573
all 574
= 246 127
imp 576 89
all 577
imp 578 89
= 59 142
imp 580 89
all 581
imp 582 89
imp 367 583
imp 250 584
all 585
= 5 548
imp 587 89
all 588
imp 589 89
imp 590 89
imp 546 591
imp 592 89
= 184 450
imp 594 89
all 595
imp 596 89
v n6
* 183 598
s 599
= 7 600
imp 601 89
all 602
imp 603 89
v n7
* 1 600
+ 606 5
= 605 607
imp 608 89
all 609
imp 610 89
imp 611 89
imp 604 612
imp 613 89
= 127 607
imp 615 89
all 616
imp 617 89
imp 618 89
imp 604 619
imp 620 89
imp 614 621
imp 597 622
all 623
all 624
imp 625 89
imp 593 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 367 631
imp 586 632
imp 579 633
all 634
all 635
all 636
all 637
imp 288 449
all 639
all 640
all 641
all 642
imp 215 465
all 644
all 645
s 142
+ 647 1
s 450
= 648 649
imp 650 89
all 651
imp 652 89
* 647 5
+ 654 127
= 655 450
* 647 1
+ 657 17
= 658 450
imp 659 219
imp 656 660
imp 653 661
all 662
all 663
all 664
all 665
all 666
all 667
= 184 386
imp 669 89
all 670
imp 671 89
+ 391 17
= 673 142
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
= 392 142
imp 681 89
all 682
imp 683 89
imp 684 89
imp 390 685
imp 686 89
imp 687 119
imp 680 688
all 689
all 690
all 691
all 692
imp 288 413
all 694
all 695
all 696
all 697
= 7 514
imp 699 89
all 700
imp 701 89
+ 547 5
= 450 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
imp 710 119
imp 555 711
all 712
all 713
all 714
all 715
all 716
= 143 5
imp 718 89
all 719
imp 720 89
* 183 142
s 722
= 7 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 5
= 127 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
imp 614 736
imp 597 737
all 738
all 739
imp 740 89
all 741
imp 742 89
imp 721 743
imp 374 744
imp 250 745
all 746
all 747
all 748
all 749
+ 386 1
s 654
= 751 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 127
= 17 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
= 184 598
imp 766 89
all 767
imp 768 89
* 183 605
s 770
= 7 771
imp 772 89
all 773
imp 774 89
v n8
* 1 771
+ 777 5
= 776 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 775 783
imp 784 89
imp 785 288
imp 769 786
all 787
all 788
imp 789 89
imp 765 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
all 798
all 799
all 800
all 801
* 183 776
s 803
= 7 804
imp 805 89
all 806
imp 807 89
v n9
* 1 804
+ 810 5
= 809 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 808 816
imp 817 89
imp 818 614
imp 597 819
all 820
all 821
= 184 127
imp 823 89
all 824
imp 825 89
= 450 729
imp 827 89
all 828
imp 829 89
imp 830 89
imp 727 831
imp 832 89
imp 833 614
imp 826 834
imp 822 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
imp 769 308
all 844
all 845
imp 765 89
imp 846 847
imp 848 89
imp 849 89
imp 269 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
s 598
= 184 859
imp 860 89
all 861
imp 862 89
imp 863 308
all 864
all 865
* 647 127
s 867
+ 868 1
s 647
* 870 5
s 871
= 869 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 867
= 17 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
imp 885 89
imp 866 886
imp 887 89
imp 888 89
imp 269 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 858 897
all 898
all 899
imp 858 89
all 901
imp 902 89
all 903
* 5 450
s 905
+ 906 1
= 907 294
imp 908 89
all 909
imp 910 89
+ 299 905
= 142 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 911 917
imp 918 89
imp 288 919
imp 273 920
all 921
all 922
imp 923 312
imp 924 89
imp 925 89
imp 269 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
all 934
= 648 127
imp 936 89
all 937
imp 938 89
s 161
+ 940 1
= 941 163
imp 942 89
all 943
imp 944 89
imp 123 945
imp 332 946
imp 939 947
all 948
all 949
all 950
all 951
* 5 605
s 953
+ 954 1
= 955 294
imp 956 89
all 957
imp 958 89
+ 299 953
= 142 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 288 967
imp 769 968
all 969
all 970
imp 971 847
imp 972 89
imp 973 89
imp 269 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 863 968
all 983
all 984
* 127 450
s 986
+ 987 1
= 988 872
imp 989 89
all 990
imp 991 89
+ 877 986
= 17 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 992 998
imp 999 89
imp 1000 89
imp 985 1001
imp 1002 89
imp 1003 89
imp 269 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 982 1012
all 1013
all 1014
all 1015
= 143 51
imp 1017 89
all 1018
imp 1019 89
= 5 0
imp 1020 1021
= 17 0
imp 1023 1021
= 184 605
imp 1025 89
all 1026
imp 1027 89
* 5 809
s 1029
+ 1030 1
= 1031 294
imp 1032 89
all 1033
imp 1034 89
+ 299 1029
= 142 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1035 1041
imp 1042 89
imp 288 1043
imp 1028 1044
all 1045
all 1046
* 649 5
s 1048
= 751 1049
imp 1050 89
all 1051
imp 1052 89
* 1 1049
+ 1054 127
= 17 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1053 1060
imp 1061 89
imp 1062 89
imp 1047 1063
imp 1064 89
imp 1065 89
imp 269 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
= 64 127
imp 1075 89
imp 1074 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
= 254 142
imp 1082 89
all 1083
imp 1084 89
imp 1023 89
* 142 1
= 1087 5
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1086 1092
imp 1085 1093
imp 1094 89
imp 1081 1095
imp 1096 89
imp 1097 89
imp 1024 1098
imp 1099 89
imp 1100 89
imp 1022 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
all 1109
all 1110
= 254 17
imp 1112 89
all 1113
imp 1114 89
= 1 51
imp 1116 89
= 1 17
imp 1117 1118
imp 502 1119
all 1120
imp 1121 89
imp 1115 1122
imp 1123 89
= 128 51
imp 1125 89
all 1126
imp 1127 89
imp 1128 1021
= 127 0
imp 1130 1021
* 5 776
s 1132
+ 1133 1
= 1134 294
imp 1135 89
all 1136
imp 1137 89
+ 299 1132
= 142 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 288 1146
imp 1028 1147
all 1148
all 1149
imp 1150 1063
imp 1151 89
imp 1152 89
imp 269 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
= 64 142
imp 1162 89
imp 1161 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
= 254 127
imp 1169 89
all 1170
imp 1171 89
imp 1130 89
= 341 5
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1173 1178
imp 1172 1179
imp 1180 89
imp 1168 1181
imp 1182 89
imp 1183 89
imp 1131 1184
imp 1185 89
imp 1186 89
imp 1129 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1124 1192
imp 1124 89
imp 1194 206
imp 1195 89
imp 1193 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
all 1201
all 1202
= 184 776
imp 1204 89
all 1205
imp 1206 89
imp 1207 308
all 1208
all 1209
* 859 5
s 1211
= 751 1212
imp 1213 89
all 1214
imp 1215 89
* 1 1212
+ 1217 127
= 17 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1216 1223
imp 1224 89
imp 1225 89
imp 1210 1226
imp 1227 89
imp 1228 89
imp 269 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
= 1 127
imp 1117 1238
imp 583 1239
all 1240
imp 1241 89
imp 1172 1242
imp 1243 89
imp 1020 1023
imp 1021 1023
imp 1207 1044
all 1247
all 1248
imp 1249 1226
imp 1250 89
imp 1251 89
imp 269 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
= 64 17
imp 1261 89
imp 1260 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1021 89
imp 1268 1092
imp 1085 1269
imp 1270 89
imp 1267 1271
imp 1272 89
imp 1273 89
imp 1246 1274
imp 1275 89
imp 1276 89
imp 1245 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1244 1282
imp 1244 89
imp 1284 1021
imp 1285 89
imp 1283 1286
imp 1287 89
imp 1288 89
imp 1237 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
all 1297
all 1298
imp 982 89
all 1300
imp 1301 89
all 1302
all 1303
= 70 5
imp 1305 89
all 1306
imp 1307 89
imp 1308 1177
imp 345 1309
all 1310
all 1311
all 1312
* 5 598
s 1314
+ 1315 1
= 1316 294
imp 1317 89
all 1318
imp 1319 89
+ 299 1314
= 142 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1320 1326
imp 1327 89
imp 288 1328
imp 273 1329
all 1330
all 1331
= 751 256
imp 1333 89
all 1334
imp 1335 89
+ 261 127
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1336 1342
imp 1343 89
imp 1344 89
imp 1332 1345
imp 1346 89
imp 1347 89
imp 269 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 1116
all 1357
all 1358
= 751 872
imp 1360 89
all 1361
imp 1362 89
+ 877 127
= 17 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1363 1369
imp 1370 89
imp 1371 89
imp 985 1372
imp 1373 89
imp 1374 89
imp 269 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
* 1 127
= 5 1384
imp 1385 89
imp 1161 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1383 1391
all 1392
all 1393
all 1394
= 648 1049
imp 1396 89
all 1397
imp 1398 89
+ 1054 142
= 17 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1399 1405
imp 1406 89
imp 1407 89
imp 1150 1408
imp 1409 89
imp 1410 89
imp 269 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1161 119
imp 1419 1420
all 1421
all 1422
all 1423
all 1424
imp 769 1044
all 1426
all 1427
imp 1428 847
imp 1429 89
imp 1430 89
imp 269 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
+ 776 598
= 184 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 1044
all 1445
all 1446
* 450 127
s 1448
+ 1449 1
+ 598 142
s 1451
* 1452 5
s 1453
= 1450 1454
imp 1455 89
all 1456
imp 1457 89
* 1 1454
+ 1459 1448
= 17 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1458 1465
imp 1466 89
imp 1467 89
imp 1447 1468
imp 1469 89
imp 1470 89
imp 269 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1439 1479
all 1480
all 1481
imp 982 1482
all 1483
all 1484
all 1485
= 648 1212
imp 1487 89
all 1488
imp 1489 89
+ 1217 142
= 17 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1490 1496
imp 1497 89
imp 1498 89
imp 1249 1499
imp 1500 89
imp 1501 89
imp 269 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1074 1308
imp 1510 1511
imp 147 1512
all 1513
all 1514
all 1515
all 1516
all 1517
* 434 1
= 1519 163
imp 1520 89
all 1521
imp 1522 89
imp 1523 1308
imp 1086 1524
all 1525
all 1526
all 1527
= 254 450
imp 1529 89
all 1530
imp 1531 89
v n10
* 5 1533
s 1534
+ 1535 1
= 1536 294
imp 1537 89
all 1538
imp 1539 89
+ 299 1534
= 142 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1540 1546
imp 1547 89
imp 288 1548
imp 1028 1549
all 1550
all 1551
imp 1552 1063
imp 1553 89
imp 1554 89
imp 269 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 1075
all 1564
* 450 1
= 1566 5
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
= 184 809
imp 1572 89
all 1573
imp 1574 89
imp 1575 1549
all 1576
all 1577
s 605
* 1579 5
s 1580
= 751 1581
imp 1582 89
all 1583
imp 1584 89
* 1 1581
+ 1586 127
= 17 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1585 1592
imp 1593 89
imp 1594 89
imp 1578 1595
imp 1596 89
imp 1597 89
imp 269 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 583
all 1607
= 143 17
imp 1609 89
all 1610
imp 1611 89
imp 1608 1612
imp 1612 1608
imp 1614 89
imp 1613 1615
imp 1616 89
imp 1571 1617
imp 1565 1618
imp 1086 1619
imp 1532 1620
all 1621
all 1622
all 1623
all 1624
all 1625
+ 450 1
= 1627 51
imp 1628 89
all 1629
imp 1630 89
imp 1631 1023
imp 1130 1023
imp 1207 1549
all 1634
all 1635
imp 1636 1226
imp 1637 89
imp 1638 89
imp 269 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
* 1 17
= 1648 142
imp 1649 89
imp 1647 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
= 1566 17
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1173 1660
imp 1532 1661
imp 1662 89
imp 1655 1663
imp 1664 89
imp 1665 89
imp 1633 1666
imp 1667 89
imp 1668 89
imp 1632 1669
imp 1670 89
imp 1074 1075
imp 1671 1672
all 1673
all 1674
all 1675
all 1676
all 1677
all 1672
imp 1103 1679
all 1680
all 1681
all 1682
all 1683
imp 1103 1094
all 1685
all 1686
all 1687
all 1688
imp 1074 583
all 1690
imp 1103 1691
all 1692
all 1693
all 1694
all 1695
= 0 0
imp 1697 1021
= 64 0
imp 1699 89
imp 1161 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1697 89
imp 1706 1178
imp 1172 1707
imp 1708 89
imp 1705 1709
imp 1710 89
imp 1711 89
imp 1698 1712
imp 1713 89
imp 1714 89
imp 1129 1715
imp 1716 89
imp 1717 1021
all 1718
all 1719
all 1720
imp 1103 1022
all 1722
all 1723
all 1724
all 1725
+ 598 1
= 1727 51
imp 1728 89
all 1729
imp 1730 89
imp 1731 1130
= 142 0
imp 1733 1130
v n11
* 5 1735
s 1736
+ 1737 1
= 1738 294
imp 1739 89
all 1740
imp 1741 89
+ 299 1736
= 142 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1742 1748
imp 1749 89
imp 288 1750
imp 1575 1751
all 1752
all 1753
imp 1754 1595
imp 1755 89
imp 1756 89
imp 269 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
= 1384 450
imp 1766 89
imp 1765 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
= 254 598
imp 1773 89
all 1774
imp 1775 89
imp 1733 89
* 598 1
= 1778 127
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1777 1783
imp 1776 1784
imp 1785 89
imp 1772 1786
imp 1787 89
imp 1788 89
imp 1734 1789
imp 1790 89
imp 1791 89
imp 1732 1792
imp 1793 89
imp 1731 1021
imp 1733 1021
imp 1028 1751
all 1797
all 1798
imp 1799 1063
imp 1800 89
imp 1801 89
imp 269 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
= 64 450
imp 1811 89
imp 1810 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
= 1778 5
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1777 1822
imp 1776 1823
imp 1824 89
imp 1817 1825
imp 1826 89
imp 1827 89
imp 1796 1828
imp 1829 89
imp 1830 89
imp 1795 1831
imp 1832 89
= 127 5
imp 1833 1834
imp 1794 1835
all 1836
all 1837
all 1838
all 1839
all 1840
all 1841
imp 1833 89
all 1843
imp 1844 89
imp 1845 1118
all 1846
imp 1103 1847
all 1848
all 1849
all 1850
all 1851
imp 231 89
all 1853
imp 1854 89
imp 1855 206
all 1856
imp 371 371
imp 102 1858
all 1859
imp 1860 89
imp 92 1861
imp 1862 89
imp 1863 89
imp 102 1864
imp 1865 89
all 1866
+ 69 1
= 1868 127
imp 1869 89
imp 509 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 250 1878
all 1879
all 1880
imp 1023 1238
+ 341 5
= 1883 142
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 509 1888
imp 1889 89
imp 579 1890
imp 1891 89
imp 1882 1892
imp 1893 89
imp 1872 1894
all 1895
all 1896
all 1897
all 1898
imp 1021 1118
+ 70 5
= 1901 127
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 465 1906
imp 1907 89
imp 332 1908
imp 1909 89
imp 1900 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
all 1915
all 1916
imp 502 371
imp 583 1918
all 1919
imp 1920 89
imp 371 1921
imp 1922 89
imp 1923 89
imp 502 1924
imp 1925 89
imp 583 371
imp 502 1927
all 1928
imp 1929 89
imp 502 1930
imp 1931 89
imp 1932 89
imp 371 1933
imp 1934 89
imp 1926 1935
all 1936
all 1937
all 1938
= 341 18
imp 1940 89
all 1941
imp 1942 89
imp 1943 1177
imp 345 1944
all 1945
all 1946
all 1947
imp 1943 345
imp 1177 1949
all 1950
all 1951
all 1952
+ 17 163
+ 0 341
= 1954 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 1308
all 1963
all 1964
* 450 5
+ 142 1966
+ 127 1566
= 1967 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
+ 127 1966
+ 17 1566
= 1976 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
= 1967 1977
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1984 1991
imp 1975 1992
all 1993
all 1994
all 1995
all 1996
* 142 5
+ 127 1998
+ 17 1087
= 1999 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
+ 17 1998
+ 127 1087
= 2008 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2007 2016
all 2017
all 2018
all 2019
= 1087 127
imp 2021 89
all 2022
imp 2023 89
imp 2007 1984
imp 2024 2025
all 2026
all 2027
all 2028
all 2029
imp 1308 1962
all 2031
all 2032
imp 454 371
imp 583 2034
all 2035
imp 2036 89
imp 583 2037
imp 2038 89
imp 2039 89
imp 502 2040
imp 2041 89
imp 502 2034
all 2043
imp 2044 89
imp 583 2045
imp 2046 89
imp 2047 89
imp 371 2048
imp 2049 89
imp 2042 2050
imp 1975 2051
all 2052
all 2053
all 2054
all 2055
= 7 142
imp 2057 89
all 2058
imp 2059 89
+ 434 1
= 2061 142
imp 2062 89
imp 2060 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 579 2068
imp 2069 89
imp 1024 2070
imp 2071 89
imp 1872 2072
all 2073
all 2074
all 2075
all 2076
imp 1021 206
imp 332 1875
imp 2079 89
imp 2078 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
all 2085
all 2086
= 751 450
imp 2088 89
all 2089
imp 2090 89
* 142 127
+ 2092 17
= 2093 450
imp 2094 89
imp 2091 2095
imp 2096 89
= 7 450
imp 2098 89
all 2099
imp 2100 89
+ 1998 1
= 2102 450
imp 2103 89
imp 2101 2104
imp 2105 89
= 17 1
imp 2107 89
imp 1834 2108
imp 2109 89
imp 2106 2110
imp 2097 2111
all 2112
all 2113
all 2114
all 2115
all 2116
all 2117
imp 1894 1872
imp 2072 2119
imp 579 2120
all 2121
all 2122
all 2123
all 2124
imp 1894 1869
imp 2072 2126
all 2127
all 2128
all 2129
all 2130
+ 142 341
= 1954 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 1912 2139
all 2140
all 2141
all 2142
= 5 17
imp 1130 2144
= 184 142
imp 2146 89
all 2147
imp 2148 89
+ 1087 17
= 2150 127
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 2149 2155
imp 2156 89
imp 445 2157
imp 2158 89
imp 2145 2159
imp 2160 89
imp 454 1927
all 2162
imp 2163 89
imp 502 2164
imp 2165 89
imp 2166 89
imp 583 2167
imp 2168 89
imp 2050 2169
imp 2161 2170
all 2171
all 2172
all 2173
all 2174
imp 1926 89
all 2176
imp 2177 89
imp 461 2178
all 2179
all 2180
all 2181
all 2178
all 2183
imp 1308 1523
all 2185
all 2186
all 2187
= 341 450
imp 2189 89
all 2190
imp 2191 89
= 341 142
imp 2193 89
all 2194
imp 2195 89
= 59 598
imp 2197 89
all 2198
imp 2199 89
imp 454 583
imp 2200 2201
all 2202
imp 2203 89
imp 2196 2204
imp 2205 89
imp 2206 89
imp 2192 2207
imp 2208 89
* 17 450
= 59 2210
imp 2211 89
all 2212
imp 2213 89
* 17 142
= 59 2215
imp 2216 89
all 2217
imp 2218 89
* 17 127
= 59 2220
imp 2221 89
all 2222
imp 2223 89
imp 2219 2224
imp 2214 2225
imp 2209 2226
all 2227
all 2228
all 2229
all 2230
all 2231
imp 119 1308
all 2233
all 2234
imp 371 1116
imp 502 2236
all 2237
= 55 17
imp 2239 89
all 2240
imp 2241 89
= 59 51
imp 2243 89
all 2244
imp 2245 89
imp 371 2246
imp 502 2247
all 2248
imp 2249 89
imp 97 2250
imp 2251 89
imp 2252 89
imp 2242 2253
imp 2254 89
imp 2238 2255
all 2256
all 2257
imp 502 1116
imp 371 2259
all 2260
= 59 434
imp 2262 89
all 2263
imp 2264 89
imp 2265 502
imp 502 2265
imp 2267 89
imp 2266 2268
imp 2269 89
imp 2261 2270
all 2271
all 2272
all 2273
imp 583 1116
imp 371 2275
all 2276
imp 2265 371
imp 371 2265
imp 2279 89
imp 2278 2280
imp 2281 89
imp 2277 2282
all 2283
all 2284
all 2285
imp 345 89
imp 349 89
imp 1178 2288
imp 2287 2289
imp 1244 2290
all 2291
all 2292
all 2293
= 254 605
imp 2295 89
all 2296
imp 2297 89
= 59 776
imp 2299 89
all 2300
imp 2301 89
= 1 605
imp 1117 2303
imp 2302 2304
all 2305
imp 2306 89
imp 2298 2307
imp 2308 89
= 450 0
imp 2310 89
+ 605 1
= 2312 51
imp 2313 89
all 2314
imp 2315 89
imp 2316 1130
imp 2310 1130
v n12
* 5 2319
s 2320
+ 2321 1
= 2322 294
imp 2323 89
all 2324
imp 2325 89
+ 299 2320
= 142 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2326 2332
imp 2333 89
imp 288 2334
imp 1575 2335
all 2336
all 2337
imp 2338 1595
imp 2339 89
imp 2340 89
imp 269 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
= 1648 598
imp 2350 89
imp 2349 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
* 605 1
= 2357 17
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2311 2362
imp 2298 2363
imp 2364 89
imp 2356 2365
imp 2366 89
imp 2367 89
imp 2318 2368
imp 2369 89
imp 2370 89
imp 2317 2371
imp 2372 89
imp 2316 1023
imp 1733 1023
imp 1207 2335
all 2376
all 2377
imp 2378 1226
imp 2379 89
imp 2380 89
imp 269 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 1812
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
= 2357 5
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 1777 2399
imp 2298 2400
imp 2401 89
imp 2394 2402
imp 2403 89
imp 2404 89
imp 2375 2405
imp 2406 89
imp 2407 89
imp 2374 2408
imp 2409 89
+ 127 17
= 2411 0
imp 2316 2412
* 450 142
= 2414 0
imp 2415 2412
+ 809 776
= 184 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 2335
all 2422
all 2423
+ 605 598
s 2425
* 2426 5
s 2427
= 751 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 127
= 17 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
imp 2441 89
imp 2424 2442
imp 2443 89
imp 2444 89
imp 269 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
* 1 69
* 598 450
= 2454 2455
imp 2456 89
imp 2453 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2415 89
= 2357 69
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2463 2468
imp 2298 2469
imp 2470 89
imp 2462 2471
imp 2472 89
imp 2473 89
imp 2416 2474
imp 2475 89
imp 2476 89
imp 2413 2477
imp 2478 89
imp 2410 2479
imp 2373 2480
imp 1777 2481
imp 2311 2482
imp 2309 2483
all 2484
all 2485
all 2486
all 2487
all 2488
all 2489
all 2490
imp 2415 1130
= 64 2455
imp 2493 89
imp 2349 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2463 2399
imp 2298 2500
imp 2501 89
imp 2499 2502
imp 2503 89
imp 2504 89
imp 2492 2505
imp 2506 89
imp 2507 89
imp 2317 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2310 1023
= 64 598
imp 2515 89
imp 2389 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2311 2399
imp 2298 2522
imp 2523 89
imp 2521 2524
imp 2525 89
imp 2526 89
imp 2514 2527
imp 2528 89
imp 2529 89
imp 2374 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2316 1021
imp 1028 2335
all 2537
all 2538
imp 2539 1063
imp 2540 89
imp 2541 89
imp 269 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 1812
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 2402
imp 2556 89
imp 2557 89
imp 1796 2558
imp 2559 89
imp 2560 89
imp 2536 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
= 17 8
imp 2566 2567
imp 2535 2568
imp 2513 2569
all 2570
all 2571
all 2572
imp 207 2573
imp 1268 2574
imp 1244 2575
all 2576
all 2577
all 2578
= 59 605
imp 2580 89
all 2581
imp 2582 89
= 1 598
imp 1117 2584
imp 2583 2585
all 2586
imp 2587 89
imp 1776 2588
imp 2589 89
imp 2590 2513
imp 2590 89
imp 2592 1023
imp 2593 89
imp 2591 2594
imp 2595 89
imp 2590 2535
imp 2592 1021
imp 2598 89
imp 2597 2599
imp 2600 89
imp 2590 2566
imp 2592 206
imp 2603 89
imp 2602 2604
imp 2605 89
imp 2606 2567
imp 2601 2607
imp 2596 2608
all 2609
all 2610
all 2611
imp 207 2612
imp 1268 2613
all 2614
all 2615
all 2616
imp 311 1345
imp 2618 89
imp 2619 89
imp 269 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 1116
all 2629
imp 866 1372
imp 2631 89
imp 2632 89
imp 269 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 1028 308
all 2642
all 2643
imp 2644 1063
imp 2645 89
imp 2646 89
imp 269 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
* 183 1
= 5 2656
imp 2657 89
imp 2655 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2641 2663
all 2664
all 2665
imp 858 250
all 2667
all 2668
imp 2644 1408
imp 2670 89
imp 2671 89
imp 269 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2655 119
imp 2680 2681
all 2682
all 2683
all 2684
= 184 1533
imp 2686 89
all 2687
imp 2688 89
imp 2689 308
all 2690
all 2691
s 776
* 2693 5
s 2694
= 751 2695
imp 2696 89
all 2697
imp 2698 89
* 1 2695
+ 2700 127
= 17 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2699 2706
imp 2707 89
imp 2708 89
imp 2692 2709
imp 2710 89
imp 2711 89
imp 269 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
= 1 450
imp 1117 2721
imp 2200 2722
all 2723
imp 2724 89
imp 1532 2725
imp 2726 89
imp 1731 1733
imp 1021 1733
imp 2689 1751
all 2730
all 2731
imp 2732 2709
imp 2733 89
imp 2734 89
imp 269 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 1262
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 1268 1822
imp 1776 2749
imp 2750 89
imp 2748 2751
imp 2752 89
imp 2753 89
imp 2729 2754
imp 2755 89
imp 2756 89
imp 2728 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2727 2762
imp 2727 89
imp 2764 1130
imp 2765 89
imp 2763 2766
imp 2767 89
imp 2768 89
imp 2720 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
s 1533
= 184 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 308
all 2780
all 2781
s 2693
* 2783 5
s 2784
= 751 2785
imp 2786 89
all 2787
imp 2788 89
* 1 2785
+ 2790 127
= 17 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2789 2796
imp 2797 89
imp 2798 89
imp 2782 2799
imp 2800 89
imp 2801 89
imp 269 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 1021 1130
imp 1765 1262
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 2751
imp 2817 89
imp 2818 89
imp 2811 2819
imp 2820 89
imp 2821 89
imp 1732 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2727 2827
imp 2764 1023
imp 2829 89
imp 2828 2830
imp 2831 89
imp 2832 89
imp 2810 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
= 1 142
imp 1117 2839
imp 454 2840
all 2841
imp 2842 89
imp 1085 2843
imp 2844 89
imp 1631 1021
= 649 0
imp 2847 1021
= 64 859
imp 2849 89
imp 1563 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2847 89
imp 2856 1571
imp 1532 2857
imp 2858 89
imp 2855 2859
imp 2860 89
imp 2861 89
imp 2848 2862
imp 2863 89
imp 2864 89
imp 2846 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2845 2870
imp 2845 89
imp 2872 206
imp 2873 89
imp 2871 2874
imp 2875 89
= 5 25
imp 2876 2877
imp 2838 2878
imp 2774 2879
all 2880
all 2881
all 2882
all 2883
all 2884
imp 1647 1163
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 1173 1571
imp 1532 2891
imp 2892 89
imp 2890 2893
imp 2894 89
imp 2895 89
imp 1633 2896
imp 2897 89
imp 2898 89
imp 1632 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 1563 1163
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 2893
imp 2910 89
imp 2911 89
imp 1131 2912
imp 2913 89
imp 2914 89
imp 2846 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 119
imp 2904 2921
all 2922
all 2923
all 2924
all 2925
imp 1260 1812
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 1777 1092
imp 1085 2932
imp 2933 89
imp 2931 2934
imp 2935 89
imp 2936 89
imp 2375 2937
imp 2938 89
imp 2939 89
imp 1245 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 1244 2945
imp 2946 1286
imp 2947 89
imp 1074 1812
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 2934
imp 2954 89
imp 2955 89
imp 1796 2956
imp 2957 89
imp 2958 89
imp 1022 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 1244 2964
imp 1284 206
imp 2966 89
imp 2965 2967
imp 2968 89
imp 2969 119
imp 2948 2970
all 2971
all 2972
all 2973
all 2974
imp 1575 308
all 2976
all 2977
imp 2978 1595
imp 2979 89
imp 2980 89
imp 269 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 1631 1130
imp 1606 1262
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 1268 1571
imp 1532 2996
imp 2997 89
imp 2995 2998
imp 2999 89
imp 3000 89
imp 2811 3001
imp 3002 89
imp 3003 89
imp 2990 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 2845 3009
imp 2872 1023
imp 3011 89
imp 3010 3012
imp 3013 89
imp 3014 89
imp 2989 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 1647 1262
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 2998
imp 3026 89
imp 3027 89
imp 1246 3028
imp 3029 89
imp 3030 89
imp 1632 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 2845 3036
imp 2872 1021
imp 3038 89
imp 3037 3039
imp 3040 89
imp 3041 89
imp 2989 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 119
imp 3020 3048
all 3049
all 3050
all 3051
all 3052
imp 1308 89
imp 1106 206
all 3055
imp 3054 3056
all 3057
all 3058
imp 371 89
imp 1198 206
all 3061
imp 3060 3062
all 3063
all 3064
imp 207 123
imp 1308 3066
all 3067
all 3068
= 2093 0
imp 3070 1021
+ 2414 127
= 64 3072
imp 3073 89
imp 1563 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3070 89
imp 3080 1571
imp 1532 3081
imp 3082 89
imp 3079 3083
imp 3084 89
imp 3085 89
imp 3071 3086
imp 3087 89
imp 3088 89
imp 2846 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 2845 3094
imp 3095 2874
imp 3096 89
imp 3097 206
all 3098
imp 509 3099
imp 250 3100
all 3101
all 3102
all 3103
* 1533 809
+ 3105 776
= 184 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 308
all 3111
all 3112
* 776 605
+ 3114 598
s 3115
* 3116 5
s 3117
= 751 3118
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
imp 269 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 2349 1262
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 1268 2399
imp 2298 3149
imp 3150 89
imp 3148 3151
imp 3152 89
imp 3153 89
imp 2811 3154
imp 3155 89
imp 3156 89
imp 2317 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 2590 3162
imp 3163 2594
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
imp 3175 308
all 3176
all 3177
s 3114
* 3179 5
s 3180
= 751 3181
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
imp 269 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 2389 1262
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 3151
imp 3212 89
imp 3213 89
imp 1246 3214
imp 3215 89
imp 3216 89
imp 2374 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 2590 3222
imp 3223 2599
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
imp 509 3235
all 3236
all 3237
all 3238
imp 982 250
all 3240
all 3241
imp 250 3242
all 3243
imp 769 1549
all 3245
all 3246
imp 3247 847
imp 3248 89
imp 3249 89
imp 269 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
= 150 0
imp 1731 3259
* 1 142
= 3261 0
imp 3262 3259
+ 809 605
= 184 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 1751
all 3269
all 3270
+ 605 450
s 3272
* 3273 5
s 3274
= 751 3275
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
imp 269 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
= 1384 905
imp 3301 89
imp 3300 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3262 89
imp 3308 1783
imp 1776 3309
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
imp 1794 3320
imp 1777 3321
imp 1776 3322
all 3323
all 3324
all 3325
all 3326
all 3327
all 3328
+ 649 1
= 3330 1212
imp 3331 89
all 3332
imp 3333 89
+ 1217 450
= 17 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3334 3340
imp 3341 89
imp 3342 89
imp 1636 3343
imp 3344 89
imp 3345 89
imp 269 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
= 986 0
imp 3355 1023
* 142 598
= 64 3357
imp 3358 89
imp 2389 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3355 89
imp 3365 2399
imp 2298 3366
imp 3367 89
imp 3364 3368
imp 3369 89
imp 3370 89
imp 3356 3371
imp 3372 89
imp 3373 89
imp 2374 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 2310 1021
imp 2550 2516
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 2524
imp 3386 89
imp 3387 89
imp 3380 3388
imp 3389 89
imp 3390 89
imp 2536 3391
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
imp 1268 3404
imp 1172 3405
all 3406
all 3407
all 3408
= 184 51
imp 3410 89
all 3411
imp 3412 89
imp 3413 920
all 3414
all 3415
* 253 5
s 3417
= 751 3418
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
imp 269 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
all 3443
= 2092 0
imp 3445 1023
= 64 2414
imp 3447 89
imp 1647 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3445 89
imp 3454 1571
imp 1532 3455
imp 3456 89
imp 3453 3457
imp 3458 89
imp 3459 89
imp 3446 3460
imp 3461 89
imp 3462 89
imp 1632 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
+ 1 51
= 5 3469
imp 2920 3470
imp 3468 3471
all 3472
all 3473
imp 207 3474
imp 1115 3475
all 3476
all 3477
s 809
* 1533 3479
= 184 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 308
all 3485
all 3486
* 776 1579
s 3488
* 3489 5
s 3490
= 751 3491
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
imp 269 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 2316 1733
imp 2689 2335
all 3518
all 3519
imp 3520 2709
imp 3521 89
imp 3522 89
imp 269 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 1262
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 3151
imp 3537 89
imp 3538 89
imp 2729 3539
imp 3540 89
imp 3541 89
imp 3517 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 2590 3547
imp 2592 1130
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
= 647 0
imp 3564 1021
= 64 649
imp 3566 89
imp 1810 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3564 89
imp 3573 1822
imp 1776 3574
imp 3575 89
imp 3572 3576
imp 3577 89
imp 3578 89
imp 3565 3579
imp 3580 89
imp 3581 89
imp 1795 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 2727 3587
imp 2764 206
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
imp 1124 3600
all 3601
all 3602
= 1579 0
imp 3604 1021
= 64 2693
imp 3606 89
imp 2550 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3604 89
imp 3613 2399
imp 2298 3614
imp 3615 89
imp 3612 3616
imp 3617 89
imp 3618 89
imp 3605 3619
imp 3620 89
imp 3621 89
imp 2536 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 2590 3627
imp 3628 2604
imp 3629 89
* 1735 2319
= 184 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 308
all 3636
all 3637
* 809 1533
s 3639
* 3640 5
s 3641
= 751 3642
imp 3643 89
all 3644
imp 3645 89
* 1 3642
+ 3647 127
= 17 3648
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 3646 3653
imp 3654 89
imp 3655 89
imp 3638 3656
imp 3657 89
imp 3658 89
imp 269 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
+ 776 1
= 3668 51
imp 3669 89
all 3670
imp 3671 89
imp 3672 1130
v n13
* 5 3674
s 3675
+ 3676 1
= 3677 294
imp 3678 89
all 3679
imp 3680 89
+ 299 3675
= 142 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3681 3687
imp 3688 89
imp 288 3689
imp 1575 3690
all 3691
all 3692
imp 3693 1595
imp 3694 89
imp 3695 89
imp 269 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 1262
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
= 254 776
imp 3710 89
all 3711
imp 3712 89
* 776 1
= 3714 5
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 1268 3719
imp 3713 3720
imp 3721 89
imp 3709 3722
imp 3723 89
imp 3724 89
imp 2811 3725
imp 3726 89
imp 3727 89
imp 3673 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 2309 3733
imp 2309 89
imp 3735 1023
imp 3736 89
imp 3734 3737
imp 3738 89
imp 3739 89
imp 3667 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
s 2319
* 1735 3746
= 184 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 308
all 3752
all 3753
* 809 2775
s 3755
* 3756 5
s 3757
= 751 3758
imp 3759 89
all 3760
imp 3761 89
* 1 3758
+ 3763 127
= 17 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3762 3769
imp 3770 89
imp 3771 89
imp 3754 3772
imp 3773 89
imp 3774 89
imp 269 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3672 2310
imp 1021 2310
= 184 1735
imp 3786 89
all 3787
imp 3788 89
imp 3789 3690
all 3790
all 3791
* 3479 5
s 3793
= 751 3794
imp 3795 89
all 3796
imp 3797 89
* 1 3794
+ 3799 127
= 17 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3798 3805
imp 3806 89
imp 3807 89
imp 3792 3808
imp 3809 89
imp 3810 89
imp 269 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 1262
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 3722
imp 3825 89
imp 3826 89
imp 3785 3827
imp 3828 89
imp 3829 89
imp 3784 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 2309 3835
imp 3735 1733
imp 3837 89
imp 3836 3838
imp 3839 89
imp 3840 89
imp 3783 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
s 3674
* 2319 3847
= 184 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 308
all 3853
all 3854
s 1735
* 1533 3856
s 3857
* 3858 5
s 3859
= 751 3860
imp 3861 89
all 3862
imp 3863 89
* 1 3860
+ 3865 127
= 17 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3864 3871
imp 3872 89
imp 3873 89
imp 3855 3874
imp 3875 89
imp 3876 89
imp 269 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
= 59 809
imp 3886 89
all 3887
imp 3888 89
= 1 776
imp 1117 3890
imp 3889 3891
all 3892
imp 3893 89
imp 3713 3894
imp 3895 89
+ 809 1
= 3897 51
imp 3898 89
all 3899
imp 3900 89
= 598 0
imp 3901 3902
imp 1021 3902
= 184 2319
imp 3905 89
all 3906
imp 3907 89
v n14
* 5 3909
s 3910
+ 3911 1
= 3912 294
imp 3913 89
all 3914
imp 3915 89
+ 299 3910
= 142 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3916 3922
imp 3923 89
imp 288 3924
imp 3908 3925
all 3926
all 3927
* 2775 5
s 3929
= 751 3930
imp 3931 89
all 3932
imp 3933 89
* 1 3930
+ 3935 127
= 17 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3934 3941
imp 3942 89
imp 3943 89
imp 3928 3944
imp 3945 89
imp 3946 89
imp 269 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 1262
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
= 254 809
imp 3961 89
all 3962
imp 3963 89
* 809 1
= 3965 5
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
imp 1268 3970
imp 3964 3971
imp 3972 89
imp 3960 3973
imp 3974 89
imp 3975 89
imp 3904 3976
imp 3977 89
imp 3978 89
imp 3903 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3896 3984
imp 3896 89
imp 3986 2310
imp 3987 89
imp 3985 3988
imp 3989 89
imp 3990 89
imp 3885 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
* 2319 3674
= 184 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 308
all 4002
all 4003
* 1533 1735
s 4005
* 4006 5
s 4007
= 751 4008
imp 4009 89
all 4010
imp 4011 89
* 1 4008
+ 4013 127
= 17 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4012 4019
imp 4020 89
imp 4021 89
imp 4004 4022
imp 4023 89
imp 4024 89
imp 269 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 3901 1733
imp 2689 3925
all 4035
all 4036
imp 4037 2709
imp 4038 89
imp 4039 89
imp 269 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 1262
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 3973
imp 4054 89
imp 4055 89
imp 2729 4056
imp 4057 89
imp 4058 89
imp 4034 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 3896 4064
imp 3986 1130
imp 4066 89
imp 4065 4067
imp 4068 89
imp 4069 89
imp 4033 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 3672 1021
= 2693 0
imp 4077 1021
imp 1028 3690
all 4079
all 4080
imp 4081 1063
imp 4082 89
imp 4083 89
imp 269 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
= 64 3479
imp 4093 89
imp 4092 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4077 89
imp 4100 3719
imp 3713 4101
imp 4102 89
imp 4099 4103
imp 4104 89
imp 4105 89
imp 4078 4106
imp 4107 89
imp 4108 89
imp 4076 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 2309 4114
imp 3735 206
imp 4116 89
imp 4115 4117
imp 4118 89
+ 25 51
= 142 4120
imp 4119 4121
imp 4075 4122
imp 3996 4123
s 3909
* 3674 4125
= 184 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 308
all 4131
all 4132
s 3747
* 4134 5
s 4135
= 751 4136
imp 4137 89
all 4138
imp 4139 89
* 1 4136
+ 4141 127
= 17 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4140 4147
imp 4148 89
imp 4149 89
imp 4133 4150
imp 4151 89
imp 4152 89
imp 269 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
= 59 1533
imp 4162 89
all 4163
imp 4164 89
= 1 809
imp 1117 4166
imp 4165 4167
all 4168
imp 4169 89
imp 3964 4170
imp 4171 89
+ 1533 1
= 4173 51
imp 4174 89
all 4175
imp 4176 89
= 605 0
imp 4177 4178
imp 1021 4178
= 184 3674
imp 4181 89
all 4182
imp 4183 89
v n15
* 5 4185
s 4186
+ 4187 1
= 4188 294
imp 4189 89
all 4190
imp 4191 89
+ 299 4186
= 142 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4192 4198
imp 4199 89
imp 288 4200
imp 4184 4201
all 4202
all 4203
* 3856 5
s 4205
= 751 4206
imp 4207 89
all 4208
imp 4209 89
* 1 4206
+ 4211 127
= 17 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4210 4217
imp 4218 89
imp 4219 89
imp 4204 4220
imp 4221 89
imp 4222 89
imp 269 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 1262
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
= 254 1533
imp 4237 89
all 4238
imp 4239 89
* 1533 1
= 4241 5
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 1268 4246
imp 4240 4247
imp 4248 89
imp 4236 4249
imp 4250 89
imp 4251 89
imp 4180 4252
imp 4253 89
imp 4254 89
imp 4179 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4172 4260
imp 4172 89
imp 4262 3902
imp 4263 89
imp 4261 4264
imp 4265 89
imp 4266 89
imp 4161 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
* 3674 3909
= 184 4273
imp 4274 89
all 4275
imp 4276 89
imp 4277 308
all 4278
all 4279
s 3631
* 4281 5
s 4282
= 751 4283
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
imp 269 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4177 1130
imp 1575 4201
all 4310
all 4311
imp 4312 1595
imp 4313 89
imp 4314 89
imp 269 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 1262
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 4249
imp 4329 89
imp 4330 89
imp 2811 4331
imp 4332 89
imp 4333 89
imp 4309 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4172 4339
imp 4262 1023
imp 4341 89
imp 4340 4342
imp 4343 89
imp 4344 89
imp 4308 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 3901 1021
= 3479 0
imp 4352 1021
imp 1028 3925
all 4354
all 4355
imp 4356 1063
imp 4357 89
imp 4358 89
imp 269 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
= 64 2775
imp 4368 89
imp 4367 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4352 89
imp 4375 3970
imp 3964 4376
imp 4377 89
imp 4374 4378
imp 4379 89
imp 4380 89
imp 4353 4381
imp 4382 89
imp 4383 89
imp 4351 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 3896 4389
imp 3986 206
imp 4391 89
imp 4390 4392
imp 4393 89
= 450 3593
imp 4394 4395
imp 4350 4396
imp 4272 4397
all 4398
s 4185
* 3909 4400
= 184 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 308
all 4406
all 4407
s 3848
* 4409 5
s 4410
= 751 4411
imp 4412 89
all 4413
imp 4414 89
* 1 4411
+ 4416 127
= 17 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4415 4422
imp 4423 89
imp 4424 89
imp 4408 4425
imp 4426 89
imp 4427 89
imp 269 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
= 59 1735
imp 4437 89
all 4438
imp 4439 89
= 1 1533
imp 1117 4441
imp 4440 4442
all 4443
imp 4444 89
imp 4240 4445
imp 4446 89
+ 1735 1
= 4448 51
imp 4449 89
all 4450
imp 4451 89
imp 4452 1733
v n16
* 5 4454
s 4455
+ 4456 1
= 4457 294
imp 4458 89
all 4459
imp 4460 89
+ 299 4455
= 142 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4461 4467
imp 4468 89
imp 288 4469
imp 2689 4470
all 4471
all 4472
imp 4473 2709
imp 4474 89
imp 4475 89
imp 269 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 1262
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
= 254 1735
imp 4490 89
all 4491
imp 4492 89
* 1735 1
= 4494 5
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 1268 4499
imp 4493 4500
imp 4501 89
imp 4489 4502
imp 4503 89
imp 4504 89
imp 2729 4505
imp 4506 89
imp 4507 89
imp 4453 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4447 4513
imp 4447 89
imp 4515 1130
imp 4516 89
imp 4514 4517
imp 4518 89
imp 4519 89
imp 4436 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
* 3909 4185
= 184 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 308
all 4531
all 4532
s 3997
* 4534 5
s 4535
= 751 4536
imp 4537 89
all 4538
imp 4539 89
* 1 4536
+ 4541 127
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
imp 4549 89
imp 4533 4550
imp 4551 89
imp 4552 89
imp 269 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4452 1130
imp 1575 4470
all 4563
all 4564
imp 4565 1595
imp 4566 89
imp 4567 89
imp 269 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 1262
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 4502
imp 4582 89
imp 4583 89
imp 2811 4584
imp 4585 89
imp 4586 89
imp 4562 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4447 4592
imp 4515 1023
imp 4594 89
imp 4593 4595
imp 4596 89
imp 4597 89
imp 4561 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4177 1021
= 2775 0
imp 4605 1021
imp 1028 4201
all 4607
all 4608
imp 4609 1063
imp 4610 89
imp 4611 89
imp 269 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
= 64 3856
imp 4621 89
imp 4620 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4605 89
imp 4628 4246
imp 4240 4629
imp 4630 89
imp 4627 4631
imp 4632 89
imp 4633 89
imp 4606 4634
imp 4635 89
imp 4636 89
imp 4604 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4172 4642
imp 4262 206
imp 4644 89
imp 4643 4645
imp 4646 89
imp 4647 3594
imp 4603 4648
imp 4525 4649
all 4650
all 4651
* 4185 3479
= 184 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 308
all 4658
all 4659
* 3674 1579
s 4661
* 4662 5
s 4663
= 751 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 127
= 17 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
imp 4677 89
imp 4660 4678
imp 4679 89
imp 4680 89
imp 269 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
= 59 2319
imp 4690 89
all 4691
imp 4692 89
= 1 1735
imp 1117 4694
imp 4693 4695
all 4696
imp 4697 89
imp 4493 4698
imp 4699 89
+ 2319 1
= 4701 51
imp 4702 89
all 4703
imp 4704 89
imp 4705 1733
v n17
* 5 4707
s 4708
+ 4709 1
= 4710 294
imp 4711 89
all 4712
imp 4713 89
+ 299 4708
= 142 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4714 4720
imp 4721 89
imp 288 4722
imp 2689 4723
all 4724
all 4725
imp 4726 2709
imp 4727 89
imp 4728 89
imp 269 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 1262
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
= 254 2319
imp 4743 89
all 4744
imp 4745 89
* 2319 1
= 4747 5
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 1268 4752
imp 4746 4753
imp 4754 89
imp 4742 4755
imp 4756 89
imp 4757 89
imp 2729 4758
imp 4759 89
imp 4760 89
imp 4706 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4700 4766
imp 4700 89
imp 4768 1130
imp 4769 89
imp 4767 4770
imp 4771 89
imp 4772 89
imp 4689 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
* 4185 809
= 184 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 308
all 4784
all 4785
* 3674 605
s 4787
* 4788 5
s 4789
= 751 4790
imp 4791 89
all 4792
imp 4793 89
* 1 4790
+ 4795 127
= 17 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 4794 4801
imp 4802 89
imp 4803 89
imp 4786 4804
imp 4805 89
imp 4806 89
imp 269 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4705 1130
imp 1575 4723
all 4817
all 4818
imp 4819 1595
imp 4820 89
imp 4821 89
imp 269 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 1262
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 4755
imp 4836 89
imp 4837 89
imp 2811 4838
imp 4839 89
imp 4840 89
imp 4816 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4700 4846
imp 4768 1023
imp 4848 89
imp 4847 4849
imp 4850 89
imp 4851 89
imp 4815 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4452 1021
imp 1028 4470
all 4859
all 4860
imp 4861 1063
imp 4862 89
imp 4863 89
imp 269 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 3567
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 3573 4499
imp 4493 4878
imp 4879 89
imp 4877 4880
imp 4881 89
imp 4882 89
imp 3565 4883
imp 4884 89
imp 4885 89
imp 4858 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4447 4891
imp 4515 206
imp 4893 89
imp 4892 4894
imp 4895 89
imp 4896 3594
imp 4857 4897
imp 4778 4898
all 4899
all 4900
all 4901
imp 2309 4902
hyp
spec 3602 450 4904
spec 4903 598 4905
mp 2590 4906 4904
spec 4652 127 4907
spec 4399 5 4908
spec 4124 1 4909
= 184 3857
imp 4911 89
all 4912
imp 4913 89
imp 4914 308
all 4915
all 4916
+ 1579 1
* 776 3479
s 4919
* 4920 5
s 4921
= 4918 4922
imp 4923 89
all 4924
imp 4925 89
* 1 4922
+ 4927 605
= 17 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4926 4933
imp 4934 89
imp 4935 89
imp 4917 4936
imp 4937 89
imp 4938 89
imp 269 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 2310 1733
imp 3531 2516
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 2524
imp 4954 89
imp 4955 89
imp 4948 4956
imp 4957 89
imp 4958 89
imp 3517 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 2590 4964
imp 4965 3550
imp 4966 89
imp 4967 89
imp 4947 4968
imp 4969 89
spec 3844 142 4904
imp 597 308
all 4972
all 4973
+ 2693 1
* 386 5
s 4976
= 4975 4977
imp 4978 89
all 4979
imp 4980 89
* 1 4977
+ 4982 776
= 17 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4981 4988
imp 4989 89
imp 4990 89
imp 4974 4991
imp 4992 89
imp 4993 89
imp 269 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
+ 598 51
* 450 5003
* 450 859
+ 605 51
* 598 5006
= 5007 1
* 450 598
+ 450 5009
* 598 1579
= 1 5011
= 5011 1
+ 51 598
* 450 5014
+ 51 605
* 598 5016
= 5017 1
* 450 51
+ 5019 5009
* 598 51
* 598 605
+ 5021 5022
+ 1 5022
= 5023 5024
spec 53 450 4904
refl 5020
law 5027
subst 5025 5019 450 5026 5028
* 598 246
+ 5021 1778
= 5030 5031
* 605 8
* 605 5
+ 5034 2357
= 5033 5035
all 5036
spec 74 450 4904
spec 5037 51 5038
spec 5032 598 5039
subst 5018 5020 5010 5029 5040
= 5011 1778
= 1579 1
+ 1 605
= 2312 5044
spec 15 598 4904
spec 5045 51 5046
= 1 5006
= 5006 1
+ 598 0
s 5050
+ 605 0
s 5052
= 5053 208
add0 598
law 5055
refl 5051
law 5057
subst 5054 5050 598 5056 5058
addS 598 0
law 5060
subst 5049 5051 859 5059 5061
refl 5003
law 5063
subst 5048 5003 859 5062 5064
subst 5043 5003 5014 5047 5065
refl 5005
law 5067
subst 5042 859 5014 5066 5068
subst 5013 5015 5010 5041 5069
subst 5012 5005 5010 5070 5068
= 5007 1778
refl 5004
law 5073
subst 5072 5003 5014 5047 5074
subst 5008 5015 5010 5041 5075
subst 5008 5010 5005 5071 5076
subst 5002 5004 5005 5077 4904
mp 4947 4904 5078
mp 4967 5079 4904
intro 5080
mp 4970 4971 5081
intro 5082
mp 3846 4910 5083
= 184 4005
imp 5085 89
all 5086
imp 5087 89
imp 5088 308
all 5089
all 5090
* 776 809
s 5092
* 5093 5
s 5094
= 3330 5095
imp 5096 89
all 5097
imp 5098 89
* 1 5095
+ 5100 450
= 17 5101
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 5099 5106
imp 5107 89
imp 5108 89
imp 5091 5109
imp 5110 89
imp 5111 89
imp 269 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 2389 1163
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 1173 2399
imp 2298 5126
imp 5127 89
imp 5125 5128
imp 5129 89
imp 5130 89
imp 1633 5131
imp 5132 89
imp 5133 89
imp 2374 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 2590 5139
imp 5140 2599
imp 5141 89
imp 5142 89
imp 5120 5143
imp 5144 89
spec 3743 17 4904
mp 5120 4904 4904
mp 5142 5147 4904
intro 5148
mp 5145 5146 5149
intro 5150
mp 3745 5084 5151
imp 3672 1023
imp 1207 3690
all 5154
all 5155
imp 5156 1226
imp 5157 89
imp 5158 89
imp 269 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 1262
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 3722
imp 5173 89
imp 5174 89
imp 1246 5175
imp 5176 89
imp 5177 89
imp 5153 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 2309 5183
imp 3735 1021
imp 5185 89
imp 5184 5186
imp 5187 89
= 1 1579
refl 859
law 5190
subst 5189 859 5014 5066 5191
subst 5049 5014 859 5192 5047
subst 5188 5003 859 5193 4904
mp 3630 5152 5194
intro 5195
intro 5196
intro 5197
intro 5198
intro 5199
gen 5200
gen 5201
gen 5202
gen 5203
gen 5204
intro 5205
gen 5206
gen 5207
intro 5208
= 450 208
imp 5210 89
all 5211
= 246 450
imp 5213 89
all 5214
imp 5215 89
spec 251 142 4904
= 246 253
imp 5218 89
all 5219
imp 5220 89
= 254 5
imp 5222 89
all 5223
imp 5224 89
imp 5225 250
imp 5221 5226
imp 123 250
imp 332 5228
all 5229
spec 140 51 4904
spec 5230 253 5231
spec 5227 142 5232
spec 117 51 4904
mp 5221 5233 5234
mp 1532 4904 4904
intro 5236
intro 5237
mp 2726 4904 5238
intro 5239
dne 5240
mp 1532 5235 5241
mp 5216 5217 5242
+ 18 51
= 127 5244
* 2319 1735
+ 5246 605
= 184 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 308
all 5252
all 5253
+ 3105 450
s 5255
* 5256 5
s 5257
= 751 5258
imp 5259 89
all 5260
imp 5261 89
* 1 5258
+ 5263 127
= 17 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5262 5269
imp 5270 89
imp 5271 89
imp 5254 5272
imp 5273 89
imp 5274 89
imp 269 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 3901 1023
imp 1207 3925
all 5285
all 5286
imp 5287 1226
imp 5288 89
imp 5289 89
imp 269 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 1262
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 3973
imp 5304 89
imp 5305 89
imp 1246 5306
imp 5307 89
imp 5308 89
imp 5284 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 3896 5314
imp 3986 1021
imp 5316 89
imp 5315 5317
imp 5318 89
imp 5319 89
imp 5283 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
* 3674 2319
+ 5328 776
= 184 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 308
all 5334
all 5335
* 1735 1533
+ 5337 598
s 5338
* 5339 5
s 5340
= 751 5341
imp 5342 89
all 5343
imp 5344 89
* 1 5341
+ 5346 127
= 17 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5345 5352
imp 5353 89
imp 5354 89
imp 5336 5355
imp 5356 89
imp 5357 89
imp 269 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 1289
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
+ 2414 1
spec 1298 5375 4904
spec 5374 450 5376
+ 2411 51
= 142 5378
= 3488 0
imp 5380 1021
* 809 2693
= 64 5382
imp 5383 89
imp 4367 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5380 89
imp 5390 3970
imp 3964 5391
imp 5392 89
imp 5389 5393
imp 5394 89
imp 5395 89
imp 5381 5396
imp 5397 89
imp 5398 89
imp 4351 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 3896 5404
imp 5405 4392
imp 5406 89
imp 5407 89
all 5408
= 5382 0
imp 5410 1021
= 64 3480
imp 5412 89
imp 1161 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5410 89
imp 5419 1178
imp 1172 5420
imp 5421 89
imp 5418 5422
imp 5423 89
imp 5424 89
imp 5411 5425
imp 5426 89
imp 5427 89
imp 1129 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 1124 5433
imp 5434 1196
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
* 598 649
spec 1202 5440 4904
spec 5439 598 5441
+ 142 127
+ 5443 51
= 450 5444
= 598 1
+ 450 142
+ 5447 51
= 13 5448
= 184 5328
imp 5450 89
all 5451
imp 5452 89
imp 5453 308
all 5454
all 5455
s 5337
* 5457 5
s 5458
= 751 5459
imp 5460 89
all 5461
imp 5462 89
* 1 5459
+ 5464 127
= 17 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 5463 5470
imp 5471 89
imp 5472 89
imp 5456 5473
imp 5474 89
imp 5475 89
imp 269 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 4177 3902
imp 3908 4201
all 5486
all 5487
imp 5488 3944
imp 5489 89
imp 5490 89
imp 269 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 1262
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 4249
imp 5505 89
imp 5506 89
imp 3904 5507
imp 5508 89
imp 5509 89
imp 5485 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 4172 5515
imp 4262 2310
imp 5517 89
imp 5516 5518
imp 5519 89
imp 5520 89
imp 5484 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5366 4345
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
* 3909 3674
+ 5532 809
= 184 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 308
all 5538
all 5539
s 5247
* 5541 5
s 5542
= 751 5543
imp 5544 89
all 5545
imp 5546 89
* 1 5543
+ 5548 127
= 17 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5547 5554
imp 5555 89
imp 5556 89
imp 5540 5557
imp 5558 89
imp 5559 89
imp 269 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 4520
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
= 184 5532
imp 5574 89
all 5575
imp 5576 89
imp 5577 308
all 5578
all 5579
s 5246
* 5581 5
s 5582
= 751 5583
imp 5584 89
all 5585
imp 5586 89
* 1 5583
+ 5588 127
= 17 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5587 5594
imp 5595 89
imp 5596 89
imp 5580 5597
imp 5598 89
imp 5599 89
imp 269 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 4452 1023
imp 1207 4470
all 5610
all 5611
imp 5612 1226
imp 5613 89
imp 5614 89
imp 269 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 1262
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 4502
imp 5629 89
imp 5630 89
imp 1246 5631
imp 5632 89
imp 5633 89
imp 5609 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 4447 5639
imp 4515 1021
imp 5641 89
imp 5640 5642
imp 5643 89
imp 5644 89
imp 5608 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 2107
imp 5573 5651
* 4185 3909
+ 5653 1533
= 184 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 308
all 5659
all 5660
s 5329
* 5662 5
s 5663
= 751 5664
imp 5665 89
all 5666
imp 5667 89
* 1 5664
+ 5669 127
= 17 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 5668 5675
imp 5676 89
imp 5677 89
imp 5661 5678
imp 5679 89
imp 5680 89
imp 269 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 4852
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
= 184 5653
imp 5695 89
all 5696
imp 5697 89
imp 5698 308
all 5699
all 5700
s 5328
* 5702 5
s 5703
= 751 5704
imp 5705 89
all 5706
imp 5707 89
* 1 5704
+ 5709 127
= 17 5710
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 5708 5715
imp 5716 89
imp 5717 89
imp 5701 5718
imp 5719 89
imp 5720 89
imp 269 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 4705 1023
imp 1207 4723
all 5731
all 5732
imp 5733 1226
imp 5734 89
imp 5735 89
imp 269 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 1262
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 4755
imp 5750 89
imp 5751 89
imp 1246 5752
imp 5753 89
imp 5754 89
imp 5730 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 4700 5760
imp 4768 1021
imp 5762 89
imp 5761 5763
imp 5764 89
imp 5765 89
imp 5729 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 119
imp 5694 5772
all 5773
= 751 776
imp 5775 89
all 5776
imp 5777 89
= 7 809
imp 5779 89
all 5780
imp 5781 89
* 4454 4185
+ 5783 776
= 184 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 308
all 5789
all 5790
+ 5532 598
s 5792
* 5793 5
s 5794
= 751 5795
imp 5796 89
all 5797
imp 5798 89
* 1 5795
+ 5800 127
= 17 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5799 5806
imp 5807 89
imp 5808 89
imp 5791 5809
imp 5810 89
imp 5811 89
imp 269 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
= 59 3674
imp 5821 89
all 5822
imp 5823 89
= 1 2319
imp 1117 5825
imp 5824 5826
all 5827
imp 5828 89
imp 4746 5829
imp 5830 89
+ 3674 1
= 5832 51
imp 5833 89
all 5834
imp 5835 89
imp 5836 1130
v n18
* 5 5838
s 5839
+ 5840 1
= 5841 294
imp 5842 89
all 5843
imp 5844 89
+ 299 5839
= 142 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5845 5851
imp 5852 89
imp 288 5853
imp 1575 5854
all 5855
all 5856
imp 5857 1595
imp 5858 89
imp 5859 89
imp 269 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 1262
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
= 254 3674
imp 5874 89
all 5875
imp 5876 89
* 3674 1
= 5878 5
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 1268 5883
imp 5877 5884
imp 5885 89
imp 5873 5886
imp 5887 89
imp 5888 89
imp 2811 5889
imp 5890 89
imp 5891 89
imp 5837 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5831 5897
imp 5831 89
imp 5899 1023
imp 5900 89
imp 5898 5901
imp 5902 89
imp 5903 89
imp 5820 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
= 184 5783
imp 5910 89
all 5911
imp 5912 89
imp 5913 308
all 5914
all 5915
s 5532
* 5917 5
s 5918
= 751 5919
imp 5920 89
all 5921
imp 5922 89
* 1 5919
+ 5924 127
= 17 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5923 5930
imp 5931 89
imp 5932 89
imp 5916 5933
imp 5934 89
imp 5935 89
imp 269 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5836 1023
imp 1207 5854
all 5946
all 5947
imp 5948 1226
imp 5949 89
imp 5950 89
imp 269 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 1262
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 5886
imp 5965 89
imp 5966 89
imp 1246 5967
imp 5968 89
imp 5969 89
imp 5945 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5831 5975
imp 5899 1021
imp 5977 89
imp 5976 5978
imp 5979 89
imp 5980 89
imp 5944 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 119
imp 5909 5987
all 5988
all 5989
imp 5782 5990
= 7 1533
imp 5992 89
all 5993
imp 5994 89
* 4707 809
+ 5996 776
= 184 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 308
all 6002
all 6003
* 4185 605
+ 6005 598
s 6006
* 6007 5
s 6008
= 751 6009
imp 6010 89
all 6011
imp 6012 89
* 1 6009
+ 6014 127
= 17 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6013 6020
imp 6021 89
imp 6022 89
imp 6004 6023
imp 6024 89
imp 6025 89
imp 269 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
= 59 3909
imp 6035 89
all 6036
imp 6037 89
= 1 3674
imp 1117 6039
imp 6038 6040
all 6041
imp 6042 89
imp 5877 6043
imp 6044 89
+ 3909 1
= 6046 51
imp 6047 89
all 6048
imp 6049 89
imp 6050 1130
v n19
* 5 6052
s 6053
+ 6054 1
= 6055 294
imp 6056 89
all 6057
imp 6058 89
+ 299 6053
= 142 6060
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 6059 6065
imp 6066 89
imp 288 6067
imp 1575 6068
all 6069
all 6070
imp 6071 1595
imp 6072 89
imp 6073 89
imp 269 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 1262
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
= 254 3909
imp 6088 89
all 6089
imp 6090 89
* 3909 1
= 6092 5
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 1268 6097
imp 6091 6098
imp 6099 89
imp 6087 6100
imp 6101 89
imp 6102 89
imp 2811 6103
imp 6104 89
imp 6105 89
imp 6051 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6045 6111
imp 6045 89
imp 6113 1023
imp 6114 89
imp 6112 6115
imp 6116 89
imp 6117 89
imp 6034 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
= 184 5996
imp 6124 89
all 6125
imp 6126 89
imp 6127 308
all 6128
all 6129
s 6005
* 6131 5
s 6132
= 751 6133
imp 6134 89
all 6135
imp 6136 89
* 1 6133
+ 6138 127
= 17 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6137 6144
imp 6145 89
imp 6146 89
imp 6130 6147
imp 6148 89
imp 6149 89
imp 269 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6050 1023
imp 1207 6068
all 6160
all 6161
imp 6162 1226
imp 6163 89
imp 6164 89
imp 269 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 1262
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 6100
imp 6179 89
imp 6180 89
imp 1246 6181
imp 6182 89
imp 6183 89
imp 6159 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6045 6189
imp 6113 1021
imp 6191 89
imp 6190 6192
imp 6193 89
imp 6194 89
imp 6158 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 119
imp 6123 6201
all 6202
all 6203
imp 5995 6204
all 6205
spec 3238 605 4904
spec 6206 598 6207
spec 5991 17 6208
= 648 5
imp 6210 89
all 6211
imp 6212 89
refl 605
law 6214
subst 3890 605 183 4904 6215
spec 107 183 4904
subst 6213 183 605 6216 6217
mp 5778 6209 6218
spec 5774 5 6219
spec 5652 142 6220
mp 5531 6221 4904
mp 5526 6222 4904
refl 5
law 6224
subst 1118 5 142 6223 6225
= 1627 5448
+ 127 51
= 1 5
imp 3604 1733
imp 4048 3607
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 3613 3970
imp 3964 6236
imp 6237 89
imp 6235 6238
imp 6239 89
imp 6240 89
imp 6230 6241
imp 6242 89
imp 6243 89
imp 4034 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 4177 1023
imp 5410 1023
imp 1207 4201
all 6252
all 6253
imp 6254 1226
imp 6255 89
imp 6256 89
imp 269 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 5413
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 5419 4246
imp 4240 6271
imp 6272 89
imp 6270 6273
imp 6274 89
imp 6275 89
imp 6251 6276
imp 6277 89
imp 6278 89
imp 6250 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 4620 4094
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 4100 4246
imp 4240 6290
imp 6291 89
imp 6289 6292
imp 6293 89
imp 6294 89
imp 4078 6295
imp 6296 89
imp 6297 89
imp 4604 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 3470
imp 6284 6304
= 3480 0
imp 6306 1023
* 1735 2775
= 64 6308
imp 6309 89
imp 5623 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6306 89
imp 6316 4499
imp 4493 6317
imp 6318 89
imp 6315 6319
imp 6320 89
imp 6321 89
imp 6307 6322
imp 6323 89
imp 6324 89
imp 5609 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 4872 4369
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 4375 4499
imp 4493 6336
imp 6337 89
imp 6335 6338
imp 6339 89
imp 6340 89
imp 4353 6341
imp 6342 89
imp 6343 89
imp 4858 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 3470
imp 6330 6350
all 6351
= 859 0
imp 6353 89
* 1735 127
= 6355 0
imp 6356 1023
* 2319 142
= 64 6358
imp 6359 89
imp 5744 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6356 89
imp 6366 4752
imp 4746 6367
imp 6368 89
imp 6365 6369
imp 6370 89
imp 6371 89
imp 6357 6372
imp 6373 89
imp 6374 89
imp 5730 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 4705 1021
imp 1028 4723
all 6382
all 6383
imp 6384 1063
imp 6385 89
imp 6386 89
imp 269 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 1163
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 1173 4752
imp 4746 6401
imp 6402 89
imp 6400 6403
imp 6404 89
imp 6405 89
imp 1131 6406
imp 6407 89
imp 6408 89
imp 6381 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 3470
imp 6380 6415
all 6416
all 6417
imp 207 6418
imp 3964 6419
spec 3477 605 4904
spec 6420 859 6421
mp 3713 4904 4904
intro 6423
intro 6424
mp 3895 4904 6425
intro 6426
dne 6427
mp 3713 6422 6428
= 0 859
= 246 1579
imp 6431 89
all 6432
imp 6433 89
= 0 1
imp 6435 89
imp 250 6436
spec 204 0 4904
spec 6437 859 6438
spec 327 598 4904
mp 6434 6439 6440
subst 5189 859 0 4904 5191
mp 6430 6441 6442
intro 6443
mp 6354 6429 6444
spec 6352 1 6445
spec 6305 127 6446
mp 5405 4904 4904
intro 6448
intro 6449
mp 5406 4904 6450
intro 6451
dne 6452
mp 3896 6453 4904
mp 5404 6447 6454
imp 3896 6249
imp 6456 4067
mp 6456 4904 4904
intro 6458
intro 6459
mp 6457 4904 6460
intro 6461
dne 6462
mp 3896 6463 4904
mp 6249 6455 6464
refl 1
law 6466
subst 6229 1 6228 6465 6467
+ 142 51
+ 450 6469
= 6470 1
+ 127 142
+ 51 6472
= 1 5448
= 5448 1
+ 6472 51
+ 142 450
+ 6477 51
= 6478 1
+ 51 142
+ 127 6480
+ 142 246
+ 51 143
= 6482 6483
+ 450 8
+ 5 1627
= 6485 6486
all 6487
spec 34 127 4904
spec 6488 51 6489
spec 6484 142 6490
+ 127 6469
+ 450 51
+ 142 6493
= 6494 143
+ 1 450
= 1627 6496
spec 15 142 4904
spec 6497 51 6498
refl 6492
law 6500
subst 6495 6469 6480 6499 6501
+ 6477 1
+ 142 1627
= 6503 6504
+ 561 1
= 6506 6485
all 6507
spec 23 127 4904
spec 6508 142 6509
spec 6505 51 6510
subst 6479 6492 6481 6502 6511
subst 6479 6481 6473 6491 6512
= 5448 3469
spec 6497 127 6498
refl 5444
law 6516
subst 6514 5443 6472 6515 6517
subst 6475 6476 6473 6513 6518
subst 6474 5444 6473 6519 6517
+ 51 127
+ 142 6521
+ 450 6480
= 6523 1
+ 51 5443
+ 51 5447
= 6526 246
refl 6525
law 6528
subst 6527 5443 6472 6515 6529
+ 450 246
+ 51 1627
= 6531 6532
+ 598 8
+ 5 1727
= 6534 6535
all 6536
spec 34 142 4904
spec 6537 51 6538
spec 6533 127 6539
subst 6524 6525 6473 6530 6540
= 6470 1627
+ 1 142
= 143 6543
spec 15 127 4904
spec 6544 51 6545
+ 142 6228
refl 6547
law 6548
subst 6542 6228 6521 6546 6549
subst 6471 6522 6473 6541 6550
subst 6471 6473 5444 6520 6551
subst 6227 6228 1 6468 6552
subst 5449 142 5 6226 6553
+ 3114 127
s 6555
= 6556 0
imp 6557 1021
* 809 776
+ 6559 142
s 6560
= 64 6561
imp 6562 89
imp 4367 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6557 89
imp 6569 3970
imp 3964 6570
imp 6571 89
imp 6568 6572
imp 6573 89
imp 6574 89
imp 6558 6575
imp 6576 89
imp 6577 89
imp 4351 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 3896 6583
imp 6584 4392
imp 6585 89
= 184 5662
imp 6587 89
all 6588
imp 6589 89
imp 6590 308
all 6591
all 6592
s 5339
* 6594 5
s 6595
= 751 6596
imp 6597 89
all 6598
imp 6599 89
* 1 6596
+ 6601 127
= 17 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 6600 6607
imp 6608 89
imp 6609 89
imp 6593 6610
imp 6611 89
imp 6612 89
imp 269 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 4267
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
s 5533
= 184 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 308
all 6632
all 6633
s 5541
* 6635 5
s 6636
= 751 6637
imp 6638 89
all 6639
imp 6640 89
* 1 6637
+ 6642 127
= 17 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6641 6648
imp 6649 89
imp 6650 89
imp 6634 6651
imp 6652 89
imp 6653 89
imp 269 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
= 776 0
imp 4452 6663
imp 1021 6663
= 184 3909
imp 6666 89
all 6667
imp 6668 89
imp 6669 4470
all 6670
all 6671
* 3746 5
s 6673
= 751 6674
imp 6675 89
all 6676
imp 6677 89
* 1 6674
+ 6679 127
= 17 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 6678 6685
imp 6686 89
imp 6687 89
imp 6672 6688
imp 6689 89
imp 6690 89
imp 269 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 1262
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 4502
imp 6705 89
imp 6706 89
imp 6665 6707
imp 6708 89
imp 6709 89
imp 6664 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 4447 6715
imp 4515 4178
imp 6717 89
imp 6716 6718
imp 6719 89
imp 6720 89
imp 6662 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
= 6561 0
imp 6727 1021
= 64 5256
imp 6729 89
imp 4620 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6727 89
imp 6736 4246
imp 4240 6737
imp 6738 89
imp 6735 6739
imp 6740 89
imp 6741 89
imp 6728 6742
imp 6743 89
imp 6744 89
imp 4604 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 4172 6750
imp 6751 4645
imp 6752 89
= 598 25
imp 6753 6754
imp 6726 6755
imp 5573 6756
imp 4705 2310
imp 3789 4723
all 6759
all 6760
imp 6761 3808
imp 6762 89
imp 6763 89
imp 269 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 1262
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 4755
imp 6778 89
imp 6779 89
imp 3785 6780
imp 6781 89
imp 6782 89
imp 6758 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 4700 6788
imp 4768 1733
imp 6790 89
imp 6789 6791
imp 6792 89
imp 6793 89
imp 5689 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
s 5654
= 184 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 308
all 6805
all 6806
s 5662
* 6808 5
s 6809
= 751 6810
imp 6811 89
all 6812
imp 6813 89
* 1 6810
+ 6815 127
= 17 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6814 6821
imp 6822 89
imp 6823 89
imp 6807 6824
imp 6825 89
imp 6826 89
imp 269 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 4852
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
= 5256 0
imp 6841 1021
= 64 5339
imp 6843 89
imp 4872 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6841 89
imp 6850 4499
imp 4493 6851
imp 6852 89
imp 6849 6853
imp 6854 89
imp 6855 89
imp 6842 6856
imp 6857 89
imp 6858 89
imp 4858 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 4447 6864
imp 6865 4894
imp 6866 89
= 5 128
imp 6867 6868
imp 6840 6869
imp 6799 6870
all 6871
+ 5783 1735
= 184 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 308
all 6878
all 6879
* 6627 5
s 6881
= 751 6882
imp 6883 89
all 6884
imp 6885 89
* 1 6882
+ 6887 127
= 17 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6886 6893
imp 6894 89
imp 6895 89
imp 6880 6896
imp 6897 89
imp 6898 89
imp 269 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 5836 1733
imp 2689 5854
all 6909
all 6910
imp 6911 2709
imp 6912 89
imp 6913 89
imp 269 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 1262
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 5886
imp 6928 89
imp 6929 89
imp 2729 6930
imp 6931 89
imp 6932 89
imp 6908 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 5831 6938
imp 5899 1130
imp 6940 89
imp 6939 6941
imp 6942 89
imp 6943 89
imp 6907 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
s 6873
= 184 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 308
all 6955
all 6956
s 6627
* 6958 5
s 6959
= 751 6960
imp 6961 89
all 6962
imp 6963 89
* 1 6960
+ 6965 127
= 17 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6964 6971
imp 6972 89
imp 6973 89
imp 6957 6974
imp 6975 89
imp 6976 89
imp 269 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 5904
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
= 5339 0
imp 6991 1021
= 64 5541
imp 6993 89
imp 6395 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6991 89
imp 7000 4752
imp 4746 7001
imp 7002 89
imp 6999 7003
imp 7004 89
imp 7005 89
imp 6992 7006
imp 7007 89
imp 7008 89
imp 6381 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 4700 7014
imp 4768 206
imp 7016 89
imp 7015 7017
imp 7018 89
imp 7019 2877
imp 6990 7020
imp 6949 7021
all 7022
all 7023
* 4707 4454
+ 7025 2319
= 184 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 308
all 7031
all 7032
* 6800 5
s 7034
= 751 7035
imp 7036 89
all 7037
imp 7038 89
* 1 7035
+ 7040 127
= 17 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7039 7046
imp 7047 89
imp 7048 89
imp 7033 7049
imp 7050 89
imp 7051 89
imp 269 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 2769
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
s 7026
= 184 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 308
all 7071
all 7072
s 6800
* 7074 5
s 7075
= 751 7076
imp 7077 89
all 7078
imp 7079 89
* 1 7076
+ 7081 127
= 17 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7080 7087
imp 7088 89
imp 7089 89
imp 7073 7090
imp 7091 89
imp 7092 89
imp 269 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 2833
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
= 5541 0
imp 7107 1021
= 64 5662
imp 7109 89
imp 1563 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7107 89
imp 7116 1571
imp 1532 7117
imp 7118 89
imp 7115 7119
imp 7120 89
imp 7121 89
imp 7108 7122
imp 7123 89
imp 7124 89
imp 2846 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 2845 7130
imp 7131 2874
imp 7132 89
imp 7133 2877
imp 7106 7134
imp 7065 7135
all 7136
all 7137
all 7138
* 605 598
+ 7140 17
spec 2884 7141 4904
spec 7139 605 7142
spec 7024 5 7143
spec 6872 450 7144
spec 6757 1 7145
mp 5531 7146 4904
imp 858 6721
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
* 605 859
s 7141
= 1 6556
* 1 605
+ 7156 127
s 7157
* 1 1579
= 7158 7159
* 386 605
+ 7161 127
s 7162
= 7163 1
* 17 598
+ 7165 598
+ 17 7166
+ 51 7167
* 183 859
* 386 1579
= 1 7170
= 7170 1
+ 51 17
* 7173 5014
* 6521 5016
= 7175 1
+ 17 7165
+ 5014 7177
* 127 605
+ 127 7179
+ 5016 7180
= 7181 1
+ 598 7177
+ 51 7183
+ 605 7180
+ 51 7185
= 7186 246
= 7185 1
+ 598 7165
+ 17 7189
+ 605 7179
+ 127 7191
= 7192 128
spec 5045 7165 5046
refl 7190
law 7195
subst 7193 7189 7166 7194 7196
+ 605 128
+ 127 2312
= 7198 7199
+ 776 8
+ 5 3668
= 7201 7202
all 7203
spec 34 598 4904
spec 7204 17 7205
spec 7200 7165 7206
subst 7188 7190 7167 7197 7207
refl 7184
law 7209
subst 7187 7183 7167 7208 7210
+ 5016 1
+ 51 2312
= 7212 7213
+ 51 5
+ 7215 1
+ 51 8
= 7216 7217
all 7218
spec 23 51 4904
spec 7219 598 7220
spec 7214 7177 7221
subst 7182 7184 7168 7211 7222
* 51 5014
* 17 5014
+ 7224 7225
* 51 5016
* 127 5016
+ 7227 7228
= 7229 1
+ 5014 7225
+ 5016 7228
= 7232 7212
= 7228 1
* 17 51
+ 7235 7165
* 127 51
+ 7237 7179
+ 1 7179
= 7238 7239
spec 53 17 4904
refl 7236
law 7242
subst 7240 7235 17 7241 7243
* 127 246
+ 7237 341
= 7245 7246
* 142 8
+ 1998 1087
= 7248 7249
all 7250
spec 74 17 4904
spec 7251 51 7252
spec 7247 598 7253
subst 7234 7236 7177 7244 7254
refl 7231
law 7256
subst 7233 7225 7177 7255 7257
+ 1 7228
= 7229 7259
= 7227 1
* 51 51
* 51 598
+ 7262 7263
* 51 605
+ 7262 7265
= 7266 1
+ 51 7263
+ 51 7265
= 7269 246
spec 56 598 4904
refl 7268
law 7272
subst 7270 7263 598 7271 7273
+ 1 7265
= 7266 7275
spec 56 51 4904
refl 7264
law 7278
subst 7276 7262 51 7277 7279
subst 7267 7268 5014 7274 7280
* 51 246
+ 7262 55
= 7282 7283
* 51 8
+ 255 55
= 7285 7286
all 7287
spec 74 51 4904
spec 7288 51 7289
spec 7284 598 7290
subst 7261 7264 5014 7281 7291
refl 7226
law 7293
subst 7260 7224 5014 7292 7294
subst 7230 7231 7178 7258 7295
* 6521 1
+ 55 341
= 7297 7298
* 7215 1
+ 55 59
= 7300 7301
all 7302
spec 80 51 4904
spec 7303 17 7304
spec 7299 5014 7305
subst 7176 7226 7178 7296 7306
subst 7176 7178 7168 7223 7307
* 7173 859
* 6521 1579
= 7310 7297
refl 7309
law 7312
subst 7311 859 5014 5066 7313
= 7170 7159
= 386 1
+ 17 51
= 128 3397
spec 15 17 4904
spec 7318 51 7319
= 1 6228
= 6228 1
+ 17 0
s 7323
+ 127 0
s 7325
= 7326 208
add0 17
law 7328
refl 7324
law 7330
subst 7327 7323 17 7329 7331
addS 17 0
law 7333
subst 7322 7324 183 7332 7334
refl 7317
law 7336
subst 7321 7317 183 7335 7337
subst 7316 7317 7173 7320 7338
refl 7169
law 7340
subst 7315 183 7173 7339 7341
subst 7172 7309 7174 7314 7342
subst 7172 7174 7168 7308 7343
subst 7171 7169 7168 7344 7341
+ 7167 51
+ 7179 605
+ 127 7347
+ 7348 51
= 7349 1
+ 51 7166
+ 17 7351
+ 127 246
+ 51 128
= 7353 7354
+ 142 8
+ 5 143
= 7356 7357
all 7358
spec 34 17 4904
spec 7359 51 7360
spec 7355 7166 7361
+ 7166 51
+ 17 7363
+ 7347 51
+ 127 7365
= 7366 128
= 7365 1
+ 7165 5014
+ 7179 246
+ 7179 1
+ 51 7371
= 7370 7372
* 142 776
+ 7374 8
+ 7374 1
+ 5 7376
= 7375 7377
all 7378
spec 34 7165 4904
spec 7379 51 7380
spec 7373 598 7381
+ 7165 5003
+ 7179 5006
= 7384 7371
refl 7383
law 7386
subst 7385 5003 5014 5047 7387
+ 7347 1
+ 7179 2312
= 7389 7390
+ 7374 5
+ 7392 1
= 7393 7375
all 7394
spec 23 7165 4904
spec 7395 598 7396
spec 7391 51 7397
subst 7368 7383 7369 7388 7398
subst 7368 7369 7351 7382 7399
refl 7364
law 7401
subst 7367 7363 7351 7400 7402
+ 7348 1
+ 127 7389
= 7404 7405
+ 142 5
+ 7407 1
= 7408 7356
all 7409
spec 23 17 4904
spec 7410 7166 7411
spec 7406 51 7412
subst 7350 7364 7352 7403 7413
subst 7350 7352 7168 7362 7414
s 7167
= 1 7349
+ 7167 0
s 7418
+ 7348 0
s 7420
= 7421 208
add0 7167
law 7423
refl 7419
law 7425
subst 7422 7418 7167 7424 7426
addS 7167 0
law 7428
subst 7350 7419 7416 7427 7429
refl 7346
law 7431
subst 7417 7346 7416 7430 7432
= 7163 208
+ 599 17
= 7162 1
+ 7166 17
+ 7347 127
= 7438 1
+ 17 598
+ 7165 7440
+ 7179 128
+ 127 7371
= 7442 7443
spec 7379 17 7380
spec 7444 598 7445
+ 598 17
+ 7165 7447
+ 605 127
+ 7179 7449
= 7450 7371
spec 5045 17 5046
refl 7448
law 7453
subst 7451 7447 7440 7452 7454
spec 7391 17 7397
subst 7439 7448 7441 7455 7456
subst 7439 7441 7167 7446 7457
= 7162 3397
= 7161 1
* 7173 598
* 6521 605
= 7462 1
+ 7263 7165
+ 7265 7179
= 7465 7239
refl 7464
law 7467
subst 7466 7263 598 7271 7468
spec 7299 598 7305
subst 7463 7464 7189 7469 7470
subst 7463 7189 7166 7194 7471
= 7161 7156
refl 599
law 7474
subst 7473 183 7173 7339 7475
subst 7460 7461 7166 7472 7476
refl 7435
law 7478
subst 7459 599 7166 7477 7479
subst 7436 7437 7167 7458 7480
s 7435
refl 7482
law 7483
subst 7434 7435 7167 7481 7484
subst 7164 7416 7346 7433 7485
subst 7164 7346 7168 7415 7486
subst 7164 7168 7169 7345 7487
subst 7160 183 605 6216 7488
refl 7154
law 7490
subst 7155 7154 7153 7489 7491
subst 7152 7153 7154 7492 4904
mp 6626 7147 7493
imp 6265 1262
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 4249
imp 7500 89
imp 7501 89
imp 1246 7502
imp 7503 89
imp 7504 89
imp 6250 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 4172 7510
imp 4262 1021
imp 7512 89
imp 7511 7513
imp 7514 89
subst 7515 7153 7154 7492 4904
mp 6586 7494 7516
subst 5446 8 5444 6554 7517
mp 5445 4904 7518
intro 7519
gen 7520
mp 5409 5442 7521
intro 7522
dne 7523
mp 5379 4904 7524
intro 7525
gen 7526
mp 5327 5377 7527
intro 7528
dne 7529
mp 5245 4904 7530
intro 7531
gen 7532
mp 5212 5243 7533
intro 7534
dne 7535
intro 7536
intro 7537
intro 7538
gen 7539
gen 7540
gen 7541
intro 7542
gen 7543
gen 7544
mp 3603 5209 7545
intro 7546
imp 3413 1147
all 7548
all 7549
+ 859 1
= 7551 3418
imp 7552 89
all 7553
imp 7554 89
+ 3423 598
= 17 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 7555 7561
imp 7562 89
imp 7563 89
imp 7550 7564
imp 7565 89
imp 7566 89
imp 269 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 3413 1044
all 7576
all 7577
= 4918 3418
imp 7579 89
all 7580
imp 7581 89
+ 3423 605
= 17 7583
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 7582 7588
imp 7589 89
imp 7590 89
imp 7578 7591
imp 7592 89
imp 7593 89
imp 269 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 1765 2494
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 2463 1822
imp 1776 7608
imp 7609 89
imp 7607 7610
imp 7611 89
imp 7612 89
imp 2492 7613
imp 7614 89
imp 7615 89
imp 1732 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
= 17 3469
imp 1845 7622
imp 7621 7623
imp 7602 7624
imp 3413 1549
all 7626
all 7627
= 4975 3418
imp 7629 89
all 7630
imp 7631 89
+ 3423 776
= 17 7633
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 7632 7638
imp 7639 89
imp 7640 89
imp 7628 7641
imp 7642 89
imp 7643 89
imp 269 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
= 2455 0
imp 7653 1023
= 64 7140
imp 7655 89
imp 2389 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7653 89
imp 7662 2399
imp 2298 7663
imp 7664 89
imp 7661 7665
imp 7666 89
imp 7667 89
imp 7654 7668
imp 7669 89
imp 7670 89
imp 2374 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 3396 3470
imp 7676 7677
imp 7652 7678
all 7679
imp 3413 1751
all 7681
all 7682
= 3330 3418
imp 7684 89
all 7685
imp 7686 89
+ 3423 450
= 17 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 7687 7693
imp 7694 89
imp 7695 89
imp 7683 7696
imp 7697 89
imp 7698 89
imp 269 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
* 127 598
= 7708 0
imp 7709 1023
* 142 605
= 64 7711
imp 7712 89
imp 5167 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7709 89
imp 7719 3719
imp 3713 7720
imp 7721 89
imp 7718 7722
imp 7723 89
imp 7724 89
imp 7710 7725
imp 7726 89
imp 7727 89
imp 5153 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 3902 1021
= 64 605
imp 7735 89
imp 4092 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 3902 89
imp 7742 3719
imp 3713 7743
imp 7744 89
imp 7741 7745
imp 7746 89
imp 7747 89
imp 7734 7748
imp 7749 89
imp 7750 89
imp 4076 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 3470
imp 7733 7757
imp 7707 7758
all 7759
all 7760
imp 2378 3343
imp 7762 89
imp 7763 89
imp 269 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
= 7179 0
imp 7773 1023
= 64 7374
imp 7775 89
imp 5298 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7773 89
imp 7782 3970
imp 3964 7783
imp 7784 89
imp 7781 7785
imp 7786 89
imp 7787 89
imp 7774 7788
imp 7789 89
imp 7790 89
imp 5284 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 4178 1021
= 64 776
imp 7798 89
imp 4367 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 4178 89
imp 7805 3970
imp 3964 7806
imp 7807 89
imp 7804 7808
imp 7809 89
imp 7810 89
imp 7797 7811
imp 7812 89
imp 7813 89
imp 4351 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 3398
imp 7796 7820
imp 7772 7821
all 7822
all 7823
all 7824
imp 1173 7825
imp 1532 7826
imp 5156 3343
imp 7828 89
imp 7829 89
imp 269 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 6265 3359
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 3365 4246
imp 4240 7844
imp 7845 89
imp 7843 7846
imp 7847 89
imp 7848 89
imp 3356 7849
imp 7850 89
imp 7851 89
imp 6250 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 4620 2516
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 2311 4246
imp 4240 7863
imp 7864 89
imp 7862 7865
imp 7866 89
imp 7867 89
imp 3380 7868
imp 7869 89
imp 7870 89
imp 4604 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 3398
imp 7857 7877
imp 7838 7878
all 7879
all 7880
all 7881
imp 1268 7882
imp 1776 7883
all 7884
spec 3408 127 4904
spec 7885 17 7886
spec 7827 51 7887
mp 1085 7888 4904
mp 1086 7889 4904
spec 7761 127 7890
spec 7680 5 7891
spec 7625 1 7892
spec 3443 127 4904
mp 7575 7893 7894
mp 3468 7895 4904
mp 2920 7896 4904
intro 7897
intro 7898
gen 7899
gen 7900
intro 7901
intro 7902
gen 7903
gen 7904
mp 3478 7547 7905
intro 7906
imp 3413 1329
all 7908
all 7909
imp 7910 3432
imp 7911 89
imp 7912 89
imp 269 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
spec 56 1 4904
* 127 142
s 7923
+ 7924 1
= 7925 3418
imp 7926 89
all 7927
imp 7928 89
+ 3423 7923
= 17 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7929 7935
imp 7936 89
imp 7937 89
imp 7910 7938
imp 7939 89
imp 7940 89
imp 269 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 1356 7949
spec 1015 1 4904
spec 1014 0 7951
spec 7950 51 7952
spec 934 1 4904
mp 934 7953 7954
subst 7921 55 1 7922 7955
gen 7956
mp 3444 7907 7957
intro 7958
+ 5 142
= 17 7960
= 3357 0
imp 7962 1130
* 450 605
= 64 7964
imp 7965 89
imp 3704 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7962 89
imp 7972 3719
imp 3713 7973
imp 7974 89
imp 7971 7975
imp 7976 89
imp 7977 89
imp 7963 7978
imp 7979 89
imp 7980 89
imp 3673 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
= 7964 0
imp 7987 1021
* 598 776
= 64 7989
imp 7990 89
imp 4367 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7987 89
imp 7997 3970
imp 3964 7998
imp 7999 89
imp 7996 8000
imp 8001 89
imp 8002 89
imp 7988 8003
imp 8004 89
imp 8005 89
imp 4351 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
+ 17 450
= 1 8012
imp 8011 8013
= 7960 0
imp 2316 8015
imp 3355 8015
+ 605 1533
= 184 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 2335
all 8023
all 8024
+ 450 776
s 8026
* 8027 5
s 8028
= 751 8029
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
imp 8025 8043
imp 8044 89
imp 8045 89
imp 269 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 3359
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8059 3368
imp 8060 89
imp 8061 89
imp 8017 8062
imp 8063 89
imp 8064 89
imp 8016 8065
imp 8066 89
= 8012 0
imp 3672 8068
imp 7962 8068
+ 776 1735
= 184 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 3690
all 8076
all 8077
+ 598 809
s 8079
* 8080 5
s 8081
= 751 8082
imp 8083 89
all 8084
imp 8085 89
* 1 8082
+ 8087 127
= 17 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8086 8093
imp 8094 89
imp 8095 89
imp 8078 8096
imp 8097 89
imp 8098 89
imp 269 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 7966
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 7975
imp 8113 89
imp 8114 89
imp 8070 8115
imp 8116 89
imp 8117 89
imp 8069 8118
imp 8119 89
= 7989 0
imp 8121 1021
* 605 809
= 64 8123
imp 8124 89
imp 4620 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8121 89
imp 8131 4246
imp 4240 8132
imp 8133 89
imp 8130 8134
imp 8135 89
imp 8136 89
imp 8122 8137
imp 8138 89
imp 8139 89
imp 4604 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
+ 127 598
= 1 8146
imp 8145 8147
all 8148
imp 8120 8149
= 8123 0
imp 8151 1021
* 776 1533
= 64 8153
imp 8154 89
imp 4872 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8151 89
imp 8161 4499
imp 4493 8162
imp 8163 89
imp 8160 8164
imp 8165 89
imp 8166 89
imp 8152 8167
imp 8168 89
imp 8169 89
imp 4858 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 1118
all 8176
imp 8008 8177
all 8178
imp 4620 1076
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 1086 4246
imp 4240 8185
imp 8186 89
imp 8184 8187
imp 8188 89
imp 8189 89
imp 1024 8190
imp 8191 89
imp 8192 89
imp 4604 8193
imp 8194 89
imp 6395 1812
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 1777 4752
imp 4746 8201
imp 8202 89
imp 8200 8203
imp 8204 89
imp 8205 89
imp 1796 8206
imp 8207 89
imp 8208 89
imp 6381 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 1118
all 8215
imp 8195 8216
all 8217
all 8218
spec 1851 598 4904
spec 8219 986 8220
spec 8179 7960 8221
spec 8150 1 8222
= 7551 1581
imp 8224 89
all 8225
imp 8226 89
+ 1586 598
= 17 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8227 8233
imp 8234 89
imp 8235 89
imp 1754 8236
imp 8237 89
imp 8238 89
imp 269 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 3902 1023
= 1648 605
imp 8249 89
imp 5167 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
= 3714 17
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 7742 8260
imp 3713 8261
imp 8262 89
imp 8255 8263
imp 8264 89
imp 8265 89
imp 8248 8266
imp 8267 89
imp 8268 89
imp 5153 8269
imp 8270 89
* 1 598
= 8272 0
imp 8273 8068
= 1648 953
imp 8275 89
imp 8107 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8273 89
imp 8282 8260
imp 3713 8283
imp 8284 89
imp 8281 8285
imp 8286 89
imp 8287 89
imp 8274 8288
imp 8289 89
imp 8290 89
imp 8069 8291
imp 8292 89
imp 3531 8293
imp 8271 8294
imp 7742 8295
imp 3713 8296
imp 3901 1130
imp 4178 1130
imp 1575 3925
all 8300
all 8301
imp 8302 1595
imp 8303 89
imp 8304 89
imp 269 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
= 1384 776
imp 8314 89
imp 8313 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
= 3965 127
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 7805 8325
imp 3964 8326
imp 8327 89
imp 8320 8328
imp 8329 89
imp 8330 89
imp 8299 8331
imp 8332 89
imp 8333 89
imp 8298 8334
imp 8335 89
imp 769 3690
all 8337
all 8338
imp 8339 847
imp 8340 89
imp 8341 89
imp 269 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 3901 3259
= 7156 0
imp 8352 3259
imp 3268 3925
all 8354
all 8355
imp 8356 3289
imp 8357 89
imp 8358 89
imp 269 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
= 1384 1132
imp 8368 89
imp 8367 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8352 89
imp 8375 8325
imp 3964 8376
imp 8377 89
imp 8374 8378
imp 8379 89
imp 8380 89
imp 8353 8381
imp 8382 89
imp 8383 89
imp 8351 8384
imp 8385 89
imp 8350 8386
imp 8336 8387
imp 7805 8388
imp 3964 8389
all 8390
imp 6663 89
imp 4177 1733
imp 6663 1733
imp 2689 4201
all 8395
all 8396
imp 8397 2709
imp 8398 89
imp 8399 89
imp 269 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
= 1384 809
imp 8409 89
imp 8408 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
= 4241 127
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 8392 8420
imp 4240 8421
imp 8422 89
imp 8415 8423
imp 8424 89
imp 8425 89
imp 8394 8426
imp 8427 89
imp 8428 89
imp 8393 8429
imp 8430 89
imp 769 3925
all 8432
all 8433
imp 8434 847
imp 8435 89
imp 8436 89
imp 269 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
= 7407 0
imp 4177 8446
* 1 776
= 8448 0
imp 8449 8446
+ 1533 605
= 184 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 4201
all 8456
all 8457
+ 776 450
s 8459
* 8460 5
s 8461
= 751 8462
imp 8463 89
all 8464
imp 8465 89
* 1 8462
+ 8467 127
= 17 8468
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 8466 8473
imp 8474 89
imp 8475 89
imp 8458 8476
imp 8477 89
imp 8478 89
imp 269 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
= 1384 1029
imp 8488 89
imp 8487 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8449 89
imp 8495 8420
imp 4240 8496
imp 8497 89
imp 8494 8498
imp 8499 89
imp 8500 89
imp 8450 8501
imp 8502 89
imp 8503 89
imp 8447 8504
imp 8505 89
imp 8445 8506
imp 8431 8507
imp 8392 8508
imp 4240 8509
all 8510
all 8511
= 809 0
imp 8513 89
imp 8513 1130
= 1384 1533
imp 8516 89
imp 4576 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
= 4494 127
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 8514 8527
imp 4493 8528
imp 8529 89
imp 8522 8530
imp 8531 89
imp 8532 89
imp 8515 8533
imp 8534 89
imp 8535 89
imp 4562 8536
imp 8537 89
imp 769 4201
all 8539
all 8540
imp 8541 847
imp 8542 89
imp 8543 89
imp 269 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 4452 3259
* 1 809
= 8554 0
imp 8555 3259
imp 3268 4470
all 8557
all 8558
imp 8559 3289
imp 8560 89
imp 8561 89
imp 269 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
= 1384 1534
imp 8571 89
imp 8570 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8555 89
imp 8578 8527
imp 4493 8579
imp 8580 89
imp 8577 8581
imp 8582 89
imp 8583 89
imp 8556 8584
imp 8585 89
imp 8586 89
imp 8553 8587
imp 8588 89
imp 8552 8589
imp 8538 8590
imp 8514 8591
imp 4493 8592
all 8593
all 8594
all 8595
imp 4830 1767
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
= 4747 127
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
imp 1777 8606
imp 4746 8607
imp 8608 89
imp 8601 8609
imp 8610 89
imp 8611 89
imp 1734 8612
imp 8613 89
imp 8614 89
imp 4816 8615
imp 8616 89
imp 769 4470
all 8618
all 8619
imp 8620 847
imp 8621 89
imp 8622 89
imp 269 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 4705 3259
imp 3268 4723
all 8633
all 8634
imp 8635 3289
imp 8636 89
imp 8637 89
imp 269 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 3302
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 3308 8606
imp 4746 8652
imp 8653 89
imp 8651 8654
imp 8655 89
imp 8656 89
imp 3263 8657
imp 8658 89
imp 8659 89
imp 8632 8660
imp 8661 89
imp 8631 8662
imp 8617 8663
imp 1777 8664
imp 4746 8665
all 8666
all 8667
all 8668
all 8669
spec 3328 598 4904
spec 8670 450 8671
spec 8596 5 8672
spec 8512 1 8673
spec 8391 142 8674
spec 8297 127 8675
mp 2298 8676 4904
mp 2311 8677 4904
mp 3393 8678 4904
mp 8247 8679 4904
mp 8067 8223 8680
spec 8014 17 8681
mp 7986 8682 4904
mp 7961 4904 8683
intro 8684
gen 8685
mp 3395 4904 8686
intro 8687
dne 8688
intro 8689
intro 8690
intro 8691
gen 8692
gen 8693
gen 8694
intro 8695
intro 8696
gen 8697
gen 8698
gen 8699
mp 3409 7959 8700
intro 8701
= 148 0
imp 2316 8703
= 905 0
imp 8705 8703
+ 1533 776
= 184 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 2335
all 8712
all 8713
s 1440
* 8715 5
s 8716
= 751 8717
imp 8718 89
all 8719
imp 8720 89
* 1 8717
+ 8722 127
= 17 8723
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
imp 8721 8728
imp 8729 89
imp 8730 89
imp 8714 8731
imp 8732 89
imp 8733 89
imp 269 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
= 3261 7165
imp 8743 89
imp 8742 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8705 89
= 2357 142
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
imp 8750 8755
imp 2298 8756
imp 8757 89
imp 8749 8758
imp 8759 89
imp 8760 89
imp 8706 8761
imp 8762 89
imp 8763 89
imp 8704 8764
imp 8765 89
= 254 51
imp 8767 89
all 8768
imp 8769 89
spec 196 51 4904
= 3668 5
imp 8772 89
all 8773
imp 8774 89
imp 8775 5225
imp 3713 8776
imp 123 5225
imp 1115 8778
all 8779
spec 140 253 4904
spec 8780 598 8781
spec 8777 51 8782
mp 2298 8783 4904
mp 2316 8784 4904
mp 8770 8771 8785
intro 8786
dne 8787
intro 8788
mp 8704 4904 8789
= 0 905
= 246 7165
imp 8792 89
all 8793
imp 8794 89
spec 6437 905 6438
= 246 598
imp 8797 89
all 8798
imp 8799 89
= 246 163
imp 8801 89
all 8802
imp 8803 89
imp 250 8804
imp 579 8805
spec 339 5 4904
spec 8806 450 8807
imp 1799 1408
imp 8809 89
imp 8810 89
imp 269 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 2389 250
imp 8350 250
all 8821
= 246 605
imp 8823 89
all 8824
imp 8825 89
spec 3243 598 4904
spec 5227 598 5232
mp 5221 8828 5234
mp 2298 8829 4904
mp 8826 8827 8830
spec 8822 17 8831
spec 8820 5 8832
mp 8819 8833 4904
mp 332 8808 8834
= 0 450
imp 8836 89
= 2 598
imp 8838 89
all 8839
imp 8840 89
imp 6436 250
imp 112 8842
spec 225 0 4904
spec 8843 450 8844
spec 112 450 4904
mp 8841 8845 8846
refl 0
law 8848
subst 206 0 450 4904 8849
mp 2310 4904 8850
intro 8851
mp 8837 8847 8852
mp 8800 8835 8853
mp 8795 8796 8854
= 1 7165
refl 905
law 8857
subst 8856 905 0 4904 8858
mp 8791 8855 8859
intro 8860
mp 8705 8861 4904
intro 8862
dne 8863
intro 8864
mp 8706 4904 8865
= 7925 3275
imp 8867 89
all 8868
imp 8869 89
+ 3280 7923
= 17 8871
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 8870 8876
imp 8877 89
imp 8878 89
imp 3271 8879
imp 8880 89
imp 8881 89
imp 269 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
* 64 127
= 8891 905
imp 8892 89
imp 8890 8893
imp 8894 89
spec 8747 64 4904
s 2092
+ 8897 1
= 8898 8717
imp 8899 89
all 8900
imp 8901 89
+ 8722 2092
= 17 8903
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 8902 8908
imp 8909 89
imp 8910 89
imp 8714 8911
imp 8912 89
imp 8913 89
imp 269 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 2389 8922
+ 1735 598
= 184 8924
imp 8925 89
all 8926
imp 8927 89
imp 8928 3690
all 8929
all 8930
+ 809 142
s 8932
* 8933 5
s 8934
= 1450 8935
imp 8936 89
all 8937
imp 8938 89
* 1 8935
+ 8940 1448
= 17 8941
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 8939 8946
imp 8947 89
imp 8948 89
imp 8931 8949
imp 8950 89
imp 8951 89
imp 269 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8350 8960
all 8961
+ 2319 598
= 184 8963
imp 8964 89
all 8965
imp 8966 89
imp 8967 3925
all 8968
all 8969
+ 1533 142
s 8971
* 8972 5
s 8973
= 1450 8974
imp 8975 89
all 8976
imp 8977 89
* 1 8974
+ 8979 1448
= 17 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8978 8985
imp 8986 89
imp 8987 89
imp 8970 8988
imp 8989 89
imp 8990 89
imp 269 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8445 8999
all 9000
all 9001
imp 3531 9002
imp 1444 4201
all 9004
all 9005
imp 9006 1468
imp 9007 89
imp 9008 89
imp 269 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 8552 9017
all 9018
all 9019
imp 8350 9020
all 9021
spec 1485 598 4904
spec 9022 142 9023
spec 9003 1 9024
mp 1765 9025 4904
spec 8962 17 9026
spec 8923 5 9027
mp 8819 9028 4904
mp 8890 4904 9029
* 5 17
* 9031 142
= 9032 1
* 5 1384
* 5 142
* 17 9035
= 9036 70
refl 9034
law 9038
subst 9037 1384 450 4904 9039
* 5 127
* 1 9041
= 1 9036
= 9036 1
* 9031 1
* 5 70
= 9045 9046
spec 86 1 4904
spec 85 5 9048
spec 9047 127 9049
* 59 127
* 69 142
= 9052 3261
= 70 1648
spec 66 5 4904
spec 9054 1 9055
refl 9051
law 9057
subst 9053 59 64 9056 9058
= 1 9052
* 163 1
* 127 59
= 9061 9062
all 9063
spec 86 5 4904
spec 9064 1 9065
spec 84 127 9066
subst 9060 9051 9034 9067 9058
subst 9044 9051 8891 9059 9068
subst 9044 8891 9042 9050 9069
subst 9043 9034 9042 9070 9039
subst 9033 9042 9034 9071 9050
subst 9033 9034 905 9040 9072
mp 8892 9030 9073
intro 9074
mp 8895 8896 9075
intro 9076
mp 8749 4904 9077
= 3261 598
imp 9079 89
imp 3531 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 2311 8755
imp 2298 9086
imp 9087 89
imp 9085 9088
imp 9089 89
imp 9090 89
imp 4948 9091
imp 9092 89
imp 9093 89
imp 3517 9094
imp 9095 89
imp 3902 2310
imp 3819 7736
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 7745
imp 9103 89
imp 9104 89
imp 9097 9105
imp 9106 89
imp 9107 89
imp 3784 9108
imp 9109 89
imp 9110 7744
imp 7816 7807
all 9112
imp 8195 8186
all 9114
all 9115
spec 1688 598 4904
spec 9116 450 9117
spec 9113 142 9118
spec 9111 127 9119
mp 9096 9120 4904
mp 2298 9121 4904
mp 2311 9122 4904
intro 9123
intro 9124
mp 8757 9078 9125
intro 9126
mp 8760 8866 9127
intro 9128
mp 8763 8790 9129
intro 9130
intro 9131
mp 1766 4904 4904
intro 9133
intro 9134
mp 1768 4904 9135
intro 9136
dne 9137
mp 1766 9132 9138
intro 9139
mp 1765 4904 4904
intro 9141
intro 9142
mp 1768 4904 9143
intro 9144
dne 9145
mp 1765 9140 9146
intro 9147
mp 1769 9148 4904
mp 8766 4904 9149
intro 9150
gen 9151
mp 1771 4904 9152
intro 9153
dne 9154
intro 9155
mp 1785 4904 4904
intro 9157
intro 9158
mp 1787 4904 9159
intro 9160
dne 9161
mp 1785 9156 9162
intro 9163
mp 1772 4904 4904
intro 9165
intro 9166
mp 1787 4904 9167
intro 9168
dne 9169
mp 1772 9164 9170
intro 9171
mp 1788 4904 4904
intro 9173
intro 9174
mp 1790 4904 9175
intro 9176
dne 9177
mp 1788 9172 9178
intro 9179
mp 1734 4904 4904
intro 9181
intro 9182
mp 1790 4904 9183
intro 9184
dne 9185
mp 1734 9180 9186
intro 9187
mp 1791 4904 4904
intro 9189
intro 9190
mp 1793 4904 9191
intro 9192
dne 9193
mp 1791 9188 9194
intro 9195
mp 1732 4904 4904
intro 9197
intro 9198
mp 1793 4904 9199
intro 9200
dne 9201
mp 1732 9196 9202
intro 9203
mp 1794 9204 4904
intro 9205
intro 9206
intro 9207
intro 9208
gen 9209
gen 9210
gen 9211
gen 9212
gen 9213
gen 9214
mp 3329 8702 9215
intro 9216
imp 1383 250
all 9218
imp 3241 9219
all 9220
imp 1356 250
all 9222
ind 3241
imp 273 968
all 9225
all 9226
imp 9227 1345
imp 9228 89
imp 9229 89
imp 269 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 1116
spec 1358 5 4904
spec 9239 1 9240
mp 1356 9241 4904
subst 6229 1 51 9242 6467
spec 107 51 4904
subst 250 51 1 9243 9244
intro 9245
gen 9246
mp 9223 9224 9247
= 184 1579
imp 9249 89
all 9250
imp 9251 89
imp 9252 1147
all 9253
all 9254
s 649
* 9256 5
s 9257
= 751 9258
imp 9259 89
all 9260
imp 9261 89
* 1 9258
+ 9263 127
= 17 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 9262 9269
imp 9270 89
imp 9271 89
imp 9255 9272
imp 9273 89
imp 9274 89
imp 269 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
= 5 3261
imp 9284 89
imp 1260 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9283 9290
imp 863 1044
all 9292
all 9293
imp 9294 1372
imp 9295 89
imp 9296 89
imp 269 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
* 1 450
= 5 9306
imp 9307 89
imp 1563 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9305 9313
all 9314
spec 1394 17 4904
spec 9315 5 9316
spec 9291 1 9317
mp 1383 9318 4904
mp 1385 4904 4904
intro 9320
intro 9321
mp 1387 4904 9322
intro 9323
dne 9324
subst 1118 5 1384 9325 6225
spec 339 1 4904
spec 338 127 9327
imp 1260 250
spec 9329 1 4904
mp 1161 4904 4904
intro 9331
intro 9332
mp 1387 4904 9333
intro 9334
dne 9335
mp 1161 9330 9336
mp 250 9328 9337
mp 445 9338 4904
subst 250 1384 5 9326 9339
mp 332 4904 9340
intro 9341
gen 9342
mp 1390 9319 9343
intro 9344
dne 9345
intro 9346
gen 9347
intro 9348
gen 9349
mp 9221 9248 9350
intro 9351
gen 9352
mp 3244 9217 9353
intro 9354
s 6
+ 9356 1
= 9357 127
imp 9358 89
all 9359
imp 9360 89
+ 3105 2693
= 184 9362
imp 9363 89
all 9364
imp 9365 89
imp 9366 308
all 9367
all 9368
+ 3114 859
s 9370
* 9371 5
s 9372
= 751 9373
imp 9374 89
all 9375
imp 9376 89
* 1 9373
+ 9378 127
= 17 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 9377 9384
imp 9385 89
imp 9386 89
imp 9369 9387
imp 9388 89
imp 9389 89
imp 269 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 3166
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9403 3232
all 9404
all 9405
imp 9361 9406
imp 3236 9407
all 9408
+ 6559 0
= 184 9410
imp 9411 89
all 9412
imp 9413 89
imp 9414 308
all 9415
all 9416
+ 7140 0
s 9418
* 9419 5
s 9420
= 751 9421
imp 9422 89
all 9423
imp 9424 89
* 1 9421
+ 9426 127
= 17 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 9425 9432
imp 9433 89
imp 9434 89
imp 9417 9435
imp 9436 89
imp 9437 89
imp 269 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 2833
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
= 184 6559
imp 9452 89
all 9453
imp 9454 89
imp 9455 308
all 9456
all 9457
s 7140
* 9459 5
s 9460
= 751 9461
imp 9462 89
all 9463
imp 9464 89
* 1 9461
+ 9466 127
= 17 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9465 9472
imp 9473 89
imp 9474 89
imp 9458 9475
imp 9476 89
imp 9477 89
imp 269 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 1731 1023
imp 1207 1751
all 9488
all 9489
imp 9490 1226
imp 9491 89
imp 9492 89
imp 269 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9501 1262
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9506 2751
imp 9507 89
imp 9508 89
imp 1246 9509
imp 9510 89
imp 9511 89
imp 9487 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 2727 9517
imp 2764 1021
imp 9519 89
imp 9518 9520
imp 9521 89
imp 9522 89
imp 9486 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 119
imp 9451 9529
all 9530
all 9531
imp 332 9532
ind 3236
imp 9486 2833
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 3206 3553
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 3231 2107
imp 9544 9545
= 184 5337
imp 9547 89
all 9548
imp 9549 89
imp 9550 308
all 9551
all 9552
s 6559
* 9554 5
s 9555
= 751 9556
imp 9557 89
all 9558
imp 9559 89
* 1 9556
+ 9561 127
= 17 9562
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 9560 9567
imp 9568 89
imp 9569 89
imp 9553 9570
imp 9571 89
imp 9572 89
imp 269 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9581 3740
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 5188 89
imp 9581 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9592 119
imp 9586 9593
all 9594
= 184 5246
imp 9596 89
all 9597
imp 9598 89
imp 9599 308
all 9600
all 9601
s 3105
* 9603 5
s 9604
= 751 9605
imp 9606 89
all 9607
imp 9608 89
* 1 9605
+ 9610 127
= 17 9611
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
imp 9609 9616
imp 9617 89
imp 9618 89
imp 9602 9619
imp 9620 89
imp 9621 89
imp 269 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 3015
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9630 3042
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 119
imp 9635 9641
all 9642
all 9643
spec 3052 434 4904
spec 9644 127 9645
spec 9595 5 9646
spec 9546 1 9647
imp 858 3553
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
+ 434 0
+ 2092 0
= 9655 1
= 1 2092
= 1087 3261
spec 66 127 4904
spec 9658 17 9659
refl 434
law 9661
subst 9657 434 2220 9660 9662
+ 2220 0
add0 2220
law 9665
+ 1 0
= 9655 9667
refl 9654
law 9669
subst 9668 434 2220 9660 9670
subst 9656 9664 2220 9666 9671
subst 9656 2220 434 9663 9672
subst 9653 9654 434 9673 4904
mp 9539 9648 9674
mp 9528 9675 4904
intro 9676
intro 9677
gen 9678
gen 9679
intro 9680
mp 9533 9534 9681
+ 5337 809
= 184 9683
imp 9684 89
all 9685
imp 9686 89
imp 9687 308
all 9688
all 9689
+ 6559 605
s 9691
* 9692 5
s 9693
= 751 9694
imp 9695 89
all 9696
imp 9697 89
* 1 9694
+ 9699 127
= 17 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
imp 9698 9705
imp 9706 89
imp 9707 89
imp 9690 9708
imp 9709 89
imp 9710 89
imp 269 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9719 9587
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
+ 5246 1533
= 184 9727
imp 9728 89
all 9729
imp 9730 89
imp 9731 308
all 9732
all 9733
s 3106
* 9735 5
s 9736
= 751 9737
imp 9738 89
all 9739
imp 9740 89
* 1 9737
+ 9742 127
= 17 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9741 9748
imp 9749 89
imp 9750 89
imp 9734 9751
imp 9752 89
imp 9753 89
imp 269 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 1289
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
spec 1298 2093 4904
spec 9770 142 9771
+ 7140 649
= 9773 0
imp 9774 1021
= 64 9370
imp 9776 89
imp 4092 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9774 89
imp 9783 3719
imp 3713 9784
imp 9785 89
imp 9782 9786
imp 9787 89
imp 9788 89
imp 9775 9789
imp 9790 89
imp 9791 89
imp 4076 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 2309 9797
imp 9798 4117
imp 9799 89
imp 9800 89
all 9801
= 9370 0
imp 9803 1021
+ 6559 1579
= 64 9805
imp 9806 89
imp 1161 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9803 89
imp 9813 1178
imp 1172 9814
imp 9815 89
imp 9812 9816
imp 9817 89
imp 9818 89
imp 9804 9819
imp 9820 89
imp 9821 89
imp 1129 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 1124 9827
imp 9828 1196
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
+ 2414 386
spec 1202 9834 4904
spec 9833 450 9835
= 127 17
= 142 1
= 13 127
imp 9630 4070
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 8313 1262
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 3973
imp 9850 89
imp 9851 89
imp 2811 9852
imp 9853 89
imp 9854 89
imp 8298 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 3896 9860
imp 3986 1023
imp 9862 89
imp 9861 9863
imp 9864 89
imp 9865 89
imp 9762 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
+ 5328 1735
= 184 9872
imp 9873 89
all 9874
imp 9875 89
imp 9876 308
all 9877
all 9878
s 9683
* 9880 5
s 9881
= 751 9882
imp 9883 89
all 9884
imp 9885 89
* 1 9882
+ 9887 127
= 17 9888
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
imp 9886 9893
imp 9894 89
imp 9895 89
imp 9879 9896
imp 9897 89
imp 9898 89
imp 269 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 8408 1262
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 4249
imp 9913 89
imp 9914 89
imp 2729 9915
imp 9916 89
imp 9917 89
imp 8393 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 4172 9923
imp 4262 1130
imp 9925 89
imp 9924 9926
imp 9927 89
imp 9928 89
imp 9907 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 7515 89
imp 5484 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 2107
imp 9934 9941
+ 5532 2319
= 184 9943
imp 9944 89
all 9945
imp 9946 89
imp 9947 308
all 9948
all 9949
s 9727
* 9951 5
s 9952
= 751 9953
imp 9954 89
all 9955
imp 9956 89
* 1 9953
+ 9958 127
= 17 9959
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 9957 9964
imp 9965 89
imp 9966 89
imp 9950 9967
imp 9968 89
imp 9969 89
imp 269 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 4598
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 5650 119
imp 9983 9984
all 9985
= 3330 605
imp 9987 89
all 9988
imp 9989 89
= 3330 649
imp 9991 89
all 9992
imp 9993 89
= 7551 859
imp 9995 89
all 9996
imp 9997 89
= 7551 5
imp 9999 89
all 10000
imp 10001 89
imp 10002 10002
imp 9998 10003
= 4918 17
imp 10005 89
all 10006
imp 10007 89
= 4918 5
imp 10009 89
all 10010
imp 10011 89
imp 123 10012
imp 10008 10013
all 10014
spec 140 647 4904
spec 10015 647 10016
spec 10004 598 10017
spec 107 647 4904
mp 9994 10018 10019
+ 9256 1
= 10021 605
imp 10022 89
all 10023
imp 10024 89
= 3330 9256
imp 10026 89
all 10027
imp 10028 89
s 859
= 7551 10030
imp 10031 89
all 10032
imp 10033 89
+ 10030 1
= 10035 5
imp 10036 89
all 10037
imp 10038 89
imp 10039 10002
imp 10034 10040
spec 10015 870 10016
spec 10041 598 10042
spec 117 647 4904
mp 10029 10043 10044
mp 10025 10045 4904
mp 9990 10020 10046
mp 9990 4904 10047
spec 9986 5 10048
spec 9942 17 10049
mp 9871 10050 4904
mp 9844 10051 4904
subst 1118 5 17 10052 6225
= 128 127
imp 4367 9807
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 9813 3970
imp 3964 10060
imp 10061 89
imp 10059 10062
imp 10063 89
imp 10064 89
imp 9804 10065
imp 10066 89
imp 10067 89
imp 4351 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 3896 10073
imp 10074 4392
imp 10075 89
imp 10076 206
= 246 649
imp 10078 89
all 10079
imp 10080 89
= 7 776
imp 10082 89
all 10083
imp 10084 89
+ 6559 17
= 10086 0
imp 10087 1021
+ 3105 127
= 64 10089
imp 10090 89
imp 4620 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 10087 89
imp 10097 4246
imp 4240 10098
imp 10099 89
imp 10096 10100
imp 10101 89
imp 10102 89
imp 10088 10103
imp 10104 89
imp 10105 89
imp 4604 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 4172 10111
imp 10112 4645
imp 10113 89
imp 10114 206
all 10115
imp 10085 10116
imp 250 10117
* 1533 127
+ 10119 17
= 10120 0
imp 10121 1021
* 1735 142
+ 10123 127
= 64 10124
imp 10125 89
imp 4872 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10121 89
imp 10132 4499
imp 4493 10133
imp 10134 89
imp 10131 10135
imp 10136 89
imp 10137 89
imp 10122 10138
imp 10139 89
imp 10140 89
imp 4858 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 4447 10146
imp 10147 4894
imp 10148 89
imp 10149 206
all 10150
imp 5782 10151
imp 250 10152
all 10153
spec 3103 598 4904
spec 10154 450 10155
spec 10118 647 10156
spec 327 142 4904
mp 10081 10157 10158
mp 10025 10159 4904
spec 10077 1 10160
mp 9800 10161 4904
subst 6229 1 0 10162 6467
subst 10054 0 1 10163 7329
subst 9839 17 5 10053 10164
+ 7140 450
s 10166
= 10167 0
imp 10168 1021
= 64 3116
imp 10170 89
imp 4092 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10168 89
imp 10177 3719
imp 3713 10178
imp 10179 89
imp 10176 10180
imp 10181 89
imp 10182 89
imp 10169 10183
imp 10184 89
imp 10185 89
imp 4076 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 2309 10191
imp 10192 4117
imp 10193 89
= 184 9951
imp 10195 89
all 10196
imp 10197 89
imp 10198 308
all 10199
all 10200
s 9735
* 10202 5
s 10203
= 751 10204
imp 10205 89
all 10206
imp 10207 89
* 1 10204
+ 10209 127
= 17 10210
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
imp 10208 10215
imp 10216 89
imp 10217 89
imp 10201 10218
imp 10219 89
imp 10220 89
imp 269 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 3901 2310
imp 3789 3925
all 10231
all 10232
imp 10233 3808
imp 10234 89
imp 10235 89
imp 269 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 10244 1262
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 3973
imp 10250 89
imp 10251 89
imp 3785 10252
imp 10253 89
imp 10254 89
imp 10230 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 3896 10260
imp 3986 1733
imp 10262 89
imp 10261 10263
imp 10264 89
imp 10265 89
imp 10229 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
s 9872
= 184 10272
imp 10273 89
all 10274
imp 10275 89
imp 10276 308
all 10277
all 10278
s 9880
* 10280 5
s 10281
= 751 10282
imp 10283 89
all 10284
imp 10285 89
* 1 10282
+ 10287 127
= 17 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 10286 10293
imp 10294 89
imp 10295 89
imp 10279 10296
imp 10297 89
imp 10298 89
imp 269 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 5521
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
= 3116 0
imp 10313 1021
= 64 9692
imp 10315 89
imp 4367 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10313 89
imp 10322 3970
imp 3964 10323
imp 10324 89
imp 10321 10325
imp 10326 89
imp 10327 89
imp 10314 10328
imp 10329 89
imp 10330 89
imp 4351 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 3896 10336
imp 10337 4392
imp 10338 89
= 142 25
imp 10339 10340
imp 10312 10341
imp 9934 10342
imp 4452 2310
imp 3789 4470
all 10345
all 10346
imp 10347 3808
imp 10348 89
imp 10349 89
imp 269 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 1262
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 4502
imp 10364 89
imp 10365 89
imp 3785 10366
imp 10367 89
imp 10368 89
imp 10344 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 4447 10374
imp 4515 1733
imp 10376 89
imp 10375 10377
imp 10378 89
imp 10379 89
imp 9978 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
s 9943
= 184 10386
imp 10387 89
all 10388
imp 10389 89
imp 10390 308
all 10391
all 10392
s 9951
* 10394 5
s 10395
= 751 10396
imp 10397 89
all 10398
imp 10399 89
* 1 10396
+ 10401 127
= 17 10402
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 10400 10407
imp 10408 89
imp 10409 89
imp 10393 10410
imp 10411 89
imp 10412 89
imp 269 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 4598
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
= 9692 0
imp 10427 1021
= 64 9735
imp 10429 89
imp 4620 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10427 89
imp 10436 4246
imp 4240 10437
imp 10438 89
imp 10435 10439
imp 10440 89
imp 10441 89
imp 10428 10442
imp 10443 89
imp 10444 89
imp 4604 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 4172 10450
imp 10451 4645
imp 10452 89
imp 10453 6868
imp 10426 10454
imp 10385 10455
all 10456
+ 5653 3674
= 184 10458
imp 10459 89
all 10460
imp 10461 89
imp 10462 308
all 10463
all 10464
* 10272 5
s 10466
= 751 10467
imp 10468 89
all 10469
imp 10470 89
* 1 10467
+ 10472 127
= 17 10473
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
imp 10471 10478
imp 10479 89
imp 10480 89
imp 10465 10481
imp 10482 89
imp 10483 89
imp 269 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 10492 4773
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
s 10458
= 184 10498
imp 10499 89
all 10500
imp 10501 89
imp 10502 308
all 10503
all 10504
s 10272
* 10506 5
s 10507
= 751 10508
imp 10509 89
all 10510
imp 10511 89
* 1 10508
+ 10513 127
= 17 10514
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
imp 10512 10519
imp 10520 89
imp 10521 89
imp 10505 10522
imp 10523 89
imp 10524 89
imp 269 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10533 4852
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
= 9735 0
imp 10539 1021
= 64 9880
imp 10541 89
imp 4872 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10539 89
imp 10548 4499
imp 4493 10549
imp 10550 89
imp 10547 10551
imp 10552 89
imp 10553 89
imp 10540 10554
imp 10555 89
imp 10556 89
imp 4858 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 4447 10562
imp 10563 4894
imp 10564 89
imp 10565 2877
imp 10538 10566
imp 10497 10567
all 10568
all 10569
+ 5783 3909
= 184 10571
imp 10572 89
all 10573
imp 10574 89
imp 10575 308
all 10576
all 10577
* 10386 5
s 10579
= 751 10580
imp 10581 89
all 10582
imp 10583 89
* 1 10580
+ 10585 127
= 17 10586
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
imp 10584 10591
imp 10592 89
imp 10593 89
imp 10578 10594
imp 10595 89
imp 10596 89
imp 269 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10605 2769
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
s 10571
= 184 10611
imp 10612 89
all 10613
imp 10614 89
imp 10615 308
all 10616
all 10617
s 10386
* 10619 5
s 10620
= 751 10621
imp 10622 89
all 10623
imp 10624 89
* 1 10621
+ 10626 127
= 17 10627
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 10625 10632
imp 10633 89
imp 10634 89
imp 10618 10635
imp 10636 89
imp 10637 89
imp 269 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10646 2833
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
= 9880 0
imp 10652 1021
= 64 9951
imp 10654 89
imp 1563 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10652 89
imp 10661 1571
imp 1532 10662
imp 10663 89
imp 10660 10664
imp 10665 89
imp 10666 89
imp 10653 10667
imp 10668 89
imp 10669 89
imp 2846 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 2845 10675
imp 10676 2874
imp 10677 89
imp 10678 2877
imp 10651 10679
imp 10610 10680
all 10681
all 10682
all 10683
+ 2455 142
spec 2884 10685 4904
spec 10684 598 10686
spec 10570 5 10687
spec 10457 127 10688
spec 10343 1 10689
mp 9871 10690 4904
imp 858 5521
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
+ 2455 647
s 10685
= 9773 1
+ 142 5009
+ 51 10700
= 1 10167
= 10167 1
+ 10700 51
+ 450 5022
+ 10705 51
= 10706 1
+ 51 5009
+ 142 10708
spec 6533 5009 6539
+ 5009 51
+ 142 10711
+ 5022 51
+ 450 10713
= 10714 1627
+ 5022 1
= 10716 5024
spec 15 5009 4904
spec 10717 51 10718
refl 10712
law 10720
subst 10715 10711 10708 10719 10721
+ 10705 1
+ 450 10716
= 10723 10724
+ 598 5
+ 10726 1
= 10727 6534
all 10728
spec 23 142 4904
spec 10729 5009 10730
spec 10725 51 10731
subst 10707 10712 10709 10722 10732
subst 10707 10709 10701 10710 10733
s 10700
= 1 10706
+ 10700 0
s 10737
+ 10705 0
s 10739
= 10740 208
add0 10700
law 10742
refl 10738
law 10744
subst 10741 10737 10700 10743 10745
addS 10700 0
law 10747
subst 10707 10738 10735 10746 10748
refl 10704
law 10750
subst 10736 10704 10735 10749 10751
= 10167 208
= 10166 1
+ 5009 142
spec 10717 142 10718
= 10166 6496
= 2357 7156
spec 66 598 4904
spec 10758 450 10759
refl 10685
law 10761
subst 10757 2455 5009 10760 10762
subst 10754 10755 10700 10756 10763
refl 10698
law 10765
subst 10753 10685 10700 10764 10766
subst 10703 10735 10704 10752 10767
subst 10703 10704 10701 10734 10768
subst 10702 10698 10701 10769 10766
+ 5009 6480
+ 51 450
+ 5022 10772
= 10773 1
+ 51 10755
+ 5022 450
+ 51 10776
= 10777 246
refl 10775
law 10779
subst 10778 10755 10700 10756 10780
+ 5022 246
+ 51 10716
= 10782 10783
* 605 776
+ 10785 8
+ 10785 1
+ 5 10787
= 10786 10788
all 10789
spec 34 5009 4904
spec 10790 51 10791
spec 10784 142 10792
subst 10774 10775 10701 10781 10793
+ 5009 647
+ 5022 649
= 10796 10716
= 649 1
= 1 6493
= 6493 1
+ 142 0
s 10801
+ 450 0
s 10803
= 10804 208
add0 142
law 10806
refl 10802
law 10808
subst 10805 10801 142 10807 10809
addS 142 0
law 10811
subst 10800 10802 647 10810 10812
refl 6469
law 10814
subst 10799 6469 647 10813 10815
subst 10798 6469 6480 6499 10816
refl 10795
law 10818
subst 10797 647 6480 10817 10819
+ 1 649
= 9773 10821
refl 10697
law 10823
subst 10822 2455 5009 10760 10824
subst 10699 10795 10771 10820 10825
subst 10699 10771 10701 10794 10826
subst 10699 10701 10698 10770 10827
subst 10696 10697 10698 10828 4904
mp 10271 10691 10829
subst 5319 10697 10698 10828 4904
mp 10194 10830 10831
subst 9838 8 17 10165 10832
mp 9837 4904 10833
intro 10834
gen 10835
mp 9802 9836 10836
intro 10837
dne 10838
mp 37 4904 10839
intro 10840
gen 10841
mp 9726 9772 10842
intro 10843
dne 10844
intro 10845
intro 10846
gen 10847
gen 10848
intro 10849
intro 10850
gen 10851
mp 9409 9682 10852
gen 10853
gen 10854
mp 3239 9355 10855
intro 10856
= 341 531
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
= 59 2093
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
= 3072 0
imp 10868 1021
= 64 10685
imp 10870 89
imp 1161 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
imp 10868 89
imp 10877 1178
imp 1172 10878
imp 10879 89
imp 10876 10880
imp 10881 89
imp 10882 89
imp 10869 10883
imp 10884 89
imp 10885 89
imp 1129 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 1124 10891
imp 10892 1196
imp 10893 89
imp 10894 206
all 10895
imp 10867 10896
spec 3064 1868 4904
spec 10897 17 10898
spec 196 1 4904
imp 721 201
imp 2149 10901
= 751 17
imp 10903 89
all 10904
imp 10905 89
= 751 5
imp 10907 89
all 10908
imp 10909 89
imp 123 10910
imp 10906 10911
all 10912
spec 140 208 4904
spec 10913 17 10914
spec 10902 1 10915
mp 509 10916 4904
imp 207 721
imp 1091 10918
spec 3068 17 4904
spec 10919 1 10920
= 341 434
imp 10922 89
all 10923
imp 10924 89
= 1087 2092
imp 10926 89
all 10927
imp 10928 89
+ 2092 5
= 1087 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 1091
imp 10929 10935
= 1566 18
imp 10937 89
all 10938
imp 10939 89
imp 10940 1570
imp 1659 10941
all 10942
spec 1947 17 4904
spec 10943 69 10944
spec 10936 1 10945
= 69 69
spec 10923 5 4904
refl 69
law 10949
mp 10947 10948 10950
intro 10951
mp 10925 10946 10952
mp 10861 10953 4904
mp 1177 10921 10954
spec 6437 1 6438
mp 250 10956 4904
subst 6229 1 0 4904 6467
mp 6435 10957 10958
intro 10959
mp 207 10955 10960
mp 136 10917 10961
mp 195 10900 10962
intro 10963
mp 10862 10899 10964
intro 10965
intro 10966
gen 10967
gen 10968
gen 10969
mp 3104 10857 10970
intro 10971
+ 163 1
= 10973 17
imp 10974 89
all 10975
imp 10976 89
= 128 163
imp 10978 89
all 10979
imp 10980 89
= 143 161
imp 10982 89
all 10983
imp 10984 89
= 162 5
imp 10986 89
all 10987
imp 10988 89
imp 10989 721
imp 10985 10990
= 1627 17
imp 10992 89
all 10993
imp 10994 89
= 1627 5
imp 10996 89
all 10997
imp 10998 89
imp 123 10999
imp 10995 11000
all 11001
spec 140 17 4904
spec 11002 70 11003
spec 10991 5 11004
= 143 1998
imp 11006 89
all 11007
imp 11008 89
imp 250 11009
spec 362 17 4904
spec 11010 1 11011
spec 8843 1 8844
spec 112 1 4904
mp 112 11013 11014
subst 206 0 1 4904 8849
mp 206 4904 11016
intro 11017
mp 6436 11015 11018
mp 250 11012 11019
mp 10981 11005 11020
= 163 1
imp 11022 10989
spec 125 70 4904
spec 11023 5 11024
mp 1305 11025 4904
mp 10977 11021 11026
intro 11027
* 17 0
mul0 17
law 11030
= 163 341
refl 70
law 11033
subst 11032 1 0 4904 11034
subst 11022 11029 0 11031 11035
= 1 163
subst 11037 70 5 4904 11034
subst 2107 70 0 11036 11038
mp 1021 4904 11039
intro 11040
mp 207 11028 11041
mp 132 4904 11042
intro 11043
gen 11044
mp 1307 4904 11045
intro 11046
dne 11047
intro 11048
intro 11049
gen 11050
gen 11051
mp 3069 10972 11052
intro 11053
mp 1195 4904 4904
intro 11055
intro 11056
mp 1197 4904 11057
intro 11058
dne 11059
mp 1194 11060 4904
mp 206 4904 11061
intro 11062
imp 2964 206
= 70 127
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
imp 1563 1076
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 1086 1571
imp 1532 11075
imp 11076 89
imp 11074 11077
imp 11078 89
imp 11079 89
imp 1024 11080
imp 11081 89
imp 11082 89
imp 2846 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 11088 206
all 11089
imp 1178 11090
spec 3058 5 4904
spec 11091 17 11092
mp 11069 11093 4904
spec 11064 1 11094
mp 1193 4904 4904
intro 11096
intro 11097
mp 1197 4904 11098
intro 11099
dne 11100
mp 1124 11101 4904
mp 1192 11095 11102
mp 206 4904 11103
intro 11104
mp 1194 11063 11105
intro 11106
dne 11107
intro 11108
gen 11109
intro 11110
gen 11111
gen 11112
mp 3065 11054 11113
intro 11114
imp 1020 1697
imp 1023 1697
imp 273 1044
all 11118
all 11119
imp 11120 1345
imp 11121 89
imp 11122 89
imp 269 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
= 1384 127
imp 11132 89
imp 11131 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 2024 89
imp 1086 11139
imp 1085 11140
imp 11141 89
imp 11138 11142
imp 11143 89
imp 11144 89
imp 11117 11145
imp 11146 89
imp 11147 89
imp 11116 11148
imp 11149 89
imp 1631 1697
imp 1130 1697
imp 273 1549
all 11153
all 11154
imp 11155 1345
imp 11156 89
imp 11157 89
imp 269 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
imp 11166 1163
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 2893
imp 11172 89
imp 11173 89
imp 11152 11174
imp 11175 89
imp 11176 89
imp 11151 11177
imp 11178 89
imp 11179 1023
imp 1671 11180
= 1384 598
imp 11182 89
imp 3531 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
= 2357 127
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
imp 2311 11193
imp 2298 11194
imp 11195 89
imp 11188 11196
imp 11197 89
imp 11198 89
imp 4948 11199
imp 11200 89
imp 11201 89
imp 3517 11202
imp 11203 89
= 142 5
imp 3393 11205
imp 11204 11206
all 11207
all 11208
imp 3902 1130
= 1384 605
imp 11211 89
imp 3704 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
= 3714 127
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 7742 11222
imp 3713 11223
imp 11224 89
imp 11217 11225
imp 11226 89
imp 11227 89
imp 11210 11228
imp 11229 89
imp 11230 89
imp 3673 11231
imp 11232 89
imp 7753 1834
imp 11233 11234
all 11235
all 11236
all 11237
imp 8313 1767
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 1777 8325
imp 3964 11244
imp 11245 89
imp 11243 11246
imp 11247 89
imp 11248 89
imp 1734 11249
imp 11250 89
imp 11251 89
imp 8298 11252
imp 11253 89
imp 4367 1812
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 1777 3970
imp 3964 11260
imp 11261 89
imp 11259 11262
imp 11263 89
imp 11264 89
imp 1796 11265
imp 11266 89
imp 11267 89
imp 4351 11268
imp 11269 89
imp 11270 1834
imp 11254 11271
all 11272
all 11273
all 11274
all 11275
spec 1841 127 4904
spec 11276 17 11277
spec 11238 5 11278
spec 11209 1 11279
spec 1837 0 11280
spec 11181 17 11281
mp 1103 11282 4904
intro 8849
mp 11116 4904 11284
mp 11117 4904 11284
imp 273 1147
all 11287
all 11288
imp 11289 312
imp 11290 89
imp 11291 89
imp 269 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
* 51 17
= 11301 17
imp 11302 89
imp 11300 11303
imp 11304 89
spec 11136 51 4904
spec 934 127 4904
mp 11300 4904 11307
spec 56 17 4904
mp 11302 11308 11309
intro 11310
mp 11305 11306 11311
intro 11312
mp 11138 4904 11313
intro 4904
intro 11315
mp 11141 11314 11316
intro 11317
mp 11144 11286 11318
intro 11319
mp 11147 11285 11320
intro 11321
mp 11150 11283 11322
mp 1021 4904 11323
intro 11324
gen 11325
mp 1105 4904 11326
intro 11327
dne 11328
intro 11329
gen 11330
intro 11331
gen 11332
gen 11333
mp 3059 11115 11334
intro 11335
imp 2720 2833
imp 11337 89
imp 11338 89
all 11339
imp 2316 2310
imp 1023 2310
imp 3789 2335
all 11343
all 11344
imp 11345 3808
imp 11346 89
imp 11347 89
imp 269 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11356 1076
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 1086 2399
imp 2298 11362
imp 11363 89
imp 11361 11364
imp 11365 89
imp 11366 89
imp 11342 11367
imp 11368 89
imp 11369 89
imp 11341 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 2590 11375
imp 2592 1733
imp 11377 89
imp 11376 11378
imp 11379 89
imp 2550 1076
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11385 11364
imp 11386 89
imp 11387 89
imp 1024 11388
imp 11389 89
imp 11390 89
imp 2536 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 2590 11396
imp 11397 2604
imp 11398 89
imp 11399 9838
imp 11380 11400
imp 5167 1163
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
imp 1173 3719
imp 3713 11407
imp 11408 89
imp 11406 11409
imp 11410 89
imp 11411 89
imp 1633 11412
imp 11413 89
imp 11414 89
imp 5153 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 2309 11420
imp 11421 5186
imp 11422 89
imp 4092 1163
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 11409
imp 11429 89
imp 11430 89
imp 1131 11431
imp 11432 89
imp 11433 89
imp 4076 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 2309 11439
imp 11440 4117
imp 11441 89
imp 11442 119
imp 11423 11443
all 11444
spec 2974 1 4904
spec 2973 142 11446
spec 11445 127 11447
spec 11401 17 11448
imp 11356 1262
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 3151
imp 11455 89
imp 11456 89
imp 3785 11457
imp 11458 89
imp 11459 89
imp 11341 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 2590 11465
imp 11466 11378
imp 11467 89
= 648 2695
imp 11469 89
all 11470
imp 11471 89
+ 2700 142
= 17 11473
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
imp 11472 11478
imp 11479 89
imp 11480 89
imp 2692 11481
imp 11482 89
imp 11483 89
imp 269 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 3789 308
all 11493
all 11494
= 3330 3794
imp 11496 89
all 11497
imp 11498 89
+ 3799 450
= 17 11500
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
imp 11499 11505
imp 11506 89
imp 11507 89
imp 11495 11508
imp 11509 89
imp 11510 89
imp 269 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11495 3808
imp 11520 89
imp 11521 89
imp 269 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 11530 2107
imp 11519 11531
imp 3908 308
all 11533
all 11534
= 648 3930
imp 11536 89
all 11537
imp 11538 89
+ 3935 142
= 17 11540
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
imp 11539 11545
imp 11546 89
imp 11547 89
imp 11535 11548
imp 11549 89
imp 11550 89
imp 269 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11535 3944
imp 11560 89
imp 11561 89
imp 269 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11570 119
imp 11559 11571
all 11572
spec 2684 450 4904
spec 11573 5 11574
spec 11532 1 11575
mp 11492 11576 4904
mp 2720 11577 4904
subst 11468 5 1 11578 4904
mp 2768 11449 11579
mp 2832 11580 4904
intro 11581
mp 2832 4904 4904
intro 11583
intro 11584
mp 11337 4904 11585
intro 11586
dne 11587
mp 2832 11582 11588
intro 11589
mp 2720 4904 4904
intro 11591
intro 11592
mp 11337 4904 11593
intro 11594
dne 11595
mp 2720 11590 11596
intro 11597
mp 11338 11598 4904
mp 9837 4904 11599
intro 11600
gen 11601
mp 11340 4904 11602
intro 11603
dne 11604
intro 11605
mp 3014 4904 4904
intro 11607
intro 11608
mp 3016 4904 11609
intro 11610
dne 11611
mp 3014 11606 11612
intro 11613
mp 2989 4904 4904
intro 11615
intro 11616
mp 3016 4904 11617
intro 11618
dne 11619
mp 2989 11614 11620
intro 11621
mp 3017 11622 4904
mp 37 4904 11623
intro 11624
gen 11625
mp 3019 4904 11626
intro 11627
dne 11628
intro 11629
intro 11630
gen 11631
gen 11632
gen 11633
gen 11634
mp 3053 11336 11635
intro 11636
mp 2966 4904 4904
intro 11638
intro 11639
mp 2968 4904 11640
intro 11641
dne 11642
mp 1284 11643 4904
subst 6229 1 0 11644 6467
mp 1285 4904 4904
intro 11646
intro 11647
mp 2947 4904 11648
intro 11649
dne 11650
mp 1284 11651 4904
subst 2107 0 1 11645 11652
mp 119 4904 11653
intro 11654
imp 1606 2516
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 2311 1571
imp 1532 11661
imp 11662 89
imp 11660 11663
imp 11664 89
imp 11665 89
imp 2318 11666
imp 11667 89
imp 11668 89
imp 2990 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 1563 2516
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 11663
imp 11680 89
imp 11681 89
imp 3380 11682
imp 11683 89
imp 11684 89
imp 2846 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
imp 11690 2107
imp 11674 11691
imp 9501 7736
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 7742 1822
imp 1776 11698
imp 11699 89
imp 11697 11700
imp 11701 89
imp 11702 89
imp 8248 11703
imp 11704 89
imp 11705 89
imp 9487 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 1810 7736
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 11700
imp 11717 89
imp 11718 89
imp 7734 11719
imp 11720 89
imp 11721 89
imp 1795 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 11727 119
imp 11711 11728
all 11729
imp 2550 1163
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11735 5128
imp 11736 89
imp 11737 89
imp 1131 11738
imp 11739 89
imp 11740 89
imp 2536 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 119
imp 5139 11747
all 11748
all 11749
spec 2925 17 4904
spec 11750 127 11751
spec 11730 5 11752
spec 11692 1 11753
mp 2946 4904 4904
intro 11755
intro 11756
mp 2947 4904 11757
intro 11758
dne 11759
mp 1244 11760 4904
mp 2945 11754 11761
mp 2965 4904 4904
intro 11763
intro 11764
mp 2968 4904 11765
intro 11766
dne 11767
mp 1244 11768 4904
mp 2964 11762 11769
mp 119 4904 11770
intro 11771
mp 1284 11655 11772
intro 11773
dne 11774
intro 11775
intro 11776
gen 11777
gen 11778
gen 11779
gen 11780
mp 2975 11637 11781
intro 11782
imp 9501 1812
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11788 1825
imp 11789 89
imp 11790 89
imp 2375 11791
imp 11792 89
imp 11793 89
imp 9487 11794
imp 11795 89
imp 11796 89
all 11797
= 1648 450
imp 11799 89
imp 1765 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
= 1778 17
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
imp 1777 11810
imp 1776 11811
imp 11812 89
imp 11805 11813
imp 11814 89
imp 11815 89
imp 1734 11816
imp 11817 89
imp 11818 89
imp 1732 11819
imp 11820 89
imp 2349 2516
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 11826 2524
imp 11827 89
imp 11828 89
imp 2318 11829
imp 11830 89
imp 11831 89
imp 2317 11832
imp 11833 89
= 142 127
imp 11834 11835
imp 11204 11836
= 3261 605
imp 11838 89
imp 3819 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
= 3714 142
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
imp 7742 11849
imp 3713 11850
imp 11851 89
imp 11844 11852
imp 11853 89
imp 11854 89
imp 9097 11855
imp 11856 89
imp 11857 89
imp 3784 11858
imp 11859 89
= 450 5
imp 7753 11861
imp 11860 11862
all 11863
imp 4178 3902
imp 3955 8315
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 8328
imp 11871 89
imp 11872 89
imp 11865 11873
imp 11874 89
imp 11875 89
imp 3903 11876
imp 11877 89
= 598 5
imp 7816 11879
imp 11878 11880
all 11881
all 11882
imp 6663 1130
imp 4323 8410
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
imp 11889 8423
imp 11890 89
imp 11891 89
imp 11884 11892
imp 11893 89
imp 11894 89
imp 4309 11895
imp 11896 89
imp 6663 1021
= 64 809
imp 11899 89
imp 4620 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 8392 4246
imp 4240 11906
imp 11907 89
imp 11905 11908
imp 11909 89
imp 11910 89
imp 11898 11911
imp 11912 89
imp 11913 89
imp 4604 11914
imp 11915 89
imp 11916 1834
imp 11897 11917
all 11918
all 11919
all 11920
imp 4576 1767
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 1777 8527
imp 4493 11927
imp 11928 89
imp 11926 11929
imp 11930 89
imp 11931 89
imp 1734 11932
imp 11933 89
imp 11934 89
imp 4562 11935
imp 11936 89
imp 4872 1812
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 1777 4499
imp 4493 11943
imp 11944 89
imp 11942 11945
imp 11946 89
imp 11947 89
imp 1796 11948
imp 11949 89
imp 11950 89
imp 4858 11951
imp 11952 89
imp 11953 1834
imp 11937 11954
all 11955
all 11956
all 11957
all 11958
spec 1841 450 4904
spec 11959 142 11960
spec 11921 127 11961
spec 11883 5 11962
spec 11864 17 11963
spec 11837 1 11964
mp 11821 11965 4904
mp 11796 11966 4904
mp 9837 4904 11967
intro 11968
gen 11969
mp 11798 4904 11970
intro 11971
dne 11972
mp 37 4904 11973
intro 11974
gen 11975
mp 2903 4904 11976
intro 11977
dne 11978
intro 11979
intro 11980
gen 11981
gen 11982
gen 11983
gen 11984
mp 2926 11783 11985
intro 11986
= 17 150
= 184 3856
imp 11989 89
all 11990
imp 11991 89
imp 11992 308
all 11993
all 11994
s 3479
* 11996 5
s 11997
= 751 11998
imp 11999 89
all 12000
imp 12001 89
* 1 11998
+ 12003 127
= 17 12004
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 12002 12009
imp 12010 89
imp 12011 89
imp 11995 12012
imp 12013 89
imp 12014 89
imp 269 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 3553
imp 12024 89
imp 12025 89
all 12026
= 127 148
+ 17 142
+ 450 127
= 1 12030
spec 6497 17 6498
refl 148
law 12033
subst 12031 148 12029 12032 12034
imp 3604 1130
imp 2349 3607
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 3616
imp 12042 89
imp 12043 89
imp 12036 12044
imp 12045 89
imp 12046 89
imp 2317 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 2590 12052
imp 12053 2594
imp 12054 89
* 1579 17
= 12056 0
imp 12057 1733
* 2693 127
= 64 12059
imp 12060 89
imp 3531 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12057 89
imp 12067 2399
imp 2298 12068
imp 12069 89
imp 12066 12070
imp 12071 89
imp 12072 89
imp 12058 12073
imp 12074 89
imp 12075 89
imp 3517 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 2590 12081
imp 12082 3550
imp 12083 89
= 12059 0
imp 12085 2310
* 3479 142
= 64 12087
imp 12088 89
imp 3819 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12085 89
imp 12095 3719
imp 3713 12096
imp 12097 89
imp 12094 12098
imp 12099 89
imp 12100 89
imp 12086 12101
imp 12102 89
imp 12103 89
imp 3784 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 2309 12109
imp 12110 3838
imp 12111 89
imp 3672 1733
imp 4077 1733
imp 2689 3690
all 12115
all 12116
imp 12117 2709
imp 12118 89
imp 12119 89
imp 269 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12128 4094
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
imp 12133 4103
imp 12134 89
imp 12135 89
imp 12114 12136
imp 12137 89
imp 12138 89
imp 12113 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
imp 2309 12144
imp 3735 1130
imp 12146 89
imp 12145 12147
imp 12148 89
= 142 128
imp 11442 12150
imp 12149 12151
imp 12112 12152
= 12087 0
imp 12154 3902
* 2775 450
= 64 12156
imp 12157 89
imp 3955 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12154 89
imp 12164 3970
imp 3964 12165
imp 12166 89
imp 12163 12167
imp 12168 89
imp 12169 89
imp 12155 12170
imp 12171 89
imp 12172 89
imp 3903 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 3896 12178
imp 12179 3988
imp 12180 89
imp 4352 1023
imp 5298 4369
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 12187 4378
imp 12188 89
imp 12189 89
imp 12182 12190
imp 12191 89
imp 12192 89
imp 5284 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 3896 12198
imp 12199 5317
imp 12200 89
imp 11270 89
all 12202
imp 12203 89
imp 3896 12204
imp 12205 4392
imp 12206 89
= 450 8
imp 12207 12208
imp 12201 12209
imp 12181 12210
all 12211
= 12156 0
imp 12213 1130
* 3856 598
= 64 12215
imp 12216 89
imp 4323 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 12213 89
imp 12223 4246
imp 4240 12224
imp 12225 89
imp 12222 12226
imp 12227 89
imp 12228 89
imp 12214 12229
imp 12230 89
imp 12231 89
imp 4309 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
imp 4172 12237
imp 12238 4342
imp 12239 89
imp 4605 1023
imp 6265 4622
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 4631
imp 12247 89
imp 12248 89
imp 12241 12249
imp 12250 89
imp 12251 89
imp 6250 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 4172 12257
imp 12258 7513
imp 12259 89
imp 4172 7876
imp 12261 4645
imp 12262 89
imp 12263 2567
imp 12260 12264
imp 12240 12265
all 12266
all 12267
* 3856 142
= 12269 0
imp 12270 1130
* 3746 450
= 64 12272
imp 12273 89
imp 4576 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12270 89
imp 12280 4499
imp 4493 12281
imp 12282 89
imp 12279 12283
imp 12284 89
imp 12285 89
imp 12271 12286
imp 12287 89
imp 12288 89
imp 4562 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 4447 12294
imp 12295 4595
imp 12296 89
= 3856 0
imp 12298 1023
= 64 3746
imp 12300 89
imp 5623 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12298 89
imp 12307 4499
imp 4493 12308
imp 12309 89
imp 12306 12310
imp 12311 89
imp 12312 89
imp 12299 12313
imp 12314 89
imp 12315 89
imp 5609 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 4447 12321
imp 12322 5642
imp 12323 89
imp 11953 89
all 12325
imp 12326 89
imp 4447 12327
imp 12328 4894
imp 12329 89
imp 12330 2567
imp 12324 12331
imp 12297 12332
all 12333
all 12334
all 12335
imp 207 12336
imp 3613 12337
imp 4830 2494
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
imp 2463 4752
imp 4746 12344
imp 12345 89
imp 12343 12346
imp 12347 89
imp 12348 89
imp 2492 12349
imp 12350 89
imp 12351 89
imp 4816 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 4700 12357
imp 12358 4849
imp 12359 89
imp 5744 2516
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 2311 4752
imp 4746 12366
imp 12367 89
imp 12365 12368
imp 12369 89
imp 12370 89
imp 2514 12371
imp 12372 89
imp 12373 89
imp 5730 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 4700 12379
imp 12380 5763
imp 12381 89
imp 4700 8214
imp 12383 7017
imp 12384 89
imp 12385 2567
imp 12382 12386
imp 12360 12387
all 12388
all 12389
all 12390
imp 207 12391
imp 1268 12392
all 12393
spec 2616 450 4904
spec 12394 859 12395
spec 12338 5 12396
mp 6354 12397 6444
= 0 5
spec 6437 5 6438
= 648 3794
imp 12401 89
all 12402
imp 12403 89
+ 3799 142
= 17 12405
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
imp 12404 12410
imp 12411 89
imp 12412 89
imp 11495 12413
imp 12414 89
imp 12415 89
imp 269 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 11570 250
spec 2668 598 4904
spec 12425 5 12426
mp 12424 12427 4904
mp 332 12400 12428
subst 1118 5 0 4904 6225
mp 12399 12429 12430
intro 12431
mp 1268 12398 12432
spec 12268 127 12433
spec 12212 17 12434
spec 12153 142 12435
s 12087
+ 12437 1
= 12438 11998
imp 12439 89
all 12440
imp 12441 89
+ 12003 12087
= 17 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 12442 12448
imp 12449 89
imp 12450 89
imp 11995 12451
imp 12452 89
imp 12453 89
imp 269 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
= 184 3746
imp 12463 89
all 12464
imp 12465 89
imp 12466 308
all 12467
all 12468
s 2775
* 12470 5
s 12471
= 648 12472
imp 12473 89
all 12474
imp 12475 89
* 1 12472
+ 12477 142
= 17 12478
imp 12479 89
all 12480
imp 12481 89
imp 12482 89
imp 12476 12483
imp 12484 89
imp 12485 89
imp 12469 12486
imp 12487 89
imp 12488 89
imp 269 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
= 751 12472
imp 12498 89
all 12499
imp 12500 89
+ 12477 127
= 17 12502
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 12501 12507
imp 12508 89
imp 12509 89
imp 12469 12510
imp 12511 89
imp 12512 89
imp 269 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 119
imp 12497 12522
= 184 3847
imp 12524 89
all 12525
imp 12526 89
imp 12527 308
all 12528
all 12529
s 3856
* 12531 5
s 12532
= 648 12533
imp 12534 89
all 12535
imp 12536 89
* 1 12533
+ 12538 142
= 17 12539
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 12537 12544
imp 12545 89
imp 12546 89
imp 12530 12547
imp 12548 89
imp 12549 89
imp 269 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
= 751 12533
imp 12559 89
all 12560
imp 12561 89
+ 12538 127
= 17 12563
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 12562 12568
imp 12569 89
imp 12570 89
imp 12530 12571
imp 12572 89
imp 12573 89
imp 269 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 119
imp 12558 12583
all 12584
spec 2684 859 4904
spec 12585 1 12586
spec 12523 1211 12587
mp 12023 12588 4904
* 2775 127
s 12590
+ 12591 1
= 12592 12472
imp 12593 89
all 12594
imp 12595 89
+ 12477 12590
= 17 12597
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
imp 12596 12602
imp 12603 89
imp 12604 89
imp 12469 12605
imp 12606 89
imp 12607 89
imp 269 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 11570 12616
spec 899 598 4904
spec 12617 5 12618
mp 12424 12619 4904
mp 12462 12589 12620
subst 3840 1 1211 12621 4904
mp 12084 12436 12622
mp 12055 12623 4904
mp 11380 12624 4904
subst 9838 12029 148 12035 12625
intro 12626
mp 3552 4904 4904
intro 12628
intro 12629
mp 12024 4904 12630
intro 12631
dne 12632
mp 3552 12627 12633
intro 12634
mp 12023 4904 4904
intro 12636
intro 12637
mp 12024 4904 12638
intro 12639
dne 12640
mp 12023 12635 12641
intro 12642
mp 12025 12643 4904
mp 12028 4904 12644
intro 12645
gen 12646
mp 12027 4904 12647
intro 12648
dne 12649
intro 12650
mp 2768 4904 4904
intro 12652
intro 12653
mp 2770 4904 12654
intro 12655
dne 12656
mp 2768 12651 12657
intro 12658
mp 2770 4904 11593
intro 12660
dne 12661
mp 2720 12659 12662
intro 12663
mp 2771 12664 4904
mp 11988 4904 12665
intro 12666
gen 12667
mp 2773 4904 12668
intro 12669
dne 12670
intro 12671
intro 12672
intro 12673
gen 12674
gen 12675
gen 12676
gen 12677
gen 12678
mp 2885 11987 12679
intro 12680
imp 9252 308
all 12682
all 12683
= 648 9258
imp 12685 89
all 12686
imp 12687 89
+ 9263 142
= 17 12689
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 12688 12694
imp 12695 89
imp 12696 89
imp 12684 12697
imp 12698 89
imp 12699 89
imp 269 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 12684 9272
imp 12709 89
imp 12710 89
imp 269 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 119
imp 12708 12720
all 12721
all 12722
imp 2684 12723
all 12724
= 648 256
imp 12726 89
all 12727
imp 12728 89
+ 261 142
= 17 12730
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
imp 12729 12735
imp 12736 89
imp 12737 89
imp 311 12738
imp 12739 89
imp 12740 89
imp 269 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 2628 119
imp 12749 12750
all 12751
all 12752
ind 2684
spec 2629 1 4904
mp 2628 12755 4904
subst 6229 1 51 12756 6467
spec 2629 5 4904
mp 12749 12758 4904
subst 2107 51 1 12757 12759
intro 12760
intro 12761
gen 12762
gen 12763
mp 12753 12754 12764
= 17 391
imp 12766 89
imp 1237 12767
imp 12768 89
imp 12769 89
all 12770
= 184 2693
imp 12772 89
all 12773
imp 12774 89
imp 12775 308
all 12776
all 12777
* 10030 5
s 12779
= 751 12780
imp 12781 89
all 12782
imp 12783 89
* 1 12780
+ 12785 127
= 17 12786
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
imp 12784 12791
imp 12792 89
imp 12793 89
imp 12778 12794
imp 12795 89
imp 12796 89
imp 269 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
= 5 657
imp 12806 89
imp 2989 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12805 12812
spec 2665 17 4904
spec 12813 5 12814
mp 12708 12815 4904
= 17 657
imp 12817 89
imp 2989 12818
imp 12819 89
imp 12820 89
all 12821
= 648 12780
imp 12823 89
all 12824
imp 12825 89
+ 12785 142
= 17 12827
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 12826 12832
imp 12833 89
imp 12834 89
imp 12778 12835
imp 12836 89
imp 12837 89
imp 269 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
= 184 3479
imp 12847 89
all 12848
imp 12849 89
imp 12850 308
all 12851
all 12852
s 1579
* 12854 5
s 12855
= 751 12856
imp 12857 89
all 12858
imp 12859 89
* 1 12856
+ 12861 127
= 17 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
imp 12860 12867
imp 12868 89
imp 12869 89
imp 12853 12870
imp 12871 89
imp 12872 89
imp 269 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
* 649 1
= 5 12882
imp 12883 89
imp 2720 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 12881 12889
spec 2665 127 4904
spec 12890 5 12891
mp 12846 12892 4904
* 649 17
= 12894 1
mp 12817 4904 4904
intro 12896
intro 12897
mp 12819 4904 12898
intro 12899
dne 12900
refl 17
law 12902
subst 1238 17 657 12901 12903
= 12894 12882
= 648 1581
imp 12906 89
all 12907
imp 12908 89
+ 1586 142
= 17 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 12909 12915
imp 12916 89
imp 12917 89
imp 2978 12918
imp 12919 89
imp 12920 89
imp 269 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
= 3330 2695
imp 12930 89
all 12931
imp 12932 89
+ 2700 450
= 17 12934
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
imp 12933 12939
imp 12940 89
imp 12941 89
imp 2692 12942
imp 12943 89
imp 12944 89
imp 269 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
all 12951
imp 12952 89
imp 2720 2107
imp 12953 12954
imp 11530 119
imp 12424 12956
all 12957
spec 12958 5 4904
spec 12955 1 12959
= 127 654
imp 12961 89
imp 12929 12962
mp 12929 4904 4904
intro 12964
intro 12965
mp 12963 4904 12966
intro 12967
dne 12968
mp 12929 12960 12969
mp 12819 4904 11617
intro 12971
dne 12972
mp 2989 12970 12973
refl 654
law 12975
subst 12905 5 1 12974 12976
subst 12895 657 17 12904 12977
mp 12961 4904 4904
intro 12979
intro 12980
mp 12963 4904 12981
intro 12982
dne 12983
subst 9838 654 17 12978 12984
mp 9837 4904 12985
intro 12986
gen 12987
mp 12822 12893 12988
intro 12989
dne 12990
mp 37 4904 12991
intro 12992
gen 12993
mp 12771 12816 12994
intro 12995
dne 12996
intro 12997
intro 12998
gen 12999
gen 13000
intro 13001
gen 13002
mp 12725 12765 13003
mp 2685 12681 13004
intro 13005
imp 2641 250
all 13007
imp 2668 13008
all 13009
imp 2628 250
all 13011
ind 2668
spec 327 0 4904
subst 250 51 1 12757 13014
intro 13015
gen 13016
mp 13012 13013 13017
= 5 391
imp 13019 89
imp 1237 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 12719 13025
spec 2665 5 4904
spec 13026 1 13027
mp 2641 13028 4904
subst 1118 5 2656 4904 6225
= 246 386
imp 13031 89
all 13032
imp 13033 89
= 246 647
imp 13035 89
all 13036
imp 13037 89
= 246 654
imp 13039 89
all 13040
imp 13041 89
imp 250 13042
imp 13038 13043
spec 339 183 4904
spec 13044 1 13045
spec 327 17 4904
mp 13034 13046 13047
imp 1237 250
spec 13049 1 4904
mp 2655 13050 4904
mp 250 13048 13051
subst 250 2656 5 13030 13052
intro 13053
mp 2657 4904 4904
intro 13055
intro 13056
mp 2659 4904 13057
intro 13058
dne 13059
mp 2657 13054 13060
intro 13061
mp 2655 4904 4904
intro 13063
intro 13064
mp 2659 4904 13065
intro 13066
dne 13067
mp 2655 13062 13068
intro 13069
mp 2660 13070 4904
mp 332 4904 13071
intro 13072
gen 13073
mp 2662 13029 13074
intro 13075
dne 13076
intro 13077
gen 13078
intro 13079
gen 13080
mp 13010 13018 13081
mp 2669 13006 13082
intro 13083
imp 12771 89
= 127 657
imp 13086 89
imp 2989 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
s 12894
= 7 13093
imp 13094 89
all 13095
imp 13096 89
* 1 13093
+ 13098 5
= 127 13099
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 13097 13104
imp 13105 89
imp 13106 89
all 13107
= 450 281
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
imp 279 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
all 13118
spec 423 5 4904
spec 13119 1 13120
spec 421 127 13121
= 142 12882
imp 13123 89
imp 2720 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
spec 13127 1 4904
= 142 262
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
imp 260 13135
imp 13136 89
= 598 281
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 279 13142
imp 13143 89
= 598 300
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
imp 298 13149
imp 13150 89
imp 13144 13151
imp 1207 13152
all 13153
all 13154
= 184 1212
imp 13156 89
all 13157
imp 13158 89
+ 1217 17
= 142 13160
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
imp 13159 13165
imp 13166 89
imp 13167 89
imp 13155 13168
imp 13169 89
imp 13170 89
imp 13137 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
spec 2987 17 4904
s 11301
= 254 13178
imp 13179 89
all 13180
imp 13181 89
* 1 13178
+ 13183 51
= 127 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 13182 13189
imp 13190 89
* 292 142
s 13192
= 291 13193
imp 13194 89
all 13195
imp 13196 89
* 1 13193
+ 13198 289
= 450 13199
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 13197 13204
imp 13205 89
imp 833 13206
imp 1028 13207
all 13208
all 13209
imp 13210 13107
imp 13211 89
imp 13212 89
imp 13191 13213
imp 13214 89
spec 13174 5 4904
mp 13191 4904 4904
= 751 2693
imp 13218 89
all 13219
imp 13220 89
= 7 470
imp 13222 89
all 13223
imp 13224 89
* 1 470
+ 13226 5
= 598 13227
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
imp 13225 13232
imp 13233 89
+ 4977 1
s 386
* 13236 450
s 13237
= 13235 13238
imp 13239 89
all 13240
imp 13241 89
* 1 13238
+ 13243 4976
= 598 13244
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
imp 13242 13249
imp 13250 89
imp 13234 13251
imp 13221 13252
* 292 598
s 13254
= 291 13255
imp 13256 89
all 13257
imp 13258 89
* 1 13255
+ 13260 289
= 605 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13259 13266
imp 13267 89
imp 614 13268
imp 12850 13269
all 13270
spec 13271 5 4904
spec 13253 1 13272
= 2312 1579
imp 13274 89
all 13275
imp 13276 89
imp 8775 10910
imp 5778 13278
= 648 17
imp 13280 89
all 13281
imp 13282 89
imp 123 6213
imp 13283 13284
all 13285
spec 140 6 4904
spec 13286 598 13287
spec 13279 859 13288
mp 1028 13289 4904
spec 117 598 4904
mp 13277 13290 13291
mp 9252 13273 13292
mp 833 13293 4904
intro 13294
intro 13295
gen 13296
gen 13297
mp 13210 4904 13298
mp 13106 13299 4904
intro 13300
mp 13212 13217 13301
intro 13302
mp 13215 13216 13303
intro 13304
mp 13176 13177 13305
intro 13306
mp 2989 4904 13307
+ 1049 1
* 9256 17
s 13310
= 13309 13311
imp 13312 89
all 13313
imp 13314 89
* 1 13311
+ 13316 1048
= 127 13317
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
imp 13315 13322
imp 13323 89
= 648 13311
imp 13325 89
all 13326
imp 13327 89
+ 13316 142
= 127 13329
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 13328 13334
imp 13335 89
* 10030 127
s 13337
= 3330 13338
imp 13339 89
all 13340
imp 13341 89
* 1 13338
+ 13343 450
= 142 13344
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 13342 13349
imp 13350 89
= 7 13338
imp 13352 89
all 13353
imp 13354 89
+ 13343 5
= 142 13356
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
imp 13355 13361
imp 13362 89
imp 13363 9838
imp 13351 13364
* 12854 142
s 13366
= 184 13367
imp 13368 89
all 13369
imp 13370 89
* 1 13367
+ 13372 17
= 450 13373
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 13371 13378
imp 13379 89
= 7 13367
imp 13381 89
all 13382
imp 13383 89
+ 13372 5
= 450 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13384 13390
imp 13391 89
imp 13392 119
imp 13380 13393
all 13394
= 184 470
imp 13396 89
all 13397
imp 13398 89
+ 13226 17
= 598 13400
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
imp 13399 13405
imp 13406 89
imp 13234 119
imp 13407 13408
all 13409
all 13410
= 605 548
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
imp 546 13416
imp 13417 89
= 605 703
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
imp 702 13423
imp 13424 89
imp 13425 119
imp 13418 13426
all 13427
all 13428
all 13429
spec 716 17 4904
spec 13430 5 13431
spec 13411 647 13432
spec 13395 127 13433
spec 13365 657 13434
mp 13336 13435 4904
* 859 127
s 13437
= 7 13438
imp 13439 89
all 13440
imp 13441 89
* 1 13438
+ 13443 5
= 142 13444
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
imp 13442 13449
imp 13450 89
+ 1212 1
= 13452 13338
imp 13453 89
all 13454
imp 13455 89
+ 13343 1211
= 142 13457
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
imp 13456 13462
imp 13463 89
imp 13451 13464
imp 9998 13465
imp 9252 13207
all 13467
spec 13468 142 4904
spec 13466 1 13469
mp 9994 13470 10019
mp 13106 13471 4904
mp 13324 13436 13472
mp 13086 13308 13473
intro 13474
mp 13089 13130 13475
intro 13476
mp 13129 4904 13477
intro 13478
gen 13479
mp 13108 13122 13480
intro 13481
dne 13482
intro 13483
mp 1371 4904 4904
intro 13485
intro 13486
mp 2631 4904 13487
intro 13488
dne 13489
mp 1371 13484 13490
intro 13491
mp 866 4904 4904
intro 13493
intro 13494
mp 2631 4904 13495
intro 13496
dne 13497
mp 866 13492 13498
intro 13499
mp 2632 4904 4904
intro 13501
intro 13502
mp 2634 4904 13503
intro 13504
dne 13505
mp 2632 13500 13506
intro 13507
mp 269 4904 4904
intro 13509
intro 13510
mp 2634 4904 13511
intro 13512
dne 13513
mp 269 13508 13514
intro 13515
mp 2635 13516 4904
mp 13092 4904 13517
intro 13518
gen 13519
mp 2637 4904 13520
intro 13521
dne 13522
mp 13085 4904 13523
intro 13524
gen 13525
mp 2640 4904 13526
intro 13527
dne 13528
intro 13529
gen 13530
gen 13531
mp 2666 13084 13532
intro 13533
= 5 51
= 17 51
= 648 13178
imp 13537 89
all 13538
imp 13539 89
+ 13183 142
= 127 13541
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
imp 13540 13546
imp 13547 89
= 7 13178
imp 13549 89
all 13550
imp 13551 89
+ 13183 5
= 127 13553
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 13552 13558
imp 13559 89
= 127 1
imp 13560 13561
imp 13548 13562
* 51 127
s 13564
= 184 13565
imp 13566 89
all 13567
imp 13568 89
* 1 13565
+ 13570 17
= 142 13571
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
imp 13569 13576
imp 13577 89
= 7 13565
imp 13579 89
all 13580
imp 13581 89
+ 13570 5
= 142 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13582 13588
imp 13589 89
imp 13590 119
imp 13578 13591
all 13592
= 598 548
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 546 13598
imp 13599 89
= 598 703
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 702 13605
imp 13606 89
imp 13607 119
imp 13600 13608
all 13609
all 13610
all 13611
spec 716 5 4904
spec 13612 1 13613
spec 714 0 13614
spec 13593 17 13615
spec 13563 51 13616
mp 1344 13617 4904
mp 269 13618 4904
intro 13619
mp 1344 4904 4904
intro 13621
intro 13622
mp 2618 4904 13623
intro 13624
dne 13625
mp 1344 13620 13626
intro 13627
mp 311 4904 4904
intro 13629
intro 13630
mp 2618 4904 13631
intro 13632
dne 13633
mp 311 13628 13634
intro 13635
mp 2619 4904 4904
intro 13637
intro 13638
mp 2621 4904 13639
intro 13640
dne 13641
mp 2619 13636 13642
intro 13643
mp 2621 4904 13511
intro 13645
dne 13646
mp 269 13644 13647
intro 13648
mp 2622 13649 4904
mp 13536 4904 13650
intro 13651
gen 13652
mp 2624 4904 13653
intro 13654
dne 13655
mp 13535 4904 13656
intro 13657
gen 13658
mp 2627 4904 13659
intro 13660
dne 13661
intro 13662
gen 13663
mp 2630 13534 13664
intro 13665
= 1 18
= 13 0
mp 2598 4904 4904
intro 13669
intro 13670
mp 2600 4904 13671
intro 13672
dne 13673
mp 2592 13674 4904
subst 1118 5 0 13675 6225
= 2 0
mp 2603 4904 4904
intro 13678
intro 13679
mp 2605 4904 13680
intro 13681
dne 13682
mp 2592 13683 4904
subst 6229 1 0 13684 6467
add0 0
law 13686
subst 13677 0 1 13685 13687
subst 13668 0 5 13676 13688
refl 8
law 13690
subst 13667 8 0 13689 13691
mp 2593 4904 4904
intro 13693
intro 13694
mp 2595 4904 13695
intro 13696
dne 13697
mp 2592 13698 4904
subst 13561 0 8 13692 13699
mp 2567 4904 13700
intro 13701
imp 7653 1733
imp 12128 7656
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 7662 3719
imp 3713 13709
imp 13710 89
imp 13708 13711
imp 13712 89
imp 13713 89
imp 13703 13714
imp 13715 89
imp 13716 89
imp 12113 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 3704 7736
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13727 7745
imp 13728 89
imp 13729 89
imp 11210 13730
imp 13731 89
imp 13732 89
imp 3673 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
imp 4092 2516
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 2311 3719
imp 3713 13744
imp 13745 89
imp 13743 13746
imp 13747 89
imp 13748 89
imp 3380 13749
imp 13750 89
imp 13751 89
imp 4076 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
= 127 25
imp 13757 13758
imp 13738 13759
imp 13722 13760
= 7140 0
imp 13762 2310
= 64 3114
imp 13764 89
imp 10244 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
imp 13762 89
imp 13771 3970
imp 3964 13772
imp 13773 89
imp 13770 13774
imp 13775 89
imp 13776 89
imp 13763 13777
imp 13778 89
imp 13779 89
imp 10230 13780
imp 13781 89
imp 13782 89
all 13783
imp 13784 89
imp 4178 1023
imp 5298 7799
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
imp 13791 7808
imp 13792 89
imp 13793 89
imp 13786 13794
imp 13795 89
imp 13796 89
imp 5284 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
imp 4367 7736
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
imp 7742 3970
imp 3964 13808
imp 13809 89
imp 13807 13810
imp 13811 89
imp 13812 89
imp 7734 13813
imp 13814 89
imp 13815 89
imp 4351 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
= 142 8
imp 13821 13822
imp 13802 13823
imp 13785 13824
all 13825
= 3114 0
imp 13827 1130
= 64 6559
imp 13829 89
imp 4323 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 13827 89
imp 13836 4246
imp 4240 13837
imp 13838 89
imp 13835 13839
imp 13840 89
imp 13841 89
imp 13828 13842
imp 13843 89
imp 13844 89
imp 4309 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 6663 1023
imp 6265 11900
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
imp 13856 11908
imp 13857 89
imp 13858 89
imp 13851 13859
imp 13860 89
imp 13861 89
imp 6250 13862
imp 13863 89
imp 13864 89
all 13865
imp 13866 89
imp 4620 7799
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 7805 4246
imp 4240 13873
imp 13874 89
imp 13872 13875
imp 13876 89
imp 13877 89
imp 7797 13878
imp 13879 89
imp 13880 89
imp 4604 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13886 2567
imp 13867 13887
imp 13850 13888
all 13889
all 13890
* 809 142
= 13892 0
imp 13893 1130
* 1533 450
= 64 13895
imp 13896 89
imp 4576 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13893 89
imp 13903 4499
imp 4493 13904
imp 13905 89
imp 13902 13906
imp 13907 89
imp 13908 89
imp 13894 13909
imp 13910 89
imp 13911 89
imp 4562 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
imp 8513 1023
= 64 1533
imp 13919 89
imp 5623 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 8514 4499
imp 4493 13926
imp 13927 89
imp 13925 13928
imp 13929 89
imp 13930 89
imp 13918 13931
imp 13932 89
imp 13933 89
imp 5609 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 12327 2567
imp 13939 13940
imp 13917 13941
all 13942
all 13943
all 13944
imp 207 13945
imp 2311 13946
imp 2309 13947
imp 8214 2567
imp 12379 13949
imp 12357 13950
all 13951
all 13952
all 13953
imp 207 13954
imp 1268 13955
imp 3896 13956
all 13957
spec 2578 450 4904
spec 13958 142 13959
spec 13948 127 13960
mp 2590 13961 4904
mp 1777 13962 4904
mp 1173 13963 4904
spec 13891 17 13964
spec 13826 5 13965
spec 13761 1 13966
mp 2591 4904 4904
intro 13968
intro 13969
mp 2595 4904 13970
intro 13971
dne 13972
mp 2590 13973 4904
mp 2513 13967 13974
mp 2597 4904 4904
intro 13976
intro 13977
mp 2600 4904 13978
intro 13979
dne 13980
mp 2590 13981 4904
mp 2535 13975 13982
mp 2602 4904 4904
intro 13984
intro 13985
mp 2605 4904 13986
intro 13987
dne 13988
mp 2590 13989 4904
mp 2566 13983 13990
mp 2567 4904 13991
intro 13992
mp 2592 13702 13993
intro 13994
dne 13995
intro 13996
intro 13997
intro 13998
gen 13999
gen 14000
gen 14001
intro 14002
intro 14003
gen 14004
gen 14005
gen 14006
mp 2617 13666 14007
intro 14008
= 127 18
imp 5167 2516
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 14015 13746
imp 14016 89
imp 14017 89
imp 2514 14018
imp 14019 89
imp 14020 89
imp 5153 14021
imp 14022 89
imp 14023 89
all 14024
= 142 2411
imp 13827 1021
imp 4620 13830
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
imp 14032 13839
imp 14033 89
imp 14034 89
imp 14027 14035
imp 14036 89
imp 14037 89
imp 4604 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
= 1 5443
imp 14043 14044
imp 3672 2412
imp 7653 2412
imp 2421 3690
all 14048
all 14049
imp 14050 2442
imp 14051 89
imp 14052 89
imp 269 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
= 2454 7140
imp 14062 89
imp 14061 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
= 3714 69
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 7662 14073
imp 3713 14074
imp 14075 89
imp 14068 14076
imp 14077 89
imp 14078 89
imp 14047 14079
imp 14080 89
imp 14081 89
imp 14046 14082
imp 14083 89
= 5443 0
imp 3901 14085
imp 13762 14085
+ 1533 809
= 184 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 3925
all 14093
all 14094
+ 776 605
s 14096
* 14097 5
s 14098
= 751 14099
imp 14100 89
all 14101
imp 14102 89
* 1 14099
+ 14104 127
= 17 14105
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 14103 14110
imp 14111 89
imp 14112 89
imp 14095 14113
imp 14114 89
imp 14115 89
imp 269 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 14124 13765
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 14129 13774
imp 14130 89
imp 14131 89
imp 14087 14132
imp 14133 89
imp 14134 89
imp 14086 14135
imp 14136 89
= 6559 0
imp 14138 1021
= 64 3105
imp 14140 89
imp 4872 14141
imp 14142 89
imp 14143 89
all 14144
imp 14145 89
imp 14138 89
imp 14147 4499
imp 4493 14148
imp 14149 89
imp 14146 14150
imp 14151 89
imp 14152 89
imp 14139 14153
imp 14154 89
imp 14155 89
imp 4858 14156
imp 14157 89
imp 14158 89
all 14159
imp 14160 89
= 1 5447
imp 14161 14162
all 14163
imp 14137 14164
= 3105 0
imp 14166 1021
= 64 5337
imp 14168 89
imp 6395 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 14166 89
imp 14175 4752
imp 4746 14176
imp 14177 89
imp 14174 14178
imp 14179 89
imp 14180 89
imp 14167 14181
imp 14182 89
imp 14183 89
imp 6381 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14189 1118
all 14190
imp 14040 14191
all 14192
imp 4872 1076
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 1086 4499
imp 4493 14199
imp 14200 89
imp 14198 14201
imp 14202 89
imp 14203 89
imp 1024 14204
imp 14205 89
imp 14206 89
imp 4858 14207
imp 14208 89
imp 5836 1021
imp 1028 5854
all 14211
all 14212
imp 14213 1063
imp 14214 89
imp 14215 89
imp 269 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 1812
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 1777 5883
imp 5877 14230
imp 14231 89
imp 14229 14232
imp 14233 89
imp 14234 89
imp 1796 14235
imp 14236 89
imp 14237 89
imp 14210 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 14243 1118
all 14244
imp 14209 14245
all 14246
all 14247
spec 1851 605 4904
spec 14248 2455 14249
spec 14193 2411 14250
spec 14165 59 14251
imp 3704 8250
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
imp 14257 8263
imp 14258 89
imp 14259 89
imp 11210 14260
imp 14261 89
imp 14262 89
imp 3673 14263
imp 14264 89
imp 4178 1733
imp 4048 8315
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 14271 8328
imp 14272 89
imp 14273 89
imp 14266 14274
imp 14275 89
imp 14276 89
imp 4034 14277
imp 14278 89
imp 8313 7736
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 14284 13810
imp 14285 89
imp 14286 89
imp 11210 14287
imp 14288 89
imp 14289 89
imp 8298 14290
imp 14291 89
* 1 163
= 14293 3114
imp 14294 89
imp 14124 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
= 3965 163
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
imp 13771 14305
imp 3964 14306
imp 14307 89
imp 14300 14308
imp 14309 89
imp 14310 89
imp 14087 14311
imp 14312 89
imp 14313 89
imp 14086 14314
imp 14315 89
imp 14292 14316
imp 14279 14317
imp 7742 14318
imp 7805 14319
imp 4172 14320
imp 4177 2310
imp 6663 2310
imp 3789 4201
all 14324
all 14325
imp 14326 3808
imp 14327 89
imp 14328 89
imp 269 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
= 1648 809
imp 14338 89
imp 14337 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
= 4241 17
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 8392 14349
imp 4240 14350
imp 14351 89
imp 14344 14352
imp 14353 89
imp 14354 89
imp 14323 14355
imp 14356 89
imp 14357 89
imp 14322 14358
imp 14359 89
imp 8408 7799
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14365 13875
imp 14366 89
imp 14367 89
imp 14266 14368
imp 14369 89
imp 14370 89
imp 8393 14371
imp 14372 89
= 5447 0
imp 4177 14374
imp 13827 14374
+ 1735 1533
= 184 14377
imp 14378 89
all 14379
imp 14380 89
imp 14381 4201
all 14382
all 14383
s 2417
* 14385 5
s 14386
= 751 14387
imp 14388 89
all 14389
imp 14390 89
* 1 14387
+ 14392 127
= 17 14393
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
imp 14391 14398
imp 14399 89
imp 14400 89
imp 14384 14401
imp 14402 89
imp 14403 89
imp 269 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
= 2454 6559
imp 14413 89
imp 14412 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
= 4241 69
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
imp 13836 14424
imp 4240 14425
imp 14426 89
imp 14419 14427
imp 14428 89
imp 14429 89
imp 14376 14430
imp 14431 89
imp 14432 89
imp 14375 14433
imp 14434 89
imp 14373 14435
imp 14360 14436
imp 7805 14437
imp 8392 14438
imp 4447 14439
all 14440
imp 4452 3902
imp 8513 3902
imp 3908 4470
all 14444
all 14445
imp 14446 3944
imp 14447 89
imp 14448 89
imp 269 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
= 1648 1533
imp 14458 89
imp 14457 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
= 4494 17
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
imp 8514 14469
imp 4493 14470
imp 14471 89
imp 14464 14472
imp 14473 89
imp 14474 89
imp 14443 14475
imp 14476 89
imp 14477 89
imp 14442 14478
imp 14479 89
imp 5623 11900
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 8392 4499
imp 4493 14486
imp 14487 89
imp 14485 14488
imp 14489 89
imp 14490 89
imp 13851 14491
imp 14492 89
imp 14493 89
imp 5609 14494
imp 14495 89
= 7447 0
imp 4452 14497
imp 14138 14497
+ 2319 776
= 184 14500
imp 14501 89
all 14502
imp 14503 89
imp 14504 4470
all 14505
all 14506
+ 1533 598
s 14508
* 14509 5
s 14510
= 751 14511
imp 14512 89
all 14513
imp 14514 89
* 1 14511
+ 14516 127
= 17 14517
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
imp 14515 14522
imp 14523 89
imp 14524 89
imp 14507 14525
imp 14526 89
imp 14527 89
imp 269 14528
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
= 2454 3105
imp 14537 89
imp 14536 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
= 4494 69
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
imp 14147 14548
imp 4493 14549
imp 14550 89
imp 14543 14551
imp 14552 89
imp 14553 89
imp 14499 14554
imp 14555 89
imp 14556 89
imp 14498 14557
imp 14558 89
imp 14496 14559
imp 14480 14560
imp 8392 14561
imp 8514 14562
imp 4700 14563
all 14564
all 14565
= 1533 0
imp 14567 89
imp 14567 1130
= 1648 1735
imp 14570 89
imp 4830 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
= 4747 17
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
imp 14568 14581
imp 4746 14582
imp 14583 89
imp 14576 14584
imp 14585 89
imp 14586 89
imp 14569 14587
imp 14588 89
imp 14589 89
imp 4816 14590
imp 14591 89
imp 5744 13920
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 8514 4752
imp 4746 14598
imp 14599 89
imp 14597 14600
imp 14601 89
imp 14602 89
imp 13918 14603
imp 14604 89
imp 14605 89
imp 5730 14606
imp 14607 89
imp 4705 2412
imp 14166 2412
imp 2421 4723
all 14611
all 14612
imp 14613 2442
imp 14614 89
imp 14615 89
imp 269 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
= 2454 5337
imp 14625 89
imp 14624 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
= 4747 69
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 14175 14636
imp 4746 14637
imp 14638 89
imp 14631 14639
imp 14640 89
imp 14641 89
imp 14610 14642
imp 14643 89
imp 14644 89
imp 14609 14645
imp 14646 89
imp 14608 14647
imp 14592 14648
imp 8514 14649
imp 14568 14650
imp 5831 14651
all 14652
all 14653
all 14654
= 1735 0
imp 14656 89
imp 14656 1130
= 1648 2319
imp 14659 89
imp 5868 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
= 5878 17
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
imp 14657 14670
imp 5877 14671
imp 14672 89
imp 14665 14673
imp 14674 89
imp 14675 89
imp 14658 14676
imp 14677 89
imp 14678 89
imp 5837 14679
imp 14680 89
imp 5959 1812
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 14686 14232
imp 14687 89
imp 14688 89
imp 2375 14689
imp 14690 89
imp 14691 89
imp 5945 14692
imp 14693 89
imp 5836 2412
= 10123 0
imp 14696 2412
imp 2421 5854
all 14698
all 14699
imp 14700 2442
imp 14701 89
imp 14702 89
imp 269 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
* 2319 450
= 2454 14712
imp 14713 89
imp 14711 14714
imp 14715 89
imp 14716 89
all 14717
imp 14718 89
imp 14696 89
= 5878 69
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
imp 14720 14725
imp 5877 14726
imp 14727 89
imp 14719 14728
imp 14729 89
imp 14730 89
imp 14697 14731
imp 14732 89
imp 14733 89
imp 14695 14734
imp 14735 89
imp 14694 14736
imp 14681 14737
imp 1777 14738
imp 14657 14739
imp 6045 14740
all 14741
all 14742
all 14743
all 14744
= 59 4185
imp 14746 89
all 14747
imp 14748 89
= 1 3909
imp 1117 14750
imp 14749 14751
all 14752
imp 14753 89
imp 6091 14754
imp 14755 89
imp 6082 2351
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
= 6092 17
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
imp 2311 14766
imp 6091 14767
imp 14768 89
imp 14761 14769
imp 14770 89
imp 14771 89
imp 2318 14772
imp 14773 89
imp 14774 89
imp 6051 14775
imp 14776 89
imp 6173 1812
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 1777 6097
imp 6091 14783
imp 14784 89
imp 14782 14785
imp 14786 89
imp 14787 89
imp 2375 14788
imp 14789 89
imp 14790 89
imp 6159 14791
imp 14792 89
imp 6050 2412
imp 2421 6068
all 14795
all 14796
imp 14797 2442
imp 14798 89
imp 14799 89
imp 269 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
all 14806
imp 14807 89
imp 14808 2457
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
= 6092 69
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
imp 2463 14818
imp 6091 14819
imp 14820 89
imp 14813 14821
imp 14822 89
imp 14823 89
imp 2416 14824
imp 14825 89
imp 14826 89
imp 14794 14827
imp 14828 89
imp 14793 14829
imp 14777 14830
imp 1777 14831
imp 2311 14832
imp 14756 14833
all 14834
all 14835
all 14836
all 14837
all 14838
spec 2490 605 4904
spec 14839 598 14840
spec 14745 450 14841
spec 14655 127 14842
spec 14566 17 14843
spec 14441 5 14844
spec 14321 1 14845
mp 3896 14846 4904
mp 7742 14847 4904
mp 2311 14848 4904
mp 14265 14849 4904
mp 14023 14850 4904
mp 14084 14252 14851
spec 14045 142 14852
mp 13785 14853 4904
mp 14026 4904 14854
intro 14855
gen 14856
mp 14025 4904 14857
intro 14858
dne 14859
mp 14010 4904 14860
intro 14861
gen 14862
mp 2534 4904 14863
intro 14864
dne 14865
intro 14866
intro 14867
intro 14868
gen 14869
gen 14870
gen 14871
intro 14872
intro 14873
intro 14874
gen 14875
gen 14876
gen 14877
mp 2579 14009 14878
intro 14879
imp 3672 14085
imp 7653 14085
imp 14092 3690
all 14883
all 14884
imp 14885 14113
imp 14886 89
imp 14887 89
imp 269 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
* 1 434
= 14897 7140
imp 14898 89
imp 14896 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
= 3714 434
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
imp 7662 14909
imp 3713 14910
imp 14911 89
imp 14904 14912
imp 14913 89
imp 14914 89
imp 14882 14915
imp 14916 89
imp 14917 89
imp 14881 14918
imp 14919 89
imp 3704 2351
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 2311 8260
imp 3713 14926
imp 14927 89
imp 14925 14928
imp 14929 89
imp 14930 89
imp 2318 14931
imp 14932 89
imp 14933 89
imp 3673 14934
imp 14935 89
imp 3901 14374
imp 13762 14374
imp 14381 3925
all 14939
all 14940
imp 14941 14401
imp 14942 89
imp 14943 89
imp 269 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
* 1 2092
= 14953 3114
imp 14954 89
imp 14952 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
= 3965 2092
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
imp 13771 14965
imp 3964 14966
imp 14967 89
imp 14960 14968
imp 14969 89
imp 14970 89
imp 14938 14971
imp 14972 89
imp 14973 89
imp 14937 14974
imp 14975 89
= 4173 5
imp 14977 89
all 14978
imp 14979 89
imp 14980 5225
imp 4240 14981
spec 8780 776 8781
spec 14982 51 14983
mp 3964 4904 4904
intro 14985
intro 14986
mp 4171 4904 14987
intro 14988
dne 14989
mp 3964 14984 14990
mp 3901 14991 4904
mp 8770 8771 14992
intro 14993
dne 14994
intro 14995
mp 14937 4904 14996
= 0 7140
= 246 3114
imp 14999 89
all 15000
imp 15001 89
spec 6437 7140 6438
= 246 776
imp 15004 89
all 15005
imp 15006 89
= 246 809
imp 15008 89
all 15009
imp 15010 89
* 809 5
= 246 15012
imp 15013 89
all 15014
imp 15015 89
imp 250 15016
imp 15011 15017
spec 339 605 4904
spec 15018 598 15019
= 0 605
imp 15021 89
= 2 776
imp 15023 89
all 15024
imp 15025 89
spec 8843 605 8844
spec 112 605 4904
mp 15026 15027 15028
subst 206 0 605 4904 8849
mp 4178 4904 15030
intro 15031
mp 15022 15029 15032
mp 15007 15020 15033
= 0 598
imp 15035 89
= 2 605
imp 15037 89
all 15038
imp 15039 89
spec 8843 598 8844
spec 112 598 4904
mp 15040 15041 15042
subst 206 0 598 4904 8849
mp 3902 4904 15044
intro 15045
mp 15036 15043 15046
mp 8826 15034 15047
mp 15002 15003 15048
= 1 3114
refl 7140
law 15051
subst 15050 7140 0 4904 15052
mp 14998 15049 15053
intro 15054
mp 13762 15055 4904
intro 15056
dne 15057
intro 15058
mp 14938 4904 15059
= 8898 14099
imp 15061 89
all 15062
imp 15063 89
+ 14104 2092
= 17 15065
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
imp 15064 15070
imp 15071 89
imp 15072 89
imp 14885 15073
imp 15074 89
imp 15075 89
imp 269 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
* 59 434
= 15085 7140
imp 15086 89
imp 15084 15087
imp 15088 89
spec 14958 59 4904
= 1450 14387
imp 15091 89
all 15092
imp 15093 89
+ 14392 1448
= 17 15095
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
imp 15094 15100
imp 15101 89
imp 15102 89
imp 14941 15103
imp 15104 89
imp 15105 89
imp 269 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 4048 15114
imp 8967 4201
all 15116
all 15117
* 598 127
s 15119
+ 15120 1
= 15121 8974
imp 15122 89
all 15123
imp 15124 89
+ 8979 15119
= 17 15126
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
imp 15125 15131
imp 15132 89
imp 15133 89
imp 15118 15134
imp 15135 89
imp 15136 89
imp 269 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 8552 15145
all 15146
imp 12117 11481
imp 15148 89
imp 15149 89
imp 269 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
+ 3674 598
= 184 15159
imp 15160 89
all 15161
imp 15162 89
imp 15163 4470
all 15164
all 15165
+ 1735 142
s 15167
* 15168 5
s 15169
= 1450 15170
imp 15171 89
all 15172
imp 15173 89
* 1 15170
+ 15175 1448
= 17 15176
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
imp 15174 15181
imp 15182 89
imp 15183 89
imp 15166 15184
imp 15185 89
imp 15186 89
imp 269 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
imp 15192 89
all 15193
imp 15194 89
imp 8631 15195
all 15196
all 15197
imp 10244 15198
imp 769 4723
all 15200
all 15201
imp 15202 847
imp 15203 89
imp 15204 89
imp 269 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 1444 4723
all 15214
all 15215
imp 15216 1468
imp 15217 89
imp 15218 89
imp 269 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15213 15227
all 15228
all 15229
imp 8552 15230
all 15231
spec 1485 776 4904
spec 15232 450 15233
spec 15199 5 15234
mp 15158 15235 4904
spec 15147 142 15236
spec 15115 1 15237
mp 3704 15238 4904
mp 15084 4904 15239
* 69 2092
= 15241 1
* 9041 1648
* 2215 9041
= 15244 1
* 605 1648
* 776 9041
= 15247 3714
refl 15246
law 15249
subst 15248 1648 598 4904 15250
= 15244 9042
refl 15243
law 15253
subst 15252 9041 605 4904 15254
subst 15245 15246 7140 15251 15255
* 5 2220
* 1 15257
= 1 15244
* 1 2220
* 5 15260
* 5 7923
* 17 15262
= 15263 1
* 64 2220
spec 9047 2220 9049
* 59 2220
* 69 7923
* 1 7923
= 15268 15269
refl 15267
law 15271
subst 15270 59 64 9056 15272
= 1 15268
spec 84 2220 9066
subst 15274 15267 15261 15275 15272
subst 15264 15267 15265 15273 15276
subst 15264 15265 15258 15266 15277
* 127 1648
* 5 15279
* 142 9041
* 17 15281
= 15282 70
= 15281 1
* 5 2092
= 15285 59
refl 14897
law 15287
subst 15286 434 2220 9660 15288
* 1384 17
* 9035 1
* 5 1087
= 15291 15292
spec 85 127 9048
spec 15293 17 15294
* 341 17
* 1998 127
= 15297 1384
spec 9658 1 9659
refl 15296
law 15300
subst 15298 341 1384 15299 15301
= 1 15297
* 1998 1
* 142 59
= 15304 15305
* 1966 1
* 450 59
= 15307 15308
all 15309
spec 86 127 4904
spec 15310 1 15311
spec 15306 17 15312
subst 15303 15296 15279 15313 15301
subst 15284 15296 15290 15302 15314
subst 15284 15290 14897 15295 15315
subst 15284 14897 15260 15289 15316
refl 15280
law 15318
subst 15283 15279 15260 15317 15319
* 2215 1
* 17 1087
= 15321 15322
spec 9064 127 9065
spec 15323 1648 15324
subst 15245 15280 15261 15320 15325
subst 15245 15261 15258 15278 15326
subst 15259 15243 15258 15327 15254
* 64 434
* 9031 2092
= 15330 9045
refl 15329
law 15332
subst 15331 434 2220 9660 15333
= 15241 14953
refl 15085
law 15336
subst 15335 59 64 9056 15337
subst 15242 15329 15265 15334 15338
subst 15242 15265 15258 15266 15339
subst 15242 15258 15243 15328 15340
subst 15242 15243 7140 15256 15341
mp 15086 15240 15342
intro 15343
mp 15089 15090 15344
intro 15345
mp 14960 4904 15346
= 3965 142
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
= 4241 450
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
= 4241 1966
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
imp 4246 15362
imp 15357 15363
imp 4447 15364
imp 4499 14548
imp 14469 15366
imp 4700 15367
all 15368
spec 2293 776 4904
spec 15369 127 15370
spec 15365 17 15371
mp 4172 15372 4904
imp 4178 2310
= 3261 776
imp 15375 89
imp 10244 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
imp 7805 15352
imp 3964 15382
imp 15383 89
imp 15381 15384
imp 15385 89
imp 15386 89
imp 15374 15387
imp 15388 89
imp 15389 89
imp 10230 15390
imp 15391 89
imp 6663 3902
imp 5499 11900
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 15398 11908
imp 15399 89
imp 15400 89
imp 15393 15401
imp 15402 89
imp 15403 89
imp 5485 15404
imp 15405 89
imp 15406 11907
imp 8513 1021
imp 4872 13920
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
imp 15413 13928
imp 15414 89
imp 15415 89
imp 15408 15416
imp 15417 89
imp 15418 89
imp 4858 15419
imp 15420 89
imp 15421 13927
all 15422
imp 6395 1076
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 1086 4752
imp 4746 15429
imp 15430 89
imp 15428 15431
imp 15432 89
imp 15433 89
imp 1024 15434
imp 15435 89
imp 15436 89
imp 6381 15437
imp 15438 89
imp 15439 15430
all 15440
all 15441
spec 1688 776 4904
spec 15442 605 15443
spec 15423 450 15444
spec 15407 127 15445
mp 15392 15446 4904
mp 3964 15447 14990
mp 7805 15448 4904
mp 15352 15373 15449
imp 3902 1733
imp 4048 11212
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 7742 8325
imp 3964 15457
imp 15458 89
imp 15456 15459
imp 15460 89
imp 15461 89
imp 15451 15462
imp 15463 89
imp 15464 89
imp 4034 15465
imp 15466 89
imp 14337 7799
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
imp 15472 13875
imp 15473 89
imp 15474 89
imp 15374 15475
imp 15476 89
imp 15477 89
imp 14322 15478
imp 15479 89
imp 15480 13874
imp 4872 11900
imp 15482 89
imp 15483 89
all 15484
imp 15485 89
imp 15486 14488
imp 15487 89
imp 15488 89
imp 11898 15489
imp 15490 89
imp 15491 89
imp 4858 15492
imp 15493 89
imp 15494 14487
all 15495
spec 15442 598 15443
spec 15496 142 15497
spec 15481 17 15498
mp 15467 15499 4904
mp 3964 15500 14990
mp 7742 15501 4904
mp 8325 15450 15502
intro 15503
intro 15504
mp 14967 15347 15505
intro 15506
mp 14970 15060 15507
intro 15508
mp 14973 14997 15509
intro 15510
intro 15511
mp 2350 4904 4904
intro 15513
intro 15514
mp 14921 4904 15515
intro 15516
dne 15517
mp 2350 15512 15518
intro 15519
mp 3704 4904 4904
intro 15521
intro 15522
mp 14921 4904 15523
intro 15524
dne 15525
mp 3704 15520 15526
intro 15527
mp 14922 15528 4904
mp 14976 4904 15529
intro 15530
gen 15531
mp 14924 4904 15532
intro 15533
dne 15534
intro 15535
mp 14927 4904 4904
intro 15537
intro 15538
mp 14929 4904 15539
intro 15540
dne 15541
mp 14927 15536 15542
intro 15543
mp 14925 4904 4904
intro 15545
intro 15546
mp 14929 4904 15547
intro 15548
dne 15549
mp 14925 15544 15550
intro 15551
mp 14930 4904 4904
intro 15553
intro 15554
mp 14932 4904 15555
intro 15556
dne 15557
mp 14930 15552 15558
intro 15559
mp 2318 4904 4904
intro 15561
intro 15562
mp 14932 4904 15563
intro 15564
dne 15565
mp 2318 15560 15566
intro 15567
mp 14933 4904 4904
intro 15569
intro 15570
mp 14935 4904 15571
intro 15572
dne 15573
mp 14933 15568 15574
intro 15575
mp 3673 4904 4904
intro 15577
intro 15578
mp 14935 4904 15579
intro 15580
dne 15581
mp 3673 15576 15582
intro 15583
mp 14936 15584 4904
intro 15585
mp 2352 4904 15515
intro 15587
dne 15588
mp 2350 15586 15589
intro 15590
mp 2349 4904 4904
intro 15592
intro 15593
mp 2352 4904 15594
intro 15595
dne 15596
mp 2349 15591 15597
intro 15598
mp 2353 15599 4904
mp 14920 4904 15600
intro 15601
gen 15602
mp 2355 4904 15603
intro 15604
dne 15605
intro 15606
mp 2364 4904 4904
intro 15608
intro 15609
mp 2366 4904 15610
intro 15611
dne 15612
mp 2364 15607 15613
intro 15614
mp 2356 4904 4904
intro 15616
intro 15617
mp 2366 4904 15618
intro 15619
dne 15620
mp 2356 15615 15621
intro 15622
mp 2367 4904 4904
intro 15624
intro 15625
mp 2369 4904 15626
intro 15627
dne 15628
mp 2367 15623 15629
intro 15630
mp 2369 4904 15563
intro 15632
dne 15633
mp 2318 15631 15634
intro 15635
mp 2370 4904 4904
intro 15637
intro 15638
mp 2372 4904 15639
intro 15640
dne 15641
mp 2370 15636 15642
intro 15643
mp 2317 4904 4904
intro 15645
intro 15646
mp 2372 4904 15647
intro 15648
dne 15649
mp 2317 15644 15650
intro 15651
mp 2373 15652 4904
intro 15653
intro 15654
intro 15655
intro 15656
intro 15657
gen 15658
gen 15659
gen 15660
gen 15661
gen 15662
gen 15663
gen 15664
mp 2491 14880 15665
intro 15666
imp 349 1177
imp 1177 349
imp 15669 89
imp 15668 15670
imp 583 2259
all 15672
imp 454 1116
imp 371 15674
all 15675
= 59 161
imp 15677 89
all 15678
imp 15679 89
imp 15680 371
imp 371 15680
imp 15682 89
imp 15681 15683
imp 15684 89
imp 15676 15685
all 15686
spec 2285 5 4904
spec 15687 1 15688
spec 2283 17 15689
mp 2842 4904 4904
intro 15691
intro 15692
mp 2844 4904 15693
intro 15694
dne 15695
spec 2841 1 15696
mp 583 15697 4904
mp 1117 15698 4904
subst 583 1 127 15699 4904
mp 2024 4904 15700
intro 15701
dne 15702
intro 15703
intro 15704
gen 15705
mp 15673 15690 15706
mp 15668 4904 4904
intro 15708
intro 15709
mp 15671 15707 15710
intro 15711
dne 15712
mp 349 15713 4904
mp 1177 4904 15714
intro 15715
intro 15716
intro 15717
intro 15718
gen 15719
gen 15720
gen 15721
mp 2294 15667 15722
intro 15723
imp 2224 371
imp 371 2224
imp 15726 89
imp 15725 15727
= 59 7923
imp 15729 89
all 15730
imp 15731 89
imp 15732 502
imp 502 15732
imp 15734 89
imp 15733 15735
imp 15736 89
imp 15676 15737
imp 15680 583
imp 583 15680
imp 15740 89
imp 15739 15741
imp 15742 89
imp 2261 15743
all 15744
spec 2273 5 4904
spec 15745 17 15746
spec 15738 1 15747
mp 2277 15748 4904
mp 15725 4904 4904
intro 15750
intro 15751
mp 15728 15749 15752
intro 15753
dne 15754
= 341 1384
spec 66 17 4904
spec 15756 5 15757
subst 1308 69 9031 15758 4904
mp 2224 15755 15759
intro 15760
mp 2278 4904 15761
= 1 434
subst 15763 69 9031 15758 10950
= 70 163
imp 15765 89
all 15766
imp 15767 89
imp 11068 15768
spec 352 1 4904
spec 351 5 15770
spec 15769 17 15771
mp 371 15772 4904
subst 1308 9031 69 15764 15773
intro 15774
mp 2279 15762 15775
intro 15776
intro 15777
gen 15778
gen 15779
gen 15780
mp 2286 15724 15781
intro 15782
= 59 163
imp 15784 89
all 15785
imp 15786 89
imp 502 2246
imp 371 15788
all 15789
imp 15790 89
imp 2242 15791
imp 15792 89
imp 15793 89
imp 97 15794
imp 15795 89
= 55 127
imp 15797 89
all 15798
imp 15799 89
imp 583 2246
imp 502 15801
all 15802
imp 15803 89
imp 15800 15804
imp 15805 89
imp 15806 89
imp 2242 15807
imp 15808 89
= 59 2092
imp 15810 89
all 15811
imp 15812 89
* 142 51
= 59 15814
imp 15815 89
all 15816
imp 15817 89
imp 15813 15818
imp 15680 15819
imp 15809 15820
= 55 142
imp 15822 89
all 15823
imp 15824 89
imp 454 2246
imp 583 15826
all 15827
imp 15828 89
imp 15825 15829
imp 15830 89
imp 15831 89
imp 15800 15832
imp 15833 89
= 59 7235
imp 15835 89
all 15836
imp 15837 89
imp 2219 15838
imp 2224 15839
imp 15834 15840
all 15841
imp 2200 583
imp 454 15843
all 15844
imp 15845 89
imp 2192 15846
imp 15847 89
imp 15848 89
imp 2196 15849
imp 15850 89
imp 2214 2224
imp 2219 15852
imp 15851 15853
all 15854
all 15855
spec 2231 1 4904
spec 2230 5 15857
spec 15856 51 15858
spec 15842 17 15859
spec 15821 1 15860
spec 2257 1 4904
spec 2256 5 15862
mp 2261 15863 4904
mp 15796 15861 15864
= 1648 70
spec 15785 17 4904
spec 15756 1 15757
subst 11037 70 1648 15868 11034
mp 15866 15867 15869
intro 15870
mp 15787 15865 15871
mp 2265 15872 4904
subst 1308 7235 17 7241 15873
intro 15874
mp 2266 4904 15875
= 70 142
imp 15877 89
all 15878
imp 15879 89
= 70 1998
imp 15881 89
all 15882
imp 15883 89
imp 15880 15884
spec 351 17 15770
spec 15885 5 15886
mp 502 15887 4904
intro 15888
mp 2267 15876 15889
intro 15890
intro 15891
gen 15892
gen 15893
gen 15894
mp 2274 15783 15895
intro 15896
spec 97 5 4904
mp 2242 4904 15898
spec 97 1 4904
mp 97 4904 15900
spec 2234 1 4904
spec 2233 51 15902
spec 15672 1 4904
mp 502 15904 4904
mp 371 15905 4904
mp 1116 15903 15906
intro 15907
intro 15908
gen 15909
mp 2249 15901 15910
intro 15911
mp 2252 15899 15912
intro 15913
intro 15914
gen 15915
gen 15916
mp 2258 15897 15917
intro 15918
spec 92 5 4904
subst 1177 5 1 4904 15920
intro 15921
gen 15922
gen 15923
mp 2235 15919 15924
intro 15925
= 59 7708
imp 15927 89
all 15928
imp 15929 89
= 59 986
imp 15931 89
all 15932
imp 15933 89
= 59 7711
imp 15935 89
all 15936
imp 15937 89
= 59 3357
imp 15939 89
all 15940
imp 15941 89
imp 15942 371
imp 15938 15943
all 15944
imp 15945 89
imp 15934 15946
imp 15947 89
imp 15948 89
imp 15930 15949
imp 15950 89
imp 15951 89
all 15952
* 450 776
= 59 15954
imp 15955 89
all 15956
imp 15957 89
imp 15958 1918
all 15959
imp 15960 89
imp 371 15961
imp 15962 89
imp 15963 89
imp 15938 15964
imp 15965 89
imp 15966 89
all 15967
imp 15968 89
spec 2183 9035 4904
spec 15969 9041 15970
= 70 7923
imp 15972 89
all 15973
imp 15974 89
= 341 986
imp 15976 89
all 15977
imp 15978 89
= 341 7708
imp 15980 89
all 15981
imp 15982 89
mp 15948 4904 4904
intro 15984
intro 15985
mp 15950 4904 15986
intro 15987
dne 15988
mp 15945 4904 4904
intro 15990
intro 15991
mp 15947 15989 15992
intro 15993
dne 15994
spec 15944 17 15995
= 2210 2210
spec 15981 450 4904
refl 2210
law 15999
mp 15997 15998 16000
intro 16001
mp 15983 15996 16002
= 2215 2215
spec 15977 142 4904
refl 2215
law 16006
mp 16004 16005 16007
intro 16008
mp 15979 16003 16009
* 142 450
= 341 16011
imp 16012 89
all 16013
imp 16014 89
= 70 16011
imp 16016 89
all 16017
imp 16018 89
imp 1177 1091
imp 2024 16020
imp 1308 1570
imp 1659 16022
all 16023
spec 1312 17 4904
spec 16024 5 16025
spec 16021 7923 16026
= 341 3357
imp 16028 89
all 16029
imp 16030 89
= 341 7711
imp 16032 89
all 16033
imp 16034 89
= 59 7964
imp 16036 89
all 16037
imp 16038 89
imp 16039 502
imp 15958 16040
= 70 3357
imp 16042 89
all 16043
imp 16044 89
all 16041
imp 16046 89
imp 16045 16047
= 70 7711
imp 16049 89
all 16050
imp 16051 89
imp 16048 89
imp 16053 89
imp 16052 16054
mp 16053 4904 4904
intro 16056
intro 16057
mp 16055 4904 16058
intro 16059
dne 16060
mp 16046 4904 4904
intro 16062
intro 16063
mp 16048 16061 16064
intro 16065
dne 16066
spec 16041 17 16067
mp 16035 16068 4904
mp 16031 16069 4904
mp 345 16027 16070
= 59 5009
imp 16072 89
all 16073
imp 16074 89
* 450 17
* 16076 1
= 16077 1966
imp 16078 89
all 16079
imp 16080 89
imp 1308 16081
* 598 17
* 16083 1
* 598 5
= 16084 16085
imp 16086 89
all 16087
imp 16088 89
imp 1308 16089
all 16090
spec 2187 127 4904
spec 16091 1 16092
spec 16082 142 16093
imp 2583 2200
imp 2302 16095
= 1566 598
imp 16097 89
all 16098
imp 16099 89
all 16096
imp 16101 89
imp 16100 16102
= 1566 605
imp 16104 89
all 16105
imp 16106 89
imp 16103 89
imp 16108 89
imp 16107 16109
mp 16108 4904 4904
intro 16111
intro 16112
mp 16110 4904 16113
intro 16114
dne 16115
mp 16101 4904 4904
intro 16117
intro 16118
mp 16103 16116 16119
intro 16120
dne 16121
spec 16096 1 16122
= 15304 7711
imp 16124 89
all 16125
imp 16126 89
imp 16081 1308
imp 1777 16128
imp 16089 1308
imp 2311 16130
all 16131
spec 1527 127 4904
spec 16132 1 16133
spec 16129 598 16134
mp 1173 16135 4904
= 1 1998
refl 341
law 16138
subst 16137 341 5 4904 16139
mp 16052 4904 4904
intro 16141
intro 16142
mp 16055 4904 16143
intro 16144
dne 16145
subst 15958 5 341 16140 16146
mp 16127 16136 16147
mp 2583 16123 16148
= 15304 3357
imp 16150 89
all 16151
imp 16152 89
spec 16129 450 16134
mp 1173 16154 4904
mp 16045 4904 4904
intro 16156
intro 16157
mp 16048 16061 16158
intro 16159
dne 16160
subst 16039 5 341 16140 16161
mp 16153 16155 16162
mp 2200 16149 16163
mp 454 16094 16164
subst 16075 341 5 4904 16165
mp 16019 16071 16166
mp 16015 4904 16167
intro 16168
gen 16169
mp 1176 16010 16170
intro 16171
dne 16172
mp 15975 4904 16173
intro 16174
gen 16175
mp 15953 15971 16176
intro 16177
dne 16178
mp 2224 4904 16179
intro 16180
= 1 2220
= 1384 0
spec 49 17 4904
subst 16183 0 5 12430 16184
refl 9031
law 16186
subst 16182 9031 0 16185 16187
spec 102 1 4904
subst 1308 0 9031 16188 16189
mp 2224 4904 16190
intro 16191
mp 1268 16181 16192
intro 16193
dne 16194
intro 16195
intro 16196
intro 16197
gen 16198
gen 16199
gen 16200
gen 16201
gen 16202
mp 2232 15926 16203
intro 16204
* 2092 1
= 16206 161
imp 16207 89
all 16208
imp 16209 89
spec 16208 1 4904
* 2092 5
= 16212 1
* 127 70
* 142 163
= 16215 1087
refl 16214
law 16217
subst 16216 70 5 4904 16218
= 1 16215
= 16215 1
subst 16216 70 1648 15868 16218
subst 16221 15279 15260 15317 16222
subst 16220 16214 15260 16223 16218
* 2220 1
* 7923 5
= 16226 1
* 17 1384
* 127 9035
= 16229 1
* 1648 127
* 9041 1
* 5 341
= 16232 16233
spec 85 17 9048
spec 16234 127 16235
* 70 127
* 163 142
= 16238 3261
refl 16237
law 16240
subst 16239 70 1648 15868 16241
= 1 16238
all 15306
spec 86 17 4904
spec 16244 1 16245
spec 9063 127 16246
subst 16243 16237 16228 16247 16241
subst 16230 16237 16231 16242 16248
subst 16230 16231 15260 16236 16249
* 17 341
* 127 1998
= 16252 341
refl 16251
law 16254
subst 16253 341 1384 15299 16255
* 7923 1
* 127 1087
= 16257 16258
spec 16244 127 16245
spec 16259 1 16260
subst 16227 16251 16228 16256 16261
subst 16227 16228 15260 16250 16262
= 16212 64
refl 1519
law 16265
subst 16264 434 2220 9660 16266
subst 16213 16225 15260 16263 16267
subst 16213 15260 16214 16224 16268
subst 16213 16214 163 16219 16269
mp 1520 16211 16270
intro 16271
mp 16210 4904 16272
intro 16273
gen 16274
mp 1307 4904 16275
intro 16276
dne 16277
intro 16278
gen 16279
gen 16280
gen 16281
mp 2188 16205 16282
intro 16283
= 25 17
imp 16285 89
all 16286
imp 16287 89
imp 10054 89
all 16289
imp 16290 89
imp 454 1918
all 16292
imp 16293 89
imp 371 16294
imp 16295 89
imp 16296 89
imp 583 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 16291 16302
= 25 142
imp 16304 89
all 16305
imp 16306 89
imp 16307 2178
all 16308
spec 2181 5 4904
spec 16309 5 16310
spec 16303 1 16311
spec 107 5 4904
mp 16288 16312 16313
gen 16314
gen 16315
mp 2184 16284 16316
intro 16317
= 25 386
imp 16319 89
all 16320
imp 16321 89
imp 16322 2178
all 16323
all 16324
imp 2181 16325
all 16326
= 25 0
imp 16328 89
all 16329
imp 16330 89
imp 16331 2178
all 16332
all 16333
ind 2181
imp 502 1858
all 16336
imp 16337 89
imp 92 16338
imp 16339 89
imp 16340 89
imp 371 16341
imp 16342 89
spec 2176 1 4904
= 70 17
imp 16345 89
all 16346
imp 16347 89
imp 502 502
imp 371 16349
all 16350
imp 16351 89
imp 16348 16352
imp 16353 89
imp 16354 89
imp 1308 16355
imp 16356 89
spec 1856 5 4904
mp 16331 16358 4904
subst 1118 5 0 16359 6225
spec 1866 1 4904
subst 16357 0 5 16360 16361
mp 16343 16344 16362
intro 16363
intro 16364
gen 16365
gen 16366
mp 16334 16335 16367
imp 1023 6229
= 1883 17
imp 16370 89
all 16371
imp 16372 89
imp 16373 89
imp 509 16374
imp 16375 89
imp 579 16376
imp 16377 89
imp 16369 16378
imp 16379 89
imp 16380 89
all 16381
spec 1916 1 4904
spec 1915 5 16383
imp 2169 89
all 16385
imp 16386 89
imp 2050 89
all 16388
= 25 450
imp 16390 89
all 16391
imp 16392 89
imp 16393 2178
= 25 598
imp 16395 89
all 16396
imp 16397 89
imp 16398 2178
all 16399
spec 16400 1 4904
spec 16394 17 16401
= 7 647
imp 16403 89
all 16404
imp 16405 89
spec 355 1 4904
spec 354 127 16407
= 128 647
imp 16409 89
all 16410
imp 16411 89
spec 10902 386 10915
mp 16377 4904 4904
intro 16414
intro 16415
mp 16379 4904 16416
intro 16417
dne 16418
= 0 17
imp 16420 89
= 2 127
imp 16422 89
all 16423
imp 16424 89
spec 8843 17 8844
spec 112 17 4904
mp 16425 16426 16427
subst 206 0 17 4904 8849
mp 1023 4904 16429
intro 16430
mp 16421 16428 16431
mp 579 16419 16432
mp 509 4904 4904
intro 16434
intro 16435
mp 16375 16433 16436
intro 16437
dne 16438
mp 509 16413 16439
mp 16412 16440 4904
mp 16406 16408 16441
mp 449 16402 16442
imp 2200 2034
all 16444
imp 16445 89
imp 583 16446
imp 16447 89
imp 16448 89
imp 454 16449
imp 16450 89
imp 16451 89
all 16452
imp 16453 89
spec 16452 1 4904
= 17 127
imp 1733 16456
+ 1566 127
= 16458 142
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
imp 2091 16463
imp 16464 89
imp 5216 16465
imp 16466 89
imp 16457 16467
imp 16468 89
imp 2200 371
imp 583 16470
all 16471
imp 16472 89
imp 454 16473
imp 16474 89
imp 16475 89
imp 502 16476
imp 16477 89
imp 16478 16451
imp 16469 16479
= 5 142
imp 2310 16481
+ 1778 17
= 16483 450
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
imp 769 16488
imp 16489 89
imp 8800 16490
imp 16491 89
imp 16482 16492
imp 16493 89
imp 2583 371
imp 502 16495
all 16496
imp 16497 89
imp 2200 16498
imp 16499 89
imp 16500 89
imp 371 16501
imp 16502 89
imp 2583 16470
all 16504
imp 16505 89
imp 454 16506
imp 16507 89
imp 16508 89
imp 2200 16509
imp 16510 89
imp 16503 16511
imp 16494 16512
all 16513
imp 3902 2144
+ 2357 17
= 16516 127
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 1028 16521
imp 16522 89
imp 8826 16523
imp 16524 89
imp 16515 16525
imp 16526 89
imp 2302 371
imp 502 16528
all 16529
imp 16530 89
imp 2583 16531
imp 16532 89
imp 16533 89
imp 371 16534
imp 16535 89
imp 2302 1927
all 16537
imp 16538 89
imp 502 16539
imp 16540 89
imp 16541 89
imp 2583 16542
imp 16543 89
imp 16536 16544
imp 16527 16545
all 16546
all 16547
spec 2174 127 4904
spec 16548 17 16549
spec 16514 5 16550
spec 16480 1 16551
mp 2161 16552 4904
mp 2050 16553 4904
mp 2169 16455 16554
intro 16555
mp 16454 4904 16556
intro 16557
gen 16558
mp 16389 16443 16559
intro 16560
dne 16561
mp 16387 4904 16562
intro 16563
gen 16564
mp 16382 16384 16565
intro 16566
dne 16567
mp 2178 4904 16568
intro 16569
subst 16357 0 5 12430 16361
mp 16343 16344 16571
intro 16572
mp 2178 4904 16573
intro 16574
mp 1268 16570 16575
intro 16576
dne 16577
intro 16578
gen 16579
gen 16580
intro 16581
gen 16582
mp 16327 16368 16583
mp 2182 16318 16584
intro 16585
imp 454 16470
all 16587
imp 16588 89
imp 454 16589
imp 16590 89
imp 16591 89
imp 583 16592
imp 16593 89
imp 16594 16451
imp 2200 1918
all 16596
imp 16597 89
imp 371 16598
imp 16599 89
imp 16600 89
imp 454 16601
imp 16602 89
imp 502 16470
all 16604
imp 16605 89
imp 454 16606
imp 16607 89
imp 16608 89
imp 371 16609
imp 16610 89
imp 16603 16611
all 16612
spec 1938 17 4904
spec 16613 127 16614
spec 16595 1 16615
+ 142 1566
= 1976 16617
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
+ 142 16085
+ 450 1778
= 16625 16626
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 16478 16594
imp 16633 16634
+ 450 5034
+ 127 2357
= 16636 16637
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
all 16642
imp 16643 89
imp 454 16495
all 16645
imp 16646 89
imp 2200 16647
imp 16648 89
imp 16649 89
imp 583 16650
imp 16651 89
imp 16652 16503
imp 16644 16653
all 16654
* 776 5
+ 142 16656
+ 127 3714
= 16657 16658
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
all 16663
imp 16664 89
imp 583 16528
all 16666
imp 16667 89
imp 2583 16668
imp 16669 89
imp 16670 89
imp 502 16671
imp 16672 89
imp 16673 16536
imp 16665 16674
all 16675
all 16676
spec 2055 127 4904
spec 16677 5 16678
spec 16655 17 16679
spec 16635 1 16680
imp 1733 1238
+ 1566 5
= 16683 142
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
imp 2101 16688
imp 16689 89
imp 5216 16690
imp 16691 89
imp 16682 16692
imp 16693 89
+ 17 16085
= 16695 16626
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
imp 16694 16702
imp 1021 2839
= 1901 450
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
imp 465 16709
imp 16710 89
imp 332 16711
imp 16712 89
imp 16704 16713
imp 16714 89
+ 598 341
= 1954 16716
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16715 16723
all 16724
spec 2142 17 4904
spec 16725 127 16726
spec 16703 5 16727
mp 2161 16728 4904
mp 16624 16681 16729
mp 2050 16730 4904
mp 2042 16616 16731
intro 16732
intro 16733
gen 16734
gen 16735
gen 16736
gen 16737
mp 2175 16586 16738
intro 16739
imp 1023 206
= 10973 142
imp 16742 89
imp 2060 16743
imp 16744 89
imp 16745 89
all 16746
imp 16747 89
imp 579 16748
imp 16749 89
imp 16741 16750
imp 16751 89
imp 16752 89
all 16753
= 1868 450
imp 16755 89
imp 509 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 332 16761
imp 16762 89
imp 2078 16763
imp 16764 89
imp 16765 89
all 16766
imp 16767 89
spec 2086 17 4904
spec 16768 5 16769
+ 450 1087
= 1999 16771
imp 16772 89
all 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
spec 16776 1 4904
+ 5 70
+ 127 11029
= 16780 16781
spec 2134 0 4904
= 1954 1
+ 163 17
= 16785 1
* 127 0
+ 142 16787
= 1 16788
= 16788 1
add0 127
law 16791
= 16788 143
refl 16781
law 16794
subst 16793 11029 0 11031 16795
subst 16790 7325 127 16792 16796
subst 16789 16781 127 16797 16795
= 5 127
imp 1023 16799
+ 341 17
= 16801 142
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
imp 826 16806
imp 16807 89
imp 579 16808
imp 16809 89
imp 16800 16810
imp 16811 89
= 162 450
imp 16813 89
imp 2101 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 445 16819
imp 16820 89
imp 1131 16821
imp 16822 89
imp 1130 2839
+ 1087 5
= 16825 450
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
imp 2060 16830
imp 16831 89
imp 445 16832
imp 16833 89
imp 16824 16834
imp 16835 89
imp 16836 16742
imp 16823 16837
= 7 598
imp 16839 89
all 16840
imp 16841 89
+ 16076 1
= 16843 598
imp 16844 89
imp 16842 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 5216 16850
imp 16851 89
imp 1796 16852
imp 16853 89
imp 1733 2721
= 16683 598
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
imp 2101 16860
imp 16861 89
imp 5216 16862
imp 16863 89
imp 16855 16864
imp 16865 89
imp 16866 2103
imp 16854 16867
all 16868
= 2061 605
imp 16870 89
imp 2060 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
imp 579 16876
imp 16877 89
imp 1024 16878
imp 16879 89
imp 1023 2584
= 1883 605
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
imp 509 16886
imp 16887 89
imp 579 16888
imp 16889 89
imp 16881 16890
imp 16891 89
= 1868 598
imp 16892 16893
imp 16880 16894
all 16895
all 16896
spec 2130 127 4904
spec 16897 17 16898
spec 16869 1 16899
spec 16838 5 16900
mp 16752 16901 4904
mp 16812 16902 4904
subst 16786 127 16781 16798 16903
+ 1648 5
= 1 16785
= 16785 42
refl 1901
law 16908
subst 16907 70 1648 15868 16909
subst 16906 1901 16905 16910 16909
+ 5 1648
= 25 42
spec 15 5 4904
spec 16913 1648 16914
= 1954 25
refl 16780
law 16917
subst 16916 70 1648 15868 16918
subst 16784 16912 16905 16915 16919
subst 16784 16905 1901 16911 16920
subst 16784 1901 16781 16904 16921
mp 16782 16783 16922
intro 16923
mp 2136 16779 16924
intro 16925
mp 16778 4904 16926
intro 16927
gen 16928
mp 16754 16770 16929
intro 16930
dne 16931
intro 16932
gen 16933
gen 16934
gen 16935
mp 2143 16740 16936
intro 16937
+ 2092 1
= 16939 450
imp 16940 89
imp 2101 16941
imp 16942 89
imp 16943 89
all 16944
imp 16945 89
imp 445 16946
imp 16947 89
imp 1633 16948
imp 16949 89
imp 16836 2065
imp 16950 16951
imp 445 16952
imp 16866 2106
imp 16854 16954
imp 5216 16955
all 16956
imp 16893 89
imp 509 16958
imp 16959 89
imp 16892 16960
imp 16880 16961
imp 579 16962
all 16963
all 16964
spec 2124 127 4904
spec 16965 17 16966
spec 16957 5 16967
spec 16953 1 16968
mp 579 16969 16432
mp 2072 16970 4904
mp 1894 16971 4904
mp 1869 4904 4904
intro 16973
intro 16974
mp 1871 16972 16975
intro 16976
dne 16977
mp 1869 4904 16978
intro 16979
= 531 1
mp 1882 4904 4904
intro 16982
intro 16983
mp 1893 4904 16984
intro 16985
dne 16986
mp 1023 16987 4904
spec 3 1 4904
= 531 13
= 434 1
* 0 5
spec 49 5 4904
= 434 1648
subst 16994 17 0 4904 10950
subst 16991 16992 0 16993 16995
refl 1868
law 16997
subst 16990 69 0 16996 16998
subst 16981 2 1 16989 16999
subst 16981 1 127 16988 17000
mp 1869 4904 17001
intro 17002
mp 1086 16980 17003
intro 17004
dne 17005
intro 17006
intro 17007
gen 17008
gen 17009
gen 17010
gen 17011
mp 2131 16938 17012
intro 17013
mp 2069 4904 4904
intro 17015
intro 17016
mp 2071 4904 17017
intro 17018
dne 17019
mp 579 17020 4904
= 531 142
imp 17022 89
imp 2149 17023
imp 17024 89
= 2150 450
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
imp 2149 17030
imp 17031 89
imp 2091 17027
imp 17033 89
= 5375 598
imp 17035 89
imp 16842 17036
imp 17037 89
imp 2144 89
imp 13561 17039
= 10930 450
imp 17041 89
imp 597 17042
imp 17043 89
= 751 598
imp 17045 89
all 17046
imp 17047 89
+ 2414 17
= 17049 598
imp 17050 89
imp 17048 17051
imp 17052 89
+ 1966 1
= 17054 598
imp 17055 89
imp 16842 17056
imp 17057 89
imp 11205 2108
imp 17059 89
imp 17058 17060
imp 17053 17061
= 648 605
imp 17063 89
all 17064
imp 17065 89
+ 2455 127
= 17067 605
imp 17068 89
imp 17066 17069
imp 17070 89
= 7 605
imp 17072 89
all 17073
imp 17074 89
+ 16085 1
= 17076 605
imp 17077 89
imp 17075 17078
imp 17079 89
imp 13561 89
imp 11861 17081
imp 17082 89
imp 17080 17083
imp 17071 17084
all 17085
= 7141 776
imp 17087 89
imp 5778 17088
imp 17089 89
+ 5034 1
= 17091 776
imp 17092 89
imp 10085 17093
imp 17094 89
imp 11879 2108
imp 17096 89
imp 17095 17097
imp 17090 17098
all 17099
all 17100
= 751 809
imp 17102 89
all 17103
imp 17104 89
* 776 127
+ 17106 17
= 17107 809
imp 17108 89
imp 17105 17109
imp 17110 89
+ 16656 1
= 17112 809
imp 17113 89
imp 5782 17114
imp 17115 89
imp 17116 2110
imp 17111 17117
all 17118
all 17119
all 17120
= 2093 1533
imp 17122 89
imp 2091 17123
imp 17124 89
= 2102 1533
imp 17126 89
imp 2101 17127
imp 17128 89
imp 17129 2110
imp 17125 17130
all 17131
all 17132
all 17133
all 17134
spec 2117 450 4904
spec 17135 142 17136
spec 17121 127 17137
spec 17101 5 17138
spec 17086 1 17139
spec 17062 17 17140
mp 17044 17141 4904
mp 17034 17142 4904
mp 2144 4904 4904
intro 17144
intro 17145
mp 17040 17143 17146
intro 17147
dne 17148
subst 17038 5 17 17149 4904
intro 17150
mp 2091 4904 4904
mp 17026 17152 4904
intro 17153
mp 17034 17151 17154
mp 2097 4904 17155
intro 17156
gen 17157
mp 17028 4904 17158
intro 17159
dne 17160
intro 17161
mp 17029 4904 4904
intro 17163
intro 17164
mp 17031 4904 17165
intro 17166
dne 17167
mp 17029 17162 17168
intro 17169
mp 2149 4904 4904
intro 17171
intro 17172
mp 17031 4904 17173
intro 17174
dne 17175
mp 2149 17170 17176
intro 17177
imp 1130 16481
imp 445 17032
imp 17180 89
imp 17179 17181
mp 17180 4904 4904
intro 17183
intro 17184
mp 17182 4904 17185
intro 17186
dne 17187
mp 445 17188 4904
mp 17032 17178 17189
intro 17190
mp 2062 4904 4904
intro 17192
intro 17193
mp 2064 4904 17194
intro 17195
dne 17196
mp 2062 17191 17197
intro 17198
mp 2060 4904 4904
intro 17200
intro 17201
mp 2064 4904 17202
intro 17203
dne 17204
mp 2060 17199 17205
intro 17206
mp 2065 17207 4904
mp 17025 4904 17208
intro 17209
gen 17210
mp 2067 17021 17211
intro 17212
dne 17213
intro 17214
intro 17215
intro 17216
gen 17217
gen 17218
gen 17219
gen 17220
mp 2125 17014 17221
intro 17222
imp 6213 250
imp 13038 17224
spec 5230 183 5231
spec 17225 142 17226
imp 112 327
spec 190 0 4904
spec 17228 17 17229
mp 16425 17230 16427
mp 13034 17227 17231
intro 17152
intro 17233
mp 2096 4904 17234
intro 17235
dne 17236
mp 2091 17232 17237
mp 5216 5217 17238
= 142 17
imp 1834 89
imp 17240 17241
imp 17242 89
= 648 6
imp 17244 89
all 17245
imp 17246 89
* 208 142
+ 17248 127
= 17249 598
imp 17250 89
imp 17247 17251
imp 17252 89
* 208 17
+ 17254 5
= 17255 598
imp 17256 89
imp 188 17257
imp 17258 89
= 128 450
imp 17260 89
all 17261
imp 17262 89
= 1627 127
imp 17264 89
all 17265
imp 17266 89
= 1727 5
imp 17268 89
all 17269
imp 17270 89
= 8 598
imp 17272 89
all 17273
imp 17274 89
= 450 1
imp 17275 17276
imp 17271 17277
spec 229 142 4904
spec 17278 17 17279
= 751 183
imp 17281 89
all 17282
imp 17283 89
* 6 127
+ 17285 17
= 17286 605
+ 58 142
= 17288 605
imp 17289 449
imp 17287 17290
imp 17284 17291
= 648 386
imp 17293 89
all 17294
imp 17295 89
+ 289 127
= 17297 776
+ 2656 450
= 17299 776
imp 17300 219
imp 17298 17301
imp 17296 17302
all 17303
= 3330 647
imp 17305 89
all 17306
imp 17307 89
+ 4976 142
= 17309 809
= 673 809
imp 17311 219
imp 17310 17312
imp 17308 17313
all 17314
all 17315
= 655 1533
= 658 1533
imp 17318 219
imp 17317 17319
imp 653 17320
all 17321
all 17322
all 17323
= 655 1735
= 658 1735
imp 17326 219
imp 17325 17327
imp 653 17328
all 17329
all 17330
all 17331
all 17332
spec 667 598 4904
spec 17333 1 17334
spec 17324 5 17335
spec 17316 127 17336
spec 17304 17 17337
spec 17292 142 17338
mp 188 17339 4904
mp 17256 17340 4904
mp 17250 17341 4904
mp 17267 17280 17342
= 3330 183
imp 17344 89
all 17345
imp 17346 89
* 6 450
+ 17348 142
= 17349 605
+ 58 17
= 17351 605
imp 17352 17275
imp 17350 17353
imp 17347 17354
= 7551 386
imp 17356 89
all 17357
imp 17358 89
+ 289 450
= 17360 776
+ 2656 127
= 17362 776
imp 17363 219
imp 17361 17364
imp 17359 17365
all 17366
= 4918 647
imp 17368 89
all 17369
imp 17370 89
+ 4976 598
= 17372 809
imp 17373 17312
imp 17371 17374
all 17375
all 17376
spec 17324 127 17335
spec 17377 5 17378
spec 17367 142 17379
spec 17355 17 17380
mp 17247 17381 4904
mp 17250 17382 4904
mp 17256 17383 4904
mp 17263 17343 17384
mp 17240 4904 17385
+ 17248 5
= 17249 17387
= 6543 42
imp 17389 17240
= 6496 13
imp 17391 11861
all 17392
spec 46 127 4904
spec 17393 5 17394
spec 17390 17248 17395
= 17349 1
= 605 1
= 17286 17351
refl 142
law 17400
subst 2721 142 17 17385 17401
refl 17255
law 17403
subst 17399 17 142 17402 17404
= 1 17286
subst 17406 17255 598 4904 17404
subst 17398 17255 17387 17405 17407
subst 17397 598 17387 17408 4904
mp 17388 17396 17409
mp 1834 17386 17410
intro 17411
intro 17412
mp 17256 4904 4904
intro 17414
intro 17415
mp 17258 4904 17416
intro 17417
dne 17418
mp 17256 17413 17419
intro 17420
mp 188 4904 4904
intro 17422
intro 17423
mp 17258 4904 17424
intro 17425
dne 17426
mp 188 17421 17427
intro 17428
+ 1384 17
= 17430 605
imp 17431 89
imp 10910 17432
imp 17433 89
subst 17434 450 208 4904 4904
mp 17259 17429 17435
intro 17436
mp 17250 4904 4904
intro 17438
intro 17439
mp 17252 4904 17440
intro 17441
dne 17442
mp 17250 17437 17443
intro 17444
mp 17247 4904 4904
intro 17446
intro 17447
mp 17252 4904 17448
intro 17449
dne 17450
mp 17247 17445 17451
intro 17452
= 3330 5
imp 17454 89
all 17455
imp 17456 89
+ 9306 142
= 17458 605
imp 17459 89
imp 17457 17460
imp 17461 89
subst 17462 450 208 4904 4904
mp 17253 17453 17463
mp 17243 4904 17464
intro 17465
gen 17466
mp 5212 17239 17467
intro 17468
dne 17469
intro 17470
intro 17471
gen 17472
gen 17473
gen 17474
gen 17475
gen 17476
gen 17477
mp 2118 17223 17478
intro 17479
= 1868 142
imp 17481 89
imp 509 17482
imp 17483 89
imp 17484 89
all 17485
imp 17486 89
imp 17487 89
all 17488
imp 17489 89
imp 250 17490
spec 1880 5 4904
spec 17491 1 17492
mp 250 17493 11019
imp 16754 89
imp 1130 206
imp 2106 89
all 17497
imp 17498 89
imp 445 17499
imp 17500 89
imp 17496 17501
imp 17502 89
imp 17503 89
all 17504
imp 17505 89
spec 17504 5 4904
imp 2065 16950
imp 2106 16854
all 17509
imp 16960 16880
all 17511
all 17512
spec 2076 127 4904
spec 17513 17 17514
spec 17510 5 17515
spec 17508 1 17516
mp 1872 17517 4904
mp 2072 17507 17518
intro 17519
mp 17506 4904 17520
intro 17521
gen 17522
mp 1874 4904 17523
intro 17524
dne 17525
mp 17495 4904 17526
intro 17527
gen 17528
mp 1877 17494 17529
intro 17530
dne 17531
mp 2085 4904 17532
intro 17533
imp 206 1697
* 5 0
+ 17536 1
= 17537 17
imp 17538 89
imp 465 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
imp 250 17544
imp 17545 89
imp 17535 17546
imp 17547 89
spec 2083 0 4904
mp 17535 4904 11284
dne 10960
intro 17551
mp 17545 17550 17552
intro 17553
mp 17548 17549 17554
intro 17555
mp 2085 4904 17556
intro 17557
mp 207 17534 17558
intro 17559
dne 17560
gen 17561
gen 17562
mp 2087 17480 17563
intro 17564
spec 6437 17 6438
= 246 183
imp 17567 89
all 17568
imp 17569 89
imp 201 250
imp 17570 17571
spec 5230 208 5231
spec 17572 17 17573
spec 17228 1 17229
mp 112 17575 11014
mp 327 17574 17576
mp 1871 4904 16436
intro 17578
dne 17579
mp 509 17577 17580
mp 579 17566 17581
subst 1238 17 0 4904 12903
mp 16420 17582 17583
intro 17584
dne 17585
intro 17586
mp 1024 4904 17587
spec 2066 1 4904
mp 1872 17589 4904
intro 17590
intro 17591
mp 2069 17588 17592
intro 17593
intro 17594
gen 17595
gen 17596
gen 17597
gen 17598
mp 2077 17565 17599
intro 17600
+ 127 69
+ 0 70
= 17602 17603
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
spec 1964 1 4904
spec 1963 5 17611
+ 142 69
= 17613 17603
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
all 17618
imp 17619 89
+ 142 70
= 17602 17621
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
all 17626
imp 17627 89
+ 142 163
+ 450 341
= 17629 17630
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
+ 450 163
+ 17 341
= 17638 17639
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
= 17629 17639
imp 17647 89
all 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
imp 17646 17653
imp 17637 17654
+ 450 1998
= 17656 2009
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
= 17656 2000
imp 17664 89
all 17665
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
imp 2007 17670
imp 17663 17671
all 17672
spec 1996 1 4904
spec 1995 5 17674
spec 17673 17 17675
spec 17655 0 17676
+ 127 70
= 17613 17678
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
= 1954 17630
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
imp 17646 17692
spec 2019 1 4904
spec 2018 17 17694
spec 17693 5 17695
= 70 450
imp 17697 89
all 17698
imp 17699 89
+ 450 16085
+ 17 1778
= 17701 17702
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
all 17707
imp 17708 89
imp 17709 17646
imp 17700 17710
= 341 598
imp 17712 89
all 17713
imp 17714 89
+ 127 5034
+ 17 2357
= 17716 17717
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
all 17722
imp 17723 89
imp 17724 2007
imp 17715 17725
all 17726
spec 2029 1 4904
spec 2028 127 17728
spec 17727 17 17729
spec 17711 5 17730
mp 2039 4904 4904
intro 17732
intro 17733
mp 2041 4904 17734
intro 17735
dne 17736
mp 583 4904 4904
intro 17738
intro 17739
mp 2038 17737 17740
intro 17741
dne 17742
mp 583 17731 17743
mp 1975 17744 4904
mp 17685 17696 17745
mp 17628 17677 17746
spec 2032 1 4904
spec 2031 17 17748
mp 502 4904 4904
intro 17750
intro 17751
mp 2041 4904 17752
intro 17753
dne 17754
mp 502 17749 17755
mp 17620 17747 17756
mp 17610 17612 17757
mp 371 4904 17758
mp 583 4904 17743
imp 2200 502
imp 454 17761
all 17762
imp 17763 89
imp 17700 17764
imp 17765 89
imp 17766 89
imp 15880 17767
mp 17766 4904 4904
intro 17769
intro 17770
mp 17768 4904 17771
intro 17772
dne 17773
mp 17763 4904 4904
intro 17775
intro 17776
mp 17765 17774 17777
intro 17778
dne 17779
spec 17762 1 17780
+ 450 69
= 17782 17603
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
all 17787
imp 17788 89
spec 1963 127 17611
= 17782 17621
imp 17791 89
all 17792
imp 17793 89
imp 17794 89
all 17795
imp 17796 89
+ 598 163
= 17798 17630
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
= 17798 17639
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
all 17810
imp 17811 89
imp 17646 17812
imp 17805 17813
+ 605 1998
= 17815 2009
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
= 17815 2000
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
all 17827
imp 17828 89
imp 2007 17829
imp 17822 17830
all 17831
spec 1995 127 17674
spec 17832 17 17833
spec 17814 0 17834
+ 450 70
= 17613 17836
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
spec 17693 127 17695
= 70 598
imp 17845 89
all 17846
imp 17847 89
= 16636 17717
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
imp 17855 17646
imp 17848 17856
= 341 605
imp 17858 89
all 17859
imp 17860 89
+ 127 16656
+ 17 3714
= 17862 17863
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 17870 2007
imp 17861 17871
all 17872
spec 2028 142 17728
spec 17873 17 17874
spec 17857 127 17875
mp 454 17876 4904
+ 142 1778
= 17701 17878
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
+ 598 5034
= 17886 17717
imp 17887 89
all 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
+ 17 5034
+ 598 2357
= 17894 17895
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
imp 17893 17902
+ 17 16656
= 17904 16658
imp 17905 89
all 17906
imp 17907 89
imp 17908 89
all 17909
imp 17910 89
imp 17870 17911
all 17912
spec 2019 142 4904
spec 17913 127 17914
spec 17903 17 17915
mp 17885 17916 4904
mp 16633 17877 17917
mp 17843 17844 17918
mp 17797 17835 17919
mp 502 17749 4904
mp 17620 17920 17921
mp 17789 17790 17922
mp 583 17781 17923
mp 454 17924 4904
intro 17925
intro 17926
gen 17927
mp 2044 17760 17928
intro 17929
mp 2047 17759 17930
intro 17931
intro 17932
intro 17933
gen 17934
gen 17935
gen 17936
gen 17937
mp 2056 17601 17938
intro 17939
+ 0 1087
= 1999 17941
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
+ 17 16787
= 17949 1955
imp 17950 89
all 17951
imp 17952 89
spec 17946 0 4904
+ 5 11029
= 17955 17603
spec 17951 1 4904
= 17949 1
+ 0 163
= 1 17959
= 17959 1
+ 0 1648
spec 3 1648 4904
= 17959 2
refl 17603
law 17965
subst 17964 70 1648 15868 17966
subst 17961 17962 1648 17963 17967
subst 17960 17603 1648 17968 17966
subst 11022 1648 17603 17969 15868
subst 2107 70 17603 17970 11038
+ 5 0
add0 5
law 17973
= 17949 25
refl 17955
law 17976
subst 17975 11029 0 11031 17977
subst 17958 17972 5 17974 17978
subst 17958 5 17603 17971 17979
mp 17956 17957 17980
intro 17981
mp 17953 17954 17982
intro 17983
mp 17948 4904 17984
intro 17985
gen 17986
mp 1307 4904 17987
intro 17988
dne 17989
intro 17990
gen 17991
gen 17992
mp 2033 17940 17993
intro 17994
+ 127 1778
= 16625 17996
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
+ 142 2357
= 16636 18004
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
all 18009
imp 18010 89
+ 598 16656
+ 450 3714
= 18012 18013
imp 18014 89
all 18015
imp 18016 89
imp 18017 89
all 18018
imp 18019 89
* 605 434
+ 450 18021
= 18022 18004
imp 18023 89
all 18024
imp 18025 89
spec 18018 69 4904
* 598 69
+ 142 18028
* 598 70
+ 127 18030
= 18029 18031
spec 18024 70 4904
= 18022 1
* 16083 5
+ 142 18035
* 605 127
* 18037 17
+ 450 18038
= 18039 1
+ 450 16083
= 18041 1
= 16625 1
+ 127 16084
* 18037 5
+ 142 18045
= 18046 1
* 1 7165
+ 18048 127
* 605 163
+ 142 18050
= 1 18051
= 18051 1
+ 127 18048
spec 6544 18048 6545
= 18051 143
= 18050 1
* 598 1648
* 605 9041
= 18059 1
* 1 16083
* 5 18037
= 18062 59
spec 10758 17 10759
refl 18061
law 18065
subst 18063 16083 7165 18064 18066
* 8272 17
* 953 1
* 5 2357
= 18069 18070
spec 85 598 9048
spec 18071 17 18072
* 1778 17
* 5034 127
= 18075 1384
spec 10758 1 10759
refl 18074
law 18078
subst 18076 1778 8272 18077 18079
= 1 18075
* 5034 1
* 605 59
= 18082 18083
* 16656 1
* 776 59
= 18085 18086
all 18087
spec 86 598 4904
spec 18088 1 18089
spec 18084 17 18090
subst 18081 18074 18058 18091 18079
subst 18060 18074 18068 18080 18092
subst 18060 18068 18061 18073 18093
subst 18060 18061 18048 18067 18094
= 18050 2357
refl 18030
law 18097
subst 18096 70 1648 15868 18098
subst 18057 18058 18048 18095 18099
refl 18031
law 18101
subst 18056 18030 18048 18100 18102
subst 18053 18054 18049 18055 18103
subst 18052 18031 18049 18104 18102
= 18046 143
= 18045 1
* 7165 1
* 7179 5
= 18109 1
* 17 8272
* 127 953
= 18112 1
* 1648 598
spec 16234 598 16235
* 70 598
* 163 605
= 18117 7156
refl 18116
law 18119
subst 18118 70 1648 15868 18120
= 1 18117
spec 9063 598 16246
subst 18122 18116 18111 18123 18120
subst 18113 18116 18114 18121 18124
subst 18113 18114 18048 18115 18125
* 17 1778
* 127 5034
= 18128 341
refl 18127
law 18130
subst 18129 1778 8272 18077 18131
* 7179 1
* 127 2357
= 18133 18134
spec 16244 598 16245
spec 18135 1 18136
subst 18110 18127 18111 18132 18137
subst 18110 18111 18048 18126 18138
= 18045 64
refl 16084
law 18141
subst 18140 16083 7165 18064 18142
subst 18107 18108 18048 18139 18143
refl 18044
law 18145
subst 18106 16084 18048 18144 18146
subst 18047 18054 18049 18055 18147
subst 18047 18049 18031 18105 18148
+ 142 64
= 16625 18150
= 1 18037
refl 16083
law 18153
subst 18152 16083 450 4904 18154
refl 1968
law 18156
subst 18151 450 16083 18155 18157
subst 18043 18044 18031 18149 18158
subst 18042 1968 18031 18159 4904
+ 450 1648
= 18039 18161
refl 18036
law 18163
subst 18162 16083 450 4904 18164
subst 18040 1967 18031 18160 18165
* 5 7165
+ 18167 142
= 1 18039
+ 142 18167
spec 6497 18167 6498
= 18039 1627
= 18038 1
* 7165 5
* 7179 17
= 18175 1
* 17 1314
* 17 605
* 127 18178
= 18179 1
* 9031 598
= 16225 16251
spec 9064 17 9065
spec 18182 598 18183
* 69 598
* 434 605
= 18186 7156
refl 18185
law 18188
subst 18187 69 9031 15758 18189
= 1 18186
= 1519 16214
spec 16244 5 16245
spec 18192 598 18193
subst 18191 18185 18177 18194 18189
subst 18180 18185 18181 18190 18195
subst 18180 18181 18167 18184 18196
* 17 16085
* 605 17
* 127 18199
= 18200 341
spec 10758 5 10759
refl 18198
law 18203
subst 18201 16085 1314 18202 18204
spec 18135 5 18136
subst 18176 18198 18177 18205 18206
subst 18176 18177 18167 18197 18207
= 18038 1648
refl 18035
law 18210
subst 18209 16083 7165 18064 18211
subst 18173 18174 18167 18208 18212
subst 18172 18035 18167 18213 18164
subst 18040 18170 18168 18171 18214
subst 18169 18036 18168 18215 18164
= 18022 1627
= 18021 1
* 598 9031
* 605 2220
= 18220 1
* 5 16083
* 17 18037
= 18223 70
refl 18222
law 18225
subst 18224 16083 7165 18064 18226
* 1314 17
* 18178 1
* 17 2357
= 18229 18230
spec 9064 598 9065
spec 18231 17 18232
* 16085 17
* 18199 127
= 18235 1384
refl 18234
law 18237
subst 18236 16085 1314 18202 18238
= 1 18235
* 18199 1
* 605 70
= 18241 18242
spec 18088 5 18089
spec 18243 17 18244
subst 18240 18234 18219 18245 18238
subst 18221 18234 18228 18239 18246
subst 18221 18228 18222 18233 18247
subst 18221 18222 18167 18227 18248
= 18021 2357
refl 18028
law 18251
subst 18250 69 9031 15758 18252
subst 18218 18219 18167 18249 18253
refl 18029
law 18255
subst 18217 18028 18167 18254 18256
subst 18034 18170 18168 18171 18257
subst 18034 18168 18036 18216 18258
subst 18034 18036 18031 18166 18259
mp 18032 18033 18260
intro 18261
mp 18026 18027 18262
intro 18263
mp 18020 4904 18264
intro 18265
gen 18266
mp 1971 4904 18267
intro 18268
dne 18269
mp 18011 4904 18270
intro 18271
gen 18272
mp 1974 4904 18273
intro 18274
dne 18275
mp 18003 4904 18276
intro 18277
gen 18278
mp 2023 4904 18279
intro 18280
dne 18281
intro 18282
intro 18283
gen 18284
gen 18285
gen 18286
gen 18287
mp 2030 17995 18288
intro 18289
spec 16631 1 4904
= 2000 1999
spec 16619 5 4904
+ 142 16076
= 1 18294
refl 1999
law 18296
subst 18295 1999 2000 4904 18297
mp 18292 18293 18298
intro 18299
mp 16621 18291 18300
intro 18301
mp 16633 4904 18302
intro 18303
gen 18304
mp 2003 4904 18305
intro 18306
dne 18307
mp 16624 4904 18308
intro 18309
gen 18310
mp 2006 4904 18311
intro 18312
dne 18313
intro 18314
gen 18315
gen 18316
gen 18317
mp 2020 18290 18318
intro 18319
= 17701 17996
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
all 18325
imp 18326 89
= 17886 18004
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
all 18332
imp 18333 89
+ 605 16656
= 18335 18013
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
+ 776 15012
+ 598 3965
= 18343 18344
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
* 776 148
+ 605 18352
= 18353 18013
imp 18354 89
all 18355
imp 18356 89
spec 18349 150 4904
* 605 150
+ 598 18359
* 605 25
+ 142 18361
= 18360 18362
spec 18355 25 4904
= 18353 1
+ 598 18037
+ 18366 5034
* 776 142
+ 605 18368
* 776 17
+ 18369 18370
= 18371 1
+ 450 18199
+ 18373 5034
+ 598 17106
+ 18375 18370
= 18376 1
+ 16636 18199
+ 598 18370
+ 18379 17106
= 18380 1
+ 18004 18199
+ 450 16656
+ 18383 17106
= 18384 1
+ 18178 142
+ 7156 18386
* 776 150
+ 450 18388
= 1 18389
= 18389 1
+ 7156 18178
+ 142 18392
* 127 776
+ 1132 18394
+ 450 18395
= 18396 1
+ 142 18178
+ 7156 18398
+ 450 18394
+ 1132 18400
+ 1132 1
= 18401 18402
spec 6497 18178 6498
refl 18399
law 18405
subst 18403 18398 18386 18404 18406
+ 450 18402
+ 1132 1627
= 18408 18409
spec 6537 7156 6538
spec 18410 18178 18411
subst 18397 18399 18387 18407 18412
= 18389 1627
= 18388 1
* 605 42
+ 5 127
* 776 18417
= 18418 1
+ 2357 18199
+ 16656 17106
= 18421 1
+ 7156 18199
+ 1132 17106
= 18424 18402
= 3714 8448
spec 66 605 4904
spec 18426 17 18427
refl 18423
law 18429
subst 18425 18199 18178 18428 18430
+ 1 17106
= 18421 18432
spec 18426 1 18427
refl 18420
law 18435
subst 18433 2357 7156 18434 18436
subst 18422 18423 18392 18431 18437
* 776 8
+ 16656 3714
= 18439 18440
* 809 8
+ 15012 3965
= 18442 18443
all 18444
spec 74 605 4904
spec 18445 1 18446
spec 18441 17 18447
subst 18419 18420 18392 18438 18448
= 18388 3714
spec 7318 1 7319
refl 18361
law 18452
subst 18450 25 42 18451 18453
subst 18415 18416 18392 18449 18454
refl 18362
law 18456
subst 18414 18361 18392 18455 18457
subst 18391 18393 18387 18413 18458
subst 18390 18362 18387 18459 18457
+ 7156 142
+ 18461 18178
+ 1132 450
+ 18463 18394
= 18464 1
+ 18463 1
= 18466 18409
* 17 809
+ 18468 5
+ 18469 1
+ 18468 8
= 18470 18471
all 18472
spec 23 7156 4904
spec 18473 142 18474
spec 18467 18178 18475
subst 18465 18399 18387 18407 18476
+ 18461 18199
+ 18463 17106
= 18479 18466
refl 18478
law 18481
subst 18480 18199 18178 18428 18482
= 18384 18432
= 18383 1
+ 142 7156
spec 6497 7156 6498
= 18383 1627
refl 18004
law 18489
subst 18488 2357 7156 18434 18490
subst 18485 18486 18461 18487 18491
refl 18382
law 18493
subst 18484 18004 18461 18492 18494
subst 18385 18478 18462 18483 18495
subst 18385 18462 18387 18477 18496
subst 18385 18387 18362 18460 18497
= 18380 18432
refl 18378
law 18500
subst 18499 16636 18004 4904 18501
subst 18381 18382 18362 18498 18502
+ 18178 450
+ 953 18504
= 1 18380
+ 953 450
+ 18507 18178
* 17 776
+ 18509 598
+ 18510 18394
= 18511 1
+ 450 18178
+ 953 18513
+ 598 18394
+ 18509 18515
+ 18509 1
= 18516 18517
+ 1 598
= 1727 18519
spec 15 450 4904
spec 18520 18178 18521
refl 18514
law 18523
subst 18518 18513 18504 18522 18524
+ 18510 1
+ 18509 1727
= 18526 18527
* 127 809
+ 18529 5
+ 18530 1
+ 18529 8
= 18531 18532
all 18533
spec 23 953 4904
spec 18534 450 18535
spec 18528 18178 18536
subst 18512 18514 18505 18525 18537
+ 18507 18199
+ 18510 17106
= 18540 18526
refl 18539
law 18542
subst 18541 18199 18178 18428 18543
= 18379 1
+ 450 953
spec 18520 953 18521
= 18379 1727
spec 18426 5 18427
refl 16636
law 18550
subst 18548 5034 953 18549 18551
subst 18545 18546 18507 18547 18552
subst 18499 16636 18507 18553 18501
subst 18381 18539 18508 18544 18554
subst 18381 18508 18505 18538 18555
subst 18506 18378 18505 18556 18501
+ 18504 953
+ 18394 598
+ 18559 18509
= 18560 1
+ 18178 18507
+ 18394 18517
+ 18394 1
+ 18509 18564
= 18563 18565
* 142 809
+ 18567 8
+ 18567 1
+ 5 18569
= 18568 18570
all 18571
spec 34 18178 4904
spec 18572 953 18573
spec 18566 450 18574
+ 18178 18546
+ 598 18509
+ 18394 18577
= 18578 18564
refl 18576
law 18580
subst 18579 18546 18507 18547 18581
+ 18559 1
+ 18394 1727
= 18583 18584
+ 18567 5
+ 18586 1
= 18587 18568
all 18588
spec 23 18178 4904
spec 18589 450 18590
spec 18585 953 18591
subst 18561 18576 18562 18582 18592
subst 18561 18562 18505 18575 18593
+ 18504 5034
+ 18559 18370
= 18596 18583
refl 18595
law 18598
subst 18597 5034 953 18549 18599
+ 1 18370
= 18376 18601
= 18375 1
= 18375 1727
refl 18373
law 18605
subst 18604 18199 18178 18428 18606
subst 18603 18513 18504 18522 18607
refl 18374
law 18609
subst 18602 18373 18504 18608 18610
subst 18377 18595 18558 18600 18611
subst 18377 18558 18505 18594 18612
subst 18377 18505 18378 18557 18613
subst 18377 18378 18362 18503 18614
= 18371 18601
refl 18367
law 18617
subst 18616 18366 18373 4904 18618
subst 18372 18374 18362 18615 18619
+ 7179 598
+ 953 18621
= 1 18371
+ 18621 953
+ 7374 605
+ 18625 18509
= 18626 1
+ 953 598
+ 7179 18628
+ 7374 18517
+ 18509 7376
= 18630 18631
* 450 809
+ 18633 8
+ 18633 1
+ 5 18635
= 18634 18636
all 18637
spec 34 7179 4904
spec 18638 953 18639
spec 18632 598 18640
+ 598 953
+ 7179 18642
+ 605 18509
+ 7374 18644
= 18645 7376
spec 5045 953 5046
refl 18643
law 18648
subst 18646 18642 18628 18647 18649
+ 18625 1
+ 7374 2312
= 18651 18652
+ 18633 5
+ 18654 1
= 18655 18634
all 18656
spec 23 7179 4904
spec 18657 598 18658
spec 18653 953 18659
subst 18627 18643 18629 18650 18660
subst 18627 18629 18622 18641 18661
+ 18621 5034
+ 18625 18370
= 18664 18651
refl 18663
law 18666
subst 18665 5034 953 18549 18667
= 18369 1
+ 598 7179
spec 5045 7179 5046
= 18369 2312
spec 18426 127 18427
refl 18366
law 18674
subst 18672 18037 7179 18673 18675
subst 18669 18670 18621 18671 18676
subst 18616 18366 18621 18677 18618
subst 18372 18663 18624 18668 18678
subst 18372 18624 18622 18662 18679
subst 18623 18367 18622 18680 18618
+ 953 7179
+ 598 18682
+ 18509 7374
+ 605 18684
= 18685 1
+ 953 18670
+ 605 7374
+ 18509 18688
= 18689 18517
refl 18687
law 18691
subst 18690 18670 18621 18671 18692
+ 605 18517
+ 18509 2312
= 18694 18695
spec 7204 953 7205
spec 18696 7179 18697
subst 18686 18687 18622 18693 18698
= 18353 2312
= 18352 1
* 605 18417
* 776 12029
= 18703 1
+ 5034 18037
+ 18370 18368
= 18706 1
+ 953 18037
+ 18509 18368
= 18709 18517
refl 18708
law 18711
subst 18710 18037 7179 18673 18712
+ 1 18368
= 18706 18714
refl 18705
law 18716
subst 18715 5034 953 18549 18717
subst 18707 18708 18682 18713 18718
* 776 25
+ 18370 3714
= 18720 18721
spec 18445 5 18446
spec 18722 127 18723
subst 18704 18705 18682 18719 18724
= 18352 3714
spec 6544 5 6545
refl 18359
law 18728
subst 18726 150 18417 18727 18729
subst 18701 18702 18682 18725 18730
refl 18360
law 18732
subst 18700 18359 18682 18731 18733
subst 18365 18683 18622 18699 18734
subst 18365 18622 18367 18681 18735
subst 18365 18367 18362 18620 18736
mp 18363 18364 18737
intro 18738
mp 18357 18358 18739
intro 18740
mp 18351 4904 18741
intro 18742
gen 18743
mp 18007 4904 18744
intro 18745
dne 18746
mp 18342 4904 18747
intro 18748
gen 18749
mp 18010 4904 18750
intro 18751
dne 18752
mp 18334 4904 18753
intro 18754
gen 18755
mp 1971 4904 18756
intro 18757
dne 18758
mp 18327 4904 18759
intro 18760
gen 18761
mp 1974 4904 18762
intro 18763
dne 18764
intro 18765
intro 18766
gen 18767
gen 18768
gen 18769
gen 18770
mp 1997 18320 18771
intro 18772
+ 127 161
= 1087 18774
imp 18775 89
all 18776
imp 18777 89
= 1087 161
imp 18779 89
all 18780
imp 18781 89
= 1566 7407
imp 18783 89
all 18784
imp 18785 89
= 1566 142
imp 18787 89
all 18788
imp 18789 89
imp 18786 18790
imp 1570 18791
= 1778 18
imp 18793 89
all 18794
imp 18795 89
imp 18796 11809
imp 1821 18797
all 18798
spec 1952 127 4904
spec 18799 17 18800
spec 18792 163 18801
= 163 163
spec 18780 5 4904
refl 163
law 18805
mp 18803 18804 18806
intro 18807
mp 18782 18802 18808
= 341 1954
spec 18776 1 4904
= 1998 1
= 1 18774
refl 1954
law 18814
subst 18813 1954 1955 4904 18815
+ 0 1998
= 1 18817
= 18817 1
+ 0 1384
spec 3 1384 4904
= 18817 2
refl 1955
law 18823
subst 18822 341 1384 15299 18824
subst 18819 18820 1384 18821 18825
subst 18818 1955 1384 18826 18824
subst 18812 1384 1955 18827 15299
subst 18812 1955 1954 18816 18828
mp 18810 18811 18829
intro 18830
mp 18778 18809 18831
mp 2024 4904 18832
intro 18833
gen 18834
mp 1958 4904 18835
intro 18836
dne 18837
mp 345 4904 18838
intro 18839
gen 18840
mp 1961 4904 18841
intro 18842
dne 18843
intro 18844
gen 18845
gen 18846
mp 1965 18773 18847
intro 18848
+ 5 17
= 341 18850
imp 18851 89
all 18852
imp 18853 89
= 1087 17
imp 18855 89
all 18856
imp 18857 89
= 1087 18
imp 18859 89
all 18860
imp 18861 89
imp 18862 1091
imp 18858 18863
spec 10943 1 10944
spec 18864 5 18865
mp 1177 18866 4904
spec 16913 1 16914
subst 1091 8 13 18868 4904
mp 18854 18867 18869
intro 18870
intro 18871
gen 18872
gen 18873
gen 18874
mp 1953 18849 18875
intro 18876
= 1087 2411
imp 18878 89
all 18879
= 1566 127
imp 18881 89
all 18882
imp 18883 89
+ 5443 1
= 18885 142
imp 18886 89
all 18887
imp 18888 89
spec 102 142 4904
subst 1821 0 17 17583 18890
intro 18891
= 128 0
imp 18893 89
all 18894
imp 18895 89
spec 1856 17 4904
+ 6472 1
+ 0 142
= 18898 18899
imp 18900 89
all 18901
imp 18902 89
+ 0 5
= 7408 18904
imp 18905 89
all 18906
imp 18907 89
= 143 0
imp 18909 89
all 18910
imp 18911 89
imp 18908 18912
= 6506 18
imp 18914 89
all 18915
imp 18916 89
imp 18917 10995
all 18918
spec 181 17 4904
spec 18919 0 18920
spec 18913 127 18921
= 18885 18899
imp 18923 89
all 18924
imp 18925 89
= 18898 5443
imp 18927 89
all 18928
imp 18929 89
= 6503 5447
imp 18931 89
all 18932
imp 18933 89
+ 5447 1
= 18935 5
imp 18936 89
all 18937
imp 18938 89
= 6503 5
imp 18940 89
all 18941
imp 18942 89
imp 18939 18943
imp 18934 18944
+ 0 127
+ 450 598
+ 18947 1
= 18948 17
imp 18949 89
all 18950
imp 18951 89
= 18948 5
imp 18953 89
all 18954
imp 18955 89
imp 123 18956
imp 18952 18957
all 18958
+ 17 127
spec 140 18960 4904
spec 18959 2411 18961
spec 18945 18946 18962
= 18960 2411
= 6472 1
imp 18965 18943
spec 125 18960 4904
spec 18966 2411 18967
spec 6544 17 6545
refl 2411
law 18970
subst 14044 2411 18960 18969 18971
mp 18964 18968 18972
mp 18930 18963 18973
= 143 18899
imp 18975 89
all 18976
imp 18977 89
= 18935 450
imp 18979 89
all 18980
imp 18981 89
imp 10999 18939
imp 18982 18983
+ 598 450
+ 18985 1
= 18986 17
imp 18987 89
all 18988
imp 18989 89
= 18986 5
imp 18991 89
all 18992
imp 18993 89
imp 123 18994
imp 18990 18995
all 18996
spec 140 2411 4904
spec 18997 127 18998
spec 18984 18946 18999
mp 18889 19000 4904
= 127 18946
imp 9838 10999
spec 125 127 4904
spec 19003 18946 19004
= 1 18899
spec 3 127 4904
refl 18946
law 19008
subst 19006 18946 127 19007 19009
mp 19002 19005 19010
mp 18978 19001 19011
mp 18926 18974 19012
mp 18903 18922 19013
mp 18896 18897 19014
mp 1023 18892 19015
intro 19016
= 17054 142
imp 19018 89
all 19019
imp 19020 89
= 18885 1966
imp 19022 89
all 19023
imp 19024 89
= 18935 16083
imp 19026 89
all 19027
imp 19028 89
+ 16083 1
= 19030 5
imp 19031 89
all 19032
imp 19033 89
imp 19034 18939
imp 19029 19035
spec 18997 1087 18998
spec 19036 127 19037
= 2411 1087
= 5443 1
imp 19040 18939
spec 125 2411 4904
spec 19041 1087 19042
= 1 1966
refl 1087
law 19045
subst 19044 1087 2411 4904 19046
mp 19039 19043 19047
mp 19025 19038 19048
= 16843 142
imp 19050 89
all 19051
imp 19052 89
= 17054 16076
imp 19054 89
all 19055
imp 19056 89
= 19030 15119
imp 19058 89
all 19059
imp 19060 89
+ 15119 1
= 19062 5
imp 19063 89
all 19064
imp 19065 89
imp 19066 19034
imp 19061 19067
+ 18037 1
= 19069 17
imp 19070 89
all 19071
imp 19072 89
= 19069 5
imp 19074 89
all 19075
imp 19076 89
imp 123 19077
imp 19073 19078
all 19079
spec 140 1087 4904
spec 19080 1998 19081
spec 19068 127 19082
= 1627 450
imp 19084 89
all 19085
imp 19086 89
= 1727 598
imp 19088 89
all 19089
imp 19090 89
= 19030 16085
imp 19092 89
all 19093
imp 19094 89
imp 123 19095
imp 19091 19096
= 2312 605
imp 19098 89
all 19099
imp 19100 89
+ 18199 1
= 19102 5034
imp 19103 89
all 19104
imp 19105 89
imp 123 19106
imp 19101 19107
all 19108
= 3668 127
imp 19110 89
all 19111
imp 19112 89
+ 18370 1
= 19114 163
imp 19115 89
all 19116
imp 19117 89
imp 123 19118
imp 19113 19119
all 19120
all 19121
spec 172 142 4904
spec 19122 142 19123
spec 19109 1 19124
spec 19097 5 19125
spec 107 142 4904
mp 19087 19126 19127
imp 375 367
spec 221 5 4904
spec 19129 1 19130
mp 215 19131 4904
mp 219 19128 19132
mp 19057 19083 19133
= 1998 127
= 16076 1
imp 19136 19066
spec 125 1998 4904
spec 19137 127 19138
mp 19135 19139 4904
mp 19053 19134 19140
mp 19021 19049 19141
mp 18889 19017 19142
mp 18884 4904 19143
intro 19144
= 1778 142
imp 19146 89
all 19147
imp 19148 89
spec 19147 1 4904
= 16617 5443
+ 1 16085
= 19152 6543
= 16085 142
imp 19153 19154
+ 1 18199
= 19156 13
= 18199 5
imp 19157 19158
all 19159
spec 46 1566 4904
spec 19160 127 19161
spec 19155 142 19162
= 17701 1
+ 16076 1566
+ 15119 16085
= 19166 1
* 450 25
* 598 150
= 19169 1
= 19169 1778
refl 19168
law 19172
subst 19171 25 5 4904 19173
subst 19170 1966 5443 4904 19174
= 1 19169
* 598 128
+ 15119 1778
= 19177 19178
spec 5037 17 5038
spec 19179 1 19180
subst 19176 19168 19165 19181 19173
subst 19167 19168 5443 19175 19182
= 17701 19152
= 1 15119
refl 16076
law 19186
subst 19185 16076 142 4904 19187
refl 16617
law 19189
subst 19184 142 16076 19188 19190
subst 19164 19165 5443 19183 19191
mp 19151 19163 19192
mp 18881 19150 19193
intro 19194
mp 19149 4904 19195
intro 19196
gen 19197
mp 122 4904 19198
intro 19199
dne 19200
mp 18884 4904 19201
intro 19202
mp 215 19145 19203
intro 19204
dne 19205
mp 18884 4904 19206
intro 19207
gen 19208
mp 18880 4904 19209
intro 19210
dne 19211
mp 18858 4904 19212
intro 19213
gen 19214
mp 344 4904 19215
intro 19216
dne 19217
intro 19218
intro 19219
gen 19220
gen 19221
gen 19222
mp 1948 18877 19223
intro 19224
mp 1923 4904 4904
intro 19226
intro 19227
mp 1925 4904 19228
intro 19229
dne 19230
mp 371 4904 4904
intro 19232
intro 19233
mp 1922 19231 19234
intro 19235
dne 19236
mp 371 4904 19237
mp 1925 4904 17752
intro 19239
dne 19240
mp 502 4904 19241
imp 583 502
imp 454 19243
all 19244
imp 19245 89
imp 11068 19246
imp 19247 89
imp 19248 89
imp 15880 19249
mp 19248 4904 4904
intro 19251
intro 19252
mp 19250 4904 19253
intro 19254
dne 19255
mp 19245 4904 4904
intro 19257
intro 19258
mp 19247 19256 19259
intro 19260
dne 19261
spec 19244 1 19262
mp 583 19263 4904
mp 502 19264 4904
intro 19265
intro 19266
gen 19267
mp 1929 19242 19268
intro 19269
mp 1932 19238 19270
intro 19271
intro 19272
gen 19273
gen 19274
gen 19275
mp 1939 19225 19276
intro 19277
imp 1894 89
all 19279
imp 19280 89
imp 16836 89
all 19282
imp 19283 89
spec 19282 1 4904
imp 2065 16836
imp 2106 16866
all 19287
imp 16960 16892
all 19289
all 19290
spec 1898 127 4904
spec 19291 17 19292
spec 19288 5 19293
spec 19286 1 19294
mp 1872 19295 4904
mp 1894 19285 19296
intro 19297
mp 19284 4904 19298
intro 19299
gen 19300
mp 1874 4904 19301
intro 19302
dne 19303
mp 19281 4904 19304
intro 19305
gen 19306
mp 1877 17494 19307
intro 19308
dne 19309
mp 1915 4904 19310
intro 19311
= 5 5
imp 206 19313
+ 59 17
= 19315 17
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
imp 201 19320
imp 19321 89
imp 250 19322
imp 19323 89
imp 19314 19324
imp 19325 89
spec 1913 5 4904
intro 6225
mp 19314 4904 19328
mp 19323 19329 17552
intro 19330
mp 19326 19327 19331
intro 19332
mp 1915 4904 19333
intro 19334
mp 207 19312 19335
intro 19336
dne 19337
gen 19338
gen 19339
mp 1917 19278 19340
intro 19341
mp 1882 4904 17587
mp 509 4904 17580
spec 1885 5 4904
mp 1871 4904 16975
intro 19346
dne 19347
mp 1869 19345 19348
intro 19349
mp 1887 19344 19350
intro 19351
intro 19352
mp 1891 19343 19353
intro 19354
intro 19355
gen 19356
gen 19357
gen 19358
gen 19359
mp 1899 19342 19360
intro 19361
spec 251 1 4904
mp 250 19363 4904
imp 16748 89
all 19365
imp 19366 89
imp 16761 89
all 19368
imp 19369 89
subst 1118 5 208 4904 6225
= 7 183
imp 19372 89
all 19373
imp 19374 89
+ 2656 5
= 19376 142
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
imp 19375 19381
imp 19382 89
imp 19383 89
all 19384
spec 403 1 4904
spec 402 17 19386
+ 4976 1
= 19388 450
imp 19389 89
imp 16406 19390
imp 19391 89
imp 19392 89
all 19393
imp 19394 89
imp 19395 89
all 19396
imp 19397 89
= 7 649
imp 19399 89
all 19400
imp 19401 89
+ 654 1
= 19403 598
imp 19404 89
imp 19402 19405
imp 19406 89
imp 19407 89
all 19408
imp 19409 89
imp 19410 89
all 19411
imp 19412 89
spec 19411 1 4904
imp 672 19378
imp 19415 89
spec 19393 5 4904
mp 672 4904 4904
mp 19377 19418 4904
intro 19419
mp 19416 19417 19420
intro 19421
mp 19395 19414 19422
intro 19423
mp 19413 4904 19424
intro 19425
gen 19426
mp 19379 4904 19427
intro 19428
dne 19429
intro 19430
mp 19380 4904 4904
intro 19432
intro 19433
mp 19382 4904 19434
intro 19435
dne 19436
mp 19380 19431 19437
intro 19438
mp 19375 4904 4904
intro 19440
intro 19441
mp 19382 4904 19442
intro 19443
dne 19444
mp 19375 19439 19445
intro 19446
mp 19383 19447 4904
mp 19398 4904 19448
intro 19449
gen 19450
mp 19385 19387 19451
intro 19452
dne 19453
subst 19370 208 5 19371 19454
mp 19367 4904 19455
intro 19456
gen 19457
mp 211 19364 19458
intro 19459
dne 19460
intro 19461
gen 19462
gen 19463
mp 1881 19362 19464
intro 19465
mp 102 4904 16189
spec 92 1 4904
mp 92 4904 19468
gen 11316
mp 1860 19469 19470
intro 19471
mp 1863 19467 19472
intro 19473
gen 19474
mp 1867 19466 19475
intro 19476
spec 229 1 4904
spec 228 0 19478
mp 1855 19479 4904
mp 112 19480 11014
intro 19481
gen 19482
mp 1857 19477 19483
intro 19484
imp 2389 2351
imp 19486 89
imp 19487 89
all 19488
imp 19489 89
imp 19490 2365
imp 19491 89
imp 19492 89
imp 2514 19493
imp 19494 89
imp 19495 89
imp 2374 19496
imp 19497 89
= 17 142
imp 4961 19499
imp 19498 19500
imp 7816 11205
imp 14279 19502
all 19503
all 19504
spec 11921 5 11961
spec 19505 1 19506
spec 11236 127 19507
spec 19501 17 19508
mp 1833 19509 4904
mp 1794 19510 4904
mp 16799 4904 19511
intro 19512
gen 19513
mp 1844 4904 19514
intro 19515
dne 19516
intro 19517
gen 19518
intro 19519
gen 19520
gen 19521
gen 19522
gen 19523
mp 1852 19485 19524
intro 19525
imp 1731 89
= 8 450
imp 19528 89
all 19529
imp 19530 89
imp 19531 9838
imp 10999 19532
spec 229 127 4904
spec 19533 5 19534
imp 1765 2200
all 19536
imp 19537 1612
imp 1612 19537
imp 19539 89
imp 19538 19540
imp 1810 1811
all 19542
imp 2389 2515
all 19544
imp 3531 2583
all 19546
imp 19547 17267
imp 17267 19547
imp 19549 89
imp 19548 19550
imp 19551 89
imp 2399 19552
imp 19545 19553
imp 2311 19554
imp 2298 19555
imp 4092 7735
all 19557
imp 3819 2302
all 19559
= 1727 17
imp 19561 89
all 19562
imp 19563 89
imp 19560 19564
imp 19564 19560
imp 19566 89
imp 19565 19567
imp 19568 89
imp 3719 19569
imp 19558 19570
imp 7742 19571
imp 3713 19572
all 19573
imp 4367 1075
all 19575
imp 3955 583
all 19577
= 2312 17
imp 19579 89
all 19580
imp 19581 89
imp 19578 19582
imp 19582 19578
imp 19584 89
imp 19583 19585
imp 19586 89
imp 3970 19587
imp 19576 19588
imp 1086 19589
imp 3964 19590
all 19591
all 19592
imp 4620 1075
all 19594
imp 4323 583
all 19596
imp 19597 1612
imp 1612 19597
imp 19599 89
imp 19598 19600
imp 19601 89
imp 4246 19602
imp 19595 19603
imp 1086 19604
imp 4240 19605
all 19606
all 19607
all 19608
spec 1625 450 4904
spec 19609 127 19610
spec 19593 142 19611
spec 19574 5 19612
spec 19556 1 19613
= 2312 5
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
imp 19619 17075
spec 645 450 4904
spec 19620 51 19621
mp 19527 19622 4904
mp 1776 19614 19623
mp 1777 19624 4904
imp 2532 19545
imp 7753 19558
all 19627
imp 4367 1076
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 1086 3970
imp 3964 19634
imp 19635 89
imp 19633 19636
imp 19637 89
imp 19638 89
imp 1024 19639
imp 19640 89
imp 19641 89
imp 4351 19642
imp 19643 89
imp 19644 19576
all 19645
all 19646
spec 1683 450 4904
spec 19647 142 19648
spec 19628 5 19649
spec 19626 1 19650
mp 1833 19651 4904
mp 19543 19625 19652
imp 2532 2523
imp 7753 7744
all 19655
imp 19644 19635
all 19657
all 19658
spec 1688 450 4904
spec 19659 142 19660
spec 19656 5 19661
spec 19654 1 19662
mp 1833 19663 4904
mp 1776 19664 19623
mp 1777 19665 4904
mp 1822 19653 19666
mp 19538 4904 4904
intro 19668
intro 19669
mp 19541 19667 19670
intro 19671
dne 19672
imp 4961 19547
imp 4092 2302
all 19675
imp 7753 19676
all 19677
imp 4367 583
all 19679
imp 19644 19680
all 19681
all 19682
spec 1695 450 4904
spec 19683 142 19684
spec 19678 127 19685
spec 19674 17 19686
mp 1794 19687 4904
mp 19537 19673 19688
mp 1612 19535 19689
imp 1810 2200
all 19691
imp 19692 16307
imp 16307 19692
imp 19694 89
imp 19693 19695
imp 1765 1766
all 19697
imp 3531 2515
all 19699
imp 2389 2583
all 19701
imp 19702 17263
imp 17263 19702
imp 19704 89
imp 19703 19705
imp 19706 89
imp 2399 19707
imp 19700 19708
imp 2311 19709
imp 2298 19710
imp 3704 2302
all 19712
imp 19713 1612
imp 1612 19713
imp 19715 89
imp 19714 19716
imp 19717 89
imp 3719 19718
imp 19558 19719
imp 7742 19720
imp 3713 19721
all 19722
imp 4048 583
all 19724
imp 19725 10995
imp 10995 19725
imp 19727 89
imp 19726 19728
imp 19729 89
imp 3970 19730
imp 19576 19731
imp 1086 19732
imp 3964 19733
all 19734
all 19735
spec 19609 5 19610
spec 19736 142 19737
spec 19723 127 19738
spec 19711 17 19739
mp 1776 19740 19623
mp 1777 19741 4904
imp 4961 19700
spec 19628 127 19649
spec 19743 17 19744
mp 1794 19745 4904
mp 19698 19742 19746
imp 4961 2523
spec 19656 127 19661
spec 19748 17 19749
mp 1794 19750 4904
mp 1776 19751 19623
mp 1777 19752 4904
mp 1783 19747 19753
mp 19693 4904 4904
intro 19755
intro 19756
mp 19696 19754 19757
intro 19758
dne 19759
imp 2532 19702
spec 19678 5 19685
spec 19761 1 19762
mp 1833 19763 4904
mp 19692 19760 19764
mp 16307 19690 19765
mp 1834 4904 19766
intro 19767
imp 1810 1700
imp 19769 89
imp 19770 89
all 19771
imp 19772 89
imp 1706 1822
imp 1776 19774
imp 19775 89
imp 19773 19776
imp 19777 89
imp 19778 89
imp 1698 19779
imp 19780 89
imp 19781 89
imp 1795 19782
imp 19783 89
imp 1697 1023
imp 2389 1700
imp 19786 89
imp 19787 89
all 19788
imp 19789 89
imp 1706 2399
imp 2298 19791
imp 19792 89
imp 19790 19793
imp 19794 89
imp 19795 89
imp 19785 19796
imp 19797 89
imp 19798 89
imp 2374 19799
imp 19800 89
imp 19801 1023
imp 4092 1700
imp 19803 89
imp 19804 89
all 19805
imp 19806 89
imp 1706 3719
imp 3713 19808
imp 19809 89
imp 19807 19810
imp 19811 89
imp 19812 89
imp 1698 19813
imp 19814 89
imp 19815 89
imp 4076 19816
imp 19817 89
imp 19818 1021
all 19819
spec 1720 450 4904
spec 19820 5 19821
spec 19802 1 19822
imp 206 1023
= 1648 5
imp 19825 89
imp 2389 19826
imp 19827 89
imp 19828 89
all 19829
imp 19830 89
imp 207 2362
imp 2298 19832
imp 19833 89
imp 19831 19834
imp 19835 89
imp 19836 89
imp 19824 19837
imp 19838 89
imp 19839 89
imp 2374 19840
imp 19841 89
subst 19842 142 0 4904 4904
mp 19784 19823 19843
subst 1118 5 0 19844 6225
imp 1697 1130
imp 16183 89
imp 1765 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
imp 1706 1783
imp 1776 19853
imp 19854 89
imp 19852 19855
imp 19856 89
imp 19857 89
imp 19846 19858
imp 19859 89
imp 19860 89
imp 1732 19861
imp 19862 89
imp 1697 1733
imp 3531 1700
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 19869 19793
imp 19870 89
imp 19871 89
imp 19864 19872
imp 19873 89
imp 19874 89
imp 3517 19875
imp 19876 89
imp 19877 1733
spec 19820 127 19821
spec 19878 17 19879
imp 206 1733
= 3261 5
imp 19882 89
imp 3531 19883
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
imp 207 8755
imp 2298 19889
imp 19890 89
imp 19888 19891
imp 19892 89
imp 19893 89
imp 19881 19894
imp 19895 89
imp 19896 89
imp 3517 19897
imp 19898 89
subst 19899 142 0 4904 4904
mp 19863 19880 19900
subst 9838 0 5 19845 19901
mp 1834 4904 19902
intro 19903
mp 1777 19768 19904
intro 19905
dne 19906
mp 1834 4904 19907
intro 19908
imp 2532 2374
imp 7753 4076
all 19911
imp 19644 4351
all 19913
all 19914
spec 1725 450 4904
spec 19915 142 19916
spec 19912 5 19917
spec 19910 1 19918
mp 1833 19919 4904
mp 1731 19920 4904
subst 1118 5 0 19921 6225
imp 4961 3517
spec 19912 127 19917
spec 19923 17 19924
mp 1794 19925 4904
mp 1731 19926 4904
subst 9838 0 5 19922 19927
mp 1834 4904 19928
intro 19929
mp 19527 19909 19930
intro 19931
dne 19932
intro 19933
intro 19934
gen 19935
gen 19936
gen 19937
gen 19938
gen 19939
gen 19940
mp 1842 19526 19941
intro 19942
mp 1020 4904 4904
intro 19944
mp 1094 4904 4904
intro 19946
intro 19947
mp 1096 4904 19948
intro 19949
dne 19950
mp 1094 19945 19951
intro 19952
mp 1081 4904 4904
intro 19954
intro 19955
mp 1096 4904 19956
intro 19957
dne 19958
mp 1081 19953 19959
intro 19960
mp 1097 4904 4904
intro 19962
intro 19963
mp 1099 4904 19964
intro 19965
dne 19966
mp 1097 19961 19967
intro 19968
mp 1024 4904 4904
intro 19970
intro 19971
mp 1099 4904 19972
intro 19973
dne 19974
mp 1024 19969 19975
intro 19976
mp 1100 4904 4904
intro 19978
intro 19979
mp 1102 4904 19980
intro 19981
dne 19982
mp 1100 19977 19983
intro 19984
mp 1022 4904 4904
intro 19986
intro 19987
mp 1102 4904 19988
intro 19989
dne 19990
mp 1022 19985 19991
intro 19992
mp 1103 19993 4904
intro 19994
intro 19995
gen 19996
gen 19997
gen 19998
gen 19999
mp 1726 19943 20000
intro 20001
mp 1697 4904 8849
intro 20003
mp 1708 4904 4904
intro 20005
intro 20006
mp 1710 4904 20007
intro 20008
dne 20009
mp 1708 20004 20010
intro 20011
mp 1705 4904 4904
intro 20013
intro 20014
mp 1710 4904 20015
intro 20016
dne 20017
mp 1705 20012 20018
intro 20019
mp 1711 4904 4904
intro 20021
intro 20022
mp 1713 4904 20023
intro 20024
dne 20025
mp 1711 20020 20026
intro 20027
mp 1698 4904 4904
intro 20029
intro 20030
mp 1713 4904 20031
intro 20032
dne 20033
mp 1698 20028 20034
intro 20035
mp 1714 4904 4904
intro 20037
intro 20038
mp 1716 4904 20039
intro 20040
dne 20041
mp 1714 20036 20042
intro 20043
mp 1129 4904 4904
intro 20045
intro 20046
mp 1716 4904 20047
intro 20048
dne 20049
mp 1129 20044 20050
intro 20051
mp 1717 20052 4904
intro 20053
gen 20054
gen 20055
gen 20056
mp 1721 20002 20057
intro 20058
spec 581 5 4904
imp 1647 1649
imp 1794 20061
imp 3531 2351
imp 20063 89
imp 20064 89
all 20065
imp 20066 89
imp 20067 2365
imp 20068 89
imp 20069 89
imp 4948 20070
imp 20071 89
imp 20072 89
imp 3517 20073
imp 20074 89
imp 1765 1811
imp 20075 20076
all 20077
imp 2550 2515
imp 8271 20079
all 20080
all 20081
imp 5298 1650
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
= 3965 17
imp 20088 89
all 20089
imp 20090 89
imp 20091 89
imp 1173 20092
imp 3964 20093
imp 20094 89
imp 20087 20095
imp 20096 89
imp 20097 89
imp 1633 20098
imp 20099 89
imp 20100 89
imp 5284 20101
imp 20102 89
imp 4092 1075
imp 20103 20104
all 20105
all 20106
all 20107
spec 1677 142 4904
spec 20108 127 20109
spec 20082 17 20110
spec 20078 5 20111
spec 20062 1 20112
mp 1671 20113 4904
mp 1074 20114 4904
mp 1075 20060 20115
intro 20116
intro 20117
gen 20118
intro 20119
gen 20120
gen 20121
gen 20122
gen 20123
mp 1696 20059 20124
intro 20125
mp 1085 4904 4904
mp 1086 20127 4904
intro 20128
mp 1094 20129 19951
intro 20130
mp 1081 20131 19959
intro 20132
mp 1097 20133 19967
intro 20134
mp 1024 20135 19975
intro 20136
mp 1100 20137 19983
intro 20138
mp 1022 20139 19991
intro 20140
mp 1103 20141 4904
intro 20142
intro 20143
intro 20144
gen 20145
gen 20146
gen 20147
gen 20148
mp 1689 20126 20149
intro 20150
intro 20115
gen 20152
intro 20153
gen 20154
gen 20155
gen 20156
gen 20157
mp 1684 20151 20158
intro 20159
= 9031 142
imp 1636 1499
imp 20162 89
imp 20163 89
imp 269 20164
imp 20165 89
imp 20166 89
all 20167
imp 20168 89
imp 20169 89
all 20170
imp 20171 89
imp 1754 12918
imp 20173 89
imp 20174 89
imp 269 20175
imp 20176 89
imp 20177 89
all 20178
imp 20179 89
imp 20180 89
all 20181
imp 20182 89
imp 1765 119
imp 20183 20184
imp 3520 11481
imp 20186 89
imp 20187 89
imp 269 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
imp 20193 89
all 20194
imp 20195 89
imp 3531 119
imp 20196 20197
all 20198
imp 4081 1408
imp 20200 89
imp 20201 89
imp 269 20202
imp 20203 89
imp 20204 89
all 20205
imp 20206 89
imp 20207 89
all 20208
imp 20209 89
imp 4092 119
imp 20210 20211
all 20212
all 20213
spec 1424 450 4904
spec 20214 127 20215
spec 20199 1 20216
spec 20185 5 20217
mp 1647 20218 4904
mp 20172 20219 4904
subst 1766 1 5 20220 4904
intro 20221
mp 1649 4904 4904
intro 20223
intro 20224
mp 1651 4904 20225
intro 20226
dne 20227
mp 1649 20222 20228
intro 20229
mp 1647 4904 4904
intro 20231
intro 20232
mp 1651 4904 20233
intro 20234
dne 20235
mp 1647 20230 20236
intro 20237
mp 1652 20238 4904
mp 20161 4904 20239
intro 20240
gen 20241
mp 1654 4904 20242
intro 20243
dne 20244
intro 20245
mp 1662 4904 4904
intro 20247
intro 20248
mp 1664 4904 20249
intro 20250
dne 20251
mp 1662 20246 20252
intro 20253
mp 1655 4904 4904
intro 20255
intro 20256
mp 1664 4904 20257
intro 20258
dne 20259
mp 1655 20254 20260
intro 20261
mp 1665 4904 4904
intro 20263
intro 20264
mp 1667 4904 20265
intro 20266
dne 20267
mp 1665 20262 20268
intro 20269
mp 1633 4904 4904
intro 20271
intro 20272
mp 1667 4904 20273
intro 20274
dne 20275
mp 1633 20270 20276
intro 20277
mp 1668 4904 4904
intro 20279
intro 20280
mp 1670 4904 20281
intro 20282
dne 20283
mp 1668 20278 20284
intro 20285
mp 1632 4904 4904
intro 20287
intro 20288
mp 1670 4904 20289
intro 20290
dne 20291
mp 1632 20286 20292
intro 20293
mp 1671 20294 4904
intro 20295
intro 20296
gen 20297
gen 20298
gen 20299
gen 20300
gen 20301
mp 1678 20160 20302
intro 20303
imp 1563 89
all 20305
imp 769 1751
all 20307
all 20308
imp 20309 847
imp 20310 89
imp 20311 89
imp 269 20312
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
spec 1303 142 4904
spec 20323 5 20324
imp 2743 89
all 20326
imp 769 2335
all 20328
all 20329
imp 20330 847
imp 20331 89
imp 20332 89
imp 269 20333
imp 20334 89
imp 20335 89
all 20336
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
imp 20341 89
all 20342
imp 20343 89
spec 1303 450 4904
spec 20344 142 20345
= 18229 450
imp 20347 89
all 20348
imp 20349 89
= 18229 2220
imp 20351 89
all 20352
imp 20353 89
* 18394 1
= 20355 163
imp 20356 89
all 20357
imp 20358 89
imp 20359 3718
imp 1086 20360
* 161 1
= 20362 1998
imp 20363 89
all 20364
imp 20365 89
imp 20366 1308
imp 1173 20367
all 20368
spec 1527 5 4904
spec 20369 598 20370
spec 20361 17 20371
subst 16182 9031 142 4904 16187
subst 17276 9031 0 16185 20373
mp 1733 4904 20374
intro 20375
mp 1268 20372 20376
= 20355 5
imp 20378 89
all 20379
imp 20380 89
subst 20381 142 9031 20373 4904
mp 20354 20377 20382
mp 11192 4904 20383
intro 20384
= 18229 5
imp 20386 89
all 20387
imp 20388 89
= 20355 17
imp 20390 89
all 20391
imp 20392 89
imp 1308 20381
imp 20393 20394
* 18567 1
= 20396 17
imp 20397 89
all 20398
imp 20399 89
= 20396 5
imp 20401 89
all 20402
imp 20403 89
imp 1308 20404
imp 20400 20405
all 20406
spec 1312 1314 4904
spec 20407 1 20408
spec 20395 142 20409
imp 12775 1751
all 20411
all 20412
s 18567
+ 20414 1
= 20415 12780
imp 20416 89
all 20417
imp 20418 89
+ 12785 18567
= 17 20420
imp 20421 89
all 20422
imp 20423 89
imp 20424 89
imp 20419 20425
imp 20426 89
imp 20427 89
imp 20413 20428
imp 20429 89
imp 20430 89
imp 269 20431
imp 20432 89
imp 20433 89
all 20434
imp 20435 89
imp 20436 89
all 20437
imp 20438 89
= 648 598
imp 20440 89
all 20441
imp 20442 89
imp 12850 2335
all 20444
all 20445
* 450 1533
s 20447
+ 20448 1
= 20449 12856
imp 20450 89
all 20451
imp 20452 89
+ 12861 20447
= 17 20454
imp 20455 89
all 20456
imp 20457 89
imp 20458 89
imp 20453 20459
imp 20460 89
imp 20461 89
imp 20446 20462
imp 20463 89
imp 20464 89
imp 269 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
all 20471
imp 20472 89
imp 11356 20381
imp 20473 20474
imp 9990 20475
= 7551 776
imp 20477 89
all 20478
imp 20479 89
imp 2779 3690
all 20481
all 20482
= 648 2785
imp 20484 89
all 20485
imp 20486 89
+ 2790 142
= 17 20488
imp 20489 89
all 20490
imp 20491 89
imp 20492 89
imp 20487 20493
imp 20494 89
imp 20495 89
imp 20483 20496
imp 20497 89
imp 20498 89
imp 269 20499
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
imp 20504 89
all 20505
imp 20506 89
imp 3908 3690
all 20508
all 20509
imp 20510 3944
imp 20511 89
imp 20512 89
imp 269 20513
imp 20514 89
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
all 20519
imp 20520 89
imp 20521 1308
imp 20507 20522
imp 20480 20523
all 20524
= 4918 127
imp 20526 89
all 20527
imp 20528 89
imp 11992 3925
all 20530
all 20531
= 648 11998
imp 20533 89
all 20534
imp 20535 89
+ 12003 142
= 17 20537
imp 20538 89
all 20539
imp 20540 89
imp 20541 89
imp 20536 20542
imp 20543 89
imp 20544 89
imp 20532 20545
imp 20546 89
imp 20547 89
imp 269 20548
imp 20549 89
imp 20550 89
all 20551
imp 20552 89
imp 20553 89
all 20554
imp 20555 89
imp 4367 1308
imp 20556 20557
imp 20529 20558
all 20559
all 20560
imp 6254 1499
imp 20562 89
imp 20563 89
imp 269 20564
imp 20565 89
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
all 20570
imp 20571 89
imp 4620 1308
imp 20572 20573
imp 147 20574
all 20575
all 20576
all 20577
spec 1517 598 4904
spec 20578 386 20579
spec 20561 450 20580
spec 20525 1314 20581
spec 20476 1 20582
= 1727 142
imp 20584 89
all 20585
imp 20586 89
imp 20587 89
spec 19620 127 19621
mp 20588 20589 4904
mp 20443 20583 20590
imp 9490 1499
imp 20592 89
imp 20593 89
imp 269 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
all 20600
imp 20601 89
* 127 1533
s 20603
+ 20604 1
= 20605 12856
imp 20606 89
all 20607
imp 20608 89
+ 12861 20603
= 17 20610
imp 20611 89
all 20612
imp 20613 89
imp 20614 89
imp 20609 20615
imp 20616 89
imp 20617 89
imp 20446 20618
imp 20619 89
imp 20620 89
imp 269 20621
imp 20622 89
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
all 20627
imp 20628 89
imp 2349 20629
imp 863 3690
all 20631
all 20632
* 127 1735
s 20634
+ 20635 1
= 20636 872
imp 20637 89
all 20638
imp 20639 89
+ 877 20634
= 17 20641
imp 20642 89
all 20643
imp 20644 89
imp 20645 89
imp 20640 20646
imp 20647 89
imp 20648 89
imp 20633 20649
imp 20650 89
imp 20651 89
imp 269 20652
imp 20653 89
imp 20654 89
all 20655
imp 20656 89
imp 20657 89
all 20658
imp 20659 89
imp 8350 20660
all 20661
spec 1015 598 4904
spec 20662 127 20663
spec 20630 5 20664
mp 20602 20665 4904
mp 20439 20591 20666
mp 2743 20667 4904
mp 20389 20410 20668
imp 11356 2200
spec 20670 1 4904
mp 2743 20671 4904
mp 454 20669 20672
mp 20350 20385 20673
intro 20674
imp 2349 1766
spec 20676 5 4904
mp 20602 20677 4904
mp 20161 20675 20678
mp 89 4904 20679
intro 20680
gen 20681
mp 20327 20346 20682
intro 20683
dne 20684
mp 89 4904 20685
intro 20686
gen 20687
mp 20306 20325 20688
intro 20689
dne 20690
intro 20691
dne 20692
intro 20693
mp 1613 4904 20694
imp 9501 89
all 20696
spec 20344 17 20345
imp 1308 1091
imp 18858 20699
all 20700
spec 1312 5 4904
spec 20701 1 20702
spec 1310 142 20703
imp 2732 11481
imp 20705 89
imp 20706 89
imp 269 20707
imp 20708 89
imp 20709 89
all 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
= 2312 450
imp 20716 89
all 20717
imp 20718 89
imp 11345 11508
imp 20720 89
imp 20721 89
imp 269 20722
imp 20723 89
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
all 20728
imp 20729 89
imp 2349 1177
imp 20730 20731
imp 20719 20732
= 3668 598
imp 20734 89
all 20735
imp 20736 89
imp 20510 11548
imp 20738 89
imp 20739 89
imp 269 20740
imp 20741 89
imp 20742 89
all 20743
imp 20744 89
imp 20745 89
all 20746
imp 20747 89
imp 12128 1308
imp 20748 20749
imp 20737 20750
all 20751
= 3897 127
imp 20753 89
all 20754
imp 20755 89
imp 4184 3925
all 20757
all 20758
= 648 4206
imp 20760 89
all 20761
imp 20762 89
+ 4211 142
= 17 20764
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
imp 20763 20769
imp 20770 89
imp 20771 89
imp 20759 20772
imp 20773 89
imp 20774 89
imp 269 20775
imp 20776 89
imp 20777 89
all 20778
imp 20779 89
imp 20780 89
all 20781
imp 20782 89
imp 20783 20557
imp 20756 20784
all 20785
all 20786
spec 20578 450 20579
spec 20787 127 20788
spec 20752 5 20789
spec 20733 1 20790
mp 20587 20791 4904
mp 20715 20792 4904
mp 9501 20793 4904
mp 1308 20704 20794
spec 452 17 4904
spec 20676 1 4904
mp 9501 20797 4904
mp 1649 20796 20798
intro 20799
mp 454 20795 20800
mp 17700 4904 20801
intro 20802
gen 20803
mp 20697 20698 20804
intro 20805
dne 20806
intro 20807
gen 20808
intro 20809
mp 1614 20695 20810
intro 20811
intro 20812
intro 20813
intro 20814
intro 20815
gen 20816
gen 20817
gen 20818
gen 20819
gen 20820
mp 1626 20304 20821
intro 20822
spec 343 1 4904
= 142 208
imp 20825 89
all 20826
spec 213 127 4904
mp 1173 20828 4904
= 163 17
* 163 208
= 20831 235
* 161 208
* 127 208
= 20833 20834
= 161 127
imp 20835 20836
* 1448 208
= 20838 236
= 1448 5
imp 20839 20840
all 20841
spec 244 163 4904
spec 20842 17 20843
spec 20837 1 20844
= 20362 341
* 161 450
= 20847 1
* 2414 17
= 20849 1
= 1566 9306
spec 66 142 4904
spec 20851 17 20852
subst 20850 161 2215 20853 4904
= 1 20849
* 16011 17
= 20856 1
* 142 2210
= 20858 1
* 9041 142
spec 15323 142 15324
= 20847 9306
spec 9658 5 9659
refl 16238
law 20864
subst 20862 163 9041 20863 20865
= 1 20847
* 142 70
= 20362 20868
spec 15310 5 15311
spec 20869 142 20870
subst 20867 16238 16229 20871 20865
subst 20859 16238 20860 20866 20872
subst 20859 20860 15262 20861 20873
* 142 16076
= 20875 1087
spec 20851 5 20852
refl 16252
law 20878
subst 20876 1998 9035 20877 20879
* 16011 1
* 142 1566
= 20881 20882
spec 15310 142 15311
spec 20883 5 20884
subst 20857 16252 16229 20880 20885
subst 20857 16229 15262 20874 20886
= 20849 1648
spec 20851 127 20852
refl 16212
law 20890
subst 20888 2092 7923 20889 20891
subst 20850 16226 15262 20887 20892
subst 20855 16212 15262 20893 20891
subst 20848 20860 15262 20861 20866
subst 20848 15262 16212 20894 20895
subst 20848 16212 2215 20854 20896
subst 20846 142 208 4904 20897
mp 20832 20845 20898
mp 20830 4904 20899
intro 20900
gen 20901
mp 20827 20829 20902
intro 20903
dne 20904
mp 1305 20824 20905
intro 20906
mp 345 4904 20907
intro 20908
gen 20909
mp 1522 4904 20910
intro 20911
dne 20912
intro 20913
intro 20914
gen 20915
gen 20916
gen 20917
mp 1528 20823 20918
intro 20919
spec 20344 1 20345
= 3330 1581
imp 20922 89
all 20923
imp 20924 89
+ 1586 450
= 17 20926
imp 20927 89
all 20928
imp 20929 89
imp 20930 89
imp 20925 20931
imp 20932 89
imp 20933 89
imp 1754 20934
imp 20935 89
imp 20936 89
imp 269 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
= 15121 1581
imp 20946 89
all 20947
imp 20948 89
+ 1586 15119
= 17 20950
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
imp 20949 20955
imp 20956 89
imp 20957 89
imp 1754 20958
imp 20959 89
imp 20960 89
imp 269 20961
imp 20962 89
imp 20963 89
all 20964
imp 20965 89
imp 20966 89
all 20967
imp 20968 89
* 605 142
s 20970
+ 20971 1
= 20972 2695
imp 20973 89
all 20974
imp 20975 89
+ 2700 20970
= 17 20977
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
imp 20976 20982
imp 20983 89
imp 20984 89
imp 3520 20985
imp 20986 89
imp 20987 89
imp 269 20988
imp 20989 89
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
all 20994
imp 20995 89
imp 3531 18812
imp 20996 20997
imp 3792 12413
imp 20999 89
imp 21000 89
imp 269 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
imp 3819 119
imp 21009 21010
all 21011
imp 4356 1408
imp 21013 89
imp 21014 89
imp 269 21015
imp 21016 89
imp 21017 89
all 21018
imp 21019 89
imp 21020 89
all 21021
imp 21022 89
imp 4367 119
imp 21023 21024
all 21025
all 21026
spec 1424 598 4904
spec 21027 142 21028
spec 21012 341 21029
spec 20998 17 21030
imp 597 2335
all 21032
all 21033
= 20972 4977
imp 21035 89
all 21036
imp 21037 89
+ 4982 20970
= 17 21039
imp 21040 89
all 21041
imp 21042 89
imp 21043 89
imp 21038 21044
imp 21045 89
imp 21046 89
imp 21034 21047
imp 21048 89
imp 21049 89
imp 269 21050
imp 21051 89
imp 21052 89
all 21053
imp 21054 89
imp 21055 89
all 21056
imp 21057 89
+ 1735 605
= 184 21059
imp 21060 89
all 21061
imp 21062 89
imp 21063 2335
all 21064
all 21065
s 18037
+ 21067 1
+ 809 450
s 21069
* 21070 5
s 21071
= 21068 21072
imp 21073 89
all 21074
imp 21075 89
* 1 21072
+ 21077 18037
= 17 21078
imp 21079 89
all 21080
imp 21081 89
imp 21082 89
imp 21076 21083
imp 21084 89
imp 21085 89
imp 21066 21086
imp 21087 89
imp 21088 89
imp 269 21089
imp 21090 89
imp 21091 89
all 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
imp 2550 21097
imp 8967 3690
all 21099
all 21100
s 17106
+ 21102 1
= 21103 8974
imp 21104 89
all 21105
imp 21106 89
+ 8979 17106
= 17 21108
imp 21109 89
all 21110
imp 21111 89
imp 21112 89
imp 21107 21113
imp 21114 89
imp 21115 89
imp 21101 21116
imp 21117 89
imp 21118 89
imp 269 21119
imp 21120 89
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
all 21125
imp 21126 89
imp 8350 21127
all 21128
= 7551 2695
imp 21130 89
all 21131
imp 21132 89
+ 2700 598
= 17 21134
imp 21135 89
all 21136
imp 21137 89
imp 21138 89
imp 21133 21139
imp 21140 89
imp 21141 89
imp 2732 21142
imp 21143 89
imp 21144 89
imp 269 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
all 21151
imp 21152 89
imp 15163 3925
all 21154
all 21155
imp 21156 15184
imp 21157 89
imp 21158 89
imp 269 21159
imp 21160 89
imp 21161 89
all 21162
imp 21163 89
imp 21164 89
all 21165
imp 21166 89
imp 8445 21167
all 21168
all 21169
imp 11356 21170
spec 9022 450 9023
spec 21171 127 21172
mp 21153 21173 4904
spec 21129 5 21174
spec 21098 1 21175
mp 20320 21176 4904
subst 21058 561 142 4904 21177
mp 20969 21031 21178
mp 20945 21179 4904
= 341 341
= 1087 1998
imp 21182 89
spec 21183 1 4904
mp 21181 21184 16139
intro 21185
subst 1570 341 17 21180 21186
mp 2024 4904 21187
intro 21188
gen 21189
mp 20322 20921 21190
intro 21191
dne 21192
mp 345 4904 21193
intro 21194
gen 21195
mp 146 4904 21196
intro 21197
dne 21198
intro 21199
intro 21200
intro 21201
gen 21202
gen 21203
gen 21204
gen 21205
gen 21206
mp 1518 20920 21207
intro 21208
+ 776 859
= 184 21210
imp 21211 89
all 21212
imp 21213 89
imp 21214 1044
all 21215
all 21216
+ 598 647
s 21218
* 21219 5
s 21220
= 1450 21221
imp 21222 89
all 21223
imp 21224 89
* 1 21221
+ 21226 1448
= 17 21227
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
imp 21225 21232
imp 21233 89
imp 21234 89
imp 21217 21235
imp 21236 89
imp 21237 89
imp 269 21238
imp 21239 89
imp 21240 89
all 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
imp 9305 21246
all 21247
imp 1481 21248
all 21249
imp 11289 1345
imp 21251 89
imp 21252 89
imp 269 21253
imp 21254 89
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
all 21259
imp 21260 89
= 184 5052
imp 21262 89
all 21263
imp 21264 89
imp 21265 1147
all 21266
all 21267
* 10804 5
s 21269
= 8898 21270
imp 21271 89
all 21272
imp 21273 89
* 1 21270
+ 21275 2092
= 17 21276
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
imp 21274 21281
imp 21282 89
imp 21283 89
imp 21268 21284
imp 21285 89
imp 21286 89
imp 269 21287
imp 21288 89
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
all 21293
imp 21294 89
imp 21261 21295
all 21296
ind 1481
+ 776 0
= 184 21299
imp 21300 89
all 21301
imp 21302 89
imp 21303 1044
all 21304
all 21305
* 5051 5
s 21307
= 751 21308
imp 21309 89
all 21310
imp 21311 89
* 1 21308
+ 21313 127
= 17 21314
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
imp 21312 21319
imp 21320 89
imp 21321 89
imp 21306 21322
imp 21323 89
imp 21324 89
imp 269 21325
imp 21326 89
imp 21327 89
all 21328
imp 21329 89
imp 21330 89
all 21331
imp 21332 89
= 1 69
imp 11131 1116
spec 1358 127 4904
spec 21335 1 21336
mp 21261 21337 4904
subst 6229 1 51 21338 6467
spec 53 5 4904
subst 16345 51 1 21339 21340
refl 59
law 21342
subst 21334 59 5 21341 21343
imp 597 1044
all 21345
all 21346
= 3330 4977
imp 21348 89
all 21349
imp 21350 89
+ 4982 450
= 17 21352
imp 21353 89
all 21354
imp 21355 89
imp 21356 89
imp 21351 21357
imp 21358 89
imp 21359 89
imp 21347 21360
imp 21361 89
imp 21362 89
imp 269 21363
imp 21364 89
imp 21365 89
all 21366
imp 21367 89
imp 21368 89
all 21369
imp 21370 89
= 1 7325
refl 7323
law 21373
subst 21372 7323 17 7329 21374
subst 21371 17 7323 21375 4904
subst 21333 5 59 21344 21376
intro 21377
gen 21378
mp 21297 21298 21379
imp 9252 1549
all 21381
all 21382
imp 21383 9272
imp 21384 89
imp 21385 89
imp 269 21386
imp 21387 89
imp 21388 89
all 21389
imp 21390 89
imp 21391 89
all 21392
imp 21393 89
= 5 8272
imp 21395 89
imp 9501 21396
imp 21397 89
imp 21398 89
all 21399
imp 21400 89
imp 21394 21401
imp 863 1751
all 21403
all 21404
imp 21405 1372
imp 21406 89
imp 21407 89
imp 269 21408
imp 21409 89
imp 21410 89
all 21411
imp 21412 89
imp 21413 89
all 21414
imp 21415 89
= 5 7156
imp 21417 89
imp 2550 21418
imp 21419 89
imp 21420 89
all 21421
imp 21422 89
imp 21416 21423
all 21424
spec 1394 142 4904
spec 21425 5 21426
spec 21402 1 21427
mp 9305 21428 4904
+ 809 1579
= 184 21430
imp 21431 89
all 21432
imp 21433 89
imp 21434 1549
all 21435
all 21436
* 598 142
s 21438
+ 21439 1
+ 605 649
s 21441
* 21442 5
s 21443
= 21440 21444
imp 21445 89
all 21446
imp 21447 89
* 1 21444
+ 21449 21438
= 17 21450
imp 21451 89
all 21452
imp 21453 89
imp 21454 89
imp 21448 21455
imp 21456 89
imp 21457 89
imp 21437 21458
imp 21459 89
imp 21460 89
imp 269 21461
imp 21462 89
imp 21463 89
all 21464
imp 21465 89
imp 21466 89
all 21467
imp 21468 89
+ 1533 2693
= 184 21470
imp 21471 89
all 21472
imp 21473 89
imp 21474 1751
all 21475
all 21476
s 21210
* 21478 5
s 21479
= 751 21480
imp 21481 89
all 21482
imp 21483 89
* 1 21480
+ 21485 127
= 17 21486
imp 21487 89
all 21488
imp 21489 89
imp 21490 89
imp 21484 21491
imp 21492 89
imp 21493 89
imp 21477 21494
imp 21495 89
imp 21496 89
imp 269 21497
imp 21498 89
imp 21499 89
all 21500
imp 21501 89
imp 21502 89
all 21503
imp 21504 89
* 341 450
* 1998 598
= 21507 1
* 127 9306
* 142 1314
= 21510 1087
subst 1118 5 9306 4904 6225
refl 21509
law 21513
subst 21511 9306 5 21512 21514
* 1 986
= 1 21510
= 21510 1
* 1384 450
spec 15293 450 15294
= 21507 8272
refl 21506
law 21522
subst 21521 341 1384 15299 21523
= 1 21507
spec 15306 450 15312
subst 21525 21506 21509 21526 21523
subst 21518 21506 21519 21524 21527
subst 21518 21519 21516 21520 21528
subst 21517 21509 21516 21529 21514
subst 21508 21519 21516 21520 21524
subst 21508 21516 21509 21530 21531
subst 21508 21509 163 21515 21532
imp 597 1751
all 21534
all 21535
* 20970 809
s 21537
+ 21538 1
= 21539 4977
imp 21540 89
all 21541
imp 21542 89
+ 4982 21537
= 17 21544
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
imp 21543 21549
imp 21550 89
imp 21551 89
imp 21536 21552
imp 21553 89
imp 21554 89
imp 269 21555
imp 21556 89
imp 21557 89
all 21558
imp 21559 89
imp 21560 89
all 21561
imp 21562 89
s 148
+ 142 183
s 12030
= 21566 1
+ 51 12029
+ 450 386
= 1 21569
= 21569 1
+ 142 7173
+ 450 6521
= 21573 1
+ 51 148
+ 51 12030
= 21576 246
refl 21575
law 21578
subst 21577 148 12029 12032 21579
spec 6533 17 6539
subst 21574 21575 21568 21580 21581
= 21569 1627
refl 21565
law 21584
subst 21583 183 7173 7339 21585
subst 21571 21572 21568 21582 21586
subst 21570 21565 21568 21587 21585
+ 12029 51
+ 127 450
+ 21590 51
= 21591 1
+ 17 6480
spec 7355 142 7361
+ 17 6469
+ 127 6493
= 21596 128
refl 21595
law 21598
subst 21597 6469 6480 6499 21599
+ 21590 1
+ 127 1627
= 21601 21602
spec 7410 142 7411
spec 21603 51 21604
subst 21592 21595 21593 21600 21605
subst 21592 21593 21568 21594 21606
s 12029
= 1 21591
+ 12029 0
s 21610
+ 21590 0
s 21612
= 21613 208
add0 12029
law 21615
refl 21611
law 21617
subst 21614 21610 12029 21616 21618
addS 12029 0
law 21620
subst 21592 21611 21608 21619 21621
refl 21589
law 21623
subst 21609 21589 21608 21622 21624
= 21566 208
refl 21564
law 21627
subst 21626 148 12029 12032 21628
subst 21567 21608 21589 21625 21629
subst 21567 21589 21568 21607 21630
subst 21567 21568 21565 21588 21631
imp 3268 1549
all 21633
all 21634
= 15121 3275
imp 21636 89
all 21637
imp 21638 89
+ 3280 15119
= 17 21640
imp 21641 89
all 21642
imp 21643 89
imp 21644 89
imp 21639 21645
imp 21646 89
imp 21647 89
imp 21635 21648
imp 21649 89
imp 21650 89
imp 269 21651
imp 21652 89
imp 21653 89
all 21654
imp 21655 89
imp 21656 89
all 21657
imp 21658 89
imp 8711 1751
all 21660
all 21661
imp 21662 8731
imp 21663 89
imp 21664 89
imp 269 21665
imp 21666 89
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
s 8707
= 184 21674
imp 21675 89
all 21676
imp 21677 89
imp 21678 1751
all 21679
all 21680
s 18529
+ 21682 1
s 8715
* 21684 5
s 21685
= 21683 21686
imp 21687 89
all 21688
imp 21689 89
* 1 21686
+ 21691 18529
= 17 21692
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
imp 21690 21697
imp 21698 89
imp 21699 89
imp 21681 21700
imp 21701 89
imp 21702 89
imp 269 21703
imp 21704 89
imp 21705 89
all 21706
imp 21707 89
imp 21708 89
all 21709
imp 21710 89
imp 21673 21711
imp 863 2335
all 21713
all 21714
= 20605 872
imp 21716 89
all 21717
imp 21718 89
+ 877 20603
= 17 21720
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
imp 21719 21725
imp 21726 89
imp 21727 89
imp 21715 21728
imp 21729 89
imp 21730 89
imp 269 21731
imp 21732 89
imp 21733 89
all 21734
imp 21735 89
imp 21736 89
all 21737
imp 21738 89
imp 20341 21739
all 21740
spec 1015 450 4904
spec 21741 148 21742
spec 21712 341 21743
= 21068 8717
imp 21745 89
all 21746
imp 21747 89
+ 8722 18037
= 17 21749
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
imp 21748 21754
imp 21755 89
imp 21756 89
imp 21662 21757
imp 21758 89
imp 21759 89
imp 269 21760
imp 21761 89
imp 21762 89
all 21763
imp 21764 89
imp 21765 89
all 21766
imp 21767 89
imp 9501 21768
spec 21769 1 4904
mp 1563 21770 4904
mp 21659 21744 21771
subst 21563 21564 21565 21632 21772
subst 21505 21506 163 21533 21773
intro 21774
mp 9307 4904 4904
intro 21776
intro 21777
mp 9309 4904 21778
intro 21779
dne 21780
mp 9307 21775 21781
intro 21782
mp 1563 4904 4904
intro 21784
intro 21785
mp 9309 4904 21786
intro 21787
dne 21788
mp 1563 21783 21789
intro 21790
mp 9310 21791 4904
mp 21469 4904 21792
intro 21793
gen 21794
mp 9312 21429 21795
intro 21796
dne 21797
intro 21798
gen 21799
intro 21800
gen 21801
mp 21250 21380 21802
intro 21803
gen 21804
gen 21805
gen 21806
mp 1486 21209 21807
intro 21808
imp 9255 12697
imp 21810 89
imp 21811 89
imp 269 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
imp 21817 89
all 21818
imp 21819 89
imp 9283 119
imp 21820 21821
all 21822
all 21823
imp 1423 21824
all 21825
imp 9227 12738
imp 21827 89
imp 21828 89
imp 269 21829
imp 21830 89
imp 21831 89
all 21832
imp 21833 89
imp 21834 89
all 21835
imp 21836 89
imp 9238 119
imp 21837 21838
all 21839
all 21840
ind 1423
imp 21261 1116
spec 1358 17 4904
spec 21843 1 21844
mp 9238 21845 4904
subst 6229 1 51 21846 6467
spec 21843 5 21844
mp 21837 21848 4904
subst 2107 51 1 21847 21849
intro 21850
intro 21851
gen 21852
gen 21853
mp 21841 21842 21854
= 17 3261
imp 21856 89
imp 1260 21857
imp 21858 89
imp 21859 89
all 21860
imp 12775 1044
all 21862
all 21863
imp 21864 12794
imp 21865 89
imp 21866 89
imp 269 21867
imp 21868 89
imp 21869 89
all 21870
imp 21871 89
imp 21872 89
all 21873
imp 21874 89
imp 1606 9308
imp 21876 89
imp 21877 89
all 21878
imp 21879 89
imp 21875 21880
imp 863 1549
all 21882
all 21883
imp 21884 1372
imp 21885 89
imp 21886 89
imp 269 21887
imp 21888 89
imp 21889 89
all 21890
imp 21891 89
imp 21892 89
all 21893
imp 21894 89
imp 1810 21396
imp 21896 89
imp 21897 89
all 21898
imp 21899 89
imp 21895 21900
all 21901
spec 1394 127 4904
spec 21902 17 21903
spec 21881 5 21904
mp 21820 21905 4904
= 17 9306
imp 21907 89
imp 1606 21908
imp 21909 89
imp 21910 89
all 21911
imp 21864 12835
imp 21913 89
imp 21914 89
imp 269 21915
imp 21916 89
imp 21917 89
all 21918
imp 21919 89
imp 21920 89
all 21921
imp 21922 89
imp 12850 1549
all 21924
all 21925
imp 21926 12870
imp 21927 89
imp 21928 89
imp 269 21929
imp 21930 89
imp 21931 89
all 21932
imp 21933 89
imp 21934 89
all 21935
imp 21936 89
imp 2743 21396
imp 21938 89
imp 21939 89
all 21940
imp 21941 89
imp 21937 21942
spec 21425 127 21426
spec 21943 5 21944
mp 21923 21945 4904
= 7165 1
mp 21907 4904 4904
intro 21948
intro 21949
mp 21909 4904 21950
intro 21951
dne 21952
subst 1238 17 9306 21953 12903
= 7165 8272
imp 1578 12918
imp 21956 89
imp 21957 89
imp 269 21958
imp 21959 89
imp 21960 89
all 21961
imp 21962 89
imp 21963 89
all 21964
imp 21965 89
imp 2732 12942
imp 21967 89
imp 21968 89
imp 269 21969
imp 21970 89
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
all 21975
imp 21976 89
imp 2743 2107
imp 21977 21978
imp 11345 12413
imp 21980 89
imp 21981 89
imp 269 21982
imp 21983 89
imp 21984 89
all 21985
imp 21986 89
imp 21987 89
all 21988
imp 21989 89
imp 11356 119
imp 21990 21991
all 21992
spec 21993 5 4904
spec 21979 1 21994
= 127 905
imp 21996 89
imp 21966 21997
mp 21966 4904 4904
intro 21999
intro 22000
mp 21998 4904 22001
intro 22002
dne 22003
mp 21966 21995 22004
mp 1606 4904 4904
intro 22006
intro 22007
mp 21909 4904 22008
intro 22009
dne 22010
mp 1606 22005 22011
subst 21955 5 1 22012 8858
subst 21947 9306 17 21954 22013
mp 21996 4904 4904
intro 22015
intro 22016
mp 21998 4904 22017
intro 22018
dne 22019
subst 9838 905 17 22014 22020
mp 9837 4904 22021
intro 22022
gen 22023
mp 21912 21946 22024
intro 22025
dne 22026
mp 37 4904 22027
intro 22028
gen 22029
mp 21861 21906 22030
intro 22031
dne 22032
intro 22033
intro 22034
gen 22035
gen 22036
intro 22037
gen 22038
mp 21826 21855 22039
gen 22040
mp 1425 21809 22041
intro 22042
imp 21861 89
= 127 9306
imp 22045 89
imp 1606 22046
imp 22047 89
imp 22048 89
all 22049
imp 22050 89
= 142 8272
imp 22052 89
imp 2743 22053
imp 22054 89
imp 22055 89
all 22056
imp 22057 89
spec 22056 1 4904
= 598 1036
imp 22060 89
all 22061
imp 22062 89
imp 22063 89
imp 1035 22064
imp 22065 89
imp 13144 22066
imp 1207 22067
all 22068
all 22069
imp 22070 13168
imp 22071 89
imp 22072 89
imp 13137 22073
imp 22074 89
imp 22075 89
all 22076
imp 22077 89
spec 1604 17 4904
= 1134 13193
imp 22080 89
all 22081
imp 22082 89
+ 13198 1132
= 450 22084
imp 22085 89
all 22086
imp 22087 89
imp 22088 89
imp 22083 22089
imp 22090 89
imp 833 22091
imp 1028 22092
all 22093
all 22094
imp 22095 13107
imp 22096 89
imp 22097 89
imp 13191 22098
imp 22099 89
spec 22076 5 4904
= 1031 13238
imp 22102 89
all 22103
imp 22104 89
+ 13243 1029
= 598 22106
imp 22107 89
all 22108
imp 22109 89
imp 22110 89
imp 22105 22111
imp 22112 89
imp 13234 22113
imp 13221 22114
= 1536 13255
imp 22116 89
all 22117
imp 22118 89
+ 13260 1534
= 605 22120
imp 22121 89
all 22122
imp 22123 89
imp 22124 89
imp 22119 22125
imp 22126 89
imp 614 22127
imp 12850 22128
all 22129
spec 22130 5 4904
spec 22115 1 22131
mp 9252 22132 13292
mp 833 22133 4904
intro 22134
intro 22135
gen 22136
gen 22137
mp 22095 4904 22138
mp 13106 22139 4904
intro 22140
mp 22097 13217 22141
intro 22142
mp 22100 22101 22143
intro 22144
mp 22078 22079 22145
intro 22146
mp 1606 4904 22147
= 1316 13311
imp 22149 89
all 22150
imp 22151 89
+ 13316 1314
= 127 22153
imp 22154 89
all 22155
imp 22156 89
imp 22157 89
imp 22152 22158
imp 22159 89
spec 13365 9306 13434
mp 13336 22161 4904
= 955 13338
imp 22163 89
all 22164
imp 22165 89
+ 13343 953
= 142 22167
imp 22168 89
all 22169
imp 22170 89
imp 22171 89
imp 22166 22172
imp 22173 89
imp 13451 22174
imp 9998 22175
imp 9252 22092
all 22177
spec 22178 142 4904
spec 22176 1 22179
mp 9994 22180 10019
mp 13106 22181 4904
mp 22160 22162 22182
mp 22045 22148 22183
intro 22184
mp 22048 22059 22185
intro 22186
mp 22058 4904 22187
intro 22188
gen 22189
mp 13108 13122 22190
intro 22191
dne 22192
intro 22193
mp 1373 4904 13487
intro 22195
dne 22196
mp 1371 22194 22197
intro 22198
mp 985 4904 4904
intro 22200
intro 22201
mp 1373 4904 22202
intro 22203
dne 22204
mp 985 22199 22205
intro 22206
mp 1374 4904 4904
intro 22208
intro 22209
mp 1376 4904 22210
intro 22211
dne 22212
mp 1374 22207 22213
intro 22214
mp 1376 4904 13511
intro 22216
dne 22217
mp 269 22215 22218
intro 22219
mp 1377 22220 4904
mp 22051 4904 22221
intro 22222
gen 22223
mp 1379 4904 22224
intro 22225
dne 22226
mp 22044 4904 22227
intro 22228
gen 22229
mp 1382 4904 22230
intro 22231
dne 22232
intro 22233
gen 22234
gen 22235
gen 22236
mp 1395 22043 22237
intro 22238
mp 1346 4904 13623
intro 22240
dne 22241
mp 1344 13620 22242
intro 22243
mp 1332 4904 4904
intro 22245
intro 22246
mp 1346 4904 22247
intro 22248
dne 22249
mp 1332 22244 22250
intro 22251
mp 1347 4904 4904
intro 22253
intro 22254
mp 1349 4904 22255
intro 22256
dne 22257
mp 1347 22252 22258
intro 22259
mp 1349 4904 13511
intro 22261
dne 22262
mp 269 22260 22263
intro 22264
mp 1350 22265 4904
mp 13536 4904 22266
intro 22267
gen 22268
mp 1352 4904 22269
intro 22270
dne 22271
mp 13535 4904 22272
intro 22273
gen 22274
mp 1355 4904 22275
intro 22276
dne 22277
intro 22278
gen 22279
gen 22280
mp 1359 22239 22281
intro 22282
= 15305 17
spec 18882 59 4904
* 450 69
= 22286 1
* 16076 5
= 22288 1
= 22288 64
refl 15304
law 22291
subst 22290 1998 127 4904 22292
subst 22289 341 17 4904 22293
= 1 22288
* 450 70
= 16077 22296
* 16085 1
* 598 59
= 22298 22299
all 22300
spec 86 142 4904
spec 22301 5 22302
spec 22297 1 22303
subst 22295 15304 15305 22304 22292
subst 22287 15304 17 22294 22305
mp 22284 22285 22306
intro 22307
mp 18884 4904 22308
intro 22309
gen 22310
mp 344 4904 22311
intro 22312
dne 22313
mp 18858 4904 22314
intro 22315
gen 22316
mp 344 4904 22317
intro 22318
dne 22319
intro 22320
intro 22321
gen 22322
gen 22323
gen 22324
mp 1313 22283 22325
intro 22326
imp 1383 89
all 22328
imp 22329 89
imp 1302 22330
all 22331
imp 1356 89
all 22333
imp 22334 89
ind 1302
spec 22333 51 4904
mp 934 22337 7954
intro 22338
mp 22335 22336 22339
imp 9283 89
all 22341
imp 22342 89
spec 22341 1648 4904
s 7708
+ 22345 1
= 22346 9258
imp 22347 89
all 22348
imp 22349 89
+ 9263 7708
= 17 22351
imp 22352 89
all 22353
imp 22354 89
imp 22355 89
imp 22350 22356
imp 22357 89
imp 22358 89
imp 9255 22359
imp 22360 89
imp 22361 89
imp 269 22362
imp 22363 89
imp 22364 89
all 22365
imp 22366 89
imp 22367 89
all 22368
imp 22369 89
imp 1161 22370
s 7179
+ 22372 1
= 22373 872
imp 22374 89
all 22375
imp 22376 89
+ 877 7179
= 17 22378
imp 22379 89
all 22380
imp 22381 89
imp 22382 89
imp 22377 22383
imp 22384 89
imp 22385 89
imp 9294 22386
imp 22387 89
imp 22388 89
imp 269 22389
imp 22390 89
imp 22391 89
all 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
imp 1439 22397
all 22398
spec 1015 17 4904
spec 22399 5 22400
spec 22371 1 22401
mp 982 22402 4904
mp 1012 22344 22403
intro 22404
mp 22343 4904 22405
intro 22406
gen 22407
mp 1301 4904 22408
intro 22409
dne 22410
intro 22411
gen 22412
mp 22332 22340 22413
gen 22414
mp 1304 22327 22415
intro 22416
imp 2655 89
all 22418
spec 903 5 4904
imp 3047 89
all 22421
imp 22422 89
imp 1244 1106
imp 22424 2967
imp 22425 89
imp 22426 89
all 22427
spec 1202 1 4904
spec 1201 5 22429
imp 2720 9523
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
spec 22436 1 4904
imp 1210 1499
imp 22440 89
imp 22441 89
imp 269 22442
imp 22443 89
imp 22444 89
all 22445
imp 22446 89
imp 22447 89
all 22448
imp 22449 89
imp 22450 22427
imp 22451 89
spec 3045 5 4904
mp 22450 4904 4904
mp 22426 22454 4904
intro 22455
mp 22452 22453 22456
intro 22457
mp 3047 22439 22458
intro 22459
mp 22438 4904 22460
intro 22461
gen 22462
mp 22428 22430 22463
intro 22464
dne 22465
mp 22423 4904 22466
intro 22467
gen 22468
mp 22419 22420 22469
intro 22470
dne 22471
gen 22472
gen 22473
mp 1299 22417 22474
intro 22475
imp 1117 6229
imp 371 22477
all 22478
imp 22479 89
imp 5225 22480
imp 22481 89
imp 22482 89
= 25 51
imp 22484 89
all 22485
imp 22486 89
imp 22487 1697
imp 9238 1076
imp 22489 89
imp 22490 89
all 22491
imp 22492 89
imp 1086 3054
imp 1115 22494
imp 22495 89
imp 22493 22496
imp 22497 89
imp 22498 89
imp 11117 22499
imp 22500 89
imp 22501 89
imp 22488 22502
imp 22503 89
imp 22504 89
all 22505
imp 22506 89
imp 22482 22507
imp 22483 1697
imp 22509 89
imp 22508 22510
imp 22511 89
spec 1199 0 4904
mp 22482 4904 4904
intro 22514
dne 22515
intro 22516
mp 22508 4904 22517
mp 22509 22518 11284
intro 22519
mp 22512 22513 22520
intro 22521
mp 1201 4904 22522
intro 22523
imp 1192 89
all 22525
spec 1110 1 4904
spec 1109 5 22527
imp 2969 89
all 22529
imp 22530 89
spec 22529 1 4904
mp 1193 4904 11315
mp 1124 4904 4904
intro 22534
dne 22535
intro 22536
mp 1195 22533 22537
intro 22538
mp 1198 22532 22539
intro 22540
mp 22531 4904 22541
intro 22542
gen 22543
mp 22526 22528 22544
intro 22545
dne 22546
mp 1201 4904 22547
intro 22548
mp 22483 22524 22549
intro 22550
dne 22551
gen 22552
gen 22553
mp 1203 22476 22554
intro 22555
imp 11088 89
all 22557
imp 22558 89
spec 1110 5 4904
spec 22559 1 22560
imp 2920 89
all 22562
imp 22563 89
imp 1845 89
all 22565
imp 22566 89
spec 22565 5 4904
spec 2902 1 4904
mp 1103 22569 4904
intro 22570
mp 2904 22568 22571
intro 22572
mp 22567 4904 22573
intro 22574
gen 22575
mp 1105 4904 22576
intro 22577
dne 22578
mp 22564 4904 22579
intro 22580
gen 22581
mp 1108 22561 22582
intro 22583
dne 22584
gen 22585
gen 22586
mp 1111 22556 22587
intro 22588
imp 465 22559
all 22590
all 22591
= 7 6
imp 22593 89
all 22594
imp 22595 89
imp 19375 22559
imp 1810 1076
imp 22598 89
imp 22599 89
all 22600
imp 22601 89
imp 1086 1822
imp 1776 22603
imp 22604 89
imp 22602 22605
imp 22606 89
imp 22607 89
imp 1024 22608
imp 22609 89
imp 22610 89
imp 1795 22611
imp 22612 89
imp 22613 89
all 22614
imp 22615 89
imp 22616 89
all 22617
imp 22618 89
imp 465 22619
all 22620
spec 22621 208 4904
spec 22597 1 22622
spec 107 208 4904
mp 22596 22623 22624
gen 22625
intro 22626
all 22597
imp 22591 22628
all 22629
= 7 0
imp 22631 89
all 22632
imp 22633 89
imp 22634 1109
all 22635
ind 22591
imp 112 201
imp 273 22638
spec 10913 0 10914
spec 22639 1 22640
mp 22634 22641 4904
mp 112 22642 11014
mp 195 10900 22643
intro 22644
dne 22645
intro 22646
gen 22647
mp 22636 22637 22648
imp 1128 89
imp 1021 1697
imp 11131 1262
imp 22652 89
imp 22653 89
all 22654
imp 22655 89
imp 22656 1271
imp 22657 89
imp 22658 89
imp 22651 22659
imp 22660 89
imp 22661 89
imp 11116 22662
imp 22663 89
imp 22664 89
all 22665
imp 22666 89
spec 22557 0 4904
imp 1128 1697
= 64 5
imp 22670 89
imp 21261 22671
imp 22672 89
imp 22673 89
all 22674
imp 22675 89
imp 207 1178
imp 1172 22677
imp 22678 89
imp 22676 22679
imp 22680 89
imp 22681 89
imp 17535 22682
imp 22683 89
imp 22684 89
imp 22669 22685
imp 22686 89
spec 22665 1 4904
mp 22669 4904 11284
imp 9227 312
imp 22690 89
imp 22691 89
imp 269 22692
imp 22693 89
imp 22694 89
all 22695
imp 22696 89
imp 22697 89
all 22698
imp 22699 89
imp 56 89
imp 22700 22701
imp 22702 89
spec 22674 51 4904
spec 934 17 4904
mp 22700 4904 22705
mp 56 22706 7922
intro 22707
mp 22703 22704 22708
intro 22709
mp 22676 4904 22710
mp 22678 22711 11316
intro 22712
mp 22681 17550 22713
intro 22714
mp 22684 22689 22715
intro 22716
mp 22687 22688 22717
intro 22718
mp 22667 22668 22719
intro 22720
mp 22559 4904 22721
intro 22722
imp 1810 1163
imp 22724 89
imp 22725 89
all 22726
imp 22727 89
imp 1173 1822
imp 1776 22729
imp 22730 89
imp 22728 22731
imp 22732 89
imp 22733 89
imp 1131 22734
imp 22735 89
imp 22736 89
imp 1795 22737
imp 22738 89
imp 22739 89
all 22740
imp 22741 89
imp 22742 89
all 22743
imp 22744 89
imp 11396 89
all 22746
imp 22747 89
imp 509 22748
spec 22749 1 4904
+ 256 1
= 22751 17
imp 22752 89
all 22753
imp 22754 89
= 7 256
imp 22756 89
all 22757
imp 22758 89
= 184 13178
imp 22760 89
all 22761
imp 22762 89
+ 13178 1
= 22764 5
imp 22765 89
all 22766
imp 22767 89
imp 22768 201
imp 22763 22769
s 55
spec 10913 22771 10914
spec 22770 5 22772
= 208 22771
= 6 1
imp 22775 201
spec 125 208 4904
spec 22776 22771 22777
= 1 256
= 256 1
spec 15 1 4904
spec 14 51 22781
+ 5 51
= 1 22783
= 22783 1
s 9667
s 17972
= 22787 208
add0 1
law 22789
refl 22786
law 22791
subst 22788 9667 1 22790 22792
addS 1 0
law 22794
subst 22785 22786 208 22793 22795
refl 3469
law 22797
subst 22784 3469 208 22796 22798
= 256 208
refl 22771
law 22801
subst 22800 55 1 7922 22802
subst 22780 208 3469 22799 22803
subst 22780 3469 246 22782 22804
subst 22779 22771 246 22805 22802
subst 22775 3469 246 22782 22799
subst 22775 246 22771 22806 22807
mp 22774 22778 22808
mp 22759 22773 22809
= 2102 17
imp 22811 89
all 22812
imp 22813 89
= 22751 1998
imp 22815 89
all 22816
imp 22817 89
= 22764 16076
imp 22819 89
all 22820
imp 22821 89
= 16843 5
imp 22823 89
all 22824
imp 22825 89
imp 22826 22768
imp 22822 22827
+ 13565 1
= 22829 17
imp 22830 89
all 22831
imp 22832 89
= 22829 5
imp 22834 89
all 22835
imp 22836 89
imp 123 22837
imp 22833 22838
all 22839
spec 140 22771 4904
spec 22840 341 22841
spec 22828 5 22842
= 22764 1966
imp 22844 89
all 22845
imp 22846 89
imp 123 22847
imp 332 22848
imp 1532 22849
= 22764 16085
imp 22851 89
all 22852
imp 22853 89
imp 123 22854
imp 332 22855
imp 1776 22856
all 22857
= 22764 163
imp 22859 89
all 22860
imp 22861 89
imp 123 22862
imp 332 22863
imp 1172 22864
all 22865
all 22866
spec 951 51 4904
spec 22867 127 22868
spec 22858 1 22869
spec 22850 1 22870
imp 1020 89
imp 10999 89
imp 22873 2101
spec 645 127 4904
spec 22874 51 22875
mp 22872 22876 4904
mp 1085 22871 22877
= 1087 0
mul0 127
law 22880
subst 22879 0 1 10958 22881
subst 2107 341 0 22882 16140
mp 1021 4904 22883
intro 22884
mp 206 22885 11016
intro 22886
mp 6436 11015 22887
mp 250 22878 22888
spec 107 1 4904
mp 107 22889 22890
mp 22818 22843 22891
imp 18812 22826
spec 125 341 4904
spec 22893 5 22894
mp 1174 22895 4904
mp 22814 22892 22896
mp 22755 22810 22897
mp 465 22750 22898
imp 2566 89
all 22900
imp 22901 89
imp 13757 89
all 22903
imp 22904 89
imp 13821 89
all 22906
imp 22907 89
= 386 0
imp 3672 22909
imp 2310 22909
imp 12850 3690
all 22912
all 22913
imp 22914 12870
imp 22915 89
imp 22916 89
imp 269 22917
imp 22918 89
imp 22919 89
all 22920
imp 22921 89
imp 22922 89
all 22923
imp 22924 89
imp 22925 2516
imp 22926 89
imp 22927 89
all 22928
imp 22929 89
imp 22930 13746
imp 22931 89
imp 22932 89
imp 22911 22933
imp 22934 89
imp 22935 89
imp 22910 22936
imp 22937 89
imp 22938 89
all 22939
imp 22940 89
spec 22906 183 4904
= 183 0
imp 2316 22943
imp 1733 22943
imp 12775 2335
all 22946
all 22947
imp 22948 12794
imp 22949 89
imp 22950 89
imp 269 22951
imp 22952 89
imp 22953 89
all 22954
imp 22955 89
imp 22956 89
all 22957
imp 22958 89
imp 22959 11800
imp 22960 89
imp 22961 89
all 22962
imp 22963 89
imp 1777 2362
imp 2298 22965
imp 22966 89
imp 22964 22967
imp 22968 89
imp 22969 89
imp 22945 22970
imp 22971 89
imp 22972 89
imp 22944 22973
imp 22974 89
spec 22939 5 4904
mp 2316 4904 4904
intro 22977
dne 22978
intro 22979
mp 22944 4904 22980
mp 1733 4904 4904
intro 22982
dne 22983
intro 22984
mp 22945 4904 22985
imp 9252 1751
all 22987
all 22988
= 21683 9258
imp 22990 89
all 22991
imp 22992 89
+ 9263 18529
= 17 22994
imp 22995 89
all 22996
imp 22997 89
imp 22998 89
imp 22993 22999
imp 23000 89
imp 23001 89
imp 22989 23002
imp 23003 89
imp 23004 89
imp 269 23005
imp 23006 89
imp 23007 89
all 23008
imp 23009 89
imp 23010 89
all 23011
imp 23012 89
* 8272 5
= 23014 142
imp 23015 89
imp 23013 23016
imp 23017 89
spec 22962 8272 4904
= 20605 12780
imp 23020 89
all 23021
imp 23022 89
+ 12785 20603
= 17 23024
imp 23025 89
all 23026
imp 23027 89
imp 23028 89
imp 23023 23029
imp 23030 89
imp 23031 89
imp 22948 23032
imp 23033 89
imp 23034 89
imp 269 23035
imp 23036 89
imp 23037 89
all 23038
imp 23039 89
imp 23040 89
all 23041
imp 23042 89
imp 2389 23043
spec 20662 17 20663
spec 23044 1 23045
mp 1810 23046 4904
mp 23013 4904 23047
* 953 17
= 23049 1
* 598 64
* 605 9031
= 23052 1
= 23052 2357
refl 23051
law 23055
subst 23054 64 127 4904 23056
subst 23053 15119 142 4904 23057
* 1 1314
= 1 23052
* 1 16085
* 5 18199
= 23062 59
refl 23061
law 23064
subst 23063 16085 1314 18202 23065
spec 18071 5 18072
* 1778 5
* 5034 17
= 23069 1648
refl 23068
law 23071
subst 23070 1778 8272 18077 23072
= 1 23069
spec 18084 5 18090
subst 23074 23068 23051 23075 23072
subst 23053 23068 23014 23073 23076
subst 23053 23014 23061 23067 23077
subst 23053 23061 23059 23066 23078
subst 23060 23051 23059 23079 23056
subst 23050 23061 23059 23066 23067
subst 23050 23059 23051 23080 23081
subst 23050 23051 142 23058 23082
mp 23015 23048 23083
intro 23084
mp 23018 23019 23085
intro 23086
mp 22964 4904 23087
mp 2298 4904 4904
= 2357 0
refl 127
law 23091
subst 2839 127 0 4904 23092
mul0 598
law 23094
subst 23090 0 127 23093 23095
= 1 20970
refl 15119
law 23098
subst 23097 15119 142 4904 23099
subst 17276 15119 0 23096 23100
mp 1733 4904 23101
intro 23102
mp 1173 23089 23103
intro 23104
intro 23105
mp 22966 23088 23106
intro 23107
mp 22969 22986 23108
intro 23109
mp 22972 22981 23110
intro 23111
mp 22975 22976 23112
intro 23113
mp 22941 22942 23114
intro 23115
intro 23116
mp 1075 4904 4904
intro 23118
intro 23119
mp 22598 4904 23120
intro 23121
dne 23122
mp 1075 23117 23123
intro 23124
mp 1810 4904 4904
intro 23126
intro 23127
mp 22598 4904 23128
intro 23129
dne 23130
mp 1810 23125 23131
intro 23132
mp 22599 23133 4904
mp 22908 4904 23134
intro 23135
gen 23136
mp 22601 4904 23137
intro 23138
dne 23139
intro 23140
mp 22604 4904 4904
intro 23142
intro 23143
mp 22606 4904 23144
intro 23145
dne 23146
mp 22604 23141 23147
intro 23148
mp 22602 4904 4904
intro 23150
intro 23151
mp 22606 4904 23152
intro 23153
dne 23154
mp 22602 23149 23155
intro 23156
mp 22607 4904 4904
intro 23158
intro 23159
mp 22609 4904 23160
intro 23161
dne 23162
mp 22607 23157 23163
intro 23164
mp 22609 4904 19972
intro 23166
dne 23167
mp 1024 23165 23168
intro 23169
mp 22610 4904 4904
intro 23171
intro 23172
mp 22612 4904 23173
intro 23174
dne 23175
mp 22610 23170 23176
intro 23177
mp 1795 4904 4904
intro 23179
intro 23180
mp 22612 4904 23181
intro 23182
dne 23183
mp 1795 23178 23184
intro 23185
mp 22613 23186 4904
mp 22905 4904 23187
intro 23188
gen 23189
mp 22615 4904 23190
intro 23191
dne 23192
mp 22902 4904 23193
intro 23194
gen 23195
mp 22618 22899 23196
intro 23197
dne 23198
mp 22745 4904 23199
intro 23200
gen 23201
mp 1176 4904 23202
intro 23203
dne 23204
mp 22559 4904 23205
intro 23206
mp 1178 22723 23207
intro 23208
dne 23209
mp 22559 4904 23210
intro 23211
mp 206 4904 4904
intro 23213
dne 23214
intro 23215
intro 23216
mp 22678 22711 23217
intro 23218
mp 22681 17550 23219
intro 23220
mp 22684 22689 23221
intro 23222
mp 22687 22688 23223
intro 23224
mp 22667 22668 23225
intro 23226
mp 22559 4904 23227
intro 23228
mp 207 23212 23229
intro 23230
dne 23231
mp 22559 4904 23232
intro 23233
imp 721 5225
imp 1085 23235
spec 8780 17 8781
spec 23236 51 23237
mp 1172 23238 4904
mp 1128 23239 4904
mp 8770 8771 23240
intro 23241
dne 23242
intro 23243
intro 23244
mp 22678 22711 23245
intro 23246
mp 22681 17550 23247
intro 23248
mp 22684 22689 23249
intro 23250
mp 22687 22688 23251
intro 23252
mp 22667 22668 23253
intro 23254
mp 22559 4904 23255
intro 23256
mp 22650 23234 23257
intro 23258
dne 23259
intro 23260
imp 2060 22748
spec 23262 1 4904
imp 136 201
imp 826 23264
spec 10913 5 10914
spec 23265 17 23266
mp 465 23267 4904
= 751 6
imp 23269 89
all 23270
imp 23271 89
imp 23272 136
spec 355 5 4904
spec 23273 17 23274
mp 672 23275 4904
mp 461 23268 23276
mp 509 23263 23277
intro 23278
gen 23279
mp 22621 23261 23280
intro 23281
gen 23282
intro 23283
gen 23284
mp 22630 22649 23285
mp 22592 22627 23286
gen 23287
mp 1111 22589 23288
intro 23289
s 3357
+ 23291 1
= 23292 9258
imp 23293 89
all 23294
imp 23295 89
+ 9263 3357
= 17 23297
imp 23298 89
all 23299
imp 23300 89
imp 23301 89
imp 23296 23302
imp 23303 89
imp 23304 89
imp 9255 23305
imp 23306 89
imp 23307 89
imp 269 23308
imp 23309 89
imp 23310 89
all 23311
imp 23312 89
imp 23313 89
all 23314
imp 23315 89
s 7964
+ 23317 1
= 23318 12780
imp 23319 89
all 23320
imp 23321 89
+ 12785 7964
= 17 23323
imp 23324 89
all 23325
imp 23326 89
imp 23327 89
imp 23322 23328
imp 23329 89
imp 23330 89
imp 21864 23331
imp 23332 89
imp 23333 89
imp 269 23334
imp 23335 89
imp 23336 89
all 23337
imp 23338 89
imp 23339 89
all 23340
imp 23341 89
= 7 467
imp 23343 89
all 23344
imp 23345 89
* 1 467
+ 23347 5
= 598 23348
imp 23349 89
all 23350
imp 23351 89
imp 23352 89
imp 23346 23353
imp 23354 89
imp 23355 288
imp 12775 23356
all 23357
all 23358
imp 23359 89
imp 23330 23360
imp 23361 89
imp 23362 89
all 23363
imp 23364 89
imp 23365 89
all 23366
imp 614 288
imp 12850 23368
all 23369
all 23370
imp 23371 89
imp 12869 23372
imp 23373 89
imp 23374 89
all 23375
imp 23376 89
imp 23377 89
all 23378
imp 23379 89
= 809 778
imp 23381 89
all 23382
imp 23383 89
imp 23384 89
imp 775 23385
imp 23386 89
imp 23387 288
imp 769 23388
all 23389
all 23390
imp 23391 89
imp 765 23392
imp 23393 89
imp 23394 89
all 23395
imp 23396 89
imp 23397 89
all 23398
imp 23399 89
all 23400
all 23401
spec 801 5 4904
spec 23402 1 23403
spec 799 386 23404
spec 23380 2215 23405
s 7989
+ 23407 1
= 23408 12856
imp 23409 89
all 23410
imp 23411 89
+ 12861 7989
= 17 23413
imp 23414 89
all 23415
imp 23416 89
imp 23417 89
imp 23412 23418
imp 23419 89
imp 23420 89
imp 21926 23421
imp 23422 89
imp 23423 89
imp 269 23424
imp 23425 89
imp 23426 89
all 23427
imp 23428 89
imp 23429 89
all 23430
imp 23431 89
imp 2779 1751
all 23433
all 23434
s 8123
+ 23436 1
= 23437 2785
imp 23438 89
all 23439
imp 23440 89
+ 2790 8123
= 17 23442
imp 23443 89
all 23444
imp 23445 89
imp 23446 89
imp 23441 23447
imp 23448 89
imp 23449 89
imp 23435 23450
imp 23451 89
imp 23452 89
imp 269 23453
imp 23454 89
imp 23455 89
all 23456
imp 23457 89
imp 23458 89
all 23459
imp 23460 89
= 127 262
imp 23462 89
all 23463
imp 23464 89
imp 23465 89
imp 260 23466
imp 23467 89
= 450 1541
imp 23469 89
all 23470
imp 23471 89
imp 23472 89
imp 1540 23473
imp 23474 89
imp 13115 23475
imp 12850 23476
all 23477
all 23478
= 127 23413
imp 23480 89
all 23481
imp 23482 89
imp 23483 89
imp 23412 23484
imp 23485 89
imp 23486 89
imp 23479 23487
imp 23488 89
imp 23489 89
imp 23468 23490
imp 23491 89
imp 23492 89
all 23493
imp 23494 89
spec 23459 5 4904
spec 23493 1 4904
= 254 13565
imp 23498 89
all 23499
imp 23500 89
+ 13570 51
= 142 23502
imp 23503 89
all 23504
imp 23505 89
imp 23506 89
imp 23501 23507
imp 23508 89
= 246 859
imp 23510 89
all 23511
imp 23512 89
* 51 142
s 23514
= 7 23515
imp 23516 89
all 23517
imp 23518 89
* 1 23515
+ 23520 5
= 450 23521
imp 23522 89
all 23523
imp 23524 89
imp 23525 89
imp 23519 23526
imp 23527 89
imp 23528 13560
imp 6434 23529
spec 23358 0 4904
spec 23530 51 23531
spec 327 450 4904
mp 23513 23532 23533
mp 23509 23534 4904
mp 269 4904 23535
= 5 605
imp 23537 89
* 292 450
s 23539
= 1031 23540
imp 23541 89
all 23542
imp 23543 89
* 1 23540
+ 23545 1029
= 598 23546
imp 23547 89
all 23548
imp 23549 89
imp 23550 89
imp 23544 23551
imp 23552 89
+ 292 1
= 23554 2693
imp 23555 89
all 23556
imp 23557 89
+ 13236 1
= 23559 3479
imp 23560 89
all 23561
imp 23562 89
* 13236 598
s 23564
= 7 23565
imp 23566 89
all 23567
imp 23568 89
* 1 23565
+ 23570 5
= 605 23571
imp 23572 89
all 23573
imp 23574 89
imp 23575 89
imp 23569 23576
imp 23577 89
* 13236 142
s 23579
= 7 23580
imp 23581 89
all 23582
imp 23583 89
* 1 23580
+ 23585 5
= 450 23586
imp 23587 89
all 23588
imp 23589 89
imp 23590 89
imp 23584 23591
imp 23592 89
imp 23578 23593
imp 23563 23594
imp 785 23355
imp 2779 23596
all 23597
spec 23598 6 4904
spec 23595 8448 23599
= 23559 6
imp 23601 89
all 23602
imp 23603 89
imp 10910 23604
spec 190 6 4904
spec 23605 605 23606
mp 1207 23607 4904
mp 23558 23600 23608
* 386 598
s 23610
= 7 23611
imp 23612 89
all 23613
imp 23614 89
* 1 23611
+ 23616 5
= 605 23617
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
imp 23615 23622
imp 23623 89
= 1536 23565
imp 23625 89
all 23626
imp 23627 89
+ 23570 1534
= 605 23629
imp 23630 89
all 23631
imp 23632 89
imp 23633 89
imp 23628 23634
imp 23635 89
imp 23624 23636
imp 17105 23637
* 292 605
s 23639
= 1738 23640
imp 23641 89
all 23642
imp 23643 89
* 1 23640
+ 23645 1736
= 776 23646
imp 23647 89
all 23648
imp 23649 89
imp 23650 89
imp 23644 23651
imp 23652 89
imp 785 23653
imp 2689 23654
all 23655
spec 23656 5 4904
spec 23638 1 23657
mp 1207 23658 4904
all 23598
imp 11992 819
all 23661
all 23662
= 751 3479
imp 23664 89
all 23665
imp 23666 89
imp 710 23624
imp 23667 23668
imp 23663 23669
* 183 809
s 23671
= 7 23672
imp 23673 89
all 23674
imp 23675 89
* 1 23672
+ 23677 5
= 1533 23678
imp 23679 89
all 23680
imp 23681 89
imp 23682 89
imp 23676 23683
imp 23684 89
imp 23685 785
imp 12466 23686
all 23687
all 23688
imp 23355 785
imp 2779 23690
imp 23689 23691
all 23692
* 183 1533
s 23694
= 7 23695
imp 23696 89
all 23697
imp 23698 89
* 1 23695
+ 23700 5
= 1735 23701
imp 23702 89
all 23703
imp 23704 89
imp 23705 89
imp 23699 23706
imp 23707 89
imp 23708 818
imp 597 23709
all 23710
all 23711
imp 614 818
imp 826 23713
imp 23712 23714
all 23715
all 23716
* 183 1735
s 23718
= 7 23719
imp 23720 89
all 23721
imp 23722 89
* 1 23719
+ 23724 5
= 2319 23725
imp 23726 89
all 23727
imp 23728 89
imp 23729 89
imp 23723 23730
imp 23731 89
= 1533 607
imp 23733 89
all 23734
imp 23735 89
imp 23736 89
imp 604 23737
imp 23738 89
imp 23732 23739
imp 597 23740
all 23741
all 23742
= 776 729
imp 23744 89
all 23745
imp 23746 89
imp 23747 89
imp 727 23748
imp 23749 89
imp 23750 23685
imp 826 23751
imp 23743 23752
all 23753
all 23754
all 23755
* 183 2319
s 23757
= 7 23758
imp 23759 89
all 23760
imp 23761 89
* 1 23758
+ 23763 5
= 3674 23764
imp 23765 89
all 23766
imp 23767 89
imp 23768 89
imp 23762 23769
imp 23770 89
imp 23771 614
imp 597 23772
all 23773
all 23774
imp 833 23708
imp 826 23776
imp 23775 23777
all 23778
all 23779
all 23780
all 23781
= 3909 811
imp 23783 89
all 23784
imp 23785 89
imp 23786 89
imp 808 23787
imp 23788 89
imp 23789 614
imp 597 23790
all 23791
all 23792
= 2319 607
imp 23794 89
all 23795
imp 23796 89
imp 23797 89
imp 604 23798
imp 23799 89
imp 833 23800
imp 826 23801
imp 23793 23802
all 23803
all 23804
all 23805
all 23806
all 23807
spec 842 450 4904
spec 23808 142 23809
spec 23782 127 23810
spec 23756 17 23811
spec 23717 1579 23812
spec 23693 5 23813
spec 23670 1 23814
mp 23660 23815 4904
mp 12775 23816 4904
mp 288 23817 4904
mp 23355 23659 23818
mp 23553 23609 23819
intro 23820
= 25 776
imp 23822 89
all 23823
imp 23824 89
imp 2108 10910
imp 136 23826
spec 225 5 4904
spec 23827 605 23828
spec 23273 605 23274
mp 12775 23830 4904
mp 23825 23829 23831
mp 23538 23832 4904
mp 1207 23821 23833
mp 1043 4904 23834
intro 23835
* 17 1533
s 23837
+ 23838 1
* 9356 142
s 23840
= 23839 23841
imp 23842 89
all 23843
imp 23844 89
* 1 23841
+ 23846 23837
= 450 23847
imp 23848 89
all 23849
imp 23850 89
imp 23851 89
imp 23845 23852
imp 23853 89
subst 1118 5 605 4904 6225
* 11996 142
s 23856
= 1536 23857
imp 23858 89
all 23859
imp 23860 89
* 1 23857
+ 23862 1534
= 450 23863
imp 23864 89
all 23865
imp 23866 89
imp 23867 89
imp 23861 23868
imp 23869 89
s 12059
= 7 23871
imp 23872 89
all 23873
imp 23874 89
* 1 23871
+ 23876 5
= 142 23877
imp 23878 89
all 23879
imp 23880 89
imp 23881 89
imp 23875 23882
imp 23883 89
= 4918 23871
imp 23885 89
all 23886
imp 23887 89
+ 23876 605
= 142 23889
imp 23890 89
all 23891
imp 23892 89
imp 23893 89
imp 23888 23894
imp 23895 89
= 4975 12437
imp 23897 89
all 23898
imp 23899 89
* 1 12437
+ 23901 776
= 450 23902
imp 23903 89
all 23904
imp 23905 89
imp 23906 89
imp 23900 23907
imp 23908 89
= 7 12437
imp 23910 89
all 23911
imp 23912 89
+ 23901 5
= 450 23914
imp 23915 89
all 23916
imp 23917 89
imp 23918 89
imp 23913 23919
imp 23920 89
imp 23921 17398
imp 23909 23922
s 12156
= 184 23924
imp 23925 89
all 23926
imp 23927 89
* 1 23924
+ 23929 17
= 598 23930
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
imp 23928 23935
imp 23936 89
= 7 23924
imp 23938 89
all 23939
imp 23940 89
+ 23929 5
= 598 23942
imp 23943 89
all 23944
imp 23945 89
imp 23946 89
imp 23941 23947
imp 23948 89
imp 23949 119
imp 23937 23950
all 23951
= 184 23611
imp 23953 89
all 23954
imp 23955 89
+ 23616 17
= 605 23957
imp 23958 89
all 23959
imp 23960 89
imp 23961 89
imp 23956 23962
imp 23963 89
imp 23624 119
imp 23964 23965
all 23966
all 23967
= 776 548
imp 23969 89
all 23970
imp 23971 89
imp 23972 89
imp 546 23973
imp 23974 89
= 776 703
imp 23976 89
all 23977
imp 23978 89
imp 23979 89
imp 702 23980
imp 23981 89
imp 23982 119
imp 23975 23983
all 23984
all 23985
all 23986
spec 716 127 4904
spec 23987 17 23988
spec 23968 605 23989
spec 23952 598 23990
spec 23923 1 23991
* 2693 450
s 23993
= 4918 23994
imp 23995 89
all 23996
imp 23997 89
* 1 23994
+ 23999 605
= 598 24000
imp 24001 89
all 24002
imp 24003 89
imp 24004 89
imp 23998 24005
imp 24006 89
= 4975 2693
imp 24008 89
all 24009
imp 24010 89
+ 3479 1
= 24012 3479
imp 24013 89
all 24014
imp 24015 89
* 3479 598
s 24017
= 7 24018
imp 24019 89
all 24020
imp 24021 89
* 1 24018
+ 24023 5
= 605 24024
imp 24025 89
all 24026
imp 24027 89
imp 24028 89
imp 24022 24029
imp 24030 89
imp 24031 23921
imp 24016 24032
spec 23598 605 4904
spec 24033 598 24034
spec 107 1579 4904
mp 24011 24035 24036
mp 24007 24037 4904
mp 23896 23992 24038
= 184 511
imp 24040 89
all 24041
imp 24042 89
* 1 511
+ 24044 17
= 450 24045
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
imp 24043 24050
imp 24051 89
subst 24052 5 605 4904 4904
mp 23884 24039 24053
subst 23870 598 1 24054 4904
subst 23854 605 5 23855 24055
mp 1043 4904 24056
intro 24057
mp 23538 23836 24058
intro 24059
dne 24060
intro 24061
intro 24062
gen 24063
gen 24064
mp 21864 4904 24065
mp 23330 24066 4904
intro 24067
mp 23333 23536 24068
intro 24069
mp 23336 23497 24070
intro 24071
mp 23495 23496 24072
intro 24073
intro 24074
mp 23359 4904 4904
intro 24076
intro 24077
mp 23361 4904 24078
intro 24079
dne 24080
mp 23359 24075 24081
intro 24082
mp 23330 4904 4904
intro 24084
intro 24085
mp 23361 4904 24086
intro 24087
dne 24088
mp 23330 24083 24089
intro 24090
mp 23362 24091 4904
mp 23461 4904 24092
intro 24093
gen 24094
mp 23364 4904 24095
intro 24096
dne 24097
mp 23432 4904 24098
intro 24099
gen 24100
mp 23367 23406 24101
intro 24102
dne 24103
intro 24104
mp 765 4904 4904
intro 24106
intro 24107
mp 972 4904 24108
intro 24109
dne 24110
mp 765 24105 24111
intro 24112
mp 971 4904 4904
intro 24114
intro 24115
mp 972 4904 24116
intro 24117
dne 24118
mp 971 24113 24119
intro 24120
mp 973 4904 4904
intro 24122
intro 24123
mp 975 4904 24124
intro 24125
dne 24126
mp 973 24121 24127
intro 24128
mp 975 4904 13511
intro 24130
dne 24131
mp 269 24129 24132
intro 24133
mp 976 24134 4904
mp 23342 4904 24135
intro 24136
gen 24137
mp 978 4904 24138
intro 24139
dne 24140
mp 23316 4904 24141
intro 24142
gen 24143
mp 981 4904 24144
intro 24145
dne 24146
intro 24147
gen 24148
gen 24149
gen 24150
mp 1016 23290 24151
intro 24152
* 647 17
+ 24154 1
= 24155 163
imp 24156 89
all 24157
imp 24158 89
= 941 24154
imp 24160 89
all 24161
imp 24162 89
* 649 127
= 1450 24164
imp 24165 89
all 24166
imp 24167 89
+ 24164 1
= 24169 5
imp 24170 89
all 24171
imp 24172 89
= 1450 5
imp 24174 89
all 24175
imp 24176 89
imp 24173 24177
imp 24168 24178
= 21440 17
imp 24180 89
all 24181
imp 24182 89
= 21440 5
imp 24184 89
all 24185
imp 24186 89
imp 123 24187
imp 24183 24188
all 24189
s 163
spec 140 24191 4904
spec 24190 4976 24192
spec 24179 70 24193
+ 161 51
+ 24195 1
= 24196 24154
imp 24197 89
all 24198
imp 24199 89
= 941 24195
imp 24201 89
all 24202
imp 24203 89
+ 1448 51
= 1450 24205
imp 24206 89
all 24207
imp 24208 89
+ 24205 1
= 24210 5
imp 24211 89
all 24212
imp 24213 89
imp 24214 24177
imp 24209 24215
+ 163 51
spec 24190 24217 24192
spec 24216 4976 24218
= 24191 24217
= 940 1
imp 24221 24177
spec 125 24191 4904
spec 24222 24217 24223
+ 51 9041
= 1 24195
= 24195 1
+ 9041 51
+ 2215 1
+ 1 2215
= 24229 24230
spec 15 9041 4904
spec 24231 51 24232
= 24195 3469
refl 24217
law 24235
subst 24234 163 9041 20863 24236
subst 24227 24228 24225 24233 24237
subst 24226 24217 24225 24238 24236
s 9041
+ 2215 51
= 1 24241
= 24241 1
+ 9041 0
s 24244
+ 2215 0
s 24246
= 24247 208
add0 9041
law 24249
refl 24245
law 24251
subst 24248 24244 9041 24250 24252
addS 9041 0
law 24254
subst 24243 24245 24240 24253 24255
refl 24228
law 24257
subst 24242 24228 24240 24256 24258
= 940 208
refl 24191
law 24261
subst 24260 163 9041 20863 24262
subst 24221 24240 24228 24259 24263
subst 24221 24228 24225 24233 24264
subst 24221 24225 24217 24239 24265
mp 24220 24224 24266
mp 24204 24219 24267
+ 161 17
+ 24269 1
= 24270 24154
imp 24271 89
all 24272
imp 24273 89
= 24196 24269
imp 24275 89
all 24276
imp 24277 89
+ 1448 127
= 24210 24279
imp 24280 89
all 24281
imp 24282 89
+ 24279 1
= 24284 5
imp 24285 89
all 24286
imp 24287 89
imp 24288 24214
imp 24283 24289
+ 21438 51
+ 24291 1
= 24292 17
imp 24293 89
all 24294
imp 24295 89
= 24292 5
imp 24297 89
all 24298
imp 24299 89
imp 123 24300
imp 24296 24301
all 24302
+ 163 5
spec 140 24217 4904
spec 24303 24304 24305
spec 24290 4976 24306
= 162 161
imp 24308 89
all 24309
imp 24310 89
+ 1448 1
= 24312 1448
imp 24313 89
all 24314
imp 24315 89
+ 1448 5
= 24210 24317
imp 24318 89
all 24319
imp 24320 89
imp 250 24321
imp 24316 24322
+ 21438 1
= 24324 21438
imp 24325 89
all 24326
imp 24327 89
+ 21438 17
+ 24329 1
+ 21438 5
= 24330 24331
imp 24332 89
all 24333
imp 24334 89
imp 123 24335
imp 24328 24336
all 24337
* 605 450
+ 24339 1
= 24340 127
imp 24341 89
all 24342
imp 24343 89
+ 24339 17
+ 24345 1
= 24346 150
imp 24347 89
all 24348
imp 24349 89
imp 123 24350
imp 24344 24351
all 24352
all 24353
spec 159 163 4904
spec 24354 163 24355
spec 24338 51 24356
spec 24323 5 24357
spec 107 163 4904
mp 24311 24358 24359
mp 332 24360 4904
mp 24278 24307 24361
= 24304 4976
= 24269 1
imp 24364 24288
spec 125 24304 4904
spec 24365 4976 24366
+ 5 9041
= 1 24154
= 24154 1
* 6521 5
* 6480 17
= 24372 1
+ 255 163
+ 11301 161
= 24375 1
+ 5 163
+ 17 161
= 24378 25
refl 24377
law 24380
subst 24379 163 9041 20863 24381
+ 1 161
= 24375 24383
spec 56 5 4904
refl 24374
law 24386
subst 24384 255 5 24385 24387
subst 24376 24377 24368 24382 24388
* 6480 1
+ 55 1087
= 24390 24391
spec 7303 127 7304
spec 24392 5 24393
subst 24373 24374 24368 24389 24394
= 24154 1648
= 647 1
= 1 6469
= 6469 1
= 10802 208
refl 7326
law 24401
subst 24400 7325 127 16792 24402
addS 127 0
law 24404
subst 24399 7326 386 24403 24405
refl 6228
law 24407
subst 24398 6228 386 24406 24408
subst 24397 6228 6521 6546 24409
refl 4976
law 24411
subst 24396 386 6521 24410 24412
subst 24370 24371 24368 24395 24413
subst 24369 4976 24368 24414 24412
+ 9041 5
spec 24231 5 24232
= 24269 42
refl 24304
law 24419
subst 24418 163 9041 20863 24420
subst 24364 24416 24368 24417 24421
subst 24364 24368 4976 24415 24422
mp 24363 24367 24423
mp 24274 24362 24424
mp 24200 24268 24425
mp 24163 24194 24426
= 3330 142
imp 24428 89
all 24429
imp 24430 89
= 24169 1998
imp 24432 89
all 24433
imp 24434 89
imp 136 24435
imp 24431 24436
= 7551 450
imp 24438 89
all 24439
imp 24440 89
* 859 17
+ 24442 1
= 24443 1966
imp 24444 89
all 24445
imp 24446 89
imp 123 24447
imp 24441 24448
all 24449
+ 12056 1
= 24451 163
imp 24452 89
all 24453
imp 24454 89
imp 123 24455
imp 20529 24456
all 24457
all 24458
spec 172 386 4904
spec 24459 17 24460
spec 24450 5 24461
spec 24437 1 24462
mp 939 24463 4904
mp 123 24464 4904
mp 24159 24427 24465
intro 24466
intro 24467
intro 24468
gen 24469
gen 24470
gen 24471
gen 24472
mp 952 24153 24473
intro 24474
= 51 262
imp 24476 89
all 24477
imp 24478 89
imp 24479 89
imp 260 24480
imp 24481 89
= 51 281
imp 24483 89
all 24484
imp 24485 89
imp 24486 89
imp 279 24487
imp 24488 89
s 9035
+ 24490 1
= 24491 294
imp 24492 89
all 24493
imp 24494 89
+ 299 9035
= 51 24496
imp 24497 89
all 24498
imp 24499 89
imp 24500 89
imp 24495 24501
imp 24502 89
imp 24489 24503
imp 273 24504
all 24505
all 24506
imp 24482 89
imp 24507 24508
imp 24509 89
imp 24510 89
imp 24482 24511
imp 24512 89
imp 24513 89
all 24514
imp 24515 89
spec 932 51 4904
s 7262
= 254 24518
imp 24519 89
all 24520
imp 24521 89
* 1 24518
+ 24523 51
= 51 24524
imp 24525 89
all 24526
imp 24527 89
imp 24528 89
imp 24522 24529
imp 24530 89
* 183 51
s 24532
= 7 24533
imp 24534 89
all 24535
imp 24536 89
* 1 24533
+ 24538 5
= 51 24539
imp 24540 89
all 24541
imp 24542 89
imp 24543 89
imp 24537 24544
imp 24545 89
+ 24240 1
* 292 51
s 24548
= 24547 24549
imp 24550 89
all 24551
imp 24552 89
* 1 24549
+ 24554 9041
= 51 24555
imp 24556 89
all 24557
imp 24558 89
imp 24559 89
imp 24553 24560
imp 24561 89
imp 24546 24562
imp 273 24563
all 24564
all 24565
imp 24531 89
imp 24566 24567
imp 24568 89
imp 24569 89
imp 24531 24570
imp 24571 89
spec 24514 51 4904
+ 253 0
= 24574 24518
spec 24520 0 4904
= 24574 1
+ 51 51
= 1 24518
= 24518 1
= 1 24578
= 24578 1
+ 51 0
s 24583
= 24584 208
add0 51
law 24586
refl 24584
law 24588
subst 24585 24583 51 24587 24589
addS 51 0
law 24591
subst 24582 24584 253 24590 24592
refl 24578
law 24594
subst 24581 24578 253 24593 24595
= 24518 208
refl 24518
law 24598
subst 24597 7262 51 7277 24599
subst 24580 253 24578 24596 24600
subst 24579 24518 24578 24601 24599
+ 24578 0
add0 24578
law 24604
= 24574 9667
refl 24574
law 24607
subst 24606 253 24578 24596 24608
subst 24577 24603 24578 24605 24609
subst 24577 24578 24518 24602 24610
mp 24575 24576 24611
intro 24612
mp 24522 4904 24613
* 0 24518
+ 24615 51
= 51 24616
spec 24526 0 4904
= 1 24616
= 24616 1
+ 0 51
spec 3 51 4904
= 24616 3469
= 24615 1
* 0 24578
spec 49 24578 4904
= 24615 48
refl 24615
law 24628
subst 24627 24518 24578 24601 24629
subst 24624 24625 0 24626 24630
refl 24616
law 24632
subst 24623 24615 0 24631 24633
subst 24620 24621 51 24622 24634
subst 24619 24616 51 24635 24633
mp 24617 24618 24636
intro 24637
mp 24528 24614 24638
intro 24639
mp 24531 4904 24640
= 184 17
imp 24642 89
all 24643
imp 24644 89
spec 196 5 4904
= 2 17
imp 24647 89
all 24648
imp 24649 89
= 751 0
imp 24651 89
all 24652
imp 24653 89
imp 112 10910
imp 24654 24655
spec 13286 0 13287
spec 24656 5 24657
mp 273 24658 4904
spec 112 5 4904
mp 24650 24659 24660
mp 24645 24646 24661
intro 24662
dne 24663
intro 24664
intro 24665
gen 24666
gen 24667
mp 24566 4904 24668
mp 24531 24669 24640
intro 24670
mp 24569 24641 24671
intro 24672
mp 24572 24573 24673
intro 24674
mp 24516 24517 24675
intro 24676
gen 24677
mp 935 24475 24678
intro 24679
imp 2641 89
all 24681
imp 24682 89
imp 903 24683
all 24684
imp 2628 89
all 24686
imp 24687 89
ind 903
spec 24686 51 4904
mp 323 24690 4904
intro 24691
mp 24688 24689 24692
imp 12719 89
all 24694
imp 24695 89
spec 24694 58 4904
s 24164
+ 24698 1
= 24699 9258
imp 24700 89
all 24701
imp 24702 89
+ 9263 24164
= 17 24704
imp 24705 89
all 24706
imp 24707 89
imp 24708 89
imp 24703 24709
imp 24710 89
imp 24711 89
imp 12684 24712
imp 24713 89
imp 24714 89
imp 269 24715
imp 24716 89
imp 24717 89
all 24718
imp 24719 89
imp 24720 89
all 24721
imp 24722 89
imp 2655 24723
spec 899 5 4904
spec 24724 1 24725
mp 858 24726 4904
mp 897 24697 24727
intro 24728
mp 24696 4904 24729
intro 24730
gen 24731
mp 902 4904 24732
intro 24733
dne 24734
intro 24735
gen 24736
mp 24685 24693 24737
mp 904 24680 24738
intro 24739
* 649 142
s 24741
+ 24742 1
= 24743 9258
imp 24744 89
all 24745
imp 24746 89
+ 9263 24741
= 17 24748
imp 24749 89
all 24750
imp 24751 89
imp 24752 89
imp 24747 24753
imp 24754 89
imp 24755 89
imp 12684 24756
imp 24757 89
imp 24758 89
imp 269 24759
imp 24760 89
imp 24761 89
all 24762
imp 24763 89
imp 24764 89
all 24765
imp 24766 89
* 859 450
s 24768
+ 24769 1
= 24770 12780
imp 24771 89
all 24772
imp 24773 89
+ 12785 24768
= 17 24775
imp 24776 89
all 24777
imp 24778 89
imp 24779 89
imp 24774 24780
imp 24781 89
imp 24782 89
imp 12778 24783
imp 24784 89
imp 24785 89
imp 269 24786
imp 24787 89
imp 24788 89
all 24789
imp 24790 89
imp 24791 89
all 24792
imp 24793 89
imp 24782 23360
imp 24795 89
imp 24796 89
all 24797
imp 24798 89
imp 24799 89
all 24800
* 386 17
spec 23380 24802 23405
* 1579 598
s 24804
+ 24805 1
= 24806 12856
imp 24807 89
all 24808
imp 24809 89
+ 12861 24804
= 17 24811
imp 24812 89
all 24813
imp 24814 89
imp 24815 89
imp 24810 24816
imp 24817 89
imp 24818 89
imp 12853 24819
imp 24820 89
imp 24821 89
imp 269 24822
imp 24823 89
imp 24824 89
all 24825
imp 24826 89
imp 24827 89
all 24828
imp 24829 89
* 2693 605
s 24831
+ 24832 1
= 24833 2785
imp 24834 89
all 24835
imp 24836 89
+ 2790 24831
= 17 24838
imp 24839 89
all 24840
imp 24841 89
imp 24842 89
imp 24837 24843
imp 24844 89
imp 24845 89
imp 2782 24846
imp 24847 89
imp 24848 89
imp 269 24849
imp 24850 89
imp 24851 89
all 24852
imp 24853 89
imp 24854 89
all 24855
imp 24856 89
= 450 300
imp 24858 89
all 24859
imp 24860 89
imp 24861 89
imp 298 24862
imp 24863 89
imp 13115 24864
imp 12850 24865
all 24866
all 24867
= 127 24811
imp 24869 89
all 24870
imp 24871 89
imp 24872 89
imp 24810 24873
imp 24874 89
imp 24875 89
imp 24868 24876
imp 24877 89
imp 24878 89
imp 23468 24879
imp 24880 89
imp 24881 89
all 24882
imp 24883 89
spec 24855 5 4904
spec 24882 1 4904
= 291 23540
imp 24887 89
all 24888
imp 24889 89
+ 23545 289
= 598 24891
imp 24892 89
all 24893
imp 24894 89
imp 24895 89
imp 24890 24896
imp 24897 89
spec 23595 58 23599
mp 23558 24899 23608
= 13235 23565
imp 24901 89
all 24902
imp 24903 89
+ 23570 4976
= 605 24905
imp 24906 89
all 24907
imp 24908 89
imp 24909 89
imp 24904 24910
imp 24911 89
imp 23624 24912
imp 17105 24913
= 291 23640
imp 24915 89
all 24916
imp 24917 89
+ 23645 289
= 776 24919
imp 24920 89
all 24921
imp 24922 89
imp 24923 89
imp 24918 24924
imp 24925 89
imp 785 24926
imp 2689 24927
all 24928
spec 24929 5 4904
spec 24914 1 24930
mp 1207 24931 4904
mp 23355 24932 23818
mp 24898 24900 24933
intro 24934
mp 1207 24935 23833
mp 307 4904 24936
intro 24937
* 6 17
s 24939
+ 24940 1
= 24941 23841
imp 24942 89
all 24943
imp 24944 89
+ 23846 24939
= 450 24946
imp 24947 89
all 24948
imp 24949 89
imp 24950 89
imp 24945 24951
imp 24952 89
+ 3794 1
= 24954 23857
imp 24955 89
all 24956
imp 24957 89
+ 23862 3793
= 450 24959
imp 24960 89
all 24961
imp 24962 89
imp 24963 89
imp 24958 24964
imp 24965 89
subst 24966 598 1 24054 4904
subst 24953 605 5 23855 24967
mp 307 4904 24968
intro 24969
mp 23538 24938 24970
intro 24971
dne 24972
intro 24973
intro 24974
gen 24975
gen 24976
mp 12778 4904 24977
mp 24782 24978 4904
intro 24979
mp 24785 23536 24980
intro 24981
mp 24788 24886 24982
intro 24983
mp 24884 24885 24984
intro 24985
intro 24986
mp 24795 4904 24078
intro 24988
dne 24989
mp 23359 24987 24990
intro 24991
mp 24782 4904 4904
intro 24993
intro 24994
mp 24795 4904 24995
intro 24996
dne 24997
mp 24782 24992 24998
intro 24999
mp 24796 25000 4904
mp 24857 4904 25001
intro 25002
gen 25003
mp 24798 4904 25004
intro 25005
dne 25006
mp 24830 4904 25007
intro 25008
gen 25009
mp 24801 24803 25010
intro 25011
dne 25012
intro 25013
mp 848 4904 24108
intro 25015
dne 25016
mp 765 25014 25017
intro 25018
mp 846 4904 4904
intro 25020
intro 25021
mp 848 4904 25022
intro 25023
dne 25024
mp 846 25019 25025
intro 25026
mp 849 4904 4904
intro 25028
intro 25029
mp 851 4904 25030
intro 25031
dne 25032
mp 849 25027 25033
intro 25034
mp 851 4904 13511
intro 25036
dne 25037
mp 269 25035 25038
intro 25039
mp 852 25040 4904
mp 24794 4904 25041
intro 25042
gen 25043
mp 854 4904 25044
intro 25045
dne 25046
mp 24767 4904 25047
intro 25048
gen 25049
mp 857 4904 25050
intro 25051
dne 25052
intro 25053
gen 25054
gen 25055
mp 900 24740 25056
intro 25057
s 7161
= 7 25059
imp 25060 89
all 25061
imp 25062 89
* 1 25059
+ 25064 5
= 776 25065
imp 25066 89
all 25067
imp 25068 89
imp 25069 89
imp 25063 25070
imp 25071 89
imp 25072 89
all 25073
imp 818 89
all 25075
imp 25076 89
= 1533 281
imp 25078 89
all 25079
imp 25080 89
imp 25081 89
imp 279 25082
imp 25083 89
imp 25084 89
all 25085
imp 25086 89
all 25087
spec 423 598 4904
spec 25088 450 25089
spec 25077 5 25090
= 184 25059
imp 25092 89
all 25093
imp 25094 89
+ 25064 17
= 776 25096
imp 25097 89
all 25098
imp 25099 89
imp 25100 89
imp 25095 25101
imp 25102 89
* 647 776
s 25104
= 7 25105
imp 25106 89
all 25107
imp 25108 89
* 1 25105
+ 25110 5
= 809 25111
imp 25112 89
all 25113
imp 25114 89
imp 25115 89
imp 25109 25116
imp 25117 89
* 647 598
s 25119
= 184 25120
imp 25121 89
all 25122
imp 25123 89
* 1 25120
+ 25125 17
= 605 25126
imp 25127 89
all 25128
imp 25129 89
imp 25130 89
imp 25124 25131
imp 25132 89
= 7 25120
imp 25134 89
all 25135
imp 25136 89
+ 25125 5
= 605 25138
imp 25139 89
all 25140
imp 25141 89
imp 25142 89
imp 25137 25143
imp 25144 89
imp 25145 119
imp 25133 25146
* 649 605
s 25148
= 184 25149
imp 25150 89
all 25151
imp 25152 89
* 1 25149
+ 25154 17
= 776 25155
imp 25156 89
all 25157
imp 25158 89
imp 25159 89
imp 25153 25160
imp 25161 89
= 7 25149
imp 25163 89
all 25164
imp 25165 89
+ 25154 5
= 776 25167
imp 25168 89
all 25169
imp 25170 89
imp 25171 89
imp 25166 25172
imp 25173 89
imp 25174 119
imp 25162 25175
all 25176
* 386 776
s 25178
= 184 25179
imp 25180 89
all 25181
imp 25182 89
* 1 25179
+ 25184 17
= 809 25185
imp 25186 89
all 25187
imp 25188 89
imp 25189 89
imp 25183 25190
imp 25191 89
= 7 25179
imp 25193 89
all 25194
imp 25195 89
+ 25184 5
= 809 25197
imp 25198 89
all 25199
imp 25200 89
imp 25201 89
imp 25196 25202
imp 25203 89
imp 25204 119
imp 25192 25205
all 25206
all 25207
= 1533 548
imp 25209 89
all 25210
imp 25211 89
imp 25212 89
imp 546 25213
imp 25214 89
= 1533 703
imp 25216 89
all 25217
imp 25218 89
imp 25219 89
imp 702 25220
imp 25221 89
imp 25222 119
imp 25215 25223
all 25224
all 25225
all 25226
spec 716 450 4904
spec 25227 142 25228
spec 25208 17 25229
spec 25177 1 25230
spec 25147 5 25231
= 751 142
imp 25233 89
all 25234
imp 25235 89
= 648 450
imp 25237 89
all 25238
imp 25239 89
imp 25118 25145
imp 25240 25241
imp 769 23686
all 25243
spec 25244 17 4904
spec 25242 1 25245
mp 25236 25246 4904
mp 25072 25247 4904
mp 13234 25232 25248
mp 13407 25249 4904
subst 25118 1 5 25250 4904
mp 25103 4904 25251
intro 25252
gen 25253
mp 25074 25091 25254
intro 25255
dne 25256
intro 25257
intro 25258
intro 25259
gen 25260
gen 25261
gen 25262
gen 25263
gen 25264
gen 25265
gen 25266
mp 843 25058 25267
intro 25268
imp 449 371
imp 250 25270
all 25271
+ 450 17
+ 25273 1
= 25274 5
imp 25275 89
all 25276
imp 25277 89
imp 25278 89
imp 25272 25279
imp 25280 89
imp 25281 89
imp 250 25282
imp 25283 89
imp 25284 89
all 25285
+ 598 127
+ 25287 1
= 25288 5
imp 25289 89
all 25290
imp 25291 89
imp 25292 89
imp 374 25293
imp 25294 89
imp 25295 89
imp 250 25296
imp 25297 89
imp 25298 89
all 25299
imp 25300 89
spec 384 128 4904
spec 25301 5 25302
imp 818 288
imp 1028 25304
all 25305
all 25306
imp 25307 89
imp 1407 25308
imp 25309 89
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
all 25314
imp 25315 89
imp 785 736
imp 769 25317
all 25318
all 25319
imp 25320 89
all 25321
imp 19531 371
imp 250 25323
all 25324
imp 818 736
imp 1028 25326
all 25327
all 25328
imp 25329 89
all 25330
imp 25331 89
imp 17271 25332
imp 25325 25333
imp 250 25334
imp 23685 736
imp 597 25336
all 25337
all 25338
imp 25339 89
all 25340
imp 25341 89
imp 19618 25342
imp 374 25343
imp 250 25344
all 25345
= 1735 607
imp 25347 89
all 25348
imp 25349 89
imp 25350 89
imp 604 25351
imp 25352 89
imp 25353 736
imp 597 25354
all 25355
all 25356
imp 25357 89
all 25358
imp 25359 89
imp 8775 25360
imp 374 25361
imp 250 25362
all 25363
all 25364
spec 749 142 4904
spec 25365 127 25366
spec 25346 17 25367
spec 25335 1 25368
mp 250 25369 4904
mp 25272 25370 4904
= 1627 25273
imp 25372 89
all 25373
imp 25374 89
= 1727 25287
imp 25376 89
all 25377
imp 25378 89
imp 25292 17271
imp 25379 25380
imp 123 19618
imp 19582 25382
all 25383
spec 140 142 4904
spec 25384 7407 25385
spec 25381 1 25386
= 7407 7407
spec 25373 5 4904
refl 7407
law 25390
mp 25388 25389 25391
intro 25392
mp 25375 25387 25393
mp 25278 25394 4904
mp 10999 25371 25395
imp 23685 288
imp 1207 25397
all 25398
all 25399
imp 25400 89
imp 3342 25401
imp 25402 89
imp 25403 89
all 25404
imp 25405 89
imp 25406 89
all 25407
imp 25408 89
= 648 24698
imp 25410 89
all 25411
imp 25412 89
* 1 24698
+ 25414 142
= 5 25415
imp 25416 89
all 25417
imp 25418 89
imp 25419 89
imp 25413 25420
imp 25421 89
= 142 23348
imp 25423 89
all 25424
imp 25425 89
imp 25426 89
imp 23346 25427
imp 25428 89
= 127 23348
imp 25430 89
all 25431
imp 25432 89
imp 25433 89
imp 23346 25434
imp 25435 89
imp 25429 25436
imp 1028 25437
all 25438
all 25439
imp 25440 89
imp 25422 25441
imp 25442 89
imp 25443 89
all 25444
imp 19531 502
imp 250 25446
all 25447
imp 17275 583
imp 250 25449
all 25450
* 859 142
s 25452
= 184 25453
imp 25454 89
all 25455
imp 25456 89
* 1 25453
+ 25458 17
= 5 25459
imp 25460 89
all 25461
imp 25462 89
imp 25463 89
imp 25457 25464
imp 25465 89
= 450 607
imp 25467 89
all 25468
imp 25469 89
imp 25470 89
imp 604 25471
imp 25472 89
imp 25473 621
imp 1207 25474
all 25475
all 25476
imp 25477 89
imp 25466 25478
imp 25479 89
imp 25480 89
all 25481
imp 25482 89
imp 367 25483
imp 25451 25484
imp 579 25485
imp 367 454
imp 250 25487
all 25488
= 5 13400
imp 25490 89
all 25491
imp 25492 89
imp 25493 89
imp 13399 25494
imp 25495 89
= 598 778
imp 25497 89
all 25498
imp 25499 89
imp 25500 89
imp 775 25501
imp 25502 89
= 127 778
imp 25504 89
all 25505
imp 25506 89
imp 25507 89
imp 775 25508
imp 25509 89
imp 25503 25510
imp 597 25511
all 25512
all 25513
imp 25514 89
imp 25496 25515
imp 25516 89
imp 25517 89
all 25518
imp 25519 89
imp 449 25520
imp 25489 25521
imp 445 25522
all 25523
spec 637 1 4904
spec 636 5 25525
spec 25524 127 25526
spec 25486 17 25527
mp 332 25528 4904
mp 25448 25529 4904
= 25288 17
imp 25531 89
all 25532
imp 25533 89
= 128 25287
imp 25535 89
all 25536
imp 25537 89
+ 605 142
= 143 25539
imp 25540 89
all 25541
imp 25542 89
+ 25539 1
= 25544 5
imp 25545 89
all 25546
imp 25547 89
imp 25548 721
imp 25543 25549
spec 11002 25273 11003
spec 25550 5 25551
= 8012 25273
spec 25536 450 4904
spec 7318 450 7319
mp 25553 25554 25555
intro 25556
mp 25538 25552 25557
mp 25534 25558 4904
mp 132 25530 25559
imp 23708 288
imp 1575 25561
all 25562
all 25563
imp 25564 89
imp 8235 25565
imp 25566 89
imp 25567 89
all 25568
imp 25569 89
imp 25570 89
all 25571
imp 25572 89
spec 25571 1 4904
imp 818 25436
imp 1028 25575
all 25576
all 25577
imp 25578 89
imp 25422 25579
imp 25580 89
spec 25404 17 4904
mp 25422 4904 4904
= 450 23617
imp 25584 89
all 25585
imp 25586 89
imp 25587 89
imp 23615 25588
imp 25589 89
= 142 23617
imp 25591 89
all 25592
imp 25593 89
imp 25594 89
imp 23615 25595
imp 25596 89
imp 25590 25597
imp 5778 25598
= 450 778
imp 25600 89
all 25601
imp 25602 89
imp 25603 89
imp 775 25604
imp 25605 89
imp 25503 25606
imp 1575 25607
all 25608
spec 25609 5 4904
spec 25599 1 25610
mp 1028 25611 4904
* 386 809
s 25613
= 7 25614
imp 25615 89
all 25616
imp 25617 89
* 1 25614
+ 25619 5
= 1533 25620
imp 25621 89
all 25622
imp 25623 89
imp 25624 89
imp 25618 25625
imp 25626 89
imp 25627 25590
imp 5778 25628
imp 23708 25503
imp 1575 25630
all 25631
spec 25632 5 4904
spec 25629 1 25633
mp 1028 25634 4904
mp 818 25635 4904
mp 25429 25612 25636
intro 25637
intro 25638
gen 25639
gen 25640
mp 25578 25583 25641
intro 25642
mp 25581 25582 25643
intro 25644
mp 25406 25574 25645
intro 25646
intro 25647
mp 25440 4904 4904
intro 25649
intro 25650
mp 25442 4904 25651
intro 25652
dne 25653
mp 25440 25648 25654
intro 25655
intro 25583
intro 25657
mp 25442 4904 25658
intro 25659
dne 25660
mp 25422 25656 25661
intro 25662
mp 25443 25663 4904
mp 25573 4904 25664
intro 25665
gen 25666
mp 25445 25560 25667
intro 25668
dne 25669
mp 25409 4904 25670
intro 25671
gen 25672
mp 25322 25396 25673
intro 25674
dne 25675
intro 25676
mp 25278 4904 4904
intro 25678
intro 25679
mp 25280 4904 25680
intro 25681
dne 25682
mp 25278 25677 25683
intro 25684
mp 25272 4904 4904
intro 25686
intro 25687
mp 25280 4904 25688
intro 25689
dne 25690
mp 25272 25685 25691
intro 25692
mp 25281 4904 4904
intro 25694
intro 25695
mp 25283 4904 25696
intro 25697
dne 25698
mp 25281 25693 25699
intro 25700
mp 250 4904 4904
intro 25702
intro 25703
mp 25283 4904 25704
intro 25705
dne 25706
mp 250 25701 25707
intro 25708
mp 25284 25709 4904
mp 25316 4904 25710
intro 25711
gen 25712
mp 25286 25303 25713
intro 25714
dne 25715
gen 25716
gen 25717
gen 25718
gen 25719
mp 802 25269 25720
intro 25721
imp 785 25436
imp 2149 25723
all 25724
all 25725
imp 25726 89
all 25727
imp 25728 89
imp 367 25729
all 25730
spec 25730 5 4904
mp 16288 25732 16313
intro 25733
= 184 647
imp 25735 89
all 25736
imp 25737 89
imp 25738 25723
all 25739
all 25740
imp 25741 89
all 25742
imp 25743 89
imp 509 25744
imp 25730 25745
all 25746
imp 273 737
all 25748
all 25749
imp 25750 89
all 25751
imp 25752 89
imp 24650 25753
ind 25730
= 0 281
imp 25756 89
all 25757
imp 25758 89
imp 25759 89
imp 279 25760
imp 25761 89
imp 23355 25762
imp 273 25763
all 25764
all 25765
spec 25751 0 4904
mp 25766 25767 24668
intro 25768
intro 25769
mp 25754 25755 25770
mp 367 4904 4904
= 184 649
imp 25773 89
all 25774
imp 25775 89
imp 818 621
imp 25776 25777
all 25778
all 25779
imp 25780 89
all 25781
imp 25782 89
imp 23624 89
all 25784
imp 785 89
all 25786
imp 25787 89
= 809 281
imp 25789 89
all 25790
imp 25791 89
imp 25792 89
imp 279 25793
imp 25794 89
imp 25795 89
all 25796
imp 25797 89
all 25798
spec 423 450 4904
spec 25799 142 25800
spec 25788 5 25801
imp 23685 25510
imp 863 25803
all 25804
all 25805
imp 25806 89
all 25807
imp 25808 89
* 647 450
s 25810
= 184 25811
imp 25812 89
all 25813
imp 25814 89
* 1 25811
+ 25816 17
= 5 25817
imp 25818 89
all 25819
imp 25820 89
imp 25821 89
imp 25815 25822
imp 25823 89
imp 25606 25510
imp 769 25825
all 25826
all 25827
imp 25828 89
imp 25824 25829
imp 25830 89
imp 25831 89
all 25832
imp 19531 2200
imp 250 25834
all 25835
* 649 598
s 25837
= 184 25838
imp 25839 89
all 25840
imp 25841 89
* 1 25838
+ 25843 17
= 5 25844
imp 25845 89
all 25846
imp 25847 89
imp 25848 89
imp 25842 25849
imp 25850 89
= 598 811
imp 25852 89
all 25853
imp 25854 89
imp 25855 89
imp 808 25856
imp 25857 89
= 127 811
imp 25859 89
all 25860
imp 25861 89
imp 25862 89
imp 808 25863
imp 25864 89
imp 25858 25865
imp 1028 25866
all 25867
all 25868
imp 25869 89
imp 25851 25870
imp 25871 89
imp 25872 89
all 25873
imp 25874 89
imp 19531 25875
imp 25836 25876
imp 5216 25877
imp 367 2583
imp 250 25879
all 25880
= 5 25096
imp 25882 89
all 25883
imp 25884 89
imp 25885 89
imp 25095 25886
imp 25887 89
= 605 23678
imp 25889 89
all 25890
imp 25891 89
imp 25892 89
imp 23676 25893
imp 25894 89
= 127 23678
imp 25896 89
all 25897
imp 25898 89
imp 25899 89
imp 23676 25900
imp 25901 89
imp 25895 25902
imp 597 25903
all 25904
all 25905
imp 25906 89
imp 25888 25907
imp 25908 89
imp 25909 89
all 25910
imp 25911 89
imp 17275 25912
imp 25881 25913
imp 8800 25914
all 25915
= 776 607
imp 25917 89
all 25918
imp 25919 89
imp 25920 89
imp 604 25921
imp 25922 89
imp 25923 621
imp 597 25924
all 25925
all 25926
imp 25927 89
imp 593 25928
imp 25929 89
imp 25930 89
all 25931
imp 25932 89
imp 367 25933
imp 586 25934
imp 579 25935
all 25936
all 25937
spec 637 5 4904
spec 25938 127 25939
spec 25916 17 25940
spec 25878 1 25941
mp 445 25942 4904
= 8 605
imp 25944 89
all 25945
imp 25946 89
imp 25947 2200
imp 250 25948
spec 25949 1 4904
mp 250 25950 4904
= 143 598
imp 25952 89
all 25953
imp 25954 89
imp 10999 123
imp 16393 25956
spec 140 1 4904
spec 139 127 25958
spec 25957 450 25959
mp 449 25960 4904
mp 25955 25961 4904
mp 17275 25951 25962
intro 25963
intro 25964
gen 25965
mp 457 25943 25966
= 2312 142
imp 25968 89
all 25969
imp 25970 89
imp 8775 123
imp 23825 25972
spec 139 598 25958
spec 25973 127 25974
* 647 605
s 25976
= 7 25977
imp 25978 89
all 25979
imp 25980 89
* 1 25977
+ 25982 5
= 776 25983
imp 25984 89
all 25985
imp 25986 89
imp 25987 89
imp 25981 25988
imp 25989 89
= 8 776
imp 25991 89
all 25992
imp 25993 89
imp 25990 25994
= 8 809
imp 25996 89
all 25997
imp 25998 89
imp 818 25999
all 26000
= 8 1533
imp 26002 89
all 26003
imp 26004 89
imp 25084 26005
all 26006
all 26007
spec 642 598 4904
spec 26008 450 26009
spec 26001 17 26010
spec 25995 1 26011
mp 23624 26012 4904
mp 25947 25975 26013
mp 25971 26014 4904
mp 449 25967 26015
imp 23708 25865
imp 9252 26017
all 26018
all 26019
imp 26020 89
all 26021
imp 26022 89
spec 26021 1 4904
= 5 450
imp 26025 89
= 751 605
imp 26027 89
all 26028
imp 26029 89
= 598 25197
imp 26031 89
all 26032
imp 26033 89
imp 26034 89
imp 25196 26035
imp 26036 89
= 142 25197
imp 26038 89
all 26039
imp 26040 89
imp 26041 89
imp 25196 26042
imp 26043 89
imp 26037 26044
imp 26030 26045
= 450 23678
imp 26047 89
all 26048
imp 26049 89
imp 26050 89
imp 23676 26051
imp 26052 89
imp 25895 26053
imp 1207 26054
all 26055
spec 26056 5 4904
spec 26046 1 26057
mp 769 26058 4904
* 386 1533
s 26060
= 7 26061
imp 26062 89
all 26063
imp 26064 89
* 1 26061
+ 26066 5
= 1735 26067
imp 26068 89
all 26069
imp 26070 89
imp 26071 89
imp 26065 26072
imp 26073 89
imp 26074 26037
imp 26030 26075
imp 23732 25895
imp 1207 26077
all 26078
spec 26079 5 4904
spec 26076 1 26080
mp 769 26081 4904
mp 23685 26082 4904
mp 25606 26059 26083
intro 26084
spec 23827 450 23828
spec 23273 450 23274
mp 863 26087 4904
mp 16398 26086 26088
mp 26026 26089 4904
mp 769 26085 26090
mp 25510 4904 26091
intro 26092
* 6 776
s 26094
= 184 26095
imp 26096 89
all 26097
imp 26098 89
* 1 26095
+ 26100 17
= 142 26101
imp 26102 89
all 26103
imp 26104 89
imp 26105 89
imp 26099 26106
imp 26107 89
subst 1118 5 450 4904 6225
* 859 809
s 26110
= 7 26111
imp 26112 89
all 26113
imp 26114 89
* 1 26111
+ 26116 5
= 1533 26117
imp 26118 89
all 26119
imp 26120 89
imp 26121 89
imp 26115 26122
imp 26123 89
* 1579 776
s 26125
= 7 26126
imp 26127 89
all 26128
imp 26129 89
* 1 26126
+ 26131 5
= 142 26132
imp 26133 89
all 26134
imp 26135 89
imp 26136 89
imp 26130 26137
imp 26138 89
= 648 26111
imp 26140 89
all 26141
imp 26142 89
+ 26116 142
= 1533 26144
imp 26145 89
all 26146
imp 26147 89
imp 26148 89
imp 26143 26149
imp 26150 89
* 1579 1533
s 26152
= 3330 26153
imp 26154 89
all 26155
imp 26156 89
* 1 26153
+ 26158 450
= 1735 26159
imp 26160 89
all 26161
imp 26162 89
imp 26163 89
imp 26157 26164
imp 26165 89
= 7 26153
imp 26167 89
all 26168
imp 26169 89
+ 26158 5
= 1735 26171
imp 26172 89
all 26173
imp 26174 89
imp 26175 89
imp 26170 26176
imp 26177 89
imp 26178 9838
imp 26166 26179
* 2693 1735
s 26181
= 184 26182
imp 26183 89
all 26184
imp 26185 89
* 1 26182
+ 26187 17
= 2319 26188
imp 26189 89
all 26190
imp 26191 89
imp 26192 89
imp 26186 26193
imp 26194 89
= 7 26182
imp 26196 89
all 26197
imp 26198 89
+ 26187 5
= 2319 26200
imp 26201 89
all 26202
imp 26203 89
imp 26204 89
imp 26199 26205
imp 26206 89
imp 26207 119
imp 26195 26208
all 26209
* 386 2319
s 26211
= 184 26212
imp 26213 89
all 26214
imp 26215 89
* 1 26212
+ 26217 17
= 3674 26218
imp 26219 89
all 26220
imp 26221 89
imp 26222 89
imp 26216 26223
imp 26224 89
= 7 26212
imp 26226 89
all 26227
imp 26228 89
+ 26217 5
= 3674 26230
imp 26231 89
all 26232
imp 26233 89
imp 26234 89
imp 26229 26235
imp 26236 89
imp 26237 119
imp 26225 26238
all 26239
all 26240
= 3909 548
imp 26242 89
all 26243
imp 26244 89
imp 26245 89
imp 546 26246
imp 26247 89
= 3909 703
imp 26249 89
all 26250
imp 26251 89
imp 26252 89
imp 702 26253
imp 26254 89
imp 26255 119
imp 26248 26256
all 26257
all 26258
all 26259
spec 716 809 4904
spec 26260 776 26261
spec 26241 450 26262
spec 26210 127 26263
spec 26180 1 26264
mp 26151 26265 4904
mp 26124 26266 4904
subst 26139 127 1 26267 4904
intro 26268
* 6 1533
s 26270
= 184 26271
imp 26272 89
all 26273
imp 26274 89
* 1 26271
+ 26276 17
= 1735 26277
imp 26278 89
all 26279
imp 26280 89
imp 26281 89
imp 26275 26282
imp 26283 89
refl 450
law 26285
subst 2584 450 5 26109 26286
subst 26284 5 450 26287 4904
mp 26124 26269 26288
subst 26108 450 5 26109 26289
mp 25510 4904 26290
intro 26291
mp 26026 26093 26292
intro 26293
dne 26294
intro 26295
intro 26296
gen 26297
gen 26298
mp 25806 26024 26299
intro 26300
intro 26301
mp 25828 4904 4904
intro 26303
intro 26304
mp 25830 4904 26305
intro 26306
dne 26307
mp 25828 26302 26308
intro 26309
mp 25824 4904 4904
intro 26311
intro 26312
mp 25830 4904 26313
intro 26314
dne 26315
mp 25824 26310 26316
intro 26317
mp 25831 26318 4904
mp 26023 4904 26319
intro 26320
gen 26321
mp 25833 26016 26322
intro 26323
dne 26324
mp 25809 4904 26325
intro 26326
gen 26327
mp 25785 25802 26328
intro 26329
dne 26330
mp 25783 4904 26331
intro 26332
gen 26333
mp 25728 25772 26334
intro 26335
dne 26336
intro 26337
= 25 183
imp 26339 89
all 26340
imp 26341 89
imp 201 123
imp 26342 26343
spec 139 208 25958
spec 26344 17 26345
spec 117 1 4904
mp 117 26346 26347
mp 509 26348 4904
mp 367 26338 26349
intro 26350
intro 26351
gen 26352
mp 25747 25771 26353
mp 25731 25734 26354
intro 26355
intro 26356
intro 26357
gen 26358
gen 26359
gen 26360
gen 26361
mp 750 25722 26362
intro 26363
+ 556 5
= 26365 450
imp 26366 89
all 26367
imp 26368 89
imp 26369 89
imp 702 26370
imp 26371 89
+ 556 17
= 26373 450
imp 26374 89
all 26375
imp 26376 89
imp 26377 89
imp 546 26378
imp 26379 89
= 751 25811
imp 26381 89
all 26382
imp 26383 89
* 25811 1
+ 26385 127
= 26386 598
imp 26387 89
all 26388
imp 26389 89
imp 26390 89
imp 26384 26391
imp 26392 89
= 7 25811
imp 26394 89
all 26395
imp 26396 89
+ 26385 5
= 26398 598
imp 26399 89
all 26400
imp 26401 89
imp 26402 89
imp 26397 26403
imp 26404 89
imp 26405 2107
imp 26393 26406
* 25838 1
+ 26408 17
= 26409 605
imp 26410 89
all 26411
imp 26412 89
imp 26413 89
imp 25842 26414
imp 26415 89
= 7 25838
imp 26417 89
all 26418
imp 26419 89
+ 26408 5
= 26421 605
imp 26422 89
all 26423
imp 26424 89
imp 26425 89
imp 26420 26426
imp 26427 89
imp 26428 119
imp 26416 26429
all 26430
= 673 776
imp 26432 89
all 26433
imp 26434 89
imp 26435 89
imp 672 26436
imp 26437 89
= 392 776
imp 26439 89
all 26440
imp 26441 89
imp 26442 89
imp 390 26443
imp 26444 89
imp 26445 119
imp 26438 26446
all 26447
all 26448
spec 692 142 4904
spec 26449 274 26450
spec 26431 5 26451
spec 26407 1 26452
+ 25816 5
= 598 26454
imp 26455 89
all 26456
imp 26457 89
imp 26458 89
imp 26397 26459
imp 26460 89
imp 26461 26405
* 600 1
+ 26463 5
= 26464 605
imp 26465 89
all 26466
imp 26467 89
imp 26468 89
imp 604 26469
imp 26470 89
imp 614 26471
all 26472
= 776 281
imp 26474 89
all 26475
imp 26476 89
imp 26477 89
imp 279 26478
imp 26479 89
= 406 776
imp 26481 89
all 26482
imp 26483 89
imp 26484 89
imp 279 26485
imp 26486 89
imp 26480 26487
all 26488
all 26489
spec 697 142 4904
spec 26490 127 26491
spec 26473 17 26492
spec 26462 5 26493
mp 555 26494 4904
mp 26380 26453 26495
spec 26462 1 26493
mp 710 26497 4904
mp 26372 26496 26498
intro 26499
intro 26500
gen 26501
gen 26502
gen 26503
gen 26504
gen 26505
mp 717 26364 26506
intro 26507
mp 279 4904 4904
intro 26509
intro 26510
mp 287 4904 26511
intro 26512
dne 26513
mp 279 4904 26514
mp 285 4904 4904
intro 26516
intro 26517
mp 287 4904 26518
intro 26519
dne 26520
spec 26375 1 4904
* 514 5
+ 26523 17
= 26524 1
subst 2721 142 281 4904 17401
= 26524 42
= 556 547
spec 66 275 4904
spec 26528 1 26529
refl 406
law 26531
subst 26527 405 280 26530 26532
subst 26525 281 142 26526 26533
mp 407 26522 26534
intro 26535
mp 26377 4904 26536
intro 26537
gen 26538
mp 284 26521 26539
intro 26540
dne 26541
mp 410 26515 26542
intro 26543
intro 26544
gen 26545
gen 26546
gen 26547
gen 26548
mp 698 26508 26549
intro 26550
imp 659 89
all 26552
+ 654 17
= 655 26554
= 6543 3397
imp 26556 11835
spec 17393 17 17394
spec 26557 654 26558
+ 12894 142
= 26560 1
+ 12882 127
+ 12894 127
= 26562 26563
imp 367 2107
imp 136 26565
spec 229 5 4904
spec 26566 1 26567
= 751 649
imp 26569 89
all 26570
imp 26571 89
= 648 859
imp 26573 89
all 26574
imp 26575 89
+ 1048 127
= 26577 598
+ 12882 142
= 26579 598
imp 26580 219
imp 26578 26581
imp 26576 26582
= 3330 1579
imp 26584 89
all 26585
imp 26586 89
+ 1211 142
= 26588 605
* 859 1
+ 26590 450
= 26591 605
imp 26592 219
imp 26589 26593
imp 26587 26594
all 26595
= 7551 2693
imp 26597 89
all 26598
imp 26599 89
+ 1580 450
= 26601 776
* 1579 1
+ 26603 17
= 26604 776
imp 26605 219
imp 26602 26606
imp 26600 26607
all 26608
all 26609
= 648 3479
imp 26611 89
all 26612
imp 26613 89
+ 2694 127
= 26615 809
* 2693 1
+ 26617 17
= 26618 809
imp 26619 219
imp 26616 26620
imp 26614 26621
all 26622
all 26623
all 26624
all 17324
spec 667 450 4904
spec 26626 142 26627
spec 26625 17 26628
spec 26610 127 26629
spec 26596 1 26630
spec 26583 5 26631
mp 26572 26632 4904
mp 659 26633 4904
mp 656 26634 4904
mp 123 26568 26635
= 3330 859
imp 26637 89
all 26638
imp 26639 89
= 26560 598
= 26562 598
imp 26642 367
imp 26641 26643
imp 26640 26644
= 7551 1579
imp 26646 89
all 26647
imp 26648 89
+ 1211 450
= 26650 605
+ 26590 142
= 26652 605
imp 26653 219
imp 26651 26654
imp 26649 26655
all 26656
= 4918 2693
imp 26658 89
all 26659
imp 26660 89
+ 1580 598
= 26662 776
imp 26663 26606
imp 26661 26664
all 26665
all 26666
spec 26625 127 26628
spec 26667 17 26668
spec 26657 5 26669
spec 26645 1 26670
mp 653 26671 4904
mp 656 26672 4904
mp 659 26673 4904
mp 219 26636 26674
subst 1118 5 1 26675 6225
subst 6229 1 5 26676 6467
refl 26554
law 26678
subst 26564 5 1 26677 26679
= 1 26577
refl 658
law 26682
subst 26681 658 450 4904 26683
subst 5446 658 26554 26680 26684
subst 26561 450 26554 26685 4904
mp 26555 26559 26686
mp 9837 4904 26687
intro 26688
gen 26689
mp 26553 4904 26690
intro 26691
dne 26692
mp 37 4904 26693
intro 26694
gen 26695
mp 676 4904 26696
intro 26697
dne 26698
intro 26699
mp 684 4904 4904
intro 26701
intro 26702
mp 686 4904 26703
intro 26704
dne 26705
mp 684 26700 26706
intro 26707
mp 390 4904 4904
intro 26709
intro 26710
mp 686 4904 26711
intro 26712
dne 26713
mp 390 26708 26714
intro 26715
mp 687 26716 4904
intro 26717
mp 677 4904 4904
intro 26719
intro 26720
mp 679 4904 26721
intro 26722
dne 26723
mp 677 26718 26724
intro 26725
intro 19418
intro 26727
mp 679 4904 26728
intro 26729
dne 26730
mp 672 26726 26731
intro 26732
mp 680 26733 4904
intro 26734
intro 26735
gen 26736
gen 26737
gen 26738
gen 26739
mp 693 26551 26740
intro 26741
s 26560
+ 26743 1
= 26744 26560
imp 26745 89
all 26746
imp 26747 89
spec 196 655 4904
+ 26577 1
= 26750 26560
imp 26751 89
all 26752
imp 26753 89
= 26744 26577
imp 26755 89
all 26756
imp 26757 89
+ 13437 450
s 26759
+ 26760 1
+ 24442 142
= 26761 26762
imp 26763 89
all 26764
imp 26765 89
+ 26762 1
= 26767 5
imp 26768 89
all 26769
imp 26770 89
= 26761 5
imp 26772 89
all 26773
imp 26774 89
imp 26771 26775
imp 26766 26776
* 1579 142
+ 26778 598
s 26779
+ 26780 1
= 26781 17
imp 26782 89
all 26783
imp 26784 89
= 26781 5
imp 26786 89
all 26787
imp 26788 89
imp 123 26789
imp 26785 26790
all 26791
s 655
spec 140 26793 4904
spec 26792 658 26794
spec 26777 655 26795
+ 12894 649
+ 26797 1
= 26798 26577
imp 26799 89
all 26800
imp 26801 89
= 26744 26797
imp 26803 89
all 26804
imp 26805 89
+ 13437 859
= 26761 26807
imp 26808 89
all 26809
imp 26810 89
+ 26807 1
= 26812 5
imp 26813 89
all 26814
imp 26815 89
imp 26816 26775
imp 26811 26817
+ 654 647
spec 26792 26819 26794
spec 26818 658 26820
+ 12894 647
+ 26822 1
= 26823 26797
imp 26824 89
all 26825
imp 26826 89
= 26744 26822
imp 26828 89
all 26829
imp 26830 89
+ 13437 649
= 26761 26832
imp 26833 89
all 26834
imp 26835 89
+ 26832 1
= 26837 5
imp 26838 89
all 26839
imp 26840 89
imp 26841 26775
imp 26836 26842
+ 654 386
spec 26792 26844 26794
spec 26843 26819 26845
= 26793 26844
= 26743 1
imp 26848 26775
spec 125 26793 4904
spec 26849 26844 26850
= 1 26822
addS 654 127
law 26853
refl 26844
law 26855
subst 26852 26844 26793 26854 26856
mp 26847 26851 26857
mp 26831 26846 26858
+ 12894 1
= 26860 12894
imp 26861 89
all 26862
imp 26863 89
+ 13437 1
= 26865 13437
imp 26866 89
all 26867
imp 26868 89
+ 13437 5
= 26837 26870
imp 26871 89
all 26872
imp 26873 89
imp 17457 26874
imp 26869 26875
+ 26778 1
= 26877 26778
imp 26878 89
all 26879
imp 26880 89
+ 26778 17
+ 26882 1
+ 26778 5
= 26883 26884
imp 26885 89
all 26886
imp 26887 89
imp 123 26888
imp 26881 26889
all 26890
+ 23993 1
= 26892 127
imp 26893 89
all 26894
imp 26895 89
+ 23993 17
+ 26897 1
= 26898 150
imp 26899 89
all 26900
imp 26901 89
imp 123 26902
imp 26896 26903
all 26904
all 26905
spec 159 654 4904
spec 26906 654 26907
spec 26891 386 26908
spec 26876 647 26909
spec 107 654 4904
mp 26864 26910 26911
mp 653 26912 4904
mp 26827 26859 26913
mp 26806 26821 26914
+ 1048 1
= 26916 26577
imp 26917 89
all 26918
imp 26919 89
= 26798 1048
imp 26921 89
all 26922
imp 26923 89
= 26812 24442
imp 26925 89
all 26926
imp 26927 89
= 24443 5
imp 26929 89
all 26930
imp 26931 89
imp 26932 26816
imp 26928 26933
+ 26778 1579
+ 26935 1
= 26936 17
imp 26937 89
all 26938
imp 26939 89
= 26936 5
imp 26941 89
all 26942
imp 26943 89
imp 123 26944
imp 26940 26945
all 26946
spec 140 26819 4904
spec 26947 657 26948
spec 26934 658 26949
* 649 183
+ 26951 1
= 26952 1048
imp 26953 89
all 26954
imp 26955 89
= 26798 26951
imp 26957 89
all 26958
imp 26959 89
* 859 386
= 26812 26961
imp 26962 89
all 26963
imp 26964 89
+ 26961 1
= 26966 5
imp 26967 89
all 26968
imp 26969 89
imp 26970 26816
imp 26965 26971
* 647 6
spec 26947 26973 26948
spec 26972 657 26974
= 26819 26973
= 26797 1
imp 26977 26816
spec 125 26819 4904
spec 26978 26973 26979
= 1 26951
mulS 647 5
law 26982
refl 26973
law 26984
subst 26981 26973 26819 26983 26985
mp 26976 26980 26986
mp 26960 26975 26987
= 26966 1211
imp 26989 89
all 26990
imp 26991 89
imp 10910 26992
imp 9998 26993
= 4918 1579
imp 26995 89
all 26996
imp 26997 89
= 24451 1580
imp 26999 89
all 27000
imp 27001 89
imp 123 27002
imp 26998 27003
all 27004
= 4975 127
imp 27006 89
all 27007
imp 27008 89
* 2693 17
+ 27010 1
= 27011 163
imp 27012 89
all 27013
imp 27014 89
imp 123 27015
imp 27009 27016
all 27017
all 27018
spec 172 647 4904
spec 27019 647 27020
spec 27005 6 27021
spec 26994 1 27022
mp 9994 27023 10019
mp 201 27024 4904
mp 26956 26988 27025
mp 26924 26950 27026
= 658 658
spec 26918 17 4904
mp 27028 27029 26683
intro 27030
mp 26920 27027 27031
mp 26802 26915 27032
mp 26758 26796 27033
= 658 655
= 26577 1
imp 27036 26771
spec 125 658 4904
spec 27037 655 27038
= 1 26560
refl 655
law 27041
subst 27040 655 450 4904 27042
subst 27036 450 655 27043 4904
mp 27035 27039 27044
mp 26754 27034 27045
mp 26748 26749 27046
intro 27047
imp 219 89
spec 645 1 4904
spec 644 5 27050
mp 27049 27051 4904
mp 201 27048 27052
intro 27053
dne 27054
intro 27055
intro 27056
intro 27057
gen 27058
gen 27059
gen 27060
gen 27061
gen 27062
gen 27063
mp 668 26742 27064
intro 27065
imp 6229 89
spec 225 1 4904
spec 224 5 27068
mp 219 27069 19132
imp 2107 136
spec 125 5 4904
spec 27071 1 27072
subst 6229 1 5 4904 6467
mp 119 27073 27074
mp 123 4904 27075
intro 27076
mp 27067 27070 27077
intro 27078
gen 27079
gen 27080
mp 646 27066 27081
intro 27082
+ 5 280
= 27084 142
spec 16391 280 4904
* 5 514
+ 17 27087
= 27088 1
spec 16913 280 16914
subst 27089 281 142 26526 27090
mp 27085 27086 27091
intro 27092
mp 16393 4904 27093
intro 27094
gen 27095
mp 284 26521 27096
intro 27097
dne 27098
intro 27099
gen 27100
gen 27101
gen 27102
gen 27103
mp 643 27083 27104
intro 27105
s 17348
* 27107 1
* 25811 17
s 27109
= 27108 27110
imp 27111 89
all 27112
imp 27113 89
imp 2060 27114
all 27115
imp 27116 89
all 27117
imp 219 454
imp 250 27119
all 27120
* 6 598
s 27122
* 27123 1
* 23611 17
s 27125
= 27124 27126
imp 27127 89
all 27128
imp 27129 89
imp 509 27130
all 27131
imp 27132 89
all 27133
imp 27134 89
imp 27121 27135
imp 445 27136
spec 528 17 4904
spec 27137 5 27138
mp 579 27139 4904
mp 586 27140 4904
+ 25816 127
= 5 27142
imp 27143 89
all 27144
imp 27145 89
imp 27146 89
imp 26384 27147
imp 27148 89
imp 785 25510
imp 769 27150
all 27151
all 27152
imp 27153 89
imp 27149 27154
imp 27155 89
imp 27156 89
all 27157
imp 27158 89
s 26523
* 513 450
+ 27161 17
* 27160 27162
+ 450 27163
= 27164 548
imp 27165 89
all 27166
imp 27167 89
imp 27168 89
imp 546 27169
imp 27170 89
* 25838 127
s 27172
* 25837 605
+ 27174 142
* 27173 27175
+ 605 27176
= 27177 607
imp 27178 89
all 27179
imp 27180 89
imp 27181 89
imp 604 27182
imp 27183 89
imp 614 27184
imp 597 27185
all 27186
all 27187
imp 27188 89
imp 27171 27189
imp 27190 89
s 405
* 274 142
+ 27193 5
* 27192 27194
+ 142 27195
spec 27157 27196 4904
= 25 513
imp 27198 89
all 27199
imp 27200 89
imp 136 23272
spec 190 5 4904
spec 27202 274 27203
= 143 513
imp 27205 89
all 27206
imp 27207 89
imp 10999 136
imp 17263 27209
imp 123 721
imp 1612 27211
all 27212
spec 140 5 4904
spec 27213 127 27214
spec 27210 274 27215
mp 16307 27216 4904
+ 23514 1
= 27218 513
imp 27219 89
all 27220
imp 27221 89
= 143 23514
imp 27223 89
all 27224
imp 27225 89
* 51 450
= 1627 27227
imp 27228 89
all 27229
imp 27230 89
+ 27227 1
= 27232 5
imp 27233 89
all 27234
imp 27235 89
imp 27236 10999
imp 27231 27237
imp 123 17271
imp 19564 27239
all 27240
spec 140 127 4904
spec 27241 13564 27242
spec 27238 274 27243
= 127 13564
spec 19003 13564 19004
= 1 23514
spec 56 127 4904
refl 13564
law 27249
subst 27247 13564 127 27248 27250
mp 27245 27246 27251
mp 27226 27244 27252
= 143 142
imp 27254 89
all 27255
imp 27256 89
= 27232 654
imp 27258 89
all 27259
imp 27260 89
imp 10999 27261
imp 13038 27262
+ 11301 1
= 27264 1048
imp 27265 89
all 27266
imp 27267 89
imp 123 27268
imp 10081 27269
all 27270
= 27264 163
imp 27272 89
all 27273
imp 27274 89
imp 123 27275
imp 579 27276
all 27277
all 27278
spec 172 51 4904
spec 27279 183 27280
spec 27271 127 27281
spec 27263 127 27282
mp 13034 27283 13047
spec 107 127 4904
mp 27257 27284 27285
mp 27222 27253 27286
mp 27208 27217 27287
mp 27201 27204 27288
mp 546 4904 27289
* 1 27194
+ 27291 142
* 27292 275
+ 27293 5
= 27196 27294
spec 27166 27292 4904
s 556
* 27297 27162
+ 450 27298
* 1 27162
+ 27300 450
* 27301 514
+ 27302 17
= 27299 27303
s 26385
* 25810 598
+ 27306 5
* 27305 27307
+ 598 27308
* 1 27307
+ 27310 598
* 27311 25811
+ 27312 5
= 27309 27313
all 27314
s 26408
* 25837 17
+ 27317 5
* 27316 27318
+ 17 27319
* 1 27318
+ 27321 17
* 27322 25838
+ 27323 5
= 27320 27324
all 27325
all 27326
spec 541 274 4904
spec 27327 142 27328
spec 27315 5 27329
spec 27304 1 27330
mp 27295 27296 27331
intro 27332
mp 27168 27290 27333
intro 27334
mp 27171 4904 27335
= 26463 27176
imp 27337 89
all 27338
imp 27339 89
* 25059 1
= 27341 5
imp 27342 89
all 27343
imp 27344 89
+ 776 5
= 27346 25096
imp 27347 89
all 27348
imp 27349 89
imp 27350 89
imp 25095 27351
imp 27352 89
imp 27345 27353
imp 25103 27354
+ 27306 127
* 27110 27356
= 184 25105
imp 27358 89
all 27359
imp 27360 89
+ 25110 17
= 809 27362
imp 27363 89
all 27364
imp 27365 89
imp 27366 89
imp 27361 27367
imp 27368 89
* 25105 1
= 27370 5
imp 27371 89
all 27372
imp 27373 89
+ 809 5
= 27375 27362
imp 27376 89
all 27377
imp 27378 89
imp 27379 89
imp 27361 27380
imp 27381 89
imp 27374 27382
imp 27369 27383
all 27384
= 184 25614
imp 27386 89
all 27387
imp 27388 89
+ 25619 17
= 1533 27390
imp 27391 89
all 27392
imp 27393 89
imp 27394 89
imp 27389 27395
imp 27396 89
* 25614 1
= 27398 5
imp 27399 89
all 27400
imp 27401 89
+ 1533 5
= 27403 27390
imp 27404 89
all 27405
imp 27406 89
imp 27407 89
imp 27389 27408
imp 27409 89
imp 27402 27410
imp 27397 27411
all 27412
all 27413
= 1735 548
imp 27415 89
all 27416
imp 27417 89
imp 27418 89
imp 546 27419
imp 27420 89
+ 1735 5
= 27422 548
imp 27423 89
all 27424
imp 27425 89
imp 27426 89
imp 546 27427
imp 27428 89
imp 560 27429
imp 27421 27430
all 27431
all 27432
all 27433
spec 574 598 4904
spec 27434 450 27435
spec 27414 5 27436
spec 27385 1 27437
spec 27355 27357 27438
mp 614 27439 4904
= 26463 27173
imp 27441 89
all 27442
imp 27443 89
* 859 605
s 27445
* 27446 142
s 27447
= 27341 27448
imp 27449 89
all 27450
imp 27451 89
* 27448 5
= 27341 27453
imp 27454 89
all 27455
imp 27456 89
imp 27452 27457
= 27370 17
imp 27459 89
all 27460
imp 27461 89
= 27370 69
imp 27463 89
all 27464
imp 27465 89
imp 27462 27466
all 27467
spec 352 27107 4904
spec 27468 27110 27469
spec 27458 27356 27470
* 6 605
s 27472
* 27473 1
= 27474 27448
imp 27475 89
all 27476
imp 27477 89
imp 16842 27478
spec 27479 5 4904
mp 597 27480 4904
mp 27444 27471 27481
mp 27340 27440 27482
intro 27483
intro 27484
gen 27485
gen 27486
mp 27188 27336 27487
intro 27488
mp 27191 27197 27489
intro 27490
mp 27159 4904 27491
intro 27492
gen 27493
mp 27118 27141 27494
intro 27495
dne 27496
intro 27497
intro 27498
intro 27499
gen 27500
gen 27501
gen 27502
gen 27503
mp 638 27106 27504
intro 27505
mp 546 4904 4904
intro 27507
intro 27508
mp 554 4904 27509
intro 27510
dne 27511
mp 546 4904 27512
mp 552 4904 4904
intro 27514
intro 27515
mp 554 4904 27516
intro 27517
dne 27518
= 7447 27142
imp 27520 89
all 27521
imp 27522 89
= 26385 17
imp 27524 89
all 27525
+ 25843 142
= 7449 27527
imp 27528 89
all 27529
imp 27530 89
* 8 25811
+ 27532 127
= 7447 27533
spec 27529 8 4904
* 18 25838
+ 27536 142
= 3397 27537
* 5 25811
+ 27539 127
refl 598
law 27541
subst 2303 598 27540 4904 27542
* 17 25838
+ 27544 142
+ 27545 1
= 27546 27537
* 25838 5
= 1 27548
refl 26385
law 27550
subst 27549 26385 17 4904 27551
subst 1238 17 26385 27552 12903
+ 27545 27548
= 27554 1
* 1 16011
* 5 16011
+ 905 127
+ 27557 27558
+ 5 27559
+ 9306 27560
+ 27556 27561
+ 1 27562
= 1 27537
= 27537 1
+ 27557 905
+ 5 27566
+ 9306 27567
+ 27556 27568
+ 1 27569
+ 27570 127
* 5 5009
* 17 5009
+ 27573 7165
+ 17 27574
+ 1314 27575
+ 27572 27576
+ 5 27577
+ 27578 142
= 27579 1
+ 27569 127
+ 1 27581
+ 27577 142
+ 5 27583
= 27584 8
= 27583 1
+ 27568 127
+ 27556 27587
+ 27576 142
+ 27572 27589
+ 27572 1
= 27590 27591
= 27589 1
+ 27567 127
+ 9306 27594
+ 27575 142
+ 1314 27596
+ 1314 1
= 27597 27598
= 27596 1
+ 27566 127
+ 5 27601
+ 27574 142
+ 17 27603
= 27604 25
+ 27574 1
+ 7165 1
+ 27573 27607
= 27606 27608
* 127 5022
+ 27610 5
+ 27611 1
+ 27610 8
= 27612 27613
all 27614
spec 23 27557 4904
spec 27615 905 27616
spec 27609 127 27617
refl 27602
law 27619
subst 27605 27601 27559 27618 27620
+ 27575 1
+ 17 27606
= 27622 27623
+ 127 8
= 174 27625
all 27626
spec 23 5 4904
spec 27627 27566 27628
spec 27624 127 27629
subst 27600 27602 27560 27621 27630
refl 27595
law 27632
subst 27599 27594 27560 27631 27633
+ 27576 1
+ 1314 27622
= 27635 27636
+ 18178 5
+ 27638 1
+ 18178 8
= 27639 27640
all 27641
spec 23 9306 4904
spec 27642 27567 27643
spec 27637 127 27644
subst 27593 27595 27561 27634 27645
refl 27588
law 27647
subst 27592 27587 27561 27646 27648
+ 27577 1
+ 27572 27635
= 27650 27651
* 17 5022
+ 27653 5
+ 27654 1
+ 27653 8
= 27655 27656
all 27657
spec 23 27556 4904
spec 27658 27568 27659
spec 27652 127 27660
subst 27586 27588 27562 27649 27661
refl 27582
law 27663
subst 27585 27581 27562 27662 27664
+ 27578 1
+ 5 27650
= 27666 27667
spec 23 1 4904
spec 22 27569 27669
spec 27668 127 27670
subst 27580 27582 27563 27665 27671
= 27537 6543
= 27536 1
+ 16011 450
+ 51 27675
* 13 27676
+ 5009 598
+ 51 27678
* 18850 27679
= 27680 1
+ 27556 9306
+ 1 27682
+ 27683 27567
+ 27572 1314
+ 5 27685
+ 27686 27575
= 27687 1
+ 27682 27567
+ 1 27689
+ 27685 27575
+ 5 27691
= 27692 8
+ 27685 1
+ 27572 27598
= 27694 27695
spec 27658 9306 27659
spec 27696 27567 27697
refl 27690
law 27699
subst 27693 27689 27569 27698 27700
+ 27686 1
+ 5 27694
= 27702 27703
spec 22 27682 27669
spec 27704 27567 27705
subst 27688 27690 27570 27701 27706
* 1 27676
* 5 27676
+ 27708 27709
* 5 27679
* 17 27679
+ 27711 27712
= 27713 1
+ 27683 27709
+ 27686 27712
= 27716 27702
= 27712 1
* 5 51
* 5 27675
+ 27719 27720
* 17 27678
+ 7235 27722
= 27723 1
+ 5 27720
+ 17 27722
= 27726 25
+ 5009 1
* 17 27728
+ 27573 70
= 27729 27730
* 127 8
+ 163 341
= 27732 27733
all 27734
spec 74 5 4904
spec 27735 16011 27736
spec 27731 450 27737
refl 27725
law 27739
subst 27727 27720 27566 27738 27740
+ 1 27722
= 27723 27742
refl 27721
law 27744
subst 27743 27719 5 21340 27745
subst 27724 27725 27567 27741 27746
* 17 246
+ 7235 70
= 27748 27749
spec 27735 51 27736
spec 27750 27675 27751
subst 27718 27721 27567 27747 27752
refl 27715
law 27754
subst 27717 27709 27567 27753 27755
+ 1 27712
= 27713 27757
= 27711 1
* 1 27675
+ 52 27760
* 5 27678
+ 27719 27762
= 27763 1
+ 1 27760
+ 5 27762
= 27766 8
* 5 27728
+ 27572 59
= 27768 27769
spec 74 1 4904
spec 73 16011 27771
spec 27770 450 27772
refl 27765
law 27774
subst 27767 27760 27682 27773 27775
+ 1 27762
= 27763 27777
spec 53 1 4904
refl 27761
law 27780
subst 27778 52 1 27779 27781
subst 27764 27765 27683 27776 27782
* 5 246
+ 27719 59
= 27784 27785
spec 73 51 27771
spec 27786 27675 27787
subst 27759 27761 27683 27783 27788
refl 27710
law 27790
subst 27758 27708 27683 27789 27791
subst 27714 27715 27684 27756 27792
* 18850 1
+ 59 70
= 27794 27795
spec 80 1 4904
spec 79 5 27797
spec 27796 27676 27798
subst 27681 27710 27684 27793 27799
subst 27681 27684 27570 27707 27800
* 13 25811
* 18850 25838
= 27803 27794
= 25838 1
+ 27675 51
+ 27678 51
= 27807 1
+ 16011 10772
+ 5009 246
+ 51 27728
= 27810 27811
+ 5022 8
+ 5 10716
= 27813 27814
all 27815
spec 34 16011 4904
spec 27816 51 27817
spec 27812 450 27818
+ 16011 6493
+ 5009 5003
= 27821 27728
spec 18520 51 18521
refl 27820
law 27824
subst 27822 6493 10772 27823 27825
+ 27678 1
+ 5009 1727
= 27827 27828
+ 5022 5
+ 27830 1
= 27831 27813
all 27832
spec 23 16011 4904
spec 27833 450 27834
spec 27829 51 27835
subst 27808 27820 27809 27826 27836
subst 27808 27809 27676 27819 27837
s 27675
= 1 27807
+ 27675 0
s 27841
+ 27678 0
s 27843
= 27844 208
add0 27675
law 27846
refl 27842
law 27848
subst 27845 27841 27675 27847 27849
addS 27675 0
law 27851
subst 27808 27842 27839 27850 27852
refl 27806
law 27854
subst 27840 27806 27839 27853 27855
= 25838 208
= 25837 1
* 6480 450
* 10772 598
= 27860 1
+ 450 16011
spec 18520 16011 18521
+ 27227 16011
+ 7263 5009
+ 1 5009
= 27865 27866
spec 56 450 4904
refl 27864
law 27869
subst 27867 27227 450 27868 27870
* 10772 1
+ 55 1566
= 27872 27873
spec 7303 142 7304
spec 27874 450 27875
subst 27861 27864 27862 27871 27876
subst 27861 27862 27675 27863 27877
= 25837 8272
refl 25810
law 27880
subst 27879 647 6480 10817 27881
subst 27858 27859 27675 27878 27882
refl 25811
law 27884
subst 27857 25810 27675 27883 27885
subst 27805 27839 27806 27856 27886
subst 27805 27806 27676 27838 27887
refl 27802
law 27889
subst 27804 25811 27676 27888 27890
= 27536 25843
refl 27532
law 27893
subst 27892 8 13 18868 27894
subst 27674 27802 27677 27891 27895
subst 27674 27677 27570 27801 27896
refl 27533
law 27898
subst 27673 27532 27570 27897 27899
subst 27565 27571 27563 27672 27900
subst 27564 27533 27563 27901 27899
+ 27560 27683
+ 7165 142
+ 27573 27904
+ 17 27905
+ 27906 27686
= 27907 1
+ 9306 27559
+ 27556 27909
+ 1 27910
+ 5 27911
+ 1314 27905
+ 27572 27913
+ 5 27914
+ 17 27915
= 27916 1
+ 5 27910
+ 1 27918
+ 17 27914
+ 5 27920
= 27921 8
= 27920 1
+ 5 27909
+ 27556 27924
+ 17 27913
+ 27572 27926
= 27927 27591
+ 17 27598
+ 1314 25
= 27929 27930
+ 5 128
= 27625 27932
all 27933
spec 34 5 4904
spec 27934 9306 27935
spec 27931 27559 27936
refl 27925
law 27938
subst 27928 27924 27561 27937 27939
+ 17 27591
+ 27572 25
= 27941 27942
spec 27934 27556 27935
spec 27943 27909 27944
subst 27923 27925 27562 27940 27945
refl 27919
law 27947
subst 27922 27918 27562 27946 27948
spec 27934 1 27935
spec 32 27910 27950
subst 27917 27919 27563 27949 27951
+ 27559 27683
+ 5 27953
+ 27905 27686
+ 17 27955
= 27956 25
= 27955 1
+ 9306 27558
+ 27556 27959
+ 1 27960
+ 27557 27961
+ 1314 27904
+ 27572 27963
+ 5 27964
+ 27573 27965
= 27966 1
+ 27557 27960
+ 1 27968
+ 27573 27964
+ 5 27970
= 27971 8
= 27970 1
+ 27557 27959
+ 27556 27974
+ 27573 27963
+ 27572 27976
= 27977 27591
+ 27573 27598
+ 27573 1
+ 1314 27980
= 27979 27981
+ 27610 1
+ 5 27983
= 27613 27984
all 27985
spec 34 27557 4904
spec 27986 9306 27987
spec 27982 27558 27988
refl 27975
law 27990
subst 27978 27974 27909 27989 27991
+ 27573 27591
+ 27572 27980
= 27993 27994
spec 27986 27556 27987
spec 27995 27959 27996
subst 27973 27975 27910 27992 27997
refl 27969
law 27999
subst 27972 27968 27910 27998 28000
+ 27573 8
+ 5 27980
= 28002 28003
spec 27986 1 27987
spec 28004 27960 28005
subst 27967 27969 27911 28001 28006
+ 27558 27683
+ 27557 28008
+ 27904 27686
+ 27573 28010
= 28011 27980
= 28010 1
+ 9306 127
+ 27556 28014
+ 1 28015
+ 905 28016
+ 1314 142
+ 27572 28018
+ 5 28019
+ 7165 28020
= 28021 1
+ 905 28015
+ 1 28023
+ 7165 28019
+ 5 28025
= 28026 8
= 28025 1
+ 905 28014
+ 27556 28029
+ 7165 28018
+ 27572 28031
= 28032 27591
+ 7165 27598
+ 1314 27607
= 28034 28035
+ 7179 8
+ 5 7371
= 28037 28038
all 28039
spec 34 905 4904
spec 28040 9306 28041
spec 28036 127 28042
refl 28030
law 28044
subst 28033 28029 27959 28043 28045
+ 7165 27591
+ 27572 27607
= 28047 28048
spec 28040 27556 28041
spec 28049 28014 28050
subst 28028 28030 27960 28046 28051
refl 28024
law 28053
subst 28027 28023 27960 28052 28054
+ 7165 8
+ 5 27607
= 28056 28057
spec 28040 1 28041
spec 28058 28015 28059
subst 28022 28024 27961 28055 28060
+ 127 27683
+ 905 28062
+ 142 27686
+ 7165 28064
= 28065 27607
= 28064 1
+ 127 27682
+ 1 28068
+ 142 27685
+ 5 28070
= 28071 8
= 28070 1
+ 127 9306
+ 27556 28074
+ 142 1314
+ 27572 28076
= 28077 27591
spec 6544 9306 6545
refl 28075
law 28080
subst 28078 28074 28014 28079 28081
+ 142 27591
+ 27572 143
= 28083 28084
spec 6488 27556 6489
spec 28085 9306 28086
subst 28073 28075 28015 28082 28087
refl 28069
law 28089
subst 28072 28068 28015 28088 28090
spec 6488 1 6489
spec 7358 27682 28092
subst 28067 28069 28016 28091 28093
refl 28063
law 28095
subst 28066 28062 28016 28094 28096
+ 27904 1
+ 7165 143
= 28098 28099
+ 7179 5
+ 28101 1
= 28102 28037
all 28103
spec 23 905 4904
spec 28104 127 28105
spec 28100 27683 28106
subst 28013 28063 28017 28097 28107
subst 28013 28017 27961 28061 28108
refl 28009
law 28110
subst 28012 28008 27961 28109 28111
+ 27905 1
+ 27573 28098
= 28113 28114
spec 27615 27558 27616
spec 28115 27683 28116
subst 27958 28009 27962 28112 28117
subst 27958 27962 27911 28007 28118
refl 27954
law 28120
subst 27957 27953 27911 28119 28121
+ 27906 1
+ 17 28113
= 28123 28124
spec 27627 27559 27628
spec 28125 27683 28126
subst 27908 27954 27912 28122 28127
subst 27908 27912 27563 27952 28128
+ 27560 26385
+ 27906 27548
= 28131 28123
= 27548 1
* 27676 1
* 27679 5
= 28135 1
* 27675 1
+ 55 28137
* 27678 5
+ 255 28139
= 28140 1
+ 1 28137
+ 5 28139
= 28143 8
= 28139 1
+ 20881 1566
* 5009 5
+ 28147 16085
= 28148 1
+ 27556 1566
+ 27572 16085
= 28151 27591
= 1778 8272
spec 66 450 4904
spec 28153 1 28154
refl 28150
law 28156
subst 28152 1566 9306 28155 28157
= 28148 19152
= 28147 1
* 142 9306
* 450 1314
= 28162 1
* 3261 450
* 905 1
* 5 1566
= 28165 28166
spec 85 142 9048
spec 28167 450 28168
* 1087 450
* 1966 598
= 28171 8272
spec 20851 1 20852
refl 28170
law 28174
subst 28172 1087 3261 28173 28175
= 1 28171
spec 22301 1 22302
spec 15309 450 28178
subst 28177 28170 28161 28179 28175
subst 28163 28170 28164 28176 28180
subst 28163 28164 27556 28169 28181
* 450 16085
= 28183 1566
refl 20882
law 28185
subst 28184 1566 9306 28155 28186
* 5009 1
* 450 1778
= 28188 28189
spec 22301 450 22302
spec 28190 1 28191
subst 28160 20882 28161 28187 28192
subst 28160 28161 27556 28182 28193
refl 28146
law 28195
subst 28159 20881 27556 28194 28196
subst 28149 28150 27682 28158 28197
* 27678 1
+ 28188 1778
= 28199 28200
* 27830 1
* 5022 1
+ 28203 59
= 28202 28204
all 28205
spec 80 16011 4904
spec 28206 450 28207
spec 28201 1 28208
subst 28145 28146 27682 28198 28209
refl 28142
law 28211
subst 28144 28137 27682 28210 28212
+ 1 28139
= 28140 28214
refl 28138
law 28216
subst 28215 55 1 7922 28217
subst 28141 28142 27683 28213 28218
* 27679 1
+ 55 28199
= 28220 28221
spec 7303 27675 7304
spec 28222 1 28223
subst 28136 28138 27683 28219 28224
= 27548 64
subst 28226 25811 27676 27888 27551
subst 28133 28134 27683 28225 28227
refl 28130
law 28229
subst 28132 26385 27683 28228 28230
+ 1 27548
= 27554 28232
= 27545 1
= 27545 6543
= 27544 1
= 27544 70
refl 27539
law 28238
subst 28237 25811 27676 27888 28239
subst 28236 27709 27567 27753 28240
refl 27540
law 28242
subst 28235 27539 27567 28241 28243
subst 28234 27594 27560 27631 28244
+ 27540 26385
refl 28246
law 28247
subst 28233 27540 27560 28245 28248
subst 27555 28130 27903 28231 28249
subst 27555 27903 27563 28129 28250
subst 27555 27563 27533 27902 28251
subst 27547 26385 17 27553 28252
subst 27538 27540 598 27543 28253
mp 27534 27535 28254
intro 28255
mp 27531 4904 28256
intro 28257
gen 28258
mp 27526 4904 28259
intro 28260
dne 28261
mp 27523 4904 28262
intro 28263
gen 28264
mp 551 27519 28265
intro 28266
dne 28267
mp 565 27513 28268
intro 28269
intro 28270
intro 28271
gen 28272
gen 28273
gen 28274
gen 28275
gen 28276
mp 575 27506 28277
intro 28278
* 752 2093
+ 127 28280
= 28281 1
* 127 127
* 17 28283
* 1 28284
+ 17 2220
+ 5 28286
+ 28285 28287
+ 15260 28288
+ 9042 28289
+ 64 28290
* 5 2093
+ 28292 127
* 28293 647
+ 28294 17
= 1 28295
= 28295 1
+ 28285 28286
+ 15260 28298
+ 9042 28299
+ 64 28300
+ 28301 5
* 5 2215
* 142 142
* 127 28304
* 5 28305
+ 127 7923
+ 28306 28307
+ 15262 28308
+ 28303 28309
+ 9031 28310
+ 28311 17
= 28312 1
+ 28300 5
+ 64 28314
+ 28310 17
+ 9031 28316
+ 9031 1
= 28317 28318
= 28316 1
+ 28299 5
+ 9042 28321
+ 28309 17
+ 28303 28323
+ 28303 1
= 28324 28325
= 28323 1
+ 28298 5
+ 15260 28328
+ 28308 17
+ 15262 28330
+ 15262 1
= 28331 28332
= 28330 1
+ 28286 5
+ 28285 28335
+ 28307 17
+ 28306 28337
+ 28306 1
= 28338 28339
= 28337 1
+ 5 2220
+ 17 28342
+ 127 25
+ 17 128
= 28344 28345
spec 7359 5 7360
spec 28346 2220 28347
+ 2220 5
+ 17 28349
+ 7923 17
+ 127 28351
= 28352 128
+ 7923 1
+ 1 7923
= 28354 28355
spec 15 2220 4904
spec 28356 5 28357
refl 28350
law 28359
subst 28353 28349 28342 28358 28360
+ 28307 1
+ 127 28354
= 28362 28363
spec 7410 2220 7411
spec 28364 5 28365
subst 28341 28350 28343 28361 28366
subst 28341 28343 28287 28348 28367
refl 28336
law 28369
subst 28340 28335 28287 28368 28370
+ 28308 1
+ 28306 28362
= 28372 28373
* 450 450
* 142 28375
* 17 28376
+ 28377 5
+ 28378 1
+ 28377 8
= 28379 28380
all 28381
spec 23 28285 4904
spec 28382 28286 28383
spec 28374 5 28384
subst 28334 28336 28288 28371 28385
refl 28329
law 28387
subst 28333 28328 28288 28386 28388
+ 28309 1
+ 15262 28372
= 28390 28391
* 17 16011
+ 28393 5
+ 28394 1
+ 28393 8
= 28395 28396
all 28397
spec 23 15260 4904
spec 28398 28298 28399
spec 28392 5 28400
subst 28327 28329 28289 28389 28401
refl 28322
law 28403
subst 28326 28321 28289 28402 28404
+ 28310 1
+ 28303 28390
= 28406 28407
* 17 986
+ 28409 5
+ 28410 1
+ 28409 8
= 28411 28412
all 28413
spec 23 9042 4904
spec 28414 28299 28415
spec 28408 5 28416
subst 28320 28322 28290 28405 28417
refl 28315
law 28419
subst 28319 28314 28290 28418 28420
+ 28311 1
+ 9031 28406
= 28422 28423
+ 28349 1
+ 2220 8
= 28425 28426
all 28427
spec 23 64 4904
spec 28428 28300 28429
spec 28424 5 28430
subst 28313 28315 28291 28421 28431
= 28295 42
= 28294 1
+ 15260 17
+ 64 28435
* 28436 6521
+ 15262 127
+ 9031 28438
* 28439 6480
= 28440 1
+ 64 9042
+ 28442 28299
+ 9031 28303
+ 28444 1
+ 9031 28325
= 28445 28446
spec 28428 9042 28429
spec 28447 28299 28448
* 64 6521
* 28435 6521
+ 28450 28451
* 9031 6480
* 28438 6480
+ 28453 28454
= 28455 1
+ 28442 28451
+ 28444 28454
= 28458 28445
= 28454 1
+ 15260 28285
+ 28461 28286
+ 15262 28306
+ 28463 1
+ 15262 28339
= 28464 28465
spec 28398 28285 28399
spec 28466 28286 28467
* 15260 6521
* 17 6521
+ 28469 28470
* 15262 6480
* 127 6480
+ 28472 28473
= 28474 1
+ 28461 28470
+ 28463 28473
= 28477 28464
= 28473 1
+ 7235 2220
+ 7237 7923
= 28481 28355
refl 28480
law 28483
subst 28482 7235 17 7241 28484
spec 7247 127 7253
subst 28479 28480 28286 28485 28486
refl 28476
law 28488
subst 28478 28470 28286 28487 28489
+ 1 28473
= 28474 28491
= 28472 1
* 15260 51
* 15260 127
+ 28494 28495
* 15262 51
* 15262 142
+ 28497 28498
= 28499 1
+ 15260 28495
+ 15262 28498
= 28502 28332
= 28498 1
* 2220 127
* 1 28505
* 7923 142
* 5 28507
= 28508 59
spec 16259 127 16260
refl 28506
law 28511
subst 28509 28505 28284 28510 28512
* 15262 1
* 5 16257
= 28514 28515
spec 85 2220 9048
spec 28516 127 28517
subst 28504 28506 28285 28513 28518
refl 28501
law 28520
subst 28503 28495 28285 28519 28521
+ 1 28498
= 28499 28523
spec 53 15260 4904
refl 28496
law 28526
subst 28524 28494 15260 28525 28527
subst 28500 28501 28461 28522 28528
* 15262 246
+ 28497 28514
= 28530 28531
* 28393 8
* 28393 5
* 28393 1
+ 28534 28535
= 28533 28536
all 28537
spec 74 15260 4904
spec 28538 51 28539
spec 28532 127 28540
subst 28493 28496 28461 28529 28541
refl 28471
law 28543
subst 28492 28469 28461 28542 28544
subst 28475 28476 28462 28490 28545
* 28438 1
+ 28514 341
= 28547 28548
* 28394 1
+ 28535 59
= 28550 28551
all 28552
spec 80 15260 4904
spec 28553 17 28554
spec 28549 6521 28555
subst 28460 28471 28462 28546 28556
subst 28460 28462 28299 28468 28557
refl 28457
law 28559
subst 28459 28451 28299 28558 28560
+ 1 28454
= 28455 28562
= 28453 1
* 64 51
+ 28565 8891
* 9031 51
+ 28567 9032
= 28568 1
+ 64 8891
+ 9031 9032
= 28571 28318
refl 28570
law 28573
subst 28572 8891 9042 9050 28574
+ 1 9032
= 28568 28576
spec 53 64 4904
refl 28566
law 28579
subst 28577 28565 64 28578 28580
subst 28569 28570 28442 28575 28581
* 9031 246
+ 28567 9045
= 28583 28584
* 2220 8
* 2220 5
+ 28587 16225
= 28586 28588
all 28589
spec 74 64 4904
spec 28590 51 28591
spec 28585 127 28592
subst 28564 28566 28442 28582 28593
refl 28452
law 28595
subst 28563 28450 28442 28594 28596
subst 28456 28457 28443 28561 28597
* 28439 1
+ 9045 28547
= 28599 28600
* 28349 1
+ 16225 59
= 28602 28603
all 28604
spec 80 64 4904
spec 28605 28435 28606
spec 28601 6521 28607
subst 28441 28452 28443 28598 28608
subst 28441 28443 28301 28449 28609
* 28436 386
* 28439 647
= 28612 28599
refl 28611
law 28614
subst 28613 386 6521 24410 28615
* 1 647
= 28294 28617
= 28293 1
+ 64 15260
+ 28620 17
+ 9031 15262
+ 28622 1
+ 9031 28332
= 28623 28624
spec 28428 15260 28429
spec 28625 17 28626
= 28293 3397
= 28292 1
* 1 28342
* 5 25
+ 9031 59
= 28631 28632
spec 73 5 27771
spec 28633 2220 28634
= 28292 59
= 2093 1
= 2093 42
refl 531
law 28639
subst 28638 434 2220 9660 28640
subst 28637 28349 28342 28358 28641
refl 534
law 28643
subst 28636 531 28342 28642 28644
subst 28629 28630 28620 28635 28645
refl 535
law 28647
subst 28628 534 28620 28646 28648
subst 28619 28621 28436 28627 28649
refl 536
law 28651
subst 28618 535 28436 28650 28652
subst 28434 28611 28437 28616 28653
subst 28434 28437 28301 28610 28654
refl 537
law 28656
subst 28433 536 28301 28655 28657
subst 28297 28302 28291 28432 28658
subst 28296 537 28291 28659 28657
+ 28285 28342
+ 15260 28661
+ 9042 28662
+ 64 28663
+ 17 28664
+ 17 7923
+ 28306 28666
+ 15262 28667
+ 28303 28668
+ 9031 28669
+ 127 28670
= 28671 1
+ 17 28663
+ 64 28673
+ 127 28669
+ 9031 28675
= 28676 28318
= 28675 1
+ 17 28662
+ 9042 28679
+ 127 28668
+ 28303 28681
= 28682 28325
= 28681 1
+ 17 28661
+ 15260 28685
+ 127 28667
+ 15262 28687
= 28688 28332
= 28687 1
+ 28285 28343
+ 127 28666
+ 28306 28692
= 28693 28339
refl 28691
law 28695
subst 28694 28343 28287 28348 28696
+ 127 28339
+ 28306 128
= 28698 28699
spec 7359 28285 7360
spec 28700 28342 28701
subst 28690 28691 28288 28697 28702
refl 28686
law 28704
subst 28689 28685 28288 28703 28705
+ 127 28332
+ 15262 128
= 28707 28708
spec 7359 15260 7360
spec 28709 28661 28710
subst 28684 28686 28289 28706 28711
refl 28680
law 28713
subst 28683 28679 28289 28712 28714
+ 127 28325
+ 28303 128
= 28716 28717
spec 7359 9042 7360
spec 28718 28662 28719
subst 28678 28680 28290 28715 28720
refl 28674
law 28722
subst 28677 28673 28290 28721 28723
+ 127 28318
+ 9031 128
= 28725 28726
spec 7359 64 7360
spec 28727 28663 28728
subst 28672 28674 28291 28724 28729
= 28281 128
= 28280 1
+ 1 1384
+ 51 28733
* 28734 28342
+ 5 9035
+ 51 28736
* 28737 28666
= 28738 1
+ 9042 28461
+ 64 28740
+ 28342 28741
+ 28303 28463
+ 9031 28743
+ 28666 28744
= 28745 1
+ 28285 2220
+ 15260 28747
+ 9042 28748
+ 64 28749
+ 5 28750
+ 28306 7923
+ 15262 28752
+ 28303 28753
+ 9031 28754
+ 17 28755
= 28756 1
+ 5 28749
+ 64 28758
+ 17 28754
+ 9031 28760
= 28761 28318
= 28760 1
+ 5 28748
+ 9042 28764
+ 17 28753
+ 28303 28766
= 28767 28325
= 28766 1
+ 5 28747
+ 15260 28770
+ 17 28752
+ 15262 28772
= 28773 28332
+ 17 28339
+ 28306 25
= 28775 28776
spec 27934 28285 27935
spec 28777 2220 28778
refl 28771
law 28780
subst 28774 28770 28661 28779 28781
+ 17 28332
+ 15262 25
= 28783 28784
spec 27934 15260 27935
spec 28785 28747 28786
subst 28769 28771 28662 28782 28787
refl 28765
law 28789
subst 28768 28764 28662 28788 28790
+ 17 28325
+ 28303 25
= 28792 28793
spec 27934 9042 27935
spec 28794 28748 28795
subst 28763 28765 28663 28791 28796
refl 28759
law 28798
subst 28762 28758 28663 28797 28799
+ 17 28318
+ 9031 25
= 28801 28802
spec 27934 64 27935
spec 28803 28749 28804
subst 28757 28759 28664 28800 28805
+ 2220 28741
+ 5 28807
+ 7923 28744
+ 17 28809
= 28810 25
= 28809 1
+ 2220 28740
+ 64 28813
+ 7923 28743
+ 9031 28815
= 28816 28318
= 28815 1
+ 2220 28461
+ 9042 28819
+ 7923 28463
+ 28303 28821
= 28822 28325
= 28821 1
+ 2220 28285
+ 15260 28825
+ 7923 28306
+ 15262 28827
= 28828 28332
spec 28356 28285 28357
refl 28826
law 28831
subst 28829 28825 28747 28830 28832
+ 7923 28332
+ 15262 28354
= 28834 28835
+ 16011 8
+ 16011 1
+ 5 28838
= 28837 28839
all 28840
spec 34 2220 4904
spec 28841 15260 28842
spec 28836 28285 28843
subst 28824 28826 28748 28833 28844
refl 28820
law 28846
subst 28823 28819 28748 28845 28847
+ 7923 28325
+ 28303 28354
= 28849 28850
spec 28841 9042 28842
spec 28851 28461 28852
subst 28818 28820 28749 28848 28853
refl 28814
law 28855
subst 28817 28813 28749 28854 28856
+ 7923 28318
+ 9031 28354
= 28858 28859
spec 28841 64 28842
spec 28860 28740 28861
subst 28812 28814 28750 28857 28862
refl 28808
law 28864
subst 28811 28807 28750 28863 28865
+ 28666 1
+ 17 28354
= 28867 28868
spec 27627 2220 27628
spec 28869 28741 28870
subst 28746 28808 28751 28866 28871
subst 28746 28751 28664 28806 28872
* 51 28342
* 28733 28342
+ 28874 28875
* 51 28666
* 28736 28666
+ 28877 28878
= 28879 1
+ 28342 28875
+ 28666 28878
= 28882 28867
= 28878 1
+ 9042 28285
+ 28620 28885
+ 28303 28306
+ 28622 28887
= 28888 1
+ 15260 28885
+ 64 28890
+ 15262 28887
+ 9031 28892
= 28893 28318
+ 15262 28325
+ 28303 28332
= 28895 28896
+ 28393 1
+ 5 28898
= 28396 28899
all 28900
spec 34 15260 4904
spec 28901 9042 28902
spec 28897 28285 28903
refl 28891
law 28905
subst 28894 28890 28740 28904 28906
spec 28625 28885 28626
subst 28889 28891 28741 28907 28908
* 1384 28342
+ 28630 28910
* 5 28666
* 9035 28666
+ 28912 28913
= 28914 1
+ 28620 28910
+ 28622 28913
= 28917 28623
= 28913 1
* 1384 5
* 1384 2220
+ 28920 28921
* 9035 17
* 9035 7923
+ 28923 28924
= 28925 1
+ 9042 28921
+ 28303 28924
= 28928 28325
= 28924 1
* 127 2220
* 1 28931
* 142 7923
* 5 28933
= 28934 59
= 28933 1
* 434 127
* 2092 142
= 28938 3261
refl 28937
law 28940
subst 28939 434 2220 9660 28941
= 1 28938
* 142 341
= 16206 28944
spec 15310 17 15311
spec 28945 127 28946
subst 28943 28937 28931 28947 28941
subst 28936 28937 28505 28942 28948
subst 28936 28505 28284 28510 28949
refl 28932
law 28951
subst 28935 28931 28284 28950 28952
spec 15293 2220 15294
subst 28930 28932 28285 28953 28954
refl 28927
law 28956
subst 28929 28921 28285 28955 28957
+ 1 28924
= 28925 28959
= 28923 1
* 5 161
= 28962 59
refl 14293
law 28964
subst 28963 163 9041 20863 28965
spec 15293 5 15294
subst 28961 14293 9042 28966 28967
refl 28922
law 28969
subst 28960 28920 9042 28968 28970
subst 28926 28927 28885 28958 28971
* 9035 25
+ 28923 15291
= 28973 28974
* 2210 8
* 2210 5
* 2210 1
+ 28977 28978
= 28976 28979
all 28980
spec 74 1384 4904
spec 28981 5 28982
spec 28975 2220 28983
subst 28919 28922 28885 28972 28984
refl 28916
law 28986
subst 28918 28910 28885 28985 28987
+ 1 28913
= 28914 28989
refl 28911
law 28991
subst 28990 28630 28620 28635 28992
subst 28915 28916 28886 28988 28993
* 28736 1
+ 59 15291
= 28995 28996
spec 79 1384 27797
spec 28997 28342 28998
subst 28884 28911 28886 28994 28999
subst 28884 28886 28741 28909 29000
refl 28881
law 29002
subst 28883 28875 28741 29001 29003
+ 1 28878
= 28879 29005
= 28877 1
* 51 2220
+ 255 29008
* 51 7923
+ 11301 29010
= 29011 1
+ 5 29008
+ 17 29010
= 29014 25
spec 56 2220 4904
refl 29013
law 29017
subst 29015 29008 2220 29016 29018
+ 1 29010
= 29011 29020
refl 29009
law 29022
subst 29021 255 5 24385 29023
subst 29012 29013 28342 29019 29024
* 51 25
+ 11301 55
= 29026 29027
spec 7288 5 7289
spec 29028 2220 29029
subst 29007 29009 28342 29025 29030
refl 28876
law 29032
subst 29006 28874 28342 29031 29033
subst 28880 28881 28742 29004 29034
* 28737 1
+ 55 28995
= 29036 29037
spec 7303 28733 7304
spec 29038 28342 29039
subst 28739 28876 28742 29035 29040
subst 28739 28742 28664 28873 29041
* 28734 531
* 28737 2093
= 29044 29036
refl 29043
law 29046
subst 29045 531 28342 28642 29047
* 1 2093
= 28280 29049
= 752 1
+ 28733 51
+ 28736 51
= 29053 1
+ 51 1384
+ 1 29055
+ 5 246
= 29057 7217
spec 34 1 4904
spec 33 51 29059
spec 29058 1384 29060
+ 1384 51
+ 1 29062
+ 9035 51
+ 5 29064
= 29065 8
+ 9035 1
+ 1 9035
= 29067 29068
spec 15 1384 4904
spec 29069 51 29070
refl 29063
law 29072
subst 29066 29062 29055 29071 29073
+ 28736 1
+ 5 29067
= 29075 29076
spec 22 1384 27669
spec 29077 51 29078
subst 29054 29063 29056 29074 29079
subst 29054 29056 28734 29061 29080
s 28733
= 1 29053
+ 28733 0
s 29084
+ 28736 0
s 29086
= 29087 208
add0 28733
law 29089
refl 29085
law 29091
subst 29088 29084 28733 29090 29092
addS 28733 0
law 29094
subst 29054 29085 29082 29093 29095
refl 29052
law 29097
subst 29083 29052 29082 29096 29098
= 752 208
= 654 1
* 6480 5
= 29102 1
+ 255 1998
= 29104 1
+ 1 341
+ 5 1998
= 29107 8
refl 29106
law 29109
subst 29108 341 1384 15299 29110
+ 1 1998
= 29104 29112
refl 7298
law 29114
subst 29113 55 1 7922 29115
subst 29105 29106 28733 29111 29116
spec 24392 1 24393
subst 29103 7298 28733 29117 29118
= 654 64
refl 391
law 29121
subst 29120 386 6521 24410 29122
subst 29101 7297 28733 29119 29123
refl 530
law 29125
subst 29100 391 28733 29124 29126
subst 29051 29082 29052 29099 29127
subst 29051 29052 28734 29081 29128
refl 532
law 29130
subst 29050 530 28734 29129 29131
subst 28732 29043 28735 29048 29132
subst 28732 28735 28664 29042 29133
refl 533
law 29135
subst 28731 532 28664 29134 29136
subst 28282 28665 28291 28730 29137
subst 28282 28291 537 28660 29138
gen 29139
gen 29140
gen 29141
gen 29142
mp 542 28279 29143
intro 29144
imp 509 27114
all 29146
imp 29147 89
all 29148
imp 29149 89
imp 219 29150
all 29151
spec 29151 1 4904
mp 107 29153 22890
intro 29154
imp 390 27114
all 29156
imp 29157 89
all 29158
imp 29159 89
imp 465 29160
imp 29151 29161
all 29162
imp 22634 520
all 29164
imp 29165 89
all 29166
imp 29167 89
imp 112 29168
ind 29151
s 17285
* 29171 1
* 275 0
s 29173
= 29172 29174
imp 29175 89
all 29176
imp 29177 89
imp 22634 29178
all 29179
spec 29166 0 4904
mp 29180 29181 22648
intro 29182
intro 29183
mp 29169 29170 29184
spec 26344 5 26345
mp 117 29186 26347
mp 465 29187 4904
mp 219 4904 29188
* 25838 17
s 29190
= 27124 29191
imp 29192 89
all 29193
imp 29194 89
imp 16406 29195
all 29196
imp 29197 89
all 29198
imp 29199 89
* 470 5
= 29201 27305
imp 29202 89
all 29203
imp 29204 89
imp 29205 89
all 29206
* 600 5
= 29208 27316
imp 29209 89
all 29210
imp 29211 89
imp 29212 89
all 29213
imp 29214 89
imp 2060 29215
imp 27257 29216
imp 25836 29217
imp 5216 29218
imp 17275 2583
imp 250 29220
all 29221
* 771 5
s 27341
= 29223 29224
imp 29225 89
all 29226
imp 29227 89
imp 29228 89
all 29229
imp 29230 89
imp 465 29231
imp 16393 29232
imp 29222 29233
imp 8800 29234
all 29235
imp 449 2302
imp 250 29237
all 29238
* 804 5
* 25179 1
s 29241
= 29240 29242
imp 29243 89
all 29244
imp 29245 89
imp 29246 89
all 29247
imp 29248 89
imp 465 29249
imp 461 29250
imp 29239 29251
imp 8826 29252
all 29253
all 29254
spec 486 127 4904
spec 29255 17 29256
spec 29236 17 29257
spec 29219 5 29258
mp 445 29259 4904
mp 457 29260 4904
spec 107 17 4904
mp 16291 29261 29262
mp 826 29263 4904
* 27446 17
s 29265
= 27474 29266
imp 29267 89
all 29268
imp 29269 89
imp 19402 29270
all 29271
imp 29272 89
all 29273
imp 29274 89
= 7 859
imp 29276 89
all 29277
imp 29278 89
* 26095 1
* 26126 17
s 29281
= 29280 29282
imp 29283 89
all 29284
imp 29285 89
imp 29279 29286
all 29287
imp 29288 89
all 29289
imp 29290 89
* 142 29266
+ 29292 17
* 27446 29293
s 29294
= 27474 29295
imp 29296 89
all 29297
imp 29298 89
imp 19402 29299
all 29300
* 17 27305
+ 29302 1
spec 29289 29303 4904
* 804 1
= 29305 5
imp 29306 89
all 29307
imp 29308 89
s 27548
* 27173 29310
* 127 29310
+ 29312 5
* 25838 29313
s 29314
= 1 29295
* 27446 1
s 29317
* 142 29318
+ 29319 1
* 27446 29320
s 29321
* 27448 29318
= 29322 29323
* 26126 1
s 29325
* 5 29326
+ 29327 1
* 26126 29328
s 29329
* 26126 5
s 29331
* 29332 29326
= 29330 29333
all 29334
spec 497 25838 4904
spec 29335 127 29336
spec 29324 5 29337
refl 29315
law 29339
subst 29316 29315 29311 29338 29340
imp 2839 89
* 27448 29266
= 27474 29343
imp 29344 89
all 29345
imp 29346 89
* 26126 450
s 29348
= 29305 29349
imp 29350 89
all 29351
imp 29352 89
* 29349 5
= 29305 29354
imp 29355 89
all 29356
imp 29357 89
imp 29353 29358
= 27398 17
imp 29360 89
all 29361
imp 29362 89
= 27398 69
imp 29364 89
all 29365
imp 29366 89
imp 29363 29367
all 29368
* 208 598
s 29370
spec 352 29371 4904
spec 29369 27173 29372
spec 29359 29310 29373
= 29280 29349
imp 29375 89
all 29376
imp 29377 89
imp 16842 29378
spec 29379 1 4904
spec 224 142 27068
spec 354 142 16407
mp 19402 29382 4904
mp 19531 29381 29383
mp 29342 29384 4904
mp 2101 29380 29385
mp 27478 29374 29386
mp 29347 4904 29387
intro 29388
* 26126 127
s 29390
* 29349 29391
= 29280 29392
imp 29393 89
all 29394
imp 29395 89
subst 6229 1 142 4904 6467
* 859 776
s 29398
* 29399 1
= 29400 5
imp 29401 89
all 29402
imp 29403 89
* 29310 27173
= 1 29343
* 27448 1
* 1 27448
= 29407 29408
spec 66 27173 4904
spec 29409 29310 29410
refl 29311
law 29412
subst 29406 29311 29405 29411 29413
* 25149 1
= 29415 29266
imp 29416 89
all 29417
imp 29418 89
= 29400 29391
imp 29420 89
all 29421
imp 29422 89
* 29391 5
= 29400 29424
imp 29425 89
all 29426
imp 29427 89
imp 29423 29428
* 1579 809
s 29430
* 29431 1
= 29432 17
imp 29433 89
all 29434
imp 29435 89
= 29432 69
imp 29437 89
all 29438
imp 29439 89
imp 29436 29440
all 29441
spec 352 25120 4904
spec 29442 29310 29443
spec 29429 27173 29444
* 25120 17
= 29446 29310
spec 29417 17 4904
mp 29447 29448 4904
intro 29449
mp 29419 29445 29450
subst 29404 29405 29311 29414 29451
subst 29396 142 1 29397 29452
mp 29347 4904 29453
intro 29454
mp 29342 29389 29455
intro 29456
dne 29457
subst 29309 29311 29315 29341 29458
intro 29459
gen 29460
mp 29301 29304 29461
intro 29462
mp 29291 4904 29463
intro 29464
gen 29465
mp 29204 4904 29466
intro 29467
dne 29468
mp 29275 4904 29469
intro 29470
gen 29471
mp 29207 29264 29472
intro 29473
dne 29474
mp 29200 4904 29475
intro 29476
gen 29477
mp 29149 29189 29478
intro 29479
dne 29480
intro 29481
intro 29482
gen 29483
mp 29163 29185 29484
mp 29152 29155 29485
intro 29486
intro 29487
gen 29488
gen 29489
mp 529 29145 29490
intro 29491
* 17 24191
+ 29493 5
* 127 29494
s 29495
= 29496 1
* 17 17
* 5 29498
* 1 29499
+ 1648 9031
+ 29500 29501
+ 51 29502
s 434
* 29504 24191
= 1 29505
= 29505 1
+ 51 9031
+ 51 1648
* 29508 29509
+ 51 2220
* 29511 24225
= 29512 1
+ 29500 9031
+ 29509 29514
* 5 28284
+ 29516 2220
+ 24225 29517
= 29518 1
+ 1648 29514
+ 51 29520
+ 9041 29517
+ 51 29522
= 29523 246
+ 29516 1
+ 9041 29525
+ 9041 1
+ 29516 29527
= 29526 29528
+ 2215 8
+ 5 24229
= 29530 29531
all 29532
spec 34 1648 4904
spec 29533 29500 29534
spec 29529 9031 29535
refl 29521
law 29537
subst 29524 29520 29502 29536 29538
+ 24225 1
+ 51 29527
= 29540 29541
spec 7219 1648 7220
spec 29542 29514 29543
subst 29519 29521 29503 29539 29544
* 51 29509
* 9031 29509
+ 29546 29547
* 51 24225
* 2220 24225
+ 29549 29550
= 29551 1
+ 29509 29547
+ 24225 29550
= 29554 29540
= 29550 1
+ 9031 29500
+ 2220 1
+ 1 2220
= 29558 29559
spec 15 9031 4904
spec 29560 29500 29561
* 9031 1648
+ 28567 29563
* 2220 51
* 2220 9041
+ 29565 29566
= 29567 1
+ 9031 29563
+ 2220 29566
= 29570 29558
= 29566 1
* 1 29498
* 5 29573
* 5 28283
* 17 29575
= 29576 1
* 64 29498
spec 9047 29498 9049
* 59 29498
* 69 28283
* 1 28283
= 29581 29582
refl 29580
law 29584
subst 29583 59 64 9056 29585
= 1 29581
spec 84 29498 9066
subst 29587 29580 29574 29588 29585
subst 29577 29580 29578 29586 29589
subst 29577 29578 29500 29579 29590
* 17 1648
* 5 29592
* 127 9041
* 17 29594
= 29595 70
= 29594 1
* 1648 17
spec 16234 17 16235
* 70 17
* 163 127
= 29601 1384
refl 29600
law 29603
subst 29602 70 1648 15868 29604
= 1 29601
spec 9063 17 16246
subst 29606 29600 29592 29607 29604
subst 29597 29600 29598 29605 29608
subst 29597 29598 29573 29599 29609
refl 29593
law 29611
subst 29596 29592 29573 29610 29612
spec 18182 1648 18183
subst 29572 29593 29574 29613 29614
subst 29572 29574 29500 29591 29615
refl 29569
law 29617
subst 29571 29563 29500 29616 29618
+ 1 29566
= 29567 29620
spec 53 9031 4904
refl 29564
law 29623
subst 29621 28567 9031 29622 29624
subst 29568 29569 29557 29619 29625
* 2220 246
+ 29565 16225
= 29627 29628
* 7923 8
+ 16226 16257
= 29630 29631
all 29632
spec 74 9031 4904
spec 29633 51 29634
spec 29629 1648 29635
subst 29556 29564 29557 29626 29636
subst 29556 29557 29514 29562 29637
refl 29553
law 29639
subst 29555 29547 29514 29638 29640
+ 1 29550
= 29551 29642
= 29549 1
* 51 1648
+ 7262 29645
* 51 9041
+ 7262 29647
= 29648 1
+ 51 29645
+ 51 29647
= 29651 246
spec 56 1648 4904
refl 29650
law 29654
subst 29652 29645 1648 29653 29655
+ 1 29647
= 29648 29657
refl 29646
law 29659
subst 29658 7262 51 7277 29660
subst 29649 29650 29509 29656 29661
spec 7284 1648 7290
subst 29644 29646 29509 29662 29663
refl 29548
law 29665
subst 29643 29546 29509 29664 29666
subst 29552 29553 29515 29641 29667
* 29511 1
+ 55 16225
= 29669 29670
spec 7303 9031 7304
spec 29671 29509 29672
subst 29513 29548 29515 29668 29673
subst 29513 29515 29503 29545 29674
* 29508 488
* 29511 24191
= 29677 29669
= 24191 1
+ 1648 51
+ 1 9041
= 29527 29681
spec 15 1648 4904
spec 29682 51 29683
s 1648
= 1 24228
= 24228 1
+ 1648 0
s 29688
= 24245 208
add0 1648
law 29691
refl 29689
law 29693
subst 29690 29688 1648 29692 29694
addS 1648 0
law 29696
subst 29687 29689 29685 29695 29697
refl 29680
law 29699
subst 29686 29680 29685 29698 29700
= 24191 208
refl 488
law 29703
subst 29702 70 1648 15868 29704
subst 29679 29685 29680 29701 29705
subst 29679 29680 29509 29684 29706
refl 29676
law 29708
subst 29678 488 29509 29707 29709
* 1 24191
= 29505 29711
= 29504 1
+ 9031 51
spec 29560 51 29561
s 9031
+ 2220 51
= 1 29717
= 29717 1
+ 9031 0
s 29720
s 9664
= 29722 208
add0 9031
law 29724
refl 29721
law 29726
subst 29723 29720 9031 29725 29727
addS 9031 0
law 29729
subst 29719 29721 29716 29728 29730
refl 29714
law 29732
subst 29718 29714 29716 29731 29733
= 29504 208
refl 493
law 29736
subst 29735 69 9031 15758 29737
subst 29713 29716 29714 29734 29738
subst 29713 29714 29508 29715 29739
refl 494
law 29741
subst 29712 493 29508 29740 29742
subst 29507 29676 29510 29710 29743
subst 29507 29510 29503 29675 29744
subst 29506 494 29503 29745 29742
+ 29502 51
+ 9041 2220
+ 29516 29748
+ 29749 51
= 29750 1
+ 51 29501
+ 29500 29752
+ 29516 246
+ 51 29525
= 29754 29755
* 17 28305
+ 29757 8
+ 29757 1
+ 5 29759
= 29758 29760
all 29761
spec 34 29500 4904
spec 29762 51 29763
spec 29756 29501 29764
+ 29501 51
+ 29500 29766
+ 29748 51
+ 29516 29768
= 29769 29525
= 29768 1
+ 1648 29508
+ 9041 246
= 29773 29541
spec 29533 51 29534
spec 29774 9031 29775
+ 1648 29714
+ 9041 29717
= 29778 29527
refl 29777
law 29780
subst 29779 29714 29508 29715 29781
+ 29748 1
+ 9041 29558
= 29783 29784
+ 2215 5
+ 29786 1
= 29787 29530
all 29788
spec 23 1648 4904
spec 29789 9031 29790
spec 29785 51 29791
subst 29771 29777 29772 29782 29792
subst 29771 29772 29752 29776 29793
refl 29767
law 29795
subst 29770 29766 29752 29794 29796
+ 29749 1
+ 29516 29783
= 29798 29799
+ 29757 5
+ 29801 1
= 29802 29758
all 29803
spec 23 29500 4904
spec 29804 29501 29805
spec 29800 51 29806
subst 29751 29767 29753 29797 29807
subst 29751 29753 29503 29765 29808
s 29502
= 1 29750
+ 29502 0
s 29812
+ 29749 0
s 29814
= 29815 208
add0 29502
law 29817
refl 29813
law 29819
subst 29816 29812 29502 29818 29820
addS 29502 0
law 29822
subst 29751 29813 29810 29821 29823
refl 29747
law 29825
subst 29811 29747 29810 29824 29826
= 29496 208
= 29495 1
* 1 9031
+ 29830 5
+ 1 29831
* 17 29832
+ 15257 17
+ 5 29834
* 127 29835
= 29836 1
* 17 29831
+ 70 29838
* 127 29834
+ 163 29840
= 29841 1
+ 1648 29838
+ 9041 29840
= 29844 29527
= 29840 1
* 17 29830
+ 29847 69
* 127 15257
+ 29849 434
= 29850 1
+ 29500 69
+ 29516 434
= 29853 29525
refl 29852
law 29855
subst 29854 69 9031 15758 29856
+ 1 434
= 29850 29858
= 29849 1
* 17 9031
* 1 29861
* 5 28931
= 29863 59
= 28931 1
* 9031 17
spec 18182 17 18183
* 69 17
= 28937 1384
refl 29868
law 29870
subst 29869 69 9031 15758 29871
= 1 28937
spec 18192 17 18193
subst 29873 29868 29861 29874 29871
subst 29865 29868 29866 29872 29875
subst 29865 29866 29499 29867 29876
refl 29862
law 29878
subst 29864 29861 29499 29877 29879
* 1648 9031
spec 16234 9031 16235
* 70 9031
* 163 2220
= 29884 15260
refl 29883
law 29886
subst 29885 70 1648 15868 29887
= 1 29884
spec 9063 9031 16246
subst 29889 29883 29847 29890 29887
subst 29860 29883 29881 29888 29891
subst 29860 29881 29862 29882 29892
subst 29860 29862 29500 29880 29893
refl 29848
law 29895
subst 29859 29847 29500 29894 29896
subst 29851 29852 29514 29857 29897
+ 15257 1
* 127 29899
+ 29849 341
= 29900 29901
spec 7251 29830 7252
spec 29902 5 29903
subst 29846 29848 29514 29898 29904
refl 29843
law 29906
subst 29845 29838 29514 29905 29907
+ 1 29840
= 29841 29909
refl 29839
law 29911
subst 29910 70 1648 15868 29912
subst 29842 29843 29520 29908 29913
spec 7251 1 7252
spec 27734 29831 29915
subst 29837 29839 29520 29914 29916
subst 29837 29520 29502 29536 29917
= 29495 341
= 29494 1
+ 29831 1
+ 29834 5
= 29922 1
+ 29830 13
+ 15257 8
+ 5 29899
= 29925 29926
* 17 7923
+ 29928 8
+ 29928 1
+ 5 29930
= 29929 29931
all 29932
spec 34 29830 4904
spec 29933 1 29934
spec 29927 5 29935
+ 29830 8
+ 15257 18
= 29938 29899
refl 29937
law 29940
subst 29939 8 13 18868 29941
+ 29834 1
+ 15257 25
= 29943 29944
+ 29928 5
+ 29946 1
= 29947 29929
all 29948
spec 23 29830 4904
spec 29949 5 29950
spec 29945 1 29951
subst 29923 29937 29924 29942 29952
subst 29923 29924 29832 29936 29953
= 29494 13
= 29493 1
* 5 29509
* 17 24225
= 29958 1
+ 5 29830
spec 16913 29830 16914
* 5 1648
+ 27719 29962
* 17 9041
+ 7235 29964
= 29965 1
+ 5 29962
+ 17 29964
= 29968 25
= 29964 1
* 64 17
spec 9047 17 9049
* 59 17
* 69 127
= 29974 1384
refl 29973
law 29976
subst 29975 59 64 9056 29977
= 1 29974
spec 84 17 9066
subst 29979 29973 29962 29980 29977
subst 29970 29973 29971 29978 29981
subst 29970 29971 29830 29972 29982
refl 29967
law 29984
subst 29969 29962 29830 29983 29985
+ 1 29964
= 29965 29987
refl 29963
law 29989
subst 29988 27719 5 21340 29990
subst 29966 29967 29960 29986 29991
spec 27750 1648 27751
subst 29959 29963 29960 29992 29993
subst 29959 29960 29831 29961 29994
= 29493 70
refl 489
law 29997
subst 29996 488 29509 29707 29998
subst 29956 29957 29831 29995 29999
refl 490
law 30001
subst 29955 489 29831 30000 30002
subst 29920 29921 29832 29954 30003
refl 491
law 30005
subst 29919 490 29832 30004 30006
subst 29829 29833 29502 29918 30007
refl 492
law 30009
subst 29828 491 29502 30008 30010
subst 29497 29810 29747 29827 30011
subst 29497 29747 29503 29809 30012
subst 29497 29503 494 29746 30013
gen 30014
gen 30015
gen 30016
mp 498 29492 30017
intro 30018
* 23611 5
* 25120 1
s 30021
= 30020 30022
imp 30023 89
all 30024
imp 30025 89
imp 30026 89
all 30027
imp 30028 89
= 58 450
imp 30030 89
all 30031
spec 25835 208 4904
spec 327 1 4904
mp 327 30033 30034
= 128 142
imp 30036 89
all 30037
imp 30038 89
spec 10902 127 10915
+ 208 5
= 30041 17
spec 507 5 4904
+ 6 17
= 30044 1
+ 51 13
+ 183 5
= 1 30047
= 30047 1
+ 7173 5
= 30050 1
+ 51 18
= 30052 246
refl 7217
law 30054
subst 30053 8 13 18868 30055
+ 7173 1
+ 51 25
= 30057 30058
spec 7219 5 7220
spec 30059 1 30060
subst 30051 7217 30046 30056 30061
= 30047 13
= 183 1
spec 16913 51 16914
= 1 7317
= 7317 1
= 7324 208
refl 22787
law 30069
subst 30068 17972 5 17974 30070
addS 5 0
law 30072
subst 30067 22787 6 30071 30073
refl 22783
law 30075
subst 30066 22783 6 30074 30076
subst 30064 22783 7215 30065 30077
refl 7
law 30079
subst 30063 6 7215 30078 30080
subst 30049 7216 30046 30062 30081
subst 30048 7 30046 30082 30080
+ 246 5
spec 7219 1 7220
spec 7218 5 30085
= 30044 42
refl 30041
law 30088
subst 30087 208 246 22807 30089
subst 30045 30084 30046 30086 30090
subst 30045 30046 7 30083 30091
subst 30045 7 17 4904 30092
mp 30042 30043 30093
intro 30094
mp 509 30040 30095
mp 30039 30096 4904
mp 2060 30035 30097
* 25977 5
s 29415
= 30099 30100
imp 30101 89
all 30102
imp 30103 89
imp 30104 89
all 30105
imp 30106 89
* 23611 1
* 23610 23610
* 23610 30109
s 30110
= 30108 30111
imp 30112 89
all 30113
= 246 23610
imp 30115 89
all 30116
imp 30117 89
spec 432 466 4904
spec 13044 450 13045
mp 13034 30120 13047
mp 8800 30121 4904
mp 30118 30119 30122
* 649 776
s 30124
* 30125 5
s 29400
= 30126 30127
imp 30128 89
all 30129
imp 30130 89
imp 30131 89
all 30132
imp 30133 89
* 647 25976
* 24154 30135
+ 30136 5
* 25977 30137
= 30138 30100
imp 30139 89
all 30140
imp 30141 89
* 386 23610
* 4976 30143
+ 30144 1
spec 30132 30145 4904
* 23611 30145
* 25120 30144
s 30148
= 30147 30149
spec 30140 30144 4904
= 30138 1
* 23611 30144
+ 30153 30108
* 25977 30136
+ 30155 30099
= 30156 1
+ 30153 30111
* 25976 25976
* 25976 30159
s 30160
+ 30155 30161
= 30162 1
* 599 30144
s 30164
+ 30153 30165
* 7161 30136
s 30167
+ 30155 30168
= 30169 1
+ 23611 599
* 30171 30144
s 30172
+ 25977 7161
* 30174 30136
s 30175
* 1 30136
s 30177
= 30176 30178
= 1 25149
= 25149 1
+ 386 183
* 30182 598
s 30183
+ 647 386
* 30185 605
s 30186
= 30187 1
+ 23610 599
s 30189
= 1 30174
+ 25977 1
+ 25976 1
s 30193
= 30192 30194
spec 11 23610 4904
spec 30195 599 30196
refl 30171
law 30198
subst 30191 30171 30190 30197 30199
= 30187 208
* 30185 1
+ 657 391
= 30202 30203
+ 649 5
* 30205 1
+ 12882 59
= 30206 30207
all 30208
spec 80 386 4904
spec 30209 183 30210
spec 30204 598 30211
refl 30184
law 30213
subst 30201 30183 30189 30212 30214
subst 30188 30190 30171 30200 30215
s 7156
= 25149 30217
+ 386 17
s 30219
= 1 30185
addS 386 17
law 30222
refl 30182
law 30224
subst 30221 30182 30220 30223 30225
= 649 208
+ 647 127
= 1 30228
refl 30219
law 30230
subst 30229 30219 142 4904 30231
refl 647
law 30233
subst 30227 142 30219 30232 30234
subst 10798 30220 30182 30226 30235
refl 25120
law 30237
subst 30218 647 30182 30236 30238
subst 30181 30184 30171 30216 30239
subst 30180 25120 30171 30240 30238
refl 30173
law 30242
subst 30179 30171 25120 30241 30243
+ 30153 30164
s 30245
+ 30155 30167
s 30247
= 30248 208
= 1 30175
* 30174 1
* 25977 1
* 7161 1
+ 30252 30253
= 30251 30254
+ 30125 5
* 30256 1
* 30125 1
+ 30258 59
= 30257 30259
all 30260
spec 80 23611 4904
spec 30261 599 30262
spec 30255 30144 30263
refl 30172
law 30265
subst 30250 30172 30245 30264 30266
refl 30246
law 30268
subst 30249 30245 30172 30267 30269
addS 30153 30164
law 30271
subst 30170 30246 30173 30270 30272
subst 30170 30173 30149 30244 30273
+ 30155 208
= 30162 30275
= 1 30167
= 30167 1
* 183 4976
* 598 30143
* 30279 30280
* 605 30135
* 1 30282
= 30283 30160
* 386 24154
= 1 30285
= 30285 1
* 386 289
* 647 24802
= 30289 657
refl 30288
law 30291
subst 30290 289 598 4904 30292
+ 15257 9041
+ 9031 30294
+ 5 30295
= 1 30289
= 30289 1
+ 5 9031
* 6521 30299
* 6480 28286
= 30301 1
+ 30299 30294
+ 28286 1
+ 17 29558
= 30304 30305
spec 27627 9031 27628
spec 30306 30294 30307
* 51 30299
* 127 30299
+ 30309 30310
* 51 28286
* 142 28286
+ 30312 30313
= 30314 1
+ 30299 30310
+ 28286 30313
= 30317 30304
= 30313 1
+ 9041 15257
spec 24231 15257 24232
* 127 9031
+ 163 30322
* 142 2220
+ 161 30324
= 30325 1
+ 9041 30322
+ 2215 30324
= 30328 24229
= 30324 1
* 5 434
* 17 2092
= 30332 70
refl 30331
law 30334
subst 30333 434 2220 9660 30335
* 9041 17
spec 15323 17 15324
* 163 17
* 161 127
= 30340 1384
refl 30339
law 30342
subst 30341 163 9041 20863 30343
= 1 30340
spec 20869 17 20870
subst 30345 30339 30322 30346 30343
subst 30330 30339 30337 30344 30347
subst 30330 30337 30331 30338 30348
subst 30330 30331 15257 30336 30349
refl 30327
law 30351
subst 30329 30322 15257 30350 30352
+ 1 30324
= 30325 30354
refl 30323
law 30356
subst 30355 163 9041 20863 30357
subst 30326 30327 30320 30353 30358
* 142 25
+ 161 1087
= 30360 30361
* 450 8
+ 1966 1566
= 30363 30364
all 30365
spec 74 127 4904
spec 30366 5 30367
spec 30362 9031 30368
subst 30319 30323 30320 30359 30369
subst 30319 30320 30294 30321 30370
refl 30316
law 30372
subst 30318 30310 30294 30371 30373
+ 1 30313
= 30314 30375
= 30312 1
* 51 9031
+ 255 30378
+ 11301 29008
= 30380 1
+ 5 30378
+ 17 29008
= 30383 25
spec 56 9031 4904
refl 30382
law 30386
subst 30384 30378 9031 30385 30387
+ 1 29008
= 30380 30389
refl 30379
law 30391
subst 30390 255 5 24385 30392
subst 30381 30382 30299 30388 30393
spec 29028 9031 29029
subst 30377 30379 30299 30394 30395
refl 30311
law 30397
subst 30376 30309 30299 30396 30398
subst 30315 30316 30303 30374 30399
spec 24392 30299 24393
subst 30302 30311 30303 30400 30401
subst 30302 30303 30296 30308 30402
* 6521 289
* 6480 24802
= 30405 24390
= 24802 1
* 7173 5
* 6521 17
= 30409 1
+ 255 69
+ 11301 434
= 30412 1
+ 5 69
+ 17 434
= 30415 25
refl 30414
law 30417
subst 30416 69 9031 15758 30418
= 30412 29858
refl 30411
law 30421
subst 30420 255 5 24385 30422
subst 30413 30414 30299 30419 30423
spec 7299 5 7305
subst 30410 30411 30299 30424 30425
= 24802 1648
refl 289
law 30428
subst 30427 183 7173 7339 30429
subst 30407 30408 30299 30426 30430
refl 30404
law 30432
subst 30406 289 30299 30431 30433
* 1 24802
= 30289 30435
subst 30436 386 6521 24410 30292
subst 30298 30404 30300 30434 30437
subst 30298 30300 30296 30403 30438
subst 30297 30288 30296 30439 30292
* 7173 24368
+ 17 2215
* 6521 30442
= 30443 1
+ 9031 15257
+ 24368 30445
+ 2220 29928
+ 30442 30447
= 30448 1
+ 9041 30445
+ 5 30450
+ 2215 30447
+ 17 30452
= 30453 25
= 30452 1
+ 9031 30320
+ 2215 29928
+ 2220 30457
= 30458 29558
refl 30456
law 30460
subst 30459 30320 30294 30321 30461
+ 2215 29558
+ 2220 24229
= 30463 30464
+ 986 8
+ 986 1
+ 5 30467
= 30466 30468
all 30469
spec 34 9041 4904
spec 30470 9031 30471
spec 30465 15257 30472
subst 30455 30456 30295 30462 30473
refl 30451
law 30475
subst 30454 30450 30295 30474 30476
+ 30442 1
+ 17 24229
= 30478 30479
spec 27627 9041 27628
spec 30480 30445 30481
subst 30449 30451 30296 30477 30482
* 51 24368
* 17 24368
+ 30484 30485
* 51 30442
* 127 30442
+ 30487 30488
= 30489 1
+ 24368 30485
+ 30442 30488
= 30492 30478
= 30488 1
+ 69 29964
* 127 2215
+ 434 30496
= 30497 1
+ 9031 29964
+ 2220 30496
= 30500 29558
= 30496 1
* 9031 127
spec 18182 127 18183
* 434 142
= 30505 3261
refl 29974
law 30507
subst 30506 69 9031 15758 30508
= 1 30505
spec 18192 127 18193
subst 30510 29974 29964 30511 30508
subst 30502 29974 30503 30509 30512
subst 30502 30503 15257 30504 30513
refl 30499
law 30515
subst 30501 29964 15257 30514 30516
+ 1 30496
= 30497 30518
refl 30495
law 30520
subst 30519 69 9031 15758 30521
subst 30498 30499 30445 30517 30522
* 127 25
+ 434 341
= 30524 30525
spec 7251 5 7252
spec 30526 9041 30527
subst 30494 30495 30445 30523 30528
refl 30491
law 30530
subst 30493 30485 30445 30529 30531
+ 1 30488
= 30489 30533
= 30487 1
+ 255 29647
* 51 2215
+ 11301 30537
= 30538 1
+ 5 29647
+ 17 30537
= 30541 25
spec 56 9041 4904
refl 30540
law 30544
subst 30542 29647 9041 30543 30545
+ 1 30537
= 30538 30547
refl 30536
law 30549
subst 30548 255 5 24385 30550
subst 30539 30540 24368 30546 30551
spec 29028 9041 29029
subst 30535 30536 24368 30552 30553
refl 30486
law 30555
subst 30534 30484 24368 30554 30556
subst 30490 30491 30446 30532 30557
spec 7299 24368 7305
subst 30444 30486 30446 30558 30559
subst 30444 30446 30296 30483 30560
* 7173 4976
* 6521 24154
= 30563 7297
refl 30562
law 30565
subst 30564 4976 24368 24414 30566
* 1 24154
= 30285 30568
refl 30279
law 30570
subst 30569 183 7173 7339 30571
subst 30287 30562 30441 30567 30572
subst 30287 30441 30296 30561 30573
subst 30287 30296 30288 30440 30574
subst 30287 30288 23610 30293 30575
subst 30286 30279 23610 30576 30571
* 25976 1
= 30578 30160
= 1 30282
= 30282 1
* 598 386
* 30582 23610
* 605 647
* 30584 25976
* 1 25976
= 30585 30586
spec 10758 386 10759
refl 30583
law 30589
subst 30587 30582 23610 30588 30590
= 1 30585
* 30584 1
* 605 657
= 30593 30594
spec 18088 386 18089
spec 30595 23610 30596
subst 30592 30583 30280 30597 30590
subst 30581 30583 30109 30591 30598
refl 30280
law 30600
subst 30580 30280 30109 30599 30601
refl 30110
law 30603
subst 30579 30109 30280 30602 30604
subst 30284 23610 30279 30577 30605
* 24154 1
* 7161 30607
* 30285 2357
= 30608 30609
* 25104 59
* 654 3714
= 30611 30612
all 30613
* 12894 59
* 1048 70
= 30615 30616
all 30617
all 30618
spec 440 183 4904
spec 30619 598 30620
spec 30614 4976 30621
spec 30610 30143 30622
subst 30278 30281 30110 30606 30623
refl 30164
law 30625
subst 30277 30164 30110 30624 30626
refl 30158
law 30628
subst 30276 30110 30164 30627 30629
subst 30163 30166 30149 30274 30630
+ 30155 1
= 30156 30632
refl 30154
law 30634
subst 30633 30108 30111 4904 30635
subst 30157 30158 30149 30631 30636
+ 30136 1
* 25977 30638
+ 30155 30252
= 30639 30640
* 30125 8
+ 30126 30258
= 30642 30643
all 30644
spec 74 23611 4904
spec 30645 30144 30646
spec 30641 1 30647
subst 30152 30154 30149 30637 30648
mp 30150 30151 30649
intro 30650
mp 30142 30146 30651
intro 30652
mp 30134 4904 30653
intro 30654
gen 30655
mp 30114 30123 30656
intro 30657
dne 30658
mp 30107 4904 30659
intro 30660
gen 30661
mp 30032 30098 30662
intro 30663
dne 30664
mp 30029 4904 30665
intro 30666
gen 30667
mp 464 4904 30668
intro 30669
dne 30670
intro 30671
intro 30672
intro 30673
intro 30674
gen 30675
gen 30676
gen 30677
gen 30678
mp 487 30019 30679
intro 30680
* 2092 69
= 30682 1
* 127 83
* 127 69
* 142 30685
= 30686 1
* 127 9046
* 161 163
= 1 30689
spec 20869 70 20870
refl 436
law 30692
subst 30690 436 30688 30691 30693
= 30686 1087
= 30685 1
* 17 163
= 1 30697
= 30697 1
= 30697 70
refl 9046
law 30701
subst 30700 70 1648 15868 30702
subst 30699 29962 29830 29983 30703
subst 30698 9046 29830 30704 30702
* 17 64
= 30322 1
= 30331 59
refl 2454
law 30709
subst 30708 69 9031 15758 30710
* 1648 5
spec 16234 5 16235
* 70 5
= 30339 1648
refl 30714
law 30716
subst 30715 70 1648 15868 30717
= 1 30339
spec 9063 5 16246
subst 30719 30714 30706 30720 30717
subst 30707 30714 30712 30718 30721
subst 30707 30712 2454 30713 30722
subst 30707 2454 29830 30711 30723
= 30685 341
refl 83
law 30726
subst 30725 59 64 9056 30727
subst 30696 30706 29830 30724 30728
subst 30696 29830 9046 30705 30729
refl 30684
law 30731
subst 30695 83 9046 30730 30732
subst 30687 30688 436 30694 30733
spec 28945 59 28946
subst 30683 30684 436 30734 30735
gen 30736
gen 30737
gen 30738
gen 30739
mp 441 30681 30740
intro 30741
* 17 29498
s 30743
= 2656 30744
imp 30745 89
all 30746
imp 30747 89
s 59
* 6 30749
= 30750 427
spec 30746 30749 4904
s 64
* 208 30753
* 1 1
* 1 30755
s 30756
= 30754 30757
* 6 5
s 30759
* 9356 30760
= 30761 1
+ 30755 30756
+ 30755 30763
+ 30755 30764
+ 1 30765
+ 1 30766
+ 1 30767
+ 51 30768
+ 51 30769
* 208 208
* 208 30771
s 30772
* 6 6
* 6 30774
s 30775
= 1 30776
= 30776 1
+ 30769 51
+ 425 426
+ 425 30780
+ 425 30781
+ 5 30782
+ 5 30783
+ 5 30784
+ 51 30785
+ 30786 51
= 30787 1
+ 30768 51
+ 51 30789
+ 30785 51
+ 51 30791
= 30792 246
= 30791 1
+ 51 30767
+ 1 30795
spec 29058 30767 29060
+ 30767 51
+ 1 30798
+ 30784 51
+ 5 30800
= 30801 8
= 30800 1
+ 51 30766
+ 1 30804
spec 29058 30766 29060
+ 30766 51
+ 1 30807
+ 30783 51
+ 5 30809
= 30810 8
= 30809 1
+ 51 30765
+ 1 30813
spec 29058 30765 29060
+ 30765 51
+ 1 30816
+ 30782 51
+ 5 30818
= 30819 8
= 30818 1
+ 51 30764
+ 30755 30822
+ 425 246
+ 425 1
+ 51 30825
= 30824 30826
+ 29498 8
+ 29498 1
+ 5 30829
= 30828 30830
all 30831
spec 34 30755 4904
spec 30832 51 30833
spec 30827 30764 30834
+ 30764 51
+ 30755 30836
+ 30781 51
+ 425 30838
= 30839 30825
= 30838 1
+ 51 30763
+ 30755 30842
spec 30827 30763 30834
+ 30763 51
+ 30755 30845
+ 30780 51
+ 425 30847
= 30848 30825
= 30847 1
+ 51 30756
+ 30755 30851
spec 30827 30756 30834
+ 30756 51
+ 30755 30854
+ 426 51
+ 425 30856
= 30857 30825
+ 426 1
+ 1 426
= 30859 30860
spec 15 30756 4904
spec 30861 51 30862
refl 30855
law 30864
subst 30858 30854 30851 30863 30865
+ 30780 1
+ 425 30859
= 30867 30868
+ 29498 5
+ 30870 1
= 30871 30828
all 30872
spec 23 30755 4904
spec 30873 30756 30874
spec 30869 51 30875
subst 30850 30855 30852 30866 30876
subst 30850 30852 30842 30853 30877
refl 30846
law 30879
subst 30849 30845 30842 30878 30880
+ 30781 1
+ 425 30867
= 30882 30883
spec 30873 30763 30874
spec 30884 51 30885
subst 30841 30846 30843 30881 30886
subst 30841 30843 30822 30844 30887
refl 30837
law 30889
subst 30840 30836 30822 30888 30890
+ 30782 1
+ 425 30882
= 30892 30893
spec 30873 30764 30874
spec 30894 51 30895
subst 30821 30837 30823 30891 30896
subst 30821 30823 30813 30835 30897
refl 30817
law 30899
subst 30820 30816 30813 30898 30900
+ 30783 1
+ 5 30892
= 30902 30903
spec 22 30765 27669
spec 30904 51 30905
subst 30812 30817 30814 30901 30906
subst 30812 30814 30804 30815 30907
refl 30808
law 30909
subst 30811 30807 30804 30908 30910
+ 30784 1
+ 5 30902
= 30912 30913
spec 22 30766 27669
spec 30914 51 30915
subst 30803 30808 30805 30911 30916
subst 30803 30805 30795 30806 30917
refl 30799
law 30919
subst 30802 30798 30795 30918 30920
+ 30785 1
+ 5 30912
= 30922 30923
spec 22 30767 27669
spec 30924 51 30925
subst 30794 30799 30796 30921 30926
subst 30794 30796 30769 30797 30927
refl 30790
law 30929
subst 30793 30789 30769 30928 30930
+ 30786 1
+ 51 30922
= 30932 30933
spec 7219 30768 7220
spec 30934 51 30935
subst 30788 30790 30770 30931 30936
s 30769
= 1 30787
+ 30769 0
s 30940
+ 30786 0
s 30942
= 30943 208
add0 30769
law 30945
refl 30941
law 30947
subst 30944 30940 30769 30946 30948
addS 30769 0
law 30950
subst 30788 30941 30938 30949 30951
refl 30779
law 30953
subst 30939 30779 30938 30952 30954
= 30776 208
= 30775 1
+ 1 30755
+ 1 30958
+ 51 30959
* 246 30960
+ 5 425
+ 5 30962
+ 51 30963
* 7215 30964
= 30965 1
+ 1 30764
+ 30960 30967
+ 5 30781
+ 30964 30969
= 30970 1
+ 30959 30967
+ 51 30972
+ 30963 30969
+ 51 30974
= 30975 246
= 30974 1
+ 30958 30967
+ 1 30978
+ 30962 30969
+ 5 30980
= 30981 8
= 30980 1
+ 30755 30967
+ 1 30984
+ 425 30969
+ 5 30986
= 30987 8
+ 425 8
+ 5 30825
= 30989 30990
spec 30832 1 30833
spec 30991 30764 30992
refl 30985
law 30994
subst 30988 30984 30766 30993 30995
+ 30962 1
= 30997 30990
spec 22 30755 27669
spec 30998 30967 30999
subst 30983 30985 30767 30996 31000
refl 30979
law 31002
subst 30982 30978 30767 31001 31003
+ 30963 1
+ 5 30997
= 31005 31006
spec 22 30958 27669
spec 31007 30967 31008
subst 30977 30979 30768 31004 31009
refl 30973
law 31011
subst 30976 30972 30768 31010 31012
+ 30964 1
+ 51 31005
= 31014 31015
spec 7219 30959 7220
spec 31016 30967 31017
subst 30971 30973 30769 31013 31018
* 51 30960
* 1 30960
+ 31020 31021
* 51 30964
* 5 30964
+ 31023 31024
= 31025 1
+ 30960 31021
+ 30964 31024
= 31028 31014
= 31024 1
* 1 30959
+ 52 31031
* 5 30963
+ 27719 31033
= 31034 1
+ 1 31031
+ 5 31033
= 31037 8
= 31033 1
* 1 30958
+ 30755 31040
* 5 30962
+ 425 31042
= 31043 30825
* 5 8
+ 425 59
= 31045 31046
spec 73 1 27771
spec 31047 30755 31048
refl 31041
law 31050
subst 31044 31040 30763 31049 31051
spec 31047 30958 31048
subst 31039 31041 30764 31052 31053
refl 31036
law 31055
subst 31038 31031 30764 31054 31056
+ 1 31033
= 31034 31058
refl 31032
law 31060
subst 31059 52 1 27779 31061
subst 31035 31036 30967 31057 31062
spec 27786 30959 27787
subst 31030 31032 30967 31063 31064
refl 31027
law 31066
subst 31029 31021 30967 31065 31067
+ 1 31024
= 31025 31069
= 31023 1
* 51 30959
+ 7262 31072
* 51 30963
+ 7262 31074
= 31075 1
+ 51 31072
+ 51 31074
= 31078 246
= 31074 1
* 51 30958
+ 55 31081
* 51 30962
+ 255 31083
= 31084 1
+ 1 31081
+ 5 31083
= 31087 8
= 31083 1
* 51 30755
+ 55 31090
* 51 425
+ 255 31092
= 31093 1
+ 1 31090
+ 5 31092
= 31096 8
spec 56 30755 4904
refl 31095
law 31099
subst 31097 31090 30755 31098 31100
+ 1 31092
= 31093 31102
refl 31091
law 31104
subst 31103 55 1 7922 31105
subst 31094 31095 30958 31101 31106
spec 7288 1 7289
spec 7287 30755 31108
subst 31089 31091 30958 31107 31109
refl 31086
law 31111
subst 31088 31081 30958 31110 31112
+ 1 31083
= 31084 31114
refl 31082
law 31116
subst 31115 55 1 7922 31117
subst 31085 31086 30959 31113 31118
spec 7287 30958 31108
subst 31080 31082 30959 31119 31120
refl 31077
law 31122
subst 31079 31072 30959 31121 31123
+ 1 31074
= 31075 31125
refl 31073
law 31127
subst 31126 7262 51 7277 31128
subst 31076 31077 30960 31124 31129
spec 7284 30959 7290
subst 31071 31073 30960 31130 31131
refl 31022
law 31133
subst 31070 31020 30960 31132 31134
subst 31026 31027 30968 31068 31135
spec 7303 1 7304
spec 7302 30960 31137
subst 30966 31022 30968 31136 31138
subst 30966 30968 30769 31019 31139
* 246 30771
* 7215 30774
= 31142 7300
= 30774 1
* 246 246
* 7215 7215
= 31146 1
+ 246 30958
spec 7218 30958 30085
* 1 246
+ 7282 31150
* 51 7215
* 5 7215
+ 31152 31153
= 31154 1
+ 246 31150
+ 7215 31153
= 31157 7216
= 31153 1
+ 52 30755
+ 27719 425
+ 1 425
= 31161 31162
refl 31160
law 31164
subst 31163 52 1 27779 31165
spec 27786 1 27787
subst 31159 31160 30958 31166 31167
refl 31156
law 31169
subst 31158 31150 30958 31168 31170
+ 1 31153
= 31154 31172
= 31152 1
+ 7262 255
= 31175 1
+ 51 55
+ 51 255
= 31178 246
refl 31177
law 31180
subst 31179 55 1 7922 31181
+ 1 255
= 31175 31183
refl 7283
law 31185
subst 31184 7262 51 7277 31186
subst 31176 31177 246 31182 31187
spec 7284 1 7290
subst 31174 7283 246 31188 31189
refl 31151
law 31191
subst 31173 7282 246 31190 31192
subst 31155 31156 31148 31171 31193
spec 7302 246 31137
subst 31147 31151 31148 31194 31195
subst 31147 31148 30960 31149 31196
* 246 208
* 7215 6
= 31199 7300
refl 31198
law 31201
subst 31200 208 246 22807 31202
* 1 6
= 30774 31204
refl 30771
law 31206
subst 31205 208 246 22807 31207
subst 31144 31198 31145 31203 31208
subst 31144 31145 30960 31197 31209
refl 31141
law 31211
subst 31143 30771 30960 31210 31212
* 1 30774
= 30775 31214
refl 30772
law 31216
subst 31215 208 246 22807 31217
subst 30957 31141 30961 31213 31218
subst 30957 30961 30769 31140 31219
refl 30773
law 31221
subst 30956 30772 30769 31220 31222
subst 30778 30938 30779 30955 31223
subst 30778 30779 30770 30937 31224
subst 30777 30773 30770 31225 31222
+ 51 246
+ 51 30958
* 31227 31228
+ 51 7215
+ 51 30962
* 31230 31231
= 31232 1
+ 1 30967
+ 51 31234
+ 31228 31235
+ 5 30969
+ 51 31237
+ 31231 31238
= 31239 1
+ 30958 31235
+ 51 31241
+ 30962 31238
+ 51 31243
= 31244 246
= 31243 1
+ 30755 31235
+ 1 31247
+ 425 31238
+ 5 31249
= 31250 8
= 31249 1
+ 30755 31234
+ 51 31253
+ 425 31237
+ 51 31255
= 31256 246
= 31255 1
spec 30991 30967 30992
subst 31258 30985 30767 30996 31259
refl 31254
law 31261
subst 31257 31253 30767 31260 31262
spec 30827 31234 30834
subst 31252 31254 30795 31263 31264
refl 31248
law 31266
subst 31251 31247 30795 31265 31267
spec 30998 31235 30999
subst 31246 31248 30796 31268 31269
subst 31246 30796 30769 30797 31270
refl 31242
law 31272
subst 31245 31241 30769 31271 31273
+ 31231 1
+ 51 30997
= 31275 31276
spec 7219 30958 7220
spec 31277 31235 31278
subst 31240 31242 30770 31274 31279
* 51 31228
* 246 31228
+ 31281 31282
* 51 31231
* 7215 31231
+ 31284 31285
= 31286 1
+ 31228 31282
+ 31231 31285
= 31289 31275
= 31285 1
+ 1 30763
+ 31228 31292
+ 5 30780
+ 31231 31294
= 31295 1
+ 30958 31292
+ 51 31297
+ 30962 31294
+ 51 31299
= 31300 246
= 31299 1
+ 30755 31292
+ 1 31303
+ 425 31294
+ 5 31305
= 31306 8
spec 30991 30763 30992
refl 31304
law 31309
subst 31307 31303 30967 31308 31310
spec 30998 31292 30999
subst 31302 31304 31234 31311 31312
refl 31298
law 31314
subst 31301 31297 31234 31313 31315
spec 31277 31292 31278
subst 31296 31298 31235 31316 31317
* 1 31228
+ 31281 31319
* 5 31231
+ 31284 31321
= 31322 1
+ 31228 31319
+ 31231 31321
= 31325 31275
= 31321 1
+ 52 31040
+ 27719 31042
= 31329 1
+ 1 31040
+ 5 31042
= 31332 8
refl 31331
law 31334
subst 31333 31040 30763 31049 31335
+ 1 31042
= 31329 31337
refl 31328
law 31339
subst 31338 52 1 27779 31340
subst 31330 31331 31292 31336 31341
spec 27786 30958 27787
subst 31327 31328 31292 31342 31343
refl 31324
law 31345
subst 31326 31319 31292 31344 31346
+ 1 31321
= 31322 31348
= 31284 1
+ 7262 31081
+ 7262 31083
= 31352 1
+ 51 31081
+ 51 31083
= 31355 246
refl 31354
law 31357
subst 31356 31081 30958 31110 31358
= 31352 31114
refl 31351
law 31361
subst 31360 7262 51 7277 31362
subst 31353 31354 31228 31359 31363
spec 7284 30958 7290
subst 31350 31351 31228 31364 31365
refl 31320
law 31367
subst 31349 31281 31228 31366 31368
subst 31323 31324 31293 31347 31369
spec 7302 31228 31137
subst 31291 31320 31293 31370 31371
subst 31291 31293 31235 31318 31372
refl 31288
law 31374
subst 31290 31282 31235 31373 31375
+ 1 31285
= 31286 31377
refl 31283
law 31379
subst 31378 31281 31228 31366 31380
subst 31287 31288 31236 31376 31381
* 31230 1
+ 55 7300
= 31383 31384
spec 7303 246 7304
spec 31385 31228 31386
subst 31233 31283 31236 31382 31387
subst 31233 31236 30770 31280 31388
* 208 1
s 31390
* 31227 31391
* 31230 30760
= 31393 31383
= 30760 1
+ 30958 51
+ 30962 51
= 31397 1
+ 51 30755
+ 1 31399
spec 29058 30755 29060
+ 30755 51
+ 1 31402
+ 425 51
+ 5 31404
= 31405 8
= 30825 31162
spec 15 30755 4904
spec 31407 51 31408
refl 31403
law 31410
subst 31406 31402 31399 31409 31411
spec 30998 51 30999
subst 31398 31403 31400 31412 31413
subst 31398 31400 31228 31401 31414
s 30958
= 1 31397
+ 30958 0
s 31418
+ 30962 0
s 31420
= 31421 208
add0 30958
law 31423
refl 31419
law 31425
subst 31422 31418 30958 31424 31426
addS 30958 0
law 31428
subst 31398 31419 31416 31427 31429
refl 31396
law 31431
subst 31417 31396 31416 31430 31432
= 30760 208
= 30759 1
* 246 1
* 7215 5
= 31437 1
+ 55 30755
+ 255 425
= 31440 31162
refl 31439
law 31442
subst 31441 55 1 7922 31443
spec 7302 1 31137
subst 31438 31439 30958 31444 31445
= 30759 64
refl 31390
law 31448
subst 31447 208 246 22807 31449
subst 31435 31436 30958 31446 31450
refl 31391
law 31452
subst 31434 31390 30958 31451 31453
subst 31395 31416 31396 31433 31454
subst 31395 31396 31228 31415 31455
refl 31392
law 31457
subst 31394 31391 31228 31456 31458
* 1 30760
= 30761 31460
s 208
= 9356 1
+ 246 51
+ 7215 51
= 31465 1
+ 51 3469
+ 51 22783
= 31468 246
refl 31467
law 31470
subst 31469 3469 246 22782 31471
spec 7218 51 30085
subst 31466 31467 31227 31472 31473
s 246
= 1 31465
+ 246 0
s 31477
+ 7215 0
s 31479
= 31480 208
add0 246
law 31482
refl 31478
law 31484
subst 31481 31477 246 31483 31485
addS 246 0
law 31487
subst 31466 31478 31475 31486 31488
refl 31464
law 31490
subst 31476 31464 31475 31489 31491
= 9356 208
refl 31462
law 31494
subst 31493 208 246 22807 31495
subst 31463 31475 31464 31492 31496
subst 31463 31464 31227 31474 31497
* 31462 31391
refl 31499
law 31500
subst 31461 31462 31227 31498 31501
subst 30762 31392 31229 31459 31502
subst 30762 31229 30770 31389 31503
subst 30762 30770 30773 31226 31504
subst 30758 208 5 19371 31505
mp 30751 30752 31506
intro 31507
mp 30748 4904 31508
intro 31509
gen 31510
mp 211 19364 31511
intro 31512
dne 31513
intro 31514
gen 31515
mp 433 30742 31516
intro 31517
imp 413 89
all 31519
= 26365 17
imp 31521 89
all 31522
imp 31523 89
imp 31524 89
imp 702 31525
imp 31526 89
imp 31527 89
all 31528
imp 31529 89
* 208 5
spec 403 31531 4904
spec 31530 17 31532
imp 710 89
all 31534
imp 31535 89
spec 31534 1 4904
imp 26372 710
* 467 1
+ 31539 5
= 31540 598
imp 31541 89
all 31542
imp 31543 89
imp 31544 89
imp 23346 31545
imp 31546 89
imp 31547 23355
all 31548
= 406 605
imp 31550 89
all 31551
imp 31552 89
imp 31553 89
imp 279 31554
imp 31555 89
= 605 281
imp 31557 89
all 31558
imp 31559 89
imp 31560 89
imp 279 31561
imp 31562 89
imp 31556 31563
all 31564
all 31565
spec 417 127 4904
spec 31566 17 31567
spec 31549 5 31568
spec 31538 1 31569
mp 413 31570 4904
mp 288 31537 31571
intro 31572
mp 31536 4904 31573
intro 31574
gen 31575
mp 31520 31533 31576
intro 31577
dne 31578
gen 31579
gen 31580
gen 31581
mp 424 31518 31582
intro 31583
mp 412 4904 26511
intro 31585
dne 31586
mp 279 4904 31587
mp 410 4904 4904
intro 31589
intro 31590
mp 412 4904 31591
intro 31592
dne 31593
spec 550 1 4904
= 1 26524
subst 31596 406 142 4904 26532
subst 17276 406 281 26533 31597
mp 282 31595 31598
intro 31599
mp 552 4904 31600
intro 31601
gen 31602
mp 409 31594 31603
intro 31604
dne 31605
mp 285 31588 31606
intro 31607
intro 31608
gen 31609
gen 31610
gen 31611
gen 31612
mp 418 31584 31613
intro 31614
= 392 183
imp 31616 89
all 31617
imp 31618 89
imp 31619 89
imp 390 31620
imp 31621 89
imp 31622 89
all 31623
imp 31624 89
imp 402 31625
all 31626
= 19376 0
imp 31628 89
all 31629
imp 31630 89
imp 31631 89
imp 19375 31632
imp 31633 89
imp 31634 89
all 31635
imp 31636 89
ind 402
+ 58 0
= 31639 0
imp 31640 89
all 31641
imp 31642 89
imp 31643 89
imp 327 31644
imp 31645 89
spec 31635 0 4904
mp 327 4904 30034
* 208 0
+ 31649 0
= 31650 0
spec 31641 0 4904
* 6 0
+ 31653 0
= 31654 1
mul0 208
law 31656
add0 31649
law 31658
subst 31655 31649 0 31657 31659
mp 31651 31652 31660
intro 31661
mp 31643 31648 31662
intro 31663
mp 31646 31647 31664
intro 31665
mp 31637 31638 31666
+ 657 5
= 31668 386
imp 31669 89
all 31670
imp 31671 89
imp 31672 89
imp 16406 31673
imp 31674 89
imp 31675 89
all 31676
imp 31677 89
mp 396 4904 4904
intro 31679
intro 31680
mp 398 4904 31681
intro 31682
dne 31683
+ 12882 5
= 31685 647
imp 31686 89
all 31687
imp 31688 89
imp 31689 89
imp 19402 31690
imp 31691 89
imp 31692 89
all 31693
imp 31694 89
= 6 386
imp 31696 89
= 23554 647
imp 31698 89
all 31699
imp 31700 89
+ 657 183
= 31702 386
imp 31703 89
all 31704
imp 31705 89
imp 31706 89
imp 31701 31707
imp 31708 89
spec 31693 6 4904
imp 30064 89
= 23559 5
imp 31712 89
all 31713
imp 31714 89
imp 31711 31715
imp 10910 31716
spec 225 6 4904
spec 31717 386 31718
mp 25738 31719 4904
mp 31697 31720 4904
mp 31701 4904 31721
+ 391 6
= 31723 183
spec 31704 1 4904
+ 654 183
= 31726 1
s 392
s 26554
= 31729 208
refl 31728
law 31731
subst 31730 392 17 4904 31732
addS 391 5
law 31734
subst 31727 31728 183 31733 31735
mp 31724 31725 31736
intro 31737
mp 31706 31722 31738
intro 31739
mp 31709 31710 31740
intro 31741
mp 31695 4904 31742
intro 31743
+ 657 0
= 31745 386
imp 31746 89
all 31747
imp 31748 89
imp 31749 89
imp 13038 31750
imp 31751 89
spec 31693 0 4904
spec 327 127 4904
mp 13038 4904 31754
* 386 208
+ 31756 0
= 31757 183
spec 31747 208 4904
+ 26973 0
= 31760 1
+ 391 386
= 26819 1
+ 64 1
+ 64 183
= 31764 31765
= 1 647
= 1 183
refl 6
law 31769
subst 31768 6 386 4904 31770
refl 386
law 31772
subst 31767 386 6 31771 31773
+ 58 6
refl 31775
law 31776
subst 31766 6 386 31774 31777
subst 31763 31723 183 31736 31778
mulS 386 1
law 31780
add0 31756
law 31782
subst 31761 31756 31762 31781 31783
subst 31761 31762 183 31779 31784
mp 31758 31759 31785
intro 31786
mp 31749 31755 31787
intro 31788
mp 31752 31753 31789
intro 31790
mp 31695 4904 31791
intro 31792
mp 31697 31744 31793
intro 31794
dne 31795
mp 31695 4904 31796
intro 31797
gen 31798
mp 395 31684 31799
intro 31800
dne 31801
intro 31802
mp 398 4904 26711
intro 31804
dne 31805
mp 390 31803 31806
mp 31678 4904 31807
intro 31808
gen 31809
mp 401 4904 31810
intro 31811
dne 31812
intro 31813
gen 31814
mp 31627 31667 31815
gen 31816
mp 404 31615 31817
intro 31818
= 8 386
imp 31820 89
all 31821
imp 31822 89
imp 31823 371
imp 250 31824
all 31825
imp 31826 375
imp 31827 89
imp 31828 89
imp 250 31829
imp 31830 89
imp 31831 89
all 31832
imp 31833 89
imp 383 31834
all 31835
imp 1855 371
imp 250 31837
all 31838
imp 31839 215
imp 31840 89
imp 31841 89
imp 250 31842
imp 31843 89
imp 31844 89
all 31845
imp 31846 89
ind 383
= 59 183
imp 31849 89
all 31850
imp 31851 89
imp 1855 31852
imp 250 31853
all 31854
imp 117 89
imp 31855 31856
imp 31857 89
imp 31858 89
imp 327 31859
imp 31860 89
spec 31845 208 4904
= 246 0
imp 31863 89
all 31864
imp 31865 89
spec 196 0 4904
spec 5230 1 5231
spec 5229 0 31868
mp 250 31869 4904
mp 1855 31870 4904
mp 31866 31867 31871
intro 31872
dne 31873
intro 31874
intro 31875
gen 31876
mp 31855 4904 31877
mp 117 31878 26347
intro 31879
mp 31858 31648 31880
intro 31881
mp 31861 31862 31882
intro 31883
mp 31847 31848 31884
= 8 647
imp 31886 89
all 31887
imp 31888 89
imp 31889 371
imp 250 31890
all 31891
imp 721 89
imp 31892 31893
imp 31894 89
imp 31895 89
imp 250 31896
imp 31897 89
imp 31898 89
all 31899
imp 31900 89
* 5 183
= 246 31902
imp 31903 89
all 31904
imp 31905 89
* 17 386
= 59 31907
imp 31908 89
all 31909
imp 31910 89
imp 31823 31911
imp 250 31912
all 31913
= 128 31902
imp 31915 89
all 31916
imp 31917 89
imp 31918 89
imp 31914 31919
imp 31920 89
imp 31921 89
imp 31906 31922
imp 31923 89
spec 31899 31204 4904
spec 338 6 9327
mp 250 31926 4904
spec 327 5 4904
mp 17570 31927 31928
mp 31906 4904 31929
imp 31768 89
spec 15769 183 15771
imp 449 502
imp 250 31933
spec 31934 1 4904
mp 250 31935 4904
spec 354 17 16407
spec 224 183 27068
mp 31823 31938 4904
mp 31931 31939 4904
mp 390 31937 31940
mp 367 31936 31941
mp 371 31932 31942
mp 31911 4904 31943
intro 31944
= 64 31902
spec 31909 5 4904
= 1648 31907
subst 6229 1 183 4904 6467
* 1 386
= 391 31950
spec 66 183 4904
spec 31951 5 31952
subst 31948 183 1 31949 31953
mp 31946 31947 31954
intro 31955
mp 31911 4904 31956
intro 31957
mp 31931 31945 31958
intro 31959
dne 31960
intro 31961
intro 31962
gen 31963
mp 31914 4904 31964
= 8 31902
imp 31966 89
all 31967
imp 31968 89
spec 11002 1 11003
spec 27212 31204 31970
mp 136 31971 4904
spec 362 1 4904
spec 361 6 31973
mp 17570 31974 31928
mp 31969 31972 31975
mp 31918 31965 31976
intro 31977
mp 31921 31930 31978
intro 31979
mp 31924 31925 31980
intro 31981
intro 31982
mp 136 4904 4904
intro 31984
intro 31985
mp 376 4904 31986
intro 31987
dne 31988
mp 136 31983 31989
intro 31990
mp 374 4904 4904
intro 31992
intro 31993
mp 376 4904 31994
intro 31995
dne 31996
mp 374 31991 31997
intro 31998
mp 377 4904 4904
intro 32000
intro 32001
mp 379 4904 32002
intro 32003
dne 32004
mp 377 31999 32005
intro 32006
mp 379 4904 25704
intro 32008
dne 32009
mp 250 32007 32010
intro 32011
mp 380 32012 4904
mp 31901 4904 32013
intro 32014
gen 32015
mp 382 4904 32016
intro 32017
dne 32018
intro 32019
gen 32020
mp 31836 31885 32021
gen 32022
mp 385 31819 32023
intro 32024
+ 7235 1
= 32026 69
imp 32027 89
all 32028
imp 32029 89
= 25 7235
imp 32031 89
all 32032
imp 32033 89
= 128 7237
imp 32035 89
all 32036
imp 32037 89
+ 7237 1
= 32039 5
imp 32040 89
all 32041
imp 32042 89
imp 32043 136
imp 32038 32044
spec 27213 27719 27214
spec 32045 59 32046
= 5 27719
spec 27071 27719 27072
= 1 7235
refl 27719
law 32051
subst 32050 27719 5 21340 32052
mp 32048 32049 32053
mp 32034 32047 32054
= 32039 163
imp 32056 89
all 32057
imp 32058 89
imp 250 32059
imp 16291 32060
= 162 1998
imp 32062 89
all 32063
imp 32064 89
imp 123 32065
imp 27257 32066
all 32067
= 16843 163
imp 32069 89
all 32070
imp 32071 89
imp 123 32072
imp 17267 32073
all 32074
all 32075
spec 172 5 4904
spec 32076 5 32077
spec 32068 51 32078
spec 32061 1 32079
mp 16288 32080 16313
mp 250 32081 4904
mp 32030 32055 32082
intro 32083
gen 32084
gen 32085
mp 363 32025 32086
intro 32087
+ 7317 1
= 32089 22783
imp 32090 89
all 32091
imp 32092 89
= 7408 18
imp 32094 89
all 32095
imp 32096 89
imp 32097 1612
all 32098
spec 181 5 4904
spec 32099 1 32100
spec 179 51 32101
= 184 22783
imp 32103 89
all 32104
imp 32105 89
= 32089 183
imp 32107 89
all 32108
imp 32109 89
+ 6228 1
= 32111 386
imp 32112 89
all 32113
imp 32114 89
= 32111 5
imp 32116 89
all 32117
imp 32118 89
imp 10910 32119
imp 32115 32120
+ 6469 1
= 32122 17
imp 32123 89
all 32124
imp 32125 89
= 32122 5
imp 32127 89
all 32128
imp 32129 89
imp 123 32130
imp 32126 32131
all 32132
spec 140 22783 4904
spec 32133 6 32134
spec 32121 3469 32135
= 22783 6
imp 30067 32119
spec 125 22783 4904
spec 32138 6 32139
subst 31768 6 7215 30078 31770
subst 30067 7215 6 32141 30065
mp 32137 32140 32142
mp 32110 32136 32143
= 7 22783
imp 32145 89
all 32146
imp 32147 89
imp 201 10910
imp 17284 32149
spec 13286 208 13287
spec 32150 3469 32151
mp 188 32152 4904
= 208 3469
spec 22776 3469 22777
subst 22784 3469 246 22782 22798
subst 22775 246 3469 32156 22807
mp 32154 32155 32157
mp 32148 32153 32158
mp 32106 32144 32159
mp 32093 32102 32160
intro 32161
gen 32162
gen 32163
mp 356 32088 32164
intro 32165
= 1087 434
imp 32167 89
all 32168
imp 32169 89
* 127 64
= 32171 69
spec 32168 64 4904
* 142 9031
= 32174 1
* 341 5
* 1998 17
= 32177 1648
refl 32176
law 32179
subst 32178 341 17 4904 32180
= 1 32177
spec 15306 5 15312
subst 32182 32176 32171 32183 32180
subst 32175 32176 69 32181 32184
mp 32172 32173 32185
intro 32186
mp 32170 4904 32187
intro 32188
gen 32189
mp 344 4904 32190
intro 32191
dne 32192
intro 32193
gen 32194
gen 32195
gen 32196
mp 353 32166 32197
intro 32198
+ 7262 1
= 32200 69
imp 32201 89
all 32202
imp 32203 89
= 246 7262
imp 32205 89
all 32206
imp 32207 89
= 32200 5
imp 32209 89
all 32210
imp 32211 89
imp 32212 250
imp 32208 32213
spec 5230 7262 5231
spec 32214 59 32215
= 51 7262
= 51 1
imp 32218 250
spec 125 51 4904
spec 32219 7262 32220
= 1 7262
refl 7262
law 32223
subst 32222 7262 51 7277 32224
mp 32217 32221 32225
mp 32208 32216 32226
= 32200 163
imp 32228 89
all 32229
imp 32230 89
imp 250 32231
imp 579 32232
= 27264 1998
imp 32234 89
all 32235
imp 32236 89
imp 123 32237
imp 445 32238
all 32239
spec 27279 5 27280
spec 32240 51 32241
spec 32233 1 32242
mp 332 32243 4904
mp 250 32244 4904
mp 32204 32227 32245
intro 32246
intro 32247
gen 32248
gen 32249
mp 340 32199 32250
intro 32251
gen 17576
mp 328 32252 32253
intro 32254
= 51 300
imp 32256 89
all 32257
imp 32258 89
imp 32259 89
imp 298 32260
imp 32261 89
imp 24489 32262
imp 273 32263
all 32264
all 32265
imp 32266 24508
imp 32267 89
imp 32268 89
imp 24482 32269
imp 32270 89
imp 32271 89
all 32272
imp 32273 89
spec 321 51 4904
= 291 24549
imp 32276 89
all 32277
imp 32278 89
+ 24554 289
= 51 32280
imp 32281 89
all 32282
imp 32283 89
imp 32284 89
imp 32279 32285
imp 32286 89
imp 24546 32287
imp 273 32288
all 32289
all 32290
imp 32291 24567
imp 32292 89
imp 32293 89
imp 24531 32294
imp 32295 89
spec 32272 51 4904
mp 32291 4904 24668
mp 24531 32298 24640
intro 32299
mp 32293 24641 32300
intro 32301
mp 32296 32297 32302
intro 32303
mp 32274 32275 32304
intro 32305
mp 323 32255 32306
intro 32307
spec 213 1 4904
mp 207 32309 10960
intro 32310
gen 32311
mp 252 32308 32312
intro 32313
imp 132 89
= 236 235
= 235 20834
imp 32317 16456
imp 30039 32318
= 20834 236
imp 32320 1834
imp 1612 32321
all 32322
spec 241 5 4904
spec 32323 17 32324
spec 32319 1 32325
imp 31893 449
spec 221 17 4904
spec 32327 5 32328
mp 32315 32329 4904
mp 461 32326 32330
* 127 6
= 1 32332
refl 235
law 32334
subst 32333 235 236 4904 32335
mp 32316 32331 32336
subst 1118 5 17 32337 6225
mp 37 4904 32338
intro 32339
= 20834 235
imp 32341 9837
imp 147 32342
* 142 208
= 32344 236
imp 32345 11205
imp 10995 32346
all 32347
spec 241 17 4904
spec 32348 5 32349
spec 32343 1 32350
mp 132 32351 4904
mp 237 32352 4904
mp 37 4904 32353
intro 32354
mp 32315 32340 32355
intro 32356
dne 32357
intro 32358
gen 32359
gen 32360
gen 32361
mp 245 32314 32362
intro 32363
= 31204 0
= 142 143
= 1 10801
refl 7325
law 32368
subst 32367 7325 127 16792 32369
subst 32366 0 1 10958 32370
subst 9838 128 17 4904 32371
intro 32372
= 31764 0
= 28318 0
imp 32375 206
spec 233 64 4904
spec 32376 1 32377
+ 9031 5
= 32379 1
= 1 31902
mulS 1 5
law 32382
refl 31204
law 32384
subst 32381 31204 31764 32383 32385
subst 32380 31204 0 4904 32386
mp 32374 32378 32387
mp 206 32373 32388
intro 32389
+ 32332 31204
+ 32332 0
= 32391 32392
+ 1 31902
= 32394 9667
= 31902 0
imp 32395 32396
+ 1 31907
= 32398 13
= 31907 5
imp 32399 32400
all 32401
spec 46 31204 4904
spec 32402 0 32403
spec 32397 32332 32404
* 142 183
+ 32406 31902
= 32407 1
* 128 6
* 7407 183
= 32410 1
* 17 6
* 127 183
= 32413 1
+ 32406 0
= 1 32415
add0 32332
law 32417
refl 32392
law 32419
subst 32416 32392 32332 32418 32420
= 1 32406
refl 32332
law 32423
subst 32422 32332 32412 4904 32424
subst 32414 32332 32392 32421 32425
* 1 183
= 32410 32427
refl 32409
law 32429
subst 32428 128 17 4904 32430
subst 32411 32412 32392 32426 32431
+ 9041 127
+ 64 32433
+ 1 32434
= 1 32410
* 3397 7215
* 7960 7173
= 32438 1
+ 1 64
+ 32440 32433
+ 30299 1
+ 5 28318
= 32442 32443
spec 22 64 27669
spec 32444 32433 32445
* 1 7215
* 127 7215
+ 32447 32448
* 5 7173
* 142 7173
+ 32450 32451
= 32452 1
+ 32440 32448
+ 30299 32451
= 32455 32442
= 32451 1
+ 127 9041
spec 6544 9041 6545
+ 7237 163
+ 15814 161
= 32461 1
+ 127 163
+ 142 161
= 32464 143
refl 32463
law 32466
subst 32465 163 9041 20863 32467
= 32461 24383
spec 53 127 4904
refl 32460
law 32471
subst 32469 7237 127 32470 32472
subst 32462 32463 32458 32468 32473
* 142 246
+ 15814 1087
= 32475 32476
spec 30366 51 30367
spec 32477 5 32478
subst 32457 32460 32458 32474 32479
subst 32457 32458 32433 32459 32480
refl 32454
law 32482
subst 32456 32448 32433 32481 32483
+ 1 32451
= 32452 32485
= 32450 1
+ 52 64
+ 27719 9031
+ 1 9031
= 32489 32490
refl 32488
law 32492
subst 32491 52 1 27779 32493
spec 27786 5 27787
subst 32487 32488 32440 32494 32495
refl 32449
law 32497
subst 32486 32447 32440 32496 32498
subst 32453 32454 32441 32484 32499
* 7960 1
+ 59 1087
= 32501 32502
spec 79 127 27797
spec 32503 7215 32504
subst 32439 32449 32441 32500 32505
subst 32439 32441 32435 32446 32506
* 3397 6
* 7960 183
= 32509 32501
refl 32508
law 32511
subst 32510 6 7215 30078 32512
spec 6544 1 6545
subst 32428 128 3397 32514 32430
subst 32411 32508 32437 32513 32515
subst 32411 32437 32435 32507 32516
subst 32436 32409 32435 32517 32430
+ 32433 32440
+ 2215 142
+ 32520 30299
= 32521 1
+ 64 127
+ 1 32523
+ 9041 32524
+ 9031 142
+ 5 32526
+ 2215 32527
= 32528 1
+ 9041 32523
+ 1 32530
+ 2215 32526
+ 5 32532
= 32533 8
+ 2215 28318
+ 9031 24229
= 32535 32536
spec 30470 64 30471
spec 32537 127 32538
refl 32531
law 32540
subst 32534 32530 32434 32539 32541
spec 30470 1 30471
spec 29532 32523 32543
subst 32529 32531 32435 32542 32544
+ 127 32440
+ 9041 32546
+ 142 30299
+ 2215 32548
= 32549 24229
= 32548 1
+ 127 64
+ 1 32552
+ 142 9031
+ 5 32554
= 32555 8
spec 6544 64 6545
refl 32553
law 32558
subst 32556 32552 32523 32557 32559
spec 7358 64 28092
subst 32551 32553 32524 32560 32561
refl 32547
law 32563
subst 32550 32546 32524 32562 32564
+ 32520 1
+ 2215 143
= 32566 32567
+ 986 5
+ 32569 1
= 32570 30466
all 32571
spec 23 9041 4904
spec 32572 127 32573
spec 32568 32440 32574
subst 32522 32547 32525 32565 32575
subst 32522 32525 32435 32545 32576
+ 32433 31204
+ 32520 31902
= 32579 32566
= 31902 1
= 31902 59
subst 32582 6 7215 30078 32385
subst 32581 32447 32440 32496 32583
refl 32578
law 32585
subst 32580 31204 32440 32584 32586
= 32407 32394
= 32406 1
= 32406 1087
subst 32590 6 7215 30078 32424
subst 32589 32448 32433 32481 32591
refl 32391
law 32593
subst 32588 32332 32433 32592 32594
subst 32408 32578 32519 32587 32595
subst 32408 32519 32435 32577 32596
subst 32408 32435 32409 32518 32597
subst 32408 32409 32392 32432 32598
mp 32393 32405 32599
mp 32365 32390 32600
mp 9837 4904 32601
intro 32602
gen 32603
mp 131 4904 32604
intro 32605
dne 32606
intro 32607
intro 32608
gen 32609
gen 32610
gen 32611
mp 242 32364 32612
intro 32613
+ 5 208
= 32615 0
= 208 0
imp 32616 32617
imp 232 32618
all 32619
= 9667 0
imp 32621 1697
ind 232
mp 32622 32623 11284
= 9 0
nz 8
law 32626
s 18
= 32628 1
+ 17 6
= 1 32630
addS 5 1
law 32632
refl 32615
law 32634
subst 32631 32615 9 32633 32635
subst 32629 32615 0 4904 32636
mp 32625 32627 32637
intro 32638
dne 32639
intro 32640
intro 32641
gen 32642
mp 32620 32624 32643
gen 32644
mp 234 32614 32645
intro 32646
spec 13286 1 13287
spec 10912 5 32648
spec 23827 1 23828
mp 123 32650 4904
mp 202 32651 4904
mp 201 32649 32652
mp 219 32653 4904
mp 24645 24646 32654
intro 32655
dne 32656
intro 32657
intro 32658
gen 32659
gen 32660
mp 230 32647 32661
intro 32662
mp 207 32309 4904
spec 937 1 4904
+ 647 5
= 32666 1
= 1 148
refl 150
law 32669
subst 32668 150 17 4904 32670
subst 1238 17 150 32671 12903
= 32666 143
+ 51 3397
+ 127 208
+ 142 6
= 1 32676
= 32676 1
+ 142 7215
= 32679 1
+ 51 7407
= 32681 246
refl 7354
law 32683
subst 32682 128 3397 32514 32684
spec 6484 1 6490
subst 32680 7354 32674 32685 32686
= 32676 143
refl 32675
law 32689
subst 32688 208 246 22807 32690
subst 32678 7353 32674 32687 32691
subst 32677 32675 32674 32692 32690
+ 6521 1
+ 6480 5
= 32695 1
+ 6480 1
= 32697 6483
spec 7219 127 7220
spec 32698 1 32699
subst 32696 7354 32674 32685 32700
= 32666 13
refl 751
law 32703
subst 32702 386 6521 24410 32704
subst 32667 32694 32674 32701 32705
subst 32667 32674 32675 32693 32706
subst 32673 208 5 19371 32707
subst 32667 150 17 32672 32708
mp 10903 32665 32709
intro 32710
mp 939 4904 32711
intro 32712
gen 32713
mp 211 32664 32714
intro 32715
dne 32716
mp 10906 4904 32717
intro 32718
= 127 128
subst 32720 0 1 10958 21375
subst 13561 25 5 4904 32721
mp 37 4904 32722
intro 32723
dne 32724
mp 10906 4904 32725
intro 32726
mp 207 32719 32727
intro 32728
dne 32729
mp 10906 4904 32730
intro 32731
gen 32732
mp 122 4904 32733
intro 32734
dne 32735
intro 32736
intro 32737
gen 32738
gen 32739
mp 226 32663 32740
intro 32741
imp 201 89
= 8 183
imp 32744 89
all 32745
imp 32746 89
imp 32743 32747
all 32748
imp 221 32749
all 32750
imp 112 89
imp 32752 1855
all 32753
ind 221
mp 112 4904 11014
intro 32756
dne 32757
intro 32758
gen 32759
mp 32754 32755 32760
spec 190 1 4904
spec 189 17 32762
spec 32327 1 4904
imp 721 17247
spec 190 17 4904
spec 32765 1 32766
mp 136 32767 4904
subst 6213 208 5 19371 32768
mp 10906 4904 32769
intro 32770
mp 375 32764 32771
mp 367 32763 32772
subst 31889 208 5 19371 32773
mp 16322 4904 32774
intro 32775
gen 32776
mp 211 32664 32777
intro 32778
dne 32779
mp 32747 4904 32780
intro 32781
spec 112 6 4904
subst 31823 0 1 10958 32783
mp 32747 4904 32784
intro 32785
mp 207 32782 32786
intro 32787
dne 32788
intro 32789
gen 32790
intro 32791
gen 32792
mp 32751 32761 32793
mp 222 32742 32794
intro 32795
imp 32617 89
= 6 208
imp 32798 89
all 32799
imp 32800 89
imp 32797 32801
imp 213 32802
all 32803
= 0 208
imp 32805 89
all 32806
imp 32807 89
imp 1706 32808
ind 213
dne 20004
intro 32811
mp 32809 32810 32812
= 208 208
spec 32799 1 4904
refl 208
law 32816
mp 32814 32815 32817
intro 32818
intro 32819
intro 32820
gen 32821
mp 32804 32813 32822
mp 214 32796 32823
intro 32824
mp 201 32649 4904
spec 125 1 4904
spec 124 5 32827
subst 1118 5 1 4904 6225
mp 6229 32828 32829
mp 219 32826 32830
mp 24645 24646 32831
intro 32832
intro 32833
gen 32834
gen 32835
mp 205 32825 32836
intro 32837
nz 1
law 32839
= 32615 17972
+ 1 6
= 32842 9667
= 6 0
imp 32843 32844
+ 1 183
= 32846 13
= 183 5
imp 32847 32848
all 32849
spec 46 208 4904
spec 32850 0 32851
spec 32845 5 32852
= 32630 1
= 1 7323
refl 17972
law 32856
subst 32855 17972 5 17974 32857
subst 30049 5 17972 32858 4904
+ 17 7215
= 32860 1
+ 17 246
= 32862 30058
spec 27934 51 27935
spec 32863 1 32864
subst 32861 7217 30046 30056 32865
= 32630 25
subst 32867 208 246 22807 32635
subst 32854 29057 30046 32866 32868
subst 32854 30046 7 30083 32869
subst 32854 7 17972 32859 32870
mp 32841 32853 32871
mp 32617 32840 32872
mp 89 4904 32873
intro 32874
gen 32875
mp 194 4904 32876
intro 32877
dne 32878
intro 32879
gen 32880
mp 197 32838 32881
intro 32882
spec 17282 1 4904
+ 386 5
= 32885 208
= 1 150
refl 25
law 32888
subst 32887 25 5 4904 32889
subst 1118 5 25 32890 6225
= 32885 1
+ 51 42
s 25
s 150
= 1 32895
= 32895 1
+ 42 51
+ 18417 51
= 32899 1
+ 1 7173
spec 29058 17 29060
+ 1 7317
+ 5 6228
= 32904 8
refl 32903
law 32906
subst 32905 7317 7173 7320 32907
+ 18417 1
= 32909 27932
spec 22 17 27669
spec 32910 51 32911
subst 32900 32903 32901 32908 32912
subst 32900 32901 32893 32902 32913
s 42
= 1 32899
+ 42 0
s 32917
+ 18417 0
s 32919
= 32920 208
add0 42
law 32922
refl 32918
law 32924
subst 32921 32917 42 32923 32925
addS 42 0
law 32927
subst 32900 32918 32915 32926 32928
refl 32898
law 32930
subst 32916 32898 32915 32929 32931
= 32895 208
refl 32894
law 32934
subst 32933 25 42 18451 32935
subst 32897 32915 32898 32932 32936
subst 32897 32898 32893 32914 32937
subst 32896 32894 32893 32938 32935
+ 6521 5
= 32940 1
+ 51 150
= 32942 246
refl 30058
law 32944
subst 32943 25 42 18451 32945
= 32694 7354
spec 7219 17 7220
spec 32947 1 32948
subst 32941 30058 32893 32946 32949
= 32885 13
refl 184
law 32952
subst 32951 183 7173 7339 32953
subst 32892 30057 32893 32950 32954
subst 32892 32893 32894 32939 32955
subst 32886 25 5 32891 32956
mp 185 32884 32957
intro 32958
mp 17284 4904 32959
intro 32960
gen 32961
mp 122 4904 32962
intro 32963
dne 32964
intro 32965
gen 32966
gen 32967
mp 191 32883 32968
intro 32969
spec 145 1 4904
+ 128 5
= 32972 18
= 7408 128
= 7407 127
imp 32974 32975
= 25274 8
= 25273 5
imp 32977 32978
all 32979
spec 40 128 4904
spec 32980 17 32981
spec 32976 5 32982
+ 7407 17
= 32984 1
+ 1 18417
+ 148 5
= 1 32987
= 32987 1
+ 12029 5
= 32990 1
+ 5 3397
spec 32 127 27950
+ 17 7407
= 32994 25
refl 27932
law 32996
subst 32995 128 3397 32514 32997
+ 12029 1
+ 17 143
= 32999 33000
spec 27627 127 27628
spec 33001 1 33002
subst 32991 27932 32992 32998 33003
subst 32991 32992 32986 32993 33004
= 32987 13
refl 174
law 33007
subst 33006 150 18417 18727 33008
subst 32989 32909 32986 33005 33009
subst 32988 174 32986 33010 33008
+ 3397 5
+ 7960 17
= 33013 1
+ 1 150
+ 5 148
= 33016 8
refl 33015
law 33018
subst 33017 150 18417 18727 33019
+ 7960 1
= 33021 7357
spec 22 127 27669
spec 33022 5 33023
subst 33014 33015 32986 33020 33024
= 32984 42
refl 32972
law 33027
subst 33026 128 3397 32514 33028
subst 32985 33012 32986 33025 33029
subst 32985 32986 174 33011 33030
subst 32985 174 18 4904 33031
mp 32973 32983 33032
mp 129 32971 33033
intro 33034
mp 147 4904 33035
intro 33036
gen 33037
mp 177 4904 33038
intro 33039
dne 33040
intro 33041
gen 33042
gen 33043
gen 33044
mp 182 32970 33045
intro 33046
= 24312 161
imp 33048 89
all 33049
imp 33050 89
= 24324 1448
imp 33052 89
all 33053
imp 33054 89
+ 9041 1087
+ 1448 33056
= 33057 161
spec 33053 33056 4904
+ 2215 64
+ 21438 33060
= 33061 1384
= 1 7447
refl 561
law 33064
subst 33063 561 142 4904 33065
subst 2721 142 561 33066 17401
* 7447 5
+ 2215 33068
+ 21438 33069
* 7447 1
= 33070 33071
= 1 7407
refl 128
law 33074
subst 33073 128 17 4904 33075
subst 1238 17 128 33076 12903
= 33070 1
+ 9041 986
+ 9306 33079
+ 64 33080
* 561 128
* 7447 7407
= 1 33083
= 33083 1
+ 5 450
* 33086 3397
* 7440 7960
= 33088 1
+ 64 9041
+ 9306 986
+ 33090 33091
+ 9031 2215
+ 1314 3357
+ 33093 33094
= 33095 1
+ 9041 33091
+ 64 33097
+ 2215 33094
+ 9031 33099
= 33100 28318
+ 2215 27598
+ 1314 24229
= 33102 33103
spec 30470 9306 30471
spec 33104 986 33105
refl 33098
law 33107
subst 33101 33097 33080 33106 33108
+ 33093 1
= 33110 32536
spec 28428 9041 28429
spec 33111 33091 33112
subst 33096 33098 33081 33109 33113
* 5 3397
* 450 3397
+ 33115 33116
* 17 7960
* 598 7960
+ 33118 33119
= 33120 1
+ 33090 33116
+ 33093 33119
= 33123 33110
= 33119 1
+ 1566 1448
+ 16085 21438
= 33127 1
+ 9306 1448
+ 1314 21438
= 33130 27598
spec 28153 127 28154
refl 33129
law 33133
subst 33131 1448 986 33132 33134
+ 1 21438
= 33127 33136
refl 33126
law 33138
subst 33137 1566 9306 28155 33139
subst 33128 33129 33091 33135 33140
* 598 8
+ 16085 1778
= 33142 33143
spec 5037 1 5038
spec 33144 127 33145
subst 33125 33126 33091 33141 33146
refl 33122
law 33148
subst 33124 33116 33091 33147 33149
+ 1 33119
= 33120 33151
= 33118 1
+ 59 9041
+ 69 2215
= 33155 24230
refl 33154
law 33157
subst 33156 59 64 9056 33158
spec 27735 1 27736
spec 72 127 33160
subst 33153 33154 33090 33159 33161
refl 33117
law 33163
subst 33152 33115 33090 33162 33164
subst 33121 33122 33092 33150 33165
* 7440 1
+ 70 1778
= 33167 33168
* 150 1
+ 341 59
= 33170 33171
all 33172
spec 80 5 4904
spec 33173 450 33174
spec 33169 3397 33175
subst 33089 33117 33092 33166 33176
subst 33089 33092 33081 33114 33177
* 33086 128
* 7440 7407
= 33180 33167
refl 33179
law 33182
subst 33181 128 3397 32514 33183
* 1 7407
= 33083 33185
spec 18520 5 18521
refl 33082
law 33188
subst 33186 561 33086 33187 33189
subst 33085 33179 33087 33184 33190
subst 33085 33087 33081 33178 33191
subst 33084 33082 33081 33192 33189
+ 9306 9041
+ 64 33194
+ 986 33195
+ 1314 2215
+ 9031 33197
+ 3357 33198
= 33199 1
+ 986 33194
+ 64 33201
+ 3357 33197
+ 9031 33203
= 33204 28318
= 33203 1
+ 986 9041
+ 9306 33207
+ 3357 2215
+ 1314 33209
= 33210 27598
+ 3357 1
+ 1 3357
= 33212 33213
spec 15 986 4904
spec 33214 9041 33215
refl 33208
law 33217
subst 33211 33207 33079 33216 33218
+ 3357 27598
+ 1314 33212
= 33220 33221
+ 7964 8
+ 7964 1
+ 5 33224
= 33223 33225
all 33226
spec 34 986 4904
spec 33227 9306 33228
spec 33222 9041 33229
subst 33206 33208 33080 33219 33230
refl 33202
law 33232
subst 33205 33201 33080 33231 33233
+ 3357 28318
+ 9031 33212
= 33235 33236
spec 33227 64 33228
spec 33237 33194 33238
subst 33200 33202 33081 33234 33239
* 561 1
+ 9041 33241
+ 986 33242
+ 3357 33069
= 33244 33212
= 33069 1
+ 64 9306
+ 9041 33247
+ 9031 1314
+ 2215 33249
= 33250 1
+ 9041 9306
+ 64 33252
+ 2215 1314
+ 9031 33254
= 33255 28318
spec 24231 9306 24232
refl 33253
law 33258
subst 33256 33252 33194 33257 33259
spec 32537 9306 32538
subst 33251 33253 33195 33260 33261
= 33069 24229
= 33068 1
* 33086 1
* 7440 5
= 33266 1
+ 59 1566
+ 69 16085
= 33269 1
+ 64 1566
+ 9031 16085
= 33272 28318
refl 33271
law 33274
subst 33273 1566 9306 28155 33275
= 33269 19152
refl 33268
law 33278
subst 33277 59 64 9056 33279
subst 33270 33271 33247 33276 33280
spec 33169 1 33175
subst 33267 33268 33247 33281 33282
= 33068 64
refl 33241
law 33285
subst 33284 561 33086 33187 33286
subst 33264 33265 33247 33283 33287
refl 33242
law 33289
subst 33263 33241 33247 33288 33290
subst 33246 33248 33195 33262 33291
refl 33243
law 33293
subst 33245 33242 33195 33292 33294
+ 1 33069
= 33070 33296
+ 1448 33242
refl 33298
law 33299
subst 33297 1448 986 33132 33300
subst 33078 33243 33196 33295 33301
subst 33078 33196 33081 33240 33302
subst 33078 33081 33082 33193 33303
subst 33072 128 17 33077 33304
subst 33062 561 142 33067 33305
mp 33058 33059 33306
intro 33307
mp 33055 4904 33308
intro 33309
gen 33310
mp 131 4904 33311
intro 33312
dne 33313
mp 33051 4904 33314
intro 33315
gen 33316
mp 146 4904 33317
intro 33318
dne 33319
intro 33320
intro 33321
gen 33322
gen 33323
gen 33324
gen 33325
mp 173 33047 33326
intro 33327
+ 12030 1
= 33329 148
imp 33330 89
all 33331
imp 33332 89
+ 1451 1
= 33334 12030
imp 33335 89
all 33336
imp 33337 89
+ 12030 8
= 33339 148
spec 33336 8 4904
+ 1451 18
= 33342 3397
+ 7447 1
= 33342 33344
= 33342 1
+ 5 21590
+ 1 33347
+ 561 128
+ 7447 7407
= 1 33350
= 33350 1
+ 33086 3397
+ 7440 7960
= 33354 1
+ 1 21590
+ 5 33356
spec 32 21590 27950
+ 450 3397
+ 5 33359
+ 598 7960
+ 17 33361
= 33362 25
= 33361 1
+ 1 12030
+ 5 1451
= 33366 8
spec 18520 127 18521
refl 33365
law 33369
subst 33367 12030 21590 33368 33370
+ 605 8
+ 5 2312
= 33372 33373
all 33374
spec 34 450 4904
spec 33375 1 33376
spec 6536 127 33377
subst 33364 33365 33356 33371 33378
refl 33360
law 33380
subst 33363 33359 33356 33379 33381
+ 7440 1
+ 17 1727
= 33383 33384
spec 27627 450 27628
spec 33385 3397 33386
subst 33355 33360 33357 33382 33387
subst 33355 33357 33348 33358 33388
+ 33086 128
+ 7440 7407
= 33391 33383
refl 33390
law 33393
subst 33392 128 3397 32514 33394
+ 1 7407
= 33350 33396
refl 33349
law 33398
subst 33397 561 33086 33187 33399
subst 33352 33390 33353 33395 33400
subst 33352 33353 33348 33389 33401
subst 33351 33349 33348 33402 33399
+ 21590 13
+ 142 598
+ 33405 18850
= 33406 1
+ 1 33086
+ 127 33408
+ 5 7440
+ 142 33410
= 33411 1
+ 127 33086
+ 1 33413
+ 142 7440
+ 5 33415
= 33416 8
+ 142 25
= 33418 33000
spec 6488 5 6489
spec 33419 450 33420
refl 33414
law 33422
subst 33417 33413 33347 33421 33423
spec 7358 33086 28092
subst 33412 33414 33348 33424 33425
+ 450 13
+ 127 33427
+ 598 18850
+ 142 33429
= 33430 143
= 33429 1
+ 1 561
+ 5 7447
= 33434 8
refl 33433
law 33436
subst 33435 561 33086 33187 33437
spec 6536 5 33377
subst 33432 33433 33408 33438 33439
refl 33428
law 33441
subst 33431 33427 33408 33440 33442
+ 33405 1
+ 142 1727
= 33444 33445
spec 6508 450 6509
spec 33446 13 33447
subst 33407 33428 33409 33443 33448
subst 33407 33409 33348 33426 33449
+ 21590 8
+ 33405 18
= 33452 33444
refl 33451
law 33454
subst 33453 8 13 18868 33455
+ 1 18
= 33342 33457
refl 33339
law 33459
subst 33458 12030 21590 33368 33460
subst 33346 33451 33404 33456 33461
subst 33346 33404 33348 33450 33462
subst 33346 33348 33349 33403 33463
subst 33345 128 17 33077 33464
subst 33343 561 142 33067 33465
mp 33340 33341 33466
intro 33467
mp 33338 4904 33468
intro 33469
gen 33470
mp 131 4904 33471
intro 33472
dne 33473
mp 33333 4904 33474
intro 33475
gen 33476
mp 146 4904 33477
intro 33478
dne 33479
intro 33480
intro 33481
gen 33482
gen 33483
gen 33484
gen 33485
mp 160 33328 33486
intro 33487
= 7356 17
spec 17265 8 4904
+ 450 18
= 33491 1
= 33491 13
= 1 25273
subst 33494 7407 127 4904 25391
subst 2839 127 7407 33495 23092
+ 1 7960
+ 25273 5
= 1 33498
= 33498 1
+ 8012 5
= 33501 1
+ 5 6543
spec 32 142 27950
+ 17 561
= 33505 25
spec 6497 1 6498
refl 7357
law 33508
subst 33506 143 6543 33507 33509
+ 8012 1
+ 17 1627
= 33511 33512
spec 27627 142 27628
spec 33513 1 33514
subst 33502 7357 33503 33510 33515
subst 33502 33503 33497 33504 33516
= 33498 13
spec 6497 5 6498
refl 7408
law 33520
subst 33518 7407 7960 33519 33521
subst 33500 33021 33497 33517 33522
subst 33499 7408 33497 33523 33521
+ 142 13
+ 450 18850
= 33526 1
+ 5 25273
= 33528 8
refl 33396
law 33530
subst 33529 7407 7960 33519 33531
spec 6537 1 6538
spec 6487 5 33533
subst 33527 33396 33497 33532 33534
= 33491 1627
refl 7356
law 33537
subst 33536 8 13 18868 33538
subst 33492 33525 33497 33535 33539
subst 33492 33497 7408 33524 33540
subst 33493 7407 127 33496 33541
subst 33492 128 17 33077 33542
mp 33489 33490 33543
intro 33544
mp 17267 4904 33545
intro 33546
gen 33547
mp 131 4904 33548
intro 33549
dne 33550
mp 1612 4904 33551
intro 33552
gen 33553
mp 131 4904 33554
intro 33555
dne 33556
intro 33557
intro 33558
gen 33559
gen 33560
gen 33561
mp 141 33488 33562
intro 33563
= 17972 1
spec 121 0 4904
= 7323 1
subst 33567 5 1 4904 17974
mp 33565 33566 33568
intro 33569
intro 33570
gen 33571
gen 33572
mp 126 33564 33573
intro 33574
= 3469 208
spec 115 51 4904
= 1 6
subst 33578 208 246 22807 32817
subst 22785 246 208 33579 22782
mp 33576 33577 33580
intro 33581
gen 33582
mp 118 33575 33583
intro 33584
spec 110 1 4904
mp 3 33586 16989
intro 33587
gen 33588
mp 113 33585 33589
intro 33590
= 9667 1
spec 105 0 4904
mp 33592 33593 22790
intro 33594
gen 33595
mp 108 33591 33596
intro 33597
* 1 0
= 33599 0
spec 100 0 4904
mul0 1
law 33602
mp 33600 33601 33603
intro 33604
gen 33605
mp 103 33598 33606
intro 33607
spec 95 1 4904
mp 56 33609 7922
intro 33610
gen 33611
mp 98 33608 33612
intro 33613
spec 90 51 4904
mp 53 33615 27779
intro 33616
gen 33617
mp 93 33614 33618
intro 33619
* 69 208
* 17 236
= 33621 33622
imp 84 33623
all 33624
* 59 0
* 5 33599
= 33626 33627
ind 84
* 69 0
= 33630 1
= 11029 70
= 1 17536
refl 33599
law 33634
subst 33633 33599 0 33603 33635
refl 17536
law 33637
subst 33632 0 33599 33636 33638
= 1 11029
mul0 5
law 33641
subst 33640 17536 0 33642 33638
subst 6435 17536 33627 33639 33643
mul0 59
law 33645
subst 33631 0 33627 33644 33646
mp 33628 33629 33647
* 434 6
= 33649 1
+ 82 69
* 434 5
+ 33652 434
= 33653 1
+ 83 69
+ 30685 434
= 33656 1
+ 59 5
* 17 33658
+ 69 17
* 127 33660
= 33661 341
= 1 32412
mulS 5 1
law 33664
refl 236
law 33666
subst 33663 236 33658 33665 33667
refl 33659
law 33669
subst 33662 33658 236 33668 33670
= 1 33661
* 127 1868
+ 30685 341
= 33673 33674
spec 7251 59 7252
spec 33675 5 33676
subst 33672 33659 33655 33677 33670
subst 33657 33659 33622 33671 33678
= 33653 29858
refl 33651
law 33681
subst 33680 82 83 4904 33682
subst 33654 33655 33622 33679 33683
mulS 69 1
law 33685
subst 33650 33651 33622 33684 33686
intro 33687
gen 33688
mp 33625 33648 33689
gen 33690
gen 33691
mp 87 33620 33692
intro 33693
* 2411 5
= 33695 1
* 1 18
* 5 2411
= 33698 1
+ 1648 64
+ 9041 9031
= 33701 1
+ 70 64
+ 163 9031
= 33704 10973
spec 66 1 4904
spec 65 5 33706
refl 33703
law 33708
subst 33705 64 59 33707 33709
= 33701 32490
spec 65 17 33706
refl 33700
law 33713
subst 33711 1648 70 33712 33714
subst 33702 33703 77 33710 33715
* 5 128
+ 9041 59
= 33717 33718
spec 73 17 27771
spec 33719 5 33720
subst 33699 33700 77 33716 33721
* 2411 1
* 1 2411
= 33723 33724
spec 66 18 4904
spec 33725 1 33726
subst 33696 33697 77 33722 33727
gen 33728
gen 33729
gen 33730
mp 81 33694 33731
intro 33732
* 17 32615
+ 69 235
= 33734 33735
imp 72 33736
all 33737
* 5 9667
+ 59 17536
= 33739 33740
ind 72
* 17 17972
= 33743 1
= 69 1
+ 59 0
+ 69 0
= 33747 1868
refl 33746
law 33749
subst 33748 0 17536 33643 33750
= 1 33747
add0 59
law 33753
subst 33752 33746 59 33754 33750
subst 33745 33746 33740 33751 33755
= 33743 70
refl 33739
law 33758
subst 33757 9667 1 22790 33759
subst 33744 59 33740 33756 33760
mp 33741 33742 33761
* 127 32630
= 33763 1
* 17 9
* 127 32628
= 33766 1
+ 68 17
* 127 18
+ 33769 127
= 33770 1
+ 71 17
+ 434 163
+ 33773 127
= 33774 1
+ 70 17
+ 69 33776
+ 163 127
+ 434 33778
= 33779 2061
mulS 17 1
law 33781
subst 32333 235 33776 33782 32335
refl 33777
law 33784
subst 33780 33776 235 33783 33785
+ 33773 1
+ 434 10973
= 33787 33788
+ 10930 1
+ 2092 8
= 33790 33791
all 33792
spec 23 69 4904
spec 33793 70 33794
spec 33789 17 33795
subst 33775 33777 33735 33786 33796
= 33770 3397
refl 33768
law 33799
subst 33798 68 71 4904 33800
subst 33771 33772 33735 33797 33801
mulS 17 8
law 33803
subst 33767 33768 33735 33802 33804
= 33763 341
refl 33734
law 33807
subst 33806 32615 9 32633 33808
subst 33764 33765 33735 33805 33809
intro 33810
gen 33811
mp 33738 33762 33812
gen 33813
gen 33814
mp 75 33733 33815
intro 33816
= 236 31531
imp 65 33818
all 33819
= 33599 48
ind 65
= 17536 1
= 1 16992
spec 49 1 4904
refl 48
law 33826
subst 33824 48 0 33825 33827
subst 33823 0 48 33828 33603
mp 33821 33822 33829
= 32412 1
= 33660 1
+ 64 5
= 1 24939
spec 62 1 4904
spec 61 5 33835
refl 31531
law 33837
subst 33834 31531 33833 33836 33838
= 33660 42
refl 33658
law 33841
subst 33840 59 64 4904 33842
subst 33832 33833 31531 33839 33843
subst 33831 33658 31531 33844 33665
intro 33845
gen 33846
mp 33820 33830 33847
gen 33848
mp 67 33817 33849
intro 33850
* 6 208
+ 236 208
= 33852 33853
imp 61 33854
all 33855
+ 33599 0
= 31649 33857
ind 61
= 31653 1
+ 17536 0
= 1 33861
add0 33599
law 33863
refl 33857
law 33865
subst 33862 33857 33599 33864 33866
subst 6435 33599 33857 33867 33636
subst 33860 0 33857 33868 31657
mp 33858 33859 33869
* 183 6
= 33871 1
+ 289 183
= 33873 1
+ 60 6
+ 69 5
+ 33876 183
= 33877 1
+ 60 5
s 33879
+ 33876 17
s 33881
= 33882 1
+ 33658 1
s 33884
+ 33660 5
s 33886
= 33887 1
+ 33658 208
+ 33660 6
= 33890 32842
refl 33889
law 33892
subst 33891 33658 236 33668 33893
= 1 33890
addS 33658 1
law 33896
subst 33895 33889 33885 33897 33893
subst 33888 33889 33853 33894 33898
= 33882 208
+ 33876 1
+ 1868 5
= 33901 33902
+ 531 1
+ 2061 5
= 33904 33905
all 33906
spec 29 59 4904
spec 33907 1 33908
spec 33903 5 33909
refl 33880
law 33911
subst 33900 33879 33884 33910 33912
subst 33883 33885 33853 33899 33913
addS 60 5
law 33915
subst 33878 33880 33853 33914 33916
= 33873 32846
subst 33918 58 60 4904 31777
subst 33874 33875 33853 33917 33919
mulS 6 1
law 33921
subst 33872 31775 33853 33920 33922
intro 33923
gen 33924
mp 33856 33870 33925
gen 33926
mp 63 33851 33927
intro 33928
* 51 208
= 33930 208
imp 56 33931
all 33932
* 51 0
= 33934 0
ind 56
mul0 51
law 33937
mp 33935 33936 33938
* 51 6
= 33940 1
+ 55 51
+ 255 51
= 33943 1
+ 55 0
s 33945
+ 255 0
s 33947
= 33948 1
subst 22800 55 1 4904 22802
= 33948 208
add0 55
law 33952
refl 33946
law 33954
subst 33951 33945 55 33953 33955
subst 33949 22771 208 33950 33956
addS 55 0
law 33958
subst 33944 33946 208 33957 33959
mulS 51 1
law 33961
subst 33941 33942 208 33960 33962
intro 33963
gen 33964
mp 33933 33939 33965
mp 57 33929 33966
intro 33967
= 27719 1
+ 33599 1
+ 17536 5
= 33971 1
= 33971 13
refl 33970
law 33974
subst 33973 33599 0 33603 33975
subst 33972 2 1 16989 33976
mulS 1 0
law 33978
subst 33969 33970 1 33977 33979
gen 33980
mp 54 33968 33981
intro 33982
* 0 208
= 33984 0
imp 49 33985
all 33986
* 0 0
= 33988 0
ind 49
mul0 0
law 33991
mp 33989 33990 33992
* 0 6
= 33994 1
+ 48 0
+ 16992 0
= 33997 1
add0 48
law 33999
subst 33998 48 0 4904 34000
mulS 0 1
law 34002
subst 33995 33996 0 34001 34003
intro 34004
gen 34005
mp 33987 33993 34006
mp 50 33983 34007
intro 34008
= 128 25
imp 34010 9837
= 143 8
imp 34012 11205
all 34013
spec 40 17 4904
spec 34014 5 34015
spec 34011 1 34016
= 150 1
= 18417 1
spec 14 5 22781
subst 34019 13 8 34020 4904
subst 34018 42 8 34021 18451
mp 36 34017 34022
intro 34023
gen 34024
gen 34025
gen 34026
mp 47 34009 34027
intro 34028
+ 17 208
= 34030 32615
imp 34031 37
imp 38 34032
all 34033
= 17972 9667
imp 34035 119
ind 38
subst 33567 9667 1 22790 4904
subst 2107 17972 1 34038 32858
intro 34039
mp 34036 34037 34040
= 32894 9
inj 25 8
law 34043
+ 127 6
= 34045 1
subst 34046 32615 9 32633 4904
= 1 34045
addS 17 1
law 34049
refl 34030
law 34051
subst 34048 34030 32894 34050 34052
subst 32897 34030 9 34047 34053
mp 34042 34044 34054
mp 36 4904 34055
intro 34056
intro 34057
gen 34058
mp 34034 34041 34059
gen 34060
gen 34061
mp 41 34029 34062
intro 34063
+ 127 18
= 34065 1
+ 2411 5
= 34067 1
+ 18850 1
+ 18960 1
= 34070 28345
spec 27627 17 27628
spec 34071 1 34072
= 34067 13
spec 7318 5 7319
refl 19
law 34076
subst 34074 18 18850 34075 34077
subst 34068 34069 31 34073 34078
= 1 34067
+ 2411 1
= 34081 28344
spec 7410 5 7411
spec 34082 1 34083
subst 34080 19 20 34084 34077
subst 34066 19 31 34079 34085
gen 34086
gen 34087
gen 34088
mp 35 34064 34089
intro 34090
+ 17 13
+ 150 17
= 1 34093
spec 7410 1 7411
spec 27626 5 34095
refl 26
law 34097
subst 34094 26 34092 34096 34098
= 34065 128
refl 20
law 34101
subst 34100 8 13 18868 34102
subst 34066 34092 26 34099 34103
subst 34068 20 26 34104 34084
gen 34105
gen 34106
gen 34107
mp 30 34091 34108
intro 34109
+ 18 208
+ 17 32615
= 34111 34112
imp 21 34113
all 34114
+ 8 0
+ 5 9667
= 34116 34117
ind 21
+ 18 0
= 34120 1
= 18 25
= 1 17972
refl 9667
law 34124
subst 34123 9667 1 22790 34125
subst 34122 1 9667 34126 13691
add0 8
law 34128
subst 34121 8 34117 34127 34129
mp 34118 34119 34130
+ 2411 6
= 34132 1
s 19
s 34067
= 34135 1
s 20
s 34065
= 34138 1
+ 17 9
+ 127 32628
= 34141 128
refl 34140
law 34143
subst 34142 9 32615 32636 34144
= 1 34141
addS 17 8
law 34147
subst 34146 34140 34137 34148 34144
subst 34139 34140 34112 34145 34149
= 34135 208
refl 34134
law 34152
subst 34151 19 20 4904 34153
subst 34136 34137 34112 34150 34154
addS 18 1
law 34156
subst 34133 34134 34112 34155 34157
intro 34158
gen 34159
mp 34115 34131 34160
gen 34161
gen 34162
mp 24 34110 34163
intro 34164
= 32615 30041
imp 14 34166
all 34167
= 9667 2
ind 14
= 1 18904
refl 2
law 34172
subst 34171 2 1 16989 34173
subst 33565 1 2 34174 22790
mp 34169 34170 34175
s 13
= 1 30044
spec 11 1 4904
spec 10 5 34179
subst 34178 30041 34177 34180 30089
= 32628 208
refl 9
law 34183
subst 34182 8 13 4904 34184
subst 32629 34177 30041 34181 34185
subst 32854 9 30041 34186 32633
intro 34187
gen 34188
mp 34168 34176 34189
gen 34190
mp 16 34165 34191
intro 34192
+ 6 208
s 32615
= 34194 34195
imp 10 34196
all 34197
+ 208 0
= 34199 22786
ind 10
+ 6 0
= 34202 1
subst 32798 1 9667 34126 32817
add0 208
law 34205
subst 34203 208 22786 34204 34206
mp 34200 34201 34207
+ 183 6
= 34209 1
s 7
s 30047
= 34212 1
s 9
s 32628
= 34215 208
refl 34214
law 34217
subst 34216 9 32615 32636 34218
= 34212 208
refl 34211
law 34221
subst 34220 7 9 4904 34222
subst 34213 34214 34195 34219 34223
addS 6 1
law 34225
subst 34210 34211 34195 34224 34226
intro 34227
gen 34228
mp 34198 34208 34229
gen 34230
mp 12 34193 34231
intro 34232
+ 0 208
= 34234 208
imp 3 34235
all 34236
+ 0 0
= 34238 0
ind 3
mp 34239 34240 13687
+ 0 6
= 34242 1
s 2
s 18904
= 34245 208
refl 34244
law 34247
subst 34246 2 1 4904 34248
addS 0 1
law 34250
subst 34243 34244 208 34249 34251
intro 34252
gen 34253
mp 34237 34241 34254
mp 4 34233 34255"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 12
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 12
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 5
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 10
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 7
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 1
theorem result18 : part18.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part18.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 12 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 12 result14
    (link Peanis.Theory.pa target part14.rest 5 result15
    (link Peanis.Theory.pa target part15.rest 10 result16
    (link Peanis.Theory.pa target part16.rest 7 result17
    (link Peanis.Theory.pa target part17.rest 1 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n1 * (n0 + (Nat.succ 0)))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ (n1 * (n0 + (Nat.succ 0)))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n1 * (n0 + (Nat.succ 0)))) * n8))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n1 + n8) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n2) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n1) → False)) → False) → (((n2 = 0) → False) → (((∀ n8 : Nat, (((n1 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n1 * n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (n1 * n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n1 * n0)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n1 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n4 = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n4) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n1) → False)) → False) → (((n4 = 0) → False) → (((∀ n8 : Nat, (((n1 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n1 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → ((((((n0 + (Nat.succ 0)) = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n1) → False)) → False) → ((((n0 + (Nat.succ 0)) = 0) → False) → (((∀ n8 : Nat, (((n1 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → (n3 = ((n5 + n6) + (Nat.succ 0)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n1 * (n0 + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ (n1 * (n0 + (Nat.succ 0)))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n1 * (n0 + (Nat.succ 0)))) * n8))) + n2)))))))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n1 + n8) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n8)))))))) ∧ ((n8 * n7) = n2))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n1)) → (((n2 = 0) → False) → ((∃ n8 : Nat, ((n1 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1))))) → False) → (n3 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n1 * n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (n1 * n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n1 * n0)) * n8))) + n4)))))))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n1 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n4 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = n4))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n1)) → (((n4 = 0) → False) → ((∃ n8 : Nat, ((n1 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1))))) → False) → (n5 = 0))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n1 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ ((((n0 + (Nat.succ 0)) = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = (n0 + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n1)) → ((((n0 + (Nat.succ 0)) = 0) → False) → ((∃ n8 : Nat, ((n1 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1))))) → False) → (n6 = 0))) → (n3 = ((n5 + n6) + (Nat.succ 0)))))))))))))))) :=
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
